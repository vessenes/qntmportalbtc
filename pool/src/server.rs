//! Hardened, multi-threaded HTTP/1.1 JSON server for the Quantum Portal Signing Pool.
//!
//! Security hardening:
//! - Bearer-token operator authentication (`Authorization: Bearer <token>`) on `/v1/admin/*`
//! - Bounded active worker connections (`MAX_CONCURRENT_CONNECTIONS`), line lengths, header counts,
//!   header total bytes, body bytes, and absolute per-request deadlines
//! - Strict HTTP/1.1 framing (rejects `Transfer-Encoding`, conflicting/malformed `Content-Length`,
//!   and truncated header blocks)
//! - Safe segment-based route parsing (`strip_prefix` + `strip_suffix`, no overlapping slice panics)
//!
//! Endpoints:
//! - `GET  /v1/info`
//! - `GET  /v1/epoch/{index}/proof`
//! - `POST /v1/round1`
//! - `POST /v1/admin/close-round1`  (requires `Authorization: Bearer <admin_token>`)
//! - `GET  /v1/round1/{index}/proof`
//! - `POST /v1/round2`
//! - `POST /v1/admin/finalize`      (requires `Authorization: Bearer <admin_token>`)
//! - `GET  /v1/result`

use std::io::{BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use serde::Serialize;

use crate::engine::{try_random_bytes_32, EngineError, PoolEngine};
use crate::wire::{ErrorResponse, Round1Request, Round2Request};

const MAX_BODY_BYTES: usize = 4 * 1024 * 1024; // 4 MiB body cap
const MAX_LINE_BYTES: usize = 4 * 1024; // 4 KiB single line cap
const MAX_HEADER_BYTES: usize = 16 * 1024; // 16 KiB aggregate headers cap
const MAX_HEADERS: usize = 64;
const MAX_CONCURRENT_CONNECTIONS: usize = 64;
const REQUEST_DEADLINE: Duration = Duration::from_secs(15);
const SHUTDOWN_DRAIN_TIMEOUT: Duration = Duration::from_secs(2);

/// Running HTTP Signing Pool server handle with clean RAII/explicit shutdown.
pub struct PoolServerHandle {
    pub addr: SocketAddr,
    pub engine: PoolEngine,
    admin_token: String,
    shutdown: Arc<AtomicBool>,
    active_conns: Arc<AtomicUsize>,
    join_handle: Option<JoinHandle<()>>,
}

struct ConnGuard {
    counter: Arc<AtomicUsize>,
}

impl Drop for ConnGuard {
    fn drop(&mut self) {
        self.counter.fetch_sub(1, Ordering::AcqRel);
    }
}

/// Validate RFC 6750 / header-safe bearer token syntax (no whitespace or control chars).
fn is_valid_bearer_token(tok: &str) -> bool {
    !tok.is_empty()
        && tok.bytes().all(|b| {
            b.is_ascii_alphanumeric()
                || matches!(b, b'-' | b'.' | b'_' | b'~' | b'+' | b'/' | b'=')
        })
}

/// Validate RFC 9110 HTTP header field-name (`1*tchar`, no whitespace before `:`).
fn is_valid_header_name(name: &str) -> bool {
    !name.is_empty()
        && name.bytes().all(|b| {
            b.is_ascii_alphanumeric()
                || matches!(
                    b,
                    b'!' | b'#'
                        | b'$'
                        | b'%'
                        | b'&'
                        | b'\''
                        | b'*'
                        | b'+'
                        | b'-'
                        | b'.'
                        | b'^'
                        | b'_'
                        | b'`'
                        | b'|'
                        | b'~'
                )
        })
}

fn remaining_timeout(deadline: Instant) -> std::io::Result<Duration> {
    let now = Instant::now();
    if now >= deadline {
        return Err(std::io::Error::new(
            std::io::ErrorKind::TimedOut,
            "request deadline exceeded",
        ));
    }
    Ok(deadline
        .saturating_duration_since(now)
        .max(Duration::from_millis(1)))
}

impl PoolServerHandle {
    /// Start a live HTTP/1.1 Signing Pool server with a freshly generated 256-bit OS-CSPRNG admin token.
    pub fn start(bind_addr: &str, engine: PoolEngine) -> std::io::Result<Self> {
        let token = hex::encode(try_random_bytes_32()?);
        Self::start_with_admin_token(bind_addr, engine, token)
    }

    /// Start a live HTTP/1.1 Signing Pool server with a caller-supplied operator admin token.
    pub fn start_with_admin_token(
        bind_addr: &str,
        engine: PoolEngine,
        admin_token: String,
    ) -> std::io::Result<Self> {
        if admin_token.len() < 32 || !is_valid_bearer_token(&admin_token) {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                "admin_token must be at least 32 valid RFC 6750 bearer token characters",
            ));
        }
        let listener = TcpListener::bind(bind_addr)?;
        let addr = listener.local_addr()?;
        listener.set_nonblocking(true)?;

        let shutdown = Arc::new(AtomicBool::new(false));
        let shutdown_bg = Arc::clone(&shutdown);
        let engine_bg = engine.clone();
        let token_bg = Arc::new(admin_token.clone());
        let active_conns = Arc::new(AtomicUsize::new(0));
        let active_conns_bg = Arc::clone(&active_conns);

        let join_handle = thread::Builder::new()
            .name("pool-accept".into())
            .spawn(move || {
                while !shutdown_bg.load(Ordering::Relaxed) {
                    match listener.accept() {
                        Ok((mut stream, _peer)) => {
                            let prev = active_conns_bg.fetch_add(1, Ordering::AcqRel);
                            if prev >= MAX_CONCURRENT_CONNECTIONS {
                                active_conns_bg.fetch_sub(1, Ordering::AcqRel);
                                let _ = stream.set_nonblocking(false);
                                let _ = stream.set_write_timeout(Some(Duration::from_secs(2)));
                                let _ = write_json_raw(
                                    &mut stream,
                                    503,
                                    "Service Unavailable",
                                    &ErrorResponse {
                                        error: "server at max concurrent connections".into(),
                                    },
                                );
                                continue;
                            }
                            let eng = engine_bg.clone();
                            let tok = Arc::clone(&token_bg);
                            let guard = ConnGuard {
                                counter: Arc::clone(&active_conns_bg),
                            };
                            let spawn_res = thread::Builder::new()
                                .name("pool-worker".into())
                                .spawn(move || {
                                    let _guard = guard;
                                    let _ = handle_connection(stream, &eng, &tok);
                                });
                            if let Err(e) = spawn_res {
                                // `guard` was moved into closure only if spawned? No, moved into closure
                                // which was dropped on Err, so `ConnGuard::drop` decrements active_conns!
                                eprintln!("[pool-server] failed to spawn worker thread: {}", e);
                                thread::sleep(Duration::from_millis(25));
                            }
                        }
                        Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                            thread::sleep(Duration::from_millis(5));
                        }
                        Err(e) => {
                            eprintln!("[pool-server] accept error (backing off): {}", e);
                            thread::sleep(Duration::from_millis(25));
                        }
                    }
                }
            })?;

        Ok(Self {
            addr,
            engine,
            admin_token,
            shutdown,
            active_conns,
            join_handle: Some(join_handle),
        })
    }

    pub fn base_url(&self) -> String {
        format!("http://{}", self.addr)
    }

    /// Operator bearer token required on `POST /v1/admin/*`.
    pub fn admin_token(&self) -> &str {
        &self.admin_token
    }

    fn shutdown_and_drain(&mut self) {
        self.shutdown.store(true, Ordering::Relaxed);
        if let Some(h) = self.join_handle.take() {
            let _ = h.join();
        }
        let drain_until = Instant::now() + SHUTDOWN_DRAIN_TIMEOUT;
        while self.active_conns.load(Ordering::Acquire) > 0 && Instant::now() < drain_until {
            thread::sleep(Duration::from_millis(5));
        }
    }

    pub fn stop(mut self) {
        self.shutdown_and_drain();
    }
}

impl Drop for PoolServerHandle {
    fn drop(&mut self) {
        self.shutdown_and_drain();
    }
}

/// Read a single `\n`-terminated line up to `max_bytes`, applying remaining absolute `deadline`
/// timeout before every underlying blocking socket read so slow-loris trickles cannot bypass it!
fn read_line_bounded_with_deadline(
    reader: &mut BufReader<TcpStream>,
    max_bytes: usize,
    deadline: Instant,
) -> std::io::Result<Option<String>> {
    let mut buf = Vec::new();
    loop {
        let rem = remaining_timeout(deadline)?;
        reader.get_ref().set_read_timeout(Some(rem))?;
        let avail = reader.fill_buf()?;
        if avail.is_empty() {
            if buf.is_empty() {
                return Ok(None);
            }
            return Err(std::io::Error::new(
                std::io::ErrorKind::UnexpectedEof,
                "truncated HTTP header line",
            ));
        }
        if let Some(pos) = avail.iter().position(|&b| b == b'\n') {
            let take = pos + 1;
            if buf.len() + take > max_bytes {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    "HTTP line exceeds limit",
                ));
            }
            buf.extend_from_slice(&avail[..take]);
            reader.consume(take);
            let s = String::from_utf8(buf).map_err(|_| {
                std::io::Error::new(std::io::ErrorKind::InvalidData, "non-UTF8 HTTP header")
            })?;
            return Ok(Some(s));
        } else {
            let take = avail.len();
            if buf.len() + take > max_bytes {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    "HTTP line exceeds limit",
                ));
            }
            buf.extend_from_slice(avail);
            reader.consume(take);
        }
    }
}

/// Read exactly `buf.len()` bytes while applying the remaining absolute `deadline` on EVERY read!
fn read_exact_with_deadline(
    reader: &mut BufReader<TcpStream>,
    buf: &mut [u8],
    deadline: Instant,
) -> std::io::Result<()> {
    let mut offset = 0;
    while offset < buf.len() {
        let rem = remaining_timeout(deadline)?;
        reader.get_ref().set_read_timeout(Some(rem))?;
        let n = reader.read(&mut buf[offset..])?;
        if n == 0 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::UnexpectedEof,
                "truncated request body",
            ));
        }
        offset += n;
    }
    Ok(())
}

/// Constant-time byte-slice comparison for operator bearer tokens.
fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff: u8 = 0;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

fn is_timeout_err(e: &std::io::Error) -> bool {
    matches!(
        e.kind(),
        std::io::ErrorKind::TimedOut | std::io::ErrorKind::WouldBlock
    )
}

fn handle_connection(
    mut stream: TcpStream,
    engine: &PoolEngine,
    admin_token: &str,
) -> std::io::Result<()> {
    let deadline = Instant::now() + REQUEST_DEADLINE;
    stream.set_nonblocking(false)?;
    let rem = remaining_timeout(deadline)?;
    stream.set_read_timeout(Some(rem))?;
    stream.set_write_timeout(Some(rem))?;

    let mut reader = BufReader::new(stream.try_clone()?);
    let request_line = match read_line_bounded_with_deadline(&mut reader, MAX_LINE_BYTES, deadline) {
        Ok(Some(line)) => line,
        Ok(None) => return Ok(()),
        Err(ref e) if is_timeout_err(e) => {
            return write_json_best_effort(
                &mut stream,
                408,
                "Request Timeout",
                &ErrorResponse {
                    error: "request line deadline exceeded".into(),
                },
            );
        }
        Err(e) if e.kind() == std::io::ErrorKind::InvalidData => {
            return write_json_deadline(
                &mut stream,
                deadline,
                431,
                "Request Header Fields Too Large",
                &ErrorResponse {
                    error: e.to_string(),
                },
            );
        }
        Err(_) => {
            return write_json_deadline(
                &mut stream,
                deadline,
                400,
                "Bad Request",
                &ErrorResponse {
                    error: "malformed or truncated request line".into(),
                },
            );
        }
    };

    let parts: Vec<&str> = request_line.trim().split_whitespace().collect();
    if parts.len() != 3 || !parts[2].starts_with("HTTP/1.") {
        return write_json_deadline(
            &mut stream,
            deadline,
            400,
            "Bad Request",
            &ErrorResponse {
                error: "malformed HTTP/1.x request line".into(),
            },
        );
    }
    let method = parts[0];
    let path = parts[1].split('?').next().unwrap_or(parts[1]);

    // Strictly parse headers with bounded count, bounded total bytes, strict RFC 9110 syntax,
    // single Authorization header, and per-read absolute deadline enforcement.
    let mut content_length: Option<usize> = None;
    let mut seen_auth_header = false;
    let mut auth_bearer: Option<String> = None;
    let mut header_bytes: usize = request_line.len();
    let mut header_count: usize = 0;

    loop {
        let line = match read_line_bounded_with_deadline(&mut reader, MAX_LINE_BYTES, deadline) {
            Ok(Some(l)) => l,
            Ok(None) => {
                return write_json_deadline(
                    &mut stream,
                    deadline,
                    400,
                    "Bad Request",
                    &ErrorResponse {
                        error: "premature EOF before end of headers".into(),
                    },
                );
            }
            Err(ref e) if is_timeout_err(e) => {
                return write_json_best_effort(
                    &mut stream,
                    408,
                    "Request Timeout",
                    &ErrorResponse {
                        error: "request header deadline exceeded".into(),
                    },
                );
            }
            Err(_) => {
                return write_json_deadline(
                    &mut stream,
                    deadline,
                    431,
                    "Request Header Fields Too Large",
                    &ErrorResponse {
                        error: "header line exceeds limit".into(),
                    },
                );
            }
        };
        if line == "\r\n" || line == "\n" {
            break;
        }
        header_count += 1;
        header_bytes += line.len();
        if header_count > MAX_HEADERS || header_bytes > MAX_HEADER_BYTES {
            return write_json_deadline(
                &mut stream,
                deadline,
                431,
                "Request Header Fields Too Large",
                &ErrorResponse {
                    error: "headers exceed limit".into(),
                },
            );
        }
        let Some((name, val)) = line.split_once(':') else {
            return write_json_deadline(
                &mut stream,
                deadline,
                400,
                "Bad Request",
                &ErrorResponse {
                    error: "malformed header line".into(),
                },
            );
        };
        if !is_valid_header_name(name) {
            return write_json_deadline(
                &mut stream,
                deadline,
                400,
                "Bad Request",
                &ErrorResponse {
                    error: "invalid header field-name syntax".into(),
                },
            );
        }
        let val = val.trim();
        if name.eq_ignore_ascii_case("transfer-encoding") {
            return write_json_deadline(
                &mut stream,
                deadline,
                501,
                "Not Implemented",
                &ErrorResponse {
                    error: "Transfer-Encoding is not supported".into(),
                },
            );
        }
        if name.eq_ignore_ascii_case("content-length") {
            if val.is_empty() || !val.bytes().all(|b| b.is_ascii_digit()) {
                return write_json_deadline(
                    &mut stream,
                    deadline,
                    400,
                    "Bad Request",
                    &ErrorResponse {
                        error: "invalid Content-Length".into(),
                    },
                );
            }
            let parsed = match val.parse::<usize>() {
                Ok(n) => n,
                Err(_) => {
                    return write_json_deadline(
                        &mut stream,
                        deadline,
                        400,
                        "Bad Request",
                        &ErrorResponse {
                            error: "invalid Content-Length".into(),
                        },
                    );
                }
            };
            if let Some(prev) = content_length {
                if prev != parsed {
                    return write_json_deadline(
                        &mut stream,
                        deadline,
                        400,
                        "Bad Request",
                        &ErrorResponse {
                            error: "conflicting Content-Length headers".into(),
                        },
                    );
                }
            }
            content_length = Some(parsed);
        } else if name.eq_ignore_ascii_case("authorization") {
            if seen_auth_header {
                return write_json_deadline(
                    &mut stream,
                    deadline,
                    400,
                    "Bad Request",
                    &ErrorResponse {
                        error: "duplicate Authorization header".into(),
                    },
                );
            }
            seen_auth_header = true;
            if let Some((scheme, rest)) = val.split_once(|c: char| c == ' ' || c == '\t') {
                let tok = rest.trim();
                if scheme.eq_ignore_ascii_case("bearer") && is_valid_bearer_token(tok) {
                    auth_bearer = Some(tok.to_string());
                }
            }
        }
    }

    let body_len = content_length.unwrap_or(0);
    if body_len > MAX_BODY_BYTES {
        return write_json_deadline(
            &mut stream,
            deadline,
            413,
            "Payload Too Large",
            &ErrorResponse {
                error: "body exceeds 4 MiB limit".into(),
            },
        );
    }

    let mut body = vec![0u8; body_len];
    if body_len > 0 {
        if let Err(e) = read_exact_with_deadline(&mut reader, &mut body, deadline) {
            if is_timeout_err(&e) {
                return write_json_best_effort(
                    &mut stream,
                    408,
                    "Request Timeout",
                    &ErrorResponse {
                        error: "request body deadline exceeded".into(),
                    },
                );
            }
            return write_json_deadline(
                &mut stream,
                deadline,
                400,
                "Bad Request",
                &ErrorResponse {
                    error: "truncated request body".into(),
                },
            );
        }
    }

    // Re-check absolute deadline immediately before dispatching to engine!
    if Instant::now() >= deadline {
        return write_json_best_effort(
            &mut stream,
            408,
            "Request Timeout",
            &ErrorResponse {
                error: "request deadline exceeded before dispatch".into(),
            },
        );
    }

    let is_admin = auth_bearer
        .as_deref()
        .map(|t| ct_eq(t.as_bytes(), admin_token.as_bytes()))
        .unwrap_or(false);

    route_request(&mut stream, deadline, engine, method, path, &body, is_admin)
}

fn route_request(
    stream: &mut TcpStream,
    deadline: Instant,
    engine: &PoolEngine,
    method: &str,
    path: &str,
    body: &[u8],
    is_admin: bool,
) -> std::io::Result<()> {
    match (method, path) {
        ("GET", "/v1/info") => match engine.try_info() {
            Ok(info) => write_json_deadline(stream, deadline, 200, "OK", &info),
            Err(e) => write_engine_err(stream, deadline, e),
        },
        ("POST", "/v1/round1") => {
            let req: Round1Request = match serde_json::from_slice(body) {
                Ok(r) => r,
                Err(e) => {
                    return write_json_deadline(
                        stream,
                        deadline,
                        400,
                        "Bad Request",
                        &ErrorResponse {
                            error: format!("invalid JSON: {}", e),
                        },
                    );
                }
            };
            match engine.submit_round1(&req) {
                Ok(resp) => write_json_deadline(stream, deadline, 200, "OK", &resp),
                Err(e) => write_engine_err(stream, deadline, e),
            }
        }
        ("POST", "/v1/admin/close-round1") => {
            if !is_admin {
                return write_json_deadline(
                    stream,
                    deadline,
                    401,
                    "Unauthorized",
                    &ErrorResponse {
                        error: "missing or invalid operator Authorization Bearer token".into(),
                    },
                );
            }
            match engine.close_round1() {
                Ok(resp) => write_json_deadline(stream, deadline, 200, "OK", &resp),
                Err(e) => write_engine_err(stream, deadline, e),
            }
        }
        ("POST", "/v1/round2") => {
            let req: Round2Request = match serde_json::from_slice(body) {
                Ok(r) => r,
                Err(e) => {
                    return write_json_deadline(
                        stream,
                        deadline,
                        400,
                        "Bad Request",
                        &ErrorResponse {
                            error: format!("invalid JSON: {}", e),
                        },
                    );
                }
            };
            match engine.submit_round2(&req) {
                Ok(resp) => write_json_deadline(stream, deadline, 200, "OK", &resp),
                Err(e) => write_engine_err(stream, deadline, e),
            }
        }
        ("POST", "/v1/admin/finalize") => {
            if !is_admin {
                return write_json_deadline(
                    stream,
                    deadline,
                    401,
                    "Unauthorized",
                    &ErrorResponse {
                        error: "missing or invalid operator Authorization Bearer token".into(),
                    },
                );
            }
            match engine.finalize() {
                Ok(art) => write_preencoded_json_deadline(stream, deadline, 200, "OK", &art.response_json),
                Err(e) => write_engine_err(stream, deadline, e),
            }
        }
        ("GET", "/v1/result") => match engine.finalized_result_json() {
            Ok(bytes) => write_preencoded_json_deadline(stream, deadline, 200, "OK", &bytes),
            Err(e) => write_engine_err(stream, deadline, e),
        },
        ("GET", p) => {
            if let Some(mid) = p
                .strip_prefix("/v1/epoch/")
                .and_then(|rest| rest.strip_suffix("/proof"))
            {
                if mid.is_empty() || mid.contains('/') {
                    return write_json_deadline(
                        stream,
                        deadline,
                        400,
                        "Bad Request",
                        &ErrorResponse {
                            error: "invalid epoch index".into(),
                        },
                    );
                }
                let Ok(idx) = mid.parse::<u32>() else {
                    return write_json_deadline(
                        stream,
                        deadline,
                        400,
                        "Bad Request",
                        &ErrorResponse {
                            error: "invalid epoch index".into(),
                        },
                    );
                };
                return match engine.epoch_proof(idx) {
                    Ok(resp) => write_json_deadline(stream, deadline, 200, "OK", &resp),
                    Err(e) => write_engine_err(stream, deadline, e),
                };
            }
            if let Some(mid) = p
                .strip_prefix("/v1/round1/")
                .and_then(|rest| rest.strip_suffix("/proof"))
            {
                if mid.is_empty() || mid.contains('/') {
                    return write_json_deadline(
                        stream,
                        deadline,
                        400,
                        "Bad Request",
                        &ErrorResponse {
                            error: "invalid epoch index".into(),
                        },
                    );
                }
                let Ok(idx) = mid.parse::<u32>() else {
                    return write_json_deadline(
                        stream,
                        deadline,
                        400,
                        "Bad Request",
                        &ErrorResponse {
                            error: "invalid epoch index".into(),
                        },
                    );
                };
                return match engine.round1_proof(idx) {
                    Ok(resp) => write_json_deadline(stream, deadline, 200, "OK", &resp),
                    Err(e) => write_engine_err(stream, deadline, e),
                };
            }
            write_json_deadline(
                stream,
                deadline,
                404,
                "Not Found",
                &ErrorResponse {
                    error: format!("unknown route {} {}", method, path),
                },
            )
        }
        _ => write_json_deadline(
            stream,
            deadline,
            404,
            "Not Found",
            &ErrorResponse {
                error: format!("unknown route {} {}", method, path),
            },
        ),
    }
}

fn write_engine_err(
    stream: &mut TcpStream,
    deadline: Instant,
    err: EngineError,
) -> std::io::Result<()> {
    let (code, reason) = err.http_status();
    write_json_deadline(
        stream,
        deadline,
        code,
        reason,
        &ErrorResponse {
            error: err.to_string(),
        },
    )
}

fn write_preencoded_json_deadline(
    stream: &mut TcpStream,
    deadline: Instant,
    status: u16,
    reason: &str,
    body: &[u8],
) -> std::io::Result<()> {
    let rem = remaining_timeout(deadline)?;
    stream.set_write_timeout(Some(rem))?;
    let header = format!(
        "HTTP/1.1 {} {}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        status,
        reason,
        body.len()
    );
    stream.write_all(header.as_bytes())?;
    stream.write_all(body)?;
    stream.flush()
}

fn write_json_deadline<T: Serialize>(
    stream: &mut TcpStream,
    deadline: Instant,
    status: u16,
    reason: &str,
    payload: &T,
) -> std::io::Result<()> {
    let body = serde_json::to_vec(payload)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::Other, e))?;
    write_preencoded_json_deadline(stream, deadline, status, reason, &body)
}

fn write_json_best_effort<T: Serialize>(
    stream: &mut TcpStream,
    status: u16,
    reason: &str,
    payload: &T,
) -> std::io::Result<()> {
    let _ = stream.set_write_timeout(Some(Duration::from_secs(1)));
    write_json_raw(stream, status, reason, payload)
}

fn write_json_raw<T: Serialize>(
    stream: &mut TcpStream,
    status: u16,
    reason: &str,
    payload: &T,
) -> std::io::Result<()> {
    let body = serde_json::to_vec(payload)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::Other, e))?;
    let header = format!(
        "HTTP/1.1 {} {}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        status,
        reason,
        body.len()
    );
    stream.write_all(header.as_bytes())?;
    stream.write_all(&body)?;
    stream.flush()
}
