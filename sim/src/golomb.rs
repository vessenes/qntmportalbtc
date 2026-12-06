//! Canonical exact Golomb-Rice delta codec for sorted epoch UTXO indices.
//!
//! Unlike probabilistic Bloom/GCS filters, this codec is 100% lossless (0% false positives),
//! strictly canonical (rejects non-zero trailing padding or unsorted indices), and achieves
//! near-Shannon-optimal compression (~1.2 bytes/UTXO for 1M out of 180M UTXOs).

use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CodecError {
    UnsortedOrDuplicateIndex,
    IndexOutOfRange { index: u32, epoch_size: u32 },
    CountExceeded { count: usize, max: usize },
    TruncatedHeader,
    InvalidRiceParam(u8),
    UnexpectedEof,
    NonZeroTrailingBits,
    TrailingBytes,
}

impl fmt::Display for CodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self)
    }
}

impl std::error::Error for CodecError {}

/// Compute near-optimal Rice parameter `p` for `k` indices uniformly distributed in `[0, epoch_size)`.
/// For geometric distribution with mean gap `g = epoch_size / k`, optimal `p ≈ floor(log2(ln(2) * g))`.
pub fn optimal_rice_param(epoch_size: u32, count: usize) -> u8 {
    if count == 0 || epoch_size as usize <= count {
        return 0;
    }
    let avg_gap = (epoch_size as f64) / (count as f64);
    let scaled = (avg_gap * std::f64::consts::LN_2).max(1.0);
    let p = scaled.log2().floor() as i32;
    p.clamp(0, 30) as u8
}

/// Encode strictly increasing UTXO indices in `[0, epoch_size)` into a canonical byte stream.
/// Header: `epoch_size (4B LE) || count (4B LE) || p (1B)` followed by Golomb-Rice bitstream.
pub fn encode_indices(indices: &[u32], epoch_size: u32) -> Result<Vec<u8>, CodecError> {
    let count = indices.len();
    if count > epoch_size as usize {
        return Err(CodecError::IndexOutOfRange {
            index: count.min(u32::MAX as usize) as u32,
            epoch_size,
        });
    }
    let p = optimal_rice_param(epoch_size, count);

    let mut out = Vec::with_capacity(9 + count * ((p as usize + 3) / 8 + 1));
    out.extend_from_slice(&epoch_size.to_le_bytes());
    out.extend_from_slice(&(count as u32).to_le_bytes());
    out.push(p);

    let mut bw = BitWriter::new(&mut out);
    let mask = if p == 0 { 0u32 } else { (1u32 << p) - 1 };

    let mut prev_plus_one: u64 = 0;
    for &idx in indices {
        if idx >= epoch_size {
            return Err(CodecError::IndexOutOfRange {
                index: idx,
                epoch_size,
            });
        }
        let idx_u64 = idx as u64;
        if idx_u64 < prev_plus_one {
            return Err(CodecError::UnsortedOrDuplicateIndex);
        }
        let delta = (idx_u64 - prev_plus_one) as u32;
        prev_plus_one = idx_u64 + 1;

        let q = delta >> p;
        let r = delta & mask;

        // Unary quotient: `q` ones followed by a single `0` bit.
        bw.write_ones(q);
        bw.write_bit(false);
        // Binary remainder: `p` bits, MSB first.
        if p > 0 {
            bw.write_bits(r, p);
        }
    }
    bw.finish();
    Ok(out)
}

/// Decode and strictly validate a canonical Golomb-Rice encoded UTXO index list.
/// Delegates to `decode_indices_bounded` with `max_count = expected_epoch_size`.
pub fn decode_indices(bytes: &[u8], expected_epoch_size: u32) -> Result<Vec<u32>, CodecError> {
    decode_indices_bounded(bytes, expected_epoch_size, expected_epoch_size as usize)
}

/// Decode and strictly validate a canonical Golomb-Rice encoded UTXO index list while enforcing
/// `count <= max_count` from the 9-byte header BEFORE allocating memory or decoding any bits.
pub fn decode_indices_bounded(
    bytes: &[u8],
    expected_epoch_size: u32,
    max_count: usize,
) -> Result<Vec<u32>, CodecError> {
    if bytes.len() < 9 {
        return Err(CodecError::TruncatedHeader);
    }
    let epoch_size = u32::from_le_bytes(bytes[0..4].try_into().unwrap());
    let count = u32::from_le_bytes(bytes[4..8].try_into().unwrap()) as usize;
    let p = bytes[8];
    if epoch_size != expected_epoch_size {
        return Err(CodecError::IndexOutOfRange {
            index: epoch_size,
            epoch_size: expected_epoch_size,
        });
    }
    if p > 30 {
        return Err(CodecError::InvalidRiceParam(p));
    }
    if count > epoch_size as usize {
        return Err(CodecError::IndexOutOfRange {
            index: count.min(u32::MAX as usize) as u32,
            epoch_size,
        });
    }
    if count > max_count {
        return Err(CodecError::CountExceeded {
            count,
            max: max_count,
        });
    }

    // Each encoded index consumes at least (1 + p) bits; reject impossible counts before allocating!
    let payload_bits = (bytes.len() - 9).saturating_mul(8);
    let min_bits_per_entry = 1usize + (p as usize);
    let min_required_bits = count.saturating_mul(min_bits_per_entry);
    if min_required_bits > payload_bits {
        return Err(CodecError::UnexpectedEof);
    }

    let mut br = BitReader::new(&bytes[9..]);
    let mut indices = Vec::with_capacity(count.min(1_048_576));
    let mut prev_plus_one: u64 = 0;

    for i in 0..count {
        let remaining_after_this = (count - 1 - i) as u64;
        if prev_plus_one + remaining_after_this >= epoch_size as u64 {
            return Err(CodecError::IndexOutOfRange {
                index: prev_plus_one.min(u32::MAX as u64) as u32,
                epoch_size,
            });
        }
        // Maximum representable delta for this element leaving room for all remaining elements.
        let max_delta = (epoch_size as u64 - 1) - remaining_after_this - prev_plus_one;
        let max_q = max_delta >> p;

        let mut q: u64 = 0;
        loop {
            let bit = br.read_bit()?;
            if bit {
                q += 1;
                if q > max_q {
                    return Err(CodecError::IndexOutOfRange {
                        index: u32::MAX,
                        epoch_size,
                    });
                }
            } else {
                break;
            }
        }
        let r = if p > 0 { br.read_bits(p)? as u64 } else { 0 };
        let delta = (q << p) | r;
        let idx = prev_plus_one
            .checked_add(delta)
            .ok_or(CodecError::IndexOutOfRange {
                index: u32::MAX,
                epoch_size,
            })?;
        if idx >= epoch_size as u64 {
            return Err(CodecError::IndexOutOfRange {
                index: idx.min(u32::MAX as u64) as u32,
                epoch_size,
            });
        }
        indices.push(idx as u32);
        prev_plus_one = idx + 1;
    }

    br.verify_canonical_end()?;
    Ok(indices)
}

struct BitWriter<'a> {
    out: &'a mut Vec<u8>,
    cur: u8,
    bits_used: u8,
}

impl<'a> BitWriter<'a> {
    fn new(out: &'a mut Vec<u8>) -> Self {
        Self {
            out,
            cur: 0,
            bits_used: 0,
        }
    }

    #[inline]
    fn write_bit(&mut self, bit: bool) {
        self.cur = (self.cur << 1) | u8::from(bit);
        self.bits_used += 1;
        if self.bits_used == 8 {
            self.out.push(self.cur);
            self.cur = 0;
            self.bits_used = 0;
        }
    }

    #[inline]
    fn write_ones(&mut self, mut count: u32) {
        while count > 0 {
            let avail = (8 - self.bits_used) as u32;
            if count >= avail {
                if avail == 8 {
                    self.out.push(0xff);
                } else {
                    self.cur = (self.cur << avail) | ((1u8 << avail) - 1);
                    self.out.push(self.cur);
                }
                self.cur = 0;
                self.bits_used = 0;
                count -= avail;
            } else {
                self.cur = (self.cur << count) | ((1u8 << count) - 1);
                self.bits_used += count as u8;
                count = 0;
            }
        }
    }

    #[inline]
    fn write_bits(&mut self, value: u32, mut num_bits: u8) {
        while num_bits > 0 {
            let avail = 8 - self.bits_used;
            let take = num_bits.min(avail);
            let shift = num_bits - take;
            let chunk = ((value >> shift) & ((1u32 << take) - 1)) as u8;
            self.cur = if take == 8 {
                chunk
            } else {
                (self.cur << take) | chunk
            };
            self.bits_used += take;
            num_bits -= take;
            if self.bits_used == 8 {
                self.out.push(self.cur);
                self.cur = 0;
                self.bits_used = 0;
            }
        }
    }

    fn finish(self) {
        if self.bits_used > 0 {
            let padded = self.cur << (8 - self.bits_used);
            self.out.push(padded);
        }
    }
}

struct BitReader<'a> {
    data: &'a [u8],
    byte_pos: usize,
    bit_pos: u8, // 0..8, MSB first
}

impl<'a> BitReader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self {
            data,
            byte_pos: 0,
            bit_pos: 0,
        }
    }

    #[inline]
    fn read_bit(&mut self) -> Result<bool, CodecError> {
        if self.byte_pos >= self.data.len() {
            return Err(CodecError::UnexpectedEof);
        }
        let bit = (self.data[self.byte_pos] >> (7 - self.bit_pos)) & 1 == 1;
        self.bit_pos += 1;
        if self.bit_pos == 8 {
            self.bit_pos = 0;
            self.byte_pos += 1;
        }
        Ok(bit)
    }

    #[inline]
    fn read_bits(&mut self, mut num_bits: u8) -> Result<u32, CodecError> {
        let mut acc: u32 = 0;
        while num_bits > 0 {
            if self.byte_pos >= self.data.len() {
                return Err(CodecError::UnexpectedEof);
            }
            let avail = 8 - self.bit_pos;
            let take = num_bits.min(avail);
            let shift = avail - take;
            let mask = if take == 8 { 0xff } else { (1u8 << take) - 1 };
            let chunk = (self.data[self.byte_pos] >> shift) & mask;
            acc = (acc << take) | (chunk as u32);
            self.bit_pos += take;
            if self.bit_pos == 8 {
                self.bit_pos = 0;
                self.byte_pos += 1;
            }
            num_bits -= take;
        }
        Ok(acc)
    }

    fn verify_canonical_end(&mut self) -> Result<(), CodecError> {
        if self.bit_pos > 0 {
            let rem_bits = 8 - self.bit_pos;
            let mask = (1u8 << rem_bits) - 1;
            if (self.data[self.byte_pos] & mask) != 0 {
                return Err(CodecError::NonZeroTrailingBits);
            }
            self.byte_pos += 1;
            self.bit_pos = 0;
        }
        if self.byte_pos != self.data.len() {
            return Err(CodecError::TrailingBytes);
        }
        Ok(())
    }
}
