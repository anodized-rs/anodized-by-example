//! Constant constructors and their executable contracts.

use super::FieldElement51;
use crate::specs::{
    bytes,
    field::{limbs_lt, value},
    pow2,
};
use anodized::spec;

// Keep const operations outside the impl instrumented by Anodized 0.8:
// its generated contract closures cannot be evaluated in const functions.
impl FieldElement51 {
    pub(crate) const fn from_limbs(limbs: [u64; 5]) -> FieldElement51 {
        FieldElement51(limbs)
    }
}

#[spec(ensures: |r| r.0 == input)]
pub fn from_limbs(input: [u64; 5]) -> FieldElement51 {
    FieldElement51::from_limbs(input)
}

impl FieldElement51 {
    /// Load a `FieldElement51` from the low 255 bits of a 256-bit
    /// input.
    ///
    /// # Warning
    ///
    /// This function does not check that the input used the canonical
    /// representative.  It masks the high bit, but it will happily
    /// decode 2^255 - 18 to 1.  Applications that require a canonical
    /// encoding of every field element should decode, re-encode to
    /// the canonical encoding, and check that the input was
    /// canonical.
    ///
    /// # Postcondition
    /// The limbs of the output are all < 2^51
    #[rustfmt::skip] // keep alignment of bit shifts
    pub const fn from_bytes(bytes: &[u8; 32]) -> FieldElement51 {
        const fn load8_at(input: &[u8], i: usize) -> u64 {
               (input[i] as u64)
            | ((input[i + 1] as u64) << 8)
            | ((input[i + 2] as u64) << 16)
            | ((input[i + 3] as u64) << 24)
            | ((input[i + 4] as u64) << 32)
            | ((input[i + 5] as u64) << 40)
            | ((input[i + 6] as u64) << 48)
            | ((input[i + 7] as u64) << 56)
        }

        let low_51_bit_mask = (1u64 << 51) - 1;
        FieldElement51(
        // load bits [  0, 64), no shift
        [  load8_at(bytes,  0)        & low_51_bit_mask
        // load bits [ 48,112), shift to [ 51,112)
        , (load8_at(bytes,  6) >>  3) & low_51_bit_mask
        // load bits [ 96,160), shift to [102,160)
        , (load8_at(bytes, 12) >>  6) & low_51_bit_mask
        // load bits [152,216), shift to [153,216)
        , (load8_at(bytes, 19) >>  1) & low_51_bit_mask
        // load bits [192,256), shift to [204,112)
        , (load8_at(bytes, 24) >> 12) & low_51_bit_mask
        ])
    }
}

#[spec(ensures: |r| [value(&r) == bytes(input) % pow2(255), limbs_lt(&r, 51)])]
pub fn from_bytes(input: &[u8; 32]) -> FieldElement51 {
    FieldElement51::from_bytes(input)
}
