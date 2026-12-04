//! Executable mathematical models for the fork's `Proofs/Backend/Serial/U64`
//! contracts. Values are nonnegative unbounded integers; `%` therefore agrees
//! with Lean's natural-number remainder. These helpers do not use backend
//! arithmetic to compute their answers.

use anodized::arithmetic::int;

pub mod field;
pub mod scalar;

#[cfg(test)]
mod tests;

/// `2^n`, without machine-integer overflow.
pub fn pow2(n: u32) -> int {
    let mut r = int::from(1);
    for _ in 0..n {
        r *= 2;
    }
    r
}

/// Field modulus `p = 2^255 - 19`.
pub fn p() -> int {
    pow2(255) - 19
}

/// Scalar order `L = 2^252 + 27742317777372353535851937790883648493`.
pub fn l() -> int {
    pow2(252) + int::from(27742317777372353535851937790883648493u128)
}

/// Montgomery radix `R = 2^260` (not its residue `constants::R`).
pub fn radix() -> int {
    pow2(260)
}

/// Little-endian evaluation, allowing limbs larger than the radix.
pub fn limbs(limbs: &[u64], bits: u32) -> int {
    let mut r = int::from(0);
    let mut weight = int::from(1);
    let base = pow2(bits);
    for i in 0..limbs.len() {
        r = r + weight.clone() * int::from(limbs[i]);
        weight = weight * base.clone();
    }
    r
}

/// Evaluation of unreduced scalar product coefficients in radix `2^52`.
pub fn wide(limbs: &[u128; 9]) -> int {
    let mut r = int::from(0);
    let mut weight = int::from(1);
    let base = pow2(52);
    for i in 0..9 {
        r = r + weight.clone() * int::from(limbs[i]);
        weight = weight * base.clone();
    }
    r
}

pub fn bytes(bytes: &[u8]) -> int {
    let mut r = int::from(0);
    let mut weight = int::from(1);
    for i in 0..bytes.len() {
        r = r + weight.clone() * int::from(bytes[i]);
        weight *= 256;
    }
    r
}

pub fn bounded(limbs: &[u64; 5], bits: u32) -> bool {
    let bound = pow2(bits);
    for i in 0..5 {
        if int::from(limbs[i]) >= bound {
            return false;
        }
    }
    true
}

pub fn wide_bounded(limbs: &[u128; 9], bits: u32) -> bool {
    let bound = pow2(bits);
    for i in 0..9 {
        if int::from(limbs[i]) >= bound {
            return false;
        }
    }
    true
}

/// `x^(2^k) mod p`, evaluated by modular squaring to avoid constructing an
/// integer with exponentially many bits. This is the equation in `Pow2k.lean`.
pub fn repeated_square(x: int, k: u32) -> int {
    let modulus = p();
    let mut r = x % modulus.clone();
    for _ in 0..k {
        r = r.clone() * r % modulus.clone();
    }
    r
}
