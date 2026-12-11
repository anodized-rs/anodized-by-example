//! Mathematical models and re-exports of specified scalar operations.
//! Contract sources: `Proofs/Backend/Serial/U64/Scalar/{name}.lean`.

use anodized::arithmetic::int;

use super::{bounded, limbs};
use crate::scalar::Scalar52;

pub use crate::scalar::constant_specs::*;
pub use crate::scalar::indexing::*;
pub use crate::scalar::ops::*;

pub fn value(x: &Scalar52) -> int {
    limbs(&x.0, 52)
}

pub fn limbs_lt(x: &Scalar52, bits: u32) -> bool {
    bounded(&x.0, bits)
}

pub fn updated_limb(r: &Scalar52, a: &Scalar52, index: usize, new: u64) -> bool {
    for i in 0..5 {
        if r.0[i] != if i == index { new } else { a.0[i] } {
            return false;
        }
    }
    true
}
