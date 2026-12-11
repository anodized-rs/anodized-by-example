//! Scalar models and contracts. Indexing contracts exercise a concrete read or
//! write because Aeneas cannot translate the postcondition on a returned borrow.
//! Contract sources: `Proofs/Backend/Serial/U64/Scalar/{name}.lean`.

use anodized::{arithmetic::int, spec};

use super::{bounded, limbs};
use crate::scalar::Scalar52;

pub use crate::scalar::ops::{conditional_add_l, shr1_assign};

pub fn value(x: &Scalar52) -> int {
    limbs(&x.0, 52)
}

pub fn limbs_lt(x: &Scalar52, bits: u32) -> bool {
    bounded(&x.0, bits)
}

#[spec(ensures: |r| [value(&r) == int::from(0), limbs_lt(&r, 52)])]
pub fn zero() -> Scalar52 {
    Scalar52::ZERO
}

#[spec(requires: index < 5, ensures: |r| r == a.0[index])]
pub fn index(a: &Scalar52, index: usize) -> u64 {
    a[index]
}

/// Concrete write through `IndexMut`; the returned state describes its lens.
#[spec(
    requires: index < 5,
    ensures: |r| updated_limb(&r, &a, index, new),
)]
pub fn index_mut(a: Scalar52, index: usize, new: u64) -> Scalar52 {
    let mut r = a;
    r[index] = new;
    r
}

pub fn updated_limb(r: &Scalar52, a: &Scalar52, index: usize, new: u64) -> bool {
    for i in 0..5 {
        if r.0[i] != if i == index { new } else { a.0[i] } {
            return false;
        }
    }
    true
}
