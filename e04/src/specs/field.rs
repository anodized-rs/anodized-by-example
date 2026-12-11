//! Mathematical models and re-exports of specified field operations.
//! Specs follow `Proofs/Backend/Serial/U64/Field/{name}.lean`.

use anodized::arithmetic::int;

use super::{bounded, limbs};
use crate::field::FieldElement51;

pub use crate::field::{
    add, add_assign, conditional_assign, conditional_negate, conditional_select, conditional_swap,
    from_bytes, from_limbs, minus_one, mul, mul_assign, neg, negate, one, sub, sub_assign, zero,
};

pub fn value(x: &FieldElement51) -> int {
    limbs(&x.0, 51)
}

pub fn limbs_lt(x: &FieldElement51, bits: u32) -> bool {
    bounded(&x.0, bits)
}

pub fn same(a: &FieldElement51, b: &FieldElement51) -> bool {
    a.0 == b.0
}

/// `Add` and `AddAssign` specify exact limbwise addition, without reduction.
pub fn limb_sum(r: &FieldElement51, a: &FieldElement51, b: &FieldElement51) -> bool {
    for i in 0..5 {
        if int::from(r.0[i]) != int::from(a.0[i]) + int::from(b.0[i]) {
            return false;
        }
    }
    true
}
