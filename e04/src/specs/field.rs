//! Field models and specifications for constants and external operations.
//! Contract sources: `Proofs/Backend/Serial/U64/Field/{name}.lean`.

use anodized::{arithmetic::int, spec};
use subtle::{Choice, ConditionallyNegatable};

use super::{bounded, bytes, limbs, p, pow2};
use crate::field::FieldElement51;

pub use crate::field::ops::{
    add, add_assign, conditional_assign, conditional_select, conditional_swap, mul, mul_assign, neg,
    negate, sub, sub_assign,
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

#[spec(ensures: |r| r.0 == input)]
pub fn from_limbs(input: [u64; 5]) -> FieldElement51 {
    FieldElement51::from_limbs(input)
}

#[spec(ensures: |r| [value(&r) == bytes(input) % pow2(255), limbs_lt(&r, 51)])]
pub fn from_bytes(input: &[u8; 32]) -> FieldElement51 {
    FieldElement51::from_bytes(input)
}

#[spec(
    requires: [limbs_lt(&a, 54), choice.unwrap_u8() <= 1],
    ensures: |r| if choice.unwrap_u8() == 0 { same(&r, &a) } else {
        (value(&r) + value(&a)) % p() == int::from(0) && limbs_lt(&r, 52)
    },
)]
pub fn conditional_negate(a: FieldElement51, choice: Choice) -> FieldElement51 {
    let mut r = a;
    r.conditional_negate(choice);
    r
}

#[spec(ensures: |r| [value(&r) == int::from(0), limbs_lt(&r, 51)])]
pub fn zero() -> FieldElement51 {
    FieldElement51::ZERO
}

#[spec(ensures: |r| [value(&r) == int::from(1), limbs_lt(&r, 51)])]
pub fn one() -> FieldElement51 {
    FieldElement51::ONE
}

#[spec(ensures: |r| [value(&r) + 1 == p(), limbs_lt(&r, 51)])]
pub fn minus_one() -> FieldElement51 {
    FieldElement51::MINUS_ONE
}
