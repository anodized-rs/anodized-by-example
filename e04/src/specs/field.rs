//! Specified adapters for const functions, external traits, and mutable state.
//! Each adapter calls the original operation and returns any updated state.
//! Contract sources: `Proofs/Backend/Serial/U64/Field/{name}.lean`.

use anodized::{arithmetic::int, spec};
use subtle::{Choice, ConditionallyNegatable, ConditionallySelectable};

use super::{bounded, bytes, limbs, p, pow2};
use crate::field::FieldElement51;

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
    requires: [limbs_lt(a, 54), limbs_lt(b, 54)],
    ensures: |r| limb_sum(&r, a, b),
)]
pub fn add(a: &FieldElement51, b: &FieldElement51) -> FieldElement51 {
    a + b
}

#[spec(
    requires: [limbs_lt(&a, 54), limbs_lt(b, 54)],
    ensures: |r| limb_sum(&r, &a, b),
)]
pub fn add_assign(a: FieldElement51, b: &FieldElement51) -> FieldElement51 {
    let mut r = a;
    r += b;
    r
}

#[spec(
    requires: [limbs_lt(a, 54), limbs_lt(b, 54)],
    ensures: |r| [(value(&r) + value(b)) % p() == value(a) % p(), limbs_lt(&r, 52)],
)]
pub fn sub(a: &FieldElement51, b: &FieldElement51) -> FieldElement51 {
    a - b
}

#[spec(
    requires: [limbs_lt(&a, 54), limbs_lt(b, 54)],
    ensures: |r| [(value(&r) + value(b)) % p() == value(&a) % p(), limbs_lt(&r, 52)],
)]
pub fn sub_assign(a: FieldElement51, b: &FieldElement51) -> FieldElement51 {
    let mut r = a;
    r -= b;
    r
}

#[spec(
    requires: [limbs_lt(a, 54), limbs_lt(b, 54)],
    ensures: |r| [value(&r) % p() == value(a) * value(b) % p(), limbs_lt(&r, 52)],
)]
pub fn mul(a: &FieldElement51, b: &FieldElement51) -> FieldElement51 {
    a * b
}

#[spec(
    requires: [limbs_lt(&a, 54), limbs_lt(b, 54)],
    ensures: |r| [value(&r) % p() == value(&a) * value(b) % p(), limbs_lt(&r, 52)],
)]
pub fn mul_assign(a: FieldElement51, b: &FieldElement51) -> FieldElement51 {
    let mut r = a;
    r *= b;
    r
}

#[spec(
    requires: limbs_lt(a, 54),
    ensures: |r| [(value(&r) + value(a)) % p() == int::from(0), limbs_lt(&r, 52)],
)]
pub fn neg(a: &FieldElement51) -> FieldElement51 {
    -a
}

#[spec(
    requires: limbs_lt(&a, 54),
    ensures: |r| [(value(&r) + value(&a)) % p() == int::from(0), limbs_lt(&r, 52)],
)]
pub fn negate(a: FieldElement51) -> FieldElement51 {
    let mut r = a;
    r.negate();
    r
}

#[spec(
    requires: choice.unwrap_u8() <= 1,
    ensures: |r| if choice.unwrap_u8() == 0 { same(&r, a) } else { same(&r, b) },
)]
pub fn conditional_select(
    a: &FieldElement51,
    b: &FieldElement51,
    choice: Choice,
) -> FieldElement51 {
    FieldElement51::conditional_select(a, b, choice)
}

#[spec(
    requires: choice.unwrap_u8() <= 1,
    ensures: |r| if choice.unwrap_u8() == 0 { same(&r, &a) } else { same(&r, b) },
)]
pub fn conditional_assign(a: FieldElement51, b: &FieldElement51, choice: Choice) -> FieldElement51 {
    let mut r = a;
    r.conditional_assign(b, choice);
    r
}

#[spec(
    requires: choice.unwrap_u8() <= 1,
    ensures: |(ra, rb)| if choice.unwrap_u8() == 0 {
        same(&ra, &a) && same(&rb, &b)
    } else {
        same(&ra, &b) && same(&rb, &a)
    },
)]
pub fn conditional_swap(
    a: FieldElement51,
    b: FieldElement51,
    choice: Choice,
) -> (FieldElement51, FieldElement51) {
    let (mut ra, mut rb) = (a, b);
    FieldElement51::conditional_swap(&mut ra, &mut rb, choice);
    (ra, rb)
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
