//! Adapters for stateful scalar operations and the zero constant.
//! Contract sources: `Proofs/Backend/Serial/U64/Scalar/{name}.lean`.

use anodized::{arithmetic::int, spec};
use subtle::Choice;

use super::{bounded, l, limbs, radix};
use crate::scalar::Scalar52;

pub fn value(x: &Scalar52) -> int {
    limbs(&x.0, 52)
}

pub fn limbs_lt(x: &Scalar52, bits: u32) -> bool {
    bounded(&x.0, bits)
}

#[spec(
    requires: limbs_lt(&a, 52),
    ensures: |(carry, r)| [
        2 * value(&r) + int::from(carry) == value(&a),
        carry < 2,
        limbs_lt(&r, 52),
    ],
)]
pub fn shr1_assign(a: Scalar52) -> (u64, Scalar52) {
    let mut r = a;
    let carry = r.shr1_assign();
    (carry, r)
}

#[spec(
    requires: [limbs_lt(&a, 52), condition.unwrap_u8() <= 1],
    ensures: |(_, r)| [
        if condition.unwrap_u8() == 0 { value(&r) == value(&a) }
        else { value(&r) == (value(&a) + l()) % radix() },
        limbs_lt(&r, 52),
    ],
)]
pub fn conditional_add_l(a: Scalar52, condition: Choice) -> (u64, Scalar52) {
    let mut r = a;
    let carry = r.conditional_add_l(condition);
    (carry, r)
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
