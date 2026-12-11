//! Value-returning implementations of in-place scalar operations.
use super::Scalar52;
use crate::{
    constants,
    specs::{
        l, radix,
        scalar::{limbs_lt, value},
    },
};
use anodized::{arithmetic::int, spec};
use subtle::{Choice, ConditionallySelectable};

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
    let mut carry: u64 = 0;
    let mask = (1u64 << 52) - 1;

    for i in 0..5 {
        let addend = u64::conditional_select(&0, &constants::L[i], condition);
        carry = (carry >> 52) + r[i] + addend;
        r[i] = carry & mask;
    }

    (carry, r)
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
    let mut carry: u64 = 0;
    for i in (0..5).rev() {
        let limb = r[i];
        let next_carry = limb & 1;
        r[i] = (limb >> 1) | (carry << 51);
        carry = next_carry;
    }
    (carry, r)
}
