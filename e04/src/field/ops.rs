//! Value-returning implementations shared by field operators and their in-place forms.
use super::{FieldElement51, SIXTEEN_P};
use crate::specs::{
    field::{limb_sum, limbs_lt, same, value},
    p,
};
use anodized::{arithmetic::int, spec};
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};
use subtle::{Choice, ConditionallyNegatable, ConditionallySelectable};

impl<'a> AddAssign<&'a FieldElement51> for FieldElement51 {
    /// Given `self` and `rhs`, set `self` to `self + rhs`
    ///
    /// # Requires
    /// The verified domain requires every input limb to be below `2^54`.
    /// Each limb sum then fits in a `u64`.
    ///
    /// # Postcondition
    /// `out.0[i] == self.0[i] + rhs.0[i]` for all `i`
    fn add_assign(&mut self, rhs: &'a FieldElement51) {
        *self = add_assign(*self, rhs);
    }
}

#[spec(
    requires: [limbs_lt(&a, 54), limbs_lt(b, 54)],
    ensures: |r| limb_sum(&r, &a, b),
)]
pub fn add_assign(a: FieldElement51, b: &FieldElement51) -> FieldElement51 {
    let mut r = a;
    for i in 0..5 {
        r.0[i] += b.0[i];
    }
    r
}

impl<'a> Add<&'a FieldElement51> for &FieldElement51 {
    type Output = FieldElement51;

    /// Given `self` and `rhs`, return `self + rhs`
    ///
    /// # Requires
    /// The verified domain requires every input limb to be below `2^54`.
    /// Each limb sum then fits in a `u64`.
    fn add(self, rhs: &'a FieldElement51) -> FieldElement51 {
        add(self, rhs)
    }
}

#[spec(
    requires: [limbs_lt(a, 54), limbs_lt(b, 54)],
    ensures: |r| limb_sum(&r, a, b),
)]
pub fn add(a: &FieldElement51, b: &FieldElement51) -> FieldElement51 {
    add_assign(*a, b)
}

impl<'a> SubAssign<&'a FieldElement51> for FieldElement51 {
    /// Given \\(x,y\\), return \\(x - y\\).
    ///
    /// # Requires
    /// The verified domain requires every input limb to be below `2^54`.
    ///
    /// # Postcondition
    /// Each limb of the output is < 2^(51 + epsilon) where epsilon = 1e-10
    fn sub_assign(&mut self, rhs: &'a FieldElement51) {
        *self = sub_assign(*self, rhs);
    }
}

#[spec(
    requires: [limbs_lt(&a, 54), limbs_lt(b, 54)],
    ensures: |r| [(value(&r) + value(b)) % p() == value(&a) % p(), limbs_lt(&r, 52)],
)]
pub fn sub_assign(a: FieldElement51, b: &FieldElement51) -> FieldElement51 {
    sub(&a, b)
}

impl<'a> Sub<&'a FieldElement51> for &FieldElement51 {
    type Output = FieldElement51;

    /// Given \\(x,y\\), return \\(x - y\\).
    ///
    /// # Requires
    /// The verified domain requires every input limb to be below `2^54`.
    ///
    /// # Postcondition
    /// Each limb of the output is < 2^(51 + epsilon) where epsilon = 1e-10
    fn sub(self, rhs: &'a FieldElement51) -> FieldElement51 {
        sub(self, rhs)
    }
}

#[spec(
    requires: [limbs_lt(a, 54), limbs_lt(b, 54)],
    ensures: |r| [(value(&r) + value(b)) % p() == value(a) % p(), limbs_lt(&r, 52)],
)]
pub fn sub(a: &FieldElement51, b: &FieldElement51) -> FieldElement51 {
    // To avoid underflow, first add a multiple of p.
    // Choose 16*p = p << 4 to be larger than 54-bit b.
    //
    // If we could statically track the bitlengths of the limbs
    // of every FieldElement51, we could choose a multiple of p
    // just bigger than b and avoid having to do a reduction.
    //
    // Since we don't yet have type-level integers to do this, we
    // have to add an explicit reduction call here.
    //
    // Note the constant added in limb 0 is 2^55 - 304, hence our
    // precondition
    FieldElement51::reduce(core::array::from_fn(|i| a.0[i] + SIXTEEN_P[i] - b.0[i]))
}

impl<'a> MulAssign<&'a FieldElement51> for FieldElement51 {
    /// Given `self` and `rhs`, set `self` to `self * rhs`
    ///
    /// # Requires
    /// Each limb in `self` and `rhs` MUST be < 2^54
    ///
    /// # Postcondition
    /// The limbs of the output are all < 2^(51 + epsilon) where epsilon is 1e-11
    fn mul_assign(&mut self, rhs: &'a FieldElement51) {
        *self = mul_assign(*self, rhs);
    }
}

#[spec(
    requires: [limbs_lt(&a, 54), limbs_lt(b, 54)],
    ensures: |r| [value(&r) % p() == value(&a) * value(b) % p(), limbs_lt(&r, 52)],
)]
pub fn mul_assign(a: FieldElement51, b: &FieldElement51) -> FieldElement51 {
    mul(&a, b)
}

impl<'a> Mul<&'a FieldElement51> for &FieldElement51 {
    type Output = FieldElement51;

    /// Given `self` and `rhs`, return `self * rhs`
    ///
    /// # Requires
    /// Each limb in `self` and `rhs` MUST be < 2^54
    ///
    /// # Postcondition
    /// The limbs of the output are all < 2^(51 + epsilon) where epsilon is 1e-11
    fn mul(self, rhs: &'a FieldElement51) -> FieldElement51 {
        mul(self, rhs)
    }
}

#[spec(
    requires: [limbs_lt(a, 54), limbs_lt(b, 54)],
    ensures: |r| [value(&r) % p() == value(a) * value(b) % p(), limbs_lt(&r, 52)],
)]
#[rustfmt::skip] // keep alignment of limb products
pub fn mul(a: &FieldElement51, b: &FieldElement51) -> FieldElement51 {
    /// Helper function to multiply two 64-bit integers with 128
    /// bits of output.
    #[inline(always)]
    #[spec(ensures: |r| int::from(r) == int::from(x) * int::from(y))]
    fn m(x: u64, y: u64) -> u128 { (x as u128) * (y as u128) }

    // Work with the five limbs of each operand.
    let a: &[u64; 5] = &a.0;
    let b: &[u64; 5] = &b.0;

    // Precondition: assume input limbs a[i], b[i] are bounded as
    //
    // a[i], b[i] < 2^(51 + b)
    //
    // where b is a real parameter measuring the "bit excess" of the limbs.

    // 64-bit precomputations to avoid 128-bit multiplications.
    //
    // This fits into a u64 whenever 51 + b + lg(19) < 64.
    //
    // Since 51 + b + lg(19) < 51 + 4.25 + b
    //                       = 55.25 + b,
    // this fits if b < 8.75.
    let b1_19 = b[1] * 19;
    let b2_19 = b[2] * 19;
    let b3_19 = b[3] * 19;
    let b4_19 = b[4] * 19;

    // Multiply to get 128-bit coefficients of output
    let     c0: u128 = m(a[0], b[0]) + m(a[4], b1_19) + m(a[3], b2_19) + m(a[2], b3_19) + m(a[1], b4_19);
    let mut c1: u128 = m(a[1], b[0]) + m(a[0],  b[1]) + m(a[4], b2_19) + m(a[3], b3_19) + m(a[2], b4_19);
    let mut c2: u128 = m(a[2], b[0]) + m(a[1],  b[1]) + m(a[0],  b[2]) + m(a[4], b3_19) + m(a[3], b4_19);
    let mut c3: u128 = m(a[3], b[0]) + m(a[2],  b[1]) + m(a[1],  b[2]) + m(a[0],  b[3]) + m(a[4], b4_19);
    let mut c4: u128 = m(a[4], b[0]) + m(a[3],  b[1]) + m(a[2],  b[2]) + m(a[1],  b[3]) + m(a[0] , b[4]);

    // How big are the c[i]? We have
    //
    //    c[i] < 2^(102 + 2*b) * (1+i + (4-i)*19)
    //         < 2^(102 + lg(1 + 4*19) + 2*b)
    //         < 2^(108.27 + 2*b)
    //
    // The carry (c[i] >> 51) fits into a u64 when
    //    108.27 + 2*b - 51 < 64
    //    2*b < 6.73
    //    b < 3.365.
    //
    // So we require b < 3 to ensure this fits.
    debug_assert!(a[0] < (1 << 54)); debug_assert!(b[0] < (1 << 54));
    debug_assert!(a[1] < (1 << 54)); debug_assert!(b[1] < (1 << 54));
    debug_assert!(a[2] < (1 << 54)); debug_assert!(b[2] < (1 << 54));
    debug_assert!(a[3] < (1 << 54)); debug_assert!(b[3] < (1 << 54));
    debug_assert!(a[4] < (1 << 54)); debug_assert!(b[4] < (1 << 54));

    // Casting to u64 and back tells the compiler that the carry is
    // bounded by 2^64, so that the addition is a u128 + u64 rather
    // than u128 + u128.

    const LOW_51_BIT_MASK: u64 = (1u64 << 51) - 1;
    let mut out = [0u64; 5];

    c1 += ((c0 >> 51) as u64) as u128;
    out[0] = (c0 as u64) & LOW_51_BIT_MASK;

    c2 += ((c1 >> 51) as u64) as u128;
    out[1] = (c1 as u64) & LOW_51_BIT_MASK;

    c3 += ((c2 >> 51) as u64) as u128;
    out[2] = (c2 as u64) & LOW_51_BIT_MASK;

    c4 += ((c3 >> 51) as u64) as u128;
    out[3] = (c3 as u64) & LOW_51_BIT_MASK;

    let carry: u64 = (c4 >> 51) as u64;
    out[4] = (c4 as u64) & LOW_51_BIT_MASK;

    // To see that this does not overflow, we need out[0] + carry * 19 < 2^64.
    //
    // c4 < a0*b4 + a1*b3 + a2*b2 + a3*b1 + a4*b0 + (carry from c3)
    //    < 5*(2^(51 + b) * 2^(51 + b)) + (carry from c3)
    //    < 2^(102 + 2*b + lg(5)) + 2^64.
    //
    // When b < 3 we get
    //
    // c4 < 2^110.33  so that carry < 2^59.33
    //
    // so that
    //
    // out[0] + carry * 19 < 2^51 + 19 * 2^59.33 < 2^63.58
    //
    // and there is no overflow.
    out[0] += carry * 19;

    // Now out[1] < 2^51 + 2^(64 -51) = 2^51 + 2^13 < 2^(51 + epsilon).
    out[1] += out[0] >> 51;
    out[0] &= LOW_51_BIT_MASK;

    // Now out[i] < 2^(51 + epsilon) for all i.
    FieldElement51(out)
}

impl Neg for &FieldElement51 {
    type Output = FieldElement51;

    /// Given \\(x\\), return \\(-x\\).
    ///
    /// # Requires
    /// The verified domain requires every input limb to be below `2^54`.
    ///
    /// # Postcondition
    /// Each limb of the output is < 2^(51 + epsilon) where epsilon = 1e-10
    fn neg(self) -> FieldElement51 {
        neg(self)
    }
}

#[spec(
    requires: limbs_lt(a, 54),
    ensures: |r| [(value(&r) + value(a)) % p() == int::from(0), limbs_lt(&r, 52)],
)]
pub fn neg(a: &FieldElement51) -> FieldElement51 {
    negate(*a)
}

#[spec]
impl FieldElement51 {
    /// Invert the sign of this field element
    ///
    /// # Requires
    /// The verified domain requires every input limb to be below `2^54`.
    ///
    /// # Postcondition
    /// Each limb of the output is < 2^(51 + epsilon) where epsilon = 1e-10
    ///
    /// The old/new-state contract is on [`crate::specs::field::negate`].
    pub fn negate(&mut self) {
        *self = negate(*self);
    }
}

#[spec(
    requires: limbs_lt(&a, 54),
    ensures: |r| [(value(&r) + value(&a)) % p() == int::from(0), limbs_lt(&r, 52)],
)]
pub fn negate(a: FieldElement51) -> FieldElement51 {
    FieldElement51::reduce(core::array::from_fn(|i| SIXTEEN_P[i] - a.0[i]))
}

impl ConditionallySelectable for FieldElement51 {
    fn conditional_select(
        a: &FieldElement51,
        b: &FieldElement51,
        choice: Choice,
    ) -> FieldElement51 {
        conditional_select(a, b, choice)
    }

    fn conditional_swap(a: &mut FieldElement51, b: &mut FieldElement51, choice: Choice) {
        (*a, *b) = conditional_swap(*a, *b, choice);
    }

    fn conditional_assign(&mut self, other: &FieldElement51, choice: Choice) {
        *self = conditional_assign(*self, other, choice);
    }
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
    FieldElement51([
        u64::conditional_select(&a.0[0], &b.0[0], choice),
        u64::conditional_select(&a.0[1], &b.0[1], choice),
        u64::conditional_select(&a.0[2], &b.0[2], choice),
        u64::conditional_select(&a.0[3], &b.0[3], choice),
        u64::conditional_select(&a.0[4], &b.0[4], choice),
    ])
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
    u64::conditional_swap(&mut ra.0[0], &mut rb.0[0], choice);
    u64::conditional_swap(&mut ra.0[1], &mut rb.0[1], choice);
    u64::conditional_swap(&mut ra.0[2], &mut rb.0[2], choice);
    u64::conditional_swap(&mut ra.0[3], &mut rb.0[3], choice);
    u64::conditional_swap(&mut ra.0[4], &mut rb.0[4], choice);
    (ra, rb)
}

#[spec(
    requires: choice.unwrap_u8() <= 1,
    ensures: |r| if choice.unwrap_u8() == 0 { same(&r, &a) } else { same(&r, b) },
)]
pub fn conditional_assign(a: FieldElement51, b: &FieldElement51, choice: Choice) -> FieldElement51 {
    let mut r = a;
    r.0[0].conditional_assign(&b.0[0], choice);
    r.0[1].conditional_assign(&b.0[1], choice);
    r.0[2].conditional_assign(&b.0[2], choice);
    r.0[3].conditional_assign(&b.0[3], choice);
    r.0[4].conditional_assign(&b.0[4], choice);
    r
}

/// Value-returning contract for the blanket `ConditionallyNegatable` implementation in `subtle`.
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
