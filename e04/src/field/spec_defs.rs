//! Mathematical models for field operations.

use anodized::arithmetic::int;

use super::FieldElement51;
use crate::spec_defs::{bounded, limbs};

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

#[cfg(test)]
mod test {
    use super::*;
    use crate::field::{
        conditional_negate, from_bytes, from_limbs, minus_one, negate, one, p, zero,
    };
    use crate::spec_defs::{self, bytes};
    use subtle::{Choice, ConditionallySelectable};

    #[test]
    fn encoding_boundaries() {
        // Decoding the field masks bit 255; it does not reduce modulo p.
        let mut p_bytes = [255u8; 32];
        p_bytes[0] = 237;
        p_bytes[31] = 127;
        let a = from_bytes(&p_bytes);
        assert_eq!(value(&a), p());
        assert_eq!(a.to_bytes(), [0; 32]);
        p_bytes[31] |= 128;
        assert!(same(&from_bytes(&p_bytes), &a));

        assert_eq!(value(&zero()), int::from(0));
        assert_eq!(value(&one()), int::from(1));
        assert_eq!(value(&minus_one()) + 1, p());
    }

    #[test]
    fn loose_limbs_and_state_transitions() {
        let a = from_limbs([(1 << 54) - 1; 5]);
        let b = one();
        let mut sum = a;
        sum += &b;
        assert!(same(&(&a + &b), &sum));
        let mut difference = a;
        difference -= &b;
        assert!(same(&(&a - &b), &difference));
        let mut product = a;
        product *= &b;
        assert!(same(&(&a * &b), &product));
        let mut negative = a;
        negative.negate();
        assert!(same(&(-&a), &negative));
        for bit in [0u8, 1] {
            let choice = Choice::from(bit);
            let expected = if bit == 0 { a } else { b };
            assert!(same(
                &FieldElement51::conditional_select(&a, &b, choice),
                &expected
            ));
            let mut assigned = a;
            assigned.conditional_assign(&b, choice);
            assert!(same(&assigned, &expected));
            let (mut ra, mut rb) = (a, b);
            FieldElement51::conditional_swap(&mut ra, &mut rb, choice);
            assert!(same(&ra, &expected));
            assert!(same(&rb, &if bit == 0 { b } else { a }));
            let negated = conditional_negate(a, choice);
            assert!(same(&negated, &if bit == 0 { a } else { negate(a) }));
        }

        for k in [1, 2, 8] {
            assert_eq!(
                value(&a.pow2k(k)) % p(),
                spec_defs::repeated_square(value(&a), k)
            );
        }
        // Serialization is specified for arbitrary u64 limbs, not just reduced ones.
        let loose = from_limbs([u64::MAX; 5]);
        assert_eq!(bytes(&loose.to_bytes()), value(&loose) % p());
    }
}
