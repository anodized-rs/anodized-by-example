//! Mathematical models for field operations.

use anodized::arithmetic::int;

use crate::field::FieldElement51;
use crate::model::{bounded, limbs};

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
    use crate::field::{from_bytes, from_limbs, load8_at, minus_one, one, p, sixteen_p, zero};
    use crate::model::{self, bytes};

    #[test]
    fn load8_at_boundaries() {
        let input = [0, 1, 2, 3, 4, 5, 6, 7, 8];
        assert_eq!(load8_at(&input, 0), 0x0706_0504_0302_0100);
        assert_eq!(load8_at(&input, 1), 0x0807_0605_0403_0201);
    }

    #[test]
    fn encoding_boundaries() {
        // Decoding the field masks bit 255; it does not reduce modulo p.
        let mut p_bytes = [255_u8; 32];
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
        assert_eq!(limbs(&sixteen_p(), 51), 16 * p());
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

        for k in [1, 2, 8] {
            assert_eq!(
                value(&a.pow2k(k)) % p(),
                model::repeated_square(value(&a), k)
            );
        }
        // Serialization is specified for arbitrary u64 limbs, not just reduced ones.
        let loose = from_limbs([u64::MAX; 5]);
        assert_eq!(bytes(&loose.to_bytes()), value(&loose) % p());
    }
}
