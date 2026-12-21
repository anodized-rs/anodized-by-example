//! Mathematical models for scalar operations.

use anodized::arithmetic::int;

use crate::model::{bounded, limbs};
use crate::scalar::Scalar52;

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

#[cfg(test)]
mod test {
    use super::*;
    use crate::constants::{self, l};
    use crate::model::{self, radix};
    use crate::scalar::{index, index_mut, zero};

    #[test]
    fn montgomery_constants() {
        assert_eq!(value(&constants::order()), l());
        assert_eq!(
            (constants::lfactor() * l() + 1) % int::from(2).pow(52_u32),
            0
        );
        assert_eq!(value(&constants::r()), radix() % l());
        assert_eq!(value(&constants::rr()), radix().pow(2_u32) % l());
    }

    #[test]
    fn encoding_boundaries() {
        let order = constants::L.to_bytes();
        let s = Scalar52::from_bytes(&order);
        assert_eq!(value(&s), l());
        assert_eq!(s.to_bytes(), order);
        assert_eq!(
            value(&Scalar52::from_bytes_wide(&[255; 64])),
            model::bytes(&[255; 64]) % l()
        );

        assert_eq!(value(&zero()), int::from(0));
    }

    #[test]
    fn conditional_add_shift_and_index() {
        for flag in [false, true] {
            let s = Scalar52([(1 << 52) - 1; 5]);
            let mut r = s;
            let carry = r.conditional_add_l(flag);
            assert_eq!(carry & ((1_u64 << 52) - 1), r.0[4]);
            assert_eq!(carry >> 52, u64::from(flag));
            assert_eq!(
                value(&r),
                (value(&s) + int::from(u8::from(flag)) * l()) % radix()
            );
        }
        for s in [
            Scalar52::ZERO,
            Scalar52([1, 0, 0, 0, 0]),
            Scalar52([(1 << 52) - 1; 5]),
        ] {
            let mut r = s;
            let carry = r.shr1_assign();
            assert_eq!(2 * value(&r) + int::from(carry), value(&s));
            for i in 0..5 {
                assert_eq!(index(&s, i), s.0[i]);
                let updated = index_mut(s, i, u64::MAX);
                assert!(updated_limb(&updated, &s, i, u64::MAX));
            }
        }
    }

    proptest::proptest! {
        #![proptest_config(proptest::test_runner::Config::with_cases(32))]

        #[test]
        fn scalar_arithmetic_and_montgomery_roundtrip(
            a in proptest::array::uniform32(proptest::num::u8::ANY),
            b in proptest::array::uniform32(proptest::num::u8::ANY),
        ) {
            let a = Scalar52::from_bytes(&a);
            let b = Scalar52::from_bytes(&b);
            let product = Scalar52::mul(&a, &b);
            proptest::prop_assert_eq!(value(&product), value(&a) * value(&b) % l());
            let square = a.square();
            proptest::prop_assert_eq!(value(&square), value(&a) * value(&a) % l());
            let mont = a.as_montgomery();
            let restored = mont.from_montgomery();
            proptest::prop_assert_eq!(value(&restored), value(&a) % l());
            let canonical_a = a.from_montgomery();
            let canonical_b = b.from_montgomery();
            let sum = Scalar52::add(&canonical_a, &canonical_b);
            let difference = Scalar52::sub(&canonical_a, &canonical_b);
            proptest::prop_assert_eq!(value(&sum), (value(&canonical_a) + value(&canonical_b)) % l());
            proptest::prop_assert_eq!((value(&difference) + value(&canonical_b)) % l(), value(&canonical_a));
        }
    }
}
