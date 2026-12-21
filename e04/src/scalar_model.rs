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

    #[test]
    fn encoding_boundaries() {
        let order = constants::L.to_bytes();
        let s = Scalar52::from_bytes(&order);
        assert_eq!(value(&s), l());
        assert_eq!(s.to_bytes(), order);
    }

    #[test]
    fn conditional_add_l_carry_at_max() {
        for flag in [false, true] {
            let mut r = Scalar52([(1 << 52) - 1; 5]);
            let carry = r.conditional_add_l(flag);
            assert_eq!(carry >> 52, u64::from(flag));
        }
    }

    proptest::proptest! {
        #![proptest_config(proptest::test_runner::Config::with_cases(32))]

        #[test]
        fn montgomery_roundtrip(
            a in proptest::array::uniform32(proptest::num::u8::ANY),
        ) {
            let a = Scalar52::from_bytes(&a);
            let mont = a.as_montgomery();
            let restored = mont.from_montgomery();
            proptest::prop_assert_eq!(value(&restored), value(&a) % l());
        }
    }
}
