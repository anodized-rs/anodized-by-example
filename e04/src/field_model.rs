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
    use crate::field::load8_at;

    #[test]
    fn load8_at_boundaries() {
        let input = [0, 1, 2, 3, 4, 5, 6, 7, 8];
        assert_eq!(load8_at(&input, 0), 0x0706_0504_0302_0100);
        assert_eq!(load8_at(&input, 1), 0x0807_0605_0403_0201);
    }
}
