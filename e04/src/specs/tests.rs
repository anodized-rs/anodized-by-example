use super::*;
use crate::scalar::Scalar52;
use subtle::Choice;

#[test]
fn encoding_boundaries() {
    // Decoding the field masks bit 255; it does not reduce modulo p.
    let mut p_bytes = [255u8; 32];
    p_bytes[0] = 237;
    p_bytes[31] = 127;
    let a = field::from_bytes(&p_bytes);
    assert_eq!(field::value(&a), p());
    assert_eq!(a.to_bytes(), [0; 32]);
    p_bytes[31] |= 128;
    assert!(field::same(&field::from_bytes(&p_bytes), &a));

    let order = crate::constants::L.to_bytes();
    let s = Scalar52::from_bytes(&order);
    assert_eq!(scalar::value(&s), l());
    assert_eq!(s.to_bytes(), order);
    assert_eq!(
        scalar::value(&Scalar52::from_bytes_wide(&[255; 64])),
        bytes(&[255; 64]) % l()
    );

    assert_eq!(field::value(&field::zero()), int::from(0));
    assert_eq!(field::value(&field::one()), int::from(1));
    assert_eq!(field::value(&field::minus_one()) + 1, p());
    assert_eq!(scalar::value(&scalar::zero()), int::from(0));
}

#[test]
fn loose_limbs_and_state_transitions() {
    let a = field::from_limbs([(1 << 54) - 1; 5]);
    let b = field::one();
    assert!(field::same(&field::add(&a, &b), &field::add_assign(a, &b)));
    assert!(field::same(&field::sub(&a, &b), &field::sub_assign(a, &b)));
    assert!(field::same(&field::mul(&a, &b), &field::mul_assign(a, &b)));
    assert!(field::same(&field::neg(&a), &field::negate(a)));
    for bit in [0u8, 1] {
        let choice = Choice::from(bit);
        let expected = if bit == 0 { a } else { b };
        assert!(field::same(
            &field::conditional_select(&a, &b, choice),
            &expected
        ));
        assert!(field::same(
            &field::conditional_assign(a, &b, choice),
            &expected
        ));
        let (ra, rb) = field::conditional_swap(a, b, choice);
        assert!(field::same(&ra, &expected));
        assert!(field::same(&rb, &if bit == 0 { b } else { a }));
        let negated = field::conditional_negate(a, choice);
        assert!(field::same(
            &negated,
            &if bit == 0 { a } else { field::negate(a) }
        ));

        let s = Scalar52([(1 << 52) - 1; 5]);
        let (_, r) = scalar::conditional_add_l(s, choice);
        assert_eq!(
            scalar::value(&r),
            (scalar::value(&s) + int::from(bit) * l()) % radix()
        );
    }
    for s in [
        Scalar52::ZERO,
        Scalar52([1, 0, 0, 0, 0]),
        Scalar52([(1 << 52) - 1; 5]),
    ] {
        let (carry, r) = scalar::shr1_assign(s);
        assert_eq!(2 * scalar::value(&r) + int::from(carry), scalar::value(&s));
        for i in 0..5 {
            assert_eq!(scalar::index(&s, i), s.0[i]);
            let updated = scalar::index_mut(s, i, u64::MAX);
            assert!(scalar::updated_limb(&updated, &s, i, u64::MAX));
        }
    }
    for k in [1, 2, 8] {
        assert_eq!(
            field::value(&a.pow2k(k)) % p(),
            repeated_square(field::value(&a), k)
        );
    }
    // Serialization is specified for arbitrary u64 limbs, not just reduced ones.
    let loose = field::from_limbs([u64::MAX; 5]);
    assert_eq!(bytes(&loose.to_bytes()), field::value(&loose) % p());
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
        proptest::prop_assert_eq!(scalar::value(&product), scalar::value(&a) * scalar::value(&b) % l());
        let square = a.square();
        proptest::prop_assert_eq!(scalar::value(&square), scalar::value(&a) * scalar::value(&a) % l());
        let mont = a.as_montgomery();
        let restored = mont.from_montgomery();
        proptest::prop_assert_eq!(scalar::value(&restored), scalar::value(&a) % l());
        let canonical_a = a.from_montgomery();
        let canonical_b = b.from_montgomery();
        let sum = Scalar52::add(&canonical_a, &canonical_b);
        let difference = Scalar52::sub(&canonical_a, &canonical_b);
        proptest::prop_assert_eq!(scalar::value(&sum), (scalar::value(&canonical_a) + scalar::value(&canonical_b)) % l());
        proptest::prop_assert_eq!((scalar::value(&difference) + scalar::value(&canonical_b)) % l(), scalar::value(&canonical_a));
    }
}

#[cfg(anodized_panic)]
#[test]
#[should_panic(expected = "precondition failed")]
fn rejects_field_limbs_outside_the_lean_domain() {
    field::mul(&field::from_limbs([1 << 54; 5]), &field::one());
}

#[cfg(anodized_panic)]
#[test]
#[should_panic(expected = "precondition failed")]
fn rejects_scalar_montgomery_products_outside_the_lean_domain() {
    let a = Scalar52([(1 << 52) - 1; 5]);
    Scalar52::montgomery_mul(&a, &a);
}

#[cfg(anodized_panic)]
#[test]
#[should_panic(expected = "precondition failed")]
fn rejects_zero_repeated_squaring_count() {
    field::one().pow2k(0);
}
