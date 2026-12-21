// -*- mode: rust; -*-
//
// This file is part of curve25519-dalek.
// Copyright (c) 2016-2021 isis lovecruft
// Copyright (c) 2016-2019 Henry de Valence
// See LICENSE for licensing information.
//
// Authors:
// - isis agora lovecruft <isis@patternsinthevoid.net>
// - Henry de Valence <hdevalence@hdevalence.ca>

//! Constants for scalar arithmetic modulo the base point order.

use crate::model::radix;
use crate::scalar::Scalar52;
use crate::scalar_model::{limbs_lt, value};
use anodized::{arithmetic::int, spec};

/// The scalar order represented by [`L`], as an unbounded integer for specs.
pub fn l() -> int {
    int::from(2).pow(252_u32) + int::from(27742317777372353535851937790883648493_u128)
}

/// `L` is the order of base point, i.e. 2^252 + 27742317777372353535851937790883648493
pub const L: Scalar52 = Scalar52([
    0x0002631a5cf5d3ed,
    0x000dea2f79cd6581,
    0x000000000014def9,
    0x0000000000000000,
    0x0000100000000000,
]);

#[cfg_attr(
    not(test),
    allow(dead_code, reason = "used by model tests and proof extraction")
)]
#[spec(
    ensures: |r| [
        limbs_lt(&r, 52),
        value(&r) == l(),
    ],
)]
pub(crate) fn order() -> Scalar52 {
    L
}

/// `L` * `LFACTOR` = -1 (mod 2^52)
pub const LFACTOR: u64 = 0x51da312547e1b;

#[cfg_attr(
    not(test),
    allow(dead_code, reason = "used by model tests and proof extraction")
)]
#[spec(
    ensures: |r| [
        r < (1_u64 << 52),
        (r * l() + 1) % int::from(2).pow(52_u32) == int::from(0),
    ],
)]
pub(crate) fn lfactor() -> u64 {
    LFACTOR
}

/// `R` = R % L where R = 2^260
pub const R: Scalar52 = Scalar52([
    0x000f48bd6721e6ed,
    0x0003bab5ac67e45a,
    0x000fffffeb35e51b,
    0x000fffffffffffff,
    0x00000fffffffffff,
]);

#[cfg_attr(
    not(test),
    allow(dead_code, reason = "used by model tests and proof extraction")
)]
#[spec(
    ensures: |r| [
        limbs_lt(&r, 52),
        value(&r) == radix() % l(),
    ],
)]
pub(crate) fn r() -> Scalar52 {
    R
}

/// `RR` = (R^2) % L where R = 2^260
pub const RR: Scalar52 = Scalar52([
    0x0009d265e952d13b,
    0x000d63c715bea69f,
    0x0005be65cb687604,
    0x0003dceec73d217f,
    0x000009411b7c309a,
]);

#[cfg_attr(
    not(test),
    allow(dead_code, reason = "used by model tests and proof extraction")
)]
#[spec(
    ensures: |r| [
        limbs_lt(&r, 52),
        value(&r) == radix().pow(2_u32) % l(),
    ],
)]
pub(crate) fn rr() -> Scalar52 {
    RR
}
