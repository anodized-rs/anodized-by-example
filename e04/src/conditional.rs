//! Conditional operations used by the serial arithmetic backend.

use core::ops::Neg;

/// Whether to select the alternative value.
#[derive(Clone, Copy)]
pub struct Choice {
    flag: bool,
}

impl From<bool> for Choice {
    #[inline]
    fn from(flag: bool) -> Self {
        Self { flag }
    }
}

impl Choice {
    #[inline]
    pub fn unwrap_u8(self) -> u8 {
        self.flag as u8
    }
}

pub trait ConditionallySelectable: Copy {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self;
    fn conditional_assign(&mut self, other: &Self, choice: Choice);
    fn conditional_swap(a: &mut Self, b: &mut Self, choice: Choice);
}

impl ConditionallySelectable for u64 {
    #[inline]
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        let bit = core::hint::black_box(choice.flag as u64);
        let mask = 0u64.wrapping_sub(bit);
        *a ^ (mask & (*a ^ *b))
    }

    #[inline]
    fn conditional_assign(&mut self, other: &Self, choice: Choice) {
        *self = Self::conditional_select(self, other, choice);
    }

    #[inline]
    fn conditional_swap(a: &mut Self, b: &mut Self, choice: Choice) {
        let difference = Self::conditional_select(&0, &(*a ^ *b), choice);
        *a ^= difference;
        *b ^= difference;
    }
}

pub trait ConditionallyNegatable {
    fn conditional_negate(&mut self, choice: Choice);
}

impl<T: ConditionallySelectable> ConditionallyNegatable for T
where
    for<'a> &'a T: Neg<Output = T>,
{
    #[inline]
    fn conditional_negate(&mut self, choice: Choice) {
        let negated = -&*self;
        self.conditional_assign(&negated, choice);
    }
}
