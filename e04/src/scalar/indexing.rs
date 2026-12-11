//! The contracts exercise a read and a write through the references returned by indexing.

use super::Scalar52;
use crate::specs::scalar::updated_limb;
use anodized::spec;
use core::ops::{Index, IndexMut};

impl Index<usize> for Scalar52 {
    type Output = u64;
    fn index(&self, _index: usize) -> &u64 {
        &(self.0[_index])
    }
}

#[spec(requires: index < 5, ensures: |r| r == a.0[index])]
pub fn index(a: &Scalar52, index: usize) -> u64 {
    a[index]
}

impl IndexMut<usize> for Scalar52 {
    fn index_mut(&mut self, _index: usize) -> &mut u64 {
        &mut (self.0[_index])
    }
}

/// Concrete write through `IndexMut`; the returned state describes its lens.
#[spec(
    requires: index < 5,
    ensures: |r| updated_limb(&r, &a, index, new),
)]
pub fn index_mut(a: Scalar52, index: usize, new: u64) -> Scalar52 {
    let mut r = a;
    r[index] = new;
    r
}
