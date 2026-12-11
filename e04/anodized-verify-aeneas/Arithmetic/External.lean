module
public import Arithmetic.Model
public section

open Aeneas Std Result

@[step] axiom rev_usize_range_spec (r : core.ops.range.Range Usize) :
    _root_.core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.rev core.iter.range.StepUsize
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) r
      ⦃ it => it = ⟨r⟩ ⦄
