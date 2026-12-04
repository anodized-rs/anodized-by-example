module
public import Arithmetic.Model
public section

/-! Specifications of external Rust operations left opaque by extraction.
The choice byte is observable with `unwrap_u8`. Selection requires that it
is a bit, just as the Rust adapters do. -/

open Aeneas Std Result

axiom subtle.Choice.byte : subtle.Choice → U8
abbrev subtle.Choice.IsValid (c : subtle.Choice) := c.byte = 0#u8 ∨ c.byte = 1#u8

@[step] axiom subtle.Choice.unwrap_spec (c : subtle.Choice) :
    c.unwrap_u8 ⦃ b => b = c.byte ⦄

@[step] axiom subtle.Choice.from_spec (b : U8) (hb : b = 0#u8 ∨ b = 1#u8) :
    subtle.Choice.Insts.CoreConvertFromU8.from b ⦃ c => c.IsValid ∧ c.byte = b ⦄

@[step] axiom subtle.select_u64_spec (a b : U64) (c : subtle.Choice) (hc : c.IsValid) :
    _root_.U64.Insts.SubtleConditionallySelectable.conditional_select a b c
      ⦃ r => (c.byte = 0#u8 → r = a) ∧ (c.byte = 1#u8 → r = b) ⦄

@[step] axiom subtle.assign_u64_spec (a b : U64) (c : subtle.Choice) (hc : c.IsValid) :
    _root_.U64.Insts.SubtleConditionallySelectable.conditional_assign a b c
      ⦃ r => (c.byte = 0#u8 → r = a) ∧ (c.byte = 1#u8 → r = b) ⦄

@[step] axiom subtle.swap_u64_spec (a b : U64) (c : subtle.Choice) (hc : c.IsValid) :
    _root_.U64.Insts.SubtleConditionallySelectable.conditional_swap a b c
      ⦃ x y => (c.byte = 0#u8 → x = a ∧ y = b) ∧ (c.byte = 1#u8 → x = b ∧ y = a) ⦄

axiom subtle.conditional_negate_eq {T : Type} (s : e04.subtle.ConditionallySelectable T)
    (n : e04.core.ops.arith.Neg T T) (x : T) (c : subtle.Choice) :
    subtle.ConditionallyNegatable.Blanket.conditional_negate s n x c =
      (do let y ← n.neg x; s.conditional_assign x y c)

@[step] axiom rev_usize_range_spec (r : core.ops.range.Range Usize) :
    _root_.core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.rev core.iter.range.StepUsize
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) r
      ⦃ it => it = ⟨r⟩ ⦄
