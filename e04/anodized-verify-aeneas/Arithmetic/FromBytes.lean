module
public import SpecModels
public import Arithmetic.Model
public import Arithmetic.Helpers.AsNat
public import Arithmetic.Helpers.Limbs
public import Arithmetic.Helpers.StepSpecs
public import Mathlib.Tactic.ReduceModChar
public import Arithmetic.Helpers.Array
public import Arithmetic.Helpers.Bitwise
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

namespace Aeneas.Std.Array

/-- The `w` bytes of `a` from offset `o` form bytes `o, …, o + w - 1` of `a.asNat 8`. -/
private theorem sum_window_eq {n : Usize} (a : Array U8 n) (o w : ℕ) (h : o + w ≤ n.val) :
    ∑ j ∈ Finset.range w, 2 ^ (8 * j) * a[o + j]!.val
      = a.asNat 8 / 2 ^ (8 * o) % 2 ^ (8 * w) := by
  have hbyte : ∀ k : ℕ, a[k]!.val < 2 ^ 8 := fun k => by scalar_tac
  set M := ∑ j ∈ Finset.range w, 2 ^ (8 * j) * a[o + j]!.val
  set U := ∑ j ∈ Finset.range (n.val - (o + w)), 2 ^ (8 * j) * a[o + w + j]!.val
  have hL := Nat.sum_pow_mul_lt 8 o (fun k => a[k]!.val) fun k _ => hbyte k
  have hM : M < 2 ^ (8 * w) := Nat.sum_pow_mul_lt 8 w (fun j => a[o + j]!.val) fun j _ => hbyte _
  have hsplit : a.asNat 8 = ∑ k ∈ Finset.range o, 2 ^ (8 * k) * a[k]!.val
      + 2 ^ (8 * o) * (M + 2 ^ (8 * w) * U) := by
    rw [Array.asNat_eq_sum, show n.val = o + w + (n.val - (o + w)) by agrind,
      Finset.sum_range_add, Finset.sum_range_add]
    simp only [M, U, Finset.mul_sum, Nat.mul_add, Nat.pow_add, Nat.add_assoc]
    ring_nf
  rw [hsplit, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hL, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hM]

/-- A 51-bit limb read from 8 bytes at offset `o`, shifted right by `s`, is bits
`8 o + s, …, 8 o + s + 50` of `a.asNat 8`. -/
private theorem limb_of_window {n : Usize} (a : Array U8 n) (o s : ℕ) (h : o + 8 ≤ n.val)
    (hs : s + 51 ≤ 64) :
    (∑ j ∈ Finset.range 8, 2 ^ (8 * j) * a[o + j]!.val) / 2 ^ s % 2 ^ 51
      = a.asNat 8 / 2 ^ (8 * o + s) % 2 ^ 51 := by
  rw [sum_window_eq a o 8 h, show 8 * 8 = s + (64 - s) by agrind, Nat.pow_add,
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by agrind))]

/-- The low 51 bits of 8 bytes at offset `o` are bits `8 o, …, 8 o + 50` of `a.asNat 8`. -/
private theorem limb_of_window_zero {n : Usize} (a : Array U8 n) (o : ℕ) (h : o + 8 ≤ n.val) :
    (∑ j ∈ Finset.range 8, 2 ^ (8 * j) * a[o + j]!.val) % 2 ^ 51
      = a.asNat 8 / 2 ^ (8 * o) % 2 ^ 51 := by
  simpa using limb_of_window a o 0 h (by agrind)

private theorem getElem!_to_slice {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : ℕ) :
    a.to_slice[i]! = a[i]! := by
  simp [Slice.getElem!_Nat_eq, Array.getElem!_Nat_eq, Array.val_to_slice]

end Aeneas.Std.Array

/-- Five 51-bit limbs of `x` reassemble `x % 2 ^ 255`. -/
private theorem Nat.limbs51_eq_mod (x : ℕ) :
    x % 2 ^ 51 + 2 ^ 51 * (x / 2 ^ 51 % 2 ^ 51) + 2 ^ 102 * (x / 2 ^ 102 % 2 ^ 51)
      + 2 ^ 153 * (x / 2 ^ 153 % 2 ^ 51) + 2 ^ 204 * (x / 2 ^ 204 % 2 ^ 51) = x % 2 ^ 255 := by
  rw [show 2 ^ 255 = 2 ^ 204 * 2 ^ 51 by norm_num, Nat.mod_mul,
    show 2 ^ 204 = 2 ^ 153 * 2 ^ 51 by norm_num, Nat.mod_mul,
    show 2 ^ 153 = 2 ^ 102 * 2 ^ 51 by norm_num, Nat.mod_mul,
    show 2 ^ 102 = 2 ^ 51 * 2 ^ 51 by norm_num, Nat.mod_mul]

/-- Or-ing a byte shifted to bit `s` of a 64-bit word above an accumulator below `2 ^ s` adds
it. -/
private theorem Nat.or_byte_shiftLeft_eq_add {acc b s : ℕ} (hacc : acc < 2 ^ s) (hb : b < 2 ^ 8)
    (hs : s + 8 ≤ 64) : acc ||| (b % 2 ^ 64) <<< s % U64.size = acc + 2 ^ s * b := by
  have hb' : b * 2 ^ s < 2 ^ 64 :=
    calc b * 2 ^ s < 2 ^ 8 * 2 ^ s := Nat.mul_lt_mul_of_pos_right hb (by positivity)
      _ = 2 ^ (s + 8) := by rw [← Nat.pow_add, Nat.add_comm]
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hs
  rw [Nat.mod_eq_of_lt (hb.trans (by norm_num)), U64.size_eq, Nat.mod_eq_of_lt (by
    rw [Nat.shiftLeft_eq]; exact hb'), Nat.or_shiftLeft_eq_add_pow_mul _ hacc]

/-- Eight bytes or-ed into a 64-bit word at bits `0, 8, …, 56`. -/
private theorem Nat.or_bytes_eq {b0 b1 b2 b3 b4 b5 b6 b7 : ℕ} (h0 : b0 < 2 ^ 8) (h1 : b1 < 2 ^ 8)
    (h2 : b2 < 2 ^ 8) (h3 : b3 < 2 ^ 8) (h4 : b4 < 2 ^ 8) (h5 : b5 < 2 ^ 8) (h6 : b6 < 2 ^ 8)
    (h7 : b7 < 2 ^ 8) :
    b0 % 2 ^ 64 ||| (b1 % 2 ^ 64) <<< 8 % U64.size ||| (b2 % 2 ^ 64) <<< 16 % U64.size |||
      (b3 % 2 ^ 64) <<< 24 % U64.size ||| (b4 % 2 ^ 64) <<< 32 % U64.size |||
      (b5 % 2 ^ 64) <<< 40 % U64.size ||| (b6 % 2 ^ 64) <<< 48 % U64.size |||
      (b7 % 2 ^ 64) <<< 56 % U64.size
      = b0 + 2 ^ 8 * b1 + 2 ^ 16 * b2 + 2 ^ 24 * b3 + 2 ^ 32 * b4 + 2 ^ 40 * b5 + 2 ^ 48 * b6
        + 2 ^ 56 * b7 := by
  rw [Nat.mod_eq_of_lt (h0.trans (by norm_num)), Nat.or_byte_shiftLeft_eq_add h0 h1 (by norm_num),
    Nat.or_byte_shiftLeft_eq_add (by omega) h2 (by norm_num),
    Nat.or_byte_shiftLeft_eq_add (by omega) h3 (by norm_num),
    Nat.or_byte_shiftLeft_eq_add (by omega) h4 (by norm_num),
    Nat.or_byte_shiftLeft_eq_add (by omega) h5 (by norm_num),
    Nat.or_byte_shiftLeft_eq_add (by omega) h6 (by norm_num),
    Nat.or_byte_shiftLeft_eq_add (by omega) h7 (by norm_num)]

namespace e04.field.FieldElement51

open Anodized e04

/-- Evaluate the Rust byte model on a slice starting at `i`. -/
private theorem bytes_window {α : Type} (input : Slice U8) (i n : Usize)
    (hi : i.val + n.val ≤ input.length) (k : anodized_logic.arithmetic.int → Result α) :
    (do
      let stop ← i + n
      let window ← core.slice.index.SliceIndexRangeUsizeSlice.index
        { start := i, «end» := stop } input
      let x ← model.bytes window
      k x) =
      k (logic.equivInt.symm (↑(∑ j ∈ Finset.range n.val, 2 ^ (8 * j) * input[i.val + j]!.val))) := by
  have h : (do
      let stop ← i + n
      let window ← core.slice.index.SliceIndexRangeUsizeSlice.index
        { start := i, «end» := stop } input
      model.bytes window) ⦃ x =>
        x.toInt = ↑(∑ j ∈ Finset.range n.val, 2 ^ (8 * j) * input[i.val + j]!.val) ⦄ := by
    step as ⟨stop, hstop⟩
    step as ⟨window, hwindow, hlen⟩
    step as ⟨x, hx⟩
    have hw : window.val.length = n.val := by scalar_tac
    rw [hx, hw, limbValue]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hwindow, List.getElem!_slice _ _ _ _ (by scalar_tac), Slice.getElem!_Nat_eq]
  simpa only [Std.bind_assoc, Std.bind_ok] using congrArg (fun m => Std.bind m k) (int_ok h)

open scoped Helpers.IndexStep Helpers.UpdateStep in
theorem _root_.fn_pre_implies_post_field_load8_at (input i) : contract field.load8_at input i := by
  intro h
  have hi : i.val + 8 ≤ input.length := by read_contract h
  unfold field.load8_at load8_at
  step*
  simp (disch := scalar_tac) only [bytes_window]
  simp_contract
  simp only [*, UScalar.val_or, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero]
  rw [Nat.or_bytes_eq (UScalar.hBounds _) (UScalar.hBounds _) (UScalar.hBounds _)
    (UScalar.hBounds _) (UScalar.hBounds _) (UScalar.hBounds _) (UScalar.hBounds _)
    (UScalar.hBounds _)]
  ring

open scoped Helpers.MaskStep

theorem _root_.fn_pre_implies_post_field_from_bytes (bytes) :
    contract field.from_bytes bytes := by
  intro _
  unfold field.from_bytes
  unfold from_bytes
  step as ⟨two_pow_51, h_two_pow_51⟩
  step as ⟨mask, h_mask⟩
  have h_mask' : mask.val = 2 ^ 51 - 1 := by scalar_tac
  have load := fun (s : Slice U8) (i : Usize) (hi : i.val + 8 ≤ s.length) =>
    fn_pre_implies_post_field_load8_at s i (by check_contract)
  simp +contextual (disch := scalar_tac) only [step_simps, field.load8_at, bytes_window] at load
  simp_contract at load
  step*
  let r : FieldElement51 := Array.make 5#usize [i2, i5, i8, i11, i14] (by simp)
  have hv : r.asNat = bytes.asNat 8 % 2 ^ 255 ∧ r.LimbsLt 51 := by
    unfold r
    unfold FieldElement51.LimbsLt
    rw [FieldElement51.asNat_eq, Nat.forall_lt_five]
    simp only [Array.getElem!_Nat_eq, Array.make_val, List.getElem!_cons_zero,
      List.getElem!_cons_succ]
    simp only [*, Nat.shiftRight_eq_div_pow, Array.getElem!_to_slice]
    rw [Array.limb_of_window_zero bytes 0 (by simp),
      Array.limb_of_window bytes 6 3 (by simp) (by norm_num),
      Array.limb_of_window bytes 12 6 (by simp) (by norm_num),
      Array.limb_of_window bytes 19 1 (by simp) (by norm_num),
      Array.limb_of_window bytes 24 12 (by simp) (by norm_num)]
    simp only [Nat.reduceMul, Nat.reduceAdd, pow_zero, Nat.div_one]
    exact ⟨Nat.limbs51_eq_mod _, Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity),
      Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity)⟩
  clear * - hv
  check_contract

end e04.field.FieldElement51
