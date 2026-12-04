import Lean
import SpecModels

open Lean Elab Command

/-- Unfold the extracted predicates of an Anodized contract and their generated
closure calls during symbolic execution. -/
elab "anodized_contract" fnIdent:ident : command => do
  let declName := fnIdent.getId
  let .str ns fn := declName | throwErrorAt fnIdent "expected a function name"
  let prefixes := [ns.str ("__anodized_fn_requires_" ++ fn), ns.str ("__anodized_fn_ensures_" ++ fn)]
  let env ← getEnv
  let some idx := env.getModuleIdx? `translation.Funs | throwError "expected translation.Funs"
  let names := env.header.moduleData[idx.toNat]!.constNames.filter fun n =>
    prefixes.contains n || (prefixes.any (·.isPrefixOf n) &&
      (n.getString! == "call_once" || n.getString! == "call"))
  if names.isEmpty then throwErrorAt fnIdent "no extracted contract for {declName}"
  let ids := names.map mkIdent
  for id in ids do
    elabCommand (← `(attribute [local step_simps] $id:ident))

open Aeneas Std Result

theorem of_requires_true {m : Result Bool} {P : Prop} (h : m = ok true)
    (hs : m ⦃ b => b = true → P ⦄) : P := by
  simp only [h, Std.WP.spec_ok] at hs
  exact hs trivial

theorem eq_ok_iff {α} {m : Result α} {v : α} :
    m = ok v ↔ Std.WP.spec m (fun x => x = v) := by
  cases m <;> simp

theorem limbValue_asNat (a : Std.Array Std.U64 5#usize) (bits : Nat) :
    limbValue a.val bits 5 = (a.asNat bits : Int) := by
  simp [limbValue, Array.asNat_eq_sum, Array.getElem!_Nat_eq]

theorem byteValue_asNat {n : Std.Usize} (a : Std.Array Std.U8 n) :
    byteValue a.val n.val = (a.asNat 8 : Int) := by
  simp [byteValue, Array.asNat_eq_sum, Array.getElem!_Nat_eq]

theorem wideValue_asNat (a : Std.Array U128 9#usize) :
    limbValue a.val 52 9 = (a.asNat 52 : Int) := by
  simp [limbValue, Array.asNat_eq_sum, Array.getElem!_Nat_eq]

theorem bytes32_asNat (a : Std.Array U8 32#usize) : byteValue a.val 32 = (a.asNat 8 : Int) :=
  byteValue_asNat a

theorem bytes64_asNat (a : Std.Array U8 64#usize) : byteValue a.val 64 = (a.asNat 8 : Int) :=
  byteValue_asNat a
