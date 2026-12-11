module
public import AnodizedModel

/-! External types used by the e04 translation. -/

@[expose] public section
open Aeneas Aeneas.Std

@[rust_type "anodized_logic::arithmetic::int"]
noncomputable def anodized_logic.arithmetic.int : Type := Anodized.logic.int

@[rust_type "subtle::Choice"]
axiom subtle.Choice : Type
