# Example 04: Curve25519 serial u64 arithmetic

This example verifies the field and scalar arithmetic of the `curve25519-dalek`
serial `u64` backend. The [Rust code](src/) expresses its specs with
Anodized, and the [Lean proofs](anodized-verify-aeneas/Proofs.lean) verify them.

The [field](src/field.rs) and [scalar](src/scalar.rs) modules follow the upstream
file layout and item order. Specs are attached directly where possible.
For example, the field constructors remain `const fn` and have nearby accessors
with specs. The scalar indexing shims specify a read or write through the
returned reference.

The [conditional operations](src/conditional.rs) use a one-bit choice and a
word mask to select, assign, or swap limbs. Their proofs check the result for
both choices. Machine-code timing is outside the scope of this example.

For the two external modules, Lake uses the [handwritten models](anodized-verify-aeneas/models/translation/).
They connect the extracted integer operations to `Anodized.logic`. When the Rust
backend starts using a new external operation, its signature appears in the
regenerated `translation/FunsExternal.lean` template.

The backend and its arithmetic proofs are adapted from
[BAIF’s curve25519-dalek fork at commit `f6351dfe`](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork/tree/f6351dfe59cdd894f94260bc66de33d6bff8e6f6).
The upstream code is licensed under the [BSD 3-Clause license](LICENSE).
