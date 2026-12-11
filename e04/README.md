# Example 04: Curve25519 serial u64 arithmetic

This example verifies the field and scalar arithmetic of the `curve25519-dalek`
serial `u64` backend. The [Rust code](src/) expresses its contracts with
Anodized, and the [Lean proofs](anodized-verify-aeneas/Proofs.lean) verify them.

For example, the [field operators](src/field/ops.rs) pair each trait implementation
with the specified function it calls. The [field constructors](src/field/constructors.rs)
remain usable in constant expressions. Their contracts live on adjacent accessors.
The [scalar indexing contracts](src/scalar/indexing.rs) describe a concrete read
or write through the reference because the pinned Aeneas translator cannot extract
the postcondition on the returned borrow.

For the two external modules, Lake uses the [handwritten models](anodized-verify-aeneas/models/translation/).
They connect the extracted integer operations to `Anodized.logic`. When the Rust
backend starts using a new external operation, its signature appears in the
regenerated `translation/FunsExternal.lean` template.

The backend and its arithmetic proofs are adapted from
[BAIF’s curve25519-dalek fork at commit `f6351dfe`](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork/tree/f6351dfe59cdd894f94260bc66de33d6bff8e6f6).
The upstream code is licensed under the [BSD 3-Clause license](LICENSE).
