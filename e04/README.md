# Example 04: Curve25519 serial u64 arithmetic

This self-contained crate extracts the serial `u64` backend from
[BAIF's curve25519-dalek fork](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork),
commit [`f6351dfe59cdd894f94260bc66de33d6bff8e6f6`](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork/commit/f6351dfe59cdd894f94260bc66de33d6bff8e6f6).

It provides `field::FieldElement51` (arithmetic modulo 2^255 - 19),
`scalar::Scalar52` (arithmetic modulo the scalar group order), and their numeric
constants. The field and scalar arithmetic and their original tests are retained;
`Scalar52::shr1_assign` is made public so it can be used without Dalek's parent
modules. The upstream `u64.rs` becomes `src/lib.rs`. It retains `#![no_std]`,
but Anodized 0.8 and its logical integer implementation depend on `std`, so the
specified crate does not currently support targets without `std`.

The constants module omits Edwards points and precomputed lookup tables, which
require Dalek's higher-level group implementation. Numeric field and scalar
constants are public; the three field constants previously gated by `digest`
are available unconditionally. No dependency on the original checkout or on
the full `curve25519-dalek` crate is needed.

The optional `zeroize` feature is enabled by default. Upstream copyright notices
and the BSD 3-Clause license are retained in the source and [LICENSE](LICENSE).
Lean checks all 47 field, scalar, and adapter contracts in `Obligations.lean`.

From the workspace root:

```sh
cargo build -p e04
cargo build -p e04 --no-default-features
cargo test -p e04
RUSTFLAGS='--cfg anodized_panic' cargo test -p e04
```

The `anodized-verify-aeneas` directory uses the same pinned Aeneas release and
Lean toolchain as the other examples. To install the tools and regenerate the
committed Lean translation and JSON source map:

```sh
./scripts/install-aeneas.sh e04
./scripts/translate-aeneas.sh e04
cd e04/anodized-verify-aeneas
lake exe cache get
lake build --wfail
```

The full build checks each contract against its extracted Rust precondition,
implementation, and postcondition. `Arithmetic/` contains the backend proofs
adapted from the pinned fork. `SpecModels.lean` proves what the executable
Anodized predicates compute. `Proofs.lean` applies the backend theorems to those
predicates.

The specifications follow the public contracts in the reference fork's
`curve25519-dalek/lean/Proofs/Backend/Serial/U64/{Field,Scalar}` directories,
using `FieldElement51.asNat`, `Scalar52.asNat`, and `LimbsLt` as the representation
models. The Rust equivalents live in `src/specs.rs` and `src/specs/`.

| Operations | Specification location | Upstream contracts |
| --- | --- | --- |
| Field reduction, serialization, repeated squaring, square, doubled square | `src/field.rs` | `Reduce`, `ToBytes`, `Pow2k`, `Square`, `Square2`, `SquareLimbs` |
| Field constructors, arithmetic operators, assignment, negation, conditional operations, zero/one/minus-one | `src/specs/field.rs` | `FromLimbs`, `FromBytes`, `Add*`, `Sub*`, `Mul*`, `Neg*`, `Conditional*`, `Zero`, `One`, `MinusOne` |
| Scalar encodings, arithmetic, internal products, Montgomery operations | `src/scalar.rs` | `FromBytes*`, `ToBytes`, `Add`, `Sub`, `Mul*`, `Square*`, `Montgomery*`, `AsMontgomery`, `FromMontgomery`, `M` |
| Scalar shift, conditional addition of L, indexing, zero | `src/specs/scalar.rs` | `Shr1Assign`, `ConditionalAddL`, `Index`, `IndexMut`, `Zero` |

Contracts preserve the fork's limb bounds and numeric hypotheses, including
`a * b < 2^260 * L` for Montgomery multiplication. Integer-valued models use
`anodized::arithmetic::int` to avoid overflow. `pow2k`'s mathematical result is
evaluated by modular squaring rather than constructing its exponential-sized
unreduced value.

Anodized 0.8 cannot attach its generated specification items to external traits
or use its closures in const functions. These operations have specified adapters
that call the original implementations. Stateful adapters take an initial value,
mutate a copy, and return the final state (plus any return value), making both
states available to the extracted predicates. The index adapter returns the read
value; the mutable index adapter specifies a concrete write and the preservation
of other limbs, rather than quantifying over Aeneas's borrow continuation.
These are contracts on the adapters, not annotations on the original methods.
Numeric curve constants, formatting, and zeroization are not specified here.

Extraction uses the default crate features, including `zeroize`. The generated
`TypesExternal.lean` and `FunsExternal.lean` contain axioms for external types
and functions, including Anodized logical integers, `subtle`, and `zeroize`.
`IntExternal.lean` states the assumptions about logical integer operations used
by the proofs. `Arithmetic/External.lean` states the behavior assumed for
`subtle::Choice`, conditional operations, and constructing a reversed
`usize` range.
