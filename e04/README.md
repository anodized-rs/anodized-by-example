# Example 04: Curve25519 serial u64 arithmetic

This self-contained `no_std` crate extracts the serial `u64` backend from
[BAIF's curve25519-dalek fork](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork),
commit `95b5831c63ff1c5f6287bd3a77569412a9afdbfb`.

It provides `field::FieldElement51` (arithmetic modulo 2^255 - 19),
`scalar::Scalar52` (arithmetic modulo the scalar group order), and their numeric
constants. The field and scalar arithmetic and their tests are copied unchanged;
`Scalar52::shr1_assign` is made public so it can be used without Dalek's parent
modules. The upstream `u64.rs` becomes `src/lib.rs`, with `no_std` enabled.

The constants module omits Edwards points and precomputed lookup tables, which
require Dalek's higher-level group implementation. Numeric field and scalar
constants are public; the three field constants previously gated by `digest`
are available unconditionally. No dependency on the original checkout or on
the full `curve25519-dalek` crate is needed.

The optional `zeroize` feature is enabled by default. Upstream copyright notices
and the BSD 3-Clause license are retained in the source and [LICENSE](LICENSE).
Anodized specifications and Lean proofs are subsequent steps of issue #12.

From the workspace root:

```sh
cargo build -p e04
cargo build -p e04 --no-default-features
cargo test -p e04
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

Extraction uses the default crate features, including `zeroize`. The generated
`TypesExternal.lean` and `FunsExternal.lean` contain axioms for external types
and functions, including `subtle` and `zeroize`; these are declarations rather
than verified models. The current Lake target checks the generated translation
only. Specifications and correctness proofs will extend this setup later.
