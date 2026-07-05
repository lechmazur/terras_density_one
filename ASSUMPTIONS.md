# Assumptions audit

This file records the proof boundary for the published Lean artifact.

## Trusted base

The checked proof is a Lean 4/mathlib development. Its trusted base is:

- Lean kernel `4.30.0-rc2`.
- The mathlib dependency pinned in `lake-manifest.json`.
- The standard axioms permitted by `comparator.json`:
  `propext`, `Quot.sound`, and `Classical.choice`.

The proof library does not introduce project axioms, `unsafe` definitions,
`admit`, or unproved `sorry` placeholders.

## Statement/proof split

`Challenge.lean` is the trusted statement file for comparator. It intentionally
contains `sorry` proofs for the four theorem statements being checked.

`Solution.lean` imports the proved `TerrasDensity` library. Comparator checks
that the declarations imported by `Solution.lean` have the same theorem
statements as `Challenge.lean`, use only the permitted axioms above, and are
accepted by the Lean kernel.

The no-placeholder audit excludes `Challenge.lean` by design and checks the
proof library instead.

## External mathematical inputs

No external mathematical theorem is imported as a project axiom. The published
Lean route is self-contained apart from mathlib.

The Collatz step is defined directly in
[`TerrasDensity/Support/CollatzStep.lean`](TerrasDensity/Support/CollatzStep.lean).
The package does not import any theorem asserting the full Collatz conjecture.

## Not part of the checked proof

README text, bibliographic context, CCChallenge references, and informal
discussion are explanatory. The checked artifact is the Lean code plus the
comparator statement/proof comparison.

The Lean development proves the density-one theorem for finite accelerated
stopping time. It does not prove the full Collatz conjecture.

## Audit commands

The proof-library placeholder audit is:

```bash
scripts/audit_sorries.sh .
tools/check_no_sorry.sh
```

The axiom audit is:

```bash
lake env lean AxiomAudit.lean
```

The statement/proof comparison is:

```bash
TOOLS="$PWD/.tools/comparator"
scripts/install_comparator_tools.sh "$TOOLS"
export PATH="$TOOLS/bin:$PATH"
lake env comparator comparator.json
```
