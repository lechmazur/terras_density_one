# A Lean Formalization of Terras's Finite-Stopping-Time Density-One Theorem

This repository contains a standalone Lean 4/mathlib formalization of the
Terras finite-stopping-time density-one theorem for the accelerated Collatz map.

For the accelerated map

```lean
def accelerated (n : Nat) : Nat :=
  if Even n then n / 2 else (3 * n + 1) / 2
```

the main checked theorem is:

```lean
TerrasDensity.finiteStoppingTime_natDensity_one :
  HasNatDensity {n : Nat | ∃ k : Nat, accelerated^[k] n < n} 1
```

This says that the set of natural numbers whose accelerated Collatz orbit drops
below its starting value after finitely many steps has natural density one.

## Trusted Statement

Read [`Challenge.lean`](Challenge.lean) first. It imports only `Mathlib`,
defines the vocabulary used in the public statements, and contains the
comparator targets:

- `TerrasDensity.HasNatDensity.of_superset_of_tendsto_one`
- `TerrasDensity.card_contracting_words_asymptotic`
- `TerrasDensity.finiteStoppingTimeSet_natDensity_one`
- `TerrasDensity.finiteStoppingTime_natDensity_one`

[`Solution.lean`](Solution.lean) imports the proved `TerrasDensity` library for
comparison against the challenge statements.

## Proof Layout

The top-level module [`TerrasDensity.lean`](TerrasDensity.lean) imports the
proof endpoint in
[`TerrasDensity/FiniteStoppingTime.lean`](TerrasDensity/FiniteStoppingTime.lean).

The main components are:

- [`TerrasDensity/Core/Defs.lean`](TerrasDensity/Core/Defs.lean): the standard,
  accelerated, and odd-only Collatz maps.
- [`TerrasDensity/Parity`](TerrasDensity/Parity): parity words, residue classes
  modulo powers of two, and contraction thresholds.
- [`TerrasDensity/Density/NaturalDensity.lean`](TerrasDensity/Density/NaturalDensity.lean):
  natural-density definitions and residue-class density lemmas.
- [`TerrasDensity/Probability`](TerrasDensity/Probability): bitstring counting,
  binomial-tail bounds, and the contracting-word asymptotic.

The standalone support modules under
[`TerrasDensity/Support`](TerrasDensity/Support) provide the elementary division,
residue, powers-of-two, and Collatz-step facts used by the proof. This bundle
does not import any statement of the Collatz conjecture.

## Checking

This project uses Lean `4.30.0-rc2` and mathlib, pinned by:

- [`lean-toolchain`](lean-toolchain)
- [`lakefile.toml`](lakefile.toml)
- [`lake-manifest.json`](lake-manifest.json)

To check the Lean proof:

```bash
lake exe cache get
lake build TerrasDensity Challenge Solution
tools/check_no_sorry.sh
scripts/audit_sorries.sh .
lake env lean AxiomAudit.lean
```

`Challenge.lean` intentionally has statement placeholders for comparator. The
no-placeholder check is scoped to the proof library and `Solution.lean`.

For an independent statement/proof comparison, use
[`comparator.json`](comparator.json):

```bash
lake env comparator comparator.json
```

This requires `landrun`, `lean4export`, and `comparator` on `PATH`, with
versions compatible with Lean `v4.30.0-rc2`. A reproducible installer for the
matching versions is provided:

```bash
TOOLS="$PWD/.tools/comparator"
scripts/install_comparator_tools.sh "$TOOLS"
export PATH="$TOOLS/bin:$PATH"
lake env comparator comparator.json
```

Audit metadata:

- [Assumptions audit](ASSUMPTIONS.md)
- [Statement map](STATEMENT_MAP.md)
- [Version data](VERSION.txt)
- [Comparator/audit workflow](AUDIT.md)

The CCChallenge literature entry corresponding to the theorem is `Terras1976`,
"A stopping time problem on the positive integers".

## Notes

The proof artifact is the Lean code checked by Lake and, for statement matching,
by the comparator workflow.
