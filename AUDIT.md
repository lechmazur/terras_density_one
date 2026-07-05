# Auditing this Lean proof

The trusted statement is [`Challenge.lean`](Challenge.lean). It imports only
`Mathlib`, defines the project vocabulary used in the theorem statements, and
states the comparator targets:

- `TerrasDensity.HasNatDensity.of_superset_of_tendsto_one`
- `TerrasDensity.card_contracting_words_asymptotic`
- `TerrasDensity.finiteStoppingTimeSet_natDensity_one`
- `TerrasDensity.finiteStoppingTime_natDensity_one`

The proof is the `TerrasDensity` library. [`Solution.lean`](Solution.lean)
imports that library so comparator can verify that the proved declarations match
the trusted statements in `Challenge.lean`.

## Validation run

Run from the repository root:

```bash
lake exe cache get
lake build TerrasDensity Challenge Solution
tools/check_no_sorry.sh
scripts/audit_sorries.sh .
lake env lean AxiomAudit.lean
```

Validation performed on 2026-07-05 UTC:

- `lake exe cache get`: completed successfully; mathlib cache reported no files
  to download and decompressed 8294 files.
- `lake build TerrasDensity Challenge Solution`: completed successfully.
- `tools/check_no_sorry.sh`: no `sorry`, `admit`, `axiom`, or `unsafe`
  occurrences in the proof library or `Solution.lean`.
- `scripts/audit_sorries.sh .`: no placeholders in proof Lean files; excludes
  `Challenge.lean` by design.
- `lake env lean AxiomAudit.lean`: all public theorem targets depend only on
  `propext`, `Classical.choice`, and `Quot.sound`.
- `lake env comparator comparator.json`: completed successfully.

The build emits non-fatal linter warnings. They are not kernel errors and do
not introduce assumptions.

## Axiom audit

The axiom audit printed:

```text
'TerrasDensity.HasNatDensity.of_superset_of_tendsto_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'TerrasDensity.card_contracting_words_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound]
'TerrasDensity.finiteStoppingTimeSet_natDensity_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'TerrasDensity.finiteStoppingTime_natDensity_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Comparator check

Comparator is an external Lean proof checker harness. It compares a trusted
challenge module against a solution module, checks permitted axioms, and replays
the solution through the Lean kernel.

Install `landrun`, `lean4export`, and `comparator` so their binaries are on
`PATH`. Use versions compatible with the pinned Lean toolchain
`leanprover/lean4:v4.30.0-rc2`; the corresponding tags are available for
`lean4export` and `comparator`.

The installer used for this audit is:

```bash
TOOLS="$PWD/.tools/comparator"
scripts/install_comparator_tools.sh "$TOOLS"
export PATH="$TOOLS/bin:$PATH"
```

Then run from the repository root:

```bash
lake env comparator comparator.json
```

The validated tool versions were:

```text
comparator v4.30.0-rc2, commit 95e46e658f5955ba1b01596d4ac668630476008c
lean4export v4.30.0-rc2, commit 12581a6b680d8478175596338eb2d53383a323e3
landrun v0.1.15, commit 1a5085c31a4e15b371e632a67b5c93a180901e0a
```

The successful comparator run ended with:

```text
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

See also:

- [`ASSUMPTIONS.md`](ASSUMPTIONS.md) for the proof boundary and placeholder
  audit scope.
- [`STATEMENT_MAP.md`](STATEMENT_MAP.md) for the theorem-to-Lean declaration
  map.
- [`VERSION.txt`](VERSION.txt) for toolchain and validation metadata.
