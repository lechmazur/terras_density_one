# Statement map

This map connects the theorem content to the Lean declarations in the published
bundle.

| Content | Lean declaration | File | Status |
| --- | --- | --- | --- |
| Trusted comparator statements | same four names below | `Challenge.lean` | Statement-only, intentionally uses `sorry` |
| Comparator solution module | imports proof library | `Solution.lean` | Checked by Lake and comparator |
| Accelerated Collatz map | `TerrasDensity.accelerated` | `TerrasDensity/Core/Defs.lean` | Defined |
| Natural density predicate | `TerrasDensity.HasNatDensity` | `TerrasDensity/Density/NaturalDensity.lean` | Defined |
| Superset density bridge | `TerrasDensity.HasNatDensity.of_superset_of_tendsto_one` | `TerrasDensity/Density/NaturalDensity.lean` | Proved |
| Contracting parity-word asymptotic | `TerrasDensity.card_contracting_words_asymptotic` | `TerrasDensity/Probability/Asymptotic.lean` | Proved |
| Finite-stopping-time set density one | `TerrasDensity.finiteStoppingTimeSet_natDensity_one` | `TerrasDensity/FiniteStoppingTime.lean` | Proved |
| Published finite-stopping-time theorem | `TerrasDensity.finiteStoppingTime_natDensity_one` | `TerrasDensity/FiniteStoppingTime.lean` | Proved |

## Comparator targets

The four declarations listed in `comparator.json` are:

```text
TerrasDensity.HasNatDensity.of_superset_of_tendsto_one
TerrasDensity.card_contracting_words_asymptotic
TerrasDensity.finiteStoppingTimeSet_natDensity_one
TerrasDensity.finiteStoppingTime_natDensity_one
```

## Scope notes

The repository formalizes Terras's finite-stopping-time density-one theorem for
the accelerated Collatz map. It does not claim a formal proof of the full
Collatz conjecture and does not import any theorem asserting the full Collatz
conjecture.
