# Terras Finite-Stopping-Time Density One

This note is explanatory. The checked artifact is the Lean code.

Let

```lean
def accelerated (n : Nat) : Nat :=
  if Even n then n / 2 else (3 * n + 1) / 2
```

and define natural density by

```lean
def HasNatDensity (s : Set Nat) (d : Real) : Prop :=
  Tendsto (fun N : Nat => natCountingRatio s N) atTop (nhds d)
```

The published theorem is:

```lean
TerrasDensity.finiteStoppingTime_natDensity_one :
  HasNatDensity {n : Nat | ∃ k : Nat, accelerated^[k] n < n} 1
```

The proof follows the Terras parity-prefix route:

1. Length-`k` parity words are equivalent to residue classes modulo `2^k`.
2. A parity word with odd count `r` contracts for sufficiently large members
   of its residue class when `3^r < 2^k`.
3. The proportion of contracting parity words tends to one.
4. A finite union of contracting residue classes therefore gives lower-density
   approximations tending to one, and the finite-stopping-time set contains all
   of them.

The package also exposes the checked contracting-word asymptotic and the
natural-density superset bridge as comparator targets.
