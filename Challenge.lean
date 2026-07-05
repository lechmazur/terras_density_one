import Mathlib

/-!
Trusted public statements for the Terras finite-stopping-time density-one
formalization.

This file is intentionally statement-only for comparator-style audits. It
imports only `Mathlib`, defines the vocabulary used in the public theorem
statements, and states the targets checked against `Solution.lean`.
-/

noncomputable section

namespace TerrasDensity

open Filter
open scoped Topology

/-- The standard Collatz map. -/
def collatzStep (n : Nat) : Nat :=
  if Even n then n / 2 else 3 * n + 1

/-- The accelerated Collatz map that divides by one factor of two on every branch. -/
def accelerated (n : Nat) : Nat :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- A parity word of length `k`; `true` means the odd branch. -/
abbrev ParityWord (k : Nat) : Type :=
  Fin k -> Bool

/-- The number of odd branch bits in a parity word. -/
def numOdd {k : Nat} (w : ParityWord k) : Nat :=
  (Finset.univ.filter fun i : Fin k => w i).card

/-- Count elements of a set below `N`. -/
noncomputable def natCount (s : Set Nat) (N : Nat) : Nat :=
  @Nat.count (fun n => n ∈ s) (fun n => Classical.propDecidable (n ∈ s)) N

/-- Natural-density counting ratio below `N`. -/
noncomputable def natCountingRatio (s : Set Nat) (N : Nat) : Real :=
  (natCount s N : Real) / (N : Real)

/-- Natural density for subsets of the natural numbers. -/
def HasNatDensity (s : Set Nat) (d : Real) : Prop :=
  Tendsto (fun N : Nat => natCountingRatio s N) atTop (nhds d)

/-- The set of inputs with finite accelerated stopping time. -/
def finiteStoppingTimeSet : Set Nat :=
  {n | ∃ k : Nat, accelerated^[k] n < n}

/-- Superset principle used to pass from finite residue-class densities to density one. -/
theorem HasNatDensity.of_superset_of_tendsto_one {A : Nat -> Set Nat} {S : Set Nat}
    {d : Nat -> Real} (hsub : ∀ k, A k ⊆ S)
    (hA : ∀ k, HasNatDensity (A k) (d k))
    (hd : Tendsto d atTop (nhds 1)) :
    HasNatDensity S 1 := by
  sorry

/-- The normalized count of contracting parity words tends to one. -/
theorem card_contracting_words_asymptotic :
    Tendsto
      (fun k =>
        ((Fintype.card {w : ParityWord k // 3 ^ numOdd w < 2 ^ k}) : Real)
          / 2 ^ k)
      atTop
      (nhds 1) := by
  sorry

/-- The finite-stopping-time set has natural density one. -/
theorem finiteStoppingTimeSet_natDensity_one :
    HasNatDensity finiteStoppingTimeSet 1 := by
  sorry

/-- Terras finite-stopping-time density-one theorem for the accelerated Collatz map. -/
theorem finiteStoppingTime_natDensity_one :
    HasNatDensity {n : Nat | ∃ k : Nat, accelerated^[k] n < n} 1 := by
  sorry

end TerrasDensity
