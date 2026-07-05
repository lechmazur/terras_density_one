import Mathlib.Tactic

/-!
# Basic Collatz Step

This standalone publication bundle keeps the Collatz step definition local, so
the Terras density-one proof does not import any placeholder statement of the
Collatz conjecture.
-/

namespace TerrasDensity

/-- The standard Collatz map. -/
def collatzStep (n : Nat) : Nat :=
  if Even n then n / 2 else 3 * n + 1

lemma collatzStep_eq_div_two_of_even {n : Nat} (hn : Even n) :
    collatzStep n = n / 2 := by
  simp [collatzStep, hn]

lemma collatzStep_eq_three_mul_add_one_of_not_even {n : Nat} (hn : ¬ Even n) :
    collatzStep n = 3 * n + 1 := by
  simp [collatzStep, hn]

end TerrasDensity
