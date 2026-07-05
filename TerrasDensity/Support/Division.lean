import TerrasDensity.Support.CollatzStep

/-!
# Natural Division Lemmas

Facts about the natural-number division operations that occur in even Collatz
branches.
-/

namespace TerrasDensity

lemma div_two_mul_two_of_even {n : Nat} (hn : Even n) :
    n / 2 * 2 = n :=
  Nat.div_mul_cancel (even_iff_two_dvd.mp hn)

lemma two_mul_div_two_of_even {n : Nat} (hn : Even n) :
    2 * (n / 2) = n := by
  simpa [Nat.mul_comm] using div_two_mul_two_of_even hn

end TerrasDensity
