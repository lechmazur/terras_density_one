import TerrasDensity.Support.Division

/-!
# Powers Of Two

Small powers-of-two facts used by the Terras residue layer.
-/

namespace TerrasDensity

lemma two_pow_pos (k : Nat) :
    0 < 2 ^ k :=
  pow_pos (by norm_num) k

lemma two_pow_ne_zero (k : Nat) :
    2 ^ k ≠ 0 :=
  ne_of_gt (two_pow_pos k)

lemma two_pow_succ_two_mul (k : Nat) :
    2 ^ (k + 1) = 2 * 2 ^ k := by
  simpa [Nat.succ_eq_add_one] using (@Nat.pow_succ' 2 k)

lemma two_dvd_two_pow_succ (k : Nat) :
    2 ∣ 2 ^ (k + 1) := by
  refine ⟨2 ^ k, ?_⟩
  exact two_pow_succ_two_mul k

end TerrasDensity
