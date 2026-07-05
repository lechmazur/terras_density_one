import TerrasDensity.Support.CollatzStep

/-!
# Residue-Class Lemmas

This module contains the modular arithmetic lemmas used by the Terras parity
prefix equivalence.
-/

namespace TerrasDensity

lemma nat_modEq_three_mul_add_one {m a b : Nat} (h : Nat.ModEq m a b) :
    Nat.ModEq m (3 * a + 1) (3 * b + 1) :=
  ((Nat.ModEq.refl 3).mul h).add (Nat.ModEq.refl 1)

lemma nat_modEq_mul_left_modulus {a m n r : Nat} (h : Nat.ModEq m n r) :
    Nat.ModEq (a * m) (a * n) (a * r) := by
  rw [Nat.ModEq] at h ⊢
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  exact congrArg (fun t => a * t) h

lemma nat_modEq_div_two_of_modEq_mul_two_of_two_dvd {m n r : Nat}
    (hn : 2 ∣ n) (hr : 2 ∣ r) (h : Nat.ModEq (2 * m) n r) :
    Nat.ModEq m (n / 2) (r / 2) := by
  rcases hn with ⟨a, rfl⟩
  rcases hr with ⟨b, rfl⟩
  by_cases hm : m = 0
  · subst m
    simpa using h
  · have hraw : Nat.ModEq ((2 * m) / Nat.gcd (2 * m) 2) a b := by
      exact Nat.ModEq.cancel_left_div_gcd (by omega) h
    have hmod : (2 * m) / Nat.gcd (2 * m) 2 = m := by
      have hgcd : Nat.gcd (2 * m) 2 = 2 := by
        rw [Nat.gcd_comm]
        exact Nat.gcd_eq_left (by omega)
      rw [hgcd]
      exact Nat.mul_div_right m (by norm_num : 0 < 2)
    simpa [hmod, Nat.mul_div_right] using hraw

end TerrasDensity
