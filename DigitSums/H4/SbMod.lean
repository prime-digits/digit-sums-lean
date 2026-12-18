import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

theorem digitsSum_modEq (b : ℕ) (hb : 2 ≤ b) (y : ℕ) : (Nat.digits b y).sum ≡ y [MOD (b - 1)] := by
  rcases Nat.eq_or_lt_of_le hb with h | h
  · subst h; exact Nat.modEq_one
  · have h1 : b % (b - 1) = 1 := by
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
      have : c + 2 = 1 + (c + 1) := by ring
      rw [show c + 2 - 1 = c + 1 by omega, this, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    exact (Nat.modEq_digits_sum (b - 1) b h1 y).symm

theorem e_add_int (t : ℝ) (z : ℤ) : Spec.e (t + z) = Spec.e t := by
  unfold Spec.e
  have : 2 * (Real.pi : ℂ) * Complex.I * ((t + z : ℝ) : ℂ)
      = 2 * Real.pi * Complex.I * t + z * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem sb_resonant (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (z : ℤ) (hz : ((b : ℝ) - 1) * γ = z)
    (n : ℤ) (hn : 0 ≤ n) : Spec.e (γ * (Spec.sb b n : ℝ)) = Spec.e (γ * (n : ℝ)) := by
  have h := digitsSum_modEq b hb n.toNat
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd.mp h)
  have hb' : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
  rw [hb'] at hk
  have hn' : ((n.toNat : ℤ)) = n := Int.toNat_of_nonneg hn
  have hkR : (n : ℝ) - (Spec.sb b n : ℝ) = ((b : ℝ) - 1) * k := by
    have : (n : ℤ) - (Spec.sb b n : ℤ) = ((b : ℤ) - 1) * k := by
      unfold Spec.sb; rw [← hn']; exact hk
    exact_mod_cast this
  have : γ * (Spec.sb b n : ℝ) = γ * n + ((-k * z : ℤ) : ℝ) := by
    have : γ * (Spec.sb b n : ℝ) = γ * n - γ * (((b : ℝ) - 1) * k) := by rw [← hkR]; ring
    rw [this]; push_cast; rw [← hz]; ring
  rw [this, e_add_int]

theorem norm_e (t : ℝ) : ‖Spec.e t‖ = 1 := by
  unfold Spec.e
  have : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this]; exact Complex.norm_exp_ofReal_mul_I _

theorem e_add (s t : ℝ) : Spec.e (s + t) = Spec.e s * Spec.e t := by
  unfold Spec.e
  rw [← Complex.exp_add]; congr 1; push_cast; ring

end H4
