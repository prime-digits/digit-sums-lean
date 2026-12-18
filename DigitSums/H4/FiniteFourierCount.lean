import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

lemma e_eq_pow (m : ℕ) (hm : 1 ≤ m) (d : ℤ) (j : ℕ) :
    Spec.e ((j : ℝ) * (d : ℝ) / m)
      = (Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / m))) ^ j := by
  unfold Spec.e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma omega_eq_one_iff (m : ℕ) (hm : 1 ≤ m) (d : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / m)) = 1 ↔ (m : ℤ) ∣ d := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have : ((d : ℂ) / m) = n := by
      have := hn
      rw [mul_comm (n : ℂ)] at this
      exact mul_left_cancel₀ hpi this
    have h2 : (d : ℂ) = n * m := by
      field_simp at this; rw [this]; ring
    have h3 : d = n * m := by exact_mod_cast h2
    exact ⟨n, by rw [h3]; ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    push_cast
    field_simp

theorem indicator_modEq_eq_sum (m : ℕ) (hm : 1 ≤ m) (s r : ℤ) :
    (if s ≡ r [ZMOD m] then (1 : ℂ) else 0)
      = (1 / (m : ℂ)) * ∑ j ∈ Finset.range m, Spec.e ((j : ℝ) * ((s - r : ℤ) : ℝ) / m) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  simp_rw [e_eq_pow m hm]
  set ω := Complex.exp (2 * Real.pi * Complex.I * (((s - r : ℤ) : ℂ) / m)) with hω
  have hdiv : s ≡ r [ZMOD m] ↔ (m : ℤ) ∣ (s - r) := by
    rw [Int.modEq_comm]; exact Int.modEq_iff_dvd
  by_cases h : s ≡ r [ZMOD m]
  · have h1 : ω = 1 := (omega_eq_one_iff m hm _).2 (hdiv.1 h)
    rw [if_pos h, h1]
    simp
    field_simp
  · have h1 : ω ≠ 1 := fun h' => h (hdiv.2 ((omega_eq_one_iff m hm _).1 h'))
    have hpow : ω ^ m = 1 := by
      rw [hω, ← Complex.exp_nat_mul]
      rw [Complex.exp_eq_one_iff]
      exact ⟨(s - r), by push_cast; field_simp⟩
    rw [if_neg h, geom_sum_eq h1, hpow]
    simp
