import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem heightReduced (N : ℝ) (hN : 0 ≤ N) (h : ℤ) (s : ℕ) (hs : 1 ≤ s)
    (hcop : IsCoprime h (s : ℤ)) :
    Spec.heightAtLeast N ((h : ℝ) / s) (min (s : ℝ) (N / s)) := by
  intro j hj
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hd : 0 ≤ Spec.dnint (j * ((h : ℝ) / s)) := abs_nonneg _
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  by_cases hdv : s ∣ j
  · have : (s : ℝ) ≤ j := by exact_mod_cast Nat.le_of_dvd (by omega) hdv
    have := min_le_left (s : ℝ) (N / s)
    nlinarith
  · have hnd : ¬ ((s : ℤ) ∣ (j : ℤ) * h) := by
      intro hd2
      apply hdv
      have : (s : ℤ) ∣ (j : ℤ) := by
        have hc : IsCoprime (s : ℤ) h := hcop.symm
        exact hc.dvd_of_dvd_mul_right hd2
      exact_mod_cast this
    have key : 1 / (s : ℝ) ≤ Spec.dnint (j * ((h : ℝ) / s)) := by
      unfold Spec.dnint
      set r := round (j * ((h : ℝ) / s))
      have : (j : ℝ) * ((h : ℝ) / s) - r = (((j : ℤ) * h - s * r : ℤ) : ℝ) / s := by
        push_cast; field_simp
      rw [this, abs_div, abs_of_pos hsR]
      have hne : ((j : ℤ) * h - s * r) ≠ 0 := by
        intro h0
        apply hnd
        exact ⟨r, by linarith⟩
      have : (1 : ℝ) ≤ |(((j : ℤ) * h - s * r : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hne
      exact div_le_div_of_nonneg_right this hsR.le
    have h3 : N / s ≤ N * Spec.dnint (j * ((h : ℝ) / s)) := by
      calc N / s = N * (1 / s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left key hN
    have := min_le_right (s : ℝ) (N / s)
    linarith

end DigitSums.H1
