import Mathlib
import DigitSums.H1.Q13246.Euler
import DigitSums.H1.Q13246.LogSum
import DigitSums.H1.Q13246.Core1
import DigitSums.H1.Q13246.Core2
import DigitSums.H1.Q13246.Core3

open Real MeasureTheory
noncomputable section
namespace DigitSums.H1.Q13246

theorem qk_half (k : ℤ) : qk (1 / 2) k = 1 / (π ^ 2 * ((k : ℝ) + 1 / 2) ^ 2) := by
  unfold qk
  have : Real.sin (π * (1 / 2)) = 1 := by
    rw [show π * (1 / 2) = π / 2 by ring]; exact Real.sin_pi_div_two
  rw [this]
  have h2 : (1 / 2 + (k : ℝ)) = (k : ℝ) + 1 / 2 := by ring
  rw [h2]; norm_num

theorem pair_le (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (j : ℕ) (hj : 1 ≤ j) :
    qk u j + qk u (-((j : ℤ) + 1)) ≤ 2 * (1 / (π ^ 2 * ((j : ℝ) + 1 / 2) ^ 2)) := by
  have hpi := Real.pi_pos
  set τ := u - 1 / 2 with hτ
  set a : ℝ := (j : ℝ) + 1 / 2 with ha
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have ha32 : 3 / 2 ≤ a := by rw [ha]; linarith
  have hτ2 : |τ| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have hτ2' : τ ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg τ, sq_abs τ]
  have hsin : Real.sin (π * u) = Real.cos (π * τ) := by
    rw [show π * u = π * τ + π / 2 by rw [hτ]; ring, Real.sin_add_pi_div_two]
  have hc := cos_sq_le τ hτ2
  have e1 : (u + (((j : ℤ) : ℝ))) = τ + a := by push_cast; rw [hτ, ha]; ring
  have e2 : (u + (((-((j : ℤ) + 1)) : ℤ) : ℝ)) = τ - a := by push_cast; rw [hτ, ha]; ring
  unfold qk
  rw [e1, e2, hsin]
  set c := Real.cos (π * τ) ^ 2 with hcdef
  have hc0 : 0 ≤ c := by positivity
  have ha2 : 0 < a := by linarith
  have hp : 0 < a + τ := by nlinarith [abs_le.1 hτ2]
  have hm : 0 < a - τ := by nlinarith [abs_le.1 hτ2]
  have hq1 : 0 < (τ + a) ^ 2 := by nlinarith
  have hq2 : 0 < (τ - a) ^ 2 := by nlinarith
  have hpoly : c * (a ^ 2 + τ ^ 2) * a ^ 2 ≤ (a ^ 2 - τ ^ 2) ^ 2 := by
    have h1 : c * (a ^ 2 + τ ^ 2) * a ^ 2 ≤ (1 - 4 * τ ^ 2) * (a ^ 2 + τ ^ 2) * a ^ 2 := by
      have : 0 ≤ (a ^ 2 + τ ^ 2) * a ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hc this]
    have h2 : (1 - 4 * τ ^ 2) * (a ^ 2 + τ ^ 2) * a ^ 2 ≤ (a ^ 2 - τ ^ 2) ^ 2 := by
      have : 0 ≤ τ ^ 2 * (a ^ 2 * (4 * a ^ 2 - 3) + τ ^ 2 * (1 + 4 * a ^ 2)) := by
        have : 0 ≤ 4 * a ^ 2 - 3 := by nlinarith
        positivity
      nlinarith [this]
    linarith
  have hne1 : a + τ ≠ 0 := hp.ne'
  have hne2 : a - τ ≠ 0 := hm.ne'
  have hne3 : a ^ 2 - τ ^ 2 ≠ 0 := (by nlinarith : 0 < a ^ 2 - τ ^ 2).ne'
  have hgoal : c / (π ^ 2 * (τ + a) ^ 2) + c / (π ^ 2 * (τ - a) ^ 2) =
      c * (2 * (a ^ 2 + τ ^ 2)) / (π ^ 2 * (a ^ 2 - τ ^ 2) ^ 2) := by
    rw [show τ + a = a + τ by ring, show τ - a = -(a - τ) by ring, neg_sq]
    have : a ^ 2 - τ ^ 2 = (a - τ) * (a + τ) := by ring
    rw [this]
    field_simp
    ring
  rw [hgoal, div_le_iff₀ (by positivity)]
  have : 2 * (1 / (π ^ 2 * a ^ 2)) * (π ^ 2 * (a ^ 2 - τ ^ 2) ^ 2) = 2 * (a ^ 2 - τ ^ 2) ^ 2 / a ^ 2 := by
    field_simp
  rw [this, le_div_iff₀ (by positivity)]
  nlinarith [hpoly]

end DigitSums.H1.Q13246
end
