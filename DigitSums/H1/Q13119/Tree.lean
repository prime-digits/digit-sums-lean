import Mathlib
import DigitSums.H1.SpecB7LargeBase
import DigitSums.H1.B7FourierSplit

open Finset
noncomputable section
namespace DigitSums.H1.Q13119NS.Tree
open SpecB7LargeBase (phi)

/-- One level of the tree bound (proof of `eq:blocks-lowmass`): total weight of the `b` children is `≤ √b`
(Cauchy–Schwarz + exact Parseval). The strict saving `b^{1/2-δ1}` over three levels is NOT proved here. -/
theorem level_weight_le (b : ℕ) (hb : 1 ≤ b) (t : ℝ) :
    ∑ d ∈ range b, phi b ((t + (d : ℝ)) / (b : ℝ)) ≤ Real.sqrt b := by
  have hP := B7FourierSplit.parseval_phi_unit hb t
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range b) (fun _ => (1 : ℝ)) (fun d => phi b ((t + (d : ℝ)) / (b : ℝ)))
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, hP] at hcs
  apply Real.le_sqrt_of_sq_le
  exact hcs

/-- Equality in the one-level bound forces all children equal (flatness): `Σφ = √b` implies `φ_d = 1/√b`. -/
theorem level_weight_eq_flat (b : ℕ) (hb : 1 ≤ b) (t : ℝ)
    (h : ∑ d ∈ range b, phi b ((t + (d : ℝ)) / (b : ℝ)) = Real.sqrt b) :
    ∀ d ∈ range b, phi b ((t + (d : ℝ)) / (b : ℝ)) = 1 / Real.sqrt b := by
  have hP := B7FourierSplit.parseval_phi_unit hb t
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hsq : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hbpos.le
  have hs0 : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbpos
  -- Σ (φ_d - 1/√b)^2 = 1 - 2/√b·√b + b/b = 0
  have hz : ∑ d ∈ range b, (phi b ((t + (d : ℝ)) / (b : ℝ)) - 1 / Real.sqrt b) ^ 2 = 0 := by
    have : ∀ d ∈ range b, (phi b ((t + (d : ℝ)) / (b : ℝ)) - 1 / Real.sqrt b) ^ 2
        = phi b ((t + (d : ℝ)) / (b : ℝ)) ^ 2 - 2 / Real.sqrt b * phi b ((t + (d : ℝ)) / (b : ℝ)) + 1 / b := by
      intro d _
      field_simp
      nlinarith [hsq]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, hP, ← Finset.mul_sum, h]
    simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp
    nlinarith [hsq]
  intro d hd
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hz d hd
  have := pow_eq_zero_iff (two_ne_zero) |>.mp this
  linarith

end DigitSums.H1.Q13119NS.Tree
