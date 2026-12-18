import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

theorem bilinear_cauchy {κ ι : Type*} (K : Finset κ) (S : Finset ι) (α : κ → ℂ) (β : ι → ℂ)
    (F : κ → ι → ℂ) :
    ‖∑ k ∈ K, ∑ x ∈ S, α k * β x * F k x‖ ^ 2
      ≤ (∑ x ∈ S, ‖β x‖ ^ 2) *
        ∑ k₁ ∈ K, ∑ k₂ ∈ K, ‖α k₁‖ * ‖α k₂‖ * ‖∑ x ∈ S, F k₁ x * (starRingEnd ℂ) (F k₂ x)‖ := by
  set G : ι → ℂ := fun x => ∑ k ∈ K, α k * F k x with hG
  have h1 : ∑ k ∈ K, ∑ x ∈ S, α k * β x * F k x = ∑ x ∈ S, β x * G x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h2 : ‖∑ x ∈ S, β x * G x‖ ≤ ∑ x ∈ S, ‖β x‖ * ‖G x‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_mul]
  have h3 : (∑ x ∈ S, ‖β x‖ * ‖G x‖) ^ 2 ≤ (∑ x ∈ S, ‖β x‖ ^ 2) * ∑ x ∈ S, ‖G x‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq S _ _
  have h4 : ∑ x ∈ S, ‖G x‖ ^ 2 ≤
      ∑ k₁ ∈ K, ∑ k₂ ∈ K, ‖α k₁‖ * ‖α k₂‖ * ‖∑ x ∈ S, F k₁ x * (starRingEnd ℂ) (F k₂ x)‖ := by
    have e : ((∑ x ∈ S, ‖G x‖ ^ 2 : ℝ) : ℂ)
        = ∑ k₁ ∈ K, ∑ k₂ ∈ K, α k₁ * (starRingEnd ℂ) (α k₂) *
            ∑ x ∈ S, F k₁ x * (starRingEnd ℂ) (F k₂ x) := by
      push_cast
      have : ∀ x ∈ S, ((‖G x‖ : ℂ) ^ 2) = G x * (starRingEnd ℂ) (G x) := by
        intro x _
        rw [Complex.mul_conj']
      rw [Finset.sum_congr rfl this]
      simp only [hG, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      conv_lhs => enter [2, c]; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    have hnn : 0 ≤ ∑ x ∈ S, ‖G x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have : ∑ x ∈ S, ‖G x‖ ^ 2 = ‖((∑ x ∈ S, ‖G x‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [this, e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
  calc ‖∑ k ∈ K, ∑ x ∈ S, α k * β x * F k x‖ ^ 2
      = ‖∑ x ∈ S, β x * G x‖ ^ 2 := by rw [h1]
    _ ≤ (∑ x ∈ S, ‖β x‖ * ‖G x‖) ^ 2 := by gcongr
    _ ≤ (∑ x ∈ S, ‖β x‖ ^ 2) * ∑ x ∈ S, ‖G x‖ ^ 2 := h3
    _ ≤ _ := by gcongr

end H4
