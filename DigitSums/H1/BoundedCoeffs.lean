import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.FreeFactor
import DigitSums.H1.TwoLongFactors

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace BoundedCoeffsAux

lemma inner_scale (B : ℝ) (hB : 1 ≤ B) (S T : Finset ℕ) (P : ℕ → ℕ → Prop) [∀ u v, Decidable (P u v)]
    (α : ℕ → ℂ) (w : ℕ → ℕ → ℂ) :
    ∑ u ∈ S, ∑ v ∈ T, (if P u v then (α u / (B : ℂ)) * w u v else 0)
      = (B : ℂ)⁻¹ * ∑ u ∈ S, ∑ v ∈ T, (if P u v then α u * w u v else 0) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · ring
  · simp

lemma norm_inv_B (B : ℝ) (hB : 1 ≤ B) (z : ℂ) : ‖(B : ℂ)⁻¹ * z‖ = ‖z‖ / B := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  field_simp

end BoundedCoeffsAux

open BoundedCoeffsAux in
theorem free_factor_B (σ η κ : ℝ) (hσ : 0 < σ) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ (N ξ Q U V B : ℝ), 2 ≤ N → Spec.heightAtLeast N ξ (N ^ σ) →
      N ^ κ ≤ Q → 1 ≤ U → Q * N ^ η ≤ V → N ≤ U * V → U * V ≤ 4 * N → 1 ≤ B →
    ∀ (α : ℕ → ℂ), (∀ u, ‖α u‖ ≤ B) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L R : ℕ → ℝ),
      ∑ q ∈ Spec.dyadic Q,
          ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
              if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
              then α u * Spec.e (ξ * (u * v : ℕ)) else 0‖
        ≤ C * B * N ^ (1 - c) := by
  obtain ⟨c, hc, C, h⟩ := free_factor σ η κ hσ hη hκ
  refine ⟨c, hc, C, ?_⟩
  intro N ξ Q U V B hN hH hQ hU hV hUV1 hUV2 hB α hα a ha L R
  have hB0 : 0 < B := by linarith
  have hα' : ∀ u, ‖(fun u => α u / (B : ℂ)) u‖ ≤ 1 := by
    intro u
    simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hB0.le]
    rw [div_le_one hB0]; exact hα u
  have key := h N ξ Q U V hN hH hQ hU hV hUV1 hUV2 _ hα' a ha L R
  have eq : ∀ q, ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
              if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
              then α u * Spec.e (ξ * (u * v : ℕ)) else 0‖
      = B * ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
              if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
              then (α u / (B : ℂ)) * Spec.e (ξ * (u * v : ℕ)) else 0‖ := by
    intro q
    rw [inner_scale B hB (Spec.dy U) (Spec.dy V)
      (fun u v => L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q])
      α (fun u v => Spec.e (ξ * (u * v : ℕ))), norm_inv_B B hB]
    generalize ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
              (if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
              then α u * Spec.e (ξ * (u * v : ℕ)) else 0)‖ = z
    field_simp
  simp_rw [eq]
  rw [← Finset.mul_sum]
  calc B * _ ≤ B * (C * N ^ (1 - c)) := mul_le_mul_of_nonneg_left key hB0.le
    _ = C * B * N ^ (1 - c) := by ring

open BoundedCoeffsAux in
theorem two_long_factors_B (σ η κ : ℝ) (hσ : 0 < σ) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ (N ξ Q U V B : ℝ), 2 ≤ N → Spec.heightAtLeast N ξ (N ^ σ) →
      N ^ κ ≤ Q → Q * N ^ η ≤ U → Q * N ^ η ≤ V → N ≤ U * V → U * V ≤ 4 * N → 1 ≤ B →
    ∀ (α β : ℕ → ℂ), (∀ u, ‖α u‖ ≤ B) → (∀ v, ‖β v‖ ≤ B) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L R : ℕ → ℝ),
      ∑ q ∈ Spec.dyadic Q,
          ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
              if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
              then α u * β v * Spec.e (ξ * (u * v : ℕ)) else 0‖
        ≤ C * B ^ 2 * N ^ (1 - c) := by
  obtain ⟨c, hc, C, h⟩ := two_long_factors σ η κ hσ hη hκ
  refine ⟨c, hc, C, ?_⟩
  intro N ξ Q U V B hN hH hQ hU hV hUV1 hUV2 hB α β hα hβ a ha L R
  have hB0 : 0 < B := by linarith
  have hb : ∀ (γ : ℕ → ℂ), (∀ u, ‖γ u‖ ≤ B) → ∀ u, ‖(fun u => γ u / (B : ℂ)) u‖ ≤ 1 := by
    intro γ hγ u
    simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hB0.le]
    rw [div_le_one hB0]; exact hγ u
  have key := h N ξ Q U V hN hH hQ hU hV hUV1 hUV2 _ _ (hb α hα) (hb β hβ) a ha L R
  have eq : ∀ q, ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
              if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
              then α u * β v * Spec.e (ξ * (u * v : ℕ)) else 0‖
      = B ^ 2 * ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
              if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
              then (α u / (B : ℂ)) * (β v / (B : ℂ)) * Spec.e (ξ * (u * v : ℕ)) else 0‖ := by
    intro q
    have e1 : ∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
              (if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
              then (α u / (B : ℂ)) * (β v / (B : ℂ)) * Spec.e (ξ * (u * v : ℕ)) else 0)
        = ((B : ℂ)⁻¹ * (B : ℂ)⁻¹) * ∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
              (if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
              then α u * β v * Spec.e (ξ * (u * v : ℕ)) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs
      · ring
      · simp
    rw [e1, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB0.le]
    generalize ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
              (if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
              then α u * β v * Spec.e (ξ * (u * v : ℕ)) else 0)‖ = z
    field_simp
  simp_rw [eq]
  rw [← Finset.mul_sum]
  calc B ^ 2 * _ ≤ B ^ 2 * (C * N ^ (1 - c)) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = C * B ^ 2 * N ^ (1 - c) := by ring

end DigitSums.H1
