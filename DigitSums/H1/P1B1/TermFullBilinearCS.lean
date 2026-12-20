import Mathlib

/-!
# Cauchy–Schwarz for the Type II / Subcase B square (Duet E, thread b1poly, 20 Dec 2026)

Paper 1 (v4.2, prop:term-full Subcase B and prop:high-full Step 2): "Apply Cauchy–Schwarz in
`(d₁, v)` … In the square `S_θ` … The diagonal `u₁ = u₂` costs …".

* `bilinear_cs`: `|∑_v β_v ∑_u α_u K(u,v)|² ≤ (∑_v |β_v|²) ∑_{u₁,u₂} |α_{u₁}||α_{u₂}| |∑_v K(u₁,v) K̄(u₂,v)|`.
* `bilinear_cs_diag`: the same with the diagonal `u₁ = u₂` split off:
  `≤ (∑|β|²) (∑_u |α_u|² ∑_v |K(u,v)|² + ∑_{u₁ ≠ u₂} |α_{u₁}||α_{u₂}| |∑_v K(u₁,v) K̄(u₂,v)|)`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullBilinearCS

open Finset ComplexConjugate
open scoped BigOperators

/-- `∑_v |X_v|² = |∑_{u₁,u₂} α_{u₁} ᾱ_{u₂} ∑_v K(u₁,v) K̄(u₂,v)|` for `X_v = ∑_u α_u K(u,v)`. -/
lemma sum_sq_eq {ι κ : Type*} (U : Finset ι) (V : Finset κ) (α : ι → ℂ) (K : ι → κ → ℂ) :
    ((∑ v ∈ V, ‖∑ u ∈ U, α u * K u v‖ ^ 2 : ℝ) : ℂ) =
      ∑ u₁ ∈ U, ∑ u₂ ∈ U, α u₁ * conj (α u₂) * ∑ v ∈ V, K u₁ v * conj (K u₂ v) := by
  push_cast
  have h : ∀ v ∈ V, ((‖∑ u ∈ U, α u * K u v‖ : ℝ) : ℂ) ^ 2 =
      (∑ u ∈ U, α u * K u v) * conj (∑ u ∈ U, α u * K u v) := by
    intro v _
    rw [RCLike.mul_conj]; rfl
  rw [sum_congr rfl h]
  simp_rw [map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u₂ _ => ?_
  refine sum_congr rfl fun v _ => ?_
  ring

/-- **Cauchy–Schwarz in `v`, then expand the square.** -/
theorem bilinear_cs {ι κ : Type*} (U : Finset ι) (V : Finset κ) (α : ι → ℂ) (β : κ → ℂ)
    (K : ι → κ → ℂ) :
    ‖∑ v ∈ V, β v * ∑ u ∈ U, α u * K u v‖ ^ 2 ≤
      (∑ v ∈ V, ‖β v‖ ^ 2) *
        ∑ u₁ ∈ U, ∑ u₂ ∈ U, ‖α u₁‖ * ‖α u₂‖ * ‖∑ v ∈ V, K u₁ v * conj (K u₂ v)‖ := by
  set X : κ → ℂ := fun v => ∑ u ∈ U, α u * K u v
  have h1 : ‖∑ v ∈ V, β v * X v‖ ≤ ∑ v ∈ V, ‖β v‖ * ‖X v‖ :=
    (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun v _ => norm_mul _ _))
  have h2 : (∑ v ∈ V, ‖β v‖ * ‖X v‖) ^ 2 ≤ (∑ v ∈ V, ‖β v‖ ^ 2) * ∑ v ∈ V, ‖X v‖ ^ 2 :=
    sum_mul_sq_le_sq_mul_sq V _ _
  have h3 : ∑ v ∈ V, ‖X v‖ ^ 2 ≤
      ∑ u₁ ∈ U, ∑ u₂ ∈ U, ‖α u₁‖ * ‖α u₂‖ * ‖∑ v ∈ V, K u₁ v * conj (K u₂ v)‖ := by
    have hnn : 0 ≤ ∑ v ∈ V, ‖X v‖ ^ 2 := sum_nonneg fun _ _ => by positivity
    have heq := sum_sq_eq U V α K
    calc ∑ v ∈ V, ‖X v‖ ^ 2 = ‖((∑ v ∈ V, ‖X v‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∑ u₁ ∈ U, ∑ u₂ ∈ U, α u₁ * conj (α u₂) * ∑ v ∈ V, K u₁ v * conj (K u₂ v)‖ := by
          rw [heq]
      _ ≤ ∑ u₁ ∈ U, ∑ u₂ ∈ U, ‖α u₁‖ * ‖α u₂‖ * ‖∑ v ∈ V, K u₁ v * conj (K u₂ v)‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun u₁ _ => ?_)
          refine (norm_sum_le _ _).trans (sum_le_sum fun u₂ _ => ?_)
          rw [norm_mul, norm_mul, Complex.norm_conj]
  have hb : 0 ≤ ∑ v ∈ V, ‖β v‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  calc ‖∑ v ∈ V, β v * X v‖ ^ 2 ≤ (∑ v ∈ V, ‖β v‖ * ‖X v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ v ∈ V, ‖β v‖ ^ 2) * ∑ v ∈ V, ‖X v‖ ^ 2 := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hb

/-- **With the diagonal split off.** -/
theorem bilinear_cs_diag {ι κ : Type*} [DecidableEq ι] (U : Finset ι) (V : Finset κ)
    (α : ι → ℂ) (β : κ → ℂ) (K : ι → κ → ℂ) :
    ‖∑ v ∈ V, β v * ∑ u ∈ U, α u * K u v‖ ^ 2 ≤
      (∑ v ∈ V, ‖β v‖ ^ 2) *
        (∑ u ∈ U, ‖α u‖ ^ 2 * ∑ v ∈ V, ‖K u v‖ ^ 2 +
          ∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁,
            ‖α u₁‖ * ‖α u₂‖ * ‖∑ v ∈ V, K u₁ v * conj (K u₂ v)‖) := by
  refine (bilinear_cs U V α β K).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_)
    (sum_nonneg fun _ _ => by positivity))
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [← add_sum_erase _ _ hu]
  congr 1
  have : ∀ v ∈ V, ‖K u v * conj (K u v)‖ = ‖K u v‖ ^ 2 := by
    intro v _; rw [norm_mul, Complex.norm_conj, sq]
  have hn : ‖∑ v ∈ V, K u v * conj (K u v)‖ = ∑ v ∈ V, ‖K u v‖ ^ 2 := by
    have h : ∑ v ∈ V, K u v * conj (K u v) = ((∑ v ∈ V, ‖K u v‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine sum_congr rfl fun v _ => ?_
      rw [RCLike.mul_conj]; rfl
    rw [h, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => by positivity)]
  rw [hn, sq]

end DigitSums.H1.P1B1.TermFullBilinearCS

#print axioms DigitSums.H1.P1B1.TermFullBilinearCS.bilinear_cs
#print axioms DigitSums.H1.P1B1.TermFullBilinearCS.bilinear_cs_diag
