import Mathlib

/-!
# PET Induction & Van der Corput Differencing (`H4P.HL.E.R9f`)

Formalizes the core algebraic and combinatorial pillars of PET induction ([TZ18, Theorem 4.4],
Bergelson–Leibman):
1. **`poly_diff_deg_drop`**: For any integer polynomial `P ∈ ℤ[X]` of degree `d ≥ 1` and any
   shift `h ∈ ℤ`, the discrete difference `P(X + h) - P(X)` has degree strictly less than `d`
   (`natDegree ≤ d - 1`), and for `d = 1` it is the constant `P.coeff 1 * h`.
2. **`vdc_avg_sq_eq`**: Exact van der Corput squaring identity for finite-set averages
   `(avg S F)^2 = avg (S ×ˢ S) (fun p => F p.1 * F p.2)` and the weighted majorant Cauchy–Schwarz
   inequality (`weighted_cs_majorant`) for `|f x| ≤ μ x`.
3. **`PETWeight` & `pet_weight_wf`**: Well-foundedness of the lexicographic order on PET
   weight vectors (indexed by degree `0..d`), plus **`pet_step_decreases_weight`**: replacing one
   highest-degree equivalence class by finitely many strictly lower-degree polynomials strictly
   decreases the PET weight vector, guaranteeing termination of PET induction.
-/

open Finset Polynomial

namespace H4P.HL.E.R9f.PET

/-- Average over a finset (`0` on the empty set). -/
noncomputable def avg {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x

/-- Discrete difference of a polynomial `P ∈ ℤ[X]` by shift `h : ℤ`: `Δ_h P(X) = P(X + h) - P(X)`. -/
noncomputable def polyDiff (P : ℤ[X]) (h : ℤ) : ℤ[X] :=
  P.comp (X + C h) - P

/-- Coefficient of `X^n` in `(X + C h)^k` for `n = k` is `1`. -/
theorem coeff_X_add_C_pow_self (h : ℤ) (k : ℕ) :
    ((X + C h : ℤ[X]) ^ k).coeff k = 1 := by
  have hmon : ((X + C h : ℤ[X]) ^ k).Monic := (Polynomial.monic_X_add_C h).pow k
  have hdeg : ((X + C h : ℤ[X]) ^ k).natDegree = k := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  have hlc : ((X + C h : ℤ[X]) ^ k).leadingCoeff = 1 := hmon.leadingCoeff
  rw [Polynomial.leadingCoeff, hdeg] at hlc
  exact hlc

/-- Degree of `(X + C h)^k` is `k`. -/
theorem natDegree_X_add_C_pow (h : ℤ) (k : ℕ) :
    ((X + C h : ℤ[X]) ^ k).natDegree = k := by
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]

/-- **PET degree drop (`poly_diff_deg_drop`)**:
For any `P : ℤ[X]` with `1 ≤ P.natDegree` and any `h : ℤ`,
`(polyDiff P h).natDegree < P.natDegree`. -/
theorem poly_diff_deg_drop (P : ℤ[X]) (hP : 1 ≤ P.natDegree) (h : ℤ) :
    (polyDiff P h).natDegree < P.natDegree := by
  set d := P.natDegree
  have hcomp_deg : (P.comp (X + C h)).natDegree = d := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have hcomp_lc : (P.comp (X + C h)).coeff d = P.coeff d := by
    have h1 : (P.comp (X + C h)).leadingCoeff = P.leadingCoeff * (X + C h).leadingCoeff ^ d :=
      Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; norm_num)
    have hlc1 : (X + C h : ℤ[X]).leadingCoeff = 1 := (Polynomial.monic_X_add_C h).leadingCoeff
    rw [hlc1, one_pow, mul_one, Polynomial.leadingCoeff, Polynomial.leadingCoeff, hcomp_deg] at h1
    exact h1
  -- Every coefficient at index `≥ d` vanishes in `P.comp (X + C h) - P`
  have hcoeff_zero : ∀ n : ℕ, d ≤ n → (polyDiff P h).coeff n = 0 := by
    intro n hn
    unfold polyDiff
    rw [Polynomial.coeff_sub]
    by_cases hnd : n = d
    · subst hnd; rw [hcomp_lc, sub_self]
    · have hgt : d < n := lt_of_le_of_ne hn (Ne.symm hnd)
      have hc1 : (P.comp (X + C h)).coeff n = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hcomp_deg.symm ▸ hgt)
      have hc2 : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      rw [hc1, hc2, sub_self]
  by_cases hz : polyDiff P h = 0
  · rw [hz, Polynomial.natDegree_zero]; omega
  · by_contra hge
    have hge' : d ≤ (polyDiff P h).natDegree := not_lt.mp hge
    have hlc_ne : (polyDiff P h).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hz
    exact hlc_ne (hcoeff_zero _ hge')

/-- **Linear polynomial difference is constant (`poly_diff_linear`)**:
If `P = C c₀ + C c₁ * X`, then `polyDiff P h = C (c₁ * h)`. -/
theorem poly_diff_linear (c₀ c₁ h : ℤ) :
    polyDiff (C c₀ + C c₁ * X) h = C (c₁ * h) := by
  unfold polyDiff
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    map_mul]
  ring

/-- **Van der Corput squaring identity (`vdc_avg_sq_eq`)**:
`(avg S F)^2 = avg (S ×ˢ S) (fun p => F p.1 * F p.2)`. -/
theorem vdc_avg_sq_eq {α : Type*} (S : Finset α) (F : α → ℝ) :
    (avg S F) ^ 2 = avg (S ×ˢ S) (fun p => F p.1 * F p.2) := by
  unfold avg
  rw [sq, card_product, Nat.cast_mul, mul_inv, sum_product]
  have h1 : (∑ a ∈ S, F a) * (∑ b ∈ S, F b) = ∑ a ∈ S, ∑ b ∈ S, F a * F b := by
    rw [sum_mul]; refine sum_congr rfl fun a _ => ?_; rw [mul_sum]
  rw [← h1]; ring

/-- **Weighted majorant Cauchy–Schwarz (`weighted_cs_majorant`)**:
If `|f x| ≤ μ x` for all `x ∈ S` (hence `0 ≤ μ x`), then
`(avg S (f * g))^2 ≤ (avg S μ) * (avg S (μ * g^2))`. -/
theorem weighted_cs_majorant {α : Type*} (S : Finset α) {f g μ : α → ℝ}
    (hdom : ∀ x ∈ S, |f x| ≤ μ x) :
    (avg S fun x => f x * g x) ^ 2 ≤
      (avg S μ) * (avg S fun x => μ x * g x ^ 2) := by
  have hμ : ∀ x ∈ S, 0 ≤ μ x := fun x hx => (abs_nonneg _).trans (hdom x hx)
  have hstep1 : |avg S fun x => f x * g x| ≤ avg S fun x => μ x * |g x| := by
    unfold avg
    rw [abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hdom x hx) (abs_nonneg _)
  have hsq1 : (avg S fun x => f x * g x) ^ 2 ≤ (avg S fun x => μ x * |g x|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hstep1 2
  refine hsq1.trans ?_
  -- Apply standard Cauchy–Schwarz to `√μ` and `√μ * |g|`
  unfold avg
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun x => Real.sqrt (μ x))
    (fun x => Real.sqrt (μ x) * |g x|)
  have h1 : (∑ x ∈ S, Real.sqrt (μ x) * (Real.sqrt (μ x) * |g x|)) =
      ∑ x ∈ S, μ x * |g x| := by
    refine sum_congr rfl fun x hx => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hμ x hx)]
  have h2 : (∑ x ∈ S, Real.sqrt (μ x) ^ 2) = ∑ x ∈ S, μ x :=
    sum_congr rfl fun x hx => Real.sq_sqrt (hμ x hx)
  have h3 : (∑ x ∈ S, (Real.sqrt (μ x) * |g x|) ^ 2) = ∑ x ∈ S, μ x * g x ^ 2 := by
    refine sum_congr rfl fun x hx => ?_
    rw [mul_pow, Real.sq_sqrt (hμ x hx), sq_abs]
  rw [h1, h2, h3] at hcs
  calc ((S.card : ℝ)⁻¹ * ∑ x ∈ S, μ x * |g x|) ^ 2
      = ((S.card : ℝ)⁻¹) ^ 2 * (∑ x ∈ S, μ x * |g x|) ^ 2 := by ring
    _ ≤ ((S.card : ℝ)⁻¹) ^ 2 * ((∑ x ∈ S, μ x) * (∑ x ∈ S, μ x * g x ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = ((S.card : ℝ)⁻¹ * ∑ x ∈ S, μ x) * ((S.card : ℝ)⁻¹ * ∑ x ∈ S, μ x * g x ^ 2) := by ring

/-- PET weight vector for a polynomial system of maximum degree at most `d`:
`w k` counts the number of leading-term equivalence classes of degree `d - k` (so `k = 0` is the
highest degree `d`, `k = 1` is degree `d - 1`, ..., `k = d - 1` is degree `1`). -/
abbrev PETWeight (d : ℕ) := Fin d → ℕ

/-- Strict lexicographic order on `PETWeight d` (comparing highest degree first, i.e., `k = 0`
first). -/
def petLt {d : ℕ} (w₁ w₂ : PETWeight d) : Prop :=
  ∃ k : Fin d, (∀ j : Fin d, j < k → w₁ j = w₂ j) ∧ w₁ k < w₂ k

/-- **Well-foundedness of `petLt` (`pet_weight_wf`)**:
Every descending chain of PET weight vectors terminates in finitely many steps. -/
theorem pet_weight_wf (d : ℕ) : WellFounded (@petLt d) := by
  induction d with
  | zero =>
    refine WellFounded.intro fun w => Acc.intro w fun w' h => ?_
    rcases h with ⟨k, _, _⟩
    exact Fin.elim0 k
  | succ d ih =>
    -- Embed `PETWeight (d + 1)` into `ℕ ×ₗ PETWeight d` via `w ↦ (w 0, fun i => w i.succ)`
    let emb : PETWeight (d + 1) → ℕ × PETWeight d := fun w => (w 0, fun i => w i.succ)
    have hsub : Subrelation (@petLt (d + 1)) (InvImage (Prod.Lex (· < ·) (@petLt d)) emb) := by
      intro w₁ w₂ ⟨k, hpre, hlt⟩
      cases k using Fin.cases with
      | zero => exact Prod.Lex.left _ _ hlt
      | succ j =>
        have h0 : w₁ 0 = w₂ 0 := hpre 0 (Fin.succ_pos j)
        have htail : petLt (fun i => w₁ i.succ) (fun i => w₂ i.succ) := by
          refine ⟨j, fun i hi => hpre i.succ (Fin.succ_lt_succ_iff.mpr hi), hlt⟩
        have hprod : Prod.Lex (· < ·) (@petLt d) (w₁ 0, fun i => w₁ i.succ) (w₂ 0, fun i => w₂ i.succ) := by
          rw [h0]; exact Prod.Lex.right _ htail
        exact hprod
    exact hsub.wf (InvImage.wf emb (WellFounded.prod_lex Nat.lt_wfRel.wf ih))

/-- **PET step strictly decreases the weight vector (`pet_step_decreases_weight`)**:
If a PET step eliminates one equivalence class at degree-index `k₀` (decrementing `w k₀` by `1`)
while keeping all higher-degree counts (`j < k₀`) unchanged (and possibly increasing lower-degree
counts `j > k₀` arbitrarily), the new weight vector `w'` satisfies `petLt w' w`. -/
theorem pet_step_decreases_weight {d : ℕ} (w w' : PETWeight d) (k₀ : Fin d)
    (hhigh : ∀ j : Fin d, j < k₀ → w' j = w j)
    (hdrop : w' k₀ < w k₀) :
    petLt w' w :=
  ⟨k₀, hhigh, hdrop⟩

end H4P.HL.E.R9f.PET
