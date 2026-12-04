/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L011 (Tier C shared tool T-KH, `BLUEPRINT.md` §3):
Koksma–Hlawka inequality in jump-count / Abel-summation form in 1D and 2D
for piecewise-constant (step) functions on `[0, 1)` and `[0, 1)^2`.

Main exported theorems (`DigitSums.TierCKoksmaHlawka`):
1. `koksma_hlawka_1d_abel_identity`: Exact 1D Abel summation identity expressing
   `∑_{a ∈ S} f(x_a) - |S| ∫_0^1 f` as `∑_{j < J - 1} (v_j - v_{j+1}) · Δ_S(t_{j+1})`.
2. `koksma_hlawka_1d_variation`: 1D Koksma–Hlawka variation bound `≤ (∑ ‖v_j - v_{j+1}‖) · D`.
3. `koksma_hlawka_1d_jump_count`: 1D Koksma–Hlawka jump-count bound `≤ 2 (J - 1) M D ≤ 2 J M D`.
4. `koksma_hlawka_2d_abel_identity`: Exact 2D Hardy–Krause Abel summation identity on
   a product grid `[0, 1)^2` in terms of mixed differences `v_{i,j} - v_{i+1,j} - v_{i,j+1} + v_{i+1,j+1}`
   and boundary edge differences.
5. `koksma_hlawka_2d_hardy_krause`: Exact 2D Hardy–Krause variation × 2D star-discrepancy bound.
6. `koksma_hlawka_2d_jump_count`: 2D jump-count bound `≤ 4 J₁ J₂ M D`.
-/
import Mathlib

set_option autoImplicit false

namespace DigitSums.TierCKoksmaHlawka

open Finset BigOperators
open scoped Classical

/-! ## 1. 1D local discrepancy and step functions -/

/-- Number of indices `a ∈ S` with `x a < u`. -/
noncomputable def countLt1D {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℝ) (u : ℝ) : ℕ :=
  (S.filter (fun a => x a < u)).card

/-- Signed 1D local discrepancy `Δ_S(u) = #{a ∈ S | x a < u} - |S| · u`. -/
noncomputable def localDiscrep1D {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℝ) (u : ℝ) : ℝ :=
  (countLt1D S x u : ℝ) - (S.card : ℝ) * u

/-- Piecewise-constant function on `[0, 1)` taking value `v j` on `[t j, t (j + 1))`. -/
noncomputable def stepEval1D {J : ℕ} (t : Fin (J + 1) → ℝ) (v : Fin J → ℂ) (u : ℝ) : ℂ :=
  ∑ j : Fin J, if t j.castSucc ≤ u ∧ u < t j.succ then v j else 0

/-- Exact integral `∫_0^1 f` of the piecewise-constant function `stepEval1D t v`. -/
def stepIntegral1D {J : ℕ} (t : Fin (J + 1) → ℝ) (v : Fin J → ℂ) : ℂ :=
  ∑ j : Fin J, v j * ((t j.succ - t j.castSucc : ℝ) : ℂ)

/-- 1D total variation `∑_{j=0}^{J-2} ‖v_j - v_{j+1}‖` of a step function with `J` pieces. -/
noncomputable def stepVar1D {J : ℕ} (v : Fin J → ℂ) : ℝ :=
  ∑ j : Fin (J - 1), ‖v ⟨j.1, by omega⟩ - v ⟨j.1 + 1, by omega⟩‖

private lemma localDiscrep1D_zero {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℝ)
    (hx0 : ∀ a ∈ S, 0 ≤ x a) :
    localDiscrep1D S x 0 = 0 := by
  unfold localDiscrep1D countLt1D
  have hempty : S.filter (fun a => x a < 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro a ha
    have := hx0 a ha
    linarith
  rw [hempty]
  simp

private lemma localDiscrep1D_one {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℝ)
    (hx1 : ∀ a ∈ S, x a < 1) :
    localDiscrep1D S x 1 = 0 := by
  unfold localDiscrep1D countLt1D
  have hfull : S.filter (fun a => x a < 1) = S := by
    rw [Finset.filter_eq_self]
    exact hx1
  rw [hfull]
  ring

private lemma count_interval_eq_sub {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℝ)
    {u w : ℝ} (huw : u ≤ w) :
    ((S.filter (fun a => u ≤ x a ∧ x a < w)).card : ℝ) =
      (countLt1D S x w : ℝ) - (countLt1D S x u : ℝ) := by
  unfold countLt1D
  have hdisj : Disjoint (S.filter (fun a => x a < u)) (S.filter (fun a => u ≤ x a ∧ x a < w)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_filter] at ha1 ha2
    linarith
  have hunion : S.filter (fun a => x a < u) ∪ S.filter (fun a => u ≤ x a ∧ x a < w) =
      S.filter (fun a => x a < w) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hS, h1⟩ | ⟨hS, _, h2⟩)
      · exact ⟨hS, lt_of_lt_of_le h1 huw⟩
      · exact ⟨hS, h2⟩
    · rintro ⟨hS, hlt⟩
      by_cases h : x a < u
      · exact Or.inl ⟨hS, h⟩
      · exact Or.inr ⟨hS, le_of_not_gt h, hlt⟩
  have hcard : (S.filter (fun a => x a < u)).card +
      (S.filter (fun a => u ≤ x a ∧ x a < w)).card = (S.filter (fun a => x a < w)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hreal : ((S.filter (fun a => x a < u)).card : ℝ) +
      ((S.filter (fun a => u ≤ x a ∧ x a < w)).card : ℝ) =
      ((S.filter (fun a => x a < w)).card : ℝ) := by exact_mod_cast hcard
  linarith

/-- Pure finite Abel summation (summation by parts) for `v : Fin J → ℂ` and `Δ : Fin (J + 1) → ℂ`
with `Δ 0 = 0` and `Δ (Fin.last J) = 0`. -/
private lemma abel_sum_zero_ends {J : ℕ} (v : Fin J → ℂ) (Δ : Fin (J + 1) → ℂ)
    (h0 : Δ 0 = 0) (h1 : Δ (Fin.last J) = 0) :
    ∑ j : Fin J, v j * (Δ j.succ - Δ j.castSucc) =
      ∑ j : Fin (J - 1), (v ⟨j.1, by omega⟩ - v ⟨j.1 + 1, by omega⟩) * Δ ⟨j.1 + 1, by omega⟩ := by
  cases J with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_sub_one]
    have hsplit : ∑ j : Fin (m + 1), v j * (Δ j.succ - Δ j.castSucc) =
        (∑ j : Fin (m + 1), v j * Δ j.succ) - ∑ j : Fin (m + 1), v j * Δ j.castSucc := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
    rw [hsplit, Fin.sum_univ_castSucc (f := fun j : Fin (m + 1) => v j * Δ j.succ),
      Fin.sum_univ_succ (f := fun j : Fin (m + 1) => v j * Δ j.castSucc)]
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    have hzero : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    rw [hlast, h1, mul_zero, add_zero, hzero, h0, mul_zero, zero_add, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : j.castSucc.succ = j.succ.castSucc := by ext; simp
    have h1' : j.castSucc = ⟨j.1, by omega⟩ := by ext; simp
    have h2' : j.succ = ⟨j.1 + 1, by omega⟩ := by ext; simp
    have h3' : j.succ.castSucc = ⟨j.1 + 1, by omega⟩ := by ext; simp
    rw [heq, h3', h1', h2', sub_mul]

/-- **1D Koksma–Hlawka Abel-Summation Identity (T-KH)**:
For any finite set `S`, points `x : α → ℝ` in `[0, 1)`, monotone partition `0 = t_0 ≤ ... ≤ t_J = 1`,
and values `v : Fin J → ℂ`:
`∑_{a ∈ S} stepEval1D t v (x a) - |S| · stepIntegral1D t v = ∑_{j < J - 1} (v_j - v_{j+1}) · Δ_S(t_{j+1})`. -/
theorem koksma_hlawka_1d_abel_identity {α : Type*} [DecidableEq α] {J : ℕ}
    (S : Finset α) (x : α → ℝ) (hx : ∀ a ∈ S, 0 ≤ x a ∧ x a < 1)
    (t : Fin (J + 1) → ℝ) (ht_mono : Monotone t) (ht0 : t 0 = 0) (ht1 : t (Fin.last J) = 1)
    (v : Fin J → ℂ) :
    (∑ a ∈ S, stepEval1D t v (x a)) - (S.card : ℂ) * stepIntegral1D t v =
      ∑ j : Fin (J - 1),
        (v ⟨j.1, by omega⟩ - v ⟨j.1 + 1, by omega⟩) *
          ((localDiscrep1D S x (t ⟨j.1 + 1, by omega⟩) : ℝ) : ℂ) := by
  have hswap : ∑ a ∈ S, stepEval1D t v (x a) =
      ∑ j : Fin J, v j * ((S.filter (fun a => t j.castSucc ≤ x a ∧ x a < t j.succ)).card : ℂ) := by
    unfold stepEval1D
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap, stepIntegral1D, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin J,
      v j * ((S.filter (fun a => t j.castSucc ≤ x a ∧ x a < t j.succ)).card : ℂ) -
        (S.card : ℂ) * (v j * ((t j.succ - t j.castSucc : ℝ) : ℂ)) =
      v j * (((localDiscrep1D S x (t j.succ) : ℝ) : ℂ) - ((localDiscrep1D S x (t j.castSucc) : ℝ) : ℂ)) := by
    intro j
    have hle : t j.castSucc ≤ t j.succ := ht_mono (Fin.castSucc_le_succ j)
    have hcnt := count_interval_eq_sub S x hle
    have hreal : ((S.filter (fun a => t j.castSucc ≤ x a ∧ x a < t j.succ)).card : ℝ) -
        (S.card : ℝ) * (t j.succ - t j.castSucc) =
        localDiscrep1D S x (t j.succ) - localDiscrep1D S x (t j.castSucc) := by
      rw [hcnt]; unfold localDiscrep1D; ring
    have hcomplex : (((S.filter (fun a => t j.castSucc ≤ x a ∧ x a < t j.succ)).card : ℝ) : ℂ) -
        ((S.card : ℝ) : ℂ) * ((t j.succ - t j.castSucc : ℝ) : ℂ) =
        ((localDiscrep1D S x (t j.succ) : ℝ) : ℂ) - ((localDiscrep1D S x (t j.castSucc) : ℝ) : ℂ) := by
      exact_mod_cast hreal
    calc v j * ((S.filter (fun a => t j.castSucc ≤ x a ∧ x a < t j.succ)).card : ℂ) -
          (S.card : ℂ) * (v j * ((t j.succ - t j.castSucc : ℝ) : ℂ))
        = v j * (((S.filter (fun a => t j.castSucc ≤ x a ∧ x a < t j.succ)).card : ℂ) -
            (S.card : ℂ) * ((t j.succ - t j.castSucc : ℝ) : ℂ)) := by ring
      _ = v j * (((localDiscrep1D S x (t j.succ) : ℝ) : ℂ) -
            ((localDiscrep1D S x (t j.castSucc) : ℝ) : ℂ)) := by
          have hc' : ((S.filter (fun a => t j.castSucc ≤ x a ∧ x a < t j.succ)).card : ℂ) -
              (S.card : ℂ) * ((t j.succ - t j.castSucc : ℝ) : ℂ) =
              ((localDiscrep1D S x (t j.succ) : ℝ) : ℂ) - ((localDiscrep1D S x (t j.castSucc) : ℝ) : ℂ) := by
            simpa using hcomplex
          rw [hc']
  simp_rw [hterm]
  exact abel_sum_zero_ends v (fun k => ((localDiscrep1D S x (t k) : ℝ) : ℂ))
    (by rw [ht0, localDiscrep1D_zero S x (fun a ha => (hx a ha).1)]; simp)
    (by rw [ht1, localDiscrep1D_one S x (fun a ha => (hx a ha).2)]; simp)

/-- **1D Koksma–Hlawka Variation Bound (T-KH)**:
If `|localDiscrep1D S x u| ≤ D` for all `u ∈ [0, 1]`, then
`‖∑_{a ∈ S} f(x_a) - |S| ∫_0^1 f‖ ≤ stepVar1D v · D`. -/
theorem koksma_hlawka_1d_variation {α : Type*} [DecidableEq α] {J : ℕ}
    (S : Finset α) (x : α → ℝ) (hx : ∀ a ∈ S, 0 ≤ x a ∧ x a < 1)
    (t : Fin (J + 1) → ℝ) (ht_mono : Monotone t) (ht0 : t 0 = 0) (ht1 : t (Fin.last J) = 1)
    (v : Fin J → ℂ) {D : ℝ} (hD : ∀ u, 0 ≤ u → u ≤ 1 → |localDiscrep1D S x u| ≤ D) :
    ‖(∑ a ∈ S, stepEval1D t v (x a)) - (S.card : ℂ) * stepIntegral1D t v‖ ≤
      stepVar1D v * D := by
  rw [koksma_hlawka_1d_abel_identity S x hx t ht_mono ht0 ht1 v]
  calc ‖∑ j : Fin (J - 1),
          (v ⟨j.1, by omega⟩ - v ⟨j.1 + 1, by omega⟩) *
            ((localDiscrep1D S x (t ⟨j.1 + 1, by omega⟩) : ℝ) : ℂ)‖
      ≤ ∑ j : Fin (J - 1),
          ‖(v ⟨j.1, by omega⟩ - v ⟨j.1 + 1, by omega⟩) *
            ((localDiscrep1D S x (t ⟨j.1 + 1, by omega⟩) : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j : Fin (J - 1), ‖v ⟨j.1, by omega⟩ - v ⟨j.1 + 1, by omega⟩‖ * D := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hlo : 0 ≤ t ⟨j.1 + 1, by omega⟩ := by
          rw [← ht0]; exact ht_mono (Fin.zero_le _)
        have hhi : t ⟨j.1 + 1, by omega⟩ ≤ 1 := by
          rw [← ht1]; exact ht_mono (Fin.le_last _)
        exact mul_le_mul_of_nonneg_left (hD _ hlo hhi) (norm_nonneg _)
    _ = stepVar1D v * D := by rw [← Finset.sum_mul]; rfl

/-- **1D Koksma–Hlawka Jump-Count Form (T-KH)**:
For a step function with `J` pieces bounded by `‖v j‖ ≤ M` and star-discrepancy bound `D ≥ 0`:
`‖∑_{a ∈ S} f(x_a) - |S| ∫_0^1 f‖ ≤ 2 * (J - 1) * M * D ≤ 2 * J * M * D`. -/
theorem koksma_hlawka_1d_jump_count {α : Type*} [DecidableEq α] {J : ℕ}
    (S : Finset α) (x : α → ℝ) (hx : ∀ a ∈ S, 0 ≤ x a ∧ x a < 1)
    (t : Fin (J + 1) → ℝ) (ht_mono : Monotone t) (ht0 : t 0 = 0) (ht1 : t (Fin.last J) = 1)
    (v : Fin J → ℂ) {M D : ℝ} (hM : ∀ j : Fin J, ‖v j‖ ≤ M) (hM0 : 0 ≤ M) (hD0 : 0 ≤ D)
    (hD : ∀ u, 0 ≤ u → u ≤ 1 → |localDiscrep1D S x u| ≤ D) :
    ‖(∑ a ∈ S, stepEval1D t v (x a)) - (S.card : ℂ) * stepIntegral1D t v‖ ≤
      2 * (J : ℝ) * M * D := by
  have hvar : stepVar1D v ≤ 2 * (J : ℝ) * M := by
    unfold stepVar1D
    calc ∑ j : Fin (J - 1), ‖v ⟨j.1, by omega⟩ - v ⟨j.1 + 1, by omega⟩‖
        ≤ ∑ _j : Fin (J - 1), (2 * M) := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc ‖v ⟨j.1, by omega⟩ - v ⟨j.1 + 1, by omega⟩‖
              ≤ ‖v ⟨j.1, by omega⟩‖ + ‖v ⟨j.1 + 1, by omega⟩‖ := norm_sub_le _ _
            _ ≤ M + M := add_le_add (hM _) (hM _)
            _ = 2 * M := by ring
      _ = ((J - 1 : ℕ) : ℝ) * (2 * M) := by simp
      _ ≤ (J : ℝ) * (2 * M) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact_mod_cast Nat.sub_le J 1
      _ = 2 * (J : ℝ) * M := by ring
  exact (koksma_hlawka_1d_variation S x hx t ht_mono ht0 ht1 v hD).trans
    (mul_le_mul_of_nonneg_right hvar hD0)

/-! ## 2. 2D local discrepancy and Hardy–Krause Koksma–Hlawka on `[0, 1)^2` -/

/-- Number of indices `a ∈ S` with `x a < u` and `y a < w`. -/
noncomputable def countBox2D {α : Type*} [DecidableEq α] (S : Finset α)
    (x y : α → ℝ) (u w : ℝ) : ℕ :=
  (S.filter (fun a => x a < u ∧ y a < w)).card

/-- Signed 2D local discrepancy `Δ_S(u, w) = #{a ∈ S | x a < u, y a < w} - |S| · u · w`. -/
noncomputable def localDiscrep2D {α : Type*} [DecidableEq α] (S : Finset α)
    (x y : α → ℝ) (u w : ℝ) : ℝ :=
  (countBox2D S x y u w : ℝ) - (S.card : ℝ) * (u * w)

/-- 2D product-grid piecewise-constant function taking value `v i j` on
`[t i, t (i+1)) × [s j, s (j+1))`. -/
noncomputable def stepEval2D {J₁ J₂ : ℕ} (t : Fin (J₁ + 1) → ℝ) (s : Fin (J₂ + 1) → ℝ)
    (v : Fin J₁ → Fin J₂ → ℂ) (u w : ℝ) : ℂ :=
  ∑ i : Fin J₁, ∑ j : Fin J₂,
    if (t i.castSucc ≤ u ∧ u < t i.succ) ∧ (s j.castSucc ≤ w ∧ w < s j.succ) then v i j else 0

/-- Exact 2D integral `∬_{[0,1)^2} f` of `stepEval2D t s v`. -/
def stepIntegral2D {J₁ J₂ : ℕ} (t : Fin (J₁ + 1) → ℝ) (s : Fin (J₂ + 1) → ℝ)
    (v : Fin J₁ → Fin J₂ → ℂ) : ℂ :=
  ∑ i : Fin J₁, ∑ j : Fin J₂,
    v i j * (((t i.succ - t i.castSucc) * (s j.succ - s j.castSucc) : ℝ) : ℂ)

/-- Hardy–Krause variation of a 2D product-grid step function `v : Fin J₁ → Fin J₂ → ℂ`
(for `J₁, J₂ ≥ 1`): interior mixed differences plus top-edge and right-edge 1D variations. -/
noncomputable def hardyKrauseVar2D {J₁ J₂ : ℕ} (h1 : 1 ≤ J₁) (h2 : 1 ≤ J₂)
    (v : Fin J₁ → Fin J₂ → ℂ) : ℝ :=
  (∑ i : Fin (J₁ - 1), ∑ j : Fin (J₂ - 1),
    ‖v ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩ -
      v ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩ + v ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩‖) +
  (∑ i : Fin (J₁ - 1),
    ‖v ⟨i.1, by omega⟩ ⟨J₂ - 1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ ⟨J₂ - 1, by omega⟩‖) +
  (∑ j : Fin (J₂ - 1),
    ‖v ⟨J₁ - 1, by omega⟩ ⟨j.1, by omega⟩ - v ⟨J₁ - 1, by omega⟩ ⟨j.1 + 1, by omega⟩‖)

private lemma localDiscrep2D_zero_left {α : Type*} [DecidableEq α] (S : Finset α)
    (x y : α → ℝ) (hx0 : ∀ a ∈ S, 0 ≤ x a) (w : ℝ) :
    localDiscrep2D S x y 0 w = 0 := by
  unfold localDiscrep2D countBox2D
  have hempty : S.filter (fun a => x a < 0 ∧ y a < w) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro a ha; rintro ⟨h, _⟩; have := hx0 a ha; linarith
  rw [hempty]; simp

private lemma localDiscrep2D_zero_right {α : Type*} [DecidableEq α] (S : Finset α)
    (x y : α → ℝ) (hy0 : ∀ a ∈ S, 0 ≤ y a) (u : ℝ) :
    localDiscrep2D S x y u 0 = 0 := by
  unfold localDiscrep2D countBox2D
  have hempty : S.filter (fun a => x a < u ∧ y a < 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro a ha; rintro ⟨_, h⟩; have := hy0 a ha; linarith
  rw [hempty]; simp

private lemma localDiscrep2D_one_one {α : Type*} [DecidableEq α] (S : Finset α)
    (x y : α → ℝ) (hx1 : ∀ a ∈ S, x a < 1) (hy1 : ∀ a ∈ S, y a < 1) :
    localDiscrep2D S x y 1 1 = 0 := by
  unfold localDiscrep2D countBox2D
  have hfull : S.filter (fun a => x a < 1 ∧ y a < 1) = S := by
    rw [Finset.filter_eq_self]
    intro a ha; exact ⟨hx1 a ha, hy1 a ha⟩
  rw [hfull]; ring

private lemma count_rect_eq_incl_excl {α : Type*} [DecidableEq α] (S : Finset α)
    (x y : α → ℝ) {u₁ u₂ w₁ w₂ : ℝ} (hu : u₁ ≤ u₂) (hw : w₁ ≤ w₂) :
    ((S.filter (fun a => (u₁ ≤ x a ∧ x a < u₂) ∧ (w₁ ≤ y a ∧ y a < w₂))).card : ℝ) =
      (countBox2D S x y u₂ w₂ : ℝ) - (countBox2D S x y u₁ w₂ : ℝ) -
        (countBox2D S x y u₂ w₁ : ℝ) + (countBox2D S x y u₁ w₁ : ℝ) := by
  -- Apply 1D interval count on `S_lo = {a ∈ S | y a < w₁}` and `S_hi = {a ∈ S | y a < w₂}`
  let S_hi := S.filter (fun a => y a < w₂)
  let S_lo := S.filter (fun a => y a < w₁)
  let S_y := S.filter (fun a => w₁ ≤ y a ∧ y a < w₂)
  have hdisj_y : Disjoint S_lo S_y := by
    rw [Finset.disjoint_left]; intro a h1 h2
    simp only [S_lo, S_y, Finset.mem_filter] at h1 h2; linarith
  have hunion_y : S_lo ∪ S_y = S_hi := by
    ext a; simp only [S_lo, S_y, S_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hS, h1⟩ | ⟨hS, _, h2⟩)
      · exact ⟨hS, lt_of_lt_of_le h1 hw⟩
      · exact ⟨hS, h2⟩
    · rintro ⟨hS, hlt⟩
      by_cases h : y a < w₁
      · exact Or.inl ⟨hS, h⟩
      · exact Or.inr ⟨hS, le_of_not_gt h, hlt⟩
  have hrect_eq : S.filter (fun a => (u₁ ≤ x a ∧ x a < u₂) ∧ (w₁ ≤ y a ∧ y a < w₂)) =
      S_y.filter (fun a => u₁ ≤ x a ∧ x a < u₂) := by
    ext a; simp only [S_y, Finset.mem_filter]; tauto
  have h1 := count_interval_eq_sub S_hi x hu
  have h2 := count_interval_eq_sub S_lo x hu
  have hsplit_x : (S_hi.filter (fun a => u₁ ≤ x a ∧ x a < u₂)).card =
      (S_lo.filter (fun a => u₁ ≤ x a ∧ x a < u₂)).card +
      (S_y.filter (fun a => u₁ ≤ x a ∧ x a < u₂)).card := by
    rw [← hunion_y, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj_y)]
  have hsplit_real : ((S_hi.filter (fun a => u₁ ≤ x a ∧ x a < u₂)).card : ℝ) =
      ((S_lo.filter (fun a => u₁ ≤ x a ∧ x a < u₂)).card : ℝ) +
      ((S_y.filter (fun a => u₁ ≤ x a ∧ x a < u₂)).card : ℝ) := by exact_mod_cast hsplit_x
  have hbox : ∀ (u w : ℝ), countLt1D (S.filter (fun a => y a < w)) x u = countBox2D S x y u w := by
    intro u w; unfold countLt1D countBox2D
    congr 1; ext a; simp only [Finset.mem_filter]; tauto
  rw [hrect_eq]
  have hbox_hi2 := hbox u₂ w₂
  have hbox_hi1 := hbox u₁ w₂
  have hbox_lo2 := hbox u₂ w₁
  have hbox_lo1 := hbox u₁ w₁
  dsimp only [S_hi, S_lo] at h1 h2 hsplit_real
  rw [hbox_hi2, hbox_hi1] at h1
  rw [hbox_lo2, hbox_lo1] at h2
  linarith

/-- Pure finite 1D summation by parts with left endpoint `Δ 0 = 0` (right endpoint `Δ (Fin.last m)` kept). -/
private lemma abel_sum_zero_left {m : ℕ} (v : Fin (m + 1) → ℂ) (Δ : Fin (m + 2) → ℂ) (h0 : Δ 0 = 0) :
    ∑ j : Fin (m + 1), v j * (Δ j.succ - Δ j.castSucc) =
      (∑ j : Fin m, (v j.castSucc - v j.succ) * Δ j.succ.castSucc) +
        v (Fin.last m) * Δ (Fin.last (m + 1)) := by
  have hsplit : ∑ j : Fin (m + 1), v j * (Δ j.succ - Δ j.castSucc) =
      (∑ j : Fin (m + 1), v j * Δ j.succ) - ∑ j : Fin (m + 1), v j * Δ j.castSucc := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
  rw [hsplit, Fin.sum_univ_castSucc (f := fun j : Fin (m + 1) => v j * Δ j.succ),
    Fin.sum_univ_succ (f := fun j : Fin (m + 1) => v j * Δ j.castSucc)]
  have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
  have hzero : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
  rw [hlast, hzero, h0, mul_zero, zero_add]
  have hsub : (∑ j : Fin m, v j.castSucc * Δ j.castSucc.succ) -
      (∑ j : Fin m, v j.succ * Δ j.succ.castSucc) =
      ∑ j : Fin m, (v j.castSucc - v j.succ) * Δ j.succ.castSucc := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : j.castSucc.succ = j.succ.castSucc := by ext; simp
    rw [heq, sub_mul]
  rw [add_sub_right_comm, hsub]

/-- **2D Koksma–Hlawka Hardy–Krause Abel-Summation Identity (T-KH)**:
Exact 2D summation by parts on a product grid `[0, 1)^2` with `J₁, J₂ ≥ 1`:
`∑_{a ∈ S} f(x_a, y_a) - |S| ∬_{[0,1)^2} f` equals the interior mixed-difference sum against
`Δ_S(t_{i+1}, s_{j+1})` plus the two boundary edge sums against `Δ_S(t_{i+1}, 1)` and `Δ_S(1, s_{j+1})`. -/
theorem koksma_hlawka_2d_abel_identity {α : Type*} [DecidableEq α] {J₁ J₂ : ℕ}
    (h1 : 1 ≤ J₁) (h2 : 1 ≤ J₂)
    (S : Finset α) (x y : α → ℝ)
    (hx : ∀ a ∈ S, 0 ≤ x a ∧ x a < 1) (hy : ∀ a ∈ S, 0 ≤ y a ∧ y a < 1)
    (t : Fin (J₁ + 1) → ℝ) (ht_mono : Monotone t) (ht0 : t 0 = 0) (ht1 : t (Fin.last J₁) = 1)
    (s : Fin (J₂ + 1) → ℝ) (hs_mono : Monotone s) (hs0 : s 0 = 0) (hs1 : s (Fin.last J₂) = 1)
    (v : Fin J₁ → Fin J₂ → ℂ) :
    (∑ a ∈ S, stepEval2D t s v (x a) (y a)) - (S.card : ℂ) * stepIntegral2D t s v =
      (∑ i : Fin (J₁ - 1), ∑ j : Fin (J₂ - 1),
        (v ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩ -
          v ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩ + v ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩) *
          ((localDiscrep2D S x y (t ⟨i.1 + 1, by omega⟩) (s ⟨j.1 + 1, by omega⟩) : ℝ) : ℂ)) +
      (∑ i : Fin (J₁ - 1),
        (v ⟨i.1, by omega⟩ ⟨J₂ - 1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ ⟨J₂ - 1, by omega⟩) *
          ((localDiscrep2D S x y (t ⟨i.1 + 1, by omega⟩) 1 : ℝ) : ℂ)) +
      (∑ j : Fin (J₂ - 1),
        (v ⟨J₁ - 1, by omega⟩ ⟨j.1, by omega⟩ - v ⟨J₁ - 1, by omega⟩ ⟨j.1 + 1, by omega⟩) *
          ((localDiscrep2D S x y 1 (s ⟨j.1 + 1, by omega⟩) : ℝ) : ℂ)) := by
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J₁ ≠ 0)
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J₂ ≠ 0)
  simp only [Nat.succ_sub_one]
  let Δ : Fin (m₁ + 2) → Fin (m₂ + 2) → ℂ := fun i j => ((localDiscrep2D S x y (t i) (s j) : ℝ) : ℂ)
  have hΔ0l : ∀ j, Δ 0 j = 0 := fun j => by
    dsimp [Δ]; rw [ht0, localDiscrep2D_zero_left S x y (fun a ha => (hx a ha).1)]; simp
  have hΔ0r : ∀ i, Δ i 0 = 0 := fun i => by
    dsimp [Δ]; rw [hs0, localDiscrep2D_zero_right S x y (fun a ha => (hy a ha).1)]; simp
  have hΔ11 : Δ (Fin.last (m₁ + 1)) (Fin.last (m₂ + 1)) = 0 := by
    dsimp [Δ]; rw [ht1, hs1, localDiscrep2D_one_one S x y (fun a ha => (hx a ha).2) (fun a ha => (hy a ha).2)]; simp
  -- Step 1: Express LHS as double sum of v i j * (Δ_{i+1,j+1} - Δ_{i,j+1} - Δ_{i+1,j} + Δ_{i,j})
  have hlhs : (∑ a ∈ S, stepEval2D t s v (x a) (y a)) - (S.card : ℂ) * stepIntegral2D t s v =
      ∑ i : Fin (m₁ + 1), ∑ j : Fin (m₂ + 1),
        v i j * ((Δ i.succ j.succ - Δ i.castSucc j.succ) - (Δ i.succ j.castSucc - Δ i.castSucc j.castSucc)) := by
    have hswap : ∑ a ∈ S, stepEval2D t s v (x a) (y a) =
        ∑ i : Fin (m₁ + 1), ∑ j : Fin (m₂ + 1),
          v i j * ((S.filter (fun a =>
            (t i.castSucc ≤ x a ∧ x a < t i.succ) ∧ (s j.castSucc ≤ y a ∧ y a < s j.succ))).card : ℂ) := by
      unfold stepEval2D
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hswap, stepIntegral2D, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hle1 : t i.castSucc ≤ t i.succ := ht_mono (Fin.castSucc_le_succ i)
    have hle2 : s j.castSucc ≤ s j.succ := hs_mono (Fin.castSucc_le_succ j)
    have hrect := count_rect_eq_incl_excl S x y hle1 hle2
    have hreal : ((S.filter (fun a =>
        (t i.castSucc ≤ x a ∧ x a < t i.succ) ∧ (s j.castSucc ≤ y a ∧ y a < s j.succ))).card : ℝ) -
        (S.card : ℝ) * ((t i.succ - t i.castSucc) * (s j.succ - s j.castSucc)) =
        (localDiscrep2D S x y (t i.succ) (s j.succ) - localDiscrep2D S x y (t i.castSucc) (s j.succ)) -
        (localDiscrep2D S x y (t i.succ) (s j.castSucc) - localDiscrep2D S x y (t i.castSucc) (s j.castSucc)) := by
      rw [hrect]; unfold localDiscrep2D; ring
    have hcomplex : (((S.filter (fun a =>
        (t i.castSucc ≤ x a ∧ x a < t i.succ) ∧ (s j.castSucc ≤ y a ∧ y a < s j.succ))).card : ℝ) : ℂ) -
        ((S.card : ℝ) : ℂ) * (((t i.succ - t i.castSucc) * (s j.succ - s j.castSucc) : ℝ) : ℂ) =
        (Δ i.succ j.succ - Δ i.castSucc j.succ) - (Δ i.succ j.castSucc - Δ i.castSucc j.castSucc) := by
      dsimp [Δ]; exact_mod_cast hreal
    calc v i j * ((S.filter (fun a =>
            (t i.castSucc ≤ x a ∧ x a < t i.succ) ∧ (s j.castSucc ≤ y a ∧ y a < s j.succ))).card : ℂ) -
          (S.card : ℂ) * (v i j * (((t i.succ - t i.castSucc) * (s j.succ - s j.castSucc) : ℝ) : ℂ))
        = v i j * (((S.filter (fun a =>
            (t i.castSucc ≤ x a ∧ x a < t i.succ) ∧ (s j.castSucc ≤ y a ∧ y a < s j.succ))).card : ℂ) -
            (S.card : ℂ) * (((t i.succ - t i.castSucc) * (s j.succ - s j.castSucc) : ℝ) : ℂ)) := by ring
      _ = v i j * ((Δ i.succ j.succ - Δ i.castSucc j.succ) - (Δ i.succ j.castSucc - Δ i.castSucc j.castSucc)) := by
          have hc' : ((S.filter (fun a =>
              (t i.castSucc ≤ x a ∧ x a < t i.succ) ∧ (s j.castSucc ≤ y a ∧ y a < s j.succ))).card : ℂ) -
              (S.card : ℂ) * (((t i.succ - t i.castSucc) * (s j.succ - s j.castSucc) : ℝ) : ℂ) =
              (Δ i.succ j.succ - Δ i.castSucc j.succ) - (Δ i.succ j.castSucc - Δ i.castSucc j.castSucc) := by
            simpa using hcomplex
          rw [hc']
  rw [hlhs]
  -- Step 2: Apply 1D Abel summation in `j` for each fixed `i`
  have hstep_j : ∀ i : Fin (m₁ + 1),
      ∑ j : Fin (m₂ + 1),
        v i j * ((Δ i.succ j.succ - Δ i.castSucc j.succ) - (Δ i.succ j.castSucc - Δ i.castSucc j.castSucc)) =
      (∑ j : Fin m₂, (v i j.castSucc - v i j.succ) * (Δ i.succ j.succ.castSucc - Δ i.castSucc j.succ.castSucc)) +
        v i (Fin.last m₂) * (Δ i.succ (Fin.last (m₂ + 1)) - Δ i.castSucc (Fin.last (m₂ + 1))) := fun i =>
    abel_sum_zero_left (fun j => v i j) (fun j => Δ i.succ j - Δ i.castSucc j)
      (by rw [hΔ0r, hΔ0r, sub_self])
  simp_rw [hstep_j]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  -- Step 3: Apply 1D Abel summation in `i` to both sums
  have hstep_i1 : ∀ j : Fin m₂,
      ∑ i : Fin (m₁ + 1),
        (v i j.castSucc - v i j.succ) * (Δ i.succ j.succ.castSucc - Δ i.castSucc j.succ.castSucc) =
      (∑ i : Fin m₁,
        ((v i.castSucc j.castSucc - v i.castSucc j.succ) - (v i.succ j.castSucc - v i.succ j.succ)) *
          Δ i.succ.castSucc j.succ.castSucc) +
        (v (Fin.last m₁) j.castSucc - v (Fin.last m₁) j.succ) * Δ (Fin.last (m₁ + 1)) j.succ.castSucc := fun j =>
    abel_sum_zero_left (fun i => v i j.castSucc - v i j.succ) (fun i => Δ i j.succ.castSucc) (hΔ0l _)
  simp_rw [hstep_i1]
  rw [Finset.sum_add_distrib]
  have hstep_i2 :
      ∑ i : Fin (m₁ + 1),
        v i (Fin.last m₂) * (Δ i.succ (Fin.last (m₂ + 1)) - Δ i.castSucc (Fin.last (m₂ + 1))) =
      (∑ i : Fin m₁,
        (v i.castSucc (Fin.last m₂) - v i.succ (Fin.last m₂)) * Δ i.succ.castSucc (Fin.last (m₂ + 1))) +
        v (Fin.last m₁) (Fin.last m₂) * Δ (Fin.last (m₁ + 1)) (Fin.last (m₂ + 1)) :=
    abel_sum_zero_left (fun i => v i (Fin.last m₂)) (fun i => Δ i (Fin.last (m₂ + 1))) (hΔ0l _)
  rw [hstep_i2, hΔ11, mul_zero, add_zero]
  -- Rearrange `(A + C) + B = (A' + B') + C'` and match `Fin` indices
  have hA : ∑ j : Fin m₂, ∑ i : Fin m₁,
      ((v i.castSucc j.castSucc - v i.castSucc j.succ) - (v i.succ j.castSucc - v i.succ j.succ)) *
        Δ i.succ.castSucc j.succ.castSucc =
      ∑ i : Fin m₁, ∑ j : Fin m₂,
        (v ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩ -
          v ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩ + v ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩) *
          ((localDiscrep2D S x y (t ⟨i.1 + 1, by omega⟩) (s ⟨j.1 + 1, by omega⟩) : ℝ) : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi0 : i.castSucc = ⟨i.1, by omega⟩ := by ext; simp
    have hi1 : i.succ = ⟨i.1 + 1, by omega⟩ := by ext; simp
    have hi2 : i.castSucc.succ = ⟨i.1 + 1, by omega⟩ := by ext; simp
    have hj0 : j.castSucc = ⟨j.1, by omega⟩ := by ext; simp
    have hj1 : j.succ = ⟨j.1 + 1, by omega⟩ := by ext; simp
    have hj2 : j.castSucc.succ = ⟨j.1 + 1, by omega⟩ := by ext; simp
    dsimp [Δ]; rw [hi2, hj2, hi0, hi1, hj0, hj1]; ring
  have hB : ∑ i : Fin m₁,
      (v i.castSucc (Fin.last m₂) - v i.succ (Fin.last m₂)) * Δ i.succ.castSucc (Fin.last (m₂ + 1)) =
      ∑ i : Fin m₁,
        (v ⟨i.1, by omega⟩ ⟨m₂, by omega⟩ - v ⟨i.1 + 1, by omega⟩ ⟨m₂, by omega⟩) *
          ((localDiscrep2D S x y (t ⟨i.1 + 1, by omega⟩) 1 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi0 : i.castSucc = ⟨i.1, by omega⟩ := by ext; simp
    have hi1 : i.succ = ⟨i.1 + 1, by omega⟩ := by ext; simp
    have hi2 : i.castSucc.succ = ⟨i.1 + 1, by omega⟩ := by ext; simp
    have hlm2 : Fin.last m₂ = ⟨m₂, by omega⟩ := by ext; simp
    dsimp [Δ]; rw [hi2, hi0, hi1, hlm2, hs1]
  have hC : ∑ j : Fin m₂,
      (v (Fin.last m₁) j.castSucc - v (Fin.last m₁) j.succ) * Δ (Fin.last (m₁ + 1)) j.succ.castSucc =
      ∑ j : Fin m₂,
        (v ⟨m₁, by omega⟩ ⟨j.1, by omega⟩ - v ⟨m₁, by omega⟩ ⟨j.1 + 1, by omega⟩) *
          ((localDiscrep2D S x y 1 (s ⟨j.1 + 1, by omega⟩) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj0 : j.castSucc = ⟨j.1, by omega⟩ := by ext; simp
    have hj1 : j.succ = ⟨j.1 + 1, by omega⟩ := by ext; simp
    have hj2 : j.castSucc.succ = ⟨j.1 + 1, by omega⟩ := by ext; simp
    have hlm1 : Fin.last m₁ = ⟨m₁, by omega⟩ := by ext; simp
    dsimp [Δ]; rw [hj2, hj0, hj1, hlm1, ht1]
  rw [hA, hB, hC]
  ring

/-- **2D Koksma–Hlawka Hardy–Krause Variation Bound (T-KH)**:
If `|localDiscrep2D S x y u w| ≤ D` for all `u, w ∈ [0, 1]`, then
`‖∑_{a ∈ S} f(x_a, y_a) - |S| ∬_{[0,1)^2} f‖ ≤ hardyKrauseVar2D h1 h2 v · D`. -/
theorem koksma_hlawka_2d_hardy_krause {α : Type*} [DecidableEq α] {J₁ J₂ : ℕ}
    (h1 : 1 ≤ J₁) (h2 : 1 ≤ J₂)
    (S : Finset α) (x y : α → ℝ)
    (hx : ∀ a ∈ S, 0 ≤ x a ∧ x a < 1) (hy : ∀ a ∈ S, 0 ≤ y a ∧ y a < 1)
    (t : Fin (J₁ + 1) → ℝ) (ht_mono : Monotone t) (ht0 : t 0 = 0) (ht1 : t (Fin.last J₁) = 1)
    (s : Fin (J₂ + 1) → ℝ) (hs_mono : Monotone s) (hs0 : s 0 = 0) (hs1 : s (Fin.last J₂) = 1)
    (v : Fin J₁ → Fin J₂ → ℂ) {D : ℝ}
    (hD : ∀ u w, 0 ≤ u → u ≤ 1 → 0 ≤ w → w ≤ 1 → |localDiscrep2D S x y u w| ≤ D) :
    ‖(∑ a ∈ S, stepEval2D t s v (x a) (y a)) - (S.card : ℂ) * stepIntegral2D t s v‖ ≤
      hardyKrauseVar2D h1 h2 v * D := by
  rw [koksma_hlawka_2d_abel_identity h1 h2 S x y hx hy t ht_mono ht0 ht1 s hs_mono hs0 hs1 v]
  have ht_rng : ∀ k : Fin (J₁ + 1), 0 ≤ t k ∧ t k ≤ 1 := fun k =>
    ⟨by rw [← ht0]; exact ht_mono (Fin.zero_le k), by rw [← ht1]; exact ht_mono (Fin.le_last k)⟩
  have hs_rng : ∀ k : Fin (J₂ + 1), 0 ≤ s k ∧ s k ≤ 1 := fun k =>
    ⟨by rw [← hs0]; exact hs_mono (Fin.zero_le k), by rw [← hs1]; exact hs_mono (Fin.le_last k)⟩
  have hA : ‖∑ i : Fin (J₁ - 1), ∑ j : Fin (J₂ - 1),
      (v ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩ -
        v ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩ + v ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩) *
        ((localDiscrep2D S x y (t ⟨i.1 + 1, by omega⟩) (s ⟨j.1 + 1, by omega⟩) : ℝ) : ℂ)‖ ≤
      (∑ i : Fin (J₁ - 1), ∑ j : Fin (J₂ - 1),
        ‖v ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩ -
          v ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩ + v ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩‖) * D := by
    calc _ ≤ ∑ i : Fin (J₁ - 1), ‖∑ j : Fin (J₂ - 1),
            (v ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩ -
              v ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩ + v ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩) *
              ((localDiscrep2D S x y (t ⟨i.1 + 1, by omega⟩) (s ⟨j.1 + 1, by omega⟩) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin (J₁ - 1), ∑ j : Fin (J₂ - 1),
            ‖v ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩ -
              v ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩ + v ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩‖ * D := by
          refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hti := ht_rng ⟨i.1 + 1, by omega⟩
          have hsj := hs_rng ⟨j.1 + 1, by omega⟩
          exact mul_le_mul_of_nonneg_left (hD _ _ hti.1 hti.2 hsj.1 hsj.2) (norm_nonneg _)
      _ = _ := by simp_rw [← Finset.sum_mul]
  have hB : ‖∑ i : Fin (J₁ - 1),
      (v ⟨i.1, by omega⟩ ⟨J₂ - 1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ ⟨J₂ - 1, by omega⟩) *
        ((localDiscrep2D S x y (t ⟨i.1 + 1, by omega⟩) 1 : ℝ) : ℂ)‖ ≤
      (∑ i : Fin (J₁ - 1),
        ‖v ⟨i.1, by omega⟩ ⟨J₂ - 1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ ⟨J₂ - 1, by omega⟩‖) * D := by
    calc _ ≤ ∑ i : Fin (J₁ - 1),
            ‖v ⟨i.1, by omega⟩ ⟨J₂ - 1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ ⟨J₂ - 1, by omega⟩‖ * D := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hti := ht_rng ⟨i.1 + 1, by omega⟩
          exact mul_le_mul_of_nonneg_left (hD _ 1 hti.1 hti.2 zero_le_one le_rfl) (norm_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]
  have hC : ‖∑ j : Fin (J₂ - 1),
      (v ⟨J₁ - 1, by omega⟩ ⟨j.1, by omega⟩ - v ⟨J₁ - 1, by omega⟩ ⟨j.1 + 1, by omega⟩) *
        ((localDiscrep2D S x y 1 (s ⟨j.1 + 1, by omega⟩) : ℝ) : ℂ)‖ ≤
      (∑ j : Fin (J₂ - 1),
        ‖v ⟨J₁ - 1, by omega⟩ ⟨j.1, by omega⟩ - v ⟨J₁ - 1, by omega⟩ ⟨j.1 + 1, by omega⟩‖) * D := by
    calc _ ≤ ∑ j : Fin (J₂ - 1),
            ‖v ⟨J₁ - 1, by omega⟩ ⟨j.1, by omega⟩ - v ⟨J₁ - 1, by omega⟩ ⟨j.1 + 1, by omega⟩‖ * D := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hsj := hs_rng ⟨j.1 + 1, by omega⟩
          exact mul_le_mul_of_nonneg_left (hD 1 _ zero_le_one le_rfl hsj.1 hsj.2) (norm_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]
  unfold hardyKrauseVar2D
  calc ‖_ + _ + _‖
      ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := by linarith

/-- **2D Koksma–Hlawka Jump-Count Form (T-KH)**:
For a `J₁ × J₂` product-grid step function (`J₁, J₂ ≥ 1`) bounded by `‖v i j‖ ≤ M`
and 2D star-discrepancy bound `D ≥ 0`:
`‖∑_{a ∈ S} f(x_a, y_a) - |S| ∬_{[0,1)^2} f‖ ≤ 4 * J₁ * J₂ * M * D`. -/
theorem koksma_hlawka_2d_jump_count {α : Type*} [DecidableEq α] {J₁ J₂ : ℕ}
    (h1 : 1 ≤ J₁) (h2 : 1 ≤ J₂)
    (S : Finset α) (x y : α → ℝ)
    (hx : ∀ a ∈ S, 0 ≤ x a ∧ x a < 1) (hy : ∀ a ∈ S, 0 ≤ y a ∧ y a < 1)
    (t : Fin (J₁ + 1) → ℝ) (ht_mono : Monotone t) (ht0 : t 0 = 0) (ht1 : t (Fin.last J₁) = 1)
    (s : Fin (J₂ + 1) → ℝ) (hs_mono : Monotone s) (hs0 : s 0 = 0) (hs1 : s (Fin.last J₂) = 1)
    (v : Fin J₁ → Fin J₂ → ℂ) {M D : ℝ}
    (hM : ∀ i j, ‖v i j‖ ≤ M) (hM0 : 0 ≤ M) (hD0 : 0 ≤ D)
    (hD : ∀ u w, 0 ≤ u → u ≤ 1 → 0 ≤ w → w ≤ 1 → |localDiscrep2D S x y u w| ≤ D) :
    ‖(∑ a ∈ S, stepEval2D t s v (x a) (y a)) - (S.card : ℂ) * stepIntegral2D t s v‖ ≤
      4 * (J₁ : ℝ) * (J₂ : ℝ) * M * D := by
  have hvar : hardyKrauseVar2D h1 h2 v ≤ 4 * (J₁ : ℝ) * (J₂ : ℝ) * M := by
    unfold hardyKrauseVar2D
    have hA : ∑ i : Fin (J₁ - 1), ∑ j : Fin (J₂ - 1),
        ‖v ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩ -
          v ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩ + v ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩‖ ≤
        ((J₁ - 1 : ℕ) : ℝ) * ((J₂ - 1 : ℕ) : ℝ) * (4 * M) := by
      calc _ ≤ ∑ _i : Fin (J₁ - 1), ∑ _j : Fin (J₂ - 1), (4 * M) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have h1' := norm_add_le
              (v ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩ -
                v ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩)
              (v ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩)
            have h2' := norm_sub_le
              (v ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩)
              (v ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩)
            have h3' := norm_sub_le
              (v ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩)
            have := hM ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
            have := hM ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩
            have := hM ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩
            have := hM ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
            linarith
        _ = _ := by simp [mul_assoc]
    have hB : ∑ i : Fin (J₁ - 1),
        ‖v ⟨i.1, by omega⟩ ⟨J₂ - 1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ ⟨J₂ - 1, by omega⟩‖ ≤
        ((J₁ - 1 : ℕ) : ℝ) * (2 * M) := by
      calc _ ≤ ∑ _i : Fin (J₁ - 1), (2 * M) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have := norm_sub_le (v ⟨i.1, by omega⟩ ⟨J₂ - 1, by omega⟩) (v ⟨i.1 + 1, by omega⟩ ⟨J₂ - 1, by omega⟩)
            have := hM ⟨i.1, by omega⟩ ⟨J₂ - 1, by omega⟩
            have := hM ⟨i.1 + 1, by omega⟩ ⟨J₂ - 1, by omega⟩
            linarith
        _ = _ := by simp
    have hC : ∑ j : Fin (J₂ - 1),
        ‖v ⟨J₁ - 1, by omega⟩ ⟨j.1, by omega⟩ - v ⟨J₁ - 1, by omega⟩ ⟨j.1 + 1, by omega⟩‖ ≤
        ((J₂ - 1 : ℕ) : ℝ) * (2 * M) := by
      calc _ ≤ ∑ _j : Fin (J₂ - 1), (2 * M) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have := norm_sub_le (v ⟨J₁ - 1, by omega⟩ ⟨j.1, by omega⟩) (v ⟨J₁ - 1, by omega⟩ ⟨j.1 + 1, by omega⟩)
            have := hM ⟨J₁ - 1, by omega⟩ ⟨j.1, by omega⟩
            have := hM ⟨J₁ - 1, by omega⟩ ⟨j.1 + 1, by omega⟩
            linarith
        _ = _ := by simp
    have hsub1 : ((J₁ - 1 : ℕ) : ℝ) = (J₁ : ℝ) - 1 := Nat.cast_sub h1
    have hsub2 : ((J₂ - 1 : ℕ) : ℝ) = (J₂ : ℝ) - 1 := Nat.cast_sub h2
    have hJ1 : (1 : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast h1
    have hJ2 : (1 : ℝ) ≤ (J₂ : ℝ) := by exact_mod_cast h2
    rw [hsub1] at hA hB; rw [hsub2] at hA hC
    nlinarith
  exact (koksma_hlawka_2d_hardy_krause h1 h2 S x y hx hy t ht_mono ht0 ht1 s hs_mono hs0 hs1 v hD).trans
    (mul_le_mul_of_nonneg_right hvar hD0)

end DigitSums.TierCKoksmaHlawka

#print axioms DigitSums.TierCKoksmaHlawka.koksma_hlawka_1d_abel_identity
#print axioms DigitSums.TierCKoksmaHlawka.koksma_hlawka_1d_variation
#print axioms DigitSums.TierCKoksmaHlawka.koksma_hlawka_1d_jump_count
#print axioms DigitSums.TierCKoksmaHlawka.koksma_hlawka_2d_abel_identity
#print axioms DigitSums.TierCKoksmaHlawka.koksma_hlawka_2d_hardy_krause
#print axioms DigitSums.TierCKoksmaHlawka.koksma_hlawka_2d_jump_count
