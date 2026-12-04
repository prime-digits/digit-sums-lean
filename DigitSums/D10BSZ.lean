/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L043: P14 Theorem 3.4 (D10 `pvsf-thm:sarnak_mult_g`),
the Bourgain–Sarnak–Ziegler (BSZ) geometric-interval decomposition and all five
error-term bounds, plus the uniform off-diagonal specialization from
`pvsf-lem:lin_pair_g`.

Paper: `notes/round4-2026-11-25/papers-staging/D10-distribution/distribution.tex`
(lines 2136–2197, `pvsf-thm:sarnak_mult_g`).

Published external inputs (stated as named `Prop`s, never `axiom`s):
1. `Prop_BrunTitchmarsh`: Montgomery–Vaughan (1973), Theorem 2 (explicit
   Brun–Titchmarsh inequality on `(x, x + y]`).
2. `Prop_Mertens_Prod`: Mertens' third theorem upper bound on
   `∏_{D₀ < p ≤ D₁} (1 - 1/p)`.
3. `Prop_Chebyshev_Theta`: Chebyshev's prime-product bound
   `∏_{p ≤ D₁} p ≤ exp(2 D₁)`.
-/
import Mathlib
import DigitSums.D10Rest

open scoped BigOperators
open Finset

namespace DigitSums.D10BSZ

/-! ## §1. Published External Inputs (Named `Prop`s) -/

/-- Montgomery–Vaughan (1973), Theorem 2 (explicit Brun–Titchmarsh inequality):
for every `x ≥ 1` and `y > 1`, the number of primes in `(x, x + y]` is at most
`2 y / log y`. -/
def Prop_BrunTitchmarsh : Prop :=
  ∀ x y : ℝ, 1 ≤ x → 1 < y →
    (((Finset.Icc 1 (Nat.floor (x + y))).filter
      (fun p => Nat.Prime p ∧ x < (p : ℝ))).card : ℝ) ≤ 2 * y / Real.log y

/-- Mertens' third theorem (product form): there exists an absolute constant
`C_M > 0` such that for all real `2 ≤ D₀ ≤ D₁`,
`∏_{D₀ < p ≤ D₁} (1 - 1/p) ≤ C_M * log D₀ / log D₁`. -/
def Prop_Mertens_Prod (C_M : ℝ) : Prop :=
  0 < C_M ∧ ∀ D₀ D₁ : ℝ, 2 ≤ D₀ → D₀ ≤ D₁ →
    ∏ p ∈ (Finset.Icc 1 (Nat.floor D₁)).filter (fun p => Nat.Prime p ∧ D₀ < (p : ℝ)),
      (1 - (1 : ℝ) / (p : ℝ)) ≤ C_M * Real.log D₀ / Real.log D₁

/-- Chebyshev's bound (`θ(x) ≤ 2 x`): for all real `D₁ ≥ 2`, the product of
all primes `p ≤ D₁` is at most `exp(2 D₁)`. -/
def Prop_Chebyshev_Theta : Prop :=
  ∀ D₁ : ℝ, 2 ≤ D₁ →
    ((∏ p ∈ (Finset.Icc 1 (Nat.floor D₁)).filter Nat.Prime, p : ℕ) : ℝ) ≤
      Real.exp (2 * D₁)

/-! ## §2. Geometric-Interval Sets and Definitions -/

/-- Prime interval `P_j = {p prime : (1 + α)^j < p ≤ (1 + α)^(j + 1)}`. -/
noncomputable def primeInterval (α : ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor ((1 + α) ^ (j + 1)))).filter
    (fun p => Nat.Prime p ∧ (1 + α) ^ j < (p : ℝ))

/-- Union of all primes in `(D₀, D₁]` where `D₀ = (1 + α)^j₀`, `D₁ = (1 + α)^(j₁ + 1)`. -/
noncomputable def primeUnion (α : ℝ) (j₀ j₁ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor ((1 + α) ^ (j₁ + 1)))).filter
    (fun p => Nat.Prime p ∧ (1 + α) ^ j₀ < (p : ℝ))

/-- Product `M₀ = ∏_{D₀ < p ≤ D₁} p`. -/
noncomputable def primeProd (α : ℝ) (j₀ j₁ : ℕ) : ℕ :=
  ∏ p ∈ primeUnion α j₀ j₁, p

/-- Sifted set `S = {n ∈ [1, N] : ∃ j ∈ [j₀, j₁], ∃ p ∈ P_j, p ∣ n}`. -/
noncomputable def setS (N : ℕ) (α : ℝ) (j₀ j₁ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => ∃ p ∈ primeUnion α j₀ j₁, p ∣ n)

/-- `S_j`: `n ∈ [1, N]` having a unique prime factor in `P_j` (with multiplicity `1`)
and no prime factor in `⋃_{j₀ ≤ i < j} P_i`. -/
noncomputable def setSj (N : ℕ) (α : ℝ) (j₀ j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n =>
    (∃ p ∈ primeInterval α j, p ∣ n ∧ ¬ p ^ 2 ∣ n ∧
      ∀ q ∈ primeInterval α j, q ∣ n → q = p) ∧
    (∀ i ∈ Finset.Ico j₀ j, ∀ q ∈ primeInterval α i, ¬ q ∣ n))

/-- Upper bound `M_j = ⌊N / (1 + α)^(j + 1)⌋`. -/
noncomputable def Mj (N : ℕ) (α : ℝ) (j : ℕ) : ℕ :=
  Nat.floor ((N : ℝ) / (1 + α) ^ (j + 1))

/-- `Q_j = {m ∈ [1, M_j] : m has no prime factor in ⋃_{j₀ ≤ i ≤ j} P_i}`. -/
noncomputable def setQj (N : ℕ) (α : ℝ) (j₀ j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Mj N α j)).filter (fun m =>
    ∀ i ∈ Finset.Icc j₀ j, ∀ q ∈ primeInterval α i, ¬ q ∣ m)

/-- Product image `P_j Q_j = {p * m : p ∈ P_j, m ∈ Q_j}`. -/
noncomputable def prodPQ (N : ℕ) (α : ℝ) (j₀ j : ℕ) : Finset ℕ :=
  (primeInterval α j ×ˢ setQj N α j₀ j).image (fun pm => pm.1 * pm.2)

/-! ## §3. Basic Membership and Disjointness Lemmas -/

lemma mem_primeInterval_iff {α : ℝ} (hα : 0 < α) {j p : ℕ} :
    p ∈ primeInterval α j ↔
      Nat.Prime p ∧ (1 + α) ^ j < (p : ℝ) ∧ (p : ℝ) ≤ (1 + α) ^ (j + 1) := by
  simp only [primeInterval, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hp_le⟩, hp_pr, hp_gt⟩
    refine ⟨hp_pr, hp_gt, ?_⟩
    have hnonneg : (0 : ℝ) ≤ (1 + α) ^ (j + 1) := by positivity
    exact (Nat.le_floor_iff hnonneg).mp hp_le
  · rintro ⟨hp_pr, hp_gt, hp_le⟩
    refine ⟨⟨hp_pr.one_le, ?_⟩, hp_pr, hp_gt⟩
    have hnonneg : (0 : ℝ) ≤ (1 + α) ^ (j + 1) := by positivity
    exact (Nat.le_floor_iff hnonneg).mpr hp_le

lemma mem_primeUnion_iff {α : ℝ} (hα : 0 < α) {j₀ j₁ p : ℕ} :
    p ∈ primeUnion α j₀ j₁ ↔
      Nat.Prime p ∧ (1 + α) ^ j₀ < (p : ℝ) ∧ (p : ℝ) ≤ (1 + α) ^ (j₁ + 1) := by
  simp only [primeUnion, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hp_le⟩, hp_pr, hp_gt⟩
    refine ⟨hp_pr, hp_gt, ?_⟩
    have hnonneg : (0 : ℝ) ≤ (1 + α) ^ (j₁ + 1) := by positivity
    exact (Nat.le_floor_iff hnonneg).mp hp_le
  · rintro ⟨hp_pr, hp_gt, hp_le⟩
    refine ⟨⟨hp_pr.one_le, ?_⟩, hp_pr, hp_gt⟩
    have hnonneg : (0 : ℝ) ≤ (1 + α) ^ (j₁ + 1) := by positivity
    exact (Nat.le_floor_iff hnonneg).mpr hp_le

lemma primeInterval_disjoint {α : ℝ} (hα : 0 < α) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (primeInterval α i) (primeInterval α j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  rw [mem_primeInterval_iff hα] at hpi hpj
  have h1 : (1 : ℝ) < 1 + α := by linarith
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : (1 + α) ^ (i + 1) ≤ (1 + α) ^ j :=
      pow_le_pow_right₀ (le_of_lt h1) hlt
    linarith [hpi.2.2, hpj.2.1]
  · have hle : (1 + α) ^ (j + 1) ≤ (1 + α) ^ i :=
      pow_le_pow_right₀ (le_of_lt h1) hgt
    linarith [hpj.2.2, hpi.2.1]

lemma primeUnion_eq_biUnion {α : ℝ} (hα : 0 < α) {j₀ j₁ : ℕ} (hj : j₀ ≤ j₁) :
    primeUnion α j₀ j₁ = (Finset.Icc j₀ j₁).biUnion (primeInterval α) := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_primeUnion_iff hα, mem_primeInterval_iff hα]
  have h1 : (1 : ℝ) < 1 + α := by linarith
  constructor
  · rintro ⟨hp_pr, hgt, hle⟩
    -- Find largest j ≥ j₀ with (1 + α)^j < p
    have hex : ∃ j, j₀ ≤ j ∧ j ≤ j₁ ∧ (1 + α) ^ j < (p : ℝ) ∧ (p : ℝ) ≤ (1 + α) ^ (j + 1) := by
      have hne : ((Finset.Icc j₀ j₁).filter (fun j => (1 + α) ^ j < (p : ℝ))).Nonempty :=
        ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hj⟩, hgt⟩⟩
      let j := ((Finset.Icc j₀ j₁).filter (fun j => (1 + α) ^ j < (p : ℝ))).max' hne
      have hj_mem : j ∈ (Finset.Icc j₀ j₁).filter (fun j => (1 + α) ^ j < (p : ℝ)) :=
        Finset.max'_mem _ hne
      rw [Finset.mem_filter, Finset.mem_Icc] at hj_mem
      refine ⟨j, hj_mem.1.1, hj_mem.1.2, hj_mem.2, ?_⟩
      by_cases hjeq : j = j₁
      · rw [hjeq]; exact hle
      · have hj1_le : j + 1 ≤ j₁ := Nat.succ_le_of_lt (lt_of_le_of_ne hj_mem.1.2 hjeq)
        by_contra hnot
        push Not at hnot
        have hmem1 : j + 1 ∈ (Finset.Icc j₀ j₁).filter (fun k => (1 + α) ^ k < (p : ℝ)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj1_le⟩, hnot⟩
        have hle_max : j + 1 ≤ j := Finset.le_max' _ _ hmem1
        omega
    rcases hex with ⟨j, hj0, hj1, h1', h2'⟩
    exact ⟨j, ⟨hj0, hj1⟩, hp_pr, h1', h2'⟩
  · rintro ⟨j, ⟨hj0, hj1⟩, hp_pr, hgt, hle⟩
    refine ⟨hp_pr, lt_of_le_of_lt (pow_le_pow_right₀ (le_of_lt h1) hj0) hgt,
      le_trans hle (pow_le_pow_right₀ (le_of_lt h1) (Nat.succ_le_succ hj1))⟩

lemma sum_card_primeInterval_le {α : ℝ} (hα : 0 < α) {j₀ j₁ : ℕ} (hj : j₀ ≤ j₁) :
    (∑ j ∈ Finset.Icc j₀ j₁, (primeInterval α j).card : ℝ) ≤ (1 + α) ^ (j₁ + 1) := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc j₀ j₁) : Set ℕ) (primeInterval α) := by
    intro i _ j _ hij
    exact primeInterval_disjoint hα hij
  have hcard : ∑ j ∈ Finset.Icc j₀ j₁, (primeInterval α j).card =
      (primeUnion α j₀ j₁).card := by
    rw [primeUnion_eq_biUnion hα hj, Finset.card_biUnion hdisj]
  have hsub : primeUnion α j₀ j₁ ⊆ Finset.Icc 1 (Nat.floor ((1 + α) ^ (j₁ + 1))) :=
    Finset.filter_subset _ _
  have hle_nat : (primeUnion α j₀ j₁).card ≤ Nat.floor ((1 + α) ^ (j₁ + 1)) := by
    calc (primeUnion α j₀ j₁).card
        ≤ (Finset.Icc 1 (Nat.floor ((1 + α) ^ (j₁ + 1)))).card := Finset.card_le_card hsub
      _ = Nat.floor ((1 + α) ^ (j₁ + 1)) := by simp
  have hnonneg : (0 : ℝ) ≤ (1 + α) ^ (j₁ + 1) := by positivity
  calc (∑ j ∈ Finset.Icc j₀ j₁, (primeInterval α j).card : ℝ)
      = ((∑ j ∈ Finset.Icc j₀ j₁, (primeInterval α j).card : ℕ) : ℝ) := by push_cast; rfl
    _ = ((primeUnion α j₀ j₁).card : ℝ) := by rw [hcard]
    _ ≤ (Nat.floor ((1 + α) ^ (j₁ + 1)) : ℝ) := by exact_mod_cast hle_nat
    _ ≤ (1 + α) ^ (j₁ + 1) := Nat.floor_le hnonneg

/-! ## §4. Eq. (`pvsf-eq:bsz_pj`): Prime Interval Bound from Brun–Titchmarsh -/

/-- Elementary lower bound `log(1 + α) ≥ α / 2` for `α ∈ (0, 1/2]`. -/
lemma log_one_add_ge_half {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    α / 2 ≤ Real.log (1 + α) := by
  have h1 : (0 : ℝ) < (1 + α)⁻¹ := by positivity
  have hlog : Real.log ((1 + α)⁻¹) ≤ (1 + α)⁻¹ - 1 := Real.log_le_sub_one_of_pos h1
  rw [Real.log_inv] at hlog
  have h2 : 1 - (1 + α)⁻¹ ≤ Real.log (1 + α) := by linarith
  have h3 : 1 - (1 + α)⁻¹ = α / (1 + α) := by field_simp; ring
  rw [h3] at h2
  have h4 : α / 2 ≤ α / (1 + α) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith : (0 : ℝ) < 1 + α)]
    nlinarith
  exact le_trans h4 h2

/-- Eq. (`pvsf-eq:bsz_pj`): for `α ∈ (0, 1/2]`, `j ≥ j₀ ≥ 1`, and `(1 + α)^j₀ ≥ 4 α⁻²`,
`|P_j| / (1 + α)^j ≤ 8 / j` under `Prop_BrunTitchmarsh`. -/
theorem bsz_pj_bound (hBT : Prop_BrunTitchmarsh)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    {j₀ j : ℕ} (hj₀ : 1 ≤ j₀) (hjj₀ : j₀ ≤ j)
    (hD₀ : 4 * α⁻¹ ^ 2 ≤ (1 + α) ^ j₀) :
    ((primeInterval α j).card : ℝ) / (1 + α) ^ j ≤ 8 / (j : ℝ) := by
  set x : ℝ := (1 + α) ^ j
  set y : ℝ := α * x
  have h1α : (1 : ℝ) < 1 + α := by linarith
  have hx_ge_D₀ : (1 + α) ^ j₀ ≤ x := pow_le_pow_right₀ (le_of_lt h1α) hjj₀
  have hx_ge_4 : 4 * α⁻¹ ^ 2 ≤ x := le_trans hD₀ hx_ge_D₀
  have hα_inv_ge : (2 : ℝ) ≤ α⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hα0]; linarith
  have hx_ge_16 : (16 : ℝ) ≤ x := by nlinarith
  have hx_pos : 0 < x := by linarith
  have hx_ge_1 : 1 ≤ x := by linarith
  have hy_ge_sqrt : 2 * Real.sqrt x ≤ y := by
    have hsq : (2 * Real.sqrt x) ^ 2 ≤ y ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hx_pos)]
      have hα2 : 4 ≤ α ^ 2 * x := by
        have h := mul_le_mul_of_nonneg_left hx_ge_4 (sq_nonneg α)
        have hsimp : α ^ 2 * (4 * α⁻¹ ^ 2) = 4 := by field_simp
        linarith
      nlinarith
    nlinarith [Real.sqrt_nonneg x, show 0 ≤ y by positivity]
  have hy_gt_1 : 1 < y := by
    have hsqx : (4 : ℝ) ≤ Real.sqrt x := by
      rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]
      exact Real.sqrt_le_sqrt hx_ge_16
    linarith
  have hxy : x + y = (1 + α) ^ (j + 1) := by
    simp only [x, y, pow_succ]; ring
  have hcard_eq : primeInterval α j =
      (Finset.Icc 1 (Nat.floor (x + y))).filter (fun p => Nat.Prime p ∧ x < (p : ℝ)) := by
    simp only [primeInterval, hxy, x]
  have hBT_j : ((primeInterval α j).card : ℝ) ≤ 2 * y / Real.log y := by
    rw [hcard_eq]
    exact hBT x y hx_ge_1 hy_gt_1
  have hlog_y_ge : Real.log x / 2 ≤ Real.log y := by
    have h2sq : Real.sqrt x ≤ y := by linarith [Real.sqrt_nonneg x]
    have hlog_sq : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt (le_of_lt hx_pos)
    rw [← hlog_sq]
    exact Real.log_le_log (Real.sqrt_pos.mpr hx_pos) h2sq
  have hlog_x : Real.log x = (j : ℝ) * Real.log (1 + α) := by
    simp only [x, Real.log_pow]
  have hj_pos : (0 : ℝ) < (j : ℝ) := by
    have : 1 ≤ j := le_trans hj₀ hjj₀
    exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hlog_y_lower : α * (j : ℝ) / 4 ≤ Real.log y := by
    have hlg := log_one_add_ge_half hα0 hα1
    calc α * (j : ℝ) / 4 = (j : ℝ) * (α / 2) / 2 := by ring
      _ ≤ (j : ℝ) * Real.log (1 + α) / 2 := by nlinarith
      _ = Real.log x / 2 := by rw [hlog_x]
      _ ≤ Real.log y := hlog_y_ge
  have hlog_y_pos : 0 < Real.log y := by
    have : 0 < α * (j : ℝ) / 4 := by positivity
    linarith
  calc ((primeInterval α j).card : ℝ) / x
      ≤ (2 * y / Real.log y) / x := div_le_div_of_nonneg_right hBT_j (le_of_lt hx_pos)
    _ = 2 * α / Real.log y := by
        simp only [y]; field_simp
    _ ≤ 2 * α / (α * (j : ℝ) / 4) := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_y_lower
    _ = 8 / (j : ℝ) := by field_simp; ring

/-! ## §5. Error Term 1: Sifting `[1, N] \ S` by Exact Periodicity -/

/-- Exact periodicity bound: `#{n ∈ [1, N] : gcd(n, M) = 1} ≤ (N / M + 1) * φ(M)`
for every `M ≥ 1`. -/
lemma card_coprime_Icc_le (N M : ℕ) (hM : 1 ≤ M) :
    (((Finset.Icc 1 N).filter (fun n => Nat.Coprime n M)).card : ℝ) ≤
      ((N : ℝ) / (M : ℝ) + 1) * (Nat.totient M : ℝ) := by
  set K : ℕ := N / M + 1
  have hsub : (Finset.Icc 1 N).filter (fun n => Nat.Coprime n M) ⊆
      (Finset.range K).biUnion (fun q =>
        (Finset.Ico (q * M) ((q + 1) * M)).filter (fun n => Nat.Coprime n M)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_biUnion]
    refine ⟨n / M, ?_, ?_⟩
    · rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)
    · rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨Nat.div_mul_le_self n M, ?_⟩, hn.2⟩
      have := Nat.lt_div_mul_add (a := n) (b := M) (by omega)
      linarith
  have hblock : ∀ q : ℕ,
      ((Finset.Ico (q * M) ((q + 1) * M)).filter (fun n => Nat.Coprime n M)).card =
        Nat.totient M := by
    intro q
    rw [Nat.totient_eq_card_coprime]
    refine Finset.card_bij (fun n _ => n - q * M) ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Ico] at hn
      rw [Finset.mem_filter, Finset.mem_range]
      have hlt : n < q * M + M := by linarith [hn.1.2]
      refine ⟨by omega, ?_⟩
      have heq : n = (n - q * M) + M * q := by rw [mul_comm M q]; exact (Nat.sub_add_cancel hn.1.1).symm
      have hc : Nat.Coprime ((n - q * M) + M * q) M := by rw [← heq]; exact hn.2
      exact ((Nat.coprime_add_mul_left_left (n - q * M) M q).mp hc).symm
    · intro n₁ hn₁ n₂ hn₂ h
      rw [Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
      omega
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨q * M + r, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by linarith⟩, ?_⟩
      rw [add_comm, mul_comm q M]
      exact (Nat.coprime_add_mul_left_left r M q).mpr hr.2.symm
  have hcard_le : ((Finset.Icc 1 N).filter (fun n => Nat.Coprime n M)).card ≤
      K * Nat.totient M := by
    calc ((Finset.Icc 1 N).filter (fun n => Nat.Coprime n M)).card
        ≤ ((Finset.range K).biUnion (fun q =>
            (Finset.Ico (q * M) ((q + 1) * M)).filter (fun n => Nat.Coprime n M))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ q ∈ Finset.range K,
            ((Finset.Ico (q * M) ((q + 1) * M)).filter (fun n => Nat.Coprime n M)).card :=
          Finset.card_biUnion_le
      _ = ∑ _q ∈ Finset.range K, Nat.totient M := by
          refine Finset.sum_congr rfl (fun q _ => hblock q)
      _ = K * Nat.totient M := by simp
  have hK_le : (K : ℝ) ≤ (N : ℝ) / (M : ℝ) + 1 := by
    simp only [K, Nat.cast_add, Nat.cast_one]
    have hdiv : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
      exact Nat.cast_div_le
    linarith
  calc (((Finset.Icc 1 N).filter (fun n => Nat.Coprime n M)).card : ℝ)
      ≤ ((K * Nat.totient M : ℕ) : ℝ) := by exact_mod_cast hcard_le
    _ = (K : ℝ) * (Nat.totient M : ℝ) := by push_cast; rfl
    _ ≤ ((N : ℝ) / (M : ℝ) + 1) * (Nat.totient M : ℝ) :=
        mul_le_mul_of_nonneg_right hK_le (Nat.cast_nonneg _)

/-- For a finite set `P` of primes, `φ(∏_{p ∈ P} p) / (∏_{p ∈ P} p) = ∏_{p ∈ P} (1 - 1/p)`. -/
lemma totient_div_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    (Nat.totient (∏ p ∈ P, p) : ℝ) / ((∏ p ∈ P, p : ℕ) : ℝ) =
      ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : Nat.Prime p := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have hq_pr := hs q hq
      exact (Nat.coprime_primes hp hq_pr).mpr (fun h => hps (h ▸ hq))
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
      Nat.totient_prime hp]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hfac : ((p - 1 : ℕ) : ℝ) / (p : ℝ) = 1 - 1 / (p : ℝ) := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
      field_simp
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, hfac, ih hs]

/-- Error Term 1 (line 2159): exact periodicity bound on `[1, N] \ S`
together with Mertens and Chebyshev. -/
theorem error_term_1 {C_M : ℝ} (hMert : Prop_Mertens_Prod C_M) (hCheb : Prop_Chebyshev_Theta)
    (N : ℕ) {α : ℝ} (hα : 0 < α) {j₀ j₁ : ℕ} (hj : j₀ ≤ j₁)
    (hD₀ : 2 ≤ (1 + α) ^ j₀) :
    (((Finset.Icc 1 N) \ setS N α j₀ j₁).card : ℝ) ≤
      C_M * (N : ℝ) * Real.log ((1 + α) ^ j₀) / Real.log ((1 + α) ^ (j₁ + 1)) +
        Real.exp (2 * (1 + α) ^ (j₁ + 1)) := by
  set M₀ := primeProd α j₀ j₁
  have hP_pr : ∀ p ∈ primeUnion α j₀ j₁, Nat.Prime p := fun p hp =>
    (mem_primeUnion_iff hα).mp hp |>.1
  have hM₀_pos : 1 ≤ M₀ := by
    have : 0 < M₀ := Finset.prod_pos (fun p hp => (hP_pr p hp).pos)
    omega
  have hset_eq : (Finset.Icc 1 N) \ setS N α j₀ j₁ =
      (Finset.Icc 1 N).filter (fun n => Nat.Coprime n M₀) := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_filter, setS, not_and, not_exists]
    constructor
    · rintro ⟨hn, hnot⟩
      refine ⟨hn, ?_⟩
      refine Nat.Coprime.prod_right (fun p hp => ?_)
      have hp_pr := hP_pr p hp
      exact (hp_pr.coprime_iff_not_dvd.mpr (hnot hn p hp)).symm
    · rintro ⟨hn, hcop⟩
      refine ⟨hn, fun _ p hp hdiv => ?_⟩
      have hp_pr := hP_pr p hp
      have hp_dvd_M : p ∣ M₀ := Finset.dvd_prod_of_mem _ hp
      have hp_dvd_gcd : p ∣ Nat.gcd n M₀ := Nat.dvd_gcd hdiv hp_dvd_M
      rw [hcop.gcd_eq_one] at hp_dvd_gcd
      exact hp_pr.not_dvd_one hp_dvd_gcd
  rw [hset_eq]
  have hper := card_coprime_Icc_le N M₀ hM₀_pos
  have hM₀_rpos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀_pos
  have hsplit : ((N : ℝ) / (M₀ : ℝ) + 1) * (Nat.totient M₀ : ℝ) =
      (N : ℝ) * ((Nat.totient M₀ : ℝ) / (M₀ : ℝ)) + (Nat.totient M₀ : ℝ) := by
    field_simp
  have htot_eq : (Nat.totient M₀ : ℝ) / (M₀ : ℝ) =
      ∏ p ∈ primeUnion α j₀ j₁, (1 - (1 : ℝ) / (p : ℝ)) := totient_div_prod_primes _ hP_pr
  rw [hsplit, htot_eq] at hper
  have htot_le : (Nat.totient M₀ : ℝ) ≤ (M₀ : ℝ) := by
    exact_mod_cast Nat.totient_le M₀
  have h1α : (1 : ℝ) < 1 + α := by linarith
  have hD01 : (1 + α) ^ j₀ ≤ (1 + α) ^ (j₁ + 1) :=
    pow_le_pow_right₀ (le_of_lt h1α) (by omega)
  have hMert_app : ∏ p ∈ primeUnion α j₀ j₁, (1 - (1 : ℝ) / (p : ℝ)) ≤ C_M * Real.log ((1 + α) ^ j₀) / Real.log ((1 + α) ^ (j₁ + 1)) := hMert.2 ((1 + α) ^ j₀) ((1 + α) ^ (j₁ + 1)) hD₀ hD01
  have hM₀_le_cheb : (M₀ : ℝ) ≤ Real.exp (2 * (1 + α) ^ (j₁ + 1)) := by
    have hsub : primeUnion α j₀ j₁ ⊆
        (Finset.Icc 1 (Nat.floor ((1 + α) ^ (j₁ + 1)))).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter]
      exact ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    have hprod_le : M₀ ≤ ∏ p ∈ (Finset.Icc 1 (Nat.floor ((1 + α) ^ (j₁ + 1)))).filter Nat.Prime, p := by
      refine Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ => ?_)
      exact (Finset.mem_filter.mp hp).2.one_le
    calc (M₀ : ℝ)
        ≤ ((∏ p ∈ (Finset.Icc 1 (Nat.floor ((1 + α) ^ (j₁ + 1)))).filter Nat.Prime, p : ℕ) : ℝ) := by
          exact_mod_cast hprod_le
      _ ≤ Real.exp (2 * (1 + α) ^ (j₁ + 1)) := hCheb _ (le_trans hD₀ hD01)
  calc (((Finset.Icc 1 N).filter (fun n => Nat.Coprime n M₀)).card : ℝ)
      ≤ (N : ℝ) * (∏ p ∈ primeUnion α j₀ j₁, (1 - (1 : ℝ) / (p : ℝ))) + (Nat.totient M₀ : ℝ) := hper
    _ ≤ (N : ℝ) * (C_M * Real.log ((1 + α) ^ j₀) / Real.log ((1 + α) ^ (j₁ + 1))) +
          Real.exp (2 * (1 + α) ^ (j₁ + 1)) := by
        have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hm := mul_le_mul_of_nonneg_left hMert_app hN
        linarith
    _ = C_M * (N : ℝ) * Real.log ((1 + α) ^ j₀) / Real.log ((1 + α) ^ (j₁ + 1)) +
          Real.exp (2 * (1 + α) ^ (j₁ + 1)) := by ring

/-! ## §6. Error Term 2: Multiple Prime Factors in the Same Interval (`S \ ⋃ S_j`) -/

lemma setSj_pairwiseDisjoint (N : ℕ) (α : ℝ) (j₀ j₁ : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.Icc j₀ j₁) : Set ℕ) (setSj N α j₀) := by
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
  change Disjoint (setSj N α j₀ i) (setSj N α j₀ j)
  rw [Finset.disjoint_left]
  intro n hni hnj
  rw [setSj, Finset.mem_filter] at hni hnj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rcases hni.2.1 with ⟨p, hp, hdiv, _⟩
    exact hnj.2.2 i (Finset.mem_Ico.mpr ⟨hi.1, hlt⟩) p hp hdiv
  · rcases hnj.2.1 with ⟨p, hp, hdiv, _⟩
    exact hni.2.2 j (Finset.mem_Ico.mpr ⟨hj.1, hgt⟩) p hp hdiv

/-- Elementary telescoping bound `∑_{j=j₀}^{j₁} 1/j^2 ≤ 2 / j₀` for `j₀ ≥ 1`. -/
lemma sum_inv_sq_le {j₀ j₁ : ℕ} (hj₀ : 1 ≤ j₀) :
    ∑ j ∈ Finset.Icc j₀ j₁, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 / (j₀ : ℝ) := by
  have hterm : ∀ j ∈ Finset.Icc j₀ j₁,
      (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_trans hj₀ hj.1)
    have hpos1 : (0 : ℝ) < (j : ℝ) := by linarith
    have hpos2 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
    have hdiff : 2 * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) = 2 / ((j : ℝ) * ((j : ℝ) + 1)) := by
      field_simp; ring
    rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc ∑ j ∈ Finset.Icc j₀ j₁, (1 : ℝ) / (j : ℝ) ^ 2
      ≤ ∑ j ∈ Finset.Icc j₀ j₁, 2 * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ j ∈ Finset.Icc j₀ j₁, (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * (1 / (j₀ : ℝ)) := by
        by_cases hle : j₀ ≤ j₁
        · have htel : ∑ j ∈ Finset.Icc j₀ j₁, (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) =
              1 / (j₀ : ℝ) - 1 / ((j₁ : ℝ) + 1) := by
            clear hterm
            induction j₁, hle using Nat.le_induction with
            | base => simp only [Finset.Icc_self, Finset.sum_singleton]
            | succ k hk ih =>
              rw [Finset.sum_Icc_succ_top (by omega : j₀ ≤ k + 1), ih]
              push_cast; ring
          rw [htel]
          have hnonneg : (0 : ℝ) ≤ 1 / ((j₁ : ℝ) + 1) := by positivity
          linarith
        · have hemp : Finset.Icc j₀ j₁ = ∅ := Finset.Icc_eq_empty hle
          rw [hemp, Finset.sum_empty]
          have : (0 : ℝ) ≤ 1 / (j₀ : ℝ) := by positivity
          linarith
    _ = 2 / (j₀ : ℝ) := by ring

/-- Error Term 2 (line 2163): `|S \ ⋃_{j=j₀}^{j₁} S_j| ≤ 128 α N / log D₀ ≤ 128 α N`. -/
theorem error_term_2 (hBT : Prop_BrunTitchmarsh)
    (N : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    {j₀ j₁ : ℕ} (hj₀ : 1 ≤ j₀) (hj : j₀ ≤ j₁)
    (hD₀ : 4 * α⁻¹ ^ 2 ≤ (1 + α) ^ j₀) :
    ((setS N α j₀ j₁ \ (Finset.Icc j₀ j₁).biUnion (setSj N α j₀)).card : ℝ) ≤
      128 * α * (N : ℝ) := by
  -- Every n ∈ S \ ⋃ S_j has a minimal j ∈ [j₀, j₁] with a prime in P_j dividing n,
  -- and then has p₁, p₂ ∈ P_j with p₁ * p₂ ∣ n.
  have hsub : setS N α j₀ j₁ \ (Finset.Icc j₀ j₁).biUnion (setSj N α j₀) ⊆
      (Finset.Icc j₀ j₁).biUnion (fun j =>
        (primeInterval α j ×ˢ primeInterval α j).biUnion (fun pp =>
          (Finset.Icc 1 N).filter (fun n => pp.1 * pp.2 ∣ n))) := by
    intro n hn
    rw [Finset.mem_sdiff] at hn
    rcases hn with ⟨hnS, hnNot⟩
    rw [setS, Finset.mem_filter] at hnS
    rcases hnS with ⟨hnIcc, p₀, hp₀, hdiv₀⟩
    rw [primeUnion_eq_biUnion hα0 hj, Finset.mem_biUnion] at hp₀
    rcases hp₀ with ⟨j_ex, hj_ex, hp₀_int⟩
    -- Take minimal j ∈ [j₀, j₁] with ∃ p ∈ P_j, p ∣ n
    have hne : ((Finset.Icc j₀ j₁).filter (fun j => ∃ p ∈ primeInterval α j, p ∣ n)).Nonempty :=
      ⟨j_ex, Finset.mem_filter.mpr ⟨hj_ex, p₀, hp₀_int, hdiv₀⟩⟩
    set j := ((Finset.Icc j₀ j₁).filter (fun j => ∃ p ∈ primeInterval α j, p ∣ n)).min' hne
    have hj_mem := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at hj_mem
    have hno_prev : ∀ i ∈ Finset.Ico j₀ j, ∀ q ∈ primeInterval α i, ¬ q ∣ n := by
      intro i hi q hq hqn
      rw [Finset.mem_Ico] at hi
      have hj_le : j ≤ j₁ := (Finset.mem_Icc.mp hj_mem.1).2
      have hi_mem : i ∈ (Finset.Icc j₀ j₁).filter (fun k => ∃ p ∈ primeInterval α k, p ∣ n) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi.1, by omega⟩, q, hq, hqn⟩
      have hmin : j ≤ i := Finset.min'_le _ _ hi_mem
      omega
    have hn_not_Sj : n ∉ setSj N α j₀ j := fun h =>
      hnNot (Finset.mem_biUnion.mpr ⟨j, hj_mem.1, h⟩)
    rw [setSj, Finset.mem_filter] at hn_not_Sj
    push Not at hn_not_Sj
    rcases hj_mem.2 with ⟨p₁, hp₁, hp₁_div⟩
    have hbad := hn_not_Sj hnIcc
    -- Since hno_prev holds, the first conjunct of S_j must fail for p₁
    have hex_pair : ∃ p₂ ∈ primeInterval α j, p₁ * p₂ ∣ n := by
      by_cases hsq : p₁ ^ 2 ∣ n
      · exact ⟨p₁, hp₁, by rwa [sq] at hsq⟩
      · by_contra hno
        push Not at hno
        have huniq : ∀ q ∈ primeInterval α j, q ∣ n → q = p₁ := by
          intro q hq hqn
          by_contra hne_qp
          have hp₁_pr := (mem_primeInterval_iff hα0).mp hp₁ |>.1
          have hq_pr := (mem_primeInterval_iff hα0).mp hq |>.1
          have hcop : Nat.Coprime p₁ q := (Nat.coprime_primes hp₁_pr hq_pr).mpr (Ne.symm hne_qp)
          exact hno q hq (hcop.mul_dvd_of_dvd_of_dvd hp₁_div hqn)
        rcases hbad ⟨p₁, hp₁, hp₁_div, hsq, huniq⟩ with ⟨i, hi, q, hq, hqn⟩
        exact hno_prev i hi q hq hqn
    rcases hex_pair with ⟨p₂, hp₂, hmul_div⟩
    rw [Finset.mem_biUnion]
    refine ⟨j, hj_mem.1, Finset.mem_biUnion.mpr ⟨(p₁, p₂), Finset.mem_product.mpr ⟨hp₁, hp₂⟩, ?_⟩⟩
    exact Finset.mem_filter.mpr ⟨hnIcc, hmul_div⟩
  -- Bound cardinality of multiples of d in [1, N] by N / d
  have hmult : ∀ d : ℕ, 1 ≤ d →
      (((Finset.Icc 1 N).filter (fun n => d ∣ n)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    intro d hd
    have hcard : ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card ≤ N / d := by
      have hinj : (Finset.Icc 1 N).filter (fun n => d ∣ n) ⊆
          (Finset.Icc 1 (N / d)).image (fun k => d * k) := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        rcases hn.2 with ⟨k, rfl⟩
        rw [Finset.mem_image]
        refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0
          have : k = 0 := by omega
          subst this; simp at hn
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [hn.1.2])
      calc ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card
          ≤ ((Finset.Icc 1 (N / d)).image (fun k => d * k)).card := Finset.card_le_card hinj
        _ ≤ (Finset.Icc 1 (N / d)).card := Finset.card_image_le
        _ = N / d := by simp
    calc (((Finset.Icc 1 N).filter (fun n => d ∣ n)).card : ℝ)
        ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast hcard
      _ ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
  -- Sum over j and p₁, p₂ ∈ P_j
  have hstep1 : ((setS N α j₀ j₁ \ (Finset.Icc j₀ j₁).biUnion (setSj N α j₀)).card : ℝ) ≤
      ∑ j ∈ Finset.Icc j₀ j₁,
        ∑ pp ∈ primeInterval α j ×ˢ primeInterval α j,
          (((Finset.Icc 1 N).filter (fun n => pp.1 * pp.2 ∣ n)).card : ℝ) := by
    have hnat : (setS N α j₀ j₁ \ (Finset.Icc j₀ j₁).biUnion (setSj N α j₀)).card ≤
        ∑ j ∈ Finset.Icc j₀ j₁,
          ∑ pp ∈ primeInterval α j ×ˢ primeInterval α j,
            ((Finset.Icc 1 N).filter (fun n => pp.1 * pp.2 ∣ n)).card := by
      calc (setS N α j₀ j₁ \ (Finset.Icc j₀ j₁).biUnion (setSj N α j₀)).card
          ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ j ∈ Finset.Icc j₀ j₁,
              ((primeInterval α j ×ˢ primeInterval α j).biUnion (fun pp =>
                (Finset.Icc 1 N).filter (fun n => pp.1 * pp.2 ∣ n))).card := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.Icc j₀ j₁,
              ∑ pp ∈ primeInterval α j ×ˢ primeInterval α j,
                ((Finset.Icc 1 N).filter (fun n => pp.1 * pp.2 ∣ n)).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
    exact_mod_cast hnat
  have hstep2 : ∀ j ∈ Finset.Icc j₀ j₁,
      ∑ pp ∈ primeInterval α j ×ˢ primeInterval α j,
        (((Finset.Icc 1 N).filter (fun n => pp.1 * pp.2 ∣ n)).card : ℝ) ≤
      (N : ℝ) * (((primeInterval α j).card : ℝ) / (1 + α) ^ j) ^ 2 := by
    intro j _
    have hinner : ∀ pp ∈ primeInterval α j ×ˢ primeInterval α j,
        (((Finset.Icc 1 N).filter (fun n => pp.1 * pp.2 ∣ n)).card : ℝ) ≤
          (N : ℝ) / ((1 + α) ^ j) ^ 2 := by
      intro pp hpp
      rw [Finset.mem_product] at hpp
      have hp1 := (mem_primeInterval_iff hα0).mp hpp.1
      have hp2 := (mem_primeInterval_iff hα0).mp hpp.2
      have hprod_ge1 : 1 ≤ pp.1 * pp.2 := Nat.mul_pos hp1.1.pos hp2.1.pos
      have hpow_pos : (0 : ℝ) < (1 + α) ^ j := by positivity
      have hmul_gt : ((1 + α) ^ j) ^ 2 < ((pp.1 * pp.2 : ℕ) : ℝ) := by
        push_cast; rw [sq]
        exact mul_lt_mul'' hp1.2.1 hp2.2.1 (le_of_lt hpow_pos) (le_of_lt hpow_pos)
      calc (((Finset.Icc 1 N).filter (fun n => pp.1 * pp.2 ∣ n)).card : ℝ)
          ≤ (N : ℝ) / ((pp.1 * pp.2 : ℕ) : ℝ) := hmult _ hprod_ge1
        _ ≤ (N : ℝ) / ((1 + α) ^ j) ^ 2 :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) (le_of_lt hmul_gt)
    calc ∑ pp ∈ primeInterval α j ×ˢ primeInterval α j,
            (((Finset.Icc 1 N).filter (fun n => pp.1 * pp.2 ∣ n)).card : ℝ)
        ≤ ∑ _pp ∈ primeInterval α j ×ˢ primeInterval α j, (N : ℝ) / ((1 + α) ^ j) ^ 2 :=
          Finset.sum_le_sum hinner
      _ = ((primeInterval α j ×ˢ primeInterval α j).card : ℝ) * ((N : ℝ) / ((1 + α) ^ j) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (N : ℝ) * (((primeInterval α j).card : ℝ) / (1 + α) ^ j) ^ 2 := by
          rw [Finset.card_product, Nat.cast_mul]; ring
  have hstep3 : ∑ j ∈ Finset.Icc j₀ j₁,
      (N : ℝ) * (((primeInterval α j).card : ℝ) / (1 + α) ^ j) ^ 2 ≤
      64 * (N : ℝ) * ∑ j ∈ Finset.Icc j₀ j₁, (1 : ℝ) / (j : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj' => ?_)
    have hjj₀ : j₀ ≤ j := (Finset.mem_Icc.mp hj').1
    have hbj := bsz_pj_bound hBT hα0 hα1 hj₀ hjj₀ hD₀
    have hnonneg : 0 ≤ ((primeInterval α j).card : ℝ) / (1 + α) ^ j := by positivity
    have hsq : (((primeInterval α j).card : ℝ) / (1 + α) ^ j) ^ 2 ≤ (8 / (j : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hnonneg hbj 2
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    calc (N : ℝ) * (((primeInterval α j).card : ℝ) / (1 + α) ^ j) ^ 2
        ≤ (N : ℝ) * (8 / (j : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq hN
      _ = 64 * (N : ℝ) * (1 / (j : ℝ) ^ 2) := by ring
  -- Bound 1 / j₀ ≤ α
  have hj₀_ge : 1 / α ≤ (j₀ : ℝ) := by
    have hα_inv : (2 : ℝ) ≤ α⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hα0]; linarith
    have hD₀_ge_16 : (16 : ℝ) ≤ (1 + α) ^ j₀ := by nlinarith
    have hlogD₀ : 1 ≤ Real.log ((1 + α) ^ j₀) := by
      have he : Real.exp 1 ≤ (16 : ℝ) := by
        have := Real.exp_one_lt_d9
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log ((1 + α) ^ j₀) := Real.log_le_log (Real.exp_pos 1) (le_trans he hD₀_ge_16)
    have hlog1α : Real.log (1 + α) ≤ α := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + α)
      linarith
    rw [Real.log_pow] at hlogD₀
    have : 1 ≤ (j₀ : ℝ) * α := by nlinarith [show (0 : ℝ) ≤ (j₀ : ℝ) by positivity]
    rwa [div_le_iff₀ hα0]
  have hinv_j₀ : (1 : ℝ) / (j₀ : ℝ) ≤ α := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (j₀ : ℝ))]
    rw [div_le_iff₀ hα0] at hj₀_ge
    linarith
  calc ((setS N α j₀ j₁ \ (Finset.Icc j₀ j₁).biUnion (setSj N α j₀)).card : ℝ)
      ≤ ∑ j ∈ Finset.Icc j₀ j₁,
          ∑ pp ∈ primeInterval α j ×ˢ primeInterval α j,
            (((Finset.Icc 1 N).filter (fun n => pp.1 * pp.2 ∣ n)).card : ℝ) := hstep1
    _ ≤ ∑ j ∈ Finset.Icc j₀ j₁, (N : ℝ) * (((primeInterval α j).card : ℝ) / (1 + α) ^ j) ^ 2 :=
        Finset.sum_le_sum hstep2
    _ ≤ 64 * (N : ℝ) * ∑ j ∈ Finset.Icc j₀ j₁, (1 : ℝ) / (j : ℝ) ^ 2 := hstep3
    _ ≤ 64 * (N : ℝ) * (2 / (j₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_le hj₀) (by positivity)
    _ = 128 * (1 / (j₀ : ℝ)) * (N : ℝ) := by ring
    _ ≤ 128 * α * (N : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-! ## §7. Injectivity of `P_j × Q_j → S_j` and Error Term 3 (`S_j \ (P_j Q_j)`) -/

/-- Cleaner version with explicit `j₀ ≤ j` hypothesis. -/
lemma prodPQ_subset_setSj {N : ℕ} {α : ℝ} (hα : 0 < α) {j₀ j : ℕ} (hjj₀ : j₀ ≤ j) :
    prodPQ N α j₀ j ⊆ setSj N α j₀ j := by
  intro n hn
  rw [prodPQ, Finset.mem_image] at hn
  rcases hn with ⟨⟨p, m⟩, hpm, rfl⟩
  rw [Finset.mem_product] at hpm
  have hp_info := (mem_primeInterval_iff hα).mp hpm.1
  rw [setQj, Finset.mem_filter, Finset.mem_Icc] at hpm
  rw [setSj, Finset.mem_filter, Finset.mem_Icc]
  have hpm_le : p * m ≤ N := by
    have h1 : (p : ℝ) * (m : ℝ) ≤ (1 + α) ^ (j + 1) * ((N : ℝ) / (1 + α) ^ (j + 1)) := by
      have hm_le : (m : ℝ) ≤ (N : ℝ) / (1 + α) ^ (j + 1) :=
        le_trans (by exact_mod_cast hpm.2.1.2) (Nat.floor_le (by positivity))
      exact mul_le_mul hp_info.2.2 hm_le (Nat.cast_nonneg m) (by positivity)
    have h2 : (1 + α) ^ (j + 1) * ((N : ℝ) / (1 + α) ^ (j + 1)) = (N : ℝ) := by
      have hpos : (1 + α) ^ (j + 1) ≠ 0 := by positivity
      field_simp
    rw [h2] at h1
    exact_mod_cast h1
  refine ⟨⟨Nat.mul_pos hp_info.1.pos hpm.2.1.1, hpm_le⟩, ?_, ?_⟩
  · refine ⟨p, hpm.1, dvd_mul_right p m, ?_, ?_⟩
    · intro hsq
      rw [sq] at hsq
      have hdvd : p ∣ m := (mul_dvd_mul_iff_left hp_info.1.ne_zero).mp hsq
      exact hpm.2.2 j (Finset.mem_Icc.mpr ⟨hjj₀, le_rfl⟩) p hpm.1 hdvd
    · intro q hq hqpm
      have hq_pr := (mem_primeInterval_iff hα).mp hq |>.1
      rcases hq_pr.dvd_mul.mp hqpm with hqp | hqm
      · exact (Nat.prime_dvd_prime_iff_eq hq_pr hp_info.1).mp hqp
      · exact (hpm.2.2 j (Finset.mem_Icc.mpr ⟨hjj₀, le_rfl⟩) q hq hqm).elim
  · intro i hi q hq hqpm
    have hq_pr := (mem_primeInterval_iff hα).mp hq |>.1
    rw [Finset.mem_Ico] at hi
    rcases hq_pr.dvd_mul.mp hqpm with hqp | hqm
    · have hEq := (Nat.prime_dvd_prime_iff_eq hq_pr hp_info.1).mp hqp
      subst hEq
      exact Finset.disjoint_left.mp (primeInterval_disjoint hα (ne_of_lt hi.2)) hq hpm.1
    · exact hpm.2.2 i (Finset.mem_Icc.mpr ⟨hi.1, le_of_lt hi.2⟩) q hq hqm

lemma prodPQ_injOn {N : ℕ} {α : ℝ} (hα : 0 < α) {j₀ j : ℕ} (hjj₀ : j₀ ≤ j) :
    Set.InjOn (fun pm : ℕ × ℕ => pm.1 * pm.2) ↑(primeInterval α j ×ˢ setQj N α j₀ j) := by
  rintro ⟨p₁, m₁⟩ h1 ⟨p₂, m₂⟩ h2 heq
  rw [Finset.mem_coe, Finset.mem_product] at h1 h2
  have hp1_pr := (mem_primeInterval_iff hα).mp h1.1 |>.1
  have hp2_pr := (mem_primeInterval_iff hα).mp h2.1 |>.1
  have hdvd : p₁ ∣ p₂ * m₂ := ⟨m₁, heq.symm⟩
  rcases hp1_pr.dvd_mul.mp hdvd with hp12 | hp1m2
  · have hp_eq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp1_pr hp2_pr).mp hp12
    subst hp_eq
    have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left hp1_pr.pos heq
    exact Prod.ext rfl hm_eq
  · exfalso
    rw [setQj, Finset.mem_filter] at h2
    exact h2.2.2 j (Finset.mem_Icc.mpr ⟨hjj₀, le_rfl⟩) p₁ h1.1 hp1m2

lemma prodPQ_coprime {N : ℕ} {α : ℝ} (hα : 0 < α) {j₀ j p m : ℕ} (hjj₀ : j₀ ≤ j)
    (hp : p ∈ primeInterval α j) (hm : m ∈ setQj N α j₀ j) :
    Nat.Coprime p m := by
  have hp_pr := (mem_primeInterval_iff hα).mp hp |>.1
  rw [setQj, Finset.mem_filter] at hm
  exact hp_pr.coprime_iff_not_dvd.mpr (hm.2 j (Finset.mem_Icc.mpr ⟨hjj₀, le_rfl⟩) p hp)

lemma sum_card_PQ_le_N (N : ℕ) {α : ℝ} (hα : 0 < α) {j₀ j₁ : ℕ} :
    (∑ j ∈ Finset.Icc j₀ j₁, ((primeInterval α j).card : ℝ) * ((setQj N α j₀ j).card : ℝ)) ≤
      (N : ℝ) := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc j₀ j₁) : Set ℕ) (prodPQ N α j₀) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    exact Disjoint.mono (prodPQ_subset_setSj hα hi.1) (prodPQ_subset_setSj hα hj.1)
      (setSj_pairwiseDisjoint N α j₀ j₁ (Finset.mem_coe.mpr (Finset.mem_Icc.mpr hi))
        (Finset.mem_coe.mpr (Finset.mem_Icc.mpr hj)) hij)
  have hcard_eq : ∀ j ∈ Finset.Icc j₀ j₁,
      (prodPQ N α j₀ j).card = (primeInterval α j).card * (setQj N α j₀ j).card := by
    intro j hj
    rw [prodPQ, Finset.card_image_of_injOn (prodPQ_injOn hα (Finset.mem_Icc.mp hj).1),
      Finset.card_product]
  have hsub : (Finset.Icc j₀ j₁).biUnion (prodPQ N α j₀) ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [Finset.mem_biUnion] at hn
    rcases hn with ⟨j, hj, hnj⟩
    have hSj := prodPQ_subset_setSj hα (Finset.mem_Icc.mp hj).1 hnj
    exact (Finset.mem_filter.mp hSj).1
  have hnat : ∑ j ∈ Finset.Icc j₀ j₁, (primeInterval α j).card * (setQj N α j₀ j).card ≤ N := by
    calc ∑ j ∈ Finset.Icc j₀ j₁, (primeInterval α j).card * (setQj N α j₀ j).card
        = ∑ j ∈ Finset.Icc j₀ j₁, (prodPQ N α j₀ j).card :=
          Finset.sum_congr rfl (fun j hj => (hcard_eq j hj).symm)
      _ = ((Finset.Icc j₀ j₁).biUnion (prodPQ N α j₀)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
      _ = N := by simp
  exact_mod_cast hnat

/-- Elementary harmonic sum bound `∑_{j=j₀}^{j₁} 1/j ≤ log(j₁ / j₀) + 1` for `1 ≤ j₀ ≤ j₁`. -/
lemma sum_inv_le_log_add_one {j₀ j₁ : ℕ} (hj₀ : 1 ≤ j₀) (hj : j₀ ≤ j₁) :
    ∑ j ∈ Finset.Icc j₀ j₁, (1 : ℝ) / (j : ℝ) ≤ Real.log ((j₁ : ℝ) / (j₀ : ℝ)) + 1 := by
  induction j₁, hj using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hj₀_pos : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast (by omega : 0 < j₀)
    rw [div_self (ne_of_gt hj₀_pos), Real.log_one, zero_add]
    exact div_le_one_of_le₀ (by exact_mod_cast hj₀) (le_of_lt hj₀_pos)
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : j₀ ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hj₀_pos : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast (by omega : 0 < j₀)
    have hstep : 1 / ((k : ℝ) + 1) ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / ((k : ℝ) + 1) by positivity)
      rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt hk1_pos)] at h
      rw [Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hk_pos)]
      have h1 : 1 - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by field_simp; ring
      linarith
    have hlog_add : Real.log ((k : ℝ) / (j₀ : ℝ)) + Real.log (((k : ℝ) + 1) / (k : ℝ)) =
        Real.log (((k : ℝ) + 1) / (j₀ : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    push_cast
    linarith

/-- Harmonic sum bound in terms of `D₀ = (1 + α)^j₀` and `D₁ = (1 + α)^(j₁ + 1)`:
`∑_{j=j₀}^{j₁} 1/j ≤ log(log D₁ / log D₀) + 1`. -/
lemma sum_inv_le_log_ratio {α : ℝ} (hα : 0 < α) {j₀ j₁ : ℕ} (hj₀ : 1 ≤ j₀) (hj : j₀ ≤ j₁) :
    ∑ j ∈ Finset.Icc j₀ j₁, (1 : ℝ) / (j : ℝ) ≤
      Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1 := by
  have h1 := sum_inv_le_log_add_one hj₀ hj
  have hlog_pos : 0 < Real.log (1 + α) := Real.log_pos (by linarith)
  have hratio : Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀) =
      ((j₁ + 1 : ℕ) : ℝ) / (j₀ : ℝ) := by
    rw [Real.log_pow, Real.log_pow]
    field_simp
  rw [hratio]
  have hle : (j₁ : ℝ) / (j₀ : ℝ) ≤ ((j₁ + 1 : ℕ) : ℝ) / (j₀ : ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast; linarith
  have hpos : 0 < (j₁ : ℝ) / (j₀ : ℝ) := by
    have : 0 < j₁ := by omega
    have : 0 < j₀ := by omega
    positivity
  linarith [Real.log_le_log hpos hle]

/-- Error Term 3 (line 2167):
`∑_{j=j₀}^{j₁} |S_j \ (P_j Q_j)| ≤ 8 α N (log(log D₁ / log D₀) + 1) + D₁`. -/
theorem error_term_3 (hBT : Prop_BrunTitchmarsh)
    (N : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    {j₀ j₁ : ℕ} (hj₀ : 1 ≤ j₀) (hj : j₀ ≤ j₁)
    (hD₀ : 4 * α⁻¹ ^ 2 ≤ (1 + α) ^ j₀) :
    (∑ j ∈ Finset.Icc j₀ j₁, ((setSj N α j₀ j \ prodPQ N α j₀ j).card : ℝ)) ≤
      8 * α * (N : ℝ) * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1) +
        (1 + α) ^ (j₁ + 1) := by
  have hper_j : ∀ j ∈ Finset.Icc j₀ j₁,
      ((setSj N α j₀ j \ prodPQ N α j₀ j).card : ℝ) ≤
        ((primeInterval α j).card : ℝ) * (α * (N : ℝ) / (1 + α) ^ j + 1) := by
    intro j hj'
    have hjj₀ : j₀ ≤ j := (Finset.mem_Icc.mp hj').1
    set Uj : ℕ := Nat.floor ((N : ℝ) / (1 + α) ^ j)
    have hsub : setSj N α j₀ j \ prodPQ N α j₀ j ⊆
        (primeInterval α j ×ˢ Finset.Ioc (Mj N α j) Uj).image (fun pm => pm.1 * pm.2) := by
      intro n hn
      rw [Finset.mem_sdiff] at hn
      rcases hn with ⟨hnSj, hnNot⟩
      rw [setSj, Finset.mem_filter, Finset.mem_Icc] at hnSj
      rcases hnSj.2.1 with ⟨p, hp, ⟨m, rfl⟩, hnsq, huniq⟩
      have hp_info := (mem_primeInterval_iff hα0).mp hp
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have : m = 0 := by omega
        subst this; simp at hnSj
      have hm_not_div : ∀ i ∈ Finset.Icc j₀ j, ∀ q ∈ primeInterval α i, ¬ q ∣ m := by
        intro i hi q hq hqm
        rw [Finset.mem_Icc] at hi
        by_cases hij : i = j
        · subst hij
          have hqpm : q ∣ p * m := dvd_mul_of_dvd_right hqm p
          have hqp : q = p := huniq q hq hqpm
          subst hqp
          exact hnsq (by rw [sq]; exact mul_dvd_mul_left q hqm)
        · exact hnSj.2.2 i (Finset.mem_Ico.mpr ⟨hi.1, lt_of_le_of_ne hi.2 hij⟩) q hq
            (dvd_mul_of_dvd_right hqm p)
      have hm_gt : Mj N α j < m := by
        by_contra hle
        push Not at hle
        have hmQ : m ∈ setQj N α j₀ j :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hle⟩, hm_not_div⟩
        exact hnNot (Finset.mem_image.mpr ⟨(p, m), Finset.mem_product.mpr ⟨hp, hmQ⟩, rfl⟩)
      have hm_le : m ≤ Uj := by
        refine (Nat.le_floor_iff (by positivity)).mpr ?_
        rw [le_div_iff₀ (by positivity)]
        have hpm : (p : ℝ) * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnSj.1.2
        have h1 : (m : ℝ) * (1 + α) ^ j ≤ (p : ℝ) * (m : ℝ) := by
          nlinarith [hp_info.2.1, Nat.cast_nonneg (α := ℝ) m]
        linarith
      exact Finset.mem_image.mpr ⟨(p, m),
        Finset.mem_product.mpr ⟨hp, Finset.mem_Ioc.mpr ⟨hm_gt, hm_le⟩⟩, rfl⟩
    have hcard_nat : (setSj N α j₀ j \ prodPQ N α j₀ j).card ≤
        (primeInterval α j).card * (Uj - Mj N α j) := by
      calc (setSj N α j₀ j \ prodPQ N α j₀ j).card
          ≤ ((primeInterval α j ×ˢ Finset.Ioc (Mj N α j) Uj).image (fun pm => pm.1 * pm.2)).card :=
            Finset.card_le_card hsub
        _ ≤ (primeInterval α j ×ˢ Finset.Ioc (Mj N α j) Uj).card := Finset.card_image_le
        _ = (primeInterval α j).card * (Uj - Mj N α j) := by
            rw [Finset.card_product, Nat.card_Ioc]
    have hdiff_le : ((Uj - Mj N α j : ℕ) : ℝ) ≤ α * (N : ℝ) / (1 + α) ^ j + 1 := by
      by_cases hUM : Mj N α j ≤ Uj
      · rw [Nat.cast_sub hUM]
        have hU : (Uj : ℝ) ≤ (N : ℝ) / (1 + α) ^ j := Nat.floor_le (by positivity)
        have hM : (N : ℝ) / (1 + α) ^ (j + 1) - 1 < (Mj N α j : ℝ) := by
          simp only [Mj]
          have := Nat.lt_floor_add_one ((N : ℝ) / (1 + α) ^ (j + 1))
          linarith
        have hgap : (N : ℝ) / (1 + α) ^ j - (N : ℝ) / (1 + α) ^ (j + 1) ≤
            α * (N : ℝ) / (1 + α) ^ j := by
          have hpos : (0 : ℝ) < (1 + α) ^ j := by positivity
          have hpos1 : (0 : ℝ) < 1 + α := by linarith
          have heq : (N : ℝ) / (1 + α) ^ j - (N : ℝ) / (1 + α) ^ (j + 1) =
              (α / (1 + α)) * ((N : ℝ) / (1 + α) ^ j) := by
            rw [pow_succ]; field_simp; ring
          rw [heq]
          have hαle : α / (1 + α) ≤ α := div_le_self (le_of_lt hα0) (by linarith)
          have hNpow : 0 ≤ (N : ℝ) / (1 + α) ^ j := by positivity
          rw [show α * (N : ℝ) / (1 + α) ^ j = α * ((N : ℝ) / (1 + α) ^ j) by ring]
          exact mul_le_mul_of_nonneg_right hαle hNpow
        linarith
      · have h0 : Uj - Mj N α j = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hUM)
        rw [h0, Nat.cast_zero]
        positivity
    calc ((setSj N α j₀ j \ prodPQ N α j₀ j).card : ℝ)
        ≤ ((primeInterval α j).card * (Uj - Mj N α j) : ℕ) := by exact_mod_cast hcard_nat
      _ = ((primeInterval α j).card : ℝ) * ((Uj - Mj N α j : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((primeInterval α j).card : ℝ) * (α * (N : ℝ) / (1 + α) ^ j + 1) :=
          mul_le_mul_of_nonneg_left hdiff_le (Nat.cast_nonneg _)
  calc ∑ j ∈ Finset.Icc j₀ j₁, ((setSj N α j₀ j \ prodPQ N α j₀ j).card : ℝ)
      ≤ ∑ j ∈ Finset.Icc j₀ j₁, ((primeInterval α j).card : ℝ) * (α * (N : ℝ) / (1 + α) ^ j + 1) :=
        Finset.sum_le_sum hper_j
    _ = ∑ j ∈ Finset.Icc j₀ j₁,
          (α * (N : ℝ) * (((primeInterval α j).card : ℝ) / (1 + α) ^ j) +
            ((primeInterval α j).card : ℝ)) := by
        refine Finset.sum_congr rfl (fun j _ => by ring)
    _ = α * (N : ℝ) * (∑ j ∈ Finset.Icc j₀ j₁, ((primeInterval α j).card : ℝ) / (1 + α) ^ j) +
          ∑ j ∈ Finset.Icc j₀ j₁, ((primeInterval α j).card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ α * (N : ℝ) * (∑ j ∈ Finset.Icc j₀ j₁, 8 / (j : ℝ)) + (1 + α) ^ (j₁ + 1) := by
        have h1 : ∑ j ∈ Finset.Icc j₀ j₁, ((primeInterval α j).card : ℝ) / (1 + α) ^ j ≤
            ∑ j ∈ Finset.Icc j₀ j₁, 8 / (j : ℝ) :=
          Finset.sum_le_sum (fun j hj' => bsz_pj_bound hBT hα0 hα1 hj₀ (Finset.mem_Icc.mp hj').1 hD₀)
        have h2 := sum_card_primeInterval_le hα0 hj
        nlinarith [show 0 ≤ α * (N : ℝ) by positivity]
    _ = 8 * α * (N : ℝ) * (∑ j ∈ Finset.Icc j₀ j₁, (1 : ℝ) / (j : ℝ)) + (1 + α) ^ (j₁ + 1) := by
        have : ∑ j ∈ Finset.Icc j₀ j₁, (8 : ℝ) / (j : ℝ) =
            8 * ∑ j ∈ Finset.Icc j₀ j₁, (1 : ℝ) / (j : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [this]; ring
    _ ≤ 8 * α * (N : ℝ) * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1) +
          (1 + α) ^ (j₁ + 1) := by
        have hharm := sum_inv_le_log_ratio hα0 hj₀ hj
        nlinarith [show 0 ≤ 8 * α * (N : ℝ) by positivity]

/-! ## §8. Bilinear Decomposition and Cauchy–Schwarz Splitting -/

/-- Exact decomposition of `∑_{n=1}^N h(n) F(n)` into the bilinear sum over `P_j × Q_j`
plus the three covering error cardinalities (line 2172). -/
lemma bilinear_covering_decomp {N : ℕ} {α : ℝ} (hα : 0 < α) {j₀ j₁ : ℕ}
    (h : ℕ → ℂ) (hh_mul : ∀ a b : ℕ, Nat.Coprime a b → h (a * b) = h a * h b)
    (hh_bd : ∀ n, ‖h n‖ ≤ 1) (F : ℕ → ℂ) (hF_bd : ∀ n, ‖F n‖ ≤ 1) :
    ‖∑ n ∈ Finset.Icc 1 N, h n * F n‖ ≤
      (∑ j ∈ Finset.Icc j₀ j₁,
        ‖∑ m ∈ setQj N α j₀ j, h m * ∑ p ∈ primeInterval α j, h p * F (p * m)‖) +
      (((Finset.Icc 1 N) \ setS N α j₀ j₁).card : ℝ) +
      ((setS N α j₀ j₁ \ (Finset.Icc j₀ j₁).biUnion (setSj N α j₀)).card : ℝ) +
      ∑ j ∈ Finset.Icc j₀ j₁, ((setSj N α j₀ j \ prodPQ N α j₀ j).card : ℝ) := by
  set U := (Finset.Icc j₀ j₁).biUnion (setSj N α j₀)
  set V := (Finset.Icc j₀ j₁).biUnion (prodPQ N α j₀)
  have hS_sub : setS N α j₀ j₁ ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hU_sub : U ⊆ setS N α j₀ j₁ := by
    intro n hn
    rw [Finset.mem_biUnion] at hn
    rcases hn with ⟨j, hj, hnj⟩
    rw [setSj, Finset.mem_filter] at hnj
    rcases hnj.2.1 with ⟨p, hp, hdiv, _⟩
    rw [setS, Finset.mem_filter]
    refine ⟨hnj.1, p, ?_, hdiv⟩
    rw [Finset.mem_Icc] at hj
    have hle : j₀ ≤ j₁ := le_trans hj.1 hj.2
    rw [primeUnion_eq_biUnion hα hle]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr hj, hp⟩
  have hV_sub : V ⊆ U := by
    intro n hn
    rw [Finset.mem_biUnion] at hn ⊢
    rcases hn with ⟨j, hj, hnj⟩
    exact ⟨j, hj, prodPQ_subset_setSj hα (Finset.mem_Icc.mp hj).1 hnj⟩
  have hnorm_le_card : ∀ A : Finset ℕ, ‖∑ n ∈ A, h n * F n‖ ≤ (A.card : ℝ) := by
    intro A
    calc ‖∑ n ∈ A, h n * F n‖
        ≤ ∑ n ∈ A, ‖h n * F n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ A, (1 : ℝ) := Finset.sum_le_sum (fun n _ => by
            rw [norm_mul]; exact le_trans (mul_le_mul (hh_bd n) (hF_bd n) (norm_nonneg _) zero_le_one) (by norm_num))
      _ = (A.card : ℝ) := by simp
  -- Split Icc 1 N = (Icc 1 N \ S) ⊔ (S \ U) ⊔ (U \ V) ⊔ V
  have hsum1 : ∑ n ∈ Finset.Icc 1 N, h n * F n =
      (∑ n ∈ Finset.Icc 1 N \ setS N α j₀ j₁, h n * F n) +
      (∑ n ∈ setS N α j₀ j₁ \ U, h n * F n) +
      (∑ n ∈ U \ V, h n * F n) +
      (∑ n ∈ V, h n * F n) := by
    have e1 := (Finset.sum_sdiff hS_sub (f := fun n => h n * F n)).symm
    have e2 := (Finset.sum_sdiff hU_sub (f := fun n => h n * F n)).symm
    have e3 := (Finset.sum_sdiff hV_sub (f := fun n => h n * F n)).symm
    rw [e1, e2, e3]; ring
  -- Bound |U \ V| ≤ ∑ |S_j \ P_j Q_j|
  have hUV_sub : U \ V ⊆ (Finset.Icc j₀ j₁).biUnion (fun j => setSj N α j₀ j \ prodPQ N α j₀ j) := by
    intro n hn
    rw [Finset.mem_sdiff] at hn
    rw [Finset.mem_biUnion] at hn ⊢
    rcases hn.1 with ⟨j, hj, hnj⟩
    refine ⟨j, hj, Finset.mem_sdiff.mpr ⟨hnj, fun h => hn.2 (Finset.mem_biUnion.mpr ⟨j, hj, h⟩)⟩⟩
  have hUV_card : ((U \ V).card : ℝ) ≤
      ∑ j ∈ Finset.Icc j₀ j₁, ((setSj N α j₀ j \ prodPQ N α j₀ j).card : ℝ) := by
    have hnat : (U \ V).card ≤ ∑ j ∈ Finset.Icc j₀ j₁, (setSj N α j₀ j \ prodPQ N α j₀ j).card :=
      le_trans (Finset.card_le_card hUV_sub) Finset.card_biUnion_le
    exact_mod_cast hnat
  -- Rewrite ∑_{n ∈ V} h n * F n as ∑_j ∑_{m ∈ Q_j} h m * ∑_{p ∈ P_j} h p * F (p * m)
  have hdisj_V : Set.PairwiseDisjoint (↑(Finset.Icc j₀ j₁) : Set ℕ) (prodPQ N α j₀) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    exact Disjoint.mono (prodPQ_subset_setSj hα hi.1) (prodPQ_subset_setSj hα hj.1)
      (setSj_pairwiseDisjoint N α j₀ j₁ (Finset.mem_coe.mpr (Finset.mem_Icc.mpr hi))
        (Finset.mem_coe.mpr (Finset.mem_Icc.mpr hj)) hij)
  have hV_eq : ∑ n ∈ V, h n * F n =
      ∑ j ∈ Finset.Icc j₀ j₁,
        ∑ m ∈ setQj N α j₀ j, h m * ∑ p ∈ primeInterval α j, h p * F (p * m) := by
    rw [Finset.sum_biUnion hdisj_V]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjj₀ : j₀ ≤ j := (Finset.mem_Icc.mp hj).1
    rw [prodPQ, Finset.sum_image (prodPQ_injOn hα hjj₀), Finset.sum_product_right]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hcop := prodPQ_coprime hα hjj₀ hp hm
    rw [hh_mul p m hcop]; ring
  rw [hsum1, hV_eq]
  have ht1 := norm_add_le
    ((∑ n ∈ Finset.Icc 1 N \ setS N α j₀ j₁, h n * F n) +
      (∑ n ∈ setS N α j₀ j₁ \ U, h n * F n) +
      (∑ n ∈ U \ V, h n * F n))
    (∑ j ∈ Finset.Icc j₀ j₁, ∑ m ∈ setQj N α j₀ j, h m * ∑ p ∈ primeInterval α j, h p * F (p * m))
  have ht2 := norm_add_le
    ((∑ n ∈ Finset.Icc 1 N \ setS N α j₀ j₁, h n * F n) +
      (∑ n ∈ setS N α j₀ j₁ \ U, h n * F n))
    (∑ n ∈ U \ V, h n * F n)
  have ht3 := norm_add_le
    (∑ n ∈ Finset.Icc 1 N \ setS N α j₀ j₁, h n * F n)
    (∑ n ∈ setS N α j₀ j₁ \ U, h n * F n)
  have htV : ‖∑ j ∈ Finset.Icc j₀ j₁,
      ∑ m ∈ setQj N α j₀ j, h m * ∑ p ∈ primeInterval α j, h p * F (p * m)‖ ≤
      ∑ j ∈ Finset.Icc j₀ j₁,
        ‖∑ m ∈ setQj N α j₀ j, h m * ∑ p ∈ primeInterval α j, h p * F (p * m)‖ :=
    norm_sum_le _ _
  linarith [hnorm_le_card (Finset.Icc 1 N \ setS N α j₀ j₁),
    hnorm_le_card (setS N α j₀ j₁ \ U), hnorm_le_card (U \ V), hUV_card]

/-- Cauchy–Schwarz over `m ∈ Q_j`, extending to `m ∈ [1, M_j]`, and expanding the square
(line 2176). -/
lemma cauchy_schwarz_block {N : ℕ} {α : ℝ} {j₀ j : ℕ}
    (h : ℕ → ℂ) (hh_bd : ∀ n, ‖h n‖ ≤ 1) (F : ℕ → ℂ) (hF_bd : ∀ n, ‖F n‖ ≤ 1)
    {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : ∀ p₁ ∈ primeInterval α j, ∀ p₂ ∈ primeInterval α j, p₁ < p₂ →
      ‖∑ m ∈ Finset.Icc 1 (Mj N α j), F (p₁ * m) * starRingEnd ℂ (F (p₂ * m))‖ ≤
        τ * (Mj N α j : ℝ)) :
    ‖∑ m ∈ setQj N α j₀ j, h m * ∑ p ∈ primeInterval α j, h p * F (p * m)‖ ≤
      Real.sqrt ((setQj N α j₀ j).card : ℝ) *
        Real.sqrt (((primeInterval α j).card : ℝ) * (Mj N α j : ℝ)) +
      Real.sqrt ((setQj N α j₀ j).card : ℝ) *
        ((primeInterval α j).card : ℝ) * Real.sqrt (τ * (Mj N α j : ℝ)) := by
  set Q := setQj N α j₀ j
  set P := primeInterval α j
  set M := Mj N α j
  -- Step 1: Cauchy–Schwarz over m ∈ Q
  have hCS : ‖∑ m ∈ Q, h m * ∑ p ∈ P, h p * F (p * m)‖ ^ 2 ≤
      (Q.card : ℝ) * ∑ m ∈ Q, ‖∑ p ∈ P, h p * F (p * m)‖ ^ 2 := by
    have h1 : ‖∑ m ∈ Q, h m * ∑ p ∈ P, h p * F (p * m)‖ ≤
        ∑ m ∈ Q, (1 : ℝ) * ‖∑ p ∈ P, h p * F (p * m)‖ := by
      calc ‖∑ m ∈ Q, h m * ∑ p ∈ P, h p * F (p * m)‖
          ≤ ∑ m ∈ Q, ‖h m * ∑ p ∈ P, h p * F (p * m)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Q, 1 * ‖∑ p ∈ P, h p * F (p * m)‖ :=
            Finset.sum_le_sum (fun m _ => by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hh_bd m) (norm_nonneg _))
    have h2 : (∑ m ∈ Q, (1 : ℝ) * ‖∑ p ∈ P, h p * F (p * m)‖) ^ 2 ≤
        (∑ _m ∈ Q, (1 : ℝ) ^ 2) * (∑ m ∈ Q, ‖∑ p ∈ P, h p * F (p * m)‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Q (fun _ => (1 : ℝ)) (fun m => ‖∑ p ∈ P, h p * F (p * m)‖)
    have h1s : ∑ _m ∈ Q, (1 : ℝ) ^ 2 = (Q.card : ℝ) := by simp
    rw [h1s] at h2
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2
  -- Step 2: Extend Q ⊆ Icc 1 M and expand the square
  have hQ_sub : Q ⊆ Finset.Icc 1 M := Finset.filter_subset _ _
  have hext : ∑ m ∈ Q, ‖∑ p ∈ P, h p * F (p * m)‖ ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 M, ‖∑ p ∈ P, h p * F (p * m)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hQ_sub (fun _ _ _ => sq_nonneg _)
  have hexpand : ∑ m ∈ Finset.Icc 1 M, ‖∑ p ∈ P, h p * F (p * m)‖ ^ 2 ≤
      (P.card : ℝ) * (M : ℝ) + (P.card : ℝ) ^ 2 * (τ * (M : ℝ)) := by
    have hCeq : ((∑ m ∈ Finset.Icc 1 M, ‖∑ p ∈ P, h p * F (p * m)‖ ^ 2 : ℝ) : ℂ) =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P,
          h p₁ * starRingEnd ℂ (h p₂) *
            ∑ m ∈ Finset.Icc 1 M, F (p₁ * m) * starRingEnd ℂ (F (p₂ * m)) := by
      rw [Complex.ofReal_sum]
      have hsq : ∀ m : ℕ, ((‖∑ p ∈ P, h p * F (p * m)‖ ^ 2 : ℝ) : ℂ) =
          (∑ p₁ ∈ P, h p₁ * F (p₁ * m)) * starRingEnd ℂ (∑ p₂ ∈ P, h p₂ * F (p₂ * m)) := by
        intro m
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hsq, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p₂ _ => ?_)
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [map_mul]; ring
    have hre : ∑ m ∈ Finset.Icc 1 M, ‖∑ p ∈ P, h p * F (p * m)‖ ^ 2 ≤
        ∑ p₁ ∈ P, ∑ p₂ ∈ P,
          ‖∑ m ∈ Finset.Icc 1 M, F (p₁ * m) * starRingEnd ℂ (F (p₂ * m))‖ := by
      have hnn : 0 ≤ ∑ m ∈ Finset.Icc 1 M, ‖∑ p ∈ P, h p * F (p * m)‖ ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      calc ∑ m ∈ Finset.Icc 1 M, ‖∑ p ∈ P, h p * F (p * m)‖ ^ 2
          = ‖((∑ m ∈ Finset.Icc 1 M, ‖∑ p ∈ P, h p * F (p * m)‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnn]
        _ = ‖∑ p₁ ∈ P, ∑ p₂ ∈ P,
              h p₁ * starRingEnd ℂ (h p₂) *
                ∑ m ∈ Finset.Icc 1 M, F (p₁ * m) * starRingEnd ℂ (F (p₂ * m))‖ := by
            rw [hCeq]
        _ ≤ ∑ p₁ ∈ P, ‖∑ p₂ ∈ P,
              h p₁ * starRingEnd ℂ (h p₂) *
                ∑ m ∈ Finset.Icc 1 M, F (p₁ * m) * starRingEnd ℂ (F (p₂ * m))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ p₁ ∈ P, ∑ p₂ ∈ P,
              ‖h p₁ * starRingEnd ℂ (h p₂) *
                ∑ m ∈ Finset.Icc 1 M, F (p₁ * m) * starRingEnd ℂ (F (p₂ * m))‖ :=
            Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ p₁ ∈ P, ∑ p₂ ∈ P,
              ‖∑ m ∈ Finset.Icc 1 M, F (p₁ * m) * starRingEnd ℂ (F (p₂ * m))‖ := by
            refine Finset.sum_le_sum (fun p₁ _ => Finset.sum_le_sum (fun p₂ _ => ?_))
            rw [norm_mul, norm_mul, Complex.norm_conj]
            have h12 : ‖h p₁‖ * ‖h p₂‖ ≤ 1 := le_trans (mul_le_mul (hh_bd p₁) (hh_bd p₂) (norm_nonneg _) zero_le_one) (by norm_num)
            exact mul_le_of_le_one_left (norm_nonneg _) h12
    -- Bound each (p₁, p₂) term: M if p₁ = p₂, τ * M if p₁ ≠ p₂
    have hpair : ∀ p₁ ∈ P, ∀ p₂ ∈ P,
        ‖∑ m ∈ Finset.Icc 1 M, F (p₁ * m) * starRingEnd ℂ (F (p₂ * m))‖ ≤
          (if p₁ = p₂ then (M : ℝ) else τ * (M : ℝ)) := by
      intro p₁ hp₁ p₂ hp₂
      by_cases heq : p₁ = p₂
      · simp only [heq, ↓reduceIte]
        calc ‖∑ m ∈ Finset.Icc 1 M, F (p₂ * m) * starRingEnd ℂ (F (p₂ * m))‖
            ≤ ∑ m ∈ Finset.Icc 1 M, ‖F (p₂ * m) * starRingEnd ℂ (F (p₂ * m))‖ := norm_sum_le _ _
          _ ≤ ∑ _m ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_le_sum (fun m _ => by
                rw [norm_mul, Complex.norm_conj]
                exact le_trans (mul_le_mul (hF_bd _) (hF_bd _) (norm_nonneg _) zero_le_one) (by norm_num))
          _ = (M : ℝ) := by simp
      · simp only [heq, ↓reduceIte]
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · exact hτ p₁ hp₁ p₂ hp₂ hlt
        · have hconj : ∑ m ∈ Finset.Icc 1 M, F (p₁ * m) * starRingEnd ℂ (F (p₂ * m)) =
              starRingEnd ℂ (∑ m ∈ Finset.Icc 1 M, F (p₂ * m) * starRingEnd ℂ (F (p₁ * m))) := by
            rw [map_sum]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
          rw [hconj, Complex.norm_conj]
          exact hτ p₂ hp₂ p₁ hp₁ hgt
    calc ∑ m ∈ Finset.Icc 1 M, ‖∑ p ∈ P, h p * F (p * m)‖ ^ 2
        ≤ ∑ p₁ ∈ P, ∑ p₂ ∈ P, (if p₁ = p₂ then (M : ℝ) else τ * (M : ℝ)) :=
          le_trans hre (Finset.sum_le_sum (fun p₁ hp₁ => Finset.sum_le_sum (fun p₂ hp₂ => hpair p₁ hp₁ p₂ hp₂)))
      _ ≤ ∑ p₁ ∈ P, ∑ p₂ ∈ P, ((if p₁ = p₂ then (M : ℝ) else 0) + τ * (M : ℝ)) := by
          refine Finset.sum_le_sum (fun p₁ _ => Finset.sum_le_sum (fun p₂ _ => ?_))
          split_ifs
          · linarith [show 0 ≤ τ * (M : ℝ) by positivity]
          · linarith
      _ = (P.card : ℝ) * (M : ℝ) + (P.card : ℝ) ^ 2 * (τ * (M : ℝ)) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
          have h1 : ∑ p₁ ∈ P, (if p₁ ∈ P then (M : ℝ) else 0) = (P.card : ℝ) * (M : ℝ) := by
            rw [Finset.sum_congr rfl (fun p₁ hp₁ => show (if p₁ ∈ P then (M : ℝ) else 0) = (M : ℝ) by simp [hp₁])]
            simp
          have h2 : ∑ _p₁ ∈ P, ∑ _p₂ ∈ P, τ * (M : ℝ) = (P.card : ℝ) ^ 2 * (τ * (M : ℝ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
          rw [h1, h2]
  -- Step 3: Take square roots and use √(A + B) ≤ √A + √B
  have hsq_bound : ‖∑ m ∈ Q, h m * ∑ p ∈ P, h p * F (p * m)‖ ^ 2 ≤
      (Q.card : ℝ) * ((P.card : ℝ) * (M : ℝ) + (P.card : ℝ) ^ 2 * (τ * (M : ℝ))) :=
    le_trans hCS (mul_le_mul_of_nonneg_left (le_trans hext hexpand) (Nat.cast_nonneg _))
  have hroot := Real.le_sqrt_of_sq_le hsq_bound
  have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    intro a b ha hb
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  have hA : 0 ≤ (P.card : ℝ) * (M : ℝ) := by positivity
  have hB : 0 ≤ (P.card : ℝ) ^ 2 * (τ * (M : ℝ)) := by positivity
  calc ‖∑ m ∈ Q, h m * ∑ p ∈ P, h p * F (p * m)‖
      ≤ Real.sqrt ((Q.card : ℝ) * ((P.card : ℝ) * (M : ℝ) + (P.card : ℝ) ^ 2 * (τ * (M : ℝ)))) := hroot
    _ = Real.sqrt (Q.card : ℝ) * Real.sqrt ((P.card : ℝ) * (M : ℝ) + (P.card : ℝ) ^ 2 * (τ * (M : ℝ))) :=
        Real.sqrt_mul (Nat.cast_nonneg _) _
    _ ≤ Real.sqrt (Q.card : ℝ) *
          (Real.sqrt ((P.card : ℝ) * (M : ℝ)) + Real.sqrt ((P.card : ℝ) ^ 2 * (τ * (M : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hsqrt_add _ _ hA hB) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Q.card : ℝ) * Real.sqrt ((P.card : ℝ) * (M : ℝ)) +
          Real.sqrt (Q.card : ℝ) * (P.card : ℝ) * Real.sqrt (τ * (M : ℝ)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]; ring

/-! ## §9. Error Term 4 (Diagonal) and Error Term 5 (Off-Diagonal) -/

/-- Exact geometric series bound:
`∑_{j=j₀}^{j₁} (1 + α)^(-(j + 1)) ≤ 1 / (α * (1 + α)^j₀)`. -/
lemma sum_geom_inv_le {α : ℝ} (hα : 0 < α) (j₀ j₁ : ℕ) :
    ∑ j ∈ Finset.Icc j₀ j₁, (1 : ℝ) / (1 + α) ^ (j + 1) ≤ 1 / (α * (1 + α) ^ j₀) := by
  have h1α : (0 : ℝ) < 1 + α := by linarith
  have htel : ∀ j : ℕ, (1 : ℝ) / (1 + α) ^ (j + 1) =
      (1 / α) * (1 / (1 + α) ^ j - 1 / (1 + α) ^ (j + 1)) := by
    intro j
    rw [pow_succ]
    field_simp; ring
  rw [Finset.sum_congr rfl (fun j _ => htel j), ← Finset.mul_sum]
  by_cases hle : j₀ ≤ j₁
  · have hsum : ∑ j ∈ Finset.Icc j₀ j₁, (1 / (1 + α) ^ j - 1 / (1 + α) ^ (j + 1)) =
        1 / (1 + α) ^ j₀ - 1 / (1 + α) ^ (j₁ + 1) := by
      induction j₁, hle using Nat.le_induction with
      | base => simp only [Finset.Icc_self, Finset.sum_singleton]
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega : j₀ ≤ k + 1), ih]; ring
    rw [hsum]
    have hnonneg : (0 : ℝ) ≤ 1 / (1 + α) ^ (j₁ + 1) := by positivity
    have h1 : 1 / α * (1 / (1 + α) ^ j₀ - 1 / (1 + α) ^ (j₁ + 1)) ≤
        1 / α * (1 / (1 + α) ^ j₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc 1 / α * (1 / (1 + α) ^ j₀ - 1 / (1 + α) ^ (j₁ + 1))
        ≤ 1 / α * (1 / (1 + α) ^ j₀) := h1
      _ = 1 / (α * (1 + α) ^ j₀) := by ring
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty, mul_zero]
    positivity

/-- Error Term 4 (diagonal Cauchy–Schwarz bound, line 2180):
`∑_{j=j₀}^{j₁} |Q_j|^(1/2) (|P_j| M_j)^(1/2) ≤ N * (α D₀)^(-1/2)`. -/
theorem error_term_4 (N : ℕ) {α : ℝ} (hα : 0 < α) (j₀ j₁ : ℕ) :
    (∑ j ∈ Finset.Icc j₀ j₁,
      Real.sqrt ((setQj N α j₀ j).card : ℝ) *
        Real.sqrt (((primeInterval α j).card : ℝ) * (Mj N α j : ℝ))) ≤
      (N : ℝ) * (α * (1 + α) ^ j₀) ^ (-(1 / 2 : ℝ)) := by
  have h1 : ∑ j ∈ Finset.Icc j₀ j₁,
      Real.sqrt ((setQj N α j₀ j).card : ℝ) *
        Real.sqrt (((primeInterval α j).card : ℝ) * (Mj N α j : ℝ)) ≤
      ∑ j ∈ Finset.Icc j₀ j₁,
        Real.sqrt (((primeInterval α j).card : ℝ) * ((setQj N α j₀ j).card : ℝ)) *
          Real.sqrt ((N : ℝ) / (1 + α) ^ (j + 1)) := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hMj : (Mj N α j : ℝ) ≤ (N : ℝ) / (1 + α) ^ (j + 1) := Nat.floor_le (by positivity)
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
    have hle : Real.sqrt (Mj N α j : ℝ) ≤ Real.sqrt ((N : ℝ) / (1 + α) ^ (j + 1)) :=
      Real.sqrt_le_sqrt hMj
    have hnn : 0 ≤ Real.sqrt ((setQj N α j₀ j).card : ℝ) * Real.sqrt ((primeInterval α j).card : ℝ) :=
      by positivity
    nlinarith
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc j₀ j₁)
    (fun j => Real.sqrt (((primeInterval α j).card : ℝ) * ((setQj N α j₀ j).card : ℝ)))
    (fun j => Real.sqrt ((N : ℝ) / (1 + α) ^ (j + 1)))
  have hsq1 : ∑ j ∈ Finset.Icc j₀ j₁,
      Real.sqrt (((primeInterval α j).card : ℝ) * ((setQj N α j₀ j).card : ℝ)) ^ 2 ≤ (N : ℝ) := by
    have : ∀ j ∈ Finset.Icc j₀ j₁,
        Real.sqrt (((primeInterval α j).card : ℝ) * ((setQj N α j₀ j).card : ℝ)) ^ 2 =
          ((primeInterval α j).card : ℝ) * ((setQj N α j₀ j).card : ℝ) :=
      fun j _ => Real.sq_sqrt (by positivity)
    rw [Finset.sum_congr rfl this]
    exact sum_card_PQ_le_N N hα
  have hsq2 : ∑ j ∈ Finset.Icc j₀ j₁,
      Real.sqrt ((N : ℝ) / (1 + α) ^ (j + 1)) ^ 2 ≤ (N : ℝ) / (α * (1 + α) ^ j₀) := by
    have : ∀ j ∈ Finset.Icc j₀ j₁,
        Real.sqrt ((N : ℝ) / (1 + α) ^ (j + 1)) ^ 2 = (N : ℝ) * (1 / (1 + α) ^ (j + 1)) := by
      intro j _
      rw [Real.sq_sqrt (by positivity)]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    calc (N : ℝ) * ∑ j ∈ Finset.Icc j₀ j₁, (1 : ℝ) / (1 + α) ^ (j + 1)
        ≤ (N : ℝ) * (1 / (α * (1 + α) ^ j₀)) :=
          mul_le_mul_of_nonneg_left (sum_geom_inv_le hα j₀ j₁) (Nat.cast_nonneg _)
      _ = (N : ℝ) / (α * (1 + α) ^ j₀) := by ring
  have hsq_tot : (∑ j ∈ Finset.Icc j₀ j₁,
      Real.sqrt ((setQj N α j₀ j).card : ℝ) *
        Real.sqrt (((primeInterval α j).card : ℝ) * (Mj N α j : ℝ))) ^ 2 ≤
      (N : ℝ) ^ 2 / (α * (1 + α) ^ j₀) := by
    have hnn : 0 ≤ ∑ j ∈ Finset.Icc j₀ j₁,
        Real.sqrt ((setQj N α j₀ j).card : ℝ) *
          Real.sqrt (((primeInterval α j).card : ℝ) * (Mj N α j : ℝ)) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    calc _ ≤ (∑ j ∈ Finset.Icc j₀ j₁,
              Real.sqrt (((primeInterval α j).card : ℝ) * ((setQj N α j₀ j).card : ℝ)) *
                Real.sqrt ((N : ℝ) / (1 + α) ^ (j + 1))) ^ 2 := pow_le_pow_left₀ hnn h1 2
      _ ≤ (∑ j ∈ Finset.Icc j₀ j₁,
            Real.sqrt (((primeInterval α j).card : ℝ) * ((setQj N α j₀ j).card : ℝ)) ^ 2) *
          (∑ j ∈ Finset.Icc j₀ j₁, Real.sqrt ((N : ℝ) / (1 + α) ^ (j + 1)) ^ 2) := hCS
      _ ≤ (N : ℝ) * ((N : ℝ) / (α * (1 + α) ^ j₀)) :=
          mul_le_mul hsq1 hsq2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
      _ = (N : ℝ) ^ 2 / (α * (1 + α) ^ j₀) := by ring
  have hroot := Real.le_sqrt_of_sq_le hsq_tot
  have hDpos : 0 < α * (1 + α) ^ j₀ := by positivity
  calc _ ≤ Real.sqrt ((N : ℝ) ^ 2 / (α * (1 + α) ^ j₀)) := hroot
    _ = (N : ℝ) / Real.sqrt (α * (1 + α) ^ j₀) := by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    _ = (N : ℝ) * (α * (1 + α) ^ j₀) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hDpos), ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- Error Term 5 (off-diagonal Cauchy–Schwarz bound, line 2188):
`∑_{j=j₀}^{j₁} |Q_j|^(1/2) |P_j| (τ M_j)^(1/2) ≤ √8 * N * (τ * (log(log D₁ / log D₀) + 1))^(1/2)`. -/
theorem error_term_5 (hBT : Prop_BrunTitchmarsh)
    (N : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    {j₀ j₁ : ℕ} (hj₀ : 1 ≤ j₀) (hj : j₀ ≤ j₁)
    (hD₀ : 4 * α⁻¹ ^ 2 ≤ (1 + α) ^ j₀)
    {τ : ℝ} (hτ0 : 0 ≤ τ) :
    (∑ j ∈ Finset.Icc j₀ j₁,
      Real.sqrt ((setQj N α j₀ j).card : ℝ) *
        ((primeInterval α j).card : ℝ) * Real.sqrt (τ * (Mj N α j : ℝ))) ≤
      Real.sqrt 8 * (N : ℝ) *
        Real.sqrt (τ * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1)) := by
  have h1 : ∑ j ∈ Finset.Icc j₀ j₁,
      Real.sqrt ((setQj N α j₀ j).card : ℝ) *
        ((primeInterval α j).card : ℝ) * Real.sqrt (τ * (Mj N α j : ℝ)) ≤
      ∑ j ∈ Finset.Icc j₀ j₁,
        Real.sqrt (((primeInterval α j).card : ℝ) * ((setQj N α j₀ j).card : ℝ)) *
          Real.sqrt (τ * (N : ℝ) * (((primeInterval α j).card : ℝ) / (1 + α) ^ (j + 1))) := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hMj : (Mj N α j : ℝ) ≤ (N : ℝ) / (1 + α) ^ (j + 1) := Nat.floor_le (by positivity)
    have hP : (0 : ℝ) ≤ ((primeInterval α j).card : ℝ) := Nat.cast_nonneg _
    have hQ : (0 : ℝ) ≤ ((setQj N α j₀ j).card : ℝ) := Nat.cast_nonneg _
    have hstep : Real.sqrt (τ * (Mj N α j : ℝ)) ≤ Real.sqrt (τ * ((N : ℝ) / (1 + α) ^ (j + 1))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hMj hτ0)
    have hrhs : Real.sqrt (((primeInterval α j).card : ℝ) * ((setQj N α j₀ j).card : ℝ)) *
        Real.sqrt (τ * (N : ℝ) * (((primeInterval α j).card : ℝ) / (1 + α) ^ (j + 1))) =
        Real.sqrt ((setQj N α j₀ j).card : ℝ) * ((primeInterval α j).card : ℝ) *
          Real.sqrt (τ * ((N : ℝ) / (1 + α) ^ (j + 1))) := by
      rw [Real.sqrt_mul hP,
        show τ * (N : ℝ) * (((primeInterval α j).card : ℝ) / (1 + α) ^ (j + 1)) =
          ((primeInterval α j).card : ℝ) * (τ * ((N : ℝ) / (1 + α) ^ (j + 1))) by ring,
        Real.sqrt_mul hP]
      have hsqP : Real.sqrt ((primeInterval α j).card : ℝ) *
          Real.sqrt ((primeInterval α j).card : ℝ) = ((primeInterval α j).card : ℝ) :=
        Real.mul_self_sqrt hP
      calc Real.sqrt ((primeInterval α j).card : ℝ) * Real.sqrt ((setQj N α j₀ j).card : ℝ) *
            (Real.sqrt ((primeInterval α j).card : ℝ) * Real.sqrt (τ * ((N : ℝ) / (1 + α) ^ (j + 1))))
          = Real.sqrt ((setQj N α j₀ j).card : ℝ) *
              (Real.sqrt ((primeInterval α j).card : ℝ) * Real.sqrt ((primeInterval α j).card : ℝ)) *
              Real.sqrt (τ * ((N : ℝ) / (1 + α) ^ (j + 1))) := by ring
        _ = Real.sqrt ((setQj N α j₀ j).card : ℝ) * ((primeInterval α j).card : ℝ) *
              Real.sqrt (τ * ((N : ℝ) / (1 + α) ^ (j + 1))) := by rw [hsqP]
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left hstep (by positivity)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc j₀ j₁)
    (fun j => Real.sqrt (((primeInterval α j).card : ℝ) * ((setQj N α j₀ j).card : ℝ)))
    (fun j => Real.sqrt (τ * (N : ℝ) * (((primeInterval α j).card : ℝ) / (1 + α) ^ (j + 1))))
  have hsq1 : ∑ j ∈ Finset.Icc j₀ j₁,
      Real.sqrt (((primeInterval α j).card : ℝ) * ((setQj N α j₀ j).card : ℝ)) ^ 2 ≤ (N : ℝ) := by
    have : ∀ j ∈ Finset.Icc j₀ j₁,
        Real.sqrt (((primeInterval α j).card : ℝ) * ((setQj N α j₀ j).card : ℝ)) ^ 2 =
          ((primeInterval α j).card : ℝ) * ((setQj N α j₀ j).card : ℝ) :=
      fun j _ => Real.sq_sqrt (by positivity)
    rw [Finset.sum_congr rfl this]
    exact sum_card_PQ_le_N N hα0
  have hsq2 : ∑ j ∈ Finset.Icc j₀ j₁,
      Real.sqrt (τ * (N : ℝ) * (((primeInterval α j).card : ℝ) / (1 + α) ^ (j + 1))) ^ 2 ≤
      8 * τ * (N : ℝ) * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1) := by
    have hrew : ∀ j ∈ Finset.Icc j₀ j₁,
        Real.sqrt (τ * (N : ℝ) * (((primeInterval α j).card : ℝ) / (1 + α) ^ (j + 1))) ^ 2 =
          τ * (N : ℝ) * (((primeInterval α j).card : ℝ) / (1 + α) ^ (j + 1)) :=
      fun j _ => Real.sq_sqrt (by positivity)
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    have hsum_le : ∑ j ∈ Finset.Icc j₀ j₁, ((primeInterval α j).card : ℝ) / (1 + α) ^ (j + 1) ≤
        8 * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1) := by
      have hterm : ∀ j ∈ Finset.Icc j₀ j₁,
          ((primeInterval α j).card : ℝ) / (1 + α) ^ (j + 1) ≤ 8 * ((1 : ℝ) / (j : ℝ)) := by
        intro j hj'
        have h1α : (1 + α) ^ j ≤ (1 + α) ^ (j + 1) :=
          pow_le_pow_right₀ (by linarith) (Nat.le_succ j)
        have hdrop : ((primeInterval α j).card : ℝ) / (1 + α) ^ (j + 1) ≤
            ((primeInterval α j).card : ℝ) / (1 + α) ^ j :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h1α
        have hbj := bsz_pj_bound hBT hα0 hα1 hj₀ (Finset.mem_Icc.mp hj').1 hD₀
        linarith [show 8 * ((1 : ℝ) / (j : ℝ)) = 8 / (j : ℝ) by ring]
      calc ∑ j ∈ Finset.Icc j₀ j₁, ((primeInterval α j).card : ℝ) / (1 + α) ^ (j + 1)
          ≤ ∑ j ∈ Finset.Icc j₀ j₁, 8 * ((1 : ℝ) / (j : ℝ)) := Finset.sum_le_sum hterm
        _ = 8 * ∑ j ∈ Finset.Icc j₀ j₁, (1 : ℝ) / (j : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 8 * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1) :=
            mul_le_mul_of_nonneg_left (sum_inv_le_log_ratio hα0 hj₀ hj) (by norm_num)
    calc τ * (N : ℝ) * ∑ j ∈ Finset.Icc j₀ j₁, ((primeInterval α j).card : ℝ) / (1 + α) ^ (j + 1)
        ≤ τ * (N : ℝ) * (8 * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 8 * τ * (N : ℝ) * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1) := by
          ring
  have hlog_nn : 0 ≤ Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1 := by
    have hlog_pos : 0 < Real.log (1 + α) := Real.log_pos (by linarith)
    have hle : Real.log ((1 + α) ^ j₀) ≤ Real.log ((1 + α) ^ (j₁ + 1)) :=
      Real.log_le_log (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    have hge1 : 1 ≤ Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀) := by
      rw [one_le_div (by rw [Real.log_pow]; positivity)]
      exact hle
    linarith [Real.log_nonneg hge1]
  have hsq_tot : (∑ j ∈ Finset.Icc j₀ j₁,
      Real.sqrt ((setQj N α j₀ j).card : ℝ) *
        ((primeInterval α j).card : ℝ) * Real.sqrt (τ * (Mj N α j : ℝ))) ^ 2 ≤
      8 * (N : ℝ) ^ 2 *
        (τ * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1)) := by
    have hnn : 0 ≤ ∑ j ∈ Finset.Icc j₀ j₁,
        Real.sqrt ((setQj N α j₀ j).card : ℝ) *
          ((primeInterval α j).card : ℝ) * Real.sqrt (τ * (Mj N α j : ℝ)) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    calc _ ≤ (∑ j ∈ Finset.Icc j₀ j₁,
              Real.sqrt (((primeInterval α j).card : ℝ) * ((setQj N α j₀ j).card : ℝ)) *
                Real.sqrt (τ * (N : ℝ) * (((primeInterval α j).card : ℝ) / (1 + α) ^ (j + 1)))) ^ 2 :=
            pow_le_pow_left₀ hnn h1 2
      _ ≤ (∑ j ∈ Finset.Icc j₀ j₁,
            Real.sqrt (((primeInterval α j).card : ℝ) * ((setQj N α j₀ j).card : ℝ)) ^ 2) *
          (∑ j ∈ Finset.Icc j₀ j₁,
            Real.sqrt (τ * (N : ℝ) * (((primeInterval α j).card : ℝ) / (1 + α) ^ (j + 1))) ^ 2) := hCS
      _ ≤ (N : ℝ) * (8 * τ * (N : ℝ) *
            (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1)) :=
          mul_le_mul hsq1 hsq2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
      _ = 8 * (N : ℝ) ^ 2 *
            (τ * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1)) := by ring
  have hroot := Real.le_sqrt_of_sq_le hsq_tot
  calc _ ≤ Real.sqrt (8 * (N : ℝ) ^ 2 *
            (τ * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1))) := hroot
    _ = Real.sqrt 8 * (N : ℝ) *
          Real.sqrt (τ * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (Nat.cast_nonneg _)]

/-! ## §10. Main Theorem: Combination into the Inequality of `pvsf-thm:sarnak_mult_g` -/

/-- Full combination of all five error terms in `pvsf-thm:sarnak_mult_g` (lines 2138–2142):
given `Prop_BrunTitchmarsh`, `Prop_Mertens_Prod C_M`, `Prop_Chebyshev_Theta`, any
1-bounded multiplicative `h : ℕ → ℂ`, any 1-bounded `F : ℕ → ℂ` satisfying a uniform
prime-dilation correlation bound `τ ≥ 0` on each `P_j`, we obtain the explicit five-term
BSZ inequality. -/
theorem pvsf_thm_sarnak_mult_g_bsz
    {C_M : ℝ} (hBT : Prop_BrunTitchmarsh) (hMert : Prop_Mertens_Prod C_M)
    (hCheb : Prop_Chebyshev_Theta)
    {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    {j₀ j₁ : ℕ} (hj₀ : 1 ≤ j₀) (hj : j₀ ≤ j₁)
    (hD₀ : 4 * α⁻¹ ^ 2 ≤ (1 + α) ^ j₀)
    (h : ℕ → ℂ) (hh_mul : ∀ a b : ℕ, Nat.Coprime a b → h (a * b) = h a * h b)
    (hh_bd : ∀ n, ‖h n‖ ≤ 1)
    (F : ℕ → ℂ) (hF_bd : ∀ n, ‖F n‖ ≤ 1)
    {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : ∀ j ∈ Finset.Icc j₀ j₁, ∀ p₁ ∈ primeInterval α j, ∀ p₂ ∈ primeInterval α j, p₁ < p₂ →
      ‖∑ m ∈ Finset.Icc 1 (Mj N α j), F (p₁ * m) * starRingEnd ℂ (F (p₂ * m))‖ ≤
        τ * (Mj N α j : ℝ)) :
    ‖(1 / (N : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 N, h n * F n‖ ≤
      C_M * (Real.log ((1 + α) ^ j₀) / Real.log ((1 + α) ^ (j₁ + 1))) +
      136 * α * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1) +
      (α * (1 + α) ^ j₀) ^ (-(1 / 2 : ℝ)) +
      2 * Real.exp (2 * (1 + α) ^ (j₁ + 1)) / (N : ℝ) +
      Real.sqrt 8 *
        Real.sqrt (τ * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hα_inv : (2 : ℝ) ≤ α⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hα0]; linarith
  have hD₀_ge_2 : (2 : ℝ) ≤ (1 + α) ^ j₀ := by nlinarith
  have hdecomp := bilinear_covering_decomp (N := N) hα0 (j₀ := j₀) (j₁ := j₁)
    h hh_mul hh_bd F hF_bd
  have hE1 := error_term_1 hMert hCheb N hα0 hj hD₀_ge_2
  have hE2 := error_term_2 hBT N hα0 hα1 hj₀ hj hD₀
  have hE3 := error_term_3 hBT N hα0 hα1 hj₀ hj hD₀
  have hCS_sum : ∑ j ∈ Finset.Icc j₀ j₁,
      ‖∑ m ∈ setQj N α j₀ j, h m * ∑ p ∈ primeInterval α j, h p * F (p * m)‖ ≤
      (∑ j ∈ Finset.Icc j₀ j₁,
        Real.sqrt ((setQj N α j₀ j).card : ℝ) *
          Real.sqrt (((primeInterval α j).card : ℝ) * (Mj N α j : ℝ))) +
      (∑ j ∈ Finset.Icc j₀ j₁,
        Real.sqrt ((setQj N α j₀ j).card : ℝ) *
          ((primeInterval α j).card : ℝ) * Real.sqrt (τ * (Mj N α j : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j hj' =>
      cauchy_schwarz_block h hh_bd F hF_bd hτ0 (hτ j hj'))
  have hE4 := error_term_4 N hα0 j₀ j₁
  have hE5 := error_term_5 hBT N hα0 hα1 hj₀ hj hD₀ hτ0
  have hD1_le_exp : (1 + α) ^ (j₁ + 1) ≤ Real.exp (2 * (1 + α) ^ (j₁ + 1)) := by
    have h1 := Real.add_one_le_exp (2 * (1 + α) ^ (j₁ + 1))
    have hnn : (0 : ℝ) ≤ (1 + α) ^ (j₁ + 1) := by positivity
    linarith
  have hlog_ge_1 : 1 ≤ Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1 := by
    have hlog_pos : 0 < Real.log (1 + α) := Real.log_pos (by linarith)
    have hle : Real.log ((1 + α) ^ j₀) ≤ Real.log ((1 + α) ^ (j₁ + 1)) :=
      Real.log_le_log (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    have hge1 : 1 ≤ Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀) := by
      rw [one_le_div (by rw [Real.log_pow]; positivity)]
      exact hle
    linarith [Real.log_nonneg hge1]
  have h128 : 128 * α * (N : ℝ) ≤
      128 * α * (N : ℝ) * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1) :=
    le_mul_of_one_le_right (by positivity) hlog_ge_1
  have htot : ‖∑ n ∈ Finset.Icc 1 N, h n * F n‖ ≤
      C_M * (N : ℝ) * Real.log ((1 + α) ^ j₀) / Real.log ((1 + α) ^ (j₁ + 1)) +
      136 * α * (N : ℝ) * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1) +
      (N : ℝ) * (α * (1 + α) ^ j₀) ^ (-(1 / 2 : ℝ)) +
      2 * Real.exp (2 * (1 + α) ^ (j₁ + 1)) +
      Real.sqrt 8 * (N : ℝ) *
        Real.sqrt (τ * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1)) := by
    linarith
  have hnorm_div : ‖(1 / (N : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 N, h n * F n‖ =
      ‖∑ n ∈ Finset.Icc 1 N, h n * F n‖ / (N : ℝ) := by
    rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hNpos),
      inv_mul_eq_div]
  rw [hnorm_div, div_le_iff₀ hNpos]
  calc ‖∑ n ∈ Finset.Icc 1 N, h n * F n‖
      ≤ C_M * (N : ℝ) * Real.log ((1 + α) ^ j₀) / Real.log ((1 + α) ^ (j₁ + 1)) +
        136 * α * (N : ℝ) * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1) +
        (N : ℝ) * (α * (1 + α) ^ j₀) ^ (-(1 / 2 : ℝ)) +
        2 * Real.exp (2 * (1 + α) ^ (j₁ + 1)) +
        Real.sqrt 8 * (N : ℝ) *
          Real.sqrt (τ * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1)) :=
        htot
    _ = (C_M * (Real.log ((1 + α) ^ j₀) / Real.log ((1 + α) ^ (j₁ + 1))) +
        136 * α * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1) +
        (α * (1 + α) ^ j₀) ^ (-(1 / 2 : ℝ)) +
        2 * Real.exp (2 * (1 + α) ^ (j₁ + 1)) / (N : ℝ) +
        Real.sqrt 8 *
          Real.sqrt (τ * (Real.log (Real.log ((1 + α) ^ (j₁ + 1)) / Real.log ((1 + α) ^ j₀)) + 1))) *
        (N : ℝ) := by
        field_simp

/-! ## §11. Uniform Off-Diagonal Monotonicity from `pvsf-lem:lin_pair_g` (Line 2184) -/

/-- Exact arithmetic monotonicity of the `pvsf-lem:lin_pair_g` bound (line 2184):
for `g ≥ 2`, `p₂ ≤ D₁`, and `M_j ≥ ⌊N / D₁⌋ ≥ g^(4(⌈log_g(D₁ + 1)⌉ + 3))`,
the per-pair bound `exp(-θ² log_g M_j / (4 B g^B)) + g M_j^(-1/2)` (with
`B = ⌈log_g(p₂ + 1)⌉ + 3`) is uniformly bounded by
`exp(-θ² log_g ⌊N/D₁⌋ / (4 g⁴ (D₁ + 1) (log_g(D₁ + 1) + 4))) + √2 g D₁^(1/2) N^(-1/2)`. -/
theorem lin_pair_uniform_tau
    {g N : ℕ} (hg : 2 ≤ g) {D₁ θ : ℝ} (hD₁ : 1 ≤ D₁) (_hθ : 0 ≤ θ)
    {p₂ Mj_val : ℕ} (hp₂ : (p₂ : ℝ) ≤ D₁)
    (hMj_ge : Nat.floor ((N : ℝ) / D₁) ≤ Mj_val)
    (hfloor_ge : (g : ℝ) ^ (4 * (Nat.ceil (Real.log (D₁ + 1) / Real.log g) + 3)) ≤
      (Nat.floor ((N : ℝ) / D₁) : ℝ)) :
    let B : ℕ := Nat.ceil (Real.log ((p₂ : ℝ) + 1) / Real.log g) + 3
    Real.exp (-(θ ^ 2 * (Real.log (Mj_val : ℝ) / Real.log g) / (4 * (B : ℝ) * (g : ℝ) ^ B))) +
      (g : ℝ) * (Mj_val : ℝ) ^ (-(1 / 2 : ℝ)) ≤
    Real.exp (-(θ ^ 2 * (Real.log (Nat.floor ((N : ℝ) / D₁) : ℝ) / Real.log g) /
      (4 * (g : ℝ) ^ 4 * (D₁ + 1) * (Real.log (D₁ + 1) / Real.log g + 4)))) +
      Real.sqrt 2 * (g : ℝ) * D₁ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro B
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
  have hlogg : 0 < Real.log (g : ℝ) := Real.log_pos hg_gt1
  have hfloor_ge_2 : (2 : ℝ) ≤ (Nat.floor ((N : ℝ) / D₁) : ℝ) := by
    have hpow : (2 : ℝ) ≤ (g : ℝ) ^ (4 * (Nat.ceil (Real.log (D₁ + 1) / Real.log g) + 3)) := by
      have h1 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      have h2 : (g : ℝ) ^ 1 ≤ (g : ℝ) ^ (4 * (Nat.ceil (Real.log (D₁ + 1) / Real.log g) + 3)) :=
        pow_le_pow_right₀ (le_of_lt hg_gt1) (by omega)
      linarith [pow_one (g : ℝ)]
    linarith
  have hMj_ge_r : (Nat.floor ((N : ℝ) / D₁) : ℝ) ≤ (Mj_val : ℝ) := by exact_mod_cast hMj_ge
  have hMj_pos : (0 : ℝ) < (Mj_val : ℝ) := by linarith
  have hfl_pos : (0 : ℝ) < (Nat.floor ((N : ℝ) / D₁) : ℝ) := by linarith
  -- Part 1: Exponential term monotonicity
  have hB_le : (B : ℝ) ≤ Real.log (D₁ + 1) / Real.log (g : ℝ) + 4 := by
    have hlog_mono : Real.log ((p₂ : ℝ) + 1) / Real.log (g : ℝ) ≤
        Real.log (D₁ + 1) / Real.log (g : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) (le_of_lt hlogg)
    have hceil_lt : (Nat.ceil (Real.log ((p₂ : ℝ) + 1) / Real.log (g : ℝ)) : ℝ) <
        Real.log ((p₂ : ℝ) + 1) / Real.log (g : ℝ) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) p₂])) (le_of_lt hlogg))
    simp only [B, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hgB_le : (g : ℝ) ^ B ≤ (g : ℝ) ^ 4 * (D₁ + 1) := by
    have h1 : (g : ℝ) ^ B = (g : ℝ) ^ (B : ℝ) := (Real.rpow_natCast (g : ℝ) B).symm
    rw [h1]
    have h2 : (g : ℝ) ^ (B : ℝ) ≤ (g : ℝ) ^ (Real.log (D₁ + 1) / Real.log (g : ℝ) + 4) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hg_gt1) hB_le
    have h3 : (g : ℝ) ^ (Real.log (D₁ + 1) / Real.log (g : ℝ) + 4) = (D₁ + 1) * (g : ℝ) ^ 4 := by
      rw [Real.rpow_add hg_pos, Real.rpow_def_of_pos hg_pos,
        mul_div_cancel₀ _ (ne_of_gt hlogg), Real.exp_log (by linarith),
        show (g : ℝ) ^ (4 : ℝ) = (g : ℝ) ^ (4 : ℕ) by exact_mod_cast Real.rpow_natCast (g : ℝ) 4]
    linarith
  have hlog_Mj : Real.log (Nat.floor ((N : ℝ) / D₁) : ℝ) / Real.log (g : ℝ) ≤
      Real.log (Mj_val : ℝ) / Real.log (g : ℝ) :=
    div_le_div_of_nonneg_right (Real.log_le_log hfl_pos hMj_ge_r) (le_of_lt hlogg)
  have hlog_fl_nn : 0 ≤ Real.log (Nat.floor ((N : ℝ) / D₁) : ℝ) / Real.log (g : ℝ) :=
    div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlogg)
  have hden_le : 4 * (B : ℝ) * (g : ℝ) ^ B ≤
      4 * (g : ℝ) ^ 4 * (D₁ + 1) * (Real.log (D₁ + 1) / Real.log (g : ℝ) + 4) := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := by simp only [B]; positivity
    have hmul := mul_le_mul hB_le hgB_le (by positivity) (by linarith)
    linarith
  have hden_pos : 0 < 4 * (B : ℝ) * (g : ℝ) ^ B := by simp only [B]; positivity
  have hexp_le :
      Real.exp (-(θ ^ 2 * (Real.log (Mj_val : ℝ) / Real.log g) / (4 * (B : ℝ) * (g : ℝ) ^ B))) ≤
      Real.exp (-(θ ^ 2 * (Real.log (Nat.floor ((N : ℝ) / D₁) : ℝ) / Real.log g) /
        (4 * (g : ℝ) ^ 4 * (D₁ + 1) * (Real.log (D₁ + 1) / Real.log g + 4)))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    calc θ ^ 2 * (Real.log (Nat.floor ((N : ℝ) / D₁) : ℝ) / Real.log g) /
            (4 * (g : ℝ) ^ 4 * (D₁ + 1) * (Real.log (D₁ + 1) / Real.log g + 4))
        ≤ θ ^ 2 * (Real.log (Nat.floor ((N : ℝ) / D₁) : ℝ) / Real.log g) / (4 * (B : ℝ) * (g : ℝ) ^ B) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ ≤ θ ^ 2 * (Real.log (Mj_val : ℝ) / Real.log g) / (4 * (B : ℝ) * (g : ℝ) ^ B) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_Mj (sq_nonneg θ)) (le_of_lt hden_pos)
  -- Part 2: Mj_val ≥ ⌊N/D₁⌋ ≥ (1/2) (N / D₁), so g Mj^(-1/2) ≤ √2 g D₁^(1/2) N^(-1/2)
  have hhalf : (N : ℝ) / (2 * D₁) ≤ (Mj_val : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) / D₁)
    have hdiv2 : (N : ℝ) / (2 * D₁) = ((N : ℝ) / D₁) / 2 := by ring
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (N : ℝ) / D₁ ≥ 2 := by
      have := Nat.floor_le (show (0 : ℝ) ≤ (N : ℝ) / D₁ by positivity)
      linarith
    have : 2 * D₁ ≤ (N : ℝ) := (le_div_iff₀ (by linarith)).mp this
    linarith
  have hpow_le : (Mj_val : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      Real.sqrt 2 * D₁ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : (Mj_val : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((N : ℝ) / (2 * D₁)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by norm_num)
    have h2 : ((N : ℝ) / (2 * D₁)) ^ (-(1 / 2 : ℝ)) =
        Real.sqrt 2 * D₁ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.div_rpow (le_of_lt hN_pos) (by positivity),
        Real.mul_rpow (by norm_num) (by linarith),
        Real.rpow_neg (by norm_num), Real.rpow_neg (by linarith),
        Real.sqrt_eq_rpow]
      have h2p : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
      have hDp : D₁ ^ (1 / 2 : ℝ) ≠ 0 := by positivity
      have hDinv : D₁ ^ (-(1 / 2 : ℝ)) * D₁ ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero]
      field_simp
      linarith
    linarith
  have hterm2 : (g : ℝ) * (Mj_val : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      Real.sqrt 2 * (g : ℝ) * D₁ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hg_pos)
    linarith
  linarith

#print axioms bsz_pj_bound
#print axioms error_term_1
#print axioms error_term_2
#print axioms error_term_3
#print axioms error_term_4
#print axioms error_term_5
#print axioms pvsf_thm_sarnak_mult_g_bsz
#print axioms lin_pair_uniform_tau

end DigitSums.D10BSZ
