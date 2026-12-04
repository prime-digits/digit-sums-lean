/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L018 (Paper D10 `distribution.tex`, remaining elementary,
combinatorial, carry-isolation, transfer-matrix, and explicit-parameter lemmas):
1. `pvw3_lem_params`: Analytic verification of (P2)–(P10) in Proposition `pvw3-prop:typeII`
   for BOTH `ρ = ⌊εL/15⌋` and `ρ = ⌊εL/12⌋` (closing the gap noted in D10's Formal-verification).
2. `pvdv_lem_hyp_a`, `pvdv_lem_hyp_b`: Disjoint max-coordinate hyperbola partition (`pvdv-lem:hyp`).
3. `pvca_lem_carry_mr15`: Carry Property with constant `3` for `e(β s(n) + γ B_N^{(L)}(n) + ϑ n)`
   (`pvca-lem:carry_mr15`), uniformly in `N ≥ 4, β, γ, ϑ ∈ ℝ`.
4. `pvtm_lem_tm_b`: Entrywise `2 × 2` transfer-matrix domination and `1ᵀ M̄^k 1 ≤ 2 λ^k`
   (`pvtm-lem:tm` (b)).
5. `pvtm_lem_div`: Elementary divisor moments (`pvtm-lem:div`, via `DigitSums.D8DivMoments`).
6. `pvsf_lem_sync_inv_ii`: Bit-complement involution `ι(c) = V 1 - 1 - c` and phase pairing
   (`pvsf-lem:sync_inv` (ii)).
7. `pvsf_lem_unit_step_pair`: Universal base-`g` (`g ≥ 2`) unit-step two-pair carry isolation
   (`pvsf-lem:unit_step_pair`).
-/
import Mathlib
import DigitSums.D8DivMoments

set_option autoImplicit false

namespace DigitSums.D10Rest

open Finset Real BigOperators

/-! ## Helper: Base-`g` digit sum and block-splitting identity -/

/-- Sum of base-`g` digits of `n`. -/
def digitSum (g n : ℕ) : ℕ := (Nat.digits g n).sum

lemma digitSum_add_mul_base {g : ℕ} (hg : 2 ≤ g) (q r : ℕ) (hr : r < g) :
    digitSum g (r + g * q) = r + digitSum g q := by
  unfold digitSum
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [mul_zero, add_zero, Nat.digits_zero, List.sum_nil]
    rcases Nat.eq_zero_or_pos r with rfl | hrp
    · simp
    · rw [Nat.digits_of_lt g r hrp.ne' hr]; simp
  · rw [Nat.digits_add g hg r q hr (Or.inr hq.ne')]; simp

lemma digitSum_add_mul_pow {g : ℕ} (hg : 2 ≤ g) :
    ∀ (m q r : ℕ), r < g ^ m → digitSum g (r + g ^ m * q) = digitSum g r + digitSum g q
  | 0, q, r, hr => by
    have hr0 : r = 0 := by simp at hr; exact hr
    subst hr0; simp [digitSum]
  | m + 1, q, r, hr => by
    have hgpos : 0 < g := by omega
    have hdiv_lt : r / g < g ^ m := by
      rw [Nat.div_lt_iff_lt_mul hgpos]
      simpa [pow_succ] using hr
    have hrew : r + g ^ (m + 1) * q = r % g + g * (r / g + g ^ m * q) := by
      have h1 := Nat.div_add_mod r g
      rw [pow_succ']; ring_nf; omega
    have hrew_r : r = r % g + g * (r / g) := by
      have h1 := Nat.div_add_mod r g; omega
    rw [hrew, digitSum_add_mul_base hg _ _ (Nat.mod_lt r hgpos),
      digitSum_add_mul_pow hg m q (r / g) hdiv_lt]
    conv_rhs => rw [hrew_r, digitSum_add_mul_base hg _ _ (Nat.mod_lt r hgpos)]
    ring

lemma digitSum_mod_add_div {g : ℕ} (hg : 2 ≤ g) (m n : ℕ) :
    digitSum g n = digitSum g (n % g ^ m) + digitSum g (n / g ^ m) := by
  have h1 : n = n % g ^ m + g ^ m * (n / g ^ m) := by
    have := Nat.div_add_mod n (g ^ m); omega
  conv_lhs => rw [h1]
  exact digitSum_add_mul_pow hg m (n / g ^ m) (n % g ^ m) (Nat.mod_lt n (by positivity))

/-! ## 1. Lemma `pvw3-lem:params`: Analytic verification of (P2)–(P10) for `ρ = ⌊εL/15⌋` and `ρ = ⌊εL/12⌋` -/

/-- **Paper D10 Lemma `pvw3-lem:params`**: For `θ ∈ (0, 1/10)`, `ε = 1/10 - θ`,
`L ≥ ⌈1500/ε⌉`, `0 ≤ κ < θ(L + 1)`, `⌈L/3⌉ - 1 ≤ μ ≤ ν`, `L ≤ μ + ν ≤ L + 2`,
both `ρ = ⌊εL/15⌋` and `ρ = ⌊εL/12⌋` satisfy all nine parameter conditions (P2)–(P10)
of Proposition `pvw3-prop:typeII`. -/
theorem pvw3_lem_params {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 10)
    {L κ μ ν : ℕ}
    (hL : 1500 / (1 / 10 - θ) ≤ (L : ℝ))
    (hκ : (κ : ℝ) < θ * ((L : ℝ) + 1))
    (hμ_lo : (L : ℝ) / 3 - 1 ≤ (μ : ℝ))
    (hμν : μ ≤ ν)
    (hsum_lo : L ≤ μ + ν)
    (hsum_hi : μ + ν ≤ L + 2)
    {dρ : ℕ} (hdρ : dρ = 15 ∨ dρ = 12) :
    let ε := 1 / 10 - θ
    let ρ := ⌊ε * (L : ℝ) / (dρ : ℝ)⌋₊
    let ρ' := ρ / 2
    let μ₁ := μ - κ - 2 * ρ
    let μ₂ := μ + κ + 2 * ρ + 2
    -- (P2) R + 1 ≤ N / Q, via (ν - 1) - κ - ρ ≥ 1 and 2^ρ + 1 ≤ 2^(ν - 1 - κ)
    (2 ^ ρ + 1 ≤ 2 ^ (ν - 1 - κ)) ∧
    -- (P3) M ≥ 2Q, i.e., κ + 2 ≤ μ
    (κ + 2 ≤ μ) ∧
    -- (P4) ν ≥ 2κ + 2ρ + 4
    (2 * κ + 2 * ρ + 4 ≤ ν) ∧
    -- (P5) ρ' + 1 ≤ ρ
    (ρ' + 1 ≤ ρ) ∧
    -- (P6) J < N₀ / 4, i.e., 2κ + 6ρ + 3 < μ₂
    (2 * κ + 6 * ρ + 3 < μ₂) ∧
    -- (P7) 3κ + 8ρ + ρ' + 3 ≤ μ
    (3 * κ + 8 * ρ + ρ' + 3 ≤ μ) ∧
    -- (P8) 3κ + 5ρ + 4 ≤ ν
    (3 * κ + 5 * ρ + 4 ≤ ν) ∧
    -- (P9) Off-diagonal exponent bound for both dρ = 15 and dρ = 12
    ((dρ = 15 → (5 * κ + 10 * ρ + 9 : ℝ) - ν ≤ -4 * ε * L) ∧
     (dρ = 12 → (5 * κ + 8 * ρ + 9 : ℝ) + Real.logb 2 (ρ + 1) - ν ≤ -4 * ε * L)) ∧
    -- (P10) T_J ≥ 2, i.e., 1 ≤ μ₁ - ρ
    (1 ≤ μ₁ - ρ) := by
  intro ε ρ ρ' μ₁ μ₂
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  have hε1 : ε < 1 / 10 := by dsimp [ε]; linarith
  have hεL : 1500 ≤ ε * (L : ℝ) := by
    have := (div_le_iff₀ hε0).mp hL; linarith
  have hL_ge : (15000 : ℝ) ≤ (L : ℝ) := by nlinarith
  have hL_nat : 15000 ≤ L := by exact_mod_cast hL_ge
  have hν_ge : (L : ℝ) / 2 ≤ (ν : ℝ) := by
    have : (L : ℝ) ≤ (μ : ℝ) + (ν : ℝ) := by exact_mod_cast hsum_lo
    have : (μ : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hμν
    linarith
  have hdρ_le15 : (dρ : ℝ) ≤ 15 := by rcases hdρ with rfl | rfl <;> norm_num
  have hdρ_ge12 : (12 : ℝ) ≤ (dρ : ℝ) := by rcases hdρ with rfl | rfl <;> norm_num
  have hρ_le : (ρ : ℝ) ≤ ε * (L : ℝ) / (dρ : ℝ) := Nat.floor_le (by positivity)
  have hρ_le_12 : (ρ : ℝ) ≤ ε * (L : ℝ) / 12 := by
    refine hρ_le.trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hdρ_ge12
  have hρ_le_L : (ρ : ℝ) ≤ (L : ℝ) / 120 := by nlinarith
  have hρ_ge100 : 100 ≤ ρ := by
    apply Nat.le_floor
    have : (100 : ℝ) * (dρ : ℝ) ≤ 1500 := by linarith
    rw [le_div_iff₀ (by linarith)]; push_cast; linarith
  have hρ'_le : (ρ' : ℝ) ≤ (ρ : ℝ) / 2 := by
    have : 2 * ρ' ≤ ρ := Nat.mul_div_le ρ 2
    have : (2 : ℝ) * (ρ' : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast this
    linarith
  have hκ_lt : (κ : ℝ) < (1 / 10 - ε) * ((L : ℝ) + 1) := by
    dsimp [ε] at *; linarith
  have hP7_r : (3 * κ + 8 * ρ + ρ' + 3 : ℝ) ≤ (μ : ℝ) := by nlinarith
  have hP7 : 3 * κ + 8 * ρ + ρ' + 3 ≤ μ := by exact_mod_cast hP7_r
  have hP2_exp : ρ + 1 ≤ ν - 1 - κ := by
    have : (ρ : ℝ) + 1 + (κ : ℝ) + 1 ≤ (ν : ℝ) := by nlinarith
    have : ρ + 1 + κ + 1 ≤ ν := by exact_mod_cast this
    omega
  have hP2 : 2 ^ ρ + 1 ≤ 2 ^ (ν - 1 - κ) := by
    have h1 : 2 ^ (ρ + 1) ≤ 2 ^ (ν - 1 - κ) := Nat.pow_le_pow_right (by norm_num) hP2_exp
    have h2 : 2 ^ ρ + 1 ≤ 2 ^ (ρ + 1) := by
      rw [pow_succ']
      have : 1 ≤ 2 ^ ρ := Nat.one_le_pow ρ 2 (by norm_num)
      omega
    omega
  have hP3 : κ + 2 ≤ μ := by omega
  have hP4 : 2 * κ + 2 * ρ + 4 ≤ ν := by
    have : (2 * κ + 2 * ρ + 4 : ℝ) ≤ (ν : ℝ) := by nlinarith
    exact_mod_cast this
  have hP5 : ρ' + 1 ≤ ρ := by dsimp [ρ']; omega
  have hP6 : 2 * κ + 6 * ρ + 3 < μ₂ := by dsimp [μ₂]; omega
  have hP8 : 3 * κ + 5 * ρ + 4 ≤ ν := by omega
  have hP10 : 1 ≤ μ₁ - ρ := by dsimp [μ₁]; omega
  refine ⟨hP2, hP3, hP4, hP5, hP6, hP7, hP8, ⟨?_, ?_⟩, hP10⟩
  · intro h15
    subst h15
    have hρ15 : (ρ : ℝ) ≤ ε * (L : ℝ) / 15 := hρ_le
    nlinarith
  · intro h12
    subst h12
    have hρ12 : (ρ : ℝ) ≤ ε * (L : ℝ) / 12 := hρ_le
    -- Show logb 2 (ρ + 1) ≤ (1/6) * ε * L for ε * L ≥ 1500
    have hlogb : Real.logb 2 ((ρ : ℝ) + 1) ≤ ε * (L : ℝ) / 6 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
      -- Suffices ρ + 1 ≤ ε * L / 12 + 1 ≤ 2^(ε * L / 6). In fact 2^x ≥ 1 + x * log 2 ≥ 1 + x / 2 for x ≥ 0.
      have hx : 0 ≤ ε * (L : ℝ) / 6 := by positivity
      have hexp : (1 : ℝ) + (ε * (L : ℝ) / 6) * Real.log 2 ≤ (2 : ℝ) ^ (ε * (L : ℝ) / 6) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := Real.add_one_le_exp (Real.log 2 * (ε * (L : ℝ) / 6))
        linarith
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    nlinarith

/-! ## 2. Lemma `pvdv-lem:hyp` (a)–(b): Disjoint max-coordinate hyperbola partition -/

section HyperbolaPartition

/-- Product of the `(r - 1)` coordinates of `d' : {j : Fin r // j ≠ i} → ℕ`. -/
def hypQ {r : ℕ} {i : Fin r} (d' : {j : Fin r // j ≠ i} → ℕ) : ℕ :=
  ∏ j : {j : Fin r // j ≠ i}, d' j

/-- Maximum of the `(r - 1)` coordinates of `d'`. -/
def hypW {r : ℕ} {i : Fin r} (d' : {j : Fin r // j ≠ i} → ℕ) : ℕ :=
  (Finset.univ : Finset {j : Fin r // j ≠ i}).sup d'

/-- Lower threshold `low_i(d')` for the `i`-th coordinate to be the unique leftmost maximum. -/
def hypLow {r : ℕ} (i : Fin r) (d' : {j : Fin r // j ≠ i} → ℕ) : ℕ :=
  if ∃ j : {j : Fin r // j ≠ i}, j.1 < i ∧ d' j = hypW d' then hypW d' + 2 else hypW d'

/-- `X_lo(i, d') = q(d') * low_i(d')`. -/
def hypXlo {r : ℕ} (i : Fin r) (d' : {j : Fin r // j ≠ i} → ℕ) : ℕ :=
  hypQ d' * hypLow i d'

/-- Every `r`-tuple of odd positive integers has a unique smallest index maximizing `d i`,
characterized by `d i ≥ low_i(d_{\≠ i})`. -/
theorem pvdv_lem_hyp_a {r : ℕ} (hr : 2 ≤ r) (d : Fin r → ℕ) (hodd : ∀ j, Odd (d j)) :
    ∃! i : Fin r,
      hypLow i (fun j : {j : Fin r // j ≠ i} => d j.1) ≤ d i := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set M := (Finset.univ : Finset (Fin r)).sup d
  have hM_mem : ∃ k : Fin r, d k = M := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ hne d
    exact ⟨k, hk.symm⟩
  -- Pick the smallest index achieving M
  let S := Finset.univ.filter (fun k : Fin r => d k = M)
  have hSne : S.Nonempty := by
    obtain ⟨k, hk⟩ := hM_mem
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
  set i0 := S.min' hSne
  have hi0_mem : i0 ∈ S := Finset.min'_mem S hSne
  have hi0_eq : d i0 = M := (Finset.mem_filter.1 hi0_mem).2
  have hi0_min : ∀ k : Fin r, d k = M → i0 ≤ k := fun k hk =>
    Finset.min'_le S k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)
  refine ⟨i0, ?_, ?_⟩
  · -- Show hypLow i0 (d|_{\≠ i0}) ≤ d i0
    dsimp only
    set d' : {j : Fin r // j ≠ i0} → ℕ := fun j => d j.1
    have hW_le : hypW d' ≤ M := Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ j.1)
    change hypLow i0 d' ≤ d i0
    unfold hypLow
    split_ifs with hex
    · obtain ⟨j, hjlt, hjeq⟩ := hex
      have hlt_M : d j.1 < M := by
        have hle : d j.1 ≤ M := Finset.le_sup (Finset.mem_univ j.1)
        by_contra hge
        have heq : d j.1 = M := by omega
        have := hi0_min j.1 heq
        exact absurd hjlt (not_lt.2 this)
      obtain ⟨a, ha⟩ := hodd j.1
      obtain ⟨b, hb⟩ := hodd i0
      change hypW d' + 2 ≤ d i0
      have hdj : d j.1 = hypW d' := hjeq
      omega
    · change hypW d' ≤ d i0
      omega
  · -- Uniqueness: any i with hypLow i (d|_{\≠ i}) ≤ d i must equal i0
    intro i hi
    set d' : {j : Fin r // j ≠ i} → ℕ := fun j => d j.1
    change hypLow i d' ≤ d i at hi
    by_contra hne_i
    have hi0_ne : i0 ≠ i := fun h => hne_i h.symm
    have hW_ge_M : M ≤ hypW d' := by
      have : d' ⟨i0, hi0_ne⟩ ≤ hypW d' := Finset.le_sup (Finset.mem_univ (⟨i0, hi0_ne⟩ : {j : Fin r // j ≠ i}))
      simpa [d', hi0_eq] using this
    have hW_le_M : hypW d' ≤ M := Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ j.1)
    have hW_eq : hypW d' = M := le_antisymm hW_le_M hW_ge_M
    have hdi_le : d i ≤ M := Finset.le_sup (Finset.mem_univ i)
    unfold hypLow at hi
    split_ifs at hi with hex
    · omega
    · have hdi_eq : d i = M := by omega
      have hi0_le_i : i0 ≤ i := hi0_min i hdi_eq
      have hi0_lt_i : i0 < i := lt_of_le_of_ne hi0_le_i hi0_ne
      have hmem : ∃ j : {j : Fin r // j ≠ i}, j.1 < i ∧ d' j = hypW d' :=
        ⟨⟨i0, hi0_ne⟩, hi0_lt_i, by simp [d', hi0_eq, hW_eq]⟩
      exact hex hmem

/-- **Paper D10 Lemma `pvdv-lem:hyp` (b)**: For every `r ≥ 2`, `i : Fin r`, and `(r-1)`-tuple `d'`,
`q(d') ^ r ≤ X_lo(i, d') ^ (r - 1)` (equivalently `q(d') ≤ X_lo(i, d')^{1 - 1/r}`). -/
theorem pvdv_lem_hyp_b {r : ℕ} (hr : 2 ≤ r) (i : Fin r) (d' : {j : Fin r // j ≠ i} → ℕ) :
    (hypQ d') ^ r ≤ (hypXlo i d') ^ (r - 1) := by
  have hcard : Fintype.card {j : Fin r // j ≠ i} = r - 1 := by
    simp [Fintype.card_subtype_compl, Fintype.card_fin]
  have hq_le : hypQ d' ≤ (hypW d') ^ (r - 1) := by
    unfold hypQ
    calc ∏ j : {j : Fin r // j ≠ i}, d' j
        ≤ ∏ _j : {j : Fin r // j ≠ i}, hypW d' :=
          Finset.prod_le_prod' fun j _ => Finset.le_sup (Finset.mem_univ j)
      _ = (hypW d') ^ (Finset.univ : Finset {j : Fin r // j ≠ i}).card := Finset.prod_const _
      _ = (hypW d') ^ (r - 1) := by rw [Finset.card_univ, hcard]
  have hW_le_low : hypW d' ≤ hypLow i d' := by
    unfold hypLow; split_ifs <;> omega
  have hXlo_ge : hypQ d' * hypW d' ≤ hypXlo i d' :=
    Nat.mul_le_mul_left _ hW_le_low
  have hr_pow : (hypQ d') ^ r = (hypQ d') ^ (r - 1) * hypQ d' := by
    have h1 : (hypQ d') ^ r = (hypQ d') ^ ((r - 1) + 1) := congrArg ((hypQ d') ^ ·) (by omega)
    rw [h1, pow_succ]
  calc (hypQ d') ^ r
      = (hypQ d') ^ (r - 1) * hypQ d' := hr_pow
    _ ≤ (hypQ d') ^ (r - 1) * (hypW d') ^ (r - 1) := Nat.mul_le_mul_left _ hq_le
    _ = (hypQ d' * hypW d') ^ (r - 1) := (mul_pow _ _ _).symm
    _ ≤ (hypXlo i d') ^ (r - 1) := Nat.pow_le_pow_left hXlo_ge (r - 1)

end HyperbolaPartition

/-! ## 3. Lemma `pvca-lem:carry_mr15`: Carry Property with Constant `3` -/

section CarryPropertyMR15

/-- Borrow count `B_N^{(L)}(x) = ∑_{j = 1}^{L - 1} 1[x mod 2^j > N mod 2^j]`
(positions `0, ..., L - 1`; borrow into bit `0` is `0`, borrow into bit `j` is `1[x mod 2^j > N mod 2^j]`). -/
def borrowCount (N L x : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico 1 L, if N % 2 ^ j < x % 2 ^ j then 1 else 0

/-- Additive character `e(t) = exp(2π i t)`. -/
noncomputable def eC (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eC_sub (x y : ℝ) : eC (x - y) = eC x * starRingEnd ℂ (eC y) := by
  have hconj : starRingEnd ℂ (eC y) = Complex.exp (-(2 * Real.pi * Complex.I * y)) := by
    unfold eC
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_ofNat]
  rw [hconj]; unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- The phase function `g(n) = e(β s(n) + γ B_N^{(L)}(n) + ϑ n)`. -/
noncomputable def gMR15 (N L : ℕ) (β γ ϑ : ℝ) (n : ℕ) : ℂ :=
  eC (β * (digitSum 2 n : ℝ) + γ * (borrowCount N L n : ℝ) + ϑ * (n : ℝ))

/-- **Paper D10 Lemma `pvca-lem:carry_mr15`**: For every `N, L`, all `β, γ, ϑ ∈ ℝ`,
and every `(κ, λ, ρ) ∈ ℕ³` with `ρ ≤ λ`, the number of `l ∈ [0, 2^λ)` for which
there exists `(k₁, k₂) ∈ [0, 2^κ)²` with
`g(k₁ + k₂ + l 2^κ) * conj(g(k₁ + l 2^κ)) ≠ g_m(k₁ + k₂ + l 2^κ) * conj(g_m(k₁ + l 2^κ))`
(where `m = κ + ρ` and `g_m(n) = g(n mod 2^m)`) is at most `3 * 2^(λ - ρ)`. -/
theorem pvca_lem_carry_mr15 (N L : ℕ) (β γ ϑ : ℝ) (κ lam ρ : ℕ) (hρ : ρ ≤ lam) :
    let m := κ + ρ
    let g := gMR15 N L β γ ϑ
    let gm := fun n => g (n % 2 ^ m)
    ∃ B : Finset ℕ, B ⊆ Finset.range (2 ^ lam) ∧ B.card ≤ 3 * 2 ^ (lam - ρ) ∧
      ∀ l ∈ Finset.range (2 ^ lam), l ∉ B →
        ∀ k₁ < 2 ^ κ, ∀ k₂ < 2 ^ κ,
          g (k₁ + k₂ + l * 2 ^ κ) * starRingEnd ℂ (g (k₁ + l * 2 ^ κ)) =
          gm (k₁ + k₂ + l * 2 ^ κ) * starRingEnd ℂ (gm (k₁ + l * 2 ^ κ)) := by
  intro m g gm
  set qN := (N % 2 ^ m) / 2 ^ κ
  let badRes : Finset ℕ := {2 ^ ρ - 1, qN, qN - 1}
  let B : Finset ℕ := (Finset.range (2 ^ lam)).filter (fun l => l % 2 ^ ρ ∈ badRes)
  have hB_sub : B ⊆ Finset.range (2 ^ lam) := Finset.filter_subset _ _
  have hB_card : B.card ≤ 3 * 2 ^ (lam - ρ) := by
    have hsplit : B.card ≤ ∑ r ∈ badRes, ((Finset.range (2 ^ lam)).filter (fun l => l % 2 ^ ρ = r)).card := by
      have hsub : B ⊆ badRes.biUnion (fun r => (Finset.range (2 ^ lam)).filter (fun l => l % 2 ^ ρ = r)) := by
        intro l hl
        simp only [B, Finset.mem_filter, Finset.mem_biUnion] at hl ⊢
        exact ⟨l % 2 ^ ρ, hl.2, hl.1, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hclass : ∀ r : ℕ, ((Finset.range (2 ^ lam)).filter (fun l => l % 2 ^ ρ = r)).card ≤ 2 ^ (lam - ρ) := by
      intro r
      have hinj : Set.InjOn (fun l => l / 2 ^ ρ) ↑((Finset.range (2 ^ lam)).filter (fun l => l % 2 ^ ρ = r)) := by
        intro l₁ hl₁ l₂ hl₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hl₁ hl₂
        have h1 := Nat.div_add_mod l₁ (2 ^ ρ)
        have h2 := Nat.div_add_mod l₂ (2 ^ ρ)
        dsimp only at heq
        rw [hl₁.2, heq] at h1
        rw [hl₂.2] at h2
        omega
      have hmaps : Set.MapsTo (fun l => l / 2 ^ ρ) ↑((Finset.range (2 ^ lam)).filter (fun l => l % 2 ^ ρ = r))
          ↑(Finset.range (2 ^ (lam - ρ))) := by
        intro l hl
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hl ⊢
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hρ]
        exact hl.1
      have := Finset.card_le_card_of_injOn (fun l => l / 2 ^ ρ) hmaps hinj
      simpa using this
    have hbad3 : badRes.card ≤ 3 := by
      dsimp [badRes]
      calc ({2 ^ ρ - 1, qN, qN - 1} : Finset ℕ).card
          ≤ ({qN, qN - 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({qN - 1} : Finset ℕ).card + 1 + 1 := by linarith [Finset.card_insert_le qN {qN - 1}]
        _ = 3 := by simp
    calc B.card ≤ ∑ _r ∈ badRes, 2 ^ (lam - ρ) := hsplit.trans (Finset.sum_le_sum fun r _ => hclass r)
      _ = badRes.card * 2 ^ (lam - ρ) := Finset.sum_const _
      _ ≤ 3 * 2 ^ (lam - ρ) := Nat.mul_le_mul_right _ hbad3
  refine ⟨B, hB_sub, hB_card, ?_⟩
  intro l hl hnotB k₁ hk₁ k₂ hk₂
  set llo := l % 2 ^ ρ
  set lhi := l / 2 ^ ρ
  have hnot_res : llo ∉ badRes := by
    intro hmem; exact hnotB (Finset.mem_filter.2 ⟨hl, hmem⟩)
  have hne1 : llo ≠ 2 ^ ρ - 1 := fun h => hnot_res (by simp [badRes, h])
  have hne2 : llo ≠ qN := fun h => hnot_res (by simp [badRes, h])
  have hne3 : llo ≠ qN - 1 := fun h => hnot_res (by simp [badRes, h])
  have hl_eq : l = llo + 2 ^ ρ * lhi := by
    have h := Nat.div_add_mod l (2 ^ ρ)
    change 2 ^ ρ * lhi + llo = l at h; omega
  have h2ρ_pos : 1 ≤ 2 ^ ρ := Nat.one_le_pow ρ 2 (by norm_num)
  have hllo_lt : llo < 2 ^ ρ := Nat.mod_lt l (by positivity)
  have hllo_le : llo + 2 ≤ 2 ^ ρ := by omega
  have h2m : 2 ^ m = 2 ^ κ * 2 ^ ρ := by dsimp [m]; rw [pow_add]
  -- Both x1 = k1 + l * 2^κ and x2 = k1 + k2 + l * 2^κ have the SAME quotient lhi mod 2^m!
  set x₁ := k₁ + l * 2 ^ κ
  set x₂ := k₁ + k₂ + l * 2 ^ κ
  have hlo2_lt : k₁ + k₂ + llo * 2 ^ κ < 2 ^ m := by
    have hmul : (llo + 2) * 2 ^ κ ≤ 2 ^ ρ * 2 ^ κ := Nat.mul_le_mul_right (2 ^ κ) hllo_le
    calc k₁ + k₂ + llo * 2 ^ κ < 2 ^ κ + 2 ^ κ + llo * 2 ^ κ := by omega
      _ = (llo + 2) * 2 ^ κ := by ring
      _ ≤ 2 ^ ρ * 2 ^ κ := hmul
      _ = 2 ^ m := by rw [h2m, mul_comm]
  have hlo1_lt : k₁ + llo * 2 ^ κ < 2 ^ m := by omega
  have hx₁_eq : x₁ = (k₁ + llo * 2 ^ κ) + 2 ^ m * lhi := by
    dsimp [x₁]; rw [hl_eq, h2m]; ring
  have hx₂_eq : x₂ = (k₁ + k₂ + llo * 2 ^ κ) + 2 ^ m * lhi := by
    dsimp [x₂]; rw [hl_eq, h2m]; ring
  have hx₁_mod : x₁ % 2 ^ m = k₁ + llo * 2 ^ κ := by
    rw [hx₁_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo1_lt]
  have hx₂_mod : x₂ % 2 ^ m = k₁ + k₂ + llo * 2 ^ κ := by
    rw [hx₂_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo2_lt]
  -- (1) Digit sum difference equals truncated digit sum difference
  have hs_eq : (digitSum 2 x₂ : ℝ) - (digitSum 2 x₁ : ℝ) =
      (digitSum 2 (x₂ % 2 ^ m) : ℝ) - (digitSum 2 (x₁ % 2 ^ m) : ℝ) := by
    rw [hx₁_eq, hx₂_eq, digitSum_add_mul_pow (by norm_num) m lhi _ hlo1_lt,
      digitSum_add_mul_pow (by norm_num) m lhi _ hlo2_lt,
      ← hx₁_eq, ← hx₂_eq, hx₁_mod, hx₂_mod]
    push_cast; ring
  -- (2) Linear phase difference equals truncated linear phase difference
  have hlin_eq : (x₂ : ℝ) - (x₁ : ℝ) = ((x₂ % 2 ^ m : ℕ) : ℝ) - ((x₁ % 2 ^ m : ℕ) : ℝ) := by
    rw [hx₁_mod, hx₂_mod]; dsimp [x₁, x₂]; push_cast; ring
  -- (3) Borrow count difference equals truncated borrow count difference
  have hbor_eq : (borrowCount N L x₂ : ℝ) - (borrowCount N L x₁ : ℝ) =
      (borrowCount N L (x₂ % 2 ^ m) : ℝ) - (borrowCount N L (x₁ % 2 ^ m) : ℝ) := by
    -- Show that for j < m, x_i % 2^j = (x_i % 2^m) % 2^j, and for j ≥ m,
    -- (N % 2^j < x₂ % 2^j ↔ N % 2^j < x₁ % 2^j) AND (N % 2^j < (x₂%2^m) % 2^j ↔ N % 2^j < (x₁%2^m) % 2^j)!
    have hcomp_m : (N % 2 ^ m < x₂ % 2 ^ m) ↔ (N % 2 ^ m < x₁ % 2 ^ m) := by
      rw [hx₁_mod, hx₂_mod]
      have hqN_def : N % 2 ^ m = qN * 2 ^ κ + (N % 2 ^ m) % 2 ^ κ := by
        have h := Nat.div_add_mod (N % 2 ^ m) (2 ^ κ)
        change 2 ^ κ * qN + N % 2 ^ m % 2 ^ κ = N % 2 ^ m at h
        rw [mul_comm] at h; omega
      have hrem_lt : (N % 2 ^ m) % 2 ^ κ < 2 ^ κ := Nat.mod_lt _ (by positivity)
      by_cases hlt : llo < qN
      · have hllo_le_q : llo + 2 ≤ qN := by omega
        have h1 : k₁ + k₂ + llo * 2 ^ κ < N % 2 ^ m := by
          have hmul : (llo + 2) * 2 ^ κ ≤ qN * 2 ^ κ := Nat.mul_le_mul_right _ hllo_le_q
          have hexp : (llo + 2) * 2 ^ κ = llo * 2 ^ κ + 2 ^ κ + 2 ^ κ := by ring
          omega
        have h2 : k₁ + llo * 2 ^ κ < N % 2 ^ m := by omega
        constructor <;> intro h <;> omega
      · have hq_lt : qN + 1 ≤ llo := by omega
        have h1 : N % 2 ^ m < k₁ + llo * 2 ^ κ := by
          have hmul : (qN + 1) * 2 ^ κ ≤ llo * 2 ^ κ := Nat.mul_le_mul_right _ hq_lt
          have hexp : (qN + 1) * 2 ^ κ = qN * 2 ^ κ + 2 ^ κ := by ring
          omega
        have h2 : N % 2 ^ m < k₁ + k₂ + llo * 2 ^ κ := by omega
        constructor <;> intro h <;> omega
    have hdiff_j : ∀ j ∈ Finset.Ico 1 L,
        ((if N % 2 ^ j < x₂ % 2 ^ j then (1 : ℝ) else 0) -
         (if N % 2 ^ j < x₁ % 2 ^ j then (1 : ℝ) else 0)) =
        ((if N % 2 ^ j < (x₂ % 2 ^ m) % 2 ^ j then (1 : ℝ) else 0) -
         (if N % 2 ^ j < (x₁ % 2 ^ m) % 2 ^ j then (1 : ℝ) else 0)) := by
      intro j _
      by_cases hj : j ≤ m
      · have hdvd : 2 ^ j ∣ 2 ^ m := Nat.pow_dvd_pow 2 hj
        rw [Nat.mod_mod_of_dvd x₂ hdvd, Nat.mod_mod_of_dvd x₁ hdvd]
      · have hmj : m < j := by omega
        have hdvd : 2 ^ m ∣ 2 ^ j := Nat.pow_dvd_pow 2 (le_of_lt hmj)
        have hpow_j : 2 ^ j = 2 ^ m * 2 ^ (j - m) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hmj)]
        have hdecomp : ∀ a : ℕ, a % 2 ^ j = a % 2 ^ m + 2 ^ m * ((a / 2 ^ m) % 2 ^ (j - m)) := fun a => by
          have hdiv : a % 2 ^ j = (a % 2 ^ j) % 2 ^ m + 2 ^ m * ((a % 2 ^ j) / 2 ^ m) := by
            have := Nat.div_add_mod (a % 2 ^ j) (2 ^ m); omega
          rw [Nat.mod_mod_of_dvd a hdvd] at hdiv
          have hq : (a % 2 ^ j) / 2 ^ m = (a / 2 ^ m) % 2 ^ (j - m) := by
            rw [hpow_j, Nat.mod_mul_right_div_self]
          rw [hq] at hdiv; exact hdiv
        have hlhs_iff : (N % 2 ^ j < x₂ % 2 ^ j) ↔ (N % 2 ^ j < x₁ % 2 ^ j) := by
          have hq_eq : x₁ / 2 ^ m = x₂ / 2 ^ m := by
            have h1' : x₁ / 2 ^ m = lhi := by
              rw [hx₁_eq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo1_lt, zero_add]
            have h2' : x₂ / 2 ^ m = lhi := by
              rw [hx₂_eq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo2_lt, zero_add]
            rw [h1', h2']
          rw [hdecomp x₁, hdecomp x₂, hdecomp N, hq_eq]
          set qx := (x₂ / 2 ^ m) % 2 ^ (j - m)
          set qn := (N / 2 ^ m) % 2 ^ (j - m)
          have hxm1 : x₁ % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
          have hxm2 : x₂ % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
          have hNm : N % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
          by_cases hqq : qn < qx
          · have hmul : 2 ^ m * (qn + 1) ≤ 2 ^ m * qx := Nat.mul_le_mul_left _ hqq
            have hexp : 2 ^ m * (qn + 1) = 2 ^ m * qn + 2 ^ m := by ring
            constructor <;> intro _ <;> omega
          · by_cases hqq2 : qx < qn
            · have hmul : 2 ^ m * (qx + 1) ≤ 2 ^ m * qn := Nat.mul_le_mul_left _ hqq2
              have hexp : 2 ^ m * (qx + 1) = 2 ^ m * qx + 2 ^ m := by ring
              constructor <;> intro _ <;> omega
            · have heq : qn = qx := by omega
              rw [heq]; constructor <;> intro h
              · exact hcomp_m.1 (by omega) |> fun h' => by omega
              · exact hcomp_m.2 (by omega) |> fun h' => by omega
        -- Second show RHS = 0 similarly (quotient of x_i % 2^m by 2^m is 0 for both!)
        have hrhs_iff : (N % 2 ^ j < (x₂ % 2 ^ m) % 2 ^ j) ↔ (N % 2 ^ j < (x₁ % 2 ^ m) % 2 ^ j) := by
          have hlt2j : x₂ % 2 ^ m < 2 ^ j := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (le_of_lt hmj))
          have hlt1j : x₁ % 2 ^ m < 2 ^ j := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (le_of_lt hmj))
          rw [Nat.mod_eq_of_lt hlt2j, Nat.mod_eq_of_lt hlt1j]
          by_cases hNge : 2 ^ m ≤ N % 2 ^ j
          · have hxm1 : x₁ % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
            have hxm2 : x₂ % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
            constructor <;> intro h <;> omega
          · have hNeq : N % 2 ^ j = N % 2 ^ m := by
              have h1 : (N % 2 ^ j) % 2 ^ m = N % 2 ^ m := Nat.mod_mod_of_dvd N hdvd
              have h2 : (N % 2 ^ j) % 2 ^ m = N % 2 ^ j := Nat.mod_eq_of_lt (by omega)
              omega
            rw [hNeq]; exact hcomp_m
        by_cases h1 : N % 2 ^ j < x₁ % 2 ^ j <;> by_cases h2 : N % 2 ^ j < (x₁ % 2 ^ m) % 2 ^ j <;>
          simp [h1, h2, hlhs_iff.2, hrhs_iff.2, mt hlhs_iff.1, mt hrhs_iff.1]
    unfold borrowCount
    push_cast
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hdiff_j
  -- Combine (1), (2), (3) via eC_sub
  change g x₂ * starRingEnd ℂ (g x₁) = g (x₂ % 2 ^ m) * starRingEnd ℂ (g (x₁ % 2 ^ m))
  unfold g gMR15
  rw [← eC_sub, ← eC_sub]
  congr 1
  have hcomb : (β * (digitSum 2 x₂ : ℝ) + γ * (borrowCount N L x₂ : ℝ) + ϑ * (x₂ : ℝ)) -
      (β * (digitSum 2 x₁ : ℝ) + γ * (borrowCount N L x₁ : ℝ) + ϑ * (x₁ : ℝ)) =
      β * ((digitSum 2 x₂ : ℝ) - (digitSum 2 x₁ : ℝ)) +
      γ * ((borrowCount N L x₂ : ℝ) - (borrowCount N L x₁ : ℝ)) +
      ϑ * ((x₂ : ℝ) - (x₁ : ℝ)) := by ring
  rw [hcomb, hs_eq, hbor_eq, hlin_eq]; ring

end CarryPropertyMR15

/-! ## 4. Lemma `pvtm-lem:tm` (b): Entrywise `2 × 2` transfer-matrix domination and `1ᵀ M̄^k 1 ≤ 2 λ^k` -/

section TransferMatrix2x2

/-- Column `ℓ¹`-norm `‖A‖_{1→1} = max_c ∑_{c'} ‖A_{c', c}‖` for `2 × 2` complex matrices. -/
noncomputable def colL1Norm (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  max (∑ r : Fin 2, ‖A r 0‖) (∑ r : Fin 2, ‖A r 1‖)

/-- Sum of all entries `1ᵀ M 1` of a `2 × 2` real matrix. -/
def entrySum (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ r : Fin 2, ∑ c : Fin 2, M r c

lemma entrywise_mul_dom {A B : Matrix (Fin 2) (Fin 2) ℂ} {M N : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ r c, ‖A r c‖ ≤ M r c) (hB : ∀ r c, ‖B r c‖ ≤ N r c)
    (hM : ∀ r c, 0 ≤ M r c) (hN : ∀ r c, 0 ≤ N r c) :
    ∀ r c, ‖(A * B) r c‖ ≤ (M * N) r c := by
  intro r c
  simp only [Matrix.mul_apply]
  calc ‖∑ k : Fin 2, A r k * B k c‖
      ≤ ∑ k : Fin 2, ‖A r k * B k c‖ := norm_sum_le _ _
    _ = ∑ k : Fin 2, ‖A r k‖ * ‖B k c‖ := by simp_rw [norm_mul]
    _ ≤ ∑ k : Fin 2, M r k * N k c :=
        Finset.sum_le_sum fun k _ => mul_le_mul (hA r k) (hB k c) (norm_nonneg _) (hM r k)

lemma entrywise_prod_dom :
    ∀ (L : List (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℝ)),
      (∀ p ∈ L, ∀ r c, ‖p.1 r c‖ ≤ p.2 r c) →
      (∀ p ∈ L, ∀ r c, 0 ≤ p.2 r c) →
      (∀ r c, ‖(L.map Prod.fst).prod r c‖ ≤ (L.map Prod.snd).prod r c) ∧
      (∀ r c, 0 ≤ (L.map Prod.snd).prod r c)
  | [], _, _ => by
    constructor <;> intro r c
    · by_cases h : r = c <;> simp [h]
    · by_cases h : r = c <;> simp [h]
  | p :: tl, hdom, hnn => by
    simp only [List.map_cons, List.prod_cons]
    have hih := entrywise_prod_dom tl
      (fun q hq => hdom q (List.mem_cons_of_mem p hq))
      (fun q hq => hnn q (List.mem_cons_of_mem p hq))
    have hp_dom := hdom p (List.mem_cons_self ..)
    have hp_nn := hnn p (List.mem_cons_self ..)
    refine ⟨entrywise_mul_dom hp_dom hih.1 hp_nn hih.2, fun r c => ?_⟩
    simp only [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hp_nn r k) (hih.2 k c)

/-- **Paper D10 Lemma `pvtm-lem:tm` (b), Part 1 (entrywise domination)**:
`‖∏ T_i‖_{1→1} ≤ 1ᵀ (∏ M_i) 1`. -/
theorem pvtm_lem_tm_b_dom (L : List (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℝ))
    (hdom : ∀ p ∈ L, ∀ r c, ‖p.1 r c‖ ≤ p.2 r c)
    (hnn : ∀ p ∈ L, ∀ r c, 0 ≤ p.2 r c) :
    colL1Norm (L.map Prod.fst).prod ≤ entrySum (L.map Prod.snd).prod := by
  have ⟨hd, hpos⟩ := entrywise_prod_dom L hdom hnn
  unfold colL1Norm entrySum
  have hcol : ∀ c : Fin 2, ∑ r : Fin 2, ‖(L.map Prod.fst).prod r c‖ ≤
      ∑ r : Fin 2, ∑ c' : Fin 2, (L.map Prod.snd).prod r c' := by
    intro c
    calc ∑ r : Fin 2, ‖(L.map Prod.fst).prod r c‖
        ≤ ∑ r : Fin 2, (L.map Prod.snd).prod r c := Finset.sum_le_sum fun r _ => hd r c
      _ ≤ ∑ r : Fin 2, ∑ c' : Fin 2, (L.map Prod.snd).prod r c' :=
          Finset.sum_le_sum fun r _ =>
            Finset.single_le_sum (f := fun c' => (L.map Prod.snd).prod r c')
              (fun c' _ => hpos r c') (Finset.mem_univ c)
  exact max_le (hcol 0) (hcol 1)

/-- **Paper D10 Lemma `pvtm-lem:tm` (b), Part 2**: For any nonnegative `2 × 2` matrix `Mbar`
whose column sums are at most `λ ≥ 0`, `1ᵀ Mbar^k 1 ≤ 2 * λ^k` for all `k : ℕ`. -/
theorem pvtm_lem_tm_b_pow (Mbar : Matrix (Fin 2) (Fin 2) ℝ) {lam : ℝ}
    (hnn : ∀ r c, 0 ≤ Mbar r c) (hlam : 0 ≤ lam)
    (hcol : ∀ c : Fin 2, ∑ r : Fin 2, Mbar r c ≤ lam) (k : ℕ) :
    entrySum (Mbar ^ k) ≤ 2 * lam ^ k := by
  have hcol_pow : ∀ n : ℕ, (∀ r c, 0 ≤ (Mbar ^ n) r c) ∧ ∀ c : Fin 2, ∑ r : Fin 2, (Mbar ^ n) r c ≤ lam ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun r c => by by_cases h : r = c <;> simp [h], fun c => ?_⟩
      fin_cases c <;> simp
    | succ n ih =>
      rw [pow_succ']
      refine ⟨fun r c => ?_, fun c => ?_⟩
      · simp only [Matrix.mul_apply]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hnn r j) (ih.1 j c)
      · calc ∑ r : Fin 2, (Mbar * Mbar ^ n) r c
            = ∑ r : Fin 2, ∑ j : Fin 2, Mbar r j * (Mbar ^ n) j c := by simp only [Matrix.mul_apply]
          _ = ∑ j : Fin 2, (∑ r : Fin 2, Mbar r j) * (Mbar ^ n) j c := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ j : Fin 2, lam * (Mbar ^ n) j c :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (ih.1 j c)
          _ = lam * ∑ j : Fin 2, (Mbar ^ n) j c := (Finset.mul_sum _ _ _).symm
          _ ≤ lam * lam ^ n := mul_le_mul_of_nonneg_left (ih.2 c) hlam
          _ = lam ^ (n + 1) := (pow_succ' lam n).symm
  unfold entrySum
  have h0 := (hcol_pow k).2 0
  have h1 := (hcol_pow k).2 1
  simp only [Fin.sum_univ_two] at h0 h1 ⊢
  linarith

end TransferMatrix2x2

/-! ## 5. Lemma `pvtm-lem:div`: Elementary divisor moments (via `D8DivMoments`) -/

/-- **Paper D10 Lemma `pvtm-lem:div`**: `τ(k)² ≤ τ₄(k)`, `τ(k)⁴ ≤ τ₁₆(k)`, and
`∑_{k ≤ y} τ_r(k) ≤ y (ln y + r - 1)^(r - 1) / (r - 1)!` for all `r ≥ 1`, `y ≥ 1`. -/
theorem pvtm_lem_div :
    (∀ k : ℕ, (DigitSums.D8DivMoments.tauk 2 k) ^ 2 ≤ DigitSums.D8DivMoments.tauk 4 k) ∧
    (∀ k : ℕ, (DigitSums.D8DivMoments.tauk 2 k) ^ 4 ≤ DigitSums.D8DivMoments.tauk 16 k) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ y : ℝ, 1 ≤ y →
      (∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, (DigitSums.D8DivMoments.tauk r k : ℝ)) ≤
        y * (Real.log y + r - 1) ^ (r - 1) / ((r - 1).factorial : ℝ)) :=
  ⟨DigitSums.D8DivMoments.tau_sq_le_tauk_four,
   DigitSums.D8DivMoments.tau_pow_four_le_tauk_sixteen,
   fun _ hr _ hy => DigitSums.D8DivMoments.sum_tauk_le hr hy⟩

/-! ## 6. Lemma `pvsf-lem:sync_inv` (ii): Bit-complement involution and phase pairing -/

section BitComplementInvolution

/-- Bit-complement involution `ι(c)_i = (∑_j V_{i,j}) - 1 - c_i` on carry states `ℤ^t`. -/
def carryInv {t D : ℕ} (V : Fin t → Fin D → ℤ) (c : Fin t → ℤ) : Fin t → ℤ :=
  fun i => (∑ j : Fin D, V i j) - 1 - c i

/-- **Paper D10 Lemma `pvsf-lem:sync_inv` (ii)**:
1. `ι` is an involution (`ι (ι c) = c`);
2. If `c_i + ∑_j V_{i,j} ε_j = 2 c'_i + b_i` for all `i`, then with `ε*_j = 1 - ε_j`,
   `ι(c)_i + ∑_j V_{i,j} ε*_j = 2 ι(c')_i + (1 - b_i)`;
3. The paired transition phase satisfies `e(∑_i γ_i (1 - b_i)) = e(∑_i γ_i) * e(- ∑_i γ_i b_i)`. -/
theorem pvsf_lem_sync_inv_ii {t D : ℕ} (V : Fin t → Fin D → ℤ) :
    (∀ c : Fin t → ℤ, carryInv V (carryInv V c) = c) ∧
    (∀ (c c' b : Fin t → ℤ) (ε : Fin D → ℤ),
      (∀ i, c i + ∑ j, V i j * ε j = 2 * c' i + b i) →
      ∀ i, carryInv V c i + ∑ j, V i j * (1 - ε j) = 2 * carryInv V c' i + (1 - b i)) ∧
    (∀ (γ : Fin t → ℝ) (b : Fin t → ℤ),
      eC (∑ i : Fin t, γ i * (1 - (b i : ℝ))) =
      eC (∑ i : Fin t, γ i) * eC (-(∑ i : Fin t, γ i * (b i : ℝ)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c; funext i; unfold carryInv; ring
  · intro c c' b ε htrans i
    unfold carryInv
    have hsum : ∑ j : Fin D, V i j * (1 - ε j) =
        (∑ j : Fin D, V i j) - ∑ j : Fin D, V i j * ε j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    have hi := htrans i
    linarith
  · intro γ b
    rw [← eC_add]
    congr 1
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

end BitComplementInvolution

/-! ## 7. Lemma `pvsf-lem:unit_step_pair`: Universal base-`g` unit-step two-pair carry isolation -/

section UnitStepTwoPair

private lemma exists_mul_mod_eq {M p : ℕ} (hM : 0 < M) (hcop : Nat.Coprime p M) (target : ℕ) :
    ∃ t < M, (p * t) % M = target % M := by
  have hinj : Function.Injective (fun x : Fin M => (⟨(p * x.1) % M, Nat.mod_lt _ hM⟩ : Fin M)) := by
    intro a b hab
    have hmod : p * a.1 ≡ p * b.1 [MOD M] := by
      change (p * a.1) % M = (p * b.1) % M
      exact congrArg Fin.val hab
    have hab_mod : a.1 ≡ b.1 [MOD M] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
    have heq : a.1 = b.1 := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at hab_mod
      exact hab_mod
    exact Fin.ext heq
  have hsurj := Finite.surjective_of_injective hinj
  obtain ⟨t, ht⟩ := hsurj ⟨target % M, Nat.mod_lt _ hM⟩
  exact ⟨t.1, t.2, congrArg Fin.val ht⟩

private lemma card_mod_shift_ge {M p b : ℕ} (hM : 0 < M) (hcop : Nat.Coprime p M) (hp : p ≤ M) :
    ((Finset.range M).filter (fun y => M - p ≤ (p * y + b) % M)).card = p := by
  let f : Fin M → Fin M := fun y => ⟨(p * y.1 + b) % M, Nat.mod_lt _ hM⟩
  have hinj : Function.Injective f := by
    intro y₁ y₂ hy
    have h1 : p * y₁.1 + b ≡ p * y₂.1 + b [MOD M] := congrArg Fin.val hy
    have h2 : p * y₁.1 ≡ p * y₂.1 [MOD M] := Nat.ModEq.add_right_cancel' b h1
    have h3 : y₁.1 ≡ y₂.1 [MOD M] := Nat.ModEq.cancel_left_of_coprime hcop.symm h2
    rw [Nat.ModEq, Nat.mod_eq_of_lt y₁.2, Nat.mod_eq_of_lt y₂.2] at h3
    exact Fin.ext h3
  have hsurj := Finite.surjective_of_injective hinj
  have hbij : ((Finset.range M).filter (fun y => M - p ≤ (p * y + b) % M)).card =
      (Finset.Ico (M - p) M).card := by
    refine Finset.card_bij (fun y _ => (p * y + b) % M) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hy ⊢
      exact ⟨hy.2, Nat.mod_lt _ hM⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hy₁ hy₂
      exact congrArg Fin.val (hinj (Fin.ext heq) : (⟨y₁, hy₁.1⟩ : Fin M) = ⟨y₂, hy₂.1⟩)
    · intro r hr
      simp only [Finset.mem_Ico] at hr
      obtain ⟨y, hy⟩ := hsurj ⟨r, hr.2⟩
      have hy' : (p * y.1 + b) % M = r := congrArg Fin.val hy
      exact ⟨y.1, Finset.mem_filter.2 ⟨Finset.mem_range.2 y.2, by rw [hy']; exact hr.1⟩, hy'⟩
  rw [hbij, Nat.card_Ico]; omega

set_option maxHeartbeats 400000 in
/-- **Paper D10 Lemma `pvsf-lem:unit_step_pair`**: For any base `g ≥ 2`, `1 ≤ p₁ < p₂` with
`gcd(p₁ * p₂, g) = 1`, `m` with `g^m ≥ p₂ + 1`, `B = m + 3`, any offsets `b₁, b₂`, and
incoming carries `c₁, c₂`, with `X_j(y) = p_j * y + b_j + c_j` and
`Ψ(y) = (s_g(X_1(y) mod g^B) : ℤ) - (s_g(X_2(y) mod g^B) : ℤ)`,
there exist disjoint pairs `{y_A, y_A + 1}` and `{y_B, y_B + 1}` in `[0, g^B)` with
identical outgoing carries at `g^B` for both `j ∈ {1, 2}` AND
`(Ψ(y_B + 1) - Ψ(y_B)) - (Ψ(y_A + 1) - Ψ(y_A)) = g - 1`. -/
theorem pvsf_lem_unit_step_pair {g p₁ p₂ m : ℕ} (hg : 2 ≤ g) (hp₁ : 1 ≤ p₁) (hp12 : p₁ < p₂)
    (hcop : Nat.Coprime (p₁ * p₂) g) (hm : p₂ + 1 ≤ g ^ m)
    (b₁ b₂ c₁ c₂ : ℕ) :
    let B := m + 3
    let X₁ := fun y => p₁ * y + b₁ + c₁
    let X₂ := fun y => p₂ * y + b₂ + c₂
    let Ψ : ℕ → ℤ := fun y =>
      (digitSum g (X₁ y % g ^ B) : ℤ) - (digitSum g (X₂ y % g ^ B) : ℤ)
    ∃ yA yB : ℕ,
      yA + 1 < g ^ B ∧ yB + 1 < g ^ B ∧
      (yA + 1 < yB ∨ yB + 1 < yA) ∧
      X₁ (yA + 1) / g ^ B = X₁ yA / g ^ B ∧
      X₂ (yA + 1) / g ^ B = X₂ yA / g ^ B ∧
      X₁ (yB + 1) / g ^ B = X₁ yB / g ^ B ∧
      X₂ (yB + 1) / g ^ B = X₂ yB / g ^ B ∧
      (Ψ (yB + 1) - Ψ yB) - (Ψ (yA + 1) - Ψ yA) = (g : ℤ) - 1 := by
  intro B X₁ X₂ Ψ
  have hcop1 : Nat.Coprime p₁ g := Nat.Coprime.coprime_mul_right hcop
  have hcop2 : Nat.Coprime p₂ g := Nat.Coprime.coprime_mul_left hcop
  have hgm_pos : 0 < g ^ m := by positivity
  -- Step 1: Existence of y₀ < g^m with X₁(y₀) % g^m < g^m - p₁ and X₂(y₀) % g^m ≥ g^m - p₂
  set S₁ := (Finset.range (g ^ m)).filter (fun y => g ^ m - p₁ ≤ X₁ y % g ^ m)
  set S₂ := (Finset.range (g ^ m)).filter (fun y => g ^ m - p₂ ≤ X₂ y % g ^ m)
  have hS₁ : S₁.card = p₁ := by
    have heq : S₁ = (Finset.range (g ^ m)).filter (fun y => g ^ m - p₁ ≤ (p₁ * y + (b₁ + c₁)) % g ^ m) := by
      refine Finset.filter_congr fun y _ => ?_; dsimp [X₁]; rw [add_assoc]
    rw [heq]; exact card_mod_shift_ge hgm_pos (hcop1.pow_right m) (by omega)
  have hS₂ : S₂.card = p₂ := by
    have heq : S₂ = (Finset.range (g ^ m)).filter (fun y => g ^ m - p₂ ≤ (p₂ * y + (b₂ + c₂)) % g ^ m) := by
      refine Finset.filter_congr fun y _ => ?_; dsimp [X₂]; rw [add_assoc]
    rw [heq]; exact card_mod_shift_ge hgm_pos (hcop2.pow_right m) (by omega)
  have hdiff_ne : (S₂ \ S₁).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : S₂ ⊆ S₁ := Finset.sdiff_eq_empty_iff_subset.1 hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨y₀, hy₀⟩ := hdiff_ne
  rw [Finset.mem_sdiff] at hy₀
  have hy₀_lt : y₀ < g ^ m := Finset.mem_range.1 (Finset.mem_filter.1 hy₀.1).1
  have hy₀_X2 : g ^ m - p₂ ≤ X₂ y₀ % g ^ m := (Finset.mem_filter.1 hy₀.1).2
  have hy₀_X1 : X₁ y₀ % g ^ m < g ^ m - p₁ := by
    by_contra hge; exact hy₀.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hy₀_lt, not_lt.1 hge⟩)
  -- Step 2: Select tA, tB < g^2 with Z₂(tA) % g^2 = 0 and Z₂(tB) % g^2 = g - 1
  set z0 := X₂ y₀ / g ^ m
  have hg2_pos : 0 < g ^ 2 := by positivity
  have hcop2_g2 : Nat.Coprime p₂ (g ^ 2) := hcop2.pow_right 2
  obtain ⟨tA, htA_lt, htA_mod⟩ := exists_mul_mod_eq hg2_pos hcop2_g2 (g ^ 2 - z0 % g ^ 2)
  obtain ⟨tB, htB_lt, htB_mod⟩ := exists_mul_mod_eq hg2_pos hcop2_g2 (g ^ 2 + (g - 1) - z0 % g ^ 2)
  have hZA_mod : (z0 + p₂ * tA) % g ^ 2 = 0 := by
    rw [Nat.add_mod, htA_mod, ← Nat.add_mod]
    have h1 : z0 % g ^ 2 + (g ^ 2 - z0 % g ^ 2) = g ^ 2 := by
      have := Nat.mod_lt z0 hg2_pos; omega
    have h2 : z0 + (g ^ 2 - z0 % g ^ 2) = (z0 / g ^ 2 + 1) * g ^ 2 := by
      have := Nat.div_add_mod z0 (g ^ 2); nlinarith
    rw [h2, Nat.mul_mod_left]
  have hZB_mod : (z0 + p₂ * tB) % g ^ 2 = g - 1 := by
    rw [Nat.add_mod, htB_mod, ← Nat.add_mod]
    have h1 : z0 % g ^ 2 < g ^ 2 := Nat.mod_lt z0 hg2_pos
    have h2 : z0 + (g ^ 2 + (g - 1) - z0 % g ^ 2) = (g - 1) + (z0 / g ^ 2 + 1) * g ^ 2 := by
      have hdiv := Nat.div_add_mod z0 (g ^ 2)
      have hexp : (z0 / g ^ 2 + 1) * g ^ 2 = g ^ 2 * (z0 / g ^ 2) + g ^ 2 := by ring
      omega
    have hgm1 : g - 1 < g ^ 2 := by
      have : g ≤ g ^ 2 := by nlinarith
      omega
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgm1]
  have htAB_ne : tA ≠ tB := by
    intro h; subst h; rw [hZA_mod] at hZB_mod; omega
  set yA := y₀ + tA * g ^ m
  set yB := y₀ + tB * g ^ m
  have hy_lt : ∀ t < g ^ 2, y₀ + t * g ^ m + 1 < g ^ B := by
    intro t ht
    have hB : g ^ B = g ^ 3 * g ^ m := by dsimp [B]; rw [add_comm, pow_add]
    have h1 : t + 1 ≤ g ^ 2 := by omega
    have h2 : (t + 1) * g ^ m ≤ g ^ 2 * g ^ m := Nat.mul_le_mul_right _ h1
    have h3 : g ^ 2 * g ^ m < g ^ 3 * g ^ m := by
      have : g ^ 2 < g ^ 3 := by
        rw [pow_succ]; nlinarith
      exact Nat.mul_lt_mul_of_pos_right this hgm_pos
    rw [hB]; linarith
  have hdisj : yA + 1 < yB ∨ yB + 1 < yA := by
    have hgm2 : 2 ≤ g ^ m := by omega
    rcases lt_or_gt_of_ne htAB_ne with h | h
    · left
      have h1 : (tA + 1) * g ^ m ≤ tB * g ^ m := Nat.mul_le_mul_right _ h
      have h2 : (tA + 1) * g ^ m = tA * g ^ m + g ^ m := by ring
      dsimp [yA, yB]; omega
    · right
      have h1 : (tB + 1) * g ^ m ≤ tA * g ^ m := Nat.mul_le_mul_right _ h
      have h2 : (tB + 1) * g ^ m = tB * g ^ m + g ^ m := by ring
      dsimp [yA, yB]; omega
  -- Step 3: Chain 1 for ANY t
  have hchain1 : ∀ t : ℕ,
      X₁ (y₀ + t * g ^ m + 1) / g ^ B = X₁ (y₀ + t * g ^ m) / g ^ B ∧
      (digitSum g (X₁ (y₀ + t * g ^ m + 1) % g ^ B) : ℤ) -
      (digitSum g (X₁ (y₀ + t * g ^ m) % g ^ B) : ℤ) =
        (digitSum g (X₁ y₀ % g ^ m + p₁) : ℤ) - (digitSum g (X₁ y₀ % g ^ m) : ℤ) := by
    intro t
    have hB_pow : g ^ B = g ^ m * g ^ 3 := by dsimp [B]; rw [pow_add]
    set x := X₁ (y₀ + t * g ^ m)
    have hx_eq : x = X₁ y₀ + p₁ * t * g ^ m := by dsimp [x, X₁]; ring
    have hx1_eq : X₁ (y₀ + t * g ^ m + 1) = x + p₁ := by dsimp [x, X₁]; ring
    have hx_mod_m : x % g ^ m = X₁ y₀ % g ^ m := by
      rw [hx_eq, Nat.add_mul_mod_self_right]
    have hadd_lt : x % g ^ m + p₁ < g ^ m := by rw [hx_mod_m]; omega
    -- Write x = (x % g^m) + g^m * (x / g^m), then x + p₁ = (x % g^m + p₁) + g^m * (x / g^m)
    have hx_decomp : x = x % g ^ m + g ^ m * (x / g ^ m) := by
      have := Nat.div_add_mod x (g ^ m); omega
    have hx1_decomp : x + p₁ = (x % g ^ m + p₁) + g ^ m * (x / g ^ m) := by omega
    have hdiv_m_eq : (x + p₁) / g ^ m = x / g ^ m := by
      rw [hx1_decomp, Nat.add_mul_div_left _ _ hgm_pos, Nat.div_eq_of_lt hadd_lt, zero_add]
    have hdiv_B_eq : (x + p₁) / g ^ B = x / g ^ B := by
      rw [hB_pow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_m_eq]
    have hmod_B_x : x % g ^ B = x % g ^ m + g ^ m * ((x / g ^ m) % g ^ 3) := by
      have h1 := Nat.div_add_mod (x % g ^ B) (g ^ m)
      have hdvd : g ^ m ∣ g ^ B := Nat.pow_dvd_pow g (by dsimp [B]; omega)
      rw [Nat.mod_mod_of_dvd x hdvd] at h1
      have hq : (x % g ^ B) / g ^ m = (x / g ^ m) % g ^ 3 := by
        rw [hB_pow, Nat.mod_mul_right_div_self]
      rw [hq] at h1; omega
    have hmod_B_x1 : (x + p₁) % g ^ B = (x % g ^ m + p₁) + g ^ m * ((x / g ^ m) % g ^ 3) := by
      have h1 := Nat.div_add_mod ((x + p₁) % g ^ B) (g ^ m)
      have hdvd : g ^ m ∣ g ^ B := Nat.pow_dvd_pow g (by dsimp [B]; omega)
      rw [Nat.mod_mod_of_dvd (x + p₁) hdvd] at h1
      have hm1 : (x + p₁) % g ^ m = x % g ^ m + p₁ := by
        rw [hx1_decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hadd_lt]
      have hq : ((x + p₁) % g ^ B) / g ^ m = (x / g ^ m) % g ^ 3 := by
        rw [hB_pow, Nat.mod_mul_right_div_self, hdiv_m_eq]
      rw [hm1, hq] at h1; omega
    rw [hx1_eq]
    refine ⟨hdiv_B_eq, ?_⟩
    rw [hmod_B_x1, hmod_B_x,
      digitSum_add_mul_pow hg m _ _ hadd_lt,
      digitSum_add_mul_pow hg m _ _ (Nat.mod_lt x hgm_pos), hx_mod_m]
    push_cast; ring
  -- Step 4: Chain 2 for tA and tB
  have hchain2 : ∀ t : ℕ, ∀ r2 : ℕ, (z0 + p₂ * t) % g ^ 2 = r2 → r2 < g ^ 2 - 1 →
      X₂ (y₀ + t * g ^ m + 1) / g ^ B = X₂ (y₀ + t * g ^ m) / g ^ B ∧
      (digitSum g (X₂ (y₀ + t * g ^ m + 1) % g ^ B) : ℤ) -
      (digitSum g (X₂ (y₀ + t * g ^ m) % g ^ B) : ℤ) =
        ((digitSum g (X₂ y₀ % g ^ m + p₂ - g ^ m) : ℤ) - (digitSum g (X₂ y₀ % g ^ m) : ℤ)) +
        ((digitSum g (r2 + 1) : ℤ) - (digitSum g r2 : ℤ)) := by
    intro t r2 hr2 hr2_lt
    have hB_pow : g ^ B = g ^ m * g ^ 3 := by dsimp [B]; rw [pow_add]
    set x := X₂ (y₀ + t * g ^ m)
    have hx_eq : x = X₂ y₀ + p₂ * t * g ^ m := by dsimp [x, X₂]; ring
    have hx1_eq : X₂ (y₀ + t * g ^ m + 1) = x + p₂ := by dsimp [x, X₂]; ring
    have hx_mod_m : x % g ^ m = X₂ y₀ % g ^ m := by
      rw [hx_eq, Nat.add_mul_mod_self_right]
    have hx_div_m : x / g ^ m = z0 + p₂ * t := by
      rw [hx_eq, show p₂ * t * g ^ m = g ^ m * (p₂ * t) by ring,
        Nat.add_mul_div_left _ _ hgm_pos]
    set Z := z0 + p₂ * t
    have hr_lo_lt : x % g ^ m + p₂ - g ^ m < g ^ m := by
      have : x % g ^ m < g ^ m := Nat.mod_lt x hgm_pos
      omega
    have hr_ge : g ^ m ≤ x % g ^ m + p₂ := by rw [hx_mod_m]; omega
    have hx1_decomp : x + p₂ = (x % g ^ m + p₂ - g ^ m) + g ^ m * (Z + 1) := by
      have h1 := Nat.div_add_mod x (g ^ m)
      rw [hx_div_m] at h1
      have : g ^ m * (Z + 1) = g ^ m * Z + g ^ m := by ring
      omega
    have hx1_div_m : (x + p₂) / g ^ m = Z + 1 := by
      rw [hx1_decomp, Nat.add_mul_div_left _ _ hgm_pos, Nat.div_eq_of_lt hr_lo_lt, zero_add]
    have hx1_mod_m : (x + p₂) % g ^ m = x % g ^ m + p₂ - g ^ m := by
      rw [hx1_decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lo_lt]
    -- Since Z % g^2 = r2 < g^2 - 1, Z + 1 has the SAME quotient mod g^2 (and hence mod g^3)!
    have hZ_decomp : Z = r2 + g ^ 2 * (Z / g ^ 2) := by
      have := Nat.div_add_mod Z (g ^ 2); rw [hr2] at this; omega
    have hZ1_decomp : Z + 1 = (r2 + 1) + g ^ 2 * (Z / g ^ 2) := by omega
    have hZ_div_g2 : (Z + 1) / g ^ 2 = Z / g ^ 2 := by
      rw [hZ1_decomp, Nat.add_mul_div_left _ _ hg2_pos, Nat.div_eq_of_lt (by omega), zero_add]
    have hZ_div_g3 : (Z + 1) / g ^ 3 = Z / g ^ 3 := by
      rw [show g ^ 3 = g ^ 2 * g by ring, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hZ_div_g2]
    have hdiv_B_eq : (x + p₂) / g ^ B = x / g ^ B := by
      rw [hB_pow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hx1_div_m, hx_div_m, hZ_div_g3]
    -- Mod g^3 decomposition of Z and Z + 1
    have hZ_mod3 : Z % g ^ 3 = r2 + g ^ 2 * ((Z / g ^ 2) % g) := by
      have h1 := Nat.div_add_mod (Z % g ^ 3) (g ^ 2)
      have hdvd : g ^ 2 ∣ g ^ 3 := Nat.pow_dvd_pow g (by norm_num)
      rw [Nat.mod_mod_of_dvd Z hdvd, hr2] at h1
      have hq : (Z % g ^ 3) / g ^ 2 = (Z / g ^ 2) % g := by
        rw [show g ^ 3 = g ^ 2 * g by ring, Nat.mod_mul_right_div_self]
      rw [hq] at h1; omega
    have hZ1_mod3 : (Z + 1) % g ^ 3 = (r2 + 1) + g ^ 2 * ((Z / g ^ 2) % g) := by
      have h1 := Nat.div_add_mod ((Z + 1) % g ^ 3) (g ^ 2)
      have hdvd : g ^ 2 ∣ g ^ 3 := Nat.pow_dvd_pow g (by norm_num)
      rw [Nat.mod_mod_of_dvd (Z + 1) hdvd] at h1
      have hm1 : (Z + 1) % g ^ 2 = r2 + 1 := by
        rw [hZ1_decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hq : ((Z + 1) % g ^ 3) / g ^ 2 = (Z / g ^ 2) % g := by
        rw [show g ^ 3 = g ^ 2 * g by ring, Nat.mod_mul_right_div_self, hZ_div_g2]
      rw [hm1, hq] at h1; omega
    have hmod_B_x : x % g ^ B = x % g ^ m + g ^ m * (Z % g ^ 3) := by
      have h1 := Nat.div_add_mod (x % g ^ B) (g ^ m)
      have hdvd : g ^ m ∣ g ^ B := Nat.pow_dvd_pow g (by dsimp [B]; omega)
      rw [Nat.mod_mod_of_dvd x hdvd] at h1
      have hq : (x % g ^ B) / g ^ m = Z % g ^ 3 := by
        rw [hB_pow, Nat.mod_mul_right_div_self, hx_div_m]
      rw [hq] at h1; omega
    have hmod_B_x1 : (x + p₂) % g ^ B = (x % g ^ m + p₂ - g ^ m) + g ^ m * ((Z + 1) % g ^ 3) := by
      have h1 := Nat.div_add_mod ((x + p₂) % g ^ B) (g ^ m)
      have hdvd : g ^ m ∣ g ^ B := Nat.pow_dvd_pow g (by dsimp [B]; omega)
      rw [Nat.mod_mod_of_dvd (x + p₂) hdvd, hx1_mod_m] at h1
      have hq : ((x + p₂) % g ^ B) / g ^ m = (Z + 1) % g ^ 3 := by
        rw [hB_pow, Nat.mod_mul_right_div_self, hx1_div_m]
      rw [hq] at h1; omega
    rw [hx1_eq]
    refine ⟨hdiv_B_eq, ?_⟩
    rw [hmod_B_x1, hmod_B_x,
      digitSum_add_mul_pow hg m _ _ hr_lo_lt,
      digitSum_add_mul_pow hg m _ _ (Nat.mod_lt x hgm_pos),
      hZ1_mod3, hZ_mod3,
      digitSum_add_mul_pow hg 2 _ _ (by omega),
      digitSum_add_mul_pow hg 2 _ _ (by omega), hx_mod_m]
    push_cast; ring
  have hg2_gt : g + 1 ≤ g ^ 2 := by nlinarith
  have hc1A := hchain1 tA
  have hc1B := hchain1 tB
  have hc2A := hchain2 tA 0 hZA_mod (by omega)
  have hc2B := hchain2 tB (g - 1) hZB_mod (by omega)
  -- Digit sums at r2 = 0 (0 → 1) and r2 = g - 1 (g - 1 → g)
  have hds0 : digitSum g 0 = 0 := by simp [digitSum]
  have hds1 : digitSum g 1 = 1 := by
    have := digitSum_add_mul_base hg 0 1 (by omega)
    simpa [digitSum] using this
  have hds_gm1 : digitSum g (g - 1) = g - 1 := by
    have := digitSum_add_mul_base hg 0 (g - 1) (by omega)
    simpa [digitSum] using this
  have hds_g : digitSum g g = 1 := by
    have := digitSum_add_mul_base hg 1 0 (by omega)
    simpa [hds1] using this
  refine ⟨yA, yB, hy_lt tA htA_lt, hy_lt tB htB_lt, hdisj,
    hc1A.1, hc2A.1, hc1B.1, hc2B.1, ?_⟩
  dsimp only [Ψ]
  have hsubA : (digitSum g (X₁ (yA + 1) % g ^ B) : ℤ) - (digitSum g (X₂ (yA + 1) % g ^ B) : ℤ) -
      ((digitSum g (X₁ yA % g ^ B) : ℤ) - (digitSum g (X₂ yA % g ^ B) : ℤ)) =
      ((digitSum g (X₁ (yA + 1) % g ^ B) : ℤ) - (digitSum g (X₁ yA % g ^ B) : ℤ)) -
      ((digitSum g (X₂ (yA + 1) % g ^ B) : ℤ) - (digitSum g (X₂ yA % g ^ B) : ℤ)) := by ring
  have hsubB : (digitSum g (X₁ (yB + 1) % g ^ B) : ℤ) - (digitSum g (X₂ (yB + 1) % g ^ B) : ℤ) -
      ((digitSum g (X₁ yB % g ^ B) : ℤ) - (digitSum g (X₂ yB % g ^ B) : ℤ)) =
      ((digitSum g (X₁ (yB + 1) % g ^ B) : ℤ) - (digitSum g (X₁ yB % g ^ B) : ℤ)) -
      ((digitSum g (X₂ (yB + 1) % g ^ B) : ℤ) - (digitSum g (X₂ yB % g ^ B) : ℤ)) := by ring
  rw [hsubA, hsubB, hc1A.2, hc1B.2, hc2A.2, hc2B.2]
  rw [show (0 : ℕ) + 1 = 1 by rfl, show g - 1 + 1 = g by omega,
    hds0, hds1, hds_gm1, hds_g]
  have hcast : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
  push_cast
  rw [hcast]
  ring

end UnitStepTwoPair

end DigitSums.D10Rest

#print axioms DigitSums.D10Rest.pvw3_lem_params
#print axioms DigitSums.D10Rest.pvdv_lem_hyp_a
#print axioms DigitSums.D10Rest.pvdv_lem_hyp_b
#print axioms DigitSums.D10Rest.pvca_lem_carry_mr15
#print axioms DigitSums.D10Rest.pvtm_lem_tm_b_dom
#print axioms DigitSums.D10Rest.pvtm_lem_tm_b_pow
#print axioms DigitSums.D10Rest.pvtm_lem_div
#print axioms DigitSums.D10Rest.pvsf_lem_sync_inv_ii
#print axioms DigitSums.D10Rest.pvsf_lem_unit_step_pair
