/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L020 (Paper D5 `prime_plus_integer_every_n.tex`, remaining sections):
- Section 12.3 (`sec:e19-conj`):
  * `lem_e19_odd_No_bounds`: for `L ≥ 5` and `n ∈ [2^{L-1}, 2^L)`, `N_o = (n + 1) / 2` satisfies
    `n / 2 ≤ N_o`, `2^{L-2} ≤ N_o`, and `2^L ≤ 4 * N_o`.
  * `lem_e19_odd_stuck_tail`: for `L ≥ 542429` and `M = ⌈(L - 1) / 4⌉`, `exp(-(M - 1)/6) ≤ 1/32`.
  * `lem_e19_Zdelta_quadratic`: exact quadratic bound `4.02 (|d| + 1)^2 - 4.05 d^2 ≤ 542.70` for all `d : ℝ`.
  * `lem_e19_Zdelta_threshold`: for `L ≥ 542429` and `|d| ≤ (1/4) √(L ln L)`,
    `4.02 (|d| + 1)^2 ≤ 4.05 d^2 - L * ln 0.999`, `⌈(L - 1)/4⌉ - |d| - 1 ≥ L / 4.02`,
    and `0.999 / (16 √2) > 1 / 23`.
  * `prop_e19_active_rest_exp`: for `L ≥ 556` and `2^{-34} K^2 ≥ 11`,
    `L^{10} * exp(-2^{-34} K^2 (1 - 1.01 / L) ln L) ≤ L^{-0.98}`.
  * `thm_e19_conj_row_constants`: `1 / 24 < 1 / 23` and `1 / 24 < 0.35`, giving the `1/24`
    synthesis constant from Row 1 and Rows 2–5.
- Section 9.1 (`thm:f20-main`):
  * `thm_f20_main_prime_count`: from `sum ≥ n / (32 √L)` (from Row 1 `2^L / (32 √L)` or Rows 2–5
    `n / (20 √L)`) and `log p < L * ln 2 < 0.694 L`, deduces `count ≥ n / (23 L^{3/2})`.
- Section 10.4 (`sec:f21-uncond`, `thm:f21-Nmu` & `thm:f21-Npmu`):
  * `thm_f21_small_y_trivial`: for `0 ≤ y < 3000`, `1/2 < exp(-2^{-36} y)` and `1/2 < exp(-2^{-37} y)`.
  * `thm_f21_typeI_N1_bound`: for `y ≥ 3000`, `x = 2^y`, `1 ≤ t ≤ x^{2/5}`, `ρ = ⌊y/20⌋`,
    `8 * t * 2^{3 ρ} ≤ x / t - 1`.
-/
import Mathlib

set_option autoImplicit false

namespace DigitSums.D5Rest

open Real

/-! ## 1. Section 12.3 (`sec:e19-conj`): `lem:e19-odd`, `lem:e19-Zdelta`, `prop:e19-active`, `thm:e19-conj` -/

/-- **Paper: D5 §12.3, `lem:e19-odd` (`N_o` bounds)**:
For `L ≥ 5` and `n ∈ [2^{L-1}, 2^L)`, `N_o = (n + 1) / 2` satisfies `n / 2 ≤ N_o`,
`2^{L - 2} ≤ N_o`, and `2^L ≤ 4 * N_o`. -/
theorem lem_e19_odd_No_bounds {L n : ℕ} (hL : 5 ≤ L)
    (hn_lo : 2 ^ (L - 1) ≤ n) (hn_hi : n < 2 ^ L) :
    let No : ℕ := (n + 1) / 2
    (n : ℝ) / 2 ≤ (No : ℝ) ∧
    2 ^ (L - 2) ≤ No ∧
    2 ^ L ≤ 4 * No := by
  intro No
  have hpow1 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    conv_lhs => rw [show L - 1 = (L - 2) + 1 by omega]
    rw [pow_succ]; ring
  have hpow2 : 2 ^ L = 4 * 2 ^ (L - 2) := by
    conv_lhs => rw [show L = (L - 2) + 2 by omega]
    rw [pow_add]; ring
  have hNo_ge_n : n ≤ 2 * No := by dsimp [No]; omega
  have hNo_ge_pow : 2 ^ (L - 2) ≤ No := by dsimp [No]; omega
  refine ⟨?_, hNo_ge_pow, by omega⟩
  have hR : (n : ℝ) ≤ 2 * (No : ℝ) := by exact_mod_cast hNo_ge_n
  linarith

/-- **Paper: D5 §12.3, `lem:e19-Zdelta` (stuck-position tail bound)**:
For `L ≥ 542429` and `M = ⌈(L - 1 : ℝ) / 4⌉₊`, `exp(-((M : ℝ) - 1) / 6) ≤ 1 / 32`. -/
theorem lem_e19_odd_stuck_tail {L : ℕ} (hL : 542429 ≤ L) :
    let M : ℕ := ⌈((L : ℝ) - 1) / 4⌉₊
    Real.exp (-(((M : ℝ) - 1) / 6)) ≤ 1 / 32 := by
  intro M
  have hM : ((L : ℝ) - 1) / 4 ≤ (M : ℝ) := Nat.le_ceil _
  have hLR : (542429 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have harg : (10 : ℝ) ≤ ((M : ℝ) - 1) / 6 := by linarith
  have hexp10 : (32 : ℝ) ≤ Real.exp 10 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (2 : ℝ) ^ (10 : ℕ) < (Real.exp 1) ^ (10 : ℕ) :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have h3 : (Real.exp 1) ^ (10 : ℕ) = Real.exp 10 := by
      rw [← Real.exp_natCast_mul]; norm_num
    norm_num at h2; linarith
  have hle : Real.exp (-(((M : ℝ) - 1) / 6)) ≤ Real.exp (-10) :=
    Real.exp_le_exp.mpr (by linarith)
  have hinv : Real.exp (-10) ≤ 1 / 32 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 10) (by norm_num)]
    linarith
  linarith

/-- **Paper: D5 §12.3, `lem:e19-Zdelta` (exact quadratic maximum)**:
For every real `d`, `4.02 (|d| + 1)^2 - 4.05 d^2 ≤ 542.70`. -/
theorem lem_e19_Zdelta_quadratic (d : ℝ) :
    (402 / 100 : ℝ) * (|d| + 1) ^ 2 - (405 / 100 : ℝ) * d ^ 2 ≤ 5427 / 10 := by
  have hsq : |d| ^ 2 = d ^ 2 := sq_abs d
  have hnonneg : (0 : ℝ) ≤ (3 / 100 : ℝ) * (|d| - 134) ^ 2 := by positivity
  nlinarith

/-- **Paper: D5 §12.3, `lem:e19-Zdelta` (explicit threshold `L₁ = 542429` inequalities)**:
For `L ≥ 542429` and `|d| ≤ (1/4) √(L ln L)`:
1. `4.02 (|d| + 1)^2 ≤ 4.05 d^2 - L * ln 0.999`,
2. `L / 4.02 ≤ ⌈(L - 1) / 4⌉₊ - |d| - 1`,
3. `1 / 23 < 0.999 / (16 √2)`. -/
theorem lem_e19_Zdelta_threshold {L : ℕ} (hL : 542429 ≤ L) {d : ℝ}
    (hd : |d| ≤ (1 / 4 : ℝ) * Real.sqrt ((L : ℝ) * Real.log L)) :
    let M : ℕ := ⌈((L : ℝ) - 1) / 4⌉₊
    (402 / 100 : ℝ) * (|d| + 1) ^ 2 ≤ (405 / 100 : ℝ) * d ^ 2 - (L : ℝ) * Real.log (999 / 1000) ∧
    (L : ℝ) / (402 / 100) ≤ (M : ℝ) - |d| - 1 ∧
    (1 / 23 : ℝ) < (999 / 1000 : ℝ) / (16 * Real.sqrt 2) := by
  intro M
  have hLR : (542429 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hlog999 : Real.log (999 / 1000 : ℝ) < -(10005 / 10000000 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hb := Real.exp_bound (x := -(10005 / 10000000 : ℝ)) (n := 4) (by norm_num) (by norm_num)
    rw [abs_le] at hb
    have h1 := hb.1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
    norm_num at h1; linarith
  have hpart1 : (402 / 100 : ℝ) * (|d| + 1) ^ 2 ≤
      (405 / 100 : ℝ) * d ^ 2 - (L : ℝ) * Real.log (999 / 1000) := by
    have hq := lem_e19_Zdelta_quadratic d
    have hprod : (5427 / 10 : ℝ) < -(L : ℝ) * Real.log (999 / 1000) := by nlinarith
    linarith
  have hlogL_le : Real.log (L : ℝ) ≤ (13204 / 1000 : ℝ) + ((L : ℝ) / 542429 - 1) := by
    have hdiv := Real.log_le_sub_one_of_pos (div_pos hLpos (by norm_num : (0 : ℝ) < 542429))
    rw [Real.log_div hLpos.ne' (by norm_num)] at hdiv
    have hexp13 : (542429 : ℝ) < Real.exp (13204 / 1000) := by
      have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have he13 : (2.7182818283 : ℝ) ^ (13 : ℕ) < Real.exp 13 := by
        rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
        exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      have hb := Real.exp_bound (x := (204 / 1000 : ℝ)) (n := 5) (by norm_num) (by norm_num)
      rw [abs_le] at hb
      have he0204 : (12262 / 10000 : ℝ) < Real.exp (204 / 1000) := by
        have h1 := hb.1
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
        norm_num at h1; linarith
      have hsplit : Real.exp (13204 / 1000) = Real.exp 13 * Real.exp (204 / 1000) := by
        rw [← Real.exp_add]; norm_num
      rw [hsplit]
      have hnum : (542429 : ℝ) < (2.7182818283 : ℝ) ^ (13 : ℕ) * (12262 / 10000) := by norm_num
      nlinarith [Real.exp_pos 13, Real.exp_pos (204 / 1000)]
    have hlog542 : Real.log (542429 : ℝ) < 13204 / 1000 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp13
    linarith
  have hpart2 : (L : ℝ) / (402 / 100) ≤ (M : ℝ) - |d| - 1 := by
    have hM : ((L : ℝ) - 1) / 4 ≤ (M : ℝ) := Nat.le_ceil _
    have hrhs_nn : (0 : ℝ) ≤ (L : ℝ) / 804 - 5 / 4 := by linarith
    have hsq : (L : ℝ) * Real.log L ≤ (4 * ((L : ℝ) / 804 - 5 / 4)) ^ 2 := by
      have h1 : (L : ℝ) * Real.log L ≤ (L : ℝ) * ((13204 / 1000 : ℝ) + ((L : ℝ) / 542429 - 1)) :=
        mul_le_mul_of_nonneg_left hlogL_le hLpos.le
      have hquad : (L : ℝ) * ((13204 / 1000 : ℝ) + ((L : ℝ) / 542429 - 1)) ≤
          (4 * ((L : ℝ) / 804 - 5 / 4)) ^ 2 := by
        nlinarith
      linarith
    have hsqrt : Real.sqrt ((L : ℝ) * Real.log L) ≤ 4 * ((L : ℝ) / 804 - 5 / 4) := by
      rw [Real.sqrt_le_left (by linarith)]
      exact hsq
    linarith
  have hpart3 : (1 / 23 : ℝ) < (999 / 1000 : ℝ) / (16 * Real.sqrt 2) := by
    have hsqrt2 : Real.sqrt 2 < 14143 / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Paper: D5 §12.3, `prop:e19-active` ("The rest" arc exponent bound)**:
For `L ≥ 556` and `2^{-34} K^2 ≥ 11`,
`L^{10} * exp(-2^{-34} K^2 (1 - 1.01 / L) ln L) ≤ L^{-0.98}`. -/
theorem prop_e19_active_rest_exp {L K : ℝ} (hL : 556 ≤ L)
    (hK : 11 ≤ (2 : ℝ) ^ (-(34 : ℤ)) * K ^ 2) :
    L ^ (10 : ℝ) * Real.exp (-((2 : ℝ) ^ (-(34 : ℤ)) * K ^ 2) * (1 - 101 / 100 / L) * Real.log L) ≤
      L ^ (-(98 / 100 : ℝ)) := by
  have hL_pos : 0 < L := by linarith
  have hlog_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have h101 : 101 / 100 / L ≤ 101 / 55600 := by
    rw [div_le_iff₀ hL_pos]; linarith
  have hprod : (1098 / 100 : ℝ) ≤ ((2 : ℝ) ^ (-(34 : ℤ)) * K ^ 2) * (1 - 101 / 100 / L) := by
    have h1 : (1 - 101 / 55600 : ℝ) ≤ 1 - 101 / 100 / L := by linarith
    have h2 : (11 : ℝ) * (1 - 101 / 55600) ≤ ((2 : ℝ) ^ (-(34 : ℤ)) * K ^ 2) * (1 - 101 / 100 / L) :=
      mul_le_mul hK h1 (by norm_num) (by positivity)
    linarith
  rw [Real.rpow_def_of_pos hL_pos, Real.rpow_def_of_pos hL_pos, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- **Paper: D5 §12.3, `thm:e19-conj` (synthesis constants)**:
Both the Row 1 constant `1/23` and the Rows 2–5 constant `0.35` strictly exceed `1/24`. -/
theorem thm_e19_conj_row_constants :
    (1 / 24 : ℝ) < 1 / 23 ∧ (1 / 24 : ℝ) < 35 / 100 := by
  constructor <;> norm_num

/-! ## 2. Section 9.1 (`thm:f20-main`): Row 1 / Rows 2–5 synthesis and prime-count deduction -/

/-- **Paper: D5 §9.1, `thm:f20-main` (synthesis & prime-count deduction)**:
For `L ≥ 1`, `n ∈ [2^{L-1}, 2^L)`, if `S ≥ 2^L / (32 √L)` (Row 1) or `S ≥ n / (20 √L)` (Rows 2–5),
then `S ≥ n / (32 √L)`, and dividing by `L * ln 2 < 0.694 L` gives `S / (L * ln 2) ≥ n / (23 L^{3/2})`. -/
theorem thm_f20_main_prime_count {L n : ℕ} (hL : 1 ≤ L) (hn_hi : n < 2 ^ L) {S : ℝ}
    (hS : (2 : ℝ) ^ L / (32 * Real.sqrt L) ≤ S ∨ (n : ℝ) / (20 * Real.sqrt L) ≤ S) :
    (n : ℝ) / (32 * Real.sqrt L) ≤ S ∧
    (n : ℝ) / (23 * (L : ℝ) ^ (3 / 2 : ℝ)) ≤ S / ((L : ℝ) * Real.log 2) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn_lt : (n : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast hn_hi
  have hS32 : (n : ℝ) / (32 * Real.sqrt L) ≤ S := by
    rcases hS with h1 | h2
    · have : (n : ℝ) / (32 * Real.sqrt L) ≤ (2 : ℝ) ^ L / (32 * Real.sqrt L) :=
        div_le_div_of_nonneg_right hn_lt.le (by positivity)
      linarith
    · have : (n : ℝ) / (32 * Real.sqrt L) ≤ (n : ℝ) / (20 * Real.sqrt L) :=
        div_le_div_of_nonneg_left hn_nn (by positivity) (by linarith)
      linarith
  refine ⟨hS32, ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 694 / 1000 := by linarith [Real.log_two_lt_d9]
  have hL32 : (L : ℝ) ^ (3 / 2 : ℝ) = (L : ℝ) * Real.sqrt L := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hL_pos.le (by norm_num)]
    norm_num
  rw [hL32]
  have h1 : (n : ℝ) / (32 * Real.sqrt L) / ((L : ℝ) * Real.log 2) ≤ S / ((L : ℝ) * Real.log 2) :=
    div_le_div_of_nonneg_right hS32 (by positivity)
  have h2 : (n : ℝ) / (23 * ((L : ℝ) * Real.sqrt L)) ≤
      (n : ℝ) / (32 * Real.sqrt L * ((L : ℝ) * Real.log 2)) := by
    apply div_le_div_of_nonneg_left hn_nn (by positivity)
    have hmul : 32 * Real.log 2 ≤ 23 := by linarith
    have hfac : 32 * Real.sqrt L * ((L : ℝ) * Real.log 2) = (32 * Real.log 2) * ((L : ℝ) * Real.sqrt L) := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hmul (by positivity)
  rw [div_div] at h1
  linarith

/-! ## 3. Section 10.4 (`sec:f21-uncond`): `thm:f21-Nmu` and `thm:f21-Npmu` bounds -/

/-- **Paper: D5 §10.4, proof of `thm:f21-Nmu` & `thm:f21-Npmu` (small-range `y < 3000` bound)**:
For `y ≤ 3000`, `1/2 < exp(-2^{-36} y)` and `1/2 < exp(-2^{-37} y)`. -/
theorem thm_f21_small_y_trivial {y : ℝ} (hy : y ≤ 3000) :
    (1 / 2 : ℝ) < Real.exp (-(2 : ℝ) ^ (-(36 : ℤ)) * y) ∧
    (1 / 2 : ℝ) < Real.exp (-(2 : ℝ) ^ (-(37 : ℤ)) * y) := by
  constructor
  · have h1 := Real.add_one_le_exp (-(2 : ℝ) ^ (-(36 : ℤ)) * y)
    have h2 : (2 : ℝ) ^ (-(36 : ℤ)) = 1 / 68719476736 := by norm_num
    rw [h2] at h1 ⊢; linarith
  · have h1 := Real.add_one_le_exp (-(2 : ℝ) ^ (-(37 : ℤ)) * y)
    have h2 : (2 : ℝ) ^ (-(37 : ℤ)) = 1 / 137438953472 := by norm_num
    rw [h2] at h1 ⊢; linarith

/-- **Paper: D5 §10.4, proof of `thm:f21-Nmu` (Type I length condition `N₁ ≥ 8 t' 2^{3ρ}`)**:
For `y ≥ 3000`, `x = 2^y`, `1 ≤ t ≤ x^{2/5}`, `ρ = ⌊y / 20⌋₊`,
`8 * t * 2^{3 ρ} ≤ x / t - 1`. -/
theorem thm_f21_typeI_N1_bound {y t : ℝ} (hy : 3000 ≤ y)
    (ht_pos : 1 ≤ t) (ht_le : t ≤ (2 : ℝ) ^ (2 * y / 5)) :
    let x : ℝ := (2 : ℝ) ^ y
    let ρ : ℕ := ⌊y / 20⌋₊
    8 * t * (2 : ℝ) ^ (3 * ρ) ≤ x / t - 1 := by
  intro x ρ
  have hρ_le : (ρ : ℝ) ≤ y / 20 := Nat.floor_le (by linarith)
  have h2_3ρ : (2 : ℝ) ^ (3 * ρ) ≤ (2 : ℝ) ^ (3 * y / 20) := by
    rw [← Real.rpow_natCast (2 : ℝ) (3 * ρ)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast; linarith
  have hx_div_t : (2 : ℝ) ^ (3 * y / 5) ≤ x / t := by
    rw [le_div_iff₀ (by linarith)]
    calc (2 : ℝ) ^ (3 * y / 5) * t
        ≤ (2 : ℝ) ^ (3 * y / 5) * (2 : ℝ) ^ (2 * y / 5) :=
          mul_le_mul_of_nonneg_left ht_le (by positivity)
      _ = (2 : ℝ) ^ (3 * y / 5 + 2 * y / 5) := by rw [← Real.rpow_add (by norm_num)]
      _ = x := by dsimp [x]; congr 1; ring
  have h8t : 8 * t * (2 : ℝ) ^ (3 * ρ) ≤ 8 * (2 : ℝ) ^ (11 * y / 20) := by
    calc 8 * t * (2 : ℝ) ^ (3 * ρ)
        ≤ 8 * (2 : ℝ) ^ (2 * y / 5) * (2 : ℝ) ^ (3 * y / 20) := by
          have h1 : 8 * t ≤ 8 * (2 : ℝ) ^ (2 * y / 5) := by linarith
          exact mul_le_mul h1 h2_3ρ (by positivity) (by positivity)
      _ = 8 * ((2 : ℝ) ^ (2 * y / 5) * (2 : ℝ) ^ (3 * y / 20)) := by ring
      _ = 8 * (2 : ℝ) ^ (2 * y / 5 + 3 * y / 20) := by rw [← Real.rpow_add (by norm_num)]
      _ = 8 * (2 : ℝ) ^ (11 * y / 20) := by congr 2; ring
  have hgap : (9 : ℝ) ≤ (2 : ℝ) ^ (y / 20) := by
    have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (y / 20) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (4 : ℝ) = 16 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    linarith
  have hprod : 9 * (2 : ℝ) ^ (11 * y / 20) ≤ (2 : ℝ) ^ (3 * y / 5) := by
    calc 9 * (2 : ℝ) ^ (11 * y / 20)
        ≤ (2 : ℝ) ^ (y / 20) * (2 : ℝ) ^ (11 * y / 20) :=
          mul_le_mul_of_nonneg_right hgap (by positivity)
      _ = (2 : ℝ) ^ (y / 20 + 11 * y / 20) := by rw [← Real.rpow_add (by norm_num)]
      _ = (2 : ℝ) ^ (3 * y / 5) := by congr 1; ring
  have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (11 * y / 20) := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (11 * y / 20) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

#print axioms lem_e19_odd_No_bounds
#print axioms lem_e19_odd_stuck_tail
#print axioms lem_e19_Zdelta_quadratic
#print axioms lem_e19_Zdelta_threshold
#print axioms prop_e19_active_rest_exp
#print axioms thm_e19_conj_row_constants
#print axioms thm_f20_main_prime_count
#print axioms thm_f21_small_y_trivial
#print axioms thm_f21_typeI_N1_bound

end DigitSums.D5Rest
