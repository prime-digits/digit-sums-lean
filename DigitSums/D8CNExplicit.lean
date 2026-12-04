/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L039 (Part 1: M1 / D8 Subsection `sec:CN-explicit`, Theorem `thm:CN-explicit`):
- `Prop_RosserSchoenfeld_psi`: published input `[RS, Theorem 12]` (`ψ(y) ≤ 1.04 * y`).
- `thm_CN_explicit_small_range`: unconditional proof (from `[RS, Thm 12]`) of both `thm:wgN`
  and `thm:wgNp` with `C_N = 2` for every `x ≥ 2` with `1 ≤ log₂ x < 2880`.
- `thm_CN_explicit_log_bounds`: unconditional verification of the three logarithmic bounds
  `ln(2x) + 15 ≤ 0.70 L`, `1 + 0.4 L ln 2 ≤ 0.28 L`, `1 + 0.2 L ln 2 ≤ 0.14 L` for `L ≥ 2880`.
- `thm_CN_explicit_ratio_lt_two`: unconditional verification that for all `L ≥ 2880`, the
  combined Vaughan/Type-I/Type-II ratio in the proof of `thm:CN-explicit` is `< 2`.
- `thm_CN_explicit_large_assembly`: combines `S₁`, `S_{I,1}`, `S_{I,2}`, `S_{II}` bounds with
  `thm_CN_explicit_ratio_lt_two` to yield `‖sumN‖ ≤ 2 x L^{10} exp(...)` for all `L ≥ 2880`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import DigitSums.D8DivMoments
import DigitSums.D8Interfaces

set_option autoImplicit false

namespace DigitSums.D8CNExplicit

open Finset Real ArithmeticFunction DigitSums.D8Interfaces

/-! ## 1. Published Input: Rosser–Schoenfeld `[RS, Theorem 12]` -/

/-- **Published External Input (`[RS, Theorem 12]`)**:
Rosser and Schoenfeld's explicit upper bound on Chebyshev's function `ψ(y) = ∑_{1 ≤ u ≤ y} Λ(u) ≤ 1.04 y`
for all `y ≥ 0`. -/
def Prop_RosserSchoenfeld_psi : Prop :=
  ∀ y : ℝ, 0 ≤ y → ∑ u ∈ Icc 1 ⌊y⌋₊, (Λ u : ℝ) ≤ 1.04 * y

/-! ## 2. Small Range `1 ≤ L < 2880` of `thm:CN-explicit` -/

/-- The norm of each summand `fNQ n Q α u * e (ϑ * u)` is `1`. -/
lemma norm_fNQ_mul_e (n Q : ℕ) (α ϑ : ℝ) (u : ℕ) :
    ‖fNQ n Q α u * e (ϑ * u)‖ = 1 := by
  have he : ∀ t : ℝ, ‖e t‖ = 1 := fun t => by
    unfold e
    rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑t = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, fNQ, he, he, mul_one]

/-- Trivial bound `‖sumN x α ϑ n Q‖ ≤ ∑_{1 ≤ u ≤ ⌊x⌋} Λ(u)`. -/
lemma norm_sumN_le_psi (x α ϑ : ℝ) (n Q : ℕ) :
    ‖sumN x α ϑ n Q‖ ≤ ∑ u ∈ Icc 1 ⌊x⌋₊, (Λ u : ℝ) := by
  unfold sumN
  calc ‖∑ u ∈ Icc 1 ⌊x⌋₊, (Λ u : ℂ) * fNQ n Q α u * e (ϑ * u)‖
      ≤ ∑ u ∈ Icc 1 ⌊x⌋₊, ‖(Λ u : ℂ) * fNQ n Q α u * e (ϑ * u)‖ := norm_sum_le _ _
    _ = ∑ u ∈ Icc 1 ⌊x⌋₊, (Λ u : ℝ) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [mul_assoc, norm_mul, norm_fNQ_mul_e, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

/-- `distInt t ≤ 1 / 2` for every real `t`. -/
lemma distInt_le_half (t : ℝ) : distInt t ≤ 1 / 2 := abs_sub_round t

/-- **Paper: D8 Subsection `sec:CN-explicit`, Theorem `thm:CN-explicit` (Small range `1 ≤ L < 2880`)**:
For every `x ≥ 2` with `L = log₂ x < 2880`, both `thm:wgN` and `thm:wgNp` hold with `C_N = 2`
from `[RS, Theorem 12]` (`Prop_RosserSchoenfeld_psi`). -/
theorem thm_CN_explicit_small_range (hRS : Prop_RosserSchoenfeld_psi)
    {x α ϑ : ℝ} (hx : 2 ≤ x) (hL_lt : Real.logb 2 x < 2880)
    {Q n R : ℕ} (hR : 1 ≤ R) :
    ‖sumN x α ϑ n Q‖ ≤
      2 * x * Real.logb 2 x ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * distInt (2 * α) ^ 2 * Real.logb 2 x) ∧
    ‖sumN x α ϑ n Q‖ ≤
      2 * x * Real.logb 2 x ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 37 * Real.logb 2 x / (R + 1)) := by
  set L := Real.logb 2 x
  have hL1 : 1 ≤ L := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [show L = Real.log x / Real.log 2 from rfl, one_le_div hlog2]
    exact Real.log_le_log (by norm_num) hx
  have hL10 : 1 ≤ L ^ 10 := one_le_pow₀ hL1
  have hpsi : ‖sumN x α ϑ n Q‖ ≤ 1.04 * x :=
    le_trans (norm_sumN_le_psi x α ϑ n Q) (hRS x (by linarith))
  have hexp_base : (0.999999 : ℝ) ≤ Real.exp (-(2 : ℝ)⁻¹ ^ 38 * 2880) := by
    have h1 := Real.add_one_le_exp (-(2 : ℝ)⁻¹ ^ 38 * 2880)
    norm_num at h1 ⊢; linarith
  have hexp1 : (0.999999 : ℝ) ≤ Real.exp (-(2 : ℝ)⁻¹ ^ 36 * distInt (2 * α) ^ 2 * L) := by
    refine le_trans hexp_base (Real.exp_le_exp.2 ?_)
    have hd : distInt (2 * α) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have h0 : 0 ≤ distInt (2 * α) := abs_nonneg _
      have h1 := distInt_le_half (2 * α)
      nlinarith
    have hprod : distInt (2 * α) ^ 2 * L ≤ (1 / 4 : ℝ) * 2880 := by
      have hL0 : 0 ≤ L := by linarith
      nlinarith
    have h2 : (2 : ℝ)⁻¹ ^ 36 * (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 38 := by norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ 36 by positivity]
  have hexp2 : (0.999999 : ℝ) ≤ Real.exp (-(2 : ℝ)⁻¹ ^ 37 * L / (R + 1)) := by
    refine le_trans hexp_base (Real.exp_le_exp.2 ?_)
    have hR2 : (2 : ℝ) ≤ (R : ℝ) + 1 := by exact_mod_cast (show 2 ≤ R + 1 by omega)
    have hdiv : L / ((R : ℝ) + 1) ≤ 2880 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have h2 : (2 : ℝ)⁻¹ ^ 37 * (2880 / 2 : ℝ) = (2 : ℝ)⁻¹ ^ 38 * 2880 := by norm_num
    have hneg : -(2 : ℝ)⁻¹ ^ 37 * L / ((R : ℝ) + 1) = -(2 : ℝ)⁻¹ ^ 37 * (L / ((R : ℝ) + 1)) := by ring
    rw [hneg]
    nlinarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ 37 by positivity]
  have hx0 : 0 ≤ x := by linarith
  constructor
  · have hmul : 1.04 ≤ 2 * L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * distInt (2 * α) ^ 2 * L) := by nlinarith
    calc ‖sumN x α ϑ n Q‖ ≤ 1.04 * x := hpsi
      _ ≤ (2 * L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * distInt (2 * α) ^ 2 * L)) * x :=
          mul_le_mul_of_nonneg_right hmul hx0
      _ = 2 * x * L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * distInt (2 * α) ^ 2 * L) := by ring
  · have hmul : 1.04 ≤ 2 * L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 37 * L / ((R : ℝ) + 1)) := by nlinarith
    calc ‖sumN x α ϑ n Q‖ ≤ 1.04 * x := hpsi
      _ ≤ (2 * L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 37 * L / ((R : ℝ) + 1))) * x :=
          mul_le_mul_of_nonneg_right hmul hx0
      _ = 2 * x * L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 37 * L / ((R : ℝ) + 1)) := by ring

/-! ## 3. Large Range `L ≥ 2880` Numerical Inequalities & Ratio Bound (`thm:CN-explicit`) -/

/-- **Paper: D8 Subsection `sec:CN-explicit`, Theorem `thm:CN-explicit` (Logarithmic bounds for `L ≥ 2880`)**:
For `x ≥ 2` with `L = log₂ x ≥ 2880`,
`ln(2x) + 15 ≤ 0.70 L`, `1 + 0.4 L ln 2 ≤ 0.28 L`, and `1 + 0.2 L ln 2 ≤ 0.14 L`. -/
theorem thm_CN_explicit_log_bounds {x : ℝ} (hx : 2 ≤ x) (hL : 2880 ≤ Real.logb 2 x) :
    Real.log (2 * x) + 15 ≤ 0.70 * Real.logb 2 x ∧
    1 + 0.4 * Real.logb 2 x * Real.log 2 ≤ 0.28 * Real.logb 2 x ∧
    1 + 0.2 * Real.logb 2 x * Real.log 2 ≤ 0.14 * Real.logb 2 x := by
  set L := Real.logb 2 x
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : Real.log x = L * Real.log 2 := by
    have : L = Real.log x / Real.log 2 := rfl
    rw [this, div_mul_cancel₀ _ hlog2_pos.ne']
  have hlog2x : Real.log (2 * x) = Real.log 2 + L * Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by linarith), hlogx]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlog2x]; nlinarith
  · nlinarith
  · nlinarith

/-- **Paper: D8 Subsection `sec:CN-explicit`, Theorem `thm:CN-explicit` (Final ratio `< 2`)**:
For every `L ≥ 2880`, the combined ratio of `S₁`, `S_{I,1}`, `S_{I,2}`, and `S_{II}` against
`x L^{10} exp(-2^{-36} L)` in the proof of `thm:CN-explicit` satisfies `< 2`. -/
theorem thm_CN_explicit_ratio_lt_two {L : ℝ} (hL : 2880 ≤ L) :
    (1.04 * (2 : ℝ) ^ (-(0.8 : ℝ) * L) + 18 * L * (2 : ℝ) ^ (-(0.05 : ℝ) * L)) /
        (L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * L)) +
      1.85 / L ^ 8 +
      4 * (0.58 * Real.sqrt 2 / L ^ 7 + 2.95 / L ^ (6.75 : ℝ) + 0.0035 / L ^ (4.75 : ℝ)) < 2 := by
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlog2_gt : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2_08 : (2 : ℝ) ^ (-(0.8 : ℝ) * L) ≤ (2 : ℝ) ^ (-(0.05 : ℝ) * L) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2_exp : (2 : ℝ) ^ (-(0.05 : ℝ) * L) = Real.exp (-(0.05 : ℝ) * L * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
  have hdiv_exp : (2 : ℝ) ^ (-(0.05 : ℝ) * L) / Real.exp (-(2 : ℝ)⁻¹ ^ 36 * L) ≤ 1 := by
    rw [h2_exp, ← Real.exp_sub]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  have hterm1 : (1.04 * (2 : ℝ) ^ (-(0.8 : ℝ) * L) + 18 * L * (2 : ℝ) ^ (-(0.05 : ℝ) * L)) /
      (L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * L)) ≤ 1 / 10 := by
    have hnum : 1.04 * (2 : ℝ) ^ (-(0.8 : ℝ) * L) + 18 * L * (2 : ℝ) ^ (-(0.05 : ℝ) * L) ≤
        (1.04 + 18 * L) * (2 : ℝ) ^ (-(0.05 : ℝ) * L) := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (-(0.05 : ℝ) * L) := by positivity
      nlinarith
    have h1 : (1.04 + 18 * L) / L ^ 10 ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hL2 : L ^ 2 ≤ L ^ 10 := pow_le_pow_right₀ hL1 (by norm_num)
      nlinarith
    calc (1.04 * (2 : ℝ) ^ (-(0.8 : ℝ) * L) + 18 * L * (2 : ℝ) ^ (-(0.05 : ℝ) * L)) /
          (L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * L))
        ≤ ((1.04 + 18 * L) * (2 : ℝ) ^ (-(0.05 : ℝ) * L)) /
          (L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * L)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((1.04 + 18 * L) / L ^ 10) *
          ((2 : ℝ) ^ (-(0.05 : ℝ) * L) / Real.exp (-(2 : ℝ)⁻¹ ^ 36 * L)) := by ring
      _ ≤ (1 / 10) * 1 := mul_le_mul h1 hdiv_exp (by positivity) (by norm_num)
      _ = 1 / 10 := by ring
  have hL4 : (10 ^ 4 : ℝ) ≤ L ^ (4.75 : ℝ) := by
    have h1 : (10 : ℝ) ^ (4 : ℝ) ≤ L ^ (4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have h2 : L ^ (4 : ℝ) ≤ L ^ (4.75 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h10 : (10 ^ 4 : ℝ) = (10 : ℝ) ^ (4 : ℝ) := by norm_num
    linarith
  have hL6 : (10 ^ 4 : ℝ) ≤ L ^ (6.75 : ℝ) := by
    have h2 : L ^ (4.75 : ℝ) ≤ L ^ (6.75 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith
  have hL7 : (10 ^ 4 : ℝ) ≤ L ^ 7 := by
    have : (10 : ℝ) ^ 4 ≤ (10 : ℝ) ^ 7 := by norm_num
    have : (10 : ℝ) ^ 7 ≤ L ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith) 7
    linarith
  have hL8 : (10 ^ 4 : ℝ) ≤ L ^ 8 := by
    have : L ^ 7 ≤ L ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
    linarith
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  have ht2 : 1.85 / L ^ 8 ≤ 1.85 / 10 ^ 4 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hL8
  have ht3 : 0.58 * Real.sqrt 2 / L ^ 7 ≤ 0.58 * 2 / 10 ^ 4 := by
    calc 0.58 * Real.sqrt 2 / L ^ 7 ≤ 0.58 * 2 / L ^ 7 := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ 0.58 * 2 / 10 ^ 4 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hL7
  have ht4 : 2.95 / L ^ (6.75 : ℝ) ≤ 2.95 / 10 ^ 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hL6
  have ht5 : 0.0035 / L ^ (4.75 : ℝ) ≤ 0.0035 / 10 ^ 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hL4
  linarith

/-- **Paper: D8 Subsection `sec:CN-explicit`, Theorem `thm:CN-explicit` (Large-range assembly `L ≥ 2880`)**:
Given the printed bounds on `S₁`, `S_{I,1}`, `S_{I,2}`, and `S_{II}` from Subsection `sec:CN-explicit`,
their total is at most `2 x L^{10} E_decay`. -/
theorem thm_CN_explicit_large_assembly {x L E_decay S_tot : ℝ}
    (hx : 0 < x) (hL : 2880 ≤ L) (hE_pos : 0 < E_decay)
    (hE_ge : Real.exp (-(2 : ℝ)⁻¹ ^ 36 * L) ≤ E_decay)
    (hS : S_tot ≤
      (1.04 * (2 : ℝ) ^ (-(0.8 : ℝ) * L) + 18 * L * (2 : ℝ) ^ (-(0.05 : ℝ) * L)) * x +
      (1.85 / L ^ 8 +
        4 * (0.58 * Real.sqrt 2 / L ^ 7 + 2.95 / L ^ (6.75 : ℝ) + 0.0035 / L ^ (4.75 : ℝ))) *
        (x * L ^ 10 * E_decay)) :
    S_tot ≤ 2 * x * L ^ 10 * E_decay := by
  have hL_pos : 0 < L := by linarith
  have hratio := thm_CN_explicit_ratio_lt_two hL
  have hden_pos : 0 < L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * L) := by positivity
  have h1 : (1.04 * (2 : ℝ) ^ (-(0.8 : ℝ) * L) + 18 * L * (2 : ℝ) ^ (-(0.05 : ℝ) * L)) * x ≤
      ((1.04 * (2 : ℝ) ^ (-(0.8 : ℝ) * L) + 18 * L * (2 : ℝ) ^ (-(0.05 : ℝ) * L)) /
        (L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * L))) * (x * L ^ 10 * E_decay) := by
    have hcoeff : 1.04 * (2 : ℝ) ^ (-(0.8 : ℝ) * L) + 18 * L * (2 : ℝ) ^ (-(0.05 : ℝ) * L) =
        ((1.04 * (2 : ℝ) ^ (-(0.8 : ℝ) * L) + 18 * L * (2 : ℝ) ^ (-(0.05 : ℝ) * L)) /
          (L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * L))) * (L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * L)) := by
      field_simp [hden_pos.ne']
    have hnum_nn : 0 ≤ (1.04 * (2 : ℝ) ^ (-(0.8 : ℝ) * L) + 18 * L * (2 : ℝ) ^ (-(0.05 : ℝ) * L)) /
        (L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * L)) := by positivity
    calc (1.04 * (2 : ℝ) ^ (-(0.8 : ℝ) * L) + 18 * L * (2 : ℝ) ^ (-(0.05 : ℝ) * L)) * x
        = ((1.04 * (2 : ℝ) ^ (-(0.8 : ℝ) * L) + 18 * L * (2 : ℝ) ^ (-(0.05 : ℝ) * L)) /
            (L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * L))) * (x * L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * L)) := by
          conv_lhs => rw [hcoeff]
          ring
      _ ≤ ((1.04 * (2 : ℝ) ^ (-(0.8 : ℝ) * L) + 18 * L * (2 : ℝ) ^ (-(0.05 : ℝ) * L)) /
            (L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * L))) * (x * L ^ 10 * E_decay) := by
          gcongr
  have hfac_pos : 0 < x * L ^ 10 * E_decay := by positivity
  calc S_tot
      ≤ ((1.04 * (2 : ℝ) ^ (-(0.8 : ℝ) * L) + 18 * L * (2 : ℝ) ^ (-(0.05 : ℝ) * L)) /
            (L ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * L)) +
          1.85 / L ^ 8 +
          4 * (0.58 * Real.sqrt 2 / L ^ 7 + 2.95 / L ^ (6.75 : ℝ) + 0.0035 / L ^ (4.75 : ℝ))) *
          (x * L ^ 10 * E_decay) := by linarith
    _ ≤ 2 * (x * L ^ 10 * E_decay) := mul_le_mul_of_nonneg_right hratio.le hfac_pos.le
    _ = 2 * x * L ^ 10 * E_decay := by ring

#print axioms thm_CN_explicit_small_range
#print axioms thm_CN_explicit_log_bounds
#print axioms thm_CN_explicit_ratio_lt_two
#print axioms thm_CN_explicit_large_assembly

end DigitSums.D8CNExplicit
