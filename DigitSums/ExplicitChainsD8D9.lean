/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L024 (Part 2: Paper D8 §8 and Paper D9 Appendix A.3–A.10 explicit-constant chains):
- Paper D8 §8 (`central_without_the_note.tex`):
  `lem:f26v2-div`, `prop:f26v2-row2`, `prop:f26v2-row3`, `prop:f26v2-row4`, `prop:f26v2-row5`,
  `prop:f26v2-vino`, `prop:f26v2-fourier`, `prop:f26v2-locked`, `prop:f26v2-peak0`,
  `thm:f26v2-central`.
- Paper D9 Appendix A.3–A.10 (`carries_every_base.tex`):
  `prop:f28-bgr-N`, `prop:f28-even-arcs`, `prop:f28-nonflat`, `prop:f28-Rpoly`,
  `prop:f28-rows25`, `thm:f28-conjL-explicit`.
-/
import Mathlib

open Real

namespace DigitSums.ExplicitChainsD8D9

/-! ## 1. Paper D8 §8 (`central_without_the_note.tex`) -/

/-- **D8 `lem:f26v2-div`:** explicit divisor-moment coefficients at `L ≥ 250` for `k ∈ {2, 3, 4, 16}`:
`< 1.40`, `< 0.50`, `< 0.120`, `< 3.0 × 10⁻¹⁴`. -/
theorem d8_lem_f26v2_div :
    2 * (Real.log 2 + (Real.log 2 + 1) / 250) < 140 / 100 ∧
    (Real.log 2 + (Real.log 2 + 2) / 250) ^ 2 < 50 / 100 ∧
    (1 / 3 : ℝ) * (Real.log 2 + (Real.log 2 + 3) / 250) ^ 3 < 120 / 1000 ∧
    (2 / (Nat.factorial 15 : ℝ)) * (Real.log 2 + (Real.log 2 + 15) / 250) ^ 15 < 3 / 10 ^ 14 := by
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2_nn : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have h : Real.log 2 + (Real.log 2 + 2) / 250 < 704 / 1000 := by linarith
    have hnn : 0 ≤ Real.log 2 + (Real.log 2 + 2) / 250 := by positivity
    calc (Real.log 2 + (Real.log 2 + 2) / 250) ^ 2 < (704 / 1000 : ℝ) ^ 2 := by nlinarith
      _ < 50 / 100 := by norm_num
  · have h : Real.log 2 + (Real.log 2 + 3) / 250 < 708 / 1000 := by linarith
    have hnn : 0 ≤ Real.log 2 + (Real.log 2 + 3) / 250 := by positivity
    have h3 : (Real.log 2 + (Real.log 2 + 3) / 250) ^ 3 < (708 / 1000 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ h hnn (by norm_num)
    have hnum : (1 / 3 : ℝ) * (708 / 1000 : ℝ) ^ 3 < 120 / 1000 := by norm_num
    linarith
  · have h : Real.log 2 + (Real.log 2 + 15) / 250 < 756 / 1000 := by linarith
    have hnn : 0 ≤ Real.log 2 + (Real.log 2 + 15) / 250 := by positivity
    have h15 : (Real.log 2 + (Real.log 2 + 15) / 250) ^ 15 < (756 / 1000 : ℝ) ^ 15 :=
      pow_lt_pow_left₀ h hnn (by norm_num)
    have hfac : (Nat.factorial 15 : ℝ) = 1307674368000 := by norm_num [Nat.factorial]
    rw [hfac]
    have hnum : (2 / 1307674368000 : ℝ) * (756 / 1000 : ℝ) ^ 15 < 3 / 10 ^ 14 := by norm_num
    nlinarith

/-- **D8 `prop:f26v2-row2` (a) and (b):** all numerical inequalities yielding `0.1` in (a) and `3.3` in (b). -/
theorem d8_prop_f26v2_row2 :
    -- Part (a)
    (Real.log 2) ^ 2 * (120 / 1000) ≤ 58 / 1000 ∧
    (Real.log 2) ^ 4 * (3 / 10 ^ 14) ≤ 7 / 10 ^ 15 ∧
    Real.sqrt 2 * (58 / 1000) ≤ 83 / 1000 ∧
    2 * Real.sqrt (58 / 1000) * ((7 : ℝ) / 10 ^ 15) ^ ((1 : ℝ) / 4) ≤ 14 / 10 ^ 5 ∧
    2 * Real.sqrt 2 + 264 * (2 : ℝ) ^ (-(12 : ℤ)) ≤ 3 ∧
    (83 : ℝ) / 1000 + (14 / 10 ^ 5) * (3 : ℝ) ^ ((1 : ℝ) / 4) < 1 / 10 ∧
    (14 : ℝ) / 10 ^ 5 * (24 : ℝ) ^ ((1 : ℝ) / 4) < 1 / 10 ∧
    -- Part (b)
    Real.sqrt (2 * (120 / 1000)) ≤ 490 / 1000 ∧
    2 * Real.sqrt (120 / 1000) ≤ 693 / 1000 ∧
    (490 : ℝ) / 1000 + (693 / 1000) * (266 : ℝ) ^ ((1 : ℝ) / 4) < 33 / 10 ∧
    (693 : ℝ) / 1000 * (12 : ℝ) ^ ((1 : ℝ) / 4) < 33 / 10 := by
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2_nn : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  have hsqrt2 : Real.sqrt 2 ≤ 1414214 / 1000000 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hrpow4_le : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a ≤ b ^ 4 → a ^ ((1 : ℝ) / 4) ≤ b := by
    intro a b ha hb h
    calc a ^ ((1 : ℝ) / 4) ≤ (b ^ 4) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow ha h (by norm_num)
      _ = b ^ ((4 : ℝ) * (1 / 4)) := by
          rw [← Real.rpow_natCast b 4, ← Real.rpow_mul hb]; norm_num
      _ = b := by norm_num
  have h7e15 : ((7 : ℝ) / 10 ^ 15) ^ ((1 : ℝ) / 4) ≤ 29 / 10 ^ 5 :=
    hrpow4_le _ _ (by norm_num) (by norm_num) (by norm_num)
  have hsqrt58 : Real.sqrt (58 / 1000) ≤ 241 / 1000 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have h3_q : (3 : ℝ) ^ ((1 : ℝ) / 4) ≤ 132 / 100 :=
    hrpow4_le _ _ (by norm_num) (by norm_num) (by norm_num)
  have h24_q : (24 : ℝ) ^ ((1 : ℝ) / 4) ≤ 222 / 100 :=
    hrpow4_le _ _ (by norm_num) (by norm_num) (by norm_num)
  have h266_q : (266 : ℝ) ^ ((1 : ℝ) / 4) ≤ 404 / 100 :=
    hrpow4_le _ _ (by norm_num) (by norm_num) (by norm_num)
  have h12_q : (12 : ℝ) ^ ((1 : ℝ) / 4) ≤ 187 / 100 :=
    hrpow4_le _ _ (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · have h4 : (Real.log 2) ^ 4 < (0.6931471808 : ℝ) ^ 4 := pow_lt_pow_left₀ hlog2 hlog2_nn (by norm_num)
    norm_num at h4; linarith
  · linarith
  · have hnn : 0 ≤ Real.sqrt (58 / 1000) := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ ((7 : ℝ) / 10 ^ 15) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by norm_num) _
    nlinarith
  · norm_num at hsqrt2 ⊢; linarith
  · linarith
  · linarith
  · rw [Real.sqrt_le_iff]; constructor <;> norm_num
  · have h : Real.sqrt (120 / 1000) ≤ 3465 / 10000 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    linarith
  · linarith
  · linarith

/-- **D8 `prop:f26v2-row4` and `prop:f26v2-row5` numerical inequalities:**
- `C₀ = 1.65 × 10²³ + 1`: `8.01 C₀ ≤ 1.33 × 10²⁴`, `16.01 C₀ ≤ 2.65 × 10²⁴`,
- `prop:f26v2-row4` Stage 2 & 3: for `x = ln L ≥ 1.33 × 10²⁴`,
  `x^13 / (0.24 x^5 + 3) - 2 ≥ 4.16 x^8`, `(5 × 10⁻¹³ · 36)^{1/4} < 0.0021`,
  and `2^{-35} · (0.173 x^8) / 4 > 2 · 2.002 x^7 + 20 x`,
- `prop:f26v2-row5` (a) Weyl algebra: for `K, Y, r ≥ 1` with `K ≥ r / 4`,
  `(K/r + 1)(12 Y + 24 r ln(r + 2)) ≤ 60 K Y / r + 24 (K + r) ln(r + 2)`. -/
theorem d8_prop_f26v2_rows45 :
    let C₀ : ℝ := 165 * 10 ^ 21 + 1
    801 / 100 * C₀ ≤ 133 * 10 ^ 22 ∧
    1601 / 100 * C₀ ≤ 265 * 10 ^ 22 ∧
    ((5 : ℝ) / 10 ^ 13 * 36) ^ ((1 : ℝ) / 4) < 21 / 10000 ∧
    (∀ x : ℝ, 133 * 10 ^ 22 ≤ x →
      416 / 100 * x ^ 8 ≤ x ^ 13 / (24 / 100 * x ^ 5 + 3) - 2 ∧
      2 * (2002 / 1000) * x ^ 7 + 20 * x < (2 : ℝ) ^ (-(35 : ℤ)) * (173 / 1000 * x ^ 8) / 4) ∧
    (∀ K Y r : ℝ, 1 ≤ K → 1 ≤ Y → 1 ≤ r → r / 4 ≤ K →
      (K / r + 1) * (12 * Y + 24 * r * Real.log (r + 2)) ≤
        60 * K * Y / r + 24 * (K + r) * Real.log (r + 2)) := by
  intro C₀
  refine ⟨by dsimp [C₀]; norm_num, by dsimp [C₀]; norm_num, ?_, ?_, ?_⟩
  · have h : (5 : ℝ) / 10 ^ 13 * 36 < (21 / 10000 : ℝ) ^ 4 := by norm_num
    calc ((5 : ℝ) / 10 ^ 13 * 36) ^ ((1 : ℝ) / 4)
        < ((21 / 10000 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) := Real.rpow_lt_rpow (by norm_num) h (by norm_num)
      _ = 21 / 10000 := by
          rw [← Real.rpow_natCast (21 / 10000 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  · intro x hx
    have hx_pos : 0 < x := by linarith
    have hx5 : 10 ^ 5 ≤ x ^ 5 := by
      have : (10 : ℝ) ≤ x := by linarith
      exact pow_le_pow_left₀ (by norm_num) this 5
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      have hx8_pos : 0 < x ^ 8 := by positivity
      have h1 : (416 / 100 * x ^ 8 + 2) * (24 / 100 * x ^ 5 + 3) =
          9984 / 10000 * x ^ 13 + 1248 / 100 * x ^ 8 + 48 / 100 * x ^ 5 + 6 := by ring
      rw [h1]
      have h2 : 1248 / 100 * x ^ 8 + 48 / 100 * x ^ 5 + 6 ≤ 16 / 10000 * x ^ 13 := by
        have hx8 : 1 ≤ x ^ 8 := one_le_pow₀ (by linarith)
        have h13 : x ^ 8 * 10 ^ 5 ≤ x ^ 13 := by
          rw [show (13 : ℕ) = 8 + 5 by norm_num, pow_add]
          exact mul_le_mul_of_nonneg_left hx5 (by positivity)
        have h58 : x ^ 5 ≤ x ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
        nlinarith
      linarith
    · have h235 : (2 : ℝ) ^ (-(35 : ℤ)) = 1 / 34359738368 := by norm_num
      rw [h235]
      have hx7_pos : 0 < x ^ 7 := by positivity
      have hx17 : x ≤ x ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
      have hx8_eq : x ^ 8 = x * x ^ 7 := by ring
      rw [hx8_eq]
      nlinarith
  · intro K Y r hK hY hr hKr
    have hr_pos : 0 < r := by linarith
    have hlog_nn : 0 ≤ Real.log (r + 2) := Real.log_nonneg (by linarith)
    have h1 : (K / r + 1) * (12 * Y + 24 * r * Real.log (r + 2)) =
        (12 * K / r + 12) * Y + 24 * (K + r) * Real.log (r + 2) := by
      field_simp [ne_of_gt hr_pos]
    rw [h1]
    have h2 : 12 * K / r + 12 ≤ 60 * K / r := by
      have ha : 12 * r ≤ 48 * K := by linarith
      have hb : 12 ≤ 48 * K / r := (le_div_iff₀ hr_pos).mpr ha
      have hc : 12 * K / r + 48 * K / r = 60 * K / r := by ring
      linarith
    have h3 : (12 * K / r + 12) * Y ≤ 60 * K * Y / r := by
      have : 60 * K * Y / r = (60 * K / r) * Y := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h2 (by linarith)
    linarith

/-- **D8 `prop:f26v2-vino` and `prop:f26v2-fourier` numerical bounds:**
- `1.04 · 3^(1/5) / (ln 3)^4 < 0.89 < 10`,
- `30030 / 5760 < 5.22`,
- `2 · (1.2 × 10^18)^(1/10) < 128.52`,
- `258.1 · exp((1.2 × 10^18)^(1/10) / 3) < 5.18 × 10^11 < 10^12`. -/
theorem d8_prop_f26v2_vino_fourier :
    (104 / 100 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / 5) / (Real.log 3) ^ 4 < 89 / 100 ∧
    (30030 : ℝ) / 5760 < 522 / 100 ∧
    2 * ((12 : ℝ) * 10 ^ 17) ^ ((1 : ℝ) / 10) < 12852 / 100 ∧
    (2581 / 10 : ℝ) * Real.exp (((12 : ℝ) * 10 ^ 17) ^ ((1 : ℝ) / 10) / 3) < 518 * 10 ^ 9 := by
  -- Bound ln 3 > 1.0985 using Real.exp_bound at n = 4 on x = 0.0985
  have hlog3_gt : (10985 / 10000 : ℝ) < Real.log 3 := by
    have he3 : Real.exp (10985 / 10000) < 3 := by
      have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have hb := Real.exp_bound (x := (985 / 10000 : ℝ)) (n := 4)
        (by norm_num) (by norm_num)
      rw [abs_le] at hb
      have h00985 : Real.exp (985 / 10000) < 11036 / 10000 := by
        have h := hb.2
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
        norm_num at h; linarith
      have hsum : Real.exp (10985 / 10000) = Real.exp 1 * Real.exp (985 / 10000) := by
        rw [← Real.exp_add]; norm_num
      rw [hsum]
      nlinarith [Real.exp_pos (985 / 10000)]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he3
  have h3_5 : (3 : ℝ) ^ ((1 : ℝ) / 5) < 12458 / 10000 := by
    have h : (3 : ℝ) < (12458 / 10000 : ℝ) ^ 5 := by norm_num
    calc (3 : ℝ) ^ ((1 : ℝ) / 5) < ((12458 / 10000 : ℝ) ^ 5) ^ ((1 : ℝ) / 5) :=
          Real.rpow_lt_rpow (by norm_num) h (by norm_num)
      _ = 12458 / 10000 := by
          rw [← Real.rpow_natCast (12458 / 10000 : ℝ) 5, ← Real.rpow_mul (by norm_num)]; norm_num
  have h12e17 : ((12 : ℝ) * 10 ^ 17) ^ ((1 : ℝ) / 10) < 64257 / 1000 := by
    have h : (12 : ℝ) * 10 ^ 17 < (64257 / 1000 : ℝ) ^ 10 := by norm_num
    calc ((12 : ℝ) * 10 ^ 17) ^ ((1 : ℝ) / 10) < ((64257 / 1000 : ℝ) ^ 10) ^ ((1 : ℝ) / 10) :=
          Real.rpow_lt_rpow (by norm_num) h (by norm_num)
      _ = 64257 / 1000 := by
          rw [← Real.rpow_natCast (64257 / 1000 : ℝ) 10, ← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨?_, by norm_num, by linarith, ?_⟩
  · have hlog3_pos : 0 < Real.log 3 := by linarith
    have h4 : (10985 / 10000 : ℝ) ^ 4 < (Real.log 3) ^ 4 :=
      pow_lt_pow_left₀ hlog3_gt (by norm_num) (by norm_num)
    rw [div_lt_iff₀ (pow_pos hlog3_pos 4)]
    norm_num at h4; nlinarith
  · -- exp(64.257 / 3) = exp(21.419) = exp(21) * exp(0.419)
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he7 : Real.exp 7 < 10966332 / 10000 := by
      have h1 : Real.exp 7 < (2.7182818286 : ℝ) ^ 7 := by
        rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
        exact pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
      have h2 : (2.7182818286 : ℝ) ^ 7 < 10966332 / 10000 := by norm_num
      linarith
    have he21 : Real.exp 21 < (10966332 / 10000 : ℝ) ^ 3 := by
      rw [show (21 : ℝ) = ((3 : ℕ) : ℝ) * (7 : ℝ) by norm_num, Real.exp_natCast_mul]
      exact pow_lt_pow_left₀ he7 (le_of_lt (Real.exp_pos 7)) (by norm_num)
    have he00419 : Real.exp (419 / 10000 : ℝ) ≤ 1042791 / 1000000 := by
      have hb := Real.exp_bound (x := (419 / 10000 : ℝ)) (n := 4)
        (by norm_num) (by norm_num)
      rw [abs_le] at hb
      have h := hb.2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; linarith
    have he0419 : Real.exp (419 / 1000 : ℝ) ≤ (1042791 / 1000000 : ℝ) ^ 10 := by
      rw [show (419 / 1000 : ℝ) = ((10 : ℕ) : ℝ) * (419 / 10000 : ℝ) by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he00419 10
    have hexp_lt : Real.exp (((12 : ℝ) * 10 ^ 17) ^ ((1 : ℝ) / 10) / 3) < Real.exp (21419 / 1000) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hsplit : Real.exp (21419 / 1000 : ℝ) = Real.exp 21 * Real.exp (419 / 1000 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    have hprod : Real.exp (21419 / 1000 : ℝ) < (10966332 / 10000 : ℝ) ^ 3 * (1042791 / 1000000 : ℝ) ^ 10 := by
      rw [hsplit]
      calc Real.exp 21 * Real.exp (419 / 1000 : ℝ)
          < (10966332 / 10000 : ℝ) ^ 3 * Real.exp (419 / 1000 : ℝ) :=
            mul_lt_mul_of_pos_right he21 (Real.exp_pos _)
        _ ≤ (10966332 / 10000 : ℝ) ^ 3 * (1042791 / 1000000 : ℝ) ^ 10 :=
            mul_le_mul_of_nonneg_left he0419 (by positivity)
    have hnum : (2581 / 10 : ℝ) * ((10966332 / 10000 : ℝ) ^ 3 * (1042791 / 1000000 : ℝ) ^ 10) < 518 * 10 ^ 9 := by
      norm_num
    linarith

/-- **D8 `prop:f26v2-locked`, `prop:f26v2-peak0`, and `thm:f26v2-central` numerical chain:**
- `21 / (256 √2) > 1 / 18 > 1 / 19 > 0.05`,
- `291.708 < 4 π² e² < 291.709` (note: paper prints `291.706` in prose),
- `4 π² e² / (1 / (8 (ln 2)²)) < 1121.22`,
- `1121.22 · (5 × 10^5)² < 2.85 × 10^14` and `1121.22 · (2^17 √11)² < 2.15 × 10^14`,
- `0.899 / (2 π) - 1.04 / 100 - 2 / 200 > 0.1226 > 0.12`,
- `max` of all 7 thresholds equals `4.00 × 10^24`, and `4.00 × 10^24 ≥ 2^39 · 14 + 1`. -/
theorem d8_prop_f26v2_locked_peak0_central :
    (1 / 18 : ℝ) < 21 / (256 * Real.sqrt 2) ∧
    (291708 / 1000 : ℝ) < 4 * π ^ 2 * Real.exp 1 ^ 2 ∧
    4 * π ^ 2 * Real.exp 1 ^ 2 < 291709 / 1000 ∧
    (4 * π ^ 2 * Real.exp 1 ^ 2) / (1 / (8 * (Real.log 2) ^ 2)) < 112122 / 100 ∧
    (112122 / 100 : ℝ) * (5 * 10 ^ 5) ^ 2 < 285 * 10 ^ 12 ∧
    (112122 / 100 : ℝ) * ((2 ^ 17 : ℝ) * Real.sqrt 11) ^ 2 < 215 * 10 ^ 12 ∧
    (1226 / 10000 : ℝ) < (899 / 1000) / (2 * π) - 104 / 10000 - 2 / 200 ∧
    (2 : ℝ) ^ 39 * 14 + 1 ≤ 4 * 10 ^ 24 := by
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < 3.141593 := Real.pi_lt_d6
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hlog2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt2 : Real.sqrt 2 < 1414214 / 1000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi2_lo : (3.141592 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have hpi2_hi : π ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith
  have he2_lo : (2.7182818283 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
  have he2_hi : Real.exp 1 ^ 2 < (2.7182818286 : ℝ) ^ 2 := by nlinarith
  have h4pe_hi : 4 * π ^ 2 * Real.exp 1 ^ 2 < 291709 / 1000 := by nlinarith
  refine ⟨?_, by nlinarith, h4pe_hi, ?_, by norm_num, ?_, ?_, by norm_num⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    have hlog2_sq : (Real.log 2) ^ 2 < (0.6931471808 : ℝ) ^ 2 := by nlinarith
    have hprod : 4 * π ^ 2 * Real.exp 1 ^ 2 * (8 * (Real.log 2) ^ 2) < 112122 / 100 := by
      have h1 : (291709 / 1000 : ℝ) * (8 * (0.6931471808 : ℝ) ^ 2) < 112122 / 100 := by norm_num
      have hnn1 : 0 ≤ 4 * π ^ 2 * Real.exp 1 ^ 2 := by positivity
      have hnn2 : 0 ≤ 8 * (Real.log 2) ^ 2 := by positivity
      nlinarith
    have heq : 112122 / 100 * (1 / (8 * (Real.log 2) ^ 2)) = (112122 / 100) / (8 * (Real.log 2) ^ 2) := by ring
    rw [heq, lt_div_iff₀ (by positivity)]
    exact hprod
  · rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · have h1 : (899 / 1000 : ℝ) / (2 * 3.141593) < (899 / 1000) / (2 * π) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    norm_num at h1; linarith

/-! ## 2. Paper D9 Appendix A.3–A.10 (`carries_every_base.tex`) -/

/-- **D9 `prop:f28-bgr-N`:** for all integers `g ≥ 3` with `b_g = Nat.clog 2 g`,
`(4 + b_g) / (8 g^15) < 10^-5`, `1.04 exp(10^-5) < 2 < 200 g^6 (ln g)^8`, and
`120 g^3 (ln g)^8 + 20 g^6 (ln g)^3 L^-7 + 2 ≤ 200 g^6 (ln g)^8` for `L ≥ 1`. -/
theorem d9_prop_f28_bgr_N {g : ℕ} (hg : 3 ≤ g) {L : ℝ} (hL : 1 ≤ L) :
    let bg : ℝ := (Nat.clog 2 g : ℝ)
    (4 + bg) / (8 * (g : ℝ) ^ 15) < 1 / 10 ^ 5 ∧
    (104 / 100 : ℝ) * Real.exp (1 / 10 ^ 5) < 2 ∧
    2 < 200 * (g : ℝ) ^ 6 * (Real.log (g : ℝ)) ^ 8 ∧
    120 * (g : ℝ) ^ 3 * (Real.log (g : ℝ)) ^ 8 +
      20 * (g : ℝ) ^ 6 * (Real.log (g : ℝ)) ^ 3 * L ^ (-(7 : ℤ)) + 2 ≤
      200 * (g : ℝ) ^ 6 * (Real.log (g : ℝ)) ^ 8 := by
  intro bg
  have hgr : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  -- Bound Nat.clog 2 g ≤ g (in fact clog 2 g ≤ g for all g ≥ 1)
  have hbg_le : bg ≤ (g : ℝ) := by
    have hnat : Nat.clog 2 g ≤ g := by
      rw [Nat.clog_le_iff_le_pow (by norm_num)]
      exact le_of_lt (Nat.lt_two_pow_self)
    dsimp [bg]; exact_mod_cast hnat
  -- Bound ln g ≥ ln 3 > 1 (since e < 3)
  have hlog_ge1 : 1 < Real.log (g : ℝ) := by
    have he3 : Real.exp 1 < (g : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hgr
    exact (Real.lt_log_iff_exp_lt (by linarith)).mpr he3
  have hg14 : (3 : ℝ) ^ 14 ≤ (g : ℝ) ^ 14 := pow_le_pow_left₀ (by norm_num) hgr 14
  have hg15_ge : (3 : ℝ) ^ 14 * (g : ℝ) ≤ (g : ℝ) ^ 15 := by
    rw [show (15 : ℕ) = 14 + 1 by norm_num, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_right hg14 (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
    have h314 : (4782969 : ℝ) = (3 : ℝ) ^ 14 := by norm_num
    nlinarith
  · have h1 : 1 - 1 / 10 ^ 5 ≤ Real.exp (-(1 / 10 ^ 5 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 10 ^ 5 : ℝ))]
    have hinv : Real.exp (1 / 10 ^ 5 : ℝ) ≤ (1 - 1 / 10 ^ 5)⁻¹ := by
      rw [Real.exp_neg] at h1
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 - 1 / 10 ^ 5) h1
      rwa [inv_inv] at this
    have hnum : (104 / 100 : ℝ) * (1 - 1 / 10 ^ 5)⁻¹ < 2 := by norm_num
    linarith
  · have hg6 : (729 : ℝ) ≤ (g : ℝ) ^ 6 := by
      calc (729 : ℝ) = 3 ^ 6 := by norm_num
        _ ≤ (g : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hgr 6
    have hl8 : 1 ≤ (Real.log (g : ℝ)) ^ 8 := one_le_pow₀ (le_of_lt hlog_ge1)
    nlinarith
  · have hg36 : (g : ℝ) ^ 3 ≤ (g : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hl38 : (Real.log (g : ℝ)) ^ 3 ≤ (Real.log (g : ℝ)) ^ 8 :=
      pow_le_pow_right₀ (le_of_lt hlog_ge1) (by norm_num)
    have hL7 : L ^ (-(7 : ℤ)) ≤ 1 := by
      rw [zpow_neg]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hL)
    have h1 : 120 * (g : ℝ) ^ 3 * (Real.log (g : ℝ)) ^ 8 ≤
        120 * (g : ℝ) ^ 6 * (Real.log (g : ℝ)) ^ 8 := by
      have : 0 ≤ (Real.log (g : ℝ)) ^ 8 := by positivity
      nlinarith
    have h2 : 20 * (g : ℝ) ^ 6 * (Real.log (g : ℝ)) ^ 3 * L ^ (-(7 : ℤ)) ≤
        20 * (g : ℝ) ^ 6 * (Real.log (g : ℝ)) ^ 8 := by
      have ha : 20 * (g : ℝ) ^ 6 * (Real.log (g : ℝ)) ^ 3 * L ^ (-(7 : ℤ)) ≤
          20 * (g : ℝ) ^ 6 * (Real.log (g : ℝ)) ^ 3 * 1 :=
        mul_le_mul_of_nonneg_left hL7 (by positivity)
      have hb : 20 * (g : ℝ) ^ 6 * (Real.log (g : ℝ)) ^ 3 ≤
          20 * (g : ℝ) ^ 6 * (Real.log (g : ℝ)) ^ 8 :=
        mul_le_mul_of_nonneg_left hl38 (by positivity)
      linarith
    have h3 : (2 : ℝ) ≤ 60 * (g : ℝ) ^ 6 * (Real.log (g : ℝ)) ^ 8 := by
      have hg6 : (729 : ℝ) ≤ (g : ℝ) ^ 6 := by
        calc (729 : ℝ) = 3 ^ 6 := by norm_num
          _ ≤ (g : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hgr 6
      have hl8 : 1 ≤ (Real.log (g : ℝ)) ^ 8 := one_le_pow₀ (le_of_lt hlog_ge1)
      nlinarith
    linarith

/-- **D9 `prop:f28-even-arcs`, `prop:f28-nonflat`, `prop:f28-rows25`, and `thm:f28-conjL-explicit`:**
- `0.85 t > ln t` for all `t ≥ 2` (in particular `t = δ_g⁻¹`),
- `1 / (16 π g e) - 1 / (20 π g e) = 1 / (80 π g e)`,
- `C_1(g, A) / (20 g^15) = 2.5 A + 30` for `C_1(g, A) = 50 g^15 (A + 12)`,
- `4 c_N(g) (g - 1)^2 K_2(g)^2 ≥ 45 (g - 1)^2 / g^2 ≥ 20 > 12` for all `g ≥ 3`,
- `ln L*(g) = 2 × 10^13 b_g^2 g^30 > 1000 + 400 ln g + 40 ln 17` for all `g ≥ 3`,
- `min(1 / (12 g^18), 1 / (40 π g e)) = 1 / (12 g^18)` for all `g ≥ 3`. -/
theorem d9_prop_f28_chain {g : ℕ} (hg : 3 ≤ g) {A : ℝ} :
    (∀ t : ℝ, 2 ≤ t → Real.log t < 85 / 100 * t) ∧
    (1 / (16 * π * (g : ℝ) * Real.exp 1) - 1 / (20 * π * (g : ℝ) * Real.exp 1) =
      1 / (80 * π * (g : ℝ) * Real.exp 1)) ∧
    ((50 * (g : ℝ) ^ 15 * (A + 12)) / (20 * (g : ℝ) ^ 15) = 5 / 2 * A + 30) ∧
    (20 : ℝ) ≤ 45 * ((g : ℝ) - 1) ^ 2 / (g : ℝ) ^ 2 ∧
    (1000 + 400 * Real.log (g : ℝ) + 40 * Real.log 17 <
      2 * 10 ^ 13 * ((Nat.clog 2 g : ℝ) ^ 2) * (g : ℝ) ^ 30) ∧
    (1 / (12 * (g : ℝ) ^ 18) ≤ 1 / (40 * π * (g : ℝ) * Real.exp 1)) := by
  have hgr : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hg_pos : (0 : ℝ) < (g : ℝ) := by linarith
  have hpi_hi : π < 3.1416 := Real.pi_lt_d4
  have he_hi : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hbg_ge2 : (2 : ℝ) ≤ (Nat.clog 2 g : ℝ) := by
    have hnat : 2 ≤ Nat.clog 2 g := by
      have : 1 < Nat.clog 2 g := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
      omega
    exact_mod_cast hnat
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    -- log t ≤ log 2 + (t - 2) / 2 < 0.7 + 0.5 t - 1 = 0.5 t - 0.3 < 0.85 t
    have hconc : Real.log t ≤ Real.log 2 + (t - 2) / 2 := by
      have hle := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < t / 2)
      rw [Real.log_div (by linarith) (by norm_num)] at hle
      linarith
    linarith [Real.log_two_lt_d9]
  · have hpi_ne : π ≠ 0 := ne_of_gt Real.pi_pos
    have he_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
    field_simp [hpi_ne, ne_of_gt hg_pos, he_ne]; ring
  · have hg15_ne : (g : ℝ) ^ 15 ≠ 0 := pow_ne_zero 15 (ne_of_gt hg_pos)
    field_simp [hg15_ne]; ring
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · have hlogg : Real.log (g : ℝ) ≤ (g : ℝ) := le_trans (Real.log_le_sub_one_of_pos hg_pos) (by linarith)
    have hlog17 : Real.log 17 ≤ 16 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17)]
    have hg30 : (g : ℝ) * 3 ^ 29 ≤ (g : ℝ) ^ 30 := by
      rw [show (30 : ℕ) = 1 + 29 by norm_num, pow_add, pow_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hgr 29) (by linarith)
    have hbg2 : (4 : ℝ) ≤ (Nat.clog 2 g : ℝ) ^ 2 := by nlinarith
    have h329 : (10 ^ 10 : ℝ) < (3 : ℝ) ^ 29 := by norm_num
    nlinarith
  · apply one_div_le_one_div_of_le (by positivity)
    have hg17 : (3 : ℝ) ^ 17 ≤ (g : ℝ) ^ 17 := pow_le_pow_left₀ (by norm_num) hgr 17
    have hg18 : (3 : ℝ) ^ 17 * (g : ℝ) ≤ (g : ℝ) ^ 18 := by
      rw [show (18 : ℕ) = 17 + 1 by norm_num, pow_add, pow_one]
      exact mul_le_mul_of_nonneg_right hg17 (by linarith)
    have hpi_e : 40 * π * Real.exp 1 < 400 := by nlinarith [Real.pi_pos, Real.exp_pos 1]
    have h317 : (1000 : ℝ) < 12 * (3 : ℝ) ^ 17 := by norm_num
    nlinarith

#print axioms d8_lem_f26v2_div
#print axioms d8_prop_f26v2_row2
#print axioms d8_prop_f26v2_rows45
#print axioms d8_prop_f26v2_vino_fourier
#print axioms d8_prop_f26v2_locked_peak0_central
#print axioms d9_prop_f28_bgr_N
#print axioms d9_prop_f28_chain

end DigitSums.ExplicitChainsD8D9
