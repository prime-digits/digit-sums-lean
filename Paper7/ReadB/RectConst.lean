/-
  ReadB/RectConst.lean — the choice of γ (paper eq:gamma).  With γ = 1/Q⁴,
  r = min(1, (K₀+1) e^{-M(1+4 log Q)^32}), α = γ r³ = r³/Q⁴ and ω = √γ r³ = r³/Q², the three
  conditions hold once Q exceeds an explicit threshold:
    3α log 2 + h(3α) ≤ ω/128,   3ω h(3L/Q⁴) ≤ α log 2/16,   α/2 + 3ω/2 ≤ r²/32.
  The polylogarithmic factor log(1/r) is absorbed by (1+4 log Q)^32 ≤ 5^32 · 32! · Q.
-/
import Mathlib
import ReadB.Numerics
import ReadB.RectBridge

open Finset Real

namespace ReadB

/-- `r ≥ e^{-MP}` for `r = min(1, (K₀+1) e^{-MP})`. -/
theorem r_ge {K₀ M P : ℝ} (hK : 0 ≤ K₀) (hM : 0 ≤ M) (hP : 0 ≤ P) :
    Real.exp (-(M * P)) ≤ min 1 ((K₀ + 1) * Real.exp (-(M * P))) := by
  apply le_min
  · rw [Real.exp_le_one_iff]; nlinarith
  · have := Real.exp_pos (-(M * P)); nlinarith

set_option maxHeartbeats 2000000 in
theorem const_K1 {M K₀ Q : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K₀) (hQ1 : 1 ≤ Q) (hlQ : 1 ≤ Real.log Q)
    (hQ : 384 * (3 * M + 3) * (5 ^ 32 * (Nat.factorial 32 : ℝ)) ≤ Q) :
    let r := min 1 ((K₀ + 1) * Real.exp (-(M * (1 + 4 * Real.log Q) ^ 32)))
    3 * (r ^ 3 / Q ^ 4) * Real.log 2 + binEntropy (3 * (r ^ 3 / Q ^ 4)) ≤ (r ^ 3 / Q ^ 2) / 128 := by
  intro r
  set P := (1 + 4 * Real.log Q) ^ 32 with hPdef
  set C := 5 ^ 32 * (Nat.factorial 32 : ℝ) with hC
  have hQ0 : 0 < Q := by linarith
  have hP1 : 1 + 4 * Real.log Q ≤ P := by
    have hb : 1 ≤ 1 + 4 * Real.log Q := by linarith
    calc 1 + 4 * Real.log Q = (1 + 4 * Real.log Q) ^ 1 := (pow_one _).symm
      _ ≤ P := pow_le_pow_right₀ hb (by norm_num)
  have hP0 : 0 ≤ P := by linarith
  have hPC : P ≤ C * Q := polylog_le hQ0 hlQ
  have hrlo := r_ge hK hM hP0
  have hr0 : 0 < r := lt_of_lt_of_le (Real.exp_pos _) hrlo
  have hr1 : r ≤ 1 := min_le_left _ _
  have hlogr : -(M * P) ≤ Real.log r := by
    rw [← Real.log_exp (-(M * P))]; exact Real.log_le_log (Real.exp_pos _) hrlo
  set α := r ^ 3 / Q ^ 4 with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 / Q ^ 4 := by
    rw [hα]; apply div_le_div_of_nonneg_right _ (by positivity)
    calc r ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hr0.le hr1 3
      _ = 1 := one_pow 3
  have hQ4 : 1 ≤ Q ^ 4 := one_le_pow₀ hQ1
  have h3α : 3 * α < 1 := by
    have : 1 / Q ^ 4 ≤ 1 := by rw [div_le_one (by positivity)]; exact hQ4
    have : Q ^ 4 ≥ 1 := hQ4
    have hQ4' : 3 ≤ 3 * Q ^ 4 := by linarith
    -- α ≤ 1/Q⁴ and Q ≥ 384·... ≥ 4, so 3α < 1
    have hQ4big : 4 ≤ Q ^ 4 := by
      have : (4 : ℝ) ≤ Q := by
        have : (0 : ℝ) < 384 * (3 * M + 3) * C := by rw [hC]; positivity
        have h1 : (4 : ℝ) ≤ 384 * (3 * M + 3) * C := by
          have hC1 : (1 : ℝ) ≤ C := by
            rw [hC]
            have : (1 : ℝ) ≤ (Nat.factorial 32 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero 32)
            have : (1 : ℝ) ≤ 5 ^ 32 := one_le_pow₀ (by norm_num)
            nlinarith
          nlinarith
        linarith
      calc (4 : ℝ) ≤ Q := this
        _ ≤ Q ^ 4 := by
          calc Q = Q ^ 1 := (pow_one Q).symm
            _ ≤ Q ^ 4 := pow_le_pow_right₀ hQ1 (by norm_num)
    have : α ≤ 1 / 4 := hα1.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    linarith
  have hh := binEntropy_le_mul_log (by positivity : 0 < 3 * α) h3α
  -- log(1/(3α)) ≤ 4 log Q + 3 M P
  have hlog : Real.log (1 / (3 * α)) ≤ 4 * Real.log Q + 3 * (M * P) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hα0.ne', hα,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    push_cast
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hbound : 3 * α * Real.log 2 + binEntropy (3 * α) ≤ 3 * α * ((3 * M + 3) * P) := by
    have h1 : 3 * α * Real.log 2 ≤ 3 * α * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
    have h2 : 3 * α * (1 + Real.log (1 / (3 * α))) ≤ 3 * α * (1 + 4 * Real.log Q + 3 * (M * P)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 2 + 4 * Real.log Q + 3 * (M * P) ≤ (3 * M + 3) * P := by
      have : (3 * M + 3) * P = 3 * (M * P) + 3 * P := by ring
      rw [this]; linarith
    have h4 : 3 * α * (2 + 4 * Real.log Q + 3 * (M * P)) ≤ 3 * α * ((3 * M + 3) * P) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have e1 : 3 * α * (2 + 4 * Real.log Q + 3 * (M * P))
        = 3 * α * 1 + 3 * α * (1 + 4 * Real.log Q + 3 * (M * P)) := by ring
    linarith
  refine hbound.trans ?_
  -- 3 α (3M+3) P ≤ 3 (r³/Q⁴)(3M+3) C Q ≤ r³/(128 Q²)
  have hPC' : (3 * M + 3) * P ≤ (3 * M + 3) * (C * Q) := mul_le_mul_of_nonneg_left hPC (by positivity)
  have e : 3 * α * ((3 * M + 3) * (C * Q)) = r ^ 3 / Q ^ 2 * (3 * (3 * M + 3) * C / Q) := by
    rw [hα]; field_simp
  have hfin : 3 * (3 * M + 3) * C / Q ≤ 1 / 128 := by
    rw [div_le_iff₀ hQ0]
    calc 3 * (3 * M + 3) * C = (384 * (3 * M + 3) * C) / 128 := by ring
      _ ≤ Q / 128 := div_le_div_of_nonneg_right hQ (by norm_num)
      _ = 1 / 128 * Q := by ring
  calc 3 * α * ((3 * M + 3) * P) ≤ 3 * α * ((3 * M + 3) * (C * Q)) :=
        mul_le_mul_of_nonneg_left hPC' (by positivity)
    _ = r ^ 3 / Q ^ 2 * (3 * (3 * M + 3) * C / Q) := e
    _ ≤ r ^ 3 / Q ^ 2 * (1 / 128) := mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = _ := by ring

theorem const_K2 {L Q r : ℝ} (hL : 1 ≤ L) (hQ1 : 1 ≤ Q) (hQ : 1044 * L ≤ Q) (hr0 : 0 < r) :
    3 * (r ^ 3 / Q ^ 2) * binEntropy (3 * (L / Q ^ 4)) ≤ (r ^ 3 / Q ^ 4) * Real.log 2 / 16 := by
  have hQ0 : 0 < Q := by linarith
  have hQ4 : Q ≤ Q ^ 4 := by
    calc Q = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ 4 := pow_le_pow_right₀ hQ1 (by norm_num)
  set y := 3 * (L / Q ^ 4) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by
    rw [hy, mul_div_assoc', div_lt_one (by positivity)]
    nlinarith
  have hh := binEntropy_le_mul_log hy0 hy1
  have hlog : 1 + Real.log (1 / y) ≤ 5 * Q := by
    rw [hy, one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow]
    have h1 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log L := Real.log_nonneg hL
    have h3 : Real.log Q ≤ Q - 1 := Real.log_le_sub_one_of_pos hQ0
    push_cast; linarith
  have hhy : binEntropy y ≤ y * (5 * Q) :=
    hh.trans (mul_le_mul_of_nonneg_left hlog hy0.le)
  have hlog2 := log_two_gt
  have e : 3 * (r ^ 3 / Q ^ 2) * (y * (5 * Q)) = (r ^ 3 / Q ^ 4) * (45 * L / Q) := by
    rw [hy]; field_simp; ring
  have hfin : 45 * L / Q ≤ Real.log 2 / 16 := by
    rw [div_le_iff₀ hQ0]; nlinarith
  calc 3 * (r ^ 3 / Q ^ 2) * binEntropy y ≤ 3 * (r ^ 3 / Q ^ 2) * (y * (5 * Q)) :=
        mul_le_mul_of_nonneg_left hhy (by positivity)
    _ = (r ^ 3 / Q ^ 4) * (45 * L / Q) := e
    _ ≤ (r ^ 3 / Q ^ 4) * (Real.log 2 / 16) := mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = _ := by ring

theorem const_K3 {Q r : ℝ} (hQ : 8 ≤ Q) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (r ^ 3 / Q ^ 4) / 2 + 3 * (r ^ 3 / Q ^ 2) / 2 ≤ r ^ 2 / 32 := by
  have hQ0 : 0 < Q := by linarith
  have hQ2 : 64 ≤ Q ^ 2 := by nlinarith
  have hQ42 : Q ^ 2 ≤ Q ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h1 : r ^ 3 / Q ^ 4 ≤ r ^ 3 / Q ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hQ42
  have h2 : r ^ 3 / Q ^ 2 ≤ r ^ 2 / 64 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : r ^ 3 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
    nlinarith
  linarith

end ReadB
