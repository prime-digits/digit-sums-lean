import Mathlib
import DigitSums.D8Sec8Row4
import DigitSums.D8Sec8Row5Hbot
import DigitSums.D8RowResidual2
import DigitSums.D8B3v2Props

/-!
# Paper D8 Section 8 — Explicit Row 5 (`prop:b3v2-row5` and `prop:f26v2-row5`)

Formalizes Row 5 as printed at the explicit paper thresholds with zero existential `∃ L₅`:
* `prop_b3v2_row5_explicit`: Paper D8 §8.5 Proposition `prop:b3v2-row5` at `ln L ≥ 2.30 × 10⁸`,
  giving `sup_{|β| ≤ 5·10⁵ √(ln L / L)} |S_n(1/2 + β)| ≤ n L^{-10}`.
* `prop_f26v2_row5_explicit`: Paper D8 §8.2 Proposition `prop:f26v2-row5` at `ln L ≥ 2.65 × 10²⁴`,
  giving `sup_{|β| ≤ 5·10⁵ √(ln L / L)} |S_n(1/2 + β)| ≤ n L^{-10}`.
-/

set_option autoImplicit false

namespace DigitSums.D8Sec8Row5

open Finset Real DigitSums DigitSums.D8Coverage DigitSums.D8Interfaces
open DigitSums.D8RowResidual DigitSums.D8RowResidual2 DigitSums.D8RowResidual5
open DigitSums.D8Analytic5 DigitSums.D8B3v2Variant DigitSums.D8B3v2Props
open DigitSums.D8Sec8Row4 DigitSums.D8Sec8Row5Hbot

private lemma exp_x_div_40_gt_l19 {x : ℝ} (hx : 230 * 10 ^ 6 ≤ x) :
    (10 ^ 10 : ℝ) * x ^ 19 < Real.exp (x / 40) := by
  have hx1 : 1 ≤ x := by linarith
  have h1 : x / 1600 ≤ Real.exp (x / 1600) := by linarith [Real.add_one_le_exp (x / 1600)]
  have h2 : 10 * x ≤ (x / 1600) ^ 2 := by nlinarith
  have h3 : 10 * x ≤ Real.exp (x / 800) := by
    have heq : (Real.exp (x / 1600)) ^ 2 = Real.exp (x / 800) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    calc 10 * x ≤ (x / 1600) ^ 2 := h2
      _ ≤ (Real.exp (x / 1600)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (x / 800) := heq
  have h20 : (10 * x) ^ 20 ≤ Real.exp (x / 40) := by
    have heq : (Real.exp (x / 800)) ^ 20 = Real.exp (x / 40) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    calc (10 * x) ^ 20 ≤ (Real.exp (x / 800)) ^ 20 := pow_le_pow_left₀ (by positivity) h3 20
      _ = Real.exp (x / 40) := heq
  have hmul : (10 * x) ^ 20 = (10 : ℝ) ^ 20 * x ^ 20 := by rw [mul_pow]
  have hx19_20 : x ^ 19 ≤ x ^ 20 := pow_le_pow_right₀ hx1 (by norm_num)
  have hx19_pos : 0 < x ^ 19 := by positivity
  nlinarith

private lemma row5_term1 {L n : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L) :
    (L : ℝ) * Real.sqrt ((n : ℝ) * (2 * (n : ℝ) * ((L : ℝ) ^ 34)⁻¹)) ≤
      (1 / 4 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 := by
  have hLpos := D8Sec8Row4.L_pos_of_log_ge hlogL
  have hbigL := D8Sec8Row4.exp_ge_x25 hlogL
  have hl1 : (1 : ℝ) ≤ Real.log L := by linarith
  have h1l25 : (1 : ℝ) ≤ Real.log L ^ 25 := one_le_pow₀ hl1 (n := 25)
  have hL2 : (2 : ℝ) ≤ (L : ℝ) := by linarith [Real.exp_log hLpos]
  have heq : (n : ℝ) * (2 * (n : ℝ) * ((L : ℝ) ^ 34)⁻¹) =
      ((1 / 4 : ℝ) * (n : ℝ) / (L : ℝ) ^ 11) ^ 2 * (32 / (L : ℝ) ^ 12) := by field_simp; ring
  rw [heq]
  have h32 : 32 / (L : ℝ) ^ 12 ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc (32 : ℝ) ≤ 2 ^ 12 := by norm_num
      _ ≤ (L : ℝ) ^ 12 := pow_le_pow_left₀ (by norm_num) hL2 12
  have hsq : Real.sqrt (((1 / 4 : ℝ) * (n : ℝ) / (L : ℝ) ^ 11) ^ 2 * (32 / (L : ℝ) ^ 12)) ≤
      (1 / 4 : ℝ) * (n : ℝ) / (L : ℝ) ^ 11 :=
    (Real.sqrt_le_sqrt (mul_le_of_le_one_right (sq_nonneg _) h32)).trans (Real.sqrt_sq (by positivity)).le
  calc (L : ℝ) * Real.sqrt _ ≤ (L : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) / (L : ℝ) ^ 11) :=
        mul_le_mul_of_nonneg_left hsq hLpos.le
    _ = (1 / 4 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 := by field_simp

private lemma row5_term2 {L n : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L) (hn : InRange n L)
    {WP : ℝ} (hWP : WP ≤ Real.exp (10 ^ 15 * Real.log L ^ 2)) :
    (L : ℝ) * WP ≤ (1 / 4 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 := by
  have hLpos := D8Sec8Row4.L_pos_of_log_ge hlogL
  have hbigL := D8Sec8Row4.exp_ge_x25 hlogL
  set l := Real.log L
  have hl1 : (1 : ℝ) ≤ l := by linarith
  have h1l25 : (1 : ℝ) ≤ l ^ 25 := one_le_pow₀ hl1 (n := 25)
  have hLexp : Real.exp l = (L : ℝ) := Real.exp_log hLpos
  have hnlow : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
  have h2L : 4 * (L : ℝ) ^ 11 * Real.exp (10 ^ 15 * l ^ 2) ≤ (2 : ℝ) ^ (L - 1) := by
    have hL11 : (L : ℝ) ^ 11 = Real.exp (11 * l) := by rw [← hLexp, ← Real.exp_natCast_mul]; norm_num
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
        _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
    have hpow2 : Real.exp ((1 / 2 : ℝ) * (L : ℝ)) ≤ (2 : ℝ) ^ (L - 1) := by
      have hlog2 : (0.6 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hL2 : 2 ≤ L := by
        have : (2 : ℝ) ≤ (L : ℝ) := by linarith
        exact_mod_cast this
      rw [show (2 : ℝ) ^ (L - 1) = Real.exp (((L - 1 : ℕ) : ℝ) * Real.log 2) by
        rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]]
      apply Real.exp_le_exp.2
      rw [Nat.cast_sub (by omega)]; push_cast; nlinarith
    have hl2_le25 : l ^ 2 ≤ l ^ 25 := pow_le_pow_right₀ hl1 (by norm_num)
    have hl1_le25 : l ≤ l ^ 25 := by simpa using pow_le_pow_right₀ hl1 (show 1 ≤ 25 by norm_num)
    calc 4 * (L : ℝ) ^ 11 * Real.exp (10 ^ 15 * l ^ 2)
        ≤ Real.exp 2 * Real.exp (11 * l) * Real.exp (10 ^ 15 * l ^ 2) := by
          rw [hL11]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (2 + 11 * l + 10 ^ 15 * l ^ 2) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp ((1 / 2 : ℝ) * (L : ℝ)) := Real.exp_le_exp.2 (by nlinarith)
      _ ≤ (2 : ℝ) ^ (L - 1) := hpow2
  rw [le_div_iff₀ (by positivity)]
  have hmul : 4 * ((L : ℝ) * WP * (L : ℝ) ^ 10) ≤ (n : ℝ) := by
    have : 4 * ((L : ℝ) * WP * (L : ℝ) ^ 10) = 4 * (L : ℝ) ^ 11 * WP := by ring
    rw [this]
    calc 4 * (L : ℝ) ^ 11 * WP
        ≤ 4 * (L : ℝ) ^ 11 * Real.exp (10 ^ 15 * l ^ 2) := mul_le_mul_of_nonneg_left hWP (by positivity)
      _ ≤ (2 : ℝ) ^ (L - 1) := h2L
      _ ≤ (n : ℝ) := hnlow
  linarith

private lemma row5_term3 {L n k_ρ2 ρ₂ : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L)
    (hk2 : k_ρ2 ≤ 20) (hρ2_ge : (L : ℝ) / Real.log L ^ k_ρ2 - 1 < (ρ₂ : ℝ))
    {WP Ecard : ℝ} (_hWP0 : 0 ≤ WP) (hWP : WP ≤ Real.exp (10 ^ 15 * Real.log L ^ 2))
    (hE0 : 0 ≤ Ecard) (hE : Ecard ≤ 4 * (n : ℝ) * ((2 : ℝ) ^ (3 * ρ₂))⁻¹) :
    2 * (L : ℝ) * WP * Ecard ≤ (1 / 4 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 := by
  have hLpos := D8Sec8Row4.L_pos_of_log_ge hlogL
  have hbigL := D8Sec8Row4.exp_ge_x25 hlogL
  set l := Real.log L
  have hl1 : (1 : ℝ) ≤ l := by linarith
  have h1l25 : (1 : ℝ) ≤ l ^ 25 := one_le_pow₀ hl1 (n := 25)
  have hLexp : Real.exp l = (L : ℝ) := Real.exp_log hLpos
  have hL10_eq : (L : ℝ) ^ 10 = Real.exp (10 * l) := by
    rw [← hLexp, ← Real.exp_natCast_mul]; norm_num
  have h8 : ((2 : ℝ) ^ (3 * ρ₂))⁻¹ ≤ Real.exp (-2 * (ρ₂ : ℝ)) := by
    have he2 : Real.exp 2 ≤ 8 := by
      have := Real.exp_one_lt_d9
      have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [e]; nlinarith [Real.exp_pos 1]
    have : Real.exp (2 * (ρ₂ : ℝ)) ≤ (2 : ℝ) ^ (3 * ρ₂) := by
      rw [show (2 * (ρ₂ : ℝ)) = (ρ₂ : ℝ) * 2 by ring, Real.exp_natCast_mul, pow_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 2).le (by norm_num; linarith) ρ₂
    rw [show (-2 * (ρ₂ : ℝ)) = -(2 * (ρ₂ : ℝ)) by ring, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) this
  have hρ2_huge : 20 * l + 10 ^ 15 * l ^ 2 + 10 ≤ 2 * (ρ₂ : ℝ) := by
    have h1 : (20 * l + 10 ^ 15 * l ^ 2 + 12) * l ^ k_ρ2 ≤ (L : ℝ) := by
      have hl2 : l ^ 2 * l ^ k_ρ2 ≤ l ^ 25 := by rw [← pow_add]; exact pow_le_pow_right₀ hl1 (by omega)
      have hl1' : l * l ^ k_ρ2 ≤ l ^ 25 := by rw [← pow_succ']; exact pow_le_pow_right₀ hl1 (by omega)
      have hlk : l ^ k_ρ2 ≤ l ^ 25 := pow_le_pow_right₀ hl1 (by omega)
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ l) k_ρ2]
    have h2 : 20 * l + 10 ^ 15 * l ^ 2 + 12 ≤ (L : ℝ) / l ^ k_ρ2 := (le_div_iff₀ (by positivity)).2 h1
    linarith
  have h32 : (32 : ℝ) ≤ Real.exp 10 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (32 : ℝ) ≤ 2 ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he 10
      _ = Real.exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
  have hmul : 2 * (L : ℝ) * WP * Ecard * 4 ≤ (n : ℝ) * Real.exp (-10 * l) := by
    have hE' := hE.trans (mul_le_mul_of_nonneg_left h8 (by positivity))
    calc 2 * (L : ℝ) * WP * Ecard * 4
        ≤ 2 * (L : ℝ) * Real.exp (10 ^ 15 * l ^ 2) * (4 * (n : ℝ) * Real.exp (-2 * (ρ₂ : ℝ))) * 4 := by gcongr
      _ = (n : ℝ) * (32 * Real.exp l * Real.exp (10 ^ 15 * l ^ 2) * Real.exp (-2 * (ρ₂ : ℝ))) := by
          rw [← hLexp]; ring
      _ ≤ (n : ℝ) * (Real.exp 10 * Real.exp l * Real.exp (10 ^ 15 * l ^ 2) * Real.exp (-2 * (ρ₂ : ℝ))) := by gcongr
      _ = (n : ℝ) * Real.exp (10 + l + 10 ^ 15 * l ^ 2 + (-2 * (ρ₂ : ℝ))) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ (n : ℝ) * Real.exp (-10 * l) := by gcongr; linarith
  have hdiv : (n : ℝ) * Real.exp (-10 * l) = (n : ℝ) / (L : ℝ) ^ 10 := by
    rw [hL10_eq, div_eq_mul_inv, ← Real.exp_neg]; ring_nf
  have h4 : (1 / 4 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 = ((n : ℝ) / (L : ℝ) ^ 10) / 4 := by ring
  rw [h4]; linarith

private lemma row5_term4 {L n m : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L)
    (hm_le : (m : ℝ) ≤ 5 * Real.log L ^ 18)
    {WFF WP : ℝ} (hWFF0 : 0 ≤ WFF) (hWFF : WFF ≤ ((L : ℝ) ^ 2) ^ m)
    (hWP0 : 0 ≤ WP) (hWP : WP ≤ Real.exp (10 ^ 15 * Real.log L ^ 2)) :
    WFF * WP * (100000 * (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ ((1 / 20 : ℝ) / 2))) ≤
      (1 / 4 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 := by
  have hLpos := D8Sec8Row4.L_pos_of_log_ge hlogL
  set l := Real.log L
  have hl1 : (1 : ℝ) ≤ l := by linarith
  have hLexp : Real.exp l = (L : ℝ) := Real.exp_log hLpos
  have hL10_eq : (L : ℝ) ^ 10 = Real.exp (10 * l) := by
    rw [← hLexp, ← Real.exp_natCast_mul]; norm_num
  have hL40_eq : Real.exp (l / 40) = (L : ℝ) ^ ((1 / 20 : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos hLpos]; congr 1; ring
  have hL40_gt : (10 ^ 10 : ℝ) * l ^ 19 < (L : ℝ) ^ ((1 / 20 : ℝ) / 2) := by
    rw [← hL40_eq]; exact exp_x_div_40_gt_l19 hlogL
  have hWFF_exp : WFF ≤ Real.exp (10 * l ^ 19) := by
    refine hWFF.trans ?_
    rw [← hLexp, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.2
    push_cast
    have hpow : l ^ 18 * l = l ^ 19 := by ring
    nlinarith
  have h400k : (400000 : ℝ) ≤ Real.exp 20 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (400000 : ℝ) ≤ 2 ^ 20 := by norm_num
      _ ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) he 20
      _ = Real.exp 20 := by rw [← Real.exp_natCast_mul]; norm_num
  have hexp_dom : 20 + 10 * l ^ 19 + 10 ^ 15 * l ^ 2 + (-(1 / 4) * (L : ℝ) ^ ((1 / 20 : ℝ) / 2)) ≤ -10 * l := by
    have hl2_le19 : l ^ 2 ≤ l ^ 19 := pow_le_pow_right₀ hl1 (by norm_num)
    have hl1_le19 : l ≤ l ^ 19 := by simpa using pow_le_pow_right₀ hl1 (show 1 ≤ 19 by norm_num)
    have h1_le19 : (1 : ℝ) ≤ l ^ 19 := one_le_pow₀ hl1 (n := 19)
    have hl17 : (10 ^ 15 : ℝ) ≤ l ^ 17 := by
      have h10 : (10 : ℝ) ≤ l := by linarith
      calc (10 ^ 15 : ℝ) ≤ 10 ^ 17 := by norm_num
        _ ≤ l ^ 17 := pow_le_pow_left₀ (by norm_num) h10 17
    have h15l2 : 10 ^ 15 * l ^ 2 ≤ l ^ 19 := by
      have : l ^ 19 = l ^ 17 * l ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hl17 (sq_nonneg l)
    linarith
  have hmul : WFF * WP * (100000 * (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ ((1 / 20 : ℝ) / 2))) * 4 ≤
      (n : ℝ) * Real.exp (-10 * l) := by
    calc _ = (n : ℝ) * (400000 * WFF * WP * Real.exp (-(1 / 4) * (L : ℝ) ^ ((1 / 20 : ℝ) / 2))) := by ring
      _ ≤ (n : ℝ) * (Real.exp 20 * Real.exp (10 * l ^ 19) * Real.exp (10 ^ 15 * l ^ 2) *
            Real.exp (-(1 / 4) * (L : ℝ) ^ ((1 / 20 : ℝ) / 2))) := by gcongr
      _ = (n : ℝ) * Real.exp (20 + 10 * l ^ 19 + 10 ^ 15 * l ^ 2 + (-(1 / 4) * (L : ℝ) ^ ((1 / 20 : ℝ) / 2))) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ (n : ℝ) * Real.exp (-10 * l) := by gcongr
  have hdiv : (n : ℝ) * Real.exp (-10 * l) = (n : ℝ) / (L : ℝ) ^ 10 := by
    rw [hL10_eq, div_eq_mul_inv, ← Real.exp_neg]; ring_nf
  have h4 : (1 / 4 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 = ((n : ℝ) / (L : ℝ) ^ 10) / 4 := by ring
  rw [h4]; linarith

/-- Unified explicit double-peeling + `sn_half_bound` + `propHbot_explicit` proof for Row 5,
yielding `‖Sn n (1/2 + β)‖ ≤ n / L^10` for all `|β| ≤ 5·10⁵ √(ln L / L)`. -/
private theorem row5_double_peel_to_nearHalf {L n k_E k_mid k_ρ1 k_ρ2 : ℕ} {C0 : ℝ}
    (hlogL : 230 * 10 ^ 6 ≤ Real.log L)
    (hn : InRange n L)
    (hC0pos : 1 ≤ C0)
    (hk_E : k_E = 6 ∨ k_E = 8)
    (hk_mid : k_mid = 13 ∨ k_mid = 18)
    (hk_ρ1 : k_ρ1 = 5 ∨ k_ρ1 = 7)
    (hk_ρ2 : k_ρ2 = k_mid + 1)
    (hrun1_dom : 9 * C0 * Real.log L ^ 4 ≤ Real.log L ^ k_ρ1)
    (hC0_mid : C0 * Real.log L ^ 4 ≤ Real.log L ^ k_mid)
    (hTtot : (L : ℝ) ^ ((1 : ℝ) / 20) < (Ttot n L : ℝ))
    (hrow_top : (Tj n L ((L : ℝ) / 2) ((L : ℝ) - (⌈Real.log L ^ k_E⌉₊ : ℕ)) : ℝ) < C0 * Real.log L ^ 4)
    (hrow_mid : (Tj n L (0.26 * (L : ℝ)) ((L : ℝ) / 2) : ℝ) < Real.log L ^ k_mid) :
    ∀ β : ℝ, |β| ≤ 5 * 10 ^ 5 * Real.sqrt (Real.log L / L) →
      ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ (n : ℝ) / (L : ℝ) ^ 10 := by
  have hLpos := D8Sec8Row4.L_pos_of_log_ge hlogL
  have hbigL := D8Sec8Row4.exp_ge_x25 hlogL
  set l := Real.log L with hl
  have hl_ge : (230 * 10 ^ 6 : ℝ) ≤ l := hlogL
  have hl1 : (1 : ℝ) ≤ l := by linarith only [hl_ge]
  have h1l25 : (1 : ℝ) ≤ l ^ 25 := one_le_pow₀ hl1 (n := 25)
  have hLexp : Real.exp l = (L : ℝ) := Real.exp_log hLpos
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by linarith only [hbigL, h1l25, hLexp]
  have hL40_eq : Real.exp (l / 40) = (L : ℝ) ^ ((1 / 20 : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos hLpos]; congr 1; ring
  have hL40_gt : (10 ^ 10 : ℝ) * l ^ 19 < (L : ℝ) ^ ((1 / 20 : ℝ) / 2) := by
    rw [← hL40_eq]; exact exp_x_div_40_gt_l19 hl_ge
  have hL20_ge : (L : ℝ) ^ ((1 / 20 : ℝ) / 2) ≤ (L : ℝ) ^ ((1 : ℝ) / 20) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hlE_le_mid : l ^ k_E ≤ l ^ k_mid := pow_le_pow_right₀ hl1 (by omega)
  have hlmid_le18 : l ^ k_mid ≤ l ^ 18 := pow_le_pow_right₀ hl1 (by omega)
  have hl18_le19 : l ^ 18 ≤ l ^ 19 := pow_le_pow_right₀ hl1 (by norm_num)
  have hlρ1_le_ρ2 : l ^ k_ρ1 ≤ l ^ k_ρ2 := pow_le_pow_right₀ hl1 (by omega)
  have hlρ2_le25 : l ^ k_ρ2 ≤ l ^ 25 := pow_le_pow_right₀ hl1 (by omega)
  have hlE_le25 : l ^ k_E ≤ l ^ 25 := pow_le_pow_right₀ hl1 (by omega)
  set E_star := ⌈l ^ k_E⌉₊
  have hE_ge1 : 1 ≤ E_star := Nat.ceil_pos.2 (by positivity)
  have hE_lt : (E_star : ℝ) < l ^ k_E + 1 := Nat.ceil_lt_add_one (by positivity)
  have hE_le_L : E_star ≤ L := by
    have : (E_star : ℝ) ≤ (L : ℝ) := by linarith only [hE_lt, hlE_le25, hbigL, hLexp, h1l25]
    exact_mod_cast this
  set ρ₁ := ⌊(L : ℝ) / l ^ k_ρ1⌋₊
  set ρ₂ := ⌊(L : ℝ) / l ^ k_ρ2⌋₊
  have hρ2_le_ρ1 : ρ₂ ≤ ρ₁ := Nat.floor_le_floor (div_le_div_of_nonneg_left hLpos.le (by positivity) hlρ1_le_ρ2)
  have hρ1_le : (ρ₁ : ℝ) ≤ (L : ℝ) / l ^ k_ρ1 := Nat.floor_le (by positivity)
  have hρ2_le : (ρ₂ : ℝ) ≤ (L : ℝ) / l ^ k_ρ2 := Nat.floor_le (by positivity)
  have hρ2_ge : (L : ℝ) / l ^ k_ρ2 - 1 < (ρ₂ : ℝ) := Nat.sub_one_lt_floor _
  have hρ2_pos : 1 ≤ ρ₂ := by
    have h1 : (2 : ℝ) ≤ (L : ℝ) / l ^ k_ρ2 := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hlρ2_le25, hbigL, hLexp, h1l25]
    have : (1 : ℝ) ≤ (ρ₂ : ℝ) := by linarith only [h1, hρ2_ge]
    exact_mod_cast this
  -- Step A: Top run `[a₁, b₁) ⊆ [⌈L/2⌉₊, L - E_star)`
  set A₁ := ⌈(L : ℝ) / 2⌉₊
  set B₁ := L - E_star
  have hA1_ge : (L : ℝ) / 2 ≤ (A₁ : ℝ) := Nat.le_ceil _
  have hA1_lt : (A₁ : ℝ) < (L : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hB1_eq : (B₁ : ℝ) = (L : ℝ) - (E_star : ℝ) := Nat.cast_sub hE_le_L
  have hA1_lt_B1 : A₁ < B₁ := by
    have : (A₁ : ℝ) < (B₁ : ℝ) := by linarith only [hA1_lt, hB1_eq, hE_lt, hlE_le25, hbigL, hLexp, h1l25]
    exact_mod_cast this
  have hB1_lt_L : B₁ < L := by omega
  have hTr1 : Tj n L A₁ B₁ ≤ ⌊C0 * l ^ 4⌋₊ := by
    have hm : Tj n L A₁ B₁ ≤ Tj n L ((L : ℝ) / 2) ((L : ℝ) - (E_star : ℕ)) := Tj_mono' hA1_ge (le_of_eq hB1_eq)
    exact Nat.le_floor ((by exact_mod_cast hm : (Tj n L A₁ B₁ : ℝ) ≤ _).trans hrow_top.le)
  obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, hlen₁, hrun₁⟩ :=
    exists_run n L ⌊C0 * l ^ 4⌋₊ A₁ B₁ hA1_lt_B1 hB1_lt_L.le hTr1
  have hb₁L : b₁ < L := lt_of_le_of_lt hb₁ hB1_lt_L
  have h3ρ1 : a₁ + 3 * ρ₁ ≤ b₁ := by
    have hlenR : (B₁ : ℝ) - (A₁ : ℝ) ≤ ((b₁ : ℝ) - (a₁ : ℝ)) * ((⌊C0 * l ^ 4⌋₊ : ℝ) + 1) := by
      have h1 := (Nat.cast_le (α := ℝ)).2 hlen₁
      rw [Nat.cast_sub hA1_lt_B1.le, Nat.cast_mul, Nat.cast_sub hab₁.le] at h1
      push_cast at h1; exact h1
    have hfl : (⌊C0 * l ^ 4⌋₊ : ℝ) ≤ C0 * l ^ 4 := Nat.floor_le (by positivity)
    have hba0 : (0 : ℝ) ≤ (b₁ : ℝ) - (a₁ : ℝ) := by
      have : (a₁ : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hab₁.le
      linarith only [this]
    have hgap : (L : ℝ) / 2 - (E_star : ℝ) - 1 ≤ (C0 * l ^ 4 + 1) * ((b₁ : ℝ) - (a₁ : ℝ)) := by
      nlinarith only [hlenR, hfl, hba0, hA1_lt, hB1_eq]
    have h3ρ_le : (C0 * l ^ 4 + 1) * (3 * (ρ₁ : ℝ)) ≤ (L : ℝ) / 2 - (E_star : ℝ) - 1 := by
      have hρ_l : (ρ₁ : ℝ) * l ^ k_ρ1 ≤ (L : ℝ) := (le_div_iff₀ (by positivity)).1 hρ1_le
      have h1 : 3 * (ρ₁ : ℝ) * (C0 * l ^ 4) ≤ 1 / 3 * (L : ℝ) := by
        have hmul : (ρ₁ : ℝ) * (9 * C0 * l ^ 4) ≤ (ρ₁ : ℝ) * l ^ k_ρ1 :=
          mul_le_mul_of_nonneg_left hrun1_dom (Nat.cast_nonneg _)
        linarith only [hmul, hρ_l]
      have h2 : 3 * (ρ₁ : ℝ) ≤ (L : ℝ) / 100 := by
        have hlρ300 : (300 : ℝ) ≤ l ^ k_ρ1 := by
          have : l ≤ l ^ k_ρ1 := by simpa using pow_le_pow_right₀ hl1 (show 1 ≤ k_ρ1 by omega)
          linarith only [this, hl_ge]
        have hmul : 300 * (ρ₁ : ℝ) ≤ (ρ₁ : ℝ) * l ^ k_ρ1 := by
          have hnn : (0 : ℝ) ≤ (ρ₁ : ℝ) := Nat.cast_nonneg _
          nlinarith only [hlρ300, hnn]
        linarith only [hmul, hρ_l]
      linarith only [h1, h2, hE_lt, hlE_le25, hbigL, hLexp, h1l25]
    have hba_ge : 3 * (ρ₁ : ℝ) ≤ (b₁ : ℝ) - (a₁ : ℝ) :=
      le_of_mul_le_mul_left (h3ρ_le.trans hgap) (by positivity)
    have : ((a₁ + 3 * ρ₁ : ℕ) : ℝ) ≤ (b₁ : ℝ) := by push_cast; linarith only [hba_ge]
    exact_mod_cast this
  -- Step B: Mid run `[a₂, b₂) ⊆ [⌈0.26 L⌉₊, ⌊0.35 L⌋₊)`
  set A₂ := ⌈0.26 * (L : ℝ)⌉₊
  set B₂ := ⌊0.35 * (L : ℝ)⌋₊
  have hA2_ge : 0.26 * (L : ℝ) ≤ (A₂ : ℝ) := Nat.le_ceil _
  have hA2_lt : (A₂ : ℝ) < 0.26 * (L : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hB2_le : (B₂ : ℝ) ≤ 0.35 * (L : ℝ) := Nat.floor_le (by positivity)
  have hB2_gt : 0.35 * (L : ℝ) - 1 < (B₂ : ℝ) := Nat.sub_one_lt_floor _
  have hA2_lt_B2 : A₂ < B₂ := by
    have : (A₂ : ℝ) < (B₂ : ℝ) := by linarith only [hA2_lt, hB2_gt, hbigL, hLexp, h1l25]
    exact_mod_cast this
  have hB2_le_L : B₂ ≤ L := by
    have : (B₂ : ℝ) ≤ (L : ℝ) := by linarith only [hB2_le, hLpos]
    exact_mod_cast this
  have hTr2 : Tj n L A₂ B₂ ≤ ⌊l ^ k_mid⌋₊ := by
    have hm : Tj n L A₂ B₂ ≤ Tj n L (0.26 * (L : ℝ)) ((L : ℝ) / 2) := Tj_mono' hA2_ge (by linarith only [hB2_le, hLpos])
    exact Nat.le_floor ((by exact_mod_cast hm : (Tj n L A₂ B₂ : ℝ) ≤ _).trans hrow_mid.le)
  obtain ⟨a₂, b₂, ha₂, hab₂, hb₂, hlen₂, hrun₂⟩ :=
    exists_run n L ⌊l ^ k_mid⌋₊ A₂ B₂ hA2_lt_B2 hB2_le_L hTr2
  have h3ρ2 : a₂ + 3 * ρ₂ ≤ b₂ := by
    have hlenR : (B₂ : ℝ) - (A₂ : ℝ) ≤ ((b₂ : ℝ) - (a₂ : ℝ)) * ((⌊l ^ k_mid⌋₊ : ℝ) + 1) := by
      have h1 := (Nat.cast_le (α := ℝ)).2 hlen₂
      rw [Nat.cast_sub hA2_lt_B2.le, Nat.cast_mul, Nat.cast_sub hab₂.le] at h1
      push_cast at h1; exact h1
    have hfl : (⌊l ^ k_mid⌋₊ : ℝ) ≤ l ^ k_mid := Nat.floor_le (by positivity)
    have hba0 : (0 : ℝ) ≤ (b₂ : ℝ) - (a₂ : ℝ) := by
      have : (a₂ : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast hab₂.le
      linarith only [this]
    have hL1000 : (1000 : ℝ) ≤ (L : ℝ) := by linarith only [hbigL, hLexp, h1l25]
    have hgap : 0.08 * (L : ℝ) ≤ (l ^ k_mid + 1) * ((b₂ : ℝ) - (a₂ : ℝ)) := by
      nlinarith only [hlenR, hfl, hba0, hA2_lt, hB2_gt, hL1000]
    have h3ρ_le : (l ^ k_mid + 1) * (3 * (ρ₂ : ℝ)) ≤ 0.08 * (L : ℝ) := by
      have hρ_l : (ρ₂ : ℝ) * l ^ k_ρ2 ≤ (L : ℝ) := (le_div_iff₀ (by positivity)).1 hρ2_le
      have h1 : (l ^ k_mid + 1) * 100 ≤ l ^ k_ρ2 := by
        rw [hk_ρ2, pow_succ]
        have h1m : (1 : ℝ) ≤ l ^ k_mid := one_le_pow₀ hl1 (n := k_mid)
        nlinarith only [hl_ge, h1m]
      have h2 : (ρ₂ : ℝ) * ((l ^ k_mid + 1) * 100) ≤ (ρ₂ : ℝ) * l ^ k_ρ2 :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      have h3 : (0 : ℝ) ≤ (ρ₂ : ℝ) * (l ^ k_mid + 1) := by positivity
      linarith only [hρ_l, h2, h3]
    have hba_ge : 3 * (ρ₂ : ℝ) ≤ (b₂ : ℝ) - (a₂ : ℝ) :=
      le_of_mul_le_mul_left (h3ρ_le.trans hgap) (by positivity)
    have : ((a₂ + 3 * ρ₂ : ℕ) : ℝ) ≤ (b₂ : ℝ) := by push_cast; linarith only [hba_ge]
    exact_mod_cast this
  -- Step C: Apply `propHbot_explicit` at `t = a₂ + 3 * ρ₂`
  set t := a₂ + 3 * ρ₂
  set a₁' := a₁ + 3 * ρ₁
  have ha2_ge : 0.26 * (L : ℝ) ≤ (a₂ : ℝ) := hA2_ge.trans (by exact_mod_cast ha₂)
  have hb2_le : (b₂ : ℝ) ≤ 0.35 * (L : ℝ) := (by exact_mod_cast hb₂ : (b₂ : ℝ) ≤ (B₂ : ℝ)).trans hB2_le
  have ha1_ge : (L : ℝ) / 2 ≤ (a₁ : ℝ) := hA1_ge.trans (by exact_mod_cast ha₁)
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ (t : ℝ) := by
      have : (a₂ : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show a₂ ≤ t by omega)
      linarith only [this, ha2_ge, hbigL, hLexp, h1l25]
    exact_mod_cast this
  have ht_ge : 0.26 * (L : ℝ) ≤ (t : ℝ) := ha2_ge.trans (by exact_mod_cast (show a₂ ≤ t by omega))
  have ht_le : (t : ℝ) ≤ 0.35 * (L : ℝ) := (by exact_mod_cast h3ρ2 : (t : ℝ) ≤ (b₂ : ℝ)).trans hb2_le
  have hb2_lt_a1' : b₂ < a₁' := by
    have : (b₂ : ℝ) < (a₁' : ℝ) := by
      have : (a₁ : ℝ) ≤ (a₁' : ℝ) := by exact_mod_cast (show a₁ ≤ a₁' by omega)
      linarith only [this, hb2_le, ha1_ge, hLpos]
    exact_mod_cast this
  have hT0 : (1 / 2 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 20) ≤ (Tj n L 0 ((t : ℝ) - 1) : ℝ) := by
    have s1 := Tj_split n L 0 (0.26 * (L : ℝ)) L
    have s2 := Tj_split n L (0.26 * (L : ℝ)) ((L : ℝ) / 2) L
    have s3 := Tj_split n L ((L : ℝ) / 2) ((L : ℝ) - (E_star : ℕ)) L
    have s4 := Tj_top_le n L E_star
    have htot : (Ttot n L : ℝ) ≤ (Tj n L 0 (0.26 * (L : ℝ)) : ℝ) +
        (Tj n L (0.26 * (L : ℝ)) ((L : ℝ) / 2) : ℝ) +
        (Tj n L ((L : ℝ) / 2) ((L : ℝ) - (E_star : ℕ)) : ℝ) + (E_star : ℝ) + 3 := by
      unfold Ttot
      have : Tj n L 0 L ≤ Tj n L 0 (0.26 * (L : ℝ)) + Tj n L (0.26 * (L : ℝ)) ((L : ℝ) / 2) +
          Tj n L ((L : ℝ) / 2) ((L : ℝ) - (E_star : ℕ)) + E_star + 3 := by omega
      exact_mod_cast this
    have hlow : (1 / 2 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 20) ≤ (Tj n L 0 (0.26 * (L : ℝ)) : ℝ) := by
      have h1 : (1 : ℝ) ≤ l ^ 19 := one_le_pow₀ hl1 (n := 19)
      linarith only [hTtot, htot, hrow_mid, hrow_top, hC0_mid, hE_lt, hlE_le_mid, hlmid_le18, hl18_le19, hL40_gt, hL20_ge, h1]
    have ht_sub : 0.26 * (L : ℝ) ≤ (t : ℝ) - 1 := by
      have : (a₂ : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast (show a₂ + 1 ≤ t by omega)
      linarith only [this, ha2_ge]
    have hm : Tj n L 0 (0.26 * (L : ℝ)) ≤ Tj n L 0 ((t : ℝ) - 1) := Tj_mono' le_rfl ht_sub
    exact hlow.trans (by exact_mod_cast hm)
  have hHbot : ∀ ϑ : ℝ, ‖HbotSum n t ϑ‖ ≤
      100000 * (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ ((1 / 20 : ℝ) / 2)) :=
    propHbot_explicit hlogL ⟨hn, ht_ge, ht_le, hT0⟩
  -- Step D: For each `β`, apply `taylor_split_explicit` + `sn_half_bound` + helper lemmas
  intro β hβ
  have hsq_pos : 0 < Real.sqrt (l / (L : ℝ)) := by positivity
  have hβ_lt : |β| < (5 * 10 ^ 5 + 1) * Real.sqrt (l / (L : ℝ)) := by linarith only [hβ, hsq_pos]
  obtain ⟨P, hWP, hTl⟩ := taylor_split_explicit hlogL hn (by norm_num : (0 : ℝ) < 5 * 10 ^ 5 + 1)
    (by norm_num) (by norm_num : (1 : ℝ) ≤ 12) (by norm_num : (12 : ℝ) ≤ 20) hβ_lt
  have hTl' : ∑ x ∈ range n, ‖Complex.exp (2 * Real.pi * Complex.I * (β * Dx n x)) - P x‖ ^ 2 ≤
      2 * (n : ℝ) * ((L : ℝ) ^ 34)⁻¹ := by
    have e34 : (L : ℝ) ^ (-(2 * (12 : ℝ) + 10)) = ((L : ℝ) ^ 34)⁻¹ := by
      rw [show -(2 * (12 : ℝ) + 10) = -((34 : ℕ) : ℝ) by norm_num, Real.rpow_neg hLpos.le, Real.rpow_natCast]
    rw [← e34]
    refine le_of_eq_of_le (sum_congr rfl fun x hx => ?_) hTl
    rw [Yfun_eq_Dx hn.2 (mem_range.1 hx)]
  set d₁ := bit n a₁
  set d₂ := bit n a₂
  have hkey := sn_half_bound (a₁ := a₁) (a₂ := a₂) (t := t) (a₁' := a₁')
    hn.2 (bit_le_one n a₁) (bit_le_one n a₂) ht1 h3ρ2 hb2_lt_a1' h3ρ1 hb₁L
    hrun₁ hrun₂ P β _ _ hTl' hHbot
  have b1 := row5_term1 (n := n) hlogL
  have b2 := row5_term2 hlogL hn hWP
  have hE : ((Eset n a₁ a₁' a₂ t d₁ d₂).card : ℝ) ≤ 4 * (n : ℝ) * ((2 : ℝ) ^ (3 * ρ₂))⁻¹ := by
    have h := card_E_le_real (d₁ := d₁) (d₂ := d₂) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (a₁ := a₁) (a₂ := a₂)
      hn (by omega) (by omega) (by omega)
    have hρ : ((2 : ℝ) ^ (3 * ρ₁))⁻¹ ≤ ((2 : ℝ) ^ (3 * ρ₂))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    unfold Eset; nlinarith only [h, hρ, hn0]
  have b3 := row5_term3 hlogL (by omega : k_ρ2 ≤ 20) hρ2_ge (W_nonneg _ _) hWP (Nat.cast_nonneg _) hE
  have hWFF : D8Analytic5.W (2 ^ L) (FF n L b₁ d₁ b₂ d₂ a₁') ≤
      ((L : ℝ) ^ 2) ^ (Tj n L b₁ L + Tj n L b₂ (a₁' : ℝ) + 2) := by
    have h := double_collar_wiener n L b₁ d₁ b₂ d₂ a₁' (by omega) (by omega) hb₁L
    rw [wiener_eq] at h; exact h
  have hm_le : ((Tj n L b₁ L + Tj n L b₂ (a₁' : ℝ) + 2 : ℕ) : ℝ) ≤ 5 * l ^ 18 := by
    have hTtop : (Tj n L b₁ L : ℝ) ≤ 2 * l ^ k_mid + 2 := by
      have m1 : Tj n L b₁ L ≤ Tj n L ((L : ℝ) / 2) L :=
        Tj_mono' (ha1_ge.trans (by exact_mod_cast hab₁.le)) le_rfl
      have m2 := Tj_split n L ((L : ℝ) / 2) ((L : ℝ) - (E_star : ℕ)) L
      have m3 := Tj_top_le n L E_star
      have hnat : (Tj n L b₁ L : ℝ) ≤ (Tj n L ((L : ℝ) / 2) ((L : ℝ) - (E_star : ℕ)) : ℝ) + (E_star : ℝ) + 1 := by
        have : Tj n L b₁ L ≤ Tj n L ((L : ℝ) / 2) ((L : ℝ) - (E_star : ℕ)) + E_star + 1 := by omega
        exact_mod_cast this
      linarith only [hnat, hrow_top, hC0_mid, hE_lt, hlE_le_mid]
    have hTmid : (Tj n L b₂ (a₁' : ℝ) : ℝ) ≤ 2 * l ^ k_mid + 1 := by
      have ha1'_le : (a₁' : ℝ) ≤ (L : ℝ) - (E_star : ℕ) := by
        rw [← hB1_eq]; exact_mod_cast (h3ρ1.trans hb₁)
      have m1 : Tj n L b₂ (a₁' : ℝ) ≤ Tj n L (0.26 * (L : ℝ)) ((L : ℝ) - (E_star : ℕ)) :=
        Tj_mono' (ha2_ge.trans (by exact_mod_cast hab₂.le)) ha1'_le
      have m2 := Tj_split n L (0.26 * (L : ℝ)) ((L : ℝ) / 2) ((L : ℝ) - (E_star : ℕ))
      have hnat : (Tj n L b₂ (a₁' : ℝ) : ℝ) ≤ (Tj n L (0.26 * (L : ℝ)) ((L : ℝ) / 2) : ℝ) +
          (Tj n L ((L : ℝ) / 2) ((L : ℝ) - (E_star : ℕ)) : ℝ) + 1 := by
        have : Tj n L b₂ (a₁' : ℝ) ≤ Tj n L (0.26 * (L : ℝ)) ((L : ℝ) / 2) +
            Tj n L ((L : ℝ) / 2) ((L : ℝ) - (E_star : ℕ)) + 1 := by omega
        exact_mod_cast this
      linarith only [hnat, hrow_mid, hrow_top, hC0_mid]
    have h5_le18 : (5 : ℝ) ≤ l ^ 18 := by
      have h18 : l ≤ l ^ 18 := by simpa using pow_le_pow_right₀ hl1 (show 1 ≤ 18 by norm_num)
      linarith only [h18, hl_ge]
    push_cast; linarith only [hTtop, hTmid, hlmid_le18, h5_le18]
  have b4 := row5_term4 (n := n) hlogL hm_le (W_nonneg _ _) hWFF (W_nonneg _ _) hWP
  have hsum4 : (1 / 4 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 + (1 / 4 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 +
      (1 / 4 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 + (1 / 4 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 = (n : ℝ) / (L : ℝ) ^ 10 := by ring
  linarith only [hkey, b1, b2, b3, b4, hsum4]

/-- **Paper: D8 §8.5, Proposition `prop:b3v2-row5` (as printed, explicit threshold `ln L ≥ 2.30 × 10⁸`)**:
For every `L` with `ln L ≥ 2.30 × 10⁸` and every `n ∈ [2^{L-1}, 2^L)` satisfying `Row5Var (1/20) C0Var n L`,
`∀ β : ℝ, |β| ≤ 5 × 10⁵ √(ln L / L) → ‖Sn n (1/2 + β)‖ ≤ n / L^10`. -/
theorem prop_b3v2_row5_explicit {L n : ℕ}
    (hlogL : 230 * 10 ^ 6 ≤ Real.log L) (hn : InRange n L) (hrow : Row5Var (1 / 20) C0Var n L) :
    ∀ β : ℝ, |β| ≤ 5 * 10 ^ 5 * Real.sqrt (Real.log L / L) →
      ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ (n : ℝ) / (L : ℝ) ^ 10 := by
  set x := Real.log L
  have hx : (230 * 10 ^ 6 : ℝ) ≤ x := hlogL
  have hrun1 : 9 * C0Var * x ^ 4 ≤ x ^ 7 := by
    unfold C0Var
    have hx3 : (230 * 10 ^ 6 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
    have h7 : x ^ 7 = x ^ 4 * x ^ 3 := by ring
    nlinarith [pow_nonneg (show 0 ≤ x by linarith) 4]
  have hC0_mid : C0Var * x ^ 4 ≤ x ^ 18 := by
    unfold C0Var
    have hx14 : (230 * 10 ^ 6 : ℝ) ^ 14 ≤ x ^ 14 := pow_le_pow_left₀ (by norm_num) hx 14
    have h18 : x ^ 18 = x ^ 4 * x ^ 14 := by ring
    nlinarith [pow_nonneg (show 0 ≤ x by linarith) 4]
  exact row5_double_peel_to_nearHalf (k_E := 8) (k_mid := 18) (k_ρ1 := 7) (k_ρ2 := 19) (C0 := C0Var)
    hlogL hn (by unfold C0Var; norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) rfl
    hrun1 hC0_mid hrow.1 hrow.2.1 hrow.2.2

/-- **Paper: D8 §8.2, Proposition `prop:f26v2-row5` (as printed, explicit threshold `ln L ≥ 2.65 × 10²⁴`)**:
For every `L` with `ln L ≥ 2.65 × 10²⁴` and every `n ∈ [2^{L-1}, 2^L)` satisfying
`Row5 (1/20) (1.65 × 10²³ + 1) 1 n L`,
`∀ β : ℝ, |β| ≤ 5 × 10⁵ √(ln L / L) → ‖Sn n (1/2 + β)‖ ≤ n / L^10`. -/
theorem prop_f26v2_row5_explicit {L n : ℕ}
    (hlogL : 265 * 10 ^ 22 ≤ Real.log L) (hn : InRange n L)
    (hrow : Row5 (1 / 20) (165 * 10 ^ 21 + 1) 1 n L) :
    ∀ β : ℝ, |β| ≤ 5 * 10 ^ 5 * Real.sqrt (Real.log L / L) →
      ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ (n : ℝ) / (L : ℝ) ^ 10 := by
  have hlogL0 : 230 * 10 ^ 6 ≤ Real.log L := by linarith
  set x := Real.log L
  have hx : (265 * 10 ^ 22 : ℝ) ≤ x := hlogL
  have hrun1 : 9 * (165 * 10 ^ 21 + 1) * x ^ 4 ≤ x ^ 5 := by
    have h5 : x ^ 5 = x ^ 4 * x := by ring
    nlinarith [pow_nonneg (show 0 ≤ x by linarith) 4]
  have hC0_mid : (165 * 10 ^ 21 + 1) * x ^ 4 ≤ x ^ 13 := by
    have hx9 : (265 * 10 ^ 22 : ℝ) ^ 9 ≤ x ^ 9 := pow_le_pow_left₀ (by norm_num) hx 9
    have h13 : x ^ 13 = x ^ 4 * x ^ 9 := by ring
    nlinarith [pow_nonneg (show 0 ≤ x by linarith) 4]
  exact row5_double_peel_to_nearHalf (k_E := 6) (k_mid := 13) (k_ρ1 := 5) (k_ρ2 := 14)
    (C0 := 165 * 10 ^ 21 + 1)
    hlogL0 hn (by norm_num) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) rfl
    hrun1 hC0_mid hrow.1 hrow.2.1 (by simpa using hrow.2.2)

#print axioms prop_b3v2_row5_explicit
#print axioms prop_f26v2_row5_explicit

end DigitSums.D8Sec8Row5
