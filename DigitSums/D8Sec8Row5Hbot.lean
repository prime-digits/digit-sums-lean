import Mathlib
import DigitSums.D8RowResidual10

/-!
# Paper D8 Section 8 — Explicit Proposition `pvcc-prop:hbot` at `κ = 1/20`, `ln L ≥ 2.30 × 10⁸`

Lifts `D8RowResidual8.hbotRegime1` and `D8RowResidual10.hbotRegime2` to the explicit threshold
`ln L ≥ 2.30 × 10⁸` at `κ = 1/20`, yielding:
* `propHbot_explicit`: for all `L` with `230 * 10^6 ≤ Real.log L`, `n, t` with
  `HbotHyp (1/20) L n t`, and all `ϑ : ℝ`,
  `‖HbotSum n t ϑ‖ ≤ 100000 * n * exp(-(1/4) * L^(1/40))`.
-/

set_option autoImplicit false

namespace DigitSums.D8Sec8Row5Hbot

open Finset Real Complex DigitSums DigitSums.D8Coverage DigitSums.ClassicalIneq
open DigitSums.D8RowResidual DigitSums.D8RowResidual5 DigitSums.D8RowResidual6
open DigitSums.D8RowResidual7 DigitSums.D8RowResidual8 DigitSums.D8RowResidual9
open DigitSums.D8RowResidual10 DigitSums.D8DivMoments
open scoped ArithmeticFunction.vonMangoldt

/-! ## Part 1: Explicit-threshold asymptotic bounds at `κ = 1/20`, `ln L ≥ 2.30 × 10⁸` -/

private lemma L_pos_of_log_ge {L : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L) : (0 : ℝ) < (L : ℝ) := by
  by_contra h; push Not at h
  have h0 : L = 0 := Nat.le_zero.1 (by exact_mod_cast h)
  subst h0; simp at hlogL; linarith

private lemma L_ge_2pow20 {L : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L) : 2 ^ 20 ≤ L := by
  have hLpos := L_pos_of_log_ge hlogL
  have hLexp : Real.exp (Real.log L) = (L : ℝ) := Real.exp_log hLpos
  have h1 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) he 20
      _ = Real.exp 20 := by rw [← Real.exp_natCast_mul]; norm_num
  have h2 : Real.exp 20 ≤ Real.exp (Real.log L) := Real.exp_le_exp.2 (by linarith)
  have h3 : ((2 ^ 20 : ℕ) : ℝ) ≤ (L : ℝ) := by push_cast; linarith
  exact_mod_cast h3

private lemma L_rpow_1_40_ge {L : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L) :
    Real.exp (Real.log L / 40) = (L : ℝ) ^ ((1 / 20 : ℝ) / 2) ∧
    (4000 : ℝ) ≤ (L : ℝ) ^ ((1 / 20 : ℝ) / 2) ∧
    100 * Real.log L + 1000 ≤ (L : ℝ) ^ ((1 / 20 : ℝ) / 2) := by
  have hLpos := L_pos_of_log_ge hlogL
  set x := Real.log L
  have heq : Real.exp (x / 40) = (L : ℝ) ^ ((1 / 20 : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos hLpos]; congr 1; ring
  have hsq : (x / 80) ^ 2 ≤ Real.exp (x / 40) := by
    have h1 : x / 80 ≤ Real.exp (x / 80) := by linarith [Real.add_one_le_exp (x / 80)]
    calc (x / 80) ^ 2 ≤ (Real.exp (x / 80)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      _ = Real.exp (x / 40) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h100 : 100 * x + 1000 ≤ (x / 80) ^ 2 := by nlinarith
  have h4000 : (4000 : ℝ) ≤ 100 * x + 1000 := by linarith
  exact ⟨heq, by linarith, by linarith⟩

private lemma poly_exp_le_one_explicit {L : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L) :
    (L : ℝ) ^ 5 * Real.exp (-(1 / 4) * (L : ℝ) ^ ((1 / 20 : ℝ) / 2)) ≤ 1 := by
  have hLpos := L_pos_of_log_ge hlogL
  obtain ⟨_, _, h100⟩ := L_rpow_1_40_ge hlogL
  have hL5 : (L : ℝ) ^ 5 = Real.exp (5 * Real.log L) := by
    rw [← Real.exp_log hLpos, ← Real.exp_natCast_mul]; norm_num
  rw [hL5, ← Real.exp_add]
  calc Real.exp (5 * Real.log L + -(1 / 4) * (L : ℝ) ^ ((1 / 20 : ℝ) / 2))
      ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith)
    _ = 1 := Real.exp_zero

private lemma regime2_asymp_bound_explicit {L : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L) :
    let κ : ℝ := 1 / 20
    let R := (Rk κ L : ℝ)
    R ≤ (2 : ℝ) ^ ((0.002 : ℝ) * L) ∧
    (1 / 2 : ℝ) * Real.exp ((L : ℝ) ^ (κ / 2)) ≤ R ∧
    100000 * (L : ℝ) ^ 10 * R ^ 7 * Real.exp (-0.004 * (L : ℝ) ^ κ) ≤
      Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) ∧
    100000 * (L : ℝ) ^ 10 / R ^ 3 ≤
      Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) ∧
    100000 * (L : ℝ) ^ 10 * R ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L) ≤
      Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) ∧
    60 ≤ (L : ℝ) ^ κ := by
  intro κ R
  have hL20 : 2 ^ 20 ≤ L := L_ge_2pow20 hlogL
  have hL_pos : (0 : ℝ) < L := L_pos_of_log_ge hlogL
  have hL1' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  obtain ⟨_, hLκ2_ge4000, hLκ2_100⟩ := L_rpow_1_40_ge hlogL
  have hLκ_eq : (L : ℝ) ^ κ = (L : ℝ) ^ (κ / 2) * (L : ℝ) ^ (κ / 2) := by
    rw [← Real.rpow_add hL_pos]; congr 1; ring
  have hLκ_ge60 : (60 : ℝ) ≤ (L : ℝ) ^ κ := by nlinarith
  have hR_le_exp : R ≤ Real.exp ((L : ℝ) ^ (κ / 2)) := Nat.floor_le (Real.exp_pos _).le
  have hR_ge_half : (1 / 2 : ℝ) * Real.exp ((L : ℝ) ^ (κ / 2)) ≤ R := by
    have hfl : Real.exp ((L : ℝ) ^ (κ / 2)) - 1 < R := Nat.sub_one_lt_floor (Real.exp ((L : ℝ) ^ (κ / 2)))
    have hexp2 : (2 : ℝ) ≤ Real.exp ((L : ℝ) ^ (κ / 2)) := by
      linarith [Real.add_one_le_exp ((L : ℝ) ^ (κ / 2))]
    linarith
  have hR_pos : 0 < R := by linarith [Real.exp_pos ((L : ℝ) ^ (κ / 2))]
  have hR_le_pow : R ≤ (2 : ℝ) ^ ((0.002 : ℝ) * L) := by
    have hκ8 : (L : ℝ) ^ (κ / 2) ≤ (L : ℝ) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1' (by norm_num [κ])
    have hL78 : (1000 : ℝ) ≤ (L : ℝ) ^ (7 / 8 : ℝ) := by
      have h1 : (2 : ℝ) ^ (20 : ℝ) ≤ (L : ℝ) := by
        rw [show (2 : ℝ) ^ (20 : ℝ) = ((2 ^ 20 : ℕ) : ℝ) by norm_num]; exact_mod_cast hL20
      calc (1000 : ℝ) ≤ (2 : ℝ) ^ (17 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (35 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (20 : ℝ)) ^ (7 / 8 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (L : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hL18 : (L : ℝ) ^ (1 / 8 : ℝ) ≤ (0.001 : ℝ) * L := by
      have hmul : (L : ℝ) ^ (1 / 8 : ℝ) * (1000 : ℝ) ≤ (L : ℝ) ^ (1 / 8 : ℝ) * (L : ℝ) ^ (7 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hL78 (by positivity)
      rw [← Real.rpow_add hL_pos, show (1 / 8 : ℝ) + 7 / 8 = 1 by norm_num, Real.rpow_one] at hmul
      linarith
    have he2 : Real.exp 1 ≤ (2 : ℝ) ^ (2 : ℝ) := by
      have := Real.exp_one_lt_d9; norm_num; linarith
    calc R ≤ Real.exp ((L : ℝ) ^ (κ / 2)) := hR_le_exp
      _ ≤ Real.exp ((0.001 : ℝ) * L) := Real.exp_le_exp.2 (hκ8.trans hL18)
      _ = (Real.exp 1) ^ ((0.001 : ℝ) * L) := by rw [← Real.exp_mul]; ring_nf
      _ ≤ ((2 : ℝ) ^ (2 : ℝ)) ^ ((0.001 : ℝ) * L) := Real.rpow_le_rpow (Real.exp_pos 1).le he2 (by positivity)
      _ = (2 : ℝ) ^ ((0.002 : ℝ) * L) := by rw [← Real.rpow_mul (by norm_num), show (2 : ℝ) * ((0.001 : ℝ) * L) = (0.002 : ℝ) * L by ring]
  have hpoly_le : 100000 * (L : ℝ) ^ 10 ≤ Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := by
    have h100k : (100000 : ℝ) ≤ Real.exp 20 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (100000 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
        _ ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) he 20
        _ = Real.exp 20 := by rw [← Real.exp_natCast_mul]; norm_num
    have hL10 : (L : ℝ) ^ 10 = Real.exp (10 * Real.log L) := by
      rw [← Real.exp_log hL_pos, ← Real.exp_natCast_mul]; norm_num
    rw [hL10]
    calc 100000 * Real.exp (10 * Real.log L)
        ≤ Real.exp 20 * Real.exp (10 * Real.log L) := mul_le_mul_of_nonneg_right h100k (Real.exp_pos _).le
      _ = Real.exp (20 + 10 * Real.log L) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := Real.exp_le_exp.2 (by linarith)
  refine ⟨hR_le_pow, hR_ge_half, ?_, ?_, ?_, hLκ_ge60⟩
  · have hR7 : R ^ 7 ≤ Real.exp (7 * (L : ℝ) ^ (κ / 2)) := by
      calc R ^ 7 ≤ (Real.exp ((L : ℝ) ^ (κ / 2))) ^ 7 := pow_le_pow_left₀ hR_pos.le hR_le_exp 7
        _ = Real.exp (7 * (L : ℝ) ^ (κ / 2)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    calc 100000 * (L : ℝ) ^ 10 * R ^ 7 * Real.exp (-0.004 * (L : ℝ) ^ κ)
        ≤ Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) * Real.exp (7 * (L : ℝ) ^ (κ / 2)) * Real.exp (-0.004 * (L : ℝ) ^ κ) := by gcongr
      _ = Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2) + 7 * (L : ℝ) ^ (κ / 2) + (-0.004 * (L : ℝ) ^ κ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-(1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := by
          apply Real.exp_le_exp.2; rw [hLκ_eq]; nlinarith
  · have hR3 : (1 / 8 : ℝ) * Real.exp (3 * (L : ℝ) ^ (κ / 2)) ≤ R ^ 3 := by
      calc (1 / 8 : ℝ) * Real.exp (3 * (L : ℝ) ^ (κ / 2))
          = ((1 / 2 : ℝ) * Real.exp ((L : ℝ) ^ (κ / 2))) ^ 3 := by
              rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
        _ ≤ R ^ 3 := pow_le_pow_left₀ (by positivity) hR_ge_half 3
    rw [div_le_iff₀ (by positivity)]
    calc 100000 * (L : ℝ) ^ 10
        ≤ Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := hpoly_le
      _ ≤ (1 / 8 : ℝ) * Real.exp ((11 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := by
          have h8 : (8 : ℝ) ≤ Real.exp ((10 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := by
            linarith [Real.add_one_le_exp ((10 / 4 : ℝ) * (L : ℝ) ^ (κ / 2))]
          have : Real.exp ((11 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) =
              Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) * Real.exp ((10 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]; nlinarith [Real.exp_pos ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2))]
      _ = Real.exp (-(1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) * ((1 / 8 : ℝ) * Real.exp (3 * (L : ℝ) ^ (κ / 2))) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-(1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) * R ^ 3 :=
          mul_le_mul_of_nonneg_left hR3 (Real.exp_pos _).le
  · have hR8 : R ^ 7 * Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) * Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) ≤
        (2 : ℝ) ^ ((0.02 : ℝ) * L) := by
      have h1 : Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) ≤ (2 : ℝ) ^ ((0.002 : ℝ) * L) := by
        have h3 : (1 / 2 : ℝ) * Real.exp ((L : ℝ) ^ (κ / 2)) ≤ (2 : ℝ) ^ ((0.002 : ℝ) * L) := hR_ge_half.trans hR_le_pow
        have h4 : (2 : ℝ) ≤ Real.exp ((3 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := by
          linarith [Real.add_one_le_exp ((3 / 4 : ℝ) * (L : ℝ) ^ (κ / 2))]
        have h5 : Real.exp ((L : ℝ) ^ (κ / 2)) =
            Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) * Real.exp ((3 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h6 : Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) ≤ (1 / 2 : ℝ) * Real.exp ((L : ℝ) ^ (κ / 2)) := by
          rw [h5]; nlinarith [Real.exp_pos ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2))]
        exact h6.trans h3
      calc R ^ 7 * Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) * Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2))
          ≤ ((2 : ℝ) ^ ((0.002 : ℝ) * L)) ^ 7 * (2 : ℝ) ^ ((0.002 : ℝ) * L) * (2 : ℝ) ^ ((0.002 : ℝ) * L) := by gcongr
        _ = (2 : ℝ) ^ ((0.018 : ℝ) * L) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ ((0.002 : ℝ) * L)) 7, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; push_cast; ring
        _ ≤ (2 : ℝ) ^ ((0.02 : ℝ) * L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hmul : 100000 * (L : ℝ) ^ 10 * R ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L) *
        Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) ≤ 1 := by
      calc 100000 * (L : ℝ) ^ 10 * R ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L) * Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2))
          ≤ Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) * R ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L) * Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := by gcongr
        _ = (R ^ 7 * Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) * Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2))) *
            (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by ring
        _ ≤ (2 : ℝ) ^ ((0.02 : ℝ) * L) * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by gcongr
        _ = 1 := by rw [← Real.rpow_add (by norm_num)]; simp
    rw [show -(1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2) = -((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) by ring, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    exact hmul

/-! ## Part 2: Elementary Vaughan and moment helpers (shared by Regime 1 & Regime 2) -/

private lemma vonMangoldt_le_L {L m : ℕ} (hm : m ≤ 2 ^ L) : Λ m ≤ (L : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · calc Λ m ≤ Real.log (m : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log ((2 ^ L : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm0) (by exact_mod_cast hm)
      _ = (L : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9 |>.trans (by norm_num)) (Nat.cast_nonneg L)
      _ = (L : ℝ) := mul_one _

private lemma sum_Icc_vonMangoldt_le {L U : ℕ} (hU : U ≤ 2 ^ L) :
    ∑ m ∈ Icc 1 U, Λ m ≤ (U : ℝ) * (L : ℝ) := by
  calc ∑ m ∈ Icc 1 U, Λ m ≤ ∑ _m ∈ Icc 1 U, (L : ℝ) :=
        sum_le_sum fun m hm => vonMangoldt_le_L ((mem_Icc.1 hm).2.trans hU)
    _ = (U : ℝ) * (L : ℝ) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp

private lemma sum_tau_sq_Ioc_le {L μ : ℕ} (hL : 200 ≤ L) (hμ1 : 1 ≤ μ) (hμL : μ ≤ L) :
    ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), ((tauk 2 a : ℝ)) ^ 2 ≤
      ((2 ^ (μ - 1) : ℕ) : ℝ) * (L : ℝ) ^ 3 := by
  set A := 2 ^ (μ - 1)
  have h2A_eq : 2 * A = 2 ^ μ := by
    simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
  have h2A_ge1 : (1 : ℝ) ≤ ((2 * A : ℕ) : ℝ) := by
    have : 1 ≤ 2 * A := by rw [h2A_eq]; exact Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast this
  have hsub : Ioc A (2 * A) ⊆ Ioc 0 ⌊((2 * A : ℕ) : ℝ)⌋₊ := by
    rw [Nat.floor_natCast]; intro a ha; simp only [mem_Ioc] at ha ⊢; omega
  have hlog : Real.log ((2 * A : ℕ) : ℝ) + 3 ≤ (L : ℝ) := by
    have h1 : Real.log ((2 * A : ℕ) : ℝ) ≤ (L : ℝ) * Real.log 2 := by
      rw [h2A_eq]
      calc Real.log ((2 ^ μ : ℕ) : ℝ) = (μ : ℝ) * Real.log 2 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        _ ≤ (L : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hμL) (Real.log_pos (by norm_num)).le
    have hlog2 : Real.log 2 ≤ 0.7 := le_of_lt Real.log_two_lt_d9 |>.trans (by norm_num)
    have hL200 : (200 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    nlinarith
  have hcube : (Real.log ((2 * A : ℕ) : ℝ) + 3) ^ 3 ≤ (L : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hlog 3
  have hA2 : (1 / 6 : ℝ) * ((2 * A : ℕ) : ℝ) ≤ (A : ℝ) := by
    have : ((2 * A : ℕ) : ℝ) = 2 * (A : ℝ) := by push_cast; ring
    rw [this]; linarith
  calc ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 2
      ≤ ∑ a ∈ Ioc 0 ⌊((2 * A : ℕ) : ℝ)⌋₊, ((tauk 2 a : ℝ)) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ (1 / 6 : ℝ) * ((2 * A : ℕ) : ℝ) * (Real.log ((2 * A : ℕ) : ℝ) + 3) ^ 3 :=
        sum_tau_sq_le h2A_ge1
    _ ≤ (A : ℝ) * (L : ℝ) ^ 3 := mul_le_mul hA2 hcube (by positivity) (by positivity)

private lemma sum_vonMangoldt_sq_Ioc_le {L μ : ℕ} (hμ1 : 1 ≤ μ) (hμL : μ ≤ L) (hL200 : 200 ≤ L) :
    ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (Λ a : ℝ) ^ 2 ≤
      2 * ((2 ^ (μ - 1) : ℕ) : ℝ) * (L : ℝ) := by
  set A := 2 ^ (μ - 1)
  have h2A_eq : 2 * A = 2 ^ μ := by
    simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
  by_cases hμ18 : 18 ≤ μ
  · have hsub : Ioc A (2 * A) ⊆ Icc 1 (2 ^ μ) := by
      intro a ha; simp only [mem_Ioc, mem_Icc] at ha ⊢; omega
    calc ∑ a ∈ Ioc A (2 * A), (Λ a : ℝ) ^ 2
        ≤ ∑ a ∈ Icc 1 (2 ^ μ), (Λ a : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ (2 : ℝ) ^ μ * (μ : ℝ) := DigitSums.sum_vonMangoldt_sq_le hμ18
      _ ≤ (2 : ℝ) ^ μ * (L : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hμL) (by positivity)
      _ = 2 * (A : ℝ) * (L : ℝ) := by
          have : (2 : ℝ) ^ μ = 2 * (A : ℝ) := by
            simp only [A]; push_cast; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
          rw [this]
  · push Not at hμ18
    calc ∑ a ∈ Ioc A (2 * A), (Λ a : ℝ) ^ 2
        ≤ ∑ _a ∈ Ioc A (2 * A), (Real.log ((2 ^ 18 : ℕ) : ℝ)) ^ 2 := by
          apply sum_le_sum; intro a ha
          have ha0 : 0 < a := by have := (mem_Ioc.1 ha).1; omega
          have ha_le : a ≤ 2 ^ 18 := by
            have h1 : a ≤ 2 ^ μ := by have := (mem_Ioc.1 ha).2; omega
            exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          have h1 : Λ a ≤ Real.log ((2 ^ 18 : ℕ) : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast ha0) (by exact_mod_cast ha_le))
          exact pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg h1 2
      _ = (A : ℝ) * (Real.log ((2 ^ 18 : ℕ) : ℝ)) ^ 2 := by
          rw [sum_const, Nat.card_Ioc, show 2 * A - A = A by omega, nsmul_eq_mul]
      _ ≤ 2 * (A : ℝ) * (L : ℝ) := by
          have hlog18 : Real.log ((2 ^ 18 : ℕ) : ℝ) ≤ 13 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
            have := Real.log_two_lt_d9; push_cast; linarith
          have hsq : (Real.log ((2 ^ 18 : ℕ) : ℝ)) ^ 2 ≤ 169 := by
            have hnn : 0 ≤ Real.log ((2 ^ 18 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
            nlinarith
          have hL200' : (200 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL200
          nlinarith [show (0 : ℝ) ≤ (A : ℝ) by positivity]

private lemma sum_Ioc_dyadic (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ n ∈ Ioc (2 ^ k₁) (2 ^ k₂), f n =
      ∑ μ ∈ Icc (k₁ + 1) k₂, ∑ n ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), f n := by
  induction k₂, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit : Ioc (2 ^ k₁) (2 ^ (k + 1)) = Ioc (2 ^ k₁) (2 ^ k) ∪ Ioc (2 ^ k) (2 ^ (k + 1)) :=
      (Ioc_union_Ioc_eq_Ioc (Nat.pow_le_pow_right (by norm_num) hk)
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))).symm
    have hdisj : Disjoint (Ioc (2 ^ k₁) (2 ^ k)) (Ioc (2 ^ k) (2 ^ (k + 1))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [mem_Ioc] at hx1 hx2; omega
    rw [hsplit, sum_union hdisj, ih]
    have hIcc : Icc (k₁ + 1) (k + 1) = insert (k + 1) (Icc (k₁ + 1) k) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc (k₁ + 1) k := by simp
    rw [hIcc, sum_insert hnot, add_comm]
    congr 1
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    simp [this]

private lemma abs_moebius_le_one (a : ℕ) : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
  have h : (ArithmeticFunction.moebius a : ℤ) = 0 ∨ (ArithmeticFunction.moebius a : ℤ) = 1 ∨
      (ArithmeticFunction.moebius a : ℤ) = -1 := by
    by_cases hsq : Squarefree a
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      rcases Nat.even_or_odd (ArithmeticFunction.cardFactors a) with he | ho
      · right; left; exact (he.neg_one_pow : (-1 : ℤ) ^ ArithmeticFunction.cardFactors a = 1)
      · right; right; exact (ho.neg_one_pow : (-1 : ℤ) ^ ArithmeticFunction.cardFactors a = -1)
    · left; exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
  rcases h with h | h | h <;> rw [h] <;> norm_num

private lemma abs_cGF_le_L {L U a : ℕ} (ha : a ≤ 2 ^ L) :
    let F : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then Λ n else 0, by simp⟩
    let G : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩
    |(G * F) a| ≤ (L : ℝ) := by
  intro F G
  rw [ArithmeticFunction.mul_apply]
  have h1 : |∑ x ∈ a.divisorsAntidiagonal,
      (if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0) *
      (if x.2 ≤ U then Λ x.2 else 0)| ≤
      ∑ x ∈ a.divisorsAntidiagonal, Λ x.2 := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    have hμ : |if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0| ≤ 1 := by
      split_ifs; exact abs_moebius_le_one x.1; norm_num
    have hΛ : |if x.2 ≤ U then Λ x.2 else 0| ≤ Λ x.2 := by
      split_ifs
      · exact (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg).le
      · simpa using ArithmeticFunction.vonMangoldt_nonneg
    exact (mul_le_mul hμ hΛ (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have h2 : ∑ x ∈ a.divisorsAntidiagonal, Λ x.2 = ∑ d ∈ a.divisors, Λ d := by
    refine sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
    · intro x hx; exact Nat.mem_divisors.2 ⟨⟨x.1, by linarith [(Nat.mem_divisorsAntidiagonal.1 hx).1]⟩,
        (Nat.mem_divisorsAntidiagonal.1 hx).2⟩
    · intro x hx y hy hxy
      have hx' := Nat.mem_divisorsAntidiagonal.1 hx
      have hy' := Nat.mem_divisorsAntidiagonal.1 hy
      have hx2 : x.2 ≠ 0 := fun h0 => hx'.2 (by rw [← hx'.1, h0, mul_zero])
      have hfst : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hx2) (by rw [hx'.1, hxy, hy'.1])
      exact Prod.ext hfst hxy
    · intro d hd
      obtain ⟨⟨k, hk⟩, ha0⟩ := Nat.mem_divisors.1 hd
      exact ⟨(k, d), Nat.mem_divisorsAntidiagonal.2 ⟨by linarith, ha0⟩, rfl⟩
    · intro _ _; rfl
  have h3 : ∑ d ∈ a.divisors, Λ d ≤ (L : ℝ) := by
    by_cases ha0 : a = 0
    · subst ha0; simp
    · rw [ArithmeticFunction.vonMangoldt_sum]
      calc Real.log (a : ℝ) ≤ Real.log ((2 ^ L : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha0) (by exact_mod_cast ha)
        _ = (L : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9 |>.trans (by norm_num)) (Nat.cast_nonneg L)
        _ = (L : ℝ) := mul_one _
  exact h1.trans (h2 ▸ h3)

private lemma abs_apr_le_tauk2 (U a : ℕ) :
    let G : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩
    |((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) a)| ≤
      (tauk 2 a : ℝ) := by
  intro G
  rw [ArithmeticFunction.mul_apply]
  have h1 : |∑ x ∈ a.divisorsAntidiagonal,
      ((ArithmeticFunction.moebius x.1 : ℝ) -
        if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0) *
      (ArithmeticFunction.zeta x.2 : ℝ)| ≤
      ∑ _x ∈ a.divisorsAntidiagonal, (1 : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    have hμ : |(ArithmeticFunction.moebius x.1 : ℝ) -
        if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0| ≤ 1 := by
      split_ifs
      · simp
      · rw [sub_zero]; exact abs_moebius_le_one x.1
    have hζ : |(ArithmeticFunction.zeta x.2 : ℝ)| ≤ 1 := by
      by_cases hx2 : x.2 = 0
      · rw [hx2]; simp
      · simp [ArithmeticFunction.zeta_apply, hx2]
    exact (mul_le_mul hμ hζ (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hcard_nat : a.divisorsAntidiagonal.card = a.divisors.card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp; exact Nat.mem_divisors.2 ⟨⟨p.1, by linarith [(Nat.mem_divisorsAntidiagonal.1 hp).1]⟩,
        (Nat.mem_divisorsAntidiagonal.1 hp).2⟩
    · intro p hp q hq hpq
      have hp' := Nat.mem_divisorsAntidiagonal.1 hp
      have hq' := Nat.mem_divisorsAntidiagonal.1 hq
      have hp2 : p.2 ≠ 0 := fun h0 => hp'.2 (by rw [← hp'.1, h0, mul_zero])
      have hfst : p.1 = q.1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp2) (by rw [hp'.1, hpq, hq'.1])
      exact Prod.ext hfst hpq
    · intro d hd
      obtain ⟨⟨k, hk⟩, ha0⟩ := Nat.mem_divisors.1 hd
      exact ⟨(k, d), Nat.mem_divisorsAntidiagonal.2 ⟨by linarith, ha0⟩, rfl⟩
  have hcard : (a.divisorsAntidiagonal.card : ℝ) = (tauk 2 a : ℝ) := by
    rw [hcard_nat, D8DivMoments.tauk_two_eq_sigma_zero, ArithmeticFunction.sigma_zero_apply]
  calc _ ≤ ∑ _x ∈ a.divisorsAntidiagonal, (1 : ℝ) := h1
    _ = (a.divisorsAntidiagonal.card : ℝ) := by simp
    _ = (tauk 2 a : ℝ) := hcard

private lemma vaughan_split_Icc {x U : ℕ} (hU1 : 1 ≤ U) (hUx : U ≤ x) (f : ℕ → ℂ) :
    let F : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then Λ n else 0, by simp⟩
    let G : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩
    let cGF : ℕ → ℝ := fun a => (G * F) a
    let apr : ℕ → ℝ := fun a => (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) a
    ∑ m ∈ Icc 1 x, (Λ m : ℂ) * f m =
      ∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m
      + ∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
          ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b)
      - ∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)
      - ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)
      + ∑ a ∈ Ioc U x, (apr a : ℂ) *
          ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) := by
  intro F G cGF apr
  have hvid := UstarBlock.vaughan_identity' F G
  have h1 : ∀ m ∈ Icc 1 x, (Λ m : ℂ) * f m =
      (F m : ℂ) * f m
      + ((G * ArithmeticFunction.log) m : ℂ) * f m
      - (((G * F) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m : ℂ) * f m
      + ((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          (ArithmeticFunction.vonMangoldt - F)) m : ℂ) * f m := by
    intro m _
    have hm : Λ m = F m + (G * ArithmeticFunction.log) m - ((G * F) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m +
        (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) * ((Λ - F) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) m :=
      congrArg (fun (h : ArithmeticFunction ℝ) => h m) hvid
    have hcomm : (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) * ((Λ - F) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) =
        (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * (Λ - F)) := by
      ring
    rw [hcomm] at hm
    have hvC : (Λ m : ℂ) = (F m : ℂ) + ((G * ArithmeticFunction.log) m : ℂ) -
        (((G * F) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m : ℂ) +
        ((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          (ArithmeticFunction.vonMangoldt - F)) m : ℂ) := by
      exact_mod_cast hm
    rw [hvC]; ring
  rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, sum_add_distrib]
  have hP1 : ∑ m ∈ Icc 1 x, (F m : ℂ) * f m = ∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m := by
    rw [← sum_subset (Icc_subset_Icc_right hUx)]
    · apply sum_congr rfl; intro m hm; simp [F, (mem_Icc.1 hm).2]
    · intro m hm hnot; simp only [mem_Icc] at hm hnot
      have : ¬ m ≤ U := by omega
      simp [F, this]
  have hconv : ∀ (h₁ h₂ : ArithmeticFunction ℝ),
      ∑ m ∈ Icc 1 x, ((h₁ * h₂) m : ℂ) * f m =
        ∑ a ∈ Icc 1 x, (h₁ a : ℂ) * ∑ b ∈ Icc 1 (x / a), (h₂ b : ℂ) * f (a * b) := by
    intro h₁ h₂
    have hLHS : ∑ m ∈ Icc 1 x, ((h₁ * h₂) m : ℂ) * f m =
        ∑ m ∈ Icc 1 x, ∑ p ∈ m.divisorsAntidiagonal, (h₁ p.1 : ℂ) * (h₂ p.2 : ℂ) * f m := by
      apply sum_congr rfl; intro m _
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul]
      apply sum_congr rfl; intro p _; rw [Complex.ofReal_mul]
    rw [hLHS, sum_sigma']
    have hRHS : ∑ a ∈ Icc 1 x, (h₁ a : ℂ) * ∑ b ∈ Icc 1 (x / a), (h₂ b : ℂ) * f (a * b) =
        ∑ a ∈ Icc 1 x, ∑ b ∈ Icc 1 (x / a), (h₁ a : ℂ) * (h₂ b : ℂ) * f (a * b) := by
      apply sum_congr rfl; intro a _; rw [mul_sum]; apply sum_congr rfl; intro b _; ring
    rw [hRHS, sum_sigma']
    refine sum_bij (fun ⟨_, p⟩ _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨m, ⟨a, b⟩⟩ hmem
      simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hmem ⊢
      obtain ⟨⟨hm1, hmx⟩, hab, hm0⟩ := hmem
      have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => hm0 (by rw [← hab, h0, zero_mul])
      have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h0 => hm0 (by rw [← hab, h0, mul_zero])
      exact ⟨⟨ha1, le_trans (Nat.le_mul_of_pos_right a hb1) (hab ▸ hmx)⟩,
        ⟨hb1, (Nat.le_div_iff_mul_le ha1).2 (by rw [mul_comm]; exact hab ▸ hmx)⟩⟩
    · rintro ⟨m₁, ⟨a₁, b₁⟩⟩ h₁' ⟨m₂, ⟨a₂, b₂⟩⟩ h₂' heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at h₁' h₂'
      have hm : m₁ = m₂ := by rw [← h₁'.2.1, h₂'.2.1]
      subst hm; rfl
    · rintro ⟨a, b⟩ hmem
      simp only [mem_sigma, mem_Icc] at hmem
      obtain ⟨⟨ha1, _⟩, ⟨hb1, hbx⟩⟩ := hmem
      have hab_le : a * b ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha1).1 hbx
      have hab_pos : 1 ≤ a * b := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      refine ⟨⟨a * b, (a, b)⟩, ?_, rfl⟩
      simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal]
      exact ⟨⟨hab_pos, hab_le⟩, trivial, by omega⟩
    · rintro ⟨m, ⟨a, b⟩⟩ hmem
      simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hmem
      rw [hmem.2.1]
  have hP2 : ∑ m ∈ Icc 1 x, ((G * ArithmeticFunction.log) m : ℂ) * f m =
      ∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
        ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b) := by
    rw [hconv G ArithmeticFunction.log, ← sum_subset (Icc_subset_Icc_right hUx)]
    · apply sum_congr rfl; intro a ha
      simp only [G, ArithmeticFunction.coe_mk, (mem_Icc.1 ha).2, ↓reduceIte]
      refine congrArg (((ArithmeticFunction.moebius a : ℝ) : ℂ) * ·) (sum_congr rfl fun b _ => ?_)
      simp [ArithmeticFunction.log_apply]
    · intro a ha hnot; simp only [mem_Icc] at ha hnot
      have : ¬ a ≤ U := by omega
      simp [G, this]
  have hP34 : ∑ m ∈ Icc 1 x, (((G * F) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m : ℂ) * f m =
      ∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) +
        ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) := by
    rw [hconv (G * F) (ArithmeticFunction.zeta : ArithmeticFunction ℝ)]
    have hGF0 : ∀ a, U ^ 2 < a → cGF a = 0 := by
      intro a ha; simp only [cGF, ArithmeticFunction.mul_apply]
      apply sum_eq_zero; intro p hp
      have hp' := (Nat.mem_divisorsAntidiagonal.1 hp).1
      by_cases h1 : p.1 ≤ U
      · have h2 : ¬ p.2 ≤ U := fun h2 => by
          have : p.1 * p.2 ≤ U * U := Nat.mul_le_mul h1 h2
          rw [hp', ← sq] at this; omega
        simp [F, h2]
      · simp [G, h1]
    have hinner : ∀ a, ∑ b ∈ Icc 1 (x / a), (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) * f (a * b) =
        ∑ b ∈ Icc 1 (x / a), f (a * b) := by
      intro a; apply sum_congr rfl; intro b hb
      have hb0 : b ≠ 0 := by have := (mem_Icc.1 hb).1; omega
      rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg hb0]; simp
    simp_rw [hinner]
    have hsplit : Icc 1 x = Icc 1 U ∪ Ioc U x := by
      ext a; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (Icc 1 U) (Ioc U x) := by
      rw [Finset.disjoint_left]; intro a ha1 ha2; simp only [mem_Icc, mem_Ioc] at ha1 ha2; omega
    rw [hsplit, sum_union hdisj]
    refine congrArg (_ + ·) ?_
    by_cases hU2x : U ^ 2 ≤ x
    · rw [← sum_subset (Ioc_subset_Ioc_right hU2x)]
      intro a ha hnot; simp only [mem_Ioc] at ha hnot
      change (cGF a : ℂ) * _ = 0; rw [hGF0 a (by omega), Complex.ofReal_zero, zero_mul]
    · push Not at hU2x
      rw [sum_subset (Ioc_subset_Ioc_right (le_of_lt hU2x))]
      intro a ha hnot; simp only [mem_Ioc] at ha hnot
      have hdiv : x / a = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv]; simp only [show Icc 1 0 = ∅ from rfl, sum_empty, mul_zero]
  have hP5 : ∑ m ∈ Icc 1 x,
      ((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
        (ArithmeticFunction.vonMangoldt - F)) m : ℂ) * f m =
      ∑ a ∈ Ioc U x, (apr a : ℂ) *
        ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) := by
    rw [hconv (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (ArithmeticFunction.vonMangoldt - F)]
    have hapr0 : ∀ a, a ≤ U → apr a = 0 := by
      intro a ha; simp only [apr, ArithmeticFunction.mul_apply]
      apply sum_eq_zero; intro p hp
      have hp1 : p.1 ≤ U := by
        have h1 := (Nat.mem_divisorsAntidiagonal.1 hp).1
        have h2 := (Nat.mem_divisorsAntidiagonal.1 hp).2
        have hp2 : 1 ≤ p.2 := Nat.pos_of_ne_zero fun h0 => h2 (by rw [← h1, h0, mul_zero])
        exact le_trans (Nat.le_mul_of_pos_right p.1 hp2) (h1 ▸ ha)
      change ((ArithmeticFunction.moebius p.1 : ℝ) - G p.1) * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) p.2 : ℝ) = 0
      simp [G, hp1]
    have hsplit : Icc 1 x = Icc 1 U ∪ Ioc U x := by
      ext a; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (Icc 1 U) (Ioc U x) := by
      rw [Finset.disjoint_left]; intro a ha1 ha2; simp only [mem_Icc, mem_Ioc] at ha1 ha2; omega
    rw [hsplit, sum_union hdisj]
    have hz : ∑ a ∈ Icc 1 U, (apr a : ℂ) * ∑ b ∈ Icc 1 (x / a), (((ArithmeticFunction.vonMangoldt - F) b : ℝ) : ℂ) * f (a * b) = 0 := by
      apply sum_eq_zero; intro a ha; rw [hapr0 a (mem_Icc.1 ha).2, Complex.ofReal_zero, zero_mul]
    rw [hz, zero_add]
    apply sum_congr rfl; intro a ha
    have ha1 : 1 ≤ a := by have := (mem_Ioc.1 ha).1; omega
    refine congrArg ((apr a : ℂ) * ·) ?_
    have hsub : (Ioc U x).filter (fun b => a * b ≤ x) ⊆ Icc 1 (x / a) := by
      intro b hb; simp only [mem_filter, mem_Ioc, mem_Icc] at hb ⊢
      exact ⟨by omega, (Nat.le_div_iff_mul_le ha1).2 (by rw [mul_comm]; exact hb.2)⟩
    rw [← sum_subset hsub]
    · apply sum_congr rfl; intro b hb
      have hbU : ¬ b ≤ U := by have := (mem_Ioc.1 (mem_filter.1 hb).1).1; omega
      change ((Λ b - F b : ℝ) : ℂ) * f (a * b) = (Λ b : ℂ) * f (a * b)
      simp [F, hbU]
    · intro b hb hnot; simp only [mem_Icc, mem_filter, mem_Ioc] at hb hnot
      have hab : a * b ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha1).1 hb.2
      have hbU : b ≤ U := by
        have hbx : b ≤ x := le_trans (Nat.le_mul_of_pos_left b ha1) hab
        by_contra h; exact hnot ⟨⟨by omega, hbx⟩, hab⟩
      change ((Λ b - F b : ℝ) : ℂ) * f (a * b) = 0
      simp [F, hbU]
  rw [hP1, hP2, hP34, hP5]; ring

private lemma bilinear_swap (A B x : ℕ) (α β f : ℕ → ℂ) :
    ∑ a ∈ Ioc A (2 * A), α a * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), β b * f (a * b) =
      ∑ b ∈ Ioc B (2 * B), β b * ∑ a ∈ (Ioc A (2 * A)).filter (fun a => b * a ≤ x), α a * f (b * a) := by
  have h1 : ∀ a, α a * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), β b * f (a * b) =
      ∑ b ∈ Ioc B (2 * B), if a * b ≤ x then α a * β b * f (a * b) else 0 := by
    intro a; rw [mul_sum, sum_filter]; apply sum_congr rfl; intro b _
    split_ifs <;> ring
  have h2 : ∀ b, β b * ∑ a ∈ (Ioc A (2 * A)).filter (fun a => b * a ≤ x), α a * f (b * a) =
      ∑ a ∈ Ioc A (2 * A), if a * b ≤ x then α a * β b * f (a * b) else 0 := by
    intro b; rw [mul_sum, sum_filter]; apply sum_congr rfl; intro a _
    rw [mul_comm b a]; split_ifs <;> ring
  simp_rw [h1, h2]; exact sum_comm

private lemma harmonic_sum_Icc_le (K : ℕ) :
    ∑ j ∈ Icc 1 K, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log ((max K 1 : ℕ) : ℝ) := by
  by_cases hK : K = 0
  · subst hK; simp
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK
    rw [max_eq_left hK1]
    have hharm : ∑ j ∈ Icc 1 K, (1 : ℝ) / (j : ℝ) = (harmonic K : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast; apply sum_congr rfl; intro j _; simp
    rw [hharm]
    have := harmonic_le_one_add_log K
    exact_mod_cast this

/-! ## Part 3: Explicit Regime 1 and Regime 2 at `κ = 1/20`, `ln L ≥ 2.30 × 10⁸` -/

set_option maxHeartbeats 1600000 in
private theorem hbotRegime1_explicit {L n t : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L)
    (hyp : HbotHyp (1 / 20) L n t) (ϑ : ℝ) (b : ℤ) (r : ℕ)
    (hd : DirData L t ϑ b r) (hnotM : ¬ Major (1 / 20) L t ϑ b r) :
    ‖HbotSum n t ϑ‖ ≤ 100000 * (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ ((1 / 20 : ℝ) / 2)) := by
  set κ : ℝ := 1 / 20
  have hpoly_exp := poly_exp_le_one_explicit hlogL
  obtain ⟨hn, ht1, ht2, _⟩ := hyp
  have hL20 : 2 ^ 20 ≤ L := L_ge_2pow20 hlogL
  have hL200 : 200 ≤ L := le_trans (by norm_num) hL20
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have ht_pos : 1 ≤ t := by
    have : (1 : ℝ) ≤ (t : ℝ) := by have hL200' : (200 : ℝ) ≤ L := (by exact_mod_cast hL200); linarith
    exact_mod_cast this
  set R := Rk κ L
  have hLκ_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ (κ / 2) := Real.one_le_rpow hL1' (by positivity)
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp ((L : ℝ) ^ (κ / 2)) := by
    have h1 : (1 : ℝ) + (L : ℝ) ^ (κ / 2) ≤ Real.exp ((L : ℝ) ^ (κ / 2)) := by
      linarith [Real.add_one_le_exp ((L : ℝ) ^ (κ / 2))]
    linarith
  have hR_ge_half : (1 / 2 : ℝ) * Real.exp ((L : ℝ) ^ (κ / 2)) ≤ (R : ℝ) := by
    have hfl : Real.exp ((L : ℝ) ^ (κ / 2)) - 1 < (R : ℝ) := Nat.sub_one_lt_floor (Real.exp ((L : ℝ) ^ (κ / 2)))
    linarith
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ (R : ℝ) := by linarith
    exact_mod_cast this
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR1
  have hR_le_exp : (R : ℝ) ≤ Real.exp ((L : ℝ) ^ (κ / 2)) := Nat.floor_le (Real.exp_pos _).le
  have hR_le_pow : (R : ℝ) ≤ (2 : ℝ) ^ ((0.002 : ℝ) * L) := (regime2_asymp_bound_explicit hlogL).1
  have h2_091 : (2 : ℝ) ^ ((0.91 : ℝ) * L) * (L : ℝ) * (R : ℝ) ≤ (2 : ℝ) ^ L / (R : ℝ) := by
    rw [le_div_iff₀ hR_pos]
    have hL_le : (L : ℝ) ≤ (2 : ℝ) ^ ((0.05 : ℝ) * L) := by
      have hfac := Real.pow_div_factorial_le_exp ((0.01 : ℝ) * L) (by positivity) 2
      have hL2 : (L : ℝ) ≤ ((0.01 : ℝ) * L) ^ 2 / (Nat.factorial 2 : ℝ) := by
        have hL20' : (2 ^ 20 : ℝ) ≤ L := by exact_mod_cast hL20
        simp only [Nat.factorial]; norm_num; nlinarith
      have he2 : Real.exp ((0.01 : ℝ) * L) ≤ (2 : ℝ) ^ ((0.05 : ℝ) * L) := by
        have h1' : Real.exp 1 ≤ (2 : ℝ) ^ (5 : ℝ) := by have := Real.exp_one_lt_d9; norm_num; linarith
        calc Real.exp ((0.01 : ℝ) * L) = (Real.exp 1) ^ ((0.01 : ℝ) * L) := by rw [← Real.exp_mul]; ring_nf
          _ ≤ ((2 : ℝ) ^ (5 : ℝ)) ^ ((0.01 : ℝ) * L) := Real.rpow_le_rpow (Real.exp_pos 1).le h1' (by positivity)
          _ = (2 : ℝ) ^ ((0.05 : ℝ) * L) := by rw [← Real.rpow_mul (by norm_num), show (5 : ℝ) * ((0.01 : ℝ) * L) = (0.05 : ℝ) * L by ring]
      exact hL2.trans (hfac.trans he2)
    calc (2 : ℝ) ^ ((0.91 : ℝ) * L) * (L : ℝ) * (R : ℝ) * (R : ℝ)
        ≤ (2 : ℝ) ^ ((0.91 : ℝ) * L) * (2 : ℝ) ^ ((0.05 : ℝ) * L) * (2 : ℝ) ^ ((0.002 : ℝ) * L) * (2 : ℝ) ^ ((0.002 : ℝ) * L) := by gcongr
      _ = (2 : ℝ) ^ ((0.964 : ℝ) * L) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          rw [show (0.91 : ℝ) * L + (0.05 : ℝ) * L + (0.002 : ℝ) * L + (0.002 : ℝ) * L = (0.964 : ℝ) * L by ring]
      _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
  have hn_ge2 : 2 ≤ n := le_trans (by norm_num : 2 ≤ 2 ^ (200 - 1)) (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn.1)
  have h2L_le_2n : (2 : ℝ) ^ L ≤ 2 * (n : ℝ) := by
    have h1 : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have h2 : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by rw [← pow_succ', show L - 1 + 1 = L by omega]
    linarith
  set x := n - 1
  have hx_le : x ≤ 2 ^ L := by have := hn.2; omega
  set uL := L / 3
  set U := 2 ^ uL
  have hU1 : 1 ≤ U := Nat.one_le_pow _ _ (by norm_num)
  have hUx : U ≤ x := by
    have h1 : U ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (L - 2) < 2 ^ (L - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have := hn.1; omega
  have hU2_le_divR : ((U ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L / (R : ℝ) := by
    rw [le_div_iff₀ hR_pos]
    have hU2_le : ((U ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((0.70 : ℝ) * L) := by
      have : U ^ 2 = 2 ^ (2 * uL) := by simp only [U, ← pow_mul, mul_comm]
      rw [this, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (2 * uL : ℝ) ≤ (2 / 3 : ℝ) * L := by
          have h2 : (3 * (2 * uL) : ℕ) ≤ 2 * L := by omega
          have h3 : (3 : ℝ) * (2 * uL : ℕ) ≤ 2 * (L : ℝ) := by exact_mod_cast h2
          push_cast at h3 ⊢; linarith
        push_cast; linarith)
    calc ((U ^ 2 : ℕ) : ℝ) * (R : ℝ)
        ≤ (2 : ℝ) ^ ((0.70 : ℝ) * L) * (2 : ℝ) ^ ((0.002 : ℝ) * L) := mul_le_mul hU2_le hR_le_pow hR_pos.le (by positivity)
      _ = (2 : ℝ) ^ ((0.702 : ℝ) * L) := by rw [← Real.rpow_add (by norm_num), show (0.70 : ℝ) * L + (0.002 : ℝ) * L = (0.702 : ℝ) * L by ring]
      _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
  set g : ℕ → ℂ := fun m => if Odd m then ((Hbot n t m : ℤ) : ℂ) * D8Interfaces.e (ϑ * m) else 0
  have hg1 : ∀ m, ‖g m‖ ≤ 1 := by
    intro m; simp only [g]; split_ifs
    · rw [norm_mul, D8RowResidual2.norm_Hbot]
      have : ‖D8Interfaces.e (ϑ * m)‖ = 1 := by unfold D8Interfaces.e; exact norm_eC _
      rw [this]; norm_num
    · simp
  have hHbot_eq : HbotSum n t ϑ = ∑ m ∈ Icc 1 x, (Λ m : ℂ) * g m := by
    unfold HbotSum
    have hIco : Ico 1 n = Icc 1 x := by ext m; simp only [mem_Ico, mem_Icc]; omega
    rw [hIco, sum_filter]
    apply sum_congr rfl; intro m _
    simp only [g]; split_ifs <;> ring
  set F : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then Λ m else 0, by simp⟩
  set G : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then (ArithmeticFunction.moebius m : ℝ) else 0, by simp⟩
  set cGF : ℕ → ℝ := fun a => (G * F) a
  set apr : ℕ → ℝ := fun a => (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) *
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) a
  have hVsplit := vaughan_split_Icc hU1 hUx g
  set Tgt := (2 : ℝ) ^ L * (L : ℝ) ^ 5 / Real.sqrt (R : ℝ)
  have hsqrt_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hR_pos
  have hsqrt_le : Real.sqrt (R : ℝ) ≤ (R : ℝ) := by
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    calc Real.sqrt (R : ℝ) ≤ Real.sqrt ((R : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (R : ℝ) := Real.sqrt_sq hR_pos.le
  have hdivR_le_sqrt : (2 : ℝ) ^ L / (R : ℝ) ≤ (2 : ℝ) ^ L / Real.sqrt (R : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le
  have hP1 : ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m‖ ≤ Tgt := by
    have h1 : ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m‖ ≤ (U : ℝ) * (L : ℝ) := by
      calc _ ≤ ∑ m ∈ Icc 1 U, ‖(Λ m : ℂ) * g m‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Icc 1 U, Λ m := sum_le_sum fun m _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hg1 m)
        _ ≤ (U : ℝ) * (L : ℝ) := sum_Icc_vonMangoldt_le (hUx.trans hx_le)
    have hU_le_U2 : (U : ℝ) ≤ ((U ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow (by norm_num) U
    have hU_div : (U : ℝ) ≤ (2 : ℝ) ^ L / Real.sqrt (R : ℝ) :=
      (hU_le_U2.trans hU2_le_divR).trans hdivR_le_sqrt
    have hL5 : (L : ℝ) ≤ (L : ℝ) ^ 5 := by
      calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1' (by norm_num)
    exact h1.trans (by
      calc (U : ℝ) * (L : ℝ) ≤ ((2 : ℝ) ^ L / Real.sqrt (R : ℝ)) * (L : ℝ) ^ 5 :=
            mul_le_mul hU_div hL5 hL_pos.le (by positivity)
        _ = Tgt := by simp only [Tgt]; ring)
  have hI_inner_eq : ∀ a N : ℕ, ‖∑ b ∈ Icc 1 N, g (a * b)‖ ≤
      ‖∑ b ∈ (Ico 1 (N + 1)).filter Odd,
        ((Hbot n t (a * b) : ℤ) : ℂ) * D8Interfaces.e (ϑ * ((a * b : ℕ) : ℝ))‖ := by
    intro a N
    by_cases ha : Odd a
    · have hI : Icc 1 N = Ico 1 (N + 1) := by ext b; simp only [mem_Icc, mem_Ico]; omega
      rw [hI, sum_filter]
      have hcongr : ∀ b ∈ Ico 1 (N + 1), g (a * b) =
          if Odd b then ((Hbot n t (a * b) : ℤ) : ℂ) * D8Interfaces.e (ϑ * ((a * b : ℕ) : ℝ)) else 0 := by
        intro b _; simp only [g]; by_cases hb : Odd b
        · rw [if_pos (ha.mul hb), if_pos hb]
        · rw [if_neg (fun h => hb (Nat.odd_mul.1 h).2), if_neg hb]
      rw [sum_congr rfl hcongr]
    · have hz : ∀ b ∈ Icc 1 N, g (a * b) = 0 := by
        intro b _; simp only [g]; rw [if_neg (fun h => ha (Nat.odd_mul.1 h).1)]
      rw [sum_eq_zero hz, norm_zero]; exact norm_nonneg _
  have hTypeI_core : ∀ (Nf : ℕ → ℕ), (∀ a ∈ Icc 1 U, Nf a ≤ x / a) →
      ∑ a ∈ Icc 1 U, ‖∑ b ∈ Icc 1 (Nf a), g (a * b)‖ ≤ 3000 * (2 : ℝ) ^ L * (L : ℝ) ^ 2 / (R : ℝ) := by
    intro Nf hNf
    have hsplit1 : Icc 1 U = insert 1 (Ioc (2 ^ 0) (2 ^ uL)) := by
      ext a; simp only [mem_Icc, mem_insert, mem_Ioc, pow_zero, U]; omega
    have hnot1 : (1 : ℕ) ∉ Ioc (2 ^ 0) (2 ^ uL) := by simp
    rw [hsplit1, sum_insert hnot1, sum_Ioc_dyadic 0 uL (Nat.zero_le uL)]
    have hdyad_bound : ∀ A : ℕ, 1 ≤ A → 2 * A ≤ 2 * U → ∀ S : Finset ℕ, S ⊆ Icc A (2 * A) →
        (∀ a ∈ S, Nf a ≤ x / a) →
        ∑ a ∈ S, ‖∑ b ∈ Icc 1 (Nf a), g (a * b)‖ ≤ 1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
      intro A hA1 hA2U S hS hNfS
      set Y := (2 : ℝ) ^ L / ((A : ℝ) * (2 : ℝ) ^ t)
      have h2A_le : ((2 * A : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((0.51 : ℝ) * L) := by
        have h1 : 2 * A ≤ 2 ^ (uL + 1) := by
          have : 2 * U = 2 ^ (uL + 1) := by simp only [U]; ring
          omega
        have h2 : ((2 * A : ℕ) : ℝ) ≤ (2 : ℝ) ^ (uL + 1) := by exact_mod_cast h1
        refine h2.trans ?_
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have huL : (uL : ℝ) ≤ (L : ℝ) / 3 := by
          have h3 : (3 * uL : ℕ) ≤ L := by omega
          have h3R : (3 : ℝ) * (uL : ℝ) ≤ (L : ℝ) := by exact_mod_cast h3
          linarith
        have hL200' : (200 : ℝ) ≤ L := by exact_mod_cast hL200
        push_cast; linarith
      have hY1 : 1 ≤ Y := by
        rw [one_le_div (by positivity)]
        have hA_le : (A : ℝ) ≤ (2 : ℝ) ^ ((0.51 : ℝ) * L) := (show (A : ℝ) ≤ ((2 * A : ℕ) : ℝ) by exact_mod_cast (show A ≤ 2 * A by omega)).trans h2A_le
        have h2t_le : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ ((0.35 : ℝ) * L) := by
          rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2
        calc (A : ℝ) * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ ((0.51 : ℝ) * L) * (2 : ℝ) ^ ((0.35 : ℝ) * L) :=
              mul_le_mul hA_le h2t_le (by positivity) (by positivity)
          _ = (2 : ℝ) ^ ((0.86 : ℝ) * L) := by rw [← Real.rpow_add (by norm_num), show (0.51 : ℝ) * L + (0.35 : ℝ) * L = (0.86 : ℝ) * L by ring]
          _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
      have hper : ∀ a ∈ S, ‖∑ b ∈ Icc 1 (Nf a), g (a * b)‖ ≤
          2 * ((2 : ℝ) ^ t * D8RowResidual6.fW (ϑ * 2 ^ t) (2 * Y) a) := by
        intro a ha
        refine (hI_inner_eq a (Nf a)).trans ?_
        have ha_Icc := mem_Icc.1 (hS ha)
        have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
        have hN_le : ((Nf a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t + 1 ≤ 2 * (2 * Y) := by
          have h1 : (Nf a : ℝ) ≤ (2 : ℝ) ^ L / (a : ℝ) := by
            have hxa : (Nf a : ℝ) ≤ ((x / a : ℕ) : ℝ) := by exact_mod_cast hNfS a ha
            have hdiv : ((x / a : ℕ) : ℝ) ≤ (x : ℝ) / (a : ℝ) := Nat.cast_div_le
            have hxR : (x : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hx_le
            exact hxa.trans (hdiv.trans (div_le_div_of_nonneg_right hxR ha_pos.le))
          have h2 : (Nf a : ℝ) / (2 : ℝ) ^ t ≤ Y := by
            calc (Nf a : ℝ) / (2 : ℝ) ^ t ≤ ((2 : ℝ) ^ L / (a : ℝ)) / (2 : ℝ) ^ t :=
                  div_le_div_of_nonneg_right h1 (by positivity)
              _ = (2 : ℝ) ^ L / ((a : ℝ) * (2 : ℝ) ^ t) := by rw [div_div]
              _ ≤ (2 : ℝ) ^ L / ((A : ℝ) * (2 : ℝ) ^ t) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (mul_le_mul_of_nonneg_right (by exact_mod_cast ha_Icc.1) (by positivity))
          have h1t : (1 : ℝ) / (2 : ℝ) ^ t ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_pow t 2 (by norm_num)) (by positivity)
          have hcast : ((Nf a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t = (Nf a : ℝ) / (2 : ℝ) ^ t + 1 / (2 : ℝ) ^ t := by push_cast; ring
          rw [hcast]; linarith
        obtain ⟨h1, h2⟩ := typeI_inner ht_pos n a (Nf a + 1) ϑ
        have hθ : ϑ * a * 2 ^ t = ϑ * 2 ^ t * a := by ring
        unfold D8RowResidual6.fW
        split_ifs with hd0
        · calc _ ≤ (2 : ℝ) ^ t * (((Nf a + 1 : ℕ) : ℝ) / 2 ^ t + 1) := h1
            _ ≤ (2 : ℝ) ^ t * (2 * (2 * Y)) := mul_le_mul_of_nonneg_left hN_le (by positivity)
            _ = 2 * ((2 : ℝ) ^ t * (2 * Y)) := by ring
        · have hdpos : 0 < dn (ϑ * a * 2 ^ t) := by
            rw [hθ]; unfold dn; exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd0)
          rcases le_total (2 * Y) (|ϑ * 2 ^ t * a - round (ϑ * 2 ^ t * a)|)⁻¹ with hm | hm
          · rw [min_eq_left hm]
            calc _ ≤ (2 : ℝ) ^ t * (((Nf a + 1 : ℕ) : ℝ) / 2 ^ t + 1) := h1
              _ ≤ (2 : ℝ) ^ t * (2 * (2 * Y)) := mul_le_mul_of_nonneg_left hN_le (by positivity)
              _ = 2 * ((2 : ℝ) ^ t * (2 * Y)) := by ring
          · rw [min_eq_right hm]
            refine (h2 hdpos).trans ?_
            rw [hθ]; unfold dn
            have hnn : 0 ≤ (|ϑ * 2 ^ t * a - round (ϑ * 2 ^ t * a)|)⁻¹ := inv_nonneg.2 (abs_nonneg _)
            have heq : (2 : ℝ) ^ t * (1 / (2 * |ϑ * 2 ^ t * a - round (ϑ * 2 ^ t * a)|)) =
                (1 / 2) * ((2 : ℝ) ^ t * (|ϑ * 2 ^ t * a - round (ϑ * 2 ^ t * a)|)⁻¹) := by field_simp
            rw [heq]; linarith [mul_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ t by positivity) hnn]
      have hSsub : S ⊆ Icc 1 (2 * A) := fun a ha => by
        have := mem_Icc.1 (hS ha); exact mem_Icc.2 ⟨by omega, by omega⟩
      have hmin := regime1_min_sum hL200 ht2 (show 1 ≤ 2 * A by omega) h2A_le (by linarith : 1 ≤ 2 * Y) hd hnotM hR1
      have hKY : ((2 * A : ℕ) : ℝ) * (2 * Y) * (2 : ℝ) ^ t = 4 * (2 : ℝ) ^ L := by
        simp only [Y]; push_cast; field_simp; ring
      rw [hKY] at hmin
      have h1_div : (2 : ℝ) ^ L / (R : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
        apply div_le_div_of_nonneg_right _ hR_pos.le
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L by positivity]
      calc ∑ a ∈ S, ‖∑ b ∈ Icc 1 (Nf a), g (a * b)‖
          ≤ ∑ a ∈ S, 2 * ((2 : ℝ) ^ t * D8RowResidual6.fW (ϑ * 2 ^ t) (2 * Y) a) := sum_le_sum hper
        _ = 2 * ((2 : ℝ) ^ t * ∑ a ∈ S, D8RowResidual6.fW (ϑ * 2 ^ t) (2 * Y) a) := by rw [← mul_sum, ← mul_sum]
        _ ≤ 2 * ((2 : ℝ) ^ t * ∑ a ∈ Icc 1 (2 * A), D8RowResidual6.fW (ϑ * 2 ^ t) (2 * Y) a) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => D8RowResidual6.fW_nonneg (by positivity) _)
              (by positivity)) (by norm_num)
        _ ≤ 2 * (100 * (4 * (2 : ℝ) ^ L + (2 : ℝ) ^ L) * (L : ℝ) / (R : ℝ) +
              200 * (2 : ℝ) ^ ((0.91 : ℝ) * L) * (L : ℝ) * (R : ℝ)) :=
            mul_le_mul_of_nonneg_left hmin (by norm_num)
        _ ≤ 2 * (500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) + 200 * ((2 : ℝ) ^ L / (R : ℝ))) := by
            have heq : 100 * (4 * (2 : ℝ) ^ L + (2 : ℝ) ^ L) * (L : ℝ) / (R : ℝ) =
                500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by ring
            have h2' : 200 * (2 : ℝ) ^ ((0.91 : ℝ) * L) * (L : ℝ) * (R : ℝ) ≤ 200 * ((2 : ℝ) ^ L / (R : ℝ)) := by
              have := mul_le_mul_of_nonneg_left h2_091 (by norm_num : (0 : ℝ) ≤ 200)
              linarith
            rw [heq]; linarith
        _ ≤ 1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
            have hX_nn : (0 : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by positivity
            have h1' : 200 * ((2 : ℝ) ^ L / (R : ℝ)) ≤ 200 * ((2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) :=
              mul_le_mul_of_nonneg_left h1_div (by norm_num)
            have heq1 : 500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) = 500 * ((2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) := by ring
            have heq2 : 1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) = 1500 * ((2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) := by ring
            rw [heq1, heq2]; linarith
    have h1_term : ‖∑ b ∈ Icc 1 (Nf 1), g (1 * b)‖ ≤ 1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
      have := hdyad_bound 1 le_rfl (by omega) {1} (by intro a ha; simp at ha; subst ha; simp)
        (by intro a ha; simp at ha; subst ha; exact hNf 1 (mem_Icc.2 ⟨le_rfl, hU1⟩))
      simpa using this
    have hdyad_all : ∑ μ ∈ Icc 1 uL, ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), ‖∑ b ∈ Icc 1 (Nf a), g (a * b)‖ ≤
        (uL : ℝ) * (1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) := by
      calc _ ≤ ∑ _μ ∈ Icc 1 uL, (1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) := by
            apply sum_le_sum; intro μ hμ
            have hμ' := mem_Icc.1 hμ
            have h2A_le : 2 * 2 ^ (μ - 1) ≤ 2 * U := by
              have : 2 * 2 ^ (μ - 1) = 2 ^ μ := by rw [← pow_succ', show μ - 1 + 1 = μ by omega]
              have : 2 ^ μ ≤ U := Nat.pow_le_pow_right (by norm_num) hμ'.2
              omega
            exact hdyad_bound (2 ^ (μ - 1)) (Nat.one_le_pow _ _ (by norm_num)) h2A_le
              (Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)))
              (fun a ha => by have := mem_Ioc.1 ha; exact mem_Icc.2 ⟨by omega, by omega⟩)
              (fun a ha => hNf a (mem_Icc.2 ⟨by have := mem_Ioc.1 ha; omega, by
                have := mem_Ioc.1 ha
                have h2p : 2 * 2 ^ (μ - 1) = 2 ^ μ := by rw [← pow_succ', show μ - 1 + 1 = μ by omega]
                have h2u : 2 ^ μ ≤ U := Nat.pow_le_pow_right (by norm_num) hμ'.2
                omega⟩))
        _ = (uL : ℝ) * (1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) := by
            rw [sum_const, Nat.card_Icc, show uL + 1 - 1 = uL by omega, nsmul_eq_mul]
    have huL_le : (uL : ℝ) + 1 ≤ 2 * (L : ℝ) := by
      have : uL + 1 ≤ 2 * L := by omega
      exact_mod_cast this
    calc _ ≤ 1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) + (uL : ℝ) * (1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) :=
          add_le_add h1_term hdyad_all
      _ = ((uL : ℝ) + 1) * (1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) := by ring
      _ ≤ (2 * (L : ℝ)) * (1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) :=
          mul_le_mul_of_nonneg_right huL_le (by positivity)
      _ = 3000 * (2 : ℝ) ^ L * (L : ℝ) ^ 2 / (R : ℝ) := by ring
  have hP2 : ‖∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
      ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * g (a * b)‖ ≤ 6000 * Tgt := by
    have hex : ∀ a ∈ Icc 1 U, ∃ Na : ℕ, Na ≤ x / a ∧
        ∀ N ∈ Icc 1 (x / a), ‖∑ b ∈ Icc 1 N, g (a * b)‖ ≤ ‖∑ b ∈ Icc 1 Na, g (a * b)‖ := by
      intro a _
      by_cases h0 : x / a = 0
      · refine ⟨0, by omega, fun N hN => by simp only [mem_Icc] at hN; omega⟩
      · have hne : (Icc 1 (x / a)).Nonempty := ⟨1, mem_Icc.2 ⟨le_rfl, Nat.pos_of_ne_zero h0⟩⟩
        obtain ⟨Na, hNa_mem, hNa_max⟩ := Finset.exists_max_image (Icc 1 (x / a)) (fun N => ‖∑ b ∈ Icc 1 N, g (a * b)‖) hne
        exact ⟨Na, (mem_Icc.1 hNa_mem).2, hNa_max⟩
    classical
    let Nf : ℕ → ℕ := fun a => if h : a ∈ Icc 1 U then (hex a h).choose else 0
    have hNf_le : ∀ a ∈ Icc 1 U, Nf a ≤ x / a := fun a ha => by
      simp only [Nf, dif_pos ha]; exact (hex a ha).choose_spec.1
    have hNf_max : ∀ a ∈ Icc 1 U, ∀ N ∈ Icc 1 (x / a),
        ‖∑ b ∈ Icc 1 N, g (a * b)‖ ≤ ‖∑ b ∈ Icc 1 (Nf a), g (a * b)‖ := fun a ha => by
      simp only [Nf, dif_pos ha]; exact (hex a ha).choose_spec.2
    have hlog_le : ∀ a, Real.log ((max (x / a) 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
      intro a
      have h1 : max (x / a) 1 ≤ 2 ^ L := max_le ((Nat.div_le_self x a).trans hx_le) (Nat.one_le_pow _ _ (by norm_num))
      calc Real.log ((max (x / a) 1 : ℕ) : ℝ) ≤ Real.log ((2 ^ L : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast h1)
        _ = (L : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9 |>.trans (by norm_num)) hL_pos.le
        _ = (L : ℝ) := mul_one _
    have hsum1 : ‖∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
        ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * g (a * b)‖ ≤
        2 * (L : ℝ) * ∑ a ∈ Icc 1 U, ‖∑ b ∈ Icc 1 (Nf a), g (a * b)‖ := by
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
      rw [norm_mul, Complex.norm_real]
      have hμ : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := abs_moebius_le_one a
      have hab := partial_summation_log (x / a) (fun b => g (a * b)) (norm_nonneg _) (hNf_max a ha)
      have hab' : ‖∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * g (a * b)‖ ≤
          2 * (L : ℝ) * ‖∑ b ∈ Icc 1 (Nf a), g (a * b)‖ :=
        hab.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlog_le a) (by norm_num)) (norm_nonneg _))
      exact (mul_le_of_le_one_left (norm_nonneg _) hμ).trans hab'
    have hL35 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1' (by norm_num)
    calc _ ≤ 2 * (L : ℝ) * (3000 * (2 : ℝ) ^ L * (L : ℝ) ^ 2 / (R : ℝ)) :=
          hsum1.trans (mul_le_mul_of_nonneg_left (hTypeI_core Nf hNf_le) (by positivity))
      _ = 6000 * ((2 : ℝ) ^ L / (R : ℝ)) * (L : ℝ) ^ 3 := by ring
      _ ≤ 6000 * ((2 : ℝ) ^ L / Real.sqrt (R : ℝ)) * (L : ℝ) ^ 5 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdivR_le_sqrt (by norm_num)) hL35 (by positivity) (by positivity)
      _ = 6000 * Tgt := by simp only [Tgt]; ring
  have hP3 : ‖∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), g (a * b)‖ ≤ 3000 * Tgt := by
    have hsum1 : ‖∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), g (a * b)‖ ≤
        (L : ℝ) * ∑ a ∈ Icc 1 U, ‖∑ b ∈ Icc 1 (x / a), g (a * b)‖ := by
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
      rw [norm_mul, Complex.norm_real]
      have ha_le : a ≤ 2 ^ L := (mem_Icc.1 ha).2.trans (hUx.trans hx_le)
      exact mul_le_mul_of_nonneg_right (abs_cGF_le_L ha_le) (norm_nonneg _)
    have hL35 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1' (by norm_num)
    calc _ ≤ (L : ℝ) * (3000 * (2 : ℝ) ^ L * (L : ℝ) ^ 2 / (R : ℝ)) :=
          hsum1.trans (mul_le_mul_of_nonneg_left (hTypeI_core (fun a => x / a) (fun _ _ => le_rfl)) hL_pos.le)
      _ = 3000 * ((2 : ℝ) ^ L / (R : ℝ)) * (L : ℝ) ^ 3 := by ring
      _ ≤ 3000 * ((2 : ℝ) ^ L / Real.sqrt (R : ℝ)) * (L : ℝ) ^ 5 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdivR_le_sqrt (by norm_num)) hL35 (by positivity) (by positivity)
      _ = 3000 * Tgt := by simp only [Tgt]; ring
  have hTypeII_box_ordered : ∀ (μ ν : ℕ) (α β : ℕ → ℂ),
      1 ≤ μ → μ ≤ ν → ν ≤ L → μ + ν ≤ L + 1 →
      ((2 ^ (ν - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ L / (R : ℝ) →
      (2 : ℝ) ^ L / (R : ℝ) ^ 2 ≤ ((2 ^ (μ - 1) : ℕ) : ℝ) * ((2 ^ (ν - 1) : ℕ) : ℝ) →
      (∑ m ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), ‖α m‖ ^ 2) *
        (∑ k ∈ Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1)), ‖β k‖ ^ 2) ≤
        2 * ((2 ^ (μ - 1) : ℕ) : ℝ) * ((2 ^ (ν - 1) : ℕ) : ℝ) * (L : ℝ) ^ 4 →
      ‖∑ m ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), α m *
        ∑ k ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun k => m * k ≤ x), β k * g (m * k)‖ ≤
        100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ) := by
    intro μ ν α β hμ1 hμν hνL hsum_le hB_le_divR hAB_ge hA2B2
    set A := 2 ^ (μ - 1)
    set B := 2 ^ (ν - 1)
    have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (by norm_num)
    have hAB_le : (A : ℝ) * (B : ℝ) ≤ (2 : ℝ) ^ L := by
      have : A * B = 2 ^ (μ + ν - 2) := by simp only [A, B, ← pow_add]; congr 1; omega
      have h1 : A * B ≤ 2 ^ L := by rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast h1
    have hA_le : (A : ℝ) ≤ (2 : ℝ) ^ ((0.51 : ℝ) * L) := by
      have h2 : μ - 1 ≤ L / 2 := by omega
      have h3 : (A : ℝ) ≤ (2 : ℝ) ^ (L / 2) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) h2
      refine h3.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) / 2 := by
          have h2 : (2 * (L / 2) : ℕ) ≤ L := by omega
          have h2R : (2 : ℝ) * ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2
          linarith
        linarith)
    have hB_ge_2t : (2 : ℝ) ^ t ≤ (B : ℝ) := by
      have hB2_ge : (2 : ℝ) ^ L / (R : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := by
        have hAB_B2 : (A : ℝ) * (B : ℝ) ≤ (B : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
        exact hAB_ge.trans hAB_B2
      have h2t2 : ((2 : ℝ) ^ t) ^ 2 ≤ (2 : ℝ) ^ L / (R : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have h2t_le : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ ((0.35 : ℝ) * L) := by
          rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2
        calc ((2 : ℝ) ^ t) ^ 2 * (R : ℝ) ^ 2
            ≤ ((2 : ℝ) ^ ((0.35 : ℝ) * L)) ^ 2 * ((2 : ℝ) ^ ((0.002 : ℝ) * L)) ^ 2 := by gcongr
          _ = (2 : ℝ) ^ ((0.704 : ℝ) * L) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_natCast ((2 : ℝ) ^ _),
                  ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
              push_cast; rw [show (0.35 : ℝ) * L * 2 + (0.002 : ℝ) * L * 2 = (0.704 : ℝ) * L by ring]
          _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
      have hsq : ((2 : ℝ) ^ t) ^ 2 ≤ (B : ℝ) ^ 2 := h2t2.trans hB2_ge
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ t by positivity, show (0 : ℝ) ≤ (B : ℝ) by positivity]
    have hY_eq : max ((B : ℝ) / (2 : ℝ) ^ t) 1 = (B : ℝ) / (2 : ℝ) ^ t :=
      max_eq_left ((one_le_div (by positivity)).2 hB_ge_2t)
    have hbox := regime1_typeII_box (A := A) (B := B) (x := x) (n := n) ht_pos ϑ α β
    dsimp only at hbox
    rw [hY_eq] at hbox
    have hmin := regime1_min_sum hL200 ht2 hA1 hA_le ((one_le_div (by positivity)).2 hB_ge_2t) hd hnotM hR1
    have hKY : (A : ℝ) * ((B : ℝ) / (2 : ℝ) ^ t) * (2 : ℝ) ^ t = (A : ℝ) * (B : ℝ) := by field_simp
    rw [hKY] at hmin
    have hmin_le : (2 : ℝ) ^ t * ∑ h ∈ Icc 1 A, D8RowResidual6.fW (ϑ * 2 ^ t) ((B : ℝ) / (2 : ℝ) ^ t) h ≤
        400 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
      have h1 : 100 * ((A : ℝ) * (B : ℝ) + (2 : ℝ) ^ L) * (L : ℝ) / (R : ℝ) ≤
          200 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
        apply div_le_div_of_nonneg_right _ hR_pos.le
        nlinarith [hAB_le, hL_pos]
      have h2 : (2 : ℝ) ^ L / (R : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
        apply div_le_div_of_nonneg_right _ hR_pos.le
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L by positivity]
      have h3 : 200 * (2 : ℝ) ^ ((0.91 : ℝ) * L) * (L : ℝ) * (R : ℝ) ≤ 200 * ((2 : ℝ) ^ L / (R : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h2_091 (by norm_num : (0 : ℝ) ≤ 200)
        linarith
      have h2' : 200 * ((2 : ℝ) ^ L / (R : ℝ)) ≤ 200 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
        have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 200)
        have heq : 200 * ((2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) = 200 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by ring
        linarith
      have heq4 : 200 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) + 200 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) =
          400 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by ring
      linarith [hmin, h1, h3, h2', heq4]
    have hB_le' : (B : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) :=
      hB_le_divR.trans (div_le_div_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L by positivity]) hR_pos.le)
    have hbr : (B : ℝ) + 4 * (2 : ℝ) ^ t * ∑ h ∈ Icc 1 A, D8RowResidual6.fW (ϑ * 2 ^ t) ((B : ℝ) / (2 : ℝ) ^ t) h ≤
        2000 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
      have h4 : 4 * (2 : ℝ) ^ t * ∑ h ∈ Icc 1 A, D8RowResidual6.fW (ϑ * 2 ^ t) ((B : ℝ) / (2 : ℝ) ^ t) h ≤
          1600 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
        have := mul_le_mul_of_nonneg_left hmin_le (by norm_num : (0 : ℝ) ≤ 4)
        have heq : 4 * (400 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) = 1600 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by ring
        linarith
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by positivity
      have heq1 : 1600 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) = 1600 * ((2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) := by ring
      have heq2 : 2000 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) = 2000 * ((2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) := by ring
      rw [heq2]; linarith [hB_le', h4, heq1]
    have hprod_le : (∑ k ∈ Ioc B (2 * B), ‖β k‖ ^ 2) * (∑ m ∈ Ioc A (2 * A), ‖α m‖ ^ 2) ≤
        2 * (2 : ℝ) ^ L * (L : ℝ) ^ 4 := by
      rw [mul_comm]
      exact hA2B2.trans (by
        calc 2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 = 2 * ((A : ℝ) * (B : ℝ)) * (L : ℝ) ^ 4 := by ring
          _ ≤ 2 * (2 : ℝ) ^ L * (L : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB_le (by norm_num)) (by positivity))
    have hsq_bound : ‖∑ m ∈ Ioc A (2 * A), α m *
        ∑ k ∈ (Ioc B (2 * B)).filter (fun k => m * k ≤ x), β k * g (m * k)‖ ^ 2 ≤
        (100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) ^ 2 := by
      have hL56 : (L : ℝ) ^ 5 ≤ (L : ℝ) ^ 6 := pow_le_pow_right₀ hL1' (by norm_num)
      calc _ ≤ (2 * (2 : ℝ) ^ L * (L : ℝ) ^ 4) * (2000 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) :=
            hbox.trans (mul_le_mul hprod_le hbr (add_nonneg (Nat.cast_nonneg B) (mul_nonneg (by positivity) (sum_nonneg fun _ _ => D8RowResidual6.fW_nonneg (by positivity) _))) (by positivity))
        _ = 4000 * ((2 : ℝ) ^ L) ^ 2 * (L : ℝ) ^ 5 / (R : ℝ) := by ring
        _ ≤ 10000 * ((2 : ℝ) ^ L) ^ 2 * (L : ℝ) ^ 6 / (R : ℝ) := by
            apply div_le_div_of_nonneg_right _ hR_pos.le
            have h1 := mul_le_mul_of_nonneg_left hL56 (show (0 : ℝ) ≤ 4000 * ((2 : ℝ) ^ L) ^ 2 by positivity)
            nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ L) ^ 2 * (L : ℝ) ^ 6 by positivity]
        _ = (100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) ^ 2 := by
            rw [div_pow, Real.sq_sqrt hR_pos.le]; ring
    nlinarith [norm_nonneg (∑ m ∈ Ioc A (2 * A), α m * ∑ k ∈ (Ioc B (2 * B)).filter (fun k => m * k ≤ x), β k * g (m * k)),
               show (0 : ℝ) ≤ 100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ) by positivity]
  have hP4 : ‖∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), g (a * b)‖ ≤ 102 * Tgt := by
    have hrewrite : ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), g (a * b) =
        (∑ a ∈ Ioc U (U ^ 2), if a ≤ x then (cGF a : ℂ) * g a else 0) +
        ∑ μ ∈ Icc (uL + 1) (2 * uL), ∑ ν ∈ Icc 1 L,
          ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (cGF a : ℂ) *
            ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (1 : ℂ) * g (a * b) := by
      have hper_a : ∀ a ∈ Ioc U (U ^ 2),
          (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), g (a * b) =
            (if a ≤ x then (cGF a : ℂ) * g a else 0) +
            (cGF a : ℂ) * ∑ b ∈ (Ioc (2 ^ 0) (2 ^ L)).filter (fun b => a * b ≤ x), (1 : ℂ) * g (a * b) := by
        intro a ha
        have ha1 : 1 ≤ a := by have := (mem_Ioc.1 ha).1; omega
        by_cases hax : a ≤ x
        · rw [if_pos hax]
          have h1le : 1 ≤ x / a := (Nat.le_div_iff_mul_le ha1).2 (by omega)
          have hIcc : Icc 1 (x / a) = insert 1 (Ioc 1 (x / a)) := by
            ext b; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
          have hnot : (1 : ℕ) ∉ Ioc 1 (x / a) := by simp
          rw [hIcc, sum_insert hnot, mul_one, mul_add]
          refine congrArg (_ + ·) (congrArg ((cGF a : ℂ) * ·) ?_)
          have hset : Ioc 1 (x / a) = (Ioc (2 ^ 0) (2 ^ L)).filter (fun b => a * b ≤ x) := by
            ext b; simp only [mem_Ioc, mem_filter, pow_zero]
            constructor
            · intro ⟨h1, h2⟩
              have hab : a * b ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha1).1 h2
              exact ⟨⟨h1, le_trans (Nat.le_mul_of_pos_left b ha1) (hab.trans hx_le)⟩, hab⟩
            · intro ⟨⟨h1, _⟩, hab⟩
              exact ⟨h1, (Nat.le_div_iff_mul_le ha1).2 (by rw [mul_comm]; exact hab)⟩
          rw [hset]; apply sum_congr rfl; intro b _; ring
        · rw [if_neg hax, zero_add]
          have hdiv : x / a = 0 := Nat.div_eq_of_lt (by omega)
          have hemp : (Ioc (2 ^ 0) (2 ^ L)).filter (fun b => a * b ≤ x) = ∅ := by
            rw [filter_eq_empty_iff]; intro b hb; have : 1 ≤ b := by have := (mem_Ioc.1 hb).1; omega
            have : a ≤ a * b := Nat.le_mul_of_pos_right a this; omega
          rw [hdiv, hemp]; simp
      rw [sum_congr rfl hper_a, sum_add_distrib]
      refine congrArg (_ + ·) ?_
      have hU2_eq : U ^ 2 = 2 ^ (2 * uL) := by simp only [U, ← pow_mul, mul_comm]
      rw [hU2_eq, sum_Ioc_dyadic uL (2 * uL) (by omega)]
      apply sum_congr rfl; intro μ _
      have hdyad_b : ∀ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)),
          (cGF a : ℂ) * ∑ b ∈ (Ioc (2 ^ 0) (2 ^ L)).filter (fun b => a * b ≤ x), (1 : ℂ) * g (a * b) =
            ∑ ν ∈ Icc 1 L, (cGF a : ℂ) *
              ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (1 : ℂ) * g (a * b) := by
        intro a _
        rw [← Finset.mul_sum (s := Icc 1 L)]
        refine congrArg ((cGF a : ℂ) * ·) ?_
        simp_rw [sum_filter]
        exact sum_Ioc_dyadic 0 L (Nat.zero_le L) (fun b => if a * b ≤ x then (1 : ℂ) * g (a * b) else 0)
      rw [sum_congr rfl hdyad_b, sum_comm]
    rw [hrewrite]
    have hb1_le : ‖∑ a ∈ Ioc U (U ^ 2), if a ≤ x then (cGF a : ℂ) * g a else 0‖ ≤ Tgt := by
      have h1 : ‖∑ a ∈ Ioc U (U ^ 2), if a ≤ x then (cGF a : ℂ) * g a else 0‖ ≤ ((U ^ 2 : ℕ) : ℝ) * (L : ℝ) := by
        calc _ ≤ ∑ a ∈ Ioc U (U ^ 2), ‖if a ≤ x then (cGF a : ℂ) * g a else 0‖ := norm_sum_le _ _
          _ ≤ ∑ _a ∈ Ioc U (U ^ 2), (L : ℝ) := sum_le_sum fun a _ => by
              split_ifs with hax
              · rw [norm_mul, Complex.norm_real]
                exact (mul_le_of_le_one_right (abs_nonneg _) (hg1 a)).trans (abs_cGF_le_L (hax.trans hx_le))
              · simp
          _ = ((Ioc U (U ^ 2)).card : ℝ) * (L : ℝ) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ((U ^ 2 : ℕ) : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_right (by rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le (U ^ 2) U) hL_pos.le
      have hL5 : (L : ℝ) ≤ (L : ℝ) ^ 5 := by
        calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1' (by norm_num)
      exact h1.trans (by
        calc ((U ^ 2 : ℕ) : ℝ) * (L : ℝ) ≤ ((2 : ℝ) ^ L / Real.sqrt (R : ℝ)) * (L : ℝ) ^ 5 :=
              mul_le_mul (hU2_le_divR.trans hdivR_le_sqrt) hL5 hL_pos.le (by positivity)
          _ = Tgt := by simp only [Tgt]; ring)
    have hbox : ∀ μ ∈ Icc (uL + 1) (2 * uL), ∀ ν ∈ Icc 1 L,
        ‖∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (cGF a : ℂ) *
          ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (1 : ℂ) * g (a * b)‖ ≤
          100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ) := by
      intro μ hμ ν hν
      simp only [mem_Icc] at hμ hν
      set A := 2 ^ (μ - 1)
      set B := 2 ^ (ν - 1)
      by_cases hhi : L + 2 ≤ μ + ν
      · have hemp : ∀ a ∈ Ioc A (2 * A), (Ioc B (2 * B)).filter (fun b => a * b ≤ x) = ∅ := by
          intro a ha; rw [filter_eq_empty_iff]; intro b hb
          have h1 : A < a := (mem_Ioc.1 ha).1
          have h2 : B < b := (mem_Ioc.1 hb).1
          have hAB : 2 ^ L ≤ A * B := by simp only [A, B, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          have : A * B < a * b := Nat.mul_lt_mul'' h1 h2
          omega
        have hz : ∑ a ∈ Ioc A (2 * A), (cGF a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (1 : ℂ) * g (a * b) = 0 := by
          apply sum_eq_zero; intro a ha; rw [hemp a ha]; simp
        rw [hz, norm_zero]; positivity
      · push Not at hhi
        by_cases hdrop : (A : ℝ) * (B : ℝ) < (2 : ℝ) ^ L / (R : ℝ) ^ 2
        · have h1 : ‖∑ a ∈ Ioc A (2 * A), (cGF a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (1 : ℂ) * g (a * b)‖ ≤
              (A : ℝ) * (B : ℝ) * (L : ℝ) := by
            have ha_le : ∀ a ∈ Ioc A (2 * A), a ≤ 2 ^ L := fun a ha => by
              have h2A : 2 * A = 2 ^ μ := by simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
              exact (mem_Ioc.1 ha).2.trans (h2A ▸ Nat.pow_le_pow_right (by norm_num) (by omega))
            calc _ ≤ ∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), ‖(1 : ℂ) * g (a * b)‖ := by
                  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
                  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
              _ ≤ ∑ a ∈ Ioc A (2 * A), (L : ℝ) * (B : ℝ) := sum_le_sum fun a ha => by
                  have hc : ‖(cGF a : ℂ)‖ ≤ (L : ℝ) := by rw [Complex.norm_real]; exact abs_cGF_le_L (ha_le a ha)
                  have hb : ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), ‖(1 : ℂ) * g (a * b)‖ ≤ (B : ℝ) := by
                    calc _ ≤ ∑ _b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (1 : ℝ) :=
                          sum_le_sum fun b _ => by rw [one_mul]; exact hg1 (a * b)
                      _ ≤ ((Ioc B (2 * B)).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast card_le_card (filter_subset _ _)
                      _ = (B : ℝ) := by rw [Nat.card_Ioc, show 2 * B - B = B by omega]
                  exact mul_le_mul hc hb (sum_nonneg fun _ _ => norm_nonneg _) hL_pos.le
              _ = (A : ℝ) * (B : ℝ) * (L : ℝ) := by rw [sum_const, Nat.card_Ioc, show 2 * A - A = A by omega, nsmul_eq_mul]; ring
          have hR_sq : (2 : ℝ) ^ L / (R : ℝ) ^ 2 ≤ (2 : ℝ) ^ L / Real.sqrt (R : ℝ) := by
            refine (div_le_div_of_nonneg_left (by positivity) hR_pos ?_).trans hdivR_le_sqrt
            have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
            nlinarith
          have hL13 : (L : ℝ) ≤ 100 * (L : ℝ) ^ 3 := by
            have : (L : ℝ) ≤ (L : ℝ) ^ 3 := by calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
                                                  _ ≤ (L : ℝ) ^ 3 := pow_le_pow_right₀ hL1' (by norm_num)
            nlinarith
          exact h1.trans (by
            calc (A : ℝ) * (B : ℝ) * (L : ℝ) ≤ ((2 : ℝ) ^ L / Real.sqrt (R : ℝ)) * (100 * (L : ℝ) ^ 3) :=
                  mul_le_mul (hdrop.le.trans hR_sq) hL13 hL_pos.le (by positivity)
              _ = 100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ) := by ring)
        · push Not at hdrop
          have hA_divR : (A : ℝ) ≤ (2 : ℝ) ^ L / (R : ℝ) := by
            have hA_U2 : A ≤ U ^ 2 := by
              have : U ^ 2 = 2 ^ (2 * uL) := by simp only [U, ← pow_mul, mul_comm]
              rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
            exact (by exact_mod_cast hA_U2 : (A : ℝ) ≤ ((U ^ 2 : ℕ) : ℝ)).trans hU2_le_divR
          have hB_divR : (B : ℝ) ≤ (2 : ℝ) ^ L / (R : ℝ) := by
            have hB_le : B ≤ 2 ^ (L - uL) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h1 : (B : ℝ) ≤ (2 : ℝ) ^ ((0.70 : ℝ) * L) := by
              refine (by exact_mod_cast hB_le : (B : ℝ) ≤ (2 : ℝ) ^ (L - uL)).trans ?_
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have h3 : (3 * (L - uL) : ℕ) ≤ 2 * L + 6 := by omega
                have h4 : (3 : ℝ) * ((L - uL : ℕ) : ℝ) ≤ 2 * (L : ℝ) + 6 := by exact_mod_cast h3
                have hL200' : (200 : ℝ) ≤ L := by exact_mod_cast hL200
                linarith)
            rw [le_div_iff₀ hR_pos]
            calc (B : ℝ) * (R : ℝ) ≤ (2 : ℝ) ^ ((0.70 : ℝ) * L) * (2 : ℝ) ^ ((0.002 : ℝ) * L) :=
                  mul_le_mul h1 hR_le_pow hR_pos.le (by positivity)
              _ = (2 : ℝ) ^ ((0.702 : ℝ) * L) := by rw [← Real.rpow_add (by norm_num), show (0.70 : ℝ) * L + (0.002 : ℝ) * L = (0.702 : ℝ) * L by ring]
              _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
          have hc2 : ∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2 ≤ (A : ℝ) * (L : ℝ) ^ 2 := by
            calc _ ≤ ∑ _a ∈ Ioc A (2 * A), (L : ℝ) ^ 2 := sum_le_sum fun a ha => by
                  rw [Complex.norm_real]
                  have ha_le : a ≤ 2 ^ L := by
                    have h2A : 2 * A = 2 ^ μ := by simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
                    exact (mem_Ioc.1 ha).2.trans (h2A ▸ Nat.pow_le_pow_right (by norm_num) (by omega))
                  exact pow_le_pow_left₀ (abs_nonneg _) (abs_cGF_le_L ha_le) 2
              _ = (A : ℝ) * (L : ℝ) ^ 2 := by rw [sum_const, Nat.card_Ioc, show 2 * A - A = A by omega, nsmul_eq_mul]
          have h12 : ∑ _b ∈ Ioc B (2 * B), ‖(1 : ℂ)‖ ^ 2 = (B : ℝ) := by
            simp [Nat.card_Ioc, show 2 * B - B = B by omega]
          have hL24 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1' (by norm_num)
          by_cases hord : μ ≤ ν
          · have hA2B2 : (∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2) * (∑ _b ∈ Ioc B (2 * B), ‖(1 : ℂ)‖ ^ 2) ≤
                2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by
              rw [h12]
              calc (∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2) * (B : ℝ)
                  ≤ ((A : ℝ) * (L : ℝ) ^ 2) * (B : ℝ) := mul_le_mul_of_nonneg_right hc2 (by positivity)
                _ ≤ ((A : ℝ) * (L : ℝ) ^ 4) * (B : ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL24 (by positivity)) (by positivity)
                _ ≤ 2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by linarith [show (0 : ℝ) ≤ (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 by positivity]
            exact hTypeII_box_ordered μ ν (fun a => (cGF a : ℂ)) (fun _ => (1 : ℂ))
              (by omega) hord hν.2 (by omega) hB_divR hdrop hA2B2
          · rw [bilinear_swap A B x (fun a => (cGF a : ℂ)) (fun _ => (1 : ℂ)) g]
            have hA2B2 : (∑ _b ∈ Ioc B (2 * B), ‖(1 : ℂ)‖ ^ 2) * (∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2) ≤
                2 * (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 := by
              rw [h12]
              calc (B : ℝ) * ∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2
                  ≤ (B : ℝ) * ((A : ℝ) * (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hc2 (by positivity)
                _ ≤ (B : ℝ) * ((A : ℝ) * (L : ℝ) ^ 4) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL24 (by positivity)) (by positivity)
                _ ≤ 2 * (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 := by linarith [show (0 : ℝ) ≤ (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 by positivity]
            exact hTypeII_box_ordered ν μ (fun _ => (1 : ℂ)) (fun a => (cGF a : ℂ))
              hν.1 (by omega) (by omega) (by omega) hA_divR (by linarith) hA2B2
    have hsum_box : ‖∑ μ ∈ Icc (uL + 1) (2 * uL), ∑ ν ∈ Icc 1 L,
        ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (cGF a : ℂ) *
          ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (1 : ℂ) * g (a * b)‖ ≤ 100 * Tgt := by
      have hc1 : ((Icc (uL + 1) (2 * uL)).card : ℝ) ≤ (L : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (show 2 * uL + 1 - (uL + 1) ≤ L by omega)
      have hc2 : ((Icc 1 L).card : ℝ) = (L : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (show L + 1 - 1 = L by omega)
      calc _ ≤ ∑ μ ∈ Icc (uL + 1) (2 * uL), ∑ ν ∈ Icc 1 L, (100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) :=
            (norm_sum_le _ _).trans (sum_le_sum fun μ hμ => (norm_sum_le _ _).trans (sum_le_sum fun ν hν => hbox μ hμ ν hν))
        _ = ((Icc (uL + 1) (2 * uL)).card : ℝ) * ((Icc 1 L).card : ℝ) * (100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) := by
            simp_rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ (L : ℝ) * (L : ℝ) * (100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) := by
            rw [hc2]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (by positivity)) (by positivity)
        _ = 100 * Tgt := by simp only [Tgt]; ring
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ Tgt + 100 * Tgt := add_le_add hb1_le hsum_box
      _ ≤ 102 * Tgt := by linarith [show (0 : ℝ) ≤ Tgt by positivity]
  have hP5 : ‖∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b)‖ ≤ 100 * Tgt := by
    have hrewrite : ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b) =
        ∑ μ ∈ Icc (uL + 1) L, ∑ ν ∈ Icc (uL + 1) L,
          ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (apr a : ℂ) *
            ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b) := by
      have h1 : ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b) =
          ∑ a ∈ Ioc (2 ^ uL) (2 ^ L), (apr a : ℂ) * ∑ b ∈ (Ioc (2 ^ uL) (2 ^ L)).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b) := by
        rw [← sum_subset (Ioc_subset_Ioc_right hx_le)]
        · apply sum_congr rfl; intro a ha
          refine congrArg ((apr a : ℂ) * ·) (sum_congr ?_ (fun _ _ => rfl))
          ext b; simp only [mem_filter, mem_Ioc]
          have ha1 : 1 ≤ a := by have := (mem_Ioc.1 ha).1; omega
          constructor
          · rintro ⟨⟨hb1, hb2⟩, hmul⟩; exact ⟨⟨hb1, hb2.trans hx_le⟩, hmul⟩
          · rintro ⟨⟨hb1, _⟩, hmul⟩; exact ⟨⟨hb1, by nlinarith⟩, hmul⟩
        · intro a ha hnot; simp only [mem_Ioc] at ha hnot
          have hax : x < a := by omega
          have hemp : (Ioc (2 ^ uL) (2 ^ L)).filter (fun b => a * b ≤ x) = ∅ := by
            rw [filter_eq_empty_iff]; intro b hb; have : 1 ≤ b := by have := (mem_Ioc.1 hb).1; omega
            nlinarith
          rw [hemp]; simp
      rw [h1, sum_Ioc_dyadic uL L (by omega)]
      apply sum_congr rfl; intro μ _
      have hdyad_b : ∀ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)),
          (apr a : ℂ) * ∑ b ∈ (Ioc (2 ^ uL) (2 ^ L)).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b) =
            ∑ ν ∈ Icc (uL + 1) L, (apr a : ℂ) *
              ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b) := by
        intro a _
        rw [← mul_sum]
        refine congrArg ((apr a : ℂ) * ·) ?_
        simp_rw [sum_filter]
        exact sum_Ioc_dyadic uL L (by omega) (fun b => if a * b ≤ x then (Λ b : ℂ) * g (a * b) else 0)
      rw [sum_congr rfl hdyad_b, sum_comm]
    rw [hrewrite]
    have hbox : ∀ μ ∈ Icc (uL + 1) L, ∀ ν ∈ Icc (uL + 1) L,
        ‖∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (apr a : ℂ) *
          ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b)‖ ≤
          100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ) := by
      intro μ hμ ν hν
      simp only [mem_Icc] at hμ hν
      set A := 2 ^ (μ - 1)
      set B := 2 ^ (ν - 1)
      by_cases hhi : L + 2 ≤ μ + ν
      · have hemp : ∀ a ∈ Ioc A (2 * A), (Ioc B (2 * B)).filter (fun b => a * b ≤ x) = ∅ := by
          intro a ha; rw [filter_eq_empty_iff]; intro b hb
          have h1 : A < a := (mem_Ioc.1 ha).1
          have h2 : B < b := (mem_Ioc.1 hb).1
          have hAB : 2 ^ L ≤ A * B := by simp only [A, B, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          have : A * B < a * b := Nat.mul_lt_mul'' h1 h2
          omega
        have hz : ∑ a ∈ Ioc A (2 * A), (apr a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b) = 0 := by
          apply sum_eq_zero; intro a ha; rw [hemp a ha]; simp
        rw [hz, norm_zero]; positivity
      · push Not at hhi
        by_cases hdrop : (A : ℝ) * (B : ℝ) < (2 : ℝ) ^ L / (R : ℝ) ^ 2
        · have hsum_a : ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ≤ (A : ℝ) * (L : ℝ) ^ 3 := by
            calc _ ≤ ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 2 := sum_le_sum fun a _ => by
                  rw [Complex.norm_real]
                  exact (abs_apr_le_tauk2 U a).trans (show (tauk 2 a : ℝ) ≤ ((tauk 2 a : ℝ)) ^ 2 by exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) (tauk 2 a))
              _ ≤ (A : ℝ) * (L : ℝ) ^ 3 := sum_tau_sq_Ioc_le hL200 (by omega) hμ.2
          have hsum_b : ∀ a, ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), ‖(Λ b : ℂ) * g (a * b)‖ ≤ (B : ℝ) * (L : ℝ) := by
            intro a
            calc _ ≤ ∑ _b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (L : ℝ) := sum_le_sum fun b hb => by
                  have hb_le : b ≤ 2 ^ L := by
                    have h2B : 2 * B = 2 ^ ν := by simp only [B]; rw [← pow_succ', show ν - 1 + 1 = ν by omega]
                    exact (mem_Ioc.1 (mem_filter.1 hb).1).2.trans (h2B ▸ Nat.pow_le_pow_right (by norm_num) hν.2)
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                  exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hg1 (a * b))).trans (vonMangoldt_le_L hb_le)
              _ ≤ ((Ioc B (2 * B)).card : ℝ) * (L : ℝ) := by
                  rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset _ _)) hL_pos.le
              _ = (B : ℝ) * (L : ℝ) := by rw [Nat.card_Ioc, show 2 * B - B = B by omega]
          have h1 : ‖∑ a ∈ Ioc A (2 * A), (apr a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b)‖ ≤
              (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by
            calc _ ≤ ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), ‖(Λ b : ℂ) * g (a * b)‖ := by
                  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
                  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
              _ ≤ ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ * ((B : ℝ) * (L : ℝ)) :=
                  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hsum_b a) (norm_nonneg _)
              _ = (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖) * ((B : ℝ) * (L : ℝ)) := (sum_mul _ _ _).symm
              _ ≤ ((A : ℝ) * (L : ℝ) ^ 3) * ((B : ℝ) * (L : ℝ)) := mul_le_mul_of_nonneg_right hsum_a (by positivity)
              _ = (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by ring
          have hL_le_R : (L : ℝ) ≤ 2 * (R : ℝ) := by
            have hL5_le : (L : ℝ) ^ 5 ≤ Real.exp ((1 / 4) * (L : ℝ) ^ (κ / 2)) := by
              have hexp := Real.exp_pos ((1 / 4) * (L : ℝ) ^ (κ / 2))
              have hmul := mul_le_mul_of_nonneg_right hpoly_exp hexp.le
              rw [mul_assoc, ← Real.exp_add, show -(1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2) + (1 / 4) * (L : ℝ) ^ (κ / 2) = 0 by ring,
                  Real.exp_zero, mul_one, one_mul] at hmul
              exact hmul
            have hL_le_L5 : (L : ℝ) ≤ (L : ℝ) ^ 5 := by
              calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
                _ ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1' (by norm_num)
            have hexp_mono : Real.exp ((1 / 4) * (L : ℝ) ^ (κ / 2)) ≤ Real.exp ((L : ℝ) ^ (κ / 2)) :=
              Real.exp_le_exp.2 (by linarith [hLκ_ge1])
            linarith [hR_ge_half]
          have hR_div : (2 : ℝ) ^ L / (R : ℝ) ^ 2 * (L : ℝ) ^ 4 ≤ 100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ) := by
            have h1 : (L : ℝ) / (R : ℝ) ≤ 2 := (div_le_iff₀ hR_pos).2 hL_le_R
            calc (2 : ℝ) ^ L / (R : ℝ) ^ 2 * (L : ℝ) ^ 4
                = ((2 : ℝ) ^ L / (R : ℝ)) * ((L : ℝ) / (R : ℝ)) * (L : ℝ) ^ 3 := by ring
              _ ≤ ((2 : ℝ) ^ L / Real.sqrt (R : ℝ)) * 2 * (L : ℝ) ^ 3 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul hdivR_le_sqrt h1 (by positivity) (by positivity)) (by positivity)
              _ ≤ 100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ) := by
                  have : (0 : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ) := by positivity
                  linarith [show ((2 : ℝ) ^ L / Real.sqrt (R : ℝ)) * 2 * (L : ℝ) ^ 3 =
                    2 * ((2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) by ring,
                    show 100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ) =
                    100 * ((2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) by ring]
          exact h1.trans ((mul_le_mul_of_nonneg_right hdrop.le (by positivity)).trans hR_div)
        · push Not at hdrop
          have hbound_divR : ∀ k : ℕ, k ≤ L - uL → ((2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ L / (R : ℝ) := by
            intro k hk
            have h1 : ((2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((0.70 : ℝ) * L) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have h3 : (3 * k : ℕ) ≤ 2 * L + 6 := by omega
                have h4 : (3 : ℝ) * (k : ℝ) ≤ 2 * (L : ℝ) + 6 := by exact_mod_cast h3
                have hL200' : (200 : ℝ) ≤ L := by exact_mod_cast hL200
                linarith)
            rw [le_div_iff₀ hR_pos]
            calc ((2 ^ k : ℕ) : ℝ) * (R : ℝ) ≤ (2 : ℝ) ^ ((0.70 : ℝ) * L) * (2 : ℝ) ^ ((0.002 : ℝ) * L) :=
                  mul_le_mul h1 hR_le_pow hR_pos.le (by positivity)
              _ = (2 : ℝ) ^ ((0.702 : ℝ) * L) := by rw [← Real.rpow_add (by norm_num), show (0.70 : ℝ) * L + (0.002 : ℝ) * L = (0.702 : ℝ) * L by ring]
              _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
          have hA_divR : (A : ℝ) ≤ (2 : ℝ) ^ L / (R : ℝ) := hbound_divR (μ - 1) (by omega)
          have hB_divR : (B : ℝ) ≤ (2 : ℝ) ^ L / (R : ℝ) := hbound_divR (ν - 1) (by omega)
          have hapr2 : ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2 ≤ (A : ℝ) * (L : ℝ) ^ 3 := by
            calc _ ≤ ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 2 := sum_le_sum fun a _ => by
                  rw [Complex.norm_real]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_apr_le_tauk2 U a) 2
              _ ≤ (A : ℝ) * (L : ℝ) ^ 3 := sum_tau_sq_Ioc_le hL200 (by omega) hμ.2
          have hΛ2 : ∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2 ≤ 2 * (B : ℝ) * (L : ℝ) := by
            have heq : ∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2 = ∑ b ∈ Ioc B (2 * B), (Λ b : ℝ) ^ 2 :=
              sum_congr rfl fun b _ => by rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            rw [heq]; exact sum_vonMangoldt_sq_Ioc_le (by omega) hν.2 hL200
          by_cases hord : μ ≤ ν
          · have hA2B2 : (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2) * (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2) ≤
                2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by
              calc _ ≤ ((A : ℝ) * (L : ℝ) ^ 3) * (2 * (B : ℝ) * (L : ℝ)) :=
                    mul_le_mul hapr2 hΛ2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
                _ = 2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by ring
            exact hTypeII_box_ordered μ ν (fun a => (apr a : ℂ)) (fun b => (Λ b : ℂ))
              (by omega) hord hν.2 (by omega) hB_divR hdrop hA2B2
          · rw [bilinear_swap A B x (fun a => (apr a : ℂ)) (fun b => (Λ b : ℂ)) g]
            have hA2B2 : (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2) * (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2) ≤
                2 * (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 := by
              calc _ ≤ (2 * (B : ℝ) * (L : ℝ)) * ((A : ℝ) * (L : ℝ) ^ 3) :=
                    mul_le_mul hΛ2 hapr2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
                _ = 2 * (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 := by ring
            exact hTypeII_box_ordered ν μ (fun b => (Λ b : ℂ)) (fun a => (apr a : ℂ))
              (by omega) (by omega) hμ.2 (by omega) hA_divR (by linarith) hA2B2
    have hc : ((Icc (uL + 1) L).card : ℝ) ≤ (L : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show L + 1 - (uL + 1) ≤ L by omega)
    calc ‖∑ μ ∈ Icc (uL + 1) L, ∑ ν ∈ Icc (uL + 1) L, _‖
        ≤ ∑ μ ∈ Icc (uL + 1) L, ∑ ν ∈ Icc (uL + 1) L, (100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) :=
          (norm_sum_le _ _).trans (sum_le_sum fun μ hμ => (norm_sum_le _ _).trans (sum_le_sum fun ν hν => hbox μ hμ ν hν))
      _ = ((Icc (uL + 1) L).card : ℝ) * ((Icc (uL + 1) L).card : ℝ) * (100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) := by
          simp_rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ (L : ℝ) * (L : ℝ) * (100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hc hc (by positivity) (by positivity)) (by positivity)
      _ = 100 * Tgt := by simp only [Tgt]; ring
  rw [hHbot_eq, hVsplit]
  set T1 := ∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m
  set T2 := ∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) * ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * g (a * b)
  set T3 := ∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), g (a * b)
  set T4 := ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), g (a * b)
  set T5 := ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b)
  have htri : ‖T1 + T2 - T3 - T4 + T5‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ + ‖T4‖ + ‖T5‖ := by
    calc ‖T1 + T2 - T3 - T4 + T5‖
        ≤ ‖T1 + T2 - T3 - T4‖ + ‖T5‖ := norm_add_le _ _
      _ ≤ (‖T1 + T2 - T3‖ + ‖T4‖) + ‖T5‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖T1 + T2‖ + ‖T3‖) + ‖T4‖) + ‖T5‖ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ (((‖T1‖ + ‖T2‖) + ‖T3‖) + ‖T4‖) + ‖T5‖ := add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
      _ = _ := by ring
  have hcomb : ‖T1 + T2 - T3 - T4 + T5‖ ≤ 10000 * Tgt := by
    have hTgt_nn : 0 ≤ Tgt := by positivity
    linarith [htri, hP1, hP2, hP3, hP4, hP5]
  have hsqrtR_ge : (1 / 2 : ℝ) * Real.exp ((1 / 2) * (L : ℝ) ^ (κ / 2)) ≤ Real.sqrt (R : ℝ) := by
    have h1 : ((1 / 2 : ℝ) * Real.exp ((1 / 2) * (L : ℝ) ^ (κ / 2))) ^ 2 ≤ (R : ℝ) := by
      have hsq : ((1 / 2 : ℝ) * Real.exp ((1 / 2) * (L : ℝ) ^ (κ / 2))) ^ 2 =
          (1 / 4 : ℝ) * Real.exp ((L : ℝ) ^ (κ / 2)) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      rw [hsq]; linarith [hR_ge_half, Real.exp_pos ((L : ℝ) ^ (κ / 2))]
    calc (1 / 2 : ℝ) * Real.exp ((1 / 2) * (L : ℝ) ^ (κ / 2))
        = Real.sqrt (((1 / 2 : ℝ) * Real.exp ((1 / 2) * (L : ℝ) ^ (κ / 2))) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (R : ℝ) := Real.sqrt_le_sqrt h1
  have hTgt_le : Tgt ≤ 4 * (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) := by
    have h1 : (2 : ℝ) ^ L / Real.sqrt (R : ℝ) ≤ 4 * (n : ℝ) * Real.exp (-(1 / 2) * (L : ℝ) ^ (κ / 2)) := by
      calc (2 : ℝ) ^ L / Real.sqrt (R : ℝ)
          ≤ (2 * (n : ℝ)) / ((1 / 2 : ℝ) * Real.exp ((1 / 2) * (L : ℝ) ^ (κ / 2))) :=
            div_le_div₀ (by positivity) h2L_le_2n (by positivity) hsqrtR_ge
        _ = 4 * (n : ℝ) * (Real.exp ((1 / 2) * (L : ℝ) ^ (κ / 2)))⁻¹ := by field_simp; ring
        _ = 4 * (n : ℝ) * Real.exp (-(1 / 2) * (L : ℝ) ^ (κ / 2)) := by
            rw [← Real.exp_neg]; congr 2; ring
    calc Tgt = ((2 : ℝ) ^ L / Real.sqrt (R : ℝ)) * (L : ℝ) ^ 5 := by simp only [Tgt]; ring
      _ ≤ (4 * (n : ℝ) * Real.exp (-(1 / 2) * (L : ℝ) ^ (κ / 2))) * (L : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 4 * (n : ℝ) * ((L : ℝ) ^ 5 * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2))) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) := by
          have : Real.exp (-(1 / 2) * (L : ℝ) ^ (κ / 2)) =
              Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]; ring
      _ ≤ 4 * (n : ℝ) * 1 * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly_exp (by positivity)) (Real.exp_pos _).le
      _ = 4 * (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) := by ring
  calc ‖T1 + T2 - T3 - T4 + T5‖
      ≤ 10000 * Tgt := hcomb
    _ ≤ 10000 * (4 * (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2))) := mul_le_mul_of_nonneg_left hTgt_le (by norm_num)
    _ ≤ 100000 * (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) := by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) by positivity]

set_option maxHeartbeats 1600000 in
private theorem hbotRegime2_explicit {L n t : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L)
    (hyp : HbotHyp (1 / 20) L n t) (ϑ : ℝ) (b : ℤ) (r : ℕ)
    (hd : DirData L t ϑ b r) (hMaj : Major (1 / 20) L t ϑ b r) :
    ‖HbotSum n t ϑ‖ ≤ 1000 * (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ ((1 / 20 : ℝ) / 2)) := by
  set κ : ℝ := 1 / 20
  obtain ⟨hn, ht1, ht2, hTj⟩ := hyp
  obtain ⟨hR_pow, hR_half, hA1, hA2, hA3, hLκ60⟩ := regime2_asymp_bound_explicit hlogL
  have hL20 : 2 ^ 20 ≤ L := L_ge_2pow20 hlogL
  have hL200 : 200 ≤ L := le_trans (by norm_num) hL20
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have ht_pos : 1 ≤ t := by
    have : (1 : ℝ) ≤ (t : ℝ) := by
      have hL200' : (200 : ℝ) ≤ L := by exact_mod_cast hL200
      linarith
    exact_mod_cast this
  have htL : t ≤ L := by
    have : (t : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hn_ge2 : 2 ≤ n := le_trans (by norm_num : 2 ≤ 2 ^ (200 - 1))
    (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn.1)
  have h2L_le_2n : (2 : ℝ) ^ L ≤ 2 * (n : ℝ) := by
    have h1 : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have h2 : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by rw [← pow_succ', show L - 1 + 1 = L by omega]
    linarith
  set R := Rk κ L
  have hR1 : 1 ≤ R := by
    have hexp2 : (2 : ℝ) ≤ Real.exp ((L : ℝ) ^ (κ / 2)) := by
      have h1 : (1 : ℝ) ≤ (L : ℝ) ^ (κ / 2) := Real.one_le_rpow hL1' (by positivity)
      linarith [Real.add_one_le_exp ((L : ℝ) ^ (κ / 2))]
    have : (1 : ℝ) ≤ (R : ℝ) := by linarith
    exact_mod_cast this
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR1
  obtain ⟨a, r_odd, c₁, c₂, hrodd1, hrodd_le, h2a_le, hrodd_odd, hr_eq, hfrac_eq, hc₁_odd⟩ :=
    crt_split ht_pos hd.1 hd.2.2.1
  set e := t + a
  have hte : t ≤ e := Nat.le_add_right t a
  have he1 : 1 ≤ e := le_trans ht_pos hte
  have hr_le_R : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hMaj.1
  have hrodd_le_R : (r_odd : ℝ) ≤ (R : ℝ) := (by exact_mod_cast hrodd_le : (r_odd : ℝ) ≤ r).trans hr_le_R
  have h2a_le_R : (2 : ℝ) ^ a ≤ (R : ℝ) := (by exact_mod_cast h2a_le : (2 : ℝ) ^ a ≤ r).trans hr_le_R
  have ha_le : (a : ℝ) ≤ (0.002 : ℝ) * L := by
    have h1 : (2 : ℝ) ^ (a : ℝ) ≤ (2 : ℝ) ^ ((0.002 : ℝ) * L) := by
      rw [Real.rpow_natCast]; exact h2a_le_R.trans hR_pow
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h1
  have he_le_036 : (e : ℝ) ≤ (0.36 : ℝ) * L := by
    have : (e : ℝ) = (t : ℝ) + (a : ℝ) := by exact_mod_cast rfl
    linarith
  have he2t : e ≤ 2 * t := by
    have : (e : ℝ) ≤ 2 * (t : ℝ) := by linarith
    exact_mod_cast this
  have heL : e ≤ L := by
    have : (e : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  set K₀ := ⌊(L : ℝ) ^ κ / 20⌋₊
  have hK0_3 : 3 ≤ K₀ := by
    rw [Nat.le_floor_iff (by positivity)]; linarith
  have hK0_le : (K₀ : ℝ) ≤ (L : ℝ) ^ κ / 20 := Nat.floor_le (by positivity)
  have hK0_ge : (L : ℝ) ^ κ / 20 - 1 < (K₀ : ℝ) := Nat.sub_one_lt_floor _
  have hK0_t : K₀ ≤ t := by
    have hLκ_le_L : (L : ℝ) ^ κ ≤ (L : ℝ) := by
      calc (L : ℝ) ^ κ ≤ (L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1' (by norm_num [κ])
        _ = (L : ℝ) := Real.rpow_one _
    have : (K₀ : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  set β : ℝ := ϑ - (b : ℝ) / ((2 : ℝ) ^ t * (r : ℝ))
  have hβ_le : |β| ≤ (R : ℝ) / (2 : ℝ) ^ L := by
    have h1 := hMaj.2
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have hβ_eq : |β| = |ϑ * (2 : ℝ) ^ t - (b : ℝ) / (r : ℝ)| / (2 : ℝ) ^ t := by
      rw [eq_div_iff h2t_pos.ne']
      calc |β| * (2 : ℝ) ^ t = |β| * |(2 : ℝ) ^ t| := by rw [abs_of_pos h2t_pos]
        _ = |β * (2 : ℝ) ^ t| := (abs_mul _ _).symm
        _ = |ϑ * (2 : ℝ) ^ t - (b : ℝ) / (r : ℝ)| := by congr 1; simp only [β]; field_simp
    rw [hβ_eq, div_le_iff₀ h2t_pos]
    calc |ϑ * 2 ^ t - (b : ℝ) / r|
        ≤ (R : ℝ) / ((r : ℝ) * ((2 : ℝ) ^ L / (2 : ℝ) ^ t)) := h1
      _ ≤ (R : ℝ) / (1 * ((2 : ℝ) ^ L / (2 : ℝ) ^ t)) := by
          apply div_le_div_of_nonneg_left hR_pos.le (by positivity)
          have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hd.1
          exact mul_le_mul_of_nonneg_right hr1R (by positivity)
      _ = (R : ℝ) / (2 : ℝ) ^ L * (2 : ℝ) ^ t := by field_simp
  set x := n - 1
  have hx_le : x ≤ 2 ^ L := by have := hn.2; omega
  set F : ℕ → ℂ := fun w => ((Hbot n t w : ℤ) : ℂ) * eC ((c₁ : ℝ) * w / 2 ^ e)
  set g : ℕ → ℂ := fun m => if Odd m then F m * eC ((c₂ : ℝ) * m / r_odd) else 0
  have hHbot_eq : HbotSum n t ϑ = ∑ m ∈ Icc 1 x, ((Λ m : ℂ) * g m) * eC (β * m) := by
    unfold HbotSum
    have hIco : Ico 1 n = Icc 1 x := by ext m; simp only [mem_Ico, mem_Icc]; omega
    rw [hIco, sum_filter]
    apply sum_congr rfl; intro m _
    simp only [g, F]
    split_ifs
    · have hϑ : ϑ * (m : ℝ) = (c₁ : ℝ) * m / 2 ^ e + (c₂ : ℝ) * m / r_odd + β * m := by
        have : ϑ = (c₁ : ℝ) / 2 ^ e + (c₂ : ℝ) / r_odd + β := by simp only [β]; linarith [hfrac_eq]
        rw [this]; ring
      have he_eq : D8Interfaces.e (ϑ * m) = eC ((c₁ : ℝ) * m / 2 ^ e) * eC ((c₂ : ℝ) * m / r_odd) * eC (β * m) := by
        change eC (ϑ * m) = _
        rw [hϑ, eC_add, eC_add]
      rw [he_eq]; ring
    · ring
  set M_u : ℝ := 500 * (2 : ℝ) ^ L * (L : ℝ) ^ 7 *
    ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) + 1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L))
  have hMu_nn : 0 ≤ M_u := by positivity
  have h34_exp : (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3) ≤ 2 * Real.exp (-0.04 * (L : ℝ) ^ κ) := by
    have hTj_ge : (L : ℝ) ^ κ / 6 - 1 ≤ ((Tj n L 0 ((t : ℝ) - 1) / 3 : ℕ) : ℝ) := by
      have hdiv := Nat.div_add_mod (Tj n L 0 ((t : ℝ) - 1)) 3
      have hmod : Tj n L 0 ((t : ℝ) - 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have h1 : (3 : ℝ) * ((Tj n L 0 ((t : ℝ) - 1) / 3 : ℕ) : ℝ) + ((Tj n L 0 ((t : ℝ) - 1) % 3 : ℕ) : ℝ) =
          (Tj n L 0 ((t : ℝ) - 1) : ℝ) := by exact_mod_cast hdiv
      have h2 : ((Tj n L 0 ((t : ℝ) - 1) % 3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show _ ≤ 2 by omega)
      linarith
    have h34_le : (3 / 4 : ℝ) ≤ Real.exp (-0.25 : ℝ) := by
      linarith [Real.add_one_le_exp (-0.25 : ℝ)]
    calc (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3)
        = (3 / 4 : ℝ) ^ (((Tj n L 0 ((t : ℝ) - 1) / 3 : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
      _ ≤ (3 / 4 : ℝ) ^ ((L : ℝ) ^ κ / 6 - 1) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hTj_ge
      _ = (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ ((L : ℝ) ^ κ / 6) := by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_one]; ring
      _ ≤ 2 * (Real.exp (-0.25 : ℝ)) ^ ((L : ℝ) ^ κ / 6) := by gcongr; norm_num
      _ = 2 * Real.exp (-0.25 * ((L : ℝ) ^ κ / 6)) := by rw [← Real.exp_mul]
      _ ≤ 2 * Real.exp (-0.04 * (L : ℝ) ^ κ) := by
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hLκ60])) (by norm_num)
  have hSu_bound : ∀ u ∈ Icc 1 x, ‖∑ m ∈ Icc 1 u, (Λ m : ℂ) * g m‖ ≤ M_u := by
    intro u hu
    have hu_le_2L : u ≤ 2 ^ L := le_trans (mem_Icc.1 hu).2 hx_le
    have hg1 : ∀ m, ‖g m‖ ≤ 1 := by
      intro m; simp only [g, F]; split_ifs
      · rw [norm_mul, norm_mul, D8RowResidual2.norm_Hbot, norm_eC, norm_eC]; norm_num
      · simp
    by_cases hu_small : u < 2 ^ (9 * L / 10)
    · have htriv : ‖∑ m ∈ Icc 1 u, (Λ m : ℂ) * g m‖ ≤ (u : ℝ) * (L : ℝ) := by
        calc _ ≤ ∑ m ∈ Icc 1 u, ‖(Λ m : ℂ) * g m‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Icc 1 u, Λ m := sum_le_sum fun m _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hg1 m)
          _ ≤ (u : ℝ) * (L : ℝ) := sum_Icc_vonMangoldt_le hu_le_2L
      have huR : (u : ℝ) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
        have h1 : (u : ℝ) ≤ (2 : ℝ) ^ (9 * L / 10) := by exact_mod_cast hu_small.le
        have h2 : ((9 * L / 10 : ℕ) : ℝ) ≤ (0.98 : ℝ) * L := by
          have h3 : 10 * (9 * L / 10) ≤ 9 * L := Nat.mul_div_le (9 * L) 10
          have h4 : (10 : ℝ) * ((9 * L / 10 : ℕ) : ℝ) ≤ 9 * (L : ℝ) := by exact_mod_cast h3
          linarith
        calc (u : ℝ) ≤ (2 : ℝ) ^ ((9 * L / 10 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; exact h1
          _ ≤ (2 : ℝ) ^ ((0.98 : ℝ) * L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
          _ = (2 : ℝ) ^ (L : ℝ) * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          _ = (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by rw [Real.rpow_natCast]
      have hL_le_L7 : (L : ℝ) ≤ (L : ℝ) ^ 7 := by
        calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (L : ℝ) ^ 7 := pow_le_pow_right₀ hL1' (by norm_num)
      have h1_le_R6 : (1 : ℝ) ≤ (R : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hR1)
      have hterm : (u : ℝ) * (L : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 7 * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
        calc (u : ℝ) * (L : ℝ)
            ≤ ((2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) * (L : ℝ) ^ 7 :=
              mul_le_mul huR hL_le_L7 hL_pos.le (by positivity)
          _ = (2 : ℝ) ^ L * (L : ℝ) ^ 7 * (1 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by ring
          _ ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 7 * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by gcongr
      refine htriv.trans (hterm.trans ?_)
      simp only [M_u]
      have hnn1 : 0 ≤ (R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) := by positivity
      have hnn2 : 0 ≤ 1 / (R : ℝ) ^ 4 := by positivity
      have hnn3 : 0 ≤ (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by positivity
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 7 by positivity]
    push Not at hu_small
    set uL := L / 4
    set U := 2 ^ uL
    have hU1 : 1 ≤ U := Nat.one_le_pow _ _ (by norm_num)
    have hUu : U ≤ u := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hu_small
    have hU2_le_2L : U ^ 2 ≤ 2 ^ L := by
      have : U ^ 2 = 2 ^ (2 * uL) := by simp only [U, ← pow_mul, mul_comm]
      rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hVsplit := vaughan_split_Icc hU1 hUu g
    set F_v : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then Λ m else 0, by simp⟩
    set G_v : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then (ArithmeticFunction.moebius m : ℝ) else 0, by simp⟩
    set cGF : ℕ → ℝ := fun a => (G_v * F_v) a
    set apr : ℕ → ℝ := fun a => (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G_v) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) a
    have htail_bd : (2 : ℝ) ^ e * (r_odd : ℝ) * ((U ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
      have hU2R : ((U ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((0.5 : ℝ) * L) := by
        have : U ^ 2 = 2 ^ (2 * uL) := by simp only [U, ← pow_mul, mul_comm]
        rw [this, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h1 : 2 * uL * 2 ≤ L := by omega
        have h2 : ((2 * uL : ℕ) : ℝ) * 2 ≤ (L : ℝ) := by exact_mod_cast h1
        push_cast at h2 ⊢; linarith
      calc (2 : ℝ) ^ e * (r_odd : ℝ) * ((U ^ 2 : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ ((0.36 : ℝ) * L) * (2 : ℝ) ^ ((0.002 : ℝ) * L) * (2 : ℝ) ^ ((0.5 : ℝ) * L) := by
            gcongr
            · rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he_le_036
            · exact hrodd_le_R.trans hR_pow
        _ = (2 : ℝ) ^ ((0.862 : ℝ) * L) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ ((0.98 : ℝ) * L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
            rw [← Real.rpow_natCast 2 L, ← Real.rpow_add (by norm_num)]; congr 1; ring
    have hTypeI_inner : ∀ d K : ℕ, ‖∑ k ∈ Icc 1 K, g (d * k)‖ ≤
        (K : ℝ) * (2 * Real.exp (-0.04 * (L : ℝ) ^ κ)) + (2 : ℝ) ^ e * (r_odd : ℝ) := by
      intro d K
      by_cases hd : Odd d
      · have hfilt : ∑ k ∈ Icc 1 K, g (d * k) =
            ∑ k ∈ (Icc 1 K).filter Odd,
              (((Hbot n t (d * k) : ℤ) : ℂ) * eC ((c₁ : ℝ) * ((d * k : ℕ) : ℝ) / 2 ^ e)) *
                eC ((c₂ : ℝ) * ((d * k : ℕ) : ℝ) / r_odd) := by
          rw [sum_filter]; apply sum_congr rfl; intro k _
          simp only [g, F]; by_cases hk : Odd k
          · rw [if_pos (hd.mul hk), if_pos hk]
          · rw [if_neg (fun h => hk (Nat.odd_mul.1 h).2), if_neg hk]
        rw [hfilt]
        refine (typeI_major_bound ht_pos htL hte hrodd1 hrodd_odd hc₁_odd hd).trans ?_
        gcongr
        split_ifs
        · positivity
        · exact h34_exp
      · have hz : ∀ k ∈ Icc 1 K, g (d * k) = 0 := fun k _ => by
          simp only [g]; rw [if_neg (fun h => hd (Nat.odd_mul.1 h).1)]
        rw [sum_eq_zero hz, norm_zero]; positivity
    have hP1 : ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m‖ ≤
        (2 : ℝ) ^ L * (L : ℝ) ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
      have h1 : ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m‖ ≤ (U : ℝ) * (L : ℝ) := by
        calc _ ≤ ∑ m ∈ Icc 1 U, Λ m := (norm_sum_le _ _).trans (sum_le_sum fun m _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hg1 m))
          _ ≤ (U : ℝ) * (L : ℝ) := sum_Icc_vonMangoldt_le (hUu.trans hu_le_2L)
      have hU_le : (U : ℝ) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
        have h1' : (U : ℝ) ≤ ((U ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow (by norm_num) U
        have h2' : (1 : ℝ) ≤ (2 : ℝ) ^ e * (r_odd : ℝ) := by
          have : 1 ≤ 2 ^ e * r_odd := Nat.mul_pos (by positivity) hrodd1
          exact_mod_cast this
        nlinarith [htail_bd]
      have hL_le : (L : ℝ) ≤ (L : ℝ) ^ 7 := by
        calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (L : ℝ) ^ 7 := pow_le_pow_right₀ hL1' (by norm_num)
      calc _ ≤ (U : ℝ) * (L : ℝ) := h1
        _ ≤ ((2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) * (L : ℝ) ^ 7 :=
            mul_le_mul hU_le hL_le hL_pos.le (by positivity)
        _ = _ := by ring
    have hP2 : ‖∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℝ) : ℂ) *
          ∑ k ∈ Icc 1 (u / d), (Real.log (k : ℝ) : ℂ) * g (d * k)‖ ≤
        10 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
      have hper : ∀ d ∈ Icc 1 U,
          ‖((ArithmeticFunction.moebius d : ℝ) : ℂ) * ∑ k ∈ Icc 1 (u / d), (Real.log (k : ℝ) : ℂ) * g (d * k)‖ ≤
          2 * (L : ℝ) * (((u : ℝ) / (d : ℝ)) * (2 * Real.exp (-0.04 * (L : ℝ) ^ κ)) + (2 : ℝ) ^ e * (r_odd : ℝ)) := by
        intro d hd_mem
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine (mul_le_of_le_one_left (norm_nonneg _) (abs_moebius_le_one d)).trans ?_
        have hM_nn : 0 ≤ ((u : ℝ) / (d : ℝ)) * (2 * Real.exp (-0.04 * (L : ℝ) ^ κ)) + (2 : ℝ) ^ e * (r_odd : ℝ) := by positivity
        have hlog_le : Real.log ((max (u / d) 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
          have h1 : max (u / d) 1 ≤ 2 ^ L := max_le ((Nat.div_le_self u d).trans hu_le_2L) (Nat.one_le_pow _ _ (by norm_num))
          have h2 : Real.log ((max (u / d) 1 : ℕ) : ℝ) ≤ Real.log ((2 ^ L : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast (show 0 < max (u / d) 1 by omega)) (by exact_mod_cast h1)
          have h3 : Real.log ((2 ^ L : ℕ) : ℝ) = (L : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          have hlog2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.le).trans (by norm_num)
          nlinarith
        refine (partial_summation_log (u / d) (fun k => g (d * k)) hM_nn (fun v hv => ?_)).trans ?_
        · refine (hTypeI_inner d v).trans ?_
          have hv_le : (v : ℝ) ≤ (u : ℝ) / (d : ℝ) := by
            have h1 : v ≤ u / d := (mem_Icc.1 hv).2
            have hd_pos : 0 < d := (mem_Icc.1 hd_mem).1
            rw [le_div_iff₀ (by exact_mod_cast hd_pos)]
            exact_mod_cast (Nat.le_div_iff_mul_le hd_pos).1 h1
          gcongr
        · gcongr
      have hharm : ∑ d ∈ Icc 1 U, (1 / (d : ℝ)) ≤ (L : ℝ) := by
        refine (harmonic_sum_Icc_le U).trans ?_
        rw [max_eq_left hU1]
        have h1 : Real.log (U : ℝ) ≤ (L : ℝ) * Real.log 2 := by
          have : U ≤ 2 ^ L := hUu.trans hu_le_2L
          calc Real.log (U : ℝ) ≤ Real.log ((2 ^ L : ℕ) : ℝ) := Real.log_le_log (by exact_mod_cast hU1) (by exact_mod_cast this)
            _ = (L : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        have hlog2 : Real.log 2 ≤ 0.7 := (Real.log_two_lt_d9.le).trans (by norm_num)
        have h2 : (L : ℝ) * Real.log 2 ≤ (L : ℝ) * 0.7 := mul_le_mul_of_nonneg_left hlog2 hL_pos.le
        have hL200' : (200 : ℝ) ≤ L := by exact_mod_cast hL200
        linarith only [h1, h2, hL200']
      calc ‖∑ d ∈ Icc 1 U, _‖
          ≤ ∑ d ∈ Icc 1 U, (2 * (L : ℝ) * (((u : ℝ) / (d : ℝ)) * (2 * Real.exp (-0.04 * (L : ℝ) ^ κ)) + (2 : ℝ) ^ e * (r_odd : ℝ))) :=
            (norm_sum_le _ _).trans (sum_le_sum hper)
        _ = 4 * (L : ℝ) * (u : ℝ) * Real.exp (-0.04 * (L : ℝ) ^ κ) * (∑ d ∈ Icc 1 U, (1 / (d : ℝ))) +
            2 * (L : ℝ) * ((U : ℝ) * ((2 : ℝ) ^ e * (r_odd : ℝ))) := by
            have hUsum : (U : ℝ) * ((2 : ℝ) ^ e * (r_odd : ℝ)) = ∑ _d ∈ Icc 1 U, ((2 : ℝ) ^ e * (r_odd : ℝ)) := by
              rw [sum_const, Nat.card_Icc]; simp
            rw [hUsum, mul_sum, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro d _; ring
        _ ≤ 4 * (L : ℝ) * (2 : ℝ) ^ L * Real.exp (-0.004 * (L : ℝ) ^ κ) * (L : ℝ) +
            2 * (L : ℝ) * ((2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
            have huR : (u : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hu_le_2L
            have hexp_le : Real.exp (-0.04 * (L : ℝ) ^ κ) ≤ Real.exp (-0.004 * (L : ℝ) ^ κ) :=
              Real.exp_le_exp.2 (by linarith)
            have hU_tail : (U : ℝ) * ((2 : ℝ) ^ e * (r_odd : ℝ)) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
              have hU_U2 : (U : ℝ) ≤ ((U ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow (by norm_num) U
              calc (U : ℝ) * ((2 : ℝ) ^ e * (r_odd : ℝ))
                  ≤ ((U ^ 2 : ℕ) : ℝ) * ((2 : ℝ) ^ e * (r_odd : ℝ)) := mul_le_mul_of_nonneg_right hU_U2 (by positivity)
                _ = (2 : ℝ) ^ e * (r_odd : ℝ) * ((U ^ 2 : ℕ) : ℝ) := by ring
                _ ≤ _ := htail_bd
            gcongr
        _ ≤ 10 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
            have hL1 : (L : ℝ) ≤ (L : ℝ) ^ 3 := by
              calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
                _ ≤ (L : ℝ) ^ 3 := pow_le_pow_right₀ hL1' (by norm_num)
            have hL2 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 3 := pow_le_pow_right₀ hL1' (by norm_num)
            nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L * Real.exp (-0.004 * (L : ℝ) ^ κ) by positivity,
                       show (0 : ℝ) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) by positivity]
    have hP34 : ‖∑ d ∈ Icc 1 U, (cGF d : ℂ) * ∑ k ∈ Icc 1 (u / d), g (d * k)‖ +
        ‖∑ d ∈ Ioc U (U ^ 2), (cGF d : ℂ) * ∑ k ∈ Icc 1 (u / d), g (d * k)‖ ≤
        10 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
      have hsub_bd : ∀ S : Finset ℕ, S ⊆ Icc 1 (U ^ 2) →
          ‖∑ d ∈ S, (cGF d : ℂ) * ∑ k ∈ Icc 1 (u / d), g (d * k)‖ ≤
          5 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
        intro S hS
        have hharm2 : ∑ d ∈ Icc 1 (U ^ 2), (1 / (d : ℝ)) ≤ (L : ℝ) := by
          refine (harmonic_sum_Icc_le (U ^ 2)).trans ?_
          rw [max_eq_left (Nat.one_le_pow 2 U hU1)]
          have h1 : Real.log ((U ^ 2 : ℕ) : ℝ) ≤ (L : ℝ) * Real.log 2 := by
            calc Real.log ((U ^ 2 : ℕ) : ℝ) ≤ Real.log ((2 ^ L : ℕ) : ℝ) :=
                  Real.log_le_log (by exact_mod_cast (show 0 < U ^ 2 by positivity)) (by exact_mod_cast hU2_le_2L)
              _ = (L : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          have hlog2 : Real.log 2 ≤ 0.7 := (Real.log_two_lt_d9.le).trans (by norm_num)
          have h2 : (L : ℝ) * Real.log 2 ≤ (L : ℝ) * 0.7 := mul_le_mul_of_nonneg_left hlog2 hL_pos.le
          have hL200' : (200 : ℝ) ≤ L := by exact_mod_cast hL200
          linarith only [h1, h2, hL200']
        calc ‖∑ d ∈ S, (cGF d : ℂ) * ∑ k ∈ Icc 1 (u / d), g (d * k)‖
            ≤ ∑ d ∈ S, (L : ℝ) * (((u : ℝ) / (d : ℝ)) * (2 * Real.exp (-0.04 * (L : ℝ) ^ κ)) + (2 : ℝ) ^ e * (r_odd : ℝ)) := by
              refine (norm_sum_le _ _).trans (sum_le_sum fun d hdS => ?_)
              have hd1 : 1 ≤ d := (mem_Icc.1 (hS hdS)).1
              have hd_le : d ≤ 2 ^ L := (mem_Icc.1 (hS hdS)).2.trans hU2_le_2L
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hc : |cGF d| ≤ (L : ℝ) := abs_cGF_le_L hd_le
              have hi : ‖∑ k ∈ Icc 1 (u / d), g (d * k)‖ ≤
                  ((u : ℝ) / (d : ℝ)) * (2 * Real.exp (-0.04 * (L : ℝ) ^ κ)) + (2 : ℝ) ^ e * (r_odd : ℝ) := by
                refine (hTypeI_inner d (u / d)).trans ?_
                have hdiv_le : ((u / d : ℕ) : ℝ) ≤ (u : ℝ) / (d : ℝ) := by
                  rw [le_div_iff₀ (by exact_mod_cast (show 0 < d by omega))]
                  exact_mod_cast Nat.div_mul_le_self u d
                gcongr
              exact mul_le_mul hc hi (norm_nonneg _) hL_pos.le
          _ ≤ ∑ d ∈ Icc 1 (U ^ 2), (L : ℝ) * (((u : ℝ) / (d : ℝ)) * (2 * Real.exp (-0.04 * (L : ℝ) ^ κ)) + (2 : ℝ) ^ e * (r_odd : ℝ)) :=
              sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
          _ = 2 * (L : ℝ) * (u : ℝ) * Real.exp (-0.04 * (L : ℝ) ^ κ) * (∑ d ∈ Icc 1 (U ^ 2), (1 / (d : ℝ))) +
              (L : ℝ) * ((2 : ℝ) ^ e * (r_odd : ℝ) * ((U ^ 2 : ℕ) : ℝ)) := by
              have hcard : ((Icc 1 (U ^ 2)).card : ℝ) = ((U ^ 2 : ℕ) : ℝ) := by
                rw [Nat.card_Icc]; simp
              calc _ = ∑ d ∈ Icc 1 (U ^ 2), (2 * (L : ℝ) * (u : ℝ) * Real.exp (-0.04 * (L : ℝ) ^ κ) * (1 / (d : ℝ))) +
                       ∑ _d ∈ Icc 1 (U ^ 2), ((L : ℝ) * ((2 : ℝ) ^ e * (r_odd : ℝ))) := by
                      rw [← sum_add_distrib]; apply sum_congr rfl; intro d _; ring
                _ = _ := by rw [← mul_sum, sum_const, nsmul_eq_mul, hcard]; ring
          _ ≤ 2 * (L : ℝ) * (2 : ℝ) ^ L * Real.exp (-0.004 * (L : ℝ) ^ κ) * (L : ℝ) +
              (L : ℝ) * ((2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
              have huR : (u : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hu_le_2L
              have hexp_le : Real.exp (-0.04 * (L : ℝ) ^ κ) ≤ Real.exp (-0.004 * (L : ℝ) ^ κ) :=
                Real.exp_le_exp.2 (by linarith)
              gcongr
          _ ≤ 5 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
              have hL1 : (L : ℝ) ≤ (L : ℝ) ^ 3 := by
                calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
                  _ ≤ (L : ℝ) ^ 3 := pow_le_pow_right₀ hL1' (by norm_num)
              have hL2 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 3 := pow_le_pow_right₀ hL1' (by norm_num)
              nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L * Real.exp (-0.004 * (L : ℝ) ^ κ) by positivity,
                         show (0 : ℝ) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) by positivity]
      have h3 := hsub_bd (Icc 1 U) (fun d hd => mem_Icc.2 ⟨(mem_Icc.1 hd).1, (mem_Icc.1 hd).2.trans (Nat.le_self_pow (by norm_num) U)⟩)
      have h4 := hsub_bd (Ioc U (U ^ 2)) (fun d hd => mem_Icc.2 ⟨by have := (mem_Ioc.1 hd).1; omega, (mem_Ioc.1 hd).2⟩)
      linarith
    have hP5 : ‖∑ a ∈ Ioc U u, (apr a : ℂ) *
          ∑ b ∈ (Ioc U u).filter (fun b => a * b ≤ u), (Λ b : ℂ) * g (a * b)‖ ≤
        400 * (2 : ℝ) ^ L * (L : ℝ) ^ 7 *
          ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) + 1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
      have huL_le_L : uL ≤ L := by omega
      have hsplit_ab : ∑ a ∈ Ioc U u, (apr a : ℂ) *
            ∑ b ∈ (Ioc U u).filter (fun b => a * b ≤ u), (Λ b : ℂ) * g (a * b) =
          ∑ μ ∈ Icc (uL + 1) L, ∑ ν ∈ Icc (uL + 1) L,
            ∑ a ∈ (Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1))).filter Odd,
              ∑ b ∈ ((Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter Odd).filter (fun b => a * b ≤ u),
                (apr a : ℂ) * (Λ b : ℂ) * F (a * b) * eC ((c₂ : ℝ) * ((a * b : ℕ) : ℝ) / r_odd) := by
        have hI_eq : ∑ a ∈ Ioc U u, (apr a : ℂ) *
              ∑ b ∈ (Ioc U u).filter (fun b => a * b ≤ u), (Λ b : ℂ) * g (a * b) =
            ∑ a ∈ Ioc (2 ^ uL) (2 ^ L), ∑ b ∈ Ioc (2 ^ uL) (2 ^ L),
              if a * b ≤ u then (apr a : ℂ) * ((Λ b : ℂ) * g (a * b)) else 0 := by
          have h1 : ∀ a ∈ Ioc U u, (apr a : ℂ) * ∑ b ∈ (Ioc U u).filter (fun b => a * b ≤ u), (Λ b : ℂ) * g (a * b) =
              ∑ b ∈ Ioc (2 ^ uL) (2 ^ L), if a * b ≤ u then (apr a : ℂ) * ((Λ b : ℂ) * g (a * b)) else 0 := by
            intro a ha
            rw [mul_sum, sum_filter]
            refine sum_subset (Ioc_subset_Ioc_right hu_le_2L) ?_
            intro b hb hnot
            have ha1 : 1 ≤ a := by have := (mem_Ioc.1 ha).1; omega
            have hbu : u < b := by
              have h1' := (mem_Ioc.1 hb).1
              by_contra hle; exact hnot (mem_Ioc.2 ⟨h1', by omega⟩)
            have hgt : ¬ a * b ≤ u := by nlinarith
            rw [if_neg hgt]
          rw [sum_congr rfl h1]
          refine sum_subset (Ioc_subset_Ioc_right hu_le_2L) ?_
          intro a ha hnot
          have hau : u < a := by
            have h1' := (mem_Ioc.1 ha).1
            by_contra hle; exact hnot (mem_Ioc.2 ⟨h1', by omega⟩)
          apply sum_eq_zero; intro b hb
          have hb1 : 1 ≤ b := by have := (mem_Ioc.1 hb).1; omega
          have hgt : ¬ a * b ≤ u := by nlinarith
          rw [if_neg hgt]
        rw [hI_eq, sum_Ioc_dyadic uL L huL_le_L]
        apply sum_congr rfl; intro μ _
        have hinner_dyad : ∀ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)),
            ∑ b ∈ Ioc (2 ^ uL) (2 ^ L), (if a * b ≤ u then (apr a : ℂ) * ((Λ b : ℂ) * g (a * b)) else 0) =
            ∑ ν ∈ Icc (uL + 1) L, ∑ b ∈ Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1)),
              if a * b ≤ u then (apr a : ℂ) * ((Λ b : ℂ) * g (a * b)) else 0 := by
          intro a _
          exact sum_Ioc_dyadic uL L huL_le_L _
        rw [sum_congr rfl hinner_dyad, sum_comm]
        apply sum_congr rfl; intro ν _
        rw [sum_filter]
        apply sum_congr rfl; intro a _
        by_cases ha : Odd a
        · rw [if_pos ha, sum_filter, sum_filter]
          apply sum_congr rfl; intro b _
          by_cases hb : Odd b
          · rw [if_pos hb]; split_ifs
            · simp only [g, if_pos (ha.mul hb)]; ring
            · rfl
          · rw [if_neg hb]; split_ifs
            · simp only [g, if_neg (fun h => hb (Nat.odd_mul.1 h).2)]; ring
            · rfl
        · rw [if_neg ha]; apply sum_eq_zero; intro b _
          split_ifs
          · simp only [g, if_neg (fun h => ha (Nat.odd_mul.1 h).1)]; ring
          · rfl
      rw [hsplit_ab]
      have hbox : ∀ μ ∈ Icc (uL + 1) L, ∀ ν ∈ Icc (uL + 1) L,
          ‖∑ a ∈ (Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1))).filter Odd,
            ∑ b ∈ ((Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter Odd).filter (fun b => a * b ≤ u),
              (apr a : ℂ) * (Λ b : ℂ) * F (a * b) * eC ((c₂ : ℝ) * ((a * b : ℕ) : ℝ) / r_odd)‖ ≤
          400 * (2 : ℝ) ^ L * (L : ℝ) ^ 5 *
            ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) + 1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
        intro μ hμ ν hν
        set A := 2 ^ (μ - 1)
        set B := 2 ^ (ν - 1)
        have hμ1 : 1 ≤ μ := by have := (mem_Icc.1 hμ).1; omega
        have hν1 : 1 ≤ ν := by have := (mem_Icc.1 hν).1; omega
        have hμL : μ ≤ L := (mem_Icc.1 hμ).2
        have hνL : ν ≤ L := (mem_Icc.1 hν).2
        have hA_ge_U : U ≤ A := Nat.pow_le_pow_right (by norm_num) (by have := (mem_Icc.1 hμ).1; omega)
        have hB_ge_U : U ≤ B := Nat.pow_le_pow_right (by norm_num) (by have := (mem_Icc.1 hν).1; omega)
        by_cases hAB_gt : u < A * B
        · have hz : ∀ a ∈ (Ioc A (2 * A)).filter Odd,
              ∑ b ∈ ((Ioc B (2 * B)).filter Odd).filter (fun b => a * b ≤ u),
                (apr a : ℂ) * (Λ b : ℂ) * F (a * b) * eC ((c₂ : ℝ) * ((a * b : ℕ) : ℝ) / r_odd) = 0 := by
            intro a ha
            apply sum_eq_zero; intro b hb
            have h1 : A < a := (mem_Ioc.1 (mem_filter.1 ha).1).1
            have h2 : B < b := (mem_Ioc.1 (mem_filter.1 (mem_filter.1 hb).1).1).1
            have h3 : a * b ≤ u := (mem_filter.1 hb).2
            have : A * B < a * b := Nat.mul_lt_mul'' h1 h2
            omega
          rw [sum_eq_zero hz, norm_zero]; positivity
        push Not at hAB_gt
        have hAB_le_2L : (A : ℝ) * (B : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hAB_gt.trans hu_le_2L
        have hL2_α : ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2 ≤ (A : ℝ) * (L : ℝ) ^ 3 := by
          calc ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2
              ≤ ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 2 := by
                apply sum_le_sum; intro a _
                rw [Complex.norm_real, Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (abs_apr_le_tauk2 U a) 2
            _ ≤ (A : ℝ) * (L : ℝ) ^ 3 := sum_tau_sq_Ioc_le hL200 hμ1 hμL
        have hL2_β : ∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2 ≤ 2 * (B : ℝ) * (L : ℝ) := by
          calc ∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2
              = ∑ b ∈ Ioc B (2 * B), (Λ b : ℝ) ^ 2 := by
                apply sum_congr rfl; intro b _
                rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            _ ≤ 2 * (B : ℝ) * (L : ℝ) := sum_vonMangoldt_sq_Ioc_le hν1 hνL hL200
        have hL1_α : ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ≤ (A : ℝ) * (L : ℝ) ^ 2 := by
          have hCS := sum_mul_sq_le_sq_mul_sq (Ioc A (2 * A)) (fun _ => (1 : ℝ)) (fun a => ‖(apr a : ℂ)‖)
          simp only [one_mul, one_pow, sum_const, Nat.card_Ioc, show 2 * A - A = A by omega, nsmul_eq_mul, mul_one] at hCS
          have hsq : (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖) ^ 2 ≤ ((A : ℝ) * (L : ℝ) ^ 2) ^ 2 := by
            have hL34 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1' (by norm_num)
            calc (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖) ^ 2
                ≤ (A : ℝ) * ((A : ℝ) * (L : ℝ) ^ 3) := hCS.trans (mul_le_mul_of_nonneg_left hL2_α (Nat.cast_nonneg A))
              _ ≤ (A : ℝ) * ((A : ℝ) * (L : ℝ) ^ 4) := by gcongr
              _ = ((A : ℝ) * (L : ℝ) ^ 2) ^ 2 := by ring
          nlinarith [sum_nonneg (s := Ioc A (2 * A)) (f := fun a => ‖(apr a : ℂ)‖) fun _ _ => norm_nonneg _,
                     show (0 : ℝ) ≤ (A : ℝ) * (L : ℝ) ^ 2 by positivity]
        by_cases hAB_small : (A : ℝ) * (B : ℝ) ≤ (2 : ℝ) ^ ((0.9 : ℝ) * L)
        · have htriv : ‖∑ a ∈ (Ioc A (2 * A)).filter Odd,
              ∑ b ∈ ((Ioc B (2 * B)).filter Odd).filter (fun b => a * b ≤ u),
                (apr a : ℂ) * (Λ b : ℂ) * F (a * b) * eC ((c₂ : ℝ) * ((a * b : ℕ) : ℝ) / r_odd)‖ ≤
              (A : ℝ) * (L : ℝ) ^ 2 * ((B : ℝ) * (L : ℝ)) := by
            calc _ ≤ ∑ a ∈ (Ioc A (2 * A)).filter Odd,
                  ∑ b ∈ ((Ioc B (2 * B)).filter Odd).filter (fun b => a * b ≤ u),
                    ‖(apr a : ℂ)‖ * (L : ℝ) := by
                  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_))
                  have hb_le : b ≤ 2 ^ L := by
                    have h1 : b ≤ 2 * B := (mem_Ioc.1 (mem_filter.1 (mem_filter.1 hb).1).1).2
                    have h2 : 2 * B = 2 ^ ν := by simp only [B]; rw [← pow_succ', show ν - 1 + 1 = ν by omega]
                    exact (h1.trans h2.le).trans (Nat.pow_le_pow_right (by norm_num) hνL)
                  simp only [F, norm_mul, D8RowResidual2.norm_Hbot, norm_eC, mul_one]
                  have hΛb : ‖(Λ b : ℂ)‖ ≤ (L : ℝ) := by
                    rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                    exact vonMangoldt_le_L hb_le
                  exact mul_le_mul_of_nonneg_left hΛb (norm_nonneg _)
              _ ≤ ∑ a ∈ Ioc A (2 * A), ∑ _b ∈ Ioc B (2 * B), (‖(apr a : ℂ)‖ * (L : ℝ)) := by
                  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sum_nonneg fun _ _ => by positivity).trans ?_
                  apply sum_le_sum; intro a _
                  exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _)) fun _ _ _ => by positivity
              _ = (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖) * ((B : ℝ) * (L : ℝ)) := by
                  simp_rw [sum_const, Nat.card_Ioc, show 2 * B - B = B by omega, nsmul_eq_mul]
                  rw [sum_mul]; apply sum_congr rfl; intro a _; ring
              _ ≤ (A : ℝ) * (L : ℝ) ^ 2 * ((B : ℝ) * (L : ℝ)) :=
                  mul_le_mul_of_nonneg_right hL1_α (by positivity)
          refine htriv.trans ?_
          have h09_le : (2 : ℝ) ^ ((0.9 : ℝ) * L) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
            rw [← Real.rpow_natCast 2 L, ← Real.rpow_add (by norm_num)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have hL35 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1' (by norm_num)
          have h1R6 : (1 : ℝ) ≤ (R : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hR1)
          have hstep : (A : ℝ) * (L : ℝ) ^ 2 * ((B : ℝ) * (L : ℝ)) ≤
              (2 : ℝ) ^ L * (L : ℝ) ^ 5 * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
            calc (A : ℝ) * (L : ℝ) ^ 2 * ((B : ℝ) * (L : ℝ))
                = ((A : ℝ) * (B : ℝ)) * (L : ℝ) ^ 3 := by ring
              _ ≤ ((2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) * (L : ℝ) ^ 5 :=
                  mul_le_mul (hAB_small.trans h09_le) hL35 (by positivity) (by positivity)
              _ = (2 : ℝ) ^ L * (L : ℝ) ^ 5 * (1 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by ring
              _ ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 5 * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by gcongr
          refine hstep.trans ?_
          have hnn1 : 0 ≤ (R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) := by positivity
          have hnn2 : 0 ≤ 1 / (R : ℝ) ^ 4 := by positivity
          have hnn3 : 0 ≤ (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by positivity
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 5 by positivity]
        push Not at hAB_small
        set D := R ^ 4
        have hD1 : 1 ≤ D := Nat.one_le_pow _ _ hR1
        have hβ_le_L : ∀ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ≤ (L : ℝ) := by
          intro b hb
          have hb_le : b ≤ 2 ^ L := by
            have h1 : b ≤ 2 * B := (mem_Ioc.1 hb).2
            have h2 : 2 * B = 2 ^ ν := by simp only [B]; rw [← pow_succ', show ν - 1 + 1 = ν by omega]
            exact (h1.trans h2.le).trans (Nat.pow_le_pow_right (by norm_num) hνL)
          rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact vonMangoldt_le_L hb_le
        have hhyp := typeII_hyperbola_bound (n := n) (L := L) (t := t) (e := e) (K₀ := K₀)
          (A := A) (B := B) (u := u) (D := D) (r_odd := r_odd) (c₁ := c₁) (c₂ := c₂)
          ht_pos htL hte he2t hK0_3 hK0_t hc₁_odd hD1 hrodd1
          (fun m => (apr m : ℂ)) (fun b => (Λ b : ℂ)) hL_pos.le hβ_le_L
        refine hhyp.trans ?_
        have hmin_ge : (2 : ℝ) ^ ((0.24 : ℝ) * L) ≤ min (A : ℝ) (B : ℝ) := by
          have hU_ge : (2 : ℝ) ^ ((0.24 : ℝ) * L) ≤ (U : ℝ) := by
            simp only [U, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have h1 : L ≤ 4 * uL + 3 := by omega
            have h2 : (L : ℝ) ≤ 4 * (uL : ℝ) + 3 := by exact_mod_cast h1
            have hL200' : (200 : ℝ) ≤ L := by exact_mod_cast hL200
            linarith only [h2, hL200']
          exact le_min (hU_ge.trans (by exact_mod_cast hA_ge_U)) (hU_ge.trans (by exact_mod_cast hB_ge_U))
        have hmax_ge : (2 : ℝ) ^ ((0.45 : ℝ) * L) ≤ max (A : ℝ) (B : ℝ) := by
          have hsq : ((2 : ℝ) ^ ((0.45 : ℝ) * L)) ^ 2 ≤ (max (A : ℝ) (B : ℝ)) ^ 2 := by
            have h1 : ((2 : ℝ) ^ ((0.45 : ℝ) * L)) ^ 2 = (2 : ℝ) ^ ((0.9 : ℝ) * L) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
            rw [h1]
            have h2 : (A : ℝ) * (B : ℝ) ≤ (max (A : ℝ) (B : ℝ)) ^ 2 := by
              rw [sq]; exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (Nat.cast_nonneg B) (le_trans (Nat.cast_nonneg A) (le_max_left _ _))
            linarith
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((0.45 : ℝ) * L) by positivity,
                     show (0 : ℝ) ≤ max (A : ℝ) (B : ℝ) by positivity]
        have h2e_le_max : ∀ k ≤ e, (2 : ℝ) ^ k ≤ max (A : ℝ) (B : ℝ) := by
          intro k hk
          calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
            _ ≤ (2 : ℝ) ^ ((0.45 : ℝ) * L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have : (k : ℝ) ≤ (e : ℝ) := by exact_mod_cast hk
                linarith)
            _ ≤ max (A : ℝ) (B : ℝ) := hmax_ge
        have hAB_sym : ∀ k ≤ e, Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k)) ≤
            Real.sqrt 2 * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))) := by
          intro k hk
          have hprod : ((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k) =
              (min (A : ℝ) (B : ℝ) + (2 : ℝ) ^ k) * (max (A : ℝ) (B : ℝ) + (2 : ℝ) ^ k) := by
            rcases le_total (A : ℝ) (B : ℝ) with hle | hle
            · rw [min_eq_left hle, max_eq_right hle]
            · rw [min_eq_right hle, max_eq_left hle, mul_comm]
          have hmax2 : max (A : ℝ) (B : ℝ) + (2 : ℝ) ^ k ≤ 2 * max (A : ℝ) (B : ℝ) := by linarith [h2e_le_max k hk]
          have hminmax : min (A : ℝ) (B : ℝ) * max (A : ℝ) (B : ℝ) = (A : ℝ) * (B : ℝ) := min_mul_max _ _
          have hsq : ((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k) ≤
              (Real.sqrt 2 * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ)))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
            have h1 : (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))) ^ 2 ≥
                (A : ℝ) * (B : ℝ) + (2 : ℝ) ^ k * max (A : ℝ) (B : ℝ) := by
              have h2k : ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ k := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
              have hsq1 : (Real.sqrt ((A : ℝ) * (B : ℝ))) ^ 2 = (A : ℝ) * (B : ℝ) := Real.sq_sqrt (by positivity)
              have hsq2 : (Real.sqrt (max (A : ℝ) (B : ℝ))) ^ 2 = max (A : ℝ) (B : ℝ) := Real.sq_sqrt (by positivity)
              have hcross : 0 ≤ 2 * Real.sqrt ((A : ℝ) * (B : ℝ)) * ((2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))) := by positivity
              calc (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))) ^ 2
                  = (Real.sqrt ((A : ℝ) * (B : ℝ))) ^ 2 +
                    2 * Real.sqrt ((A : ℝ) * (B : ℝ)) * ((2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))) +
                    ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 * (Real.sqrt (max (A : ℝ) (B : ℝ))) ^ 2 := by ring
                _ = (A : ℝ) * (B : ℝ) +
                    2 * Real.sqrt ((A : ℝ) * (B : ℝ)) * ((2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))) +
                    (2 : ℝ) ^ k * max (A : ℝ) (B : ℝ) := by rw [hsq1, h2k, hsq2]
                _ ≥ (A : ℝ) * (B : ℝ) + (2 : ℝ) ^ k * max (A : ℝ) (B : ℝ) := by linarith only [hcross]
            calc ((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k)
                = (min (A : ℝ) (B : ℝ) + (2 : ℝ) ^ k) * (max (A : ℝ) (B : ℝ) + (2 : ℝ) ^ k) := hprod
              _ ≤ (min (A : ℝ) (B : ℝ) + (2 : ℝ) ^ k) * (2 * max (A : ℝ) (B : ℝ)) :=
                  mul_le_mul_of_nonneg_left hmax2 (by positivity)
              _ = 2 * (min (A : ℝ) (B : ℝ) * max (A : ℝ) (B : ℝ) + (2 : ℝ) ^ k * max (A : ℝ) (B : ℝ)) := by ring
              _ = 2 * ((A : ℝ) * (B : ℝ) + (2 : ℝ) ^ k * max (A : ℝ) (B : ℝ)) := by rw [hminmax]
              _ ≤ 2 * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))) ^ 2 := by linarith
          calc Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k))
              ≤ Real.sqrt ((Real.sqrt 2 * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ)))) ^ 2) :=
                Real.sqrt_le_sqrt hsq
            _ = _ := Real.sqrt_sq (by positivity)
        have hshell_bd : ∀ k ∈ range (e + 1),
            (if k ≤ K₀ then
              (if t < e then 0 else (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3))
            else
              2 * Real.sqrt 2 * (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2)) *
            Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k)) ≤
            100 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
          intro k hk
          have hke : k ≤ e := Nat.lt_succ_iff.1 (mem_range.1 hk)
          by_cases hkK : k ≤ K₀
          · rw [if_pos hkK]
            have h2k_le_min : (2 : ℝ) ^ k ≤ min (A : ℝ) (B : ℝ) := by
              have h1 : (k : ℝ) ≤ (0.24 : ℝ) * L := by
                have hk1 : (k : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hkK
                have hLκ_le : (L : ℝ) ^ κ ≤ (L : ℝ) := by
                  calc (L : ℝ) ^ κ ≤ (L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1' (by norm_num [κ])
                    _ = (L : ℝ) := Real.rpow_one _
                linarith
              calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
                _ ≤ (2 : ℝ) ^ ((0.24 : ℝ) * L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
                _ ≤ min (A : ℝ) (B : ℝ) := hmin_ge
            have hsqrt_2 : Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k)) ≤ 2 * Real.sqrt ((A : ℝ) * (B : ℝ)) := by
              have hA2 : (A : ℝ) + (2 : ℝ) ^ k ≤ 2 * (A : ℝ) := by linarith [h2k_le_min.trans (min_le_left _ _)]
              have hB2 : (B : ℝ) + (2 : ℝ) ^ k ≤ 2 * (B : ℝ) := by linarith [h2k_le_min.trans (min_le_right _ _)]
              calc Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k))
                  ≤ Real.sqrt ((2 * (A : ℝ)) * (2 * (B : ℝ))) :=
                    Real.sqrt_le_sqrt (mul_le_mul hA2 hB2 (by positivity) (by positivity))
                _ = Real.sqrt (4 * ((A : ℝ) * (B : ℝ))) := by congr 1; ring
                _ = 2 * Real.sqrt ((A : ℝ) * (B : ℝ)) := by rw [Real.sqrt_mul (by norm_num)]; norm_num
            split_ifs
            · rw [zero_mul]; positivity
            · have h2k3 : (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) ≤ 4 * Real.exp (0.03 * (L : ℝ) ^ κ) := by
                have hk_le : ((k + 3 : ℕ) : ℝ) / 2 ≤ (L : ℝ) ^ κ / 40 + 2 := by
                  have : (k : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hkK
                  push_cast; linarith
                have hlog2 : Real.log 2 ≤ 0.7 := (Real.log_two_lt_d9.le).trans (by norm_num)
                calc (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2)
                    ≤ (2 : ℝ) ^ ((L : ℝ) ^ κ / 40 + 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
                  _ = 4 * (2 : ℝ) ^ ((L : ℝ) ^ κ / 40) := by rw [Real.rpow_add (by norm_num)]; norm_num; ring
                  _ = 4 * Real.exp (Real.log 2 * ((L : ℝ) ^ κ / 40)) := by rw [Real.rpow_def_of_pos (by norm_num)]
                  _ ≤ 4 * Real.exp (0.03 * (L : ℝ) ^ κ) := by
                      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
                        have h1 : Real.log 2 * ((L : ℝ) ^ κ / 40) ≤ 0.7 * ((L : ℝ) ^ κ / 40) :=
                          mul_le_mul_of_nonneg_right hlog2 (by positivity)
                        linarith only [h1, hLκ60])) (by norm_num)
              have hprod : (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3) ≤
                  8 * Real.exp (-0.004 * (L : ℝ) ^ κ) := by
                calc _ ≤ (4 * Real.exp (0.03 * (L : ℝ) ^ κ)) * (2 * Real.exp (-0.04 * (L : ℝ) ^ κ)) :=
                      mul_le_mul h2k3 h34_exp (by positivity) (by positivity)
                  _ = 8 * Real.exp (-0.01 * (L : ℝ) ^ κ) := by
                      rw [mul_mul_mul_comm, ← Real.exp_add, show (4 : ℝ) * 2 = 8 by norm_num]
                      congr 2; ring
                  _ ≤ 8 * Real.exp (-0.004 * (L : ℝ) ^ κ) :=
                      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hLκ60])) (by norm_num)
              calc _ ≤ (8 * Real.exp (-0.004 * (L : ℝ) ^ κ)) * (2 * Real.sqrt ((A : ℝ) * (B : ℝ))) :=
                    mul_le_mul hprod hsqrt_2 (Real.sqrt_nonneg _) (by positivity)
                _ = 16 * Real.sqrt ((A : ℝ) * (B : ℝ)) * Real.exp (-0.004 * (L : ℝ) ^ κ) := by ring
                _ ≤ 100 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
                    have h1 : 0 ≤ Real.sqrt ((A : ℝ) * (B : ℝ)) * Real.exp (-0.004 * (L : ℝ) ^ κ) := by positivity
                    have h2 : 0 ≤ Real.sqrt ((A : ℝ) * (B : ℝ)) * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by positivity
                    linarith
          · rw [if_neg hkK]
            have hk_gt : K₀ < k := by omega
            have h2neg : (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2) ≤ 2 * (2 : ℝ) ^ (-(k : ℝ) / 4) := by
              have hdiv : (k : ℝ) / 2 - 1 ≤ ((k / 2 : ℕ) : ℝ) := by
                have h1 := Nat.div_add_mod k 2
                have h2 : k % 2 < 2 := Nat.mod_lt k (by norm_num)
                have h3 : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) + ((k % 2 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast h1
                have h4 : ((k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show k % 2 ≤ 1 by omega)
                linarith
              calc (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2)
                  ≤ (2 : ℝ) ^ (-((k : ℝ) / 2 - 1) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = (2 : ℝ) ^ ((1 / 2 : ℝ) + (-(k : ℝ) / 4)) := by congr 1; ring
                _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 4) := Real.rpow_add (by norm_num) _ _
                _ ≤ 2 * (2 : ℝ) ^ (-(k : ℝ) / 4) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                      _ = 2 := Real.rpow_one 2
            have hT1 : (2 : ℝ) ^ (-(k : ℝ) / 4) ≤ Real.exp (-0.004 * (L : ℝ) ^ κ) := by
              have hkR : (L : ℝ) ^ κ / 30 ≤ (k : ℝ) := by
                have h1 : (K₀ : ℝ) < (k : ℝ) := by exact_mod_cast hk_gt
                linarith
              have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
              rw [Real.rpow_def_of_pos (by norm_num)]
              apply Real.exp_le_exp.2
              have h1 : 0.69 * ((k : ℝ) / 4) ≤ Real.log 2 * ((k : ℝ) / 4) :=
                mul_le_mul_of_nonneg_right hlog2 (by positivity)
              linarith only [h1, hkR, hLκ60]
            have hT2 : (2 : ℝ) ^ ((k : ℝ) / 4) * Real.sqrt (max (A : ℝ) (B : ℝ)) ≤
                (2 : ℝ) ^ (-(0.02 : ℝ) * L) * Real.sqrt ((A : ℝ) * (B : ℝ)) := by
              have hsqrt_min : (2 : ℝ) ^ ((0.12 : ℝ) * L) ≤ Real.sqrt (min (A : ℝ) (B : ℝ)) := by
                have hsq : ((2 : ℝ) ^ ((0.12 : ℝ) * L)) ^ 2 ≤ min (A : ℝ) (B : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (0.12 : ℝ) * L * (2 : ℕ) = (0.24 : ℝ) * L by push_cast; ring]
                  exact hmin_ge
                calc (2 : ℝ) ^ ((0.12 : ℝ) * L) = Real.sqrt (((2 : ℝ) ^ ((0.12 : ℝ) * L)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
                  _ ≤ Real.sqrt (min (A : ℝ) (B : ℝ)) := Real.sqrt_le_sqrt hsq
              have h2k4 : (2 : ℝ) ^ ((k : ℝ) / 4) ≤ (2 : ℝ) ^ ((0.09 : ℝ) * L) := by
                apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                have : (k : ℝ) ≤ (e : ℝ) := by exact_mod_cast hke
                linarith
              have hsqrt_AB : Real.sqrt ((A : ℝ) * (B : ℝ)) = Real.sqrt (min (A : ℝ) (B : ℝ)) * Real.sqrt (max (A : ℝ) (B : ℝ)) := by
                rw [← Real.sqrt_mul (by positivity), min_mul_max]
              rw [hsqrt_AB, ← mul_assoc]
              apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
              calc (2 : ℝ) ^ ((k : ℝ) / 4) ≤ (2 : ℝ) ^ ((0.09 : ℝ) * L) := h2k4
                _ ≤ (2 : ℝ) ^ ((0.10 : ℝ) * L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = (2 : ℝ) ^ (-(0.02 : ℝ) * L) * (2 : ℝ) ^ ((0.12 : ℝ) * L) := by
                    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
                _ ≤ (2 : ℝ) ^ (-(0.02 : ℝ) * L) * Real.sqrt (min (A : ℝ) (B : ℝ)) := by gcongr
            have hcomb : (2 : ℝ) ^ (-(k : ℝ) / 4) * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))) ≤
                Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
              rw [mul_add]
              have hpow_combine : (2 : ℝ) ^ (-(k : ℝ) / 4) * ((2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))) =
                  (2 : ℝ) ^ ((k : ℝ) / 4) * Real.sqrt (max (A : ℝ) (B : ℝ)) := by
                rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
              rw [hpow_combine, mul_add]
              exact add_le_add (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hT1 (Real.sqrt_nonneg _))
                (by simpa [mul_comm] using hT2)
            calc (2 * Real.sqrt 2 * (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2)) *
                    Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k))
                ≤ (2 * Real.sqrt 2 * (2 * (2 : ℝ) ^ (-(k : ℝ) / 4))) *
                    (Real.sqrt 2 * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ)))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h2neg (by positivity)) (hAB_sym k hke) (Real.sqrt_nonneg _) (by positivity)
              _ = 8 * ((2 : ℝ) ^ (-(k : ℝ) / 4) * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ)))) := by
                  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
                  calc (2 * Real.sqrt 2 * (2 * (2 : ℝ) ^ (-(k : ℝ) / 4))) *
                        (Real.sqrt 2 * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))))
                      = 4 * (Real.sqrt 2 * Real.sqrt 2) * ((2 : ℝ) ^ (-(k : ℝ) / 4) * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ)))) := by ring
                    _ = 8 * ((2 : ℝ) ^ (-(k : ℝ) / 4) * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ)))) := by rw [hsq2]; ring
              _ ≤ 8 * (Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L))) := by gcongr
              _ ≤ 100 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
                  have hnn : 0 ≤ Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by positivity
                  linarith only [hnn]
        have hsqrt_L2 : Real.sqrt (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2) *
            Real.sqrt (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2) ≤
            Real.sqrt 2 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (L : ℝ) ^ 2 := by
          calc Real.sqrt (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2) *
                  Real.sqrt (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2)
              ≤ Real.sqrt ((A : ℝ) * (L : ℝ) ^ 3) * Real.sqrt (2 * (B : ℝ) * (L : ℝ)) :=
                mul_le_mul (Real.sqrt_le_sqrt hL2_α) (Real.sqrt_le_sqrt hL2_β) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            _ = Real.sqrt (2 * ((A : ℝ) * (B : ℝ)) * ((L : ℝ) ^ 2) ^ 2) := by
                rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
            _ = Real.sqrt 2 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (L : ℝ) ^ 2 := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
        have he1_le_2L : ((e + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
          have : e + 1 ≤ 2 * L := by omega
          exact_mod_cast this
        have hrect_tot : (D : ℝ) * (r_odd : ℝ) ^ 2 *
            (∑ k ∈ range (e + 1),
              (if k ≤ K₀ then
                (if t < e then 0 else (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3))
              else
                2 * Real.sqrt 2 * (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2)) *
              Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k))) *
            Real.sqrt (∑ m ∈ Ioc A (2 * A), ‖(apr m : ℂ)‖ ^ 2) *
            Real.sqrt (∑ k' ∈ Ioc B (2 * B), ‖(Λ k' : ℂ)‖ ^ 2) ≤
            300 * (2 : ℝ) ^ L * (L : ℝ) ^ 5 *
              ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
          have hsum_k : ∑ k ∈ range (e + 1),
              (if k ≤ K₀ then
                (if t < e then 0 else (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3))
              else
                2 * Real.sqrt 2 * (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2)) *
              Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k)) ≤
              2 * (L : ℝ) * (100 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L))) := by
            calc _ ≤ ∑ _k ∈ range (e + 1), (100 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L))) :=
                  sum_le_sum hshell_bd
              _ = ((e + 1 : ℕ) : ℝ) * (100 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L))) := by
                  rw [sum_const, card_range, nsmul_eq_mul]
              _ ≤ _ := mul_le_mul_of_nonneg_right he1_le_2L (by positivity)
          have hDr : (D : ℝ) * (r_odd : ℝ) ^ 2 ≤ (R : ℝ) ^ 6 := by
            have hD_eq : (D : ℝ) = (R : ℝ) ^ 4 := by simp only [D]; push_cast; rfl
            rw [hD_eq]
            calc (R : ℝ) ^ 4 * (r_odd : ℝ) ^ 2 ≤ (R : ℝ) ^ 4 * (R : ℝ) ^ 2 := by gcongr
              _ = (R : ℝ) ^ 6 := by ring
          have hsqrt2 : Real.sqrt 2 ≤ 1.5 := by
            have : (2 : ℝ) ≤ (1.5 : ℝ) ^ 2 := by norm_num
            calc Real.sqrt 2 ≤ Real.sqrt ((1.5 : ℝ) ^ 2) := Real.sqrt_le_sqrt this
              _ = 1.5 := Real.sqrt_sq (by norm_num)
          have hL35 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1' (by norm_num)
          calc _ = ((D : ℝ) * (r_odd : ℝ) ^ 2) *
                (∑ k ∈ range (e + 1), _) *
                (Real.sqrt (∑ m ∈ Ioc A (2 * A), ‖(apr m : ℂ)‖ ^ 2) *
                 Real.sqrt (∑ k' ∈ Ioc B (2 * B), ‖(Λ k' : ℂ)‖ ^ 2)) := by ring
            _ ≤ (R : ℝ) ^ 6 *
                (2 * (L : ℝ) * (100 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)))) *
                (Real.sqrt 2 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (L : ℝ) ^ 2) := by gcongr
            _ = (200 * Real.sqrt 2) * (R : ℝ) ^ 6 * (Real.sqrt ((A : ℝ) * (B : ℝ)) * Real.sqrt ((A : ℝ) * (B : ℝ))) *
                (L : ℝ) ^ 3 * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by ring
            _ = (200 * Real.sqrt 2) * (R : ℝ) ^ 6 * ((A : ℝ) * (B : ℝ)) *
                (L : ℝ) ^ 3 * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
                rw [Real.mul_self_sqrt (by positivity)]
            _ ≤ 300 * (R : ℝ) ^ 6 * (2 : ℝ) ^ L * (L : ℝ) ^ 5 *
                (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
                have h200 : 200 * Real.sqrt 2 ≤ 300 := by linarith
                gcongr
            _ = _ := by ring
        have hstrip_tot : ((B : ℝ) / (D : ℝ) + 1) * (L : ℝ) * ∑ m ∈ Ioc A (2 * A), ‖(apr m : ℂ)‖ ≤
            100 * (2 : ℝ) ^ L * (L : ℝ) ^ 5 * (1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
          have hD_eq : (D : ℝ) = (R : ℝ) ^ 4 := by simp only [D]; push_cast; rfl
          have hA_le : (A : ℝ) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
            have hB_ge : (2 : ℝ) ^ ((0.24 : ℝ) * L) ≤ (B : ℝ) := hmin_ge.trans (min_le_right _ _)
            have h1 : (A : ℝ) * (2 : ℝ) ^ ((0.24 : ℝ) * L) ≤ (2 : ℝ) ^ L := by
              calc (A : ℝ) * (2 : ℝ) ^ ((0.24 : ℝ) * L) ≤ (A : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_left hB_ge (Nat.cast_nonneg A)
                _ ≤ (2 : ℝ) ^ L := hAB_le_2L
            have h2 : (A : ℝ) ≤ (2 : ℝ) ^ ((0.76 : ℝ) * L) := by
              have hmul : (2 : ℝ) ^ ((0.76 : ℝ) * L) * (2 : ℝ) ^ ((0.24 : ℝ) * L) = (2 : ℝ) ^ L := by
                rw [← Real.rpow_add (by norm_num), show (0.76 : ℝ) * L + (0.24 : ℝ) * L = (L : ℝ) by ring, Real.rpow_natCast]
              have hpos : (0 : ℝ) < (2 : ℝ) ^ ((0.24 : ℝ) * L) := by positivity
              exact le_of_mul_le_mul_right (hmul.symm ▸ h1) hpos
            calc (A : ℝ) ≤ (2 : ℝ) ^ ((0.76 : ℝ) * L) := h2
              _ ≤ (2 : ℝ) ^ ((0.98 : ℝ) * L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
                  rw [← Real.rpow_natCast 2 L, ← Real.rpow_add (by norm_num)]; congr 1; ring
          have hL35 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1' (by norm_num)
          have h1R6 : (1 : ℝ) ≤ (R : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hR1)
          calc ((B : ℝ) / (D : ℝ) + 1) * (L : ℝ) * ∑ m ∈ Ioc A (2 * A), ‖(apr m : ℂ)‖
              ≤ ((B : ℝ) / (R : ℝ) ^ 4 + 1) * (L : ℝ) * ((A : ℝ) * (L : ℝ) ^ 2) := by
                rw [hD_eq]; exact mul_le_mul_of_nonneg_left hL1_α (by positivity)
            _ = (((A : ℝ) * (B : ℝ)) * (1 / (R : ℝ) ^ 4) + (A : ℝ)) * (L : ℝ) ^ 3 := by ring
            _ ≤ ((2 : ℝ) ^ L * (1 / (R : ℝ) ^ 4) + (2 : ℝ) ^ L * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L))) * (L : ℝ) ^ 5 := by
                have hA_R6 : (A : ℝ) ≤ (2 : ℝ) ^ L * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
                  calc (A : ℝ) ≤ (2 : ℝ) ^ L * (1 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by linarith
                    _ ≤ (2 : ℝ) ^ L * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by gcongr
                gcongr
            _ = (2 : ℝ) ^ L * (L : ℝ) ^ 5 * (1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by ring
            _ ≤ 100 * (2 : ℝ) ^ L * (L : ℝ) ^ 5 * (1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
                have hnn : 0 ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 5 * (1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by positivity
                linarith only [hnn]
        have hnn1 : 0 ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 5 * ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ)) := by positivity
        have hnn2 : 0 ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 5 * (1 / (R : ℝ) ^ 4) := by positivity
        linarith only [hrect_tot, hstrip_tot, hnn1, hnn2]
      have hcard_μ : ((Icc (uL + 1) L).card : ℝ) ≤ (L : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (show L + 1 - (uL + 1) ≤ L by omega)
      calc ‖∑ μ ∈ Icc (uL + 1) L, ∑ ν ∈ Icc (uL + 1) L, _‖
          ≤ ∑ μ ∈ Icc (uL + 1) L, ∑ ν ∈ Icc (uL + 1) L,
              (400 * (2 : ℝ) ^ L * (L : ℝ) ^ 5 *
                ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) + 1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L))) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun μ hμ => (norm_sum_le _ _).trans (sum_le_sum fun ν hν => hbox μ hμ ν hν))
        _ = ((Icc (uL + 1) L).card : ℝ) * (((Icc (uL + 1) L).card : ℝ) *
              (400 * (2 : ℝ) ^ L * (L : ℝ) ^ 5 *
                ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) + 1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)))) := by
            simp [sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * ((L : ℝ) *
              (400 * (2 : ℝ) ^ L * (L : ℝ) ^ 5 *
                ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) + 1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)))) := by gcongr
        _ = _ := by ring
    rw [hVsplit]
    have htri : ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m
        + ∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
            ∑ b ∈ Icc 1 (u / a), (Real.log (b : ℝ) : ℂ) * g (a * b)
        - ∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (u / a), g (a * b)
        - ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (u / a), g (a * b)
        + ∑ a ∈ Ioc U u, (apr a : ℂ) *
            ∑ b ∈ (Ioc U u).filter (fun b => a * b ≤ u), (Λ b : ℂ) * g (a * b)‖ ≤
        ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m‖
        + ‖∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
            ∑ b ∈ Icc 1 (u / a), (Real.log (b : ℝ) : ℂ) * g (a * b)‖
        + ‖∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (u / a), g (a * b)‖
        + ‖∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (u / a), g (a * b)‖
        + ‖∑ a ∈ Ioc U u, (apr a : ℂ) *
            ∑ b ∈ (Ioc U u).filter (fun b => a * b ≤ u), (Λ b : ℂ) * g (a * b)‖ := by
      have h1 := norm_add_le (∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m + ∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
            ∑ b ∈ Icc 1 (u / a), (Real.log (b : ℝ) : ℂ) * g (a * b) - ∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (u / a), g (a * b)
            - ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (u / a), g (a * b))
          (∑ a ∈ Ioc U u, (apr a : ℂ) * ∑ b ∈ (Ioc U u).filter (fun b => a * b ≤ u), (Λ b : ℂ) * g (a * b))
      have h2 := norm_sub_le (∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m + ∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
            ∑ b ∈ Icc 1 (u / a), (Real.log (b : ℝ) : ℂ) * g (a * b) - ∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (u / a), g (a * b))
          (∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (u / a), g (a * b))
      have h3 := norm_sub_le (∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m + ∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
            ∑ b ∈ Icc 1 (u / a), (Real.log (b : ℝ) : ℂ) * g (a * b))
          (∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (u / a), g (a * b))
      have h4 := norm_add_le (∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m)
          (∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) * ∑ b ∈ Icc 1 (u / a), (Real.log (b : ℝ) : ℂ) * g (a * b))
      linarith
    refine htri.trans ?_
    have hL37 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 7 := pow_le_pow_right₀ hL1' (by norm_num)
    have h1R6 : (1 : ℝ) ≤ (R : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hR1)
    have hP1' : (2 : ℝ) ^ L * (L : ℝ) ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L) ≤
        (2 : ℝ) ^ L * (L : ℝ) ^ 7 * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
      calc _ = (2 : ℝ) ^ L * (L : ℝ) ^ 7 * (1 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by ring
        _ ≤ _ := by gcongr
    have hP234 : 20 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) ≤
        20 * (2 : ℝ) ^ L * (L : ℝ) ^ 7 * ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
      calc 20 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L))
          ≤ 20 * (2 : ℝ) ^ L * (L : ℝ) ^ 7 * (1 * Real.exp (-0.004 * (L : ℝ) ^ κ) + 1 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
            rw [one_mul, one_mul]; gcongr
        _ ≤ _ := by gcongr
    simp only [M_u]
    have hnn1 : 0 ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 7 * ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ)) := by positivity
    have hnn2 : 0 ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 7 * (1 / (R : ℝ) ^ 4) := by positivity
    have hnn3 : 0 ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 7 * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by positivity
    linarith
  rw [hHbot_eq]
  have hps := partial_summation_eC x (fun m => (Λ m : ℂ) * g m) β hMu_nn hSu_bound
  have hfac : 1 + 7 * (x : ℝ) * |β| ≤ 8 * (R : ℝ) := by
    have hxR : (x : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hx_le
    have hxβ : (x : ℝ) * |β| ≤ (R : ℝ) := by
      calc (x : ℝ) * |β| ≤ (2 : ℝ) ^ L * ((R : ℝ) / (2 : ℝ) ^ L) := mul_le_mul hxR hβ_le (abs_nonneg _) (by positivity)
        _ = (R : ℝ) := by field_simp
    have hR1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    linarith
  calc ‖∑ m ∈ Icc 1 x, (Λ m : ℂ) * g m * eC (β * m)‖
      ≤ (1 + 7 * (x : ℝ) * |β|) * M_u := hps
    _ ≤ (8 * (R : ℝ)) * M_u := mul_le_mul_of_nonneg_right hfac hMu_nn
    _ = 4000 * (2 : ℝ) ^ L * (L : ℝ) ^ 7 *
        ((R : ℝ) ^ 7 * Real.exp (-0.004 * (L : ℝ) ^ κ) + 1 / (R : ℝ) ^ 3 + (R : ℝ) ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
        simp only [M_u]; field_simp; ring
    _ ≤ (2 : ℝ) ^ L * (100000 * (L : ℝ) ^ 10 * (R : ℝ) ^ 7 * Real.exp (-0.004 * (L : ℝ) ^ κ) +
        100000 * (L : ℝ) ^ 10 / (R : ℝ) ^ 3 +
        100000 * (L : ℝ) ^ 10 * (R : ℝ) ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
        have hL710 : (L : ℝ) ^ 7 ≤ (L : ℝ) ^ 10 := pow_le_pow_right₀ hL1' (by norm_num)
        have h1 : 4000 * (L : ℝ) ^ 7 ≤ 100000 * (L : ℝ) ^ 10 := by
          linarith only [hL710, show (0 : ℝ) ≤ (L : ℝ) ^ 10 by positivity]
        have ha : 4000 * (2 : ℝ) ^ L * (L : ℝ) ^ 7 * ((R : ℝ) ^ 7 * Real.exp (-0.004 * (L : ℝ) ^ κ)) ≤
            (2 : ℝ) ^ L * (100000 * (L : ℝ) ^ 10 * (R : ℝ) ^ 7 * Real.exp (-0.004 * (L : ℝ) ^ κ)) := by
          have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (2 : ℝ) ^ L * ((R : ℝ) ^ 7 * Real.exp (-0.004 * (L : ℝ) ^ κ)) by positivity)
          linarith
        have hb : 4000 * (2 : ℝ) ^ L * (L : ℝ) ^ 7 * (1 / (R : ℝ) ^ 3) ≤
            (2 : ℝ) ^ L * (100000 * (L : ℝ) ^ 10 / (R : ℝ) ^ 3) := by
          have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (2 : ℝ) ^ L * (1 / (R : ℝ) ^ 3) by positivity)
          ring_nf at this ⊢; linarith
        have hc : 4000 * (2 : ℝ) ^ L * (L : ℝ) ^ 7 * ((R : ℝ) ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) ≤
            (2 : ℝ) ^ L * (100000 * (L : ℝ) ^ 10 * (R : ℝ) ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
          have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (2 : ℝ) ^ L * ((R : ℝ) ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) by positivity)
          linarith
        linarith
    _ ≤ (2 : ℝ) ^ L * (3 * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith [hA1, hA2, hA3]
    _ ≤ (2 * (n : ℝ)) * (3 * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2))) :=
        mul_le_mul_of_nonneg_right h2L_le_2n (by positivity)
    _ ≤ 1000 * (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) := by
        have hnn : 0 ≤ (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) := by positivity
        linarith only [hnn]

/-- **Explicit Proposition `pvcc-prop:hbot` at `κ = 1/20` and `ln L ≥ 2.30 × 10⁸`**:
Unconditionally, for all `L` with `230 * 10^6 ≤ Real.log L`, `n ∈ [2^{L-1}, 2^L)`,
`t ∈ [0.26 L, 0.35 L]` with `T(n; [0, t - 1)) ≥ (1/2) L^{1/20}`, and all `ϑ : ℝ`,
`‖HbotSum n t ϑ‖ ≤ 100000 * n * exp(-(1/4) L^{1/40})`. -/
theorem propHbot_explicit {L n t : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L)
    (hyp : HbotHyp (1 / 20) L n t) (ϑ : ℝ) :
    ‖HbotSum n t ϑ‖ ≤ 100000 * (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ ((1 / 20 : ℝ) / 2)) := by
  obtain ⟨b, r, hd⟩ := dirichlet_data L t ϑ
  by_cases hM : Major (1 / 20) L t ϑ b r
  · refine (hbotRegime2_explicit hlogL hyp ϑ b r hd hM).trans ?_
    have hnn : 0 ≤ (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ ((1 / 20 : ℝ) / 2)) := by positivity
    linarith
  · exact hbotRegime1_explicit hlogL hyp ϑ b r hd hM

#print axioms propHbot_explicit

end DigitSums.D8Sec8Row5Hbot
