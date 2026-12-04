/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Paper D8 §3 (`sec:wgZ`):
- Lemma `lem:wgWP` (Lemma 3.6, window-pair cancellation for odd moduli, uniform in ALL `n < 2^L`,
  no transition-count dependence, via a two-step carry-transfer bound `S_{j+2} ≤ 4 κ_wp S_j`).
- Theorem `thm:wgZ` (`D8Interfaces.ThmZ`): `S_n(α) = 2 ∑_{1 ≤ m < n, m odd} e(α D(m)) + O_{K,A}(n L^{-A})`
  uniformly in `n` and `|α| ≤ K √(ln L / L)`, proved from published inputs only:
  `P6` (MTW Prop. 4.6), `FL` (IK Lemma 6.3), `P7` (Mertens), `NoRealZeroSmallConductor`, and
  `LandauPageComplex` (McCurley 1984, Thm. 1).
-/
import Mathlib
import DigitSums.D8Interfaces
import DigitSums.D8RowResidual4
import DigitSums.D8TheoremRpoly13

set_option autoImplicit false

namespace DigitSums.D8TheoremZProof

open Finset Real Complex DigitSums
open DigitSums.D8Coverage (InRange)
open DigitSums.D8Interfaces (e Lof Dn ThmZ)
open DigitSums.D8TheoremRpoly7 (Ucls Ucls_zero norm_Ucls_step kap kap_nonneg kap_le_two kap_eq_cos
  okb Yk cind cind_le bit_le_one')
open DigitSums.D8TheoremRpoly8 (blk_identity sum_blocks_le okb_one_one good_in_window I1_FL')
open DigitSums.D8TheoremRpoly9 (cf char_expand norm_cf_le coprime_of_cf_ne abel_le fβ fβ_nonneg
  fβ_anti fβ_zero)
open DigitSums.D8TheoremRpoly12 (master)
open ArithmeticFunction

/-! ## Part 1: Two-step window-pair carry transfer (`lem:wgWP`, uniform in all `n < 2^L`) -/

/-- `Scls j = ‖U_j(0)‖ + ‖U_j(1)‖`, the L¹ norm of the two-state carry vector. -/
noncomputable def Scls (n R σ : ℕ) (θ α : ℝ) (j : ℕ) : ℝ :=
  ‖Ucls n R σ θ α j 0‖ + ‖Ucls n R σ θ α j 1‖

lemma Scls_nonneg (n R σ : ℕ) (θ α : ℝ) (j : ℕ) : 0 ≤ Scls n R σ θ α j :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

lemma Scls_zero (n R σ : ℕ) (θ α : ℝ) : Scls n R σ θ α 0 = 1 := by
  unfold Scls
  rw [Ucls_zero, Ucls_zero]
  simp

lemma Scls_eq_free_stuck (n R σ : ℕ) (θ α : ℝ) (j : ℕ) :
    Scls n R σ θ α j = ‖Ucls n R σ θ α j (bit n j)‖ + ‖Ucls n R σ θ α j (1 - bit n j)‖ := by
  unfold Scls
  have hb := bit_le_one' n j
  rcases (by omega : bit n j = 0 ∨ bit n j = 1) with h | h <;> rw [h] <;> simp [add_comm]

/-- Single-step trivial bound: `S_{j+1} ≤ 2 S_j`. -/
theorem Scls_step (n R σ : ℕ) (θ α : ℝ) (j : ℕ) :
    Scls n R σ θ α (j + 1) ≤ 2 * Scls n R σ θ α j := by
  set nb := bit n j with hnb
  have hnb1 : nb ≤ 1 := bit_le_one' n j
  have hfree := norm_Ucls_step n R σ θ α j nb
  have hstuck := norm_Ucls_step n R σ θ α j (1 - nb)
  rw [if_neg (by omega), zero_mul, add_zero] at hfree
  rw [if_pos rfl] at hstuck
  have hS1 : Scls n R σ θ α (j + 1) =
      ‖Ucls n R σ θ α (j + 1) nb‖ + ‖Ucls n R σ θ α (j + 1) (1 - nb)‖ := by
    unfold Scls
    rcases (by omega : nb = 0 ∨ nb = 1) with h | h <;> rw [h] <;> simp [add_comm]
  rw [hS1, Scls_eq_free_stuck]
  have hκ2 := kap_le_two n R σ θ α j
  have hB0 : 0 ≤ ‖Ucls n R σ θ α j (1 - nb)‖ := norm_nonneg _
  nlinarith

/-- Iterated single-step bound: `S_{j + m} ≤ 2^m S_j`. -/
theorem Scls_add_le (n R σ : ℕ) (θ α : ℝ) (j : ℕ) :
    ∀ m : ℕ, Scls n R σ θ α (j + m) ≤ 2 ^ m * Scls n R σ θ α j
  | 0 => by simp
  | m + 1 => by
    rw [show j + (m + 1) = (j + m) + 1 by ring, pow_succ']
    calc Scls n R σ θ α ((j + m) + 1) ≤ 2 * Scls n R σ θ α (j + m) := Scls_step _ _ _ _ _ _
      _ ≤ 2 * (2 ^ m * Scls n R σ θ α j) := mul_le_mul_of_nonneg_left (Scls_add_le n R σ θ α j m) (by norm_num)
      _ = 2 * 2 ^ m * Scls n R σ θ α j := by ring

/-- **Two-step window-pair contraction** (works identically whether or not `n` has a transition
between `j` and `j + 1`!): if `κ_j ≤ 2ρ` and `κ_{j+1} ≤ 2ρ` with `0 ≤ ρ ≤ 1`, then
`S_{j+2} ≤ 4 * ((1 + ρ) / 2) * S_j`. -/
theorem Scls_two_step (n R σ : ℕ) (θ α : ℝ) (j : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h1 : kap n R σ θ α j ≤ 2 * ρ) (h2 : kap n R σ θ α (j + 1) ≤ 2 * ρ) :
    Scls n R σ θ α (j + 2) ≤ 4 * ((1 + ρ) / 2) * Scls n R σ θ α j := by
  set nb := bit n j with hnb
  set nb' := bit n (j + 1) with hnb'
  have hnb1 : nb ≤ 1 := bit_le_one' n j
  have hnb'1 : nb' ≤ 1 := bit_le_one' n (j + 1)
  set A := ‖Ucls n R σ θ α j nb‖
  set B := ‖Ucls n R σ θ α j (1 - nb)‖
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := norm_nonneg _
  have hf1 : ‖Ucls n R σ θ α (j + 1) nb‖ ≤ A := by
    have := norm_Ucls_step n R σ θ α j nb
    rw [← hnb, ite_eq_right (by omega), zero_mul, add_zero] at this
    exact this
  have hs1 : ‖Ucls n R σ θ α (j + 1) (1 - nb)‖ ≤ A + kap n R σ θ α j * B := by
    have := norm_Ucls_step n R σ θ α j (1 - nb)
    rw [← hnb, ite_eq_left rfl] at this
    exact this
  have hf2 : ‖Ucls n R σ θ α (j + 2) nb'‖ ≤ ‖Ucls n R σ θ α (j + 1) nb'‖ := by
    have := norm_Ucls_step n R σ θ α (j + 1) nb'
    rw [← hnb', ite_eq_right (by omega), zero_mul, add_zero] at this
    exact this
  have hs2 : ‖Ucls n R σ θ α (j + 2) (1 - nb')‖ ≤
      ‖Ucls n R σ θ α (j + 1) nb'‖ + kap n R σ θ α (j + 1) * ‖Ucls n R σ θ α (j + 1) (1 - nb')‖ := by
    have := norm_Ucls_step n R σ θ α (j + 1) (1 - nb')
    rw [← hnb', ite_eq_left rfl] at this
    exact this
  have hS2 : Scls n R σ θ α (j + 2) =
      ‖Ucls n R σ θ α (j + 2) nb'‖ + ‖Ucls n R σ θ α (j + 2) (1 - nb')‖ := by
    unfold Scls
    rcases (by omega : nb' = 0 ∨ nb' = 1) with h | h <;> rw [h] <;> simp [add_comm]
  rw [hS2, Scls_eq_free_stuck, ← hnb]
  have hκ1_0 := kap_nonneg n R σ θ α j
  have hκ2_0 := kap_nonneg n R σ θ α (j + 1)
  have hstep1 : ‖Ucls n R σ θ α (j + 2) nb'‖ + ‖Ucls n R σ θ α (j + 2) (1 - nb')‖ ≤
      2 * ‖Ucls n R σ θ α (j + 1) nb'‖ + kap n R σ θ α (j + 1) * ‖Ucls n R σ θ α (j + 1) (1 - nb')‖ := by
    linarith
  have h1' : ‖Ucls n R σ θ α (j + 1) (1 - nb)‖ ≤ A + (2 * ρ) * B := by nlinarith
  change ‖Ucls n R σ θ α (j + 2) nb'‖ + ‖Ucls n R σ θ α (j + 2) (1 - nb')‖ ≤
      4 * ((1 + ρ) / 2) * (A + B)
  by_cases hsame : nb' = nb
  · rw [hsame] at hstep1 ⊢
    have h2' : kap n R σ θ α (j + 1) * ‖Ucls n R σ θ α (j + 1) (1 - nb)‖ ≤
        (2 * ρ) * (A + (2 * ρ) * B) :=
      mul_le_mul h2 h1' (norm_nonneg _) (by positivity)
    have hρB : 4 * ρ ^ 2 * B ≤ 2 * (1 + ρ) * B := by
      have hρ2 : 4 * ρ ^ 2 ≤ 2 * (1 + ρ) := by nlinarith
      exact mul_le_mul_of_nonneg_right hρ2 hB0
    linarith only [hstep1, hf1, h2', hρB]
  · have hflip : nb' = 1 - nb := by omega
    have hflip'' : 1 - (1 - nb) = nb := by omega
    rw [hflip, hflip''] at hstep1 ⊢
    have h2' : kap n R σ θ α (j + 1) * ‖Ucls n R σ θ α (j + 1) nb‖ ≤ (2 * ρ) * A :=
      mul_le_mul h2 hf1 (norm_nonneg _) (by positivity)
    have hρB : 4 * ρ * B ≤ 2 * (1 + ρ) * B := by
      have hρ2 : 4 * ρ ≤ 2 * (1 + ρ) := by linarith
      exact mul_le_mul_of_nonneg_right hρ2 hB0
    linarith only [hstep1, h1', h2', hρB]

/-- Block sum bounded by `Scls k`. -/
theorem block_sum_le_Scls (n R σ : ℕ) (θ α : ℝ) (k : ℕ) (h : ℕ → ℝ) :
    ‖∑ u ∈ range (2 ^ k), if okb R σ k u then
        ee (θ * u + α * ((Yk n k u : ℝ) + h (cind n u k))) else 0‖ ≤
      Scls n R σ θ α k := by
  have hsplit : ∑ u ∈ range (2 ^ k), (if okb R σ k u then
        ee (θ * u + α * ((Yk n k u : ℝ) + h (cind n u k))) else 0) =
      ee (α * h 0) * Ucls n R σ θ α k 0 + ee (α * h 1) * Ucls n R σ θ α k 1 := by
    unfold Ucls
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    have hc := cind_le n u k
    by_cases hok : okb R σ k u
    · rw [if_pos hok]
      rcases (by omega : cind n u k = 0 ∨ cind n u k = 1) with h1 | h1
      · rw [if_pos ⟨hok, h1⟩, if_neg (fun h' => by omega), h1, mul_zero, add_zero, ← ee_add]
        congr 1; ring
      · rw [if_neg (fun h' => by omega), if_pos ⟨hok, h1⟩, h1, mul_zero, zero_add, ← ee_add]
        congr 1; ring
    · rw [if_neg hok, if_neg (fun h' => hok h'.1), if_neg (fun h' => hok h'.1)]; simp
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_ee, norm_ee, one_mul, one_mul]
  rfl

/-- Window-pair contraction constant `ρ_wp = cos(π / 10)` and `κ_wp = (1 + cos(π / 10)) / 2`. -/
noncomputable def rhoWP : ℝ := Real.cos (Real.pi / 10)
noncomputable def kappaWP : ℝ := (1 + rhoWP) / 2

lemma rhoWP_nonneg : 0 ≤ rhoWP :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

lemma rhoWP_le_one : rhoWP ≤ 1 := Real.cos_le_one _

lemma rhoWP_le : rhoWP ≤ 0.96 := by
  have hsq : rhoWP ^ 2 ≤ 0.96 ^ 2 := by
    have hcos2 : Real.cos (Real.pi / 5) = 2 * rhoWP ^ 2 - 1 := by
      unfold rhoWP
      rw [show Real.pi / 5 = 2 * (Real.pi / 10) by ring, Real.cos_two_mul]
    have h5 := DigitSums.D8TheoremRpoly12.cos_pi_div_five_le
    linarith
  nlinarith [rhoWP_nonneg]

lemma kappaWP_nonneg : 0 ≤ kappaWP := by unfold kappaWP; linarith [rhoWP_nonneg]

lemma kappaWP_le_one : kappaWP ≤ 1 := by unfold kappaWP; linarith [rhoWP_le_one]

lemma kappaWP_le : kappaWP ≤ 0.98 := by unfold kappaWP; linarith [rhoWP_le]

lemma kappaWP_pow_le (m : ℕ) : kappaWP ^ m ≤ Real.exp (-(0.02 * m)) := by
  have hpos : 0 < kappaWP := by unfold kappaWP; linarith [rhoWP_nonneg]
  have hlog : Real.log kappaWP ≤ -0.02 := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith [kappaWP_le]
  rw [← Real.exp_log (pow_pos hpos m), Real.log_pow]
  apply Real.exp_le_exp.2
  have : (0 : ℝ) ≤ m := by positivity
  nlinarith

lemma dnorm_two_mul_le (x : ℝ) : dnorm (2 * x) ≤ 2 * dnorm x := by
  have h := dnorm_add_le x x
  rw [show x + x = 2 * x by ring] at h
  linarith

/-- In every window `[j, j + B + 1)` (with `d` odd, `d ∤ c`, `d ≤ 2^B`), there is a consecutive
pair `(p, p + 1)` with `p ∈ [j, j + B)` such that `‖(c/d) 2^p‖ ≥ 1/8` and `‖(c/d) 2^{p+1}‖ ≥ 1/8`. -/
lemma pair_in_window {d : ℕ} (hd : Odd d) {c : ℤ} (hc : ¬ (d : ℤ) ∣ c) {B : ℕ}
    (hB : d ≤ 2 ^ B) (j : ℕ) :
    ∃ p ∈ Ico j (j + B),
      1 / 8 ≤ dnorm ((c : ℝ) / d * 2 ^ p) ∧ 1 / 8 ≤ dnorm ((c : ℝ) / d * 2 ^ (p + 1)) := by
  obtain ⟨i, hi, hgood⟩ := good_in_window hd hc hB (j + 1)
  rw [mem_Ico] at hi
  refine ⟨i - 1, mem_Ico.2 ⟨by omega, by omega⟩, ?_, ?_⟩
  · have h2 : dnorm ((c : ℝ) / d * 2 ^ i) ≤ 2 * dnorm ((c : ℝ) / d * 2 ^ (i - 1)) := by
      have heq : (c : ℝ) / d * 2 ^ i = 2 * ((c : ℝ) / d * 2 ^ (i - 1)) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
        ring
      rw [heq]; exact dnorm_two_mul_le _
    linarith
  · rw [show i - 1 + 1 = i by omega]; linarith

/-- At a pair position with `‖x‖ ≥ 1/8` and `‖y‖ ≤ 1/50`: `|cos π(x + y)| ≤ cos(π / 10)`. -/
lemma cos_wp_le {x y : ℝ} (hx : 1 / 8 ≤ dnorm x) (hy : dnorm y ≤ 1 / 50) :
    |Real.cos (Real.pi * (x + y))| ≤ rhoWP := by
  have h : 1 / 10 ≤ dnorm (x + y) := by
    have := dnorm_add_le (x + y) (-y)
    rw [add_neg_cancel_right, dnorm_neg] at this
    linarith
  have := abs_cos_le_cos_of_dnorm (v := x + y) (a := 1 / 10) (by norm_num) h
  rwa [show Real.pi * (1 / 10) = Real.pi / 10 by ring] at this

/-- Across one window `[j, j + B + 1)` with `j ≥ R + e`, `S_{j + B + 1} ≤ 2^{B+1} κ_wp S_j`. -/
theorem Scls_window_step {n R σ e B : ℕ} {θ α : ℝ} {c : ℤ} {D : ℕ}
    (hD : Odd D) (hc : ¬ (D : ℤ) ∣ c) (hθ : θ * 2 ^ e = (c : ℝ) / D) (hB : D ≤ 2 ^ B)
    (hα : dnorm (2 * α) ≤ 1 / 50) {j : ℕ} (hj : R + e ≤ j) :
    Scls n R σ θ α (j + (B + 1)) ≤ 2 ^ (B + 1) * kappaWP * Scls n R σ θ α j := by
  obtain ⟨q, hq, hq1, hq2⟩ := pair_in_window hD hc hB (j - e)
  rw [mem_Ico] at hq
  set p := q + e
  have hp1 : j ≤ p := by omega
  have hp2 : p + 2 ≤ j + (B + 1) := by omega
  have hRp : R ≤ p := by omega
  have hkap1 : kap n R σ θ α p ≤ 2 * rhoWP := by
    rw [kap_eq_cos hRp]
    have hθp : θ * 2 ^ p = (c : ℝ) / D * 2 ^ q := by
      rw [show p = e + q by omega, pow_add, ← mul_assoc, hθ]
    rw [hθp]
    exact mul_le_mul_of_nonneg_left (cos_wp_le hq1 hα) (by norm_num)
  have hkap2 : kap n R σ θ α (p + 1) ≤ 2 * rhoWP := by
    rw [kap_eq_cos (by omega : R ≤ p + 1)]
    have hθp : θ * 2 ^ (p + 1) = (c : ℝ) / D * 2 ^ (q + 1) := by
      rw [show p + 1 = e + (q + 1) by omega, pow_add, ← mul_assoc, hθ]
    rw [hθp]
    exact mul_le_mul_of_nonneg_left (cos_wp_le hq2 hα) (by norm_num)
  have s1 := Scls_add_le n R σ θ α j (p - j)
  rw [show j + (p - j) = p by omega] at s1
  have s2 := Scls_two_step n R σ θ α p rhoWP_nonneg rhoWP_le_one hkap1 hkap2
  have s3 := Scls_add_le n R σ θ α (p + 2) (j + (B + 1) - (p + 2))
  rw [show p + 2 + (j + (B + 1) - (p + 2)) = j + (B + 1) by omega] at s3
  have hexp : (2 : ℝ) ^ (j + (B + 1) - (p + 2)) * 4 * (2 : ℝ) ^ (p - j) = (2 : ℝ) ^ (B + 1) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, mul_assoc, ← pow_add, ← pow_add]
    congr 1; omega
  calc Scls n R σ θ α (j + (B + 1))
      ≤ 2 ^ (j + (B + 1) - (p + 2)) * Scls n R σ θ α (p + 2) := s3
    _ ≤ 2 ^ (j + (B + 1) - (p + 2)) * (4 * kappaWP * Scls n R σ θ α p) :=
        mul_le_mul_of_nonneg_left s2 (by positivity)
    _ ≤ 2 ^ (j + (B + 1) - (p + 2)) * (4 * kappaWP * (2 ^ (p - j) * Scls n R σ θ α j)) := by
        gcongr; exact mul_nonneg (by norm_num) kappaWP_nonneg
    _ = (2 ^ (j + (B + 1) - (p + 2)) * 4 * 2 ^ (p - j)) * kappaWP * Scls n R σ θ α j := by ring
    _ = 2 ^ (B + 1) * kappaWP * Scls n R σ θ α j := by rw [hexp]

/-- Across `m` windows starting at `R + e`: `S_{R + e + m(B+1)} ≤ 2^{R + e + m(B+1)} κ_wp^m`. -/
theorem Scls_windows_le {n R σ e B : ℕ} {θ α : ℝ} {c : ℤ} {D : ℕ}
    (hD : Odd D) (hc : ¬ (D : ℤ) ∣ c) (hθ : θ * 2 ^ e = (c : ℝ) / D) (hB : D ≤ 2 ^ B)
    (hα : dnorm (2 * α) ≤ 1 / 50) :
    ∀ m : ℕ, Scls n R σ θ α (R + e + m * (B + 1)) ≤
      2 ^ (R + e + m * (B + 1)) * kappaWP ^ m
  | 0 => by
    simp only [zero_mul, add_zero, pow_zero, mul_one]
    have h := Scls_add_le n R σ θ α 0 (R + e)
    rw [zero_add, Scls_zero, mul_one] at h
    exact h
  | m + 1 => by
    have ih := Scls_windows_le (n := n) (R := R) (σ := σ) hD hc hθ hB hα m
    have hstep := Scls_window_step (n := n) (R := R) (σ := σ) hD hc hθ hB hα
      (j := R + e + m * (B + 1)) (by omega)
    rw [show R + e + (m + 1) * (B + 1) = (R + e + m * (B + 1)) + (B + 1) by ring]
    calc Scls n R σ θ α (R + e + m * (B + 1) + (B + 1))
        ≤ 2 ^ (B + 1) * kappaWP * Scls n R σ θ α (R + e + m * (B + 1)) := hstep
      _ ≤ 2 ^ (B + 1) * kappaWP * (2 ^ (R + e + m * (B + 1)) * kappaWP ^ m) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg (by positivity) kappaWP_nonneg)
      _ = 2 ^ (R + e + m * (B + 1) + (B + 1)) * kappaWP ^ (m + 1) := by
          rw [pow_add, pow_succ']; ring

/-- For any `k`: `S_k ≤ 2^k κ_wp^{(k - R - e)/(B + 1)}`. -/
theorem Scls_le_wp {n R σ e B : ℕ} {θ α : ℝ} {c : ℤ} {D : ℕ}
    (hD : Odd D) (hc : ¬ (D : ℤ) ∣ c) (hθ : θ * 2 ^ e = (c : ℝ) / D) (hB : D ≤ 2 ^ B)
    (hα : dnorm (2 * α) ≤ 1 / 50) (k : ℕ) :
    Scls n R σ θ α k ≤ 2 ^ k * kappaWP ^ ((k - R - e) / (B + 1)) := by
  by_cases hk : R + e ≤ k
  · set m := (k - R - e) / (B + 1)
    have hm : R + e + m * (B + 1) ≤ k := by
      have h1 : m * (B + 1) ≤ k - R - e := Nat.div_mul_le_self (k - R - e) (B + 1)
      omega
    have h1 := Scls_add_le n R σ θ α (R + e + m * (B + 1)) (k - (R + e + m * (B + 1)))
    rw [show R + e + m * (B + 1) + (k - (R + e + m * (B + 1))) = k by omega] at h1
    have h2 := Scls_windows_le (n := n) (R := R) (σ := σ) hD hc hθ hB hα m
    calc Scls n R σ θ α k
        ≤ 2 ^ (k - (R + e + m * (B + 1))) * Scls n R σ θ α (R + e + m * (B + 1)) := h1
      _ ≤ 2 ^ (k - (R + e + m * (B + 1))) * (2 ^ (R + e + m * (B + 1)) * kappaWP ^ m) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 ^ k * kappaWP ^ m := by
          rw [← mul_assoc, ← pow_add, show k - (R + e + m * (B + 1)) + (R + e + m * (B + 1)) = k by omega]
  · have hm : (k - R - e) / (B + 1) = 0 := by
      have : k - R - e = 0 := by omega
      rw [this, Nat.zero_div]
    rw [hm, pow_zero, mul_one]
    have h := Scls_add_le n R σ θ α 0 k
    rwa [zero_add, Scls_zero, mul_one] at h

/-- **Lemma `lem:wgWP` (Lemma 3.6, odd-modulus dyadic sum bound, uniform in all `n < 2^L`)**:
for `t ≤ n < 2^L`, `θ * 2^e = c / D` with `D` odd, `D ∤ c`, `D ≤ 2^B`, `‖2α‖ ≤ 1/50`, `k* ≥ 1`:
`|∑_{m < t odd} e(θ m) e(α D(m))| ≤ 2^{k*} + L * 2^L * κ_wp^{(k* - 1 - e)/(B + 1)}`. -/
noncomputable def DeltaWP (L kstar B e : ℕ) : ℝ :=
  2 ^ kstar + L * 2 ^ L * kappaWP ^ ((kstar - 1 - e) / (B + 1))

lemma DeltaWP_nonneg (L kstar B e : ℕ) : 0 ≤ DeltaWP L kstar B e := by
  unfold DeltaWP
  have := kappaWP_nonneg
  positivity

lemma DeltaWP_mono {L kstar B e e' : ℕ} (h : e ≤ e') :
    DeltaWP L kstar B e ≤ DeltaWP L kstar B e' := by
  unfold DeltaWP
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one kappaWP_nonneg
    kappaWP_le_one (Nat.div_le_div_right (Nat.sub_le_sub_left h _))) (by positivity))

set_option maxHeartbeats 800000 in
theorem odd_block_wp_le {n L k q e B : ℕ} (hn : n < 2 ^ L) (hk : 1 ≤ k) (hq : 2 ^ k * (q + 1) ≤ n)
    {θ α : ℝ} {c : ℤ} {D : ℕ} (hD : Odd D) (hc : ¬ (D : ℤ) ∣ c) (hθ : θ * 2 ^ e = (c : ℝ) / D)
    (hB : D ≤ 2 ^ B) (hα : dnorm (2 * α) ≤ 1 / 50) :
    ‖∑ u ∈ range (2 ^ k), (if (2 ^ k * q + u) % 2 = 1 then
        ee (θ * (2 ^ k * q + u : ℕ)) * ee (α * D8TheoremRpoly4.Dr n (2 ^ k * q + u)) else 0)‖ ≤
      2 ^ k * kappaWP ^ ((k - 1 - e) / (B + 1)) := by
  have hkL : k < L := by
    by_contra h
    have : 2 ^ L ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith [Nat.one_le_two_pow (n := k)]
  have hrw : ∀ u ∈ range (2 ^ k), (if (2 ^ k * q + u) % 2 = 1 then
      ee (θ * (2 ^ k * q + u : ℕ)) * ee (α * D8TheoremRpoly4.Dr n (2 ^ k * q + u)) else 0) =
      ee (θ * (2 ^ k * q : ℕ)) * (if okb 1 1 k u then
        ee (θ * u + α * ((Yk n k u : ℝ) + (D8TheoremRpoly8.hblk n L k q (cind n u k) : ℝ))) else 0) := by
    intro u hu
    have hu' : u < 2 ^ k := mem_range.1 hu
    have hodd : (2 ^ k * q + u) % 2 = u % 2 := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
      rw [this, mul_assoc]; omega
    by_cases h : u % 2 = 1
    · rw [if_pos (by rw [hodd]; exact h), if_pos ((okb_one_one hk).2 h)]
      have hid := blk_identity hkL hn hu' (by rw [add_comm]; nlinarith)
      rw [← ee_add, ← ee_add]
      refine congrArg ee ?_
      unfold D8TheoremRpoly4.Dr
      rw [show 2 ^ k * q + u = u + 2 ^ k * q by ring]
      have : ((s (u + 2 ^ k * q) : ℝ) - s (n - (u + 2 ^ k * q))) =
          ((Yk n k u + D8TheoremRpoly8.hblk n L k q (cind n u k) : ℤ) : ℝ) := by exact_mod_cast hid
      rw [this]; push_cast; ring
    · rw [if_neg (by rw [hodd]; exact h), if_neg (fun h' => h ((okb_one_one hk).1 h')), mul_zero]
  rw [sum_congr rfl hrw, ← mul_sum, norm_mul, norm_ee, one_mul]
  exact (block_sum_le_Scls n 1 1 θ α k (fun c => (D8TheoremRpoly8.hblk n L k q c : ℝ))).trans
    (Scls_le_wp (n := n) (R := 1) (σ := 1) hD hc hθ hB hα k)

/-- **Lemma `lem:wgWP` (Lemma 3.6)** in the general twisted-sum form needed for both `I₁` and `I₂`. -/
theorem dec_odd_wp_gen {n L t : ℕ} (hn : n < 2 ^ L) (ht : t ≤ n) (θ : ℝ) (e : ℕ) {c : ℤ} {D : ℕ}
    (hD : Odd D) (hc : ¬ (D : ℤ) ∣ c) (hθ : θ * 2 ^ e = (c : ℝ) / D) {B : ℕ} (hB : D ≤ 2 ^ B)
    {α : ℝ} (hα : dnorm (2 * α) ≤ 1 / 50) {kstar : ℕ} (hks : 1 ≤ kstar) :
    ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1),
        ee (θ * m) * ee (α * D8TheoremRpoly4.Dr n m)‖ ≤
      DeltaWP L kstar B e := by
  set g : ℕ → ℂ := fun m => if m % 2 = 1 then
    ee (θ * (m : ℕ)) * ee (α * D8TheoremRpoly4.Dr n m) else 0 with hg
  set β : ℕ → ℝ := fun k => if k < kstar then 2 ^ k else 2 ^ k * kappaWP ^ ((k - 1 - e) / (B + 1))
    with hβdef
  have hβ : ∀ k, 0 ≤ β k := fun k => by
    simp only [hβdef]; split_ifs
    · positivity
    · exact mul_nonneg (by positivity) (pow_nonneg kappaWP_nonneg _)
  have H : ∀ k q, 2 ^ k * (q + 1) ≤ t → ‖∑ u ∈ range (2 ^ k), g (2 ^ k * q + u)‖ ≤ β k := by
    intro k q hq
    simp only [hβdef]
    split_ifs with hk
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ u ∈ range (2 ^ k), ‖g (2 ^ k * q + u)‖ ≤ ∑ _u ∈ range (2 ^ k), (1 : ℝ) :=
            sum_le_sum fun u _ => by
              simp only [hg]; split_ifs
              · rw [norm_mul, norm_ee, norm_ee, one_mul]
              · simp
        _ = 2 ^ k := by simp
    · exact odd_block_wp_le hn (by omega) (by omega) hD hc hθ hB hα
  have hmain := sum_blocks_le g β hβ t H L 0 t (by omega) (by simp)
  have heq : ∑ m ∈ (range t).filter (fun m => m % 2 = 1),
      ee (θ * m) * ee (α * D8TheoremRpoly4.Dr n m) = ∑ m ∈ range t, g (2 ^ L * 0 + m) := by
    rw [sum_filter]; simp [hg]
  rw [heq]
  refine hmain.trans ?_
  have hsplit : ∑ k ∈ range L, β k =
      ∑ k ∈ (range L).filter (fun k => k < kstar), (2 : ℝ) ^ k +
        ∑ k ∈ (range L).filter (fun k => kstar ≤ k),
          2 ^ k * kappaWP ^ ((k - 1 - e) / (B + 1)) := by
    simp only [hβdef]
    rw [sum_ite]
    congr 1
    congr 1
    ext k; simp only [mem_filter, not_lt]
  rw [hsplit]
  have h1 : ∑ k ∈ (range L).filter (fun k => k < kstar), (2 : ℝ) ^ k ≤ 2 ^ kstar := by
    refine le_trans ?_ (D8TheoremRpoly8.sum_two_pow_le kstar)
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
    simp only [mem_filter, mem_range] at hk ⊢; exact hk.2
  have h2 : ∑ k ∈ (range L).filter (fun k => kstar ≤ k),
      (2 : ℝ) ^ k * kappaWP ^ ((k - 1 - e) / (B + 1)) ≤
      L * 2 ^ L * kappaWP ^ ((kstar - 1 - e) / (B + 1)) := by
    have hterm : ∀ k ∈ (range L).filter (fun k => kstar ≤ k),
        (2 : ℝ) ^ k * kappaWP ^ ((k - 1 - e) / (B + 1)) ≤
        2 ^ L * kappaWP ^ ((kstar - 1 - e) / (B + 1)) := by
      intro k hk
      rw [mem_filter, mem_range] at hk
      refine mul_le_mul (pow_le_pow_right₀ (by norm_num) hk.1.le)
        (pow_le_pow_of_le_one kappaWP_nonneg kappaWP_le_one
          (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right hk.2 1) e)))
        (pow_nonneg kappaWP_nonneg _) (by positivity)
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc' : (((range L).filter (fun k => kstar ≤ k)).card : ℝ) ≤ L := by
      exact_mod_cast (card_filter_le _ _).trans (card_range L).le
    have hnn : 0 ≤ (2 : ℝ) ^ L * kappaWP ^ ((kstar - 1 - e) / (B + 1)) :=
      mul_nonneg (by positivity) (pow_nonneg kappaWP_nonneg _)
    nlinarith
  unfold DeltaWP
  linarith

/-! ## Part 2: `I₁` and `I₂` with `DeltaWP` (Steps 3–4 of Theorem Z, uniform in all `n`) -/

theorem I1_wp_complete {C₇ : ℝ} (hFL : D8TheoremRpoly.FLK C₇) (hC₇ : 0 ≤ C₇) {w : ℝ} (hw : 2 ≤ w)
    {s : ℝ} (hs : 10 ≤ s) {B : ℕ} (hB : w ^ s ≤ 2 ^ B) {n L t : ℕ} (hn : n < 2 ^ L) (ht : t ≤ n)
    {α : ℝ} (hα : dnorm (2 * α) ≤ 1 / 50) {kstar : ℕ} (hks : 1 ≤ kstar) :
    ∃ θ : ℝ, |θ| ≤ 1 ∧
      ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1),
          (if Nat.Coprime m (D8TheoremRpoly.Podd w) then (1 : ℂ) else 0) *
            ee (α * D8TheoremRpoly4.Dr n m) -
        (((1 + θ * C₇ * Real.exp (-s)) * D8TheoremRpoly.Vodd w : ℝ) : ℂ) *
          ∑ m ∈ (range t).filter (fun m => m % 2 = 1), ee (α * D8TheoremRpoly4.Dr n m)‖ ≤
      t * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) + 2 * w ^ s +
        w ^ s * DeltaWP L kstar B 0 := by
  refine I1_FL' hFL hC₇ hw hs t _ (fun m => by rw [norm_ee]) _ (DeltaWP_nonneg _ _ _ _) ?_
  intro d hd hdw b hb1 hbd
  have hdo : Odd d := Odd.of_dvd_nat (D8TheoremRpoly5.odd_Podd w) (Nat.dvd_of_mem_divisors hd)
  have hndvd : ¬ (d : ℤ) ∣ ((b : ℕ) : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  have hdB : d ≤ 2 ^ B := by
    have : (d : ℝ) ≤ 2 ^ B := hdw.trans hB
    exact_mod_cast this
  have h := dec_odd_wp_gen hn ht ((b : ℝ) / d) 0 hdo hndvd (by simp) hdB hα hks
  have heq : ∑ m ∈ (range t).filter (fun m => m % 2 = 1),
      ee ((b : ℝ) * m / d) * ee (α * D8TheoremRpoly4.Dr n m) =
      ∑ m ∈ (range t).filter (fun m => m % 2 = 1),
        ee ((b : ℝ) / d * m) * ee (α * D8TheoremRpoly4.Dr n m) := by
    refine sum_congr rfl fun m _ => by congr 2; ring
  rw [heq]; exact h

theorem siegel_twisted_wp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {e qo : ℕ} (hq : q = 2 ^ e * qo) (hqo : Odd qo) (hqo2 : 2 ≤ qo) {d : ℕ} (hd : Odd d)
    {B : ℕ} (hB : d * qo ≤ 2 ^ B) {n L t : ℕ} (hn : n < 2 ^ L) (ht : t ≤ n) {α : ℝ}
    (hα : dnorm (2 * α) ≤ 1 / 50) {kstar : ℕ} (hks : 1 ≤ kstar) :
    ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1),
        (if d ∣ m then χ (m : ZMod q) * ee (α * D8TheoremRpoly4.Dr n m) else 0)‖ ≤
      q * DeltaWP L kstar B e := by
  have hΔ := DeltaWP_nonneg L kstar B e
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  by_cases hcop : Nat.Coprime d qo
  swap
  · have hz : ∀ m, (if d ∣ m then χ (m : ZMod q) * ee (α * D8TheoremRpoly4.Dr n m) else 0) = 0 := by
      intro m
      split_ifs with hdm
      · have hnu : ¬ IsUnit (m : ZMod q) := by
          rw [ZMod.isUnit_iff_coprime]
          intro hmq
          apply hcop
          have h1 : Nat.Coprime d q := Nat.Coprime.coprime_dvd_left hdm hmq
          exact Nat.Coprime.coprime_dvd_right (by rw [hq]; exact dvd_mul_left _ _) h1
        rw [MulChar.map_nonunit _ hnu, zero_mul]
      · rfl
    simp only [hz, sum_const_zero, norm_zero]; positivity
  have hd1 : 1 ≤ d := hd.pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  set S := (range t).filter (fun m => m % 2 = 1)
  set E : ℕ → ℂ := fun m => ee (α * D8TheoremRpoly4.Dr n m)
  set Tw : ℕ → ZMod q → ℂ := fun b j =>
    ∑ m ∈ S, ee (((b : ℝ) / d + (j.val : ℝ) / q) * m) * E m with hTw
  have hexp : ∑ m ∈ S, (if d ∣ m then χ (m : ZMod q) * E m else 0) =
      (1 / (d : ℂ)) * ∑ b ∈ range d, ∑ j : ZMod q, cf χ j * Tw b j := by
    have h1 : ∀ m, (if d ∣ m then χ (m : ZMod q) * E m else 0) =
        (1 / (d : ℂ)) * ∑ b ∈ range d, ∑ j : ZMod q,
          cf χ j * (ee (((b : ℝ) / d + (j.val : ℝ) / q) * m) * E m) := by
      intro m
      have hb := D8TheoremRpoly5.sum_ee_bm hd1 m
      have : (if d ∣ m then χ (m : ZMod q) * E m else 0) =
          (1 / (d : ℂ)) * ((∑ b ∈ range d, ee ((b : ℝ) * m / d)) * (χ (m : ZMod q) * E m)) := by
        rw [hb]; split_ifs <;> field_simp <;> simp
      rw [this, char_expand χ hχ m, sum_mul]
      congr 1
      refine sum_congr rfl fun b _ => ?_
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show ((b : ℝ) / d + (j.val : ℝ) / q) * m = (b : ℝ) * m / d + (j.val : ℝ) * m / q by ring,
        ee_add]
      ring
    rw [sum_congr rfl fun m _ => h1 m, ← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [hTw, mul_sum]
  have hTwb : ∀ b ∈ range d, ∀ j : ZMod q, ‖cf χ j * Tw b j‖ ≤ DeltaWP L kstar B e := by
    intro b _ j
    by_cases hcj : cf χ j = 0
    · rw [hcj, zero_mul, norm_zero]; exact hΔ
    have hvq := coprime_of_cf_ne χ hcj
    set v := j.val
    have hDo : Odd (d * qo) := hd.mul hqo
    have hθ : ((b : ℝ) / d + (v : ℝ) / q) * 2 ^ e =
        (((b * 2 ^ e * qo + v * d : ℕ) : ℤ) : ℝ) / ((d * qo : ℕ) : ℝ) := by
      rw [hq]; push_cast
      have hqoR : (0 : ℝ) < qo := by exact_mod_cast (show 0 < qo by omega)
      field_simp
    have hndvd : ¬ ((d * qo : ℕ) : ℤ) ∣ ((b * 2 ^ e * qo + v * d : ℕ) : ℤ) := by
      rw [Int.natCast_dvd_natCast]
      intro h
      have h1 : qo ∣ b * 2 ^ e * qo + v * d := dvd_trans (dvd_mul_left qo d) h
      have h2 : qo ∣ v * d := (Nat.dvd_add_right (dvd_mul_left qo _)).1 h1
      have hvqo : Nat.Coprime v qo :=
        Nat.Coprime.coprime_dvd_right (by rw [hq]; exact dvd_mul_left _ _) hvq
      have h3 : qo ∣ d := (Nat.Coprime.symm hvqo).dvd_of_dvd_mul_left h2
      have h4 : qo ∣ 1 := by
        have := Nat.Coprime.gcd_eq_one hcop
        rw [← this]; exact Nat.dvd_gcd h3 dvd_rfl
      have := Nat.le_of_dvd one_pos h4; omega
    have hdec := dec_odd_wp_gen hn ht _ e hDo hndvd hθ hB hα hks
    rw [norm_mul]
    have := norm_cf_le χ j
    calc ‖cf χ j‖ * ‖Tw b j‖ ≤ 1 * DeltaWP L kstar B e :=
          mul_le_mul this hdec (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  rw [hexp, norm_mul]
  have hsum : ‖∑ b ∈ range d, ∑ j : ZMod q, cf χ j * Tw b j‖ ≤ d * (q * DeltaWP L kstar B e) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b ∈ range d, ‖∑ j : ZMod q, cf χ j * Tw b j‖
        ≤ ∑ _b ∈ range d, (q * DeltaWP L kstar B e) := by
          refine sum_le_sum fun b hb => (norm_sum_le _ _).trans ?_
          calc ∑ j : ZMod q, ‖cf χ j * Tw b j‖ ≤ ∑ _j : ZMod q, DeltaWP L kstar B e :=
                sum_le_sum fun j _ => hTwb b hb j
            _ = q * DeltaWP L kstar B e := by simp [ZMod.card]
      _ = d * (q * DeltaWP L kstar B e) := by simp
  rw [norm_div, norm_one, Complex.norm_natCast]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hdR]
  linarith

theorem A_wp_bound {C₇ : ℝ} (hFL : D8TheoremRpoly.FLK C₇) (hC₇ : 0 ≤ C₇) {w : ℝ} (hw : 2 ≤ w)
    {s : ℝ} (hs : 10 ≤ s) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {e qo : ℕ} (hq : q = 2 ^ e * qo) (hqo : Odd qo) (hqo2 : 2 ≤ qo) {B : ℕ}
    (hB : w ^ s * qo ≤ 2 ^ B) {n L t : ℕ} (hn : n < 2 ^ L) (ht : t ≤ n) {α : ℝ}
    (hα : dnorm (2 * α) ≤ 1 / 50) {kstar : ℕ} (hks : 1 ≤ kstar) :
    ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1),
        (if Nat.Coprime m (D8TheoremRpoly.Podd w) then (1 : ℂ) else 0) *
          (χ (m : ZMod q) * ee (α * D8TheoremRpoly4.Dr n m))‖ ≤
      t * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) + 2 * w ^ s +
        w ^ s * (q * DeltaWP L kstar B e) := by
  obtain ⟨lp, lm, hsp, hsm, hbp, hbm, hconv, ⟨θp, hθp, hp⟩, ⟨θm, hθm, hm⟩⟩ := hFL w hw s hs
  set P := D8TheoremRpoly.Podd w
  have hP : Odd P := D8TheoremRpoly5.odd_Podd w
  have hP0 : P ≠ 0 := by rintro h; rw [h] at hP; exact absurd hP (by decide)
  set S := (range t).filter (fun m => m % 2 = 1)
  set f : ℕ → ℂ := fun m => χ (m : ZMod q) * ee (α * D8TheoremRpoly4.Dr n m) with hf
  have hf1 : ∀ m, ‖f m‖ ≤ 1 := fun m => by
    simp only [hf]; rw [norm_mul, norm_ee, mul_one]; exact DirichletCharacter.norm_le_one χ _
  have hsv := D8TheoremRpoly5.sieve_error_le hP lp lm hconv t f hf1
  have hD : 0 ≤ w ^ s := Real.rpow_nonneg (by linarith) s
  have hΔ := DeltaWP_nonneg L kstar B e
  have hconvsum : ∑ m ∈ S, ((D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * f m =
      ∑ d ∈ P.divisors, ((lp d : ℝ) : ℂ) * ∑ m ∈ S, (if d ∣ m then f m else 0) := by
    have : ∀ m, ((D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * f m =
        ∑ d ∈ P.divisors, ((lp d : ℝ) : ℂ) * (if d ∣ m then f m else 0) := by
      intro m
      unfold D8TheoremRpoly.convOne
      rw [D8TheoremRpoly5.gcd_divisors hP0, sum_filter, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun d _ => ?_
      split_ifs <;> simp
    simp_rw [this]; rw [sum_comm]; simp_rw [mul_sum]
  have hmainb : ‖∑ d ∈ P.divisors, ((lp d : ℝ) : ℂ) * ∑ m ∈ S, (if d ∣ m then f m else 0)‖ ≤
      w ^ s * (q * DeltaWP L kstar B e) := by
    refine (norm_sum_le _ _).trans ?_
    have hper : ∀ d ∈ P.divisors, ‖((lp d : ℝ) : ℂ) * ∑ m ∈ S, (if d ∣ m then f m else 0)‖ ≤
        |lp d| * (q * DeltaWP L kstar B e) := by
      intro d hd
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hl : lp d = 0
      · rw [hl]; simp
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hdo : Odd d := Odd.of_dvd_nat hP (Nat.dvd_of_mem_divisors hd)
      have hdB : d * qo ≤ 2 ^ B := by
        have h1 : (d : ℝ) ≤ w ^ s := (hsp d hl).2
        have : ((d * qo : ℕ) : ℝ) ≤ 2 ^ B := by
          push_cast
          calc (d : ℝ) * qo ≤ w ^ s * qo := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ 2 ^ B := hB
        exact_mod_cast this
      exact siegel_twisted_wp χ hχ hq hqo hqo2 hdo hdB hn ht hα hks
    refine (sum_le_sum hper).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa using D8TheoremRpoly5.sum_supp_le (P := P) (w ^ s) hD lp (c := 1)
      (by norm_num) (fun d hd => (hsp d hd).2) hbp
  have hdiff : ∑ d ∈ P.divisors, (lp d - lm d) / d =
      (θp - θm) * C₇ * Real.exp (-s) * D8TheoremRpoly.Vodd w := by
    rw [show (fun d : ℕ => (lp d - lm d) / d) = fun d => lp d / d - lm d / d by
      funext d; ring, sum_sub_distrib, hp, hm]; ring
  have h1 : t / 2 * |∑ d ∈ P.divisors, (lp d - lm d) / d| ≤
      t * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) := by
    rw [hdiff, abs_mul, abs_mul, abs_mul, abs_of_nonneg hC₇, abs_of_pos (Real.exp_pos _)]
    have : |θp - θm| ≤ 2 := (abs_sub _ _).trans (by linarith)
    have ht : (0 : ℝ) ≤ t := by positivity
    have hX : 0 ≤ C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w| := by positivity
    calc (t : ℝ) / 2 * (|θp - θm| * C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|)
        = t / 2 * |θp - θm| * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) := by ring
      _ ≤ t / 2 * 2 * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) := by gcongr
      _ = _ := by ring
  have h2 : ∑ d ∈ P.divisors, |lp d - lm d| ≤ 2 * w ^ s := by
    refine D8TheoremRpoly5.sum_supp_le (w ^ s) hD (fun d => lp d - lm d) (by norm_num)
      (fun d hd => ?_) (fun d => ?_)
    · by_cases h : lp d = 0
      · have : lm d ≠ 0 := by intro h'; apply hd; simp [h, h']
        exact (hsm d this).2
      · exact (hsp d h).2
    · exact (abs_sub _ _).trans (by linarith [hbp d, hbm d])
  have hsplit : ∑ m ∈ S, (if Nat.Coprime m P then (1 : ℂ) else 0) * f m =
      ∑ m ∈ S, ((((if Nat.Coprime m P then 1 else 0 : ℝ) -
          D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * f m) +
        ∑ m ∈ S, ((D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * f m := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    split_ifs <;> push_cast <;> ring
  show ‖∑ m ∈ S, (if Nat.Coprime m P then (1 : ℂ) else 0) * f m‖ ≤ _
  rw [hsplit, hconvsum]
  refine (norm_add_le _ _).trans ?_
  linarith

theorem I2_wp_bound {C₇ : ℝ} (hFL : D8TheoremRpoly.FLK C₇) (hC₇ : 0 ≤ C₇) {w : ℝ} (hw : 2 ≤ w)
    {s : ℝ} (hs : 10 ≤ s) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {e qo : ℕ} (hq : q = 2 ^ e * qo) (hqo : Odd qo) (hqo2 : 2 ≤ qo) {B : ℕ}
    (hB : w ^ s * qo ≤ 2 ^ B) {n L : ℕ} (hn : n < 2 ^ L) {α β : ℝ} (hβ : β ≤ 1)
    (hα : dnorm (2 * α) ≤ 1 / 50) {kstar : ℕ} (hks : 1 ≤ kstar) :
    ‖D8TheoremRpoly6.I2 n w q χ β α‖ ≤
      n * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) + 2 * w ^ s +
        w ^ s * (q * DeltaWP L kstar B e) := by
  set a : ℕ → ℂ := fun m => if m % 2 = 1 then
    (if Nat.Coprime m (D8TheoremRpoly.Podd w) then (1 : ℂ) else 0) *
      (χ (m : ZMod q) * ee (α * D8TheoremRpoly4.Dr n m)) else 0 with ha
  have hI2 : D8TheoremRpoly6.I2 n w q χ β α = ∑ i ∈ range n, ((fβ β i : ℝ) : ℂ) * a i := by
    unfold D8TheoremRpoly6.I2
    rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    simp only [ha]
    split_ifs with h1 h2
    · have : max m 1 = m := by omega
      unfold fβ; rw [this]; ring
    · simp
    · simp
  rw [hI2]
  have hpart : ∀ k ≤ n, ‖∑ i ∈ range k, a i‖ ≤
      n * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) + 2 * w ^ s +
        w ^ s * (q * DeltaWP L kstar B e) := by
    intro k hk
    have h := A_wp_bound hFL hC₇ hw hs χ hχ hq hqo hqo2 hB hn hk hα hks
    have e1 : ∑ i ∈ range k, a i = ∑ m ∈ (range k).filter (fun m => m % 2 = 1),
        (if Nat.Coprime m (D8TheoremRpoly.Podd w) then (1 : ℂ) else 0) *
          (χ (m : ZMod q) * ee (α * D8TheoremRpoly4.Dr n m)) := by
      rw [sum_filter]
    rw [e1]
    refine h.trans ?_
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    have : 0 ≤ C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w| := by positivity
    nlinarith
  have := abel_le a (fβ β) n (fβ_nonneg β) (fβ_anti hβ) hpart
  rwa [fβ_zero, one_mul] at this

/-! ## Part 3: Step 1 & Step 2 of Theorem Z (`Λ` to `Λ̃_W` via Taylor split + `U²` + `P6`) -/

/-- Step 1 + Step 2 for any complex weight `f` with `f 0 = 0` and `‖f m‖ ≤ c`:
using `D8RowResidual4.taylorSplit_all (K + 1) A` and `D8TheoremRpoly3.sum_mul_le_U2`. -/
theorem lam_to_tilde_Z {n L : ℕ} (hL18 : 18 ≤ L) (hn : InRange n L) {α : ℝ}
    {P : ℕ → ℂ} {Wbd Ebd : ℝ} (hW : D8Analytic5.W (2 ^ L) P ≤ Wbd)
    (hE : ∑ m ∈ range n, ‖ee (α * D8TheoremRpoly4.Dr n m) - P m‖ ^ 2 ≤ Ebd)
    (hE0 : 0 ≤ Ebd) (f : ℕ → ℂ) {c : ℝ} (hc0 : 0 ≤ c) (hfc : ∀ m, ‖f m‖ ≤ c) (hfz : f 0 = 0) :
    ‖DigitSums.Sn n α - D8TheoremRpoly5.SwC n f α‖ ≤
      2 ^ ((1 : ℝ) / 4) * ((n - 1 : ℕ) : ℝ) * Wbd *
        D8TheoremRpoly.U2norm (n - 1) (fun x : ℤ => ((Λ x.toNat : ℝ) : ℂ) - f x.toNat) +
      (Real.sqrt ((2 : ℝ) ^ L * L) + c * Real.sqrt n) * Real.sqrt Ebd := by
  have hn1 : 2 ≤ n := le_trans (by norm_num : 2 ≤ 2 ^ 17)
    (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn.1)
  set g : ℤ → ℂ := fun x : ℤ => ((Λ x.toNat : ℝ) : ℂ) - f x.toNat with hg
  have hsplit : DigitSums.Sn n α - D8TheoremRpoly5.SwC n f α =
      ∑ m ∈ Icc 1 (n - 1), g m * P m +
      ∑ m ∈ range n, ((Λ m : ℂ) - f m) * (ee (α * D8TheoremRpoly4.Dr n m) - P m) := by
    unfold DigitSums.Sn D8TheoremRpoly5.SwC
    have h1 : ∑ m ∈ Icc 1 (n - 1), g m * P m =
        ∑ m ∈ range n, ((Λ m : ℂ) - f m) * P m := by
      rw [← sum_subset (s₁ := Icc 1 (n - 1)) (s₂ := range n)
        (fun x hx => by simp only [mem_Icc] at hx; simp only [mem_range]; omega)
        (fun x hx hx' => ?_)]
      · refine sum_congr rfl fun m _ => by simp [hg]
      · have : x = 0 := by simp only [mem_Icc, mem_range] at hx hx'; omega
        subst this; simp [hfz]
    rw [h1, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    unfold D8TheoremRpoly4.Dr; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (D8TheoremRpoly3.sum_mul_le_U2 (n - 1) L (by omega) (by have := hn.2; omega) g P).trans ?_
    have hU := D8TheoremRpoly4.U2norm_nonneg (n - 1) g
    have hpre : (0 : ℝ) ≤ 2 ^ ((1 : ℝ) / 4) * ((n - 1 : ℕ) : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hpre) hU
  · -- Tail bound via Cauchy–Schwarz + `sum_vonMangoldt_sq_le`
    set R : ℕ → ℝ := fun m => ‖ee (α * D8TheoremRpoly4.Dr n m) - P m‖
    have htri : ‖∑ m ∈ range n, ((Λ m : ℂ) - f m) * (ee (α * D8TheoremRpoly4.Dr n m) - P m)‖ ≤
        ∑ m ∈ range n, Λ m * R m + ∑ m ∈ range n, c * R m := by
      rw [← sum_add_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
      rw [norm_mul, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
      exact add_le_add le_rfl (hfc m)
    have hCS1 : ∑ m ∈ range n, Λ m * R m ≤ Real.sqrt ((2 : ℝ) ^ L * L) * Real.sqrt Ebd := by
      have hcs := sum_mul_sq_le_sq_mul_sq (range n) (fun m => Λ m) R
      have hLam2 : ∑ m ∈ range n, (Λ m) ^ 2 ≤ (2 : ℝ) ^ L * L := by
        have hsub : range n ⊆ insert 0 (Icc 1 (2 ^ L)) := by
          intro m hm; rw [mem_range] at hm
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_Icc.2 ⟨hpos, by have := hn.2; omega⟩)
        calc ∑ m ∈ range n, (Λ m) ^ 2
            ≤ ∑ m ∈ insert 0 (Icc 1 (2 ^ L)), (Λ m) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
          _ = ∑ m ∈ Icc 1 (2 ^ L), (Λ m) ^ 2 := by rw [sum_insert (by simp)]; simp
          _ ≤ (2 : ℝ) ^ L * L := DigitSums.sum_vonMangoldt_sq_le hL18
      have hsq : (∑ m ∈ range n, Λ m * R m) ^ 2 ≤ (Real.sqrt ((2 : ℝ) ^ L * L) * Real.sqrt Ebd) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hE0]
        exact hcs.trans (mul_le_mul hLam2 hE (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      nlinarith [sum_nonneg (s := range n) (f := fun m => Λ m * R m)
        (fun m _ => mul_nonneg vonMangoldt_nonneg (norm_nonneg _)),
        mul_nonneg (Real.sqrt_nonneg ((2 : ℝ) ^ L * L)) (Real.sqrt_nonneg Ebd)]
    have hCS2 : ∑ m ∈ range n, c * R m ≤ c * Real.sqrt n * Real.sqrt Ebd := by
      rw [← mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc0
      have hcs := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1 : ℝ)) R
      simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hcs
      have hsq : (∑ m ∈ range n, R m) ^ 2 ≤ (Real.sqrt n * Real.sqrt Ebd) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt hE0]
        exact hcs.trans (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg n))
      nlinarith [sum_nonneg (s := range n) (f := R) (fun _ _ => norm_nonneg _),
        mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (Real.sqrt_nonneg Ebd)]
    linarith

/-! ## Part 4: Full assembly of Theorem Z (`D8Interfaces.ThmZ`) from published inputs only -/

private lemma D8Coverage_Sn_eq_Sn (n : ℕ) (α : ℝ) :
    D8Coverage.Sn n α = DigitSums.Sn n α := by
  unfold D8Coverage.Sn DigitSums.Sn DigitSums.ee
  rw [← sum_subset (s₁ := Ico 1 n) (s₂ := range n)
    (fun m hm => mem_range.2 (mem_Ico.1 hm).2)
    (fun m hm hnot => by
      have : m = 0 := by simp only [mem_range, mem_Ico] at hm hnot; omega
      subst this; simp)]
  refine sum_congr rfl fun m _ => by push_cast; rfl

private lemma Sodd_eq_two_mul_Ico (n : ℕ) (α : ℝ) :
    D5EveryGRH.Sodd n α = 2 * ∑ m ∈ (Ico 1 n).filter Odd, e (α * Dn n m) := by
  unfold D5EveryGRH.Sodd
  congr 1
  have hset : (range n).filter (fun m => m % 2 = 1) = (Ico 1 n).filter Odd := by
    ext m; simp only [mem_filter, mem_range, mem_Ico, Nat.odd_iff]
    constructor
    · rintro ⟨hm, h1⟩; exact ⟨⟨by omega, hm⟩, h1⟩
    · rintro ⟨⟨_, hm⟩, h1⟩; exact ⟨hm, h1⟩
  rw [hset]
  rfl

private lemma E2_wp_bound {A C₇ s w : ℝ} {n L kstar B : ℕ} (hA : 0 ≤ A) (hL4 : 4 ≤ L) (hn : n < 2 ^ L)
    (hC₇ : 0 ≤ C₇) (hL6 : 6 * C₇ ≤ L) (hs : s = (A + 2) * Real.log L + 10)
    (hV : 0 < D8TheoremRpoly.Vodd w) (hR : 2 / D8TheoremRpoly.Vodd w ≤ 2 * L) (hw : 1 ≤ w)
    (hks : 2 * kstar ≤ L) {Eb : ℝ}
    (hE : Eb ≤ (((kstar - 1 - B) / (B + 1) : ℕ) : ℝ))
    (h5a : Real.log 12 + (A + 2) * Real.log L + (s + 1) * Real.log w ≤ L / 2 * Real.log 2)
    (h5b : Real.log 4 + (A + 3) * Real.log L + (s + 1) * Real.log w - 0.02 * Eb ≤ 0) :
    2 / D8TheoremRpoly.Vodd w *
        (2 * (n * (C₇ * Real.exp (-s) * D8TheoremRpoly.Vodd w) + 2 * w ^ s) +
          w ^ s * DeltaWP L kstar B 0 + w ^ s * (w * DeltaWP L kstar B B)) +
      2 * C₇ * Real.exp (-s) * n ≤ 3 * (2 ^ L * (L : ℝ) ^ (-A - 1)) := by
  have hx4 : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hx0 : (0 : ℝ) < L := by linarith
  set x : ℝ := (L : ℝ)
  set V := D8TheoremRpoly.Vodd w
  set R := 2 / V with hRdef
  have hR0 : 0 < R := by positivity
  set E := (kstar - 1 - B) / (B + 1)
  set Δg := DeltaWP L kstar B B
  set Δd := DeltaWP L kstar B 0
  have hΔd : Δd ≤ Δg := DeltaWP_mono (Nat.zero_le B)
  have hw0 : 0 < w := by linarith
  have hws : w ^ s = Real.exp (s * Real.log w) := by rw [Real.rpow_def_of_pos hw0]; ring_nf
  have hs1 : 0 ≤ s := by rw [hs]; have := Real.log_nonneg (show (1 : ℝ) ≤ x by linarith); positivity
  set W1 := Real.exp ((s + 1) * Real.log w)
  have hW1 : w ^ s * w = W1 := by
    rw [hws, show W1 = Real.exp (s * Real.log w + Real.log w) by simp only [W1]; ring_nf,
      Real.exp_add, Real.exp_log hw0]
  have hn' : (n : ℝ) ≤ 2 ^ L := by exact_mod_cast hn.le
  have h2L : (2 : ℝ) ^ L = 2 ^ (x / 2) * 2 ^ (x / 2) := by
    rw [← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast]
  have hxA : x ^ (-A - 1) = Real.exp (-((A + 1) * Real.log x)) := by
    rw [Real.rpow_def_of_pos hx0]; ring_nf
  have hp4 : 6 * C₇ * Real.exp (-s) * n ≤ 2 ^ L * x ^ (-A - 1) := by
    have he : Real.exp (-s) ≤ Real.exp (-((A + 2) * Real.log x)) := by
      apply Real.exp_le_exp.2; rw [hs]; linarith
    have hxA2 : Real.exp (-((A + 2) * Real.log x)) = x ^ (-A - 1) / x := by
      rw [hxA, eq_div_iff hx0.ne', ← Real.exp_log hx0, ← Real.exp_add, Real.exp_log hx0]
      congr 1; ring
    calc 6 * C₇ * Real.exp (-s) * n ≤ 6 * C₇ * (x ^ (-A - 1) / x) * 2 ^ L := by
          rw [← hxA2]; gcongr
      _ = (6 * C₇ / x) * (2 ^ L * x ^ (-A - 1)) := by ring
      _ ≤ 1 * (2 ^ L * x ^ (-A - 1)) := by gcongr; rw [div_le_one hx0]; exact hL6
      _ = _ := one_mul _
  have hk2 : (2 : ℝ) ^ kstar ≤ 2 ^ (x / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : ((2 * kstar : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hks
      push_cast at this; linarith)
  have hp5a : R * W1 * (4 + 2 * 2 ^ kstar) ≤ 2 ^ L * x ^ (-A - 1) := by
    have hexp : 12 * x * W1 ≤ x ^ (-A - 1) * 2 ^ (x / 2) := by
      have h1 : 12 * x ^ (A + 2) * W1 ≤ 2 ^ (x / 2) := by
        rw [show (12 : ℝ) = Real.exp (Real.log 12) by rw [Real.exp_log (by norm_num)],
          D8TheoremRpoly12.rpow_nat_le_exp hx0, show W1 = Real.exp ((s + 1) * Real.log w) from rfl,
          D8TheoremRpoly12.rpow_nat_le_exp (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.2; linarith
      have h2 : x ^ (A + 2) = x * (x ^ (-A - 1))⁻¹ := by
        rw [← Real.rpow_neg hx0.le, show -(-A - 1) = A + 1 by ring, show A + 2 = 1 + (A + 1) by ring,
          Real.rpow_add hx0, Real.rpow_one]
      rw [h2] at h1
      have hp : 0 < x ^ (-A - 1) := by positivity
      have : 12 * x * W1 = x ^ (-A - 1) * (12 * (x * (x ^ (-A - 1))⁻¹) * W1) := by field_simp
      rw [this]; gcongr
    have hb : 4 + 2 * (2 : ℝ) ^ kstar ≤ 6 * 2 ^ (x / 2) := by
      have : (1 : ℝ) ≤ 2 ^ (x / 2) := Real.one_le_rpow (by norm_num) (by linarith)
      linarith
    calc R * W1 * (4 + 2 * 2 ^ kstar) ≤ (2 * x) * W1 * (6 * 2 ^ (x / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hR (by positivity)) hb (by positivity) (by positivity)
      _ = (12 * x * W1) * 2 ^ (x / 2) := by ring
      _ ≤ (x ^ (-A - 1) * 2 ^ (x / 2)) * 2 ^ (x / 2) := by gcongr
      _ = 2 ^ L * x ^ (-A - 1) := by rw [h2L]; ring
  have hp5b : R * W1 * (2 * (x * 2 ^ L * kappaWP ^ E)) ≤ 2 ^ L * x ^ (-A - 1) := by
    have hκE0 : 0 ≤ kappaWP ^ E := pow_nonneg kappaWP_nonneg E
    have hκE : kappaWP ^ E ≤ Real.exp (-(0.02 * Eb)) :=
      (kappaWP_pow_le E).trans (Real.exp_le_exp.2 (by linarith))
    have h1 : 4 * x ^ 2 * W1 * Real.exp (-(0.02 * Eb)) ≤ x ^ (-A - 1) := by
      rw [show (4 : ℝ) = Real.exp (Real.log 4) by rw [Real.exp_log (by norm_num)],
        show x ^ 2 = Real.exp (2 * Real.log x) by
          rw [← Real.rpow_natCast, D8TheoremRpoly12.rpow_nat_le_exp hx0]; push_cast; ring_nf,
        show W1 = Real.exp ((s + 1) * Real.log w) from rfl,
        hxA, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2; linarith
    calc R * W1 * (2 * (x * 2 ^ L * kappaWP ^ E))
        ≤ (2 * x) * W1 * (2 * (x * 2 ^ L * Real.exp (-(0.02 * Eb)))) := by gcongr
      _ = 2 ^ L * (4 * x ^ 2 * W1 * Real.exp (-(0.02 * Eb))) := by ring
      _ ≤ 2 ^ L * x ^ (-A - 1) := by gcongr
  have hmain : 2 / V * (2 * (n * (C₇ * Real.exp (-s) * V) + 2 * w ^ s) + w ^ s * Δd +
      w ^ s * (w * Δg)) = 4 * C₇ * Real.exp (-s) * n + R * (4 * w ^ s + w ^ s * Δd + W1 * Δg) := by
    rw [← hW1, hRdef]; field_simp; ring
  rw [hmain]
  have hΔd0 : 0 ≤ Δd := DeltaWP_nonneg _ _ _ _
  have hΔg0 : 0 ≤ Δg := DeltaWP_nonneg _ _ _ _
  have hwW : w ^ s ≤ W1 := by rw [← hW1]; nlinarith [Real.one_le_rpow hw hs1]
  have hbr : R * (4 * w ^ s + w ^ s * Δd + W1 * Δg) ≤
      R * W1 * (4 + 2 * 2 ^ kstar) + R * W1 * (2 * (x * 2 ^ L * kappaWP ^ E)) := by
    have hmul : w ^ s * Δd ≤ W1 * Δg := mul_le_mul hwW hΔd hΔd0 (by positivity)
    have : 4 * w ^ s + w ^ s * Δd + W1 * Δg ≤ W1 * (4 + 2 * Δg) := by linarith
    calc R * (4 * w ^ s + w ^ s * Δd + W1 * Δg) ≤ R * (W1 * (4 + 2 * Δg)) := by gcongr
      _ = _ := by unfold Δg DeltaWP; ring
  have : 4 * C₇ * Real.exp (-s) * n + 2 * C₇ * Real.exp (-s) * n =
      6 * C₇ * Real.exp (-s) * n := by ring
  linarith

set_option maxHeartbeats 2400000 in
/-- **Theorem Z (`thm:wgZ`, `D8Interfaces.ThmZ`)** proved from published inputs ONLY:
`P6` (MTW Prop. 4.6), `FL` (IK Lemma 6.3), `P7` (Mertens), `NoRealZeroSmallConductor`, and
`LandauPageComplex` (McCurley 1984, Thm. 1). Zero paper-step hypotheses. -/
theorem thmZ_of_published (h6 : D8TheoremRpoly.P6) (hFL : D8TheoremRpoly.FL)
    (h7 : D8TheoremRpoly.P7) (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor)
    (hLP : D8TheoremRpoly10.LandauPageComplex) : ThmZ := by
  obtain ⟨c₂, C₆', hc₂, hC₆'1, hP6'⟩ := h6
  obtain ⟨C₇, hC₇_nn, hFLK⟩ := hFL
  obtain ⟨w₀, hw₀⟩ := h7
  intro K A hK hA
  obtain ⟨Cw, Lw, hTS⟩ := D8RowResidual4.taylorSplit_all (K + 1) A
  set Cw' := max Cw 0 with hCw'
  have hCw'0 : 0 ≤ Cw' := le_max_right _ _
  -- Asymptotic domination thresholds via `master`
  have ha0 : 0 < c₂ / 10 := by positivity
  obtain ⟨X1, _, hM1⟩ := master (a := c₂ / 10) (b := 0) le_rfl ha0
    (1 / 4 * Real.log 2 + Cw' + Real.log C₆' + A + 2) (c := (4 : ℝ) ^ (-(c₂ / 10))) (by positivity)
  obtain ⟨X2, _, hM2⟩ := master (a := 1) (b := 1 / 10) (by norm_num) (by norm_num) (2 * A + 26)
    (c := 0.34) (by norm_num)
  obtain ⟨X3, _, hM3⟩ := master (a := 1 / 5) (b := 1 / 10) (by norm_num) (by norm_num) (A + 13)
    (c := 0.69) (by norm_num)
  obtain ⟨X4, _, hM4⟩ := master (a := 4 / 5) (b := 1 / 10) (by norm_num) (by norm_num)
    (2 * A + 26) (c := 0.002) (by norm_num)
  obtain ⟨X5, _, hM5⟩ := master (a := 1) (b := 0) le_rfl one_pos ((K + 1) ^ 2)
    (c := (1 / 100 : ℝ) ^ 2) (by norm_num)
  obtain ⟨Y1, _, hM6⟩ := master (a := c₂ / 10) (b := 0) le_rfl ha0 1 (c := 1) one_pos
  set Yw := Real.log (max 2 w₀)
  set Xall := max (max (max X1 X2) (max X3 X4))
    (max (max X5 (max (4 * Y1) (4 * Yw ^ 10))) (max (6 * C₇) 1000))
  refine ⟨100, max (max ⌈Xall⌉₊ Lw) 1000, fun n hLof α hα => ?_⟩
  set L := Lof n with hLdef
  have hL_ge_X : Xall ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hLof))
  have hL_ge_Lw : Lw ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hLof)
  have hL1000 : 1000 ≤ L := le_trans (le_max_right _ _) hLof
  have hL18 : 18 ≤ L := by omega
  have hx1000 : (1000 : ℝ) ≤ L := by exact_mod_cast hL1000
  set x : ℝ := (L : ℝ)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set lam := Real.log x
  have hlam0 : 0 ≤ lam := Real.log_nonneg hx1
  have hlam1 : 1 ≤ lam := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  -- `n ∈ [2^{L-1}, 2^L)` from `L = Lof n ≥ 1000`
  have hn_pos : n ≠ 0 := by
    intro h0; subst h0; simp [L, Lof] at hL1000
  have hn : InRange n L := by
    constructor
    · have := Nat.pow_log_le_self 2 hn_pos
      simpa [L, Lof] using this
    · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      simpa [L, Lof] using this
  have h2L_le_2n : (2 : ℝ) ^ L ≤ 2 * n := by
    have h1 : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hn.1
    have h2 : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by rw [← pow_succ', show L - 1 + 1 = L by omega]
    linarith
  have hn_ge2 : 2 ≤ n := le_trans (by norm_num : 2 ≤ 2 ^ 2)
    (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn.1)
  have hN3 : 3 ≤ n - 1 := by
    have : 4 ≤ 2 ^ (L - 1) := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have := hn.1; omega
  -- Strict bound `|α| < (K + 1) √(log L / L)` and `dnorm (2 * α) ≤ 1 / 50`
  have hsq_pos : 0 < Real.sqrt (Real.log L / L) := Real.sqrt_pos.2 (div_pos (by linarith only [hlam1]) hx0)
  have hα_strict : |α| < (K + 1) * Real.sqrt (Real.log L / L) := by
    have : K * Real.sqrt (Real.log L / L) < (K + 1) * Real.sqrt (Real.log L / L) := by linarith only [hsq_pos]
    exact lt_of_le_of_lt hα this
  have hα_small : |α| ≤ 1 / 100 := by
    have h5 := hM5 x (le_trans (by simp [Xall]) hL_ge_X)
    simp only [Real.rpow_zero, mul_one, Real.rpow_one] at h5
    have hlog_le : lam ≤ (1 + lam) ^ 2 := by nlinarith only [hlam0]
    have hsq : |α| ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      calc |α| ^ 2 ≤ ((K + 1) * Real.sqrt (lam / x)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hα_strict.le 2
        _ = (K + 1) ^ 2 * (lam / x) := by rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ ≤ (K + 1) ^ 2 * (1 + lam) ^ 2 / x := by
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hx0.le
        _ ≤ (1 / 100 : ℝ) ^ 2 := by rw [div_le_iff₀ hx0]; exact h5
    nlinarith only [hsq, abs_nonneg α]
  have hα50 : dnorm (2 * α) ≤ 1 / 50 := by
    have h2α : |2 * α| ≤ 1 / 50 := by rw [abs_mul, abs_two]; linarith only [hα_small]
    have hbd := abs_le.1 h2α
    have hr0 : round (2 * α) = 0 := round_eq_zero_iff.2 ⟨by linarith only [hbd.1], by linarith only [hbd.2]⟩
    unfold dnorm; rw [hr0]; simp; linarith only [hα_small]
  -- Choose `w = exp((log (n-1))^{1/10})`, `s = (A + 2) log L + 10`, `B = ⌈L^{1/5}⌉`, `k* = L/2`
  set N := n - 1
  have hNlow : (2 : ℝ) ^ (L - 2) ≤ N := by
    have : 2 ^ (L - 2) ≤ N := by
      have h2 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by rw [← pow_succ']; congr 1; omega
      have : 1 ≤ 2 ^ (L - 2) := Nat.one_le_two_pow
      have := hn.1; omega
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set y := Real.log N
  have hl2 := D8TheoremRpoly13.log_two_gt
  have hylow : x / 4 ≤ y := by
    have h1 : Real.log ((2 : ℝ) ^ (L - 2)) ≤ y := Real.log_le_log (by positivity) hNlow
    rw [Real.log_pow] at h1
    have e : ((L - 2 : ℕ) : ℝ) = x - 2 := by push_cast [show 2 ≤ L by omega]; ring
    rw [e] at h1; nlinarith only [h1, hl2, hx1000]
  have hyup : y ≤ x := by
    have h1 : (N : ℝ) < 2 ^ L := by exact_mod_cast (by have := hn.2; omega : N < 2 ^ L)
    have h2 : y < Real.log ((2 : ℝ) ^ L) := Real.log_lt_log hN0 h1
    rw [Real.log_pow] at h2
    have hlt1 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    nlinarith only [h2, hlt1, hx0]
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  set ℓ := y ^ ((1 : ℝ) / 10)
  set w := Real.exp ℓ
  have hlogw : Real.log w = ℓ := Real.log_exp ℓ
  set Q := x ^ ((1 : ℝ) / 10)
  have hℓup : ℓ ≤ Q := Real.rpow_le_rpow hy0.le hyup (by norm_num)
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hx1 (by norm_num)
  have hQx : Q ≤ x := by
    calc Q ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hYw0 : 0 ≤ Yw := Real.log_nonneg (le_trans (by norm_num) (le_max_left _ _))
  have hℓlow : Yw ≤ ℓ := by
    have h1 : 4 * Yw ^ 10 ≤ x := le_trans (by simp [Xall]) hL_ge_X
    have h2 : Yw ^ 10 ≤ y := by linarith
    have := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hYw0, show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num,
      Real.rpow_one] at this
  have hwmax : max 2 w₀ ≤ w := by
    rw [show w = Real.exp ℓ from rfl, ← Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_left 2 w₀))]
    exact Real.exp_le_exp.2 hℓlow
  have hw2 : 2 ≤ w := le_trans (le_max_left _ _) hwmax
  have hww₀ : w₀ ≤ w := le_trans (le_max_right _ _) hwmax
  have hR : 2 / D8TheoremRpoly.Vodd w ≤ 2 * x := by
    rw [← D8TheoremRpoly6.Wratio_eq hw2]
    refine (hw₀ w hww₀).trans ?_
    rw [hlogw]; linarith
  have hV : 0 < D8TheoremRpoly.Vodd w := D8TheoremRpoly6.Vodd_pos w
  have hwr : D8TheoremRpoly5.WRange c₂ N w :=
    D8TheoremRpoly13.wrange_of hc₂ hN3 hy1
      (D8TheoremRpoly13.log_le_rpow_of hy1 (hM6 y (by
        have hY : 4 * Y1 ≤ x := le_trans (by simp [Xall]) hL_ge_X
        linarith)))
  set s : ℝ := (A + 2) * lam + 10 with hsdef
  have hs10 : 10 ≤ s := by
    have h0 : 0 ≤ (A + 2) * lam := by positivity
    linarith only [hsdef, h0]
  set Q5 := x ^ ((1 : ℝ) / 5)
  have hQ51 : 1 ≤ Q5 := Real.one_le_rpow hx1 (by norm_num)
  set B := ⌈Q5⌉₊
  have hBlow : Q5 ≤ B := Nat.le_ceil _
  have hBup : (B : ℝ) ≤ 2 * Q5 := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ Q5 by positivity)
    linarith only [hlt, hQ51]
  have hB0 : 0 < B := by
    have hpos : (0 : ℝ) < (B : ℝ) := by linarith only [hQ51, hBlow]
    exact_mod_cast hpos
  have hBw : w ^ s * w ≤ 2 ^ B := by
    have hsB := D8TheoremRpoly13.hB_of (B := B) hA.le hlam0 hQ1 rfl hℓ0 hℓup
      (hM3 x (le_trans (by simp [Xall]) hL_ge_X)) hBlow (by linarith only [hQ51])
    have e : w ^ s * w = Real.exp ((s + 1) * ℓ) := by
      rw [show w = Real.exp ℓ from rfl, ← Real.exp_mul, ← Real.exp_add]; ring_nf
    rw [e, show (2 : ℝ) ^ B = Real.exp (B * Real.log 2) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf]
    exact Real.exp_le_exp.2 hsB
  set kstar := L / 2
  have hks1 : 1 ≤ kstar := by omega
  have hks2 : 2 * kstar ≤ L := by omega
  -- Extract Taylor polynomial `P` and bounds from `hTS`
  obtain ⟨hW_P, hTail_P⟩ := hTS L hL_ge_Lw n hn α hα_strict
  set C_ts := max (16 * Real.pi ^ 2 * Real.exp 1 * (K + 1) ^ 2) ((2 * A + 10) / Real.log 2)
  set D₀ := ⌈C_ts * Real.log L⌉₊ - 1
  set P : ℕ → ℂ := fun u => ∑ k ∈ range (D₀ + 1),
    (2 * Real.pi * Complex.I * (α * D8RowMidband2.Yfun n L u)) ^ k / (k.factorial : ℂ)
  have hTail_ee : ∑ m ∈ range n, ‖ee (α * D8TheoremRpoly4.Dr n m) - P m‖ ^ 2 ≤
      2 * n * (L : ℝ) ^ (-(2 * A + 10)) := by
    refine le_trans (le_of_eq ?_) hTail_P
    refine sum_congr rfl fun m hm => ?_
    rw [D8RowResidual2.Yfun_eq_Dx hn.2 (mem_range.1 hm)]
    unfold DigitSums.ee D8TheoremRpoly4.Dr D8RowResidual2.Dx
    push_cast; rfl
  -- Bound Step 1 + Step 2 (`‖Sn - SwC‖ ≤ 2 * 2^L * L^(-A-1)`) uniformly for Siegel / non-Siegel
  have hW_P' : D8Analytic5.W (2 ^ L) P ≤ Real.exp (Cw' * lam ^ 2) :=
    hW_P.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  have hStep1_bound : ∀ f : ℕ → ℂ, (∀ m, ‖f m‖ ≤ 2 * (2 * x)) → f 0 = 0 →
      D8TheoremRpoly.U2norm N (fun z : ℤ => ((Λ z.toNat : ℝ) : ℂ) - f z.toNat) ≤
        C₆' * Real.exp (-(Real.log w ^ c₂)) →
      ‖DigitSums.Sn n α - D8TheoremRpoly5.SwC n f α‖ ≤ 2 * (2 ^ L * x ^ (-A - 1)) := by
    intro f hfc hfz hU2
    have h1 := lam_to_tilde_Z hL18 hn hW_P' hTail_ee (by positivity) f (by positivity) hfc hfz
    -- First term ≤ 2^L * x^(-A-1)
    have hT1 : 2 ^ ((1 : ℝ) / 4) * ((n - 1 : ℕ) : ℝ) * Real.exp (Cw' * lam ^ 2) *
        D8TheoremRpoly.U2norm N (fun z : ℤ => ((Λ z.toNat : ℝ) : ℂ) - f z.toNat) ≤
        2 ^ L * x ^ (-A - 1) := by
      have hN_le : ((n - 1 : ℕ) : ℝ) ≤ 2 ^ L := by exact_mod_cast (by have := hn.2; omega : n - 1 ≤ 2 ^ L)
      have hlow : (4 : ℝ) ^ (-(c₂ / 10)) * x ^ (c₂ / 10) ≤ ℓ ^ c₂ := by
        rw [show ℓ = y ^ ((1 : ℝ) / 10) from rfl, ← Real.rpow_mul hy0.le,
          show (1 : ℝ) / 10 * c₂ = c₂ / 10 by ring]
        have h1' : (x / 4) ^ (c₂ / 10) ≤ y ^ (c₂ / 10) := Real.rpow_le_rpow (by positivity) hylow ha0.le
        rw [Real.div_rpow hx0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)] at h1'
        linarith
      have hM1' := hM1 x (le_trans (by simp [Xall]) hL_ge_X)
      simp only [Real.rpow_zero, mul_one] at hM1'
      have hexp_dom : 1 / 4 * Real.log 2 + Cw' * lam ^ 2 + Real.log C₆' + (A + 1) * lam ≤ ℓ ^ c₂ := by
        have hlam_sq : lam ^ 2 ≤ (1 + lam) ^ 2 := by nlinarith only [hlam0]
        have h1_sq : 1 ≤ (1 + lam) ^ 2 := by nlinarith only [hlam0]
        have hlam_sq' : lam ≤ (1 + lam) ^ 2 := by nlinarith only [hlam0]
        have hlC6 : 0 ≤ Real.log C₆' := Real.log_nonneg hC₆'1
        have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hcomb : 1 / 4 * Real.log 2 + Cw' * lam ^ 2 + Real.log C₆' + (A + 1) * lam ≤
            (1 / 4 * Real.log 2 + Cw' + Real.log C₆' + A + 2) * (1 + lam) ^ 2 := by
          have c1 : 1 / 4 * Real.log 2 ≤ 1 / 4 * Real.log 2 * (1 + lam) ^ 2 := by nlinarith only [h1_sq, hl2pos]
          have c2 : Cw' * lam ^ 2 ≤ Cw' * (1 + lam) ^ 2 := mul_le_mul_of_nonneg_left hlam_sq hCw'0
          have c3 : Real.log C₆' ≤ Real.log C₆' * (1 + lam) ^ 2 := by nlinarith only [h1_sq, hlC6]
          have c4 : (A + 1) * lam ≤ (A + 2) * (1 + lam) ^ 2 := by
            have h1 : (A + 1) * lam ≤ (A + 1) * (1 + lam) ^ 2 := mul_le_mul_of_nonneg_left hlam_sq' (by linarith only [hA])
            linarith only [h1, h1_sq]
          linarith only [c1, c2, c3, c4]
        change (1 / 4 * Real.log 2 + Cw' + Real.log C₆' + A + 2) * (1 + lam) ^ 2 ≤
            (4 : ℝ) ^ (-(c₂ / 10)) * x ^ (c₂ / 10) at hM1'
        linarith only [hcomb, hM1', hlow]
      have hprod : 2 ^ ((1 : ℝ) / 4) * Real.exp (Cw' * lam ^ 2) * (C₆' * Real.exp (-(ℓ ^ c₂))) ≤
          x ^ (-A - 1) := by
        rw [show (2 : ℝ) ^ ((1 : ℝ) / 4) = Real.exp (1 / 4 * Real.log 2) by
              rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf,
            show C₆' = Real.exp (Real.log C₆') by exact (Real.exp_log (by linarith only [hC₆'1])).symm,
            show x ^ (-A - 1) = Real.exp (-((A + 1) * lam)) by
              rw [Real.rpow_def_of_pos hx0]; congr 1; simp only [lam]; ring,
            ← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith only [hexp_dom])
      have hU2_nn := D8TheoremRpoly4.U2norm_nonneg N (fun z : ℤ => ((Λ z.toNat : ℝ) : ℂ) - f z.toNat)
      calc 2 ^ ((1 : ℝ) / 4) * ((n - 1 : ℕ) : ℝ) * Real.exp (Cw' * lam ^ 2) *
            D8TheoremRpoly.U2norm N (fun z : ℤ => ((Λ z.toNat : ℝ) : ℂ) - f z.toNat)
          ≤ 2 ^ ((1 : ℝ) / 4) * 2 ^ L * Real.exp (Cw' * lam ^ 2) * (C₆' * Real.exp (-(ℓ ^ c₂))) := by
            rw [hlogw] at hU2; gcongr
        _ = 2 ^ L * (2 ^ ((1 : ℝ) / 4) * Real.exp (Cw' * lam ^ 2) * (C₆' * Real.exp (-(ℓ ^ c₂)))) := by ring
        _ ≤ 2 ^ L * x ^ (-A - 1) := by gcongr
    -- Second term ≤ 2^L * x^(-A-1)
    have hT2 : (Real.sqrt ((2 : ℝ) ^ L * x) + 2 * (2 * x) * Real.sqrt n) *
        Real.sqrt (2 * n * x ^ (-(2 * A + 10))) ≤ 2 ^ L * x ^ (-A - 1) := by
      have hn_le : (n : ℝ) ≤ 2 ^ L := by exact_mod_cast hn.2.le
      have hsq1 : Real.sqrt ((2 : ℝ) ^ L * x) ≤ x * Real.sqrt (2 ^ L) := by
        rw [Real.sqrt_mul (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right (by
          rw [Real.sqrt_le_left hx0.le]; nlinarith only [hx1]) (Real.sqrt_nonneg _)
      have hsq2 : Real.sqrt (n : ℝ) ≤ Real.sqrt (2 ^ L) := Real.sqrt_le_sqrt hn_le
      have hsq3 : Real.sqrt (2 * n * x ^ (-(2 * A + 10))) ≤
          2 * Real.sqrt (2 ^ L) * x ^ (-(A + 5)) := by
        have h1' : 2 * (n : ℝ) * x ^ (-(2 * A + 10)) ≤ (2 * Real.sqrt (2 ^ L) * x ^ (-(A + 5))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (x ^ _),
            ← Real.rpow_mul hx0.le, show -(A + 5) * (2 : ℕ) = -(2 * A + 10) by push_cast; ring]
          have hnn : 0 ≤ x ^ (-(2 * A + 10)) := by positivity
          have h2L0 : (0 : ℝ) ≤ 2 ^ L := by positivity
          have hmul : 2 * (n : ℝ) ≤ 4 * (2 : ℝ) ^ L := by linarith only [hn_le, h2L0]
          have := mul_le_mul_of_nonneg_right hmul hnn
          linarith only [this]
        calc Real.sqrt (2 * n * x ^ (-(2 * A + 10)))
            ≤ Real.sqrt ((2 * Real.sqrt (2 ^ L) * x ^ (-(A + 5))) ^ 2) := Real.sqrt_le_sqrt h1'
          _ = 2 * Real.sqrt (2 ^ L) * x ^ (-(A + 5)) := Real.sqrt_sq (by positivity)
      have hcomb : (Real.sqrt ((2 : ℝ) ^ L * x) + 2 * (2 * x) * Real.sqrt n) *
          Real.sqrt (2 * n * x ^ (-(2 * A + 10))) ≤
          (5 * x * Real.sqrt (2 ^ L)) * (2 * Real.sqrt (2 ^ L) * x ^ (-(A + 5))) := by
        refine mul_le_mul ?_ hsq3 (Real.sqrt_nonneg _) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hsq2 (by positivity : (0 : ℝ) ≤ 4 * x)
        linarith only [hsq1, hmul]
      refine hcomb.trans ?_
      have hsqL : Real.sqrt ((2 : ℝ) ^ L) * Real.sqrt ((2 : ℝ) ^ L) = 2 ^ L :=
        Real.mul_self_sqrt (by positivity)
      have hxpow : 10 * x * x ^ (-(A + 5)) ≤ x ^ (-A - 1) := by
        have e : x * x ^ (-(A + 5)) = x ^ (-A - 1) * x ^ (-3 : ℝ) := by
          rw [show x * x ^ (-(A + 5)) = x ^ (1 : ℝ) * x ^ (-(A + 5)) by rw [Real.rpow_one],
            ← Real.rpow_add hx0, ← Real.rpow_add hx0]; ring_nf
        rw [mul_assoc, e]
        have h3 : 10 * x ^ (-3 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg hx0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            mul_comm 10, inv_mul_eq_div, div_le_one (by positivity)]
          have hx2 : 1000 ≤ x ^ 2 := by nlinarith only [hx1000]
          nlinarith only [hx1000, hx2]
        have hnn : 0 ≤ x ^ (-A - 1) := by positivity
        have := mul_le_mul_of_nonneg_left h3 hnn
        linarith only [this]
      calc (5 * x * Real.sqrt (2 ^ L)) * (2 * Real.sqrt (2 ^ L) * x ^ (-(A + 5)))
          = (Real.sqrt (2 ^ L) * Real.sqrt (2 ^ L)) * (10 * x * x ^ (-(A + 5))) := by ring
        _ = 2 ^ L * (10 * x * x ^ (-(A + 5))) := by rw [hsqL]
        _ ≤ 2 ^ L * x ^ (-A - 1) := by gcongr
    linarith only [h1, hT1, hT2]
  -- Bound Step 3 & Step 4 (`E2_wp ≤ 3 * 2^L * x^(-A-1)`)
  have hE_lower : x ^ ((4 : ℝ) / 5) / 8 - 4 ≤ (((kstar - 1 - B) / (B + 1) : ℕ) : ℝ) := by
    have hB1_pos : 0 < B + 1 := by omega
    have hB1_up : ((B + 1 : ℕ) : ℝ) ≤ 3 * Q5 := by push_cast; linarith only [hBup, hQ51]
    have e1 := D8TheoremRpoly13.nat_div_ge (kstar - 1 - B) (B + 1) hB1_pos
    have e2 : (kstar : ℝ) - 1 - B ≤ ((kstar - 1 - B : ℕ) : ℝ) := by
      have h1 := D8TheoremRpoly13.nat_sub_ge (kstar - 1) B
      have h2 := D8TheoremRpoly13.nat_sub_ge kstar 1
      push_cast at h1 h2; linarith only [h1, h2]
    have e3 : ((kstar : ℝ) - 1 - B) / (B + 1 : ℕ) ≤ ((kstar - 1 - B : ℕ) : ℝ) / (B + 1 : ℕ) :=
      div_le_div_of_nonneg_right e2 (by positivity)
    have hkr : x / 2 - 1 / 2 ≤ (kstar : ℝ) := by
      have hLle : L ≤ 2 * kstar + 1 := by omega
      have hLle' : (L : ℝ) ≤ 2 * (kstar : ℝ) + 1 := by exact_mod_cast hLle
      linarith only [hLle']
    have hQ5x : x / Q5 = x ^ ((4 : ℝ) / 5) := by
      rw [show Q5 = x ^ ((1 : ℝ) / 5) from rfl, div_eq_iff (by positivity), ← Real.rpow_add hx0]; norm_num
    have hstep : (x - 3) / (6 * Q5) - 1 ≤ ((kstar : ℝ) - 1 - B) / (B + 1 : ℕ) := by
      have hsub : ((kstar : ℝ) - 1 - B) / (B + 1 : ℕ) = ((kstar : ℝ) - 1 + 1) / (B + 1 : ℕ) - 1 := by
        have : ((B + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring
      rw [hsub]
      have hnum : (x - 3) / 2 ≤ (kstar : ℝ) - 1 + 1 := by linarith only [hkr]
      have h1 : (x - 3) / (6 * Q5) ≤ ((kstar : ℝ) - 1 + 1) / (B + 1 : ℕ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul1 : (x - 3) * ((B + 1 : ℕ) : ℝ) ≤ (x - 3) * (3 * Q5) :=
          mul_le_mul_of_nonneg_left hB1_up (by linarith only [hx1000])
        have hmul2 : (x - 3) * (3 * Q5) ≤ ((kstar : ℝ) - 1 + 1) * (6 * Q5) := by
          have := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 6 * Q5)
          linarith only [this]
        linarith only [hmul1, hmul2]
      linarith only [h1]
    have h3 : x ^ ((4 : ℝ) / 5) / 8 - 2 ≤ (x - 3) / (6 * Q5) := by
      rw [show (x - 3) / (6 * Q5) = x / Q5 / 6 - 3 / (6 * Q5) by field_simp, hQ5x]
      have h3le : 3 / (6 * Q5) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hQ51]
      have hnn : 0 ≤ x ^ ((4 : ℝ) / 5) := by positivity
      linarith only [h3le, hnn]
    linarith only [e1, e3, hstep, h3]
  have h5a : Real.log 12 + (A + 2) * lam + (s + 1) * ℓ ≤ x / 2 * Real.log 2 :=
    D8TheoremRpoly13.h5a_of hA.le hlam0 hQ1 hsdef hℓ0 hℓup
      (by have := hM2 x (le_trans (by simp [Xall]) hL_ge_X); rwa [Real.rpow_one] at this)
  have h5b : Real.log 4 + (A + 3) * lam + (s + 1) * ℓ - 0.02 * (x ^ ((4 : ℝ) / 5) / 8 - 4) ≤ 0 := by
    have hl4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith only [this]
    have h1 : (s + 1) * ℓ ≤ ((A + 2) * lam + 11) * Q :=
      mul_le_mul (by rw [hsdef]; linarith only []) hℓup hℓ0 (by positivity)
    have h2 := D8TheoremRpoly13.poly_bound hA.le hlam0 hQ1 11 (by norm_num)
    have hM4' := hM4 x (le_trans (by simp [Xall]) hL_ge_X)
    change (2 * A + 26) * (1 + lam) ^ 2 * Q ≤ 0.002 * x ^ ((4 : ℝ) / 5) at hM4'
    have hU1 : 1 ≤ (1 + lam) ^ 2 * Q := one_le_mul_of_one_le_of_one_le (by nlinarith only [hlam0]) hQ1
    have hlamQ : lam ≤ (1 + lam) ^ 2 * Q := le_trans (by nlinarith only [hlam0]) (le_mul_of_one_le_right (by positivity) hQ1)
    have hstep : Real.log 4 + (A + 3) * lam + (s + 1) * ℓ + 0.08 ≤
        (2 * A + 26) * (1 + lam) ^ 2 * Q := by linarith only [hl4, h1, h2, hU1, hlamQ]
    have hnn : 0 ≤ x ^ ((4 : ℝ) / 5) := by positivity
    linarith only [hstep, hM4', hnn]
  have hE2_bd := E2_wp_bound hA.le (by omega) hn.2 hC₇_nn (le_trans (by simp [Xall]) hL_ge_X)
    hsdef hV hR (by linarith only [hw2]) hks2 hE_lower (by rw [hlogw]; exact h5a) (by rw [hlogw]; exact h5b)
  -- Combine `I1_wp_complete` and `I2_wp_bound` (identical to `D8TheoremRpoly11.smallFreq_explicit`)
  set V := D8TheoremRpoly.Vodd w
  set So := ∑ m ∈ (range n).filter (fun m => m % 2 = 1), ee (α * D8TheoremRpoly4.Dr n m)
  have hSo : ‖So‖ ≤ n := D8TheoremRpoly11.norm_Sigma_odd_le n α
  have hws1 : 1 ≤ w ^ s := Real.one_le_rpow (by linarith only [hw2]) (by linarith only [hs10])
  have hBs : w ^ s ≤ 2 ^ B := by nlinarith only [hBw, hw2, hws1]
  obtain ⟨θ, hθ, hI1⟩ := I1_wp_complete hFLK hC₇_nn hw2 hs10 hBs hn.2 le_rfl hα50 hks1
  rw [abs_of_pos hV] at hI1
  set I1 := D8TheoremRpoly6.I1 n w α
  have hmain_I1 : ‖((2 / V : ℝ) : ℂ) * I1 - D5EveryGRH.Sodd n α‖ ≤
      2 / V * (n * (C₇ * Real.exp (-s) * V) + 2 * w ^ s + w ^ s * DeltaWP L kstar B 0) +
        2 * C₇ * Real.exp (-s) * n := by
    rw [D8TheoremRpoly11.Sodd_eq]
    have e : ((2 / V : ℝ) : ℂ) * I1 - 2 * So =
        ((2 / V : ℝ) : ℂ) * (I1 - (((1 + θ * C₇ * Real.exp (-s)) * V : ℝ) : ℂ) * So) +
          ((2 * θ * C₇ * Real.exp (-s) : ℝ) : ℂ) * So := by
      have hVC : (V : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
      push_cast; field_simp; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hI1 (by positivity)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have : |2 * θ * C₇ * Real.exp (-s)| ≤ 2 * C₇ * Real.exp (-s) := by
        rw [show 2 * θ * C₇ * Real.exp (-s) = θ * (2 * C₇ * Real.exp (-s)) by ring, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * C₇ * Real.exp (-s))]
        exact mul_le_of_le_one_left (by positivity) hθ
      exact mul_le_mul this hSo (norm_nonneg _) (by positivity)
  have hWratio_le : (D8TheoremRpoly.Wof w : ℝ) / (Nat.totient (D8TheoremRpoly.Wof w) : ℝ) ≤ 2 * x := by
    rw [D8TheoremRpoly6.Wratio_eq hw2]; exact hR
  -- Split on existence of a Siegel zero of level `w`
  have hSn_Sodd : ‖DigitSums.Sn n α - D5EveryGRH.Sodd n α‖ ≤ 5 * (2 ^ L * x ^ (-A - 1)) := by
    by_cases hS : ∃ q : ℕ, ∃ _ : NeZero q, ∃ χ : DirichletCharacter ℂ q, ∃ β : ℝ,
        D8TheoremRpoly.IsSiegelZero w q χ β
    · obtain ⟨q, hq0, χ, β, hSz⟩ := hS
      have hβ : β ≤ 1 := hSz.2.2.2.2.1.le
      have hU2 : D8TheoremRpoly.U2norm N (fun z : ℤ => ((Λ z.toNat : ℝ) : ℂ) -
          D8TheoremRpoly.LamTildeSiegel w q χ β z.toNat) ≤ C₆' * Real.exp (-(Real.log w ^ c₂)) := by
        have h := (hP6' N hN3 w hwr.2.1 hwr.2.2).1 q χ β hSz
        rwa [D8TheoremRpoly5.U2norm_congr N (g := fun m => D8TheoremRpoly.LamZ m -
          D8TheoremRpoly.LamTildeSiegel w q χ β m)
          (fun z hz1 _ => (D8TheoremRpoly5.LamZ_sub_eq _ z hz1).symm)]
      have h1 := hStep1_bound (fun m => D8TheoremRpoly.LamTildeSiegel w q χ β m)
        (fun m => (D8TheoremRpoly5.norm_LamTildeSiegel_le w q χ hβ m).trans (by linarith))
        (by unfold D8TheoremRpoly.LamTildeSiegel; simp) hU2
      rw [D8TheoremRpoly6.SwC_siegel_eq hw2] at h1
      obtain ⟨e, qo, hqe, hqo, hqo3⟩ := D8TheoremRpoly10.siegel_conductor hLP hNR hw2 hSz
      have hqw : (q : ℝ) ≤ w := hSz.2.1
      have hqo_le : (qo : ℝ) ≤ w := by
        have : qo ≤ q := by rw [hqe]; exact Nat.le_mul_of_pos_left _ (by positivity)
        exact le_trans (by exact_mod_cast this) hqw
      have hBq : w ^ s * qo ≤ 2 ^ B :=
        le_trans (mul_le_mul_of_nonneg_left hqo_le (by linarith)) hBw
      have hI2 := I2_wp_bound hFLK hC₇_nn hw2 hs10 χ hSz.2.2.1 hqe hqo (by omega) hBq hn.2 hβ hα50 hks1
      rw [abs_of_pos hV] at hI2
      have heB : e ≤ B := by
        have h2e : ((2 ^ e : ℕ) : ℝ) ≤ 2 ^ B := by
          have : 2 ^ e ≤ q := by rw [hqe]; exact Nat.le_mul_of_pos_right _ (by have := hqo.pos; omega)
          calc ((2 ^ e : ℕ) : ℝ) ≤ q := by exact_mod_cast this
            _ ≤ w := hqw
            _ ≤ w ^ s * w := le_mul_of_one_le_left (by linarith) hws1
            _ ≤ 2 ^ B := hBw
        push_cast at h2e
        exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2e
      have hqΔ : (q : ℝ) * DeltaWP L kstar B e ≤ w * DeltaWP L kstar B B :=
        mul_le_mul hqw (DeltaWP_mono heB) (DeltaWP_nonneg _ _ _ _) (by linarith)
      have hI2' : ‖D8TheoremRpoly6.I2 n w q χ β α‖ ≤ n * (C₇ * Real.exp (-s) * V) + 2 * w ^ s +
          w ^ s * (w * DeltaWP L kstar B B) := by
        refine hI2.trans ?_
        have := mul_le_mul_of_nonneg_left hqΔ (by linarith : (0 : ℝ) ≤ w ^ s)
        linarith
      have hsplit : DigitSums.Sn n α - D5EveryGRH.Sodd n α =
          (DigitSums.Sn n α - ((2 / V : ℝ) : ℂ) * (I1 - D8TheoremRpoly6.I2 n w q χ β α)) +
            (((2 / V : ℝ) : ℂ) * I1 - D5EveryGRH.Sodd n α) -
              ((2 / V : ℝ) : ℂ) * D8TheoremRpoly6.I2 n w q χ β α := by ring
      rw [hsplit]
      have h1' : ‖DigitSums.Sn n α - ((2 / V : ℝ) : ℂ) * (I1 - D8TheoremRpoly6.I2 n w q χ β α)‖ ≤
          2 * (2 ^ L * x ^ (-A - 1)) := h1
      have htri : ‖(DigitSums.Sn n α - ((2 / V : ℝ) : ℂ) * (I1 - D8TheoremRpoly6.I2 n w q χ β α)) +
            (((2 / V : ℝ) : ℂ) * I1 - D5EveryGRH.Sodd n α) -
              ((2 / V : ℝ) : ℂ) * D8TheoremRpoly6.I2 n w q χ β α‖ ≤
          ‖DigitSums.Sn n α - ((2 / V : ℝ) : ℂ) * (I1 - D8TheoremRpoly6.I2 n w q χ β α)‖ +
            ‖((2 / V : ℝ) : ℂ) * I1 - D5EveryGRH.Sodd n α‖ +
              (2 / V) * ‖D8TheoremRpoly6.I2 n w q χ β α‖ := by
        refine (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hI2m := mul_le_mul_of_nonneg_left hI2' (by positivity : (0 : ℝ) ≤ 2 / V)
      linarith only [htri, h1', hmain_I1, hI2m, hE2_bd]
    · have hU2 : D8TheoremRpoly.U2norm N (fun z : ℤ => ((Λ z.toNat : ℝ) : ℂ) -
          D8TheoremRpoly.LamTilde0 w z.toNat) ≤ C₆' * Real.exp (-(Real.log w ^ c₂)) := by
        have h := (hP6' N hN3 w hwr.2.1 hwr.2.2).2 hS
        rwa [D8TheoremRpoly5.U2norm_congr N (g := fun m => D8TheoremRpoly.LamZ m -
          D8TheoremRpoly.LamTilde0 w m)
          (fun z hz1 _ => (D8TheoremRpoly5.LamZ_sub_eq _ z hz1).symm)]
      have h1 := hStep1_bound (fun m => D8TheoremRpoly.LamTilde0 w m)
        (fun m => (D8TheoremRpoly5.norm_LamTilde0_le w m).trans (by linarith))
        (by unfold D8TheoremRpoly.LamTilde0; simp) hU2
      rw [D8TheoremRpoly6.SwC_none_eq hw2] at h1
      have h1' : ‖DigitSums.Sn n α - ((2 / V : ℝ) : ℂ) * I1‖ ≤ 2 * (2 ^ L * x ^ (-A - 1)) := h1
      have hsplit : DigitSums.Sn n α - D5EveryGRH.Sodd n α =
          (DigitSums.Sn n α - ((2 / V : ℝ) : ℂ) * I1) +
            (((2 / V : ℝ) : ℂ) * I1 - D5EveryGRH.Sodd n α) := by ring
      rw [hsplit]
      have htri : ‖(DigitSums.Sn n α - ((2 / V : ℝ) : ℂ) * I1) +
            (((2 / V : ℝ) : ℂ) * I1 - D5EveryGRH.Sodd n α)‖ ≤
          ‖DigitSums.Sn n α - ((2 / V : ℝ) : ℂ) * I1‖ +
            ‖((2 / V : ℝ) : ℂ) * I1 - D5EveryGRH.Sodd n α‖ := norm_add_le _ _
      have hpos_rem : 0 ≤ 2 / V * (n * (C₇ * Real.exp (-s) * V) + 2 * w ^ s +
          w ^ s * (w * DeltaWP L kstar B B)) := by
        have := DeltaWP_nonneg L kstar B B
        have : 0 ≤ w := by linarith only [hw2]
        positivity
      linarith only [htri, h1', hmain_I1, hpos_rem, hE2_bd]
  -- Convert `5 * (2^L * x^(-A-1))` to `100 * n * x^(-A)`
  rw [D8Coverage_Sn_eq_Sn, ← Sodd_eq_two_mul_Ico]
  refine hSn_Sodd.trans ?_
  have hxA_le : x ^ (-A - 1) ≤ x ^ (-A) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h1 : 5 * ((2 : ℝ) ^ L * x ^ (-A - 1)) ≤ 5 * (2 * n * x ^ (-A)) := by
    have : 0 ≤ x ^ (-A) := by positivity
    have : 0 ≤ x ^ (-A - 1) := by positivity
    gcongr
  have : 0 ≤ (n : ℝ) * x ^ (-A) := by positivity
  linarith

end DigitSums.D8TheoremZProof

#print axioms DigitSums.D8TheoremZProof.Scls_two_step
#print axioms DigitSums.D8TheoremZProof.dec_odd_wp_gen
#print axioms DigitSums.D8TheoremZProof.thmZ_of_published
