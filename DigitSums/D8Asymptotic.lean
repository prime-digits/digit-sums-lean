/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L025 (Part 1: Paper D8 Subsection 6.7 — Lemma 6.47 & Theorem 6.48):
- `pvcc-lem:int-active` (a) and (b): unconditional cancellation bounds for the odd-integer model
  `M_n(α) = 2 ∑_{1 ≤ m < n, m odd} e(α D(m))`.
- `pvcc-thm:asymptotic-base2`: exact zero-count cases (`n = 2^k - 1` odd `k`, `n = 4^m`),
  and the asymptotic formula `∑_{p < n, s(p) = s(n - p)} log p = 2 Z(n) + O(n / L)` wired
  from `pvcc-lem:int-active`, `D8Assembly`, and the five-row partition.
-/
import Mathlib
import DigitSums.D8Analytic3
import DigitSums.D8Assembly
import DigitSums.D8Coverage
import DigitSums.D8Interfaces
import DigitSums.D8TheoremNI

set_option autoImplicit false

namespace DigitSums.D8Asymptotic

open Finset Real ArithmeticFunction DigitSums DigitSums.ClassicalIneq DigitSums.D8Coverage
  DigitSums.D8Interfaces DigitSums.D8Analytic2 DigitSums.D8Analytic3 DigitSums.D8Assembly
open Filter Topology

/-! ## 1. Definitions of `Z(n)` and `M_n(α)` -/

/-- `Z(n) = #{1 ≤ m < n : m odd, s(m) = s(n - m)}`. -/
def Zcount (n : ℕ) : ℕ :=
  ((Ico 1 n).filter (fun m => Odd m ∧ s m = s (n - m))).card

/-- `M_n(α) = 2 ∑_{1 ≤ m < n, m odd} e(α D(m))`. -/
noncomputable def Mn (n : ℕ) (α : ℝ) : ℂ :=
  2 * ∑ m ∈ (Ico 1 n).filter Odd, e (α * Dn n m)

private lemma norm_e_one (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = (((2 * π * t : ℝ) : ℂ) * Complex.I) by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_eC_one (t : ℝ) : ‖eC t‖ = 1 := by
  unfold eC
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = (((2 * π * t : ℝ) : ℂ) * Complex.I) by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_Mn (n : ℕ) : Continuous fun α => Mn n α := by
  unfold Mn e Dn; fun_prop

theorem Mn_re (n : ℕ) (α : ℝ) :
    (Mn n α).re = 2 * ∑ m ∈ (Ico 1 n).filter Odd, Real.cos (2 * π * (Dz n m : ℤ) * α) := by
  unfold Mn
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  unfold e Dn Dz
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((α * ((s m : ℝ) - s (n - m)) : ℝ) : ℂ) =
      (((2 * π * (((s m : ℤ) - (s (n - m) : ℤ) : ℤ) : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.exp_ofReal_mul_I_re]

/-- Orthogonality for `M_n`: `∫_a^{a+1} Re M_n(α) dα = 2 Z(n)`. -/
theorem integral_Mn_re (n : ℕ) (a : ℝ) :
    ∫ α in a..a + 1, (Mn n α).re = 2 * (Zcount n : ℝ) := by
  simp_rw [Mn_re]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun m _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
  congr 1
  calc ∑ m ∈ (Ico 1 n).filter Odd, ∫ α in a..a + 1, Real.cos (2 * π * (Dz n m : ℤ) * α)
      = ∑ m ∈ (Ico 1 n).filter Odd, (if s m = s (n - m) then (1 : ℝ) else 0) := by
        refine sum_congr rfl fun m _ => ?_
        rw [integral_cos_int]
        unfold Dz
        by_cases h : s m = s (n - m)
        · simp [h]
        · have : (s m : ℤ) - s (n - m) ≠ 0 := by omega
          simp [h, this]
    _ = (((Ico 1 n).filter Odd).filter (fun m => s m = s (n - m))).card := by
        rw [Finset.sum_boole]
    _ = (Zcount n : ℝ) := by
        unfold Zcount
        congr 1; rw [Finset.filter_filter]

/-! ## 2. Elementary cosine bound: `cos(π x) ≤ 1 - 4 x²` on `[0, 1/2]` -/

/-- For `x ∈ [0, 1/2]`, `cos(π x) ≤ 1 - 4 x²`. -/
theorem cos_pi_le_one_sub_four_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.cos (π * x) ≤ 1 - 4 * x ^ 2 := by
  set h : ℝ → ℝ := fun t => 1 - 4 * t ^ 2 - Real.cos (π * t)
  set h' : ℝ → ℝ := fun t => -8 * t + π * Real.sin (π * t)
  set h'' : ℝ → ℝ := fun t => π ^ 2 * Real.cos (π * t) - 8
  have hd1 : ∀ t, HasDerivAt h (h' t) t := fun t => by
    have h1 : HasDerivAt (fun v : ℝ => 1 - 4 * v ^ 2) (-8 * t) t := by
      have := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul 4)
      convert this using 1; ring
    have hmul : HasDerivAt (fun v : ℝ => π * v) π t := by
      simpa using (hasDerivAt_id' t).const_mul π
    have h2 : HasDerivAt (fun v : ℝ => Real.cos (π * v)) (-Real.sin (π * t) * π) t :=
      (Real.hasDerivAt_cos (π * t)).comp t hmul
    convert h1.sub h2 using 1; dsimp [h']; ring
  have hd2 : ∀ t, HasDerivAt h' (h'' t) t := fun t => by
    have h1 : HasDerivAt (fun v : ℝ => -8 * v) (-8) t := by
      simpa using (hasDerivAt_id' t).const_mul (-8 : ℝ)
    have hmul : HasDerivAt (fun v : ℝ => π * v) π t := by
      simpa using (hasDerivAt_id' t).const_mul π
    have h2 : HasDerivAt (fun v : ℝ => π * Real.sin (π * v)) (π * (Real.cos (π * t) * π)) t :=
      ((Real.hasDerivAt_sin (π * t)).comp t hmul).const_mul π
    convert h1.add h2 using 1; dsimp [h'']; ring
  have hpi_lo : (3.14 : ℝ) < π := by linarith [Real.pi_gt_d4]
  have h8pi2_lt : 8 / π ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have h8pi2_pos : 0 < 8 / π ^ 2 := by positivity
  set x₀ : ℝ := Real.arccos (8 / π ^ 2) / π
  have hx₀_pos : 0 < x₀ := by
    dsimp [x₀]; exact div_pos (Real.arccos_pos.mpr h8pi2_lt) Real.pi_pos
  have hx₀_lt : x₀ < 1 / 2 := by
    dsimp [x₀]; rw [div_lt_iff₀ Real.pi_pos]
    linarith [Real.arccos_lt_pi_div_two.mpr h8pi2_pos]
  have hcos_x₀ : Real.cos (π * x₀) = 8 / π ^ 2 := by
    dsimp [x₀]
    rw [mul_div_cancel₀ _ (ne_of_gt Real.pi_pos), Real.cos_arccos (by linarith) (le_of_lt h8pi2_lt)]
  have hh'_nn : ∀ t ∈ Set.Icc (0 : ℝ) x₀, 0 ≤ h' t := by
    have hm : MonotoneOn h' (Set.Icc 0 x₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀)
      · exact fun t _ => (hd2 t).continuousAt.continuousWithinAt
      · exact fun t _ => (hd2 t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hd2 t).deriv]
        dsimp [h'']
        have hcos_ge : Real.cos (π * x₀) ≤ Real.cos (π * t) :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, hx₀_lt, Real.pi_pos]⟩
            ⟨by nlinarith [hx₀_pos, Real.pi_pos], by nlinarith [hx₀_lt, Real.pi_pos]⟩
            (mul_le_mul_of_nonneg_left (le_of_lt ht.2) (le_of_lt Real.pi_pos))
        rw [hcos_x₀] at hcos_ge
        have : 8 ≤ π ^ 2 * Real.cos (π * t) := by
          have := mul_le_mul_of_nonneg_left hcos_ge (by positivity : (0 : ℝ) ≤ π ^ 2)
          rwa [mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos Real.pi_pos))] at this
        linarith
    intro t ht
    have h0 : h' 0 = 0 := by simp [h']
    linarith [hm ⟨le_refl 0, le_of_lt hx₀_pos⟩ ht ht.1]
  have hh_nn_left : ∀ t ∈ Set.Icc (0 : ℝ) x₀, 0 ≤ h t := by
    have hm : MonotoneOn h (Set.Icc 0 x₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀)
      · exact fun t _ => (hd1 t).continuousAt.continuousWithinAt
      · exact fun t _ => (hd1 t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hd1 t).deriv]
        exact hh'_nn t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    intro t ht
    have h0 : h 0 = 0 := by simp [h]
    linarith [hm ⟨le_refl 0, le_of_lt hx₀_pos⟩ ht ht.1]
  by_cases hx_le : x ≤ x₀
  · have := hh_nn_left x ⟨hx0, hx_le⟩
    dsimp [h] at this; linarith
  · push Not at hx_le
    have hconc : ConcaveOn ℝ (Set.Icc x₀ (1 / 2)) h := by
      apply concaveOn_of_deriv2_nonpos (convex_Icc x₀ (1 / 2))
      · exact fun t _ => (hd1 t).continuousAt.continuousWithinAt
      · exact fun t _ => (hd1 t).differentiableAt.differentiableWithinAt
      · intro t _
        have heq : deriv h = h' := funext fun u => (hd1 u).deriv
        rw [heq]; exact (hd2 t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have heq : deriv h = h' := funext fun u => (hd1 u).deriv
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, heq,
          (hd2 t).deriv]
        dsimp [h'']
        have hcos_le : Real.cos (π * t) ≤ Real.cos (π * x₀) :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨by nlinarith [hx₀_pos, Real.pi_pos], by nlinarith [hx₀_lt, Real.pi_pos]⟩
            ⟨by nlinarith [ht.1, hx₀_pos, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
            (mul_le_mul_of_nonneg_left (le_of_lt ht.1) (le_of_lt Real.pi_pos))
        rw [hcos_x₀] at hcos_le
        have : π ^ 2 * Real.cos (π * t) ≤ 8 := by
          have := mul_le_mul_of_nonneg_left hcos_le (by positivity : (0 : ℝ) ≤ π ^ 2)
          rwa [mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos Real.pi_pos))] at this
        linarith
    have hx₀_ge : 0 ≤ h x₀ := hh_nn_left x₀ ⟨le_of_lt hx₀_pos, le_refl _⟩
    have hhalf : h (1 / 2) = 0 := by
      dsimp [h]; rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.cos_pi_div_two]; norm_num
    set a := (1 / 2 - x) / (1 / 2 - x₀)
    set b := (x - x₀) / (1 / 2 - x₀)
    have hden : 0 < 1 / 2 - x₀ := by linarith
    have hne : 1 - 2 * x₀ ≠ 0 := by linarith
    have ha : 0 ≤ a := div_nonneg (by linarith) (le_of_lt hden)
    have hb : 0 ≤ b := div_nonneg (by linarith) (le_of_lt hden)
    have hab : a + b = 1 := by
      dsimp [a, b]; rw [← add_div, div_eq_one_iff_eq (ne_of_gt hden)]; ring
    have hxcomb : a • x₀ + b • (1 / 2 : ℝ) = x := by
      change a * x₀ + b * (1 / 2 : ℝ) = x
      dsimp [a, b]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff (ne_of_gt hden)]; ring
    have hineq := hconc.2 ⟨le_refl x₀, le_of_lt hx₀_lt⟩ ⟨le_of_lt hx₀_lt, le_refl _⟩ ha hb hab
    rw [hxcomb, hhalf] at hineq
    change a * h x₀ + b * 0 ≤ h x at hineq
    have : 0 ≤ a * h x₀ := mul_nonneg ha hx₀_ge
    dsimp [h] at hineq; linarith

theorem abs_cos_pi_le (t : ℝ) : |Real.cos (π * t)| ≤ 1 - 4 * distInt t ^ 2 := by
  have hd0 : 0 ≤ distInt t := abs_nonneg _
  have hd1 : distInt t ≤ 1 / 2 := abs_sub_round t
  have hcos_eq : |Real.cos (π * t)| = Real.cos (π * distInt t) := by
    have h1 : π * t = π * (t - round t) + (round t : ℤ) * π := by ring
    rw [h1, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have h2 : Real.cos (π * (t - round t)) = Real.cos (π * |t - round t|) := by
      rcases le_or_gt 0 (t - round t) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, mul_neg, Real.cos_neg]
    rw [h2]
    unfold distInt at hd0 hd1
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
  rw [hcos_eq]
  exact cos_pi_le_one_sub_four_sq hd0 hd1

theorem half_one_add_abs_cos_le_exp (α : ℝ) :
    (1 + |Real.cos (2 * π * α)|) / 2 ≤ Real.exp (-2 * distInt (2 * α) ^ 2) := by
  have h1 := abs_cos_pi_le (2 * α)
  rw [show π * (2 * α) = 2 * π * α by ring] at h1
  have h2 : (1 + |Real.cos (2 * π * α)|) / 2 ≤ 1 - 2 * distInt (2 * α) ^ 2 := by linarith
  exact le_trans h2 (by linarith [Real.add_one_le_exp (-2 * distInt (2 * α) ^ 2)])

/-! ## 3. Lemma 6.47(a) (`pvcc-lem:int-active` (a)): unconditional carry-chain decay -/

private lemma norm_g_le_one (t N : ℕ) (α : ℝ) (c b : Bool) (θ : ℝ) (u : ℕ) :
    ‖D8Analytic3.g t N α c b θ u‖ ≤ 1 := by
  unfold D8Analytic3.g
  split_ifs
  · rw [norm_mul, norm_eC_one, norm_eC_one, mul_one]
  · simp

private lemma norm_G_le_one (t N : ℕ) (α : ℝ) (c b : Bool) (θ : ℝ) :
    ‖D8Analytic3.G t N α c b θ‖ ≤ 1 := by
  unfold D8Analytic3.G
  rw [norm_mul, one_div, norm_inv, norm_pow, Complex.norm_ofNat]
  have hsum : ‖∑ u ∈ range (2 ^ t), D8Analytic3.g t N α c b θ u‖ ≤ (2 ^ t : ℝ) := by
    calc ‖∑ u ∈ range (2 ^ t), D8Analytic3.g t N α c b θ u‖
        ≤ ∑ u ∈ range (2 ^ t), ‖D8Analytic3.g t N α c b θ u‖ := norm_sum_le _ _
      _ ≤ ∑ _u ∈ range (2 ^ t), (1 : ℝ) := sum_le_sum fun u _ => norm_g_le_one t N α c b θ u
      _ = (2 ^ t : ℝ) := by simp
  have hpos : (0 : ℝ) < 2 ^ t := by positivity
  rw [inv_mul_le_iff₀ hpos, mul_one]
  exact hsum

private lemma norm_ph_zero (α : ℝ) (d : ℕ) (c u0 : Bool) :
    ‖D8Analytic3.ph α 0 d c u0‖ = 1 := by
  unfold D8Analytic3.ph
  rw [norm_mul, norm_eC_one, norm_eC_one, mul_one]

private lemma ph_stuck_sum (α : ℝ) (d : ℕ) (hd : d < 2) (c : Bool) (hstuck : c.toNat ≠ d) :
    D8Analytic3.c1f d c false = c ∧ D8Analytic3.c1f d c true = c ∧
    ‖D8Analytic3.ph α 0 d c false + D8Analytic3.ph α 0 d c true‖ = 2 * |Real.cos (2 * π * α)| := by
  have hcos : ‖eC α + eC (-α)‖ = 2 * |Real.cos (2 * π * α)| := by
    have hsum : eC α + eC (-α) = ((2 * Real.cos (2 * π * α) : ℝ) : ℂ) := by
      unfold eC
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((α : ℝ) : ℂ) =
          ((2 * π * α : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-α : ℝ) : ℂ) =
          -(((2 * π * α : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [h1, h2]; push_cast; ring
    rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  interval_cases d <;> cases c <;> simp_all [D8Analytic3.c1f, D8Analytic3.ph, D8Analytic3.v0f, eC_zero]
  · rw [add_comm]; exact hcos
  · rw [add_comm]; exact hcos

private lemma norm_G_step_one (t N : ℕ) (hN : N < 2 ^ (t + 1)) (α : ℝ) (c : Bool) :
    ‖D8Analytic3.G (t + 1) N α c false 0‖ ≤
      max ‖D8Analytic3.G t (N / 2) α false false 0‖ ‖D8Analytic3.G t (N / 2) α true false 0‖ := by
  rw [D8Analytic3.G_succ t N hN α 0 c false, mul_zero]
  have htri := norm_add_le
    (D8Analytic3.ph α 0 (N % 2) c false * D8Analytic3.G t (N / 2) α (D8Analytic3.c1f (N % 2) c false) false 0)
    (D8Analytic3.ph α 0 (N % 2) c true * D8Analytic3.G t (N / 2) α (D8Analytic3.c1f (N % 2) c true) false 0)
  rw [norm_mul, norm_mul, norm_ph_zero, norm_ph_zero, one_mul, one_mul] at htri
  have h1 : ‖D8Analytic3.G t (N / 2) α (D8Analytic3.c1f (N % 2) c false) false 0‖ ≤
      max ‖D8Analytic3.G t (N / 2) α false false 0‖ ‖D8Analytic3.G t (N / 2) α true false 0‖ := by
    cases D8Analytic3.c1f (N % 2) c false <;> [exact le_max_left _ _; exact le_max_right _ _]
  have h2 : ‖D8Analytic3.G t (N / 2) α (D8Analytic3.c1f (N % 2) c true) false 0‖ ≤
      max ‖D8Analytic3.G t (N / 2) α false false 0‖ ‖D8Analytic3.G t (N / 2) α true false 0‖ := by
    cases D8Analytic3.c1f (N % 2) c true <;> [exact le_max_left _ _; exact le_max_right _ _]
  rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  linarith

private lemma norm_G_step_stuck (t N : ℕ) (hN : N < 2 ^ (t + 1)) (α : ℝ) (c : Bool)
    (hstuck : c.toNat ≠ N % 2) :
    ‖D8Analytic3.G (t + 1) N α c false 0‖ ≤
      |Real.cos (2 * π * α)| * ‖D8Analytic3.G t (N / 2) α c false 0‖ := by
  rw [D8Analytic3.G_succ t N hN α 0 c false, mul_zero]
  obtain ⟨hc1, hc2, hph⟩ := ph_stuck_sum α (N % 2) (Nat.mod_lt _ (by norm_num)) c hstuck
  rw [hc1, hc2, ← add_mul, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, hph]
  linarith

private lemma norm_G_step_two (t N : ℕ) (hN : N < 2 ^ (t + 2)) (α : ℝ) (c : Bool) :
    ‖D8Analytic3.G (t + 2) N α c false 0‖ ≤
      ((1 + |Real.cos (2 * π * α)|) / 2) *
        max ‖D8Analytic3.G t (N / 4) α false false 0‖ ‖D8Analytic3.G t (N / 4) α true false 0‖ := by
  set M := max ‖D8Analytic3.G t (N / 4) α false false 0‖ ‖D8Analytic3.G t (N / 4) α true false 0‖
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  have hcos_le : |Real.cos (2 * π * α)| ≤ 1 := Real.abs_cos_le_one _
  have hN1 : N / 2 < 2 ^ (t + 1) := by
    have : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by ring
    omega
  have hdiv : (N / 2) / 2 = N / 4 := by omega
  by_cases hstuck : c.toNat ≠ N % 2
  · have h1 := norm_G_step_stuck (t + 1) N hN α c hstuck
    have h2 := norm_G_step_one t (N / 2) hN1 α c
    rw [hdiv] at h2
    have h3 : |Real.cos (2 * π * α)| * ‖D8Analytic3.G (t + 1) (N / 2) α c false 0‖ ≤
        |Real.cos (2 * π * α)| * M := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have h4 : |Real.cos (2 * π * α)| * M ≤ ((1 + |Real.cos (2 * π * α)|) / 2) * M :=
      mul_le_mul_of_nonneg_right (by linarith) hM_nn
    linarith
  · push Not at hstuck
    rw [D8Analytic3.G_succ (t + 1) N hN α 0 c false, mul_zero]
    have hcf : D8Analytic3.c1f (N % 2) c false = false := by
      cases c <;> simp [D8Analytic3.c1f, ← hstuck]
    have hct : D8Analytic3.c1f (N % 2) c true = true := by
      cases c <;> simp [D8Analytic3.c1f, ← hstuck]
    rw [hcf, hct, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have htri := norm_add_le
      (D8Analytic3.ph α 0 (N % 2) c false * D8Analytic3.G (t + 1) (N / 2) α false false 0)
      (D8Analytic3.ph α 0 (N % 2) c true * D8Analytic3.G (t + 1) (N / 2) α true false 0)
    rw [norm_mul, norm_mul, norm_ph_zero, norm_ph_zero, one_mul, one_mul] at htri
    have hbound : ‖D8Analytic3.G (t + 1) (N / 2) α false false 0‖ +
        ‖D8Analytic3.G (t + 1) (N / 2) α true false 0‖ ≤ (1 + |Real.cos (2 * π * α)|) * M := by
      rcases Nat.mod_two_eq_zero_or_one (N / 2) with hd1 | hd1
      · have hs : ‖D8Analytic3.G (t + 1) (N / 2) α true false 0‖ ≤ |Real.cos (2 * π * α)| * M := by
          have h1 := norm_G_step_stuck t (N / 2) hN1 α true (by simp [hd1])
          rw [hdiv] at h1
          exact le_trans h1 (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
        have hf : ‖D8Analytic3.G (t + 1) (N / 2) α false false 0‖ ≤ M := by
          have h1 := norm_G_step_one t (N / 2) hN1 α false
          rw [hdiv] at h1; exact h1
        linarith
      · have hs : ‖D8Analytic3.G (t + 1) (N / 2) α false false 0‖ ≤ |Real.cos (2 * π * α)| * M := by
          have h1 := norm_G_step_stuck t (N / 2) hN1 α false (by simp [hd1])
          rw [hdiv] at h1
          exact le_trans h1 (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
        have ht : ‖D8Analytic3.G (t + 1) (N / 2) α true false 0‖ ≤ M := by
          have h1 := norm_G_step_one t (N / 2) hN1 α true
          rw [hdiv] at h1; exact h1
        linarith
    linarith

private lemma norm_G_decay (α : ℝ) :
    ∀ m t N, N < 2 ^ (t + 2 * m) → ∀ c : Bool,
      ‖D8Analytic3.G (t + 2 * m) N α c false 0‖ ≤ ((1 + |Real.cos (2 * π * α)|) / 2) ^ m := by
  intro m
  induction m with
  | zero =>
    intro t N _ c
    simpa using norm_G_le_one t N α c false 0
  | succ m ih =>
    intro t N hN c
    have hstep := norm_G_step_two (t + 2 * m) N (by simpa [Nat.mul_succ, Nat.add_assoc] using hN) α c
    have hN4 : N / 4 < 2 ^ (t + 2 * m) := by
      have : 2 ^ (t + 2 * (m + 1)) = 4 * 2 ^ (t + 2 * m) := by ring
      omega
    have hmax : max ‖D8Analytic3.G (t + 2 * m) (N / 4) α false false 0‖
        ‖D8Analytic3.G (t + 2 * m) (N / 4) α true false 0‖ ≤
        ((1 + |Real.cos (2 * π * α)|) / 2) ^ m :=
      max_le (ih t (N / 4) hN4 false) (ih t (N / 4) hN4 true)
    have hnn : 0 ≤ (1 + |Real.cos (2 * π * α)|) / 2 := by positivity
    calc ‖D8Analytic3.G (t + 2 * (m + 1)) N α c false 0‖
        = ‖D8Analytic3.G ((t + 2 * m) + 2) N α c false 0‖ := by ring_nf
      _ ≤ ((1 + |Real.cos (2 * π * α)|) / 2) *
            max ‖D8Analytic3.G (t + 2 * m) (N / 4) α false false 0‖
                ‖D8Analytic3.G (t + 2 * m) (N / 4) α true false 0‖ := hstep
      _ ≤ ((1 + |Real.cos (2 * π * α)|) / 2) * ((1 + |Real.cos (2 * π * α)|) / 2) ^ m :=
            mul_le_mul_of_nonneg_left hmax hnn
      _ = ((1 + |Real.cos (2 * π * α)|) / 2) ^ (m + 1) := by rw [pow_succ']

private lemma Mn_eq_odd_sum {L n : ℕ} (hL : 1 ≤ L) (hn : n < 2 ^ L) (α : ℝ) :
    Mn n α + (if Odd n then 2 * e (α * Dn n n) else 0) =
      (2 : ℂ) ^ L * (D8Analytic3.ph α 0 (n % 2) false true *
        D8Analytic3.G (L - 1) (n / 2) α (D8Analytic3.c1f (n % 2) false true) false 0) := by
  have hL1 : L = (L - 1) + 1 := by omega
  have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by conv_lhs => rw [hL1, pow_succ']
  have hrhs : (2 : ℂ) ^ L * (D8Analytic3.ph α 0 (n % 2) false true *
      D8Analytic3.G (L - 1) (n / 2) α (D8Analytic3.c1f (n % 2) false true) false 0) =
      2 * ∑ u' ∈ range (2 ^ (L - 1)), D8Analytic3.g L n α false false 0 (2 * u' + 1) := by
    unfold D8Analytic3.G
    have hpow : (2 : ℂ) ^ L = 2 * (2 : ℂ) ^ (L - 1) := by exact_mod_cast h2L
    have hne : ((2 : ℂ) ^ (L - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hpow, mul_assoc, ← mul_assoc ((2 : ℂ) ^ (L - 1)), mul_comm ((2 : ℂ) ^ (L - 1)),
      mul_assoc (D8Analytic3.ph _ _ _ _ _), ← mul_assoc ((2 : ℂ) ^ (L - 1)),
      mul_one_div_cancel hne, one_mul, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun u' hu' => ?_
    have hN' : n < 2 ^ ((L - 1) + 1) := by rwa [← hL1]
    have hg := D8Analytic3.g_succ (L - 1) n hN' α 0 false false true u' (mem_range.mp hu')
    rw [← hL1, Bool.toNat_true, mul_zero] at hg
    exact hg.symm
  rw [hrhs]
  have hbij : ∑ u' ∈ range (2 ^ (L - 1)), D8Analytic3.g L n α false false 0 (2 * u' + 1) =
      ∑ m ∈ (Icc 1 n).filter Odd, e (α * Dn n m) := by
    have hg_eq : ∀ u' ∈ range (2 ^ (L - 1)),
        D8Analytic3.g L n α false false 0 (2 * u' + 1) =
          if 2 * u' + 1 ≤ n then e (α * Dn n (2 * u' + 1)) else 0 := by
      intro u' _
      unfold D8Analytic3.g
      simp only [Bool.toNat_false, add_zero, zero_mul, eC_zero, mul_one, decide_eq_false_iff_not, not_lt]
      split_ifs with hle
      · have hmod : (n + 2 ^ L - (2 * u' + 1) - 0) % 2 ^ L = n - (2 * u' + 1) := by
          rw [Nat.sub_zero, show n + 2 ^ L - (2 * u' + 1) = (n - (2 * u' + 1)) + 2 ^ L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        rfl
      · rfl
    rw [sum_congr rfl hg_eq, ← sum_filter]
    refine Finset.sum_bij (fun u' _ => 2 * u' + 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u' hu'
      simp only [mem_filter, mem_range, mem_Icc] at hu' ⊢
      exact ⟨⟨by omega, hu'.2⟩, ⟨u', rfl⟩⟩
    · intro u₁ _ u₂ _ h; omega
    · intro m hm
      simp only [mem_filter, mem_Icc] at hm
      rcases hm.2 with ⟨k, rfl⟩
      exact ⟨k, by simp only [mem_filter, mem_range]; exact ⟨by omega, hm.1.2⟩, rfl⟩
  rw [hbij]
  unfold Mn
  by_cases hodd : Odd n
  · simp only [hodd, ↓reduceIte]
    have hsplit : (Icc 1 n).filter Odd = insert n ((Ico 1 n).filter Odd) := by
      ext m; simp only [mem_filter, mem_Icc, mem_Ico, mem_insert]
      have hn1 : 1 ≤ n := hodd.pos
      constructor
      · rintro ⟨⟨h1, h2⟩, ho⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨h1, hlt⟩, ho⟩
      · rintro (hmn | ⟨⟨h1, h2⟩, ho⟩)
        · rw [hmn]; exact ⟨⟨hn1, le_refl n⟩, hodd⟩
        · exact ⟨⟨h1, le_of_lt h2⟩, ho⟩
    rw [hsplit, Finset.sum_insert (by simp)]
    ring
  · simp only [hodd, ↓reduceIte, add_zero]
    congr 2
    ext m; simp only [mem_filter, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, ho⟩; exact ⟨⟨h1, le_of_lt h2⟩, ho⟩
    · rintro ⟨⟨h1, h2⟩, ho⟩
      have hne : m ≠ n := by rintro rfl; exact hodd ho
      exact ⟨⟨h1, lt_of_le_of_ne h2 hne⟩, ho⟩

/-- **Paper: D8 Subsection 6.7, Lemma 6.47 (`pvcc-lem:int-active`) (a), unconditional.**
For every `L ≥ 3`, `n ∈ [2^{L-1}, 2^L)`, and `α ∈ ℝ`:
`|M_n(α)| ≤ 2 + 2^L exp(-2 ‖2α‖² ⌊(L - 1) / 2⌋)`. -/
theorem lem_int_active_a {L n : ℕ} (hL : 3 ≤ L) (hn : n < 2 ^ L) (α : ℝ) :
    ‖Mn n α‖ ≤ 2 + (2 : ℝ) ^ L * Real.exp (-2 * distInt (2 * α) ^ 2 * (((L - 1) / 2 : ℕ) : ℝ)) := by
  have heq := Mn_eq_odd_sum (by omega : 1 ≤ L) hn α
  have htri : ‖Mn n α‖ ≤ ‖Mn n α + (if Odd n then 2 * e (α * Dn n n) else 0)‖ +
      ‖if Odd n then 2 * e (α * Dn n n) else 0‖ := by
    have := norm_sub_le (Mn n α + (if Odd n then 2 * e (α * Dn n n) else 0))
      (if Odd n then 2 * e (α * Dn n n) else 0)
    simpa using this
  have herr : ‖if Odd n then 2 * e (α * Dn n n) else 0‖ ≤ 2 := by
    split_ifs
    · rw [norm_mul, Complex.norm_ofNat, norm_e_one, mul_one]
    · norm_num
  have hrhs_norm : ‖Mn n α + (if Odd n then 2 * e (α * Dn n n) else 0)‖ =
      (2 : ℝ) ^ L * ‖D8Analytic3.G (L - 1) (n / 2) α (D8Analytic3.c1f (n % 2) false true) false 0‖ := by
    rw [heq, norm_mul, norm_pow, Complex.norm_ofNat, norm_mul, norm_ph_zero, one_mul]
  have hsplit : L - 1 = (L - 1) % 2 + 2 * ((L - 1) / 2) := by omega
  have hN' : n / 2 < 2 ^ (L - 1) := by
    have : 2 ^ L = 2 * 2 ^ (L - 1) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
    omega
  have hdec : ‖D8Analytic3.G (L - 1) (n / 2) α (D8Analytic3.c1f (n % 2) false true) false 0‖ ≤
      ((1 + |Real.cos (2 * π * α)|) / 2) ^ ((L - 1) / 2) := by
    have haux : ∀ k, k = (L - 1) % 2 + 2 * ((L - 1) / 2) → n / 2 < 2 ^ k →
        ‖D8Analytic3.G k (n / 2) α (D8Analytic3.c1f (n % 2) false true) false 0‖ ≤
          ((1 + |Real.cos (2 * π * α)|) / 2) ^ ((L - 1) / 2) := by
      rintro k rfl hk; exact norm_G_decay α ((L - 1) / 2) ((L - 1) % 2) (n / 2) hk _
    exact haux (L - 1) hsplit hN'
  have hexp : ((1 + |Real.cos (2 * π * α)|) / 2) ^ ((L - 1) / 2) ≤
      Real.exp (-2 * distInt (2 * α) ^ 2 * (((L - 1) / 2 : ℕ) : ℝ)) := by
    have h1 := half_one_add_abs_cos_le_exp α
    have h2 : ((1 + |Real.cos (2 * π * α)|) / 2) ^ ((L - 1) / 2) ≤
        (Real.exp (-2 * distInt (2 * α) ^ 2)) ^ ((L - 1) / 2) :=
      pow_le_pow_left₀ (by positivity) h1 _
    have h3 : (Real.exp (-2 * distInt (2 * α) ^ 2)) ^ ((L - 1) / 2) =
        Real.exp (-2 * distInt (2 * α) ^ 2 * (((L - 1) / 2 : ℕ) : ℝ)) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    linarith
  have hmul : (2 : ℝ) ^ L * ‖D8Analytic3.G (L - 1) (n / 2) α (D8Analytic3.c1f (n % 2) false true) false 0‖ ≤
      (2 : ℝ) ^ L * Real.exp (-2 * distInt (2 * α) ^ 2 * (((L - 1) / 2 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (le_trans hdec hexp) (by positivity)
  linarith only [htri, herr, hrhs_norm, hmul]

/-! ## 4. Lemma 6.47(b) (`pvcc-lem:int-active` (b)): unconditional via `D8Analytic3.lem_wg15_add` -/

private lemma testBit_eq_decide_bit (n j : ℕ) : n.testBit j = decide (bit n j = 1) := by
  unfold bit
  rw [Nat.testBit_eq_decide_div_mod_eq]

private lemma Tbits_eq_Ttot (n L : ℕ) : Tbits n L = Ttot n L := by
  unfold Tbits Tcnt D8Analytic2.trans Ttot Tj
  simp only [zero_add, Finset.sum_boole, Nat.cast_id]
  apply congrArg Finset.card
  ext j
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hj, hne⟩
    refine ⟨by omega, by positivity, by exact_mod_cast (by omega : j + 1 < L), ?_⟩
    rw [testBit_eq_decide_bit, testBit_eq_decide_bit] at hne
    intro heq; exact hne (by simp [heq])
  · rintro ⟨hj, _, hj1, hne⟩
    have hjlt : j < L - 1 := by
      have : ((j + 1 : ℕ) : ℝ) < (L : ℝ) := by push_cast; exact hj1
      have : j + 1 < L := by exact_mod_cast this
      omega
    refine ⟨hjlt, ?_⟩
    rw [testBit_eq_decide_bit, testBit_eq_decide_bit]
    have hb1 : bit n j < 2 := by unfold bit; exact Nat.mod_lt _ (by norm_num)
    have hb2 : bit n (j + 1) < 2 := by unfold bit; exact Nat.mod_lt _ (by norm_num)
    interval_cases (bit n j) <;> interval_cases (bit n (j + 1)) <;> simp_all

/-- **Paper: D8 Subsection 6.7, Lemma 6.47 (`pvcc-lem:int-active`) (b), unconditional.**
For every `L ≥ 3`, `n < 2^L`, and `|δ| ≤ 1 / (120 π)`:
`|M_n(1/2 + δ)| ≤ 2 + 2^{L+1} (4/5)^{⌊T(n)/3⌋}`. -/
theorem lem_int_active_b {L n : ℕ} (_hL : 3 ≤ L) (hn : n < 2 ^ L) {δ : ℝ}
    (hδ : |δ| ≤ 1 / (120 * π)) :
    ‖Mn n (1 / 2 + δ)‖ ≤ 2 + (2 : ℝ) ^ (L + 1) * (4 / 5 : ℝ) ^ (Ttot n L / 3) := by
  have hdiff : Mn n (1 / 2 + δ) + (if Odd n then 2 * e ((1 / 2 + δ) * Dn n n) else 0) =
      (2 : ℂ) ^ L * (expAvg L n (1 / 2 + δ) false 0 - expAvg L n (1 / 2 + δ) false (1 / 2)) := by
    unfold expAvg
    have hne : ((2 : ℂ) ^ L) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [← mul_sub, ← mul_assoc, mul_one_div_cancel hne, one_mul, ← Finset.sum_sub_distrib]
    have hterm : ∀ u ∈ range (2 ^ L),
        (if decide (n < u) = false then
          eC ((1 / 2 + δ) * ((bs u : ℝ) - bs ((n + 2 ^ L - u) % 2 ^ L))) * eC (0 * (u : ℝ)) else 0) -
        (if decide (n < u) = false then
          eC ((1 / 2 + δ) * ((bs u : ℝ) - bs ((n + 2 ^ L - u) % 2 ^ L))) * eC ((1 / 2 : ℝ) * (u : ℝ)) else 0) =
        if u ≤ n ∧ Odd u then 2 * e ((1 / 2 + δ) * Dn n u) else 0 := by
      intro u _
      simp only [decide_eq_false_iff_not, not_lt, zero_mul, eC_zero, mul_one]
      by_cases hle : u ≤ n
      · simp only [hle, ↓reduceIte, true_and]
        have hmod : (n + 2 ^ L - u) % 2 ^ L = n - u := by
          rw [show n + 2 ^ L - u = (n - u) + 2 ^ L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have heq_e : eC ((1 / 2 + δ) * ((bs u : ℝ) - bs (n - u))) = e ((1 / 2 + δ) * Dn n u) := rfl
        rw [heq_e]
        rcases Nat.even_or_odd u with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hnodd : ¬ Odd u := by rw [Nat.not_odd_iff_even]; exact ⟨k, hk⟩
          simp only [hnodd, ↓reduceIte]
          have he : eC ((1 / 2 : ℝ) * (u : ℝ)) = 1 := by
            rw [show (1 / 2 : ℝ) * (u : ℝ) = ((k : ℤ) : ℝ) by rw [hk]; push_cast; ring, eC_intCast]
          rw [he, mul_one, sub_self]
        · have hodd : Odd u := ⟨k, hk⟩
          simp only [hodd, ↓reduceIte]
          have he : eC ((1 / 2 : ℝ) * (u : ℝ)) = -1 := by
            rw [show (1 / 2 : ℝ) * (u : ℝ) = (1 / 2 : ℝ) + ((k : ℤ) : ℝ) by rw [hk]; push_cast; ring,
              eC_add, eC_intCast, D8Analytic3.eC_half, mul_one]
          rw [he]; ring
      · simp [hle]
    rw [sum_congr rfl hterm, ← sum_filter]
    have hset : (range (2 ^ L)).filter (fun u => u ≤ n ∧ Odd u) = (Icc 1 n).filter Odd := by
      ext u; simp only [mem_filter, mem_range, mem_Icc]
      constructor
      · rintro ⟨_, hle, ho⟩; exact ⟨⟨ho.pos, hle⟩, ho⟩
      · rintro ⟨⟨_, hle⟩, ho⟩; exact ⟨by omega, hle, ho⟩
    rw [hset, ← Finset.mul_sum]
    unfold Mn
    by_cases hodd : Odd n
    · simp only [hodd, ↓reduceIte]
      have hsplit : (Icc 1 n).filter Odd = insert n ((Ico 1 n).filter Odd) := by
        ext m; simp only [mem_filter, mem_Icc, mem_Ico, mem_insert]
        constructor
        · rintro ⟨⟨h1, h2⟩, ho⟩
          rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨h1, hlt⟩, ho⟩
        · rintro (hmn | ⟨⟨h1, h2⟩, ho⟩)
          · rw [hmn]; exact ⟨⟨hodd.pos, le_refl n⟩, hodd⟩
          · exact ⟨⟨h1, le_of_lt h2⟩, ho⟩
      rw [hsplit, Finset.sum_insert (by simp)]; ring
    · simp only [hodd, ↓reduceIte, add_zero]
      congr 2
      ext m; simp only [mem_filter, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, ho⟩; exact ⟨⟨h1, le_of_lt h2⟩, ho⟩
      · rintro ⟨⟨h1, h2⟩, ho⟩
        have hne' : m ≠ n := by rintro rfl; exact hodd ho
        exact ⟨⟨h1, lt_of_le_of_ne h2 hne'⟩, ho⟩
  have htri : ‖Mn n (1 / 2 + δ)‖ ≤
      ‖Mn n (1 / 2 + δ) + (if Odd n then 2 * e ((1 / 2 + δ) * Dn n n) else 0)‖ +
      ‖if Odd n then 2 * e ((1 / 2 + δ) * Dn n n) else 0‖ := by
    have := norm_sub_le (Mn n (1 / 2 + δ) + (if Odd n then 2 * e ((1 / 2 + δ) * Dn n n) else 0))
      (if Odd n then 2 * e ((1 / 2 + δ) * Dn n n) else 0)
    simpa using this
  have herr : ‖if Odd n then 2 * e ((1 / 2 + δ) * Dn n n) else 0‖ ≤ 2 := by
    split_ifs
    · rw [norm_mul, Complex.norm_ofNat, norm_e_one, mul_one]
    · norm_num
  have ha0 := D8Analytic3.lem_wg15_add L n hn hδ false 0
  have ha1 := D8Analytic3.lem_wg15_add L n hn hδ false (1 / 2)
  rw [Tbits_eq_Ttot] at ha0 ha1
  rw [hdiff, norm_mul, norm_pow, Complex.norm_ofNat] at htri
  have hsub : ‖expAvg L n (1 / 2 + δ) false 0 - expAvg L n (1 / 2 + δ) false (1 / 2)‖ ≤
      2 * (4 / 5 : ℝ) ^ (Ttot n L / 3) := by
    calc _ ≤ ‖expAvg L n (1 / 2 + δ) false 0‖ + ‖expAvg L n (1 / 2 + δ) false (1 / 2)‖ :=
          norm_sub_le _ _
      _ ≤ (4 / 5 : ℝ) ^ (Ttot n L / 3) + (4 / 5 : ℝ) ^ (Ttot n L / 3) := add_le_add ha0 ha1
      _ = 2 * (4 / 5 : ℝ) ^ (Ttot n L / 3) := by ring
  have hmul : (2 : ℝ) ^ L * ‖expAvg L n (1 / 2 + δ) false 0 - expAvg L n (1 / 2 + δ) false (1 / 2)‖ ≤
      (2 : ℝ) ^ (L + 1) * (4 / 5 : ℝ) ^ (Ttot n L / 3) := by
    have h1 := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ L)
    have h2 : (2 : ℝ) ^ L * (2 * (4 / 5 : ℝ) ^ (Ttot n L / 3)) =
        (2 : ℝ) ^ (L + 1) * (4 / 5 : ℝ) ^ (Ttot n L / 3) := by rw [pow_succ]; ring
    linarith
  linarith

/-! ## 5. Theorem 6.48 (`pvcc-thm:asymptotic-base2`): zero-count cases and asymptotic formula -/

/-- Exact zero-count case 1: for `n = 2^k - 1` with `k` odd, both `primeSum n = 0` and `Zcount n = 0`. -/
theorem exc_mersenne_zero {k : ℕ} (hk : Odd k) :
    D8Coverage.primeSum (2 ^ k - 1) = 0 ∧ Zcount (2 ^ k - 1) = 0 := by
  have hne : ∀ u ≤ 2 ^ k - 1, s u ≠ s (2 ^ k - 1 - u) := by
    intro u hu heq
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hsum := s_complement (m := k) (c := u) (by omega)
    rcases hk with ⟨m, rfl⟩
    omega
  constructor
  · unfold D8Coverage.primeSum
    apply sum_eq_zero
    intro p hp
    simp only [mem_filter, mem_range] at hp
    exact absurd hp.2.2 (hne p (le_of_lt hp.1))
  · unfold Zcount
    rw [card_eq_zero, filter_eq_empty_iff]
    intro m hm h
    simp only [mem_Ico] at hm
    exact hne m (le_of_lt hm.2) h.2

/-- Exact zero-count case 2: for `n = 4^m` with `m ≥ 2`, both `primeSum n = 0` and `Zcount n = 0`. -/
theorem exc_four_pow_zero {m : ℕ} (hm : 2 ≤ m) :
    D8Coverage.primeSum (4 ^ m) = 0 ∧ Zcount (4 ^ m) = 0 := by
  have heq4 : 4 ^ m = 2 ^ (2 * m) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [heq4]
  constructor
  · exact D8Assembly.primeSum_four_pow hm
  · unfold Zcount
    rw [card_eq_zero, filter_eq_empty_iff]
    intro u hu ⟨hodd, hs⟩
    simp only [mem_Ico] at hu
    have hsum := D8Assembly.s_add_s_two_pow_sub_odd (m := 2 * m) hodd (le_of_lt hu.2)
    omega

/-- **Circle-method asymptotic inequality for a single `n`** (core of Theorem 6.48 /
`pvcc-thm:asymptotic-base2` in the active regime Rows 2–5):
Given `|S_n(α) - M_n(α)| ≤ B₀` on `|α| ≤ η`, `|S_n(α)| ≤ B₁` and `|M_n(α)| ≤ B₂` on `‖2α‖ ≥ 2η`,
and `|S_n(1/2 + β)| ≤ B₃` and `|M_n(1/2 + β)| ≤ B₄` on `|β| ≤ η`,
`|primeSum n - 2 Z(n)| ≤ 2η B₀ + (B₁ + B₂) + 2η (B₃ + B₄) + 2 √n L`. -/
theorem asymptotic_single_ineq {L n : ℕ} (hL : 3 ≤ L) (hn : InRange n L)
    {η B₀ B₁ B₂ B₃ B₄ : ℝ} (hη0 : 0 ≤ η) (hη8 : η ≤ 1 / 8)
    (hB0 : ∀ α : ℝ, |α| ≤ η → ‖D8Coverage.Sn n α - Mn n α‖ ≤ B₀)
    (hB1 : ∀ α : ℝ, 2 * η ≤ distInt (2 * α) → ‖D8Coverage.Sn n α‖ ≤ B₁)
    (hB2 : ∀ α : ℝ, 2 * η ≤ distInt (2 * α) → ‖Mn n α‖ ≤ B₂)
    (hB3 : ∀ β : ℝ, |β| ≤ η → ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ B₃)
    (hB4 : ∀ β : ℝ, |β| ≤ η → ‖Mn n (1 / 2 + β)‖ ≤ B₄) :
    |D8Coverage.primeSum n - 2 * (Zcount n : ℝ)| ≤
      2 * η * B₀ + (B₁ + B₂) + 2 * η * (B₃ + B₄) + 2 * Real.sqrt n * L := by
  have hn2 : 2 ≤ n := by
    have : 2 ^ 1 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hn.1; omega
  set f : ℝ → ℝ := fun α => (D8Coverage.Sn n α).re - (Mn n α).re
  have hf_cont : Continuous f :=
    (Complex.continuous_re.comp (continuous_Sn n)).sub (Complex.continuous_re.comp (continuous_Mn n))
  have hi : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => hf_cont.intervalIntegrable a b
  have hint_total : ∫ α in (-η)..(-η + 1), f α = Jsum n - 2 * (Zcount n : ℝ) := by
    have h1 := Jsum_eq_integral n (-η)
    have h2 := integral_Mn_re n (-η)
    have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume) (a := -η) (b := -η + 1)
      (f := fun α => (D8Coverage.Sn n α).re) (g := fun α => (Mn n α).re)
      ((Complex.continuous_re.comp (continuous_Sn n)).intervalIntegrable _ _)
      ((Complex.continuous_re.comp (continuous_Mn n)).intervalIntegrable _ _)
    dsimp only [f]
    rw [hsub, h1, h2]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-η) η) (hi η (-η + 1)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi η (1 / 2 - η)) (hi (1 / 2 - η) (-η + 1)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (1 / 2 - η) (1 / 2 + η)) (hi (1 / 2 + η) (-η + 1))] at hint_total
  have h_abs_int : ∀ a b C : ℝ, a ≤ b → (∀ α ∈ Set.Icc a b, |f α| ≤ C) →
      |∫ α in a..b, f α| ≤ C * (b - a) := by
    intro a b C hab hC
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := a) (b := b) (C := C)
      (fun α hα => by rw [Set.uIoc_of_le hab] at hα; exact hC α (Set.Ioc_subset_Icc_self hα))
    rwa [abs_of_nonneg (by linarith : 0 ≤ b - a), Real.norm_eq_abs] at h
  have hf_eq : ∀ α, f α = (D8Coverage.Sn n α - Mn n α).re := fun α => by simp [f]
  have hI0 : |∫ α in (-η)..η, f α| ≤ B₀ * (2 * η) := by
    have h := h_abs_int (-η) η B₀ (by linarith) (fun α hα => by
      rw [hf_eq]
      exact (Complex.abs_re_le_norm _).trans (hB0 α (abs_le.mpr ⟨hα.1, hα.2⟩)))
    linarith
  have hI1 : |∫ α in η..(1 / 2 - η), f α| ≤ (B₁ + B₂) * (1 / 2 - 2 * η) := by
    have h := h_abs_int η (1 / 2 - η) (B₁ + B₂) (by linarith) (fun α hα => by
      have hd : 2 * η ≤ distInt (2 * α) :=
        le_distInt (t := 2 * α) (a := 2 * η) 0 (by push_cast; linarith [hα.1]) (by push_cast; linarith [hα.2])
      rw [hf_eq]
      exact (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add (hB1 α hd) (hB2 α hd))))
    linarith
  have hI3 : |∫ α in (1 / 2 - η)..(1 / 2 + η), f α| ≤ (B₃ + B₄) * (2 * η) := by
    have h := h_abs_int (1 / 2 - η) (1 / 2 + η) (B₃ + B₄) (by linarith) (fun α hα => by
      have hβ : |α - 1 / 2| ≤ η := abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩
      have h3 := hB3 (α - 1 / 2) hβ
      have h4 := hB4 (α - 1 / 2) hβ
      rw [show 1 / 2 + (α - 1 / 2) = α by ring] at h3 h4
      rw [hf_eq]
      exact (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add h3 h4)))
    linarith
  have hI4 : |∫ α in (1 / 2 + η)..(-η + 1), f α| ≤ (B₁ + B₂) * (1 / 2 - 2 * η) := by
    have h := h_abs_int (1 / 2 + η) (-η + 1) (B₁ + B₂) (by linarith) (fun α hα => by
      have hd : 2 * η ≤ distInt (2 * α) :=
        le_distInt (t := 2 * α) (a := 2 * η) 1 (by push_cast; linarith [hα.1]) (by push_cast; linarith [hα.2])
      rw [hf_eq]
      exact (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add (hB1 α hd) (hB2 α hd))))
    linarith
  have hB12_nn : 0 ≤ B₁ + B₂ := by
    have h1 := hB1 (1 / 4) (by unfold distInt; norm_num; linarith)
    have h2 := hB2 (1 / 4) (by unfold distInt; norm_num; linarith)
    linarith [norm_nonneg (D8Coverage.Sn n (1 / 4)), norm_nonneg (Mn n (1 / 4))]
  have hJdiff : |Jsum n - 2 * (Zcount n : ℝ)| ≤ 2 * η * B₀ + (B₁ + B₂) + 2 * η * (B₃ + B₄) := by
    rw [← hint_total]
    have htri1 := abs_add_le (∫ α in (-η)..η, f α)
      ((∫ α in η..(1 / 2 - η), f α) + ((∫ α in (1 / 2 - η)..(1 / 2 + η), f α) +
        (∫ α in (1 / 2 + η)..(-η + 1), f α)))
    have htri2 := abs_add_le (∫ α in η..(1 / 2 - η), f α)
      ((∫ α in (1 / 2 - η)..(1 / 2 + η), f α) + (∫ α in (1 / 2 + η)..(-η + 1), f α))
    have htri3 := abs_add_le (∫ α in (1 / 2 - η)..(1 / 2 + η), f α)
      (∫ α in (1 / 2 + η)..(-η + 1), f α)
    have hcomb : (B₁ + B₂) * (1 / 2 - 2 * η) + (B₁ + B₂) * (1 / 2 - 2 * η) ≤ B₁ + B₂ := by nlinarith
    linarith
  have hpp1 : D8Coverage.primeSum n ≤ Jsum n := by
    rw [primeSum_eq_Ico]
    unfold Jsum
    rw [Finset.sum_filter]
    refine sum_le_sum fun u _ => ?_
    by_cases hp : u.Prime
    · rw [vonMangoldt_apply_prime hp]
      by_cases hs : s u = s (n - u) <;> simp [hp, hs]
    · simp [hp]
      by_cases hs : s u = s (n - u) <;> simp [hs, vonMangoldt_nonneg]
  have hpp2 : Jsum n - D8Coverage.primeSum n ≤ 2 * Real.sqrt n * L := by
    have h1 := Jsum_le n
    have h2 := psi_sub_theta_le_L hn2 hn.2
    linarith
  rw [abs_le] at hJdiff ⊢
  constructor <;> linarith

#print axioms cos_pi_le_one_sub_four_sq
#print axioms lem_int_active_a
#print axioms lem_int_active_b
#print axioms exc_mersenne_zero
#print axioms exc_four_pow_zero
#print axioms asymptotic_single_ineq

end DigitSums.D8Asymptotic
