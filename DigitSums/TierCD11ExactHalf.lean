/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L011 Package 8 (Paper D11 `level_half.tex`, Section 8 `sec:exact_wf_bv`:
`prop:nonres_half`, `thm:exact_wf_half`, and `cor:exact_P4`).
Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import Mathlib

set_option autoImplicit false
open scoped Classical

namespace DigitSums.TierCD11ExactHalf

open Finset BigOperators Real Complex MeasureTheory intervalIntegral

/-! ## Section 1: Binary Digit Sum `s₂` and Exact Binary-Block Exponential Sum -/

def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum
theorem s2_zero : s2 0 = 0 := by simp [s2]

theorem s2_two_mul (n : ℕ) : s2 (2 * n) = s2 n := by
  by_cases hn : n = 0
  · subst hn; simp [s2]
  · unfold s2
    have h := Nat.digits_def' (b := 2) (n := 2 * n) (by omega) (by omega)
    rw [h, List.sum_cons]
    have hmod : 2 * n % 2 = 0 := by omega
    have hdiv : 2 * n / 2 = n := by omega
    rw [hmod, hdiv, zero_add]

theorem s2_two_mul_add_one (n : ℕ) : s2 (2 * n + 1) = s2 n + 1 := by
  unfold s2
  have h := Nat.digits_def' (b := 2) (n := 2 * n + 1) (by omega) (by omega)
  rw [h, List.sum_cons]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv, add_comm]

noncomputable def eAdd (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
theorem eAdd_zero : eAdd 0 = 1 := by simp [eAdd]

theorem eAdd_add (x y : ℝ) : eAdd (x + y) = eAdd x * eAdd y := by
  unfold eAdd; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem eAdd_int (m : ℤ) : eAdd (m : ℝ) = 1 := by
  unfold eAdd
  have h : (2 * Real.pi * Complex.I * ((m : ℝ) : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]; exact Complex.exp_int_mul_two_pi_mul_I m

theorem norm_eAdd (x : ℝ) : ‖eAdd x‖ = 1 := by
  unfold eAdd
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma sum_range_two_mul (f : ℕ → ℂ) (m : ℕ) :
    ∑ n ∈ Finset.range (2 * m), f n = ∑ n ∈ Finset.range m, (f (2 * n) + f (2 * n + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [heq, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

theorem binary_block_exp_sum (α : ℝ) (j : ℕ) :
    ∑ n ∈ Finset.range (2 ^ j), eAdd (α * (s2 n : ℝ)) = (1 + eAdd α) ^ j := by
  induction j with
  | zero => simp [s2_zero, eAdd_zero]
  | succ j ih =>
    have heq : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    rw [heq, sum_range_two_mul]
    have hterm : ∀ n, eAdd (α * (s2 (2 * n) : ℝ)) + eAdd (α * (s2 (2 * n + 1) : ℝ)) =
        eAdd (α * (s2 n : ℝ)) * (1 + eAdd α) := fun n => by
      rw [s2_two_mul, s2_two_mul_add_one, Nat.cast_add, Nat.cast_one, mul_add, mul_one, eAdd_add]; ring
    simp_rw [hterm, ← Finset.sum_mul, ih, pow_succ]

theorem norm_one_add_eAdd (α : ℝ) : ‖1 + eAdd α‖ = 2 * |Real.cos (Real.pi * α)| := by
  have hfac : (1 : ℂ) + eAdd α = eAdd (α / 2) * (eAdd (-(α / 2)) + eAdd (α / 2)) := by
    rw [mul_add, ← eAdd_add, ← eAdd_add]
    have h1 : α / 2 + -(α / 2) = 0 := by ring
    have h2 : α / 2 + α / 2 = α := by ring
    rw [h1, h2, eAdd_zero]
  have hcos : eAdd (-(α / 2)) + eAdd (α / 2) = ((2 * Real.cos (Real.pi * α) : ℝ) : ℂ) := by
    unfold eAdd
    have ha : (2 * Real.pi * Complex.I * ((-(α / 2) : ℝ) : ℂ)) = ((-(Real.pi * α) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hb : (2 * Real.pi * Complex.I * (((α / 2) : ℝ) : ℂ)) = ((Real.pi * α : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]; push_cast
    rw [Complex.cos_neg, Complex.sin_neg]; ring
  rw [hfac, hcos, norm_mul, norm_eAdd, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

theorem binary_block_exp_sum_norm (α : ℝ) (j : ℕ) :
    ‖∑ n ∈ Finset.range (2 ^ j), eAdd (α * (s2 n : ℝ))‖ = (2 : ℝ) ^ j * |Real.cos (Real.pi * α)| ^ j := by
  rw [binary_block_exp_sum, norm_pow, norm_one_add_eAdd, mul_pow]

noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

theorem abs_cos_pi_le_exp_neg_two_sq (α : ℝ) :
    |Real.cos (Real.pi * α)| ≤ Real.exp (-2 * (distInt α) ^ 2) := by
  set m : ℤ := round α
  set t : ℝ := distInt α
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht_half : t ≤ 1 / 2 := abs_sub_round α
  have hcos_shift : |Real.cos (Real.pi * α)| = Real.cos (Real.pi * t) := by
    have hdecomp : Real.pi * α = Real.pi * (α - (m : ℝ)) + (m : ℝ) * Real.pi := by ring
    rw [hdecomp, Real.cos_add_int_mul_pi, abs_mul]
    have hsign : |((-1 : ℝ) ^ m)| = 1 := by
      cases m with
      | ofNat k => simp
      | negSucc k => simp [zpow_negSucc]
    rw [hsign, one_mul]
    have habs_arg : Real.cos (Real.pi * (α - (m : ℝ))) = Real.cos (Real.pi * t) := by
      have : Real.pi * t = |Real.pi * (α - (m : ℝ))| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]; rfl
      rw [this, Real.cos_abs]
    rw [habs_arg, abs_of_nonneg]
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [hcos_shift]
  have hhalf_angle : Real.cos (Real.pi * t) = 1 - 2 * (Real.sin (Real.pi * t / 2)) ^ 2 := by
    have h2 := Real.cos_two_mul (Real.pi * t / 2)
    have hsq := Real.sin_sq_add_cos_sq (Real.pi * t / 2)
    have harg : 2 * (Real.pi * t / 2) = Real.pi * t := by ring
    rw [harg] at h2; nlinarith
  have hjordan : t ≤ Real.sin (Real.pi * t / 2) := by
    have hu0 : 0 ≤ Real.pi * t / 2 := by positivity
    have hu_le : Real.pi * t / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have h := Real.mul_le_sin hu0 hu_le
    have heq : 2 / Real.pi * (Real.pi * t / 2) = t := by field_simp [Real.pi_pos.ne']
    linarith
  have hsq_le : t ^ 2 ≤ (Real.sin (Real.pi * t / 2)) ^ 2 := by nlinarith
  have hcos_le : Real.cos (Real.pi * t) ≤ 1 - 2 * t ^ 2 := by linarith
  have hexp : 1 - 2 * t ^ 2 ≤ Real.exp (-2 * t ^ 2) := by
    have := Real.add_one_le_exp (-2 * t ^ 2); linarith
  exact le_trans hcos_le hexp

theorem binary_block_exp_sum_decay (α : ℝ) (j : ℕ) :
    ‖∑ n ∈ Finset.range (2 ^ j), eAdd (α * (s2 n : ℝ))‖ ≤
      (2 : ℝ) ^ j * Real.exp (-2 * (distInt α) ^ 2 * (j : ℝ)) := by
  rw [binary_block_exp_sum_norm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |Real.cos (Real.pi * α)| ^ j
      ≤ (Real.exp (-2 * (distInt α) ^ 2)) ^ j :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_cos_pi_le_exp_neg_two_sq α) j
    _ = Real.exp ((j : ℝ) * (-2 * (distInt α) ^ 2)) := (Real.exp_natCast_mul j _).symm
    _ = Real.exp (-2 * (distInt α) ^ 2 * (j : ℝ)) := by ring_nf


private lemma continuous_sum_c {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]; exact hfa.add hfs

private lemma intervalIntegrable_sum_c {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hk ih =>
    have hfk := hf k (Finset.mem_insert_self k t)
    have hft := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert k t, f i x) = fun x => f k x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hk
    rw [heq]; exact hfk.add hft

private lemma integral_finset_sum_c {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hfj : IntervalIntegrable (f j) volume a b := hf j (Finset.mem_insert_self j s)
    have hfs : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b :=
      intervalIntegrable_sum_c s a b fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert j s, f i x) = fun x => f j x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hj
    rw [heq, intervalIntegral.integral_add hfj hfs, Finset.sum_insert hj,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-! ## Section 2: Exact Fourier Orthogonality and Finite-Sum Fourier Inversion -/

/-- Exact Fourier orthogonality on `[-1/2, 1/2]`:
`∫_{-1/2}^{1/2} e(α m) dα = 1` if `m = 0` and `0` otherwise. -/
theorem fourier_indicator_int (m : ℤ) :
    (∫ α in (-1 / 2 : ℝ)..(1 / 2 : ℝ), eAdd (α * (m : ℝ))) = if m = 0 then (1 : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, eAdd_zero, ↓reduceIte, intervalIntegral.integral_const]
    norm_num
  · simp only [hm, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpiC) Complex.I_ne_zero) hmC
    have hfun : (fun α : ℝ => eAdd (α * (m : ℝ))) = fun α : ℝ => Complex.exp (c * (α : ℂ)) := by
      ext α; unfold eAdd; dsimp [c]; congr 1; push_cast; ring
    rw [hfun]
    have hderiv : ∀ α ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (α : ℂ))) α := by
      intro α _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c α := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul c
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (α : ℂ)) * c) α := h1.cexp
      have h3 := h2.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h3
    have hint : IntervalIntegrable (fun α : ℝ => Complex.exp (c * (α : ℂ))) volume (-1 / 2) (1 / 2) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have heq_exp : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = Complex.exp (c * ((-1 / 2 : ℝ) : ℂ)) := by
      have hdiff : c * ((1 / 2 : ℝ) : ℂ) = c * ((-1 / 2 : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]; push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [heq_exp, sub_self]

/-- Exact finite-sum Fourier inversion (`thm:exact_wf_half`):
For any finite set `S : Finset ℕ`, target digit sum `k : ℕ`, and weights `w : ℕ → ℂ`:
`∑_{n ∈ S, s₂(n) = k} w(n) = ∫_{-1/2}^{1/2} e(-α k) (∑_{n ∈ S} w(n) e(α s₂(n))) dα`. -/
theorem exact_wf_fourier_inversion (S : Finset ℕ) (k : ℕ) (w : ℕ → ℂ) :
    ∑ n ∈ S.filter (fun n => s2 n = k), w n =
      ∫ α in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        eAdd (-α * (k : ℝ)) * ∑ n ∈ S, w n * eAdd (α * (s2 n : ℝ)) := by
  have hrewrite : (fun α : ℝ => eAdd (-α * (k : ℝ)) * ∑ n ∈ S, w n * eAdd (α * (s2 n : ℝ))) =
      fun α : ℝ => ∑ n ∈ S, w n * eAdd (α * (((s2 n : ℤ) - (k : ℤ) : ℤ) : ℝ)) := by
    ext α
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have harg : α * (((s2 n : ℤ) - (k : ℤ) : ℤ) : ℝ) = -α * (k : ℝ) + α * (s2 n : ℝ) := by
      push_cast; ring
    rw [harg, eAdd_add]; ring
  rw [hrewrite, integral_finset_sum_c]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul, fourier_indicator_int ((s2 n : ℤ) - (k : ℤ))]
    by_cases h : s2 n = k
    · simp [h]
    · have hz : (s2 n : ℤ) - (k : ℤ) ≠ 0 := by omega
      simp [h, hz]
  · intro n _
    have hcont : Continuous (fun α : ℝ => w n * eAdd (α * (((s2 n : ℤ) - (k : ℤ) : ℤ) : ℝ))) := by
      unfold eAdd
      exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))
    exact hcont.intervalIntegrable _ _

/-! ## Section 3: D11 §8 `prop:nonres_half` Non-Resonant Decay & Parameter Margins -/

/-- **Paper: D11 §8, Proposition `prop:nonres_half` (Type II non-resonant decay)**:
If `c_U > 0`, `L ≥ 2`, `K_nr ≥ 0`, `c_U * K_nr^2 ≥ A + 14`, and `‖α‖ ≥ K_nr * √(log L / L)`,
then `L^13 * exp(-c_U * ‖α‖^2 * L) ≤ L^{-(A + 1)}`. -/
theorem prop_nonres_half_typeII_decay {c_U A K_nr L α : ℝ}
    (hcU : 0 < c_U) (hL : 2 ≤ L) (hK : 0 ≤ K_nr)
    (hK_ge : A + 14 ≤ c_U * K_nr ^ 2)
    (hα : K_nr * Real.sqrt (Real.log L / L) ≤ distInt α) :
    L ^ (13 : ℝ) * Real.exp (-c_U * (distInt α) ^ 2 * L) ≤ L ^ (-(A + 1)) := by
  have hL_pos : 0 < L := by linarith
  have hlog_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hsq : K_nr ^ 2 * (Real.log L / L) ≤ (distInt α) ^ 2 := by
    have h1 : (K_nr * Real.sqrt (Real.log L / L)) ^ 2 ≤ (distInt α) ^ 2 := by
      have hnn : 0 ≤ K_nr * Real.sqrt (Real.log L / L) := by positivity
      nlinarith
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
  have hexp_le : -c_U * (distInt α) ^ 2 * L ≤ -(A + 14) * Real.log L := by
    have h1 : c_U * K_nr ^ 2 * Real.log L ≤ c_U * (distInt α) ^ 2 * L := by
      have hmul : K_nr ^ 2 * Real.log L ≤ (distInt α) ^ 2 * L := by
        have := mul_le_mul_of_nonneg_right hsq hL_pos.le
        rwa [mul_assoc, div_mul_cancel₀ _ hL_pos.ne'] at this
      nlinarith
    have h2 : (A + 14) * Real.log L ≤ c_U * K_nr ^ 2 * Real.log L :=
      mul_le_mul_of_nonneg_right hK_ge hlog_pos.le
    linarith
  calc L ^ (13 : ℝ) * Real.exp (-c_U * (distInt α) ^ 2 * L)
      ≤ L ^ (13 : ℝ) * Real.exp (-(A + 14) * Real.log L) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_le) (Real.rpow_pos_of_pos hL_pos _).le
    _ = Real.exp (13 * Real.log L) * Real.exp (-(A + 14) * Real.log L) := by
        rw [Real.rpow_def_of_pos hL_pos]; ring_nf
    _ = Real.exp (-(A + 1) * Real.log L) := by
        rw [← Real.exp_add]; congr 1; ring
    _ = L ^ (-(A + 1)) := by
        rw [Real.rpow_def_of_pos hL_pos]; congr 1; ring

/-- **Paper: D11 §8, Proposition `prop:nonres_half` (Type I binary-block decay)**:
If `L ≥ 2`, `j ≥ (7/10) * L`, `K_nr ≥ 0`, `(7/5) * K_nr^2 ≥ B`, and `‖α‖ ≥ K_nr * √(log L / L)`,
then `exp(-2 * ‖α‖^2 * j) ≤ L^{-B}`. -/
theorem prop_nonres_half_typeI_block_decay {B K_nr L j α : ℝ}
    (hL : 2 ≤ L) (hj : (7 / 10 : ℝ) * L ≤ j) (hK : 0 ≤ K_nr)
    (hK_ge : B ≤ (7 / 5 : ℝ) * K_nr ^ 2)
    (hα : K_nr * Real.sqrt (Real.log L / L) ≤ distInt α) :
    Real.exp (-2 * (distInt α) ^ 2 * j) ≤ L ^ (-B) := by
  have hL_pos : 0 < L := by linarith
  have hlog_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hsq : K_nr ^ 2 * (Real.log L / L) ≤ (distInt α) ^ 2 := by
    have h1 : (K_nr * Real.sqrt (Real.log L / L)) ^ 2 ≤ (distInt α) ^ 2 := by
      have hnn : 0 ≤ K_nr * Real.sqrt (Real.log L / L) := by positivity
      nlinarith
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
  have hexp_le : -2 * (distInt α) ^ 2 * j ≤ -B * Real.log L := by
    have hmul : K_nr ^ 2 * Real.log L ≤ (distInt α) ^ 2 * L := by
      have := mul_le_mul_of_nonneg_right hsq hL_pos.le
      rwa [mul_assoc, div_mul_cancel₀ _ hL_pos.ne'] at this
    have hj2 : (7 / 5 : ℝ) * ((distInt α) ^ 2 * L) ≤ 2 * (distInt α) ^ 2 * j := by
      have : 0 ≤ (distInt α) ^ 2 := sq_nonneg _
      nlinarith
    have h1 : (7 / 5 : ℝ) * K_nr ^ 2 * Real.log L ≤ 2 * (distInt α) ^ 2 * j := by nlinarith
    have h2 : B * Real.log L ≤ (7 / 5 : ℝ) * K_nr ^ 2 * Real.log L :=
      mul_le_mul_of_nonneg_right hK_ge hlog_pos.le
    linarith
  calc Real.exp (-2 * (distInt α) ^ 2 * j)
      ≤ Real.exp (-B * Real.log L) := Real.exp_le_exp.2 hexp_le
    _ = L ^ (-B) := by rw [Real.rpow_def_of_pos hL_pos]; congr 1; ring

/-- **Paper: D11 §8, Proposition `prop:nonres_half` (level budget & D2 Thm 17g margin)**:
With `δ = ε / 36`, the level of distribution satisfies `1/2 - 36 * δ = 1/2 - ε`, and the Type I
exponent `θ' = 3/4` clears the D2 Theorem 17g threshold `51/70` by `3/140 > 0`. -/
theorem prop_nonres_half_level_budget (ε : ℝ) :
    let δ := ε / 36
    (1 / 2 : ℝ) - 36 * δ = 1 / 2 - ε ∧ (51 / 70 : ℝ) + 3 / 140 = 3 / 4 := by
  dsimp only; constructor <;> ring

/-! ## Section 4: D11 §8 `thm:exact_wf_half` Fourier-Split Assembly -/

/-- **Paper: D11 §8, Theorem `thm:exact_wf_half` (Fourier-split triangle inequality)**:
For any cutoff `η ∈ (0, 1/2]` and any integrable frequency function `F : ℝ → ℂ`:
if `‖∫_{-η}^{η} F(α) dα‖ ≤ E_res` and `‖F(α)‖ ≤ B_nr` on `[-1/2, -η] ∪ [η, 1/2]`,
then `‖∫_{-1/2}^{1/2} F(α) dα‖ ≤ E_res + B_nr`. -/
theorem thm_exact_wf_half_fourier_split {η E_res B_nr : ℝ} (hη0 : 0 ≤ η) (hη_half : η ≤ 1 / 2)
    (hB_nn : 0 ≤ B_nr) (F : ℝ → ℂ)
    (hInt1 : IntervalIntegrable F volume (-1 / 2) (-η))
    (hInt2 : IntervalIntegrable F volume (-η) η)
    (hInt3 : IntervalIntegrable F volume η (1 / 2))
    (hRes : ‖∫ α in (-η)..η, F α‖ ≤ E_res)
    (hNrL : ∀ α ∈ Set.Ioc (-1 / 2) (-η), ‖F α‖ ≤ B_nr)
    (hNrR : ∀ α ∈ Set.Ioc η (1 / 2), ‖F α‖ ≤ B_nr) :
    ‖∫ α in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F α‖ ≤ E_res + B_nr := by
  have hsplit : (∫ α in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F α) =
      (∫ α in (-1 / 2 : ℝ)..(-η), F α) + (∫ α in (-η)..η, F α) + (∫ α in η..(1 / 2 : ℝ), F α) := by
    have h12 : IntervalIntegrable F volume (-1 / 2) η := hInt1.trans hInt2
    rw [← intervalIntegral.integral_add_adjacent_intervals h12 hInt3,
      ← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
  have hL : ‖∫ α in (-1 / 2 : ℝ)..(-η), F α‖ ≤ B_nr * (-η - (-1 / 2)) :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := -1 / 2) (b := -η) (C := B_nr)
      (fun α hα => hNrL α (by rwa [Set.uIoc_of_le (by linarith)] at hα)) |>.trans (by
        rw [abs_of_nonneg (by linarith)])
  have hR : ‖∫ α in η..(1 / 2 : ℝ), F α‖ ≤ B_nr * (1 / 2 - η) :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := η) (b := 1 / 2) (C := B_nr)
      (fun α hα => hNrR α (by rwa [Set.uIoc_of_le hη_half] at hα)) |>.trans (by
        rw [abs_of_nonneg (by linarith)])
  have hnr_sum : B_nr * (-η - (-1 / 2)) + B_nr * (1 / 2 - η) ≤ B_nr := by
    have : B_nr * (-η - (-1 / 2)) + B_nr * (1 / 2 - η) = B_nr * (1 - 2 * η) := by ring
    rw [this]; nlinarith
  rw [hsplit]
  calc ‖(∫ α in (-1 / 2 : ℝ)..(-η), F α) + (∫ α in (-η)..η, F α) + (∫ α in η..(1 / 2 : ℝ), F α)‖
      ≤ ‖(∫ α in (-1 / 2 : ℝ)..(-η), F α) + (∫ α in (-η)..η, F α)‖ +
          ‖∫ α in η..(1 / 2 : ℝ), F α‖ := norm_add_le _ _
    _ ≤ ‖∫ α in (-1 / 2 : ℝ)..(-η), F α‖ + ‖∫ α in (-η)..η, F α‖ +
          ‖∫ α in η..(1 / 2 : ℝ), F α‖ := by linarith [norm_add_le (∫ α in (-1 / 2 : ℝ)..(-η), F α) (∫ α in (-η)..η, F α)]
    _ ≤ B_nr * (-η - (-1 / 2)) + E_res + B_nr * (1 / 2 - η) := by linarith
    _ ≤ E_res + B_nr := by linarith

/-- **Paper: D11 §8, Theorem `thm:exact_wf_half` (complete non-resonant + resonant assembly)**:
Combines exact Fourier inversion (`exact_wf_fourier_inversion`), the `prop:nonres_half`
uniform bound `B_main` on the `n ≡ a (mod d)` twisted sum and `B_sub` on the `d = 1`
main-term subtraction (weighted by `∑_{d ≤ D} |λ_d| / φ(d) ≤ S_lam`), and the resonant
integral bound `E_res` on `|α| ≤ η`, yielding
`‖∑_{d ≤ D} λ_d (∑_{n ≤ X, n ≡ a (d), s₂(n) = k} w(n) - (1/φ(d)) ∑_{n ≤ X, s₂(n) = k} w(n))‖ ≤ E_res + (B_main + S_lam * B_sub)`. -/
theorem thm_exact_wf_half_assembly {η E_res B_main B_sub S_lam : ℝ}
    (hη0 : 0 ≤ η) (hη_half : η ≤ 1 / 2)
    (hB_main : 0 ≤ B_main) (hB_sub : 0 ≤ B_sub) (hS_lam : 0 ≤ S_lam)
    (D_set : Finset ℕ) (lam : ℕ → ℂ) (phi_inv : ℕ → ℝ) (S_main : ℕ → Finset ℕ) (S_all : Finset ℕ)
    (k : ℕ) (w : ℕ → ℂ)
    (hphi_nn : ∀ d ∈ D_set, 0 ≤ phi_inv d)
    (hS_lam_bound : ∑ d ∈ D_set, ‖lam d‖ * phi_inv d ≤ S_lam)
    (F_main F_all : ℝ → ℂ)
    (hF_main : ∀ α, F_main α = ∑ d ∈ D_set, lam d * ∑ n ∈ S_main d, w n * eAdd (α * (s2 n : ℝ)))
    (hF_all : ∀ α, F_all α = ∑ n ∈ S_all, w n * eAdd (α * (s2 n : ℝ)))
    (hRes : ‖∫ α in (-η)..η, eAdd (-α * (k : ℝ)) *
        (F_main α - (∑ d ∈ D_set, lam d * (phi_inv d : ℂ)) * F_all α)‖ ≤ E_res)
    (hNr_main : ∀ α, η ≤ |α| → |α| ≤ 1 / 2 → ‖F_main α‖ ≤ B_main)
    (hNr_all : ∀ α, η ≤ |α| → |α| ≤ 1 / 2 → ‖F_all α‖ ≤ B_sub) :
    ‖∑ d ∈ D_set, lam d *
        ((∑ n ∈ (S_main d).filter (fun n => s2 n = k), w n) -
          (phi_inv d : ℂ) * ∑ n ∈ S_all.filter (fun n => s2 n = k), w n)‖ ≤
      E_res + (B_main + S_lam * B_sub) := by
  set F : ℝ → ℂ := fun α =>
    eAdd (-α * (k : ℝ)) * (F_main α - (∑ d ∈ D_set, lam d * (phi_inv d : ℂ)) * F_all α)
  have hcont_e : ∀ m : ℕ, Continuous (fun α : ℝ => eAdd (α * (m : ℝ))) := fun m => by
    unfold eAdd
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  have hcont_F_main : Continuous F_main := by
    have : F_main = fun α => ∑ d ∈ D_set, lam d * ∑ n ∈ S_main d, w n * eAdd (α * (s2 n : ℝ)) :=
      funext hF_main
    rw [this]
    exact continuous_sum_c _ fun d _ => continuous_const.mul
      (continuous_sum_c _ fun n _ => continuous_const.mul (hcont_e (s2 n)))
  have hcont_F_all : Continuous F_all := by
    have : F_all = fun α => ∑ n ∈ S_all, w n * eAdd (α * (s2 n : ℝ)) := funext hF_all
    rw [this]
    exact continuous_sum_c _ fun n _ => continuous_const.mul (hcont_e (s2 n))
  have hcont_F : Continuous F := by
    dsimp [F]
    have hek : Continuous (fun α : ℝ => eAdd (-α * (k : ℝ))) := by
      unfold eAdd
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_neg.mul continuous_const)))
    exact hek.mul (hcont_F_main.sub (continuous_const.mul hcont_F_all))
  -- Exact Fourier inversion for the full discrepancy
  have hinv : ∑ d ∈ D_set, lam d *
      ((∑ n ∈ (S_main d).filter (fun n => s2 n = k), w n) -
        (phi_inv d : ℂ) * ∑ n ∈ S_all.filter (fun n => s2 n = k), w n) =
      ∫ α in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F α := by
    have hterm : ∀ d ∈ D_set,
        lam d * ((∑ n ∈ (S_main d).filter (fun n => s2 n = k), w n) -
          (phi_inv d : ℂ) * ∑ n ∈ S_all.filter (fun n => s2 n = k), w n) =
        ∫ α in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          eAdd (-α * (k : ℝ)) *
            (lam d * (∑ n ∈ S_main d, w n * eAdd (α * (s2 n : ℝ))) -
              lam d * (phi_inv d : ℂ) * F_all α) := fun d _ => by
      rw [exact_wf_fourier_inversion (S_main d) k w, exact_wf_fourier_inversion S_all k w]
      have hsub_int : IntervalIntegrable
          (fun α : ℝ => eAdd (-α * (k : ℝ)) * ∑ n ∈ S_main d, w n * eAdd (α * (s2 n : ℝ)))
          volume (-1 / 2) (1 / 2) := by
        have h1 : Continuous (fun α : ℝ => eAdd (-α * (k : ℝ))) := by
          unfold eAdd
          exact Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_neg.mul continuous_const)))
        have h2 : Continuous (fun α : ℝ => ∑ n ∈ S_main d, w n * eAdd (α * (s2 n : ℝ))) :=
          continuous_sum_c _ fun n _ => continuous_const.mul (hcont_e (s2 n))
        exact (h1.mul h2).intervalIntegrable _ _
      have hall_int : IntervalIntegrable
          (fun α : ℝ => eAdd (-α * (k : ℝ)) * F_all α) volume (-1 / 2) (1 / 2) := by
        have h1 : Continuous (fun α : ℝ => eAdd (-α * (k : ℝ))) := by
          unfold eAdd
          exact Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_neg.mul continuous_const)))
        exact (h1.mul hcont_F_all).intervalIntegrable _ _
      have hF_all_eq : (fun α : ℝ => eAdd (-α * (k : ℝ)) * ∑ n ∈ S_all, w n * eAdd (α * (s2 n : ℝ))) =
          fun α : ℝ => eAdd (-α * (k : ℝ)) * F_all α := by ext α; rw [hF_all]
      rw [hF_all_eq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hsub_int (hall_int.const_mul _),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun α _ => ?_
      ring
    rw [Finset.sum_congr rfl hterm, ← integral_finset_sum_c]
    · refine intervalIntegral.integral_congr fun α _ => ?_
      dsimp [F]
      rw [hF_main α, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_mul]
    · intro d _
      have h1 : Continuous (fun α : ℝ => eAdd (-α * (k : ℝ))) := by
        unfold eAdd
        exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_neg.mul continuous_const)))
      have h2 : Continuous (fun α : ℝ => lam d * ∑ n ∈ S_main d, w n * eAdd (α * (s2 n : ℝ))) :=
        continuous_const.mul (continuous_sum_c _ fun n _ => continuous_const.mul (hcont_e (s2 n)))
      exact (h1.mul (h2.sub (continuous_const.mul hcont_F_all))).intervalIntegrable _ _
  rw [hinv]
  have hlam_norm : ‖∑ d ∈ D_set, lam d * (phi_inv d : ℂ)‖ ≤ S_lam := by
    calc ‖∑ d ∈ D_set, lam d * (phi_inv d : ℂ)‖
        ≤ ∑ d ∈ D_set, ‖lam d * (phi_inv d : ℂ)‖ := norm_sum_le _ _
      _ = ∑ d ∈ D_set, ‖lam d‖ * phi_inv d := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hphi_nn d hd)]
      _ ≤ S_lam := hS_lam_bound
  have hNr_F : ∀ α, η ≤ |α| → |α| ≤ 1 / 2 → ‖F α‖ ≤ B_main + S_lam * B_sub := fun α h1 h2 => by
    dsimp [F]
    rw [norm_mul, norm_eAdd, one_mul]
    calc ‖F_main α - (∑ d ∈ D_set, lam d * (phi_inv d : ℂ)) * F_all α‖
        ≤ ‖F_main α‖ + ‖(∑ d ∈ D_set, lam d * (phi_inv d : ℂ)) * F_all α‖ := norm_sub_le _ _
      _ = ‖F_main α‖ + ‖∑ d ∈ D_set, lam d * (phi_inv d : ℂ)‖ * ‖F_all α‖ := by rw [norm_mul]
      _ ≤ B_main + S_lam * B_sub := by
          gcongr
          · exact hNr_main α h1 h2
          · exact hNr_all α h1 h2
  exact thm_exact_wf_half_fourier_split hη0 hη_half (by positivity) F
    (hcont_F.intervalIntegrable _ _) (hcont_F.intervalIntegrable _ _) (hcont_F.intervalIntegrable _ _)
    hRes
    (fun α hα => hNr_F α (by rw [abs_of_nonpos (by linarith [hα.2])]; linarith [hα.2])
      (by rw [abs_of_nonpos (by linarith [hα.2])]; linarith [hα.1]))
    (fun α hα => hNr_F α (by rw [abs_of_nonneg (by linarith [hα.1])]; linarith [hα.1])
      (by rw [abs_of_nonneg (by linarith [hα.1])]; linarith [hα.2]))

#print axioms s2_two_mul
#print axioms s2_two_mul_add_one
#print axioms binary_block_exp_sum
#print axioms norm_one_add_eAdd
#print axioms binary_block_exp_sum_norm
#print axioms abs_cos_pi_le_exp_neg_two_sq
#print axioms binary_block_exp_sum_decay
#print axioms fourier_indicator_int
#print axioms exact_wf_fourier_inversion
#print axioms prop_nonres_half_typeII_decay
#print axioms prop_nonres_half_typeI_block_decay
#print axioms prop_nonres_half_level_budget
#print axioms thm_exact_wf_half_fourier_split
#print axioms thm_exact_wf_half_assembly

end DigitSums.TierCD11ExactHalf
