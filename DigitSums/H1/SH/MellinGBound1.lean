import DigitSums.H1.SH.MellinGTail
import DigitSums.H1.SH.MellinGTV

/-!
# The `1/|t|` decay of the Mellin transform of `w_I(x) R(c log x)` (Q13191, R2, step 5)

One integration by parts (`TailHyp.ibp_iter`, `β = 0`, `k = 1`):
`|ũ(t)| ≤ |t|^{-1} ∫_L^{U'} |u'|`, `u = w_I · R(c log ·)`, and
`∫_L^{U'} |(R(c log x))'| dx = ∫_{c log L}^{c log U'} |R'|` (substitution `y = c log x`).
-/
open MeasureTheory Complex Set Filter Topology
open scoped ContDiff

noncomputable section
namespace DigitSums.H1.SH.MellinG
open DigitSums.H1.SH

theorem bound1_amp {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ) {M : ℝ} (hM : ∀ y, |deriv ϱ y| ≤ M)
    {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R) {c P0 V : ℝ} (hc : 0 < c) (hRP : ∀ y, |R y| ≤ P0)
    {N L U' Δw t : ℝ} (hN1 : 1 ≤ N) (hNL : N ≤ L) (hU : U' ≤ 2 * N) (hΔw : 0 < Δw)
    (hLU : L + 2 * Δw ≤ U') (ht1 : 1 ≤ |t|)
    (hV : ∫ y in c * Real.log L..c * Real.log U', |deriv R y| ≤ V) :
    ‖∫ x in L..U', ((wI ϱ Δw L U' x * R (c * Real.log x) / x : ℝ) : ℂ) *
        Complex.exp (I * (ph 0 t x : ℂ))‖ ≤ (4 * M * P0 + V) / |t| := by
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < L := by linarith
  have hLU' : L ≤ U' := by linarith
  have ht0 : 0 < |t| := by linarith
  have H : TailHyp N L U' 1 0 t := ⟨hN1, hNL, hLU', hU, one_pos, hN1, ht1, by simp⟩
  set u : ℝ → ℝ := fun x => wI ϱ Δw L U' x * R (c * Real.log x) with hu
  have hus : ContDiff ℝ ∞ u := contDiff_amp hϱ hR c hΔw hL0
  have hu0 : ∀ x, x ≤ L ∨ U' ≤ x → u x = 0 := fun x hx => by
    simp only [hu]; rw [wI_eq_zero hϱ hΔw hx, zero_mul]
  rw [show (fun x => ((wI ϱ Δw L U' x * R (c * Real.log x) / x : ℝ) : ℂ) *
        Complex.exp (I * (ph 0 t x : ℂ))) =
      fun x => ((u x / x : ℝ) : ℂ) * Complex.exp (I * (ph 0 t x : ℂ)) from rfl]
  have hib := H.ibp_iter 1 u hus hu0
  rw [hib]
  simp only [pow_one, Function.iterate_one, norm_mul, Complex.norm_I, one_mul]
  -- pointwise form of the integrand
  have hDop : ∀ x, 0 < x → Dop 0 t u x / x = deriv u x / t := by
    intro x hx
    simp only [Dop, dd]
    have : (fun y => u y * (t + 2 * Real.pi * 0 * y)⁻¹) = fun y => u y * t⁻¹ := by
      funext y; simp
    rw [this, deriv_mul_const_field]
    have := hx.ne'
    field_simp
  -- derivative of u
  have hdu : ∀ x, 0 < x → |deriv u x| ≤ |deriv (wI ϱ Δw L U') x| * P0 +
      |deriv R (c * Real.log x)| * (c * x⁻¹) := by
    intro x hx
    have h1 := (hasDerivAt_wI hϱ (Δ := Δw) L U' x)
    have h2 : HasDerivAt (fun y => R (c * Real.log y)) (deriv R (c * Real.log x) * (c * x⁻¹)) x := by
      have h3 : HasDerivAt (fun y => c * Real.log y) (c * x⁻¹) x :=
        (Real.hasDerivAt_log hx.ne').const_mul c
      exact ((hR.differentiable (by simp)) _).hasDerivAt.comp x h3
    have h4 := h1.mul h2
    have hw := h1.deriv
    have e1 : deriv u x = deriv (wI ϱ Δw L U') x * R (c * Real.log x) +
        wI ϱ Δw L U' x * (deriv R (c * Real.log x) * (c * x⁻¹)) := by
      rw [hw]; exact h4.deriv
    rw [e1]
    have hcx : 0 ≤ c * x⁻¹ := by positivity
    have a1 : |deriv (wI ϱ Δw L U') x * R (c * Real.log x)| ≤ |deriv (wI ϱ Δw L U') x| * P0 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hRP _) (abs_nonneg _)
    have a2 : |wI ϱ Δw L U' x * (deriv R (c * Real.log x) * (c * x⁻¹))| ≤
        |deriv R (c * Real.log x)| * (c * x⁻¹) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (wI_nonneg hϱ Δw L U' x), abs_of_nonneg hcx]
      calc wI ϱ Δw L U' x * (|deriv R (c * Real.log x)| * (c * x⁻¹))
          ≤ 1 * (|deriv R (c * Real.log x)| * (c * x⁻¹)) :=
            mul_le_mul_of_nonneg_right (wI_le_one hϱ Δw L U' x) (by positivity)
        _ = _ := by ring
    exact (abs_add_le _ _).trans (add_le_add a1 a2)
  have hcw : Continuous (fun x => |deriv (wI ϱ Δw L U') x|) :=
    ((wI_contDiff hϱ Δw L U').continuous_deriv (by simp)).abs
  have hcu : Continuous (deriv u) := hus.continuous_deriv (by simp)
  have hcR : Continuous (fun y => |deriv R y|) := (hR.continuous_deriv (by simp)).abs
  have hne : ∀ x ∈ uIcc L U', x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le hLU'] at hx
    exact (lt_of_lt_of_le hL0 hx.1).ne'
  have hsub : ∫ x in L..U', |deriv R (c * Real.log x)| * (c * x⁻¹) =
      ∫ y in c * Real.log L..c * Real.log U', |deriv R y| := by
    have := intervalIntegral.integral_comp_mul_deriv (a := L) (b := U')
      (f := fun x => c * Real.log x) (f' := fun x => c * x⁻¹) (g := fun y => |deriv R y|)
      (fun x hx => (Real.hasDerivAt_log (hne x hx)).const_mul c)
      (continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => hne x hx))
      hcR
    simpa [Function.comp] using this
  have hcont2 : ContinuousOn (fun x => |deriv R (c * Real.log x)| * (c * x⁻¹)) (uIcc L U') :=
    (hcR.comp_continuousOn (continuousOn_const.mul (Real.continuousOn_log.mono hne))).mul
      (continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => hne x hx))
  have hw4 := integral_abs_deriv_wI_le hϱ hM hΔw hLU
  have hii1 : IntervalIntegrable (fun x => |deriv (wI ϱ Δw L U') x|) volume L U' :=
    hcw.intervalIntegrable _ _
  have hii2 : IntervalIntegrable (fun x => |deriv R (c * Real.log x)| * (c * x⁻¹)) volume L U' :=
    hcont2.intervalIntegrable
  calc ‖∫ x in L..U', ((Dop 0 t u x / x : ℝ) : ℂ) * Complex.exp (I * (ph 0 t x : ℂ))‖
      ≤ ∫ x in L..U', (|deriv (wI ϱ Δw L U') x| * P0 +
          |deriv R (c * Real.log x)| * (c * x⁻¹)) / |t| := by
        refine intervalIntegral.norm_integral_le_of_norm_le hLU'
          (Filter.Eventually.of_forall fun x hx => ?_) ?_
        · have hx0 : 0 < x := lt_trans hL0 hx.1
          rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, hDop x hx0, abs_div]
          exact div_le_div_of_nonneg_right (hdu x hx0) ht0.le
        · exact ((hii1.mul_const P0).add hii2).div_const _
    _ = (P0 * (∫ x in L..U', |deriv (wI ϱ Δw L U') x|) +
          ∫ y in c * Real.log L..c * Real.log U', |deriv R y|) / |t| := by
        rw [intervalIntegral.integral_div]
        have hsp : ∫ x in L..U', (|deriv (wI ϱ Δw L U') x| * P0 +
            |deriv R (c * Real.log x)| * (c * x⁻¹)) =
            (∫ x in L..U', |deriv (wI ϱ Δw L U') x|) * P0 +
              ∫ x in L..U', |deriv R (c * Real.log x)| * (c * x⁻¹) := by
          rw [intervalIntegral.integral_add (hii1.mul_const P0) hii2,
            intervalIntegral.integral_mul_const]
        rw [hsp, hsub]
        ring
    _ ≤ (4 * M * P0 + V) / |t| := by
        have hP0 : 0 ≤ P0 := (abs_nonneg _).trans (hRP 0)
        have := mul_le_mul_of_nonneg_left hw4 hP0
        have hnum : P0 * (∫ x in L..U', |deriv (wI ϱ Δw L U') x|) +
            ∫ y in c * Real.log L..c * Real.log U', |deriv R y| ≤ 4 * M * P0 + V := by
          nlinarith
        exact div_le_div_of_nonneg_right hnum ht0.le

end DigitSums.H1.SH.MellinG
