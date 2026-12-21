import DigitSums.H4P.SpecD5.N36_Gallagher

/-!
# N3.6 part 4: interval Gallagher and the multiplicative (`y = e^u`) change of variables

`cov_bound`: `∫_{Y0}^{Y1} ‖Σ_j c_j e^{(σ+iγ_j) log y}‖² dy
   ≤ B · e^{(log(Y1/Y0))²/4} √π K Σ‖c_j‖²`  whenever `e^{(2σ+1)u} ≤ B` on `[log Y0, log Y1]`.
-/

open MeasureTheory Complex Finset intervalIntegral

namespace N36

variable {ι : Type*} [Fintype ι]

theorem gallagher_interval (γ : ι → ℝ) (c : ι → ℂ) (K α β : ℝ) (hαβ : α ≤ β)
    (hK : ∀ j, ∑ j', Real.exp (-(γ j - γ j') ^ 2 / 4) ≤ K) :
    ∫ u in α..β, ‖∑ j, c j * cexp (I * γ j * u)‖ ^ 2 ≤
      Real.exp ((β - α) ^ 2 / 4) * (Real.sqrt Real.pi * K * ∑ j, ‖c j‖ ^ 2) := by
  set a := (α + β) / 2 with ha
  obtain ⟨hint, hG⟩ := gallagher_gauss γ c a K hK
  set f : ℝ → ℝ := fun u => ‖∑ j, c j * cexp (I * γ j * u)‖ ^ 2 with hf
  have hfc : Continuous f := by rw [hf]; fun_prop
  set E := Real.exp ((β - α) ^ 2 / 4) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hg : Integrable (fun u => E * (Real.exp (-(u - a) ^ 2) * f u)) := hint.const_mul E
  rw [intervalIntegral.integral_of_le hαβ]
  calc ∫ u in Set.Ioc α β, f u
      ≤ ∫ u in Set.Ioc α β, E * (Real.exp (-(u - a) ^ 2) * f u) := by
        refine setIntegral_mono_on (hfc.integrableOn_Ioc) hg.integrableOn measurableSet_Ioc ?_
        intro u hu
        have hu1 : |u - a| ≤ (β - α) / 2 := by
          rw [abs_le]; exact ⟨by linarith [hu.1, hu.2, ha], by linarith [hu.1, hu.2, ha]⟩
        have : Real.exp (-((β - α) ^ 2 / 4)) ≤ Real.exp (-(u - a) ^ 2) := by
          apply Real.exp_le_exp.mpr
          have : (u - a) ^ 2 ≤ ((β - α) / 2) ^ 2 := by
            have := sq_le_sq' (by linarith [(abs_le.mp hu1).1]) (abs_le.mp hu1).2
            exact this
          nlinarith
        have h0 : 0 ≤ f u := by rw [hf]; positivity
        have hEE : E * Real.exp (-((β - α) ^ 2 / 4)) = 1 := by
          rw [hE, ← Real.exp_add]; simp
        calc f u = (E * Real.exp (-((β - α) ^ 2 / 4))) * f u := by rw [hEE, one_mul]
          _ ≤ E * (Real.exp (-(u - a) ^ 2) * f u) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this h0) hEpos.le
    _ ≤ ∫ u, E * (Real.exp (-(u - a) ^ 2) * f u) :=
        setIntegral_le_integral hg (Filter.Eventually.of_forall fun u => by
          have : 0 ≤ f u := by rw [hf]; positivity
          positivity)
    _ = E * ∫ u, Real.exp (-(u - a) ^ 2) * f u := integral_const_mul _ _
    _ ≤ E * (Real.sqrt Real.pi * K * ∑ j, ‖c j‖ ^ 2) := mul_le_mul_of_nonneg_left hG hEpos.le

theorem cov_bound (γ : ι → ℝ) (c : ι → ℂ) (σ K Y0 Y1 B : ℝ) (h0 : 0 < Y0) (h01 : Y0 ≤ Y1)
    (hB : ∀ u ∈ Set.Icc (Real.log Y0) (Real.log Y1), Real.exp ((2 * σ + 1) * u) ≤ B)
    (hK : ∀ j, ∑ j', Real.exp (-(γ j - γ j') ^ 2 / 4) ≤ K) :
    ∫ y in Y0..Y1, ‖∑ j, c j * cexp (((σ : ℂ) + I * γ j) * (Real.log y : ℂ))‖ ^ 2 ≤
      B * (Real.exp ((Real.log Y1 - Real.log Y0) ^ 2 / 4) *
        (Real.sqrt Real.pi * K * ∑ j, ‖c j‖ ^ 2)) := by
  set g : ℝ → ℝ := fun y => ‖∑ j, c j * cexp (((σ : ℂ) + I * γ j) * (Real.log y : ℂ))‖ ^ 2 with hg
  have hl : Real.log Y0 ≤ Real.log Y1 := Real.log_le_log h0 h01
  have hsub : ∫ u in Real.log Y0..Real.log Y1, (g ∘ Real.exp) u * Real.exp u =
      ∫ y in Real.exp (Real.log Y0)..Real.exp (Real.log Y1), g y := by
    refine intervalIntegral.integral_comp_mul_deriv' (f := Real.exp) (f' := Real.exp) ?_ ?_ ?_
    · intro x _; exact Real.hasDerivAt_exp x
    · exact Real.continuous_exp.continuousOn
    · have hc : ContinuousOn Real.log (Real.exp '' Set.uIcc (Real.log Y0) (Real.log Y1)) := by
        refine Real.continuousOn_log.mono ?_
        rintro _ ⟨x, _, rfl⟩
        exact (Real.exp_pos x).ne'
      rw [hg]
      refine ContinuousOn.pow (ContinuousOn.norm ?_) 2
      refine continuousOn_finsetSum _ fun j _ => ?_
      refine continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn ?_)
      exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hc)
  rw [Real.exp_log h0, Real.exp_log (by linarith)] at hsub
  rw [← hsub]
  have hpt : ∀ u : ℝ, (g ∘ Real.exp) u * Real.exp u =
      Real.exp ((2 * σ + 1) * u) * ‖∑ j, c j * cexp (I * γ j * u)‖ ^ 2 := by
    intro u
    simp only [Function.comp, hg, Real.log_exp]
    have : ∑ j, c j * cexp (((σ : ℂ) + I * γ j) * (u : ℂ)) =
        cexp ((σ * u : ℝ) : ℂ) * ∑ j, c j * cexp (I * γ j * u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (((σ : ℂ) + I * γ j) * (u : ℂ)) = ((σ * u : ℝ) : ℂ) + I * γ j * u by push_cast; ring,
        Complex.exp_add]
      ring
    rw [this, norm_mul, Complex.norm_exp, mul_pow, Complex.ofReal_re, ← Real.exp_natCast_mul,
      mul_right_comm, ← Real.exp_add]
    congr 2; push_cast; ring
  have hle : ∫ u in Real.log Y0..Real.log Y1, (g ∘ Real.exp) u * Real.exp u ≤
      ∫ u in Real.log Y0..Real.log Y1, B * ‖∑ j, c j * cexp (I * γ j * u)‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on hl ?_ ?_ ?_
    · refine Continuous.intervalIntegrable ?_ _ _
      simp only [hpt]; fun_prop
    · refine Continuous.intervalIntegrable ?_ _ _; fun_prop
    · intro u hu
      rw [hpt]
      exact mul_le_mul_of_nonneg_right (hB u hu) (by positivity)
  refine hle.trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (gallagher_interval γ c K _ _ hl hK)
    (le_trans (Real.exp_pos _).le (hB (Real.log Y0) ⟨le_refl _, hl⟩))

end N36
