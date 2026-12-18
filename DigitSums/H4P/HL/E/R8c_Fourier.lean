import Mathlib

/-!
# Node R8.6 (Duet E, seat r8c): the Fourier representation of the cutoff `χ`

Paper: `H4-final-v7.3.tex`, proof of `lem:majorant-m4`, l.325–329: "Let
`ϑ(ξ) = (1/2π) ∫_{-1}^1 e^t χ(t) e^{itξ} dt`, so that `|ϑ(ξ)| ≪_B (1+|ξ|)^{-B}` … and
`χ(t) = ∫_ℝ ϑ(ξ) e^{-t(1+iξ)} dξ`", and "By Plancherel's identity,
`∬ ϑ(ξ)ϑ(ξ') (1+iξ)(1+iξ')/(2+i(ξ+ξ')) dξ dξ' = ∫_0^1 |χ'(t)|² dt = 1`".

We use Mathlib's normalisation `𝓕 g (ξ) = ∫ e^{-2πitξ} g(t) dt` instead of the paper's: with
`θ = 𝓕(t ↦ e^t χ(t))` and `a(ξ) = 1 - 2πiξ` (the paper's `1 + iξ'` after `ξ' = -2πξ`):

* `chi_eq_integral` : `χ(t) = ∫ θ(ξ) e^{-t a(ξ)} dξ` (every `t ∈ ℝ`);
* `deriv_chi_eq_integral` : `-χ'(t) = ∫ θ(ξ) a(ξ) e^{-t a(ξ)} dξ`;
* `theta_decay` : `|θ(ξ)| (1+|ξ|) ≤ C (1+ξ²)⁻¹`, and `≤ C T^{-28} (1+ξ²)⁻¹` for `|ξ| ≥ T ≥ 1`;
* `plancherel_kk` : `∬ θ(ξ)θ(ξ') a(ξ)a(ξ')/(a(ξ)+a(ξ')) = ∫_0^1 χ'(t)² dt` (`= 1` for `ChiAdm`).

STATUS: PROVED (compiled by seat r8c; no `sorry`).
-/

open Real Complex MeasureTheory FourierTransform Set Filter Topology
open scoped ContDiff

namespace H4P.HL.E.R8c

/-- The analytic hypotheses on `χ` used here (all part of D's `ChiAdm`). -/
structure ChiHyp (χ : ℝ → ℝ) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n χ
  supp : ∀ t : ℝ, 1 < |t| → χ t = 0

/-- `g(t) = e^t χ(t)`, as a complex-valued function. -/
noncomputable def gC (χ : ℝ → ℝ) (t : ℝ) : ℂ := ((Real.exp t * χ t : ℝ) : ℂ)

/-- `θ = 𝓕 g`. -/
noncomputable def theta (χ : ℝ → ℝ) : ℝ → ℂ := 𝓕 (gC χ)

/-- `a(ξ) = 1 - 2πiξ`. -/
noncomputable def aa (ξ : ℝ) : ℂ := 1 - 2 * π * I * ξ

/-- The kernel `a(ξ)a(ξ')/(a(ξ)+a(ξ'))`. -/
noncomputable def kk (ξ ξ' : ℝ) : ℂ := aa ξ * aa ξ' / (aa ξ + aa ξ')

theorem aa_re (ξ : ℝ) : (aa ξ).re = 1 := by simp [aa]

theorem norm_aa_le (ξ : ℝ) : ‖aa ξ‖ ≤ 7 * (1 + |ξ|) := by
  unfold aa
  calc ‖(1 : ℂ) - 2 * π * I * ξ‖ ≤ ‖(1 : ℂ)‖ + ‖2 * π * I * (ξ : ℂ)‖ := norm_sub_le _ _
    _ = 1 + 2 * π * |ξ| := by
        simp [abs_of_pos Real.pi_pos]
    _ ≤ 7 * (1 + |ξ|) := by
        have h4 := Real.pi_lt_d2
        have h5 : 2 * π * |ξ| ≤ 6.3 * |ξ| := by nlinarith [abs_nonneg ξ]
        have := abs_nonneg ξ
        linarith

theorem aa_add_ne (ξ ξ' : ℝ) : aa ξ + aa ξ' ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [aa_re] at this

theorem two_le_norm_aa_add (ξ ξ' : ℝ) : 2 ≤ ‖aa ξ + aa ξ'‖ := by
  have h : (aa ξ + aa ξ').re = 2 := by simp [aa_re]; norm_num
  calc (2 : ℝ) = |(aa ξ + aa ξ').re| := by rw [h]; norm_num
    _ ≤ ‖aa ξ + aa ξ'‖ := Complex.abs_re_le_norm _

theorem norm_kk_le (ξ ξ' : ℝ) : ‖kk ξ ξ'‖ ≤ ‖aa ξ‖ * ‖aa ξ'‖ / 2 := by
  unfold kk
  rw [norm_div, norm_mul]
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (two_le_norm_aa_add ξ ξ')

variable {χ : ℝ → ℝ}

theorem ChiHyp.contDiff_top (h : ChiHyp χ) : ContDiff ℝ ∞ χ := contDiff_infty.2 h.smooth

theorem ChiHyp.differentiable (h : ChiHyp χ) : Differentiable ℝ χ :=
  (h.smooth 1).differentiable (by norm_num)

theorem gC_contDiff (h : ChiHyp χ) : ContDiff ℝ ∞ (gC χ) := by
  unfold gC
  exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.mul h.contDiff_top)

theorem ChiHyp.zero_of_not_mem (h : ChiHyp χ) {t : ℝ} (ht : t ∉ Icc (-1 : ℝ) 1) : χ t = 0 := by
  apply h.supp
  by_contra hc
  push Not at hc
  exact ht (abs_le.mp hc)

theorem gC_hasCompactSupport (h : ChiHyp χ) : HasCompactSupport (gC χ) :=
  HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)) fun t ht => by
    simp [gC, h.zero_of_not_mem ht]

theorem iteratedDeriv_gC_hasCompactSupport (h : ChiHyp χ) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k (gC χ)) := by
  induction k with
  | zero => simpa using gC_hasCompactSupport h
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem iteratedDeriv_gC_integrable (h : ChiHyp χ) (k : ℕ) :
    Integrable (iteratedDeriv k (gC χ)) := by
  apply Continuous.integrable_of_hasCompactSupport _ (iteratedDeriv_gC_hasCompactSupport h k)
  exact (gC_contDiff h).continuous_iteratedDeriv k (by exact_mod_cast le_top)

theorem gC_integrable (h : ChiHyp χ) : Integrable (gC χ) := by
  simpa using iteratedDeriv_gC_integrable h 0

/-- The decay order used throughout. -/
def nDec : ℕ := 31

/-- `(1 + |u|^n) ‖θ u‖ ≤ C`. -/
theorem theta_bound (h : ChiHyp χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, (1 + |u| ^ nDec) * ‖theta χ u‖ ≤ C := by
  refine ⟨(∫ v, ‖gC χ v‖) + ((2 * π) ^ nDec)⁻¹ * ∫ v, ‖iteratedDeriv nDec (gC χ) v‖,
    by positivity, fun u => ?_⟩
  exact Real.one_add_pow_mul_norm_fourier_le ((gC_contDiff h).of_le (by exact_mod_cast le_top))
    (fun k _ => iteratedDeriv_gC_integrable h k) u

theorem poly_ineq1 {x : ℝ} (hx : 0 ≤ x) : (1 + x) * (1 + x ^ 2) ≤ 4 * (1 + x ^ nDec) := by
  unfold nDec
  rcases le_total x 1 with h1 | h1
  · have h2 : x ^ 2 ≤ 1 := by nlinarith
    have h3 : 0 ≤ x ^ 31 := by positivity
    nlinarith
  · have a1 : x ≤ x ^ 31 := by
      calc x = x ^ 1 := (pow_one x).symm
        _ ≤ x ^ 31 := pow_le_pow_right₀ h1 (by norm_num)
    have a2 : x ^ 2 ≤ x ^ 31 := pow_le_pow_right₀ h1 (by norm_num)
    have a3 : x ^ 3 ≤ x ^ 31 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith

theorem poly_ineq2 {x T : ℝ} (hT : 1 ≤ T) (hx : T ≤ x) :
    (1 + x) * (1 + x ^ 2) * T ^ 28 ≤ 4 * (1 + x ^ nDec) := by
  unfold nDec
  have hx1 : 1 ≤ x := hT.trans hx
  have hT28 : T ^ 28 ≤ x ^ 28 := pow_le_pow_left₀ (by linarith) hx 28
  have h0 : 0 ≤ (1 + x) * (1 + x ^ 2) := by positivity
  have e : (1 + x) * (1 + x ^ 2) * x ^ 28 = x ^ 28 + x ^ 29 + x ^ 30 + x ^ 31 := by ring
  have a1 : x ^ 28 ≤ x ^ 31 := pow_le_pow_right₀ hx1 (by norm_num)
  have a2 : x ^ 29 ≤ x ^ 31 := pow_le_pow_right₀ hx1 (by norm_num)
  have a3 : x ^ 30 ≤ x ^ 31 := pow_le_pow_right₀ hx1 (by norm_num)
  calc (1 + x) * (1 + x ^ 2) * T ^ 28 ≤ (1 + x) * (1 + x ^ 2) * x ^ 28 :=
        mul_le_mul_of_nonneg_left hT28 h0
    _ ≤ 4 * (1 + x ^ 31) := by rw [e]; nlinarith

/-- **Decay of `θ`.** -/
theorem theta_decay (h : ChiHyp χ) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ ξ : ℝ, ‖theta χ ξ‖ * (1 + |ξ|) ≤ C * (1 + ξ ^ 2)⁻¹) ∧
      ∀ T : ℝ, 1 ≤ T → ∀ ξ : ℝ, T ≤ |ξ| →
        ‖theta χ ξ‖ * (1 + |ξ|) ≤ C * (T ^ 28)⁻¹ * (1 + ξ ^ 2)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := theta_bound h
  refine ⟨4 * C, by positivity, fun ξ => ?_, fun T hT ξ hξ => ?_⟩
  · have hpos : 0 < 1 + |ξ| ^ nDec := by positivity
    have h1 := poly_ineq1 (abs_nonneg ξ)
    rw [sq_abs] at h1
    have hq : 0 < 1 + ξ ^ 2 := by positivity
    rw [mul_comm (4 * C), ← div_eq_inv_mul, le_div_iff₀ hq]
    have hθ : ‖theta χ ξ‖ ≤ C / (1 + |ξ| ^ nDec) := by
      rw [le_div_iff₀ hpos, mul_comm]; exact hC ξ
    have hθ0 : 0 ≤ ‖theta χ ξ‖ := norm_nonneg _
    calc ‖theta χ ξ‖ * (1 + |ξ|) * (1 + ξ ^ 2) = ‖theta χ ξ‖ * ((1 + |ξ|) * (1 + ξ ^ 2)) := by
          ring
      _ ≤ ‖theta χ ξ‖ * (4 * (1 + |ξ| ^ nDec)) := mul_le_mul_of_nonneg_left h1 hθ0
      _ = 4 * ((1 + |ξ| ^ nDec) * ‖theta χ ξ‖) := by ring
      _ ≤ 4 * C := by linarith [hC ξ]
  · have hpos : 0 < 1 + |ξ| ^ nDec := by positivity
    have h1 := poly_ineq2 hT hξ
    rw [sq_abs] at h1
    have hq : 0 < (1 + ξ ^ 2) * T ^ 28 := by positivity
    have e : 4 * C * (T ^ 28)⁻¹ * (1 + ξ ^ 2)⁻¹ = 4 * C / ((1 + ξ ^ 2) * T ^ 28) := by
      field_simp
    rw [e, le_div_iff₀ hq]
    have hθ0 : 0 ≤ ‖theta χ ξ‖ := norm_nonneg _
    calc ‖theta χ ξ‖ * (1 + |ξ|) * ((1 + ξ ^ 2) * T ^ 28) =
          ‖theta χ ξ‖ * ((1 + |ξ|) * (1 + ξ ^ 2) * T ^ 28) := by ring
      _ ≤ ‖theta χ ξ‖ * (4 * (1 + |ξ| ^ nDec)) := mul_le_mul_of_nonneg_left h1 hθ0
      _ = 4 * ((1 + |ξ| ^ nDec) * ‖theta χ ξ‖) := by ring
      _ ≤ 4 * C := by linarith [hC ξ]

theorem theta_continuous (h : ChiHyp χ) : Continuous (theta χ) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (gC_integrable h)

/-- `‖θ(ξ)‖(1+|ξ|)` is integrable. -/
theorem theta_weight_integrable (h : ChiHyp χ) :
    Integrable (fun ξ : ℝ => ‖theta χ ξ‖ * (1 + |ξ|)) := by
  obtain ⟨C, _, hC, _⟩ := theta_decay h
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C) ?_ ?_
  · exact ((theta_continuous h).norm.mul (continuous_const.add continuous_abs)).aestronglyMeasurable
  · refine Eventually.of_forall fun ξ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hC ξ

theorem theta_norm_integrable (h : ChiHyp χ) : Integrable (fun ξ : ℝ => ‖theta χ ξ‖) := by
  refine (theta_weight_integrable h).mono' (theta_continuous h).norm.aestronglyMeasurable ?_
  refine Eventually.of_forall fun ξ => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have : 0 ≤ ‖theta χ ξ‖ * |ξ| := by positivity
  nlinarith

theorem theta_integrable (h : ChiHyp χ) : Integrable (theta χ) :=
  (integrable_norm_iff (theta_continuous h).aestronglyMeasurable).1 (theta_norm_integrable h)

/-- `θ(ξ) a(ξ) g(ξ)` is integrable for `g` continuous with `|g| ≤ B`. -/
theorem theta_aa_mul_integrable (h : ChiHyp χ) {g : ℝ → ℂ} (hg : Continuous g) {B : ℝ}
    (hB : ∀ ξ, ‖g ξ‖ ≤ B) : Integrable (fun ξ => theta χ ξ * aa ξ * g ξ) := by
  have hc : Continuous aa := by unfold aa; fun_prop
  refine Integrable.mono' ((theta_weight_integrable h).const_mul (7 * B)) ?_ ?_
  · exact (((theta_continuous h).mul hc).mul hg).aestronglyMeasurable
  · refine Eventually.of_forall fun ξ => ?_
    rw [norm_mul, norm_mul]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have h1 := norm_aa_le ξ
    have h2 := hB ξ
    have h3 : 0 ≤ ‖theta χ ξ‖ := norm_nonneg _
    calc ‖theta χ ξ‖ * ‖aa ξ‖ * ‖g ξ‖ ≤ ‖theta χ ξ‖ * (7 * (1 + |ξ|)) * B := by gcongr
      _ = 7 * B * (‖theta χ ξ‖ * (1 + |ξ|)) := by ring

theorem theta_mul_integrable (h : ChiHyp χ) {g : ℝ → ℂ} (hg : Continuous g) {B : ℝ}
    (hB : ∀ ξ, ‖g ξ‖ ≤ B) : Integrable (fun ξ => theta χ ξ * g ξ) := by
  refine Integrable.mono' ((theta_norm_integrable h).const_mul B) ?_ ?_
  · exact ((theta_continuous h).mul hg).aestronglyMeasurable
  · refine Eventually.of_forall fun ξ => ?_
    rw [norm_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB ξ) (norm_nonneg _)

theorem norm_exp_neg_mul_aa (t ξ : ℝ) : ‖cexp (-(t : ℂ) * aa ξ)‖ = Real.exp (-t) := by
  rw [Complex.norm_exp]
  congr 1
  simp [aa]

theorem continuous_exp_neg_mul_aa (t : ℝ) : Continuous fun ξ => cexp (-(t : ℂ) * aa ξ) := by
  unfold aa; fun_prop

/-- The inverse-Fourier integral at `t`, in the form we use. -/
theorem fourierInv_real (f : ℝ → ℂ) (t : ℝ) :
    𝓕⁻ f t = ∫ ξ : ℝ, cexp (2 * π * I * ξ * t) * f ξ := by
  rw [Real.fourierInv_eq']
  congr 1; ext ξ
  rw [smul_eq_mul]
  congr 1; congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast; ring

/-- **Fourier representation of `χ`.** `χ(t) = ∫ θ(ξ) e^{-t a(ξ)} dξ`. -/
theorem chi_eq_integral (h : ChiHyp χ) (t : ℝ) :
    (χ t : ℂ) = ∫ ξ, theta χ ξ * cexp (-(t : ℂ) * aa ξ) := by
  have hinv := congrFun (Continuous.fourierInv_fourier_eq (gC_contDiff h).continuous
    (gC_integrable h) (theta_integrable h)) t
  rw [fourierInv_real] at hinv
  have e1 : ∀ ξ : ℝ, theta χ ξ * cexp (-(t : ℂ) * aa ξ) =
      cexp (-(t : ℂ)) * (cexp (2 * π * I * ξ * t) * 𝓕 (gC χ) ξ) := by
    intro ξ
    rw [theta, ← mul_assoc, ← Complex.exp_add, mul_comm]
    congr 2
    simp [aa]; ring
  simp_rw [e1]
  rw [integral_const_mul, hinv, gC]
  push_cast
  rw [← mul_assoc, ← Complex.exp_add]
  simp

theorem hasDerivAt_gC (h : ChiHyp χ) (t : ℝ) :
    HasDerivAt (gC χ) ((Real.exp t * (χ t + deriv χ t) : ℝ) : ℂ) t := by
  have h1 := (Real.hasDerivAt_exp t).mul (h.differentiable t).hasDerivAt
  have h2 := h1.ofReal_comp
  convert h2 using 1
  · rfl
  · congr 1; ring

theorem deriv_gC (h : ChiHyp χ) :
    deriv (gC χ) = fun t => ((Real.exp t * (χ t + deriv χ t) : ℝ) : ℂ) := by
  ext t; exact (hasDerivAt_gC h t).deriv

/-- **Fourier representation of `-χ'`.** `-χ'(t) = ∫ θ(ξ) a(ξ) e^{-t a(ξ)} dξ`. -/
theorem deriv_chi_eq_integral (h : ChiHyp χ) (t : ℝ) :
    (-(deriv χ t) : ℂ) = ∫ ξ, theta χ ξ * aa ξ * cexp (-(t : ℂ) * aa ξ) := by
  have hdi : Integrable (deriv (gC χ)) := by
    simpa [iteratedDeriv_one] using iteratedDeriv_gC_integrable h 1
  have hdiff : Differentiable ℝ (gC χ) := (gC_contDiff h).differentiable (by norm_num)
  have hF := Real.fourier_deriv (gC_integrable h) hdiff hdi
  have hcont : Continuous (deriv (gC χ)) :=
    (gC_contDiff h).continuous_deriv (by norm_num)
  have hFi : Integrable (𝓕 (deriv (gC χ))) := by
    rw [hF]
    have : (fun x : ℝ => (2 * π * I * x) • 𝓕 (gC χ) x) =
        fun ξ => theta χ ξ * aa ξ * (-1) + theta χ ξ * 1 := by
      ext ξ; simp only [smul_eq_mul, theta, aa]; ring
    rw [this]
    exact (theta_aa_mul_integrable h continuous_const (B := 1) (fun _ => by simp)).add
      (theta_mul_integrable h continuous_const (B := 1) (fun _ => by simp))
  have hinv := congrFun (Continuous.fourierInv_fourier_eq hcont hdi hFi) t
  have hinv0 := congrFun (Continuous.fourierInv_fourier_eq (gC_contDiff h).continuous
    (gC_integrable h) (theta_integrable h)) t
  rw [fourierInv_real] at hinv hinv0
  rw [hF] at hinv
  have e1 : ∀ ξ : ℝ, theta χ ξ * aa ξ * cexp (-(t : ℂ) * aa ξ) =
      cexp (-(t : ℂ)) * (cexp (2 * π * I * ξ * t) * 𝓕 (gC χ) ξ) -
        cexp (-(t : ℂ)) * (cexp (2 * π * I * ξ * t) * ((2 * π * I * ξ) • 𝓕 (gC χ) ξ)) := by
    intro ξ
    have : cexp (-(t : ℂ) * aa ξ) = cexp (-(t : ℂ)) * cexp (2 * π * I * ξ * t) := by
      rw [← Complex.exp_add]; congr 1; simp [aa]; ring
    rw [this, theta, smul_eq_mul, aa]; ring
  simp_rw [e1]
  have i1 : Integrable (fun ξ : ℝ => cexp (-(t : ℂ)) *
      (cexp (2 * π * I * ξ * t) * 𝓕 (gC χ) ξ)) := by
    refine Integrable.const_mul ?_ _
    have := theta_mul_integrable h (g := fun ξ : ℝ => cexp (2 * π * I * ξ * t))
      (by fun_prop) (B := 1) (fun ξ => by
        rw [Complex.norm_exp]; simp)
    simpa [theta, mul_comm] using this
  have i2 : Integrable (fun ξ : ℝ => cexp (-(t : ℂ)) *
      (cexp (2 * π * I * ξ * t) * ((2 * π * I * ξ) • 𝓕 (gC χ) ξ))) := by
    refine Integrable.const_mul ?_ _
    have hc : Continuous fun ξ : ℝ => cexp (2 * π * I * ξ * t) := by fun_prop
    have := ((theta_aa_mul_integrable h hc (B := 1) (fun ξ => by
        rw [Complex.norm_exp]; simp)).neg.add
      (theta_mul_integrable h hc (B := 1) (fun ξ => by rw [Complex.norm_exp]; simp)))
    refine this.congr (Eventually.of_forall fun ξ => ?_)
    simp only [Pi.add_apply, Pi.neg_apply, theta, aa, smul_eq_mul]; ring
  rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, hinv0, hinv,
    deriv_gC h, gC]
  push_cast
  have hexp : cexp (-(t : ℂ)) * cexp t = 1 := by rw [← Complex.exp_add]; simp
  linear_combination ((deriv χ t : ℝ) : ℂ) * hexp

/-- `∫_{t>0} e^{-t(a+a')} dt = 1/(a+a')`. -/
theorem integral_exp_aa (ξ ξ' : ℝ) :
    ∫ t in Ioi (0 : ℝ), cexp (-(aa ξ + aa ξ') * t) = 1 / (aa ξ + aa ξ') := by
  have hre : (-(aa ξ + aa ξ')).re < 0 := by simp [aa_re]
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have := aa_add_ne ξ ξ'
  field_simp

/-- `deriv χ t = 0` for `t > 1`. -/
theorem deriv_chi_eq_zero (h : ChiHyp χ) {t : ℝ} (ht : 1 < t) : deriv χ t = 0 := by
  have hev : χ =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact h.supp s (by rw [abs_of_pos (by linarith [mem_Ioi.mp hs])]; exact hs)
  rw [hev.deriv_eq]; simp

/-- **Plancherel step (l.329).** `∬ θ(ξ)θ(ξ') kk(ξ,ξ') = ∫_0^1 χ'(t)² dt`. -/
theorem plancherel_kk (h : ChiHyp χ) :
    ∫ p : ℝ × ℝ, theta χ p.1 * theta χ p.2 * kk p.1 p.2 =
      ((∫ t in (0 : ℝ)..1, (deriv χ t) ^ 2 : ℝ) : ℂ) := by
  set F : ℝ × ℝ → ℝ → ℂ := fun p t =>
    theta χ p.1 * aa p.1 * cexp (-(t : ℂ) * aa p.1) *
      (theta χ p.2 * aa p.2 * cexp (-(t : ℂ) * aa p.2)) with hF
  -- integrability of `F` on the product
  have hmeasF : Continuous (Function.uncurry F) := by
    have hc : Continuous aa := by unfold aa; fun_prop
    have ht := theta_continuous h
    simp only [hF]
    fun_prop
  have hFint : Integrable (Function.uncurry F)
      ((volume : Measure (ℝ × ℝ)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have i1 : Integrable (fun p : ℝ × ℝ => (‖theta χ p.1‖ * (7 * (1 + |p.1|))) *
        (‖theta χ p.2‖ * (7 * (1 + |p.2|)))) (volume : Measure (ℝ × ℝ)) := by
      have a := (theta_weight_integrable h).const_mul 7
      have b := Integrable.mul_prod a a
      refine b.congr (Eventually.of_forall fun p => ?_)
      simp only; ring
    have i2 : Integrable (fun t : ℝ => Real.exp (-(2 * t))) (volume.restrict (Ioi (0 : ℝ))) := by
      have := (exp_neg_integrableOn_Ioi 0 (b := 2) (by norm_num))
      simpa [IntegrableOn, mul_comm] using this
    have i3 := Integrable.mul_prod i1 i2
    refine Integrable.mono' i3 hmeasF.aestronglyMeasurable ?_
    refine Eventually.of_forall fun q => ?_
    obtain ⟨p, t⟩ := q
    simp only [Function.uncurry, hF, norm_mul, norm_exp_neg_mul_aa]
    have hA := norm_aa_le p.1
    have hB := norm_aa_le p.2
    have e2 : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]; ring_nf
    rw [e2]
    have h1 : 0 ≤ ‖theta χ p.1‖ := norm_nonneg _
    have h2 : 0 ≤ ‖theta χ p.2‖ := norm_nonneg _
    have h3 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    calc ‖theta χ p.1‖ * ‖aa p.1‖ * Real.exp (-t) * (‖theta χ p.2‖ * ‖aa p.2‖ * Real.exp (-t))
        ≤ ‖theta χ p.1‖ * (7 * (1 + |p.1|)) * Real.exp (-t) *
            (‖theta χ p.2‖ * (7 * (1 + |p.2|)) * Real.exp (-t)) := by gcongr
      _ = _ := by ring
  -- the two orders of integration
  have hswap := integral_integral_swap hFint
  have hL : ∀ p : ℝ × ℝ, ∫ t in Ioi (0 : ℝ), F p t = theta χ p.1 * theta χ p.2 * kk p.1 p.2 := by
    intro p
    have e : ∀ t : ℝ, F p t = theta χ p.1 * aa p.1 * (theta χ p.2 * aa p.2) *
        cexp (-(aa p.1 + aa p.2) * t) := by
      intro t
      simp only [hF]
      have : cexp (-(aa p.1 + aa p.2) * t) = cexp (-(t : ℂ) * aa p.1) * cexp (-(t : ℂ) * aa p.2) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [this]; ring
    simp_rw [e]
    rw [integral_const_mul, integral_exp_aa, kk]
    field_simp
  have hR : ∀ t : ℝ, ∫ p : ℝ × ℝ, F p t = ((deriv χ t) ^ 2 : ℝ) := by
    intro t
    have := integral_prod_mul (μ := volume) (ν := volume)
      (fun ξ : ℝ => theta χ ξ * aa ξ * cexp (-(t : ℂ) * aa ξ))
      (fun ξ : ℝ => theta χ ξ * aa ξ * cexp (-(t : ℂ) * aa ξ))
    simp only [hF]
    rw [Measure.volume_eq_prod, this, ← deriv_chi_eq_integral h t]
    push_cast; ring
  simp_rw [hL] at hswap
  rw [hswap]
  simp_rw [hR]
  rw [integral_complex_ofReal]
  congr 1
  -- `∫_{t>0} χ'² = ∫_0^1 χ'²`
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hzero : ∫ t in Ioi (1 : ℝ), (deriv χ t) ^ 2 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    rw [deriv_chi_eq_zero h ht]; ring
  have hcd : Continuous (deriv χ) := (h.smooth 1).continuous_deriv (by norm_num)
  have hint1 : IntegrableOn (fun t => (deriv χ t) ^ 2) (Ioc 0 1) :=
    (hcd.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun t => (deriv χ t) ^ 2) (Ioi 1) := by
    refine (integrableOn_zero).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp [deriv_chi_eq_zero h ht]
  rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint1 hint2, hzero,
    add_zero]

end H4P.HL.E.R8c
