import DigitSums.H1.ShellClean
import DigitSums.H1.SH.MellinSD

/-!
# Derivatives of the mollified step function (Q13191, R2, step 1)

`convC g κ u = ∫ g(w) κ(u-w) dw`.  For `κ` smooth with compact support and `g` bounded measurable:
`convC g κ` is `C^∞` and `iteratedDeriv i (convC g κ) = convC g (iteratedDeriv i κ)`;
hence `‖iteratedDeriv i (convC g κ) u‖ ≤ ‖g‖_∞ ∫ ‖iteratedDeriv i κ‖`.
-/
open MeasureTheory Complex
open scoped ContDiff Convolution

noncomputable section
namespace DigitSums.H1.SH.MellinG

/-- `convC g κ u = ∫ g w * κ (u - w)`. -/
def convC (g κ : ℝ → ℂ) (u : ℝ) : ℂ := ∫ w, g w * κ (u - w)

lemma convC_eq (g κ : ℝ → ℂ) :
    convC g κ = g ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] κ := by
  funext u
  simp [convC, MeasureTheory.convolution_def]

lemma iter_compact {κ : ℝ → ℂ} (_hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (i : ℕ) :
    HasCompactSupport (iteratedDeriv i κ) := by
  rw [iteratedDeriv_eq_iterate]
  induction i with
  | zero => simpa using hc
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.deriv

lemma iter_smooth {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) (i : ℕ) : ContDiff ℝ ∞ (iteratedDeriv i κ) := by
  rw [iteratedDeriv_eq_iterate]
  exact hκ.iterate_deriv i

theorem iteratedDeriv_convC {g κ : ℝ → ℂ} (hg : LocallyIntegrable g volume)
    (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (i : ℕ) :
    iteratedDeriv i (convC g κ) = convC g (iteratedDeriv i κ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have h1 : ContDiff ℝ 1 (iteratedDeriv i κ) := (iter_smooth hκ i).of_le (by exact_mod_cast le_top)
    have := (iter_compact hκ hc i).hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
      hg h1 x
    rw [convC_eq, convC_eq, this.deriv, iteratedDeriv_succ]

theorem contDiff_convC {g κ : ℝ → ℂ} (hg : LocallyIntegrable g volume)
    (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) : ContDiff ℝ ∞ (convC g κ) := by
  rw [convC_eq]
  exact hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hg hκ

lemma norm_convC_le {g κ : ℝ → ℂ} (hg : ∀ w, ‖g w‖ ≤ 1) (hκ : Integrable κ) (u : ℝ) :
    ‖convC g κ u‖ ≤ ∫ v, ‖κ v‖ := by
  unfold convC
  have : ∫ v, ‖κ v‖ = ∫ w, ‖κ (u - w)‖ := by
    rw [← integral_sub_left_eq_self (fun v => ‖κ v‖) volume u]
  rw [this]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (hκ.norm.comp_sub_left u) (Filter.Eventually.of_forall fun w => ?_)
  show ‖g w * κ (u - w)‖ ≤ ‖κ (u - w)‖
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg w)


open DigitSums.H1.ShellClean (AdmPhi kerD smoothG)

/-- The complex mollifier `k_Δ`. -/
def kC (φ : ℝ → ℝ) (Δ : ℝ) (v : ℝ) : ℂ := ((kerD φ Δ v : ℝ) : ℂ)

lemma smoothG_eq_convC (g : ℝ → ℂ) (φ : ℝ → ℝ) (Δ : ℝ) :
    smoothG g φ Δ = convC g (kC φ Δ) := by
  funext u
  unfold smoothG convC kC
  rw [← integral_sub_left_eq_self (fun w => g w * ((kerD φ Δ (u - w) : ℝ) : ℂ)) volume u]
  simp

lemma kC_eq (φ : ℝ → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    kC φ Δ = fun v => (Δ⁻¹ : ℂ) * (fun x : ℝ => ((φ x : ℝ) : ℂ)) (Δ⁻¹ * v) := by
  funext v
  simp [kC, kerD, div_eq_inv_mul]

lemma contDiff_kC {φ : ℝ → ℝ} (hφ : AdmPhi φ) (Δ : ℝ) : ContDiff ℝ ∞ (kC φ Δ) := by
  have : kC φ Δ = fun v => ((Δ⁻¹ * φ (v / Δ) : ℝ) : ℂ) := by
    funext v; simp [kC, kerD]
  rw [this]
  exact Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (hφ.smooth.comp (contDiff_id.div_const Δ)))

lemma hasCompactSupport_kC {φ : ℝ → ℝ} (hφ : AdmPhi φ) {Δ : ℝ} (hΔ : 0 < Δ) :
    HasCompactSupport (kC φ Δ) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-Δ) Δ) isCompact_Icc
  intro v hv
  exact hφ.kerD_zero hΔ (fun h => hv (by simp [kC, h]))

lemma iteratedDeriv_kC {φ : ℝ → ℝ} (hφ : AdmPhi φ) {Δ : ℝ} (hΔ : 0 < Δ) (i : ℕ) (v : ℝ) :
    iteratedDeriv i (kC φ Δ) v =
      (Δ⁻¹ : ℂ) * ((Δ⁻¹ : ℂ) ^ i * iteratedDeriv i (fun x : ℝ => ((φ x : ℝ) : ℂ)) (Δ⁻¹ * v)) := by
  have hs : ContDiff ℝ ∞ (fun x : ℝ => ((φ x : ℝ) : ℂ)) := hφ.smoothC
  rw [kC_eq φ hΔ]
  have h1 : iteratedDeriv i (fun v : ℝ => (Δ⁻¹ : ℂ) * (fun x : ℝ => ((φ x : ℝ) : ℂ)) (Δ⁻¹ * v)) v
      = (Δ⁻¹ : ℂ) * iteratedDeriv i (fun v : ℝ => (fun x : ℝ => ((φ x : ℝ) : ℂ)) (Δ⁻¹ * v)) v := by
    have := iteratedDeriv_fun_const_smul_field (n := i) (x := v) (Δ⁻¹ : ℂ)
      (fun v : ℝ => (fun x : ℝ => ((φ x : ℝ) : ℂ)) (Δ⁻¹ * v))
    simpa using this
  rw [h1]
  congr 1
  have := iteratedDeriv_comp_const_smul (𝕜 := ℝ) (n := i)
    (hs.of_le (by exact_mod_cast le_top)) (Δ⁻¹)
  rw [this]
  simp [Complex.real_smul]


/-- `P_i = ∫ ‖φ^{(i)}‖` (scale-free constant). -/
def Pn (φ : ℝ → ℝ) (i : ℕ) : ℝ := ∫ x, ‖iteratedDeriv i (fun x : ℝ => ((φ x : ℝ) : ℂ)) x‖

lemma Pn_nonneg (φ : ℝ → ℝ) (i : ℕ) : 0 ≤ Pn φ i := integral_nonneg fun _ => norm_nonneg _

lemma integral_norm_iteratedDeriv_kC {φ : ℝ → ℝ} (hφ : AdmPhi φ) {Δ : ℝ} (hΔ : 0 < Δ) (i : ℕ) :
    ∫ v, ‖iteratedDeriv i (kC φ Δ) v‖ = Pn φ i * Δ⁻¹ ^ i := by
  have h1 : ∀ v, ‖iteratedDeriv i (kC φ Δ) v‖ =
      Δ⁻¹ ^ (i + 1) * ‖iteratedDeriv i (fun x : ℝ => ((φ x : ℝ) : ℂ)) (Δ⁻¹ * v)‖ := by
    intro v
    rw [iteratedDeriv_kC hφ hΔ, norm_mul, norm_mul, norm_pow]
    have h0 : ‖(Δ⁻¹ : ℂ)‖ = Δ⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ]
    rw [h0, pow_succ]
    ring
  simp_rw [h1]
  rw [integral_const_mul]
  have := Measure.integral_comp_mul_left
    (fun x : ℝ => ‖iteratedDeriv i (fun x : ℝ => ((φ x : ℝ) : ℂ)) x‖) (Δ⁻¹)
  rw [this]
  simp only [Pn, smul_eq_mul, inv_inv, abs_of_pos hΔ, pow_succ]
  field_simp

lemma norm_iteratedDeriv_smoothG_le {g : ℝ → ℂ} (hgm : Measurable g) (hg : ∀ w, ‖g w‖ ≤ 1)
    {φ : ℝ → ℝ} (hφ : AdmPhi φ) {Δ : ℝ} (hΔ : 0 < Δ) (i : ℕ) (u : ℝ) :
    ‖iteratedDeriv i (smoothG g φ Δ) u‖ ≤ Pn φ i * Δ⁻¹ ^ i := by
  have hli : LocallyIntegrable g volume :=
    (locallyIntegrable_const (1 : ℂ)).mono hgm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by simpa using hg w)
  rw [smoothG_eq_convC, iteratedDeriv_convC hli (contDiff_kC hφ Δ) (hasCompactSupport_kC hφ hΔ)]
  have hint : Integrable (iteratedDeriv i (kC φ Δ)) :=
    ((iter_smooth (contDiff_kC hφ Δ) i).continuous).integrable_of_hasCompactSupport
      (iter_compact (contDiff_kC hφ Δ) (hasCompactSupport_kC hφ hΔ) i)
  refine (norm_convC_le hg hint u).trans (le_of_eq ?_)
  exact integral_norm_iteratedDeriv_kC hφ hΔ i

end DigitSums.H1.SH.MellinG
