import Mathlib
import DigitSums.H1.Spec
/-!
# `lem:shell-clean` (Paper 1 v4.3, Appendix B): smooth dyadic-shell `L²` and `L¹` bound

For a `1`-bounded piecewise constant `g : ℝ/ℤ → ℂ` with at most `J` jumps and the mollified
`g_Δ = g * K_Δ` (`K_Δ(v) = Δ⁻¹ φ(v/Δ)`, `Δ = N^{-2}`, `φ ∈ C_c^∞([-1,1])`, `φ ≥ 0`, `∫ φ = 1`):

* (1) `g_Δ = g` off an explicit set `E_Δ ⊂ [0,1)` of measure `≤ 2JN^{-2}`, and at most
  `3(b²+1)J` integers `n ∈ [b^{r-1}, b^r)` (`b^r ≤ bN`) have `{log_b n} ∈ E_Δ`;
* (2) dyadic `L²` bound `∑_{R<|k|≤2R} |ĝ_Δ(k)|² ≤ J/(2R)` (Parseval for `g(·+h) - g`,
  `h = 1/(4R)`, Mathlib's `hasSum_sq_fourierCoeffOn`), the `L¹` bound `≤ √J` (Cauchy–Schwarz),
  `|ĝ_Δ(k)| ≤ 1`, the decay `|ĝ_Δ(k)| ≪_A (|k|Δ)^{-A}` (Mathlib's
  `Real.one_add_pow_mul_norm_fourier_le` for `φ̂`, `ĝ_Δ(k) = ĝ(k) φ̂(kΔ)` by Fubini), the tail
  `∑_{|k|>N³} ≪ N^{-7}` and the head `∑_{|k|≤N³} ≪ √J log N`.

No literature input: everything is proved from Mathlib. Main theorem: `shell_clean`.
-/
open MeasureTheory Complex
open scoped ContDiff FourierTransform

noncomputable section
namespace DigitSums.H1.ShellClean
open DigitSums.H1.Spec (e)

/-- Admissible mollifier: `φ ∈ C_c^∞([-1,1])`, `φ ≥ 0`, `∫ φ = 1`. -/
structure AdmPhi (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  nonneg : ∀ x, 0 ≤ φ x
  supp : ∀ x, φ x ≠ 0 → x ∈ Set.Icc (-1 : ℝ) 1
  integral_one : ∫ x, φ x = 1

namespace AdmPhi
variable {φ : ℝ → ℝ} (hφ : AdmPhi φ)
include hφ

lemma hasCompactSupport : HasCompactSupport φ := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-1:ℝ) 1) isCompact_Icc
  intro x hx; exact hφ.supp x hx

lemma hasCompactSupportC : HasCompactSupport (fun x => (φ x : ℂ)) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-1:ℝ) 1) isCompact_Icc
  intro x hx; exact hφ.supp x (by simpa using hx)

lemma smoothC : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hφ.smooth

lemma iter_compact (k : ℕ) : HasCompactSupport (iteratedDeriv k (fun x => (φ x : ℂ))) := by
  rw [iteratedDeriv_eq_iterate]
  induction k with
  | zero => simpa using hφ.hasCompactSupportC
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.deriv

lemma iter_integrable (k : ℕ) : Integrable (iteratedDeriv k (fun x => (φ x : ℂ))) :=
  (hφ.smoothC.continuous_iteratedDeriv k (by exact_mod_cast le_top)).integrable_of_hasCompactSupport
    (hφ.iter_compact k)

lemma integrable : Integrable φ :=
  (hφ.smooth.continuous).integrable_of_hasCompactSupport hφ.hasCompactSupport

lemma integral_normC : ∫ v, ‖(φ v : ℂ)‖ = 1 := by
  simp_rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg _)]
  exact hφ.integral_one

lemma norm_fourier_le_one (ξ : ℝ) : ‖𝓕 (fun x => (φ x : ℂ)) ξ‖ ≤ 1 := by
  have := Real.norm_fourier_le_integral_norm (fun x => (φ x : ℂ)) ξ
  rwa [hφ.integral_normC] at this

/-- Rapid decay of `φ̂`. -/
lemma fourier_decay (A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, ξ ≠ 0 →
    ‖𝓕 (fun x => (φ x : ℂ)) ξ‖ ≤ C / |ξ| ^ A := by
  have h := Real.one_add_pow_mul_norm_fourier_le (f := fun x => (φ x : ℂ)) (n := A)
    (hφ.smoothC.of_le (by exact_mod_cast le_top)) (fun k _ => hφ.iter_integrable k)
  set C0 := (∫ v, ‖(φ v : ℂ)‖) + ((2 * Real.pi) ^ A)⁻¹ *
    ∫ v, ‖iteratedDeriv A (fun x => (φ x : ℂ)) v‖ with hC0
  have hC0pos : 0 < C0 := by
    rw [hC0, hφ.integral_normC]
    have : 0 ≤ ((2 * Real.pi) ^ A)⁻¹ * ∫ v, ‖iteratedDeriv A (fun x => (φ x : ℂ)) v‖ := by
      apply mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
    linarith
  refine ⟨C0, hC0pos, fun ξ hξ => ?_⟩
  have hpos : 0 < |ξ| ^ A := pow_pos (abs_pos.mpr hξ) A
  rw [le_div_iff₀ hpos]
  have := h ξ
  nlinarith [norm_nonneg (𝓕 (fun x => (φ x : ℂ)) ξ)]

end AdmPhi

/-! ## Kernel, smoothing, Fourier coefficients -/

/-- `K_Δ(v) = Δ⁻¹ φ(v/Δ)`. -/
def kerD (φ : ℝ → ℝ) (Δ v : ℝ) : ℝ := Δ⁻¹ * φ (v / Δ)

/-- `g_Δ = g * K_Δ`: `g_Δ(u) = ∫ g(u - v) K_Δ(v) dv`. -/
def smoothG (g : ℝ → ℂ) (φ : ℝ → ℝ) (Δ u : ℝ) : ℂ := ∫ v, g (u - v) * (kerD φ Δ v : ℂ)

/-- Fourier coefficient on `ℝ/ℤ`: `f̂(k) = ∫_0^1 f(u) e(-ku) du`. -/
def fc (f : ℝ → ℂ) (k : ℤ) : ℂ := ∫ u in (0:ℝ)..1, f u * e (-(k * u))

/-- `K̂_Δ(k) = ∫ K_Δ(v) e(-kv) dv`. -/
def kT (φ : ℝ → ℝ) (Δ : ℝ) (k : ℤ) : ℂ := ∫ v, (kerD φ Δ v : ℂ) * e (-(k * v))

lemma e_add' (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_e' (x : ℝ) : ‖e x‖ = 1 := by
  simp only [e]
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_e' : Continuous e := by
  unfold e; fun_prop

lemma e_int (m : ℤ) : e m = 1 := by
  simp only [e]
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

namespace AdmPhi
variable {φ : ℝ → ℝ} (hφ : AdmPhi φ)
include hφ

omit hφ in
lemma kT_eq {Δ : ℝ} (hΔ : 0 < Δ) (k : ℤ) :
    kT φ Δ k = 𝓕 (fun x => (φ x : ℂ)) (k * Δ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  set F : ℝ → ℂ := fun x => cexp (↑(-2 * Real.pi * x * (k * Δ)) * I) • (φ x : ℂ) with hF
  have h1 : ∀ v, (kerD φ Δ v : ℂ) * e (-(k * v)) = (Δ⁻¹ : ℂ) * F (v / Δ) := by
    intro v
    simp only [kerD, hF, e, smul_eq_mul]
    push_cast
    have hΔ' : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
    rw [show (2 * (Real.pi : ℂ) * I * -((k : ℂ) * (v : ℂ))) =
      (-2 * (Real.pi : ℂ) * ((v : ℂ) / (Δ : ℂ)) * ((k : ℂ) * (Δ : ℂ))) * I by field_simp]
    ring
  simp only [kT]
  simp_rw [h1]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => F x) Δ, abs_of_pos hΔ]
  rw [Complex.real_smul]
  push_cast
  generalize (∫ y, F y) = X
  have hΔ' : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  field_simp

lemma norm_kT_le {Δ : ℝ} (hΔ : 0 < Δ) (k : ℤ) : ‖kT φ Δ k‖ ≤ 1 := by
  rw [kT_eq hΔ]; exact hφ.norm_fourier_le_one _

lemma kerD_nonneg {Δ : ℝ} (hΔ : 0 < Δ) (v : ℝ) : 0 ≤ kerD φ Δ v :=
  mul_nonneg (inv_nonneg.mpr hΔ.le) (hφ.nonneg _)

lemma kerD_zero {Δ : ℝ} (hΔ : 0 < Δ) {v : ℝ} (hv : kerD φ Δ v ≠ 0) : v ∈ Set.Icc (-Δ) Δ := by
  have : φ (v / Δ) ≠ 0 := fun h => hv (by simp [kerD, h])
  have h := hφ.supp _ this
  rw [Set.mem_Icc, le_div_iff₀ hΔ, div_le_iff₀ hΔ] at h
  constructor <;> linarith [h.1, h.2]

lemma kerD_integrable {Δ : ℝ} (hΔ : 0 < Δ) : Integrable (kerD φ Δ) := by
  have := (hφ.integrable.comp_div hΔ.ne').const_mul Δ⁻¹
  exact this

lemma kerD_integral {Δ : ℝ} (hΔ : 0 < Δ) : ∫ v, kerD φ Δ v = 1 := by
  simp only [kerD]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => φ x) Δ, abs_of_pos hΔ,
    hφ.integral_one, smul_eq_mul, mul_one, inv_mul_cancel₀ hΔ.ne']

lemma kerD_continuous {Δ : ℝ} : Continuous (kerD φ Δ) := by
  unfold kerD; exact continuous_const.mul (hφ.smooth.continuous.comp (by fun_prop))

end AdmPhi

/-- `g : ℝ/ℤ → ℂ` piecewise constant, `|g| ≤ 1`, with jumps only at the points of `D ⊂ [0,1)`
(mod 1): `g` is constant on every closed interval containing no point of `D + ℤ`. -/
structure PwConst (g : ℝ → ℂ) (D : Finset ℝ) : Prop where
  periodic : Function.Periodic g 1
  bound : ∀ u, ‖g u‖ ≤ 1
  meas : Measurable g
  mem : ∀ d ∈ D, d ∈ Set.Ico (0:ℝ) 1
  const : ∀ u v : ℝ, u ≤ v → (∀ x ∈ Set.Icc u v, ∀ d ∈ D, ∀ m : ℤ, x ≠ d + m) → g u = g v

lemma shift_integral {g : ℝ → ℂ} (hg : Function.Periodic g 1) (k : ℤ) (v : ℝ) :
    ∫ u in (0:ℝ)..1, g (u - v) * e (-(k * u)) = e (-(k * v)) * fc g k := by
  set G : ℝ → ℂ := fun w => g w * e (-(k * w)) with hG
  have hGp : Function.Periodic G 1 := by
    intro w
    simp only [hG, hg w]
    congr 1
    rw [show -((k:ℝ) * (w + 1)) = -(k * w) + ((-k : ℤ) : ℝ) by push_cast; ring, e_add', e_int, mul_one]
  have h1 : ∀ u, g (u - v) * e (-(k * u)) = e (-(k * v)) * G (u - v) := by
    intro u
    simp only [hG]
    rw [show -((k:ℝ) * u) = -(k * v) + -(k * (u - v)) by ring, e_add']
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right]
  congr 1
  have := hGp.intervalIntegral_add_eq (-v) 0
  simp only [zero_add] at this
  rw [show (1:ℝ) - v = -v + 1 by ring, zero_sub, this]
  rfl

lemma shift_integral_add {g : ℝ → ℂ} (hg : Function.Periodic g 1) (k : ℤ) (h : ℝ) :
    ∫ u in (0:ℝ)..1, g (u + h) * e (-(k * u)) = e (k * h) * fc g k := by
  have := shift_integral hg k (-h)
  simp only [sub_neg_eq_add] at this
  simpa using this

namespace AdmPhi
variable {φ : ℝ → ℝ} (hφ : AdmPhi φ)
include hφ

lemma fc_smoothG {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {Δ : ℝ} (hΔ : 0 < Δ) (k : ℤ) :
    fc (smoothG g φ Δ) k = fc g k * kT φ Δ k := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  set H : ℝ → ℝ → ℂ := fun u v => g (u - v) * (kerD φ Δ v : ℂ) * e (-(k * u)) with hH
  have hmeas : AEStronglyMeasurable (Function.uncurry H) (μ.prod volume) := by
    apply Measurable.aestronglyMeasurable
    simp only [hH, Function.uncurry]
    apply Measurable.mul
    · apply Measurable.mul
      · exact hg.meas.comp (measurable_fst.sub measurable_snd)
      · exact (Complex.measurable_ofReal.comp hφ.kerD_continuous.measurable).comp measurable_snd
    · exact continuous_e'.measurable.comp ((measurable_const.mul measurable_fst).neg)
  have hint : Integrable (Function.uncurry H) (μ.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ => (1:ℝ) * kerD φ Δ p.2) (μ.prod volume) :=
      Integrable.mul_prod (integrable_const (1:ℝ)) (hφ.kerD_integrable hΔ)
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
    simp only [hH, Function.uncurry, norm_mul, norm_e', mul_one, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hφ.kerD_nonneg hΔ _)]
    exact mul_le_of_le_one_left (hφ.kerD_nonneg hΔ _) (hg.bound _)
  have e1 : fc (smoothG g φ Δ) k = ∫ u, ∫ v, H u v ∂volume ∂μ := by
    simp only [fc, smoothG, intervalIntegral.integral_of_le zero_le_one, hH]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only
    rw [← integral_mul_const]
  rw [e1, integral_integral_swap hint]
  have e2 : ∀ v, ∫ u, H u v ∂μ = (kerD φ Δ v : ℂ) * e (-(k * v)) * fc g k := by
    intro v
    simp only [hH]
    have : ∀ u, g (u - v) * (kerD φ Δ v : ℂ) * e (-(k * u)) =
        (kerD φ Δ v : ℂ) * (g (u - v) * e (-(k * u))) := fun u => by ring
    simp_rw [this]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      shift_integral hg.periodic]
    ring
  simp_rw [e2]
  rw [integral_mul_const, mul_comm]
  rfl

lemma norm_fc_smoothG_le {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {Δ : ℝ} (hΔ : 0 < Δ)
    (k : ℤ) : ‖fc (smoothG g φ Δ) k‖ ≤ ‖fc g k‖ := by
  rw [hφ.fc_smoothG hg hΔ, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hφ.norm_kT_le hΔ k)

end AdmPhi

/-! ## Parseval / Bessel bound for the shifted difference -/

lemma fc_eq_fourierCoeffOn (f : ℝ → ℂ) (k : ℤ) :
    fc f k = fourierCoeffOn (zero_lt_one' ℝ) f k := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, fc, smul_eq_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [fourier_coe_apply, mul_comm]
  congr 1
  simp only [e]
  congr 1
  push_cast
  ring

lemma intervalIntegrable_of_bdd {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ u, ‖f u‖ ≤ C) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

lemma fc_diff {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) (h : ℝ) (k : ℤ) :
    fc (fun u => g (u + h) - g u) k = fc g k * (e (k * h) - 1) := by
  have i1 : IntervalIntegrable (fun u => g (u + h) * e (-(k * u))) volume 0 1 := by
    apply intervalIntegrable_of_bdd (C := 1)
    · exact (hg.meas.comp (measurable_add_const h)).mul
        (continuous_e'.measurable.comp (measurable_const.mul measurable_id).neg)
    · intro u; rw [norm_mul, norm_e', mul_one]; exact hg.bound _
  have i2 : IntervalIntegrable (fun u => g u * e (-(k * u))) volume 0 1 := by
    apply intervalIntegrable_of_bdd (C := 1)
    · exact hg.meas.mul (continuous_e'.measurable.comp (measurable_const.mul measurable_id).neg)
    · intro u; rw [norm_mul, norm_e', mul_one]; exact hg.bound _
  simp only [fc, sub_mul]
  rw [intervalIntegral.integral_sub i1 i2, shift_integral_add hg.periodic]
  simp only [fc]; ring

lemma pointwise_diff_sq {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {h : ℝ} (hh0 : 0 < h)
    (hh : h ≤ 1 / 4) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ‖g (u + h) - g u‖ ^ 2 ≤ 4 * ∑ d ∈ D, ((Set.Icc (d - h) d).indicator (fun _ => (1:ℝ)) u +
      (Set.Icc (d + 1 - h) (d + 1)).indicator (fun _ => (1:ℝ)) u) := by
  have hS0 : 0 ≤ ∑ d ∈ D, ((Set.Icc (d - h) d).indicator (fun _ => (1:ℝ)) u +
      (Set.Icc (d + 1 - h) (d + 1)).indicator (fun _ => (1:ℝ)) u) :=
    Finset.sum_nonneg fun d _ => add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  by_cases hex : ∃ d ∈ D, u ∈ Set.Icc (d - h) d ∨ u ∈ Set.Icc (d + 1 - h) (d + 1)
  · obtain ⟨d, hd, hu'⟩ := hex
    have h1 : 1 ≤ ∑ d ∈ D, ((Set.Icc (d - h) d).indicator (fun _ => (1:ℝ)) u +
        (Set.Icc (d + 1 - h) (d + 1)).indicator (fun _ => (1:ℝ)) u) := by
      have hle := Finset.single_le_sum (f := fun d => ((Set.Icc (d - h) d).indicator
        (fun _ => (1:ℝ)) u + (Set.Icc (d + 1 - h) (d + 1)).indicator (fun _ => (1:ℝ)) u))
        (fun d _ => add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) hd
      refine le_trans ?_ hle
      rcases hu' with h' | h'
      · rw [Set.indicator_of_mem h']
        linarith [Set.indicator_nonneg (fun _ _ => zero_le_one (α := ℝ))
          (s := Set.Icc (d + 1 - h) (d + 1)) u]
      · rw [Set.indicator_of_mem h' (f := fun _ => (1:ℝ))]
        linarith [Set.indicator_nonneg (fun _ _ => zero_le_one (α := ℝ))
          (s := Set.Icc (d - h) d) u]
    have h2 : ‖g (u + h) - g u‖ ≤ 2 := by
      calc ‖g (u + h) - g u‖ ≤ ‖g (u + h)‖ + ‖g u‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hg.bound _) (hg.bound _)
        _ = 2 := by norm_num
    have : ‖g (u + h) - g u‖ ^ 2 ≤ 4 := by
      have := norm_nonneg (g (u + h) - g u); nlinarith
    linarith
  · push Not at hex
    have heq : g u = g (u + h) := by
      apply hg.const u (u + h) (by linarith)
      intro x hx d hd m hxm
      have hdm := hg.mem d hd
      obtain ⟨h1, h2⟩ := hex d hd
      rw [Set.mem_Icc] at hx hu
      rw [Set.mem_Ico] at hdm
      have hm0 : (0:ℝ) ≤ m := by
        have : (-1 : ℝ) < m := by linarith
        have : (-1 : ℤ) < m := by exact_mod_cast this
        exact_mod_cast (show (0:ℤ) ≤ m by omega)
      have hm1 : (m:ℝ) ≤ 1 := by
        have : (m : ℝ) < 2 := by linarith
        have : m < (2:ℤ) := by exact_mod_cast this
        exact_mod_cast (show m ≤ (1:ℤ) by omega)
      have hm : m = 0 ∨ m = 1 := by
        have a : (0:ℤ) ≤ m := by exact_mod_cast hm0
        have b : m ≤ (1:ℤ) := by exact_mod_cast hm1
        omega
      rcases hm with rfl | rfl
      · apply h1; simp only [Int.cast_zero, add_zero] at hxm; rw [Set.mem_Icc]; constructor <;> linarith
      · apply h2; simp only [Int.cast_one] at hxm; rw [Set.mem_Icc]; constructor <;> linarith
    rw [heq, sub_self, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

lemma integral_indicator_Icc (a b : ℝ) :
    ∫ u in (0:ℝ)..1, (Set.Icc a b).indicator (fun _ => (1:ℝ)) u ≤ max (min b 1 - max a 0) 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have : (fun _ : ℝ => (1:ℝ)) = 1 := rfl
  rw [this, integral_indicator_one measurableSet_Icc, Measure.real,
    Measure.restrict_apply measurableSet_Icc]
  have hsub : Set.Icc a b ∩ Set.Ioc 0 1 ⊆ Set.Icc (max a 0) (min b 1) := by
    intro x ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨max_le h1 h3.le, le_min h2 h4⟩
  have := measureReal_mono (μ := volume) hsub (by simp)
  rw [Real.volume_real_Icc] at this
  exact this

lemma pair_le {d h : ℝ} (hd : d ∈ Set.Ico (0:ℝ) 1) (hh0 : 0 < h) (hh : h ≤ 1 / 4) :
    max (min d 1 - max (d - h) 0) 0 + max (min (d + 1) 1 - max (d + 1 - h) 0) 0 ≤ h := by
  obtain ⟨hd0, hd1⟩ := hd
  rw [min_eq_left hd1.le, min_eq_right (by linarith : (1:ℝ) ≤ d + 1),
    max_eq_left (by linarith : (0:ℝ) ≤ d + 1 - h)]
  rcases le_total h d with hdh | hdh
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ d - h), max_eq_right (by linarith : 1 - (d + 1 - h) ≤ 0)]
    rw [max_eq_left (by linarith)]; linarith
  · rw [max_eq_right (by linarith : d - h ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ d - 0),
      max_eq_left (by linarith : (0:ℝ) ≤ 1 - (d + 1 - h))]
    linarith

lemma integral_diff_sq_le {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {h : ℝ} (hh0 : 0 < h)
    (hh : h ≤ 1 / 4) :
    ∫ u in (0:ℝ)..1, ‖g (u + h) - g u‖ ^ 2 ≤ 4 * D.card * h := by
  have hmeasF : Measurable (fun u => g (u + h) - g u) :=
    (hg.meas.comp (measurable_add_const h)).sub hg.meas
  have hint1 : IntervalIntegrable (fun u => ‖g (u + h) - g u‖ ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono' (integrable_const (4:ℝ)) (hmeasF.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    have h2 : ‖g (u + h) - g u‖ ≤ 2 := by
      calc ‖g (u + h) - g u‖ ≤ ‖g (u + h)‖ + ‖g u‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hg.bound _) (hg.bound _)
        _ = 2 := by norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := norm_nonneg (g (u + h) - g u); nlinarith
  have hindI : ∀ a b : ℝ, IntervalIntegrable ((Set.Icc a b).indicator (fun _ => (1:ℝ)))
      volume 0 1 := by
    intro a b
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrable_const (1:ℝ)).indicator measurableSet_Icc
  have hint2 : IntervalIntegrable (fun u => 4 * ∑ d ∈ D, ((Set.Icc (d - h) d).indicator
      (fun _ => (1:ℝ)) u + (Set.Icc (d + 1 - h) (d + 1)).indicator (fun _ => (1:ℝ)) u))
      volume 0 1 := by
    apply IntervalIntegrable.const_mul
    have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := 1) D
      (f := fun d u => (Set.Icc (d - h) d).indicator (fun _ => (1:ℝ)) u +
        (Set.Icc (d + 1 - h) (d + 1)).indicator (fun _ => (1:ℝ)) u)
      (fun d _ => (hindI _ _).add (hindI _ _))
    convert this using 1
    ext u; simp [Finset.sum_apply]
  calc ∫ u in (0:ℝ)..1, ‖g (u + h) - g u‖ ^ 2
      ≤ ∫ u in (0:ℝ)..1, 4 * ∑ d ∈ D, ((Set.Icc (d - h) d).indicator (fun _ => (1:ℝ)) u +
          (Set.Icc (d + 1 - h) (d + 1)).indicator (fun _ => (1:ℝ)) u) :=
        intervalIntegral.integral_mono_on zero_le_one hint1 hint2
          (fun u hu => pointwise_diff_sq hg hh0 hh hu)
    _ = 4 * ∑ d ∈ D, ((∫ u in (0:ℝ)..1, (Set.Icc (d - h) d).indicator (fun _ => (1:ℝ)) u) +
          ∫ u in (0:ℝ)..1, (Set.Icc (d + 1 - h) (d + 1)).indicator (fun _ => (1:ℝ)) u) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
          (fun d _ => (hindI _ _).add (hindI _ _))]
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        exact intervalIntegral.integral_add (hindI _ _) (hindI _ _)
    _ ≤ 4 * ∑ _d ∈ D, h := by
        gcongr with d hd
        exact le_trans (add_le_add (integral_indicator_Icc _ _) (integral_indicator_Icc _ _))
          (pair_le (hg.mem d hd) hh0 hh)
    _ = 4 * D.card * h := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Bessel's inequality for the shifted difference. -/
lemma bessel_diff {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {h : ℝ} (hh0 : 0 < h)
    (hh : h ≤ 1 / 4) (S : Finset ℤ) :
    ∑ k ∈ S, ‖fc g k‖ ^ 2 * ‖e (k * h) - 1‖ ^ 2 ≤ 4 * D.card * h := by
  set F : ℝ → ℂ := fun u => g (u + h) - g u with hF
  have hmeasF : Measurable F := (hg.meas.comp (measurable_add_const h)).sub hg.meas
  have hL2 : MemLp F 2 (volume.restrict (Set.Ioc 0 1)) := by
    refine MemLp.of_bound hmeasF.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun u => ?_)
    calc ‖g (u + h) - g u‖ ≤ ‖g (u + h)‖ + ‖g u‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hg.bound _) (hg.bound _)
      _ = 2 := by norm_num
  have hs := hasSum_sq_fourierCoeffOn (zero_lt_one' ℝ) hL2
  simp only [sub_zero, inv_one, one_smul] at hs
  have h1 : ∀ k, ‖fc g k‖ ^ 2 * ‖e (k * h) - 1‖ ^ 2 = ‖fourierCoeffOn (zero_lt_one' ℝ) F k‖ ^ 2 := by
    intro k
    rw [← fc_eq_fourierCoeffOn, hF, fc_diff hg, norm_mul, mul_pow]
  simp_rw [h1]
  exact le_trans (sum_le_hasSum S (fun _ _ => by positivity) hs) (integral_diff_sq_le hg hh0 hh)

/-! ## Dyadic Fourier blocks -/

/-- The dyadic block `{k ∈ ℤ : R < |k| ≤ 2R}`. -/
def blk (R : ℕ) : Finset ℤ := (Finset.Icc (-(2 * R : ℤ)) (2 * R)).filter (fun k => (R : ℤ) < |k|)

lemma mem_blk {R : ℕ} {k : ℤ} : k ∈ blk R ↔ (R : ℤ) < |k| ∧ |k| ≤ 2 * R := by
  simp only [blk, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, abs_le.mpr ⟨h1, h2⟩⟩
  · rintro ⟨h3, h4⟩; exact ⟨abs_le.mp h4, h3⟩

lemma card_blk_le (R : ℕ) : ((blk R).card : ℝ) ≤ 2 * R := by
  have hsub : blk R ⊆ Finset.Icc (-(2 * R : ℤ)) (-(R + 1)) ∪ Finset.Icc ((R : ℤ) + 1) (2 * R) := by
    intro k hk
    rw [mem_blk] at hk
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    rcases le_total 0 k with h | h
    · rw [abs_of_nonneg h] at hk; right; omega
    · rw [abs_of_nonpos h] at hk; left; omega
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Int.card_Icc, Int.card_Icc] at this
  have e1 : (-((R : ℤ) + 1) + 1 - -(2 * (R : ℤ))).toNat = R := by omega
  have e2 : (2 * (R : ℤ) + 1 - ((R : ℤ) + 1)).toNat = R := by omega
  rw [e1, e2] at this
  have : ((blk R).card : ℝ) ≤ ((R + R : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at this; linarith

lemma norm_e_sub_one_sq (x : ℝ) : ‖e x - 1‖ ^ 2 = 2 - 2 * Real.cos (2 * Real.pi * x) := by
  have he : e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    simp only [e]; congr 1; push_cast; ring
  rw [he, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * x)]

lemma two_le_norm_e_sub_one_sq {R : ℕ} (hR : 1 ≤ R) {k : ℤ} (hk : k ∈ blk R) :
    2 ≤ ‖e (k * (1 / (4 * R))) - 1‖ ^ 2 := by
  rw [norm_e_sub_one_sq]
  rw [mem_blk] at hk
  have hRpos : (0:ℝ) < R := by exact_mod_cast hR
  have h1 : (R : ℝ) < |(k : ℝ)| := by exact_mod_cast hk.1
  have h2 : |(k : ℝ)| ≤ 2 * R := by exact_mod_cast hk.2
  have hc : Real.cos (2 * Real.pi * (k * (1 / (4 * R)))) =
      Real.cos (Real.pi * |(k:ℝ)| / (2 * R)) := by
    rw [← Real.cos_abs (2 * Real.pi * _)]
    congr 1
    rw [show 2 * Real.pi * ((k:ℝ) * (1 / (4 * R))) = (Real.pi / (2 * R)) * k by field_simp; ring,
      abs_mul, abs_of_pos (by positivity : 0 < Real.pi / (2 * R))]
    ring
  rw [hc]
  have : Real.cos (Real.pi * |(k:ℝ)| / (2 * R)) ≤ 0 := by
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    · rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  linarith

lemma norm_fc_le_one {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) (k : ℤ) : ‖fc g k‖ ≤ 1 := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
    (f := fun u => g u * e (-(k * u))) (fun u _ => by rw [norm_mul, norm_e', mul_one]; exact hg.bound u)
  simpa [fc] using this

/-- `∑_{R<|k|≤2R} |ĝ(k)|² ≤ |D|/(2R)`. -/
lemma blk_sq_le {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {R : ℕ} (hR : 1 ≤ R) :
    ∑ k ∈ blk R, ‖fc g k‖ ^ 2 ≤ D.card / (2 * R) := by
  have hRpos : (0:ℝ) < R := by exact_mod_cast hR
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hb := bessel_diff hg (h := 1 / (4 * R)) (by positivity)
    (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) (blk R)
  have : 2 * ∑ k ∈ blk R, ‖fc g k‖ ^ 2 ≤ ∑ k ∈ blk R, ‖fc g k‖ ^ 2 * ‖e (k * (1 / (4 * R))) - 1‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have := two_le_norm_e_sub_one_sq hR hk
    nlinarith [sq_nonneg ‖fc g k‖]
  rw [le_div_iff₀ (by positivity)]
  have h4 : 4 * (D.card : ℝ) * (1 / (4 * R)) = D.card / R := by field_simp
  rw [h4] at hb
  have := this.trans hb
  rw [le_div_iff₀ hRpos] at this
  linarith

namespace AdmPhi
variable {φ : ℝ → ℝ} (hφ : AdmPhi φ)
include hφ

lemma norm_fc_smoothG_le_one {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {Δ : ℝ} (hΔ : 0 < Δ)
    (k : ℤ) : ‖fc (smoothG g φ Δ) k‖ ≤ 1 :=
  (hφ.norm_fc_smoothG_le hg hΔ k).trans (norm_fc_le_one hg k)

lemma blk_sq_smooth {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {Δ : ℝ} (hΔ : 0 < Δ)
    {R : ℕ} (hR : 1 ≤ R) :
    ∑ k ∈ blk R, ‖fc (smoothG g φ Δ) k‖ ^ 2 ≤ D.card / (2 * R) := by
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (blk_sq_le hg hR)
  exact pow_le_pow_left₀ (norm_nonneg _) (hφ.norm_fc_smoothG_le hg hΔ k) 2

lemma blk_l1_smooth {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {Δ : ℝ} (hΔ : 0 < Δ)
    {R : ℕ} (hR : 1 ≤ R) :
    ∑ k ∈ blk R, ‖fc (smoothG g φ Δ) k‖ ≤ Real.sqrt D.card := by
  have hRpos : (0:ℝ) < R := by exact_mod_cast hR
  apply Real.le_sqrt_of_sq_le
  calc (∑ k ∈ blk R, ‖fc (smoothG g φ Δ) k‖) ^ 2
      ≤ (blk R).card * ∑ k ∈ blk R, ‖fc (smoothG g φ Δ) k‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (2 * R) * (D.card / (2 * R)) := by
        apply mul_le_mul (card_blk_le R) (hφ.blk_sq_smooth hg hΔ hR)
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = D.card := by field_simp

/-- `∑_{|k| ≤ 2^m} |ĝ_Δ(k)| ≤ 3 + m √|D|`. -/
lemma sum_pow_two_le {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {Δ : ℝ} (hΔ : 0 < Δ)
    (m : ℕ) : ∑ k ∈ Finset.Icc (-(2 ^ m : ℤ)) (2 ^ m), ‖fc (smoothG g φ Δ) k‖
      ≤ 3 + m * Real.sqrt D.card := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero]
    have : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    linarith [hφ.norm_fc_smoothG_le_one hg hΔ (-1), hφ.norm_fc_smoothG_le_one hg hΔ 0,
      hφ.norm_fc_smoothG_le_one hg hΔ 1]
  | succ m ih =>
    have hsplit : Finset.Icc (-(2 ^ (m + 1) : ℤ)) (2 ^ (m + 1)) =
        Finset.Icc (-(2 ^ m : ℤ)) (2 ^ m) ∪ blk (2 ^ m) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_Icc, mem_blk]
      push_cast
      rw [pow_succ]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hk : |k| ≤ 2 ^ m
        · left; exact abs_le.mp hk
        · right; push Not at hk; exact ⟨hk, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have : (0:ℤ) ≤ 2 ^ m := by positivity
          constructor <;> linarith
        · have := abs_le.mp h2; constructor <;> linarith [this.1, this.2]
    have hdisj : Disjoint (Finset.Icc (-(2 ^ m : ℤ)) (2 ^ m)) (blk (2 ^ m)) := by
      rw [Finset.disjoint_left]
      intro k hk hk'
      rw [mem_blk] at hk'
      rw [Finset.mem_Icc] at hk
      push_cast at hk'
      have := abs_le.mpr hk
      linarith [hk'.1]
    rw [hsplit, Finset.sum_union hdisj]
    have hb := hφ.blk_l1_smooth hg hΔ (R := 2 ^ m) Nat.one_le_two_pow
    push_cast
    linarith

end AdmPhi

/-! ## Decay, tail and the full sum -/

namespace AdmPhi
variable {φ : ℝ → ℝ} (hφ : AdmPhi φ)
include hφ

/-- `|ĝ_Δ(k)| ≪_A (|k| Δ)^{-A}` (for every `k ≠ 0`; the constant depends only on `φ, A`). -/
lemma decay_smooth (A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (g : ℝ → ℂ) (D : Finset ℝ), PwConst g D →
    ∀ Δ : ℝ, 0 < Δ → ∀ k : ℤ, k ≠ 0 → ‖fc (smoothG g φ Δ) k‖ ≤ C / (|(k:ℝ)| * Δ) ^ A := by
  obtain ⟨C, hC, hdec⟩ := hφ.fourier_decay A
  refine ⟨C, hC, fun g D hg Δ hΔ k hk => ?_⟩
  rw [hφ.fc_smoothG hg hΔ, norm_mul]
  have hk' : (k:ℝ) * Δ ≠ 0 := mul_ne_zero (by exact_mod_cast hk) hΔ.ne'
  have := hdec _ hk'
  rw [abs_mul, abs_of_pos hΔ] at this
  rw [← kT_eq hΔ] at this
  calc ‖fc g k‖ * ‖kT φ Δ k‖ ≤ 1 * ‖kT φ Δ k‖ :=
        mul_le_mul_of_nonneg_right (norm_fc_le_one hg k) (norm_nonneg _)
    _ ≤ C / (|(k:ℝ)| * Δ) ^ A := by rw [one_mul]; exact this

/-- `∑_{|k| > N³} |ĝ_Δ(k)| ≪ N^{-7}` (`Δ = N^{-2}`), over any finite set of such `k`. -/
lemma tail_smooth : ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 2 ≤ N → ∀ (g : ℝ → ℂ) (D : Finset ℝ), PwConst g D →
    ∀ S : Finset ℤ, (∀ k ∈ S, N ^ 3 < |(k:ℝ)|) →
      ∑ k ∈ S, ‖fc (smoothG g φ (N ^ 2)⁻¹) k‖ ≤ C * (N ^ 7)⁻¹ := by
  obtain ⟨C, hC, hdec⟩ := hφ.decay_smooth 13
  set Z : ℝ := ∑' k : ℤ, 1 / (k:ℝ) ^ 2 with hZ
  have hsum : Summable (fun k : ℤ => 1 / (k:ℝ) ^ 2) := Real.summable_one_div_int_pow.mpr (by norm_num)
  have hZ0 : 0 ≤ Z := tsum_nonneg fun k => by positivity
  refine ⟨C * (Z + 1), by positivity, fun N hN g D hg S hS => ?_⟩
  have hN0 : 0 < N := by linarith
  have hΔ : 0 < (N ^ 2)⁻¹ := by positivity
  have hterm : ∀ k ∈ S, ‖fc (smoothG g φ (N ^ 2)⁻¹) k‖ ≤ C * (N ^ 7)⁻¹ * (1 / (k:ℝ) ^ 2) := by
    intro k hk
    have hkN := hS k hk
    have hk0 : k ≠ 0 := by
      rintro rfl; simp at hkN; linarith [pow_pos hN0 3]
    have hkpos : 0 < |(k:ℝ)| := by positivity
    refine (hdec g D hg _ hΔ k hk0).trans ?_
    have h11 : (N ^ 3) ^ 11 ≤ |(k:ℝ)| ^ 11 := pow_le_pow_left₀ (by positivity) hkN.le 11
    rw [div_le_iff₀ (by positivity)]
    rw [show (1:ℝ) / (k:ℝ) ^ 2 = 1 / |(k:ℝ)| ^ 2 by rw [sq_abs]]
    have e1 : C * (N ^ 7)⁻¹ * (1 / |(k:ℝ)| ^ 2) * (|(k:ℝ)| * (N ^ 2)⁻¹) ^ 13 =
        C * (|(k:ℝ)| ^ 11 / (N ^ 3) ^ 11) := by
      field_simp
    rw [e1]
    have : 1 ≤ |(k:ℝ)| ^ 11 / (N ^ 3) ^ 11 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith
  calc ∑ k ∈ S, ‖fc (smoothG g φ (N ^ 2)⁻¹) k‖
      ≤ ∑ k ∈ S, C * (N ^ 7)⁻¹ * (1 / (k:ℝ) ^ 2) := Finset.sum_le_sum hterm
    _ = C * (N ^ 7)⁻¹ * ∑ k ∈ S, 1 / (k:ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ C * (N ^ 7)⁻¹ * Z := by
        gcongr
        exact hsum.sum_le_tsum S (fun k _ => by positivity)
    _ ≤ C * (Z + 1) * (N ^ 7)⁻¹ := by
        have : 0 ≤ C * (N ^ 7)⁻¹ := by positivity
        nlinarith

/-- `∑_{|k| ≤ N³} |ĝ_Δ(k)| ≪ J^{1/2} log N` (`Δ = N^{-2}`, `N ≥ 2`, `|D| ≤ J`, `J ≥ 1`). -/
lemma head_smooth : ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 2 ≤ N → ∀ J : ℕ, 1 ≤ J →
    ∀ (g : ℝ → ℂ) (D : Finset ℝ), PwConst g D → D.card ≤ J →
      ∑ k ∈ Finset.Icc (-⌊N ^ 3⌋) ⌊N ^ 3⌋, ‖fc (smoothG g φ (N ^ 2)⁻¹) k‖
        ≤ C * Real.sqrt J * Real.log N := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨7 / Real.log 2, by positivity, fun N hN J hJ g D hg hDJ => ?_⟩
  have hN0 : 0 < N := by linarith
  have hΔ : 0 < (N ^ 2)⁻¹ := by positivity
  set m : ℕ := ⌈3 * Real.logb 2 N⌉₊ with hm
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
  have h2m : N ^ 3 ≤ (2:ℝ) ^ m := by
    have h1 : (2:ℝ) ^ (3 * Real.logb 2 N) = N ^ 3 := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hN0]
      norm_cast
    rw [← h1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have hsub : Finset.Icc (-⌊N ^ 3⌋) ⌊N ^ 3⌋ ⊆ Finset.Icc (-(2 ^ m : ℤ)) (2 ^ m) := by
    have hfl : ⌊N ^ 3⌋ ≤ (2 ^ m : ℤ) := by
      have : (⌊N ^ 3⌋ : ℝ) ≤ ((2 ^ m : ℤ) : ℝ) := by
        push_cast; exact (Int.floor_le _).trans h2m
      exact_mod_cast this
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    constructor <;> omega
  have hS := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => norm_nonneg
    (fc (smoothG g φ (N ^ 2)⁻¹) k))
  have hP := hφ.sum_pow_two_le hg hΔ m
  have hsqD : Real.sqrt D.card ≤ Real.sqrt J := Real.sqrt_le_sqrt (by exact_mod_cast hDJ)
  have hsqJ : 1 ≤ Real.sqrt J := by
    rw [Real.one_le_sqrt]; exact_mod_cast hJ
  have hmle : (m : ℝ) ≤ 3 * Real.log N / Real.log 2 + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 3 * Real.logb 2 N by
      have : 0 ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num) (by linarith); linarith)
    rw [← hm, Real.logb] at this
    linarith [show 3 * (Real.log N / Real.log 2) = 3 * Real.log N / Real.log 2 by ring]
  have hr : 1 ≤ Real.log N / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
  have key : 3 + (m : ℝ) * Real.sqrt D.card ≤ 7 / Real.log 2 * Real.sqrt J * Real.log N := by
    have e : 7 / Real.log 2 * Real.sqrt J * Real.log N = 7 * (Real.log N / Real.log 2) * Real.sqrt J := by
      ring
    rw [e]
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have h3 : 3 * Real.log N / Real.log 2 = 3 * (Real.log N / Real.log 2) := by ring
    rw [h3] at hmle
    have : (m : ℝ) * Real.sqrt D.card ≤ (3 * (Real.log N / Real.log 2) + 1) * Real.sqrt J :=
      mul_le_mul hmle hsqD (Real.sqrt_nonneg _) (by positivity)
    nlinarith
  linarith

end AdmPhi

/-! ## The exceptional set `E_Δ` -/

/-- `E_Δ = {u ∈ [0,1) : dist(u, D + ℤ) ≤ Δ}` (only the shifts `m ∈ {-1,0,1}` can occur). -/
def exSet (D : Finset ℝ) (Δ : ℝ) : Set ℝ :=
  {u | u ∈ Set.Ico (0:ℝ) 1 ∧ ∃ d ∈ D, ∃ m : ℤ, -1 ≤ m ∧ m ≤ 1 ∧ |u - (d + m)| ≤ Δ}

lemma far_of_fract_not_mem {D : Finset ℝ} (hD : ∀ d ∈ D, d ∈ Set.Ico (0:ℝ) 1) {Δ : ℝ}
    (hΔ : Δ ≤ 1 / 4) {u : ℝ} (hu : Int.fract u ∉ exSet D Δ) :
    ∀ d ∈ D, ∀ m : ℤ, Δ < |u - (d + m)| := by
  intro d hd m
  have hf0 := Int.fract_nonneg u
  have hf1 := Int.fract_lt_one u
  have hdm := hD d hd
  rw [Set.mem_Ico] at hdm
  have hu' : u = Int.fract u + ⌊u⌋ := (Int.fract_add_floor u).symm
  set m' : ℤ := m - ⌊u⌋ with hm'
  have heq : u - (d + m) = Int.fract u - (d + m') := by
    rw [hm']; push_cast; linarith
  rw [heq]
  by_cases hrange : -1 ≤ m' ∧ m' ≤ 1
  · by_contra hcon
    push Not at hcon
    exact hu ⟨⟨hf0, hf1⟩, d, hd, m', hrange.1, hrange.2, hcon⟩
  · rw [not_and_or] at hrange
    rcases hrange with h | h
    · have : m' ≤ -2 := by omega
      have : (m' : ℝ) ≤ -2 := by exact_mod_cast this
      rw [abs_of_pos (by linarith)]; linarith
    · have : 2 ≤ m' := by omega
      have : (2:ℝ) ≤ m' := by exact_mod_cast this
      rw [abs_of_neg (by linarith)]; linarith

namespace AdmPhi
variable {φ : ℝ → ℝ} (hφ : AdmPhi φ)
include hφ

/-- (1): `g_Δ(u) = g(u)` whenever `{u} ∉ E_Δ`. -/
lemma smoothG_eq_of_not_mem {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {Δ : ℝ} (hΔ : 0 < Δ)
    (hΔ4 : Δ ≤ 1 / 4) {u : ℝ} (hu : Int.fract u ∉ exSet D Δ) : smoothG g φ Δ u = g u := by
  have hfar := far_of_fract_not_mem hg.mem hΔ4 hu
  have hloc : ∀ v ∈ Set.Icc (-Δ) Δ, g (u - v) = g u := by
    intro v hv
    rw [Set.mem_Icc] at hv
    rcases le_total 0 v with h0 | h0
    · apply hg.const (u - v) u (by linarith)
      intro x hx d hd m hxm
      have := hfar d hd m
      rw [← hxm] at this
      have hx' := hx
      rw [Set.mem_Icc] at hx'
      exact (abs_le.mpr ⟨by linarith [hx'.1, hx'.2], by linarith [hx'.1, hx'.2]⟩).not_gt this
    · symm
      apply hg.const u (u - v) (by linarith)
      intro x hx d hd m hxm
      have := hfar d hd m
      rw [← hxm] at this
      have hx' := hx
      rw [Set.mem_Icc] at hx'
      exact (abs_le.mpr ⟨by linarith [hx'.1, hx'.2], by linarith [hx'.1, hx'.2]⟩).not_gt this
  have hpt : ∀ v, g (u - v) * (kerD φ Δ v : ℂ) = g u * (kerD φ Δ v : ℂ) := by
    intro v
    by_cases hk : kerD φ Δ v = 0
    · simp [hk]
    · rw [hloc v (hφ.kerD_zero hΔ hk)]
  simp only [smoothG]
  simp_rw [hpt]
  rw [integral_const_mul, integral_complex_ofReal, hφ.kerD_integral hΔ]
  simp

end AdmPhi

lemma vol_Icc_inter (a b : ℝ) :
    volume (Set.Icc a b ∩ Set.Ico 0 1) ≤ ENNReal.ofReal (max (min b 1 - max a 0) 0) := by
  have hsub : Set.Icc a b ∩ Set.Ico 0 1 ⊆ Set.Icc (max a 0) (min b 1) := by
    intro x ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨max_le h1 h3, le_min h2 h4.le⟩
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  exact le_max_left _ _

lemma triple_le {d Δ : ℝ} (hd : d ∈ Set.Ico (0:ℝ) 1) (hΔ0 : 0 < Δ) (hΔ : Δ ≤ 1 / 4) :
    max (min (d + (-1:ℤ) + Δ) 1 - max (d + (-1:ℤ) - Δ) 0) 0 +
    max (min (d + (0:ℤ) + Δ) 1 - max (d + (0:ℤ) - Δ) 0) 0 +
    max (min (d + (1:ℤ) + Δ) 1 - max (d + (1:ℤ) - Δ) 0) 0 ≤ 2 * Δ := by
  obtain ⟨hd0, hd1⟩ := hd
  push_cast
  simp only [max_def, min_def]
  split_ifs <;> linarith

lemma vol_exSet_le {D : Finset ℝ} (hD : ∀ d ∈ D, d ∈ Set.Ico (0:ℝ) 1) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ 1 / 4) : volume (exSet D Δ) ≤ ENNReal.ofReal (2 * D.card * Δ) := by
  have hsub : exSet D Δ ⊆ ⋃ d ∈ D, ⋃ m ∈ ({-1, 0, 1} : Finset ℤ),
      (Set.Icc (d + m - Δ) (d + m + Δ) ∩ Set.Ico 0 1) := by
    rintro u ⟨hu, d, hd, m, hm1, hm2, hum⟩
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
    refine ⟨d, hd, m, ?_, ⟨?_, ?_⟩, hu⟩
    · have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    · linarith [(abs_le.mp hum).1]
    · linarith [(abs_le.mp hum).2]
  refine (measure_mono hsub).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hper : ∀ d ∈ D, volume (⋃ m ∈ ({-1, 0, 1} : Finset ℤ),
      (Set.Icc (d + m - Δ) (d + m + Δ) ∩ Set.Ico 0 1)) ≤ ENNReal.ofReal (2 * Δ) := by
    intro d hd
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    refine le_trans (add_le_add (vol_Icc_inter _ _) (add_le_add (vol_Icc_inter _ _)
      (vol_Icc_inter _ _))) ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have := triple_le (hD d hd) hΔ0 hΔ
    linarith
  refine (Finset.sum_le_sum hper).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith

/-! ## Integers `n ∈ [b^{r-1}, b^r)` with `{log_b n} ∈ E_Δ` -/

lemma piece_card_le {b r : ℕ} (hb : 2 ≤ b) {N : ℝ} (hN : 2 ≤ N) (hr : (b:ℝ) ^ r ≤ b * N)
    (c : ℝ) :
    (((Finset.Ico (b ^ (r - 1)) (b ^ r)).filter (fun n : ℕ =>
        (b:ℝ) ^ (c - (N ^ 2)⁻¹) ≤ n ∧ (n:ℝ) ≤ (b:ℝ) ^ (c + (N ^ 2)⁻¹))).card : ℝ) ≤ b ^ 2 + 1 := by
  set Δ : ℝ := (N ^ 2)⁻¹ with hΔ
  have hN0 : 0 < N := by linarith
  have hΔ0 : 0 < Δ := by positivity
  have hb1 : (1:ℝ) < b := by exact_mod_cast hb
  have hb0 : (0:ℝ) < b := by linarith
  have hΔle : 2 * Δ ≤ 1 := by
    rw [hΔ]; rw [mul_inv_le_iff₀ (by positivity)]; nlinarith
  set x : ℝ := (b:ℝ) ^ (c - Δ) with hx
  set y : ℝ := min ((b:ℝ) ^ (c + Δ)) ((b:ℝ) ^ r) with hy
  have hsub : (Finset.Ico (b ^ (r - 1)) (b ^ r)).filter (fun n : ℕ =>
        (b:ℝ) ^ (c - Δ) ≤ n ∧ (n:ℝ) ≤ (b:ℝ) ^ (c + Δ)) ⊆ Finset.Icc ⌈x⌉₊ ⌊y⌋₊ := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.ceil_le.mpr hn.2.1
    · apply Nat.le_floor
      apply le_min hn.2.2
      have : n ≤ b ^ r := hn.1.2.le
      exact_mod_cast this
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) ?_
  rw [Nat.card_Icc]
  have hy0 : 0 ≤ y := le_min (by positivity) (by positivity)
  have key : y ≤ x + b ^ 2 := by
    by_cases hxr : (b:ℝ) ^ r ≤ x
    · have : y ≤ (b:ℝ) ^ r := min_le_right _ _
      nlinarith [sq_nonneg (b:ℝ)]
    · push Not at hxr
      have h1 : y ≤ (b:ℝ) ^ (c + Δ) := min_le_left _ _
      have h2 : (b:ℝ) ^ (c + Δ) = x * (b:ℝ) ^ (2 * Δ) := by
        rw [hx, ← Real.rpow_add hb0]; ring_nf
      have h3 : (b:ℝ) ^ (2 * Δ) ≤ 1 + 2 * Δ * (b - 1) := by
        have := rpow_one_add_le_one_add_mul_self (s := (b:ℝ) - 1) (by linarith)
          (p := 2 * Δ) (by positivity) hΔle
        simpa using this
      have hx0 : 0 ≤ x := by positivity
      have h4 : y - x ≤ x * (2 * Δ * (b - 1)) := by nlinarith
      have h5 : x * (2 * Δ * (b - 1)) ≤ (b * N) * (2 * Δ * b) := by
        apply mul_le_mul (hxr.le.trans hr) (by nlinarith) (by positivity) (by positivity)
      have h6 : (b * N) * (2 * Δ * b) = 2 * b ^ 2 / N := by
        rw [hΔ]; field_simp
      have h7 : 2 * (b:ℝ) ^ 2 / N ≤ b ^ 2 := by
        rw [div_le_iff₀ hN0]; nlinarith [sq_nonneg (b:ℝ)]
      linarith
  have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have hcl : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have : ⌊y⌋₊ ≤ ⌈x⌉₊ + b ^ 2 := by
    have : (⌊y⌋₊ : ℝ) ≤ (⌈x⌉₊ : ℝ) + (b:ℝ) ^ 2 := by linarith
    exact_mod_cast this
  have : ⌊y⌋₊ + 1 - ⌈x⌉₊ ≤ b ^ 2 + 1 := by omega
  exact_mod_cast this

lemma fract_logb {b r n : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r) (hn : n ∈ Finset.Ico (b ^ (r - 1)) (b ^ r)) :
    Int.fract (Real.logb b n) = Real.logb b n - (r - 1 : ℕ) := by
  rw [Finset.mem_Ico] at hn
  have hb1 : (1:ℝ) < b := by exact_mod_cast hb
  have hn0 : (0:ℝ) < n := by
    have : 0 < b ^ (r - 1) := Nat.pow_pos (by omega)
    exact_mod_cast (lt_of_lt_of_le this hn.1)
  have hlo : ((r - 1 : ℕ) : ℝ) ≤ Real.logb b n := by
    rw [Real.le_logb_iff_rpow_le hb1 hn0, Real.rpow_natCast]
    exact_mod_cast hn.1
  have hhi : Real.logb b n < ((r - 1 : ℕ) : ℝ) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow hb1 hn0]
    have : ((r - 1 : ℕ) : ℝ) + 1 = ((r : ℕ) : ℝ) := by
      rw [Nat.cast_sub hr]; ring
    rw [this, Real.rpow_natCast]
    exact_mod_cast hn.2
  have hfl : ⌊Real.logb b n⌋ = ((r - 1 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; exact ⟨hlo, hhi⟩
  rw [Int.fract, hfl]; push_cast; ring

open Classical in
/-- At most `3(b²+1)|D|` integers `n ∈ [b^{r-1}, b^r)` (`b^r ≤ bN`) have `{log_b n} ∈ E_Δ`. -/
lemma count_exSet {b r : ℕ} (hb : 2 ≤ b) (hr1 : 1 ≤ r) {N : ℝ} (hN : 2 ≤ N)
    (hr : (b:ℝ) ^ r ≤ b * N) (D : Finset ℝ) :
    (((Finset.Ico (b ^ (r - 1)) (b ^ r)).filter (fun n : ℕ =>
        Int.fract (Real.logb b n) ∈ exSet D (N ^ 2)⁻¹)).card : ℝ) ≤ 3 * (b ^ 2 + 1) * D.card := by
  set Δ : ℝ := (N ^ 2)⁻¹ with hΔ
  set P : Finset (ℝ × ℤ) := D ×ˢ ({-1, 0, 1} : Finset ℤ) with hP
  set cc : ℝ × ℤ → ℝ := fun p => ((r - 1 : ℕ) : ℝ) + p.1 + p.2 with hcc
  have hb1 : (1:ℝ) < b := by exact_mod_cast hb
  have hb0 : (0:ℝ) < b := by linarith
  have hsub : (Finset.Ico (b ^ (r - 1)) (b ^ r)).filter (fun n : ℕ =>
        Int.fract (Real.logb b n) ∈ exSet D Δ) ⊆
      P.biUnion (fun p => (Finset.Ico (b ^ (r - 1)) (b ^ r)).filter (fun n : ℕ =>
        (b:ℝ) ^ (cc p - Δ) ≤ n ∧ (n:ℝ) ≤ (b:ℝ) ^ (cc p + Δ))) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    have h2 := hn.2
    simp only [exSet, Set.mem_ofPred_eq] at h2
    obtain ⟨_, d, hd, m, hm1, hm2, hdist⟩ := h2
    have hn0 : (0:ℝ) < n := by
      have := (Finset.mem_Ico.mp hn.1).1
      have : 0 < b ^ (r - 1) := Nat.pow_pos (by omega)
      exact_mod_cast (lt_of_lt_of_le this (Finset.mem_Ico.mp hn.1).1)
    rw [fract_logb hb hr1 hn.1] at hdist
    rw [Finset.mem_biUnion]
    refine ⟨(d, m), ?_, ?_⟩
    · rw [hP, Finset.mem_product]
      refine ⟨hd, ?_⟩
      have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    · rw [Finset.mem_filter]
      refine ⟨hn.1, ?_, ?_⟩
      · rw [← Real.rpow_logb hb0 hb1.ne' hn0]
        apply Real.rpow_le_rpow_of_exponent_le hb1.le
        simp only [hcc]; linarith [(abs_le.mp hdist).1]
      · rw [← Real.rpow_logb hb0 hb1.ne' hn0]
        apply Real.rpow_le_rpow_of_exponent_le hb1.le
        simp only [hcc]; linarith [(abs_le.mp hdist).2]
  have hcard := Finset.card_le_card hsub
  refine le_trans (Nat.cast_le.mpr (hcard.trans Finset.card_biUnion_le)) ?_
  push_cast
  refine le_trans (Finset.sum_le_sum fun p _ => piece_card_le hb hN hr (cc p)) ?_
  rw [Finset.sum_const, nsmul_eq_mul, hP, Finset.card_product]
  have : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
  rw [this]; push_cast; ring_nf; rfl

/-! ## The lemma -/

open Classical in
/-- **Paper 1 v4.3, `lem:shell-clean`** (Appendix B, "Smooth dyadic-shell `L²` and `L¹` bound").

Paper: *Let `g : ℝ/ℤ → ℂ` be piecewise constant with `|g| ≤ 1` and at most `J ≥ 1` jump
discontinuities. Fix a nonnegative `φ ∈ C_c^∞([-1,1])` with `∫_{-1}^1 φ = 1`, and set
`Δ := N^{-2}`, `K_Δ(v) := Δ^{-1} φ(v/Δ)`, and `g_Δ := g * K_Δ` on `ℝ/ℤ`. Then: (1) `g_Δ(u) = g(u)`
outside a set `E_Δ ⊂ [0,1)` of measure `≤ 2JN^{-2}`, containing at most `O_b(J)` integers
`n ∈ [b^{r-1}, b^r)` (`b^r ≤ bN`) via `{log_b n} ∈ E_Δ`; (2) for every dyadic `R ≥ 1`,
`∑_{R<|k|≤2R} |ĝ_Δ(k)|² ≤ J/(2R)` and `∑_{R<|k|≤2R} |ĝ_Δ(k)| ≤ J^{1/2}`; moreover,
`|ĝ_Δ(k)| ≤ 1` for `|k| ≤ 1`, `|ĝ_Δ(k)| ≪_A (|k|Δ)^{-A}` for `|k| > N³`,
`∑_{|k|>N³} |ĝ_Δ(k)| ≪ N^{-7}`, and `∑_{|k|≤N³} |ĝ_Δ(k)| ≪ J^{1/2} log N`.*

Encoding: `g : ℝ → ℂ` is `1`-periodic with jump set `D ⊂ [0,1)`, `|D| ≤ J` (`PwConst g D`,
which also records measurability of `g`); `φ` is `AdmPhi`; `N ≥ 2` is real; `g_Δ = smoothG g φ Δ`
(convolution over `ℝ`, which is the circle convolution since `supp K_Δ ⊂ [-Δ,Δ]`); `ĝ(k) = fc g k
= ∫_0^1 g(u) e(-ku) du`; `E_Δ = exSet D Δ`. The implied constants depend only on `b`, `φ`
(and on `A` for the decay bound). "Dyadic `R`" is relaxed to every integer `R ≥ 1`; the decay
bound is stated for `|k| > N³` as in the paper (`decay_smooth` gives it for all `k ≠ 0`); the tail
`∑_{|k|>N³}` is stated for every finite set of such `k` (equivalently: absolutely summable with
that bound). -/
theorem shell_clean (b : ℕ) (hb : 2 ≤ b) (φ : ℝ → ℝ) (hφ : AdmPhi φ) :
    ∃ C : ℝ, 0 < C ∧
    (∀ A : ℕ, ∃ CA : ℝ, 0 < CA ∧ ∀ N : ℝ, 2 ≤ N → ∀ (g : ℝ → ℂ) (D : Finset ℝ), PwConst g D →
      ∀ k : ℤ, N ^ 3 < |(k:ℝ)| →
        ‖fc (smoothG g φ (N ^ 2)⁻¹) k‖ ≤ CA / (|(k:ℝ)| * (N ^ 2)⁻¹) ^ A) ∧
    ∀ N : ℝ, 2 ≤ N → ∀ J : ℕ, 1 ≤ J → ∀ (g : ℝ → ℂ) (D : Finset ℝ), PwConst g D → D.card ≤ J →
      -- (1)
      exSet D (N ^ 2)⁻¹ ⊆ Set.Ico 0 1 ∧
      (∀ u : ℝ, Int.fract u ∉ exSet D (N ^ 2)⁻¹ → smoothG g φ (N ^ 2)⁻¹ u = g u) ∧
      volume (exSet D (N ^ 2)⁻¹) ≤ ENNReal.ofReal (2 * J * (N ^ 2)⁻¹) ∧
      (∀ r : ℕ, 1 ≤ r → (b:ℝ) ^ r ≤ b * N →
        (((Finset.Ico (b ^ (r - 1)) (b ^ r)).filter (fun n : ℕ =>
          Int.fract (Real.logb b n) ∈ exSet D (N ^ 2)⁻¹)).card : ℝ) ≤ C * J) ∧
      -- (2)
      (∀ R : ℕ, 1 ≤ R →
        ∑ k ∈ blk R, ‖fc (smoothG g φ (N ^ 2)⁻¹) k‖ ^ 2 ≤ J / (2 * R) ∧
        ∑ k ∈ blk R, ‖fc (smoothG g φ (N ^ 2)⁻¹) k‖ ≤ Real.sqrt J) ∧
      (∀ k : ℤ, |k| ≤ 1 → ‖fc (smoothG g φ (N ^ 2)⁻¹) k‖ ≤ 1) ∧
      (∀ S : Finset ℤ, (∀ k ∈ S, N ^ 3 < |(k:ℝ)|) →
        ∑ k ∈ S, ‖fc (smoothG g φ (N ^ 2)⁻¹) k‖ ≤ C * (N ^ 7)⁻¹) ∧
      ∑ k ∈ Finset.Icc (-⌊N ^ 3⌋) ⌊N ^ 3⌋, ‖fc (smoothG g φ (N ^ 2)⁻¹) k‖
        ≤ C * Real.sqrt J * Real.log N := by
  obtain ⟨Ct, hCt, htail⟩ := hφ.tail_smooth
  obtain ⟨Ch, hCh, hhead⟩ := hφ.head_smooth
  set Cc : ℝ := 3 * ((b:ℝ) ^ 2 + 1) with hCc
  refine ⟨max Cc (max Ct Ch), lt_max_of_lt_left (by positivity), ?_, ?_⟩
  · intro A
    obtain ⟨CA, hCA, hdec⟩ := hφ.decay_smooth A
    refine ⟨CA, hCA, fun N hN g D hg k hk => ?_⟩
    have hN0 : 0 < N := by linarith
    have hk0 : k ≠ 0 := by
      rintro rfl; simp at hk; linarith [pow_pos hN0 3]
    exact hdec g D hg _ (by positivity) k hk0
  intro N hN J hJ g D hg hDJ
  have hN0 : 0 < N := by linarith
  have hΔ0 : 0 < (N ^ 2)⁻¹ := by positivity
  have hΔ4 : (N ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hDJr : (D.card : ℝ) ≤ J := by exact_mod_cast hDJ
  have hJ0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
  have hCmax : Cc ≤ max Cc (max Ct Ch) := le_max_left _ _
  have hCtmax : Ct ≤ max Cc (max Ct Ch) := (le_max_left _ _).trans (le_max_right _ _)
  have hChmax : Ch ≤ max Cc (max Ct Ch) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨fun u hu => hu.1, fun u hu => hφ.smoothG_eq_of_not_mem hg hΔ0 hΔ4 hu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (vol_exSet_le hg.mem hΔ0 hΔ4).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  · intro r hr1 hr
    refine (count_exSet hb hr1 hN hr D).trans ?_
    calc 3 * ((b:ℝ) ^ 2 + 1) * D.card ≤ Cc * J := by
          rw [hCc]; exact mul_le_mul_of_nonneg_left hDJr (by positivity)
      _ ≤ max Cc (max Ct Ch) * J := mul_le_mul_of_nonneg_right hCmax hJ0
  · intro R hR
    have hRpos : (0:ℝ) < R := by exact_mod_cast hR
    refine ⟨(hφ.blk_sq_smooth hg hΔ0 hR).trans ?_, (hφ.blk_l1_smooth hg hΔ0 hR).trans ?_⟩
    · gcongr
    · exact Real.sqrt_le_sqrt hDJr
  · intro k _; exact hφ.norm_fc_smoothG_le_one hg hΔ0 k
  · intro S hS
    refine (htail N hN g D hg S hS).trans ?_
    exact mul_le_mul_of_nonneg_right hCtmax (by positivity)
  · refine (hhead N hN J hJ g D hg hDJ).trans ?_
    have hl : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
    have := mul_le_mul_of_nonneg_right hChmax (mul_nonneg (Real.sqrt_nonneg (J:ℝ)) hl)
    linarith [show Ch * Real.sqrt J * Real.log N = Ch * (Real.sqrt J * Real.log N) by ring,
      show max Cc (max Ct Ch) * Real.sqrt J * Real.log N =
        max Cc (max Ct Ch) * (Real.sqrt J * Real.log N) by ring]

/-- Satisfiability of the hypotheses: a normalized `C_c^∞([-1,1])` bump exists. -/
theorem admPhi_exists : ∃ φ : ℝ → ℝ, AdmPhi φ := by
  set f : ContDiffBump (0:ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  refine ⟨f.normed volume, ⟨?_, fun x => f.nonneg_normed x, fun x hx => ?_, f.integral_normed⟩⟩
  · exact f.contDiff_normed
  · have : x ∈ Function.support (f.normed volume) := hx
    rw [f.support_normed_eq] at this
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at this
    rw [Set.mem_Icc]; constructor <;> linarith [(abs_lt.mp this).1, (abs_lt.mp this).2]

end DigitSums.H1.ShellClean

#print axioms DigitSums.H1.ShellClean.shell_clean
#print axioms DigitSums.H1.ShellClean.admPhi_exists
