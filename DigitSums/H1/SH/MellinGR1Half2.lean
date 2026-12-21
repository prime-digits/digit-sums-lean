import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Convolution

/-!
# Q13277, part 2a: a Plancherel upper bound on bounded windows (Gaussian regularization)

For `g ∈ L¹(ℝ)` with `|g| ≤ 1` and `ĝ(t) = ∫ g(u) e^{itu} du`:
`∫_{-B}^{B} |ĝ|² ≤ 2π ∫ |g|²`  (`plancherel_window`).
Mathlib has `Lp.fourierTransformₗᵢ` on `L²` but no bridge to the pointwise integral on `L¹ ∩ L²`;
this file proves the inequality needed (only `≤`, only on bounded `t`-windows) directly:
`∫ |ĝ|² e^{-εt²} dt = ∫∫ g(x) ḡ(y) k_ε(x-y) dx dy ≤ 2π ‖g‖₂²` (Fubini, Gaussian kernel
`k_ε(c) = √(π/ε) e^{-c²/4ε}` of mass `2π`, AM–GM / Schur), then `ε → 0` on `|t| ≤ B`.
-/
open MeasureTheory Complex
open scoped Convolution
noncomputable section
namespace DigitSums.H1.SH.R1Half

/-- `ĝ(t) = ∫ g(u) e^{itu} du`. -/
def ft (g : ℝ → ℂ) (t : ℝ) : ℂ := ∫ u : ℝ, g u * cexp (I * t * u)

/-- Gaussian kernel of mass `2π`. -/
def kerG (ε c : ℝ) : ℝ := Real.sqrt (Real.pi / ε) * Real.exp (-c ^ 2 / (4 * ε))

lemma kerG_pos {ε : ℝ} (hε : 0 < ε) (c : ℝ) : 0 < kerG ε c := by
  unfold kerG
  have : 0 < Real.pi / ε := by positivity
  positivity

lemma integrable_kerG {ε : ℝ} (hε : 0 < ε) : Integrable (kerG ε) := by
  unfold kerG
  have h := (integrable_exp_neg_mul_sq (b := 1 / (4 * ε)) (by positivity))
  refine (h.const_mul (Real.sqrt (Real.pi / ε))).congr (Filter.Eventually.of_forall fun c => ?_)
  simp only [neg_div, neg_mul]
  congr 2
  field_simp

lemma integral_kerG {ε : ℝ} (hε : 0 < ε) : ∫ c, kerG ε c = 2 * Real.pi := by
  unfold kerG
  have h : ∫ c : ℝ, Real.exp (-(1 / (4 * ε)) * c ^ 2) = Real.sqrt (Real.pi / (1 / (4 * ε))) :=
    integral_gaussian _
  have e : ∀ c : ℝ, Real.exp (-c ^ 2 / (4 * ε)) = Real.exp (-(1 / (4 * ε)) * c ^ 2) := fun c => by
    congr 1; field_simp
  simp_rw [e]
  rw [integral_const_mul, h, ← Real.sqrt_mul (by positivity)]
  have : Real.pi / ε * (Real.pi / (1 / (4 * ε))) = (2 * Real.pi) ^ 2 := by
    field_simp; ring
  rw [this, Real.sqrt_sq (by positivity)]

lemma gauss_phase {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ∫ t : ℝ, cexp (I * c * t) * (Real.exp (-ε * t ^ 2) : ℂ) = (kerG ε c : ℂ) := by
  have h := fourierIntegral_gaussian (b := (ε : ℂ)) (by simpa using hε) (c : ℂ)
  have e1 : ∀ t : ℝ, (Real.exp (-ε * t ^ 2) : ℂ) = cexp (-(ε : ℂ) * (t : ℂ) ^ 2) := fun t => by
    push_cast; rfl
  simp_rw [e1]
  rw [h]
  unfold kerG
  have hπ : (0 : ℝ) ≤ Real.pi / ε := by positivity
  have e2 : ((Real.pi : ℂ) / (ε : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) := by
    have : ((Real.pi : ℂ) / (ε : ℂ)) = ((Real.pi / ε : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h12, ← Complex.ofReal_cpow hπ, Real.sqrt_eq_rpow]
  rw [e2]
  push_cast
  congr 2

lemma norm_ph (a b : ℝ) : ‖cexp (I * a * b)‖ = 1 := by
  have : I * (a : ℂ) * b = ((a * b : ℝ) : ℂ) * I := by push_cast; ring
  rw [this]; exact Complex.norm_exp_ofReal_mul_I _

lemma ft_norm_le {g : ℝ → ℂ} (t : ℝ) : ‖ft g t‖ ≤ ∫ u, ‖g u‖ := by
  unfold ft
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; ext u
  rw [norm_mul, norm_ph, mul_one]

lemma ft_continuous {g : ℝ → ℂ} (hg : Integrable g) : Continuous (ft g) := by
  unfold ft
  refine continuous_of_dominated (bound := fun u => ‖g u‖) (fun t => ?_) (fun t => ?_) hg.norm ?_
  · exact hg.1.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · exact Filter.Eventually.of_forall fun u => by rw [norm_mul, norm_ph, mul_one]
  · exact Filter.Eventually.of_forall fun u => by fun_prop

lemma conj_ft (g : ℝ → ℂ) (t : ℝ) :
    (starRingEnd ℂ) (ft g t) = ∫ y : ℝ, (starRingEnd ℂ) (g y) * cexp (-(I * t * y)) := by
  unfold ft
  rw [← integral_conj]
  congr 1; ext y
  rw [map_mul, ← Complex.exp_conj]
  congr 2
  simp [map_mul, Complex.conj_ofReal]

lemma norm_term (a : ℂ) (c t w : ℝ) (hw : 0 ≤ w) :
    ‖(starRingEnd ℂ) a * (cexp (I * c * t) * (w : ℂ))‖ = ‖a‖ * w := by
  rw [norm_mul, norm_mul, norm_ph, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, one_mul]

lemma integrable_w {ε : ℝ} (hε : 0 < ε) : Integrable (fun t : ℝ => Real.exp (-ε * t ^ 2)) :=
  integrable_exp_neg_mul_sq hε

/-- `J(x) = ∫_t e^{itx} conj(ĝ t) w(t) dt = ∫_y conj g(y) k(x-y) dy`. -/
lemma J_eq {g : ℝ → ℂ} (hg : Integrable g) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∫ t : ℝ, cexp (I * t * x) * ((starRingEnd ℂ) (ft g t) * (Real.exp (-ε * t ^ 2) : ℂ))
      = ∫ y : ℝ, (starRingEnd ℂ) (g y) * (kerG ε (x - y) : ℂ) := by
  have hw := integrable_w hε
  -- inner expression as an integral over y
  have e1 : ∀ t : ℝ, cexp (I * t * x) * ((starRingEnd ℂ) (ft g t) * (Real.exp (-ε * t ^ 2) : ℂ))
      = ∫ y : ℝ, (starRingEnd ℂ) (g y) * (cexp (I * (x - y : ℝ) * t) * (Real.exp (-ε * t ^ 2) : ℂ)) := by
    intro t
    rw [conj_ft, ← integral_mul_const, ← integral_const_mul]
    congr 1; ext y
    have : cexp (I * (t : ℂ) * x) * (cexp (-(I * (t : ℂ) * y)) * (Real.exp (-ε * t ^ 2) : ℂ))
        = cexp (I * ((x - y : ℝ) : ℂ) * t) * (Real.exp (-ε * t ^ 2) : ℂ) := by
      have h : cexp (I * (t : ℂ) * x) * cexp (-(I * (t : ℂ) * y)) = cexp (I * ((x - y : ℝ) : ℂ) * t) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← h]; ring
    calc cexp (I * (t : ℂ) * x) * (((starRingEnd ℂ) (g y) * cexp (-(I * (t : ℂ) * y))) * (Real.exp (-ε * t ^ 2) : ℂ))
        = (starRingEnd ℂ) (g y) * (cexp (I * (t : ℂ) * x) * (cexp (-(I * (t : ℂ) * y)) * (Real.exp (-ε * t ^ 2) : ℂ))) := by ring
      _ = _ := by rw [this]
  simp_rw [e1]
  rw [integral_integral_swap]
  · congr 1; ext y
    rw [integral_const_mul, gauss_phase hε]
  · -- integrability on the product (t, y)
    have hb : Integrable (fun z : ℝ × ℝ => Real.exp (-ε * z.1 ^ 2) * ‖g z.2‖) ((volume : Measure ℝ).prod volume) :=
      hw.mul_prod hg.norm
    refine hb.mono ?_ (Filter.Eventually.of_forall fun z => ?_)
    · refine AEStronglyMeasurable.mul ?_ (AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)) (Continuous.aestronglyMeasurable (by fun_prop)))
      exact (Complex.continuous_conj.comp_aestronglyMeasurable hg.1).comp_snd
    · obtain ⟨t, y⟩ := z
      simp only [Function.uncurry_apply_pair]
      rw [norm_term _ _ _ _ (Real.exp_pos _).le, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
      exact le_of_eq (mul_comm _ _)

/-- Schur-type bound: `∫_x ‖g x‖ ∫_y ‖g y‖ k(x-y) ≤ 2π ∫ ‖g‖²`. -/
lemma schur_bound {g : ℝ → ℂ} (hg : Integrable g) (hb : ∀ u, ‖g u‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, ‖g x‖ * ∫ y : ℝ, ‖g y‖ * kerG ε (x - y) ≤ 2 * Real.pi * ∫ u, ‖g u‖ ^ 2 := by
  set G : ℝ → ℝ := fun u => ‖g u‖ ^ 2 with hG
  have hGi : Integrable G := by
    refine hg.norm.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
    · exact (hg.1.norm.pow 2)
    · simp only [hG, norm_pow, norm_norm]
      have := hb u
      nlinarith [norm_nonneg (g u)]
  have hk := integrable_kerG hε
  have hkint := integral_kerG hε
  have hconv : Integrable (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] kerG ε) := hGi.integrable_convolution _ hk
  have hcint : ∫ x, (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] kerG ε) x = (∫ u, G u) * (2 * Real.pi) := by
    rw [integral_convolution _ hGi hk, hkint]; rfl
  have hpt : ∀ x : ℝ, ‖g x‖ * ∫ y : ℝ, ‖g y‖ * kerG ε (x - y)
      ≤ Real.pi * G x + (1 / 2) * (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] kerG ε) x := by
    intro x
    have hkx : Integrable (fun y : ℝ => kerG ε (x - y)) := hk.comp_sub_left x
    have hkxint : ∫ y : ℝ, kerG ε (x - y) = 2 * Real.pi := by
      rw [integral_sub_left_eq_self (fun c => kerG ε c) volume x]; exact hkint
    have kpos : ∀ y : ℝ, 0 ≤ kerG ε (x - y) := fun y => (kerG_pos hε _).le
    have i1 : Integrable (fun y : ℝ => ‖g y‖ * kerG ε (x - y)) := by
      refine hkx.mono' (hg.1.norm.mul hkx.1) (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_of_nonneg (kpos y)]
      exact mul_le_of_le_one_left (kpos y) (hb y)
    have i2 : Integrable (fun y : ℝ => G y * kerG ε (x - y)) := by
      refine hkx.mono' (hGi.1.mul hkx.1) (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (kpos y), abs_of_nonneg (by positivity)]
      refine mul_le_of_le_one_left (kpos y) ?_
      have := hb y
      simp only [hG]; nlinarith [norm_nonneg (g y)]
    have i3 : Integrable (fun y : ℝ => (1 / 2 * G x) * kerG ε (x - y)) := hkx.const_mul _
    have i4 : Integrable (fun y : ℝ => 1 / 2 * (G y * kerG ε (x - y))) := i2.const_mul _
    calc ‖g x‖ * ∫ y : ℝ, ‖g y‖ * kerG ε (x - y)
        = ∫ y : ℝ, ‖g x‖ * (‖g y‖ * kerG ε (x - y)) := by rw [integral_const_mul]
      _ ≤ ∫ y : ℝ, ((1 / 2 * G x) * kerG ε (x - y) + 1 / 2 * (G y * kerG ε (x - y))) := by
          refine integral_mono (i1.const_mul _) (i3.add i4) fun y => ?_
          simp only [hG]
          have h1 : ‖g x‖ * ‖g y‖ ≤ 1 / 2 * ‖g x‖ ^ 2 + 1 / 2 * ‖g y‖ ^ 2 := by
            nlinarith [sq_nonneg (‖g x‖ - ‖g y‖)]
          nlinarith [mul_le_mul_of_nonneg_right h1 (kpos y)]
      _ = Real.pi * G x + (1 / 2) * (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] kerG ε) x := by
          rw [integral_add i3 i4, integral_const_mul, integral_const_mul, hkxint,
            convolution_def]
          simp only [ContinuousLinearMap.mul_apply']
          ring
  have hRi : Integrable (fun x => Real.pi * G x + (1 / 2) * (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] kerG ε) x) :=
    (hGi.const_mul _).add (hconv.const_mul _)
  calc ∫ x : ℝ, ‖g x‖ * ∫ y : ℝ, ‖g y‖ * kerG ε (x - y)
      ≤ ∫ x : ℝ, (Real.pi * G x + (1 / 2) * (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] kerG ε) x) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => mul_nonneg (norm_nonneg _)
          (integral_nonneg fun y => mul_nonneg (norm_nonneg _) (kerG_pos hε _).le)) hRi
          (Filter.Eventually.of_forall hpt)
    _ = 2 * Real.pi * ∫ u, G u := by
        rw [integral_add (hGi.const_mul _) (hconv.const_mul _), integral_const_mul, integral_const_mul, hcint]
        ring

lemma schur_int {g : ℝ → ℂ} (hg : Integrable g) (hb : ∀ u, ‖g u‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : ℝ => ‖g x‖ * ∫ y : ℝ, ‖g y‖ * kerG ε (x - y)) := by
  have hc : Integrable ((fun u => ‖g u‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] kerG ε) := by
    exact hg.norm.integrable_convolution _ (integrable_kerG hε)
  have hfun : (fun x : ℝ => ∫ y : ℝ, ‖g y‖ * kerG ε (x - y))
      = ((fun u => ‖g u‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] kerG ε) := by
    funext x; rw [convolution_def]; rfl
  have hm : AEStronglyMeasurable (fun x : ℝ => ∫ y : ℝ, ‖g y‖ * kerG ε (x - y)) volume := by
    rw [hfun]; exact hc.1
  have hc' : Integrable (fun x : ℝ => ∫ y : ℝ, ‖g y‖ * kerG ε (x - y)) := by
    rw [hfun]; exact hc
  refine hc'.mono' (hg.1.norm.mul hm) (Filter.Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ ∫ y : ℝ, ‖g y‖ * kerG ε (x - y) :=
    integral_nonneg fun y => mul_nonneg (norm_nonneg _) (kerG_pos hε _).le
  rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_of_le_one_left h0 (hb x)

theorem plancherel_gauss {g : ℝ → ℂ} (hg : Integrable g) (hb : ∀ u, ‖g u‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∫ t : ℝ, ‖ft g t‖ ^ 2 * Real.exp (-ε * t ^ 2) ≤ 2 * Real.pi * ∫ u, ‖g u‖ ^ 2 := by
  have hw := integrable_w hε
  have hA : ∀ t, ‖ft g t‖ ≤ ∫ u, ‖g u‖ := fun t => ft_norm_le t
  set A := ∫ u, ‖g u‖ with hAdef
  have hftc := ft_continuous hg
  -- the complex integral
  set Z : ℂ := ∫ t : ℝ, ∫ x : ℝ, g x * cexp (I * t * x) * ((starRingEnd ℂ) (ft g t) * (Real.exp (-ε * t ^ 2) : ℂ))
    with hZ
  have hLZ : (((∫ t : ℝ, ‖ft g t‖ ^ 2 * Real.exp (-ε * t ^ 2) : ℝ)) : ℂ) = Z := by
    rw [← integral_complex_ofReal]
    congr 1; ext t
    have h1 : ft g t * (starRingEnd ℂ) (ft g t) = ((‖ft g t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : ft g t * ((starRingEnd ℂ) (ft g t) * (Real.exp (-ε * t ^ 2) : ℂ))
        = ((‖ft g t‖ ^ 2 * Real.exp (-ε * t ^ 2) : ℝ) : ℂ) := by
      rw [← mul_assoc, h1]; push_cast; ring
    rw [← h2]
    unfold ft
    rw [← integral_mul_const]
  -- swap t and x
  have hswap : Z = ∫ x : ℝ, ∫ t : ℝ, g x * cexp (I * t * x) * ((starRingEnd ℂ) (ft g t) * (Real.exp (-ε * t ^ 2) : ℂ)) := by
    rw [hZ]
    refine integral_integral_swap ?_
    have hb2 : Integrable (fun z : ℝ × ℝ => (A * Real.exp (-ε * z.1 ^ 2)) * ‖g z.2‖) ((volume : Measure ℝ).prod volume) :=
      (hw.const_mul A).mul_prod hg.norm
    refine hb2.mono ?_ (Filter.Eventually.of_forall fun z => ?_)
    · refine AEStronglyMeasurable.mul (AEStronglyMeasurable.mul hg.1.comp_snd (Continuous.aestronglyMeasurable (by fun_prop)))
        (AEStronglyMeasurable.mul ?_ ?_)
      · exact (Complex.continuous_conj.comp hftc).aestronglyMeasurable.comp_fst
      · exact (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun t : ℝ => ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ))).comp_fst
    · obtain ⟨t, x⟩ := z
      simp only [Function.uncurry_apply_pair]
      have hA0 : 0 ≤ A := (norm_nonneg (ft g 0)).trans (hA 0)
      simp only [norm_mul, norm_ph, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), abs_norm]
      rw [abs_of_nonneg hA0]
      have := hA t
      have hwp := Real.exp_pos (-ε * t ^ 2)
      nlinarith [norm_nonneg (g x), norm_nonneg (ft g t), mul_nonneg (norm_nonneg (g x)) hwp.le]
  have hinner : ∀ x : ℝ, ∫ t : ℝ, g x * cexp (I * t * x) * ((starRingEnd ℂ) (ft g t) * (Real.exp (-ε * t ^ 2) : ℂ))
      = g x * ∫ y : ℝ, (starRingEnd ℂ) (g y) * (kerG ε (x - y) : ℂ) := fun x => by
    rw [← J_eq hg hε x, ← integral_const_mul]
    congr 1; ext t; ring
  have hnorm : ‖Z‖ ≤ ∫ x : ℝ, ‖g x‖ * ∫ y : ℝ, ‖g y‖ * kerG ε (x - y) := by
    rw [hswap]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _) ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact schur_int hg hb hε
    · dsimp only
      rw [hinner, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      congr 1; ext y
      rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (kerG_pos hε _)]
  have hLnn : 0 ≤ ∫ t : ℝ, ‖ft g t‖ ^ 2 * Real.exp (-ε * t ^ 2) :=
    integral_nonneg fun t => mul_nonneg (by positivity) (Real.exp_pos _).le
  have : ‖Z‖ = ∫ t : ℝ, ‖ft g t‖ ^ 2 * Real.exp (-ε * t ^ 2) := by
    rw [← hLZ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLnn]
  rw [← this]
  exact hnorm.trans (schur_bound hg hb hε)

lemma ft_smul (g : ℝ → ℂ) (c : ℂ) (t : ℝ) : ft (fun u => c * g u) t = c * ft g t := by
  unfold ft
  rw [← integral_const_mul]
  congr 1; ext u; ring

lemma integrable_ftint {g : ℝ → ℂ} (hg : Integrable g) (t : ℝ) :
    Integrable (fun u : ℝ => g u * cexp (I * t * u)) := by
  refine hg.norm.mono' (hg.1.mul (Continuous.aestronglyMeasurable (by fun_prop))) (Filter.Eventually.of_forall fun u => ?_)
  rw [norm_mul, norm_ph, mul_one]

lemma ft_sub {g h : ℝ → ℂ} (hg : Integrable g) (hh : Integrable h) (t : ℝ) :
    ft (fun u => g u - h u) t = ft g t - ft h t := by
  unfold ft
  rw [← integral_sub (integrable_ftint hg t) (integrable_ftint hh t)]
  congr 1; ext u; ring

/-- **Plancherel upper bound on a bounded window**, for `‖g‖ ≤ 1` integrable. -/
theorem plancherel_window {g : ℝ → ℂ} (hg : Integrable g) (hb : ∀ u, ‖g u‖ ≤ 1) (B : ℝ) :
    ∫ t in Set.Icc (-B) B, ‖ft g t‖ ^ 2 ≤ 2 * Real.pi * ∫ u, ‖g u‖ ^ 2 := by
  set L := ∫ t in Set.Icc (-B) B, ‖ft g t‖ ^ 2 with hL
  set R := 2 * Real.pi * ∫ u, ‖g u‖ ^ 2 with hR
  have hftc := ft_continuous hg
  have hA : ∀ t, ‖ft g t‖ ≤ ∫ u, ‖g u‖ := fun t => ft_norm_le t
  have hLint : IntegrableOn (fun t => ‖ft g t‖ ^ 2) (Set.Icc (-B) B) :=
    (hftc.norm.pow 2).continuousOn.integrableOn_Icc
  have key : ∀ ε : ℝ, 0 < ε → Real.exp (-ε * B ^ 2) * L ≤ R := by
    intro ε hε
    have hint : Integrable (fun t : ℝ => ‖ft g t‖ ^ 2 * Real.exp (-ε * t ^ 2)) := by
      refine ((integrable_w hε).const_mul ((∫ u, ‖g u‖) ^ 2)).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
      · exact ((hftc.norm.pow 2).mul (by fun_prop)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (by
          have := hA t
          nlinarith [norm_nonneg (ft g t)]) (Real.exp_pos _).le
    calc Real.exp (-ε * B ^ 2) * L = ∫ t in Set.Icc (-B) B, Real.exp (-ε * B ^ 2) * ‖ft g t‖ ^ 2 := by
          rw [hL, integral_const_mul]
      _ ≤ ∫ t in Set.Icc (-B) B, ‖ft g t‖ ^ 2 * Real.exp (-ε * t ^ 2) := by
          refine setIntegral_mono_on (hLint.const_mul _) hint.integrableOn measurableSet_Icc fun t ht => ?_
          have : t ^ 2 ≤ B ^ 2 := by
            have := ht.1; have := ht.2
            nlinarith
          have h1 : Real.exp (-ε * B ^ 2) ≤ Real.exp (-ε * t ^ 2) :=
            Real.exp_le_exp.2 (by nlinarith)
          nlinarith [sq_nonneg (‖ft g t‖)]
      _ ≤ ∫ t, ‖ft g t‖ ^ 2 * Real.exp (-ε * t ^ 2) :=
          setIntegral_le_integral hint (Filter.Eventually.of_forall fun t => by positivity)
      _ ≤ R := plancherel_gauss hg hb hε
  have ht : Filter.Tendsto (fun ε : ℝ => Real.exp (-ε * B ^ 2) * L) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (-0 * B ^ 2) * L)) :=
    ((by fun_prop : Continuous fun ε : ℝ => Real.exp (-ε * B ^ 2) * L).tendsto 0).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => key ε hε)
  simpa using this

lemma exp_sub_one_sq_ge (x : ℝ) (hx : Real.pi / 2 ≤ |x|) (hx2 : |x| ≤ Real.pi) :
    2 ≤ ‖cexp (I * x) - 1‖ ^ 2 := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, mul_pow]
  have hc : Real.cos x ≤ 0 := by
    rw [← Real.cos_abs]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hx (by linarith [Real.pi_pos])
  have h2 : Real.sin (x / 2) ^ 2 = 1 / 2 - Real.cos x / 2 := by
    have := Real.sin_sq_eq_half_sub (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    exact this
  simp only [norm_pow, Real.norm_eq_abs, sq_abs]
  norm_num
  nlinarith

lemma ft_shift {Φ : ℝ → ℂ} (hint : Integrable Φ) (h t : ℝ) :
    ft (fun u => Φ (u + h) - Φ u) t = (cexp (I * ((-(t * h) : ℝ) : ℂ)) - 1) * ft Φ t := by
  have h1 : Integrable (fun u => Φ (u + h)) := hint.comp_add_right h
  rw [show (fun u => Φ (u + h) - Φ u) = (fun u => (fun v => Φ (v + h)) u - Φ u) from rfl, ft_sub h1 hint]
  have : ft (fun u => Φ (u + h)) t = cexp (I * ((-(t * h) : ℝ) : ℂ)) * ft Φ t := by
    unfold ft
    rw [← integral_const_mul]
    have := integral_add_right_eq_self (μ := volume)
      (fun v : ℝ => cexp (I * ((-(t * h) : ℝ) : ℂ)) * (Φ v * cexp (I * t * v))) h
    rw [← this]
    congr 1; ext u
    have e : cexp (I * (t : ℂ) * ((u + h : ℝ) : ℂ)) = cexp (I * (t : ℂ) * u) * cexp (I * ((t * h : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : cexp (I * ((-(t * h) : ℝ) : ℂ)) * cexp (I * ((t * h : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
    rw [e]
    calc Φ (u + h) * cexp (I * ↑t * ↑u) = Φ (u + h) * cexp (I * ↑t * ↑u) * 1 := by ring
      _ = _ := by rw [← e2]; ring
  rw [this]; ring

lemma sq_diff_le {Φ : ℝ → ℂ} (hint : Integrable Φ) (hb : ∀ u, ‖Φ u‖ ≤ 1)
    (P : Finset ℝ) (hloc : ∀ x y : ℝ, x ≤ y → (∀ p ∈ P, ¬ (x < p ∧ p ≤ y)) → Φ x = Φ y)
    {h : ℝ} (hh : 0 < h) :
    ∫ u, ‖Φ (u + h) - Φ u‖ ^ 2 ≤ 4 * (P.card * h) := by
  set S : Set ℝ := ⋃ p ∈ P, Set.Ico (p - h) p with hS
  have hSm : MeasurableSet S := Finset.measurableSet_biUnion _ fun p _ => measurableSet_Ico
  have hSv : volume S ≤ ENNReal.ofReal (P.card * h) := by
    calc volume S ≤ ∑ p ∈ P, volume (Set.Ico (p - h) p) := measure_biUnion_finset_le _ _
      _ = ∑ p ∈ P, ENNReal.ofReal h := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Real.volume_Ico]; congr 1; ring
      _ = ENNReal.ofReal (P.card * h) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]; simp
  have hptw : ∀ u, ‖Φ (u + h) - Φ u‖ ^ 2 ≤ S.indicator (fun _ => (4 : ℝ)) u := by
    intro u
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu]
      have := norm_sub_le (Φ (u + h)) (Φ u)
      have h1 := hb (u + h); have h2 := hb u
      nlinarith [norm_nonneg (Φ (u + h) - Φ u)]
    · rw [Set.indicator_of_notMem hu]
      have : Φ u = Φ (u + h) := by
        refine hloc u (u + h) (by linarith) fun p hp ⟨h1, h2⟩ => hu ?_
        simp only [hS, Set.mem_iUnion]
        exact ⟨p, hp, by constructor <;> linarith⟩
      rw [this, sub_self]; simp
  have hind : Integrable (S.indicator (fun _ => (4 : ℝ))) := by
    refine (integrable_indicator_iff hSm).2 ?_
    refine integrableOn_const ?_
    exact (lt_of_le_of_lt hSv ENNReal.ofReal_lt_top).ne
  calc ∫ u, ‖Φ (u + h) - Φ u‖ ^ 2 ≤ ∫ u, S.indicator (fun _ => (4 : ℝ)) u :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => by positivity) hind
          (Filter.Eventually.of_forall hptw)
    _ = (volume S).toReal * 4 := by rw [integral_indicator_const _ hSm]; simp [Measure.real]
    _ ≤ 4 * (P.card * h) := by
        have : (volume S).toReal ≤ P.card * h :=
          (ENNReal.toReal_le_of_le_ofReal (by positivity) hSv)
        linarith

lemma sq_le_L {Φ : ℝ → ℂ} (hint : Integrable Φ) (hb : ∀ u, ‖Φ u‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hsupp : ∀ u, u ∉ Set.Icc 0 L → Φ u = 0) : ∫ u, ‖Φ u‖ ^ 2 ≤ L := by
  have hind : Integrable ((Set.Icc (0 : ℝ) L).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  calc ∫ u, ‖Φ u‖ ^ 2 ≤ ∫ u, (Set.Icc (0 : ℝ) L).indicator (fun _ => (1 : ℝ)) u := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => by positivity) hind
          (Filter.Eventually.of_forall fun u => ?_)
        by_cases hu : u ∈ Set.Icc (0 : ℝ) L
        · rw [Set.indicator_of_mem hu]
          have := hb u; nlinarith [norm_nonneg (Φ u)]
        · rw [Set.indicator_of_notMem hu]; show ‖Φ u‖ ^ 2 ≤ 0; rw [hsupp u hu]; simp
    _ = L := by rw [integral_indicator_const _ measurableSet_Icc]; simp [Measure.real, hL]

/-- **`mellin_dyadic_l2` (Fact A)** for `ft Φ(t) = ∫ Φ(u) e^{itu} du` (the Mellin transform of
`x ↦ Φ(log(x/N))` up to the unimodular factor `N^{it}`): `Φ` integrable, `|Φ| ≤ 1`, supported in
`[0, L]`, locally constant off the finite set `P` of jump points (including the endpoints).
(i) `∫_{|t| ≤ B} |ft Φ|² ≤ 2π L` (ii) `∫_{T ≤ |t| ≤ 2T} |ft Φ|² ≤ 2π² |P| / T`. -/
theorem mellin_dyadic_l2 {Φ : ℝ → ℂ} (hint : Integrable Φ) (hb : ∀ u, ‖Φ u‖ ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hsupp : ∀ u, u ∉ Set.Icc 0 L → Φ u = 0)
    (P : Finset ℝ) (hloc : ∀ x y : ℝ, x ≤ y → (∀ p ∈ P, ¬ (x < p ∧ p ≤ y)) → Φ x = Φ y) :
    (∀ B : ℝ, ∫ t in Set.Icc (-B) B, ‖ft Φ t‖ ^ 2 ≤ 2 * Real.pi * L) ∧
    ∀ T : ℝ, 0 < T → ∫ t in {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T}, ‖ft Φ t‖ ^ 2
      ≤ 2 * Real.pi ^ 2 * P.card / T := by
  have hftc := ft_continuous hint
  refine ⟨fun B => (plancherel_window hint hb B).trans ?_, fun T hT => ?_⟩
  · exact mul_le_mul_of_nonneg_left (sq_le_L hint hb hL hsupp) (by positivity)
  set h : ℝ := Real.pi / (2 * T) with hh
  have hh0 : 0 < h := by positivity
  set Δ : ℝ → ℂ := fun u => Φ (u + h) - Φ u with hΔ
  have hΔint : Integrable Δ := (hint.comp_add_right h).sub hint
  have hΔb : ∀ u, ‖Δ u‖ ≤ 2 := fun u => by
    have := norm_sub_le (Φ (u + h)) (Φ u)
    have h1 := hb (u + h); have h2 := hb u
    linarith
  have hΔhalf : Integrable (fun u => ((1 / 2 : ℂ)) * Δ u) := hΔint.const_mul _
  have hΔhb : ∀ u, ‖(1 / 2 : ℂ) * Δ u‖ ≤ 1 := fun u => by
    rw [norm_mul]; norm_num; linarith [hΔb u]
  have hwin := plancherel_window hΔhalf hΔhb (2 * T)
  have hft_half : ∀ t, ‖ft (fun u => (1 / 2 : ℂ) * Δ u) t‖ ^ 2 = (1 / 4) * ‖ft Δ t‖ ^ 2 := fun t => by
    rw [ft_smul, norm_mul]; norm_num; ring
  have hΔsq : ∫ u, ‖(1 / 2 : ℂ) * Δ u‖ ^ 2 = (1 / 4) * ∫ u, ‖Δ u‖ ^ 2 := by
    rw [← integral_const_mul]; congr 1; ext u; rw [norm_mul]; norm_num; ring
  simp_rw [hft_half] at hwin
  rw [integral_const_mul, hΔsq] at hwin
  have hdiff := sq_diff_le hint hb P hloc hh0
  -- pointwise: 2 ‖ft Φ t‖² ≤ ‖ft Δ t‖² on the dyadic shell
  have hpt : ∀ t ∈ {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T}, 2 * ‖ft Φ t‖ ^ 2 ≤ ‖ft Δ t‖ ^ 2 := by
    intro t ht
    obtain ⟨h1, h2⟩ := ht
    have hx1 : Real.pi / 2 ≤ |-(t * h)| := by
      rw [abs_neg, abs_mul, abs_of_pos hh0, hh]
      calc Real.pi / 2 = T * (Real.pi / (2 * T)) := by field_simp
        _ ≤ |t| * (Real.pi / (2 * T)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hx2 : |-(t * h)| ≤ Real.pi := by
      rw [abs_neg, abs_mul, abs_of_pos hh0, hh]
      calc |t| * (Real.pi / (2 * T)) ≤ (2 * T) * (Real.pi / (2 * T)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = Real.pi := by field_simp
    have := exp_sub_one_sq_ge _ hx1 hx2
    rw [hΔ, ft_shift hint h t, norm_mul, mul_pow]
    nlinarith [sq_nonneg ‖ft Φ t‖]
  have hΔc : Continuous (ft Δ) := ft_continuous hΔint
  have hsub : {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T} ⊆ Set.Icc (-(2 * T)) (2 * T) := fun t ⟨_, h2⟩ => by
    constructor <;> linarith [abs_le.1 h2]
  have hmeas : MeasurableSet {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T} :=
    (measurableSet_le measurable_const (continuous_abs.measurable)).inter (measurableSet_le (continuous_abs.measurable) measurable_const)
  have hI1 : IntegrableOn (fun t => ‖ft Φ t‖ ^ 2) {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T} :=
    ((hftc.norm.pow 2).continuousOn.integrableOn_Icc (a := -(2 * T)) (b := 2 * T)).mono_set hsub
  have hI2 : IntegrableOn (fun t => ‖ft Δ t‖ ^ 2) (Set.Icc (-(2 * T)) (2 * T)) :=
    (hΔc.norm.pow 2).continuousOn.integrableOn_Icc
  calc ∫ t in {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T}, ‖ft Φ t‖ ^ 2
      ≤ ∫ t in {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T}, (1 / 2) * ‖ft Δ t‖ ^ 2 := by
        refine setIntegral_mono_on hI1 ((hI2.mono_set hsub).const_mul _) hmeas fun t ht => ?_
        have := hpt t ht; linarith
    _ = (1 / 2) * ∫ t in {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T}, ‖ft Δ t‖ ^ 2 := by rw [integral_const_mul]
    _ ≤ (1 / 2) * ∫ t in Set.Icc (-(2 * T)) (2 * T), ‖ft Δ t‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hI2 ?_ (Filter.Eventually.of_forall fun t ht => hsub ht)) (by norm_num)
        exact Filter.Eventually.of_forall fun t => by positivity
    _ ≤ 2 * Real.pi ^ 2 * P.card / T := by
        have h4 : ∫ t in Set.Icc (-(2 * T)) (2 * T), ‖ft Δ t‖ ^ 2
            ≤ 4 * (2 * Real.pi * ((1 / 4) * ∫ u, ‖Δ u‖ ^ 2)) := by
          have := hwin; linarith
        have h5 : ∫ u, ‖Δ u‖ ^ 2 ≤ 4 * (P.card * h) := hdiff
        have hcard : (0 : ℝ) ≤ P.card := by positivity
        have : 1 / 2 * ∫ t in Set.Icc (-(2 * T)) (2 * T), ‖ft Δ t‖ ^ 2
            ≤ 1 / 2 * (4 * (2 * Real.pi * ((1 / 4) * (4 * (P.card * h))))) := by
          refine mul_le_mul_of_nonneg_left (h4.trans ?_) (by norm_num)
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left h5 (by norm_num)
        refine this.trans (le_of_eq ?_)
        rw [hh]; field_simp; ring

end DigitSums.H1.SH.R1Half

#print axioms DigitSums.H1.SH.R1Half.plancherel_window
#print axioms DigitSums.H1.SH.R1Half.mellin_dyadic_l2
