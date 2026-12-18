import DigitSums.H4P.HL.D.G6_Assembly
import DigitSums.H4P.HL.D.G11_Assembly
import DigitSums.H4P.HL.D.Inputs_MV1212

/-!
# Node G5 (Case 1 of `lem:grh-L2`, v7.1 l.215–222): the smooth explicit formula — PROVED

Paper: `final-papers/v7.1/H4-final-v7.1.tex`, l.215–222.

Route (OURS; NOT the paper's contour shift). From the accepted inputs only:
* `Inputs.MV07.theorem_12_12` (Montgomery–Vaughan 2007, Thm 12.12, (12.14)–(12.17)),
* `Case1.Inputs.RvM_LocalCount` (zeros in unit windows),
* `SpecHL.Inputs.DirichletGRH` (only to put the zeros on `Re s = 1/2` for the summability).

With `f(x) = w(x) e(ξx)` and `c = 3/2`, Abel summation gives `S_w = −∫_c^{3X} f' ψ(·, χ)`. Insert
(12.14) at height `T`: `ψ = E₀ x − Σ_{|γ|≤T} x^ρ/ρ + E₁ + E₂(·, T)`. Then
* `−∫ f' E₀ x = E₀ 𝓜(1)` and `∫ f' x^ρ/ρ = −𝓜(ρ)` (integration by parts, `f(c) = f(3X) = 0`);
* `|∫ f' E₁| ≤ 2 ‖f‖_∞ Var_{[c,3X]} E₁ ≪ (log 3Xr)²` by the Stieltjes bound `stieltjes_bv`
  (Fubini over the level sets; this is where the "dead end" estimate `∫|f'| · sup|E₁| ≍ X L²`
  is avoided: no derivative of `f` is ever bounded);
* `|∫ f' E₂(·, T)| ≤ ‖f'‖_∞ ∫|E₂| ≪_X T^{-1} (log 3XTr)² → 0` as `T → ∞` (12.17);
* `Σ_{|γ|≤T} 𝓜(ρ) → Σ_ρ 𝓜(ρ)` (absolutely summable: `zero_bound` for `|γ| ≫ |ξ| X`).
Hence `S_w = 1_{r=1} 𝓜(1) − Σ_ρ 𝓜(ρ) + O((log 3Xr)²)`, stronger than the `O(X^{1/2} L)` of G5.

Parts: A `stieltjes_mono`/`stieltjes_bv` (Fubini over level sets); B `fw`, `abel_Sw`,
`int_deriv_cpow`, `key_T` (the formula at height `T`); C `zero_bound_le` (= `zero_bound` with
scale `min(X, X₁)`, needed because `X₁ ≤ X` fails for `X < e`), `zsum_summable`; D `g5_explicit`
and the corollaries `case1_of_grh_G7`, `grhL2_of_nodes_G7`. No new Input.
-/

open MeasureTheory Set Complex
open H4P.SpecHL
open scoped Real

namespace H4P.HL.D.Case1.G5E

/-! ### Part A: the Stieltjes bound for a function of bounded variation (OURS) -/

lemma ae_ne (t : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t := by
  rw [ae_iff]; simp

/-- Inner bound: for an upper set `S`, `‖∫_a^b 1_S u'‖ ≤ M` when `u b = 0`, `‖u‖ ≤ M` on `[a,b]`. -/
lemma inner_bound {a b M : ℝ} (hab : a ≤ b) {u u' : ℝ → ℂ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u') (hb : u b = 0)
    (hM : ∀ x ∈ Icc a b, ‖u x‖ ≤ M) {S : Set ℝ} (hS : IsUpperSet S) :
    ‖∫ x in a..b, S.indicator u' x‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  by_cases hne : (S ∩ Icc a b).Nonempty
  · set t := sInf (S ∩ Icc a b) with ht
    have hbdd : BddBelow (S ∩ Icc a b) := ⟨a, fun x hx => hx.2.1⟩
    have hta : a ≤ t := le_csInf hne (fun x hx => hx.2.1)
    have htb : t ≤ b := by
      obtain ⟨x, hx⟩ := hne
      exact (csInf_le hbdd hx).trans hx.2.2
    have hcongr : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIoc a b →
        S.indicator u' x = (Ioi t).indicator u' x := by
      filter_upwards [ae_ne t] with x hxt hx
      rw [uIoc_of_le hab] at hx
      rcases lt_or_gt_of_ne hxt with h | h
      · have : x ∉ S := fun hxS => by
          have := csInf_le hbdd ⟨hxS, ⟨hx.1.le, hx.2⟩⟩
          linarith
        rw [indicator_of_notMem this, indicator_of_notMem (by simp; linarith)]
      · obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt hne h
        rw [indicator_of_mem (hS hsx.le hs.1), indicator_of_mem (by simpa using h)]
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_of_le hab,
      setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right hta,
      ← intervalIntegral.integral_of_le htb,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hu x)
        (hu'.intervalIntegrable _ _), hb, zero_sub, norm_neg]
    exact hM t ⟨hta, htb⟩
  · have : ∫ x in a..b, S.indicator u' x = ∫ x in a..b, (0 : ℂ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      exact indicator_of_notMem (fun h => hne ⟨x, h, hx⟩) _
    rw [this, intervalIntegral.integral_zero, norm_zero]; exact hM0

/-- the layer-cake identity -/
lemma layer {G : ℝ → ℝ} (hG : Monotone G) {a b x : ℝ} (hx : x ∈ Icc a b) (u' : ℝ → ℂ) :
    ∫ y in Ioc (G a) (G b), {x' | y < G x'}.indicator u' x = ((G x - G a : ℝ) : ℂ) * u' x := by
  have h1 : ∀ y, {x' | y < G x'}.indicator u' x = (Iio (G x)).indicator (fun _ => u' x) y := by
    intro y; by_cases h : y < G x <;> simp [indicator, h]
  simp_rw [h1]
  have hset : Ioc (G a) (G b) ∩ Iio (G x) = Ioo (G a) (G x) := by
    ext y; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.le.trans (hG hx.2)⟩, h3⟩
  rw [integral_indicator_const _ measurableSet_Iio, measureReal_restrict_apply measurableSet_Iio,
    inter_comm, hset, Real.volume_real_Ioo_of_le (hG hx.1), Complex.real_smul]

/-- **Stieltjes bound (OURS).** For `u` `C¹` with `u a = u b = 0`, `‖u‖ ≤ M` on `[a,b]`, and `G`
monotone: `‖∫_a^b u' G‖ ≤ M (G b − G a)` (Fubini over the layers `{G > y}`). -/
lemma stieltjes_mono {a b M : ℝ} (hab : a ≤ b) {u u' : ℝ → ℂ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u') (ha : u a = 0) (hb : u b = 0)
    (hM : ∀ x ∈ Icc a b, ‖u x‖ ≤ M) {G : ℝ → ℝ} (hG : Monotone G) :
    ‖∫ x in a..b, u' x * (G x : ℂ)‖ ≤ M * (G b - G a) := by
  have hint0 : ∫ x in a..b, u' x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hu x)
      (hu'.intervalIntegrable _ _), ha, hb, sub_zero]
  have hGm : Measurable G := hG.measurable
  have hGi : IntervalIntegrable (fun x => ((G x : ℝ) : ℂ)) volume a b := by
    have h := (hG.monotoneOn (uIcc a b)).intervalIntegrable (μ := volume)
    exact ⟨h.1.ofReal, h.2.ofReal⟩
  have hGa : IntervalIntegrable (fun x => u' x * ((G x - G a : ℝ) : ℂ)) volume a b := by
    have : IntervalIntegrable (fun x => ((G x : ℝ) : ℂ) - ((G a : ℝ) : ℂ)) volume a b :=
      hGi.sub intervalIntegrable_const
    have := this.continuousOn_mul hu'.continuousOn
    refine this.congr (fun x _ => ?_)
    push_cast; ring
  have hsplit : ∫ x in a..b, u' x * (G x : ℂ) = ∫ x in a..b, u' x * ((G x - G a : ℝ) : ℂ) := by
    have : ∫ x in a..b, u' x * (G x : ℂ) =
        ∫ x in a..b, (u' x * ((G x - G a : ℝ) : ℂ) + ((G a : ℝ) : ℂ) * u' x) := by
      apply intervalIntegral.integral_congr; intro x _; push_cast; ring
    rw [this, intervalIntegral.integral_add hGa ((hu'.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, hint0, mul_zero, add_zero]
  set F : ℝ → ℝ → ℂ := fun x y => {x' | y < G x'}.indicator u' x with hFdef
  have hF : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (G a) (G b)))) := by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu'.continuousOn (s := Icc a b))
    have hmeas : Measurable (Function.uncurry F) := by
      have : Function.uncurry F = fun p : ℝ × ℝ => if p.2 < G p.1 then u' p.1 else 0 := by
        funext p; simp only [hFdef, Function.uncurry, indicator, mem_ofPred_eq]
      rw [this]
      exact Measurable.ite (measurableSet_lt measurable_snd (hGm.comp measurable_fst))
        (hu'.measurable.comp measurable_fst) measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable K ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    exact (norm_indicator_le_norm_self _ _).trans (hK p.1 ⟨hp.1.1.le, hp.1.2⟩)
  have hrep : ∫ x in a..b, u' x * ((G x - G a : ℝ) : ℂ) =
      ∫ y in Ioc (G a) (G b), ∫ x in Ioc a b, F x y := by
    rw [intervalIntegral.integral_of_le hab, ← integral_integral_swap hF]
    refine setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
    simp only [hFdef]
    rw [layer hG ⟨hx.1.le, hx.2⟩ u']; ring
  rw [hsplit, hrep]
  have hb' : ∀ y ∈ Ioc (G a) (G b), ‖∫ x in Ioc a b, F x y‖ ≤ M := by
    intro y _
    rw [← intervalIntegral.integral_of_le hab]
    exact inner_bound hab hu hu' hb hM (fun x x' hxx' hx => lt_of_lt_of_le hx (hG hxx'))
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (by simp) hb'
  rwa [Real.volume_real_Ioc_of_le (hG hab)] at this

/-- The monotone extension of a function monotone on `[a, b]`. -/
lemma mono_ext {a b : ℝ} (hab : a ≤ b) {p : ℝ → ℝ} (hp : MonotoneOn p (Icc a b)) :
    Monotone (fun x => p (max a (min x b))) ∧ ∀ x ∈ Icc a b, p (max a (min x b)) = p x := by
  refine ⟨fun x y hxy => hp ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    (max_le_max le_rfl (min_le_min hxy le_rfl)), fun x hx => ?_⟩
  rw [min_eq_left hx.2, max_eq_right hx.1]

/-- **Stieltjes bound, real BV integrator.** -/
lemma stieltjes_bv_real {a b M V : ℝ} (hab : a ≤ b) {u u' : ℝ → ℂ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u') (ha : u a = 0) (hb : u b = 0)
    (hM : ∀ x ∈ Icc a b, ‖u x‖ ≤ M) (hV : 0 ≤ V) {P : ℝ → ℝ}
    (hP : eVariationOn P (Icc a b) ≤ ENNReal.ofReal V) :
    IntervalIntegrable (fun x => u' x * (P x : ℂ)) volume a b ∧
      ‖∫ x in a..b, u' x * (P x : ℂ)‖ ≤ M * V := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  have hBV : BoundedVariationOn P (Icc a b) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hP
  obtain ⟨p, q, hp, hq, hPpq, hvar⟩ := hBV.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn'
  obtain ⟨hGp, hEp⟩ := mono_ext hab hp
  obtain ⟨hGq, hEq⟩ := mono_ext hab hq
  set Gp := fun x => p (max a (min x b))
  set Gq := fun x => q (max a (min x b))
  have hia : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hib : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hv := hvar a hia b hib
  rw [variationOnFromTo.eq_of_le _ _ hab, inter_self] at hv
  have hvV : (eVariationOn P (Icc a b)).toReal ≤ V := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
    rwa [ENNReal.toReal_ofReal hV] at this
  have hpinc : 0 ≤ p b - p a := sub_nonneg.mpr (hp hia hib hab)
  have hqinc : 0 ≤ q b - q a := sub_nonneg.mpr (hq hia hib hab)
  have hint : ∀ G : ℝ → ℝ, Monotone G → IntervalIntegrable (fun x => u' x * (G x : ℂ)) volume a b := by
    intro G hG
    have h := (hG.monotoneOn (uIcc a b)).intervalIntegrable (μ := volume)
    exact (IntervalIntegrable.continuousOn_mul ⟨h.1.ofReal, h.2.ofReal⟩ hu'.continuousOn)
  have hcongr : ∀ x ∈ uIcc a b, u' x * (P x : ℂ) = u' x * (Gp x : ℂ) - u' x * (Gq x : ℂ) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    simp only [Gp, Gq, hEp x hx, hEq x hx, hPpq, Pi.sub_apply]; push_cast; ring
  have hI : IntervalIntegrable (fun x => u' x * (P x : ℂ)) volume a b :=
    ((hint Gp hGp).sub (hint Gq hGq)).congr (fun x hx => (hcongr x (uIoc_subset_uIcc hx)).symm)
  refine ⟨hI, ?_⟩
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub (hint Gp hGp) (hint Gq hGq)]
  have h1 := stieltjes_mono hab hu hu' ha hb hM hGp
  have h2 := stieltjes_mono hab hu hu' ha hb hM hGq
  simp only [Gp, Gq, hEp a hia, hEp b hib, hEq a hia, hEq b hib] at h1 h2
  calc _ ≤ ‖∫ x in a..b, u' x * (Gp x : ℂ)‖ + ‖∫ x in a..b, u' x * (Gq x : ℂ)‖ := norm_sub_le _ _
    _ ≤ M * (p b - p a) + M * (q b - q a) := add_le_add h1 h2
    _ = M * ((p b - p a) + (q b - q a)) := by ring
    _ ≤ M * V := mul_le_mul_of_nonneg_left (by linarith) hM0

/-- **Stieltjes bound, complex BV integrator (OURS).** -/
lemma stieltjes_bv {a b M V : ℝ} (hab : a ≤ b) {u u' : ℝ → ℂ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u') (ha : u a = 0) (hb : u b = 0)
    (hM : ∀ x ∈ Icc a b, ‖u x‖ ≤ M) (hV : 0 ≤ V) {E : ℝ → ℂ}
    (hE : eVariationOn E (Icc a b) ≤ ENNReal.ofReal V) :
    IntervalIntegrable (fun x => u' x * E x) volume a b ∧
      ‖∫ x in a..b, u' x * E x‖ ≤ 2 * M * V := by
  have hre : eVariationOn (fun x => (E x).re) (Icc a b) ≤ ENNReal.ofReal V := by
    have := (RCLike.lipschitzWith_re (K := ℂ)).lipschitzOnWith (s := univ)
      |>.comp_eVariationOn_le (g := E) (s := Icc a b) (mapsTo_univ _ _)
    simp only [ENNReal.coe_one, one_mul] at this
    exact this.trans hE
  have him : eVariationOn (fun x => (E x).im) (Icc a b) ≤ ENNReal.ofReal V := by
    have := (RCLike.lipschitzWith_im (K := ℂ)).lipschitzOnWith (s := univ)
      |>.comp_eVariationOn_le (g := E) (s := Icc a b) (mapsTo_univ _ _)
    simp only [ENNReal.coe_one, one_mul] at this
    exact this.trans hE
  obtain ⟨hI1, hB1⟩ := stieltjes_bv_real hab hu hu' ha hb hM hV hre
  obtain ⟨hI2, hB2⟩ := stieltjes_bv_real hab hu hu' ha hb hM hV him
  have heq : ∀ x, u' x * E x = u' x * ((E x).re : ℂ) + Complex.I * (u' x * ((E x).im : ℂ)) := by
    intro x; conv_lhs => rw [← Complex.re_add_im (E x)]
    ring
  have hI : IntervalIntegrable (fun x => u' x * E x) volume a b := by
    simp_rw [heq]; exact hI1.add (hI2.const_mul _)
  refine ⟨hI, ?_⟩
  simp_rw [heq]
  rw [intervalIntegral.integral_add hI1 (hI2.const_mul _), intervalIntegral.integral_const_mul]
  calc _ ≤ ‖∫ x in a..b, u' x * ((E x).re : ℂ)‖ + ‖Complex.I * ∫ x in a..b, u' x * ((E x).im : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ M * V + M * V := by
        rw [norm_mul, Complex.norm_I, one_mul]; linarith
    _ = 2 * M * V := by ring

open H4P.HL.D.Case1

/-! ### Part B: the test function `f(x) = w(x) e(ξx)` -/

/-- `f(x) = w(x) e(ξx)`. -/
noncomputable def fw (A X ξ : ℝ) (x : ℝ) : ℂ := (wc A X x : ℂ) * e (ξ * x)

lemma norm_e' (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [show (2 * (π : ℂ) * I * (t : ℂ)) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma fw_contDiff (A X ξ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fw A X ξ) := by
  unfold fw e
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x => (wc A X x : ℂ)) :=
    ofRealCLM.contDiff.comp (DigitSums.H4P.HL.C.cutoffW_contDiff X (X1 A X))
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Complex.exp (2 * (π : ℂ) * I * ((ξ * x : ℝ) : ℂ))) := by
    apply Complex.contDiff_exp.comp
    apply contDiff_const.mul
    exact ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact h1.mul h2

lemma fw_hasDeriv (A X ξ : ℝ) (x : ℝ) : HasDerivAt (fw A X ξ) (deriv (fw A X ξ) x) x :=
  ((fw_contDiff A X ξ).differentiable (by simp)).differentiableAt.hasDerivAt

lemma fw_deriv_cont (A X ξ : ℝ) : Continuous (deriv (fw A X ξ)) :=
  (fw_contDiff A X ξ).continuous_deriv (by simp)

lemma fw_norm_le (A X ξ x : ℝ) : ‖fw A X ξ x‖ ≤ 1 := by
  unfold fw
  rw [norm_mul, norm_e', mul_one, Complex.norm_real, Real.norm_eq_abs, wc,
    abs_of_nonneg (DigitSums.H4P.HL.C.cutoffW_nonneg _ _ _)]
  exact DigitSums.H4P.HL.C.cutoffW_le_one _ _ _

lemma fw_eq_zero {A X ξ x : ℝ} (h1 : 0 < X1 A X) (hx : x ≤ X ∨ 2 * X ≤ x) : fw A X ξ x = 0 := by
  unfold fw wc; rw [DigitSums.H4P.HL.C.cutoffW_eq_zero X (X1 A X) x h1 hx]; simp

lemma fw_deriv_eq_zero {A X ξ x : ℝ} (h1 : 0 < X1 A X) (hx : x < X) : deriv (fw A X ξ) x = 0 := by
  have : fw A X ξ =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact fw_eq_zero h1 (Or.inl (le_of_lt hy))
  rw [this.deriv_eq]; simp

/-- `𝓜_{w,ξ}(s) = ∫_c^{3X} f(x) x^{s−1} dx` for `1 ≤ c ≤ X`. -/
lemma Mw_eq_interval {A X ξ c : ℝ} (h1 : 0 < X1 A X) (hc : 0 < c) (hcX : c ≤ X) (s : ℂ) :
    Mw A X ξ s = ∫ x in c..(3 * X), fw A X ξ x * (x : ℂ) ^ (s - 1) := by
  have hX : 0 < X := lt_of_lt_of_le hc hcX
  unfold Mw
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun x hx => mem_Ioi.mpr (by linarith [hx.1])) (fun x hx => ?_)
  have hx' : x ≤ X ∨ 2 * X ≤ x := by
    by_contra h; push Not at h
    exact hx.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  have := fw_eq_zero (ξ := ξ) h1 hx'
  unfold fw at this
  rw [this, zero_mul]

/-- Integration by parts: `∫_c^{3X} f' x^ρ = −ρ 𝓜(ρ)`. -/
lemma int_deriv_cpow {A X ξ c : ℝ} (h1 : 0 < X1 A X) (hc : 0 < c) (hcX : c < X) (ρ : ℂ) :
    ∫ x in c..(3 * X), deriv (fw A X ξ) x * (x : ℂ) ^ ρ = -(ρ * Mw A X ξ ρ) := by
  have hX : 0 < X := lt_trans hc hcX
  have hab : c ≤ 3 * X := by linarith
  have hv : ∀ x ∈ uIcc c (3 * X), HasDerivAt (fun y : ℝ => (y : ℂ) ^ ρ) (ρ * (x : ℂ) ^ (ρ - 1)) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr (by linarith [hx.1])
    exact (Complex.hasStrictDerivAt_cpow_const hx0).hasDerivAt.comp_ofReal
  have hvc : ContinuousOn (fun x : ℝ => ρ * (x : ℂ) ^ (ρ - 1)) (uIcc c (3 * X)) := by
    rw [uIcc_of_le hab]
    intro x hx
    have hx0 : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr (by linarith [hx.1])
    exact (continuousAt_const.mul ((continuous_ofReal.continuousAt).cpow continuousAt_const hx0)).continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => fw_hasDeriv A X ξ x) hv
    ((fw_deriv_cont A X ξ).intervalIntegrable _ _) (hvc.intervalIntegrable)
  rw [fw_eq_zero h1 (Or.inl hcX.le), fw_eq_zero h1 (Or.inr (by linarith)), zero_mul, zero_mul,
    sub_zero, zero_sub] at hibp
  rw [Mw_eq_interval h1 hc hcX.le ρ, ← intervalIntegral.integral_const_mul]
  rw [show (∫ x in c..(3 * X), deriv (fw A X ξ) x * (x : ℂ) ^ ρ) =
      -(-∫ x in c..(3 * X), deriv (fw A X ξ) x * (x : ℂ) ^ ρ) by ring, ← hibp]
  congr 1
  apply intervalIntegral.integral_congr; intro x _; simp only; ring

/-- `ψ₀(t) = ∑_{k ∈ [0, ⌊t⌋]} Λ(k) χ(k)` is `ψ(t, χ)`. -/
lemma psi0_eq {r : ℕ} (χ : DirichletCharacter ℂ r) (t : ℝ) :
    ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (vM k : ℂ) * χ k = H4P.HL.D.G11.psiChi χ t := by
  unfold H4P.HL.D.G11.psiChi
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, ← Finset.Icc_add_one_left_eq_Ioc]
  simp [vM]

/-- **Abel summation.** `S_w = −∫_{3/2}^{3X} f' ψ(·, χ)`. -/
lemma abel_Sw {A X ξ : ℝ} (hX : 2 ≤ X) (h1 : 0 < X1 A X) {r : ℕ} (χ : DirichletCharacter ℂ r) :
    Sw A X ξ χ = -∫ x in (3 / 2 : ℝ)..(3 * X), deriv (fw A X ξ) x * H4P.HL.D.G11.psiChi χ x := by
  set c : ℕ → ℂ := fun k => (vM k : ℂ) * χ k with hc
  have h3X : (0 : ℝ) ≤ 3 * X := by linarith
  have habel := sum_mul_eq_sub_integral_mul c (f := fw A X ξ) h3X
    (fun t _ => (fw_hasDeriv A X ξ t).differentiableAt)
    ((fw_deriv_cont A X ξ).integrableOn_Icc)
  rw [fw_eq_zero h1 (Or.inr (by linarith)), zero_mul, zero_sub] at habel
  have hS : Sw A X ξ χ = ∑ k ∈ Finset.Icc 0 ⌊3 * X⌋₊, fw A X ξ k * c k := by
    unfold Sw
    rw [Finset.sum_congr rfl (fun n _ => show (vM n : ℂ) * χ n * (wc A X n : ℂ) * e (n * ξ) =
      fw A X ξ n * c n by simp only [fw, hc]; rw [mul_comm (n : ℝ) ξ]; ring)]
    apply Finset.sum_subset
    · intro n hn
      rw [Finset.mem_range] at hn
      rw [Finset.mem_Icc]
      exact ⟨Nat.zero_le _, (Nat.lt_succ_iff.mp hn).trans (Nat.floor_mono (by linarith))⟩
    · intro n _ hn
      rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hn
      have : 2 * X < n := (Nat.floor_lt (by linarith)).mp hn
      rw [fw_eq_zero h1 (Or.inr this.le), zero_mul]
  rw [hS, habel, neg_inj]
  set g : ℝ → ℂ := fun t => deriv (fw A X ξ) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k with hg
  have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable g volume a b := by
    intro a b ha hab
    have := integrableOn_mul_sum_Icc c (m := 0) ha
      ((fw_deriv_cont A X ξ).integrableOn_Icc (a := a) (b := b))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (this.mono_set Ioc_subset_Icc_self)
  rw [← intervalIntegral.integral_of_le h3X,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 3 / 2) (hint 0 (3 / 2) le_rfl (by norm_num))
      (hint (3 / 2) (3 * X) (by norm_num) (by linarith))]
  have h0 : ∫ x in (0 : ℝ)..(3 / 2), g x = 0 := by
    rw [← intervalIntegral.integral_zero (a := (0:ℝ)) (b := 3 / 2) (μ := volume) (E := ℂ)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    simp only [hg, fw_deriv_eq_zero h1 (show x < X by linarith [hx.2]), zero_mul]
  rw [h0, zero_add]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [hg, hc, psi0_eq]


open H4P.HL.D.G11A in
/-- A complex function of bounded variation on `[a, b]` is interval integrable. -/
lemma bv_intervalIntegrable {a b : ℝ} (hab : a ≤ b) {E : ℝ → ℂ}
    (hE : eVariationOn E (Icc a b) ≠ ⊤) : IntervalIntegrable E volume a b := by
  have hpart : ∀ P : ℝ → ℝ, eVariationOn P (Icc a b) ≠ ⊤ →
      IntervalIntegrable (fun x => (P x : ℂ)) volume a b := by
    intro P hP
    obtain ⟨p, q, hp, hq, hPpq⟩ :=
      (show BoundedVariationOn P (Icc a b) from hP).locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
    rw [← uIcc_of_le hab] at hp hq
    have h1 := hp.intervalIntegrable (μ := volume)
    have h2 := hq.intervalIntegrable (μ := volume)
    have h := h1.sub h2
    have : IntervalIntegrable (fun x => (((p - q) x : ℝ) : ℂ)) volume a b := ⟨h.1.ofReal, h.2.ofReal⟩
    rwa [← hPpq] at this
  have hre : eVariationOn (fun x => (E x).re) (Icc a b) ≠ ⊤ := by
    have := (RCLike.lipschitzWith_re (K := ℂ)).lipschitzOnWith (s := univ)
      |>.comp_eVariationOn_le (g := E) (s := Icc a b) (mapsTo_univ _ _)
    simp only [ENNReal.coe_one, one_mul] at this
    exact ne_top_of_le_ne_top hE this
  have him : eVariationOn (fun x => (E x).im) (Icc a b) ≠ ⊤ := by
    have := (RCLike.lipschitzWith_im (K := ℂ)).lipschitzOnWith (s := univ)
      |>.comp_eVariationOn_le (g := E) (s := Icc a b) (mapsTo_univ _ _)
    simp only [ENNReal.coe_one, one_mul] at this
    exact ne_top_of_le_ne_top hE this
  have := (hpart _ hre).add ((hpart _ him).const_mul Complex.I)
  refine this.congr (fun x _ => ?_)
  show ((E x).re : ℂ) + Complex.I * ((E x).im : ℂ) = E x
  conv_rhs => rw [← Complex.re_add_im (E x)]
  ring

open H4P.HL.D.G11A in
/-- **The explicit formula at height `T` (OURS, from MV 12.14).** With `E₁`, `E₂` from
`theorem_12_12` (`c = 3/2`): `‖S_w − (1_{r=1}𝓜(1) − Σ_{|γ|≤T} 𝓜(ρ))‖ ≤ 2V + D ∫|E₂(·,T)|`, where
`V` bounds the variation of `E₁` on `[3/2, 3X]` and `D` bounds `|f'|` there. -/
lemma key_T (hR : Inputs.RvM_LocalCount) {A X ξ : ℝ} (hX : 2 ≤ X) (h1 : 0 < X1 A X)
    {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive)
    (E1 : ℝ → ℂ) (E2 : ℝ → ℝ → ℂ) {T : ℝ} (hT : 2 ≤ T)
    (hdec : ∀ x : ℝ, 3 / 2 ≤ x → Inputs.MV07.psiChi χ x =
      Inputs.MV07.E0 χ * (x : ℂ) - Inputs.MV07.zeroTerm χ x T + E1 x + E2 x T)
    {V : ℝ} (hV : 0 ≤ V) (hvar : eVariationOn E1 (Icc (3 / 2) (3 * X)) ≤ ENNReal.ofReal V)
    {D : ℝ} (hD : ∀ x ∈ Icc (3 / 2 : ℝ) (3 * X), ‖deriv (fw A X ξ) x‖ ≤ D) :
    ‖Sw A X ξ χ - ((if r = 1 then Mw A X ξ 1 else 0) -
        ∑ ρ ∈ (Zle_finite hR χ hχ (by linarith : (0 : ℝ) ≤ T)).toFinset,
          (mult χ ρ : ℂ) * Mw A X ξ ρ)‖
      ≤ 2 * V + D * ∫ x in (3 / 2 : ℝ)..(3 * X), ‖E2 x T‖ := by
  have hab : (3 / 2 : ℝ) ≤ 3 * X := by linarith
  have hT0 : (0 : ℝ) ≤ T := by linarith
  set Z := (Zle_finite hR χ hχ hT0).toFinset with hZ
  set f' := deriv (fw A X ξ) with hf'
  set E0' : ℂ := if r = 1 then 1 else 0 with hE0'
  set ψ := H4P.HL.D.G11.psiChi χ with hψ
  set zt : ℝ → ℂ := fun x => ∑ ρ ∈ Z, ((mult χ ρ : ℝ) : ℂ) * (x : ℂ) ^ ρ / ρ with hzt
  have hdec' : ∀ x ∈ Icc (3 / 2 : ℝ) (3 * X), ψ x = E0' * (x : ℂ) - zt x + E1 x + E2 x T := by
    intro x hx
    have := hdec x hx.1
    rw [psiChi_eq, E0_eq χ hχ, zeroTerm_eq hR χ hχ x hT0] at this
    exact this
  have hf'c : Continuous f' := fw_deriv_cont A X ξ
  -- integrability
  have hE1i : IntervalIntegrable E1 volume (3 / 2) (3 * X) :=
    bv_intervalIntegrable hab (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar)
  have hzc : ContinuousOn zt (uIcc (3 / 2 : ℝ) (3 * X)) := by
    rw [uIcc_of_le hab]
    simp only [hzt]
    apply continuousOn_finsetSum
    intro ρ _ x hx
    have hx0 : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr (by linarith [hx.1])
    exact ((continuousAt_const.mul
      ((continuous_ofReal.continuousAt).cpow continuousAt_const hx0)).div_const _).continuousWithinAt
  have hlin : Continuous (fun x : ℝ => E0' * (x : ℂ)) := by fun_prop
  have hψi : IntervalIntegrable ψ volume (3 / 2) (3 * X) := by
    have := integrableOn_mul_sum_Icc (fun k => (vM k : ℂ) * χ k) (m := 0) (a := 3 / 2) (b := 3 * X)
      (by norm_num) (g := fun _ => (1 : ℂ)) (continuous_const.integrableOn_Icc)
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (this.mono_set Ioc_subset_Icc_self)).congr (fun x _ => ?_)
    simp only [one_mul, hψ, psi0_eq]
  have hE2i : IntervalIntegrable (fun x => E2 x T) volume (3 / 2) (3 * X) := by
    have := ((hψi.sub (hlin.intervalIntegrable _ _)).add (hzc.intervalIntegrable)).sub hE1i
    refine this.congr (fun x hx => ?_)
    rw [uIoc_of_le hab] at hx
    rw [hdec' x ⟨hx.1.le, hx.2⟩]; ring
  have hm : ∀ g : ℝ → ℂ, IntervalIntegrable g volume (3 / 2) (3 * X) →
      IntervalIntegrable (fun x => f' x * g x) volume (3 / 2) (3 * X) :=
    fun g hg => hg.continuousOn_mul hf'c.continuousOn
  -- the decomposition of `∫ f' ψ`
  have hsplit : ∫ x in (3 / 2 : ℝ)..(3 * X), f' x * ψ x =
      (∫ x in (3 / 2 : ℝ)..(3 * X), f' x * (E0' * (x : ℂ))) -
        (∫ x in (3 / 2 : ℝ)..(3 * X), f' x * zt x) +
        (∫ x in (3 / 2 : ℝ)..(3 * X), f' x * E1 x) +
        (∫ x in (3 / 2 : ℝ)..(3 * X), f' x * E2 x T) := by
    rw [← intervalIntegral.integral_sub (hm _ (hlin.intervalIntegrable _ _)) (hm _ hzc.intervalIntegrable),
      ← intervalIntegral.integral_add (((hm _ (hlin.intervalIntegrable _ _)).sub
        (hm _ hzc.intervalIntegrable))) (hm _ hE1i),
      ← intervalIntegral.integral_add ((((hm _ (hlin.intervalIntegrable _ _)).sub
        (hm _ hzc.intervalIntegrable))).add (hm _ hE1i)) (hm _ hE2i)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    simp only [hdec' x hx]; ring
  have hlinI : ∫ x in (3 / 2 : ℝ)..(3 * X), f' x * (E0' * (x : ℂ)) = -(E0' * Mw A X ξ 1) := by
    have := int_deriv_cpow (ξ := ξ) h1 (by norm_num : (0 : ℝ) < 3 / 2) (by linarith) 1
    simp only [Complex.cpow_one, one_mul] at this
    rw [← hf'] at this
    rw [show -(E0' * Mw A X ξ 1) = E0' * -Mw A X ξ 1 by ring, ← this,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro x _; simp only; ring
  have hzI : ∫ x in (3 / 2 : ℝ)..(3 * X), f' x * zt x = -∑ ρ ∈ Z, (mult χ ρ : ℂ) * Mw A X ξ ρ := by
    have hterm : ∀ ρ ∈ Z, IntervalIntegrable (fun x => f' x * (((mult χ ρ : ℝ) : ℂ) * (x : ℂ) ^ ρ / ρ))
        volume (3 / 2) (3 * X) := by
      intro ρ _
      apply hm
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      intro x hx
      have hx0 : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr (by linarith [hx.1])
      exact ((continuousAt_const.mul ((continuous_ofReal.continuousAt).cpow continuousAt_const
        hx0)).div_const _).continuousWithinAt
    simp only [hzt, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum hterm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    have hρ0 : ρ ≠ 0 := fun h => by have := hρ.1.1; rw [h, zero_re] at this; exact lt_irrefl _ this
    have := int_deriv_cpow (ξ := ξ) h1 (by norm_num : (0 : ℝ) < 3 / 2) (by linarith) ρ
    have e1 : ∫ x in (3 / 2 : ℝ)..(3 * X), f' x * (((mult χ ρ : ℝ) : ℂ) * (x : ℂ) ^ ρ / ρ) =
        ((mult χ ρ : ℝ) : ℂ) / ρ * ∫ x in (3 / 2 : ℝ)..(3 * X), f' x * (x : ℂ) ^ ρ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro x _; simp only; ring
    rw [e1, hf', this]
    field_simp
    push_cast; ring
  have hS := abel_Sw (ξ := ξ) hX h1 χ
  rw [← hf', ← hψ, hsplit, hlinI, hzI] at hS
  have hfin : Sw A X ξ χ - ((if r = 1 then Mw A X ξ 1 else 0) - ∑ ρ ∈ Z, (mult χ ρ : ℂ) * Mw A X ξ ρ) =
      -(∫ x in (3 / 2 : ℝ)..(3 * X), f' x * E1 x) - ∫ x in (3 / 2 : ℝ)..(3 * X), f' x * E2 x T := by
    rw [hS]
    have : (if r = 1 then Mw A X ξ 1 else 0) = E0' * Mw A X ξ 1 := by
      simp only [hE0']; split_ifs <;> simp
    rw [this]; ring
  rw [hfin]
  -- the two remainders
  have hb1 := (stieltjes_bv hab (fw_hasDeriv A X ξ) hf'c
    (fw_eq_zero h1 (Or.inl (by linarith))) (fw_eq_zero h1 (Or.inr (by linarith)))
    (fun x _ => fw_norm_le A X ξ x) hV hvar).2
  have hb2 : ‖∫ x in (3 / 2 : ℝ)..(3 * X), f' x * E2 x T‖ ≤ D * ∫ x in (3 / 2 : ℝ)..(3 * X), ‖E2 x T‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab (hm _ hE2i).norm (hE2i.norm.const_mul D)
    intro x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hD x hx) (norm_nonneg _)
  calc _ ≤ ‖∫ x in (3 / 2 : ℝ)..(3 * X), f' x * E1 x‖ + ‖∫ x in (3 / 2 : ℝ)..(3 * X), f' x * E2 x T‖ := by
        rw [sub_eq_add_neg, ← neg_add]; rw [norm_neg]; exact norm_add_le _ _
    _ ≤ 2 * 1 * V + D * ∫ x in (3 / 2 : ℝ)..(3 * X), ‖E2 x T‖ := add_le_add hb1 hb2
    _ = _ := by ring


/-! ### Part C: summability of the zero sum (any `X > 0`; scale `V ≤ min(X, X₁)`) -/

theorem wc_symB_le (A X V : ℝ) (h1 : 0 < X1 A X) (hV : 0 < V) (hVX1 : V ≤ X1 A X) :
    SymB Cw 1 V (fun x => (wc A X x : ℂ)) := by
  refine ⟨(wc_symB A X h1).1, fun j x => ((wc_symB A X h1).2 j x).trans ?_⟩
  exact div_le_div_of_nonneg_left (by have := Cw_nonneg j; positivity) (pow_pos hV _)
    (pow_le_pow_left₀ hV.le hVX1 _)

theorem f0_symB_le (A X V : ℝ) (hX : 0 < X) (h1 : 0 < X1 A X) (hV : 0 < V) (hVX : V ≤ X)
    (hVX1 : V ≤ X1 A X) :
    SymB PwPow (1 * X ^ (-1 / 2 : ℝ)) V
      ((fun x => (wc A X x : ℂ)) * (fun x => ((x ^ (-1 / 2 : ℝ) : ℝ) : ℂ))) := by
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ => x ^ (-1 / 2 : ℝ)) (Ioi 0) :=
    fun x hx => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt
  refine SymB.mul_on (wc_symB_le A X V h1 hV hVX1) (wc_tsupport A X h1) isOpen_Ioi
    (fun x hx => mem_Ioi.mpr (lt_of_lt_of_le hX hx.1))
    (ofRealCLM.contDiff.comp_contDiffOn hc) (fun j x hx => ?_) Cw_nonneg (fun j => abs_nonneg _)
    zero_le_one (Real.rpow_nonneg hX.le _) hV
  have hx0 : 0 < x := lt_of_lt_of_le hX hx.1
  refine (norm_iteratedDeriv_ofReal_le j (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx0))).trans
    ((rpow_deriv_bound hX hx j).trans ?_)
  have hCr : 0 ≤ Cr j := abs_nonneg _
  exact div_le_div_of_nonneg_left (mul_nonneg hCr (Real.rpow_nonneg hX.le _)) (pow_pos hV _)
    (pow_le_pow_left₀ hV.le hVX _)

/-- `zero_bound` with the smoothness scale `V ≤ min(X, X₁)` in place of `X₁` (no `X₁ ≤ X`). -/
theorem zero_bound_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A X ξ γ N V : ℝ, 0 < X → 0 < X1 A X →
    0 < V → V ≤ X → V ≤ X1 A X → ξ ≠ 0 → 0 < N → |γ| ≤ N → |2 * π * ξ| ≤ 4 * π * N / X →
    (∀ x ∈ Icc X (2 * X), N / 4 ≤ |2 * π * ξ * x + γ|) →
    ‖Mw A X ξ (1 / 2 + γ * I)‖ ≤ C * X * X ^ (-1 / 2 : ℝ) * (X / (N * V)) ^ k := by
  refine ⟨5 / 2 * ((nxt Cpsi)^[k] PwPow 0),
    mul_nonneg (by norm_num) (iter_nxt_nonneg Cpsi_nonneg k PwPow PwPow_nonneg 0), ?_⟩
  intro A X ξ γ N V hX h1 hV hVX hVX1 hξ hN hγ hc hD
  set c := 2 * π * ξ with hcdef
  have hc0 : c ≠ 0 := by rw [hcdef]; positivity
  set f0 : ℝ → ℂ := (fun x => (wc A X x : ℂ)) * (fun x => ((x ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) with hf0
  set θ : ℝ → ℝ := fun x => c * x + γ * Real.log x with hθdef
  have hint : Mw A X ξ (1 / 2 + γ * I) = ∫ x in Ioi (0 : ℝ), f0 x * exp ((θ x : ℂ) * I) := by
    unfold Mw
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := hx
    simp only [hf0, hθdef, Pi.mul_apply]
    rw [cpow_half_line hx0]
    unfold e
    have : ((c * x + γ * Real.log x : ℝ) : ℂ) * I =
        2 * π * I * (ξ * x : ℝ) + ((γ * Real.log x : ℝ) : ℂ) * I := by
      rw [hcdef]; push_cast; ring
    rw [this, Complex.exp_add]; ring
  have hsupp0 : tsupport f0 ⊆ Icc X (2 * X) :=
    (tsupport_mul_subset_left).trans (wc_tsupport A X h1)
  rw [hint, integral_Ioi_eq _ hX (fun x hx => by
    have : f0 x = 0 := image_eq_zero_of_notMem_tsupport (f := f0) (fun h => hx (hsupp0 h))
    rw [this, zero_mul])]
  have hab : X / 2 ≤ 3 * X := by linarith
  have hθ : ∀ x ∈ uIcc (X / 2) (3 * X), HasDerivAt θ (c + γ * x⁻¹) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have := ((hasDerivAt_id x).const_mul c).fun_add ((Real.hasDerivAt_log hx0).const_mul γ)
    simp only [id, mul_one] at this
    exact this
  have hθc : ContinuousOn (fun x => c + γ * x⁻¹) (uIcc (X / 2) (3 * X)) := by
    rw [uIcc_of_le hab]
    exact continuousOn_const.add (continuousOn_const.mul (continuousOn_inv₀.mono
      (fun x hx => by simp only [mem_compl_iff, mem_singleton_iff]; linarith [hx.1])))
  set S : Set ℝ := {x | c * x + γ ≠ 0} with hSdef
  have hSo : IsOpen S := isOpen_ne_fun (by fun_prop) continuous_const
  have hKS : Icc X (2 * X) ⊆ S := fun x hx => by
    have := hD x hx
    have : 0 < |c * x + γ| := lt_of_lt_of_le (by positivity) this
    exact abs_pos.mp this
  have hpsiC : ContDiffOn ℝ (⊤ : ℕ∞) (psiF c γ) S := by
    unfold psiF
    exact contDiffOn_const.add (contDiffOn_const.mul
      ((contDiff_const.mul contDiff_id |>.add contDiff_const).contDiffOn.inv (fun x hx => hx)))
  have hψb : ∀ j, ∀ x ∈ Icc X (2 * X),
      ‖iteratedDeriv j (fun y => (psiF c γ y : ℂ)) x‖ ≤ Cpsi j * (X / N) / V ^ j := by
    intro j x hx
    refine (norm_iteratedDeriv_ofReal_le j (hpsiC.contDiffAt (hSo.mem_nhds (hKS hx)))).trans
      ((psiF_bound hX hN hc0 hγ hc hx (hD x hx) j).trans ?_)
    exact div_le_div_of_nonneg_left (mul_nonneg (Cpsi_nonneg j) (by positivity)) (pow_pos hV _)
      (pow_le_pow_left₀ hV.le hVX _)
  have hψθ : ∀ x ∈ Icc X (2 * X), (fun y => (psiF c γ y : ℂ)) x * ((c + γ * x⁻¹ : ℝ) : ℂ) = 1 := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hne : c * x + γ ≠ 0 := hKS hx
    simp only
    rw [← ofReal_mul, ofReal_eq_one]
    unfold psiF
    field_simp
    ring
  have key := nonstat hab hθ hθc (K := Icc X (2 * X)) (fun h => by linarith [h.1])
    (fun h => by linarith [h.2]) hSo hKS
    ((ofRealCLM.contDiff.comp_contDiffOn hpsiC)) hψb hψθ Cpsi_nonneg (by positivity) hV k PwPow _ f0
    (f0_symB_le A X V hX h1 hV hVX hVX1) hsupp0 PwPow_nonneg (by positivity)
  refine key.trans (le_of_eq ?_)
  field_simp
  ring

open H4P.HL.D.G11A in
/-- **Summability of the zero sum** (GRH + local count; any `X > 0`, `ξ ≠ 0`). -/
theorem zsum_summable (hGRH : Inputs.DirichletGRH) (hR : Inputs.RvM_LocalCount) {A X ξ : ℝ}
    (hX : 0 < X) (h1 : 0 < X1 A X) (hξ : ξ ≠ 0) {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) : Summable (fun ρ : NTZ χ => (mult χ ρ : ℂ) * Mw A X ξ ρ) := by
  obtain ⟨Cz, hCz0, hCz⟩ := zero_bound_le 12
  obtain ⟨Ct, -, hCt⟩ := zero_tail hR
  have hb := (hCt r χ hχ 1 le_rfl).1
  set V := min X (X1 A X) with hVdef
  have hV : 0 < V := lt_min hX h1
  have hpi := Real.pi_gt_three
  set R := 8 * π * |ξ| * X + 1 with hRdef
  set K := Cz * X * X ^ (-1 / 2 : ℝ) * (X / V) ^ 12 * 2 ^ 12 with hK
  refine Summable.of_norm_bounded_eventually (hb.mul_left K) ?_
  rw [Filter.eventually_cofinite]
  have hfin : (Zle χ R).Finite := Zle_finite hR χ hχ (by positivity)
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  intro ρ hρ
  simp only [mem_ofPred_eq, not_le] at hρ
  simp only [mem_preimage]
  refine ⟨ρ.2, ?_⟩
  by_contra hγR
  push Not at hγR
  refine absurd hρ (not_lt.mpr ?_)
  have hN := ρ.2
  set γ := (ρ : ℂ).im with hγ
  have hre : (ρ : ℂ).re = 1 / 2 :=
    H4P.HL.C2.harvest.GRHForms.primitiveZerosOnLine_of_specGRH hGRH r χ hχ ρ hN.1 hN.2.1 hN.2.2
  have hρeq : (ρ : ℂ) = 1 / 2 + (γ : ℂ) * I :=
    Complex.ext (by norm_num [hre]) (by norm_num [hγ])
  have hγ1 : 1 ≤ |γ| := by
    have : 0 ≤ 8 * π * |ξ| * X := by positivity
    linarith
  have hγ0 : 0 < |γ| := by linarith
  have hξX : 8 * π * |ξ| * X ≤ |γ| := by linarith
  have hc : |2 * π * ξ| ≤ 4 * π * |γ| / X := by
    rw [le_div_iff₀ hX, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [abs_nonneg ξ]
  have hD : ∀ x ∈ Icc X (2 * X), |γ| / 4 ≤ |2 * π * ξ * x + γ| := by
    intro x hx
    have h1' : |2 * π * ξ * x| ≤ 4 * π * |ξ| * X := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
        abs_of_pos (by linarith [hx.1] : (0 : ℝ) < x)]
      have := mul_le_mul_of_nonneg_left hx.2 (by positivity : (0 : ℝ) ≤ 2 * π * |ξ|)
      linarith
    have h2 := abs_sub_abs_le_abs_sub γ (-(2 * π * ξ * x))
    rw [abs_neg, sub_neg_eq_add, add_comm] at h2
    nlinarith
  have hz := hCz A X ξ γ |γ| V hX h1 hV (min_le_left _ _) (min_le_right _ _) hξ hγ0 le_rfl hc hD
  rw [← hρeq] at hz
  rw [norm_mul, Complex.norm_natCast]
  have hinv : |γ|⁻¹ ≤ 2 * (|γ| + 1)⁻¹ := by
    rw [show 2 * (|γ| + 1)⁻¹ = ((|γ| + 1) / 2)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) (by linarith)
  have hpow : (X / (|γ| * V)) ^ 12 ≤ (X / V) ^ 12 * 2 ^ 12 * ((|γ| + 1) ^ 12)⁻¹ := by
    rw [show X / (|γ| * V) = (X / V) * |γ|⁻¹ by field_simp,
      show (X / V) ^ 12 * 2 ^ 12 * ((|γ| + 1) ^ 12)⁻¹ = ((X / V) * (2 * (|γ| + 1)⁻¹)) ^ 12 by
        rw [mul_pow, mul_pow, inv_pow]; ring]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hinv (by positivity)) _
  calc (mult χ ρ : ℝ) * ‖Mw A X ξ ρ‖
      ≤ (mult χ ρ : ℝ) * (Cz * X * X ^ (-1 / 2 : ℝ) * ((X / V) ^ 12 * 2 ^ 12 * ((|γ| + 1) ^ 12)⁻¹)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        refine hz.trans ?_
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = K * ((mult χ ρ : ℝ) * ((|γ| + 1) ^ 12)⁻¹) := by rw [hK]; ring

open H4P.HL.C3

/-- `log(3Xr) ≤ (3 + B) log X` for `X ≥ 2`, `1 ≤ r ≤ (log X)^B`. -/
lemma log3Xr_le {X B : ℝ} (hX : 2 ≤ X) (hB : 0 ≤ B) {r : ℝ} (hr1 : 1 ≤ r)
    (hr : r ≤ Real.log X ^ B) : Real.log (3 * X * r) ≤ (3 + B) * Real.log X := by
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
  have h3 : Real.log 3 ≤ 2 * Real.log X := by
    calc Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
      _ = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      _ ≤ 2 * Real.log X := by gcongr
  have hr' : Real.log r ≤ B * Real.log X := by
    calc Real.log r ≤ Real.log (Real.log X ^ B) := Real.log_le_log (by linarith) hr
      _ = B * Real.log (Real.log X) := Real.log_rpow hL _
      _ ≤ B * Real.log X := by
          apply mul_le_mul_of_nonneg_left _ hB
          have := Real.log_le_sub_one_of_pos hL; linarith
  nlinarith

open H4P.HL.D.G11A in
/-- **Node G5, PROVED** from the accepted inputs `RvM_LocalCount` and MV07 Thm 12.12 (GRH is
the hypothesis of the node). In fact `‖S_w − (1_{r=1}𝓜(1) − Σ_ρ 𝓜(ρ))‖ ≤ 2A_MV (log 3Xr)²`. -/
theorem g5_explicit (hR : Inputs.RvM_LocalCount) (hMV : Inputs.MV07.theorem_12_12) :
    G5_ExplicitFormula := by
  intro hGRH A hA
  obtain ⟨Amv, hA0, hMVc⟩ := hMV (3 / 2) (by norm_num)
  set B := expB A with hBdef
  have hB0 : 0 ≤ B := (expB_pos (by linarith : (0 : ℝ) ≤ A)).le
  refine ⟨4 * Amv * (3 + B) ^ 2, ?_⟩
  intro X hX ξ hξ _ r _ χ hχ hr
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have h1 : 0 < X1 A X := by unfold X1; have := Real.rpow_pos_of_pos hL (-A - 10); positivity
  have hsum := zsum_summable hGRH hR (by linarith) h1 hξ χ hχ
  refine ⟨hsum, ?_⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  obtain ⟨E1, E2, hdec, hvar, -, hE2int⟩ := hMVc r (by exact_mod_cast hr1) χ
  set V := Amv * Real.log (3 * X * r) ^ 2 with hV
  have hV0 : 0 ≤ V := by positivity
  have hvar' : eVariationOn E1 (Icc (3 / 2) (3 * X)) ≤ ENNReal.ofReal V := by
    have := hvar (3 * X) (by linarith)
    rwa [show 3 * X * (r : ℝ) = 3 * X * r from rfl] at this
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((fw_deriv_cont A X ξ).continuousOn (s := Icc (3 / 2 : ℝ) (3 * X)))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD (3 * X) ⟨by linarith, le_rfl⟩)
  set F : NTZ χ → ℂ := fun ρ => (mult χ ρ : ℂ) * Mw A X ξ ρ with hF
  -- the main estimate `≤ 2V`
  have hmain : ‖Sw A X ξ χ - ((if r = 1 then Mw A X ξ 1 else 0) - zsum χ A X ξ)‖ ≤ 2 * V := by
    classical
    apply le_of_forall_pos_le_add
    intro ε hε
    have ht : Filter.Tendsto (fun s : Finset (NTZ χ) => ∑ b ∈ s, F b) Filter.atTop
        (nhds (zsum χ A X ξ)) := hsum.hasSum
    obtain ⟨s0, hs0⟩ := Metric.tendsto_atTop.mp ht (ε / 2) (by positivity)
    -- the `E₂` remainder → 0
    set c := 3 * X * (r : ℝ) with hc
    have hc0 : 0 < c := by positivity
    have hlim : Filter.Tendsto (fun T : ℝ => D * (Amv * ((3 * X) ^ 2 / T * Real.log (3 * X * T * r) ^ 2)))
        Filter.atTop (nhds 0) := by
      have h0 := (Real.tendsto_pow_log_div_mul_add_atTop (1 / c) 0 2 (by positivity)).comp
        (Filter.tendsto_id.const_mul_atTop hc0)
      have h2 := (h0.const_mul (D * Amv * (3 * X) ^ 2))
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      simp only [Function.comp, id]
      rw [show 3 * X * T * (r : ℝ) = c * T by rw [hc]; ring]
      field_simp
      ring
    obtain ⟨T, hTsmall, hTbig⟩ := ((tendsto_order.1 hlim).2 (ε / 2) (by positivity)).and
      (Filter.eventually_ge_atTop (2 + ∑ ρ ∈ s0, |(ρ : ℂ).im|)) |>.exists
    have hs0n : 0 ≤ ∑ ρ ∈ s0, |(ρ : ℂ).im| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hT2 : 2 ≤ T := by linarith
    have hT0 : (0 : ℝ) ≤ T := by linarith
    have hk := key_T hR (ξ := ξ) hX h1 χ hχ E1 E2 hT2 (fun x hx => hdec x T hx hT2) hV0 hvar' hD
    have hE2 := hE2int (3 * X) T (by linarith) hT2
    set Zt := (Zle_finite hR χ hχ hT0).toFinset with hZt
    set t : Finset (NTZ χ) := Zt.subtype (· ∈ NTZ χ) with htdef
    have hst : s0 ⊆ t := by
      intro ρ hρ
      rw [htdef, Finset.mem_subtype, hZt, Set.Finite.mem_toFinset]
      refine ⟨ρ.2, ?_⟩
      have := Finset.single_le_sum (f := fun ρ : NTZ χ => |(ρ : ℂ).im|) (fun _ _ => abs_nonneg _) hρ
      linarith
    have hPt : ∑ ρ ∈ t, F ρ = ∑ ρ ∈ Zt, (mult χ ρ : ℂ) * Mw A X ξ ρ :=
      Finset.sum_subtype_of_mem (fun z => (mult χ z : ℂ) * Mw A X ξ z)
        (fun z hz => by rw [hZt, Set.Finite.mem_toFinset] at hz; exact hz.1)
    have hd := hs0 t hst
    rw [dist_eq_norm, hPt] at hd
    have hsplit : Sw A X ξ χ - ((if r = 1 then Mw A X ξ 1 else 0) - zsum χ A X ξ) =
        (Sw A X ξ χ - ((if r = 1 then Mw A X ξ 1 else 0) -
          ∑ ρ ∈ Zt, (mult χ ρ : ℂ) * Mw A X ξ ρ)) -
        (∑ ρ ∈ Zt, (mult χ ρ : ℂ) * Mw A X ξ ρ - zsum χ A X ξ) := by ring
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    have hDE : D * ∫ x in (3 / 2 : ℝ)..(3 * X), ‖E2 x T‖ ≤
        D * (Amv * ((3 * X) ^ 2 / T * Real.log (3 * X * T * r) ^ 2)) :=
      mul_le_mul_of_nonneg_left hE2 hD0
    have hTs : D * (Amv * ((3 * X) ^ 2 / T * Real.log (3 * X * T * r) ^ 2)) < ε / 2 := hTsmall
    linarith
  -- the final arithmetic
  refine hmain.trans ?_
  have hlog := log3Xr_le hX hB0 hr1 hr
  have hlog0 : 0 ≤ Real.log (3 * X * r) := Real.log_nonneg (by nlinarith)
  have hLs : Real.log X ≤ 2 * Real.sqrt X := by
    have := Real.log_le_rpow_div (x := X) (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.sqrt_eq_rpow]; linarith
  have hsq : Real.log (3 * X * r) ^ 2 ≤ (3 + B) ^ 2 * Real.log X ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hlog0 hlog 2
  have hL2 : Real.log X ^ 2 ≤ 2 * Real.sqrt X * Real.log X := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hLs hL.le
  calc 2 * V = 2 * Amv * Real.log (3 * X * r) ^ 2 := by rw [hV]; ring
    _ ≤ 2 * Amv * ((3 + B) ^ 2 * Real.log X ^ 2) := by gcongr
    _ ≤ 2 * Amv * ((3 + B) ^ 2 * (2 * Real.sqrt X * Real.log X)) := by gcongr
    _ = 4 * Amv * (3 + B) ^ 2 * Real.sqrt X * Real.log X := by ring

end H4P.HL.D.Case1.G5E

namespace H4P.HL.D.Case1

/-- **Case 1 of `lem:grh-L2` from GRH, the accepted inputs and the open node G7** (G5 proved
here; G6, G8, G9 proved earlier). -/
theorem case1_of_grh_G7 (hGRH : Inputs.DirichletGRH) (hR : Inputs.RvM_LocalCount)
    (hMV : H4P.HL.D.Inputs.MV07.theorem_12_12) (h7 : G7_StationaryPhase) : C3.Case1 :=
  case1_of_grh_G57 hGRH hR (G5E.g5_explicit hR hMV) h7

end H4P.HL.D.Case1

namespace H4P.HL.D

/-- **G0 from the accepted inputs and the open children G7 and `LiftMeanSquare`.** -/
theorem grhL2_of_nodes_G7 (hR : Case1.Inputs.RvM_LocalCount) (hMV : Inputs.MV07.theorem_12_12)
    (h7 : Inputs.DirichletGRH → Case1.G7_StationaryPhase)
    (hL : Inputs.DirichletGRH → Case2.LiftMeanSquare) :
    H4P.HL.C2.Stmt.GrhL2 :=
  grhL2_of_nodes_G57 hR (fun _ => Case1.G5E.g5_explicit hR hMV) h7 hL

end H4P.HL.D

#print axioms H4P.HL.D.Case1.G5E.stieltjes_bv
#print axioms H4P.HL.D.Case1.G5E.key_T
#print axioms H4P.HL.D.Case1.G5E.zsum_summable
#print axioms H4P.HL.D.Case1.G5E.g5_explicit
#print axioms H4P.HL.D.Case1.case1_of_grh_G7
#print axioms H4P.HL.D.grhL2_of_nodes_G7
