import DigitSums.H1.SH.MellinGConv

/-!
# L¹ modulus and total variation of the mollified step function (Q13191, R2, step 4)

For `g` piecewise constant (`PwConst g D`, `|g| ≤ 1`) and `G = g * k_Δ`:
`∫_0^1 ‖g(u+h) - g(u)‖ du ≤ 2 |D| h` (`0 < h ≤ 1/4`), hence
`∫_a^{a+1} ‖G(y+h) - G(y)‖ dy ≤ 2|D| h` and `∫_a^{a+1} ‖G'(y)‖ dy ≤ 2|D|`.
-/
open MeasureTheory Complex Set Filter Topology
open scoped ContDiff

noncomputable section
namespace DigitSums.H1.SH.MellinG
open DigitSums.H1.ShellClean (AdmPhi kerD smoothG PwConst)

lemma pointwise_diff_abs {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {h : ℝ} (hh0 : 0 < h)
    (hh : h ≤ 1 / 4) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ‖g (u + h) - g u‖ ≤ 2 * ∑ d ∈ D, ((Set.Icc (d - h) d).indicator (fun _ => (1:ℝ)) u +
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
    positivity


lemma bound2 {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) (u h : ℝ) : ‖g (u + h) - g u‖ ≤ 2 := by
  calc ‖g (u + h) - g u‖ ≤ ‖g (u + h)‖ + ‖g u‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (hg.bound _) (hg.bound _)
    _ = 2 := by norm_num

lemma integral_diff_abs_le {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {h : ℝ} (hh0 : 0 < h)
    (hh : h ≤ 1 / 4) :
    ∫ u in (0:ℝ)..1, ‖g (u + h) - g u‖ ≤ 2 * D.card * h := by
  have hmeasF : Measurable (fun u => g (u + h) - g u) :=
    (hg.meas.comp (measurable_add_const h)).sub hg.meas
  have hint1 : IntervalIntegrable (fun u => ‖g (u + h) - g u‖) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono' (integrable_const (2:ℝ)) hmeasF.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact bound2 hg u h
  have hindI : ∀ a b : ℝ, IntervalIntegrable ((Set.Icc a b).indicator (fun _ => (1:ℝ)))
      volume 0 1 := by
    intro a b
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrable_const (1:ℝ)).indicator measurableSet_Icc
  have hint2 : IntervalIntegrable (fun u => 2 * ∑ d ∈ D, ((Set.Icc (d - h) d).indicator
      (fun _ => (1:ℝ)) u + (Set.Icc (d + 1 - h) (d + 1)).indicator (fun _ => (1:ℝ)) u))
      volume 0 1 := by
    apply IntervalIntegrable.const_mul
    have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := 1) D
      (f := fun d u => (Set.Icc (d - h) d).indicator (fun _ => (1:ℝ)) u +
        (Set.Icc (d + 1 - h) (d + 1)).indicator (fun _ => (1:ℝ)) u)
      (fun d _ => (hindI _ _).add (hindI _ _))
    convert this using 1
    ext u; simp [Finset.sum_apply]
  calc ∫ u in (0:ℝ)..1, ‖g (u + h) - g u‖
      ≤ ∫ u in (0:ℝ)..1, 2 * ∑ d ∈ D, ((Set.Icc (d - h) d).indicator (fun _ => (1:ℝ)) u +
          (Set.Icc (d + 1 - h) (d + 1)).indicator (fun _ => (1:ℝ)) u) :=
        intervalIntegral.integral_mono_on zero_le_one hint1 hint2
          (fun u hu => pointwise_diff_abs hg hh0 hh hu)
    _ = 2 * ∑ d ∈ D, ((∫ u in (0:ℝ)..1, (Set.Icc (d - h) d).indicator (fun _ => (1:ℝ)) u) +
          ∫ u in (0:ℝ)..1, (Set.Icc (d + 1 - h) (d + 1)).indicator (fun _ => (1:ℝ)) u) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
          (fun d _ => (hindI _ _).add (hindI _ _))]
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        exact intervalIntegral.integral_add (hindI _ _) (hindI _ _)
    _ ≤ 2 * ∑ _d ∈ D, h := by
        gcongr with d hd
        exact le_trans (add_le_add (DigitSums.H1.ShellClean.integral_indicator_Icc _ _)
          (DigitSums.H1.ShellClean.integral_indicator_Icc _ _))
          (DigitSums.H1.ShellClean.pair_le (hg.mem d hd) hh0 hh)
    _ = 2 * D.card * h := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Same over any unit interval (periodicity). -/
lemma integral_diff_abs_le_shift {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {h : ℝ} (hh0 : 0 < h)
    (hh : h ≤ 1 / 4) (a : ℝ) :
    ∫ u in a..a + 1, ‖g (u + h) - g u‖ ≤ 2 * D.card * h := by
  have hper : Function.Periodic (fun u => ‖g (u + h) - g u‖) 1 := by
    intro u
    simp only
    rw [show u + 1 + h = (u + h) + 1 by ring, hg.periodic (u + h), hg.periodic u]
  have := hper.intervalIntegral_add_eq a 0
  rw [zero_add] at this
  rw [this]
  exact integral_diff_abs_le hg hh0 hh


lemma norm_smoothG_diff_le {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {φ : ℝ → ℝ}
    (hφ : AdmPhi φ) {Δ : ℝ} (hΔ : 0 < Δ) (h y : ℝ) :
    ‖smoothG g φ Δ (y + h) - smoothG g φ Δ y‖ ≤
      ∫ v, ‖g (y - v + h) - g (y - v)‖ * kerD φ Δ v := by
  have hk := hφ.kerD_integrable hΔ
  have hkn := hφ.kerD_nonneg hΔ
  have hI : ∀ z, Integrable (fun v => g (z - v) * (kerD φ Δ v : ℂ)) := by
    intro z
    refine Integrable.mono' (hk) ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact ((hg.meas.comp (measurable_const.sub measurable_id)).mul
        (Complex.measurable_ofReal.comp hφ.kerD_continuous.measurable)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hkn v)]
      exact mul_le_of_le_one_left (hkn v) (hg.bound _)
  unfold smoothG
  rw [← integral_sub (hI (y + h)) (hI y)]
  have e1 : ∀ v, g (y + h - v) * (kerD φ Δ v : ℂ) - g (y - v) * (kerD φ Δ v : ℂ) =
      ((g (y - v + h) - g (y - v)) * (kerD φ Δ v : ℂ)) := by
    intro v
    rw [show y + h - v = y - v + h by ring]; ring
  simp_rw [e1]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hkn v)]


theorem integral_smoothG_diff_le {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {φ : ℝ → ℝ}
    (hφ : AdmPhi φ) {Δ : ℝ} (hΔ : 0 < Δ) {h : ℝ} (hh0 : 0 < h) (hh : h ≤ 1 / 4) (a : ℝ) :
    ∫ y in a..a + 1, ‖smoothG g φ Δ (y + h) - smoothG g φ Δ y‖ ≤ 2 * D.card * h := by
  have hk := hφ.kerD_integrable hΔ
  have hkn := hφ.kerD_nonneg hΔ
  set f : ℝ → ℝ → ℝ := fun y v => ‖g (y - v + h) - g (y - v)‖ * kerD φ Δ v with hf
  set μ : Measure ℝ := volume.restrict (Set.Ioc a (a + 1)) with hμ
  haveI : IsFiniteMeasure μ := by
    rw [hμ]; exact ⟨by simp⟩
  have hmeas : Measurable (Function.uncurry f) := by
    have h1 : Measurable (fun p : ℝ × ℝ => g (p.1 - p.2 + h) - g (p.1 - p.2)) :=
      (hg.meas.comp ((measurable_fst.sub measurable_snd).add_const h)).sub
        (hg.meas.comp (measurable_fst.sub measurable_snd))
    exact h1.norm.mul (hφ.kerD_continuous.measurable.comp measurable_snd)
  have hint : Integrable (Function.uncurry f) (μ.prod volume) := by
    have hb : Integrable (fun p : ℝ × ℝ => (2 : ℝ) * kerD φ Δ p.2) (μ.prod volume) := by
      have := (integrable_const (2 : ℝ) (μ := μ)).mul_prod hk
      simpa using this
    refine hb.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, hf]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hkn _))]
    exact mul_le_mul_of_nonneg_right (bound2 hg _ _ |>.trans (le_of_eq rfl)) (hkn _)
  have hswap := integral_integral_swap hint
  have hGc : Continuous (smoothG g φ Δ) := by
    rw [smoothG_eq_convC]
    exact (contDiff_convC (g := g) (κ := kC φ Δ)
      ((locallyIntegrable_const (1 : ℂ)).mono hg.meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => by simpa using hg.bound w))
      (contDiff_kC hφ Δ) (hasCompactSupport_kC hφ hΔ)).continuous
  have hLHS : IntervalIntegrable (fun y => ‖smoothG g φ Δ (y + h) - smoothG g φ Δ y‖) volume a (a + 1) :=
    (((hGc.comp (continuous_id.add continuous_const)).sub hGc).norm).intervalIntegrable _ _
  have hRHS : Integrable (fun y => ∫ v, f y v) μ := hint.integral_prod_left
  calc ∫ y in a..a + 1, ‖smoothG g φ Δ (y + h) - smoothG g φ Δ y‖
      ≤ ∫ y in a..a + 1, ∫ v, f y v := by
        refine intervalIntegral.integral_mono_on (by linarith) hLHS ?_ (fun y _ => ?_)
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hRHS
        · exact norm_smoothG_diff_le hg hφ hΔ h y
    _ = ∫ y, ∫ v, f y v ∂volume ∂μ := by
        rw [intervalIntegral.integral_of_le (by linarith)]
    _ = ∫ v, ∫ y, f y v ∂μ := hswap
    _ ≤ ∫ v, (2 * D.card * h) * kerD φ Δ v := by
        refine integral_mono hint.integral_prod_right (hk.const_mul _) (fun v => ?_)
        simp only [hf, hμ]
        rw [integral_mul_const, ← intervalIntegral.integral_of_le (by linarith)]
        have hsub : ∫ y in a..a + 1, ‖g (y - v + h) - g (y - v)‖ =
            ∫ s in a - v..a + 1 - v, ‖g (s + h) - g s‖ := by
          rw [intervalIntegral.integral_comp_sub_right (fun s => ‖g (s + h) - g s‖) v]
        rw [hsub, show a + 1 - v = (a - v) + 1 by ring]
        exact mul_le_mul_of_nonneg_right (integral_diff_abs_le_shift hg hh0 hh (a - v)) (hkn v)
    _ = 2 * D.card * h := by rw [integral_const_mul, hφ.kerD_integral hΔ, mul_one]


lemma contDiff_smoothG {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {φ : ℝ → ℝ}
    (hφ : AdmPhi φ) {Δ : ℝ} (hΔ : 0 < Δ) : ContDiff ℝ ∞ (smoothG g φ Δ) := by
  rw [smoothG_eq_convC]
  exact contDiff_convC ((locallyIntegrable_const (1 : ℂ)).mono hg.meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => by simpa using hg.bound w))
      (contDiff_kC hφ Δ) (hasCompactSupport_kC hφ hΔ)

/-- **Total variation of the mollified step function over a unit interval**:
`∫_a^{a+1} ‖G'(y)‖ dy ≤ 2 |D|`. -/
theorem integral_deriv_smoothG_le {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {φ : ℝ → ℝ}
    (hφ : AdmPhi φ) {Δ : ℝ} (hΔ : 0 < Δ) (a : ℝ) :
    ∫ y in a..a + 1, ‖deriv (smoothG g φ Δ) y‖ ≤ 2 * D.card := by
  set G := smoothG g φ Δ with hG
  have hGs : ContDiff ℝ ∞ G := contDiff_smoothG hg hφ hΔ
  have hGd : Differentiable ℝ G := hGs.differentiable (by simp)
  set M : ℝ := Pn φ 1 * Δ⁻¹ ^ 1 with hM
  have hbd : ∀ y, ‖deriv G y‖ ≤ M := by
    intro y
    have := norm_iteratedDeriv_smoothG_le hg.meas hg.bound hφ hΔ 1 y
    rwa [iteratedDeriv_one] at this
  have hlip : ∀ y h : ℝ, ‖G (y + h) - G y‖ ≤ M * |h| := by
    intro y h
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := G) (s := Set.univ) (C := M)
      (fun x _ => hGd.differentiableAt) (fun x _ => hbd x) convex_univ (Set.mem_univ y)
      (Set.mem_univ (y + h))
    simpa using this
  have hcont : Continuous (deriv G) := hGs.continuous_deriv (by simp)
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := a) (b := a + 1) (l := 𝓝[>] (0:ℝ))
    (F := fun h y => ‖G (y + h) - G y‖ / h) (f := fun y => ‖deriv G y‖) (bound := fun _ => M)
    (Filter.Eventually.of_forall fun h => by
      exact ((((hGs.continuous.comp (continuous_id.add continuous_const)).sub hGs.continuous).norm).div_const
        h).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with h hh
      refine Filter.Eventually.of_forall fun y _ => ?_
      have hh' : (0:ℝ) < h := hh
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hh']
      have := hlip y h
      rw [abs_of_pos hh'] at this
      linarith)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun y _ => by
      have h1 := (hGd y).hasDerivAt.tendsto_slope_zero_right
      have h2 : Tendsto (fun h : ℝ => ‖h⁻¹ • (G (y + h) - G y)‖) (𝓝[>] 0) (𝓝 ‖deriv G y‖) :=
        h1.norm
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : (0:ℝ) < h := hh
      simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh']
      rw [div_eq_inv_mul])
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 / 4 by norm_num)] with h hh
  have hh0 : 0 < h := hh.1
  have := integral_smoothG_diff_le hg hφ hΔ hh0 hh.2.le a
  rw [intervalIntegral.integral_div, div_le_iff₀ hh0]
  linarith

end DigitSums.H1.SH.MellinG
