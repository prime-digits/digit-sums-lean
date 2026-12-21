import DigitSums.H1.SH.MellinGR1Half2
import DigitSums.H1.SH.Defs

/-!
# Q13277, part 8: Fact A for bounded-variation windows

`mellin_dyadic_l2_bv`: as `mellin_dyadic_l2` but for any integrable `Φ`, `|Φ| ≤ 1`, supported in
`[a, a+L]`, with `∫ |Φ(u+h) - Φ(u)| du ≤ V h` (total variation `≤ V`; the smooth window `w_I`
times the smoothed digit weight `G_Δ(log_b ·)` has this form): shell bound `π² V / T`.
-/
open MeasureTheory Complex
open scoped Convolution
noncomputable section
namespace DigitSums.H1.SH.R1Half

lemma sq_le_L' {Φ : ℝ → ℂ} (hint : Integrable Φ) (hb : ∀ u, ‖Φ u‖ ≤ 1) {a L : ℝ} (hL : 0 ≤ L)
    (hsupp : ∀ u, u ∉ Set.Icc a (a + L) → Φ u = 0) : ∫ u, ‖Φ u‖ ^ 2 ≤ L := by
  have hind : Integrable ((Set.Icc a (a + L)).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  calc ∫ u, ‖Φ u‖ ^ 2 ≤ ∫ u, (Set.Icc a (a + L)).indicator (fun _ => (1 : ℝ)) u := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => by positivity) hind
          (Filter.Eventually.of_forall fun u => ?_)
        by_cases hu : u ∈ Set.Icc a (a + L)
        · rw [Set.indicator_of_mem hu]
          have := hb u; nlinarith [norm_nonneg (Φ u)]
        · rw [Set.indicator_of_notMem hu]; show ‖Φ u‖ ^ 2 ≤ 0; rw [hsupp u hu]; simp
    _ = L := by rw [integral_indicator_const _ measurableSet_Icc]; simp [Measure.real, hL]

set_option maxHeartbeats 1600000 in
theorem mellin_dyadic_l2_bv {Φ : ℝ → ℂ} (hint : Integrable Φ) (hb : ∀ u, ‖Φ u‖ ≤ 1)
    {a L : ℝ} (hL : 0 ≤ L) (hsupp : ∀ u, u ∉ Set.Icc a (a + L) → Φ u = 0)
    (V : ℝ) (hV : ∀ h : ℝ, 0 < h → ∫ u, ‖Φ (u + h) - Φ u‖ ≤ V * h) :
    (∀ B : ℝ, ∫ t in Set.Icc (-B) B, ‖ft Φ t‖ ^ 2 ≤ 2 * Real.pi * L) ∧
    ∀ T : ℝ, 0 < T → ∫ t in {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T}, ‖ft Φ t‖ ^ 2
      ≤ Real.pi ^ 2 * V / T := by
  have hftc := ft_continuous hint
  refine ⟨fun B => (plancherel_window hint hb B).trans ?_, fun T hT => ?_⟩
  · exact mul_le_mul_of_nonneg_left (sq_le_L' hint hb hL hsupp) (by positivity)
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
  have hdiff : ∫ u, ‖Φ (u + h) - Φ u‖ ^ 2 ≤ 2 * (V * h) := by
    have hΔn : Integrable (fun u => ‖Δ u‖) := hΔint.norm
    calc ∫ u, ‖Φ (u + h) - Φ u‖ ^ 2 ≤ ∫ u, 2 * ‖Φ (u + h) - Φ u‖ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => by positivity) (hΔn.const_mul 2)
            (Filter.Eventually.of_forall fun u => by
              have := hΔb u; simp only [hΔ] at this
              nlinarith [norm_nonneg (Φ (u + h) - Φ u)])
      _ = 2 * ∫ u, ‖Φ (u + h) - Φ u‖ := by rw [integral_const_mul]
      _ ≤ 2 * (V * h) := mul_le_mul_of_nonneg_left (hV h hh0) (by norm_num)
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
    _ ≤ Real.pi ^ 2 * V / T := by
        have h4 : ∫ t in Set.Icc (-(2 * T)) (2 * T), ‖ft Δ t‖ ^ 2
            ≤ 4 * (2 * Real.pi * ((1 / 4) * ∫ u, ‖Δ u‖ ^ 2)) := by
          have := hwin; linarith
        have h5 : ∫ u, ‖Δ u‖ ^ 2 ≤ 2 * (V * h) := hdiff
        have : 1 / 2 * ∫ t in Set.Icc (-(2 * T)) (2 * T), ‖ft Δ t‖ ^ 2
            ≤ 1 / 2 * (4 * (2 * Real.pi * ((1 / 4) * (2 * (V * h))))) := by
          refine mul_le_mul_of_nonneg_left (h4.trans ?_) (by norm_num)
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left h5 (by norm_num)
        refine this.trans (le_of_eq ?_)
        rw [hh]; field_simp

/-- **Mellin = Fourier on the multiplicative line**: `F̃(t) = ∫_0^∞ F(x) x^{it-1} dx = ft (F ∘ exp) (t)`. -/
theorem mellinT_eq_ft (F : ℝ → ℂ) (t : ℝ) : DigitSums.H1.SH.mellinT F t = ft (fun u => F (Real.exp u)) t := by
  unfold DigitSums.H1.SH.mellinT mellin ft
  rw [← integral_comp_exp (fun y : ℝ => (y : ℂ) ^ ((t : ℂ) * I - 1) • F y)]
  congr 1; ext u
  have h1 : ((Real.exp u : ℝ) : ℂ) ^ ((t : ℂ) * I - 1) = cexp (u * ((t : ℂ) * I - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne')]
    congr 1
    rw [← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
  have h2 : (Real.exp u : ℂ) * cexp (u * ((t : ℂ) * I - 1)) = cexp (I * t * u) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; ring
  simp only [smul_eq_mul, h1, Complex.real_smul]
  rw [← mul_assoc, h2, mul_comm]

end DigitSums.H1.SH.R1Half

#print axioms DigitSums.H1.SH.R1Half.mellin_dyadic_l2_bv
#print axioms DigitSums.H1.SH.R1Half.mellinT_eq_ft
