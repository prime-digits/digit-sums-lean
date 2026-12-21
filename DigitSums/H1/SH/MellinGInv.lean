import DigitSums.H1.SH.MellinGPart

/-!
# Mellin transform of a complex amplitude supported in `[L, U']` (Q13191, R2, step 7)

For `F(x) = ur(x) + i ui(x)` (`ur`, `ui` real, continuous, zero outside `(L, U')`):
`mellinT F t = T ur t + i T ui t`, `T u t = ∫_L^{U'} (u(x)/x) e^{i t log x} dx`; `T u` is
continuous in `t`, `|T u t| ≤ P0` if `|u| ≤ P0`, `U' ≤ 2L`; and Mellin inversion holds as soon as
`mellinT F` is integrable.
-/
open MeasureTheory Complex Set Filter Topology
open scoped ContDiff

noncomputable section
namespace DigitSums.H1.SH.MellinG
open DigitSums.H1.SH

/-- The interval form of the Mellin transform of a real amplitude. -/
def Tr (L U' : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ x in L..U', ((u x / x : ℝ) : ℂ) * Complex.exp (I * (ph 0 t x : ℂ))

/-- The complex amplitude. -/
def Fc (ur ui : ℝ → ℝ) (x : ℝ) : ℂ := (ur x : ℂ) + I * (ui x : ℂ)

lemma cpow_eq {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (x : ℂ) ^ ((t : ℂ) * I - 1) = (x : ℂ)⁻¹ * Complex.exp (I * (ph 0 t x : ℂ)) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def]
  simp only [hx0, ↓reduceIte]
  rw [← Complex.ofReal_log hx.le]
  have hxe : Complex.exp (Real.log x : ℂ) = x := by
    rw [← Complex.ofReal_exp, Real.exp_log hx]
  have hsplit : (Real.log x : ℂ) * ((t : ℂ) * I - 1) = I * (t * Real.log x) - Real.log x := by
    ring
  rw [hsplit, Complex.exp_sub, hxe]
  unfold ph
  push_cast
  rw [show I * (2 * (Real.pi : ℂ) * 0 * x + t * Real.log x) = I * (t * Real.log x) by ring]
  rw [div_eq_mul_inv, mul_comm]

lemma integrand_eq {x : ℝ} (hx : 0 < x) (t : ℝ) (ur ui : ℝ → ℝ) :
    (x : ℂ) ^ ((t : ℂ) * I - 1) • Fc ur ui x =
      ((ur x / x : ℝ) : ℂ) * Complex.exp (I * (ph 0 t x : ℂ)) +
        I * (((ui x / x : ℝ) : ℂ) * Complex.exp (I * (ph 0 t x : ℂ))) := by
  rw [smul_eq_mul, cpow_eq hx t]
  unfold Fc
  push_cast
  ring

lemma mellinT_Fc_eq {L U' : ℝ} (hL : 0 < L) (hLU : L ≤ U') {ur ui : ℝ → ℝ}
    (hur : Continuous ur) (hui : Continuous ui)
    (hur0 : ∀ x, x ≤ L ∨ U' ≤ x → ur x = 0) (hui0 : ∀ x, x ≤ L ∨ U' ≤ x → ui x = 0) (t : ℝ) :
    mellinT (Fc ur ui) t = Tr L U' ur t + I * Tr L U' ui t := by
  unfold mellinT mellin Tr
  have hpos : ∀ x ∈ uIcc L U', 0 < x := by
    intro x hx; rw [uIcc_of_le hLU] at hx; exact lt_of_lt_of_le hL hx.1
  have hcI : ∀ w : ℝ → ℝ, Continuous w →
      IntegrableOn (fun x => ((w x / x : ℝ) : ℂ) * Complex.exp (I * (ph 0 t x : ℂ))) (Ioc L U') := by
    intro w hw
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hLU]
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp_continuousOn
        (hw.continuousOn.div continuousOn_id fun x hx => (hpos x hx).ne')
    · exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_ph 0 t).mono fun x hx => hpos x hx)))
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc L U') (t := Ioi (0:ℝ))
    measurableSet_Ioi (fun x hx => mem_Ioi.mpr (lt_trans hL hx.1))]
  · simp only [intervalIntegral.integral_of_le hLU]
    rw [← integral_const_mul, ← integral_add (hcI ur hur) ((hcI ui hui).const_mul I)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    exact integrand_eq (lt_trans hL hx.1) t ur ui
  · intro x hx
    have hx' : x ≤ L ∨ U' ≤ x := by
      rcases hx with ⟨_, hx2⟩
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx2
      rcases hx2 with h | h
      · exact Or.inl h
      · exact Or.inr h.le
    simp [Fc, hur0 x hx', hui0 x hx']


lemma norm_Tr_le {L U' : ℝ} (hL : 0 < L) (hLU : L ≤ U') (hU : U' ≤ 2 * L) {u : ℝ → ℝ} {P0 : ℝ}
    (hu : ∀ x, |u x| ≤ P0) (t : ℝ) : ‖Tr L U' u t‖ ≤ P0 := by
  unfold Tr
  have hP0 : 0 ≤ P0 := (abs_nonneg _).trans (hu 0)
  calc ‖∫ x in L..U', ((u x / x : ℝ) : ℂ) * Complex.exp (I * (ph 0 t x : ℂ))‖
      ≤ ∫ _ in L..U', P0 / L := by
        refine intervalIntegral.norm_integral_le_of_norm_le hLU
          (Filter.Eventually.of_forall fun x hx => ?_) intervalIntegrable_const
        have hx0 : 0 < x := lt_trans hL hx.1
        rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_div, abs_of_pos hx0]
        calc |u x| / x ≤ P0 / x := by gcongr; exact hu x
          _ ≤ P0 / L := by gcongr; exact hx.1.le
    _ = (U' - L) / L * P0 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ 1 * P0 := by
        gcongr
        rw [div_le_one hL]; linarith
    _ = P0 := one_mul _

lemma continuous_Tr {L U' : ℝ} (hL : 0 < L) (hLU : L ≤ U') {u : ℝ → ℝ} (hu : Continuous u)
    {P0 : ℝ} (hP : ∀ x, |u x| ≤ P0) : Continuous (fun t => Tr L U' u t) := by
  unfold Tr
  have hP0 : 0 ≤ P0 := (abs_nonneg _).trans (hP 0)
  have hsub : uIoc L U' ⊆ Ioi 0 := by
    intro x hx; rw [uIoc_of_le hLU] at hx; exact lt_trans hL hx.1
  apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ => P0 / L)
  · intro t
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine ContinuousOn.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp_continuousOn
        (hu.continuousOn.div continuousOn_id fun x hx => (hsub hx).ne')
    · exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_ph 0 t).mono hsub)))
  · intro t
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le hLU] at hx
    have hx0 : 0 < x := lt_trans hL hx.1
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos hx0]
    calc |u x| / x ≤ P0 / x := by gcongr; exact hP x
      _ ≤ P0 / L := by gcongr; exact hx.1.le
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun x _ => ?_
    unfold ph
    fun_prop

lemma continuous_Fc {ur ui : ℝ → ℝ} (hur : Continuous ur) (hui : Continuous ui) :
    Continuous (Fc ur ui) := by
  unfold Fc; fun_prop

theorem mellin_inversion_Fc {L U' : ℝ} (hL : 0 < L) {ur ui : ℝ → ℝ}
    (hur : Continuous ur) (hui : Continuous ui)
    (hur0 : ∀ x, x ≤ L ∨ U' ≤ x → ur x = 0) (hui0 : ∀ x, x ≤ L ∨ U' ≤ x → ui x = 0)
    (hint : Integrable (fun t : ℝ => mellinT (Fc ur ui) t)) {x : ℝ} (hx : 0 < x) :
    Fc ur ui x =
      (1 / (2 * Real.pi)) * ∫ t : ℝ, mellinT (Fc ur ui) t * (x : ℂ) ^ (-((t : ℂ) * I)) := by
  set F := Fc ur ui with hF
  have hFc : Continuous F := continuous_Fc hur hui
  have hw0 : ∀ y, y ≤ L ∨ U' ≤ y → F y = 0 := by
    intro y hy; simp [hF, Fc, hur0 y hy, hui0 y hy]
  have hconv : MellinConvergent F ((0:ℝ) : ℂ) := by
    unfold MellinConvergent
    have he : (fun t : ℝ => (t : ℂ) ^ (((0:ℝ) : ℂ) - 1) • F t) = fun t : ℝ => (t : ℂ)⁻¹ * F t := by
      funext t; rw [ofReal_zero, zero_sub, Complex.cpow_neg_one, smul_eq_mul]
    rw [he]
    have hIcc : IntegrableOn (fun t : ℝ => (t : ℂ)⁻¹ * F t) (Icc L U') := by
      refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
      refine ContinuousOn.mul ?_ hFc.continuousOn
      refine (Complex.continuous_ofReal.continuousOn).inv₀ fun t ht => ?_
      have : 0 < t := lt_of_lt_of_le hL ht.1
      exact_mod_cast this.ne'
    refine hIcc.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
    have : t ≤ L ∨ U' ≤ t := by
      rcases ht with ⟨_, ht2⟩
      simp only [mem_Icc, not_and_or, not_le] at ht2
      rcases ht2 with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le
    rw [hw0 t this, mul_zero]
  have hvi : Complex.VerticalIntegrable (mellin F) 0 := by
    unfold Complex.VerticalIntegrable
    simpa [mellinT] using hint
  have := mellinInv_mellin_eq 0 F hx hconv hvi hFc.continuousAt
  rw [← this]
  simp only [mellinInv, ofReal_zero, zero_add, smul_eq_mul, mellinT]
  rw [Complex.real_smul]
  push_cast
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only
  ring

end DigitSums.H1.SH.MellinG
