import Mathlib
import DigitSums.H1.Q13206.Spec
import DigitSums.H1.Q13246.Moment
import DigitSums.H1.Q13246.Core8

open Real MeasureTheory
noncomputable section
namespace DigitSums.H1.Q13246

/-- the concave majorant `G(w) = min(1.581, c₀ w log(1/w) + 2.47 w)` -/
def Gf (w : ℝ) : ℝ := min 1.581 ((1 - 4 / π ^ 2) * w * Real.log (1 / w) + 2.47 * w)

theorem Gf_eq (w : ℝ) : Gf w = min 1.581 ((1 - 4 / π ^ 2) * Real.negMulLog w + 2.47 * w) := by
  unfold Gf
  congr 2
  simp only [Real.negMulLog, one_div, Real.log_inv]; ring

theorem c0_nonneg : 0 ≤ 1 - 4 / π ^ 2 := by
  have : 4 / π ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  linarith

theorem Gf_concave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Gf := by
  have h1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun w : ℝ => (1 - 4 / π ^ 2) * Real.negMulLog w + 2.47 * w) := by
    have hn := Real.concaveOn_negMulLog.subset ((fun x (hx : x ∈ Set.Icc (0 : ℝ) 1) => hx.1))
      (convex_Icc 0 1)
    have := (hn.smul c0_nonneg).add ((concaveOn_id (convex_Icc (0 : ℝ) 1)).smul (by norm_num : (0 : ℝ) ≤ 2.47))
    convert this using 1
    funext w; simp
  have h2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun _ : ℝ => (1.581 : ℝ)) := concaveOn_const _ (convex_Icc 0 1)
  have := h2.inf h1
  convert this using 1
  funext w
  rw [Gf_eq]; rfl

theorem Gf_continuous : Continuous Gf := by
  have : Gf = fun w => min 1.581 ((1 - 4 / π ^ 2) * Real.negMulLog w + 2.47 * w) := funext Gf_eq
  rw [this]
  fun_prop

theorem Gf_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : 0 ≤ Gf w := by
  unfold Gf
  rw [le_min_iff]
  refine ⟨by norm_num, ?_⟩
  have hn : 0 ≤ Real.negMulLog w := Real.negMulLog_nonneg h0 h1
  have : (1 - 4 / π ^ 2) * w * Real.log (1 / w) = (1 - 4 / π ^ 2) * Real.negMulLog w := by
    simp only [Real.negMulLog, one_div, Real.log_inv]; ring
  rw [this]
  have := c0_nonneg
  positivity


theorem Hent_zero (b : ℕ) : DigitSums.H1.Q13206.Spec.Hent b 0 = 0 := by
  unfold DigitSums.H1.Q13206.Spec.Hent
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold DigitSums.H1.Q13206.Spec.wgt
  by_cases h : Real.sin (π * ((0 + (j : ℝ)) / b)) = 0
  · rw [if_pos h]; simp
  · rw [if_neg h]; simp [DigitSums.H1.Q13206.Spec.zf]

theorem tpar_mem (b : ℕ) (hb : 2 ≤ b) (α : ℝ) :
    0 ≤ DigitSums.H1.Q13206.Spec.tpar b α ∧ DigitSums.H1.Q13206.Spec.tpar b α ≤ 1 := by
  unfold DigitSums.H1.Q13206.Spec.tpar
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hS0 := sq_nonneg (Real.sin (Real.pi * ((b : ℝ) - 1) * α))
  have hS1 : Real.sin (Real.pi * ((b : ℝ) - 1) * α) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  set S := Real.sin (Real.pi * ((b : ℝ) - 1) * α) ^ 2
  have hden : 0 < ((b : ℝ) - 1) ^ 2 + 4 * b * S := by nlinarith
  constructor
  · positivity
  · rw [div_le_one hden]
    nlinarith

theorem Gf_bound_ae (b : ℕ) (hb : 1 ≤ b) (y : ℝ) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    2 * DigitSums.H1.Q13206.Spec.Hent b y ≤ Gf (DigitSums.H1.Q13206.Spec.zf y ^ 2) := by
  rcases hy.1.eq_or_lt with h0 | h0
  · subst h0
    rw [Hent_zero]
    have : DigitSums.H1.Q13206.Spec.zf 0 = 0 := by simp [DigitSums.H1.Q13206.Spec.zf]
    rw [this]; simp [Gf]; norm_num
  · have := Hent_bound b hb y h0 hy.2
    have e : DigitSums.H1.Q13206.Spec.zf y ^ 2 = Real.sin (π * y) ^ 2 := by
      unfold DigitSums.H1.Q13206.Spec.zf; exact sq_abs _
    rw [e]; exact this

/-- **EntropyBound** : the first half of Step 3 of `cor:collective-thresholds`. -/
theorem entropy_bound (b : ℕ) (hb : 2 ≤ b) (α : ℝ) :
    DigitSums.H1.Q13206.Spec.gamma b α ≤ (2 * Real.log b)⁻¹ *
      min 1.581 ((1 - 4 / Real.pi ^ 2) * DigitSums.H1.Q13206.Spec.tpar b α *
        Real.log (1 / DigitSums.H1.Q13206.Spec.tpar b α) + 2.47 * DigitSums.H1.Q13206.Spec.tpar b α) := by
  classical
  have hb1 : 1 ≤ b := by omega
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hlogb : 0 < Real.log b := Real.log_pos (by linarith)
  obtain ⟨ht0, ht1⟩ := tpar_mem b hb α
  have hGt : 0 ≤ Gf (DigitSums.H1.Q13206.Spec.tpar b α) := Gf_nonneg ht0 ht1
  have hBnn : 0 ≤ (2 * Real.log b)⁻¹ *
      min 1.581 ((1 - 4 / Real.pi ^ 2) * DigitSums.H1.Q13206.Spec.tpar b α *
        Real.log (1 / DigitSums.H1.Q13206.Spec.tpar b α) + 2.47 * DigitSums.H1.Q13206.Spec.tpar b α) := by
    have : 0 ≤ (2 * Real.log b)⁻¹ := by positivity
    exact mul_nonneg this hGt
  unfold DigitSums.H1.Q13206.Spec.gamma
  apply Real.sSup_le _ hBnn
  rintro r ⟨ν, hν, rfl⟩
  haveI : IsProbabilityMeasure ν := hν.1
  have hmom := stationary_moment b hb α ν hν
  by_cases hI : Integrable (DigitSums.H1.Q13206.Spec.Hent b) ν
  · have hae : ∀ᵐ y ∂ν, y ∈ Set.Ico (0 : ℝ) 1 := by
      have := (prob_compl_eq_zero_iff measurableSet_Ico).2 hν.2.1
      exact ae_iff.2 this
    have hzc : Continuous fun y : ℝ => DigitSums.H1.Q13206.Spec.zf y ^ 2 := by
      unfold DigitSums.H1.Q13206.Spec.zf; fun_prop
    have hz : Integrable (fun y : ℝ => DigitSums.H1.Q13206.Spec.zf y ^ 2) ν := by
      refine Integrable.of_bound hzc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have : DigitSums.H1.Q13206.Spec.zf y ≤ 1 := by
        unfold DigitSums.H1.Q13206.Spec.zf; exact abs_sin_le_one _
      have h0 : 0 ≤ DigitSums.H1.Q13206.Spec.zf y := abs_nonneg _
      nlinarith
    have hzmem : ∀ y : ℝ, DigitSums.H1.Q13206.Spec.zf y ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
      intro y
      refine ⟨sq_nonneg _, ?_⟩
      have : DigitSums.H1.Q13206.Spec.zf y ≤ 1 := by
        unfold DigitSums.H1.Q13206.Spec.zf; exact abs_sin_le_one _
      have h0 : 0 ≤ DigitSums.H1.Q13206.Spec.zf y := abs_nonneg _
      nlinarith
    have hGc : Continuous fun y : ℝ => Gf (DigitSums.H1.Q13206.Spec.zf y ^ 2) :=
      Gf_continuous.comp hzc
    have hG : Integrable (fun y : ℝ => Gf (DigitSums.H1.Q13206.Spec.zf y ^ 2)) ν := by
      refine Integrable.of_bound hGc.aestronglyMeasurable 1.581 (Filter.Eventually.of_forall fun y => ?_)
      have h0 := Gf_nonneg (hzmem y).1 (hzmem y).2
      rw [Real.norm_of_nonneg h0]
      exact min_le_left _ _
    have h1 : ∫ y, 2 * DigitSums.H1.Q13206.Spec.Hent b y ∂ν ≤
        ∫ y, Gf (DigitSums.H1.Q13206.Spec.zf y ^ 2) ∂ν := by
      refine integral_mono_ae (hI.const_mul 2) hG ?_
      filter_upwards [hae] with y hy
      exact Gf_bound_ae b hb1 y hy
    have h2 : ∫ y, Gf (DigitSums.H1.Q13206.Spec.zf y ^ 2) ∂ν ≤
        Gf (∫ y, DigitSums.H1.Q13206.Spec.zf y ^ 2 ∂ν) :=
      Gf_concave.le_map_integral Gf_continuous.continuousOn isClosed_Icc
        (Filter.Eventually.of_forall hzmem) hz hG
    rw [hmom, integral_const_mul] at *
    have h3 : ∫ y, DigitSums.H1.Q13206.Spec.Hent b y ∂ν ≤ Gf (DigitSums.H1.Q13206.Spec.tpar b α) / 2 := by
      linarith
    have : (Real.log b)⁻¹ * ∫ y, DigitSums.H1.Q13206.Spec.Hent b y ∂ν ≤
        (Real.log b)⁻¹ * (Gf (DigitSums.H1.Q13206.Spec.tpar b α) / 2) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    refine le_trans this (le_of_eq ?_)
    unfold Gf
    field_simp
  · rw [integral_undef hI, mul_zero]
    exact hBnn

end DigitSums.H1.Q13246
end
