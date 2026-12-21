import Mathlib

open MeasureTheory

namespace DigitSums.H1.Q13246

noncomputable section

theorem holder_interp {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (R S : α → ℂ) (hR : Measurable R) (hS : Measurable S) (p M : ℝ) (hp1 : 1 < p) (hp2 : p < 2)
    (hM : 0 ≤ M) (hRM : ∀ x, ‖R x‖ ≤ M) (hSp : Integrable (fun x => ‖S x‖ ^ p) μ) :
    ‖∫ x, R x * (starRingEnd ℂ) (S x) ∂μ‖ ≤
      (∫ x, ‖R x‖ ^ 2 ∂μ) ^ ((p - 1) / p) * M ^ ((2 - p) / p) * (∫ x, ‖S x‖ ^ p ∂μ) ^ (1 / p) := by
  set q : ℝ := p / (p - 1) with hq
  have hp0 : 0 < p := by linarith
  have hp1' : 0 < p - 1 := by linarith
  have hq1 : 1 < q := by rw [hq, lt_div_iff₀ hp1']; linarith
  have hq2 : 2 < q := by rw [hq, lt_div_iff₀ hp1']; linarith
  have hq0 : 0 < q := by linarith
  have hconj : q.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq1, ?_⟩
    rw [hq]; field_simp; ring
  have hinvq : 1 / q = (p - 1) / p := by rw [hq]; field_simp
  have hexp : (q - 2) / q = (2 - p) / p := by rw [hq]; field_simp; ring
  have hRn : Measurable (fun x => ‖R x‖) := hR.norm
  have hSn : Measurable (fun x => ‖S x‖) := hS.norm
  have hRmem : MemLp (fun x => ‖R x‖) (ENNReal.ofReal q) μ := by
    refine MemLp.of_bound hRn.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => ?_)
    simpa using hRM x
  have hSmem : MemLp (fun x => ‖S x‖) (ENNReal.ofReal p) μ := by
    have h : MemLp S (ENNReal.ofReal p) μ := by
      rw [← integrable_norm_rpow_iff (p := ENNReal.ofReal p) hS.aestronglyMeasurable
        (by simp [hp0]) (by simp)]
      simpa [ENNReal.toReal_ofReal hp0.le] using hSp
    exact h.norm
  have hb : ∀ r : ℝ, 0 ≤ r → Integrable (fun x => ‖R x‖ ^ r) μ := by
    intro r hr
    refine Integrable.of_bound (C := M ^ r) ((hRn.pow_const r).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hRM x) hr
  have h1 : ‖∫ x, R x * (starRingEnd ℂ) (S x) ∂μ‖ ≤ ∫ x, ‖R x‖ * ‖S x‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp
  have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Filter.Eventually.of_forall fun x => norm_nonneg (R x))
    (Filter.Eventually.of_forall fun x => norm_nonneg (S x)) hRmem hSmem
  have h3 : ∫ x, ‖R x‖ ^ q ∂μ ≤ M ^ (q - 2) * ∫ x, ‖R x‖ ^ (2:ℕ) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hb q hq0.le) (((hb 2 (by norm_num)).congr (Filter.Eventually.of_forall fun x => by simp)).const_mul _) ?_
    intro x
    have hx : (0:ℝ) ≤ ‖R x‖ := norm_nonneg _
    have : ‖R x‖ ^ q = ‖R x‖ ^ (q - 2) * ‖R x‖ ^ (2:ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add' hx (by linarith)]; norm_num
    simp only [this]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx (hRM x) (by linarith)) (by positivity)
  have hI : 0 ≤ ∫ x, ‖R x‖ ^ (2:ℕ) ∂μ := integral_nonneg fun x => by positivity
  have h4 : (∫ x, ‖R x‖ ^ q ∂μ) ^ (1 / q) ≤
      (∫ x, ‖R x‖ ^ (2:ℕ) ∂μ) ^ ((p - 1) / p) * M ^ ((2 - p) / p) := by
    refine (Real.rpow_le_rpow (integral_nonneg fun x => by positivity) h3
      (by positivity)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) hI, ← Real.rpow_mul hM, hinvq, mul_comm]
    congr 2
    rw [← hexp, ← hinvq]; ring
  have h5 : 0 ≤ (∫ x, ‖S x‖ ^ p ∂μ) ^ (1 / p) :=
    Real.rpow_nonneg (integral_nonneg fun x => by positivity) _
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 h5
    _ = _ := by simp

end

end DigitSums.H1.Q13246
