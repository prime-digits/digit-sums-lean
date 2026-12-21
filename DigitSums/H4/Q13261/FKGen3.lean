import Mathlib
import DigitSums.H4.Q13261.FKFinal
import DigitSums.H4.Q13261.FKGen1
import DigitSums.H4.Q13261.FKGen2

namespace Q13313

open MeasureTheory Finset

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

lemma coeff_close (hs : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0) (N : ℕ) [NeZero N] (h : ℤ) :
    ‖muHat (gm μ N) (gx N) h - muHatG μ h‖ ≤ (2 * Real.pi * |(h : ℝ)| / N) * μ.real Set.univ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [muHat_atomic]
  unfold muHatG
  have i1 : Integrable (fun x => ee (-((h : ℝ) * gx N (psi N x)))) μ := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => by rw [norm_ee])
    exact ((measurable_of_finite (fun j : Fin N => ee (-((h : ℝ) * gx N j)))).comp
      (measurable_psi N)).aestronglyMeasurable
  have i2 : Integrable (fun x : ℝ => ee (-((h : ℝ) * x))) μ := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => by rw [norm_ee])
    exact (ee_continuous.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable
  rw [← integral_sub i1 i2]
  refine (norm_integral_le_of_norm_le_const (C := 2 * Real.pi * |(h : ℝ)| / N) ?_).trans le_rfl
  have : ∀ᵐ x ∂μ, x ∈ Set.Ico (0 : ℝ) 1 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs] with x hx
    simpa using hx
  filter_upwards [this] with x hx
  refine (norm_ee_sub _ _).trans ?_
  have hc := psi_close N x hx
  have : |-((h : ℝ) * gx N (psi N x)) - -((h : ℝ) * x)| = |(h : ℝ)| * |gx N (psi N x) - x| := by
    rw [← abs_mul, ← abs_neg]; congr 1; ring
  rw [this]
  calc 2 * Real.pi * (|(h : ℝ)| * |gx N (psi N x) - x|) ≤ 2 * Real.pi * (|(h : ℝ)| * (1 / N)) := by
        gcongr
    _ = 2 * Real.pi * |(h : ℝ)| / N := by ring

end Q13313
