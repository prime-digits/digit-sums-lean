import Mathlib
import DigitSums.H4.Q13261.FKFinal
import DigitSums.H4.Q13261.FKGen1

namespace Q13313

open MeasureTheory Finset

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

/-- atomic data of the grid discretisation. -/
noncomputable def gm (N : ℕ) [NeZero N] (j : Fin N) : ℝ := μ.real (psi N ⁻¹' {j})
noncomputable def gx (N : ℕ) (j : Fin N) : ℝ := (j : ℕ) / (N : ℝ)

lemma integral_psi (N : ℕ) [NeZero N] (f : Fin N → ℂ) :
    ∫ x, f (psi N x) ∂μ = ∑ j, (gm μ N j : ℂ) * f j := by
  have h1 : ∫ x, f (psi N x) ∂μ = ∫ j, f j ∂(μ.map (psi N)) := by
    rw [integral_map (measurable_psi N).aemeasurable (measurable_of_finite f).aestronglyMeasurable]
  rw [h1, integral_fintype (Integrable.of_finite)]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.real_smul]
  congr 2
  simp only [gm, Measure.real, Measure.map_apply (measurable_psi N) (measurableSet_singleton j)]

lemma muHat_atomic (N : ℕ) [NeZero N] (h : ℤ) :
    muHat (gm μ N) (gx N) h = ∫ x, ee (-((h : ℝ) * gx N (psi N x))) ∂μ := by
  rw [integral_psi μ N (fun j => ee (-((h : ℝ) * gx N j)))]
  rfl

lemma psi_close (N : ℕ) [NeZero N] (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |gx N (psi N x) - x| ≤ 1 / (N : ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h0 : 0 ≤ (N : ℝ) * x := by have := hx.1; positivity
  have h1 : (N : ℝ) * x < N := by nlinarith [hx.2]
  have hf : ⌊(N : ℝ) * x⌋₊ < N := (Nat.floor_lt h0).mpr h1
  have hv : ((psi N x : Fin N) : ℕ) = ⌊(N : ℝ) * x⌋₊ := by
    simp only [psi, clip]; omega
  unfold gx; rw [hv]
  have a1 := Nat.floor_le h0
  have a2 := Nat.lt_floor_add_one ((N : ℝ) * x)
  have e : (⌊(N : ℝ) * x⌋₊ : ℝ) / N - x = ((⌊(N : ℝ) * x⌋₊ : ℝ) - N * x) / N := by field_simp
  rw [e, abs_div, abs_of_pos hN, div_le_div_iff_of_pos_right hN, abs_le]
  constructor <;> linarith

end Q13313
