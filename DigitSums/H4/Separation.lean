import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

/-- sign check for the slot formula (2): `p = 2λ(l + e_h - e')`, valuations `a = a0 + λ e`. -/
theorem slot_value (lam a0 l eh e' : ℝ) (k j : ℕ) (e : Fin k → ℝ) :
    2 * lam * (l + eh - e') - 2 * (a0 + lam * eh) - ∑ i, (a0 + lam * e i) - 0.9 * j
      = 2 * lam * l - (k + 2) * a0 - 0.9 * j - lam * (2 * e' + ∑ i, e i) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- avoidance: finitely many affine constraints with slopes ≥ 1 exclude total length < λ. -/
theorem avoidance {ι : Type*} (s : Finset ι) (v r : ι → ℝ) (hr : ∀ i ∈ s, 1 ≤ r i)
    (c lam : ℝ) (hc : 0 < c) (hlam : 0 < lam) (hsum : ∑ i ∈ s, 2 * c / r i < lam) :
    ∃ a ∈ Set.Icc lam (2 * lam), ∀ i ∈ s, c ≤ |v i - r i * a| := by
  classical
  by_contra hcon
  push_neg at hcon
  have hpos : ∀ i ∈ s, 0 < r i := fun i hi => lt_of_lt_of_le one_pos (hr i hi)
  set B : ι → Set ℝ := fun i => Set.Ioo ((v i - c) / r i) ((v i + c) / r i) with hB
  have hsub : Set.Icc lam (2 * lam) ⊆ ⋃ i ∈ s, B i := by
    intro a ha
    obtain ⟨i, hi, hlt⟩ := hcon a ha
    simp only [Set.mem_iUnion]
    refine ⟨i, hi, ?_⟩
    have h0 := hpos i hi
    rw [abs_lt] at hlt
    obtain ⟨h1, h2⟩ := hlt
    constructor
    · rw [div_lt_iff₀ h0]; nlinarith
    · rw [lt_div_iff₀ h0]; nlinarith
  have hvol : ∀ i ∈ s, MeasureTheory.volume (B i) = ENNReal.ofReal (2 * c / r i) := by
    intro i hi
    have h0 := hpos i hi
    simp only [hB, Real.volume_Ioo]
    congr 1
    field_simp
    ring
  have h1 : MeasureTheory.volume (Set.Icc lam (2 * lam)) ≤
      ∑ i ∈ s, ENNReal.ofReal (2 * c / r i) := by
    calc MeasureTheory.volume (Set.Icc lam (2 * lam))
        ≤ MeasureTheory.volume (⋃ i ∈ s, B i) := MeasureTheory.measure_mono hsub
      _ ≤ ∑ i ∈ s, MeasureTheory.volume (B i) := MeasureTheory.measure_biUnion_finset_le s B
      _ = ∑ i ∈ s, ENNReal.ofReal (2 * c / r i) := Finset.sum_congr rfl hvol
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => div_nonneg (by linarith) (hpos i hi).le),
    Real.volume_Icc] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg
    (fun i hi => div_nonneg (by linarith) (hpos i hi).le))).mp h1
  linarith

/-- the two-stage choice: the coarse family (fixed before refinement) controls every
refinement within `ρ` of it. -/
theorem two_stage_choice {ι : Type*} (s : Finset ι) (v r : ι → ℝ) (hr : ∀ i ∈ s, 1 ≤ r i)
    (c ρ lam : ℝ) (hc : 0 < c) (hρ : 0 ≤ ρ) (hlam : 0 < lam)
    (hsum : ∑ i ∈ s, 2 * (c + ρ) / r i < lam) :
    ∃ a ∈ Set.Icc lam (2 * lam), ∀ i ∈ s, ∀ w : ℝ, |w - v i| ≤ ρ → c ≤ |w - r i * a| := by
  obtain ⟨a, ha, h⟩ := avoidance s v r hr (c + ρ) lam (by linarith) hlam hsum
  refine ⟨a, ha, fun i hi w hw => ?_⟩
  have := h i hi
  have h3 : |v i - r i * a| ≤ |w - r i * a| + |w - v i| := by
    calc |v i - r i * a| = |(w - r i * a) - (w - v i)| := by ring_nf
      _ ≤ |w - r i * a| + |w - v i| := abs_sub _ _
  linarith
end H4
