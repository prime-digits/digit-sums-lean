import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

/-- the tent `σ⁻¹ (1 - |t|/σ)_+` on the real line. -/
noncomputable def tent (σ t : ℝ) : ℝ := σ⁻¹ * max 0 (1 - |t| / σ)

lemma tent_neg (σ t : ℝ) : tent σ (-t) = tent σ t := by simp [tent, abs_neg]

lemma tent_pos (σ t : ℝ) (hσ : 0 < σ) (h0 : 0 ≤ t) (h1 : t ≤ σ) :
    tent σ t = (σ - t) / σ ^ 2 := by
  unfold tent
  rw [abs_of_nonneg h0, max_eq_right]
  · field_simp
  · have : t / σ ≤ 1 := by rw [div_le_one hσ]; exact h1
    linarith

lemma tent_int_eq (σ : ℝ) (hσ : 0 < σ) (g : ℝ → ℝ) :
    ∫ t in (0:ℝ)..σ, tent σ t * g t = ∫ t in (0:ℝ)..σ, (σ - t) / σ ^ 2 * g t := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hσ.le] at ht
  simp only
  rw [tent_pos σ t hσ ht.1 ht.2]

lemma tent_real_int (σ : ℝ) (hσ : 0 < σ) (c : ℝ) (hc : c ≠ 0) :
    ∫ t in (0:ℝ)..σ, tent σ t * Real.cos (c * t)
      = (1 - Real.cos (c * σ)) / (c ^ 2 * σ ^ 2) := by
  rw [tent_int_eq σ hσ]
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) σ,
      HasDerivAt (fun t => (σ - t) * Real.sin (c * t) / (c * σ ^ 2) - Real.cos (c * t) / (c ^ 2 * σ ^ 2))
        ((σ - x) / σ ^ 2 * Real.cos (c * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => σ - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub σ
    have h2 : HasDerivAt (fun t => Real.sin (c * t)) (Real.cos (c * x) * c) x := by
      simpa using ((hasDerivAt_id x).const_mul c).sin
    have h3 : HasDerivAt (fun t => Real.cos (c * t)) (-Real.sin (c * x) * c) x := by
      simpa using ((hasDerivAt_id x).const_mul c).cos
    have := (((h1.mul h2).div_const (c * σ ^ 2))).sub (h3.div_const (c ^ 2 * σ ^ 2))
    convert this using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp
    field_simp
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

theorem tent_fourier_zero (σ : ℝ) (hσ : 0 < σ) :
    ∫ t in (-σ)..σ, tent σ t = 1 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (tent σ) MeasureTheory.volume a b := by
    intro a b
    apply Continuous.intervalIntegrable
    unfold tent
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-σ) 0) (hint 0 σ)]
  have hneg : ∫ t in (-σ)..0, tent σ t = ∫ t in (0:ℝ)..σ, tent σ t := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := σ) (fun t => tent σ t)
    simp only [tent_neg, neg_zero] at this
    exact this.symm
  rw [hneg]
  have h := tent_int_eq σ hσ (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) σ,
      HasDerivAt (fun t => (σ * t - t ^ 2 / 2) / σ ^ 2) ((σ - x) / σ ^ 2) x := by
    intro x _
    have := (((hasDerivAt_id x).const_mul σ).sub ((hasDerivAt_pow 2 x).div_const 2)).div_const (σ ^ 2)
    convert this using 1
    simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp
    field_simp
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

theorem tent_fourier (σ : ℝ) (hσ : 0 < σ) (ξ : ℝ) (hξ : ξ ≠ 0) :
    ∫ t in (-σ)..σ, (tent σ t : ℂ) * Spec.e (-(ξ * t))
      = (((Real.sin (Real.pi * ξ * σ) / (Real.pi * ξ * σ)) ^ 2 : ℝ) : ℂ) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun t => (tent σ t : ℂ) * Spec.e (-(ξ * t)) := ⟨_, rfl⟩
  have hgoal : (∫ t in (-σ)..σ, (tent σ t : ℂ) * Spec.e (-(ξ * t))) = ∫ t in (-σ)..σ, f t := by
    rw [hf]
  rw [hgoal]
  have hcont : Continuous f := by
    rw [hf]
    have h1 : Continuous fun t : ℝ => (tent σ t : ℂ) := by
      apply Complex.continuous_ofReal.comp
      unfold tent
      fun_prop
    have h2 : Continuous fun t : ℝ => Spec.e (-(ξ * t)) := by
      unfold Spec.e
      apply Complex.continuous_exp.comp
      fun_prop
    exact h1.mul h2
  have hint : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => hcont.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-σ) 0) (hint 0 σ)]
  have hneg : ∫ t in (-σ)..0, f t = ∫ t in (0:ℝ)..σ, f (-t) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := σ) f
    simp only [neg_zero] at this
    exact this.symm
  have hc1 : Continuous fun t => f (-t) := hcont.comp continuous_neg
  rw [hneg, ← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hint _ _)]
  have hpt : ∀ t : ℝ, f (-t) + f t
      = ((tent σ t * (2 * Real.cos (2 * Real.pi * ξ * t)) : ℝ) : ℂ) := by
    intro t
    simp only [hf, tent_neg, Spec.e]
    push_cast
    rw [← mul_add, mul_comm (2:ℂ)]
    congr 1
    rw [Complex.cos]
    push_cast
    ring_nf
  simp only [hpt]
  rw [intervalIntegral.integral_ofReal]
  congr 1
  have hrw : ∀ t : ℝ, tent σ t * (2 * Real.cos (2 * Real.pi * ξ * t))
      = 2 * (tent σ t * Real.cos ((2 * Real.pi * ξ) * t)) := by intro t; ring
  simp only [hrw]
  rw [intervalIntegral.integral_const_mul]
  rw [tent_real_int σ hσ (2 * Real.pi * ξ) (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs : Real.cos (2 * Real.pi * ξ * σ) = 1 - 2 * Real.sin (Real.pi * ξ * σ) ^ 2 := by
    rw [show 2 * Real.pi * ξ * σ = 2 * (Real.pi * ξ * σ) by ring, Real.cos_two_mul,
      Real.cos_sq']
    ring
  rw [hs]
  field_simp
  ring

theorem tent_fourier_nonneg (σ : ℝ) (hσ : 0 < σ) (ξ : ℝ) :
    0 ≤ (∫ t in (-σ)..σ, (tent σ t : ℂ) * Spec.e (-(ξ * t))).re := by
  by_cases hξ : ξ = 0
  · subst hξ
    have := tent_fourier_zero σ hσ
    have h2 : ∫ t in (-σ)..σ, (tent σ t : ℂ) * Spec.e (-(0 * t)) = 1 := by
      have : ∀ t : ℝ, (tent σ t : ℂ) * Spec.e (-(0 * t)) = ((tent σ t : ℝ) : ℂ) := by
        intro t; simp [Spec.e]
      simp only [this]
      rw [intervalIntegral.integral_ofReal]
      rw [‹∫ t in (-σ)..σ, tent σ t = 1›]
      simp
    rw [h2]; simp
  · rw [tent_fourier σ hσ ξ hξ]
    rw [Complex.ofReal_re]
    exact sq_nonneg _

end H4
