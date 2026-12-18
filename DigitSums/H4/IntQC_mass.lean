import Mathlib
import DigitSums.H4.IntQuadSkeleton

open Finset Polynomial
open scoped Classical

namespace H4.IntQ

noncomputable section

theorem claimQ_mass_of (h4q : claimQ_eq4) : claimQ_mass := by
  intro b hb P hd hlead
  refine regimeQ_mono (h4q b hb P hd hlead) ?_
  intro pr hpr ν1 bands hB
  obtain ⟨c1, hc1, C, hC, ν0, H⟩ := hpr ν1 bands hB
  refine ⟨c1 / 2, by positivity, Real.sqrt C, Real.sqrt_nonneg _, ν0, fun ν hν => ?_⟩
  obtain ⟨h4, -, hZ1⟩ := H ν hν
  have h4' := h4 1 (by simp)
  set ct : H4.Int.Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hXn : ct.Xn = b ^ ν := rfl
  have hNpos : 0 < 4 * ct.Xn := by
    rw [hXn]; have : 0 < b ^ ν := pow_pos (by omega) _; omega
  set Z := C2.Z ct 1 with hZdef
  set f : ℕ → ℝ := fun x => ((C2.Mset ct).card : ℝ)⁻¹ * ∑ M ∈ C2.Mset ct, C2.W ct 1 (x : ℤ) M with hf
  have hjw : ∀ x ∈ Finset.range (4 * ct.Xn),
      ∑ M ∈ C2.Mset ct, C2.jw ct (x : ℤ) M = f x / Z / ((4 * ct.Xn : ℕ) : ℝ) := by
    intro x hx
    have hx' : 0 ≤ (x : ℤ) ∧ (x : ℤ) < 4 * (ct.Xn : ℤ) := by
      rw [Finset.mem_range] at hx
      constructor
      · positivity
      · exact_mod_cast hx
    simp only [C2.jw, C2.Wext, if_pos hx', hf]
    rw [← Finset.sum_div, ← Finset.sum_div]
    push_cast
    have hZ0 : C2.Z ct 1 ≠ 0 := by have : (1:ℝ) ≤ C2.Z ct 1 := hZ1; linarith
    have hX0 : (ct.Xn : ℝ) ≠ 0 := by
      have : 0 < ct.Xn := by rw [hXn]; exact pow_pos (by omega) _
      exact_mod_cast this.ne'
    by_cases hc : ((C2.Mset ct).card : ℝ) = 0
    · simp [hc]
    · field_simp
      rfl
  have hS : ((((4 * ct.Xn : ℕ)) : ℝ))⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), (f x - Z) ^ 2
      ≤ C * ((b : ℝ) ^ ν) ^ (-c1) := h4'
  obtain ⟨hm1, hm2⟩ := H4.Int.claim_mass_core (4 * ct.Xn) hNpos f Z _ hZ1 hS
  have hsq : Real.sqrt (C * ((b : ℝ) ^ ν) ^ (-c1))
      = Real.sqrt C * ((b : ℝ) ^ ν) ^ (-(c1 / 2)) := by
    rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow (((b : ℝ) ^ ν) ^ (-c1)),
      ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  rw [hsq] at hm1 hm2
  have hNr : (0 : ℝ) < ((4 * ct.Xn : ℕ) : ℝ) := by exact_mod_cast hNpos
  constructor
  · have e1 : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct (x : ℤ) M - 1
        = ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), (f x / Z - 1) := by
      rw [Finset.sum_congr rfl hjw, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← Finset.sum_div]
      field_simp
    rw [e1]; exact hm1
  · have e2 : ∀ x ∈ Finset.range (4 * ct.Xn),
        |∑ M ∈ C2.Mset ct, C2.jw ct (x : ℤ) M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹|
          = ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * |f x / Z - 1| := by
      intro x hx
      rw [hjw x hx]
      have : f x / Z / ((4 * ct.Xn : ℕ) : ℝ) - ((4 * ct.Xn : ℕ) : ℝ)⁻¹
          = ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * (f x / Z - 1) := by ring
      rw [this, abs_mul, abs_of_pos (inv_pos.mpr hNr)]
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum]
    exact hm2


end

end H4.IntQ
