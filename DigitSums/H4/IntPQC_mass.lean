import Mathlib
import DigitSums.H4.IntPairQuadSkeleton
import DigitSums.H4.IntPC_mass
import DigitSums.H4.IntPQC_eq4

open Finset Polynomial
open scoped Classical

namespace H4.IntPQ

open H4.Int H4.IntP

noncomputable section

/-- Verbatim adaptation of `IntP.claimP_mass_holds` to the d = 2 pair objects `Q2.*`; the
core Cauchy–Schwarz step is `IntP.claimP_mass_core`. -/
theorem claimPQ_mass_of (h_eq4 : claimPQ_eq4) : claimPQ_mass := by
  intro b hb P hd hlead γ hγ D u hu
  refine pregimeQ_mono (h_eq4 b hb P hd hlead γ hγ D u hu) ?_
  intro pp hpp ν1 bands hB
  obtain ⟨c1, hc1, C, hC, ν0, H⟩ := hpp ν1 bands hB
  refine ⟨c1 / 2, by positivity, Real.sqrt C, Real.sqrt_nonneg _, ν0, fun ν hν K hK => ?_⟩
  obtain ⟨h4, -, hZ1⟩ := H ν hν K hK
  have h4' := h4 1 (by simp)
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hXn : pc.Xn = b ^ ν := rfl
  have hXpos : 0 < pc.Xn := by rw [hXn]; exact pow_pos (by omega) _
  have hxN : pc.xN = 4 * b * pc.Xn := rfl
  have hxNpos : 0 < pc.xN := by
    rw [hxN]; have : 0 < b := by omega
    positivity
  have hkc : pc.kbox.card = K := by
    show (Finset.Ico K (2 * K)).card = K
    simp; omega
  set s : Finset (ℕ × ℕ × ℕ) := pc.kbox ×ˢ (pc.kbox ×ˢ Finset.range pc.xN) with hs
  have hscard : s.card = K * (K * pc.xN) := by
    rw [hs, Finset.card_product, Finset.card_product, hkc, Finset.card_range]
  have hsne : s.Nonempty := by
    rw [← Finset.card_pos, hscard]
    have : 0 < K := hK1
    have := hxNpos
    positivity
  have hscardR : ((s.card : ℕ) : ℝ) = (pc.xN : ℝ) * (K : ℝ) ^ 2 := by
    rw [hscard]; push_cast; ring
  set Z := Q2.Z pc 1 with hZdef
  set f : ℕ × ℕ × ℕ → ℝ := fun p =>
    ((Q2.Mset pc).card : ℝ)⁻¹ * ∑ M ∈ Q2.Mset pc, Q2.W pc 1 (p.2.2 : ℤ) M p.1 p.2.1 with hf
  have hZ0 : Z ≠ 0 := by have : (1:ℝ) ≤ Z := hZ1; linarith
  have hsumeq : ∀ (g : ℕ → ℕ → ℕ → ℝ),
      ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, g k1 k2 x
        = ∑ p ∈ s, g p.1 p.2.1 p.2.2 := by
    intro g
    rw [hs, Finset.sum_product]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.sum_product]
  have hjw : ∀ k1 k2 x, x ∈ Finset.range pc.xN →
      ∑ M ∈ Q2.Mset pc, Q2.jw pc (x : ℤ) M k1 k2
        = f (k1, k2, x) / Z / ((pc.xN : ℝ) * (K : ℝ) ^ 2) := by
    intro k1 k2 x hx
    have hx' : 0 ≤ (x : ℤ) ∧ (x : ℤ) < (pc.xN : ℤ) := by
      rw [Finset.mem_range] at hx
      exact ⟨by positivity, by exact_mod_cast hx⟩
    simp only [Q2.jw, Q2.Wext, if_pos hx', hf]
    rw [← Finset.sum_div, ← Finset.sum_div]
    have hX0 : (pc.xN : ℝ) ≠ 0 := by exact_mod_cast hxNpos.ne'
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    by_cases hc : ((Q2.Mset pc).card : ℝ) = 0
    · simp [hc]
    · have hKK : pc.K = K := rfl
      have hZZ : Q2.Z pc 1 = Z := rfl
      rw [hKK, hZZ]
      field_simp
  have hS : ((s.card : ℝ))⁻¹ * ∑ p ∈ s, (f p - Z) ^ 2 ≤ C * ((b : ℝ) ^ ν) ^ (-c1) := by
    rw [hscardR, ← hsumeq (fun k1 k2 x => (f (k1, k2, x) - Z) ^ 2)]
    exact h4'
  obtain ⟨hm1, hm2⟩ := claimP_mass_core s hsne f Z _ hZ1 hS
  have hsq : Real.sqrt (C * ((b : ℝ) ^ ν) ^ (-c1))
      = Real.sqrt C * ((b : ℝ) ^ ν) ^ (-(c1 / 2)) := by
    rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow (((b : ℝ) ^ ν) ^ (-c1)),
      ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  rw [hsq] at hm1 hm2
  have hNr : (0 : ℝ) < (pc.xN : ℝ) * (K : ℝ) ^ 2 := by
    have : (0:ℝ) < pc.xN := by exact_mod_cast hxNpos
    have : (0:ℝ) < K := by exact_mod_cast hK1
    positivity
  rw [hscardR] at hm1 hm2
  constructor
  · have e1 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ Q2.Mset pc, Q2.jw pc (x : ℤ) M k1 k2 - 1
        = ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ * ∑ p ∈ s, (f p / Z - 1) := by
      rw [hsumeq (fun k1 k2 x => ∑ M ∈ Q2.Mset pc, Q2.jw pc (x : ℤ) M k1 k2)]
      rw [Finset.sum_congr rfl (fun p hp => by
        have hx : p.2.2 ∈ Finset.range pc.xN := (Finset.mem_product.1 (Finset.mem_product.1 hp).2).2
        exact hjw p.1 p.2.1 p.2.2 hx), Finset.sum_sub_distrib]
      have hc : ∑ p ∈ s, (1:ℝ) = (pc.xN : ℝ) * (K : ℝ) ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact hscardR
      rw [hc, ← Finset.sum_div]
      field_simp
    show |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ Q2.Mset pc, Q2.jw pc (x : ℤ) M k1 k2 - 1| ≤ _
    rw [e1]; exact hm1
  · have e2 : ∀ p ∈ s,
        |∑ M ∈ Q2.Mset pc, Q2.jw pc (p.2.2 : ℤ) M p.1 p.2.1 - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹|
          = ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ * |f p / Z - 1| := by
      intro p hp
      have hx : p.2.2 ∈ Finset.range pc.xN := (Finset.mem_product.1 (Finset.mem_product.1 hp).2).2
      rw [hjw p.1 p.2.1 p.2.2 hx]
      have : f p / Z / ((pc.xN : ℝ) * (K : ℝ) ^ 2) - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹
          = ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ * (f p / Z - 1) := by ring
      rw [this, abs_mul, abs_of_pos (inv_pos.mpr hNr)]
    show ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          |∑ M ∈ Q2.Mset pc, Q2.jw pc (x : ℤ) M k1 k2 - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹| ≤ _
    rw [hsumeq (fun k1 k2 x => |∑ M ∈ Q2.Mset pc, Q2.jw pc (x : ℤ) M k1 k2
        - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹|), Finset.sum_congr rfl e2, ← Finset.mul_sum]
    exact hm2

theorem claimPQ_mass_holds : claimPQ_mass := claimPQ_mass_of claimPQ_eq4_holds

end

end H4.IntPQ
