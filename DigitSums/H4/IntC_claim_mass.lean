import Mathlib
import DigitSums.H4.IntSkeleton

open Finset Polynomial
open scoped Classical
namespace H4.Int

noncomputable section

theorem claim_mass_core (N : ℕ) (hN : 0 < N) (f : ℕ → ℝ) (Z S : ℝ) (hZ : 1 ≤ Z)
    (hS : ((N : ℝ))⁻¹ * ∑ x ∈ Finset.range N, (f x - Z) ^ 2 ≤ S) :
    |((N : ℝ))⁻¹ * ∑ x ∈ Finset.range N, (f x / Z - 1)| ≤ Real.sqrt S ∧
    ((N : ℝ))⁻¹ * ∑ x ∈ Finset.range N, |f x / Z - 1| ≤ Real.sqrt S := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hZpos : 0 < Z := by linarith
  set g : ℕ → ℝ := fun x => f x / Z - 1 with hg
  have hgsq : ∀ x, (g x) ^ 2 ≤ (f x - Z) ^ 2 := by
    intro x
    have : g x = (f x - Z) / Z := by simp only [hg]; field_simp
    rw [this, div_pow]
    apply div_le_self (sq_nonneg _)
    nlinarith
  have hsum2 : ∑ x ∈ Finset.range N, (g x) ^ 2 ≤ ∑ x ∈ Finset.range N, (f x - Z) ^ 2 :=
    Finset.sum_le_sum fun x _ => hgsq x
  have hCS := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun x => |g x|)
  simp only [Finset.card_range, sq_abs] at hCS
  have hT : (((N : ℝ))⁻¹ * ∑ x ∈ Finset.range N, |g x|) ^ 2 ≤ S := by
    have h1 : (((N : ℝ))⁻¹ * ∑ x ∈ Finset.range N, |g x|) ^ 2
        ≤ ((N : ℝ))⁻¹ * ∑ x ∈ Finset.range N, (g x) ^ 2 := by
      rw [mul_pow]
      have : ((N : ℝ))⁻¹ ^ 2 * (∑ x ∈ Finset.range N, |g x|) ^ 2
          ≤ ((N : ℝ))⁻¹ ^ 2 * ((N : ℝ) * ∑ x ∈ Finset.range N, (g x) ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
      calc _ ≤ _ := this
        _ = _ := by field_simp
    refine h1.trans (le_trans ?_ hS)
    exact mul_le_mul_of_nonneg_left hsum2 (by positivity)
  have hT0 : 0 ≤ ((N : ℝ))⁻¹ * ∑ x ∈ Finset.range N, |g x| :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hTle : ((N : ℝ))⁻¹ * ∑ x ∈ Finset.range N, |g x| ≤ Real.sqrt S := by
    have := Real.abs_le_sqrt hT
    rwa [abs_of_nonneg hT0] at this
  refine ⟨?_, hTle⟩
  calc |((N : ℝ))⁻¹ * ∑ x ∈ Finset.range N, g x|
      = ((N : ℝ))⁻¹ * |∑ x ∈ Finset.range N, g x| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    _ ≤ ((N : ℝ))⁻¹ * ∑ x ∈ Finset.range N, |g x| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ _ := hTle

theorem claim_mass_proof (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        |∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, (cts ν).jw x M - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            |∑ M ∈ (cts ν).Mset, (cts ν).jw x M - ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c))) := by
  refine regime_mono b P (claim_eq4 b hb P hd hlead) ?_
  intro pr hpr ν1 bands hB
  obtain ⟨c1, hc1, C, hC, ν0, H⟩ := hpr ν1 bands hB
  refine ⟨c1 / 2, by positivity, Real.sqrt C, Real.sqrt_nonneg _, ν0, fun ν hν => ?_⟩
  obtain ⟨h4, -, hZ1⟩ := H ν hν
  have h4' := h4 1 (by simp)
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hXn : ct.Xn = b ^ ν := rfl
  have hNpos : 0 < 4 * ct.Xn := by
    rw [hXn]; have : 0 < b ^ ν := pow_pos (by omega) _; omega
  set Z := ct.Z 1 with hZdef
  set f : ℕ → ℝ := fun x => (ct.Mset.card : ℝ)⁻¹ * ∑ M ∈ ct.Mset, ct.W 1 (x : ℤ) M with hf
  have hjw : ∀ x ∈ Finset.range (4 * ct.Xn),
      ∑ M ∈ ct.Mset, ct.jw (x : ℤ) M = f x / Z / ((4 * ct.Xn : ℕ) : ℝ) := by
    intro x hx
    have hx' : 0 ≤ (x : ℤ) ∧ (x : ℤ) < 4 * (ct.Xn : ℤ) := by
      rw [Finset.mem_range] at hx
      constructor
      · positivity
      · exact_mod_cast hx
    simp only [Ctx.jw, Ctx.Wext, if_pos hx', hf]
    rw [← Finset.sum_div, ← Finset.sum_div]
    push_cast
    have hZ0 : ct.Z 1 ≠ 0 := by have : (1:ℝ) ≤ ct.Z 1 := hZ1; linarith
    have hX0 : (ct.Xn : ℝ) ≠ 0 := by
      have : 0 < ct.Xn := by rw [hXn]; exact pow_pos (by omega) _
      exact_mod_cast this.ne'
    by_cases hc : (ct.Mset.card : ℝ) = 0
    · simp [hc]
    · field_simp
      rfl
  have hS : ((((4 * ct.Xn : ℕ)) : ℝ))⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), (f x - Z) ^ 2
      ≤ C * ((b : ℝ) ^ ν) ^ (-c1) := h4'
  obtain ⟨hm1, hm2⟩ := claim_mass_core (4 * ct.Xn) hNpos f Z _ hZ1 hS
  have hsq : Real.sqrt (C * ((b : ℝ) ^ ν) ^ (-c1))
      = Real.sqrt C * ((b : ℝ) ^ ν) ^ (-(c1 / 2)) := by
    rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow (((b : ℝ) ^ ν) ^ (-c1)),
      ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  rw [hsq] at hm1 hm2
  have hNr : (0 : ℝ) < ((4 * ct.Xn : ℕ) : ℝ) := by exact_mod_cast hNpos
  constructor
  · have e1 : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw (x : ℤ) M - 1
        = ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), (f x / Z - 1) := by
      rw [Finset.sum_congr rfl hjw, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← Finset.sum_div]
      field_simp
    rw [e1]; exact hm1
  · have e2 : ∀ x ∈ Finset.range (4 * ct.Xn),
        |∑ M ∈ ct.Mset, ct.jw (x : ℤ) M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹|
          = ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * |f x / Z - 1| := by
      intro x hx
      rw [hjw x hx]
      have : f x / Z / ((4 * ct.Xn : ℕ) : ℝ) - ((4 * ct.Xn : ℕ) : ℝ)⁻¹
          = ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * (f x / Z - 1) := by ring
      rw [this, abs_mul, abs_of_pos (inv_pos.mpr hNr)]
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum]
    exact hm2

example : type_of% @claim_mass_proof = type_of% @claim_mass := rfl

end

end H4.Int
