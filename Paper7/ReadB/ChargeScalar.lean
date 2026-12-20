/-
  ReadB/ChargeScalar.lean — the scalar steps of lem:charge (paper §5), checked mechanically:
  * Step 3, elimination: from  P⁺/p + P⁻/(1-p) ≤ q + e  and  P⁺ - P⁻ = pq - q₁  follow
    P⁺ ≤ p q₀ + p(1-p) e  and  P⁻ ≤ (1-p) q₁ + p(1-p) e;
  * Step 3, combination with the secant bound: untested + tested ≤ h(p)(q₁/p + q₀/(1-p)) + h(p) e;
  * Step 4: ψ(u,w) ≤ σ - u + 4σ²/η² in the two cases u = 0 and u = σ/w with η ≤ w ≤ 1.
-/
import Mathlib

open Real

namespace ReadB

/-- lem:charge, Step 3: the elimination of `P⁻` and then `P⁺`. -/
theorem charge_step3 {p q0 q1 e Pp Pm : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (h1 : Pp / p + Pm / (1 - p) ≤ (q0 + q1) + e) (h2 : Pp - Pm = p * (q0 + q1) - q1) :
    Pp ≤ p * q0 + p * (1 - p) * e ∧ Pm ≤ (1 - p) * q1 + p * (1 - p) * e := by
  have hq : 0 < 1 - p := by linarith
  have hpq : 0 < p * (1 - p) := mul_pos hp0 hq
  have h1' := mul_le_mul_of_nonneg_left h1 hpq.le
  have e1 : p * (1 - p) * (Pp / p + Pm / (1 - p)) = (1 - p) * Pp + p * Pm := by
    field_simp
  rw [e1] at h1'
  constructor <;> nlinarith

/-- lem:charge, Step 3: combining the secant bound for the untested part with the tested part. -/
theorem charge_combine {p q0 q1 e Pp Pm Ku : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hPp : Pp ≤ p * q0 + p * (1 - p) * e) (hPm : Pm ≤ (1 - p) * q1 + p * (1 - p) * e)
    (hKu : Ku ≤ Pp / (1 - p) * Real.log (1 / p) + Pm / p * Real.log (1 / (1 - p))) :
    Ku + (q1 * Real.log (1 / p) + q0 * Real.log (1 / (1 - p)))
      ≤ binEntropy p * (q1 / p + q0 / (1 - p)) + binEntropy p * e := by
  have hq : 0 < 1 - p := by linarith
  set A := Real.log (1 / p) with hA
  set Bv := Real.log (1 / (1 - p)) with hB
  have hA0 : 0 ≤ A := Real.log_nonneg (by rw [le_div_iff₀ hp0]; linarith)
  have hB0 : 0 ≤ Bv := Real.log_nonneg (by rw [le_div_iff₀ hq]; linarith)
  have t1 : Pp / (1 - p) * A ≤ (p * q0 + p * (1 - p) * e) / (1 - p) * A :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hPp hq.le) hA0
  have t2 : Pm / p * Bv ≤ ((1 - p) * q1 + p * (1 - p) * e) / p * Bv :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hPm hp0.le) hB0
  have hh : binEntropy p = p * A + (1 - p) * Bv := by
    rw [binEntropy, hA, hB, one_div, one_div]
  have eq : (p * q0 + p * (1 - p) * e) / (1 - p) * A + ((1 - p) * q1 + p * (1 - p) * e) / p * Bv
      + (q1 * A + q0 * Bv)
      = (p * A + (1 - p) * Bv) * (q1 / p + q0 / (1 - p)) + (p * A + (1 - p) * Bv) * e := by
    field_simp; ring
  rw [hh]
  linarith

/-- The excess of the cross entropy at a used site (paper §5, Step 4). -/
noncomputable def psi (σ u w : ℝ) : ℝ :=
  -(1 - u) * Real.log (1 - σ) + u * Real.log (w / σ) - binEntropy u

/-- Step 4, case `u = 0`. -/
theorem psi_zero_le {σ η w : ℝ} (hσ0 : 0 < σ) (hση : σ < η / 2) (hη : η / 2 < 1 / 4) :
    psi σ 0 w ≤ σ - 0 + 4 * σ ^ 2 / η ^ 2 := by
  have hη0 : 0 < η := by linarith
  have hσ1 : σ < 1 / 2 := by linarith
  have h1σ : 0 < 1 - σ := by linarith
  simp only [psi, sub_zero, one_mul, zero_mul, add_zero, binEntropy_zero]
  -- -log(1-σ) ≤ σ/(1-σ) = σ + σ²/(1-σ) ≤ σ + 2σ²
  have hlog := Real.one_sub_inv_le_log_of_pos h1σ
  have e : 1 - (1 - σ)⁻¹ = -(σ / (1 - σ)) := by field_simp; ring
  rw [e] at hlog
  have h2 : σ / (1 - σ) ≤ σ + 2 * σ ^ 2 := by
    rw [div_le_iff₀ h1σ]; nlinarith
  have h3 : 2 * σ ^ 2 ≤ 4 * σ ^ 2 / η ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : η ^ 2 < 1 := by nlinarith
    nlinarith
  linarith

/-- Step 4, case `u = σ/w` with `η ≤ w ≤ 1`. -/
theorem psi_erase_le {σ η w : ℝ} (hσ0 : 0 < σ) (hση : σ < η / 2) (hη : η / 2 < 1 / 4)
    (hw : η ≤ w) (hw1 : w ≤ 1) :
    psi σ (σ / w) w ≤ σ - σ / w + 4 * σ ^ 2 / η ^ 2 := by
  have hη0 : 0 < η := by linarith
  have hw0 : 0 < w := lt_of_lt_of_le hη0 hw
  set u := σ / w with hu
  have hu0 : 0 < u := by positivity
  have hσu : σ ≤ u := by rw [hu, le_div_iff₀ hw0]; nlinarith
  have huη : u ≤ σ / η := div_le_div_of_nonneg_left hσ0.le hη0 hw
  have huhalf : u < 1 / 2 := by
    have : σ / η < 1 / 2 := by rw [div_lt_iff₀ hη0]; linarith
    linarith
  have h1u : 0 < 1 - u := by linarith
  have h1σ : 0 < 1 - σ := by linarith
  -- ψ = (1-u) log((1-u)/(1-σ))
  have hwσ : w / σ = u⁻¹ := by rw [hu, inv_div]
  have hpsi : psi σ u w = (1 - u) * Real.log ((1 - u) / (1 - σ)) := by
    rw [psi, hwσ, binEntropy, Real.log_div h1u.ne' h1σ.ne', Real.log_inv, Real.log_inv]
    ring
  rw [hpsi]
  -- log x ≤ x - 1
  have hlog := Real.log_le_sub_one_of_pos (div_pos h1u h1σ)
  have h1 : (1 - u) * Real.log ((1 - u) / (1 - σ)) ≤ (1 - u) * ((1 - u) / (1 - σ) - 1) :=
    mul_le_mul_of_nonneg_left hlog h1u.le
  have e : (1 - u) * ((1 - u) / (1 - σ) - 1) = (σ - u) + (σ - u) ^ 2 / (1 - σ) := by
    field_simp; ring
  have h2 : (σ - u) ^ 2 / (1 - σ) ≤ 2 * (σ / η) ^ 2 := by
    rw [div_le_iff₀ h1σ]
    have hsq : (σ - u) ^ 2 ≤ (σ / η) ^ 2 := by
      have : 0 ≤ u - σ := by linarith
      have : u - σ ≤ σ / η := by linarith
      nlinarith
    nlinarith [sq_nonneg (σ / η)]
  have h3 : 2 * (σ / η) ^ 2 ≤ 4 * σ ^ 2 / η ^ 2 := by
    rw [div_pow]; have : 0 ≤ σ ^ 2 / η ^ 2 := by positivity
    rw [mul_div_assoc]; linarith
  linarith

/-- Bernoulli relative entropy `KL(u‖p) = u log(u/p) + (1-u) log((1-u)/(1-p))`, written as
`-h(u) - u log p - (1-u) log(1-p)` (equal for `u ∈ [0,1]`, `p ∈ (0,1)`). -/
noncomputable def klB (u p : ℝ) : ℝ := -binEntropy u - u * Real.log p - (1 - u) * Real.log (1 - p)

theorem klB_self {p : ℝ} : klB p p = 0 := by
  unfold klB; rw [binEntropy, Real.log_inv, Real.log_inv]; ring

/-- lem:charge, Step 3: the two secants of the convex function `u ↦ KL(u‖p)` from `p`. -/
theorem klB_secant {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    klB u p ≤ max (u - p) 0 / (1 - p) * Real.log (1 / p)
      + max (p - u) 0 / p * Real.log (1 / (1 - p)) := by
  have hq : 0 < 1 - p := by linarith
  have hconc := Real.strictConcave_binEntropy.concaveOn.2
  have hA0 : 0 ≤ Real.log (1 / p) := Real.log_nonneg (by rw [le_div_iff₀ hp0]; linarith)
  have hB0 : 0 ≤ Real.log (1 / (1 - p)) := Real.log_nonneg (by rw [le_div_iff₀ hq]; linarith)
  rcases le_total p u with hpu | hup
  · -- u = (1-t) p + t·1
    set t := (u - p) / (1 - p) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hq.le
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hq]; linarith
    have hu : (1 - t) * p + t * 1 = u := by rw [ht]; field_simp; ring
    have hc := hconc (x := p) (y := 1) ⟨hp0.le, hp1.le⟩ ⟨zero_le_one, le_rfl⟩
      (a := 1 - t) (b := t) (by linarith) ht0 (by ring)
    simp only [smul_eq_mul, binEntropy_one, mul_zero, add_zero] at hc
    rw [hu] at hc
    rw [max_eq_left (by linarith), max_eq_right (by linarith), zero_div, zero_mul, add_zero, ← ht]
    unfold klB
    have hh : binEntropy p = -(p * Real.log p) - (1 - p) * Real.log (1 - p) := by
      rw [binEntropy, Real.log_inv, Real.log_inv]; ring
    rw [hh] at hc
    rw [one_div, Real.log_inv]
    have e1 : (1 - u) * Real.log (1 - p) = (1 - t) * (1 - p) * Real.log (1 - p) := by
      rw [← hu]; ring
    have e2 : u * Real.log p = (1 - t) * p * Real.log p + t * Real.log p := by rw [← hu]; ring
    rw [e1, e2]
    nlinarith
  · -- u = (1-t) p + t·0
    set t := (p - u) / p with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hp0.le
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hp0]; linarith
    have hu : (1 - t) * p = u := by rw [ht]; field_simp; ring
    have hc := hconc (x := p) (y := 0) ⟨hp0.le, hp1.le⟩ ⟨le_rfl, zero_le_one⟩
      (a := 1 - t) (b := t) (by linarith) ht0 (by ring)
    simp only [smul_eq_mul, binEntropy_zero, mul_zero, add_zero] at hc
    rw [hu] at hc
    rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_div, zero_mul, zero_add, ← ht]
    unfold klB
    have hh : binEntropy p = -(p * Real.log p) - (1 - p) * Real.log (1 - p) := by
      rw [binEntropy, Real.log_inv, Real.log_inv]; ring
    rw [hh] at hc
    rw [one_div, Real.log_inv]
    have e1 : (1 - u) * Real.log (1 - p)
        = (1 - t) * (1 - p) * Real.log (1 - p) + t * Real.log (1 - p) := by rw [← hu]; ring
    have e2 : u * Real.log p = (1 - t) * p * Real.log p := by rw [← hu]
    rw [e1, e2]
    nlinarith

end ReadB
