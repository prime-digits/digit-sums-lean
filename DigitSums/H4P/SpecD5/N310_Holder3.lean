import Mathlib

/-! N3.10 (Q12954): three-factor Holder, Step 4 of app:lms.
  `‖∑ c_h E_h‖² ≤ (∑|c_h|^p)^{2/p} (max‖E_h‖²)^{(2-p)/p} (∑‖E_h‖²)^{2(p-1)/p}`, 1 < p ≤ 2. -/

namespace LMSHolder3
open Finset

/-- Real, nonnegative version. `M` bounds every `e i`. -/
theorem holder3_real {ι : Type*} (s : Finset ι) (c e : ι → ℝ) {p M : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hM0' : 0 ≤ M) (hc : ∀ i ∈ s, 0 ≤ c i) (he : ∀ i ∈ s, 0 ≤ e i)
    (hM : ∀ i ∈ s, e i ≤ M) :
    (∑ i ∈ s, c i * e i) ^ 2 ≤
      (∑ i ∈ s, c i ^ p) ^ (2 / p) * (M ^ 2) ^ ((2 - p) / p) *
        (∑ i ∈ s, e i ^ 2) ^ (2 * (p - 1) / p) := by
  set q : ℝ := p / (p - 1) with hq
  have hp0 : 0 < p := by linarith
  have hp1' : 0 < p - 1 := by linarith
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hq2 : 2 ≤ q := by rw [hq, le_div_iff₀ hp1']; linarith
  have hq0 : 0 < q := by linarith
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq hc he
  set A := ∑ i ∈ s, c i ^ p with hA
  set B := ∑ i ∈ s, e i ^ q with hB
  set E := ∑ i ∈ s, e i ^ 2 with hE
  have hA0 : 0 ≤ A := sum_nonneg fun i hi => Real.rpow_nonneg (hc i hi) _
  have hB0 : 0 ≤ B := sum_nonneg fun i hi => Real.rpow_nonneg (he i hi) _
  have hE0 : 0 ≤ E := sum_nonneg fun i hi => sq_nonneg _
  have hM0 : 0 ≤ M := hM0'
  -- e^q ≤ M^(q-2) e^2
  have hBle : B ≤ M ^ (q - 2) * E := by
    rw [hE, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h1 : e i ^ (q - 2) ≤ M ^ (q - 2) :=
      Real.rpow_le_rpow (he i hi) (hM i hi) (by linarith)
    have h2 : e i ^ q = e i ^ (q - 2) * e i ^ (2:ℝ) := by
      rw [← Real.rpow_add' (he i hi) (by linarith)]; congr 1; ring
    rw [h2, Real.rpow_two]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hS0 : 0 ≤ ∑ i ∈ s, c i * e i := sum_nonneg fun i hi => mul_nonneg (hc i hi) (he i hi)
  have hsq : (∑ i ∈ s, c i * e i) ^ 2 ≤ (A ^ (1 / p) * B ^ (1 / q)) ^ 2 :=
    pow_le_pow_left₀ hS0 hH 2
  refine hsq.trans ?_
  have hMq : (0:ℝ) ≤ M ^ (q - 2) := Real.rpow_nonneg hM0' _
  have e1 : 2 / q = 2 * (p - 1) / p := by rw [hq]; field_simp
  have e2 : (q - 2) / q = (2 - p) / p := by rw [hq]; field_simp; ring
  have hB2 : B ^ (2 / q) ≤ (M ^ (q - 2) * E) ^ (2 / q) :=
    Real.rpow_le_rpow hB0 hBle (by positivity)
  have hMM : (M ^ (q - 2)) ^ (2 / q) = (M ^ 2) ^ ((2 - p) / p) := by
    rw [← Real.rpow_mul hM0', ← e2, ← Real.rpow_natCast, ← Real.rpow_mul hM0']
    congr 1; push_cast; field_simp
  calc (A ^ (1 / p) * B ^ (1 / q)) ^ 2
      = A ^ (2 / p) * B ^ (2 / q) := by
        rw [mul_pow, ← Real.rpow_natCast (A ^ (1 / p)), ← Real.rpow_natCast (B ^ (1 / q)),
          ← Real.rpow_mul hA0, ← Real.rpow_mul hB0]
        congr 2 <;> push_cast <;> ring
    _ ≤ A ^ (2 / p) * ((M ^ (q - 2) * E) ^ (2 / q)) :=
        mul_le_mul_of_nonneg_left hB2 (Real.rpow_nonneg hA0 _)
    _ = A ^ (2 / p) * (M ^ 2) ^ ((2 - p) / p) * E ^ (2 * (p - 1) / p) := by
        rw [Real.mul_rpow hMq hE0, hMM, e1]; ring

/-- Normed-space version: `‖∑ c_i • E_i‖²` with scalar coefficients `c : ι → 𝕜`. -/
theorem holder3_norm {ι 𝕜 V : Type*} [NormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (s : Finset ι) (c : ι → 𝕜) (E : ι → V) {p M : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hM0 : 0 ≤ M) (hM : ∀ i ∈ s, ‖E i‖ ≤ M) :
    ‖∑ i ∈ s, c i • E i‖ ^ 2 ≤
      (∑ i ∈ s, ‖c i‖ ^ p) ^ (2 / p) * (M ^ 2) ^ ((2 - p) / p) *
        (∑ i ∈ s, ‖E i‖ ^ 2) ^ (2 * (p - 1) / p) := by
  have h1 : ‖∑ i ∈ s, c i • E i‖ ≤ ∑ i ∈ s, ‖c i‖ * ‖E i‖ :=
    (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_smul _ _).le)
  have h2 := holder3_real s (fun i => ‖c i‖) (fun i => ‖E i‖) hp1 hp2 hM0
    (fun i _ => norm_nonneg _) (fun i _ => norm_nonneg _) hM
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

end LMSHolder3
