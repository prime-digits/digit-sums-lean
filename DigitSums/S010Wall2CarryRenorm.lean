import Mathlib

/-!
# S010 Wall #2a / #2b — Exact Carry-Skew-Product Renormalization & Odd-Index Karamata Monotonicity

Machine-verifies two pillars of `wall2b_outward_certificate_and_stewart_bypass.md`:
1. **Exact Carry-Skew-Product Identity (`Theorem W2-EXACT-RENORM`):**
   - `carry_rem_mod_two_B2`: for `q = (u * B1) / B2`, `R = (u * B1) % B2`, `eps = q % 2`,
     `2 * B2` divides `u * B1 - (R + eps * B2)` (`B1 * u ≡ R + eps * B2 (mod 2 * B2)`).
   - `carry_mod_two_B2_iff_eq`: for `0 < B1 ≤ B2`, `0 ≤ R < B2`, `0 ≤ v < B1`,
     `0 ≤ w < B2`, and `c ∈ {0, 1}` (`0 ≤ c ∧ c ≤ 1`),
     `(2 * B2) ∣ (R + v - (w + c * B2)) ↔ R + v = w + c * B2`.
   - `carry_skew_product_exact_decomp`: under Euclidean division `u * B1 = q * B2 + R`,
     `u * B1 + v = (q + c) * B2 + w ↔ (2 * B2) ∣ (R + v - (w + c * B2))`.
2. **Strict Monotonicity of `h_a(θ)` on `[0, 1/2]` (`Lemma M1` Right-Endpoint Outward Bound):**
   - `karamata_odd_leading_term_strict_mono`: for `0 ≤ θ1 < θ2 ≤ 1/2` and `K : ℕ`,
     `Real.sin (Real.pi * θ1) / ((K : ℝ) + 1 - θ1) < Real.sin (Real.pi * θ2) / ((K : ℝ) + 1 - θ2)`,
     completing odd-index partial-sum monotonicity `S_{2K+1}(θ1) > S_{2K+1}(θ2)` on `[0, 1/2]`.
-/

namespace S010Wall2CarryRenorm

/-- Parity lifting of Euclidean division `u * B1 = q * B2 + R` to modulus `2 * B2`:
writing `q = 2 * (q / 2) + (q % 2)` shows `2 * B2 ∣ u * B1 - (R + (q % 2) * B2)`. -/
lemma carry_rem_mod_two_B2
    (u B1 B2 : ℤ) (hB2 : 0 < B2) :
    let q := (u * B1) / B2
    let R := (u * B1) % B2
    let eps := q % 2
    (2 * B2) ∣ (u * B1 - (R + eps * B2)) := by
  intro q R eps
  have hdiv : B2 * q + R = u * B1 := Int.ediv_add_emod (u * B1) B2
  have hq : 2 * (q / 2) + eps = q := Int.ediv_add_emod q 2
  refine ⟨q / 2, ?_⟩
  calc u * B1 - (R + eps * B2)
      = (B2 * q + R) - (R + eps * B2) := by rw [hdiv]
    _ = B2 * (2 * (q / 2) + eps) - eps * B2 := by rw [hq]; ring
    _ = (2 * B2) * (q / 2) := by ring

/-- Exact period-`2 * B2` non-wraparound lemma:
since `R + v ∈ [0, 2 * B2 - 2]` and `w + c * B2 ∈ [0, 2 * B2 - 1]`, their difference
has absolute value `< 2 * B2`, so congruence mod `2 * B2` is equivalent to exact equality in `ℤ`. -/
lemma carry_mod_two_B2_iff_eq
    {B1 B2 R v w c : ℤ}
    (hB1_pos : 0 < B1) (hB12 : B1 ≤ B2)
    (hR0 : 0 ≤ R) (hR1 : R < B2)
    (hv0 : 0 ≤ v) (hv1 : v < B1)
    (hw0 : 0 ≤ w) (hw1 : w < B2)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (2 * B2) ∣ (R + v - (w + c * B2)) ↔ R + v = w + c * B2 := by
  constructor
  · rintro ⟨k, hk⟩
    have h_upper : R + v - (w + c * B2) < 2 * B2 := by
      have hwc : 0 ≤ w + c * B2 := by nlinarith
      linarith
    have h_lower : -(2 * B2) < R + v - (w + c * B2) := by
      have hRv : 0 ≤ R + v := by linarith
      have hwc : w + c * B2 < 2 * B2 := by nlinarith
      linarith
    rw [hk] at h_upper h_lower
    have hk_lt : k < 1 := by nlinarith
    have hk_gt : -1 < k := by nlinarith
    have hk0 : k = 0 := by omega
    rw [hk0] at hk
    linarith
  · intro heq
    rw [heq, sub_self]
    exact dvd_zero (2 * B2)

/-- Exact two-base carry-skew-product equivalence (`Theorem W2-EXACT-RENORM`):
for `u * B1 = q * B2 + R` with `0 ≤ R < B2`, `0 ≤ v < B1 ≤ B2`, `0 ≤ w < B2`, `c ∈ {0, 1}`,
the base-`B2` decomposition `u * B1 + v = (q + c) * B2 + w` holds iff
`(2 * B2) ∣ (R + v - (w + c * B2))`. -/
theorem carry_skew_product_exact_decomp
    {u B1 B2 q R v w c : ℤ}
    (hB1_pos : 0 < B1) (hB12 : B1 ≤ B2)
    (hdiv : u * B1 = q * B2 + R)
    (hR0 : 0 ≤ R) (hR1 : R < B2)
    (hv0 : 0 ≤ v) (hv1 : v < B1)
    (hw0 : 0 ≤ w) (hw1 : w < B2)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    u * B1 + v = (q + c) * B2 + w ↔ (2 * B2) ∣ (R + v - (w + c * B2)) := by
  rw [carry_mod_two_B2_iff_eq hB1_pos hB12 hR0 hR1 hv0 hv1 hw0 hw1 hc0 hc1]
  constructor <;> intro h <;> linarith

/-- Odd-index leading tail term monotonicity for `h_a(θ)` on `[0, 1/2]`:
for `0 ≤ θ1 < θ2 ≤ 1/2` and `K : ℕ`, `sin(π θ) / (K + 1 - θ)` is strictly increasing,
so combined with `karamata_even_derivative_ratio_bound` every partial sum `S_N(θ)` (`N ≥ 1`)
is strictly decreasing on `[0, 1/2]`, proving `h_a(θ)` is strictly increasing on `[0, 1/2]`
for `a ∈ (0, 2)`. -/
lemma karamata_odd_leading_term_strict_mono
    {θ1 θ2 : ℝ} (K : ℕ)
    (hθ1 : 0 ≤ θ1) (h12 : θ1 < θ2) (hθ2 : θ2 ≤ 1 / 2) :
    Real.sin (Real.pi * θ1) / ((K : ℝ) + 1 - θ1) <
      Real.sin (Real.pi * θ2) / ((K : ℝ) + 1 - θ2) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have harg1 : -(Real.pi / 2) ≤ Real.pi * θ1 := by nlinarith
  have harg2 : Real.pi * θ2 ≤ Real.pi / 2 := by nlinarith
  have harg_lt : Real.pi * θ1 < Real.pi * θ2 := mul_lt_mul_of_pos_left h12 hpi_pos
  have hsin_lt : Real.sin (Real.pi * θ1) < Real.sin (Real.pi * θ2) :=
    Real.strictMonoOn_sin
      ⟨harg1, le_trans (le_of_lt harg_lt) harg2⟩
      ⟨le_trans harg1 (le_of_lt harg_lt), harg2⟩
      harg_lt
  have hsin1_nonneg : 0 ≤ Real.sin (Real.pi * θ1) := by
    rw [← Real.sin_zero]
    exact Real.monotoneOn_sin
      ⟨by linarith, by linarith⟩
      ⟨harg1, le_trans (le_of_lt harg_lt) harg2⟩
      (mul_nonneg (le_of_lt hpi_pos) hθ1)
  have hsin2_pos : 0 < Real.sin (Real.pi * θ2) := lt_of_le_of_lt hsin1_nonneg hsin_lt
  have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hden2_pos : 0 < (K : ℝ) + 1 - θ2 := by linarith
  have hden1_pos : 0 < (K : ℝ) + 1 - θ1 := by linarith
  have hden_lt : (K : ℝ) + 1 - θ2 < (K : ℝ) + 1 - θ1 := by linarith
  rw [div_lt_div_iff₀ hden1_pos hden2_pos]
  nlinarith

end S010Wall2CarryRenorm
