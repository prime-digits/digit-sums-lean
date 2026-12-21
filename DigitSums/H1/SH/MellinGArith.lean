import DigitSums.H1.SH.MellinGLayer

/-!
# Arithmetic of the dyadic sum (Q13191, R1, step 2)

`∑_{i ≤ I0} (2B/2^i) Z(2^i) ≤ 2B (4 √M√K + 8 K' √s (√M+√K) + 8 R0 s (I0+1))`, where
`Z(T) = 2√M√K + 2K'√(sT)(√M+√K) + 8 R0 s T`.
-/
open Finset
noncomputable section
namespace DigitSums.H1.SH.MellinG

lemma sqrt_pow_two_div_le (i : ℕ) : Real.sqrt ((2 : ℝ) ^ i) / 2 ^ i ≤ (3 / 4 : ℝ) ^ i := by
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  have hs : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ i) := Real.sqrt_pos.mpr h2
  have hsq : Real.sqrt ((2 : ℝ) ^ i) * Real.sqrt ((2 : ℝ) ^ i) = 2 ^ i := Real.mul_self_sqrt h2.le
  -- √(2^i)/2^i = 1/√(2^i)
  have e : Real.sqrt ((2 : ℝ) ^ i) / 2 ^ i = 1 / Real.sqrt ((2 : ℝ) ^ i) := by
    rw [div_eq_div_iff h2.ne' hs.ne', one_mul]; exact hsq
  rw [e, div_le_iff₀ hs]
  -- need 1 ≤ (3/4)^i * √(2^i)
  have h1 : (1 : ℝ) ≤ ((3 / 4 : ℝ) ^ i * Real.sqrt ((2 : ℝ) ^ i)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h2.le, ← pow_mul, show (3 / 4 : ℝ) ^ (i * 2) = ((3 / 4 : ℝ) ^ 2) ^ i by
      rw [pow_mul']]
    rw [← mul_pow]
    exact one_le_pow₀ (by norm_num)
  have h0 : 0 ≤ (3 / 4 : ℝ) ^ i * Real.sqrt ((2 : ℝ) ^ i) := by positivity
  nlinarith [h1, h0]

lemma geom_half_le (n : ℕ) : ∑ i ∈ range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
  rw [range_eq_Ico]
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  norm_num at this ⊢
  linarith

lemma geom_34_le (n : ℕ) : ∑ i ∈ range n, (3 / 4 : ℝ) ^ i ≤ 4 := by
  rw [range_eq_Ico]
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) (x := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
  norm_num at this ⊢
  linarith

theorem arith_dyadic (B sM sK Kp sS R0 s : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ sM) (hK : 0 ≤ sK) (hKp : 0 ≤ Kp)
    (hS : 0 ≤ sS) (hR0 : 0 ≤ R0) (hs : 0 ≤ s) (hsS : sS = Real.sqrt s) (I0 : ℕ) :
    ∑ i ∈ range (I0 + 1), (2 * B / 2 ^ i) *
        (2 * (sM * sK) + 2 * Kp * Real.sqrt (s * 2 ^ i) * (sM + sK) + 8 * R0 * (s * 2 ^ i))
      ≤ 2 * B * (4 * (sM * sK) + 8 * Kp * sS * (sM + sK) + 8 * R0 * s * (I0 + 1)) := by
  have hterm : ∀ i ∈ range (I0 + 1), (2 * B / 2 ^ i) *
        (2 * (sM * sK) + 2 * Kp * Real.sqrt (s * 2 ^ i) * (sM + sK) + 8 * R0 * (s * 2 ^ i))
      ≤ 2 * B * (2 * (sM * sK) * (1 / 2 : ℝ) ^ i + 2 * Kp * sS * (sM + sK) * (3 / 4 : ℝ) ^ i +
          8 * R0 * s) := by
    intro i _
    have h2 : (0 : ℝ) < 2 ^ i := by positivity
    have hsq : Real.sqrt (s * 2 ^ i) = sS * Real.sqrt ((2 : ℝ) ^ i) := by
      rw [Real.sqrt_mul hs, hsS]
    have hb := sqrt_pow_two_div_le i
    have e : (2 * B / 2 ^ i) *
        (2 * (sM * sK) + 2 * Kp * Real.sqrt (s * 2 ^ i) * (sM + sK) + 8 * R0 * (s * 2 ^ i))
        = 2 * B * (2 * (sM * sK) * (1 / 2 : ℝ) ^ i + 2 * Kp * sS * (sM + sK) *
            (Real.sqrt ((2 : ℝ) ^ i) / 2 ^ i) + 8 * R0 * s) := by
      rw [hsq, one_div_pow]; field_simp
    rw [e]
    gcongr
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have g1 := geom_half_le (I0 + 1)
  have g2 := geom_34_le (I0 + 1)
  have c1 : 0 ≤ 2 * (sM * sK) := by positivity
  have c2 : 0 ≤ 2 * Kp * sS * (sM + sK) := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left g1 c1, mul_le_mul_of_nonneg_left g2 c2]


lemma coef_bounds (B : ℝ) (hB : 1 ≤ B) (i : ℕ) :
    min 2 (2 * B / 2 ^ i) ≤ 2 ∧ min 2 (2 * B / 2 ^ i) * 2 ^ i ≤ 2 * B ∧
    min 2 (2 * B / 2 ^ i) * Real.sqrt ((2 : ℝ) ^ i) ≤ 2 * Real.sqrt B := by
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  set c := min 2 (2 * B / 2 ^ i) with hc
  have hc2 : c ≤ 2 := min_le_left _ _
  have hc3 : c ≤ 2 * B / 2 ^ i := min_le_right _ _
  have hc0 : 0 ≤ c := le_min (by norm_num) (by positivity)
  refine ⟨hc2, ?_, ?_⟩
  · calc c * 2 ^ i ≤ 2 * B / 2 ^ i * 2 ^ i := by gcongr
      _ = 2 * B := by field_simp
  · have hsq : (c * Real.sqrt ((2 : ℝ) ^ i)) ^ 2 ≤ (2 * Real.sqrt B) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h2.le, mul_pow, Real.sq_sqrt (by linarith)]
      have : c * c ≤ 2 * (2 * B / 2 ^ i) := mul_le_mul hc2 hc3 hc0 (by norm_num)
      have e : c ^ 2 * 2 ^ i ≤ 4 * B := by
        calc c ^ 2 * 2 ^ i = (c * c) * 2 ^ i := by ring
          _ ≤ 2 * (2 * B / 2 ^ i) * 2 ^ i := by gcongr
          _ = 4 * B := by field_simp; ring
      linarith
    exact le_of_sq_le_sq hsq (by positivity) |> fun h => by simpa using h

theorem arith_dyadic2 (B sM sK Kp R0 s : ℝ) (hB : 1 ≤ B) (hM : 0 ≤ sM) (hK : 0 ≤ sK) (hKp : 0 ≤ Kp)
    (hR0 : 0 ≤ R0) (hs : 0 ≤ s) (I0 : ℕ) :
    ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) *
        (2 * (sM * sK) + 2 * Kp * Real.sqrt (s * 2 ^ i) * (sM + sK) + 8 * R0 * (s * 2 ^ i))
      ≤ (I0 + 1) * (4 * (sM * sK) + 4 * Kp * Real.sqrt (s * B) * (sM + sK) + 16 * R0 * s * B) := by
  have hterm : ∀ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) *
        (2 * (sM * sK) + 2 * Kp * Real.sqrt (s * 2 ^ i) * (sM + sK) + 8 * R0 * (s * 2 ^ i))
      ≤ 4 * (sM * sK) + 4 * Kp * Real.sqrt (s * B) * (sM + sK) + 16 * R0 * s * B := by
    intro i _
    obtain ⟨c1, c2, c3⟩ := coef_bounds B hB i
    set c := min 2 (2 * B / 2 ^ i)
    have hc0 : 0 ≤ c := le_min (by norm_num) (by positivity)
    have hsq : Real.sqrt (s * 2 ^ i) = Real.sqrt s * Real.sqrt ((2 : ℝ) ^ i) := Real.sqrt_mul hs _
    have hsB : Real.sqrt (s * B) = Real.sqrt s * Real.sqrt B := Real.sqrt_mul hs _
    have t1 : c * (2 * (sM * sK)) ≤ 4 * (sM * sK) := by
      have := mul_le_mul_of_nonneg_right c1 (by positivity : 0 ≤ 2 * (sM * sK)); linarith
    have t2 : c * (2 * Kp * Real.sqrt (s * 2 ^ i) * (sM + sK)) ≤
        4 * Kp * Real.sqrt (s * B) * (sM + sK) := by
      rw [hsq, hsB]
      have := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ 2 * Kp * Real.sqrt s * (sM + sK))
      nlinarith [this]
    have t3 : c * (8 * R0 * (s * 2 ^ i)) ≤ 16 * R0 * s * B := by
      have := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 8 * R0 * s)
      nlinarith [this]
    nlinarith [t1, t2, t3]
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end DigitSums.H1.SH.MellinG
