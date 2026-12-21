import Mathlib
import DigitSums.H1.Q13246.Euler
import DigitSums.H1.Q13246.LogSum
import DigitSums.H1.Q13246.Core1
import DigitSums.H1.Q13246.Core2
import DigitSums.H1.Q13246.Core6

open Real MeasureTheory
noncomputable section
namespace DigitSums.H1.Q13246

theorem log_pi_le : Real.log π ≤ 1.146 := by
  have hpi : π < 3.1416 := Real.pi_lt_d4
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : ∑ i ∈ Finset.range 5, (0.146 : ℝ) ^ i / (Nat.factorial i : ℝ) ≤ Real.exp 0.146 :=
    Real.sum_le_exp_of_nonneg (by norm_num) 5
  have h3 : (1.1571 : ℝ) ≤ Real.exp 0.146 := by
    refine le_trans ?_ h2
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have h4 : Real.exp 1.146 = Real.exp 1 * Real.exp 0.146 := by
    rw [← Real.exp_add]; norm_num
  have h5 : π < Real.exp 1.146 := by
    rw [h4]
    have : (3.1416 : ℝ) < 2.7182818283 * 1.1571 := by norm_num
    nlinarith [Real.exp_pos 0.146, Real.exp_pos 1]
  calc Real.log π ≤ Real.log (Real.exp 1.146) := Real.log_le_log Real.pi_pos h5.le
    _ = 1.146 := Real.log_exp _

theorem c1_numeric : (1 - 4 / π ^ 2) * (1 + 2 * Real.log π) + 0.511 ≤ 2.47 := by
  have hpi : π < 3.1416 := Real.pi_lt_d4
  have hpi' : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hL := log_pi_le
  have hL0 : 0 ≤ Real.log π := Real.log_nonneg (by linarith)
  have hsq : π ^ 2 < 9.8697 := by nlinarith
  have hc0 : 1 - 4 / π ^ 2 ≤ 0.5948 := by
    have : 0.4052 ≤ 4 / π ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hc0' : 0 ≤ 1 - 4 / π ^ 2 := by
    have : 4 / π ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  nlinarith [mul_le_mul hc0 (show 1 + 2 * Real.log π ≤ 3.292 by linarith) (by linarith) (by norm_num)]


theorem small_angle_entropy (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    ∑' k : ℤ, Real.negMulLog (qk u k) ≤
      (1 - 4 / π ^ 2) * Real.sin (π * u) ^ 2 * Real.log (1 / Real.sin (π * u) ^ 2) +
        2.47 * Real.sin (π * u) ^ 2 := by
  classical
  have hpi := Real.pi_pos
  have hu1 : u < 1 := by linarith
  have hz : 0 < Real.sin (π * u) ^ 2 := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := π * u) (by positivity) (by nlinarith)
    positivity
  have hz1 : Real.sin (π * u) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  set z := Real.sin (π * u) ^ 2 with hzdef
  have hnz : ∀ k : ℤ, k ≠ 0 → u + (k : ℝ) ≠ 0 := by
    intro k hk h
    have := nonint_of_unit u hu0 hu1 (-k)
    apply this; push_cast; linarith
  have hq := qk_hasSum_one u hu0 hu1
  have hs := summable_negMulLog_qk u hu0 hu1
  obtain ⟨hBs, hBle⟩ := log_sum_bound u hu0 hu
  have hA : HasSum (Function.update (qk u) 0 0) (0 - qk u 0 + 1) := hq.update 0 0
  have hC : HasSum (Function.update (fun k : ℤ => Real.negMulLog (qk u k)) 0 0)
      (0 - Real.negMulLog (qk u 0) + ∑' k : ℤ, Real.negMulLog (qk u k)) := hs.hasSum.update 0 0
  have hB : HasSum (fun k : ℤ => if k = 0 then (0 : ℝ) else Real.log ((u + k) ^ 2) / (u + k) ^ 2)
      (∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.log ((u + k) ^ 2) / (u + k) ^ 2) := hBs.hasSum
  set Bsum := ∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.log ((u + k) ^ 2) / (u + k) ^ 2 with hBsum
  set S := ∑' k : ℤ, Real.negMulLog (qk u k) with hS
  have hcomb := (hA.mul_right (2 * Real.log π + Real.log (1 / z))).add (hB.mul_left (z / π ^ 2))
  have hfun : Function.update (fun k : ℤ => Real.negMulLog (qk u k)) 0 0 =
      fun k : ℤ => Function.update (qk u) 0 0 k * (2 * Real.log π + Real.log (1 / z)) +
        z / π ^ 2 * (if k = 0 then (0 : ℝ) else Real.log ((u + k) ^ 2) / (u + k) ^ 2) := by
    funext k
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [Function.update_of_ne hk, hk, if_false]
      have hne := hnz k hk
      have hqpos : 0 < qk u k := by
        unfold qk
        have : 0 < (u + (k : ℝ)) ^ 2 := by positivity
        positivity
      have hq' : qk u k = z / (π ^ 2 * (u + k) ^ 2) := rfl
      have hlog : Real.log (qk u k) = Real.log z - Real.log (π ^ 2 * (u + k) ^ 2) := by
        rw [hq', Real.log_div hz.ne' (by positivity)]
      have hlog2 : Real.log (π ^ 2 * (u + k) ^ 2) = 2 * Real.log π + Real.log ((u + k) ^ 2) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
      have hlog3 : Real.log (1 / z) = - Real.log z := by rw [one_div, Real.log_inv]
      simp only [Real.negMulLog]
      rw [hlog, hlog2, hlog3, hq']
      field_simp
      ring
  rw [hfun] at hC
  have hEq := hC.unique hcomb
  have hq0 : 0 ≤ qk u 0 := qk_nonneg u 0
  have hq01 : qk u 0 ≤ 1 := qk_le_one u hu0 hu1 0
  have hphi0 : Real.negMulLog (qk u 0) ≤ 1 - qk u 0 := Real.negMulLog_le_one_sub_self hq0
  have hr := one_sub_q0_le u hu0 hu
  have hlog1 : 0 ≤ Real.log (1 / z) := Real.log_nonneg (one_le_one_div hz hz1)
  have hlogpi : 0 ≤ Real.log π := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hK : 0 ≤ 2 * Real.log π + Real.log (1 / z) := by linarith
  have hc1 := c1_numeric
  have hc0 : 0 ≤ 1 - 4 / π ^ 2 := by
    have : 4 / π ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    linarith
  have hS1 : S = Real.negMulLog (qk u 0) + ((1 - qk u 0) * (2 * Real.log π + Real.log (1 / z)) +
      z / π ^ 2 * Bsum) := by linarith
  have hB2 : z / π ^ 2 * Bsum ≤ z / π ^ 2 * (0.511 * π ^ 2) :=
    mul_le_mul_of_nonneg_left hBle (by positivity)
  have hB3 : z / π ^ 2 * (0.511 * π ^ 2) = 0.511 * z := by field_simp
  have hmul : (1 - qk u 0) * (2 * Real.log π + Real.log (1 / z)) ≤
      (1 - 4 / π ^ 2) * z * (2 * Real.log π + Real.log (1 / z)) := by
    have := mul_le_mul_of_nonneg_right hr hK
    simpa [hzdef, mul_assoc] using this
  have hfin : (1 - 4 / π ^ 2) * z * (1 + 2 * Real.log π) + 0.511 * z ≤ 2.47 * z := by
    nlinarith [mul_le_mul_of_nonneg_right hc1 hz.le]
  rw [hS1]
  nlinarith [hphi0, hmul, hB2, hB3, hfin]

end DigitSums.H1.Q13246
end
