import DigitSums.H1.D1220.B3PCFNodeC

/-!
# D1220 / (b3): PCF-7c, part E: the coefficient bound
-/

namespace D1220.B3

open scoped BigOperators Classical

theorem coeff_bound (n CT C5 CJ C6J k1 e1 C6 : ℝ) (hn : 1 ≤ n) (hCT : 0 ≤ CT) (hCJ : 0 ≤ CJ)
    (hk1 : 0 ≤ k1) (he1 : 0 ≤ e1) (h5 : C5 + 1 ≤ C6) (hJ : C6J + 2 ≤ C6) :
    CT * n ^ C5 * k1 * e1 * n + (2 + e1 * k1 * n) * (k1 * n) * (CJ * n ^ C6J) ≤
      (CT * k1 * e1 + (2 + e1 * k1) * k1 * CJ) * n ^ C6 := by
  have hn0 : 0 < n := by linarith
  have h1 : n ^ C5 * n ≤ n ^ C6 := by
    rw [← Real.rpow_add_one hn0.ne']
    exact Real.rpow_le_rpow_of_exponent_le hn h5
  have h2 : n ^ C6J * (n * n) ≤ n ^ C6 := by
    have e : n ^ C6J * (n * n) = n ^ (C6J + 2) := by
      rw [Real.rpow_add hn0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [e]; exact Real.rpow_le_rpow_of_exponent_le hn hJ
  have hnJ : 0 ≤ n ^ C6J := by positivity
  have t1 : CT * n ^ C5 * k1 * e1 * n ≤ CT * k1 * e1 * n ^ C6 := by
    have : CT * n ^ C5 * k1 * e1 * n = (CT * k1 * e1) * (n ^ C5 * n) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have t2 : (2 + e1 * k1 * n) * (k1 * n) * (CJ * n ^ C6J) ≤ (2 + e1 * k1) * k1 * CJ * n ^ C6 := by
    have a1 : 2 + e1 * k1 * n ≤ (2 + e1 * k1) * n := by nlinarith [mul_nonneg he1 hk1]
    have a2 : (2 + e1 * k1 * n) * (k1 * n) * (CJ * n ^ C6J) ≤
        ((2 + e1 * k1) * n) * (k1 * n) * (CJ * n ^ C6J) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right a1 (by positivity)
    refine a2.trans ?_
    have : ((2 + e1 * k1) * n) * (k1 * n) * (CJ * n ^ C6J) = ((2 + e1 * k1) * k1 * CJ) * (n ^ C6J * (n * n)) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

end D1220.B3
