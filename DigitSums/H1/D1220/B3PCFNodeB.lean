import DigitSums.H1.D1220.B3PCFNodeA

/-!
# D1220 / (b3): PCF-7c, part B: the real-number bookkeeping
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

theorem combine_bound (n K ε a z X Y CT CJ nJ k1 e1 BJ : ℝ) (hn : 1 ≤ n)
    (hK0 : 0 ≤ K) (hK : K ≤ k1 * n) (hk1 : 0 ≤ k1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hz : 0 ≤ z) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hε0 : 0 ≤ ε) (hε : ε ≤ e1 * a) (he1 : 0 ≤ e1) (hCT : 0 ≤ CT) (hCJ : 0 ≤ CJ) (hnJ : 0 ≤ nJ)
    (hBJ0 : 0 ≤ BJ) (hBJ : BJ ≤ CJ * nJ * (X * a + Y * z)) :
    CT * (K * ε) * X + (2 + ε * K) * (K * BJ) ≤
      (CT * k1 * e1 * n + (2 + e1 * k1 * n) * (k1 * n) * (CJ * nJ)) * (X * a + Y * z) := by
  set Tn := X * a + Y * z with hTn
  have hT0 : 0 ≤ Tn := by positivity
  have haX : X * a ≤ Tn := by rw [hTn]; have : 0 ≤ Y * z := by positivity
                              linarith
  have hεe : ε ≤ e1 := hε.trans (by nlinarith)
  -- first term
  have h1 : CT * (K * ε) * X ≤ CT * k1 * e1 * n * Tn := by
    have h1a : K * ε ≤ (k1 * n) * (e1 * a) := mul_le_mul hK hε hε0 (by positivity)
    have : CT * (K * ε) * X ≤ CT * ((k1 * n) * (e1 * a)) * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1a hCT) hX
    refine this.trans ?_
    have e : CT * ((k1 * n) * (e1 * a)) * X = CT * k1 * e1 * n * (X * a) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left haX (by positivity)
  -- second term
  have h2 : (2 + ε * K) * (K * BJ) ≤ (2 + e1 * k1 * n) * (k1 * n) * (CJ * nJ) * Tn := by
    have hεK : ε * K ≤ e1 * (k1 * n) := mul_le_mul hεe hK hK0 he1
    have hA : 2 + ε * K ≤ 2 + e1 * k1 * n := by nlinarith
    have hB : K * BJ ≤ (k1 * n) * (CJ * nJ * Tn) := mul_le_mul hK hBJ hBJ0 (by positivity)
    calc (2 + ε * K) * (K * BJ) ≤ (2 + e1 * k1 * n) * ((k1 * n) * (CJ * nJ * Tn)) :=
          mul_le_mul hA hB (by positivity) (by positivity)
      _ = _ := by ring
  nlinarith

end D1220.B3
