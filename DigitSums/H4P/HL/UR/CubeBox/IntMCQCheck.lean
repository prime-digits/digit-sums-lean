import DigitSums.H4P.HL.UR.CubeBox.IntMCQ

/-!
# App. G, degree 2: the identity behind the failing same-path test (G3-CORNERS §15.3)

At d = 2 the slopes of two labels at the same corner differ by a constant:
`a_{ω,ι} - a_{ω,ι'} = 2 a₂ m (ρ_ι - ρ_{ι'})` for every evaluation point (`labSlope_diff`), so
on the identity line `l/U + n/V = 0` the d ≥ 3 mixed test `l a_{0,0}/U + n a_{0,ι}/V` is the
sample-independent constant `-l · 2a₂m σ_ι / U` (`sameCornerTest_const`).
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCQ

/-- **PROVED**: for `natDegree P = 2`, the derivatives of `P(m x + r)` and `P(m x + r')` differ
by the constant `2 a₂ m (r - r')`. -/
theorem labSlope_diff (P : ℤ[X]) (hP : P.natDegree = 2) (m : ℤ) (r r' z : ℤ) :
    (derivative (P.comp (C m * X + C r))).eval z
      - (derivative (P.comp (C m * X + C r'))).eval z = 2 * P.coeff 2 * m * (r - r') := by
  have hd1 : (derivative P).natDegree ≤ 1 := by
    have := natDegree_derivative_le P
    omega
  have hd := eq_X_add_C_of_natDegree_le_one hd1
  have hc1 : (derivative P).coeff 1 = P.coeff 2 * 2 := by
    rw [coeff_derivative]; norm_num
  simp only [derivative_comp, eval_mul, eval_comp, derivative_add, derivative_mul,
    derivative_C, derivative_X, zero_mul, zero_add, mul_one, add_zero, eval_C]
  rw [hd]
  simp only [eval_add, eval_mul, eval_C, eval_X, hc1]
  ring

/-- **PROVED**: on the identity line the same-path mixed test value does not depend on the
evaluation point (d = 2). -/
theorem sameCornerTest_const (P : ℤ[X]) (hP : P.natDegree = 2) (m : ℤ) (r r' : ℤ)
    (l n : ℤ) (U V : ℝ) (hline : (l : ℝ) / U + n / V = 0) (z : ℤ) :
    (l : ℝ) * (((derivative (P.comp (C m * X + C r))).eval z : ℤ) : ℝ) / U
      + n * (((derivative (P.comp (C m * X + C r'))).eval z : ℤ) : ℝ) / V
      = -((l : ℝ) * ((2 * P.coeff 2 * m * (r' - r) : ℤ) : ℝ) / U) := by
  have h := labSlope_diff P hP m r' r z
  have hn : (n : ℝ) / V = -((l : ℝ) / U) := by linarith
  set A := (((derivative (P.comp (C m * X + C r))).eval z : ℤ) : ℝ)
  set B := (((derivative (P.comp (C m * X + C r'))).eval z : ℤ) : ℝ)
  have hB : B = A + ((2 * P.coeff 2 * m * (r' - r) : ℤ) : ℝ) := by
    have : ((((derivative (P.comp (C m * X + C r'))).eval z
        - (derivative (P.comp (C m * X + C r))).eval z : ℤ)) : ℝ)
        = ((2 * P.coeff 2 * m * (r' - r) : ℤ) : ℝ) := by rw [h]
    push_cast at this ⊢
    linarith
  have e1 : (n : ℝ) * B / V = (n / V) * B := by ring
  rw [e1, hn, hB]
  ring

end H4P.HL.UR.DC.IntMCQ

#print axioms H4P.HL.UR.DC.IntMCQ.labSlope_diff
#print axioms H4P.HL.UR.DC.IntMCQ.sameCornerTest_const
