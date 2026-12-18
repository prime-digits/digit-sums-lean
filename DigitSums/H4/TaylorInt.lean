import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

theorem eval_add_eq_sum_hasseDeriv (P : Polynomial ℤ) (z w : ℤ) :
    P.eval (z + w)
      = ∑ i ∈ Finset.range (P.natDegree + 1), (Polynomial.hasseDeriv i P).eval z * w ^ i := by
  have h := Polynomial.taylor_eval z P w
  rw [add_comm w z] at h
  rw [← h, Polynomial.eval_eq_sum_range, Polynomial.natDegree_taylor]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.taylor_coeff]

theorem affine_low_word (P : Polynomial ℤ) (z Q y : ℤ) :
    P.eval (z + Q * y) ≡ P.eval z + Q * y * (Polynomial.derivative P).eval z [ZMOD Q ^ 2] := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion P z (Q * y)
  rw [hk]
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-(k * y ^ 2), by ring⟩

end H4
