import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem RamanujanTotient_aux_e_norm (x : ℝ) : ‖Spec.e x‖ = 1 := by
  unfold Spec.e
  rw [Complex.norm_exp]
  simp

theorem ramanujan_norm_le_totient (r : ℕ) (n : ℤ) : ‖ramanujan r n‖ ≤ Nat.totient r := by
  unfold ramanujan
  refine (norm_sum_le _ _).trans ?_
  simp only [RamanujanTotient_aux_e_norm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : ((Finset.range r).filter (fun k => Nat.Coprime k r)).card = Nat.totient r := by
    rw [Nat.totient]
    congr 1
    ext k
    simp [Nat.coprime_comm]
  rw [this]

end DigitSums.H1
