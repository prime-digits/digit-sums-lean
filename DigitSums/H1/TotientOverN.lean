import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem totient_div_eq (d : ℕ) (hd : 1 ≤ d) :
    (Nat.totient d : ℝ) / d = ∑ k ∈ d.divisors, (ArithmeticFunction.moebius k : ℝ) / k := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun n => (Nat.totient n : ℝ)) (g := fun n => (n : ℝ))).mp (by
      intro n _
      exact_mod_cast Nat.sum_totient n) d hd
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius a : ℝ) * (b : ℝ))] at h
  rw [← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ∣ d := Nat.dvd_of_mem_divisors hk
  have hk0 : (k : ℝ) ≠ 0 := by
    have : 0 < k := Nat.pos_of_mem_divisors hk
    positivity
  have hd0 : (d : ℝ) ≠ 0 := by
    have : 0 < d := hd
    positivity
  have : ((d / k : ℕ) : ℝ) = (d : ℝ) / k := Nat.cast_div hkd hk0
  rw [this]
  field_simp

end DigitSums.H1
