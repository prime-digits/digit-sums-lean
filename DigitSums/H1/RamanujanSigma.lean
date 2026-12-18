import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.RamanujanFormula

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem ramanujan_norm_le_sigma (r : ℕ) (hr : 1 ≤ r) (n : ℤ) :
    ‖ramanujan r n‖ ≤ ∑ d ∈ (Int.gcd n r).divisors, (d : ℝ) := by
  rw [ramanujan_eq r hr n]
  refine (norm_sum_le _ _).trans ?_
  have hr0 : r ≠ 0 := by omega
  have hsub : r.divisors.filter (fun d : ℕ => (d : ℤ) ∣ n) ⊆ (Int.gcd n r).divisors := by
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, ?_⟩
    · have h1 : (d : ℤ) ∣ n := hd.2
      have h2 : (d : ℤ) ∣ (r : ℤ) := by exact_mod_cast hd.1.1
      exact_mod_cast Int.dvd_gcd h1 h2
    · intro h
      have := Int.gcd_eq_zero_iff.mp h
      omega
  calc ∑ d ∈ r.divisors.filter (fun d : ℕ => (d : ℤ) ∣ n),
        ‖(d : ℂ) * (ArithmeticFunction.moebius (r / d) : ℂ)‖
      ≤ ∑ d ∈ r.divisors.filter (fun d : ℕ => (d : ℤ) ∣ n), (d : ℝ) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [norm_mul]
        have h1 : ‖(ArithmeticFunction.moebius (r / d) : ℂ)‖ ≤ 1 := by
          have := ArithmeticFunction.abs_moebius_le_one (n := r / d)
          have h2 : ‖(ArithmeticFunction.moebius (r / d) : ℂ)‖
              = |((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ)| := by
            rw [← Complex.norm_intCast]
          rw [h2]; exact_mod_cast this
        have h3 : ‖(d : ℂ)‖ = (d : ℝ) := by simp
        rw [h3]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) h1
    _ ≤ ∑ d ∈ (Int.gcd n r).divisors, (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)

end DigitSums.H1
