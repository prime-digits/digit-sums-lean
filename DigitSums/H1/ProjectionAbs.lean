import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.RamanujanSigma

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem progressionProj_norm_le (m : ℕ) (hm : 1 ≤ m) (T : ℝ) (n : ℤ) :
    ‖(1 / (m : ℂ)) * ∑ r ∈ m.divisors.filter (fun r : ℕ => T ≤ (r : ℝ)), ramanujan r n‖
      ≤ (m.divisors.card : ℝ) * (∑ d ∈ (Int.gcd n m).divisors, (d : ℝ)) / m := by
  have hm0 : m ≠ 0 := by omega
  set S : ℝ := ∑ d ∈ (Int.gcd n m).divisors, (d : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hterm : ∀ r ∈ m.divisors.filter (fun r : ℕ => T ≤ (r : ℝ)), ‖ramanujan r n‖ ≤ S := by
    intro r hr
    rw [Finset.mem_filter, Nat.mem_divisors] at hr
    have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hr.1.1 (by omega)
    refine (ramanujan_norm_le_sigma r hr1 n).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
    intro d hd
    rw [Nat.mem_divisors] at hd ⊢
    refine ⟨?_, ?_⟩
    · have hd1 : (d : ℤ) ∣ ((Int.gcd n r : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd.1
      have hdn : (d : ℤ) ∣ n := hd1.trans (Int.gcd_dvd_left _ _)
      have hdr : (d : ℤ) ∣ (r : ℤ) := hd1.trans (Int.gcd_dvd_right _ _)
      have hdm : (d : ℤ) ∣ (m : ℤ) := hdr.trans (Int.natCast_dvd_natCast.mpr hr.1.1)
      exact_mod_cast Int.dvd_gcd hdn hdm
    · intro h
      have := Int.gcd_eq_zero_iff.mp h
      omega
  rw [norm_mul]
  have h1 : ‖(1 / (m : ℂ))‖ = 1 / (m : ℝ) := by simp
  rw [h1]
  have h2 : ‖∑ r ∈ m.divisors.filter (fun r : ℕ => T ≤ (r : ℝ)), ramanujan r n‖
      ≤ (m.divisors.card : ℝ) * S := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hS0
  calc 1 / (m : ℝ) * _ ≤ 1 / (m : ℝ) * ((m.divisors.card : ℝ) * S) := by gcongr
    _ = _ := by field_simp

end DigitSums.H1
