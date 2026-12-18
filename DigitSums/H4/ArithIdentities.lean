import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

theorem vonMangoldt_eq_moebius_mul_log :
    (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ)
      = ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)
          * ArithmeticFunction.log :=
  ArithmeticFunction.moebius_mul_log_eq_vonMangoldt.symm

/-- indicator of the nonzero squares. -/
def sqInd : ArithmeticFunction ℤ := ⟨fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩

theorem sqInd_apply (n : ℕ) : sqInd n = if n ≠ 0 ∧ IsSquare n then 1 else 0 := rfl

theorem sqInd_isMultiplicative : ArithmeticFunction.IsMultiplicative sqInd := by
  refine ⟨by simp [sqInd_apply], ?_⟩
  intro m n hmn
  by_cases hm : m = 0
  · simp [sqInd_apply, hm]
  by_cases hn : n = 0
  · simp [sqInd_apply, hn]
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  have key : IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
    rw [Nat.isSquare_iff_even_factorization, Nat.isSquare_iff_even_factorization,
      Nat.isSquare_iff_even_factorization]
    have disj : ∀ p, p.Prime → m.factorization p = 0 ∨ n.factorization p = 0 := by
      intro p hp
      by_cases h : p ∣ m
      · right
        exact Nat.factorization_eq_zero_of_not_dvd
          (fun h' => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hmn h h'))
      · left; exact Nat.factorization_eq_zero_of_not_dvd h
    constructor
    · intro h
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;>
      · have := h p hp
        rw [Nat.factorization_mul hm hn, Finsupp.add_apply] at this
        rcases disj p hp with h0 | h0
        · rw [h0, zero_add] at this
          first | exact this | (rw [h0]; exact ⟨0, rfl⟩)
        · rw [h0, add_zero] at this
          first | exact this | (rw [h0]; exact ⟨0, rfl⟩)
    · rintro ⟨h1, h2⟩ p hp
      rw [Nat.factorization_mul hm hn, Finsupp.add_apply]
      exact (h1 p hp).add (h2 p hp)
  simp only [sqInd_apply, ne_eq, hm, hn, hmn0, not_false_eq_true, true_and, key]
  by_cases a : IsSquare m <;> by_cases b : IsSquare n <;> simp [a, b]

theorem sqInd_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sqInd (p ^ k) = if Even k then 1 else 0 := by
  have h0 : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  have : IsSquare (p ^ k) ↔ Even k := by
    rw [Nat.isSquare_iff_even_factorization]
    constructor
    · intro h
      have := h p hp
      rwa [hp.factorization_pow, Finsupp.single_eq_same] at this
    · intro h q hq
      rw [hp.factorization_pow, Finsupp.single_apply]
      split_ifs
      · exact h
      · exact ⟨0, rfl⟩
  simp [sqInd_apply, hp.ne_zero, this]

theorem sum_neg_one_pow (k : ℕ) :
    (∑ i ∈ range (k + 1), ((-1 : ℤ) ^ i)) = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd k with h | h
    · have : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using h
      simp [h, this, h.neg_one_pow]
    · have : Even (k + 1) := by simpa [Nat.even_add_one] using h
      have h' : ¬ Even k := Nat.not_even_iff_odd.mpr h
      simp [h', this, h.neg_one_pow]

theorem liouville_mul_zeta :
    (ArithmeticFunction.liouville : ArithmeticFunction ℤ)
      * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) = sqInd := by
  have hm : ArithmeticFunction.IsMultiplicative
      ((ArithmeticFunction.liouville : ArithmeticFunction ℤ)
        * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)) :=
    ArithmeticFunction.isMultiplicative_liouville.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hm _
    sqInd_isMultiplicative).mpr ?_
  intro p k hp
  rw [sqInd_prime_pow hp]
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  rw [← sum_neg_one_pow k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ArithmeticFunction.liouville_apply (pow_ne_zero _ hp.ne_zero),
    ArithmeticFunction.cardFactors_apply_prime_pow hp]

theorem liouville_eq_moebius_mul_sqInd :
    (ArithmeticFunction.liouville : ArithmeticFunction ℤ) = ArithmeticFunction.moebius * sqInd := by
  rw [← liouville_mul_zeta, ← mul_assoc, mul_comm (ArithmeticFunction.moebius : ArithmeticFunction ℤ),
    mul_assoc, ArithmeticFunction.moebius_mul_coe_zeta, mul_one]

end H4
