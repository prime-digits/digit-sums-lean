import Mathlib

/-!
# Binary digit-sum obstructions

`s n` is the binary digit sum of `n`.  We prove Kummer's identity in base 2,
`s a + s b = s (a + b) + v₂ (C(a + b, a))`, and two families of obstructions to writing a number
as a sum of two parts with equal binary digit sums:

* no split of `2 ^ k - 1` with `k` odd has equal digit sums;
* no split of `4 ^ j` (`j ≥ 1`) into two odd parts has equal digit sums.

As a consequence a power of 4 larger than 4 is not a sum of two primes with equal binary digit sums.
-/

namespace DigitSums

/-- Binary digit sum (number of 1s). -/
def s (n : ℕ) : ℕ := (Nat.digits 2 n).sum

@[simp] theorem s_zero : s 0 = 0 := by simp [s]

/-- Appending a binary digit `0` does not change the digit sum. -/
theorem s_two_mul (n : ℕ) : s (2 * n) = s n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · unfold s
    have h1 : (2 * n) % 2 = 0 := by omega
    have h2 : (2 * n) / 2 = n := by omega
    rw [Nat.digits_of_two_le_of_pos le_rfl (by omega), h1, h2, List.sum_cons, zero_add]

/-- Appending a binary digit `1` raises the digit sum by one. -/
theorem s_two_mul_add_one (n : ℕ) : s (2 * n + 1) = s n + 1 := by
  unfold s
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [Nat.digits_of_two_le_of_pos le_rfl (by omega), h1, h2, List.sum_cons, add_comm]

/-- Legendre's formula in base 2: `s n + v₂ (n!) = n`. -/
theorem s_add_multiplicity_factorial (n : ℕ) : s n + multiplicity 2 n.factorial = n := by
  have h : multiplicity 2 n.factorial = n - (Nat.digits 2 n).sum := by
    simpa using Nat.Prime.sub_one_mul_multiplicity_factorial (n := n) Nat.prime_two
  have hle : (Nat.digits 2 n).sum ≤ n := Nat.digit_sum_le 2 n
  unfold s
  omega

/-- Kummer / Legendre in base 2: `s a + s b = s (a+b) + v₂ (C(a+b, a))`. -/
theorem s_add (a b : ℕ) :
    s a + s b = s (a + b) + padicValNat 2 ((a + b).choose a) := by
  rw [Nat.padicValNat_def]
  have hC : (a + b).choose a ≠ 0 := (Nat.choose_pos (Nat.le_add_right a b)).ne'
  have hfac : (a + b).choose a * b.factorial * a.factorial = (a + b).factorial := by
    have := Nat.add_choose_mul_factorial_mul_factorial b a
    rwa [add_comm b a] at this
  have hm : multiplicity 2 ((a + b).choose a) + multiplicity 2 b.factorial
      + multiplicity 2 a.factorial = multiplicity 2 (a + b).factorial := by
    rw [← hfac, Nat.multiplicity_mul (mul_ne_zero hC (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _), Nat.multiplicity_mul hC (Nat.factorial_ne_zero _)]
  have ha := s_add_multiplicity_factorial a
  have hb := s_add_multiplicity_factorial b
  have hab := s_add_multiplicity_factorial (a + b)
  omega

/-- No split of `2^k - 1` produces a carry. -/
theorem s_add_eq_of_add_eq_two_pow_sub_one {k a b : ℕ} (h : a + b = 2 ^ k - 1) :
    s a + s b = k := by
  induction k generalizing a b with
  | zero =>
    have ha : a = 0 := by simp at h; omega
    have hb : b = 0 := by simp at h; omega
    subst ha hb
    simp
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hpos : 0 < 2 ^ k := by positivity
    rw [hpow] at h
    rcases Nat.even_or_odd' a with ⟨a', rfl | rfl⟩
    · obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' + 1 := ⟨b / 2, by omega⟩
      have := ih (a := a') (b := b') (by omega)
      rw [s_two_mul, s_two_mul_add_one]
      omega
    · obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
      have := ih (a := a') (b := b') (by omega)
      rw [s_two_mul, s_two_mul_add_one]
      omega

/-- Family 1: if `k` is odd, no split of `2^k - 1` has equal digit sums. -/
theorem s_ne_of_add_eq_two_pow_sub_one {k a b : ℕ} (hk : Odd k) (h : a + b = 2 ^ k - 1) :
    s a ≠ s b := by
  have := s_add_eq_of_add_eq_two_pow_sub_one h
  obtain ⟨m, rfl⟩ := hk
  omega

/-- `4 ^ (i + 1) = 2 * 2 ^ (2 * i + 1)`. -/
private theorem four_pow_succ (i : ℕ) : 4 ^ (i + 1) = 2 * 2 ^ (2 * i + 1) := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  ring

/-- An odd split of `4^j` (j ≥ 1) carries at every position below `2j`. -/
theorem s_add_eq_of_odd_add_eq_four_pow {j a b : ℕ} (hj : 1 ≤ j) (ha : Odd a)
    (h : a + b = 4 ^ j) : s a + s b = 2 * j + 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hpos : 0 < 2 ^ (2 * i + 1) := by positivity
  rw [four_pow_succ] at h
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' + 1 := ⟨b / 2, by omega⟩
  have := s_add_eq_of_add_eq_two_pow_sub_one (k := 2 * i + 1) (a := a') (b := b') (by omega)
  rw [s_two_mul_add_one, s_two_mul_add_one]
  omega

/-- Family 2: no split of `4^j` into two odd parts has equal digit sums. -/
theorem s_ne_of_odd_add_eq_four_pow {j a b : ℕ} (hj : 1 ≤ j) (ha : Odd a)
    (h : a + b = 4 ^ j) : s a ≠ s b := by
  have := s_add_eq_of_odd_add_eq_four_pow hj ha h
  omega

/-- A power of 4 larger than 4 is not a prime plus an integer with equal binary digit sums. -/
theorem four_pow_not_prime_add_equal_s {j p m : ℕ} (hj : 2 ≤ j) (hp : p.Prime)
    (h : p + m = 4 ^ j) : s p ≠ s m := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hpos : 0 < 2 ^ (2 * i + 1) := by positivity
    rw [four_pow_succ] at h
    obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
    have hm := s_add_eq_of_add_eq_two_pow_sub_one (k := 2 * i + 1) (a := m') (b := 0) (by omega)
    have h2 : s 2 = 1 := by
      rw [show (2 : ℕ) = 2 * (2 * 0 + 1) by norm_num, s_two_mul, s_two_mul_add_one, s_zero]
    rw [s_zero] at hm
    rw [s_two_mul, h2]
    omega
  · exact s_ne_of_odd_add_eq_four_pow (by omega) hodd h

-- `hq` is not needed: the statement already holds for a prime plus any integer.
set_option linter.unusedVariables false in
/-- A power of 4 larger than 4 is not a sum of two primes with equal binary digit sums. -/
theorem four_pow_not_sum_two_primes_equal_s {j p q : ℕ} (hj : 2 ≤ j) (hp : p.Prime)
    (hq : q.Prime) (h : p + q = 4 ^ j) : s p ≠ s q :=
  four_pow_not_prime_add_equal_s hj hp h

/-- No split of `4^j + 1` (j ≥ 1) into two parts, neither divisible by 4, has equal digit sums. -/
theorem s_ne_of_add_eq_four_pow_add_one {j a b : ℕ} (hj : 1 ≤ j) (ha : ¬ 4 ∣ a) (hb : ¬ 4 ∣ b)
    (h : a + b = 4 ^ j + 1) : s a ≠ s b := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hpow : 4 ^ (i + 1) = 4 * 2 ^ (2 * i) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    ring
  have hpos : 0 < 2 ^ (2 * i) := by positivity
  rw [hpow] at h
  have key : ∀ x y, x + y = 2 ^ (2 * i) - 1 → s (4 * x + 3) ≠ s (4 * y + 2) := by
    intro x y hxy
    have hsum := s_add_eq_of_add_eq_two_pow_sub_one hxy
    have h3 : s (4 * x + 3) = s x + 2 := by
      rw [show 4 * x + 3 = 2 * (2 * x + 1) + 1 by ring, s_two_mul_add_one, s_two_mul_add_one]
    have h2 : s (4 * y + 2) = s y + 1 := by
      rw [show 4 * y + 2 = 2 * (2 * y + 1) by ring, s_two_mul, s_two_mul_add_one]
    omega
  have hcases : (a % 4 = 3 ∧ b % 4 = 2) ∨ (a % 4 = 2 ∧ b % 4 = 3) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := key (a / 4) (b / 4) (by omega)
    rwa [show 4 * (a / 4) + 3 = a by omega, show 4 * (b / 4) + 2 = b by omega] at this
  · have := key (b / 4) (a / 4) (by omega)
    rw [show 4 * (b / 4) + 3 = b by omega, show 4 * (a / 4) + 2 = a by omega] at this
    exact this.symm

end DigitSums

#print axioms DigitSums.s_add
#print axioms DigitSums.s_add_eq_of_add_eq_two_pow_sub_one
#print axioms DigitSums.s_ne_of_add_eq_two_pow_sub_one
#print axioms DigitSums.s_add_eq_of_odd_add_eq_four_pow
#print axioms DigitSums.s_ne_of_odd_add_eq_four_pow
#print axioms DigitSums.four_pow_not_prime_add_equal_s
#print axioms DigitSums.four_pow_not_sum_two_primes_equal_s
#print axioms DigitSums.s_ne_of_add_eq_four_pow_add_one
