import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem gcdLcmAux_nat (n a b : ℕ) :
    Nat.gcd n (Nat.lcm a b) = Nat.lcm (Nat.gcd n a) (Nat.gcd n b) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
    exact Nat.dvd_antisymm (Nat.dvd_lcm_left _ _) (Nat.lcm_dvd dvd_rfl (Nat.gcd_dvd_left _ _))
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
    exact Nat.dvd_antisymm (Nat.dvd_lcm_right _ _) (Nat.lcm_dvd (Nat.gcd_dvd_left _ _) dvd_rfl)
  have hn' : n ≠ 0 := hn.ne'
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  apply Nat.eq_of_factorization_eq
  · exact (Nat.gcd_pos_of_pos_left _ hn).ne'
  · exact (Nat.lcm_pos (Nat.gcd_pos_of_pos_left _ hn) (Nat.gcd_pos_of_pos_left _ hn)).ne'
  · intro p
    rw [Nat.factorization_gcd hn' (Nat.lcm_ne_zero ha' hb'), Nat.factorization_lcm ha' hb',
      Nat.factorization_lcm (Nat.gcd_pos_of_pos_left _ hn).ne' (Nat.gcd_pos_of_pos_left _ hn).ne',
      Nat.factorization_gcd hn' ha', Nat.factorization_gcd hn' hb']
    simp only [Finsupp.inf_apply, Finsupp.sup_apply]
    exact inf_sup_left _ _ _

theorem gcdLcmAux_congr (a b : ℤ) (x : ℕ) (h : (x : ℤ) ∣ a - b) :
    Int.gcd a x = Int.gcd b x := by
  obtain ⟨k, hk⟩ := h
  have : a = b + x * k := by linarith
  subst this
  simp

theorem gcd_sub_lcm (x x' : ℕ) (l w w0 : ℤ) (h0 : (x : ℤ) ∣ w0 + l ∧ (x' : ℤ) ∣ w0) :
    Int.gcd (w - w0) (Nat.lcm x x') = Nat.lcm (Int.gcd (w + l) x) (Int.gcd w x') := by
  obtain ⟨a, b⟩ := h0
  have e1 : Int.gcd (w + l) x = Int.gcd (w - w0) x := by
    apply (gcdLcmAux_congr _ _ _ _).symm
    have := dvd_sub (dvd_refl (x:ℤ)) (dvd_refl (x:ℤ))
    have h := dvd_neg.2 a
    convert h using 1; ring
  have e2 : Int.gcd w x' = Int.gcd (w - w0) x' := by
    apply (gcdLcmAux_congr _ _ _ _).symm
    have h := dvd_neg.2 b
    convert h using 1; ring
  rw [e1, e2]
  simp only [Int.gcd, Int.natAbs_natCast]
  exact gcdLcmAux_nat _ _ _

end DigitSums.H1
