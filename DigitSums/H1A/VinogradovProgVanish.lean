import Mathlib
/-!
# Off-class correlations vanish (Q9117 persist round, piece (4) of `typeII_prog_block`)

`prog_corr_vanish`: if `(s, Q) = 1` and `b' ≢ b (mod Q)`, no `a` has both `ab ≡ s` and `ab' ≡ s (mod Q)`, so the
Type II correlation of the progression `{m ≡ s (Q)}` between `b` and `b'` is an empty sum.
-/

namespace H1AVinogradov

open Finset

theorem coprime_of_mul_mod (Q s a b : ℕ) (hs : Nat.Coprime s Q) (h : (a * b) % Q = s % Q) :
    Nat.Coprime a Q := by
  have hd1 : Nat.gcd a Q ∣ a * b := Dvd.dvd.mul_right (Nat.gcd_dvd_left a Q) b
  have hd2 : Nat.gcd a Q ∣ Q := Nat.gcd_dvd_right a Q
  have hds : Nat.gcd a Q ∣ s := by
    have h1 : Nat.gcd a Q ∣ (a * b) % Q := (Nat.dvd_mod_iff hd2).mpr hd1
    rw [h] at h1
    exact (Nat.dvd_mod_iff hd2).mp h1
  have := Nat.dvd_gcd hds hd2
  rw [hs.gcd_eq_one] at this
  exact Nat.eq_one_of_dvd_one this

theorem prog_corr_vanish (N K Q s b b' : ℕ) (hs : Nat.Coprime s Q) (hne : b' % Q ≠ b % Q) :
    (Icc 1 K).filter (fun a => (a * b ≤ N ∧ a * b' ≤ N) ∧
        ((a * b) % Q = s % Q ∧ (a * b') % Q = s % Q)) = ∅ := by
  ext a
  simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro _ _ h1 h2
  have hca := coprime_of_mul_mod Q s a b hs h1
  have hmod : a * b' ≡ a * b [MOD Q] := by
    show (a * b') % Q = (a * b) % Q
    rw [h1, h2]
  have := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hca) hmod
  exact hne this

end H1AVinogradov

#print axioms H1AVinogradov.prog_corr_vanish
