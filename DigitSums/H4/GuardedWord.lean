import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

/-- base-b digits in positions [l, p) of A, as an integer in [0, b^(p-l)). -/
def word (b l p : ℕ) (A : ℤ) : ℤ := (A / (b : ℤ) ^ l) % (b : ℤ) ^ (p - l)

theorem guarded_word (b : ℕ) (hb : 2 ≤ b) (l p : ℕ) (hlp : l ≤ p) (A A' δ η : ℤ)
    (hguard : η ≤ A % (b : ℤ) ^ l ∧ A % (b : ℤ) ^ l < (b : ℤ) ^ l - η)
    (hδ : |δ| ≤ η) (hA : A' ≡ A + δ [ZMOD (b : ℤ) ^ p]) :
    word b l p A' = word b l p A := by
  have hb0 : (0 : ℤ) < (b : ℤ) := by omega
  have hB : (0 : ℤ) < (b : ℤ) ^ l := pow_pos hb0 l
  obtain ⟨h1, h2⟩ := hguard
  obtain ⟨hd1, hd2⟩ := abs_le.mp (hδ)
  have hr0 : 0 ≤ A % (b : ℤ) ^ l := Int.emod_nonneg _ hB.ne'
  have hdiv : (A + δ) / (b : ℤ) ^ l = A / (b : ℤ) ^ l := by
    have e : A + δ = (A % (b : ℤ) ^ l + δ) + (b : ℤ) ^ l * (A / (b : ℤ) ^ l) := by
      have := Int.emod_add_mul_ediv A ((b : ℤ) ^ l)
      linarith
    rw [e, Int.add_mul_ediv_left _ _ hB.ne']
    have : (A % (b : ℤ) ^ l + δ) / (b : ℤ) ^ l = 0 :=
      Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
    rw [this, zero_add]
  obtain ⟨s, hs⟩ := (Int.modEq_iff_dvd.mp hA)
  have hA' : A' = A + δ + (b : ℤ) ^ p * (-s) := by linarith
  have hp : (b : ℤ) ^ p = (b : ℤ) ^ l * (b : ℤ) ^ (p - l) := by
    rw [← pow_add]; congr 1; omega
  unfold word
  rw [hA', hp, show A + δ + (b : ℤ) ^ l * (b : ℤ) ^ (p - l) * (-s)
      = (A + δ) + (b : ℤ) ^ l * ((b : ℤ) ^ (p - l) * (-s)) by ring,
    Int.add_mul_ediv_left _ _ hB.ne', hdiv, Int.add_mul_emod_self_left]

theorem guarded_word_digitsum (b : ℕ) (hb : 2 ≤ b) (l p : ℕ) (hlp : l ≤ p) (A A' δ η : ℤ)
    (hguard : η ≤ A % (b : ℤ) ^ l ∧ A % (b : ℤ) ^ l < (b : ℤ) ^ l - η)
    (hδ : |δ| ≤ η) (hA : A' ≡ A + δ [ZMOD (b : ℤ) ^ p]) :
    (Nat.digits b (word b l p A').toNat).sum = (Nat.digits b (word b l p A).toNat).sum := by
  rw [guarded_word b hb l p hlp A A' δ η hguard hδ hA]

end H4
