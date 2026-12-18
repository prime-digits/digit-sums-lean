import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem crtPair_exists (x x' : ℕ) (l : ℤ) :
    (∃ w : ℤ, (x : ℤ) ∣ w + l ∧ (x' : ℤ) ∣ w) ↔ ((Nat.gcd x x' : ℕ) : ℤ) ∣ l := by
  constructor
  · rintro ⟨w, h1, h2⟩
    have hx : ((Nat.gcd x x' : ℕ) : ℤ) ∣ (x : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left x x')
    have hx' : ((Nat.gcd x x' : ℕ) : ℤ) ∣ (x' : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right x x')
    have := dvd_sub (hx.trans h1) (hx'.trans h2)
    simpa using this
  · rintro ⟨k, hk⟩
    have hb : ((Nat.gcd x x' : ℕ) : ℤ) = (x : ℤ) * Nat.gcdA x x' + (x' : ℤ) * Nat.gcdB x x' :=
      Nat.gcd_eq_gcd_ab x x'
    refine ⟨-((x' : ℤ) * Nat.gcdB x x' * k), ?_, ?_⟩
    · refine ⟨Nat.gcdA x x' * k, ?_⟩
      have : l + -((x' : ℤ) * Nat.gcdB x x' * k) = ((Nat.gcd x x' : ℕ) : ℤ) * k - (x' : ℤ) * Nat.gcdB x x' * k := by
        rw [hk]; ring
      rw [add_comm, this, hb]; ring
    · exact ⟨-(Nat.gcdB x x' * k), by ring⟩

theorem crtPair_class (x x' : ℕ) (l w w0 : ℤ) (h0 : (x : ℤ) ∣ w0 + l ∧ (x' : ℤ) ∣ w0) :
    ((x : ℤ) ∣ w + l ∧ (x' : ℤ) ∣ w) ↔ ((Nat.lcm x x' : ℕ) : ℤ) ∣ w - w0 := by
  obtain ⟨a, b⟩ := h0
  have key : ∀ n : ℤ, ((Nat.lcm x x' : ℕ) : ℤ) ∣ n ↔ (x : ℤ) ∣ n ∧ (x' : ℤ) ∣ n := by
    intro n
    rw [Int.natCast_dvd, Nat.lcm_dvd_iff, ← Int.natCast_dvd, ← Int.natCast_dvd]
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := dvd_sub h1 a
      have e : w + l - (w0 + l) = w - w0 := by ring
      rwa [e] at this
    · exact dvd_sub h2 b
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := dvd_add h1 a
      have e : w - w0 + (w0 + l) = w + l := by ring
      rwa [e] at this
    · have := dvd_add h2 b
      have e : w - w0 + w0 = w := by ring
      rwa [e] at this

end DigitSums.H1
