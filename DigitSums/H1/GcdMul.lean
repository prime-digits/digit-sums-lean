import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem gcd_mul_le (g q k : ℕ) (hk : 1 ≤ k) : Nat.gcd (g * q) k ≤ Nat.gcd g k * Nat.gcd q k := by
  have h : Nat.gcd k (g * q) ∣ Nat.gcd k g * Nat.gcd k q := _root_.gcd_mul_dvd_mul_gcd k g q
  rw [Nat.gcd_comm k (g * q), Nat.gcd_comm k g, Nat.gcd_comm k q] at h
  apply Nat.le_of_dvd _ h
  exact Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hk) (Nat.gcd_pos_of_pos_right _ hk)

end DigitSums.H1
