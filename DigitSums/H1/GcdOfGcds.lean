import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem gcd_gcds (x x' : ℕ) (l w : ℤ) (hg : ((Nat.gcd x x' : ℕ) : ℤ) ∣ l) :
    Nat.gcd (Int.gcd (w + l) x) (Int.gcd w x') = Int.gcd w (Nat.gcd x x') := by
  apply Nat.dvd_antisymm
  · set d := Nat.gcd (Int.gcd (w + l) x) (Int.gcd w x') with hd
    have h1 : (d : ℤ) ∣ w + l :=
      (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)).trans (Int.gcd_dvd_left _ _)
    have h2 : (d : ℤ) ∣ (x : ℤ) :=
      (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)).trans (Int.gcd_dvd_right _ _)
    have h3 : (d : ℤ) ∣ w :=
      (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)).trans (Int.gcd_dvd_left _ _)
    have h4 : (d : ℤ) ∣ (x' : ℤ) :=
      (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)).trans (Int.gcd_dvd_right _ _)
    have h5 : d ∣ Nat.gcd x x' := Nat.dvd_gcd (Int.natCast_dvd_natCast.1 h2) (Int.natCast_dvd_natCast.1 h4)
    have h6 : (d : ℤ) ∣ ((Nat.gcd x x' : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 h5
    exact Int.natCast_dvd_natCast.1 (Int.dvd_coe_gcd h3 h6)
  · set e := Int.gcd w (Nat.gcd x x') with he
    have h3 : (e : ℤ) ∣ w := Int.gcd_dvd_left _ _
    have h6 : (e : ℤ) ∣ ((Nat.gcd x x' : ℕ) : ℤ) := Int.gcd_dvd_right _ _
    have hx : (e : ℤ) ∣ (x : ℤ) := h6.trans (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left x x'))
    have hx' : (e : ℤ) ∣ (x' : ℤ) := h6.trans (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right x x'))
    have hl : (e : ℤ) ∣ l := h6.trans hg
    apply Nat.dvd_gcd
    · exact Int.natCast_dvd_natCast.1 (Int.dvd_coe_gcd (dvd_add h3 hl) hx)
    · exact Int.natCast_dvd_natCast.1 (Int.dvd_coe_gcd h3 hx')

end DigitSums.H1
