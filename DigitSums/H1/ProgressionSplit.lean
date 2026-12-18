import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem ProgressionSplit_aux_cop (p q a c : ℕ) (hp : p.Prime) (ha : Nat.Coprime a q)
    (hc : c ≡ a [MOD q]) (hn : ¬ Nat.Coprime c (p * q)) : p ∣ c := by
  have hcq : Nat.Coprime c q := by
    have := Nat.ModEq.gcd_eq hc
    unfold Nat.Coprime at *
    rw [this]; exact ha
  by_contra hpc
  apply hn
  have : Nat.Coprime c p := by
    have := (Nat.Prime.coprime_iff_not_dvd hp).2 hpc
    exact this.symm
  exact Nat.Coprime.mul_right this hcq

theorem split_nonunit_le_one (p q a : ℕ) (hp : p.Prime) (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    ((Finset.range (p * q)).filter (fun c => c ≡ a [MOD q] ∧ ¬ Nat.Coprime c (p * q))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro c hc c' hc'
  simp only [Finset.mem_filter, Finset.mem_range] at hc hc'
  have h1 := ProgressionSplit_aux_cop p q a c hp ha hc.2.1 hc.2.2
  have h2 := ProgressionSplit_aux_cop p q a c' hp ha hc'.2.1 hc'.2.2
  by_cases hpq : p ∣ q
  · exfalso
    have hcq : Nat.Coprime c q := by
      have := Nat.ModEq.gcd_eq hc.2.1
      unfold Nat.Coprime at *
      rw [this]; exact ha
    have : p ∣ Nat.gcd c q := Nat.dvd_gcd h1 hpq
    rw [hcq] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  · have hcop : Nat.Coprime p q := (Nat.Prime.coprime_iff_not_dvd hp).2 hpq
    have hmq : c ≡ c' [MOD q] := hc.2.1.trans hc'.2.1.symm
    have hmp : c ≡ c' [MOD p] := by
      have : c ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).2 h1
      exact this.trans ((Nat.modEq_zero_iff_dvd).2 h2).symm
    have : c ≡ c' [MOD p * q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨hmp, hmq⟩
    exact Nat.ModEq.eq_of_lt_of_lt this hc.1 hc'.1

theorem split_nonunit_zero (p q a : ℕ) (hp : p.Prime) (hq : 1 ≤ q) (ha : Nat.Coprime a q)
    (hpq : p ∣ q) :
    ((Finset.range (p * q)).filter (fun c => c ≡ a [MOD q] ∧ ¬ Nat.Coprime c (p * q))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc
  have h1 := ProgressionSplit_aux_cop p q a c hp ha hc.1 hc.2
  have hcq : Nat.Coprime c q := by
    have := Nat.ModEq.gcd_eq hc.1
    unfold Nat.Coprime at *
    rw [this]; exact ha
  have : p ∣ Nat.gcd c q := Nat.dvd_gcd h1 hpq
  rw [hcq] at this
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

end DigitSums.H1
