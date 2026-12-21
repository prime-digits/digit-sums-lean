import DigitSums.H1.D1220.B3PCFL22

/-!
# D1220 / (b3): Q13198, `Σ_{g ∣ m} τ_k(g) ≤ τ(m)^k`
-/

namespace D1220.B3

open SpecB1B5 D1220.B3Div
open scoped BigOperators Classical
open Finset

theorem tauK_le_pow (k m : ℕ) (hm : m ≠ 0) : tauK (k + 1) m ≤ (tauK 2 m) ^ k := by
  induction k generalizing m with
  | zero => rw [zero_add, dv_tauK_one hm]; simp
  | succ k ih =>
    rw [dv_tauK_succ (k + 1) m]
    calc ∑ d ∈ m.divisors, tauK (k + 1) d ≤ ∑ d ∈ m.divisors, (tauK 2 m) ^ k := by
          refine sum_le_sum fun d hd => ?_
          have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
          refine (ih d hd0).trans (Nat.pow_le_pow_left ?_ k)
          rw [tauK_two_eq_card, tauK_two_eq_card]
          exact card_le_card (Nat.divisors_subset_of_dvd hm (Nat.dvd_of_mem_divisors hd))
      _ = tauK 2 m * (tauK 2 m) ^ k := by
          rw [sum_const, smul_eq_mul, tauK_two_eq_card]
      _ = (tauK 2 m) ^ (k + 1) := by ring

theorem A_le (b l C0 : ℕ) (hb : 0 < b) (hC : 1 ≤ C0) :
    (∑ g ∈ (b ^ l).divisors, (tauK C0 g : ℝ)) ≤ (((b ^ l).divisors.card : ℕ) : ℝ) ^ C0 := by
  have h : ∑ g ∈ (b ^ l).divisors, tauK C0 g = tauK (C0 + 1) (b ^ l) := (dv_tauK_succ C0 _).symm
  have h2 := tauK_le_pow C0 (b ^ l) (pow_pos hb l).ne'
  rw [tauK_two_eq_card] at h2
  have : ((∑ g ∈ (b ^ l).divisors, tauK C0 g : ℕ) : ℝ) ≤ (((b ^ l).divisors.card ^ C0 : ℕ) : ℝ) := by
    rw [h]; exact_mod_cast h2
  push_cast at this
  exact this

end D1220.B3
