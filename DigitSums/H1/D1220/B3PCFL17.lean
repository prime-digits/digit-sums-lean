import DigitSums.H1.D1220.B3PCFL16

/-!
# D1220 / (b3): Q13198, all dyadic blocks: the large-regime sum
-/

namespace D1220.B3

open SpecB1B5 D1220.B3Div
open scoped BigOperators Classical
open Finset

theorem large_sum_le (b l C0 U0 Q0 J D Mz : ℕ) (hb : 0 < b) (hJ : 1 ≤ J) (hD : 1 ≤ D)
    (hU : 1 ≤ U0) (hQ : 1 ≤ Q0) :
    ∑ t ∈ tripSet b l U0 Q0 J, (tauK C0 t.1 : ℝ) * tailG 1 D (Mz / trP b t + 1) (trW b t) ≤
      ((Nat.log 2 (U0 * Q0) : ℕ) + 1 : ℝ) *
      Real.sqrt (6 * (∑ g ∈ (b ^ l).divisors, (tauK C0 g : ℝ)) ^ 2 *
        Lg (2 * J * (U0 * Q0)) ^ ((C0 + 2) * (C0 + 2)) *
        (2 * (J : ℝ) * ((Mz : ℝ) + (U0 * Q0 : ℕ))) * (2 * (J : ℝ) * ((U0 * Q0 : ℕ) : ℝ) + D)) := by
  have hX : U0 * Q0 ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hmaps : ∀ t ∈ tripSet b l U0 Q0 J, Nat.log 2 (trP b t) ∈ range (Nat.log 2 (U0 * Q0) + 1) := by
    intro t ht
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right (trP_pos_le b l U0 Q0 J hb t ht).2
  rw [← sum_fiberwise_of_maps_to hmaps]
  have : ∀ i ∈ range (Nat.log 2 (U0 * Q0) + 1),
      ∑ t ∈ (tripSet b l U0 Q0 J).filter (fun t => Nat.log 2 (trP b t) = i),
        (tauK C0 t.1 : ℝ) * tailG 1 D (Mz / trP b t + 1) (trW b t) ≤
      Real.sqrt (6 * (∑ g ∈ (b ^ l).divisors, (tauK C0 g : ℝ)) ^ 2 *
        Lg (2 * J * (U0 * Q0)) ^ ((C0 + 2) * (C0 + 2)) *
        (2 * (J : ℝ) * ((Mz : ℝ) + (U0 * Q0 : ℕ))) * (2 * (J : ℝ) * ((U0 * Q0 : ℕ) : ℝ) + D)) := by
    intro i hi
    rw [mem_range, Nat.lt_succ_iff] at hi
    refine block_bound b l C0 U0 Q0 J D Mz i hb hJ hD ?_
    calc 2 ^ i ≤ 2 ^ (Nat.log 2 (U0 * Q0)) := Nat.pow_le_pow_right (by norm_num) hi
      _ ≤ U0 * Q0 := Nat.pow_log_le_self 2 hX
  refine (sum_le_sum this).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  exact le_rfl

end D1220.B3
