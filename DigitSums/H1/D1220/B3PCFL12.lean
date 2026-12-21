import DigitSums.H1.D1220.B3PCFL11
import DigitSums.H1.D1220.B3CellTriv

/-!
# D1220 / (b3): Q13198, the `(u, q)`-sum of the `L`-terms and the small regime (bullets 1-2 of PCF-6)

`Σ_{q ≤ Q0} Σ_{u ≤ U0} τ_{C0}(u) (1 + E g(u)/(u q)) ≤ Q0 U0 Lg(U0)^{C0} + E Lg(Q0) (τ(B) Lg(U0))^{C0}`
for `0 ≤ g(u) ≤ gcd(u, B)`; here `g(u) = s_u` and `E = M_z + D'(1 + log J)`.
-/

namespace D1220.B3

open SpecB1B5 D1220.B3Div
open scoped BigOperators Classical
open Finset

theorem uq_sum_small (C0 U0 Q0 B : ℕ) (hB : 0 < B) (E : ℝ) (hE : 0 ≤ E) (g : ℕ → ℝ)
    (hg0 : ∀ u, 0 ≤ g u) (hg : ∀ u, g u ≤ (Nat.gcd u B : ℝ)) :
    ∑ q ∈ Icc 1 Q0, ∑ u ∈ Icc 1 U0, (tauK C0 u : ℝ) * (1 + E * g u / ((u : ℝ) * q)) ≤
      (Q0 : ℝ) * ((U0 : ℝ) * Lg U0 ^ C0) +
        E * Lg Q0 * ((B.divisors.card : ℝ) * Lg U0) ^ C0 := by
  set T1 : ℝ := ∑ u ∈ Icc 1 U0, (tauK C0 u : ℝ) with hT1
  set T2 : ℝ := ∑ u ∈ Icc 1 U0, (tauK C0 u : ℝ) * (Nat.gcd u B : ℝ) / u with hT2
  have hT1le : T1 ≤ (U0 : ℝ) * Lg U0 ^ C0 := sum_tauK_le U0 C0
  have hT2le : T2 ≤ ((B.divisors.card : ℝ) * Lg U0) ^ C0 := sum_tauK_gcd_div_le U0 B C0 hB
  have hper : ∀ q ∈ Icc 1 Q0, ∑ u ∈ Icc 1 U0, (tauK C0 u : ℝ) * (1 + E * g u / ((u : ℝ) * q)) ≤
      (U0 : ℝ) * Lg U0 ^ C0 + E * (1 / (q : ℝ)) * ((B.divisors.card : ℝ) * Lg U0) ^ C0 := by
    intro q hq
    have hq1 : (0 : ℝ) < q := by exact_mod_cast (mem_Icc.1 hq).1
    have e : ∑ u ∈ Icc 1 U0, (tauK C0 u : ℝ) * (1 + E * g u / ((u : ℝ) * q)) =
        T1 + E * (1 / (q : ℝ)) * ∑ u ∈ Icc 1 U0, (tauK C0 u : ℝ) * g u / u := by
      rw [hT1, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun u hu => ?_
      have hu1 : (0 : ℝ) < u := by exact_mod_cast (mem_Icc.1 hu).1
      field_simp
    rw [e]
    have h3 : ∑ u ∈ Icc 1 U0, (tauK C0 u : ℝ) * g u / u ≤ T2 := by
      refine sum_le_sum fun u hu => ?_
      have hu1 : (0 : ℝ) < u := by exact_mod_cast (mem_Icc.1 hu).1
      have := hg u
      have hτ : (0 : ℝ) ≤ tauK C0 u := Nat.cast_nonneg _
      gcongr
    have hc : 0 ≤ E * (1 / (q : ℝ)) := by positivity
    have := mul_le_mul_of_nonneg_left (h3.trans hT2le) hc
    linarith
  refine (sum_le_sum hper).trans ?_
  rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← sum_mul, ← mul_sum]
  have hQ : ∑ q ∈ Icc 1 Q0, (1 : ℝ) / q ≤ Lg Q0 := sum_inv_le_log Q0
  have hP : 0 ≤ ((B.divisors.card : ℝ) * Lg U0) ^ C0 := by
    have := one_le_Lg U0
    positivity
  have h4 : E * (∑ q ∈ Icc 1 Q0, (1 : ℝ) / q) ≤ E * Lg Q0 := mul_le_mul_of_nonneg_left hQ hE
  nlinarith [mul_le_mul_of_nonneg_right h4 hP]

end D1220.B3
