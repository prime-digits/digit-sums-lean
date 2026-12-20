import Mathlib
import DigitSums.H1.P1B1.DivisorMoments
import DigitSums.H1.P1B1.HighFullStep0

/-!
# Wiring the polylog divisor moment into Section 5 (Duet E, thread b1poly, 20 Dec 2026)

`DivisorMoments.sum_T_div_totient_le` (`∑_{q ≤ Q} τ_k(q)/φ(q) ≤ (1 + log Q)^{2k}`) applied to the
Q11751 objects used by prop:high-full / prop:term-full (`Q11751.TermFullRepaired.tau`,
`Q11751.TermFullRepaired.IsWellFactorable`):

* `tau_eq_T`: Q11751's recursive `τ_k` is `ζ^k`.
* `wf_sum_div_totient_le`, `wf_sum_log_div_totient_le`: `∑_{q ≤ Q} ‖λ_q‖/φ(q) ≤ (1+log Q)^{4C₀}`
  and the same with an extra `log q ≤ log Q`.
* `high_full_step0_polylog`: Step 0 of prop:high-full (`HighFullStep0.high_full_step0`) with both
  `q`-factors bounded: the paper's `n^{2C₀+1}` becomes `(1 + log Q)^{4C₀}` (and `log Q` times it).
* `wf_rankin_tail'`: term-full Step 1 high-divisor tail for Q11751 weights.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.WfPolylogWire

open Finset
open scoped BigOperators
open DigitSums.H1.P1B1.DivisorMoments

/-- Q11751's recursive `τ_k` is `ζ^k`. -/
theorem tau_eq_T (k n : ℕ) : Q11751.TermFullRepaired.tau k n = T k n := by
  induction k generalizing n with
  | zero => simp [Q11751.TermFullRepaired.tau_zero_apply, T_zero_apply]
  | succ k ih => simp only [Q11751.TermFullRepaired.tau_succ_apply, T_succ_apply, ih]

lemma wf_norm_le {lam : ℕ → ℂ} {Q0 : ℝ} {C0 : ℕ} (hQ0 : 1 ≤ Q0)
    (hwf : Q11751.TermFullRepaired.IsWellFactorable lam Q0 C0) (q : ℕ) :
    ‖lam q‖ ≤ (T (2 * C0) q : ℝ) := by
  have := Q11751.TermFullRepaired.well_factorable_norm_le_tau hQ0 hwf q
  rwa [tau_eq_T] at this

/-- `∑_{q ≤ Q} ‖λ_q‖/φ(q) ≤ (1 + log Q)^{4C₀}`. -/
theorem wf_sum_div_totient_le {lam : ℕ → ℂ} {Q0 : ℝ} {C0 : ℕ} (hQ0 : 1 ≤ Q0)
    (hwf : Q11751.TermFullRepaired.IsWellFactorable lam Q0 C0) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, ‖lam q‖ / q.totient ≤ (1 + Real.log Q) ^ (4 * C0) := by
  have h := sum_weight_div_totient_le (2 * C0) Q (fun q => ‖lam q‖) zero_le_one
    (fun q _ => by rw [one_mul]; exact wf_norm_le hQ0 hwf q)
  rw [one_mul, show 2 * (2 * C0) = 4 * C0 by ring] at h
  exact h

/-- `∑_{q ≤ Q} ‖λ_q‖ log q/φ(q) ≤ log Q (1 + log Q)^{4C₀}`. -/
theorem wf_sum_log_div_totient_le {lam : ℕ → ℂ} {Q0 : ℝ} {C0 : ℕ} (hQ0 : 1 ≤ Q0)
    (hwf : Q11751.TermFullRepaired.IsWellFactorable lam Q0 C0) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, ‖lam q‖ * Real.log q / q.totient ≤
      Real.log Q * (1 + Real.log Q) ^ (4 * C0) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  calc ∑ q ∈ Icc 1 Q, ‖lam q‖ * Real.log q / q.totient
      ≤ ∑ q ∈ Icc 1 Q, Real.log Q * (‖lam q‖ / q.totient) := by
        refine sum_le_sum fun q hq => ?_
        have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
        have hlq : Real.log q ≤ Real.log Q :=
          Real.log_le_log (by exact_mod_cast hq1) (by exact_mod_cast (mem_Icc.mp hq).2)
        rw [mul_div_assoc', mul_comm (Real.log Q)]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hlq (norm_nonneg _)
    _ = Real.log Q * ∑ q ∈ Icc 1 Q, ‖lam q‖ / q.totient := by rw [mul_sum]
    _ ≤ Real.log Q * (1 + Real.log Q) ^ (4 * C0) :=
        mul_le_mul_of_nonneg_left (wf_sum_div_totient_le hQ0 hwf Q) hlogQ

/-- **Step 0 of prop:high-full, polylog form.** For `Qset ⊆ [1, Q]` and a well-factorable
`λ` (Q11751 form), the two `q`-factors of `high_full_step0` are bounded by
`(1 + log Q)^{4C₀}` and `log Q (1 + log Q)^{4C₀}`. -/
theorem high_full_step0_polylog (E : ℕ → ℂ) (I : Finset ℕ) {X : ℕ} (hI : I ⊆ Icc 1 X) {M0 : ℝ}
    (hM0 : 0 ≤ M0) (hE : ∀ m ∈ I, ‖E m‖ ≤ M0) {Q : ℕ} (Qset : Finset ℕ) (hQ : Qset ⊆ Icc 1 Q)
    {lam : ℕ → ℂ} {Q0 : ℝ} {C0 : ℕ} (hQ0 : 1 ≤ Q0)
    (hwf : Q11751.TermFullRepaired.IsWellFactorable lam Q0 C0) (a_q : ℕ → ℕ) :
    ‖∑ q ∈ Qset, lam q * Q11751.HighFullRepaired.Delta_Lambda E I q (a_q q)‖ ≤
      ‖∑ q ∈ Qset, lam q * ∑ m ∈ I.filter (fun m => m % q = a_q q % q),
          (ArithmeticFunction.vonMangoldt m : ℂ) * E m‖ +
        (1 + Real.log Q) ^ (4 * C0) *
          ‖∑ m ∈ I, (ArithmeticFunction.vonMangoldt m : ℂ) * E m‖ +
        M0 * (Nat.log 2 X : ℝ) * (Real.log Q * (1 + Real.log Q) ^ (4 * C0)) := by
  have h0 := HighFullStep0.high_full_step0 E I hI hM0 hE Qset
    (fun q hq => (mem_Icc.mp (hQ hq)).1) lam a_q
  have h1 : ∑ q ∈ Qset, ‖lam q‖ / (q.totient : ℝ) ≤ (1 + Real.log Q) ^ (4 * C0) :=
    (sum_le_sum_of_subset_of_nonneg hQ fun q _ _ => by positivity).trans
      (wf_sum_div_totient_le hQ0 hwf Q)
  have h2 : ∑ q ∈ Qset, ‖lam q‖ * Real.log q / (q.totient : ℝ) ≤
      Real.log Q * (1 + Real.log Q) ^ (4 * C0) := by
    refine (sum_le_sum_of_subset_of_nonneg hQ fun q hq _ => ?_).trans
      (wf_sum_log_div_totient_le hQ0 hwf Q)
    have : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    positivity
  have hX : 0 ≤ M0 * (Nat.log 2 X : ℝ) := by positivity
  refine h0.trans ?_
  gcongr

/-- **Term-full Step 1 high-divisor tail**, Q11751 weights: moduli with `τ_{C₀}(q) > Θ`, each with
`‖Δ(q)‖ ≤ K/φ(q)`, contribute at most `K Θ⁻¹ (1 + log Q)^{4C₀²}`. -/
theorem wf_rankin_tail' {lam : ℕ → ℂ} {Q0 : ℝ} {C0 : ℕ} (hQ0 : 1 ≤ Q0)
    (hwf : Q11751.TermFullRepaired.IsWellFactorable lam Q0 C0) (Q : ℕ) {K Θ : ℝ}
    (hK : 0 ≤ K) (hΘ : 0 < Θ) (Δ : ℕ → ℂ) (hΔ : ∀ q ∈ Icc 1 Q, ‖Δ q‖ ≤ K / q.totient) :
    ‖∑ q ∈ (Icc 1 Q).filter (fun q => Θ < (T C0 q : ℝ)), lam q * Δ q‖ ≤
      K * Θ⁻¹ * (1 + Real.log Q) ^ (4 * C0 ^ 2) := by
  have hR := DigitSums.H1.P1B1.TermFullStep1.rankin_tail (Icc 1 Q) (fun q => (T C0 q : ℝ))
    (fun q => ‖lam q‖ * (K / q.totient)) (fun q _ => by positivity) (fun q _ => by positivity) hΘ
  have hS : ∑ q ∈ Icc 1 Q, (T C0 q : ℝ) * (‖lam q‖ * (K / q.totient)) ≤
      K * (1 + Real.log Q) ^ (4 * C0 ^ 2) := by
    have h := sum_weight_div_totient_le (C0 * (2 * C0)) Q
      (fun q => K * ((T C0 q : ℝ) * ‖lam q‖)) hK (fun q _ => by
        have h1 := wf_norm_le hQ0 hwf q
        have h2 : ((T C0 q : ℝ) * T (2 * C0) q) ≤ T (C0 * (2 * C0)) q := by
          exact_mod_cast T_mul_le C0 (2 * C0) q
        have h3 : (T C0 q : ℝ) * ‖lam q‖ ≤ T C0 q * T (2 * C0) q :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left (h3.trans h2) hK)
    rw [show 2 * (C0 * (2 * C0)) = 4 * C0 ^ 2 by ring] at h
    refine le_trans (le_of_eq (sum_congr rfl fun q _ => ?_)) h
    ring
  calc ‖∑ q ∈ (Icc 1 Q).filter (fun q => Θ < (T C0 q : ℝ)), lam q * Δ q‖
      ≤ ∑ q ∈ (Icc 1 Q).filter (fun q => Θ < (T C0 q : ℝ)), ‖lam q‖ * (K / q.totient) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hΔ q (mem_filter.mp hq).1) (norm_nonneg _)
    _ ≤ Θ⁻¹ * ∑ q ∈ Icc 1 Q, (T C0 q : ℝ) * (‖lam q‖ * (K / q.totient)) := hR
    _ ≤ Θ⁻¹ * (K * (1 + Real.log Q) ^ (4 * C0 ^ 2)) :=
        mul_le_mul_of_nonneg_left hS (inv_nonneg.2 hΘ.le)
    _ = K * Θ⁻¹ * (1 + Real.log Q) ^ (4 * C0 ^ 2) := by ring

end DigitSums.H1.P1B1.WfPolylogWire

#print axioms DigitSums.H1.P1B1.WfPolylogWire.tau_eq_T
#print axioms DigitSums.H1.P1B1.WfPolylogWire.wf_sum_div_totient_le
#print axioms DigitSums.H1.P1B1.WfPolylogWire.wf_sum_log_div_totient_le
#print axioms DigitSums.H1.P1B1.WfPolylogWire.high_full_step0_polylog
#print axioms DigitSums.H1.P1B1.WfPolylogWire.wf_rankin_tail'
