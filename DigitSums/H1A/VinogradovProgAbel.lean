import Mathlib
import DigitSums.H1A.VinogradovProgression
import DigitSums.H1A.VinogradovTypeI
/-!
# `log b`-weighted progression columns (Q9117 persist round, RESIDUAL 2(e)(ii))

`prog_log_column`: if every progression sum `Σ_{b ≤ K, b ≡ r (Q)} e(bx)` (`K ≤ L`, `b` from `0`) has
norm `≤ M`, then `‖Σ_{1 ≤ b ≤ L, b ≡ r (Q)} log b · e(bx)‖ ≤ 2 log L (M + 1)`. The `+1` absorbs the
`b = 0` term (the `range`/`Icc 1` off-by-one).
`prog_log_column_bound`: with `prog_column_bound`, the two explicit bounds
`2 log L (⌊(L+1)/Q⌋ + 2)` and `2 log L (1/(2‖Qx‖) + 1)`.
-/

namespace H1AVinogradov

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
open scoped BigOperators

noncomputable section

theorem prog_log_column (L Q r : ℕ) (x M : ℝ)
    (hM : ∀ K ≤ L, ‖∑ b ∈ (range (K + 1)).filter (fun b => b % Q = r % Q), eC ((b : ℝ) * x)‖ ≤ M) :
    ‖∑ b ∈ (Icc 1 L).filter (fun b => b % Q = r % Q), ((Real.log b : ℝ) : ℂ) * eC ((b : ℝ) * x)‖ ≤
      2 * Real.log L * (M + 1) := by
  set f : ℕ → ℂ := fun n => if n % Q = r % Q then eC ((n : ℝ) * x) else 0 with hf
  have hrw : ∑ b ∈ (Icc 1 L).filter (fun b => b % Q = r % Q),
      ((Real.log b : ℝ) : ℂ) * eC ((b : ℝ) * x) =
      ∑ k ∈ range L, ((Real.log ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * f (k + 1) := by
    rw [sum_filter, sum_Icc_one_eq_range (fun b : ℕ =>
      if b % Q = r % Q then ((Real.log b : ℝ) : ℂ) * eC ((b : ℝ) * x) else 0)]
    refine sum_congr rfl fun k _ => ?_
    simp only [hf]
    split_ifs <;> simp
  rw [hrw]
  have h := abel_bound (fun n : ℕ => Real.log n) log_nat_monotone (by simp) f L (M + 1)
    (fun K hK => by
      have hfull : ∑ b ∈ (range (K + 1)).filter (fun b => b % Q = r % Q), eC ((b : ℝ) * x) =
          ∑ i ∈ range K, f (i + 1) + f 0 := by
        rw [← sum_range_succ' f K, sum_filter]
      have h0 : ‖f 0‖ ≤ 1 := by
        simp only [hf]; split_ifs
        · exact le_of_eq (eC_norm _)
        · simp
      have := hM K hK
      rw [hfull] at this
      calc ‖∑ i ∈ range K, f (i + 1)‖ = ‖(∑ i ∈ range K, f (i + 1) + f 0) - f 0‖ := by
            rw [add_sub_cancel_right]
        _ ≤ ‖∑ i ∈ range K, f (i + 1) + f 0‖ + ‖f 0‖ := norm_sub_le _ _
        _ ≤ M + 1 := add_le_add this h0)
  exact h

/-- **Explicit `log`-weighted progression column bounds.** -/
theorem prog_log_column_bound (L Q r : ℕ) (hQ : 1 ≤ Q) (x : ℝ) :
    ‖∑ b ∈ (Icc 1 L).filter (fun b => b % Q = r % Q), ((Real.log b : ℝ) : ℂ) * eC ((b : ℝ) * x)‖ ≤
      2 * Real.log L * ((((L + 1) / Q : ℕ) : ℝ) + 1 + 1) ∧
    (distInt ((Q : ℝ) * x) ≠ 0 →
      ‖∑ b ∈ (Icc 1 L).filter (fun b => b % Q = r % Q), ((Real.log b : ℝ) : ℂ) * eC ((b : ℝ) * x)‖ ≤
        2 * Real.log L * (1 / (2 * distInt ((Q : ℝ) * x)) + 1)) := by
  constructor
  · refine prog_log_column L Q r x _ fun K hK => le_trans (prog_column_bound (K + 1) Q r hQ x).1 ?_
    have : (K + 1) / Q ≤ (L + 1) / Q := Nat.div_le_div_right (by omega)
    have : (((K + 1) / Q : ℕ) : ℝ) ≤ (((L + 1) / Q : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  · intro hd
    exact prog_log_column L Q r x _ fun K _ => (prog_column_bound (K + 1) Q r hQ x).2 hd

end

end H1AVinogradov

#print axioms H1AVinogradov.prog_log_column
#print axioms H1AVinogradov.prog_log_column_bound
