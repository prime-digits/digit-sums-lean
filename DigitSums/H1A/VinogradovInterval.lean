import Mathlib
import DigitSums.H1A.VinogradovSharp
/-!
# Vinogradov's minor-arc bound on subintervals (Q9117 persist round)

`minorRHS N U V v` is the explicit right-hand side of `vinogradov_minor_sharp`.
`vinogradov_interval`: for `1 ≤ L ≤ U'`, `‖Σ_{L ≤ m < U'} Λ(m) e(mθ)‖ ≤ minorRHS (U'−1) + minorRHS (L−1)`.
-/

namespace H1AVinogradov

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
  H1AVaughan H1ADivisor
open scoped BigOperators

noncomputable section

/-- The explicit right-hand side of `vinogradov_minor_sharp`. -/
def minorRHS (N U V v : ℕ) : ℝ :=
  U * Real.log U
  + ∑ j ∈ range (Nat.log 2 N + 1), (if 2 ^ j ≤ V then 2 * Real.log N * blockI N v j else 0)
  + ∑ j ∈ range (Nat.log 2 N + 1),
      (if 2 ^ j ≤ U * V then Real.log ((U * V : ℕ) : ℝ) * blockI N v j else 0)
  + typeIIBoundSharp N U V v

theorem vinogradov_minor_rhs (N U V : ℕ) (hU : 1 ≤ U) (hV : 1 ≤ V) (θ : ℝ) (a₀ : ℤ) (v : ℕ)
    (hv : 2 ≤ v) (hcop : IsCoprime a₀ (v : ℤ)) (happ : |θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) :
    ‖∑ m ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * eC ((m : ℝ) * θ)‖ ≤
      minorRHS N U V v :=
  vinogradov_minor_sharp N U V hU hV θ a₀ v hv hcop happ

/-- **Subinterval version.** -/
theorem vinogradov_interval (L U' U V : ℕ) (hL : 1 ≤ L) (hLU : L ≤ U') (hU : 1 ≤ U) (hV : 1 ≤ V)
    (θ : ℝ) (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v) (hcop : IsCoprime a₀ (v : ℤ))
    (happ : |θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) :
    ‖∑ m ∈ Ico L U', ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * eC ((m : ℝ) * θ)‖ ≤
      minorRHS (U' - 1) U V v + minorRHS (L - 1) U V v := by
  set f : ℕ → ℂ := fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * eC ((m : ℝ) * θ)
  have hIcc : ∀ M, 1 ≤ M → Icc 1 (M - 1) = Ico 1 M := fun M hM => by
    ext a; simp only [mem_Icc, mem_Ico]; omega
  have hsplit : ∑ m ∈ Ico L U', f m = ∑ m ∈ Icc 1 (U' - 1), f m - ∑ m ∈ Icc 1 (L - 1), f m := by
    rw [hIcc U' (by omega), hIcc L hL, ← sum_Ico_consecutive f hL hLU]
    ring
  rw [hsplit]
  refine le_trans (norm_sub_le _ _) (add_le_add ?_ ?_)
  · exact vinogradov_minor_rhs (U' - 1) U V hU hV θ a₀ v hv hcop happ
  · exact vinogradov_minor_rhs (L - 1) U V hU hV θ a₀ v hv hcop happ

end

end H1AVinogradov

#print axioms H1AVinogradov.vinogradov_interval
