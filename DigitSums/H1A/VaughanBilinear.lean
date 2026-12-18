import Mathlib
import DigitSums.H1A.Sampler
import DigitSums.H1A.VaughanSplit
/-!
# Vaughan's identity in bilinear form (Q9117)

`∑_{m ∈ S} Λ(m) E(m)` for any weight `E` and finite `S ⊆ [1, N]` equals
the small-prime part, plus a Type I sum, minus a second Type I sum, plus a Type II sum, all
written as explicit iterated sums over `a, b ∈ [1, N]` with `ab ∈ S`. This is the common first
step of both open analytic nodes of Paper 1 v2 `thm:main` (NEXT-ATTACK.md). It combines
`D40dSampler.vaughan_identity` (Sampler.lean) with `H1AVaughan.conv_sum_eq_bilinear`.
-/

namespace H1AVaughan

open Finset ArithmeticFunction
open scoped BigOperators

noncomputable section

/-- `Λ · 1_{n ≤ U}`. -/
def lamLe (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then ArithmeticFunction.vonMangoldt n else 0, by simp⟩

/-- `Λ · 1_{n > U}`. -/
def lamGt (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if U < n then ArithmeticFunction.vonMangoldt n else 0, by simp⟩

/-- `μ · 1_{n ≤ V}`. -/
def muLe (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ V then ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0, by simp⟩

/-- `μ · 1_{n > V}`. -/
def muGt (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if V < n then ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0, by simp⟩

/-- Vaughan's identity with the cut functions named. -/
theorem vaughan_pt (U V m : ℕ) :
    ArithmeticFunction.vonMangoldt m =
      lamLe U m + (muLe V * ArithmeticFunction.log) m -
        ((muLe V * lamLe U) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m +
        (lamGt U * (muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) m :=
  D40dSampler.vaughan_identity U V m

/-- **Vaughan's identity in bilinear form.** -/
theorem vaughan_bilinear (U V : ℕ) (E : ℕ → ℂ) (S : Finset ℕ) (N : ℕ)
    (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ N) :
    ∑ m ∈ S, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E m =
      ∑ m ∈ S, ((lamLe U m : ℝ) : ℂ) * E m
      + ∑ a ∈ Icc 1 N, ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
          ((muLe V a * ArithmeticFunction.log b : ℝ) : ℂ) * E (a * b)
      - ∑ a ∈ Icc 1 N, ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
          (((muLe V * lamLe U) a * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) *
            E (a * b)
      + ∑ a ∈ Icc 1 N, ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
          ((lamGt U a * (muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ) *
            E (a * b) := by
  have hpt : ∀ m, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E m =
      ((lamLe U m : ℝ) : ℂ) * E m + (((muLe V * ArithmeticFunction.log) m : ℝ) : ℂ) * E m -
        ((((muLe V * lamLe U) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m : ℝ) : ℂ) * E m +
        (((lamGt U * (muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) m : ℝ) : ℂ) *
          E m := by
    intro m
    rw [vaughan_pt U V m]
    push_cast
    ring
  rw [sum_congr rfl fun m _ => hpt m, sum_add_distrib, sum_sub_distrib, sum_add_distrib,
    conv_sum_eq_bilinear _ _ E S N hS, conv_sum_eq_bilinear _ _ E S N hS,
    conv_sum_eq_bilinear _ _ E S N hS]

end

end H1AVaughan

#print axioms H1AVaughan.vaughan_bilinear
#print axioms H1AVaughan.conv_sum_eq_bilinear
