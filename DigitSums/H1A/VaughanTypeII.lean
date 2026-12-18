import Mathlib
import DigitSums.H1A.VaughanEngine2
/-!
# Type II reduction to correlation sums (Q9117 persist round, Target B step 2b)

`typeII_correlation`: `Σ_a ‖Σ_b β_b F(a,b)‖² ≤ Σ_{b,b'} |β_b| |β_{b'}| ‖Σ_a F(a,b) conj F(a,b')‖`.
`typeII_engine`: the Type II form of `vaughan_engine` is bounded by
`N (log N)² · Σ_{b,b'} |β_b||β_{b'}| ‖Σ_a F(a,b) conj F(a,b')‖` with `β = μ_{>V} * 1` and
`F(a,b) = 1_{ab ∈ S} E(ab)`. This is the "pairs `v' = v + Qh`" form estimated in both v2 proofs.
-/

namespace H1AVaughan

open Finset ArithmeticFunction ComplexConjugate
open scoped BigOperators

noncomputable section

theorem typeII_correlation {ι κ : Type*} (A : Finset ι) (B : Finset κ) (β : κ → ℂ)
    (F : ι → κ → ℂ) :
    ∑ a ∈ A, ‖∑ b ∈ B, β b * F a b‖ ^ 2 ≤
      ∑ b ∈ B, ∑ b' ∈ B, ‖β b‖ * ‖β b'‖ * ‖∑ a ∈ A, F a b * conj (F a b')‖ := by
  have key : ((∑ a ∈ A, ‖∑ b ∈ B, β b * F a b‖ ^ 2 : ℝ) : ℂ) =
      ∑ b ∈ B, ∑ b' ∈ B, (β b * conj (β b')) * ∑ a ∈ A, F a b * conj (F a b') := by
    push_cast
    simp_rw [← Complex.mul_conj', map_sum, map_mul, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b' _ => ?_
    refine sum_congr rfl fun a _ => ?_
    ring
  have hnn : 0 ≤ ∑ a ∈ A, ‖∑ b ∈ B, β b * F a b‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ a ∈ A, ‖∑ b ∈ B, β b * F a b‖ ^ 2
      = ‖((∑ a ∈ A, ‖∑ b ∈ B, β b * F a b‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    _ = ‖∑ b ∈ B, ∑ b' ∈ B, (β b * conj (β b')) * ∑ a ∈ A, F a b * conj (F a b')‖ := by
        rw [key]
    _ ≤ ∑ b ∈ B, ‖∑ b' ∈ B, (β b * conj (β b')) * ∑ a ∈ A, F a b * conj (F a b')‖ :=
        norm_sum_le _ _
    _ ≤ ∑ b ∈ B, ∑ b' ∈ B, ‖β b‖ * ‖β b'‖ * ‖∑ a ∈ A, F a b * conj (F a b')‖ := by
        refine sum_le_sum fun b _ => le_trans (norm_sum_le _ _) (le_of_eq ?_)
        refine sum_congr rfl fun b' _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_conj]

theorem lamGt_sq_sum_le (U N : ℕ) :
    ∑ a ∈ Icc 1 N, ‖((lamGt U a : ℝ) : ℂ)‖ ^ 2 ≤ N * Real.log N ^ 2 := by
  have hb : ∀ a ∈ Icc 1 N, ‖((lamGt U a : ℝ) : ℂ)‖ ^ 2 ≤ Real.log N ^ 2 := by
    intro a ha
    have h1 : 1 ≤ a := (mem_Icc.mp ha).1
    have h2 : a ≤ N := (mem_Icc.mp ha).2
    have hnn : 0 ≤ lamGt U a := by
      show 0 ≤ (if U < a then ArithmeticFunction.vonMangoldt a else 0)
      split_ifs
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
    have hle : lamGt U a ≤ Real.log N := by
      calc lamGt U a ≤ ArithmeticFunction.vonMangoldt a := by
            show (if U < a then ArithmeticFunction.vonMangoldt a else 0) ≤ _
            split_ifs
            · exact le_rfl
            · exact ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ Real.log a := ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log N := Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2)
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    exact pow_le_pow_left₀ hnn hle 2
  calc _ ≤ ∑ _a ∈ Icc 1 N, Real.log N ^ 2 := sum_le_sum hb
    _ = N * Real.log N ^ 2 := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring

/-- **Type II engine.** -/
theorem typeII_engine (U V N : ℕ) (E : ℕ → ℂ) (S : Finset ℕ) :
    ‖∑ a ∈ Icc 1 N, ((lamGt U a : ℝ) : ℂ) *
          ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
            (((muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ) *
              E (a * b)‖ ^ 2 ≤
      (N * Real.log N ^ 2) *
        ∑ b ∈ Icc 1 N, ∑ b' ∈ Icc 1 N,
          ‖(((muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ)‖ *
          ‖(((muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b' : ℝ) : ℂ)‖ *
          ‖∑ a ∈ Icc 1 N, (if a * b ∈ S then E (a * b) else 0) *
              conj (if a * b' ∈ S then E (a * b') else 0)‖ := by
  set F : ℕ → ℕ → ℂ := fun a b => if a * b ∈ S then E (a * b) else 0
  have hfilt : ∀ a, ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S), (((muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ) * E (a * b) =
      ∑ b ∈ Icc 1 N, (((muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ) * F a b := by
    intro a
    rw [sum_filter]
    refine sum_congr rfl fun b _ => ?_
    simp only [F]; split_ifs <;> simp
  simp_rw [hfilt]
  calc _ ≤ (∑ a ∈ Icc 1 N, ‖((lamGt U a : ℝ) : ℂ)‖ ^ 2) *
          ∑ a ∈ Icc 1 N, ‖∑ b ∈ Icc 1 N, (((muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ) * F a b‖ ^ 2 :=
        typeII_cauchy_schwarz (Icc 1 N) (fun _ => Icc 1 N) _ (fun a b => (((muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ) * F a b)
    _ ≤ (N * Real.log N ^ 2) *
          ∑ b ∈ Icc 1 N, ∑ b' ∈ Icc 1 N, ‖(((muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ)‖ * ‖(((muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b' : ℝ) : ℂ)‖ *
            ‖∑ a ∈ Icc 1 N, F a b * conj (F a b')‖ :=
        mul_le_mul (lamGt_sq_sum_le U N) (typeII_correlation _ _ (fun b => (((muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ)) F)
          (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

end

end H1AVaughan

#print axioms H1AVaughan.typeII_engine
#print axioms H1AVaughan.typeII_correlation
