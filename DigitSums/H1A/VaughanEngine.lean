import Mathlib
import DigitSums.H1A.VaughanBilinear
/-!
# First pieces of the Vaughan engine (Q9117, NEXT-ATTACK Target B)

* `typeII_cauchy_schwarz`: the Cauchy–Schwarz step used by both open nodes of Paper 1 v2
  `thm:main` ("Cauchy–Schwarz in the column" in the sampler, ll. 336–362; "in u" in the one-letter
  estimate, ll. 830–850).
* `vaughan_triangle`: `‖∑_{m∈S} Λ(m)E(m)‖` is at most the small-prime part, plus two Type I column
  sums weighted by `|μ_{≤V}|` and `|μ_{≤V} * Λ_{≤U}|`, plus one Type II bilinear form.
-/

namespace H1AVaughan

open Finset ArithmeticFunction
open scoped BigOperators

noncomputable section

/-- **Type II Cauchy–Schwarz.** -/
theorem typeII_cauchy_schwarz {ι κ : Type*} (A : Finset ι) (B : ι → Finset κ) (α : ι → ℂ)
    (F : ι → κ → ℂ) :
    ‖∑ a ∈ A, α a * ∑ b ∈ B a, F a b‖ ^ 2 ≤
      (∑ a ∈ A, ‖α a‖ ^ 2) * ∑ a ∈ A, ‖∑ b ∈ B a, F a b‖ ^ 2 := by
  have h1 : ‖∑ a ∈ A, α a * ∑ b ∈ B a, F a b‖ ≤ ∑ a ∈ A, ‖α a‖ * ‖∑ b ∈ B a, F a b‖ :=
    le_trans (norm_sum_le _ _) (le_of_eq (sum_congr rfl fun a _ => norm_mul _ _))
  calc ‖∑ a ∈ A, α a * ∑ b ∈ B a, F a b‖ ^ 2
      ≤ (∑ a ∈ A, ‖α a‖ * ‖∑ b ∈ B a, F a b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq A _ _

/-- Pull a coefficient depending only on `a` out of the inner sum. -/
theorem bilinear_factor (f g : ℕ → ℝ) (E : ℕ → ℂ) (A : Finset ℕ) (B : ℕ → Finset ℕ) :
    ∑ a ∈ A, ∑ b ∈ B a, ((f a * g b : ℝ) : ℂ) * E (a * b) =
      ∑ a ∈ A, ((f a : ℝ) : ℂ) * ∑ b ∈ B a, ((g b : ℝ) : ℂ) * E (a * b) := by
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  push_cast; ring

/-- Type I sums are bounded by their column sums. -/
theorem typeI_bound (f g : ℕ → ℝ) (E : ℕ → ℂ) (A : Finset ℕ) (B : ℕ → Finset ℕ) :
    ‖∑ a ∈ A, ∑ b ∈ B a, ((f a * g b : ℝ) : ℂ) * E (a * b)‖ ≤
      ∑ a ∈ A, |f a| * ‖∑ b ∈ B a, ((g b : ℝ) : ℂ) * E (a * b)‖ := by
  rw [bilinear_factor]
  refine le_trans (norm_sum_le _ _) (le_of_eq (sum_congr rfl fun a _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- **Vaughan triangle bound.** -/
theorem vaughan_triangle (U V : ℕ) (E : ℕ → ℂ) (S : Finset ℕ) (N : ℕ)
    (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ N) :
    ‖∑ m ∈ S, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E m‖ ≤
      ‖∑ m ∈ S, ((lamLe U m : ℝ) : ℂ) * E m‖
      + ∑ a ∈ Icc 1 N, |muLe V a| *
          ‖∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
            ((ArithmeticFunction.log b : ℝ) : ℂ) * E (a * b)‖
      + ∑ a ∈ Icc 1 N, |(muLe V * lamLe U) a| *
          ‖∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
            (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) * E (a * b)‖
      + ‖∑ a ∈ Icc 1 N, ((lamGt U a : ℝ) : ℂ) *
          ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
            (((muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ) *
              E (a * b)‖ := by
  rw [vaughan_bilinear U V E S N hS]
  have hB := typeI_bound (fun a => muLe V a) (fun b => ArithmeticFunction.log b) E (Icc 1 N)
    (fun a => (Icc 1 N).filter (fun b => a * b ∈ S))
  have hC := typeI_bound (fun a => (muLe V * lamLe U) a)
    (fun b => (ArithmeticFunction.zeta : ArithmeticFunction ℝ) b) E (Icc 1 N)
    (fun a => (Icc 1 N).filter (fun b => a * b ∈ S))
  have hD := bilinear_factor (fun a => lamGt U a)
    (fun b => (muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b) E (Icc 1 N)
    (fun a => (Icc 1 N).filter (fun b => a * b ∈ S))
  try simp only at hB hC hD
  rw [hD]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
  refine le_trans (norm_sub_le _ _) (add_le_add ?_ hC)
  exact le_trans (norm_add_le _ _) (add_le_add le_rfl hB)

end

end H1AVaughan

#print axioms H1AVaughan.vaughan_triangle
#print axioms H1AVaughan.typeII_cauchy_schwarz
