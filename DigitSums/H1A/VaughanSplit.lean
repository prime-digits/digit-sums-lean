import Mathlib
/-!
# Bilinear form of a Dirichlet-convolution sum (Q9117, first step of the Vaughan engine)

For arithmetic functions `f g` and any weight `E`, a sum of `(f * g)(m) E(m)` over a finite set
`S ⊆ [1, N]` equals the bilinear sum `∑_a f(a) ∑_b g(b) E(ab)` over the pairs with `ab ∈ S`.
Applied to the four terms of Vaughan's identity (`D40dSampler.vaughan_identity`), it turns
`∑_{m ∈ S} Λ(m) E(m)` into the Type I and Type II sums used by both open nodes of Paper 1 v2
`thm:main` (the `W = Λ` sampler branch and the one-letter / gap estimate).
-/

namespace H1AVaughan

open Finset ArithmeticFunction
open scoped BigOperators

/-- Pairs `(a, b)` with `a, b ∈ [1, N]` and `ab ∈ S`. -/
def pairSet (S : Finset ℕ) (N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 N).filter (fun p => p.1 * p.2 ∈ S)

theorem biUnion_antidiagonal_eq (S : Finset ℕ) (N : ℕ) (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ N) :
    S.biUnion (fun m => m.divisorsAntidiagonal) = pairSet S N := by
  ext p
  simp only [mem_biUnion, Nat.mem_divisorsAntidiagonal, pairSet, mem_filter, mem_product,
    mem_Icc]
  constructor
  · rintro ⟨m, hm, hpm, hm0⟩
    obtain ⟨h1, h2⟩ := hS m hm
    have ha : 1 ≤ p.1 := Nat.pos_of_ne_zero (fun h => by simp [h] at hpm; omega)
    have hb : 1 ≤ p.2 := Nat.pos_of_ne_zero (fun h => by simp [h] at hpm; omega)
    have hale : p.1 ≤ m := by rw [← hpm]; exact Nat.le_mul_of_pos_right _ hb
    have hble : p.2 ≤ m := by rw [← hpm]; exact Nat.le_mul_of_pos_left _ ha
    exact ⟨⟨⟨ha, hale.trans h2⟩, ⟨hb, hble.trans h2⟩⟩, hpm ▸ hm⟩
  · rintro ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hS'⟩
    exact ⟨p.1 * p.2, hS', rfl, Nat.mul_ne_zero (by omega) (by omega)⟩

/-- **Convolution sums are bilinear sums.** -/
theorem conv_sum_eq_pairs (f g : ArithmeticFunction ℝ) (E : ℕ → ℂ) (S : Finset ℕ) (N : ℕ)
    (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ N) :
    ∑ m ∈ S, (((f * g) m : ℝ) : ℂ) * E m =
      ∑ p ∈ pairSet S N, ((f p.1 * g p.2 : ℝ) : ℂ) * E (p.1 * p.2) := by
  rw [← biUnion_antidiagonal_eq S N hS, sum_biUnion]
  · refine sum_congr rfl fun m _ => ?_
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
  · intro m₁ _ m₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Nat.mem_divisorsAntidiagonal.mp hp₁).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hp₂).1)

/-- The same identity written as an iterated (Type I / Type II) sum. -/
theorem conv_sum_eq_bilinear (f g : ArithmeticFunction ℝ) (E : ℕ → ℂ) (S : Finset ℕ) (N : ℕ)
    (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ N) :
    ∑ m ∈ S, (((f * g) m : ℝ) : ℂ) * E m =
      ∑ a ∈ Icc 1 N, ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
        ((f a * g b : ℝ) : ℂ) * E (a * b) := by
  rw [conv_sum_eq_pairs f g E S N hS, pairSet, sum_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_filter]

end H1AVaughan
