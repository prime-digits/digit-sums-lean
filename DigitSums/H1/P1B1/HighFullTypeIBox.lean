import Mathlib
import DigitSums.H1.App1219.HighFullRepaired

/-!
# prop:high-full Step 1: the Type I term as boxes (Duet E, thread p1b1, 20 Dec 2026)

Paper 1 (v4.2, prop:high-full, Step 1): after Vaughan's identity the Type I part of the direct sum
`ℰ₁` is `∑_{u} α_u ∑_{v : uv ∈ I, uv ≡ a (q)} β_v E(uv)` with `α = μ_{≤U}`, `β = log`, and
`α = μ_{≤U} * Λ_{≤V}`, `β = 1`.

* `sum_dirichlet_conv`: for `S ⊆ [1, M]`, `∑_{m∈S} (A*B)(m) F(m) = ∑_{u≤M} A(u) ∑_{v≤M, uv∈S} B(v) F(uv)`.
* `typeI_progression_boxes`: the progression part of `Δ(vaughanTypeI)` (Q11751's coefficient)
  equals the difference of the two box sums above, for every residue class.

So the Q11751 hypothesis `hTypeI_eq` can be met with `Aset = [1, M]`, `α₁ ∈ {μ_{≤U}, μ_{≤U}*Λ_{≤V}}`
and `P(q,u) = {v ≤ M : uv ∈ I, uv ≡ a_q}` for the progression part, with the weight `log v` or `1`
inside the column (the partial summation removing `log v` is not done here); the main term
`φ(q)⁻¹ ∑_{(m,q)=1}` is not of that form and goes through `HighFullStep0.high_full_step0`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.HighFullTypeIBox

open scoped BigOperators
open Real Finset
open DigitSums.H1.Q11751.HighFullRepaired

/-- Dirichlet convolution summed over a finite set of positive integers. -/
theorem sum_dirichlet_conv (A B : ArithmeticFunction ℝ) (F : ℕ → ℂ) {S : Finset ℕ} {M : ℕ}
    (hS : S ⊆ Icc 1 M) :
    ∑ m ∈ S, (((A * B) m : ℝ) : ℂ) * F m =
      ∑ u ∈ Icc 1 M, ((A u : ℝ) : ℂ) *
        ∑ v ∈ (Icc 1 M).filter (fun v => u * v ∈ S), ((B v : ℝ) : ℂ) * F (u * v) := by
  classical
  have hL : ∑ m ∈ S, (((A * B) m : ℝ) : ℂ) * F m =
      ∑ m ∈ S, ∑ x ∈ m.divisorsAntidiagonal,
        ((A x.1 : ℝ) : ℂ) * (((B x.2 : ℝ) : ℂ) * F (x.1 * x.2)) := by
    refine sum_congr rfl fun m _ => ?_
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [(Nat.mem_divisorsAntidiagonal.1 hx).1]; push_cast; ring
  have hdisj : (S : Set ℕ).PairwiseDisjoint (fun m => m.divisorsAntidiagonal) := by
    intro m _ m' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hne ((Nat.mem_divisorsAntidiagonal.1 hx).1.symm.trans (Nat.mem_divisorsAntidiagonal.1 hx').1)
  rw [hL, ← sum_biUnion hdisj]
  have hU : S.biUnion (fun m => m.divisorsAntidiagonal) =
      (Icc 1 M ×ˢ Icc 1 M).filter (fun x => x.1 * x.2 ∈ S) := by
    ext x
    simp only [mem_biUnion, Nat.mem_divisorsAntidiagonal, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨m, hm, hx, hm0⟩
      subst hx
      have hM := (mem_Icc.1 (hS hm)).2
      have h1 : x.1 ≠ 0 := fun h => hm0 (by rw [h, zero_mul])
      have h2 : x.2 ≠ 0 := fun h => hm0 (by rw [h, mul_zero])
      refine ⟨⟨⟨by omega, ?_⟩, by omega, ?_⟩, hm⟩
      · exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) hM
      · exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) hM
    · rintro ⟨⟨⟨h1, _⟩, h3, _⟩, hS'⟩
      exact ⟨_, hS', rfl, Nat.mul_ne_zero (by omega) (by omega)⟩
  rw [hU, sum_filter, sum_product]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum, sum_filter]

/-- **Type I progression sums as boxes.** For `I ⊆ [1, M]` and every residue class `a (mod q)`,
the progression part of Q11751's Type I discrepancy is
`∑_u μ_{≤U}(u) ∑_{v : uv ∈ I, uv ≡ a} log(v) E(uv) − ∑_u (μ_{≤U} * Λ_{≤V})(u) ∑_{v : uv ∈ I, uv ≡ a} E(uv)`. -/
theorem typeI_progression_boxes (U V : ℕ) (E : ℕ → ℂ) {I : Finset ℕ} {M : ℕ}
    (hI : I ⊆ Icc 1 M) (q a : ℕ) :
    ∑ m ∈ I.filter (fun m => m % q = a % q), vaughanTypeI U V m * E m =
      ∑ u ∈ Icc 1 M, ((muLe U u : ℝ) : ℂ) *
          ∑ v ∈ (Icc 1 M).filter (fun v => u * v ∈ I.filter (fun m => m % q = a % q)),
            ((Real.log v : ℝ) : ℂ) * E (u * v) -
        ∑ u ∈ Icc 1 M, (((muLe U * lamLe V) u : ℝ) : ℂ) *
          ∑ v ∈ (Icc 1 M).filter (fun v => u * v ∈ I.filter (fun m => m % q = a % q)),
            E (u * v) := by
  set S := I.filter (fun m => m % q = a % q)
  have hS : S ⊆ Icc 1 M := (filter_subset _ _).trans hI
  have hfun : muLe U * (ArithmeticFunction.vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) -
      muLe U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamLe V =
      muLe U * ArithmeticFunction.log -
        (muLe U * lamLe V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
    rw [ArithmeticFunction.vonMangoldt_mul_zeta, mul_assoc, mul_comm (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (lamLe V), ← mul_assoc]
  have hpt : ∀ m, vaughanTypeI U V m * E m =
      (((muLe U * ArithmeticFunction.log) m : ℝ) : ℂ) * E m -
        ((((muLe U * lamLe V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m : ℝ) : ℂ) * E m := by
    intro m
    unfold vaughanTypeI
    rw [hfun, sub_apply]; push_cast; ring
  rw [sum_congr rfl fun m _ => hpt m, sum_sub_distrib, sum_dirichlet_conv _ _ _ hS,
    sum_dirichlet_conv _ _ _ hS]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  congr 1
  refine sum_congr rfl fun v hv => ?_
  have hv1 : v ≠ 0 := by have := (mem_Icc.1 (mem_filter.1 hv).1).1; omega
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg hv1]
  simp

end DigitSums.H1.P1B1.HighFullTypeIBox

#print axioms DigitSums.H1.P1B1.HighFullTypeIBox.sum_dirichlet_conv
#print axioms DigitSums.H1.P1B1.HighFullTypeIBox.typeI_progression_boxes
