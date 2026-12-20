import DigitSums.H4.IntUniformEq9Mixed

/-!
# G2a: the single-sum difference basis for `d ≥ 3` with the saving chosen before `P`

`H4.IntU.integers_uniform`: for `b ≥ 2`, `d ≥ 3`, `γ` with `(b-1)γ ∉ ℤ` and every `D`, there is
one saving `c > 0` that works for every `P ∈ ℤ[X]` of degree `d` with positive leading
coefficient (only `C` and `ν₀` depend on `P`). No open hypotheses: the three §7 nodes of
`integers_uniform_of_eq9_parts` are proved in `IntUniformEq9Base`, `IntUniformEq9Single`,
`IntUniformEq9Mixed`.
-/

open Finset Polynomial

namespace H4.IntU

/-- `Eq9U` (INT eq. (9) in the uniform form), **PROVED**. -/
theorem eq9U_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : Eq9U b d :=
  eq9U_of_parts b hb d hd (eq9BaseU_holds b hb d hd) (eq9SinglePathU_holds b hb d hd)
    (eq9MixedPathU_holds b hb d hd)

/-- **PROVED** (G2 for the single family `d ≥ 3`): INT (1) with the saving `c` chosen before `P`. -/
theorem integers_uniform (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) :=
  integers_uniform_of_eq9_parts b hb d hd γ hγ D (eq9BaseU_holds b hb d hd)
    (eq9SinglePathU_holds b hb d hd) (eq9MixedPathU_holds b hb d hd)

/-- consistency check: the uniform statement gives the public form `H4.Spec.integers`
(fixed `P`, saving after `P`). -/
theorem integers_of_uniform (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν →
      ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) := by
  obtain ⟨c, hc, H⟩ := integers_uniform b hb P.natDegree hd γ hγ D
  exact ⟨c, hc, H P rfl hlead⟩

end H4.IntU

#print axioms H4.IntU.eq9U_holds
#print axioms H4.IntU.integers_uniform
#print axioms H4.IntU.integers_of_uniform
