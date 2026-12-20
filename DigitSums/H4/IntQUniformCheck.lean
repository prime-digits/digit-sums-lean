import DigitSums.H4.IntQUniformH
import DigitSums.H4.QuadChain

/-!
# G2q check: the uniform degree-2 statements imply the public ones (non-vacuity)
-/

open Finset Polynomial

namespace H4.IntQU

/-- the uniform theorem gives back `H4.integers_quadratic` (same conclusion, `c` per `P`). -/
theorem integers_quadratic_of_uniform (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ)
    (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν →
      ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) := by
  obtain ⟨c, hc, H⟩ := integers_quadratic_uniform b hb γ hγ D
  obtain ⟨C, ν₀, h⟩ := H P hd hlead
  exact ⟨c, hc, C, ν₀, h⟩

/-- the uniform single estimate gives back `H4.single_quad` (`SingleEstD`). -/
theorem single_quad_of_uniform (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ SingleEstD b P γ u₀ D := by
  obtain ⟨u₀, hu, c, hc, H⟩ := single_quad_uniform_holds b hb γ hγ D
  exact ⟨u₀, hu, singleEstD_of_C hc (H P hd hlead)⟩

end H4.IntQU

#print axioms H4.IntQU.integers_quadratic_of_uniform
#print axioms H4.IntQU.single_quad_of_uniform
