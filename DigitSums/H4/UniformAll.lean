import DigitSums.H4.IntPUniformBFinal
import DigitSums.H4.IntPUniformEq9Mixed
import DigitSums.H4.IntPQUniformEq9E
import DigitSums.H4.PLUniform
import DigitSums.H4.IntUniformFinal
import DigitSums.H4.IntQUniformCheck

/-!
# G2 closed: the pair estimate with the saving chosen before `P`, every degree

`pairEst_deg3_uniform` (d ≥ 3): `pairEst_deg3_uniform_of_eq9` (thread pbd) with `eq9PU_holds` (thread peq9).
`pairEst_uniform_all`: every `d ≥ 1`, from `pair_linear_uniform` (d = 1), `pairEst_quad_uniform` (d = 2) and
`pairEst_deg3_uniform`.  The single-sum statements are `H4.IntU.integers_uniform` (d ≥ 3) and
`H4.IntQU.integers_quadratic_uniform` (d = 2).
-/

open Polynomial

namespace H4.UniformAll

theorem pairEst_deg3_uniform (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      H4.IntPU.PairEstC b P γ u D c :=
  H4.IntPU.pairEst_deg3_uniform_of_eq9 b hb d hd γ hγ u hu D (H4.IntPU.eq9PU_holds b hb d hd u hu)

/-- **The uniform pair estimate, every degree `d ≥ 1`.** -/
theorem pairEst_uniform_all (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 1 ≤ d)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      H4.IntPU.PairEstC b P γ u D c := by
  rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with h | h | h
  · subst h; exact H4.PLU.pair_linear_uniform b hb γ hγ u hu D
  · subst h; exact H4.IntPQU.pairEst_quad_uniform b hb γ hγ u hu D
  · exact pairEst_deg3_uniform b hb d h γ hγ u hu D

end H4.UniformAll

#print axioms H4.UniformAll.pairEst_deg3_uniform
#print axioms H4.UniformAll.pairEst_uniform_all
#print axioms H4.IntU.integers_uniform
#print axioms H4.IntQU.integers_quadratic_uniform
