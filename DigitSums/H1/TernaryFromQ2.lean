import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.TernaryReduction
import DigitSums.H1.TernaryCore

/-!
# `thm:quarter` from (Q2)

Composition of `ternary_of_core` (interval separations, steps (a)–(b)) and `core_of_Q2`
(steps (c) and (e)): for any cutoff `ψ` with `ψ = 1` on `(1, 4]` and `|ψ| ≤ 1`, the paper's
variance bound (Q2), in the form `Q2Prop ψ`, implies `Spec.ternaryStatement`.

Rigor: [Formal] (Lean, fully proved), conditional on `Q2Prop ψ`, which is step (d) of
`status/RESIDUAL.md` and is not yet formalized.
-/

namespace DigitSums.H1

/-- `Spec.ternary` follows from (Q2) for any admissible cutoff. -/
theorem ternary_of_Q2 (ψ : ℝ → ℝ) (hψ1 : ∀ y : ℝ, 1 < y → y ≤ 4 → ψ y = 1)
    (hψ : ∀ x, |ψ x| ≤ 1) (hQ2 : Q2Prop ψ) : Spec.ternaryStatement :=
  ternary_of_core ψ hψ1 (core_of_Q2 ψ hψ hQ2)

end DigitSums.H1
