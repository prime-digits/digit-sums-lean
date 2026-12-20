import DigitSums.H4P.HL.UR.CubeBox.NR1Pair
import DigitSums.H4P.HL.UR.CubeBox.MultiCorner

/-!
# NR1Rest: the `d = 1` part of `PureDigitCubeRestMC` is closed

`MultiCorner.PureDigitCubeRestMC` asks, for `d = 1`, for the Fejér non-resonant pair bound
`NonResPair` with `c₂(u)` before `P`; `NR1Pair.nonResPair_linear` proves it. What is left is the
`d ≥ 2` part, `PureDigitCubeRestMCHigh` (verbatim the `2 ≤ d` conjunct of `PureDigitCubeRestMC`).

* `pureDigitCubeRestMC_of_high : PureDigitCubeRestMCHigh → MultiCorner.PureDigitCubeRestMC`;
* `pureDigitCube_of_high : PureDigitCubeRestMCHigh → CubeBox.PureDigitCubeInput`.
-/

namespace H4P.HL.UR.DC.NR1

open Polynomial

/-- `PureDigitCubeRestMC` for `d ≥ 2` only (its `2 ≤ d` conjunct, verbatim). -/
def PureDigitCubeRestMCHigh : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) →
  ∀ q : ℕ, 2 ≤ q →
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
    ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧ ∃ η₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < η₂ u) ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
        MultiCorner.MCSingle b P γ q u₀ c₁ η₁ ∧
          ∀ u : ℝ, 0 < u → MultiCorner.MCPair b P γ q u (c₂ u) (η₂ u)

theorem pureDigitCubeRestMC_of_high (h : PureDigitCubeRestMCHigh) :
    MultiCorner.PureDigitCubeRestMC := by
  intro b hb d hd γ hγ q hq
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · have hd1' : d = 1 := by omega
    obtain ⟨c₂, hc₂, hP⟩ := nonResPair_linear b hb γ hγ q (by omega)
    refine ⟨1, one_pos, 1, one_pos, 1, one_pos, c₂, hc₂, fun _ => 1, fun _ _ => one_pos,
      fun P hPd hPl => ⟨fun h2 => absurd h2 (by omega), fun _ => hP P (hPd.trans hd1') hPl⟩⟩
  · obtain ⟨u₀, hu₀, c₁, hc₁, η₁, hη₁, c₂, hc₂, η₂, hη₂, hP⟩ := h b hb d hd2 γ hγ q hq
    exact ⟨u₀, hu₀, c₁, hc₁, η₁, hη₁, c₂, hc₂, η₂, hη₂, fun P hPd hPl =>
      ⟨fun _ => hP P hPd hPl, fun h1 => absurd h1 (by omega)⟩⟩

theorem pureDigitCube_of_high (h : PureDigitCubeRestMCHigh) : CubeBox.PureDigitCubeInput :=
  MultiCorner.pureDigitCube_of_mc (pureDigitCubeRestMC_of_high h)

end H4P.HL.UR.DC.NR1

#print axioms H4P.HL.UR.DC.NR1.pureDigitCubeRestMC_of_high
#print axioms H4P.HL.UR.DC.NR1.pureDigitCube_of_high
