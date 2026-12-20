import DigitSums.H4P.HL.UR.CubeBox.IntMCR_Close
import DigitSums.H4P.HL.UR.CubeBox.IntMCD_Eq5Main

/-!
# `MCSingle` for `d ≥ 3`, unconditional (Duet D, 20 Dec 2026)

Combines the RegimeUP assembly `IntMC.mcSingle_of_eq5` (`IntMCR_Close`) with
`IntMCD.eq5MCP_holds` (`IntMCD_Eq5Main`). The single-sum corner family for degree `d ≥ 3`
then holds with no open hypothesis.
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCD

open H4P.HL.UR.DC.CubeBox

theorem mcSingle_deg3_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
        MultiCorner.MCSingle b P γ q u₀ c η :=
  IntMC.mcSingle_of_eq5 b hb d hd γ hγ q (eq5MCP_holds b hb d hd q)

end H4P.HL.UR.DC.IntMCD

#print axioms H4P.HL.UR.DC.IntMCD.mcSingle_deg3_holds
