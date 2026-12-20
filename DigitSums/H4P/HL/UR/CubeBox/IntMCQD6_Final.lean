import DigitSums.H4P.HL.UR.CubeBox.IntMCQD5_Low
import DigitSums.H4P.HL.UR.CubeBox.IntMCQD6_Main

/-!
# Duet D6 (20 Dec): App. G, d = 2 single sums, unconditional for generic `γ`

`mcSingle_deg2_of_terminal` (`IntMCQD5_Low`) with its last input `TerminalCfgQ` discharged by
`terminalCfgQ_holds` (`IntMCQD6_Main`).
-/

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMCQ

/-- **PROVED: App. G, d = 2 single sums** (every `q`, generic `γ`, i.e. `(b - 1)γ ∉ ℤ`). -/
theorem mcSingle_deg2_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) (q : ℕ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ P : Polynomial ℤ, P.natDegree = 2 → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c₁ η₁ :=
  mcSingle_deg2_of_terminal b hb γ hγ q (terminalCfgQ_holds b hb γ q)

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQ.terminalCfgQ_holds
#print axioms H4P.HL.UR.DC.IntMCQD2.mcSingle_deg2_holds
