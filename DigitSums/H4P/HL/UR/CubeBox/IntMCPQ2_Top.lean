import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ2_Law
import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ_Rest

/-!
# App. G, pairs in degree `d = 2`: the open inputs are now three

`SamplingMCPQ` and `MassMCPQ` are theorems (`IntMCPQ2_Law`: at `d = 2` the family law is the public
`Q2` pair law, so they follow from `H4.IntPQU.massPQU_holds` and `stabilityMCPQ_of_marg`).
The open inputs of the `d = 2` pair family are `HighMCPQ`, `Eq9MCPQ`, `BlockDelMCPQ` (`PairQOpen3`).

PROVED: `pairQOpen_of_three : PairQOpen3 → PairQOpen`, `deg2Pair_of_three`, `low_of_three`.
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMCQ

/-- the remaining open inputs of the `d = 2` pair family. -/
def PairQOpen3 : Prop :=
  ∀ b : ℕ, ∀ hb : 2 ≤ b, ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ q : ℕ, 2 ≤ q →
    ∀ u : ℝ, 0 < u → HighMCPQ b γ 0 q u ∧ Eq9MCPQ b q u ∧ BlockDelMCPQ b hb γ 0 q u

theorem pairQOpen_of_three (h : PairQOpen3) : PairQOpen := by
  intro b hb γ hγ q hq u hu
  obtain ⟨hH, h9, hbd⟩ := h b hb γ hγ q hq u hu
  exact ⟨samplingMCPQ_holds b hb γ 0 q u hu, hH, h9, hbd, massMCPQ_holds b hb q u hu⟩

theorem deg2Pair_of_three (h : PairQOpen3) : IntMCLow1.Deg2Pair :=
  deg2Pair_of_open (pairQOpen_of_three h)

theorem low_of_three (hS : SingleQOpen) (hP : PairQOpen3) : IntMCPD.PureDigitCubeRestMCLow :=
  low_of_open hS (pairQOpen_of_three hP)

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.pairQOpen_of_three
#print axioms H4P.HL.UR.DC.IntMCPQ.deg2Pair_of_three
#print axioms H4P.HL.UR.DC.IntMCPQ.low_of_three
