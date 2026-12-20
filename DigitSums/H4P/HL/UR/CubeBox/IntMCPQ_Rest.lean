import DigitSums.H4P.HL.UR.CubeBox.IntMCLow1_Pair
import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ_Mass
import DigitSums.H4P.HL.UR.CubeBox.IntMCQFinal

/-!
# `PureDigitCubeRestMCLow` reduced to named `d = 2` nodes

* `d = 1`: proved (`IntMCLow1.nonResPair_deg1`, from `NR1.nonResPair_linear`).
* `d = 2` pairs (Part B): `PairQOpen` = the five family nodes `SamplingMCPQ`, `HighMCPQ`
  (`IntMCPQ_Model`), `Eq9MCPQ`, `BlockDelMCPQ` (`IntMCPQ_Low`), `MassMCPQ` (`IntMCPQ_Mass`), for
  every `b ≥ 2`, `(b-1)γ ∉ ℤ`, `q ≥ 2`, `u > 0` (the `d = 2` analogue of `IntMCP.mcPair_of_open'`).
* `d = 2` singles (in tree, not this thread): `SingleQOpen` = the open inputs of
  `IntMCQ.mcSingleQ_of_open` (`HighMCQ`, `Eq9MCQ`, `BlockDelMCQ`, `TermAvgQ`).

PROVED: `deg2Pair_of_open`, `deg2Single_of_open`, `low_of_open`, `pureDigitCube_of_open`.
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMCQ

/-- the open inputs of the `d = 2` pair family (Part B). -/
def PairQOpen : Prop :=
  ∀ b : ℕ, ∀ hb : 2 ≤ b, ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ q : ℕ, 2 ≤ q →
    ∀ u : ℝ, 0 < u → SamplingMCPQ b γ 0 q u ∧ HighMCPQ b γ 0 q u ∧ Eq9MCPQ b q u ∧
      BlockDelMCPQ b hb γ 0 q u ∧ MassMCPQ b q u

/-- the open inputs of the `d = 2` single family (`IntMCQ.mcSingleQ_of_open`). -/
def SingleQOpen : Prop :=
  ∀ b : ℕ, ∀ hb : 2 ≤ b, ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ q : ℕ, 2 ≤ q →
    HighMCQ b γ 1 q ∧ Eq9MCQ b q ∧ BlockDelMCQ b hb γ 1 q ∧ TermAvgQ b hb γ q

theorem deg2Pair_of_open (h : PairQOpen) : IntMCLow1.Deg2Pair := by
  intro b hb γ hγ q hq u hu
  obtain ⟨hS, hH, h9, hbd, hm⟩ := h b hb γ hγ q hq u hu
  exact mcPairQ_of_open' b hb γ hγ q u hu hS hH h9 hbd hm

theorem deg2Single_of_open (h : SingleQOpen) : IntMCLow1.Deg2Single := by
  intro b hb γ hγ q hq
  obtain ⟨hH, h9, hbd, hta⟩ := h b hb γ hγ q hq
  exact mcSingleQ_of_open b hb γ hγ q hH h9 hbd hta

/-- **`PureDigitCubeRestMCLow` from the named `d = 2` nodes** (`d = 1` is proved). -/
theorem low_of_open (hS : SingleQOpen) (hP : PairQOpen) : IntMCPD.PureDigitCubeRestMCLow :=
  IntMCLow1.low_of_deg2 (deg2Single_of_open hS) (deg2Pair_of_open hP)

theorem pureDigitCube_of_open (hS : SingleQOpen) (hP : PairQOpen) : CubeBox.PureDigitCubeInput :=
  IntMCPD.pureDigitCube_of_low (low_of_open hS hP)

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.deg2Pair_of_open
#print axioms H4P.HL.UR.DC.IntMCPQ.deg2Single_of_open
#print axioms H4P.HL.UR.DC.IntMCPQ.low_of_open
#print axioms H4P.HL.UR.DC.IntMCPQ.pureDigitCube_of_open
