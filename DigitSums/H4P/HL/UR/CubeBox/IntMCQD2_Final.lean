import DigitSums.H4P.HL.UR.CubeBox.IntMCQD2_High

/-!
# App. G, d = 2 single sums: assembly with `BlockDelMCQ` proved and `HighMCQ` reduced

`mcSingle_deg2_of_cancel`: `MCSingle b P γ q u₀ c₁ η₁` for every `P` of degree 2 with positive
leading coefficient (`u₀, c₁, η₁` before `P`, generic `γ`), from the three open nodes
`HCancelMCQ` (§6 cancellation per label), `Eq9MCQ` (§7) and `TermAvgQ` (averaged terminal).
`BlockDelMCQ` (`blockDelMCQ_holds`) and the other four §6 nodes are PROVED.
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMCQ

/-- **App. G, d = 2** (PROVED, conditional on `HCancelMCQ`, `Eq9MCQ`, `TermAvgQ`). -/
theorem mcSingle_deg2_of_cancel (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) (q : ℕ)
    (hNU : HCancelMCQ b γ q) (h9 : Eq9MCQ b q) (hta : TermAvgQ b hb γ q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c₁ η₁ :=
  mcSingle_deg2_of_open b hb γ hγ q (highMCQ_of_cancel b hb γ 1 q hNU) h9 hta

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.mcSingle_deg2_of_cancel
