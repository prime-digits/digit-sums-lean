import DigitSums.H4P.HL.UR.CubeBox.IntMCQLowA
import DigitSums.H4P.HL.UR.CubeBox.IntMCQSampling

/-!
# App. G, degree 2: assembly with the remaining open nodes

`mcSingleQ_of_open`: for generic `γ` (`GammaOK b γ`, `(b - 1)γ ∉ ℤ`, as for `d ≥ 3`; the terminal
node `TermAvgQ` carries this hypothesis since Duet D, 20 Dec), the four open d = 2 family nodes `HighMCQ` (§6), `Eq9MCQ` (§7 with the d = 2
test set), `BlockDelMCQ` (§8 with the label-product terminal), `TermAvgQ` (the averaged terminal)
give `MCSingle b P γ q u₀ c η` for every `P` of degree `2` with positive leading coefficient,
`u₀, c, η` before `P`. Sampling (`samplingMCQ_holds`) and the law mass (`lawMassMCQ_holds`) are
PROVED. Written check: `notes/duet/lean-E-1219/G3-CORNERS.md` §15.
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCQ

open H4P.HL.UR.DC.MultiCorner

/-- **App. G, d = 2** (PROVED, conditional on the four open nodes). -/
theorem mcSingleQ_of_open (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) (q : ℕ)
    (hH : HighMCQ b γ 1 q) (h9 : Eq9MCQ b q) (hbd : BlockDelMCQ b hb γ 1 q)
    (hta : TermAvgQ b hb γ q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c η :=
  mcSingleQ_of_low b hb γ hγ q (samplingMCQ_holds b hb γ 1 q) hH h9 hbd hta

end H4P.HL.UR.DC.IntMCQ

#print axioms H4P.HL.UR.DC.IntMCQ.mcSingleQ_of_open
