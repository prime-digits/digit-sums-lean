import DigitSums.H4P.HL.UR.CubeBox.IntMCQD2_Glue
import DigitSums.H4P.HL.UR.CubeBox.IntMCQFinal

/-!
# App. G, d = 2 single sums: state after the IntMCQD2 thread (20 Dec)

`BlockDelMCQ` (§8 for the d = 2 family) is PROVED (`IntMCQD2_Glue.blockDelMCQ_holds`):

* `IntMCQD2_BlockCarry`: label-product uniform base `PhiQ`, carry step `phiQ_carry`, density step
  `phiQ_d` (terminal `cfgCube`, carries `Fin (K + 2)`) — PROVED;
* `IntMCQD2_BlockCore`: `blockDelMCQ_of_parts : BDeleteMCQ → BUniformMCQ → BDensityMCQ →
  BlockDelMCQ` — PROVED;
* `IntMCQD2_BlockDel`: `bDeleteMCQ_holds` — PROVED;
* `IntMCQD2_BlockDen`: `bDensityMCQ_holds` — PROVED (identity line excluded at every path-0 label);
* `IntMCQD2_UnifGrid`, `IntMCQD2_Unif`: `apGridQ`, `uniformQ_ct`, `bUniformMCQ_of_glue` — PROVED;
* `IntMCQD2_Glue`: `glueMCQ_holds` (the path-0 labels glue at the `U`-block with the constant
  shift `σ_ι φ / L`) — PROVED.

**`mcSingle_deg2_of_open`**: the d = 2 single-sum part of `PureDigitCubeRestMCLow` from the three
remaining open nodes `HighMCQ`, `Eq9MCQ`, `TermAvgQ` (twists of degree `≤ 1`, `D = 1`).
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMCQ

/-- **App. G, d = 2 single** (PROVED, conditional on `HighMCQ`, `Eq9MCQ`, `TermAvgQ`). -/
theorem mcSingle_deg2_of_open (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) (q : ℕ)
    (hH : HighMCQ b γ 1 q) (h9 : Eq9MCQ b q) (hta : TermAvgQ b hb γ q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c₁ η₁ :=
  mcSingleQ_of_open b hb γ hγ q hH h9 (blockDelMCQ_holds b hb γ 1 q) hta

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.mcSingle_deg2_of_open
