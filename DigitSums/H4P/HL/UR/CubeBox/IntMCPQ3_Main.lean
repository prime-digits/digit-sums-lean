import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ3_HStart
import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ3_HSched
import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ3_HFinish
import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ3_BlockDel

/-!
# App. G, pairs in degree `d = 2` (IntMCPQ3): state after this seat

* `IntMCPQ3_High`: `HighMCPQ` split into five `d = 2` §6 nodes (`highMCPQ_of_parts`, mass from
  `massMCPQ_holds`);
* `IntMCPQ3_HStart`: `hStartMonoMCPQ_holds` (PROVED); `IntMCPQ3_HSched`: `hSchedMCPQ_holds`
  (PROVED); `IntMCPQ3_HFinish`: `hFinishMCPQ_holds` (PROVED);
* **`highMCPQ_of_cancel`**: `HCauchyMCPQ → HCancelMCPQ → HighMCPQ`;
* **`mcPairQ_of_four`**: `HCauchyMCPQ`, `HCancelMCPQ`, `Eq9MCPQ`, `BlockDelMCPQ` → `MCPair`;
* **`highMCPQ_of_three`**: `HCauchyMCPQ → HCancelMCPQ → HFinishMCPQ → HighMCPQ`;
* **`mcPairQ_of_five`**: `HCauchyMCPQ`, `HCancelMCPQ`, `HFinishMCPQ`, `Eq9MCPQ`, `BlockDelMCPQ`
  give `MCPair` for every quadratic `P` (`d = 2`, every `u > 0`, `c, η` before `P`);
* `IntMCPQ3_BlockDel`: the obstruction to the public pair §8 (`slope_gap`, `not_mixedIdTest`,
  `not_pass9Plus`); `BlockDelMCPQ` is unchanged and still OPEN (see that file's header for why the
  single-family restatement is not stated).
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.MultiCorner

/-- **PROVED**: `HighMCPQ` from the three remaining `d = 2` §6 pair nodes. -/
theorem highMCPQ_of_three (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) (u : ℝ) (hu : 0 < u)
    (hCU : HCauchyMCPQ b γ q u) (hNU : HCancelMCPQ b γ q u) (hFU : HFinishMCPQ b γ q u) :
    HighMCPQ b γ D q u :=
  highMCPQ_of_parts b hb γ D q u hu (hSchedMCPQ_holds b hb q u hu)
    (hStartMonoMCPQ_holds b (by omega) γ q u) hCU hNU hFU

/-- **PROVED**: the `d = 2` pair skeleton with `HighMCPQ` reduced to three §6 nodes. -/
theorem mcPairQ_of_five (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hCU : HCauchyMCPQ b γ q u) (hNU : HCancelMCPQ b γ q u) (hFU : HFinishMCPQ b γ q u)
    (h9 : Eq9MCPQ b q u) (hbd : BlockDelMCPQ b hb γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPairQ_of_three b hb γ hγ q u hu (highMCPQ_of_three b hb γ 0 q u hu hCU hNU hFU) h9 hbd

/-- **PROVED**: `HighMCPQ` from the two remaining `d = 2` §6 pair nodes. -/
theorem highMCPQ_of_cancel (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) (u : ℝ) (hu : 0 < u)
    (hCU : HCauchyMCPQ b γ q u) (hNU : HCancelMCPQ b γ q u) : HighMCPQ b γ D q u :=
  highMCPQ_of_three b hb γ D q u hu hCU hNU (hFinishMCPQ_holds b hb γ q u hu)

/-- **PROVED**: the `d = 2` pair skeleton, open inputs `HCauchyMCPQ`, `HCancelMCPQ`, `Eq9MCPQ`,
`BlockDelMCPQ`. -/
theorem mcPairQ_of_four (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hCU : HCauchyMCPQ b γ q u) (hNU : HCancelMCPQ b γ q u)
    (h9 : Eq9MCPQ b q u) (hbd : BlockDelMCPQ b hb γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPairQ_of_three b hb γ hγ q u hu (highMCPQ_of_cancel b hb γ 0 q u hu hCU hNU) h9 hbd

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.highMCPQ_of_three
#print axioms H4P.HL.UR.DC.IntMCPQ.mcPairQ_of_five
#print axioms H4P.HL.UR.DC.IntMCPQ.highMCPQ_of_cancel
#print axioms H4P.HL.UR.DC.IntMCPQ.mcPairQ_of_four
