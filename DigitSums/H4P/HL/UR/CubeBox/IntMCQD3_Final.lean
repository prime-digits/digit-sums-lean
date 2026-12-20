import DigitSums.H4P.HL.UR.CubeBox.IntMCQD3_Cauchy
import DigitSums.H4P.HL.UR.CubeBox.IntMCQD2_Final

/-!
# App. G, d = 2 single sums (MCQD3): `HCancelMCQ` PROVED; `MCSingle` from `Eq9MCQ` and `TermAvgQ`

* **`hCancelMCQ_holds : HCancelMCQ b γ q`** (PROVED, no input): `hCancelMCQ_of_parts` with
  `cauchyStepMCQd_holds` (INT (6) + Cauchy step for every label on the support of `C2.W`) and
  `guardMCQd_holds` (guard count of every label under `C2.jw`);
* **`highMCQ_holds : HighMCQ b γ 1 q`** (PROVED: all five §6 nodes of the d = 2 family);
* **`mcSingle_deg2_of_eq9_term`**: `MCSingle b P γ q u₀ c₁ η₁` for every `P` of degree 2 with
  positive leading coefficient, from the two remaining open nodes `Eq9MCQ` and `TermAvgQ`.
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMCQ

/-- **`HCancelMCQ` PROVED** (d = 2, every `b ≥ 2`, every `γ`, `q`). -/
theorem hCancelMCQ_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) : HCancelMCQ b γ q :=
  hCancelMCQ_of_parts b hb γ q (cauchyStepMCQd_holds b hb 2 rfl q) (guardMCQd_holds b hb 2 rfl q)

/-- **`HighMCQ` PROVED** (d = 2, twists of degree `≤ D`). -/
theorem highMCQ_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) : HighMCQ b γ D q :=
  highMCQ_of_cancel b hb γ D q (hCancelMCQ_holds b hb γ q)

/-- **App. G, d = 2 single sums** (PROVED, conditional on `Eq9MCQ` and `TermAvgQ` only). -/
theorem mcSingle_deg2_of_eq9_term (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) (q : ℕ)
    (h9 : Eq9MCQ b q) (hta : TermAvgQ b hb γ q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c₁ η₁ :=
  mcSingle_deg2_of_cancel b hb γ hγ q (hCancelMCQ_holds b hb γ q) h9 hta

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.hCancelMCQ_holds
#print axioms H4P.HL.UR.DC.IntMCQD2.highMCQ_holds
#print axioms H4P.HL.UR.DC.IntMCQD2.mcSingle_deg2_of_eq9_term
