import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq9F4Mixed
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq5PPMain
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_State2

/-!
# Paper 4 App. G: `MCPair`, `d ≥ 3`, state after the F4 seat (20 Dec)

PROVED this seat: `Eq5MCPP` (`eq5MCPP_holds`, INT (5) for the `S⁺` pair weight) and the eq. (9)
test `F4` (`eq9F4MCPP_holds`), hence `Eq9MCPP` for `d ≥ 3` (`eq9MCPP_d3`).

* **`mcPair_d3_of_F4`**: `MCPair` for `d ≥ 3` from `CauchyStepMCPP` and `MarkMCPP` alone;
* `mcPair_d3_of_harm` (kept): the same with `MixedHarmMCPP` as an (now proved) input;
* `eq5MCPP_d3`, `eq9MCPP_d3`.
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP

/-- **`MCPair` for `d ≥ 3`** (PROVED from three open nodes; `F4` replaced by `MixedHarmMCPP`). -/
theorem mcPair_d3_of_harm (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hCS : CauchyStepMCPP b d q u) (hMk : MarkMCPP b d q u)
    (hH : MixedHarmMCPP b d q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_d3_of_three b hb d hd γ hγ q u hu hCS hMk (eq9F4MCPP_of_harm b hb d hd q u hu hH)

/-- `Eq5MCPP` holds for `d ≥ 3` (record). -/
theorem eq5MCPP_d3 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) (u : ℝ) (hu : 0 < u) :
    Eq5MCPP b d q u := eq5MCPP_holds b hb d hd q u hu

/-- **`Eq9MCPP` for `d ≥ 3`** (PROVED: `F4` closed). -/
theorem eq9MCPP_d3 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) (u : ℝ) (hu : 0 < u) :
    Eq9MCPP b d q u := eq9MCPP_of_F4 b hb d hd q u hu (eq9F4MCPP_holds b hb d hd q u hu)

/-- **`MCPair` for `d ≥ 3`** (PROVED from the two open §6 nodes `CauchyStepMCPP`, `MarkMCPP`). -/
theorem mcPair_d3_of_F4 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hCS : CauchyStepMCPP b d q u) (hMk : MarkMCPP b d q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_d3_of_three b hb d hd γ hγ q u hu hCS hMk (eq9F4MCPP_holds b hb d hd q u hu)

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.eq9MCPP_d3
#print axioms H4P.HL.UR.DC.IntMCPD.mcPair_d3_of_F4
#print axioms H4P.HL.UR.DC.IntMCPD.mcPair_d3_of_harm
#print axioms H4P.HL.UR.DC.IntMCPD.eq5MCPP_d3
