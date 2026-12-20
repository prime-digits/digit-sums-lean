import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_HighCauchy

/-!
# App. G, pairs (`d ≥ 3`): `HighMCPP` reduced to three §6 nodes (state after this seat)

`HStartMonoMCPP` (`hStartMonoMCPP_holds`), `HRatioMCPP` (`hRatioMCPP_holds`) and, from the
`S⁺` pair mass, `HCauchyMCPP` (`hCauchyMCPP_of_mass_ratio`) are theorems; `MassMCPP` comes from
`Eq4MCPP` (`margMCPP_of_eq4`, `massMCPP_of_marg`), and `Eq4MCPP` from `ModeMCPP`.

* **`highMCPP_of_three`**: `Eq4MCPP → HSchedMCPP → HCancelMCPP → HFinishMCPP → HighMCPP`;
* **`mcPair_of_high3`**: `ModeMCPP`, `HSchedMCPP`, `HCancelMCPP`, `HFinishMCPP`, `Eq9MCPP`,
  `BlockDelMCPP` → `MCPair` (`d ≥ 3`, every `u > 0`, `c, η` before `P`).
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP

/-- **`HighMCPP` from `Eq4MCPP` and three §6 pair nodes** (PROVED). -/
theorem highMCPP_of_three (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D q : ℕ)
    (u : ℝ) (hu : 0 < u) (h4 : Eq4MCPP b d q u) (hSU : HSchedMCPP b d q u)
    (hNU : HCancelMCPP b d γ q u) (hFU : HFinishMCPP b d γ q u) : HighMCPP b d γ D q u := by
  have hMa : MassMCPP b d q u := massMCPP_of_marg b d q u (margMCPP_of_eq4 b hb d q u hu h4)
  exact highMCPP_of_parts b hb d γ D q u hSU (hStartMonoMCPP_holds b (by omega) d γ q u) hMa
    (hCauchyMCPP_of_mass_ratio b hb d γ q u hMa (hRatioMCPP_holds b hb d hd u hu)) hNU hFU

/-- **`MCPair` for `d ≥ 3`** (PROVED) from `ModeMCPP`, the three open §6 pair nodes,
`Eq9MCPP` and `BlockDelMCPP`. -/
theorem mcPair_of_high3 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hmo : ModeMCPP b d q u) (hSU : HSchedMCPP b d q u) (hNU : HCancelMCPP b d γ q u)
    (hFU : HFinishMCPP b d γ q u) (h9 : Eq9MCPP b d q u) (hbd : BlockDelMCPP b hb d γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_of_open5 b hb d hd γ hγ q u hu hmo
    (highMCPP_of_three b hb d hd γ 0 q u hu (eq4MCPP_of_mode b hb d hd q u hu hmo) hSU hNU hFU)
    h9 hbd

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.highMCPP_of_three
#print axioms H4P.HL.UR.DC.IntMCPD.mcPair_of_high3
