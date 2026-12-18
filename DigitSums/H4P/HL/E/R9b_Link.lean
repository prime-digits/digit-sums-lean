import DigitSums.H4P.HL.E.R9b_Final
import DigitSums.H4P.HL.E.R8b_Route
import DigitSums.H4P.HL.E.R8b_Params

/-!
# Node R9 (Duet E seat r9): `TransferT1` with `R8Dom` discharged by the R8 seat's drafts

Imports the R8 seat's files `E/R8b_Route.lean` (`r8Dom_of`: R9's `R8Dom` from `GBParams`) and
`E/R8b_Params.lean` (`gbParams_of`: `GBParams` for `d ≥ 2`, `0 < κ ≤ 1`, `B ≥ 4/(κη)`, under
`W ≤ log X`). Those files belong to seat r8 and were compiled by seat r9 into its own output
directory from the snapshot of 18 Dec ~04:31 UTC (rc=0, no `sorry`); they are not edited here.

`transferT1_of_modelStep` : R15's `TransferT1` CONDITIONAL only on `ModelStepL3` (Steps 1–4 of
`lem:transfer-T1`, with the constant `C = 4 max(B/χ(0)², 1)²`, `B = 4/(κη)`) and `MajorantM4`
(`lem:majorant-m4`, case (b)).
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R9

/-- The domination constant of `r8Dom_of` at `B = 4/(κη)`. -/
noncomputable def CdomR9 (χ : ℝ → ℝ) (κ η : ℝ) : ℝ := 4 * max ((4 / (κ * η)) / χ 0 ^ 2) 1 ^ 2

theorem one_le_CdomR9 (χ : ℝ → ℝ) (κ η : ℝ) : 1 ≤ CdomR9 χ κ η := by
  unfold CdomR9
  have h1 : (1 : ℝ) ≤ max ((4 / (κ * η)) / χ 0 ^ 2) 1 := le_max_right _ _
  have h2 : (1 : ℝ) ≤ max ((4 / (κ * η)) / χ 0 ^ 2) 1 ^ 2 := one_le_pow₀ h1
  linarith

/-- **R15's `TransferT1` (node R9), CONDITIONAL on `ModelStepL3` and `MajorantM4` only.**
For `d ≥ 2`, `1 ≤ k ≤ d`, `0 < κ ≤ 1`, `η > 0`, `C_box ≥ 2`, admissible `χ`, `w → ∞`,
`W ≤ log X`, `L_max ≥ 2`, `C_c ≥ max(2, D_*)`. -/
theorem transferT1_of_modelStep (K : KappaData) (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (Cbox : ℕ) (hCbox : 2 ≤ Cbox) (χ : ℝ → ℝ) (hχ : ChiAdm χ) (d k : ℕ) (hd : 2 ≤ d)
    (hk : 1 ≤ k) (hkd : k ≤ d) (η : ℝ) (hη : 0 < η) (w : ℝ → ℕ)
    (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) (Lmax Cc : ℝ)
    (hL2 : 2 ≤ Lmax) (hC2 : 2 ≤ Cc) (hCD : (K.Dstar : ℝ) ≤ Cc)
    (hM3 : ModelStepL3 K κ Cbox χ d k η (CdomR9 χ κ η) w)
    (hMaj : MajorantM4 d η Lmax Cc κ χ w) : TransferT1 K κ d k η w := by
  have hB : (0 : ℝ) ≤ 4 / (κ * η) := by positivity
  have hP := E.R8b.gbParams_of hd hη hκ hκ1 (le_refl (4 / (κ * η))) hWlog
  have hD : R8Dom χ κ d k η (CdomR9 χ κ η) w := E.R8b.r8Dom_of hχ hk hkd hB hP
  exact transferT1_of_majorant K κ hκ Cbox hCbox χ d k η (CdomR9 χ κ η) hη w (by omega) hk hkd
    (one_le_CdomR9 χ κ η) hw hWlog Lmax Cc hL2 hC2 hCD hM3 hMaj hD

end H4P.HL.E.R9
