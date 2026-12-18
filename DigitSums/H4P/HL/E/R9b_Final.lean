import DigitSums.H4P.HL.E.R9b_Win

/-!
# Node R9 (Duet E seat r9): `TransferT1` from `ModelStepL3`, `MajorantM4` and `R8Dom`

Paper: H4 v7.3 (`duetE-work/T2/h4v73.tex`), `lem:transfer-T1` (l.332–350), consumed by R15
(`D/R15_Contradiction.lean`, `TransferT1`, applied at l.391).

`transferT1_of_majorant` combines
* `transferT1_of_step5` (R9b_Step5: Step 5 with the F1 fix `C_box ≥ 2`, Step 6, Step 4's
  constant bookkeeping, and the cut of l.380),
* `winBound_of_majorant` (R9b_Win) and `stripBound_of_majorant` (R9b_Strip), which discharge
  `WinBound` and `StripBound` from Duet D's `MajorantM4`,
* `sizeOK_of`, `scaleL3_of` (R9b_SizeOK, R9b_Step5).

What remains open (hypotheses of the theorem):
* `ModelStepL3` — Steps 1–4 of the proof (Tao–Ziegler's generalized von Neumann theorem,
  dense model theorem and dual-function approximation, adapted to `μ_j`): node R9.M3;
* `MajorantM4` — `lem:majorant-m4`, case (b) (node R8, Duet D's statement);
* `R8Dom` — the domination of the cut weights (node R8; the R8 seat's draft `r8Dom_of`
  derives it from `GBParams`, REPORTED).
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R9

/-- **R15's `TransferT1` (node R9), CONDITIONAL on `ModelStepL3`, `MajorantM4`, `R8Dom`.**
Parameters: `κ > 0`, `C_box ≥ 2` (finding F1), `1 ≤ k ≤ d`, `C ≥ 1`, `η > 0`, `w → ∞`,
`W ≤ log X`, and the `MajorantM4` constants `L_max ≥ 2`, `C_c ≥ max(2, D_*)`. -/
theorem transferT1_of_majorant (K : KappaData) (κ : ℝ) (hκ : 0 < κ) (Cbox : ℕ)
    (hCbox : 2 ≤ Cbox) (χ : ℝ → ℝ) (d k : ℕ) (η C : ℝ) (hη : 0 < η) (w : ℝ → ℕ) (hd : 1 ≤ d)
    (hk : 1 ≤ k) (hkd : k ≤ d) (hC : 1 ≤ C) (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) (Lmax Cc : ℝ)
    (hL2 : 2 ≤ Lmax) (hC2 : 2 ≤ Cc) (hCD : (K.Dstar : ℝ) ≤ Cc)
    (hM3 : ModelStepL3 K κ Cbox χ d k η C w) (hMaj : MajorantM4 d η Lmax Cc κ χ w)
    (hD : R8Dom χ κ d k η C w) : TransferT1 K κ d k η w :=
  transferT1_of_step5 K κ hκ Cbox hCbox χ d k η C hη w hd hk hkd hC hw hWlog hM3
    (winBound_of_majorant K κ hκ Cbox (by omega) χ d k hk hkd η hη w hw hWlog Lmax Cc hL2 hC2
      hCD hMaj)
    (stripBound_of_majorant K κ hκ χ d k hk hkd η hη w hw hWlog Lmax Cc hL2 hC2 hCD hMaj) hD

end H4P.HL.E.R9
