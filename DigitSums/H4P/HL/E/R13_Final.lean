import DigitSums.H4P.HL.E.R13_Minor
import DigitSums.H4P.HL.E.R13_KCover
import DigitSums.H4P.HL.E.R13_SWArc

/-!
# R13 (seat r13): `PairCorrMS` from the accepted Input `SiegelWalfisz`

Paper: `H4-final-v7.3.tex`, `lem:parseval-sharp` (l.264–292).

Node R13 as D reduced it (`D/R13_PairCorr.lean`): `PairCorrMS K κ d k η w`. Its two arc children
(`R13_ParsevalSharp.pairCorrMS_of_arcs`) are now discharged:
* `MinorArcBound` by `Minor.minorArcBound_of_children` with the three proved children
  `KCover.kernelCover`, `Tile.tileTransfer`, `OneHat.oneHatTail`, under the theorem hypothesis
  `AllCenterL2 θ` (`eq:all-center-L2`, part of the headline's statement, not an Input), `θ < η`;
* `MajorArcBound` by `R13Major.majorArcBound_of_SW` with the proved child
  `SWArc.sWtoArcApprox`, from the accepted Input `H4P.HL.D.Inputs.SiegelWalfisz`.

Side conditions carried (the earlier `MajorArcBound` was false without them): `1 ≤ k ≤ d`,
`0 ≤ θ < η ≤ 1` (so `η > 0`), `w → ∞`, eventually `W = primorial (w X) ≤ log X`.
-/

open Finset Filter

namespace H4P.HL.E.R13.Final

open H4P.SpecHL H4P.HL H4P.HL.E.R13

/-- **R13 (`PairCorrMS`)**, conditional only on the accepted Input `SiegelWalfisz` and on the
headline's hypothesis `AllCenterL2 θ`. -/
theorem pairCorrMS_of_SW (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (K : C3.KappaData) (κ : ℝ)
    (d k : ℕ) (η θ : ℝ) (w : ℝ → ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d) (hθ0 : 0 ≤ θ) (hθη : θ < η)
    (hη1 : η ≤ 1) (hw : Tendsto w atTop atTop)
    (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) (hL2 : AllCenterL2 θ) :
    H4P.HL.D.R13.PairCorrMS K κ d k η w :=
  pairCorrMS_of_arcs K κ d k η w hW
    (Minor.minorArcBound_of_children K κ d k hk1 θ η hθ0 hθη hη1 w hW hL2 KCover.kernelCover
      (Tile.tileTransfer d k) OneHat.oneHatTail)
    (R13Major.majorArcBound_of_SW hSW SWArc.sWtoArcApprox K κ d k η w hk1 hkd (by linarith) hw hW)

/-- D's `R15ChildrenP` without the `PairCorrMS` conjunct (the other two children of R15). -/
def R15ChildrenRest : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ < 1 / 3 → AllCenterL2 θ →
    ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, θ < η → η ≤ 1 / (d : ℝ) → ∀ e : ℝ, ∀ Bb : ℕ,
      ∃ K : C3.KappaData, e ≤ K.Cpel ∧ (Bb : ℝ) ≤ K.Bpel ∧ ∃ κ : ℝ, K.Admissible κ ∧
        ∃ w : ℝ → ℕ, Tendsto w atTop atTop ∧
          (∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) ∧
          ∀ k ∈ Icc 1 d, H4P.HL.D.R15.SecondMoment d k η w ∧ H4P.HL.D.R15.TransferT1 K κ d k η w

/-- **R13 plugged into R15**: `SiegelWalfisz → R15ChildrenRest → R15ChildrenP`. -/
theorem r15ChildrenP_of_SW (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (h : R15ChildrenRest) :
    H4P.HL.D.R13.R15ChildrenP := by
  intro θ hθ0 hθ hL d hd η hθη hη e Bb
  obtain ⟨K, hKC, hKB, κ, hκ, w, hw, hW, hk⟩ := h θ hθ0 hθ hL d hd η hθη hη e Bb
  refine ⟨K, hKC, hKB, κ, hκ, w, hw, hW, fun k hk' => ?_⟩
  obtain ⟨h1, h2⟩ := hk k hk'
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hη1 : η ≤ 1 := hη.trans ((div_le_one (by linarith : (0 : ℝ) < d)).2 hd1)
  obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.1 hk'
  exact ⟨h1, h2, pairCorrMS_of_SW hSW K κ d k η θ w hk1 hkd hθ0 hθη hη1 hw hW hL⟩

end H4P.HL.E.R13.Final
