import DigitSums.H4P.HL.E.H0d5_Minor
import DigitSums.H4P.HL.E.H0d_Boundary
import DigitSums.H4P.HL.E.Sel_UpperSieve

/-!
# Node H0d (Duet E seat `h0d`): `Stmt.MidDegree`, final assembly

Paper: v7.3 (`notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex`), `thm:main-grh` item (2), second
sentence (l.78); proof: `rem:uncond-obstruction` (l.243–245), the parenthesis at l.353,
`lem:parseval-sharp` (l.260–292).

This file puts together
* `H0d5_Reduce.midDegree_of_U` (scale-by-scale `thm:reduction` at `H = ⌊X^{1/d}⌋`),
* `H0d5_Minor.minorArcAnalysis_of_children` (the per-scale minor arcs from seat `r13`'s three
  elementary children `KernelCover`, `TileTransfer`, `OneHatTail`),
* the major arcs for every `K, κ, w` with `w → ∞`, `W ≤ log X` (`MajorArcAll`, OPEN here; seat
  `r13`'s `R13Major.majorArcBound_of_SW` proves exactly this from Siegel–Walfisz and its open
  child `SWtoArcApprox`; that file did not compile at the time of writing, so the bridge is in
  `H0d_FinalSW.lean`),
* `Sel_UpperSieve.selbergUpperSieve_all` (Selberg's upper sieve from HR Thm 5.7, the Input that
  replaces `SelbergUpperSieve` by the ruling of 18 Dec), so that no use of `SelbergUpperSieve`
  remains as a hypothesis.

What is left open is the single statement `R15ChildrenST` below (R15's children `SecondMoment`
and `TransferT1`, i.e. D's open nodes R8 and R9, uniformly in `X^η ≤ H ≤ X^{1/d}` with no `θ`),
plus seat `r13`'s open elementary children and `MajorArcAll`.
-/

open Finset Filter Topology Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3

namespace H4P.HL.E.H0d5

/-- **The children of R15 that remain open for H0d (OPEN)**: D's nodes R8 (`SecondMoment`,
l.534) and R9 (`TransferT1`, l.538–543), uniformly in `X^η ≤ H ≤ X^{1/d}`, for every `η ∈ (0, 1/d]`
and Peluse data `(e, B_b)`, at one choice of `K, κ, w`. Neither uses `eq:all-center-L2`.
This is `R15ChildrenU` without the major arcs (which hold for every `K, κ, w` by
`R13Major.majorArcBound_of_SW`). -/
def R15ChildrenST : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, 0 < η → η ≤ 1 / (d : ℝ) → ∀ e : ℝ, ∀ Bb : ℕ,
    ∃ K : KappaData, e ≤ K.Cpel ∧ (Bb : ℝ) ≤ K.Bpel ∧ ∃ κ : ℝ, K.Admissible κ ∧
      ∃ w : ℝ → ℕ, Tendsto w atTop atTop ∧
        (∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) ∧
        ∀ k ∈ Icc 1 d, H4P.HL.D.R15.SecondMoment d k η w ∧ H4P.HL.D.R15.TransferT1 K κ d k η w

/-- **R13.6 for every `K, κ, w` (OPEN here)**: the major-arc bound for `1 ≤ k ≤ d`, `η > 0`,
`w → ∞`, `W ≤ log X`. This is the conclusion of seat `r13`'s `R13Major.majorArcBound_of_SW`
(from `SiegelWalfisz` and its open child `SWtoArcApprox`). -/
def MajorArcAll : Prop :=
  ∀ (K : KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ), 1 ≤ k → k ≤ d → 0 < η →
    Tendsto w atTop atTop → (∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) →
      H4P.HL.E.R13.MajorArcBound K κ d k η w

/-- `R15ChildrenU` from `R15ChildrenST` and the major arcs. -/
theorem r15ChildrenU_of_ST (hM : MajorArcAll) (h : R15ChildrenST) : R15ChildrenU := by
  intro d hd η hη0 hη e Bb
  obtain ⟨K, hKC, hKB, κ, hκ, w, hw, hW, hk⟩ := h d hd η hη0 hη e Bb
  refine ⟨K, hKC, hKB, κ, hκ, w, hw, hW, fun k hk' => ?_⟩
  have hk'' := mem_Icc.1 hk'
  exact ⟨(hk k hk').1, (hk k hk').2,
    hM K κ d k η w hk''.1 hk''.2 hη0 hw hW⟩

/-- **H0d: `Stmt.MidDegree` (frozen; `thm:main-grh` item (2), second sentence)**, CONDITIONAL on
* the accepted Inputs `Sel.HR_Thm5_7` (HR 1974 Thm 5.7, replacing `SelbergUpperSieve`),
  `D.Inputs.SiegelWalfisz`, `D.Inputs.PeluseThm33` (and `MRT_MinorArc`, a hypothesis of the frozen
  statement itself);
* seat `r13`'s open elementary children `KernelCover`, `TileTransfer`, `OneHatTail`, and the
  major arcs `MajorArcAll`;
* the open `R15ChildrenST` (D's R8, R9).
No GRH input. -/
theorem midDegree_of_children (hHR : H4P.HL.E.Sel.HR_Thm5_7)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hP : H4P.HL.D.Inputs.PeluseThm33)
    (hKC : H4P.HL.E.R13.Minor.KernelCover) (hTT : ∀ d k : ℕ, H4P.HL.E.R13.Minor.TileTransfer d k)
    (hOT : H4P.HL.E.R13.Minor.OneHatTail) (hM : MajorArcAll)
    (h : R15ChildrenST) : H4P.HL.C2.Stmt.MidDegree :=
  midDegree_of_U (H4P.HL.E.Sel.selbergUpperSieve_all hHR) hSW hP
    (minorArcAnalysis_of_children hKC hTT hOT) (r15ChildrenU_of_ST hM h)

/-- The main headline from the same children (for comparison: H0d costs nothing beyond the main
headline's open children, given the GRH cases of `lem:grh-L2`). -/
theorem headline_of_children (hHR : H4P.HL.E.Sel.HR_Thm5_7)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hP : H4P.HL.D.Inputs.PeluseThm33)
    (hKC : H4P.HL.E.R13.Minor.KernelCover) (hTT : ∀ d k : ℕ, H4P.HL.E.R13.Minor.TileTransfer d k)
    (hOT : H4P.HL.E.R13.Minor.OneHatTail) (hM : MajorArcAll)
    (h : R15ChildrenST)
    (h1 : H4P.SpecHL.Inputs.DirichletGRH → H4P.HL.C3.Case1)
    (h2 : H4P.SpecHL.Inputs.DirichletGRH → H4P.HL.C3.Case2) :
    H4P.HL.C2.Stmt.MainGRH ∧ H4P.HL.C2.Stmt.MainGRH_natural ∧ H4P.HL.C2.Stmt.MainGRH_ae ∧
      H4P.HL.C2.Stmt.SmallDegree ∧ H4P.HL.C2.Stmt.SmallDegree_natural :=
  headline_of_U (H4P.HL.E.Sel.selbergUpperSieve_all hHR) hSW hP
    (minorArcAnalysis_of_children hKC hTT hOT) (r15ChildrenU_of_ST hM h) h1 h2

end H4P.HL.E.H0d5
