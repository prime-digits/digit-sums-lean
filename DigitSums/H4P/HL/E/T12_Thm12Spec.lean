import DigitSums.H4P.HL.D.R13_PairCorr

/-!
# T12 (Duet E seat): Paper 4 Theorem 1.2 (`thm:reduction`) — the two frozen statement forms

STATUS: **DRAFT** (written, not compiled: `/home/claude/gate/READY` did not exist).

Paper: `notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex` (v7.3), `thm:reduction`, statement l.90–92,
proof l.352–414 (the part after l.353; l.353 itself derives Theorem 1.1 from it).

Theorem 1.2 is node R16 of the Theorem 1.1 tree (`notes/duet/out/lean-h4c/headline/TREE.md`):
every node of its proof is a node of that tree (R0–R16). It has two statement files:
* `H4P.HL.C2.Stmt.Reduction` (`HL/C2/Headline.lean`, FOR FREEZE; conclusion `HLUniform`);
* `H4P.SpecHL.reduction` (`H4P/SpecHL.lean`; conclusion `HLMoment`, Duet B's reading R1).

This file adds only bookkeeping:
* `specHL_reduction_of_stmt` : `Stmt.Reduction → type_of% @SpecHL.reduction`, by Duet C's
  `C2.hlMoment_of_uniform` (node H0e, REPORTED proved);
* `thm12_of_childrenP` : both forms from the named Inputs used by D's chain
  (`C3.Inputs.SelbergUpperSieve`, `D.Inputs.SiegelWalfisz`, `D.Inputs.PeluseThm33`) and D's open
  child bundle `D.R13.R15ChildrenP` (= SecondMoment ∧ TransferT1 (R9) ∧ PairCorrMS (R13), per
  `k`). CONDITIONAL on those Inputs and on `R15ChildrenP`.

NOTE (ruling of 18 Dec): `SelbergUpperSieve` is being replaced by HR Thm 5.7 transcribed exactly
(separate seat). This file adds no new *mathematical* use of it; it only passes D's existing
hypothesis through. When the replacement lands, swap the hypothesis `hsieve` for the new Input
plus the derivation lemma.
-/

open Filter

namespace H4P.HL.E.T12

/-- `C2.Stmt.Reduction` (uniform-in-`H` form) gives `SpecHL.reduction` (the `HLMoment` form). -/
theorem specHL_reduction_of_stmt (h : H4P.HL.C2.Stmt.Reduction) :
    type_of% @H4P.SpecHL.reduction :=
  fun θ hθ0 hθ1 hL d hd η hη1 hη2 s hs =>
    H4P.HL.C2.hlMoment_of_uniform (h θ hθ0 hθ1 hL d hd η hη1 hη2 s hs)

/-- **Theorem 1.2, both statement forms**, CONDITIONAL on the named Inputs of D's chain and the
open child bundle `R15ChildrenP` (nodes R8/SecondMoment, R9, R13 of the Theorem 1.1 tree). -/
theorem thm12_of_childrenP
    (hsieve : ∀ d : ℕ, 2 ≤ d → H4P.HL.C3.Inputs.SelbergUpperSieve d)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hP : H4P.HL.D.Inputs.PeluseThm33)
    (h : H4P.HL.D.R13.R15ChildrenP) :
    H4P.HL.C2.Stmt.Reduction ∧ type_of% @H4P.SpecHL.reduction := by
  have hR : H4P.HL.C2.Stmt.Reduction :=
    H4P.HL.D.reduction_of_VbuGoal hsieve hSW (H4P.HL.D.R13.vbuGoal_of_childrenP hP h)
  exact ⟨hR, specHL_reduction_of_stmt hR⟩

end H4P.HL.E.T12

#print axioms H4P.HL.E.T12.specHL_reduction_of_stmt
#print axioms H4P.HL.E.T12.thm12_of_childrenP
