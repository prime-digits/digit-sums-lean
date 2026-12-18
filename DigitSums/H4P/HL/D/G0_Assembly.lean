import DigitSums.H4P.HL.D.Case1_CharRed
import DigitSums.H4P.HL.D.Case2_Assembly

/-!
# G0: `lem:grh-L2` assembled from its open children (Duet D)

Tree node G0 (v7.1 l.193–271): GRH ⇒ `eq:all-center-L2` at θ = 0 (`C2.Stmt.GrhL2`).
The step itself is the Dirichlet splitting into Case 1 and Case 2 (`C3.grhL2_of_cases`, G1).
Here it is combined with the proved assemblies of the two cases, so that `Stmt.GrhL2` rests
only on the named Input `Inputs.RvM_LocalCount` and the open node statements:

* Case 1 (l.200–257): G5 `G5_ExplicitFormula`, G6 `G6_NonStationary`, G7 `G7_StationaryPhase`,
  G9 `G9_MainL2` (G8 is proved from `RvM_LocalCount`, `CharReduction` is proved);
* Case 2 (l.259–270): `Case2.LiftMeanSquare` (the character expansion plus G11; G10 is proved).

Each open statement is taken under GRH, as the paper uses it.
-/

namespace H4P.HL.D

open H4P.SpecHL

/-- **G0.** `lem:grh-L2` from the local zero count and the open children G5, G6, G7, G9 and
`LiftMeanSquare`, each assumed under GRH. -/
theorem grhL2_of_nodes (hR : Case1.Inputs.RvM_LocalCount)
    (h5 : Inputs.DirichletGRH → Case1.G5_ExplicitFormula)
    (h6 : Inputs.DirichletGRH → Case1.G6_NonStationary)
    (h7 : Inputs.DirichletGRH → Case1.G7_StationaryPhase)
    (h9 : Inputs.DirichletGRH → Case1.G9_MainL2)
    (hL : Inputs.DirichletGRH → Case2.LiftMeanSquare) :
    H4P.HL.C2.Stmt.GrhL2 :=
  C3.grhL2_of_cases
    (fun hG => Case1.case1_of_grh_nodes hG hR (h5 hG) (h6 hG) (h7 hG) (h9 hG))
    (fun hG => Case2.case2_of_lift (hL hG))

#print axioms grhL2_of_nodes

end H4P.HL.D
