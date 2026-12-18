import DigitSums.H4P.HL.E.G7_FresBase
import DigitSums.H4P.HL.E.G7_Transport
import DigitSums.H4P.HL.E.G7_Morse

/-!
# Node G7 (Duet E seat g7): assembly — `NormSP` and G7 PROVED

* `fresnelSF : FresnelSF` — scale-free quadratic stationary phase (G7.3), OURS;
* `morseMap : MorseMap` — the Morse map of `ψ(t) = t − log(1+t)` (G7.1), OURS
  (`G7_Morse.lean`);
* `normSP : NormSP` — D's normalized stationary-phase statement (`D/G7_Stationary.lean` l.47),
  OURS, no hypotheses;
* `g7 : G7_StationaryPhase` — the G7 node statement (via D's `g7_of_normSP`), no hypotheses;
* `grhL2_of_nodes_G5` — D's G0 corollary with `NormSP` discharged.
No Input is used; BKY13 Prop. 8.2 is not used.
-/

namespace H4P.HL.E.G7

open H4P.HL.D.Case1

/-- **G7.3 (OURS, unconditional).** -/
theorem fresnelSF : FresnelSF := fresnelSF_of_base fresBase

/-- **`NormSP` modulo the Morse map (OURS).** -/
theorem normSP_of_morseMap (hM : MorseMap) : NormSP :=
  normSP_of_transport_fresnelSF (transport_of_morseMap hM) fresnelSF

/-- **`NormSP` (OURS, unconditional).** -/
theorem normSP : NormSP := normSP_of_morseMap morseMap

/-- **Node G7 modulo the Morse map.** -/
theorem g7_of_morseMap (hM : MorseMap) : G7_StationaryPhase :=
  g7_of_normSP (normSP_of_morseMap hM)

/-- **Node G7 (OURS, unconditional).** -/
theorem g7 : G7_StationaryPhase := g7_of_normSP normSP

/-- D's G0 corollary with `NormSP` discharged (G5 and `LiftMeanSquare` remain hypotheses). -/
theorem grhL2_of_nodes_G5 (hR : H4P.HL.D.Case1.Inputs.RvM_LocalCount)
    (h5 : H4P.SpecHL.Inputs.DirichletGRH → H4P.HL.D.Case1.G5_ExplicitFormula)
    (hL : H4P.SpecHL.Inputs.DirichletGRH → H4P.HL.D.Case2.LiftMeanSquare) :
    H4P.HL.C2.Stmt.GrhL2 :=
  H4P.HL.D.grhL2_of_nodes_G5_normSP hR h5 normSP hL

end H4P.HL.E.G7

#print axioms H4P.HL.E.G7.fresnelSF
#print axioms H4P.HL.E.G7.morseMap
#print axioms H4P.HL.E.G7.normSP
#print axioms H4P.HL.E.G7.g7
#print axioms H4P.HL.E.G7.grhL2_of_nodes_G5
