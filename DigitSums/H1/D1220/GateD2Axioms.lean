import DigitSums.H4.PairChain
import DigitSums.H4.Final
import DigitSums.H4.Main
import DigitSums.H4P.HL.UR.CubeBox.IntMCD_Single
import DigitSums.H4P.HL.UR.CubeBox.IntMCD_Eq9
import DigitSums.H4P.HL.UR.CubeBox.IntMCQD_Term
import DigitSums.H4P.HL.UR.CubeBox.IntMCQD_Counter
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Marg
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Samp
import DigitSums.H1.D1220.B3SubcaseA
import DigitSums.H1.D1220.RQRoughZQ
import DigitSums.H1.D1220.B2IITail
import DigitSums.H1.D1220.B2MainII
import DigitSums.H1.D1220.EBMajor
/-! Gate D2 (Duet D, 20 Dec 2026): axiom audit of the headline theorems added or changed since gate D1.
Gate D3 renamed two of them: `not_terminalCfgQ_zero` is now `not_terminalCfgQ_unguarded_zero`, and
`mcSingleQ_of_openγ` was folded into `mcSingleQ_of_open` (TerminalCfgQ/TermAvgQ now carry GammaOK). -/
#print axioms H4.pairEst_quad
#print axioms H4.Final.pairEst_all
#print axioms H4.Final.primes
#print axioms H4.Final.gelfond
#print axioms H4.Main.gelfond
#print axioms H4.IntPQ.claimPQ_eq9_of
#print axioms H4P.HL.UR.DC.IntMCD.mcSingle_deg3_holds
#print axioms H4P.HL.UR.DC.IntMCD.eq5MCP_holds
#print axioms H4P.HL.UR.DC.IntMCD.eq9MCP_holds
#print axioms H4P.HL.UR.DC.IntMCQ.not_terminalCfgQ_unguarded_zero
#print axioms H4P.HL.UR.DC.IntMCQ.terminalCfgQ_of_labelGowers
#print axioms H4P.HL.UR.DC.IntMCQ.mcSingleQ_of_open
#print axioms H4P.HL.UR.DC.IntMCPD.mcPair_of_open3
#print axioms H4P.HL.UR.DC.IntMCPD.samplingMCPP_of_parts
#print axioms D1220.B3.node_pcSubcaseA
#print axioms DigitSums.H1.D1220.RQ.BoxCS.n_boxCS
#print axioms DigitSums.H1.D1220.RQ.thm_real_quad_assembly''
#print axioms D1220.B2.node_IITailF
#print axioms D1220.B2.thm_level_signed_of_b3_open3
#print axioms D1220.EB.rows_of_nodesF
