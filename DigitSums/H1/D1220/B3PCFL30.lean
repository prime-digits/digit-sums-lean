import DigitSums.H1.D1220.B3PCFL29
import DigitSums.H1.D1220.B3PCFNodeD
import DigitSums.H1.D1220.B3SubcaseB

/-!
# D1220 / (b3): Q13198, closing `Node_PCFejer` and `Node_TerminalR0`
-/

namespace D1220.B3

/-- **Node_PCFejer** (Paper 1 Step 2), unconditionally. -/
theorem node_pcfejer (b r C0 : ℕ) : Node_PCFejer b r C0 :=
  node_pcfejer_of_jump b r C0 (node_pcjump b r C0)

/-- `Node_TerminalR0`, unconditionally. -/
theorem node_terminalR0 (b r C0 : ℕ) : Node_TerminalR0 b r C0 :=
  node_terminalR0_of_fejer b r C0 (node_pcfejer b r C0)


end D1220.B3
