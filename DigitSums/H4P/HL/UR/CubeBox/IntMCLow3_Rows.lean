import DigitSums.H4P.HL.UR.CubeBox.IntMCLow2_Rows
import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ7_Win
import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ6_F4Red

/-!
# Paper 4 rows 1.3, 1.4, 4.1 after gate D5: two open d = 2 pair nodes

`Deg2Pair` (MCPair for quadratic P) now follows from two nodes, for each `b, q ≥ 2, u > 0`:
`MixedHarmMCPQ` (the T3 harmonic bound on paths ω ≠ 0; F4 of eq. (9)) and `BlockDelMCPQwin`
(§8 block deletion on the small-gap window ¬IdGapNZ). Everything else under the rows is proved.
-/

namespace H4P.HL.UR.DC.IntMCLow3

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.IntMCLow1 H4P.HL.UR.DC.IntMCPQ

/-- The two open d = 2 pair nodes, for all bases, `q ≥ 2` and `u > 0`. -/
def Deg2PairOpen : Prop :=
  ∀ b : ℕ, ∀ hb : 2 ≤ b, ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ q : ℕ, 2 ≤ q →
    ∀ u : ℝ, 0 < u → MixedHarmMCPQ b q u ∧ BlockDelMCPQwin b hb γ 0 q u

theorem deg2Pair_of_open (h : Deg2PairOpen) : Deg2Pair := fun b hb γ hγ q hq u hu =>
  mcPairQ_of_win b hb γ hγ q u hu (eq9MCPQ_of_harm b hb q u hu (h b hb γ hγ q hq u hu).1)
    (h b hb γ hγ q hq u hu).2

/-- **`thm:ur-uniform`** (frozen spec) from the two open d = 2 pair nodes. -/
theorem ur_uniform_of_deg2PairOpen (h : Deg2PairOpen) : type_of% @H4P.SpecHL.ur_uniform :=
  IntMCLow2.ur_uniform_of_deg2Pair (deg2Pair_of_open h)

/-- **`cor:prime-tuples`** (frozen spec) from the two open d = 2 pair nodes and [KKL26]. -/
theorem prime_tuples_of_deg2PairOpen_and_KKL26 (h : Deg2PairOpen)
    (hKKL : H4P.HL.UR.KKL26_PolyPET) : type_of% @H4P.SpecHL.prime_tuples :=
  IntMCLow2.prime_tuples_of_deg2Pair_and_KKL26 (deg2Pair_of_open h) hKKL

/-- **`lem:dual-insert`** from the two open d = 2 pair nodes. -/
theorem dual_insert_of_deg2PairOpen (h : Deg2PairOpen) : DualBoxInput :=
  IntMCLow2.dual_insert_of_deg2Pair (deg2Pair_of_open h)

end H4P.HL.UR.DC.IntMCLow3

#print axioms H4P.HL.UR.DC.IntMCLow3.deg2Pair_of_open
#print axioms H4P.HL.UR.DC.IntMCLow3.ur_uniform_of_deg2PairOpen
#print axioms H4P.HL.UR.DC.IntMCLow3.prime_tuples_of_deg2PairOpen_and_KKL26
#print axioms H4P.HL.UR.DC.IntMCLow3.dual_insert_of_deg2PairOpen
