import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ8_Harm
import DigitSums.H4P.HL.UR.CubeBox.IntMCLow3_Rows

/-!
# Paper 4 rows 1.3, 1.4, 4.1 after IntMCPQ8: ONE open d = 2 pair node

`MixedHarmMCPQ` is now proved (`mixedHarmMCPQ_holds`, IntMCPQ8_Harm), so `Deg2PairOpen`
(IntMCLow3_Rows) reduces to its second conjunct `BlockDelMCPQwin` alone.
-/

namespace H4P.HL.UR.DC.IntMCLow3

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.IntMCLow1 H4P.HL.UR.DC.IntMCPQ

/-- The remaining open d = 2 pair node (§8 block deletion on the small-gap window). -/
def Deg2PairWinOpen : Prop :=
  ∀ b : ℕ, ∀ hb : 2 ≤ b, ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ q : ℕ, 2 ≤ q →
    ∀ u : ℝ, 0 < u → BlockDelMCPQwin b hb γ 0 q u

/-- **PROVED**: `Deg2PairOpen` from the block-deletion node alone. -/
theorem deg2PairOpen_of_win (h : Deg2PairWinOpen) : Deg2PairOpen :=
  fun b hb γ hγ q hq u hu => ⟨mixedHarmMCPQ_holds b hb q u hu, h b hb γ hγ q hq u hu⟩

theorem deg2Pair_of_win (h : Deg2PairWinOpen) : Deg2Pair :=
  deg2Pair_of_open (deg2PairOpen_of_win h)

/-- **`thm:ur-uniform`** (frozen spec) from the one open d = 2 pair node. -/
theorem ur_uniform_of_deg2PairWinOpen (h : Deg2PairWinOpen) : type_of% @H4P.SpecHL.ur_uniform :=
  ur_uniform_of_deg2PairOpen (deg2PairOpen_of_win h)

/-- **`cor:prime-tuples`** (frozen spec) from the one open d = 2 pair node and [KKL26]. -/
theorem prime_tuples_of_deg2PairWinOpen_and_KKL26 (h : Deg2PairWinOpen)
    (hKKL : H4P.HL.UR.KKL26_PolyPET) : type_of% @H4P.SpecHL.prime_tuples :=
  prime_tuples_of_deg2PairOpen_and_KKL26 (deg2PairOpen_of_win h) hKKL

/-- **`lem:dual-insert`** from the one open d = 2 pair node. -/
theorem dual_insert_of_deg2PairWinOpen (h : Deg2PairWinOpen) : DualBoxInput :=
  dual_insert_of_deg2PairOpen (deg2PairOpen_of_win h)

end H4P.HL.UR.DC.IntMCLow3

#print axioms H4P.HL.UR.DC.IntMCLow3.deg2PairOpen_of_win
#print axioms H4P.HL.UR.DC.IntMCLow3.deg2Pair_of_win
#print axioms H4P.HL.UR.DC.IntMCLow3.ur_uniform_of_deg2PairWinOpen
#print axioms H4P.HL.UR.DC.IntMCLow3.prime_tuples_of_deg2PairWinOpen_and_KKL26
#print axioms H4P.HL.UR.DC.IntMCLow3.dual_insert_of_deg2PairWinOpen
