import DigitSums.H1.D1220.B3PerCyl

/-!
# D1220 / (b3): main reduction of `thm:typeI-level-one`

`SpecB1B5.SpecB3_typeI` (frozen spec of Paper 1 v4.3 Theorem 1.2(b3)) follows from
* `Node_StructDecomp` (prop:struct-decomp content, l.1790-1800; no Type I sum),
* `Node_SamplerTypeI` (Step 1 for the explicit sampler class, l.1830-1848),
* `Node_CellTriv` (eq:triv-cell summed over cells, elementary, l.1816-1828) -- now PROVED
  (`node_cellTriv`, `B3CellTriv.lean`),
* `Node_Terminal` (Steps 2-3, l.1858-2000).
`Node_Tail` is proved (`node_tail`), and the previous node `Node_DecompHigh` (not strictly
smaller than (b3)) is derived (`node_decompHigh_of_parts`).
-/

namespace D1220.B3

open SpecB1B5

theorem specB3_reduced (b r d C0 : ℕ) (ε A : ℝ)
    (hSD : Node_StructDecomp b r d) (hSam : Node_SamplerTypeI b r C0)
    (hCell : Node_CellTriv b r C0) (hTerm : Node_Terminal b r C0) :
    SpecB3_typeI b r d C0 ε A :=
  specB3_of_parts b r d C0 ε A (node_tail b r C0) hSD hSam hCell hTerm

/-- **Current reduction**: (b3) from the two other rows' nodes and `Node_Terminal`. -/
theorem specB3_reduced' (b r d C0 : ℕ) (ε A : ℝ)
    (hSD : Node_StructDecomp b r d) (hSam : Node_SamplerTypeI b r C0)
    (hTerm : Node_Terminal b r C0) :
    SpecB3_typeI b r d C0 ε A :=
  specB3_reduced b r d C0 ε A hSD hSam (node_cellTriv b r C0) hTerm

/-- **Current reduction** with `Node_Terminal` split into its named pieces (Steps 2-3,
l.1858-2000; `node_terminal_of_parts`, `B3TerminalAssembly.lean`). -/
theorem specB3_reduced'' (b r d C0 : ℕ) (ε A : ℝ)
    (hSD : Node_StructDecomp b r d) (hSam : Node_SamplerTypeI b r C0)
    (hEnd : Node_TermEndpoint b r C0) (hST : Node_TermSTail b r C0)
    (hPC : Node_PerCylinder b r C0) :
    SpecB3_typeI b r d C0 ε A :=
  specB3_reduced' b r d C0 ε A hSD hSam (node_terminal_of_parts b r C0 hEnd hST hPC)

/-- **Current reduction**: `Node_TermEndpoint` and `Node_TermSTail` are proved
(`B3TermParts.lean`), so (b3) follows from the two other rows' nodes and `Node_PerCylinder`
(eq:per-cylinder, l.1874-1878). -/
theorem specB3_reduced''' (b r d C0 : ℕ) (ε A : ℝ)
    (hSD : Node_StructDecomp b r d) (hSam : Node_SamplerTypeI b r C0)
    (hPC : Node_PerCylinder b r C0) :
    SpecB3_typeI b r d C0 ε A :=
  specB3_reduced'' b r d C0 ε A hSD hSam (node_termEndpoint b r C0) (node_termSTail b r C0) hPC

end D1220.B3
