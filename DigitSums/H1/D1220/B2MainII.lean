import DigitSums.H1.D1220.B2Main
import DigitSums.H1.D1220.B2IIAssembly
import DigitSums.H1.D1220.B2IITail
import DigitSums.H1.D1220.B2IITermSplit
import DigitSums.H1.D1220.B2IIEndpoint

/-!
# D1220.B2 — Paper 1 v4.3 Theorem 1.1(b2) (`thm:level-signed`) with N_II split

`SpecB1B5.SpecB2_wf` and `SpecB1B5.SpecB2_unfactored` (`f ∈ {μ, λ}`) from
* Theorem 1.1(b3) (`SpecB1B5.SpecB3_typeI`, separate row),
* `prop:struct-decomp` as used at l.2035–2037 (`D1220.B3.Node_StructDecomp`, unsigned, shared
  with the (b3) row),
* the Type II pieces `TypeIIPieces s` (`B2IINodes`) for `s ∈ {μ, λ}`.
-/

namespace D1220.B2

open SpecB1B5

/-- **Main theorem (REDUCED).** Theorem 1.1(b2) of Paper 1 v4.3, both displays, for
`f ∈ {μ, λ}`. -/
theorem thm_level_signed_of_b3_pieces
    (hB3 : ∀ b r d C0 : ℕ, ∀ ε A : ℝ, SpecB3_typeI b r d C0 ε A)
    (hSD : ∀ b r d : ℕ, D1220.B3.Node_StructDecomp b r d)
    (hμ : TypeIIPieces .mu) (hlam : TypeIIPieces .liou) :
    (∀ b r d C0 : ℕ, ∀ ε A : ℝ, SpecB2_wf b r d C0 ε A) ∧
    (∀ b r d : ℕ, ∀ ε A : ℝ, SpecB2_unfactored b r d ε A) :=
  thm_level_signed_of_b3_typeII hB3 (signedTypeII_of_pieces .mu hμ hSD)
    (signedTypeII_of_pieces .liou hlam hSD)

/-- **Main theorem (REDUCED, tail proved).** Theorem 1.1(b2) of Paper 1 v4.3, both displays, for
`f ∈ {μ, λ}`, from (b3), `prop:struct-decomp` and the three open Type II pieces
(`Node_SignedHighII`, `Node_IICellTriv`, `Node_IITerminal`); the low tail of `ν^♭_II` is
`node_IITailF` (proved from the Type I node, which comes from (b3)). -/
theorem thm_level_signed_of_b3_HCT
    (hB3 : ∀ b r d C0 : ℕ, ∀ ε A : ℝ, SpecB3_typeI b r d C0 ε A)
    (hSD : ∀ b r d : ℕ, D1220.B3.Node_StructDecomp b r d)
    (hμ : TypeIIPiecesHCT .mu) (hlam : TypeIIPiecesHCT .liou) :
    (∀ b r d C0 : ℕ, ∀ ε A : ℝ, SpecB2_wf b r d C0 ε A) ∧
    (∀ b r d : ℕ, ∀ ε A : ℝ, SpecB2_unfactored b r d ε A) :=
  thm_level_signed_of_b3_typeII hB3
    (signedTypeII_of_HCT .mu hμ
      (node_IITailF .mu (signedTypeI_of_conv (typeIConvLevel_of_b3 hB3) .mu)) hSD)
    (signedTypeII_of_HCT .liou hlam
      (node_IITailF .liou (signedTypeI_of_conv (typeIConvLevel_of_b3 hB3) .liou)) hSD)

/-- The open Type II nodes after the tail is proved and `Node_IITerminal` is split
(`B2IITermSplit`). -/
structure TypeIIOpen (s : SW) : Prop where
  high : Node_SignedHighII s
  cell : Node_IICellTriv s
  endpt : Node_IITermEndpoint s
  percyl : Node_IIPerCyl s

theorem TypeIIOpen.toHCT {s : SW} (h : TypeIIOpen s) : TypeIIPiecesHCT s :=
  ⟨h.high, h.cell, node_IITerminal_of_parts s h.endpt h.percyl⟩

/-- **Main theorem (REDUCED, current form).** Theorem 1.1(b2) of Paper 1 v4.3, both displays,
for `f ∈ {μ, λ}`, from (b3), `prop:struct-decomp` and, for `ν ∈ {μ, λ}`, the four open nodes
`Node_SignedHighII`, `Node_IICellTriv`, `Node_IITermEndpoint`, `Node_IIPerCyl`. -/
theorem thm_level_signed_of_b3_open
    (hB3 : ∀ b r d C0 : ℕ, ∀ ε A : ℝ, SpecB3_typeI b r d C0 ε A)
    (hSD : ∀ b r d : ℕ, D1220.B3.Node_StructDecomp b r d)
    (hμ : TypeIIOpen .mu) (hlam : TypeIIOpen .liou) :
    (∀ b r d C0 : ℕ, ∀ ε A : ℝ, SpecB2_wf b r d C0 ε A) ∧
    (∀ b r d : ℕ, ∀ ε A : ℝ, SpecB2_unfactored b r d ε A) :=
  thm_level_signed_of_b3_HCT hB3 hSD hμ.toHCT hlam.toHCT

/-- The open Type II nodes after the tail and the endpoint cylinders are proved. -/
structure TypeIIOpen3 (s : SW) : Prop where
  high : Node_SignedHighII s
  cell : Node_IICellTriv s
  percyl : Node_IIPerCyl s

theorem TypeIIOpen3.toOpen {s : SW} (h : TypeIIOpen3 s) : TypeIIOpen s :=
  ⟨h.high, h.cell, node_IITermEndpoint_of_cell s h.cell, h.percyl⟩

/-- **Main theorem (REDUCED, current form).** Theorem 1.1(b2) of Paper 1 v4.3, both displays,
for `f ∈ {μ, λ}`, from (b3), `prop:struct-decomp` and, for `ν ∈ {μ, λ}`, the three open nodes
`Node_SignedHighII`, `Node_IICellTriv` (Shiu), `Node_IIPerCyl`. -/
theorem thm_level_signed_of_b3_open3
    (hB3 : ∀ b r d C0 : ℕ, ∀ ε A : ℝ, SpecB3_typeI b r d C0 ε A)
    (hSD : ∀ b r d : ℕ, D1220.B3.Node_StructDecomp b r d)
    (hμ : TypeIIOpen3 .mu) (hlam : TypeIIOpen3 .liou) :
    (∀ b r d C0 : ℕ, ∀ ε A : ℝ, SpecB2_wf b r d C0 ε A) ∧
    (∀ b r d : ℕ, ∀ ε A : ℝ, SpecB2_unfactored b r d ε A) :=
  thm_level_signed_of_b3_open hB3 hSD hμ.toOpen hlam.toOpen

end D1220.B2
