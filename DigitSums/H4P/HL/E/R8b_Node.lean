import DigitSums.H4P.HL.E.R8b_Chain
import DigitSums.H4P.HL.E.R8b_Route
import DigitSums.H4P.HL.E.R8b_Exc

/-!
# Node R8 (Duet E, seat r8): the node statement, assembled

Paper: `H4-final-v7.3.tex`, `lem:majorant-m4` (statement l.294–314, proof l.316–330) and its
uses at l.380–391 (R15's second moment; "the same proof therefore bounds this average by
`≪ e^{c_d S(y)}` for every `y ≠ 0`", l.384) and l.407 (the boundary strip).

What R15 (`D/R15_Contradiction.lean`, `NodeHyps`) takes from node R8 is `SecondMoment` and
the boundary strip at `B ≤ ⌊B_Pel⌋₊` (E's `BoundaryStripLe`; Duet D's `BoundaryStrip` for every
`B` is not what the paper proves, see `E/R8_Strip.lean`); E's R9 seat takes `R8Dom` (and
`MajorantM4`, see `majorantM4_of_inhouse` in `R8b_Chain`).

* `r8Node_of_majorantExc` : `MajorantExc → SecondMoment ∧ BoundaryStripLe ∧ R8Dom`, every other
  hypothesis proved (`GBParams`, `SystemTZ`, `Strip2TZ`, `StripParams`, `ZeroShift`, `MeanSqExp`).
* `r8Node_inhouse` : the same from the paper's own OPEN steps `SieveReductionAll` (R8.4) and
  `GYUpperLocal` (R8.6u), through `majorantExc_of_inhouse` (local factors proved).

No Input is assumed anywhere in this node: `SelbergUpperSieve` and `GYMainTerm` are not used by
these two theorems (the `GYMainTerm` Input request is WITHDRAWN; it survives only as the
statement of the paper's own open step R8.6 used for `MajorantM4`).
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R8

namespace H4P.HL.E.R8b

/-- The R8 node statement, as R15 and E's R9 consume it. `κ'` is R14's level (strip),
`κ` the sieve level, `C` the domination constant. -/
structure R8Node (K : KappaData) (κ' : ℝ) (d k : ℕ) (η κ : ℝ) (χ : ℝ → ℝ) (C : ℝ)
    (w : ℝ → ℕ) : Prop where
  second : SecondMoment d k η w
  strip : BoundaryStripLe K κ' d k η w
  dom : E.R9.R8Dom χ κ d k η C w

/-- The domination constant `4 max(B/χ(0)², 1)²` with `B = 4/(κη)`. -/
noncomputable def CdomR8 (χ : ℝ → ℝ) (κ η : ℝ) : ℝ := 4 * max (4 / (κ * η) / χ 0 ^ 2) 1 ^ 2

/-- **Node R8 from `MajorantExc`.** PROVED (compiled) as an implication: CONDITIONAL only on
`MajorantExc` (the paper's l.384 claim); all parameter, system and size facts are proved.
Hypotheses: `2 ≤ d`, `1 ≤ k ≤ d`, `η > 0`, `0 < κ ≤ 1`, `C_c ≥ 2`, `C_c/κ ≥ max(d, B_Pel + 1)`,
R14's `Admissible κ'`, `χ` admissible, `w → ∞`, `W ≤ log X`. -/
theorem r8Node_of_majorantExc {K : KappaData} {κ' : ℝ} (hκ' : K.Admissible κ') {d k : ℕ}
    (hd2 : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) {η κ Cc : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) (hCc : 2 ≤ Cc) (hCd : (d : ℝ) ≤ Cc / κ) (hCB : K.Bpel + 1 ≤ Cc / κ)
    {χ : ℝ → ℝ} (hχ : ChiAdm χ) {w : ℝ → ℕ} (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hE : MajorantExc d η ((d : ℝ) + 2) Cc κ χ w) :
    R8Node K κ' d k η κ χ (CdomR8 χ κ η) w := by
  have hd : 1 ≤ d := le_trans hk hkd
  have hB : 0 ≤ 4 / (κ * η) := by positivity
  have hP : GBParams d η κ (4 / (κ * η)) w := gbParams_of hd2 hη hκ hκ1 le_rfl hWlog
  have hS : SystemTZ d η κ Cc w := systemTZ_of hd hκ hCd hw
  refine ⟨?_, ?_, ?_⟩
  · exact secondMoment_of_exc hk hkd hη (by linarith) hB hχ hWlog hE hP hS
      (zeroShift_of hk hkd hη hWlog) (meanSqExp_of hWlog)
  · exact boundaryStripLe_of_majorantExc hk hkd hCc hB hχ hE hP
      (strip2TZ_of hκ'.pos hk hkd hκ hCB hw) (stripParams_of hκ' hk hkd hη hw hWlog)
  · exact r8Dom_of hχ hk hkd hB hP

/-- **Node R8 from the paper's own open steps.** PROVED (compiled) as an implication:
CONDITIONAL on `SieveReductionAll` (R8.4, l.317–323) and `GYUpperLocal` (R8.6u, l.384 with
l.325–329), both the paper's own (no Input). Extra hypothesis `w ≤ (log log X)/2`. -/
theorem r8Node_inhouse {K : KappaData} {κ' : ℝ} (hκ' : K.Admissible κ') {d k : ℕ}
    (hd2 : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) {η κ Cc : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) (hCc : 2 ≤ Cc) (hCd : (d : ℝ) ≤ Cc / κ) (hCB : K.Bpel + 1 ≤ Cc / κ)
    {χ : ℝ → ℝ} (hχ : ChiAdm χ) {w : ℝ → ℕ} (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hwll : ∀ᶠ X : ℝ in atTop, (w X : ℝ) ≤ Real.log (Real.log X) / 2)
    (hSR : SieveReductionAll d η ((d : ℝ) + 2) Cc κ χ w) (hGU : GYUpperLocal) :
    R8Node K κ' d k η κ χ (CdomR8 χ κ η) w :=
  r8Node_of_majorantExc hκ' hd2 hk hkd hη hκ hκ1 hCc hCd hCB hχ hw hWlog
    (majorantExc_of_inhouse (le_trans hk hkd) hη hκ (by linarith) hχ hw hWlog hwll hSR hGU)

end H4P.HL.E.R8b
