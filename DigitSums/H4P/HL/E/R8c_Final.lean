import DigitSums.H4P.HL.E.R8c_Sieve4
import DigitSums.H4P.HL.E.R8c_GY
import DigitSums.H4P.HL.E.R8b_Node

/-!
# Seat r8c: `MajorantM4` and node R8, with no open step

Paper: `H4-final-v7.3.tex`, `lem:majorant-m4` (statement l.294–314, proof l.316–330) and its use
at l.384.

The three open steps of the seat-r8 chain (`R8b_Chain.lean`, `R8b_Node.lean`) are now proved:
* `SieveReductionAll` (R8.4, l.317–323): `R8c_Sieve4.sieveReductionAll_of`, under the paper's own
  hypothesis `κ ≤ (32 L_max)⁻¹` (l.296);
* `GYMainTerm` (R8.6, l.325–329): `R8c_GY.gyMainTerm`;
* `GYUpperLocal` (R8.6u, l.384): `R8c_GY.gyUpperLocal`.
No Input (published result) is used by any of them.

The statement `MajorantM4` and the signatures of the seat-r8 assembly lemmas are unchanged; the
final theorems below add only the hypothesis `κ ≤ (32 L_max)⁻¹` (`L_max = d + 2` for the node),
which the paper states at l.296 and which `r8Node_inhouse` did not carry.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R8

namespace H4P.HL.E.R8c

/-- **`MajorantM4` (lem:majorant-m4), PROVED** with no Input: `d ≥ 1`, `η, κ > 0`,
`κ ≤ (32 L_max)⁻¹` (l.296), `C ≥ 0`, admissible `χ`, `w → ∞`, `W ≤ log X`,
`w ≤ (log log X)/2`. -/
theorem majorantM4 {d : ℕ} (hd : 1 ≤ d) {η Lmax Cc κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hκL : κ ≤ (32 * Lmax)⁻¹) (hCc : 0 ≤ Cc) {χ : ℝ → ℝ} (hχ : ChiAdm χ) {w : ℝ → ℕ}
    (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hwll : ∀ᶠ X : ℝ in atTop, (w X : ℝ) ≤ Real.log (Real.log X) / 2) :
    MajorantM4 d η Lmax Cc κ χ w :=
  R8b.majorantM4_of_inhouse hd hη hκ hCc hχ hw hWlog hwll
    (sieveReductionAll_of hd hη hκ hκL hCc hχ hw hWlog) gyMainTerm

/-- **Node R8, PROVED** with no Input: the hypotheses of `R8b.r8Node_inhouse` together with the
paper's `κ ≤ (32 L_max)⁻¹` at `L_max = d + 2` (l.296). -/
theorem r8Node {K : KappaData} {κ' : ℝ} (hκ' : K.Admissible κ') {d k : ℕ}
    (hd2 : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) {η κ Cc : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hκL : κ ≤ (32 * ((d : ℝ) + 2))⁻¹) (hCc : 2 ≤ Cc) (hCd : (d : ℝ) ≤ Cc / κ)
    (hCB : K.Bpel + 1 ≤ Cc / κ) {χ : ℝ → ℝ} (hχ : ChiAdm χ) {w : ℝ → ℕ}
    (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hwll : ∀ᶠ X : ℝ in atTop, (w X : ℝ) ≤ Real.log (Real.log X) / 2) :
    R8b.R8Node K κ' d k η κ χ (R8b.CdomR8 χ κ η) w := by
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have hκ1 : κ ≤ 1 := hκL.trans (inv_le_one_of_one_le₀ (by linarith))
  exact R8b.r8Node_inhouse hκ' hd2 hk hkd hη hκ hκ1 hCc hCd hCB hχ hw hWlog hwll
    (sieveReductionAll_of (by omega) hη hκ hκL (by linarith) hχ hw hWlog) gyUpperLocal

end H4P.HL.E.R8c
