import Mathlib
import DigitSums.D8Theorem631
import DigitSums.D8RowB2b
import DigitSums.D8RowB2d
import DigitSums.D8RowResidual4

/-!
# D8 Theorem 6.31 (`pvcc-thm:conjC-all-n`), restated with the D8-RES2/RES3 reductions

`theorem631b` is `D8Theorem631.theorem631` with the hypotheses of Rows 3, 4 and 5 replaced by
the open gaps that remain after the newer reductions:

* Row 3: `D8RowB2b.thmBsup_of` — `ThmBsup 1` from `D8RowB2b.InputV`, `D8RowB2b.RBwith 1 (11/4)`,
  `D8RowB2b.RemCompat`; `RBwith 1 (11/4)` is proved (`D8RowB2c.rbwith`), so only `InputV` and
  `RemCompat` remain (`D8RowB2c.thmBsup_of_VC`). `RemCompat` follows from Lemma `pv-lem:wg115-WF`
  (`D8RowB2d.remCompat_of_WF`); `theorem631b_WF` takes `LemmaWF` instead.
* Row 4: `D8RowResidual4.midBand_of_flo` — `MidBand` from `D8RowMidband2.FloGoal 1` alone (the
  Taylor step, `D8RowMidband4.TaylorSplitAny (5·10^5)`, is proved: `taylorSplitAny_all`).
* Row 5: `D8RowResidual4.residual_of_hbot` — `Residual κ (C_IV+1) 1` from `VinogradovDavenport` and
  `PropHbot κ` on the printed range `κ ∈ (0, 1/4]` only (`PeelTransfer` is proved:
  `D8RowResidual2.peelTransfer_of_taylor` with `D8RowResidual4.taylorSplit_all`).

Hypotheses of `theorem631b` (all of them):

Published inputs: `PublishedInputs.VinogradovDavenport`, `DigitSums.P1`, `D1Main.P5`,
`D8TheoremRpoly.P6`, `D8TheoremRpoly.FL`, `D8TheoremRpoly.P7` (unchanged from `theorem631`).

Open gaps: `D8TheoremRpoly2.SmallFreqStep2` (Row 1); `D8Windows.ThmW5 1`, `D8Windows.ThmW14 1`
(Row 2); `D8RowB2b.InputV`, `D8RowB2b.RemCompat` (Row 3);
`D8RowMidband2.FloGoal 1` (Row 4); `PropHbot κ` for `κ ∈ (0, 1/4]` (Row 5).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8Theorem631b

open DigitSums.D8Coverage

/-- **Paper: D8 §6.4, Theorem `pvcc-thm:conjC-all-n` (b)** (label `pvcc-thm:conjC-all-n`),
from exactly the open hypotheses listed in the file header. -/
theorem theorem631b
    (hV : PublishedInputs.VinogradovDavenport)
    (h1 : DigitSums.P1) (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6)
    (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7)
    (hS : D8TheoremRpoly2.SmallFreqStep2)
    (hW5 : D8Windows.ThmW5 1) (hW14 : D8Windows.ThmW14 1)
    (hIV : D8RowB2b.InputV) (hRC : D8RowB2b.RemCompat)
    (hFlo : D8RowMidband2.FloGoal 1)
    (hHbot : ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → D8RowResidual.PropHbot κ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n → ConjCBound n L := by
  obtain ⟨κ, hκ, -, hR⟩ := D8TheoremRpoly2.thmRpoly_of_published_small h1 h5 h6 hFL h7 hS
  exact D8RowB2.conjC_every_large_n_B2 κ 1 hR (D8Windows.wsNearHalf_of 1 hW5 hW14)
    (D8RowB2b.thmBsup_of hIV D8RowB2c.rbwith hRC)
    (D8RowResidual4.midBand_of_flo _ _ hFlo)
    (D8RowResidual4.residual_of_hbot hV hHbot κ hκ 1 one_pos _ (by positivity))
    (D8CorZ.corZ_of_Vinogradov hV)

/-- "In particular": every large non-exceptional `n` is `p + m`, `p` prime, `m ≥ 1`,
`s(p) = s(m)`, under the hypotheses of `theorem631b`. -/
theorem exists631b
    (hV : PublishedInputs.VinogradovDavenport)
    (h1 : DigitSums.P1) (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6)
    (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7)
    (hS : D8TheoremRpoly2.SmallFreqStep2)
    (hW5 : D8Windows.ThmW5 1) (hW14 : D8Windows.ThmW14 1)
    (hIV : D8RowB2b.InputV) (hRC : D8RowB2b.RemCompat)
    (hFlo : D8RowMidband2.FloGoal 1)
    (hHbot : ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → D8RowResidual.PropHbot κ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n →
      ∃ p : ℕ, p.Prime ∧ p < n ∧ 1 ≤ n - p ∧ s p = s (n - p) := by
  obtain ⟨L₀, hL₀⟩ := theorem631b hV h1 h5 h6 hFL h7 hS hW5 hW14 hIV hRC hFlo hHbot
  refine ⟨max L₀ 1, fun L hL n hn hne => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn.1
  exact exists_of_bound hL1 hn1 (hL₀ L (le_trans (le_max_left _ _) hL) n hn hne)

/-- `theorem631b` with Lemma `pv-lem:wg115-WF` (`D8RowB2d.LemmaWF`, the paper's lemma) in place of
Remark `pviv-rem:compat` (`RemCompat`). -/
theorem theorem631b_WF
    (hV : PublishedInputs.VinogradovDavenport)
    (h1 : DigitSums.P1) (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6)
    (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7)
    (hS : D8TheoremRpoly2.SmallFreqStep2)
    (hW5 : D8Windows.ThmW5 1) (hW14 : D8Windows.ThmW14 1)
    (hIV : D8RowB2b.InputV) (hWF : D8RowB2d.LemmaWF)
    (hFlo : D8RowMidband2.FloGoal 1)
    (hHbot : ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → D8RowResidual.PropHbot κ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n → ConjCBound n L :=
  theorem631b hV h1 h5 h6 hFL h7 hS hW5 hW14 hIV (D8RowB2d.remCompat_of_WF hWF) hFlo hHbot

end DigitSums.D8Theorem631b

#print axioms DigitSums.D8Theorem631b.theorem631b
#print axioms DigitSums.D8Theorem631b.exists631b
#print axioms DigitSums.D8Theorem631b.theorem631b_WF
#print axioms DigitSums.D8RowB2c.rbwith
