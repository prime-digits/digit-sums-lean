import Mathlib
import DigitSums.D8Assembly
import DigitSums.D8CorZ
import DigitSums.D8Windows
import DigitSums.D8RowB2
import DigitSums.D8TheoremRpoly13
import DigitSums.D8RowB2o
import DigitSums.D8RowMidband10
import DigitSums.D8RowResidual10

/-!
# D8 Theorem 6.31 (`pvcc-thm:conjC-all-n`), wired with Rows 1, 3, 4, and 5

Connects the proved Rows 1, 3, 4, and 5 into the end-to-end statement of D8 Theorem 6.31(b)
(`pvcc-thm:conjC-all-n`):

* Row 1 (`D8TheoremRpoly13.thmRpoly_of_published`): `ThmRpoly κ` from published inputs
  `P1`, `P5`, `P6`, `FL`, `P7`, `NoRealZeroSmallConductor`, `LandauPageComplex`.
* Row 3 (`D8RowB2o.thmBsup`): `D8RowB2.ThmBsup 1` unconditionally.
* Row 4 (`D8RowMidband10.midBand_one`): `D8Coverage.MidBand (C_IV + 1) 1` unconditionally
  (discharging Remark half-goal-bound / `FloGoal 1`).
* Row 5 (`D8RowResidual10.residual_of_vinogradov`): `D8Coverage.Residual κ (C_IV + 1) 1`
  from `PublishedInputs.VinogradovDavenport`.
* Minor-arc zero-frequency bound (`D8CorZ.corZ_of_Vinogradov`): from `VinogradovDavenport`.

Remaining hypotheses of `theorem631_wired` and `exists631_wired`:
* Published inputs: `PublishedInputs.VinogradovDavenport`, `DigitSums.P1`, `D1Main.P5`,
  `D8TheoremRpoly.P6`, `D8TheoremRpoly.FL`, `D8TheoremRpoly.P7`,
  `D8TheoremRpoly3.NoRealZeroSmallConductor`, `D8TheoremRpoly10.LandauPageComplex`.
* Row 2 (open until L001): `D8Windows.ThmW5 1`, `D8Windows.ThmW14 1`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8Theorem631Wired

open DigitSums.D8Coverage

/-- **Paper: D8 §6.4, Theorem `pvcc-thm:conjC-all-n` (b)**, with Rows 1, 3, 4, and 5 wired in.
The only remaining hypotheses are the published inputs plus Row 2 (`ThmW5 1`, `ThmW14 1`). -/
theorem theorem631_wired
    (hV : PublishedInputs.VinogradovDavenport)
    (h1 : DigitSums.P1) (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6)
    (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7)
    (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor)
    (hLP : D8TheoremRpoly10.LandauPageComplex)
    (hW5 : D8Windows.ThmW5 1) (hW14 : D8Windows.ThmW14 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n → ConjCBound n L := by
  obtain ⟨κ, hκ, -, hR⟩ :=
    D8TheoremRpoly13.thmRpoly_of_published h1 h5 h6 hFL h7 hNR hLP
  exact D8RowB2.conjC_every_large_n_B2 κ 1 hR
    (D8Windows.wsNearHalf_of 1 hW5 hW14)
    D8RowB2o.thmBsup
    (D8RowMidband10.midBand_one _)
    (D8RowResidual10.residual_of_vinogradov hV κ hκ 1 one_pos _ (by positivity))
    (D8CorZ.corZ_of_Vinogradov hV)

/-- "In particular": every large non-exceptional `n` is `p + m` with `p` prime, `m ≥ 1`, and
`s(p) = s(m)`, from the published inputs plus Row 2 (`ThmW5 1`, `ThmW14 1`). -/
theorem exists631_wired
    (hV : PublishedInputs.VinogradovDavenport)
    (h1 : DigitSums.P1) (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6)
    (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7)
    (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor)
    (hLP : D8TheoremRpoly10.LandauPageComplex)
    (hW5 : D8Windows.ThmW5 1) (hW14 : D8Windows.ThmW14 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n →
      ∃ p : ℕ, p.Prime ∧ p < n ∧ 1 ≤ n - p ∧ s p = s (n - p) := by
  obtain ⟨L₀, hL₀⟩ := theorem631_wired hV h1 h5 h6 hFL h7 hNR hLP hW5 hW14
  refine ⟨max L₀ 1, fun L hL n hn hne => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn.1
  exact exists_of_bound hL1 hn1 (hL₀ L (le_trans (le_max_left _ _) hL) n hn hne)

end DigitSums.D8Theorem631Wired

#print axioms DigitSums.D8Theorem631Wired.theorem631_wired
#print axioms DigitSums.D8Theorem631Wired.exists631_wired
