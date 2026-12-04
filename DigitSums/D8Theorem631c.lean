import Mathlib
import DigitSums.D8Theorem631Wired
import DigitSums.D8Windows8

/-!
# D8 Theorem 6.31 (`pvcc-thm:conjC-all-n`) end-to-end from published inputs only (L008)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
Section 6.4, Theorem `pvcc-thm:conjC-all-n` (b) and "in particular".

Composes all five proved rows plus `CorZ` into the end-to-end statement of D8 Theorem 6.31(b)
and its existence corollary, with **zero open own-series hypotheses**:

* Row 1 (`D8TheoremRpoly13.thmRpoly_of_published`): from published inputs
  `P1`, `P5`, `P6`, `FL`, `P7`, `NoRealZeroSmallConductor`, `LandauPageComplex`.
* Row 2 (`D8Windows8.thmW5 1`, `D8Windows8.thmW14 1`, via `D8Windows.wsNearHalf_of 1`):
  proved unconditionally in `D8Windows7.lean` and `D8Windows8.lean`.
* Row 3 (`D8RowB2o.thmBsup`): proved unconditionally.
* Row 4 (`D8RowMidband10.midBand_one`): proved unconditionally.
* Row 5 (`D8RowResidual10.residual_of_vinogradov`): from `PublishedInputs.VinogradovDavenport`.
* Minor-arc zero-frequency bound (`D8CorZ.corZ_of_Vinogradov`): from `VinogradovDavenport`.

All remaining hypotheses are published inputs from the literature.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8Theorem631c

open DigitSums.D8Coverage

/-- **Paper: D8 §6.4, Theorem `pvcc-thm:conjC-all-n` (b)**, end-to-end from published inputs only.
Zero open own-series hypotheses remain. -/
theorem theorem631c
    (hV : PublishedInputs.VinogradovDavenport)
    (h1 : DigitSums.P1) (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6)
    (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7)
    (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor)
    (hLP : D8TheoremRpoly10.LandauPageComplex) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n → ConjCBound n L :=
  D8Theorem631Wired.theorem631_wired hV h1 h5 h6 hFL h7 hNR hLP
    (D8Windows8.thmW5 1) (D8Windows8.thmW14 1)

/-- **"In particular" (`pvcc-thm:conjC-all-n`)**: every sufficiently large non-exceptional `n`
is `p + m` with `p` prime, `m ≥ 1`, and `s(p) = s(m)`, from published inputs only. -/
theorem exists631c
    (hV : PublishedInputs.VinogradovDavenport)
    (h1 : DigitSums.P1) (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6)
    (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7)
    (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor)
    (hLP : D8TheoremRpoly10.LandauPageComplex) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n →
      ∃ p : ℕ, p.Prime ∧ p < n ∧ 1 ≤ n - p ∧ s p = s (n - p) :=
  D8Theorem631Wired.exists631_wired hV h1 h5 h6 hFL h7 hNR hLP
    (D8Windows8.thmW5 1) (D8Windows8.thmW14 1)

end DigitSums.D8Theorem631c

#print axioms DigitSums.D8Theorem631c.theorem631c
#print axioms DigitSums.D8Theorem631c.exists631c
