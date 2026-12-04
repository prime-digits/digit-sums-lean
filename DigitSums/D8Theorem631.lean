import Mathlib
import DigitSums.D8TheoremRpoly2
import DigitSums.D8Windows
import DigitSums.D8RowB2
import DigitSums.D8RowMidband
import DigitSums.D8RowResidual
import DigitSums.D8CorZ
import DigitSums.PublishedInputs

/-!
# D8 Theorem 6.31 (`pvcc-thm:conjC-all-n`), end to end from the open hypotheses

Composes the registered reductions.  Nothing is proved here beyond wiring and the parameter
check (`κ > 0` from Row 1; `C₄ = 1 > 0`; `C_IV = 3 · 2^90 ≥ 0`, `C₀ = C_IV + 1`).

Hypotheses of `theorem631` (all of them):

Published inputs
* `PublishedInputs.VinogradovDavenport` — Vinogradov's estimate in Davenport's form (feeds
  Corollary Z and Row 5).
* `DigitSums.P1` — few-runs / Fourier input (`FewRunsTransfer.lean`).
* `D1Main.P5` — `ψ(x) ≤ 1.04 x`.
* `D8TheoremRpoly.P6` — MTW Proposition 4.6.
* `D8TheoremRpoly.FL` — Iwaniec–Kowalski Lemma 6.3.
* `D8TheoremRpoly.P7` — Mertens-type bound.

Open gaps (named statements of paper arguments not formalized)
* `D8TheoremRpoly2.SmallFreqStep2` — small-frequency step of Theorem Rpoly (Row 1).
* `D8Windows.ThmW5 1`, `D8Windows.ThmW14 1` — Theorems W5, W14 (Row 2).
* `D8RowB2.ThmBsup 1` — first conclusion of Theorem B at `A = 1` (Row 3).
* `HalfGoalBound (3·2^90+1) 1` — the half-goal bound (Row 4).
* `PropHbot κ` for every `κ > 0` (Row 5), `PeelTransfer κ 1` for every `κ > 0` (Row 5).
  (κ comes from Row 1 existentially, so these are universally quantified over `κ > 0`;
  the proof uses them only at that κ.)

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8Theorem631

open DigitSums.D8Coverage

/-- **Paper: D8 §6.4, Theorem `pvcc-thm:conjC-all-n` (b)** (label `pvcc-thm:conjC-all-n`).
For all large `L`, every non-exceptional `n ∈ [2^{L-1}, 2^L)` has
`Σ_{p<n, s(p)=s(n-p)} log p ≥ 0.05 n/√L`, from exactly the open hypotheses listed in the file
header (published inputs plus the named gaps).  Covered: the assembly of Rows 1–5 and CorZ. -/
theorem theorem631
    (hV : PublishedInputs.VinogradovDavenport)
    (h1 : DigitSums.P1) (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6)
    (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7)
    (hS : D8TheoremRpoly2.SmallFreqStep2)
    (hW5 : D8Windows.ThmW5 1) (hW14 : D8Windows.ThmW14 1)
    (hB : D8RowB2.ThmBsup 1)
    (hHalf : D8RowMidband.HalfGoalBound (3 * 2 ^ 90 + 1) 1)
    (hHbot : ∀ κ : ℝ, 0 < κ → D8RowResidual.PropHbot κ)
    (hPeel : ∀ κ : ℝ, 0 < κ → D8RowResidual.PeelTransfer κ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n → ConjCBound n L := by
  obtain ⟨κ, hκ, -, hR⟩ := D8TheoremRpoly2.thmRpoly_of_published_small h1 h5 h6 hFL h7 hS
  exact D8RowB2.conjC_every_large_n_B2 κ 1 hR (D8Windows.wsNearHalf_of 1 hW5 hW14) hB
    (D8RowMidband.midBand_of_halfGoal _ _ hHalf)
    (D8RowResidual.residual_CIV hκ (by positivity) one_pos hV (hHbot κ hκ) (hPeel κ hκ))
    (D8CorZ.corZ_of_Vinogradov hV)

/-- **Paper: D8 §6.4, Theorem `pvcc-thm:conjC-all-n` (a)** (coverage): for `κ` and `C₄` arbitrary
and `C_IV = 3·2^90`, every large `L` and every `n` falls in one of Rows 1–5 (Row 3 with
`T₂ = T2B2`).  No hypotheses. -/
theorem coverage631 (κ C₄ : ℝ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ,
      Row1 κ n L ∨ Row2 n L ∨ Row3 D8RowB2.T2B2 n L ∨ Row4 (3 * 2 ^ 90 + 1) C₄ n L ∨
        Row5 κ (3 * 2 ^ 90 + 1) C₄ n L := by
  refine coverage κ (3 * 2 ^ 90) C₄ D8RowB2.T2B2 ⟨3, fun L hL => ?_⟩
  apply D8RowB2.T2B2_le
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have : (3 : ℝ) ≤ L := by exact_mod_cast hL
  linarith

/-- "In particular": under the hypotheses of `theorem631`, for all large `L`, every non-exceptional
`n ∈ [2^{L-1}, 2^L)` is `p + m` with `p` prime, `p < n`, `m = n - p ≥ 1` and `s(p) = s(m)`
(`D8Coverage.exists_of_bound`). -/
theorem exists631
    (hV : PublishedInputs.VinogradovDavenport)
    (h1 : DigitSums.P1) (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6)
    (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7)
    (hS : D8TheoremRpoly2.SmallFreqStep2)
    (hW5 : D8Windows.ThmW5 1) (hW14 : D8Windows.ThmW14 1)
    (hB : D8RowB2.ThmBsup 1)
    (hHalf : D8RowMidband.HalfGoalBound (3 * 2 ^ 90 + 1) 1)
    (hHbot : ∀ κ : ℝ, 0 < κ → D8RowResidual.PropHbot κ)
    (hPeel : ∀ κ : ℝ, 0 < κ → D8RowResidual.PeelTransfer κ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n →
      ∃ p : ℕ, p.Prime ∧ p < n ∧ 1 ≤ n - p ∧ s p = s (n - p) := by
  obtain ⟨L₀, hL₀⟩ := theorem631 hV h1 h5 h6 hFL h7 hS hW5 hW14 hB hHalf hHbot hPeel
  refine ⟨max L₀ 1, fun L hL n hn hne => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hn1 : 1 ≤ n := by
    have : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
    exact le_trans this hn.1
  exact exists_of_bound hL1 hn1 (hL₀ L (le_trans (le_max_left _ _) hL) n hn hne)

#print axioms theorem631
#print axioms coverage631
#print axioms exists631

end DigitSums.D8Theorem631
