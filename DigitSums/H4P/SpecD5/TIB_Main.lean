import DigitSums.H4P.SpecD5.TIB_Assembly
import DigitSums.H4P.SpecD5.TIB_SingleM
import DigitSums.H4P.SpecD5.WinAC_Main

/-!
# H4P.SpecD5.TIB_Main — status of `cor:typeI-bilinear` (Paper 4 v8, l.212–226, App. L l.1586–1606)

PROVED (no sorry, no new axioms):
* `TIB.gallagher` — local `L²` (Gallagher) step, discrete form, constant `4` (paper: `π²/9`).
* `TIB.parseval_period`, `TIB.kernel_lb`, `TIB.reindex`.
* `TIB.Am_gallagher`, `TIB.interior_window` — the Gallagher step specialised to `A_m^w`, and the
  identification of interior windows with the short Type I sums of `Q_m(y) = P(my)`.
* `TIB.main_of_singleM` — Cauchy–Schwarz over `m` + summation (l.1587–1590, l.1605).
* `TIB.particular_of_main` — the "in particular" clause (l.1606).
* `typeI_bilinear_holds_of_nodes` below.

OPEN NODES (named `Prop`s in `TIB_Nodes.lean`, NOT proved):
* `SingleMNode b γ a₂ a₁ a₀` — `eq:appJ-single-m` (l.1590) for both weights. Remaining work:
  interior/boundary split of `∑_x`, `thm:short-typeI` at scale `X/m` (available as
  `WinAC.short_typeI_holds`), the `log n = log x + O(H/x)` split for the log weight, and the
  choice of `X₁(b,γ,P)`.
* `DivisorNode` — `∑_{M≤m<2M} τ_k(m)² ≪_k M (log 2M + 1)^{k²-1}`.
-/

namespace H4P.SpecD5.TIB

open H4P.SpecD5

/-- `cor:typeI-bilinear`, conditional on the two named nodes. -/
theorem typeI_bilinear_holds_of_nodes
    (hS : ∀ (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ), 2 ≤ b → NonRes b γ → 1 ≤ a₂ →
      SingleMNode b γ a₂ a₁ a₀)
    (hD : DivisorNode) : Spec_cor_typeI_bilinear :=
  typeI_bilinear_of_nodes hS hD

end H4P.SpecD5.TIB

#print axioms H4P.SpecD5.TIB.typeI_bilinear_holds_of_nodes
#print axioms H4P.SpecD5.TIB.gallagher
#print axioms H4P.SpecD5.TIB.Am_gallagher
#print axioms H4P.SpecD5.TIB.interior_window
#print axioms H4P.SpecD5.TIB.particular_of_main
