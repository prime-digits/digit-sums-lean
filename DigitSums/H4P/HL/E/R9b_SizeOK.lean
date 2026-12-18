import DigitSums.H4P.HL.E.R9_Defs

/-!
# Node R9 (Duet E seat R9b): `SizeOK` from R15's `inst_facts`

`SizeOK κ d η w` (R9_Defs) collects the deterministic size facts used by R9's reductions:
`X' > 0`, `N_* ≤ 2^d X'`, `R = (H_*')^κ ≥ 1`, `N_* ≥ 1`, for all large `X`, uniformly in the
data of l.531 (`X^η ≤ H ≤ X^{1/d}`, admissible `(b, r)`).

All four come from Duet D's `R15.inst_facts` (D/R15_Contradiction.lean), applied with `e = 0`,
under the same two hypotheses that R15's `vbuSmall_k_of_nodes` assumes: `η > 0` and
`W(X) = primorial (w X) ≤ log X` for large `X` (R14's choice of `w`). The only extra input is
`κ ≥ 0`, for `R = (2H')^κ ≥ 1` (from `H' ≥ 3`).

Status: compiled by seat r9 on 18 Dec (rc=0, no `sorry`; see `/home/claude/gate/ol-r9`).
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R9

/-- **`SizeOK` from `R15.inst_facts`.** For `d ≥ 1`, `η > 0`, `κ ≥ 0` and `W(X) ≤ log X` for large
`X` (R14's slow `w`, the hypothesis `hWlog` of R15's `vbuSmall_k_of_nodes`), the size facts
`X' > 0`, `N_* ≤ 2^d X'`, `R ≥ 1`, `N_* ≥ 1` hold for all large `X`, uniformly in the data. -/
theorem sizeOK_of (κ : ℝ) (hκ : 0 ≤ κ) (d : ℕ) (hd : 1 ≤ d) (η : ℝ) (hη : 0 < η)
    (w : ℝ → ℕ) (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) :
    SizeOK κ d η w := by
  unfold SizeOK EvU
  filter_upwards [hWlog, ev_logs η hη 0] with X hWX hlogs
  obtain ⟨hlog, h2, h3⟩ := hlogs
  intro H b r hv
  rcases hv with ⟨hH1, hH2, -⟩
  obtain ⟨-, hXp1, -, hHp3, -, hNsX, hNs1⟩ :=
    inst_facts d hd X η 0 le_rfl (w X) H hlog h2 h3 hWX hH1 hH2
  refine ⟨by linarith, hNsX, ?_, hNs1⟩
  unfold Rpar
  have h3' : (3 : ℝ) ≤ (Hp (w X) H : ℝ) := by exact_mod_cast hHp3
  exact Real.one_le_rpow (by linarith) hκ

end H4P.HL.E.R9
