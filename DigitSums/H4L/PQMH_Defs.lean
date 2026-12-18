import DigitSums.H4.IntPQC_eq9

/-!
# Q10117 / mixed_harm: definitions for the `E_G` route (PR "Quadratics")

Objects used to decompose `H4.IntPQ.claimPQ_eq9_mixed_harm` (see `PQMixedHarm.lean` and
`notes/exchange/out/claude/Q10117/worker-mixed-harm/NOTES.md`).

* `Tm`  : the absolute conditional draw mean `|∑_{a<G_h} π_c(a) e(β a)|` of a LINEAR phase under the
          draw law (8) of label `kk` at corner `c` (at `d = 2` the moved distinguished phase is
          linear in the draw, so this is all the moved test sees).
* `thq` : `θ = (m l / b^B) · 2·lead·k₁²·q_h`, the draw coefficient of the moved distinguished phase.
* `acoef`: the Fourier weight `∏_α δ_α ĉ_{δ_α}(n_α)` of the unnormalized tents (8).
* `nbox` : truncated tent indices `|n_α| ≤ N0`, indexed by the monomials of the label.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4L.PQMH

open H4 H4.Int H4.IntP H4.IntPQ

noncomputable section

/-- the absolute conditional mean of `e(β a)` under the draw law (8) of label `kk`. -/
def Tm (pc : PCtx) (kk : ℕ) (hh : Fin pc.base.H) (M p : ℕ) (c : ℤ) (β : ℝ) : ℝ :=
  ‖∑ a ∈ Finset.range (pc.base.G hh), (((pc.lab kk).dlaw hh M p c a : ℝ) : ℂ) *
    Spec.e (β * (a : ℝ))‖

/-- the draw coefficient of the moved distinguished phase (label 1, harmonic `m`, test `l`). -/
def thq (pc : PCtx) (m l : ℤ) (k1 : ℕ) (hh : Fin pc.base.H) (M : ℕ) : ℝ :=
  ((m * l : ℤ) : ℝ) / (pc.b : ℝ) ^ (Q2.B pc) *
    (2 * (pc.P.leadingCoeff : ℝ) * (k1 : ℝ) ^ 2 * (pc.base.q hh M : ℝ))

/-- the monomials of band `hh` (label independent at `d = 2`; we use the base context). -/
abbrev Mon (pc : PCtx) (hh : Fin pc.base.H) := ↥(pc.base.monos hh)

/-- truncated tent indices. -/
def nbox (pc : PCtx) (hh : Fin pc.base.H) (N0 : ℕ) : Finset (Mon pc hh → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(N0 : ℤ)) N0

/-- Fourier weight of the product of tents (8): `∏_α δ_α ĉ_{δ_α}(n_α)` (nonnegative, total mass 1). -/
def acoef (pc : PCtx) (hh : Fin pc.base.H) (n : Mon pc hh → ℤ) : ℝ :=
  ∏ α : Mon pc hh, pc.base.dco hh α.1 * ptentCoeff (pc.base.dco hh α.1) (n α)

/-- the phase `∑_α n_α f_α(c)` of label `kk`. -/
def nphase (pc : PCtx) (kk : ℕ) (hh : Fin pc.base.H) (M p : ℕ) (c : ℤ) (n : Mon pc hh → ℤ) : ℝ :=
  ∑ α : Mon pc hh, (n α : ℝ) * (pc.lab kk).fco hh M p c α.1

/-- the normalizer constant `2^{K+1} ∏_α ⌈4/δ_α⌉` (from `H4.draw_normalizer` at widths `δ/2`). -/
def Cn (pc : PCtx) (hh : Fin pc.base.H) : ℝ :=
  2 ^ (Fintype.card (Mon pc hh) + 1) * ∏ α : Mon pc hh, (⌈4 / pc.base.dco hh α.1⌉₊ : ℝ)

/-- the extension by zero of a tent index (the form used by `claimPQ_eq5quad`). -/
def next (pc : PCtx) (hh : Fin pc.base.H) (n : Mon pc hh → ℤ) : (Fin pc.base.H → ℕ) × ℕ → ℤ :=
  fun α => if h : α ∈ pc.base.monos hh then n ⟨α, h⟩ else 0

end

end H4L.PQMH
