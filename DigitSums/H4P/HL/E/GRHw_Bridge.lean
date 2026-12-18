import Mathlib
import DigitSums.H4P.SpecHL

/-!
# `H4P.HL.E.GRHw_Bridge` — DRAFT: `Inputs.DirichletGRH` from the GRH package's `Main`

STATUS: DRAFT (written, not compiled; the gate is using the CPUs and `READY` did not exist).

Purpose (moderator ruling, 18 Dec): discharge H4's named Input `H4P.SpecHL.Inputs.DirichletGRH`
through `leanprover-community/riemann-hypothesis` @ `200afcf2…` (module `Main`) instead of a named
Input, if the statements match.

The package is NOT built and NOT imported here (its source could not be fetched in this session,
see `/home/claude/duetE-work/GRH/REPORT-GRH.md`). So each package theorem is restated below as a
`Prop` (`Pkg…`), and the bridge theorems take it as a hypothesis. Once the package is built and
`import Main` is available in this project, instantiate, e.g.
`dirichletGRH_of_pkg (fun N _ χ s h0 h1 hL => LFunction_eq_zero_re N χ s h0 h1 hL)`.

The two `Pkg…` statements are REPORTED transcriptions: they are copied from
`notes/duet/inputs-lean-grh/HANDOFF-GRH-BRIDGE-2026-12-03.md` and from the `def`s in
`notes/duet/inputs-lean-grh/DigitSumsGRH/DigitSumsGRH/Wiring.lean` (lines 102–111), which say they
are the exact statements of `src/Main.lean` / `src/Statements.lean` at `200afcf2`; they are
consistent with how `Wiring.lean:2116–2118` and `Stage1.lean` apply the package theorems. They have
NOT been checked against the package source. Before instantiation, check that the package's
`DirichletCharacter.LFunction`, `DirichletCharacter`, `NeZero`, `Complex.re` are Mathlib's own
constants (no shadowing declaration in the package).

No `sorry`, `axiom`, `native_decide`.
-/

set_option autoImplicit false

namespace H4P.HL.E.GRHw_Bridge

/-- REPORTED copy of the package theorem `LFunction_eq_zero_re`
(= `DirichletLZerosOnLine`, `src/Statements.lean` @ `200afcf2`): every zero of a Dirichlet
`L`-function (any modulus `N ≥ 1`, any character, primitive or not) in the open strip
`0 < Re s < 1` lies on `Re s = 1/2`. This is the theorem `Wiring.lean` uses. -/
def PkgLFunctionEqZeroRe : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- REPORTED copy of the package theorem `LFunction_ne_zero_of_half_lt_re`
(= `DirichletLNonvanishingRightOfHalf`, `src/Statements.lean` @ `200afcf2`). -/
def PkgLFunctionNeZeroOfHalfLtRe : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- **Bridge (main).** `Inputs.DirichletGRH` from the package's `LFunction_eq_zero_re`.
Same quantifier prefix (`N : ℕ`, `[NeZero N]`, `χ : DirichletCharacter ℂ N`, `s : ℂ`); a zero with
`1/2 < Re s < 1` would have `Re s = 1/2`. DRAFT. -/
theorem dirichletGRH_of_pkg (h : PkgLFunctionEqZeroRe) : H4P.SpecHL.Inputs.DirichletGRH := by
  intro N _ χ s hhalf hlt hL
  have hre : s.re = 1 / 2 := h N χ s (by linarith) hlt hL
  linarith

/-- **Bridge (alternative).** `Inputs.DirichletGRH` from the package's half-plane form
`LFunction_ne_zero_of_half_lt_re`: `Re s < 1` gives `s ≠ 1`. DRAFT. -/
theorem dirichletGRH_of_pkg_half (h : PkgLFunctionNeZeroOfHalfLtRe) :
    H4P.SpecHL.Inputs.DirichletGRH := by
  intro N _ χ s hhalf hlt
  refine h N χ s hhalf (Or.inr ?_)
  intro hs
  rw [hs, Complex.one_re] at hlt
  exact lt_irrefl _ hlt

end H4P.HL.E.GRHw_Bridge
