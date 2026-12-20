# D3 (20 Dec): `TerminalCfgQ` / `TermAvgQ` fix for d = 2 put into the spec

Build root `/home/claude/d1220` (E10 + D2). All files in `DigitSums/H4P/HL/UR/CubeBox/`.

## Why

The original `TerminalCfgQ b hb γ q` and `TermAvgQ b hb γ q` (`IntMCQLow`) had no condition on `γ`.
* `γ = 0`: `f(v) = e(γ s_b(v)) ≡ 1`, so `cfgCube = cfgCarry = 1` for every configuration, while the
  node claims `cfgCarry ≤ C L^{-c}` for all `Lx`. Proved in Lean (D2):
  `not_terminalCfgQ_unguarded_zero` (formerly `not_terminalCfgQ_zero`).
* `(b − 1)γ ∈ ℤ` generally: `e(γ s_b(v)) = e(γ v)` up to wrap-around, and the terminal does not
  decay (`d1220-scripts/mcqd_cfg_check.out`, Part A: `b = 3, γ = 1/2`: `cfgCarry ≈ 0.50 / 0.34`;
  `b = 5, γ = 1/4`: `≈ 0.67 / 0.58`; `b = 2, γ = 1`: `1.000`; all `γ = 0` rows `1.000`).
* `TermAvgQ` bounds a law average of `termCfg ≥ cfgCube`, so it fails in the same cases.

Fix: the hypothesis `GammaOK b γ` (`(b − 1)γ ∉ ℤ`), exactly as `H4.Int.terminal_uniform` and
`IntMCD.mcSingle_deg3_holds` have it for `d ≥ 3`.

## New statements (`IntMCQLow.lean`)

```lean
def GammaOK (b : ℕ) (γ : ℝ) : Prop := ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z      -- moved here from IntMCQD_Term

def TerminalCfgQ (b) (hb) (γ) (q) : Prop := GammaOK b γ → ∀ Kmax, …  -- body unchanged
def TerminalCfgQ_unguarded (b) (hb) (γ) (q) : Prop := ∀ Kmax, …     -- old body, kept on record
theorem terminalCfgQ_iff : TerminalCfgQ b hb γ q ↔ (GammaOK b γ → TerminalCfgQ_unguarded b hb γ q) := Iff.rfl

def TermAvgQ (b) (hb) (γ) (q) : Prop := GammaOK b γ → RegimeQU 2 (…)   -- body unchanged
```

## Downstream

* `IntMCQLowA`: `lowMCQ_of_parts (b hb γ) (hγ : GammaOK b γ) (D q) h9 hbd hta hlm : LowMCQ b γ D q`;
  `mcSingleQ_of_low (b hb γ) (hγ : GammaOK b γ) (q) hS hH h9 hbd hta`.
* `IntMCQFinal`: `mcSingleQ_of_open (b hb γ) (hγ : GammaOK b γ) (q) (hH : HighMCQ b γ 1 q)
  (h9 : Eq9MCQ b q) (hbd : BlockDelMCQ b hb γ 1 q) (hta : TermAvgQ b hb γ q) : ∃ u₀ c η, … MCSingle …`.
* `IntMCQD_Counter`: `not_terminalCfgQ_unguarded_zero : ¬ TerminalCfgQ_unguarded b hb 0 q`.
* `IntMCQD_Term`: `GammaOK`, `TerminalCfgQγ`, `TermAvgQγ`, `mcSingleQ_of_openγ` REMOVED (the fixed
  originals are the same propositions; `mcSingleQ_of_open` now has `mcSingleQ_of_openγ`'s statement).
  `terminalCfgQ_of_labelGowers : LabelGowersQ → TerminalCfgQ` (proof: `intro _`), and
  `terminalCfgQ_of_labelGowersγ : LabelGowersQγ → TerminalCfgQ` (was `terminalCfgQγ_of_labelGowersγ`).
  `LabelGowersQ`/`LabelGowersQγ` (D's own nodes) unchanged.
* `IntMCQD_TermZero`: `terminalCfgQ_zero : TerminalCfgQ b hb γ 0` (was `terminalCfgQγ_zero`).
* `IntMCQD_Plan`: doc text only.

## Recompiled (one lean process at a time, in this order)

IntMCQLow, IntMCQLowA, IntMCQFinal, IntMCQD_Counter, IntMCQD_Term, IntMCQD_TermZero, IntMCQD_Plan.
(IntMCQ, IntMCQSampling, IntMCQCheck do not import IntMCQLow: unchanged.) No errors; every
`#print axioms` is `[propext, Classical.choice, Quot.sound]`.
