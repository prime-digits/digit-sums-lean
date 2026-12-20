import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq9T3c

/-!
# Duet D3 (20 Dec): `Eq9MCPP`, `d ≥ 3` — the REDUCED form after this seat

`Eq9MCPP b d q u` (unchanged statement, `IntMCPLow`) is PROVED from `Eq4MCPP` and the six
per-test bounds `F1`–`F6` of `IntMCPD_Eq9Asm` (all UNCHANGED tests of the public pair `eq9`,
G3-CORNERS §18 15.3); the CHANGED test (T3c on the exceptional line, `F7`) is PROVED from `Eq4MCPP`
(`eq9F7MCPP_of_eq4`: pair transfer + `t3cBadK_holds` + `t3cGood_holds`).

What remains (closed `Prop`s, each `Eq9BndMCPP b d u q PMC9.Fj`, `θ, ℓ₁` before `P`):
* `F1` (T1, any corner), `F4` (T3a, path `ω ≠ 0`): the moved-draw arguments
  (ports of `eq9_bndF1PU` / `IntPUniformEq9Path1`, `eq9_bndF5PU` / `…Tweyl`, `…Exc`, `…Mixed`);
* `F2` (T2), `F3` (T3 at `(0, false, lab0)`), `F5` (path `0`, dilate `2`), `F6` (T3c off the
  line): path-`0` tests; route = `PMC9.smass_le_tmass` + `eq9_transferMCPP_of_eq4` + the public
  counting (`eq9_countPU` / `eq9_countGoodG`), exactly as `eq9F7MCPP_of_eq4` does for `F7`.
-/

namespace H4P.HL.UR.DC.IntMCP

/-- **`Eq9MCPP` from `Eq4MCPP` and the six unchanged per-test bounds** (PROVED). -/
theorem eq9MCPP_of_eq4_bnds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) (h4 : IntMCPD.Eq4MCPP b d q u)
    (f1 : Eq9BndMCPP b d u q PMC9.F1) (f2 : Eq9BndMCPP b d u q PMC9.F2)
    (f3 : Eq9BndMCPP b d u q PMC9.F3) (f4 : Eq9BndMCPP b d u q PMC9.F4)
    (f5 : Eq9BndMCPP b d u q PMC9.F5) (f6 : Eq9BndMCPP b d u q PMC9.F6) :
    Eq9MCPP b d q u :=
  eq9MCPP_of_bnds b hb d q u f1 f2 f3 f4 f5 f6 (eq9F7MCPP_of_eq4 b hb d hd q u hu h4)

end H4P.HL.UR.DC.IntMCP

#print axioms H4P.HL.UR.DC.IntMCP.eq9F7MCPP_of_eq4
#print axioms H4P.HL.UR.DC.IntMCP.eq9MCPP_of_eq4_bnds
