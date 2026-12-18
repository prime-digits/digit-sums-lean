import Mathlib
import DigitSums.H4.Spec

/-!
# Cyclic Gowers norms on `ZMod L` (Q8010 shared definitions)

Used by PR "Linear polynomials" (the mean inequality, interval expansion, norm triangle
inequality) and INT §8 (cube inequality). `gcube s L f` has the same body as
`H4.cubeAvg L s f` of `CarryAutomaton.lean`.
-/

open Finset

namespace H4

/-- complex conjugation applied `|ω|` times. -/
def cpow {s : ℕ} (ω : Fin s → Bool) (z : ℂ) : ℂ :=
  if Even (Finset.univ.filter (fun i => ω i = true)).card then z else (starRingEnd ℂ) z

/-- the cube vertex `x + ω·h`. -/
def cvert {s L : ℕ} (x : ZMod L) (h : Fin s → ZMod L) (ω : Fin s → Bool) : ZMod L :=
  x + ∑ i, if ω i then h i else 0

/-- normalized Gowers inner product of a family indexed by the vertices. -/
noncomputable def gip (s L : ℕ) [NeZero L] (F : (Fin s → Bool) → ZMod L → ℂ) : ℂ :=
  ((L : ℂ) ^ (s + 1))⁻¹ * ∑ x : ZMod L, ∑ h : Fin s → ZMod L,
    ∏ ω : Fin s → Bool, cpow ω (F ω (cvert x h ω))

/-- `‖f‖_{U^s}^{2^s}` (as a complex number; real and `≥ 0` for `s ≥ 1`). -/
noncomputable def gcube (s L : ℕ) [NeZero L] (f : ZMod L → ℂ) : ℂ := gip s L (fun _ => f)

/-- the Gowers norm `‖f‖_{U^s(ℤ/Lℤ)}`. -/
noncomputable def gnorm (s L : ℕ) [NeZero L] (f : ZMod L → ℂ) : ℝ :=
  (gcube s L f).re ^ ((1 : ℝ) / 2 ^ s)

end H4
