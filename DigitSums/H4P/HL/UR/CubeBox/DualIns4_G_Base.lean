import Mathlib

/-!
# DualIns4: the clamped twist used by the generated `_dw` High chain

`twU T n = T n` when `‖T n‖ ≤ 1`, else `0`; so `‖twU T n‖ ≤ 1` always, and `twU T = T` for a
`1`-bounded `T` (e.g. `T n = e(R(n)) · W(n)` with `W` the carried dual weight).
-/

namespace H4P.HL.UR.DC.DualIns4

noncomputable section

/-- the clamped twist. -/
def twU (T : ℤ → ℂ) (n : ℤ) : ℂ := if ‖T n‖ ≤ 1 then T n else 0

theorem norm_twU_le (T : ℤ → ℂ) (n : ℤ) : ‖twU T n‖ ≤ 1 := by
  unfold twU
  split_ifs with h
  · exact h
  · simp

theorem twU_of_le (T : ℤ → ℂ) (hT : ∀ n, ‖T n‖ ≤ 1) (n : ℤ) : twU T n = T n := by
  unfold twU; rw [if_pos (hT n)]

end

end H4P.HL.UR.DC.DualIns4
