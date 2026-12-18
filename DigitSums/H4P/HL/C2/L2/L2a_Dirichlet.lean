-- Duet C2 copy of Duet B's file (origin/duetB/lean-h4-2026-12-17, 139b68a0), fix.patch applied;
-- namespace renamed `H4P.HL.L2` → `H4P.HL.C2.L2`. No other change.
-- UNCOMPILED (no toolchain), Duet B r5
import Mathlib

/-!
# `H4P.HL.L2a`: sub-node L2a of `BLUEPRINT.md` (Dirichlet approximation with a real level `Q ≥ 1`)

**UNCOMPILED.** No Lean toolchain here; never compiled. Every place where a compile may fail is
listed in `HL/CHECKLIST.md` (tag `L2a-*`). Lemma names not seen in A's compiled files carry
`-- CHECK NAME`. Duet B, round 5, 17 Dec 2026.

Statement: every real `α` has a reduced fraction `a/q`, `1 ≤ q ≤ Q`, with `|α - a/q| ≤ 1/(qQ)`.
Proof: Mathlib's `Real.exists_rat_abs_sub_le_and_den_le` at `n = ⌊Q⌋₊` gives a rational `p` with
`p.den ≤ n ≤ Q` and `|α - p| ≤ 1/((n+1) p.den)`; and `n + 1 > Q`.
-/

namespace H4P.HL.C2.L2

/-- `Int.gcd a q = 1` for the numerator and denominator of a rational. -/
theorem gcd_num_den (p : ℚ) : Int.gcd p.num (p.den : ℤ) = 1 := by
  have h : Nat.Coprime p.num.natAbs p.den := p.reduced
  first
  | (rw [Int.gcd_eq_natAbs, Int.natAbs_ofNat]; exact h)   -- CHECK NAME (Int.gcd_eq_natAbs)
  | (show Nat.gcd p.num.natAbs (p.den : ℤ).natAbs = 1; rw [Int.natAbs_ofNat]; exact h)
  | (simpa [Int.gcd, Nat.Coprime] using h)

/-- **Sub-node L2a.** UNCOMPILED. -/
theorem dirichlet_arc (α Q : ℝ) (hQ : 1 ≤ Q) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q ∧ ∃ a : ℤ, Int.gcd a q = 1 ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Q) := by
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hn1 : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by exact_mod_cast hQ)
  have hnQ : ((⌊Q⌋₊ : ℕ) : ℝ) ≤ Q := Nat.floor_le hQ0.le
  have hQn : Q < ((⌊Q⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one Q
  -- CHECK NAME: `Real.exists_rat_abs_sub_le_and_den_le (ξ : ℝ) {n : ℕ} (n_pos : 0 < n) :
  --   ∃ q : ℚ, |ξ - q| ≤ 1 / ((n + 1) * q.den) ∧ q.den ≤ n`
  obtain ⟨p, hp, hden⟩ :=
    Real.exists_rat_abs_sub_le_and_den_le α (n := ⌊Q⌋₊) (by omega)
  have hd0 : (0 : ℝ) < (p.den : ℝ) := by exact_mod_cast p.den_pos
  refine ⟨p.den, by have := p.den_pos; omega, ?_, p.num, gcd_num_den p, ?_⟩
  · exact le_trans (by exact_mod_cast hden) hnQ
  · have hcast : (p : ℝ) = (p.num : ℝ) / (p.den : ℝ) := Rat.cast_def p
    rw [← hcast]
    calc |α - (p : ℝ)| ≤ 1 / (((⌊Q⌋₊ : ℕ) + 1 : ℝ) * (p.den : ℝ)) := hp
      _ ≤ 1 / ((p.den : ℝ) * Q) := by
          rw [mul_comm (p.den : ℝ) Q]
          apply one_div_le_one_div_of_le (mul_pos hQ0 hd0)
          exact mul_le_mul_of_nonneg_right hQn.le hd0.le

end H4P.HL.C2.L2
