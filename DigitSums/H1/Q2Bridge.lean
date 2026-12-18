import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.TernaryCore
import DigitSums.H1.TernaryFromQ2
import DigitSums.H1.Q2Statement

/-!
# From the (Q2) statement to `Spec.ternary`

Source: `Paper1-v2.5-final.tex`, proof of `thm:quarter`, the lines after the display (Q2):
"Indeed `K/D₀ = HQN^ρ/C²` and `A⁴/Q² = HA⁴/N`. Choose `0 < ρ < δ` … This proves (Q1) once (Q2)
is shown."

* `Q2Prop_of_statement`: `Q2Statement` gives `Q2Prop ψ` for every smooth `ψ` vanishing outside
  `[a,b] ⊆ (0,8]`, with saving `c = m/2`, `m = min(2ε, δ)`. Under (Q1):
  `1 ≤ H N^{-2ε}`, `K/D₀ = N^{1+ρ}/(QC²) ≤ H N^{ρ-2δ}` and `A⁴/Q² ≤ H N^{-4δ}`.
* `bumpQ2`: one cutoff meeting both sets of hypotheses: smooth, equal to `1` on `[1,4]`,
  values in `[0,1]`, vanishing outside `(1/2, 9/2)`. So the bridge is not vacuous.
* `ternary_of_Q2Statement`: `Q2Statement → Spec.ternaryStatement`.

Rigor: [Formal] (Lean, fully proved), conditional on the hypothesis `Q2Statement` (the paper's
(Q2), not yet formalized). The Lean (Q2) is for one fixed cutoff, not an `N`-dependent one.
-/

open Finset
open scoped BigOperators ContDiff
noncomputable section
namespace DigitSums.H1

namespace Q2BridgeAux

/-- The three terms of (Q2) are each at most `H N^{-m}` under (Q1), when `m ≤ 2ε`, `m ≤ δ`. -/
lemma bracket_le (ε δ ρ m N A B C Q : ℝ) (hρ : 0 < ρ) (hρδ : ρ < δ) (_hm0 : 0 ≤ m)
    (hm1 : m ≤ 2 * ε) (hm2 : m ≤ δ)
    (hN : 2 ≤ N) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hABC : A * B * C = N)
    (hQ1 : N ^ (2 / 5 : ℝ) ≤ Q) (hQ2 : Q ≤ N ^ (1 / 2 - ε))
    (hC1 : Q ^ (1 / 2 : ℝ) * N ^ δ ≤ C) (hA1 : A ≤ N ^ (1 / 4 - δ)) :
    1 + (A * B / Q) / (C * N ^ (-ρ)) + A ^ 4 / Q ^ 2 ≤ 3 * ((N / Q ^ 2) * N ^ (-m)) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hQ0 : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hQ1
  have hC0 : 0 < C := by linarith
  have hQ20 : 0 < Q ^ 2 := by positivity
  have hNm : 0 < N ^ (-m) := Real.rpow_pos_of_pos hN0 _
  -- Q² ≤ N^{1-2ε}
  have hQsq : Q ^ 2 ≤ N ^ (1 - 2 * ε) := by
    have h := pow_le_pow_left₀ hQ0.le hQ2 2
    rw [← Real.rpow_natCast (N ^ (1 / 2 - ε)) 2, ← Real.rpow_mul hN0.le] at h
    convert h using 2; push_cast; ring
  -- target unit: H N^{-m} = N^{1-m}/Q²
  have hHm : (N / Q ^ 2) * N ^ (-m) = N ^ (1 - m) / Q ^ 2 := by
    rw [Real.rpow_sub hN0, Real.rpow_one, Real.rpow_neg hN0.le]; field_simp
  rw [hHm]
  -- term 1
  have t1 : (1 : ℝ) ≤ N ^ (1 - m) / Q ^ 2 := by
    rw [le_div_iff₀ hQ20, one_mul]
    exact hQsq.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  -- term 3
  have t3 : A ^ 4 / Q ^ 2 ≤ N ^ (1 - m) / Q ^ 2 := by
    apply div_le_div_of_nonneg_right _ hQ20.le
    have h := pow_le_pow_left₀ (by linarith) hA1 4
    rw [← Real.rpow_natCast (N ^ (1 / 4 - δ)) 4, ← Real.rpow_mul hN0.le] at h
    refine h.trans (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
    push_cast; linarith
  -- term 2: (AB/Q)/(C N^{-ρ}) = N^{1+ρ}/(Q C²) and Q N^{ρ+m} ≤ C²
  have hAB : A * B = N / C := by rw [← hABC]; field_simp
  have hCsq : Q * N ^ (2 * δ) ≤ C ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hC1 2
    have e : (Q ^ (1 / 2 : ℝ) * N ^ δ) ^ 2 = Q * N ^ (2 * δ) := by
      rw [mul_pow, ← Real.rpow_natCast (Q ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hQ0.le,
        ← Real.rpow_natCast (N ^ δ) 2, ← Real.rpow_mul hN0.le]
      have h2 : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
      rw [h2, Real.rpow_one, mul_comm δ ((2 : ℕ) : ℝ)]; norm_num
    rw [e] at h; exact h
  have t2 : (A * B / Q) / (C * N ^ (-ρ)) ≤ N ^ (1 - m) / Q ^ 2 := by
    have hNr : 0 < N ^ ρ := Real.rpow_pos_of_pos hN0 _
    have e : (A * B / Q) / (C * N ^ (-ρ)) = N * N ^ ρ / (Q * C ^ 2) := by
      rw [hAB, Real.rpow_neg hN0.le]; field_simp
    rw [e, div_le_div_iff₀ (by positivity) hQ20]
    -- N N^ρ Q² ≤ N^{1-m} Q C²  ⇐  N^{ρ+m} Q ≤ C²
    have hk : Q * N ^ (ρ + m) ≤ C ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) hQ0.le) hCsq
    have hsplit : N * N ^ ρ = N ^ (1 - m) * N ^ (ρ + m) := by
      rw [← Real.rpow_add hN0]; rw [show (1 - m + (ρ + m)) = 1 + ρ by ring,
        Real.rpow_add hN0, Real.rpow_one]
    rw [hsplit]
    have hNa : 0 ≤ N ^ (1 - m) := (Real.rpow_pos_of_pos hN0 _).le
    calc N ^ (1 - m) * N ^ (ρ + m) * Q ^ 2 = N ^ (1 - m) * Q * (Q * N ^ (ρ + m)) := by ring
      _ ≤ N ^ (1 - m) * Q * C ^ 2 :=
          mul_le_mul_of_nonneg_left hk (mul_nonneg hNa hQ0.le)
      _ = N ^ (1 - m) * (Q * C ^ 2) := by ring
  linarith

end Q2BridgeAux

open Q2BridgeAux in
/-- `Q2Statement` gives `Q2Prop ψ` (the input of `core_of_Q2`) for each admissible cutoff. -/
theorem Q2Prop_of_statement (hS : Q2Statement) (ψ : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 8) (hψ : ContDiff ℝ ∞ ψ) (hsupp : ∀ y : ℝ, ψ y ≠ 0 → a ≤ y ∧ y ≤ b) :
    Q2Prop ψ := by
  intro ε δ ρ hε hδ hρ hρδ Bd
  set m := min (2 * ε) δ with hm
  have hm0 : 0 < m := lt_min (by linarith) hδ
  obtain ⟨K0, hK0⟩ := hS ψ a b ha hab hb hψ hsupp ε δ ρ hε hδ hρ hρδ Bd (m / 2) (by linarith)
  refine ⟨m / 2, by linarith, 3 * max K0 0, ?_⟩
  intro N A B C Q hN hA hB hC hABC hQ1 hQ2 hC1 hCQ hA1 v hv
  have hN0 : 0 < N := by linarith
  have hbr := bracket_le ε δ ρ m N A B C Q hρ hρδ hm0.le (min_le_left _ _) (min_le_right _ _)
    hN hA hB hC hABC hQ1 hQ2 hC1 hA1
  have hV := hK0 N A B C Q hN hA hB hC hABC hQ1 hQ2 hC1 hCQ hA1 v hv
  set L := 1 + (A * B / Q) / (C * N ^ (-ρ)) + A ^ 4 / Q ^ 2 with hL
  have hL0 : 0 ≤ L := by
    have hQ0 : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hQ1
    have : 0 ≤ (A * B / Q) / (C * N ^ (-ρ)) := by
      have := Real.rpow_pos_of_pos hN0 (-ρ); positivity
    positivity
  have hW : 0 ≤ (A * B) ^ 2 * N ^ (m / 2) := by positivity
  have hK : 0 ≤ max K0 0 := le_max_right _ _
  have hexp : N ^ (m / 2) * N ^ (-m) = N ^ (-(m / 2)) := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  calc Vsum ψ A (A * B) Q (C * N ^ (-ρ)) v ≤ K0 * (A * B) ^ 2 * N ^ (m / 2) * L := hV
    _ ≤ max K0 0 * (A * B) ^ 2 * N ^ (m / 2) * L := by
        have := mul_le_mul_of_nonneg_right (le_max_left K0 0) (mul_nonneg hW hL0)
        linarith [this, show K0 * (A * B) ^ 2 * N ^ (m / 2) * L = K0 * ((A * B) ^ 2 * N ^ (m / 2) * L)
          by ring, show max K0 0 * (A * B) ^ 2 * N ^ (m / 2) * L
            = max K0 0 * ((A * B) ^ 2 * N ^ (m / 2) * L) by ring]
    _ ≤ max K0 0 * (A * B) ^ 2 * N ^ (m / 2) * (3 * ((N / Q ^ 2) * N ^ (-m))) :=
        mul_le_mul_of_nonneg_left hbr (mul_nonneg (mul_nonneg hK (by positivity)) (by positivity))
    _ = 3 * max K0 0 * (A * B) ^ 2 * (N / Q ^ 2) * (N ^ (m / 2) * N ^ (-m)) := by ring
    _ = 3 * max K0 0 * (A * B) ^ 2 * (N / Q ^ 2) * N ^ (-(m / 2)) := by rw [hexp]

/-- A cutoff meeting both sets of hypotheses: the smooth bump centred at `5/2` with inner radius
`3/2` and outer radius `2`. It is `1` on `[1,4]`, takes values in `[0,1]`, and vanishes outside
`(1/2, 9/2)`. -/
def bumpQ2 : ContDiffBump (5 / 2 : ℝ) := ⟨3 / 2, 2, by norm_num, by norm_num⟩

lemma bumpQ2_contDiff : ContDiff ℝ ∞ (bumpQ2 : ℝ → ℝ) := bumpQ2.contDiff

lemma bumpQ2_one (y : ℝ) (h1 : 1 < y) (h4 : y ≤ 4) : (bumpQ2 : ℝ → ℝ) y = 1 := by
  apply bumpQ2.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  simp only [bumpQ2]; constructor <;> linarith

lemma bumpQ2_abs (y : ℝ) : |(bumpQ2 : ℝ → ℝ) y| ≤ 1 := by
  rw [abs_of_nonneg bumpQ2.nonneg]; exact bumpQ2.le_one

lemma bumpQ2_supp (y : ℝ) (h : (bumpQ2 : ℝ → ℝ) y ≠ 0) : 1 / 2 ≤ y ∧ y ≤ 9 / 2 := by
  have hy : y ∈ Function.support (bumpQ2 : ℝ → ℝ) := h
  rw [bumpQ2.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  simp only [bumpQ2] at hy
  constructor <;> linarith [hy.1, hy.2]

/-- `Q2Statement` implies `Spec.ternary` (thm:quarter), through `bumpQ2` and `ternary_of_Q2`. -/
theorem ternary_of_Q2Statement (hS : Q2Statement) : Spec.ternaryStatement :=
  ternary_of_Q2 (bumpQ2 : ℝ → ℝ) bumpQ2_one bumpQ2_abs
    (Q2Prop_of_statement hS _ (1 / 2) (9 / 2) (by norm_num) (by norm_num) (by norm_num)
      bumpQ2_contDiff bumpQ2_supp)

end DigitSums.H1
