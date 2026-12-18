import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.FourDivisor

/-!
# (Q2), the summation of the four-divisor count over the pairs `i, h` of (Q3)

Source: `/tmp/final/P1.tex` (final text of Paper 1), proof of (Q2) in `thm:quarter`, the last
paragraph of "The four-divisor count" (ll. 2353–2358): "Finally sum the first two bounds over
`O(K² X²)` pairs `i, h` and the last over `O(K)`, then multiply by `X/K` from the Fourier
expansion. The cost relative to `W²` is `≪ N^{O(ω)+o(1)} (K A⁴/(WQ) + KA/W + 1)
= N^{O(ω)+o(1)} (A⁴/Q² + A/Q + 1)`."

* `q2_offdiag_count` sums `four_divisor_count` over `0 < |h| ≤ Kh` and `|i| ≤ Ih`: the slopes
  `(i, i+h, 0, h)` are distinct except for the at most three values `i ∈ {0, h, -h}` of each `h`,
  which is where the `M²` (the paper's `A²`, from the repeated-slope case) appears.
* `q2_offdiag_scaled` puts in the paper's scales `δ₁ = 4X/W`, `δ₂ = X⁴/Q`, `Ih = ⌊K X²⌋`,
  `Kh = ⌊K⌋`, `M = ⌊2A⌋` and the factor `X/K` of the Fourier expansion, under `K = W/Q` and
  `A² ≤ W`: the weighted count is `≪ (A X K)^ε (X⁸ A⁴/Q² + X⁴ A/Q + X²)`, which is the paper's
  `N^{O(ω)+o(1)} (A⁴/Q² + A/Q + 1)` since `X = N^ω`.

Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace Q2AssemblyAux

/-- At most three `i` give a repeated slope for a fixed `h`. -/
lemma card_special_le (Ih : ℕ) (h : ℤ) :
    (((Finset.Icc (-(Ih : ℤ)) (Ih : ℤ)).filter
      (fun i : ℤ => i = 0 ∨ i = h ∨ i = -h)).card : ℝ) ≤ 3 := by
  classical
  have hsub : (Finset.Icc (-(Ih : ℤ)) (Ih : ℤ)).filter (fun i : ℤ => i = 0 ∨ i = h ∨ i = -h)
      ⊆ ({0, h, -h} : Finset ℤ) := by
    intro i hi
    have := (Finset.mem_filter.1 hi).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact this
  have := Finset.card_le_card hsub
  have h3 : (({0, h, -h} : Finset ℤ)).card ≤ 3 := by
    apply le_trans (Finset.card_insert_le _ _)
    have : (({h, -h} : Finset ℤ)).card ≤ 2 := by
      apply le_trans (Finset.card_insert_le _ _)
      simp
    omega
  exact_mod_cast le_trans this h3

lemma card_Icc_int (n : ℕ) : ((Finset.Icc (-(n : ℤ)) (n : ℤ)).card : ℝ) = 2 * n + 1 := by
  rw [Int.card_Icc]
  have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [this]
  push_cast
  ring

lemma card_erase_le (n : ℕ) :
    (((Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0).card : ℝ) ≤ 2 * n := by
  have hmem : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    rw [Finset.mem_Icc]
    have : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    exact ⟨by linarith, this⟩
  have hnat : ((Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0).card = 2 * n := by
    rw [Finset.card_erase_of_mem hmem, Int.card_Icc]
    omega
  rw [hnat]
  push_cast
  ring_nf
  exact le_rfl

end Q2AssemblyAux

open Q2AssemblyAux in
/-- **The four-divisor count summed over the pairs `i, h` of (Q3)**
(`/tmp/final/P1.tex` ll. 2353–2356).
For every `ε > 0` there is `C` such that for all `M ≥ 1`, truncations `Ih, Kh` and
`0 ≤ δ₁, δ₂ ≤ 1`:
`Σ_{0 < |h| ≤ Kh} Σ_{|i| ≤ Ih} sigma4 M (i, i+h, 0, h) δ₁ δ₂
  ≤ C (M(1+Ih+Kh))^ε ((2Ih+1)(2Kh)(M⁴δ₁δ₂ + M δ₁) + 3(2Kh) M² δ₁)`.
The first two terms are the paper's no-zero and one-zero cases over `O(K²X²)` pairs; the last is
the repeated-slope case, which occurs only for `i ∈ {0, h, -h}`, so over `O(K)` pairs.

Rigor: proved in Lean (standard axioms). -/
theorem q2_offdiag_count (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M Ih Kh : ℕ, 1 ≤ M →
      ∀ δ₁ δ₂ : ℝ, 0 ≤ δ₁ → 0 ≤ δ₂ → δ₁ ≤ 1 → δ₂ ≤ 1 →
      ∑ h ∈ (Finset.Icc (-(Kh : ℤ)) (Kh : ℤ)).erase 0,
          ∑ i ∈ Finset.Icc (-(Ih : ℤ)) (Ih : ℤ), sigma4 M ![i, i + h, 0, h] δ₁ δ₂
        ≤ C * ((M : ℝ) * (1 + Ih + Kh)) ^ ε *
            ((2 * Ih + 1) * (2 * Kh) * ((M : ℝ) ^ 4 * δ₁ * δ₂ + (M : ℝ) * δ₁)
              + 3 * (2 * Kh) * ((M : ℝ) ^ 2 * δ₁)) := by
  classical
  obtain ⟨C1, hC1, hcount⟩ := four_divisor_count ε hε
  refine ⟨C1, hC1, ?_⟩
  intro M Ih Kh hM δ₁ δ₂ hδ₁ hδ₂ h1 h2
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set R : ℝ := 1 + (Ih : ℝ) + (Kh : ℝ) with hR
  have hR1 : 1 ≤ R := by
    have hI : (0 : ℝ) ≤ (Ih : ℝ) := Nat.cast_nonneg _
    have hK : (0 : ℝ) ≤ (Kh : ℝ) := Nat.cast_nonneg _
    rw [hR]; linarith
  set P : ℝ := C1 * ((M : ℝ) * R) ^ ε with hP
  have hP0 : 0 ≤ P := by
    rw [hP]
    have : (0 : ℝ) ≤ (M : ℝ) * R := by positivity
    positivity
  -- the bound for one pair `(h, i)`
  have hterm : ∀ h : ℤ, h ≠ 0 → ∀ i : ℤ, |(i : ℝ)| ≤ (Ih : ℝ) → |(h : ℝ)| ≤ (Kh : ℝ) →
      sigma4 M ![i, i + h, 0, h] δ₁ δ₂
        ≤ P * ((M : ℝ) ^ 4 * δ₁ * δ₂ + (M : ℝ) * δ₁
            + (if i = 0 ∨ i = h ∨ i = -h then (M : ℝ) ^ 2 * δ₁ else 0)) := by
    intro h hh i hi hhb
    refine (hcount M hM i h hh δ₁ δ₂ hδ₁ hδ₂ h1 h2).trans ?_
    have hbase : (0 : ℝ) ≤ (M : ℝ) * (1 + |(i : ℝ)| + |(h : ℝ)|) := by
      have := abs_nonneg (i : ℝ); have := abs_nonneg (h : ℝ); positivity
    have hpow : ((M : ℝ) * (1 + |(i : ℝ)| + |(h : ℝ)|)) ^ ε ≤ ((M : ℝ) * R) ^ ε := by
      refine Real.rpow_le_rpow hbase ?_ hε.le
      have : 1 + |(i : ℝ)| + |(h : ℝ)| ≤ R := by rw [hR]; linarith
      exact mul_le_mul_of_nonneg_left this (by linarith)
    have hbr : ((M : ℝ) ^ 4 * δ₁ * δ₂
          + (if i = 0 ∨ i = h ∨ i = -h then (M : ℝ) ^ 2 else (M : ℝ)) * δ₁)
        ≤ (M : ℝ) ^ 4 * δ₁ * δ₂ + (M : ℝ) * δ₁
            + (if i = 0 ∨ i = h ∨ i = -h then (M : ℝ) ^ 2 * δ₁ else 0) := by
      split_ifs with hs
      · have hMδ : 0 ≤ (M : ℝ) * δ₁ := by positivity
        linarith
      · linarith
    have hbr0 : (0 : ℝ) ≤ (M : ℝ) ^ 4 * δ₁ * δ₂
        + (if i = 0 ∨ i = h ∨ i = -h then (M : ℝ) ^ 2 else (M : ℝ)) * δ₁ := by
      have hz1 : (0 : ℝ) ≤ (if i = 0 ∨ i = h ∨ i = -h then (M : ℝ) ^ 2 else (M : ℝ)) * δ₁ := by
        split_ifs <;> positivity
      have hz2 : (0 : ℝ) ≤ (M : ℝ) ^ 4 * δ₁ * δ₂ := by positivity
      linarith
    rw [hP]
    calc C1 * ((M : ℝ) * (1 + |(i : ℝ)| + |(h : ℝ)|)) ^ ε *
          ((M : ℝ) ^ 4 * δ₁ * δ₂
            + (if i = 0 ∨ i = h ∨ i = -h then (M : ℝ) ^ 2 else (M : ℝ)) * δ₁)
        ≤ C1 * ((M : ℝ) * R) ^ ε *
          ((M : ℝ) ^ 4 * δ₁ * δ₂
            + (if i = 0 ∨ i = h ∨ i = -h then (M : ℝ) ^ 2 else (M : ℝ)) * δ₁) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow hC1.le) hbr0
      _ ≤ C1 * ((M : ℝ) * R) ^ ε *
          ((M : ℝ) ^ 4 * δ₁ * δ₂ + (M : ℝ) * δ₁
            + (if i = 0 ∨ i = h ∨ i = -h then (M : ℝ) ^ 2 * δ₁ else 0)) := by
          refine mul_le_mul_of_nonneg_left hbr ?_
          have : (0 : ℝ) ≤ ((M : ℝ) * R) ^ ε := by positivity
          positivity
  -- sum over `i`, then over `h`
  have hinner : ∀ h ∈ (Finset.Icc (-(Kh : ℤ)) (Kh : ℤ)).erase 0,
      ∑ i ∈ Finset.Icc (-(Ih : ℤ)) (Ih : ℤ), sigma4 M ![i, i + h, 0, h] δ₁ δ₂
        ≤ P * ((2 * Ih + 1) * ((M : ℝ) ^ 4 * δ₁ * δ₂ + (M : ℝ) * δ₁)
            + 3 * ((M : ℝ) ^ 2 * δ₁)) := by
    intro h hh
    have hh0 : h ≠ 0 := (Finset.mem_erase.1 hh).1
    have hhb : |(h : ℝ)| ≤ (Kh : ℝ) := by
      have := (Finset.mem_Icc.1 (Finset.mem_erase.1 hh).2)
      rw [abs_le]
      constructor
      · exact_mod_cast this.1
      · exact_mod_cast this.2
    calc ∑ i ∈ Finset.Icc (-(Ih : ℤ)) (Ih : ℤ), sigma4 M ![i, i + h, 0, h] δ₁ δ₂
        ≤ ∑ i ∈ Finset.Icc (-(Ih : ℤ)) (Ih : ℤ),
            P * ((M : ℝ) ^ 4 * δ₁ * δ₂ + (M : ℝ) * δ₁
              + (if i = 0 ∨ i = h ∨ i = -h then (M : ℝ) ^ 2 * δ₁ else 0)) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hib : |(i : ℝ)| ≤ (Ih : ℝ) := by
            have := Finset.mem_Icc.1 hi
            rw [abs_le]
            constructor
            · exact_mod_cast this.1
            · exact_mod_cast this.2
          exact hterm h hh0 i hib hhb
      _ = P * ((2 * Ih + 1) * ((M : ℝ) ^ 4 * δ₁ * δ₂ + (M : ℝ) * δ₁))
            + P * ∑ i ∈ Finset.Icc (-(Ih : ℤ)) (Ih : ℤ),
                (if i = 0 ∨ i = h ∨ i = -h then (M : ℝ) ^ 2 * δ₁ else 0) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            card_Icc_int Ih, mul_add]
      _ ≤ P * ((2 * Ih + 1) * ((M : ℝ) ^ 4 * δ₁ * δ₂ + (M : ℝ) * δ₁))
            + P * (3 * ((M : ℝ) ^ 2 * δ₁)) := by
          have hsub : ∑ i ∈ Finset.Icc (-(Ih : ℤ)) (Ih : ℤ),
              (if i = 0 ∨ i = h ∨ i = -h then (M : ℝ) ^ 2 * δ₁ else 0)
              ≤ 3 * ((M : ℝ) ^ 2 * δ₁) := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right (card_special_le Ih h) ?_
            positivity
          have := mul_le_mul_of_nonneg_left hsub hP0
          linarith
      _ = P * ((2 * Ih + 1) * ((M : ℝ) ^ 4 * δ₁ * δ₂ + (M : ℝ) * δ₁)
            + 3 * ((M : ℝ) ^ 2 * δ₁)) := by ring
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hA : (0 : ℝ) ≤ P * ((2 * Ih + 1) * ((M : ℝ) ^ 4 * δ₁ * δ₂ + (M : ℝ) * δ₁)
      + 3 * ((M : ℝ) ^ 2 * δ₁)) := by
    have h4 : (0 : ℝ) ≤ (M : ℝ) ^ 4 * δ₁ * δ₂ + (M : ℝ) * δ₁ := by positivity
    have h5 : (0 : ℝ) ≤ (2 * (Ih : ℝ) + 1) := by positivity
    have h6 : (0 : ℝ) ≤ 3 * ((M : ℝ) ^ 2 * δ₁) := by positivity
    have := mul_nonneg h5 h4
    exact mul_nonneg hP0 (by linarith)
  calc (((Finset.Icc (-(Kh : ℤ)) (Kh : ℤ)).erase 0).card : ℝ) *
        (P * ((2 * Ih + 1) * ((M : ℝ) ^ 4 * δ₁ * δ₂ + (M : ℝ) * δ₁) + 3 * ((M : ℝ) ^ 2 * δ₁)))
      ≤ (2 * Kh) * (P * ((2 * Ih + 1) * ((M : ℝ) ^ 4 * δ₁ * δ₂ + (M : ℝ) * δ₁)
          + 3 * ((M : ℝ) ^ 2 * δ₁))) := mul_le_mul_of_nonneg_right (card_erase_le Kh) hA
    _ = P * ((2 * Ih + 1) * (2 * Kh) * ((M : ℝ) ^ 4 * δ₁ * δ₂ + (M : ℝ) * δ₁)
          + 3 * (2 * Kh) * ((M : ℝ) ^ 2 * δ₁)) := by ring
    _ = C1 * ((M : ℝ) * (1 + Ih + Kh)) ^ ε *
          ((2 * Ih + 1) * (2 * Kh) * ((M : ℝ) ^ 4 * δ₁ * δ₂ + (M : ℝ) * δ₁)
            + 3 * (2 * Kh) * ((M : ℝ) ^ 2 * δ₁)) := by rw [hP, hR]

namespace Q2AssemblyAux

/-- The arithmetic of the last display of the (Q2) proof: with `δ₁ = 4X/W`, `δ₂ = X⁴/Q`,
`Ih ≤ K X²`, `Kh ≤ K`, `M ≤ 2A`, `K = W/Q` and `A² ≤ W`, the bracket of `q2_offdiag_count`
times `X/K` is at most `384 X⁸A⁴/Q² + 48 X⁴A/Q + 96 X²`. -/
lemma scale_bracket (A W Q X K : ℝ) (M Ih Kh : ℕ) (hA : 1 ≤ A) (hX : 1 ≤ X) (hK : 1 ≤ K)
    (hQ : 0 < Q) (hW : 0 < W) (hKW : K = W / Q) (hM : (M : ℝ) ≤ 2 * A)
    (hIh : (Ih : ℝ) ≤ K * X ^ 2) (hKh : (Kh : ℝ) ≤ K) (hAW : A ^ 2 ≤ W) :
    (X / K) * ((2 * Ih + 1) * (2 * Kh) *
        ((M : ℝ) ^ 4 * (4 * X / W) * (X ^ 4 / Q) + (M : ℝ) * (4 * X / W))
      + 3 * (2 * Kh) * ((M : ℝ) ^ 2 * (4 * X / W)))
      ≤ 384 * (X ^ 8 * A ^ 4 / Q ^ 2) + 48 * (X ^ 4 * A / Q) + 96 * X ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hK0 : 0 < K := by linarith
  have hA0 : 0 < A := by linarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  set δ₁ : ℝ := 4 * X / W with hδ₁def
  have hδ₁0 : 0 < δ₁ := by rw [hδ₁def]; positivity
  have hδ₂0 : 0 < X ^ 4 / Q := by positivity
  have hKX : 1 ≤ K * X ^ 2 := by nlinarith
  -- the three factors
  have f1 : 2 * (Ih : ℝ) + 1 ≤ 3 * (K * X ^ 2) := by linarith
  have f2 : 2 * (Kh : ℝ) ≤ 2 * K := by linarith
  have m4 : (M : ℝ) ^ 4 ≤ 16 * A ^ 4 := by
    have := pow_le_pow_left₀ hM0 hM 4
    nlinarith [this]
  have m2 : (M : ℝ) ^ 2 ≤ 4 * A ^ 2 := by
    have := pow_le_pow_left₀ hM0 hM 2
    nlinarith [this]
  -- bound the bracket
  have hbr : (2 * (Ih : ℝ) + 1) * (2 * Kh) *
        ((M : ℝ) ^ 4 * δ₁ * (X ^ 4 / Q) + (M : ℝ) * δ₁)
      + 3 * (2 * Kh) * ((M : ℝ) ^ 2 * δ₁)
      ≤ 3 * (K * X ^ 2) * (2 * K) * (16 * A ^ 4 * δ₁ * (X ^ 4 / Q) + 2 * A * δ₁)
        + 3 * (2 * K) * (4 * A ^ 2 * δ₁) := by
    have hin1 : (M : ℝ) ^ 4 * δ₁ * (X ^ 4 / Q) + (M : ℝ) * δ₁
        ≤ 16 * A ^ 4 * δ₁ * (X ^ 4 / Q) + 2 * A * δ₁ := by
      have a1 : (M : ℝ) ^ 4 * δ₁ * (X ^ 4 / Q) ≤ 16 * A ^ 4 * δ₁ * (X ^ 4 / Q) := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right m4 hδ₁0.le) hδ₂0.le
        linarith [this]
      have a2 : (M : ℝ) * δ₁ ≤ 2 * A * δ₁ := mul_le_mul_of_nonneg_right hM hδ₁0.le
      linarith
    have hin2 : (M : ℝ) ^ 2 * δ₁ ≤ 4 * A ^ 2 * δ₁ := mul_le_mul_of_nonneg_right m2 hδ₁0.le
    have hp1 : (0 : ℝ) ≤ 16 * A ^ 4 * δ₁ * (X ^ 4 / Q) + 2 * A * δ₁ := by positivity
    have hp2 : (0 : ℝ) ≤ (2 * (Ih : ℝ) + 1) * (2 * Kh) := by positivity
    have hfac : (2 * (Ih : ℝ) + 1) * (2 * Kh) ≤ 3 * (K * X ^ 2) * (2 * K) :=
      mul_le_mul f1 f2 (by positivity) (by positivity)
    calc (2 * (Ih : ℝ) + 1) * (2 * Kh) * ((M : ℝ) ^ 4 * δ₁ * (X ^ 4 / Q) + (M : ℝ) * δ₁)
          + 3 * (2 * Kh) * ((M : ℝ) ^ 2 * δ₁)
        ≤ (2 * (Ih : ℝ) + 1) * (2 * Kh) * (16 * A ^ 4 * δ₁ * (X ^ 4 / Q) + 2 * A * δ₁)
          + 3 * (2 * K) * (4 * A ^ 2 * δ₁) := by
          have b1 := mul_le_mul_of_nonneg_left hin1 hp2
          have b2 : 3 * (2 * (Kh : ℝ)) * ((M : ℝ) ^ 2 * δ₁) ≤ 3 * (2 * K) * (4 * A ^ 2 * δ₁) := by
            have c1 : 3 * (2 * (Kh : ℝ)) ≤ 3 * (2 * K) := by linarith
            have c2 : (0 : ℝ) ≤ 4 * A ^ 2 * δ₁ := by positivity
            have c3 : (0 : ℝ) ≤ 3 * (2 * (Kh : ℝ)) := by positivity
            exact mul_le_mul c1 hin2 (by positivity) (by positivity)
          linarith
      _ ≤ 3 * (K * X ^ 2) * (2 * K) * (16 * A ^ 4 * δ₁ * (X ^ 4 / Q) + 2 * A * δ₁)
          + 3 * (2 * K) * (4 * A ^ 2 * δ₁) := by
          have := mul_le_mul_of_nonneg_right hfac hp1
          linarith
  -- multiply by `X / K` and substitute the scales
  have hXK : (0 : ℝ) ≤ X / K := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbr hXK
  refine hmul.trans ?_
  have heq : (X / K) * (3 * (K * X ^ 2) * (2 * K) * (16 * A ^ 4 * δ₁ * (X ^ 4 / Q) + 2 * A * δ₁)
      + 3 * (2 * K) * (4 * A ^ 2 * δ₁))
      = 384 * (K * X ^ 8 * A ^ 4 / (W * Q)) + 48 * (K * X ^ 4 * A / W)
        + 96 * (A ^ 2 * X ^ 2 / W) := by
    rw [hδ₁def]
    field_simp
    ring
  rw [heq]
  -- `K/W = 1/Q`, and `A² ≤ W`
  have hKW' : K / W = 1 / Q := by rw [hKW]; field_simp
  have e1 : 384 * (K * X ^ 8 * A ^ 4 / (W * Q)) = 384 * (X ^ 8 * A ^ 4 / Q ^ 2) := by
    have : K * X ^ 8 * A ^ 4 / (W * Q) = (K / W) * (X ^ 8 * A ^ 4 / Q) := by
      field_simp
    rw [this, hKW']
    field_simp
  have e2 : 48 * (K * X ^ 4 * A / W) = 48 * (X ^ 4 * A / Q) := by
    have : K * X ^ 4 * A / W = (K / W) * (X ^ 4 * A) := by field_simp
    rw [this, hKW']
    field_simp
  have e3 : 96 * (A ^ 2 * X ^ 2 / W) ≤ 96 * X ^ 2 := by
    have hle : A ^ 2 * X ^ 2 / W ≤ X ^ 2 := by
      rw [div_le_iff₀ hW]
      nlinarith [sq_nonneg X, hAW]
    linarith
  rw [e1, e2]
  linarith

end Q2AssemblyAux

open Q2AssemblyAux in
/-- **(Q2), the weighted (Q3) count in the paper's scales** (`/tmp/final/P1.tex` ll. 2353–2358).
With `δ₁ = 4X/W`, `δ₂ = X⁴/Q` (the two margins of (Q3)), `|i| ≤ Ih ≤ K X²`, `0 < |h| ≤ Kh ≤ K`,
denominators `M ≤ 2A`, `K = W/Q`, `A² ≤ W` and `4X ≤ W`, `X⁴ ≤ Q` (so both margins are `≤ 1`),
the count of (Q3) weighted by the `X/K` of the Fourier expansion is
`≪_ε (2A(1 + KX² + K))^ε (X⁸A⁴/Q² + X⁴A/Q + X²)`,
which is the paper's `N^{O(ω)+o(1)}(A⁴/Q² + A/Q + 1)` for `X = N^ω`.

Rigor: proved in Lean (standard axioms). -/
theorem q2_offdiag_scaled (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A W Q X K : ℝ) (M Ih Kh : ℕ), 1 ≤ M → 1 ≤ A → 1 ≤ X → 1 ≤ K →
      0 < Q → 0 < W → K = W / Q → (M : ℝ) ≤ 2 * A → (Ih : ℝ) ≤ K * X ^ 2 → (Kh : ℝ) ≤ K →
      4 * X ≤ W → X ^ 4 ≤ Q → A ^ 2 ≤ W →
      (X / K) * ∑ h ∈ (Finset.Icc (-(Kh : ℤ)) (Kh : ℤ)).erase 0,
          ∑ i ∈ Finset.Icc (-(Ih : ℤ)) (Ih : ℤ),
            sigma4 M ![i, i + h, 0, h] (4 * X / W) (X ^ 4 / Q)
        ≤ C * ((2 * A) * (1 + K * X ^ 2 + K)) ^ ε *
            (X ^ 8 * A ^ 4 / Q ^ 2 + X ^ 4 * A / Q + X ^ 2) := by
  classical
  obtain ⟨C1, hC1, hcnt⟩ := q2_offdiag_count ε hε
  refine ⟨384 * C1, by positivity, ?_⟩
  intro A W Q X K M Ih Kh hM hA hX hK hQ hW hKW hMA hIh hKh hXW hXQ hAW
  have hX0 : 0 < X := by linarith
  have hK0 : 0 < K := by linarith
  have hA0 : 0 < A := by linarith
  have hδ₁0 : (0 : ℝ) ≤ 4 * X / W := by positivity
  have hδ₂0 : (0 : ℝ) ≤ X ^ 4 / Q := by positivity
  have hδ₁1 : 4 * X / W ≤ 1 := by rw [div_le_one hW]; linarith
  have hδ₂1 : X ^ 4 / Q ≤ 1 := by rw [div_le_one hQ]; linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hcount := hcnt M Ih Kh hM (4 * X / W) (X ^ 4 / Q) hδ₁0 hδ₂0 hδ₁1 hδ₂1
  have hXK : (0 : ℝ) ≤ X / K := by positivity
  -- the `ε`-power factor is monotone in the parameters
  have hpow : ((M : ℝ) * (1 + Ih + Kh)) ^ ε ≤ ((2 * A) * (1 + K * X ^ 2 + K)) ^ ε := by
    refine Real.rpow_le_rpow (by positivity) ?_ hε.le
    have h1 : (1 : ℝ) + Ih + Kh ≤ 1 + K * X ^ 2 + K := by linarith
    have h2 : (0 : ℝ) ≤ 1 + (Ih : ℝ) + Kh := by positivity
    exact mul_le_mul hMA h1 h2 (by linarith)
  have hpow0 : (0 : ℝ) ≤ ((M : ℝ) * (1 + Ih + Kh)) ^ ε := by positivity
  set Br : ℝ := (2 * Ih + 1) * (2 * Kh) *
      ((M : ℝ) ^ 4 * (4 * X / W) * (X ^ 4 / Q) + (M : ℝ) * (4 * X / W))
    + 3 * (2 * Kh) * ((M : ℝ) ^ 2 * (4 * X / W)) with hBrdef
  have hBr0 : 0 ≤ Br := by
    rw [hBrdef]
    have t1 : (0 : ℝ) ≤ (M : ℝ) ^ 4 * (4 * X / W) * (X ^ 4 / Q) + (M : ℝ) * (4 * X / W) := by
      positivity
    have t2 : (0 : ℝ) ≤ (2 * (Ih : ℝ) + 1) * (2 * Kh) := by positivity
    have t3 : (0 : ℝ) ≤ 3 * (2 * (Kh : ℝ)) * ((M : ℝ) ^ 2 * (4 * X / W)) := by positivity
    have := mul_nonneg t2 t1
    linarith
  have hscale := scale_bracket A W Q X K M Ih Kh hA hX hK hQ hW hKW hMA hIh hKh hAW
  set Tg : ℝ := X ^ 8 * A ^ 4 / Q ^ 2 + X ^ 4 * A / Q + X ^ 2 with hTg
  have hTg0 : 0 ≤ Tg := by rw [hTg]; positivity
  calc (X / K) * ∑ h ∈ (Finset.Icc (-(Kh : ℤ)) (Kh : ℤ)).erase 0,
        ∑ i ∈ Finset.Icc (-(Ih : ℤ)) (Ih : ℤ),
          sigma4 M ![i, i + h, 0, h] (4 * X / W) (X ^ 4 / Q)
      ≤ (X / K) * (C1 * ((M : ℝ) * (1 + Ih + Kh)) ^ ε * Br) :=
        mul_le_mul_of_nonneg_left (by rw [hBrdef]; exact hcount) hXK
    _ = C1 * ((M : ℝ) * (1 + Ih + Kh)) ^ ε * ((X / K) * Br) := by ring
    _ ≤ C1 * ((M : ℝ) * (1 + Ih + Kh)) ^ ε *
          (384 * (X ^ 8 * A ^ 4 / Q ^ 2) + 48 * (X ^ 4 * A / Q) + 96 * X ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hBrdef]
        exact hscale
    _ ≤ C1 * ((M : ℝ) * (1 + Ih + Kh)) ^ ε * (384 * Tg) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hTg]
        have p1 : (0 : ℝ) ≤ X ^ 8 * A ^ 4 / Q ^ 2 := by positivity
        have p2 : (0 : ℝ) ≤ X ^ 4 * A / Q := by positivity
        have p3 : (0 : ℝ) ≤ X ^ 2 := by positivity
        linarith
    _ ≤ C1 * ((2 * A) * (1 + K * X ^ 2 + K)) ^ ε * (384 * Tg) := by
        have hmono : C1 * ((M : ℝ) * (1 + Ih + Kh)) ^ ε
            ≤ C1 * ((2 * A) * (1 + K * X ^ 2 + K)) ^ ε :=
          mul_le_mul_of_nonneg_left hpow hC1.le
        exact mul_le_mul_of_nonneg_right hmono (by positivity)
    _ = 384 * C1 * ((2 * A) * (1 + K * X ^ 2 + K)) ^ ε * Tg := by ring

/-! ### From the nearest-integer distances of (Q3) to the four-divisor sets

Source: `/tmp/final/P1.tex`, proof of (Q2) in `thm:quarter`, "The four-divisor count"
(ll. 2341-2352): the conditions of (Q3), `0 < ‖U‖ ≤ 4X/W` and `‖i T + h Δ‖ ≤ X⁴/Q`, are read
as `u/L` and `v/L` with `L` the common denominator, which is what `fourSet` asks for.
-/

namespace Q2AssemblyAux

/-- A sum `∑ c j x j / a j` with every `a j` dividing `L` is `n / L` for an integer `n`.

Rigor: proved in Lean (standard axioms). -/
lemma exists_num (L : ℕ) (a : Fin 4 → ℕ) (hdvd : ∀ j, a j ∣ L) (ha : ∀ j, a j ≠ 0)
    (hL : L ≠ 0) (c : Fin 4 → ℤ) (x : Fin 4 → ℕ) :
    ∃ n : ℤ, (∑ j, (c j : ℚ) * x j / a j) = (n : ℚ) / L := by
  classical
  choose k hk using hdvd
  refine ⟨∑ j, c j * x j * (k j : ℤ), ?_⟩
  have hL' : ((L : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr hL
  rw [eq_div_iff hL', Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  have haj : ((a j : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (ha j)
  have hLj : ((L : ℚ)) = (a j : ℚ) * (k j : ℚ) := by exact_mod_cast congrArg (fun m : ℕ => (m : ℚ)) (hk j)
  rw [hLj]
  field_simp

/-- A rational `n / L` whose distance to the nearest integer is at most `δ` is `u / L + z`
with `u, z` integers and `|u| ≤ L δ`; and `u ≠ 0` unless the rational is an integer.

Rigor: proved in Lean (standard axioms). -/
lemma lift_of_dnint (L : ℕ) (hL : L ≠ 0) (r : ℚ) (n : ℤ) (hr : r = (n : ℚ) / L) (δ : ℝ)
    (hδ : Spec.dnint ((r : ℚ) : ℝ) ≤ δ) :
    ∃ u z : ℤ, |(u : ℝ)| ≤ (L : ℝ) * δ ∧ r = (u : ℚ) / L + z ∧
      (Spec.dnint ((r : ℚ) : ℝ) ≠ 0 → u ≠ 0) := by
  have hL' : ((L : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr hL
  have hLR : (0 : ℝ) < L := by
    have : 0 < L := Nat.pos_of_ne_zero hL
    exact_mod_cast this
  set z : ℤ := round ((r : ℚ) : ℝ) with hz
  refine ⟨n - L * z, z, ?_, ?_, ?_⟩
  · -- `|u| = L · dnint r`
    have hval : ((n - L * z : ℤ) : ℝ) = (L : ℝ) * (((r : ℚ) : ℝ) - z) := by
      have hrR : ((r : ℚ) : ℝ) = (n : ℝ) / L := by rw [hr]; push_cast; ring
      rw [hrR]
      push_cast
      field_simp
    rw [hval, abs_mul, abs_of_pos hLR]
    have : |((r : ℚ) : ℝ) - z| = Spec.dnint ((r : ℚ) : ℝ) := rfl
    rw [this]
    exact mul_le_mul_of_nonneg_left hδ hLR.le
  · push_cast
    rw [hr]
    field_simp
    ring
  · intro hne hu
    have hval : ((n - L * z : ℤ) : ℝ) = (L : ℝ) * (((r : ℚ) : ℝ) - z) := by
      have hrR : ((r : ℚ) : ℝ) = (n : ℝ) / L := by rw [hr]; push_cast; ring
      rw [hrR]
      push_cast
      field_simp
    rw [hu] at hval
    have h0 : ((r : ℚ) : ℝ) - z = 0 := by
      have := hval.symm
      simp only [Int.cast_zero] at this
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (ne_of_gt hLR)
      · exact h
    exact hne (by simpa [Spec.dnint, hz] using abs_eq_zero.mpr h0)

end Q2AssemblyAux

open FibreQ5Aux FourDivZeroAux Q2AssemblyAux in
/-- The conditions of (Q3) put a point into the four-divisor set: if the two rational sums
attached to `x` are at distance at most `δ₁`, `δ₂` from the integers and the first one is not
an integer, then `x ∈ fourSet a p δ₁ δ₂`.

Source: `/tmp/final/P1.tex`, proof of (Q2) in `thm:quarter`, ll. 2341-2352.

Rigor: proved in Lean (standard axioms). -/
theorem mem_fourSet_of_dnint (a : Fin 4 → ℕ) (p : Fin 4 → ℤ) (δ₁ δ₂ : ℝ)
    (ha : ∀ j, 1 ≤ a j) (x : Fin 4 → ℕ) (hx : ∀ j, x j < a j)
    (h1 : Spec.dnint (((∑ j, ((1 : ℤ) : ℚ) * x j / a j : ℚ) : ℝ)) ≤ δ₁)
    (h1ne : Spec.dnint (((∑ j, ((1 : ℤ) : ℚ) * x j / a j : ℚ) : ℝ)) ≠ 0)
    (h2 : Spec.dnint (((∑ j, (p j : ℚ) * x j / a j : ℚ) : ℝ)) ≤ δ₂) :
    x ∈ fourSet a p δ₁ δ₂ := by
  classical
  have ha0 : ∀ j, a j ≠ 0 := fun j => by have := ha j; omega
  have hL : Lc a ≠ 0 := FourDivZeroAux.Lc_ne_zero a ha
  have hdvd : ∀ j, a j ∣ Lc a := fun j => Finset.dvd_lcm (Finset.mem_univ j)
  obtain ⟨n₁, hn₁⟩ := exists_num (Lc a) a hdvd ha0 hL (fun _ => (1 : ℤ)) x
  obtain ⟨n₂, hn₂⟩ := exists_num (Lc a) a hdvd ha0 hL p x
  obtain ⟨u, z, hu1, hu2, hu3⟩ := lift_of_dnint (Lc a) hL _ n₁ hn₁ δ₁ h1
  obtain ⟨v, w, hv1, hv2, _⟩ := lift_of_dnint (Lc a) hL _ n₂ hn₂ δ₂ h2
  simp only [fourSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun j => hx j, u, v, z, w, hu3 h1ne, hu1, hv1, hu2, hv2⟩

end DigitSums.H1
