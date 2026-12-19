import Mathlib
import DigitSums.H1A.SignedOneBlocks
import DigitSums.H1A.GapLetterStrip
/-!
# Counting the blocks by zeros (`SignedOneCount`)

v4.3 ll. 1097–1105: "Grouping interior segments into width-`(1/log N)` strips in `v`: ... each
segment is adjacent to a zero with `Re ρ ≥ 1 - 2v - 2/log N` (each zero charged `O(1)` times), so
Montgomery's all-conductors bound gives ...".

* `block_witness` : `Y^{-d_j} ≤ Y^{-1/4} + e Σ_{ρ ∈ Z, |Im ρ - t_j| ≤ 4} m_ρ Y^{Re ρ - 1}`;
* `blocks_le_zeros` : `Σ_{j < 2N} Y^{-d_j} ≤ 2N Y^{-1/4} + 9e Σ_{ρ ∈ Z} m_ρ Y^{Re ρ - 1}`,
  `Z` = zeros of `L(s, χ*)` in `zbox χ* (N+5)` with `Re ρ ≥ 3/4`.
-/

namespace SignedOne

open Complex Set
open scoped Classical

noncomputable section

variable {k : ℕ}

lemma count_near (N : ℕ) (γ : ℝ) :
    ((Finset.range (2 * N)).filter (fun j => |γ - tb N j| ≤ 4)).card ≤ 9 := by
  set a : ℕ := ⌈γ + N - 4⌉₊ with ha
  have hsub : (Finset.range (2 * N)).filter (fun j => |γ - tb N j| ≤ 4) ⊆ Finset.Icc a (a + 8) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    have h1 := (abs_le.mp hj.2)
    unfold tb at h1
    constructor
    · apply Nat.ceil_le.mpr; linarith [h1.2]
    · have hc := Nat.le_ceil (γ + N - 4)
      have : (j : ℝ) ≤ a + 8 := by rw [ha]; linarith [h1.1]
      exact_mod_cast this
  calc _ ≤ (Finset.Icc a (a + 8)).card := Finset.card_le_card hsub
    _ = 9 := by simp; omega

/-- One block: a witness zero. -/
theorem block_witness (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (2 ^ k)) {T : ℝ}
    (hfin : (GapLetter.zbox χ.primitiveCharacter T).Finite) {Y : ℝ} (hY : 1 < Y) {t : ℝ}
    (ht : |t| + 4 ≤ T) :
    Y ^ (-dk χ t) ≤ Y ^ (-(1 / 4 : ℝ)) + Real.exp 1 *
      ∑ ρ ∈ (hfin.toFinset.filter (fun ρ => 3 / 4 ≤ ρ.re)).filter (fun ρ => |ρ.im - t| ≤ 4),
        (GapLetter.zmult χ.primitiveCharacter ρ : ℝ) * Y ^ (ρ.re - 1) := by
  have hY0 : 0 < Y := by linarith
  have hlY : 0 < Real.log Y := Real.log_pos hY
  have hS := zset_bdd hk χ t
  set m := sSup (zset χ t) with hm
  have hm34 : 3 / 4 ≤ m := le_csSup hS (mem_insert _ _)
  have hsum0 : 0 ≤ Real.exp 1 *
      ∑ ρ ∈ (hfin.toFinset.filter (fun ρ => 3 / 4 ≤ ρ.re)).filter (fun ρ => |ρ.im - t| ≤ 4),
        (GapLetter.zmult χ.primitiveCharacter ρ : ℝ) * Y ^ (ρ.re - 1) := by positivity
  rcases hm34.eq_or_lt with heq | hlt
  · have : dk χ t = 1 / 4 := by unfold dk; rw [← hm, ← heq]; norm_num
    rw [this]; linarith
  · set ε := min (m - 3 / 4) (1 / Real.log Y) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by positivity)
    obtain ⟨u, hu, hmu⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) (show m - ε < m by linarith)
    have hu34 : u ≠ 3 / 4 := by
      intro h; rw [h] at hmu
      have : ε ≤ m - 3 / 4 := min_le_left _ _
      linarith
    rcases hu with h | ⟨ρ, hρ0, hρ1, hρ2, rfl⟩
    · exact absurd h hu34
    obtain ⟨hρre, hzm⟩ := gχ_zero hk χ hρ0 (by linarith)
    have hmem : ρ ∈ (hfin.toFinset.filter (fun ρ => 3 / 4 ≤ ρ.re)).filter (fun ρ => |ρ.im - t| ≤ 4) := by
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨⟨by linarith, hρre, ?_, hzm⟩, hρ1⟩, hρ2⟩
      have := abs_sub_abs_le_abs_sub ρ.im t
      linarith [abs_sub_comm ρ.im t]
    have hdk : 1 - ρ.re - 1 / Real.log Y ≤ dk χ t := by
      unfold dk; rw [← hm]
      have : ε ≤ 1 / Real.log Y := min_le_right _ _
      linarith
    have hpow : Y ^ (-dk χ t) ≤ Real.exp 1 * Y ^ (ρ.re - 1) := by
      have h1 : Y ^ (-dk χ t) ≤ Y ^ (ρ.re - 1 + 1 / Real.log Y) :=
        Real.rpow_le_rpow_of_exponent_le hY.le (by linarith)
      rw [Real.rpow_add hY0] at h1
      have h2 : Y ^ (1 / Real.log Y) = Real.exp 1 := by
        rw [Real.rpow_def_of_pos hY0]; congr 1; field_simp
      rw [h2] at h1; linarith
    have hm1 : (1 : ℝ) ≤ GapLetter.zmult χ.primitiveCharacter ρ := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hzm
    have hsingle : Y ^ (ρ.re - 1) ≤
        ∑ ρ ∈ (hfin.toFinset.filter (fun ρ => 3 / 4 ≤ ρ.re)).filter (fun ρ => |ρ.im - t| ≤ 4),
          (GapLetter.zmult χ.primitiveCharacter ρ : ℝ) * Y ^ (ρ.re - 1) := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun ρ =>
        (GapLetter.zmult χ.primitiveCharacter ρ : ℝ) * Y ^ (ρ.re - 1)) (fun _ _ => by positivity) hmem)
      have : 0 ≤ Y ^ (ρ.re - 1) := by positivity
      nlinarith
    have : 0 ≤ Y ^ (-(1 / 4 : ℝ)) := by positivity
    nlinarith [Real.exp_pos 1]

/-- All blocks of one character. -/
theorem blocks_le_zeros (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (2 ^ k)) {N : ℕ}
    (hfin : (GapLetter.zbox χ.primitiveCharacter ((N : ℝ) + 5)).Finite) {Y : ℝ} (hY : 1 < Y) :
    ∑ j ∈ Finset.range (2 * N), Y ^ (-dk χ (tb N j)) ≤
      2 * N * Y ^ (-(1 / 4 : ℝ)) + 9 * Real.exp 1 *
        ∑ ρ ∈ hfin.toFinset.filter (fun ρ => 3 / 4 ≤ ρ.re),
          (GapLetter.zmult χ.primitiveCharacter ρ : ℝ) * Y ^ (ρ.re - 1) := by
  set Z := hfin.toFinset.filter (fun ρ => 3 / 4 ≤ ρ.re) with hZ
  set w : ℂ → ℝ := fun ρ => (GapLetter.zmult χ.primitiveCharacter ρ : ℝ) * Y ^ (ρ.re - 1) with hw
  have hw0 : ∀ ρ, 0 ≤ w ρ := fun ρ => by simp only [hw]; positivity
  have hY0 : 0 < Y := by linarith
  have hstep : ∀ j ∈ Finset.range (2 * N), Y ^ (-dk χ (tb N j)) ≤ Y ^ (-(1 / 4 : ℝ)) +
      Real.exp 1 * ∑ ρ ∈ Z, (if |ρ.im - tb N j| ≤ 4 then w ρ else 0) := by
    intro j hj
    have htb := tb_abs_le (N := N) (j := j) (by have := Finset.mem_range.mp hj; omega)
    have := block_witness hk χ hfin hY (t := tb N j) (by linarith)
    rw [Finset.sum_filter] at this
    exact this
  refine le_trans (Finset.sum_le_sum hstep) ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_comm]
  have hcnt : ∀ ρ ∈ Z, ∑ j ∈ Finset.range (2 * N), (if |ρ.im - tb N j| ≤ 4 then w ρ else 0) ≤
      9 * w ρ := by
    intro ρ _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc := count_near N ρ.im
    have : ((Finset.range (2 * N)).filter (fun j => |ρ.im - tb N j| ≤ 4)).card ≤ (9 : ℝ) := by
      exact_mod_cast hc
    exact mul_le_mul_of_nonneg_right this (hw0 ρ)
  have h2 : ∑ ρ ∈ Z, ∑ j ∈ Finset.range (2 * N), (if |ρ.im - tb N j| ≤ 4 then w ρ else 0) ≤
      9 * ∑ ρ ∈ Z, w ρ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hcnt
  push_cast
  have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
  nlinarith

end

end SignedOne

#print axioms SignedOne.blocks_le_zeros
