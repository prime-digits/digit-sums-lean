import Mathlib
import DigitSums.H1A.InternalSpecs
import DigitSums.H1A.Sampler
/-!
# Spacing lemma for `min(U, 1/‖x‖)` sums (Q9117 persist round, gap-node minor arcs)

`separated_sum_bound`: if the points `x_j` are pairwise `δ`-separated modulo 1
(`distInt (x_j - x_j') ≥ δ`), then
`∑_j min(U, 1/‖x_j‖) ≤ 2U + (2/δ) ∑_{k < M} 1/(k+1)`, with `M = ⌊1/(2δ)⌋ + 1`.
This is the counting core of the classical estimate
`∑_{h ≤ H} min(U, 1/‖hα‖) ≪ (H/v + 1)(U + v log v)` used for the Type I / Type II minor arcs
of Paper 1 v2 (frozen ll. 830–835). `distInt_add_int`, `distInt_le_abs` and `distInt_ratio_ge` are
the facts the block decomposition needs.
-/

namespace H1ASpacing

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs
open scoped BigOperators

noncomputable section

theorem distInt_le_abs_sub_int (y : ℝ) (z : ℤ) : distInt y ≤ |y - z| := round_le y z

theorem distInt_nonneg (y : ℝ) : 0 ≤ distInt y := abs_nonneg _

theorem distInt_le_half (y : ℝ) : distInt y ≤ 1 / 2 := abs_sub_round y

/-- `‖c/v‖ ≥ 1/v` when `v ∤ c`. -/
theorem distInt_ratio_ge {c : ℤ} {v : ℕ} (hv : 0 < v) (hdvd : ¬ (v : ℤ) ∣ c) :
    1 / (v : ℝ) ≤ distInt ((c : ℝ) / v) := by
  unfold distInt
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  set m := round ((c : ℝ) / v)
  have hne : c - v * m ≠ 0 := by
    intro h; apply hdvd; exact ⟨m, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((c - v * m : ℤ) : ℝ)| := by
    have := Int.one_le_abs hne; exact_mod_cast this
  have h2 : (c : ℝ) / v - m = ((c - v * m : ℤ) : ℝ) / v := by
    push_cast; field_simp
  rw [h2, abs_div, abs_of_pos hvR]
  exact div_le_div_of_nonneg_right h1 hvR.le

/-- **Separated points.** -/
theorem separated_sum_bound {ι : Type*} [DecidableEq ι] (J : Finset ι) (x : ι → ℝ)
    (δ U : ℝ) (hδ : 0 < δ) (hU : 0 ≤ U)
    (hsep : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → δ ≤ distInt (x j - x j')) :
    ∑ j ∈ J, min U (1 / distInt (x j)) ≤
      2 * U + (2 / δ) * ∑ k ∈ range (⌊1 / (2 * δ)⌋₊ + 1), 1 / ((k : ℝ) + 1) := by
  set M := ⌊1 / (2 * δ)⌋₊ + 1
  let d : ι → ℝ := fun j => distInt (x j)
  let kf : ι → ℕ := fun j => ⌊d j / δ⌋₊
  let r : ι → ℝ := fun j => x j - round (x j)
  let φ : ι → ℕ × Bool := fun j => (kf j, decide (0 ≤ r j))
  let g : ℕ → ℝ := fun k => if k = 0 then U else 1 / ((k : ℝ) * δ)
  have hd_nn : ∀ j, 0 ≤ d j := fun j => distInt_nonneg _
  have hfl_le : ∀ j, (kf j : ℝ) * δ ≤ d j := fun j => by
    have := Nat.floor_le (div_nonneg (hd_nn j) hδ.le)
    calc (kf j : ℝ) * δ ≤ d j / δ * δ := mul_le_mul_of_nonneg_right this hδ.le
      _ = d j := div_mul_cancel₀ _ hδ.ne'
  have hfl_lt : ∀ j, d j < ((kf j : ℝ) + 1) * δ := fun j => by
    have := Nat.lt_floor_add_one (d j / δ)
    calc d j = d j / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ < ((kf j : ℝ) + 1) * δ := mul_lt_mul_of_pos_right this hδ
  -- (1) pointwise bound
  have hpt : ∀ j, min U (1 / d j) ≤ g (kf j) := fun j => by
    by_cases hk : kf j = 0
    · simp only [g, hk, if_true]; exact min_le_left _ _
    · simp only [g, hk, if_false]
      have hkpos : (0 : ℝ) < (kf j : ℝ) * δ := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hk) hδ
      exact le_trans (min_le_right _ _) (one_div_le_one_div_of_le hkpos (hfl_le j))
  -- (2) injectivity
  have hinj : Set.InjOn φ J := by
    intro j hj j' hj' heq
    by_contra hne
    have hk : kf j = kf j' := congrArg Prod.fst heq
    have hs : decide (0 ≤ r j) = decide (0 ≤ r j') := congrArg Prod.snd heq
    have hdj : d j = |r j| := rfl
    have hdj' : d j' = |r j'| := rfl
    have hclose : |r j - r j'| < δ := by
      have a1 := hfl_le j; have a2 := hfl_lt j; have b1 := hfl_le j'; have b2 := hfl_lt j'
      rw [hk] at a1 a2
      by_cases h0 : 0 ≤ r j
      · have h0' : 0 ≤ r j' := by simpa [h0] using hs.symm
        rw [hdj, abs_of_nonneg h0] at a1 a2; rw [hdj', abs_of_nonneg h0'] at b1 b2
        rw [abs_lt]; constructor <;> nlinarith
      · have h0' : ¬ 0 ≤ r j' := by simpa [h0] using hs.symm
        push_neg at h0 h0'
        rw [hdj, abs_of_neg h0] at a1 a2; rw [hdj', abs_of_neg h0'] at b1 b2
        rw [abs_lt]; constructor <;> nlinarith
    have hfar := hsep j hj j' hj' hne
    have hle : distInt (x j - x j') ≤ |r j - r j'| := by
      have := distInt_le_abs_sub_int (x j - x j') (round (x j) - round (x j'))
      simp only [r]; push_cast at this ⊢
      calc distInt (x j - x j') ≤ |x j - x j' - ((round (x j) : ℝ) - round (x j'))| := this
        _ = |x j - round (x j) - (x j' - round (x j'))| := by ring_nf
    linarith
  -- (3) range of k
  have hkM : ∀ j, kf j < M := fun j => by
    have : d j / δ ≤ 1 / (2 * δ) := by
      rw [div_le_div_iff₀ hδ (by positivity)]
      have := distInt_le_half (x j); nlinarith
    have h2 := Nat.floor_le_floor this
    show ⌊d j / δ⌋₊ < ⌊1 / (2 * δ)⌋₊ + 1
    exact Nat.lt_succ_of_le h2
  -- (4) sum
  have hg_nn : ∀ k, 0 ≤ g k := fun k => by
    simp only [g]; split_ifs with hk0
    · exact hU
    · exact le_of_lt (one_div_pos.mpr (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hk0) hδ))
  calc ∑ j ∈ J, min U (1 / distInt (x j))
      ≤ ∑ j ∈ J, g (φ j).1 := sum_le_sum fun j _ => hpt j
    _ = ∑ p ∈ J.image φ, g p.1 := (sum_image (f := fun p => g p.1) hinj).symm
    _ ≤ ∑ p ∈ range M ×ˢ (univ : Finset Bool), g p.1 := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨j, _, rfl⟩ := mem_image.mp hp
          exact mem_product.mpr ⟨mem_range.mpr (hkM j), mem_univ _⟩
        · intro p _ _; exact hg_nn p.1
    _ = 2 * ∑ k ∈ range M, g k := by
        rw [sum_product, sum_comm]; simp [Fintype.sum_bool]; try ring
    _ ≤ 2 * U + (2 / δ) * ∑ k ∈ range M, 1 / ((k : ℝ) + 1) := by
        have hM1 : M = (M - 1) + 1 := by simp only [M]; omega
        rw [hM1, sum_range_succ']
        simp only [g, if_true, Nat.succ_ne_zero, if_false]
        have hsub : ∑ k ∈ range (M - 1), 1 / (((k + 1 : ℕ) : ℝ) * δ) ≤
            (1 / δ) * ∑ k ∈ range (M - 1 + 1), 1 / ((k : ℝ) + 1) := by
          rw [mul_sum]
          calc ∑ k ∈ range (M - 1), 1 / (((k + 1 : ℕ) : ℝ) * δ)
              = ∑ k ∈ range (M - 1), 1 / δ * (1 / ((k : ℝ) + 1)) := by
                refine sum_congr rfl fun k _ => ?_; push_cast; field_simp
            _ ≤ ∑ k ∈ range (M - 1 + 1), 1 / δ * (1 / ((k : ℝ) + 1)) := by
                apply sum_le_sum_of_subset_of_nonneg (by intro k hk; simp only [mem_range] at hk ⊢; omega)
                intro k _ _; positivity
        set B := ∑ k ∈ range (M - 1 + 1), 1 / ((k : ℝ) + 1)
        have e : 2 / δ * B = 2 * (1 / δ * B) := by ring
        linarith [hsub, e]

/-- **Separated points**, general weights `F ≤ U`, `F ≤ 1/‖x‖`. -/
theorem separated_sum_bound_gen {ι : Type*} [DecidableEq ι] (J : Finset ι) (x : ι → ℝ) (F : ι → ℝ)
    (δ U : ℝ) (hδ : 0 < δ) (hU : 0 ≤ U)
    (hF : ∀ j ∈ J, F j ≤ U ∧ (0 < distInt (x j) → F j ≤ 1 / distInt (x j)))
    (hsep : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → δ ≤ distInt (x j - x j')) :
    ∑ j ∈ J, F j ≤
      2 * U + (2 / δ) * ∑ k ∈ range (⌊1 / (2 * δ)⌋₊ + 1), 1 / ((k : ℝ) + 1) := by
  set M := ⌊1 / (2 * δ)⌋₊ + 1
  let d : ι → ℝ := fun j => distInt (x j)
  let kf : ι → ℕ := fun j => ⌊d j / δ⌋₊
  let r : ι → ℝ := fun j => x j - round (x j)
  let φ : ι → ℕ × Bool := fun j => (kf j, decide (0 ≤ r j))
  let g : ℕ → ℝ := fun k => if k = 0 then U else 1 / ((k : ℝ) * δ)
  have hd_nn : ∀ j, 0 ≤ d j := fun j => distInt_nonneg _
  have hfl_le : ∀ j, (kf j : ℝ) * δ ≤ d j := fun j => by
    have := Nat.floor_le (div_nonneg (hd_nn j) hδ.le)
    calc (kf j : ℝ) * δ ≤ d j / δ * δ := mul_le_mul_of_nonneg_right this hδ.le
      _ = d j := div_mul_cancel₀ _ hδ.ne'
  have hfl_lt : ∀ j, d j < ((kf j : ℝ) + 1) * δ := fun j => by
    have := Nat.lt_floor_add_one (d j / δ)
    calc d j = d j / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ < ((kf j : ℝ) + 1) * δ := mul_lt_mul_of_pos_right this hδ
  -- (1) pointwise bound
  have hpt : ∀ j ∈ J, F j ≤ g (kf j) := fun j hj => by
    by_cases hk : kf j = 0
    · simp only [g, hk, if_true]; exact (hF j hj).1
    · simp only [g, hk, if_false]
      have hkpos : (0 : ℝ) < (kf j : ℝ) * δ := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hk) hδ
      exact le_trans ((hF j hj).2 (lt_of_lt_of_le hkpos (hfl_le j)))
        (one_div_le_one_div_of_le hkpos (hfl_le j))
  -- (2) injectivity
  have hinj : Set.InjOn φ J := by
    intro j hj j' hj' heq
    by_contra hne
    have hk : kf j = kf j' := congrArg Prod.fst heq
    have hs : decide (0 ≤ r j) = decide (0 ≤ r j') := congrArg Prod.snd heq
    have hdj : d j = |r j| := rfl
    have hdj' : d j' = |r j'| := rfl
    have hclose : |r j - r j'| < δ := by
      have a1 := hfl_le j; have a2 := hfl_lt j; have b1 := hfl_le j'; have b2 := hfl_lt j'
      rw [hk] at a1 a2
      by_cases h0 : 0 ≤ r j
      · have h0' : 0 ≤ r j' := by simpa [h0] using hs.symm
        rw [hdj, abs_of_nonneg h0] at a1 a2; rw [hdj', abs_of_nonneg h0'] at b1 b2
        rw [abs_lt]; constructor <;> nlinarith
      · have h0' : ¬ 0 ≤ r j' := by simpa [h0] using hs.symm
        push_neg at h0 h0'
        rw [hdj, abs_of_neg h0] at a1 a2; rw [hdj', abs_of_neg h0'] at b1 b2
        rw [abs_lt]; constructor <;> nlinarith
    have hfar := hsep j hj j' hj' hne
    have hle : distInt (x j - x j') ≤ |r j - r j'| := by
      have := distInt_le_abs_sub_int (x j - x j') (round (x j) - round (x j'))
      simp only [r]; push_cast at this ⊢
      calc distInt (x j - x j') ≤ |x j - x j' - ((round (x j) : ℝ) - round (x j'))| := this
        _ = |x j - round (x j) - (x j' - round (x j'))| := by ring_nf
    linarith
  -- (3) range of k
  have hkM : ∀ j, kf j < M := fun j => by
    have : d j / δ ≤ 1 / (2 * δ) := by
      rw [div_le_div_iff₀ hδ (by positivity)]
      have := distInt_le_half (x j); nlinarith
    have h2 := Nat.floor_le_floor this
    show ⌊d j / δ⌋₊ < ⌊1 / (2 * δ)⌋₊ + 1
    exact Nat.lt_succ_of_le h2
  -- (4) sum
  have hg_nn : ∀ k, 0 ≤ g k := fun k => by
    simp only [g]; split_ifs with hk0
    · exact hU
    · exact le_of_lt (one_div_pos.mpr (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hk0) hδ))
  calc ∑ j ∈ J, F j
      ≤ ∑ j ∈ J, g (φ j).1 := sum_le_sum fun j hj => hpt j hj
    _ = ∑ p ∈ J.image φ, g p.1 := (sum_image (f := fun p => g p.1) hinj).symm
    _ ≤ ∑ p ∈ range M ×ˢ (univ : Finset Bool), g p.1 := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨j, _, rfl⟩ := mem_image.mp hp
          exact mem_product.mpr ⟨mem_range.mpr (hkM j), mem_univ _⟩
        · intro p _ _; exact hg_nn p.1
    _ = 2 * ∑ k ∈ range M, g k := by
        rw [sum_product, sum_comm]; simp [Fintype.sum_bool]; try ring
    _ ≤ 2 * U + (2 / δ) * ∑ k ∈ range M, 1 / ((k : ℝ) + 1) := by
        have hM1 : M = (M - 1) + 1 := by simp only [M]; omega
        rw [hM1, sum_range_succ']
        simp only [g, if_true, Nat.succ_ne_zero, if_false]
        have hsub : ∑ k ∈ range (M - 1), 1 / (((k + 1 : ℕ) : ℝ) * δ) ≤
            (1 / δ) * ∑ k ∈ range (M - 1 + 1), 1 / ((k : ℝ) + 1) := by
          rw [mul_sum]
          calc ∑ k ∈ range (M - 1), 1 / (((k + 1 : ℕ) : ℝ) * δ)
              = ∑ k ∈ range (M - 1), 1 / δ * (1 / ((k : ℝ) + 1)) := by
                refine sum_congr rfl fun k _ => ?_; push_cast; field_simp
            _ ≤ ∑ k ∈ range (M - 1 + 1), 1 / δ * (1 / ((k : ℝ) + 1)) := by
                apply sum_le_sum_of_subset_of_nonneg (by intro k hk; simp only [mem_range] at hk ⊢; omega)
                intro k _ _; positivity
        set B := ∑ k ∈ range (M - 1 + 1), 1 / ((k : ℝ) + 1)
        have e : 2 / δ * B = 2 * (1 / δ * B) := by ring
        linarith [hsub, e]

/-- **Separated points far from 0**: if also `‖x_j‖ ≥ δ`, the `2U` term disappears. -/
theorem separated_sum_bound_far {ι : Type*} [DecidableEq ι] (J : Finset ι) (x : ι → ℝ) (F : ι → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hfar : ∀ j ∈ J, δ ≤ distInt (x j))
    (hF : ∀ j ∈ J, 0 < distInt (x j) → F j ≤ 1 / distInt (x j))
    (hsep : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → δ ≤ distInt (x j - x j')) :
    ∑ j ∈ J, F j ≤
      2 * 0 + (2 / δ) * ∑ k ∈ range (⌊1 / (2 * δ)⌋₊ + 1), 1 / ((k : ℝ) + 1) := by
  set M := ⌊1 / (2 * δ)⌋₊ + 1
  let d : ι → ℝ := fun j => distInt (x j)
  let kf : ι → ℕ := fun j => ⌊d j / δ⌋₊
  let r : ι → ℝ := fun j => x j - round (x j)
  let φ : ι → ℕ × Bool := fun j => (kf j, decide (0 ≤ r j))
  let g : ℕ → ℝ := fun k => if k = 0 then 0 else 1 / ((k : ℝ) * δ)
  have hd_nn : ∀ j, 0 ≤ d j := fun j => distInt_nonneg _
  have hfl_le : ∀ j, (kf j : ℝ) * δ ≤ d j := fun j => by
    have := Nat.floor_le (div_nonneg (hd_nn j) hδ.le)
    calc (kf j : ℝ) * δ ≤ d j / δ * δ := mul_le_mul_of_nonneg_right this hδ.le
      _ = d j := div_mul_cancel₀ _ hδ.ne'
  have hfl_lt : ∀ j, d j < ((kf j : ℝ) + 1) * δ := fun j => by
    have := Nat.lt_floor_add_one (d j / δ)
    calc d j = d j / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ < ((kf j : ℝ) + 1) * δ := mul_lt_mul_of_pos_right this hδ
  -- (1) pointwise bound
  have hpt : ∀ j ∈ J, F j ≤ g (kf j) := fun j hj => by
    by_cases hk : kf j = 0
    · exfalso
      have h1 : 1 ≤ d j / δ := (one_le_div hδ).mpr (hfar j hj)
      have h2 : 1 ≤ ⌊d j / δ⌋₊ := Nat.le_floor (by exact_mod_cast h1)
      simp only [kf] at hk; omega
    · simp only [g, hk, if_false]
      have hkpos : (0 : ℝ) < (kf j : ℝ) * δ := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hk) hδ
      exact le_trans ((hF j hj) (lt_of_lt_of_le hkpos (hfl_le j)))
        (one_div_le_one_div_of_le hkpos (hfl_le j))
  -- (2) injectivity
  have hinj : Set.InjOn φ J := by
    intro j hj j' hj' heq
    by_contra hne
    have hk : kf j = kf j' := congrArg Prod.fst heq
    have hs : decide (0 ≤ r j) = decide (0 ≤ r j') := congrArg Prod.snd heq
    have hdj : d j = |r j| := rfl
    have hdj' : d j' = |r j'| := rfl
    have hclose : |r j - r j'| < δ := by
      have a1 := hfl_le j; have a2 := hfl_lt j; have b1 := hfl_le j'; have b2 := hfl_lt j'
      rw [hk] at a1 a2
      by_cases h0 : 0 ≤ r j
      · have h0' : 0 ≤ r j' := by simpa [h0] using hs.symm
        rw [hdj, abs_of_nonneg h0] at a1 a2; rw [hdj', abs_of_nonneg h0'] at b1 b2
        rw [abs_lt]; constructor <;> nlinarith
      · have h0' : ¬ 0 ≤ r j' := by simpa [h0] using hs.symm
        push_neg at h0 h0'
        rw [hdj, abs_of_neg h0] at a1 a2; rw [hdj', abs_of_neg h0'] at b1 b2
        rw [abs_lt]; constructor <;> nlinarith
    have hfar := hsep j hj j' hj' hne
    have hle : distInt (x j - x j') ≤ |r j - r j'| := by
      have := distInt_le_abs_sub_int (x j - x j') (round (x j) - round (x j'))
      simp only [r]; push_cast at this ⊢
      calc distInt (x j - x j') ≤ |x j - x j' - ((round (x j) : ℝ) - round (x j'))| := this
        _ = |x j - round (x j) - (x j' - round (x j'))| := by ring_nf
    linarith
  -- (3) range of k
  have hkM : ∀ j, kf j < M := fun j => by
    have : d j / δ ≤ 1 / (2 * δ) := by
      rw [div_le_div_iff₀ hδ (by positivity)]
      have := distInt_le_half (x j); nlinarith
    have h2 := Nat.floor_le_floor this
    show ⌊d j / δ⌋₊ < ⌊1 / (2 * δ)⌋₊ + 1
    exact Nat.lt_succ_of_le h2
  -- (4) sum
  have hg_nn : ∀ k, 0 ≤ g k := fun k => by
    simp only [g]; split_ifs with hk0
    · exact le_rfl
    · exact le_of_lt (one_div_pos.mpr (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hk0) hδ))
  calc ∑ j ∈ J, F j
      ≤ ∑ j ∈ J, g (φ j).1 := sum_le_sum fun j hj => hpt j hj
    _ = ∑ p ∈ J.image φ, g p.1 := (sum_image (f := fun p => g p.1) hinj).symm
    _ ≤ ∑ p ∈ range M ×ˢ (univ : Finset Bool), g p.1 := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨j, _, rfl⟩ := mem_image.mp hp
          exact mem_product.mpr ⟨mem_range.mpr (hkM j), mem_univ _⟩
        · intro p _ _; exact hg_nn p.1
    _ = 2 * ∑ k ∈ range M, g k := by
        rw [sum_product, sum_comm]; simp [Fintype.sum_bool]; try ring
    _ ≤ 2 * 0 + (2 / δ) * ∑ k ∈ range M, 1 / ((k : ℝ) + 1) := by
        have hM1 : M = (M - 1) + 1 := by simp only [M]; omega
        rw [hM1, sum_range_succ']
        simp only [g, if_true, Nat.succ_ne_zero, if_false]
        have hsub : ∑ k ∈ range (M - 1), 1 / (((k + 1 : ℕ) : ℝ) * δ) ≤
            (1 / δ) * ∑ k ∈ range (M - 1 + 1), 1 / ((k : ℝ) + 1) := by
          rw [mul_sum]
          calc ∑ k ∈ range (M - 1), 1 / (((k + 1 : ℕ) : ℝ) * δ)
              = ∑ k ∈ range (M - 1), 1 / δ * (1 / ((k : ℝ) + 1)) := by
                refine sum_congr rfl fun k _ => ?_; push_cast; field_simp
            _ ≤ ∑ k ∈ range (M - 1 + 1), 1 / δ * (1 / ((k : ℝ) + 1)) := by
                apply sum_le_sum_of_subset_of_nonneg (by intro k hk; simp only [mem_range] at hk ⊢; omega)
                intro k _ _; positivity
        set B := ∑ k ∈ range (M - 1 + 1), 1 / ((k : ℝ) + 1)
        have e : 2 / δ * B = 2 * (1 / δ * B) := by ring
        linarith [hsub, e]

/-- `‖x‖ ≤ ‖x + y‖ + |y|`. -/
theorem distInt_le_add (x y : ℝ) : distInt x ≤ distInt (x + y) + |y| := by
  have h := distInt_le_abs_sub_int x (round (x + y))
  calc distInt x ≤ |x - round (x + y)| := h
    _ = |(x + y - round (x + y)) - y| := by ring_nf
    _ ≤ |x + y - round (x + y)| + |y| := abs_sub _ _
    _ = distInt (x + y) + |y| := rfl

/-- **Minor-arc spacing lemma.** If `|α - a/v| ≤ 1/v²` with `gcd(a, v) = 1`, `v ≥ 2`, then
`∑_{1 ≤ h ≤ H} min(U, 1/‖hα‖) ≤ (H/w + 1) (2U + 4v ∑_{k ≤ v} 1/(k+1))`, `w = ⌊v/2⌋`. -/
theorem min_sum_dirichlet (α : ℝ) (a : ℤ) (v : ℕ) (hv : 2 ≤ v)
    (hcop : IsCoprime a (v : ℤ)) (happ : |α - a / v| ≤ 1 / (v : ℝ) ^ 2)
    (U : ℝ) (hU : 0 ≤ U) (H : ℕ) :
    ∑ h ∈ Icc 1 H, min U (1 / distInt ((h : ℝ) * α)) ≤
      ((H / (v / 2) : ℕ) + 1 : ℝ) *
        (2 * U + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)) := by
  set w := v / 2 with hw
  have hw1 : 1 ≤ w := by omega
  have hvR : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  -- fibers of t(h) = (h - 1) / w
  have hmaps : ∀ h ∈ Icc 1 H, (h - 1) / w ∈ range (H / w + 1) := by
    intro h hh
    have := (mem_Icc.mp hh).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hblock : ∀ t ∈ range (H / w + 1),
      ∑ h ∈ (Icc 1 H).filter (fun h => (h - 1) / w = t), min U (1 / distInt ((h : ℝ) * α)) ≤
        2 * U + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1) := by
    intro t _
    have hδ : (0 : ℝ) < 1 / (2 * v) := by positivity
    have hsep : ∀ h ∈ (Icc 1 H).filter (fun h => (h - 1) / w = t),
        ∀ h' ∈ (Icc 1 H).filter (fun h => (h - 1) / w = t), h ≠ h' →
          1 / (2 * (v : ℝ)) ≤ distInt ((h : ℝ) * α - (h' : ℝ) * α) := by
      intro h hh h' hh' hne
      have ht := (mem_filter.mp hh).2; have ht' := (mem_filter.mp hh').2
      have h1 := (mem_Icc.mp (mem_filter.mp hh).1).1; have h1' := (mem_Icc.mp (mem_filter.mp hh').1).1
      -- |h - h'| < w ≤ v/2
      have hdiff : ((h : ℤ) - h').natAbs < w := by
        have a1 := Nat.div_mul_le_self (h - 1) w
        have a2 := Nat.lt_div_mul_add (a := h - 1) (show 0 < w by omega)
        have b1 := Nat.div_mul_le_self (h' - 1) w
        have b2 := Nat.lt_div_mul_add (a := h' - 1) (show 0 < w by omega)
        rw [ht] at a1 a2; rw [ht'] at b1 b2
        omega
      set c : ℤ := (h : ℤ) - h'
      have hc0 : c ≠ 0 := by intro hc; apply hne; omega
      have hcv : c.natAbs < v := by omega
      have hndvd : ¬ (v : ℤ) ∣ c * a := by
        intro hd
        have hdc : (v : ℤ) ∣ c := (hcop.symm.dvd_of_dvd_mul_right hd)
        have := Int.natAbs_le_of_dvd_ne_zero hdc hc0
        simp at this; omega
      have hbase := distInt_ratio_ge (c := c * a) (show 0 < v by omega) hndvd
      have hpert : |(c : ℝ) * (α - a / v)| ≤ 1 / (2 * v) := by
        rw [abs_mul]
        have hcR : |(c : ℝ)| ≤ (v : ℝ) / 2 := by
          have : (c.natAbs : ℝ) < w := by exact_mod_cast hdiff
          have hw2 : (w : ℝ) ≤ (v : ℝ) / 2 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]; exact_mod_cast (show w * 2 ≤ v by omega)
          have e : |(c : ℝ)| = ((c.natAbs : ℕ) : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
          rw [e]; linarith
        calc |(c : ℝ)| * |α - a / v| ≤ (v / 2) * (1 / v ^ 2) :=
              mul_le_mul hcR happ (abs_nonneg _) (by positivity)
          _ = 1 / (2 * v) := by field_simp; try ring
      have hsplit : (h : ℝ) * α - (h' : ℝ) * α = ((c * a : ℤ) : ℝ) / v + (c : ℝ) * (α - a / v) := by
        simp only [c]; push_cast; field_simp; ring
      have := distInt_le_add (((c * a : ℤ) : ℝ) / v) ((c : ℝ) * (α - a / v))
      rw [← hsplit] at this
      have e : 1 / (v : ℝ) - 1 / (2 * v) = 1 / (2 * v) := by field_simp; ring
      linarith
    have hb := separated_sum_bound ((Icc 1 H).filter (fun h => (h - 1) / w = t))
      (fun h => (h : ℝ) * α) (1 / (2 * v)) U hδ hU hsep
    have hM : ⌊1 / (2 * (1 / (2 * (v : ℝ))))⌋₊ + 1 = v + 1 := by
      have : 1 / (2 * (1 / (2 * (v : ℝ)))) = v := by field_simp
      rw [this, Nat.floor_natCast]
    rw [hM] at hb
    have e2 : 2 / (1 / (2 * (v : ℝ))) = 4 * v := by field_simp; ring
    rw [e2] at hb
    exact hb
  calc ∑ t ∈ range (H / w + 1), ∑ h ∈ (Icc 1 H).filter (fun h => (h - 1) / w = t),
        min U (1 / distInt ((h : ℝ) * α))
      ≤ ∑ _t ∈ range (H / w + 1), (2 * U + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)) :=
        sum_le_sum hblock
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- **Minor-arc spacing lemma.** If `|α - a/v| ≤ 1/v²` with `gcd(a, v) = 1`, `v ≥ 2`, then
`∑_{1 ≤ h ≤ H} min(U, 1/‖hα‖) ≤ (H/w + 1) (2U + 4v ∑_{k ≤ v} 1/(k+1))`, `w = ⌊v/2⌋`. -/
theorem min_sum_dirichlet_gen (α : ℝ) (a : ℤ) (v : ℕ) (hv : 2 ≤ v)
    (hcop : IsCoprime a (v : ℤ)) (happ : |α - a / v| ≤ 1 / (v : ℝ) ^ 2)
    (U : ℝ) (hU : 0 ≤ U) (H : ℕ) (F : ℕ → ℝ)
    (hF : ∀ h ∈ Icc 1 H, F h ≤ U ∧
      (0 < distInt ((h : ℝ) * α) → F h ≤ 1 / distInt ((h : ℝ) * α))) :
    ∑ h ∈ Icc 1 H, F h ≤
      ((H / (v / 2) : ℕ) + 1 : ℝ) *
        (2 * U + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)) := by
  set w := v / 2 with hw
  have hw1 : 1 ≤ w := by omega
  have hvR : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  -- fibers of t(h) = (h - 1) / w
  have hmaps : ∀ h ∈ Icc 1 H, (h - 1) / w ∈ range (H / w + 1) := by
    intro h hh
    have := (mem_Icc.mp hh).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hblock : ∀ t ∈ range (H / w + 1),
      ∑ h ∈ (Icc 1 H).filter (fun h => (h - 1) / w = t), F h ≤
        2 * U + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1) := by
    intro t _
    have hδ : (0 : ℝ) < 1 / (2 * v) := by positivity
    have hsep : ∀ h ∈ (Icc 1 H).filter (fun h => (h - 1) / w = t),
        ∀ h' ∈ (Icc 1 H).filter (fun h => (h - 1) / w = t), h ≠ h' →
          1 / (2 * (v : ℝ)) ≤ distInt ((h : ℝ) * α - (h' : ℝ) * α) := by
      intro h hh h' hh' hne
      have ht := (mem_filter.mp hh).2; have ht' := (mem_filter.mp hh').2
      have h1 := (mem_Icc.mp (mem_filter.mp hh).1).1; have h1' := (mem_Icc.mp (mem_filter.mp hh').1).1
      -- |h - h'| < w ≤ v/2
      have hdiff : ((h : ℤ) - h').natAbs < w := by
        have a1 := Nat.div_mul_le_self (h - 1) w
        have a2 := Nat.lt_div_mul_add (a := h - 1) (show 0 < w by omega)
        have b1 := Nat.div_mul_le_self (h' - 1) w
        have b2 := Nat.lt_div_mul_add (a := h' - 1) (show 0 < w by omega)
        rw [ht] at a1 a2; rw [ht'] at b1 b2
        omega
      set c : ℤ := (h : ℤ) - h'
      have hc0 : c ≠ 0 := by intro hc; apply hne; omega
      have hcv : c.natAbs < v := by omega
      have hndvd : ¬ (v : ℤ) ∣ c * a := by
        intro hd
        have hdc : (v : ℤ) ∣ c := (hcop.symm.dvd_of_dvd_mul_right hd)
        have := Int.natAbs_le_of_dvd_ne_zero hdc hc0
        simp at this; omega
      have hbase := distInt_ratio_ge (c := c * a) (show 0 < v by omega) hndvd
      have hpert : |(c : ℝ) * (α - a / v)| ≤ 1 / (2 * v) := by
        rw [abs_mul]
        have hcR : |(c : ℝ)| ≤ (v : ℝ) / 2 := by
          have : (c.natAbs : ℝ) < w := by exact_mod_cast hdiff
          have hw2 : (w : ℝ) ≤ (v : ℝ) / 2 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]; exact_mod_cast (show w * 2 ≤ v by omega)
          have e : |(c : ℝ)| = ((c.natAbs : ℕ) : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
          rw [e]; linarith
        calc |(c : ℝ)| * |α - a / v| ≤ (v / 2) * (1 / v ^ 2) :=
              mul_le_mul hcR happ (abs_nonneg _) (by positivity)
          _ = 1 / (2 * v) := by field_simp; try ring
      have hsplit : (h : ℝ) * α - (h' : ℝ) * α = ((c * a : ℤ) : ℝ) / v + (c : ℝ) * (α - a / v) := by
        simp only [c]; push_cast; field_simp; ring
      have := distInt_le_add (((c * a : ℤ) : ℝ) / v) ((c : ℝ) * (α - a / v))
      rw [← hsplit] at this
      have e : 1 / (v : ℝ) - 1 / (2 * v) = 1 / (2 * v) := by field_simp; ring
      linarith
    have hb := separated_sum_bound_gen ((Icc 1 H).filter (fun h => (h - 1) / w = t))
      (fun h => (h : ℝ) * α) F (1 / (2 * v)) U hδ hU
      (fun h hh => hF h (mem_filter.mp hh).1) hsep
    have hM : ⌊1 / (2 * (1 / (2 * (v : ℝ))))⌋₊ + 1 = v + 1 := by
      have : 1 / (2 * (1 / (2 * (v : ℝ)))) = v := by field_simp
      rw [this, Nat.floor_natCast]
    rw [hM] at hb
    have e2 : 2 / (1 / (2 * (v : ℝ))) = 4 * v := by field_simp; ring
    rw [e2] at hb
    exact hb
  calc ∑ t ∈ range (H / w + 1), ∑ h ∈ (Icc 1 H).filter (fun h => (h - 1) / w = t), F h
      ≤ ∑ _t ∈ range (H / w + 1), (2 * U + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)) :=
        sum_le_sum hblock
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- **Type I minor arcs, linear phase.** For `|α - a/v| ≤ 1/v²`, `gcd(a,v) = 1`, `v ≥ 2`:
`∑_{1 ≤ h ≤ H} ‖∑_{k < L} e(k h α)‖ ≤ (H/⌊v/2⌋ + 1)(2L + 4v ∑_{k ≤ v} 1/(k+1))`. -/
theorem typeI_linear_minor (α : ℝ) (a : ℤ) (v : ℕ) (hv : 2 ≤ v)
    (hcop : IsCoprime a (v : ℤ)) (happ : |α - a / v| ≤ 1 / (v : ℝ) ^ 2) (H L : ℕ) :
    ∑ h ∈ Icc 1 H, ‖∑ k ∈ range L, eC ((k : ℝ) * ((h : ℝ) * α))‖ ≤
      ((H / (v / 2) : ℕ) + 1 : ℝ) *
        (2 * L + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)) := by
  refine min_sum_dirichlet_gen α a v hv hcop happ L (Nat.cast_nonneg L) H _ ?_
  intro h _
  have hg := D40dSampler.geom_sum_eC_bound L ((h : ℝ) * α)
  refine ⟨hg.1, fun hpos => ?_⟩
  refine le_trans (hg.2 hpos.ne') ?_
  rw [div_le_div_iff₀ (by positivity) hpos]; linarith

end

end H1ASpacing

#print axioms H1ASpacing.separated_sum_bound
#print axioms H1ASpacing.distInt_ratio_ge
#print axioms H1ASpacing.min_sum_dirichlet
#print axioms H1ASpacing.typeI_linear_minor
