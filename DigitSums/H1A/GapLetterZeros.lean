import Mathlib
import DigitSums.H1A.GapLetterInputs
/-!
# Zeros in a box: finiteness, count, and the explicit-formula zero sum

* `zbox ψ T`: zeros `ρ` of `L(s, ψ)` (positive multiplicity) with `0 < Re ρ < 1`, `|Im ρ| ≤ T`.
* `zbox_count`: from the accepted `RvM_LocalCount`, `zbox ψ T` is finite and has total
  multiplicity `≤ (2T + 1) C log(d(T + 2))` (`ψ` primitive of level `d`).
* `zeroTerm_eq_sum`: MV 12.12's `Σ_{ρ, |γ| ≤ T} x^ρ/ρ` (a `tsum` over `ℂ`) is the finite sum over
  `zbox`.
* `zeroTerm_diff_le`: `‖Σ_ρ ((x+y)^ρ − x^ρ)/ρ‖ ≤ y Σ_ρ m_ρ x^{β−1}` for `x ≥ 1`, `y ≥ 0`.
-/

namespace GapLetter

open Complex
open scoped Classical

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

/-- Zeros of `L(s, ψ)` in the critical strip with `|Im ρ| ≤ T`. -/
def zbox {d : ℕ} (ψ : DirichletCharacter ℂ d) (T : ℝ) : Set ℂ :=
  {ρ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ zmult ψ ρ ≠ 0}

theorem zmult_eq_mult {d : ℕ} [NeZero d] (ψ : DirichletCharacter ℂ d) (ρ : ℂ) :
    zmult ψ ρ = H4P.HL.D.Case1.mult ψ ρ := by
  unfold zmult H4P.HL.D.Inputs.MV07.zeroMult H4P.HL.D.Case1.mult analyticOrderNatAt
  simp [NeZero.ne d]

/-- Window covering: every `γ ∈ [−T, T]` is within `1` of `−T + i` for `i = ⌊γ + T⌋`. -/
theorem window_cover {T γ : ℝ} (hT : 0 ≤ T) (hγ : |γ| ≤ T) :
    ⌊γ + T⌋₊ ∈ Finset.range (⌊2 * T⌋₊ + 1) ∧ |γ - (-T + (⌊γ + T⌋₊ : ℝ))| < 1 := by
  have h0 : 0 ≤ γ + T := by linarith [neg_abs_le γ]
  refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith [le_abs_self γ]))), ?_⟩
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (γ + T)
  rw [abs_lt]; constructor <;> linarith

theorem window_abs_le {T : ℝ} (hT : 0 ≤ T) {i : ℕ} (hi : i ∈ Finset.range (⌊2 * T⌋₊ + 1)) :
    |(-T + (i : ℝ))| ≤ T := by
  have hi' : (i : ℝ) ≤ 2 * T := by
    have := Finset.mem_range.mp hi
    have h := Nat.floor_le (show 0 ≤ 2 * T by linarith)
    have : (i : ℝ) ≤ (⌊2 * T⌋₊ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp this
    linarith
  rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

/-- **Finiteness and count of zeros in the box** (from `RvM_LocalCount`). -/
theorem zbox_count (hR : H4P.HL.D.Case1.Inputs.RvM_LocalCount) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ T : ℝ, 0 ≤ T → ∃ hfin : (zbox ψ T).Finite,
        ∑ ρ ∈ hfin.toFinset, (zmult ψ ρ : ℝ) ≤ (2 * T + 1) * C * Real.log (d * (T + 2)) := by
  obtain ⟨C, hC⟩ := hR
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro d _ ψ hprim T hT
  set W : ℕ → Set ℂ := fun i =>
    {ρ | ρ ∈ H4P.HL.D.Case1.NTZ ψ ∧ |ρ.im - (-T + (i : ℝ))| < 1} with hW
  have hWfin : ∀ i, (W i).Finite := fun i => (hC d ψ hprim (-T + i)).1
  have hsub : zbox ψ T ⊆ ⋃ i ∈ Finset.range (⌊2 * T⌋₊ + 1), W i := by
    intro ρ hρ
    obtain ⟨h1, h2, h3, h4⟩ := hρ
    obtain ⟨hi, hwin⟩ := window_cover hT h3
    refine Set.mem_biUnion hi ⟨⟨h1, h2, zero_of_zmult_ne h4⟩, hwin⟩
  have hfin : (zbox ψ T).Finite :=
    Set.Finite.subset (Set.Finite.biUnion (Finset.range _).finite_toSet fun i _ => hWfin i) hsub
  refine ⟨hfin, ?_⟩
  have hlog : 0 ≤ Real.log (d * (T + 2)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    nlinarith
  -- each window
  have hwin : ∀ i ∈ Finset.range (⌊2 * T⌋₊ + 1),
      ∑ ρ ∈ (hWfin i).toFinset, (zmult ψ ρ : ℝ) ≤ max C 0 * Real.log (d * (T + 2)) := by
    intro i hi
    have h := (hC d ψ hprim (-T + i)).2
    rw [finsum_mem_eq_finite_toFinset_sum _ (hWfin i)] at h
    have e : ∑ ρ ∈ (hWfin i).toFinset, (zmult ψ ρ : ℝ) =
        ∑ ρ ∈ (hWfin i).toFinset, (H4P.HL.D.Case1.mult ψ ρ : ℝ) := by
      refine Finset.sum_congr rfl fun ρ _ => ?_; rw [zmult_eq_mult]
    rw [e]
    refine le_trans h ?_
    have hab := window_abs_le hT hi
    have hl1 : Real.log (d * (|(-T + (i : ℝ))| + 2)) ≤ Real.log (d * (T + 2)) := by
      have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
      apply Real.log_le_log (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) hdpos.le
    have hl0 : 0 ≤ Real.log (d * (|(-T + (i : ℝ))| + 2)) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
      nlinarith [abs_nonneg (-T + (i : ℝ))]
    calc C * Real.log (d * (|(-T + (i : ℝ))| + 2))
        ≤ max C 0 * Real.log (d * (|(-T + (i : ℝ))| + 2)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hl0
      _ ≤ max C 0 * Real.log (d * (T + 2)) :=
          mul_le_mul_of_nonneg_left hl1 (le_max_right _ _)
  -- sum over the box ≤ sum over windows
  have hcov : ∀ ρ ∈ hfin.toFinset, (zmult ψ ρ : ℝ) ≤
      ∑ i ∈ Finset.range (⌊2 * T⌋₊ + 1), if ρ ∈ W i then (zmult ψ ρ : ℝ) else 0 := by
    intro ρ hρ
    have hρ' := (Set.Finite.mem_toFinset hfin).mp hρ
    obtain ⟨i, hi, hiW⟩ := Set.mem_iUnion₂.mp (hsub hρ')
    calc (zmult ψ ρ : ℝ) = if ρ ∈ W i then (zmult ψ ρ : ℝ) else 0 := by simp [hiW]
      _ ≤ _ := Finset.single_le_sum (f := fun i => if ρ ∈ W i then (zmult ψ ρ : ℝ) else 0)
          (fun j _ => by split_ifs <;> positivity) hi
  calc ∑ ρ ∈ hfin.toFinset, (zmult ψ ρ : ℝ)
      ≤ ∑ ρ ∈ hfin.toFinset, ∑ i ∈ Finset.range (⌊2 * T⌋₊ + 1),
          (if ρ ∈ W i then (zmult ψ ρ : ℝ) else 0) := Finset.sum_le_sum hcov
    _ = ∑ i ∈ Finset.range (⌊2 * T⌋₊ + 1), ∑ ρ ∈ hfin.toFinset,
          (if ρ ∈ W i then (zmult ψ ρ : ℝ) else 0) := Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.range (⌊2 * T⌋₊ + 1), ∑ ρ ∈ (hWfin i).toFinset, (zmult ψ ρ : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro ρ hρ
          rw [Finset.mem_filter] at hρ
          exact (Set.Finite.mem_toFinset _).mpr hρ.2
        · intro _ _ _; positivity
    _ ≤ ∑ i ∈ Finset.range (⌊2 * T⌋₊ + 1), max C 0 * Real.log (d * (T + 2)) :=
        Finset.sum_le_sum hwin
    _ = (⌊2 * T⌋₊ + 1 : ℕ) * (max C 0 * Real.log (d * (T + 2))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * T + 1) * max C 0 * Real.log (d * (T + 2)) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (le_max_right _ _) hlog)
        push_cast
        linarith [Nat.floor_le (show 0 ≤ 2 * T by linarith)]

/-- MV 12.12's zero sum is the finite sum over `zbox`. -/
theorem zeroTerm_eq_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (x T : ℝ)
    (hfin : (zbox χ.primitiveCharacter T).Finite) :
    H4P.HL.D.Inputs.MV07.zeroTerm χ x T =
      ∑ ρ ∈ hfin.toFinset, (zmult χ.primitiveCharacter ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) := by
  unfold H4P.HL.D.Inputs.MV07.zeroTerm
  rw [tsum_eq_sum (s := hfin.toFinset)]
  · refine Finset.sum_congr rfl fun ρ hρ => ?_
    have := (Set.Finite.mem_toFinset hfin).mp hρ
    rw [if_pos (show 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T from ⟨this.1, this.2.1, this.2.2.1⟩)]
  · intro ρ hρ
    split_ifs with h
    · have : zmult χ.primitiveCharacter ρ = 0 := by
        by_contra hne
        exact hρ ((Set.Finite.mem_toFinset hfin).mpr ⟨h.1, h.2.1, h.2.2, hne⟩)
      unfold zmult at this
      rw [this]; simp
    · rfl

/-- `‖((x+y)^ρ − x^ρ)/ρ‖ ≤ y x^{β−1}` for `x ≥ 1`, `y ≥ 0`, `0 < β ≤ 1`. -/
theorem cpow_diff_le {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re ≤ 1) {x y : ℝ} (hx : 1 ≤ x)
    (hy : 0 ≤ y) :
    ‖((x + y : ℝ) : ℂ) ^ ρ / ρ - (x : ℂ) ^ ρ / ρ‖ ≤ y * x ^ (ρ.re - 1) := by
  have hρne : ρ - 1 ≠ -1 := by
    intro h
    have : ρ = 0 := by linear_combination h
    rw [this] at hρ0; simp at hρ0
  have hf : ∀ t ∈ Set.Icc x (x + y), HasDerivWithinAt (fun t : ℝ => (t : ℂ) ^ (ρ - 1 + 1) /
      (ρ - 1 + 1)) ((t : ℂ) ^ (ρ - 1)) (Set.Icc x (x + y)) t := by
    intro t ht
    have htp : t ≠ 0 := by linarith [ht.1]
    exact (hasDerivAt_ofReal_cpow_const' htp hρne).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Ico x (x + y), ‖(t : ℂ) ^ (ρ - 1)‖ ≤ x ^ (ρ.re - 1) := by
    intro t ht
    have htp : 0 < t := by linarith [ht.1]
    rw [norm_cpow_eq_rpow_re_of_pos htp]
    simp only [sub_re, one_re]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) ht.1 (by linarith)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hf hb (x + y) ⟨by linarith, le_rfl⟩
  simp only [sub_add_cancel] at this
  rw [show x + y - x = y by ring, mul_comm] at this
  exact this

/-- The zero-sum difference of MV 12.12. -/
theorem zeroTerm_diff_le {q : ℕ} (χ : DirichletCharacter ℂ q) {x y T : ℝ} (hx : 1 ≤ x)
    (hy : 0 ≤ y) (hfin : (zbox χ.primitiveCharacter T).Finite) :
    ‖H4P.HL.D.Inputs.MV07.zeroTerm χ (x + y) T - H4P.HL.D.Inputs.MV07.zeroTerm χ x T‖ ≤
      y * ∑ ρ ∈ hfin.toFinset, (zmult χ.primitiveCharacter ρ : ℝ) * x ^ (ρ.re - 1) := by
  rw [zeroTerm_eq_sum χ _ T hfin, zeroTerm_eq_sum χ _ T hfin, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun ρ hρ => ?_)
  have hm := (Set.Finite.mem_toFinset hfin).mp hρ
  rw [← mul_sub, norm_mul, Complex.norm_natCast]
  have := cpow_diff_le hm.1 hm.2.1.le hx hy
  calc (zmult χ.primitiveCharacter ρ : ℝ) * ‖(((x + y : ℝ)) : ℂ) ^ ρ / ρ - (x : ℂ) ^ ρ / ρ‖
      ≤ (zmult χ.primitiveCharacter ρ : ℝ) * (y * x ^ (ρ.re - 1)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = y * ((zmult χ.primitiveCharacter ρ : ℝ) * x ^ (ρ.re - 1)) := by ring

end

end GapLetter
