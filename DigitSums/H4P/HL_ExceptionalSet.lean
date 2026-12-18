import DigitSums.H4P.HL_EulerProduct

/-!
# HL_ExceptionalSet — blueprint node L3a (size of the exceptional shift set `E_w`)

Paper: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3), `lem:majorant`,
lines 386–388 (definition of `E_w` and the claim `|E_w| ≪ w^{-1/2} X'`)
(the Markov argument, line 393: `(2X')⁻¹ ∑_{|y|<X'} ∑_{p∣y, p>w} 1/p ≤ ∑_{p>w} p⁻² + O(…) ≪ w⁻¹`).

Lean form. The shift range `|y| < X'` is taken with an integer `M` (`|y| < M`); for real
`X'` apply it with `M = ⌈X'⌉`, since for integers `|y| < X' ↔ |y| < ⌈X'⌉`. Then
`E_w = {|y| < M : |y| ≤ R² ∨ ∑_{p ∣ y, p > w} 1/p > w^{-1/2}}` and we prove, for `w ≥ 1`,

  `|E_w| ≤ (2R² + 1) + 2M/√w`        (`card_Ew_le`).

This is the paper's claim with the `|y| ≤ R²` clause kept explicit: the paper's `≪ w^{-1/2} X'`
additionally absorbs `2R² + 1` into `w^{-1/2} X'`, which needs `R² ≪ w^{-1/2} X'` (true in the
paper's regime `R = (H')^κ`, κ small, but that regime is outside this node).
The divisor sum of `y = 0` is the empty sum here (Lean's `Nat.primeFactors 0 = ∅`); in the paper
`y = 0` lies in `E_w` through the clause `|y| ≤ R²`, so nothing depends on this convention.
The Markov step needs no `O((X')⁻¹ log X')` correction: the number of `1 ≤ n < M` with `p ∣ n`
is at most `M/p`, which gives `∑_{|y|<M} ∑_{p∣y,p>w} 1/p ≤ 2M ∑_{w<p≤M} p⁻² ≤ 2M/w`.

PROVED (complete proofs, no axioms beyond the standard three):
* `sum_natAbs_le` : `∑_{|y|<M} g(|y|) ≤ 2 ∑_{n<M} g(n)` for `g ≥ 0`.
* `sum_Sw_range` : `∑_{n<M} ∑_{p∣n, p>w} 1/p ≤ M/w`.
* `card_markov` : `#{|y|<M : ∑_{p∣y,p>w} 1/p > w^{-1/2}} ≤ 2M/√w`.
* `card_small_le` : `#{|y|<M : |y| ≤ R²} ≤ 2R² + 1`.
* `card_Ew_le` : the bound above.
-/

open Finset

namespace H4P.HL

/-- `S_w(n) = ∑_{p ∣ n, p prime, p > w} 1/p` (empty for `n = 0`). -/
noncomputable def Sw (w n : ℕ) : ℝ := ∑ p ∈ n.primeFactors.filter (fun p => w < p), (1 : ℝ) / p

theorem Sw_nonneg (w n : ℕ) : 0 ≤ Sw w n := sum_nonneg fun _ _ => by positivity

/-- The exceptional shift set of `lem:majorant` (v3 line 387), with `|y| < M`. -/
noncomputable def Ew (w : ℕ) (R : ℝ) (M : ℕ) : Finset ℤ :=
  (Ioo (-(M : ℤ)) M).filter (fun y => (|y| : ℝ) ≤ R ^ 2 ∨ 1 / Real.sqrt w < Sw w y.natAbs)

theorem sum_natAbs_le (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (M : ℕ) :
    ∑ y ∈ Ioo (-(M : ℤ)) M, g y.natAbs ≤ 2 * ∑ n ∈ range M, g n := by
  classical
  set s1 : Finset ℤ := (range M).image (fun n : ℕ => (n : ℤ))
  set s2 : Finset ℤ := (range M).image (fun n : ℕ => -(n : ℤ))
  have hsub : Ioo (-(M : ℤ)) M ⊆ s1 ∪ s2 := by
    intro y hy
    rw [mem_Ioo] at hy
    rw [mem_union, mem_image, mem_image]
    rcases le_or_gt 0 y with h | h
    · left; exact ⟨y.natAbs, by rw [mem_range]; omega, Int.natAbs_of_nonneg h⟩
    · right
      refine ⟨y.natAbs, by rw [mem_range]; omega, ?_⟩
      rw [Int.ofNat_natAbs_of_nonpos h.le]; ring
  have h1 : ∑ y ∈ s1, g y.natAbs = ∑ n ∈ range M, g n := by
    rw [sum_image (fun a _ b _ h => by exact_mod_cast h)]
    simp
  have h2 : ∑ y ∈ s2, g y.natAbs = ∑ n ∈ range M, g n := by
    rw [sum_image (fun a _ b _ h => by simpa using h)]
    simp
  have hint : 0 ≤ ∑ y ∈ s1 ∩ s2, g y.natAbs := sum_nonneg fun _ _ => hg _
  calc ∑ y ∈ Ioo (-(M : ℤ)) M, g y.natAbs ≤ ∑ y ∈ s1 ∪ s2, g y.natAbs :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg _
    _ ≤ ∑ y ∈ s1 ∪ s2, g y.natAbs + ∑ y ∈ s1 ∩ s2, g y.natAbs := by linarith
    _ = ∑ y ∈ s1, g y.natAbs + ∑ y ∈ s2, g y.natAbs := sum_union_inter
    _ = 2 * ∑ n ∈ range M, g n := by rw [h1, h2]; ring

theorem card_mult_range_le (M p : ℕ) :
    ((#((range M).filter (fun n => p ∣ n ∧ n ≠ 0)) : ℕ) : ℝ) ≤ (M : ℝ) / p := by
  have hsub : (range M).filter (fun n => p ∣ n ∧ n ≠ 0) ⊆ (Ioc 0 M).filter (fun x => p ∣ x) := by
    intro n hn
    simp only [mem_filter, mem_range, mem_Ioc] at hn ⊢
    exact ⟨⟨Nat.pos_of_ne_zero hn.2.2, hn.1.le⟩, hn.2.1⟩
  have := card_le_card hsub
  rw [Nat.Ioc_filter_dvd_card_eq_div] at this
  calc ((#((range M).filter (fun n => p ∣ n ∧ n ≠ 0)) : ℕ) : ℝ) ≤ ((M / p : ℕ) : ℝ) := by
        exact_mod_cast this
    _ ≤ (M : ℝ) / p := Nat.cast_div_le

theorem sum_Sw_range (w M : ℕ) (hw : 1 ≤ w) :
    ∑ n ∈ range M, Sw w n ≤ (M : ℝ) / w := by
  classical
  -- `S_w(n) ≤ ∑_{w < p ≤ M, p ∣ n, n ≠ 0} 1/p` for `n < M`
  have hstep : ∀ n ∈ range M, Sw w n ≤
      ∑ p ∈ Ioc w M, if p ∣ n ∧ n ≠ 0 then (1 : ℝ) / p else 0 := by
    intro n hn
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [mem_filter, Nat.mem_primeFactors] at hp
      rw [mem_filter, mem_Ioc]
      have hpn : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hp.1.2.2) hp.1.2.1
      rw [mem_range] at hn
      exact ⟨⟨hp.2, by omega⟩, hp.1.2.1, hp.1.2.2⟩
    · intro _ _ _; positivity
  calc ∑ n ∈ range M, Sw w n
      ≤ ∑ n ∈ range M, ∑ p ∈ Ioc w M, if p ∣ n ∧ n ≠ 0 then (1 : ℝ) / p else 0 :=
        sum_le_sum hstep
    _ = ∑ p ∈ Ioc w M, ∑ n ∈ range M, if p ∣ n ∧ n ≠ 0 then (1 : ℝ) / p else 0 := sum_comm
    _ = ∑ p ∈ Ioc w M, ((#((range M).filter (fun n => p ∣ n ∧ n ≠ 0)) : ℕ) : ℝ) * (1 / p) := by
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ Ioc w M, (M : ℝ) / p * (1 / p) := by
        refine sum_le_sum fun p _ => ?_
        exact mul_le_mul_of_nonneg_right (card_mult_range_le M p) (by positivity)
    _ = (M : ℝ) * ∑ p ∈ Ioc w M, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun p _ => ?_; ring
    _ ≤ (M : ℝ) * (1 / w) := mul_le_mul_of_nonneg_left (sum_inv_sq_gt_le w M hw) (by positivity)
    _ = (M : ℝ) / w := by ring

/-- Markov's inequality (v3 line 393). -/
theorem card_markov (w M : ℕ) (hw : 1 ≤ w) :
    ((#((Ioo (-(M : ℤ)) M).filter (fun y => 1 / Real.sqrt w < Sw w y.natAbs)) : ℕ) : ℝ)
      ≤ 2 * M / Real.sqrt w := by
  classical
  set F := (Ioo (-(M : ℤ)) M).filter (fun y => 1 / Real.sqrt w < Sw w y.natAbs)
  have hwpos : (0 : ℝ) < w := by exact_mod_cast hw
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr hwpos
  have hsq : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hwpos.le
  have hsum : (#F : ℝ) * (1 / Real.sqrt w) ≤ 2 * M / w := by
    calc (#F : ℝ) * (1 / Real.sqrt w) = ∑ y ∈ F, 1 / Real.sqrt w := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ F, Sw w y.natAbs := sum_le_sum fun y hy => (mem_filter.mp hy).2.le
      _ ≤ ∑ y ∈ Ioo (-(M : ℤ)) M, Sw w y.natAbs :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Sw_nonneg _ _
      _ ≤ 2 * ∑ n ∈ range M, Sw w n := sum_natAbs_le _ (Sw_nonneg w) M
      _ ≤ 2 * ((M : ℝ) / w) := by gcongr; exact sum_Sw_range w M hw
      _ = 2 * M / w := by ring
  have : (#F : ℝ) ≤ 2 * M / w * Real.sqrt w := by
    have h := mul_le_mul_of_nonneg_right hsum hsw.le
    rwa [mul_assoc, one_div, inv_mul_cancel₀ hsw.ne', mul_one] at h
  calc (#F : ℝ) ≤ 2 * M / w * Real.sqrt w := this
    _ = 2 * M / Real.sqrt w := by
        rw [div_mul_eq_mul_div, div_eq_div_iff hwpos.ne' hsw.ne', mul_assoc, hsq]

theorem card_small_le (R : ℝ) (M : ℕ) :
    ((#((Ioo (-(M : ℤ)) M).filter (fun y : ℤ => (|y| : ℝ) ≤ R ^ 2)) : ℕ) : ℝ) ≤ 2 * R ^ 2 + 1 := by
  set m := ⌊R ^ 2⌋
  have hm0 : 0 ≤ m := Int.floor_nonneg.mpr (sq_nonneg R)
  have hmle : (m : ℝ) ≤ R ^ 2 := Int.floor_le _
  have hsub : (Ioo (-(M : ℤ)) M).filter (fun y : ℤ => (|y| : ℝ) ≤ R ^ 2) ⊆ Icc (-m) m := by
    intro y hy
    rw [mem_filter] at hy
    have h : |y| ≤ m := Int.le_floor.mpr (by exact_mod_cast hy.2)
    rw [mem_Icc]
    exact ⟨by linarith [neg_abs_le y], (le_abs_self y).trans h⟩
  have hc := card_le_card hsub
  rw [Int.card_Icc] at hc
  have hcz : ((m + 1 - -m).toNat : ℤ) = 2 * m + 1 := by
    rw [Int.toNat_of_nonneg (by omega)]; ring
  have hcr : (((m + 1 - -m).toNat : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
    rw [show (((m + 1 - -m).toNat : ℕ) : ℝ) = ((((m + 1 - -m).toNat : ℕ) : ℤ) : ℝ) from
      (Int.cast_natCast _).symm, hcz]
    push_cast; ring
  calc ((#((Ioo (-(M : ℤ)) M).filter (fun y : ℤ => (|y| : ℝ) ≤ R ^ 2)) : ℕ) : ℝ)
      ≤ (((m + 1 - -m).toNat : ℕ) : ℝ) := by exact_mod_cast hc
    _ = 2 * (m : ℝ) + 1 := hcr
    _ ≤ 2 * R ^ 2 + 1 := by linarith

/-- `lem:majorant`, first claim (v3 lines 386–393), with the `|y| ≤ R²` part kept explicit:
`|E_w| ≤ 2R² + 1 + 2M/√w` for `w ≥ 1`. -/
theorem card_Ew_le (w : ℕ) (hw : 1 ≤ w) (R : ℝ) (M : ℕ) :
    ((#(Ew w R M) : ℕ) : ℝ) ≤ (2 * R ^ 2 + 1) + 2 * M / Real.sqrt w := by
  classical
  have hor : Ew w R M = (Ioo (-(M : ℤ)) M).filter (fun y : ℤ => (|y| : ℝ) ≤ R ^ 2) ∪
      (Ioo (-(M : ℤ)) M).filter (fun y => 1 / Real.sqrt w < Sw w y.natAbs) := by
    unfold Ew; rw [filter_or]
  have hc := card_union_le ((Ioo (-(M : ℤ)) M).filter (fun y : ℤ => (|y| : ℝ) ≤ R ^ 2))
    ((Ioo (-(M : ℤ)) M).filter (fun y => 1 / Real.sqrt w < Sw w y.natAbs))
  rw [← hor] at hc
  have hc' : ((#(Ew w R M) : ℕ) : ℝ) ≤
      ((#((Ioo (-(M : ℤ)) M).filter (fun y : ℤ => (|y| : ℝ) ≤ R ^ 2)) : ℕ) : ℝ) +
      ((#((Ioo (-(M : ℤ)) M).filter (fun y => 1 / Real.sqrt w < Sw w y.natAbs)) : ℕ) : ℝ) := by
    exact_mod_cast hc
  linarith [card_small_le R M, card_markov w M hw]

end H4P.HL

#print axioms H4P.HL.sum_natAbs_le
#print axioms H4P.HL.sum_Sw_range
#print axioms H4P.HL.card_markov
#print axioms H4P.HL.card_small_le
#print axioms H4P.HL.card_Ew_le
