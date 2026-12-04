/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L051 Part 2 (Paper D14 / P17 `sarnak_numeration_and_cantor_divisors.tex`,
Section `sec:mr_powersaving`):
- `prop_mr_type1` (`prop:mr_type1`): Type I linear-phase exponential sum bound with explicit
  power-saving exponent `type1Exp M_max δ₁ δ₂ Δ₀ > 0` (existential implied constant).
- `prop_mr_type2` (`prop:mr_type2`): Type II bilinear linear-phase exponential sum bound with
  explicit power-saving exponent `type2Exp M_max δ₁ δ₂ Δ₀ η₀ > 0` (existential implied constant).
(Part 3 `DigitSums/D14W26PNT.lean` proves `thm_mr_mobius_pnt` and `cor_mr_pnt_bv`.)
-/
import Mathlib
import DigitSums.D14MixedRadix
import DigitSums.D14TwoMultU2
import DigitSums.D14W26Lemmas

set_option autoImplicit false

namespace DigitSums.D14W26Mobius

open Finset Complex Real
open DigitSums.D14MixedRadix
open DigitSums.D14TwoMultU2
open DigitSums.D14W26Lemmas

/-! ## 1. Analytic and Arithmetic Helpers -/

/-- Harmonic sum bound: for `n ≥ 1`, `∑ k ∈ Icc 1 n, 1 / k ≤ 1 + log n`. -/
lemma harmonic_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 : 1 - ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
      have h2 := Real.add_one_le_exp (-(1 / ((k + 1 : ℕ) : ℝ)))
      have h3 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((k + 1 : ℕ) : ℝ))) := by linarith
      have h4 := Real.log_le_log (by positivity) h3
      rw [Real.log_exp, Real.log_div hk_pos.ne' (by positivity)] at h4
      linarith
    linarith

set_option maxHeartbeats 800000 in
/-- Refined discrete Dirichlet `L^1` bound retaining the interval length `N = (Ico lo hi).card`:
`∑ k < B, ‖∑ n ∈ Ico lo hi, e((φ + a k / B) n)‖ ≤ 2 * gcd(a, B) * (Ico lo hi).card + 4 * B * log (2 * B)`. -/
lemma dirichlet_l1_mod_le_len {B : ℕ} (hB : 0 < B) (a : ℕ) (φ : ℝ) (lo hi : ℕ) :
    ∑ k ∈ range B, ‖∑ n ∈ Ico lo hi, ePhase ((φ + (a : ℝ) * (k : ℝ) / (B : ℝ)) * (n : ℝ))‖ ≤
      2 * (Nat.gcd a B : ℝ) * ((Ico lo hi).card : ℝ) + 4 * (B : ℝ) * Real.log (2 * (B : ℝ)) := by
  set d := Nat.gcd a B
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a hB
  set B' := B / d
  have hB'_pos : 0 < B' := Nat.div_pos (Nat.le_of_dvd hB (Nat.gcd_dvd_right a B)) hd_pos
  have hdB' : d * B' = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right a B)
  set a' := a / d
  have hcop : Nat.Coprime a' B' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hterm_per : ∀ k : ℕ,
      ‖∑ n ∈ Ico lo hi, ePhase ((φ + (a : ℝ) * (k : ℝ) / (B : ℝ)) * (n : ℝ))‖ =
      ‖∑ n ∈ Ico lo hi, ePhase ((φ + (((a' * k) % B' : ℕ) : ℝ) / (B' : ℝ)) * (n : ℝ))‖ := by
    intro k
    have hfrac : (a : ℝ) * (k : ℝ) / (B : ℝ) = (a' : ℝ) * (k : ℝ) / (B' : ℝ) := by
      have ha : (a : ℝ) = (d : ℝ) * (a' : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left a B)).symm
      have hB_r : (B : ℝ) = (d : ℝ) * (B' : ℝ) := by exact_mod_cast hdB'.symm
      rw [ha, hB_r]; field_simp [show (d : ℝ) ≠ 0 by positivity, show (B' : ℝ) ≠ 0 by positivity]
    rw [hfrac]; congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have hdm := Nat.div_add_mod (a' * k) B'
    have hshift : (φ + (a' : ℝ) * (k : ℝ) / (B' : ℝ)) * (n : ℝ) =
        (φ + (((a' * k) % B' : ℕ) : ℝ) / (B' : ℝ)) * (n : ℝ) +
          (((((a' * k) / B') * n : ℕ) : ℤ) : ℝ) := by
      have h1 : (a' : ℝ) * (k : ℝ) = (B' : ℝ) * (((a' * k) / B' : ℕ) : ℝ) + (((a' * k) % B' : ℕ) : ℝ) := by
        exact_mod_cast hdm.symm
      have hq_r : (((((a' * k) / B') * n : ℕ) : ℤ) : ℝ) = (((a' * k) / B' : ℕ) : ℝ) * (n : ℝ) := by
        rw [Int.cast_natCast, Nat.cast_mul]
      rw [hq_r, h1]; field_simp [show (B' : ℝ) ≠ 0 by positivity]; ring
    rw [hshift, ePhase_add, ePhase_int, mul_one]
  simp_rw [hterm_per]
  have hsum_fold : ∑ k ∈ range B,
      ‖∑ n ∈ Ico lo hi, ePhase ((φ + (((a' * k) % B' : ℕ) : ℝ) / (B' : ℝ)) * (n : ℝ))‖ =
      (d : ℝ) * ∑ j ∈ range B',
        ‖∑ n ∈ Ico lo hi, ePhase ((φ + (j : ℝ) / (B' : ℝ)) * (n : ℝ))‖ := by
    have hfib : ∀ j ∈ range B', ((range B).filter (fun k => (a' * k) % B' = j)).card = d := by
      intro j hj; rw [mem_range] at hj
      have : NeZero B' := ⟨hB'_pos.ne'⟩
      have hunit : IsUnit (a' : ZMod B') := (ZMod.isUnit_iff_coprime a' B').mpr hcop
      set k₀ := (((hunit.unit⁻¹ : (ZMod B')ˣ) : ZMod B') * (j : ZMod B')).val
      have hk₀_lt : k₀ < B' := ZMod.val_lt _
      have hiff : ∀ k, (a' * k) % B' = j ↔ k % B' = k₀ := by
        intro k
        have h1 : (a' * k) % B' = j ↔ ((a' * k : ℕ) : ZMod B') = (j : ZMod B') := by
          constructor
          · intro h; rw [← h, ZMod.natCast_mod]
          · intro h; have hv := congrArg ZMod.val h
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hj] at hv; exact hv
        have h2 : k % B' = k₀ ↔ (k : ZMod B') = (k₀ : ZMod B') := by
          constructor
          · intro h; rw [← h, ZMod.natCast_mod]
          · intro h; have hv := congrArg ZMod.val h
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hk₀_lt] at hv; exact hv
        rw [h1, h2]
        have hk₀Z : (k₀ : ZMod B') = ((hunit.unit⁻¹ : (ZMod B')ˣ) : ZMod B') * (j : ZMod B') := by
          dsimp [k₀]; exact ZMod.natCast_zmod_val _
        rw [hk₀Z, Nat.cast_mul]
        constructor
        · intro h; rw [← h, ← mul_assoc]; simp
        · intro h; rw [h, ← mul_assoc]; simp
      have hbij : ((range B).filter (fun k => (a' * k) % B' = j)).card = (range d).card := by
        refine Finset.card_bij (fun k _ => k / B') ?_ ?_ ?_
        · intro k hk; rw [mem_filter, mem_range] at hk; rw [mem_range]
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm, hdB']; exact hk.1)
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 := (hiff k₁).mp (mem_filter.mp hk₁).2
          have h2 := (hiff k₂).mp (mem_filter.mp hk₂).2
          have hd1 := Nat.div_add_mod k₁ B'; have hd2 := Nat.div_add_mod k₂ B'
          rw [heq, h1, ← h2] at hd1; linarith
        · intro q hq; rw [mem_range] at hq
          refine ⟨k₀ + q * B', mem_filter.mpr ⟨mem_range.mpr ?_, (hiff _).mpr ?_⟩, ?_⟩
          · have : (q + 1) * B' ≤ d * B' := Nat.mul_le_mul_right B' hq
            rw [hdB'] at this; nlinarith
          · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk₀_lt]
          · rw [Nat.add_mul_div_right _ _ hB'_pos, Nat.div_eq_of_lt hk₀_lt, zero_add]
      rw [hbij, Finset.card_range]
    have hpart := Finset.sum_fiberwise_of_maps_to (s := range B) (t := range B')
      (g := fun k => (a' * k) % B') (fun _ _ => mem_range.mpr (Nat.mod_lt _ hB'_pos))
      (f := fun k => ‖∑ n ∈ Ico lo hi, ePhase ((φ + (((a' * k) % B' : ℕ) : ℝ) / (B' : ℝ)) * (n : ℝ))‖)
    rw [← hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hconst : ∑ k ∈ (range B).filter (fun k => (a' * k) % B' = j),
        ‖∑ n ∈ Ico lo hi, ePhase ((φ + (((a' * k) % B' : ℕ) : ℝ) / (B' : ℝ)) * (n : ℝ))‖ =
        (((range B).filter (fun k => (a' * k) % B' = j)).card : ℝ) *
          ‖∑ n ∈ Ico lo hi, ePhase ((φ + (j : ℝ) / (B' : ℝ)) * (n : ℝ))‖ := by
      rw [Finset.sum_congr rfl (fun k hk => by rw [(mem_filter.mp hk).2])]; simp
    rw [hconst, hfib j hj]
  rw [hsum_fold]
  set m_φ : ℤ := round (φ * (B' : ℝ))
  set r_φ : ℝ := φ * (B' : ℝ) - (m_φ : ℝ)
  have hr_abs : |r_φ| ≤ 1 / 2 := abs_sub_round _
  have hshift_dist : ∀ j : ℕ,
      let t := ((j : ℤ) + m_φ) % (B' : ℤ)
      distInt (φ + (j : ℝ) / (B' : ℝ)) = distInt (((t : ℝ) + r_φ) / (B' : ℝ)) := by
    intro j t
    have hB'_ne : (B' : ℝ) ≠ 0 := by positivity
    have hq : ∃ q : ℤ, (j : ℤ) + m_φ = q * (B' : ℤ) + t :=
      ⟨((j : ℤ) + m_φ) / (B' : ℤ), by dsimp [t]; rw [mul_comm, Int.mul_ediv_add_emod]⟩
    rcases hq with ⟨q, hq⟩
    have heq : φ + (j : ℝ) / (B' : ℝ) = ((t : ℝ) + r_φ) / (B' : ℝ) + (q : ℝ) := by
      have h1 : (j : ℝ) + (m_φ : ℝ) = (q : ℝ) * (B' : ℝ) + (t : ℝ) := by exact_mod_cast hq
      dsimp [r_φ]; field_simp [hB'_ne]; linarith
    rw [heq]; unfold distInt
    refine le_antisymm ?_ ?_
    · have h := abs_sub_round_le_int (((t : ℝ) + r_φ) / (B' : ℝ) + (q : ℝ))
        (round (((t : ℝ) + r_φ) / (B' : ℝ)) + q)
      push_cast at h; ring_nf at h ⊢; exact h
    · have h := abs_sub_round_le_int (((t : ℝ) + r_φ) / (B' : ℝ))
        (round (((t : ℝ) + r_φ) / (B' : ℝ) + (q : ℝ)) - q)
      push_cast at h; ring_nf at h ⊢; exact h
  have hsum_reindex : ∑ j ∈ range B',
      (if distInt (φ + (j : ℝ) / (B' : ℝ)) = 0 then ((Ico lo hi).card : ℝ)
       else min ((Ico lo hi).card : ℝ) (1 / (2 * distInt (φ + (j : ℝ) / (B' : ℝ))))) =
      ∑ t ∈ range B',
        (if distInt (((t : ℝ) + r_φ) / (B' : ℝ)) = 0 then ((Ico lo hi).card : ℝ)
         else min ((Ico lo hi).card : ℝ) (1 / (2 * distInt (((t : ℝ) + r_φ) / (B' : ℝ))))) := by
    refine Finset.sum_bij (fun j _ => (((j : ℤ) + m_φ) % (B' : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro j _; rw [mem_range]
      have hnn := Int.emod_nonneg ((j : ℤ) + m_φ) (by positivity : (B' : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos ((j : ℤ) + m_φ) (by positivity : (0 : ℤ) < B')
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [mem_range] at hj₁ hj₂
      have hnn1 := Int.emod_nonneg ((j₁ : ℤ) + m_φ) (by positivity : (B' : ℤ) ≠ 0)
      have hnn2 := Int.emod_nonneg ((j₂ : ℤ) + m_φ) (by positivity : (B' : ℤ) ≠ 0)
      have hmod : ((j₁ : ℤ) + m_φ) % (B' : ℤ) = ((j₂ : ℤ) + m_φ) % (B' : ℤ) := by omega
      have hdvd : (B' : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) := by
        have h1 := Int.mul_ediv_add_emod ((j₁ : ℤ) + m_φ) (B' : ℤ)
        have h2 := Int.mul_ediv_add_emod ((j₂ : ℤ) + m_φ) (B' : ℤ)
        refine ⟨((j₁ : ℤ) + m_φ) / (B' : ℤ) - ((j₂ : ℤ) + m_φ) / (B' : ℤ), ?_⟩; linarith
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hne; have : 1 ≤ |q| := Int.one_le_abs hne
        have hlt : |(j₁ : ℤ) - (j₂ : ℤ)| < (B' : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
        rw [hq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < B')] at hlt; nlinarith
      rw [hq0, mul_zero] at hq; omega
    · intro t ht; rw [mem_range] at ht
      set j := (((t : ℤ) - m_φ) % (B' : ℤ)).toNat
      have hj_lt : j < B' := by
        have hnn := Int.emod_nonneg ((t : ℤ) - m_φ) (by positivity : (B' : ℤ) ≠ 0)
        have hlt := Int.emod_lt_of_pos ((t : ℤ) - m_φ) (by positivity : (0 : ℤ) < B')
        omega
      refine ⟨j, mem_range.mpr hj_lt, ?_⟩
      have hj_z : (j : ℤ) = ((t : ℤ) - m_φ) % (B' : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
      have hmod : ((j : ℤ) + m_φ) % (B' : ℤ) = (t : ℤ) := by
        rw [hj_z, Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel,
            Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hmod]; exact Int.toNat_natCast t
    · intro j _
      have hnn := Int.emod_nonneg ((j : ℤ) + m_φ) (by positivity : (B' : ℤ) ≠ 0)
      have hcast : ((((j : ℤ) + m_φ) % (B' : ℤ)).toNat : ℝ) = ((((j : ℤ) + m_φ) % (B' : ℤ) : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
      rw [hcast, hshift_dist j]
  have hB'_bound : ∑ t ∈ range B',
      (if distInt (((t : ℝ) + r_φ) / (B' : ℝ)) = 0 then ((Ico lo hi).card : ℝ)
       else min ((Ico lo hi).card : ℝ) (1 / (2 * distInt (((t : ℝ) + r_φ) / (B' : ℝ))))) ≤
      2 * ((Ico lo hi).card : ℝ) + 4 * (B' : ℝ) * Real.log (2 * (B : ℝ)) := by
    have hterm_bd : ∀ t ∈ range B',
        (if distInt (((t : ℝ) + r_φ) / (B' : ℝ)) = 0 then ((Ico lo hi).card : ℝ)
         else min ((Ico lo hi).card : ℝ) (1 / (2 * distInt (((t : ℝ) + r_φ) / (B' : ℝ))))) ≤
        if t = 0 ∨ t + 1 = B' then ((Ico lo hi).card : ℝ)
        else (B' : ℝ) / (t : ℝ) + (B' : ℝ) / ((B' - t : ℕ) : ℝ) := by
      intro t ht; rw [mem_range] at ht
      by_cases hedge : t = 0 ∨ t + 1 = B'
      · simp only [hedge, ↓reduceIte]; split_ifs
        · exact le_rfl
        · exact min_le_left _ _
      · simp only [hedge, ↓reduceIte]
        have ht1 : 1 ≤ t := by omega
        have ht2 : t + 1 < B' := by omega
        have hpos1 : (t : ℝ) / 2 ≤ (t : ℝ) + r_φ := by
          have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
          have := (abs_le.mp hr_abs).1; linarith
        have hpos2 : ((B' - t : ℕ) : ℝ) / 2 ≤ (B' : ℝ) - ((t : ℝ) + r_φ) := by
          have : (2 : ℝ) ≤ ((B' - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ B' - t)
          have hsub : ((B' - t : ℕ) : ℝ) = (B' : ℝ) - (t : ℝ) := by exact_mod_cast Nat.cast_sub ht.le
          have := (abs_le.mp hr_abs).2; linarith
        have hdist_lb : min ((t : ℝ) / 2) (((B' - t : ℕ) : ℝ) / 2) / (B' : ℝ) ≤
            distInt (((t : ℝ) + r_φ) / (B' : ℝ)) := by
          unfold distInt
          set x := ((t : ℝ) + r_φ) / (B' : ℝ)
          have hx0 : 0 < x := div_pos (by linarith [show (0 : ℝ) < (t : ℝ) by positivity]) (by positivity)
          have hx1 : x < 1 := by
            rw [div_lt_one (by positivity)]
            have : (0 : ℝ) < ((B' - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B' - t)
            linarith
          have hrnd : round x = 0 ∨ round x = 1 := by
            have h2 := abs_le.mp (abs_sub_round x)
            have hz1 : -1 < round x := by exact_mod_cast (by linarith : (-1 : ℝ) < (round x : ℝ))
            have hz2 : round x < 2 := by exact_mod_cast (by linarith : (round x : ℝ) < 2)
            omega
          rcases hrnd with hr0 | hr1
          · rw [hr0, Int.cast_zero, sub_zero, abs_of_pos hx0]
            exact div_le_div_of_nonneg_right (le_trans (min_le_left _ _) hpos1) (Nat.cast_nonneg _)
          · rw [hr1, Int.cast_one, abs_of_neg (by linarith), neg_sub]
            have h1x : 1 - x = ((B' : ℝ) - ((t : ℝ) + r_φ)) / (B' : ℝ) := by
              dsimp [x]; field_simp [show (B' : ℝ) ≠ 0 by positivity]
            rw [h1x]
            exact div_le_div_of_nonneg_right (le_trans (min_le_right _ _) hpos2) (Nat.cast_nonneg _)
        have hlb_pos : 0 < min ((t : ℝ) / 2) (((B' - t : ℕ) : ℝ) / 2) / (B' : ℝ) := by
          have h1 : (0 : ℝ) < ((B' - t : ℕ) : ℝ) / 2 := by
            have : (0 : ℝ) < ((B' - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B' - t)
            linarith
          exact div_pos (lt_min (by positivity) h1) (by positivity)
        have hd_ne : distInt (((t : ℝ) + r_φ) / (B' : ℝ)) ≠ 0 := (lt_of_lt_of_le hlb_pos hdist_lb).ne'
        simp only [hd_ne, ↓reduceIte]
        refine le_trans (min_le_right _ _) ?_
        calc 1 / (2 * distInt (((t : ℝ) + r_φ) / (B' : ℝ)))
            ≤ 1 / (2 * (min ((t : ℝ) / 2) (((B' - t : ℕ) : ℝ) / 2) / (B' : ℝ))) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
          _ = (B' : ℝ) / min (t : ℝ) ((B' - t : ℕ) : ℝ) := by
              have hmin_eq : 2 * (min ((t : ℝ) / 2) (((B' - t : ℕ) : ℝ) / 2) / (B' : ℝ)) =
                  min (t : ℝ) ((B' - t : ℕ) : ℝ) / (B' : ℝ) := by
                rcases le_total (t : ℝ) ((B' - t : ℕ) : ℝ) with hle | hle
                · rw [min_eq_left (by linarith), min_eq_left hle]; ring
                · rw [min_eq_right (by linarith), min_eq_right hle]; ring
              rw [hmin_eq, one_div_div]
          _ ≤ (B' : ℝ) / (t : ℝ) + (B' : ℝ) / ((B' - t : ℕ) : ℝ) := by
              rcases le_total (t : ℝ) ((B' - t : ℕ) : ℝ) with hle | hle
              · rw [min_eq_left hle]; linarith [show (0 : ℝ) ≤ (B' : ℝ) / ((B' - t : ℕ) : ℝ) by positivity]
              · rw [min_eq_right hle]; linarith [show (0 : ℝ) ≤ (B' : ℝ) / (t : ℝ) by positivity]
    have hharm := harmonic_le_one_add_log hB'_pos
    calc ∑ t ∈ range B',
            (if distInt (((t : ℝ) + r_φ) / (B' : ℝ)) = 0 then ((Ico lo hi).card : ℝ)
             else min ((Ico lo hi).card : ℝ) (1 / (2 * distInt (((t : ℝ) + r_φ) / (B' : ℝ)))))
        ≤ ∑ t ∈ range B', (if t = 0 ∨ t + 1 = B' then ((Ico lo hi).card : ℝ)
            else (B' : ℝ) / (t : ℝ) + (B' : ℝ) / ((B' - t : ℕ) : ℝ)) := Finset.sum_le_sum hterm_bd
      _ ≤ 2 * ((Ico lo hi).card : ℝ) + 2 * (B' : ℝ) * (1 + Real.log (B' : ℝ)) := by
          have hedge_sum : ∑ t ∈ range B', (if t = 0 ∨ t + 1 = B' then ((Ico lo hi).card : ℝ) else 0) ≤
              2 * ((Ico lo hi).card : ℝ) := by
            have hsub : (range B').filter (fun t => t = 0 ∨ t + 1 = B') ⊆ {0, B' - 1} := by
              intro t ht; rw [mem_filter, mem_range] at ht
              rcases ht.2 with rfl | h1
              · simp
              · simp [show t = B' - 1 by omega]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hc : (((range B').filter (fun t => t = 0 ∨ t + 1 = B')).card : ℝ) ≤ 2 := by
              exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_le_two
            nlinarith [Nat.cast_nonneg (α := ℝ) (Ico lo hi).card]
          have hmid_sum : ∑ t ∈ range B', (if t = 0 ∨ t + 1 = B' then (0 : ℝ)
              else (B' : ℝ) / (t : ℝ) + (B' : ℝ) / ((B' - t : ℕ) : ℝ)) ≤
              2 * (B' : ℝ) * (1 + Real.log (B' : ℝ)) := by
            have hsplit_ite : ∀ t ∈ range B',
                (if t = 0 ∨ t + 1 = B' then (0 : ℝ) else (B' : ℝ) / (t : ℝ) + (B' : ℝ) / ((B' - t : ℕ) : ℝ)) =
                (if ¬(t = 0 ∨ t + 1 = B') then (B' : ℝ) / (t : ℝ) else 0) +
                (if ¬(t = 0 ∨ t + 1 = B') then (B' : ℝ) / ((B' - t : ℕ) : ℝ) else 0) := by
              intro t _; split_ifs <;> ring
            rw [Finset.sum_congr rfl hsplit_ite, Finset.sum_add_distrib]
            have h1 : ∑ t ∈ range B', (if ¬(t = 0 ∨ t + 1 = B') then (B' : ℝ) / (t : ℝ) else 0) ≤
                (B' : ℝ) * ∑ t ∈ Icc 1 B', (1 : ℝ) / (t : ℝ) := by
              rw [← Finset.sum_filter, Finset.mul_sum]
              calc ∑ t ∈ (range B').filter (fun t => ¬(t = 0 ∨ t + 1 = B')), (B' : ℝ) / (t : ℝ)
                  ≤ ∑ t ∈ Icc 1 B', (B' : ℝ) / (t : ℝ) := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                    intro t ht; rw [mem_filter, mem_range] at ht; exact mem_Icc.mpr ⟨by omega, by omega⟩
                _ = ∑ t ∈ Icc 1 B', (B' : ℝ) * ((1 : ℝ) / (t : ℝ)) := Finset.sum_congr rfl fun t _ => by ring
            have h2 : ∑ t ∈ range B', (if ¬(t = 0 ∨ t + 1 = B') then (B' : ℝ) / ((B' - t : ℕ) : ℝ) else 0) ≤
                (B' : ℝ) * ∑ t ∈ Icc 1 B', (1 : ℝ) / (t : ℝ) := by
              rw [← Finset.sum_filter]
              have hinj : ∑ t ∈ (range B').filter (fun t => ¬(t = 0 ∨ t + 1 = B')), (B' : ℝ) / ((B' - t : ℕ) : ℝ) =
                  ∑ s ∈ ((range B').filter (fun t => ¬(t = 0 ∨ t + 1 = B'))).image (fun t => B' - t), (B' : ℝ) / (s : ℝ) := by
                rw [Finset.sum_image]
                intro t₁ ht₁ t₂ ht₂ heq
                have ha := mem_range.mp (mem_filter.mp ht₁).1
                have hb := mem_range.mp (mem_filter.mp ht₂).1
                dsimp only at heq; omega
              rw [hinj, Finset.mul_sum]
              calc ∑ s ∈ ((range B').filter (fun t => ¬(t = 0 ∨ t + 1 = B'))).image (fun t => B' - t), (B' : ℝ) / (s : ℝ)
                  ≤ ∑ s ∈ Icc 1 B', (B' : ℝ) / (s : ℝ) := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                    intro s hs; rcases mem_image.mp hs with ⟨t, ht, rfl⟩
                    have ht' := mem_filter.mp ht; rw [mem_range] at ht'
                    exact mem_Icc.mpr ⟨by omega, by omega⟩
                _ = ∑ t ∈ Icc 1 B', (B' : ℝ) * ((1 : ℝ) / (t : ℝ)) := Finset.sum_congr rfl fun t _ => by ring
            have := mul_le_mul_of_nonneg_left hharm (Nat.cast_nonneg B')
            linarith
          have hadd_ite : ∀ t ∈ range B',
              (if t = 0 ∨ t + 1 = B' then ((Ico lo hi).card : ℝ)
               else (B' : ℝ) / (t : ℝ) + (B' : ℝ) / ((B' - t : ℕ) : ℝ)) =
              (if t = 0 ∨ t + 1 = B' then ((Ico lo hi).card : ℝ) else 0) +
              (if t = 0 ∨ t + 1 = B' then 0 else (B' : ℝ) / (t : ℝ) + (B' : ℝ) / ((B' - t : ℕ) : ℝ)) := by
            intro t _; split_ifs <;> ring
          rw [Finset.sum_congr rfl hadd_ite, Finset.sum_add_distrib]; linarith
      _ ≤ 2 * ((Ico lo hi).card : ℝ) + 4 * (B' : ℝ) * Real.log (2 * (B : ℝ)) := by
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hB'_le : (B' : ℝ) ≤ (B : ℝ) := by
            exact_mod_cast (by rw [← hdB']; exact Nat.le_mul_of_pos_left _ hd_pos : B' ≤ B)
          have hlogB' : Real.log (B' : ℝ) ≤ Real.log (B : ℝ) := Real.log_le_log (by positivity) hB'_le
          have hlog_add : Real.log (2 * (B : ℝ)) = Real.log 2 + Real.log (B : ℝ) :=
            Real.log_mul (by norm_num) (by positivity)
          have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hB)
          have h1 : 1 + Real.log (B' : ℝ) ≤ 2 * Real.log (2 * (B : ℝ)) := by linarith
          nlinarith
  have hdB'_r : (d : ℝ) * (B' : ℝ) = (B : ℝ) := by exact_mod_cast hdB'
  calc (d : ℝ) * ∑ j ∈ range B',
          ‖∑ n ∈ Ico lo hi, ePhase ((φ + (j : ℝ) / (B' : ℝ)) * (n : ℝ))‖
      ≤ (d : ℝ) * ∑ j ∈ range B',
          (if distInt (φ + (j : ℝ) / (B' : ℝ)) = 0 then ((Ico lo hi).card : ℝ)
           else min ((Ico lo hi).card : ℝ) (1 / (2 * distInt (φ + (j : ℝ) / (B' : ℝ))))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => norm_sum_ePhase_Ico_le lo hi _) (Nat.cast_nonneg d)
    _ = (d : ℝ) * ∑ t ∈ range B',
          (if distInt (((t : ℝ) + r_φ) / (B' : ℝ)) = 0 then ((Ico lo hi).card : ℝ)
           else min ((Ico lo hi).card : ℝ) (1 / (2 * distInt (((t : ℝ) + r_φ) / (B' : ℝ))))) := by
        rw [hsum_reindex]
    _ ≤ (d : ℝ) * (2 * ((Ico lo hi).card : ℝ) + 4 * (B' : ℝ) * Real.log (2 * (B : ℝ))) :=
        mul_le_mul_of_nonneg_left hB'_bound (Nat.cast_nonneg d)
    _ = 2 * (d : ℝ) * ((Ico lo hi).card : ℝ) + 4 * (B : ℝ) * Real.log (2 * (B : ℝ)) := by
        linear_combination 4 * Real.log (2 * (B : ℝ)) * hdB'_r

/-- Divisor summatory bound: `∑ d ∈ Icc 1 D, τ(d) ≤ D * (1 + log D)` for `D ≥ 1`. -/
lemma sum_card_divisors_le {D : ℕ} (hD : 1 ≤ D) :
    ∑ d ∈ Icc 1 D, ((Nat.divisors d).card : ℝ) ≤ (D : ℝ) * (1 + Real.log (D : ℝ)) := by
  have hswap : ∑ d ∈ Icc 1 D, (Nat.divisors d).card = ∑ k ∈ Icc 1 D, D / k := by
    have h1 : ∀ d ∈ Icc 1 D, (Nat.divisors d).card = ∑ k ∈ Icc 1 D, if k ∣ d then 1 else 0 := by
      intro d hd; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext k; simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      have hd1 := (mem_Icc.mp hd).1; have hd2 := (mem_Icc.mp hd).2
      constructor
      · rintro ⟨hkd, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hkd hd1, le_trans (Nat.le_of_dvd hd1 hkd) hd2⟩, hkd⟩
      · rintro ⟨_, hkd⟩; exact ⟨hkd, by omega⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hk_pos : 0 < k := (mem_Icc.mp hk).1
    have hbij : ((Icc 1 D).filter (fun d => k ∣ d)).card = (Icc 1 (D / k)).card := by
      refine Finset.card_bij (fun d _ => d / k) ?_ ?_ ?_
      · intro d hd; rw [mem_filter, mem_Icc] at hd; rw [mem_Icc]
        exact ⟨Nat.div_pos (Nat.le_of_dvd hd.1.1 hd.2) hk_pos, Nat.div_le_div_right hd.1.2⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        have h1 := Nat.mul_div_cancel' (mem_filter.mp hd₁).2
        have h2 := Nat.mul_div_cancel' (mem_filter.mp hd₂).2
        rw [← h1, ← h2, heq]
      · intro q hq; rw [mem_Icc] at hq
        refine ⟨k * q, mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_right k q⟩,
          Nat.mul_div_cancel_left q hk_pos⟩
        calc k * q ≤ k * (D / k) := Nat.mul_le_mul_left k hq.2
          _ ≤ D := Nat.mul_div_le D k
    rw [hbij, Nat.card_Icc]; simp
  calc ∑ d ∈ Icc 1 D, ((Nat.divisors d).card : ℝ)
      = ((∑ d ∈ Icc 1 D, (Nat.divisors d).card : ℕ) : ℝ) := by push_cast; rfl
    _ = ∑ k ∈ Icc 1 D, ((D / k : ℕ) : ℝ) := by rw [hswap]; push_cast; rfl
    _ ≤ ∑ k ∈ Icc 1 D, (D : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_pos : 0 < k := (mem_Icc.mp hk).1
        rw [mul_one_div, le_div_iff₀ (by exact_mod_cast hk_pos)]
        exact_mod_cast Nat.div_mul_le_self D k
    _ = (D : ℝ) * ∑ k ∈ Icc 1 D, (1 : ℝ) / (k : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (D : ℝ) * (1 + Real.log (D : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log hD) (Nat.cast_nonneg D)

/-- Absorb any power of `log X` into `X ^ ε`: for `ε > 0` and `k ≥ 0`,
there exists `C > 0` such that `(log X)^k ≤ C * X^ε` for all `X ≥ 2`. -/
lemma rpow_log_absorb {ε k : ℝ} (hε : 0 < ε) (hk : 0 ≤ k) :
    ∃ C > 0, ∀ X : ℝ, 2 ≤ X → (Real.log X) ^ k ≤ C * X ^ ε := by
  set m := max 1 k
  have hm_pos : 0 < m := by positivity
  have hεm : 0 < ε / m := div_pos hε hm_pos
  refine ⟨(m / ε) ^ k, by positivity, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  -- Elementary bound: (ε / m) * log X = log (X^(ε/m)) ≤ X^(ε/m)
  have h1 : (ε / m) * Real.log X ≤ X ^ (ε / m) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (ε / m))
    rw [Real.log_rpow hX_pos] at h; linarith
  have h2 : Real.log X ≤ (m / ε) * X ^ (ε / m) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hm_pos.le hε.le)
    have hcancel : (m / ε) * ((ε / m) * Real.log X) = Real.log X := by
      field_simp [hε.ne', hm_pos.ne']
    linarith
  have h3 : (Real.log X) ^ k ≤ ((m / ε) * X ^ (ε / m)) ^ k :=
    Real.rpow_le_rpow hlogX_pos.le h2 hk
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hX_pos.le] at h3
  have hexp : (ε / m) * k ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
    have hkm : k ≤ m := le_max_right 1 k
    nlinarith
  have hpow : X ^ ((ε / m) * k) ≤ X ^ ε := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
  exact le_trans h3 (mul_le_mul_of_nonneg_left hpow (by positivity))

/-! ## 2. Proposition `prop:mr_type1`: Type I Estimate -/

/-- Explicit Type I power-saving exponent `c₀(M_max, δ₁, δ₂, Δ₀) > 0`. -/
noncomputable def type1Exp (M_max : ℕ) (δ₁ δ₂ Δ₀ : ℝ) : ℝ :=
  (δ₁ * δ₂ * Δ₀ ^ 2) / (40 * (mrEmax M_max : ℝ) * (M_max : ℝ) ^ 15 * Real.log (M_max : ℝ))

lemma type1Exp_pos {M_max : ℕ} {δ₁ δ₂ Δ₀ : ℝ}
    (hM : 2 ≤ M_max) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hΔ₀ : 0 < Δ₀) :
    0 < type1Exp M_max δ₁ δ₂ Δ₀ := by
  unfold type1Exp
  have hE : (0 : ℝ) < (mrEmax M_max : ℝ) := by exact_mod_cast mrEmax_pos hM
  have hlog : 0 < Real.log (M_max : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M_max))
  have hMpos : (0 : ℝ) < (M_max : ℝ) := by exact_mod_cast (by omega : 0 < M_max)
  positivity

/-- Uniform Fourier `L^∞` bound on `Φ_K` for a balanced mixed-radix pair when `K` is large enough. -/
lemma fourierCoeff_mrPhaseTrunc_le {m : ℕ → ℕ} {γ : ℝ} {M_max : ℕ} {δ₁ δ₂ Δ₀ : ℝ} {J₀ : ℕ}
    (hb : IsMRBalanced m γ M_max δ₁ δ₂ Δ₀ J₀) {K : ℕ}
    (hK_large : max (2 * J₀ + 4) (Nat.ceil (60 * (mrEmax M_max : ℝ) / (δ₁ * δ₂)) + 4) ≤ K) :
    let B := mrPlace m K
    let Φ : ℕ → ℂ := fun x => ePhase (γ * (mrSum0 m (x % B) : ℝ))
    ∀ ξ < B, ‖D14TwoMultU2.fourierCoeff B Φ ξ‖ ≤
      Real.exp (-((δ₁ * δ₂ * Δ₀ ^ 2) / (20 * (mrEmax M_max : ℝ) * (M_max : ℝ) ^ 15)) * (K : ℝ)) := by
  intro B Φ ξ hξ
  set K₁ := K / 2
  have hK₁_ge : J₀ ≤ K₁ := by
    have : 2 * J₀ + 4 ≤ K := le_trans (le_max_left _ _) hK_large
    omega
  have hE_pos : (0 : ℝ) < (mrEmax M_max : ℝ) := by exact_mod_cast mrEmax_pos hb.hM_max
  have hE_ge1 : (1 : ℝ) ≤ (mrEmax M_max : ℝ) := by exact_mod_cast mrEmax_pos hb.hM_max
  have hΔ_le_K₁ : mrDelta δ₁ M_max K₁ ≤ K₁ := by
    unfold mrDelta
    apply Nat.floor_le_of_le
    rw [div_le_iff₀ hE_pos]
    have := hb.hδ₁_le
    nlinarith [Nat.cast_nonneg (α := ℝ) K₁]
  have hK2_le_K : K₁ + mrDelta δ₁ M_max K₁ ≤ K := by omega
  have hK_ge5 : 5 ≤ K - 0 := by
    have : 2 * J₀ + 4 ≤ K := le_trans (le_max_left _ _) hK_large
    have := hb.hJ₀; omega
  have hgood_sub : (Ico K₁ (K₁ + mrDelta δ₁ M_max K₁)).filter
      (fun j => Δ₀ ≤ distInt (((m j : ℝ) - 1) * γ)) ⊆
      (range (K - 0)).filter (fun j => Δ₀ ≤ distInt (((m (0 + j) : ℝ) - 1) * γ)) := by
    intro j hj; rw [mem_filter, mem_Ico] at hj; rw [mem_filter, mem_range]
    exact ⟨by omega, by simpa using hj.2⟩
  have hH2 := hb.hH2 K₁ hK₁_ge
  have hgood_K : (δ₂ * (mrDelta δ₁ M_max K₁ : ℝ) / (K : ℝ)) * ((K - 0 : ℕ) : ℝ) ≤
      (((range (K - 0)).filter (fun j => Δ₀ ≤ distInt (((m (0 + j) : ℝ) - 1) * γ))).card : ℝ) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    rw [Nat.sub_zero, div_mul_cancel₀ _ hK_pos.ne']
    exact le_trans hH2 (by exact_mod_cast Finset.card_le_card hgood_sub)
  have hu2 := (lem_mr_u2 hb.hm_lo hb.hm_hi hK_ge5 hb.hΔ₀_pos.le hb.hΔ₀_le hgood_K).2 ξ
  have hB_eq : mrPlace (fun j => m (0 + j)) (K - 0) = B := by
    dsimp [B]; simp [mrPlace_eq_prod]
  have hu2_ξ : ‖D14TwoMultU2.fourierCoeff B Φ ξ‖ ≤
      (1 - 4 * Δ₀ ^ 2 / (M_max : ℝ) ^ 15) ^
        ((Nat.floor ((δ₂ * (mrDelta δ₁ M_max K₁ : ℝ) / (K : ℝ) * ((K - 0 : ℕ) : ℝ) - 4) / 5) : ℝ) / 4) := by
    have h1 := hu2 (by rwa [hB_eq])
    have hm_id : (fun j => m (0 + j)) = m := by ext j; simp
    rw [hB_eq, hm_id] at h1; exact h1
  set T := Nat.floor ((δ₂ * (mrDelta δ₁ M_max K₁ : ℝ) / (K : ℝ) * ((K - 0 : ℕ) : ℝ) - 4) / 5)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hT_arg : δ₂ * (mrDelta δ₁ M_max K₁ : ℝ) / (K : ℝ) * ((K - 0 : ℕ) : ℝ) =
      δ₂ * (mrDelta δ₁ M_max K₁ : ℝ) := by
    rw [Nat.sub_zero, div_mul_cancel₀ _ hK_pos.ne']
  have hT_eq : T = Nat.floor ((δ₂ * (mrDelta δ₁ M_max K₁ : ℝ) - 4) / 5) := by
    dsimp [T]; rw [div_mul_cancel₀ _ hK_pos.ne']
  have hK_big : 60 * (mrEmax M_max : ℝ) / (δ₁ * δ₂) + 4 ≤ (K : ℝ) := by
    have h1 : Nat.ceil (60 * (mrEmax M_max : ℝ) / (δ₁ * δ₂)) + 4 ≤ K := le_trans (le_max_right _ _) hK_large
    have h2 : (Nat.ceil (60 * (mrEmax M_max : ℝ) / (δ₁ * δ₂)) : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (60 * (mrEmax M_max : ℝ) / (δ₁ * δ₂))]
  have hK₁_lb : ((K : ℝ) - 1) / 2 ≤ (K₁ : ℝ) := by
    have : 2 * K₁ + 1 ≥ K := by dsimp [K₁]; omega
    have hcast : (K : ℝ) ≤ 2 * (K₁ : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hΔ_lb : δ₁ * (K₁ : ℝ) / (mrEmax M_max : ℝ) - 1 ≤ (mrDelta δ₁ M_max K₁ : ℝ) := by
    unfold mrDelta; linarith [Nat.lt_floor_add_one (δ₁ * (K₁ : ℝ) / (mrEmax M_max : ℝ))]
  have hT_lb : (δ₁ * δ₂) / (20 * (mrEmax M_max : ℝ)) * (K : ℝ) ≤ (T : ℝ) := by
    have hfl : (δ₂ * (mrDelta δ₁ M_max K₁ : ℝ) - 4) / 5 - 1 ≤ (T : ℝ) := by
      rw [hT_eq]; linarith [Nat.lt_floor_add_one ((δ₂ * (mrDelta δ₁ M_max K₁ : ℝ) - 4) / 5)]
    have hδ12 : 0 < δ₁ * δ₂ := mul_pos hb.hδ₁_pos hb.hδ₂_pos
    have h1 : 60 * (mrEmax M_max : ℝ) ≤ δ₁ * δ₂ * ((K : ℝ) - 4) := by
      have := (div_le_iff₀ hδ12).mp (by linarith : 60 * (mrEmax M_max : ℝ) / (δ₁ * δ₂) ≤ (K : ℝ) - 4)
      linarith
    have h3 : δ₁ * δ₂ * (K₁ : ℝ) / (mrEmax M_max : ℝ) - δ₂ ≤ δ₂ * (mrDelta δ₁ M_max K₁ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hΔ_lb hb.hδ₂_pos.le
      have heq : δ₂ * (δ₁ * (K₁ : ℝ) / (mrEmax M_max : ℝ) - 1) =
          δ₁ * δ₂ * (K₁ : ℝ) / (mrEmax M_max : ℝ) - δ₂ := by ring
      linarith
    have h4 : δ₁ * δ₂ * ((K : ℝ) - 1) / (2 * (mrEmax M_max : ℝ)) ≤
        δ₁ * δ₂ * (K₁ : ℝ) / (mrEmax M_max : ℝ) := by
      have := mul_le_mul_of_nonneg_left hK₁_lb (div_nonneg hδ12.le hE_pos.le)
      have heq1 : δ₁ * δ₂ / (mrEmax M_max : ℝ) * (((K : ℝ) - 1) / 2) =
          δ₁ * δ₂ * ((K : ℝ) - 1) / (2 * (mrEmax M_max : ℝ)) := by ring
      have heq2 : δ₁ * δ₂ / (mrEmax M_max : ℝ) * (K₁ : ℝ) =
          δ₁ * δ₂ * (K₁ : ℝ) / (mrEmax M_max : ℝ) := by ring
      linarith
    have hδ12_le : δ₁ * δ₂ ≤ 1 := by nlinarith [hb.hδ₁_le, hb.hδ₂_le, hb.hδ₁_pos]
    have h5 : 15 * (mrEmax M_max : ℝ) ≤ δ₁ * δ₂ * (K : ℝ) / 4 := by linarith
    have h6 : 15 ≤ δ₁ * δ₂ * (K : ℝ) / (4 * (mrEmax M_max : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h7 : δ₁ * δ₂ / (2 * (mrEmax M_max : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h8 : δ₁ * δ₂ * ((K : ℝ) - 1) / (2 * (mrEmax M_max : ℝ)) =
        2 * (δ₁ * δ₂ * (K : ℝ) / (4 * (mrEmax M_max : ℝ))) - δ₁ * δ₂ / (2 * (mrEmax M_max : ℝ)) := by ring
    have h9 : (δ₁ * δ₂) / (20 * (mrEmax M_max : ℝ)) * (K : ℝ) =
        (δ₁ * δ₂ * (K : ℝ) / (4 * (mrEmax M_max : ℝ))) / 5 := by ring
    have := hb.hδ₂_le
    linarith
  -- Convert (1 - u)^(T/4) ≤ exp (-u * T / 4) using 1 - u ≤ exp (-u)
  set u := 4 * Δ₀ ^ 2 / (M_max : ℝ) ^ 15
  have hu_nn : 0 ≤ u := by positivity
  have hM2_nat := hb.hM_max
  have hM1 : (1 : ℝ) ≤ (M_max : ℝ) ^ 15 :=
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ M_max))
  have hu_lt1 : u < 1 := by
    dsimp [u]; rw [div_lt_one (by positivity)]
    have hM2 : (2 : ℝ) ^ 15 ≤ (M_max : ℝ) ^ 15 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb.hM_max) 15
    have hΔ_sq : 4 * Δ₀ ^ 2 ≤ 1 := by nlinarith [hb.hΔ₀_pos, hb.hΔ₀_le]
    linarith [show (1 : ℝ) < (2 : ℝ) ^ 15 by norm_num]
  have h1u_pos : 0 < 1 - u := by linarith
  have hexp_base : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpow_le : (1 - u) ^ ((T : ℝ) / 4) ≤ Real.exp (-u * ((T : ℝ) / 4)) := by
    calc (1 - u) ^ ((T : ℝ) / 4)
        ≤ (Real.exp (-u)) ^ ((T : ℝ) / 4) := Real.rpow_le_rpow h1u_pos.le hexp_base (by positivity)
      _ = Real.exp (-u * ((T : ℝ) / 4)) := by rw [← Real.exp_mul]
  have hexp_mono : Real.exp (-u * ((T : ℝ) / 4)) ≤
      Real.exp (-((δ₁ * δ₂ * Δ₀ ^ 2) / (20 * (mrEmax M_max : ℝ) * (M_max : ℝ) ^ 15)) * (K : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hmul : u * ((δ₁ * δ₂) / (20 * (mrEmax M_max : ℝ)) * (K : ℝ) / 4) ≤ u * ((T : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hT_lb (by norm_num)) hu_nn
    have heq : u * ((δ₁ * δ₂) / (20 * (mrEmax M_max : ℝ)) * (K : ℝ) / 4) =
        ((δ₁ * δ₂ * Δ₀ ^ 2) / (20 * (mrEmax M_max : ℝ) * (M_max : ℝ) ^ 15)) * (K : ℝ) := by
      dsimp [u]; ring
    linarith
  exact le_trans hu2_ξ (le_trans hpow_le hexp_mono)

/-- **Paper: D14 `prop:mr_type1` (Type I estimate)**:
For a `(δ₁, δ₂, Δ₀, J₀)`-balanced mixed-radix pair `(m, γ)`, with explicit exponent
`c₀ := type1Exp M_max δ₁ δ₂ Δ₀ > 0`, there exists `C > 0` (depending only on
`δ₁, δ₂, Δ₀, J₀, M_max`) such that for all `X ≥ 2`, `α : ℝ`, `1 ≤ D ≤ X`, and any
`a : ℕ → ℂ` with `‖a d‖ ≤ τ(d) + log (2 d)` for `1 ≤ d ≤ D`,
`‖∑ d ∈ Icc 1 D, a d * ∑ n ∈ Icc 1 ⌊X/d⌋, e(γ s_m(dn) + α dn)‖ ≤ C * D * X^(1 - c₀) * (log X)^3`. -/
theorem prop_mr_type1 {m : ℕ → ℕ} {γ : ℝ} {M_max : ℕ} {δ₁ δ₂ Δ₀ : ℝ} {J₀ : ℕ}
    (hb : IsMRBalanced m γ M_max δ₁ δ₂ Δ₀ J₀) :
    let c₀ := type1Exp M_max δ₁ δ₂ Δ₀
    0 < c₀ ∧ ∃ C > 0, ∀ (X : ℝ), 2 ≤ X → ∀ (α : ℝ) (D : ℕ), 1 ≤ D → (D : ℝ) ≤ X →
      ∀ (a : ℕ → ℂ), (∀ d ∈ Icc 1 D, ‖a d‖ ≤ ((Nat.divisors d).card : ℝ) + Real.log (2 * (d : ℝ))) →
        ‖∑ d ∈ Icc 1 D, a d * ∑ n ∈ Icc 1 (Nat.floor (X / (d : ℝ))),
          ePhase (γ * (mrSum0 m (d * n) : ℝ) + α * ((d * n : ℕ) : ℝ))‖ ≤
        C * (D : ℝ) * X ^ (1 - c₀) * (Real.log X) ^ 3 := by
  intro c₀
  have hc₀_pos : 0 < c₀ := type1Exp_pos hb.hM_max hb.hδ₁_pos hb.hδ₂_pos hb.hΔ₀_pos
  refine ⟨hc₀_pos, ?_⟩
  -- Threshold K₀ so that K ≥ K₀ implies fourierCoeff_mrPhaseTrunc_le applies
  set K₀ := max (2 * J₀ + 4) (Nat.ceil (60 * (mrEmax M_max : ℝ) / (δ₁ * δ₂)) + 4)
  set X₀ : ℝ := max 2 ((M_max : ℝ) ^ K₀)
  have hX₀_ge2 : 2 ≤ X₀ := le_max_left _ _
  -- Explicit constant C covering both X ≥ X₀ and 2 ≤ X < X₀
  set C₁ : ℝ := 20 * (2 + 4 * (M_max : ℝ)) * (1 + Real.log (2 * (M_max : ℝ)) / Real.log 2)
  set C₂ : ℝ := 20 * X₀ ^ c₀ / (Real.log 2) ^ 2
  refine ⟨max C₁ C₂, by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hX₀_pos : 0 < X₀ := by linarith
    have hC₂_pos : 0 < C₂ := by positivity
    exact lt_of_lt_of_le hC₂_pos (le_max_right _ _), ?_⟩
  intro X hX α D hD1 hDX a ha
  have hX_pos : 0 < X := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX_ge : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le hlog2_pos hlogX_ge
  -- Bound ∑_{d=1}^D ‖a d‖ ≤ 5 * D * log (2 * X) ≤ 10 * D * log X
  have ha_sum : ∑ d ∈ Icc 1 D, ‖a d‖ ≤ 10 * (D : ℝ) * Real.log X := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hlogD_le : Real.log (D : ℝ) ≤ Real.log X := Real.log_le_log hD_pos hDX
    have hlog2_le : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2D : Real.log (2 * (D : ℝ)) ≤ 2 * Real.log X := by
      rw [Real.log_mul (by norm_num) hD_pos.ne']; linarith
    calc ∑ d ∈ Icc 1 D, ‖a d‖
        ≤ ∑ d ∈ Icc 1 D, (((Nat.divisors d).card : ℝ) + Real.log (2 * (d : ℝ))) :=
          Finset.sum_le_sum ha
      _ = (∑ d ∈ Icc 1 D, ((Nat.divisors d).card : ℝ)) + ∑ d ∈ Icc 1 D, Real.log (2 * (d : ℝ)) :=
          Finset.sum_add_distrib
      _ ≤ (D : ℝ) * (1 + Real.log (D : ℝ)) + (D : ℝ) * Real.log (2 * (D : ℝ)) := by
          refine add_le_add (sum_card_divisors_le hD1) ?_
          calc ∑ d ∈ Icc 1 D, Real.log (2 * (d : ℝ))
              ≤ ∑ _d ∈ Icc 1 D, Real.log (2 * (D : ℝ)) := by
                refine Finset.sum_le_sum fun d hd => ?_
                have hd1 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
                have hd2 : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast (mem_Icc.mp hd).2
                exact Real.log_le_log (by positivity) (by linarith)
            _ = (D : ℝ) * Real.log (2 * (D : ℝ)) := by simp [Nat.card_Icc]
      _ ≤ 10 * (D : ℝ) * Real.log X := by nlinarith
  by_cases hX_big : X₀ ≤ X
  · -- Large X ≥ X₀: choose least K with mrPlace m K > ⌊X⌋
    have hex_K : ∃ K : ℕ, Nat.floor X < mrPlace m K := by
      refine ⟨Nat.floor X + 1, ?_⟩
      have hpow : 2 ^ (Nat.floor X + 1) ≤ mrPlace m (Nat.floor X + 1) := by
        rw [mrPlace_eq_prod]
        calc 2 ^ (Nat.floor X + 1) = ∏ _j ∈ range (Nat.floor X + 1), 2 := by simp
          _ ≤ ∏ j ∈ range (Nat.floor X + 1), m j := Finset.prod_le_prod fun j _ => hb.hm_lo j
      have hlt : Nat.floor X < 2 ^ (Nat.floor X + 1) :=
        lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
      exact lt_of_lt_of_le hlt hpow
    classical
    set K := Nat.find hex_K
    have hMK_gt : Nat.floor X < mrPlace m K := Nat.find_spec hex_K
    have hMK_gt_X : X < (mrPlace m K : ℝ) := by
      have h1 : (Nat.floor X : ℝ) + 1 ≤ (mrPlace m K : ℝ) := by exact_mod_cast hMK_gt
      linarith [Nat.lt_floor_add_one X]
    have hM2 := hb.hM_max
    have hK_pos : 1 ≤ K := by
      by_contra h0; have hK0 : K = 0 := by omega
      have hMK1 : mrPlace m K = 1 := by rw [hK0]; rfl
      have h2 : 2 ≤ Nat.floor X := Nat.le_floor (show ((2 : ℕ) : ℝ) ≤ X by norm_num; exact hX)
      omega
    have hMK_le : (mrPlace m K : ℝ) ≤ (M_max : ℝ) * X := by
      have hprev : mrPlace m (K - 1) ≤ Nat.floor X := Nat.le_of_not_lt (Nat.find_min hex_K (by omega))
      have hstep : mrPlace m K = mrPlace m (K - 1) * m (K - 1) := by
        have := mrPlace_add m (K - 1) 1
        rw [show K - 1 + 1 = K by omega] at this
        simpa [mrPlace_eq_prod] using this
      rw [hstep, Nat.cast_mul]
      have h1 : (mrPlace m (K - 1) : ℝ) ≤ X := le_trans (by exact_mod_cast hprev) (Nat.floor_le hX_pos.le)
      have h2 : (m (K - 1) : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hb.hm_hi (K - 1)
      nlinarith
    have hMK_ub_pow : (mrPlace m K : ℝ) ≤ (M_max : ℝ) ^ K := by
      have hnat : mrPlace m K ≤ M_max ^ K := by
        rw [mrPlace_eq_prod]
        calc ∏ j ∈ range K, m j ≤ ∏ _j ∈ range K, M_max := Finset.prod_le_prod fun j _ => hb.hm_hi j
          _ = M_max ^ K := by simp
      exact_mod_cast hnat
    have hK_ge_K₀ : K₀ ≤ K := by
      by_contra hlt; push Not at hlt
      have h1 : (M_max : ℝ) ^ K ≤ (M_max : ℝ) ^ K₀ :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ M_max)) hlt.le
      have h2 : (M_max : ℝ) ^ K₀ ≤ X := le_trans (le_max_right _ _) hX_big
      linarith
    have hK_log : Real.log X / Real.log (M_max : ℝ) ≤ (K : ℝ) := by
      have hlogM : 0 < Real.log (M_max : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M_max))
      rw [div_le_iff₀ hlogM]
      have h1 := Real.log_le_log hX_pos (le_trans hMK_gt_X.le hMK_ub_pow)
      rwa [Real.log_pow] at h1
    -- Fourier L^∞ bound on Φ_K: ≤ X ^ (-c₀)
    set B := mrPlace m K
    have hB_pos : 0 < B := mrPlace_pos hb.hm_lo K
    set Φ : ℕ → ℂ := fun x => ePhase (γ * (mrSum0 m (x % B) : ℝ))
    have hΦ_inf : ∀ ξ < B, ‖D14TwoMultU2.fourierCoeff B Φ ξ‖ ≤ X ^ (-c₀) := by
      intro ξ hξ
      have hbd := fourierCoeff_mrPhaseTrunc_le hb hK_ge_K₀ ξ hξ
      refine le_trans hbd ?_
      rw [Real.rpow_def_of_pos hX_pos]
      apply Real.exp_le_exp.mpr
      have hc0_eq : c₀ = (δ₁ * δ₂ * Δ₀ ^ 2) / (40 * (mrEmax M_max : ℝ) * (M_max : ℝ) ^ 15 * Real.log (M_max : ℝ)) := rfl
      have hlogM : 0 < Real.log (M_max : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M_max))
      have hmul : ((δ₁ * δ₂ * Δ₀ ^ 2) / (20 * (mrEmax M_max : ℝ) * (M_max : ℝ) ^ 15)) * (Real.log X / Real.log (M_max : ℝ)) ≤
          ((δ₁ * δ₂ * Δ₀ ^ 2) / (20 * (mrEmax M_max : ℝ) * (M_max : ℝ) ^ 15)) * (K : ℝ) :=
        mul_le_mul_of_nonneg_left hK_log (by
          have : (0 : ℝ) < (mrEmax M_max : ℝ) := by exact_mod_cast mrEmax_pos hb.hM_max
          have : (0 : ℝ) < (M_max : ℝ) := by exact_mod_cast (by omega : 0 < M_max)
          have := hb.hδ₁_pos; have := hb.hδ₂_pos; have := hb.hΔ₀_pos
          positivity)
      have hhalf : Real.log X * c₀ ≤
          ((δ₁ * δ₂ * Δ₀ ^ 2) / (20 * (mrEmax M_max : ℝ) * (M_max : ℝ) ^ 15)) * (Real.log X / Real.log (M_max : ℝ)) := by
        rw [hc0_eq]
        have hpos_f : 0 ≤ (δ₁ * δ₂ * Δ₀ ^ 2) / (40 * (mrEmax M_max : ℝ) * (M_max : ℝ) ^ 15 * Real.log (M_max : ℝ)) * Real.log X := by
          have : (0 : ℝ) < (mrEmax M_max : ℝ) := by exact_mod_cast mrEmax_pos hb.hM_max
          have : (0 : ℝ) < (M_max : ℝ) := by exact_mod_cast (by omega : 0 < M_max)
          have := hb.hδ₁_pos; have := hb.hδ₂_pos; have := hb.hΔ₀_pos
          positivity
        have heq : ((δ₁ * δ₂ * Δ₀ ^ 2) / (20 * (mrEmax M_max : ℝ) * (M_max : ℝ) ^ 15)) * (Real.log X / Real.log (M_max : ℝ)) =
            2 * ((δ₁ * δ₂ * Δ₀ ^ 2) / (40 * (mrEmax M_max : ℝ) * (M_max : ℝ) ^ 15 * Real.log (M_max : ℝ)) * Real.log X) := by
          field_simp [hlogM.ne']; ring
        linarith
      linarith
    -- Bound each inner sum over n ∈ Icc 1 ⌊X/d⌋
    have hinner : ∀ d ∈ Icc 1 D,
        ‖∑ n ∈ Icc 1 (Nat.floor (X / (d : ℝ))),
          ePhase (γ * (mrSum0 m (d * n) : ℝ) + α * ((d * n : ℕ) : ℝ))‖ ≤
        (2 + 4 * (M_max : ℝ)) * (1 + Real.log (2 * (M_max : ℝ)) / Real.log 2) *
          X ^ (1 - c₀) * Real.log X := by
      intro d hd
      set N := Nat.floor (X / (d : ℝ))
      have hd_pos : 0 < d := (mem_Icc.mp hd).1
      have hIcc_eq : Icc 1 N = Ico 1 (N + 1) := rfl
      rw [hIcc_eq]
      -- Since d * n ≤ X < B, ePhase (γ * s_m(dn)) = Φ(dn)
      have hrew : ∀ n ∈ Ico 1 (N + 1),
          ePhase (γ * (mrSum0 m (d * n) : ℝ) + α * ((d * n : ℕ) : ℝ)) =
          (∑ ξ ∈ range B, D14TwoMultU2.fourierCoeff B Φ ξ * ePhase (((ξ * (d * n) : ℕ) : ℝ) / (B : ℝ))) *
            ePhase (α * ((d * n : ℕ) : ℝ)) := by
        intro n hn
        have hn_le : n ≤ N := by have := (mem_Ico.mp hn).2; omega
        have hdn_le : (d * n : ℕ) < B := by
          have h1 : (n : ℝ) ≤ X / (d : ℝ) := le_trans (by exact_mod_cast hn_le) (Nat.floor_le (by positivity))
          have h2 : ((d * n : ℕ) : ℝ) ≤ X := by
            rw [Nat.cast_mul]; exact (le_div_iff₀' (by exact_mod_cast hd_pos)).mp h1
          exact_mod_cast lt_of_le_of_lt h2 hMK_gt_X
        rw [← fourier_inversion_mod hB_pos Φ (d * n), Nat.mod_eq_of_lt hdn_le]
        dsimp [Φ]; rw [Nat.mod_eq_of_lt hdn_le, ← ePhase_add]
      rw [Finset.sum_congr rfl hrew]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hpull : ∀ ξ ∈ range B,
          ∑ n ∈ Ico 1 (N + 1), D14TwoMultU2.fourierCoeff B Φ ξ * ePhase (((ξ * (d * n) : ℕ) : ℝ) / (B : ℝ)) *
            ePhase (α * ((d * n : ℕ) : ℝ)) =
          D14TwoMultU2.fourierCoeff B Φ ξ *
            ∑ n ∈ Ico 1 (N + 1), ePhase ((α * (d : ℝ) + (d : ℝ) * (ξ : ℝ) / (B : ℝ)) * (n : ℝ)) := by
        intro ξ _; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_assoc, ← ePhase_add]; congr 2; push_cast; ring
      rw [Finset.sum_congr rfl hpull]
      have htri : ‖∑ ξ ∈ range B, D14TwoMultU2.fourierCoeff B Φ ξ *
            ∑ n ∈ Ico 1 (N + 1), ePhase ((α * (d : ℝ) + (d : ℝ) * (ξ : ℝ) / (B : ℝ)) * (n : ℝ))‖ ≤
          X ^ (-c₀) * ∑ ξ ∈ range B,
            ‖∑ n ∈ Ico 1 (N + 1), ePhase ((α * (d : ℝ) + (d : ℝ) * (ξ : ℝ) / (B : ℝ)) * (n : ℝ))‖ := by
        calc _ ≤ ∑ ξ ∈ range B, ‖D14TwoMultU2.fourierCoeff B Φ ξ *
                ∑ n ∈ Ico 1 (N + 1), ePhase ((α * (d : ℝ) + (d : ℝ) * (ξ : ℝ) / (B : ℝ)) * (n : ℝ))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ ξ ∈ range B, X ^ (-c₀) *
                ‖∑ n ∈ Ico 1 (N + 1), ePhase ((α * (d : ℝ) + (d : ℝ) * (ξ : ℝ) / (B : ℝ)) * (n : ℝ))‖ := by
              refine Finset.sum_le_sum fun ξ hξ => ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hΦ_inf ξ (mem_range.mp hξ)) (norm_nonneg _)
          _ = _ := by rw [← Finset.mul_sum]
      have hdir := dirichlet_l1_mod_le_len hB_pos d (α * (d : ℝ)) 1 (N + 1)
      have hcard_N : ((Ico 1 (N + 1)).card : ℝ) = (N : ℝ) := by rw [Nat.card_Ico]; simp
      rw [hcard_N] at hdir
      have hgcd_N : (Nat.gcd d B : ℝ) * (N : ℝ) ≤ X := by
        have h1 : (Nat.gcd d B : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.gcd_le_left B hd_pos
        have h2 : (d : ℝ) * (N : ℝ) ≤ X := by
          have := Nat.floor_le (by positivity : 0 ≤ X / (d : ℝ))
          exact (le_div_iff₀' (by exact_mod_cast hd_pos)).mp this
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have hM2r : (2 : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hM2
      have hlog2M_nn : 0 ≤ Real.log (2 * (M_max : ℝ)) := Real.log_nonneg (by linarith)
      have hlog2B : Real.log (2 * (B : ℝ)) ≤ (1 + Real.log (2 * (M_max : ℝ)) / Real.log 2) * Real.log X := by
        have h1 : 2 * (B : ℝ) ≤ (2 * (M_max : ℝ)) * X := by linarith
        have h2 := Real.log_le_log (by positivity) h1
        have h2M_ne : (2 * (M_max : ℝ)) ≠ 0 := by positivity
        rw [Real.log_mul h2M_ne hX_pos.ne'] at h2
        have h3 : Real.log (2 * (M_max : ℝ)) ≤ (Real.log (2 * (M_max : ℝ)) / Real.log 2) * Real.log X := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; nlinarith
        linarith
      have hX_split : X ^ (-c₀) * X = X ^ (1 - c₀) := by
        rw [show X ^ (-c₀) * X = X ^ (1 : ℝ) * X ^ (-c₀) by rw [Real.rpow_one, mul_comm],
            ← Real.rpow_add hX_pos]; ring_nf
      have h1_le_log : (1 : ℝ) ≤ (1 + Real.log (2 * (M_max : ℝ)) / Real.log 2) * Real.log X := by
        have hlog2M_ge : Real.log 2 ≤ Real.log (2 * (M_max : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
        have hrat : 1 ≤ Real.log (2 * (M_max : ℝ)) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2M_ge
        have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith
      have hdir_X : 2 * (Nat.gcd d B : ℝ) * (N : ℝ) + 4 * (B : ℝ) * Real.log (2 * (B : ℝ)) ≤
          (2 + 4 * (M_max : ℝ)) * (1 + Real.log (2 * (M_max : ℝ)) / Real.log 2) * X * Real.log X := by
        have hB_log : (B : ℝ) * Real.log (2 * (B : ℝ)) ≤
            (M_max : ℝ) * X * ((1 + Real.log (2 * (M_max : ℝ)) / Real.log 2) * Real.log X) :=
          mul_le_mul hMK_le hlog2B (Real.log_nonneg (by have : (1 : ℝ) ≤ (B : ℝ) := Nat.one_le_cast.mpr hB_pos; linarith)) (by positivity)
        nlinarith
      calc _ ≤ X ^ (-c₀) * ((2 + 4 * (M_max : ℝ)) * (1 + Real.log (2 * (M_max : ℝ)) / Real.log 2) * X * Real.log X) :=
            le_trans htri (mul_le_mul_of_nonneg_left (le_trans hdir hdir_X) (by positivity))
        _ = (2 + 4 * (M_max : ℝ)) * (1 + Real.log (2 * (M_max : ℝ)) / Real.log 2) * (X ^ (-c₀) * X) * Real.log X := by ring
        _ = _ := by rw [hX_split]
    -- Sum over d ∈ Icc 1 D
    have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hM2r : (2 : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hM2
    have hlog2M_nn : 0 ≤ Real.log (2 * (M_max : ℝ)) := Real.log_nonneg (by linarith)
    calc ‖∑ d ∈ Icc 1 D, a d * ∑ n ∈ Icc 1 (Nat.floor (X / (d : ℝ))),
            ePhase (γ * (mrSum0 m (d * n) : ℝ) + α * ((d * n : ℕ) : ℝ))‖
        ≤ ∑ d ∈ Icc 1 D, ‖a d‖ * ‖∑ n ∈ Icc 1 (Nat.floor (X / (d : ℝ))),
            ePhase (γ * (mrSum0 m (d * n) : ℝ) + α * ((d * n : ℕ) : ℝ))‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun d _ => by rw [norm_mul])
      _ ≤ ∑ d ∈ Icc 1 D, ‖a d‖ *
            ((2 + 4 * (M_max : ℝ)) * (1 + Real.log (2 * (M_max : ℝ)) / Real.log 2) *
              X ^ (1 - c₀) * Real.log X) :=
          Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hinner d hd) (norm_nonneg _)
      _ = (∑ d ∈ Icc 1 D, ‖a d‖) *
            ((2 + 4 * (M_max : ℝ)) * (1 + Real.log (2 * (M_max : ℝ)) / Real.log 2) *
              X ^ (1 - c₀) * Real.log X) := by rw [← Finset.sum_mul]
      _ ≤ (10 * (D : ℝ) * Real.log X) *
            ((2 + 4 * (M_max : ℝ)) * (1 + Real.log (2 * (M_max : ℝ)) / Real.log 2) *
              X ^ (1 - c₀) * Real.log X) :=
          mul_le_mul_of_nonneg_right ha_sum (by positivity)
      _ ≤ C₁ * (D : ℝ) * X ^ (1 - c₀) * (Real.log X) ^ 3 := by
          dsimp [C₁]
          have hsq_le_cube : (Real.log X) ^ 2 ≤ 2 * (Real.log X) ^ 3 := by nlinarith
          have hnn : 0 ≤ (D : ℝ) * (2 + 4 * (M_max : ℝ)) *
              (1 + Real.log (2 * (M_max : ℝ)) / Real.log 2) * X ^ (1 - c₀) := by positivity
          have hlhs : 10 * (D : ℝ) * Real.log X *
              ((2 + 4 * (M_max : ℝ)) * (1 + Real.log (2 * (M_max : ℝ)) / Real.log 2) *
                X ^ (1 - c₀) * Real.log X) =
              10 * ((D : ℝ) * (2 + 4 * (M_max : ℝ)) *
                (1 + Real.log (2 * (M_max : ℝ)) / Real.log 2) * X ^ (1 - c₀)) * (Real.log X) ^ 2 := by ring
          have hrhs : 20 * (2 + 4 * (M_max : ℝ)) * (1 + Real.log (2 * (M_max : ℝ)) / Real.log 2) *
              (D : ℝ) * X ^ (1 - c₀) * (Real.log X) ^ 3 =
              10 * ((D : ℝ) * (2 + 4 * (M_max : ℝ)) *
                (1 + Real.log (2 * (M_max : ℝ)) / Real.log 2) * X ^ (1 - c₀)) * (2 * (Real.log X) ^ 3) := by ring
          rw [hlhs, hrhs]; exact mul_le_mul_of_nonneg_left hsq_le_cube (by positivity)
      _ ≤ max C₁ C₂ * (D : ℝ) * X ^ (1 - c₀) * (Real.log X) ^ 3 := by
          have := le_max_left C₁ C₂
          have hnn : 0 ≤ (D : ℝ) * X ^ (1 - c₀) * (Real.log X) ^ 3 := by positivity
          nlinarith
  · -- Bounded X < X₀: trivial bound folds into C₂
    push Not at hX_big
    have htriv : ∀ d ∈ Icc 1 D,
        ‖∑ n ∈ Icc 1 (Nat.floor (X / (d : ℝ))),
          ePhase (γ * (mrSum0 m (d * n) : ℝ) + α * ((d * n : ℕ) : ℝ))‖ ≤ X := by
      intro d hd
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
      calc _ ≤ ∑ _n ∈ Icc 1 (Nat.floor (X / (d : ℝ))), (1 : ℝ) :=
              le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => (ePhase_norm _).le)
        _ = (Nat.floor (X / (d : ℝ)) : ℝ) := by simp [Nat.card_Icc]
        _ ≤ X / (d : ℝ) := Nat.floor_le (by positivity)
        _ ≤ X := div_le_self hX_pos.le hd1
    have hX_pow : X ≤ X₀ ^ c₀ * X ^ (1 - c₀) := by
      have h1 : X ^ c₀ ≤ X₀ ^ c₀ := Real.rpow_le_rpow hX_pos.le hX_big.le hc₀_pos.le
      have h2 : X = X ^ c₀ * X ^ (1 - c₀) := by
        rw [← Real.rpow_add hX_pos, add_sub_cancel, Real.rpow_one]
      conv_lhs => rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hX_pos.le _)
    have hlog_sq : (Real.log 2) ^ 2 ≤ (Real.log X) ^ 2 := by nlinarith
    calc ‖∑ d ∈ Icc 1 D, a d * ∑ n ∈ Icc 1 (Nat.floor (X / (d : ℝ))),
            ePhase (γ * (mrSum0 m (d * n) : ℝ) + α * ((d * n : ℕ) : ℝ))‖
        ≤ (∑ d ∈ Icc 1 D, ‖a d‖) * X := by
          rw [Finset.sum_mul]
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun d hd => ?_)
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (htriv d hd) (norm_nonneg _)
      _ ≤ (10 * (D : ℝ) * Real.log X) * (X₀ ^ c₀ * X ^ (1 - c₀)) :=
          mul_le_mul ha_sum hX_pow hX_pos.le (by positivity)
      _ ≤ C₂ * (D : ℝ) * X ^ (1 - c₀) * (Real.log X) ^ 3 := by
          dsimp [C₂]
          have h1 : (Real.log X) ≤ ((Real.log X) ^ 3) / (Real.log 2) ^ 2 := by
            rw [le_div_iff₀ (pow_pos hlog2_pos 2)]
            nlinarith
          have hnn : 0 ≤ 10 * (D : ℝ) * X₀ ^ c₀ * X ^ (1 - c₀) := by positivity
          have hlhs : 10 * (D : ℝ) * Real.log X * (X₀ ^ c₀ * X ^ (1 - c₀)) =
              (10 * (D : ℝ) * X₀ ^ c₀ * X ^ (1 - c₀)) * Real.log X := by ring
          have hrhs : 20 * X₀ ^ c₀ / Real.log 2 ^ 2 * (D : ℝ) * X ^ (1 - c₀) * Real.log X ^ 3 =
              2 * ((10 * (D : ℝ) * X₀ ^ c₀ * X ^ (1 - c₀)) * (Real.log X ^ 3 / Real.log 2 ^ 2)) := by ring
          rw [hlhs, hrhs]
          have := mul_le_mul_of_nonneg_left h1 hnn
          nlinarith
      _ ≤ max C₁ C₂ * (D : ℝ) * X ^ (1 - c₀) * (Real.log X) ^ 3 := by
          have := le_max_right C₁ C₂
          have hnn : 0 ≤ (D : ℝ) * X ^ (1 - c₀) * (Real.log X) ^ 3 := by positivity
          nlinarith

/-! ## 3. Proposition `prop:mr_type2`: Type II Bilinear Estimate -/

/-- Explicit Type II exponents `c₁, c₂, c_II` depending only on `M_max, δ₁, δ₂, Δ₀, η₀`. -/
noncomputable def type2C1 (M_max : ℕ) (δ₁ η₀ : ℝ) : ℝ :=
  (δ₁ * η₀ * Real.log 2) / (4 * (mrEmax M_max : ℝ) * Real.log (M_max : ℝ))

noncomputable def type2C2 (M_max : ℕ) (δ₁ δ₂ Δ₀ η₀ : ℝ) : ℝ :=
  (δ₁ * δ₂ * Δ₀ ^ 2 * η₀) / (80 * (mrEmax M_max : ℝ) * (M_max : ℝ) ^ 15 * Real.log (M_max : ℝ))

noncomputable def type2Exp (M_max : ℕ) (δ₁ δ₂ Δ₀ η₀ : ℝ) : ℝ :=
  min (type2C1 M_max δ₁ η₀) (type2C2 M_max δ₁ δ₂ Δ₀ η₀) / 48

lemma type2C1_pos {M_max : ℕ} {δ₁ η₀ : ℝ} (hM : 2 ≤ M_max) (hδ₁ : 0 < δ₁) (hη₀ : 0 < η₀) :
    0 < type2C1 M_max δ₁ η₀ := by
  unfold type2C1
  have hE : (0 : ℝ) < (mrEmax M_max : ℝ) := by exact_mod_cast mrEmax_pos hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM : 0 < Real.log (M_max : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M_max))
  positivity

lemma type2C2_pos {M_max : ℕ} {δ₁ δ₂ Δ₀ η₀ : ℝ}
    (hM : 2 ≤ M_max) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hΔ₀ : 0 < Δ₀) (hη₀ : 0 < η₀) :
    0 < type2C2 M_max δ₁ δ₂ Δ₀ η₀ := by
  unfold type2C2
  have hE : (0 : ℝ) < (mrEmax M_max : ℝ) := by exact_mod_cast mrEmax_pos hM
  have hlogM : 0 < Real.log (M_max : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M_max))
  have hMpos : (0 : ℝ) < (M_max : ℝ) := by exact_mod_cast (by omega : 0 < M_max)
  positivity

lemma type2Exp_pos {M_max : ℕ} {δ₁ δ₂ Δ₀ η₀ : ℝ}
    (hM : 2 ≤ M_max) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hΔ₀ : 0 < Δ₀) (hη₀ : 0 < η₀) :
    0 < type2Exp M_max δ₁ δ₂ Δ₀ η₀ := by
  unfold type2Exp
  exact div_pos (lt_min (type2C1_pos hM hδ₁ hη₀) (type2C2_pos hM hδ₁ hδ₂ hΔ₀ hη₀)) (by norm_num)

/-- Choosing `K₁ ≥ J₀` and `K₂ := K₁ + Δ(K₁)` so that `T_mod ≤ M_{K₂} < M_max^2 * T_mod`. -/
lemma choose_halfscale_K {m : ℕ → ℕ} {γ : ℝ} {M_max : ℕ} {δ₁ δ₂ Δ₀ : ℝ} {J₀ : ℕ}
    (hb : IsMRBalanced m γ M_max δ₁ δ₂ Δ₀ J₀) {T_mod : ℕ}
    (hT_ge : mrPlace m (J₀ + mrDelta δ₁ M_max J₀) ≤ T_mod) (hT_pos : 0 < T_mod) :
    ∃ K₁ : ℕ, J₀ ≤ K₁ ∧
      T_mod ≤ mrPlace m (K₁ + mrDelta δ₁ M_max K₁) ∧
      mrPlace m (K₁ + mrDelta δ₁ M_max K₁) < M_max ^ 2 * T_mod := by
  classical
  have hex : ∃ k : ℕ, J₀ ≤ k ∧ T_mod ≤ mrPlace m (k + mrDelta δ₁ M_max k) := by
    refine ⟨max J₀ T_mod, le_max_left _ _, ?_⟩
    have hpow : 2 ^ (max J₀ T_mod + mrDelta δ₁ M_max (max J₀ T_mod)) ≤
        mrPlace m (max J₀ T_mod + mrDelta δ₁ M_max (max J₀ T_mod)) := by
      rw [mrPlace_eq_prod]
      calc 2 ^ _ = ∏ _j ∈ range _, 2 := by simp
        _ ≤ ∏ j ∈ range _, m j := Finset.prod_le_prod fun j _ => hb.hm_lo j
    have hlt : T_mod < 2 ^ (max J₀ T_mod + mrDelta δ₁ M_max (max J₀ T_mod)) :=
      lt_of_le_of_lt (le_trans (le_max_right J₀ T_mod) (Nat.le_add_right _ _)) Nat.lt_two_pow_self
    exact le_trans hlt.le hpow
  set K₁ := Nat.find hex
  have hspec := Nat.find_spec hex
  refine ⟨K₁, hspec.1, hspec.2, ?_⟩
  by_cases hJ : K₁ = J₀
  · have hle : mrPlace m (K₁ + mrDelta δ₁ M_max K₁) ≤ T_mod := by rw [hJ]; exact hT_ge
    have hM2 := hb.hM_max
    have hMsq : 4 ≤ M_max ^ 2 := by nlinarith
    nlinarith
  · have hK₁_gt : J₀ < K₁ := lt_of_le_of_ne hspec.1 (Ne.symm hJ)
    have hprev : mrPlace m ((K₁ - 1) + mrDelta δ₁ M_max (K₁ - 1)) < T_mod := by
      have hmin := Nat.find_min hex (show K₁ - 1 < K₁ by omega)
      push Not at hmin; exact hmin (by omega)
    -- Δ(K₁) ≤ Δ(K₁ - 1) + 1 because δ₁ / E_max ≤ 1
    have hE_pos : (0 : ℝ) < (mrEmax M_max : ℝ) := by exact_mod_cast mrEmax_pos hb.hM_max
    have hE_ge1 : (1 : ℝ) ≤ (mrEmax M_max : ℝ) := by exact_mod_cast mrEmax_pos hb.hM_max
    have hΔ_step : mrDelta δ₁ M_max K₁ ≤ mrDelta δ₁ M_max (K₁ - 1) + 1 := by
      unfold mrDelta
      have hfl := Nat.lt_floor_add_one (δ₁ * ((K₁ - 1 : ℕ) : ℝ) / (mrEmax M_max : ℝ))
      have hsub : ((K₁ - 1 : ℕ) : ℝ) = (K₁ : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hratio : δ₁ / (mrEmax M_max : ℝ) ≤ 1 := by rw [div_le_one hE_pos]; linarith [hb.hδ₁_le]
      have hlt : δ₁ * (K₁ : ℝ) / (mrEmax M_max : ℝ) <
          (Nat.floor (δ₁ * ((K₁ - 1 : ℕ) : ℝ) / (mrEmax M_max : ℝ)) : ℝ) + 2 := by
        have hfl' : δ₁ * ((K₁ : ℝ) - 1) / (mrEmax M_max : ℝ) <
            (Nat.floor (δ₁ * ((K₁ - 1 : ℕ) : ℝ) / (mrEmax M_max : ℝ)) : ℝ) + 1 := by
          simpa only [hsub] using hfl
        have heq : δ₁ * (K₁ : ℝ) / (mrEmax M_max : ℝ) =
            δ₁ * ((K₁ : ℝ) - 1) / (mrEmax M_max : ℝ) + δ₁ / (mrEmax M_max : ℝ) := by ring
        linarith
      have hnat : Nat.floor (δ₁ * (K₁ : ℝ) / (mrEmax M_max : ℝ)) <
          Nat.floor (δ₁ * ((K₁ - 1 : ℕ) : ℝ) / (mrEmax M_max : ℝ)) + 2 := by
        apply (Nat.floor_lt (div_nonneg (mul_nonneg hb.hδ₁_pos.le (Nat.cast_nonneg _)) hE_pos.le)).mpr
        push_cast; linarith
      omega
    set A := (K₁ - 1) + mrDelta δ₁ M_max (K₁ - 1)
    set B := K₁ + mrDelta δ₁ M_max K₁
    have hAB_le : A ≤ B := by
      have hΔ_mono : mrDelta δ₁ M_max (K₁ - 1) ≤ mrDelta δ₁ M_max K₁ := by
        unfold mrDelta
        apply Nat.floor_mono
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : K₁ - 1 ≤ K₁)) hb.hδ₁_pos.le)
          hE_pos.le
      dsimp [A, B]; omega
    have hdiff : B - A ≤ 2 := by dsimp [A, B]; omega
    have hstep_prod : mrPlace m B ≤ M_max ^ 2 * mrPlace m A := by
      have hadd := mrPlace_add m A (B - A)
      rw [Nat.add_sub_of_le hAB_le] at hadd
      rw [hadd, mul_comm]
      refine Nat.mul_le_mul_right (mrPlace m A) ?_
      rw [mrPlace_eq_prod]
      calc ∏ j ∈ range (B - A), m (A + j)
          ≤ ∏ _j ∈ range (B - A), M_max := Finset.prod_le_prod fun j _ => hb.hm_hi (A + j)
        _ = M_max ^ (B - A) := by simp
        _ ≤ M_max ^ 2 := Nat.pow_le_pow_right (by have := hb.hM_max; omega) hdiff
    have hM2_pos : 0 < M_max ^ 2 := by have := hb.hM_max; positivity
    exact lt_of_le_of_lt hstep_prod (Nat.mul_lt_mul_of_pos_left hprev hM2_pos)

set_option maxHeartbeats 800000 in
/-- Blockwise Cauchy-Schwarz inequality (`eq:mr_type2_offdiag`):
partitioning `I_N = Ico n_lo n_hi` into blocks of length `H ≥ 1` and applying Cauchy-Schwarz
over `(block, m)` separates the diagonal (`n₁ = n₂`) and off-diagonal (`1 ≤ h < H`) terms. -/
lemma bilinear_block_cs {m_lo m_hi n_lo n_hi H : ℕ} (hH : 1 ≤ H)
    (a b : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (hF : ∀ m n, ‖F m n‖ = 1) :
    let I_M := Ico m_lo m_hi
    let I_N := Ico n_lo n_hi
    let b' : ℕ → ℂ := fun n => if n ∈ I_N then b n else 0
    ‖∑ m ∈ I_M, ∑ n ∈ I_N, a m * b n * F m n‖ ^ 2 ≤
      (((I_N.card / H + 1 : ℕ) : ℝ) * (∑ m ∈ I_M, ‖a m‖ ^ 2)) *
        ((I_M.card : ℝ) * (∑ n ∈ I_N, ‖b n‖ ^ 2) +
          2 * ∑ h ∈ Ico 1 H, ∑ n ∈ I_N,
            ‖b' n‖ * ‖b' (n + h)‖ * ‖∑ m ∈ I_M, F m (n + h) * starRingEnd ℂ (F m n)‖) := by
  intro I_M I_N b'
  set K_blk := I_N.card / H + 1
  let J (k : ℕ) : Finset ℕ := I_N.filter (fun n => (n - n_lo) / H = k)
  -- Partition I_N by block index k = (n - n_lo) / H ∈ range K_blk
  have hmaps : ∀ n ∈ I_N, (n - n_lo) / H ∈ range K_blk := by
    intro n hn; rw [mem_Ico] at hn; rw [mem_range]
    have h1 : n - n_lo < I_N.card := by dsimp [I_N]; rw [Nat.card_Ico]; omega
    have h2 : (n - n_lo) / H ≤ I_N.card / H := Nat.div_le_div_right h1.le
    omega
  have hrew : ∑ m ∈ I_M, ∑ n ∈ I_N, a m * b n * F m n =
      ∑ p ∈ (range K_blk) ×ˢ I_M, a p.2 * (∑ n ∈ J p.1, b n * F p.2 n) := by
    rw [Finset.sum_product, Finset.sum_comm (s := range K_blk)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hpart := Finset.sum_fiberwise_of_maps_to (s := I_N) (t := range K_blk)
      (g := fun n => (n - n_lo) / H) (fun n hn => hmaps n hn) (f := fun n => a m * b n * F m n)
    rw [← hpart]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hrew]
  -- Cauchy-Schwarz over p ∈ (range K_blk) ×ˢ I_M
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((range K_blk) ×ˢ I_M)
    (fun p => ‖a p.2‖) (fun p => ‖∑ n ∈ J p.1, b n * F p.2 n‖)
  have htri : ‖∑ p ∈ (range K_blk) ×ˢ I_M, a p.2 * (∑ n ∈ J p.1, b n * F p.2 n)‖ ≤
      ∑ p ∈ (range K_blk) ×ˢ I_M, ‖a p.2‖ * ‖∑ n ∈ J p.1, b n * F p.2 n‖ :=
    le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => by rw [norm_mul])
  have hsq : ‖∑ p ∈ (range K_blk) ×ˢ I_M, a p.2 * (∑ n ∈ J p.1, b n * F p.2 n)‖ ^ 2 ≤
      (∑ p ∈ (range K_blk) ×ˢ I_M, ‖a p.2‖ ^ 2) *
      (∑ p ∈ (range K_blk) ×ˢ I_M, ‖∑ n ∈ J p.1, b n * F p.2 n‖ ^ 2) :=
    le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hcs
  have hfirst : ∑ p ∈ (range K_blk) ×ˢ I_M, ‖a p.2‖ ^ 2 = (K_blk : ℝ) * ∑ m ∈ I_M, ‖a m‖ ^ 2 := by
    rw [Finset.sum_product]; simp [Finset.sum_const]
  rw [hfirst] at hsq
  refine le_trans hsq (mul_le_mul_of_nonneg_left ?_ (by positivity))
  -- Expand ∑ k, ∑ m, ‖∑ n ∈ J k, b n * F m n‖^2 and separate diagonal vs off-diagonal
  rw [Finset.sum_product]
  have hexp_k : ∀ k ∈ range K_blk,
      ∑ m ∈ I_M, ‖∑ n ∈ J k, b n * F m n‖ ^ 2 ≤
        (I_M.card : ℝ) * ∑ n ∈ J k, ‖b n‖ ^ 2 +
        2 * ∑ h ∈ Ico 1 H, ∑ n ∈ J k,
          ‖b' n‖ * ‖b' (n + h)‖ * ‖∑ m ∈ I_M, F m (n + h) * starRingEnd ℂ (F m n)‖ := by
    intro k _
    have hC : ((∑ m ∈ I_M, ‖∑ n ∈ J k, b n * F m n‖ ^ 2 : ℝ) : ℂ) =
        ∑ n₁ ∈ J k, ∑ n₂ ∈ J k, b n₁ * starRingEnd ℂ (b n₂) *
          ∑ m ∈ I_M, F m n₁ * starRingEnd ℂ (F m n₂) := by
      rw [Complex.ofReal_sum]
      have hsq_m : ∀ m ∈ I_M, ((‖∑ n ∈ J k, b n * F m n‖ ^ 2 : ℝ) : ℂ) =
          ∑ n₁ ∈ J k, ∑ n₂ ∈ J k, b n₁ * starRingEnd ℂ (b n₂) * (F m n₁ * starRingEnd ℂ (F m n₂)) := by
        intro m _
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₂ _ => by rw [map_mul]; ring
      rw [Finset.sum_congr rfl hsq_m, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₂ _ => by rw [← Finset.mul_sum]
    have hreal : ∑ m ∈ I_M, ‖∑ n ∈ J k, b n * F m n‖ ^ 2 ≤
        ∑ n₁ ∈ J k, ∑ n₂ ∈ J k, ‖b n₁‖ * ‖b n₂‖ * ‖∑ m ∈ I_M, F m n₁ * starRingEnd ℂ (F m n₂)‖ := by
      have hnn : 0 ≤ ∑ m ∈ I_M, ‖∑ n ∈ J k, b n * F m n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnorm : ∑ m ∈ I_M, ‖∑ n ∈ J k, b n * F m n‖ ^ 2 =
          ‖((∑ m ∈ I_M, ‖∑ n ∈ J k, b n * F m n‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      rw [hnorm, hC]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n₁ _ => ?_)
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n₂ _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
    -- Split (n₁, n₂) ∈ J k × J k into n₁ = n₂, n₁ < n₂, and n₂ < n₁
    have hsplit_pair : ∀ n₁ ∈ J k,
        ∑ n₂ ∈ J k, ‖b n₁‖ * ‖b n₂‖ * ‖∑ m ∈ I_M, F m n₁ * starRingEnd ℂ (F m n₂)‖ =
        (‖b n₁‖ * ‖b n₁‖ * ‖∑ m ∈ I_M, F m n₁ * starRingEnd ℂ (F m n₁)‖) +
        (∑ n₂ ∈ (J k).filter (fun n₂ => n₁ < n₂),
          ‖b n₁‖ * ‖b n₂‖ * ‖∑ m ∈ I_M, F m n₁ * starRingEnd ℂ (F m n₂)‖) +
        (∑ n₂ ∈ (J k).filter (fun n₂ => n₂ < n₁),
          ‖b n₁‖ * ‖b n₂‖ * ‖∑ m ∈ I_M, F m n₁ * starRingEnd ℂ (F m n₂)‖) := by
      intro n₁ hn₁
      have h1 := Finset.sum_filter_add_sum_filter_not (J k) (fun n₂ => n₂ = n₁)
        (fun n₂ => ‖b n₁‖ * ‖b n₂‖ * ‖∑ m ∈ I_M, F m n₁ * starRingEnd ℂ (F m n₂)‖)
      have heq_diag : (J k).filter (fun n₂ => n₂ = n₁) = {n₁} := by
        ext n₂; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hn₁, h⟩⟩
      have hne_split : (J k).filter (fun n₂ => ¬(n₂ = n₁)) =
          (J k).filter (fun n₂ => n₁ < n₂) ∪ (J k).filter (fun n₂ => n₂ < n₁) := by
        ext n₂; simp only [mem_filter, mem_union]; constructor
        · rintro ⟨h, hne⟩; rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr ⟨h, hlt⟩
          · exact Or.inl ⟨h, hgt⟩
        · rintro (⟨h, hlt⟩ | ⟨h, hgt⟩) <;> exact ⟨h, by omega⟩
      have hdisj : Disjoint ((J k).filter (fun n₂ => n₁ < n₂)) ((J k).filter (fun n₂ => n₂ < n₁)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have := (mem_filter.mp hx1).2; have := (mem_filter.mp hx2).2; omega
      rw [← h1, heq_diag, Finset.sum_singleton, hne_split, Finset.sum_union hdisj, add_assoc]
    rw [Finset.sum_congr rfl hsplit_pair, Finset.sum_add_distrib, Finset.sum_add_distrib] at hreal
    -- Diagonal ≤ I_M.card * ∑ n ∈ J k, ‖b n‖^2
    have hdiag : ∑ n₁ ∈ J k, ‖b n₁‖ * ‖b n₁‖ * ‖∑ m ∈ I_M, F m n₁ * starRingEnd ℂ (F m n₁)‖ ≤
        (I_M.card : ℝ) * ∑ n ∈ J k, ‖b n‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n₁ _ => ?_
      have htriv : ‖∑ m ∈ I_M, F m n₁ * starRingEnd ℂ (F m n₁)‖ ≤ (I_M.card : ℝ) := by
        calc _ ≤ ∑ _m ∈ I_M, (1 : ℝ) := by
                refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
                rw [norm_mul, Complex.norm_conj, hF m n₁]; norm_num
          _ = (I_M.card : ℝ) := by simp
      nlinarith [sq_nonneg ‖b n₁‖]
    -- Symmetry: upper triangle = lower triangle (conjugation preserves norm)
    have hsymm : ∀ n₁ n₂,
        ‖∑ m ∈ I_M, F m n₁ * starRingEnd ℂ (F m n₂)‖ = ‖∑ m ∈ I_M, F m n₂ * starRingEnd ℂ (F m n₁)‖ := by
      intro n₁ n₂
      rw [← Complex.norm_conj, map_sum]
      congr 1; refine Finset.sum_congr rfl fun m _ => by rw [map_mul, Complex.conj_conj, mul_comm]
    have hupper : ∑ n₁ ∈ J k, ∑ n₂ ∈ (J k).filter (fun n₂ => n₁ < n₂),
          ‖b n₁‖ * ‖b n₂‖ * ‖∑ m ∈ I_M, F m n₁ * starRingEnd ℂ (F m n₂)‖ ≤
        ∑ h ∈ Ico 1 H, ∑ n ∈ J k,
          ‖b' n‖ * ‖b' (n + h)‖ * ‖∑ m ∈ I_M, F m (n + h) * starRingEnd ℂ (F m n)‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun n₁ hn₁ => ?_
      have hn₁_I : n₁ ∈ I_N := (mem_filter.mp hn₁).1
      have h1 : ∀ n₂ ∈ (J k).filter (fun n₂ => n₁ < n₂), n₂ - n₁ ∈ Ico 1 H := by
        intro n₂ hn₂
        have hlt := (mem_filter.mp hn₂).2
        have hk1 := (mem_filter.mp hn₁).2
        have hk2 := (mem_filter.mp (mem_filter.mp hn₂).1).2
        have hI1 := mem_Ico.mp hn₁_I
        have hI2 := mem_Ico.mp (mem_filter.mp (mem_filter.mp hn₂).1).1
        rw [mem_Ico]
        have hd1 := Nat.div_add_mod (n₁ - n_lo) H
        have hd2 := Nat.div_add_mod (n₂ - n_lo) H
        have hm2 := Nat.mod_lt (n₂ - n_lo) (by omega : 0 < H)
        rw [hk1] at hd1; rw [hk2] at hd2
        omega
      have hinj : ∑ n₂ ∈ (J k).filter (fun n₂ => n₁ < n₂),
            ‖b n₁‖ * ‖b n₂‖ * ‖∑ m ∈ I_M, F m n₁ * starRingEnd ℂ (F m n₂)‖ =
          ∑ h ∈ ((J k).filter (fun n₂ => n₁ < n₂)).image (fun n₂ => n₂ - n₁),
            ‖b' n₁‖ * ‖b' (n₁ + h)‖ * ‖∑ m ∈ I_M, F m (n₁ + h) * starRingEnd ℂ (F m n₁)‖ := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun n₂ hn₂ => ?_
          have hlt := (mem_filter.mp hn₂).2
          have hn₂_I : n₂ ∈ I_N := (mem_filter.mp (mem_filter.mp hn₂).1).1
          rw [Nat.add_sub_of_le hlt.le]
          dsimp [b']; simp only [hn₁_I, hn₂_I, ↓reduceIte]
          rw [hsymm n₁ n₂]
        · intro a ha b_val hb_val heq
          have ha' := (mem_filter.mp ha).2; have hb' := (mem_filter.mp hb_val).2
          dsimp only at heq; omega
      rw [hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro h hh; rcases mem_image.mp hh with ⟨n₂, hn₂, rfl⟩; exact h1 n₂ hn₂
    have hlower : ∑ n₁ ∈ J k, ∑ n₂ ∈ (J k).filter (fun n₂ => n₂ < n₁),
          ‖b n₁‖ * ‖b n₂‖ * ‖∑ m ∈ I_M, F m n₁ * starRingEnd ℂ (F m n₂)‖ =
        ∑ n₂ ∈ J k, ∑ n₁ ∈ (J k).filter (fun n₁ => n₂ < n₁),
          ‖b n₂‖ * ‖b n₁‖ * ‖∑ m ∈ I_M, F m n₂ * starRingEnd ℂ (F m n₁)‖ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₂ _ => Finset.sum_congr rfl fun n₁ _ => ?_
      split_ifs
      · rw [hsymm n₁ n₂]; ring
      · rfl
    linarith
  calc ∑ k ∈ range K_blk, ∑ m ∈ I_M, ‖∑ n ∈ J k, b n * F m n‖ ^ 2
      ≤ ∑ k ∈ range K_blk, ((I_M.card : ℝ) * ∑ n ∈ J k, ‖b n‖ ^ 2 +
          2 * ∑ h ∈ Ico 1 H, ∑ n ∈ J k,
            ‖b' n‖ * ‖b' (n + h)‖ * ‖∑ m ∈ I_M, F m (n + h) * starRingEnd ℂ (F m n)‖) :=
        Finset.sum_le_sum hexp_k
    _ = (I_M.card : ℝ) * (∑ k ∈ range K_blk, ∑ n ∈ J k, ‖b n‖ ^ 2) +
        2 * ∑ h ∈ Ico 1 H, ∑ k ∈ range K_blk, ∑ n ∈ J k,
          ‖b' n‖ * ‖b' (n + h)‖ * ‖∑ m ∈ I_M, F m (n + h) * starRingEnd ℂ (F m n)‖ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ = (I_M.card : ℝ) * (∑ n ∈ I_N, ‖b n‖ ^ 2) +
        2 * ∑ h ∈ Ico 1 H, ∑ n ∈ I_N,
          ‖b' n‖ * ‖b' (n + h)‖ * ‖∑ m ∈ I_M, F m (n + h) * starRingEnd ℂ (F m n)‖ := by
        have hp1 := Finset.sum_fiberwise_of_maps_to (s := I_N) (t := range K_blk)
          (g := fun n => (n - n_lo) / H) hmaps (f := fun n => ‖b n‖ ^ 2)
        rw [hp1]
        congr 2; refine Finset.sum_congr rfl fun h _ => ?_
        exact Finset.sum_fiberwise_of_maps_to (s := I_N) (t := range K_blk)
          (g := fun n => (n - n_lo) / H) hmaps
          (f := fun n => ‖b' n‖ * ‖b' (n + h)‖ * ‖∑ m ∈ I_M, F m (n + h) * starRingEnd ℂ (F m n)‖)

/-- Covering an integer interval `Ico n_lo n_hi` of length `≤ N₀ + 1` by complete periods mod `L_mod`. -/
lemma sum_periodic_Ico_le {L_mod n_lo n_hi : ℕ} (hL : 0 < L_mod) (G : ℕ → ℝ)
    (hG_nn : ∀ n, 0 ≤ G n) (hG_per : ∀ n, G n = G (n % L_mod)) :
    ∑ n ∈ Ico n_lo n_hi, G n ≤ (((Ico n_lo n_hi).card / L_mod + 1 : ℕ) : ℝ) * ∑ y ∈ range L_mod, G y := by
  have hpart := Finset.sum_fiberwise_of_maps_to (s := Ico n_lo n_hi) (t := range L_mod)
    (g := fun n => n % L_mod) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hL)) (f := G)
  rw [← hpart, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  have hconst : ∑ n ∈ (Ico n_lo n_hi).filter (fun n => n % L_mod = y), G n =
      (((Ico n_lo n_hi).filter (fun n => n % L_mod = y)).card : ℝ) * G y := by
    rw [Finset.sum_congr rfl (fun n hn => by rw [hG_per n, (mem_filter.mp hn).2])]; simp
  rw [hconst]
  refine mul_le_mul_of_nonneg_right ?_ (hG_nn y)
  -- Each residue class y mod L_mod appears at most (Ico n_lo n_hi).card / L_mod + 1 times
  have hcard : ((Ico n_lo n_hi).filter (fun n => n % L_mod = y)).card ≤ (Ico n_lo n_hi).card / L_mod + 1 := by
    have hinj : Set.InjOn (fun n => (n - n_lo) / L_mod) ((Ico n_lo n_hi).filter (fun n => n % L_mod = y)) := by
      intro a ha b hb heq
      have haI := mem_Ico.mp (mem_filter.mp ha).1
      have hbI := mem_Ico.mp (mem_filter.mp hb).1
      have ha_mod := (mem_filter.mp ha).2
      have hb_mod := (mem_filter.mp hb).2
      have h1 := Nat.div_add_mod (a - n_lo) L_mod
      have h2 := Nat.div_add_mod (b - n_lo) L_mod
      dsimp only at heq
      have hdiff_dvd : (L_mod : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
        have hda := Nat.div_add_mod a L_mod; have hdb := Nat.div_add_mod b L_mod
        refine ⟨(a / L_mod : ℤ) - (b / L_mod : ℤ), ?_⟩
        zify at hda hdb ha_mod hb_mod ⊢; linarith
      have hlt : |(a : ℤ) - (b : ℤ)| < (L_mod : ℤ) := by
        have hm1 := Nat.mod_lt (a - n_lo) hL; have hm2 := Nat.mod_lt (b - n_lo) hL
        rw [heq] at h1
        have h1z : (L_mod : ℤ) * (((b - n_lo) / L_mod : ℕ) : ℤ) + (((a - n_lo) % L_mod : ℕ) : ℤ) = (a : ℤ) - (n_lo : ℤ) := by
          have := Nat.cast_sub (R := ℤ) haI.1; rw [← this]; exact_mod_cast h1
        have h2z : (L_mod : ℤ) * (((b - n_lo) / L_mod : ℕ) : ℤ) + (((b - n_lo) % L_mod : ℕ) : ℤ) = (b : ℤ) - (n_lo : ℤ) := by
          have := Nat.cast_sub (R := ℤ) hbI.1; rw [← this]; exact_mod_cast h2
        have hsub : (a : ℤ) - (b : ℤ) = (((a - n_lo) % L_mod : ℕ) : ℤ) - (((b - n_lo) % L_mod : ℕ) : ℤ) := by linarith
        rw [hsub]; exact abs_lt.mpr ⟨by omega, by omega⟩
      rcases hdiff_dvd with ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hne; have : 1 ≤ |q| := Int.one_le_abs hne
        rw [hq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < L_mod)] at hlt; nlinarith
      rw [hq0, mul_zero] at hq; omega
    have hmaps : Set.MapsTo (fun n => (n - n_lo) / L_mod)
        ((Ico n_lo n_hi).filter (fun n => n % L_mod = y)) (range ((Ico n_lo n_hi).card / L_mod + 1)) := by
      intro n hn; rw [Finset.mem_coe, mem_range]
      have hnI := mem_Ico.mp (mem_filter.mp hn).1
      have hlt : n - n_lo < (Ico n_lo n_hi).card := by rw [Nat.card_Ico]; omega
      have hdiv : (n - n_lo) / L_mod ≤ (Ico n_lo n_hi).card / L_mod := Nat.div_le_div_right hlt.le
      dsimp only; omega
    calc ((Ico n_lo n_hi).filter (fun n => n % L_mod = y)).card
        ≤ (range ((Ico n_lo n_hi).card / L_mod + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = (Ico n_lo n_hi).card / L_mod + 1 := Finset.card_range _
  exact_mod_cast hcard

/-- Standalone `U^2` decay bound on a balanced mixed-radix block `[K₁, K₁ + Δ(K₁))`. -/
lemma u2Norm4_mrBlock_le {m_seq : ℕ → ℕ} {γ : ℝ} {M_max : ℕ} {δ₁ δ₂ Δ₀ : ℝ} {J₀ : ℕ}
    (hb : IsMRBalanced m_seq γ M_max δ₁ δ₂ Δ₀ J₀) {η₀ X : ℝ} (hη₀_pos : 0 < η₀) (hX : 2 ≤ X)
    {K₁ : ℕ} (hK₁_ge : J₀ ≤ K₁)
    (hK₁_log : η₀ * Real.log X / (2 * Real.log (M_max : ℝ)) ≤ (K₁ : ℝ))
    (hK₁_60 : 60 * (mrEmax M_max : ℝ) ≤ δ₁ * δ₂ * (K₁ : ℝ))
    (hΔ_lb : δ₁ * (K₁ : ℝ) / (2 * (mrEmax M_max : ℝ)) ≤ (mrDelta δ₁ M_max K₁ : ℝ))
    (hΔ_ge5 : 5 ≤ mrDelta δ₁ M_max K₁) :
    let K₂ := K₁ + mrDelta δ₁ M_max K₁
    let B₂ := mrPlace (fun j => m_seq (K₁ + j)) (K₂ - K₁)
    let ψ : ℕ → ℂ := fun u => ePhase (γ * (mrSum0 (fun j => m_seq (K₁ + j)) (u % B₂) : ℝ))
    Real.sqrt ‖u2Norm4 B₂ ψ‖ ≤ X ^ (-2 * type2C2 M_max δ₁ δ₂ Δ₀ η₀) := by
  intro K₂ B₂ ψ
  have hX_pos : 0 < X := by linarith
  have hM2 := hb.hM_max
  have hM2r : (2 : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hM2
  have hE_pos : (0 : ℝ) < (mrEmax M_max : ℝ) := by exact_mod_cast mrEmax_pos hb.hM_max
  have hlogM_pos : 0 < Real.log (M_max : ℝ) := Real.log_pos (by linarith)
  have hsub_nat : K₂ - K₁ = mrDelta δ₁ M_max K₁ := by dsimp [K₂]; omega
  have hΔ_ge5' : 5 ≤ K₂ - K₁ := by omega
  have hgood : δ₂ * ((K₂ - K₁ : ℕ) : ℝ) ≤
      (((range (K₂ - K₁)).filter (fun j => Δ₀ ≤ distInt (((m_seq (K₁ + j) : ℝ) - 1) * γ))).card : ℝ) := by
    have hH2 := hb.hH2 K₁ hK₁_ge
    rw [hsub_nat]
    have hbij : ((Ico K₁ (K₁ + mrDelta δ₁ M_max K₁)).filter
          (fun j => Δ₀ ≤ distInt (((m_seq j : ℝ) - 1) * γ))).card =
        ((range (mrDelta δ₁ M_max K₁)).filter
          (fun j => Δ₀ ≤ distInt (((m_seq (K₁ + j) : ℝ) - 1) * γ))).card := by
      refine Finset.card_bij (fun j _ => j - K₁) ?_ ?_ ?_
      · intro j hj; rw [mem_filter, mem_Ico] at hj; rw [mem_filter, mem_range]
        exact ⟨by omega, by rw [Nat.add_sub_of_le hj.1.1]; exact hj.2⟩
      · intro a ha b_val hb_val heq
        have ha1 := (mem_Ico.mp (mem_filter.mp ha).1).1
        have hb1 := (mem_Ico.mp (mem_filter.mp hb_val).1).1
        omega
      · intro j hj; rw [mem_filter, mem_range] at hj
        exact ⟨K₁ + j, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hj.2⟩, by omega⟩
    rw [← hbij]; exact hH2
  have hu2 := (lem_mr_u2 hb.hm_lo hb.hm_hi hΔ_ge5' hb.hΔ₀_pos.le hb.hΔ₀_le hgood).1
  set T_u := Nat.floor ((δ₂ * ((K₂ - K₁ : ℕ) : ℝ) - 4) / 5)
  have hT_u_lb : (δ₁ * δ₂ * η₀) / (40 * (mrEmax M_max : ℝ) * Real.log (M_max : ℝ)) * Real.log X ≤ (T_u : ℝ) := by
    have hsub : ((K₂ - K₁ : ℕ) : ℝ) = (mrDelta δ₁ M_max K₁ : ℝ) := by exact_mod_cast hsub_nat
    have hfl : (δ₂ * (mrDelta δ₁ M_max K₁ : ℝ) - 4) / 5 - 1 ≤ (T_u : ℝ) := by
      dsimp [T_u]; rw [hsub]; linarith [Nat.lt_floor_add_one ((δ₂ * (mrDelta δ₁ M_max K₁ : ℝ) - 4) / 5)]
    have hδ12 : 0 < δ₁ * δ₂ := mul_pos hb.hδ₁_pos hb.hδ₂_pos
    have h1 : δ₁ * δ₂ * (K₁ : ℝ) / (2 * (mrEmax M_max : ℝ)) ≤ δ₂ * (mrDelta δ₁ M_max K₁ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hΔ_lb hb.hδ₂_pos.le
      have heq : δ₂ * (δ₁ * (K₁ : ℝ) / (2 * (mrEmax M_max : ℝ))) =
          δ₁ * δ₂ * (K₁ : ℝ) / (2 * (mrEmax M_max : ℝ)) := by ring
      linarith
    have h2 : 15 ≤ δ₁ * δ₂ * (K₁ : ℝ) / (4 * (mrEmax M_max : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : δ₁ * δ₂ * (K₁ : ℝ) / (20 * (mrEmax M_max : ℝ)) ≤ (T_u : ℝ) := by
      have heq1 : δ₁ * δ₂ * (K₁ : ℝ) / (2 * (mrEmax M_max : ℝ)) =
          2 * (δ₁ * δ₂ * (K₁ : ℝ) / (4 * (mrEmax M_max : ℝ))) := by ring
      have heq2 : δ₁ * δ₂ * (K₁ : ℝ) / (20 * (mrEmax M_max : ℝ)) =
          (δ₁ * δ₂ * (K₁ : ℝ) / (4 * (mrEmax M_max : ℝ))) / 5 := by ring
      linarith
    have h4 : (δ₁ * δ₂ * η₀) / (40 * (mrEmax M_max : ℝ) * Real.log (M_max : ℝ)) * Real.log X ≤
        δ₁ * δ₂ * (K₁ : ℝ) / (20 * (mrEmax M_max : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hK₁_log (div_nonneg hδ12.le (by positivity : (0 : ℝ) ≤ 20 * (mrEmax M_max : ℝ)))
      have heq1 : (δ₁ * δ₂) / (20 * (mrEmax M_max : ℝ)) * (η₀ * Real.log X / (2 * Real.log (M_max : ℝ))) =
          (δ₁ * δ₂ * η₀) / (40 * (mrEmax M_max : ℝ) * Real.log (M_max : ℝ)) * Real.log X := by ring
      have heq2 : (δ₁ * δ₂) / (20 * (mrEmax M_max : ℝ)) * (K₁ : ℝ) =
          δ₁ * δ₂ * (K₁ : ℝ) / (20 * (mrEmax M_max : ℝ)) := by ring
      linarith
    linarith
  set u := 4 * Δ₀ ^ 2 / (M_max : ℝ) ^ 15
  have hu_nn : 0 ≤ u := by positivity
  have h1u_nn : 0 ≤ 1 - u := by
    dsimp [u]; rw [sub_nonneg, div_le_one (by positivity)]
    have hM15 : (2 : ℝ) ^ 15 ≤ (M_max : ℝ) ^ 15 := pow_le_pow_left₀ (by norm_num) hM2r 15
    have hΔ_sq : 4 * Δ₀ ^ 2 ≤ 1 := by nlinarith [hb.hΔ₀_pos, hb.hΔ₀_le]
    linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 15 by norm_num]
  have hsqrt_le : Real.sqrt ‖u2Norm4 B₂ ψ‖ ≤ Real.exp (-u * (T_u : ℝ) / 2) := by
    have h1 : Real.sqrt ‖u2Norm4 B₂ ψ‖ ≤ Real.sqrt ((1 - u) ^ T_u) := Real.sqrt_le_sqrt hu2
    have h2 : (1 - u) ^ T_u ≤ (Real.exp (-u)) ^ T_u :=
      pow_le_pow_left₀ h1u_nn (by linarith [Real.add_one_le_exp (-u)]) T_u
    have h3 : Real.sqrt ((Real.exp (-u)) ^ T_u) = Real.exp (-u * (T_u : ℝ) / 2) := by
      rw [← Real.exp_natCast_mul, Real.sqrt_eq_rpow, ← Real.exp_mul]
      congr 1; ring
    exact le_trans h1 (le_trans (Real.sqrt_le_sqrt h2) (le_of_eq h3))
  refine le_trans hsqrt_le ?_
  rw [Real.rpow_def_of_pos hX_pos]
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_left hT_u_lb (div_nonneg hu_nn (by norm_num : (0 : ℝ) ≤ 2))
  have heq : (u / 2) * ((δ₁ * δ₂ * η₀) / (40 * (mrEmax M_max : ℝ) * Real.log (M_max : ℝ)) * Real.log X) =
      Real.log X * (4 * type2C2 M_max δ₁ δ₂ Δ₀ η₀) := by
    dsimp [u, type2C2]; ring
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hc2_nn : 0 ≤ type2C2 M_max δ₁ δ₂ Δ₀ η₀ := (type2C2_pos hM2 hb.hδ₁_pos hb.hδ₂_pos hb.hΔ₀_pos hη₀_pos).le
  nlinarith

set_option maxHeartbeats 800000 in
/-- Standalone periodic main-term bound (`hsum3` in `prop_mr_type2`) via Cauchy-Schwarz,
`sum_periodic_Ico_le`, and `lem_mr_halfscale`. -/
lemma type2_periodic_term_le {m_seq : ℕ → ℕ} {γ α X C_dyad A c₂ : ℝ}
    {M_max M₀ N₀ m_lo m_hi n_lo n_hi K₁ K₂ H h : ℕ}
    (hm_lo : ∀ j, 2 ≤ m_seq j) (hm_hi : ∀ j, m_seq j ≤ M_max) (hM2 : 2 ≤ M_max)
    (hX : 2 ≤ X) (hC_dyad : 1 ≤ C_dyad) (_hA : 0 ≤ A)
    (hM₀_ge1 : 1 ≤ M₀) (hN₀_ge1 : 1 ≤ N₀) (hH_ge1 : 1 ≤ H)
    (hh1 : 1 ≤ h) (hhH : h ≤ H)
    (hK₁_pos : 0 < K₁) (hK12 : K₁ < K₂)
    (hMN_lo : X / C_dyad ≤ (M₀ : ℝ) * (N₀ : ℝ))
    (hM₀_hi : (M₀ : ℝ) ≤ X ^ (1 / 2 : ℝ))
    (hH_le_Xhalf : (H : ℝ) ≤ X ^ (1 / 2 : ℝ))
    (hI_M : Ico m_lo m_hi ⊆ Icc M₀ (2 * M₀)) (hI_N : Ico n_lo n_hi ⊆ Icc N₀ (2 * N₀))
    (hdvd : (mrPlace m_seq K₂ / mrPlace m_seq K₁) ∣ mrPlace m_seq K₁)
    (hB₁_le_M₀ : mrPlace m_seq K₁ ≤ M₀) (hM₀_le_L : M₀ ≤ mrPlace m_seq K₂)
    (hL_hi_nat : mrPlace m_seq K₂ < M_max ^ 2 * (M₀ * H * H))
    (w : ℕ → ℝ) (_hw_nn : ∀ n, 0 ≤ w n)
    (hw2 : ∑ n ∈ Ico n_lo n_hi, (w n) ^ 2 ≤ (N₀ : ℝ) * (Real.log X) ^ A)
    (hpsi_u2 :
      let B₂ := mrPlace m_seq K₂ / mrPlace m_seq K₁
      let ψ : ℕ → ℂ := fun u => ePhase (γ * (mrSum0 (fun j => m_seq (K₁ + j)) (u % B₂) : ℝ))
      Real.sqrt ‖u2Norm4 B₂ ψ‖ ≤ X ^ (-2 * c₂)) :
    let B₂ := mrPlace m_seq K₂ / mrPlace m_seq K₁
    let M_good := (Ico m_lo m_hi).filter (fun m => (Nat.gcd m B₂ : ℝ) ≤ (H : ℝ))
    let P_term : ℕ → ℂ := fun n => ∑ m ∈ M_good,
      ePhase (α * (h : ℝ) * (m : ℝ)) * mrPhaseTrunc m_seq γ K₂ (m * (n + h)) *
        starRingEnd ℂ (mrPhaseTrunc m_seq γ K₂ (m * n))
    let C_hs : ℝ := 144 * (2 : ℝ) ^ M_max
    let C_log2B : ℝ := 2 + Real.log (2 * (M_max : ℝ) ^ 2) / Real.log 2
    ∑ n ∈ Ico n_lo n_hi, w n * ‖P_term n‖ ≤
      (2 * C_dyad * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2)) *
        (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2 + ((M_max : ℝ) + 2) / 2) *
        (H : ℝ) ^ 4 * X ^ (-c₂) := by
  intro B₂ M_good P_term C_hs C_log2B
  set I_N := Ico n_lo n_hi
  set B₁ := mrPlace m_seq K₁
  set L_mod := mrPlace m_seq K₂
  set ψ : ℕ → ℂ := fun u => ePhase (γ * (mrSum0 (fun j => m_seq (K₁ + j)) (u % B₂) : ℝ))
  have hX_pos : 0 < X := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hM2r : (2 : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hM2
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_ge1
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀_ge1
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_ge1
  have hH_ge1r : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge1
  have hC_hs_pos : 0 < C_hs := by dsimp [C_hs]; positivity
  have hC_log2B_ge1 : 1 ≤ C_log2B := by
    dsimp [C_log2B]
    have hnn : 0 ≤ Real.log (2 * (M_max : ℝ) ^ 2) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by nlinarith)) hlog2_pos.le
    linarith
  have hB₁_pos : 0 < B₁ := mrPlace_pos hm_lo K₁
  have hL_eq : L_mod = B₁ * B₂ := by
    have hadd := mrPlace_add m_seq K₁ (K₂ - K₁)
    rw [Nat.add_sub_of_le hK12.le] at hadd
    dsimp [L_mod, B₁, B₂]; rw [hadd, Nat.mul_div_cancel_left _ hB₁_pos]
  have hB₂_pos : 0 < B₂ := by
    have hadd := mrPlace_add m_seq K₁ (K₂ - K₁)
    rw [Nat.add_sub_of_le hK12.le] at hadd
    dsimp [B₂]; rw [hadd, Nat.mul_div_cancel_left _ hB₁_pos]
    exact mrPlace_pos (fun j => hm_lo (K₁ + j)) (K₂ - K₁)
  have hL_pos : 0 < L_mod := by rw [hL_eq]; positivity
  have hIN_card : (I_N.card : ℝ) ≤ 2 * (N₀ : ℝ) := by
    have h1 : I_N.card ≤ (Icc N₀ (2 * N₀)).card := Finset.card_le_card hI_N
    have h2 : (Icc N₀ (2 * N₀)).card = N₀ + 1 := by rw [Nat.card_Icc]; omega
    exact_mod_cast (by omega : I_N.card ≤ 2 * N₀)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_N w (fun n => ‖P_term n‖)
  have hP_per : ∀ n, ‖P_term n‖ ^ 2 = ‖P_term (n % L_mod)‖ ^ 2 := by
    intro n
    have hP_eq : P_term n = P_term (n % L_mod) := Finset.sum_congr rfl fun m _ => by
      have h1 : mrPhaseTrunc m_seq γ K₂ (m * (n + h)) = mrPhaseTrunc m_seq γ K₂ (m * (n % L_mod + h)) := by
        unfold mrPhaseTrunc; congr 4
        change (m * (n + h)) % L_mod = (m * (n % L_mod + h)) % L_mod
        simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
      have h2 : mrPhaseTrunc m_seq γ K₂ (m * n) = mrPhaseTrunc m_seq γ K₂ (m * (n % L_mod)) := by
        unfold mrPhaseTrunc; congr 4
        change (m * n) % L_mod = (m * (n % L_mod)) % L_mod
        simp only [Nat.mul_mod, Nat.mod_mod]
      rw [h1, h2]
    rw [hP_eq]
  have hper_le := sum_periodic_Ico_le (n_lo := n_lo) (n_hi := n_hi) hL_pos (fun n => ‖P_term n‖ ^ 2)
    (fun _ => sq_nonneg _) hP_per
  have hhs := lem_mr_halfscale hm_lo hm_hi hK₁_pos hK12 hdvd hB₁_le_M₀ hM₀_le_L hI_M hh1 hhH hH_ge1r
    (γ := γ) (α := α)
  have hsum_P_range : ∑ y ∈ range L_mod, ‖P_term y‖ ^ 2 ≤
      (L_mod : ℝ) * (C_hs * (L_mod : ℝ) ^ 2 * (H : ℝ) * (H : ℝ) *
        (Real.log (2 * (B₂ : ℝ))) ^ (M_max + 2) * Real.sqrt ‖u2Norm4 B₂ ψ‖) := by
    have h1 := mul_le_mul_of_nonneg_left hhs (Nat.cast_nonneg L_mod)
    have hL_ne : (L_mod : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL_pos).ne'
    have hlhs : (L_mod : ℝ) * (1 / (L_mod : ℝ) * ∑ y ∈ range L_mod, ‖P_term y‖ ^ 2) =
        ∑ y ∈ range L_mod, ‖P_term y‖ ^ 2 := by field_simp [hL_ne]
    change (L_mod : ℝ) * (1 / (L_mod : ℝ) * ∑ y ∈ range L_mod, ‖P_term y‖ ^ 2) ≤
        (L_mod : ℝ) * (C_hs * (L_mod : ℝ) ^ 2 * (H : ℝ) * (H : ℝ) *
          (Real.log (2 * (B₂ : ℝ))) ^ (M_max + 2) * Real.sqrt ‖u2Norm4 B₂ ψ‖) at h1
    rwa [hlhs] at h1
  have hlog2B₂ : Real.log (2 * (B₂ : ℝ)) ≤ C_log2B * Real.log X := by
    have hB₂_le_L : (B₂ : ℝ) ≤ (L_mod : ℝ) := by
      exact_mod_cast (by rw [hL_eq]; exact Nat.le_mul_of_pos_left _ hB₁_pos : B₂ ≤ L_mod)
    have hL_le_X2 : (L_mod : ℝ) ≤ (M_max : ℝ) ^ 2 * X ^ 2 := by
      have h1 : (L_mod : ℝ) < (M_max : ℝ) ^ 2 * ((M₀ : ℝ) * (H : ℝ) * (H : ℝ)) := by exact_mod_cast hL_hi_nat
      have hM₀_X : (M₀ : ℝ) ≤ X := le_trans hM₀_hi (by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at this)
      have hsq : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by rw [← Real.rpow_add hX_pos]; norm_num
      have hHH : (H : ℝ) * (H : ℝ) ≤ X := by
        calc (H : ℝ) * (H : ℝ) ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) :=
              mul_le_mul hH_le_Xhalf hH_le_Xhalf (by positivity) (by positivity)
          _ = X := hsq
      have hT_le : (M₀ : ℝ) * (H : ℝ) * (H : ℝ) ≤ X ^ 2 := by nlinarith
      nlinarith
    have h2B₂ : 2 * (B₂ : ℝ) ≤ (2 * (M_max : ℝ) ^ 2) * X ^ 2 := by linarith
    have hB₂_rpos : (0 : ℝ) < (B₂ : ℝ) := Nat.cast_pos.mpr hB₂_pos
    have hlog1 := Real.log_le_log (by linarith : (0 : ℝ) < 2 * (B₂ : ℝ)) h2B₂
    rw [Real.log_mul (by positivity : (2 * (M_max : ℝ) ^ 2) ≠ 0) (by positivity : X ^ 2 ≠ 0), Real.log_pow] at hlog1
    have hrat : Real.log (2 * (M_max : ℝ) ^ 2) ≤ (Real.log (2 * (M_max : ℝ) ^ 2) / Real.log 2) * Real.log X := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      have hlogX_ge : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
      have hnn : 0 ≤ Real.log (2 * (M_max : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
      nlinarith
    dsimp [C_log2B]; push_cast at hlog1; linarith
  have hper_factor : (((I_N.card / L_mod + 1 : ℕ) : ℝ) * (L_mod : ℝ)) * (L_mod : ℝ) ^ 2 ≤
      4 * C_dyad ^ 2 * (M_max : ℝ) ^ 6 * (M₀ : ℝ) ^ 2 * (N₀ : ℝ) * (H : ℝ) ^ 6 := by
    have hdiv : ((I_N.card / L_mod : ℕ) : ℝ) * (L_mod : ℝ) ≤ (I_N.card : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self I_N.card L_mod
    have hL_le_T : (L_mod : ℝ) ≤ (M_max : ℝ) ^ 2 * (M₀ : ℝ) * (H : ℝ) ^ 2 := by
      have h1 : (L_mod : ℝ) < (M_max : ℝ) ^ 2 * ((M₀ : ℝ) * (H : ℝ) * (H : ℝ)) := by exact_mod_cast hL_hi_nat
      nlinarith
    have hM₀_le_CN₀ : (M₀ : ℝ) ≤ C_dyad * (N₀ : ℝ) := by
      have h1 : (M₀ : ℝ) * (M₀ : ℝ) ≤ X := by
        calc (M₀ : ℝ) * (M₀ : ℝ) ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) :=
              mul_le_mul hM₀_hi hM₀_hi (by positivity) (by positivity)
          _ = X := by rw [← Real.rpow_add hX_pos]; norm_num
      have h2 : X ≤ C_dyad * ((M₀ : ℝ) * (N₀ : ℝ)) := (div_le_iff₀' (by positivity)).mp hMN_lo
      nlinarith
    have hL_le_N₀ : (L_mod : ℝ) ≤ C_dyad * (M_max : ℝ) ^ 2 * (N₀ : ℝ) * (H : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM₀_le_CN₀ (by positivity : (0 : ℝ) ≤ (M_max : ℝ) ^ 2)) (sq_nonneg (H : ℝ))
      linarith
    have hcov : (((I_N.card / L_mod + 1 : ℕ) : ℝ) * (L_mod : ℝ)) ≤
        4 * C_dyad ^ 2 * (M_max : ℝ) ^ 2 * (N₀ : ℝ) * (H : ℝ) ^ 2 := by
      push_cast
      have hM_ge1 : (1 : ℝ) ≤ (M_max : ℝ) ^ 2 := by nlinarith
      have hH_ge1' : (1 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
      have hC_ge1' : C_dyad ≤ C_dyad ^ 2 := by nlinarith
      have hprod1 : (1 : ℝ) ≤ C_dyad ^ 2 * (M_max : ℝ) ^ 2 * (H : ℝ) ^ 2 := by
        have h1' : (1 : ℝ) ≤ C_dyad ^ 2 * (M_max : ℝ) ^ 2 := by nlinarith
        nlinarith
      have h1 : 2 * (N₀ : ℝ) ≤ 3 * C_dyad ^ 2 * (M_max : ℝ) ^ 2 * (N₀ : ℝ) * (H : ℝ) ^ 2 := by nlinarith
      have h2 : C_dyad * (M_max : ℝ) ^ 2 * (N₀ : ℝ) * (H : ℝ) ^ 2 ≤
          C_dyad ^ 2 * (M_max : ℝ) ^ 2 * (N₀ : ℝ) * (H : ℝ) ^ 2 := by
        have hnn : 0 ≤ (M_max : ℝ) ^ 2 * (N₀ : ℝ) * (H : ℝ) ^ 2 := by positivity
        nlinarith
      linarith
    have hLsq : (L_mod : ℝ) ^ 2 ≤ (M_max : ℝ) ^ 4 * (M₀ : ℝ) ^ 2 * (H : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg L_mod) hL_le_T 2
      calc (L_mod : ℝ) ^ 2 ≤ ((M_max : ℝ) ^ 2 * (M₀ : ℝ) * (H : ℝ) ^ 2) ^ 2 := this
        _ = (M_max : ℝ) ^ 4 * (M₀ : ℝ) ^ 2 * (H : ℝ) ^ 4 := by ring
    calc (((I_N.card / L_mod + 1 : ℕ) : ℝ) * (L_mod : ℝ)) * (L_mod : ℝ) ^ 2
        ≤ (4 * C_dyad ^ 2 * (M_max : ℝ) ^ 2 * (N₀ : ℝ) * (H : ℝ) ^ 2) *
          ((M_max : ℝ) ^ 4 * (M₀ : ℝ) ^ 2 * (H : ℝ) ^ 4) := mul_le_mul hcov hLsq (sq_nonneg _) (by positivity)
      _ = 4 * C_dyad ^ 2 * (M_max : ℝ) ^ 6 * (M₀ : ℝ) ^ 2 * (N₀ : ℝ) * (H : ℝ) ^ 6 := by ring
  have hP_sum_bd : ∑ n ∈ I_N, ‖P_term n‖ ^ 2 ≤
      4 * C_dyad ^ 2 * (M_max : ℝ) ^ 6 * C_hs * (C_log2B ^ (M_max + 2)) ^ 2 *
        (M₀ : ℝ) ^ 2 * (N₀ : ℝ) * (Real.log X) ^ (M_max + 2) * (H : ℝ) ^ 8 * X ^ (-2 * c₂) := by
    have hlog_pow : (Real.log (2 * (B₂ : ℝ))) ^ (M_max + 2) ≤ (C_log2B ^ (M_max + 2)) ^ 2 * (Real.log X) ^ (M_max + 2) := by
      have h1 : (Real.log (2 * (B₂ : ℝ))) ^ (M_max + 2) ≤ (C_log2B * Real.log X) ^ (M_max + 2) :=
        pow_le_pow_left₀ (Real.log_nonneg (by have : (1 : ℝ) ≤ (B₂ : ℝ) := Nat.one_le_cast.mpr hB₂_pos; linarith)) hlog2B₂ _
      rw [mul_pow] at h1
      have hC_sq : C_log2B ^ (M_max + 2) ≤ (C_log2B ^ (M_max + 2)) ^ 2 := by
        have : 1 ≤ C_log2B ^ (M_max + 2) := one_le_pow₀ hC_log2B_ge1
        nlinarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right hC_sq (by positivity))
    have h1 : ∑ n ∈ I_N, ‖P_term n‖ ^ 2 ≤
        (((I_N.card / L_mod + 1 : ℕ) : ℝ) * (L_mod : ℝ)) * (L_mod : ℝ) ^ 2 *
          (C_hs * ((H : ℝ) * (H : ℝ)) * ((Real.log (2 * (B₂ : ℝ))) ^ (M_max + 2) * Real.sqrt ‖u2Norm4 B₂ ψ‖)) := by
      have hstep := le_trans hper_le (mul_le_mul_of_nonneg_left hsum_P_range (by positivity))
      linarith [show (((I_N.card / L_mod + 1 : ℕ) : ℝ)) *
          ((L_mod : ℝ) * (C_hs * (L_mod : ℝ) ^ 2 * (H : ℝ) * (H : ℝ) *
            (Real.log (2 * (B₂ : ℝ))) ^ (M_max + 2) * Real.sqrt ‖u2Norm4 B₂ ψ‖)) =
          (((I_N.card / L_mod + 1 : ℕ) : ℝ) * (L_mod : ℝ)) * (L_mod : ℝ) ^ 2 *
            (C_hs * ((H : ℝ) * (H : ℝ)) * ((Real.log (2 * (B₂ : ℝ))) ^ (M_max + 2) * Real.sqrt ‖u2Norm4 B₂ ψ‖)) by ring]
    have hC_log2B_nn : 0 ≤ C_log2B := by linarith
    have hlog2B2_nn : 0 ≤ Real.log (2 * (B₂ : ℝ)) := Real.log_nonneg (by have : (1 : ℝ) ≤ (B₂ : ℝ) := Nat.one_le_cast.mpr hB₂_pos; linarith)
    have hprod_log_psi : (Real.log (2 * (B₂ : ℝ))) ^ (M_max + 2) * Real.sqrt ‖u2Norm4 B₂ ψ‖ ≤
        (C_log2B ^ (M_max + 2)) ^ 2 * (Real.log X) ^ (M_max + 2) * X ^ (-2 * c₂) :=
      mul_le_mul hlog_pow hpsi_u2 (Real.sqrt_nonneg _) (by positivity)
    have h2 := mul_le_mul hper_factor
      (mul_le_mul_of_nonneg_left hprod_log_psi (by positivity : 0 ≤ C_hs * ((H : ℝ) * (H : ℝ))))
      (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hlog2B2_nn _) (Real.sqrt_nonneg _))) (by positivity)
    have hrhs : (4 * C_dyad ^ 2 * (M_max : ℝ) ^ 6 * (M₀ : ℝ) ^ 2 * (N₀ : ℝ) * (H : ℝ) ^ 6) *
        (C_hs * ((H : ℝ) * (H : ℝ)) * ((C_log2B ^ (M_max + 2)) ^ 2 * (Real.log X) ^ (M_max + 2) * X ^ (-2 * c₂))) =
        4 * C_dyad ^ 2 * (M_max : ℝ) ^ 6 * C_hs * (C_log2B ^ (M_max + 2)) ^ 2 *
          (M₀ : ℝ) ^ 2 * (N₀ : ℝ) * (Real.log X) ^ (M_max + 2) * (H : ℝ) ^ 8 * X ^ (-2 * c₂) := by ring
    linarith
  have hsq_le : (∑ n ∈ I_N, w n * ‖P_term n‖) ^ 2 ≤
      ((2 * C_dyad * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2)) *
        (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2 + ((M_max : ℝ) + 2) / 2) *
        (H : ℝ) ^ 4 * X ^ (-c₂)) ^ 2 := by
    have hpow_log : ((Real.log X) ^ (A / 2 + ((M_max : ℝ) + 2) / 2)) ^ 2 =
        (Real.log X) ^ A * (Real.log X) ^ (M_max + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlogX_pos.le]
      have hexp : (A / 2 + ((M_max : ℝ) + 2) / 2) * (2 : ℕ) = A + ((M_max + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_add hlogX_pos, Real.rpow_natCast]
    have hpow_X : (X ^ (-c₂)) ^ 2 = X ^ (-2 * c₂) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; push_cast; ring
    have hrhs : ((2 * C_dyad * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2)) *
          (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2 + ((M_max : ℝ) + 2) / 2) *
          (H : ℝ) ^ 4 * X ^ (-c₂)) ^ 2 =
        ((N₀ : ℝ) * (Real.log X) ^ A) *
        (4 * C_dyad ^ 2 * (M_max : ℝ) ^ 6 * C_hs * (C_log2B ^ (M_max + 2)) ^ 2 *
          (M₀ : ℝ) ^ 2 * (N₀ : ℝ) * (Real.log X) ^ (M_max + 2) * (H : ℝ) ^ 8 * X ^ (-2 * c₂)) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt hC_hs_pos.le, hpow_log, hpow_X]; ring
    rw [hrhs]
    exact le_trans hcs (mul_le_mul hw2 hP_sum_bd (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) hsq_le

set_option maxHeartbeats 4000000 in
/-- **Paper: D14 `prop:mr_type2` (Type II bilinear estimate)**:
For a `(δ₁, δ₂, Δ₀, J₀)`-balanced pair `(m, γ)`, `η₀ ∈ (0, 1/4]`, dyadic ratio constant
`C_dyad ≥ 1`, and moment exponent `A ≥ 0`, with explicit exponent
`c_II := type2Exp M_max δ₁ δ₂ Δ₀ η₀ > 0` (independent of `A, C_dyad`), there exists `C > 0`
such that for all `X ≥ 2`, `α : ℝ`, `M₀, N₀ ≥ 1` with `X / C_dyad ≤ M₀ * N₀ ≤ C_dyad * X` and
`X ^ η₀ ≤ M₀ ≤ X ^ (1/2)`, any sub-intervals `Ico m_lo m_hi ⊆ Icc M₀ (2 * M₀)` and
`Ico n_lo n_hi ⊆ Icc N₀ (2 * N₀)`, and any `a, b : ℕ → ℂ` with
`∑ m ∈ I_M, ‖a m‖^2 ≤ M₀ * (log X)^A` and `∑ n ∈ I_N, ‖b n‖^4 ≤ N₀ * (log X)^A`,
`‖∑ m ∈ I_M, ∑ n ∈ I_N, a m * b n * e(γ s_m(mn) + α mn)‖ ≤ C * X ^ (1 - c_II)`. -/
theorem prop_mr_type2 {m_seq : ℕ → ℕ} {γ : ℝ} {M_max : ℕ} {δ₁ δ₂ Δ₀ : ℝ} {J₀ : ℕ}
    (hb : IsMRBalanced m_seq γ M_max δ₁ δ₂ Δ₀ J₀)
    {η₀ C_dyad A : ℝ} (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 1 / 4) (hC_dyad : 1 ≤ C_dyad) (hA : 0 ≤ A) :
    let c_II := type2Exp M_max δ₁ δ₂ Δ₀ η₀
    0 < c_II ∧ ∃ C > 0, ∀ (X : ℝ), 2 ≤ X → ∀ (α : ℝ) (M₀ N₀ m_lo m_hi n_lo n_hi : ℕ),
      1 ≤ M₀ → 1 ≤ N₀ →
      X / C_dyad ≤ (M₀ : ℝ) * (N₀ : ℝ) → (M₀ : ℝ) * (N₀ : ℝ) ≤ C_dyad * X →
      X ^ η₀ ≤ (M₀ : ℝ) → (M₀ : ℝ) ≤ X ^ (1 / 2 : ℝ) →
      Ico m_lo m_hi ⊆ Icc M₀ (2 * M₀) → Ico n_lo n_hi ⊆ Icc N₀ (2 * N₀) →
      ∀ (a b : ℕ → ℂ),
        ∑ m ∈ Ico m_lo m_hi, ‖a m‖ ^ 2 ≤ (M₀ : ℝ) * (Real.log X) ^ A →
        ∑ n ∈ Ico n_lo n_hi, ‖b n‖ ^ 4 ≤ (N₀ : ℝ) * (Real.log X) ^ A →
        ‖∑ m ∈ Ico m_lo m_hi, ∑ n ∈ Ico n_lo n_hi,
          a m * b n * ePhase (γ * (mrSum0 m_seq (m * n) : ℝ) + α * ((m * n : ℕ) : ℝ))‖ ≤
        C * X ^ (1 - c_II) := by
  intro c_II
  set c₁ := type2C1 M_max δ₁ η₀
  set c₂ := type2C2 M_max δ₁ δ₂ Δ₀ η₀
  have hc₁_pos : 0 < c₁ := type2C1_pos hb.hM_max hb.hδ₁_pos hη₀_pos
  have hc₂_pos : 0 < c₂ := type2C2_pos hb.hM_max hb.hδ₁_pos hb.hδ₂_pos hb.hΔ₀_pos hη₀_pos
  have hc_II_pos : 0 < c_II := type2Exp_pos hb.hM_max hb.hδ₁_pos hb.hδ₂_pos hb.hΔ₀_pos hη₀_pos
  refine ⟨hc_II_pos, ?_⟩
  have hM2 := hb.hM_max
  have hM2r : (2 : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hM2
  have hE_pos : (0 : ℝ) < (mrEmax M_max : ℝ) := by exact_mod_cast mrEmax_pos hb.hM_max
  have hlogM_pos : 0 < Real.log (M_max : ℝ) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c_min := min c₁ c₂
  have hc_min_pos : 0 < c_min := lt_min hc₁_pos hc₂_pos
  have hc_min_le1 : c_min ≤ c₁ := min_le_left _ _
  have hc_min_le2 : c_min ≤ c₂ := min_le_right _ _
  set θ := c_min / 8
  have hθ_pos : 0 < θ := by positivity
  have hc₁_le_eta : c₁ ≤ η₀ / 4 := by
    dsimp [c₁, type2C1]
    have hE : (1 : ℝ) ≤ (mrEmax M_max : ℝ) := by exact_mod_cast mrEmax_pos hb.hM_max
    have hlog2_le : Real.log 2 ≤ Real.log (M_max : ℝ) := Real.log_le_log (by norm_num) hM2r
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : δ₁ * Real.log 2 ≤ (mrEmax M_max : ℝ) * Real.log (M_max : ℝ) := by
      have := hb.hδ₁_le; nlinarith
    nlinarith
  have hθ_le_eta : θ ≤ η₀ / 32 := by dsimp [θ]; linarith
  have hlog_pow_exp : 0 ≤ 2 * A + (M_max : ℝ) + 4 := by positivity
  obtain ⟨C_log, hC_log_pos, hC_log⟩ := rpow_log_absorb (ε := c_min / 72) (k := 2 * A + (M_max : ℝ) + 4) (by positivity) hlog_pow_exp
  set K_thresh : ℝ := max (2 * (J₀ : ℝ) + 10) (max (60 * (mrEmax M_max : ℝ) / (δ₁ * δ₂) + 10)
    (8 * (mrEmax M_max : ℝ) / δ₁ + 10))
  set X₁ : ℝ := max 4 (max (Real.exp (4 * Real.log (M_max : ℝ) * K_thresh / η₀))
    (max ((4 * C_dyad * (M_max : ℝ) ^ 4) ^ (16 / c_min))
         (((mrPlace m_seq (J₀ + mrDelta δ₁ M_max J₀) : ℝ) + 2) ^ (2 / η₀))))
  have hX₁_ge4 : 4 ≤ X₁ := le_max_left _ _
  have hX₁_pos : 0 < X₁ := by linarith
  set C_r : ℝ := (M_max : ℝ) ^ (1 / 2 : ℝ) * rankinEulerConst M_max
  have hC_r_pos : 0 < C_r := mul_pos (by positivity) (rankinEulerConst_pos M_max)
  set C_hs : ℝ := 144 * (2 : ℝ) ^ M_max
  have hC_hs_pos : 0 < C_hs := by positivity
  set C_log2B : ℝ := 2 + Real.log (2 * (M_max : ℝ) ^ 2) / Real.log 2
  have hC_log2B_pos : 0 < C_log2B := by
    dsimp [C_log2B]
    have h1 : (1 : ℝ) ≤ 2 * (M_max : ℝ) ^ 2 := by nlinarith
    have := Real.log_nonneg h1; positivity
  -- C_main_sq bounds ‖S_II‖^2 / X^(2 - 2 c_II) for X ≥ X₁
  set C_main_sq : ℝ := 250 * C_dyad ^ 3 * (M_max : ℝ) ^ 4 * (1 + C_r + Real.sqrt C_hs * C_log2B ^ (M_max + 2)) * C_log
  have hC_main_sq_pos : 0 < C_main_sq := by positivity
  set C_small : ℝ := 4 * C_dyad * (Real.log X₁) ^ A * X₁ ^ c_II
  have hC_small_pos : 0 < C_small := by
    have : 0 < Real.log X₁ := Real.log_pos (by linarith)
    positivity
  refine ⟨max (Real.sqrt C_main_sq) C_small, lt_of_lt_of_le hC_small_pos (le_max_right _ _), ?_⟩
  intro X hX α M₀ N₀ m_lo m_hi n_lo n_hi hM₀_ge1 hN₀_ge1 hMN_lo hMN_hi hM₀_lo hM₀_hi hI_M hI_N a b ha hb4
  set I_M := Ico m_lo m_hi
  set I_N := Ico n_lo n_hi
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_ge1
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀_ge1
  have hIM_card : (I_M.card : ℝ) ≤ 2 * (M₀ : ℝ) := by
    have h1 : I_M.card ≤ (Icc M₀ (2 * M₀)).card := Finset.card_le_card hI_M
    have h2 : (Icc M₀ (2 * M₀)).card = M₀ + 1 := by rw [Nat.card_Icc]; omega
    have h3 : I_M.card ≤ 2 * M₀ := by omega
    exact_mod_cast h3
  have hIN_card : (I_N.card : ℝ) ≤ 2 * (N₀ : ℝ) := by
    have h1 : I_N.card ≤ (Icc N₀ (2 * N₀)).card := Finset.card_le_card hI_N
    have h2 : (Icc N₀ (2 * N₀)).card = N₀ + 1 := by rw [Nat.card_Icc]; omega
    have h3 : I_N.card ≤ 2 * N₀ := by omega
    exact_mod_cast h3
  -- L^2 bound on b from L^4 bound by Cauchy-Schwarz: ∑ ‖b n‖^2 ≤ √2 * N₀ * (log X)^(A/2)
  have hb2 : ∑ n ∈ I_N, ‖b n‖ ^ 2 ≤ 2 * (N₀ : ℝ) * (Real.log X) ^ (A / 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_N (fun _ => (1 : ℝ)) (fun n => ‖b n‖ ^ 2)
    have h1 : (∑ n ∈ I_N, ‖b n‖ ^ 2) ^ 2 ≤ (I_N.card : ℝ) * (∑ n ∈ I_N, ‖b n‖ ^ 4) := by
      have h4 : ∀ n ∈ I_N, (‖b n‖ ^ 2) ^ 2 = ‖b n‖ ^ 4 := fun n _ => by ring
      simpa [Finset.sum_congr rfl h4] using hcs
    have h2 : (∑ n ∈ I_N, ‖b n‖ ^ 2) ^ 2 ≤ (2 * (N₀ : ℝ) * (Real.log X) ^ (A / 2)) ^ 2 := by
      have hpow : ((Real.log X) ^ (A / 2)) ^ 2 = (Real.log X) ^ A := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlogX_pos.le]; congr 1; push_cast; ring
      have hrhs : (2 * (N₀ : ℝ) * (Real.log X) ^ (A / 2)) ^ 2 =
          4 * (N₀ : ℝ) ^ 2 * (Real.log X) ^ A := by rw [mul_pow, mul_pow, hpow]; ring
      rw [hrhs]
      have h3 : (I_N.card : ℝ) * ∑ n ∈ I_N, ‖b n‖ ^ 4 ≤ (2 * (N₀ : ℝ)) * ((N₀ : ℝ) * (Real.log X) ^ A) :=
        mul_le_mul hIN_card hb4 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      nlinarith [mul_nonneg (sq_nonneg (N₀ : ℝ)) (Real.rpow_nonneg hlogX_pos.le A)]
    nlinarith [Finset.sum_nonneg fun n (_ : n ∈ I_N) => sq_nonneg ‖b n‖,
               show (0 : ℝ) ≤ 2 * (N₀ : ℝ) * (Real.log X) ^ (A / 2) by positivity]
  by_cases hX_big : X₁ ≤ X
  · -- LARGE X ≥ X₁: main half-scale U^2-decoupling argument!
    set H : ℕ := Nat.floor (X ^ θ)
    set Y : ℝ := (H : ℝ)
    set Λ : ℕ := H
    -- Check H ≥ 2 and H ≤ X^θ ≤ 2 * H
    have hM4_ge1 : (1 : ℝ) ≤ (M_max : ℝ) ^ 4 := by
      have : (4 : ℝ) ≤ (M_max : ℝ) ^ 2 := by nlinarith
      nlinarith [show (M_max : ℝ) ^ 4 = ((M_max : ℝ) ^ 2) ^ 2 by ring]
    have hX_θ_ge4 : 4 ≤ X ^ θ := by
      have h1 : (4 * C_dyad * (M_max : ℝ) ^ 4) ^ (16 / c_min) ≤ X :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX_big
      have hbase_ge4 : 4 ≤ 4 * C_dyad * (M_max : ℝ) ^ 4 := by nlinarith
      have hpow_ge : (4 * C_dyad * (M_max : ℝ) ^ 4) ^ 2 ≤ X ^ θ := by
        have h2 := Real.rpow_le_rpow (by positivity) h1 hθ_pos.le
        rw [← Real.rpow_mul (by positivity)] at h2
        have hexp : (16 / c_min) * θ = 2 := by dsimp [θ]; field_simp [hc_min_pos.ne']; ring
        rw [hexp, Real.rpow_two] at h2; exact h2
      nlinarith
    have hH_ge4 : 4 ≤ H := Nat.le_floor (show ((4 : ℕ) : ℝ) ≤ X ^ θ by norm_num; exact hX_θ_ge4)
    have hH_ge1 : 1 ≤ H := by omega
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_ge1
    have hH_le : (H : ℝ) ≤ X ^ θ := Nat.floor_le (by positivity)
    have hH_lb : X ^ θ / 2 ≤ (H : ℝ) := by
      have hfl := Nat.lt_floor_add_one (X ^ θ)
      have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge1
      linarith
    have hY_ge1 : 1 ≤ Y := by dsimp [Y]; exact_mod_cast hH_ge1
    have hX_cmin4 : 4 * C_dyad * (M_max : ℝ) ^ 4 ≤ X ^ (c_min / 4) := by
      have h1 : (4 * C_dyad * (M_max : ℝ) ^ 4) ^ (16 / c_min) ≤ X :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX_big
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ c_min / 4)
      rw [← Real.rpow_mul (by positivity)] at h2
      have hexp : (16 / c_min) * (c_min / 4) = 4 := by field_simp [hc_min_pos.ne']; ring
      rw [hexp] at h2
      have hbase_ge1 : 1 ≤ 4 * C_dyad * (M_max : ℝ) ^ 4 := by nlinarith
      have hle4 : 4 * C_dyad * (M_max : ℝ) ^ 4 ≤ (4 * C_dyad * (M_max : ℝ) ^ 4) ^ (4 : ℝ) := by
        calc 4 * C_dyad * (M_max : ℝ) ^ 4 = (4 * C_dyad * (M_max : ℝ) ^ 4) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (4 * C_dyad * (M_max : ℝ) ^ 4) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase_ge1 (by norm_num)
      exact le_trans hle4 h2
    have hH_le_M₀ : (H : ℝ) ≤ (M₀ : ℝ) := by
      have : X ^ θ ≤ X ^ η₀ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith
    have hN₀_lb : X ^ (1 / 2 : ℝ) / C_dyad ≤ (N₀ : ℝ) := by
      have h1 : X = X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      have h3 : (M₀ : ℝ) * (N₀ : ℝ) ≤ X ^ (1 / 2 : ℝ) * (N₀ : ℝ) :=
        mul_le_mul_of_nonneg_right hM₀_hi hN₀_pos.le
      have h4 : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) / C_dyad ≤ X ^ (1 / 2 : ℝ) * (N₀ : ℝ) := by rw [← h1]; linarith
      have h5 : X ^ (1 / 2 : ℝ) * (X ^ (1 / 2 : ℝ) / C_dyad) ≤ X ^ (1 / 2 : ℝ) * (N₀ : ℝ) := by
        rw [← mul_div_assoc]; exact h4
      exact le_of_mul_le_mul_left h5 (Real.rpow_pos_of_pos hX_pos _)
    have hH_le_N₀ : (H : ℝ) ≤ (N₀ : ℝ) := by
      have h1 : C_dyad ≤ X ^ (c_min / 4) := by nlinarith
      have h2 : θ + c_min / 4 ≤ 1 / 2 := by
        have : c_min / 4 ≤ η₀ / 16 := by linarith
        linarith
      have h3 : X ^ θ * C_dyad ≤ X ^ (1 / 2 : ℝ) := by
        calc X ^ θ * C_dyad ≤ X ^ θ * X ^ (c_min / 4) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = X ^ (θ + c_min / 4) := (Real.rpow_add hX_pos _ _).symm
          _ ≤ X ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) h2
      have h4 : X ^ θ ≤ X ^ (1 / 2 : ℝ) / C_dyad := (le_div_iff₀ (by positivity)).mpr h3
      linarith
    set T_mod := M₀ * H * Λ
    have hT_mod_pos : 0 < T_mod := Nat.mul_pos (Nat.mul_pos (by omega) hH_ge1) hH_ge1
    have hT_mod_ge : mrPlace m_seq (J₀ + mrDelta δ₁ M_max J₀) ≤ T_mod := by
      have h1 : ((mrPlace m_seq (J₀ + mrDelta δ₁ M_max J₀) : ℝ) + 2) ^ (2 / η₀) ≤ X :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX_big
      have h2 := Real.rpow_le_rpow (by positivity) h1 hη₀_pos.le
      rw [← Real.rpow_mul (by positivity)] at h2
      have hexp : (2 / η₀) * η₀ = 2 := by field_simp [hη₀_pos.ne']
      rw [hexp, Real.rpow_two] at h2
      have hle_M₀ : (mrPlace m_seq (J₀ + mrDelta δ₁ M_max J₀) : ℝ) ≤ (M₀ : ℝ) := by
        have : (mrPlace m_seq (J₀ + mrDelta δ₁ M_max J₀) : ℝ) + 2 ≤
            ((mrPlace m_seq (J₀ + mrDelta δ₁ M_max J₀) : ℝ) + 2) ^ 2 := by nlinarith
        linarith
      have hnat_M₀ : mrPlace m_seq (J₀ + mrDelta δ₁ M_max J₀) ≤ M₀ := by exact_mod_cast hle_M₀
      have hM₀_le_T : M₀ ≤ T_mod := by
        dsimp [T_mod, Λ]; exact le_trans (Nat.le_mul_of_pos_right M₀ hH_ge1) (Nat.le_mul_of_pos_right _ hH_ge1)
      exact le_trans hnat_M₀ hM₀_le_T
    obtain ⟨K₁, hK₁_ge, hL_lo_nat, hL_hi_nat⟩ := choose_halfscale_K hb hT_mod_ge hT_mod_pos
    set K₂ := K₁ + mrDelta δ₁ M_max K₁
    set B₁ := mrPlace m_seq K₁
    set B₂ := mrPlace m_seq K₂ / mrPlace m_seq K₁
    set L_mod := mrPlace m_seq K₂
    have hB₁_pos : 0 < B₁ := mrPlace_pos hb.hm_lo K₁
    have hL_eq : L_mod = B₁ * B₂ := by
      dsimp [L_mod, B₁, B₂]
      rw [mrPlace_add, Nat.mul_div_cancel_left _ hB₁_pos]
    have hB₂_eq : B₂ = mrPlace (fun j => m_seq (K₁ + j)) (K₂ - K₁) := by
      dsimp [B₂, K₂]; rw [mrPlace_add, Nat.mul_div_cancel_left _ hB₁_pos]; simp
    have hB₂_pos : 0 < B₂ := by rw [hB₂_eq]; exact mrPlace_pos (fun j => hb.hm_lo (K₁ + j)) (K₂ - K₁)
    have hL_pos : 0 < L_mod := by rw [hL_eq]; positivity
    have hdvd : B₂ ∣ B₁ := mr_divisibility hb hK₁_ge
    -- Lower bound K₁ ≥ η₀ * log X / (2 * log M_max) ≥ K_thresh
    have hK₁_log : η₀ * Real.log X / (2 * Real.log (M_max : ℝ)) ≤ (K₁ : ℝ) := by
      have hΔ_le : mrDelta δ₁ M_max K₁ ≤ K₁ := by
        unfold mrDelta; apply Nat.floor_le_of_le
        rw [div_le_iff₀ hE_pos]
        have hE1 : (1 : ℝ) ≤ (mrEmax M_max : ℝ) := by exact_mod_cast mrEmax_pos hb.hM_max
        have := hb.hδ₁_le; nlinarith [Nat.cast_nonneg (α := ℝ) K₁]
      have hK2_le : K₂ ≤ 2 * K₁ := by dsimp [K₂]; omega
      have hL_pow : (L_mod : ℝ) ≤ (M_max : ℝ) ^ (2 * K₁) := by
        have hnat : L_mod ≤ M_max ^ (2 * K₁) := by
          dsimp [L_mod]; rw [mrPlace_eq_prod]
          calc ∏ j ∈ range K₂, m_seq j ≤ ∏ _j ∈ range K₂, M_max := Finset.prod_le_prod fun j _ => hb.hm_hi j
            _ = M_max ^ K₂ := by simp
            _ ≤ M_max ^ (2 * K₁) := Nat.pow_le_pow_right (by omega) hK2_le
        exact_mod_cast hnat
      have hX_le_L : X ^ η₀ ≤ (L_mod : ℝ) := by
        have hM₀_le_T : (M₀ : ℝ) ≤ (T_mod : ℝ) := by
          have : M₀ ≤ T_mod := by dsimp [T_mod, Λ]; exact le_trans (Nat.le_mul_of_pos_right M₀ hH_ge1) (Nat.le_mul_of_pos_right _ hH_ge1)
          exact_mod_cast this
        have hT_le_L : (T_mod : ℝ) ≤ (L_mod : ℝ) := by exact_mod_cast hL_lo_nat
        linarith
      have hlog1 := Real.log_le_log (Real.rpow_pos_of_pos hX_pos η₀) (le_trans hX_le_L hL_pow)
      rw [Real.log_rpow hX_pos, Real.log_pow] at hlog1
      rw [div_le_iff₀ (by positivity)]
      push_cast at hlog1; linarith
    have hK₁_big : K_thresh ≤ (K₁ : ℝ) := by
      have h1 : Real.exp (4 * Real.log (M_max : ℝ) * K_thresh / η₀) ≤ X :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX_big
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      have h3 : 2 * K_thresh ≤ η₀ * Real.log X / (2 * Real.log (M_max : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have h4 := (div_le_iff₀ hη₀_pos).mp h2
        linarith
      have hKt_nn : 0 ≤ K_thresh := by
        have : (0 : ℝ) ≤ 2 * (J₀ : ℝ) + 10 := by positivity
        exact le_trans this (le_max_left _ _)
      linarith
    -- Lower bound Δ(K₁) ≥ δ₁ * K₁ / (2 * E_max) ≥ 5
    have hΔ_lb : δ₁ * (K₁ : ℝ) / (2 * (mrEmax M_max : ℝ)) ≤ (mrDelta δ₁ M_max K₁ : ℝ) := by
      have hfl : δ₁ * (K₁ : ℝ) / (mrEmax M_max : ℝ) - 1 ≤ (mrDelta δ₁ M_max K₁ : ℝ) := by
        unfold mrDelta; linarith [Nat.lt_floor_add_one (δ₁ * (K₁ : ℝ) / (mrEmax M_max : ℝ))]
      have hKt3 : 8 * (mrEmax M_max : ℝ) / δ₁ + 10 ≤ K_thresh :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have h1 : 8 * (mrEmax M_max : ℝ) ≤ δ₁ * (K₁ : ℝ) := by
        have := (div_le_iff₀ hb.hδ₁_pos).mp (by linarith : 8 * (mrEmax M_max : ℝ) / δ₁ ≤ (K₁ : ℝ))
        linarith
      have h2 : 4 ≤ δ₁ * (K₁ : ℝ) / (2 * (mrEmax M_max : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have heq : δ₁ * (K₁ : ℝ) / (mrEmax M_max : ℝ) = 2 * (δ₁ * (K₁ : ℝ) / (2 * (mrEmax M_max : ℝ))) := by ring
      linarith
    have hΔ_ge5 : 5 ≤ K₂ - K₁ := by
      have hKt3 : 8 * (mrEmax M_max : ℝ) / δ₁ + 10 ≤ K_thresh :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have h1 : 8 * (mrEmax M_max : ℝ) ≤ δ₁ * (K₁ : ℝ) := by
        have := (div_le_iff₀ hb.hδ₁_pos).mp (by linarith : 8 * (mrEmax M_max : ℝ) / δ₁ ≤ (K₁ : ℝ))
        linarith
      have h2 : (4 : ℝ) < (mrDelta δ₁ M_max K₁ : ℝ) := by
        have hfl : δ₁ * (K₁ : ℝ) / (mrEmax M_max : ℝ) - 1 ≤ (mrDelta δ₁ M_max K₁ : ℝ) := by
          unfold mrDelta; linarith [Nat.lt_floor_add_one (δ₁ * (K₁ : ℝ) / (mrEmax M_max : ℝ))]
        have h3 : 8 ≤ δ₁ * (K₁ : ℝ) / (mrEmax M_max : ℝ) := (le_div_iff₀ hE_pos).mpr h1
        linarith
      have hnat : 5 ≤ mrDelta δ₁ M_max K₁ := by
        have : (4 : ℕ) < mrDelta δ₁ M_max K₁ := by exact_mod_cast h2
        omega
      dsimp [K₂]; omega
    -- Lower bound B₂ ≥ 2^(Δ(K₁)) ≥ X^c₁
    have hB₂_lb : X ^ c₁ ≤ (B₂ : ℝ) := by
      have h2pow : (2 : ℝ) ^ (mrDelta δ₁ M_max K₁) ≤ (B₂ : ℝ) := by
        have hnat : 2 ^ (mrDelta δ₁ M_max K₁) ≤ B₂ := by
          rw [hB₂_eq, mrPlace_eq_prod]
          have hsub : K₂ - K₁ = mrDelta δ₁ M_max K₁ := by dsimp [K₂]; omega
          rw [hsub]
          calc 2 ^ (mrDelta δ₁ M_max K₁) = ∏ _j ∈ range _, 2 := by simp
            _ ≤ ∏ j ∈ range _, m_seq (K₁ + j) := Finset.prod_le_prod fun j _ => hb.hm_lo (K₁ + j)
        exact_mod_cast hnat
      have hexp_le : c₁ * Real.log X ≤ (mrDelta δ₁ M_max K₁ : ℝ) * Real.log 2 := by
        have h1 : (δ₁ * η₀) / (4 * (mrEmax M_max : ℝ) * Real.log (M_max : ℝ)) * Real.log X ≤
            (mrDelta δ₁ M_max K₁ : ℝ) := by
          have := mul_le_mul_of_nonneg_left hK₁_log (div_nonneg hb.hδ₁_pos.le (by positivity : (0 : ℝ) ≤ 2 * (mrEmax M_max : ℝ)))
          have heq : δ₁ / (2 * (mrEmax M_max : ℝ)) * (η₀ * Real.log X / (2 * Real.log (M_max : ℝ))) =
              (δ₁ * η₀) / (4 * (mrEmax M_max : ℝ) * Real.log (M_max : ℝ)) * Real.log X := by ring
          have heq2 : δ₁ / (2 * (mrEmax M_max : ℝ)) * (K₁ : ℝ) = δ₁ * (K₁ : ℝ) / (2 * (mrEmax M_max : ℝ)) := by ring
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hlog2_pos.le
        have heq3 : (δ₁ * η₀) / (4 * (mrEmax M_max : ℝ) * Real.log (M_max : ℝ)) * Real.log X * Real.log 2 =
            c₁ * Real.log X := by dsimp [c₁, type2C1]; ring
        linarith
      calc X ^ c₁ = Real.exp (Real.log X * c₁) := Real.rpow_def_of_pos hX_pos c₁
        _ ≤ Real.exp ((mrDelta δ₁ M_max K₁ : ℝ) * Real.log 2) := Real.exp_le_exp.mpr (by linarith)
        _ = (2 : ℝ) ^ (mrDelta δ₁ M_max K₁) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
        _ ≤ (B₂ : ℝ) := h2pow
    -- Therefore B₁ = L_mod / B₂ ≤ M_max^2 * M₀ * H * Λ / X^c₁ ≤ M₀!
    have hB₁_le_M₀ : B₁ ≤ M₀ := by
      have h1 : (B₁ : ℝ) * (B₂ : ℝ) < (M_max : ℝ) ^ 2 * (M₀ : ℝ) * (H : ℝ) * (Λ : ℝ) := by
        have hL_cast : (L_mod : ℝ) < (M_max : ℝ) ^ 2 * (T_mod : ℝ) := by exact_mod_cast hL_hi_nat
        rw [hL_eq, Nat.cast_mul] at hL_cast
        dsimp [T_mod] at hL_cast; push_cast at hL_cast; linarith
      have hHL : (M_max : ℝ) ^ 2 * (H : ℝ) * (Λ : ℝ) ≤ X ^ c₁ := by
        have hM2_le : (M_max : ℝ) ^ 2 ≤ X ^ (c_min / 4) := by
          have : (M_max : ℝ) ^ 2 ≤ (M_max : ℝ) ^ 4 := by nlinarith [show (M_max : ℝ) ^ 4 = ((M_max : ℝ) ^ 2) ^ 2 by ring]
          nlinarith
        calc (M_max : ℝ) ^ 2 * (H : ℝ) * (Λ : ℝ)
            ≤ X ^ (c_min / 4) * X ^ θ * X ^ θ := by
              have hHL1 := mul_le_mul hM2_le hH_le (by positivity) (by positivity)
              exact mul_le_mul hHL1 hH_le (by positivity) (by positivity)
          _ = X ^ (c_min / 4 + θ + θ) := by rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
          _ ≤ X ^ c₁ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [θ]; linarith)
      have hB1_r : (B₁ : ℝ) ≤ (M₀ : ℝ) := by
        have h2 : (B₁ : ℝ) * X ^ c₁ ≤ (B₁ : ℝ) * (B₂ : ℝ) :=
          mul_le_mul_of_nonneg_left hB₂_lb (Nat.cast_nonneg B₁)
        have h3 : (M_max : ℝ) ^ 2 * (M₀ : ℝ) * (H : ℝ) * (Λ : ℝ) ≤ (M₀ : ℝ) * X ^ c₁ := by
          have := mul_le_mul_of_nonneg_left hHL hM₀_pos.le; linarith
        nlinarith [Real.rpow_pos_of_pos hX_pos c₁]
      exact_mod_cast hB1_r
    have hM₀_le_L : M₀ ≤ L_mod := by
      have h1 : M₀ ≤ T_mod := by dsimp [T_mod, Λ]; exact le_trans (Nat.le_mul_of_pos_right M₀ hH_ge1) (Nat.le_mul_of_pos_right _ hH_ge1)
      exact le_trans h1 hL_lo_nat
    -- U^2 bound on ψ from lem_mr_u2: Real.sqrt ‖u2Norm4 B₂ ψ‖ ≤ X ^ (-2 * c₂)
    set ψ : ℕ → ℂ := fun u => ePhase (γ * (mrSum0 (fun j => m_seq (K₁ + j)) (u % B₂) : ℝ))
    have hpsi_u2 : Real.sqrt ‖u2Norm4 B₂ ψ‖ ≤ X ^ (-2 * c₂) := by
      have hK₁_60 : 60 * (mrEmax M_max : ℝ) ≤ δ₁ * δ₂ * (K₁ : ℝ) := by
        have hKt2 : 60 * (mrEmax M_max : ℝ) / (δ₁ * δ₂) + 10 ≤ K_thresh :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        have hδ12 : 0 < δ₁ * δ₂ := mul_pos hb.hδ₁_pos hb.hδ₂_pos
        have := (div_le_iff₀ hδ12).mp (by linarith : 60 * (mrEmax M_max : ℝ) / (δ₁ * δ₂) ≤ (K₁ : ℝ))
        linarith
      have hΔ_ge5_nat : 5 ≤ mrDelta δ₁ M_max K₁ := by dsimp [K₂] at hΔ_ge5; omega
      have hres := u2Norm4_mrBlock_le hb hη₀_pos hX hK₁_ge hK₁_log hK₁_60 hΔ_lb hΔ_ge5_nat
      dsimp only [ψ, c₂]; rw [hB₂_eq]; exact hres
    -- Now apply bilinear_block_cs and bound the off-diagonal sum via lem_mr_prelim_a, lem_mr_prelim_b, lem_mr_halfscale!
    set F : ℕ → ℕ → ℂ := fun m n => ePhase (γ * (mrSum0 m_seq (m * n) : ℝ) + α * ((m * n : ℕ) : ℝ))
    have hF_norm : ∀ m n, ‖F m n‖ = 1 := fun _ _ => ePhase_norm _
    have hcs_blk := bilinear_block_cs (m_lo := m_lo) (m_hi := m_hi) (n_lo := n_lo) (n_hi := n_hi) hH_ge1 a b F hF_norm
    set b' : ℕ → ℂ := fun n => if n ∈ I_N then b n else 0
    -- Helper: ∑ n ∈ I_N, ‖b' n‖ * ‖b' (n + h)‖ ≤ 2 * N₀ * (log X)^(A/2)
    have hb_pair1 : ∀ h : ℕ, ∑ n ∈ I_N, ‖b' n‖ * ‖b' (n + h)‖ ≤ 2 * (N₀ : ℝ) * (Real.log X) ^ (A / 2) := by
      intro h
      have h1 : ∀ n ∈ I_N, ‖b' n‖ * ‖b' (n + h)‖ ≤ (‖b' n‖ ^ 2 + ‖b' (n + h)‖ ^ 2) / 2 := fun n _ => by
        nlinarith [sq_nonneg (‖b' n‖ - ‖b' (n + h)‖)]
      have hsum_shift : ∑ n ∈ I_N, ‖b' (n + h)‖ ^ 2 ≤ ∑ n ∈ I_N, ‖b n‖ ^ 2 := by
        have h2 : ∑ n ∈ I_N, ‖b' (n + h)‖ ^ 2 = ∑ n ∈ I_N.filter (fun n => n + h ∈ I_N), ‖b (n + h)‖ ^ 2 := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => by dsimp [b']; split_ifs <;> simp
        rw [h2]
        have hinj : ∑ n ∈ I_N.filter (fun n => n + h ∈ I_N), ‖b (n + h)‖ ^ 2 =
            ∑ k ∈ (I_N.filter (fun n => n + h ∈ I_N)).image (fun n => n + h), ‖b k‖ ^ 2 := by
          rw [Finset.sum_image]; intro x _ y _ heq; dsimp only at heq; omega
        rw [hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
        intro k hk; rcases mem_image.mp hk with ⟨n, hn, rfl⟩; exact (mem_filter.mp hn).2
      have hsum_id : ∑ n ∈ I_N, ‖b' n‖ ^ 2 = ∑ n ∈ I_N, ‖b n‖ ^ 2 :=
        Finset.sum_congr rfl fun n hn => by dsimp [b']; simp [hn]
      calc ∑ n ∈ I_N, ‖b' n‖ * ‖b' (n + h)‖
          ≤ ∑ n ∈ I_N, (‖b' n‖ ^ 2 + ‖b' (n + h)‖ ^ 2) / 2 := Finset.sum_le_sum h1
        _ = (∑ n ∈ I_N, ‖b' n‖ ^ 2 + ∑ n ∈ I_N, ‖b' (n + h)‖ ^ 2) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
        _ ≤ ∑ n ∈ I_N, ‖b n‖ ^ 2 := by linarith
        _ ≤ 2 * (N₀ : ℝ) * (Real.log X) ^ (A / 2) := hb2
    -- Helper: ∑ n ∈ I_N, ‖b' n‖^2 * ‖b' (n + h)‖^2 ≤ N₀ * (log X)^A
    have hb_pair2 : ∀ h : ℕ, ∑ n ∈ I_N, (‖b' n‖ * ‖b' (n + h)‖) ^ 2 ≤ (N₀ : ℝ) * (Real.log X) ^ A := by
      intro h
      have h1 : ∀ n ∈ I_N, (‖b' n‖ * ‖b' (n + h)‖) ^ 2 ≤ (‖b' n‖ ^ 4 + ‖b' (n + h)‖ ^ 4) / 2 := fun n _ => by
        nlinarith [sq_nonneg (‖b' n‖ ^ 2 - ‖b' (n + h)‖ ^ 2)]
      have hsum_shift : ∑ n ∈ I_N, ‖b' (n + h)‖ ^ 4 ≤ ∑ n ∈ I_N, ‖b n‖ ^ 4 := by
        have h2 : ∑ n ∈ I_N, ‖b' (n + h)‖ ^ 4 = ∑ n ∈ I_N.filter (fun n => n + h ∈ I_N), ‖b (n + h)‖ ^ 4 := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => by dsimp [b']; split_ifs <;> simp
        rw [h2]
        have hinj : ∑ n ∈ I_N.filter (fun n => n + h ∈ I_N), ‖b (n + h)‖ ^ 4 =
            ∑ k ∈ (I_N.filter (fun n => n + h ∈ I_N)).image (fun n => n + h), ‖b k‖ ^ 4 := by
          rw [Finset.sum_image]; intro x _ y _ heq; dsimp only at heq; omega
        rw [hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro k hk; rcases mem_image.mp hk with ⟨n, hn, rfl⟩; exact (mem_filter.mp hn).2
      have hsum_id : ∑ n ∈ I_N, ‖b' n‖ ^ 4 = ∑ n ∈ I_N, ‖b n‖ ^ 4 :=
        Finset.sum_congr rfl fun n hn => by dsimp [b']; simp [hn]
      calc ∑ n ∈ I_N, (‖b' n‖ * ‖b' (n + h)‖) ^ 2
          ≤ ∑ n ∈ I_N, (‖b' n‖ ^ 4 + ‖b' (n + h)‖ ^ 4) / 2 := Finset.sum_le_sum h1
        _ = (∑ n ∈ I_N, ‖b' n‖ ^ 4 + ∑ n ∈ I_N, ‖b' (n + h)‖ ^ 4) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
        _ ≤ ∑ n ∈ I_N, ‖b n‖ ^ 4 := by linarith
        _ ≤ (N₀ : ℝ) * (Real.log X) ^ A := hb4
    -- B₂ is M_max-smooth (for lem_mr_prelim_a)
    have hB₂_smooth : ∀ p : ℕ, p.Prime → p ∣ B₂ → p ≤ M_max := by
      intro p hp hpd
      rw [hB₂_eq, mrPlace_eq_prod] at hpd
      have hpd_ex : ∀ (s : Finset ℕ), p ∣ ∏ j ∈ s, m_seq (K₁ + j) → ∃ j ∈ s, p ∣ m_seq (K₁ + j) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro h; have := hp.two_le; have := Nat.le_of_dvd one_pos h; omega
        | insert a s ha ih =>
          intro h; rw [Finset.prod_insert ha] at h
          rcases hp.dvd_mul.mp h with h1 | h2
          · exact ⟨a, mem_insert_self a s, h1⟩
          · rcases ih h2 with ⟨j, hj, hjp⟩; exact ⟨j, mem_insert_of_mem hj, hjp⟩
      rcases hpd_ex (range (K₂ - K₁)) hpd with ⟨j, _, hjm⟩
      exact le_trans (Nat.le_of_dvd (by have := hb.hm_lo (K₁ + j); omega) hjm) (hb.hm_hi (K₁ + j))
    -- Bound each h ∈ Ico 1 H in the off-diagonal sum!
    have hoff_h : ∀ h ∈ Ico 1 H,
        ∑ n ∈ I_N, ‖b' n‖ * ‖b' (n + h)‖ * ‖∑ m ∈ I_M, F m (n + h) * starRingEnd ℂ (F m n)‖ ≤
          (6 * C_r + 16) * (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2) * (H : ℝ) ^ (-(1 / 2 : ℝ)) +
          (2 * C_dyad * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2)) *
            (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2 + ((M_max : ℝ) + 2) / 2) *
            (H : ℝ) ^ 4 * X ^ (-c₂) := by
      intro h hh
      have hh1 : 1 ≤ h := (mem_Ico.mp hh).1
      have hhH : h ≤ H := (mem_Ico.mp hh).2.le
      -- Split I_M into M_bad (gcd(m, B₂) > Y) and M_good (gcd(m, B₂) ≤ Y)
      set M_good := I_M.filter (fun m => (Nat.gcd m B₂ : ℝ) ≤ Y)
      set M_bad := I_M.filter (fun m => ¬((Nat.gcd m B₂ : ℝ) ≤ Y))
      -- Bound (1): M_bad cardinality via lem_mr_prelim_a
      have hM_bad_card : (M_bad.card : ℝ) ≤ 3 * C_r * (M₀ : ℝ) * Y ^ (-(1 / 2 : ℝ)) := by
        have hpre := lem_mr_prelim_a hb.hM_max hB₂_pos hB₂_smooth (m_lo : ℤ) hY_ge1 (L := I_M.card)
        have hbij : M_bad.card = ((Ico (m_lo : ℤ) ((m_lo : ℤ) + (I_M.card : ℤ))).filter
            (fun x => Y < (Nat.gcd x.natAbs B₂ : ℝ))).card := by
          refine Finset.card_bij (fun m _ => (m : ℤ)) ?_ ?_ ?_
          · intro m hm; rw [mem_filter] at hm ⊢
            have hmI := mem_Ico.mp hm.1
            refine ⟨mem_Ico.mpr ⟨by omega, ?_⟩, by simpa using lt_of_not_ge hm.2⟩
            have : I_M.card = m_hi - m_lo := Nat.card_Ico m_lo m_hi
            omega
          · intro a _ b_val _ heq; exact_mod_cast heq
          · intro x hx; rw [mem_filter, mem_Ico] at hx
            have hcard_eq : I_M.card = m_hi - m_lo := Nat.card_Ico m_lo m_hi
            refine ⟨x.toNat, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, Int.toNat_of_nonneg (by omega)⟩
            have hx_abs : x.natAbs = x.toNat := by omega
            rw [← hx_abs]; exact not_le.mpr hx.2
        rw [hbij]
        have hY_le_M : Y ^ (1 / 2 : ℝ) ≤ (M₀ : ℝ) * Y ^ (-(1 / 2 : ℝ)) := by
          have hY_pos : 0 < Y := by linarith
          have h1 : Y ^ (1 / 2 : ℝ) = Y * Y ^ (-(1 / 2 : ℝ)) := by
            have hadd := Real.rpow_add hY_pos 1 (-(1 / 2 : ℝ))
            rw [Real.rpow_one] at hadd; rw [← hadd]; norm_num
          rw [h1]; exact mul_le_mul_of_nonneg_right hH_le_M₀ (by positivity)
        calc (((Ico (m_lo : ℤ) ((m_lo : ℤ) + (I_M.card : ℤ))).filter
                (fun x => Y < (Nat.gcd x.natAbs B₂ : ℝ))).card : ℝ)
            ≤ C_r * ((I_M.card : ℝ) * Y ^ (-(1 / 2 : ℝ)) + Y ^ (1 / 2 : ℝ)) := hpre
          _ ≤ C_r * ((2 * (M₀ : ℝ)) * Y ^ (-(1 / 2 : ℝ)) + (M₀ : ℝ) * Y ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hIM_card (by positivity)) hY_le_M) hC_r_pos.le
          _ = 3 * C_r * (M₀ : ℝ) * Y ^ (-(1 / 2 : ℝ)) := by ring
      -- Split each n-term into: M_bad + carry mismatch on M_good + periodic main term on M_good
      let P_term (n : ℕ) : ℂ := ∑ m ∈ M_good,
        ePhase (α * (h : ℝ) * (m : ℝ)) * mrPhaseTrunc m_seq γ K₂ (m * (n + h)) *
          starRingEnd ℂ (mrPhaseTrunc m_seq γ K₂ (m * n))
      let badCarry (m n : ℕ) : Prop :=
        ePhase (γ * ((mrSum0 m_seq (m * (n + h)) : ℝ) - (mrSum0 m_seq (m * n) : ℝ))) ≠
        mrPhaseTrunc m_seq γ K₂ (m * (n + h)) * starRingEnd ℂ (mrPhaseTrunc m_seq γ K₂ (m * n))
      have hsplit_n : ∀ n ∈ I_N,
          ‖∑ m ∈ I_M, F m (n + h) * starRingEnd ℂ (F m n)‖ ≤
            (M_bad.card : ℝ) +
            2 * ∑ m ∈ M_good, (if badCarry m n then (1 : ℝ) else 0) +
            ‖P_term n‖ := by
        intro n _
        have hF_diff : ∀ m, F m (n + h) * starRingEnd ℂ (F m n) =
            ePhase (α * (h : ℝ) * (m : ℝ)) *
              ePhase (γ * ((mrSum0 m_seq (m * (n + h)) : ℝ) - (mrSum0 m_seq (m * n) : ℝ))) := by
          intro m; dsimp [F]; rw [ePhase_conj, ← ePhase_add, ← ePhase_add]
          congr 1; push_cast; ring
        have hpart_M := Finset.sum_filter_add_sum_filter_not I_M (fun m => (Nat.gcd m B₂ : ℝ) ≤ Y)
          (fun m => F m (n + h) * starRingEnd ℂ (F m n))
        rw [← hpart_M]
        have hbad_le : ‖∑ m ∈ M_bad, F m (n + h) * starRingEnd ℂ (F m n)‖ ≤ (M_bad.card : ℝ) := by
          calc _ ≤ ∑ _m ∈ M_bad, (1 : ℝ) := by
                  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
                  rw [norm_mul, Complex.norm_conj, hF_norm, hF_norm]; norm_num
            _ = (M_bad.card : ℝ) := by simp
        have hgood_le : ‖∑ m ∈ M_good, F m (n + h) * starRingEnd ℂ (F m n)‖ ≤
            ‖P_term n‖ + 2 * ∑ m ∈ M_good, (if badCarry m n then (1 : ℝ) else 0) := by
          have hsub : (∑ m ∈ M_good, F m (n + h) * starRingEnd ℂ (F m n)) =
              P_term n + ∑ m ∈ M_good, (F m (n + h) * starRingEnd ℂ (F m n) -
                ePhase (α * (h : ℝ) * (m : ℝ)) * mrPhaseTrunc m_seq γ K₂ (m * (n + h)) *
                  starRingEnd ℂ (mrPhaseTrunc m_seq γ K₂ (m * n))) := by
            dsimp [P_term]; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun m _ => by ring
          rw [hsub]
          refine le_trans (norm_add_le _ _) (add_le_add le_rfl ?_)
          rw [Finset.mul_sum]
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
          by_cases hbc : badCarry m n
          · simp only [hbc, ↓reduceIte, mul_one]
            calc ‖F m (n + h) * starRingEnd ℂ (F m n) -
                    ePhase (α * (h : ℝ) * (m : ℝ)) * mrPhaseTrunc m_seq γ K₂ (m * (n + h)) *
                      starRingEnd ℂ (mrPhaseTrunc m_seq γ K₂ (m * n))‖
                ≤ ‖F m (n + h) * starRingEnd ℂ (F m n)‖ +
                  ‖ePhase (α * (h : ℝ) * (m : ℝ)) * mrPhaseTrunc m_seq γ K₂ (m * (n + h)) *
                    starRingEnd ℂ (mrPhaseTrunc m_seq γ K₂ (m * n))‖ := norm_sub_le _ _
              _ = 2 := by
                  unfold mrPhaseTrunc
                  rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,
                      hF_norm, hF_norm, ePhase_norm, ePhase_norm, ePhase_norm]; norm_num
          · simp only [hbc, ↓reduceIte, mul_zero]
            have heq : ePhase (γ * ((mrSum0 m_seq (m * (n + h)) : ℝ) - (mrSum0 m_seq (m * n) : ℝ))) =
                mrPhaseTrunc m_seq γ K₂ (m * (n + h)) * starRingEnd ℂ (mrPhaseTrunc m_seq γ K₂ (m * n)) :=
              not_not.mp hbc
            rw [hF_diff m, heq, ← mul_assoc, sub_self, norm_zero]
        have htri := norm_add_le (∑ m ∈ M_good, F m (n + h) * starRingEnd ℂ (F m n))
          (∑ m ∈ M_bad, F m (n + h) * starRingEnd ℂ (F m n))
        linarith
      -- Bound the 3 sums over n ∈ I_N!
      -- Sum (1): M_bad contribution
      have hsum1 : ∑ n ∈ I_N, ‖b' n‖ * ‖b' (n + h)‖ * (M_bad.card : ℝ) ≤
          6 * C_r * (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2) * (H : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Finset.sum_mul]
        calc (∑ n ∈ I_N, ‖b' n‖ * ‖b' (n + h)‖) * (M_bad.card : ℝ)
            ≤ (2 * (N₀ : ℝ) * (Real.log X) ^ (A / 2)) * (3 * C_r * (M₀ : ℝ) * Y ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul (hb_pair1 h) hM_bad_card (Nat.cast_nonneg _) (by positivity)
          _ = 6 * C_r * (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2) * (H : ℝ) ^ (-(1 / 2 : ℝ)) := by
              dsimp [Y]; ring
      -- Sum (2): carry mismatch contribution via lem_mr_prelim_b
      have hsum2 : ∑ n ∈ I_N, ‖b' n‖ * ‖b' (n + h)‖ * (2 * ∑ m ∈ M_good, (if badCarry m n then (1 : ℝ) else 0)) ≤
          16 * (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2) * (H : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hswap : ∑ n ∈ I_N, ‖b' n‖ * ‖b' (n + h)‖ * (2 * ∑ m ∈ M_good, (if badCarry m n then (1 : ℝ) else 0)) =
            2 * ∑ m ∈ M_good, ∑ n ∈ I_N, (‖b' n‖ * ‖b' (n + h)‖) * (if badCarry m n then (1 : ℝ) else 0) := by
          have h1 : ∀ n ∈ I_N, ‖b' n‖ * ‖b' (n + h)‖ * (2 * ∑ m ∈ M_good, (if badCarry m n then (1 : ℝ) else 0)) =
              2 * ∑ m ∈ M_good, (‖b' n‖ * ‖b' (n + h)‖) * (if badCarry m n then (1 : ℝ) else 0) := fun n _ => by
            rw [← mul_assoc, mul_comm _ 2, mul_assoc, Finset.mul_sum]
          rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
        rw [hswap]
        have hm_bd : ∀ m ∈ M_good,
            ∑ n ∈ I_N, (‖b' n‖ * ‖b' (n + h)‖) * (if badCarry m n then (1 : ℝ) else 0) ≤
              4 * (N₀ : ℝ) * (Real.log X) ^ (A / 2) * (H : ℝ) ^ (-(1 / 2 : ℝ)) := by
          intro m hm
          have hm_I := mem_Icc.mp (hI_M (mem_filter.mp hm).1)
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_N
            (fun n => ‖b' n‖ * ‖b' (n + h)‖) (fun n => if badCarry m n then (1 : ℝ) else 0)
          have hbad_cnt : ∑ n ∈ I_N, (if badCarry m n then (1 : ℝ) else 0) ^ 2 ≤ 16 * (N₀ : ℝ) / (H : ℝ) := by
            have hsq_ite : ∀ n ∈ I_N, (if badCarry m n then (1 : ℝ) else 0) ^ 2 = if badCarry m n then 1 else 0 := by
              intro n _; split_ifs <;> norm_num
            rw [Finset.sum_congr rfl hsq_ite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hpre := lem_mr_prelim_b hb.hm_lo γ (K := K₂) (m_mul := m) (h := h) (N₀ := N₀)
              (by omega : 1 ≤ m) hh1 hN₀_ge1
            have hcard_le : (I_N.filter (fun n => badCarry m n)).card ≤
                ((Icc N₀ (2 * N₀)).filter (fun n =>
                  ePhase (γ * (((mrSum0 m_seq (m * (n + h)) : ℤ) - (mrSum0 m_seq (m * n) : ℤ) : ℤ) : ℝ)) ≠
                  mrPhaseTrunc m_seq γ K₂ (m * (n + h)) * starRingEnd ℂ (mrPhaseTrunc m_seq γ K₂ (m * n)))).card := by
              refine Finset.card_le_card fun n hn => ?_
              rw [mem_filter] at hn ⊢
              refine ⟨hI_N hn.1, ?_⟩
              have hc : (((mrSum0 m_seq (m * (n + h)) : ℤ) - (mrSum0 m_seq (m * n) : ℤ) : ℤ) : ℝ) =
                  (mrSum0 m_seq (m * (n + h)) : ℝ) - (mrSum0 m_seq (m * n) : ℝ) := by push_cast; rfl
              rw [hc]; exact hn.2
            have hle_pre : ((I_N.filter (fun n => badCarry m n)).card : ℝ) ≤
                (h : ℝ) * ((m : ℝ) * ((N₀ : ℝ) + (h : ℝ)) / (L_mod : ℝ) + 1) :=
              le_trans (by exact_mod_cast hcard_le) hpre
            have hm_le : (m : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hm_I.2
            have hh_le : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hhH
            have hL_ge : (M₀ : ℝ) * (H : ℝ) * (H : ℝ) ≤ (L_mod : ℝ) := by
              have : M₀ * H * H ≤ L_mod := hL_lo_nat; exact_mod_cast this
            have hL_rpos : (0 : ℝ) < (L_mod : ℝ) := Nat.cast_pos.mpr hL_pos
            have hdiv1 : (m : ℝ) * ((N₀ : ℝ) + (h : ℝ)) / (L_mod : ℝ) ≤ 4 * (N₀ : ℝ) / ((H : ℝ) * (H : ℝ)) := by
              rw [div_le_div_iff₀ hL_rpos (mul_pos hH_pos hH_pos)]
              have hnum : (m : ℝ) * ((N₀ : ℝ) + (h : ℝ)) ≤ 4 * (M₀ : ℝ) * (N₀ : ℝ) := by nlinarith
              nlinarith [mul_le_mul_of_nonneg_left hL_ge (by positivity : (0 : ℝ) ≤ 4 * (N₀ : ℝ))]
            have h1_le : (H : ℝ) ≤ (N₀ : ℝ) / (H : ℝ) := by
              rw [le_div_iff₀ hH_pos]
              have h1 : (H : ℝ) * (H : ℝ) ≤ X ^ (2 * θ) := by
                calc (H : ℝ) * (H : ℝ) ≤ X ^ θ * X ^ θ := mul_le_mul hH_le hH_le (by positivity) (by positivity)
                  _ = X ^ (2 * θ) := by rw [← Real.rpow_add hX_pos]; ring_nf
              have h2 : C_dyad ≤ X ^ (c_min / 4) := by
                have : (1 : ℝ) ≤ (M_max : ℝ) ^ 4 := hM4_ge1
                nlinarith
              have h3 : 2 * θ + c_min / 4 ≤ 1 / 2 := by
                have : c_min / 4 ≤ η₀ / 16 := by linarith
                linarith
              have h4 : X ^ (2 * θ) * C_dyad ≤ X ^ (1 / 2 : ℝ) := by
                calc X ^ (2 * θ) * C_dyad ≤ X ^ (2 * θ) * X ^ (c_min / 4) := mul_le_mul_of_nonneg_left h2 (by positivity)
                  _ = X ^ (2 * θ + c_min / 4) := (Real.rpow_add hX_pos _ _).symm
                  _ ≤ X ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) h3
              have h5 : X ^ (2 * θ) ≤ X ^ (1 / 2 : ℝ) / C_dyad := (le_div_iff₀ (by positivity)).mpr h4
              linarith
            have hmul_h : (h : ℝ) * (4 * (N₀ : ℝ) / ((H : ℝ) * (H : ℝ)) + 1) ≤ 5 * (N₀ : ℝ) / (H : ℝ) := by
              calc (h : ℝ) * (4 * (N₀ : ℝ) / ((H : ℝ) * (H : ℝ)) + 1)
                  ≤ (H : ℝ) * (4 * (N₀ : ℝ) / ((H : ℝ) * (H : ℝ)) + 1) :=
                    mul_le_mul_of_nonneg_right hh_le (by positivity)
                _ = 4 * (N₀ : ℝ) / (H : ℝ) + (H : ℝ) := by field_simp [hH_pos.ne']
                _ ≤ 5 * (N₀ : ℝ) / (H : ℝ) := by
                    rw [show 5 * (N₀ : ℝ) / (H : ℝ) = 4 * (N₀ : ℝ) / (H : ℝ) + (N₀ : ℝ) / (H : ℝ) by ring]
                    linarith
            have hstep : (h : ℝ) * ((m : ℝ) * ((N₀ : ℝ) + (h : ℝ)) / (L_mod : ℝ) + 1) ≤
                (h : ℝ) * (4 * (N₀ : ℝ) / ((H : ℝ) * (H : ℝ)) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg h)
            have h5le16 : 5 * (N₀ : ℝ) / (H : ℝ) ≤ 16 * (N₀ : ℝ) / (H : ℝ) := by
              rw [div_le_div_iff_of_pos_right hH_pos]; linarith
            linarith
          have hsq_le : (∑ n ∈ I_N, (‖b' n‖ * ‖b' (n + h)‖) * (if badCarry m n then (1 : ℝ) else 0)) ^ 2 ≤
              (4 * (N₀ : ℝ) * (Real.log X) ^ (A / 2) * (H : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
            have hpowA : ((Real.log X) ^ (A / 2)) ^ 2 = (Real.log X) ^ A := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hlogX_pos.le]; congr 1; push_cast; ring
            have hpowH : ((H : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (H : ℝ)⁻¹ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; norm_num; rw [Real.rpow_neg_one]
            have hrhs : (4 * (N₀ : ℝ) * (Real.log X) ^ (A / 2) * (H : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 =
                ((N₀ : ℝ) * (Real.log X) ^ A) * (16 * (N₀ : ℝ) / (H : ℝ)) := by
              rw [mul_pow, mul_pow, mul_pow, hpowA, hpowH]; ring
            rw [hrhs]
            exact le_trans hcs (mul_le_mul (hb_pair2 h) hbad_cnt (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
          exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq_le
        calc 2 * ∑ m ∈ M_good, ∑ n ∈ I_N, (‖b' n‖ * ‖b' (n + h)‖) * (if badCarry m n then (1 : ℝ) else 0)
            ≤ 2 * ∑ _m ∈ M_good, (4 * (N₀ : ℝ) * (Real.log X) ^ (A / 2) * (H : ℝ) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hm_bd) (by norm_num)
          _ = 2 * (M_good.card : ℝ) * (4 * (N₀ : ℝ) * (Real.log X) ^ (A / 2) * (H : ℝ) ^ (-(1 / 2 : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 2 * (2 * (M₀ : ℝ)) * (4 * (N₀ : ℝ) * (Real.log X) ^ (A / 2) * (H : ℝ) ^ (-(1 / 2 : ℝ))) := by
              have hMg : (M_good.card : ℝ) ≤ 2 * (M₀ : ℝ) :=
                le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hIM_card
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMg (by norm_num)) (by positivity)
          _ = 16 * (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2) * (H : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
      -- Sum (3): periodic main term via type2_periodic_term_le!
      have hsum3 : ∑ n ∈ I_N, ‖b' n‖ * ‖b' (n + h)‖ * ‖P_term n‖ ≤
          (2 * C_dyad * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2)) *
            (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2 + ((M_max : ℝ) + 2) / 2) *
            (H : ℝ) ^ 4 * X ^ (-c₂) := by
        have hK₁_pos : 0 < K₁ := lt_of_lt_of_le hb.hJ₀ hK₁_ge
        have hK12 : K₁ < K₂ := by dsimp [K₂]; omega
        have hH_le_Xhalf : (H : ℝ) ≤ X ^ (1 / 2 : ℝ) :=
          le_trans hH_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        have hres := type2_periodic_term_le hb.hm_lo hb.hm_hi hb.hM_max hX hC_dyad hA
          hM₀_ge1 hN₀_ge1 hH_ge1 hh1 hhH hK₁_pos hK12 hMN_lo hM₀_hi hH_le_Xhalf hI_M hI_N
          hdvd hB₁_le_M₀ hM₀_le_L hL_hi_nat (fun n => ‖b' n‖ * ‖b' (n + h)‖)
          (fun _ => by positivity) (hb_pair2 h) hpsi_u2 (γ := γ) (α := α)
        simpa only [I_N, P_term, M_good, C_hs, C_log2B, Y] using hres
      -- Combine hsum1, hsum2, hsum3 using hsplit_n!
      calc ∑ n ∈ I_N, ‖b' n‖ * ‖b' (n + h)‖ * ‖∑ m ∈ I_M, F m (n + h) * starRingEnd ℂ (F m n)‖
          ≤ ∑ n ∈ I_N, ‖b' n‖ * ‖b' (n + h)‖ *
              ((M_bad.card : ℝ) + 2 * ∑ m ∈ M_good, (if badCarry m n then (1 : ℝ) else 0) + ‖P_term n‖) :=
            Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hsplit_n n hn) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (∑ n ∈ I_N, ‖b' n‖ * ‖b' (n + h)‖ * (M_bad.card : ℝ)) +
            (∑ n ∈ I_N, ‖b' n‖ * ‖b' (n + h)‖ * (2 * ∑ m ∈ M_good, (if badCarry m n then (1 : ℝ) else 0))) +
            (∑ n ∈ I_N, ‖b' n‖ * ‖b' (n + h)‖ * ‖P_term n‖) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun n _ => by ring
        _ ≤ _ := by linarith only [hsum1, hsum2, hsum3]
    -- Combine diagonal + off-diagonal in hcs_blk and absorb logs into X^(c_min / 72)!
    have hlogX_ge1 : 1 ≤ Real.log X := by
      have h4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) (le_trans h4 (le_trans hX₁_ge4 hX_big))
      rwa [Real.log_exp] at this
    have houter : (((I_N.card / H + 1 : ℕ) : ℝ) * (∑ m ∈ I_M, ‖a m‖ ^ 2)) ≤
        3 * (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ A / (H : ℝ) := by
      have hdiv : ((I_N.card / H : ℕ) : ℝ) ≤ (I_N.card : ℝ) / (H : ℝ) := by
        rw [le_div_iff₀ hH_pos]; exact_mod_cast Nat.div_mul_le_self I_N.card H
      have h1 : ((I_N.card / H + 1 : ℕ) : ℝ) ≤ 3 * (N₀ : ℝ) / (H : ℝ) := by
        push_cast
        have h1_le : (1 : ℝ) ≤ (N₀ : ℝ) / (H : ℝ) := (one_le_div hH_pos).mpr hH_le_N₀
        have h2 : (I_N.card : ℝ) / (H : ℝ) ≤ 2 * (N₀ : ℝ) / (H : ℝ) := div_le_div_of_nonneg_right hIN_card hH_pos.le
        rw [show 3 * (N₀ : ℝ) / (H : ℝ) = 2 * (N₀ : ℝ) / (H : ℝ) + (N₀ : ℝ) / (H : ℝ) by ring]
        linarith only [hdiv, h1_le, h2]
      calc ((I_N.card / H + 1 : ℕ) : ℝ) * (∑ m ∈ I_M, ‖a m‖ ^ 2)
          ≤ (3 * (N₀ : ℝ) / (H : ℝ)) * ((M₀ : ℝ) * (Real.log X) ^ A) :=
            mul_le_mul h1 ha (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = 3 * (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ A / (H : ℝ) := by ring
    have hdiag_bd : (I_M.card : ℝ) * (∑ n ∈ I_N, ‖b n‖ ^ 2) ≤
        4 * (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2) := by
      calc (I_M.card : ℝ) * (∑ n ∈ I_N, ‖b n‖ ^ 2)
          ≤ (2 * (M₀ : ℝ)) * (2 * (N₀ : ℝ) * (Real.log X) ^ (A / 2)) :=
            mul_le_mul hIM_card hb2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = 4 * (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2) := by ring
    have hoff_sum : 2 * ∑ h ∈ Ico 1 H, ∑ n ∈ I_N,
          ‖b' n‖ * ‖b' (n + h)‖ * ‖∑ m ∈ I_M, F m (n + h) * starRingEnd ℂ (F m n)‖ ≤
        (2 * (H : ℝ)) * ((6 * C_r + 16) * (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2) * (H : ℝ) ^ (-(1 / 2 : ℝ)) +
          (2 * C_dyad * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2)) *
            (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2 + ((M_max : ℝ) + 2) / 2) *
            (H : ℝ) ^ 4 * X ^ (-c₂)) := by
      have hcard_H : ((Ico 1 H).card : ℝ) ≤ (H : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast (by omega : H - 1 ≤ H)
      calc 2 * ∑ h ∈ Ico 1 H, ∑ n ∈ I_N,
              ‖b' n‖ * ‖b' (n + h)‖ * ‖∑ m ∈ I_M, F m (n + h) * starRingEnd ℂ (F m n)‖
          ≤ 2 * ∑ _h ∈ Ico 1 H,
              ((6 * C_r + 16) * (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2) * (H : ℝ) ^ (-(1 / 2 : ℝ)) +
                (2 * C_dyad * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2)) *
                  (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2 + ((M_max : ℝ) + 2) / 2) *
                  (H : ℝ) ^ 4 * X ^ (-c₂)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hoff_h) (by norm_num)
        _ = (2 * ((Ico 1 H).card : ℝ)) * _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (2 * (H : ℝ)) * _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    -- Bound each power factor by X ^ (-θ / 2) and each log factor by (log X)^(2 A + M_max + 4) ≤ C_log * X^(c_min / 72)!
    have hH_inv_le : (H : ℝ)⁻¹ ≤ 2 * X ^ (-(θ / 2)) := by
      have h1 : (H : ℝ)⁻¹ ≤ 2 * X ^ (-θ) := by
        rw [Real.rpow_neg hX_pos.le, inv_le_iff_one_le_mul₀ hH_pos]
        have := mul_le_mul_of_nonneg_left hH_lb (by positivity : 0 ≤ 2 * (X ^ θ)⁻¹)
        have hcancel : 2 * (X ^ θ)⁻¹ * (X ^ θ / 2) = 1 := by field_simp [(Real.rpow_pos_of_pos hX_pos θ).ne']
        linarith
      have h2 : X ^ (-θ) ≤ X ^ (-(θ / 2)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith
    have hH_mhalf_le : (H : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * X ^ (-(θ / 2)) := by
      have h1 : (H : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (X ^ θ / 2) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hH_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hH_lb (by norm_num))
      have h2 : (X ^ θ / 2) ^ (-(1 / 2 : ℝ)) = 2 ^ (1 / 2 : ℝ) * X ^ (-(θ / 2)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hX_pos.le,
            Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
        ring_nf
      have h2_le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at this
      rw [h2] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2_le (by positivity))
    have hH4_X : (H : ℝ) ^ 4 * X ^ (-c₂) ≤ X ^ (-(θ / 2)) := by
      have h1 : (H : ℝ) ^ 4 ≤ X ^ (4 * θ) := by
        calc (H : ℝ) ^ 4 ≤ (X ^ θ) ^ 4 := pow_le_pow_left₀ hH_pos.le hH_le 4
          _ = X ^ (4 * θ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; push_cast; ring
      calc (H : ℝ) ^ 4 * X ^ (-c₂)
          ≤ X ^ (4 * θ) * X ^ (-c₂) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = X ^ (4 * θ + (-c₂)) := (Real.rpow_add hX_pos _ _).symm
        _ ≤ X ^ (-(θ / 2)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [θ]; linarith)
    have hlog_bd1 : (Real.log X) ^ A * (Real.log X) ^ (A / 2) ≤ C_log * X ^ (c_min / 72) := by
      rw [← Real.rpow_add hlogX_pos]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)) (hC_log X hX)
    have hlog_bd2 : (Real.log X) ^ A * (Real.log X) ^ (A / 2 + ((M_max : ℝ) + 2) / 2) ≤ C_log * X ^ (c_min / 72) := by
      rw [← Real.rpow_add hlogX_pos]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)) (hC_log X hX)
    have hMN_sq : ((M₀ : ℝ) * (N₀ : ℝ)) ^ 2 ≤ C_dyad ^ 2 * X ^ 2 := by
      calc ((M₀ : ℝ) * (N₀ : ℝ)) ^ 2 ≤ (C_dyad * X) ^ 2 := pow_le_pow_left₀ (by positivity) hMN_hi 2
        _ = C_dyad ^ 2 * X ^ 2 := mul_pow _ _ _
    have hX_exp : X ^ 2 * X ^ (-(θ / 2)) * X ^ (c_min / 72) ≤ X ^ (2 - 2 * c_II) := by
      rw [show X ^ 2 = X ^ (2 : ℝ) from (Real.rpow_two X).symm,
          ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      have hθ_eq : θ = c_min / 8 := rfl
      have hcII_eq : c_II = c_min / 48 := rfl
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hθ_eq, hcII_eq, hc_min_pos])
    -- Assemble ‖S_II‖^2 ≤ C_main_sq * X^(2 - 2 c_II)!
    have hS_sq : ‖∑ m ∈ I_M, ∑ n ∈ I_N, a m * b n * F m n‖ ^ 2 ≤ C_main_sq * X ^ (2 - 2 * c_II) := by
      have hinner_nn : 0 ≤ (I_M.card : ℝ) * (∑ n ∈ I_N, ‖b n‖ ^ 2) +
          2 * ∑ h ∈ Ico 1 H, ∑ n ∈ I_N, ‖b' n‖ * ‖b' (n + h)‖ * ‖∑ m ∈ I_M, F m (n + h) * starRingEnd ℂ (F m n)‖ :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)))
      have h1 := le_trans hcs_blk (mul_le_mul houter (add_le_add hdiag_bd hoff_sum) hinner_nn (by positivity))
      -- Distribute outer factor 3 M₀ N₀ (log X)^A / H into the 3 terms!
      have hdist : (3 * (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ A / (H : ℝ)) *
            (4 * (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2) +
              (2 * (H : ℝ)) * ((6 * C_r + 16) * (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2) * (H : ℝ) ^ (-(1 / 2 : ℝ)) +
                (2 * C_dyad * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2)) *
                  (M₀ : ℝ) * (N₀ : ℝ) * (Real.log X) ^ (A / 2 + ((M_max : ℝ) + 2) / 2) *
                  (H : ℝ) ^ 4 * X ^ (-c₂))) =
          12 * ((M₀ : ℝ) * (N₀ : ℝ)) ^ 2 * ((Real.log X) ^ A * (Real.log X) ^ (A / 2)) * (H : ℝ)⁻¹ +
          6 * (6 * C_r + 16) * ((M₀ : ℝ) * (N₀ : ℝ)) ^ 2 * ((Real.log X) ^ A * (Real.log X) ^ (A / 2)) * (H : ℝ) ^ (-(1 / 2 : ℝ)) +
          12 * C_dyad * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2) *
            ((M₀ : ℝ) * (N₀ : ℝ)) ^ 2 * ((Real.log X) ^ A * (Real.log X) ^ (A / 2 + ((M_max : ℝ) + 2) / 2)) *
            ((H : ℝ) ^ 4 * X ^ (-c₂)) := by
        field_simp [hH_pos.ne']; ring
      rw [hdist] at h1
      have hT1 : 12 * ((M₀ : ℝ) * (N₀ : ℝ)) ^ 2 * ((Real.log X) ^ A * (Real.log X) ^ (A / 2)) * (H : ℝ)⁻¹ ≤
          24 * C_dyad ^ 2 * C_log * X ^ (2 - 2 * c_II) := by
        have ha1 := mul_le_mul hMN_sq hlog_bd1 (by positivity) (by positivity)
        have ha2 := mul_le_mul ha1 hH_inv_le (by positivity) (by positivity)
        calc 12 * ((M₀ : ℝ) * (N₀ : ℝ)) ^ 2 * ((Real.log X) ^ A * (Real.log X) ^ (A / 2)) * (H : ℝ)⁻¹
            ≤ 12 * (C_dyad ^ 2 * X ^ 2 * (C_log * X ^ (c_min / 72)) * (2 * X ^ (-(θ / 2)))) := by linarith
          _ = 24 * C_dyad ^ 2 * C_log * (X ^ 2 * X ^ (-(θ / 2)) * X ^ (c_min / 72)) := by ring
          _ ≤ 24 * C_dyad ^ 2 * C_log * X ^ (2 - 2 * c_II) := mul_le_mul_of_nonneg_left hX_exp (by positivity)
      have hT2 : 6 * (6 * C_r + 16) * ((M₀ : ℝ) * (N₀ : ℝ)) ^ 2 * ((Real.log X) ^ A * (Real.log X) ^ (A / 2)) * (H : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          12 * (6 * C_r + 16) * C_dyad ^ 2 * C_log * X ^ (2 - 2 * c_II) := by
        have ha1 := mul_le_mul hMN_sq hlog_bd1 (by positivity) (by positivity)
        have ha2 := mul_le_mul ha1 hH_mhalf_le (by positivity) (by positivity)
        calc 6 * (6 * C_r + 16) * ((M₀ : ℝ) * (N₀ : ℝ)) ^ 2 * ((Real.log X) ^ A * (Real.log X) ^ (A / 2)) * (H : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ 6 * (6 * C_r + 16) * (C_dyad ^ 2 * X ^ 2 * (C_log * X ^ (c_min / 72)) * (2 * X ^ (-(θ / 2)))) := by
              have := mul_le_mul_of_nonneg_left ha2 (by positivity : (0 : ℝ) ≤ 6 * (6 * C_r + 16)); linarith
          _ = 12 * (6 * C_r + 16) * C_dyad ^ 2 * C_log * (X ^ 2 * X ^ (-(θ / 2)) * X ^ (c_min / 72)) := by ring
          _ ≤ 12 * (6 * C_r + 16) * C_dyad ^ 2 * C_log * X ^ (2 - 2 * c_II) := mul_le_mul_of_nonneg_left hX_exp (by positivity)
      have hT3 : 12 * C_dyad * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2) *
            ((M₀ : ℝ) * (N₀ : ℝ)) ^ 2 * ((Real.log X) ^ A * (Real.log X) ^ (A / 2 + ((M_max : ℝ) + 2) / 2)) *
            ((H : ℝ) ^ 4 * X ^ (-c₂)) ≤
          12 * C_dyad ^ 3 * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2) * C_log * X ^ (2 - 2 * c_II) := by
        have ha1 := mul_le_mul hMN_sq hlog_bd2 (by positivity) (by positivity)
        have ha2 := mul_le_mul ha1 hH4_X (by positivity) (by positivity)
        calc 12 * C_dyad * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2) *
              ((M₀ : ℝ) * (N₀ : ℝ)) ^ 2 * ((Real.log X) ^ A * (Real.log X) ^ (A / 2 + ((M_max : ℝ) + 2) / 2)) *
              ((H : ℝ) ^ 4 * X ^ (-c₂))
            ≤ (12 * C_dyad * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2)) *
              (C_dyad ^ 2 * X ^ 2 * (C_log * X ^ (c_min / 72)) * X ^ (-(θ / 2))) := by
              have := mul_le_mul_of_nonneg_left ha2 (by positivity : (0 : ℝ) ≤ 12 * C_dyad * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2))
              linarith
          _ = 12 * C_dyad ^ 3 * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2) * C_log *
              (X ^ 2 * X ^ (-(θ / 2)) * X ^ (c_min / 72)) := by ring
          _ ≤ 12 * C_dyad ^ 3 * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2) * C_log * X ^ (2 - 2 * c_II) :=
              mul_le_mul_of_nonneg_left hX_exp (by positivity)
      have hC_ge_sum : 24 * C_dyad ^ 2 * C_log + 12 * (6 * C_r + 16) * C_dyad ^ 2 * C_log +
          12 * C_dyad ^ 3 * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2) * C_log ≤ C_main_sq := by
        dsimp [C_main_sq]
        have hM_ge1 : (1 : ℝ) ≤ (M_max : ℝ) := by linarith only [hM2r]
        have hM3_le4 : (M_max : ℝ) ^ 3 ≤ (M_max : ℝ) ^ 4 := by
          have h1 : (M_max : ℝ) ^ 4 = (M_max : ℝ) ^ 3 * (M_max : ℝ) := by ring
          have hnn : (0 : ℝ) ≤ (M_max : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg M_max) 3
          nlinarith only [h1, hM_ge1, hnn]
        have hC2_le3 : C_dyad ^ 2 ≤ C_dyad ^ 3 := by
          have h1 : C_dyad ^ 3 = C_dyad ^ 2 * C_dyad := by ring
          have hnn : (0 : ℝ) ≤ C_dyad ^ 2 := sq_nonneg C_dyad
          nlinarith only [h1, hC_dyad, hnn]
        have hA1 : C_dyad ^ 2 ≤ C_dyad ^ 3 * (M_max : ℝ) ^ 4 := by
          have hnn : (0 : ℝ) ≤ C_dyad ^ 3 := by positivity
          nlinarith only [hC2_le3, hM4_ge1, hnn]
        have hA2 : (216 + 72 * C_r) * C_dyad ^ 2 * C_log ≤
            216 * C_dyad ^ 3 * (M_max : ℝ) ^ 4 * (1 + C_r) * C_log := by
          have h1 : (216 + 72 * C_r) ≤ 216 * (1 + C_r) := by linarith only [hC_r_pos]
          have h2 : (216 + 72 * C_r) * C_dyad ^ 2 ≤ 216 * (1 + C_r) * (C_dyad ^ 3 * (M_max : ℝ) ^ 4) :=
            mul_le_mul h1 hA1 (sq_nonneg _) (by linarith only [hC_r_pos])
          have h3 := mul_le_mul_of_nonneg_right h2 hC_log_pos.le
          linarith only [h3]
        have hA3 : 12 * C_dyad ^ 3 * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2) * C_log ≤
            250 * C_dyad ^ 3 * (M_max : ℝ) ^ 4 * (Real.sqrt C_hs * C_log2B ^ (M_max + 2)) * C_log := by
          have hnnM : (0 : ℝ) ≤ (M_max : ℝ) ^ 4 := by positivity
          have h1 : 12 * (M_max : ℝ) ^ 3 ≤ 250 * (M_max : ℝ) ^ 4 := by linarith only [hM3_le4, hnnM]
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ C_dyad ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2) * C_log)
          linarith only [h2]
        have hnn_rem : 0 ≤ C_dyad ^ 3 * (M_max : ℝ) ^ 4 * (1 + C_r) * C_log := by positivity
        linarith only [hA2, hA3, hnn_rem]
      have htot : ‖∑ m ∈ I_M, ∑ n ∈ I_N, a m * b n * F m n‖ ^ 2 ≤
          (24 * C_dyad ^ 2 * C_log + 12 * (6 * C_r + 16) * C_dyad ^ 2 * C_log +
            12 * C_dyad ^ 3 * (M_max : ℝ) ^ 3 * Real.sqrt C_hs * C_log2B ^ (M_max + 2) * C_log) * X ^ (2 - 2 * c_II) := by
        linarith only [h1, hT1, hT2, hT3]
      exact le_trans htot (mul_le_mul_of_nonneg_right hC_ge_sum (by positivity))
    -- Take square root!
    have hsq_rhs : (Real.sqrt C_main_sq * X ^ (1 - c_II)) ^ 2 = C_main_sq * X ^ (2 - 2 * c_II) := by
      rw [mul_pow, Real.sq_sqrt hC_main_sq_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      congr 2; push_cast; ring
    have hnorm_le : ‖∑ m ∈ I_M, ∑ n ∈ I_N, a m * b n * F m n‖ ≤ Real.sqrt C_main_sq * X ^ (1 - c_II) :=
      le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (by rw [hsq_rhs]; exact hS_sq)
    exact le_trans hnorm_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hX_pos.le _))
  · -- BOUNDED X < X₁: trivial Cauchy-Schwarz bound folds into C_small
    push Not at hX_big
    have htriv : ‖∑ m ∈ I_M, ∑ n ∈ I_N,
        a m * b n * ePhase (γ * (mrSum0 m_seq (m * n) : ℝ) + α * ((m * n : ℕ) : ℝ))‖ ≤
        (∑ m ∈ I_M, ‖a m‖) * (∑ n ∈ I_N, ‖b n‖) := by
      rw [Finset.sum_mul]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
      rw [Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul, norm_mul, ePhase_norm, mul_one]
    have ha1 : ∑ m ∈ I_M, ‖a m‖ ≤ 2 * (M₀ : ℝ) * (Real.log X) ^ (A / 2) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_M (fun _ => (1 : ℝ)) (fun m => ‖a m‖)
      have h1 : (∑ m ∈ I_M, ‖a m‖) ^ 2 ≤ (I_M.card : ℝ) * (∑ m ∈ I_M, ‖a m‖ ^ 2) := by simpa using hcs
      have hpow : ((Real.log X) ^ (A / 2)) ^ 2 = (Real.log X) ^ A := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlogX_pos.le]; congr 1; push_cast; ring
      have h2 : (∑ m ∈ I_M, ‖a m‖) ^ 2 ≤ (2 * (M₀ : ℝ) * (Real.log X) ^ (A / 2)) ^ 2 := by
        have hrhs : (2 * (M₀ : ℝ) * (Real.log X) ^ (A / 2)) ^ 2 = 4 * (M₀ : ℝ) ^ 2 * (Real.log X) ^ A := by
          rw [mul_pow, mul_pow, hpow]; ring
        rw [hrhs]
        have h3 := mul_le_mul hIM_card ha (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        nlinarith [mul_nonneg (sq_nonneg (M₀ : ℝ)) (Real.rpow_nonneg hlogX_pos.le A)]
      nlinarith [Finset.sum_nonneg fun m (_ : m ∈ I_M) => norm_nonneg (a m),
                 show (0 : ℝ) ≤ 2 * (M₀ : ℝ) * (Real.log X) ^ (A / 2) by positivity]
    have hb1 : ∑ n ∈ I_N, ‖b n‖ ≤ 2 * (N₀ : ℝ) * (Real.log X) ^ (A / 4) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_N (fun _ => (1 : ℝ)) (fun n => ‖b n‖)
      have h1 : (∑ n ∈ I_N, ‖b n‖) ^ 2 ≤ (I_N.card : ℝ) * (∑ n ∈ I_N, ‖b n‖ ^ 2) := by simpa using hcs
      have hpow : ((Real.log X) ^ (A / 4)) ^ 2 = (Real.log X) ^ (A / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlogX_pos.le]; congr 1; push_cast; ring
      have h2 : (∑ n ∈ I_N, ‖b n‖) ^ 2 ≤ (2 * (N₀ : ℝ) * (Real.log X) ^ (A / 4)) ^ 2 := by
        have hrhs : (2 * (N₀ : ℝ) * (Real.log X) ^ (A / 4)) ^ 2 = 4 * (N₀ : ℝ) ^ 2 * (Real.log X) ^ (A / 2) := by
          rw [mul_pow, mul_pow, hpow]; ring
        rw [hrhs]
        have h3 := mul_le_mul hIN_card hb2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        linarith
      nlinarith [Finset.sum_nonneg fun n (_ : n ∈ I_N) => norm_nonneg (b n),
                 show (0 : ℝ) ≤ 2 * (N₀ : ℝ) * (Real.log X) ^ (A / 4) by positivity]
    have hlog_le : (Real.log X) ^ (A / 2) * (Real.log X) ^ (A / 4) ≤ (Real.log X₁) ^ A := by
      rw [← Real.rpow_add hlogX_pos]
      have h1 : (Real.log X) ^ (A / 2 + A / 4) ≤ (Real.log X₁) ^ (A / 2 + A / 4) :=
        Real.rpow_le_rpow hlogX_pos.le (Real.log_le_log hX_pos hX_big.le) (by positivity)
      have hlogX1_ge1 : 1 ≤ Real.log X₁ := by
        have h4 : Real.exp 1 ≤ 4 := by
          have := Real.exp_one_lt_d9; linarith
        have := Real.log_le_log (Real.exp_pos 1) (le_trans h4 hX₁_ge4)
        rwa [Real.log_exp] at this
      exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le hlogX1_ge1 (by linarith))
    have hX_pow : X ≤ X₁ ^ c_II * X ^ (1 - c_II) := by
      have h1 : X ^ c_II ≤ X₁ ^ c_II := Real.rpow_le_rpow hX_pos.le hX_big.le hc_II_pos.le
      have h2 : X = X ^ c_II * X ^ (1 - c_II) := by
        rw [← Real.rpow_add hX_pos, add_sub_cancel, Real.rpow_one]
      conv_lhs => rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hX_pos.le _)
    calc _ ≤ (2 * (M₀ : ℝ) * (Real.log X) ^ (A / 2)) * (2 * (N₀ : ℝ) * (Real.log X) ^ (A / 4)) :=
          le_trans htriv (mul_le_mul ha1 hb1 (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
      _ = 4 * ((M₀ : ℝ) * (N₀ : ℝ)) * ((Real.log X) ^ (A / 2) * (Real.log X) ^ (A / 4)) := by ring
      _ ≤ 4 * (C_dyad * X) * (Real.log X₁) ^ A :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMN_hi (by norm_num)) hlog_le (by positivity) (by positivity)
      _ ≤ 4 * C_dyad * (Real.log X₁) ^ A * (X₁ ^ c_II * X ^ (1 - c_II)) := by
          have hnn : 0 ≤ 4 * C_dyad * (Real.log X₁) ^ A := by
            have : 0 < Real.log X₁ := Real.log_pos (by linarith); positivity
          have hlhs : 4 * (C_dyad * X) * (Real.log X₁) ^ A = (4 * C_dyad * (Real.log X₁) ^ A) * X := by ring
          have hrhs : 4 * C_dyad * (Real.log X₁) ^ A * (X₁ ^ c_II * X ^ (1 - c_II)) =
              (4 * C_dyad * (Real.log X₁) ^ A) * (X₁ ^ c_II * X ^ (1 - c_II)) := by ring
          rw [hlhs, hrhs]; exact mul_le_mul_of_nonneg_left hX_pow hnn
      _ = C_small * X ^ (1 - c_II) := by dsimp [C_small]; ring
      _ ≤ max (Real.sqrt C_main_sq) C_small * X ^ (1 - c_II) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hX_pos.le _)

#print axioms prop_mr_type1
#print axioms prop_mr_type2

end DigitSums.D14W26Mobius
