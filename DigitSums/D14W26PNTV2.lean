/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L051 Part 3 (Paper D14 / P17 `sarnak_numeration_and_cantor_divisors.tex`,
Section `sec:mr_powersaving`):
- `thm_mr_mobius_pnt` (`thm:mr_mobius_pnt`): Power-saving linear-phase Möbius and von Mangoldt
  bounds for balanced mixed-radix systems, proved 100% unconditionally via Vaughan's identities,
  `prop_mr_type1`, and `type2_hyperbolic_bound`.
- `cor_mr_pnt_bv` (`cor:mr_pnt_bv`): Mixed-radix prime number theorem in residue classes and
  unfactored Bombieri–Vinogradov estimate at level `Q = X^(δ/2)`.
-/
import Mathlib
import DigitSums.D14MixedRadix
import DigitSums.D14TwoMultU2
import DigitSums.D14W26LemmasV2
import DigitSums.D14W26MobiusV2
import DigitSums.D14W26Type2HypV2

set_option autoImplicit false

namespace DigitSums.D14W26PNT

open Finset Complex Real ArithmeticFunction
open DigitSums.D14MixedRadix
open DigitSums.D14TwoMultU2
open DigitSums.D14W26Lemmas
open DigitSums.D14W26Mobius
open DigitSums.D14W26Type2Hyp

/-- Swap a divisor-antidiagonal sum into a Type I double sum `∑_{d ≤ D} a(d) ∑_{k ≤ ⌊N/d⌋} F(d*k)`. -/
lemma sum_divisorsAntidiagonal_swap {N D : ℕ} (a F : ℕ → ℂ) (ha_supp : ∀ d, D < d → a d = 0) :
    ∑ n ∈ Ico 1 (N + 1), (∑ x ∈ Nat.divisorsAntidiagonal n, a x.1) * F n =
      ∑ d ∈ Icc 1 D, a d * ∑ k ∈ Icc 1 (Nat.floor ((N : ℝ) / (d : ℝ))), F (d * k) := by
  have hfloor : ∀ d ∈ Icc 1 D, Nat.floor ((N : ℝ) / (d : ℝ)) = N / d := fun d _ =>
    Nat.floor_div_eq_div (K := ℝ) N d
  have hrew_rhs : ∑ d ∈ Icc 1 D, a d * ∑ k ∈ Icc 1 (Nat.floor ((N : ℝ) / (d : ℝ))), F (d * k) =
      ∑ d ∈ Icc 1 D, ∑ k ∈ Icc 1 (N / d), a d * F (d * k) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hfloor d hd, Finset.mul_sum]
  rw [hrew_rhs]
  set S := ((Icc 1 D) ×ˢ (Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N)
  have hlhs : ∑ n ∈ Ico 1 (N + 1), (∑ x ∈ Nat.divisorsAntidiagonal n, a x.1) * F n =
      ∑ p ∈ S, a p.1 * F (p.1 * p.2) := by
    have h1 : ∀ n ∈ Ico 1 (N + 1), (∑ x ∈ Nat.divisorsAntidiagonal n, a x.1) * F n =
        ∑ p ∈ S.filter (fun p => p.1 * p.2 = n), a p.1 * F (p.1 * p.2) := by
      intro n hn
      have hn1 := (mem_Ico.mp hn).1; have hn2 := (mem_Ico.mp hn).2
      rw [Finset.sum_mul]
      have hsub : S.filter (fun p => p.1 * p.2 = n) ⊆ Nat.divisorsAntidiagonal n := fun p hp => by
        simp only [S, mem_filter, mem_product, mem_Icc] at hp
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨hp.2, by omega⟩
      symm
      refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
      · intro p hp
        rw [mem_sdiff] at hp
        have hda := Nat.mem_divisorsAntidiagonal.mp hp.1
        have hp1_pos : 1 ≤ p.1 := Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul] at hda; omega)
        have hp2_pos : 1 ≤ p.2 := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hda; omega)
        have hp2_le : p.2 ≤ N := by nlinarith
        have hgt : D < p.1 := by
          by_contra hle; push Not at hle
          exact hp.2 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hp1_pos, hle⟩,
            mem_Icc.mpr ⟨hp2_pos, hp2_le⟩⟩, by omega⟩, hda.1⟩)
        rw [ha_supp p.1 hgt, zero_mul]
      · intro p hp; rw [mem_filter] at hp; rw [hp.2]
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to (s := S) (t := Ico 1 (N + 1)) (g := fun p => p.1 * p.2)
      (fun p hp => by
        simp only [S, mem_filter, mem_product, mem_Icc] at hp
        exact mem_Ico.mpr ⟨by nlinarith [hp.1.1.1, hp.1.2.1], by omega⟩)
      (fun p => a p.1 * F (p.1 * p.2))
  have hrhs : ∑ d ∈ Icc 1 D, ∑ k ∈ Icc 1 (N / d), a d * F (d * k) = ∑ p ∈ S, a p.1 * F (p.1 * p.2) := by
    have h1 : ∀ d ∈ Icc 1 D, ∑ k ∈ Icc 1 (N / d), a d * F (d * k) =
        ∑ p ∈ S.filter (fun p => p.1 = d), a p.1 * F (p.1 * p.2) := by
      intro d hd
      have hd1 := (mem_Icc.mp hd).1; have hd2 := (mem_Icc.mp hd).2
      refine Finset.sum_bij (fun k _ => (d, k)) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_Icc] at hk
        have hdk : d * k ≤ N := le_trans (Nat.mul_le_mul_left d hk.2) (Nat.mul_div_le N d)
        have hkN : k ≤ N := le_trans (Nat.le_mul_of_pos_left k hd1) hdk
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hd1, hd2⟩,
          mem_Icc.mpr ⟨hk.1, hkN⟩⟩, hdk⟩, rfl⟩
      · intro k₁ _ k₂ _ heq; exact congrArg Prod.snd heq
      · intro p hp; simp only [S, mem_filter, mem_product, mem_Icc] at hp
        refine ⟨p.2, mem_Icc.mpr ⟨hp.1.1.2.1, (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm, ← hp.2]; exact hp.1.2)⟩,
          Prod.ext hp.2.symm rfl⟩
      · intro k _; rfl
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to (s := S) (t := Icc 1 D) (g := Prod.fst)
      (fun p hp => by simp only [S, mem_filter, mem_product] at hp; exact hp.1.1)
      (fun p => a p.1 * F (p.1 * p.2))
  rw [hlhs, hrhs]


/-- Telescoping sum over `Ico a b`: `∑ j ∈ Ico a b, (f (j + 1) - f j) = f b - f a`. -/
lemma sum_Ico_sub_eq_sub_real (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Ico a b, (f (j + 1) - f j) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]; ring

/-- `type1Exp M_max δ₁ δ₂ Δ₀ ≤ 1 / 4` under `IsMRBalanced`. -/
lemma type1Exp_le_quarter {m_seq : ℕ → ℕ} {γ : ℝ} {M_max : ℕ} {δ₁ δ₂ Δ₀ : ℝ} {J₀ : ℕ}
    (hb : IsMRBalanced m_seq γ M_max δ₁ δ₂ Δ₀ J₀) :
    type1Exp M_max δ₁ δ₂ Δ₀ ≤ 1 / 4 := by
  dsimp [type1Exp]
  have hE : (1 : ℝ) ≤ (mrEmax M_max : ℝ) := by exact_mod_cast mrEmax_pos hb.hM_max
  have hM2r : (2 : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hb.hM_max
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (M_max : ℝ) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hM2r)
  rw [div_le_iff₀ (by positivity)]
  have h12 : δ₁ * δ₂ ≤ 1 := by
    have := mul_le_mul hb.hδ₁_le hb.hδ₂_le hb.hδ₂_pos.le (by norm_num); linarith
  have hΔ2 : Δ₀ ^ 2 ≤ 1 := by nlinarith [hb.hΔ₀_pos, hb.hΔ₀_le]
  have h123 : δ₁ * δ₂ * Δ₀ ^ 2 ≤ 1 := by
    have := mul_le_mul h12 hΔ2 (sq_nonneg _) (by norm_num); linarith
  have hM15 : (1 : ℝ) ≤ (M_max : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have hden : (20 : ℝ) ≤ 40 * (mrEmax M_max : ℝ) * (M_max : ℝ) ^ 15 * Real.log (M_max : ℝ) := by
    have h1 : (1 / 2 : ℝ) ≤ (mrEmax M_max : ℝ) * Real.log (M_max : ℝ) := by
      have := mul_le_mul hE hlog2 (by norm_num) (by positivity); linarith
    have h2 : (1 / 2 : ℝ) ≤ (mrEmax M_max : ℝ) * (M_max : ℝ) ^ 15 * Real.log (M_max : ℝ) := by
      have := mul_le_mul_of_nonneg_left hM15 (by positivity : 0 ≤ (mrEmax M_max : ℝ) * Real.log (M_max : ℝ))
      linarith
    linarith
  linarith

/-- Discrete Abel summation for `log n`: if every prefix `∑_{1 ≤ n ≤ t} g(n)` (`1 ≤ t ≤ M`) has
norm `≤ B`, then `‖∑_{1 ≤ n ≤ M} (log n) * g(n)‖ ≤ 2 * (Real.log M + 1) * B`. -/
lemma abel_sum_log_le {M : ℕ} (hM : 1 ≤ M) {B : ℝ} (hB : 0 ≤ B) (g : ℕ → ℂ)
    (hpref : ∀ t ∈ Icc 1 M, ‖∑ n ∈ Ico 1 (t + 1), g n‖ ≤ B) :
    ‖∑ n ∈ Ico 1 (M + 1), (Real.log (n : ℝ) : ℂ) * g n‖ ≤ 2 * (Real.log (M : ℝ) + 1) * B := by
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have htele : ∀ n ∈ Ico 1 (M + 1),
      (Real.log (n : ℝ) : ℂ) = (Real.log (M : ℝ) : ℂ) -
        ∑ j ∈ Ico n M, ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) := by
    intro n hn
    have hn2 := (mem_Ico.mp hn).2
    have hsum : ∑ j ∈ Ico n M, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) =
        Real.log (M : ℝ) - Real.log (n : ℝ) := by
      exact sum_Ico_sub_eq_sub_real (fun k => Real.log (k : ℝ)) (by omega : n ≤ M)
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_sub]; ring
  have hrew : ∑ n ∈ Ico 1 (M + 1), (Real.log (n : ℝ) : ℂ) * g n =
      (Real.log (M : ℝ) : ℂ) * (∑ n ∈ Ico 1 (M + 1), g n) -
      ∑ j ∈ Ico 1 M, ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) *
        (∑ n ∈ Ico 1 (j + 1), g n) := by
    have h1 : ∑ n ∈ Ico 1 (M + 1), (Real.log (n : ℝ) : ℂ) * g n =
        ∑ n ∈ Ico 1 (M + 1), ((Real.log (M : ℝ) : ℂ) * g n -
          ∑ j ∈ Ico n M, ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) * g n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [htele n hn, sub_mul, Finset.sum_mul]
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    have hswap : ∑ n ∈ Ico 1 (M + 1), ∑ j ∈ Ico n M,
          ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) * g n =
        ∑ j ∈ Ico 1 M, ∑ n ∈ Ico 1 (j + 1),
          ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) * g n := by
      have hL : ∀ n ∈ Ico 1 (M + 1), ∑ j ∈ Ico n M,
            ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) * g n =
          ∑ j ∈ Ico 1 M, if n ≤ j then
            ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) * g n else 0 := fun n hn => by
        rw [← Finset.sum_filter]
        congr 1; ext j; simp only [mem_filter, mem_Ico]; have := (mem_Ico.mp hn).1; omega
      have hR : ∀ j ∈ Ico 1 M, ∑ n ∈ Ico 1 (j + 1),
            ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) * g n =
          ∑ n ∈ Ico 1 (M + 1), if n ≤ j then
            ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) * g n else 0 := fun j hj => by
        rw [← Finset.sum_filter]
        congr 1; ext n; simp only [mem_filter, mem_Ico]; have := (mem_Ico.mp hj).2; omega
      rw [Finset.sum_congr rfl hL, Finset.sum_comm, ← Finset.sum_congr rfl hR]
    rw [hswap]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
  rw [hrew]
  have h1 : ‖(Real.log (M : ℝ) : ℂ) * (∑ n ∈ Ico 1 (M + 1), g n)‖ ≤ Real.log (M : ℝ) * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogM_nn]
    exact mul_le_mul_of_nonneg_left (hpref M (mem_Icc.mpr ⟨hM, le_rfl⟩)) hlogM_nn
  have h2 : ‖∑ j ∈ Ico 1 M, ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) *
        (∑ n ∈ Ico 1 (j + 1), g n)‖ ≤ Real.log (M : ℝ) * B := by
    calc _ ≤ ∑ j ∈ Ico 1 M, ‖((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) *
              (∑ n ∈ Ico 1 (j + 1), g n)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Ico 1 M, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) * B := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 := (mem_Ico.mp hj).1; have hj2 := (mem_Ico.mp hj).2
          have hdiff_nn : 0 ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) := by
            have := Real.log_le_log (show (0 : ℝ) < (j : ℝ) by exact_mod_cast hj1) (show (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : j ≤ j + 1))
            linarith
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_left (hpref j (mem_Icc.mpr ⟨hj1, hj2.le⟩)) hdiff_nn
      _ = (∑ j ∈ Ico 1 M, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ))) * B := by rw [← Finset.sum_mul]
      _ = (Real.log (M : ℝ) - Real.log ((1 : ℕ) : ℝ)) * B := by
          rw [sum_Ico_sub_eq_sub_real (fun k => Real.log (k : ℝ)) hM]
      _ = Real.log (M : ℝ) * B := by simp
  have htri := norm_sub_le ((Real.log (M : ℝ) : ℂ) * (∑ n ∈ Ico 1 (M + 1), g n))
    (∑ j ∈ Ico 1 M, ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) * (∑ n ∈ Ico 1 (j + 1), g n))
  linarith

/-- Helper: applying `prop_mr_type1` to a divisor-antidiagonal sum `∑_{1 ≤ n ≤ N} (∑_{d ∣ n} a(d)) e(...)`
with `a` supported on `d ≤ D` and `‖a d‖ ≤ τ(d) + log (2 d)`. -/
lemma type1_antidiag_le {m_seq : ℕ → ℕ} {γ : ℝ} {M_max : ℕ} {δ₁ δ₂ Δ₀ : ℝ} {J₀ : ℕ}
    (hb : IsMRBalanced m_seq γ M_max δ₁ δ₂ Δ₀ J₀)
    {C_t1 : ℝ} (hC_t1_pos : 0 < C_t1)
    (h_t1 : ∀ (X : ℝ), 2 ≤ X → ∀ (α : ℝ) (D : ℕ), 1 ≤ D → (D : ℝ) ≤ X →
      ∀ (a : ℕ → ℂ), (∀ d ∈ Icc 1 D, ‖a d‖ ≤ ((Nat.divisors d).card : ℝ) + Real.log (2 * (d : ℝ))) →
        ‖∑ d ∈ Icc 1 D, a d * ∑ n ∈ Icc 1 (Nat.floor (X / (d : ℝ))),
          ePhase (γ * (mrSum0 m_seq (d * n) : ℝ) + α * ((d * n : ℕ) : ℝ))‖ ≤
        C_t1 * (D : ℝ) * X ^ (1 - type1Exp M_max δ₁ δ₂ Δ₀) * (Real.log X) ^ 3)
    {X : ℝ} (hX : 2 ≤ X) (α : ℝ) {N D : ℕ} (hN_le : (N : ℝ) ≤ X) (hD_ge1 : 1 ≤ D)
    (a : ℕ → ℂ) (ha_supp : ∀ d, D < d → a d = 0)
    (ha_bd : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ ((Nat.divisors d).card : ℝ) + Real.log (2 * (d : ℝ))) :
    ‖∑ n ∈ Ico 1 (N + 1), (∑ x ∈ Nat.divisorsAntidiagonal n, a x.1) *
        ePhase (γ * (mrSum0 m_seq n : ℝ) + α * (n : ℝ))‖ ≤
      (C_t1 + 4) * (D : ℝ) * X ^ (1 - type1Exp M_max δ₁ δ₂ Δ₀) * (Real.log X + 1) ^ 3 := by
  set c₀ := type1Exp M_max δ₁ δ₂ Δ₀
  have hc₀_pos : 0 < c₀ := type1Exp_pos hb.hM_max hb.hδ₁_pos hb.hδ₂_pos hb.hΔ₀_pos
  have hc₀_le_4 : c₀ ≤ 1 / 4 := type1Exp_le_quarter hb
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  by_cases hN2 : 2 ≤ N
  · set D' := min D N
    have hD'_ge1 : 1 ≤ D' := le_min hD_ge1 (by omega)
    have hD'_le_N : (D' : ℝ) ≤ (N : ℝ) := by exact_mod_cast min_le_right D N
    have hD'_le_D : (D' : ℝ) ≤ (D : ℝ) := by exact_mod_cast min_le_left D N
    have hrew := sum_divisorsAntidiagonal_swap (N := N) (D := D) a
      (fun n => ePhase (γ * (mrSum0 m_seq n : ℝ) + α * (n : ℝ))) ha_supp
    rw [hrew]
    have hrestrict : ∑ d ∈ Icc 1 D, a d * ∑ k ∈ Icc 1 (Nat.floor ((N : ℝ) / (d : ℝ))),
          ePhase (γ * (mrSum0 m_seq (d * k) : ℝ) + α * ((d * k : ℕ) : ℝ)) =
        ∑ d ∈ Icc 1 D', a d * ∑ k ∈ Icc 1 (Nat.floor ((N : ℝ) / (d : ℝ))),
          ePhase (γ * (mrSum0 m_seq (d * k) : ℝ) + α * ((d * k : ℕ) : ℝ)) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (fun d hd => mem_Icc.mpr ⟨(mem_Icc.mp hd).1, le_trans (mem_Icc.mp hd).2 (min_le_left _ _)⟩) ?_ (fun _ _ => rfl)
      intro d hd; rw [mem_sdiff] at hd
      have hd1 := (mem_Icc.mp hd.1).1; have hd2 := (mem_Icc.mp hd.1).2
      have hd_gt : N < d := by
        by_contra hle; push Not at hle
        exact hd.2 (mem_Icc.mpr ⟨hd1, le_min hd2 hle⟩)
      have hfl0 : Nat.floor ((N : ℝ) / (d : ℝ)) = 0 := by
        rw [Nat.floor_div_eq_div (K := ℝ) N d]; exact Nat.div_eq_of_lt hd_gt
      rw [hfl0]; simp
    rw [hrestrict]
    have hbd := h_t1 (N : ℝ) (by exact_mod_cast hN2) α D' hD'_ge1 hD'_le_N a
      (fun d hd => ha_bd d (mem_Icc.mpr ⟨(mem_Icc.mp hd).1, le_trans (mem_Icc.mp hd).2 (min_le_left _ _)⟩))
    have hN_pow : ((N : ℝ) ^ (1 - c₀)) ≤ X ^ (1 - c₀) := Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le (by linarith)
    have hlog_pow : (Real.log (N : ℝ)) ^ 3 ≤ (Real.log X + 1) ^ 3 :=
      pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
        (le_trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hN_le) (by linarith)) 3
    calc _ ≤ C_t1 * (D' : ℝ) * (N : ℝ) ^ (1 - c₀) * (Real.log (N : ℝ)) ^ 3 := hbd
      _ ≤ C_t1 * (D : ℝ) * X ^ (1 - c₀) * (Real.log X + 1) ^ 3 := by
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hD'_le_D hC_t1_pos.le) hN_pow (by positivity) (by positivity)
          exact mul_le_mul h1 hlog_pow (by positivity) (by positivity)
      _ ≤ (C_t1 + 4) * (D : ℝ) * X ^ (1 - c₀) * (Real.log X + 1) ^ 3 := by
          have hnn : 0 ≤ (D : ℝ) * X ^ (1 - c₀) * (Real.log X + 1) ^ 3 := by positivity
          have hmul := mul_le_mul_of_nonneg_right (show C_t1 ≤ C_t1 + 4 by linarith) hnn
          linarith
  · push Not at hN2
    have htriv : ‖∑ n ∈ Ico 1 (N + 1), (∑ x ∈ Nat.divisorsAntidiagonal n, a x.1) *
          ePhase (γ * (mrSum0 m_seq n : ℝ) + α * (n : ℝ))‖ ≤ 4 := by
      interval_cases N
      · simp
      · simp only [show Ico 1 2 = {1} by rfl, Finset.sum_singleton, Nat.divisorsAntidiagonal_one,
          norm_mul, ePhase_norm, mul_one]
        have h1 := ha_bd 1 (mem_Icc.mpr ⟨le_rfl, hD_ge1⟩)
        have hlog2 : Real.log (2 * ((1 : ℕ) : ℝ)) ≤ 1 := by simp; linarith [Real.log_two_lt_d9]
        have htau1 : ((Nat.divisors 1).card : ℝ) = 1 := by simp
        linarith
    have h1_D : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge1
    have h1_X : (1 : ℝ) ≤ X ^ (1 - c₀) := Real.one_le_rpow (by linarith) (by linarith)
    have h1_log : (1 : ℝ) ≤ (Real.log X + 1) ^ 3 := one_le_pow₀ (by linarith)
    have hprod : (1 : ℝ) ≤ (D : ℝ) * X ^ (1 - c₀) * (Real.log X + 1) ^ 3 := by
      have h12 : (1 : ℝ) ≤ (D : ℝ) * X ^ (1 - c₀) := by nlinarith
      nlinarith
    have h4 : (4 : ℝ) ≤ (C_t1 + 4) * ((D : ℝ) * X ^ (1 - c₀) * (Real.log X + 1) ^ 3) := by nlinarith
    linarith

set_option maxHeartbeats 1200000 in
/-- **Theorem `thm:mr_mobius_pnt` (D14 / P17, Section `sec:mr_powersaving`)**:
Power-saving linear-phase Möbius and von Mangoldt bounds for balanced mixed-radix systems,
proved 100% unconditionally via Vaughan's identities (`moebius_vaughan_decomp`,
`vonMangoldt_vaughan_decomp`), `prop_mr_type1`, and `type2_hyperbolic_bound`.
The exponent `δ = mrMobiusExp M_max δ₁ δ₂ Δ₀ > 0` is explicit and depends only on
`M_max, δ₁, δ₂, Δ₀`. -/
theorem thm_mr_mobius_pnt {m_seq : ℕ → ℕ} {γ : ℝ} {M_max : ℕ} {δ₁ δ₂ Δ₀ : ℝ} {J₀ : ℕ}
    (hb : IsMRBalanced m_seq γ M_max δ₁ δ₂ Δ₀ J₀) :
    let δ := mrMobiusExp M_max δ₁ δ₂ Δ₀
    0 < δ ∧
    ∃ C > 0, ∀ (X : ℝ), 2 ≤ X → ∀ (α : ℝ),
      ‖∑ n ∈ range (Nat.ceil X), (ArithmeticFunction.moebius n : ℂ) *
          ePhase (γ * (mrSum0 m_seq n : ℝ) + α * (n : ℝ))‖ ≤ C * X ^ (1 - δ) ∧
      ‖∑ n ∈ range (Nat.ceil X), (ArithmeticFunction.vonMangoldt n : ℂ) *
          ePhase (γ * (mrSum0 m_seq n : ℝ) + α * (n : ℝ))‖ ≤ C * X ^ (1 - δ) := by
  intro δ
  set c₀ := type1Exp M_max δ₁ δ₂ Δ₀
  set η₀ := mrMobiusEta M_max δ₁ δ₂ Δ₀
  set c_II := type2Exp M_max δ₁ δ₂ Δ₀ η₀
  have hc₀_pos : 0 < c₀ := type1Exp_pos hb.hM_max hb.hδ₁_pos hb.hδ₂_pos hb.hΔ₀_pos
  have hη₀_pos : 0 < η₀ := mrMobiusEta_pos hb.hM_max hb.hδ₁_pos hb.hδ₂_pos hb.hΔ₀_pos
  have hη₀_le_c0 : η₀ ≤ c₀ / 4 := min_le_left _ _
  have hη₀_le_8 : η₀ ≤ 1 / 8 := min_le_right _ _
  have hη₀_le_4 : η₀ ≤ 1 / 4 := by linarith
  have hc_II_pos : 0 < c_II := type2Exp_pos hb.hM_max hb.hδ₁_pos hb.hδ₂_pos hb.hΔ₀_pos hη₀_pos
  have hδ_pos : 0 < δ := mrMobiusExp_pos hb.hM_max hb.hδ₁_pos hb.hδ₂_pos hb.hΔ₀_pos
  have hδ_le_c0 : δ ≤ c₀ / 4 := min_le_left _ _
  have hδ_le_cII : δ ≤ c_II / 8 := min_le_right _ _
  have hc₀_le_4 : c₀ ≤ 1 / 4 := type1Exp_le_quarter hb
  refine ⟨hδ_pos, ?_⟩
  obtain ⟨_, C_t1, hC_t1_pos, h_t1⟩ := prop_mr_type1 hb
  obtain ⟨C_t2, hC_t2_pos, h_t2⟩ := type2_hyperbolic_bound hb hη₀_pos hη₀_le_4
  obtain ⟨C_log, hC_log_pos, hC_log⟩ := rpow_log_absorb (ε := c₀ / 4) (k := 5) (by positivity) (by norm_num)
  set C_final : ℝ := 300 * (C_t1 + C_t2 + 10) * (C_log + 1)
  refine ⟨C_final, by positivity, ?_⟩
  intro X hX α
  set N_top := Nat.ceil X
  set U := Nat.floor (X ^ η₀)
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hU_ge1 : 1 ≤ U := Nat.le_floor (by simpa using Real.one_le_rpow (by linarith : (1 : ℝ) ≤ X) hη₀_pos.le)
  have hU_le_r : (U : ℝ) ≤ X ^ η₀ := Nat.floor_le (by positivity)
  have hU_le_X : (U : ℝ) ≤ X := le_trans hU_le_r (by
    calc X ^ η₀ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = X := Real.rpow_one X)
  have hU2_le_r : ((U ^ 2 : ℕ) : ℝ) ≤ X ^ (c₀ / 2) := by
    have h1 : ((U ^ 2 : ℕ) : ℝ) ≤ (X ^ η₀) ^ 2 := by push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg U) hU_le_r 2
    have h2 : (X ^ η₀) ^ 2 = X ^ (2 * η₀) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; push_cast; ring_nf
    exact le_trans (h2 ▸ h1) (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hN_top_ge2 : 2 ≤ N_top := by exact_mod_cast le_trans hX (Nat.le_ceil X)
  have hN_sub_le_X : ((N_top - 1 : ℕ) : ℝ) ≤ X := (Nat.lt_ceil.mp (by omega : N_top - 1 < N_top)).le
  have hlog5 : (Real.log X + 1) ^ 5 ≤ 32 * (C_log + 1) * X ^ (c₀ / 4) := by
    by_cases hl : 1 ≤ Real.log X
    · have h2 : (Real.log X + 1) ^ 5 ≤ (2 * Real.log X) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
      rw [mul_pow] at h2
      have h3 : (Real.log X) ^ 5 ≤ C_log * X ^ (c₀ / 4) := by
        rw [show (Real.log X) ^ 5 = (Real.log X) ^ (5 : ℝ) by norm_cast]; exact hC_log X hX
      have h4 : (2 : ℝ) ^ 5 = 32 := by norm_num
      rw [h4] at h2
      have hnn : 0 ≤ X ^ (c₀ / 4) := by positivity
      have h5 : 32 * (C_log * X ^ (c₀ / 4)) ≤ 32 * (C_log + 1) * X ^ (c₀ / 4) := by
        have := mul_le_mul_of_nonneg_right (show 32 * C_log ≤ 32 * (C_log + 1) by linarith) hnn
        linarith
      linarith
    · push Not at hl
      have h2 : (Real.log X + 1) ^ 5 ≤ (2 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
      have h1X : (1 : ℝ) ≤ X ^ (c₀ / 4) := Real.one_le_rpow (by linarith) (by positivity)
      have h1C : (1 : ℝ) ≤ C_log + 1 := by linarith
      have hprod : (1 : ℝ) ≤ (C_log + 1) * X ^ (c₀ / 4) := by nlinarith
      norm_num at h2; linarith
  have hlog4_le : (Real.log X + 1) ^ 4 ≤ (Real.log X + 1) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hlog3_le : (Real.log X + 1) ^ 3 ≤ (Real.log X + 1) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hX_t1_comb : X ^ (c₀ / 2) * X ^ (1 - c₀) * X ^ (c₀ / 4) ≤ X ^ (1 - δ) := by
    rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hX_t2_comb : X ^ (1 - c_II / 8) ≤ X ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hU_log4_small : (U : ℝ) * (Real.log X + 1) ^ 4 ≤ 32 * (C_log + 1) * X ^ (1 - δ) := by
    have hX_u : X ^ η₀ * X ^ (c₀ / 4) ≤ X ^ (1 - δ) := by
      rw [← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc (U : ℝ) * (Real.log X + 1) ^ 4
        ≤ X ^ η₀ * (32 * (C_log + 1) * X ^ (c₀ / 4)) := mul_le_mul hU_le_r (le_trans hlog4_le hlog5) (by positivity) (by positivity)
      _ = 32 * (C_log + 1) * (X ^ η₀ * X ^ (c₀ / 4)) := by ring
      _ ≤ 32 * (C_log + 1) * X ^ (1 - δ) := mul_le_mul_of_nonneg_left hX_u (by positivity)
  have h1_le_logX1 : (1 : ℝ) ≤ Real.log X + 1 := by linarith
  have hU_small : (U : ℝ) ≤ 32 * (C_log + 1) * X ^ (1 - δ) := by
    have h4 : (1 : ℝ) ≤ (Real.log X + 1) ^ 4 := one_le_pow₀ h1_le_logX1
    have hmul := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg U)
    linarith
  let Φ (n : ℕ) : ℂ := ePhase (γ * (mrSum0 m_seq n : ℝ) + α * (n : ℝ))
  have hrange_eq : ∀ f : ℕ → ℂ, f 0 = 0 →
      ∑ n ∈ range N_top, f n * Φ n = ∑ n ∈ Ico 1 N_top, f n * Φ n := fun f hf0 => by
    have h1 : range N_top = insert 0 (Ico 1 N_top) := by
      ext n; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [h1, Finset.sum_insert (by simp), hf0, zero_mul, zero_add]
  have hT1_U2 : ∀ a : ℕ → ℂ, (∀ d, U ^ 2 < d → a d = 0) →
      (∀ d ∈ Icc 1 (U ^ 2), ‖a d‖ ≤ ((Nat.divisors d).card : ℝ) + Real.log (2 * (d : ℝ))) →
      ‖∑ n ∈ Ico 1 N_top, (∑ x ∈ Nat.divisorsAntidiagonal n, a x.1) * Φ n‖ ≤
        32 * (C_t1 + 4) * (C_log + 1) * X ^ (1 - δ) := by
    intro a ha_supp ha_bd
    have hN_eq : N_top = (N_top - 1) + 1 := by omega
    rw [hN_eq]
    have hbd := type1_antidiag_le hb hC_t1_pos h_t1 hX α hN_sub_le_X (by nlinarith : 1 ≤ U ^ 2) a ha_supp ha_bd
    calc _ ≤ (C_t1 + 4) * ((U ^ 2 : ℕ) : ℝ) * X ^ (1 - c₀) * (Real.log X + 1) ^ 3 := hbd
      _ ≤ (C_t1 + 4) * X ^ (c₀ / 2) * X ^ (1 - c₀) * (32 * (C_log + 1) * X ^ (c₀ / 4)) := by
          have h1 := mul_le_mul_of_nonneg_left hU2_le_r (by positivity : 0 ≤ C_t1 + 4)
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ X ^ (1 - c₀))
          exact mul_le_mul h2 (le_trans hlog3_le hlog5) (by positivity) (by positivity)
      _ = 32 * (C_t1 + 4) * (C_log + 1) * (X ^ (c₀ / 2) * X ^ (1 - c₀) * X ^ (c₀ / 4)) := by ring
      _ ≤ 32 * (C_t1 + 4) * (C_log + 1) * X ^ (1 - δ) := mul_le_mul_of_nonneg_left hX_t1_comb (by positivity)
  set M_cut := min (U + 1) N_top
  have hM_le1 : 1 ≤ M_cut := le_min (by omega) (by omega)
  have hM_le2 : M_cut ≤ N_top := min_le_right _ _
  have hM_sub_U : Ico 1 M_cut ⊆ Icc 1 U := fun n hn =>
    mem_Icc.mpr ⟨(mem_Ico.mp hn).1, by have := (mem_Ico.mp hn).2; dsimp [M_cut] at *; omega⟩
  have hlogU_le : 1 + Real.log (U : ℝ) ≤ Real.log X + 1 := by
    linarith [Real.log_le_log (by exact_mod_cast hU_ge1) hU_le_X]
  constructor
  · -- PART 1: Möbius bound
    rw [hrange_eq (fun n => (ArithmeticFunction.moebius n : ℂ)) (by simp)]
    have hsplit : ∑ n ∈ Ico 1 N_top, (ArithmeticFunction.moebius n : ℂ) * Φ n =
        (∑ n ∈ Ico 1 M_cut, (ArithmeticFunction.moebius n : ℂ) * Φ n) +
        (∑ n ∈ Ico M_cut N_top, (ArithmeticFunction.moebius n : ℂ) * Φ n) :=
      (Finset.sum_Ico_consecutive _ hM_le1 hM_le2).symm
    rw [hsplit]
    have hsmall_mu : ‖∑ n ∈ Ico 1 M_cut, (ArithmeticFunction.moebius n : ℂ) * Φ n‖ ≤ (U : ℝ) := by
      calc _ ≤ ∑ n ∈ Ico 1 M_cut, ‖(ArithmeticFunction.moebius n : ℂ) * Φ n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Ico 1 M_cut, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
            rw [norm_mul, ePhase_norm, mul_one]; exact moebius_norm_le_one n
        _ = ((M_cut - 1 : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
        _ ≤ (U : ℝ) := by exact_mod_cast (by dsimp [M_cut]; omega : M_cut - 1 ≤ U)
    have htail_eq : ∑ n ∈ Ico M_cut N_top, (ArithmeticFunction.moebius n : ℂ) * Φ n =
        -(∑ n ∈ Ico 1 N_top, (∑ x ∈ Nat.divisorsAntidiagonal n, (muTrunc U * muTrunc U) x.1) * Φ n) +
        (∑ n ∈ Ico 1 M_cut, (∑ x ∈ Nat.divisorsAntidiagonal n, (muTrunc U * muTrunc U) x.1) * Φ n) -
        (∑ n ∈ Ico 1 N_top,
          (∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
            vaughanS U x.1 * (ArithmeticFunction.moebius x.2 : ℂ)) * Φ n) := by
      have h1 : ∑ n ∈ Ico M_cut N_top, (ArithmeticFunction.moebius n : ℂ) * Φ n =
          -(∑ n ∈ Ico M_cut N_top, (∑ x ∈ Nat.divisorsAntidiagonal n, (muTrunc U * muTrunc U) x.1) * Φ n) -
          (∑ n ∈ Ico M_cut N_top,
            (∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
              vaughanS U x.1 * (ArithmeticFunction.moebius x.2 : ℂ)) * Φ n) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnU : U < n := by have := (mem_Ico.mp hn).1; have := (mem_Ico.mp hn).2; dsimp [M_cut] at *; omega
        rw [moebius_vaughan_decomp hU_ge1 hnU]; ring
      have hconsec1 : ∑ n ∈ Ico 1 N_top, (∑ x ∈ Nat.divisorsAntidiagonal n, (muTrunc U * muTrunc U) x.1) * Φ n =
          (∑ n ∈ Ico 1 M_cut, (∑ x ∈ Nat.divisorsAntidiagonal n, (muTrunc U * muTrunc U) x.1) * Φ n) +
          (∑ n ∈ Ico M_cut N_top, (∑ x ∈ Nat.divisorsAntidiagonal n, (muTrunc U * muTrunc U) x.1) * Φ n) :=
        (Finset.sum_Ico_consecutive _ hM_le1 hM_le2).symm
      have hT2_small : ∑ n ∈ Ico 1 M_cut,
          (∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
            vaughanS U x.1 * (ArithmeticFunction.moebius x.2 : ℂ)) * Φ n = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hflt_empty : (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro x hx; rw [Nat.mem_divisorsAntidiagonal] at hx
          have hnM := (mem_Ico.mp hn).2; have : n ≤ U := by dsimp [M_cut] at hnM; omega
          rintro ⟨h1, h2⟩; nlinarith
        rw [hflt_empty, Finset.sum_empty, zero_mul]
      have hconsec2 : ∑ n ∈ Ico 1 N_top,
          (∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
            vaughanS U x.1 * (ArithmeticFunction.moebius x.2 : ℂ)) * Φ n =
          ∑ n ∈ Ico M_cut N_top,
            (∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
              vaughanS U x.1 * (ArithmeticFunction.moebius x.2 : ℂ)) * Φ n := by
        rw [← Finset.sum_Ico_consecutive _ hM_le1 hM_le2, hT2_small, zero_add]
      rw [h1, hconsec2]; linear_combination hconsec1
    have hT1_bd : ‖∑ n ∈ Ico 1 N_top, (∑ x ∈ Nat.divisorsAntidiagonal n, (muTrunc U * muTrunc U) x.1) * Φ n‖ ≤
        32 * (C_t1 + 4) * (C_log + 1) * X ^ (1 - δ) :=
      hT1_U2 (fun d => (muTrunc U * muTrunc U) d) (fun d hd => muTrunc_sq_support hd) (fun d hd => by
        have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ)) := Real.log_nonneg (by have : (1 : ℝ) ≤ (d : ℝ) := (by exact_mod_cast (mem_Icc.mp hd).1); linarith)
        linarith [muTrunc_sq_norm_le U d])
    have hT1_small : ‖∑ n ∈ Ico 1 M_cut, (∑ x ∈ Nat.divisorsAntidiagonal n, (muTrunc U * muTrunc U) x.1) * Φ n‖ ≤
        (U : ℝ) * (Real.log X + 1) ^ 4 := by
      calc _ ≤ ∑ n ∈ Ico 1 M_cut, ((Nat.divisors n).card : ℝ) ^ 2 := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
            rw [norm_mul, ePhase_norm, mul_one]
            calc ‖∑ x ∈ Nat.divisorsAntidiagonal n, (muTrunc U * muTrunc U) x.1‖
                ≤ ∑ x ∈ Nat.divisorsAntidiagonal n, ((Nat.divisors n).card : ℝ) := by
                  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x hx => ?_)
                  have hle : (Nat.divisors x.1).card ≤ (Nat.divisors n).card := by
                    have hda := Nat.mem_divisorsAntidiagonal.mp hx
                    exact Finset.card_le_card fun d hd => by
                      rw [Nat.mem_divisors] at hd ⊢; exact ⟨dvd_trans hd.1 ⟨x.2, hda.1.symm⟩, hda.2⟩
                  exact le_trans (muTrunc_sq_norm_le U x.1) (by exact_mod_cast hle)
              _ = ((Nat.divisors n).card : ℝ) ^ 2 := by
                  rw [Finset.sum_const, nsmul_eq_mul, card_divisorsAntidiagonal_eq, sq]
        _ ≤ ∑ n ∈ Icc 1 U, ((Nat.divisors n).card : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hM_sub_U fun _ _ _ => sq_nonneg _
        _ ≤ (U : ℝ) * (1 + Real.log (U : ℝ)) ^ 4 := by simpa using sum_divisors_pow_le hU_ge1 2
        _ ≤ (U : ℝ) * (Real.log X + 1) ^ 4 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by have : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast hU_ge1); linarith) hlogU_le 4)
            (Nat.cast_nonneg U)
    have hT2_bd : ‖∑ n ∈ Ico 1 N_top,
        (∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
          vaughanS U x.1 * (ArithmeticFunction.moebius x.2 : ℂ)) * Φ n‖ ≤ C_t2 * X ^ (1 - δ) := by
      have h1 := h_t2 X hX α (fun m => vaughanS U m) (fun k => (ArithmeticFunction.moebius k : ℂ))
        (fun m _ _ => vaughanS_norm_le U m) (fun k _ _ => le_trans (moebius_norm_le_one k) (by linarith))
      exact le_trans h1 (mul_le_mul_of_nonneg_left hX_t2_comb hC_t2_pos.le)
    rw [htail_eq]
    have htri1 := norm_add_le (∑ n ∈ Ico 1 M_cut, (ArithmeticFunction.moebius n : ℂ) * Φ n)
      (-(∑ n ∈ Ico 1 N_top, (∑ x ∈ Nat.divisorsAntidiagonal n, (muTrunc U * muTrunc U) x.1) * Φ n) +
        (∑ n ∈ Ico 1 M_cut, (∑ x ∈ Nat.divisorsAntidiagonal n, (muTrunc U * muTrunc U) x.1) * Φ n) -
        (∑ n ∈ Ico 1 N_top,
          (∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
            vaughanS U x.1 * (ArithmeticFunction.moebius x.2 : ℂ)) * Φ n))
    have htri2 := norm_sub_le (-(∑ n ∈ Ico 1 N_top, (∑ x ∈ Nat.divisorsAntidiagonal n, (muTrunc U * muTrunc U) x.1) * Φ n) +
        (∑ n ∈ Ico 1 M_cut, (∑ x ∈ Nat.divisorsAntidiagonal n, (muTrunc U * muTrunc U) x.1) * Φ n))
        (∑ n ∈ Ico 1 N_top,
          (∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
            vaughanS U x.1 * (ArithmeticFunction.moebius x.2 : ℂ)) * Φ n)
    have htri3 := norm_add_le (-(∑ n ∈ Ico 1 N_top, (∑ x ∈ Nat.divisorsAntidiagonal n, (muTrunc U * muTrunc U) x.1) * Φ n))
        (∑ n ∈ Ico 1 M_cut, (∑ x ∈ Nat.divisorsAntidiagonal n, (muTrunc U * muTrunc U) x.1) * Φ n)
    rw [norm_neg] at htri3
    have hC_ge : 32 * (C_t1 + 4) * (C_log + 1) + 64 * (C_log + 1) + C_t2 ≤ C_final := by
      dsimp [C_final]; nlinarith
    have hmul_fin := mul_le_mul_of_nonneg_right hC_ge (by positivity : 0 ≤ X ^ (1 - δ))
    linarith
  · -- PART 2: von Mangoldt bound
    rw [hrange_eq (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (by simp)]
    have hsplit : ∑ n ∈ Ico 1 N_top, (ArithmeticFunction.vonMangoldt n : ℂ) * Φ n =
        (∑ n ∈ Ico 1 M_cut, (ArithmeticFunction.vonMangoldt n : ℂ) * Φ n) +
        (∑ n ∈ Ico M_cut N_top, (ArithmeticFunction.vonMangoldt n : ℂ) * Φ n) :=
      (Finset.sum_Ico_consecutive _ hM_le1 hM_le2).symm
    rw [hsplit]
    have hsmall_lam : ‖∑ n ∈ Ico 1 M_cut, (ArithmeticFunction.vonMangoldt n : ℂ) * Φ n‖ ≤
        (U : ℝ) * (Real.log X + 1) ^ 4 := by
      calc _ ≤ ∑ n ∈ Ico 1 M_cut, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * Φ n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Ico 1 M_cut, (Real.log X + 1) := Finset.sum_le_sum fun n hn => by
            rw [norm_mul, ePhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hn_X : (n : ℝ) ≤ X := (Nat.lt_ceil.mp (lt_of_lt_of_le (mem_Ico.mp hn).2 hM_le2)).le
            exact le_trans ArithmeticFunction.vonMangoldt_le_log (by linarith [Real.log_le_log (by exact_mod_cast (mem_Ico.mp hn).1) hn_X])
        _ = ((M_cut - 1 : ℕ) : ℝ) * (Real.log X + 1) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
        _ ≤ (U : ℝ) * (Real.log X + 1) ^ 4 := by
            have h1 : ((M_cut - 1 : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast (by dsimp [M_cut]; omega : M_cut - 1 ≤ U)
            have h2 : Real.log X + 1 ≤ (Real.log X + 1) ^ 4 := le_self_pow₀ h1_le_logX1 (by norm_num)
            exact mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg U)
    -- Decompose ∑_{n ∈ Ico M_cut N_top} Λ(n) Φ(n) = S_log - S_dlog - S_T1 - S_T2 (plus small n < M_cut corrections)
    set S_log_all := ∑ n ∈ Ico 1 N_top, (Real.log (n : ℝ) : ℂ) * ((∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1) * Φ n)
    set S_log_sm := ∑ n ∈ Ico 1 M_cut, (Real.log (n : ℝ) : ℂ) * ((∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1) * Φ n)
    set S_dlog_all := ∑ n ∈ Ico 1 N_top, (∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1 * (Real.log (x.1 : ℝ) : ℂ)) * Φ n
    set S_dlog_sm := ∑ n ∈ Ico 1 M_cut, (∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1 * (Real.log (x.1 : ℝ) : ℂ)) * Φ n
    set S_T1_all := ∑ n ∈ Ico 1 N_top, (∑ x ∈ Nat.divisorsAntidiagonal n, (lamTrunc U * muTrunc U) x.1) * Φ n
    set S_T1_sm := ∑ n ∈ Ico 1 M_cut, (∑ x ∈ Nat.divisorsAntidiagonal n, (lamTrunc U * muTrunc U) x.1) * Φ n
    set S_T2_all := ∑ n ∈ Ico 1 N_top,
      (∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
        vaughanS U x.1 * (ArithmeticFunction.vonMangoldt x.2 : ℂ)) * Φ n
    have hlog_split : ∀ n ∈ Ico M_cut N_top,
        (∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1 * (Real.log (x.2 : ℝ) : ℂ)) * Φ n =
        (Real.log (n : ℝ) : ℂ) * ((∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1) * Φ n) -
        (∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1 * (Real.log (x.1 : ℝ) : ℂ)) * Φ n := by
      intro n hn
      have h1 : ∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1 * (Real.log (x.2 : ℝ) : ℂ) =
          (Real.log (n : ℝ) : ℂ) * (∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1) -
          ∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1 * (Real.log (x.1 : ℝ) : ℂ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hda := Nat.mem_divisorsAntidiagonal.mp hx
        have hx1 : (x.1 : ℝ) ≠ 0 := by exact_mod_cast (by intro h0; rw [h0, zero_mul] at hda; exact hda.2 hda.1.symm)
        have hx2 : (x.2 : ℝ) ≠ 0 := by exact_mod_cast (by intro h0; rw [h0, mul_zero] at hda; exact hda.2 hda.1.symm)
        have hlog : Real.log (n : ℝ) = Real.log (x.1 : ℝ) + Real.log (x.2 : ℝ) := by
          rw [← hda.1, Nat.cast_mul, Real.log_mul hx1 hx2]
        have hlogC : (Real.log (x.2 : ℝ) : ℂ) = (Real.log (n : ℝ) : ℂ) - (Real.log (x.1 : ℝ) : ℂ) := by
          rw [hlog, Complex.ofReal_add]; ring
        rw [hlogC]; ring
      rw [h1]; ring
    have htail_lam_eq : ∑ n ∈ Ico M_cut N_top, (ArithmeticFunction.vonMangoldt n : ℂ) * Φ n =
        (S_log_all - S_log_sm) - (S_dlog_all - S_dlog_sm) - (S_T1_all - S_T1_sm) - S_T2_all := by
      have h1 : ∑ n ∈ Ico M_cut N_top, (ArithmeticFunction.vonMangoldt n : ℂ) * Φ n =
          (∑ n ∈ Ico M_cut N_top, (Real.log (n : ℝ) : ℂ) * ((∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1) * Φ n)) -
          (∑ n ∈ Ico M_cut N_top, (∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1 * (Real.log (x.1 : ℝ) : ℂ)) * Φ n) -
          (∑ n ∈ Ico M_cut N_top, (∑ x ∈ Nat.divisorsAntidiagonal n, (lamTrunc U * muTrunc U) x.1) * Φ n) -
          (∑ n ∈ Ico M_cut N_top,
            (∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
              vaughanS U x.1 * (ArithmeticFunction.vonMangoldt x.2 : ℂ)) * Φ n) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnU : U < n := by have := (mem_Ico.mp hn).1; have := (mem_Ico.mp hn).2; dsimp [M_cut] at *; omega
        rw [vonMangoldt_vaughan_decomp hU_ge1 hnU, sub_mul, sub_mul, hlog_split n hn]
      have hc1 : S_log_all = S_log_sm + ∑ n ∈ Ico M_cut N_top, (Real.log (n : ℝ) : ℂ) * ((∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1) * Φ n) :=
        (Finset.sum_Ico_consecutive _ hM_le1 hM_le2).symm
      have hc2 : S_dlog_all = S_dlog_sm + ∑ n ∈ Ico M_cut N_top, (∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1 * (Real.log (x.1 : ℝ) : ℂ)) * Φ n :=
        (Finset.sum_Ico_consecutive _ hM_le1 hM_le2).symm
      have hc3 : S_T1_all = S_T1_sm + ∑ n ∈ Ico M_cut N_top, (∑ x ∈ Nat.divisorsAntidiagonal n, (lamTrunc U * muTrunc U) x.1) * Φ n :=
        (Finset.sum_Ico_consecutive _ hM_le1 hM_le2).symm
      have hT2_sm : ∑ n ∈ Ico 1 M_cut,
          (∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
            vaughanS U x.1 * (ArithmeticFunction.vonMangoldt x.2 : ℂ)) * Φ n = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hflt_empty : (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro x hx; rw [Nat.mem_divisorsAntidiagonal] at hx
          have hnM := (mem_Ico.mp hn).2; have : n ≤ U := by dsimp [M_cut] at hnM; omega
          rintro ⟨h1, h2⟩; nlinarith
        rw [hflt_empty, Finset.sum_empty, zero_mul]
      have hc4 : S_T2_all = ∑ n ∈ Ico M_cut N_top,
          (∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
            vaughanS U x.1 * (ArithmeticFunction.vonMangoldt x.2 : ℂ)) * Φ n := by
        dsimp [S_T2_all]
        rw [← Finset.sum_Ico_consecutive _ hM_le1 hM_le2, hT2_sm, zero_add]
      rw [h1, ← hc4]; linear_combination -hc1 + hc2 + hc3
    -- Bound each piece cleanly:
    have hS_log_all : ‖S_log_all‖ ≤ 64 * (C_t1 + 4) * (C_log + 1) * X ^ (1 - δ) := by
      have hN_eq : N_top = (N_top - 1) + 1 := by omega
      dsimp [S_log_all]; rw [hN_eq]
      set B_pref : ℝ := (C_t1 + 4) * (U : ℝ) * X ^ (1 - c₀) * (Real.log X + 1) ^ 3
      have hpref : ∀ t ∈ Icc 1 (N_top - 1),
          ‖∑ n ∈ Ico 1 (t + 1), (∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1) * Φ n‖ ≤ B_pref := by
        intro t ht
        have ht_X : (t : ℝ) ≤ X := le_trans (by exact_mod_cast (mem_Icc.mp ht).2) hN_sub_le_X
        exact type1_antidiag_le hb hC_t1_pos h_t1 hX α ht_X hU_ge1 (fun d => muTrunc U d)
          (fun d hd => by dsimp [muTrunc]; simp [not_le.mpr hd])
          (fun d hd => by
            have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ)) := Real.log_nonneg (by have : (1 : ℝ) ≤ (d : ℝ) := (by exact_mod_cast (mem_Icc.mp hd).1); linarith)
            have htau_ge1 : (1 : ℝ) ≤ ((Nat.divisors d).card : ℝ) := by
              have h1 : 1 ∈ Nat.divisors d := Nat.mem_divisors.mpr ⟨one_dvd d, by have := (mem_Icc.mp hd).1; omega⟩
              exact_mod_cast Finset.card_pos.mpr ⟨1, h1⟩
            dsimp [muTrunc]; split_ifs
            · linarith [moebius_norm_le_one d]
            · rw [norm_zero]; linarith)
      have habel := abel_sum_log_le (M := N_top - 1) (by omega) (by positivity)
        (fun n => (∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1) * Φ n) hpref
      have hlogN_le : Real.log ((N_top - 1 : ℕ) : ℝ) + 1 ≤ Real.log X + 1 :=
        by linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < N_top - 1)) hN_sub_le_X]
      have hU_le_U2 : (U : ℝ) ≤ X ^ (c₀ / 2) :=
        le_trans hU_le_r (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      calc _ ≤ 2 * (Real.log ((N_top - 1 : ℕ) : ℝ) + 1) * B_pref := habel
        _ ≤ 2 * (Real.log X + 1) * ((C_t1 + 4) * X ^ (c₀ / 2) * X ^ (1 - c₀) * (Real.log X + 1) ^ 3) := by
            have hB : B_pref ≤ (C_t1 + 4) * X ^ (c₀ / 2) * X ^ (1 - c₀) * (Real.log X + 1) ^ 3 := by
              dsimp [B_pref]
              have h1 := mul_le_mul_of_nonneg_left hU_le_U2 (by positivity : 0 ≤ C_t1 + 4)
              have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ X ^ (1 - c₀))
              exact mul_le_mul_of_nonneg_right h2 (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hlogN_le (by norm_num)) hB (by positivity) (by positivity)
        _ = 2 * (C_t1 + 4) * (X ^ (c₀ / 2) * X ^ (1 - c₀)) * (Real.log X + 1) ^ 4 := by ring
        _ ≤ 2 * (C_t1 + 4) * (X ^ (c₀ / 2) * X ^ (1 - c₀)) * (32 * (C_log + 1) * X ^ (c₀ / 4)) :=
            mul_le_mul_of_nonneg_left (le_trans hlog4_le hlog5) (by positivity)
        _ = 64 * (C_t1 + 4) * (C_log + 1) * (X ^ (c₀ / 2) * X ^ (1 - c₀) * X ^ (c₀ / 4)) := by ring
        _ ≤ 64 * (C_t1 + 4) * (C_log + 1) * X ^ (1 - δ) := mul_le_mul_of_nonneg_left hX_t1_comb (by positivity)
    have hS_dlog_all : ‖S_dlog_all‖ ≤ 32 * (C_t1 + 4) * (C_log + 1) * X ^ (1 - δ) :=
      hT1_U2 (fun d => muTrunc U d * (Real.log (d : ℝ) : ℂ))
        (fun d hd => by
          have hdU : ¬(d ≤ U) := by intro h; rw [sq] at hd; nlinarith
          dsimp [muTrunc]; simp [hdU])
        (fun d hd => by
          have hd1 := (mem_Icc.mp hd).1
          have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
          have hlog_le : Real.log (d : ℝ) ≤ Real.log (2 * (d : ℝ)) :=
            Real.log_le_log (by exact_mod_cast hd1) (by have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn]
          have hmu : ‖muTrunc U d‖ ≤ 1 := by dsimp [muTrunc]; split_ifs <;> [exact moebius_norm_le_one d; simp]
          have h1 : ‖muTrunc U d‖ * Real.log (d : ℝ) ≤ Real.log (d : ℝ) := by
            simpa using mul_le_mul_of_nonneg_right hmu hlog_nn
          linarith [Nat.cast_nonneg (α := ℝ) (Nat.divisors d).card])
    have hS_T1_all : ‖S_T1_all‖ ≤ 32 * (C_t1 + 4) * (C_log + 1) * X ^ (1 - δ) :=
      hT1_U2 (fun d => (lamTrunc U * muTrunc U) d) (fun d hd => lamTrunc_mul_muTrunc_support hd) (fun d _ => by
        linarith [lamTrunc_mul_muTrunc_norm_le U d, Nat.cast_nonneg (α := ℝ) (Nat.divisors d).card])
    have hS_T2_all : ‖S_T2_all‖ ≤ C_t2 * X ^ (1 - δ) := by
      have h1 := h_t2 X hX α (fun m => vaughanS U m) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
        (fun m _ _ => vaughanS_norm_le U m) (fun k hk1 hkX => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact le_trans ArithmeticFunction.vonMangoldt_le_log (by linarith [Real.log_le_log (by exact_mod_cast hk1) hkX]))
      exact le_trans h1 (mul_le_mul_of_nonneg_left hX_t2_comb hC_t2_pos.le)
    -- Small-n correction terms (each bounded by U * (log X + 1)^4)
    have hS_log_sm : ‖S_log_sm‖ ≤ (U : ℝ) * (Real.log X + 1) ^ 4 := by
      calc _ ≤ ∑ n ∈ Ico 1 M_cut, (Real.log X + 1) * ((Nat.divisors n).card : ℝ) := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n hn => ?_)
            have hn1 := (mem_Ico.mp hn).1
            have hn_X : (n : ℝ) ≤ X := (Nat.lt_ceil.mp (lt_of_lt_of_le (mem_Ico.mp hn).2 hM_le2)).le
            have hlog_n : ‖(Real.log (n : ℝ) : ℂ)‖ ≤ Real.log X + 1 := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn1))]
              linarith [Real.log_le_log (by exact_mod_cast hn1) hn_X]
            have hmu_sum : ‖∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1‖ ≤ ((Nat.divisors n).card : ℝ) := by
              calc _ ≤ ∑ _x ∈ Nat.divisorsAntidiagonal n, (1 : ℝ) :=
                    le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x _ => by
                      dsimp [muTrunc]; split_ifs; exact moebius_norm_le_one x.1; simp)
                _ = ((Nat.divisors n).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_divisorsAntidiagonal_eq]
            rw [norm_mul, norm_mul, ePhase_norm, mul_one]
            exact mul_le_mul hlog_n hmu_sum (norm_nonneg _) (by positivity)
        _ = (Real.log X + 1) * ∑ n ∈ Ico 1 M_cut, ((Nat.divisors n).card : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (Real.log X + 1) * ((U : ℝ) * (1 + Real.log (U : ℝ))) :=
            mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hM_sub_U fun _ _ _ => Nat.cast_nonneg _)
              (sum_card_divisors_le hU_ge1)) (by positivity)
        _ ≤ (U : ℝ) * (Real.log X + 1) ^ 4 := by
            have h1 : (Real.log X + 1) * (1 + Real.log (U : ℝ)) ≤ (Real.log X + 1) ^ 4 := by
              have hsq : (Real.log X + 1) * (1 + Real.log (U : ℝ)) ≤ (Real.log X + 1) ^ 2 := by
                rw [sq]; exact mul_le_mul_of_nonneg_left hlogU_le (by positivity)
              exact le_trans hsq (pow_le_pow_right₀ h1_le_logX1 (by norm_num))
            have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg U)
            linarith
    have hS_dlog_sm : ‖S_dlog_sm‖ ≤ (U : ℝ) * (Real.log X + 1) ^ 4 := by
      calc _ ≤ ∑ n ∈ Ico 1 M_cut, (Real.log X + 1) * ((Nat.divisors n).card : ℝ) := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n hn => ?_)
            have hn_X : (n : ℝ) ≤ X := (Nat.lt_ceil.mp (lt_of_lt_of_le (mem_Ico.mp hn).2 hM_le2)).le
            rw [norm_mul, ePhase_norm, mul_one]
            calc ‖∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1 * (Real.log (x.1 : ℝ) : ℂ)‖
                ≤ ∑ _x ∈ Nat.divisorsAntidiagonal n, (Real.log X + 1) := by
                  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x hx => ?_)
                  have hda := Nat.mem_divisorsAntidiagonal.mp hx
                  have hx1_pos : 1 ≤ x.1 := Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul] at hda; exact hda.2 hda.1.symm)
                  have hx2_pos : 1 ≤ x.2 := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hda; exact hda.2 hda.1.symm)
                  have hx1_X : (x.1 : ℝ) ≤ X := le_trans (by exact_mod_cast (by nlinarith : x.1 ≤ n)) hn_X
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hx1_pos))]
                  have hmu : ‖muTrunc U x.1‖ ≤ 1 := by dsimp [muTrunc]; split_ifs; exact moebius_norm_le_one x.1; simp
                  have hlog : Real.log (x.1 : ℝ) ≤ Real.log X + 1 := by linarith [Real.log_le_log (by exact_mod_cast hx1_pos) hx1_X]
                  exact le_trans (mul_le_mul hmu hlog (Real.log_nonneg (by exact_mod_cast hx1_pos)) (by norm_num)) (by linarith)
              _ = (Real.log X + 1) * ((Nat.divisors n).card : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, card_divisorsAntidiagonal_eq, mul_comm]
        _ = (Real.log X + 1) * ∑ n ∈ Ico 1 M_cut, ((Nat.divisors n).card : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (Real.log X + 1) * ((U : ℝ) * (1 + Real.log (U : ℝ))) :=
            mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hM_sub_U fun _ _ _ => Nat.cast_nonneg _)
              (sum_card_divisors_le hU_ge1)) (by positivity)
        _ ≤ (U : ℝ) * (Real.log X + 1) ^ 4 := by
            have h1 : (Real.log X + 1) * (1 + Real.log (U : ℝ)) ≤ (Real.log X + 1) ^ 4 := by
              have hsq : (Real.log X + 1) * (1 + Real.log (U : ℝ)) ≤ (Real.log X + 1) ^ 2 := by
                rw [sq]; exact mul_le_mul_of_nonneg_left hlogU_le (by positivity)
              exact le_trans hsq (pow_le_pow_right₀ h1_le_logX1 (by norm_num))
            have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg U)
            linarith
    have hS_T1_sm : ‖S_T1_sm‖ ≤ (U : ℝ) * (Real.log X + 1) ^ 4 := by
      calc _ ≤ ∑ n ∈ Ico 1 M_cut, (Real.log X + 1) * ((Nat.divisors n).card : ℝ) := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n hn => ?_)
            have hn_X : (n : ℝ) ≤ X := (Nat.lt_ceil.mp (lt_of_lt_of_le (mem_Ico.mp hn).2 hM_le2)).le
            rw [norm_mul, ePhase_norm, mul_one]
            calc ‖∑ x ∈ Nat.divisorsAntidiagonal n, (lamTrunc U * muTrunc U) x.1‖
                ≤ ∑ _x ∈ Nat.divisorsAntidiagonal n, (Real.log X + 1) := by
                  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x hx => ?_)
                  have hda := Nat.mem_divisorsAntidiagonal.mp hx
                  have hx1_pos : 1 ≤ x.1 := Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul] at hda; exact hda.2 hda.1.symm)
                  have hx2_pos : 1 ≤ x.2 := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hda; exact hda.2 hda.1.symm)
                  have hx1_X : (x.1 : ℝ) ≤ X := le_trans (by exact_mod_cast (by nlinarith : x.1 ≤ n)) hn_X
                  have hlog2 : Real.log (2 * (x.1 : ℝ)) ≤ Real.log X + 1 := by
                    have h1 := Real.log_le_log (by positivity) (show 2 * (x.1 : ℝ) ≤ 2 * X by linarith)
                    rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
                    linarith [Real.log_two_lt_d9]
                  exact le_trans (lamTrunc_mul_muTrunc_norm_le U x.1) hlog2
              _ = (Real.log X + 1) * ((Nat.divisors n).card : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, card_divisorsAntidiagonal_eq, mul_comm]
        _ = (Real.log X + 1) * ∑ n ∈ Ico 1 M_cut, ((Nat.divisors n).card : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (Real.log X + 1) * ((U : ℝ) * (1 + Real.log (U : ℝ))) :=
            mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hM_sub_U fun _ _ _ => Nat.cast_nonneg _)
              (sum_card_divisors_le hU_ge1)) (by positivity)
        _ ≤ (U : ℝ) * (Real.log X + 1) ^ 4 := by
            have h1 : (Real.log X + 1) * (1 + Real.log (U : ℝ)) ≤ (Real.log X + 1) ^ 4 := by
              have hsq : (Real.log X + 1) * (1 + Real.log (U : ℝ)) ≤ (Real.log X + 1) ^ 2 := by
                rw [sq]; exact mul_le_mul_of_nonneg_left hlogU_le (by positivity)
              exact le_trans hsq (pow_le_pow_right₀ h1_le_logX1 (by norm_num))
            have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg U)
            linarith
    rw [htail_lam_eq]
    have ht1 := norm_add_le (∑ n ∈ Ico 1 M_cut, (ArithmeticFunction.vonMangoldt n : ℂ) * Φ n) ((S_log_all - S_log_sm) - (S_dlog_all - S_dlog_sm) - (S_T1_all - S_T1_sm) - S_T2_all)
    have ht2 := norm_sub_le ((S_log_all - S_log_sm) - (S_dlog_all - S_dlog_sm) - (S_T1_all - S_T1_sm)) S_T2_all
    have ht3 := norm_sub_le ((S_log_all - S_log_sm) - (S_dlog_all - S_dlog_sm)) (S_T1_all - S_T1_sm)
    have ht4 := norm_sub_le (S_log_all - S_log_sm) (S_dlog_all - S_dlog_sm)
    have ht5 := norm_sub_le S_log_all S_log_sm
    have ht6 := norm_sub_le S_dlog_all S_dlog_sm
    have ht7 := norm_sub_le S_T1_all S_T1_sm
    have hC_ge : 128 * (C_t1 + 4) * (C_log + 1) + 128 * (C_log + 1) + C_t2 ≤ C_final := by
      dsimp [C_final]; nlinarith
    have hmul_fin := mul_le_mul_of_nonneg_right hC_ge (by positivity : 0 ≤ X ^ (1 - δ))
    linarith

/-! ## 4. Corollary `cor:mr_pnt_bv`: Mixed-Radix PNT in Residue Classes & Bombieri–Vinogradov -/

/-- Character orthogonality mod `q ≥ 1`:
`(if x % q = c % q then 1 else 0) = (1 / q) * ∑ h ∈ range q, e(h * (x - c) / q)`. -/
lemma sum_orthogonality_mod {q : ℕ} (hq : 1 ≤ q) (x c : ℕ) :
    (if x % q = c % q then (1 : ℂ) else 0) =
      (1 / (q : ℂ)) * ∑ h ∈ range q, ePhase ((h : ℝ) * ((x : ℝ) - (c : ℝ)) / (q : ℝ)) := by
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hq_r_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  let ζ : ℂ := ePhase (((x : ℝ) - (c : ℝ)) / (q : ℝ))
  have hpow : ∀ h : ℕ, ePhase ((h : ℝ) * ((x : ℝ) - (c : ℝ)) / (q : ℝ)) = ζ ^ h := fun h => by
    dsimp [ζ, ePhase]
    rw [← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  simp_rw [hpow]
  by_cases hmod : x % q = c % q
  · have hζ1 : ζ = 1 := by
      dsimp [ζ, ePhase]
      have hdvd : (q : ℤ) ∣ ((x : ℤ) - (c : ℤ)) :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by exact_mod_cast hmod))
      rcases hdvd with ⟨k, hk⟩
      have hdiv : ((x : ℝ) - (c : ℝ)) / (q : ℝ) = (k : ℝ) := by
        rw [div_eq_iff hq_r_ne]
        have hk' : ((x : ℝ) - (c : ℝ)) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
        linarith
      rw [hdiv]
      have : (2 : ℂ) * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [hmod, hζ1, hq_ne]
  · have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      dsimp [ζ, ePhase] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hreal : ((x : ℝ) - (c : ℝ)) / (q : ℝ) = (k : ℝ) := by
        have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hk' : ((((x : ℝ) - (c : ℝ)) / (q : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
            ((k : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [mul_comm, hk]; push_cast; rfl
        exact Complex.ofReal_injective (mul_right_cancel₀ hpi hk')
      have hk_int : (x : ℤ) - (c : ℤ) = (q : ℤ) * k := by
        have hmul : (x : ℝ) - (c : ℝ) = (q : ℝ) * (k : ℝ) := by
          have := (div_eq_iff hq_r_ne).mp hreal; linarith
        exact_mod_cast hmul
      have hmod' : (x : ℤ) % (q : ℤ) = (c : ℤ) % (q : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨k, hk_int⟩)
      exact hmod (by exact_mod_cast hmod')
    have hζq : ζ ^ q = 1 := by
      rw [← hpow q]
      dsimp [ePhase]
      have hcancel : (q : ℝ) * ((x : ℝ) - (c : ℝ)) / (q : ℝ) = ((x : ℤ) - (c : ℤ) : ℝ) := by
        rw [mul_div_cancel_left₀ _ hq_r_ne]; push_cast; rfl
      rw [hcancel]
      have : (2 : ℂ) * Real.pi * Complex.I * (((x : ℤ) - (c : ℤ) : ℝ) : ℂ) =
          (((x : ℤ) - (c : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : ∑ h ∈ range q, ζ ^ h = 0 := by
      have := geom_sum_mul ζ q
      rw [hζq, sub_self] at this
      exact eq_zero_of_ne_zero_of_mul_right_eq_zero (sub_ne_zero.mpr hζ_ne1) this
    simp [hmod, hgeom]

/-- Higher prime-power contribution to `Λ`: for `N ≥ 2`,
`∑ n ∈ (range N).filter (fun n => ¬ n.Prime), Λ(n) ≤ 4 * √N * (log N)^2`. -/
lemma sum_vonMangoldt_prime_powers_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ (range N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  set P := (range (Nat.sqrt N + 1)).filter Nat.Prime
  set K := Icc 2 (Nat.log 2 N + 1)
  have hsub : ((range N).filter (fun n => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)) ⊆
      (P ×ˢ K).image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    have hpp : IsPrimePow n := by
      by_contra hnot
      exact hn.2.2 (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot)
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, k, hp, hk_pos, rfl⟩
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt; push Not at hlt
      have hk1 : k = 1 := by omega
      subst hk1; simp at hn; exact hn.2.1 hp
    have hp_le_sqrt : p ≤ Nat.sqrt N := by
      rw [Nat.le_sqrt]
      have hsq : p * p ≤ p ^ k := by
        rw [← pow_two]; exact Nat.pow_le_pow_right hp.pos hk_ge2
      exact le_trans hsq hn.1.le
    have hk_le_log : k ≤ Nat.log 2 N := by
      have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (le_trans h2k hn.1.le)
    exact mem_image.mpr ⟨(p, k), mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩,
      mem_Icc.mpr ⟨hk_ge2, by omega⟩⟩, rfl⟩
  have hrew : ∑ n ∈ (range N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ (range N).filter (fun n => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
        ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_subset (fun n hn => by
      simp only [mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩) ?_
    intro n hn hnot
    simp only [mem_filter] at hn hnot
    by_contra hne; exact hnot ⟨hn.1, hn.2, hne⟩
  rw [hrew]
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hcard_le : (((range N).filter (fun n => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card : ℝ) ≤
      ((Nat.sqrt N + 1 : ℕ) : ℝ) * ((Nat.log 2 N : ℕ) : ℝ) := by
    have h1 : ((range N).filter (fun n => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card ≤
        P.card * K.card := le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by rw [Finset.card_product]))
    have hP : P.card ≤ Nat.sqrt N + 1 := le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
    have hK : K.card = Nat.log 2 N := by dsimp [K]; rw [Nat.card_Icc]; omega
    exact_mod_cast le_trans h1 (by rw [hK]; exact Nat.mul_le_mul_right _ hP)
  have hsqrt_le : ((Nat.sqrt N + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have h1 : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      apply Real.le_sqrt_of_sq_le; rw [sq]; exact_mod_cast Nat.sqrt_le N
    have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      apply Real.le_sqrt_of_sq_le; norm_num; exact_mod_cast (by omega : 1 ≤ N)
    push_cast; linarith
  have hlog2_le : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h1 := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1
    nlinarith
  calc ∑ n ∈ (range N).filter (fun n => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
          ArithmeticFunction.vonMangoldt n
      ≤ ∑ _n ∈ (range N).filter (fun n => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
          Real.log (N : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn_lt : n < N := (mem_range.mp (mem_filter.mp hn).1)
        have hn_ne : n ≠ 0 := by intro h0; subst h0; simp at hn
        exact le_trans ArithmeticFunction.vonMangoldt_le_log
          (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn_ne) (by exact_mod_cast hn_lt.le))
    _ = (((range N).filter (fun n => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card : ℝ) * Real.log (N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.sqrt N + 1 : ℕ) : ℝ) * ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right hcard_le hlogN_nn
    _ ≤ (2 * Real.sqrt (N : ℝ)) * (2 * Real.log (N : ℝ)) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hsqrt_le hlog2_le (Nat.cast_nonneg _) (by positivity)) hlogN_nn
    _ = 4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring

/-- Abel summation from `Λ` to primes: if `∀ M ≤ N, ‖∑ n ∈ range M, Λ(n) * F(n)‖ ≤ B` and
`∀ n, ‖F n‖ ≤ 1`, then `‖∑ p ∈ (range N).filter Nat.Prime, F p‖ ≤ (1 / log 2) * (B + 4 √N (log N)^2)`. -/
lemma abel_sum_primes_from_vonMangoldt {N : ℕ} (hN : 2 ≤ N) {B : ℝ} (hB : 0 ≤ B)
    (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hpref : ∀ M ≤ N, ‖∑ n ∈ range M, (ArithmeticFunction.vonMangoldt n : ℂ) * F n‖ ≤ B) :
    ‖∑ p ∈ (range N).filter Nat.Prime, F p‖ ≤
      (1 / Real.log 2) * (B + 4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  let g (n : ℕ) : ℂ := if n.Prime then (Real.log (n : ℝ) : ℂ) * F n else 0
  set B' : ℝ := B + 4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2
  have hB'_nn : 0 ≤ B' := by positivity
  have hg_pref : ∀ M ≤ N, ‖∑ n ∈ range M, g n‖ ≤ B' := by
    intro M hMN
    have hsplit : ∑ n ∈ range M, (ArithmeticFunction.vonMangoldt n : ℂ) * F n =
        (∑ n ∈ range M, g n) +
        ∑ n ∈ (range M).filter (fun n => ¬ n.Prime), (ArithmeticFunction.vonMangoldt n : ℂ) * F n := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (range M) Nat.Prime
        (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * F n)).symm
      rw [h1]; congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [g]; split_ifs with hp
      · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
      · rfl
    have hpp_bd : ‖∑ n ∈ (range M).filter (fun n => ¬ n.Prime), (ArithmeticFunction.vonMangoldt n : ℂ) * F n‖ ≤
        4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      calc _ ≤ ∑ n ∈ (range M).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have := mul_le_mul_of_nonneg_left (hF n) (ArithmeticFunction.vonMangoldt_nonneg (n := n))
            linarith
        _ ≤ ∑ n ∈ (range N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
              simp only [mem_filter, mem_range] at hn ⊢; exact ⟨lt_of_lt_of_le hn.1 hMN, hn.2⟩)
              (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ 4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := sum_vonMangoldt_prime_powers_le hN
    have heq : ∑ n ∈ range M, g n =
        (∑ n ∈ range M, (ArithmeticFunction.vonMangoldt n : ℂ) * F n) -
        ∑ n ∈ (range M).filter (fun n => ¬ n.Prime), (ArithmeticFunction.vonMangoldt n : ℂ) * F n :=
      eq_sub_of_add_eq hsplit.symm
    rw [heq]
    have htri := norm_sub_le (∑ n ∈ range M, (ArithmeticFunction.vonMangoldt n : ℂ) * F n)
      (∑ n ∈ (range M).filter (fun n => ¬ n.Prime), (ArithmeticFunction.vonMangoldt n : ℂ) * F n)
    linarith [hpref M hMN]
  have hprimes_eq : ∑ p ∈ (range N).filter Nat.Prime, F p =
      ∑ n ∈ Ico 2 N, ((1 / Real.log (n : ℝ) : ℝ) : ℂ) * g n := by
    have hsub : (range N).filter Nat.Prime ⊆ Ico 2 N := fun p hp => by
      simp only [mem_filter, mem_range] at hp
      exact mem_Ico.mpr ⟨hp.2.two_le, hp.1⟩
    have hcongr : ∑ p ∈ (range N).filter Nat.Prime, F p =
        ∑ p ∈ (range N).filter Nat.Prime, ((1 / Real.log (p : ℝ) : ℝ) : ℂ) * g p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_prime : p.Prime := (mem_filter.mp hp).2
      have hlog_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp_prime.one_lt)).ne'
      dsimp [g]; simp only [hp_prime, ↓reduceIte]
      rw [← mul_assoc, ← Complex.ofReal_mul, one_div_mul_cancel hlog_ne, Complex.ofReal_one, one_mul]
    rw [hcongr]
    refine Finset.sum_subset hsub fun n hn hnot => ?_
    have hnp : ¬ n.Prime := fun hp => hnot (mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hn).2, hp⟩)
    dsimp [g]; simp [hnp]
  rw [hprimes_eq]
  have htele : ∀ n ∈ Ico 2 N,
      ((1 / Real.log (n : ℝ) : ℝ) : ℂ) = ((1 / Real.log (N : ℝ) : ℝ) : ℂ) +
        ∑ j ∈ Ico n N, ((1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    intro n hn
    have hsum : ∑ j ∈ Ico n N, (1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ)) =
        1 / Real.log (n : ℝ) - 1 / Real.log (N : ℝ) := by
      have h := sum_Ico_sub_eq_sub_real (fun k => -(1 / Real.log (k : ℝ))) (mem_Ico.mp hn).2.le
      simp only [sub_neg_eq_add] at h
      have hrew : ∀ j ∈ Ico n N, 1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ) =
          -(1 / Real.log ((j + 1 : ℕ) : ℝ)) + 1 / Real.log (j : ℝ) := fun _ _ => by ring
      rw [Finset.sum_congr rfl hrew, h]; ring
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_sub]; ring
  have hrew_abel : ∑ n ∈ Ico 2 N, ((1 / Real.log (n : ℝ) : ℝ) : ℂ) * g n =
      ((1 / Real.log (N : ℝ) : ℝ) : ℂ) * (∑ n ∈ range N, g n) +
      ∑ j ∈ Ico 2 N, ((1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        (∑ n ∈ range (j + 1), g n) := by
    have hg_Ico : ∀ M, 2 ≤ M → ∑ n ∈ Ico 2 M, g n = ∑ n ∈ range M, g n := fun M hM => by
      refine Finset.sum_subset (fun n hn => mem_range.mpr (mem_Ico.mp hn).2) fun n hn hnot => ?_
      have hn_lt2 : n < 2 := by rw [mem_range] at hn; rw [mem_Ico] at hnot; omega
      have hnp : ¬ n.Prime := by intro hp; have := hp.two_le; omega
      dsimp [g]; simp [hnp]
    have h1 : ∑ n ∈ Ico 2 N, ((1 / Real.log (n : ℝ) : ℝ) : ℂ) * g n =
        ∑ n ∈ Ico 2 N, (((1 / Real.log (N : ℝ) : ℝ) : ℂ) * g n +
          ∑ j ∈ Ico n N, ((1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * g n) := by
      refine Finset.sum_congr rfl fun n hn => by rw [htele n hn, add_mul, Finset.sum_mul]
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hg_Ico N hN]
    congr 1
    have hswap : ∑ n ∈ Ico 2 N, ∑ j ∈ Ico n N,
          ((1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * g n =
        ∑ j ∈ Ico 2 N, ∑ n ∈ Ico 2 (j + 1),
          ((1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * g n := by
      have hL : ∀ n ∈ Ico 2 N, ∑ j ∈ Ico n N,
            ((1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * g n =
          ∑ j ∈ Ico 2 N, if n ≤ j then
            ((1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * g n else 0 := fun n hn => by
        rw [← Finset.sum_filter]; congr 1; ext j; simp only [mem_filter, mem_Ico]; have := (mem_Ico.mp hn).1; omega
      have hR : ∀ j ∈ Ico 2 N, ∑ n ∈ Ico 2 (j + 1),
            ((1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * g n =
          ∑ n ∈ Ico 2 N, if n ≤ j then
            ((1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * g n else 0 := fun j hj => by
        rw [← Finset.sum_filter]; congr 1; ext n; simp only [mem_filter, mem_Ico]; have := (mem_Ico.mp hj).2; omega
      rw [Finset.sum_congr rfl hL, Finset.sum_comm, ← Finset.sum_congr rfl hR]
    rw [hswap]
    refine Finset.sum_congr rfl fun j hj => by
      rw [← Finset.mul_sum, hg_Ico (j + 1) (by have := (mem_Ico.mp hj).1; omega)]
  rw [hrew_abel]
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have h1 : ‖((1 / Real.log (N : ℝ) : ℝ) : ℂ) * (∑ n ∈ range N, g n)‖ ≤ (1 / Real.log (N : ℝ)) * B' := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hg_pref N le_rfl) (by positivity)
  have h2 : ‖∑ j ∈ Ico 2 N, ((1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        (∑ n ∈ range (j + 1), g n)‖ ≤ (1 / Real.log 2 - 1 / Real.log (N : ℝ)) * B' := by
    calc _ ≤ ∑ j ∈ Ico 2 N, (1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ)) * B' := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j hj => ?_)
          have hj1 := (mem_Ico.mp hj).1; have hj2 := (mem_Ico.mp hj).2
          have hlogj_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < j))
          have hdiff_nn : 0 ≤ 1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ) := by
            have hle := Real.log_le_log (show (0 : ℝ) < (j : ℝ) by exact_mod_cast (by omega : 0 < j)) (show (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : j ≤ j + 1))
            have := one_div_le_one_div_of_le hlogj_pos hle
            linarith
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_left (hg_pref (j + 1) (by omega)) hdiff_nn
      _ = (∑ j ∈ Ico 2 N, (1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ))) * B' := by rw [← Finset.sum_mul]
      _ = (1 / Real.log 2 - 1 / Real.log (N : ℝ)) * B' := by
          have h := sum_Ico_sub_eq_sub_real (fun k => -(1 / Real.log (k : ℝ))) hN
          simp only [sub_neg_eq_add] at h
          have hrew : ∀ j ∈ Ico 2 N, 1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ) =
              -(1 / Real.log ((j + 1 : ℕ) : ℝ)) + 1 / Real.log (j : ℝ) := fun _ _ => by ring
          rw [Finset.sum_congr rfl hrew, h]; push_cast; ring
  have htri := norm_add_le (((1 / Real.log (N : ℝ) : ℝ) : ℂ) * (∑ n ∈ range N, g n)) (∑ j ∈ Ico 2 N, ((1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (∑ n ∈ range (j + 1), g n))
  linarith

set_option maxHeartbeats 1200000 in
/-- **Corollary `cor:mr_pnt_bv` (D14 / P17, Section `sec:mr_powersaving`)**:
Let `q ≥ 2` and suppose `s_m` is balanced at `γ = h / q` for every `1 ≤ h ≤ q - 1` with
uniform parameters `M_max, δ₁, δ₂, Δ₀, J₀`. Then with explicit exponent
`δ = mrMobiusExp M_max δ₁ δ₂ Δ₀ > 0`, there exists `C > 0` such that for all `X ≥ 2` and all `c : ℕ`:
- (i) **Mixed-radix PNT in residue classes:**
  `|#{p < X : s_m(p) ≡ c (mod q)} - π(X) / q| ≤ C * X^(1 - δ)`.
- (ii) **Unfactored Bombieri–Vinogradov at level `Q = X^(δ/2)`:**
  for any residue-class choice `a : ℕ → ℕ`,
  `∑_{1 ≤ r ≤ ⌊X^(δ/2)⌋} |#{p < X : p ≡ a r (mod r), s_m(p) ≡ c (mod q)} - π(X; r, a r) / q| ≤ C * X^(1 - δ / 2)`. -/
theorem cor_mr_pnt_bv {m_seq : ℕ → ℕ} {q M_max : ℕ} {δ₁ δ₂ Δ₀ : ℝ} {J₀ : ℕ}
    (hq : 2 ≤ q)
    (hb : ∀ h ∈ Icc 1 (q - 1), IsMRBalanced m_seq ((h : ℝ) / (q : ℝ)) M_max δ₁ δ₂ Δ₀ J₀) :
    let δ := mrMobiusExp M_max δ₁ δ₂ Δ₀
    0 < δ ∧
    ∃ C > 0, ∀ (X : ℝ), 2 ≤ X → ∀ (c : ℕ),
      |(((range (Nat.ceil X)).filter (fun p => p.Prime ∧ mrSum0 m_seq p % q = c % q)).card : ℝ) -
        (((range (Nat.ceil X)).filter Nat.Prime).card : ℝ) / (q : ℝ)| ≤ C * X ^ (1 - δ) ∧
      ∀ (a : ℕ → ℕ),
        ∑ r ∈ Icc 1 (Nat.floor (X ^ (δ / 2))),
          |(((range (Nat.ceil X)).filter (fun p => p.Prime ∧ p % r = a r % r ∧ mrSum0 m_seq p % q = c % q)).card : ℝ) -
            (((range (Nat.ceil X)).filter (fun p => p.Prime ∧ p % r = a r % r)).card : ℝ) / (q : ℝ)| ≤
          C * X ^ (1 - δ / 2) := by
  intro δ
  have h1_mem : 1 ∈ Icc 1 (q - 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hb1 := hb 1 h1_mem
  have hδ_pos : 0 < δ := mrMobiusExp_pos hb1.hM_max hb1.hδ₁_pos hb1.hδ₂_pos hb1.hΔ₀_pos
  have hδ_le_4 : δ ≤ 1 / 4 := by
    have h1 : δ ≤ type1Exp M_max δ₁ δ₂ Δ₀ / 4 := min_le_left _ _
    have h2 : type1Exp M_max δ₁ δ₂ Δ₀ ≤ 1 / 4 := type1Exp_le_quarter hb1
    linarith
  refine ⟨hδ_pos, ?_⟩
  have hex : ∀ h ∈ Icc 1 (q - 1), ∃ C_h > 0, ∀ (X : ℝ), 2 ≤ X → ∀ (α : ℝ),
      ‖∑ n ∈ range (Nat.ceil X), (ArithmeticFunction.vonMangoldt n : ℂ) *
          ePhase (((h : ℝ) / (q : ℝ)) * (mrSum0 m_seq n : ℝ) + α * (n : ℝ))‖ ≤ C_h * X ^ (1 - δ) := by
    intro h hh
    obtain ⟨_, C_h, hC_h_pos, h_h⟩ := thm_mr_mobius_pnt (hb h hh)
    exact ⟨C_h, hC_h_pos, fun X hX α => (h_h X hX α).2⟩
  choose C_fn hC_fn_pos hC_fn using hex
  set C_max : ℝ := ∑ h ∈ (Icc 1 (q - 1)).attach, C_fn h.1 h.2 + 1
  have hC_max_pos : 0 < C_max := by
    have hnn : 0 ≤ ∑ h ∈ (Icc 1 (q - 1)).attach, C_fn h.1 h.2 :=
      Finset.sum_nonneg fun h _ => (hC_fn_pos h.1 h.2).le
    linarith
  have hC_unif : ∀ h ∈ Icc 1 (q - 1), ∀ (X : ℝ), 2 ≤ X → ∀ (α : ℝ),
      ‖∑ n ∈ range (Nat.ceil X), (ArithmeticFunction.vonMangoldt n : ℂ) *
          ePhase (((h : ℝ) / (q : ℝ)) * (mrSum0 m_seq n : ℝ) + α * (n : ℝ))‖ ≤ C_max * X ^ (1 - δ) := by
    intro h hh X hX α
    have hle : C_fn h hh ≤ C_max := by
      have hmem : (⟨h, hh⟩ : {x // x ∈ Icc 1 (q - 1)}) ∈ (Icc 1 (q - 1)).attach := mem_attach _ _
      have hsingle : C_fn h hh ≤ ∑ x ∈ (Icc 1 (q - 1)).attach, C_fn x.1 x.2 :=
        Finset.single_le_sum (fun x _ => (hC_fn_pos x.1 x.2).le) hmem
      linarith
    exact le_trans (hC_fn h hh X hX α) (mul_le_mul_of_nonneg_right hle (by positivity))
  obtain ⟨C_log, hC_log_pos, hC_log⟩ := rpow_log_absorb (ε := 1 / 4) (k := 2) (by norm_num) (by norm_num)
  set C_final : ℝ := (2 / Real.log 2) * (C_max + 40 * (C_log + 1))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C_final, by positivity, ?_⟩
  intro X hX c
  have hX_pos : 0 < X := by linarith
  set N_top := Nat.ceil X
  have hN_top_ge2 : 2 ≤ N_top := by exact_mod_cast le_trans hX (Nat.le_ceil X)
  have hN_top_le : (N_top : ℝ) ≤ 2 * X := by linarith [Nat.ceil_lt_add_one hX_pos.le]
  have hdisc : ∀ (r : ℕ), 1 ≤ r → ∀ (a₀ : ℕ),
      |(((range N_top).filter (fun p => p.Prime ∧ p % r = a₀ % r ∧ mrSum0 m_seq p % q = c % q)).card : ℝ) -
        (((range N_top).filter (fun p => p.Prime ∧ p % r = a₀ % r)).card : ℝ) / (q : ℝ)| ≤
        C_final * X ^ (1 - δ) := by
    intro r hr a₀
    have hrew : (((((range N_top).filter (fun p => p.Prime ∧ p % r = a₀ % r ∧ mrSum0 m_seq p % q = c % q)).card : ℝ) -
        (((range N_top).filter (fun p => p.Prime ∧ p % r = a₀ % r)).card : ℝ) / (q : ℝ) : ℝ) : ℂ) =
        (1 / (q : ℂ)) * ∑ h ∈ Icc 1 (q - 1),
          ePhase (-(h : ℝ) * (c : ℝ) / (q : ℝ)) *
          ((1 / (r : ℂ)) * ∑ b ∈ range r,
            ePhase (-(b : ℝ) * (a₀ : ℝ) / (r : ℝ)) *
            ∑ p ∈ (range N_top).filter Nat.Prime,
              ePhase (((h : ℝ) / (q : ℝ)) * (mrSum0 m_seq p : ℝ) + ((b : ℝ) / (r : ℝ)) * (p : ℝ))) := by
      have hL1 : ((((range N_top).filter (fun p => p.Prime ∧ p % r = a₀ % r ∧ mrSum0 m_seq p % q = c % q)).card : ℝ) : ℂ) =
          ∑ p ∈ (range N_top).filter Nat.Prime,
            (if p % r = a₀ % r then (1 : ℂ) else 0) * (if mrSum0 m_seq p % q = c % q then (1 : ℂ) else 0) := by
        have hflt : ((range N_top).filter Nat.Prime).filter (fun p => p % r = a₀ % r ∧ mrSum0 m_seq p % q = c % q) =
            (range N_top).filter (fun p => p.Prime ∧ p % r = a₀ % r ∧ mrSum0 m_seq p % q = c % q) := by
          ext p; simp only [mem_filter]; tauto
        have hsum : ∑ p ∈ (range N_top).filter Nat.Prime,
              (if p % r = a₀ % r then (1 : ℂ) else 0) * (if mrSum0 m_seq p % q = c % q then (1 : ℂ) else 0) =
            ∑ _p ∈ ((range N_top).filter Nat.Prime).filter (fun p => p % r = a₀ % r ∧ mrSum0 m_seq p % q = c % q), (1 : ℂ) := by
          symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => by
            by_cases h1 : p % r = a₀ % r <;> by_cases h2 : mrSum0 m_seq p % q = c % q <;> simp [h1, h2]
        rw [hsum, hflt]; simp
      have hL2 : (((((range N_top).filter (fun p => p.Prime ∧ p % r = a₀ % r)).card : ℝ) / (q : ℝ) : ℝ) : ℂ) =
          ∑ p ∈ (range N_top).filter Nat.Prime,
            (if p % r = a₀ % r then (1 : ℂ) else 0) * (1 / (q : ℂ)) := by
        have hsum : ∑ p ∈ (range N_top).filter Nat.Prime, (if p % r = a₀ % r then (1 : ℂ) else 0) * (1 / (q : ℂ)) =
            (∑ _p ∈ ((range N_top).filter Nat.Prime).filter (fun p => p % r = a₀ % r), (1 : ℂ)) * (1 / (q : ℂ)) := by
          rw [← Finset.sum_mul]; refine congrArg (· * (1 / (q : ℂ))) ?_
          symm; rw [Finset.sum_filter]
        have hflt : ((range N_top).filter Nat.Prime).filter (fun p => p % r = a₀ % r) =
            (range N_top).filter (fun p => p.Prime ∧ p % r = a₀ % r) := by
          ext p; simp only [mem_filter]; tauto
        rw [hsum, hflt]; simp [div_eq_mul_inv]
      rw [Complex.ofReal_sub, hL1, hL2, ← Finset.sum_sub_distrib]
      have hterm : ∀ p ∈ (range N_top).filter Nat.Prime,
          (if p % r = a₀ % r then (1 : ℂ) else 0) * (if mrSum0 m_seq p % q = c % q then (1 : ℂ) else 0) -
          (if p % r = a₀ % r then (1 : ℂ) else 0) * (1 / (q : ℂ)) =
          (1 / (q : ℂ)) * ∑ h ∈ Icc 1 (q - 1),
            ePhase (-(h : ℝ) * (c : ℝ) / (q : ℝ)) *
            ((1 / (r : ℂ)) * ∑ b ∈ range r,
              ePhase (-(b : ℝ) * (a₀ : ℝ) / (r : ℝ)) *
              ePhase (((h : ℝ) / (q : ℝ)) * (mrSum0 m_seq p : ℝ) + ((b : ℝ) / (r : ℝ)) * (p : ℝ))) := by
        intro p _
        rw [← mul_sub, sum_orthogonality_mod (by omega : 1 ≤ q) (mrSum0 m_seq p) c,
            sum_orthogonality_mod hr p a₀]
        have hrange_q : range q = insert 0 (Icc 1 (q - 1)) := by
          ext h; simp only [mem_range, mem_insert, mem_Icc]; omega
        rw [hrange_q, Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, zero_div, show ePhase 0 = 1 by simp [ePhase],
            mul_add, mul_one, add_sub_cancel_left]
        rw [← mul_assoc, mul_comm ((1 / (r : ℂ)) * _) (1 / (q : ℂ)), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        have hL : (1 / (r : ℂ)) * (∑ b ∈ range r, ePhase ((b : ℝ) * ((p : ℝ) - (a₀ : ℝ)) / (r : ℝ))) *
            ePhase ((h : ℝ) * ((mrSum0 m_seq p : ℝ) - (c : ℝ)) / (q : ℝ)) =
            (1 / (r : ℂ)) * ∑ b ∈ range r,
              ePhase ((b : ℝ) * ((p : ℝ) - (a₀ : ℝ)) / (r : ℝ)) *
                ePhase ((h : ℝ) * ((mrSum0 m_seq p : ℝ) - (c : ℝ)) / (q : ℝ)) := by
          rw [mul_assoc, Finset.sum_mul]
        have hR : ePhase (-(h : ℝ) * (c : ℝ) / (q : ℝ)) *
            ((1 / (r : ℂ)) * ∑ b ∈ range r,
              ePhase (-(b : ℝ) * (a₀ : ℝ) / (r : ℝ)) *
              ePhase (((h : ℝ) / (q : ℝ)) * (mrSum0 m_seq p : ℝ) + ((b : ℝ) / (r : ℝ)) * (p : ℝ))) =
            (1 / (r : ℂ)) * ∑ b ∈ range r,
              ePhase (-(h : ℝ) * (c : ℝ) / (q : ℝ)) *
                (ePhase (-(b : ℝ) * (a₀ : ℝ) / (r : ℝ)) *
                ePhase (((h : ℝ) / (q : ℝ)) * (mrSum0 m_seq p : ℝ) + ((b : ℝ) / (r : ℝ)) * (p : ℝ))) := by
          rw [← mul_assoc, mul_comm (ePhase (-(h : ℝ) * (c : ℝ) / (q : ℝ))) (1 / (r : ℂ)),
              mul_assoc, Finset.mul_sum]
        rw [hL, hR]; congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← ePhase_add, ← ePhase_add, ← ePhase_add]
        congr 1; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      congr 2
      refine Finset.sum_congr rfl fun b _ => by rw [← Finset.mul_sum]
    have hnorm_eq : |(((range N_top).filter (fun p => p.Prime ∧ p % r = a₀ % r ∧ mrSum0 m_seq p % q = c % q)).card : ℝ) -
        (((range N_top).filter (fun p => p.Prime ∧ p % r = a₀ % r)).card : ℝ) / (q : ℝ)| =
        ‖(((((range N_top).filter (fun p => p.Prime ∧ p % r = a₀ % r ∧ mrSum0 m_seq p % q = c % q)).card : ℝ) -
          (((range N_top).filter (fun p => p.Prime ∧ p % r = a₀ % r)).card : ℝ) / (q : ℝ) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, hrew]
    have hprime_bd : ∀ h ∈ Icc 1 (q - 1), ∀ b ∈ range r,
        ‖∑ p ∈ (range N_top).filter Nat.Prime,
          ePhase (((h : ℝ) / (q : ℝ)) * (mrSum0 m_seq p : ℝ) + ((b : ℝ) / (r : ℝ)) * (p : ℝ))‖ ≤
        C_final * X ^ (1 - δ) := by
      intro h hh b _
      have hpref : ∀ M ≤ N_top,
          ‖∑ n ∈ range M, (ArithmeticFunction.vonMangoldt n : ℂ) *
            ePhase (((h : ℝ) / (q : ℝ)) * (mrSum0 m_seq n : ℝ) + ((b : ℝ) / (r : ℝ)) * (n : ℝ))‖ ≤
          C_max * X ^ (1 - δ) := by
        intro M hMN
        by_cases hM2 : 2 ≤ M
        · by_cases hMeq : M = N_top
          · subst hMeq; exact hC_unif h hh X hX ((b : ℝ) / (r : ℝ))
          · have hM_lt_X : (M : ℝ) < X := Nat.lt_ceil.mp (by omega)
            have h1 := hC_unif h hh (M : ℝ) (by exact_mod_cast hM2) ((b : ℝ) / (r : ℝ))
            rw [Nat.ceil_natCast M] at h1
            have hpow : (M : ℝ) ^ (1 - δ) ≤ X ^ (1 - δ) := Real.rpow_le_rpow (Nat.cast_nonneg M) hM_lt_X.le (by linarith)
            exact le_trans h1 (mul_le_mul_of_nonneg_left hpow hC_max_pos.le)
        · push Not at hM2
          have h0 : ∑ n ∈ range M, (ArithmeticFunction.vonMangoldt n : ℂ) *
              ePhase (((h : ℝ) / (q : ℝ)) * (mrSum0 m_seq n : ℝ) + ((b : ℝ) / (r : ℝ)) * (n : ℝ)) = 0 := by
            interval_cases M <;> simp
          rw [h0, norm_zero]; positivity
      have habel := abel_sum_primes_from_vonMangoldt hN_top_ge2 (by positivity)
        (fun n => ePhase (((h : ℝ) / (q : ℝ)) * (mrSum0 m_seq n : ℝ) + ((b : ℝ) / (r : ℝ)) * (n : ℝ)))
        (fun _ => (ePhase_norm _).le) hpref
      have hpp_X : 4 * Real.sqrt (N_top : ℝ) * (Real.log (N_top : ℝ)) ^ 2 ≤ 32 * (C_log + 1) * X ^ (1 - δ) := by
        have hsqrt_le : Real.sqrt (N_top : ℝ) ≤ 2 * X ^ (1 / 2 : ℝ) := by
          have h1 : Real.sqrt (N_top : ℝ) ≤ Real.sqrt (2 * X) := Real.sqrt_le_sqrt hN_top_le
          have h2 : Real.sqrt (2 * X) ≤ 2 * X ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) hX_pos.le]
            have h2_le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
              calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
            exact mul_le_mul_of_nonneg_right h2_le (by positivity)
          linarith
        have hlog_le : (Real.log (N_top : ℝ)) ^ 2 ≤ 4 * (C_log + 1) * X ^ (1 / 4 : ℝ) := by
          have hl1 : Real.log (N_top : ℝ) ≤ 2 * Real.log X := by
            have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < N_top)) hN_top_le
            rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
            have hlog2_le : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
            linarith
          have hsq : (Real.log (N_top : ℝ)) ^ 2 ≤ 4 * (Real.log X) ^ 2 := by
            have := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N_top))) hl1 2
            linarith [show (2 * Real.log X) ^ 2 = 4 * (Real.log X) ^ 2 by ring]
          have hcl : (Real.log X) ^ 2 ≤ C_log * X ^ (1 / 4 : ℝ) := by
            rw [show (Real.log X) ^ 2 = (Real.log X) ^ (2 : ℝ) by norm_cast]; exact hC_log X hX
          have hnn : 0 ≤ X ^ (1 / 4 : ℝ) := by positivity
          have h4 := mul_le_mul_of_nonneg_right (show 4 * C_log ≤ 4 * (C_log + 1) by linarith) hnn
          linarith
        have hX_comb : X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ) ≤ X ^ (1 - δ) := by
          rw [← Real.rpow_add hX_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        calc 4 * Real.sqrt (N_top : ℝ) * (Real.log (N_top : ℝ)) ^ 2
            ≤ 4 * (2 * X ^ (1 / 2 : ℝ)) * (4 * (C_log + 1) * X ^ (1 / 4 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hlog_le (sq_nonneg _) (by positivity)
          _ = 32 * (C_log + 1) * (X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ)) := by ring
          _ ≤ 32 * (C_log + 1) * X ^ (1 - δ) := mul_le_mul_of_nonneg_left hX_comb (by positivity)
      have hC_ge : (1 / Real.log 2) * (C_max + 32 * (C_log + 1)) ≤ C_final := by
        dsimp [C_final]
        have h1 : (1 / Real.log 2) ≤ (2 / Real.log 2) := by rw [div_le_div_iff_of_pos_right hlog2_pos]; norm_num
        have h2 : C_max + 32 * (C_log + 1) ≤ C_max + 40 * (C_log + 1) := by linarith
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      calc _ ≤ (1 / Real.log 2) * (C_max * X ^ (1 - δ) + 32 * (C_log + 1) * X ^ (1 - δ)) :=
            le_trans habel (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpp_X) (by positivity))
        _ = (1 / Real.log 2) * (C_max + 32 * (C_log + 1)) * X ^ (1 - δ) := by ring
        _ ≤ C_final * X ^ (1 - δ) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
    -- Triangle inequality over h ∈ Icc 1 (q - 1) and b ∈ range r
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    calc (1 / (q : ℝ)) * ‖∑ h ∈ Icc 1 (q - 1), ePhase (-(h : ℝ) * (c : ℝ) / (q : ℝ)) *
            ((1 / (r : ℂ)) * ∑ b ∈ range r, ePhase (-(b : ℝ) * (a₀ : ℝ) / (r : ℝ)) *
              ∑ p ∈ (range N_top).filter Nat.Prime,
                ePhase (((h : ℝ) / (q : ℝ)) * (mrSum0 m_seq p : ℝ) + ((b : ℝ) / (r : ℝ)) * (p : ℝ)))‖
        ≤ (1 / (q : ℝ)) * ∑ h ∈ Icc 1 (q - 1), (C_final * X ^ (1 - δ)) := by
          refine mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun h hh => ?_)) (by positivity)
          rw [norm_mul, ePhase_norm, one_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast]
          calc (1 / (r : ℝ)) * ‖∑ b ∈ range r, ePhase (-(b : ℝ) * (a₀ : ℝ) / (r : ℝ)) *
                  ∑ p ∈ (range N_top).filter Nat.Prime,
                    ePhase (((h : ℝ) / (q : ℝ)) * (mrSum0 m_seq p : ℝ) + ((b : ℝ) / (r : ℝ)) * (p : ℝ))‖
              ≤ (1 / (r : ℝ)) * ∑ b ∈ range r, (C_final * X ^ (1 - δ)) := by
                refine mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b hb => ?_)) (by positivity)
                rw [norm_mul, ePhase_norm, one_mul]
                exact hprime_bd h hh b hb
            _ = C_final * X ^ (1 - δ) := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
                field_simp [hr_pos.ne']
      _ = (((q - 1 : ℕ) : ℝ) / (q : ℝ)) * (C_final * X ^ (1 - δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show q - 1 + 1 - 1 = q - 1 by omega]; ring
      _ ≤ 1 * (C_final * X ^ (1 - δ)) := by
          have hfrac : ((q - 1 : ℕ) : ℝ) / (q : ℝ) ≤ 1 := by
            rw [div_le_one hq_pos]; exact_mod_cast (by omega : q - 1 ≤ q)
          exact mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = C_final * X ^ (1 - δ) := one_mul _
  constructor
  · -- Part (i): set r = 1, a₀ = 0
    have h1 := hdisc 1 le_rfl 0
    have hf1 : (range N_top).filter (fun p => p.Prime ∧ p % 1 = 0 % 1 ∧ mrSum0 m_seq p % q = c % q) =
        (range N_top).filter (fun p => p.Prime ∧ mrSum0 m_seq p % q = c % q) := by
      ext p; simp [Nat.mod_one]
    have hf2 : (range N_top).filter (fun p => p.Prime ∧ p % 1 = 0 % 1) =
        (range N_top).filter Nat.Prime := by
      ext p; simp [Nat.mod_one]
    simpa [hf1, hf2] using h1
  · -- Part (ii): sum hdisc over r ∈ Icc 1 ⌊X^(δ/2)⌋
    intro a
    calc ∑ r ∈ Icc 1 (Nat.floor (X ^ (δ / 2))),
          |(((range N_top).filter (fun p => p.Prime ∧ p % r = a r % r ∧ mrSum0 m_seq p % q = c % q)).card : ℝ) -
            (((range N_top).filter (fun p => p.Prime ∧ p % r = a r % r)).card : ℝ) / (q : ℝ)|
        ≤ ∑ _r ∈ Icc 1 (Nat.floor (X ^ (δ / 2))), (C_final * X ^ (1 - δ)) :=
          Finset.sum_le_sum fun r hr => hdisc r (mem_Icc.mp hr).1 (a r)
      _ = ((Nat.floor (X ^ (δ / 2)) : ℕ) : ℝ) * (C_final * X ^ (1 - δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ X ^ (δ / 2) * (C_final * X ^ (1 - δ)) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
      _ = C_final * (X ^ (δ / 2) * X ^ (1 - δ)) := by ring
      _ = C_final * X ^ (1 - δ / 2) := by
          rw [← Real.rpow_add hX_pos, show δ / 2 + (1 - δ) = 1 - δ / 2 by ring]

#print axioms thm_mr_mobius_pnt
#print axioms cor_mr_pnt_bv

end DigitSums.D14W26PNT
