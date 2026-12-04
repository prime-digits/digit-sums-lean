/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L051 Part 3 (Paper D14 / P17 `sarnak_numeration_and_cantor_divisors.tex`,
Section `sec:mr_powersaving`):
- `thm_mr_mobius_pnt` (`thm:mr_mobius_pnt`): Power-saving linear-phase Möbius and von Mangoldt
  bounds for balanced mixed-radix systems, proved 100% unconditionally via the elementary Vaughan
  identities for `μ` and `Λ` (Iwaniec–Kowalski 2004, Prop. 13.4), `prop_mr_type1`, and
  `prop_mr_type2`. Explicit power-saving exponent `mrMobiusExp M_max δ₁ δ₂ Δ₀ > 0` (existential
  implied constant).
- `cor_mr_pnt_bv` (`cor:mr_pnt_bv`): Mixed-radix prime number theorem in residue classes and
  unfactored Bombieri–Vinogradov estimate at level `Q = X^(δ/2)`, proved 100% unconditionally
  via character orthogonality and Abel summation.
-/
import Mathlib
import DigitSums.D14MixedRadix
import DigitSums.D14TwoMultU2
import DigitSums.D14W26LemmasV2
import DigitSums.D14W26MobiusV2

set_option autoImplicit false

namespace DigitSums.D14W26Type2Hyp

open Finset Complex Real ArithmeticFunction
open DigitSums.D14MixedRadix
open DigitSums.D14TwoMultU2
open DigitSums.D14W26Lemmas
open DigitSums.D14W26Mobius

/-! ## 1. Elementary Divisor-Moment Bounds -/

/-- Submultiplicativity of the divisor count: `τ(a * b) ≤ τ(a) * τ(b)`. -/
lemma card_divisors_mul_le (a b : ℕ) :
    (Nat.divisors (a * b)).card ≤ (Nat.divisors a).card * (Nat.divisors b).card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hsub : Nat.divisors (a * b) ⊆ (Nat.divisors a ×ˢ Nat.divisors b).image (fun p => p.1 * p.2) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    set d₁ := Nat.gcd d a
    have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
    have hd₁_dvd_d : d₁ ∣ d := Nat.gcd_dvd_left d a
    have hd₁_dvd_a : d₁ ∣ a := Nat.gcd_dvd_right d a
    set d₂ := d / d₁
    have hd_eq : d₁ * d₂ = d := Nat.mul_div_cancel' hd₁_dvd_d
    have hcop : Nat.Coprime d₂ (a / d₁) := by
      have := Nat.coprime_div_gcd_div_gcd hd₁_pos
      simpa [d₁, d₂] using this
    have hd₂_dvd_b : d₂ ∣ b := by
      have h1 : d₁ * d₂ ∣ d₁ * ((a / d₁) * b) := by
        rw [← mul_assoc, Nat.mul_div_cancel' hd₁_dvd_a, hd_eq]; exact hd.1
      have h2 : d₂ ∣ (a / d₁) * b := (Nat.mul_dvd_mul_iff_left hd₁_pos).mp h1
      exact hcop.dvd_of_dvd_mul_left h2
    exact mem_image.mpr ⟨(d₁, d₂), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁_dvd_a, ha⟩,
      Nat.mem_divisors.mpr ⟨hd₂_dvd_b, hb⟩⟩, hd_eq⟩
  exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by rw [Finset.card_product]))

/-- Weighted divisor-moment bound: for `N ≥ 1` and any `k : ℕ`,
`∑ n ∈ Icc 1 N, (τ(n) : ℝ) ^ k / (n : ℝ) ≤ (1 + log N) ^ (2 ^ k)`. -/
lemma sum_divisors_pow_div_le {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ∑ n ∈ Icc 1 N, ((Nat.divisors n).card : ℝ) ^ k / (n : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ (2 ^ k) := by
  induction k with
  | zero =>
    simpa using harmonic_le_one_add_log hN
  | succ k ih =>
    have hstep : ∑ n ∈ Icc 1 N, ((Nat.divisors n).card : ℝ) ^ (k + 1) / (n : ℝ) ≤
        (∑ a ∈ Icc 1 N, ((Nat.divisors a).card : ℝ) ^ k / (a : ℝ)) *
        (∑ b ∈ Icc 1 N, ((Nat.divisors b).card : ℝ) ^ k / (b : ℝ)) := by
      have h1 : ∀ n ∈ Icc 1 N, ((Nat.divisors n).card : ℝ) ^ (k + 1) / (n : ℝ) =
          ∑ a ∈ Icc 1 N, if a ∣ n then ((Nat.divisors n).card : ℝ) ^ k / (n : ℝ) else 0 := by
        intro n hn
        have hn1 := (mem_Icc.mp hn).1; have hn2 := (mem_Icc.mp hn).2
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hflt : (Icc 1 N).filter (fun a => a ∣ n) = Nat.divisors n := by
          ext a; simp only [mem_filter, mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
          · rintro ⟨h, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos h hn1, le_trans (Nat.le_of_dvd hn1 h) hn2⟩, h⟩
        rw [hflt]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha_pos : 0 < a := (mem_Icc.mp ha).1
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hinj : ∑ n ∈ (Icc 1 N).filter (fun n => a ∣ n), ((Nat.divisors n).card : ℝ) ^ k / (n : ℝ) =
          ∑ b ∈ ((Icc 1 N).filter (fun n => a ∣ n)).image (fun n => n / a),
            ((Nat.divisors (a * b)).card : ℝ) ^ k / ((a * b : ℕ) : ℝ) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun n hn => by rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]
        · intro x hx y hy heq
          have hx' := Nat.mul_div_cancel' (mem_filter.mp hx).2
          have hy' := Nat.mul_div_cancel' (mem_filter.mp hy).2
          dsimp only at heq; rw [← hx', ← hy', heq]
      rw [hinj]
      calc ∑ b ∈ ((Icc 1 N).filter (fun n => a ∣ n)).image (fun n => n / a),
              ((Nat.divisors (a * b)).card : ℝ) ^ k / ((a * b : ℕ) : ℝ)
          ≤ ∑ b ∈ ((Icc 1 N).filter (fun n => a ∣ n)).image (fun n => n / a),
              (((Nat.divisors a).card : ℝ) ^ k / (a : ℝ)) * (((Nat.divisors b).card : ℝ) ^ k / (b : ℝ)) := by
            refine Finset.sum_le_sum fun b _ => ?_
            have hmul : ((Nat.divisors (a * b)).card : ℝ) ^ k ≤
                ((Nat.divisors a).card : ℝ) ^ k * ((Nat.divisors b).card : ℝ) ^ k := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_divisors_mul_le a b) k
            rw [Nat.cast_mul, div_mul_div_comm]
            exact div_le_div_of_nonneg_right hmul (by positivity)
        _ ≤ ∑ b ∈ Icc 1 N, (((Nat.divisors a).card : ℝ) ^ k / (a : ℝ)) * (((Nat.divisors b).card : ℝ) ^ k / (b : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro b hb; rcases mem_image.mp hb with ⟨n, hn, rfl⟩
            have hnI := mem_Icc.mp (mem_filter.mp hn).1
            exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hnI.1 (mem_filter.mp hn).2) ha_pos,
              le_trans (Nat.div_le_self n a) hnI.2⟩
    calc ∑ n ∈ Icc 1 N, ((Nat.divisors n).card : ℝ) ^ (k + 1) / (n : ℝ)
        ≤ (1 + Real.log (N : ℝ)) ^ (2 ^ k) * (1 + Real.log (N : ℝ)) ^ (2 ^ k) :=
          le_trans hstep (mul_le_mul ih ih (Finset.sum_nonneg fun _ _ => by positivity) (by
            have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN); positivity))
      _ = (1 + Real.log (N : ℝ)) ^ (2 ^ (k + 1)) := by
          rw [← pow_add, pow_succ, mul_two]

/-- Unweighted divisor-moment bound: for `N ≥ 1` and `k ≥ 1`,
`∑ n ∈ Icc 1 N, (τ(n) : ℝ) ^ k ≤ N * (1 + log N) ^ (2 ^ k)`. -/
lemma sum_divisors_pow_le {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ∑ n ∈ Icc 1 N, ((Nat.divisors n).card : ℝ) ^ k ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (2 ^ k) := by
  calc ∑ n ∈ Icc 1 N, ((Nat.divisors n).card : ℝ) ^ k
      ≤ ∑ n ∈ Icc 1 N, (N : ℝ) * (((Nat.divisors n).card : ℝ) ^ k / (n : ℝ)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
        have hn2 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (mem_Icc.mp hn).2
        rw [mul_div_assoc', le_div_iff₀ hn1, mul_comm (N : ℝ)]
        exact mul_le_mul_of_nonneg_left hn2 (by positivity)
    _ = (N : ℝ) * ∑ n ∈ Icc 1 N, ((Nat.divisors n).card : ℝ) ^ k / (n : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (2 ^ k) :=
        mul_le_mul_of_nonneg_left (sum_divisors_pow_div_le hN k) (Nat.cast_nonneg N)

/-! ## 2. Elementary Vaughan Identities for `μ` and `Λ` -/

/-- Truncated Möbius function `μ_U(d) = μ(d)` for `d ≤ U`, `0` otherwise. -/
noncomputable def muTrunc (U : ℕ) : ArithmeticFunction ℂ where
  toFun d := if d ≤ U then (ArithmeticFunction.moebius d : ℂ) else 0
  map_zero' := by simp

/-- Tail Möbius function `μ_gt(d) = μ(d)` for `d > U`, `0` otherwise. -/
noncomputable def muTail (U : ℕ) : ArithmeticFunction ℂ where
  toFun d := if U < d then (ArithmeticFunction.moebius d : ℂ) else 0
  map_zero' := by simp

/-- Truncated von Mangoldt function `Λ_U(d) = Λ(d)` for `d ≤ U`, `0` otherwise. -/
noncomputable def lamTrunc (U : ℕ) : ArithmeticFunction ℂ where
  toFun d := if d ≤ U then (ArithmeticFunction.vonMangoldt d : ℂ) else 0
  map_zero' := by simp

/-- Tail von Mangoldt function `Λ_gt(d) = Λ(d)` for `d > U`, `0` otherwise. -/
noncomputable def lamTail (U : ℕ) : ArithmeticFunction ℂ where
  toFun d := if U < d then (ArithmeticFunction.vonMangoldt d : ℂ) else 0
  map_zero' := by simp

/-- Coefficient `S_U(m) = ∑_{d ∣ m, d ≤ U} μ(d)` appearing in Vaughan's Type II sums. -/
noncomputable def vaughanS (U : ℕ) : ArithmeticFunction ℂ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * muTrunc U

/-- `card (Nat.divisorsAntidiagonal m) = card (Nat.divisors m)`. -/
lemma card_divisorsAntidiagonal_eq (m : ℕ) :
    (Nat.divisorsAntidiagonal m).card = (Nat.divisors m).card := by
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    exact Nat.mem_divisors.mpr ⟨⟨x.2, hx.1.symm⟩, hx.2⟩
  · intro x hx y hy hxy
    rw [Nat.mem_divisorsAntidiagonal] at hx hy
    have hne : x.1 ≠ 0 := by intro h0; rw [h0, zero_mul] at hx; exact hx.2 hx.1.symm
    have h2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) (by rw [hx.1, ← hy.1, hxy])
    exact Prod.ext hxy h2
  · intro d hd
    rw [Nat.mem_divisors] at hd
    exact ⟨(d, m / d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hd.1, hd.2⟩, rfl⟩

/-- `‖(μ k : ℂ)‖ ≤ 1`. -/
lemma moebius_norm_le_one (k : ℕ) : ‖(ArithmeticFunction.moebius k : ℂ)‖ ≤ 1 := by
  by_cases hsq : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp

lemma vaughanS_apply_le {U m : ℕ} (hm1 : 1 ≤ m) (hmU : m ≤ U) :
    vaughanS U m = if m = 1 then 1 else 0 := by
  rw [vaughanS, ArithmeticFunction.mul_apply]
  have h1 : ∑ x ∈ Nat.divisorsAntidiagonal m,
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.1 * muTrunc U x.2 =
      ∑ x ∈ Nat.divisorsAntidiagonal m,
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.1 * (ArithmeticFunction.moebius x.2 : ℂ) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx_le : x.2 ≤ m := by
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hx1 : 1 ≤ x.1 := Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul] at hmul; omega)
      nlinarith
    have hxU : x.2 ≤ U := le_trans hx_le hmU
    simp [muTrunc, hxU]
  rw [h1]
  have h2 : ∑ x ∈ Nat.divisorsAntidiagonal m,
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.1 * (ArithmeticFunction.moebius x.2 : ℂ) =
      (((ArithmeticFunction.zeta * ArithmeticFunction.moebius : ArithmeticFunction ℤ) m : ℤ) : ℂ) := by
    rw [ArithmeticFunction.mul_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : x.1 ≠ 0 := by
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
      intro h0; rw [h0, zero_mul] at hmul; omega
    simp [ArithmeticFunction.zeta_apply, hne]
  rw [h2, mul_comm, ArithmeticFunction.moebius_mul_coe_zeta]
  split_ifs with h
  · subst h; simp
  · simp [h]

lemma vaughanS_norm_le (U m : ℕ) : ‖vaughanS U m‖ ≤ ((Nat.divisors m).card : ℝ) := by
  rw [vaughanS, ArithmeticFunction.mul_apply]
  calc ‖∑ x ∈ Nat.divisorsAntidiagonal m, (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.1 * muTrunc U x.2‖
      ≤ ∑ x ∈ Nat.divisorsAntidiagonal m, ‖(ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.1 * muTrunc U x.2‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _x ∈ Nat.divisorsAntidiagonal m, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul]
        have h1 : ‖(ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.1‖ ≤ 1 := by
          by_cases hx : x.1 = 0 <;> simp [ArithmeticFunction.zeta_apply, hx]
        have h2 : ‖muTrunc U x.2‖ ≤ 1 := by
          dsimp [muTrunc]; split_ifs
          · exact moebius_norm_le_one x.2
          · simp
        nlinarith [norm_nonneg ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.1), norm_nonneg (muTrunc U x.2)]
    _ = ((Nat.divisorsAntidiagonal m).card : ℝ) := by simp
    _ = ((Nat.divisors m).card : ℝ) := by rw [card_divisorsAntidiagonal_eq]

lemma muTrunc_sq_support {U d : ℕ} (hd : U ^ 2 < d) : (muTrunc U * muTrunc U) d = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases h1 : x.1 ≤ U
  · have h2 : ¬(x.2 ≤ U) := by intro h2; have : x.1 * x.2 ≤ U * U := Nat.mul_le_mul h1 h2; nlinarith
    simp [muTrunc, h2]
  · simp [muTrunc, h1]

lemma muTrunc_sq_norm_le (U d : ℕ) : ‖(muTrunc U * muTrunc U) d‖ ≤ ((Nat.divisors d).card : ℝ) := by
  rw [ArithmeticFunction.mul_apply]
  have hmu1 : ∀ k, ‖muTrunc U k‖ ≤ 1 := fun k => by
    dsimp [muTrunc]; split_ifs
    · exact moebius_norm_le_one k
    · simp
  calc _ ≤ ∑ x ∈ Nat.divisorsAntidiagonal d, ‖muTrunc U x.1 * muTrunc U x.2‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ Nat.divisorsAntidiagonal d, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
        rw [norm_mul]
        nlinarith [hmu1 x.1, hmu1 x.2, norm_nonneg (muTrunc U x.1), norm_nonneg (muTrunc U x.2)]
    _ = ((Nat.divisors d).card : ℝ) := by simp [card_divisorsAntidiagonal_eq]

/-- Elementary Vaughan identity for Möbius: for `n > U ≥ 1`,
`μ(n) = - ∑_{d ∣ n, d ≤ U^2} (μ_U * μ_U)(d) - ∑_{m k = n, m > U, k > U} S_U(m) * μ(k)`. -/
lemma moebius_vaughan_decomp {U n : ℕ} (hU : 1 ≤ U) (hn : U < n) :
    (ArithmeticFunction.moebius n : ℂ) =
      -(∑ x ∈ Nat.divisorsAntidiagonal n, (muTrunc U * muTrunc U) x.1) -
      ∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
        vaughanS U x.1 * (ArithmeticFunction.moebius x.2 : ℂ) := by
  set μC : ArithmeticFunction ℂ :=
    ⟨fun k => (ArithmeticFunction.moebius k : ℂ), by simp⟩
  have hsplit : μC = muTrunc U + muTail U := by
    ext k; change μC k = muTrunc U k + muTail U k
    dsimp [μC, muTrunc, muTail]
    split_ifs <;> first | omega | simp
  have hzeta_mu : (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * μC = 1 := by
    ext k
    have h1 : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * μC) k =
        (((ArithmeticFunction.zeta * ArithmeticFunction.moebius : ArithmeticFunction ℤ) k : ℤ) : ℂ) := by
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Int.cast_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : x.1 ≠ 0 := by
        have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
        intro h0; rw [h0, zero_mul] at hmul; have := (Nat.mem_divisorsAntidiagonal.mp hx).2; omega
      simp [ArithmeticFunction.zeta_apply, hne, μC]
    rw [h1, mul_comm, ArithmeticFunction.moebius_mul_coe_zeta]
    by_cases hk : k = 1
    · subst hk; simp
    · simp [hk]
  -- (vaughanS U * muTail U) n = (muTrunc U) n - (zeta * (muTrunc U * muTrunc U)) n
  have hconv : vaughanS U * muTail U = muTrunc U - (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * (muTrunc U * muTrunc U) := by
    have htail : muTail U = μC - muTrunc U := by rw [hsplit, add_sub_cancel_left]
    rw [htail, mul_sub]
    dsimp [vaughanS]
    have h1 : (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * muTrunc U * μC = muTrunc U := by
      rw [mul_assoc, mul_comm (muTrunc U) μC, ← mul_assoc, hzeta_mu, one_mul]
    rw [h1, mul_assoc]
  have hconv_n : (vaughanS U * muTail U) n =
      muTrunc U n - ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * (muTrunc U * muTrunc U)) n :=
    congrArg (fun f : ArithmeticFunction ℂ => f n) hconv
  have hmuU_n : muTrunc U n = 0 := by dsimp [muTrunc]; split_ifs <;> [omega; rfl]
  rw [hmuU_n, zero_sub] at hconv_n
  -- Expand LHS: (vaughanS U * muTail U) n = μ(n) + ∑_{m > U, k > U} S_U(m) * μ(k)
  have hlhs : (vaughanS U * muTail U) n = (ArithmeticFunction.moebius n : ℂ) +
      ∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
        vaughanS U x.1 * (ArithmeticFunction.moebius x.2 : ℂ) := by
    rw [ArithmeticFunction.mul_apply]
    have h1 := (Finset.sum_filter_add_sum_filter_not (Nat.divisorsAntidiagonal n) (fun x => x.1 = 1)
      (fun x => vaughanS U x.1 * muTail U x.2)).symm
    rw [h1]
    have hflt1 : (Nat.divisorsAntidiagonal n).filter (fun x => x.1 = 1) = {(1, n)} := by
      ext ⟨a, b⟩; simp only [mem_filter, Nat.mem_divisorsAntidiagonal, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hab, _⟩, rfl⟩; exact ⟨rfl, by omega⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨by omega, by omega⟩, rfl⟩
    rw [hflt1, Finset.sum_singleton]
    have hS1 : vaughanS U 1 = 1 := by simpa using vaughanS_apply_le (U := U) (m := 1) le_rfl hU
    have htail_n : muTail U n = (ArithmeticFunction.moebius n : ℂ) := by dsimp [muTail]; simp [hn]
    rw [hS1, one_mul, htail_n]
    congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hne := (Nat.mem_divisorsAntidiagonal.mp hx).2
    have hx1_pos : 1 ≤ x.1 := Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul] at hmul; omega)
    by_cases h1eq : x.1 = 1
    · simp [h1eq]; omega
    · by_cases hx1U : x.1 ≤ U
      · have hS0 : vaughanS U x.1 = 0 := by simpa [h1eq] using vaughanS_apply_le hx1_pos hx1U
        have : ¬(U < x.1 ∧ U < x.2) := by omega
        simp [h1eq, this, hS0]
      · by_cases hx2U : U < x.2
        · simp [h1eq, show U < x.1 by omega, hx2U, muTail]
        · simp [h1eq, hx2U, muTail]
  -- Expand RHS: ((zeta * (muTrunc U * muTrunc U)) n) = ∑ x ∈ divisorsAntidiagonal n, (muTrunc U * muTrunc U) x.1
  have hrhs : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * (muTrunc U * muTrunc U)) n =
      ∑ x ∈ Nat.divisorsAntidiagonal n, (muTrunc U * muTrunc U) x.1 := by
    rw [mul_comm, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hne := (Nat.mem_divisorsAntidiagonal.mp hx).2
    have hx2 : x.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
    simp [ArithmeticFunction.zeta_apply, hx2]
  rw [hlhs, hrhs] at hconv_n
  -- Rearrange μ(n) + T2 = - T1
  exact eq_sub_of_add_eq hconv_n

lemma lamTrunc_mul_muTrunc_support {U d : ℕ} (hd : U ^ 2 < d) : (lamTrunc U * muTrunc U) d = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases h1 : x.1 ≤ U
  · have h2 : ¬(x.2 ≤ U) := by intro h2; have : x.1 * x.2 ≤ U * U := Nat.mul_le_mul h1 h2; nlinarith
    simp [muTrunc, h2]
  · simp [lamTrunc, h1]

lemma lamTrunc_mul_muTrunc_norm_le (U d : ℕ) :
    ‖(lamTrunc U * muTrunc U) d‖ ≤ Real.log (2 * (d : ℝ)) := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
  rw [ArithmeticFunction.mul_apply]
  have hmu1 : ∀ k, ‖muTrunc U k‖ ≤ 1 := fun k => by
    dsimp [muTrunc]; split_ifs
    · exact moebius_norm_le_one k
    · simp
  have hlam : ∀ k, ‖lamTrunc U k‖ ≤ ArithmeticFunction.vonMangoldt k := fun k => by
    dsimp [lamTrunc]; split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    · rw [norm_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
  calc ‖∑ x ∈ Nat.divisorsAntidiagonal d, lamTrunc U x.1 * muTrunc U x.2‖
      ≤ ∑ x ∈ Nat.divisorsAntidiagonal d, ‖lamTrunc U x.1‖ * ‖muTrunc U x.2‖ :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => by rw [norm_mul])
    _ ≤ ∑ x ∈ Nat.divisorsAntidiagonal d, ArithmeticFunction.vonMangoldt x.1 :=
        Finset.sum_le_sum fun x _ => by
          have := mul_le_mul (hlam x.1) (hmu1 x.2) (norm_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
          linarith
    _ = ∑ k ∈ Nat.divisors d, ArithmeticFunction.vonMangoldt k := by
        rw [Nat.sum_divisorsAntidiagonal (f := fun a _ => ArithmeticFunction.vonMangoldt a)]
    _ = Real.log (d : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ Real.log (2 * (d : ℝ)) := Real.log_le_log (by exact_mod_cast hd1) (by
        have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith)

/-- Elementary Vaughan identity for von Mangoldt (`Iwaniec–Kowalski 2004, Prop. 13.4`):
for `n > U ≥ 1`,
`Λ(n) = ∑_{d k = n, d ≤ U} μ(d) * log k - ∑_{d k = n} (Λ_U * μ_U)(d) - ∑_{m k = n, m > U, k > U} S_U(m) * Λ(k)`. -/
lemma vonMangoldt_vaughan_decomp {U n : ℕ} (hU : 1 ≤ U) (hn : U < n) :
    (ArithmeticFunction.vonMangoldt n : ℂ) =
      (∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1 * (Real.log (x.2 : ℝ) : ℂ)) -
      (∑ x ∈ Nat.divisorsAntidiagonal n, (lamTrunc U * muTrunc U) x.1) -
      ∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
        vaughanS U x.1 * (ArithmeticFunction.vonMangoldt x.2 : ℂ) := by
  set μC : ArithmeticFunction ℂ := ⟨fun k => (ArithmeticFunction.moebius k : ℂ), by simp⟩
  set ΛC : ArithmeticFunction ℂ := ⟨fun k => (ArithmeticFunction.vonMangoldt k : ℂ), by simp⟩
  set logC : ArithmeticFunction ℂ := ⟨fun k => (Real.log (k : ℝ) : ℂ), by simp⟩
  have hsplit_mu : μC = muTrunc U + muTail U := by
    ext k; change μC k = muTrunc U k + muTail U k
    dsimp [μC, muTrunc, muTail]
    split_ifs <;> first | omega | simp
  have hsplit_lam : ΛC = lamTrunc U + lamTail U := by
    ext k; change ΛC k = lamTrunc U k + lamTail U k
    dsimp [ΛC, lamTrunc, lamTail]
    split_ifs <;> first | omega | simp
  have hzeta_mu : (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * μC = 1 := by
    ext k
    have h1 : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * μC) k =
        (((ArithmeticFunction.zeta * ArithmeticFunction.moebius : ArithmeticFunction ℤ) k : ℤ) : ℂ) := by
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Int.cast_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : x.1 ≠ 0 := by
        have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
        intro h0; rw [h0, zero_mul] at hmul; have := (Nat.mem_divisorsAntidiagonal.mp hx).2; omega
      simp [ArithmeticFunction.zeta_apply, hne, μC]
    rw [h1, mul_comm, ArithmeticFunction.moebius_mul_coe_zeta]
    by_cases hk : k = 1
    · subst hk; simp
    · simp [hk]
  have hlam_zeta : ΛC * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) = logC := by
    ext k
    by_cases hk : k = 0
    · subst hk; simp [logC]
    · rw [ArithmeticFunction.mul_apply]
      have h1 : ∑ x ∈ Nat.divisorsAntidiagonal k, ΛC x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.2 =
          ((∑ d ∈ Nat.divisors k, ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) := by
        rw [← Nat.sum_divisorsAntidiagonal (f := fun a _ => ArithmeticFunction.vonMangoldt a), Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x.2 ≠ 0 := by
          have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
          intro h0; rw [h0, mul_zero] at hmul; exact hk hmul.symm
        simp [ArithmeticFunction.zeta_apply, hne, ΛC]
      rw [h1, ArithmeticFunction.vonMangoldt_sum]; rfl
  have hlam_eq : ΛC = logC * μC := by
    rw [← hlam_zeta, mul_assoc, hzeta_mu, mul_one]
  -- Vaughan identity: ΛC = muTrunc U * logC + (lamTrunc U - (lamTrunc U * muTrunc U) * zeta) + (lamTail U - vaughanS U * lamTail U)
  have hident : ΛC = muTrunc U * logC + lamTrunc U - (lamTrunc U * muTrunc U) * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) +
      lamTail U - vaughanS U * lamTail U := by
    have h1 : (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * muTail U = 1 - vaughanS U := by
      have htail : muTail U = μC - muTrunc U := by rw [hsplit_mu, add_sub_cancel_left]
      rw [htail, mul_sub, hzeta_mu]; rfl
    have h2 : logC * muTail U = ΛC * (1 - vaughanS U) := by
      rw [← hlam_zeta, mul_assoc, h1]
    have h3 : ΛC * (1 - vaughanS U) = lamTrunc U - (lamTrunc U * muTrunc U) * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) +
        lamTail U - vaughanS U * lamTail U := by
      rw [hsplit_lam, add_mul, mul_sub, mul_one, mul_sub, mul_one]
      have ha : lamTrunc U * vaughanS U = (lamTrunc U * muTrunc U) * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
        dsimp [vaughanS]; rw [mul_comm (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (muTrunc U), ← mul_assoc]
      have hb : lamTail U * vaughanS U = vaughanS U * lamTail U := mul_comm _ _
      rw [ha, hb]; abel
    calc ΛC = logC * (muTrunc U + muTail U) := by rw [← hsplit_mu]; exact hlam_eq
      _ = muTrunc U * logC + logC * muTail U := by rw [mul_add, mul_comm logC (muTrunc U)]
      _ = muTrunc U * logC + (lamTrunc U - (lamTrunc U * muTrunc U) * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) +
            lamTail U - vaughanS U * lamTail U) := by rw [h2, h3]
      _ = _ := by abel
  have hident_n : ΛC n = (muTrunc U * logC) n + lamTrunc U n -
      ((lamTrunc U * muTrunc U) * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) n +
      lamTail U n - (vaughanS U * lamTail U) n :=
    congrArg (fun f : ArithmeticFunction ℂ => f n) hident
  have hlamU_n : lamTrunc U n = 0 := by dsimp [lamTrunc]; split_ifs <;> [omega; rfl]
  have hlamT_n : lamTail U n = (ArithmeticFunction.vonMangoldt n : ℂ) := by dsimp [lamTail]; simp [hn]
  -- Expand (vaughanS U * lamTail U) n = Λ(n) + ∑_{m > U, k > U} S_U(m) * Λ(k)
  have ht2 : (vaughanS U * lamTail U) n = (ArithmeticFunction.vonMangoldt n : ℂ) +
      ∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
        vaughanS U x.1 * (ArithmeticFunction.vonMangoldt x.2 : ℂ) := by
    rw [ArithmeticFunction.mul_apply]
    have h1 := (Finset.sum_filter_add_sum_filter_not (Nat.divisorsAntidiagonal n) (fun x => x.1 = 1)
      (fun x => vaughanS U x.1 * lamTail U x.2)).symm
    rw [h1]
    have hflt1 : (Nat.divisorsAntidiagonal n).filter (fun x => x.1 = 1) = {(1, n)} := by
      ext ⟨a, b⟩; simp only [mem_filter, Nat.mem_divisorsAntidiagonal, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hab, _⟩, rfl⟩; exact ⟨rfl, by omega⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨by omega, by omega⟩, rfl⟩
    rw [hflt1, Finset.sum_singleton]
    have hS1 : vaughanS U 1 = 1 := by simpa using vaughanS_apply_le (U := U) (m := 1) le_rfl hU
    rw [hS1, one_mul, hlamT_n]
    congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hne := (Nat.mem_divisorsAntidiagonal.mp hx).2
    have hx1_pos : 1 ≤ x.1 := Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul] at hmul; omega)
    by_cases h1eq : x.1 = 1
    · simp [h1eq]; omega
    · by_cases hx1U : x.1 ≤ U
      · have hS0 : vaughanS U x.1 = 0 := by simpa [h1eq] using vaughanS_apply_le hx1_pos hx1U
        have : ¬(U < x.1 ∧ U < x.2) := by omega
        simp [h1eq, this, hS0]
      · by_cases hx2U : U < x.2
        · simp [h1eq, show U < x.1 by omega, hx2U, lamTail]
        · simp [h1eq, hx2U, lamTail]
  have ht1 : ((lamTrunc U * muTrunc U) * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) n =
      ∑ x ∈ Nat.divisorsAntidiagonal n, (lamTrunc U * muTrunc U) x.1 := by
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hne := (Nat.mem_divisorsAntidiagonal.mp hx).2
    have hx2 : x.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
    simp [ArithmeticFunction.zeta_apply, hx2]
  have ht0 : (muTrunc U * logC) n = ∑ x ∈ Nat.divisorsAntidiagonal n, muTrunc U x.1 * (Real.log (x.2 : ℝ) : ℂ) := by
    rw [ArithmeticFunction.mul_apply]; rfl
  change (ArithmeticFunction.vonMangoldt n : ℂ) = _ at hident_n
  rw [hlamU_n, hlamT_n, ht0, ht1, ht2] at hident_n
  linear_combination hident_n

/-! ## 3. Hyperbolic Type II Reduction and Theorem `thm:mr_mobius_pnt` -/

/-- Explicit exponent for `thm:mr_mobius_pnt` depending only on `M_max, δ₁, δ₂, Δ₀`. -/
noncomputable def mrMobiusEta (M_max : ℕ) (δ₁ δ₂ Δ₀ : ℝ) : ℝ :=
  min (type1Exp M_max δ₁ δ₂ Δ₀ / 4) (1 / 8)

noncomputable def mrMobiusExp (M_max : ℕ) (δ₁ δ₂ Δ₀ : ℝ) : ℝ :=
  min (type1Exp M_max δ₁ δ₂ Δ₀ / 4)
    (type2Exp M_max δ₁ δ₂ Δ₀ (mrMobiusEta M_max δ₁ δ₂ Δ₀) / 8)

lemma mrMobiusEta_pos {M_max : ℕ} {δ₁ δ₂ Δ₀ : ℝ}
    (hM : 2 ≤ M_max) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hΔ₀ : 0 < Δ₀) :
    0 < mrMobiusEta M_max δ₁ δ₂ Δ₀ :=
  lt_min (div_pos (type1Exp_pos hM hδ₁ hδ₂ hΔ₀) (by norm_num)) (by norm_num)

lemma mrMobiusEta_le {M_max : ℕ} {δ₁ δ₂ Δ₀ : ℝ} :
    mrMobiusEta M_max δ₁ δ₂ Δ₀ ≤ 1 / 8 := min_le_right _ _

lemma mrMobiusExp_pos {M_max : ℕ} {δ₁ δ₂ Δ₀ : ℝ}
    (hM : 2 ≤ M_max) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hΔ₀ : 0 < Δ₀) :
    0 < mrMobiusExp M_max δ₁ δ₂ Δ₀ := by
  unfold mrMobiusExp
  exact lt_min (div_pos (type1Exp_pos hM hδ₁ hδ₂ hΔ₀) (by norm_num))
    (div_pos (type2Exp_pos hM hδ₁ hδ₂ hΔ₀ (mrMobiusEta_pos hM hδ₁ hδ₂ hΔ₀)) (by norm_num))

set_option maxHeartbeats 1200000 in
/-- Vertical-strip decomposition of a hyperbolic intersection `m * n < N_top` inside a dyadic box
`Ico m_lo m_hi ×ˢ Ico n_lo n_hi ⊆ Icc M₁ (2 M₁) ×ˢ Icc N₁ (2 N₁)`.
Splits into `Q + 1` full rectangles (each bounded by `B_rect`) plus a thin hyperbolic boundary
of `n`-width `≤ 32 N₁ / Q`. -/
lemma type2_box_strip_le {X' B_rect : ℝ} {M₁ N₁ m_lo m_hi n_lo n_hi N_top Q : ℕ}
    (hX'_ge4 : 4 ≤ X') (hB_nn : 0 ≤ B_rect)
    (hM₁_ge1 : 1 ≤ M₁) (hN₁_ge1 : 1 ≤ N₁) (hQ_ge1 : 1 ≤ Q) (hQ_le_M₁ : Q ≤ M₁) (hQ_le_N₁ : Q ≤ N₁)
    (hI_M : Ico m_lo m_hi ⊆ Icc M₁ (2 * M₁)) (hI_N : Ico n_lo n_hi ⊆ Icc N₁ (2 * N₁))
    (f g : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (hF_norm : ∀ m n, ‖F m n‖ = 1)
    (hf2 : ∑ m ∈ Ico m_lo m_hi, ‖f m‖ ^ 2 ≤ (M₁ : ℝ) * (Real.log X') ^ 20)
    (hg4 : ∑ n ∈ Ico n_lo n_hi, ‖g n‖ ^ 4 ≤ (N₁ : ℝ) * (Real.log X') ^ 20)
    (hrect : ∀ a_lo a_hi b_lo b_hi,
      Ico a_lo a_hi ⊆ Icc M₁ (2 * M₁) → Ico b_lo b_hi ⊆ Icc N₁ (2 * N₁) →
      ‖∑ m ∈ Ico a_lo a_hi, ∑ n ∈ Ico b_lo b_hi, f m * g n * F m n‖ ≤ B_rect) :
    ‖∑ p ∈ ((Ico m_lo m_hi) ×ˢ (Ico n_lo n_hi)).filter (fun p => p.1 * p.2 < N_top),
        f p.1 * g p.2 * F p.1 p.2‖ ≤
      ((Q + 1 : ℕ) : ℝ) * B_rect +
      20 * (M₁ : ℝ) * (N₁ : ℝ) * (Real.log X') ^ 15 / Real.sqrt (Q : ℝ) := by
  set I_M := Ico m_lo m_hi
  set I_N := Ico n_lo n_hi
  have hlogX'_pos : 0 < Real.log X' := Real.log_pos (by linarith)
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁_ge1
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁_ge1
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_ge1
  have hIM_card : (I_M.card : ℝ) ≤ 2 * (M₁ : ℝ) := by
    have h1 : I_M.card ≤ (Icc M₁ (2 * M₁)).card := Finset.card_le_card hI_M
    have h2 : (Icc M₁ (2 * M₁)).card = M₁ + 1 := by rw [Nat.card_Icc]; omega
    exact_mod_cast (by omega : I_M.card ≤ 2 * M₁)
  have hIN_card : (I_N.card : ℝ) ≤ 2 * (N₁ : ℝ) := by
    have h1 : I_N.card ≤ (Icc N₁ (2 * N₁)).card := Finset.card_le_card hI_N
    have h2 : (Icc N₁ (2 * N₁)).card = N₁ + 1 := by rw [Nat.card_Icc]; omega
    exact_mod_cast (by omega : I_N.card ≤ 2 * N₁)
  have hf1 : ∑ m ∈ I_M, ‖f m‖ ≤ 2 * (M₁ : ℝ) * (Real.log X') ^ 10 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_M (fun _ => (1 : ℝ)) (fun m => ‖f m‖)
    have h1 : (∑ m ∈ I_M, ‖f m‖) ^ 2 ≤ (I_M.card : ℝ) * (∑ m ∈ I_M, ‖f m‖ ^ 2) := by simpa using hcs
    have hsq : (∑ m ∈ I_M, ‖f m‖) ^ 2 ≤ (2 * (M₁ : ℝ) * (Real.log X') ^ 10) ^ 2 := by
      have h2 := mul_le_mul hIM_card hf2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have hrhs : (2 * (M₁ : ℝ) * (Real.log X') ^ 10) ^ 2 = 4 * (M₁ : ℝ) ^ 2 * (Real.log X') ^ 20 := by ring
      rw [hrhs]; nlinarith [mul_nonneg (sq_nonneg (M₁ : ℝ)) (pow_nonneg hlogX'_pos.le 20)]
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) hsq
  have hg2 : ∑ n ∈ I_N, ‖g n‖ ^ 2 ≤ 2 * (N₁ : ℝ) * (Real.log X') ^ 10 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_N (fun _ => (1 : ℝ)) (fun n => ‖g n‖ ^ 2)
    have h1 : (∑ n ∈ I_N, ‖g n‖ ^ 2) ^ 2 ≤ (I_N.card : ℝ) * (∑ n ∈ I_N, ‖g n‖ ^ 4) := by
      have h4 : ∀ n ∈ I_N, (‖g n‖ ^ 2) ^ 2 = ‖g n‖ ^ 4 := fun _ _ => by ring
      simpa [Finset.sum_congr rfl h4] using hcs
    have hsq : (∑ n ∈ I_N, ‖g n‖ ^ 2) ^ 2 ≤ (2 * (N₁ : ℝ) * (Real.log X') ^ 10) ^ 2 := by
      have h2 := mul_le_mul hIN_card hg4 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      have hrhs : (2 * (N₁ : ℝ) * (Real.log X') ^ 10) ^ 2 = 4 * (N₁ : ℝ) ^ 2 * (Real.log X') ^ 20 := by ring
      rw [hrhs]; nlinarith [mul_nonneg (sq_nonneg (N₁ : ℝ)) (pow_nonneg hlogX'_pos.le 20)]
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) hsq
  set step := I_M.card / Q + 1
  have hstep_pos : 0 < step := Nat.succ_pos _
  let a_lo (q : ℕ) : ℕ := min m_hi (m_lo + q * step)
  let a_hi (q : ℕ) : ℕ := min m_hi (m_lo + (q + 1) * step)
  have hmaps_q : ∀ m ∈ I_M, (m - m_lo) / step ∈ range (Q + 1) := by
    intro m hm; rw [mem_Ico] at hm; rw [mem_range]
    have h1 : m - m_lo < I_M.card := by dsimp [I_M]; rw [Nat.card_Ico]; omega
    have h2 : I_M.card < (Q + 1) * step := by
      have hdm := Nat.div_add_mod I_M.card Q
      have hmod := Nat.mod_lt I_M.card hQ_ge1
      dsimp [step]; nlinarith
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_trans h1 h2)
  have hstrip_eq : ∀ q ∈ range (Q + 1),
      I_M.filter (fun m => (m - m_lo) / step = q) = Ico (a_lo q) (a_hi q) := by
    intro q _
    ext m; simp only [I_M, mem_filter, mem_Ico, a_lo, a_hi, lt_min_iff, min_le_iff]
    constructor
    · rintro ⟨⟨hm1, hm2⟩, hq⟩
      have hdm := Nat.div_add_mod (m - m_lo) step
      have hmod := Nat.mod_lt (m - m_lo) hstep_pos
      rw [hq] at hdm
      have hmc : q * step = step * q := mul_comm q step
      have hms : (q + 1) * step = step * q + step := by ring
      refine ⟨Or.inr (by omega), hm2, by omega⟩
    · rintro ⟨h_lo, hm2, hm_hi⟩
      have hm_lo : m_lo + q * step ≤ m := by
        rcases h_lo with h1 | h2
        · omega
        · exact h2
      have hm1 : m_lo ≤ m := by omega
      refine ⟨⟨hm1, hm2⟩, ?_⟩
      have h1 : q * step ≤ m - m_lo := by omega
      have h2 : m - m_lo < (q + 1) * step := by omega
      have hle : q ≤ (m - m_lo) / step := (Nat.le_div_iff_mul_le hstep_pos).mpr h1
      have hlt : (m - m_lo) / step < q + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h2)
      omega
  have hrew_outer : ∑ p ∈ (I_M ×ˢ I_N).filter (fun p => p.1 * p.2 < N_top), f p.1 * g p.2 * F p.1 p.2 =
      ∑ q ∈ range (Q + 1), ∑ m ∈ Ico (a_lo q) (a_hi q),
        ∑ n ∈ I_N.filter (fun n => m * n < N_top), f m * g n * F m n := by
    have h1 : ∑ p ∈ (I_M ×ˢ I_N).filter (fun p => p.1 * p.2 < N_top), f p.1 * g p.2 * F p.1 p.2 =
        ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => m * n < N_top), f m * g n * F m n := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_filter]
    rw [h1]
    have hpart := (Finset.sum_fiberwise_of_maps_to (s := I_M) (t := range (Q + 1))
      (g := fun m => (m - m_lo) / step) hmaps_q
      (f := fun m => ∑ n ∈ I_N.filter (fun n => m * n < N_top), f m * g n * F m n)).symm
    rw [hpart]
    exact Finset.sum_congr rfl fun q hq => by rw [hstrip_eq q hq]
  rw [hrew_outer]
  have hstrip_bd : ∀ q ∈ range (Q + 1),
      ‖∑ m ∈ Ico (a_lo q) (a_hi q), ∑ n ∈ I_N.filter (fun n => m * n < N_top), f m * g n * F m n‖ ≤
        B_rect + (∑ m ∈ Ico (a_lo q) (a_hi q), ‖f m‖) * (10 * (N₁ : ℝ) * (Real.log X') ^ 5 / Real.sqrt (Q : ℝ)) := by
    intro q hq
    have hsub_M : Ico (a_lo q) (a_hi q) ⊆ I_M := by
      rw [← hstrip_eq q hq]; exact Finset.filter_subset _ _
    have hsub_M_Icc : Ico (a_lo q) (a_hi q) ⊆ Icc M₁ (2 * M₁) := Finset.Subset.trans hsub_M hI_M
    by_cases hempty : a_lo q < a_hi q
    · have ha_lo_mem : a_lo q ∈ Icc M₁ (2 * M₁) := hsub_M_Icc (mem_Ico.mpr ⟨le_rfl, hempty⟩)
      have ha_lo_ge : M₁ ≤ a_lo q := (mem_Icc.mp ha_lo_mem).1
      have ha_hi_le : a_hi q ≤ 2 * M₁ + 1 := by
        have hlast : a_hi q - 1 ∈ Icc M₁ (2 * M₁) := hsub_M_Icc (mem_Ico.mpr ⟨by omega, by omega⟩)
        have := (mem_Icc.mp hlast).2; omega
      have ha_lo_pos : 0 < a_lo q := by omega
      have ha_hi_pos : 0 < a_hi q := by omega
      set n_cut := min n_hi (max n_lo ((N_top - 1) / a_hi q + 1))
      set n_top_q := min n_hi (max n_lo ((N_top - 1) / a_lo q + 1))
      by_cases hN_zero : N_top = 0
      · have hzero : ∑ m ∈ Ico (a_lo q) (a_hi q), ∑ n ∈ I_N.filter (fun n => m * n < N_top), f m * g n * F m n = 0 := by
          refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n hn => ?_
          have := (mem_filter.mp hn).2; omega
        rw [hzero, norm_zero]
        exact add_nonneg hB_nn (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
      · have hN_top_ge1 : 1 ≤ N_top := Nat.pos_of_ne_zero hN_zero
        have hsplit_m : ∀ m ∈ Ico (a_lo q) (a_hi q),
            ∑ n ∈ I_N.filter (fun n => m * n < N_top), f m * g n * F m n =
            (∑ n ∈ Ico n_lo n_cut, f m * g n * F m n) +
            (∑ n ∈ (Ico n_cut n_top_q).filter (fun n => m * n < N_top), f m * g n * F m n) := by
          intro m hm
          have hmI := mem_Ico.mp hm
          have hdisj : Disjoint (Ico n_lo n_cut) ((Ico n_cut n_top_q).filter (fun n => m * n < N_top)) := by
            rw [Finset.disjoint_left]; intro n hn1 hn2
            have := (mem_Ico.mp hn1).2; have := (mem_Ico.mp (mem_filter.mp hn2).1).1; omega
          rw [← Finset.sum_union hdisj]
          congr 1; ext n
          simp only [I_N, mem_filter, mem_Ico, mem_union]
          constructor
          · rintro ⟨⟨hn1, hn2⟩, hmn⟩
            by_cases hlt : n < n_cut
            · exact Or.inl ⟨hn1, hlt⟩
            · refine Or.inr ⟨⟨by omega, ?_⟩, hmn⟩
              have h1 : a_lo q * n ≤ N_top - 1 := by
                have : a_lo q * n ≤ m * n := Nat.mul_le_mul_right n hmI.1
                omega
              have h2 : n ≤ (N_top - 1) / a_lo q := (Nat.le_div_iff_mul_le ha_lo_pos).mpr (by rw [mul_comm]; exact h1)
              dsimp [n_top_q]; omega
          · rintro (⟨hn1, hlt⟩ | ⟨⟨hge, hlt⟩, hmn⟩)
            · have hn2 : n < n_hi := lt_of_lt_of_le hlt (min_le_left _ _)
              have hcut_lt : n < (N_top - 1) / a_hi q + 1 := by
                have : n < max n_lo ((N_top - 1) / a_hi q + 1) := lt_of_lt_of_le hlt (min_le_right _ _)
                omega
              refine ⟨⟨hn1, hn2⟩, ?_⟩
              have h1 : n ≤ (N_top - 1) / a_hi q := by omega
              have h2 : a_hi q * n ≤ N_top - 1 := by
                calc a_hi q * n ≤ a_hi q * ((N_top - 1) / a_hi q) := Nat.mul_le_mul_left _ h1
                  _ ≤ N_top - 1 := Nat.mul_div_le (N_top - 1) (a_hi q)
              have h3 : m * n ≤ a_hi q * n := Nat.mul_le_mul_right n hmI.2.le
              omega
            · have hn2 : n < n_hi := lt_of_lt_of_le hlt (min_le_left _ _)
              have hn1 : n_lo ≤ n := by
                have hcut_ge : n_lo ≤ n_cut := by
                  dsimp [n_cut]; omega
                omega
              exact ⟨⟨hn1, hn2⟩, hmn⟩
        rw [Finset.sum_congr rfl hsplit_m, Finset.sum_add_distrib]
        refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
        · have hsub_N_cut : Ico n_lo n_cut ⊆ Icc N₁ (2 * N₁) := by
            refine Finset.Subset.trans ?_ hI_N
            intro n hn; rw [mem_Ico] at hn ⊢; exact ⟨hn.1, lt_of_lt_of_le hn.2 (min_le_left _ _)⟩
          exact hrect (a_lo q) (a_hi q) n_lo n_cut hsub_M_Icc hsub_N_cut
        · have hthin_card : ((Ico n_cut n_top_q).card : ℝ) ≤ 32 * (N₁ : ℝ) / (Q : ℝ) := by
            rw [Nat.card_Ico]
            by_cases hcut_hi : n_hi ≤ (N_top - 1) / a_hi q + 1
            · have h1 : n_cut = n_hi := by dsimp [n_cut]; omega
              have h2 : n_top_q ≤ n_hi := min_le_left _ _
              have : n_top_q - n_cut = 0 := by omega
              rw [this, Nat.cast_zero]; positivity
            · push Not at hcut_hi
              by_cases hne : n_lo < n_hi
              · have hN_hi_le : n_hi ≤ 2 * N₁ + 1 := by
                  have hlast : n_hi - 1 ∈ Icc N₁ (2 * N₁) := hI_N (mem_Ico.mpr ⟨by omega, by omega⟩)
                  have := (mem_Icc.mp hlast).2; omega
                have hNtop_le : (N_top - 1 : ℕ) ≤ 9 * M₁ * N₁ := by
                  have h1 : (N_top - 1) / a_hi q < 2 * N₁ := by omega
                  have h2 : N_top - 1 < a_hi q * (2 * N₁) := by
                    have hdm := Nat.div_add_mod (N_top - 1) (a_hi q)
                    have hmod := Nat.mod_lt (N_top - 1) ha_hi_pos
                    nlinarith
                  have h3 : a_hi q ≤ 3 * M₁ := by omega
                  nlinarith
                have hdiff_nat : n_top_q - n_cut ≤ (N_top - 1) / a_lo q - (N_top - 1) / a_hi q + 1 := by
                  dsimp [n_top_q, n_cut]; omega
                have hdiff_r : ((n_top_q - n_cut : ℕ) : ℝ) ≤
                    ((N_top - 1 : ℕ) : ℝ) * ((a_hi q : ℝ) - (a_lo q : ℝ)) / ((a_lo q : ℝ) * (a_hi q : ℝ)) + 2 := by
                  have h1 : ((n_top_q - n_cut : ℕ) : ℝ) ≤
                      (((N_top - 1) / a_lo q : ℕ) : ℝ) - (((N_top - 1) / a_hi q : ℕ) : ℝ) + 1 := by
                    have hle : (N_top - 1) / a_hi q ≤ (N_top - 1) / a_lo q := Nat.div_le_div_left hempty.le ha_lo_pos
                    have hcast : (((N_top - 1) / a_lo q - (N_top - 1) / a_hi q : ℕ) : ℝ) =
                        (((N_top - 1) / a_lo q : ℕ) : ℝ) - (((N_top - 1) / a_hi q : ℕ) : ℝ) := Nat.cast_sub hle
                    have h2 : ((n_top_q - n_cut : ℕ) : ℝ) ≤ (((N_top - 1) / a_lo q - (N_top - 1) / a_hi q : ℕ) : ℝ) + 1 := by
                      exact_mod_cast hdiff_nat
                    linarith
                  have hdiv_lo : (((N_top - 1) / a_lo q : ℕ) : ℝ) ≤ ((N_top - 1 : ℕ) : ℝ) / (a_lo q : ℝ) := by
                    rw [le_div_iff₀ (by exact_mod_cast ha_lo_pos)]; exact_mod_cast Nat.div_mul_le_self (N_top - 1) (a_lo q)
                  have hdiv_hi : ((N_top - 1 : ℕ) : ℝ) / (a_hi q : ℝ) - 1 ≤ (((N_top - 1) / a_hi q : ℕ) : ℝ) := by
                    have hdm := Nat.div_add_mod (N_top - 1) (a_hi q)
                    have hmod := Nat.mod_lt (N_top - 1) ha_hi_pos
                    have h2 : ((N_top - 1 : ℕ) : ℝ) < (a_hi q : ℝ) * ((((N_top - 1) / a_hi q : ℕ) : ℝ) + 1) := by
                      exact_mod_cast (by nlinarith : N_top - 1 < a_hi q * ((N_top - 1) / a_hi q + 1))
                    rw [sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast ha_hi_pos)]; linarith
                  have halg : ((N_top - 1 : ℕ) : ℝ) / (a_lo q : ℝ) - ((N_top - 1 : ℕ) : ℝ) / (a_hi q : ℝ) =
                      ((N_top - 1 : ℕ) : ℝ) * ((a_hi q : ℝ) - (a_lo q : ℝ)) / ((a_lo q : ℝ) * (a_hi q : ℝ)) := by
                    field_simp [show (a_lo q : ℝ) ≠ 0 by positivity, show (a_hi q : ℝ) ≠ 0 by positivity]
                  linarith
                have hstep_r : (a_hi q : ℝ) - (a_lo q : ℝ) ≤ 3 * (M₁ : ℝ) / (Q : ℝ) := by
                  have h_step : m_lo + (q + 1) * step = m_lo + q * step + step := by ring
                  have h1 : a_hi q - a_lo q ≤ step := by dsimp [a_lo, a_hi]; omega
                  have h2 : ((a_hi q - a_lo q : ℕ) : ℝ) = (a_hi q : ℝ) - (a_lo q : ℝ) := Nat.cast_sub hempty.le
                  have h3 : (step : ℝ) ≤ (I_M.card : ℝ) / (Q : ℝ) + 1 := by
                    dsimp [step]; push_cast
                    have hdiv : ((I_M.card / Q : ℕ) : ℝ) ≤ (I_M.card : ℝ) / (Q : ℝ) := by
                      rw [le_div_iff₀ hQ_pos]; exact_mod_cast Nat.div_mul_le_self I_M.card Q
                    linarith
                  have h4 : (1 : ℝ) ≤ (M₁ : ℝ) / (Q : ℝ) := (one_le_div hQ_pos).mpr (by exact_mod_cast hQ_le_M₁)
                  have h5 : (I_M.card : ℝ) / (Q : ℝ) ≤ 2 * (M₁ : ℝ) / (Q : ℝ) := div_le_div_of_nonneg_right hIM_card hQ_pos.le
                  have h6 : (a_hi q : ℝ) - (a_lo q : ℝ) ≤ (step : ℝ) := by rw [← h2]; exact_mod_cast h1
                  rw [show 3 * (M₁ : ℝ) / (Q : ℝ) = 2 * (M₁ : ℝ) / (Q : ℝ) + (M₁ : ℝ) / (Q : ℝ) by ring]
                  linarith
                have hfrac_le : ((N_top - 1 : ℕ) : ℝ) * ((a_hi q : ℝ) - (a_lo q : ℝ)) / ((a_lo q : ℝ) * (a_hi q : ℝ)) ≤
                    27 * (N₁ : ℝ) / (Q : ℝ) := by
                  have hnum1 : ((N_top - 1 : ℕ) : ℝ) ≤ 9 * (M₁ : ℝ) * (N₁ : ℝ) := by exact_mod_cast hNtop_le
                  have hnum : ((N_top - 1 : ℕ) : ℝ) * ((a_hi q : ℝ) - (a_lo q : ℝ)) ≤
                      (9 * (M₁ : ℝ) * (N₁ : ℝ)) * (3 * (M₁ : ℝ) / (Q : ℝ)) :=
                    mul_le_mul hnum1 hstep_r (by have : (a_lo q : ℝ) ≤ (a_hi q : ℝ) := (by exact_mod_cast hempty.le); linarith) (by positivity)
                  have hden : (M₁ : ℝ) * (M₁ : ℝ) ≤ (a_lo q : ℝ) * (a_hi q : ℝ) :=
                    mul_le_mul (by exact_mod_cast ha_lo_ge) (by exact_mod_cast (le_trans ha_lo_ge hempty.le)) hM₁_pos.le (by positivity)
                  rw [div_le_div_iff₀ (mul_pos (by exact_mod_cast ha_lo_pos) (by exact_mod_cast ha_hi_pos)) hQ_pos]
                  have hmul1 := mul_le_mul_of_nonneg_right hnum hQ_pos.le
                  have hcancel : (9 * (M₁ : ℝ) * (N₁ : ℝ)) * (3 * (M₁ : ℝ) / (Q : ℝ)) * (Q : ℝ) =
                      27 * (N₁ : ℝ) * ((M₁ : ℝ) * (M₁ : ℝ)) := by rw [mul_assoc, div_mul_cancel₀ _ hQ_pos.ne']; ring
                  rw [hcancel] at hmul1
                  have hmul2 := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 27 * (N₁ : ℝ))
                  linarith
                have h2_le : (2 : ℝ) ≤ 5 * (N₁ : ℝ) / (Q : ℝ) := by
                  rw [le_div_iff₀ hQ_pos]; have : (Q : ℝ) ≤ (N₁ : ℝ) := (by exact_mod_cast hQ_le_N₁); linarith
                rw [show 32 * (N₁ : ℝ) / (Q : ℝ) = 27 * (N₁ : ℝ) / (Q : ℝ) + 5 * (N₁ : ℝ) / (Q : ℝ) by ring]
                linarith
              · have : n_top_q - n_cut = 0 := by dsimp [n_top_q, n_cut]; omega
                rw [this, Nat.cast_zero]; positivity
          have hg_thin : ∑ n ∈ Ico n_cut n_top_q, ‖g n‖ ≤ 10 * (N₁ : ℝ) * (Real.log X') ^ 5 / Real.sqrt (Q : ℝ) := by
            have hsub_thin : Ico n_cut n_top_q ⊆ I_N := by
              intro n hn; rw [mem_Ico] at hn; rw [mem_Ico]
              have h1 : n_lo ≤ n_cut := by
                by_cases hne : n_lo ≤ n_hi
                · dsimp [n_cut]; omega
                · have : n_top_q ≤ n_cut := by dsimp [n_top_q, n_cut]; omega
                  omega
              exact ⟨le_trans h1 hn.1, lt_of_lt_of_le hn.2 (min_le_left _ _)⟩
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Ico n_cut n_top_q) (fun _ => (1 : ℝ)) (fun n => ‖g n‖)
            have h1 : (∑ n ∈ Ico n_cut n_top_q, ‖g n‖) ^ 2 ≤
                ((Ico n_cut n_top_q).card : ℝ) * (∑ n ∈ I_N, ‖g n‖ ^ 2) := by
              have hsub_sum : ∑ n ∈ Ico n_cut n_top_q, ‖g n‖ ^ 2 ≤ ∑ n ∈ I_N, ‖g n‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_thin fun _ _ _ => sq_nonneg _
              have hcs' : (∑ n ∈ Ico n_cut n_top_q, ‖g n‖) ^ 2 ≤
                  ((Ico n_cut n_top_q).card : ℝ) * (∑ n ∈ Ico n_cut n_top_q, ‖g n‖ ^ 2) := by simpa using hcs
              exact le_trans hcs' (mul_le_mul_of_nonneg_left hsub_sum (Nat.cast_nonneg _))
            have hsq : (∑ n ∈ Ico n_cut n_top_q, ‖g n‖) ^ 2 ≤
                (10 * (N₁ : ℝ) * (Real.log X') ^ 5 / Real.sqrt (Q : ℝ)) ^ 2 := by
              have h2 := mul_le_mul hthin_card hg2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
              have hrhs : (10 * (N₁ : ℝ) * (Real.log X') ^ 5 / Real.sqrt (Q : ℝ)) ^ 2 =
                  100 * (N₁ : ℝ) ^ 2 * (Real.log X') ^ 10 / (Q : ℝ) := by
                rw [div_pow, Real.sq_sqrt hQ_pos.le]; ring
              have hlhs : (32 * (N₁ : ℝ) / (Q : ℝ)) * (2 * (N₁ : ℝ) * (Real.log X') ^ 10) =
                  64 * (N₁ : ℝ) ^ 2 * (Real.log X') ^ 10 / (Q : ℝ) := by ring
              rw [hrhs]; rw [hlhs] at h2
              have h64 : 64 * (N₁ : ℝ) ^ 2 * (Real.log X') ^ 10 / (Q : ℝ) ≤
                  100 * (N₁ : ℝ) ^ 2 * (Real.log X') ^ 10 / (Q : ℝ) := by
                rw [div_le_div_iff_of_pos_right hQ_pos]; nlinarith [mul_nonneg (sq_nonneg (N₁ : ℝ)) (pow_nonneg hlogX'_pos.le 10)]
              exact le_trans h1 (le_trans h2 h64)
            exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) hsq
          calc ‖∑ m ∈ Ico (a_lo q) (a_hi q), ∑ n ∈ (Ico n_cut n_top_q).filter (fun n => m * n < N_top), f m * g n * F m n‖
              ≤ ∑ m ∈ Ico (a_lo q) (a_hi q), ‖f m‖ * ∑ n ∈ Ico n_cut n_top_q, ‖g n‖ := by
                refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
                refine le_trans (norm_sum_le _ _) ?_
                rw [Finset.mul_sum]
                have hsub := Finset.filter_subset (fun n => m * n < N_top) (Ico n_cut n_top_q)
                refine le_trans (Finset.sum_le_sum fun n _ => ?_)
                  (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
                rw [norm_mul, norm_mul, hF_norm, mul_one]
            _ = (∑ m ∈ Ico (a_lo q) (a_hi q), ‖f m‖) * (∑ n ∈ Ico n_cut n_top_q, ‖g n‖) := by rw [← Finset.sum_mul]
            _ ≤ (∑ m ∈ Ico (a_lo q) (a_hi q), ‖f m‖) * (10 * (N₁ : ℝ) * (Real.log X') ^ 5 / Real.sqrt (Q : ℝ)) :=
                mul_le_mul_of_nonneg_left hg_thin (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    · have hempty_set : Ico (a_lo q) (a_hi q) = ∅ := Finset.Ico_eq_empty hempty
      rw [hempty_set, Finset.sum_empty, Finset.sum_empty, norm_zero, zero_mul, add_zero]
      exact hB_nn
  have htele : ∑ q ∈ range (Q + 1), ∑ m ∈ Ico (a_lo q) (a_hi q), ‖f m‖ = ∑ m ∈ I_M, ‖f m‖ := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := I_M) (t := range (Q + 1))
      (g := fun m => (m - m_lo) / step) hmaps_q (f := fun m => ‖f m‖)
    rw [← h1]
    exact Finset.sum_congr rfl fun q hq => by rw [hstrip_eq q hq]
  calc ‖∑ q ∈ range (Q + 1), ∑ m ∈ Ico (a_lo q) (a_hi q),
          ∑ n ∈ I_N.filter (fun n => m * n < N_top), f m * g n * F m n‖
      ≤ ∑ q ∈ range (Q + 1), (B_rect + (∑ m ∈ Ico (a_lo q) (a_hi q), ‖f m‖) *
          (10 * (N₁ : ℝ) * (Real.log X') ^ 5 / Real.sqrt (Q : ℝ))) :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum hstrip_bd)
    _ = ((Q + 1 : ℕ) : ℝ) * B_rect +
        (∑ m ∈ I_M, ‖f m‖) * (10 * (N₁ : ℝ) * (Real.log X') ^ 5 / Real.sqrt (Q : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range, ← Finset.sum_mul, htele]
    _ ≤ ((Q + 1 : ℕ) : ℝ) * B_rect +
        (2 * (M₁ : ℝ) * (Real.log X') ^ 10) * (10 * (N₁ : ℝ) * (Real.log X') ^ 5 / Real.sqrt (Q : ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hf1 (by positivity))
    _ = ((Q + 1 : ℕ) : ℝ) * B_rect +
        20 * (M₁ : ℝ) * (N₁ : ℝ) * (Real.log X') ^ 15 / Real.sqrt (Q : ℝ) := by ring

set_option maxHeartbeats 1600000 in
/-- Hyperbolic Type II bound: summing `a(m) b(n) e(γ s_m(mn) + α mn)` over `m > U, n > U, m n < X`
with `U = ⌊X^η₀⌋`, `‖a m‖ ≤ τ(m)`, `‖b n‖ ≤ Real.log X + 1` yields a power saving `X^(1 - c_II / 8)`. -/
lemma type2_hyperbolic_bound {m_seq : ℕ → ℕ} {γ : ℝ} {M_max : ℕ} {δ₁ δ₂ Δ₀ : ℝ} {J₀ : ℕ}
    (hb : IsMRBalanced m_seq γ M_max δ₁ δ₂ Δ₀ J₀)
    {η₀ : ℝ} (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 1 / 4) :
    let c_II := type2Exp M_max δ₁ δ₂ Δ₀ η₀
    ∃ C > 0, ∀ (X : ℝ), 2 ≤ X → ∀ (α : ℝ) (a b : ℕ → ℂ),
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ X → ‖a m‖ ≤ ((Nat.divisors m).card : ℝ)) →
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X → ‖b n‖ ≤ Real.log X + 1) →
      let U := Nat.floor (X ^ η₀)
      ‖∑ n ∈ Ico 1 (Nat.ceil X),
        (∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2), a x.1 * b x.2) *
          ePhase (γ * (mrSum0 m_seq n : ℝ) + α * (n : ℝ))‖ ≤
        C * X ^ (1 - c_II / 8) := by
  intro c_II
  have hc_II_pos : 0 < c_II := type2Exp_pos hb.hM_max hb.hδ₁_pos hb.hδ₂_pos hb.hΔ₀_pos hη₀_pos
  have hc_II_le_eta : c_II ≤ η₀ / 48 := by
    dsimp [c_II, type2Exp]
    have hE : (1 : ℝ) ≤ (mrEmax M_max : ℝ) := by exact_mod_cast mrEmax_pos hb.hM_max
    have hM2r : (2 : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hb.hM_max
    have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogM : (1 / 2 : ℝ) ≤ Real.log (M_max : ℝ) := le_trans hlog2_half (Real.log_le_log (by norm_num) hM2r)
    have h1 : type2C1 M_max δ₁ η₀ ≤ η₀ := by
      dsimp [type2C1]; rw [div_le_iff₀ (by positivity)]
      have hlog2_le : Real.log 2 ≤ Real.log (M_max : ℝ) := Real.log_le_log (by norm_num) hM2r
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h4a : δ₁ * Real.log 2 ≤ 1 * Real.log (M_max : ℝ) := mul_le_mul hb.hδ₁_le hlog2_le hlog2_pos.le (by norm_num)
      have h4E : (1 : ℝ) ≤ 4 * (mrEmax M_max : ℝ) := by linarith
      have h4b : Real.log (M_max : ℝ) ≤ 4 * (mrEmax M_max : ℝ) * Real.log (M_max : ℝ) := by simpa using mul_le_mul_of_nonneg_right h4E (le_trans (by norm_num) hlogM)
      have h4 : δ₁ * Real.log 2 ≤ 4 * (mrEmax M_max : ℝ) * Real.log (M_max : ℝ) := by linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hη₀_pos.le
      linarith
    have : min (type2C1 M_max δ₁ η₀) (type2C2 M_max δ₁ δ₂ Δ₀ η₀) ≤ type2C1 M_max δ₁ η₀ := min_le_left _ _
    linarith
  obtain ⟨_, C_t2, hC_t2_pos, h_t2⟩ := prop_mr_type2 hb hη₀_pos hη₀_le (C_dyad := 4) (A := 20) (by norm_num) (by norm_num)
  obtain ⟨C_log, hC_log_pos, hC_log⟩ := rpow_log_absorb (ε := c_II / 8) (k := 20) (by positivity) (by norm_num)
  set X₀ : ℝ := max (Real.exp 6000) ((16 : ℝ) ^ (2 / c_II))
  have hX₀_ge_exp : Real.exp 6000 ≤ X₀ := le_max_left _ _
  have hX₀_ge16 : 16 ≤ X₀ := by
    have h1 : (16 : ℝ) ≤ Real.exp 6000 := by linarith [Real.add_one_le_exp (6000 : ℝ)]
    linarith
  have hX₀_ge64 : 64 ≤ X₀ := by
    have h1 : (64 : ℝ) ≤ Real.exp 6000 := by linarith [Real.add_one_le_exp (6000 : ℝ)]
    linarith
  have hX₀_pos : 0 < X₀ := by linarith
  set C_big : ℝ := 4000 * (C_t2 + 1) * C_log
  set C_small : ℝ := 16 * X₀ ^ 3 * (Real.log X₀ + 2) * X₀ ^ (c_II / 8)
  refine ⟨max C_big C_small, lt_of_lt_of_le (by
    have : 0 < Real.log X₀ := Real.log_pos (by linarith)
    positivity) (le_max_right _ _), ?_⟩
  intro X hX α a b ha hb_bd U
  set N_top := Nat.ceil X
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  -- Rewrite the divisor-antidiagonal sum as a double sum over {(m, k) : U < m, U < k, m * k < N_top}
  set S_hyp := ((Ico 1 N_top) ×ˢ (Ico 1 N_top)).filter (fun p => U < p.1 ∧ U < p.2 ∧ p.1 * p.2 < N_top)
  let F (m k : ℕ) : ℂ := a m * b k * ePhase (γ * (mrSum0 m_seq (m * k) : ℝ) + α * ((m * k : ℕ) : ℝ))
  have hrew_hyp : ∑ n ∈ Ico 1 N_top,
      (∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2), a x.1 * b x.2) *
        ePhase (γ * (mrSum0 m_seq n : ℝ) + α * (n : ℝ)) =
      ∑ p ∈ S_hyp, F p.1 p.2 := by
    have h1 : ∀ n ∈ Ico 1 N_top,
        (∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2), a x.1 * b x.2) *
          ePhase (γ * (mrSum0 m_seq n : ℝ) + α * (n : ℝ)) =
        ∑ p ∈ S_hyp.filter (fun p => p.1 * p.2 = n), F p.1 p.2 := by
      intro n hn
      rw [Finset.sum_mul]
      have hflt : S_hyp.filter (fun p => p.1 * p.2 = n) =
          (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2) := by
        ext ⟨m, k⟩
        simp only [S_hyp, mem_filter, mem_product, mem_Ico, Nat.mem_divisorsAntidiagonal]
        have hn1 := (mem_Ico.mp hn).1; have hn2 := (mem_Ico.mp hn).2
        constructor
        · rintro ⟨⟨_, hmU, hkU, _⟩, hmk⟩; exact ⟨⟨hmk, by omega⟩, hmU, hkU⟩
        · rintro ⟨⟨hmk, _⟩, hmU, hkU⟩
          have hm1 : 1 ≤ m := by omega
          have hk1 : 1 ≤ k := by omega
          have hm_lt : m < N_top := by nlinarith
          have hk_lt : k < N_top := by nlinarith
          exact ⟨⟨⟨⟨hm1, hm_lt⟩, ⟨hk1, hk_lt⟩⟩, hmU, hkU, by omega⟩, hmk⟩
      rw [hflt]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hmk := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hp).1).1
      dsimp [F]; rw [hmk]
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to (s := S_hyp) (t := Ico 1 N_top) (g := fun p => p.1 * p.2)
      (fun p hp => by
        simp only [S_hyp, mem_filter, mem_product, mem_Ico] at hp
        exact mem_Ico.mpr ⟨by nlinarith [hp.1.1.1, hp.1.2.1], hp.2.2.2⟩)
      (fun p => F p.1 p.2)
  rw [hrew_hyp]
  by_cases hX_big : X₀ ≤ X
  · -- LARGE X ≥ X₀: dyadic decomposition into [2^i, 2^(i+1)) × [2^j, 2^(j+1))
    set L_dy := Nat.log 2 N_top + 1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL_dy_le : (L_dy : ℝ) ≤ 4 * Real.log X := by
      have hN_le : (N_top : ℝ) ≤ 2 * X := by
        have := Nat.ceil_lt_add_one hX_pos.le; linarith
      have hlog_nat : (Nat.log 2 N_top : ℝ) ≤ Real.log (N_top : ℝ) / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]
        have h1 : (2 : ℝ) ^ Nat.log 2 N_top ≤ (N_top : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by
            have : 1 ≤ N_top := Nat.one_le_iff_ne_zero.mpr (by
              intro h0; have : X ≤ 0 := Nat.ceil_eq_zero.mp h0; linarith)
            omega)
        have h2 := Real.log_le_log (by positivity) h1
        rwa [Real.log_pow] at h2
      have hlogX_ge2 : 2 ≤ Real.log X := by
        have h16 : Real.exp 2 ≤ 16 := by
          have := Real.exp_one_lt_d9
          have hpos := Real.exp_pos 1
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        have := Real.log_le_log (Real.exp_pos 2) (le_trans h16 (le_trans hX₀_ge16 hX_big))
        rwa [Real.log_exp] at this
      have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog2X : Real.log (N_top : ℝ) ≤ Real.log 2 + Real.log X := by
        have hN_pos : (0 : ℝ) < (N_top : ℝ) := by
          have : (2 : ℝ) ≤ (N_top : ℝ) := le_trans hX (Nat.le_ceil X); linarith
        have := Real.log_le_log hN_pos hN_le
        rwa [Real.log_mul (by norm_num) hX_pos.ne'] at this
      have hdiv_le : Real.log (N_top : ℝ) / Real.log 2 ≤ 1 + 2 * Real.log X := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith [hlog2X, hlog2_half, hlogX_pos]
      dsimp [L_dy]; push_cast; linarith
    -- Partition S_hyp by (Nat.log 2 p.1, Nat.log 2 p.2) ∈ range L_dy ×ˢ range L_dy
    have hmaps_dy : ∀ p ∈ S_hyp, (Nat.log 2 p.1, Nat.log 2 p.2) ∈ (range L_dy) ×ˢ (range L_dy) := by
      intro p hp; simp only [S_hyp, mem_filter, mem_product, mem_Ico] at hp
      rw [mem_product, mem_range, mem_range]; dsimp only
      exact ⟨Nat.lt_succ_of_le (Nat.log_mono_right hp.1.1.2.le),
             Nat.lt_succ_of_le (Nat.log_mono_right hp.1.2.2.le)⟩
    have hpart_dy := (Finset.sum_fiberwise_of_maps_to (s := S_hyp) (t := (range L_dy) ×ˢ (range L_dy))
      (g := fun p => (Nat.log 2 p.1, Nat.log 2 p.2)) hmaps_dy (f := fun p => F p.1 p.2)).symm
    rw [hpart_dy]
    have hlogX_ge6000 : 6000 ≤ Real.log X := by
      have := Real.log_le_log (Real.exp_pos 6000) (le_trans hX₀_ge_exp hX_big)
      rwa [Real.log_exp] at this
    have hbox_bd : ∀ ij ∈ (range L_dy) ×ˢ (range L_dy),
        ‖∑ p ∈ S_hyp.filter (fun p => (Nat.log 2 p.1, Nat.log 2 p.2) = ij), F p.1 p.2‖ ≤
          200 * (C_t2 + 1) * X ^ (1 - c_II / 4) * (Real.log X) ^ 15 := by
      intro ⟨i, j⟩ _
      set B_ij := S_hyp.filter (fun p => (Nat.log 2 p.1, Nat.log 2 p.2) = (i, j))
      by_cases hempty : B_ij.Nonempty
      · rcases hempty with ⟨⟨m₀, k₀⟩, hmk₀⟩
        set M₀ := 2 ^ i
        set N₀ := 2 ^ j
        have hM₀_ge1 : 1 ≤ M₀ := Nat.one_le_pow i 2 (by norm_num)
        have hN₀_ge1 : 1 ≤ N₀ := Nat.one_le_pow j 2 (by norm_num)
        have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_ge1
        have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀_ge1
        have hmem_box : ∀ p ∈ B_ij, M₀ ≤ p.1 ∧ p.1 < 2 * M₀ ∧ N₀ ≤ p.2 ∧ p.2 < 2 * N₀ ∧
            U < p.1 ∧ U < p.2 ∧ p.1 * p.2 < N_top := by
          intro p hp
          have hp1 := (mem_filter.mp hp).1
          have hp2 := (mem_filter.mp hp).2
          have hi_eq : Nat.log 2 p.1 = i := congrArg Prod.fst hp2
          have hj_eq : Nat.log 2 p.2 = j := congrArg Prod.snd hp2
          have hS := mem_filter.mp hp1
          have h1 := (mem_product.mp hS.1).1; have h2 := (mem_product.mp hS.1).2
          have hm_ne : p.1 ≠ 0 := by have := (mem_Ico.mp h1).1; omega
          have hk_ne : p.2 ≠ 0 := by have := (mem_Ico.mp h2).1; omega
          refine ⟨?_, ?_, ?_, ?_, hS.2.1, hS.2.2.1, hS.2.2.2⟩
          · dsimp [M₀]; rw [← hi_eq]; exact Nat.pow_log_le_self 2 hm_ne
          · rw [show 2 * M₀ = 2 ^ (i + 1) by dsimp [M₀]; ring, ← hi_eq]
            exact Nat.lt_pow_succ_log_self (by norm_num) p.1
          · dsimp [N₀]; rw [← hj_eq]; exact Nat.pow_log_le_self 2 hk_ne
          · rw [show 2 * N₀ = 2 ^ (j + 1) by dsimp [N₀]; ring, ← hj_eq]
            exact Nat.lt_pow_succ_log_self (by norm_num) p.2
        have hmk₀_p := hmem_box (m₀, k₀) hmk₀
        have hMN_lt_X : (M₀ : ℝ) * (N₀ : ℝ) < X := by
          have h1 : M₀ * N₀ < N_top := lt_of_le_of_lt (Nat.mul_le_mul hmk₀_p.1 hmk₀_p.2.2.1) hmk₀_p.2.2.2.2.2.2
          simpa [Nat.cast_mul] using Nat.lt_ceil.mp h1
        by_cases hsmall : (M₀ : ℝ) * (N₀ : ℝ) ≤ X ^ (1 - c_II / 4)
        · calc ‖∑ p ∈ B_ij, F p.1 p.2‖
              ≤ ∑ p ∈ B_ij, ‖F p.1 p.2‖ := norm_sum_le _ _
            _ ≤ ∑ p ∈ (Ico M₀ (2 * M₀)) ×ˢ (Ico N₀ (2 * N₀)),
                  ((Nat.divisors p.1).card : ℝ) * (Real.log X + 1) := by
                have hsub : B_ij ⊆ (Ico M₀ (2 * M₀)) ×ˢ (Ico N₀ (2 * N₀)) := fun p hp => by
                  have h := hmem_box p hp
                  exact mem_product.mpr ⟨mem_Ico.mpr ⟨h.1, h.2.1⟩, mem_Ico.mpr ⟨h.2.2.1, h.2.2.2.1⟩⟩
                refine le_trans (Finset.sum_le_sum fun p hp => ?_)
                  (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
                have h := hmem_box p hp
                have hp1_pos : 1 ≤ p.1 := le_trans hM₀_ge1 h.1
                have hp2_pos : 1 ≤ p.2 := le_trans hN₀_ge1 h.2.2.1
                have hp1_X : (p.1 : ℝ) ≤ X := le_of_lt (Nat.lt_ceil.mp (lt_of_le_of_lt (Nat.le_mul_of_pos_right p.1 hp2_pos) h.2.2.2.2.2.2))
                have hp2_X : (p.2 : ℝ) ≤ X := le_of_lt (Nat.lt_ceil.mp (lt_of_le_of_lt (Nat.le_mul_of_pos_left p.2 hp1_pos) h.2.2.2.2.2.2))
                dsimp [F]; rw [norm_mul, norm_mul, ePhase_norm, mul_one]
                exact mul_le_mul (ha p.1 hp1_pos hp1_X) (hb_bd p.2 hp2_pos hp2_X) (norm_nonneg _) (Nat.cast_nonneg _)
            _ = (∑ m ∈ Ico M₀ (2 * M₀), ((Nat.divisors m).card : ℝ)) *
                ((Ico N₀ (2 * N₀)).card : ℝ) * (Real.log X + 1) := by
                rw [Finset.sum_product]; simp_rw [Finset.sum_const, nsmul_eq_mul]; rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
            _ ≤ (2 * (M₀ : ℝ) * (1 + Real.log (2 * (M₀ : ℝ)))) * (N₀ : ℝ) * (Real.log X + 1) := by
                have hcardN : ((Ico N₀ (2 * N₀)).card : ℝ) = (N₀ : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast (by omega : 2 * N₀ - N₀ = N₀)
                rw [hcardN]
                have hsumM : ∑ m ∈ Ico M₀ (2 * M₀), ((Nat.divisors m).card : ℝ) ≤
                    2 * (M₀ : ℝ) * (1 + Real.log (2 * (M₀ : ℝ))) := by
                  have hsub : Ico M₀ (2 * M₀) ⊆ Icc 1 (2 * M₀) := fun m hm =>
                    mem_Icc.mpr ⟨by have := (mem_Ico.mp hm).1; omega, (mem_Ico.mp hm).2.le⟩
                  have h1 := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _)
                    (sum_card_divisors_le (by omega : 1 ≤ 2 * M₀))
                  simpa [Nat.cast_mul] using h1
                have hnn : 0 ≤ (N₀ : ℝ) * (Real.log X + 1) := by positivity
                have hmul := mul_le_mul_of_nonneg_right hsumM hnn
                linarith
            _ ≤ 200 * (C_t2 + 1) * X ^ (1 - c_II / 4) * (Real.log X) ^ 15 := by
                have hM_le_X : (M₀ : ℝ) ≤ X := by have h1 : (1 : ℝ) ≤ (N₀ : ℝ) := (by exact_mod_cast hN₀_ge1); have h2 := mul_le_mul_of_nonneg_left h1 hM₀_pos.le; linarith
                have hlog2M : 1 + Real.log (2 * (M₀ : ℝ)) ≤ 3 * Real.log X := by
                  have h1 := Real.log_le_log (by positivity) (show 2 * (M₀ : ℝ) ≤ 2 * X by linarith)
                  rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
                  have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
                  linarith
                have hlog1 : Real.log X + 1 ≤ 2 * Real.log X := by linarith
                have hprod : 2 * (M₀ : ℝ) * (1 + Real.log (2 * (M₀ : ℝ))) * (N₀ : ℝ) * (Real.log X + 1) ≤
                    12 * ((M₀ : ℝ) * (N₀ : ℝ)) * (Real.log X) ^ 2 := by
                  have hmul := mul_le_mul hlog2M hlog1 (by positivity) (by positivity)
                  have h2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 * ((M₀ : ℝ) * (N₀ : ℝ)) by positivity)
                  linarith
                have hpow_le : (Real.log X) ^ 2 ≤ (Real.log X) ^ 15 :=
                  pow_le_pow_right₀ (by linarith) (by norm_num)
                have h12 : 12 * ((M₀ : ℝ) * (N₀ : ℝ)) * (Real.log X) ^ 2 ≤ 12 * X ^ (1 - c_II / 4) * (Real.log X) ^ 15 := by
                  have := mul_le_mul hsmall hpow_le (sq_nonneg _) (by positivity)
                  linarith
                have hnn2 : 0 ≤ X ^ (1 - c_II / 4) * (Real.log X) ^ 15 := by positivity
                have h200 : (12 : ℝ) ≤ 200 * (C_t2 + 1) := by linarith
                have hmul := mul_le_mul_of_nonneg_right h200 hnn2
                linarith
        · -- LARGE BOX: X^(1 - c_II / 4) < X' := M₀ * N₀ < X!
          push Not at hsmall
          set X' : ℝ := (M₀ : ℝ) * (N₀ : ℝ)
          have hX'_gt_half : X ^ (1 / 2 : ℝ) ≤ X' :=
            le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hsmall.le
          have hX'_ge4 : 4 ≤ X' := by
            have h64 : (8 : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
              have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 64) (le_trans hX₀_ge64 hX_big) (by norm_num : (0 : ℝ) ≤ 1 / 2)
              have h2 : (64 : ℝ) ^ (1 / 2 : ℝ) = 8 := by
                rw [show (64 : ℝ) = 8 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
              linarith
            linarith
          have hX'_pos : 0 < X' := by linarith
          have hlogX'_le : Real.log X' ≤ Real.log X := Real.log_le_log hX'_pos hMN_lt_X.le
          have hlogX'_ge3000 : 3000 ≤ Real.log X' := by
            have h1 := Real.log_le_log (by positivity) hX'_gt_half
            rw [Real.log_rpow hX_pos] at h1; linarith
          have hlogX_le_2logX' : Real.log X ≤ 2 * Real.log X' := by
            have h1 := Real.log_le_log (by positivity) hX'_gt_half
            rw [Real.log_rpow hX_pos] at h1; linarith
          set M₁ := max M₀ (U + 1)
          set N₁ := max N₀ (U + 1)
          have hM₁_ge1 : 1 ≤ M₁ := le_trans hM₀_ge1 (le_max_left _ _)
          have hN₁_ge1 : 1 ≤ N₁ := le_trans hN₀_ge1 (le_max_left _ _)
          have hM₁_lo : X' ^ η₀ ≤ (M₁ : ℝ) := by
            have h1 : X' ^ η₀ ≤ X ^ η₀ := Real.rpow_le_rpow hX'_pos.le hMN_lt_X.le hη₀_pos.le
            have h2 : X ^ η₀ ≤ ((U + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.lt_floor_add_one (X ^ η₀)]
            have h3 : ((U + 1 : ℕ) : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast le_max_right M₀ (U + 1)
            linarith
          have hN₁_lo : X' ^ η₀ ≤ (N₁ : ℝ) := by
            have h1 : X' ^ η₀ ≤ X ^ η₀ := Real.rpow_le_rpow hX'_pos.le hMN_lt_X.le hη₀_pos.le
            have h2 : X ^ η₀ ≤ ((U + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.lt_floor_add_one (X ^ η₀)]
            have h3 : ((U + 1 : ℕ) : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast le_max_right N₀ (U + 1)
            linarith
          have hM₁_le_2M₀ : M₁ ≤ 2 * M₀ := max_le (by omega) (by have := hmk₀_p.2.2.2.2.1; have := hmk₀_p.2.1; omega)
          have hN₁_le_2N₀ : N₁ ≤ 2 * N₀ := max_le (by omega) (by have := hmk₀_p.2.2.2.2.2.1; have := hmk₀_p.2.2.2.1; omega)
          have hM₁N₁_lo : X' / 4 ≤ (M₁ : ℝ) * (N₁ : ℝ) := by
            have h1 : X' ≤ (M₁ : ℝ) * (N₁ : ℝ) :=
              mul_le_mul (by exact_mod_cast le_max_left M₀ (U + 1)) (by exact_mod_cast le_max_left N₀ (U + 1)) hN₀_pos.le (by positivity)
            linarith
          have hM₁N₁_hi : (M₁ : ℝ) * (N₁ : ℝ) ≤ 4 * X' := by
            have h1 : (M₁ : ℝ) * (N₁ : ℝ) ≤ (2 * (M₀ : ℝ)) * (2 * (N₀ : ℝ)) :=
              mul_le_mul (by exact_mod_cast hM₁_le_2M₀) (by exact_mod_cast hN₁_le_2N₀) (by positivity) (by positivity)
            dsimp [X']; linarith
          have hU1_le_sqrtX' : ((U + 1 : ℕ) : ℝ) ≤ X' ^ (1 / 2 : ℝ) := by
            have h1 : X ^ (7 / 8 : ℝ) ≤ X' :=
              le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hsmall.le
            have h2 : X ^ (7 / 16 : ℝ) ≤ X' ^ (1 / 2 : ℝ) := by
              have := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
              rw [← Real.rpow_mul hX_pos.le] at this; norm_num at this; exact this
            have h2_le : (2 : ℝ) ≤ X ^ (3 / 16 : ℝ) := by
              have hlog_eq : Real.log (X ^ (3 / 16 : ℝ)) = (3 / 16 : ℝ) * Real.log X := by
                rw [Real.log_rpow hX_pos]
              have hle : Real.log 2 ≤ Real.log (X ^ (3 / 16 : ℝ)) := by
                rw [hlog_eq]; linarith [Real.log_two_lt_d9]
              exact (Real.log_le_log_iff (by norm_num) (by positivity)).mp hle
            have h3 : 2 * X ^ (1 / 4 : ℝ) ≤ X ^ (7 / 16 : ℝ) := by
              calc 2 * X ^ (1 / 4 : ℝ) ≤ X ^ (3 / 16 : ℝ) * X ^ (1 / 4 : ℝ) :=
                    mul_le_mul_of_nonneg_right h2_le (by positivity)
                _ = X ^ (3 / 16 + 1 / 4 : ℝ) := (Real.rpow_add hX_pos _ _).symm
                _ = X ^ (7 / 16 : ℝ) := by norm_num
            have hU_le : ((U + 1 : ℕ) : ℝ) ≤ X ^ η₀ + 1 := by push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ X ^ η₀)]
            have hX_eta : X ^ η₀ ≤ X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hη₀_le
            have h1_le : (1 : ℝ) ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
            linarith
          set Q : ℕ := Nat.floor (X' ^ (c_II / 2))
          have hX'_c2_ge4 : 4 ≤ X' ^ (c_II / 2) := by
            have h1 : (16 : ℝ) ^ (2 / c_II) ≤ X := le_trans (le_max_right _ _) hX_big
            have h2 : (16 : ℝ) ≤ X ^ (c_II / 2) := by
              have := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ c_II / 2)
              rw [← Real.rpow_mul (by positivity)] at this
              have hexp : (2 / c_II) * (c_II / 2) = 1 := by field_simp [hc_II_pos.ne']
              rw [hexp, Real.rpow_one] at this; exact this
            have h3 : X ^ (c_II / 4) ≤ X' ^ (c_II / 2) := by
              have := Real.rpow_le_rpow (by positivity) hX'_gt_half (by positivity : 0 ≤ c_II / 2)
              rw [← Real.rpow_mul hX_pos.le, show (1 / 2 : ℝ) * (c_II / 2) = c_II / 4 by ring] at this; exact this
            have h4 : (4 : ℝ) ≤ X ^ (c_II / 4) := by
              have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
              rw [← Real.rpow_mul hX_pos.le] at this
              have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
                rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
              have heq : (c_II / 2) * (1 / 2 : ℝ) = c_II / 4 := by ring
              rw [h16, heq] at this; exact this
            linarith
          have hQ_ge4 : 4 ≤ Q := Nat.le_floor (show ((4 : ℕ) : ℝ) ≤ X' ^ (c_II / 2) by norm_num; exact hX'_c2_ge4)
          have hQ_ge1 : 1 ≤ Q := by omega
          have hQ_le_r : (Q : ℝ) ≤ X' ^ (c_II / 2) := Nat.floor_le (by positivity)
          have hQ_lb_r : X' ^ (c_II / 2) / 2 ≤ (Q : ℝ) := by
            have := Nat.lt_floor_add_one (X' ^ (c_II / 2))
            have hQ4 : (4 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge4
            linarith
          have hQ_le_M₁ : Q ≤ M₁ := by
            have h1 : (Q : ℝ) ≤ X' ^ η₀ := le_trans hQ_le_r (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
            exact_mod_cast le_trans h1 hM₁_lo
          have hQ_le_N₁ : Q ≤ N₁ := by
            have h1 : (Q : ℝ) ≤ X' ^ η₀ := le_trans hQ_le_r (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
            exact_mod_cast le_trans h1 hN₁_lo
          have hBij_eq : B_ij = ((Ico M₁ (2 * M₀)) ×ˢ (Ico N₁ (2 * N₀))).filter (fun p => p.1 * p.2 < N_top) := by
            ext ⟨m, k⟩
            simp only [B_ij, S_hyp, mem_filter, mem_product, mem_Ico, M₁, N₁, max_le_iff, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨⟨⟨hm1, _⟩, ⟨hk1, _⟩⟩, hmU, hkU, hmk⟩, hi_eq, hj_eq⟩
              refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hmk⟩
              · exact ⟨by dsimp [M₀]; rw [← hi_eq]; exact Nat.pow_log_le_self 2 (by omega), by omega⟩
              · rw [show 2 * M₀ = 2 ^ (i + 1) by dsimp [M₀]; ring, ← hi_eq]
                exact Nat.lt_pow_succ_log_self (by norm_num) m
              · exact ⟨by dsimp [N₀]; rw [← hj_eq]; exact Nat.pow_log_le_self 2 (by omega), by omega⟩
              · rw [show 2 * N₀ = 2 ^ (j + 1) by dsimp [N₀]; ring, ← hj_eq]
                exact Nat.lt_pow_succ_log_self (by norm_num) k
            · rintro ⟨⟨⟨⟨hm0, hmU⟩, hm2⟩, ⟨⟨hk0, hkU⟩, hk2⟩⟩, hmk⟩
              have hm1 : 1 ≤ m := by omega
              have hk1 : 1 ≤ k := by omega
              have hm_lt : m < N_top := by nlinarith
              have hk_lt : k < N_top := by nlinarith
              have hi_eq : Nat.log 2 m = i := by
                have hle : i ≤ Nat.log 2 m := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hm0
                have hlt : Nat.log 2 m < i + 1 := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (by
                  rw [show 2 ^ (i + 1) = 2 * M₀ by dsimp [M₀]; ring]; exact hm2)
                omega
              have hj_eq : Nat.log 2 k = j := by
                have hle : j ≤ Nat.log 2 k := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hk0
                have hlt : Nat.log 2 k < j + 1 := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (by
                  rw [show 2 ^ (j + 1) = 2 * N₀ by dsimp [N₀]; ring]; exact hk2)
                omega
              exact ⟨⟨⟨⟨hm1, hm_lt⟩, ⟨hk1, hk_lt⟩⟩, by omega, by omega, hmk⟩, hi_eq, hj_eq⟩
          have hI_M₁ : Ico M₁ (2 * M₀) ⊆ Icc M₁ (2 * M₁) := fun m hm => by
            rw [mem_Ico] at hm; rw [mem_Icc]; exact ⟨hm.1, by omega⟩
          have hI_N₁ : Ico N₁ (2 * N₀) ⊆ Icc N₁ (2 * N₁) := fun n hn => by
            rw [mem_Ico] at hn; rw [mem_Icc]; exact ⟨hn.1, by omega⟩
          -- Since U ≥ 4 (from X^η₀ ≥ 16^(c_II/2) ≥ 4), M₀ ≥ 2 and N₀ ≥ 2, so 2 M₀ ≤ M₀ N₀ < X and 2 N₀ ≤ M₀ N₀ < X!
          have h2M₀_le_X : (2 * M₀ : ℝ) ≤ X := by
            have hN_ge2 : (2 : ℝ) ≤ (N₀ : ℝ) := by
              have h1 : (4 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast le_trans hQ_ge4 hQ_le_N₁
              have h2 : (N₁ : ℝ) ≤ 2 * (N₀ : ℝ) := by exact_mod_cast hN₁_le_2N₀
              linarith
            have hmul := mul_le_mul_of_nonneg_left hN_ge2 hM₀_pos.le
            linarith
          have h2N₀_le_X : (2 * N₀ : ℝ) ≤ X := by
            have hM_ge2 : (2 : ℝ) ≤ (M₀ : ℝ) := by
              have h1 : (4 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast le_trans hQ_ge4 hQ_le_M₁
              have h2 : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁_le_2M₀
              linarith
            have hmul := mul_le_mul_of_nonneg_right hM_ge2 hN₀_pos.le
            linarith
          -- Moment bounds on a (over Ico M₁ (2 M₀)) and b (over Ico N₁ (2 N₀)) at scale X' (A = 20)!
          have ha_L4 : ∀ s : Finset ℕ, s ⊆ Ico M₁ (2 * M₀) → ∑ m ∈ s, ‖a m‖ ^ 4 ≤ (M₁ : ℝ) * (Real.log X') ^ 20 := by
            intro s hs
            have hs_Icc : s ⊆ Icc 1 (2 * M₁) := fun m hm => by
              have := mem_Ico.mp (hs hm); exact mem_Icc.mpr ⟨by omega, by omega⟩
            have h1 : ∑ m ∈ s, ‖a m‖ ^ 4 ≤ ∑ m ∈ Icc 1 (2 * M₁), ((Nat.divisors m).card : ℝ) ^ 4 := by
              refine le_trans (Finset.sum_le_sum fun m hm => ?_)
                (Finset.sum_le_sum_of_subset_of_nonneg hs_Icc fun _ _ _ => by positivity)
              have hmI := mem_Ico.mp (hs hm)
              have hm_X : (m : ℝ) ≤ X := le_trans (by exact_mod_cast hmI.2.le) h2M₀_le_X
              exact pow_le_pow_left₀ (norm_nonneg _) (ha m (by omega) hm_X) 4
            have h2 := sum_divisors_pow_le (N := 2 * M₁) (by omega) 4
            have hlog2M₁ : 1 + Real.log ((2 * M₁ : ℕ) : ℝ) ≤ 4 * Real.log X' := by
              have hle : ((2 * M₁ : ℕ) : ℝ) ≤ 2 * X := by
                have : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁_le_2M₀
                push_cast; linarith
              have hl := Real.log_le_log (by positivity) hle
              rw [Real.log_mul (by norm_num) hX_pos.ne'] at hl
              have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
              linarith
            have hpow16 : 2 * (1 + Real.log ((2 * M₁ : ℕ) : ℝ)) ^ 16 ≤ (Real.log X') ^ 20 := by
              have h3 : (1 + Real.log ((2 * M₁ : ℕ) : ℝ)) ^ 16 ≤ (4 * Real.log X') ^ 16 :=
                pow_le_pow_left₀ (by have : 0 ≤ Real.log ((2 * M₁ : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * M₁)); linarith) hlog2M₁ 16
              rw [mul_pow] at h3
              have hnum : (2 : ℝ) * 4 ^ 16 ≤ (Real.log X') ^ 4 := by
                have h4 : (3000 : ℝ) ^ 4 ≤ (Real.log X') ^ 4 := pow_le_pow_left₀ (by norm_num) hlogX'_ge3000 4
                norm_num at h4 ⊢; linarith
              have hmul := mul_le_mul_of_nonneg_right hnum (pow_nonneg (by linarith : 0 ≤ Real.log X') 16)
              have heq : (Real.log X') ^ 4 * (Real.log X') ^ 16 = (Real.log X') ^ 20 := by ring
              linarith
            calc ∑ m ∈ s, ‖a m‖ ^ 4
                ≤ ((2 * M₁ : ℕ) : ℝ) * (1 + Real.log ((2 * M₁ : ℕ) : ℝ)) ^ (2 ^ 4) := le_trans h1 h2
              _ = (M₁ : ℝ) * (2 * (1 + Real.log ((2 * M₁ : ℕ) : ℝ)) ^ 16) := by push_cast; ring
              _ ≤ (M₁ : ℝ) * (Real.log X') ^ 20 := mul_le_mul_of_nonneg_left hpow16 (Nat.cast_nonneg _)
          have ha_L2 : ∀ s : Finset ℕ, s ⊆ Ico M₁ (2 * M₀) → ∑ m ∈ s, ‖a m‖ ^ 2 ≤ (M₁ : ℝ) * (Real.log X') ^ 20 := by
            intro s hs
            have hs_Icc : s ⊆ Icc 1 (2 * M₁) := fun m hm => by
              have := mem_Ico.mp (hs hm); exact mem_Icc.mpr ⟨by omega, by omega⟩
            have hsq : ∑ m ∈ s, ‖a m‖ ^ 2 ≤ ∑ m ∈ Icc 1 (2 * M₁), ((Nat.divisors m).card : ℝ) ^ 2 := by
              refine le_trans (Finset.sum_le_sum fun m hm => ?_)
                (Finset.sum_le_sum_of_subset_of_nonneg hs_Icc fun _ _ _ => by positivity)
              have hmI := mem_Ico.mp (hs hm)
              have hm_X : (m : ℝ) ≤ X := le_trans (by exact_mod_cast hmI.2.le) h2M₀_le_X
              exact pow_le_pow_left₀ (norm_nonneg _) (ha m (by omega) hm_X) 2
            have h2 := sum_divisors_pow_le (N := 2 * M₁) (by omega) 2
            have hlog2M₁ : 1 + Real.log ((2 * M₁ : ℕ) : ℝ) ≤ 4 * Real.log X' := by
              have hle : ((2 * M₁ : ℕ) : ℝ) ≤ 2 * X := by
                have : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁_le_2M₀
                push_cast; linarith
              have hl := Real.log_le_log (by positivity) hle
              rw [Real.log_mul (by norm_num) hX_pos.ne'] at hl
              have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
              linarith
            have hpow4 : 2 * (1 + Real.log ((2 * M₁ : ℕ) : ℝ)) ^ 4 ≤ (Real.log X') ^ 20 := by
              have h3 : (1 + Real.log ((2 * M₁ : ℕ) : ℝ)) ^ 4 ≤ (4 * Real.log X') ^ 4 :=
                pow_le_pow_left₀ (by have : 0 ≤ Real.log ((2 * M₁ : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * M₁)); linarith) hlog2M₁ 4
              rw [mul_pow] at h3
              have hnum : (2 : ℝ) * 4 ^ 4 ≤ (Real.log X') ^ 16 := by
                have h4 : (3000 : ℝ) ^ 16 ≤ (Real.log X') ^ 16 := pow_le_pow_left₀ (by norm_num) hlogX'_ge3000 16
                norm_num at h4 ⊢; linarith
              have hmul := mul_le_mul_of_nonneg_right hnum (pow_nonneg (by linarith : 0 ≤ Real.log X') 4)
              have heq : (Real.log X') ^ 16 * (Real.log X') ^ 4 = (Real.log X') ^ 20 := by ring
              linarith
            calc ∑ m ∈ s, ‖a m‖ ^ 2
                ≤ ((2 * M₁ : ℕ) : ℝ) * (1 + Real.log ((2 * M₁ : ℕ) : ℝ)) ^ (2 ^ 2) := le_trans hsq h2
              _ = (M₁ : ℝ) * (2 * (1 + Real.log ((2 * M₁ : ℕ) : ℝ)) ^ 4) := by push_cast; ring
              _ ≤ (M₁ : ℝ) * (Real.log X') ^ 20 := mul_le_mul_of_nonneg_left hpow4 (Nat.cast_nonneg _)
          have hb_L4 : ∀ s : Finset ℕ, s ⊆ Ico N₁ (2 * N₀) → ∑ n ∈ s, ‖b n‖ ^ 4 ≤ (N₁ : ℝ) * (Real.log X') ^ 20 := by
            intro s hs
            have hcard : (s.card : ℝ) ≤ 2 * (N₁ : ℝ) := by
              have hc : s.card ≤ (Icc N₁ (2 * N₁)).card := Finset.card_le_card (Finset.Subset.trans hs hI_N₁)
              rw [Nat.card_Icc] at hc; exact_mod_cast (by omega : s.card ≤ 2 * N₁)
            have h1 : ∑ n ∈ s, ‖b n‖ ^ 4 ≤ (s.card : ℝ) * (Real.log X + 1) ^ 4 := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              refine Finset.sum_le_sum fun n hn => ?_
              have hnI := mem_Ico.mp (hs hn)
              have hn_X : (n : ℝ) ≤ X := le_trans (by exact_mod_cast hnI.2.le) h2N₀_le_X
              exact pow_le_pow_left₀ (norm_nonneg _) (hb_bd n (by omega) hn_X) 4
            have hlog_le : Real.log X + 1 ≤ 3 * Real.log X' := by linarith
            have hpow : 2 * (Real.log X + 1) ^ 4 ≤ (Real.log X') ^ 20 := by
              have h3 : (Real.log X + 1) ^ 4 ≤ (3 * Real.log X') ^ 4 := pow_le_pow_left₀ (by positivity) hlog_le 4
              rw [mul_pow] at h3
              have hnum : (2 : ℝ) * 3 ^ 4 ≤ (Real.log X') ^ 16 := by
                have h4 : (3000 : ℝ) ^ 16 ≤ (Real.log X') ^ 16 := pow_le_pow_left₀ (by norm_num) hlogX'_ge3000 16
                norm_num at h4 ⊢; linarith
              have hmul := mul_le_mul_of_nonneg_right hnum (pow_nonneg (by linarith : 0 ≤ Real.log X') 4)
              have heq : (Real.log X') ^ 16 * (Real.log X') ^ 4 = (Real.log X') ^ 20 := by ring
              linarith
            calc ∑ n ∈ s, ‖b n‖ ^ 4
                ≤ (2 * (N₁ : ℝ)) * (Real.log X + 1) ^ 4 := le_trans h1 (mul_le_mul_of_nonneg_right hcard (by positivity))
              _ = (N₁ : ℝ) * (2 * (Real.log X + 1) ^ 4) := by ring
              _ ≤ (N₁ : ℝ) * (Real.log X') ^ 20 := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
          have hb_L2 : ∀ s : Finset ℕ, s ⊆ Ico N₁ (2 * N₀) → ∑ n ∈ s, ‖b n‖ ^ 2 ≤ (N₁ : ℝ) * (Real.log X') ^ 20 := by
            intro s hs
            have hcard : (s.card : ℝ) ≤ 2 * (N₁ : ℝ) := by
              have hc : s.card ≤ (Icc N₁ (2 * N₁)).card := Finset.card_le_card (Finset.Subset.trans hs hI_N₁)
              rw [Nat.card_Icc] at hc; exact_mod_cast (by omega : s.card ≤ 2 * N₁)
            have h1 : ∑ n ∈ s, ‖b n‖ ^ 2 ≤ (s.card : ℝ) * (Real.log X + 1) ^ 2 := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              refine Finset.sum_le_sum fun n hn => ?_
              have hnI := mem_Ico.mp (hs hn)
              have hn_X : (n : ℝ) ≤ X := le_trans (by exact_mod_cast hnI.2.le) h2N₀_le_X
              exact pow_le_pow_left₀ (norm_nonneg _) (hb_bd n (by omega) hn_X) 2
            have hlog_le : Real.log X + 1 ≤ 3 * Real.log X' := by linarith
            have hpow : 2 * (Real.log X + 1) ^ 2 ≤ (Real.log X') ^ 20 := by
              have h3 : (Real.log X + 1) ^ 2 ≤ (3 * Real.log X') ^ 2 := pow_le_pow_left₀ (by positivity) hlog_le 2
              rw [mul_pow] at h3
              have hnum : (2 : ℝ) * 3 ^ 2 ≤ (Real.log X') ^ 18 := by
                have h4 : (3000 : ℝ) ^ 18 ≤ (Real.log X') ^ 18 := pow_le_pow_left₀ (by norm_num) hlogX'_ge3000 18
                norm_num at h4 ⊢; linarith
              have hmul := mul_le_mul_of_nonneg_right hnum (pow_nonneg (by linarith : 0 ≤ Real.log X') 2)
              have heq : (Real.log X') ^ 18 * (Real.log X') ^ 2 = (Real.log X') ^ 20 := by ring
              linarith
            calc ∑ n ∈ s, ‖b n‖ ^ 2
                ≤ (2 * (N₁ : ℝ)) * (Real.log X + 1) ^ 2 := le_trans h1 (mul_le_mul_of_nonneg_right hcard (by positivity))
              _ = (N₁ : ℝ) * (2 * (Real.log X + 1) ^ 2) := by ring
              _ ≤ (N₁ : ℝ) * (Real.log X') ^ 20 := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
          -- Apply type2_box_strip_le on whichever side is ≤ X'^(1/2)!
          have hbox_main : ‖∑ p ∈ B_ij, F p.1 p.2‖ ≤
              ((Q + 1 : ℕ) : ℝ) * (C_t2 * X' ^ (1 - c_II)) +
              20 * (M₁ : ℝ) * (N₁ : ℝ) * (Real.log X') ^ 15 / Real.sqrt (Q : ℝ) := by
            rw [hBij_eq]
            set a' : ℕ → ℂ := fun m => if m ∈ Ico M₁ (2 * M₀) then a m else 0
            set b' : ℕ → ℂ := fun n => if n ∈ Ico N₁ (2 * N₀) then b n else 0
            have ha'_L2 : ∀ s : Finset ℕ, ∑ m ∈ s, ‖a' m‖ ^ 2 ≤ (M₁ : ℝ) * (Real.log X') ^ 20 := by
              intro s
              have h1 : ∑ m ∈ s, ‖a' m‖ ^ 2 = ∑ m ∈ s.filter (fun m => m ∈ Ico M₁ (2 * M₀)), ‖a m‖ ^ 2 := by
                rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun m _ => by dsimp [a']; split_ifs <;> simp
              rw [h1]; exact ha_L2 _ (fun m hm => (mem_filter.mp hm).2)
            have ha'_L4 : ∀ s : Finset ℕ, ∑ m ∈ s, ‖a' m‖ ^ 4 ≤ (M₁ : ℝ) * (Real.log X') ^ 20 := by
              intro s
              have h1 : ∑ m ∈ s, ‖a' m‖ ^ 4 = ∑ m ∈ s.filter (fun m => m ∈ Ico M₁ (2 * M₀)), ‖a m‖ ^ 4 := by
                rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun m _ => by dsimp [a']; split_ifs <;> simp
              rw [h1]; exact ha_L4 _ (fun m hm => (mem_filter.mp hm).2)
            have hb'_L2 : ∀ s : Finset ℕ, ∑ n ∈ s, ‖b' n‖ ^ 2 ≤ (N₁ : ℝ) * (Real.log X') ^ 20 := by
              intro s
              have h1 : ∑ n ∈ s, ‖b' n‖ ^ 2 = ∑ n ∈ s.filter (fun n => n ∈ Ico N₁ (2 * N₀)), ‖b n‖ ^ 2 := by
                rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun n _ => by dsimp [b']; split_ifs <;> simp
              rw [h1]; exact hb_L2 _ (fun n hn => (mem_filter.mp hn).2)
            have hb'_L4 : ∀ s : Finset ℕ, ∑ n ∈ s, ‖b' n‖ ^ 4 ≤ (N₁ : ℝ) * (Real.log X') ^ 20 := by
              intro s
              have h1 : ∑ n ∈ s, ‖b' n‖ ^ 4 = ∑ n ∈ s.filter (fun n => n ∈ Ico N₁ (2 * N₀)), ‖b n‖ ^ 4 := by
                rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun n _ => by dsimp [b']; split_ifs <;> simp
              rw [h1]; exact hb_L4 _ (fun n hn => (mem_filter.mp hn).2)
            have hF_eq : ∑ p ∈ ((Ico M₁ (2 * M₀)) ×ˢ (Ico N₁ (2 * N₀))).filter (fun p => p.1 * p.2 < N_top), F p.1 p.2 =
                ∑ p ∈ ((Ico M₁ (2 * M₀)) ×ˢ (Ico N₁ (2 * N₀))).filter (fun p => p.1 * p.2 < N_top),
                  a' p.1 * b' p.2 * ePhase (γ * (mrSum0 m_seq (p.1 * p.2) : ℝ) + α * ((p.1 * p.2 : ℕ) : ℝ)) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              have hp1 := mem_product.mp (mem_filter.mp hp).1
              dsimp [F, a', b']; simp [hp1.1, hp1.2]
            rw [hF_eq]
            by_cases hdir : (M₀ : ℝ) ≤ X' ^ (1 / 2 : ℝ)
            · have hM₁_hi : (M₁ : ℝ) ≤ X' ^ (1 / 2 : ℝ) := by
                dsimp [M₁]; rw [Nat.cast_max]; exact max_le_iff.mpr ⟨hdir, hU1_le_sqrtX'⟩
              refine type2_box_strip_le hX'_ge4 (by positivity) hM₁_ge1 hN₁_ge1 hQ_ge1 hQ_le_M₁ hQ_le_N₁
                hI_M₁ hI_N₁ a' b' (fun m n => ePhase (γ * (mrSum0 m_seq (m * n) : ℝ) + α * ((m * n : ℕ) : ℝ)))
                (fun _ _ => ePhase_norm _) (ha'_L2 _) (hb'_L4 _) ?_
              intro a_lo a_hi b_lo b_hi hIa hIb
              exact h_t2 X' (by linarith) α M₁ N₁ a_lo a_hi b_lo b_hi hM₁_ge1 hN₁_ge1
                hM₁N₁_lo hM₁N₁_hi hM₁_lo hM₁_hi hIa hIb a' b' (by simpa using ha'_L2 _) (by simpa using hb'_L4 _)
            · push Not at hdir
              have hN₀_hi : (N₀ : ℝ) ≤ X' ^ (1 / 2 : ℝ) := by
                have h1 : X' = X' ^ (1 / 2 : ℝ) * X' ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hX'_pos]; norm_num
                by_contra hgt; push Not at hgt
                have h2 := mul_lt_mul'' hdir hgt (by positivity) (by positivity)
                dsimp [X'] at h1; linarith
              have hN₁_hi : (N₁ : ℝ) ≤ X' ^ (1 / 2 : ℝ) := by
                dsimp [N₁]; rw [Nat.cast_max]; exact max_le_iff.mpr ⟨hN₀_hi, hU1_le_sqrtX'⟩
              have hswap : ∑ p ∈ ((Ico M₁ (2 * M₀)) ×ˢ (Ico N₁ (2 * N₀))).filter (fun p => p.1 * p.2 < N_top),
                    a' p.1 * b' p.2 * ePhase (γ * (mrSum0 m_seq (p.1 * p.2) : ℝ) + α * ((p.1 * p.2 : ℕ) : ℝ)) =
                  ∑ p ∈ ((Ico N₁ (2 * N₀)) ×ˢ (Ico M₁ (2 * M₀))).filter (fun p => p.1 * p.2 < N_top),
                    b' p.1 * a' p.2 * ePhase (γ * (mrSum0 m_seq (p.1 * p.2) : ℝ) + α * ((p.1 * p.2 : ℕ) : ℝ)) := by
                refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
                · intro p hp; rw [mem_filter, mem_product] at hp ⊢
                  exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [mul_comm]; exact hp.2⟩
                · intro p₁ _ p₂ _ heq; ext <;> [exact congrArg Prod.snd heq; exact congrArg Prod.fst heq]
                · intro q hq; rw [mem_filter, mem_product] at hq
                  exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_product.mpr ⟨hq.1.2, hq.1.1⟩, by rw [mul_comm]; exact hq.2⟩, rfl⟩
                · intro p _; simp only [mul_comm p.1 p.2, mul_comm (a' p.1) (b' p.2)]
              rw [hswap]
              have hres := type2_box_strip_le (N_top := N_top) hX'_ge4 (by positivity) hN₁_ge1 hM₁_ge1 hQ_ge1 hQ_le_N₁ hQ_le_M₁
                hI_N₁ hI_M₁ b' a' (fun n m => ePhase (γ * (mrSum0 m_seq (n * m) : ℝ) + α * ((n * m : ℕ) : ℝ)))
                (fun _ _ => ePhase_norm _) (hb'_L2 _) (ha'_L4 _) (fun a_lo a_hi b_lo b_hi hIa hIb =>
                  h_t2 X' (by linarith) α N₁ M₁ a_lo a_hi b_lo b_hi hN₁_ge1 hM₁_ge1
                    (by linarith) (by linarith) hN₁_lo hN₁_hi hIa hIb b' a' (by simpa using hb'_L2 _) (by simpa using ha'_L4 _))
              linarith [show 20 * (N₁ : ℝ) * (M₁ : ℝ) * (Real.log X') ^ 15 / Real.sqrt (Q : ℝ) =
                20 * (M₁ : ℝ) * (N₁ : ℝ) * (Real.log X') ^ 15 / Real.sqrt (Q : ℝ) by ring]
          -- Combine ((Q + 1) * C_t2 * X'^(1 - c_II) + 20 * M₁ * N₁ * (log X')^15 / √Q) ≤ 200 * (C_t2 + 1) * X^(1 - c_II/4) * (log X)^15!
          have hterm1 : ((Q + 1 : ℕ) : ℝ) * (C_t2 * X' ^ (1 - c_II)) ≤ 2 * C_t2 * X ^ (1 - c_II / 4) * (Real.log X) ^ 15 := by
            have hQ1 : ((Q + 1 : ℕ) : ℝ) ≤ 2 * X' ^ (c_II / 2) := by
              push_cast; have : (1 : ℝ) ≤ X' ^ (c_II / 2) := by linarith
              linarith
            have hX'_comb : X' ^ (c_II / 2) * X' ^ (1 - c_II) ≤ X ^ (1 - c_II / 4) := by
              rw [← Real.rpow_add hX'_pos]
              have h1 : X' ^ (c_II / 2 + (1 - c_II)) ≤ X' ^ (1 - c_II / 4) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              have h2 : X' ^ (1 - c_II / 4) ≤ X ^ (1 - c_II / 4) :=
                Real.rpow_le_rpow hX'_pos.le hMN_lt_X.le (by linarith)
              exact le_trans h1 h2
            have hlog15 : (1 : ℝ) ≤ (Real.log X) ^ 15 := one_le_pow₀ (by linarith)
            calc ((Q + 1 : ℕ) : ℝ) * (C_t2 * X' ^ (1 - c_II))
                ≤ (2 * X' ^ (c_II / 2)) * (C_t2 * X' ^ (1 - c_II)) := mul_le_mul_of_nonneg_right hQ1 (by positivity)
              _ = 2 * C_t2 * (X' ^ (c_II / 2) * X' ^ (1 - c_II)) := by ring
              _ ≤ 2 * C_t2 * X ^ (1 - c_II / 4) := mul_le_mul_of_nonneg_left hX'_comb (by positivity)
              _ ≤ 2 * C_t2 * X ^ (1 - c_II / 4) * (Real.log X) ^ 15 := by
                  have hnn : 0 ≤ 2 * C_t2 * X ^ (1 - c_II / 4) := by positivity
                  simpa using mul_le_mul_of_nonneg_left hlog15 hnn
          have hterm2 : 20 * (M₁ : ℝ) * (N₁ : ℝ) * (Real.log X') ^ 15 / Real.sqrt (Q : ℝ) ≤
              160 * X ^ (1 - c_II / 4) * (Real.log X) ^ 15 := by
            have hsqrtQ : X' ^ (c_II / 4) / 2 ≤ Real.sqrt (Q : ℝ) := by
              have h1 : Real.sqrt (X' ^ (c_II / 2) / 2) ≤ Real.sqrt (Q : ℝ) := Real.sqrt_le_sqrt hQ_lb_r
              have h2 : X' ^ (c_II / 4) / 2 ≤ Real.sqrt (X' ^ (c_II / 2) / 2) := by
                have hsq : (X' ^ (c_II / 4) / 2) ^ 2 ≤ X' ^ (c_II / 2) / 2 := by
                  rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hX'_pos.le]
                  have heq : c_II / 4 * ((2 : ℕ) : ℝ) = c_II / 2 := by push_cast; ring
                  rw [heq]; have : 0 ≤ X' ^ (c_II / 2) := by positivity
                  linarith
                exact Real.le_sqrt_of_sq_le hsq
              linarith
            have hdiv : 20 * (M₁ : ℝ) * (N₁ : ℝ) / Real.sqrt (Q : ℝ) ≤ 160 * X ^ (1 - c_II / 4) := by
              rw [div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hQ_ge1))]
              have h1 : 20 * (M₁ : ℝ) * (N₁ : ℝ) ≤ 80 * X' := by linarith
              have h2 : 80 * X' = 160 * X' ^ (1 - c_II / 4) * (X' ^ (c_II / 4) / 2) := by
                have hsplit : X' ^ (1 - c_II / 4) * X' ^ (c_II / 4) = X' := by
                  rw [← Real.rpow_add hX'_pos, sub_add_cancel, Real.rpow_one]
                linarith
              have h3 : 160 * X' ^ (1 - c_II / 4) * (X' ^ (c_II / 4) / 2) ≤
                  160 * X ^ (1 - c_II / 4) * Real.sqrt (Q : ℝ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX'_pos.le hMN_lt_X.le (by linarith)) (by norm_num))
                  hsqrtQ (by positivity) (by positivity)
              linarith
            have hlog_pow : (Real.log X') ^ 15 ≤ (Real.log X) ^ 15 := pow_le_pow_left₀ (by linarith) hlogX'_le 15
            calc 20 * (M₁ : ℝ) * (N₁ : ℝ) * (Real.log X') ^ 15 / Real.sqrt (Q : ℝ)
                = (20 * (M₁ : ℝ) * (N₁ : ℝ) / Real.sqrt (Q : ℝ)) * (Real.log X') ^ 15 := by ring
              _ ≤ (160 * X ^ (1 - c_II / 4)) * (Real.log X) ^ 15 :=
                  mul_le_mul hdiv hlog_pow (by positivity) (by positivity)
              _ = 160 * X ^ (1 - c_II / 4) * (Real.log X) ^ 15 := by ring
          have hnn_fin : 0 ≤ X ^ (1 - c_II / 4) * (Real.log X) ^ 15 := by positivity
          have h200 : 2 * C_t2 + 160 ≤ 200 * (C_t2 + 1) := by linarith
          have hmul := mul_le_mul_of_nonneg_right h200 hnn_fin
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty, norm_zero]
        positivity
    -- Sum hbox_bd over all (i, j) ∈ range L_dy ×ˢ range L_dy
    have hsum_dy : ‖∑ ij ∈ (range L_dy) ×ˢ (range L_dy),
          ∑ p ∈ S_hyp.filter (fun p => (Nat.log 2 p.1, Nat.log 2 p.2) = ij), F p.1 p.2‖ ≤
        ((L_dy : ℝ) ^ 2) * (200 * (C_t2 + 1) * X ^ (1 - c_II / 4) * (Real.log X) ^ 15) := by
      calc _ ≤ ∑ ij ∈ (range L_dy) ×ˢ (range L_dy),
              ‖∑ p ∈ S_hyp.filter (fun p => (Nat.log 2 p.1, Nat.log 2 p.2) = ij), F p.1 p.2‖ := norm_sum_le _ _
        _ ≤ ∑ _ij ∈ (range L_dy) ×ˢ (range L_dy), (200 * (C_t2 + 1) * X ^ (1 - c_II / 4) * (Real.log X) ^ 15) :=
            Finset.sum_le_sum hbox_bd
        _ = ((L_dy : ℝ) ^ 2) * (200 * (C_t2 + 1) * X ^ (1 - c_II / 4) * (Real.log X) ^ 15) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_range, Nat.cast_mul]; ring
    have hLsq : (L_dy : ℝ) ^ 2 ≤ 16 * (Real.log X) ^ 2 := by
      calc (L_dy : ℝ) ^ 2 ≤ (4 * Real.log X) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL_dy_le 2
        _ = 16 * (Real.log X) ^ 2 := by ring
    have hlog17 : (Real.log X) ^ 17 ≤ C_log * X ^ (c_II / 8) := by
      have h1 : (Real.log X) ^ (17 : ℝ) ≤ (Real.log X) ^ (20 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [show (Real.log X) ^ 17 = (Real.log X) ^ (17 : ℝ) by norm_cast]
      exact le_trans h1 (hC_log X hX)
    have hX_comb : X ^ (1 - c_II / 4) * X ^ (c_II / 8) = X ^ (1 - c_II / 8) := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    calc _ ≤ (16 * (Real.log X) ^ 2) * (200 * (C_t2 + 1) * X ^ (1 - c_II / 4) * (Real.log X) ^ 15) :=
          le_trans hsum_dy (mul_le_mul_of_nonneg_right hLsq (by positivity))
      _ = 3200 * (C_t2 + 1) * X ^ (1 - c_II / 4) * (Real.log X) ^ 17 := by ring
      _ ≤ 3200 * (C_t2 + 1) * X ^ (1 - c_II / 4) * (C_log * X ^ (c_II / 8)) :=
          mul_le_mul_of_nonneg_left hlog17 (by positivity)
      _ = 3200 * (C_t2 + 1) * C_log * (X ^ (1 - c_II / 4) * X ^ (c_II / 8)) := by ring
      _ ≤ C_big * X ^ (1 - c_II / 8) := by
          rw [hX_comb]; dsimp [C_big]
          have hnn : 0 ≤ (C_t2 + 1) * C_log * X ^ (1 - c_II / 8) := by positivity
          have hmul := mul_le_mul_of_nonneg_right (show (3200 : ℝ) ≤ 4000 by norm_num) hnn
          linarith
      _ ≤ max C_big C_small * X ^ (1 - c_II / 8) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- BOUNDED X < X₀: trivial bound folds into C_small
    push Not at hX_big
    have hN_le : (N_top : ℝ) ≤ 2 * X₀ := by linarith [Nat.ceil_lt_add_one hX_pos.le]
    have htriv : ‖∑ p ∈ S_hyp, F p.1 p.2‖ ≤ (N_top : ℝ) ^ 3 * (Real.log X + 1) := by
      have hsub : S_hyp ⊆ (Ico 1 N_top) ×ˢ (Ico 1 N_top) := Finset.filter_subset _ _
      calc ‖∑ p ∈ S_hyp, F p.1 p.2‖
          ≤ ∑ p ∈ S_hyp, ‖F p.1 p.2‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ S_hyp, (N_top : ℝ) * (Real.log X + 1) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpS := mem_filter.mp hp
            have hp1 := mem_Ico.mp (mem_product.mp hpS.1).1
            have hp2 := mem_Ico.mp (mem_product.mp hpS.1).2
            have hp1_X : (p.1 : ℝ) ≤ X := le_of_lt (Nat.lt_ceil.mp (lt_of_le_of_lt (Nat.le_mul_of_pos_right p.1 hp2.1) hpS.2.2.2))
            have hp2_X : (p.2 : ℝ) ≤ X := le_of_lt (Nat.lt_ceil.mp (lt_of_le_of_lt (Nat.le_mul_of_pos_left p.2 hp1.1) hpS.2.2.2))
            have htau : ((Nat.divisors p.1).card : ℝ) ≤ (N_top : ℝ) := by
              have h1 : (Nat.divisors p.1).card ≤ p.1 := by
                calc (Nat.divisors p.1).card ≤ (Icc 1 p.1).card := Finset.card_le_card fun d hd => by
                      have := Nat.mem_divisors.mp hd
                      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos this.1 hp1.1, Nat.le_of_dvd hp1.1 this.1⟩
                  _ = p.1 := by rw [Nat.card_Icc]; omega
              exact_mod_cast le_trans h1 hp1.2.le
            dsimp [F]; rw [norm_mul, norm_mul, ePhase_norm, mul_one]
            exact mul_le_mul (le_trans (ha p.1 hp1.1 hp1_X) htau) (hb_bd p.2 hp2.1 hp2_X) (norm_nonneg _) (Nat.cast_nonneg _)
        _ = (S_hyp.card : ℝ) * ((N_top : ℝ) * (Real.log X + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((N_top : ℝ) ^ 2) * ((N_top : ℝ) * (Real.log X + 1)) := by
            have hcard : (S_hyp.card : ℝ) ≤ (N_top : ℝ) ^ 2 := by
              have h1 : S_hyp.card ≤ ((Ico 1 N_top) ×ˢ (Ico 1 N_top)).card := Finset.card_le_card hsub
              rw [Finset.card_product, Nat.card_Ico] at h1
              have h2 : (N_top - 1) * (N_top - 1) ≤ N_top * N_top := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
              have h3 : S_hyp.card ≤ N_top ^ 2 := by rw [sq]; exact le_trans h1 h2
              exact_mod_cast h3
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (N_top : ℝ) ^ 3 * (Real.log X + 1) := by ring
    have hlog_le : Real.log X + 1 ≤ Real.log X₀ + 2 := by linarith [Real.log_le_log hX_pos hX_big.le]
    have hN3 : (N_top : ℝ) ^ 3 ≤ 8 * X₀ ^ 3 := by
      calc (N_top : ℝ) ^ 3 ≤ (2 * X₀) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le 3
        _ = 8 * X₀ ^ 3 := by ring
    have h1_le_X : (1 : ℝ) ≤ X ^ (1 - c_II / 8) := Real.one_le_rpow (by linarith) (by linarith)
    have h1_le_X0 : (1 : ℝ) ≤ X₀ ^ (c_II / 8) := Real.one_le_rpow (by linarith) (by positivity)
    calc ‖∑ p ∈ S_hyp, F p.1 p.2‖
        ≤ (8 * X₀ ^ 3) * (Real.log X₀ + 2) := le_trans htriv (mul_le_mul hN3 hlog_le (by positivity) (by positivity))
      _ ≤ C_small * 1 := by
          dsimp [C_small]
          have hnn : 0 ≤ 8 * X₀ ^ 3 * (Real.log X₀ + 2) := by
            have : 0 < Real.log X₀ := Real.log_pos (by linarith); positivity
          have hmul := mul_le_mul_of_nonneg_left h1_le_X0 hnn
          linarith
      _ ≤ C_small * X ^ (1 - c_II / 8) := mul_le_mul_of_nonneg_left h1_le_X (by
          dsimp [C_small]; have : 0 < Real.log X₀ := Real.log_pos (by linarith); positivity)
      _ ≤ max C_big C_small * X ^ (1 - c_II / 8) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end DigitSums.D14W26Type2Hyp
