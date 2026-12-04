/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L058 (Paper D14 / P17 `sarnak_numeration_and_cantor_divisors.tex`, §6,
`\label{lem:cantor_l1_level}`):
Uniform-in-Shift Scale-Truncated `L¹` Large-Sieve Level of Distribution on Missing-Digit
Cantor Sets `𝒜_D(R)`.

Built on `DigitSums.D14MixedRadix`, `DigitSums.D14BlockCore`, `DigitSums.D14V15NewLemmas`,
and `DigitSums.DivisorBound` (reusing `cantorSet`, `card_cantorSet`, `psiD`, `cantorFourier`,
`cantorFourier_eq_prod`, `cantorFourier_split_norm_le`, `cantorFourier_L1_le`,
`cantorFourier_deriv_L1_le`, and `lemma_divisor`).

Completely unconditional (0 external `Prop` hypotheses, 0 `sorry`, 0 `axiom`, 0 `native_decide`).
-/
import Mathlib
import DigitSums.D14MixedRadix
import DigitSums.D14BlockCore
import DigitSums.D14V15NewLemmas
import DigitSums.DivisorBound

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D14CantorL1Level

open Finset BigOperators Real Complex MeasureTheory intervalIntegral
open DigitSums.TierCD11ExactHalf (eAdd eAdd_zero eAdd_add eAdd_int norm_eAdd)
open DigitSums.D14V15NewLemmas (cantorSet cantorSet_lt card_cantorSet psiD cantorFourier
  norm_psiD_le_one psiD_add_int cantorFourier_eq_prod cantorFourier_split_norm_le
  cantorFourier_L1_le cantorFourier_deriv_L1_le)

/-! ## Section 1: `k`-Fold Divisor Function `τ_k` and `L¹` Fourier Exponent `γ_D` -/

/-- The `k`-fold Dirichlet divisor function `τ_k(n)`:
`τ_0(n) = (if n = 1 then 1 else 0)`, `τ_1(n) = (if 1 ≤ n then 1 else 0)`,
`τ_{k+1}(n) = ∑_{d ∣ n} τ_k(d)`. -/
def tauK : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | 1, n => if 1 ≤ n then 1 else 0
  | k + 2, n => ∑ d ∈ n.divisors, tauK (k + 1) d

lemma tauK_one_of_pos {n : ℕ} (hn : 1 ≤ n) : tauK 1 n = 1 := by
  simp [tauK, hn]

lemma tauK_succ_eq {k n : ℕ} (hk : 1 ≤ k) :
    tauK (k + 1) n = ∑ d ∈ n.divisors, tauK k d := by
  cases k with
  | zero => omega
  | succ m => rfl

lemma tauK_zero_right (k : ℕ) : tauK k 0 = 0 := by
  cases k with
  | zero => simp [tauK]
  | succ m =>
    cases m with
    | zero => simp [tauK]
    | succ m' => simp [tauK]

lemma tauK_mono_dvd {k a b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) (hab : a ∣ b) :
    tauK k a ≤ tauK k b := by
  have ha : 1 ≤ a := Nat.pos_of_dvd_of_pos hab hb
  induction k, hk using Nat.le_induction generalizing a b with
  | base => simp [tauK, ha, hb]
  | succ m hm ih =>
    rw [tauK_succ_eq hm, tauK_succ_eq hm]
    refine Finset.sum_le_sum_of_subset ?_
    intro d hd
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨dvd_trans hd.1 hab, by omega⟩

/-- Submultiplicativity: `τ_k(a * b) ≤ τ_k(a) * τ_k(b)` for all `k ≥ 1`, `a, b ≥ 1`. -/
theorem tauK_mul_le {k : ℕ} (hk : 1 ≤ k) :
    ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → tauK k (a * b) ≤ tauK k a * tauK k b := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro a b ha hb
    have hab : 1 ≤ a * b := Nat.mul_pos ha hb
    simp [tauK, ha, hb, hab]
  | succ m hm ih =>
    intro a b ha hb
    rw [tauK_succ_eq hm, tauK_succ_eq hm, tauK_succ_eq hm, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    -- Every divisor `u ∣ a * b` factors as `u = u₁ * u₂` with `u₁ = gcd(u, a) ∣ a` and `u₂ = u / u₁ ∣ b`.
    let f : ℕ → ℕ × ℕ := fun u => (Nat.gcd u a, u / Nat.gcd u a)
    have hf_mem : ∀ u ∈ (a * b).divisors, f u ∈ a.divisors ×ˢ b.divisors := by
      intro u hu
      rw [Nat.mem_divisors] at hu
      rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
      refine ⟨⟨Nat.gcd_dvd_right u a, by omega⟩, ⟨?_, by omega⟩⟩
      have hgcd_pos : 0 < Nat.gcd u a := Nat.gcd_pos_of_pos_right u ha
      have hdiv : Nat.gcd u a ∣ u := Nat.gcd_dvd_left u a
      have hu_eq : u = Nat.gcd u a * (u / Nat.gcd u a) := (Nat.mul_div_cancel' hdiv).symm
      have hcop : Nat.Coprime (u / Nat.gcd u a) (a / Nat.gcd u a) := by
        have := Nat.coprime_div_gcd_div_gcd hgcd_pos
        exact this
      have hdvd_mul : (u / Nat.gcd u a) ∣ (a / Nat.gcd u a) * b := by
        have h1 : Nat.gcd u a * (u / Nat.gcd u a) ∣ Nat.gcd u a * ((a / Nat.gcd u a) * b) := by
          rw [← hu_eq, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right u a)]
          exact hu.1
        exact (mul_dvd_mul_iff_left hgcd_pos.ne').1 h1
      exact hcop.dvd_of_dvd_mul_left hdvd_mul
    have hf_inj : Set.InjOn f ↑((a * b).divisors) := by
      intro u₁ _ u₂ _ heq
      have h1 : Nat.gcd u₁ a = Nat.gcd u₂ a := congrArg Prod.fst heq
      have h2 : u₁ / Nat.gcd u₁ a = u₂ / Nat.gcd u₂ a := congrArg Prod.snd heq
      calc u₁ = Nat.gcd u₁ a * (u₁ / Nat.gcd u₁ a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u₁ a)).symm
        _ = Nat.gcd u₂ a * (u₂ / Nat.gcd u₂ a) := by rw [h2, h1]
        _ = u₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left u₂ a)
    calc ∑ u ∈ (a * b).divisors, tauK m u
        ≤ ∑ u ∈ (a * b).divisors, tauK m (f u).1 * tauK m (f u).2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hu_pos : 1 ≤ u := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.1 hu).1 (Nat.mul_pos ha hb)
          have hgcd_pos : 1 ≤ Nat.gcd u a := Nat.gcd_pos_of_pos_right u ha
          have hu_eq : u = (f u).1 * (f u).2 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u a)).symm
          have h2_pos : 1 ≤ (f u).2 := by
            by_contra h0; push Not at h0
            have : (f u).2 = 0 := by omega
            rw [this, mul_zero] at hu_eq; omega
          conv_lhs => rw [hu_eq]
          exact ih hgcd_pos h2_pos
      _ = ∑ p ∈ (a * b).divisors.image f, tauK m p.1 * tauK m p.2 :=
          (Finset.sum_image (f := fun p : ℕ × ℕ => tauK m p.1 * tauK m p.2) hf_inj).symm
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, tauK m p.1 * tauK m p.2 :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 hf_mem)

/-- Elementary upper bound `τ_k(n) ≤ τ(n)^{k - 1}` for all `k ≥ 1`, `n ≥ 1`. -/
theorem tauK_le_divisors_pow {k : ℕ} (hk : 1 ≤ k) :
    ∀ {n : ℕ}, 1 ≤ n → tauK k n ≤ n.divisors.card ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro n hn; simp [tauK, hn]
  | succ m hm ih =>
    intro n hn
    rw [tauK_succ_eq hm]
    have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [hsub, pow_succ']
    calc ∑ d ∈ n.divisors, tauK m d
        ≤ ∑ _d ∈ n.divisors, n.divisors.card ^ (m - 1) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.1 hd).1 hn
          have hcard : d.divisors.card ≤ n.divisors.card := by
            refine Finset.card_le_card fun x hx => ?_
            rw [Nat.mem_divisors] at hx hd ⊢
            exact ⟨dvd_trans hx.1 hd.1, by omega⟩
          exact (ih hd_pos).trans (Nat.pow_le_pow_left hcard _)
      _ = n.divisors.card * n.divisors.card ^ (m - 1) := by simp [Finset.sum_const]

/-- Unconditional power bound `τ_k(q) ≤ C(k, δ) * q^δ` for all `k ≥ 1`, `δ > 0`, `q ≥ 1`,
via `DigitSums.lemma_divisor`. -/
theorem tauK_le_rpow {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q → (tauK k q : ℝ) ≤ C * (q : ℝ) ^ δ := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨1, zero_lt_one, fun q hq => ?_⟩
    rw [tauK_one_of_pos hq]; push_cast
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    simpa using Real.one_le_rpow hq1 hδ.le
  · set m : ℕ := k - 1
    have hm_pos : 0 < m := by omega
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    set δ' : ℝ := δ / (m : ℝ)
    have hδ' : 0 < δ' := div_pos hδ hmR
    set C1 : ℝ := (1 + 1 / (δ' * Real.log 2)) ^ ((2 : ℝ) ^ (1 / δ'))
    have hC1_pos : 0 < C1 := by
      have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
      exact Real.rpow_pos_of_pos (by positivity) _
    refine ⟨C1 ^ m, pow_pos hC1_pos m, fun q hq => ?_⟩
    have h1 : (tauK k q : ℝ) ≤ (q.divisors.card : ℝ) ^ m := by
      exact_mod_cast tauK_le_divisors_pow hk hq
    have h2 : (q.divisors.card : ℝ) ≤ C1 * (q : ℝ) ^ δ' :=
      DigitSums.lemma_divisor hδ' hq
    have h3 : ((q : ℝ) ^ δ') ^ m = (q : ℝ) ^ δ := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ δ') m, ← Real.rpow_mul (by positivity)]
      congr 1; dsimp [δ']; field_simp [hmR.ne']
    calc (tauK k q : ℝ)
        ≤ (q.divisors.card : ℝ) ^ m := h1
      _ ≤ (C1 * (q : ℝ) ^ δ') ^ m := pow_le_pow_left₀ (by positivity) h2 m
      _ = C1 ^ m * ((q : ℝ) ^ δ') ^ m := mul_pow _ _ _
      _ = C1 ^ m * (q : ℝ) ^ δ := by rw [h3]

/-- Harmonic sum bound `∑_{1 ≤ n ≤ N} τ_k(n) / n ≤ (∑_{1 ≤ j ≤ N} 1 / j)^k`. -/
theorem sum_tauK_div_le {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (tauK k n : ℝ) / (n : ℝ) ≤
      (∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ)) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_one]
    refine le_of_eq (Finset.sum_congr rfl fun n hn => ?_)
    rw [tauK_one_of_pos (Finset.mem_Icc.1 hn).1]; push_cast; rfl
  | succ m hm ih =>
    rw [pow_succ']
    -- Expand `τ_{m+1}(n) = ∑_{d ∣ n} τ_m(d)` and swap sums over `n = d * v`.
    have hexp : ∑ n ∈ Finset.Icc 1 N, (tauK (m + 1) n : ℝ) / (n : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (tauK m d : ℝ) / (n : ℝ) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [tauK_succ_eq hm, Nat.cast_sum, Finset.sum_div]
    rw [hexp]
    let S := (Finset.Icc 1 N).sigma (fun n => n.divisors)
    let T := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
    let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
    have hφ_mem : ∀ p ∈ S, φ p ∈ T := by
      intro p hp
      simp only [S, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
      simp only [T, φ, Finset.mem_product, Finset.mem_Icc]
      have hd_pos : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hp.2.1 hp.1.1
      have hd_le : p.2 ≤ N := (Nat.le_of_dvd hp.1.1 hp.2.1).trans hp.1.2
      have hv_pos : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd hp.1.1 hp.2.1) hd_pos
      have hv_le : p.1 / p.2 ≤ N := (Nat.div_le_self p.1 p.2).trans hp.1.2
      exact ⟨⟨hd_pos, hd_le⟩, ⟨hv_pos, hv_le⟩⟩
    have hφ_inj : Set.InjOn φ ↑S := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, S, Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have h1 : p₁.2 = p₂.2 := congrArg Prod.fst heq
      have h2 : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Prod.snd heq
      have hn : p₁.1 = p₂.1 := by
        calc p₁.1 = p₁.2 * (p₁.1 / p₁.2) := (Nat.mul_div_cancel' hp₁.2.1).symm
          _ = p₂.2 * (p₂.1 / p₂.2) := by rw [h2, h1]
          _ = p₂.1 := Nat.mul_div_cancel' hp₂.2.1
      exact Sigma.ext hn (heq_of_eq h1)
    have hsum_le : ∑ p ∈ S, (tauK m p.2 : ℝ) / (p.1 : ℝ) ≤
        ∑ q ∈ T, ((tauK m q.1 : ℝ) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2 : ℝ)) := by
      have hrew : ∑ p ∈ S, (tauK m p.2 : ℝ) / (p.1 : ℝ) =
          ∑ p ∈ S, ((tauK m (φ p).1 : ℝ) / ((φ p).1 : ℝ)) * ((1 : ℝ) / ((φ p).2 : ℝ)) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [S, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
        have hp1 : (p.1 : ℝ) = (p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hp.2.1).symm
        dsimp [φ]; rw [hp1]; ring
      rw [hrew, ← Finset.sum_image (f := fun q : ℕ × ℕ => ((tauK m q.1 : ℝ) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2 : ℝ))) hφ_inj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hφ_mem)
        (fun _ _ _ => by positivity)
    have hsum_eq_sigma : ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (tauK m d : ℝ) / (n : ℝ) =
        ∑ p ∈ S, (tauK m p.2 : ℝ) / (p.1 : ℝ) :=
      Finset.sum_sigma' (Finset.Icc 1 N) (fun n => n.divisors) (fun n d => (tauK m d : ℝ) / (n : ℝ))
    rw [hsum_eq_sigma]
    have hprod : ∑ q ∈ T, ((tauK m q.1 : ℝ) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2 : ℝ)) =
        (∑ d ∈ Finset.Icc 1 N, (tauK m d : ℝ) / (d : ℝ)) *
          (∑ v ∈ Finset.Icc 1 N, (1 : ℝ) / (v : ℝ)) := by
      dsimp [T]; rw [Finset.sum_product]; dsimp only
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
    rw [hprod] at hsum_le
    calc ∑ p ∈ S, (tauK m p.2 : ℝ) / (p.1 : ℝ)
        ≤ (∑ d ∈ Finset.Icc 1 N, (tauK m d : ℝ) / (d : ℝ)) *
            (∑ v ∈ Finset.Icc 1 N, (1 : ℝ) / (v : ℝ)) := hsum_le
      _ ≤ (∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ)) ^ m *
            (∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ)) :=
          mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg fun _ _ => by positivity)
      _ = (∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ)) *
            (∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ)) ^ m := mul_comm _ _

/-- Elementary harmonic bound `∑_{1 ≤ j ≤ N} 1 / j ≤ 1 + log N` for `N ≥ 1`. -/
lemma harmonic_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnm]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      rw [← Real.log_div hk1pos.ne' hkpos.ne']
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1pos hkpos)
      have h2 : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hkpos.ne', hk1pos.ne']; ring
      linarith
    linarith

/-- The `L¹` Fourier exponent `γ_D := log_{g₁}(sup_{β ∈ ℝ} ∑_{a=0}^{g₁-1} ‖ψ_D((a + β)/g₁)‖)`. -/
noncomputable def gammaD (g₁ : ℕ) (D : Finset ℕ) : ℝ :=
  Real.log (sSup (Set.range fun β : ℝ =>
    ∑ a ∈ Finset.range g₁, ‖psiD D (((a : ℝ) + β) / (g₁ : ℝ))‖)) / Real.log (g₁ : ℝ)

lemma bddAbove_psiD_row (g₁ : ℕ) {D : Finset ℕ} (hDne : D.Nonempty) :
    BddAbove (Set.range fun β : ℝ =>
      ∑ a ∈ Finset.range g₁, ‖psiD D (((a : ℝ) + β) / (g₁ : ℝ))‖) := by
  refine ⟨(g₁ : ℝ), ?_⟩
  rintro _ ⟨β, rfl⟩
  calc ∑ a ∈ Finset.range g₁, ‖psiD D (((a : ℝ) + β) / (g₁ : ℝ))‖
      ≤ ∑ _a ∈ Finset.range g₁, (1 : ℝ) := Finset.sum_le_sum fun _ _ => norm_psiD_le_one hDne _
    _ = (g₁ : ℝ) := by simp

lemma one_le_sSup_psiD_row {g₁ : ℕ} (hg₁ : 1 ≤ g₁) {D : Finset ℕ} (hDne : D.Nonempty) :
    1 ≤ sSup (Set.range fun β : ℝ =>
      ∑ a ∈ Finset.range g₁, ‖psiD D (((a : ℝ) + β) / (g₁ : ℝ))‖) := by
  have h0 : (1 : ℝ) ≤ ∑ a ∈ Finset.range g₁, ‖psiD D (((a : ℝ) + 0) / (g₁ : ℝ))‖ := by
    have hmem : (0 : ℕ) ∈ Finset.range g₁ := Finset.mem_range.2 hg₁
    have hpsi0 : ‖psiD D ((((0 : ℕ) : ℝ) + 0) / (g₁ : ℝ))‖ = 1 := by
      have hDpos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hDne.card_pos
      have h0arg : ((((0 : ℕ) : ℝ) + 0) / (g₁ : ℝ)) = 0 := by simp
      rw [h0arg]; unfold psiD
      simp [eAdd_zero, inv_mul_cancel₀ hDpos.ne']
    have hsingle := Finset.single_le_sum (f := fun a : ℕ => ‖psiD D (((a : ℝ) + 0) / (g₁ : ℝ))‖)
      (fun _ _ => norm_nonneg _) hmem
    linarith [hpsi0, hsingle]
  exact h0.trans (le_csSup (bddAbove_psiD_row g₁ hDne) ⟨0, rfl⟩)

lemma gammaD_nonneg {g₁ : ℕ} (hg₁ : 2 ≤ g₁) {D : Finset ℕ} (hDne : D.Nonempty) :
    0 ≤ gammaD g₁ D := by
  unfold gammaD
  have hlog_g : 0 < Real.log (g₁ : ℝ) := Real.log_pos (by exact_mod_cast hg₁)
  exact div_nonneg (Real.log_nonneg (one_le_sSup_psiD_row (by omega) hDne)) hlog_g.le

lemma psiD_row_le_rpow_gammaD {g₁ : ℕ} (hg₁ : 2 ≤ g₁) {D : Finset ℕ} (hDne : D.Nonempty)
    (β : ℝ) :
    ∑ a ∈ Finset.range g₁, ‖psiD D (((a : ℝ) + β) / (g₁ : ℝ))‖ ≤ (g₁ : ℝ) ^ (gammaD g₁ D) := by
  have hg1_pos : (0 : ℝ) < (g₁ : ℝ) := by positivity
  have hlog_g : Real.log (g₁ : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hg₁)).ne'
  set S := sSup (Set.range fun β : ℝ =>
    ∑ a ∈ Finset.range g₁, ‖psiD D (((a : ℝ) + β) / (g₁ : ℝ))‖)
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (one_le_sSup_psiD_row (by omega) hDne)
  have hrpow : (g₁ : ℝ) ^ (gammaD g₁ D) = S := by
    unfold gammaD
    rw [Real.rpow_def_of_pos hg1_pos, mul_div_cancel₀ _ hlog_g, Real.exp_log hS_pos]
  rw [hrpow]
  exact le_csSup (bddAbove_psiD_row g₁ hDne) ⟨β, rfl⟩

/-! ## Section 2: `g₁`-Smooth / Coprime Factorization and Local Density `ρ_D(d; a)` -/

/-- The `g₁`-smooth part `d₀` of `d`: product of prime powers `p^{v_p(d)}` with `p ∣ g₁`. -/
def smoothPart (g₁ d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (· ∣ g₁), p ^ (d.factorization p)

/-- The `g₁`-coprime part `d₁` of `d`: product of prime powers `p^{v_p(d)}` with `¬ p ∣ g₁`. -/
def coprimePart (g₁ d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (fun p => ¬ p ∣ g₁), p ^ (d.factorization p)

lemma smoothPart_mul_coprimePart (g₁ : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    smoothPart g₁ d * coprimePart g₁ d = d := by
  unfold smoothPart coprimePart
  rw [Finset.prod_filter_mul_prod_filter_not]
  have h := Nat.prod_factorization_pow_eq_self (by omega : d ≠ 0)
  simpa [Finsupp.prod, Nat.support_factorization] using h

lemma smoothPart_pos (g₁ : ℕ) {d : ℕ} (hd : 1 ≤ d) : 1 ≤ smoothPart g₁ d := by
  have h := smoothPart_mul_coprimePart g₁ hd
  by_contra h0; push Not at h0
  have : smoothPart g₁ d = 0 := by omega
  rw [this, zero_mul] at h; omega

lemma coprimePart_pos (g₁ : ℕ) {d : ℕ} (hd : 1 ≤ d) : 1 ≤ coprimePart g₁ d := by
  have h := smoothPart_mul_coprimePart g₁ hd
  by_contra h0; push Not at h0
  have : coprimePart g₁ d = 0 := by omega
  rw [this, mul_zero] at h; omega

lemma coprimePart_coprime (g₁ : ℕ) {d : ℕ} (_hd : 1 ≤ d) :
    Nat.Coprime (coprimePart g₁ d) g₁ := by
  unfold coprimePart
  refine Nat.Coprime.prod_left fun p hp => ?_
  rw [Finset.mem_filter] at hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
  exact (hprime.coprime_iff_not_dvd.2 hp.2).pow_left _

lemma smoothPart_dvd_pow (g₁ d : ℕ) :
    ∃ t : ℕ, smoothPart g₁ d ∣ g₁ ^ t := by
  refine ⟨∑ p ∈ d.primeFactors.filter (· ∣ g₁), d.factorization p, ?_⟩
  unfold smoothPart
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
    pow_dvd_pow_of_dvd (Finset.mem_filter.1 hp).2 _

/-- Minimal exponent `t(d₀) ≥ 0` such that `smoothPart g₁ d ∣ g₁^{t(d₀)}`. -/
noncomputable def smoothExp (g₁ d : ℕ) : ℕ :=
  Nat.find (smoothPart_dvd_pow g₁ d)

lemma smoothPart_dvd_gpow_smoothExp (g₁ d : ℕ) :
    smoothPart g₁ d ∣ g₁ ^ (smoothExp g₁ d) :=
  Nat.find_spec (smoothPart_dvd_pow g₁ d)

lemma not_smoothPart_dvd_gpow_of_lt {g₁ d k : ℕ} (hk : k < smoothExp g₁ d) :
    ¬ (smoothPart g₁ d ∣ g₁ ^ k) :=
  Nat.find_min (smoothPart_dvd_pow g₁ d) hk

/-- Local `g₁`-smooth density `ρ_D(d; a)` as defined in `D14` §6:
`ρ_D(d; a) := d₀ * m^{-t(d₀)} * #{n ∈ 𝒜_D(t(d₀)) : n ≡ a (mod d₀)}` where `d₀ = smoothPart g₁ d`. -/
noncomputable def rhoD (g₁ : ℕ) (D : Finset ℕ) (d : ℕ) (a : ℤ) : ℝ :=
  if 1 ≤ d then
    let d₀ := smoothPart g₁ d
    let t := smoothExp g₁ d
    (d₀ : ℝ) * (((cantorSet g₁ D t).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card : ℝ) /
      ((D.card : ℝ) ^ t)
  else 0

/-- Decomposition of `𝒜_D(R)` as `n₀ + g^t * n₁` for `t ≤ R`. -/
lemma cantorSet_add (g : ℕ) (D : Finset ℕ) (t s : ℕ) :
    cantorSet g D (t + s) =
      (cantorSet g D t ×ˢ cantorSet g D s).image (fun p => p.1 + g ^ t * p.2) := by
  induction t with
  | zero =>
    ext n; simp [D14V15NewLemmas.cantorSet]
  | succ t ih =>
    have hsucc : t + 1 + s = (t + s) + 1 := by omega
    rw [hsucc]
    ext n
    simp only [D14V15NewLemmas.cantorSet, ih, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨d, m, ⟨hd, a, b, ⟨ha, hb⟩, rfl⟩, rfl⟩
      refine ⟨d + g * a, b, ⟨⟨d, a, ⟨hd, ha⟩, rfl⟩, hb⟩, ?_⟩
      rw [pow_succ']; ring
    · rintro ⟨u, b, ⟨⟨d, a, ⟨hd, ha⟩, rfl⟩, hb⟩, rfl⟩
      refine ⟨d, a + g ^ t * b, ⟨hd, ⟨a, b, ⟨ha, hb⟩, rfl⟩⟩, ?_⟩
      rw [pow_succ']; ring

/-- Exact invariance of the density modulo `d₀` once `R ≥ t(d₀)`. -/
lemma card_cantorSet_mod_eq_of_dvd_gpow {g₁ : ℕ} (hg₁ : 2 ≤ g₁) {D : Finset ℕ}
    (hD : ∀ d ∈ D, d < g₁) {d₀ t R : ℕ} (hdvd : d₀ ∣ g₁ ^ t) (htR : t ≤ R) (a : ℤ) :
    ((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card =
      ((cantorSet g₁ D t).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card * D.card ^ (R - t) := by
  have hR : R = t + (R - t) := by omega
  conv_lhs => rw [hR, cantorSet_add]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 + g₁ ^ t * p.2) ↑(cantorSet g₁ D t ×ˢ cantorSet g₁ D (R - t)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    have h1 := cantorSet_lt hD t p₁.1 hp₁.1
    have h2 := cantorSet_lt hD t p₂.1 hp₂.1
    have hgt : 0 < g₁ ^ t := pow_pos (by omega) t
    have hmod := congrArg (· % g₁ ^ t) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    have hdiv := congrArg (· / g₁ ^ t) heq
    rw [Nat.add_mul_div_left _ _ hgt, Nat.add_mul_div_left _ _ hgt,
      Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, zero_add, zero_add] at hdiv
    exact Prod.ext hmod hdiv
  have hfilt : ((cantorSet g₁ D t ×ˢ cantorSet g₁ D (R - t)).image (fun p : ℕ × ℕ => p.1 + g₁ ^ t * p.2)).filter
      (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)]) =
      (((cantorSet g₁ D t).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])) ×ˢ
        cantorSet g₁ D (R - t)).image (fun p : ℕ × ℕ => p.1 + g₁ ^ t * p.2) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨⟨n₀, n₁, ⟨hn₀, hn₁⟩, rfl⟩, hcong⟩
      refine ⟨n₀, n₁, ⟨⟨hn₀, ?_⟩, hn₁⟩, rfl⟩
      obtain ⟨k, hk⟩ := hdvd
      have h0 : ((g₁ ^ t * n₁ : ℕ) : ℤ) ≡ 0 [ZMOD (d₀ : ℤ)] := by
        rw [Int.modEq_zero_iff_dvd]
        exact ⟨(k * n₁ : ℕ), by exact_mod_cast (by rw [hk]; ring : g₁ ^ t * n₁ = d₀ * (k * n₁))⟩
      have hadd : ((n₀ + g₁ ^ t * n₁ : ℕ) : ℤ) ≡ (n₀ : ℤ) [ZMOD (d₀ : ℤ)] := by
        push_cast; simpa using Int.ModEq.add_left (n₀ : ℤ) h0
      exact hadd.symm.trans hcong
    · rintro ⟨n₀, n₁, ⟨⟨hn₀, hcong⟩, hn₁⟩, rfl⟩
      refine ⟨⟨n₀, n₁, ⟨hn₀, hn₁⟩, rfl⟩, ?_⟩
      obtain ⟨k, hk⟩ := hdvd
      have h0 : ((g₁ ^ t * n₁ : ℕ) : ℤ) ≡ 0 [ZMOD (d₀ : ℤ)] := by
        rw [Int.modEq_zero_iff_dvd]
        exact ⟨(k * n₁ : ℕ), by exact_mod_cast (by rw [hk]; ring : g₁ ^ t * n₁ = d₀ * (k * n₁))⟩
      have hadd : ((n₀ + g₁ ^ t * n₁ : ℕ) : ℤ) ≡ (n₀ : ℤ) [ZMOD (d₀ : ℤ)] := by
        push_cast; simpa using Int.ModEq.add_left (n₀ : ℤ) h0
      exact hadd.trans hcong
  rw [hfilt, Finset.card_image_of_injOn (hinj.mono (Finset.product_subset_product_left (Finset.filter_subset _ _))),
    Finset.card_product, card_cantorSet hD (R - t)]

/-- Elementary digit-counting bound: if `q_p = p^{v_p(g₁)} ∣ g₁` (so `gcd(g₁ / q_p, q_p) = 1`),
then for every `k ≥ 0` and `a : ℤ`,
`#{n ∈ 𝒜_D(k) : n ≡ a (mod q_p^k)} ≤ (g₁ / q_p)^k`. -/
lemma card_cantorSet_mod_primePow_le {g₁ q_p : ℕ} (_hg₁ : 2 ≤ g₁) (hq_pos : 1 ≤ q_p)
    (hq_dvd : q_p ∣ g₁) (hcop : Nat.Coprime (g₁ / q_p) q_p)
    {D : Finset ℕ} (hD : ∀ d ∈ D, d < g₁) :
    ∀ (k : ℕ) (a : ℤ),
      ((cantorSet g₁ D k).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD ((q_p ^ k : ℕ) : ℤ)])).card ≤
        (g₁ / q_p) ^ k := by
  intro k
  induction k with
  | zero =>
    intro a
    calc ((cantorSet g₁ D 0).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD ((q_p ^ 0 : ℕ) : ℤ)])).card
        ≤ (cantorSet g₁ D 0).card := Finset.card_filter_le _ _
      _ = (g₁ / q_p) ^ 0 := by simp [D14V15NewLemmas.cantorSet]
  | succ k ih =>
    intro a
    -- Every `n ∈ 𝒜_D(k+1)` is `d + g₁ * n'` with `d ∈ D, n' ∈ 𝒜_D(k)`.
    have hD_cong_card : (D.filter (fun d : ℕ => (d : ℤ) ≡ a [ZMOD (q_p : ℤ)])).card ≤ g₁ / q_p := by
      -- Map each `d ∈ D` with `d ≡ a [ZMOD q_p]` to `d / q_p ∈ range (g₁ / q_p)`.
      have hinj : Set.InjOn (fun d : ℕ => d / q_p)
          ↑(D.filter (fun d : ℕ => (d : ℤ) ≡ a [ZMOD (q_p : ℤ)])) := by
        intro d₁ hd₁ d₂ hd₂ hdiv
        simp only [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
        have hmodZ : (d₁ : ℤ) ≡ (d₂ : ℤ) [ZMOD (q_p : ℤ)] := hd₁.2.trans hd₂.2.symm
        have hmod : d₁ % q_p = d₂ % q_p := Int.natCast_modEq_iff.1 hmodZ
        dsimp only at hdiv
        have h1 := Nat.div_add_mod d₁ q_p
        have h2 := Nat.div_add_mod d₂ q_p
        rw [hdiv, hmod] at h1; linarith
      calc (D.filter (fun d : ℕ => (d : ℤ) ≡ a [ZMOD (q_p : ℤ)])).card
          = ((D.filter (fun d : ℕ => (d : ℤ) ≡ a [ZMOD (q_p : ℤ)])).image (· / q_p)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (g₁ / q_p)).card := by
            refine Finset.card_le_card fun x hx => ?_
            rw [Finset.mem_image] at hx
            obtain ⟨d, hd, rfl⟩ := hx
            rw [Finset.mem_range]
            have hlt : d < g₁ := hD d (Finset.mem_filter.1 hd).1
            have hmul : g₁ = q_p * (g₁ / q_p) := (Nat.mul_div_cancel' hq_dvd).symm
            exact (Nat.div_lt_iff_lt_mul hq_pos).2 (by rw [mul_comm, ← hmul]; exact hlt)
        _ = g₁ / q_p := Finset.card_range _
    -- For each `d` with `d ≡ a [ZMOD q_p]`, the congruence `d + g₁ * n' ≡ a [ZMOD q_p^{k+1}]`
    -- uniquely determines `n'` modulo `q_p^k`.
    have hstep : ((cantorSet g₁ D (k + 1)).filter
        (fun n : ℕ => (n : ℤ) ≡ a [ZMOD ((q_p ^ (k + 1) : ℕ) : ℤ)])).card ≤
        ∑ d ∈ D.filter (fun d : ℕ => (d : ℤ) ≡ a [ZMOD (q_p : ℤ)]),
          (g₁ / q_p) ^ k := by
      -- Bound via fiberwise sum over `d ∈ D`.
      have hcard_le : ((cantorSet g₁ D (k + 1)).filter
          (fun n : ℕ => (n : ℤ) ≡ a [ZMOD ((q_p ^ (k + 1) : ℕ) : ℤ)])).card ≤
          ((D ×ˢ cantorSet g₁ D k).filter (fun p : ℕ × ℕ =>
            ((p.1 + g₁ * p.2 : ℕ) : ℤ) ≡ a [ZMOD ((q_p ^ (k + 1) : ℕ) : ℤ)])).card := by
        have hsub : (cantorSet g₁ D (k + 1)).filter
            (fun n : ℕ => (n : ℤ) ≡ a [ZMOD ((q_p ^ (k + 1) : ℕ) : ℤ)]) ⊆
            ((D ×ˢ cantorSet g₁ D k).filter (fun p : ℕ × ℕ =>
              ((p.1 + g₁ * p.2 : ℕ) : ℤ) ≡ a [ZMOD ((q_p ^ (k + 1) : ℕ) : ℤ)])).image
              (fun p : ℕ × ℕ => p.1 + g₁ * p.2) := by
          intro n hn
          simp only [D14V15NewLemmas.cantorSet, Finset.mem_filter, Finset.mem_image, Finset.mem_product] at hn ⊢
          obtain ⟨⟨p, hp, rfl⟩, hcong⟩ := hn
          exact ⟨p, ⟨hp, hcong⟩, rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      refine hcard_le.trans ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      have hzero : ∀ d ∈ D, ¬ ((d : ℤ) ≡ a [ZMOD (q_p : ℤ)]) →
          ∑ x ∈ cantorSet g₁ D k,
            (if ((d + g₁ * x : ℕ) : ℤ) ≡ a [ZMOD ((q_p ^ (k + 1) : ℕ) : ℤ)] then 1 else 0) = 0 := by
        intro d _ hnot
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with hc
        · exfalso; apply hnot
          have h1 : ((d + g₁ * x : ℕ) : ℤ) ≡ a [ZMOD (q_p : ℤ)] :=
            hc.of_dvd (by exact_mod_cast dvd_pow_self q_p (Nat.succ_ne_zero k))
          have h2 : ((g₁ * x : ℕ) : ℤ) ≡ 0 [ZMOD (q_p : ℤ)] := by
            rw [Int.modEq_zero_iff_dvd]
            rw [Nat.cast_mul]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hq_dvd) (x : ℤ)
          have h3 : ((d + g₁ * x : ℕ) : ℤ) ≡ (d : ℤ) [ZMOD (q_p : ℤ)] := by
            push_cast; simpa using Int.ModEq.add_left (d : ℤ) h2
          exact h3.symm.trans h1
        · rfl
      rw [← Finset.sum_filter_of_ne (p := fun d : ℕ => (d : ℤ) ≡ a [ZMOD (q_p : ℤ)]) (fun d hd hne => by
        by_contra hnot; exact hne (hzero d hd hnot))]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd_cong : (d : ℤ) ≡ a [ZMOD (q_p : ℤ)] := (Finset.mem_filter.1 hd).2
      -- Write `a - d = q_p * b` and invert `g₁ / q_p` modulo `q_p^k`.
      obtain ⟨b, hb⟩ : ((q_p : ℤ) ∣ a - (d : ℤ)) :=
        (Int.modEq_iff_dvd.1 hd_cong)
      have hcopk : Nat.Coprime (g₁ / q_p) (q_p ^ k) := hcop.pow_right k
      -- Find `inv : ℤ` with `(g₁ / q_p : ℤ) * inv ≡ 1 [ZMOD q_p^k]` via Bezout (`Nat.gcd_eq_gcd_ab`).
      set inv : ℤ := Nat.gcdA (g₁ / q_p) (q_p ^ k)
      have hbez : ((g₁ / q_p : ℕ) : ℤ) * inv ≡ 1 [ZMOD ((q_p ^ k : ℕ) : ℤ)] := by
        have h := Nat.gcd_eq_gcd_ab (g₁ / q_p) (q_p ^ k)
        rw [hcopk.gcd_eq_one] at h
        rw [Int.modEq_iff_dvd]
        refine ⟨Nat.gcdB (g₁ / q_p) (q_p ^ k), ?_⟩
        dsimp [inv]; push_cast at h ⊢; linarith
      set a' : ℤ := b * inv
      have hsub : (cantorSet g₁ D k).filter (fun x =>
          ((d + g₁ * x : ℕ) : ℤ) ≡ a [ZMOD ((q_p ^ (k + 1) : ℕ) : ℤ)]) ⊆
          (cantorSet g₁ D k).filter (fun x => (x : ℤ) ≡ a' [ZMOD ((q_p ^ k : ℕ) : ℤ)]) := by
        intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        refine ⟨hx.1, ?_⟩
        have hdiv : ((q_p ^ (k + 1) : ℕ) : ℤ) ∣ a - ((d + g₁ * x : ℕ) : ℤ) :=
          Int.modEq_iff_dvd.1 hx.2
        have hrew : a - ((d + g₁ * x : ℕ) : ℤ) = (q_p : ℤ) * (b - ((g₁ / q_p : ℕ) : ℤ) * (x : ℤ)) := by
          set qdiv : ℕ := g₁ / q_p
          have hgq : (g₁ : ℤ) = (q_p : ℤ) * (qdiv : ℤ) := by
            exact_mod_cast (Nat.mul_div_cancel' hq_dvd).symm
          push_cast; rw [hgq]; linear_combination hb
        have hdivk : ((q_p ^ k : ℕ) : ℤ) ∣ b - ((g₁ / q_p : ℕ) : ℤ) * (x : ℤ) := by
          rw [hrew, pow_succ', Nat.cast_mul] at hdiv
          exact (mul_dvd_mul_iff_left (by exact_mod_cast (by omega : q_p ≠ 0))).1 hdiv
        have hcong1 : ((g₁ / q_p : ℕ) : ℤ) * (x : ℤ) ≡ b [ZMOD ((q_p ^ k : ℕ) : ℤ)] :=
          Int.modEq_iff_dvd.2 hdivk
        have hcong2 := hcong1.mul_right inv
        have hleft : ((g₁ / q_p : ℕ) : ℤ) * (x : ℤ) * inv ≡ (x : ℤ) [ZMOD ((q_p ^ k : ℕ) : ℤ)] := by
          have : ((g₁ / q_p : ℕ) : ℤ) * (x : ℤ) * inv = (((g₁ / q_p : ℕ) : ℤ) * inv) * (x : ℤ) := by ring
          rw [this]
          simpa using hbez.mul_right (x : ℤ)
        exact hleft.symm.trans hcong2
      have hcard_eq : ∑ x ∈ cantorSet g₁ D k,
          (if ((d + g₁ * x : ℕ) : ℤ) ≡ a [ZMOD ((q_p ^ (k + 1) : ℕ) : ℤ)] then 1 else 0) =
          ((cantorSet g₁ D k).filter (fun x =>
            ((d + g₁ * x : ℕ) : ℤ) ≡ a [ZMOD ((q_p ^ (k + 1) : ℕ) : ℤ)])).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [hcard_eq]
      exact (Finset.card_le_card hsub).trans (ih a')
    calc _ ≤ ∑ _d ∈ D.filter (fun d : ℕ => (d : ℤ) ≡ a [ZMOD (q_p : ℤ)]), (g₁ / q_p) ^ k := hstep
      _ = (D.filter (fun d : ℕ => (d : ℤ) ≡ a [ZMOD (q_p : ℤ)])).card * (g₁ / q_p) ^ k := by
          simp [Finset.sum_const]
      _ ≤ (g₁ / q_p) * (g₁ / q_p) ^ k := Nat.mul_le_mul_right _ hD_cong_card
      _ = (g₁ / q_p) ^ (k + 1) := (pow_succ' _ _).symm

/-- When `smoothExp g₁ d > R` (`g₁ ≥ 5`, `|D| = g₁ - 1`), both the actual count modulo `d₀`
and the asymptotic density `ρ_D(d₀; a) / d₀ * m^R` are at most `(5 / 8)^R * m^R`. -/
lemma smooth_large_exp_bound {g₁ : ℕ} (hg₁ : 5 ≤ g₁) {D : Finset ℕ}
    (hD : ∀ d ∈ D, d < g₁) (hDcard : D.card = g₁ - 1)
    {d R : ℕ} (hd : 1 ≤ d) (ht : R < smoothExp g₁ d) (a : ℤ) :
    (((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (smoothPart g₁ d : ℤ)])).card : ℝ) ≤
        ((5 : ℝ) / 8) ^ R * ((D.card : ℝ) ^ R) ∧
      (rhoD g₁ D d a / (smoothPart g₁ d : ℝ)) * ((D.card : ℝ) ^ R) ≤
        ((5 : ℝ) / 8) ^ R * ((D.card : ℝ) ^ R) := by
  set d₀ := smoothPart g₁ d
  have hd₀_pos : 1 ≤ d₀ := smoothPart_pos g₁ hd
  have hnot : ¬ (d₀ ∣ g₁ ^ R) := not_smoothPart_dvd_gpow_of_lt ht
  -- Find a prime `p` with `d₀.factorization p > (g₁^R).factorization p`.
  have hex_p : ∃ p : ℕ, p.Prime ∧ p ∣ g₁ ∧ R * g₁.factorization p < d₀.factorization p := by
    by_contra hall
    push Not at hall
    apply hnot
    rw [← Nat.factorization_le_iff_dvd (by omega) (pow_ne_zero R (by omega))]
    intro p
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ d₀.primeFactors
    · have hprime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ g₁ := by
        have h1 : p ∣ g₁ ^ (smoothExp g₁ d) := dvd_trans (Nat.dvd_of_mem_primeFactors hp) (smoothPart_dvd_gpow_smoothExp g₁ d)
        exact hprime.dvd_of_dvd_pow h1
      exact hall p hprime hpdvd
    · have h0 : d₀.factorization p = 0 := by
        by_contra hne
        exact hp (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.2 hne |> fun h => by rwa [Nat.support_factorization] at h),
          Nat.dvd_of_factorization_pos hne, by omega⟩)
      omega
  obtain ⟨p, hprime, hp_dvd, hvp⟩ := hex_p
  set v := g₁.factorization p
  have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero (by
    intro h0; exact (Nat.prime_iff.1 hprime).ne_one (by
      have := (Nat.Prime.dvd_iff_one_le_factorization hprime (by omega)).1 hp_dvd; omega))
  set q_p := p ^ v
  have hqp_ge2 : 2 ≤ q_p := by
    have hp2 : 2 ≤ p := hprime.two_le
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v := Nat.pow_le_pow_right (by omega) hv_pos
  have hqp_dvd : q_p ∣ g₁ := Nat.ordProj_dvd g₁ p
  have hcop : Nat.Coprime (g₁ / q_p) q_p := by
    have hnotp : ¬ (p ∣ g₁ / q_p) := Nat.not_dvd_ordCompl hprime (by omega)
    exact (hprime.coprime_iff_not_dvd.2 hnotp).symm.pow_right v
  have hqpR_dvd : q_p ^ R ∣ d₀ := by
    have h1 : p ^ (v * R) ∣ d₀ :=
      dvd_trans (Nat.pow_dvd_pow p (by rw [mul_comm]; omega : v * R ≤ d₀.factorization p)) (Nat.ordProj_dvd d₀ p)
    rwa [pow_mul] at h1
  -- Ratio bound: `(g₁ / q_p : ℝ) ≤ (5 / 8) * (D.card : ℝ)` since `q_p ≥ 2` and `g₁ ≥ 5`.
  have hratio : ((g₁ / q_p : ℕ) : ℝ) ≤ ((5 : ℝ) / 8) * (D.card : ℝ) := by
    have h1 : 2 * (g₁ / q_p) ≤ g₁ := by
      calc 2 * (g₁ / q_p) ≤ q_p * (g₁ / q_p) := Nat.mul_le_mul_right _ hqp_ge2
        _ = g₁ := Nat.mul_div_cancel' hqp_dvd
    have h1R : 2 * ((g₁ / q_p : ℕ) : ℝ) ≤ (g₁ : ℝ) := by exact_mod_cast h1
    have hD_R : (D.card : ℝ) = (g₁ : ℝ) - 1 := by
      rw [hDcard, Nat.cast_sub (by omega)]; simp
    have hg5 : (5 : ℝ) ≤ (g₁ : ℝ) := by exact_mod_cast hg₁
    rw [hD_R]; linarith
  have hpow_ratio : (((g₁ / q_p) ^ R : ℕ) : ℝ) ≤ ((5 : ℝ) / 8) ^ R * ((D.card : ℝ) ^ R) := by
    rw [Nat.cast_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hratio R
  constructor
  · have hsub : (cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)]) ⊆
        (cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD ((q_p ^ R : ℕ) : ℤ)]) := by
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.of_dvd (by exact_mod_cast hqpR_dvd)⟩
    have hcard : ((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card ≤ (g₁ / q_p) ^ R :=
      (Finset.card_le_card hsub).trans (card_cantorSet_mod_primePow_le (by omega) (by omega) hqp_dvd hcop hD R a)
    exact (by exact_mod_cast hcard : _ ≤ (((g₁ / q_p) ^ R : ℕ) : ℝ)).trans hpow_ratio
  · unfold rhoD
    simp only [hd, ↓reduceIte]
    have hd₀R : (d₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : d₀ ≠ 0)
    have hDpos : (0 : ℝ) < (D.card : ℝ) := by rw [hDcard]; exact_mod_cast (by omega : 0 < g₁ - 1)
    set t := smoothExp g₁ d
    have hRt : R ≤ t := ht.le
    -- Decompose `𝒜_D(t) = 𝒜_D(R) + g₁^R * 𝒜_D(t - R)`; modulo `q_p^R` only the bottom `R` digits matter.
    have hcard_t : ((cantorSet g₁ D t).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card ≤
        (g₁ / q_p) ^ R * D.card ^ (t - R) := by
      have hsub : (cantorSet g₁ D t).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)]) ⊆
          (cantorSet g₁ D t).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD ((q_p ^ R : ℕ) : ℤ)]) := by
        intro n hn
        simp only [Finset.mem_filter] at hn ⊢
        exact ⟨hn.1, hn.2.of_dvd (by exact_mod_cast hqpR_dvd)⟩
      calc ((cantorSet g₁ D t).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card
          ≤ ((cantorSet g₁ D t).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD ((q_p ^ R : ℕ) : ℤ)])).card :=
            Finset.card_le_card hsub
        _ = ((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD ((q_p ^ R : ℕ) : ℤ)])).card *
              D.card ^ (t - R) :=
            card_cantorSet_mod_eq_of_dvd_gpow (by omega) hD (pow_dvd_pow_of_dvd hqp_dvd R) hRt a
        _ ≤ (g₁ / q_p) ^ R * D.card ^ (t - R) :=
            Nat.mul_le_mul_right _ (card_cantorSet_mod_primePow_le (by omega) (by omega) hqp_dvd hcop hD R a)
    have hcard_tR : (((cantorSet g₁ D t).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card : ℝ) ≤
        (((g₁ / q_p) ^ R : ℕ) : ℝ) * ((D.card : ℝ) ^ (t - R)) := by
      exact_mod_cast hcard_t
    have hsimp : ((d₀ : ℝ) * (((cantorSet g₁ D t).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card : ℝ) /
        ((D.card : ℝ) ^ t) / (d₀ : ℝ)) * ((D.card : ℝ) ^ R) =
        (((cantorSet g₁ D t).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card : ℝ) /
          ((D.card : ℝ) ^ (t - R)) := by
      have hpow : (D.card : ℝ) ^ t = (D.card : ℝ) ^ R * (D.card : ℝ) ^ (t - R) := by
        rw [← pow_add, Nat.add_sub_of_le hRt]
      rw [hpow]
      field_simp [hd₀R, hDpos.ne']
    rw [hsimp, div_le_iff₀ (pow_pos hDpos _)]
    calc (((cantorSet g₁ D t).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card : ℝ)
        ≤ (((g₁ / q_p) ^ R : ℕ) : ℝ) * ((D.card : ℝ) ^ (t - R)) := hcard_tR
      _ ≤ (((5 : ℝ) / 8) ^ R * ((D.card : ℝ) ^ R)) * ((D.card : ℝ) ^ (t - R)) :=
          mul_le_mul_of_nonneg_right hpow_ratio (by positivity)

/-! ## Section 3: Exact Finite Fourier Inversion on `ℤ / d ℤ` -/

/-- Exact indicator of `n ≡ a (mod d)` via additive characters on `ℤ / d ℤ`. -/
lemma char_orth_mod {d : ℕ} (hd : 1 ≤ d) (x : ℤ) :
    ∑ j ∈ Finset.range d, eAdd ((j : ℝ) * (x : ℝ) / (d : ℝ)) =
      if (d : ℤ) ∣ x then (d : ℂ) else 0 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  by_cases hdiv : (d : ℤ) ∣ x
  · simp only [hdiv, ↓reduceIte]
    obtain ⟨k, rfl⟩ := hdiv
    have hterm : ∀ j ∈ Finset.range d, eAdd ((j : ℝ) * (((d : ℤ) * k : ℤ) : ℝ) / (d : ℝ)) = 1 := by
      intro j _
      have harg : (j : ℝ) * (((d : ℤ) * k : ℤ) : ℝ) / (d : ℝ) = (((j : ℤ) * k : ℤ) : ℝ) := by
        push_cast; field_simp [hdpos.ne']
      rw [harg, eAdd_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [hdiv, ↓reduceIte]
    set ω : ℂ := eAdd ((x : ℝ) / (d : ℝ))
    have hgeom : ∀ j : ℕ, eAdd ((j : ℝ) * (x : ℝ) / (d : ℝ)) = ω ^ j := by
      intro j
      induction j with
      | zero => simp [eAdd_zero]
      | succ m ih =>
        rw [pow_succ, ← ih, ← eAdd_add]; congr 1; push_cast; ring
    simp_rw [hgeom]
    have hω_ne : ω ≠ 1 := by
      intro h1
      unfold ω eAdd at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero
      have hm' : (((x : ℝ) / (d : ℝ) : ℝ) : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc (2 * Real.pi * Complex.I) * (((x : ℝ) / (d : ℝ) : ℝ) : ℂ)
            = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
      have hR : (x : ℝ) / (d : ℝ) = (m : ℝ) := by exact_mod_cast hm'
      have hZ : x = (d : ℤ) * m := by
        have : (x : ℝ) = (d : ℝ) * (m : ℝ) := by
          rw [div_eq_iff hdpos.ne'] at hR; linarith
        exact_mod_cast this
      exact hdiv ⟨m, hZ⟩
    have hωd : ω ^ d = 1 := by
      rw [← hgeom d]
      have harg : (d : ℝ) * (x : ℝ) / (d : ℝ) = (x : ℝ) := by field_simp [hdpos.ne']
      rw [harg, eAdd_int]
    have hsum := geom_sum_mul ω d
    rw [hωd, sub_self] at hsum
    exact (mul_eq_zero.1 hsum).resolve_right (sub_ne_zero.2 hω_ne)

/-- **Uniform-in-Shift Finite Fourier Error Bound on `𝒜_D(R)`**:
For `g₁ ≥ 5`, `D ⊆ [0, g₁)` of size `g₁ - 1`, `d ≥ 1`, `R ≥ 1`, and ANY shift `a : ℤ`:
`|#{n ∈ 𝒜_D(R) : n ≡ a (mod d)} - (ρ_D(d; a) / d) * m^R|` is bounded uniformly in `a` by
`(if R < smoothExp g₁ d then ((5 / 8)^R * m^R) / coprimePart g₁ d else 0) +
  (m^R / d) * ∑_{q ∣ d, ¬ q ∣ smoothPart g₁ d} ∑_{1 ≤ h < q, gcd(h, q) = 1} ‖Φ_{D, R}(h / q)‖`. -/
theorem cantor_mod_error_le_fourier {g₁ : ℕ} (hg₁ : 5 ≤ g₁) {D : Finset ℕ}
    (hD : ∀ d ∈ D, d < g₁) (hDcard : D.card = g₁ - 1)
    {d R : ℕ} (hd : 1 ≤ d) (a : ℤ) :
    |(((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
        (rhoD g₁ D d a / (d : ℝ)) * ((D.card : ℝ) ^ R)| ≤
      (if R < smoothExp g₁ d then ((5 : ℝ) / 8) ^ R * ((D.card : ℝ) ^ R) / (coprimePart g₁ d : ℝ) else 0) +
        (((D.card : ℝ) ^ R) / (d : ℝ)) *
          ∑ q ∈ d.divisors.filter (fun q => ¬ q ∣ smoothPart g₁ d),
            ∑ h ∈ (Finset.Ico 1 q).filter (fun h => Nat.Coprime h q),
              ‖cantorFourier g₁ D R ((h : ℝ) / (q : ℝ))‖ := by
  set d₀ := smoothPart g₁ d
  set d₁ := coprimePart g₁ d
  have hd₀_pos : 1 ≤ d₀ := smoothPart_pos g₁ hd
  have hd₁_pos : 1 ≤ d₁ := coprimePart_pos g₁ hd
  have hd_eq : d₀ * d₁ = d := smoothPart_mul_coprimePart g₁ hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd₀_posR : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd₀_pos
  have hd₁_posR : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁_pos
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by rw [hDcard]; exact_mod_cast (by omega : 0 < g₁ - 1)
  have hmR_ne : ((D.card : ℂ) ^ R) ≠ 0 := by exact_mod_cast (pow_pos hDpos R).ne'
  -- Step 1: Exact Fourier expansion of `#{n ∈ 𝒜_D(R) : n ≡ a (mod d)}`.
  have hFourier : ((((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) : ℂ) =
      (((D.card : ℂ) ^ R) / (d : ℂ)) *
        ∑ j ∈ Finset.range d, eAdd (-((j : ℝ) * (a : ℝ)) / (d : ℝ)) * cantorFourier g₁ D R ((j : ℝ) / (d : ℝ)) := by
    have hcard_C : ((((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) : ℂ) =
        ((d : ℂ)⁻¹) * ∑ n ∈ cantorSet g₁ D R,
          ∑ j ∈ Finset.range d, eAdd ((j : ℝ) * (((n : ℤ) - a : ℤ) : ℝ) / (d : ℝ)) := by
      have hinner : ∀ n ∈ cantorSet g₁ D R,
          ∑ j ∈ Finset.range d, eAdd ((j : ℝ) * (((n : ℤ) - a : ℤ) : ℝ) / (d : ℝ)) =
            if (n : ℤ) ≡ a [ZMOD (d : ℤ)] then (d : ℂ) else 0 := by
        intro n _
        rw [char_orth_mod hd ((n : ℤ) - a)]
        have hiff : (d : ℤ) ∣ (n : ℤ) - a ↔ (n : ℤ) ≡ a [ZMOD (d : ℤ)] := by
          rw [Int.modEq_iff_dvd, dvd_sub_comm]
        simp [hiff]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        mul_left_comm, inv_mul_cancel₀ (by exact_mod_cast hd_pos.ne'), mul_one]
      norm_cast
    rw [hcard_C, Finset.sum_comm, div_eq_mul_inv, mul_comm ((D.card : ℂ) ^ R), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold cantorFourier
    rw [show ((D.card : ℂ) ^ R) * (eAdd (-((j : ℝ) * (a : ℝ)) / (d : ℝ)) *
        (((D.card : ℂ) ^ R)⁻¹ * ∑ n ∈ cantorSet g₁ D R, eAdd ((j : ℝ) / (d : ℝ) * (n : ℝ)))) =
        (((D.card : ℂ) ^ R) * ((D.card : ℂ) ^ R)⁻¹) *
        (eAdd (-((j : ℝ) * (a : ℝ)) / (d : ℝ)) * ∑ n ∈ cantorSet g₁ D R, eAdd ((j : ℝ) / (d : ℝ) * (n : ℝ))) by ring,
      mul_inv_cancel₀ hmR_ne, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← eAdd_add]; congr 1; push_cast; ring
  -- Step 2: Split `j ∈ range d` into `d₁ ∣ j` (Group 1) and `¬ d₁ ∣ j` (Group 2).
  have hsplit_j : ∑ j ∈ Finset.range d,
      eAdd (-((j : ℝ) * (a : ℝ)) / (d : ℝ)) * cantorFourier g₁ D R ((j : ℝ) / (d : ℝ)) =
      (∑ j ∈ (Finset.range d).filter (d₁ ∣ ·),
        eAdd (-((j : ℝ) * (a : ℝ)) / (d : ℝ)) * cantorFourier g₁ D R ((j : ℝ) / (d : ℝ))) +
      (∑ j ∈ (Finset.range d).filter (fun j => ¬ d₁ ∣ j),
        eAdd (-((j : ℝ) * (a : ℝ)) / (d : ℝ)) * cantorFourier g₁ D R ((j : ℝ) / (d : ℝ))) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- Step 3: Evaluate Group 1 = `d₀ / (D.card^R) * #{n ∈ 𝒜_D(R) : n ≡ a (mod d₀)}`.
  have hG1 : (((D.card : ℂ) ^ R) / (d : ℂ)) *
      (∑ j ∈ (Finset.range d).filter (d₁ ∣ ·),
        eAdd (-((j : ℝ) * (a : ℝ)) / (d : ℝ)) * cantorFourier g₁ D R ((j : ℝ) / (d : ℝ))) =
      ((((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card : ℝ) / (d₁ : ℝ) : ℝ) := by
    have hbij : ∑ j ∈ (Finset.range d).filter (d₁ ∣ ·),
        eAdd (-((j : ℝ) * (a : ℝ)) / (d : ℝ)) * cantorFourier g₁ D R ((j : ℝ) / (d : ℝ)) =
        ∑ k ∈ Finset.range d₀,
          eAdd (-((k : ℝ) * (a : ℝ)) / (d₀ : ℝ)) * cantorFourier g₁ D R ((k : ℝ) / (d₀ : ℝ)) := by
      refine Finset.sum_nbij' (· / d₁) (· * d₁) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact (Nat.div_lt_iff_lt_mul hd₁_pos).2 (by rw [hd_eq]; exact hj.1)
      · intro k hk
        simp only [Finset.mem_range, Finset.mem_filter] at hk ⊢
        exact ⟨by rw [← hd_eq]; exact Nat.mul_lt_mul_of_pos_right hk hd₁_pos, dvd_mul_left d₁ k⟩
      · intro j hj; exact Nat.div_mul_cancel (Finset.mem_filter.1 hj).2
      · intro k _; exact Nat.mul_div_cancel k hd₁_pos
      · intro j hj
        have hjd : j = (j / d₁) * d₁ := (Nat.div_mul_cancel (Finset.mem_filter.1 hj).2).symm
        have hdR : (d : ℝ) = (d₀ : ℝ) * (d₁ : ℝ) := by exact_mod_cast hd_eq.symm
        have hjR : (j : ℝ) = ((j / d₁ : ℕ) : ℝ) * (d₁ : ℝ) := by exact_mod_cast hjd
        congr 2
        · rw [hjR, hdR]; field_simp [hd₁_posR.ne', hd₀_posR.ne']
        · rw [hjR, hdR]; field_simp [hd₁_posR.ne', hd₀_posR.ne']
    rw [hbij]
    -- Apply the same Fourier inversion for `d₀`.
    have hFourier0 : ((((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card : ℝ) : ℂ) =
        (((D.card : ℂ) ^ R) / (d₀ : ℂ)) *
          ∑ k ∈ Finset.range d₀, eAdd (-((k : ℝ) * (a : ℝ)) / (d₀ : ℝ)) * cantorFourier g₁ D R ((k : ℝ) / (d₀ : ℝ)) := by
      have hcard_C0 : ((((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card : ℝ) : ℂ) =
          ((d₀ : ℂ)⁻¹) * ∑ n ∈ cantorSet g₁ D R,
            ∑ k ∈ Finset.range d₀, eAdd ((k : ℝ) * (((n : ℤ) - a : ℤ) : ℝ) / (d₀ : ℝ)) := by
        have hinner : ∀ n ∈ cantorSet g₁ D R,
            ∑ k ∈ Finset.range d₀, eAdd ((k : ℝ) * (((n : ℤ) - a : ℤ) : ℝ) / (d₀ : ℝ)) =
              if (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)] then (d₀ : ℂ) else 0 := by
          intro n _
          rw [char_orth_mod hd₀_pos ((n : ℤ) - a)]
          have hiff : (d₀ : ℤ) ∣ (n : ℤ) - a ↔ (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)] := by
            rw [Int.modEq_iff_dvd, dvd_sub_comm]
          simp [hiff]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          mul_left_comm, inv_mul_cancel₀ (by exact_mod_cast hd₀_posR.ne'), mul_one]
        norm_cast
      rw [hcard_C0, Finset.sum_comm, div_eq_mul_inv, mul_comm ((D.card : ℂ) ^ R), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold cantorFourier
      rw [show ((D.card : ℂ) ^ R) * (eAdd (-((k : ℝ) * (a : ℝ)) / (d₀ : ℝ)) *
          (((D.card : ℂ) ^ R)⁻¹ * ∑ n ∈ cantorSet g₁ D R, eAdd ((k : ℝ) / (d₀ : ℝ) * (n : ℝ)))) =
          (((D.card : ℂ) ^ R) * ((D.card : ℂ) ^ R)⁻¹) *
          (eAdd (-((k : ℝ) * (a : ℝ)) / (d₀ : ℝ)) * ∑ n ∈ cantorSet g₁ D R, eAdd ((k : ℝ) / (d₀ : ℝ) * (n : ℝ))) by ring,
        mul_inv_cancel₀ hmR_ne, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← eAdd_add]; congr 1; push_cast; ring
    have hdC : (d : ℂ) = (d₀ : ℂ) * (d₁ : ℂ) := by exact_mod_cast hd_eq.symm
    have hcast_div : (((((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card : ℝ) / (d₁ : ℝ) : ℝ) : ℂ) =
        ((((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card : ℝ) : ℂ) / (d₁ : ℂ) := by
      push_cast; rfl
    rw [hcast_div, hFourier0, hdC]
    ring
  -- Step 4: Bound Group 1 discrepancy against `(rhoD g₁ D d a / d) * m^R`.
  have hG1_err : |(((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card : ℝ) / (d₁ : ℝ) -
      (rhoD g₁ D d a / (d : ℝ)) * ((D.card : ℝ) ^ R)| ≤
      if R < smoothExp g₁ d then ((5 : ℝ) / 8) ^ R * ((D.card : ℝ) ^ R) / (d₁ : ℝ) else 0 := by
    split_ifs with hlt
    · have ⟨hb1, hb2⟩ := smooth_large_exp_bound hg₁ hD hDcard hd hlt a
      have hdR : (d : ℝ) = (d₀ : ℝ) * (d₁ : ℝ) := by exact_mod_cast hd_eq.symm
      have hrw : (rhoD g₁ D d a / (d : ℝ)) * ((D.card : ℝ) ^ R) =
          ((rhoD g₁ D d a / (d₀ : ℝ)) * ((D.card : ℝ) ^ R)) / (d₁ : ℝ) := by
        rw [hdR]; ring
      rw [hrw, ← sub_div, abs_div, abs_of_pos hd₁_posR]
      refine div_le_div_of_nonneg_right ?_ hd₁_posR.le
      have hnn1 : 0 ≤ (((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card : ℝ) := by positivity
      have hnn2 : 0 ≤ (rhoD g₁ D d a / (d₀ : ℝ)) * ((D.card : ℝ) ^ R) := by
        unfold rhoD; simp only [hd, ↓reduceIte]; positivity
      rw [abs_le]; constructor <;> linarith
    · push Not at hlt
      have heq_card := card_cantorSet_mod_eq_of_dvd_gpow (by omega) hD (smoothPart_dvd_gpow_smoothExp g₁ d) hlt a
      have hdR : (d : ℝ) = (d₀ : ℝ) * (d₁ : ℝ) := by exact_mod_cast hd_eq.symm
      have hsub : (((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card : ℝ) / (d₁ : ℝ) =
          (rhoD g₁ D d a / (d : ℝ)) * ((D.card : ℝ) ^ R) := by
        unfold rhoD; simp only [hd, ↓reduceIte]
        rw [heq_card, Nat.cast_mul, Nat.cast_pow, hdR]
        have hpow : (D.card : ℝ) ^ R = (D.card : ℝ) ^ (smoothExp g₁ d) * (D.card : ℝ) ^ (R - smoothExp g₁ d) := by
          rw [← pow_add, Nat.add_sub_of_le hlt]
        rw [hpow]
        field_simp [hd₀_posR.ne', hd₁_posR.ne', hDpos.ne']
        rfl
      rw [hsub, sub_self, abs_zero]
  -- Step 5: Bound Group 2 by reindexing `j ↦ (q, h) = (d / gcd(j, d), j / gcd(j, d))`.
  have hG2_norm : ‖∑ j ∈ (Finset.range d).filter (fun j => ¬ d₁ ∣ j),
      eAdd (-((j : ℝ) * (a : ℝ)) / (d : ℝ)) * cantorFourier g₁ D R ((j : ℝ) / (d : ℝ))‖ ≤
      ∑ q ∈ d.divisors.filter (fun q => ¬ q ∣ d₀),
        ∑ h ∈ (Finset.Ico 1 q).filter (fun h => Nat.Coprime h q),
          ‖cantorFourier g₁ D R ((h : ℝ) / (q : ℝ))‖ := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ j ∈ (Finset.range d).filter (fun j => ¬ d₁ ∣ j),
        ‖eAdd (-((j : ℝ) * (a : ℝ)) / (d : ℝ)) * cantorFourier g₁ D R ((j : ℝ) / (d : ℝ))‖ =
          ‖cantorFourier g₁ D R ((j : ℝ) / (d : ℝ))‖ := fun j _ => by
      rw [norm_mul, norm_eAdd, one_mul]
    rw [Finset.sum_congr rfl hpt]
    rw [Finset.sum_sigma']
    refine le_of_eq (Finset.sum_nbij'
      (fun j => (⟨d / Nat.gcd j d, j / Nat.gcd j d⟩ : Σ _ : ℕ, ℕ))
      (fun p => p.2 * (d / p.1)) ?_ ?_ ?_ ?_ ?_)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ico]
      have hj0 : 0 < j := by
        by_contra h0; push Not at h0
        have : j = 0 := by omega
        subst this; exact hj.2 (dvd_zero d₁)
      have hgcd_pos : 0 < Nat.gcd j d := Nat.gcd_pos_of_pos_right j hd
      have hq_dvd : d / Nat.gcd j d ∣ d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right j d)
      have hq_not_dvd : ¬ (d / Nat.gcd j d ∣ d₀) := by
        intro hq
        apply hj.2
        have hmul : d = Nat.gcd j d * (d / Nat.gcd j d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right j d)).symm
        obtain ⟨k, hk⟩ := hq
        have hd1_dvd_gcd : d₁ ∣ Nat.gcd j d := by
          have h1 : d₁ * (d / Nat.gcd j d * k) = d := by rw [← hk, mul_comm, hd_eq]
          have h2 : Nat.gcd j d * (d / Nat.gcd j d) = (d₁ * k) * (d / Nat.gcd j d) := by
            linarith [hmul, h1]
          have hq_pos : 0 < d / Nat.gcd j d := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right j d)) hgcd_pos
          have heq : Nat.gcd j d = d₁ * k := Nat.eq_of_mul_eq_mul_right hq_pos h2
          exact ⟨k, heq⟩
        exact dvd_trans hd1_dvd_gcd (Nat.gcd_dvd_left j d)
      refine ⟨⟨⟨hq_dvd, by omega⟩, hq_not_dvd⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
      · exact Nat.div_pos (Nat.le_of_dvd hj0 (Nat.gcd_dvd_left j d)) hgcd_pos
      · exact Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_right j d) hj.1
      · exact Nat.coprime_div_gcd_div_gcd hgcd_pos
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ico] at hp
      simp only [Finset.mem_filter, Finset.mem_range]
      have hq_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hp.1.1.1 hd
      have hdq_pos : 0 < d / p.1 := Nat.div_pos (Nat.le_of_dvd hd hp.1.1.1) hq_pos
      refine ⟨?_, ?_⟩
      · calc p.2 * (d / p.1) < p.1 * (d / p.1) := Nat.mul_lt_mul_of_pos_right hp.2.1.2 hdq_pos
          _ = d := Nat.mul_div_cancel' hp.1.1.1
      · intro hd1_dvd
        apply hp.1.2
        have hgcd : Nat.gcd (p.2 * (d / p.1)) d = d / p.1 := by
          set dq := d / p.1
          have hd_rew : d = p.1 * dq := (Nat.mul_div_cancel' hp.1.1.1).symm
          rw [hd_rew, Nat.gcd_mul_right, hp.2.2.gcd_eq_one, one_mul]
        have hd1_dvd_dq : d₁ ∣ d / p.1 := by
          rw [← hgcd]; exact Nat.dvd_gcd hd1_dvd (by rw [← hd_eq]; exact dvd_mul_left d₁ d₀)
        obtain ⟨k, hk⟩ := hd1_dvd_dq
        have hmul : p.1 * (d₁ * k) = d₀ * d₁ := by
          rw [← hk, Nat.mul_div_cancel' hp.1.1.1, hd_eq]
        have : p.1 * k = d₀ := Nat.eq_of_mul_eq_mul_right hd₁_pos (by linarith)
        exact ⟨k, this.symm⟩
    · intro j hj
      have hgcd_dvd := Nat.gcd_dvd_right j d
      have h1 : d / (d / Nat.gcd j d) = Nat.gcd j d := Nat.div_div_self hgcd_dvd (by omega)
      rw [h1]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_left j d)
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ico] at hp
      have hq_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hp.1.1.1 hd
      have hdq_pos : 0 < d / p.1 := Nat.div_pos (Nat.le_of_dvd hd hp.1.1.1) hq_pos
      have hgcd : Nat.gcd (p.2 * (d / p.1)) d = d / p.1 := by
        set dq := d / p.1
        have hd_rew : d = p.1 * dq := (Nat.mul_div_cancel' hp.1.1.1).symm
        rw [hd_rew, Nat.gcd_mul_right, hp.2.2.gcd_eq_one, one_mul]
      refine Sigma.ext ?_ (heq_of_eq ?_)
      · dsimp; rw [hgcd]; exact Nat.div_div_self hp.1.1.1 (by omega)
      · dsimp; rw [hgcd]; exact Nat.mul_div_cancel p.2 hdq_pos
    · intro j _
      have hgcd_pos : (0 : ℝ) < (Nat.gcd j d : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right j hd
      have hj_eq : (j : ℝ) = ((j / Nat.gcd j d : ℕ) : ℝ) * (Nat.gcd j d : ℝ) := by
        exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left j d)).symm
      have hd_eq' : (d : ℝ) = ((d / Nat.gcd j d : ℕ) : ℝ) * (Nat.gcd j d : ℝ) := by
        exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right j d)).symm
      congr 2; dsimp; rw [hj_eq, hd_eq']; field_simp [hgcd_pos.ne']
  -- Step 6: Combine Group 1 and Group 2 via triangle inequality.
  have hdiff_C : ((((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
      (rhoD g₁ D d a / (d : ℝ)) * ((D.card : ℝ) ^ R) : ℂ) =
      (((((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card : ℝ) / (d₁ : ℝ) -
        (rhoD g₁ D d a / (d : ℝ)) * ((D.card : ℝ) ^ R) : ℝ) : ℂ) +
      (((D.card : ℂ) ^ R) / (d : ℂ)) *
        (∑ j ∈ (Finset.range d).filter (fun j => ¬ d₁ ∣ j),
          eAdd (-((j : ℝ) * (a : ℝ)) / (d : ℝ)) * cantorFourier g₁ D R ((j : ℝ) / (d : ℝ))) := by
    rw [hFourier, hsplit_j, mul_add, hG1]
    push_cast; ring
  have hnorm_eq : |(((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
      (rhoD g₁ D d a / (d : ℝ)) * ((D.card : ℝ) ^ R)| =
      ‖((((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
        (rhoD g₁ D d a / (d : ℝ)) * ((D.card : ℝ) ^ R) : ℂ)‖ := by
    have hcast : (((((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
        (rhoD g₁ D d a / (d : ℝ)) * ((D.card : ℝ) ^ R) : ℝ) : ℂ) =
        ((((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
        (rhoD g₁ D d a / (d : ℝ)) * ((D.card : ℝ) ^ R) : ℂ) := by push_cast; rfl
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hdiff_C]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, Complex.norm_pow,
    Complex.norm_natCast, Complex.norm_natCast]
  exact add_le_add hG1_err (mul_le_mul_of_nonneg_left hG2_norm (by positivity))

/-! ## Section 4: Small-Modulus `g₁`-Adic Doubling Contraction (`ml4-lem:cantor_fourier`) -/

/-- Distance to the nearest integer `‖x‖_{ℝ/ℤ} = |x - round x|`. -/
noncomputable def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

lemma distToInt_eq_of_lt_half {x : ℝ} {k : ℤ} (h : |x - (k : ℝ)| < 1 / 2) :
    distToInt x = |x - (k : ℝ)| := by
  have hround : round x = k := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
      have : (1 : ℤ) ≤ |round x - k| := Int.one_le_abs (sub_ne_zero.2 hne)
      exact_mod_cast this
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      have : (round x : ℝ) - (k : ℝ) = (x - (k : ℝ)) - (x - (round x : ℝ)) := by ring
      rw [this]; exact (abs_sub _ _).trans (by linarith)
    have hhalf := abs_sub_round x
    linarith
  unfold distToInt; rw [hround]

lemma distToInt_mul_of_lt {g : ℕ} (hg : 1 ≤ g) {x : ℝ}
    (hx : distToInt x < 1 / (2 * (g : ℝ))) :
    distToInt ((g : ℝ) * x) = (g : ℝ) * distToInt x := by
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  set k : ℤ := (g : ℤ) * round x
  have hdiff : (g : ℝ) * x - (k : ℝ) = (g : ℝ) * (x - (round x : ℝ)) := by
    dsimp [k]; push_cast; ring
  have hlt : |(g : ℝ) * x - (k : ℝ)| < 1 / 2 := by
    rw [hdiff, abs_mul, abs_of_pos hgpos]
    have h1 : (g : ℝ) * |x - (round x : ℝ)| < (g : ℝ) * (1 / (2 * (g : ℝ))) :=
      mul_lt_mul_of_pos_left hx hgpos
    have h2 : (g : ℝ) * (1 / (2 * (g : ℝ))) = 1 / 2 := by field_simp [hgpos.ne']
    linarith
  rw [distToInt_eq_of_lt_half hlt, hdiff, abs_mul, abs_of_pos hgpos]; rfl

/-- If `q ≥ 2`, `¬ q ∣ smoothPart g₁ q`, and `gcd(h, q) = 1`, then `q ∤ g₁^j * h`,
so `distToInt (g₁^j * (h / q)) ≥ 1 / q`. -/
lemma distToInt_gpow_div_ge {g₁ q h : ℕ} (hq : 2 ≤ q) (hnot : ¬ q ∣ smoothPart g₁ q)
    (hcop : Nat.Coprime h q) (j : ℕ) :
    1 / (q : ℝ) ≤ distToInt ((g₁ : ℝ) ^ j * ((h : ℝ) / (q : ℝ))) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hndvd : ¬ (q ∣ g₁ ^ j * h) := by
    intro hdvd
    have hdvd_g : q ∣ g₁ ^ j := hcop.symm.dvd_of_dvd_mul_right hdvd
    apply hnot
    have hcop1 : coprimePart g₁ q = 1 := by
      unfold coprimePart
      refine Finset.prod_eq_one fun p hp => ?_
      exfalso
      rw [Finset.mem_filter] at hp
      have hprime := Nat.prime_of_mem_primeFactors hp.1
      have hpdvd : p ∣ g₁ ^ j := dvd_trans (Nat.dvd_of_mem_primeFactors hp.1) hdvd_g
      exact hp.2 (hprime.dvd_of_dvd_pow hpdvd)
    have hmul := smoothPart_mul_coprimePart g₁ (by omega : 1 ≤ q)
    rw [hcop1, mul_one] at hmul
    rw [hmul]
  unfold distToInt
  set k : ℤ := round ((g₁ : ℝ) ^ j * ((h : ℝ) / (q : ℝ)))
  have hne : ((g₁ ^ j * h : ℕ) : ℤ) - k * (q : ℤ) ≠ 0 := by
    intro h0
    apply hndvd
    have heqZ : ((g₁ ^ j * h : ℕ) : ℤ) = (q : ℤ) * k := by linarith
    have hdvdZ : (q : ℤ) ∣ ((g₁ ^ j * h : ℕ) : ℤ) := ⟨k, heqZ⟩
    exact Int.natCast_dvd_natCast.1 hdvdZ
  have hge1 : (1 : ℝ) ≤ |((g₁ ^ j * h : ℕ) : ℝ) - (k : ℝ) * (q : ℝ)| := by
    have : (1 : ℤ) ≤ |((g₁ ^ j * h : ℕ) : ℤ) - k * (q : ℤ)| := Int.one_le_abs hne
    exact_mod_cast this
  have hrew : (g₁ : ℝ) ^ j * ((h : ℝ) / (q : ℝ)) - (k : ℝ) =
      (((g₁ ^ j * h : ℕ) : ℝ) - (k : ℝ) * (q : ℝ)) / (q : ℝ) := by
    push_cast; field_simp [hqpos.ne']
  rw [hrew, abs_div, abs_of_pos hqpos]
  exact div_le_div_of_nonneg_right hge1 hqpos.le

/-- In every block `[s, s + L₀)` with `2 * q < g₁ ^ L₀`, some `j` satisfies
`distToInt (g₁^j * (h / q)) ≥ 1 / (2 * g₁)`. -/
lemma exists_block_large_distToInt {g₁ q h L₀ : ℕ} (hg₁ : 2 ≤ g₁) (hq : 2 ≤ q)
    (hnot : ¬ q ∣ smoothPart g₁ q) (hcop : Nat.Coprime h q) (hL₀ : 2 * q < g₁ ^ L₀) (s : ℕ) :
    ∃ j ∈ Finset.Ico s (s + L₀),
      1 / (2 * (g₁ : ℝ)) ≤ distToInt ((g₁ : ℝ) ^ j * ((h : ℝ) / (q : ℝ))) := by
  by_contra hall
  push Not at hall
  have hind : ∀ i ≤ L₀,
      distToInt ((g₁ : ℝ) ^ (s + i) * ((h : ℝ) / (q : ℝ))) =
        (g₁ : ℝ) ^ i * distToInt ((g₁ : ℝ) ^ s * ((h : ℝ) / (q : ℝ))) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hlt : distToInt ((g₁ : ℝ) ^ (s + i) * ((h : ℝ) / (q : ℝ))) < 1 / (2 * (g₁ : ℝ)) :=
        hall (s + i) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have hstep := distToInt_mul_of_lt (by omega : 1 ≤ g₁) hlt
      have harg : (g₁ : ℝ) * ((g₁ : ℝ) ^ (s + i) * ((h : ℝ) / (q : ℝ))) =
          (g₁ : ℝ) ^ (s + (i + 1)) * ((h : ℝ) / (q : ℝ)) := by
        rw [show s + (i + 1) = (s + i) + 1 by omega, pow_succ']; ring
      rw [harg] at hstep
      rw [hstep, ih (by omega), pow_succ']; ring
  have htop := hind L₀ le_rfl
  have hge := distToInt_gpow_div_ge hq hnot hcop s
  have hle := distToInt_le_half ((g₁ : ℝ) ^ (s + L₀) * ((h : ℝ) / (q : ℝ)))
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have h2q : 2 * (q : ℝ) < (g₁ : ℝ) ^ L₀ := by exact_mod_cast hL₀
  have hprod : (g₁ : ℝ) ^ L₀ * (1 / (q : ℝ)) ≤ (g₁ : ℝ) ^ L₀ * distToInt ((g₁ : ℝ) ^ s * ((h : ℝ) / (q : ℝ))) :=
    mul_le_mul_of_nonneg_left hge (by positivity)
  have hgt2 : (2 : ℝ) < (g₁ : ℝ) ^ L₀ * (1 / (q : ℝ)) := by
    rw [mul_one_div, lt_div_iff₀ hqpos]; linarith
  linarith

/-- Elementary phase bound: `‖1 + e(θ)‖ ≤ 2 - 4 * (distToInt θ)^2`. -/
lemma norm_one_add_eAdd_le (θ : ℝ) :
    ‖(1 : ℂ) + eAdd θ‖ ≤ 2 - 4 * (distToInt θ) ^ 2 := by
  set k : ℤ := round θ
  set δ : ℝ := θ - (k : ℝ)
  have hδ_eq : |δ| = distToInt θ := rfl
  have hδ_half : |δ| ≤ 1 / 2 := distToInt_le_half θ
  have heq : eAdd θ = eAdd δ := by
    have : θ = δ + (k : ℝ) := by dsimp [δ]; ring
    rw [this, eAdd_add, eAdd_int, mul_one]
  rw [heq]
  have hnorm_eq : ‖(1 : ℂ) + eAdd δ‖ = 2 * Real.cos (Real.pi * |δ|) := by
    have hcos_nn : 0 ≤ Real.cos (Real.pi * |δ|) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, abs_nonneg δ], by nlinarith [Real.pi_pos]⟩
    have hsq : ‖(1 : ℂ) + eAdd δ‖ ^ 2 = (2 * Real.cos (Real.pi * |δ|)) ^ 2 := by
      have hre : ((1 : ℂ) + eAdd δ).re = 1 + Real.cos (2 * Real.pi * δ) := by
        unfold eAdd
        have h1 : 2 * Real.pi * Complex.I * (δ : ℂ) = ((2 * Real.pi * δ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [Complex.add_re, Complex.one_re, h1, Complex.exp_ofReal_mul_I_re]
      have him : ((1 : ℂ) + eAdd δ).im = Real.sin (2 * Real.pi * δ) := by
        unfold eAdd
        have h1 : 2 * Real.pi * Complex.I * (δ : ℂ) = ((2 * Real.pi * δ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [Complex.add_im, Complex.one_im, zero_add, h1, Complex.exp_ofReal_mul_I_im]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * δ)
      have h2cos : Real.cos (2 * Real.pi * δ) = 2 * Real.cos (Real.pi * δ) ^ 2 - 1 := by
        have := Real.cos_two_mul (Real.pi * δ)
        rw [show 2 * (Real.pi * δ) = 2 * Real.pi * δ by ring] at this
        exact this
      have hcos_abs : Real.cos (Real.pi * |δ|) = Real.cos (Real.pi * δ) := by
        rw [← Real.cos_abs (Real.pi * δ), abs_mul, abs_of_pos Real.pi_pos]
      rw [hcos_abs]
      nlinarith [hsc, h2cos]
    nlinarith [norm_nonneg ((1 : ℂ) + eAdd δ), hcos_nn, hsq]
  rw [hnorm_eq, ← hδ_eq]
  set u : ℝ := |δ|
  have hu0 : 0 ≤ u := abs_nonneg _
  have hu_half : u ≤ 1 / 2 := hδ_half
  have hsin : u ≤ Real.sin (Real.pi * u / 2) := by
    have h1 := Real.mul_le_sin (x := Real.pi * u / 2) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have h2 : 2 / Real.pi * (Real.pi * u / 2) = u := by field_simp [Real.pi_pos.ne']
    linarith
  have hcos_le : Real.cos (Real.pi * u) ≤ 1 - 2 * u ^ 2 := by
    have h2 := Real.cos_two_mul' (Real.pi * u / 2)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * u / 2)
    rw [show 2 * (Real.pi * u / 2) = Real.pi * u by ring] at h2
    nlinarith [h2, hsc, sq_le_sq.2 (show |u| ≤ |Real.sin (Real.pi * u / 2)| by
      rw [abs_of_nonneg hu0, abs_of_nonneg (hu0.trans hsin)]; exact hsin)]
  linarith

/-- Single-digit contraction when `D` contains two consecutive digits `d₀, d₀ + 1 ∈ D`. -/
lemma norm_psiD_le_of_consec {D : Finset ℕ} {d₀ : ℕ} (h1 : d₀ ∈ D) (h2 : d₀ + 1 ∈ D) (θ : ℝ) :
    ‖psiD D θ‖ ≤ 1 - 4 * (distToInt θ) ^ 2 / (D.card : ℝ) := by
  have hne : d₀ ≠ d₀ + 1 := by omega
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast (Finset.card_pos.2 ⟨d₀, h1⟩)
  have hcard2 : 2 ≤ D.card := by
    have hsub : ({d₀, d₀ + 1} : Finset ℕ) ⊆ D := by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  set D' := (D.erase d₀).erase (d₀ + 1)
  have hD'_card : (D'.card : ℝ) = (D.card : ℝ) - 2 := by
    have h2' : d₀ + 1 ∈ D.erase d₀ := Finset.mem_erase.2 ⟨hne.symm, h2⟩
    have hc : D'.card = D.card - 2 := by
      dsimp [D']; rw [Finset.card_erase_of_mem h2', Finset.card_erase_of_mem h1]; omega
    rw [hc, Nat.cast_sub hcard2]; simp
  have hsplit : ∑ d ∈ D, eAdd (θ * (d : ℝ)) =
      (eAdd (θ * (d₀ : ℝ)) + eAdd (θ * ((d₀ + 1 : ℕ) : ℝ))) + ∑ d ∈ D', eAdd (θ * (d : ℝ)) := by
    have h2' : d₀ + 1 ∈ D.erase d₀ := Finset.mem_erase.2 ⟨hne.symm, h2⟩
    rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2']; ring
  have hpair : ‖eAdd (θ * (d₀ : ℝ)) + eAdd (θ * ((d₀ + 1 : ℕ) : ℝ))‖ ≤ 2 - 4 * (distToInt θ) ^ 2 := by
    have hfac : eAdd (θ * (d₀ : ℝ)) + eAdd (θ * ((d₀ + 1 : ℕ) : ℝ)) =
        eAdd (θ * (d₀ : ℝ)) * ((1 : ℂ) + eAdd θ) := by
      rw [mul_add, mul_one, ← eAdd_add]; congr 2; push_cast; ring
    rw [hfac, norm_mul, norm_eAdd, one_mul]
    exact norm_one_add_eAdd_le θ
  have hrest : ‖∑ d ∈ D', eAdd (θ * (d : ℝ))‖ ≤ (D'.card : ℝ) := by
    calc ‖∑ d ∈ D', eAdd (θ * (d : ℝ))‖
        ≤ ∑ d ∈ D', ‖eAdd (θ * (d : ℝ))‖ := norm_sum_le _ _
      _ = (D'.card : ℝ) := by simp [norm_eAdd]
  unfold psiD
  rw [norm_mul, norm_inv, Complex.norm_natCast, hsplit]
  calc (D.card : ℝ)⁻¹ * ‖(eAdd (θ * (d₀ : ℝ)) + eAdd (θ * ((d₀ + 1 : ℕ) : ℝ))) + ∑ d ∈ D', eAdd (θ * (d : ℝ))‖
      ≤ (D.card : ℝ)⁻¹ * ((2 - 4 * (distToInt θ) ^ 2) + (D'.card : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hpair hrest)) (by positivity)
    _ = 1 - 4 * (distToInt θ) ^ 2 / (D.card : ℝ) := by
        rw [hD'_card]; field_simp [hDpos.ne']; ring

/-- **Small-Modulus `g₁`-Adic Doubling Contraction (`ml4-lem:cantor_fourier`)**:
For `g₁ ≥ 5`, `b₀ < g₁`, `D = (range g₁).erase b₀`, `q ≥ 2` with `¬ q ∣ smoothPart g₁ q`,
`gcd(h, q) = 1`, and `L₀ ≥ 1` with `2 * q < g₁ ^ L₀`:
`‖Φ_{D, R}(h / q)‖ ≤ exp(- ⌊R / L₀⌋ / (|D| * g₁²))`. -/
theorem cantor_fourier_small_mod {g₁ b₀ : ℕ} (hg₁ : 5 ≤ g₁) (hb₀ : b₀ < g₁)
    {q h L₀ R : ℕ} (hq : 2 ≤ q) (hnot : ¬ q ∣ smoothPart g₁ q)
    (hcop : Nat.Coprime h q) (hL₀_pos : 1 ≤ L₀) (hL₀ : 2 * q < g₁ ^ L₀) :
    let D := (Finset.range g₁).erase b₀
    ‖cantorFourier g₁ D R ((h : ℝ) / (q : ℝ))‖ ≤
      Real.exp (-((R / L₀ : ℕ) : ℝ) / ((D.card : ℝ) * (g₁ : ℝ) ^ 2)) := by
  intro D
  have hD : ∀ d ∈ D, d < g₁ := fun d hd => Finset.mem_range.1 (Finset.mem_of_mem_erase hd)
  have hDcard : D.card = g₁ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 hb₀), Finset.card_range]
  have hDne : D.Nonempty := Finset.card_pos.1 (by omega)
  have hconsec : ∃ d₀, d₀ ∈ D ∧ d₀ + 1 ∈ D := by
    by_cases h01 : b₀ ≤ 1
    · refine ⟨2, Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩,
        Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩⟩
    · refine ⟨0, Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩,
        Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩⟩
  obtain ⟨d₀, hd₀1, hd₀2⟩ := hconsec
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hDne.card_pos
  have hg1pos : (0 : ℝ) < (g₁ : ℝ) := by positivity
  set B := R / L₀
  set c₀ : ℝ := 1 / ((D.card : ℝ) * (g₁ : ℝ) ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have hblock : ∀ t : ℕ, ∏ j ∈ Finset.Ico (t * L₀) ((t + 1) * L₀),
      ‖psiD D ((g₁ : ℝ) ^ j * ((h : ℝ) / (q : ℝ)))‖ ≤ Real.exp (-c₀) := by
    intro t
    have hsucc : (t + 1) * L₀ = t * L₀ + L₀ := by ring
    rw [hsucc]
    obtain ⟨j₀, hj₀, hdist⟩ := exists_block_large_distToInt (by omega) hq hnot hcop hL₀ (t * L₀)
    rw [← Finset.mul_prod_erase _ _ hj₀]
    have hrest : ∏ j ∈ (Finset.Ico (t * L₀) (t * L₀ + L₀)).erase j₀,
        ‖psiD D ((g₁ : ℝ) ^ j * ((h : ℝ) / (q : ℝ)))‖ ≤ 1 := by
      calc _ ≤ ∏ _j ∈ (Finset.Ico (t * L₀) (t * L₀ + L₀)).erase j₀, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_psiD_le_one hDne _)
        _ = 1 := by simp
    have hj₀_le : ‖psiD D ((g₁ : ℝ) ^ j₀ * ((h : ℝ) / (q : ℝ)))‖ ≤ Real.exp (-c₀) := by
      have h1 := norm_psiD_le_of_consec hd₀1 hd₀2 ((g₁ : ℝ) ^ j₀ * ((h : ℝ) / (q : ℝ)))
      have hsq : 1 / (4 * (g₁ : ℝ) ^ 2) ≤ (distToInt ((g₁ : ℝ) ^ j₀ * ((h : ℝ) / (q : ℝ)))) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hdist 2
        have heq : (1 / (2 * (g₁ : ℝ))) ^ 2 = 1 / (4 * (g₁ : ℝ) ^ 2) := by ring
        linarith
      have h2 : c₀ ≤ 4 * (distToInt ((g₁ : ℝ) ^ j₀ * ((h : ℝ) / (q : ℝ)))) ^ 2 / (D.card : ℝ) := by
        dsimp [c₀]
        have h3 : 4 * (1 / (4 * (g₁ : ℝ) ^ 2)) / (D.card : ℝ) = 1 / ((D.card : ℝ) * (g₁ : ℝ) ^ 2) := by
          field_simp [hDpos.ne', hg1pos.ne']
        have h4 : 4 * (1 / (4 * (g₁ : ℝ) ^ 2)) / (D.card : ℝ) ≤
            4 * (distToInt ((g₁ : ℝ) ^ j₀ * ((h : ℝ) / (q : ℝ)))) ^ 2 / (D.card : ℝ) := by
          gcongr
        linarith
      have h3 : 1 - c₀ ≤ Real.exp (-c₀) := by linarith [Real.add_one_le_exp (-c₀)]
      linarith
    exact (mul_le_mul_of_nonneg_left hrest (norm_nonneg _)).trans (by rw [mul_one]; exact hj₀_le)
  rw [cantorFourier_eq_prod hD R, norm_prod]
  have hBL : B * L₀ ≤ R := Nat.div_mul_le_self R L₀
  have hsplit_R : Finset.range R = Finset.range (B * L₀) ∪ Finset.Ico (B * L₀) R := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj_R : Disjoint (Finset.range (B * L₀)) (Finset.Ico (B * L₀) R) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
  rw [hsplit_R, Finset.prod_union hdisj_R]
  have htail : ∏ j ∈ Finset.Ico (B * L₀) R, ‖psiD D ((g₁ : ℝ) ^ j * ((h : ℝ) / (q : ℝ)))‖ ≤ 1 := by
    calc _ ≤ ∏ _j ∈ Finset.Ico (B * L₀) R, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_psiD_le_one hDne _)
      _ = 1 := by simp
  have hprod_blocks : ∀ m : ℕ, ∏ j ∈ Finset.range (m * L₀),
      ‖psiD D ((g₁ : ℝ) ^ j * ((h : ℝ) / (q : ℝ)))‖ ≤ (Real.exp (-c₀)) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hml : (m + 1) * L₀ = m * L₀ + L₀ := by ring
      have hU : Finset.range ((m + 1) * L₀) = Finset.range (m * L₀) ∪ Finset.Ico (m * L₀) ((m + 1) * L₀) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hD' : Disjoint (Finset.range (m * L₀)) (Finset.Ico (m * L₀) ((m + 1) * L₀)) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
      rw [hU, Finset.prod_union hD', pow_succ]
      exact mul_le_mul ih (hblock m) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have h1 : (∏ j ∈ Finset.range (B * L₀), ‖psiD D ((g₁ : ℝ) ^ j * ((h : ℝ) / (q : ℝ)))‖) *
      (∏ j ∈ Finset.Ico (B * L₀) R, ‖psiD D ((g₁ : ℝ) ^ j * ((h : ℝ) / (q : ℝ)))‖) ≤
      (Real.exp (-c₀)) ^ B := by
    calc _ ≤ (∏ j ∈ Finset.range (B * L₀), ‖psiD D ((g₁ : ℝ) ^ j * ((h : ℝ) / (q : ℝ)))‖) * 1 :=
          mul_le_mul_of_nonneg_left htail (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = ∏ j ∈ Finset.range (B * L₀), ‖psiD D ((g₁ : ℝ) ^ j * ((h : ℝ) / (q : ℝ)))‖ := mul_one _
      _ ≤ (Real.exp (-c₀)) ^ B := hprod_blocks B
  have hexp_eq : (Real.exp (-c₀)) ^ B = Real.exp (-((B : ℝ)) / ((D.card : ℝ) * (g₁ : ℝ) ^ 2)) := by
    rw [← Real.exp_natCast_mul]; congr 1; dsimp [c₀]; ring
  rwa [hexp_eq] at h1

/-! ## Section 5: General Well-Spaced 1D Sobolev–Gallagher & Dyadic Farey Bound -/

/-- **General 1D Sobolev–Gallagher Inequality on Arbitrary `δ`-Well-Spaced Points**:
For any `C¹` function `f : ℝ → ℂ`, `δ > 0`, and any finite set `S : Finset ℝ` inside
`[δ/2, 1 - δ/2]` with pairwise spacing `≥ δ`:
`∑ x ∈ S, ‖f x‖ ≤ (1 / δ) * (∫ θ in 0..1, ‖f θ‖) + (∫ θ in 0..1, ‖deriv f θ‖)`. -/
theorem sobolev_gallagher_well_spaced {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {δ : ℝ} (hδ : 0 < δ)
    (S : Finset ℝ)
    (hmem : ∀ x ∈ S, δ / 2 ≤ x ∧ x ≤ 1 - δ / 2)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    ∑ x ∈ S, ‖f x‖ ≤
      (1 / δ) * (∫ θ in (0 : ℝ)..1, ‖f θ‖) + (∫ θ in (0 : ℝ)..1, ‖deriv f θ‖) := by
  have hcont_f : Continuous (fun θ => ‖f θ‖) := hf.continuous.norm
  have hcont_df : Continuous (fun θ => ‖deriv f θ‖) := (hf.continuous_deriv (by simp)).norm
  have hcell : ∀ a b θ : ℝ, a < b → a ≤ θ → θ ≤ b →
      ‖f θ‖ ≤ (1 / (b - a)) * (∫ t in a..b, ‖f t‖) + (∫ t in a..b, ‖deriv f t‖) := by
    intro a b θ hab haθ hθb
    have hpt : ∀ t ∈ Set.Icc a b, ‖f θ‖ ≤ ‖f t‖ + ∫ u in a..b, ‖deriv f u‖ := by
      intro t ht
      have hftc : f θ - f t = ∫ u in t..θ, deriv f u :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ => (hf.differentiable (by simp) u).hasDerivAt)
          ((hf.continuous_deriv (by simp)).intervalIntegrable t θ)).symm
      have hdiff : ‖f θ - f t‖ ≤ ∫ u in a..b, ‖deriv f u‖ := by
        rw [hftc]
        rcases le_total t θ with htθ | hθt
        · calc ‖∫ u in t..θ, deriv f u‖
              ≤ ∫ u in t..θ, ‖deriv f u‖ := intervalIntegral.norm_integral_le_integral_norm htθ
            _ ≤ ∫ u in a..b, ‖deriv f u‖ := by
                have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
                  (a := a) (b := t) (c := θ) (hcont_df.intervalIntegrable _ _) (hcont_df.intervalIntegrable _ _)
                have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
                  (a := a) (b := θ) (c := b) (hcont_df.intervalIntegrable _ _) (hcont_df.intervalIntegrable _ _)
                have hn1 : 0 ≤ ∫ u in a..t, ‖deriv f u‖ :=
                  intervalIntegral.integral_nonneg ht.1 (fun _ _ => norm_nonneg _)
                have hn2 : 0 ≤ ∫ u in θ..b, ‖deriv f u‖ :=
                  intervalIntegral.integral_nonneg hθb (fun _ _ => norm_nonneg _)
                linarith
        · rw [intervalIntegral.integral_symm, norm_neg]
          calc ‖∫ u in θ..t, deriv f u‖
              ≤ ∫ u in θ..t, ‖deriv f u‖ := intervalIntegral.norm_integral_le_integral_norm hθt
            _ ≤ ∫ u in a..b, ‖deriv f u‖ := by
                have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
                  (a := a) (b := θ) (c := t) (hcont_df.intervalIntegrable _ _) (hcont_df.intervalIntegrable _ _)
                have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
                  (a := a) (b := t) (c := b) (hcont_df.intervalIntegrable _ _) (hcont_df.intervalIntegrable _ _)
                have hn1 : 0 ≤ ∫ u in a..θ, ‖deriv f u‖ :=
                  intervalIntegral.integral_nonneg haθ (fun _ _ => norm_nonneg _)
                have hn2 : 0 ≤ ∫ u in t..b, ‖deriv f u‖ :=
                  intervalIntegral.integral_nonneg ht.2 (fun _ _ => norm_nonneg _)
                linarith
      have htri : ‖f θ‖ ≤ ‖f t‖ + ‖f θ - f t‖ := by
        have : f θ = f t + (f θ - f t) := by ring
        conv_lhs => rw [this]
        exact norm_add_le _ _
      linarith
    have hint_le := intervalIntegral.integral_mono_on (μ := volume) hab.le
      (continuous_const.intervalIntegrable a b)
      ((hcont_f.intervalIntegrable a b).add (continuous_const.intervalIntegrable a b)) hpt
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add
      (hcont_f.intervalIntegrable a b) (continuous_const.intervalIntegrable a b),
      intervalIntegral.integral_const] at hint_le
    simp only [smul_eq_mul] at hint_le
    have hba : 0 < b - a := sub_pos.2 hab
    have hdiv := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 hba.le)
    rw [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul] at hdiv
    have hrhs : (b - a)⁻¹ * ((∫ t in a..b, ‖f t‖) + (b - a) * ∫ u in a..b, ‖deriv f u‖) =
        (1 / (b - a)) * (∫ t in a..b, ‖f t‖) + ∫ u in a..b, ‖deriv f u‖ := by
      field_simp [hba.ne']
    linarith
  have hsum_list : ∀ (g : ℝ → ℝ), Continuous g → (∀ t, 0 ≤ g t) →
      ∀ (L : List ℝ) (lo : ℝ), lo ≤ 1 →
        (∀ x ∈ L, lo + δ / 2 ≤ x ∧ x ≤ 1 - δ / 2) →
        L.Pairwise (fun x y => x + δ ≤ y) →
        (L.map (fun x => ∫ t in (x - δ / 2)..(x + δ / 2), g t)).sum ≤ ∫ t in lo..1, g t := by
    intro g hg_cont hg_nn L
    induction L with
    | nil =>
      intro lo hlo _ _
      simpa using intervalIntegral.integral_nonneg hlo (fun t _ => hg_nn t)
    | cons x xs ih =>
      intro lo hlo hmemL hpw
      rw [List.pairwise_cons] at hpw
      have hx_mem := hmemL x (List.mem_cons_self ..)
      have hx_lo : lo ≤ x - δ / 2 := by linarith [hx_mem.1]
      have hx_hi : x + δ / 2 ≤ 1 := by linarith [hx_mem.2]
      have htail := ih (x + δ / 2) hx_hi (fun y hy => by
        have hxy := hpw.1 y hy
        have hym := hmemL y (List.mem_cons_of_mem x hy)
        exact ⟨by linarith, hym.2⟩) hpw.2
      simp only [List.map_cons, List.sum_cons]
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := lo) (b := x - δ / 2) (c := x + δ / 2)
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := lo) (b := x + δ / 2) (c := 1)
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
      have hn1 : 0 ≤ ∫ t in lo..(x - δ / 2), g t :=
        intervalIntegral.integral_nonneg hx_lo (fun t _ => hg_nn t)
      linarith
  set L : List ℝ := S.sort (· ≤ ·)
  have hL_mem : ∀ x ∈ L, x ∈ S := fun x hx => (Finset.mem_sort (r := (· ≤ ·))).1 hx
  have hL_pw : L.Pairwise (fun x y => x + δ ≤ y) := by
    have hnd : L.Nodup := Finset.sort_nodup (r := (· ≤ ·)) S
    have hsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have hpair := List.Pairwise.and hnd hsorted
    refine hpair.imp_of_mem fun {x y} hx hy ⟨hne, hle⟩ => ?_
    have hs := hsep x (hL_mem x hx) y (hL_mem y hy) hne
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at hs
    linarith
  have hsum_cells : ∀ g : ℝ → ℝ, Continuous g → (∀ t, 0 ≤ g t) →
      ∑ x ∈ S, (∫ t in (x - δ / 2)..(x + δ / 2), g t) ≤ ∫ t in (0 : ℝ)..1, g t := by
    intro g hg_cont hg_nn
    have hlist_eq : ∑ x ∈ S, (∫ t in (x - δ / 2)..(x + δ / 2), g t) =
        (L.map (fun x => ∫ t in (x - δ / 2)..(x + δ / 2), g t)).sum := by
      have h1 : ∑ x ∈ S, (∫ t in (x - δ / 2)..(x + δ / 2), g t) =
          (S.toList.map (fun x => ∫ t in (x - δ / 2)..(x + δ / 2), g t)).sum := by
        rw [Finset.sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rw [h1]
      exact ((Finset.sort_perm_toList S (· ≤ ·)).map _).sum_eq.symm
    rw [hlist_eq]
    exact hsum_list g hg_cont hg_nn L 0 zero_le_one (fun x hx => by
      have hm := hmem x (hL_mem x hx); exact ⟨by linarith, hm.2⟩) hL_pw
  have hstep : ∑ x ∈ S, ‖f x‖ ≤
      (1 / δ) * ∑ x ∈ S, (∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖) +
      ∑ x ∈ S, (∫ t in (x - δ / 2)..(x + δ / 2), ‖deriv f t‖) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hlen : (x + δ / 2) - (x - δ / 2) = δ := by ring
    have hc := hcell (x - δ / 2) (x + δ / 2) x (by linarith) (by linarith) (by linarith)
    rwa [hlen] at hc
  have hs1 := hsum_cells (fun t => ‖f t‖) hcont_f (fun _ => norm_nonneg _)
  have hs2 := hsum_cells (fun t => ‖deriv f t‖) hcont_df (fun _ => norm_nonneg _)
  have h1 : (1 / δ) * ∑ x ∈ S, (∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖) ≤
      (1 / δ) * ∫ t in (0 : ℝ)..1, ‖f t‖ :=
    mul_le_mul_of_nonneg_left hs1 (by positivity)
  linarith

/-- **Dyadic Farey Sobolev–Gallagher Bound for `Φ_{D, R}`**:
For `g₁ ≥ 2`, `D ⊆ [0, g₁)` nonempty, `Q ≥ 1`, and ANY truncation scale `1 ≤ L ≤ R`:
`∑_{Q < q ≤ 2Q} ∑_{1 ≤ h < q, (h,q)=1} ‖Φ_{D, R}(h / q)‖ ≤
  4 Q² (g₁^{γ_D - 1})^L + 2 π g₁ · g₁^L · (g₁^{γ_D - 1})^{L - 1}`. -/
theorem farey_sum_cantorFourier_le {g₁ : ℕ} (hg₁ : 2 ≤ g₁) {D : Finset ℕ}
    (hD : ∀ d ∈ D, d < g₁) (hDne : D.Nonempty)
    {Q L R : ℕ} (hQ : 1 ≤ Q) (hL1 : 1 ≤ L) (hLR : L ≤ R) :
    ∑ q ∈ Finset.Ioc Q (2 * Q),
      ∑ h ∈ (Finset.Ico 1 q).filter (fun h => Nat.Coprime h q),
        ‖cantorFourier g₁ D R ((h : ℝ) / (q : ℝ))‖ ≤
      4 * (Q : ℝ) ^ 2 * ((g₁ : ℝ) ^ (gammaD g₁ D) / (g₁ : ℝ)) ^ L +
        2 * Real.pi * (g₁ : ℝ) * (g₁ : ℝ) ^ L * ((g₁ : ℝ) ^ (gammaD g₁ D) / (g₁ : ℝ)) ^ (L - 1) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  set δ : ℝ := 1 / (4 * (Q : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by positivity
  have htrunc : ∑ q ∈ Finset.Ioc Q (2 * Q),
      ∑ h ∈ (Finset.Ico 1 q).filter (fun h => Nat.Coprime h q),
        ‖cantorFourier g₁ D R ((h : ℝ) / (q : ℝ))‖ ≤
      ∑ q ∈ Finset.Ioc Q (2 * Q),
        ∑ h ∈ (Finset.Ico 1 q).filter (fun h => Nat.Coprime h q),
          ‖cantorFourier g₁ D L ((h : ℝ) / (q : ℝ))‖ :=
    Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      cantorFourier_split_norm_le hD hDne hLR _
  let Pset := (Finset.Ioc Q (2 * Q)).sigma (fun q => (Finset.Ico 1 q).filter (fun h => Nat.Coprime h q))
  let frac : (Σ _ : ℕ, ℕ) → ℝ := fun p => (p.2 : ℝ) / (p.1 : ℝ)
  have hinj : Set.InjOn frac ↑Pset := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Pset, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter,
      Finset.mem_Ico] at hp₁ hp₂
    have hq1_pos : (0 : ℝ) < (p₁.1 : ℝ) := by exact_mod_cast (by omega : 0 < p₁.1)
    have hq2_pos : (0 : ℝ) < (p₂.1 : ℝ) := by exact_mod_cast (by omega : 0 < p₂.1)
    have hcrossR : (p₁.2 : ℝ) * (p₂.1 : ℝ) = (p₂.2 : ℝ) * (p₁.1 : ℝ) := by
      dsimp [frac] at heq
      rwa [div_eq_div_iff hq1_pos.ne' hq2_pos.ne'] at heq
    have hcross : p₁.2 * p₂.1 = p₂.2 * p₁.1 := by exact_mod_cast hcrossR
    have hq1_dvd : p₁.1 ∣ p₂.1 := hp₁.2.2.symm.dvd_of_dvd_mul_left ⟨p₂.2, by linarith⟩
    have hq2_dvd : p₂.1 ∣ p₁.1 := hp₂.2.2.symm.dvd_of_dvd_mul_left ⟨p₁.2, by linarith⟩
    have hqeq : p₁.1 = p₂.1 := Nat.dvd_antisymm hq1_dvd hq2_dvd
    have hheq : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p₁.1) (by rw [← hqeq] at hcross; exact hcross)
    exact Sigma.ext hqeq (heq_of_eq hheq)
  set S : Finset ℝ := Pset.image frac
  have hmem : ∀ x ∈ S, δ / 2 ≤ x ∧ x ≤ 1 - δ / 2 := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    simp only [Pset, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Ico] at hp
    have hq_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (by omega : 0 < p.1)
    have hq_le : (p.1 : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hp.1.2
    have h1Q : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hlo : 1 / (2 * (Q : ℝ)) ≤ (p.2 : ℝ) / (p.1 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hq_pos]
      have hp2 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp.2.1.1
      nlinarith
    have hhi : (p.2 : ℝ) / (p.1 : ℝ) ≤ 1 - 1 / (2 * (Q : ℝ)) := by
      have hp2 : (p.2 : ℝ) ≤ (p.1 : ℝ) - 1 := by
        have : p.2 + 1 ≤ p.1 := hp.2.1.2
        have : (p.2 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast this
        linarith
      have h1 : (p.2 : ℝ) / (p.1 : ℝ) ≤ 1 - 1 / (p.1 : ℝ) := by
        rw [le_sub_iff_add_le, ← add_div, div_le_one hq_pos]; linarith
      have h2 : 1 / (2 * (Q : ℝ)) ≤ 1 / (p.1 : ℝ) :=
        one_div_le_one_div_of_le hq_pos hq_le
      linarith
    have hδ_le : δ / 2 ≤ 1 / (2 * (Q : ℝ)) := by
      dsimp [δ]; rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
      nlinarith
    exact ⟨hδ_le.trans hlo, hhi.trans (by linarith)⟩
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y| := by
    intro x hx y hy hne
    rw [Finset.mem_image] at hx hy
    obtain ⟨p₁, hp₁, rfl⟩ := hx
    obtain ⟨p₂, hp₂, rfl⟩ := hy
    simp only [Pset, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Ico] at hp₁ hp₂
    have hq1_pos : (0 : ℝ) < (p₁.1 : ℝ) := by exact_mod_cast (by omega : 0 < p₁.1)
    have hq2_pos : (0 : ℝ) < (p₂.1 : ℝ) := by exact_mod_cast (by omega : 0 < p₂.1)
    have hdiff_ne : (p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ) ≠ 0 := by
      intro h0
      apply hne
      dsimp [frac]
      rw [div_eq_div_iff hq1_pos.ne' hq2_pos.ne']
      have : (p₁.2 : ℝ) * (p₂.1 : ℝ) - (p₂.2 : ℝ) * (p₁.1 : ℝ) = 0 := by exact_mod_cast h0
      linarith
    have hge1 : (1 : ℝ) ≤ |(p₁.2 : ℝ) * (p₂.1 : ℝ) - (p₂.2 : ℝ) * (p₁.1 : ℝ)| := by
      have : (1 : ℤ) ≤ |(p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ)| := Int.one_le_abs hdiff_ne
      exact_mod_cast this
    have hrew : frac p₁ - frac p₂ = ((p₁.2 : ℝ) * (p₂.1 : ℝ) - (p₂.2 : ℝ) * (p₁.1 : ℝ)) / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) := by
      dsimp [frac]; field_simp [hq1_pos.ne', hq2_pos.ne']
    rw [hrew, abs_div, abs_of_pos (mul_pos hq1_pos hq2_pos)]
    have hprod_le : (p₁.1 : ℝ) * (p₂.1 : ℝ) ≤ 4 * (Q : ℝ) ^ 2 := by
      have h1 : (p₁.1 : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hp₁.1.2
      have h2 : (p₂.1 : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hp₂.1.2
      nlinarith
    calc δ = 1 / (4 * (Q : ℝ) ^ 2) := rfl
      _ ≤ 1 / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) := one_div_le_one_div_of_le (mul_pos hq1_pos hq2_pos) hprod_le
      _ ≤ |(p₁.2 : ℝ) * (p₂.1 : ℝ) - (p₂.2 : ℝ) * (p₁.1 : ℝ)| / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) :=
          div_le_div_of_nonneg_right hge1 (mul_pos hq1_pos hq2_pos).le
  have hsmooth : ContDiff ℝ 1 (cantorFourier g₁ D L) := by
    unfold cantorFourier eAdd
    refine contDiff_const.mul (ContDiff.sum fun n _ => ?_)
    have hlin : ContDiff ℝ 1 (fun x : ℝ => (2 * Real.pi * Complex.I : ℂ) * ((x * (n : ℝ) : ℝ) : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const))
    exact Complex.contDiff_exp.comp hlin
  have hsg := sobolev_gallagher_well_spaced hsmooth hδ_pos S hmem hsep
  have hL1_int := cantorFourier_L1_le (by omega : 0 < g₁) hD (psiD_row_le_rpow_gammaD hg₁ hDne) L
  have hL1' := cantorFourier_deriv_L1_le hg₁ hD hDne (psiD_row_le_rpow_gammaD hg₁ hDne) hL1
  have hsum_eq : ∑ q ∈ Finset.Ioc Q (2 * Q),
      ∑ h ∈ (Finset.Ico 1 q).filter (fun h => Nat.Coprime h q),
        ‖cantorFourier g₁ D L ((h : ℝ) / (q : ℝ))‖ = ∑ x ∈ S, ‖cantorFourier g₁ D L x‖ := by
    rw [Finset.sum_sigma']
    exact (Finset.sum_image (f := fun x => ‖cantorFourier g₁ D L x‖) hinj).symm
  have hinv_δ : 1 / δ = 4 * (Q : ℝ) ^ 2 := by dsimp [δ]; field_simp [hQpos.ne']
  rw [hinv_δ] at hsg
  calc ∑ q ∈ Finset.Ioc Q (2 * Q),
        ∑ h ∈ (Finset.Ico 1 q).filter (fun h => Nat.Coprime h q),
          ‖cantorFourier g₁ D R ((h : ℝ) / (q : ℝ))‖
      ≤ ∑ x ∈ S, ‖cantorFourier g₁ D L x‖ := htrunc.trans_eq hsum_eq
    _ ≤ 4 * (Q : ℝ) ^ 2 * (∫ θ in (0 : ℝ)..1, ‖cantorFourier g₁ D L θ‖) +
          (∫ θ in (0 : ℝ)..1, ‖deriv (cantorFourier g₁ D L) θ‖) := hsg
    _ ≤ 4 * (Q : ℝ) ^ 2 * ((g₁ : ℝ) ^ (gammaD g₁ D) / (g₁ : ℝ)) ^ L +
          2 * Real.pi * (g₁ : ℝ) * (g₁ : ℝ) ^ L * ((g₁ : ℝ) ^ (gammaD g₁ D) / (g₁ : ℝ)) ^ (L - 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hL1_int (by positivity)) hL1'

/-! ## Section 6: Absorption Helpers & Final Assembly of `lem:cantor_l1_level` (`D14` §6) -/

/-- Elementary polynomial-vs-exponential absorption: for any `α > 0` and `M : ℕ`,
there exists `C > 0` such that `x ^ M * exp (-α * x) ≤ C` for all `x ≥ 0`. -/
lemma pow_mul_exp_neg_le {α : ℝ} (hα : 0 < α) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → x ^ M * Real.exp (-α * x) ≤ C := by
  refine ⟨(Nat.factorial M : ℝ) / α ^ M, by positivity, fun x hx => ?_⟩
  have h1 : (α * x) ^ M / (Nat.factorial M : ℝ) ≤ Real.exp (α * x) :=
    Real.pow_div_factorial_le_exp (α * x) (by positivity) M
  have hfact : (0 : ℝ) < (Nat.factorial M : ℝ) := by exact_mod_cast Nat.factorial_pos M
  have h2 : (α * x) ^ M ≤ (Nat.factorial M : ℝ) * Real.exp (α * x) := by
    rw [div_le_iff₀ hfact] at h1; linarith
  rw [mul_pow] at h2
  have h3 : x ^ M ≤ ((Nat.factorial M : ℝ) / α ^ M) * Real.exp (α * x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hα M)]; linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-α * x)).le
  have hcancel : Real.exp (α * x) * Real.exp (-α * x) = 1 := by
    rw [← Real.exp_add]; simp
  rwa [mul_assoc, hcancel, mul_one] at h4

/-- Upper bound on the number of `g₁`-smooth integers `d₀ ≤ g₁ ^ R`:
every prime factor `p ∣ g₁` satisfies `p ≤ g₁` and `v_p(d₀) ≤ R * g₁`, so there are at most
`(R * g₁ + 1) ^ (g₁ + 1)` such integers. -/
lemma card_smooth_le {g₁ : ℕ} (hg₁ : 2 ≤ g₁) (R : ℕ) :
    ((Finset.Icc 1 (g₁ ^ R)).filter (fun d₀ => smoothPart g₁ d₀ = d₀)).card ≤ (R * g₁ + 1) ^ (g₁ + 1) := by
  let S := (Finset.Icc 1 (g₁ ^ R)).filter (fun d₀ => smoothPart g₁ d₀ = d₀)
  let T : Finset (Fin (g₁ + 1) → Fin (R * g₁ + 1)) := Finset.univ
  have hpow2 : g₁ ^ R < 2 ^ (R * g₁ + 1) := by
    have hg2 : g₁ ≤ 2 ^ g₁ := Nat.lt_two_pow_self.le
    calc g₁ ^ R ≤ (2 ^ g₁) ^ R := Nat.pow_le_pow_left hg2 R
      _ = 2 ^ (R * g₁) := by rw [← pow_mul, mul_comm]
      _ < 2 ^ (R * g₁ + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  let φ : ℕ → (Fin (g₁ + 1) → Fin (R * g₁ + 1)) := fun d₀ p =>
    ⟨min (d₀.factorization p.val) (R * g₁), by omega⟩
  have hlt_exp : ∀ d₀ ∈ S, ∀ p : Fin (g₁ + 1), d₀.factorization p.val ≤ R * g₁ := by
    intro d₀ hd₀ p
    have hd₀1 : 1 ≤ d₀ := (Finset.mem_Icc.1 (Finset.mem_filter.1 hd₀).1).1
    by_cases hp : p.val ∈ d₀.primeFactors
    · have hprime := Nat.prime_of_mem_primeFactors hp
      have h2p : 2 ≤ p.val := hprime.two_le
      have h1 : 2 ^ (d₀.factorization p.val) ≤ d₀ := by
        calc 2 ^ (d₀.factorization p.val)
            ≤ p.val ^ (d₀.factorization p.val) := Nat.pow_le_pow_left h2p _
          _ ≤ d₀ := Nat.le_of_dvd hd₀1 (Nat.ordProj_dvd d₀ p.val)
      have h2 : 2 ^ (d₀.factorization p.val) < 2 ^ (R * g₁ + 1) :=
        lt_of_le_of_lt (h1.trans (Finset.mem_Icc.1 (Finset.mem_filter.1 hd₀).1).2) hpow2
      have h3 : d₀.factorization p.val < R * g₁ + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2
      omega
    · have h0 : d₀.factorization p.val = 0 := by
        by_contra hne
        exact hp (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff]),
          Nat.dvd_of_factorization_pos hne, by omega⟩)
      omega
  have hinj : Set.InjOn φ ↑S := by
    intro a ha b hb heq
    have ha1 : 1 ≤ a := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).1
    have hb1 : 1 ≤ b := (Finset.mem_Icc.1 (Finset.mem_filter.1 hb).1).1
    have ha_pos : a ≠ 0 := by omega
    have hb_pos : b ≠ 0 := by omega
    have ha_sm : smoothPart g₁ a = a := (Finset.mem_filter.1 ha).2
    have hb_sm : smoothPart g₁ b = b := (Finset.mem_filter.1 hb).2
    have hfac_eq : a.factorization = b.factorization := by
      ext p
      by_cases hpg : p < g₁ + 1
      · have hval := congrArg (fun f : Fin (g₁ + 1) → Fin (R * g₁ + 1) => (f ⟨p, hpg⟩).val) heq
        dsimp [φ] at hval
        rw [min_eq_left (hlt_exp a ha ⟨p, hpg⟩), min_eq_left (hlt_exp b hb ⟨p, hpg⟩)] at hval
        exact hval
      · have hzero : ∀ x : ℕ, x ≠ 0 → smoothPart g₁ x = x → x.factorization p = 0 := by
          intro x hx hsm
          by_contra hne
          have hmem : p ∈ x.primeFactors := by rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
          have hpdvd : p ∣ g₁ := by
            have h1 : p ∣ smoothPart g₁ x := hsm.symm ▸ Nat.dvd_of_mem_primeFactors hmem
            have h2 := dvd_trans h1 (smoothPart_dvd_gpow_smoothExp g₁ x)
            exact (Nat.prime_of_mem_primeFactors hmem).dvd_of_dvd_pow h2
          have hle : p ≤ g₁ := Nat.le_of_dvd (by omega) hpdvd
          omega
        rw [hzero a ha_pos ha_sm, hzero b hb_pos hb_sm]
    rw [← Nat.prod_factorization_pow_eq_self ha_pos, ← Nat.prod_factorization_pow_eq_self hb_pos, hfac_eq]
  calc S.card = (S.image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ T.card := Finset.card_le_card (Finset.subset_univ _)
    _ = (R * g₁ + 1) ^ (g₁ + 1) := by
        simp [T, Fintype.card_pi, Fintype.card_fin]

lemma smoothPart_idem (g₁ : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    smoothPart g₁ (smoothPart g₁ d) = smoothPart g₁ d := by
  set d₀ := smoothPart g₁ d
  have hd₀_pos : 1 ≤ d₀ := smoothPart_pos g₁ hd
  have hcop1 : coprimePart g₁ d₀ = 1 := by
    unfold coprimePart
    refine Finset.prod_eq_one fun p hp => ?_
    exfalso
    rw [Finset.mem_filter] at hp
    have hprime := Nat.prime_of_mem_primeFactors hp.1
    have hpdvd : p ∣ g₁ ^ (smoothExp g₁ d) :=
      dvd_trans (Nat.dvd_of_mem_primeFactors hp.1) (smoothPart_dvd_gpow_smoothExp g₁ d)
    exact hp.2 (hprime.dvd_of_dvd_pow hpdvd)
  have hmul := smoothPart_mul_coprimePart g₁ hd₀_pos
  rwa [hcop1, mul_one] at hmul

lemma not_dvd_smoothPart_self_of_dvd {g₁ d q : ℕ} (hd : 1 ≤ d) (hqd : q ∣ d)
    (hnot : ¬ q ∣ smoothPart g₁ d) : ¬ q ∣ smoothPart g₁ q := by
  intro hq
  apply hnot
  refine dvd_trans hq ?_
  have hq_pos : 1 ≤ q := Nat.pos_of_dvd_of_pos hqd hd
  have hsq_pos : 1 ≤ smoothPart g₁ q := smoothPart_pos g₁ hq_pos
  have hsd_pos : 1 ≤ smoothPart g₁ d := smoothPart_pos g₁ hd
  rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
  intro p
  have hfac : ∀ x : ℕ, 1 ≤ x → (smoothPart g₁ x).factorization p =
      if p ∣ g₁ then x.factorization p else 0 := by
    intro x hx
    have hmul := smoothPart_mul_coprimePart g₁ hx
    have hcop : Nat.Coprime (smoothPart g₁ x) (coprimePart g₁ x) := by
      have h1 : smoothPart g₁ x ∣ g₁ ^ (smoothExp g₁ x) := smoothPart_dvd_gpow_smoothExp g₁ x
      have h2 : Nat.Coprime (coprimePart g₁ x) (g₁ ^ (smoothExp g₁ x)) :=
        (coprimePart_coprime g₁ hx).pow_right _
      exact (h2.coprime_dvd_right h1).symm
    have hsum : (smoothPart g₁ x).factorization p + (coprimePart g₁ x).factorization p = x.factorization p := by
      have := Nat.factorization_mul (Nat.pos_iff_ne_zero.1 (smoothPart_pos g₁ hx))
        (Nat.pos_iff_ne_zero.1 (coprimePart_pos g₁ hx))
      rw [hmul] at this
      exact (congrArg (fun f : ℕ →₀ ℕ => f p) this).symm
    split_ifs with hp
    · have h0 : (coprimePart g₁ x).factorization p = 0 := by
        by_contra hne
        have hmem : p ∈ (coprimePart g₁ x).primeFactors := by
          rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
        have hprime := Nat.prime_of_mem_primeFactors hmem
        have hcop_g := coprimePart_coprime g₁ hx
        have hdvd_cop := Nat.dvd_of_mem_primeFactors hmem
        have h1 : p ∣ Nat.gcd (coprimePart g₁ x) g₁ := Nat.dvd_gcd hdvd_cop hp
        rw [hcop_g.gcd_eq_one] at h1
        exact hprime.not_dvd_one h1
      omega
    · by_contra hne
      have hmem : p ∈ (smoothPart g₁ x).primeFactors := by
        rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
      have hprime := Nat.prime_of_mem_primeFactors hmem
      have hpdvd : p ∣ g₁ ^ (smoothExp g₁ x) :=
        dvd_trans (Nat.dvd_of_mem_primeFactors hmem) (smoothPart_dvd_gpow_smoothExp g₁ x)
      exact hp (hprime.dvd_of_dvd_pow hpdvd)
  rw [hfac q hq_pos, hfac d hd]
  split_ifs
  · exact (Nat.factorization_le_iff_dvd (by omega) (by omega)).2 hqd p
  · exact le_rfl

/-- Helper 1 (Smooth large-exponent tail `S₁`): bounds the `R < smoothExp g₁ d` contribution. -/
private lemma cantor_l1_smooth_tail_le {g₁ k X R : ℕ} (hg₁ : 5 ≤ g₁) (hk : 1 ≤ k) (hR1 : 1 ≤ R)
    (_hX_pos : 1 ≤ X) (hX_le_gR : X ≤ g₁ ^ R) {D : Finset ℕ}
    {δ Cδ α₁ c K₁ : ℝ} (hδ_pos : 0 < δ) (hCδ_pos : 0 < Cδ)
    (hα₁_eq : α₁ = Real.log ((8 : ℝ) / 5) / 4)
    (hδ_le_log : δ ≤ Real.log ((8 : ℝ) / 5) / (2 * Real.log (g₁ : ℝ)))
    (hc_le : c ≤ α₁) (hK₁_pos : 0 < K₁)
    (hK₁ : ∀ x : ℝ, 0 ≤ x → x ^ (g₁ + 1 + k) * Real.exp (-α₁ * x) ≤ K₁)
    (htau_rpow : ∀ q : ℕ, 1 ≤ q → (tauK k q : ℝ) ≤ Cδ * (q : ℝ) ^ δ)
    (hharm_X : ∑ v ∈ Finset.Icc 1 X, (tauK k v : ℝ) / (v : ℝ) ≤
      (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k) :
    ∑ d ∈ Finset.Icc 1 X, (tauK k d : ℝ) *
        (if R < smoothExp g₁ d then ((5 : ℝ) / 8) ^ R * ((D.card : ℝ) ^ R) / (coprimePart g₁ d : ℝ) else 0) ≤
      (Cδ * (((g₁ : ℝ) + 1) ^ (g₁ + 1)) * ((1 + Real.log (g₁ : ℝ)) ^ k) * K₁) *
        ((D.card : ℝ) ^ R) * Real.exp (-c * Real.sqrt (R : ℝ)) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  have hRge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hg1_pos : (0 : ℝ) < (g₁ : ℝ) := by positivity
  have hlog_g : 0 < Real.log (g₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < g₁))
  have hlog85 : 0 < Real.log ((8 : ℝ) / 5) := Real.log_pos (by norm_num)
  have hα₁_pos : 0 < α₁ := by rw [hα₁_eq]; positivity
  have hsqrt_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hRpos
  have hsqrt_le_R : Real.sqrt (R : ℝ) ≤ (R : ℝ) := by
    have hsq : (Real.sqrt (R : ℝ)) ^ 2 ≤ (R : ℝ) ^ 2 := by
      rw [Real.sq_sqrt hRpos.le]; nlinarith
    nlinarith [hsqrt_pos, hRpos]
  let SmoothSet := (Finset.Icc 1 (g₁ ^ R)).filter (fun d₀ => smoothPart g₁ d₀ = d₀)
  let ψ : ℕ → ℕ × ℕ := fun d => (smoothPart g₁ d, coprimePart g₁ d)
  have hψ_mem : ∀ d ∈ Finset.Icc 1 X, ψ d ∈ SmoothSet ×ˢ Finset.Icc 1 X := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
    have hdX : d ≤ X := (Finset.mem_Icc.1 hd).2
    have hmul := smoothPart_mul_coprimePart g₁ hd1
    have hd0_pos : 1 ≤ smoothPart g₁ d := smoothPart_pos g₁ hd1
    have hd1_pos : 1 ≤ coprimePart g₁ d := coprimePart_pos g₁ hd1
    have hd0_le : smoothPart g₁ d ≤ d := by
      calc smoothPart g₁ d = smoothPart g₁ d * 1 := (mul_one _).symm
        _ ≤ smoothPart g₁ d * coprimePart g₁ d := Nat.mul_le_mul_left _ hd1_pos
        _ = d := hmul
    have hd1_le : coprimePart g₁ d ≤ d := by
      calc coprimePart g₁ d = 1 * coprimePart g₁ d := (one_mul _).symm
        _ ≤ smoothPart g₁ d * coprimePart g₁ d := Nat.mul_le_mul_right _ hd0_pos
        _ = d := hmul
    simp only [SmoothSet, ψ, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨hd0_pos, hd0_le.trans (hdX.trans hX_le_gR)⟩, smoothPart_idem g₁ hd1⟩,
      ⟨hd1_pos, hd1_le.trans hdX⟩⟩
  have hψ_inj : Set.InjOn ψ ↑(Finset.Icc 1 X) := by
    intro a ha b hb heq
    have h1 : smoothPart g₁ a = smoothPart g₁ b := congrArg Prod.fst heq
    have h2 : coprimePart g₁ a = coprimePart g₁ b := congrArg Prod.snd heq
    rw [← smoothPart_mul_coprimePart g₁ (Finset.mem_Icc.1 ha).1,
        ← smoothPart_mul_coprimePart g₁ (Finset.mem_Icc.1 hb).1, h1, h2]
  have hstep1 : ∑ d ∈ Finset.Icc 1 X, (tauK k d : ℝ) *
      (if R < smoothExp g₁ d then ((5 : ℝ) / 8) ^ R * ((D.card : ℝ) ^ R) / (coprimePart g₁ d : ℝ) else 0) ≤
      ((5 : ℝ) / 8) ^ R * ((D.card : ℝ) ^ R) *
        ((∑ d₀ ∈ SmoothSet, (tauK k d₀ : ℝ)) * (∑ d₁ ∈ Finset.Icc 1 X, (tauK k d₁ : ℝ) / (d₁ : ℝ))) := by
    have hle_drop : ∑ d ∈ Finset.Icc 1 X, (tauK k d : ℝ) *
        (if R < smoothExp g₁ d then ((5 : ℝ) / 8) ^ R * ((D.card : ℝ) ^ R) / (coprimePart g₁ d : ℝ) else 0) ≤
        ((5 : ℝ) / 8) ^ R * ((D.card : ℝ) ^ R) *
          ∑ d ∈ Finset.Icc 1 X, (tauK k (ψ d).1 : ℝ) * ((tauK k (ψ d).2 : ℝ) / ((ψ d).2 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
      split_ifs
      · have htm : (tauK k d : ℝ) ≤ (tauK k (smoothPart g₁ d) : ℝ) * (tauK k (coprimePart g₁ d) : ℝ) := by
          have h := tauK_mul_le hk (smoothPart_pos g₁ hd1) (coprimePart_pos g₁ hd1)
          rw [smoothPart_mul_coprimePart g₁ hd1] at h
          exact_mod_cast h
        have hfac : (tauK k d : ℝ) * (((5 : ℝ) / 8) ^ R * ((D.card : ℝ) ^ R) / (coprimePart g₁ d : ℝ)) =
            ((5 : ℝ) / 8) ^ R * ((D.card : ℝ) ^ R) * ((tauK k d : ℝ) / (coprimePart g₁ d : ℝ)) := by ring
        rw [hfac]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        dsimp [ψ]
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right htm (Nat.cast_nonneg _)
      · rw [mul_zero]; positivity
    refine hle_drop.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Finset.sum_image (f := fun p : ℕ × ℕ => (tauK k p.1 : ℝ) * ((tauK k p.2 : ℝ) / (p.2 : ℝ))) hψ_inj]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hψ_mem)
      (fun _ _ _ => by positivity)).trans_eq ?_
    rw [Finset.sum_product]; dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₀ _ => (Finset.mul_sum _ _ _).symm
  have hsmooth_sum : ∑ d₀ ∈ SmoothSet, (tauK k d₀ : ℝ) ≤
      (((R * g₁ + 1) ^ (g₁ + 1) : ℕ) : ℝ) * (Cδ * ((g₁ : ℝ) ^ R) ^ δ) := by
    have hpt : ∀ d₀ ∈ SmoothSet, (tauK k d₀ : ℝ) ≤ Cδ * ((g₁ : ℝ) ^ R) ^ δ := fun d₀ hd₀ => by
      have hd0_1 : 1 ≤ d₀ := (Finset.mem_Icc.1 (Finset.mem_filter.1 hd₀).1).1
      have hd0_le : (d₀ : ℝ) ≤ (g₁ : ℝ) ^ R := by
        exact_mod_cast (Finset.mem_Icc.1 (Finset.mem_filter.1 hd₀).1).2
      exact (htau_rpow d₀ hd0_1).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hd0_le hδ_pos.le) hCδ_pos.le)
    calc ∑ d₀ ∈ SmoothSet, (tauK k d₀ : ℝ)
        ≤ ∑ _d₀ ∈ SmoothSet, (Cδ * ((g₁ : ℝ) ^ R) ^ δ) := Finset.sum_le_sum hpt
      _ = (SmoothSet.card : ℝ) * (Cδ * ((g₁ : ℝ) ^ R) ^ δ) := by simp [Finset.sum_const]
      _ ≤ (((R * g₁ + 1) ^ (g₁ + 1) : ℕ) : ℝ) * (Cδ * ((g₁ : ℝ) ^ R) ^ δ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_smooth_le (by omega) R) (by positivity)
  have hexp_decay : ((5 : ℝ) / 8) ^ R * ((g₁ : ℝ) ^ R) ^ δ ≤ Real.exp (-2 * α₁ * (R : ℝ)) := by
    have h1 : ((g₁ : ℝ) ^ R) ^ δ = Real.exp (δ * Real.log (g₁ : ℝ) * (R : ℝ)) := by
      rw [← Real.rpow_natCast (g₁ : ℝ) R, ← Real.rpow_mul hg1_pos.le,
        Real.rpow_def_of_pos hg1_pos]; congr 1; ring
    have h2 : ((5 : ℝ) / 8) ^ R = Real.exp (-Real.log ((8 : ℝ) / 5) * (R : ℝ)) := by
      have h58 : (5 : ℝ) / 8 = ((8 : ℝ) / 5)⁻¹ := by norm_num
      rw [h58, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < (8 : ℝ) / 5),
        ← Real.exp_neg]; congr 1; ring
    rw [h1, h2, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : δ * Real.log (g₁ : ℝ) ≤ Real.log ((8 : ℝ) / 5) / 2 := by
      have h := mul_le_mul_of_nonneg_right hδ_le_log hlog_g.le
      have heq : Real.log ((8 : ℝ) / 5) / (2 * Real.log (g₁ : ℝ)) * Real.log (g₁ : ℝ) =
          Real.log ((8 : ℝ) / 5) / 2 := by field_simp [hlog_g.ne']
      linarith
    have h4 : δ * Real.log (g₁ : ℝ) * (R : ℝ) ≤ (Real.log ((8 : ℝ) / 5) / 2) * (R : ℝ) :=
      mul_le_mul_of_nonneg_right h3 hRpos.le
    rw [hα₁_eq]; linarith
  have hpoly1 : (((R * g₁ + 1) ^ (g₁ + 1) : ℕ) : ℝ) ≤ ((g₁ : ℝ) + 1) ^ (g₁ + 1) * (R : ℝ) ^ (g₁ + 1) := by
    rw [Nat.cast_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    push_cast; nlinarith
  have hpoly2 : (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k ≤ (1 + Real.log (g₁ : ℝ)) ^ k * (R : ℝ) ^ k := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    nlinarith
  have habsorb : (R : ℝ) ^ (g₁ + 1 + k) * Real.exp (-2 * α₁ * (R : ℝ)) ≤
      K₁ * Real.exp (-c * Real.sqrt (R : ℝ)) := by
    have hsplit_e : Real.exp (-2 * α₁ * (R : ℝ)) =
        Real.exp (-α₁ * (R : ℝ)) * Real.exp (-α₁ * (R : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have htail_e : Real.exp (-α₁ * (R : ℝ)) ≤ Real.exp (-c * Real.sqrt (R : ℝ)) := by
      refine Real.exp_le_exp.2 ?_
      nlinarith [hsqrt_le_R, hsqrt_pos, hα₁_pos, hc_le]
    rw [hsplit_e, ← mul_assoc]
    exact mul_le_mul (hK₁ (R : ℝ) hRpos.le) htail_e (Real.exp_pos _).le hK₁_pos.le
  calc ∑ d ∈ Finset.Icc 1 X, (tauK k d : ℝ) *
        (if R < smoothExp g₁ d then ((5 : ℝ) / 8) ^ R * ((D.card : ℝ) ^ R) / (coprimePart g₁ d : ℝ) else 0)
      ≤ ((5 : ℝ) / 8) ^ R * ((D.card : ℝ) ^ R) *
          ((∑ d₀ ∈ SmoothSet, (tauK k d₀ : ℝ)) * (∑ d₁ ∈ Finset.Icc 1 X, (tauK k d₁ : ℝ) / (d₁ : ℝ))) := hstep1
    _ ≤ ((5 : ℝ) / 8) ^ R * ((D.card : ℝ) ^ R) *
          ((((R * g₁ + 1) ^ (g₁ + 1) : ℕ) : ℝ) * (Cδ * ((g₁ : ℝ) ^ R) ^ δ) *
            (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hsmooth_sum hharm_X
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
    _ = Cδ * ((D.card : ℝ) ^ R) * (((R * g₁ + 1) ^ (g₁ + 1) : ℕ) : ℝ) *
          (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k * (((5 : ℝ) / 8) ^ R * ((g₁ : ℝ) ^ R) ^ δ) := by ring
    _ ≤ Cδ * ((D.card : ℝ) ^ R) * (((g₁ : ℝ) + 1) ^ (g₁ + 1) * (R : ℝ) ^ (g₁ + 1)) *
          ((1 + Real.log (g₁ : ℝ)) ^ k * (R : ℝ) ^ k) * Real.exp (-2 * α₁ * (R : ℝ)) := by
        gcongr
    _ = Cδ * (((g₁ : ℝ) + 1) ^ (g₁ + 1)) * ((1 + Real.log (g₁ : ℝ)) ^ k) * ((D.card : ℝ) ^ R) *
          ((R : ℝ) ^ (g₁ + 1 + k) * Real.exp (-2 * α₁ * (R : ℝ))) := by
        rw [pow_add]; ring
    _ ≤ Cδ * (((g₁ : ℝ) + 1) ^ (g₁ + 1)) * ((1 + Real.log (g₁ : ℝ)) ^ k) * ((D.card : ℝ) ^ R) *
          (K₁ * Real.exp (-c * Real.sqrt (R : ℝ))) := by
        refine mul_le_mul_of_nonneg_left habsorb (by positivity)
    _ = (Cδ * (((g₁ : ℝ) + 1) ^ (g₁ + 1)) * ((1 + Real.log (g₁ : ℝ)) ^ k) * K₁) *
          ((D.card : ℝ) ^ R) * Real.exp (-c * Real.sqrt (R : ℝ)) := by ring

/-- Helper 2 (Divisor-sum swap `d = q * v`): extracts the harmonic factor `(1 + R log g₁)^k`. -/
private lemma cantor_l1_fourier_swap_le {g₁ k X R : ℕ} (hk : 1 ≤ k) (F : ℕ → ℝ)
    (hF_nn : ∀ q, 0 ≤ F q)
    (hharm_X : ∑ v ∈ Finset.Icc 1 X, (tauK k v : ℝ) / (v : ℝ) ≤
      (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k) :
    ∑ d ∈ Finset.Icc 1 X, ((tauK k d : ℝ) / (d : ℝ)) *
        ∑ q ∈ d.divisors.filter (fun q => ¬ q ∣ smoothPart g₁ d), F q ≤
      (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k *
        ∑ q ∈ (Finset.Icc 2 X).filter (fun q => ¬ q ∣ smoothPart g₁ q),
          ((tauK k q : ℝ) / (q : ℝ)) * F q := by
  let Ssig := (Finset.Icc 1 X).sigma (fun d => d.divisors.filter (fun q => ¬ q ∣ smoothPart g₁ d))
  let Qset := (Finset.Icc 2 X).filter (fun q => ¬ q ∣ smoothPart g₁ q)
  let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
  have hφ_mem : ∀ p ∈ Ssig, φ p ∈ Qset ×ˢ Finset.Icc 1 X := by
    intro p hp
    simp only [Ssig, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hp
    simp only [Qset, φ, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
    have hq_pos : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hp.2.1.1 hp.1.1
    have hq_ne1 : p.2 ≠ 1 := by
      intro h1; rw [h1] at hp; exact hp.2.2 (one_dvd _)
    have hq_le : p.2 ≤ X := (Nat.le_of_dvd hp.1.1 hp.2.1.1).trans hp.1.2
    have hv_pos : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd hp.1.1 hp.2.1.1) hq_pos
    have hv_le : p.1 / p.2 ≤ X := (Nat.div_le_self p.1 p.2).trans hp.1.2
    exact ⟨⟨⟨by omega, hq_le⟩, not_dvd_smoothPart_self_of_dvd hp.1.1 hp.2.1.1 hp.2.2⟩,
      ⟨hv_pos, hv_le⟩⟩
  have hφ_inj : Set.InjOn φ ↑Ssig := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Ssig, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp₁ hp₂
    have h1 : p₁.2 = p₂.2 := congrArg Prod.fst heq
    have h2 : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Prod.snd heq
    have hd : p₁.1 = p₂.1 := by
      calc p₁.1 = p₁.2 * (p₁.1 / p₁.2) := (Nat.mul_div_cancel' hp₁.2.1.1).symm
        _ = p₂.2 * (p₂.1 / p₂.2) := by rw [h2, h1]
        _ = p₂.1 := Nat.mul_div_cancel' hp₂.2.1.1
    exact Sigma.ext hd (heq_of_eq h1)
  have h1 : ∑ d ∈ Finset.Icc 1 X, ((tauK k d : ℝ) / (d : ℝ)) *
        ∑ q ∈ d.divisors.filter (fun q => ¬ q ∣ smoothPart g₁ d), F q =
      ∑ p ∈ Ssig, ((tauK k p.1 : ℝ) / (p.1 : ℝ)) * F p.2 := by
    have hmul : ∀ d ∈ Finset.Icc 1 X, ((tauK k d : ℝ) / (d : ℝ)) *
        ∑ q ∈ d.divisors.filter (fun q => ¬ q ∣ smoothPart g₁ d), F q =
        ∑ q ∈ d.divisors.filter (fun q => ¬ q ∣ smoothPart g₁ d), ((tauK k d : ℝ) / (d : ℝ)) * F q :=
      fun _ _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl hmul]
    exact Finset.sum_sigma' _ _ _
  rw [h1]
  have h2 : ∑ p ∈ Ssig, ((tauK k p.1 : ℝ) / (p.1 : ℝ)) * F p.2 ≤
      ∑ p ∈ Ssig, (((tauK k (φ p).1 : ℝ) / ((φ p).1 : ℝ)) * F (φ p).1) *
        ((tauK k (φ p).2 : ℝ) / ((φ p).2 : ℝ)) := by
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [Ssig, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hp
    have hq_pos : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hp.2.1.1 hp.1.1
    have hv_pos : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd hp.1.1 hp.2.1.1) hq_pos
    have htm : (tauK k p.1 : ℝ) ≤ (tauK k p.2 : ℝ) * (tauK k (p.1 / p.2) : ℝ) := by
      have h := tauK_mul_le hk hq_pos hv_pos
      rw [Nat.mul_div_cancel' hp.2.1.1] at h
      exact_mod_cast h
    have hp1 : (p.1 : ℝ) = (p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hp.2.1.1).symm
    dsimp [φ]
    have hrhs : ((tauK k p.2 : ℝ) / (p.2 : ℝ) * F p.2) * ((tauK k (p.1 / p.2) : ℝ) / ((p.1 / p.2 : ℕ) : ℝ)) =
        (((tauK k p.2 : ℝ) * (tauK k (p.1 / p.2) : ℝ)) / (p.1 : ℝ)) * F p.2 := by
      rw [hp1]; ring
    rw [hrhs]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htm (Nat.cast_nonneg _)) (hF_nn _)
  refine h2.trans ?_
  rw [← Finset.sum_image (f := fun z : ℕ × ℕ => (((tauK k z.1 : ℝ) / (z.1 : ℝ)) * F z.1) *
      ((tauK k z.2 : ℝ) / (z.2 : ℝ))) hφ_inj]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hφ_mem)
    (fun _ _ _ => mul_nonneg (mul_nonneg (by positivity) (hF_nn _)) (by positivity))).trans ?_
  rw [Finset.sum_product]; dsimp only
  have hfact : ∑ q ∈ Qset, ∑ v ∈ Finset.Icc 1 X,
        (((tauK k q : ℝ) / (q : ℝ)) * F q) * ((tauK k v : ℝ) / (v : ℝ)) =
      (∑ q ∈ Qset, ((tauK k q : ℝ) / (q : ℝ)) * F q) *
        (∑ v ∈ Finset.Icc 1 X, (tauK k v : ℝ) / (v : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
  rw [hfact, mul_comm]
  exact mul_le_mul_of_nonneg_right hharm_X
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (hF_nn _))

/-- Helper 3 (Small-modulus Fourier sum `2 ≤ q ≤ Q₀ = g₁^M`). -/
private lemma cantor_l1_small_mod_sum_le {g₁ b₀ k X R : ℕ} (hg₁ : 5 ≤ g₁) (hb₀ : b₀ < g₁)
    (hR1 : 1 ≤ R)
    {δ Cδ η c K₂ : ℝ} (hδ_pos : 0 < δ) (hδ_le_half : δ ≤ 1 / 2) (hCδ_pos : 0 < Cδ)
    (hη_pos : 0 < η) (hη_sqrt : 1 ≤ η * Real.sqrt (R : ℝ))
    (hK₂_pos : 0 < K₂)
    (htau_rpow : ∀ q : ℕ, 1 ≤ q → (tauK k q : ℝ) ≤ Cδ * (q : ℝ) ^ δ) :
    let D := (Finset.range g₁).erase b₀
    let c₀ : ℝ := 1 / ((D.card : ℝ) * (g₁ : ℝ) ^ 2)
    let β₁ : ℝ := c₀ / (4 * η)
    let M : ℕ := Nat.floor (η * Real.sqrt (R : ℝ))
    let Q₀ : ℕ := g₁ ^ M
    let Qset := (Finset.Icc 2 X).filter (fun q => ¬ q ∣ smoothPart g₁ q)
    let F : ℕ → ℝ := fun q =>
      ∑ h ∈ (Finset.Ico 1 q).filter (fun h => Nat.Coprime h q),
        ‖cantorFourier g₁ D R ((h : ℝ) / (q : ℝ))‖
    (3 / 2) * Real.log (g₁ : ℝ) * η ≤ β₁ →
    c ≤ β₁ / 2 →
    (∀ x : ℝ, 0 ≤ x → x ^ (2 * k) * Real.exp (-(β₁ / 2) * x) ≤ K₂) →
    (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k *
        ∑ q ∈ Qset.filter (· ≤ Q₀), ((tauK k q : ℝ) / (q : ℝ)) * F q ≤
      (((1 + Real.log (g₁ : ℝ)) ^ k) * Cδ * Real.exp c₀ * K₂) * Real.exp (-c * Real.sqrt (R : ℝ)) := by
  intro D c₀ β₁ M Q₀ Qset F hη_beat hc_le hK₂
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  have hRge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hsqrt_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hRpos
  have hDcard : D.card = g₁ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 hb₀), Finset.card_range]
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by rw [hDcard]; exact_mod_cast (by omega : 0 < g₁ - 1)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hlog_g : 0 < Real.log (g₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < g₁))
  have hM_le : (M : ℝ) ≤ η * Real.sqrt (R : ℝ) := Nat.floor_le (by positivity)
  have hQ₀_pos : 1 ≤ Q₀ := Nat.one_le_pow M g₁ (by omega)
  set L₀ : ℕ := M + 1
  have hL₀_pos : 1 ≤ L₀ := by omega
  have hpt_small : ∀ q ∈ Qset.filter (· ≤ Q₀),
      ((tauK k q : ℝ) / (q : ℝ)) * F q ≤
        (Cδ * (Q₀ : ℝ) ^ δ) * Real.exp (-((R / L₀ : ℕ) : ℝ) * c₀) := by
    intro q hq
    simp only [Qset, Finset.mem_filter, Finset.mem_Icc] at hq
    have hq2 : 2 ≤ q := hq.1.1.1
    have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
    have h2q : 2 * q < g₁ ^ L₀ := by
      calc 2 * q ≤ 2 * Q₀ := Nat.mul_le_mul_left 2 hq.2
        _ < g₁ * Q₀ := Nat.mul_lt_mul_of_pos_right (by omega) hQ₀_pos
        _ = g₁ ^ L₀ := (pow_succ' g₁ M).symm
    have hFq : F q ≤ (q : ℝ) * Real.exp (-((R / L₀ : ℕ) : ℝ) * c₀) := by
      have hterm : ∀ h ∈ (Finset.Ico 1 q).filter (fun h => Nat.Coprime h q),
          ‖cantorFourier g₁ D R ((h : ℝ) / (q : ℝ))‖ ≤ Real.exp (-((R / L₀ : ℕ) : ℝ) * c₀) := by
        intro h hh
        have h1 := cantor_fourier_small_mod hg₁ hb₀ hq2 hq.1.2 (Finset.mem_filter.1 hh).2 hL₀_pos h2q (R := R)
        dsimp only at h1
        have harg : -((R / L₀ : ℕ) : ℝ) / ((D.card : ℝ) * (g₁ : ℝ) ^ 2) = -((R / L₀ : ℕ) : ℝ) * c₀ := by
          dsimp [c₀]; ring
        rwa [harg] at h1
      calc F q ≤ ∑ _h ∈ (Finset.Ico 1 q).filter (fun h => Nat.Coprime h q),
            Real.exp (-((R / L₀ : ℕ) : ℝ) * c₀) := Finset.sum_le_sum hterm
        _ = (((Finset.Ico 1 q).filter (fun h => Nat.Coprime h q)).card : ℝ) *
              Real.exp (-((R / L₀ : ℕ) : ℝ) * c₀) := by simp [Finset.sum_const]
        _ ≤ (q : ℝ) * Real.exp (-((R / L₀ : ℕ) : ℝ) * c₀) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have hc : ((Finset.Ico 1 q).filter (fun h => Nat.Coprime h q)).card ≤ q :=
              (Finset.card_filter_le _ _).trans (by simp)
            exact_mod_cast hc
    have htau_q : (tauK k q : ℝ) ≤ Cδ * (Q₀ : ℝ) ^ δ :=
      (htau_rpow q (by omega)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hq.2) hδ_pos.le) hCδ_pos.le)
    calc ((tauK k q : ℝ) / (q : ℝ)) * F q
        ≤ ((tauK k q : ℝ) / (q : ℝ)) * ((q : ℝ) * Real.exp (-((R / L₀ : ℕ) : ℝ) * c₀)) :=
          mul_le_mul_of_nonneg_left hFq (by positivity)
      _ = (tauK k q : ℝ) * Real.exp (-((R / L₀ : ℕ) : ℝ) * c₀) := by field_simp [hqpos.ne']
      _ ≤ (Cδ * (Q₀ : ℝ) ^ δ) * Real.exp (-((R / L₀ : ℕ) : ℝ) * c₀) :=
          mul_le_mul_of_nonneg_right htau_q (Real.exp_pos _).le
  have hcard_small : ((Qset.filter (· ≤ Q₀)).card : ℝ) ≤ (Q₀ : ℝ) := by
    have hsub : Qset.filter (· ≤ Q₀) ⊆ Finset.Icc 1 Q₀ := by
      intro q hq
      simp only [Qset, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      exact ⟨by omega, hq.2⟩
    have hc : (Qset.filter (· ≤ Q₀)).card ≤ Q₀ := (Finset.card_le_card hsub).trans (by simp)
    exact_mod_cast hc
  have hsum_small : ∑ q ∈ Qset.filter (· ≤ Q₀), ((tauK k q : ℝ) / (q : ℝ)) * F q ≤
      Cδ * ((Q₀ : ℝ) * (Q₀ : ℝ) ^ δ) * Real.exp (-((R / L₀ : ℕ) : ℝ) * c₀) := by
    calc ∑ q ∈ Qset.filter (· ≤ Q₀), ((tauK k q : ℝ) / (q : ℝ)) * F q
        ≤ ∑ _q ∈ Qset.filter (· ≤ Q₀), ((Cδ * (Q₀ : ℝ) ^ δ) * Real.exp (-((R / L₀ : ℕ) : ℝ) * c₀)) :=
          Finset.sum_le_sum hpt_small
      _ = ((Qset.filter (· ≤ Q₀)).card : ℝ) * ((Cδ * (Q₀ : ℝ) ^ δ) * Real.exp (-((R / L₀ : ℕ) : ℝ) * c₀)) := by
          simp [Finset.sum_const]
      _ ≤ (Q₀ : ℝ) * ((Cδ * (Q₀ : ℝ) ^ δ) * Real.exp (-((R / L₀ : ℕ) : ℝ) * c₀)) :=
          mul_le_mul_of_nonneg_right hcard_small (by positivity)
      _ = Cδ * ((Q₀ : ℝ) * (Q₀ : ℝ) ^ δ) * Real.exp (-((R / L₀ : ℕ) : ℝ) * c₀) := by ring
  have hQ0_exp : (Q₀ : ℝ) * (Q₀ : ℝ) ^ δ ≤ Real.exp ((3 / 2) * Real.log (g₁ : ℝ) * η * Real.sqrt (R : ℝ)) := by
    have hQ0pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀_pos
    have hQ0_ge1 : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ₀_pos
    have h1 : (Q₀ : ℝ) * (Q₀ : ℝ) ^ δ = (Q₀ : ℝ) ^ ((1 : ℝ) + δ) := by
      rw [Real.rpow_add hQ0pos, Real.rpow_one]
    have h2 : (Q₀ : ℝ) ^ ((1 : ℝ) + δ) ≤ (Q₀ : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hQ0_ge1 (by linarith)
    have h3 : (Q₀ : ℝ) ^ ((3 : ℝ) / 2) = Real.exp ((3 / 2) * Real.log (g₁ : ℝ) * (M : ℝ)) := by
      rw [Real.rpow_def_of_pos hQ0pos]; dsimp [Q₀]
      rw [Nat.cast_pow, Real.log_pow]; congr 1; ring
    rw [h1]; refine h2.trans ?_; rw [h3]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hM_le (show 0 ≤ (3 / 2) * Real.log (g₁ : ℝ) by positivity)
    linarith
  have hRL0 : (1 / (2 * η)) * Real.sqrt (R : ℝ) - 1 ≤ ((R / L₀ : ℕ) : ℝ) := by
    have hdiv_ge : (R : ℝ) / (L₀ : ℝ) - 1 ≤ ((R / L₀ : ℕ) : ℝ) := by
      have hmod := Nat.div_add_mod R L₀
      have hmlt : R % L₀ < L₀ := Nat.mod_lt R hL₀_pos
      have h1 : (R : ℝ) < (L₀ : ℝ) * ((R / L₀ : ℕ) : ℝ) + (L₀ : ℝ) := by
        have : R < L₀ * (R / L₀) + L₀ := by omega
        exact_mod_cast this
      have hL0pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL₀_pos
      rw [sub_le_iff_le_add, div_le_iff₀ hL0pos]; linarith
    have hL0_le : (L₀ : ℝ) ≤ 2 * η * Real.sqrt (R : ℝ) := by
      dsimp [L₀]; push_cast; linarith [hM_le, hη_sqrt]
    have h2 : (1 / (2 * η)) * Real.sqrt (R : ℝ) ≤ (R : ℝ) / (L₀ : ℝ) := by
      have h1 : (R : ℝ) / (2 * η * Real.sqrt (R : ℝ)) ≤ (R : ℝ) / (L₀ : ℝ) :=
        div_le_div_of_nonneg_left hRpos.le (by exact_mod_cast hL₀_pos) hL0_le
      have hsq : (R : ℝ) / (2 * η * Real.sqrt (R : ℝ)) = (1 / (2 * η)) * Real.sqrt (R : ℝ) := by
        field_simp [hη_pos.ne', hsqrt_pos.ne']
        rw [Real.sq_sqrt hRpos.le]
      linarith
    linarith
  have hcomb_small : ((Q₀ : ℝ) * (Q₀ : ℝ) ^ δ) * Real.exp (-((R / L₀ : ℕ) : ℝ) * c₀) ≤
      Real.exp c₀ * Real.exp (-β₁ * Real.sqrt (R : ℝ)) := by
    have h1 : Real.exp (-((R / L₀ : ℕ) : ℝ) * c₀) ≤
        Real.exp (c₀ - (c₀ / (2 * η)) * Real.sqrt (R : ℝ)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hRL0 hc₀_pos.le
      have hrw : ((1 / (2 * η)) * Real.sqrt (R : ℝ) - 1) * c₀ = (c₀ / (2 * η)) * Real.sqrt (R : ℝ) - c₀ := by ring
      linarith
    calc ((Q₀ : ℝ) * (Q₀ : ℝ) ^ δ) * Real.exp (-((R / L₀ : ℕ) : ℝ) * c₀)
        ≤ Real.exp ((3 / 2) * Real.log (g₁ : ℝ) * η * Real.sqrt (R : ℝ)) *
            Real.exp (c₀ - (c₀ / (2 * η)) * Real.sqrt (R : ℝ)) :=
          mul_le_mul hQ0_exp h1 (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (c₀ + ((3 / 2) * Real.log (g₁ : ℝ) * η - c₀ / (2 * η)) * Real.sqrt (R : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (c₀ + (-β₁) * Real.sqrt (R : ℝ)) := by
          refine Real.exp_le_exp.2 ?_
          have hcoef : (3 / 2) * Real.log (g₁ : ℝ) * η - c₀ / (2 * η) ≤ -β₁ := by
            have h2b : c₀ / (2 * η) = 2 * β₁ := by dsimp [β₁]; ring
            linarith
          nlinarith [hsqrt_pos]
      _ = Real.exp c₀ * Real.exp (-β₁ * Real.sqrt (R : ℝ)) := by
          rw [← Real.exp_add]
  have hpoly_sqrt : (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k ≤
      (1 + Real.log (g₁ : ℝ)) ^ k * (Real.sqrt (R : ℝ)) ^ (2 * k) := by
    have h1 : (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k ≤ (1 + Real.log (g₁ : ℝ)) ^ k * (R : ℝ) ^ k := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) (by nlinarith) k
    have hRk : (R : ℝ) ^ k = (Real.sqrt (R : ℝ)) ^ (2 * k) := by
      rw [pow_mul, Real.sq_sqrt hRpos.le]
    rwa [hRk] at h1
  have habsorb2 : (Real.sqrt (R : ℝ)) ^ (2 * k) * Real.exp (-β₁ * Real.sqrt (R : ℝ)) ≤
      K₂ * Real.exp (-c * Real.sqrt (R : ℝ)) := by
    have hsp : Real.exp (-β₁ * Real.sqrt (R : ℝ)) =
        Real.exp (-(β₁ / 2) * Real.sqrt (R : ℝ)) * Real.exp (-(β₁ / 2) * Real.sqrt (R : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have htail : Real.exp (-(β₁ / 2) * Real.sqrt (R : ℝ)) ≤ Real.exp (-c * Real.sqrt (R : ℝ)) := by
      refine Real.exp_le_exp.2 ?_; nlinarith [hsqrt_pos, hc_le]
    rw [hsp, ← mul_assoc]
    exact mul_le_mul (hK₂ (Real.sqrt (R : ℝ)) hsqrt_pos.le) htail (Real.exp_pos _).le hK₂_pos.le
  calc (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k *
        ∑ q ∈ Qset.filter (· ≤ Q₀), ((tauK k q : ℝ) / (q : ℝ)) * F q
      ≤ (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k *
          (Cδ * ((Q₀ : ℝ) * (Q₀ : ℝ) ^ δ) * Real.exp (-((R / L₀ : ℕ) : ℝ) * c₀)) :=
        mul_le_mul_of_nonneg_left hsum_small (by positivity)
    _ ≤ (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k *
          (Cδ * (Real.exp c₀ * Real.exp (-β₁ * Real.sqrt (R : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcomb_small hCδ_pos.le
    _ ≤ ((1 + Real.log (g₁ : ℝ)) ^ k * (Real.sqrt (R : ℝ)) ^ (2 * k)) *
          (Cδ * (Real.exp c₀ * Real.exp (-β₁ * Real.sqrt (R : ℝ)))) :=
        mul_le_mul_of_nonneg_right hpoly_sqrt (by positivity)
    _ = (1 + Real.log (g₁ : ℝ)) ^ k * Cδ * Real.exp c₀ *
          ((Real.sqrt (R : ℝ)) ^ (2 * k) * Real.exp (-β₁ * Real.sqrt (R : ℝ))) := by ring
    _ ≤ (1 + Real.log (g₁ : ℝ)) ^ k * Cδ * Real.exp c₀ *
          (K₂ * Real.exp (-c * Real.sqrt (R : ℝ))) :=
        mul_le_mul_of_nonneg_left habsorb2 (by positivity)
    _ = (((1 + Real.log (g₁ : ℝ)) ^ k) * Cδ * Real.exp c₀ * K₂) * Real.exp (-c * Real.sqrt (R : ℝ)) := by ring

/-- Helper 4a (Case `L = R` of the dyadic shell core bound). -/
private lemma cantor_l1_dyadic_core_top {g₁ Q R : ℕ} (hg₁ : 5 ≤ g₁) (hQ_pos : 1 ≤ Q) (hR1 : 1 ≤ R)
    {γ ε δ β₂ : ℝ} (hγ_nn : 0 ≤ γ) (_hγ_lt : γ < 1 / 2) (_hε_pos : 0 < ε)
    (hδ_pos : 0 < δ) (hδ_le_gam : δ ≤ (1 - 2 * γ) / 2) (hδ_le_eps : δ ≤ ε / 2)
    (hβ₂_pos : 0 < β₂)
    (hβ₂_2 : β₂ ≤ ((1 - 2 * γ) / 4) * Real.log (g₁ : ℝ))
    (hβ₂_3 : β₂ ≤ (ε / 2) * Real.log (g₁ : ℝ))
    (hR_le_log : (R : ℝ) ≤ 2 * Real.log (Q : ℝ) / Real.log (g₁ : ℝ))
    (hQ_le : (Q : ℝ) ≤ (g₁ : ℝ) ^ ((1 - γ - ε) * (R : ℝ))) :
    (Q : ℝ) ^ (δ - 1) *
        (4 * (Q : ℝ) ^ 2 * (g₁ : ℝ) ^ ((γ - 1) * (R : ℝ)) +
          2 * Real.pi * (g₁ : ℝ) ^ 2 * (g₁ : ℝ) ^ (γ * (R : ℝ))) ≤
      (4 * (g₁ : ℝ) ^ γ + 2 * Real.pi * (g₁ : ℝ) ^ 3) *
        Real.exp (((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ)) * Real.exp (-β₂ * Real.sqrt (R : ℝ)) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  have hRge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hsqrt_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hRpos
  have hsqrt_le_R : Real.sqrt (R : ℝ) ≤ (R : ℝ) := by
    have hsq : (Real.sqrt (R : ℝ)) ^ 2 ≤ (R : ℝ) ^ 2 := by
      rw [Real.sq_sqrt hRpos.le]; nlinarith
    nlinarith [hsqrt_pos, hRpos]
  have hg1_pos : (0 : ℝ) < (g₁ : ℝ) := by positivity
  have hg1_ge2 : (2 : ℝ) ≤ (g₁ : ℝ) := by exact_mod_cast (by omega : 2 ≤ g₁)
  have hlog_g : 0 < Real.log (g₁ : ℝ) := Real.log_pos (by linarith)
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  set θD : ℝ := 1 - γ - ε
  have hθ_lt1 : θD < 1 := by dsimp [θD]; linarith
  have hgR_le_Q2 : (g₁ : ℝ) ^ ((R : ℝ) / 2) ≤ (Q : ℝ) := by
    have h1 : ((R : ℝ) / 2) * Real.log (g₁ : ℝ) ≤ Real.log (Q : ℝ) := by
      have := mul_le_mul_of_nonneg_right hR_le_log hlog_g.le
      rw [div_mul_cancel₀ _ hlog_g.ne'] at this; linarith
    rw [Real.rpow_def_of_pos hg1_pos, ← Real.exp_log hQposR]
    exact Real.exp_le_exp.2 (by linarith)
  have hT1 : (Q : ℝ) ^ (δ - 1) * ((Q : ℝ) ^ 2 * (g₁ : ℝ) ^ ((γ - 1) * (R : ℝ))) ≤
      Real.exp (-β₂ * Real.sqrt (R : ℝ)) := by
    have h1 : (Q : ℝ) ^ (δ - 1) * (Q : ℝ) ^ 2 = (Q : ℝ) ^ (1 + δ) := by
      rw [← Real.rpow_two (Q : ℝ), ← Real.rpow_add hQposR]; congr 1; ring
    rw [← mul_assoc, h1]
    have h2 : (Q : ℝ) ^ (1 + δ) ≤ (g₁ : ℝ) ^ (θD * (1 + δ) * (R : ℝ)) := by
      calc (Q : ℝ) ^ (1 + δ)
          ≤ ((g₁ : ℝ) ^ (θD * (R : ℝ))) ^ (1 + δ) :=
            Real.rpow_le_rpow hQposR.le hQ_le (by linarith)
        _ = (g₁ : ℝ) ^ (θD * (1 + δ) * (R : ℝ)) := by
            rw [← Real.rpow_mul hg1_pos.le]; congr 1; ring
    calc (Q : ℝ) ^ (1 + δ) * (g₁ : ℝ) ^ ((γ - 1) * (R : ℝ))
        ≤ (g₁ : ℝ) ^ (θD * (1 + δ) * (R : ℝ)) * (g₁ : ℝ) ^ ((γ - 1) * (R : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hg1_pos.le _)
      _ = (g₁ : ℝ) ^ ((θD * (1 + δ) + (γ - 1)) * (R : ℝ)) := by
          rw [← Real.rpow_add hg1_pos]; congr 1; ring
      _ = Real.exp ((θD * (1 + δ) + (γ - 1)) * Real.log (g₁ : ℝ) * (R : ℝ)) := by
          rw [Real.rpow_def_of_pos hg1_pos]; congr 1; ring
      _ ≤ Real.exp (-β₂ * Real.sqrt (R : ℝ)) := by
          refine Real.exp_le_exp.2 ?_
          have hexp : θD * (1 + δ) + (γ - 1) ≤ -(ε / 2) := by
            have hθδ : θD * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hθ_lt1.le hδ_pos.le
            dsimp [θD] at hθδ ⊢; linarith [hδ_le_eps]
          have h3 : (θD * (1 + δ) + (γ - 1)) * Real.log (g₁ : ℝ) ≤ -β₂ := by
            have h4 := mul_le_mul_of_nonneg_right hexp hlog_g.le
            linarith [hβ₂_3]
          calc (θD * (1 + δ) + (γ - 1)) * Real.log (g₁ : ℝ) * (R : ℝ)
              ≤ (-β₂) * (R : ℝ) := mul_le_mul_of_nonneg_right h3 hRpos.le
            _ ≤ (-β₂) * Real.sqrt (R : ℝ) := by
                have := mul_le_mul_of_nonneg_left hsqrt_le_R hβ₂_pos.le; linarith
  have hT2 : (Q : ℝ) ^ (δ - 1) * (g₁ : ℝ) ^ (γ * (R : ℝ)) ≤
      Real.exp (-β₂ * Real.sqrt (R : ℝ)) := by
    have h1 : (Q : ℝ) ^ (δ - 1) ≤ ((g₁ : ℝ) ^ ((R : ℝ) / 2)) ^ (δ - 1) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hg1_pos _) hgR_le_Q2 (by linarith)
    rw [← Real.rpow_mul hg1_pos.le] at h1
    calc (Q : ℝ) ^ (δ - 1) * (g₁ : ℝ) ^ (γ * (R : ℝ))
        ≤ (g₁ : ℝ) ^ (((R : ℝ) / 2) * (δ - 1)) * (g₁ : ℝ) ^ (γ * (R : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hg1_pos.le _)
      _ = (g₁ : ℝ) ^ (((2 * γ - 1 + δ) / 2) * (R : ℝ)) := by
          rw [← Real.rpow_add hg1_pos]; congr 1; ring
      _ = Real.exp (((2 * γ - 1 + δ) / 2) * Real.log (g₁ : ℝ) * (R : ℝ)) := by
          rw [Real.rpow_def_of_pos hg1_pos]; congr 1; ring
      _ ≤ Real.exp (-β₂ * Real.sqrt (R : ℝ)) := by
          refine Real.exp_le_exp.2 ?_
          have hexp : (2 * γ - 1 + δ) / 2 ≤ -((1 - 2 * γ) / 4) := by linarith
          have h3 : ((2 * γ - 1 + δ) / 2) * Real.log (g₁ : ℝ) ≤ -β₂ := by
            have h4 := mul_le_mul_of_nonneg_right hexp hlog_g.le
            linarith [hβ₂_2]
          calc ((2 * γ - 1 + δ) / 2) * Real.log (g₁ : ℝ) * (R : ℝ)
              ≤ (-β₂) * (R : ℝ) := mul_le_mul_of_nonneg_right h3 hRpos.le
            _ ≤ (-β₂) * Real.sqrt (R : ℝ) := by
                have := mul_le_mul_of_nonneg_left hsqrt_le_R hβ₂_pos.le; linarith
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ)) :=
    Real.one_le_exp (mul_nonneg (by linarith) hlog_g.le)
  have hgγ_ge1 : (1 : ℝ) ≤ (g₁ : ℝ) ^ γ := Real.one_le_rpow (by linarith) hγ_nn
  calc (Q : ℝ) ^ (δ - 1) *
        (4 * (Q : ℝ) ^ 2 * (g₁ : ℝ) ^ ((γ - 1) * (R : ℝ)) +
          2 * Real.pi * (g₁ : ℝ) ^ 2 * (g₁ : ℝ) ^ (γ * (R : ℝ)))
      = 4 * ((Q : ℝ) ^ (δ - 1) * ((Q : ℝ) ^ 2 * (g₁ : ℝ) ^ ((γ - 1) * (R : ℝ)))) +
        2 * Real.pi * (g₁ : ℝ) ^ 2 * ((Q : ℝ) ^ (δ - 1) * (g₁ : ℝ) ^ (γ * (R : ℝ))) := by ring
    _ ≤ 4 * Real.exp (-β₂ * Real.sqrt (R : ℝ)) +
        2 * Real.pi * (g₁ : ℝ) ^ 2 * Real.exp (-β₂ * Real.sqrt (R : ℝ)) := by gcongr
    _ = (4 + 2 * Real.pi * (g₁ : ℝ) ^ 2) * Real.exp (-β₂ * Real.sqrt (R : ℝ)) := by ring
    _ ≤ (4 * (g₁ : ℝ) ^ γ + 2 * Real.pi * (g₁ : ℝ) ^ 3) *
          Real.exp (((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ)) * Real.exp (-β₂ * Real.sqrt (R : ℝ)) := by
        have hcoef : 4 + 2 * Real.pi * (g₁ : ℝ) ^ 2 ≤
            (4 * (g₁ : ℝ) ^ γ + 2 * Real.pi * (g₁ : ℝ) ^ 3) *
              Real.exp (((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ)) := by
          have h1 : 4 + 2 * Real.pi * (g₁ : ℝ) ^ 2 ≤ 4 * (g₁ : ℝ) ^ γ + 2 * Real.pi * (g₁ : ℝ) ^ 3 := by
            have hg23 : (g₁ : ℝ) ^ 2 ≤ (g₁ : ℝ) ^ 3 := by nlinarith
            nlinarith [Real.pi_pos, hgγ_ge1, hg23]
          have h2 : (4 * (g₁ : ℝ) ^ γ + 2 * Real.pi * (g₁ : ℝ) ^ 3) * 1 ≤
              (4 * (g₁ : ℝ) ^ γ + 2 * Real.pi * (g₁ : ℝ) ^ 3) *
                Real.exp (((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
          linarith
        exact mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le

/-- Helper 4 (Single dyadic shell `Q < q ≤ 2 Q` in the large-modulus regime). -/
private lemma cantor_l1_dyadic_shell_le {g₁ k Q M R : ℕ} (hg₁ : 5 ≤ g₁) (hR1 : 1 ≤ R)
    {D : Finset ℕ} (hD : ∀ d ∈ D, d < g₁) (hDne : D.Nonempty)
    {ε δ Cδ η β₂ : ℝ} (hε_pos : 0 < ε) (hγ_lt : gammaD g₁ D < 1 / 2)
    (hδ_pos : 0 < δ) (hδ_le_gam : δ ≤ (1 - 2 * gammaD g₁ D) / 2) (hδ_le_eps : δ ≤ ε / 2)
    (hCδ_pos : 0 < Cδ) (hη_pos : 0 < η) (hβ₂_pos : 0 < β₂)
    (hβ₂_1 : β₂ ≤ ((1 - 2 * gammaD g₁ D) / 2) * Real.log (g₁ : ℝ) * η)
    (hβ₂_2 : β₂ ≤ ((1 - 2 * gammaD g₁ D) / 4) * Real.log (g₁ : ℝ))
    (hβ₂_3 : β₂ ≤ (ε / 2) * Real.log (g₁ : ℝ))
    (hM_gt : η * Real.sqrt (R : ℝ) - 1 < (M : ℝ))
    (hQ_ge : g₁ ^ M ≤ Q) (hQ_le : (Q : ℝ) ≤ (g₁ : ℝ) ^ ((1 - gammaD g₁ D - ε) * (R : ℝ)))
    (htau_rpow : ∀ q : ℕ, 1 ≤ q → (tauK k q : ℝ) ≤ Cδ * (q : ℝ) ^ δ) :
    let γ := gammaD g₁ D
    let B_dyad : ℝ := Cδ * ((2 : ℝ) ^ δ) * (4 * (g₁ : ℝ) ^ γ + 2 * Real.pi * (g₁ : ℝ) ^ 3) *
      Real.exp (((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ))
    ∑ q ∈ Finset.Ioc Q (2 * Q), ((tauK k q : ℝ) / (q : ℝ)) *
        (∑ h ∈ (Finset.Ico 1 q).filter (fun h => Nat.Coprime h q),
          ‖cantorFourier g₁ D R ((h : ℝ) / (q : ℝ))‖) ≤
      B_dyad * Real.exp (-β₂ * Real.sqrt (R : ℝ)) := by
  intro γ B_dyad
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  have hRge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hsqrt_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hRpos
  have hsqrt_le_R : Real.sqrt (R : ℝ) ≤ (R : ℝ) := by
    have hsq : (Real.sqrt (R : ℝ)) ^ 2 ≤ (R : ℝ) ^ 2 := by
      rw [Real.sq_sqrt hRpos.le]; nlinarith
    nlinarith [hsqrt_pos, hRpos]
  have hg1_pos : (0 : ℝ) < (g₁ : ℝ) := by positivity
  have hg1_ge2 : (2 : ℝ) ≤ (g₁ : ℝ) := by exact_mod_cast (by omega : 2 ≤ g₁)
  have hlog_g : 0 < Real.log (g₁ : ℝ) := Real.log_pos (by linarith)
  have hγ_nn : 0 ≤ γ := gammaD_nonneg (by omega) hDne
  set θD : ℝ := 1 - γ - ε
  have hθ_lt1 : θD < 1 := by dsimp [θD]; linarith
  set Q₀ : ℕ := g₁ ^ M
  have hQ₀_pos : 1 ≤ Q₀ := Nat.one_le_pow M g₁ (by omega)
  have hQ_pos : 1 ≤ Q := hQ₀_pos.trans hQ_ge
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
  let F : ℕ → ℝ := fun q =>
    ∑ h ∈ (Finset.Ico 1 q).filter (fun h => Nat.Coprime h q),
      ‖cantorFourier g₁ D R ((h : ℝ) / (q : ℝ))‖
  have hpull : ∑ q ∈ Finset.Ioc Q (2 * Q), ((tauK k q : ℝ) / (q : ℝ)) * F q ≤
      (Cδ * ((2 : ℝ) ^ δ) * (Q : ℝ) ^ (δ - 1)) * ∑ q ∈ Finset.Ioc Q (2 * Q), F q := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_gt : Q < q := (Finset.mem_Ioc.1 hq).1
    have hq_le : q ≤ 2 * Q := (Finset.mem_Ioc.1 hq).2
    have htau : (tauK k q : ℝ) ≤ Cδ * ((2 : ℝ) * (Q : ℝ)) ^ δ :=
      (htau_rpow q (by omega)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hq_le) hδ_pos.le) hCδ_pos.le)
    rw [Real.mul_rpow (by norm_num) hQposR.le] at htau
    have hdiv : (tauK k q : ℝ) / (q : ℝ) ≤ Cδ * ((2 : ℝ) ^ δ) * (Q : ℝ) ^ (δ - 1) := by
      have h1 : (tauK k q : ℝ) / (q : ℝ) ≤ (Cδ * ((2 : ℝ) ^ δ * (Q : ℝ) ^ δ)) / (Q : ℝ) :=
        div_le_div₀ (by positivity) htau hQposR (by exact_mod_cast hq_gt.le)
      have h2 : (Cδ * ((2 : ℝ) ^ δ * (Q : ℝ) ^ δ)) / (Q : ℝ) = Cδ * ((2 : ℝ) ^ δ) * (Q : ℝ) ^ (δ - 1) := by
        rw [Real.rpow_sub hQposR, Real.rpow_one]; ring
      linarith
    exact mul_le_mul_of_nonneg_right hdiv (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  set L_raw : ℕ := Nat.floor (2 * Real.log (Q : ℝ) / Real.log (g₁ : ℝ)) + 1
  set L : ℕ := min R L_raw
  have hL1 : 1 ≤ L := le_min hR1 (by omega)
  have hLR : L ≤ R := min_le_left _ _
  have hfarey := farey_sum_cantorFourier_le (by omega) hD hDne hQ_pos hL1 hLR
  have hbase : (g₁ : ℝ) ^ γ / (g₁ : ℝ) = (g₁ : ℝ) ^ (γ - 1) := by
    rw [Real.rpow_sub hg1_pos, Real.rpow_one]
  have hterm1_eq : 4 * (Q : ℝ) ^ 2 * ((g₁ : ℝ) ^ γ / (g₁ : ℝ)) ^ L =
      4 * (Q : ℝ) ^ 2 * (g₁ : ℝ) ^ ((γ - 1) * (L : ℝ)) := by
    rw [hbase, ← Real.rpow_natCast ((g₁ : ℝ) ^ (γ - 1)) L, ← Real.rpow_mul hg1_pos.le]
  have hterm2_eq : 2 * Real.pi * (g₁ : ℝ) * (g₁ : ℝ) ^ L * ((g₁ : ℝ) ^ γ / (g₁ : ℝ)) ^ (L - 1) ≤
      2 * Real.pi * (g₁ : ℝ) ^ 2 * (g₁ : ℝ) ^ (γ * (L : ℝ)) := by
    have h1 : ((g₁ : ℝ) ^ γ / (g₁ : ℝ)) ^ (L - 1) = (g₁ : ℝ) ^ ((γ - 1) * ((L : ℝ) - 1)) := by
      rw [hbase, ← Real.rpow_natCast ((g₁ : ℝ) ^ (γ - 1)) (L - 1), ← Real.rpow_mul hg1_pos.le,
        Nat.cast_sub hL1]; simp
    have h2 : (g₁ : ℝ) * (g₁ : ℝ) ^ L * (g₁ : ℝ) ^ ((γ - 1) * ((L : ℝ) - 1)) =
        (g₁ : ℝ) ^ (2 - γ) * (g₁ : ℝ) ^ (γ * (L : ℝ)) := by
      have hg1L : (g₁ : ℝ) * (g₁ : ℝ) ^ L = (g₁ : ℝ) ^ ((L : ℝ) + 1) := by
        rw [← Real.rpow_natCast (g₁ : ℝ) L, mul_comm, ← Real.rpow_add_one hg1_pos.ne']
      rw [hg1L, ← Real.rpow_add hg1_pos, ← Real.rpow_add hg1_pos]
      congr 1; ring
    have h3 : (g₁ : ℝ) ^ (2 - γ) ≤ (g₁ : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_two] at h3
    calc 2 * Real.pi * (g₁ : ℝ) * (g₁ : ℝ) ^ L * ((g₁ : ℝ) ^ γ / (g₁ : ℝ)) ^ (L - 1)
        = 2 * Real.pi * ((g₁ : ℝ) * (g₁ : ℝ) ^ L * (g₁ : ℝ) ^ ((γ - 1) * ((L : ℝ) - 1))) := by rw [h1]; ring
      _ = 2 * Real.pi * ((g₁ : ℝ) ^ (2 - γ) * (g₁ : ℝ) ^ (γ * (L : ℝ))) := by rw [h2]
      _ ≤ 2 * Real.pi * ((g₁ : ℝ) ^ 2 * (g₁ : ℝ) ^ (γ * (L : ℝ))) := by gcongr
      _ = 2 * Real.pi * (g₁ : ℝ) ^ 2 * (g₁ : ℝ) ^ (γ * (L : ℝ)) := by ring
  have hcore : (Q : ℝ) ^ (δ - 1) *
      (4 * (Q : ℝ) ^ 2 * (g₁ : ℝ) ^ ((γ - 1) * (L : ℝ)) +
        2 * Real.pi * (g₁ : ℝ) ^ 2 * (g₁ : ℝ) ^ (γ * (L : ℝ))) ≤
      (4 * (g₁ : ℝ) ^ γ + 2 * Real.pi * (g₁ : ℝ) ^ 3) *
        Real.exp (((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ)) * Real.exp (-β₂ * Real.sqrt (R : ℝ)) := by
    by_cases hLcase : L_raw ≤ R
    · have hLeq : L = L_raw := min_eq_right hLcase
      have hL_gt : 2 * Real.log (Q : ℝ) / Real.log (g₁ : ℝ) < (L : ℝ) := by
        rw [hLeq]; dsimp [L_raw]; push_cast; exact Nat.lt_floor_add_one _
      have hL_le : (L : ℝ) ≤ 2 * Real.log (Q : ℝ) / Real.log (g₁ : ℝ) + 1 := by
        rw [hLeq]; dsimp [L_raw]; push_cast
        linarith [Nat.floor_le (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.log_nonneg hQ_ge1)) hlog_g.le)]
      have hQ2_lt : (Q : ℝ) ^ 2 < (g₁ : ℝ) ^ (L : ℝ) := by
        have h1 : 2 * Real.log (Q : ℝ) < (L : ℝ) * Real.log (g₁ : ℝ) := by
          rwa [div_lt_iff₀ hlog_g] at hL_gt
        rw [Real.rpow_def_of_pos hg1_pos]
        have h2 : (Q : ℝ) ^ 2 = Real.exp (2 * Real.log (Q : ℝ)) := by
          rw [← Real.rpow_two, Real.rpow_def_of_pos hQposR]; congr 1; ring
        rw [h2]; exact Real.exp_lt_exp.2 (by linarith)
      have hgL_le : (g₁ : ℝ) ^ (L : ℝ) ≤ (g₁ : ℝ) * (Q : ℝ) ^ 2 := by
        have h1 : (L : ℝ) * Real.log (g₁ : ℝ) ≤ 2 * Real.log (Q : ℝ) + Real.log (g₁ : ℝ) := by
          have := mul_le_mul_of_nonneg_right hL_le hlog_g.le
          rwa [add_mul, one_mul, div_mul_cancel₀ _ hlog_g.ne'] at this
        rw [Real.rpow_def_of_pos hg1_pos]
        have h2 : (g₁ : ℝ) * (Q : ℝ) ^ 2 = Real.exp (2 * Real.log (Q : ℝ) + Real.log (g₁ : ℝ)) := by
          rw [Real.exp_add, Real.exp_log hg1_pos, ← Real.rpow_two, Real.rpow_def_of_pos hQposR]
          ring_nf
        rw [h2]; exact Real.exp_le_exp.2 (by linarith)
      have hgγL : (g₁ : ℝ) ^ (γ * (L : ℝ)) ≤ (g₁ : ℝ) ^ γ * (Q : ℝ) ^ (2 * γ) := by
        have h1 : (g₁ : ℝ) ^ (γ * (L : ℝ)) = ((g₁ : ℝ) ^ (L : ℝ)) ^ γ := by
          rw [← Real.rpow_mul hg1_pos.le, mul_comm]
        rw [h1]
        calc ((g₁ : ℝ) ^ (L : ℝ)) ^ γ
            ≤ ((g₁ : ℝ) * (Q : ℝ) ^ 2) ^ γ := Real.rpow_le_rpow (Real.rpow_nonneg hg1_pos.le _) hgL_le hγ_nn
          _ = (g₁ : ℝ) ^ γ * ((Q : ℝ) ^ 2) ^ γ := Real.mul_rpow hg1_pos.le (by positivity)
          _ = (g₁ : ℝ) ^ γ * (Q : ℝ) ^ (2 * γ) := by
              rw [← Real.rpow_two (Q : ℝ), ← Real.rpow_mul hQposR.le]
      have hT1 : (Q : ℝ) ^ 2 * (g₁ : ℝ) ^ ((γ - 1) * (L : ℝ)) ≤ (g₁ : ℝ) ^ γ * (Q : ℝ) ^ (2 * γ) := by
        have h1 : (g₁ : ℝ) ^ ((γ - 1) * (L : ℝ)) = (g₁ : ℝ) ^ (γ * (L : ℝ)) / (g₁ : ℝ) ^ (L : ℝ) := by
          rw [← Real.rpow_sub hg1_pos]; congr 1; ring
        rw [h1, mul_div_assoc', div_le_iff₀ (Real.rpow_pos_of_pos hg1_pos _)]
        calc (Q : ℝ) ^ 2 * (g₁ : ℝ) ^ (γ * (L : ℝ))
            ≤ (g₁ : ℝ) ^ (L : ℝ) * (g₁ : ℝ) ^ (γ * (L : ℝ)) :=
              mul_le_mul_of_nonneg_right hQ2_lt.le (Real.rpow_nonneg hg1_pos.le _)
          _ ≤ (g₁ : ℝ) ^ (L : ℝ) * ((g₁ : ℝ) ^ γ * (Q : ℝ) ^ (2 * γ)) :=
              mul_le_mul_of_nonneg_left hgγL (Real.rpow_nonneg hg1_pos.le _)
          _ = ((g₁ : ℝ) ^ γ * (Q : ℝ) ^ (2 * γ)) * (g₁ : ℝ) ^ (L : ℝ) := mul_comm _ _
      have hQpow : (Q : ℝ) ^ (δ - 1) * (Q : ℝ) ^ (2 * γ) ≤
          Real.exp (((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ)) * Real.exp (-β₂ * Real.sqrt (R : ℝ)) := by
        rw [← Real.rpow_add hQposR]
        have hexp_neg : δ - 1 + 2 * γ ≤ -((1 - 2 * γ) / 2) := by linarith
        have h1 : (Q : ℝ) ^ (δ - 1 + 2 * γ) ≤ (Q : ℝ) ^ (-((1 - 2 * γ) / 2)) :=
          Real.rpow_le_rpow_of_exponent_le hQ_ge1 hexp_neg
        have h2 : (Q : ℝ) ^ (-((1 - 2 * γ) / 2)) ≤ (Q₀ : ℝ) ^ (-((1 - 2 * γ) / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hQ₀_pos) (by exact_mod_cast hQ_ge) (by linarith)
        have h3 : (Q₀ : ℝ) ^ (-((1 - 2 * γ) / 2)) =
            Real.exp (-((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ) * (M : ℝ)) := by
          rw [Real.rpow_def_of_pos (by exact_mod_cast hQ₀_pos)]; dsimp [Q₀]
          rw [Nat.cast_pow, Real.log_pow]; congr 1; ring
        refine h1.trans (h2.trans ?_); rw [h3, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hc_nn : 0 ≤ ((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ) := mul_nonneg (by linarith) hlog_g.le
        have h4 : -((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ) * (M : ℝ) ≤
            ((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ) - ((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ) * η * Real.sqrt (R : ℝ) := by
          nlinarith [hM_gt, hc_nn]
        nlinarith [hβ₂_1, hsqrt_pos]
      have hsum_T : 4 * (Q : ℝ) ^ 2 * (g₁ : ℝ) ^ ((γ - 1) * (L : ℝ)) +
          2 * Real.pi * (g₁ : ℝ) ^ 2 * (g₁ : ℝ) ^ (γ * (L : ℝ)) ≤
          (4 * (g₁ : ℝ) ^ γ + 2 * Real.pi * (g₁ : ℝ) ^ 3) * (Q : ℝ) ^ (2 * γ) := by
        have h1 : 4 * (Q : ℝ) ^ 2 * (g₁ : ℝ) ^ ((γ - 1) * (L : ℝ)) ≤
            4 * (g₁ : ℝ) ^ γ * (Q : ℝ) ^ (2 * γ) := by
          have := mul_le_mul_of_nonneg_left hT1 (by norm_num : (0 : ℝ) ≤ 4); linarith
        have hgγ_le_g : (g₁ : ℝ) ^ γ ≤ (g₁ : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (g₁ : ℝ)) (by linarith : γ ≤ 1)
        have h2 : 2 * Real.pi * (g₁ : ℝ) ^ 2 * (g₁ : ℝ) ^ (γ * (L : ℝ)) ≤
            2 * Real.pi * (g₁ : ℝ) ^ 3 * (Q : ℝ) ^ (2 * γ) := by
          calc 2 * Real.pi * (g₁ : ℝ) ^ 2 * (g₁ : ℝ) ^ (γ * (L : ℝ))
              ≤ 2 * Real.pi * (g₁ : ℝ) ^ 2 * ((g₁ : ℝ) ^ γ * (Q : ℝ) ^ (2 * γ)) :=
                mul_le_mul_of_nonneg_left hgγL (by positivity)
            _ ≤ 2 * Real.pi * (g₁ : ℝ) ^ 2 * ((g₁ : ℝ) * (Q : ℝ) ^ (2 * γ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgγ_le_g (Real.rpow_nonneg hQposR.le _)) (by positivity)
            _ = 2 * Real.pi * (g₁ : ℝ) ^ 3 * (Q : ℝ) ^ (2 * γ) := by ring
        linarith
      calc (Q : ℝ) ^ (δ - 1) *
            (4 * (Q : ℝ) ^ 2 * (g₁ : ℝ) ^ ((γ - 1) * (L : ℝ)) +
              2 * Real.pi * (g₁ : ℝ) ^ 2 * (g₁ : ℝ) ^ (γ * (L : ℝ)))
          ≤ (Q : ℝ) ^ (δ - 1) * ((4 * (g₁ : ℝ) ^ γ + 2 * Real.pi * (g₁ : ℝ) ^ 3) * (Q : ℝ) ^ (2 * γ)) :=
            mul_le_mul_of_nonneg_left hsum_T (Real.rpow_nonneg hQposR.le _)
        _ = (4 * (g₁ : ℝ) ^ γ + 2 * Real.pi * (g₁ : ℝ) ^ 3) * ((Q : ℝ) ^ (δ - 1) * (Q : ℝ) ^ (2 * γ)) := by ring
        _ ≤ (4 * (g₁ : ℝ) ^ γ + 2 * Real.pi * (g₁ : ℝ) ^ 3) *
              (Real.exp (((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ)) * Real.exp (-β₂ * Real.sqrt (R : ℝ))) :=
            mul_le_mul_of_nonneg_left hQpow (by positivity)
        _ = (4 * (g₁ : ℝ) ^ γ + 2 * Real.pi * (g₁ : ℝ) ^ 3) *
              Real.exp (((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ)) * Real.exp (-β₂ * Real.sqrt (R : ℝ)) := by ring
    · push Not at hLcase
      have hLeq : L = R := min_eq_left hLcase.le
      rw [hLeq]
      have hR_le_floor : R ≤ Nat.floor (2 * Real.log (Q : ℝ) / Real.log (g₁ : ℝ)) := by
        dsimp [L_raw] at hLcase; omega
      have hR_le_log : (R : ℝ) ≤ 2 * Real.log (Q : ℝ) / Real.log (g₁ : ℝ) :=
        (by exact_mod_cast hR_le_floor : (R : ℝ) ≤ (Nat.floor (2 * Real.log (Q : ℝ) / Real.log (g₁ : ℝ)) : ℝ)).trans
          (Nat.floor_le (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.log_nonneg hQ_ge1)) hlog_g.le))
      exact cantor_l1_dyadic_core_top hg₁ hQ_pos hR1 hγ_nn hγ_lt hε_pos hδ_pos hδ_le_gam hδ_le_eps
        hβ₂_pos hβ₂_2 hβ₂_3 hR_le_log hQ_le
  calc ∑ q ∈ Finset.Ioc Q (2 * Q), ((tauK k q : ℝ) / (q : ℝ)) * F q
      ≤ (Cδ * ((2 : ℝ) ^ δ) * (Q : ℝ) ^ (δ - 1)) * ∑ q ∈ Finset.Ioc Q (2 * Q), F q := hpull
    _ ≤ (Cδ * ((2 : ℝ) ^ δ) * (Q : ℝ) ^ (δ - 1)) *
          (4 * (Q : ℝ) ^ 2 * ((g₁ : ℝ) ^ γ / (g₁ : ℝ)) ^ L +
            2 * Real.pi * (g₁ : ℝ) * (g₁ : ℝ) ^ L * ((g₁ : ℝ) ^ γ / (g₁ : ℝ)) ^ (L - 1)) :=
        mul_le_mul_of_nonneg_left hfarey (by positivity)
    _ ≤ (Cδ * ((2 : ℝ) ^ δ) * (Q : ℝ) ^ (δ - 1)) *
          (4 * (Q : ℝ) ^ 2 * (g₁ : ℝ) ^ ((γ - 1) * (L : ℝ)) +
            2 * Real.pi * (g₁ : ℝ) ^ 2 * (g₁ : ℝ) ^ (γ * (L : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hterm1_eq]; exact add_le_add le_rfl hterm2_eq
    _ = Cδ * ((2 : ℝ) ^ δ) *
          ((Q : ℝ) ^ (δ - 1) *
            (4 * (Q : ℝ) ^ 2 * (g₁ : ℝ) ^ ((γ - 1) * (L : ℝ)) +
              2 * Real.pi * (g₁ : ℝ) ^ 2 * (g₁ : ℝ) ^ (γ * (L : ℝ)))) := by ring
    _ ≤ Cδ * ((2 : ℝ) ^ δ) *
          ((4 * (g₁ : ℝ) ^ γ + 2 * Real.pi * (g₁ : ℝ) ^ 3) *
            Real.exp (((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ)) * Real.exp (-β₂ * Real.sqrt (R : ℝ))) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = B_dyad * Real.exp (-β₂ * Real.sqrt (R : ℝ)) := by dsimp [B_dyad]; ring

/-- Helper 5 (Large-modulus Fourier sum `Q₀ < q ≤ X` summed over dyadic shells). -/
private lemma cantor_l1_large_mod_sum_le {g₁ k X M R : ℕ} (hg₁ : 5 ≤ g₁) (hR1 : 1 ≤ R)
    (hX_le_gR : X ≤ g₁ ^ R)
    {D : Finset ℕ} (hD : ∀ d ∈ D, d < g₁) (hDne : D.Nonempty)
    {ε δ Cδ η β₂ c K₃ : ℝ} (hε_pos : 0 < ε) (hγ_lt : gammaD g₁ D < 1 / 2)
    (hδ_pos : 0 < δ) (hδ_le_gam : δ ≤ (1 - 2 * gammaD g₁ D) / 2) (hδ_le_eps : δ ≤ ε / 2)
    (hCδ_pos : 0 < Cδ) (hη_pos : 0 < η) (hβ₂_pos : 0 < β₂)
    (hβ₂_1 : β₂ ≤ ((1 - 2 * gammaD g₁ D) / 2) * Real.log (g₁ : ℝ) * η)
    (hβ₂_2 : β₂ ≤ ((1 - 2 * gammaD g₁ D) / 4) * Real.log (g₁ : ℝ))
    (hβ₂_3 : β₂ ≤ (ε / 2) * Real.log (g₁ : ℝ))
    (hc_le : c ≤ β₂ / 2) (hK₃_pos : 0 < K₃)
    (hK₃ : ∀ x : ℝ, 0 ≤ x → x ^ (2 * k + 2) * Real.exp (-(β₂ / 2) * x) ≤ K₃)
    (hM_gt : η * Real.sqrt (R : ℝ) - 1 < (M : ℝ))
    (hX_le_rpow : (X : ℝ) ≤ (g₁ : ℝ) ^ ((1 - gammaD g₁ D - ε) * (R : ℝ)))
    (htau_rpow : ∀ q : ℕ, 1 ≤ q → (tauK k q : ℝ) ≤ Cδ * (q : ℝ) ^ δ) :
    let γ := gammaD g₁ D
    let Q₀ : ℕ := g₁ ^ M
    let Qset := (Finset.Icc 2 X).filter (fun q => ¬ q ∣ smoothPart g₁ q)
    let F : ℕ → ℝ := fun q =>
      ∑ h ∈ (Finset.Ico 1 q).filter (fun h => Nat.Coprime h q),
        ‖cantorFourier g₁ D R ((h : ℝ) / (q : ℝ))‖
    let B_dyad : ℝ := Cδ * ((2 : ℝ) ^ δ) * (4 * (g₁ : ℝ) ^ γ + 2 * Real.pi * (g₁ : ℝ) ^ 3) *
      Real.exp (((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ))
    (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k *
        ∑ q ∈ Qset.filter (fun q => ¬ q ≤ Q₀), ((tauK k q : ℝ) / (q : ℝ)) * F q ≤
      (((1 + Real.log (g₁ : ℝ)) ^ k) * ((g₁ : ℝ) + 1) * B_dyad * K₃) * Real.exp (-c * Real.sqrt (R : ℝ)) := by
  intro γ Q₀ Qset F B_dyad
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  have hRge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hsqrt_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hRpos
  have hlog_g : 0 < Real.log (g₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < g₁))
  have hQ₀_pos : 1 ≤ Q₀ := Nat.one_le_pow M g₁ (by omega)
  set J : ℕ := R * g₁ + 1
  have hpow2 : g₁ ^ R < 2 ^ J := by
    have hg2 : g₁ ≤ 2 ^ g₁ := Nat.lt_two_pow_self.le
    calc g₁ ^ R ≤ (2 ^ g₁) ^ R := Nat.pow_le_pow_left hg2 R
      _ = 2 ^ (R * g₁) := by rw [← pow_mul, mul_comm]
      _ < 2 ^ J := Nat.pow_lt_pow_right (by norm_num) (by omega)
  let Jset := (Finset.range J).filter (fun j => 2 ^ j * Q₀ ≤ X)
  have hcover : Qset.filter (fun q => ¬ q ≤ Q₀) ⊆
      Jset.biUnion (fun j => Finset.Ioc (2 ^ j * Q₀) (2 * (2 ^ j * Q₀))) := by
    intro q hq
    simp only [Qset, Finset.mem_filter, Finset.mem_Icc] at hq
    have hq_gt : Q₀ < q := by omega
    have hq_leX : q ≤ X := hq.1.1.2
    set j := Nat.log 2 ((q - 1) / Q₀)
    have hdiv_pos : 1 ≤ (q - 1) / Q₀ := Nat.div_pos (by omega) hQ₀_pos
    have h2j_le : 2 ^ j ≤ (q - 1) / Q₀ := Nat.pow_log_le_self 2 (by omega)
    have hlt_2j1 : (q - 1) / Q₀ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hlo : 2 ^ j * Q₀ < q := by
      have h1 : 2 ^ j * Q₀ ≤ ((q - 1) / Q₀) * Q₀ := Nat.mul_le_mul_right Q₀ h2j_le
      have h2 : ((q - 1) / Q₀) * Q₀ ≤ q - 1 := Nat.div_mul_le_self (q - 1) Q₀
      omega
    have hhi : q ≤ 2 * (2 ^ j * Q₀) := by
      have h1 : q - 1 < 2 ^ (j + 1) * Q₀ := (Nat.div_lt_iff_lt_mul hQ₀_pos).1 hlt_2j1
      rw [pow_succ', mul_assoc] at h1; omega
    have hj_lt : j < J := by
      have h1 : 2 ^ j < 2 ^ J := by
        calc 2 ^ j ≤ 2 ^ j * Q₀ := Nat.le_mul_of_pos_right _ hQ₀_pos
          _ < q := hlo
          _ ≤ X := hq_leX
          _ ≤ g₁ ^ R := hX_le_gR
          _ < 2 ^ J := hpow2
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h1
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj_lt, by omega⟩,
      Finset.mem_Ioc.2 ⟨hlo, hhi⟩⟩
  have hdyad_sum : ∑ q ∈ Qset.filter (fun q => ¬ q ≤ Q₀), ((tauK k q : ℝ) / (q : ℝ)) * F q ≤
      ∑ j ∈ Jset, ∑ q ∈ Finset.Ioc (2 ^ j * Q₀) (2 * (2 ^ j * Q₀)),
        ((tauK k q : ℝ) / (q : ℝ)) * F q := by
    have hnn : ∀ q : ℕ, 0 ≤ ((tauK k q : ℝ) / (q : ℝ)) * F q := fun _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun q _ _ => hnn q)).trans ?_
    have hunion : ∀ s t : Finset ℕ,
        ∑ q ∈ s ∪ t, ((tauK k q : ℝ) / (q : ℝ)) * F q ≤
          (∑ q ∈ s, ((tauK k q : ℝ) / (q : ℝ)) * F q) + ∑ q ∈ t, ((tauK k q : ℝ) / (q : ℝ)) * F q := by
      intro s t
      have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun q => ((tauK k q : ℝ) / (q : ℝ)) * F q)
      have hi : 0 ≤ ∑ q ∈ s ∩ t, ((tauK k q : ℝ) / (q : ℝ)) * F q := Finset.sum_nonneg fun q _ => hnn q
      linarith
    induction Jset using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (hunion _ _).trans (add_le_add le_rfl ih)
  have hshell : ∀ j ∈ Jset,
      ∑ q ∈ Finset.Ioc (2 ^ j * Q₀) (2 * (2 ^ j * Q₀)), ((tauK k q : ℝ) / (q : ℝ)) * F q ≤
        B_dyad * Real.exp (-β₂ * Real.sqrt (R : ℝ)) := fun j hj =>
    cantor_l1_dyadic_shell_le hg₁ hR1 hD hDne hε_pos hγ_lt hδ_pos hδ_le_gam hδ_le_eps
      hCδ_pos hη_pos hβ₂_pos hβ₂_1 hβ₂_2 hβ₂_3 hM_gt
      (Nat.le_mul_of_pos_left Q₀ (pow_pos (by norm_num) j))
      ((by exact_mod_cast (Finset.mem_filter.1 hj).2 : ((2 ^ j * Q₀ : ℕ) : ℝ) ≤ (X : ℝ)).trans hX_le_rpow)
      htau_rpow
  have hcard_J : (Jset.card : ℝ) ≤ ((g₁ : ℝ) + 1) * (Real.sqrt (R : ℝ)) ^ 2 := by
    have h1 : Jset.card ≤ J := (Finset.card_filter_le _ _).trans (by simp)
    have h2 : (Jset.card : ℝ) ≤ (R : ℝ) * (g₁ : ℝ) + 1 := by exact_mod_cast h1
    rw [Real.sq_sqrt hRpos.le]; nlinarith
  have hpoly_sqrt : (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k ≤
      (1 + Real.log (g₁ : ℝ)) ^ k * (Real.sqrt (R : ℝ)) ^ (2 * k) := by
    have h1 : (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k ≤ (1 + Real.log (g₁ : ℝ)) ^ k * (R : ℝ) ^ k := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) (by nlinarith) k
    have hRk : (R : ℝ) ^ k = (Real.sqrt (R : ℝ)) ^ (2 * k) := by
      rw [pow_mul, Real.sq_sqrt hRpos.le]
    rwa [hRk] at h1
  have habsorb3 : (Real.sqrt (R : ℝ)) ^ (2 * k + 2) * Real.exp (-β₂ * Real.sqrt (R : ℝ)) ≤
      K₃ * Real.exp (-c * Real.sqrt (R : ℝ)) := by
    have hsp : Real.exp (-β₂ * Real.sqrt (R : ℝ)) =
        Real.exp (-(β₂ / 2) * Real.sqrt (R : ℝ)) * Real.exp (-(β₂ / 2) * Real.sqrt (R : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have htail : Real.exp (-(β₂ / 2) * Real.sqrt (R : ℝ)) ≤ Real.exp (-c * Real.sqrt (R : ℝ)) := by
      refine Real.exp_le_exp.2 ?_; nlinarith [hsqrt_pos, hc_le]
    rw [hsp, ← mul_assoc]
    exact mul_le_mul (hK₃ (Real.sqrt (R : ℝ)) hsqrt_pos.le) htail (Real.exp_pos _).le hK₃_pos.le
  calc (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k *
        ∑ q ∈ Qset.filter (fun q => ¬ q ≤ Q₀), ((tauK k q : ℝ) / (q : ℝ)) * F q
      ≤ (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k *
          ∑ j ∈ Jset, ∑ q ∈ Finset.Ioc (2 ^ j * Q₀) (2 * (2 ^ j * Q₀)),
            ((tauK k q : ℝ) / (q : ℝ)) * F q :=
        mul_le_mul_of_nonneg_left hdyad_sum (by positivity)
    _ ≤ (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k *
          ∑ _j ∈ Jset, (B_dyad * Real.exp (-β₂ * Real.sqrt (R : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshell) (by positivity)
    _ = (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k * (Jset.card : ℝ) *
          (B_dyad * Real.exp (-β₂ * Real.sqrt (R : ℝ))) := by simp [Finset.sum_const]; ring
    _ ≤ ((1 + Real.log (g₁ : ℝ)) ^ k * (Real.sqrt (R : ℝ)) ^ (2 * k)) *
          (((g₁ : ℝ) + 1) * (Real.sqrt (R : ℝ)) ^ 2) *
          (B_dyad * Real.exp (-β₂ * Real.sqrt (R : ℝ))) := by
        gcongr
    _ = (1 + Real.log (g₁ : ℝ)) ^ k * ((g₁ : ℝ) + 1) * B_dyad *
          ((Real.sqrt (R : ℝ)) ^ (2 * k + 2) * Real.exp (-β₂ * Real.sqrt (R : ℝ))) := by
        rw [pow_add]; ring
    _ ≤ (1 + Real.log (g₁ : ℝ)) ^ k * ((g₁ : ℝ) + 1) * B_dyad *
          (K₃ * Real.exp (-c * Real.sqrt (R : ℝ))) :=
        mul_le_mul_of_nonneg_left habsorb3 (by positivity)
    _ = (((1 + Real.log (g₁ : ℝ)) ^ k) * ((g₁ : ℝ) + 1) * B_dyad * K₃) * Real.exp (-c * Real.sqrt (R : ℝ)) := by ring

/-- Helper 6 (Finite small-`R` absorption): promotes a bound valid for `R ≥ R₀` to all `R ≥ 1`. -/
private lemma absorb_small_R {f g : ℕ → ℝ} {C_big : ℝ} {R₀ : ℕ}
    (hC_big_pos : 0 < C_big) (hf_nn : ∀ R, 0 ≤ f R) (hg_pos : ∀ R, 1 ≤ R → 0 < g R)
    (hbig : ∀ R, R₀ ≤ R → f R ≤ C_big * g R) :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 1 ≤ R → f R ≤ C * g R := by
  set C_small : ℝ := ∑ R ∈ Finset.Ico 1 R₀, f R / g R
  refine ⟨max C_big (C_small + 1), lt_of_lt_of_le hC_big_pos (le_max_left _ _), fun R hR1 => ?_⟩
  by_cases hRR₀ : R₀ ≤ R
  · exact (hbig R hRR₀).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg_pos R hR1).le)
  · push Not at hRR₀
    have hsingle : f R / g R ≤ C_small :=
      Finset.single_le_sum (fun m hm => div_nonneg (hf_nn m) (hg_pos m (Finset.mem_Ico.1 hm).1).le)
        (Finset.mem_Ico.2 ⟨hR1, hRR₀⟩)
    have hle : f R ≤ C_small * g R := (div_le_iff₀ (hg_pos R hR1)).1 hsingle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) (hg_pos R hR1).le)

/-- **Main Theorem (`D14` `\label{lem:cantor_l1_level}`, `eq:cantor_level_unif`)**:
Uniform-in-Shift Scale-Truncated `L¹` Large-Sieve Level of Distribution on Missing-Digit
Cantor Sets `𝒜_D(R)`.

For any base `g₁ ≥ 5`, missing digit `b₀ < g₁`, `D = {0, ..., g₁ - 1} \ {b₀}` with
`γ_D < 1 / 2`, `r ≥ 2`, and `ε ∈ (0, 1 / 2 - γ_D)`, setting `θ_D := 1 - γ_D - ε`,
there exist `c > 0` and `C > 0` (depending only on `g₁, D, r, ε`) such that for all `R ≥ 1`:
`∑_{1 ≤ d ≤ g₁^{θ_D R}} τ_{r-1}(d) * sup_{a ∈ ℤ} |#{n ∈ 𝒜_D(R) : n ≡ a (mod d)} - (ρ_D(d; a) / d) * |D|^R|
  ≤ C * |D|^R * exp(-c * √R)`. -/
theorem lem_cantor_l1_level {g₁ b₀ r : ℕ} (hg₁ : 5 ≤ g₁) (hb₀ : b₀ < g₁) (hr : 2 ≤ r)
    (hgamma : gammaD g₁ ((Finset.range g₁).erase b₀) < 1 / 2)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2 - gammaD g₁ ((Finset.range g₁).erase b₀)) :
    let D := (Finset.range g₁).erase b₀
    let θD := 1 - gammaD g₁ D - ε
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
      ∑ d ∈ Finset.Icc 1 (Nat.floor ((g₁ : ℝ) ^ (θD * (R : ℝ)))),
        (tauK (r - 1) d : ℝ) *
          (⨆ a : ℤ,
            |(((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
              (rhoD g₁ D d a / (d : ℝ)) * ((D.card : ℝ) ^ R)|) ≤
        C * ((D.card : ℝ) ^ R) * Real.exp (-c * Real.sqrt (R : ℝ)) := by
  intro D θD
  have hD : ∀ d ∈ D, d < g₁ := fun d hd => Finset.mem_range.1 (Finset.mem_of_mem_erase hd)
  have hDcard : D.card = g₁ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 hb₀), Finset.card_range]
  have hDne : D.Nonempty := Finset.card_pos.1 (by omega)
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hDne.card_pos
  have hg1_pos : (0 : ℝ) < (g₁ : ℝ) := by positivity
  have hg1_ge2 : (2 : ℝ) ≤ (g₁ : ℝ) := by exact_mod_cast (by omega : 2 ≤ g₁)
  have hlog_g : 0 < Real.log (g₁ : ℝ) := Real.log_pos (by linarith)
  set k : ℕ := r - 1
  have hk : 1 ≤ k := by omega
  set γ : ℝ := gammaD g₁ D
  have hγ_nn : 0 ≤ γ := gammaD_nonneg (by omega) hDne
  have hγ_lt : γ < 1 / 2 := hgamma
  have hθ_pos : 1 / 2 < θD := by dsimp [θD]; linarith
  have hθ_lt1 : θD < 1 := by dsimp [θD]; linarith
  have hlog85 : 0 < Real.log ((8 : ℝ) / 5) := Real.log_pos (by norm_num)
  set δ : ℝ := min ((1 - 2 * γ) / 2) (min (ε / 2) (Real.log ((8 : ℝ) / 5) / (2 * Real.log (g₁ : ℝ))))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by positivity))
  have hδ_le_gam : δ ≤ (1 - 2 * γ) / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_log : δ ≤ Real.log ((8 : ℝ) / 5) / (2 * Real.log (g₁ : ℝ)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hδ_le_half : δ ≤ 1 / 2 := by linarith
  obtain ⟨Cδ, hCδ_pos, htau_rpow⟩ := tauK_le_rpow hk hδ_pos
  set c₀ : ℝ := 1 / ((D.card : ℝ) * (g₁ : ℝ) ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity
  set η : ℝ := min (1 / 2) (Real.sqrt (c₀ / (8 * Real.log (g₁ : ℝ))))
  have hη_pos : 0 < η := lt_min (by norm_num) (Real.sqrt_pos.2 (by positivity))
  have hη_sq : η ^ 2 ≤ c₀ / (8 * Real.log (g₁ : ℝ)) := by
    have h1 : η ≤ Real.sqrt (c₀ / (8 * Real.log (g₁ : ℝ))) := min_le_right _ _
    calc η ^ 2 ≤ (Real.sqrt (c₀ / (8 * Real.log (g₁ : ℝ)))) ^ 2 :=
          pow_le_pow_left₀ hη_pos.le h1 2
      _ = c₀ / (8 * Real.log (g₁ : ℝ)) := Real.sq_sqrt (by positivity)
  set α₁ : ℝ := Real.log ((8 : ℝ) / 5) / 4
  have hα₁_pos : 0 < α₁ := by positivity
  set β₁ : ℝ := c₀ / (4 * η)
  have hβ₁_pos : 0 < β₁ := by positivity
  have hη_beat : (3 / 2) * Real.log (g₁ : ℝ) * η ≤ β₁ := by
    dsimp [β₁]; rw [le_div_iff₀ (by positivity)]
    have h1 : (3 / 2) * Real.log (g₁ : ℝ) * η * (4 * η) = 6 * Real.log (g₁ : ℝ) * η ^ 2 := by ring
    rw [h1]
    have h2 : 6 * Real.log (g₁ : ℝ) * η ^ 2 ≤ 6 * Real.log (g₁ : ℝ) * (c₀ / (8 * Real.log (g₁ : ℝ))) :=
      mul_le_mul_of_nonneg_left hη_sq (by positivity)
    have h3 : 6 * Real.log (g₁ : ℝ) * (c₀ / (8 * Real.log (g₁ : ℝ))) = (3 / 4) * c₀ := by
      field_simp [hlog_g.ne']; ring
    linarith
  set β₂ : ℝ := min (((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ) * η)
    (min (((1 - 2 * γ) / 4) * Real.log (g₁ : ℝ)) ((ε / 2) * Real.log (g₁ : ℝ)))
  have hβ₂_pos : 0 < β₂ :=
    lt_min (mul_pos (mul_pos (by linarith) hlog_g) hη_pos)
      (lt_min (mul_pos (by linarith) hlog_g) (mul_pos (by positivity) hlog_g))
  set c : ℝ := min α₁ (min (β₁ / 2) (β₂ / 2))
  have hc_pos : 0 < c := lt_min hα₁_pos (lt_min (by positivity) (by positivity))
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := pow_mul_exp_neg_le hα₁_pos (g₁ + 1 + k)
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := pow_mul_exp_neg_le (show 0 < β₁ / 2 by positivity) (2 * k)
  obtain ⟨K₃, hK₃_pos, hK₃⟩ := pow_mul_exp_neg_le (show 0 < β₂ / 2 by positivity) (2 * k + 2)
  set R₀ : ℕ := Nat.ceil (1 / η ^ 2) + 1
  have hR₀_pos : 1 ≤ R₀ := by omega
  set A₁ : ℝ := Cδ * (((g₁ : ℝ) + 1) ^ (g₁ + 1)) * ((1 + Real.log (g₁ : ℝ)) ^ k) * K₁
  set A₂ : ℝ := ((1 + Real.log (g₁ : ℝ)) ^ k) * Cδ * Real.exp c₀ * K₂
  set B_dyad : ℝ := Cδ * ((2 : ℝ) ^ δ) * (4 * (g₁ : ℝ) ^ γ + 2 * Real.pi * (g₁ : ℝ) ^ 3) *
    Real.exp (((1 - 2 * γ) / 2) * Real.log (g₁ : ℝ))
  set A₃ : ℝ := ((1 + Real.log (g₁ : ℝ)) ^ k) * ((g₁ : ℝ) + 1) * B_dyad * K₃
  set C_big : ℝ := A₁ + A₂ + A₃
  have hC_big_pos : 0 < C_big := by
    have hA1 : 0 < A₁ := by positivity
    have hA2 : 0 < A₂ := by positivity
    have hB : 0 < B_dyad := by positivity
    have hA3 : 0 < A₃ := by positivity
    linarith
  have hbig : ∀ R : ℕ, R₀ ≤ R →
      ∑ d ∈ Finset.Icc 1 (Nat.floor ((g₁ : ℝ) ^ (θD * (R : ℝ)))),
        (tauK k d : ℝ) *
          (⨆ a : ℤ,
            |(((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
              (rhoD g₁ D d a / (d : ℝ)) * ((D.card : ℝ) ^ R)|) ≤
        C_big * ((D.card : ℝ) ^ R) * Real.exp (-c * Real.sqrt (R : ℝ)) := by
    intro R hRR₀
    have hR1 : 1 ≤ R := hR₀_pos.trans hRR₀
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
    have hsqrt_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hRpos
    have hη_sqrt : 1 ≤ η * Real.sqrt (R : ℝ) := by
      have h1 : 1 / η ^ 2 ≤ (R : ℝ) := by
        have h2 : (Nat.ceil (1 / η ^ 2) : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / η ^ 2) ≤ R)
        exact (Nat.le_ceil _).trans h2
      have h3 : 1 ≤ η ^ 2 * (R : ℝ) := by
        rwa [div_le_iff₀ (pow_pos hη_pos 2), mul_comm] at h1
      have h4 : (1 : ℝ) ^ 2 ≤ (η * Real.sqrt (R : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hRpos.le]; linarith
      nlinarith [mul_pos hη_pos hsqrt_pos]
    set X : ℕ := Nat.floor ((g₁ : ℝ) ^ (θD * (R : ℝ)))
    have hX_le_rpow : (X : ℝ) ≤ (g₁ : ℝ) ^ (θD * (R : ℝ)) :=
      Nat.floor_le (Real.rpow_nonneg hg1_pos.le _)
    have hX_le_gR : X ≤ g₁ ^ R := by
      have h1 : (g₁ : ℝ) ^ (θD * (R : ℝ)) ≤ (g₁ : ℝ) ^ (R : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
      rw [Real.rpow_natCast] at h1
      exact_mod_cast hX_le_rpow.trans h1
    have hX_pos : 1 ≤ X := (Nat.one_le_floor_iff _).2 (Real.one_le_rpow (by linarith) (by nlinarith))
    have hharm_X : ∑ v ∈ Finset.Icc 1 X, (tauK k v : ℝ) / (v : ℝ) ≤
        (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k := by
      have h1 := sum_tauK_div_le hk X
      have h2 := harmonic_le_one_add_log hX_pos
      have hlogX : Real.log (X : ℝ) ≤ Real.log (g₁ : ℝ) * (R : ℝ) := by
        have h3 : Real.log (X : ℝ) ≤ Real.log ((g₁ : ℝ) ^ R) :=
          Real.log_le_log (by exact_mod_cast hX_pos) (by exact_mod_cast hX_le_gR)
        rw [Real.log_pow] at h3; linarith
      exact h1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (by linarith) k)
    let F : ℕ → ℝ := fun q =>
      ∑ h ∈ (Finset.Ico 1 q).filter (fun h => Nat.Coprime h q),
        ‖cantorFourier g₁ D R ((h : ℝ) / (q : ℝ))‖
    have hsplit : ∑ d ∈ Finset.Icc 1 X, (tauK k d : ℝ) *
        (⨆ a : ℤ,
          |(((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
            (rhoD g₁ D d a / (d : ℝ)) * ((D.card : ℝ) ^ R)|) ≤
        (∑ d ∈ Finset.Icc 1 X, (tauK k d : ℝ) *
          (if R < smoothExp g₁ d then ((5 : ℝ) / 8) ^ R * ((D.card : ℝ) ^ R) / (coprimePart g₁ d : ℝ) else 0)) +
        ((D.card : ℝ) ^ R) *
          ∑ d ∈ Finset.Icc 1 X, ((tauK k d : ℝ) / (d : ℝ)) *
            ∑ q ∈ d.divisors.filter (fun q => ¬ q ∣ smoothPart g₁ d), F q := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun d hd => ?_
      have hsup : (⨆ a : ℤ,
          |(((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
            (rhoD g₁ D d a / (d : ℝ)) * ((D.card : ℝ) ^ R)|) ≤
          (if R < smoothExp g₁ d then ((5 : ℝ) / 8) ^ R * ((D.card : ℝ) ^ R) / (coprimePart g₁ d : ℝ) else 0) +
            (((D.card : ℝ) ^ R) / (d : ℝ)) *
              ∑ q ∈ d.divisors.filter (fun q => ¬ q ∣ smoothPart g₁ d), F q :=
        ciSup_le fun a => cantor_mod_error_le_fourier hg₁ hD hDcard (Finset.mem_Icc.1 hd).1 a
      have h1 := mul_le_mul_of_nonneg_left hsup (Nat.cast_nonneg (tauK k d))
      rw [mul_add] at h1
      have h2 : (tauK k d : ℝ) * ((((D.card : ℝ) ^ R) / (d : ℝ)) *
          ∑ q ∈ d.divisors.filter (fun q => ¬ q ∣ smoothPart g₁ d), F q) =
          ((D.card : ℝ) ^ R) * (((tauK k d : ℝ) / (d : ℝ)) *
            ∑ q ∈ d.divisors.filter (fun q => ¬ q ∣ smoothPart g₁ d), F q) := by ring
      linarith
    have hc1 : c ≤ α₁ := min_le_left _ _
    have hc2 : c ≤ β₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hc3 : c ≤ β₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hS1 := cantor_l1_smooth_tail_le hg₁ hk hR1 hX_pos hX_le_gR (D := D) hδ_pos hCδ_pos rfl
      hδ_le_log hc1 hK₁_pos hK₁ htau_rpow hharm_X
    have hswap := cantor_l1_fourier_swap_le hk F (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hharm_X
    set M : ℕ := Nat.floor (η * Real.sqrt (R : ℝ))
    have hM_gt : η * Real.sqrt (R : ℝ) - 1 < (M : ℝ) := by
      have := Nat.lt_floor_add_one (η * Real.sqrt (R : ℝ)); linarith
    set Q₀ : ℕ := g₁ ^ M
    let Qset := (Finset.Icc 2 X).filter (fun q => ¬ q ∣ smoothPart g₁ q)
    have hQsplit : ∑ q ∈ Qset, ((tauK k q : ℝ) / (q : ℝ)) * F q =
        (∑ q ∈ Qset.filter (· ≤ Q₀), ((tauK k q : ℝ) / (q : ℝ)) * F q) +
        (∑ q ∈ Qset.filter (fun q => ¬ q ≤ Q₀), ((tauK k q : ℝ) / (q : ℝ)) * F q) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hS2a := cantor_l1_small_mod_sum_le hg₁ hb₀ hR1 hδ_pos hδ_le_half hCδ_pos hη_pos hη_sqrt
      hK₂_pos htau_rpow hη_beat hc2 hK₂ (X := X)
    have hS2b := cantor_l1_large_mod_sum_le hg₁ hR1 hX_le_gR hD hDne hε_pos hγ_lt hδ_pos hδ_le_gam
      hδ_le_eps hCδ_pos hη_pos hβ₂_pos (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) hc3
      hK₃_pos hK₃ hM_gt hX_le_rpow htau_rpow
    have hS2 : ((D.card : ℝ) ^ R) *
          ∑ d ∈ Finset.Icc 1 X, ((tauK k d : ℝ) / (d : ℝ)) *
            ∑ q ∈ d.divisors.filter (fun q => ¬ q ∣ smoothPart g₁ d), F q ≤
        (A₂ + A₃) * ((D.card : ℝ) ^ R) * Real.exp (-c * Real.sqrt (R : ℝ)) := by
      calc ((D.card : ℝ) ^ R) *
            ∑ d ∈ Finset.Icc 1 X, ((tauK k d : ℝ) / (d : ℝ)) *
              ∑ q ∈ d.divisors.filter (fun q => ¬ q ∣ smoothPart g₁ d), F q
          ≤ ((D.card : ℝ) ^ R) * ((1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k *
              ∑ q ∈ Qset, ((tauK k q : ℝ) / (q : ℝ)) * F q) :=
            mul_le_mul_of_nonneg_left hswap (by positivity)
        _ = ((D.card : ℝ) ^ R) *
              ((1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k *
                ∑ q ∈ Qset.filter (· ≤ Q₀), ((tauK k q : ℝ) / (q : ℝ)) * F q +
               (1 + Real.log (g₁ : ℝ) * (R : ℝ)) ^ k *
                ∑ q ∈ Qset.filter (fun q => ¬ q ≤ Q₀), ((tauK k q : ℝ) / (q : ℝ)) * F q) := by
            rw [hQsplit, mul_add]
        _ ≤ ((D.card : ℝ) ^ R) * (A₂ * Real.exp (-c * Real.sqrt (R : ℝ)) + A₃ * Real.exp (-c * Real.sqrt (R : ℝ))) :=
            mul_le_mul_of_nonneg_left (add_le_add hS2a hS2b) (by positivity)
        _ = (A₂ + A₃) * ((D.card : ℝ) ^ R) * Real.exp (-c * Real.sqrt (R : ℝ)) := by ring
    calc ∑ d ∈ Finset.Icc 1 X, (tauK k d : ℝ) *
          (⨆ a : ℤ,
            |(((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
              (rhoD g₁ D d a / (d : ℝ)) * ((D.card : ℝ) ^ R)|)
        ≤ A₁ * ((D.card : ℝ) ^ R) * Real.exp (-c * Real.sqrt (R : ℝ)) +
            (A₂ + A₃) * ((D.card : ℝ) ^ R) * Real.exp (-c * Real.sqrt (R : ℝ)) :=
          hsplit.trans (add_le_add hS1 hS2)
      _ = C_big * ((D.card : ℝ) ^ R) * Real.exp (-c * Real.sqrt (R : ℝ)) := by
          dsimp [C_big]; ring
  obtain ⟨C, hC_pos, hC_all⟩ := absorb_small_R
    (f := fun R => ∑ d ∈ Finset.Icc 1 (Nat.floor ((g₁ : ℝ) ^ (θD * (R : ℝ)))),
      (tauK k d : ℝ) *
        (⨆ a : ℤ,
          |(((cantorSet g₁ D R).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
            (rhoD g₁ D d a / (d : ℝ)) * ((D.card : ℝ) ^ R)|))
    (g := fun R => ((D.card : ℝ) ^ R) * Real.exp (-c * Real.sqrt (R : ℝ)))
    hC_big_pos
    (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.iSup_nonneg fun _ => abs_nonneg _))
    (fun _ _ => by positivity)
    (fun R hR => by simpa only [mul_assoc] using hbig R hR)
  exact ⟨c, C, hc_pos, hC_pos, fun R hR => by simpa only [mul_assoc] using hC_all R hR⟩

end DigitSums.D14CantorL1Level

#print axioms DigitSums.D14CantorL1Level.tauK_mul_le
#print axioms DigitSums.D14CantorL1Level.tauK_le_rpow
#print axioms DigitSums.D14CantorL1Level.cantor_mod_error_le_fourier
#print axioms DigitSums.D14CantorL1Level.cantor_fourier_small_mod
#print axioms DigitSums.D14CantorL1Level.sobolev_gallagher_well_spaced
#print axioms DigitSums.D14CantorL1Level.farey_sum_cantorFourier_le
#print axioms DigitSums.D14CantorL1Level.lem_cantor_l1_level
