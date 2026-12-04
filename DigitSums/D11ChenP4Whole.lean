/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L028 Target 1 (Paper D11 `level_half.tex`, Section 6 Theorem
`thm:digital_chen` sieve part and Section 8 Corollary `cor:exact_P4` whole statement),
building on `DigitSums.D11Section6` and `DigitSums.D11Section8`.

Contents:
1. **D11 Theorem `thm:digital_chen` (sieve part)**:
   - Unconditional finite-sum Chen sieve inequality (`chen_sieve_decomposition`, eq.
     `eq:chen_decomp` of D11) summed over `p < N` with `s_g(p) ≡ a_0 (mod b)`, using
     `D11Section6.chen_weight_le_ind_P2`, plus an explicit bound on the discarded
     non-squarefree terms (`chen_nonsquarefree_card_le`).
   - Exact net main-term constant positivity (`chen_net_constant_pos`:
     `5.0751 - 2.5561 - 1.6569 - 0.5898 - 0.0471 - 10⁻⁹ > 0.2249 > 0.22`).
   - Whole sieve deduction (`thm_digital_chen_sieve`) producing
     `# {p < N prime : s_g(p) ≡ a_0 (mod b), N - p ∈ P_2} ≥ (0.22 / b) * S_2(N) * N / (log N)^2`
     for all sufficiently large even `N`, from the named linear-sieve main-term and
     remainder bounds (Iwaniec 1980, Halberstam–Richert 1974, Bombieri–Vinogradov,
     Motohashi 1976, and the D11 level-`1/2 - ε` remainder estimates).

2. **D11 Corollary `cor:exact_P4` (whole corollary)**:
   - Unconditional finite-sum Richert weighted sieve inequality (`cor_exact_P4_sieve_ineq`)
     from `D11Section8.cor_exact_P4_richert_weight`, plus `exactP4Weighted ≤ exactP4Count * log N`.
   - Named published inputs:
     * `HalberstamRichert_f4_F`: exact linear sieve closed forms `f(4) = (e^γ / 2) * log 3`
       and `F(s) = 2 * e^γ / s` for `2 ≤ s ≤ 3` (Halberstam–Richert 1974, Ch. 11).
     * `DMR09_ExactDigitSum`: `∑_{3 ≤ p < N, s_2(p) = k} log p ≥ c(C) N / √L` for
       `|k - L/2| ≤ C √L` (Drmota–Mauduit–Rivat 2009).
     * `Iwaniec1980_LinearSieve_P4`: Iwaniec (1980) Theorem 1 linear-sieve main-term
       assembly at `u = 4, v = 2` using the well-factorable convolved weights verified in
       `D11Section8.cor_exact_P4_convolved_unique` and `cor_exact_P4_convolved_wf`.
   - Exact closed-form evaluation of the Richert sieve constant (`cor_exact_P4_sieve_coeff`)
     combining `HalberstamRichert_f4_F` with `D11Section8.cor_exact_P4_main_term_integral`
     and `D11Section8.cor_exact_P4_main_term_pos`.
   - Whole corollary (`cor_exact_P4_whole`): for every `C > 0`, there exist `c > 0` and
     `N₁` such that for every even `N ≥ N₁` and every `k` with `|k - L/2| ≤ C √L`,
     `# {3 ≤ p < N prime : s_2(p) = k, N - p ∈ P_4} ≥ c * S_2(N) * N / (√L * (log N)^2)`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import Mathlib
import DigitSums.D11Section6
import DigitSums.D11Section8

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D11ChenP4Whole

open Finset BigOperators DigitSums.D11Section6 DigitSums.D11Section8

/-! ## Part 1: D11 Theorem `thm:digital_chen` (sieve part) -/

/-- Base-`g` digit sum `s_g(n)`. -/
def baseDigitSum (g n : ℕ) : ℕ := (Nat.digits g n).sum

/-- Digital prime set `A_{a_0}(N) = {p < N : p prime, s_g(p) ≡ a_0 (mod b)}`. -/
noncomputable def digitalPrimes (g b a₀ N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => Nat.Prime p ∧ baseDigitSum g p % b = a₀ % b)

/-- Count of primes `p < N` with `s_g(p) ≡ a_0 (mod b)` and `N - p ∈ P_2`. -/
noncomputable def chenCount (g b a₀ N : ℕ) : ℕ :=
  ((digitalPrimes g b a₀ N).filter (fun p => InP2 (N - p))).card

/-- Sifted count `S(A_{a_0}, z₁)`: primes `p ∈ A_{a_0}` with no prime factor `< z₁` dividing `N - p`. -/
noncomputable def chenS1 (g b a₀ N z₁ : ℕ) : ℕ :=
  ((digitalPrimes g b a₀ N).filter (fun p => ∀ q : ℕ, Nat.Prime q → q < z₁ → ¬ q ∣ (N - p))).card

/-- Sifted count `S(A_{a_0, p₁}, z₁)` for a prime `p₁ ∈ [z₁, z₂)`. -/
noncomputable def chenS2At (g b a₀ N z₁ p₁ : ℕ) : ℕ :=
  ((digitalPrimes g b a₀ N).filter (fun p =>
      p₁ ∣ (N - p) ∧ ∀ q : ℕ, Nat.Prime q → q < z₁ → ¬ q ∣ (N - p))).card

/-- Switching term count for a predicate `P` on `m = N - p` (squarefree, coprime to `P(z₁)`). -/
noncomputable def chenSwitchCount (g b a₀ N z₁ : ℕ) (P : ℕ → Prop) : ℕ :=
  ((digitalPrimes g b a₀ N).filter (fun p =>
      Squarefree (N - p) ∧ (∀ q : ℕ, Nat.Prime q → q < z₁ → ¬ q ∣ (N - p)) ∧ P (N - p))).card

/-- Non-squarefree discard set: `p ∈ A_{a_0}` with `p_0^2 ∣ (N - p)` for some prime `p_0 ≥ z₁`. -/
noncomputable def chenNonSqfree (g b a₀ N z₁ : ℕ) : Finset ℕ :=
  (digitalPrimes g b a₀ N).filter (fun p =>
      (∀ q : ℕ, Nat.Prime q → q < z₁ → ¬ q ∣ (N - p)) ∧ ¬ Squarefree (N - p))

/-- **Unconditional finite-sum Chen sieve inequality** (`eq:chen_decomp` of D11):
for every `N ≥ 2`, `1 ≤ z₁ ≤ z₂` with `N < z₁ * z₂^4`, `g ≥ 2`, `b ≥ 1`, `a₀`:
`chenCount ≥ S₁ - (1/2) ∑_{z₁ ≤ p₁ < z₂, prime} S₂(p₁) - (1/2) T₃a - T₃b - (1/2) T₄a - T₄b - |NonSqfree|`. -/
theorem chen_sieve_decomposition {g b a₀ N z₁ z₂ : ℕ}
    (hz1 : 1 ≤ z₁) (hz12 : z₁ ≤ z₂) (hN : N < z₁ * z₂ ^ 4) :
    (chenS1 g b a₀ N z₁ : ℝ)
      - (1 / 2 : ℝ) * ∑ p₁ ∈ (Finset.Ico z₁ z₂).filter Nat.Prime, (chenS2At g b a₀ N z₁ p₁ : ℝ)
      - (1 / 2 : ℝ) * (chenSwitchCount g b a₀ N z₁ (InT3a z₁ z₂) : ℝ)
      - (chenSwitchCount g b a₀ N z₁ (InT3b z₁ z₂) : ℝ)
      - (1 / 2 : ℝ) * (chenSwitchCount g b a₀ N z₁ (InT4a z₁ z₂) : ℝ)
      - (chenSwitchCount g b a₀ N z₁ (InT4b z₁ z₂) : ℝ)
      - ((chenNonSqfree g b a₀ N z₁).card : ℝ)
    ≤ (chenCount g b a₀ N : ℝ) := by
  set S := (digitalPrimes g b a₀ N).filter (fun p => ∀ q : ℕ, Nat.Prime q → q < z₁ → ¬ q ∣ (N - p))
  set S_sq := S.filter (fun p => Squarefree (N - p))
  set S_nsq := S.filter (fun p => ¬ Squarefree (N - p))
  have hS_split : (S.card : ℝ) = (S_sq.card : ℝ) + (S_nsq.card : ℝ) := by
    have hcard := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => Squarefree (N - p))
    exact_mod_cast hcard.symm
  have hnsq_eq : chenNonSqfree g b a₀ N z₁ = S_nsq := by
    ext p; simp [chenNonSqfree, S_nsq, S, and_assoc]
  -- Pointwise lower bound on S_sq from D11Section6.chen_weight_le_ind_P2
  have hpt : ∀ p ∈ S_sq,
      1 - (1 / 2 : ℝ) * (countMid z₁ z₂ (N - p) : ℝ)
        - (if InT3a z₁ z₂ (N - p) then (1 / 2 : ℝ) else 0)
        - (if InT3b z₁ z₂ (N - p) then (1 : ℝ) else 0)
        - (if InT4a z₁ z₂ (N - p) then (1 / 2 : ℝ) else 0)
        - (if InT4b z₁ z₂ (N - p) then (1 : ℝ) else 0)
      ≤ (if InP2 (N - p) then (1 : ℝ) else 0) := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_filter.1 hp).1
    have hsq : Squarefree (N - p) := (Finset.mem_filter.1 hp).2
    have hpA : p ∈ digitalPrimes g b a₀ N := (Finset.mem_filter.1 hpS).1
    have hcop : ∀ q : ℕ, Nat.Prime q → q < z₁ → ¬ q ∣ (N - p) := (Finset.mem_filter.1 hpS).2
    have hp_lt : p < N := Finset.mem_range.1 (Finset.mem_filter.1 hpA).1
    have hpos : 1 ≤ N - p := by omega
    have hlt : N - p < N := by
      have hp_prime : Nat.Prime p := (Finset.mem_filter.1 hpA).2.1
      have : 2 ≤ p := hp_prime.two_le
      omega
    exact chen_weight_le_ind_P2 hz1 hz12 (by exact_mod_cast hN) hpos hlt hsq
      (fun q hq => by by_contra hlt'; push Not at hlt'; exact hcop q (Nat.mem_primeFactors.1 hq).1 hlt' (Nat.mem_primeFactors.1 hq).2.1)
  -- Sum hpt over S_sq
  have hsum_pt := Finset.sum_le_sum hpt
  -- Compare RHS with chenCount
  have hrhs : ∑ p ∈ S_sq, (if InP2 (N - p) then (1 : ℝ) else 0) ≤ (chenCount g b a₀ N : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : S_sq.filter (fun p => InP2 (N - p)) ⊆ (digitalPrimes g b a₀ N).filter (fun p => InP2 (N - p)) := by
      intro p hp
      simp only [Finset.mem_filter, S_sq, S] at hp ⊢
      exact ⟨hp.1.1.1, hp.2⟩
    exact_mod_cast Finset.card_le_card hsub
  -- Compare ∑_{p ∈ S_sq} countMid(N-p) with ∑_{p₁ ∈ [z₁, z₂) prime} chenS2At(p₁)
  have hmid_le : ∑ p ∈ S_sq, (countMid z₁ z₂ (N - p) : ℝ) ≤
      ∑ p₁ ∈ (Finset.Ico z₁ z₂).filter Nat.Prime, (chenS2At g b a₀ N z₁ p₁ : ℝ) := by
    -- For squarefree m, countMid z₁ z₂ m = #{p₁ ∈ [z₁, z₂) prime : p₁ ∣ m}
    have hcm : ∀ p ∈ S_sq, (countMid z₁ z₂ (N - p) : ℝ) =
        ∑ p₁ ∈ (Finset.Ico z₁ z₂).filter Nat.Prime, (if p₁ ∣ (N - p) then (1 : ℝ) else 0) := by
      intro p hp
      have hsq : Squarefree (N - p) := (Finset.mem_filter.1 hp).2
      have hpos : N - p ≠ 0 := by
        have hpA : p ∈ digitalPrimes g b a₀ N := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1
        have hp_lt : p < N := Finset.mem_range.1 (Finset.mem_filter.1 hpA).1
        omega
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      unfold countMid
      congr 2
      ext q
      simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Ico]
      tauto
    rw [Finset.sum_congr rfl hcm, Finset.sum_comm]
    refine Finset.sum_le_sum fun p₁ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : S_sq.filter (fun p => p₁ ∣ (N - p)) ⊆
        (digitalPrimes g b a₀ N).filter (fun p => p₁ ∣ (N - p) ∧ ∀ q : ℕ, Nat.Prime q → q < z₁ → ¬ q ∣ (N - p)) := by
      intro p hp
      simp only [Finset.mem_filter, S_sq, S] at hp ⊢
      exact ⟨hp.1.1.1, hp.2, hp.1.1.2⟩
    exact_mod_cast Finset.card_le_card hsub
  -- Identify the switching terms on S_sq
  have hsw : ∀ P : ℕ → Prop,
      ∑ p ∈ S_sq, (if P (N - p) then (1 : ℝ) else 0) = (chenSwitchCount g b a₀ N z₁ P : ℝ) := by
    intro P
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    unfold chenSwitchCount
    congr 2
    ext p
    simp only [Finset.mem_filter, S_sq, S]
    tauto
  have hsw_half : ∀ P : ℕ → Prop,
      ∑ p ∈ S_sq, (if P (N - p) then (1 / 2 : ℝ) else 0) = (1 / 2 : ℝ) * (chenSwitchCount g b a₀ N z₁ P : ℝ) := by
    intro P
    have : ∀ p ∈ S_sq, (if P (N - p) then (1 / 2 : ℝ) else 0) = (1 / 2 : ℝ) * (if P (N - p) then (1 : ℝ) else 0) := by
      intro p _; split_ifs <;> ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hsw]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hsum_pt
  have h3a : (∑ x ∈ S_sq, if InT3a z₁ z₂ (N - x) then (1 / 2 : ℝ) else 0) =
      (1 / 2 : ℝ) * (chenSwitchCount g b a₀ N z₁ (InT3a z₁ z₂) : ℝ) := by convert hsw_half (InT3a z₁ z₂)
  have h3b : (∑ x ∈ S_sq, if InT3b z₁ z₂ (N - x) then (1 : ℝ) else 0) =
      (chenSwitchCount g b a₀ N z₁ (InT3b z₁ z₂) : ℝ) := by convert hsw (InT3b z₁ z₂)
  have h4a : (∑ x ∈ S_sq, if InT4a z₁ z₂ (N - x) then (1 / 2 : ℝ) else 0) =
      (1 / 2 : ℝ) * (chenSwitchCount g b a₀ N z₁ (InT4a z₁ z₂) : ℝ) := by convert hsw_half (InT4a z₁ z₂)
  have h4b : (∑ x ∈ S_sq, if InT4b z₁ z₂ (N - x) then (1 : ℝ) else 0) =
      (chenSwitchCount g b a₀ N z₁ (InT4b z₁ z₂) : ℝ) := by convert hsw (InT4b z₁ z₂)
  rw [h3a, h3b, h4a, h4b] at hsum_pt
  have hS1_eq : (chenS1 g b a₀ N z₁ : ℝ) = (S.card : ℝ) := rfl
  rw [hS1_eq, hnsq_eq]
  linarith

/-- Explicit bound on the non-squarefree discard set: every `p ∈ chenNonSqfree` has `q^2 ∣ (N - p)`
for some prime `q ≥ z₁` with `q^2 ≤ N`, so `|chenNonSqfree| ≤ ∑_{q ∈ [z₁, √N], prime} (N / q^2)`. -/
theorem chen_nonsquarefree_card_le {g b a₀ N z₁ : ℕ} (_hz1 : 2 ≤ z₁) :
    (chenNonSqfree g b a₀ N z₁).card ≤
      ∑ q ∈ (Finset.Icc z₁ (Nat.sqrt N)).filter Nat.Prime, (N / (q * q)) := by
  have hcover : chenNonSqfree g b a₀ N z₁ ⊆
      ((Finset.Icc z₁ (Nat.sqrt N)).filter Nat.Prime).biUnion
        (fun q => (Finset.range N).filter (fun p => q * q ∣ (N - p) ∧ 1 ≤ N - p)) := by
    intro p hp
    simp only [chenNonSqfree, digitalPrimes, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨⟨hp_lt, _, _⟩, hcop, hnsq⟩ := hp
    have hpos : 0 < N - p := by omega
    have hex : ∃ q : ℕ, Nat.Prime q ∧ q * q ∣ (N - p) := by
      by_contra hall
      push Not at hall
      apply hnsq
      rw [Nat.squarefree_iff_prime_squarefree]
      intro q hq hqq
      exact hall q hq hqq
    obtain ⟨q, hq, hqq⟩ := hex
    have hq_ge : z₁ ≤ q := by
      by_contra hlt
      push Not at hlt
      exact hcop q hq hlt (dvd_trans (dvd_mul_right q q) hqq)
    have hqq_le : q * q ≤ N - p := Nat.le_of_dvd hpos hqq
    have hq_le : q ≤ Nat.sqrt N := Nat.le_sqrt.2 (by omega)
    exact Finset.mem_biUnion.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hq_ge, hq_le⟩, hq⟩,
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hp_lt, hqq, by omega⟩⟩
  calc (chenNonSqfree g b a₀ N z₁).card
      ≤ (((Finset.Icc z₁ (Nat.sqrt N)).filter Nat.Prime).biUnion
          (fun q => (Finset.range N).filter (fun p => q * q ∣ (N - p) ∧ 1 ≤ N - p))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ q ∈ (Finset.Icc z₁ (Nat.sqrt N)).filter Nat.Prime,
          ((Finset.range N).filter (fun p => q * q ∣ (N - p) ∧ 1 ≤ N - p)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ q ∈ (Finset.Icc z₁ (Nat.sqrt N)).filter Nat.Prime, (N / (q * q)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq_pos : 0 < q * q := by
          have := (Finset.mem_filter.1 hq).2.pos
          positivity
        -- Map p ↦ (N - p) / (q * q) injects into Icc 1 (N / (q * q))
        have hinj : Finset.card ((Finset.range N).filter (fun p => q * q ∣ (N - p) ∧ 1 ≤ N - p)) ≤
            (Finset.Icc 1 (N / (q * q))).card := by
          refine Finset.card_le_card_of_injOn (fun p => (N - p) / (q * q)) ?_ ?_
          · intro p hp
            rcases Finset.mem_filter.1 hp with ⟨hp_rng, ⟨k, hk⟩, hpos⟩
            have hp_lt : p < N := Finset.mem_range.1 hp_rng
            have hk_pos : 1 ≤ k := by
              by_contra h0; push Not at h0
              have : k = 0 := by omega
              rw [this, mul_zero] at hk; omega
            have hdiv : (N - p) / (q * q) = k := by rw [hk, Nat.mul_div_cancel_left k hq_pos]
            rw [Finset.mem_coe, Finset.mem_Icc]
            dsimp only
            rw [hdiv]
            exact ⟨hk_pos, by
              have : q * q * k ≤ N := by omega
              exact (Nat.le_div_iff_mul_le hq_pos).2 (by linarith)⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            rcases Finset.mem_filter.1 hp₁ with ⟨hp₁_rng, ⟨k₁, hk₁⟩, _⟩
            rcases Finset.mem_filter.1 hp₂ with ⟨hp₂_rng, ⟨k₂, hk₂⟩, _⟩
            have hp₁_lt : p₁ < N := Finset.mem_range.1 hp₁_rng
            have hp₂_lt : p₂ < N := Finset.mem_range.1 hp₂_rng
            have h1 : (N - p₁) / (q * q) = k₁ := by rw [hk₁, Nat.mul_div_cancel_left k₁ hq_pos]
            have h2 : (N - p₂) / (q * q) = k₂ := by rw [hk₂, Nat.mul_div_cancel_left k₂ hq_pos]
            have hk : k₁ = k₂ := by dsimp only at heq; linarith
            have hsub : N - p₁ = N - p₂ := by rw [hk₁, hk₂, hk]
            omega
        simpa [Nat.card_Icc] using hinj

/-- **Exact Chen net main-term constant** (`D11` Section 6):
`5.0751 - 2.5561 - 1.6569 - 0.5898 - 0.0471 - 10⁻⁹ > 0.2249 > 0.22`. -/
theorem chen_net_constant_pos :
    (0.2249 : ℝ) < 5.0751 - 2.5561 - 1.6569 - 0.5898 - 0.0471 - (1 : ℝ) / 10 ^ 9 := by
  norm_num

/-- **Published + D11 Section 6 sieve asymptotic bundle** for `thm:digital_chen`:
packages the linear-sieve main-term bounds (Iwaniec 1980, Theorem 1; Halberstam–Richert 1974,
Ch. 11) and remainder bounds (Bombieri–Vinogradov, Motohashi 1976, and D11 Theorems `thm:wf_bv`
and `thm:bilinear_typeII`) for the six terms in `eq:chen_decomp` at `z₁ = ⌊N^0.11⌋`,
`z₂ = ⌊N^(1/4 - 20δ)⌋` (`δ = 10⁻⁴ / 36`). -/
def DigitalChenSieveAsymptotics (g b a₀ : ℕ) (S2 : ℕ → ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let z₁ : ℕ := ⌊(N : ℝ) ^ (11 / 100 : ℝ)⌋₊
    let z₂ : ℕ := ⌊(N : ℝ) ^ (1 / 4 - 20 / 360000 : ℝ)⌋₊
    let M : ℝ := (1 / (b : ℝ)) * S2 N * (N : ℝ) / (Real.log N) ^ 2
    1 ≤ z₁ ∧ z₁ ≤ z₂ ∧ N < z₁ * z₂ ^ 4 ∧ 0 < S2 N ∧ 0 < M ∧
    (5.0750 : ℝ) * M ≤ (chenS1 g b a₀ N z₁ : ℝ) ∧
    (1 / 2 : ℝ) * ∑ p₁ ∈ (Finset.Ico z₁ z₂).filter Nat.Prime, (chenS2At g b a₀ N z₁ p₁ : ℝ) ≤ (2.5562 : ℝ) * M ∧
    (1 / 2 : ℝ) * (chenSwitchCount g b a₀ N z₁ (InT3a z₁ z₂) : ℝ) ≤ (1.6570 : ℝ) * M ∧
    (chenSwitchCount g b a₀ N z₁ (InT3b z₁ z₂) : ℝ) ≤ (0.5899 : ℝ) * M ∧
    (1 / 2 : ℝ) * (chenSwitchCount g b a₀ N z₁ (InT4a z₁ z₂) : ℝ) ≤ (0.0472 : ℝ) * M ∧
    (chenSwitchCount g b a₀ N z₁ (InT4b z₁ z₂) : ℝ) ≤ (0.0001 : ℝ) * M ∧
    ((chenNonSqfree g b a₀ N z₁).card : ℝ) ≤ (0.0001 : ℝ) * M

/-- **D11 Theorem `thm:digital_chen` (sieve part, whole deduction)**:
given `DigitalChenSieveAsymptotics g b a₀ S2`, for every sufficiently large even `N`,
`# {p < N prime : s_g(p) ≡ a_0 (mod b), N - p ∈ P_2} ≥ (0.22 / b) * S_2(N) * N / (log N)^2`. -/
theorem thm_digital_chen_sieve {g b a₀ : ℕ} {S2 : ℕ → ℝ}
    (hAsymp : DigitalChenSieveAsymptotics g b a₀ S2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (0.22 / (b : ℝ)) * S2 N * (N : ℝ) / (Real.log N) ^ 2 ≤ (chenCount g b a₀ N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := hAsymp
  refine ⟨N₀, fun N hN hEven => ?_⟩
  obtain ⟨hz1, hz12, hNlt, _, hMpos, hS1, hS2, hT3a, hT3b, hT4a, hT4b, hnsq⟩ := hN₀ N hN hEven
  have hdec := chen_sieve_decomposition (g := g) (b := b) (a₀ := a₀) hz1 hz12 hNlt
  set M : ℝ := (1 / (b : ℝ)) * S2 N * (N : ℝ) / (Real.log N) ^ 2
  have hnet : (0.22 : ℝ) * M ≤ (chenCount g b a₀ N : ℝ) := by linarith
  have heq : (0.22 / (b : ℝ)) * S2 N * (N : ℝ) / (Real.log N) ^ 2 = (0.22 : ℝ) * M := by
    simp only [M]; ring
  linarith

/-! ## Part 2: D11 Corollary `cor:exact_P4` (whole corollary) -/

/-- `InP4 m`: `m ≥ 1` has at most `4` prime factors counted with multiplicity (`Ω(m) ≤ 4`). -/
def InP4 (m : ℕ) : Prop := 1 ≤ m ∧ m.primeFactorsList.length ≤ 4

/-- Binary digit sum `s_2(n)`. -/
def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- Primes `3 ≤ p < N` with `s_2(p) = k`. -/
noncomputable def exactDigitPrimes (N k : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => 3 ≤ p ∧ Nat.Prime p ∧ s2 p = k)

/-- Unweighted count `# {3 ≤ p < N prime : s_2(p) = k, N - p ∈ P_4}`. -/
noncomputable def exactP4Count (N k : ℕ) : ℕ :=
  ((exactDigitPrimes N k).filter (fun p => InP4 (N - p))).card

/-- `log p`-weighted count `∑_{3 ≤ p < N prime, s_2(p) = k, N - p ∈ P_4} log p`. -/
noncomputable def exactP4Weighted (N k : ℕ) : ℝ :=
  ∑ p ∈ (exactDigitPrimes N k).filter (fun p => InP4 (N - p)), Real.log (p : ℝ)

/-- Sifted `log p`-weighted sum `S(A_k, P(z))` (coprime to odd primes `< z` not dividing `N`). -/
noncomputable def exactS1 (N k : ℕ) (z : ℝ) : ℝ :=
  ∑ p ∈ (exactDigitPrimes N k).filter (fun p =>
      ∀ q : ℕ, Nat.Prime q → 2 < q → (q : ℝ) < z → ¬ q ∣ N → ¬ q ∣ (N - p)), Real.log (p : ℝ)

/-- Sifted `log p`-weighted sum `S(A_{k, q}, P(z))` for a prime `q ∈ [z, y)` not dividing `N`. -/
noncomputable def exactS2At (N k : ℕ) (z : ℝ) (q : ℕ) : ℝ :=
  ∑ p ∈ (exactDigitPrimes N k).filter (fun p =>
      q ∣ (N - p) ∧ ∀ r : ℕ, Nat.Prime r → 2 < r → (r : ℝ) < z → ¬ r ∣ N → ¬ r ∣ (N - p)),
    Real.log (p : ℝ)

/-- Non-squarefree discard (weighted by `log p`): `3 ≤ p < N` with `s_2(p) = k`, coprime to `P(z)`,
and either `N - p` not squarefree or `q ∣ N` for some prime `q ∣ (N - p)`. -/
noncomputable def exactNonSqfreeWeighted (N k : ℕ) (z : ℝ) : ℝ :=
  ∑ p ∈ (exactDigitPrimes N k).filter (fun p =>
      (∀ r : ℕ, Nat.Prime r → 2 < r → (r : ℝ) < z → ¬ r ∣ N → ¬ r ∣ (N - p)) ∧
      (¬ Squarefree (N - p) ∨ ∃ q : ℕ, Nat.Prime q ∧ q ∣ N ∧ q ∣ (N - p))), Real.log (p : ℝ)

/-- Upper bound converting `log p`-weighted count to unweighted count:
`exactP4Weighted N k ≤ (exactP4Count N k : ℝ) * Real.log N`. -/
theorem exactP4Weighted_le_count_mul_log {N k : ℕ} (_hN : 2 ≤ N) :
    exactP4Weighted N k ≤ (exactP4Count N k : ℝ) * Real.log (N : ℝ) := by
  unfold exactP4Weighted exactP4Count
  calc ∑ p ∈ (exactDigitPrimes N k).filter (fun p => InP4 (N - p)), Real.log (p : ℝ)
      ≤ ∑ _p ∈ (exactDigitPrimes N k).filter (fun p => InP4 (N - p)), Real.log (N : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_lt : p < N := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by
          have := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.1
          positivity
        exact Real.log_le_log hp_pos (by exact_mod_cast hp_lt.le)
    _ = (((exactDigitPrimes N k).filter (fun p => InP4 (N - p))).card : ℝ) * Real.log (N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Unconditional finite-sum Richert weighted sieve inequality** for `cor:exact_P4`
(using `D11Section8.cor_exact_P4_richert_weight`):
for even `N ≥ 4`, `θ = 0.4999`, `z = N^(θ/4)`, `y = N^(θ/2)`, `ρ_R = 1.01`,
`exactS1 - 1.01 * ∑_{z ≤ q < y, prime, q ∤ N} (1 - log q / log y) * exactS2At q - exactNonSqfreeWeighted ≤ exactP4Weighted`. -/
theorem cor_exact_P4_sieve_ineq {N k : ℕ} (hN : 4 ≤ N) (hEven : Even N) :
    let θ : ℝ := 4999 / 10000
    let z : ℝ := (N : ℝ) ^ (θ / 4)
    let y : ℝ := (N : ℝ) ^ (θ / 2)
    exactS1 N k z
      - (101 / 100 : ℝ) * ∑ q ∈ (Finset.range N).filter (fun q =>
          Nat.Prime q ∧ z ≤ (q : ℝ) ∧ (q : ℝ) < y ∧ ¬ q ∣ N),
          (1 - Real.log (q : ℝ) / Real.log y) * exactS2At N k z q
      - exactNonSqfreeWeighted N k z
    ≤ exactP4Weighted N k := by
  intro θ z y
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hy_pos : 0 < y := Real.rpow_pos_of_pos (by positivity) _
  have hlogy_pos : 0 < Real.log y := by
    rw [show Real.log y = (θ / 2) * Real.log (N : ℝ) by
      simp only [y]; rw [Real.log_rpow (by positivity)]]
    have : 0 < θ / 2 := by norm_num [θ]
    positivity
  set Pz : ℕ → Prop := fun p =>
    ∀ r : ℕ, Nat.Prime r → 2 < r → (r : ℝ) < z → ¬ r ∣ N → ¬ r ∣ (N - p)
  set Bad : ℕ → Prop := fun p =>
    ¬ Squarefree (N - p) ∨ ∃ q : ℕ, Nat.Prime q ∧ q ∣ N ∧ q ∣ (N - p)
  set S := (exactDigitPrimes N k).filter Pz
  set S_good := S.filter (fun p => ¬ Bad p)
  set S_bad := S.filter Bad
  have hS_split : exactS1 N k z =
      (∑ p ∈ S_good, Real.log (p : ℝ)) + exactNonSqfreeWeighted N k z := by
    unfold exactS1 exactNonSqfreeWeighted
    have h1 : S_bad = (exactDigitPrimes N k).filter (fun p => Pz p ∧ Bad p) := by
      ext p; simp [S_bad, S, and_assoc]
    rw [← h1, ← Finset.sum_filter_add_sum_filter_not S Bad (fun p => Real.log (p : ℝ)), add_comm]
  -- Pointwise Richert weight bound on S_good
  have hpt : ∀ p ∈ S_good,
      (1 - (101 / 100 : ℝ) * ∑ q ∈ (N - p).primeFactors.filter (fun (q : ℕ) => (q : ℝ) < y),
          (1 - Real.log (q : ℝ) / Real.log y)) * Real.log (p : ℝ)
      ≤ (if InP4 (N - p) then Real.log (p : ℝ) else 0) := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_filter.1 hp).1
    have hnotBad : ¬ Bad p := (Finset.mem_filter.1 hp).2
    have hpA : p ∈ exactDigitPrimes N k := (Finset.mem_filter.1 hpS).1
    have hPz : Pz p := (Finset.mem_filter.1 hpS).2
    have hp_lt : p < N := Finset.mem_range.1 (Finset.mem_filter.1 hpA).1
    have hp3 : 3 ≤ p := (Finset.mem_filter.1 hpA).2.1
    have hp_prime : Nat.Prime p := (Finset.mem_filter.1 hpA).2.2.1
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
    have hsq : Squarefree (N - p) := by
      by_contra hnsq; exact hnotBad (Or.inl hnsq)
    have hcopN : ∀ q : ℕ, Nat.Prime q → q ∣ N → ¬ q ∣ (N - p) := by
      intro q hq hqN hqNp; exact hnotBad (Or.inr ⟨q, hq, hqN, hqNp⟩)
    by_cases hp4 : InP4 (N - p)
    · simp only [hp4, ↓reduceIte]
      have hsum_nn : 0 ≤ ∑ q ∈ (N - p).primeFactors.filter (fun (q : ℕ) => (q : ℝ) < y),
          (1 - Real.log (q : ℝ) / Real.log y) := by
        refine Finset.sum_nonneg fun q hq => ?_
        have hq_mem := Finset.mem_filter.1 hq
        have hq_pos : (0 : ℝ) < (q : ℝ) := by
          have := (Nat.mem_primeFactors.1 hq_mem.1).1.pos
          positivity
        have hle : Real.log (q : ℝ) / Real.log y ≤ 1 :=
          (div_le_one hlogy_pos).2 (Real.log_le_log hq_pos hq_mem.2.le)
        linarith
      nlinarith
    · simp only [hp4, ↓reduceIte]
      have hge5_list : 5 ≤ (N - p).primeFactorsList.length := by
        unfold InP4 at hp4; push Not at hp4
        exact hp4 (by omega)
      have hge5 : 5 ≤ (N - p).primeFactors.card := by
        have hnodup : (N - p).primeFactorsList.Nodup := by
          rw [List.nodup_iff_count_le_one]
          intro q
          by_contra hgt
          push Not at hgt
          have hmem : q ∈ (N - p).primeFactorsList := List.count_pos_iff.1 (by omega)
          have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactorsList hmem
          have hsub : List.Sublist (List.replicate 2 q) (N - p).primeFactorsList :=
            List.replicate_sublist_iff.2 hgt
          have hdvd : (List.replicate 2 q).prod ∣ (N - p).primeFactorsList.prod :=
            hsub.prod_dvd_prod
          rw [List.prod_replicate, pow_two, Nat.prod_primeFactorsList (by omega)] at hdvd
          exact hq_prime.ne_one (Nat.isUnit_iff.1 (hsq q hdvd))
        rw [Nat.primeFactors, List.toFinset_card_of_nodup hnodup]
        exact hge5_list
      have hltN : ((N - p : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast (show N - p < N by omega)
      have hrich := cor_exact_P4_richert_weight hN1 (show 1 ≤ N - p by omega) hltN hsq hge5
      change 1 - (101 / 100 : ℝ) * ∑ q ∈ (N - p).primeFactors.filter (fun (q : ℕ) => (q : ℝ) < y),
          (1 - Real.log (q : ℝ) / Real.log y) < 0 at hrich
      nlinarith
  -- Every prime factor q of N - p (for p ∈ S_good) with q < y satisfies z ≤ q, q ∤ N, q < N
  have hpf_eq : ∀ p ∈ S_good,
      ∑ q ∈ (N - p).primeFactors.filter (fun (q : ℕ) => (q : ℝ) < y), (1 - Real.log (q : ℝ) / Real.log y) =
      ∑ q ∈ (Finset.range N).filter (fun q => Nat.Prime q ∧ z ≤ (q : ℝ) ∧ (q : ℝ) < y ∧ ¬ q ∣ N),
        (if q ∣ (N - p) then (1 - Real.log (q : ℝ) / Real.log y) else 0) := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_filter.1 hp).1
    have hnotBad : ¬ Bad p := (Finset.mem_filter.1 hp).2
    have hpA : p ∈ exactDigitPrimes N k := (Finset.mem_filter.1 hpS).1
    have hPz : Pz p := (Finset.mem_filter.1 hpS).2
    have hp_lt : p < N := Finset.mem_range.1 (Finset.mem_filter.1 hpA).1
    have hp3 : 3 ≤ p := (Finset.mem_filter.1 hpA).2.1
    have hpos : N - p ≠ 0 := by omega
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_range]
    constructor
    · rintro ⟨⟨hq, hqdvd, _⟩, hqy⟩
      have hq_not_N : ¬ q ∣ N := fun hqN => hnotBad (Or.inr ⟨q, hq, hqN, hqdvd⟩)
      have hq_gt2 : 2 < q := by
        have h2 : 2 ≤ q := hq.two_le
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exfalso
          obtain ⟨m, hm⟩ := hEven
          exact hq_not_N ⟨m, by omega⟩
        · exact hlt
      have hqz : z ≤ (q : ℝ) := by
        by_contra hlt; push Not at hlt
        exact hPz q hq hq_gt2 hlt hq_not_N hqdvd
      have hq_lt_N : q < N := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hqdvd) (by omega)
      exact ⟨⟨hq_lt_N, hq, hqz, hqy, hq_not_N⟩, hqdvd⟩
    · rintro ⟨⟨_, hq, _, hqy, _⟩, hqdvd⟩
      exact ⟨⟨hq, hqdvd, hpos⟩, hqy⟩
  -- Sum hpt over S_good
  have hsum := Finset.sum_le_sum hpt
  have hrhs : ∑ p ∈ S_good, (if InP4 (N - p) then Real.log (p : ℝ) else 0) ≤ exactP4Weighted N k := by
    unfold exactP4Weighted
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, S_good, S] at hp ⊢
      exact ⟨hp.1.1.1, hp.2⟩
    · intro p hp _
      have hp3 : 3 ≤ p := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.1
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  -- Compare double sum over S_good with double sum over S (= exactS2At)
  have hdouble :
      ∑ p ∈ S_good, (∑ q ∈ (N - p).primeFactors.filter (fun (q : ℕ) => (q : ℝ) < y),
          (1 - Real.log (q : ℝ) / Real.log y)) * Real.log (p : ℝ) ≤
      ∑ q ∈ (Finset.range N).filter (fun q => Nat.Prime q ∧ z ≤ (q : ℝ) ∧ (q : ℝ) < y ∧ ¬ q ∣ N),
        (1 - Real.log (q : ℝ) / Real.log y) * exactS2At N k z q := by
    have hrew : ∑ p ∈ S_good, (∑ q ∈ (N - p).primeFactors.filter (fun (q : ℕ) => (q : ℝ) < y),
          (1 - Real.log (q : ℝ) / Real.log y)) * Real.log (p : ℝ) =
        ∑ q ∈ (Finset.range N).filter (fun q => Nat.Prime q ∧ z ≤ (q : ℝ) ∧ (q : ℝ) < y ∧ ¬ q ∣ N),
          (1 - Real.log (q : ℝ) / Real.log y) *
            ∑ p ∈ S_good.filter (fun p => q ∣ (N - p)), Real.log (p : ℝ) := by
      have h1 : ∀ p ∈ S_good,
          (∑ q ∈ (N - p).primeFactors.filter (fun (q : ℕ) => (q : ℝ) < y),
              (1 - Real.log (q : ℝ) / Real.log y)) * Real.log (p : ℝ) =
          ∑ q ∈ (Finset.range N).filter (fun q => Nat.Prime q ∧ z ≤ (q : ℝ) ∧ (q : ℝ) < y ∧ ¬ q ∣ N),
              (if q ∣ (N - p) then (1 - Real.log (q : ℝ) / Real.log y) * Real.log (p : ℝ) else 0) := by
        intro p hp
        rw [hpf_eq p hp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum]
    rw [hrew]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_mem := Finset.mem_filter.1 hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_mem.2.1.pos
    have hw_nn : 0 ≤ 1 - Real.log (q : ℝ) / Real.log y := by
      have hle : Real.log (q : ℝ) / Real.log y ≤ 1 :=
        (div_le_one hlogy_pos).2 (Real.log_le_log hq_pos hq_mem.2.2.2.1.le)
      linarith
    refine mul_le_mul_of_nonneg_left ?_ hw_nn
    unfold exactS2At
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, S_good, S] at hp ⊢
      exact ⟨hp.1.1.1, hp.2, hp.1.1.2⟩
    · intro p hp _
      have hp3 : 3 ≤ p := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.1
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  -- Assemble the final inequality
  have hsum_exp : ∑ p ∈ S_good,
      (1 - (101 / 100 : ℝ) * ∑ q ∈ (N - p).primeFactors.filter (fun (q : ℕ) => (q : ℝ) < y),
          (1 - Real.log (q : ℝ) / Real.log y)) * Real.log (p : ℝ) =
      (∑ p ∈ S_good, Real.log (p : ℝ)) -
      (101 / 100 : ℝ) * ∑ p ∈ S_good,
        (∑ q ∈ (N - p).primeFactors.filter (fun (q : ℕ) => (q : ℝ) < y),
          (1 - Real.log (q : ℝ) / Real.log y)) * Real.log (p : ℝ) := by
    have h1 : ∀ p ∈ S_good,
        (1 - (101 / 100 : ℝ) * ∑ q ∈ (N - p).primeFactors.filter (fun (q : ℕ) => (q : ℝ) < y),
            (1 - Real.log (q : ℝ) / Real.log y)) * Real.log (p : ℝ) =
        Real.log (p : ℝ) - (101 / 100 : ℝ) *
          ((∑ q ∈ (N - p).primeFactors.filter (fun (q : ℕ) => (q : ℝ) < y),
              (1 - Real.log (q : ℝ) / Real.log y)) * Real.log (p : ℝ)) := by
      intro p _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum_exp] at hsum
  linarith

/-- **Named published input (Halberstam–Richert 1974, Ch. 11)**:
exact closed forms of the linear sieve functions `f(4)` and `F(s)` on `[2, 3]`,
with Euler's constant `γ` (`e^γ > 1`):
`f(4) = (e^γ / 2) * log 3` and `F(s) = 2 * e^γ / s` for all `s ∈ [2, 3]`. -/
def HalberstamRichert_f4_F (eGamma : ℝ) (f F : ℝ → ℝ) : Prop :=
  1 < eGamma ∧
  f 4 = (eGamma / 2) * Real.log 3 ∧
  ∀ s : ℝ, 2 ≤ s → s ≤ 3 → F s = 2 * eGamma / s

/-- **Exact closed-form evaluation of the `cor:exact_P4` Richert sieve coefficient**
from `HalberstamRichert_f4_F`, `D11Section8.cor_exact_P4_main_term_integral`, and
`D11Section8.cor_exact_P4_main_term_pos`:
`f(4) - 1.01 * ∫_2^4 F(4 (1 - 1/t)) (1 - 2/t) / t dt = (e^γ / 2) * (log 3 - 1.01 * log(4/3)) > 0.4 * e^γ > 0.4`. -/
theorem cor_exact_P4_sieve_coeff {eGamma : ℝ} {f F : ℝ → ℝ}
    (hHR : HalberstamRichert_f4_F eGamma f F) :
    (f 4 - (101 / 100 : ℝ) * ∫ t in (2 : ℝ)..4, F (4 * (1 - 1 / t)) * (1 - 2 / t) / t) =
      (eGamma / 2) * (Real.log 3 - (101 / 100 : ℝ) * Real.log (4 / 3)) ∧
    (2 / 5 : ℝ) * eGamma <
      f 4 - (101 / 100 : ℝ) * ∫ t in (2 : ℝ)..4, F (4 * (1 - 1 / t)) * (1 - 2 / t) / t := by
  obtain ⟨heG, hf4, hF⟩ := hHR
  have hint_eq : ∫ t in (2 : ℝ)..4, F (4 * (1 - 1 / t)) * (1 - 2 / t) / t =
      (eGamma / 2) * ∫ t in (2 : ℝ)..4, (t - 2) / (t * (t - 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)] at ht
    have ht2 : 2 ≤ t := ht.1
    have ht4 : t ≤ 4 := ht.2
    have ht0 : t ≠ 0 := by linarith
    have ht1 : t - 1 ≠ 0 := by linarith
    have hs_lo : (2 : ℝ) ≤ 4 * (1 - 1 / t) := by
      have : 1 / t ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ht2
      linarith
    have hs_hi : 4 * (1 - 1 / t) ≤ 3 := by
      have : 1 / 4 ≤ 1 / t := one_div_le_one_div_of_le (by linarith) ht4
      linarith
    rw [hF _ hs_lo hs_hi]
    field_simp
    ring
  rw [hint_eq, cor_exact_P4_main_term_integral, hf4]
  constructor
  · ring
  · have hpos := cor_exact_P4_main_term_pos
    have heG_pos : 0 < eGamma := by linarith
    have heq : eGamma / 2 * Real.log 3 - 101 / 100 * (eGamma / 2 * Real.log (4 / 3)) =
        (eGamma / 2) * (Real.log 3 - (101 / 100 : ℝ) * Real.log (4 / 3)) := by ring
    rw [heq]
    nlinarith

/-- **Named published input (Drmota–Mauduit–Rivat 2009, Compos. Math. 145)**:
for every `C > 0`, there exist `c_DMR > 0` and `N_DMR` such that for all `N ≥ N_DMR`
and all `k` with `|k - L/2| ≤ C √L` (`L = ⌈log₂ N⌉`),
`∑_{3 ≤ p < N prime, s_2(p) = k} log p ≥ c_DMR * N / √L`. -/
def DMR09_ExactDigitSum : Prop :=
  ∀ C : ℝ, 0 < C → ∃ c_DMR : ℝ, ∃ N_DMR : ℕ, 0 < c_DMR ∧
    ∀ N : ℕ, N_DMR ≤ N →
      let L : ℕ := ⌈Real.logb 2 (N : ℝ)⌉₊
      ∀ k : ℕ, |(k : ℝ) - (L : ℝ) / 2| ≤ C * Real.sqrt (L : ℝ) →
        c_DMR * (N : ℝ) / Real.sqrt (L : ℝ) ≤
          ∑ p ∈ exactDigitPrimes N k, Real.log (p : ℝ)

/-- **Named published input (Iwaniec 1980, Theorem 1, linear sieve for `cor:exact_P4`)**:
at `θ = 0.4999`, `z = N^(θ/4)`, `y = N^(θ/2)`, `ρ_R = 1.01`, using the well-factorable
convolved weights (verified in `D11Section8.cor_exact_P4_convolved_unique` and
`cor_exact_P4_convolved_wf`) together with the level-`1/2 - ε` remainder bound of D11
Theorem `thm:exact_wf_half`, the sifted difference
`exactS1 - 1.01 * ∑_q (1 - log q / log y) exactS2At - exactNonSqfreeWeighted`
is at least `(κ - 1/10) * c_V * (S_2(N) / log N) * (∑_{p ∈ A_k} log p)` for all sufficiently
large even `N`, where `κ = f(4) - 1.01 * ∫_2^4 F(4(1-1/t))(1-2/t)/t dt`. -/
def Iwaniec1980_LinearSieve_P4 (f F : ℝ → ℝ) (S2 : ℕ → ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ c_V : ℝ, ∃ N_S : ℕ, 0 < c_V ∧
    ∀ N : ℕ, N_S ≤ N → Even N →
      let L : ℕ := ⌈Real.logb 2 (N : ℝ)⌉₊
      let θ : ℝ := 4999 / 10000
      let z : ℝ := (N : ℝ) ^ (θ / 4)
      let y : ℝ := (N : ℝ) ^ (θ / 2)
      let κ : ℝ := f 4 - (101 / 100 : ℝ) * ∫ t in (2 : ℝ)..4, F (4 * (1 - 1 / t)) * (1 - 2 / t) / t
      ∀ k : ℕ, |(k : ℝ) - (L : ℝ) / 2| ≤ C * Real.sqrt (L : ℝ) →
        0 < S2 N ∧
        (κ - 1 / 10) * c_V * (S2 N / Real.log (N : ℝ)) * (∑ p ∈ exactDigitPrimes N k, Real.log (p : ℝ)) ≤
          exactS1 N k z
            - (101 / 100 : ℝ) * ∑ q ∈ (Finset.range N).filter (fun q =>
                Nat.Prime q ∧ z ≤ (q : ℝ) ∧ (q : ℝ) < y ∧ ¬ q ∣ N),
                (1 - Real.log (q : ℝ) / Real.log y) * exactS2At N k z q
            - exactNonSqfreeWeighted N k z

/-- **D11 Corollary `cor:exact_P4` (whole corollary)**:
from `HalberstamRichert_f4_F`, `DMR09_ExactDigitSum`, and `Iwaniec1980_LinearSieve_P4`,
for every `C > 0` there exist `c > 0` and `N₁` such that for every even `N ≥ N₁`
and every `k` with `|k - L/2| ≤ C √L` (`L = ⌈log₂ N⌉`),
`# {3 ≤ p < N prime : s_2(p) = k, N - p ∈ P_4} ≥ c * S_2(N) * N / (√L * (log N)^2)`. -/
theorem cor_exact_P4_whole {eGamma : ℝ} {f F : ℝ → ℝ} {S2 : ℕ → ℝ}
    (hHR : HalberstamRichert_f4_F eGamma f F)
    (hDMR : DMR09_ExactDigitSum)
    (hSieve : Iwaniec1980_LinearSieve_P4 f F S2) :
    ∀ C : ℝ, 0 < C → ∃ c : ℝ, ∃ N₁ : ℕ, 0 < c ∧
      ∀ N : ℕ, N₁ ≤ N → Even N →
        let L : ℕ := ⌈Real.logb 2 (N : ℝ)⌉₊
        ∀ k : ℕ, |(k : ℝ) - (L : ℝ) / 2| ≤ C * Real.sqrt (L : ℝ) →
          c * S2 N * (N : ℝ) / (Real.sqrt (L : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤
            (exactP4Count N k : ℝ) := by
  intro C hC
  obtain ⟨c_DMR, N_DMR, hc_DMR, hDMR_bound⟩ := hDMR C hC
  obtain ⟨c_V, N_S, hc_V, hSieve_bound⟩ := hSieve C hC
  have ⟨_, hκ_gt⟩ := cor_exact_P4_sieve_coeff hHR
  have heG1 : 1 < eGamma := hHR.1
  have hκ_sub : (3 / 10 : ℝ) <
      (f 4 - (101 / 100 : ℝ) * ∫ t in (2 : ℝ)..4, F (4 * (1 - 1 / t)) * (1 - 2 / t) / t) - 1 / 10 := by
    linarith
  refine ⟨(3 / 10 : ℝ) * c_V * c_DMR, max 4 (max N_DMR N_S), by positivity, ?_⟩
  intro N hN hEven L k hk
  have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
  have hN_DMR : N_DMR ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_S : N_S ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hL_pos : 0 < (L : ℝ) := by
    have hlog2 : (0 : ℝ) < Real.logb 2 (N : ℝ) :=
      Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (show 1 < N by omega))
    have h1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (by
      intro h0
      have : Real.logb 2 (N : ℝ) ≤ 0 := by
        have := Nat.le_ceil (Real.logb 2 (N : ℝ))
        simp [L, h0] at this
        linarith
      linarith)
    exact_mod_cast h1
  have hsqrtL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 hL_pos
  have hdmr := hDMR_bound N hN_DMR k hk
  obtain ⟨hS2_pos, hsieve⟩ := hSieve_bound N hN_S hEven k hk
  have hineq := cor_exact_P4_sieve_ineq (k := k) hN4 hEven
  have hwt := exactP4Weighted_le_count_mul_log (N := N) (k := k) (by omega)
  have hchain :
      (3 / 10 : ℝ) * c_V * (S2 N / Real.log (N : ℝ)) * (c_DMR * (N : ℝ) / Real.sqrt (L : ℝ)) ≤
        (exactP4Count N k : ℝ) * Real.log (N : ℝ) := by
    have h1 : (3 / 10 : ℝ) * c_V * (S2 N / Real.log (N : ℝ)) * (c_DMR * (N : ℝ) / Real.sqrt (L : ℝ)) ≤
        ((f 4 - (101 / 100 : ℝ) * ∫ t in (2 : ℝ)..4, F (4 * (1 - 1 / t)) * (1 - 2 / t) / t) - 1 / 10) *
          c_V * (S2 N / Real.log (N : ℝ)) * (∑ p ∈ exactDigitPrimes N k, Real.log (p : ℝ)) := by
      have ha : 0 ≤ c_V * (S2 N / Real.log (N : ℝ)) := by positivity
      have hb : 0 ≤ c_DMR * (N : ℝ) / Real.sqrt (L : ℝ) := by positivity
      have hstep1 : (3 / 10 : ℝ) * (c_V * (S2 N / Real.log (N : ℝ))) ≤
          ((f 4 - (101 / 100 : ℝ) * ∫ t in (2 : ℝ)..4, F (4 * (1 - 1 / t)) * (1 - 2 / t) / t) - 1 / 10) *
            (c_V * (S2 N / Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_right hκ_sub.le ha
      have hstep2 : (3 / 10 : ℝ) * (c_V * (S2 N / Real.log (N : ℝ))) * (c_DMR * (N : ℝ) / Real.sqrt (L : ℝ)) ≤
          ((f 4 - (101 / 100 : ℝ) * ∫ t in (2 : ℝ)..4, F (4 * (1 - 1 / t)) * (1 - 2 / t) / t) - 1 / 10) *
            (c_V * (S2 N / Real.log (N : ℝ))) * (∑ p ∈ exactDigitPrimes N k, Real.log (p : ℝ)) :=
        mul_le_mul hstep1 hdmr hb (by nlinarith)
      linarith
    exact h1.trans (hsieve.trans (hineq.trans hwt))
  have hdiv := (div_le_iff₀ hlogN_pos).2 hchain
  have hrew : ((3 / 10 : ℝ) * c_V * (S2 N / Real.log (N : ℝ)) * (c_DMR * (N : ℝ) / Real.sqrt (L : ℝ))) /
        Real.log (N : ℝ) =
      ((3 / 10 : ℝ) * c_V * c_DMR) * S2 N * (N : ℝ) / (Real.sqrt (L : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
    field_simp
  rwa [hrew] at hdiv

end DigitSums.D11ChenP4Whole

#print axioms DigitSums.D11ChenP4Whole.chen_sieve_decomposition
#print axioms DigitSums.D11ChenP4Whole.chen_nonsquarefree_card_le
#print axioms DigitSums.D11ChenP4Whole.thm_digital_chen_sieve
#print axioms DigitSums.D11ChenP4Whole.cor_exact_P4_sieve_ineq
#print axioms DigitSums.D11ChenP4Whole.cor_exact_P4_sieve_coeff
#print axioms DigitSums.D11ChenP4Whole.cor_exact_P4_whole
