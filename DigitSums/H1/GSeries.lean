import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace GSeriesAux

/-- single prime-power factor estimate -/
lemma divisor_factor (ε : ℝ) (hε : 0 < ε) (p k : ℕ) (hp : 2 ≤ p) :
    ((k : ℝ) + 1) ≤ (if (p : ℝ) < (2 : ℝ) ^ (1 / ε) then (1 + 1 / (ε * Real.log 2)) else 1)
      * (p : ℝ) ^ ((k : ℝ) * ε) := by
  have hp0 : (0 : ℝ) < p := by positivity
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < ε * Real.log 2 := mul_pos hε hl
  split_ifs with h
  · -- small prime
    have h1 : (2 : ℝ) ^ ((k : ℝ) * ε) ≤ (p : ℝ) ^ ((k : ℝ) * ε) :=
      Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
    have h2 : (2 : ℝ) ^ ((k : ℝ) * ε) = Real.exp ((k : ℝ) * ε * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
    have h3 : 1 + (k : ℝ) * ε * Real.log 2 ≤ Real.exp ((k : ℝ) * ε * Real.log 2) := by
      have := Real.add_one_le_exp ((k : ℝ) * ε * Real.log 2); linarith
    have hk : (0 : ℝ) ≤ k := by positivity
    have h4 : ((k : ℝ) + 1) ≤ (1 + 1 / (ε * Real.log 2)) * (1 + (k : ℝ) * ε * Real.log 2) := by
      have : (1 + 1 / (ε * Real.log 2)) * (1 + (k : ℝ) * ε * Real.log 2)
          = 1 + (k : ℝ) * ε * Real.log 2 + 1 / (ε * Real.log 2) + k := by
        field_simp
        ring
      rw [this]
      have : 0 ≤ 1 / (ε * Real.log 2) := by positivity
      have : 0 ≤ (k : ℝ) * ε * Real.log 2 := by positivity
      linarith
    calc ((k : ℝ) + 1) ≤ (1 + 1 / (ε * Real.log 2)) * (1 + (k : ℝ) * ε * Real.log 2) := h4
      _ ≤ (1 + 1 / (ε * Real.log 2)) * (p : ℝ) ^ ((k : ℝ) * ε) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
  · -- large prime
    push_neg at h
    have h1 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      have := Real.rpow_le_rpow (by positivity) h hε.le
      rwa [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one] at this
    have h2 : (p : ℝ) ^ ((k : ℝ) * ε) = ((p : ℝ) ^ ε) ^ k := by
      rw [mul_comm, Real.rpow_mul hp0.le, Real.rpow_natCast]
    have h3 : (2 : ℝ) ^ k ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) h1 k
    have h4 : ((k : ℝ) + 1) ≤ 2 ^ k := by
      have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      exact_mod_cast this
    rw [one_mul, h2]; linarith

lemma prod_rpow_aux (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self _ _))
        (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- the ordinary divisor bound -/
lemma tau_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set A : ℝ := 1 + 1 / (ε * Real.log 2) with hA
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA1 : 1 ≤ A := by
    have : 0 < 1 / (ε * Real.log 2) := by positivity
    linarith
  set P : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊ with hP
  refine ⟨A ^ P, by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  rw [Nat.card_divisors hn0]
  push_cast
  set g : ℕ → ℝ := fun p => if (p : ℝ) < (2 : ℝ) ^ (1 / ε) then A else 1 with hg
  have key : ∀ p ∈ n.primeFactors,
      ((n.factorization p : ℝ) + 1) ≤ g p * (p : ℝ) ^ ((n.factorization p : ℝ) * ε) := by
    intro p hp
    exact divisor_factor ε hε p _ (Nat.prime_of_mem_primeFactors hp).two_le
  calc (∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1))
      ≤ ∏ p ∈ n.primeFactors, (g p * (p : ℝ) ^ ((n.factorization p : ℝ) * ε)) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p hp => key p hp)
    _ = (∏ p ∈ n.primeFactors, g p) * ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) * ε) :=
        Finset.prod_mul_distrib
    _ ≤ A ^ P * (n : ℝ) ^ ε := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · have h1 : ∏ p ∈ n.primeFactors, g p
            = A ^ (n.primeFactors.filter (fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ (1 / ε))).card := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        rw [h1]
        apply pow_le_pow_right₀ hA1
        calc (n.primeFactors.filter (fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ (1 / ε))).card
            ≤ (Finset.range P).card := by
              apply Finset.card_le_card
              intro p hp
              rw [Finset.mem_filter] at hp
              rw [Finset.mem_range]
              have : (p : ℝ) < P := lt_of_lt_of_le hp.2 (Nat.le_ceil _)
              exact_mod_cast this
          _ = P := Finset.card_range P
      · have h2 : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) := by
          conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
          rw [Nat.prod_factorization_eq_prod_primeFactors]
          push_cast; rfl
        rw [h2, prod_rpow_aux _ _ (fun p _ => by positivity)]
        apply le_of_eq
        apply Finset.prod_congr rfl
        intro p hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
        push_cast
        rw [mul_comm, Real.rpow_mul hp0.le, Real.rpow_natCast]
        -- both sides now compared
        rw [← Real.rpow_mul_natCast hp0.le, ← Real.rpow_natCast_mul hp0.le, mul_comm]


lemma sum_cube_le (g : ℕ) (hg : 1 ≤ g) :
    (∑ d ∈ g.divisors, ((d.divisors.card : ℝ)) ^ 3) ≤ ((g.divisors.card : ℝ)) ^ 4 := by
  calc (∑ d ∈ g.divisors, ((d.divisors.card : ℝ)) ^ 3)
      ≤ ∑ d ∈ g.divisors, ((g.divisors.card : ℝ)) ^ 3 := by
        apply Finset.sum_le_sum
        intro d hd
        have : d.divisors.card ≤ g.divisors.card :=
          Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast this) 3
    _ = ((g.divisors.card : ℝ)) ^ 4 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end GSeriesAux

theorem gseries_summable :
    Summable (fun g : ℕ => (∑ d ∈ g.divisors, ((d.divisors.card : ℝ)) ^ 3) / (g : ℝ) ^ 2) := by
  obtain ⟨C, hC, hτ⟩ := GSeriesAux.tau_bound (1 / 8 : ℝ) (by norm_num)
  have hs : Summable (fun g : ℕ => C ^ 4 * (g : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
  refine Summable.of_norm_bounded hs (fun g => ?_)
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hgp : (0 : ℝ) < g := by linarith
  have hnn : 0 ≤ (∑ d ∈ g.divisors, ((d.divisors.card : ℝ)) ^ 3) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := GSeriesAux.sum_cube_le g hg
  have h2 := hτ g hg
  have h3 : ((g.divisors.card : ℝ)) ^ 4 ≤ C ^ 4 * (g : ℝ) ^ (1 / 2 : ℝ) := by
    calc ((g.divisors.card : ℝ)) ^ 4 ≤ (C * (g : ℝ) ^ (1 / 8 : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h2 4
      _ = C ^ 4 * ((g : ℝ) ^ (1 / 8 : ℝ)) ^ 4 := mul_pow _ _ _
      _ = C ^ 4 * (g : ℝ) ^ (1 / 2 : ℝ) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hgp.le]; norm_num
  have h4 : (g : ℝ) ^ (-(3 / 2 : ℝ)) = (g : ℝ) ^ (1 / 2 : ℝ) / (g : ℝ) ^ 2 := by
    rw [show (-(3 / 2 : ℝ)) = 1 / 2 - 2 by norm_num, Real.rpow_sub hgp, Real.rpow_two]
  rw [h4, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

end DigitSums.H1
