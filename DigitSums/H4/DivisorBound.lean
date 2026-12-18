import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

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

lemma card_finMulAntidiag_succ_le (r n : ℕ) (hn : n ≠ 0) :
    (Nat.finMulAntidiag (r + 1) n).card ≤ n.divisors.card ^ r := by
  have : (Fintype.piFinset (fun _ : Fin r => n.divisors)).card = n.divisors.card ^ r := by
    rw [Fintype.card_piFinset]; simp
  rw [← this]
  apply Finset.card_le_card_of_injOn (fun f i => f i.castSucc)
  · intro f hf
    simp only [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Nat.mem_divisors]
    exact ⟨Nat.dvd_of_mem_finMulAntidiag hf _, hn⟩
  · intro f hf g hg hfg
    simp only [Finset.mem_coe] at hf hg
    have hfg' : ∀ i : Fin r, f i.castSucc = g i.castSucc := fun i => congrFun hfg i
    have hf1 := Nat.prod_eq_of_mem_finMulAntidiag hf
    have hg1 := Nat.prod_eq_of_mem_finMulAntidiag hg
    rw [Fin.prod_univ_castSucc] at hf1 hg1
    have hP : (∏ i : Fin r, f i.castSucc) = ∏ i : Fin r, g i.castSucc :=
      Finset.prod_congr rfl (fun i _ => hfg' i)
    have hPne : (∏ i : Fin r, g i.castSucc) ≠ 0 := by
      intro h
      rw [h, zero_mul] at hg1
      exact hn hg1.symm
    have hl : f (Fin.last r) = g (Fin.last r) := by
      rw [hP] at hf1
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hPne) (hf1.trans hg1.symm)
    funext i
    refine Fin.lastCases hl (fun j => hfg' j) i

/-- the `r`-fold divisor function is `O_{r,ε}(n^ε)`. -/
theorem divisor_bound (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((Nat.finMulAntidiag r n).card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  rcases r with _ | r
  · refine ⟨1, one_pos, fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ ε :=
      Real.one_le_rpow (by exact_mod_cast hn) hε.le
    have hc : (Nat.finMulAntidiag 0 n).card ≤ 1 := by
      by_cases h : n = 1
      · subst h; simp [Nat.finMulAntidiag_one]
      · rw [Nat.finMulAntidiag_zero_left h]; simp
    have : ((Nat.finMulAntidiag 0 n).card : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith
  · have hε' : 0 < ε / (r + 1 : ℕ) := by positivity
    obtain ⟨C, hC, hτ⟩ := tau_bound (ε / (r + 1 : ℕ)) hε'
    refine ⟨C ^ r, by positivity, fun n hn => ?_⟩
    have hn0 : n ≠ 0 := by omega
    have h1 := card_finMulAntidiag_succ_le r n hn0
    have h2 : ((Nat.finMulAntidiag (r + 1) n).card : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) ^ r := by
      exact_mod_cast h1
    have h3 := hτ n hn
    have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    calc ((Nat.finMulAntidiag (r + 1) n).card : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) ^ r := h2
      _ ≤ (C * (n : ℝ) ^ (ε / (r + 1 : ℕ))) ^ r := pow_le_pow_left₀ (by positivity) h3 r
      _ = C ^ r * ((n : ℝ) ^ (ε / (r + 1 : ℕ))) ^ r := mul_pow _ _ _
      _ = C ^ r * (n : ℝ) ^ (ε / (r + 1 : ℕ) * r) := by
          congr 1
          rw [← Real.rpow_natCast ((n : ℝ) ^ _) r, ← Real.rpow_mul hnn]
      _ ≤ C ^ r * (n : ℝ) ^ ε := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
          have : (r : ℝ) ≤ (r + 1 : ℕ) := by push_cast; linarith
          calc ε / (r + 1 : ℕ) * r ≤ ε / (r + 1 : ℕ) * (r + 1 : ℕ) :=
                mul_le_mul_of_nonneg_left this hε'.le
            _ = ε := by field_simp

end H4
