import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem SquareDiscard_aux_nat (A B m r : ℕ) (hm : 0 < m) :
    ((Finset.Icc A B).filter (fun n : ℕ => n ≡ r [MOD m])).card ≤ B / m + 1 - A / m := by
  have h : ((Finset.Icc A B).filter (fun n : ℕ => n ≡ r [MOD m])).card
      ≤ (Finset.Icc (A / m) (B / m)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n / m)
    · intro n hn
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hn
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨Nat.div_le_div_right hn.1.1, Nat.div_le_div_right hn.1.2⟩
    · intro n hn n' hn' hnn
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hn hn'
      have e1 := Nat.div_add_mod n m
      have e2 := Nat.div_add_mod n' m
      have hmod : n % m = n' % m := hn.2.trans hn'.2.symm
      simp only at hnn
      rw [← e1, ← e2, hnn, hmod]
  simpa using h

theorem SquareDiscard_aux_real (N : ℝ) (hN : 1 ≤ N) (m r : ℕ) (hm : 0 < m) :
    (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => n ≡ r [MOD m])).card : ℝ)
      ≤ N / m + 2 := by
  have h1 := SquareDiscard_aux_nat ⌈N⌉₊ ⌊2 * N⌋₊ m r hm
  have hAB : ⌈N⌉₊ ≤ ⌊2 * N⌋₊ := by
    apply Nat.ceil_le.2
    have := Nat.lt_floor_add_one (2 * N)
    linarith
  have hdiv : ⌈N⌉₊ / m ≤ ⌊2 * N⌋₊ / m := Nat.div_le_div_right hAB
  set c := ((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => n ≡ r [MOD m])).card
  have h2 : c + ⌈N⌉₊ / m ≤ ⌊2 * N⌋₊ / m + 1 := by omega
  have h3 : (c : ℝ) + ((⌈N⌉₊ / m : ℕ) : ℝ) ≤ ((⌊2 * N⌋₊ / m : ℕ) : ℝ) + 1 := by exact_mod_cast h2
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have e1 : ((⌈N⌉₊ / m : ℕ) : ℝ) ≥ N / m - 1 := by
    have h4 : (⌈N⌉₊ / m : ℕ) = ⌊((⌈N⌉₊ : ℕ) : ℝ) / m⌋₊ := (Nat.floor_div_eq_div _ _).symm
    rw [h4]
    have h5 := Nat.sub_one_lt_floor (((⌈N⌉₊ : ℕ) : ℝ) / m)
    have h6 : N / m ≤ ((⌈N⌉₊ : ℕ) : ℝ) / m := div_le_div_of_nonneg_right (Nat.le_ceil N) hmR.le
    linarith
  have e2 : ((⌊2 * N⌋₊ / m : ℕ) : ℝ) ≤ 2 * N / m := by
    have h7 : ((⌊2 * N⌋₊ / m : ℕ) : ℝ) ≤ ((⌊2 * N⌋₊ : ℕ) : ℝ) / m := Nat.cast_div_le
    have h8 : ((⌊2 * N⌋₊ : ℕ) : ℝ) / m ≤ 2 * N / m :=
      div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) hmR.le
    linarith
  have e3 : 2 * N / m = 2 * (N / m) := by ring
  linarith

theorem SquareDiscard_aux_class (N : ℝ) (hN : 1 ≤ N) (q d : ℕ) (hq : 0 < q) (hd : 0 < d)
    (a : ℕ) (ha : Nat.Coprime a q) :
    (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => d ^ 2 ∣ n ∧ n ≡ a [MOD q])).card : ℝ)
      ≤ N / ((d : ℝ) ^ 2 * q) + 2 := by
  by_cases hE : ((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => d ^ 2 ∣ n ∧ n ≡ a [MOD q])) = ∅
  · rw [hE]
    simp only [Finset.card_empty, Nat.cast_zero]
    have : (0 : ℝ) ≤ N / ((d : ℝ) ^ 2 * q) := by positivity
    linarith
  · obtain ⟨n0, hn0⟩ := Finset.nonempty_iff_ne_empty.2 hE
    rw [Finset.mem_filter] at hn0
    obtain ⟨_, hd0, hq0⟩ := hn0
    have hcop : Nat.Coprime n0 q := by
      have := Nat.ModEq.gcd_eq hq0
      rw [Nat.Coprime, this]; exact ha
    have hdq : Nat.Coprime d q :=
      Nat.Coprime.coprime_dvd_left (dvd_trans (dvd_pow_self d two_ne_zero) hd0) hcop
    have hd2q : Nat.Coprime (d ^ 2) q := Nat.Coprime.pow_left 2 hdq
    have hsub : ((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => d ^ 2 ∣ n ∧ n ≡ a [MOD q]))
        ⊆ ((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => n ≡ n0 [MOD d ^ 2 * q])) := by
      intro n hn
      rw [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, ?_⟩
      obtain ⟨hn1, hn2⟩ := hn.2
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hd2q]
      refine ⟨?_, hn2.trans hq0.symm⟩
      exact (Nat.modEq_zero_iff_dvd.2 hn1).trans (Nat.modEq_zero_iff_dvd.2 hd0).symm
    have hmpos : 0 < d ^ 2 * q := by positivity
    have h1 := SquareDiscard_aux_real N hN (d ^ 2 * q) n0 hmpos
    have h2 := Finset.card_le_card hsub
    have h3 : (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => d ^ 2 ∣ n ∧ n ≡ a [MOD q])).card : ℝ)
        ≤ ((((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => n ≡ n0 [MOD d ^ 2 * q])).card : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h1
    linarith

theorem SquareDiscard_aux_tail_ind (k : ℕ) (M : ℕ) (hM : k ≤ M) :
    (∑ d ∈ Finset.Icc 1 M, if k < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0) + 2 / ((M : ℝ) + 1)
      ≤ 2 / ((k : ℝ) + 1) := by
  induction M, hM using Nat.le_induction with
  | base =>
    have : (∑ d ∈ Finset.Icc 1 k, if k < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      rw [Finset.mem_Icc] at hd
      rw [if_neg (by omega)]
    rw [this]; simp
  | succ M hM ih =>
    rw [Finset.sum_Icc_succ_top (by omega), if_pos (by omega)]
    push_cast
    have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have key : (1 : ℝ) / ((M : ℝ) + 1) ^ 2 + 2 / ((M : ℝ) + 1 + 1) ≤ 2 / ((M : ℝ) + 1) := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (M : ℝ), hM1]
    linarith

theorem SquareDiscard_aux_tail (D : ℝ) (hD : 1 ≤ D) (M : ℕ) :
    (∑ d ∈ (Finset.Icc 1 M).filter (fun d : ℕ => D < d), (1 : ℝ) / (d : ℝ) ^ 2) ≤ 2 / D := by
  have hD0 : (0 : ℝ) ≤ D := by linarith
  have hfl : (D : ℝ) < (⌊D⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one D
  have hDpos : (0 : ℝ) < D := by linarith
  have hk : 2 / ((⌊D⌋₊ : ℝ) + 1) ≤ 2 / D := by
    apply div_le_div_of_nonneg_left (by norm_num) hDpos hfl.le
  have hfilt : (Finset.Icc 1 M).filter (fun d : ℕ => D < d)
      = (Finset.Icc 1 M).filter (fun d : ℕ => ⌊D⌋₊ < d) := by
    apply Finset.filter_congr
    intro d _
    rw [Nat.floor_lt hD0]
  rw [hfilt, Finset.sum_filter]
  by_cases hM : ⌊D⌋₊ ≤ M
  · have := SquareDiscard_aux_tail_ind ⌊D⌋₊ M hM
    have h0 : (0 : ℝ) ≤ 2 / ((M : ℝ) + 1) := by positivity
    linarith
  · have : (∑ d ∈ Finset.Icc 1 M, if ⌊D⌋₊ < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      rw [Finset.mem_Icc] at hd
      rw [if_neg (by omega)]
    rw [this]
    have : (0 : ℝ) ≤ 2 / D := by positivity
    linarith

theorem square_discard (N Q D : ℝ) (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hD : 1 ≤ D) (a : ℕ → ℕ)
    (ha : ∀ q, Nat.Coprime (a q) q) :
    (∑ q ∈ Spec.dyadic Q, ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun d : ℕ => D < d),
        (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => d ^ 2 ∣ n ∧ n ≡ a q [MOD q])).card : ℝ))
      ≤ 4 * N / D + 2 * Q * Real.sqrt (2 * N) + 2 * Real.sqrt (2 * N) := by
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hS : 0 ≤ Real.sqrt (2 * N) := Real.sqrt_nonneg _
  -- number of d
  have hcd : (((Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun d : ℕ => D < d)).card : ℝ)
      ≤ Real.sqrt (2 * N) := by
    have h1 := Finset.card_filter_le (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊) (fun d : ℕ => D < d)
    have h2 : (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).card = ⌊Real.sqrt (2 * N)⌋₊ := by simp
    have h3 : ((⌊Real.sqrt (2 * N)⌋₊ : ℕ) : ℝ) ≤ Real.sqrt (2 * N) := Nat.floor_le hS
    have h4 : (((Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun d : ℕ => D < d)).card : ℝ)
        ≤ ((⌊Real.sqrt (2 * N)⌋₊ : ℕ) : ℝ) := by
      have h1' : ((Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun d : ℕ => D < d)).card ≤ ⌊Real.sqrt (2 * N)⌋₊ := h1.trans h2.le
      exact_mod_cast h1'
    linarith
  -- number of q
  have hcq : ((Spec.dyadic Q).card : ℝ) ≤ Q + 1 := by
    unfold Spec.dyadic
    rw [Nat.card_Ioc]
    have h1 : ⌊2 * Q⌋₊ ≤ 2 * ⌊Q⌋₊ + 1 := by
      have := Nat.lt_floor_add_one Q
      have h2 : ((⌊2 * Q⌋₊ : ℕ) : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
      have h3 : ((⌊2 * Q⌋₊ : ℕ) : ℝ) < 2 * (⌊Q⌋₊ : ℝ) + 2 := by linarith
      have h4 : ((⌊2 * Q⌋₊ : ℕ) : ℝ) < ((2 * ⌊Q⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith
      have := Nat.cast_lt.1 h4
      omega
    have h5 : ⌊Q⌋₊ ≤ ⌊2 * Q⌋₊ := Nat.floor_le_floor (by linarith)
    have h6 : ((⌊2 * Q⌋₊ - ⌊Q⌋₊ : ℕ) : ℝ) = (⌊2 * Q⌋₊ : ℝ) - (⌊Q⌋₊ : ℝ) := Nat.cast_sub h5
    have h7 : ((⌊2 * Q⌋₊ : ℕ) : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
    have h8 := Nat.sub_one_lt_floor Q
    linarith
  -- each q term
  have hinner : ∀ q ∈ Spec.dyadic Q,
      (∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun d : ℕ => D < d),
        (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => d ^ 2 ∣ n ∧ n ≡ a q [MOD q])).card : ℝ))
      ≤ 2 * N / (Q * D) + 2 * Real.sqrt (2 * N) := by
    intro q hq
    unfold Spec.dyadic at hq
    rw [Finset.mem_Ioc] at hq
    have hq1 : ⌊Q⌋₊ < q := hq.1
    have hqQ : Q < (q : ℝ) := by
      have := Nat.lt_floor_add_one Q
      have h2 : ((⌊Q⌋₊ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      push_cast at h2
      linarith
    have hqpos : (0 : ℝ) < q := by linarith
    have hqn : 0 < q := by exact_mod_cast hqpos
    calc (∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun d : ℕ => D < d),
        (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => d ^ 2 ∣ n ∧ n ≡ a q [MOD q])).card : ℝ))
        ≤ ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun d : ℕ => D < d),
            ((N / q) * ((1 : ℝ) / (d : ℝ) ^ 2) + 2) := by
          apply Finset.sum_le_sum
          intro d hd
          rw [Finset.mem_filter, Finset.mem_Icc] at hd
          have hdn : 0 < d := by omega
          have hdR : (0 : ℝ) < d := by exact_mod_cast hdn
          have := SquareDiscard_aux_class N hN q d hqn hdn (a q) (ha q)
          have e : N / ((d : ℝ) ^ 2 * q) = (N / q) * ((1 : ℝ) / (d : ℝ) ^ 2) := by
            field_simp
          linarith
      _ = (N / q) * (∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun d : ℕ => D < d),
            (1 : ℝ) / (d : ℝ) ^ 2) + 2 * (((Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter
              (fun d : ℕ => D < d)).card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [mul_comm]
      _ ≤ 2 * N / (Q * D) + 2 * Real.sqrt (2 * N) := by
          have ht := SquareDiscard_aux_tail D hD (⌊Real.sqrt (2 * N)⌋₊)
          have hNq : N / q ≤ N / Q := div_le_div_of_nonneg_left (by linarith) hQ0 hqQ.le
          have hNq0 : 0 ≤ N / (q : ℝ) := by positivity
          have h1 : (N / q) * (∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun d : ℕ => D < d),
            (1 : ℝ) / (d : ℝ) ^ 2) ≤ (N / Q) * (2 / D) := by
            apply mul_le_mul hNq ht (by positivity) (by positivity)
          have e : (N / Q) * (2 / D) = 2 * N / (Q * D) := by field_simp
          linarith
  calc (∑ q ∈ Spec.dyadic Q, ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun d : ℕ => D < d),
        (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => d ^ 2 ∣ n ∧ n ≡ a q [MOD q])).card : ℝ))
      ≤ ∑ q ∈ Spec.dyadic Q, (2 * N / (Q * D) + 2 * Real.sqrt (2 * N)) :=
        Finset.sum_le_sum hinner
    _ = ((Spec.dyadic Q).card : ℝ) * (2 * N / (Q * D) + 2 * Real.sqrt (2 * N)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q + 1) * (2 * N / (Q * D) + 2 * Real.sqrt (2 * N)) := by
        apply mul_le_mul_of_nonneg_right hcq (by positivity)
    _ ≤ 4 * N / D + 2 * Q * Real.sqrt (2 * N) + 2 * Real.sqrt (2 * N) := by
        have e1 : (Q + 1) * (2 * N / (Q * D)) ≤ 4 * N / D := by
          have : (Q + 1) * (2 * N / (Q * D)) = (Q + 1) / Q * (2 * N / D) := by field_simp
          rw [this]
          have h1 : (Q + 1) / Q ≤ 2 := by rw [div_le_iff₀ hQ0]; linarith
          have h2 : 0 ≤ 2 * N / D := by positivity
          calc (Q + 1) / Q * (2 * N / D) ≤ 2 * (2 * N / D) := mul_le_mul_of_nonneg_right h1 h2
            _ = 4 * N / D := by ring
        nlinarith

end DigitSums.H1
