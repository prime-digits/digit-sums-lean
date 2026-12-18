import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace LandauPhiAux

lemma tot_prod (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    (Nat.totient (∏ p ∈ t, p) : ℝ) = ∏ p ∈ t, ((p : ℝ) - 1) := by
  have h := Nat.totient_mul_prod_primeFactors (∏ p ∈ t, p)
  rw [Nat.primeFactors_prod ht] at h
  have hm : 0 < ∏ p ∈ t, p := Finset.prod_pos fun p hp => (ht p hp).pos
  have h2 : Nat.totient (∏ p ∈ t, p) = ∏ p ∈ t, (p - 1) := by
    apply Nat.eq_of_mul_eq_mul_left hm
    rw [mul_comm] at h
    rw [h]
  rw [h2]
  push_cast
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (ht p hp).one_le]; simp

lemma ratio_eq (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) / Nat.totient n = ∑ t ∈ n.primeFactors.powerset, ∏ p ∈ t, (1 / ((p : ℝ) - 1)) := by
  have h := Nat.totient_mul_prod_primeFactors n
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hP : ∀ p ∈ n.primeFactors, (1 : ℝ) < p := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hP1 : ∀ p ∈ n.primeFactors, ((p : ℝ) - 1) ≠ 0 := fun p hp => by
    have := hP p hp; linarith
  have hPp : ∀ p ∈ n.primeFactors, (p : ℝ) ≠ 0 := fun p hp => by
    have := hP p hp; linarith
  have hprod1 : (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP1
  have hprod0 : (∏ p ∈ n.primeFactors, (p : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hPp
  have hc : ((Nat.totient n : ℝ)) * ∏ p ∈ n.primeFactors, (p : ℝ)
      = (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_prod] at this
    rw [this]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]; simp
  have htot : (Nat.totient n : ℝ) ≠ 0 := by
    have : 0 < Nat.totient n := Nat.totient_pos.mpr hn
    positivity
  have h3 : (n : ℝ) / Nat.totient n = (∏ p ∈ n.primeFactors, (p : ℝ)) /
      ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    rw [div_eq_div_iff htot hprod1]
    linarith
  rw [h3, ← Finset.prod_div_distrib]
  rw [← Finset.prod_one_add (s := n.primeFactors) (f := fun p : ℕ => 1 / ((p : ℝ) - 1))]
  refine Finset.prod_congr rfl fun p hp => ?_
  have := hP1 p hp
  field_simp
  ring

lemma ratio_le (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) / Nat.totient n ≤ ∑ e ∈ n.divisors, 1 / (Nat.totient e : ℝ) := by
  rw [ratio_eq n hn]
  have hprime : ∀ t ∈ n.primeFactors.powerset, ∀ p ∈ t, p.Prime := fun t ht p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht hp)
  have step : ∀ t ∈ n.primeFactors.powerset,
      ∏ p ∈ t, (1 / ((p : ℝ) - 1)) = 1 / (Nat.totient (∏ p ∈ t, p) : ℝ) := by
    intro t ht
    rw [tot_prod t (hprime t ht), one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => by simp
  rw [Finset.sum_congr rfl step]
  have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro a ha b hb hab
    have h1 := Nat.primeFactors_prod (hprime a ha)
    have h2 := Nat.primeFactors_prod (hprime b hb)
    simp only at hab
    rw [← h1, ← h2, hab]
  rw [← Finset.sum_image (f := fun e : ℕ => 1 / (Nat.totient e : ℝ)) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht)).trans
      (Nat.prod_primeFactors_dvd n)
  · intros; positivity

lemma inv_sq_sum (N : ℕ) : ∑ k ∈ Finset.Icc 1 N, 1 / ((k : ℝ) ^ 2) ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  have : Finset.Icc 1 N = Finset.Ioo 0 (N + 1) := by
    ext x; simp [Finset.mem_Icc, Finset.mem_Ioo]; omega
  rw [this]
  simpa [one_div] using h.trans (by norm_num)

lemma mult_card (M e : ℕ) (he : 1 ≤ e) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 M) :
    ((S.filter (fun d => e ∣ d)).card : ℝ) ≤ (M : ℝ) / e := by
  have hsub : S.filter (fun d => e ∣ d) ⊆ (Finset.Icc 1 (M / e)).image (fun k => e * k) := by
    intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨hdS, k, rfl⟩ := hd
    have h1 := Finset.mem_Icc.mp (hS hdS)
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at h1
      · exact h
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h1.2)
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  calc ((S.filter (fun d => e ∣ d)).card : ℝ) ≤ ((M / e : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ (M : ℝ) / e := Nat.cast_div_le

lemma mult_sq (N e : ℕ) (he : 1 ≤ e) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => e ∣ d), 1 / ((d : ℝ) ^ 2) ≤ 2 / (e : ℝ) ^ 2 := by
  have hsub : (Finset.Icc 1 N).filter (fun d => e ∣ d) ⊆ (Finset.Icc 1 N).image (fun k => e * k) := by
    intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨hdS, k, rfl⟩ := hd
    have h1 := Finset.mem_Icc.mp hdS
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at h1
      · exact h
    · calc k ≤ e * k := Nat.le_mul_of_pos_left k he
        _ ≤ N := h1.2
  have hinj : Set.InjOn (fun k => e * k) (Finset.Icc 1 N : Set ℕ) := by
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left he h
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  calc ∑ d ∈ (Finset.Icc 1 N).filter (fun d => e ∣ d), 1 / ((d : ℝ) ^ 2)
      ≤ ∑ d ∈ (Finset.Icc 1 N).image (fun k => e * k), 1 / ((d : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ k ∈ Finset.Icc 1 N, 1 / (((e * k : ℕ) : ℝ) ^ 2) := Finset.sum_image hinj
    _ = (1 / (e : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 N, 1 / ((k : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast
        rw [mul_pow]
        field_simp
    _ ≤ (1 / (e : ℝ) ^ 2) * 2 := by
        apply mul_le_mul_of_nonneg_left (inv_sq_sum N) (by positivity)
    _ = 2 / (e : ℝ) ^ 2 := by ring

lemma S_bound (N : ℕ) : ∑ d ∈ Finset.Icc 1 N, 1 / ((d : ℝ) * Nat.totient d) ≤ 4 := by
  have h1 : ∀ d ∈ Finset.Icc 1 N, 1 / ((d : ℝ) * Nat.totient d)
      ≤ ∑ e ∈ d.divisors, 1 / ((d : ℝ) ^ 2) * (1 / (Nat.totient e : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
    have htot : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd1
    rw [← Finset.mul_sum]
    have := ratio_le d hd1
    have e1 : 1 / ((d : ℝ) * Nat.totient d) = 1 / ((d : ℝ) ^ 2) * ((d : ℝ) / Nat.totient d) := by
      field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm' (t' := Finset.Icc 1 N)
    (s' := fun e => (Finset.Icc 1 N).filter (fun d => e ∣ d))]
  · have h2 : ∀ e ∈ Finset.Icc 1 N,
        ∑ d ∈ (Finset.Icc 1 N).filter (fun d => e ∣ d), 1 / ((d : ℝ) ^ 2) * (1 / (Nat.totient e : ℝ))
        ≤ 2 / (e : ℝ) ^ 2 := by
      intro e he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      rw [← Finset.sum_mul]
      have ht : (1 : ℝ) ≤ Nat.totient e := by exact_mod_cast Nat.totient_pos.mpr he1
      calc (∑ d ∈ (Finset.Icc 1 N).filter (fun d => e ∣ d), 1 / ((d : ℝ) ^ 2)) * (1 / (Nat.totient e : ℝ))
          ≤ (2 / (e : ℝ) ^ 2) * 1 := by
            apply mul_le_mul (mult_sq N e he1) _ (by positivity) (by positivity)
            rw [div_le_one (by linarith)]; exact ht
        _ = 2 / (e : ℝ) ^ 2 := by ring
    refine (Finset.sum_le_sum h2).trans ?_
    have : ∑ e ∈ Finset.Icc 1 N, 2 / (e : ℝ) ^ 2
        = 2 * ∑ e ∈ Finset.Icc 1 N, 1 / ((e : ℝ) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
    rw [this]
    linarith [inv_sq_sum N]
  · intro d e
    simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, hd2⟩, hed, hd0⟩
      have h1 := Nat.le_of_dvd (by omega) hed
      have h2 := Nat.pos_of_dvd_of_pos hed (by omega)
      exact ⟨⟨⟨hd1, hd2⟩, hed⟩, h2, by omega⟩
    · rintro ⟨⟨⟨hd1, hd2⟩, hed⟩, he1, he2⟩
      exact ⟨⟨hd1, hd2⟩, hed, by omega⟩

lemma dyadic_bound (Q : ℝ) (hQ : 1 ≤ Q) :
    (∑ q ∈ Spec.dyadic Q, 1 / (Nat.totient q : ℝ)) ≤ 8 := by
  set M := ⌊2 * Q⌋₊ with hM
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hsub : Spec.dyadic Q ⊆ Finset.Icc 1 M := by
    intro q hq
    unfold Spec.dyadic at hq
    rw [Finset.mem_Ioc] at hq
    rw [Finset.mem_Icc]
    exact ⟨by omega, hq.2⟩
  have h1 : ∀ q ∈ Spec.dyadic Q, 1 / (Nat.totient q : ℝ)
      ≤ (1 / Q) * ∑ e ∈ q.divisors, 1 / (Nat.totient e : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
    have hqQ : Q ≤ q := by
      unfold Spec.dyadic at hq
      rw [Finset.mem_Ioc] at hq
      have := hq.1
      have h2 : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
      have h3 : (⌊Q⌋₊ : ℝ) + 1 ≤ q := by exact_mod_cast this
      linarith
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq1
    have htot : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq1
    have := ratio_le q hq1
    have e1 : 1 / (Nat.totient q : ℝ) = (1 / (q : ℝ)) * ((q : ℝ) / Nat.totient q) := by
      field_simp
    rw [e1]
    calc (1 / (q : ℝ)) * ((q : ℝ) / Nat.totient q)
        ≤ (1 / Q) * ((q : ℝ) / Nat.totient q) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact one_div_le_one_div_of_le hQ0 hqQ
      _ ≤ (1 / Q) * ∑ e ∈ q.divisors, 1 / (Nat.totient e : ℝ) :=
          mul_le_mul_of_nonneg_left this (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.Icc 1 M)
    (s' := fun e => (Spec.dyadic Q).filter (fun d => e ∣ d))]
  · have h2 : ∀ e ∈ Finset.Icc 1 M,
        ∑ q ∈ (Spec.dyadic Q).filter (fun d => e ∣ d), 1 / (Nat.totient e : ℝ)
        ≤ 2 * Q * (1 / ((e : ℝ) * Nat.totient e)) := by
      intro e he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have he' : (0 : ℝ) < e := by exact_mod_cast he1
      have htot : (0 : ℝ) < Nat.totient e := by exact_mod_cast Nat.totient_pos.mpr he1
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc := mult_card M e he1 _ hsub
      have hM2 : (M : ℝ) ≤ 2 * Q := Nat.floor_le (by positivity)
      calc ((Finset.filter (fun d => e ∣ d) (Spec.dyadic Q)).card : ℝ) * (1 / (Nat.totient e : ℝ))
          ≤ (2 * Q / e) * (1 / (Nat.totient e : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact hc.trans (div_le_div_of_nonneg_right hM2 he'.le)
        _ = 2 * Q * (1 / ((e : ℝ) * Nat.totient e)) := by field_simp
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h2) (by positivity)).trans ?_
    rw [← Finset.mul_sum]
    have hS := S_bound M
    calc (1 / Q) * (2 * Q * ∑ e ∈ Finset.Icc 1 M, 1 / ((e : ℝ) * Nat.totient e))
        = 2 * ∑ e ∈ Finset.Icc 1 M, 1 / ((e : ℝ) * Nat.totient e) := by field_simp
      _ ≤ 8 := by linarith
  · intro q e
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨hq, hed, hq0⟩
      have hq' := hsub hq
      rw [Finset.mem_Icc] at hq'
      have h1 := Nat.le_of_dvd (by omega) hed
      have h2 := Nat.pos_of_dvd_of_pos hed (by omega)
      exact ⟨⟨hq, hed⟩, h2, by omega⟩
    · rintro ⟨⟨hq, hed⟩, he1, he2⟩
      have hq' := hsub hq
      rw [Finset.mem_Icc] at hq'
      exact ⟨hq, hed, by omega⟩

end LandauPhiAux

theorem landau_dyadic : ∃ C : ℝ, ∀ Q : ℝ, 1 ≤ Q → (∑ q ∈ Spec.dyadic Q, 1 / (Nat.totient q : ℝ)) ≤ C :=
  ⟨8, fun Q hQ => LandauPhiAux.dyadic_bound Q hQ⟩

end DigitSums.H1
