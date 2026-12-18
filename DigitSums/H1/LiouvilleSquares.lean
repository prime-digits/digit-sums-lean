import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace LiouvilleSquaresAux

open ArithmeticFunction
open scoped ArithmeticFunction.Omega ArithmeticFunction.Moebius

def lam : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else (-1 : ℤ) ^ (Ω n), by simp⟩

def sqf : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩

lemma lam_apply (n : ℕ) : lam n = if n = 0 then 0 else (-1 : ℤ) ^ (Ω n) := rfl
lemma sqf_apply (n : ℕ) : sqf n = if n ≠ 0 ∧ IsSquare n then 1 else 0 := rfl

lemma lam_mult : lam.IsMultiplicative := by
  refine ⟨by simp [lam_apply], ?_⟩
  intro m n _
  rcases eq_or_ne m 0 with rfl | hm
  · simp [lam_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [lam_apply]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  simp [lam_apply, hm, hn, hmn, cardFactors_mul hm hn, pow_add]

lemma isSquare_of_coprime_mul {m n : ℕ} (h : Nat.Coprime m n) (hs : IsSquare (m * n)) :
    IsSquare m := by
  obtain ⟨r, hr⟩ := hs
  have : m * n = r ^ 2 := by rw [hr]; ring
  obtain ⟨d, hd⟩ := _root_.exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h) this
  exact ⟨d, by rw [hd]; ring⟩

lemma sqf_mult : sqf.IsMultiplicative := by
  refine ⟨by simp [sqf_apply], ?_⟩
  intro m n h
  rcases eq_or_ne m 0 with rfl | hm
  · simp [sqf_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sqf_apply]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [sqf_apply, ne_eq, hm, hn, hmn, not_false_eq_true, true_and]
  by_cases hsm : IsSquare m <;> by_cases hsn : IsSquare n
  · obtain ⟨a, ha⟩ := id hsm; obtain ⟨b, hb⟩ := id hsn
    have : IsSquare (m * n) := ⟨a * b, by rw [ha, hb]; ring⟩
    simp [hsm, hsn, this]
  · have : ¬ IsSquare (m * n) := fun hh => hsn (isSquare_of_coprime_mul h.symm (by rwa [mul_comm] at hh))
    simp [*]
  · have : ¬ IsSquare (m * n) := fun hh => hsm (isSquare_of_coprime_mul h hh)
    simp [*]
  · have : ¬ IsSquare (m * n) := fun hh => hsm (isSquare_of_coprime_mul h hh)
    simp [*]

lemma isSquare_prime_pow_iff {p i : ℕ} (hp : p.Prime) : IsSquare (p ^ i) ↔ Even i := by
  constructor
  · rintro ⟨r, hr⟩
    have hr0 : r ∣ p ^ i := ⟨r, hr⟩
    obtain ⟨j, hj, hrj⟩ := (Nat.dvd_prime_pow hp).1 hr0
    rw [hrj, ← pow_add] at hr
    have := Nat.pow_right_injective hp.two_le hr
    exact ⟨j, this⟩
  · rintro ⟨j, hj⟩
    exact ⟨p ^ j, by rw [hj, pow_add]⟩

lemma moeb_sum {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∑ j ∈ range (k + 1), (if Even (k - j) then (μ (p ^ j) : ℤ) else 0) =
      if Even k then 1 else -1 := by
  rcases k with _ | k
  · simp
  rw [Finset.sum_range_succ', Finset.sum_range_succ' _ (k)]
  have h0 : ∀ j ∈ range k, (if Even (k + 1 - (j + 1 + 1)) then (μ (p ^ (j + 1 + 1)) : ℤ) else 0) = 0 := by
    intro j _
    rw [moebius_apply_prime_pow hp (by omega)]
    simp
  rw [Finset.sum_eq_zero h0]
  rw [moebius_apply_prime_pow hp (by omega)]
  simp only [pow_one, Nat.add_sub_cancel, pow_zero, zero_add, Nat.sub_zero, moebius_apply_one,
    pow_one, ite_true]
  by_cases he : Even k <;> simp [Nat.even_add_one, he]

lemma sqf_mul_apply (n : ℕ) :
    (sqf * μ) n = ∑ d ∈ n.divisors, sqf d * (μ (n / d) : ℤ) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => sqf a * (μ b : ℤ))]

lemma eq_on_pp {p : ℕ} (hp : p.Prime) (k : ℕ) : lam (p ^ k) = (sqf * μ) (p ^ k) := by
  rw [sqf_mul_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  have : ∀ i ∈ range (k + 1), sqf ((⟨(p ^ ·), Nat.pow_right_injective hp.two_le⟩ : ℕ ↪ ℕ) i) *
      (μ (p ^ k / (⟨(p ^ ·), Nat.pow_right_injective hp.two_le⟩ : ℕ ↪ ℕ) i) : ℤ) =
      if Even i then (μ (p ^ (k - i)) : ℤ) else 0 := by
    intro i hi
    have hik : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
    simp only [Function.Embedding.coeFn_mk, sqf_apply]
    rw [Nat.pow_div hik hp.pos]
    by_cases h : Even i <;> simp [isSquare_prime_pow_iff hp, h, hp.ne_zero]
  rw [Finset.sum_congr rfl this, ← Finset.sum_range_reflect]
  have h2 : ∀ j ∈ range (k + 1), (if Even (k + 1 - 1 - j) then (μ (p ^ (k - (k + 1 - 1 - j))) : ℤ) else 0)
      = (if Even (k - j) then (μ (p ^ j) : ℤ) else 0) := by
    intro j hj
    have : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    have e : k + 1 - 1 - j = k - j := by omega
    rw [e]; congr 3; omega
  rw [Finset.sum_congr rfl h2, moeb_sum hp, lam_apply, if_neg (pow_ne_zero _ hp.ne_zero),
    cardFactors_apply_prime_pow hp]
  by_cases h : Even k
  · simp [h, h.neg_one_pow]
  · simp [h, Nat.not_even_iff_odd.mp h |>.neg_one_pow]

lemma lam_eq : lam = sqf * μ := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ lam_mult _
    (sqf_mult.mul isMultiplicative_moebius)]
  intro p i hp
  exact eq_on_pp hp i

end LiouvilleSquaresAux

open LiouvilleSquaresAux in
theorem liouville_eq_sum (n : ℕ) (hn : 1 ≤ n) :
    Spec.liouville n = ∑ d ∈ n.divisors.filter (fun d => IsSquare d),
      (ArithmeticFunction.moebius (n / d) : ℂ) := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => (f n : ℂ)) lam_eq
  rw [sqf_mul_apply] at h
  have hn0 : n ≠ 0 := by omega
  have hl : (lam n : ℂ) = Spec.liouville n := by
    simp [lam_apply, hn0, Spec.liouville]
  rw [← hl, h]
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  simp only [sqf_apply, hd0, ne_eq, not_false_eq_true, true_and]
  by_cases hs : IsSquare d <;> simp [hs]

end DigitSums.H1
