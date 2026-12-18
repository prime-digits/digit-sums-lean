import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace RamanujanFormulaAux

lemma geom (m : ℕ) (hm : 1 ≤ m) (n : ℤ) :
    ∑ j ∈ Finset.range m, Spec.e ((j : ℝ) * n / m) = if (m : ℤ) ∣ n then (m : ℂ) else 0 := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) / m : ℝ)) with hz
  have hterm : ∀ j : ℕ, Spec.e ((j : ℝ) * n / m) = z ^ j := by
    intro j
    simp only [Spec.e, hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  have hzm : z ^ m = 1 := by
    rw [hz, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨n, ?_⟩
    push_cast
    field_simp
  by_cases h : (m : ℤ) ∣ n
  · rw [if_pos h]
    obtain ⟨c, hc⟩ := h
    have : z = 1 := by
      rw [hz, Complex.exp_eq_one_iff]
      refine ⟨c, ?_⟩
      rw [hc]; push_cast
      field_simp
    simp [this]
  · rw [if_neg h]
    have hne : z ≠ 1 := by
      intro h1
      rw [hz, Complex.exp_eq_one_iff] at h1
      obtain ⟨c, hc⟩ := h1
      apply h
      refine ⟨c, ?_⟩
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero]
      have : ((n : ℂ)) = (m : ℂ) * c := by
        push_cast at hc
        field_simp at hc
        exact hc
      exact_mod_cast this
    rw [geom_sum_eq hne, hzm]
    simp

lemma coprime_ind (r k : ℕ) (hr : 1 ≤ r) :
    (if Nat.Coprime k r then (1 : ℂ) else 0) =
      ∑ d ∈ r.divisors.filter (fun d => d ∣ k), (ArithmeticFunction.moebius d : ℂ) := by
  have hr0 : r ≠ 0 := by omega
  have hset : r.divisors.filter (fun d => d ∣ k) = (Nat.gcd k r).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, h1⟩, Nat.gcd_ne_zero_right hr0⟩
    · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, hr0⟩, h1⟩
  rw [hset]
  have hg : (Nat.gcd k r) ≠ 0 := Nat.gcd_ne_zero_right hr0
  have key : ∑ d ∈ (Nat.gcd k r).divisors, (ArithmeticFunction.moebius d : ℤ) =
      if Nat.gcd k r = 1 then 1 else 0 := by
    have := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd k r))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at this
    simpa using this
  have key2 := congrArg (fun z : ℤ => (z : ℂ)) key
  simp only [Int.cast_sum] at key2
  rw [key2]
  simp [Nat.Coprime]

lemma inner (r d : ℕ) (hd : d ∣ r) (hr : 1 ≤ r) (n : ℤ) :
    ∑ k ∈ (Finset.range r).filter (fun k => d ∣ k), Spec.e ((k : ℝ) * n / r)
      = if ((r / d : ℕ) : ℤ) ∣ n then ((r / d : ℕ) : ℂ) else 0 := by
  obtain ⟨m, hm⟩ := hd
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hrd : r / d = m := by rw [hm]; exact Nat.mul_div_cancel_left m hdpos
  rw [hrd, ← geom m (by omega) n]
  have himg : (Finset.range r).filter (fun k => d ∣ k) =
      (Finset.range m).image (fun j => d * j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, j, rfl⟩
      refine ⟨j, ?_, rfl⟩
      rw [hm] at hk
      exact lt_of_mul_lt_mul_left hk (Nat.zero_le _)
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, ⟨j, rfl⟩⟩
      rw [hm]; exact Nat.mul_lt_mul_of_pos_left hj hdpos
  rw [himg, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hdpos h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have : (r : ℝ) = d * m := by rw [hm]; push_cast; ring
  rw [this]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  push_cast
  field_simp

end RamanujanFormulaAux

theorem ramanujan_eq (r : ℕ) (hr : 1 ≤ r) (n : ℤ) :
    ramanujan r n = ∑ d ∈ r.divisors.filter (fun d : ℕ => (d : ℤ) ∣ n),
      (d : ℂ) * (ArithmeticFunction.moebius (r / d) : ℂ) := by
  have step1 : ramanujan r n = ∑ k ∈ Finset.range r,
      (if Nat.Coprime k r then (1 : ℂ) else 0) * Spec.e ((k : ℝ) * n / r) := by
    unfold ramanujan
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have step2 : ramanujan r n = ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℂ) *
      ∑ k ∈ (Finset.range r).filter (fun k => d ∣ k), Spec.e ((k : ℝ) * n / r) := by
    rw [step1]
    simp_rw [RamanujanFormulaAux.coprime_ind r _ hr, Finset.sum_mul, Finset.sum_filter,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [step2]
  have step3 : ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℂ) *
      ∑ k ∈ (Finset.range r).filter (fun k => d ∣ k), Spec.e ((k : ℝ) * n / r)
      = ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℂ) *
        (if ((r / d : ℕ) : ℤ) ∣ n then ((r / d : ℕ) : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [RamanujanFormulaAux.inner r d (Nat.dvd_of_mem_divisors hd) hr n]
  rw [step3]
  rw [← Nat.sum_div_divisors r (fun d => (ArithmeticFunction.moebius d : ℂ) *
        (if ((r / d : ℕ) : ℤ) ∣ n then ((r / d : ℕ) : ℂ) else 0))]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdr : r / (r / d) = d := Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega)
  simp only [hdr]
  split_ifs <;> simp [mul_comm]

end DigitSums.H1
