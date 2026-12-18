import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

/-- M0 = μ restricted to [1, U]. -/
def M0 (U : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≤ U then ArithmeticFunction.moebius n else 0, by simp⟩

lemma vanish_mul {f g : ArithmeticFunction ℤ} {A B : ℕ}
    (hf : ∀ n, n < A → f n = 0) (hg : ∀ n, n < B → g n = 0) :
    ∀ n, n < A * B → (f * g) n = 0 := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  rintro ⟨a, b⟩ hab
  rw [Nat.mem_divisorsAntidiagonal] at hab
  obtain ⟨hab, hn0⟩ := hab
  show f a * g b = 0
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hab; exact hn0 hab.symm)
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hab; exact hn0 hab.symm)
  by_cases h : a < A
  · rw [hf a h, zero_mul]
  · have hb' : b < B := by
      by_contra hb2
      push_neg at h hb2
      have := Nat.mul_le_mul h hb2
      rw [hab] at this
      omega
    rw [hg b hb', mul_zero]

lemma R_vanish (U : ℕ) :
    ∀ n, n < U + 1 → (1 - M0 U * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n = 0 := by
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · have h1 : (M0 U * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n
        = ∑ i ∈ n.divisors, M0 U i := ArithmeticFunction.coe_mul_zeta_apply
    have h2 : ∑ i ∈ n.divisors, M0 U i = ∑ i ∈ n.divisors, ArithmeticFunction.moebius i := by
      apply Finset.sum_congr rfl
      intro i hi
      have : i ≤ n := Nat.divisor_le hi
      show (if i ≤ U then _ else _) = _
      rw [if_pos (show i ≤ U by omega)]
    have h3 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n
        = ∑ i ∈ n.divisors, ArithmeticFunction.moebius i := ArithmeticFunction.coe_mul_zeta_apply
    have h4 := ArithmeticFunction.moebius_mul_coe_zeta
    rw [h4] at h3
    have h5 : (1 : ArithmeticFunction ℤ) n =
        (1 - M0 U * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n
          + (M0 U * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n := by
      rw [← ArithmeticFunction.add_apply]; congr 1; ring
    omega

lemma R_pow_vanish (U : ℕ) (j : ℕ) :
    ∀ n, n < (U + 1) ^ j →
      ((1 - M0 U * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) ^ j) n = 0 := by
  induction j with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this
    simp
  | succ j ih =>
    intro n hn
    rw [pow_succ]
    have := vanish_mul ih (R_vanish U) n (by rw [pow_succ] at hn; exact hn)
    exact this

theorem heathBrown4 (U n : ℕ) (hn1 : 1 ≤ n) (hn : n < (U + 1) ^ 4) :
    ArithmeticFunction.moebius n
      = (M0 U * ∑ j ∈ Finset.range 4,
          (1 - M0 U * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) ^ j) n := by
  set R : ArithmeticFunction ℤ := 1 - M0 U * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)
    with hR
  set S : ArithmeticFunction ℤ := ∑ j ∈ Finset.range 4, R ^ j with hS
  have hgeom : (M0 U * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) * S = 1 - R ^ 4 := by
    have := mul_neg_geom_sum R 4
    rw [hS]
    have e : (1 - R) = M0 U * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) := by
      rw [hR]; ring
    rw [← e]; exact this
  have hmz : (ArithmeticFunction.moebius : ArithmeticFunction ℤ) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = 1 :=
    ArithmeticFunction.moebius_mul_coe_zeta
  have key : ArithmeticFunction.moebius = M0 U * S + ArithmeticFunction.moebius * R ^ 4 := by
    have key0 : M0 U * S = ArithmeticFunction.moebius - ArithmeticFunction.moebius * R ^ 4 := by
     calc M0 U * S = (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ))
          * (M0 U * S) := by rw [hmz, one_mul]
      _ = ArithmeticFunction.moebius * ((M0 U * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) * S) := by ring
      _ = _ := by rw [hgeom]; ring
    rw [key0]; ring
  rw [key, ArithmeticFunction.add_apply]
  have hv : (ArithmeticFunction.moebius * R ^ 4) n = 0 := by
    apply vanish_mul (A := 1) (B := (U + 1) ^ 4) _ (R_pow_vanish U 4) n (by omega)
    intro m hm
    have : m = 0 := by omega
    subst this
    simp
  rw [hv, add_zero]

end H4
