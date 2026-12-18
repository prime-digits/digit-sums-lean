import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.CrtPair
import DigitSums.H1.GcdLcm
import DigitSums.H1.ProgressionProjection
import DigitSums.H1.ProjectionAbs
import DigitSums.H1.PlExpansion

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace PlBoundAux

lemma pos_of_mem_dy (A : ℝ) (hA : 0 < A) (x : ℕ) (hx : x ∈ Spec.dy A) : 1 ≤ x := by
  unfold Spec.dy at hx
  rw [Finset.mem_filter] at hx
  have h : (0 : ℝ) < x := lt_trans hA hx.2
  have : 0 < x := by exact_mod_cast h
  omega

lemma perA_pos (A : ℝ) (hA : 0 < A) : 1 ≤ Spec.perA A := by
  have : Spec.perA A ≠ 0 := by
    unfold Spec.perA
    rw [Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨x, hx, h0⟩
    have := pos_of_mem_dy A hA x hx
    simp at h0
    omega
  omega

lemma dvd_perA (A : ℝ) (x : ℕ) (hx : x ∈ Spec.dy A) : x ∣ Spec.perA A := by
  unfold Spec.perA
  exact Finset.dvd_lcm (f := id) hx

lemma projHigh_zero (M : ℕ) (T : ℝ) (w : ℤ) :
    Spec.projHigh (fun _ => (0 : ℂ)) M T w = 0 := by
  unfold Spec.projHigh
  simp

lemma moebiusC_norm_le (n : ℕ) : ‖Spec.moebiusC n‖ ≤ 1 := by
  unfold Spec.moebiusC
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

lemma term_le (A Kp N ω : ℝ) (hA : 0 < A) (l w : ℤ) (x x' : ℕ)
    (hx : x ∈ Spec.dy A) (hx' : x' ∈ Spec.dy A) :
    ‖Spec.projHigh (fun y => if (x : ℤ) ∣ y + l ∧ (x' : ℤ) ∣ y then (1 : ℂ) else 0)
          (Spec.perA A) (Kp / (20 * N ^ ω)) w‖ ≤
      if ((Nat.gcd x x' : ℕ) : ℤ) ∣ l then
        ((Nat.lcm x x').divisors.card : ℝ) *
          (∑ d ∈ (Nat.lcm (Int.gcd (w + l) x) (Int.gcd w x')).divisors, (d : ℝ)) / (Nat.lcm x x')
      else 0 := by
  have h1 := pos_of_mem_dy A hA x hx
  have h1' := pos_of_mem_dy A hA x' hx'
  split_ifs with hg
  · obtain ⟨w0, hw0⟩ := (crtPair_exists x x' l).2 hg
    have hfun : (fun y : ℤ => if (x : ℤ) ∣ y + l ∧ (x' : ℤ) ∣ y then (1 : ℂ) else 0) =
        (fun y : ℤ => if ((Nat.lcm x x' : ℕ) : ℤ) ∣ y - w0 then (1 : ℂ) else 0) := by
      funext y
      have := crtPair_class x x' l y w0 hw0
      by_cases h : (x : ℤ) ∣ y + l ∧ (x' : ℤ) ∣ y
      · rw [if_pos h, if_pos (this.1 h)]
      · rw [if_neg h, if_neg (fun h2 => h (this.2 h2))]
    have hm : 1 ≤ Nat.lcm x x' := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hmM : Nat.lcm x x' ∣ Spec.perA A :=
      Nat.lcm_dvd (dvd_perA A x hx) (dvd_perA A x' hx')
    rw [hfun, projHigh_progression (Nat.lcm x x') (Spec.perA A) hm (perA_pos A hA) hmM w0]
    have := progressionProj_norm_le (Nat.lcm x x') hm (Kp / (20 * N ^ ω)) (w - w0)
    rw [gcd_sub_lcm x x' l w w0 hw0] at this
    exact this
  · have hfun : (fun y : ℤ => if (x : ℤ) ∣ y + l ∧ (x' : ℤ) ∣ y then (1 : ℂ) else 0) =
        (fun _ => (0 : ℂ)) := by
      funext y
      rw [if_neg]
      intro h
      exact hg ((crtPair_exists x x' l).1 ⟨y, h⟩)
    rw [hfun, projHigh_zero, norm_zero]

end PlBoundAux

theorem Pl_norm_le (A Kp N ω : ℝ) (hA : 0 < A) (l w : ℤ) :
    ‖Spec.Pl A Kp N ω l w‖ ≤ ∑ x ∈ Spec.dy A, ∑ x' ∈ Spec.dy A,
      if ((Nat.gcd x x' : ℕ) : ℤ) ∣ l then
        ((Nat.lcm x x').divisors.card : ℝ) *
          (∑ d ∈ (Nat.lcm (Int.gcd (w + l) x) (Int.gcd w x')).divisors, (d : ℝ)) / (Nat.lcm x x')
      else 0 := by
  rw [Pl_expand]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun x hx => ?_
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun x' hx' => ?_
  rw [norm_mul, norm_mul]
  have hb := PlBoundAux.term_le A Kp N ω hA l w x x' hx hx'
  have m1 := PlBoundAux.moebiusC_norm_le x
  have m2 := PlBoundAux.moebiusC_norm_le x'
  have n0 := norm_nonneg (Spec.moebiusC x)
  have n0' := norm_nonneg (Spec.moebiusC x')
  have p0 := norm_nonneg (Spec.projHigh
    (fun y => if (x : ℤ) ∣ y + l ∧ (x' : ℤ) ∣ y then (1 : ℂ) else 0)
    (Spec.perA A) (Kp / (20 * N ^ ω)) w)
  calc _ ≤ 1 * 1 * ‖Spec.projHigh
        (fun y => if (x : ℤ) ∣ y + l ∧ (x' : ℤ) ∣ y then (1 : ℂ) else 0)
        (Spec.perA A) (Kp / (20 * N ^ ω)) w‖ := by gcongr
    _ ≤ _ := by rw [one_mul, one_mul]; exact hb

end DigitSums.H1
