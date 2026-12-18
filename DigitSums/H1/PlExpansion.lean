import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace PlExpansionAux

lemma projHigh_sum {ι : Type*} (s : Finset ι) (g : ι → ℤ → ℂ) (M : ℕ) (T : ℝ) (w : ℤ) :
    Spec.projHigh (fun y => ∑ i ∈ s, g i y) M T w = ∑ i ∈ s, Spec.projHigh (g i) M T w := by
  unfold Spec.projHigh
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma projHigh_smul (c : ℂ) (g : ℤ → ℂ) (M : ℕ) (T : ℝ) (w : ℤ) :
    Spec.projHigh (fun y => c * g y) M T w = c * Spec.projHigh g M T w := by
  unfold Spec.projHigh
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

lemma moebiusC_conj (n : ℕ) : (starRingEnd ℂ) (Spec.moebiusC n) = Spec.moebiusC n := by
  simp [Spec.moebiusC]

lemma prod_expand (A : ℝ) (l y : ℤ) :
    Spec.fA A (y + l) * (starRingEnd ℂ) (Spec.fA A y) =
      ∑ x ∈ Spec.dy A, ∑ x' ∈ Spec.dy A,
        (Spec.moebiusC x * Spec.moebiusC x') *
          (if (x : ℤ) ∣ y + l ∧ (x' : ℤ) ∣ y then (1 : ℂ) else 0) := by
  unfold Spec.fA
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  by_cases h1 : (x : ℤ) ∣ y + l <;> by_cases h2 : (x' : ℤ) ∣ y <;>
    simp [h1, h2, moebiusC_conj]

end PlExpansionAux

theorem Pl_expand (A Kp N ω : ℝ) (l w : ℤ) :
    Spec.Pl A Kp N ω l w = ∑ x ∈ Spec.dy A, ∑ x' ∈ Spec.dy A,
      (Spec.moebiusC x * Spec.moebiusC x') *
        Spec.projHigh (fun y => if (x : ℤ) ∣ y + l ∧ (x' : ℤ) ∣ y then (1 : ℂ) else 0)
          (Spec.perA A) (Kp / (20 * N ^ ω)) w := by
  unfold Spec.Pl
  have : (fun y : ℤ => Spec.fA A (y + l) * (starRingEnd ℂ) (Spec.fA A y)) =
      fun y => ∑ x ∈ Spec.dy A, ∑ x' ∈ Spec.dy A,
        (Spec.moebiusC x * Spec.moebiusC x') *
          (if (x : ℤ) ∣ y + l ∧ (x' : ℤ) ∣ y then (1 : ℂ) else 0) :=
    funext fun y => PlExpansionAux.prod_expand A l y
  rw [this, PlExpansionAux.projHigh_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [PlExpansionAux.projHigh_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [PlExpansionAux.projHigh_smul]

end DigitSums.H1
