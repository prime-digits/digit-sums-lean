import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.SpecB7LargeBase
import DigitSums.H1.B7LargeBaseWire
import DigitSums.H1.Q13119.Spec

open Finset
open scoped BigOperators Classical

noncomputable section

namespace DigitSums.H1.Q13119NS.SepElem

open SpecB7LargeBase (e Phi digitAt)
open B7LargeBaseWire (dft digitPhaseProd digitPhaseProd_dft norm_Phi_le_one)
open DigitSums.H1.Spec (dnint heightAtLeast)

lemma e_nat_mul (z : ℕ) (t : ℝ) : e ((z : ℝ) * t) = (e t) ^ z := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma e_eq_one_iff (t : ℝ) : e t = 1 ↔ ∃ z : ℤ, t = z := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h3 : (t : ℂ) = (n : ℂ) := by
      apply mul_right_cancel₀ hne
      linear_combination hn
    exact_mod_cast h3
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    push_cast; ring

lemma Phi_eq_zero (b : ℕ) (t : ℝ) (hbt : ∃ z : ℤ, (b : ℝ) * t = z)
    (ht : ¬ ∃ z : ℤ, t = z) : Phi b t = 0 := by
  unfold Phi
  have hne : e t ≠ 1 := fun h => ht ((e_eq_one_iff t).1 h)
  have hpow : (e t) ^ b = 1 := by
    rw [← e_nat_mul]
    exact (e_eq_one_iff _).2 hbt
  have hsum : ∑ z ∈ range b, e ((z : ℝ) * t) = 0 := by
    simp_rw [e_nat_mul]
    rw [geom_sum_eq hne, hpow]
    simp
  rw [hsum, mul_zero]

lemma prod_e {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ∏ i ∈ s, e (f i) = e (∑ i ∈ s, f i) := by
  unfold e
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

lemma blockPhase_eq_digitPhaseProd (b L : ℕ) (α : ℝ) (J : Finset ℕ) (hJ : J ⊆ range L) (n : ℕ) :
    DigitSums.H1.Q13119NS.Spec.blockPhase b α J n =
      digitPhaseProd b L (fun j => if j ∈ J then α else 0) n := by
  unfold DigitSums.H1.Q13119NS.Spec.blockPhase digitPhaseProd
  rw [prod_e]
  unfold e
  congr 2
  have h1 : ∑ j ∈ range L, (if j ∈ J then α else 0) * (digitAt b j n : ℝ)
      = ∑ j ∈ range L, if j ∈ J then α * (digitAt b j n : ℝ) else 0 := by
    refine sum_congr rfl (fun j _ => ?_)
    split_ifs <;> simp
  rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hJ]
  push_cast
  rw [Finset.mul_sum]

end DigitSums.H1.Q13119NS.SepElem
