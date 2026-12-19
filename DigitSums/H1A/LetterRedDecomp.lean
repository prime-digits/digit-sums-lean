import Mathlib
import DigitSums.H1A.LetterRedWalsh
/-!
# Decomposition of the gap-node sum into top cells and patterns
-/

namespace LetterRed

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs
open scoped BigOperators

noncomputable section

/-- Top-cell endpoints. -/
def cA (n l L t : ℕ) : ℕ := max L (t * 2 ^ (n - l))
def cB (n l L U t : ℕ) : ℕ := max (cA n l L t) (min U ((t + 1) * 2 ^ (n - l)))

lemma decomp_top (n l L U : ℕ) (hU : U ≤ 2 ^ n) (hl : l ≤ n) (f : ℕ → ℂ) :
    ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U), f m =
      ∑ t ∈ range (2 ^ l), ∑ m ∈ Ico (cA n l L t) (cB n l L U t), f m := by
  have hP : 0 < 2 ^ (n - l) := by positivity
  have hF : (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U) = Ico L U := by
    ext m; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [hF]
  have hmaps : ∀ m ∈ Ico L U, m / 2 ^ (n - l) ∈ range (2 ^ l) := by
    intro m hm
    have hm' := (mem_Ico.1 hm).2
    rw [mem_range, Nat.div_lt_iff_lt_mul hP, ← pow_add, show l + (n - l) = n by omega]
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun t _ => ?_
  congr 1
  ext m
  simp only [mem_filter, mem_Ico, cA, cB]
  have h1 : m / 2 ^ (n - l) = t ↔ t * 2 ^ (n - l) ≤ m ∧ m < (t + 1) * 2 ^ (n - l) := by
    constructor
    · rintro rfl
      exact ⟨Nat.div_mul_le_self _ _, by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hP⟩
    · rintro ⟨ha, hb⟩
      apply le_antisymm
      · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hP).2 hb)
      · exact (Nat.le_div_iff_mul_le hP).2 ha
  rw [h1]
  generalize t * 2 ^ (n - l) = a
  generalize (t + 1) * 2 ^ (n - l) = b
  omega

lemma cA_le_cB (n l L U t : ℕ) : cA n l L t ≤ cB n l L U t := le_max_left _ _

lemma cB_sub_cA (n l L U t : ℕ) : cB n l L U t - cA n l L t ≤ 2 ^ (n - l) := by
  unfold cB cA
  have : (t + 1) * 2 ^ (n - l) = t * 2 ^ (n - l) + 2 ^ (n - l) := by ring
  rw [this]
  generalize t * 2 ^ (n - l) = a
  generalize 2 ^ (n - l) = P
  omega

lemma mem_cell_div {n l L U t m : ℕ} (hm : m ∈ Ico (cA n l L t) (cB n l L U t)) :
    m / 2 ^ (n - l) = t ∧ L ≤ m ∧ m < U := by
  have hP : 0 < 2 ^ (n - l) := by positivity
  obtain ⟨h1, h2⟩ := mem_Ico.1 hm
  unfold cA at h1; unfold cB cA at h2
  have ha : t * 2 ^ (n - l) ≤ m := by omega
  have hb : m < (t + 1) * 2 ^ (n - l) := by
    have := lt_of_lt_of_le h2 (le_refl _)
    rcases le_total (max L (t * 2 ^ (n - l))) (min U ((t + 1) * 2 ^ (n - l))) with h | h
    · rw [max_eq_right h] at h2; exact lt_of_lt_of_le h2 (min_le_right _ _)
    · rw [max_eq_left h] at h2; omega
  refine ⟨le_antisymm ?_ ((Nat.le_div_iff_mul_le hP).2 ha), by omega, ?_⟩
  · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hP).2 hb)
  · rcases le_total (max L (t * 2 ^ (n - l))) (min U ((t + 1) * 2 ^ (n - l))) with h | h
    · rw [max_eq_right h] at h2; exact lt_of_lt_of_le h2 (min_le_left _ _)
    · rw [max_eq_left h] at h2; omega

/-- Splitting a Walsh character on a top cell into the low part (a function of `m mod 2^G`),
the middle pattern, and the high part (constant on the top cell). -/
lemma walsh_split {n l G : ℕ} (hG : G ≤ n - l) (S : Word n) {m t : ℕ}
    (hmt : m / 2 ^ (n - l) = t) :
    walshChar S (bits n m) =
      (∏ i ∈ (supp S).filter (fun i => i < G), sqw i (m % 2 ^ G)) *
      (∏ i ∈ (supp S).filter (fun i => G ≤ i ∧ i < n - l), sqw i m) *
      (∏ i ∈ (supp S).filter (fun i => n - l ≤ i), sqw i (t * 2 ^ (n - l))) := by
  rw [walsh_eq_prod, ← prod_filter_mul_prod_filter_not (supp S) (fun i => i < G),
    ← prod_filter_mul_prod_filter_not ((supp S).filter (fun i => ¬ i < G)) (fun i => i < n - l),
    filter_filter, filter_filter, mul_assoc]
  congr 1
  · exact prod_congr rfl fun i hi => (sqw_mod_of_lt (mem_filter.1 hi).2 m).symm
  congr 1
  · exact prod_congr (by ext i; simp only [mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;>
      exact ⟨h1, by omega⟩) fun _ _ => rfl
  · refine prod_congr (by ext i; simp only [mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;>
      exact ⟨h1, by omega⟩) fun i hi => ?_
    exact sqw_div_of_ge (mem_filter.1 hi).2 hmt

end

end LetterRed
