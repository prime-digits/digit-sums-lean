import Mathlib
import DigitSums.H1A.LetterRedFejer
/-!
# Walsh characters as products of square waves; patterns
-/

namespace LetterRed

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs
open scoped BigOperators

noncomputable section

/-- Support of a mask, as a set of naturals. -/
def supp {n : ℕ} (S : Word n) : Finset ℕ :=
  (univ.filter (fun i : Fin n => S i ≠ 0)).image Fin.val

lemma supp_card {n : ℕ} (S : Word n) :
    (supp S).card = (univ.filter (fun i : Fin n => S i ≠ 0)).card :=
  card_image_of_injective _ Fin.val_injective

lemma supp_lt {n : ℕ} (S : Word n) : ∀ i ∈ supp S, i < n := by
  intro i hi
  obtain ⟨j, -, rfl⟩ := mem_image.1 hi
  exact j.isLt

/-- The sign character of `ZMod 2`. -/
def chi2 (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

lemma chi2_add (a b : ZMod 2) : chi2 (a + b) = chi2 a * chi2 b := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [chi2, h11, h10]

lemma chi2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    chi2 (∑ i ∈ s, f i) = ∏ i ∈ s, chi2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi2]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, chi2_add, ih]

lemma walsh_eq_prod {n : ℕ} (S : Word n) (m : ℕ) :
    walshChar S (bits n m) = ∏ i ∈ supp S, sqw i m := by
  have h1 : walshChar S (bits n m) = chi2 (dotF2 S (bits n m)) := by
    unfold walshChar chi2; rfl
  rw [h1]
  unfold dotF2
  rw [chi2_sum]
  have h2 : ∀ i : Fin n, chi2 (S i * bits n m i) = if S i ≠ 0 then sqw i m else 1 := by
    intro i
    have hS : S i = 0 ∨ S i = 1 := by
      have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      exact this _
    unfold bits sqw chi2
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases hS with h | h <;> rw [h] <;> by_cases hb : m / 2 ^ (i : ℕ) % 2 = 1 <;> simp [hb]
  simp_rw [h2]
  rw [← prod_filter]
  unfold supp
  rw [prod_image (fun a _ b _ h => Fin.val_injective h)]

/-- `sqw i` depends only on `m mod 2^G` for `i < G`. -/
lemma sqw_mod_of_lt {i G : ℕ} (hi : i < G) (m : ℕ) : sqw i (m % 2 ^ G) = sqw i m := by
  rw [← sqw_mod i (m % 2 ^ G), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), sqw_mod]

/-- `sqw i` is constant on the top cell `m / 2^T = t` for `i ≥ T`. -/
lemma sqw_div_of_ge {i T t m : ℕ} (hi : T ≤ i) (hm : m / 2 ^ T = t) :
    sqw i m = sqw i (t * 2 ^ T) := by
  unfold sqw
  have h1 : m / 2 ^ i = t / 2 ^ (i - T) := by
    rw [← hm, Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
  have h2 : t * 2 ^ T / 2 ^ i = t / 2 ^ (i - T) := by
    rw [show 2 ^ i = 2 ^ T * 2 ^ (i - T) by rw [← pow_add]; congr 1; omega,
      ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]
  rw [h1, h2]

/-- Patterns: subsets of `[G, n − l)` of size `≤ w`. -/
def pats (n w G T : ℕ) : Finset (Finset ℕ) :=
  ((range n).powerset).filter (fun p => p.card ≤ w ∧ ∀ i ∈ p, G ≤ i ∧ i < T)

lemma sum_pow_le (n w : ℕ) : ∑ k ∈ range (w + 1), n ^ k ≤ (n + 1) ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, pow_succ (n + 1)]
    have : n ^ (w + 1) ≤ n * (n + 1) ^ w := by
      rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    nlinarith

lemma card_pats (n w G T : ℕ) : (pats n w G T).card ≤ (n + 1) ^ w := by
  have hsub : pats n w G T ⊆ (range (w + 1)).biUnion (fun k => powersetCard k (range n)) := by
    intro p hp
    obtain ⟨h1, h2, -⟩ := mem_filter.1 hp
    exact mem_biUnion.2 ⟨p.card, mem_range.2 (by omega), mem_powersetCard.2 ⟨mem_powerset.1 h1, rfl⟩⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ k ∈ range (w + 1), (powersetCard k (range n)).card := card_biUnion_le
    _ = ∑ k ∈ range (w + 1), n.choose k := by
        refine sum_congr rfl fun k _ => ?_; rw [card_powersetCard, card_range]
    _ ≤ ∑ k ∈ range (w + 1), n ^ k := sum_le_sum fun k _ => Nat.choose_le_pow n k
    _ ≤ _ := sum_pow_le n w

end

end LetterRed
