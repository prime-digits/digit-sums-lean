import Mathlib
import DigitSums.H4.Q13261.FKCheb
import DigitSums.H4.Q13261.FKVar

/-!
# Q13313 / FKBox: Chebyshev on a box

For arcs `A j, B j ⊂ ι` of width `≤ L` with `∑ⱼ (c_{A j} - c_{B j}) = 0` and `r L² ≤ τ²`:
the pairs `p = ((α_j, β_j))ⱼ ∈ ∏ A j × B j` with `|∑ⱼ (x α_j - x β_j)| ≤ τ` carry at least half the mass.
-/

namespace Q13313

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma pair_mass (A B : Finset ι) (m : ι → ℝ) :
    ∑ a : ι × ι, ((if a.1 ∈ A then m a.1 else 0) * (if a.2 ∈ B then m a.2 else 0)) =
      (∑ i ∈ A, m i) * ∑ k ∈ B, m k := by
  have := conv_pair A B m (fun _ => 1)
  simp only [mul_one] at this
  rw [this, sum_mul_sum]

theorem box_lower (r : ℕ) (A B : Fin r → Finset ι) (m x : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (loA loB : Fin r → ℝ) (L τ : ℝ) (hL : 0 ≤ L) (hτ : 0 < τ)
    (hA : ∀ j, ∀ i ∈ A j, loA j ≤ x i ∧ x i ≤ loA j + L)
    (hB : ∀ j, ∀ k ∈ B j, loB j ≤ x k ∧ x k ≤ loB j + L)
    (hcen : ∑ j, (cen (A j) m x - cen (B j) m x) = 0)
    (hrL : (r : ℝ) * L ^ 2 ≤ τ ^ 2) :
    (1 / 2) * ∏ j, ((∑ i ∈ A j, m i) * ∑ k ∈ B j, m k) ≤
      ∑ p : Fin r → ι × ι,
        (if (∀ j, (p j).1 ∈ A j ∧ (p j).2 ∈ B j) ∧ |∑ j, (x (p j).1 - x (p j).2)| ≤ τ
          then ∏ j, (m (p j).1 * m (p j).2) else 0) := by
  set w : Fin r → ι × ι → ℝ := fun j a =>
    (if a.1 ∈ A j then m a.1 else 0) * (if a.2 ∈ B j then m a.2 else 0) with hw
  set f : Fin r → ι × ι → ℝ := fun j a =>
    x a.1 - x a.2 - (cen (A j) m x - cen (B j) m x) with hf
  have hw0 : ∀ j a, 0 ≤ w j a := fun j a => by
    simp only [hw]; apply mul_nonneg <;> split_ifs <;> simp [hm]
  have hpv := fun j => pair_var (A j) (B j) m x hm (loA j) (loB j) L (hA j) (hB j)
  have hmean : ∀ j, ∑ a, w j a * f j a = 0 := fun j => (hpv j).1
  have hvar : ∀ j, ∑ a, w j a * (f j a) ^ 2 ≤ (L ^ 2 / 2) * ∑ a, w j a := fun j => (hpv j).2
  have hmom := moment2_shift (L ^ 2 / 2) r w f hw0 hmean hvar (by positivity) 0
  set T : ℝ := ∏ j, ((∑ i ∈ A j, m i) * ∑ k ∈ B j, m k) with hT
  have hTj : ∀ j, ∑ a, w j a = (∑ i ∈ A j, m i) * ∑ k ∈ B j, m k := fun j => pair_mass _ _ m
  have hT0 : 0 ≤ T := prod_nonneg fun j _ =>
    mul_nonneg (sum_nonneg fun i _ => hm i) (sum_nonneg fun i _ => hm i)
  simp only [hTj, ← hT] at hmom
  -- P p
  set P : (Fin r → ι × ι) → ℝ := fun p => ∏ j, w j (p j) with hP
  have hP0 : ∀ p, 0 ≤ P p := fun p => prod_nonneg fun j _ => hw0 j _
  have hPsum : ∑ p, P p = T := by
    simp only [hP]
    have h := Finset.prod_univ_sum (fun _ : Fin r => (univ : Finset (ι × ι))) (fun j a => w j a)
    rw [Fintype.piFinset_univ] at h
    simp only [hTj] at h
    exact h.symm
  have hy : ∀ p : Fin r → ι × ι, ∑ j, f j (p j) = ∑ j, (x (p j).1 - x (p j).2) := by
    intro p
    simp only [hf, sum_sub_distrib]
    have hc2 := hcen
    rw [sum_sub_distrib] at hc2
    linarith
  -- Chebyshev
  have hmom' : ∑ p, P p * (∑ j, (x (p j).1 - x (p j).2)) ^ 2 ≤ T * ((r : ℝ) * (L ^ 2 / 2)) := by
    have h0 : ∀ p, (∏ j, w j (p j)) * (0 + ∑ j, f j (p j)) ^ 2 =
        P p * (∑ j, (x (p j).1 - x (p j).2)) ^ 2 := fun p => by rw [hy p, zero_add]
    rw [sum_congr rfl fun p _ => h0 p] at hmom
    simpa using hmom
  have hbad : ∑ p, (if τ < |∑ j, (x (p j).1 - x (p j).2)| then P p else 0) ≤ T / 2 := by
    have h1 : ∀ p, (if τ < |∑ j, (x (p j).1 - x (p j).2)| then P p else 0) ≤
        P p * (∑ j, (x (p j).1 - x (p j).2)) ^ 2 / τ ^ 2 := by
      intro p
      split_ifs with h
      · rw [le_div_iff₀ (by positivity)]
        have : τ ^ 2 ≤ (∑ j, (x (p j).1 - x (p j).2)) ^ 2 := by
          rw [← sq_abs (∑ j, _)]; exact pow_le_pow_left₀ hτ.le h.le 2
        nlinarith [hP0 p]
      · positivity [hP0 p]
    calc _ ≤ ∑ p, P p * (∑ j, (x (p j).1 - x (p j).2)) ^ 2 / τ ^ 2 := sum_le_sum fun p _ => h1 p
      _ = (∑ p, P p * (∑ j, (x (p j).1 - x (p j).2)) ^ 2) / τ ^ 2 := by rw [sum_div]
      _ ≤ T * ((r : ℝ) * (L ^ 2 / 2)) / τ ^ 2 := by gcongr
      _ ≤ T / 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hrL hT0]
  have hsplit : ∀ p, (if (∀ j, (p j).1 ∈ A j ∧ (p j).2 ∈ B j) ∧ |∑ j, (x (p j).1 - x (p j).2)| ≤ τ
          then ∏ j, (m (p j).1 * m (p j).2) else 0) =
      P p - (if τ < |∑ j, (x (p j).1 - x (p j).2)| then P p else 0) := by
    intro p
    have hPeq : P p = if (∀ j, (p j).1 ∈ A j ∧ (p j).2 ∈ B j) then ∏ j, (m (p j).1 * m (p j).2) else 0 := by
      simp only [hP, hw]
      by_cases hall : ∀ j, (p j).1 ∈ A j ∧ (p j).2 ∈ B j
      · rw [if_pos hall]
        refine prod_congr rfl fun j _ => ?_
        rw [if_pos (hall j).1, if_pos (hall j).2]
      · rw [if_neg hall]
        push_neg at hall
        obtain ⟨j, hj⟩ := hall
        apply prod_eq_zero (Finset.mem_univ j)
        by_cases h1 : (p j).1 ∈ A j
        · rw [if_pos h1, if_neg (hj h1)]; simp
        · rw [if_neg h1]; simp
    rw [hPeq]
    by_cases hall : ∀ j, (p j).1 ∈ A j ∧ (p j).2 ∈ B j
    · rw [if_pos hall]
      by_cases hb : τ < |∑ j, (x (p j).1 - x (p j).2)|
      · rw [if_neg (fun h => not_le.mpr hb h.2), if_pos hb]; ring
      · rw [if_pos ⟨hall, not_lt.mp hb⟩, if_neg hb]; ring
    · rw [if_neg hall, if_neg (fun h => hall h.1)]
      split_ifs <;> simp
  rw [sum_congr rfl fun p _ => hsplit p, sum_sub_distrib, hPsum]
  linarith

end Q13313
