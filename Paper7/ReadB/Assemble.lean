/-
  ReadB/Assemble.lean — §7 assembled at one length (lem:E0, eq:Bsizes, lem:blue, lem:red and the
  splice), in the m-subset model.

  All events live on the space of (V, x, (B, A)) with weight N⁻¹ · kR(V, F_red(V,x), x, (B,A)):
  V uniform m-subset, x uniform on E, B ~ maskW ω V, A ~ red kernel.  The B-marginal of kR is
  maskW (`sum_kR_fst`).  Given numeric bounds on the losses (few bad blue fibers, few large
  |V ∩ P_red|, the transfer bounds of lem:blue and lem:red, the mask-size tails) summing to less
  than r/2 ≤ P(log|F_red| ≥ rm/2), some outcome satisfies everything, and the splice gives a
  rectangle of leg size D in ∩F.
-/
import Mathlib
import ReadB.RedLength
import ReadB.Splice

open Finset Real

namespace ReadB

variable {n k : ℕ}

theorem sum_kR_A (ω α : ℝ) (m b0 : ℕ) (V : Finset (Fin n)) (F : Finset (Fin n → Bool))
    (z : Fin n → Bool) (B : Finset (Fin n)) : ∑ A, kR ω α m b0 V F z (B, A) = maskW ω V B := by
  classical
  unfold kR
  simp only
  rw [← mul_sum]
  split_ifs with hc
  · rw [sum_aW, mul_one]
  · rw [sum_ite_eq' univ (∅ : Finset (Fin n)) (fun _ => (1 : ℝ))]; simp

theorem sum_kR_fst (ω α : ℝ) (m b0 : ℕ) (V : Finset (Fin n)) (F : Finset (Fin n → Bool))
    (z : Fin n → Bool) (P : Finset (Fin n) → Prop) [DecidablePred P] :
    ∑ b : Finset (Fin n) × Finset (Fin n), (if P b.1 then kR ω α m b0 V F z b else 0)
      = ∑ B, (if P B then maskW ω V B else 0) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro B _
  simp only
  split_ifs
  · exact sum_kR_A ω α m b0 V F z B
  · simp

theorem sum_maskW_pow (ω θ : ℝ) (V T : Finset (Fin n)) :
    ∑ B, maskW ω V B * θ ^ (B ∩ T).card = (1 - ω + ω * θ) ^ (V ∩ T).card := by
  classical
  have h := sum_mask_prod V ω (fun i => if i ∈ T then 1 - θ else 0)
  have hl : ∀ B : Finset (Fin n), ∏ i ∈ B, (1 - (if i ∈ T then 1 - θ else 0))
      = θ ^ (B ∩ T).card := by
    intro B
    rw [show ∏ i ∈ B, (1 - (if i ∈ T then 1 - θ else 0)) = ∏ i ∈ B, (if i ∈ T then θ else 1) from
      prod_congr rfl fun i _ => by split_ifs <;> ring]
    rw [← prod_filter, prod_const, filter_mem_eq_inter]
  have hr : ∏ i ∈ V, (1 - ω * (if i ∈ T then 1 - θ else 0)) = (1 - ω + ω * θ) ^ (V ∩ T).card := by
    rw [show ∏ i ∈ V, (1 - ω * (if i ∈ T then 1 - θ else 0))
        = ∏ i ∈ V, (if i ∈ T then 1 - ω + ω * θ else 1) from
      prod_congr rfl fun i _ => by split_ifs <;> ring]
    rw [← prod_filter, prod_const, filter_mem_eq_inter]
  simp only [hl] at h
  rw [hr] at h
  rw [← h]
  unfold maskW
  rw [show (∑ B, (if B ⊆ V then ω ^ B.card * (1 - ω) ^ (V \ B).card else 0) * θ ^ (B ∩ T).card)
      = ∑ B, (if B ⊆ V then ω ^ B.card * (1 - ω) ^ (V \ B).card * θ ^ (B ∩ T).card else 0) from
    sum_congr rfl fun B _ => by split_ifs <;> simp]
  rw [← sum_filter]; congr 1; ext B; simp

/-- Mask tail: `P(|B ∩ T| > s) ≤ e^{ω|V∩T|} 2^{-(s+1)}`. -/
theorem maskW_tail {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (V T : Finset (Fin n)) (s : ℕ) :
    ∑ B, (if s < (B ∩ T).card then maskW ω V B else 0)
      ≤ Real.exp (ω * (V ∩ T).card) * (1 / 2) ^ (s + 1) := by
  calc ∑ B, (if s < (B ∩ T).card then maskW ω V B else 0)
      ≤ ∑ B, maskW ω V B * 2 ^ (B ∩ T).card * (1 / 2) ^ (s + 1) := by
        apply sum_le_sum; intro B _
        have h0 := maskW_nonneg hω0 hω1 V B
        split_ifs with h
        · have : (1 : ℝ) ≤ 2 ^ (B ∩ T).card * (1 / 2) ^ (s + 1) := by
            rw [one_div_pow, ← div_eq_mul_one_div, one_le_div (by positivity)]
            exact pow_le_pow_right₀ (by norm_num) h
          nlinarith
        · positivity
    _ = (1 + ω) ^ (V ∩ T).card * (1 / 2) ^ (s + 1) := by
        rw [← sum_mul, sum_maskW_pow]; ring_nf
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (1 + ω) ^ (V ∩ T).card ≤ Real.exp ω ^ (V ∩ T).card :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ω]) _
          _ = Real.exp (ω * (V ∩ T).card) := by rw [← Real.exp_nat_mul]; ring_nf

end ReadB
