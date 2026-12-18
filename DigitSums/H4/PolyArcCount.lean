import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.WeylInverse
import DigitSums.ErdosTuran

open Finset

namespace H4

lemma pac_e_eq (x : ℝ) : Spec.e x = DigitSums.ErdosTuran.e x := by
  unfold Spec.e DigitSums.ErdosTuran.e
  congr 1
  push_cast
  ring

lemma pac_range_Icc (H : ℕ) :
    ∑ i ∈ range H, ((i : ℝ) + 1)⁻¹ = ∑ m ∈ Icc 1 H, (1 : ℝ) / m := by
  induction H with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
    push_cast
    simp

lemma pac_harm (H : ℕ) :
    ∑ m ∈ Icc 1 H, (1 : ℝ) / m ≤ 1 + Real.log H := by
  have h := harmonic_le_one_add_log H
  have h2 : ((harmonic H : ℚ) : ℝ) = ∑ m ∈ Icc 1 H, (1 : ℝ) / m := by
    rw [harmonic]
    push_cast
    rw [← pac_range_Icc]
  rw [← h2]; exact h

/-- arc counts for a polynomial sequence whose top coefficient has no small multiplier. -/
theorem poly_arc_count (h : ℕ) (hh : 1 ≤ h) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (N H : ℕ) (T η α : ℝ) (c : ℕ → ℝ),
      2 ≤ T → C * T ^ K ≤ N → 1 ≤ H → 0 ≤ η →
      (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ C * T ^ K * H → C * T ^ K * H ^ h / (N : ℝ) ^ h < dist1 (q * c h)) →
      ((((Finset.range N).filter (fun t : ℕ =>
          dist1 (∑ i ∈ Finset.range (h + 1), c i * (t : ℝ) ^ i - α) ≤ η)).card : ℝ))
        ≤ 2 * η * N + 8 * N / (H + 1) + 2 * N * (1 + Real.log H) / T := by
  obtain ⟨C, K, hC, hK, hW⟩ := weyl_inverse h hh
  refine ⟨C, K, hC, hK, ?_⟩
  intro N H T η α c hT hN hH hη hhyp
  have hT0 : 0 < T := by linarith
  have hTK : 0 < C * T ^ K := by positivity
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le hTK hN
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set φ : ℕ → ℝ := fun t => ∑ i ∈ Finset.range (h + 1), c i * (t : ℝ) ^ i with hφ
  -- Step 1: small exponential sums
  have step1 : ∀ m ∈ Icc 1 H, ‖∑ t ∈ range N, DigitSums.ErdosTuran.e ((m : ℝ) * φ t)‖ < N / T := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    by_contra hcon
    push_neg at hcon
    have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
    have hS : (N : ℝ) / T ≤ ‖∑ t ∈ range N,
        Spec.e (∑ i ∈ Finset.range (h + 1), (fun i => (m : ℝ) * c i) i * (t : ℝ) ^ i)‖ := by
      refine hcon.trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [pac_e_eq]
      congr 1
      simp only [hφ, Finset.mul_sum, mul_assoc]
    obtain ⟨q, hq1, hqC, hqd⟩ := hW N T (fun i => (m : ℝ) * c i) hT hN hS
    have hmH : (m : ℝ) ≤ H := by exact_mod_cast hm.2
    have h1 := hhyp (q * m) (Nat.mul_pos hq1 hm.1) (by
      push_cast
      calc (q : ℝ) * m ≤ (C * T ^ K) * H := mul_le_mul hqC hmH (by positivity) hTK.le
        )
    have h2 : dist1 (((q * m : ℕ) : ℝ) * c h) ≤ C * T ^ K / (N : ℝ) ^ h := by
      push_cast
      have : (q : ℝ) * m * c h = q * (m * c h) := by ring
      rw [this]; exact hqd
    have h3 : C * T ^ K / (N : ℝ) ^ h ≤ C * T ^ K * H ^ h / (N : ℝ) ^ h := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (1 : ℝ) ≤ (H : ℝ) ^ h := one_le_pow₀ hHr
      nlinarith
    linarith
  -- Step 2: Erdős–Turán
  set ℓ : ℝ := 2 * η with hℓ
  have hET := DigitSums.ErdosTuran.erdos_turan_closed_upper (fun t : Fin N => φ t) (α - η) ℓ
    (by positivity) H
  simp only [Fintype.card_fin] at hET
  -- sum bound
  have hsum : ∑ m ∈ Icc 1 H, ‖∑ n : Fin N, DigitSums.ErdosTuran.e ((m : ℝ) * φ n)‖ / m
      ≤ ∑ m ∈ Icc 1 H, (N / T) * (1 / (m : ℝ)) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hmr : (0 : ℝ) < m := by
      have := (Finset.mem_Icc.mp hm).1; exact_mod_cast this
    rw [Fin.sum_univ_eq_sum_range (fun n => DigitSums.ErdosTuran.e ((m : ℝ) * φ n)) N]
    have := step1 m hm
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right this.le (by positivity)
  rw [← Finset.mul_sum] at hsum
  have hharm := pac_harm H
  have hNT : 0 ≤ (N : ℝ) / T := by positivity
  have hsum2 : ∑ m ∈ Icc 1 H, ‖∑ n : Fin N, DigitSums.ErdosTuran.e ((m : ℝ) * φ n)‖ / m
      ≤ (N / T) * (1 + Real.log H) := hsum.trans (mul_le_mul_of_nonneg_left hharm hNT)
  -- count comparison
  have hsub : ((Finset.range N).filter (fun t : ℕ => dist1 (φ t - α) ≤ η)) ⊆
      ((Finset.range N).filter (fun t : ℕ => Int.fract (φ t - (α - η)) ≤ ℓ)) := by
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨ht.1, ?_⟩
    have hd := ht.2
    unfold dist1 at hd
    rw [abs_le] at hd
    by_cases h1 : ℓ < 1
    · have : Int.fract (φ t - (α - η)) = φ t - α + η - round (φ t - α) := by
        rw [Int.fract, show φ t - (α - η) = (φ t - α + η - round (φ t - α)) + (round (φ t - α) : ℤ) by
          push_cast; ring]
        rw [Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨by linarith, by rw [hℓ] at h1; linarith⟩]
        simp
      rw [this]; rw [hℓ]; linarith
    · push_neg at h1
      exact (Int.fract_lt_one _).le.trans h1
  have hcard1 : (((Finset.range N).filter (fun t : ℕ => dist1 (φ t - α) ≤ η)).card : ℝ) ≤
      (((Finset.range N).filter (fun t : ℕ => Int.fract (φ t - (α - η)) ≤ ℓ)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hcard2 : (((Finset.range N).filter (fun t : ℕ => Int.fract (φ t - (α - η)) ≤ ℓ)).card : ℝ) =
      ((Finset.univ.filter (fun n : Fin N => Int.fract (φ n - (α - η)) ≤ ℓ)).card : ℝ) := by
    congr 1
    rw [Finset.card_filter, Finset.card_filter]
    rw [Fin.sum_univ_eq_sum_range (fun t => if Int.fract (φ t - (α - η)) ≤ ℓ then 1 else 0) N]
  have : ((Finset.range N).filter (fun t : ℕ =>
          dist1 (∑ i ∈ Finset.range (h + 1), c i * (t : ℝ) ^ i - α) ≤ η)) =
      ((Finset.range N).filter (fun t : ℕ => dist1 (φ t - α) ≤ η)) := rfl
  rw [this]
  have e2 : 2 * N * (1 + Real.log H) / T = 2 * ((N / T) * (1 + Real.log H)) := by ring
  rw [e2]
  nlinarith [hET, hsum2, hcard1, hcard2]

end H4
