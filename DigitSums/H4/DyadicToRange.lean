import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

lemma dyadic_step (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (c C : ℝ) (N₀ : ℕ)
    (h : ∀ N : ℕ, N₀ ≤ N → ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ‖∑ n ∈ Finset.Ico a a', f n‖ ≤ C * (N : ℝ) ^ (1 - c))
    (N : ℕ) (hN : 2 * N₀ + 2 ≤ N) :
    ‖∑ n ∈ Finset.range N, f n‖ ≤ ‖∑ n ∈ Finset.range (N / 2), f n‖ +
      (max C 0 + 1) * (((N / 2 : ℕ) : ℝ) + 1) ^ (1 - min c (1 / 2 : ℝ)) := by
  set k := N / 2 with hk
  have hk1 : N₀ + 1 ≤ k := by omega
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hα : 1 - c ≤ 1 - min c (1 / 2 : ℝ) := by
    have := min_le_left c (1 / 2 : ℝ); linarith
  have hpow1 : (k : ℝ) ^ (1 - c) ≤ ((k : ℝ) + 1) ^ (1 - min c (1 / 2 : ℝ)) := by
    calc (k : ℝ) ^ (1 - c) ≤ (k : ℝ) ^ (1 - min c (1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hkR hα
      _ ≤ _ := by
          apply Real.rpow_le_rpow (by positivity) (by linarith)
          have := min_le_right c (1 / 2 : ℝ); linarith
  have hpow2 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (1 - min c (1 / 2 : ℝ)) := by
    apply Real.one_le_rpow (by linarith)
    have := min_le_right c (1 / 2 : ℝ); linarith
  have hsplit : ‖∑ n ∈ Finset.range N, f n‖ ≤ ‖∑ n ∈ Finset.range k, f n‖ +
      (max C 0 * (k : ℝ) ^ (1 - c) + 1) := by
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' N
    · have hkm : k = m := by omega
      have hle : k ≤ N := by omega
      rw [← Finset.sum_range_add_sum_Ico f hle]
      have := h k (by omega) k N le_rfl (by omega)
      have h0 : C * (k : ℝ) ^ (1 - c) ≤ max C 0 * (k : ℝ) ^ (1 - c) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      calc _ ≤ ‖∑ n ∈ Finset.range k, f n‖ + ‖∑ n ∈ Finset.Ico k N, f n‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    · have hkm : k = m := by omega
      have hle : k ≤ N := by omega
      rw [← Finset.sum_range_add_sum_Ico f hle]
      have hN' : N = 2 * m + 1 := hm
      have e : ∑ n ∈ Finset.Ico k N, f n = ∑ n ∈ Finset.Ico k (2 * m), f n + f (2 * m) := by
        rw [hN']; exact Finset.sum_Ico_succ_top (by omega) f
      have h1 := h k (by omega) k (2 * m) le_rfl (by omega)
      have h0 : C * (k : ℝ) ^ (1 - c) ≤ max C 0 * (k : ℝ) ^ (1 - c) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 := hf (2 * m)
      calc _ ≤ ‖∑ n ∈ Finset.range k, f n‖ + ‖∑ n ∈ Finset.Ico k N, f n‖ := norm_add_le _ _
        _ ≤ ‖∑ n ∈ Finset.range k, f n‖ +
            (‖∑ n ∈ Finset.Ico k (2 * m), f n‖ + ‖f (2 * m)‖) := by
          rw [e]; gcongr; exact norm_add_le _ _
        _ ≤ _ := by linarith
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  calc _ ≤ _ := hsplit
    _ ≤ _ := by
      have : max C 0 * (k : ℝ) ^ (1 - c) ≤ max C 0 * ((k : ℝ) + 1) ^ (1 - min c (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow1 hC0
      nlinarith

theorem dyadic_to_range (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (c C : ℝ) (hc : 0 < c) (N₀ : ℕ)
    (h : ∀ N : ℕ, N₀ ≤ N → ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ‖∑ n ∈ Finset.Ico a a', f n‖ ≤ C * (N : ℝ) ^ (1 - c)) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ C' : ℝ, ∀ N : ℕ,
      ‖∑ n ∈ Finset.range N, f n‖ ≤ C' * ((N : ℝ) + 1) ^ (1 - c') := by
  refine ⟨min c (1 / 2), lt_min hc (by norm_num), 9 * (max C 0 + 1) + (2 * N₀ + 2 : ℕ), ?_⟩
  set α : ℝ := 1 - min c (1 / 2) with hα
  have hα1 : α ≤ 1 := by
    have : 0 < min c (1 / 2 : ℝ) := lt_min hc (by norm_num)
    linarith
  have hα2 : (1 / 2 : ℝ) ≤ α := by
    have := min_le_right c (1 / 2 : ℝ); linarith
  have hα0 : 0 ≤ α := by linarith
  set D : ℝ := max C 0 + 1 with hD
  have hD1 : 1 ≤ D := by have := le_max_right C 0; linarith
  have hρ : (3 / 4 : ℝ) ^ α ≤ 9 / 10 := by
    calc (3 / 4 : ℝ) ^ α ≤ (3 / 4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα2
      _ = Real.sqrt (3 / 4) := (Real.sqrt_eq_rpow _).symm
      _ ≤ 9 / 10 := by
          rw [Real.sqrt_le_iff]; constructor <;> norm_num
  set M : ℝ := ((2 * N₀ + 2 : ℕ) : ℝ) with hM
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have hpos : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ α := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) N]) hα0
    by_cases hsmall : N < 2 * N₀ + 2
    · have h1 : ‖∑ n ∈ Finset.range N, f n‖ ≤ (N : ℝ) := by
        calc _ ≤ ∑ n ∈ Finset.range N, ‖f n‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum (fun n _ => hf n)
          _ = N := by simp
      have h2 : (N : ℝ) ≤ M := by rw [hM]; exact_mod_cast hsmall.le
      have hM0 : 0 ≤ M := by positivity
      have hD0 : 0 ≤ 9 * D := by linarith
      calc _ ≤ M := h1.trans h2
        _ ≤ M * ((N : ℝ) + 1) ^ α := le_mul_of_one_le_right hM0 hpos
        _ ≤ _ := by nlinarith
    · have hN : 2 * N₀ + 2 ≤ N := by omega
      have hstep := dyadic_step f hf c C N₀ h N hN
      have hih := ih (N / 2) (by omega)
      set k := N / 2 with hk
      have hkle : ((k : ℝ) + 1) ≤ (3 / 4) * ((N : ℝ) + 1) := by
        have : 2 * k ≤ N := by omega
        have h4 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
        have : 2 * (k : ℝ) ≤ N := by exact_mod_cast this
        linarith
      have hkpow : ((k : ℝ) + 1) ^ α ≤ (9 / 10) * ((N : ℝ) + 1) ^ α := by
        calc ((k : ℝ) + 1) ^ α ≤ ((3 / 4) * ((N : ℝ) + 1)) ^ α :=
              Real.rpow_le_rpow (by positivity) hkle hα0
          _ = (3 / 4) ^ α * ((N : ℝ) + 1) ^ α :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ _ := by
              have : 0 ≤ ((N : ℝ) + 1) ^ α := by positivity
              nlinarith
      have hkpos : 0 ≤ ((k : ℝ) + 1) ^ α := by positivity
      set Cp : ℝ := 9 * D + M with hCp
      have hM0 : 0 ≤ M := by positivity
      -- ‖S N‖ ≤ Cp (k+1)^α + D (k+1)^α ≤ (Cp + D) * 0.9 (N+1)^α ≤ Cp (N+1)^α
      have hCpD : (Cp + D) * (9 / 10) ≤ Cp := by rw [hCp]; nlinarith
      calc ‖∑ n ∈ Finset.range N, f n‖
          ≤ Cp * ((k : ℝ) + 1) ^ α + D * ((k : ℝ) + 1) ^ α := hstep.trans (by linarith)
        _ = (Cp + D) * ((k : ℝ) + 1) ^ α := by ring
        _ ≤ (Cp + D) * ((9 / 10) * ((N : ℝ) + 1) ^ α) :=
            mul_le_mul_of_nonneg_left hkpow (by positivity)
        _ = ((Cp + D) * (9 / 10)) * ((N : ℝ) + 1) ^ α := by ring
        _ ≤ Cp * ((N : ℝ) + 1) ^ α :=
            mul_le_mul_of_nonneg_right hCpD (by positivity)

end H4
