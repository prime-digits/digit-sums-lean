/-
  ReadB/Numerics.lean — elementary numeric facts used to choose the constants of §5 and to
  verify the one-length hypotheses for large n.
-/
import Mathlib
import ReadB.Elementary
import ReadB.Entropy

open Finset Real

namespace ReadB

/-- `h(x) ≤ x (1 + log(1/x))` on `(0,1)`. -/
theorem binEntropy_le_mul_log {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    binEntropy x ≤ x * (1 + Real.log (1 / x)) := by
  unfold binEntropy
  have hy : 0 < 1 - x := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos hy
  have h2 : (1 - x) * Real.log (1 - x)⁻¹ ≤ x := by
    rw [Real.log_inv]
    have : (1 - x) * (1 - (1 - x)⁻¹) = -x := by field_simp; ring
    nlinarith
  rw [one_div]; nlinarith

/-- `y^N ≤ N! e^y`. -/
theorem pow_le_factorial_mul_exp {y : ℝ} (hy : 0 ≤ y) (N : ℕ) :
    y ^ N ≤ (N.factorial : ℝ) * Real.exp y := by
  have h := Real.pow_div_factorial_le_exp y hy N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  rw [div_le_iff₀ hf] at h; linarith

/-- `x^N/N! ≤ e^{-(log 3 - 1) N}` when `3x ≤ N`. -/
theorem pow_div_factorial_le_of_three {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : 3 * x ≤ N) :
    x ^ N / N.factorial ≤ Real.exp (-((Real.log 3 - 1) * N)) := by
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h1 : x ^ N ≤ ((N : ℝ) / 3) ^ N := pow_le_pow_left₀ hx (by linarith) N
  have h2 := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have h3 : ((N : ℝ) / 3) ^ N = (N : ℝ) ^ N * (1 / 3) ^ N := by rw [div_eq_mul_one_div, mul_pow]
  have h4 : ((1 : ℝ) / 3) ^ N = Real.exp (-(Real.log 3 * N)) := by
    rw [one_div, inv_pow, ← Real.exp_log (show (0 : ℝ) < 3 by norm_num), ← Real.exp_nat_mul,
      Real.exp_log (by norm_num), ← Real.exp_neg]
    congr 1; ring
  calc x ^ N / N.factorial ≤ ((N : ℝ) / 3) ^ N / N.factorial :=
        div_le_div_of_nonneg_right h1 hf.le
    _ = ((N : ℝ) ^ N / N.factorial) * (1 / 3) ^ N := by rw [h3]; ring
    _ ≤ Real.exp N * Real.exp (-(Real.log 3 * N)) := by
        rw [h4]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Binomial sums over a range: `Σ_{i ≤ s} C(N,i) ≤ e^{N h(ρ)}` when `s ≤ ρN`, `ρ ≤ 1/2`. -/
theorem sum_range_choose_le {N s : ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) (hs : (s : ℝ) ≤ ρ * N) :
    (∑ i ∈ range (s + 1), (N.choose i : ℝ)) ≤ Real.exp (N * binEntropy ρ) := by
  refine le_trans ?_ (sum_choose_le_exp_binEntropy N h0 h1)
  have e : ∑ i ∈ range (s + 1), (N.choose i : ℝ)
      = ∑ i ∈ (range (s + 1)).filter (fun i => i ≤ N), (N.choose i : ℝ) := by
    rw [sum_filter]
    apply sum_congr rfl; intro i _
    split_ifs with h
    · rfl
    · push_neg at h; simp [Nat.choose_eq_zero_of_lt h]
  rw [e]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [mem_filter, mem_range] at hi ⊢
    refine ⟨by omega, ?_⟩
    have : (i : ℝ) ≤ s := by exact_mod_cast (show i ≤ s by omega)
    linarith
  · intro _ _ _; positivity

theorem sum_range_choose_two_pow_le {N s : ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2)
    (hs : (s : ℝ) ≤ ρ * N) :
    ((∑ i ∈ range (s + 1), N.choose i * 2 ^ i : ℕ) : ℝ)
      ≤ Real.exp (s * Real.log 2) * Real.exp (N * binEntropy ρ) := by
  have h2s : ((2 : ℝ) ^ s) = Real.exp (s * Real.log 2) := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
  rw [← h2s]
  push_cast
  calc ∑ i ∈ range (s + 1), (N.choose i : ℝ) * 2 ^ i
      ≤ ∑ i ∈ range (s + 1), (N.choose i : ℝ) * 2 ^ s := by
        apply sum_le_sum; intro i hi
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact pow_le_pow_right₀ (by norm_num) (by simp at hi; omega)
    _ = 2 ^ s * ∑ i ∈ range (s + 1), (N.choose i : ℝ) := by rw [← sum_mul]; ring
    _ ≤ 2 ^ s * Real.exp (N * binEntropy ρ) :=
        mul_le_mul_of_nonneg_left (sum_range_choose_le h0 h1 hs) (by positivity)

/-- `exp(-a m) ≤ ε` once `m ≥ log(1/ε)/a`. -/
theorem exp_neg_le_of {a ε m : ℝ} (ha : 0 < a) (hε : 0 < ε) (hm : Real.log (1 / ε) / a ≤ m) :
    Real.exp (-(a * m)) ≤ ε := by
  rw [div_le_iff₀ ha] at hm
  rw [one_div, Real.log_inv] at hm
  calc Real.exp (-(a * m)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.2 (by linarith)
    _ = ε := Real.exp_log hε

/-- `(1 + 4 log Q)^32 ≤ 5^32 · 32! · Q` once `log Q ≥ 1`. -/
theorem polylog_le {Q : ℝ} (hQ : 0 < Q) (hl : 1 ≤ Real.log Q) :
    (1 + 4 * Real.log Q) ^ 32 ≤ 5 ^ 32 * (Nat.factorial 32 : ℝ) * Q := by
  have h1 : 1 + 4 * Real.log Q ≤ 5 * Real.log Q := by linarith
  have h2 := pow_le_factorial_mul_exp (by linarith : (0 : ℝ) ≤ Real.log Q) 32
  rw [Real.exp_log hQ] at h2
  calc (1 + 4 * Real.log Q) ^ 32 ≤ (5 * Real.log Q) ^ 32 :=
        pow_le_pow_left₀ (by linarith) h1 32
    _ = 5 ^ 32 * Real.log Q ^ 32 := by ring
    _ ≤ 5 ^ 32 * ((Nat.factorial 32 : ℝ) * Q) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- `log y < 2 √y`. -/
theorem log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have h := Real.log_le_sub_one_of_pos hs
  have e : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [← Real.log_rpow hs]; congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hy.le]
  rw [e]; linarith

end ReadB
