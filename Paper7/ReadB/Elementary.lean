/-
  ReadB/Elementary.lean — paper §2 (sec:prelim): lem:binom and lem:weights.
  Entropies in nats; `Real.binEntropy` is the paper's h.
-/
import Mathlib

open Finset Real

namespace ReadB

/-- **lem:binom.** For `0 ≤ ρ ≤ 1/2`, `∑_{i ≤ ρN} C(N,i) ≤ e^{N h(ρ)}`. -/
theorem sum_choose_le_exp_binEntropy (N : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) :
    (∑ i ∈ (range (N + 1)).filter (fun i : ℕ => (i : ℝ) ≤ ρ * N), (N.choose i : ℝ))
      ≤ Real.exp (N * binEntropy ρ) := by
  rcases h0.eq_or_lt with rfl | hρ
  · have : (range (N + 1)).filter (fun i : ℕ => (i : ℝ) ≤ 0 * N) = {0} := by
      ext i; simp only [mem_filter, mem_range, zero_mul, Nat.cast_nonpos, mem_singleton]
      omega
    simp [this]
  set s := 1 - ρ with hs
  have hs0 : 0 < s := by linarith
  have hrs : ρ ≤ s := by linarith
  -- each term is bounded by `C(N,i) ρ^i s^(N-i) e^{N h}`
  have key : ∀ i ∈ (range (N + 1)).filter (fun i : ℕ => (i : ℝ) ≤ ρ * N),
      (N.choose i : ℝ) ≤ Real.exp (N * binEntropy ρ) * ((N.choose i : ℝ) * ρ ^ i * s ^ (N - i)) := by
    intro i hi
    simp only [mem_filter, mem_range] at hi
    have hiN : i ≤ N := by omega
    have hpow : ρ ^ i * s ^ (N - i) = Real.exp (i * Real.log ρ + ((N - i : ℕ) : ℝ) * Real.log s) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hρ, Real.exp_log hs0]
    have hlog : Real.log ρ ≤ Real.log s := Real.log_le_log hρ hrs
    have hexp : 0 ≤ N * binEntropy ρ + (i * Real.log ρ + ((N - i : ℕ) : ℝ) * Real.log s) := by
      rw [binEntropy, Real.log_inv, Real.log_inv, Nat.cast_sub hiN]
      rw [← hs]
      nlinarith [hi.2]
    have : 1 ≤ Real.exp (N * binEntropy ρ) * (ρ ^ i * s ^ (N - i)) := by
      rw [hpow, ← Real.exp_add]; exact Real.one_le_exp hexp
    have hc : (0 : ℝ) ≤ N.choose i := by positivity
    nlinarith
  calc _ ≤ ∑ i ∈ (range (N + 1)).filter (fun i : ℕ => (i : ℝ) ≤ ρ * N),
        Real.exp (N * binEntropy ρ) * ((N.choose i : ℝ) * ρ ^ i * s ^ (N - i)) := sum_le_sum key
    _ = Real.exp (N * binEntropy ρ) * ∑ i ∈ (range (N + 1)).filter (fun i : ℕ => (i : ℝ) ≤ ρ * N),
        ((N.choose i : ℝ) * ρ ^ i * s ^ (N - i)) := by rw [mul_sum]
    _ ≤ Real.exp (N * binEntropy ρ) * ∑ i ∈ range (N + 1), ((N.choose i : ℝ) * ρ ^ i * s ^ (N - i)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro i _ _; have : 0 ≤ s := hs0.le; positivity
    _ = Real.exp (N * binEntropy ρ) := by
        have e : ∑ i ∈ range (N + 1), ((N.choose i : ℝ) * ρ ^ i * s ^ (N - i)) = (ρ + s) ^ N := by
          rw [add_pow]; apply sum_congr rfl; intro i _; ring
        rw [e, hs]; simp

/-- The weight `w(u) = h(u)/u` of a symbol of probability `u` (paper §2.2); `w(0) = 0`. -/
noncomputable def wt (u : ℝ) : ℝ := binEntropy u / u

/-- **lem:weights**, first half: `E W = 2 H(X_i)` for a bit with `P(X_i = 1) = p`. -/
theorem weight_mean {p : ℝ} :
    p * wt p + (1 - p) * wt (1 - p) = 2 * binEntropy p := by
  have h1 : ∀ u : ℝ, u * wt u = binEntropy u := by
    intro u
    unfold wt
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · field_simp
  rw [h1, h1, binEntropy_one_sub]; ring

/-- `u · w(u)² ≤ 4` for `0 ≤ u ≤ 1` (the paper proves `≤ 4/e`). -/
theorem mul_wt_sq_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : u * wt u ^ 2 ≤ 4 := by
  rcases h0.eq_or_lt with rfl | hu
  · simp
  rcases h1.eq_or_lt with rfl | hu1
  · simp [wt]
  -- h(u) ≤ u (1 + L), L = log(1/u)
  set L := Real.log u⁻¹ with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (one_le_inv₀ hu |>.2 h1)
  have hh : binEntropy u ≤ u * (1 + L) := by
    have hlog := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - u by linarith)
    have : (1 - u) * Real.log (1 - u)⁻¹ ≤ u := by
      rw [Real.log_inv]
      have e : 1 - (1 - u)⁻¹ = -(u / (1 - u)) := by field_simp; ring
      rw [e] at hlog
      have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 - u by linarith)
      have e2 : (1 - u) * -(u / (1 - u)) = -u := by field_simp
      linarith
    rw [binEntropy]; nlinarith
  have hhn : 0 ≤ binEntropy u := binEntropy_nonneg hu.le h1
  -- (1 + L)^2 ≤ 4 e^L and u e^L = 1
  have hexpL : Real.exp L = u⁻¹ := by rw [hL, Real.exp_log (inv_pos.2 hu)]
  have hsq : (1 + L) ^ 2 ≤ 4 * Real.exp L := by
    have := Real.add_one_le_exp (L / 2)
    have e : Real.exp L = Real.exp (L / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    rw [e]; nlinarith
  have : u * wt u ^ 2 = binEntropy u ^ 2 / u := by unfold wt; field_simp
  rw [this, div_le_iff₀ hu]
  calc binEntropy u ^ 2 ≤ (u * (1 + L)) ^ 2 := pow_le_pow_left₀ hhn hh 2
    _ = u * u * (1 + L) ^ 2 := by ring
    _ ≤ u * u * (4 * Real.exp L) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 4 * u := by rw [hexpL]; field_simp

/-- **lem:weights**, second half: `E W² ≤ 8`. -/
theorem weight_sq_mean {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    p * wt p ^ 2 + (1 - p) * wt (1 - p) ^ 2 ≤ 8 := by
  have := mul_wt_sq_le h0 h1
  have := mul_wt_sq_le (u := 1 - p) (by linarith) (by linarith)
  linarith

end ReadB
