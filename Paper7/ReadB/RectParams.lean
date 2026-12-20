/-
  ReadB/RectParams.lean — explicit choices of δ, of the tail parameters (σ, η, εT), and of the
  threshold M₀ beyond which every m-dependent loss bound of `rect_n` holds.
-/
import Mathlib
import ReadB.RectProof

open Finset Real

namespace ReadB

/-- δ = 1/Dδ with Dδ ≥ 18000 L: `3Lδ ≤ 1/6000`, and the entropy condition of lem:few. -/
theorem const_delta {L D : ℝ} (hL : 1 ≤ L) (hD : 18000 * L ≤ D) :
    0 ≤ L / D ∧ 3 * (L / D) ≤ 1 / 2 ∧
      3 * (L / D) * Real.log 2 + binEntropy (3 * (L / D)) ≤ 1 / 25 := by
  have hD0 : 0 < D := by linarith
  have hx0 : 0 ≤ L / D := by positivity
  have hx : 3 * (L / D) ≤ 1 / 6000 := by
    rw [mul_div_assoc', div_le_iff₀ hD0]; linarith
  refine ⟨hx0, by linarith, ?_⟩
  have hh := binEntropy_le_two_sqrt (show 0 ≤ 3 * (L / D) by positivity) (by linarith)
  have hs : Real.sqrt (3 * (L / D)) ≤ 1 / 77 := by
    calc Real.sqrt (3 * (L / D)) ≤ Real.sqrt ((1 / 77) ^ 2) :=
          Real.sqrt_le_sqrt (by norm_num; linarith)
      _ = 1 / 77 := Real.sqrt_sq (by norm_num)
  have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have : 3 * (L / D) * Real.log 2 ≤ 1 / 6000 := by
    calc 3 * (L / D) * Real.log 2 ≤ 3 * (L / D) * 1 :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ ≤ 1 / 6000 := by linarith
  linarith

/-- The tail parameters. -/
theorem tail_params {k : ℕ} (hk : 1 ≤ k) {r α ω : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hω0 : 0 < ω) (hω1 : ω ≤ 1) :
    ∃ σ η εT : ℝ, 0 < σ ∧ σ < η / 2 ∧ η / 2 < 1 / 4 ∧ 0 < εT ∧
      k * εT + k * binEntropy η + k * εT / σ + 4 * k * σ / η ^ 2
        ≤ Real.exp (-(Real.log k * k / 4)) ∧
      64 * εT / ω ≤ r / 26 ∧ 10 * εT / α ≤ r / 26 := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set ε₀ := Real.exp (-(Real.log k * k / 4)) with hε₀
  have hε₀0 : 0 < ε₀ := Real.exp_pos _
  have hε₀1 : ε₀ ≤ 1 := by
    rw [hε₀, Real.exp_le_one_iff]
    have := Real.log_nonneg hkr
    have : 0 ≤ Real.log k * k := by positivity
    linarith
  set η := (ε₀ / (16 * k)) ^ 2 with hη
  have hη0 : 0 < η := by positivity
  have hb : ε₀ / (16 * k) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hη1 : η ≤ 1 / 256 := by
    rw [hη]
    calc (ε₀ / (16 * k)) ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
      _ = 1 / 256 := by norm_num
  set σ := ε₀ * η ^ 2 / (32 * k) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσle : σ ≤ η / 32 := by
    rw [hσ, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : η ^ 2 ≤ η := by nlinarith
    have : ε₀ * η ^ 2 ≤ 1 * η := by nlinarith
    nlinarith
  set εT := ε₀ * σ * r * α * ω / (10000 * k) with hεT
  have hεT0 : 0 < εT := by positivity
  refine ⟨σ, η, εT, hσ0, by linarith, by linarith, hεT0, ?_, ?_, ?_⟩
  · have hsq : Real.sqrt η = ε₀ / (16 * k) := by rw [hη, Real.sqrt_sq (by positivity)]
    have h1 : (k : ℝ) * binEntropy η ≤ ε₀ / 8 := by
      have := binEntropy_le_two_sqrt hη0.le (by linarith)
      rw [hsq] at this
      calc (k : ℝ) * binEntropy η ≤ k * (2 * (ε₀ / (16 * k))) := mul_le_mul_of_nonneg_left this hk0.le
        _ = ε₀ / 8 := by field_simp; ring
    have h2 : 4 * k * σ / η ^ 2 = ε₀ / 8 := by rw [hσ]; field_simp; ring
    have hσ1 : σ ≤ 1 := by linarith
    have hprod : r * α * ω ≤ 1 := by
      have : r * α ≤ 1 := by nlinarith
      nlinarith
    have h3 : (k : ℝ) * εT ≤ ε₀ / 10000 := by
      have e : (k : ℝ) * εT = ε₀ * (σ * (r * α * ω)) / 10000 := by rw [hεT]; field_simp
      rw [e]
      have : σ * (r * α * ω) ≤ 1 := by nlinarith [mul_nonneg hσ0.le (show 0 ≤ r * α * ω by positivity)]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      nlinarith
    have h4 : (k : ℝ) * εT / σ ≤ ε₀ / 10000 := by
      have e : (k : ℝ) * εT / σ = ε₀ * (r * α * ω) / 10000 := by rw [hεT]; field_simp
      rw [e]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      nlinarith
    linarith
  · have e : 64 * εT / ω = r * (64 * ε₀ * σ * α / (10000 * k)) := by rw [hεT]; field_simp
    rw [e]
    have : 64 * ε₀ * σ * α / (10000 * k) ≤ 1 / 26 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hσ1 : σ ≤ 1 := by linarith
      have : ε₀ * σ * α ≤ 1 := by
        have : ε₀ * σ ≤ 1 := by nlinarith
        nlinarith
      nlinarith
    calc r * (64 * ε₀ * σ * α / (10000 * k)) ≤ r * (1 / 26) := mul_le_mul_of_nonneg_left this hr0.le
      _ = r / 26 := by ring
  · have e : 10 * εT / α = r * (10 * ε₀ * σ * ω / (10000 * k)) := by rw [hεT]; field_simp
    rw [e]
    have : 10 * ε₀ * σ * ω / (10000 * k) ≤ 1 / 26 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hσ1 : σ ≤ 1 := by linarith
      have : ε₀ * σ * ω ≤ 1 := by
        have : ε₀ * σ ≤ 1 := by nlinarith
        nlinarith
      nlinarith
    calc r * (10 * ε₀ * σ * ω / (10000 * k)) ≤ r * (1 / 26) := mul_le_mul_of_nonneg_left this hr0.le
      _ = r / 26 := by ring

theorem log_inv_nonneg' {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : 0 ≤ Real.log (1 / ε) := by
  apply Real.log_nonneg; rw [le_div_iff₀ h0]; linarith

/-- Rewriting helper for `exp_neg_le_of`. -/
theorem exp_neg_le_of' {a ε m : ℝ} (ha : 0 < a) (hε : 0 < ε) (hm : Real.log (1 / ε) / a ≤ m)
    {e : ℝ} (he : e = a * m) : Real.exp (-e) ≤ ε := by
  rw [he]; exact exp_neg_le_of ha hε hm

set_option maxHeartbeats 2000000 in
/-- The threshold `M₀` for the m-dependent loss bounds. -/
theorem m_thresholds {r α ω xδ xγ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hα0 : 0 < α) (hω0 : 0 < ω)
    (hxδ : 0 < xδ) (hxγ : 0 < xγ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → 1 ≤ α * m ∧ 1 ≤ ω * m ∧
      Real.exp (-((Real.log 3 - 1) * (3 * (xδ * m)))) + 2 * Real.exp (-(m / 10)) ≤ r / 26 ∧
      Real.exp (-((Real.log 3 - 1) * (3 * (xγ * m)))) ≤ r / 13 ∧
      Real.exp (-(ω * m * (3 * Real.log 2 - 1))) ≤ r / 13 ∧
      Real.exp (-(3 * (xγ * m) * ω * (2 * Real.log 2 - 1))) ≤ r / 13 ∧
      64 * Real.log 2 / (ω * m) ≤ r / 26 ∧ 10 * Real.log 2 / (α * m) ≤ r / 26 ∧
      Real.log 3 ≤ α * m / 20 := by
  have hl3 := one_lt_log_three
  have hl2 := log_two_gt
  have hl3p : 0 < Real.log 3 - 1 := by linarith
  have hl2a : 0 < 3 * Real.log 2 - 1 := by linarith
  have hl2b : 0 < 2 * Real.log 2 - 1 := by linarith
  have hL52 := log_inv_nonneg' (show 0 < r / 52 by positivity) (by linarith)
  have hL104 := log_inv_nonneg' (show 0 < r / 104 by positivity) (by linarith)
  have hL13 := log_inv_nonneg' (show 0 < r / 13 by positivity) (by linarith)
  have hlog3 : 0 ≤ Real.log 3 := by linarith
  have hlog2 : 0 ≤ Real.log 2 := by linarith
  set t1 := 1 / α
  set t2 := 1 / ω
  set t3 := Real.log (1 / (r / 52)) / ((Real.log 3 - 1) * (3 * xδ))
  set t3' := Real.log (1 / (r / 104)) / (1 / 10)
  set t4 := Real.log (1 / (r / 13)) / ((Real.log 3 - 1) * (3 * xγ))
  set t5 := Real.log (1 / (r / 13)) / (ω * (3 * Real.log 2 - 1))
  set t6 := Real.log (1 / (r / 13)) / (3 * xγ * ω * (2 * Real.log 2 - 1))
  set t7 := 64 * 26 * Real.log 2 / (ω * r)
  set t8 := 260 * Real.log 2 / (α * r)
  set t9 := 20 * Real.log 3 / α
  have h1 : 0 ≤ t1 := by positivity
  have h2 : 0 ≤ t2 := by positivity
  have h3 : 0 ≤ t3 := div_nonneg hL52 (by positivity)
  have h3' : 0 ≤ t3' := div_nonneg hL104 (by norm_num)
  have h4 : 0 ≤ t4 := div_nonneg hL13 (by positivity)
  have h5 : 0 ≤ t5 := div_nonneg hL13 (by positivity)
  have h6 : 0 ≤ t6 := div_nonneg hL13 (by positivity)
  have h7 : 0 ≤ t7 := by positivity
  have h8 : 0 ≤ t8 := by positivity
  have h9 : 0 ≤ t9 := by positivity
  refine ⟨t1 + t2 + t3 + t3' + t4 + t5 + t6 + t7 + t8 + t9, by positivity, ?_⟩
  intro m hm
  have hm1 : t1 ≤ m := by linarith
  have hm2 : t2 ≤ m := by linarith
  have hm3 : t3 ≤ m := by linarith
  have hm3' : t3' ≤ m := by linarith
  have hm4 : t4 ≤ m := by linarith
  have hm5 : t5 ≤ m := by linarith
  have hm6 : t6 ≤ m := by linarith
  have hm7 : t7 ≤ m := by linarith
  have hm8 : t8 ≤ m := by linarith
  have hm9 : t9 ≤ m := by linarith
  have hmpos : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hα0] at hm1; linarith
  · rw [div_le_iff₀ hω0] at hm2; linarith
  · have e1 := exp_neg_le_of' (a := (Real.log 3 - 1) * (3 * xδ)) (by positivity)
      (show 0 < r / 52 by positivity) hm3 (e := (Real.log 3 - 1) * (3 * (xδ * m))) (by ring)
    have e2 := exp_neg_le_of' (a := 1 / 10) (by norm_num) (show 0 < r / 104 by positivity) hm3'
      (e := (m : ℝ) / 10) (by ring)
    linarith
  · exact exp_neg_le_of' (a := (Real.log 3 - 1) * (3 * xγ)) (by positivity)
      (show 0 < r / 13 by positivity) hm4 (by ring)
  · exact exp_neg_le_of' (a := ω * (3 * Real.log 2 - 1)) (by positivity)
      (show 0 < r / 13 by positivity) hm5 (by ring)
  · exact exp_neg_le_of' (a := 3 * xγ * ω * (2 * Real.log 2 - 1)) (by positivity)
      (show 0 < r / 13 by positivity) hm6 (by ring)
  · rw [div_le_iff₀ (by positivity)]
    have : 64 * 26 * Real.log 2 ≤ m * (ω * r) := by rwa [div_le_iff₀ (by positivity)] at hm7
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have : 260 * Real.log 2 ≤ m * (α * r) := by rwa [div_le_iff₀ (by positivity)] at hm8
    nlinarith
  · have : 20 * Real.log 3 ≤ m * α := by rwa [div_le_iff₀ hα0] at hm9
    linarith

end ReadB
