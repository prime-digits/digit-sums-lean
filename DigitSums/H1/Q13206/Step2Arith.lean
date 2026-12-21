import Mathlib

/-!
# Q13206: exponent arithmetic of Step 2 (collective Hölder transfer) of `thm:collective-level`

With `‖R‖₂ ≪ N^{1/2+o(1)}`, `‖R‖_∞ ≪ N^{3/4+θ/2+ε'}`, `‖S_F‖_p ≪ N^{(p-1+(2-p)γ')/p+o(1)}` the product
`‖R‖₂^{2(p-1)/p} ‖R‖_∞^{(2-p)/p} ‖S_F‖_p` is `≪ N^{1+((2-p)/p)(θ/2-1/4+γ'+ε')+o(1)}`, which saves a power
of `N` once `θ < 1/2 - 2γ'` and `ε' < 1/4 - θ/2 - γ'`.
-/

open Real

namespace DigitSums.H1.Q13206.Step2Arith

/-- The Hölder weights add up: `2(p-1)/p + (2-p)/p = 1`. -/
theorem weights_sum (p : ℝ) (hp : p ≠ 0) : 2 * (p - 1) / p + (2 - p) / p = 1 := by
  field_simp; ring

/-- Exponent identity of the displayed Hölder estimate. -/
theorem exponent_identity (p θ γ ε : ℝ) (hp : p ≠ 0) :
    2 * (p - 1) / p * (1 / 2) + (2 - p) / p * (3 / 4 + θ / 2 + ε) + (p - 1 + (2 - p) * γ) / p =
      1 + (2 - p) / p * (θ / 2 - 1 / 4 + γ + ε) := by
  field_simp; ring

/-- The saving: `1 + ((2-p)/p)(θ/2-1/4+γ+ε) = 1 - c₀` with `c₀ > 0`. -/
theorem saving_pos (p θ γ ε : ℝ) (hp1 : 1 < p) (hp2 : p < 2) (hθ : θ < 1 / 2 - 2 * γ)
    (hε : ε < 1 / 4 - θ / 2 - γ) :
    0 < (2 - p) / p * (1 / 4 - θ / 2 - γ - ε) := by
  have h1 : 0 < (2 - p) / p := div_pos (by linarith) (by linarith)
  exact mul_pos h1 (by linarith)

/-- Assembly of the `o(1)`-exponent bounds into a power saving. All three norm bounds are
`≪_δ N^{e+δ}` for every `δ > 0`. -/
theorem step2_assembly (p θ γ ε : ℝ) (hp1 : 1 < p) (hp2 : p < 2) (hθ : θ < 1 / 2 - 2 * γ)
    (hε : ε < 1 / 4 - θ / 2 - γ)
    (X2 Xi Xp : ℝ → ℝ) (h2n : ∀ N, 0 ≤ X2 N) (hin : ∀ N, 0 ≤ Xi N) (hpn : ∀ N, 0 ≤ Xp N)
    (h2 : ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧ ∀ N : ℝ, 1 ≤ N → X2 N ≤ A * N ^ ((1 : ℝ) / 2 + δ))
    (hi : ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧ ∀ N : ℝ, 1 ≤ N → Xi N ≤ A * N ^ ((3 : ℝ) / 4 + θ / 2 + ε + δ))
    (hp : ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧ ∀ N : ℝ, 1 ≤ N →
      Xp N ≤ A * N ^ ((p - 1 + (2 - p) * γ) / p + δ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∀ N : ℝ, 1 ≤ N →
      X2 N ^ (2 * (p - 1) / p) * Xi N ^ ((2 - p) / p) * Xp N ≤ K * N ^ (1 - c) := by
  have hp0 : 0 < p := by linarith
  set c0 : ℝ := (2 - p) / p * (1 / 4 - θ / 2 - γ - ε) with hc0
  have hc0pos : 0 < c0 := saving_pos p θ γ ε hp1 hp2 hθ hε
  set δ : ℝ := c0 / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨A2, hA2, h2'⟩ := h2 δ hδ0
  obtain ⟨Ai, hAi, hi'⟩ := hi δ hδ0
  obtain ⟨Ap, hAp, hp'⟩ := hp δ hδ0
  have hu : 0 ≤ 2 * (p - 1) / p := by apply div_nonneg <;> linarith
  have hv : 0 ≤ (2 - p) / p := by apply div_nonneg <;> linarith
  refine ⟨c0 / 2, by positivity, A2 ^ (2 * (p - 1) / p) * Ai ^ ((2 - p) / p) * Ap, by positivity, ?_⟩
  intro N hN
  have hN0 : 0 < N := by linarith
  have b1 : X2 N ^ (2 * (p - 1) / p) ≤ (A2 * N ^ (1 / 2 + δ)) ^ (2 * (p - 1) / p) :=
    Real.rpow_le_rpow (h2n N) (h2' N hN) hu
  have b2 : Xi N ^ ((2 - p) / p) ≤ (Ai * N ^ (3 / 4 + θ / 2 + ε + δ)) ^ ((2 - p) / p) :=
    Real.rpow_le_rpow (hin N) (hi' N hN) hv
  have b3 := hp' N hN
  calc X2 N ^ (2 * (p - 1) / p) * Xi N ^ ((2 - p) / p) * Xp N
      ≤ (A2 * N ^ (1 / 2 + δ)) ^ (2 * (p - 1) / p) * (Ai * N ^ (3 / 4 + θ / 2 + ε + δ)) ^ ((2 - p) / p)
          * (Ap * N ^ ((p - 1 + (2 - p) * γ) / p + δ)) := by
        apply mul_le_mul (mul_le_mul b1 b2 (Real.rpow_nonneg (hin N) _) (by positivity)) b3 (hpn N) (by positivity)
    _ = A2 ^ (2 * (p - 1) / p) * Ai ^ ((2 - p) / p) * Ap *
          N ^ ((1 / 2 + δ) * (2 * (p - 1) / p) + (3 / 4 + θ / 2 + ε + δ) * ((2 - p) / p)
            + ((p - 1 + (2 - p) * γ) / p + δ)) := by
        rw [Real.mul_rpow hA2.le (by positivity), Real.mul_rpow hAi.le (by positivity),
          ← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le]
        have hsplit : ∀ e1 e2 e3 : ℝ, N ^ (e1 + e2 + e3) = N ^ e1 * N ^ e2 * N ^ e3 := by
          intro e1 e2 e3; rw [Real.rpow_add hN0, Real.rpow_add hN0]
        rw [hsplit]; ring
    _ = A2 ^ (2 * (p - 1) / p) * Ai ^ ((2 - p) / p) * Ap * N ^ (1 - c0 + 2 * δ) := by
        congr 2
        have := exponent_identity p θ γ ε hp0.ne'
        have hw := weights_sum p hp0.ne'
        have hh : (1 / 2 + δ) * (2 * (p - 1) / p) + (3 / 4 + θ / 2 + ε + δ) * ((2 - p) / p)
            + ((p - 1 + (2 - p) * γ) / p + δ) =
            (2 * (p - 1) / p * (1 / 2) + (2 - p) / p * (3 / 4 + θ / 2 + ε) + (p - 1 + (2 - p) * γ) / p)
              + δ * (2 * (p - 1) / p + (2 - p) / p) + δ := by ring
        rw [hh, this, hw, hc0]
        ring
    _ = A2 ^ (2 * (p - 1) / p) * Ai ^ ((2 - p) / p) * Ap * N ^ (1 - c0 / 2) := by
        congr 2
        rw [hδ]; ring

end DigitSums.H1.Q13206.Step2Arith
