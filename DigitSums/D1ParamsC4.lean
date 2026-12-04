/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L028 Target 5 (Paper D1 `digit_sums_three_primes.tex`, §3, condition `(C4)`):
completes the parameter set `(C0)–(C4)` on top of `DigitSums.D1Params` (without editing `D1Params.lean`).

Condition `(C4)`: `η ≤ 1 / (2 G)` and `144 * η^3 ≤ 1`, where `η = etaOf K₂ L = K₂ * √(ln L / L)`.
Combined with `D1Params.C0_C1_C2_C3_eventually`, all five conditions `(C0)–(C4)` hold for all
`L ≥ L₀(G, A, C₂, K₂)` and `X ≥ 2^(L - 1)`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import Mathlib
import DigitSums.D1Params

set_option autoImplicit false

namespace DigitSums.D1ParamsC4

open DigitSums.D1Params

/-- Elementary bound `Real.log x ≤ 2 * √x` for all `x ≥ 1` (from `log y ≤ y - 1` at `y = √x`). -/
lemma log_le_two_sqrt {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsq_pos
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt (by linarith)]; ring
  linarith

/-- **Paper: D1 §3, condition `(C4)`**:
for every `G ≥ 2` and `K₂ > 0`, there exists `L₀` such that for all `L ≥ L₀`,
`etaOf K₂ L ≤ 1 / (2 * G)` and `144 * (etaOf K₂ L) ^ 3 ≤ 1`. -/
theorem C4_eventually {G : ℕ} (hG : 2 ≤ G) {K₂ : ℝ} (hK2 : 0 < K₂) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      etaOf K₂ L ≤ 1 / (2 * (G : ℝ)) ∧ 144 * (etaOf K₂ L) ^ 3 ≤ 1 := by
  have hGpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (show 0 < G by omega)
  set M : ℝ := max (2 * (G : ℝ)) 6
  have hM_pos : 0 < M := by positivity
  -- Need K₂ * √(log L / L) ≤ 1 / M; using log L ≤ 2 √L, √(log L / L) ≤ √(2 / √L),
  -- so it suffices that 2 * K₂² * M² ≤ √L, i.e., L ≥ (2 * K₂² * M²)².
  set B : ℝ := 2 * K₂ ^ 2 * M ^ 2
  refine ⟨max 1 (⌈B ^ 2⌉₊ + 1), fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hB2_le : B ^ 2 ≤ (L : ℝ) := by
    have hceil : ⌈B ^ 2⌉₊ + 1 ≤ L := le_trans (le_max_right _ _) hL
    have h1 : B ^ 2 ≤ (⌈B ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈B ^ 2⌉₊ : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show ⌈B ^ 2⌉₊ ≤ L by omega)
    linarith
  have hB_le_sqrt : B ≤ Real.sqrt (L : ℝ) := by
    have hBnn : 0 ≤ B := by positivity
    rw [← Real.sqrt_sq hBnn]
    exact Real.sqrt_le_sqrt hB2_le
  have hlog_div : Real.log (L : ℝ) / (L : ℝ) ≤ 2 / Real.sqrt (L : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 hLpos
    rw [div_le_div_iff₀ hLpos hsq_pos]
    calc Real.log (L : ℝ) * Real.sqrt (L : ℝ)
        ≤ (2 * Real.sqrt (L : ℝ)) * Real.sqrt (L : ℝ) :=
          mul_le_mul_of_nonneg_right (log_le_two_sqrt hL1R) hsq_pos.le
      _ = 2 * (Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ)) := by ring
      _ = 2 * (L : ℝ) := by rw [Real.mul_self_sqrt hLpos.le]
  have heta_le_invM : etaOf K₂ L ≤ 1 / M := by
    unfold etaOf
    have hsq_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 hLpos
    have h1 : K₂ ^ 2 * (Real.log (L : ℝ) / (L : ℝ)) ≤ (1 / M) ^ 2 := by
      calc K₂ ^ 2 * (Real.log (L : ℝ) / (L : ℝ))
          ≤ K₂ ^ 2 * (2 / Real.sqrt (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_div (by positivity)
        _ = (2 * K₂ ^ 2) / Real.sqrt (L : ℝ) := by ring
        _ ≤ (2 * K₂ ^ 2) / B := div_le_div_of_nonneg_left (by positivity) (by positivity) hB_le_sqrt
        _ = (1 / M) ^ 2 := by simp only [B]; field_simp
    have hlog_nn : 0 ≤ Real.log (L : ℝ) / (L : ℝ) :=
      div_nonneg (Real.log_nonneg hL1R) hLpos.le
    have hsq_eq : (K₂ * Real.sqrt (Real.log (L : ℝ) / (L : ℝ))) ^ 2 =
        K₂ ^ 2 * (Real.log (L : ℝ) / (L : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt hlog_nn]
    nlinarith [sq_nonneg (K₂ * Real.sqrt (Real.log (L : ℝ) / (L : ℝ)) - 1 / M),
      show (0 : ℝ) ≤ K₂ * Real.sqrt (Real.log (L : ℝ) / (L : ℝ)) by positivity,
      show (0 : ℝ) ≤ 1 / M by positivity]
  constructor
  · have hM_ge : 2 * (G : ℝ) ≤ M := le_max_left _ _
    exact heta_le_invM.trans (one_div_le_one_div_of_le (by positivity) hM_ge)
  · have hM_ge6 : (6 : ℝ) ≤ M := le_max_right _ _
    have heta_le6 : etaOf K₂ L ≤ 1 / 6 :=
      heta_le_invM.trans (one_div_le_one_div_of_le (by norm_num) hM_ge6)
    have heta_nn : 0 ≤ etaOf K₂ L := by
      unfold etaOf; exact mul_nonneg hK2.le (Real.sqrt_nonneg _)
    have hcube : (etaOf K₂ L) ^ 3 ≤ (1 / 6 : ℝ) ^ 3 :=
      pow_le_pow_left₀ heta_nn heta_le6 3
    linarith

/-- **Paper: D1 §3, full parameter set `(C0)–(C4)`**:
combines `D1Params.C0_C1_C2_C3_eventually` with `C4_eventually` so that all five conditions
`(C0), (C1), (C2), (C3), (C4)` hold simultaneously for all `L ≥ L₀` and `X ≥ 2^(L - 1)`. -/
theorem C0_C1_C2_C3_C4_eventually {G A : ℕ} (hG : 2 ≤ G) (hA : 1 ≤ A) {C₂ K₂ : ℝ}
    (hC2 : 0 < C₂) (hK2 : 0 < K₂) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ X : ℝ, (2 : ℝ) ^ (L - 1) ≤ X →
      (8 ≤ L ∧ Pof L ≤ X ^ (2 / 5 : ℝ) ∧
        2 * (muOf L : ℝ) + 3 ≤ (L : ℝ) / (2 * Real.logb 2 (G : ℝ))) ∧
      (4 * (A : ℝ) * Pof L < (2 : ℝ) ^ (muOf L) ∧
        6 * (A : ℝ) * (Kof G K₂ L : ℝ) * Hof L * (2 : ℝ) ^ (-(muOf L : ℤ)) +
          2 * (A : ℝ) * Pof L / X < 1 / ((G : ℝ) ^ 2 * Pof L ^ 2) ∧
        3 * (Kof G K₂ L : ℝ) * Hof L * (2 : ℝ) ^ (-(muOf L : ℤ)) < 1 / 8) ∧
      ((3 / 2 : ℝ) ≤ astarOf L ∧ 1 ≤ Zof G K₂ L ∧ eps0Of G K₂ L ≤ etaOf K₂ L ∧
        48 * (Kof G K₂ L : ℝ) ^ 4 * Zof G K₂ L ^ (4 * Kof G K₂ L) / (Hof L + 1) ≤ 1 / 2) ∧
      (2200 * (Kof G K₂ L : ℝ) ^ 6 * Zof G K₂ L ^ (6 * Kof G K₂ L) *
        (1 / (Hof L + 1) + BratioOf C₂ L) ≤ (L : ℝ) ^ (-(4 : ℤ))) ∧
      (etaOf K₂ L ≤ 1 / (2 * (G : ℝ)) ∧ 144 * (etaOf K₂ L) ^ 3 ≤ 1) := by
  obtain ⟨L₁, h1⟩ := C0_C1_C2_C3_eventually hG hA hC2 hK2
  obtain ⟨L₂, h2⟩ := C4_eventually hG hK2
  refine ⟨max L₁ L₂, fun L hL X hX => ?_⟩
  obtain ⟨c0, c1, c2, c3⟩ := h1 L (le_trans (le_max_left _ _) hL) X hX
  exact ⟨c0, c1, c2, c3, h2 L (le_trans (le_max_right _ _) hL)⟩

end DigitSums.D1ParamsC4

#print axioms DigitSums.D1ParamsC4.C4_eventually
#print axioms DigitSums.D1ParamsC4.C0_C1_C2_C3_C4_eventually
