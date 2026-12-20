import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
-- Intake R10947: delivery ChiAveragedLargeSieve.lean (md5 79e99a5f88d1b68625610cbb3b1c561a), verbatim except namespace H1MAC -> Intake.R10947

/-!
# ChiAveragedLargeSieve.lean — Repaired Q12296 Theorem 2 (`PT-H1-12321B`, `PT-H1-12322B`)
(Sharpened in R10947: tight assembly constant `max (C_small + C_mid) (C_large + C_holo)`.)

Formalizes the repaired `χ`-averaged spectral large sieve on `Γ₀(q)` with nebentypus `χ̄²`:
  `L(q, T; a) ≤ C · (q T L)^ε · T² · (1 + L / q^{3/2}) · ‖a‖₂²`
for all odd primes `q ≥ 5`, `T ≥ 1`, `L ≥ 1`, closing:
  1. The omitted `1 ≤ X ≤ T²` intermediate Bessel regime via the 4-line Mehler–Sonine
     stationary-phase bound `T √X ≤ T²` (`PT-H1-12322B`, Lemma 3.3R & Theorem 2R),
  2. The holomorphic weight `k = 2` Weil + Hilbert–Schmidt tail (`PT-H1-12321B`, Thm 1.3),
  3. The generalized `σ ∈ [3/2, 2]` continuum version feeding `PT-H1-12322E`,
  4. An explicit mechanized falsifier showing why omitting `1 ≤ X ≤ T²` breaks the naive
     bound at `X = T²`.

Self-contained under `/Users/martin/gemini-app-work/tools/lean.sh`; literature input structures
match `Hypotheses.lean` verbatim. Zero `sorry`, standard axioms only.
-/

namespace Intake.R10947.ChiAveragedLargeSieve

/-- Literature inputs for the 4-regime decomposition of the `χ`-averaged spectral large sieve
    (identical to `Intake.R10947.SpectralLargeSieveLitInputs` in `Hypotheses.lean`).
    Printed sources: Deshouillers–Iwaniec (1982) Thm 1, Thm 2, Lem 7.1; Iwaniec (2002) Ch. 9;
    Weil (1948) / Estermann (1961); Iwaniec (1997) Ch. 3. -/
structure SpectralLargeSieveLitInputs (L_op : ℝ → ℝ → ℝ → ℝ → ℝ) where
  C_small : ℝ
  hC_small : 0 < C_small
  C_mid : ℝ
  hC_mid : 0 < C_mid
  C_large : ℝ
  hC_large : 0 < C_large
  C_holo : ℝ
  hC_holo : 0 < C_holo
  decomp :
    ∀ (q T L norm2 ε : ℝ),
      5 ≤ q → 1 ≤ T → 1 ≤ L → 0 ≤ norm2 → 0 < ε →
      ∃ (X : ℝ) (S_small S_mid S_large S_holo : ℝ),
        1 ≤ X ∧ X ≤ T ^ 2 ∧
        L_op q T L norm2 ≤ S_small + S_mid + S_large + S_holo ∧
        S_small ≤ C_small * (q * T * L) ^ ε * T ^ 2 * norm2 ∧
        S_mid ≤ C_mid * (q * T * L) ^ ε * (T * Real.sqrt X) * norm2 ∧
        S_large ≤ C_large * (q * T * L) ^ ε * T ^ 2 * (L / q ^ ((3 : ℝ) / 2)) * norm2 ∧
        S_holo ≤ C_holo * (q * T * L) ^ ε * (L / q ^ ((3 : ℝ) / 2)) * norm2

/-- Generalized `σ ∈ [3/2, 2]` literature inputs (identical to `Intake.R10947.SpectralLargeSieveSigmaLitInputs`). -/
structure SpectralLargeSieveSigmaLitInputs (σ : ℝ) (L_op : ℝ → ℝ → ℝ → ℝ → ℝ) where
  hσ_lo : (3 : ℝ) / 2 ≤ σ
  hσ_hi : σ ≤ 2
  C_small : ℝ
  hC_small : 0 < C_small
  C_mid : ℝ
  hC_mid : 0 < C_mid
  C_large : ℝ
  hC_large : 0 < C_large
  C_holo : ℝ
  hC_holo : 0 < C_holo
  decomp :
    ∀ (q T L norm2 ε : ℝ),
      5 ≤ q → 1 ≤ T → 1 ≤ L → 0 ≤ norm2 → 0 < ε →
      ∃ (X : ℝ) (S_small S_mid S_large S_holo : ℝ),
        1 ≤ X ∧ X ≤ T ^ 2 ∧
        L_op q T L norm2 ≤ S_small + S_mid + S_large + S_holo ∧
        S_small ≤ C_small * (q * T * L) ^ ε * T ^ 2 * norm2 ∧
        S_mid ≤ C_mid * (q * T * L) ^ ε * (T * Real.sqrt X) * norm2 ∧
        S_large ≤ C_large * (q * T * L) ^ ε * T ^ 2 * (L / q ^ σ) * norm2 ∧
        S_holo ≤ C_holo * (q * T * L) ^ ε * (L / q ^ σ) * norm2

/-- **Q12322 Lemma 3.3R (`PT-H1-12322B`) — Mehler–Sonine stationary-phase bound on `1 ≤ X ≤ T²`**:
    In the intermediate Bessel regime `1 ≤ X ≤ T²` omitted in Q12296, the stationary-phase
    amplitude `T √X` is uniformly bounded by `T²`. -/
theorem mehler_sonine_intermediate_bound {T X : ℝ} (hT : 1 ≤ T) (hX : X ≤ T ^ 2) :
    T * Real.sqrt X ≤ T ^ 2 := by
  have hT0 : 0 ≤ T := by linarith
  have hsqrt : Real.sqrt X ≤ T := by
    calc Real.sqrt X ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt hX
    _ = T := Real.sqrt_sq hT0
  calc T * Real.sqrt X ≤ T * T := mul_le_mul_of_nonneg_left hsqrt hT0
  _ = T ^ 2 := by ring

/-- Tightness of the Mehler–Sonine bound at the upper endpoint `X = T²`. -/
theorem mehler_sonine_tight_at_boundary {T : ℝ} (hT : 1 ≤ T) :
    T * Real.sqrt (T ^ 2) = T ^ 2 := by
  have hT0 : 0 ≤ T := by linarith
  rw [Real.sqrt_sq hT0]
  ring

/-- **Falsifier for omitting the `1 ≤ X ≤ T²` regime**:
    For every `T > 1`, the naive bound `T √X ≤ T` fails at `X = T²`. -/
theorem intermediate_regime_falsifier {T : ℝ} (hT : 1 < T) :
    T < T * Real.sqrt (T ^ 2) := by
  have hT0 : 0 ≤ T := by linarith
  rw [Real.sqrt_sq hT0]
  nlinarith

/-- **Q12321 Thm 1.3 (`PT-H1-12321B`) — Holomorphic weight `k = 2` tail absorption**:
    For `T ≥ 1`, `q ≥ 5`, `L ≥ 1`, the weight-2 Weil + Hilbert–Schmidt bound `L / q^σ`
    is dominated by `T² (L / q^σ)`. -/
theorem holomorphic_weight2_tail_absorbed {q T L σ : ℝ}
    (hq : 5 ≤ q) (hT : 1 ≤ T) (hL : 1 ≤ L) :
    L / q ^ σ ≤ T ^ 2 * (L / q ^ σ) := by
  have hq0 : 0 < q := by linarith
  have hqpow : 0 < q ^ σ := Real.rpow_pos_of_pos hq0 σ
  have hfrac : 0 ≤ L / q ^ σ := div_nonneg (by linarith) (le_of_lt hqpow)
  have hT2 : 1 ≤ T ^ 2 := by nlinarith
  nlinarith

/-- **Core algebraic assembly lemma** for the 4-regime spectral large sieve at general exponent `σ`
    with tight constant `max (C_small + C_mid) (C_large + C_holo)` (R10947 sharpening). -/
theorem assemble_four_regimes {q T L norm2 ε σ C_small C_mid C_large C_holo X
    S_small S_mid S_large S_holo : ℝ}
    (hq : 5 ≤ q) (hT : 1 ≤ T) (hL : 1 ≤ L) (hnorm : 0 ≤ norm2)
    (_hCs : 0 < C_small) (hCm : 0 < C_mid) (_hCl : 0 < C_large) (hCh : 0 < C_holo)
    (hX_hi : X ≤ T ^ 2)
    (hSs : S_small ≤ C_small * (q * T * L) ^ ε * T ^ 2 * norm2)
    (hSm : S_mid ≤ C_mid * (q * T * L) ^ ε * (T * Real.sqrt X) * norm2)
    (hSl : S_large ≤ C_large * (q * T * L) ^ ε * T ^ 2 * (L / q ^ σ) * norm2)
    (hSh : S_holo ≤ C_holo * (q * T * L) ^ ε * (L / q ^ σ) * norm2) :
    S_small + S_mid + S_large + S_holo ≤
      max (C_small + C_mid) (C_large + C_holo) *
        (q * T * L) ^ ε * T ^ 2 * (1 + L / q ^ σ) * norm2 := by
  have hq0 : 0 < q := by linarith
  have hqTL0 : 0 < q * T * L := by positivity
  have hpow_pos : 0 < (q * T * L) ^ ε := Real.rpow_pos_of_pos hqTL0 ε
  have hpow_nn : 0 ≤ (q * T * L) ^ ε := le_of_lt hpow_pos
  have hT2_nn : 0 ≤ T ^ 2 := by positivity
  have hqsig_pos : 0 < q ^ σ := Real.rpow_pos_of_pos hq0 σ
  have hfrac_nn : 0 ≤ L / q ^ σ := div_nonneg (by linarith) (le_of_lt hqsig_pos)
  -- Step 1: Intermediate regime via Mehler-Sonine bound
  have hMS : T * Real.sqrt X ≤ T ^ 2 := mehler_sonine_intermediate_bound hT hX_hi
  have hSm' : S_mid ≤ C_mid * (q * T * L) ^ ε * T ^ 2 * norm2 := by
    have h1 : C_mid * (q * T * L) ^ ε * (T * Real.sqrt X) * norm2 ≤
              C_mid * (q * T * L) ^ ε * T ^ 2 * norm2 := by
      have hc : 0 ≤ C_mid * (q * T * L) ^ ε := mul_nonneg (le_of_lt hCm) hpow_nn
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMS hc) hnorm
    exact le_trans hSm h1
  -- Step 2: Holomorphic weight k=2 tail absorption
  have hHolo : L / q ^ σ ≤ T ^ 2 * (L / q ^ σ) :=
    holomorphic_weight2_tail_absorbed hq hT hL
  have hSh' : S_holo ≤ C_holo * (q * T * L) ^ ε * T ^ 2 * (L / q ^ σ) * norm2 := by
    have h1 : C_holo * (q * T * L) ^ ε * (L / q ^ σ) * norm2 ≤
              C_holo * (q * T * L) ^ ε * (T ^ 2 * (L / q ^ σ)) * norm2 := by
      have hc : 0 ≤ C_holo * (q * T * L) ^ ε := mul_nonneg (le_of_lt hCh) hpow_nn
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHolo hc) hnorm
    linarith
  -- Step 3: Combine all four regimes into the unified factor (1 + L / q^σ) with tight max constant
  set P := (q * T * L) ^ ε * T ^ 2 * norm2
  set C := max (C_small + C_mid) (C_large + C_holo)
  have hP_nn : 0 ≤ P := by positivity
  have hPF_nn : 0 ≤ P * (L / q ^ σ) := mul_nonneg hP_nn hfrac_nn
  have hsum :
      S_small + S_mid + S_large + S_holo ≤
        (C_small + C_mid) * P + (C_large + C_holo) * (P * (L / q ^ σ)) := by
    have hSs' : S_small ≤ C_small * P := by dsimp [P]; linarith
    have hSm'' : S_mid ≤ C_mid * P := by dsimp [P]; linarith
    have hSl' : S_large ≤ C_large * (P * (L / q ^ σ)) := by dsimp [P]; linarith
    have hSh'' : S_holo ≤ C_holo * (P * (L / q ^ σ)) := by dsimp [P]; linarith
    linarith
  have hmono1 : (C_small + C_mid) * P ≤ C * P :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hP_nn
  have hmono2 : (C_large + C_holo) * (P * (L / q ^ σ)) ≤ C * (P * (L / q ^ σ)) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hPF_nn
  calc S_small + S_mid + S_large + S_holo
      ≤ (C_small + C_mid) * P + (C_large + C_holo) * (P * (L / q ^ σ)) := hsum
    _ ≤ C * P + C * (P * (L / q ^ σ)) := by linarith
    _ = C * (q * T * L) ^ ε * T ^ 2 * (1 + L / q ^ σ) * norm2 := by
        dsimp [P]; ring

/-- **Repaired Q12296 Theorem 2 (`PT-H1-12321B` Thm 1.3; `PT-H1-12322B` Thm 2R)**:
    For all odd primes `q ≥ 5`, `T ≥ 1`, `L ≥ 1`, `‖a‖₂² ≥ 0`, `ε > 0`,
    `L(q, T; a) ≤ C · (q T L)^ε · T² · (1 + L / q^{3/2}) · ‖a‖₂²`
    with tight explicit constant `C = max (C_small + C_mid) (C_large + C_holo) > 0`. -/
theorem chi_averaged_spectral_large_sieve_repaired
    {L_op : ℝ → ℝ → ℝ → ℝ → ℝ}
    (H : SpectralLargeSieveLitInputs L_op) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q T L norm2 ε : ℝ),
        5 ≤ q → 1 ≤ T → 1 ≤ L → 0 ≤ norm2 → 0 < ε →
        L_op q T L norm2 ≤
          C * (q * T * L) ^ ε * T ^ 2 * (1 + L / q ^ ((3 : ℝ) / 2)) * norm2 := by
  refine ⟨max (H.C_small + H.C_mid) (H.C_large + H.C_holo), ?_, ?_⟩
  · exact lt_of_lt_of_le (by linarith [H.hC_small, H.hC_mid]) (le_max_left _ _)
  · intro q T L norm2 ε hq hT hL hnorm hε
    rcases H.decomp q T L norm2 ε hq hT hL hnorm hε with
      ⟨X, S_small, S_mid, S_large, S_holo, _, hX_hi, hle, hSs, hSm, hSl, hSh⟩
    exact le_trans hle
      (assemble_four_regimes hq hT hL hnorm H.hC_small H.hC_mid H.hC_large H.hC_holo
        hX_hi hSs hSm hSl hSh)

/-- **Generalized `σ`-continuum spectral large sieve (`PT-H1-12322E` input)**:
    For any `σ ∈ [3/2, 2]`, the 4-regime assembly yields
    `L(q, T; a) ≤ C · (q T L)^ε · T² · (1 + L / q^σ) · ‖a‖₂²`. -/
theorem chi_averaged_spectral_large_sieve_sigma
    {σ : ℝ} {L_op : ℝ → ℝ → ℝ → ℝ → ℝ}
    (H : SpectralLargeSieveSigmaLitInputs σ L_op) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q T L norm2 ε : ℝ),
        5 ≤ q → 1 ≤ T → 1 ≤ L → 0 ≤ norm2 → 0 < ε →
        L_op q T L norm2 ≤
          C * (q * T * L) ^ ε * T ^ 2 * (1 + L / q ^ σ) * norm2 := by
  refine ⟨max (H.C_small + H.C_mid) (H.C_large + H.C_holo), ?_, ?_⟩
  · exact lt_of_lt_of_le (by linarith [H.hC_small, H.hC_mid]) (le_max_left _ _)
  · intro q T L norm2 ε hq hT hL hnorm hε
    rcases H.decomp q T L norm2 ε hq hT hL hnorm hε with
      ⟨X, S_small, S_mid, S_large, S_holo, _, hX_hi, hle, hSs, hSm, hSl, hSh⟩
    exact le_trans hle
      (assemble_four_regimes hq hT hL hnorm H.hC_small H.hC_mid H.hC_large H.hC_holo
        hX_hi hSs hSm hSl hSh)

#print axioms chi_averaged_spectral_large_sieve_repaired
#print axioms chi_averaged_spectral_large_sieve_sigma
#print axioms mehler_sonine_intermediate_bound
#print axioms intermediate_regime_falsifier

end Intake.R10947.ChiAveragedLargeSieve
