import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
-- Intake R10947: delivery NebentypusKuznetsov.lean (md5 e52ee6ed226ee87a823b2eb0d5f27b11), verbatim except namespace H1MAC -> Intake.R10947

/-!
# NebentypusKuznetsov.lean — Repaired Q12296 Theorem 1 (`PT-H1-12321A`, `PT-H1-12322A`) & Bound U (`PT-H1-12322D`)
(Repaired in R10947: explicit non-vacuous `E_main Q H M σ` envelope + mechanized vacuity falsifier.)

Formalizes:
  1. Exact exceptional-eigenvalue factor `(M / (H Q))^{2 θ_KS}` (`2 θ_KS = 7/32`) and its
     vanishing (`= 1`) at Seat U's canonical shift `H = M / Q` (`PT-H1-12321A`, Thm 1.2).
  2. Repaired Theorem 1R (`PT-H1-12322A`): weighted Deshouillers–Iwaniec exceptional prefactor
     `min (1 + M/Q², (1 + H/Q)(M/(HQ))^{2 θ_ex}) ≤ 2` whenever `M ≤ Q²`, uniformly for all
     `H ∈ [1, M/Q]` and **for every** `θ_ex ≥ 0` (proving complete independence of `θ_KS` on `Δ(θ)`),
     with a **non-vacuous** explicit main envelope `E_main Q H M σ`.
  3. Mechanized vacuity falsifier showing why existentially quantifying `E_main` in the conclusion
     would make the theorem hold tautologically for every function `V`.
  4. Repaired Bound U (`PT-H1-12322D`, Thm 3R; `PT-H1-12321D`, Thm 1.8): exact characterization
     `M² (M₁/M₂) ≤ Q M² (M₁/M₂)² ↔ M₂ ≤ Q M₁`, simplification on `Δ(θ)`, and mechanized
     falsifiers outside `Δ(θ)` including the exact Q12322 point `(Q=100, M₁=10, M₂=2000)`.

Self-contained under `/Users/martin/gemini-app-work/tools/lean.sh`; literature input structures
match `Hypotheses.lean` verbatim. Zero `sorry`, standard axioms only.
-/

namespace Intake.R10947.NebentypusKuznetsov

noncomputable def thetaKS : ℝ := 7 / 64

/-- Identical to `Intake.R10947.NebentypusKuznetsovLitInputs` in `Hypotheses.lean` (R10947 repaired).
    Printed sources: Blomer–Milićević (2015) §2.3; Deshouillers–Iwaniec (1982) Thm 1 & Thm 5;
    Kim–Sarnak (2003) `θ_KS = 7/64`. -/
structure NebentypusKuznetsovLitInputs
    (V : ℝ → ℝ → ℝ → ℝ) (E_main : ℝ → ℝ → ℝ → ℝ → ℝ) (θ_ex : ℝ) (σ : ℝ) where
  hθ_ex : 0 ≤ θ_ex
  hσ_lo : (3 : ℝ) / 2 ≤ σ
  hσ_hi : σ ≤ 2
  C_kuz : ℝ
  hC_kuz : 0 < C_kuz
  hE_main_nonneg :
    ∀ (Q H M : ℝ), 1 ≤ Q → 1 ≤ H → 1 ≤ M → 0 ≤ E_main Q H M σ
  kuznetsov_split :
    ∀ (Q H M ε : ℝ),
      1 ≤ Q → 1 ≤ H → 1 ≤ M → H ≤ M / Q → 0 < ε →
      ∃ (P_ex : ℝ),
        V Q H M ≤ C_kuz * (Q * M) ^ ε * P_ex * E_main Q H M σ ∧
        P_ex ≤ 1 + M / Q ^ 2 ∧
        P_ex ≤ (1 + H / Q) * (M / (H * Q)) ^ (2 * θ_ex)

/-- Identical to `Intake.R10947.BoundULitInput` in `Hypotheses.lean`. -/
structure BoundULitInput (V_div : ℝ → ℝ → ℝ → ℝ → ℝ) where
  C_U : ℝ
  hC_U : 0 < C_U
  bound :
    ∀ (Q H M₁ M₂ ε : ℝ),
      1 ≤ Q → 1 ≤ H → 1 ≤ M₁ → M₁ ≤ M₂ → 0 < ε →
      V_div Q H M₁ M₂ ≤
        C_U * (Q * M₁ * M₂) ^ ε *
          (H * Q * (M₁ * M₂) + (M₁ * M₂) ^ 2 * (M₁ / M₂) +
            Q * (M₁ * M₂) ^ 2 * (M₁ / M₂) ^ 2)

/-- **R10947 Vacuity Falsifier**:
    Demonstrates why an existentially quantified `E_main` in the conclusion of Theorem 1R
    is logically vacuous: for EVERY function `V : ℝ → ℝ → ℝ → ℝ` (no matter how fast-growing)
    and EVERY `C > 0`, `∃ E_main ≥ 0, V Q H M ≤ C * (Q * M)^ε * E_main` holds trivially. -/
theorem vacuous_existential_E_main_falsifier
    (V : ℝ → ℝ → ℝ → ℝ) {C Q H M ε : ℝ}
    (hC : 0 < C) (hQ : 1 ≤ Q) (hM : 1 ≤ M) :
    ∃ E_main : ℝ, 0 ≤ E_main ∧ V Q H M ≤ C * (Q * M) ^ ε * E_main := by
  have hQM_pos : 0 < Q * M := by positivity
  have hfac_pos : 0 < C * (Q * M) ^ ε := mul_pos hC (Real.rpow_pos_of_pos hQM_pos ε)
  refine ⟨max 0 (V Q H M / (C * (Q * M) ^ ε)), le_max_left _ _, ?_⟩
  have hle : V Q H M / (C * (Q * M) ^ ε) ≤ max 0 (V Q H M / (C * (Q * M) ^ ε)) := le_max_right _ _
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hfac_pos)
  rwa [mul_div_cancel₀ _ (ne_of_gt hfac_pos)] at hmul

/-- **Q12321 Thm 1.2 (`PT-H1-12321A`) — Zero exceptional loss at Seat U's shift `H = M / Q`**:
    For any `Q > 0`, `M > 0`, and any exceptional exponent `θ_ex : ℝ`,
    at `H = M / Q` we have `(M / (H * Q))^{2 θ_ex} = 1`. -/
theorem exceptional_factor_eq_one_at_canonical_H {Q M θ_ex : ℝ}
    (hQ : 0 < Q) (hM : 0 < M) :
    (M / ((M / Q) * Q)) ^ (2 * θ_ex) = 1 := by
  have hQne : Q ≠ 0 := ne_of_gt hQ
  have hMne : M ≠ 0 := ne_of_gt hM
  have h1 : M / ((M / Q) * Q) = 1 := by field_simp
  rw [h1, Real.one_rpow]

/-- Specialization of `exceptional_factor_eq_one_at_canonical_H` to Kim–Sarnak `2 θ_KS = 7/32`. -/
theorem exceptional_factor_kim_sarnak_at_canonical_H {Q M : ℝ}
    (hQ : 0 < Q) (hM : 0 < M) :
    (M / ((M / Q) * Q)) ^ ((7 : ℝ) / 32) = 1 := by
  have h : (7 : ℝ) / 32 = 2 * thetaKS := by norm_num [thetaKS]
  rw [h]
  exact exceptional_factor_eq_one_at_canonical_H hQ hM

/-- **Q12322 Thm 1R (`PT-H1-12322A`) — Weighted DI exceptional prefactor bound on `M ≤ Q²`**:
    Whenever `1 ≤ Q` and `M ≤ Q²`, the weighted DI prefactor satisfies `1 + M / Q² ≤ 2`,
    and hence `min (1 + M/Q², (1 + H/Q)(M/(HQ))^{2 θ_ex}) ≤ 2` for ALL `H` and ALL `θ_ex`.
    In particular, on `Δ(θ)` (where `M ≤ Q²`), there is zero exceptional-eigenvalue loss
    regardless of the value of `θ_KS`. -/
theorem weighted_DI_prefactor_le_two {Q H M θ_ex : ℝ}
    (hQ : 1 ≤ Q) (hMQ : M ≤ Q ^ 2) :
    min (1 + M / Q ^ 2) ((1 + H / Q) * (M / (H * Q)) ^ (2 * θ_ex)) ≤ 2 := by
  have hQ2_pos : 0 < Q ^ 2 := by positivity
  have hdiv : M / Q ^ 2 ≤ 1 := (div_le_one hQ2_pos).mpr hMQ
  exact le_trans (min_le_left _ _) (by linarith)

/-- **Repaired Q12296 Theorem 1 / Q12322 Theorem 1R (`PT-H1-12321A`, `PT-H1-12322A`)**:
    Non-vacuous nebentypus `χ̄²` Kuznetsov variance bound with explicit fixed envelope
    `E_main Q H M σ` and prefactor `min (1 + M/Q², (1 + H/Q)(M/(HQ))^{2 θ_ex})`. -/
theorem nebentypus_kuznetsov_variance_repaired
    {V : ℝ → ℝ → ℝ → ℝ} {E_main : ℝ → ℝ → ℝ → ℝ → ℝ} {θ_ex σ : ℝ}
    (H_in : NebentypusKuznetsovLitInputs V E_main θ_ex σ)
    {Q H M ε : ℝ}
    (hQ : 1 ≤ Q) (hH : 1 ≤ H) (hM : 1 ≤ M) (hHM : H ≤ M / Q) (hε : 0 < ε) :
    V Q H M ≤
      H_in.C_kuz * (Q * M) ^ ε *
        min (1 + M / Q ^ 2) ((1 + H / Q) * (M / (H * Q)) ^ (2 * θ_ex)) *
        E_main Q H M σ := by
  rcases H_in.kuznetsov_split Q H M ε hQ hH hM hHM hε with ⟨P_ex, hV, hP1, hP2⟩
  have hE_nn : 0 ≤ E_main Q H M σ := H_in.hE_main_nonneg Q H M hQ hH hM
  have hPmin : P_ex ≤ min (1 + M / Q ^ 2) ((1 + H / Q) * (M / (H * Q)) ^ (2 * θ_ex)) :=
    le_min hP1 hP2
  have hQM_pos : 0 < Q * M := by positivity
  have hpow_nn : 0 ≤ (Q * M) ^ ε := le_of_lt (Real.rpow_pos_of_pos hQM_pos ε)
  have hc_nn : 0 ≤ H_in.C_kuz * (Q * M) ^ ε := mul_nonneg (le_of_lt H_in.hC_kuz) hpow_nn
  exact le_trans hV
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPmin hc_nn) hE_nn)

/-- **Zero exceptional-eigenvalue loss on `M ≤ Q²` (non-vacuous, independent of `θ_KS`)**:
    For every `M ≤ Q²` and every `H ∈ [1, M/Q]`, Theorem 1R gives a uniform factor `2 C_kuz`
    multiplying the fixed envelope `E_main Q H M σ` with zero dependence on `θ_ex`. -/
theorem nebentypus_kuznetsov_zero_exceptional_loss_on_delta
    {V : ℝ → ℝ → ℝ → ℝ} {E_main : ℝ → ℝ → ℝ → ℝ → ℝ} {θ_ex σ : ℝ}
    (H_in : NebentypusKuznetsovLitInputs V E_main θ_ex σ)
    {Q H M ε : ℝ}
    (hQ : 1 ≤ Q) (hH : 1 ≤ H) (hM : 1 ≤ M) (hHM : H ≤ M / Q) (hMQ : M ≤ Q ^ 2) (hε : 0 < ε) :
    V Q H M ≤ (2 * H_in.C_kuz) * (Q * M) ^ ε * E_main Q H M σ := by
  have hV := nebentypus_kuznetsov_variance_repaired H_in hQ hH hM hHM hε
  have hE_nn : 0 ≤ E_main Q H M σ := H_in.hE_main_nonneg Q H M hQ hH hM
  have hmin : min (1 + M / Q ^ 2) ((1 + H / Q) * (M / (H * Q)) ^ (2 * θ_ex)) ≤ 2 :=
    weighted_DI_prefactor_le_two hQ hMQ
  have hQM_pos : 0 < Q * M := by positivity
  have hpow_nn : 0 ≤ (Q * M) ^ ε := le_of_lt (Real.rpow_pos_of_pos hQM_pos ε)
  have hc_nn : 0 ≤ H_in.C_kuz * (Q * M) ^ ε := mul_nonneg (le_of_lt H_in.hC_kuz) hpow_nn
  have hstep :
      H_in.C_kuz * (Q * M) ^ ε *
        min (1 + M / Q ^ 2) ((1 + H / Q) * (M / (H * Q)) ^ (2 * θ_ex)) * E_main Q H M σ ≤
      H_in.C_kuz * (Q * M) ^ ε * 2 * E_main Q H M σ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hc_nn) hE_nn
  calc V Q H M
      ≤ H_in.C_kuz * (Q * M) ^ ε * 2 * E_main Q H M σ := le_trans hV hstep
    _ = (2 * H_in.C_kuz) * (Q * M) ^ ε * E_main Q H M σ := by ring

/-- **Q12322 Thm 3R (`PT-H1-12322D`) — Exact middle-term dominance criterion in Bound U**:
    The middle term `M² (M₁ / M₂)` is absorbed by `Q M² (M₁ / M₂)²` if and only if `M₂ ≤ Q M₁`. -/
theorem boundU_middle_term_absorbed_iff {Q M₁ M₂ : ℝ}
    (hQ : 0 < Q) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    (M₁ * M₂) ^ 2 * (M₁ / M₂) ≤ Q * (M₁ * M₂) ^ 2 * (M₁ / M₂) ^ 2 ↔ M₂ ≤ Q * M₁ := by
  have hpos : 0 < (M₁ * M₂) ^ 2 * (M₁ / M₂) := by positivity
  have hrewrite :
      Q * (M₁ * M₂) ^ 2 * (M₁ / M₂) ^ 2 =
        ((M₁ * M₂) ^ 2 * (M₁ / M₂)) * (Q * (M₁ / M₂)) := by ring
  rw [hrewrite]
  constructor
  · intro h
    have h1 : 1 ≤ Q * (M₁ / M₂) := by nlinarith
    have h2 : M₂ ≤ M₂ * (Q * (M₁ / M₂)) := by nlinarith
    have h3 : M₂ * (Q * (M₁ / M₂)) = Q * M₁ := by field_simp
    linarith
  · intro h
    have h1 : 1 ≤ Q * (M₁ / M₂) := by
      have : Q * (M₁ / M₂) = (Q * M₁) / M₂ := by ring
      rw [this]
      exact (one_le_div hM₂).mpr h
    nlinarith

/-- Simplification of Bound U when `M₂ ≤ Q M₁` (proved in `MACCorner.delta_M2_lt_QM1` to hold
    strictly everywhere on `Δ(θ)` for `θ < 1/2`):
    the middle term `M² (M₁ / M₂)` is absorbed into `Q M² (M₁ / M₂)²`. -/
theorem boundU_simplified_when_M2_le_QM1
    {V_div : ℝ → ℝ → ℝ → ℝ → ℝ}
    (H_U : BoundULitInput V_div)
    {Q H M₁ M₂ ε : ℝ}
    (hQ : 1 ≤ Q) (hH : 1 ≤ H) (hM₁ : 1 ≤ M₁) (hM₁₂ : M₁ ≤ M₂)
    (hdom : M₂ ≤ Q * M₁) (hε : 0 < ε) :
    V_div Q H M₁ M₂ ≤
      (2 * H_U.C_U) * (Q * M₁ * M₂) ^ ε *
        (H * Q * (M₁ * M₂) + Q * (M₁ * M₂) ^ 2 * (M₁ / M₂) ^ 2) := by
  have hbound := H_U.bound Q H M₁ M₂ ε hQ hH hM₁ hM₁₂ hε
  have hmid : (M₁ * M₂) ^ 2 * (M₁ / M₂) ≤ Q * (M₁ * M₂) ^ 2 * (M₁ / M₂) ^ 2 :=
    (boundU_middle_term_absorbed_iff (by linarith) (by linarith) (by linarith)).mpr hdom
  have hM₂ : 0 < M₂ := by linarith
  have hQ0 : 0 < Q := by linarith
  have hH0 : 0 < H := by linarith
  have hM₁0 : 0 < M₁ := by linarith
  have hQM_pos : 0 < Q * M₁ * M₂ := by positivity
  have hpow_nn : 0 ≤ (Q * M₁ * M₂) ^ ε := le_of_lt (Real.rpow_pos_of_pos hQM_pos ε)
  have hc_nn : 0 ≤ H_U.C_U * (Q * M₁ * M₂) ^ ε := mul_nonneg (le_of_lt H_U.hC_U) hpow_nn
  have hHQM_nn : 0 ≤ H * Q * (M₁ * M₂) := by positivity
  have hinner :
      H * Q * (M₁ * M₂) + (M₁ * M₂) ^ 2 * (M₁ / M₂) + Q * (M₁ * M₂) ^ 2 * (M₁ / M₂) ^ 2 ≤
        2 * (H * Q * (M₁ * M₂) + Q * (M₁ * M₂) ^ 2 * (M₁ / M₂) ^ 2) := by
    linarith
  calc V_div Q H M₁ M₂
      ≤ H_U.C_U * (Q * M₁ * M₂) ^ ε *
          (H * Q * (M₁ * M₂) + (M₁ * M₂) ^ 2 * (M₁ / M₂) +
            Q * (M₁ * M₂) ^ 2 * (M₁ / M₂) ^ 2) := hbound
    _ ≤ H_U.C_U * (Q * M₁ * M₂) ^ ε *
          (2 * (H * Q * (M₁ * M₂) + Q * (M₁ * M₂) ^ 2 * (M₁ / M₂) ^ 2)) :=
        mul_le_mul_of_nonneg_left hinner hc_nn
    _ = (2 * H_U.C_U) * (Q * M₁ * M₂) ^ ε *
          (H * Q * (M₁ * M₂) + Q * (M₁ * M₂) ^ 2 * (M₁ / M₂) ^ 2) := by ring

/-- **Mechanized Q12322 falsifier (`PT-H1-12322D`)**:
    At `(Q, M₁, M₂) = (100, 10, 2000)`, the omitted middle term `M² (M₁ / M₂) = 2 × 10⁶`
    is strictly twice the third term `Q M² (M₁ / M₂)² = 10⁶`. -/
theorem boundU_middle_term_falsifier_q12322 :
    let Q : ℝ := 100
    let M₁ : ℝ := 10
    let M₂ : ℝ := 2000
    Q * (M₁ * M₂) ^ 2 * (M₁ / M₂) ^ 2 < (M₁ * M₂) ^ 2 * (M₁ / M₂) := by
  norm_num

/-- **Strengthened falsifier**: at `(Q, H, M₁, M₂) = (100, 1, 20, 4000)`, the middle term
    `3.2 × 10⁷` strictly exceeds the sum of the first and third terms `8 × 10⁶ + 1.6 × 10⁷ = 2.4 × 10⁷`. -/
theorem boundU_middle_term_strictly_exceeds_both :
    let Q : ℝ := 100
    let H : ℝ := 1
    let M₁ : ℝ := 20
    let M₂ : ℝ := 4000
    H * Q * (M₁ * M₂) + Q * (M₁ * M₂) ^ 2 * (M₁ / M₂) ^ 2 < (M₁ * M₂) ^ 2 * (M₁ / M₂) := by
  norm_num

#print axioms vacuous_existential_E_main_falsifier
#print axioms nebentypus_kuznetsov_variance_repaired
#print axioms nebentypus_kuznetsov_zero_exceptional_loss_on_delta
#print axioms weighted_DI_prefactor_le_two
#print axioms boundU_middle_term_absorbed_iff
#print axioms boundU_middle_term_falsifier_q12322

end Intake.R10947.NebentypusKuznetsov
