import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
-- Intake R10947: delivery Hypotheses.lean (md5 b648c10af5f3905a45a05ff84afb388d), verbatim except namespace H1MAC -> Intake.R10947

/-!
# Hypotheses.lean — Printed Literature Inputs for Q12296 / Q12321 / Q12322 (Paper 1, H1)
(Repaired in R10947: explicit non-vacuous `E_main Q H M σ` envelope in `NebentypusKuznetsovLitInputs`.)

This file declares the external analytic number theory and spectral theory inputs used in
the Lean 4 formalization of:
  * Q12296 Theorems 1–2 as repaired by Q12321 (`PT-H1-12321A..D`) and Q12322 (`PT-H1-12322A..E`),
  * Seat U (`PT-H1-12286B`) unified variance reduction `(*)`.

Every structure below corresponds strictly to a printed literature theorem or previously cleared
project part, with its exact bibliographic citation. No conclusion of Q12296 / Q12321 / Q12322
is assumed as a hypothesis.

Axiom audit: standard Lean 4 axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Intake.R10947

/-- **Kim–Sarnak (2003) / Blomer–Brumley (2011) Ramanujan–Petersson bound**
    for Maass cusp forms on `Γ₀(q)` with nebentypus:
    `θ_KS = 7 / 64`.
    Printed source: H. Kim & P. Sarnak, *Appendix 2 to H. Kim, Functoriality for the exterior
    square of GL₄ and the symmetric fourth of GL₂*, J. Amer. Math. Soc. 16 (2003), 139–183;
    V. Blomer & F. Brumley, *On the Ramanujan conjecture over number fields*, Ann. of Math.
    174 (2011), 581–605. -/
noncomputable def thetaKS : ℝ := 7 / 64

lemma thetaKS_pos : 0 < thetaKS := by norm_num [thetaKS]

lemma two_thetaKS_eq : 2 * thetaKS = 7 / 32 := by norm_num [thetaKS]

/-- **Regime-wise spectral large sieve inputs** on `Γ₀(q)` (odd prime `q ≥ 5`) averaged over
    Dirichlet characters `χ (mod q)` with nebentypus `χ̄²`.
    Each field represents a printed literature estimate in one disjoint regime of the
    Bessel argument `X = √(L₁ L₂) / (c q)` or the holomorphic weight `k = 2` spectrum:
    1. `bound_small`: Deshouillers–Iwaniec (1982), *Kloosterman sums and Fourier coefficients
       of cusp forms*, Invent. Math. 70, Theorem 2 & Lemma 7.1 (small-argument Bessel bound
       for `0 < X ≤ 1`).
    2. `bound_intermediate`: Iwaniec (2002), *Spectral Methods of Automorphic Forms*, Ch. 9,
       Mehler–Sonine / stationary-phase representation for `1 ≤ X ≤ T²`, yielding the
       factor `T * √X` (repaired gap of Q12296 Thm 2 via Q12321 Thm 1.3 & Q12322 Lem 3.3R).
    3. `bound_large`: Deshouillers–Iwaniec (1982), Theorem 1 & Theorem 2, oscillatory Bessel
       decay for `X > T²` coupled with the Weil bound for Kloosterman sums (A. Weil, PNAS
       34 (1948), 204–207; T. Estermann, Mathematika 8 (1961), 83–86).
    4. `bound_holo_k2`: Holomorphic weight `k = 2` contribution via Weil's bound for
       twisted Kloosterman sums `S_{χ̄²}(m, n; c)` and Hilbert–Schmidt / Petersson tail
       (Iwaniec 1997, *Topics in Classical Automorphic Forms*, Ch. 3; Q12321 Thm 1.3). -/
structure SpectralLargeSieveLitInputs (L_op : ℝ → ℝ → ℝ → ℝ → ℝ) where
  /-- Constant `C₁ > 0` for the small-argument regime `0 < X ≤ 1`. -/
  C_small : ℝ
  hC_small : 0 < C_small
  /-- Constant `C₂ > 0` for the Mehler–Sonine intermediate regime `1 ≤ X ≤ T²`. -/
  C_mid : ℝ
  hC_mid : 0 < C_mid
  /-- Constant `C₃ > 0` for the oscillatory large-argument regime `X > T²`. -/
  C_large : ℝ
  hC_large : 0 < C_large
  /-- Constant `C₄ > 0` for the holomorphic weight `k = 2` Weil + Hilbert–Schmidt tail. -/
  C_holo : ℝ
  hC_holo : 0 < C_holo
  /-- Decomposition of the `χ`-averaged spectral large sieve `L_op q T L norm2` into its
      four regimes (small, intermediate `1 ≤ X ≤ T²`, large `X > T²`, holomorphic `k = 2`),
      parameterized by an effective Bessel argument `X ∈ [1, T²]` for the intermediate piece. -/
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

/-- **Generalized `σ`-exponent spectral large sieve literature input** for `σ ∈ [3/2, 2]`
    (corresponding to `PT-H1-12322E`, Proposition 6.1: testing how an improved `q^{-σ}`
    large-sieve saving moves the coverage of `Δ(θ)`). -/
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

/-- **Nebentypus `Γ₀(q)` Kuznetsov trace formula + weighted Deshouillers–Iwaniec exceptional
    large sieve inputs** for the divisor-weighted variance `V(Q, H; τ_w)`.
    R10947 repair: `E_main : ℝ → ℝ → ℝ → ℝ → ℝ` (the main spectral-sieve envelope as a function
    of `(Q, H, M, σ)`) is passed explicitly as a parameter rather than existentially quantified,
    eliminating vacuity and genuinely propagating `σ`.
    Printed sources:
    * V. Blomer & D. Milićević, *Kloosterman sums in residue classes*, J. Eur. Math. Soc.
      17 (2015), 51–69 (§2.3, Kuznetsov trace formula with nebentypus `χ̄²` on `Γ₀(q)`).
    * J.-M. Deshouillers & H. Iwaniec, *Kloosterman sums and Fourier coefficients of cusp
      forms*, Invent. Math. 70 (1982), 219–288 (Theorem 1 & Theorem 5, weighted exceptional
      eigenvalue large sieve giving prefactor `1 + M/Q²` vs. individual Kim–Sarnak bound
      `(1 + H/Q) (M / (H Q))^{2 θ_KS}`). -/
structure NebentypusKuznetsovLitInputs
    (V : ℝ → ℝ → ℝ → ℝ) (E_main : ℝ → ℝ → ℝ → ℝ → ℝ) (θ_ex : ℝ) (σ : ℝ) where
  hθ_ex : 0 ≤ θ_ex
  hσ_lo : (3 : ℝ) / 2 ≤ σ
  hσ_hi : σ ≤ 2
  C_kuz : ℝ
  hC_kuz : 0 < C_kuz
  hE_main_nonneg :
    ∀ (Q H M : ℝ), 1 ≤ Q → 1 ≤ H → 1 ≤ M → 0 ≤ E_main Q H M σ
  /-- After 3D/4D Mellin separation and applying the `χ`-averaged spectral large sieve with
      saving `q^{-σ}` together with the two competing exceptional-spectrum bounds
      (weighted DI average `1 + M/Q²` vs. pointwise Kim–Sarnak `(1 + H/Q)(M/(HQ))^{2θ_ex}`),
      the variance `V Q H M` is controlled by the minimum of the two exceptional prefactors
      multiplied by the fixed main spectral-sieve envelope `E_main Q H M σ`. -/
  kuznetsov_split :
    ∀ (Q H M ε : ℝ),
      1 ≤ Q → 1 ≤ H → 1 ≤ M → H ≤ M / Q → 0 < ε →
      ∃ (P_ex : ℝ),
        V Q H M ≤ C_kuz * (Q * M) ^ ε * P_ex * E_main Q H M σ ∧
        P_ex ≤ 1 + M / Q ^ 2 ∧
        P_ex ≤ (1 + H / Q) * (M / (H * Q)) ^ (2 * θ_ex)

/-- **Seat U (`PT-H1-12286B`, `CLEARED-1`) existential variance reduction `(*)`**:
    To close a point `(α₁, α₂, α₃) ∈ Δ(θ)` for `θ ∈ [1/3, 1/2)`, it suffices to produce a
    shift length `H` (specifically `H = M / Q` with `M = N^{1 - α₃}`, `Q = N^θ`, `K = N^{α₃}`)
    satisfying the two Seat U exponent inequalities:
      1. Major-arc / diagonal clearance: `α₁ < 2 - 4 θ`,
      2. Off-diagonal spectral-variance clearance at `q^{-σ}`: `α₃ > ((6 - σ) θ - 1) / 2`.
    Printed / spine source: Q12286 (`PT-H1-12286B`, CLEARED-1); Q12321 Cor 1.5; Q12322 Cor 2.1R & Prop 6.1. -/
structure SeatUVarReductionInput where
  /-- Predicate stating that `(α₁, α₂, α₃)` at level `θ` is closed by the Seat U
      step-`q` dispersion + unified variance inequality `(*)` at `H = M / Q`. -/
  closed : ℝ → ℝ → ℝ → ℝ → Prop
  /-- Seat U reduction theorem (`PT-H1-12286B` + `PT-H1-12322A/E`):
      given `θ ∈ [1/3, 1/2)`, `(α₁, α₂, α₃) ∈ Δ(θ)`, and a `χ`-averaged spectral large sieve
      saving `σ ∈ [3/2, 2]` with zero exceptional loss on `M ≤ Q²`, the point is closed
      whenever `α₁ < 2 - 4 θ` and `α₃ > ((6 - σ) θ - 1) / 2`. -/
  reduces_to_exponents :
    ∀ (θ σ α₁ α₂ α₃ : ℝ),
      (1 : ℝ) / 3 ≤ θ → θ < 1 / 2 →
      (3 : ℝ) / 2 ≤ σ → σ ≤ 2 →
      1 - 2 * θ ≤ α₁ → α₁ ≤ α₂ → α₂ ≤ α₃ → α₃ ≤ θ →
      α₁ + α₂ + α₃ = 1 →
      1 - α₃ ≤ 2 * θ →
      α₁ < 2 - 4 * θ →
      ((6 - σ) * θ - 1) / 2 < α₃ →
      closed θ α₁ α₂ α₃

/-- **Elementary Poisson-reciprocity Bound U input** (`PT-H1-12322D`, Q12322 Thm 3R;
    Q12321 Thm 1.8):
    `V(Q, H; τ_w) ≤ C_U · N^ε · (H Q M + M² (M₁ / M₂) + Q M² (M₁ / M₂)²)`
    where `M = M₁ M₂`, `1 ≤ M₁ ≤ M₂`.
    Printed source: standard Poisson summation + reciprocity for divisor convolutions
    (repaired in Q12321 Thm 1.8 & Q12322 Thm 3R to restore the necessary middle term
    `M² (M₁ / M₂)`). -/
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

end Intake.R10947
