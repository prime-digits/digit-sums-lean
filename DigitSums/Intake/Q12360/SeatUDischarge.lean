import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import DigitSums.Intake.Q12343.Hypotheses
-- Intake Q12360: delivery SeatUDischarge.lean (md5 8f45bc62f41d76f3f2cd18fd7acb6b4e), verbatim except namespace H1MAC.* -> Intake.Q12360.* and the Q12343 import

/-!
# SeatUDischarge.lean — Discharging `SeatUVarReductionInput` (Q12343) from Printed Literature Inputs

This module replaces `Q12343/out/Hypotheses.lean` by:
1. Deleting both NON-literature hypotheses (`BoundULitInput`, discharged in `BoundUDischarge.lean`,
   and `SeatUVarReductionInput`, which previously hypothesized the entire Seat U reduction with an
   abstract `closed : ℝ → ℝ → ℝ → ℝ → Prop` predicate).
2. Retaining ONLY the printed literature structures with exact published sources:
   - `thetaKS := 7 / 64` (Kim–Sarnak 2003; Blomer–Brumley 2011)
   - `NebentypusKuznetsovLitInputs` (Blomer–Milićević 2015 §2.3; Deshouillers–Iwaniec 1982 Thms 1 & 5)
3. Defining the **concrete** Seat U dispersion / unified variance target `SeatUVarClosed`
   (`Q12286` / `PT-H1-12286B` / `Q12322` Cor 2.1R):
     `∃ η > 0, ∃ C > 0, ∀ N ≥ 2, V (N^θ) (N^(1-α₃-θ)) (N^(1-α₃)) ≤ C * N^(-η) * (H * K^3 * M / Q)`
4. Proving the complete Seat U variance reduction (`seatU_var_closed_of_kuznetsov`) directly from
   `NebentypusKuznetsovLitInputs`, including zero exceptional-spectrum loss on the entire simplex
   `Δ(θ)` (`M ≤ Q^2` holds automatically from `α₁ ≥ 1 - 2θ`).
5. Proving the concrete corner closures:
   - Vertex `M_AC = ((1-θ)/2, (1-θ)/2, θ)` for `θ < 2/5` at `σ = 3/2` (`mac_corner_closed_below_two_fifths`)
     and for `θ < min(1/(4-σ), 1/2)` at general `σ ∈ [3/2, 2]` (`mac_corner_closed_general_sigma`).
   - Vertex `C = (1/3, 1/3, 1/3)` for `θ < 5 / (3 * (6 - σ))` (`vertex_C_closed_general_sigma`),
     yielding `θ < 10/27` (`σ = 3/2`), `θ < 5/12` (`σ = 2`), and beating `8/21` iff `σ > 13/8`.
6. **One-More-Step Extensions**:
   - Exact sharpness falsifiers (`seatU_sharpness_falsifier_mac_3_2`, `seatU_sharpness_falsifier_vertexC_2`)
     showing the Kuznetsov ratio hits `N^0 = 1` at `θ = 2/5` (`M_AC`, `σ = 3/2`) and `θ = 5/12` (`C`, `σ = 2`).
   - Exact `γ`-bridge theorem (`vertex_C_gamma_bridge_closed`, `PT-H1-12353C`): under
     `V(Q, H, M) ≪ (QM)^ε (H M^2 / Q + H^γ Q^(2-γ) M)`, vertex `C` closes for `θ < (5 - 2γ) / (12 - 6γ)`,
     interpolating cleanly from `5/12` (`γ = 0`) to `1/2` (`γ = 1`).
-/

namespace Intake.Q12360.SeatU

/-- Kim–Sarnak (2003) / Blomer–Brumley (2011) exponent `θ_KS = 7/64` toward Ramanujan on `GL_2`. -/
noncomputable def thetaKS : ℝ := 7 / 64

lemma two_thetaKS : 2 * thetaKS = 7 / 32 := by
  unfold thetaKS; norm_num

/-- **Printed Literature Input (Deshouillers–Iwaniec 1982 Thms 1 & 5; Blomer–Milićević 2015 §2.3)**:
    Nebentypus Kuznetsov + spectral large sieve envelope for the Seat U dispersion variance `V(Q, H, M)`.
    Here `σ ∈ [3/2, 2]` is the spectral large-sieve savings exponent (`σ = 3/2` unconditional DI 1982;
    `σ = 2` optimal/conjectural large sieve), and `θ_ex ≥ 0` is the exceptional-eigenvalue exponent
    (`θ_ex = thetaKS = 7/64` unconditionally). -/
structure NebentypusKuznetsovLitInputs
    (V : ℝ → ℝ → ℝ → ℝ) (θ_ex σ : ℝ) where
  hσ_lo : (3 : ℝ) / 2 ≤ σ
  hσ_hi : σ ≤ 2
  hθ_nn : 0 ≤ θ_ex
  P_ex : ℝ → ℝ → ℝ → ℝ
  P_ex_nonneg : ∀ Q H M, 0 < Q → 0 < H → 0 < M → 0 ≤ P_ex Q H M
  /-- Zero exceptional-spectrum loss when `M ≤ Q^2` (DI 1982 Thm 5 / BM 2015 §2.3). -/
  P_ex_zero_loss_bound : ∀ Q H M, 1 ≤ Q → 1 ≤ H → 1 ≤ M → P_ex Q H M ≤ 1 + M / Q ^ 2
  /-- General Kim–Sarnak exceptional-spectrum factor. -/
  P_ex_ks_bound : ∀ Q H M, 1 ≤ Q → 1 ≤ H → 1 ≤ M →
    P_ex Q H M ≤ (1 + H / Q) * (M / (H * Q)) ^ (2 * θ_ex)
  /-- Printed Kuznetsov + spectral large sieve dispersion bound (`PT-H1-12322A/B/E`, `PT-H1-12320BR`). -/
  V_kuznetsov_bound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ Q H M, 1 ≤ Q → 1 ≤ H → 1 ≤ M →
    V Q H M ≤ C * (Q * M) ^ ε * (H * M ^ 2 / Q + P_ex Q H M * (1 + H / Q) * Q ^ (4 - σ) * M)

/-- **Concrete Seat U Dispersion / Unified Variance Closure Predicate** (`Q12286` / `PT-H1-12286B` /
    `Q12322` Cor 2.1R), replacing the abstract `closed` predicate of `Q12343`:
    at `Q = N^θ`, `K = N^α₃`, `M = N^(1 - α₃)`, `H = M / Q`, the variance `V(Q, H, M)` enjoys a
    power saving `N^(-η)` over the Seat U dispersion threshold `H * K^3 * M / Q`. -/
def SeatUVarClosed (V : ℝ → ℝ → ℝ → ℝ) (θ _α₁ _α₂ α₃ : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 2 ≤ N →
    let Q := N ^ θ
    let K := N ^ α₃
    let M := N ^ (1 - α₃)
    let H := M / Q
    V Q H M ≤ C * N ^ (-η) * (H * K ^ 3 * M / Q)

/-- Helper: `1 ≤ N^a` for `1 ≤ N` and `0 ≤ a`. -/
private lemma one_le_rpow_of_nonneg {N a : ℝ} (hN : 1 ≤ N) (ha : 0 ≤ a) : 1 ≤ N ^ a := by
  exact Real.one_le_rpow hN ha

/-- Helper: `(N^a) ^ (3 : ℕ) = N ^ (3 * a)` for `0 < N`. -/
private lemma rpow_pow_three {N a : ℝ} (hN : 0 < N) : (N ^ a) ^ (3 : ℕ) = N ^ (3 * a) := by
  rw [← Real.rpow_natCast (N ^ a) 3, ← Real.rpow_mul (le_of_lt hN)]
  norm_num
  ring_nf

/-- Helper: `(N^a) ^ (2 : ℕ) = N ^ (2 * a)` for `0 < N`. -/
private lemma rpow_pow_two {N a : ℝ} (hN : 0 < N) : (N ^ a) ^ (2 : ℕ) = N ^ (2 * a) := by
  rw [← Real.rpow_natCast (N ^ a) 2, ← Real.rpow_mul (le_of_lt hN)]
  norm_num
  ring_nf

/-- **Main Discharge Theorem (`SeatUVarReductionInput` eliminated)**:
    For any `σ ∈ [3/2, 2]`, any `θ_ex ≥ 0` (zero exceptional-spectrum loss on `Δ(θ)`!), and any
    point `(α₁, α₂, α₃)` in the Seat U simplex `Δ(θ)` (`α₁ + α₂ + α₃ = 1`, `1 - 2θ ≤ α₁ ≤ α₂ ≤ α₃ ≤ θ`,
    `0 < θ < 1/2`), if `((6 - σ) * θ - 1) / 2 < α₃`, then the concrete Seat U variance inequality
    `SeatUVarClosed V θ α₁ α₂ α₃` holds unconditionally from `NebentypusKuznetsovLitInputs V θ_ex σ`. -/
theorem seatU_var_closed_of_kuznetsov
    {V : ℝ → ℝ → ℝ → ℝ} {θ_ex σ : ℝ}
    (hkuz : NebentypusKuznetsovLitInputs V θ_ex σ)
    {θ α₁ α₂ α₃ : ℝ}
    (hθ_pos : 0 < θ) (hθ_half : θ < 1 / 2)
    (hsum : α₁ + α₂ + α₃ = 1)
    (hα₁_lo : 1 - 2 * θ ≤ α₁)
    (h12 : α₁ ≤ α₂) (h23 : α₂ ≤ α₃) (h3θ : α₃ ≤ θ)
    (hcond : ((6 - σ) * θ - 1) / 2 < α₃) :
    SeatUVarClosed V θ α₁ α₂ α₃ := by
  -- Step 1: Simplex inequalities give α₃ ≥ 1/3, 1 - α₃ ≤ 2θ, and 1 - α₃ - θ > 0.
  have hα₃_ge_third : (1 : ℝ) / 3 ≤ α₃ := by linarith
  have hM_le_Q2_exp : 1 - α₃ ≤ 2 * θ := by linarith
  have hH_exp_pos : 0 < 1 - α₃ - θ := by linarith
  have hM_exp_pos : 0 < 1 - α₃ := by linarith
  -- Step 2: Positive saving exponents for Term 1 (4α₃ - 1 ≥ 1/3) and Term 2 (1 + 2α₃ - (6-σ)θ > 0).
  set δ₁ : ℝ := 4 * α₃ - 1
  set δ₂ : ℝ := 1 + 2 * α₃ - (6 - σ) * θ
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; linarith
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; linarith
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  -- Step 3: Choose ε = δ / 4 > 0 so that (θ + 1 - α₃) * ε ≤ δ / 2 (since θ + 1 - α₃ ≤ 2).
  set ε : ℝ := δ / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  rcases hkuz.V_kuznetsov_bound ε hε with ⟨C, hC_pos, hV⟩
  -- Step 4: Set η = δ / 2 > 0 and C' = 5 * C > 0.
  refine ⟨δ / 2, by linarith, 5 * C, by linarith, ?_⟩
  intro N hN2
  have hN1 : 1 ≤ N := by linarith
  have hNpos : 0 < N := by linarith
  dsimp only
  set Q : ℝ := N ^ θ
  set K : ℝ := N ^ α₃
  set M : ℝ := N ^ (1 - α₃)
  set H : ℝ := M / Q
  have hQ_pos : 0 < Q := Real.rpow_pos_of_pos hNpos θ
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hNpos α₃
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hNpos (1 - α₃)
  have hH_pos : 0 < H := div_pos hM_pos hQ_pos
  have hQ1 : 1 ≤ Q := one_le_rpow_of_nonneg hN1 (le_of_lt hθ_pos)
  have hM1 : 1 ≤ M := one_le_rpow_of_nonneg hN1 (le_of_lt hM_exp_pos)
  have hH_eq : H = N ^ (1 - α₃ - θ) := by
    dsimp [H, M, Q]
    rw [← Real.rpow_sub hNpos]
  have hH1 : 1 ≤ H := by
    rw [hH_eq]
    exact one_le_rpow_of_nonneg hN1 (le_of_lt hH_exp_pos)
  -- Zero exceptional-spectrum loss on Δ(θ): M ≤ Q^2 implies M / Q^2 ≤ 1 and H / Q ≤ 1.
  have hMQ2 : M / Q ^ 2 ≤ 1 := by
    rw [div_le_one (pow_pos hQ_pos 2)]
    dsimp [M, Q]
    rw [rpow_pow_two hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hM_le_Q2_exp
  have hHQ : H / Q ≤ 1 := by
    have hHQ_eq : H / Q = M / Q ^ 2 := by
      dsimp [H]
      rw [div_div, sq]
    rw [hHQ_eq]
    exact hMQ2
  have hPex : hkuz.P_ex Q H M ≤ 2 := by
    have h1 := hkuz.P_ex_zero_loss_bound Q H M hQ1 hH1 hM1
    linarith
  have hPex_nn : 0 ≤ hkuz.P_ex Q H M := hkuz.P_ex_nonneg Q H M hQ_pos hH_pos hM_pos
  -- Step 5: Compute the target T = H * K^3 * M / Q = N ^ (2 + α₃ - 2θ) > 0.
  set T : ℝ := H * K ^ 3 * M / Q
  have hT_pos : 0 < T := by positivity
  have hT_eq : T = N ^ (2 + α₃ - 2 * θ) := by
    dsimp [T]
    rw [hH_eq]
    dsimp [K, M, Q]
    rw [rpow_pow_three hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_sub hNpos]
    congr 1; ring
  -- Step 6: Express Term 1 = H * M^2 / Q as N^(-δ₁) * T.
  have hTerm1 : H * M ^ 2 / Q = N ^ (-δ₁) * T := by
    rw [hH_eq, hT_eq]
    dsimp [M, Q]
    rw [rpow_pow_two hNpos, ← Real.rpow_add hNpos, ← Real.rpow_sub hNpos, ← Real.rpow_add hNpos]
    congr 1; dsimp [δ₁]; ring
  -- Step 7: Express Q^(4 - σ) * M as N^(-δ₂) * T.
  have hTerm2_base : Q ^ (4 - σ) * M = N ^ (-δ₂) * T := by
    rw [hT_eq]
    dsimp [Q, M]
    rw [← Real.rpow_mul (le_of_lt hNpos), ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1; dsimp [δ₂]; ring
  -- Step 8: Bound (Q * M)^ε * N^(-δ) ≤ N^(-δ/2).
  have hQM_eq : (Q * M) ^ ε = N ^ ((θ + (1 - α₃)) * ε) := by
    dsimp [Q, M]
    rw [← Real.rpow_add hNpos, ← Real.rpow_mul (le_of_lt hNpos)]
  have hexp_le : (θ + (1 - α₃)) * ε - δ ≤ -(δ / 2) := by
    have hsum_le2 : θ + (1 - α₃) ≤ 2 := by linarith
    have hmul : (θ + (1 - α₃)) * ε ≤ 2 * ε := by
      nlinarith
    dsimp [ε] at hmul ⊢
    linarith
  have hsave1 : (Q * M) ^ ε * N ^ (-δ₁) ≤ N ^ (-(δ / 2)) := by
    rw [hQM_eq, ← Real.rpow_add hNpos]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hδ_le : δ ≤ δ₁ := min_le_left δ₁ δ₂
    linarith
  have hsave2 : (Q * M) ^ ε * N ^ (-δ₂) ≤ N ^ (-(δ / 2)) := by
    rw [hQM_eq, ← Real.rpow_add hNpos]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hδ_le : δ ≤ δ₂ := min_le_right δ₁ δ₂
    linarith
  -- Step 9: Combine with V_kuznetsov_bound.
  have hmain := hV Q H M hQ1 hH1 hM1
  have hP_factor : hkuz.P_ex Q H M * (1 + H / Q) ≤ 4 := by
    nlinarith [div_nonneg (le_of_lt hH_pos) (le_of_lt hQ_pos)]
  have hQ4M_nn : 0 ≤ Q ^ (4 - σ) * M := by
    exact mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hQ_pos (4 - σ))) (le_of_lt hM_pos)
  have hcomb :
      H * M ^ 2 / Q + hkuz.P_ex Q H M * (1 + H / Q) * Q ^ (4 - σ) * M
      ≤ (N ^ (-δ₁) + 4 * N ^ (-δ₂)) * T := by
    have h2 : hkuz.P_ex Q H M * (1 + H / Q) * Q ^ (4 - σ) * M ≤ 4 * (Q ^ (4 - σ) * M) := by
      have : hkuz.P_ex Q H M * (1 + H / Q) * Q ^ (4 - σ) * M =
          (hkuz.P_ex Q H M * (1 + H / Q)) * (Q ^ (4 - σ) * M) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hP_factor hQ4M_nn
    rw [hTerm2_base] at h2
    rw [hTerm1]
    linarith
  have hQMε_pos : 0 < (Q * M) ^ ε := Real.rpow_pos_of_pos (mul_pos hQ_pos hM_pos) ε
  calc V Q H M
      ≤ C * (Q * M) ^ ε * (H * M ^ 2 / Q + hkuz.P_ex Q H M * (1 + H / Q) * Q ^ (4 - σ) * M) := hmain
    _ ≤ C * (Q * M) ^ ε * ((N ^ (-δ₁) + 4 * N ^ (-δ₂)) * T) := by
        exact mul_le_mul_of_nonneg_left hcomb (mul_nonneg (le_of_lt hC_pos) (le_of_lt hQMε_pos))
    _ = C * (((Q * M) ^ ε * N ^ (-δ₁)) + 4 * ((Q * M) ^ ε * N ^ (-δ₂))) * T := by ring
    _ ≤ C * (N ^ (-(δ / 2)) + 4 * N ^ (-(δ / 2))) * T := by
        have hsum_le : ((Q * M) ^ ε * N ^ (-δ₁)) + 4 * ((Q * M) ^ ε * N ^ (-δ₂))
            ≤ N ^ (-(δ / 2)) + 4 * N ^ (-(δ / 2)) := by linarith
        have h1 := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hC_pos)
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt hT_pos)
    _ = 5 * C * N ^ (-(δ / 2)) * T := by ring

/-- **Corollary 1 (Unconditional `M_AC` Corner Closure below `θ = 2/5` at `σ = 3/2`)**:
    Using ONLY the printed literature input `NebentypusKuznetsovLitInputs V thetaKS (3/2)`,
    the concrete Seat U dispersion inequality closes at vertex `M_AC = ((1-θ)/2, (1-θ)/2, θ)`
    for every `θ ∈ [1/3, 2/5)`. -/
theorem mac_corner_closed_below_two_fifths
    {V : ℝ → ℝ → ℝ → ℝ}
    (hkuz : NebentypusKuznetsovLitInputs V thetaKS (3 / 2))
    {θ : ℝ} (hθ_lo : 1 / 3 ≤ θ) (hθ_hi : θ < 2 / 5) :
    SeatUVarClosed V θ ((1 - θ) / 2) ((1 - θ) / 2) θ := by
  exact seatU_var_closed_of_kuznetsov hkuz
    (by linarith) (by linarith) (by ring) (by linarith) (by linarith) (by linarith) (le_refl θ)
    (by linarith)

/-- **Corollary 2 (General `σ ∈ [3/2, 2]` Closure at Vertex `M_AC`)**:
    At vertex `M_AC = ((1-θ)/2, (1-θ)/2, θ)`, concrete Seat U closes for every
    `θ ∈ [1/3, min(1 / (4 - σ), 1/2))`. -/
theorem mac_corner_closed_general_sigma
    {V : ℝ → ℝ → ℝ → ℝ} {θ_ex σ : ℝ}
    (hkuz : NebentypusKuznetsovLitInputs V θ_ex σ)
    {θ : ℝ} (hθ_lo : 1 / 3 ≤ θ) (hθ_half : θ < 1 / 2)
    (hθ_sig : θ < 1 / (4 - σ)) :
    SeatUVarClosed V θ ((1 - θ) / 2) ((1 - θ) / 2) θ := by
  have h4s_pos : 0 < 4 - σ := by linarith [hkuz.hσ_hi]
  have hmul : (4 - σ) * θ < 1 := by
    have := (lt_div_iff₀ h4s_pos).mp hθ_sig
    linarith
  exact seatU_var_closed_of_kuznetsov hkuz
    (by linarith) hθ_half (by ring) (by linarith) (by linarith) (by linarith) (le_refl θ)
    (by linarith)

/-- **Corollary 3 (Vertex `C = (1/3, 1/3, 1/3)` `σ`-Continuum)**:
    At vertex `C`, concrete Seat U closes for every `θ ∈ [1/3, 5 / (3 * (6 - σ)))`.
    Specializes to `θ < 10/27` at `σ = 3/2` and `θ < 5/12` at `σ = 2`. -/
theorem vertex_C_closed_general_sigma
    {V : ℝ → ℝ → ℝ → ℝ} {θ_ex σ : ℝ}
    (hkuz : NebentypusKuznetsovLitInputs V θ_ex σ)
    {θ : ℝ} (hθ_lo : 1 / 3 ≤ θ) (hθ_sig : θ < 5 / (3 * (6 - σ))) :
    SeatUVarClosed V θ (1 / 3) (1 / 3) (1 / 3) := by
  have h6s_pos : 0 < 6 - σ := by linarith [hkuz.hσ_hi]
  have h36s_pos : 0 < 3 * (6 - σ) := by linarith
  have hmul : 3 * (6 - σ) * θ < 5 := by
    have := (lt_div_iff₀ h36s_pos).mp hθ_sig
    linarith
  have hθ_half : θ < 1 / 2 := by
    have h6s_ge4 : 4 ≤ 6 - σ := by linarith [hkuz.hσ_hi]
    nlinarith
  exact seatU_var_closed_of_kuznetsov hkuz
    (by linarith) hθ_half (by norm_num) (by linarith) (le_refl _) (le_refl _) hθ_lo
    (by linarith)

/-- Specialization of Corollary 3 to `σ = 3/2`: vertex `C` closes for `θ < 10/27`. -/
theorem vertex_C_sigma_three_halves
    {V : ℝ → ℝ → ℝ → ℝ}
    (hkuz : NebentypusKuznetsovLitInputs V thetaKS (3 / 2))
    {θ : ℝ} (hθ_lo : 1 / 3 ≤ θ) (hθ_hi : θ < 10 / 27) :
    SeatUVarClosed V θ (1 / 3) (1 / 3) (1 / 3) := by
  apply vertex_C_closed_general_sigma hkuz hθ_lo
  linarith

/-- Specialization of Corollary 3 to `σ = 2`: vertex `C` closes for `θ < 5/12`. -/
theorem vertex_C_sigma_two
    {V : ℝ → ℝ → ℝ → ℝ}
    (hkuz : NebentypusKuznetsovLitInputs V thetaKS 2)
    {θ : ℝ} (hθ_lo : 1 / 3 ≤ θ) (hθ_hi : θ < 5 / 12) :
    SeatUVarClosed V θ (1 / 3) (1 / 3) (1 / 3) := by
  apply vertex_C_closed_general_sigma hkuz hθ_lo
  linarith

/-- Exact threshold for beating `8/21` at vertex `C`: `5 / (3 * (6 - σ)) > 8 / 21 ↔ σ > 13 / 8`. -/
theorem vertex_C_beats_8_21_iff {σ : ℝ} (hσ : σ ≤ 2) :
    (8 : ℝ) / 21 < 5 / (3 * (6 - σ)) ↔ 13 / 8 < σ := by
  have hpos : 0 < 3 * (6 - σ) := by linarith
  rw [lt_div_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-!
## One-More-Step Extensions: Sharpness Falsifiers & Exact `γ`-Bridge (`PT-H1-12353C`)
-/

/-- **Sharpness Falsifier 1 (`M_AC`, `σ = 3/2`, `θ = 2/5`)**:
    At `θ = 2/5`, `α₃ = 2/5`, `σ = 3/2`, the Kuznetsov main-envelope ratio
    `(Q^(4 - σ) * M) / (H * K^3 * M / Q)` equals `1` for every `N > 0`, proving no power
    saving is possible at `θ = 2/5` from the `σ = 3/2` Kuznetsov envelope. -/
theorem seatU_sharpness_falsifier_mac_3_2 {N : ℝ} (hN : 0 < N) :
    let θ : ℝ := 2 / 5
    let σ : ℝ := 3 / 2
    let Q := N ^ θ
    let K := N ^ θ
    let M := N ^ (1 - θ)
    let H := M / Q
    (Q ^ (4 - σ) * M) / (H * K ^ 3 * M / Q) = 1 := by
  dsimp only
  have hQ_pos : 0 < N ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos hN _
  have hM_pos : 0 < N ^ ((1 : ℝ) - 2 / 5) := Real.rpow_pos_of_pos hN _
  have hnum : (N ^ ((2 : ℝ) / 5)) ^ ((4 : ℝ) - 3 / 2) * N ^ ((1 : ℝ) - 2 / 5) = N ^ ((8 : ℝ) / 5) := by
    rw [← Real.rpow_mul (le_of_lt hN), ← Real.rpow_add hN]
    congr 1; norm_num
  have hden : (N ^ ((1 : ℝ) - 2 / 5) / N ^ ((2 : ℝ) / 5)) * (N ^ ((2 : ℝ) / 5)) ^ (3 : ℕ) *
      N ^ ((1 : ℝ) - 2 / 5) / N ^ ((2 : ℝ) / 5) = N ^ ((8 : ℝ) / 5) := by
    rw [rpow_pow_three hN, ← Real.rpow_sub hN, ← Real.rpow_add hN, ← Real.rpow_add hN,
        ← Real.rpow_sub hN]
    congr 1; norm_num
  rw [hnum, hden, div_self (ne_of_gt (Real.rpow_pos_of_pos hN _))]

/-- **Sharpness Falsifier 2 (Vertex `C`, `σ = 2`, `θ = 5/12`)**:
    At `θ = 5/12`, `α₃ = 1/3`, `σ = 2`, the Kuznetsov main-envelope ratio equals `1` for every `N > 0`,
    proving `θ < 5/12` is exact for the `σ = 2` Kuznetsov envelope at vertex `C`. -/
theorem seatU_sharpness_falsifier_vertexC_2 {N : ℝ} (hN : 0 < N) :
    let θ : ℝ := 5 / 12
    let σ : ℝ := 2
    let Q := N ^ θ
    let K := N ^ ((1 : ℝ) / 3)
    let M := N ^ ((1 : ℝ) - 1 / 3)
    let H := M / Q
    (Q ^ (4 - σ) * M) / (H * K ^ 3 * M / Q) = 1 := by
  dsimp only
  have hnum : (N ^ ((5 : ℝ) / 12)) ^ ((4 : ℝ) - 2) * N ^ ((1 : ℝ) - 1 / 3) = N ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_mul (le_of_lt hN), ← Real.rpow_add hN]
    congr 1; norm_num
  have hden : (N ^ ((1 : ℝ) - 1 / 3) / N ^ ((5 : ℝ) / 12)) * (N ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) *
      N ^ ((1 : ℝ) - 1 / 3) / N ^ ((5 : ℝ) / 12) = N ^ ((3 : ℝ) / 2) := by
    rw [rpow_pow_three hN, ← Real.rpow_sub hN, ← Real.rpow_add hN, ← Real.rpow_add hN,
        ← Real.rpow_sub hN]
    congr 1; norm_num
  rw [hnum, hden, div_self (ne_of_gt (Real.rpow_pos_of_pos hN _))]

/-- **Parameterized `γ`-Bridge Dispersion Input (`PT-H1-12353C`)**:
    Captures bilinear cancellation across shifts `h ≤ H`: `H^γ Q^(2-γ) M` interpolates between
    `σ = 2` Kuznetsov (`γ = 0`, giving `θ_C = 5/12`) and full `H`-saving (`γ = 1`, giving `θ_C = 1/2`). -/
structure GammaBridgeInput (V : ℝ → ℝ → ℝ → ℝ) (γ : ℝ) : Prop where
  hγ_lo : 0 ≤ γ
  hγ_hi : γ ≤ 1
  V_gamma_bound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ Q H M, 1 ≤ Q → 1 ≤ H → 1 ≤ M →
    V Q H M ≤ C * (Q * M) ^ ε * (H * M ^ 2 / Q + H ^ γ * Q ^ (2 - γ) * M)

/-- **Exact `γ`-Bridge Closure Theorem at Vertex `C = (1/3, 1/3, 1/3)` (`PT-H1-12353C`)**:
    Under `GammaBridgeInput V γ` (`0 ≤ γ ≤ 1`), concrete `SeatUVarClosed V θ (1/3) (1/3) (1/3)`
    holds for every `θ ∈ [1/3, (5 - 2γ) / (12 - 6γ))`. -/
theorem vertex_C_gamma_bridge_closed
    {V : ℝ → ℝ → ℝ → ℝ} {γ : ℝ}
    (hgb : GammaBridgeInput V γ)
    {θ : ℝ} (hθ_lo : 1 / 3 ≤ θ) (hθ_hi : θ < (5 - 2 * γ) / (12 - 6 * γ)) :
    SeatUVarClosed V θ (1 / 3) (1 / 3) (1 / 3) := by
  have hden_pos : 0 < 12 - 6 * γ := by linarith [hgb.hγ_hi]
  have hmul : (12 - 6 * γ) * θ < 5 - 2 * γ := by
    have := (lt_div_iff₀ hden_pos).mp hθ_hi
    linarith
  have hθ_half : θ < 1 / 2 := by
    -- (5 - 2γ) / (12 - 6γ) ≤ 1/2 since 10 - 4γ ≤ 12 - 6γ ↔ 2γ ≤ 2 ↔ γ ≤ 1
    nlinarith [hgb.hγ_hi]
  set δ₁ : ℝ := 1 / 3
  set δ₂ : ℝ := (5 - 2 * γ) / 3 - (4 - 2 * γ) * θ
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; norm_num
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; linarith
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set ε : ℝ := δ / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  rcases hgb.V_gamma_bound ε hε with ⟨C, hC_pos, hV⟩
  refine ⟨δ / 2, by linarith, 2 * C, by linarith, ?_⟩
  intro N hN2
  have hN1 : 1 ≤ N := by linarith
  have hNpos : 0 < N := by linarith
  dsimp only
  set Q : ℝ := N ^ θ
  set K : ℝ := N ^ ((1 : ℝ) / 3)
  set M : ℝ := N ^ ((1 : ℝ) - 1 / 3)
  set H : ℝ := M / Q
  have hQ_pos : 0 < Q := Real.rpow_pos_of_pos hNpos θ
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hNpos _
  have hH_eq : H = N ^ (2 / 3 - θ) := by
    dsimp [H, M, Q]
    rw [← Real.rpow_sub hNpos]
    congr 1; ring
  have hQ1 : 1 ≤ Q := one_le_rpow_of_nonneg hN1 (by linarith)
  have hM1 : 1 ≤ M := one_le_rpow_of_nonneg hN1 (by norm_num)
  have hH1 : 1 ≤ H := by
    rw [hH_eq]
    exact one_le_rpow_of_nonneg hN1 (by linarith)
  set T : ℝ := H * K ^ 3 * M / Q
  have hT_pos : 0 < T := by
    have hK_pos : 0 < K := Real.rpow_pos_of_pos hNpos _
    have hH_pos : 0 < H := div_pos hM_pos hQ_pos
    positivity
  have hT_eq : T = N ^ (7 / 3 - 2 * θ) := by
    dsimp [T]
    rw [hH_eq]
    dsimp [K, M, Q]
    rw [rpow_pow_three hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_sub hNpos]
    congr 1; ring
  have hTerm1 : H * M ^ 2 / Q = N ^ (-δ₁) * T := by
    rw [hH_eq, hT_eq]
    dsimp [M, Q]
    rw [rpow_pow_two hNpos, ← Real.rpow_add hNpos, ← Real.rpow_sub hNpos, ← Real.rpow_add hNpos]
    congr 1; dsimp [δ₁]; ring
  have hTerm2 : H ^ γ * Q ^ (2 - γ) * M = N ^ (-δ₂) * T := by
    rw [hH_eq, hT_eq]
    dsimp [Q, M]
    rw [← Real.rpow_mul (le_of_lt hNpos), ← Real.rpow_mul (le_of_lt hNpos),
        ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1; dsimp [δ₂]; ring
  have hQM_eq : (Q * M) ^ ε = N ^ ((θ + 2 / 3) * ε) := by
    dsimp [Q, M]
    rw [← Real.rpow_add hNpos, ← Real.rpow_mul (le_of_lt hNpos)]
    congr 1; ring
  have hsave1 : (Q * M) ^ ε * N ^ (-δ₁) ≤ N ^ (-(δ / 2)) := by
    rw [hQM_eq, ← Real.rpow_add hNpos]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hδ_le : δ ≤ δ₁ := min_le_left δ₁ δ₂
    have hsum_le2 : θ + 2 / 3 ≤ 2 := by linarith
    have hmulε : (θ + 2 / 3) * ε ≤ 2 * ε := by nlinarith
    calc (θ + 2 / 3) * ε + -δ₁ ≤ 2 * ε + -δ := add_le_add hmulε (neg_le_neg hδ_le)
      _ = -(δ / 2) := by dsimp [ε]; ring
  have hsave2 : (Q * M) ^ ε * N ^ (-δ₂) ≤ N ^ (-(δ / 2)) := by
    rw [hQM_eq, ← Real.rpow_add hNpos]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hδ_le : δ ≤ δ₂ := min_le_right δ₁ δ₂
    have hsum_le2 : θ + 2 / 3 ≤ 2 := by linarith
    have hmulε : (θ + 2 / 3) * ε ≤ 2 * ε := by nlinarith
    calc (θ + 2 / 3) * ε + -δ₂ ≤ 2 * ε + -δ := add_le_add hmulε (neg_le_neg hδ_le)
      _ = -(δ / 2) := by dsimp [ε]; ring
  have hmain := hV Q H M hQ1 hH1 hM1
  calc V Q H M
      ≤ C * (Q * M) ^ ε * (H * M ^ 2 / Q + H ^ γ * Q ^ (2 - γ) * M) := hmain
    _ = C * (((Q * M) ^ ε * N ^ (-δ₁)) + ((Q * M) ^ ε * N ^ (-δ₂))) * T := by
        rw [hTerm1, hTerm2]; ring
    _ ≤ C * (N ^ (-(δ / 2)) + N ^ (-(δ / 2))) * T := by
        have hsum_le : ((Q * M) ^ ε * N ^ (-δ₁)) + ((Q * M) ^ ε * N ^ (-δ₂))
            ≤ N ^ (-(δ / 2)) + N ^ (-(δ / 2)) := by linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (le_of_lt hC_pos)) (le_of_lt hT_pos)
    _ = 2 * C * N ^ (-(δ / 2)) * T := by ring

theorem gamma_bridge_endpoints :
    ((5 - 2 * (0 : ℝ)) / (12 - 6 * 0) = 5 / 12) ∧
    ((5 - 2 * (1 : ℝ)) / (12 - 6 * 1) = 1 / 2) := by
  norm_num

#print axioms seatU_var_closed_of_kuznetsov
#print axioms mac_corner_closed_below_two_fifths
#print axioms mac_corner_closed_general_sigma
#print axioms vertex_C_closed_general_sigma
#print axioms seatU_sharpness_falsifier_mac_3_2
#print axioms seatU_sharpness_falsifier_vertexC_2
#print axioms vertex_C_gamma_bridge_closed

end Intake.Q12360.SeatU
