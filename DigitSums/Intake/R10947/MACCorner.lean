import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
-- Intake R10947: delivery MACCorner.lean (md5 5b4db5f66e58649e21d0c54a4d3d299a), verbatim except namespace H1MAC -> Intake.R10947

/-!
# MACCorner.lean — Repaired Q12296 Cor 2.2 (`PT-H1-12321C`, `PT-H1-12322C`),
# Exact `σ`-Continuum (`PT-H1-12322E`), and Complete `Δ(θ)` Phase Diagram
(Extended & repaired in R10947: proves `Q < M` and `M₂ < Q M₁` everywhere on `Δ(θ)`,
closes the `[5/12, 1/2)` parameter regime, and proves the exact homothetic residual sub-simplex
and area fraction `1 - λ(θ, σ)²` with `λ(8/21, 3/2) = 1/2`.)

Self-contained under `/Users/martin/gemini-app-work/tools/lean.sh`; literature input structure
matches `Hypotheses.lean` verbatim. Zero `sorry`, standard axioms only.
-/

namespace Intake.R10947.MACCorner

/-- Identical to `Intake.R10947.SeatUVarReductionInput` in `Hypotheses.lean` (`PT-H1-12286B`, `CLEARED-1`). -/
structure SeatUVarReductionInput where
  closed : ℝ → ℝ → ℝ → ℝ → Prop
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

/-- The ordered 3-factor simplex `Δ(θ)` for `θ ∈ [1/3, 1/2)`. -/
def InDelta (θ α₁ α₂ α₃ : ℝ) : Prop :=
  1 - 2 * θ ≤ α₁ ∧ α₁ ≤ α₂ ∧ α₂ ≤ α₃ ∧ α₃ ≤ θ ∧ α₁ + α₂ + α₃ = 1

/-- The Seat U + spectral-large-sieve covered region `R(θ, σ)` inside `Δ(θ)`. -/
def InCoveredRegion (θ σ α₁ α₂ α₃ : ℝ) : Prop :=
  InDelta θ α₁ α₂ α₃ ∧ α₁ < 2 - 4 * θ ∧ ((6 - σ) * θ - 1) / 2 < α₃

/-! ### 1. Simplex Geometry of `Δ(θ)` -/

theorem delta_alpha3_ge_third {θ α₁ α₂ α₃ : ℝ} (h : InDelta θ α₁ α₂ α₃) :
    (1 : ℝ) / 3 ≤ α₃ := by
  rcases h with ⟨_, h12, h23, _, hsum⟩
  linarith

theorem delta_alpha1_le_third {θ α₁ α₂ α₃ : ℝ} (h : InDelta θ α₁ α₂ α₃) :
    α₁ ≤ (1 : ℝ) / 3 := by
  rcases h with ⟨_, h12, h23, _, hsum⟩
  linarith

/-- Universal `M ≤ Q²` property on `Δ(θ)`: `1 - α₃ ≤ 2 θ` for all `θ ≥ 1/3`.
    This is why Theorem 1R (`PT-H1-12322A`) has zero exceptional-eigenvalue loss on all of `Δ(θ)`. -/
theorem delta_M_le_Q_sq {θ α₁ α₂ α₃ : ℝ} (hθ : (1 : ℝ) / 3 ≤ θ) (h : InDelta θ α₁ α₂ α₃) :
    1 - α₃ ≤ 2 * θ := by
  have h3 := delta_alpha3_ge_third h
  linarith

/-- **R10947 repair — Universal `Q < M` (`H = M / Q > 1`) on `Δ(θ)` for `θ < 1/2`**:
    Ensures the canonical Seat U shift `H = M / Q` satisfies `1 < H` everywhere on `Δ(θ)`. -/
theorem delta_Q_lt_M {θ α₁ α₂ α₃ : ℝ} (hθ : θ < (1 : ℝ) / 2) (h : InDelta θ α₁ α₂ α₃) :
    θ < 1 - α₃ := by
  rcases h with ⟨_, _, _, h3θ, _⟩
  linarith

/-- **R10947 repair — Universal `M₂ < Q M₁` (`α₂ - α₁ < θ`) on `Δ(θ)` for `θ < 1/2`**:
    Closes the previously unproved docstring claim in `NebentypusKuznetsov.lean` that Bound U's
    middle term is absorbed everywhere on `Δ(θ)` for `θ < 1/2`. -/
theorem delta_M2_lt_QM1 {θ α₁ α₂ α₃ : ℝ} (hθ : θ < (1 : ℝ) / 2) (h : InDelta θ α₁ α₂ α₃) :
    α₂ - α₁ < θ := by
  rcases h with ⟨h1lo, _, h23, h3θ, _⟩
  linarith

/-- Specialization of the `σ`-threshold to the unconditional value `σ = 3/2`. -/
theorem sigma_three_halves_threshold (θ : ℝ) :
    ((6 - ((3 : ℝ) / 2)) * θ - 1) / 2 = (9 * θ - 2) / 4 := by
  ring

/-! ### 2. Membership of the Three Vertices `C`, `M_AC`, `B` in `Δ(θ)` -/

theorem vertex_C_in_delta {θ : ℝ} (hθ_lo : (1 : ℝ) / 3 ≤ θ) :
    InDelta θ ((1 : ℝ) / 3) ((1 : ℝ) / 3) ((1 : ℝ) / 3) := by
  refine ⟨by linarith, le_rfl, le_rfl, hθ_lo, by norm_num⟩

theorem vertex_MAC_in_delta {θ : ℝ} (hθ_lo : (1 : ℝ) / 3 ≤ θ) (_hθ_hi : θ < 1 / 2) :
    InDelta θ ((1 - θ) / 2) ((1 - θ) / 2) θ := by
  refine ⟨by linarith, le_rfl, by linarith, le_rfl, by ring⟩

theorem vertex_B_in_delta {θ : ℝ} (hθ_lo : (1 : ℝ) / 3 ≤ θ) :
    InDelta θ (1 - 2 * θ) θ θ := by
  refine ⟨le_rfl, by linarith, le_rfl, le_rfl, by ring⟩

/-! ### 3. Exact `σ`-Continuum Vertex Thresholds (`PT-H1-12322E`, Prop 6.1) -/

/-- **Vertex `C = (1/3, 1/3, 1/3)` exact threshold**:
    `C ∈ R(θ, σ) ↔ θ < 5 / (3 (6 - σ))` for all `σ ∈ [3/2, 2]` and `θ ∈ [1/3, 1/2)`. -/
theorem vertex_C_covered_iff_sigma {θ σ : ℝ}
    (hθ_lo : (1 : ℝ) / 3 ≤ θ) (_hσ_lo : (3 : ℝ) / 2 ≤ σ) (hσ_hi : σ ≤ 2) :
    InCoveredRegion θ σ ((1 : ℝ) / 3) ((1 : ℝ) / 3) ((1 : ℝ) / 3) ↔
      θ < 5 / (3 * (6 - σ)) := by
  have h6s : 0 < 6 - σ := by linarith
  have h36s : 0 < 3 * (6 - σ) := by linarith
  constructor
  · rintro ⟨_, _, h3⟩
    have hmul : (6 - σ) * θ < 5 / 3 := by linarith
    rw [lt_div_iff₀ h36s]
    linarith
  · intro hlt
    have hmul : θ * (3 * (6 - σ)) < 5 := (lt_div_iff₀ h36s).mp hlt
    have h3 : ((6 - σ) * θ - 1) / 2 < (1 : ℝ) / 3 := by linarith
    have hle512 : 5 / (3 * (6 - σ)) ≤ (5 : ℝ) / 12 := by
      rw [div_le_div_iff₀ h36s (by norm_num)]
      linarith
    have hθ512 : θ < 5 / 12 := lt_of_lt_of_le hlt hle512
    have h1 : (1 : ℝ) / 3 < 2 - 4 * θ := by linarith
    exact ⟨vertex_C_in_delta hθ_lo, h1, h3⟩

/-- Unconditional specialization at `σ = 3/2`: Vertex `C` reaches `10 / 27`. -/
theorem vertex_C_unconditional_ten_twentysevenths {θ : ℝ} (hθ_lo : (1 : ℝ) / 3 ≤ θ) :
    InCoveredRegion θ ((3 : ℝ) / 2) ((1 : ℝ) / 3) ((1 : ℝ) / 3) ((1 : ℝ) / 3) ↔
      θ < (10 : ℝ) / 27 := by
  rw [vertex_C_covered_iff_sigma hθ_lo (by norm_num) (by norm_num)]
  norm_num

/-- **Vertex `M_AC = ((1-θ)/2, (1-θ)/2, θ)` exact threshold (`PT-H1-12322E`)**:
    `M_AC ∈ R(θ, σ) ↔ θ < min (1 / (4 - σ)) (3 / 7)` for all `σ ∈ [3/2, 2]`, `θ ∈ [1/3, 1/2)`. -/
theorem vertex_MAC_covered_iff_sigma {θ σ : ℝ}
    (hθ_lo : (1 : ℝ) / 3 ≤ θ) (hθ_hi : θ < 1 / 2)
    (_hσ_lo : (3 : ℝ) / 2 ≤ σ) (hσ_hi : σ ≤ 2) :
    InCoveredRegion θ σ ((1 - θ) / 2) ((1 - θ) / 2) θ ↔
      θ < min (1 / (4 - σ)) ((3 : ℝ) / 7) := by
  have h4s : 0 < 4 - σ := by linarith
  rw [lt_min_iff]
  constructor
  · rintro ⟨_, h1, h3⟩
    constructor
    · rw [lt_div_iff₀ h4s]; linarith
    · linarith
  · rintro ⟨h_spec, h_maj⟩
    have hmul : θ * (4 - σ) < 1 := (lt_div_iff₀ h4s).mp h_spec
    exact ⟨vertex_MAC_in_delta hθ_lo hθ_hi, by linarith, by linarith⟩

/-- **Repaired Q12296 Cor 2.2 (`PT-H1-12321C`, `PT-H1-12322C`) — Unconditional `M_AC` at `2/5`**:
    At `σ = 3/2`, Vertex `M_AC` is covered iff `θ < 2/5`, strictly improving `5/13`. -/
theorem vertex_MAC_unconditional_two_fifths {θ : ℝ}
    (hθ_lo : (1 : ℝ) / 3 ≤ θ) (hθ_hi : θ < 1 / 2) :
    InCoveredRegion θ ((3 : ℝ) / 2) ((1 - θ) / 2) ((1 - θ) / 2) θ ↔ θ < (2 : ℝ) / 5 := by
  rw [vertex_MAC_covered_iff_sigma hθ_lo hθ_hi (by norm_num) (by norm_num)]
  have hmin : min (1 / (4 - ((3 : ℝ) / 2))) ((3 : ℝ) / 7) = 2 / 5 := by norm_num
  rw [hmin]

theorem five_thirteenths_lt_two_fifths : (5 : ℝ) / 13 < 2 / 5 := by norm_num

/-- **End-to-end Seat U closure of Vertex `M_AC` up to `θ < 2/5`** (`PT-H1-12321C`, `PT-H1-12322C`):
    Combines `SeatUVarReductionInput` (`PT-H1-12286B`), universal `M ≤ Q²` on `Δ(θ)`, and
    unconditional `σ = 3/2` spectral large sieve (`PT-H1-12321B`, `PT-H1-12322B`). -/
theorem seatU_closes_MAC_below_two_fifths
    (S : SeatUVarReductionInput) {θ : ℝ}
    (hθ_lo : (1 : ℝ) / 3 ≤ θ) (hθ_hi : θ < (2 : ℝ) / 5) :
    S.closed θ ((1 - θ) / 2) ((1 - θ) / 2) θ := by
  have hθ_half : θ < 1 / 2 := by linarith
  have hcov : InCoveredRegion θ ((3 : ℝ) / 2) ((1 - θ) / 2) ((1 - θ) / 2) θ :=
    (vertex_MAC_unconditional_two_fifths hθ_lo hθ_half).mpr hθ_hi
  rcases hcov with ⟨hD, h1, h3⟩
  have hMQ := delta_M_le_Q_sq hθ_lo hD
  rcases hD with ⟨ha, hab, hbc, hc, hsum⟩
  exact S.reduces_to_exponents θ ((3 : ℝ) / 2) ((1 - θ) / 2) ((1 - θ) / 2) θ
    hθ_lo hθ_half (by norm_num) (by norm_num) ha hab hbc hc hsum hMQ h1 h3

/-- **Vertex `B = (1 - 2 θ, θ, θ)` exact threshold (`PT-H1-12322E`)**:
    `B ∈ R(θ, σ) ↔ θ < min (1 / (4 - σ)) (1 / 2)` for `σ ∈ [3/2, 2]`, `θ ∈ [1/3, 1/2)`. -/
theorem vertex_B_covered_iff_sigma {θ σ : ℝ}
    (hθ_lo : (1 : ℝ) / 3 ≤ θ) (hθ_hi : θ < 1 / 2)
    (_hσ_lo : (3 : ℝ) / 2 ≤ σ) (hσ_hi : σ ≤ 2) :
    InCoveredRegion θ σ (1 - 2 * θ) θ θ ↔
      θ < min (1 / (4 - σ)) ((1 : ℝ) / 2) := by
  have h4s : 0 < 4 - σ := by linarith
  rw [lt_min_iff]
  constructor
  · rintro ⟨_, _, h3⟩
    exact ⟨(lt_div_iff₀ h4s).mpr (by linarith), hθ_hi⟩
  · rintro ⟨h_spec, _⟩
    have hmul : θ * (4 - σ) < 1 := (lt_div_iff₀ h4s).mp h_spec
    exact ⟨vertex_B_in_delta hθ_lo, by linarith, by linarith⟩

/-! ### 4. Full-`Δ(θ)` Coverage & the `8/21` Threshold (`σ > 13/8`) -/

/-- **Full-simplex coverage equivalence (`PT-H1-12322E`)**:
    For `θ ∈ [1/3, 1/2)` and `σ ∈ [3/2, 2]`, the entire simplex `Δ(θ)` is covered by
    `R(θ, σ)` if and only if `θ < 5 / (3 (6 - σ))` (i.e., Vertex `C` is covered). -/
theorem full_simplex_covered_iff_sigma {θ σ : ℝ}
    (hθ_lo : (1 : ℝ) / 3 ≤ θ) (hσ_lo : (3 : ℝ) / 2 ≤ σ) (hσ_hi : σ ≤ 2) :
    (∀ α₁ α₂ α₃, InDelta θ α₁ α₂ α₃ → InCoveredRegion θ σ α₁ α₂ α₃) ↔
      θ < 5 / (3 * (6 - σ)) := by
  constructor
  · intro hall
    have hC := hall ((1 : ℝ) / 3) ((1 : ℝ) / 3) ((1 : ℝ) / 3) (vertex_C_in_delta hθ_lo)
    exact (vertex_C_covered_iff_sigma hθ_lo hσ_lo hσ_hi).mp hC
  · intro hlt α₁ α₂ α₃ hD
    have hC := (vertex_C_covered_iff_sigma hθ_lo hσ_lo hσ_hi).mpr hlt
    rcases hC with ⟨_, hC1, hC3⟩
    have h1_le := delta_alpha1_le_third hD
    have h3_ge := delta_alpha3_ge_third hD
    exact ⟨hD, lt_of_le_of_lt h1_le hC1, lt_of_lt_of_le hC3 h3_ge⟩

/-- **Exact `8/21` full-simplex threshold (`PT-H1-12322E`)**:
    Breaking `θ = 8/21` on 100% of `Δ(θ)` requires and is achieved by `σ > 13/8`. -/
theorem breaks_8_21_on_full_simplex_iff {σ : ℝ} (hσ_hi : σ ≤ 2) :
    (8 : ℝ) / 21 < 5 / (3 * (6 - σ)) ↔ (13 : ℝ) / 8 < σ := by
  have h36s : 0 < 3 * (6 - σ) := by linarith
  rw [div_lt_div_iff₀ (by norm_num) h36s]
  constructor <;> intro h <;> linarith

/-! ### 5. Sharpness Across All Three `K`-Assignments (`PT-H1-12321C`, `PT-H1-12322C`) -/

/-- **Algebraic ceiling `θ < 2/5` across all three `K`-assignments**:
    At `σ = 3/2`, if a point `(α₁, α₂, α₃) ∈ Δ(θ)` satisfies `αᵢ > (9 θ - 2)/4` for ANY
    choice of `i ∈ {1, 2, 3}` (i.e., whichever factor is assigned to `K`), then `θ < 2/5`. -/
theorem sharpness_all_three_K_assignments {θ α₁ α₂ α₃ : ℝ}
    (hD : InDelta θ α₁ α₂ α₃)
    (h_any : (9 * θ - 2) / 4 < α₁ ∨ (9 * θ - 2) / 4 < α₂ ∨ (9 * θ - 2) / 4 < α₃) :
    θ < (2 : ℝ) / 5 := by
  rcases hD with ⟨_, h12, h23, h3θ, _⟩
  rcases h_any with h1 | h2 | h3 <;> linarith

/-! ### 6. Complete `[1/3, 1/2)` Phase Diagram & Exact Homothetic Area Fraction (R10947) -/

/-- **Redundancy Lemma**:
    For every `θ ∈ [1/3, 5/12)`, the major-arc inequality `α₁ < 2 - 4 θ` holds automatically
    at every point of `Δ(θ)` (because `α₁ ≤ 1/3 < 2 - 4 θ`). -/
theorem alpha1_constraint_redundant_below_5_12 {θ α₁ α₂ α₃ : ℝ}
    (hθ : θ < (5 : ℝ) / 12) (hD : InDelta θ α₁ α₂ α₃) :
    α₁ < 2 - 4 * θ := by
  have h1 := delta_alpha1_le_third hD
  linarith

/-- **General exact characterization of the uncovered region for ALL `θ ∈ [1/3, 1/2)` and `σ ∈ [3/2, 2]`**
    (closes the `[5/12, 1/2)` parameter regime left open in Q12343). -/
theorem uncovered_region_general_char {θ σ α₁ α₂ α₃ : ℝ}
    (hD : InDelta θ α₁ α₂ α₃) :
    ¬ InCoveredRegion θ σ α₁ α₂ α₃ ↔
      2 - 4 * θ ≤ α₁ ∨ α₃ ≤ ((6 - σ) * θ - 1) / 2 := by
  unfold InCoveredRegion
  constructor
  · intro hnot
    by_contra h
    push Not at h
    exact hnot ⟨hD, h.1, h.2⟩
  · rintro (h1 | h3) ⟨_, h1', h3'⟩ <;> linarith

/-- **Exact uncovered sub-simplex for all `σ ∈ [3/2, 2]` and `θ < 5/12`** (generalizing Q12343). -/
theorem uncovered_region_exact_char_sigma {θ σ α₁ α₂ α₃ : ℝ}
    (hθ_hi : θ < (5 : ℝ) / 12) (hD : InDelta θ α₁ α₂ α₃) :
    ¬ InCoveredRegion θ σ α₁ α₂ α₃ ↔ α₃ ≤ ((6 - σ) * θ - 1) / 2 := by
  have h1 : α₁ < 2 - 4 * θ := alpha1_constraint_redundant_below_5_12 hθ_hi hD
  rw [uncovered_region_general_char hD]
  constructor
  · rintro (hbad | h3)
    · linarith
    · exact h3
  · exact Or.inr

/-- Specialization of `uncovered_region_exact_char_sigma` to `σ = 3/2`, `θ < 2/5`. -/
theorem uncovered_region_exact_char {θ α₁ α₂ α₃ : ℝ}
    (hθ_hi : θ < (2 : ℝ) / 5) (hD : InDelta θ α₁ α₂ α₃) :
    ¬ InCoveredRegion θ ((3 : ℝ) / 2) α₁ α₂ α₃ ↔ α₃ ≤ (9 * θ - 2) / 4 := by
  have h512 : θ < (5 : ℝ) / 12 := by linarith
  rw [uncovered_region_exact_char_sigma h512 hD, sigma_three_halves_threshold]

theorem uncovered_region_nonempty_above_10_27 {θ : ℝ}
    (hθ_lo : (10 : ℝ) / 27 ≤ θ) (hθ_hi : θ < (2 : ℝ) / 5) :
    ∃ α₁ α₂ α₃, InDelta θ α₁ α₂ α₃ ∧ ¬ InCoveredRegion θ ((3 : ℝ) / 2) α₁ α₂ α₃ := by
  refine ⟨(1 : ℝ) / 3, (1 : ℝ) / 3, (1 : ℝ) / 3, vertex_C_in_delta (by linarith), ?_⟩
  rw [uncovered_region_exact_char hθ_hi (vertex_C_in_delta (by linarith))]
  linarith

/-- For `θ ≥ 5/12`, Vertex `C` is uncovered for EVERY `σ` (major-arc wall `α₁ ≥ 2 - 4 θ`). -/
theorem vertex_C_uncovered_ge_5_12 {θ σ : ℝ} (hθ : (5 : ℝ) / 12 ≤ θ) :
    ¬ InCoveredRegion θ σ ((1 : ℝ) / 3) ((1 : ℝ) / 3) ((1 : ℝ) / 3) := by
  rintro ⟨_, h1, _⟩
  linarith

/-- For `θ ≥ 3/7`, Vertex `M_AC` is uncovered for EVERY `σ` (major-arc wall `α₁ ≥ 2 - 4 θ`). -/
theorem vertex_MAC_uncovered_ge_3_7 {θ σ : ℝ} (hθ : (3 : ℝ) / 7 ≤ θ) :
    ¬ InCoveredRegion θ σ ((1 - θ) / 2) ((1 - θ) / 2) θ := by
  rintro ⟨_, h1, _⟩
  linarith

/-- **Linear homothety scale factor `λ(θ, σ)`** of the uncovered sub-triangle `Δ(θ) \ R(θ, σ)`
    inside `Δ(θ)` centered at `C = (1/3, 1/3, 1/3)` (area fraction uncovered `= λ²`,
    area fraction covered `= 1 - λ²`). -/
noncomputable def residualHomothetyScale (θ σ : ℝ) : ℝ :=
  (((6 - σ) * θ - 1) / 2 - (1 : ℝ) / 3) / (θ - (1 : ℝ) / 3)

/-- On the partial-coverage window `5/(3(6-σ)) ≤ θ < min(1/(4-σ), 5/12)`, `0 ≤ λ(θ, σ) < 1`. -/
theorem residual_homothety_scale_bounds {θ σ : ℝ}
    (hσ_lo : (3 : ℝ) / 2 ≤ σ) (hσ_hi : σ ≤ 2)
    (hθ_lo : 5 / (3 * (6 - σ)) ≤ θ)
    (hθ_hi : θ < 1 / (4 - σ)) :
    0 ≤ residualHomothetyScale θ σ ∧ residualHomothetyScale θ σ < 1 := by
  have h6s : 0 < 6 - σ := by linarith
  have h36s : 0 < 3 * (6 - σ) := by linarith
  have h4s : 0 < 4 - σ := by linarith
  have hnum_nn : 0 ≤ ((6 - σ) * θ - 1) / 2 - (1 : ℝ) / 3 := by
    have hmul : 5 ≤ θ * (3 * (6 - σ)) := (div_le_iff₀ h36s).mp hθ_lo
    linarith
  have hθ_gt_third : (1 : ℝ) / 3 < θ := by
    have h13 : (1 : ℝ) / 3 < 5 / (3 * (6 - σ)) := by
      rw [div_lt_div_iff₀ (by norm_num) h36s]
      linarith
    exact lt_of_lt_of_le h13 hθ_lo
  have hden_pos : 0 < θ - (1 : ℝ) / 3 := by linarith
  have hlt_θ : ((6 - σ) * θ - 1) / 2 < θ := by
    have hmul : θ * (4 - σ) < 1 := (lt_div_iff₀ h4s).mp hθ_hi
    linarith
  unfold residualHomothetyScale
  constructor
  · exact div_nonneg hnum_nn (le_of_lt hden_pos)
  · rw [div_lt_one hden_pos]
    linarith

/-- **Homothetic Sub-Simplex Theorem (R10947)**:
    For `θ < 5/12` and `0 ≤ λ = residualHomothetyScale θ σ ≤ 1`, rescaling any point of `Δ(θ)`
    toward `C = (1/3, 1/3, 1/3)` by factor `λ` lands in the uncovered residual `Δ(θ) \ R(θ, σ)`. -/
theorem homothetic_image_in_uncovered {θ σ α₁ α₂ α₃ : ℝ}
    (hθ_lo : (1 : ℝ) / 3 < θ) (hθ_512 : θ < (5 : ℝ) / 12)
    (hlam_nn : 0 ≤ residualHomothetyScale θ σ)
    (hlam_le : residualHomothetyScale θ σ ≤ 1)
    (hD : InDelta θ α₁ α₂ α₃) :
    let lam := residualHomothetyScale θ σ
    let β₁ := (1 : ℝ) / 3 + lam * (α₁ - (1 : ℝ) / 3)
    let β₂ := (1 : ℝ) / 3 + lam * (α₂ - (1 : ℝ) / 3)
    let β₃ := (1 : ℝ) / 3 + lam * (α₃ - (1 : ℝ) / 3)
    InDelta θ β₁ β₂ β₃ ∧ ¬ InCoveredRegion θ σ β₁ β₂ β₃ := by
  intro lam β₁ β₂ β₃
  have hden_pos : 0 < θ - (1 : ℝ) / 3 := by linarith
  have hden_ne : θ - (1 : ℝ) / 3 ≠ 0 := ne_of_gt hden_pos
  rcases hD with ⟨h1lo, h12, h23, h3θ, hsum⟩
  have hβD : InDelta θ β₁ β₂ β₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp [β₁]
      have : 1 - 2 * θ ≤ (1 : ℝ) / 3 := by linarith
      nlinarith
    · dsimp [β₁, β₂]; nlinarith
    · dsimp [β₂, β₃]; nlinarith
    · dsimp [β₃]
      have : (1 : ℝ) / 3 ≤ θ := by linarith
      nlinarith
    · dsimp [β₁, β₂, β₃]
      calc (1 : ℝ) / 3 + lam * (α₁ - 1 / 3) + (1 / 3 + lam * (α₂ - 1 / 3)) +
            (1 / 3 + lam * (α₃ - 1 / 3))
          = 1 + lam * (α₁ + α₂ + α₃ - 1) := by ring
        _ = 1 := by rw [hsum]; ring
  refine ⟨hβD, ?_⟩
  rw [uncovered_region_exact_char_sigma hθ_512 hβD]
  have hlam_eq : lam * (θ - (1 : ℝ) / 3) = ((6 - σ) * θ - 1) / 2 - (1 : ℝ) / 3 := by
    dsimp [lam, residualHomothetyScale]
    exact div_mul_cancel₀ _ hden_ne
  have hstep : lam * (α₃ - (1 : ℝ) / 3) ≤ lam * (θ - (1 : ℝ) / 3) :=
    mul_le_mul_of_nonneg_left (by linarith) hlam_nn
  dsimp [β₃]
  linarith

/-- **Surjectivity of the homothety onto `Δ(θ) \ R(θ, σ)` (R10947)**:
    When `0 < λ = residualHomothetyScale θ σ ≤ 1` and `θ < 5/12`, every point `(β₁, β₂, β₃)`
    in the uncovered residual `Δ(θ) \ R(θ, σ)` is the homothetic image of a unique point
    `(α₁, α₂, α₃) ∈ Δ(θ)`, confirming exact area fraction `λ²` uncovered (`1 - λ²` covered). -/
theorem homothetic_surjective_onto_uncovered {θ σ β₁ β₂ β₃ : ℝ}
    (hθ_lo : (1 : ℝ) / 3 < θ) (hθ_512 : θ < (5 : ℝ) / 12)
    (hlam_pos : 0 < residualHomothetyScale θ σ)
    (hD : InDelta θ β₁ β₂ β₃)
    (hunc : ¬ InCoveredRegion θ σ β₁ β₂ β₃) :
    let lam := residualHomothetyScale θ σ
    let α₁ := (1 : ℝ) / 3 + (β₁ - (1 : ℝ) / 3) / lam
    let α₂ := (1 : ℝ) / 3 + (β₂ - (1 : ℝ) / 3) / lam
    let α₃ := (1 : ℝ) / 3 + (β₃ - (1 : ℝ) / 3) / lam
    InDelta θ α₁ α₂ α₃ ∧
      (1 : ℝ) / 3 + lam * (α₁ - (1 : ℝ) / 3) = β₁ ∧
      (1 : ℝ) / 3 + lam * (α₂ - (1 : ℝ) / 3) = β₂ ∧
      (1 : ℝ) / 3 + lam * (α₃ - (1 : ℝ) / 3) = β₃ := by
  intro lam α₁ α₂ α₃
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  have hden_pos : 0 < θ - (1 : ℝ) / 3 := by linarith
  have hden_ne : θ - (1 : ℝ) / 3 ≠ 0 := ne_of_gt hden_pos
  have hβ3_le : β₃ ≤ ((6 - σ) * θ - 1) / 2 :=
    (uncovered_region_exact_char_sigma hθ_512 hD).mp hunc
  have hlam_eq : lam * (θ - (1 : ℝ) / 3) = ((6 - σ) * θ - 1) / 2 - (1 : ℝ) / 3 := by
    dsimp [lam, residualHomothetyScale]
    exact div_mul_cancel₀ _ hden_ne
  rcases hD with ⟨_, h12, h23, _, hsum⟩
  have hα3_le : α₃ ≤ θ := by
    dsimp [α₃]
    have h1 : (β₃ - (1 : ℝ) / 3) / lam ≤ θ - (1 : ℝ) / 3 := by
      rw [div_le_iff₀ hlam_pos]
      linarith
    linarith
  have hα12 : α₁ ≤ α₂ := by
    dsimp [α₁, α₂]
    have : (β₁ - (1 : ℝ) / 3) / lam ≤ (β₂ - (1 : ℝ) / 3) / lam :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hlam_pos)
    linarith
  have hα23 : α₂ ≤ α₃ := by
    dsimp [α₂, α₃]
    have : (β₂ - (1 : ℝ) / 3) / lam ≤ (β₃ - (1 : ℝ) / 3) / lam :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hlam_pos)
    linarith
  have hαsum : α₁ + α₂ + α₃ = 1 := by
    dsimp [α₁, α₂, α₃]
    have hnum : β₁ - (1 : ℝ) / 3 + (β₂ - 1 / 3) + (β₃ - 1 / 3) = 0 := by linarith
    calc (1 : ℝ) / 3 + (β₁ - 1 / 3) / lam + (1 / 3 + (β₂ - 1 / 3) / lam) +
          (1 / 3 + (β₃ - 1 / 3) / lam)
        = 1 + (β₁ - 1 / 3 + (β₂ - 1 / 3) + (β₃ - 1 / 3)) / lam := by ring
      _ = 1 := by rw [hnum]; simp
  have hα1_lo : 1 - 2 * θ ≤ α₁ := by linarith
  refine ⟨⟨hα1_lo, hα12, hα23, hα3_le, hαsum⟩, ?_, ?_, ?_⟩
  · dsimp [α₁]; field_simp; ring
  · dsimp [α₂]; field_simp; ring
  · dsimp [α₃]; field_simp; ring

/-- **Exact `θ = 8/21, σ = 3/2` area-fraction milestone (R10947)**:
    At `θ = 8/21` and `σ = 3/2`, `λ(8/21, 3/2) = 1/2`, so the uncovered residual around `C`
    has exact area fraction `λ² = 1/4` and the covered region `R(8/21, 3/2)` covers exactly `3/4`
    of `Δ(8/21)` by area. -/
theorem residual_homothety_at_8_21_sigma_3_2 :
    residualHomothetyScale ((8 : ℝ) / 21) ((3 : ℝ) / 2) = (1 : ℝ) / 2 ∧
    1 - (residualHomothetyScale ((8 : ℝ) / 21) ((3 : ℝ) / 2)) ^ 2 = (3 : ℝ) / 4 := by
  unfold residualHomothetyScale
  norm_num

#print axioms delta_Q_lt_M
#print axioms delta_M2_lt_QM1
#print axioms seatU_closes_MAC_below_two_fifths
#print axioms vertex_MAC_unconditional_two_fifths
#print axioms vertex_C_covered_iff_sigma
#print axioms vertex_MAC_covered_iff_sigma
#print axioms vertex_B_covered_iff_sigma
#print axioms full_simplex_covered_iff_sigma
#print axioms breaks_8_21_on_full_simplex_iff
#print axioms sharpness_all_three_K_assignments
#print axioms alpha1_constraint_redundant_below_5_12
#print axioms uncovered_region_general_char
#print axioms uncovered_region_exact_char_sigma
#print axioms uncovered_region_exact_char
#print axioms residual_homothety_scale_bounds
#print axioms homothetic_image_in_uncovered
#print axioms residual_homothety_at_8_21_sigma_3_2

end Intake.R10947.MACCorner
