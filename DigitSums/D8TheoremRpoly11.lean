import DigitSums.D8TheoremRpoly10

/-!
# D8 §4: Theorem R^poly — the small frequencies with explicit errors (work package D8-R9)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
Section `sec:few`, proof of Theorem `thm:wg14-poly`, paragraphs "Small frequencies, from `Λ` to
`Λ̃_W`" and "from `Λ̃_W` to `M`", the final display `|S̃ - M| ≤ 7C₇e^{-s}2^L + 12V'D₁ + 24V'D₁w^{1/2}Δ*`.

`smallFreq_explicit` assembles D8-R4 … D8-R9 into one explicit bound for `|S(α) - M(α)|` at
`α = ν/2 + δ`, valid for all parameters `w, s, B, K, k*` satisfying the stated hypotheses (no
asymptotics yet). The asymptotic choice of the parameters is the remaining step.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8TheoremRpoly11

open Finset Real DigitSums
open DigitSums.D8TheoremRpoly5 (E1 WRange SwC lam_to_tildeW_siegel lam_to_tildeW_none)
open DigitSums.D8TheoremRpoly8 (DeltaDec DeltaDec_nonneg I1_complete)
open DigitSums.D8TheoremRpoly9 (DeltaGen DeltaGen_nonneg I2_bound)

/-- `M(α) = 2 Σ_{m<n odd} e(αD(m))`. -/
lemma Sodd_eq (n : ℕ) (α : ℝ) : D5EveryGRH.Sodd n α =
    2 * ∑ m ∈ (range n).filter (fun m => m % 2 = 1), ee (α * D8TheoremRpoly4.Dr n m) := rfl

lemma norm_Sigma_odd_le (n : ℕ) (α : ℝ) :
    ‖∑ m ∈ (range n).filter (fun m => m % 2 = 1), ee (α * D8TheoremRpoly4.Dr n m)‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ (range n).filter (fun m => m % 2 = 1), ‖ee (α * D8TheoremRpoly4.Dr n m)‖
      = ((range n).filter (fun m => m % 2 = 1)).card := by simp [norm_ee]
    _ ≤ n := by exact_mod_cast (card_filter_le _ _).trans (card_range n).le

lemma DeltaGen_mono {n L kstar B e e' : ℕ} (h : e ≤ e') :
    DeltaGen n L kstar B e ≤ DeltaGen n L kstar B e' := by
  unfold DeltaGen
  have h34 := DigitSums.D8TheoremRpoly8.three_quarters_le_cos
  have h1 := DigitSums.D8TheoremRpoly8.cos_pi_div_five_le_one
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith) h1
    (Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.sub_le_sub_left h _)) _)) (by positivity))

/-- The error of the step "from `Λ̃_W` to `M`" (I₁ and I₂ together, times `2/V`). -/
noncomputable def E2 (C₇ s w : ℝ) (n L kstar B : ℕ) : ℝ :=
  2 / D8TheoremRpoly.Vodd w *
      (2 * (n * (C₇ * Real.exp (-s) * D8TheoremRpoly.Vodd w) + 2 * w ^ s) +
        w ^ s * DeltaDec n L kstar B + w ^ s * (w * DeltaGen n L kstar B B)) +
    2 * C₇ * Real.exp (-s) * n

/-- **The small frequencies with explicit errors** (D8 §4, proof of `thm:wg14-poly`, the two
paragraphs "Small frequencies"): for `α = ν/2 + δ` with `‖2α‖ ≤ 1/20`, `2 ≤ n < 2^L`,
`w ≥ 2` in P6's range at `N = n - 1`, `s ≥ 10`, `w^{s+1} ≤ 2^B`, `K ≥ 1`, `k* ≥ 1`:
`|S(α) - M(α)| ≤ E1 + E2`, from P5, P6, FL, `NoRealZeroSmallConductor` and `LandauPageComplex`. -/
theorem smallFreq_explicit {c₂ C₆ C₇ : ℝ} (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6K c₂ C₆)
    (hFL : D8TheoremRpoly.FLK C₇) (hC₇ : 0 ≤ C₇) (hLP : D8TheoremRpoly10.LandauPageComplex)
    (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor) {n L : ℕ} (hL : 1 ≤ L) (hn2 : 2 ≤ n)
    (hn : n < 2 ^ L) {w : ℝ} (hw : 2 ≤ w) (hwr : WRange c₂ (n - 1) w) {s : ℝ} (hs : 10 ≤ s)
    {B : ℕ} (hB : w ^ s * w ≤ 2 ^ B) {K : ℕ} (hK : 1 ≤ K) (ν : ℤ) (δ : ℝ)
    (hα : dnorm (2 * ((ν : ℝ) / 2 + δ)) ≤ 1 / 20) {kstar : ℕ} (hks : 1 ≤ kstar) :
    ‖DigitSums.Sn n ((ν : ℝ) / 2 + δ) - D5EveryGRH.Sodd n ((ν : ℝ) / 2 + δ)‖ ≤
      E1 c₂ C₆ n L K δ w (2 / D8TheoremRpoly.Vodd w) + E2 C₇ s w n L kstar B := by
  set α := (ν : ℝ) / 2 + δ with hαdef
  set V := D8TheoremRpoly.Vodd w with hV
  have hV0 : 0 < V := D8TheoremRpoly6.Vodd_pos w
  have hR := D8TheoremRpoly6.Wratio_eq hw
  have hws1 : 1 ≤ w ^ s := Real.one_le_rpow (by linarith) (by linarith)
  have hBs : w ^ s ≤ 2 ^ B := by nlinarith
  set So := ∑ m ∈ (range n).filter (fun m => m % 2 = 1), ee (α * D8TheoremRpoly4.Dr n m)
  have hSo := norm_Sigma_odd_le n α
  obtain ⟨θ, hθ, hI1⟩ := I1_complete hFL hC₇ hw hs hBs hn le_rfl hα hks
  set I1 := D8TheoremRpoly6.I1 n w α
  have hI1' : ‖I1 - (((1 + θ * C₇ * Real.exp (-s)) * V : ℝ) : ℂ) * So‖ ≤
      n * (C₇ * Real.exp (-s) * V) + 2 * w ^ s + w ^ s * DeltaDec n L kstar B := by
    have := hI1; rwa [abs_of_pos hV0] at this
  -- the main-term identity: `(2/V) I₁ - M = (2/V)(I₁ - (1+θε)VΣ) + 2θεΣ`
  have hmain : ‖((2 / V : ℝ) : ℂ) * I1 - D5EveryGRH.Sodd n α‖ ≤
      2 / V * (n * (C₇ * Real.exp (-s) * V) + 2 * w ^ s + w ^ s * DeltaDec n L kstar B) +
        2 * C₇ * Real.exp (-s) * n := by
    rw [Sodd_eq]
    have e : ((2 / V : ℝ) : ℂ) * I1 - 2 * So =
        ((2 / V : ℝ) : ℂ) * (I1 - (((1 + θ * C₇ * Real.exp (-s)) * V : ℝ) : ℂ) * So) +
          ((2 * θ * C₇ * Real.exp (-s) : ℝ) : ℂ) * So := by
      have hVC : (V : ℂ) ≠ 0 := by exact_mod_cast hV0.ne'
      push_cast; field_simp; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hI1' (by positivity)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have : |2 * θ * C₇ * Real.exp (-s)| ≤ 2 * C₇ * Real.exp (-s) := by
        rw [show 2 * θ * C₇ * Real.exp (-s) = θ * (2 * C₇ * Real.exp (-s)) by ring, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * C₇ * Real.exp (-s))]
        exact mul_le_of_le_one_left (by positivity) hθ
      calc |2 * θ * C₇ * Real.exp (-s)| * ‖So‖ ≤ 2 * C₇ * Real.exp (-s) * n :=
            mul_le_mul this hSo (norm_nonneg _) (by positivity)
        _ = _ := rfl
  have hE2 : 2 / V * (n * (C₇ * Real.exp (-s) * V) + 2 * w ^ s + w ^ s * DeltaDec n L kstar B) +
        2 * C₇ * Real.exp (-s) * n + 2 / V * (n * (C₇ * Real.exp (-s) * V) + 2 * w ^ s +
          w ^ s * (w * DeltaGen n L kstar B B)) ≤ E2 C₇ s w n L kstar B := by
    unfold E2; rw [← hV]; ring_nf; rfl
  have hE2pos : 0 ≤ 2 / V * (n * (C₇ * Real.exp (-s) * V) + 2 * w ^ s +
      w ^ s * (w * DeltaGen n L kstar B B)) := by
    have := DeltaGen_nonneg n L kstar B B
    have : 0 ≤ w := by linarith
    positivity
  by_cases hS : ∃ q : ℕ, ∃ _ : NeZero q, ∃ χ : DirichletCharacter ℂ q, ∃ β : ℝ,
      D8TheoremRpoly.IsSiegelZero w q χ β
  · obtain ⟨q, hq0, χ, β, hSz⟩ := hS
    have h1 := lam_to_tildeW_siegel h6 h5 hL hn hwr hK ν δ q χ β hSz
    rw [hR] at h1
    rw [D8TheoremRpoly6.SwC_siegel_eq hw] at h1
    obtain ⟨e, qo, hqe, hqo, hqo3⟩ := D8TheoremRpoly10.siegel_conductor hLP hNR hw hSz
    have hqw : (q : ℝ) ≤ w := hSz.2.1
    have hqo_le : (qo : ℝ) ≤ w := by
      have : qo ≤ q := by rw [hqe]; exact Nat.le_mul_of_pos_left _ (by positivity)
      exact le_trans (by exact_mod_cast this) hqw
    have hBq : w ^ s * qo ≤ 2 ^ B :=
      le_trans (mul_le_mul_of_nonneg_left hqo_le (by linarith)) hB
    have hβ : β ≤ 1 := hSz.2.2.2.2.1.le
    have hI2 := I2_bound hFL hC₇ hw hs χ hSz.2.2.1 hqe hqo (by omega) hBq hn (α := α) hβ hα hks
    rw [abs_of_pos hV0] at hI2
    -- `e ≤ B` and `q ≤ w`
    have heB : e ≤ B := by
      have h2e : ((2 ^ e : ℕ) : ℝ) ≤ 2 ^ B := by
        have : 2 ^ e ≤ q := by rw [hqe]; exact Nat.le_mul_of_pos_right _ (by have := hqo.pos; omega)
        calc ((2 ^ e : ℕ) : ℝ) ≤ q := by exact_mod_cast this
          _ ≤ w := hqw
          _ ≤ w ^ s * w := le_mul_of_one_le_left (by linarith) hws1
          _ ≤ 2 ^ B := hB
      push_cast at h2e
      exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2e
    have hqΔ : (q : ℝ) * DeltaGen n L kstar B e ≤ w * DeltaGen n L kstar B B :=
      mul_le_mul hqw (DeltaGen_mono heB) (DeltaGen_nonneg _ _ _ _ _) (by linarith)
    have hI2' : ‖D8TheoremRpoly6.I2 n w q χ β α‖ ≤ n * (C₇ * Real.exp (-s) * V) + 2 * w ^ s +
        w ^ s * (w * DeltaGen n L kstar B B) := by
      refine hI2.trans ?_
      have := mul_le_mul_of_nonneg_left hqΔ (by linarith : (0 : ℝ) ≤ w ^ s)
      linarith
    have hsplit : DigitSums.Sn n α - D5EveryGRH.Sodd n α =
        (DigitSums.Sn n α - ((2 / V : ℝ) : ℂ) * (I1 - D8TheoremRpoly6.I2 n w q χ β α)) +
          (((2 / V : ℝ) : ℂ) * I1 - D5EveryGRH.Sodd n α) -
            ((2 / V : ℝ) : ℂ) * D8TheoremRpoly6.I2 n w q χ β α := by ring
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    refine le_trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 hmain)) le_rfl) ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left hI2' (by positivity : (0 : ℝ) ≤ 2 / V)
    linarith
  · have h1 := lam_to_tildeW_none h6 h5 hL hn hwr hK ν δ hS
    rw [hR, D8TheoremRpoly6.SwC_none_eq hw] at h1
    have hsplit : DigitSums.Sn n α - D5EveryGRH.Sodd n α =
        (DigitSums.Sn n α - ((2 / V : ℝ) : ℂ) * I1) +
          (((2 / V : ℝ) : ℂ) * I1 - D5EveryGRH.Sodd n α) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    linarith

end DigitSums.D8TheoremRpoly11

#print axioms DigitSums.D8TheoremRpoly11.smallFreq_explicit
