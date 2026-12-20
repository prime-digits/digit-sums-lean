import Mathlib
import DigitSums.H1.App1219.RealQuadStage2
import DigitSums.H1.D1220.RQSpec

/-!
# D1220 — Stage-2 pigeonhole bridge (reuses `RealQuadStage2.stage2_explicit_lift_construction`)
A pointwise carry-decoupled lift (the Stage-2 interface) gives 1-bounded pair functions with
`‖E 1_I (Λ−Λ_S) e(G)‖ − δ E|f| ≤ 8 (1+2(1+log 8·2^n)) W_res ‖boxAvg‖`, i.e. the conclusion shape of
`N_passes`.
-/

noncomputable section
namespace DigitSums.H1.D1220.RQ
open scoped BigOperators Matrix Classical
open Real Complex
open DigitSums.H1.Spec DigitSums.H1.SpecHeadline DigitSums.H1.V36a.Item6

lemma gRQ_zero (exc : ℕ → Option ((ℕ → ℂ) × ℝ)) (n : ℕ) : gRQ exc n 0 = 0 := by
  unfold gRQ siegelCorrectedModel
  rcases exc n with _ | ⟨χ, σ⟩
  · simp [vonMangoldtC, WQ0, roughSieveWeight]
  · simp [vonMangoldtC]

/-- Box-sum with pair functions on `ℋ = ℤ/(8·2^n)ℤ`. -/
def boxAvg (n : ℕ) (f : ℕ → ℂ) (F₁ F₂ F₃ : ℕ → ℕ → ℂ) : ℂ :=
  (1 / ((8 * 2 ^ n : ℕ) : ℂ) ^ 3) *
    ∑ y₁ ∈ Finset.range (8 * 2 ^ n), ∑ y₂ ∈ Finset.range (8 * 2 ^ n),
      ∑ y₃ ∈ Finset.range (8 * 2 ^ n),
        f ((y₁ + y₂ + y₃) % (8 * 2 ^ n)) * F₁ y₂ y₃ * F₂ y₁ y₃ * F₃ y₁ y₂


/-- Pigeonhole over a lifted expansion. -/
theorem pigeon_box {κ : Type*} (n : ℕ) (f : ℕ → ℂ) (I : Finset κ) (c : κ → ℂ)
    (G₁ G₂ G₃ : κ → ℕ → ℕ → ℂ) (X : ℂ) (D Mass : ℝ)
    (hmass : ∑ p ∈ I, ‖c p‖ ≤ Mass)
    (hG₁ : ∀ p ∈ I, ∀ u v, ‖G₁ p u v‖ ≤ 1) (hG₂ : ∀ p ∈ I, ∀ u v, ‖G₂ p u v‖ ≤ 1)
    (hG₃ : ∀ p ∈ I, ∀ u v, ‖G₃ p u v‖ ≤ 1)
    (happ : ‖X - ∑ p ∈ I, c p * (8 * boxAvg n f (G₁ p) (G₂ p) (G₃ p))‖ ≤ D) :
    ∃ F₁ F₂ F₃ : ℕ → ℕ → ℂ,
      (∀ u v, ‖F₁ u v‖ ≤ 1) ∧ (∀ u v, ‖F₂ u v‖ ≤ 1) ∧ (∀ u v, ‖F₃ u v‖ ≤ 1) ∧
      ‖X‖ - D ≤ 8 * Mass * ‖boxAvg n f F₁ F₂ F₃‖ := by
  have htri : ‖X‖ ≤ ‖∑ p ∈ I, c p * (8 * boxAvg n f (G₁ p) (G₂ p) (G₃ p))‖ + D := by
    have := norm_sub_norm_le X (∑ p ∈ I, c p * (8 * boxAvg n f (G₁ p) (G₂ p) (G₃ p)))
    linarith
  rcases I.eq_empty_or_nonempty with hI | hI
  · refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => by simp, fun _ _ => by simp,
      fun _ _ => by simp, ?_⟩
    rw [hI, Finset.sum_empty, norm_zero] at htri
    have : 0 ≤ 8 * Mass * ‖boxAvg n f (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)‖ := by
      have hM : 0 ≤ Mass := le_trans (by rw [hI]; simp) hmass
      positivity
    linarith
  · obtain ⟨p₀, hp₀, hmax⟩ := I.exists_max_image (fun p => ‖boxAvg n f (G₁ p) (G₂ p) (G₃ p)‖) hI
    refine ⟨G₁ p₀, G₂ p₀, G₃ p₀, hG₁ p₀ hp₀, hG₂ p₀ hp₀, hG₃ p₀ hp₀, ?_⟩
    have hsum : ‖∑ p ∈ I, c p * (8 * boxAvg n f (G₁ p) (G₂ p) (G₃ p))‖ ≤
        8 * Mass * ‖boxAvg n f (G₁ p₀) (G₂ p₀) (G₃ p₀)‖ := by
      refine le_trans (norm_sum_le _ _) ?_
      calc ∑ p ∈ I, ‖c p * (8 * boxAvg n f (G₁ p) (G₂ p) (G₃ p))‖
          ≤ ∑ p ∈ I, ‖c p‖ * (8 * ‖boxAvg n f (G₁ p₀) (G₂ p₀) (G₃ p₀)‖) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [norm_mul, norm_mul]
            have h8 : ‖(8 : ℂ)‖ = 8 := by norm_num
            rw [h8]
            exact mul_le_mul_of_nonneg_left (by linarith [hmax p hp]) (norm_nonneg _)
        _ = (∑ p ∈ I, ‖c p‖) * (8 * ‖boxAvg n f (G₁ p₀) (G₂ p₀) (G₃ p₀)‖) := by
            rw [Finset.sum_mul]
        _ ≤ Mass * (8 * ‖boxAvg n f (G₁ p₀) (G₂ p₀) (G₃ p₀)‖) :=
            mul_le_mul_of_nonneg_right hmass (by positivity)
        _ = 8 * Mass * ‖boxAvg n f (G₁ p₀) (G₂ p₀) (G₃ p₀)‖ := by ring
    linarith

/-- **Stage-2 pigeonhole (reuses `RealQuadStage2.stage2_explicit_lift_construction`).**
A pointwise carry-decoupled lift of `e(G)` of mass `W_res` and error `δ` yields 1-bounded pair
functions with `‖E 1_I (Λ−Λ_S) e(G)‖ − δ·E|f| ≤ 8 (1+2(1+log 8·2^n)) W_res ‖boxAvg‖`. -/
theorem stage2_pigeonhole {ι : Type*} (exc : ℕ → Option ((ℕ → ℂ) × ℝ))
    (n L U : ℕ) (hn : 1 ≤ n) (hLU : L ≤ U) (hU : U ≤ 2 ^ n)
    (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (J : Finset ι) (w : ι → ℂ) (W_res : ℝ) (hw_mass : ∑ j ∈ J, ‖w j‖ ≤ W_res)
    (P₁ P₂ P₃ : ι → ℕ → ℕ → ℂ)
    (hP₁ : ∀ j ∈ J, ∀ u v, ‖P₁ j u v‖ ≤ 1)
    (hP₂ : ∀ j ∈ J, ∀ u v, ‖P₂ j u v‖ ≤ 1)
    (hP₃ : ∀ j ∈ J, ∀ u v, ‖P₃ j u v‖ ≤ 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hpt : ∀ y₁ ∈ Finset.range (8 * 2 ^ n), ∀ y₂ ∈ Finset.range (8 * 2 ^ n),
      ∀ y₃ ∈ Finset.range (8 * 2 ^ n),
      let x := (y₁ + y₂ + y₃) % (8 * 2 ^ n)
      1 ≤ x → x < 2 ^ n →
      let s : Fin n → ℝ := fun i => bitVec n y₁ i + bitVec n y₂ i + bitVec n y₃ i
      ‖e (quadDigitPhase a l A x) -
        e ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j' : Fin n, RealQuadStage2.symMat A i j' * s i * s j') *
          ∑ j ∈ J, w j * (P₁ j y₂ y₃ * P₂ j y₁ y₃ * P₃ j y₁ y₂)‖ ≤ δ) :
    ∃ F₁ F₂ F₃ : ℕ → ℕ → ℂ,
      (∀ u v, ‖F₁ u v‖ ≤ 1) ∧ (∀ u v, ‖F₂ u v‖ ≤ 1) ∧ (∀ u v, ‖F₃ u v‖ ≤ 1) ∧
      ‖intervalExpAvg n L U (gRQ exc n) a l A‖ -
          δ * ((1 / ((2 ^ n : ℕ) : ℝ)) * ∑ x ∈ Finset.range (2 ^ n), ‖fRQ exc n x‖) ≤
        8 * ((1 + 2 * (1 + Real.log ((8 * 2 ^ n : ℕ) : ℝ))) * W_res) *
          ‖boxAvg n (fRQ exc n) F₁ F₂ F₃‖ := by
  obtain ⟨hmass, hG₁, hG₂, hG₃, happ⟩ :=
    RealQuadStage2.stage2_explicit_lift_construction n L U hn hLU hU (gRQ exc n) a l A J w W_res
      hw_mass P₁ P₂ P₃ hP₁ hP₂ hP₃ δ hδ hpt
  simp only [gRQ_zero, zero_mul, mul_zero, ite_self, sub_zero] at happ
  exact pigeon_box n (fRQ exc n) _ _ _ _ _ _ _ _ hmass hG₁ hG₂ hG₃ happ

end DigitSums.H1.D1220.RQ

#print axioms DigitSums.H1.D1220.RQ.gRQ_zero
#print axioms DigitSums.H1.D1220.RQ.pigeon_box
#print axioms DigitSums.H1.D1220.RQ.stage2_pigeonhole
