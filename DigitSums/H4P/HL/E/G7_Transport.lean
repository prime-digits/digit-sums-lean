import DigitSums.H4P.HL.E.G7_Defs

/-!
# Node G7.2 (Duet E seat): transport of `NormSP` to a quadratic phase

`transport_of_morseMap : MorseMap → Transport` (OURS, no Input).

Given the Morse map `τ` (`ψ(τ(w)) = w²/2`), put `g(w) = f(τ(w)) τ'(w)`.
* change of variables (Mathlib `integral_image_eq_integral_abs_deriv_smul`, `s = ℝ`):
  `∫ f e^{-iaψ} = ∫_ℝ |τ'(w)| f(τ(w)) e^{-iaψ(τ(w))} dw = fresJ a g`;
* symbol bounds: `f ∘ τ` by Faà di Bruno (Mathlib `norm_iteratedFDeriv_comp_le`) on the compact
  `τ⁻¹[-9/10, 9] ⊆ [w₁, w₂]`, where the derivatives of `τ` are bounded by compactness, and zero
  elsewhere; then Leibniz (D's `SymB.mul_on`) for the factor `τ'`.
-/

open MeasureTheory Set Complex
open scoped Real Topology

namespace H4P.HL.E.G7

open H4P.HL.D.Case1

theorem transport_of_morseMap (hM : MorseMap) : Transport := by
  obtain ⟨τ, hτ, hmono, hτ0, hτ'0, hτ'pos, hψτ, hrange⟩ := hM
  obtain ⟨w₁, hw₁⟩ := hrange (show (-9 / 10 : ℝ) ∈ Icc (-9 / 10 : ℝ) 9 by
    constructor <;> norm_num)
  obtain ⟨w₂, hw₂⟩ := hrange (show (9 : ℝ) ∈ Icc (-9 / 10 : ℝ) 9 by constructor <;> norm_num)
  have hpre : τ ⁻¹' Icc (-9 / 10 : ℝ) 9 ⊆ Icc w₁ w₂ := by
    intro w hw
    refine ⟨hmono.le_iff_le.mp ?_, hmono.le_iff_le.mp ?_⟩
    · rw [hw₁]; exact hw.1
    · rw [hw₂]; exact hw.2
  -- the derivatives of `τ` on `[w₁, w₂]`
  have hbd : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ Icc w₁ w₂, |iteratedDeriv i τ w| ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hτ.continuous_iteratedDeriv i
        (by exact_mod_cast le_top : ((i : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuousOn)
    refine ⟨max M 0, le_max_right _ _, fun w hw => ?_⟩
    have := hM w hw
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  choose M hM0 hM using hbd
  have hτc : Continuous τ := hτ.continuous
  have hτd : ∀ w, HasDerivAt τ (deriv τ w) w := fun w =>
    ((hτ.differentiable (by simp)) w).hasDerivAt
  intro Cs hCs
  set D : ℕ → ℝ := fun n => 1 + ∑ i ∈ Finset.range (n + 1), M i with hDdef
  set Cf : ℕ → ℝ := fun n =>
    (n.factorial : ℝ) * (∑ i ∈ Finset.range (n + 1), Cs i) * D n ^ n with hCfdef
  set Cψ : ℕ → ℝ := fun j => M (j + 1) with hCψdef
  have hD1 : ∀ n, 1 ≤ D n := fun n => by
    simp only [hDdef]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (n + 1)) => hM0 k]
  have hCf : ∀ n, 0 ≤ Cf n := fun n => by
    simp only [hCfdef]
    have := hD1 n
    have : 0 ≤ ∑ i ∈ Finset.range (n + 1), Cs i := Finset.sum_nonneg fun k _ => hCs k
    positivity
  have hCψ : ∀ j, 0 ≤ Cψ j := fun j => hM0 (j + 1)
  refine ⟨fun j => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cf i * Cψ (j - i),
    fun j => Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCf i)) (hCψ _), ?_⟩
  intro V f hV hV1 hf hfs
  -- `f ∘ τ` is a symbol at scale `V`, supported in `[w₁, w₂]`
  have hF₁s : tsupport (fun w => f (τ w)) ⊆ Icc w₁ w₂ := by
    intro w hw
    have h1 : w ∈ τ ⁻¹' tsupport f := tsupport_comp_subset_preimage f hτc hw
    exact hpre (hfs h1)
  have hF₁ : SymB Cf 1 V (fun w => f (τ w)) := by
    refine ⟨hf.1.comp hτ, fun n x => ?_⟩
    have hnn : 0 ≤ Cf n * 1 / V ^ n := by
      have := hCf n
      positivity
    by_cases hx : x ∈ Icc w₁ w₂
    · rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hC : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i f (τ x)‖ ≤
          (∑ k ∈ Finset.range (n + 1), Cs k) / V ^ n := by
        intro i hi
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        refine (hf.2 i (τ x)).trans ?_
        rw [mul_one]
        exact div_le_div₀ (Finset.sum_nonneg fun k _ => hCs k)
          (Finset.single_le_sum (fun k _ => hCs k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
          (pow_pos hV _) (pow_le_pow_of_le_one hV.le hV1 hi)
      have hDb : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i τ x‖ ≤ D n ^ i := by
        intro i hi1 hi
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
        refine (hM i x hx).trans ?_
        have h1 : M i ≤ D n := by
          have := Finset.single_le_sum (fun k (_ : k ∈ Finset.range (n + 1)) => hM0 k)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
          simp only [hDdef]
          linarith
        calc M i ≤ D n := h1
          _ = D n ^ 1 := (pow_one _).symm
          _ ≤ D n ^ i := pow_le_pow_right₀ (hD1 n) hi1
      have := norm_iteratedFDeriv_comp_le hf.1 hτ
        (by exact_mod_cast le_top : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) x hC hDb
      refine this.trans (le_of_eq ?_)
      simp only [hCfdef]
      ring
    · have hx' : x ∉ tsupport (fun w => f (τ w)) := fun h => hx (hF₁s h)
      have h0 := (notMem_tsupport_iff_eventuallyEq).mp hx'
      rw [h0.iteratedDeriv_eq n]
      show ‖iteratedDeriv n (fun _ : ℝ => (0 : ℂ)) x‖ ≤ _
      rw [iteratedDeriv_const]
      split_ifs <;> simpa using hnn
  -- the factor `τ'`
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv τ) := by simpa using hτ.iterate_deriv 1
  have hψc : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => ((deriv τ w : ℝ) : ℂ)) univ :=
    (ofRealCLM.contDiff.comp hd).contDiffOn
  have hψb : ∀ j, ∀ x ∈ Icc w₁ w₂,
      ‖iteratedDeriv j (fun w => ((deriv τ w : ℝ) : ℂ)) x‖ ≤ Cψ j * 1 / V ^ j := by
    intro j x hx
    have h2 : M (j + 1) ≤ M (j + 1) * 1 / V ^ j := by
      rw [mul_one, le_div_iff₀ (pow_pos hV _)]
      exact mul_le_of_le_one_right (hM0 _) (pow_le_one₀ hV.le hV1)
    refine (norm_iteratedDeriv_ofReal_le j hd.contDiffAt).trans ?_
    rw [← iteratedDeriv_succ']
    exact (hM (j + 1) x hx).trans h2
  have hg := hF₁.mul_on hF₁s isOpen_univ (subset_univ _) hψc hψb hCf hCψ zero_le_one
    zero_le_one hV
  rw [mul_one] at hg
  refine ⟨(fun w => f (τ w)) * fun w => ((deriv τ w : ℝ) : ℂ), hg, ?_, ?_, ?_⟩
  · -- compact support
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_mul_subset_left).trans hF₁s)
  · simp [hτ0, hτ'0]
  · intro a
    set F : ℝ → ℂ := fun t => f t * exp (-(((a * psiSP t : ℝ) : ℂ) * I)) with hFdef
    have hF0 : ∀ t, t ∉ Icc (-9 / 10 : ℝ) 9 → F t = 0 := by
      intro t ht
      simp only [hFdef]
      rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hfs h)), zero_mul]
    have h1 : (∫ t in (-19 / 20 : ℝ)..10, F t) = ∫ t, F t := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hF0 t fun h => ht ?_
      exact ⟨by linarith [h.1], h.2.trans (by norm_num)⟩
    have h2 : (∫ t, F t) = ∫ t in τ '' univ, F t := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hF0 t fun h => ht ?_).symm
      rw [image_univ]
      exact hrange h
    have h3 := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun w _ => (hτd w).hasDerivWithinAt) (fun x _ y _ hxy => hmono.injective hxy) F
    rw [Measure.restrict_univ] at h3
    show (∫ t in (-19 / 20 : ℝ)..10, F t) = _
    rw [h1, h2, h3]
    unfold fresJ fresC qE
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [hFdef, Pi.mul_apply, Complex.real_smul, abs_of_pos (hτ'pos w), hψτ w]
    rw [show -(((a * (w ^ 2 / 2) : ℝ) : ℂ) * I) = -((a : ℂ) * I * ((w ^ 2 / 2 : ℝ) : ℂ)) by
      push_cast; ring]
    ring

end H4P.HL.E.G7

#print axioms H4P.HL.E.G7.transport_of_morseMap
