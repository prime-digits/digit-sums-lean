import DigitSums.H4P.HL.D.G7_Stationary

/-!
# Node G7 (Duet E seat): `NormSP` — sub-node statements and the rescaling assembly

Paper: `H4-final-v7.3.tex` l.200–205 (v7.1 l.228–237): the stationary-phase evaluation of
`𝓜_{w,ξ}(1/2 + iγ)` (the paper cites BKY13 Prop. 8.2, which is NOT an accepted Input; here the
estimate is proved from scratch, modulo the open node `MorseMap` below).
Consumer: `D/G7_Stationary.lean`, `g7_of_normSP : NormSP → G7_StationaryPhase` (D, l.237).

## Route (cheaper than a full Morse–Faà-di-Bruno–Fresnel chain with explicit constants)

`NormSP` (D, l.47) asks for `∫_{-19/20}^{10} h(t)(1+t)^{-1/2} e^{-iaψ(t)} dt
= e(∓1/8)(2π/|a|)^{1/2} h(0) + O(V^{-2}|a|^{-3/2})` for `h` a symbol at scale `V ≤ 1`,
`|a| ≥ 1`, `V²|a| ≥ c₀`. The consumer `G9` uses the main term (`statMain`), so a mere upper bound
is not enough. The plan:

* `Transport` (G7.2): with `f = h·(1+t)^{-1/2}` (D's `hg_symB`) and a Morse map `τ`
  (`ψ(τ(w)) = w²/2`, the open node `MorseMap`, G7.1), the substitution `t = τ(w)` turns the
  integral into `fresJ a g = ∫_ℝ g(w) e^{-iaw²/2} dw` with `g = (f∘τ)·τ'` again a symbol at
  scale `V` (Faà di Bruno: Mathlib's `norm_iteratedFDeriv_comp_le`), compactly supported,
  `g(0) = f(0) = h(0)`. Proved in `G7_Transport.lean` from `MorseMap`.
* `FresnelSF` (G7.3): the scale-free quadratic stationary phase
  `fresJ A γ = e(∓1/8)(2π/|A|)^{1/2} γ(0) + O(|A|^{-3/2})` for `γ` a symbol at scale `1`, with
  compact support of ANY size and `|A| ≥ c₀`, the constant depending only on the symbol
  constants and `c₀`. Proved in `G7_Fres*.lean` (near/far split; no Input).
* `normSP_of_transport_fresnelSF` (this file): the rescaling `w = V s`, `A = aV²`:
  `fresJ a g = V · fresJ (aV²) (g(V·))`, and `V·|A|^{-3/2} = V^{-2}|a|^{-3/2}`.

The far part needs the decay `|((γ/s)'/s)'| ≪ s^{-2}` (two integrations by parts against
`e^{-iAs²/2}`, whose derivative is `-iAs·e^{…}`); a crude length bound (D's `nonstat`) would lose a
factor `V^{-1}` after rescaling, which is why the far part is redone here with weights.
-/

open MeasureTheory Set Complex
open scoped Real

namespace H4P.HL.E.G7

open H4P.HL.D.Case1

/-! ### Quadratic Fresnel integrals -/

/-- The quadratic phase factor `e^{-b s²/2}` (`b ∈ ℂ`; `b = iA` is the Fresnel case). -/
noncomputable def qE (b : ℂ) (s : ℝ) : ℂ := exp (-(b * ((s ^ 2 / 2 : ℝ) : ℂ)))

/-- `∫_ℝ g(s) e^{-b s²/2} ds`. -/
noncomputable def fresC (b : ℂ) (g : ℝ → ℂ) : ℂ := ∫ s : ℝ, g s * qE b s

/-- The Fresnel integral `∫_ℝ g(s) e^{-iA s²/2} ds`. -/
noncomputable def fresJ (A : ℝ) (g : ℝ → ℂ) : ℂ := fresC ((A : ℂ) * I) g

/-! ### Sub-node statements -/

/-- **Node G7.1 (OPEN; pure real analysis, no estimate, no Input): the Morse map of `ψ`.**
A smooth increasing `τ : ℝ → ℝ` with `ψ(τ(w)) = w²/2`, `τ(0) = 0`, `τ'(0) = 1`, `τ' > 0`, whose
range contains `[-9/10, 9]`. (Construction: `u(t) = t·(2q(t))^{1/2}`,
`q(t) = ∫₀¹ (1-r)(1+rt)^{-2} dr = ψ(t)/t²`, is a smooth increasing bijection `(-1,∞) → ℝ` with
`u'(0) = 1`, and `τ = u⁻¹`.) -/
def MorseMap : Prop :=
  ∃ τ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) τ ∧ StrictMono τ ∧ τ 0 = 0 ∧ deriv τ 0 = 1 ∧
    (∀ w, 0 < deriv τ w) ∧ (∀ w, psiSP (τ w) = w ^ 2 / 2) ∧ Icc (-9 / 10 : ℝ) 9 ⊆ range τ

/-- **Node G7.2: transport to a quadratic phase.** A symbol `f` at scale `V ≤ 1` supported in
`[-9/10, 9]` has `∫_{-19/20}^{10} f e^{-iaψ} = fresJ a g` for a symbol `g` at scale `V`
(constants depending only on those of `f`), compactly supported, with `g(0) = f(0)`. -/
def Transport : Prop :=
  ∀ Cs : ℕ → ℝ, (∀ j, 0 ≤ Cs j) → ∃ Cs' : ℕ → ℝ, (∀ j, 0 ≤ Cs' j) ∧
    ∀ (V : ℝ) (f : ℝ → ℂ), 0 < V → V ≤ 1 → SymB Cs 1 V f → tsupport f ⊆ Icc (-9 / 10) 9 →
      ∃ g : ℝ → ℂ, SymB Cs' 1 V g ∧ HasCompactSupport g ∧ g 0 = f 0 ∧
        ∀ a : ℝ, (∫ t in (-19 / 20 : ℝ)..10, f t * exp (-(((a * psiSP t : ℝ) : ℂ) * I))) =
          fresJ a g

/-- **Node G7.3: scale-free quadratic stationary phase.** For a symbol `γ` at scale `1` with
compact support (of any size) and `|A| ≥ c₀`:
`|fresJ A γ - e(∓1/8)(2π/|A|)^{1/2} γ(0)| ≤ K |A|^{-3/2}`, `K = K(C_•, c₀)`. -/
def FresnelSF : Prop :=
  ∀ Cs : ℕ → ℝ, (∀ j, 0 ≤ Cs j) → ∀ c0 : ℝ, 0 < c0 → ∃ K : ℝ,
    ∀ (A : ℝ) (γ : ℝ → ℂ), c0 ≤ |A| → SymB Cs 1 1 γ → HasCompactSupport γ →
      ‖fresJ A γ - cSP A * ((Real.sqrt (2 * π / |A|) : ℝ) : ℂ) * γ 0‖ ≤
        K / (|A| * Real.sqrt |A|)

/-! ### The rescaling assembly (G7.4) -/

theorem cSP_mul_sq (a : ℝ) {V : ℝ} (hV : 0 < V) : cSP (a * V ^ 2) = cSP a := by
  unfold cSP
  have hV2 : 0 < V ^ 2 := pow_pos hV 2
  by_cases ha : 0 < a
  · simp [ha, mul_pos ha hV2]
  · have h1 : a * V ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp ha) hV2.le
    simp [ha, not_lt.mpr h1]

/-- `fresJ a g = V · fresJ (aV²) (g(V·))` (substitution `w = V s`). -/
theorem fresJ_rescale (a : ℝ) {V : ℝ} (hV : 0 < V) (g : ℝ → ℂ) :
    fresJ a g = (V : ℂ) * fresJ (a * V ^ 2) (fun s => g (V * s)) := by
  unfold fresJ fresC qE
  have h := MeasureTheory.Measure.integral_comp_mul_left
    (fun u : ℝ => g u * exp (-((a : ℂ) * I * ((u ^ 2 / 2 : ℝ) : ℂ)))) V
  have e : (fun s : ℝ => g (V * s) * exp (-(((a * V ^ 2 : ℝ) : ℂ) * I * ((s ^ 2 / 2 : ℝ) : ℂ)))) =
      fun s => g (V * s) * exp (-((a : ℂ) * I * (((V * s) ^ 2 / 2 : ℝ) : ℂ))) := by
    funext s
    rw [show ((a * V ^ 2 : ℝ) : ℂ) * I * ((s ^ 2 / 2 : ℝ) : ℂ) =
      (a : ℂ) * I * (((V * s) ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring]
  rw [e, h, abs_inv, abs_of_pos hV, Complex.real_smul, ← mul_assoc, ← ofReal_mul,
    mul_inv_cancel₀ hV.ne', ofReal_one, one_mul]

/-- Rescaling a symbol at scale `V` to scale `1`. -/
theorem symB_rescale {Cs : ℕ → ℝ} {V : ℝ} (hV : 0 < V) {g : ℝ → ℂ} (hg : SymB Cs 1 V g) :
    SymB Cs 1 1 (fun s => g (V * s)) := by
  refine ⟨hg.1.comp (contDiff_const.mul contDiff_id), fun j x => ?_⟩
  have e := congrFun (iteratedDeriv_comp_const_smul
    (hg.1.of_le (by exact_mod_cast le_top : ((j : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))
    V) x
  have hV0 : V ≠ 0 := hV.ne'
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hV _), one_pow, div_one]
  have hb := hg.2 j (V * x)
  calc V ^ j * ‖iteratedDeriv j g (V * x)‖ ≤ V ^ j * (Cs j * 1 / V ^ j) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg hV.le _)
    _ = Cs j * 1 := by field_simp

/-- **`NormSP` from `Transport` and `FresnelSF` (G7.4, OURS).** -/
theorem normSP_of_transport_fresnelSF (hT : Transport) (hF : FresnelSF) : NormSP := by
  intro Cs hCs c0 hc0
  obtain ⟨Cs', hCs', hTr⟩ :=
    hT (fun j => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cs i * Cg (j - i))
      (fun j => Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCs i)) (Cg_nonneg _))
  obtain ⟨K, hK⟩ := hF Cs' hCs' c0 hc0
  refine ⟨K, fun V a h hV hV1 ha hc hh hs => ?_⟩
  have hf := hg_symB hCs hV hV1 hh hs
  rw [mul_one] at hf
  set f : ℝ → ℂ := h * fun t => ((((1 + t) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) with hfdef
  have hfs : tsupport f ⊆ Icc (-9 / 10) 9 := (tsupport_mul_subset_left).trans hs
  obtain ⟨g, hg, hgc, hg0, hgJ⟩ := hTr V f hV hV1 hf hfs
  have hint : (∫ t in (-19 / 20 : ℝ)..10, h t * ((((1 + t) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) *
      exp (-(((a * psiSP t : ℝ) : ℂ) * I))) = fresJ a g := hgJ a
  have ha0 : 0 < |a| := by linarith
  have hh0 : h 0 = g 0 := by rw [hg0, hfdef]; simp
  rw [hint, fresJ_rescale a hV g]
  have hcs : cSP (a * V ^ 2) = cSP a := cSP_mul_sq a hV
  have hAabs : |a * V ^ 2| = |a| * V ^ 2 := by rw [abs_mul, abs_of_pos (pow_pos hV 2)]
  have hcA : c0 ≤ |a * V ^ 2| := by rw [hAabs]; linarith
  have hγ := symB_rescale hV hg
  have hγc : HasCompactSupport (fun s => g (V * s)) := by
    have := hgc.comp_smul hV.ne'
    simpa only [smul_eq_mul] using this
  have key := hK (a * V ^ 2) (fun s => g (V * s)) hcA hγ hγc
  simp only [mul_zero] at key
  have hsq : V * Real.sqrt (2 * π / |a * V ^ 2|) = Real.sqrt (2 * π / |a|) := by
    rw [hAabs, show 2 * π / (|a| * V ^ 2) = (2 * π / |a|) / V ^ 2 by field_simp,
      Real.sqrt_div' _ (pow_nonneg hV.le 2), Real.sqrt_sq hV.le]
    field_simp
  have hdiff : (V : ℂ) * fresJ (a * V ^ 2) (fun s => g (V * s)) -
      cSP a * ((Real.sqrt (2 * π / |a|) : ℝ) : ℂ) * h 0 =
      (V : ℂ) * (fresJ (a * V ^ 2) (fun s => g (V * s)) -
        cSP (a * V ^ 2) * ((Real.sqrt (2 * π / |a * V ^ 2|) : ℝ) : ℂ) * g 0) := by
    rw [hcs, hh0, ← hsq, ofReal_mul]
    ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV]
  have hsa : Real.sqrt |a * V ^ 2| = Real.sqrt |a| * V := by
    rw [hAabs, Real.sqrt_mul (abs_nonneg a), Real.sqrt_sq hV.le]
  have hsa0 : 0 < Real.sqrt |a| := Real.sqrt_pos.mpr ha0
  calc V * ‖_‖ ≤ V * (K / (|a * V ^ 2| * Real.sqrt |a * V ^ 2|)) :=
        mul_le_mul_of_nonneg_left key hV.le
    _ = K / (V ^ 2 * |a| * Real.sqrt |a|) := by
        rw [hsa, hAabs]
        field_simp

end H4P.HL.E.G7

#print axioms H4P.HL.E.G7.normSP_of_transport_fresnelSF
