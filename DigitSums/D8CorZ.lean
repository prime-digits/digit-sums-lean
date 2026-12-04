import Mathlib
import DigitSums.D5SmallFreq
import DigitSums.D8Interfaces

/-!
# D8 Corollary Z (`cor:wgZ`) from D5's Proposition F, hence from input P2 alone

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
Section 3, Subsection `sec:wgZ`, Corollary `cor:wgZ`: for `L ≥ L₀(K)` and every
`n ∈ [2^{L-1}, 2^L)`, `Re ∫_{-η}^{η} S_n(α) dα ≥ 0.11 n/√L`, `η = K √(ln L / L)`
(`D8Interfaces.CorZ`, used verbatim).

The paper deduces Corollary Z from Theorem Z (which rests on Matthiesen–Teräväinen–Wang
Proposition 4.6 at a level below its proved range, the fundamental lemma of the sieve and the
Siegel-zero analysis). This file takes a different route, through results the project has
already Lean-checked: Proposition F of D5 (`D5TheoremG.PropF`, (F1)–(F4) for every `K₂ > 0`),
which `D5SmallFreq.propF_of_Vinogradov` derives from input P2 (Vinogradov's estimate in
Davenport's form, `PublishedInputs.VinogradovDavenport`) alone. On `[-η, η]`, (F2) and (F3) give
`|S_n(α) - ψ(n-1) Φ_n(α)| ≤ ε`, (F1) gives `Φ_n ≥ 0` and `∫ Φ_n ≥ 1/(2π√ℓ)`, (F4) bounds
`2ηε` and gives `ψ(n-1) ≥ 0.9 (n-1)`; the result is `Re ∫ S_n ≥ (0.9(1/(2π) - 1/100) - 0.01) n/√L`
up to `O(1/√L)`, which is above `0.11 n/√L`. This is the same argument as the "Near 0" step of D5's
Theorem G (`D5TheoremG.near_zero`), without the weight `1 + cos 2πα`.

Main results:
* `corZ_of_PropF : D5TheoremG.PropF C₂ → D8Interfaces.CorZ`;
* `corZ_of_Vinogradov : PublishedInputs.VinogradovDavenport → D8Interfaces.CorZ`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8CorZ

open Finset Real ArithmeticFunction Chebyshev Filter

/-- The two definitions of `S_n` agree (`D8Coverage.Sn` sums over `[1, n)`, `DigitSums.Sn`
over `[0, n)`; the term `u = 0` vanishes since `Λ(0) = 0`). -/
theorem Sn_eq (n : ℕ) (α : ℝ) : D8Coverage.Sn n α = DigitSums.Sn n α := by
  unfold D8Coverage.Sn DigitSums.Sn
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [show range n = insert 0 (Ico 1 n) by
      ext u; simp only [mem_range, mem_insert, mem_Ico]; omega,
    sum_insert (by simp)]
  rw [ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, zero_add]
  refine sum_congr rfl fun u _ => ?_
  simp only [ee]
  congr 2; push_cast; ring

/-- **Near 0 without the weight**, for any `K > 0` (the "Near 0" computation of D5's Theorem G):
`∫_{-η}^{η} Re S_n ≥ ψ(n-1)/(2π√L) - ψ(n-1)/(100√L) - 2^L/(200√L)`. -/
theorem near_zero_K {C₂ K : ℝ} {L n : ℕ} (hF1 : D5TheoremG.F1 K L) (hF2 : D5TheoremG.F2 K L)
    (hF3 : D5TheoremG.F3 C₂ K L) (hF4 : D5TheoremG.F4 C₂ K L) (hn : n ≤ 2 ^ L)
    (hη0 : 0 ≤ D5TheoremG.eta K L)
    (hell : 1 ≤ D5TheoremG.ell L) :
    ψ ((n : ℝ) - 1) / (2 * π * Real.sqrt L) - ψ ((n : ℝ) - 1) / (100 * Real.sqrt L) -
        (2 : ℝ) ^ L / (200 * Real.sqrt L) ≤
      ∫ α in (-D5TheoremG.eta K L)..(D5TheoremG.eta K L), (DigitSums.Sn n α).re := by
  open D5TheoremG in
  set η := eta K L with hηdef
  set ψ₀ := ψ ((n : ℝ) - 1) with hψ₀
  set A' := 4 * ((L : ℝ) ^ 3)⁻¹ + 12 * (Kpar K L : ℝ) ^ 2 * Zpar K L ^ (2 * Kpar K L) *
    (2 : ℝ) ^ (-(mu L : ℝ) / 4) with hA'
  set B' := 12 * (Kpar K L : ℝ) ^ 2 * Zpar K L ^ (2 * Kpar K L) * B1 C₂ L with hB'
  set e := 8 * π * η * mu L * ψ₀ + (A' * ψ₀ + B') with he
  have hψ0 : 0 ≤ ψ₀ := Chebyshev.psi_nonneg _
  have hpt : ∀ α ∈ Set.Icc (-η) η, ψ₀ * (Phi L n α).re - e ≤ (DigitSums.Sn n α).re := by
    intro α hα
    have hαη : |α| ≤ η := abs_le.mpr hα
    have h2 := hF2 α hαη n hn
    rw [NN_eq_Sn] at h2
    have h3 := hF3 α hαη n hn
    have hE : ‖DigitSums.Sn n α - (ψ₀ : ℂ) * Phi L n α‖ ≤ e := by
      calc ‖DigitSums.Sn n α - (ψ₀ : ℂ) * Phi L n α‖
          = ‖(DigitSums.Sn n α - NI L n α) + (NI L n α - (ψ₀ : ℂ) * Phi L n α)‖ := by ring_nf
        _ ≤ ‖DigitSums.Sn n α - NI L n α‖ + ‖NI L n α - (ψ₀ : ℂ) * Phi L n α‖ := norm_add_le _ _
        _ ≤ e := add_le_add h2 h3
    have hre : (DigitSums.Sn n α).re =
        ψ₀ * (Phi L n α).re + (DigitSums.Sn n α - (ψ₀ : ℂ) * Phi L n α).re := by
      rw [Complex.sub_re, Complex.re_ofReal_mul]; ring
    have hEre : -e ≤ (DigitSums.Sn n α - (ψ₀ : ℂ) * Phi L n α).re := by
      linarith [neg_abs_le (DigitSums.Sn n α - (ψ₀ : ℂ) * Phi L n α).re,
        Complex.abs_re_le_norm (DigitSums.Sn n α - (ψ₀ : ℂ) * Phi L n α)]
    rw [hre]; linarith
  have hc1 : Continuous fun α => ψ₀ * (Phi L n α).re := (continuous_Phi_re L n).const_mul ψ₀
  have hc2 : Continuous fun α => ψ₀ * (Phi L n α).re - e := hc1.sub continuous_const
  have hcS : Continuous fun α => (DigitSums.Sn n α).re :=
    Complex.continuous_re.comp (continuous_Sn n)
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (by linarith : -η ≤ η) (hc2.intervalIntegrable (-η) η) (hcS.intervalIntegrable (-η) η) hpt
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable (-η) η) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hF1i := (hF1 n).2.2
  have hLpos : (1 : ℝ) ≤ L := by
    have : 1 ≤ L := le_trans hell (Nat.sub_le _ _); exact_mod_cast this
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have hellr : (1 : ℝ) ≤ ell L := by exact_mod_cast hell
  have hellL : Real.sqrt (ell L) ≤ Real.sqrt L :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le L (2 * mu L))
  have hsqell : 0 < Real.sqrt (ell L) := Real.sqrt_pos.mpr (by linarith)
  have hmain : ψ₀ / (2 * π * Real.sqrt L) ≤ ψ₀ * ∫ γ in (-η)..η, (Phi L n γ).re := by
    have : 1 / (2 * π * Real.sqrt L) ≤ 1 / (2 * π * Real.sqrt (ell L)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.pi_pos])
    calc ψ₀ / (2 * π * Real.sqrt L) = ψ₀ * (1 / (2 * π * Real.sqrt L)) := by ring
      _ ≤ ψ₀ * ∫ γ in (-η)..η, (Phi L n γ).re :=
        mul_le_mul_of_nonneg_left (this.trans hF1i) hψ0
  obtain ⟨hE1, hE4, -⟩ := hF4
  have herr : (η - -η) * e ≤ ψ₀ / (100 * Real.sqrt L) + (2 : ℝ) ^ L / (200 * Real.sqrt L) := by
    have k1 : (16 * π * η ^ 2 * mu L + 2 * η * A') * ψ₀ ≤ ψ₀ / (100 * Real.sqrt L) := by
      calc (16 * π * η ^ 2 * mu L + 2 * η * A') * ψ₀ ≤ 1 / (100 * Real.sqrt L) * ψ₀ :=
            mul_le_mul_of_nonneg_right hE1 hψ0
        _ = ψ₀ / (100 * Real.sqrt L) := by ring
    have k2 : 2 * η * B' ≤ (2 : ℝ) ^ L / (200 * Real.sqrt L) := by
      have : 2 * η * B' = (72 * C₂ * η * (Kpar K L : ℝ) ^ 2 * Zpar K L ^ (2 * Kpar K L) *
          (L : ℝ) ^ 4 * (2 : ℝ) ^ (-(mu L : ℝ) / 8)) * 2 ^ L := by
        rw [hB']; unfold B1; ring
      rw [this]
      calc _ ≤ 1 / (200 * Real.sqrt L) * 2 ^ L := mul_le_mul_of_nonneg_right hE4 (by positivity)
        _ = (2 : ℝ) ^ L / (200 * Real.sqrt L) := by ring
    have : (η - -η) * e = (16 * π * η ^ 2 * mu L + 2 * η * A') * ψ₀ + 2 * η * B' := by
      rw [he]; ring
    rw [this]; linarith
  linarith

/-- **Corollary Z (`cor:wgZ`) from Proposition F.** Paper: D8 §3 (`sec:wgZ`), Corollary
`cor:wgZ` (label cor:wgZ), statement `D8Interfaces.CorZ` verbatim. Hypothesis: D5's
Proposition F (`D5TheoremG.PropF C₂`, (F1)–(F4) for every `K₂ > 0`), used at `K₂ = K`.
Covered: the full statement, for every `K > 0`. Not the paper's proof (which goes through
Theorem Z); Theorem Z is not used. -/
theorem corZ_of_PropF {C₂ : ℝ} (hF : D5TheoremG.PropF C₂) : D8Interfaces.CorZ := by
  intro K hK
  obtain ⟨L₁, hL₁⟩ := hF K hK
  have hK2 : 0 < 1 / (16 * K ^ 2) := by positivity
  have ev : ∀ᶠ L : ℕ in atTop, L₁ ≤ L ∧ 14136000 ≤ L ∧
      Real.log L ^ 2 / L < 1e-13 ∧ Real.log L ^ 3 / L < 1 / 16 ∧
      Real.log L ^ 1 / L < 1 / (16 * K ^ 2) :=
    (eventually_ge_atTop L₁).and ((eventually_ge_atTop 14136000).and
      ((D5TheoremG.eventually_log_pow_div 2 (by norm_num)).and
        ((D5TheoremG.eventually_log_pow_div 3 (by norm_num)).and
          (D5TheoremG.eventually_log_pow_div 1 hK2))))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ev
  refine ⟨L₀, fun L hL n hn => ?_⟩
  obtain ⟨h1, hbig, hA, hB, hC⟩ := hL₀ L hL
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hL₁ L h1
  obtain ⟨-, hell, -, -⟩ := D5TheoremG.large_L (by omega) hA hB hbig
  have hLr : (14136000 : ℝ) ≤ L := by exact_mod_cast hbig
  have hLpos : (0 : ℝ) < L := by linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hη0 : 0 ≤ D5TheoremG.eta K L := by unfold D5TheoremG.eta; positivity
  have hη : D5TheoremG.eta K L ≤ 1 / 4 := by
    have hsq : D5TheoremG.eta K L ^ 2 = K ^ 2 * (Real.log L / L) := by
      unfold D5TheoremG.eta
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [pow_one, lt_div_iff₀ (by positivity)] at hC
    have : D5TheoremG.eta K L ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [hsq]; nlinarith
    nlinarith
  have hkey := near_zero_K hF1 hF2 hF3 hF4 hn.2.le hη0 hell
  -- rewrite the integral of CorZ
  have hint : (∫ α in (-(K * Real.sqrt (Real.log L / L)))..(K * Real.sqrt (Real.log L / L)),
      D8Coverage.Sn n α).re =
      ∫ α in (-D5TheoremG.eta K L)..(D5TheoremG.eta K L), (DigitSums.Sn n α).re := by
    simp_rw [Sn_eq]
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((D5TheoremG.continuous_Sn n).intervalIntegrable _ _)]
    rfl
  rw [hint]
  refine le_trans ?_ hkey
  -- arithmetic
  obtain ⟨-, -, hψ⟩ := hF4
  have hpow : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hn.1
  have h2L : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have hψn := hψ ((n : ℝ) - 1) (by linarith)
  have h100 : (100 : ℝ) ≤ n := by
    have : (2 : ℝ) ^ 7 ≤ 2 ^ (L - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hc : (0.148 : ℝ) ≤ 1 / (2 * π) - 1 / 100 := by
    rw [show (1 : ℝ) / (2 * π) - 1 / 100 = (100 - 2 * π) / (200 * π) by field_simp; ring,
      le_div_iff₀ (by positivity)]
    nlinarith
  set ψ₀ := ψ ((n : ℝ) - 1)
  have hexp : ψ₀ / (2 * π * Real.sqrt L) - ψ₀ / (100 * Real.sqrt L) - (2 : ℝ) ^ L /
      (200 * Real.sqrt L) = (ψ₀ * (1 / (2 * π) - 1 / 100) - (2 : ℝ) ^ L / 200) / Real.sqrt L := by
    field_simp
  rw [hexp, div_le_div_iff_of_pos_right hsqL]
  have hψpos : 0 ≤ ψ₀ := Chebyshev.psi_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hc hψpos]

/-- **Corollary Z from input P2 alone.** Paper: D8 §3, Corollary `cor:wgZ`. Hypothesis:
`PublishedInputs.VinogradovDavenport` (P2: Vinogradov's estimate in Davenport's form), through the
Lean-checked `D5SmallFreq.propF_of_Vinogradov` (Proposition F for every `K₂ > 0`). -/
theorem corZ_of_Vinogradov (h : PublishedInputs.VinogradovDavenport) : D8Interfaces.CorZ := by
  obtain ⟨C₂, -, -, hF⟩ := D5SmallFreq.propF_of_Vinogradov h
  exact corZ_of_PropF hF

end DigitSums.D8CorZ

#print axioms DigitSums.D8CorZ.corZ_of_PropF
#print axioms DigitSums.D8CorZ.corZ_of_Vinogradov
