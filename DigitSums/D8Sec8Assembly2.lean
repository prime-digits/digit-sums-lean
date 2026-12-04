import Mathlib
import DigitSums.D8Sec8Row2
import DigitSums.D8Sec8Row3
import DigitSums.D8Sec8Row4
import DigitSums.D8Sec8Row5
import DigitSums.D8Sec8Peak0
import DigitSums.D8Sec8Row1b
import DigitSums.D8EffectiveExplicit

/-!
# Paper D8 Section 8 — Final Explicit Assemblies (`thm:b3v2-variant-285e14` and `thm:f26v2-central`)

Rewired assembly importing the clean standalone `DigitSums.D8Sec8Peak0` and
`DigitSums.D8Sec8Row1b` in place of the withdrawn `D8Sec8Peak0Row1`.

Assembles all five rows and Peak 0 of Paper D8 Section 8 **as printed at the exact explicit
thresholds**, from published inputs only (zero existential `∃ L₀` thresholds, zero paper-step
hypotheses, zero `ThmNWith 2` hypothesis):

* `PublishedInputsD8Sec8`: bundles the 8 published analytic number theory inputs used by
  Peak 0 (`P2C 10`, `RosserSchoenfeldPsiLower`, `RosserSchoenfeldThm12`) and Row 1
  (`FourierApprox1e12`, `FLK 1`, `MertensExplicit14`, `LandauPageComplex`,
  `NoRealZeroSmallConductor`). Rows 2, 3, 4, 5, Theorem N (`D8TheoremNI.thmNWith`),
  and 5-row coverage are 100% unconditional.
* `thm_b3v2_variant_285e14`: Paper D8 §8.5, Theorem `thm:b3v2-variant-285e14`:
  for all `L ≥ L0_var = ⌈exp(2.85 × 10¹⁴)⌉` and all non-exceptional `n ∈ [2^{L-1}, 2^L)`,
  `ConjCBound n L` (`∑_{p < n prime, s(p) = s(n-p)} log p ≥ 0.05 n / √L`).
* `thm_f26v2_central`: Paper D8 §8.1, Theorem `thm:f26v2-central`:
  for all `L ≥ L0_explicit = ⌈exp(4.00 × 10²⁴)⌉` and all non-exceptional `n ∈ [2^{L-1}, 2^L)`,
  `ConjCBound n L`.
-/

set_option autoImplicit false

namespace DigitSums.D8Sec8Assembly2

open Finset Real DigitSums
open DigitSums.D8Coverage (InRange NonExc ConjCBound Row1 Row2 Row3 Row4 Row5 Tp Tj)
open DigitSums.D8B3v2Variant (L0_var variant_coverage_b3v2 explicit_assembly_margin_uncond_N)
open DigitSums.D8EffectiveExplicit (L0_explicit explicit_coverage_f26v2)
open DigitSums.D8Sec8Row2 (prop_f26v2_row2_explicit)
open DigitSums.D8Sec8Row3 (T2Row3 prop_b3v2_row3_explicit prop_f26v2_row3_explicit)
open DigitSums.D8Sec8Row4 (prop_b3v2_row4_explicit prop_f26v2_row4_explicit)
open DigitSums.D8Sec8Row5 (prop_b3v2_row5_explicit prop_f26v2_row5_explicit)
open DigitSums.D8Sec8Peak0 (RosserSchoenfeldPsiLower prop_f26v2_peak0_5e5 prop_f26v2_peak0_row3)
open DigitSums.D8Sec8Row1b (FourierApprox1e12 MertensExplicit14 prop_f26v2_locked_primeSum)

/-- The published analytic number theory inputs for Paper D8 Section 8 (used only in Peak 0
and Row 1; Rows 2, 3, 4, 5, Theorem N, and 5-row coverage are completely unconditional):
1. `hP2`: Vinogradov's estimate (`[Dav, Ch. 25]`, explicit constant `C₂ = 10`),
2. `hRS9`: Rosser–Schoenfeld (1962), Thm. 9 (`ψ(x) ≥ 0.9 x` for `x ≥ 10⁴`),
3. `hRS12`: Rosser–Schoenfeld (1962), Thm. 12 (`ψ(x) < 1.03883 x` for `x > 0`, implying `D1Main.P5`),
4. `hF`: explicit `L^∞` Fourier approximation (`prop:f26v2-fourier`, `C₀ = 10¹²`),
5. `hFL`: Iwaniec–Kowalski, Lemma 6.3 (`FLK 1`, fundamental lemma of the sieve),
6. `hMert`: Rosser–Schoenfeld (1962), Thm. 7/8 (`W(w)/φ(W(w)) ≤ 2 ln w` for `w ≥ 14`),
7. `hLP`: McCurley (1984), Thm. 1 / Kadiri (2005), Thm. 2.2 (Landau–Page zero-free region),
8. `hNR`: classical non-vanishing on `(0, 1)` for real characters of conductor `1, 4, 8`. -/
structure PublishedInputsD8Sec8 : Prop where
  hP2   : D5SmallFreq.P2C 10
  hRS9  : RosserSchoenfeldPsiLower
  hRS12 : PublishedInputs.RosserSchoenfeldThm12
  hF    : FourierApprox1e12
  hFL   : D8TheoremRpoly.FLK 1
  hMert : MertensExplicit14
  hLP   : D8TheoremRpoly10.LandauPageComplex
  hNR   : D8TheoremRpoly3.NoRealZeroSmallConductor

private lemma log_ge_of_L0_var {L : ℕ} (hL : L0_var ≤ L) : 285 * 10 ^ 12 ≤ Real.log L := by
  have h1 : Real.exp (285 * 10 ^ 12) ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil _) (by unfold L0_var at hL; exact_mod_cast hL)
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at h2

private lemma log_ge_of_L0_explicit {L : ℕ} (hL : L0_explicit ≤ L) : 4 * 10 ^ 24 ≤ Real.log L := by
  have h1 : Real.exp (4 * 10 ^ 24) ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil _) (by unfold L0_explicit at hL; exact_mod_cast hL)
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at h2

private lemma ceil_exp_le_of_log_ge {L : ℕ} {c : ℝ} (hc : c ≤ Real.log L)
    (hLpos : (0 : ℝ) < (L : ℝ)) : ⌈Real.exp c⌉₊ ≤ L := by
  refine Nat.ceil_le.mpr ?_
  calc Real.exp c ≤ Real.exp (Real.log L) := Real.exp_le_exp.mpr hc
    _ = (L : ℝ) := Real.exp_log hLpos

private lemma conjCBound_of_locked {L n : ℕ} (hLpos : (0 : ℝ) < (L : ℝ)) (hn : InRange n L)
    (hprime : (2 : ℝ) ^ L / (19 * Real.sqrt L) ≤ D8Coverage.primeSum n) :
    ConjCBound n L := by
  unfold ConjCBound
  refine le_trans ?_ hprime
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hn.2.le
  rw [div_le_div_iff₀ hsq (by positivity)]
  nlinarith

private lemma Tj_le_Tp_of_le (n L : ℕ) (a b : ℝ) (hb : b ≤ (L : ℝ) - 1) :
    Tj n L a b ≤ Tp n L a b := by
  unfold Tj Tp
  apply Finset.card_le_card
  intro j hj
  simp only [mem_filter, mem_range] at hj ⊢
  refine ⟨hj.1, hj.2.1, by linarith [hj.2.2.1], ?_, hj.2.2.2⟩
  have h1 : (j : ℝ) + 1 < (L : ℝ) - 1 := lt_of_lt_of_le hj.2.2.1 hb
  have h2 : (j : ℝ) + 2 < (L : ℝ) := by linarith
  have h3 : ((j + 2 : ℕ) : ℝ) < (L : ℝ) := by push_cast; linarith
  have h4 : j + 2 < L := by exact_mod_cast h3
  omega

private lemma eta_5e5_le_004 {L : ℕ} (hlogL : 285 * 10 ^ 12 ≤ Real.log L) :
    D8Assembly.eta (5 * 10 ^ 5) L ≤ 0.04 := by
  have hLpos := D8Sec8Row4.L_pos_of_log_ge (by linarith : 230 * 10 ^ 6 ≤ Real.log L)
  have hLexp : Real.exp (Real.log L) = (L : ℝ) := Real.exp_log hLpos
  have hL_ge : Real.log L ^ 3 / 6 ≤ (L : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (Real.log L) (by linarith) 3
    rw [hLexp] at h; norm_num [Nat.factorial] at h; exact h
  have hdiv : Real.log L / (L : ℝ) ≤ 6 / Real.log L ^ 2 := by
    rw [div_le_div_iff₀ hLpos (by positivity)]
    have : Real.log L ^ 3 = Real.log L * Real.log L ^ 2 := by ring
    linarith
  have hsq : Real.sqrt (Real.log L / (L : ℝ)) ≤ 1 / 10 ^ 8 := by
    rw [Real.sqrt_le_iff]; constructor
    · norm_num
    · have h2 : 6 / Real.log L ^ 2 ≤ (1 / 10 ^ 8 : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (285 * 10 ^ 12 : ℝ) ^ 2 ≤ Real.log L ^ 2 := pow_le_pow_left₀ (by norm_num) hlogL 2
        norm_num at this ⊢; linarith
      linarith
  unfold D8Assembly.eta
  nlinarith

private lemma div_L_pow10_le_div_L {n L : ℕ} (hlogL : 285 * 10 ^ 12 ≤ Real.log L) :
    (n : ℝ) / (L : ℝ) ^ 10 ≤ (n : ℝ) / (L : ℝ) := by
  have hLpos := D8Sec8Row4.L_pos_of_log_ge (by linarith : 230 * 10 ^ 6 ≤ Real.log L)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by
    have h := Real.add_one_le_exp (Real.log L)
    rw [Real.exp_log hLpos] at h; linarith
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) hLpos (le_self_pow₀ hL1 (by norm_num))

private lemma four_div_L_sq_le_div_L {n L : ℕ} (hlogL : 285 * 10 ^ 12 ≤ Real.log L) :
    4 * (n : ℝ) / (L : ℝ) ^ 2 ≤ (n : ℝ) / (L : ℝ) := by
  have hLpos := D8Sec8Row4.L_pos_of_log_ge (by linarith : 230 * 10 ^ 6 ≤ Real.log L)
  have hL4 : (4 : ℝ) ≤ (L : ℝ) := by
    have h := Real.add_one_le_exp (Real.log L)
    rw [Real.exp_log hLpos] at h; linarith
  rw [div_le_div_iff₀ (by positivity) hLpos]
  have h4L : 4 * (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL4]
  have hmul := mul_le_mul_of_nonneg_left h4L (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hmul]

private lemma peak0_5e5_eta (hpub : PublishedInputsD8Sec8) {L n : ℕ}
    (hlogL : 285 * 10 ^ 12 ≤ Real.log L) (hn : InRange n L) :
    0.12 * (n : ℝ) / Real.sqrt L ≤
      (∫ α in (-D8Assembly.eta (5 * 10 ^ 5) L)..(D8Assembly.eta (5 * 10 ^ 5) L),
        D8Coverage.Sn n α).re := by
  have hLpos := D8Sec8Row4.L_pos_of_log_ge (by linarith : 230 * 10 ^ 6 ≤ Real.log L)
  have hL285 : ⌈Real.exp (2.85e14 : ℝ)⌉₊ ≤ L :=
    ceil_exp_le_of_log_ge (by linarith : (2.85e14 : ℝ) ≤ Real.log L) hLpos
  have h := prop_f26v2_peak0_5e5 hpub.hP2 hpub.hRS9 hpub.hRS12 hL285 hn
  simpa [D8Assembly.eta, show (5 * 10 ^ 5 : ℝ) = (5e5 : ℝ) by norm_num] using h

private lemma peak0_row3_eta (hpub : PublishedInputsD8Sec8) {L n : ℕ}
    (hlogL : 215 * 10 ^ 12 ≤ Real.log L) (hn : InRange n L) :
    0.12 * (n : ℝ) / Real.sqrt L ≤
      (∫ α in (-D8Assembly.eta (2 ^ 17 * Real.sqrt 11) L)..(D8Assembly.eta (2 ^ 17 * Real.sqrt 11) L),
        D8Coverage.Sn n α).re := by
  have hLpos := D8Sec8Row4.L_pos_of_log_ge (by linarith : 230 * 10 ^ 6 ≤ Real.log L)
  have hL215 : ⌈Real.exp (2.15e14 : ℝ)⌉₊ ≤ L :=
    ceil_exp_le_of_log_ge (by linarith : (2.15e14 : ℝ) ≤ Real.log L) hLpos
  simpa [D8Assembly.eta] using prop_f26v2_peak0_row3 hpub.hP2 hpub.hRS9 hpub.hRS12 hL215 hn

/-- **Paper: D8 §8.5, Theorem `thm:b3v2-variant-285e14` (explicit threshold `L₀^{var} = ⌈exp(2.85 × 10¹⁴)⌉`)**:
From the published inputs `PublishedInputsD8Sec8`, for every `L ≥ L0_var = ⌈exp(2.85 × 10¹⁴)⌉`
and every non-exceptional `n ∈ [2^{L-1}, 2^L)`,
`∑_{p < n prime, s(p) = s(n-p)} log p ≥ 0.05 n / √L` (`ConjCBound n L`). -/
theorem thm_b3v2_variant_285e14 (hpub : PublishedInputsD8Sec8)
    {L n : ℕ} (hL : L0_var ≤ L) (hn : InRange n L) (hne : NonExc n) :
    ConjCBound n L := by
  have hlogL : 285 * 10 ^ 12 ≤ Real.log L := log_ge_of_L0_var hL
  have hlogL0 : 230 * 10 ^ 6 ≤ Real.log L := by linarith
  have hLpos := D8Sec8Row4.L_pos_of_log_ge hlogL0
  obtain ⟨hT2_le, -, hRow3⟩ := prop_b3v2_row3_explicit hlogL0
  have hcov := variant_coverage_b3v2 (by linarith : 77 * 10 ^ 11 ≤ Real.log L)
    (477 * 10 ^ 21) T2Row3 hT2_le n
  rcases hcov with hR1 | hR2 | hR3 | hR4 | hR5
  · -- Row 1: locked transitions `T(n) ≤ L^{1/20}`
    have hL500 : ⌈Real.exp (500 : ℝ)⌉₊ ≤ L :=
      ceil_exp_le_of_log_ge (by linarith : (500 : ℝ) ≤ Real.log L) hLpos
    exact conjCBound_of_locked hLpos hn
      (prop_f26v2_locked_primeSum hpub.hF hpub.hFL (PublishedInputs.D1_P5_of_RS hpub.hRS12)
        hpub.hLP hpub.hNR hpub.hMert hL500 hn hne hR1)
  · -- Row 2: unconditional windows bound on `|δ| ≤ 0.04`
    have hpeak := peak0_5e5_eta hpub hlogL hn
    have hη004 := eta_5e5_le_004 hlogL
    exact explicit_assembly_margin_uncond_N hlogL hn (K₂ := 5 * 10 ^ 5)
      (by norm_num) le_rfl (by norm_num) hpeak
      (fun β hβ => prop_f26v2_row2_explicit hlogL0 hn hR2 β (hβ.trans hη004))
  · -- Row 3: high-collar ladder at `K₂ = 2^{17} √11`
    have hpeak := peak0_row3_eta hpub (by linarith : 215 * 10 ^ 12 ≤ Real.log L) hn
    have hK2_pos : (0 : ℝ) < 2 ^ 17 * Real.sqrt 11 := by positivity
    have hK2_le : (2 : ℝ) ^ 17 * Real.sqrt 11 ≤ 5 * 10 ^ 5 := by
      have h11 : Real.sqrt 11 ≤ 3.4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith
    have hK2_sq : (2 : ℝ) ^ 34 * 11 ≤ ((2 : ℝ) ^ 17 * Real.sqrt 11) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hnh := hRow3 n hn hR3
    exact explicit_assembly_margin_uncond_N hlogL hn hK2_pos hK2_le hK2_sq hpeak
      (fun β hβ => (hnh β hβ).trans (four_div_L_sq_le_div_L hlogL))
  · -- Row 4: mid-collar Taylor split at `K₂ = 5 × 10⁵`
    have hpeak := peak0_5e5_eta hpub hlogL hn
    exact explicit_assembly_margin_uncond_N hlogL hn (K₂ := 5 * 10 ^ 5)
      (by norm_num) le_rfl (by norm_num) hpeak
      (fun β hβ => (prop_b3v2_row4_explicit hlogL0 hn hR4 β hβ).trans (div_L_pow10_le_div_L hlogL))
  · -- Row 5: double-collar `Hbot` + Taylor split at `K₂ = 5 × 10⁵`
    have hpeak := peak0_5e5_eta hpub hlogL hn
    exact explicit_assembly_margin_uncond_N hlogL hn (K₂ := 5 * 10 ^ 5)
      (by norm_num) le_rfl (by norm_num) hpeak
      (fun β hβ => (prop_b3v2_row5_explicit hlogL0 hn hR5 β hβ).trans (div_L_pow10_le_div_L hlogL))

/-- **Paper: D8 §8.1, Theorem `thm:f26v2-central` (explicit threshold `L₀ = ⌈exp(4.00 × 10²⁴)⌉`)**:
From the published inputs `PublishedInputsD8Sec8`, for every `L ≥ L0_explicit = ⌈exp(4.00 × 10²⁴)⌉`
and every non-exceptional `n ∈ [2^{L-1}, 2^L)`,
`∑_{p < n prime, s(p) = s(n-p)} log p ≥ 0.05 n / √L` (`ConjCBound n L`),
proved directly through the `E_* = ⌈(ln L)⁶⌉` Row 3, Row 4, and Row 5 propositions of §8.2. -/
theorem thm_f26v2_central (hpub : PublishedInputsD8Sec8)
    {L n : ℕ} (hL : L0_explicit ≤ L) (hn : InRange n L) (hne : NonExc n) :
    ConjCBound n L := by
  have hlogL : 4 * 10 ^ 24 ≤ Real.log L := log_ge_of_L0_explicit hL
  have hlogL285 : 285 * 10 ^ 12 ≤ Real.log L := by linarith
  have hlogL0 : 230 * 10 ^ 6 ≤ Real.log L := by linarith
  have hLpos := D8Sec8Row4.L_pos_of_log_ge hlogL0
  obtain ⟨hT2_le, hRow3⟩ := prop_f26v2_row3_explicit hlogL
  have hcov := explicit_coverage_f26v2 hL T2Row3 hT2_le n
  rcases hcov with hR1 | hR2 | hR3 | hR4 | hR5
  · -- Row 1
    have hL500 : ⌈Real.exp (500 : ℝ)⌉₊ ≤ L :=
      ceil_exp_le_of_log_ge (by linarith : (500 : ℝ) ≤ Real.log L) hLpos
    exact conjCBound_of_locked hLpos hn
      (prop_f26v2_locked_primeSum hpub.hF hpub.hFL (PublishedInputs.D1_P5_of_RS hpub.hRS12)
        hpub.hLP hpub.hNR hpub.hMert hL500 hn hne hR1)
  · -- Row 2
    have hpeak := peak0_5e5_eta hpub hlogL285 hn
    have hη004 := eta_5e5_le_004 hlogL285
    exact explicit_assembly_margin_uncond_N hlogL285 hn (K₂ := 5 * 10 ^ 5)
      (by norm_num) le_rfl (by norm_num) hpeak
      (fun β hβ => prop_f26v2_row2_explicit hlogL0 hn hR2 β (hβ.trans hη004))
  · -- Row 3 (`E_* = ⌈(ln L)^6⌉`, `K₂ = 2^{17} √11`)
    have hpeak := peak0_row3_eta hpub (by linarith : 215 * 10 ^ 12 ≤ Real.log L) hn
    have hK2_pos : (0 : ℝ) < 2 ^ 17 * Real.sqrt 11 := by positivity
    have hK2_le : (2 : ℝ) ^ 17 * Real.sqrt 11 ≤ 5 * 10 ^ 5 := by
      have h11 : Real.sqrt 11 ≤ 3.4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith
    have hK2_sq : (2 : ℝ) ^ 34 * 11 ≤ ((2 : ℝ) ^ 17 * Real.sqrt 11) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hcLog6_ge1 : (1 : ℝ) ≤ (D8Coverage.cLog6 L : ℝ) := by
      have h1 : Real.log L ^ 6 ≤ (D8Coverage.cLog6 L : ℝ) := Nat.le_ceil _
      have h2 : (1 : ℝ) ≤ Real.log L ^ 6 := one_le_pow₀ (by linarith)
      linarith
    have hTp_ge : T2Row3 L ≤ (Tp n L (D8Coverage.c2L3 L) ((L : ℝ) - D8Coverage.cLog6 L) : ℝ) :=
      hR3.2.trans (by exact_mod_cast Tj_le_Tp_of_le n L (D8Coverage.c2L3 L) ((L : ℝ) - D8Coverage.cLog6 L) (by linarith))
    have hnh := hRow3 n hn hR3.1 hTp_ge
    exact explicit_assembly_margin_uncond_N hlogL285 hn hK2_pos hK2_le hK2_sq hpeak
      (fun β hβ => (hnh β hβ).trans (four_div_L_sq_le_div_L hlogL285))
  · -- Row 4 (`E_* = ⌈(ln L)^6⌉`, `M_4 = (ln L)^{13}`)
    have hpeak := peak0_5e5_eta hpub hlogL285 hn
    have hmid : Real.log L ^ 13 ≤ (Tj n L (0.26 * (L : ℝ)) ((L : ℝ) / 2) : ℝ) := by
      have := hR4.2; linarith
    exact explicit_assembly_margin_uncond_N hlogL285 hn (K₂ := 5 * 10 ^ 5)
      (by norm_num) le_rfl (by norm_num) hpeak
      (fun β hβ => (prop_f26v2_row4_explicit (by linarith : 133 * 10 ^ 22 ≤ Real.log L)
        hn hR4.1 hmid β hβ).trans (div_L_pow10_le_div_L hlogL285))
  · -- Row 5 (`E_* = ⌈(ln L)^6⌉`, `M_4 = (ln L)^{13}`)
    have hpeak := peak0_5e5_eta hpub hlogL285 hn
    exact explicit_assembly_margin_uncond_N hlogL285 hn (K₂ := 5 * 10 ^ 5)
      (by norm_num) le_rfl (by norm_num) hpeak
      (fun β hβ => (prop_f26v2_row5_explicit (by linarith : 265 * 10 ^ 22 ≤ Real.log L)
        hn hR5 β hβ).trans (div_L_pow10_le_div_L hlogL285))

#print axioms thm_b3v2_variant_285e14
#print axioms thm_f26v2_central

end DigitSums.D8Sec8Assembly2
