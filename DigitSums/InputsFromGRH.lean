import Mathlib
import DigitSums.Inputs
import DigitSums.PublishedInputs
import DigitSums.NoExcZero2
import DigitSums.D8TheoremRpoly11
import DigitSums.D8TheoremRpoly13
import DigitSums.D8Theorem631c
import DigitSums.D8TheoremZProof
import DigitSums.D8AsymptoticWired

/-!
# Analytic inputs derived from `Inputs.GRH` (L083, Stage 1)

This module connects `DigitSums.Inputs.GRH` (every zero of a Dirichlet `L`-function in the open
critical strip `0 < Re s < 1` has `Re s = 1/2`) to:

1. **Community `riemann-hypothesis` statements (`src/Statements.lean`, rev `200afcf2`) and
   Mathlib's `RiemannHypothesis`**:
   * `GRH_iff_dirichletLZerosOnLine` — exact equivalence with `DirichletLZerosOnLine` (same
     quantifiers, `[NeZero N]`, and critical strip `0 < s.re < 1`; hypotheses reordered).
   * `GRH_iff_primitiveDirichletLZerosOnLine` — equivalence with the primitive-character form
     `PrimitiveDirichletLZerosOnLine`, via `DirichletCharacter.LFunction_changeLevel` and
     nonvanishing of Euler factors on `0 < Re s`.
   * `GRH_iff_dirichletLNonvanishingRightOfHalf` — equivalence with the half-plane nonvanishing
     statement `DirichletLNonvanishingRightOfHalf` (`1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → L(s, χ) ≠ 0`),
     using Mathlib's `DirichletCharacter.LFunction_ne_zero_of_one_le_re` on `Re s ≥ 1` in the
     forward direction and the primitive functional equation
     `DirichletCharacter.IsPrimitive.completedLFunction_one_sub` in the reverse direction.
   * `riemannHypothesis_of_GRH` — Mathlib's `RiemannHypothesis` (and `RiemannZetaZerosOnLine`)
     from `Inputs.GRH` at modulus `1`.

2. **Zero-free and Siegel-zero inputs in `DigitSums`**:
   * `landauPageComplex_of_GRH` — `D8TheoremRpoly10.LandauPageComplex` (McCurley's zero-free
     region at real `σ`).
   * `noExcZero_of_GRH`, `noExcZeroReal_of_GRH`, `noExcZeroPow2_of_GRH` —
     `PublishedInputs.NoExcZero c q`, `NoExcZero2.NoExcZeroReal c q`, and
     `PublishedInputs.NoExcZeroPow2 c` for every `c ≤ (log 2) / 2` and every modulus `q`.
   * `zeroFreeComplexDavenport_of_GRH`, `zeroFreeComplexDavenport_exists_of_GRH` —
     `Inputs.ZeroFreeComplexDavenport c₁` (`NoExcZero2.ZeroFreeComplexDavenport c₁`) for every
     `c₁ < log 2` (since `χ^2 ≠ 1` forces `q ≥ 2`, giving `log(q(|Im s| + 2)) ≥ 2 log 2`).
   * `noRealZero_ne_half_of_GRH` — `L(β, χ) ≠ 0` for all `q`, `χ` and real `β ∈ (0, 1) \ {1/2}`
     (the off-critical-line part of `D8TheoremRpoly3.NoRealZeroSmallConductor`; nonvanishing at
     the single point `β = 1/2` is not implied by `Inputs.GRH` alone).
   * `not_isSiegelZero_of_GRH` — `¬ D8TheoremRpoly.IsSiegelZero w q χ β` for every `w ≥ 2`, since
     `1 - 1 / (1000 log w) > 1/2`.

3. **Equal-digit-sum existence and asymptotic theorems under `Inputs.GRH` with both zero-free
   hypotheses discharged**:
   Because `D8TheoremRpoly11.smallFreq_explicit` and `D8TheoremZProof.thmZ_of_published` invoke
   `LandauPageComplex` and `NoRealZeroSmallConductor` exclusively inside the `IsSiegelZero w q χ β`
   branch (`w ≥ 2`), `not_isSiegelZero_of_GRH` eliminates that branch altogether:
   * `smallFreq_explicit_of_GRH`, `smallFreqStep2_of_GRH`, `thmRpoly_of_GRH` — Theorem `R^poly`
     (`D8TheoremRpoly13`) from `Inputs.GRH` and `P1, P5, P6, FL, P7`, discharging **both**
     `LandauPageComplex` and `NoRealZeroSmallConductor`.
   * `theorem631c_of_GRH`, `exists631c_of_GRH`, `exists631_canonical_of_GRH` — D8 Theorem 6.31(b)
     and its equal-digit-sum existence corollary from `Inputs.GRH` plus the remaining classical
     unconditional inputs (`VinogradovDavenport`, `MMR19ThmA 2`, `RosserSchoenfeldThm12`, `P6`,
     `FL`, `P7`), with neither `LandauPageComplex` nor `NoRealZeroSmallConductor` assumed.
   * `thmZ_of_GRH`, `thm_asymptotic_base2_of_GRH`, `thm_asymptotic_base2_canonical_of_GRH` —
     D8 Theorem Z (`D8Interfaces.ThmZ`, from `Inputs.GRH, P6, FL, P7`) and Theorem 6.48
     (`pvcc-thm:asymptotic-base2`, full base-2 asymptotic formula for equal-digit-sum primes, from
     `Inputs.GRH, P1, P5, P6, FL, P7` with neither `VinogradovDavenport`, `LandauPageComplex`, nor
     `NoRealZeroSmallConductor`).

Effective `Inputs.SiegelWalfisz`, `Inputs.PNTAPDavenport` (`DigitSums.PNT2`),
`Inputs.BombieriVinogradov`, and `D5EveryGRH.Pra` require Perron's explicit formula for `ψ(x, χ)`
and vertical logarithmic-derivative / zero-density bounds not yet in Mathlib, and are not proved
here.
-/

set_option autoImplicit false

namespace DigitSums
namespace InputsFromGRH

open Complex Finset Real ArithmeticFunction
open DigitSums.D8Coverage

/-! ## 1. Community `riemann-hypothesis` statements and equivalences with `Inputs.GRH` -/

/-- Exact statement of `RiemannZetaZerosOnLine` from `leanprover-community/riemann-hypothesis`
(`src/Statements.lean`, rev `200afcf2`). -/
def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

/-- Exact statement of `DirichletLNonvanishingRightOfHalf` from
`leanprover-community/riemann-hypothesis` (`src/Statements.lean`, rev `200afcf2`). -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- Exact statement of `DirichletLZerosOnLine` from `leanprover-community/riemann-hypothesis`
(`src/Statements.lean`, rev `200afcf2`). -/
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Exact statement of `PrimitiveDirichletLZerosOnLine` from
`leanprover-community/riemann-hypothesis` (`src/Statements.lean`, rev `200afcf2`). -/
def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- `RiemannZetaZerosOnLine` is definitionally identical up to cast associativity to Mathlib's
`RiemannHypothesis`. -/
theorem riemannZetaZerosOnLine_iff_riemannHypothesis :
    RiemannZetaZerosOnLine ↔ RiemannHypothesis :=
  Iff.rfl

/-- Adapter equivalence between `Inputs.GRH` and `DirichletLZerosOnLine`: the quantifiers
(`q : ℕ`, `[NeZero q]`, `χ : DirichletCharacter ℂ q`, `s : ℂ`) and critical strip (`0 < s.re`,
`s.re < 1`) match; only the three implication hypotheses are reordered. -/
theorem GRH_iff_dirichletLZerosOnLine : Inputs.GRH ↔ DirichletLZerosOnLine :=
  ⟨fun h N _ χ s h0 h1 hL => h N χ s hL h0 h1,
   fun h q _ χ s hL h0 h1 => h q χ s h0 h1 hL⟩

/-- On `0 < Re s`, each Euler factor `1 - z p^{-s}` with `‖z‖ ≤ 1` and `p` prime is nonzero. -/
theorem eulerFactor_ne_zero_of_re_pos {p : ℕ} (hp : p.Prime) {z s : ℂ} (hz : ‖z‖ ≤ 1)
    (hs : 0 < s.re) : 1 - z * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h0
  have heq : z * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
  have hnorm1 : ‖z * (p : ℂ) ^ (-s)‖ = 1 := by rw [heq, norm_one]
  have hcpow : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    simpa using Complex.norm_natCast_cpow_of_pos hp.pos (-s)
  have hp_lt : (p : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hlt1 : ‖z * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, hcpow]
    calc ‖z‖ * (p : ℝ) ^ (-s.re)
        ≤ 1 * (p : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right hz (by positivity)
      _ < 1 := by linarith
  linarith

/-- Equivalence between `Inputs.GRH` (all Dirichlet characters) and
`PrimitiveDirichletLZerosOnLine` (primitive characters only), via `LFunction_changeLevel`. -/
theorem GRH_iff_primitiveDirichletLZerosOnLine :
    Inputs.GRH ↔ PrimitiveDirichletLZerosOnLine := by
  refine ⟨fun h N _ χ _ s h0 h1 hL => h N χ s hL h0 h1, fun hPrim q _ χ s hL h0 h1 => ?_⟩
  have hs1 : s ≠ 1 := fun e => by rw [e] at h1; norm_num at h1
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hcl := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
    χ.primitiveCharacter (Or.inr hs1)
  rw [χ.changeLevel_primitiveCharacter] at hcl
  rw [hcl] at hL
  have hprod : ∏ p ∈ q.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact eulerFactor_ne_zero_of_re_pos (Nat.prime_of_mem_primeFactors hp)
      (χ.primitiveCharacter.norm_le_one _) h0
  have hLp : DirichletCharacter.LFunction χ.primitiveCharacter s = 0 :=
    (mul_eq_zero.mp hL).resolve_right hprod
  exact hPrim χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive s h0 h1 hLp

/-- **Half-plane nonvanishing from `Inputs.GRH`**: combining `Inputs.GRH` on `1/2 < Re s < 1` with
Mathlib's `DirichletCharacter.LFunction_ne_zero_of_one_le_re` on `1 ≤ Re s` yields
`DirichletLNonvanishingRightOfHalf`. -/
theorem LFunction_ne_zero_of_half_lt_re_of_GRH (h : Inputs.GRH) :
    DirichletLNonvanishingRightOfHalf := by
  intro N _ χ s hhalf hχs hL
  rcases lt_or_ge s.re 1 with hs1 | hs1
  · have hre := h N χ s hL (by linarith) hs1
    linarith
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχs hs1 hL

/-- On `0 < Re s`, the archimedean Gamma factor `DirichletCharacter.gammaFactor χ s` is nonzero. -/
theorem gammaFactor_ne_zero_of_re_pos {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 0 < s.re) : χ.gammaFactor s ≠ 0 := by
  intro hg
  rcases χ.even_or_odd with hev | hodd
  · obtain ⟨n, rfl⟩ := (DirichletCharacter.gammaFactor_eq_zero_iff_of_even hev).mp hg
    simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero] at hs
    have : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    linarith
  · obtain ⟨n, hsn⟩ := (DirichletCharacter.gammaFactor_eq_zero_iff_of_odd hodd).mp hg
    have hre := congrArg Complex.re hsn
    simp only [add_re, one_re, neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im,
      mul_zero, sub_zero] at hre
    have : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    linarith

/-- Reverse adapter: `DirichletLNonvanishingRightOfHalf` implies `Inputs.GRH` via Mathlib's
functional equation `DirichletCharacter.IsPrimitive.completedLFunction_one_sub` and
`LFunction_changeLevel`. -/
theorem GRH_of_dirichletLNonvanishingRightOfHalf (hHalf : DirichletLNonvanishingRightOfHalf) :
    Inputs.GRH := by
  refine GRH_iff_primitiveDirichletLZerosOnLine.mpr ?_
  intro N _ χ hprim s h0 h1 hL
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hs0 : s ≠ 0 := fun e => by rw [e] at h0; norm_num at h0
    have h1s0 : 1 - s ≠ 0 := fun e => by
      have := congrArg Complex.re e; simp at this; linarith
    have h1s1 : 1 - s ≠ 1 := fun e => by
      have := congrArg Complex.re e; simp at this; linarith
    have hcomp_zero : χ.completedLFunction s = 0 := by
      have hdiv := χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0)
      rw [hL] at hdiv
      exact (div_eq_zero_iff.mp hdiv.symm).resolve_right (gammaFactor_ne_zero_of_re_pos χ h0)
    have hfe := hprim.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel, hcomp_zero] at hfe
    have hNne : (N : ℂ) ^ ((1 - s) - 1 / 2) ≠ 0 := by
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      rw [cpow_def_of_ne_zero hN0]
      exact Complex.exp_ne_zero _
    have hroot : χ.rootNumber ≠ 0 := DirichletCharacter.rootNumber_ne_zero hprim
    have hcomp_inv : χ⁻¹.completedLFunction (1 - s) = 0 := by
      rcases mul_eq_zero.mp hfe.symm with hmul | hinv
      · rcases mul_eq_zero.mp hmul with hN | hr
        · exact absurd hN hNne
        · exact absurd hr hroot
      · exact hinv
    have hLinv : DirichletCharacter.LFunction χ⁻¹ (1 - s) = 0 := by
      rw [χ⁻¹.LFunction_eq_completed_div_gammaFactor (1 - s) (Or.inl h1s0), hcomp_inv, zero_div]
    have h1s_gt : 1 / 2 < (1 - s).re := by simp only [sub_re, one_re]; linarith
    exact hHalf N χ⁻¹ (1 - s) h1s_gt (Or.inr h1s1) hLinv
  · exact heq
  · exfalso
    have hs1 : s ≠ 1 := fun e => by rw [e] at h1; norm_num at h1
    exact hHalf N χ s hgt (Or.inr hs1) hL

/-- Full equivalence between `Inputs.GRH` and `DirichletLNonvanishingRightOfHalf` in Mathlib. -/
theorem GRH_iff_dirichletLNonvanishingRightOfHalf :
    Inputs.GRH ↔ DirichletLNonvanishingRightOfHalf :=
  ⟨LFunction_ne_zero_of_half_lt_re_of_GRH, GRH_of_dirichletLNonvanishingRightOfHalf⟩

/-- Mathlib's `RiemannHypothesis` follows from `Inputs.GRH` at modulus `q = 1`. -/
theorem riemannHypothesis_of_GRH (h : Inputs.GRH) : RiemannHypothesis := by
  intro s hz htriv hs1
  rcases le_or_gt s.re 0 with hs0 | hs0
  · exact absurd ((riemannZeta_eq_zero_iff_of_re_nonpos hs0).mp hz) htriv
  · rcases lt_or_ge s.re 1 with hs_lt1 | hs_ge1
    · have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = 0 := by
        simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
      exact h 1 1 s hL hs0 hs_lt1
    · exact absurd hz (riemannZeta_ne_zero_of_one_le_re hs_ge1)

/-- `RiemannZetaZerosOnLine` follows from `Inputs.GRH`. -/
theorem riemannZetaZerosOnLine_of_GRH (h : Inputs.GRH) : RiemannZetaZerosOnLine :=
  riemannHypothesis_of_GRH h

/-! ## 2. Zero-free and Siegel-zero consequences of `Inputs.GRH` -/

/-- Under `Inputs.GRH`, no Dirichlet `L`-function (trivial character included) vanishes at a real
point `β ∈ (1/2, 1)`. -/
theorem LFunction_ne_zero_real_of_GRH (h : Inputs.GRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {β : ℝ} (h1 : 1 / 2 < β) (h2 : β < 1) :
    DirichletCharacter.LFunction χ (β : ℂ) ≠ 0 := by
  intro hL
  have hre := h q χ (β : ℂ) hL (by simpa using lt_trans (by norm_num : (0 : ℝ) < 1 / 2) h1)
    (by simpa using h2)
  simp only [ofReal_re] at hre
  linarith

/-- **McCurley's zero-free region at real `σ` (`D8TheoremRpoly10.LandauPageComplex`)** from
`Inputs.GRH` (the non-realness hypothesis on `χ` is not needed). -/
theorem landauPageComplex_of_GRH (h : Inputs.GRH) : D8TheoremRpoly10.LandauPageComplex := by
  intro q _ χ _ σ h1 h2
  refine LFunction_ne_zero_real_of_GRH h χ ?_ h2
  have hl2 := Real.log_two_gt_d9
  have hM : Real.log 2 ≤ Real.log (max q 10 : ℕ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast le_trans (by norm_num : 2 ≤ 10) (le_max_right q 10)
  have hpos : 0 < 9.645908801 * Real.log (max q 10 : ℕ) := by nlinarith
  have hdiv : 1 / (9.645908801 * Real.log (max q 10 : ℕ)) < 1 / 2 := by
    rw [div_lt_iff₀ hpos]; nlinarith
  push_cast at hM hpos hdiv
  linarith

/-- **Absence of exceptional zeros (`PublishedInputs.NoExcZero c q`)** for all `c ≤ (log 2) / 2`
and every `q` (`[NeZero q]`), from `Inputs.GRH` (for `q = 1`, `log 1 = 0` makes the interval empty). -/
theorem noExcZero_of_GRH (h : Inputs.GRH) {c : ℝ} (hc : c ≤ Real.log 2 / 2)
    (q : ℕ) [NeZero q] : PublishedInputs.NoExcZero c q := by
  intro χ β h1 h2
  refine LFunction_ne_zero_real_of_GRH h χ ?_ h2
  rcases Nat.lt_or_ge q 2 with hq | hq
  · have hq1 : q = 1 := by have := NeZero.ne q; omega
    subst hq1
    simp at h1
    linarith
  · have hl2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    have hlq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
    have hpos : 0 < Real.log q := lt_of_lt_of_le hl2 hlq
    have : c / Real.log q ≤ 1 / 2 := by rw [div_le_iff₀ hpos]; linarith
    linarith

/-- **Classical real-character exceptional-zero absence (`NoExcZero2.NoExcZeroReal c q`)** for all
`c ≤ (log 2) / 2` and every `q`, from `Inputs.GRH`. -/
theorem noExcZeroReal_of_GRH (h : Inputs.GRH) {c : ℝ} (hc : c ≤ Real.log 2 / 2)
    (q : ℕ) [NeZero q] : NoExcZero2.NoExcZeroReal c q :=
  NoExcZero2.NoExcZeroReal_of_NoExcZero (noExcZero_of_GRH h hc q)

/-- **Paper III's claim `PublishedInputs.NoExcZeroPow2 c`** for all `c ≤ (log 2) / 2`, from
`Inputs.GRH`. -/
theorem noExcZeroPow2_of_GRH (h : Inputs.GRH) {c : ℝ} (hc : c ≤ Real.log 2 / 2) :
    PublishedInputs.NoExcZeroPow2 c :=
  fun k _ => noExcZero_of_GRH h hc (2 ^ k)

/-- **Davenport Ch. 14 complex zero-free region (`Inputs.ZeroFreeComplexDavenport c₁`)** for all
`c₁ < log 2`, from `Inputs.GRH`. Since `χ ^ 2 ≠ 1` excludes `q = 1` (and `χ = 1`), we have
`q ≥ 2`, so `q (|Im s| + 2) ≥ 4` and `1 - c₁ / log(q(|Im s| + 2)) > 1/2`. -/
theorem zeroFreeComplexDavenport_of_GRH (h : Inputs.GRH) {c₁ : ℝ} (hc : c₁ < Real.log 2) :
    Inputs.ZeroFreeComplexDavenport c₁ := by
  intro q _ χ hχ s hs
  have hne : χ ≠ 1 := by rintro rfl; exact hχ (one_pow 2)
  have hq2 : 2 ≤ q := by
    have hq0 := NeZero.ne q
    by_contra hlt
    have hq1 : q = 1 := by omega
    exact hne (DirichletCharacter.level_one' χ hq1)
  refine LFunction_ne_zero_of_half_lt_re_of_GRH h q χ s ?_ (Or.inl hne)
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hX : (4 : ℝ) ≤ (q : ℝ) * (|s.im| + 2) := by nlinarith [abs_nonneg s.im]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : 2 * Real.log 2 ≤ Real.log ((q : ℝ) * (|s.im| + 2)) := by
    have h1 : Real.log 4 ≤ Real.log ((q : ℝ) * (|s.im| + 2)) := Real.log_le_log (by norm_num) hX
    have h2 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hpos : 0 < Real.log ((q : ℝ) * (|s.im| + 2)) := by linarith
  have hdiv : c₁ / Real.log ((q : ℝ) * (|s.im| + 2)) < 1 / 2 := by
    rw [div_lt_iff₀ hpos]; linarith
  linarith

/-- Existential form of Davenport's complex zero-free region (`c₁ = 1/2 < log 2`), from
`Inputs.GRH`. -/
theorem zeroFreeComplexDavenport_exists_of_GRH (h : Inputs.GRH) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ Inputs.ZeroFreeComplexDavenport c₁ :=
  ⟨1 / 2, by norm_num, zeroFreeComplexDavenport_of_GRH h (by linarith [Real.log_two_gt_d9])⟩

/-- Off-critical-line real nonvanishing from `Inputs.GRH`: for every `q`, `χ`, and real
`β ∈ (0, 1)` with `β ≠ 1/2`, `L(β, χ) ≠ 0`. (Nonvanishing at `β = 1/2` itself is not implied by
`Inputs.GRH`.) -/
theorem noRealZero_ne_half_of_GRH (h : Inputs.GRH) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (hne : β ≠ 1 / 2) :
    DirichletCharacter.LFunction χ (β : ℂ) ≠ 0 := by
  intro hL
  have hre := h q χ (β : ℂ) hL (by simpa using h0) (by simpa using h1)
  simp only [ofReal_re] at hre
  exact hne hre

/-- **No Siegel zero of level `w ≥ 2` under `Inputs.GRH`**: every `(w, q, χ, β)` satisfying
`D8TheoremRpoly.IsSiegelZero w q χ β` with `2 ≤ w` has `1/2 < 1 - 1 / (1000 log w) ≤ β < 1`,
contradicting `Inputs.GRH`. -/
theorem not_isSiegelZero_of_GRH (h : Inputs.GRH) {w : ℝ} (hw : 2 ≤ w) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (β : ℝ) : ¬ D8TheoremRpoly.IsSiegelZero w q χ β := by
  rintro ⟨-, -, -, hβlow, hβ1, hL⟩
  refine LFunction_ne_zero_real_of_GRH h χ ?_ hβ1 hL
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlw : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw
  have hpos : 0 < 1000 * Real.log w := by linarith
  have hdiv : 1 / (1000 * Real.log w) < 1 / 2 := by
    rw [div_lt_iff₀ hpos]; linarith
  linarith

/-- Under `Inputs.GRH`, MTW's `P6K c₂ C₆` (`D8TheoremRpoly.P6K`) directly bounds the `U²` distance
to the Siegel-free model `LamTilde0 w` whenever `w ≥ 2`. -/
theorem P6K_lamTilde0_of_GRH (h : Inputs.GRH) {c₂ C₆ : ℝ} (h6 : D8TheoremRpoly.P6K c₂ C₆)
    {N : ℕ} (hN : 3 ≤ N) {w : ℝ} (hw2 : 2 ≤ w)
    (hw1 : Real.exp (Real.log (Real.log N) ^ (1 / c₂)) ≤ w)
    (hw_up : w ≤ Real.exp (Real.log N ^ ((1 : ℝ) / 10))) :
    D8TheoremRpoly.U2norm N (fun m => D8TheoremRpoly.LamZ m - D8TheoremRpoly.LamTilde0 w m) ≤
      C₆ * Real.exp (-(Real.log w ^ c₂)) := by
  refine (h6 N hN w hw1 hw_up).2 ?_
  rintro ⟨q, hq, χ, β, hS⟩
  exact @not_isSiegelZero_of_GRH h w hw2 q hq χ β hS

/-! ## 3. D8 Theorem `R^poly` and Theorem 6.31 from `Inputs.GRH` without `hLP` or `hNR` -/

/-- **`D8TheoremRpoly11.smallFreq_explicit` under `Inputs.GRH`**, with **neither**
`LandauPageComplex` **nor** `NoRealZeroSmallConductor` assumed: `not_isSiegelZero_of_GRH` rules out
`IsSiegelZero w q χ β` for `w ≥ 2`, so only the Siegel-free branch (`lam_to_tildeW_none` and
`I1_complete`) is needed. -/
theorem smallFreq_explicit_of_GRH (h : Inputs.GRH) {c₂ C₆ C₇ : ℝ} (h5 : D1Main.P5)
    (h6 : D8TheoremRpoly.P6K c₂ C₆) (hFL : D8TheoremRpoly.FLK C₇) (hC₇ : 0 ≤ C₇)
    {n L : ℕ} (hL : 1 ≤ L) (_hn2 : 2 ≤ n) (hn : n < 2 ^ L) {w : ℝ} (hw : 2 ≤ w)
    (hwr : D8TheoremRpoly5.WRange c₂ (n - 1) w) {s : ℝ} (hs : 10 ≤ s)
    {B : ℕ} (hB : w ^ s * w ≤ 2 ^ B) {K : ℕ} (hK : 1 ≤ K) (ν : ℤ) (δ : ℝ)
    (hα : dnorm (2 * ((ν : ℝ) / 2 + δ)) ≤ 1 / 20) {kstar : ℕ} (hks : 1 ≤ kstar) :
    ‖DigitSums.Sn n ((ν : ℝ) / 2 + δ) - D5EveryGRH.Sodd n ((ν : ℝ) / 2 + δ)‖ ≤
      D8TheoremRpoly5.E1 c₂ C₆ n L K δ w (2 / D8TheoremRpoly.Vodd w) +
        D8TheoremRpoly11.E2 C₇ s w n L kstar B := by
  set α := (ν : ℝ) / 2 + δ
  set V := D8TheoremRpoly.Vodd w with hV
  have hV0 : 0 < V := D8TheoremRpoly6.Vodd_pos w
  have hR := D8TheoremRpoly6.Wratio_eq hw
  have hws1 : 1 ≤ w ^ s := Real.one_le_rpow (by linarith) (by linarith)
  have hBs : w ^ s ≤ 2 ^ B := by nlinarith
  set So := ∑ m ∈ (range n).filter (fun m => m % 2 = 1), ee (α * D8TheoremRpoly4.Dr n m)
  have hSo := D8TheoremRpoly11.norm_Sigma_odd_le n α
  obtain ⟨θ, hθ, hI1⟩ := D8TheoremRpoly8.I1_complete hFL hC₇ hw hs hBs hn le_rfl hα hks
  set I1 := D8TheoremRpoly6.I1 n w α
  have hI1' : ‖I1 - (((1 + θ * C₇ * Real.exp (-s)) * V : ℝ) : ℂ) * So‖ ≤
      n * (C₇ * Real.exp (-s) * V) + 2 * w ^ s + w ^ s * D8TheoremRpoly8.DeltaDec n L kstar B := by
    rwa [abs_of_pos hV0] at hI1
  have hmain : ‖((2 / V : ℝ) : ℂ) * I1 - D5EveryGRH.Sodd n α‖ ≤
      2 / V * (n * (C₇ * Real.exp (-s) * V) + 2 * w ^ s +
          w ^ s * D8TheoremRpoly8.DeltaDec n L kstar B) +
        2 * C₇ * Real.exp (-s) * n := by
    rw [D8TheoremRpoly11.Sodd_eq]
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
      have hth : |2 * θ * C₇ * Real.exp (-s)| ≤ 2 * C₇ * Real.exp (-s) := by
        rw [show 2 * θ * C₇ * Real.exp (-s) = θ * (2 * C₇ * Real.exp (-s)) by ring, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * C₇ * Real.exp (-s))]
        exact mul_le_of_le_one_left (by positivity) hθ
      exact mul_le_mul hth hSo (norm_nonneg _) (by positivity)
  have hE2 : 2 / V * (n * (C₇ * Real.exp (-s) * V) + 2 * w ^ s +
          w ^ s * D8TheoremRpoly8.DeltaDec n L kstar B) +
        2 * C₇ * Real.exp (-s) * n +
        2 / V * (n * (C₇ * Real.exp (-s) * V) + 2 * w ^ s +
          w ^ s * (w * D8TheoremRpoly9.DeltaGen n L kstar B B)) ≤
      D8TheoremRpoly11.E2 C₇ s w n L kstar B := by
    unfold D8TheoremRpoly11.E2; rw [← hV]; ring_nf; rfl
  have hE2pos : 0 ≤ 2 / V * (n * (C₇ * Real.exp (-s) * V) + 2 * w ^ s +
      w ^ s * (w * D8TheoremRpoly9.DeltaGen n L kstar B B)) := by
    have := D8TheoremRpoly9.DeltaGen_nonneg n L kstar B B
    have : 0 ≤ w := by linarith
    positivity
  have hnoS : ¬ ∃ q : ℕ, ∃ _ : NeZero q, ∃ χ : DirichletCharacter ℂ q, ∃ β : ℝ,
      D8TheoremRpoly.IsSiegelZero w q χ β := by
    rintro ⟨q, hq, χ, β, hS⟩
    exact @not_isSiegelZero_of_GRH h w hw q hq χ β hS
  have h1 := D8TheoremRpoly5.lam_to_tildeW_none h6 h5 hL hn hwr hK ν δ hnoS
  rw [hR, D8TheoremRpoly6.SwC_none_eq hw] at h1
  have hsplit : DigitSums.Sn n α - D5EveryGRH.Sodd n α =
      (DigitSums.Sn n α - ((2 / V : ℝ) : ℂ) * I1) +
        (((2 / V : ℝ) : ℂ) * I1 - D5EveryGRH.Sodd n α) := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  linarith

set_option maxHeartbeats 4000000 in
/-- Pointwise small-frequency bound (`D8TheoremRpoly13.small_pointwise`) under `Inputs.GRH`,
without `LandauPageComplex` or `NoRealZeroSmallConductor`. -/
theorem small_pointwise_of_GRH (h : Inputs.GRH) {c₁ K₁ c₂ C₆ C₇ A : ℝ}
    (hc₁ : 0 < c₁) (hK₁ : 1 ≤ K₁) (hc₂ : 0 < c₂)
    (hC₆ : 1 ≤ C₆) (h6 : D8TheoremRpoly.P6K c₂ C₆) (hC₇ : 0 ≤ C₇) (hFL : D8TheoremRpoly.FLK C₇)
    (h5 : D1Main.P5) (hA : 1 ≤ A) {w₀ : ℝ}
    (hw₀ : ∀ w : ℝ, w₀ ≤ w →
      (D8TheoremRpoly.Wof w : ℝ) / (Nat.totient (D8TheoremRpoly.Wof w) : ℝ) ≤ 2 * Real.log w)
    {L n : ℕ} (hL16 : 16 ≤ L) (hn : InRange n L)
    (hT : (Ttot n L : ℝ) ≤ (L : ℝ) ^ (min (c₂ / 20) (1 / 4))) {α : ℝ}
    (hα : dnorm (2 * α) < 2 * D8TheoremRpoly.etaR c₁ A L (Ttot n L + 1))
    (hη : D8TheoremRpoly.etaR c₁ A L (Ttot n L + 1) ≤ 1 / 40)
    (hM1 : (100 * (8 * Real.pi ^ 2 * Real.exp 1 / (c₁ * Real.log 2) * (A + 12) + (A + 4) /
      Real.log 2 + 2 + 1) + Real.log C₆ + A + 10) * (1 + Real.log L) ^ 2 * (L : ℝ) ^ (c₂ / 10 / 2) ≤
      (4 : ℝ) ^ (-(c₂ / 10)) * (L : ℝ) ^ (c₂ / 10))
    (hM2 : (2 * A + 26) * (1 + Real.log L) ^ 2 * (L : ℝ) ^ ((1 : ℝ) / 10) ≤ 0.34 * (L : ℝ) ^ (1 : ℝ))
    (hM3 : (A + 13) * (1 + Real.log L) ^ 2 * (L : ℝ) ^ ((1 : ℝ) / 10) ≤
      0.69 * (L : ℝ) ^ ((1 : ℝ) / 5))
    (hM4 : (2 * A + 26) * (1 + Real.log L) ^ 2 * (L : ℝ) ^ ((1 : ℝ) / 4) ≤
      0.045 * (L : ℝ) ^ ((4 : ℝ) / 5))
    (hM6 : ∀ y : ℝ, (L : ℝ) / 4 ≤ y → 1 * (1 + Real.log y) ^ 2 * y ^ (0 : ℝ) ≤ 1 * y ^ (c₂ / 10))
    (hYw : 4 * Real.log (max 2 w₀) ^ 10 ≤ L) (hC7 : 6 * C₇ ≤ L) :
    ‖DigitSums.Sn n α - D5EveryGRH.Sodd n α‖ ≤ (K₁ + 6) * 2 ^ L * (L : ℝ) ^ (-A - 1) := by
  have hA0 : 0 ≤ A := by linarith
  set κ := min (c₂ / 20) (1 / 4)
  set a := c₂ / 10 with ha
  have ha0 : 0 < a := by positivity
  have hκa : κ ≤ a / 2 := le_trans (min_le_left _ _) (by rw [ha]; linarith)
  have hκ4 : κ ≤ 1 / 4 := min_le_right _ _
  have hl2 := D8TheoremRpoly13.log_two_gt
  have hx16 : (16 : ℝ) ≤ L := by exact_mod_cast hL16
  set x : ℝ := (L : ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set lam := Real.log x
  have hlam0 : 0 ≤ lam := Real.log_nonneg hx1
  set T := Ttot n L
  have hT' : (D8Analytic5.Tr n 0 L : ℝ) ≤ T := by exact_mod_cast D8TheoremRpoly2.Tr_le_Ttot n L
  have hPa : x ^ κ ≤ x ^ (a / 2) := Real.rpow_le_rpow_of_exponent_le hx1 hκa
  have hP4 : x ^ κ ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hx1 hκ4
  set P := x ^ (a / 2)
  have hP1 : 1 ≤ P := Real.one_le_rpow hx1 (by positivity)
  have hTP : (T : ℝ) ≤ P := le_trans hT hPa
  obtain ⟨hn1, hn2⟩ := hn
  have hnL : 2 ^ 15 ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn1
  set N := n - 1
  have hN3 : 3 ≤ N := by omega
  have hNlow : ((2 : ℝ) ^ (L - 2)) ≤ N := by
    have : 2 ^ (L - 2) ≤ N := by
      have h2 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by rw [← pow_succ']; congr 1; omega
      have : 1 ≤ 2 ^ (L - 2) := Nat.one_le_two_pow
      omega
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set y := Real.log N
  have hylow : x / 4 ≤ y := by
    have h1 : Real.log ((2 : ℝ) ^ (L - 2)) ≤ y := Real.log_le_log (by positivity) hNlow
    rw [Real.log_pow] at h1
    have e : ((L - 2 : ℕ) : ℝ) = x - 2 := by rw [hxdef]; push_cast [show 2 ≤ L by omega]; ring
    rw [e] at h1
    nlinarith
  have hyup : y ≤ x := by
    have h1 : (N : ℝ) < 2 ^ L := by exact_mod_cast (by omega : N < 2 ^ L)
    have h2 : y < Real.log ((2 : ℝ) ^ L) := Real.log_lt_log hN0 h1
    rw [Real.log_pow] at h2
    have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    nlinarith
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  set ℓ := y ^ ((1 : ℝ) / 10) with hℓ
  set w := Real.exp ℓ with hw
  have hlogw : Real.log w = ℓ := Real.log_exp ℓ
  set Q := x ^ ((1 : ℝ) / 10)
  have hℓup : ℓ ≤ Q := Real.rpow_le_rpow hy0.le hyup (by norm_num)
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hx1 (by norm_num)
  have hQx : Q ≤ x := by
    calc Q ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hℓ0 : 0 ≤ ℓ := by positivity
  set Yw := Real.log (max 2 w₀)
  have hYw0 : 0 ≤ Yw := Real.log_nonneg (le_trans (by norm_num) (le_max_left _ _))
  have hℓlow : Yw ≤ ℓ := by
    have h1 : Yw ^ 10 ≤ y := by linarith
    have := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hYw0, show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num,
      Real.rpow_one] at this
  have hwmax : max 2 w₀ ≤ w := by
    rw [hw, ← Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_left 2 w₀))]
    exact Real.exp_le_exp.2 hℓlow
  have hw2 : 2 ≤ w := le_trans (le_max_left _ _) hwmax
  have hww₀ : w₀ ≤ w := le_trans (le_max_right _ _) hwmax
  have hR : 2 / D8TheoremRpoly.Vodd w ≤ 2 * x := by
    rw [← D8TheoremRpoly6.Wratio_eq hw2]
    refine (hw₀ w hww₀).trans ?_
    rw [hlogw]; linarith
  have hV : 0 < D8TheoremRpoly.Vodd w := D8TheoremRpoly6.Vodd_pos w
  have hR0 : 0 ≤ 2 / D8TheoremRpoly.Vodd w := by positivity
  have hwr : D8TheoremRpoly5.WRange c₂ N w :=
    D8TheoremRpoly13.wrange_of hc₂ hN3 hy1
      (D8TheoremRpoly13.log_le_rpow_of hy1 (hM6 y hylow))
  set ν : ℤ := round (2 * α)
  set δ := α - (ν : ℝ) / 2 with hδ
  have hαδ : α = (ν : ℝ) / 2 + δ := by rw [hδ]; ring
  set η := D8TheoremRpoly.etaR c₁ A L (T + 1)
  have h2δ : |2 * δ| = dnorm (2 * α) := by unfold dnorm; rw [hδ]; congr 1; ring
  have hδη : |δ| < η := by
    have : |2 * δ| < 2 * η := by rw [h2δ]; exact hα
    rw [abs_mul, abs_two] at this; linarith
  have hδ1 : |δ| ≤ 1 := by linarith
  have hα20 : dnorm (2 * ((ν : ℝ) / 2 + δ)) ≤ 1 / 20 := by rw [← hαδ]; linarith
  set Ck := 8 * Real.pi ^ 2 * Real.exp 1 / (c₁ * Real.log 2) with hCk
  have hCk0 : 0 ≤ Ck := by positivity
  set Z := (3 * ((T : ℝ) + 1) + A + 6) * lam
  have hZ0 : 0 ≤ Z := by positivity
  set K := ⌈Ck * Z + (A + 4) * lam / Real.log 2⌉₊ + 1 with hKdef
  have hK1 : 1 ≤ K := by omega
  have hKr1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hKlow : Ck * Z + (A + 4) * lam / Real.log 2 ≤ K := by
    have := Nat.le_ceil (Ck * Z + (A + 4) * lam / Real.log 2); push_cast [hKdef]; linarith
  have hKup0 : (K : ℝ) ≤ Ck * Z + (A + 4) * lam / Real.log 2 + 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Ck * Z + (A + 4) * lam / Real.log 2 by positivity)
    push_cast [hKdef]; linarith
  set CK' := Ck * (A + 12) + (A + 4) / Real.log 2 + 2 with hCK'
  have hCK'0 : 0 ≤ CK' := by positivity
  have hKup : (K : ℝ) ≤ CK' * P * (1 + lam) :=
    D8TheoremRpoly13.K_upper hCk0 hA0 hlam0 hP1 (by positivity) hTP hl2 hKup0
  have hKlog : (A + 4) * lam ≤ K * Real.log 2 := by
    have hl2' : 0 < Real.log 2 := by linarith
    have : (A + 4) * lam / Real.log 2 ≤ K := by have := mul_nonneg hCk0 hZ0; linarith
    rwa [div_le_iff₀ hl2'] at this
  have hX : 4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * x / K ≤ 1 / 2 := by
    have hη2 := D8TheoremRpoly2.etaR_sq hc₁ hA0 (show 1 ≤ L by omega) (T + 1)
    have hδ2 : δ ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg _) hδη.le 2
    rw [hη2] at hδ2
    push_cast at hδ2
    have hpos : 0 ≤ (A + 4) * lam / Real.log 2 := by
      have : 0 < Real.log 2 := by linarith
      positivity
    exact D8TheoremRpoly13.X_half hx0 hc₁ (by linarith) hCk hδ2 hK1 (by linarith)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (A + 2) * lam + 10 := ⟨_, rfl⟩
  have hs10 : 10 ≤ s := by
    have : 0 ≤ (A + 2) * lam := by positivity
    linarith
  set Q5 := x ^ ((1 : ℝ) / 5) with hQ5
  have hQ51 : 1 ≤ Q5 := Real.one_le_rpow hx1 (by norm_num)
  set B := ⌈Q5⌉₊
  have hBlow : Q5 ≤ B := Nat.le_ceil _
  have hBup : (B : ℝ) ≤ 2 * Q5 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Q5 by positivity); linarith
  have hB0 : 0 < B := by
    have : (0 : ℝ) < B := by linarith
    exact_mod_cast this
  have hBw : w ^ s * w ≤ 2 ^ B := by
    have hsB := D8TheoremRpoly13.hB_of (B := B) hA0 hlam0 hQ1 hs hℓ0 hℓup hM3 hBlow (by linarith)
    have e : w ^ s * w = Real.exp ((s + 1) * ℓ) := by
      rw [hw, ← Real.exp_mul, ← Real.exp_add]; ring_nf
    rw [e, show (2 : ℝ) ^ B = Real.exp (B * Real.log 2) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf]
    exact Real.exp_le_exp.2 hsB
  set kstar := L / 2
  have hks1 : 1 ≤ kstar := by omega
  have hks2 : 2 * kstar ≤ L := by omega
  have hexp := smallFreq_explicit_of_GRH h h5 h6 hFL hC₇ (show 1 ≤ L by omega)
    (show 2 ≤ n by omega) hn2 hw2 hwr hs10 hBw hK1 ν δ hα20 hks1
  rw [← hαδ] at hexp
  refine hexp.trans ?_
  have hE1a : 2 ^ ((1 : ℝ) / 4) * ((n - 1 : ℕ) : ℝ) * (((L : ℝ) ^ 2) ^ (D8Analytic5.Tr n 0 L + 1) *
      (2 * K * (1 + 2 * Real.pi * |δ| * (3 * L ^ 2 + 3 * L)) ^ (2 * K))) *
      (C₆ * Real.exp (-(Real.log w ^ c₂))) ≤ 2 ^ L * (L : ℝ) ^ (-A - 1) := by
    refine D8TheoremRpoly12.piece1 (show 1 ≤ L by omega) hn2 hδ1 hK1 hC₆ ?_
    rw [hlogw]
    have hlow : (4 : ℝ) ^ (-a) * x ^ a ≤ ℓ ^ c₂ := by
      rw [hℓ, ← Real.rpow_mul hy0.le, show (1 : ℝ) / 10 * c₂ = a by rw [ha]; ring]
      have h1 : (x / 4) ^ a ≤ y ^ a := Real.rpow_le_rpow (by positivity) hylow ha0.le
      rw [Real.div_rpow hx0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)] at h1
      linarith
    have hΦ := D8TheoremRpoly13.phi1_le hlam0 hP1 (by positivity) (le_trans hT' hTP)
      hKr1 hKup hCK'0 hC₆ hA0 hx1 rfl
    have hm1 : (100 * (CK' + 1) + Real.log C₆ + A + 10) * (1 + lam) ^ 2 * P ≤ 4 ^ (-a) * x ^ a := by
      simpa only [hCK', hCk] using hM1
    linarith
  have hE1b := D8TheoremRpoly12.piece2 (A := A) (δ := δ) (R := 2 / D8TheoremRpoly.Vodd w)
    (L := L) (n := n) (K := K) (by omega) hn2 hR0 hR hX hKlog
  have hE2 : D8TheoremRpoly11.E2 C₇ s w n L kstar B ≤ 3 * (2 ^ L * (L : ℝ) ^ (-A - 1)) := by
    set Tb := D8TheoremRpoly7.Tb n L
    set Q4 := x ^ ((1 : ℝ) / 4)
    have hQQ4 : Q ≤ Q4 := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hTb : (Tb : ℝ) ≤ Q4 + 1 := by
      have h1 : (Tb : ℝ) ≤ T + 1 := by exact_mod_cast D8TheoremRpoly13.Tb_le_Ttot n L
      linarith
    have hEge := D8TheoremRpoly13.E_lower (kstar := kstar) (B := B) (Tb := Tb) (Q4 := Q4)
      hxdef hx16 (by omega) hB0 hBup hQ5 hQ51 hTb
    have h5a := D8TheoremRpoly13.h5a_of hA0 hlam0 hQ1 hs hℓ0 hℓup
      (by rw [Real.rpow_one] at hM2; exact hM2)
    have h5b := D8TheoremRpoly13.h5b_of hA0 hlam0 hQ1 hQQ4 hs hℓ0 hℓup (by positivity) hTb hM4
    exact D8TheoremRpoly12.pieceE2 hA0 (by omega) hn2 hC₇ hC7 hs hV hR (by linarith) hks2 hEge
      (by rw [hlogw]; exact h5a) (by rw [hlogw]; exact h5b)
  have hfin : (1 : ℝ) * (2 ^ L * (L : ℝ) ^ (-A - 1)) + 1 * (2 ^ L * (L : ℝ) ^ (-A - 1)) +
      3 * (2 ^ L * (L : ℝ) ^ (-A - 1)) ≤ (K₁ + 6) * 2 ^ L * (L : ℝ) ^ (-A - 1) := by
    have : 0 ≤ 2 ^ L * (L : ℝ) ^ (-A - 1) := by positivity
    nlinarith
  unfold D8TheoremRpoly5.E1 D8TheoremRpoly5.E1.Ttot'
  linarith

/-- Small-frequency bound (`D8TheoremRpoly2.SmallFreqBound2`) under `Inputs.GRH`, without
`LandauPageComplex` or `NoRealZeroSmallConductor`. -/
theorem smallFreqBound_of_GRH (h : Inputs.GRH) {c₁ K₁ c₂ C₆ C₇ : ℝ}
    (hc₁ : 0 < c₁) (hK₁ : 1 ≤ K₁) (hc₂ : 0 < c₂)
    (hC₆ : 1 ≤ C₆) (h6 : D8TheoremRpoly.P6K c₂ C₆) (hC₇ : 0 ≤ C₇) (hFL : D8TheoremRpoly.FLK C₇)
    (h7 : D8TheoremRpoly.P7) (h5 : D1Main.P5) :
    D8TheoremRpoly2.SmallFreqBound2 (min (c₂ / 20) (1 / 4)) c₁ (K₁ + 6) := by
  intro A hA
  obtain ⟨w₀, hw₀⟩ := h7
  have ha0 : 0 < c₂ / 10 := by positivity
  obtain ⟨X1, _, hM1⟩ := D8TheoremRpoly12.master (a := c₂ / 10) (b := c₂ / 10 / 2)
    (by positivity) (by linarith)
    (100 * (8 * Real.pi ^ 2 * Real.exp 1 / (c₁ * Real.log 2) * (A + 12) + (A + 4) /
      Real.log 2 + 2 + 1) + Real.log C₆ + A + 10) (c := (4 : ℝ) ^ (-(c₂ / 10))) (by positivity)
  obtain ⟨X2, _, hM2⟩ := D8TheoremRpoly12.master (a := 1) (b := 1 / 10) (by norm_num)
    (by norm_num) (2 * A + 26) (c := 0.34) (by norm_num)
  obtain ⟨X3, _, hM3⟩ := D8TheoremRpoly12.master (a := 1 / 5) (b := 1 / 10) (by norm_num)
    (by norm_num) (A + 13) (c := 0.69) (by norm_num)
  obtain ⟨X4, _, hM4⟩ := D8TheoremRpoly12.master (a := 4 / 5) (b := 1 / 4) (by norm_num)
    (by norm_num) (2 * A + 26) (c := 0.045) (by norm_num)
  obtain ⟨Y1, _, hM6⟩ := D8TheoremRpoly12.master (a := c₂ / 10) (b := 0) le_rfl ha0 1
    (c := 1) one_pos
  obtain ⟨L5, hL5⟩ := D8TheoremRpoly2.eta_small hc₁ (by linarith : (0 : ℝ) ≤ A)
    (by norm_num : (0 : ℝ) < 1 / 40)
  set Yw := Real.log (max 2 w₀)
  set Xall := max (max (max X1 X2) (max X3 X4))
    (max (max (4 * Y1) (4 * Yw ^ 10)) (max (6 * C₇) 16)) with hXall
  refine ⟨max ⌈Xall⌉₊ L5, fun L hL n hn hT α hα => ?_⟩
  have hxall : Xall ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_of_max_le_left hL)
  have hL5' : L5 ≤ L := le_of_max_le_right hL
  have hx16 : (16 : ℝ) ≤ L := le_trans (by simp [hXall]) hxall
  have hL16 : 16 ≤ L := by exact_mod_cast hx16
  have hx1 : (1 : ℝ) ≤ L := by linarith
  have hT4 : ((Ttot n L + 1 : ℕ) : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 4) + 1 := by
    have : (L : ℝ) ^ (min (c₂ / 20) (1 / 4)) ≤ (L : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (min_le_right _ _)
    push_cast; linarith
  exact small_pointwise_of_GRH h hc₁ hK₁ hc₂ hC₆ h6 hC₇ hFL h5 hA hw₀ hL16 hn hT hα
    (hL5 L hL5' _ hT4)
    (hM1 L (le_trans (by simp [hXall]) hxall)) (hM2 L (le_trans (by simp [hXall]) hxall))
    (hM3 L (le_trans (by simp [hXall]) hxall)) (hM4 L (le_trans (by simp [hXall]) hxall))
    (fun y hy => hM6 y (by
      have : 4 * Y1 ≤ (L : ℝ) := le_trans (by simp [hXall]) hxall
      linarith))
    (le_trans (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))) hxall)
    (le_trans (by simp [hXall]) hxall)

/-- **`D8TheoremRpoly2.SmallFreqStep2` from `Inputs.GRH` alone** (discharging both
`LandauPageComplex` and `NoRealZeroSmallConductor`). -/
theorem smallFreqStep2_of_GRH (h : Inputs.GRH) : D8TheoremRpoly2.SmallFreqStep2 := by
  intro c₁ K₁ c₂ C₆ C₇ hc₁ _ hK₁ _ hc₂ hC₆ h6 hC₇ hFL h7 h5
  exact smallFreqBound_of_GRH h hc₁ hK₁ hc₂ hC₆ h6 hC₇ hFL h7 h5

/-- **D8 Theorem `R^poly` (`thm:wg14-poly`) under `Inputs.GRH`**, from `P1, P5, P6, FL, P7` only
(both `LandauPageComplex` and `NoRealZeroSmallConductor` discharged). -/
theorem thmRpoly_of_GRH (h : Inputs.GRH) (h1 : DigitSums.P1) (h5 : D1Main.P5)
    (h6 : D8TheoremRpoly.P6) (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7) :
    ∃ κ : ℝ, 0 < κ ∧ D8TheoremRpoly.TheoremRpoly κ ∧ D8Coverage.ThmRpoly κ :=
  D8TheoremRpoly2.thmRpoly_of_published_small h1 h5 h6 hFL h7 (smallFreqStep2_of_GRH h)

/-- **D8 Theorem 6.31(b) (`pvcc-thm:conjC-all-n`) under `Inputs.GRH`**, with **both**
`LandauPageComplex` and `NoRealZeroSmallConductor` discharged (only the classical unconditional
inputs `VinogradovDavenport`, `P1`, `P5`, `P6`, `FL`, `P7` remain). -/
theorem theorem631c_of_GRH (h : Inputs.GRH)
    (hV : PublishedInputs.VinogradovDavenport)
    (h1 : DigitSums.P1) (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6)
    (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n → ConjCBound n L := by
  obtain ⟨κ, hκ, -, hR⟩ := thmRpoly_of_GRH h h1 h5 h6 hFL h7
  exact D8RowB2.conjC_every_large_n_B2 κ 1 hR
    (D8Windows.wsNearHalf_of 1 (D8Windows8.thmW5 1) (D8Windows8.thmW14 1))
    D8RowB2o.thmBsup
    (D8RowMidband10.midBand_one _)
    (D8RowResidual10.residual_of_vinogradov hV κ hκ 1 one_pos _ (by positivity))
    (D8CorZ.corZ_of_Vinogradov hV)

/-- **D8 Theorem 6.31, "in particular" (equal-digit-sum theorem for every large non-exceptional
`n`) under `Inputs.GRH`**, with **both** `LandauPageComplex` and `NoRealZeroSmallConductor`
discharged. -/
theorem exists631c_of_GRH (h : Inputs.GRH)
    (hV : PublishedInputs.VinogradovDavenport)
    (h1 : DigitSums.P1) (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6)
    (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n →
      ∃ p : ℕ, p.Prime ∧ p < n ∧ 1 ≤ n - p ∧ s p = s (n - p) := by
  obtain ⟨L₀, hL₀⟩ := theorem631c_of_GRH h hV h1 h5 h6 hFL h7
  refine ⟨max L₀ 1, fun L hL n hn hne => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn.1
  exact exists_of_bound hL1 hn1 (hL₀ L (le_trans (le_max_left _ _) hL) n hn hne)

/-- **Equal-digit-sum theorem from canonical `DigitSums.Inputs` hypotheses and `Inputs.GRH`**:
uses `Inputs.MMR19ThmA 2`, `Inputs.VinogradovDavenport`, and `Inputs.RosserSchoenfeldThm12`
together with `D8TheoremRpoly.P6`, `D8TheoremRpoly.FL`, `D8TheoremRpoly.P7` and `Inputs.GRH`,
with zero zero-free hypotheses remaining. -/
theorem exists631_canonical_of_GRH (h : Inputs.GRH)
    (hV : Inputs.VinogradovDavenport)
    (hMMR : Inputs.MMR19ThmA 2)
    (hRS12 : Inputs.RosserSchoenfeldThm12)
    (h6 : D8TheoremRpoly.P6)
    (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n →
      ∃ p : ℕ, p.Prime ∧ p < n ∧ 1 ≤ n - p ∧ s p = s (n - p) :=
  exists631c_of_GRH h hV (Inputs.P1_base2 hMMR) (Inputs.D1_P5 hRS12) h6 hFL h7

/-! ## 4. D8 Theorem Z and Theorem 6.48 (full asymptotic formula) from `Inputs.GRH` -/

section AsymptoticBase2

open Filter Topology
open DigitSums.D8Interfaces (e Lof Dn ThmZ)
open DigitSums.D8Asymptotic
open DigitSums.D8TheoremZProof (DeltaWP DeltaWP_nonneg kappaWP kappaWP_nonneg kappaWP_pow_le
  I1_wp_complete lam_to_tilde_Z)
open DigitSums.D8TheoremRpoly12 (master)

private lemma E1_wp_bound {A C₇ s w : ℝ} {n L kstar B : ℕ} (hA : 0 ≤ A) (hL4 : 4 ≤ L)
    (hn : n < 2 ^ L) (hC₇ : 0 ≤ C₇) (hL6 : 6 * C₇ ≤ L) (hs : s = (A + 2) * Real.log L + 10)
    (hV : 0 < D8TheoremRpoly.Vodd w) (hR : 2 / D8TheoremRpoly.Vodd w ≤ 2 * L) (hw : 1 ≤ w)
    (hks : 2 * kstar ≤ L) {Eb : ℝ}
    (hE : Eb ≤ (((kstar - 1 - B) / (B + 1) : ℕ) : ℝ))
    (h5a : Real.log 12 + (A + 2) * Real.log L + (s + 1) * Real.log w ≤ L / 2 * Real.log 2)
    (h5b : Real.log 4 + (A + 3) * Real.log L + (s + 1) * Real.log w - 0.02 * Eb ≤ 0) :
    2 / D8TheoremRpoly.Vodd w *
        (n * (C₇ * Real.exp (-s) * D8TheoremRpoly.Vodd w) + 2 * w ^ s +
          w ^ s * DeltaWP L kstar B 0) +
      2 * C₇ * Real.exp (-s) * n ≤ 3 * (2 ^ L * (L : ℝ) ^ (-A - 1)) := by
  have hx4 : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hx0 : (0 : ℝ) < L := by linarith
  set x : ℝ := (L : ℝ)
  set V := D8TheoremRpoly.Vodd w
  set R := 2 / V with hRdef
  have hR0 : 0 < R := by positivity
  set E0 := (kstar - 1) / (B + 1)
  set E := (kstar - 1 - B) / (B + 1)
  set Δd := DeltaWP L kstar B 0
  have hw0 : 0 < w := by linarith
  have hws : w ^ s = Real.exp (s * Real.log w) := by rw [Real.rpow_def_of_pos hw0]; ring_nf
  have hs1 : 0 ≤ s := by rw [hs]; have := Real.log_nonneg (show (1 : ℝ) ≤ x by linarith); positivity
  set W1 := Real.exp ((s + 1) * Real.log w)
  have hW1 : w ^ s * w = W1 := by
    rw [hws, show W1 = Real.exp (s * Real.log w + Real.log w) by simp only [W1]; ring_nf,
      Real.exp_add, Real.exp_log hw0]
  have hn' : (n : ℝ) ≤ 2 ^ L := by exact_mod_cast hn.le
  have h2L : (2 : ℝ) ^ L = 2 ^ (x / 2) * 2 ^ (x / 2) := by
    rw [← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast]
  have hxA : x ^ (-A - 1) = Real.exp (-((A + 1) * Real.log x)) := by
    rw [Real.rpow_def_of_pos hx0]; ring_nf
  have hp4 : 6 * C₇ * Real.exp (-s) * n ≤ 2 ^ L * x ^ (-A - 1) := by
    have he : Real.exp (-s) ≤ Real.exp (-((A + 2) * Real.log x)) := by
      apply Real.exp_le_exp.2; rw [hs]; linarith
    have hxA2 : Real.exp (-((A + 2) * Real.log x)) = x ^ (-A - 1) / x := by
      rw [hxA, eq_div_iff hx0.ne', ← Real.exp_log hx0, ← Real.exp_add, Real.exp_log hx0]
      congr 1; ring
    calc 6 * C₇ * Real.exp (-s) * n ≤ 6 * C₇ * (x ^ (-A - 1) / x) * 2 ^ L := by
          rw [← hxA2]; gcongr
      _ = (6 * C₇ / x) * (2 ^ L * x ^ (-A - 1)) := by ring
      _ ≤ 1 * (2 ^ L * x ^ (-A - 1)) := by gcongr; rw [div_le_one hx0]; exact hL6
      _ = _ := one_mul _
  have hk2 : (2 : ℝ) ^ kstar ≤ 2 ^ (x / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : ((2 * kstar : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hks
      push_cast at this; linarith)
  have hp5a : R * W1 * (4 + 2 * 2 ^ kstar) ≤ 2 ^ L * x ^ (-A - 1) := by
    have hexp : 12 * x * W1 ≤ x ^ (-A - 1) * 2 ^ (x / 2) := by
      have h1 : 12 * x ^ (A + 2) * W1 ≤ 2 ^ (x / 2) := by
        rw [show (12 : ℝ) = Real.exp (Real.log 12) by rw [Real.exp_log (by norm_num)],
          D8TheoremRpoly12.rpow_nat_le_exp hx0, show W1 = Real.exp ((s + 1) * Real.log w) from rfl,
          D8TheoremRpoly12.rpow_nat_le_exp (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.2; linarith
      have h2 : x ^ (A + 2) = x * (x ^ (-A - 1))⁻¹ := by
        rw [← Real.rpow_neg hx0.le, show -(-A - 1) = A + 1 by ring, show A + 2 = 1 + (A + 1) by ring,
          Real.rpow_add hx0, Real.rpow_one]
      rw [h2] at h1
      have hp : 0 < x ^ (-A - 1) := by positivity
      have : 12 * x * W1 = x ^ (-A - 1) * (12 * (x * (x ^ (-A - 1))⁻¹) * W1) := by field_simp
      rw [this]; gcongr
    have hb : 4 + 2 * (2 : ℝ) ^ kstar ≤ 6 * 2 ^ (x / 2) := by
      have : (1 : ℝ) ≤ 2 ^ (x / 2) := Real.one_le_rpow (by norm_num) (by linarith)
      linarith
    calc R * W1 * (4 + 2 * 2 ^ kstar) ≤ (2 * x) * W1 * (6 * 2 ^ (x / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hR (by positivity)) hb (by positivity) (by positivity)
      _ = (12 * x * W1) * 2 ^ (x / 2) := by ring
      _ ≤ (x ^ (-A - 1) * 2 ^ (x / 2)) * 2 ^ (x / 2) := by gcongr
      _ = 2 ^ L * x ^ (-A - 1) := by rw [h2L]; ring
  have hEE0 : E ≤ E0 := Nat.div_le_div_right (Nat.sub_le _ _)
  have hp5b : R * W1 * (2 * (x * 2 ^ L * kappaWP ^ E0)) ≤ 2 ^ L * x ^ (-A - 1) := by
    have hκE0 : 0 ≤ kappaWP ^ E0 := pow_nonneg kappaWP_nonneg E0
    have hκ_le : kappaWP ^ E0 ≤ kappaWP ^ E :=
      pow_le_pow_of_le_one kappaWP_nonneg D8TheoremZProof.kappaWP_le_one hEE0
    have hκE : kappaWP ^ E0 ≤ Real.exp (-(0.02 * Eb)) :=
      hκ_le.trans ((kappaWP_pow_le E).trans (Real.exp_le_exp.2 (by linarith)))
    have h1 : 4 * x ^ 2 * W1 * Real.exp (-(0.02 * Eb)) ≤ x ^ (-A - 1) := by
      rw [show (4 : ℝ) = Real.exp (Real.log 4) by rw [Real.exp_log (by norm_num)],
        show x ^ 2 = Real.exp (2 * Real.log x) by
          rw [← Real.rpow_natCast, D8TheoremRpoly12.rpow_nat_le_exp hx0]; push_cast; ring_nf,
        show W1 = Real.exp ((s + 1) * Real.log w) from rfl,
        hxA, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2; linarith
    calc R * W1 * (2 * (x * 2 ^ L * kappaWP ^ E0))
        ≤ (2 * x) * W1 * (2 * (x * 2 ^ L * Real.exp (-(0.02 * Eb)))) := by gcongr
      _ = 2 ^ L * (4 * x ^ 2 * W1 * Real.exp (-(0.02 * Eb))) := by ring
      _ ≤ 2 ^ L * x ^ (-A - 1) := by gcongr
  have hmain : 2 / V * (n * (C₇ * Real.exp (-s) * V) + 2 * w ^ s + w ^ s * Δd) =
      2 * C₇ * Real.exp (-s) * n + R * (2 * w ^ s + w ^ s * Δd) := by
    rw [hRdef]; field_simp; ring
  rw [hmain]
  have hΔd0 : 0 ≤ Δd := DeltaWP_nonneg _ _ _ _
  have hwW : w ^ s ≤ W1 := by rw [← hW1]; nlinarith [Real.one_le_rpow hw hs1]
  have hws0 : 0 ≤ w ^ s := by positivity
  have hbr : R * (2 * w ^ s + w ^ s * Δd) ≤
      R * W1 * (4 + 2 * 2 ^ kstar) + R * W1 * (2 * (x * 2 ^ L * kappaWP ^ E0)) := by
    have hmul : w ^ s * Δd ≤ W1 * Δd := mul_le_mul_of_nonneg_right hwW hΔd0
    have hW1Δ : 0 ≤ W1 * Δd := mul_nonneg (by positivity) hΔd0
    have : 2 * w ^ s + w ^ s * Δd ≤ W1 * (4 + 2 * Δd) := by linarith
    calc R * (2 * w ^ s + w ^ s * Δd) ≤ R * (W1 * (4 + 2 * Δd)) := by gcongr
      _ = _ := by unfold Δd DeltaWP E0; simp only [Nat.sub_zero]; ring
  have h4c : 2 * C₇ * Real.exp (-s) * n + 2 * C₇ * Real.exp (-s) * n ≤
      6 * C₇ * Real.exp (-s) * n := by
    have : 0 ≤ C₇ * Real.exp (-s) * n := by positivity
    linarith
  linarith

set_option maxHeartbeats 2400000 in
/-- **D8 Theorem Z (`thm:wgZ`, `D8Interfaces.ThmZ`) under `Inputs.GRH`**, proved from
`P6`, `FL`, and `P7` only (discharging **both** `LandauPageComplex` and
`NoRealZeroSmallConductor` via `not_isSiegelZero_of_GRH`). -/
theorem thmZ_of_GRH (h : Inputs.GRH) (h6 : D8TheoremRpoly.P6) (hFL : D8TheoremRpoly.FL)
    (h7 : D8TheoremRpoly.P7) : ThmZ := by
  obtain ⟨c₂, C₆', hc₂, hC₆'1, hP6'⟩ := h6
  obtain ⟨C₇, hC₇_nn, hFLK⟩ := hFL
  obtain ⟨w₀, hw₀⟩ := h7
  intro K A hK hA
  obtain ⟨Cw, Lw, hTS⟩ := D8RowResidual4.taylorSplit_all (K + 1) A
  set Cw' := max Cw 0 with hCw'
  have hCw'0 : 0 ≤ Cw' := le_max_right _ _
  have ha0 : 0 < c₂ / 10 := by positivity
  obtain ⟨X1, _, hM1⟩ := master (a := c₂ / 10) (b := 0) le_rfl ha0
    (1 / 4 * Real.log 2 + Cw' + Real.log C₆' + A + 2) (c := (4 : ℝ) ^ (-(c₂ / 10))) (by positivity)
  obtain ⟨X2, _, hM2⟩ := master (a := 1) (b := 1 / 10) (by norm_num) (by norm_num) (2 * A + 26)
    (c := 0.34) (by norm_num)
  obtain ⟨X3, _, hM3⟩ := master (a := 1 / 5) (b := 1 / 10) (by norm_num) (by norm_num) (A + 13)
    (c := 0.69) (by norm_num)
  obtain ⟨X4, _, hM4⟩ := master (a := 4 / 5) (b := 1 / 10) (by norm_num) (by norm_num)
    (2 * A + 26) (c := 0.002) (by norm_num)
  obtain ⟨X5, _, hM5⟩ := master (a := 1) (b := 0) le_rfl one_pos ((K + 1) ^ 2)
    (c := (1 / 100 : ℝ) ^ 2) (by norm_num)
  obtain ⟨Y1, _, hM6⟩ := master (a := c₂ / 10) (b := 0) le_rfl ha0 1 (c := 1) one_pos
  set Yw := Real.log (max 2 w₀)
  set Xall := max (max (max X1 X2) (max X3 X4))
    (max (max X5 (max (4 * Y1) (4 * Yw ^ 10))) (max (6 * C₇) 1000))
  refine ⟨100, max (max ⌈Xall⌉₊ Lw) 1000, fun n hLof α hα => ?_⟩
  set L := Lof n with hLdef
  have hL_ge_X : Xall ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hLof))
  have hL_ge_Lw : Lw ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hLof)
  have hL1000 : 1000 ≤ L := le_trans (le_max_right _ _) hLof
  have hL18 : 18 ≤ L := by omega
  have hx1000 : (1000 : ℝ) ≤ L := by exact_mod_cast hL1000
  set x : ℝ := (L : ℝ)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set lam := Real.log x
  have hlam0 : 0 ≤ lam := Real.log_nonneg hx1
  have hlam1 : 1 ≤ lam := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hn_pos : n ≠ 0 := by
    intro h0; subst h0; simp [L, Lof] at hL1000
  have hn : InRange n L := by
    constructor
    · have := Nat.pow_log_le_self 2 hn_pos
      simpa [L, Lof] using this
    · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      simpa [L, Lof] using this
  have h2L_le_2n : (2 : ℝ) ^ L ≤ 2 * n := by
    have h1 : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hn.1
    have h2 : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by rw [← pow_succ', show L - 1 + 1 = L by omega]
    linarith
  have hN3 : 3 ≤ n - 1 := by
    have : 4 ≤ 2 ^ (L - 1) := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have := hn.1; omega
  have hsq_pos : 0 < Real.sqrt (Real.log L / L) := Real.sqrt_pos.2 (div_pos (by linarith only [hlam1]) hx0)
  have hα_strict : |α| < (K + 1) * Real.sqrt (Real.log L / L) := by
    have : K * Real.sqrt (Real.log L / L) < (K + 1) * Real.sqrt (Real.log L / L) := by linarith only [hsq_pos]
    exact lt_of_le_of_lt hα this
  have hα_small : |α| ≤ 1 / 100 := by
    have h5 := hM5 x (le_trans (by simp [Xall]) hL_ge_X)
    simp only [Real.rpow_zero, mul_one, Real.rpow_one] at h5
    have hlog_le : lam ≤ (1 + lam) ^ 2 := by nlinarith only [hlam0]
    have hsq : |α| ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      calc |α| ^ 2 ≤ ((K + 1) * Real.sqrt (lam / x)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hα_strict.le 2
        _ = (K + 1) ^ 2 * (lam / x) := by rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ ≤ (K + 1) ^ 2 * (1 + lam) ^ 2 / x := by
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hx0.le
        _ ≤ (1 / 100 : ℝ) ^ 2 := by rw [div_le_iff₀ hx0]; exact h5
    nlinarith only [hsq, abs_nonneg α]
  have hα50 : dnorm (2 * α) ≤ 1 / 50 := by
    have h2α : |2 * α| ≤ 1 / 50 := by rw [abs_mul, abs_two]; linarith only [hα_small]
    have hbd := abs_le.1 h2α
    have hr0 : round (2 * α) = 0 := round_eq_zero_iff.2 ⟨by linarith only [hbd.1], by linarith only [hbd.2]⟩
    unfold dnorm; rw [hr0]; simp; linarith only [hα_small]
  set N := n - 1
  have hNlow : (2 : ℝ) ^ (L - 2) ≤ N := by
    have : 2 ^ (L - 2) ≤ N := by
      have h2 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by rw [← pow_succ']; congr 1; omega
      have : 1 ≤ 2 ^ (L - 2) := Nat.one_le_two_pow
      have := hn.1; omega
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set y := Real.log N
  have hl2 := D8TheoremRpoly13.log_two_gt
  have hylow : x / 4 ≤ y := by
    have h1 : Real.log ((2 : ℝ) ^ (L - 2)) ≤ y := Real.log_le_log (by positivity) hNlow
    rw [Real.log_pow] at h1
    have e : ((L - 2 : ℕ) : ℝ) = x - 2 := by push_cast [show 2 ≤ L by omega]; ring
    rw [e] at h1; nlinarith only [h1, hl2, hx1000]
  have hyup : y ≤ x := by
    have h1 : (N : ℝ) < 2 ^ L := by exact_mod_cast (by have := hn.2; omega : N < 2 ^ L)
    have h2 : y < Real.log ((2 : ℝ) ^ L) := Real.log_lt_log hN0 h1
    rw [Real.log_pow] at h2
    have hlt1 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    nlinarith only [h2, hlt1, hx0]
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  set ℓ := y ^ ((1 : ℝ) / 10)
  set w := Real.exp ℓ
  have hlogw : Real.log w = ℓ := Real.log_exp ℓ
  set Q := x ^ ((1 : ℝ) / 10)
  have hℓup : ℓ ≤ Q := Real.rpow_le_rpow hy0.le hyup (by norm_num)
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hx1 (by norm_num)
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hYw0 : 0 ≤ Yw := Real.log_nonneg (le_trans (by norm_num) (le_max_left _ _))
  have hℓlow : Yw ≤ ℓ := by
    have h1 : 4 * Yw ^ 10 ≤ x := le_trans (by simp [Xall]) hL_ge_X
    have h2 : Yw ^ 10 ≤ y := by linarith
    have := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hYw0, show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num,
      Real.rpow_one] at this
  have hwmax : max 2 w₀ ≤ w := by
    rw [show w = Real.exp ℓ from rfl, ← Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_left 2 w₀))]
    exact Real.exp_le_exp.2 hℓlow
  have hw2 : 2 ≤ w := le_trans (le_max_left _ _) hwmax
  have hww₀ : w₀ ≤ w := le_trans (le_max_right _ _) hwmax
  have hR : 2 / D8TheoremRpoly.Vodd w ≤ 2 * x := by
    rw [← D8TheoremRpoly6.Wratio_eq hw2]
    refine (hw₀ w hww₀).trans ?_
    have hQx : Q ≤ x := by
      calc Q ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one x
    rw [hlogw]; linarith
  have hV : 0 < D8TheoremRpoly.Vodd w := D8TheoremRpoly6.Vodd_pos w
  have hwr : D8TheoremRpoly5.WRange c₂ N w :=
    D8TheoremRpoly13.wrange_of hc₂ hN3 hy1
      (D8TheoremRpoly13.log_le_rpow_of hy1 (hM6 y (by
        have hY : 4 * Y1 ≤ x := le_trans (by simp [Xall]) hL_ge_X
        linarith)))
  set s : ℝ := (A + 2) * lam + 10 with hsdef
  have hs10 : 10 ≤ s := by
    have h0 : 0 ≤ (A + 2) * lam := by positivity
    linarith only [hsdef, h0]
  set Q5 := x ^ ((1 : ℝ) / 5)
  have hQ51 : 1 ≤ Q5 := Real.one_le_rpow hx1 (by norm_num)
  set B := ⌈Q5⌉₊
  have hBlow : Q5 ≤ B := Nat.le_ceil _
  have hBup : (B : ℝ) ≤ 2 * Q5 := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ Q5 by positivity)
    linarith only [hlt, hQ51]
  have hBw : w ^ s * w ≤ 2 ^ B := by
    have hsB := D8TheoremRpoly13.hB_of (B := B) hA.le hlam0 hQ1 rfl hℓ0 hℓup
      (hM3 x (le_trans (by simp [Xall]) hL_ge_X)) hBlow (by linarith only [hQ51])
    have e : w ^ s * w = Real.exp ((s + 1) * ℓ) := by
      rw [show w = Real.exp ℓ from rfl, ← Real.exp_mul, ← Real.exp_add]; ring_nf
    rw [e, show (2 : ℝ) ^ B = Real.exp (B * Real.log 2) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf]
    exact Real.exp_le_exp.2 hsB
  set kstar := L / 2
  have hks1 : 1 ≤ kstar := by omega
  have hks2 : 2 * kstar ≤ L := by omega
  obtain ⟨hW_P, hTail_P⟩ := hTS L hL_ge_Lw n hn α hα_strict
  set C_ts := max (16 * Real.pi ^ 2 * Real.exp 1 * (K + 1) ^ 2) ((2 * A + 10) / Real.log 2)
  set D₀ := ⌈C_ts * Real.log L⌉₊ - 1
  set P : ℕ → ℂ := fun u => ∑ k ∈ range (D₀ + 1),
    (2 * Real.pi * Complex.I * (α * D8RowMidband2.Yfun n L u)) ^ k / (k.factorial : ℂ)
  have hTail_ee : ∑ m ∈ range n, ‖ee (α * D8TheoremRpoly4.Dr n m) - P m‖ ^ 2 ≤
      2 * n * (L : ℝ) ^ (-(2 * A + 10)) := by
    refine le_trans (le_of_eq ?_) hTail_P
    refine sum_congr rfl fun m hm => ?_
    rw [D8RowResidual2.Yfun_eq_Dx hn.2 (mem_range.1 hm)]
    unfold DigitSums.ee D8TheoremRpoly4.Dr D8RowResidual2.Dx
    push_cast; rfl
  have hW_P' : D8Analytic5.W (2 ^ L) P ≤ Real.exp (Cw' * lam ^ 2) :=
    hW_P.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  have hU2 : D8TheoremRpoly.U2norm N (fun z : ℤ => ((Λ z.toNat : ℝ) : ℂ) -
      D8TheoremRpoly.LamTilde0 w z.toNat) ≤ C₆' * Real.exp (-(Real.log w ^ c₂)) := by
    have hU := P6K_lamTilde0_of_GRH h hP6' hN3 hw2 hwr.2.1 hwr.2.2
    rwa [D8TheoremRpoly5.U2norm_congr N (g := fun m => D8TheoremRpoly.LamZ m -
      D8TheoremRpoly.LamTilde0 w m)
      (fun z hz1 _ => (D8TheoremRpoly5.LamZ_sub_eq _ z hz1).symm)]
  have hStep1 : ‖DigitSums.Sn n α - ((2 / D8TheoremRpoly.Vodd w : ℝ) : ℂ) * D8TheoremRpoly6.I1 n w α‖ ≤
      2 * (2 ^ L * x ^ (-A - 1)) := by
    rw [← D8TheoremRpoly6.SwC_none_eq hw2]
    have hWratio_le : (D8TheoremRpoly.Wof w : ℝ) / (Nat.totient (D8TheoremRpoly.Wof w) : ℝ) ≤ 2 * x := by
      rw [D8TheoremRpoly6.Wratio_eq hw2]; exact hR
    have h1 := lam_to_tilde_Z hL18 hn hW_P' hTail_ee (by positivity) (fun m => D8TheoremRpoly.LamTilde0 w m)
      (c := 2 * (2 * x)) (by positivity)
      (fun m => (D8TheoremRpoly5.norm_LamTilde0_le w m).trans (by linarith))
      (by unfold D8TheoremRpoly.LamTilde0; simp)
    have hT1 : 2 ^ ((1 : ℝ) / 4) * ((n - 1 : ℕ) : ℝ) * Real.exp (Cw' * lam ^ 2) *
        D8TheoremRpoly.U2norm N (fun z : ℤ => ((Λ z.toNat : ℝ) : ℂ) - D8TheoremRpoly.LamTilde0 w z.toNat) ≤
        2 ^ L * x ^ (-A - 1) := by
      have hN_le : ((n - 1 : ℕ) : ℝ) ≤ 2 ^ L := by exact_mod_cast (by have := hn.2; omega : n - 1 ≤ 2 ^ L)
      have hlow : (4 : ℝ) ^ (-(c₂ / 10)) * x ^ (c₂ / 10) ≤ ℓ ^ c₂ := by
        rw [show ℓ = y ^ ((1 : ℝ) / 10) from rfl, ← Real.rpow_mul hy0.le,
          show (1 : ℝ) / 10 * c₂ = c₂ / 10 by ring]
        have h1' : (x / 4) ^ (c₂ / 10) ≤ y ^ (c₂ / 10) := Real.rpow_le_rpow (by positivity) hylow ha0.le
        rw [Real.div_rpow hx0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)] at h1'
        linarith
      have hM1' := hM1 x (le_trans (by simp [Xall]) hL_ge_X)
      simp only [Real.rpow_zero, mul_one] at hM1'
      have hexp_dom : 1 / 4 * Real.log 2 + Cw' * lam ^ 2 + Real.log C₆' + (A + 1) * lam ≤ ℓ ^ c₂ := by
        have hlam_sq : lam ^ 2 ≤ (1 + lam) ^ 2 := by nlinarith only [hlam0]
        have h1_sq : 1 ≤ (1 + lam) ^ 2 := by nlinarith only [hlam0]
        have hlam_sq' : lam ≤ (1 + lam) ^ 2 := by nlinarith only [hlam0]
        have hlC6 : 0 ≤ Real.log C₆' := Real.log_nonneg hC₆'1
        have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hcomb : 1 / 4 * Real.log 2 + Cw' * lam ^ 2 + Real.log C₆' + (A + 1) * lam ≤
            (1 / 4 * Real.log 2 + Cw' + Real.log C₆' + A + 2) * (1 + lam) ^ 2 := by
          have c1 : 1 / 4 * Real.log 2 ≤ 1 / 4 * Real.log 2 * (1 + lam) ^ 2 := by nlinarith only [h1_sq, hl2pos]
          have c2 : Cw' * lam ^ 2 ≤ Cw' * (1 + lam) ^ 2 := mul_le_mul_of_nonneg_left hlam_sq hCw'0
          have c3 : Real.log C₆' ≤ Real.log C₆' * (1 + lam) ^ 2 := by nlinarith only [h1_sq, hlC6]
          have c4 : (A + 1) * lam ≤ (A + 2) * (1 + lam) ^ 2 := by
            have h1 : (A + 1) * lam ≤ (A + 1) * (1 + lam) ^ 2 := mul_le_mul_of_nonneg_left hlam_sq' (by linarith only [hA])
            linarith only [h1, h1_sq]
          linarith only [c1, c2, c3, c4]
        change (1 / 4 * Real.log 2 + Cw' + Real.log C₆' + A + 2) * (1 + lam) ^ 2 ≤
            (4 : ℝ) ^ (-(c₂ / 10)) * x ^ (c₂ / 10) at hM1'
        linarith only [hcomb, hM1', hlow]
      have hprod : 2 ^ ((1 : ℝ) / 4) * Real.exp (Cw' * lam ^ 2) * (C₆' * Real.exp (-(ℓ ^ c₂))) ≤
          x ^ (-A - 1) := by
        rw [show (2 : ℝ) ^ ((1 : ℝ) / 4) = Real.exp (1 / 4 * Real.log 2) by
              rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf,
            show C₆' = Real.exp (Real.log C₆') by exact (Real.exp_log (by linarith only [hC₆'1])).symm,
            show x ^ (-A - 1) = Real.exp (-((A + 1) * lam)) by
              rw [Real.rpow_def_of_pos hx0]; congr 1; simp only [lam]; ring,
            ← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith only [hexp_dom])
      have hU2_nn := D8TheoremRpoly4.U2norm_nonneg N (fun z : ℤ => ((Λ z.toNat : ℝ) : ℂ) - D8TheoremRpoly.LamTilde0 w z.toNat)
      calc 2 ^ ((1 : ℝ) / 4) * ((n - 1 : ℕ) : ℝ) * Real.exp (Cw' * lam ^ 2) *
            D8TheoremRpoly.U2norm N (fun z : ℤ => ((Λ z.toNat : ℝ) : ℂ) - D8TheoremRpoly.LamTilde0 w z.toNat)
          ≤ 2 ^ ((1 : ℝ) / 4) * 2 ^ L * Real.exp (Cw' * lam ^ 2) * (C₆' * Real.exp (-(ℓ ^ c₂))) := by
            rw [hlogw] at hU2; gcongr
        _ = 2 ^ L * (2 ^ ((1 : ℝ) / 4) * Real.exp (Cw' * lam ^ 2) * (C₆' * Real.exp (-(ℓ ^ c₂)))) := by ring
        _ ≤ 2 ^ L * x ^ (-A - 1) := by gcongr
    have hT2 : (Real.sqrt ((2 : ℝ) ^ L * x) + 2 * (2 * x) * Real.sqrt n) *
        Real.sqrt (2 * n * x ^ (-(2 * A + 10))) ≤ 2 ^ L * x ^ (-A - 1) := by
      have hn_le : (n : ℝ) ≤ 2 ^ L := by exact_mod_cast hn.2.le
      have hsq1 : Real.sqrt ((2 : ℝ) ^ L * x) ≤ x * Real.sqrt (2 ^ L) := by
        rw [Real.sqrt_mul (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right (by
          rw [Real.sqrt_le_left hx0.le]; nlinarith only [hx1]) (Real.sqrt_nonneg _)
      have hsq2 : Real.sqrt (n : ℝ) ≤ Real.sqrt (2 ^ L) := Real.sqrt_le_sqrt hn_le
      have hsq3 : Real.sqrt (2 * n * x ^ (-(2 * A + 10))) ≤
          2 * Real.sqrt (2 ^ L) * x ^ (-(A + 5)) := by
        have h1' : 2 * (n : ℝ) * x ^ (-(2 * A + 10)) ≤ (2 * Real.sqrt (2 ^ L) * x ^ (-(A + 5))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (x ^ _),
            ← Real.rpow_mul hx0.le, show -(A + 5) * (2 : ℕ) = -(2 * A + 10) by push_cast; ring]
          have hnn : 0 ≤ x ^ (-(2 * A + 10)) := by positivity
          have h2L0 : (0 : ℝ) ≤ 2 ^ L := by positivity
          have hmul : 2 * (n : ℝ) ≤ 4 * (2 : ℝ) ^ L := by linarith only [hn_le, h2L0]
          have := mul_le_mul_of_nonneg_right hmul hnn
          linarith only [this]
        calc Real.sqrt (2 * n * x ^ (-(2 * A + 10)))
            ≤ Real.sqrt ((2 * Real.sqrt (2 ^ L) * x ^ (-(A + 5))) ^ 2) := Real.sqrt_le_sqrt h1'
          _ = 2 * Real.sqrt (2 ^ L) * x ^ (-(A + 5)) := Real.sqrt_sq (by positivity)
      have hcomb : (Real.sqrt ((2 : ℝ) ^ L * x) + 2 * (2 * x) * Real.sqrt n) *
          Real.sqrt (2 * n * x ^ (-(2 * A + 10))) ≤
          (5 * x * Real.sqrt (2 ^ L)) * (2 * Real.sqrt (2 ^ L) * x ^ (-(A + 5))) := by
        refine mul_le_mul ?_ hsq3 (Real.sqrt_nonneg _) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hsq2 (by positivity : (0 : ℝ) ≤ 4 * x)
        linarith only [hsq1, hmul]
      refine hcomb.trans ?_
      have hsqL : Real.sqrt ((2 : ℝ) ^ L) * Real.sqrt ((2 : ℝ) ^ L) = 2 ^ L :=
        Real.mul_self_sqrt (by positivity)
      have hxpow : 10 * x * x ^ (-(A + 5)) ≤ x ^ (-A - 1) := by
        have e : x * x ^ (-(A + 5)) = x ^ (-A - 1) * x ^ (-3 : ℝ) := by
          rw [show x * x ^ (-(A + 5)) = x ^ (1 : ℝ) * x ^ (-(A + 5)) by rw [Real.rpow_one],
            ← Real.rpow_add hx0, ← Real.rpow_add hx0]; ring_nf
        rw [mul_assoc, e]
        have h3 : 10 * x ^ (-3 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg hx0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            mul_comm 10, inv_mul_eq_div, div_le_one (by positivity)]
          have hx2 : 1000 ≤ x ^ 2 := by nlinarith only [hx1000]
          nlinarith only [hx1000, hx2]
        have hnn : 0 ≤ x ^ (-A - 1) := by positivity
        have := mul_le_mul_of_nonneg_left h3 hnn
        linarith only [this]
      calc (5 * x * Real.sqrt (2 ^ L)) * (2 * Real.sqrt (2 ^ L) * x ^ (-(A + 5)))
          = (Real.sqrt (2 ^ L) * Real.sqrt (2 ^ L)) * (10 * x * x ^ (-(A + 5))) := by ring
        _ = 2 ^ L * (10 * x * x ^ (-(A + 5))) := by rw [hsqL]
        _ ≤ 2 ^ L * x ^ (-A - 1) := by gcongr
    linarith only [h1, hT1, hT2]
  have hE_lower : x ^ ((4 : ℝ) / 5) / 8 - 4 ≤ (((kstar - 1 - B) / (B + 1) : ℕ) : ℝ) := by
    have hB1_pos : 0 < B + 1 := by omega
    have hB1_up : ((B + 1 : ℕ) : ℝ) ≤ 3 * Q5 := by push_cast; linarith only [hBup, hQ51]
    have e1 := D8TheoremRpoly13.nat_div_ge (kstar - 1 - B) (B + 1) hB1_pos
    have e2 : (kstar : ℝ) - 1 - B ≤ ((kstar - 1 - B : ℕ) : ℝ) := by
      have h1 := D8TheoremRpoly13.nat_sub_ge (kstar - 1) B
      have h2 := D8TheoremRpoly13.nat_sub_ge kstar 1
      push_cast at h1 h2; linarith only [h1, h2]
    have e3 : ((kstar : ℝ) - 1 - B) / (B + 1 : ℕ) ≤ ((kstar - 1 - B : ℕ) : ℝ) / (B + 1 : ℕ) :=
      div_le_div_of_nonneg_right e2 (by positivity)
    have hkr : x / 2 - 1 / 2 ≤ (kstar : ℝ) := by
      have hLle : L ≤ 2 * kstar + 1 := by omega
      have hLle' : (L : ℝ) ≤ 2 * (kstar : ℝ) + 1 := by exact_mod_cast hLle
      linarith only [hLle']
    have hQ5x : x / Q5 = x ^ ((4 : ℝ) / 5) := by
      rw [show Q5 = x ^ ((1 : ℝ) / 5) from rfl, div_eq_iff (by positivity), ← Real.rpow_add hx0]; norm_num
    have hstep : (x - 3) / (6 * Q5) - 1 ≤ ((kstar : ℝ) - 1 - B) / (B + 1 : ℕ) := by
      have hsub : ((kstar : ℝ) - 1 - B) / (B + 1 : ℕ) = ((kstar : ℝ) - 1 + 1) / (B + 1 : ℕ) - 1 := by
        have : ((B + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring
      rw [hsub]
      have hnum : (x - 3) / 2 ≤ (kstar : ℝ) - 1 + 1 := by linarith only [hkr]
      have h1 : (x - 3) / (6 * Q5) ≤ ((kstar : ℝ) - 1 + 1) / (B + 1 : ℕ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul1 : (x - 3) * ((B + 1 : ℕ) : ℝ) ≤ (x - 3) * (3 * Q5) :=
          mul_le_mul_of_nonneg_left hB1_up (by linarith only [hx1000])
        have hmul2 : (x - 3) * (3 * Q5) ≤ ((kstar : ℝ) - 1 + 1) * (6 * Q5) := by
          have := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 6 * Q5)
          linarith only [this]
        linarith only [hmul1, hmul2]
      linarith only [h1]
    have h3 : x ^ ((4 : ℝ) / 5) / 8 - 2 ≤ (x - 3) / (6 * Q5) := by
      rw [show (x - 3) / (6 * Q5) = x / Q5 / 6 - 3 / (6 * Q5) by field_simp, hQ5x]
      have h3le : 3 / (6 * Q5) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hQ51]
      have hnn : 0 ≤ x ^ ((4 : ℝ) / 5) := by positivity
      linarith only [h3le, hnn]
    linarith only [e1, e3, hstep, h3]
  have h5a : Real.log 12 + (A + 2) * lam + (s + 1) * ℓ ≤ x / 2 * Real.log 2 :=
    D8TheoremRpoly13.h5a_of hA.le hlam0 hQ1 hsdef hℓ0 hℓup
      (by have := hM2 x (le_trans (by simp [Xall]) hL_ge_X); rwa [Real.rpow_one] at this)
  have h5b : Real.log 4 + (A + 3) * lam + (s + 1) * ℓ - 0.02 * (x ^ ((4 : ℝ) / 5) / 8 - 4) ≤ 0 := by
    have hl4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith only [this]
    have h1 : (s + 1) * ℓ ≤ ((A + 2) * lam + 11) * Q :=
      mul_le_mul (by rw [hsdef]; linarith only []) hℓup hℓ0 (by positivity)
    have h2 := D8TheoremRpoly13.poly_bound hA.le hlam0 hQ1 11 (by norm_num)
    have hM4' := hM4 x (le_trans (by simp [Xall]) hL_ge_X)
    change (2 * A + 26) * (1 + lam) ^ 2 * Q ≤ 0.002 * x ^ ((4 : ℝ) / 5) at hM4'
    have hU1 : 1 ≤ (1 + lam) ^ 2 * Q := one_le_mul_of_one_le_of_one_le (by nlinarith only [hlam0]) hQ1
    have hlamQ : lam ≤ (1 + lam) ^ 2 * Q := le_trans (by nlinarith only [hlam0]) (le_mul_of_one_le_right (by positivity) hQ1)
    have hstep : Real.log 4 + (A + 3) * lam + (s + 1) * ℓ + 0.08 ≤
        (2 * A + 26) * (1 + lam) ^ 2 * Q := by linarith only [hl4, h1, h2, hU1, hlamQ]
    have hnn : 0 ≤ x ^ ((4 : ℝ) / 5) := by positivity
    linarith only [hstep, hM4', hnn]
  have hE1_bd := E1_wp_bound hA.le (by omega) hn.2 hC₇_nn (le_trans (by simp [Xall]) hL_ge_X)
    hsdef hV hR (by linarith only [hw2]) hks2 hE_lower (by rw [hlogw]; exact h5a) (by rw [hlogw]; exact h5b)
  set V := D8TheoremRpoly.Vodd w
  set So := ∑ m ∈ (range n).filter (fun m => m % 2 = 1), ee (α * D8TheoremRpoly4.Dr n m)
  have hSo : ‖So‖ ≤ n := D8TheoremRpoly11.norm_Sigma_odd_le n α
  have hws1 : 1 ≤ w ^ s := Real.one_le_rpow (by linarith only [hw2]) (by linarith only [hs10])
  have hBs : w ^ s ≤ 2 ^ B := by nlinarith only [hBw, hw2, hws1]
  obtain ⟨θ, hθ, hI1⟩ := I1_wp_complete hFLK hC₇_nn hw2 hs10 hBs hn.2 le_rfl hα50 hks1
  rw [abs_of_pos hV] at hI1
  set I1 := D8TheoremRpoly6.I1 n w α
  have hmain_I1 : ‖((2 / V : ℝ) : ℂ) * I1 - D5EveryGRH.Sodd n α‖ ≤
      2 / V * (n * (C₇ * Real.exp (-s) * V) + 2 * w ^ s + w ^ s * DeltaWP L kstar B 0) +
        2 * C₇ * Real.exp (-s) * n := by
    rw [D8TheoremRpoly11.Sodd_eq]
    have e : ((2 / V : ℝ) : ℂ) * I1 - 2 * So =
        ((2 / V : ℝ) : ℂ) * (I1 - (((1 + θ * C₇ * Real.exp (-s)) * V : ℝ) : ℂ) * So) +
          ((2 * θ * C₇ * Real.exp (-s) : ℝ) : ℂ) * So := by
      have hVC : (V : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
      push_cast; field_simp; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hI1 (by positivity)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have : |2 * θ * C₇ * Real.exp (-s)| ≤ 2 * C₇ * Real.exp (-s) := by
        rw [show 2 * θ * C₇ * Real.exp (-s) = θ * (2 * C₇ * Real.exp (-s)) by ring, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * C₇ * Real.exp (-s))]
        exact mul_le_of_le_one_left (by positivity) hθ
      exact mul_le_mul this hSo (norm_nonneg _) (by positivity)
  have hSn_Sodd : ‖DigitSums.Sn n α - D5EveryGRH.Sodd n α‖ ≤ 5 * (2 ^ L * x ^ (-A - 1)) := by
    have hsplit : DigitSums.Sn n α - D5EveryGRH.Sodd n α =
        (DigitSums.Sn n α - ((2 / V : ℝ) : ℂ) * I1) +
          (((2 / V : ℝ) : ℂ) * I1 - D5EveryGRH.Sodd n α) := by ring
    rw [hsplit]
    have htri := norm_add_le (DigitSums.Sn n α - ((2 / V : ℝ) : ℂ) * I1)
      (((2 / V : ℝ) : ℂ) * I1 - D5EveryGRH.Sodd n α)
    linarith only [htri, hStep1, hmain_I1, hE1_bd]
  have hSn_eq : D8Coverage.Sn n α = DigitSums.Sn n α := D8CorZ.Sn_eq n α
  have hSodd_eq : D5EveryGRH.Sodd n α = 2 * ∑ m ∈ (Ico 1 n).filter Odd, e (α * Dn n m) := by
    unfold D5EveryGRH.Sodd
    congr 1
    have hset : (range n).filter (fun m => m % 2 = 1) = (Ico 1 n).filter Odd := by
      ext m; simp only [mem_filter, mem_range, mem_Ico, Nat.odd_iff]
      exact ⟨fun ⟨hm, h1⟩ => ⟨⟨by omega, hm⟩, h1⟩, fun ⟨⟨_, hm⟩, h1⟩ => ⟨hm, h1⟩⟩
    rw [hset]; rfl
  rw [hSn_eq, ← hSodd_eq]
  refine hSn_Sodd.trans ?_
  have hxA_le : x ^ (-A - 1) ≤ x ^ (-A) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h1 : 5 * ((2 : ℝ) ^ L * x ^ (-A - 1)) ≤ 5 * (2 * n * x ^ (-A)) := by
    have : 0 ≤ x ^ (-A) := by positivity
    have : 0 ≤ x ^ (-A - 1) := by positivity
    gcongr
  have : 0 ≤ (n : ℝ) * x ^ (-A) := by positivity
  linarith

private lemma Nodd_eq_Zcount' (n : ℕ) : D5EveryGRH.Nodd n = Zcount n := by
  have h1 : D5EveryGRH.Nodd n =
      ((Finset.range n).filter (fun u => u % 2 = 1 ∧ D5TheoremG.Dz n u = 0)).card := rfl
  rw [h1]; unfold Zcount; apply congrArg Finset.card; ext m
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
    D5TheoremG.Dz, Nat.odd_iff]
  exact ⟨fun ⟨hm, hodd, hd⟩ => ⟨⟨by omega, hm⟩, hodd, by omega⟩,
    fun ⟨⟨_, hm⟩, hodd, hs⟩ => ⟨hm, hodd, by omega⟩⟩

private lemma D5Jsum_eq_D8Jsum' (n : ℕ) : D5TheoremJ.Jsum n = D8Assembly.Jsum n := by
  unfold D5TheoremJ.Jsum D8Assembly.Jsum
  rw [← sum_subset (s₁ := Ico 1 n) (s₂ := range n)
    (fun m hm => mem_range.2 (mem_Ico.1 hm).2)
    (fun m hm hnot => by
      have : m = 0 := by simp only [mem_range, mem_Ico] at hm hnot; omega
      subst this; simp)]
  refine sum_congr rfl fun m _ => ?_
  unfold D5TheoremG.Dz
  by_cases hs : s m = s (n - m)
  · simp [hs]
  · have hne : (s m : ℤ) - s (n - m) ≠ 0 := by omega
    simp [hs, hne]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- **Paper D8 Subsection 6.7, Theorem 6.48 (`pvcc-thm:asymptotic-base2`) under `Inputs.GRH`**, with
**both** `LandauPageComplex` and `NoRealZeroSmallConductor` discharged (and without
`VinogradovDavenport`, since `D8TheoremNI.thmNWith` is unconditional): depends only on `Inputs.GRH`
and the five classical unconditional inputs `P1, P5, P6, FL, P7`. -/
theorem thm_asymptotic_base2_of_GRH (h : Inputs.GRH)
    (h1 : DigitSums.P1) (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6) (hFL : D8TheoremRpoly.FL)
    (h7 : D8TheoremRpoly.P7) :
    (∀ k : ℕ, Odd k → D8Coverage.primeSum (2 ^ k - 1) = 0 ∧ Zcount (2 ^ k - 1) = 0) ∧
    (∀ m : ℕ, 2 ≤ m → D8Coverage.primeSum (4 ^ m) = 0 ∧ Zcount (4 ^ m) = 0) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L →
      |D8Coverage.primeSum n - 2 * (Zcount n : ℝ)| ≤ C * n / (L : ℝ) ∧
      (NonExc n → |D8Coverage.primeSum n / (2 * (Zcount n : ℝ)) - 1| ≤ 18 * C / Real.sqrt L)) := by
  refine ⟨fun _ hk => exc_mersenne_zero hk, fun _ hm => exc_four_pow_zero hm, ?_⟩
  have hZ : ThmZ := thmZ_of_GRH h h6 hFL h7
  obtain ⟨κ₀, hκ₀, ⟨hRpolyA, _⟩, _⟩ := thmRpoly_of_GRH h h1 h5 h6 hFL h7
  set κ := min κ₀ (1 / 4 : ℝ)
  have hκ0 : 0 < κ := lt_min hκ₀ (by norm_num)
  have hκ4 : κ ≤ 1 / 4 := min_le_right _ _
  have hκ_le : κ ≤ κ₀ := min_le_left _ _
  set C_IV : ℝ := 3 * 2 ^ 90
  have hT₂ : ∃ L₁ : ℕ, ∀ L ≥ L₁, D8RowB2.T2B2 L ≤ C_IV * Real.log L ^ 4 :=
    ⟨3, fun L hL => D8RowB2.T2B2_le L (by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have : (3 : ℝ) ≤ L := by exact_mod_cast hL
      linarith [Real.exp_one_lt_d9])⟩
  obtain ⟨Lc, hc⟩ := D8Coverage.coverage κ C_IV 1 D8RowB2.T2B2 hT₂
  obtain ⟨CR1, hR1⟩ := hRpolyA
  obtain ⟨LR1, hLR1⟩ := hR1 1 le_rfl
  obtain ⟨LW2, hLW2⟩ := D8Windows.wsNearHalf_of 1 (D8Windows8.thmW5 1) (D8Windows8.thmW14 1)
  have hK2 : (2 : ℝ) ^ 34 * 11 ≤ (2 ^ 19) ^ 2 := by norm_num
  obtain ⟨CA2, hCA2_nn, LA2, hLA2⟩ :=
    D8AsymptoticWired.asymptotic_of_half_bound hZ hκ0 (by norm_num : (0 : ℝ) < 2 ^ 19) hK2 zero_le_one
  have ev_eta2 : ∀ᶠ L : ℕ in atTop, D8Assembly.eta (2 ^ 19) L < 0.04 :=
    (tendsto_order.1 (D8Assembly.tendsto_eta (2 ^ 19))).2 0.04 (by norm_num)
  obtain ⟨Lη2, hLη2⟩ := eventually_atTop.1 ev_eta2
  obtain ⟨LB3, hLB3⟩ := D8RowB2.corB2_of_thmB D8RowB2o.thmBsup
  have hK3 : (2 : ℝ) ^ 34 * 11 ≤ (2 ^ 17 * Real.sqrt 11) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨CA3, hCA3_nn, LA3, hLA3⟩ :=
    D8AsymptoticWired.asymptotic_of_half_bound hZ hκ0 (by positivity) hK3 (by norm_num : (0 : ℝ) ≤ 4)
  obtain ⟨CM4, hCM4_nn, LM4, hLM4⟩ := D8RowMidband10.midBand_one (C_IV + 1)
  have hK4 : (2 : ℝ) ^ 34 * 11 ≤ (5 * 10 ^ 5) ^ 2 := by norm_num
  obtain ⟨CA4, hCA4_nn, LA4, hLA4⟩ :=
    D8AsymptoticWired.asymptotic_of_half_bound hZ hκ0 (by norm_num) hK4 hCM4_nn
  obtain ⟨Lcfg5, hcfg5⟩ := D8RowResidual.row5_config (C₀ := C_IV + 1) (C₄ := 1) hκ0 (by positivity) one_pos
  obtain ⟨Ch5, LH5, hLH5⟩ := D8RowResidual10.propHbot κ hκ0 hκ4
  have hPeel5 : D8RowResidual.PeelTransfer κ 1 :=
    D8RowResidual2.peelTransfer_of_taylor hκ0 one_pos (D8RowResidual4.taylorSplit_all _ _)
  obtain ⟨CM5, hCM5_nn, LP5, hLP5⟩ := hPeel5 Ch5
  obtain ⟨CA5, hCA5_nn, LA5, hLA5⟩ :=
    D8AsymptoticWired.asymptotic_of_half_bound hZ hκ0 (by norm_num) hK4 hCM5_nn
  have ev_L4 : ∀ᶠ L : ℕ in atTop, (8 : ℝ) * (L : ℝ) ^ 4 ≤ 2 ^ L := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1 : ℝ) < 2)
    filter_upwards [(tendsto_order.1 h0).2 (1 / 8) (by norm_num)] with L hL
    have h2 : (0 : ℝ) < 2 ^ L := by positivity
    rw [div_lt_iff₀ h2] at hL; nlinarith
  obtain ⟨LL4, hLL4⟩ := eventually_atTop.1 ev_L4
  set C := max (max (2 * |CR1| + 1) CA2) (max CA3 (max CA4 CA5))
  have hC_nn : 0 ≤ C := le_trans (by positivity) (le_trans (le_max_left _ _) (le_max_left _ _))
  set L₀ := max (max (max Lc LR1) (max (max LW2 LA2) Lη2))
    (max (max (max LB3 LA3) (max LM4 LA4)) (max (max (max Lcfg5 LH5) (max LP5 LA5)) (max LL4 100)))
  refine ⟨C, hC_nn, L₀, fun L hL n hn => ?_⟩
  simp only [L₀, ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨⟨hLc, hLR1'⟩, ⟨hLW2', hLA2'⟩, hLη2'⟩, ⟨⟨hLB3', hLA3'⟩, hLM4', hLA4'⟩,
    ⟨⟨hLcfg5', hLH5'⟩, hLP5', hLA5'⟩, hLL4', hL100⟩ := hL
  have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
    exact_mod_cast (by have := hn.1; omega : 0 < n)
  have h2L_le_2n : (2 : ℝ) ^ L ≤ 2 * n := by
    have h1 : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hn.1
    have h2 : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by rw [← pow_succ', show L - 1 + 1 = L by omega]
    linarith
  have hasymp : |D8Coverage.primeSum n - 2 * (Zcount n : ℝ)| ≤ C * n / (L : ℝ) := by
    by_cases hRow1 : Row1 κ n L
    · have hTκ0 : (Ttot n L : ℝ) ≤ (L : ℝ) ^ κ₀ :=
        hRow1.trans (Real.rpow_le_rpow_of_exponent_le hL1r hκ_le)
      have hJ := hLR1 L hLR1' n hn hTκ0
      rw [D5Jsum_eq_D8Jsum', Nodd_eq_Zcount', Real.rpow_neg_one, ← div_eq_mul_inv] at hJ
      have hn2 : 2 ≤ n := le_trans (by norm_num : 2 ≤ 2 ^ 2)
        (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn.1)
      have hpp1 : D8Coverage.primeSum n ≤ D8Assembly.Jsum n := by
        rw [D8Assembly.primeSum_eq_Ico]; unfold D8Assembly.Jsum; rw [sum_filter]
        refine sum_le_sum fun u _ => ?_
        by_cases hp : u.Prime
        · rw [vonMangoldt_apply_prime hp]; by_cases hs : s u = s (n - u) <;> simp [hp, hs]
        · simp [hp]; by_cases hs : s u = s (n - u) <;> simp [hs, vonMangoldt_nonneg]
      have hpp2 : D8Assembly.Jsum n - D8Coverage.primeSum n ≤ 2 * Real.sqrt n * L :=
        le_trans (by linarith [D8Assembly.Jsum_le n]) (D8Assembly.psi_sub_theta_le_L hn2 hn.2)
      have hpp3 : 2 * Real.sqrt n * L ≤ n / (L : ℝ) := by
        have h4L4 : 4 * (L : ℝ) ^ 4 ≤ n := by linarith [hLL4 L hLL4']
        have hsq : (2 * Real.sqrt n * L) ^ 2 ≤ (n / (L : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, div_pow, le_div_iff₀ (by positivity)]
          nlinarith
        nlinarith [show 0 ≤ 2 * Real.sqrt n * L by positivity, show 0 ≤ (n : ℝ) / L by positivity]
      have hJ' : |D8Assembly.Jsum n - 2 * (Zcount n : ℝ)| ≤ 2 * |CR1| * n / (L : ℝ) := by
        refine hJ.trans ?_
        have h1' : CR1 * (2 : ℝ) ^ L ≤ |CR1| * (2 * n) :=
          mul_le_mul (le_abs_self CR1) h2L_le_2n (by positivity) (abs_nonneg _)
        rw [show 2 * |CR1| * n = |CR1| * (2 * n) by ring]
        exact div_le_div_of_nonneg_right h1' hL0.le
      have htri : |D8Coverage.primeSum n - 2 * (Zcount n : ℝ)| ≤ (2 * |CR1| + 1) * n / (L : ℝ) := by
        have hsplit : D8Coverage.primeSum n - 2 * (Zcount n : ℝ) =
            (D8Assembly.Jsum n - 2 * (Zcount n : ℝ)) - (D8Assembly.Jsum n - D8Coverage.primeSum n) := by ring
        rw [hsplit]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by linarith : 0 ≤ D8Assembly.Jsum n - D8Coverage.primeSum n)]
        have : (2 * |CR1| + 1) * n / L = 2 * |CR1| * n / L + n / L := by ring
        linarith
      refine htri.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hn_pos.le) hL0.le)
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    · have hTgt : (L : ℝ) ^ κ < (Ttot n L : ℝ) := by unfold Row1 at hRow1; push Not at hRow1; exact hRow1
      rcases hc L hLc n with r1 | r2 | r3 | r4 | r5
      · exact absurd r1 hRow1
      · have hW := hLW2 L hLW2' n hn (by
          have := D8Coverage.row2_imp_WS r2
          unfold cWS at this; norm_num at this ⊢; linarith)
        have hhalf : ∀ β : ℝ, |β| ≤ D8Assembly.eta (2 ^ 19) L → ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ 1 * n / (L : ℝ) := by
          intro β hβ; simpa using hW β (hβ.trans (hLη2 L hLη2').le)
        refine (hLA2 L hLA2' n hn hTgt hhalf).trans ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_trans (le_max_right _ _) (le_max_left _ _)) hn_pos.le) hL0.le
      · have r3' := D8Coverage.row3_imp_Tp r3
        have hNH := hLB3 L hLB3' n hn r3'.1 r3'.2
        have hhalf : ∀ β : ℝ, |β| ≤ D8Assembly.eta (2 ^ 17 * Real.sqrt 11) L → ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ 4 * n / (L : ℝ) := by
          intro β hβ
          refine (hNH β hβ).trans ?_
          exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hn_pos.le) hL0 (le_self_pow₀ hL1r (by norm_num))
        refine (hLA3 L hLA3' n hn hTgt hhalf).trans ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_right _ _)) hn_pos.le) hL0.le
      · have hNH := hLM4 L hLM4' n hn r4.1 r4.2
        have hhalf : ∀ β : ℝ, |β| ≤ D8Assembly.eta (5 * 10 ^ 5) L → ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ CM4 * n / (L : ℝ) := by
          intro β hβ
          refine (hNH β hβ).trans ?_
          exact div_le_div_of_nonneg_left (mul_nonneg hCM4_nn hn_pos.le) hL0 (le_self_pow₀ hL1r (by norm_num))
        refine (hLA4 L hLA4' n hn hTgt hhalf).trans ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_pos.le) hL0.le
      · obtain ⟨a₁, b₁, a₂, b₂, d₁, d₂, hcfg⟩ := hcfg5 L hLcfg5' n r5
        have hcfg' := hcfg
        obtain ⟨-, -, -, -, -, -, ha₂, hb₂, -, -, -, _, -, -, hT0⟩ := hcfg'
        have ht1 : 0.26 * (L : ℝ) ≤ ((a₂ + 3 * D8RowResidual.rho2 L : ℕ) : ℝ) :=
          ha₂.trans (by exact_mod_cast (by omega : a₂ ≤ a₂ + 3 * D8RowResidual.rho2 L))
        have ht2 : ((a₂ + 3 * D8RowResidual.rho2 L : ℕ) : ℝ) ≤ 0.35 * L :=
          (by exact_mod_cast (by omega : a₂ + 3 * D8RowResidual.rho2 L ≤ b₂) :
            ((a₂ + 3 * D8RowResidual.rho2 L : ℕ) : ℝ) ≤ b₂).trans hb₂
        have hH := hLH5 L hLH5' n hn (a₂ + 3 * D8RowResidual.rho2 L) ht1 ht2 hT0
        have hNH := hLP5 L hLP5' n hn a₁ b₁ a₂ b₂ d₁ d₂ hcfg hH
        have hhalf : ∀ β : ℝ, |β| ≤ D8Assembly.eta (5 * 10 ^ 5) L → ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ CM5 * n / (L : ℝ) := by
          intro β hβ
          refine (hNH β hβ).trans ?_
          exact div_le_div_of_nonneg_left (mul_nonneg hCM5_nn hn_pos.le) hL0 (le_self_pow₀ hL1r (by norm_num))
        refine (hLA5 L hLA5' n hn hTgt hhalf).trans ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_pos.le) hL0.le
  refine ⟨hasymp, fun hne => ?_⟩
  have hZlow : (2 : ℝ) ^ L / (36 * Real.sqrt L) ≤ (Zcount n : ℝ) := by
    rw [← Nodd_eq_Zcount']; exact (D8TheoremRpoly.Z_lower (by omega) hn hne).2
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hZpos : (0 : ℝ) < 2 * (Zcount n : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) ^ L / (36 * Real.sqrt L) := by positivity
    linarith
  have hrew : D8Coverage.primeSum n / (2 * (Zcount n : ℝ)) - 1 =
      (D8Coverage.primeSum n - 2 * (Zcount n : ℝ)) / (2 * (Zcount n : ℝ)) := by
    rw [sub_div, div_self hZpos.ne']
  rw [hrew, abs_div, abs_of_pos hZpos]
  have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hn.2.le
  have h2Z : (n : ℝ) / (18 * Real.sqrt L) ≤ 2 * (Zcount n : ℝ) := by
    have h1 : (2 : ℝ) ^ L / (18 * Real.sqrt L) = 2 * ((2 : ℝ) ^ L / (36 * Real.sqrt L)) := by
      field_simp; ring
    have h2 : (n : ℝ) / (18 * Real.sqrt L) ≤ (2 : ℝ) ^ L / (18 * Real.sqrt L) :=
      div_le_div_of_nonneg_right hn_lt (by positivity)
    linarith
  have hsqdiv : Real.sqrt L / (L : ℝ) = 1 / Real.sqrt L := by
    rw [div_eq_div_iff hL0.ne' hsqL.ne', one_mul, Real.mul_self_sqrt hL0.le]
  calc |D8Coverage.primeSum n - 2 * (Zcount n : ℝ)| / (2 * (Zcount n : ℝ))
      ≤ (C * n / (L : ℝ)) / ((n : ℝ) / (18 * Real.sqrt L)) :=
        div_le_div₀ (by positivity) hasymp (by positivity) h2Z
    _ = 18 * C * (Real.sqrt L / (L : ℝ)) := by field_simp
    _ = 18 * C / Real.sqrt L := by rw [hsqdiv]; ring

/-- **Canonical-inputs version of Theorem 6.48 under `Inputs.GRH`**: uses only `Inputs.GRH`,
`Inputs.MMR19ThmA 2`, `Inputs.RosserSchoenfeldThm12`, `D8TheoremRpoly.P6`, `D8TheoremRpoly.FL`,
and `D8TheoremRpoly.P7`. -/
theorem thm_asymptotic_base2_canonical_of_GRH (h : Inputs.GRH)
    (hMMR : Inputs.MMR19ThmA 2) (hRS12 : Inputs.RosserSchoenfeldThm12)
    (h6 : D8TheoremRpoly.P6) (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7) :
    (∀ k : ℕ, Odd k → D8Coverage.primeSum (2 ^ k - 1) = 0 ∧ Zcount (2 ^ k - 1) = 0) ∧
    (∀ m : ℕ, 2 ≤ m → D8Coverage.primeSum (4 ^ m) = 0 ∧ Zcount (4 ^ m) = 0) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L →
      |D8Coverage.primeSum n - 2 * (Zcount n : ℝ)| ≤ C * n / (L : ℝ) ∧
      (NonExc n → |D8Coverage.primeSum n / (2 * (Zcount n : ℝ)) - 1| ≤ 18 * C / Real.sqrt L)) :=
  thm_asymptotic_base2_of_GRH h (Inputs.P1_base2 hMMR) (Inputs.D1_P5 hRS12) h6 hFL h7

end AsymptoticBase2

end InputsFromGRH
end DigitSums

#print axioms DigitSums.InputsFromGRH.riemannZetaZerosOnLine_iff_riemannHypothesis
#print axioms DigitSums.InputsFromGRH.GRH_iff_dirichletLZerosOnLine
#print axioms DigitSums.InputsFromGRH.eulerFactor_ne_zero_of_re_pos
#print axioms DigitSums.InputsFromGRH.GRH_iff_primitiveDirichletLZerosOnLine
#print axioms DigitSums.InputsFromGRH.LFunction_ne_zero_of_half_lt_re_of_GRH
#print axioms DigitSums.InputsFromGRH.gammaFactor_ne_zero_of_re_pos
#print axioms DigitSums.InputsFromGRH.GRH_of_dirichletLNonvanishingRightOfHalf
#print axioms DigitSums.InputsFromGRH.GRH_iff_dirichletLNonvanishingRightOfHalf
#print axioms DigitSums.InputsFromGRH.riemannHypothesis_of_GRH
#print axioms DigitSums.InputsFromGRH.riemannZetaZerosOnLine_of_GRH
#print axioms DigitSums.InputsFromGRH.LFunction_ne_zero_real_of_GRH
#print axioms DigitSums.InputsFromGRH.landauPageComplex_of_GRH
#print axioms DigitSums.InputsFromGRH.noExcZero_of_GRH
#print axioms DigitSums.InputsFromGRH.noExcZeroReal_of_GRH
#print axioms DigitSums.InputsFromGRH.noExcZeroPow2_of_GRH
#print axioms DigitSums.InputsFromGRH.zeroFreeComplexDavenport_of_GRH
#print axioms DigitSums.InputsFromGRH.zeroFreeComplexDavenport_exists_of_GRH
#print axioms DigitSums.InputsFromGRH.noRealZero_ne_half_of_GRH
#print axioms DigitSums.InputsFromGRH.not_isSiegelZero_of_GRH
#print axioms DigitSums.InputsFromGRH.P6K_lamTilde0_of_GRH
#print axioms DigitSums.InputsFromGRH.smallFreq_explicit_of_GRH
#print axioms DigitSums.InputsFromGRH.small_pointwise_of_GRH
#print axioms DigitSums.InputsFromGRH.smallFreqBound_of_GRH
#print axioms DigitSums.InputsFromGRH.smallFreqStep2_of_GRH
#print axioms DigitSums.InputsFromGRH.thmRpoly_of_GRH
#print axioms DigitSums.InputsFromGRH.theorem631c_of_GRH
#print axioms DigitSums.InputsFromGRH.exists631c_of_GRH
#print axioms DigitSums.InputsFromGRH.exists631_canonical_of_GRH
#print axioms DigitSums.InputsFromGRH.thmZ_of_GRH
#print axioms DigitSums.InputsFromGRH.thm_asymptotic_base2_of_GRH
#print axioms DigitSums.InputsFromGRH.thm_asymptotic_base2_canonical_of_GRH
