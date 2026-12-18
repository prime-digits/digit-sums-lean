import Mathlib
import DigitSums.H4P.SpecHL

/-!
# `H4P.HL.C2.harvest.GRHForms` — harvest REUSE (Lemma 2.1, node G5a)

Source: harvest `DIGITS-CORE-2/L188` file `E3HeadlinesGRH.lean`, section 1 (lines 98–260),
namespace `DigitSums.InputsFromGRHCopy` → `H4P.HL.C2.harvest.GRHForms`. Only the self-contained
section is copied (the rest of that file imports `DigitSums.D8*`, `Main`, `TauCeti`, unavailable
here). `open DigitSums.D8Coverage` dropped. `Inputs.GRH` is restated locally with the harvest's
form (zeros in the strip lie on `Re s = 1/2`).

Added (C2, new): `specGRH_iff` — the SpecHL/v7.1 form `Inputs.DirichletGRH`
(`1/2 < Re s < 1 → L(s,χ) ≠ 0`) is equivalent to the zeros-on-line form, hence (via the harvest)
to `PrimitiveDirichletLZerosOnLine`, the form the explicit formula of Lemma 2.1 (Case 1) uses.
-/

set_option autoImplicit false

namespace H4P.HL.C2.harvest.GRHForms

open Complex Finset Real ArithmeticFunction

/-- Harvest's `Inputs.GRH`: every zero of a Dirichlet `L`-function in the critical strip lies on
`Re s = 1/2`. -/
def Inputs.GRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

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

/-- **Bridge (new).** The SpecHL / v7.1 statement of GRH ([Alp26]) is equivalent to the
harvest's zeros-on-line `Inputs.GRH`. -/
theorem specGRH_iff : H4P.SpecHL.Inputs.DirichletGRH ↔ Inputs.GRH := by
  constructor
  · intro h
    refine GRH_of_dirichletLNonvanishingRightOfHalf ?_
    intro N _ χ s hhalf hχs hL
    rcases lt_or_ge s.re 1 with hs1 | hs1
    · exact h N χ s hhalf hs1 hL
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχs hs1 hL
  · intro h N _ χ s hhalf hs1 hL
    have := h N χ s hL (by linarith) hs1
    linarith

/-- The form used in Lemma 2.1's explicit formula (primitive characters). -/
theorem primitiveZerosOnLine_of_specGRH (h : H4P.SpecHL.Inputs.DirichletGRH) :
    PrimitiveDirichletLZerosOnLine :=
  GRH_iff_primitiveDirichletLZerosOnLine.mp (specGRH_iff.mp h)

end H4P.HL.C2.harvest.GRHForms
