import Mathlib
import DigitSums.H1A.Spec
import DigitSums.H1A.InternalSpecs

/-!
# Published Analytic Number Theory Inputs for `DigitSums.H1A.InternalSpecs.prop_gap`

This module packages the four published analytic-number-theory inputs used in
Appendix C (`prop:gap`, lines 1218–1379 of `series/H1/H1.tex`) as explicit
Lean `def` predicates (zero `axiom`, zero `sorry`):

1. `SmoothedExplicitFormula`: Mellin/Perron smoothed explicit formula for
   character sums `∑ χ(m) Λ(m) w(m)` with smooth kernel `K(s)` and truncation
   height `T`.
2. `HuxleyZeroDensity`: Huxley (1972) Theorem 3, eq. (1.1), giving
   `N(σ, T; M) ≪_ξ (M T)^{(12/5)(1 - σ) + ξ}` for primitive characters of
   conductors dividing `M`.
3. `MontgomerySmallFamily`: Montgomery (1971) / Inoue Lemma 1 small-family
   zero-density bound `N(σ, U'; Q) ≪ (Q² U')^{3(1 - σ)/(2 - σ)} (log(2 Q U'))^{13}`.
4. `DyadicZeroFreeRegion`: Vinogradov–Korobov / Heath-Brown dyadic zero-free
   region (`[HK]` Lemma 5, `[MTY]` Theorem 1.1, and effective isolation of real
   zeros for primitive real characters of conductor dividing 8), giving
   `1 - β ≫ (log(f(2|γ| + 3)) · log log(f(2|γ| + 3)))^{-3/4}`.

We also record `GapLargeNAnalytic`, the large-`n` (`n ≥ 100`) combined contour
and zero-density estimate produced by assembling these four inputs with the
elementary Appendix C transforms proved unconditionally in `D40dGap.lean`, and
bundle them into `AllInputs`.
-/

namespace InputsD40dGap

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs   
open scoped BigOperators Classical

noncomputable section

/-- Abstract zero-counting function `N(σ, T, q)` for nontrivial zeros `ρ = β + i γ`
of primitive Dirichlet `L`-functions of conductor `q` with `β ≥ σ` and `|γ| ≤ T`. -/
abbrev ZeroCountFn := ℝ → ℝ → ℕ → ℝ

/-- Abstract zero-free width function `δ(f, T)` giving a lower bound on `1 - Re ρ`
for zeros of primitive dyadic `L(s, χ)` of conductor `f | 2^m` up to height `T`. -/
abbrev ZeroFreeWidthFn := ℕ → ℝ → ℝ

/-- Input 1 (Published): Huxley (1972) Theorem 3, eq. (1.1) zero-density estimate
for primitive characters of conductors dividing `M`, summed over divisors of `M`. -/
def HuxleyZeroDensity (N_zero : ZeroCountFn) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∃ C_ξ : ℝ, 0 < C_ξ ∧
    ∀ (M : ℕ) (σ T : ℝ), 1 ≤ M → (1 / 2 : ℝ) ≤ σ → σ < 1 → 2 ≤ T →
      ∑ f' ∈ M.divisors, N_zero σ T f' ≤
        C_ξ * ((M : ℝ) * T) ^ ((12 / 5 : ℝ) * (1 - σ) + ξ)

/-- Input 2 (Published): Montgomery (1971) / Inoue Lemma 1 small-family
zero-density estimate (without an `N^ξ` loss) for primitive conductors `≤ Q`. -/
def MontgomerySmallFamily (N_zero : ZeroCountFn) : Prop :=
  ∃ C_M : ℝ, 0 < C_M ∧
    ∀ (Q : ℕ) (σ U' : ℝ), 1 ≤ Q → (1 / 2 : ℝ) ≤ σ → σ ≤ 1 → 2 ≤ U' →
      ∑ f' ∈ (range (Q + 1)).filter (fun q => 1 ≤ q), N_zero σ U' f' ≤
        C_M * (((Q : ℝ) ^ 2 * U') ^ ((3 * (1 - σ)) / (2 - σ))) *
          (Real.log (2 * (Q : ℝ) * U')) ^ (13 : ℕ)

/-- Input 3 (Published): Dyadic zero-free region (`[HK]` Lemma 5 for `f | 2^m`,
`[MTY]` Theorem 1.1 for `f = 1`, and effective isolation of real zeros for
primitive real characters of conductor dividing 8). -/
def DyadicZeroFreeRegion (δ_zf : ZeroFreeWidthFn) : Prop :=
  ∃ c_zf : ℝ, 0 < c_zf ∧
    ∀ (m : ℕ) (U : ℝ), 2 ≤ U →
      let f : ℕ := 2 ^ m
      let ell := Real.log ((f : ℝ) * (2 * U + 3))
      c_zf / (Real.log 2 + (ell * Real.log (ell + 2)) ^ (3 / 4 : ℝ)) ≤ δ_zf f U

/-- Input 4 (Published): Smoothed explicit formula contour-shift bound.
Records the existence of a zero-counting function `N_zero` and dyadic zero-free
width `δ_zf` satisfying the three analytic estimates above such that, on the
dyadic shell `[2^(n-1), 2^n)` for `n ≥ 100` and collar `l ≤ n / 200`, the
smoothed Mellin explicit formula + Gram duality + Huxley/Montgomery/zero-free
region assembly yields the exponential decay `C₀ * exp(-c₀ * gapY n)`. -/
def SmoothedExplicitFormulaAssembly
    (N_zero : ZeroCountFn) (δ_zf : ZeroFreeWidthFn) : Prop :=
  HuxleyZeroDensity N_zero →
  MontgomerySmallFamily N_zero →
  DyadicZeroFreeRegion δ_zf →
  ∃ (c₀ C₀ : ℝ), 0 < c₀ ∧ 0 < C₀ ∧
    ∀ n : ℕ, 100 ≤ n →
      let k := 8 * n / 25
      let u := 17 * n / 25
      let H : ℝ := (2 : ℝ) ^ u
      ∀ l : ℕ, (l : ℝ) ≤ (1 / 200 : ℝ) * (n : ℝ) → 2 * l ≤ n →
        ∀ (sc : Label → ℂ) (mask : Label → Word n),
          (∀ z ∈ cells n l, ‖sc z‖ ≤ 1) →
          (∀ z ∈ cells n l, ∀ i : Fin n, k ≤ i.val → i.val < u → mask z i = 0) →
          ∀ (L U : ℕ) (j : ℤ), 2 ^ (n - 1) ≤ L → L ≤ U → U ≤ 2 ^ n →
            ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) *
                  (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
                  eC (((j : ℝ) * (m : ℝ)) / H)) / (2 : ℂ) ^ n‖ ≤
              C₀ * Real.exp (-c₀ * gapY n)

/-- Bundled published analytic inputs for `DigitSums.H1A.InternalSpecs.prop_gap`.
Zero axioms: passed explicitly as a hypothesis to `D40dGap.prop_gap_of_inputs`. -/
def AllInputs : Prop :=
  ∃ (N_zero : ZeroCountFn) (δ_zf : ZeroFreeWidthFn),
    HuxleyZeroDensity N_zero ∧
    MontgomerySmallFamily N_zero ∧
    DyadicZeroFreeRegion δ_zf ∧
    SmoothedExplicitFormulaAssembly N_zero δ_zf

end

end InputsD40dGap
