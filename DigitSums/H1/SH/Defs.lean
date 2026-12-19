import Mathlib
import DigitSums.H1.Spec
/-!
# `prop:small-height` (Paper 1 v4.3, §6.3–6.4): shared definitions and the classical inputs

The paper (§6.3) uses seven classical facts (C1)–(C7). Four are declared here as literature
inputs (each a published theorem, stated as a `Prop`; nothing here is an `axiom`):

* (C1) `C1_LargeSieve`: Montgomery–Vaughan, *The large sieve*, Mathematika 20 (1973), Theorem 1
  (eq. (1.4), p. 119), whose printed constant is `N + δ⁻¹`, applied at the Farey points `a/r`,
  `r ≤ R` (spacing `δ ≥ R⁻²`, so `δ⁻¹ ≤ R²`): `∑_{r≤R} ∑*_{a mod r} |∑_{n=1}^{K} c_n e(an/r)|²
  ≤ (K + R²) ∑ |c_n|²`. (Same statement as `V36a.Item3.AdditiveLargeSieveLit`.)
* (C2) `C2_Gallagher`: P. X. Gallagher, *A large sieve density estimate near σ = 1*, Invent. Math.
  11 (1970), Lemma 1: for finitely many real frequencies `ν_i`,
  `∫_{-T}^{T} |∑ c_i e(ν_i t)|² dt ≤ π² T² ∫_ℝ |∑_{x < ν_i ≤ x + 1/(2T)} c_i|² dx`.
* (C4) `C4_PolyaVinogradov`: Iwaniec–Kowalski, *Analytic Number Theory*, Theorem 12.5:
  `|∑_{A<n≤A+K} χ(n)| ≤ C √m log m` for a non-principal character `χ` modulo `m ≥ 2`
  (here with an unspecified absolute constant `C`).
* (C6) `C6_FirstDerivTest`, `C6_SecondDerivTest`: Titchmarsh, *The Theory of the Riemann
  Zeta-Function*, 2nd ed. (1986), Lemmas 4.2 and 4.4: `|∫_a^b e^{iF}| ≤ 4/m` if `F'` is monotone
  and `|F'| ≥ m > 0`; `|∫_a^b e^{iF}| ≤ 8/√r` if `|F''| ≥ r > 0` (fixed sign).

(C3) Gauss sums, (C5) Vaughan's identity and (C7) partial summation/geometric series are proved
in Lean (Mathlib's `gaussSum`, `DirichletCharacter`, `ArithmeticFunction`).
-/

open Finset MeasureTheory Complex
open scoped ContDiff

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec (e)

/-- (C1) Montgomery–Vaughan 1973, Theorem 1 (eq. (1.4), p. 119; printed constant `N + δ⁻¹`),
at Farey fractions of order `R` (`N = K`, `δ⁻¹ ≤ R²`). -/
def C1_LargeSieve : Prop :=
  ∀ (K R : ℕ) (c : ℕ → ℂ),
    ∑ r ∈ Icc 1 R, ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
        ‖∑ n ∈ Icc 1 K, c n * e ((a : ℝ) * (n : ℝ) / (r : ℝ))‖ ^ 2
      ≤ ((K : ℝ) + (R : ℝ) ^ 2) * ∑ n ∈ Icc 1 K, ‖c n‖ ^ 2

/-- (C2) Gallagher 1970, Lemma 1 (finite sums): window `1/(2T)`, constant `π²`. -/
def C2_Gallagher : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ (s : Finset ℕ) (ν : ℕ → ℝ) (c : ℕ → ℂ),
    ∫ t in (-T)..T, ‖∑ i ∈ s, c i * e (ν i * t)‖ ^ 2
      ≤ Real.pi ^ 2 * T ^ 2 *
          ∫ x : ℝ, ‖∑ i ∈ s.filter (fun i => x < ν i ∧ ν i ≤ x + 1 / (2 * T)), c i‖ ^ 2

/-- (C4) Pólya–Vinogradov (IK, Theorem 12.5), with an absolute constant. -/
def C4_PolyaVinogradov : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
    ∀ A K : ℕ, ‖∑ n ∈ Ioc A (A + K), χ (n : ZMod m)‖ ≤ C * Real.sqrt m * Real.log m

/-- (C6) Titchmarsh, Lemma 4.2 (first derivative test). -/
def C6_FirstDerivTest : Prop :=
  ∀ (F F' : ℝ → ℝ) (a b m : ℝ), a ≤ b → 0 < m →
    (∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x) → MonotoneOn F' (Set.Icc a b) →
    ((∀ x ∈ Set.Icc a b, m ≤ F' x) ∨ (∀ x ∈ Set.Icc a b, F' x ≤ -m)) →
      ‖∫ x in a..b, Complex.exp (I * F x)‖ ≤ 4 / m

/-- (C6) Titchmarsh, Lemma 4.4 (second derivative test). -/
def C6_SecondDerivTest : Prop :=
  ∀ (F F' F'' : ℝ → ℝ) (a b r : ℝ), a ≤ b → 0 < r →
    (∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x) → (∀ x ∈ Set.Icc a b, HasDerivAt F' (F'' x) x) →
    ((∀ x ∈ Set.Icc a b, r ≤ F'' x) ∨ (∀ x ∈ Set.Icc a b, F'' x ≤ -r)) →
      ‖∫ x in a..b, Complex.exp (I * F x)‖ ≤ 8 / Real.sqrt r

/-- All classical inputs of `prop:small-height`. -/
structure Inputs : Prop where
  c1 : C1_LargeSieve
  c2 : C2_Gallagher
  c4 : C4_PolyaVinogradov
  c6a : C6_FirstDerivTest
  c6b : C6_SecondDerivTest

/-- A smooth monotone step: `ϱ = 0` on `(-∞, 0]`, `ϱ = 1` on `[1, ∞)`. -/
structure IsStep (ϱ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ϱ
  mono : Monotone ϱ
  zero : ∀ x ≤ 0, ϱ x = 0
  one : ∀ x, 1 ≤ x → ϱ x = 1

/-- The smoothed interval weight `w_I(x) = ϱ((x-L)/Δ) ϱ((U'-x)/Δ)` of `lem:mellin-sd`. -/
def wI (ϱ : ℝ → ℝ) (Δ L U' : ℝ) (x : ℝ) : ℝ := ϱ ((x - L) / Δ) * ϱ ((U' - x) / Δ)

/-- `F(x) = w_I(x) e(βx)`. -/
def Fw (ϱ : ℝ → ℝ) (Δ L U' β : ℝ) (x : ℝ) : ℂ := (wI ϱ Δ L U' x : ℂ) * e (β * x)

/-- The Mellin transform `F̃(t) = ∫_0^∞ F(x) x^{it-1} dx` (= Mathlib's `mellin F (it)`). -/
def mellinT (F : ℝ → ℂ) (t : ℝ) : ℂ := mellin F ((t : ℂ) * I)

end DigitSums.H1.SH
