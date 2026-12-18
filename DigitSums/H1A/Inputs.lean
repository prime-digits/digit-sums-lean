import Mathlib
import DigitSums.H1A.Spec

/-!
# Published Classical Inputs for Paper 1 v2 (`DigitSums.H1A.Inputs`)

Contains ONLY genuinely published classical theorems missing from Mathlib, stated
verbatim from `notes/lean-exchange/Inputs/*.lean` with full bibliographic
citations. Zero steps of our own argument appear here.
-/

namespace DigitSums.H1A.Inputs

open Finset
open scoped ENNReal BigOperators Classical

noncomputable section

/-! ## 1. Montgomery & Vaughan (2007), Theorem 12.12 (Truncated explicit formula) -/

/-- `ψ(x, χ) = Σ_{n ≤ x} χ(n) Λ(n)`. -/
def psiChi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)

/-- Multiplicity of `ρ` as a zero of `L(s, ψ)`. -/
def zeroMult {d : ℕ} (ψ : DirichletCharacter ℂ d) (ρ : ℂ) : ℕ :=
  if h : d = 0 then 0 else
  haveI : NeZero d := ⟨h⟩
  (analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat

/-- `Σ_{ρ, |γ| ≤ T} x^ρ/ρ`: nontrivial zeros `0 < β < 1`, `|γ| ≤ T` of `L(s, χ*)`. -/
def zeroTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (x T : ℝ) : ℂ :=
  ∑' ρ : ℂ, if 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T then
    (zeroMult χ.primitiveCharacter ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) else 0

/-- `E₀(χ)`: `1` for the principal character, `0` otherwise. -/
def E0 {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := if χ = 1 then 1 else 0

/-- Statement of Montgomery & Vaughan (2007), Ch. 12, Theorem 12.12, pp. 407,
formulas (12.14)–(12.17). -/
def MV_theorem_12_12 : Prop :=
  ∀ c : ℝ, 1 < c → ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ), 1 ≤ q → ∀ χ : DirichletCharacter ℂ q,
    ∃ (E₁ : ℝ → ℂ) (E₂ : ℝ → ℝ → ℂ),
      (∀ x T : ℝ, c ≤ x → 2 ≤ T →
        psiChi χ x = E0 χ * (x : ℂ) - zeroTerm χ x T + E₁ x + E₂ x T) ∧
      (∀ x : ℝ, c ≤ x →
        eVariationOn E₁ (Set.Icc c x) ≤ ENNReal.ofReal (A * Real.log (x * q) ^ 2)) ∧
      (∀ x T : ℝ, c ≤ x → 2 ≤ T →
        ‖E₂ x T‖ ≤ A * (Real.log x + x / T * Real.log (x * T * q) ^ 2)) ∧
      (∀ x T : ℝ, c ≤ x → 2 ≤ T →
        ∫ u in c..x, ‖E₂ u T‖ ≤ A * (x ^ 2 / T * Real.log (x * T * q) ^ 2))

/-- Citation: H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I.
Classical Theory*, Cambridge Studies in Advanced Mathematics 97, Cambridge University Press,
2007, Theorem 12.12, p. 407, (12.14)–(12.17). -/
axiom mv_thm_12_12 : MV_theorem_12_12

/-! ## 2. Montgomery & Vaughan (2007), Theorems 10.13 & 10.17 (Unit-height zero count) -/

/-- Zeros `ρ = β + iγ` of `L(s, χ)` with `0 < β < 1` and `|γ - t| < 1`, counted with multiplicity. -/
def windowCount {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ≥0∞ :=
  if h : q = 0 then 0 else
  haveI : NeZero q := ⟨h⟩
  ∑' ρ : ℂ, if 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| < 1 then
      ((analyticOrderAt (DirichletCharacter.LFunction χ) ρ : ℕ∞) : ℝ≥0∞) else 0

/-- Statement of Montgomery & Vaughan (2007), Section 10.2, Theorems 10.13 and 10.17, p. 351. -/
def MV_unit_window : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → χ.IsPrimitive →
    ∀ t : ℝ, windowCount χ t ≤ ENNReal.ofReal (C * Real.log (2 * q * (|t| + 2)))

/-- Citation: H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I.
Classical Theory*, Cambridge University Press, 2007, Section 10.2, Theorems 10.13 and 10.17, p. 351. -/
axiom mv_unit_window : MV_unit_window

/-! ## 3. Huxley (1975), Theorem 3, formula (1.1) (Zero density for multiples of `q₀`) -/

/-- `N(σ, T, χ)`: zeros `ρ = β + iγ` of `L(s, χ)` with `σ ≤ β ≤ 1`, `|γ| ≤ T`, with multiplicity. -/
def zeroCount {q : ℕ} (χ : DirichletCharacter ℂ q) (σ T : ℝ) : ℝ≥0∞ :=
  if h : q = 0 then 0 else
  haveI : NeZero q := ⟨h⟩
  ∑' ρ : ℂ, if σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T then
      ((analyticOrderAt (DirichletCharacter.LFunction χ) ρ : ℕ∞) : ℝ≥0∞) else 0

/-- Statement of Huxley (1975), Theorem 3, formula (1.1), p. 435. -/
def Huxley_theorem_3_eq_1_1 : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, 0 < C ∧ ∀ (Q q₀ : ℕ) (σ T : ℝ), 1 ≤ q₀ → q₀ ≤ Q →
    1 / 2 ≤ σ → σ < 1 → 2 ≤ T →
    (∑ q ∈ Finset.Icc 1 Q, if q₀ ∣ q then ∑' χ : DirichletCharacter ℂ q,
        (if χ.IsPrimitive then zeroCount χ σ T else 0) else 0) ≤
      ENNReal.ofReal (C * ((Q : ℝ) ^ 2 * T / q₀) ^ ((12 / 5) * (1 - σ) + ξ))

/-- Citation: M. N. Huxley, "Large values of Dirichlet polynomials, III",
*Acta Arith.* 26 (1975), 435–444, Theorem 3, eq. (1.1), p. 435. -/
axiom huxley_thm_3 : Huxley_theorem_3_eq_1_1

/-! ## 4. Montgomery (1969) / Inoue (2021), Lemma 1 (All-conductors zero density) -/

/-- Statement of Inoue (2021), Lemma 1, p. 282 (citing Montgomery, Invent. Math. 8 (1969), Thm 1). -/
def Inoue_lemma_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Q T σ : ℝ), 1 ≤ Q → 2 ≤ T → 1 / 2 ≤ σ → σ ≤ 1 →
    (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ∑' χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then zeroCount χ σ T else 0) ≤
      ENNReal.ofReal (C * (Q ^ 2 * T) ^ (3 * (1 - σ) / (2 - σ)) * (Real.log (2 * Q * T)) ^ 13)

/-- Citation: S. Inoue, "Some explicit formulas for partial sums of Möbius functions",
*J. Théor. Nombres Bordeaux* 33 (2021), 273–315, Lemma 1, p. 282
(H. L. Montgomery, *Invent. Math.* 8 (1969), 346–354, Theorem 1). -/
axiom inoue_lem_1 : Inoue_lemma_1

/-! ## 5. Harman & Kátai (2008), Lemma 5 (Dyadic zero-free region) -/

/-- `θ⁻¹ = 4 · 10⁴ (log q + (ℓ (log ℓ))^{3/4})`, `ℓ = log(Q(T + 3))`. -/
def hkThetaInv (q Q : ℕ) (T : ℝ) : ℝ :=
  4 * 10 ^ 4 * (Real.log q +
    (Real.log ((Q : ℝ) * (T + 3)) * Real.log (Real.log ((Q : ℝ) * (T + 3)))) ^ (3 / 4 : ℝ))

/-- `ρ` is a zero of `L(s, χ)` with `Re ρ > 1 − θ`, `|Im ρ| < T` and `ρ ≠ 1`. -/
def HKZeroInRegion (q : ℕ) {Q : ℕ} [NeZero Q] (T : ℝ) (χ : DirichletCharacter ℂ Q) (ρ : ℂ) : Prop :=
  ρ ≠ 1 ∧ DirichletCharacter.LFunction χ ρ = 0 ∧ 1 - 1 / hkThetaInv q Q T < ρ.re ∧ |ρ.im| < T

/-- Statement of Harman & Kátai (2008), Lemma 5, p. 178. -/
def HarmanKatai_lemma_5 : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ (Q : ℕ) [NeZero Q], (∃ m : ℕ, Q ∣ q ^ m) → ∀ T : ℝ, 0 < T →
    (∀ (χ₁ χ₂ : DirichletCharacter ℂ Q) (ρ₁ ρ₂ : ℂ),
        HKZeroInRegion q T χ₁ ρ₁ → HKZeroInRegion q T χ₂ ρ₂ → χ₁ = χ₂) ∧
    (∀ (χ : DirichletCharacter ℂ Q) (ρ : ℂ),
        HKZeroInRegion q T χ ρ → (∀ a : ZMod Q, (χ a).im = 0) ∧ ρ.im = 0)

/-- Citation: G. Harman and I. Kátai, "Primes with preassigned digits II",
*Acta Arith.* 133 (2008), no. 2, 171–184, Lemma 5, p. 178. -/
axiom harman_katai_lem_5 : HarmanKatai_lemma_5

/-! ## 6. Mossinghoff, Trudgian & Yang (2024), Theorem 1.1 (Zero-free region for `ζ`) -/

/-- Statement of Mossinghoff, Trudgian & Yang (2024), Theorem 1.1, p. 2. -/
def MTY_theorem_1_1 : Prop :=
  ∀ s : ℂ, 3 ≤ |s.im| →
    1 - 1 / ((55241 / 1000 : ℝ) * (Real.log |s.im|) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log |s.im|)) ^ (1 / 3 : ℝ)) ≤ s.re →
      riemannZeta s ≠ 0

/-- Citation: M. J. Mossinghoff, T. S. Trudgian and A. Yang, "Explicit zero-free regions for the
Riemann zeta-function", *Res. Number Theory* 10 (2024), no. 1, Paper No. 11, 27 pp., Theorem 1.1, p. 2. -/
axiom mty_thm_1_1 : MTY_theorem_1_1

/-! ## 7. Iwaniec (1974), Theorem 2 (Zero-free region for fixed-radical moduli) -/

/-- Statement of Iwaniec (1974), Theorem 2, pp. 97–104 (fixed-radical zero-free width). -/
def Iwaniec_thm_2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], (∀ p, p.Prime → p ∣ q → p ∣ k) →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T : ℝ, 16 ≤ T → ∀ s : ℂ,
      DirichletCharacter.LFunction χ s = 0 → |s.im| ≤ T → s.re < 1 →
        c * (Real.log (q * T) * Real.log (Real.log (q * T))) ^ (-(3 / 4 : ℝ)) ≤ 1 - s.re ∨
          (s.im = 0 ∧ χ ^ 2 = 1)

/-- Citation: H. Iwaniec, "On zeros of Dirichlet's L series",
*Invent. Math.* 23 (1974), 97–104, Theorem 2. -/
axiom iwaniec_thm_2 : Iwaniec_thm_2

/-! ## 8. Tao & Ziegler (2012), Theorem 1.11 (Finite-field Gowers inverse theorem) -/

/-- Additive derivative `Δ_h P(n) = P(n + h) - P(n)` (Definition 1.2). -/
def tzAddDeriv {V : Type} [AddCommGroup V] (h : V) (P : V → AddCircle (1 : ℝ)) : V → AddCircle (1 : ℝ) :=
  fun n => P (n + h) - P n

/-- `Δ_{h_1} ⋯ Δ_{h_k} P`. -/
def tzIterAddDeriv {V : Type} [AddCommGroup V] :
    (k : ℕ) → (Fin k → V) → (V → AddCircle (1 : ℝ)) → V → AddCircle (1 : ℝ)
  | 0, _, P => P
  | k + 1, h, P => tzAddDeriv (h 0) (tzIterAddDeriv k (Fin.tail h) P)

/-- Definition 1.2: `P : V → T` is a non-classical polynomial of degree `≤ d`. -/
def TZIsPolyLE {V : Type} [AddCommGroup V] (d : ℕ) (P : V → AddCircle (1 : ℝ)) : Prop :=
  ∀ (h : Fin (d + 1) → V) (n : V), tzIterAddDeriv (d + 1) h P n = 0

/-- Multiplicative derivative `Δ_h f(n) = f(n + h) \overline{f(n)}`. -/
def tzMulDeriv {V : Type} [AddCommGroup V] (h : V) (f : V → ℂ) : V → ℂ :=
  fun n => f (n + h) * starRingEnd ℂ (f n)

/-- `Δ_{h_1} ⋯ Δ_{h_k} f`. -/
def tzIterMulDeriv {V : Type} [AddCommGroup V] : (k : ℕ) → (Fin k → V) → (V → ℂ) → V → ℂ
  | 0, _, f => f
  | k + 1, h, f => tzMulDeriv (h 0) (tzIterMulDeriv k (Fin.tail h) f)

/-- `‖f‖_{U^d(V)}`. -/
def tzGowersNorm {V : Type} [AddCommGroup V] [Fintype V] (d : ℕ) (f : V → ℂ) : ℝ :=
  ‖(∑ h : Fin d → V, ∑ n : V, tzIterMulDeriv d h f n) / (Fintype.card V : ℂ) ^ (d + 1)‖ ^
    ((1 : ℝ) / (2 : ℝ) ^ d)

/-- `e(x) = e^{2πix}` on `T = ℝ/ℤ`. -/
def tzET (a : AddCircle (1 : ℝ)) : ℂ := (AddCircle.toCircle a : ℂ)

/-- Statement of Tao & Ziegler (2012), Theorem 1.11 (GI(s) of Conjecture 1.10). -/
def TZ_thm_1_11 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ δ : ℝ, 0 < δ → ∀ s : ℕ, ∃ ε : ℝ, 0 < ε ∧
    ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Fintype V] (f : V → ℂ),
      (∀ x, ‖f x‖ ≤ 1) → δ ≤ tzGowersNorm (s + 1) f →
      ∃ P : V → AddCircle (1 : ℝ), TZIsPolyLE s P ∧
        ε ≤ ‖(∑ x : V, f x * tzET (-P x)) / (Fintype.card V : ℂ)‖

/-- Citation: T. Tao and T. Ziegler, "The inverse conjecture for the Gowers norm over finite
fields in low characteristic", *Ann. Comb.* 16 (2012), 121–188 (arXiv:1101.1469v2 p. 4),
Theorem 1.11. -/
axiom tao_ziegler_thm_1_11 : TZ_thm_1_11

end

end DigitSums.H1A.Inputs
