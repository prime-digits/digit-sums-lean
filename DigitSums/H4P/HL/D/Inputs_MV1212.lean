import Mathlib

namespace H4P.HL.D.Inputs.MV07

/-!
# Published input: H. L. Montgomery and R. C. Vaughan, Multiplicative Number Theory I.
Classical Theory (2007), Chapter 12, Theorem 12.12 (truncated explicit formula for `ψ(x, χ)`,
every character `χ` modulo `q`, with an error split for weighted sums)

Notation of the book (Ch. 12):
* `ψ(x, χ) = Σ_{n ≤ x} χ(n) Λ(n)`;
* `E₀(χ) = 1` if `χ = χ₀` and `E₀(χ) = 0` otherwise (p. 409, after (12.21));
* the sum `Σ_{ρ, |γ| ≤ T} x^ρ/ρ` runs over the nontrivial zeros `ρ = β + iγ` of `L(s, χ*)`, `χ*`
  the primitive character inducing `χ` (the proof applies (12.6) with `χ = χ*`, and (12.3), the
  zeros of `ζ(s)`, when `χ` is principal), counted with multiplicity; the nontrivial zeros are
  those with `0 < β < 1`;
* `∫_c^x 1 |dE₁(u, χ)|` in (12.15) is the total variation of `u ↦ E₁(u, χ)` on `[c, x]`;
* the implied constants depend only on the constant `c`.
-/

open scoped ENNReal Classical

noncomputable section

/-- `ψ(x, χ) = Σ_{n ≤ x} χ(n) Λ(n)`. -/
def psiChi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)

/-- Multiplicity of `ρ` as a zero of `L(s, ψ)` (Mathlib `DirichletCharacter.LFunction`), i.e. the
order of vanishing at `ρ` (`0` if `ρ` is not a zero). -/
def zeroMult {d : ℕ} (ψ : DirichletCharacter ℂ d) (ρ : ℂ) : ℕ :=
  if h : d = 0 then 0 else
  haveI : NeZero d := ⟨h⟩
  (analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat

/-- `Σ_{ρ, |γ| ≤ T} x^ρ/ρ`: nontrivial zeros `ρ = β + iγ` (`0 < β < 1`) of `L(s, χ*)` with
`|γ| ≤ T`, counted with multiplicity (`χ*` = `χ.primitiveCharacter`; for principal `χ` it is the
character modulo `1`, whose `L`-function is `ζ`). -/
def zeroTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (x T : ℝ) : ℂ :=
  ∑' ρ : ℂ, if 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T then
    (zeroMult χ.primitiveCharacter ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) else 0

/-- `E₀(χ)`: `1` for the principal character, `0` otherwise. -/
def E0 {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := if χ = 1 then 1 else 0

/-!
@input-citation: H. L. Montgomery and R. C. Vaughan, Multiplicative Number Theory I. Classical Theory, Cambridge Studies in Advanced Mathematics 97, Cambridge University Press, Cambridge, 2007 (online 2010, doi:10.1017/CBO9780511618314).
@input-theorem: Theorem 12.12, formulas (12.14)-(12.17) (Chapter 12 "Explicit formulae", Section 12.1)
@input-page: 407
@input-quote: "For x ≥ c and T ≥ 2 there exist functions E1(x, χ) and E2(x, T, χ)" (p. 407; continues "with the following properties:" (12.14) ψ(x,χ) = E0(χ)x − Σ_{ρ,|γ|≤T} x^ρ/ρ + E1(x,χ) + E2(x,T,χ); (12.15) ∫_c^x 1|dE1(u,χ)| ≪ (log xq)^2; (12.16) E2(x,T,χ) ≪ log x + (x/T)(log xTq)^2; (12.17) ∫_c^x |E2(u,T,χ)| du ≪ (x^2/T)(log xTq)^2. Hypotheses: "Suppose that c is a constant, c > 1, and let χ be a character modulo q.")
@input-audit: UNAUDITED
Copied verbatim from the H1 line's transcription; accepted by the moderator for G11 on 2026-12-18
-/
def theorem_12_12 : Prop :=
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

end

end H4P.HL.D.Inputs.MV07
