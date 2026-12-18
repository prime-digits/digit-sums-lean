import Mathlib
import DigitSums.H1.Spec

/-!
# Paper 1 v3.0 headline, clause (b6) of Theorem 1 (`DigitSums.H1.SpecHeadline`), PROPOSED FOR FREEZING

STATEMENTS ONLY (definitions of `Prop`s; no theorem, no `sorry`, no axiom). Written 17 Dec 2026 by
the Duet D Lean line for the moderator to freeze (ruling of 16:00 on PR 20, QUESTION 1). The frozen
`Spec.lean` (md5 abc1fcb0cdbe47d752f639877ab4c9d0) is imported and NOT touched.

Source: `notes/duet/inputs-final-papers/v3.0/Paper1-v3.0.tex` on `main`. Line numbers below are in
that file.

Clause (b6) (l. 125-135) has two bullets:
* `headlineInterior` = first bullet = `thm:interior` (l. 2094-2100): fixed `0 < θ < 4/9`,
  `0 < σ < 1/2`, `S_f(Q, ξ) ≪ N^{1-c}` for `1/2 ≤ Q ≤ N^θ`, `h_N(ξ) ≥ N^σ`,
  `f ∈ {Λ, μ, λ, 1_P}` on `[N, 2N]`, every plain modulus in `(Q, 2Q]` with its own unit and
  interval (l. 75 and l. 2131). It reuses the frozen `Spec.interiorAt` unchanged, so it is the
  same `Prop` as `SpecFinal.interiorFinalStatement`.
* `headlineMiddleBlock` = second bullet = `cor:small-base-smooth-middle`(a), first sentence
  (l. 2849-2853). The two extra sentences of (a) (binary `j₂ = ⌊L/2⌋` Thue-Morse block, shifted
  block-base Thue-Morse) are not part of (b6) and are not stated here.

Readings chosen where the text is informal (please confirm or swap when freezing):
* `δ₀ = δ₀(θ, σ₂)` "the saving of Theorem interior": read as "there is `δ₀ > 0`" (chosen after
  `b, θ, σ₂`, before `ρ`). Any saving that `thm:interior` provides is such a `δ₀`.
* `θ ∈ (1/3, 4/9 - ε)` with `ε` arbitrary: read as `1/3 < θ < 4/9`.
* `c_min(b) = min_i (e_i log p_i) / log b` over the prime factorisation `b = ∏ p_i^{e_i}`: passed as
  a real `cm` with `IsCmin b cm`.
* `L = ⌈log_b N⌉` for an integer `N ≥ 2`: `Nat.clog b N` (least `L` with `N ≤ b^L`), which equals
  `⌈log_b N⌉` for `N ≥ 1`.
* `ε_j(n)` = the `j`-th base-`b` digit, `n / b^j mod b`. `F_J(n) = Ψ(ε_{j₁}(n), …, ε_{j₂-1}(n))`
  with `Ψ` defined on all tuples and `1`-bounded; `𝔼[F_J]` = the mean of `Ψ` over
  `{0, …, b-1}^{j₂-j₁}` (= the mean of `F_J` over `[0, b^L)`, since `j₂ ≤ L`).
* `max_{y ≤ N} max_{(a,q)=1}` encoded by choice functions `y, a` (as in `Spec.SfChoice`);
  `n ≤ y` runs over `1 ≤ n ≤ y`; `q ≤ N^θ` runs over `1 ≤ q ≤ ⌊N^θ⌋`.
-/

open Finset

noncomputable section

namespace DigitSums.H1.SpecHeadline

open DigitSums.H1.Spec

/-! ## First bullet of (b6): `thm:interior` -/

/-- Clause (b6), first bullet (= `thm:interior`, l. 2094): for every `0 < θ < 4/9`, `interiorAt θ`. -/
def headlineInterior : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 4 / 9 → interiorAt θ

/-! ## Second bullet of (b6): `cor:small-base-smooth-middle`(a) -/

/-- `c_min(b) = min_i (e_i log p_i) / log b`, as a relation. -/
def IsCmin (b : ℕ) (cm : ℝ) : Prop :=
  (∀ p ∈ b.primeFactors, cm ≤ (b.factorization p : ℝ) * Real.log p / Real.log b) ∧
  ∃ p ∈ b.primeFactors, cm = (b.factorization p : ℝ) * Real.log p / Real.log b

/-- The base-`b` digit `ε_j(n)`. -/
def digitAt (b j n : ℕ) : ℕ := n / b ^ j % b

/-- `F_J(n) = Ψ(ε_{j₁}(n), …, ε_{j₁+m-1}(n))`. -/
def blockFn (b j1 m : ℕ) (Ψ : (Fin m → ℕ) → ℂ) (n : ℕ) : ℂ :=
  Ψ (fun i => digitAt b (j1 + i) n)

/-- `𝔼[F_J]`: the mean of `Ψ` over all digit tuples in `{0, …, b-1}^m`. -/
def blockMean (b m : ℕ) (Ψ : (Fin m → ℕ) → ℂ) : ℂ :=
  (1 / (b : ℂ) ^ m) * ∑ t ∈ Fintype.piFinset (fun _ : Fin m => range b), Ψ t

/-- The left side of `cor:small-base-smooth-middle`(a) with the maxima as choice functions. -/
def middleBlockSum (f : ℕ → ℂ) (N : ℕ) (θ : ℝ) (b j1 m : ℕ) (Ψ : (Fin m → ℕ) → ℂ)
    (a y : ℕ → ℕ) : ℝ :=
  ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊,
    ‖∑ n ∈ Icc 1 (y q),
        if n ≡ a q [MOD q] then f n * (blockFn b j1 m Ψ n - blockMean b m Ψ) else 0‖

/-- Clause (b6), second bullet (= `cor:small-base-smooth-middle`(a), l. 2849): base `b ≥ 2`,
`1/3 < θ < 4/9`, `0 < σ₂ < 1/2`; there is `δ₀ > 0` such that for `0 < ρ < 2δ₀` with
`σ₂ < c_min(1-ρ)/(1+c_min)`, with `L = ⌈log_b N⌉`, `a₂ = (1 + c_min ρ)/(1 + c_min)`,
`j₂ = ⌊a₂ L⌋`, `j₁ = j₂ - ⌊ρL⌋`, there is `c = c(b, θ, ρ) > 0` with
`Σ_{q ≤ N^θ} max_{y ≤ N} max_{(a,q)=1} |Σ_{n ≤ y, n ≡ a (q)} f(n)(F_J(n) - 𝔼F_J)| ≤ K N^{1-c}`
for every `1`-bounded `Ψ` and `f ∈ {Λ, μ, λ}`. -/
def headlineMiddleBlock : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (cm : ℝ), IsCmin b cm →
  ∀ (θ σ2 : ℝ), 1 / 3 < θ → θ < 4 / 9 → 0 < σ2 → σ2 < 1 / 2 →
  ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ ρ : ℝ, 0 < ρ → ρ < 2 * δ0 → σ2 < cm * (1 - ρ) / (1 + cm) →
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ (N : ℕ), 2 ≤ N →
    ∀ (Ψ : (Fin ⌊ρ * (Nat.clog b N : ℝ)⌋₊ → ℕ) → ℂ), (∀ t, ‖Ψ t‖ ≤ 1) →
    ∀ f ∈ ({vonMangoldtC, moebiusC, liouville} : Set (ℕ → ℂ)),
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
    ∀ (y : ℕ → ℕ), (∀ q, y q ≤ N) →
      middleBlockSum f N θ b
          (⌊(1 + cm * ρ) / (1 + cm) * (Nat.clog b N : ℝ)⌋₊ - ⌊ρ * (Nat.clog b N : ℝ)⌋₊)
          ⌊ρ * (Nat.clog b N : ℝ)⌋₊ Ψ a y
        ≤ K * (N : ℝ) ^ (1 - c)

/-- The headline clause (b6) of Paper 1 v3.0 Theorem 1: both bullets. -/
def headlineB6 : Prop := headlineInterior ∧ headlineMiddleBlock

end DigitSums.H1.SpecHeadline
