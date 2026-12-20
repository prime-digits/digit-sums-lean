import Mathlib

-- Intake Q12390: vendored verbatim from d1220-wt/series/H4/lean/H4-LEAN/spec/proposed/Spec/H4Q.lean (md5 d3382e4b965ee6550290d499c8872647); the d1220 tree has no Spec.H4Q module.
/-!
# Frozen statement specifications for H4 Section 13 (fourth powers and quartic polynomials, every base)

Live source: `series/H4/digit_sums_polynomial_values.tex` (MD5 `13d8dddf32c59d9a50931390bdd7d38a`),
Section 13 "Fourth powers in every base" (`sec:quartic`). Pure statement definitions, no proofs.

Contents:
- `qV_t_B`: Theorem `qV-t:B` (fourth powers in every base, full digit ranges `0 ≤ n < g^ν`).
- `qVI_t_Bp`: Theorem `qVI-t:Bp` (every `N`, real polynomial twists of degree `≤ 4`).
- `qVI_t_Bp_part_fullrange`: the case `N = g^ν` of the `qVI-t:Bp` display, with the exponent written
  `C g^{(1-η)ν}` (the form proved in part (1) of its proof, l. 2938-2940). An ingredient, not a printed
  theorem by itself.
- `qVI_c_res`: Corollary `qVI-c:res` (residue classes, also along progressions; with its "in particular").
- `qVI_c_ud`: Corollary `qVI-c:ud` (uniform distribution modulo one).
- `qVII_t_C`: Theorem `qVII-t:C` (every quartic `P ∈ ℤ[x]`, `a_4 ≥ 1`, `P(n) ≥ 0` for `n ≥ 0`), the bound
  and its "Consequently" clause (Corollaries `qVI-c:res`, `qVI-c:ud` with `P(n)` in place of `n^4`).
- `qVII_t_C_part_fullrange`: the case `N = g^ν` of the `qVII-t:C` display (the form proved before the
  completion step, l. 3134). An ingredient.

Conventions. `s_g` is `(Nat.digits g n).sum`. `e(x) = exp(2πix)`. A "real polynomial of degree at most 4"
is `φ : ℝ[X]` with `φ.natDegree ≤ 4` (the zero polynomial included). For `P ∈ ℤ[X]` with `P(n) ≥ 0`,
`P(n)` is used as the natural number `(P.eval n).toNat`. The exponent `η = η(g,γ)` of `qVII-t:C` is
quantified before `P` (the theorem writes `η(g,γ)` and `C(g,γ,P)`; l. 2985 "The exponent η does not
depend on P"); likewise `η_m` before `P` in the residue-class consequence ("the exponent does not").
-/

namespace Spec.H4Q

open scoped BigOperators
open Finset

/-! ## Common objects -/

/-- Base-`g` sum of digits `s_g(n)`. -/
def digitSum (g n : ℕ) : ℕ := (Nat.digits g n).sum

/-- `e(x) = exp(2πix)`. -/
noncomputable def ePhase (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- `(g - 1) γ ∉ ℤ`. -/
def FreqOK (g : ℕ) (γ : ℝ) : Prop := ¬ ∃ k : ℤ, ((g : ℝ) - 1) * γ = (k : ℝ)

/-- `P(n)` as a natural number (exact whenever `P(n) ≥ 0`). -/
noncomputable def polyNat (P : Polynomial ℤ) (n : ℕ) : ℕ := (P.eval (n : ℤ)).toNat

/-- The quartics of Theorem `qVII-t:C`: `P = a_4x^4 + … + a_0 ∈ ℤ[x]` with `a_4 ≥ 1` and `P(n) ≥ 0` for all
integers `n ≥ 0`. -/
def QuarticOK (P : Polynomial ℤ) : Prop :=
  P.natDegree = 4 ∧ 1 ≤ P.coeff 4 ∧ ∀ n : ℕ, 0 ≤ P.eval (n : ℤ)

/-- `#{0 ≤ n < N : n ≡ b (mod q), s_g(x_n) ≡ a (mod m)}`. -/
def resCount (x : ℕ → ℕ) (g m q : ℕ) (a b : ℤ) (N : ℕ) : ℕ :=
  ((range N).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)] ∧
    (digitSum g (x n) : ℤ) ≡ a [ZMOD (m : ℤ)])).card

/-- `#{0 ≤ n < N : n ≡ b (mod q), x_n ≡ a (mod d)}`. -/
def mainCount (x : ℕ → ℕ) (d q : ℕ) (a b : ℤ) (N : ℕ) : ℕ :=
  ((range N).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)] ∧ (x n : ℤ) ≡ a [ZMOD (d : ℤ)])).card

/-- `#{0 ≤ n < N : s_g(x_n) ≡ a (mod m)}`. -/
def plainCount (x : ℕ → ℕ) (g m : ℕ) (a : ℤ) (N : ℕ) : ℕ :=
  ((range N).filter (fun n : ℕ => (digitSum g (x n) : ℤ) ≡ a [ZMOD (m : ℤ)])).card

/-- Uniform distribution modulo one (Kuipers–Niederreiter, *Uniform distribution of sequences*,
Ch. 1, Definition 1.1): for all `0 ≤ a ≤ b ≤ 1`,
`#{0 ≤ n < N : {u_n} ∈ [a, b)} / N → b - a` as `N → ∞`. -/
def UDmod1 (u : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
    Filter.Tendsto
      (fun N : ℕ =>
        (((range N).filter (fun n => a ≤ Int.fract (u n) ∧ Int.fract (u n) < b)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (b - a))

/-! ## Theorem `qV-t:B` -/

/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: 13d8dddf32c59d9a50931390bdd7d38a
@spec-lines: 1809-1814
@spec-sha256: f8700c9c4e3038dd63d1da7db36b5933d87f5b2c68314ec0febe9603cd3d4fe2
@spec-audit: UNAUDITED
@spec-label: qV-t:B
-/
def qV_t_B : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ γ : ℝ, FreqOK g γ →
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, ∀ ν : ℕ, 1 ≤ ν →
      ‖∑ n ∈ range (g ^ ν), ePhase (γ * (digitSum g (n ^ 4) : ℝ))‖ ≤
        C * (g : ℝ) ^ ((1 - η) * (ν : ℝ))

/-! ## Theorem `qVI-t:Bp` -/

/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: 13d8dddf32c59d9a50931390bdd7d38a
@spec-lines: 2902-2907
@spec-sha256: 2688d985c95bdc1505f0a2d32418d7c991198b938d07c94a7ce086714b719162
@spec-audit: UNAUDITED
@spec-label: qVI-t:Bp
-/
def qVI_t_Bp : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ γ : ℝ, FreqOK g γ →
    ∃ η' : ℝ, 0 < η' ∧ ∃ C' : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ φ : Polynomial ℝ, φ.natDegree ≤ 4 →
      ‖∑ n ∈ range N, ePhase (γ * (digitSum g (n ^ 4) : ℝ) + φ.eval (n : ℝ))‖ ≤
        C' * (N : ℝ) ^ (1 - η')

-- Part: the case `N = g^ν` of the `qVI-t:Bp` display, exponent written `C g^{(1-η)ν}` (part (1) of the
-- proof of `qVI-t:Bp`, l. 2938-2940: "sup_{deg φ ≤ 4} |∑_{n<g^ν} e(γ s_g(n^4) + φ(n))| ≤ C g^{(1-η)ν}").
/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: 13d8dddf32c59d9a50931390bdd7d38a
@spec-lines: 2902-2907
@spec-sha256: 2688d985c95bdc1505f0a2d32418d7c991198b938d07c94a7ce086714b719162
@spec-audit: UNAUDITED
@spec-label: qVI-t:Bp
-/
def qVI_t_Bp_part_fullrange : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ γ : ℝ, FreqOK g γ →
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, ∀ ν : ℕ, 1 ≤ ν → ∀ φ : Polynomial ℝ, φ.natDegree ≤ 4 →
      ‖∑ n ∈ range (g ^ ν), ePhase (γ * (digitSum g (n ^ 4) : ℝ) + φ.eval (n : ℝ))‖ ≤
        C * (g : ℝ) ^ ((1 - η) * (ν : ℝ))

/-! ## Corollary `qVI-c:res` -/

/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: 13d8dddf32c59d9a50931390bdd7d38a
@spec-lines: 2949-2955
@spec-sha256: 4cd63aa3da83574e9fbcce2055a79e3ebe658a68af9006f33a36929ceca77608
@spec-audit: UNAUDITED
@spec-label: qVI-c:res
-/
def qVI_c_res : Prop :=
  ∀ g m : ℕ, 2 ≤ g → 2 ≤ m →
    ∃ ηm : ℝ, 0 < ηm ∧ ∃ Cm : ℝ,
      (∀ (N : ℕ) (a : ℤ) (q : ℕ) (b : ℤ), 1 ≤ N → 1 ≤ q →
        |(resCount (fun n => n ^ 4) g m q a b N : ℝ) -
            ((Nat.gcd m (g - 1) : ℝ) / (m : ℝ)) *
              (mainCount (fun n => n ^ 4) (Nat.gcd m (g - 1)) q a b N : ℝ)| ≤
          Cm * (N : ℝ) ^ (1 - ηm)) ∧
      (Nat.gcd m (g - 1) = 1 →
        ∃ C : ℝ, ∀ (N : ℕ) (a : ℤ), 1 ≤ N →
          |(plainCount (fun n => n ^ 4) g m a N : ℝ) - (N : ℝ) / (m : ℝ)| ≤ C * (N : ℝ) ^ (1 - ηm))

/-! ## Corollary `qVI-c:ud` -/

/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: 13d8dddf32c59d9a50931390bdd7d38a
@spec-lines: 2962-2964
@spec-sha256: 57b6dc71372f5be0260cd02ae15a9682cca82930cf5a4ef11690a153f8b7bfd7
@spec-audit: UNAUDITED
@spec-label: qVI-c:ud
-/
def qVI_c_ud : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ α : ℝ, Irrational α →
    UDmod1 (fun n => α * (digitSum g (n ^ 4) : ℝ)) ∧
    ∀ φ : Polynomial ℝ, φ.natDegree ≤ 4 →
      UDmod1 (fun n => α * (digitSum g (n ^ 4) : ℝ) + φ.eval (n : ℝ))

/-! ## Theorem `qVII-t:C` -/

-- Part: the case `N = g^ν` of the `qVII-t:C` display, exponent written `C g^{(1-η)ν}`, with `η = η(g,γ)`
-- before `P` ("This gives the bound for N = g^ν uniformly in φ", proof of `qVII-t:C`, l. 3134).
/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: 13d8dddf32c59d9a50931390bdd7d38a
@spec-lines: 2977-2984
@spec-sha256: 091649110b2f358387e22e93fa11e2f8ad0bfd3197edb426a6716f4249445bd7
@spec-audit: UNAUDITED
@spec-label: qVII-t:C
-/
def qVII_t_C_part_fullrange : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ γ : ℝ, FreqOK g γ →
    ∃ η : ℝ, 0 < η ∧ ∀ P : Polynomial ℤ, QuarticOK P →
      ∃ C : ℝ, ∀ ν : ℕ, 1 ≤ ν → ∀ φ : Polynomial ℝ, φ.natDegree ≤ 4 →
        ‖∑ n ∈ range (g ^ ν), ePhase (γ * (digitSum g (polyNat P n) : ℝ) + φ.eval (n : ℝ))‖ ≤
          C * (g : ℝ) ^ ((1 - η) * (ν : ℝ))

/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: 13d8dddf32c59d9a50931390bdd7d38a
@spec-lines: 2977-2984
@spec-sha256: 091649110b2f358387e22e93fa11e2f8ad0bfd3197edb426a6716f4249445bd7
@spec-audit: UNAUDITED
@spec-label: qVII-t:C
-/
def qVII_t_C : Prop :=
  -- the bound, `η = η(g,γ)`, `C = C(g,γ,P)`
  (∀ g : ℕ, 2 ≤ g → ∀ γ : ℝ, FreqOK g γ →
    ∃ η : ℝ, 0 < η ∧ ∀ P : Polynomial ℤ, QuarticOK P →
      ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ φ : Polynomial ℝ, φ.natDegree ≤ 4 →
        ‖∑ n ∈ range N, ePhase (γ * (digitSum g (polyNat P n) : ℝ) + φ.eval (n : ℝ))‖ ≤
          C * (N : ℝ) ^ (1 - η)) ∧
  -- Corollary `qVI-c:res` with `P(n)` in place of `n^4`: `C_m` depends on `P`, `η_m` does not
  (∀ g m : ℕ, 2 ≤ g → 2 ≤ m →
    ∃ ηm : ℝ, 0 < ηm ∧ ∀ P : Polynomial ℤ, QuarticOK P → ∃ Cm : ℝ,
      (∀ (N : ℕ) (a : ℤ) (q : ℕ) (b : ℤ), 1 ≤ N → 1 ≤ q →
        |(resCount (polyNat P) g m q a b N : ℝ) -
            ((Nat.gcd m (g - 1) : ℝ) / (m : ℝ)) *
              (mainCount (polyNat P) (Nat.gcd m (g - 1)) q a b N : ℝ)| ≤
          Cm * (N : ℝ) ^ (1 - ηm)) ∧
      (Nat.gcd m (g - 1) = 1 →
        ∃ C : ℝ, ∀ (N : ℕ) (a : ℤ), 1 ≤ N →
          |(plainCount (polyNat P) g m a N : ℝ) - (N : ℝ) / (m : ℝ)| ≤ C * (N : ℝ) ^ (1 - ηm))) ∧
  -- Corollary `qVI-c:ud` with `P(n)` in place of `n^4`
  (∀ g : ℕ, 2 ≤ g → ∀ α : ℝ, Irrational α → ∀ P : Polynomial ℤ, QuarticOK P →
    UDmod1 (fun n => α * (digitSum g (polyNat P n) : ℝ)) ∧
    ∀ φ : Polynomial ℝ, φ.natDegree ≤ 4 →
      UDmod1 (fun n => α * (digitSum g (polyNat P n) : ℝ) + φ.eval (n : ℝ)))

end Spec.H4Q
