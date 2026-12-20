import Mathlib

-- Intake Q12390: vendored verbatim from d1220-wt/notes/round4-2026-11-25/moderator-tools/Spec.prev-reanchor-q3355/H4T.lean (md5 8af419ac1b58cba917647a7c00a7c280); the d1220 tree has no Spec.H4T module.
/-!
# Frozen Lean 4 Specifications for H4 Sections 8–9 (Audited by R2949)

Live source: `series/H4/digit_sums_polynomial_values.tex`
(MD5 `89ccc5a9b2c01b6b80165f89a4c6a800`).

Independent audit R2949 verified all 9 `@spec` declarations (covering all 7 numbered
theorems and corollaries of Sections 8–9; 0 propositions; the 6 internal lemmas
`lem:kummer-g`, `lem:lebesgue`, `lem:interval-mass`, `lem:near-diag`, `lem:strat-floor`,
`lem:fejer` are outside the theorem/proposition/corollary scope) against the live LaTeX,
verified all MD5/line-range/SHA-256 headers, checked type-compatibility with
`Spec.D34` / `Spec.H4C`, and compiled cleanly with `lean.sh`.

- Section 8: *Every degree: a carry transducer* (lines 774–1083):
  - `thm_gelfond_all_k` and `thm_gelfond_all_k_bases` (`thm:gelfond-all-k`, l. 955–965)
  - `cor_equidist` (`cor:equidist`, l. 967–973)
- Section 9: *Polynomial values at primes* (lines 1084–1323):
  - `thm_type1` (`thm:type1`, l. 1090–1099)
  - `thm_bilinear_bdg` (`thm:bilinear-bdg`, l. 1144–1150)
  - `thm_type2` (`thm:type2`, l. 1205–1214)
  - `thm_gelfond_primes` and `thm_gelfond_primes_bases` (`thm:gelfond-primes`, l. 1266–1277)
  - `cor_equidist_primes` (`cor:equidist-primes`, l. 1279–1284)

Pure statement definitions. The core helper definitions (`digitSum`, `ePhase`, `FreqOK`)
follow the exact conventions of `Spec.D34` and are defined locally so this file compiles
standalone against Mathlib. Per Section 8 (l. 777), all sums involving `s_g(P(·))` are
restricted to arguments `≥ n0Poly P`, where `P(·) ≥ 0`.
-/

namespace Spec.H4T

open scoped BigOperators
open Finset

/-! ## Core helper definitions (compatible with `Spec.D34`) -/

/-- Base-`g` sum of digits `s_g(n)` of a nonnegative integer `n`. -/
def digitSum (g n : ℕ) : ℕ :=
  (Nat.digits g n).sum

/-- Additive character `e(t) = exp(2π i t)`. -/
noncomputable def ePhase (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

/-- Non-degeneracy condition `(g - 1) γ ∉ ℤ`. -/
def FreqOK (g : ℕ) (γ : ℝ) : Prop :=
  ∀ m : ℤ, ((g : ℝ) - 1) * γ ≠ (m : ℝ)

/-- Integer polynomial `P ∈ ℤ[X]` of degree `k` with positive leading coefficient `a_k ≥ 1`. -/
def PolyPosLead (P : Polynomial ℤ) (k : ℕ) : Prop :=
  P.natDegree = k ∧ 1 ≤ P.leadingCoeff

/-- Least `n₀ ≥ 0` such that `P(n) ≥ 0` for all `n ≥ n₀` (H4 §1, §8 l. 777). -/
noncomputable def n0Poly (P : Polynomial ℤ) : ℕ :=
  sInf {n₀ : ℕ | ∀ n : ℕ, n₀ ≤ n → 0 ≤ P.eval (n : ℤ)}

/-! ## Section 8–9 analytic constants and base conditions -/

/-- Discrete Lebesgue constant `L_g = (1/g) ∑_{a=0}^{g-1} 1 / sin(π(1/(2g) + a/g))`
(Lemma 8.2, `lem:lebesgue`, l. 833–834). -/
noncomputable def lebesgueConst (g : ℕ) : ℝ :=
  (1 / (g : ℝ)) *
    ∑ a ∈ Finset.range g,
      1 / Real.sin (Real.pi * (1 / (2 * (g : ℝ)) + (a : ℝ) / (g : ℝ)))

/-- Normalized logarithmic Lebesgue constant `c₁(g) = (log L_g) / log g`
(Lemma 8.5, `lem:strat-floor`, l. 923). -/
noncomputable def c1 (g : ℕ) : ℝ :=
  Real.log (lebesgueConst g) / Real.log (g : ℝ)

/-- Weyl–BDG exponent `σ_k = max(1 / 2^(k-1), 1 / (k(k-1)))`
(eq. `eq:sigma-k`, l. 947). -/
noncomputable def sigmaK (k : ℕ) : ℝ :=
  max (1 / (2 : ℝ) ^ (k - 1)) (1 / ((k : ℝ) * ((k : ℝ) - 1)))

/-- Closed-form threshold parameter `A_k = 2(k-1) / σ_k` (l. 953). -/
noncomputable def AK (k : ℕ) : ℝ :=
  2 * ((k : ℝ) - 1) / sigmaK k

/-- Bilinear exponent `σ̃_k = max(1 / 2^(k-1), 1 / (k(k+1)))`
(eq. `eq:exponents`, l. 1122). -/
noncomputable def sigmaTildeK (k : ℕ) : ℝ :=
  max (1 / (2 : ℝ) ^ (k - 1)) (1 / ((k : ℝ) * ((k : ℝ) + 1)))

/-- Bilinear exponent `τ_k = σ_k σ̃_k / (1 + σ_k)`
(eq. `eq:exponents`, l. 1123). -/
noncomputable def tauK (k : ℕ) : ℝ :=
  sigmaK k * sigmaTildeK k / (1 + sigmaK k)

/-- Bilinear exponent `β_k = σ̃_k` for `2 ≤ k ≤ 6`, `β_k = 1 / (k + 1)` for `k ≥ 7`
(l. 1125). -/
noncomputable def betaK (k : ℕ) : ℝ :=
  if k ≤ 6 then sigmaTildeK k else 1 / ((k : ℝ) + 1)

/-- Closed-form prime threshold parameter `B_k = 2(2k-1) / τ_k` (l. 1264). -/
noncomputable def BK (k : ℕ) : ℝ :=
  2 * (2 * (k : ℝ) - 1) / tauK k

/-- Base condition of Theorem `thm:gelfond-all-k` (eq. `eq:base-cond`, l. 956–959). -/
def BaseCondAllK (k g : ℕ) : Prop :=
  1549 ≤ g ∧ 2 * ((k : ℝ) - 1) * c1 g < sigmaK k

/-- Base condition of Theorem `thm:type1` (eq. `eq:type1-cond`, l. 1091–1094). -/
def BaseCondType1 (k g : ℕ) (μ : ℝ) : Prop :=
  1549 ≤ g ∧ 2 * ((k : ℝ) - 1 + μ) * c1 g < sigmaK k * (1 - ((k : ℝ) + 1) * μ)

/-- Base condition of Theorem `thm:type2` (eq. `eq:type2-cond`, l. 1206–1209). -/
def BaseCondType2 (k g : ℕ) (μ₀ : ℝ) : Prop :=
  1549 ≤ g ∧
    2 * (2 * (k : ℝ) - 1) * c1 g < tauK k ∧
    2 * ((k : ℝ) - 1 + μ₀) * c1 g < μ₀ * betaK k

/-- Base condition of Theorem `thm:gelfond-primes` (eq. `eq:prime-base-cond`, l. 1267–1270). -/
def BaseCondPrimes (k g : ℕ) : Prop :=
  1549 ≤ g ∧ 2 * (2 * (k : ℝ) - 1) * c1 g < tauK k

/-! ## Section 8: Every degree: a carry transducer -/

/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: 89ccc5a9b2c01b6b80165f89a4c6a800
@spec-lines: 955-965
@spec-sha256: 18b4b0fd7b5255915d8f8cd1ba2f4e86aa3a8669b88860a43d8abf0c72503220
@spec-audit: AUDITED_R2949
@spec-label: thm:gelfond-all-k
-/
def thm_gelfond_all_k : Prop :=
  ∀ (k g : ℕ), 2 ≤ k → BaseCondAllK k g →
    ∀ (γ : ℝ), FreqOK g γ →
      ∃ σ : ℝ, 0 < σ ∧
        ∀ (P : Polynomial ℤ), PolyPosLead P k →
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ (N : ℕ), 1 ≤ N →
              ‖((N : ℝ) : ℂ)⁻¹ *
                ∑ n ∈ (Finset.range N).filter (fun n => n0Poly P ≤ n),
                  ePhase (γ * (digitSum g (P.eval (n : ℤ)).toNat : ℝ))‖ ≤
                C * (N : ℝ) ^ (-σ)

/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: 89ccc5a9b2c01b6b80165f89a4c6a800
@spec-lines: 955-965
@spec-sha256: 18b4b0fd7b5255915d8f8cd1ba2f4e86aa3a8669b88860a43d8abf0c72503220
@spec-audit: AUDITED_R2949
@spec-label: thm:gelfond-all-k
-/
def thm_gelfond_all_k_bases : Prop :=
  (∀ (k g : ℕ), 3 ≤ k → 2 ≤ g →
    2 * ((k : ℝ) - 1) * c1 g < sigmaK k → (10 : ℝ) ^ (20 : ℕ) < (g : ℝ)) ∧
  (∀ (k g : ℕ), 2 ≤ k → (AK k) ^ (2 * AK k) ≤ (g : ℝ) → BaseCondAllK k g)

/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: 89ccc5a9b2c01b6b80165f89a4c6a800
@spec-lines: 967-973
@spec-sha256: 4bb8963d864b067bcf6fabeee0181cd49b02a4bce7fb4f3ab444f1f9fdb81617
@spec-audit: AUDITED_R2949
@spec-label: cor:equidist
-/
def cor_equidist : Prop :=
  ∀ (k g : ℕ), 2 ≤ k → BaseCondAllK k g →
    ∀ (m : ℕ), 2 ≤ m → Nat.Coprime m (g - 1) →
      ∃ σ : ℝ, 0 < σ ∧
        ∀ (P : Polynomial ℤ), PolyPosLead P k →
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ (b : ZMod m) (N : ℕ), 1 ≤ N →
              |(((Finset.range N).filter (fun n =>
                  n0Poly P ≤ n ∧
                    (digitSum g (P.eval (n : ℤ)).toNat : ZMod m) = b)).card : ℝ) -
                (N : ℝ) / (m : ℝ)| ≤
                C * (N : ℝ) ^ (1 - σ)

/-! ## Section 9: Polynomial values at primes -/

/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: 89ccc5a9b2c01b6b80165f89a4c6a800
@spec-lines: 1090-1099
@spec-sha256: b34cf748d8b1d3a8e5e782694cd3d9d682636701e27f808c88ab3748cf7436e4
@spec-audit: AUDITED_R2949
@spec-label: thm:type1
-/
def thm_type1 : Prop :=
  ∀ (k g : ℕ) (μ : ℝ), 2 ≤ k → 0 ≤ μ → μ < 1 / ((k : ℝ) + 1) → BaseCondType1 k g μ →
    ∀ (γ : ℝ), FreqOK g γ →
      ∃ σ : ℝ, 0 < σ ∧
        ∀ (P : Polynomial ℤ), PolyPosLead P k →
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ (N : ℕ) (M : ℝ) (a : ℕ → ℂ),
              1 ≤ N → 0 ≤ M → M ≤ (N : ℝ) ^ μ → (∀ m : ℕ, ‖a m‖ ≤ 1) →
                ‖((N : ℝ) : ℂ)⁻¹ *
                  ∑ m ∈ (Finset.Icc 1 ⌊M⌋₊).filter (fun (m : ℕ) => M / 2 < (m : ℝ)),
                    a m *
                      ∑ ℓ ∈ (Finset.Icc 1 N).filter
                          (fun (ℓ : ℕ) => n0Poly P ≤ m * ℓ ∧ m * ℓ < N),
                        ePhase (γ * (digitSum g (P.eval ((m * ℓ : ℕ) : ℤ)).toNat : ℝ))‖ ≤
                  C * (N : ℝ) ^ (-σ)

/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: 89ccc5a9b2c01b6b80165f89a4c6a800
@spec-lines: 1144-1150
@spec-sha256: 63a756036b234fd5cb166a5256b51f1552341ed62cfe29a2ab6a747968c68d8b
@spec-audit: AUDITED_R2949
@spec-label: thm:bilinear-bdg
-/
def thm_bilinear_bdg : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
    ∀ (ε c₁ c₂ : ℝ), 0 < ε → 0 < c₁ → c₁ ≤ c₂ →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (P : Polynomial ℤ), PolyPosLead P k →
          ∀ (g K₁ : ℕ), 2 ≤ g → 1 ≤ K₁ →
            ∀ (M M' L : ℝ) (aM bM aL bL : ℕ),
              2 ≤ M' → M' ≤ M → 2 ≤ L →
              M ≤ (aM : ℝ) → (bM : ℝ) ≤ 2 * M →
              L ≤ (aL : ℝ) → (bL : ℝ) ≤ 2 * L →
              c₁ * M' ≤ ((Finset.Icc aM bM).card : ℝ) →
              ((Finset.Icc aM bM).card : ℝ) ≤ c₂ * M' →
              c₁ * L ≤ ((Finset.Icc aL bL).card : ℝ) →
              ((Finset.Icc aL bL).card : ℝ) ≤ c₂ * L →
              ∀ (r h₁ h₂ a : ℤ) (q_k : ℕ),
                ¬ ((g ^ K₁ : ℤ) ∣ (h₁ - h₂)) →
                1 ≤ q_k → Int.gcd a q_k = 1 →
                ((P.leadingCoeff * (h₁ - h₂) : ℤ) : ℝ) / ((g ^ K₁ : ℕ) : ℝ) =
                  (a : ℝ) / (q_k : ℝ) →
                ∀ (c : ℕ → ℂ), (∀ ℓ ∈ Finset.Icc aL bL, ‖c ℓ‖ ≤ 1) →
                  ‖(((Finset.Icc aM bM).card * (Finset.Icc aL bL).card : ℝ) : ℂ)⁻¹ *
                    ∑ ℓ ∈ Finset.Icc aL bL,
                      c ℓ *
                        ∑ m ∈ Finset.Icc aM bM,
                          ePhase (((h₁ * P.eval ((m : ℤ) * (ℓ : ℤ)) -
                              h₂ * P.eval ((m : ℤ) * ((ℓ : ℤ) + r)) : ℤ) : ℝ) /
                            ((g ^ K₁ : ℕ) : ℝ))‖ ≤
                    C * (M * L) ^ ε *
                      (M' ^ (-betaK k) + (q_k : ℝ) ^ (-tauK k) +
                        ((q_k : ℝ) / (M' * L) ^ k) ^ (tauK k) + L ^ (-tauK k))

/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: 89ccc5a9b2c01b6b80165f89a4c6a800
@spec-lines: 1205-1214
@spec-sha256: fe65f2a9eee7c4f3b8c4d18b432afb739cebfebf9d379b38b07ab18cc85f81e3
@spec-audit: AUDITED_R2949
@spec-label: thm:type2
-/
def thm_type2 : Prop :=
  ∀ (k g : ℕ) (μ₀ : ℝ), 2 ≤ k → 0 < μ₀ → μ₀ ≤ (1 : ℝ) / 2 → BaseCondType2 k g μ₀ →
    ∃ δ₁ : ℝ, 0 < δ₁ ∧
      ∀ (γ : ℝ), FreqOK g γ →
        ∃ σ : ℝ, 0 < σ ∧
          ∀ (P : Polynomial ℤ), PolyPosLead P k →
            ∃ C : ℝ, 0 ≤ C ∧
              ∀ (N : ℕ) (M L : ℝ) (aM bM aL bL : ℕ) (a b : ℕ → ℂ),
                1 ≤ N → 1 ≤ M → 1 ≤ L →
                (N : ℝ) ^ (1 - δ₁) ≤ M * L → M * L ≤ (N : ℝ) →
                (N : ℝ) ^ μ₀ ≤ M → M ≤ (N : ℝ) ^ ((1 : ℝ) / 2) →
                M ≤ (aM : ℝ) → (bM : ℝ) ≤ 2 * M →
                L ≤ (aL : ℝ) → (bL : ℝ) ≤ 2 * L →
                M * (N : ℝ) ^ (-δ₁) ≤ ((Finset.Icc aM bM).card : ℝ) →
                L * (N : ℝ) ^ (-δ₁) ≤ ((Finset.Icc aL bL).card : ℝ) →
                (∀ m ∈ Finset.Icc aM bM, ‖a m‖ ≤ 1) →
                (∀ ℓ ∈ Finset.Icc aL bL, ‖b ℓ‖ ≤ 1) →
                  ‖(((Finset.Icc aM bM).card * (Finset.Icc aL bL).card : ℝ) : ℂ)⁻¹ *
                    ∑ m ∈ Finset.Icc aM bM,
                      a m *
                        ∑ ℓ ∈ (Finset.Icc aL bL).filter (fun ℓ => n0Poly P ≤ m * ℓ),
                          b ℓ *
                            ePhase (γ * (digitSum g (P.eval ((m * ℓ : ℕ) : ℤ)).toNat : ℝ))‖ ≤
                    C * (N : ℝ) ^ (-σ)

/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: 89ccc5a9b2c01b6b80165f89a4c6a800
@spec-lines: 1266-1277
@spec-sha256: edc666089bc8b8f28b770f2e9623e7a39d9d68a4681fb81c7e0d1eeb05a4c2cd
@spec-audit: AUDITED_R2949
@spec-label: thm:gelfond-primes
-/
def thm_gelfond_primes : Prop :=
  ∀ (k g : ℕ), 2 ≤ k → BaseCondPrimes k g →
    ∀ (γ : ℝ), FreqOK g γ →
      ∃ σ : ℝ, 0 < σ ∧
        ∀ (P : Polynomial ℤ), PolyPosLead P k →
          ∃ C : ℝ, 0 ≤ C ∧
            (∀ (N : ℕ), 1 ≤ N →
              ‖((N : ℝ) : ℂ)⁻¹ *
                ∑ n ∈ (Finset.range N).filter (fun n => n0Poly P ≤ n),
                  (ArithmeticFunction.vonMangoldt n : ℂ) *
                    ePhase (γ * (digitSum g (P.eval (n : ℤ)).toNat : ℝ))‖ ≤
                C * (N : ℝ) ^ (-σ)) ∧
            (∀ (N : ℕ), 2 ≤ N →
              ‖((Nat.primeCounting N : ℝ) : ℂ)⁻¹ *
                ∑ p ∈ (Finset.range N).filter (fun p => Nat.Prime p ∧ n0Poly P ≤ p),
                  ePhase (γ * (digitSum g (P.eval (p : ℤ)).toNat : ℝ))‖ ≤
                C * (N : ℝ) ^ (-σ))

/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: 89ccc5a9b2c01b6b80165f89a4c6a800
@spec-lines: 1266-1277
@spec-sha256: edc666089bc8b8f28b770f2e9623e7a39d9d68a4681fb81c7e0d1eeb05a4c2cd
@spec-audit: AUDITED_R2949
@spec-label: thm:gelfond-primes
-/
def thm_gelfond_primes_bases : Prop :=
  (∀ (k g : ℕ), 2 ≤ k → 2 ≤ g →
    2 * (2 * (k : ℝ) - 1) * c1 g < tauK k → (10 : ℝ) ^ (73 : ℕ) < (g : ℝ)) ∧
  (∀ (k g : ℕ), 2 ≤ k → (BK k) ^ (2 * BK k) ≤ (g : ℝ) → BaseCondPrimes k g)

/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: 89ccc5a9b2c01b6b80165f89a4c6a800
@spec-lines: 1279-1284
@spec-sha256: 5a02cee91bc9cc53549429304dd84bc370c4f2cb9c4b2ceab7df75a59b47f756
@spec-audit: AUDITED_R2949
@spec-label: cor:equidist-primes
-/
def cor_equidist_primes : Prop :=
  ∀ (k g : ℕ), 2 ≤ k → BaseCondPrimes k g →
    ∀ (m : ℕ), 2 ≤ m → Nat.Coprime m (g - 1) →
      ∃ σ : ℝ, 0 < σ ∧
        ∀ (P : Polynomial ℤ), PolyPosLead P k →
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ (b : ZMod m) (N : ℕ), 1 ≤ N →
              |(((Finset.range N).filter (fun p =>
                  Nat.Prime p ∧ n0Poly P ≤ p ∧
                    (digitSum g (P.eval (p : ℤ)).toNat : ZMod m) = b)).card : ℝ) -
                (Nat.primeCounting N : ℝ) / (m : ℝ)| ≤
                C * (N : ℝ) ^ (1 - σ)

end Spec.H4T
