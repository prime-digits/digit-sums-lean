import Mathlib

-- Intake Q12390: vendored verbatim from d1220-wt/series/lean-batch2/proposed/Spec/D34.lean (md5 a34f8e295f2c0d61cd4afb0e87d05fc2); the d1220 tree has no Spec.D34 module.
/-!
# Frozen statement specifications for H4 Theorems A and C (`Spec.D34`)

Live source: `series/H4/digit_sums_polynomial_values.tex`
(MD5 `c7336bc4ac1514918c2e45a96f1cfc2e`).
Pure statement definitions (`def <name> : Prop`), no proofs.

Contents:
- `thm_1_10`: H4 Theorem 1.5 (= H4 Theorem A = D34 Theorem 1.10), with Section 1.4
  definitions of `σ_k`, `δ_1(g)`, `δ_2(g)`, `g_0(k)`, condition (1.10), eqs. (1.11)–(1.13),
  and the reconciled `L_4, …, L_10` threshold claims (lines 202–224).
- `thm_7_1`: H4 Theorem 7.1 (= H4 Theorem C(i) = D34 Theorem 7.1, `pp-thm-primes`),
  digit sums of `p^k` along primes under (7.2).
- `cor_7_2`: H4 Corollary 7.2 (= D34 Corollary 7.2, `pp-cor-residues`),
  residue classes of `s_g(p^k)`.
- `thm_7_3`: H4 Theorem 7.3 (= D34 Theorem 7.3, `pp-thm-lambda`),
  von Mangoldt weights for `n^k`.
- `thm_9_5`: H4 Theorem 9.5 (= H4 Theorem C(ii) = Q1418 Theorem 9.5, `thm:gelfond-primes`),
  cancellation for `s_g(P(p))` for general degree-`k` polynomials `P ∈ ℤ[X]`.
- `cor_9_6`: H4 Corollary 9.6 (= Q1418 Corollary 9.6, `cor:equidist-primes`),
  prime equidistribution in residue classes for `s_g(P(p))`.
-/

namespace Spec.D34

open scoped BigOperators
open Finset

/-! ## Common objects -/

/-- Base-`g` sum of digits `s_g(n)`. -/
def digitSum (g n : ℕ) : ℕ := (Nat.digits g n).sum

/-- `e(x) = exp(2πix)`. -/
noncomputable def ePhase (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- `‖x‖`, the distance from `x` to the nearest integer. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- `(g - 1) γ ∉ ℤ`. -/
def FreqOK (g : ℕ) (γ : ℝ) : Prop := ¬ ∃ k : ℤ, ((g : ℝ) - 1) * γ = (k : ℝ)

/-- The non-periodic frequencies `1 ≤ j < m` with `(g - 1) j / m ∉ ℤ`. -/
def nonPeriodicFreqs (g m : ℕ) : Finset ℕ :=
  (Finset.Ico 1 m).filter (fun j => ¬ m ∣ (g - 1) * j)

/-- `π(x) = #{p ≤ x : p prime}` for real `x`. -/
noncomputable def primeCountLe (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card

/-- `π(N) = #{p < N : p prime}` for natural `N` (strict inequality, as in Section 9). -/
def primeCountLt (N : ℕ) : ℕ :=
  ((Finset.range N).filter Nat.Prime).card

/-! ## Section 1.4 objects for H4 Theorem 1.5 (= Theorem A = D34 Theorem 1.10) -/

/-- Weyl/Vinogradov minor-arc saving exponent `σ_k` for `k ≥ 4`:
`σ_4 = 1/8`, `σ_5 = 1/16`, `σ_k = 1 / (k(k - 1))` for `k ≥ 6`. -/
noncomputable def sigmaWeyl (k : ℕ) : ℝ :=
  if k = 4 then (1 / 8 : ℝ)
  else if k = 5 then (1 / 16 : ℝ)
  else 1 / ((k : ℝ) * ((k : ℝ) - 1))

/-- Elementary 1-digit `L^1` exponent `δ_1(g) := log((2/π) log g + 2.56) / log g`. -/
noncomputable def delta1 (g : ℕ) : ℝ :=
  Real.log (2 / Real.pi * Real.log (g : ℝ) + (256 / 100 : ℝ)) / Real.log (g : ℝ)

/-- Elementary 1-digit bin-sup exponent `δ_2(g) := log((2/π) log g + 3.56) / log g`. -/
noncomputable def delta2 (g : ℕ) : ℝ :=
  Real.log (2 / Real.pi * Real.log (g : ℝ) + (356 / 100 : ℝ)) / Real.log (g : ℝ)

/-- The real-variable versions `δ_1`, `δ_2` evaluated at `L = log g`, used to state the
reconciled integer thresholds `L_k` in Section 1.4 (lines 222–224). -/
noncomputable def delta1Real (L : ℝ) : ℝ :=
  Real.log (2 / Real.pi * L + (256 / 100 : ℝ)) / L

noncomputable def delta2Real (L : ℝ) : ℝ :=
  Real.log (2 / Real.pi * L + (356 / 100 : ℝ)) / L

/-- Condition (1.10): the four strict inequalities for `(k, g, θ)`. -/
def Cond110 (k g : ℕ) (θ : ℝ) : Prop :=
  (k : ℝ) * delta1 g < θ * sigmaWeyl k ∧
  2 * delta2 g < 1 / (k : ℝ) ∧
  delta1 g < 1 / (k : ℝ) ∧
  2 * θ * delta2 g + delta1 g < 1 - θ

/-- Condition (1.10) evaluated at `log g = L` (real parameter `L`). -/
def Cond110Real (k : ℕ) (L θ : ℝ) : Prop :=
  (k : ℝ) * delta1Real L < θ * sigmaWeyl k ∧
  2 * delta2Real L < 1 / (k : ℝ) ∧
  delta1Real L < 1 / (k : ℝ) ∧
  2 * θ * delta2Real L + delta1Real L < 1 - θ

/-- `L_k` is the least integer `L` at which some `θ ∈ (0, 1)` satisfies (1.10) at `log g = L`
(meaning it holds at `L` and fails for every `θ ∈ (0, 1)` at `L - 1`). -/
def IsLeastLogThreshold (k L : ℕ) : Prop :=
  (∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ Cond110Real k (L : ℝ) θ) ∧
  ¬ (∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ Cond110Real k ((L - 1 : ℕ) : ℝ) θ)

/-- `g_0(k) ≥ 2` is the least integer such that for every integer `g ≥ g_0(k)` there exists
`θ ∈ (0, 1)` satisfying (1.10). -/
def IsG0 (k g₀ : ℕ) : Prop :=
  IsLeast {G : ℕ | 2 ≤ G ∧ ∀ g : ℕ, G ≤ g → ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ Cond110 k g θ} g₀

/-- `n_0(P) ≥ 0` minimal such that `P(n) ≥ 0` for all `n ≥ n_0(P)`. -/
def IsN0Poly (P : Polynomial ℤ) (n₀ : ℕ) : Prop :=
  IsLeast {N : ℕ | ∀ n : ℕ, N ≤ n → 0 ≤ P.eval (n : ℤ)} n₀

/-- `P(n)` as a natural number (exact whenever `P(n) ≥ 0`). -/
noncomputable def polyNat (P : Polynomial ℤ) (n : ℕ) : ℕ := (P.eval (n : ℤ)).toNat

/-- `Q_P(a, d_0) := #{0 ≤ r < d_0 : P(r) ≡ a (mod d_0)}`. -/
noncomputable def QPoly (P : Polynomial ℤ) (a : ℤ) (d₀ : ℕ) : ℕ :=
  ((Finset.range d₀).filter (fun r : ℕ => P.eval (r : ℤ) ≡ a [ZMOD (d₀ : ℤ)])).card

/-- `#{n_0(P) ≤ n < x : s_g(P(n)) ≡ a (mod m)}`. -/
noncomputable def countPolyZ (P : Polynomial ℤ) (n₀ g m : ℕ) (a : ℤ) (x : ℝ) : ℕ :=
  ((Finset.Ico n₀ ⌈x⌉₊).filter
      (fun n => (digitSum g (polyNat P n) : ℤ) ≡ a [ZMOD (m : ℤ)])).card

-- Series: H4 Theorem 1.5 (= H4 Theorem A = D34 Theorem 1.10)
/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: c7336bc4ac1514918c2e45a96f1cfc2e
@spec-lines: 202-224
@spec-sha256: 9c087376669554227f3747bb6ae06337602a4c2acc6dac0f4172e8899bc1fc8d
@spec-audit: UNAUDITED
@spec-label: none (H4 Theorem 1.5 = Theorem A = D34 Theorem 1.10, eqs. (1.10)-(1.13) and reconciled L_k thresholds; the source has no \label)
-/
def thm_1_10 : Prop :=
  ∃ g0Fn : ℕ → ℕ,
    (∀ k : ℕ, 4 ≤ k →
      IsG0 k (g0Fn k) ∧
      g0Fn k ≤ ⌈Real.exp (5 * (k : ℝ) ^ 3 * Real.log (k : ℝ))⌉₊) ∧
    Filter.Tendsto
      (fun k : ℕ => Real.log (g0Fn k : ℝ) / ((k : ℝ) ^ 3 * Real.log (k : ℝ)))
      Filter.atTop (nhds (3 : ℝ)) ∧
    (IsLeastLogThreshold 4 163 ∧ Real.log (g0Fn 4 : ℝ) ≤ 163) ∧
    (IsLeastLogThreshold 5 475 ∧ Real.log (g0Fn 5 : ℝ) ≤ 475) ∧
    (IsLeastLogThreshold 6 1218 ∧ Real.log (g0Fn 6 : ℝ) ≤ 1218 ∧
      Cond110Real 6 1218 (9837626 / 10000000 : ℝ)) ∧
    (IsLeastLogThreshold 7 2145 ∧ Real.log (g0Fn 7 : ℝ) ≤ 2145) ∧
    (IsLeastLogThreshold 8 3474 ∧ Real.log (g0Fn 8 : ℝ) ≤ 3474 ∧
      Cond110Real 8 3474 (9933469 / 10000000 : ℝ)) ∧
    (IsLeastLogThreshold 9 5288 ∧ Real.log (g0Fn 9 : ℝ) ≤ 5288) ∧
    (IsLeastLogThreshold 10 7671 ∧ Real.log (g0Fn 10 : ℝ) ≤ 7671) ∧
    (∀ k g : ℕ, 4 ≤ k → g0Fn k ≤ g →
      ∀ θ : ℝ, 0 < θ → θ < 1 → Cond110 k g θ →
      ∃ η : ℝ → ℝ,
        (∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 2 → 0 < η Δ ∧ η Δ < (1 - θ) / 2) ∧
        ∀ P : Polynomial ℤ, P.natDegree = k → 0 < P.leadingCoeff →
        ∀ n₀ : ℕ, IsN0Poly P n₀ →
          let ηOf : ℝ → ℝ := fun γ => η (distInt (((g : ℝ) - 1) * γ))
          let ηPrime : ℕ → ℝ := fun m =>
            (1 / 2 : ℝ) *
              if h : (nonPeriodicFreqs g m).Nonempty then
                (nonPeriodicFreqs g m).inf' h (fun j => ηOf ((j : ℝ) / (m : ℝ)))
              else 0
          -- Part 1, eq. (1.11): exponential-sum cancellation with small linear twist
          (∀ γ : ℝ, FreqOK g γ →
            ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : ℕ) (ξ : ℝ), 1 ≤ ν →
              |ξ| ≤ (g : ℝ) ^ (-(1 - ηOf γ) * (ν : ℝ)) →
              ‖((g : ℝ) ^ ν : ℂ)⁻¹ *
                ∑ n ∈ Finset.Ico n₀ (g ^ ν),
                  ePhase (γ * (digitSum g (polyNat P n) : ℝ) + ξ * (n : ℝ))‖ ≤
                C * (g : ℝ) ^ (-ηOf γ * (ν : ℝ))) ∧
          -- Part 2, eq. (1.12): arbitrary cutoff N and uniform subintervals [A, B)
          (∀ γ : ℝ, FreqOK g γ →
            ∃ C : ℝ, 0 ≤ C ∧
              (∀ N : ℕ, n₀ + 1 ≤ N →
                ‖∑ n ∈ Finset.Ico n₀ N,
                  ePhase (γ * (digitSum g (polyNat P n) : ℝ))‖ ≤
                  C * (N : ℝ) ^ (1 - (1 / 2 : ℝ) * ηOf γ)) ∧
              (∀ (ν A B : ℕ), 1 ≤ ν → n₀ ≤ A → A < B → B ≤ g ^ ν →
                ‖∑ n ∈ Finset.Ico A B,
                  ePhase (γ * (digitSum g (polyNat P n) : ℝ))‖ ≤
                  C * ((g : ℝ) ^ ν) ^ (1 - (1 / 2 : ℝ) * ηOf γ))) ∧
          -- Part 3, eq. (1.13): exact residue-class distribution for every modulus m ≥ 2
          (∀ m : ℕ, 2 ≤ m → ¬ m ∣ g - 1 →
            0 < ηPrime m ∧
            ∃ C : ℝ, ∀ (a : ℤ) (x : ℝ), max 1 (n₀ : ℝ) ≤ x →
              |(countPolyZ P n₀ g m a x : ℝ) -
                  x / (m : ℝ) * (QPoly P a (Nat.gcd m (g - 1)) : ℝ)| ≤
                C * x ^ (1 - ηPrime m)) ∧
          (∃ C : ℝ, ∀ m : ℕ, 2 ≤ m → m ∣ g - 1 →
            ∀ (a : ℤ) (x : ℝ), max 1 (n₀ : ℝ) ≤ x →
              |(countPolyZ P n₀ g m a x : ℝ) -
                  x / (m : ℝ) * (QPoly P a (Nat.gcd m (g - 1)) : ℝ)| ≤
                C * (m : ℝ)) ∧
          (∀ (m : ℕ) (a : ℤ), 2 ≤ m → Nat.gcd m (g - 1) = 1 → QPoly P a 1 = 1))

/-! ## Section 7 objects for H4 Theorem 7.1, Corollary 7.2, Theorem 7.3 (= Theorem C(i)) -/

/-- Kumchev prime Weyl exponent `ϱ_k`: `ϱ_2 = 1/8`, `ϱ_3 = 1/14`, `ϱ_k = (2/3) 2^{-k}` (`k ≥ 4`). -/
noncomputable def rhoPrime (k : ℕ) : ℝ :=
  if k = 2 then (1 / 8 : ℝ)
  else if k = 3 then (1 / 14 : ℝ)
  else (2 / 3 : ℝ) * ((2 : ℝ) ^ k)⁻¹

/-- Condition (7.2): `k δ_1(g) < ϱ_k` and `δ_2(g) < 1/4`. -/
def Cond72 (k g : ℕ) : Prop :=
  (k : ℝ) * delta1 g < rhoPrime k ∧ delta2 g < (1 / 4 : ℝ)

/-- Saving exponent `η^{pr}_k(g, γ)`, eq. (7.3). -/
noncomputable def etaPr (k g : ℕ) (γ : ℝ) : ℝ :=
  min (rhoPrime k - (k : ℝ) * delta1 g)
    (min (((k : ℝ) - 1) * (distInt (((g : ℝ) - 1) * γ)) ^ 2 / (16 * Real.log (g : ℝ)))
      ((1 / 4 : ℝ) - delta2 g))

/-- `#{p ≤ x : p prime, s_g(p^k) ≡ a (mod m)}`. -/
noncomputable def countPrimePowMod (k g m : ℕ) (a : ℤ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter
      (fun p => p.Prime ∧ (digitSum g (p ^ k) : ℤ) ≡ a [ZMOD (m : ℤ)])).card

/-- `#{r ∈ (ℤ/dℤ)^× : r^k ≡ a (mod d)}`, encoded via `0 ≤ r < d` with `gcd(r, d) = 1`. -/
def unitPowerSolutions (k d : ℕ) (a : ℤ) : ℕ :=
  ((Finset.range d).filter (fun r => Nat.Coprime r d ∧ ((r : ℤ) ^ k) ≡ a [ZMOD (d : ℤ)])).card

/-- `min_{1 ≤ j < m} η^{pr}_k(g, j/m)` for `m ≥ 2` (`0` on empty set). -/
noncomputable def etaPrMin (k g m : ℕ) : ℝ :=
  if h : (Finset.Ico 1 m).Nonempty then
    (Finset.Ico 1 m).inf' h (fun j => etaPr k g ((j : ℝ) / (m : ℝ)))
  else 0

-- Series: H4 Theorem 7.1 (= H4 Theorem C(i) = D34 Theorem 7.1)
/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: c7336bc4ac1514918c2e45a96f1cfc2e
@spec-lines: 669-676
@spec-sha256: 567583b8f7bdcac6d847e355df5021ce2df80dcb24a87a9afb3fcd1d11b74d2b
@spec-audit: UNAUDITED
@spec-label: pp-thm-primes
-/
def thm_7_1 : Prop :=
  (∀ k g : ℕ, 2 ≤ k → 2 ≤ g → Cond72 k g →
    ∀ γ : ℝ, FreqOK g γ →
      0 < etaPr k g γ ∧
      ∀ η : ℝ, 0 < η → η < etaPr k g γ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (β x : ℝ), 1 ≤ x →
          ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
              ePhase (γ * (digitSum g (p ^ k) : ℝ) + β * ((p ^ k : ℕ) : ℝ))‖ ≤
            C * x ^ (1 - η)) ∧
  (∀ g : ℕ, Real.exp 60 ≤ (g : ℝ) → Cond72 2 g) ∧
  (∀ g : ℕ, Real.exp 206 ≤ (g : ℝ) → Cond72 3 g) ∧
  (∀ g : ℕ, Real.exp 566 ≤ (g : ℝ) → Cond72 4 g) ∧
  (∀ g : ℕ, Real.exp 1674 ≤ (g : ℝ) → Cond72 5 g) ∧
  (∀ k : ℕ, 2 ≤ k → ∃ G : ℕ, ∀ g : ℕ, G ≤ g → Cond72 k g)

-- Series: H4 Corollary 7.2 (= D34 Corollary 7.2)
/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: c7336bc4ac1514918c2e45a96f1cfc2e
@spec-lines: 680-683
@spec-sha256: bd1c5a380a8c42aafae2efd5842d094cf84d8259cd9ea7737d3535df08d8aa83
@spec-audit: UNAUDITED
@spec-label: pp-cor-residues
-/
def cor_7_2 : Prop :=
  (∀ k g : ℕ, 2 ≤ k → 2 ≤ g → Cond72 k g →
    ∀ m : ℕ, 2 ≤ m → ∀ A : ℝ, 0 < A →
      ∃ C : ℝ, ∀ (a : ℤ) (x : ℝ), 2 ≤ x →
        let d := Nat.gcd m (g - 1)
        |(countPrimePowMod k g m a x : ℝ) -
            ((primeCountLe x : ℝ) / (m : ℝ)) *
              ((d : ℝ) / (Nat.totient d : ℝ)) * (unitPowerSolutions k d a : ℝ)| ≤
          C * x / (Real.log x) ^ A) ∧
  (∀ k g : ℕ, 2 ≤ k → 2 ≤ g → Cond72 k g →
    ∀ m : ℕ, 2 ≤ m → Nat.gcd m (g - 1) = 1 →
      0 < etaPrMin k g m ∧
      ∀ η : ℝ, η < etaPrMin k g m →
        ∃ C : ℝ, ∀ (a : ℤ) (x : ℝ), 1 ≤ x →
          |(countPrimePowMod k g m a x : ℝ) - (primeCountLe x : ℝ) / (m : ℝ)| ≤
            C * x ^ (1 - η)) ∧
  (∀ g m : ℕ, Real.exp 60 ≤ (g : ℝ) → 2 ≤ m → Nat.gcd m (g - 1) = 1 →
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, ∀ (a : ℤ) (x : ℝ), 1 ≤ x →
      |(countPrimePowMod 2 g m a x : ℝ) - (primeCountLe x : ℝ) / (m : ℝ)| ≤
        C * x ^ (1 - η)) ∧
  (∀ g m : ℕ, Real.exp 206 ≤ (g : ℝ) → 2 ≤ m → Nat.gcd m (g - 1) = 1 →
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, ∀ (a : ℤ) (x : ℝ), 1 ≤ x →
      |(countPrimePowMod 3 g m a x : ℝ) - (primeCountLe x : ℝ) / (m : ℝ)| ≤
        C * x ^ (1 - η))

-- Series: H4 Theorem 7.3 (= D34 Theorem 7.3)
/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: c7336bc4ac1514918c2e45a96f1cfc2e
@spec-lines: 689-691
@spec-sha256: a88b748f439f8df30670222e468f229b2bed16e70adbe7cad27796901ed6d9ef
@spec-audit: UNAUDITED
@spec-label: pp-thm-lambda
-/
def thm_7_3 : Prop :=
  ∀ k g : ℕ, 2 ≤ k → 2 ≤ g → Cond72 k g →
    ∀ γ : ℝ, FreqOK g γ →
      ∀ η : ℝ, 0 < η → η < etaPr k g γ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (β x : ℝ), 1 ≤ x →
          ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              (ArithmeticFunction.vonMangoldt n : ℂ) *
                ePhase (γ * (digitSum g (n ^ k) : ℝ) + β * ((n ^ k : ℕ) : ℝ))‖ ≤
            C * x ^ (1 - η)

/-! ## Section 9 objects for H4 Theorem 9.5 and Corollary 9.6 (= Theorem C(ii), Q1418) -/

/-- Discrete Lebesgue constant `L_g = (1/g) ∑_{a=0}^{g-1} 1 / sin(π(1/(2g) + a/g))`
(H4 Lemma 8.2, line 824). -/
noncomputable def lebesgueConst (g : ℕ) : ℝ :=
  ((g : ℝ)⁻¹) *
    ∑ a ∈ Finset.range g,
      (Real.sin (Real.pi * (1 / (2 * (g : ℝ)) + (a : ℝ) / (g : ℝ))))⁻¹

/-- Bilinear Weyl/BDG exponent `σ_k := max(2^{-(k-1)}, 1/(k(k-1)))` (H4 eq. (9.2)). -/
noncomputable def sigmaBilin (k : ℕ) : ℝ :=
  max (((2 : ℝ) ^ (k - 1))⁻¹) (1 / ((k : ℝ) * ((k : ℝ) - 1)))

/-- Bilinear exponent `σ̃_k := max(2^{-(k-1)}, 1/(k(k+1)))` (H4 eq. (9.2)). -/
noncomputable def sigmaTildeBilin (k : ℕ) : ℝ :=
  max (((2 : ℝ) ^ (k - 1))⁻¹) (1 / ((k : ℝ) * ((k : ℝ) + 1)))

/-- Combined bilinear exponent `τ_k := σ_k σ̃_k / (1 + σ_k)` (H4 eq. (9.2)). -/
noncomputable def tauBilin (k : ℕ) : ℝ :=
  sigmaBilin k * sigmaTildeBilin k / (1 + sigmaBilin k)

/-- Closed-form threshold parameter `B_k := 2(2k - 1) / τ_k` (H4 line 1254). -/
noncomputable def BkBilin (k : ℕ) : ℝ :=
  2 * (2 * (k : ℝ) - 1) / tauBilin k

/-- Condition (9.5) (`eq:prime-base-cond`): `2(2k - 1) (log L_g / log g) < τ_k`. -/
def Cond95 (k g : ℕ) : Prop :=
  2 * (2 * (k : ℝ) - 1) * (Real.log (lebesgueConst g) / Real.log (g : ℝ)) < tauBilin k

-- Series: H4 Theorem 9.5 (= H4 Theorem C(ii) = Q1418 Theorem 9.5)
/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: c7336bc4ac1514918c2e45a96f1cfc2e
@spec-lines: 1256-1267
@spec-sha256: edc666089bc8b8f28b770f2e9623e7a39d9d68a4681fb81c7e0d1eeb05a4c2cd
@spec-audit: UNAUDITED
@spec-label: thm:gelfond-primes
-/
def thm_9_5 : Prop :=
  (∀ k g : ℕ, 2 ≤ k → 2 ≤ g → Cond95 k g → (10 : ℝ) ^ (73 : ℕ) < (g : ℝ)) ∧
  (∀ k g : ℕ, 2 ≤ k → (BkBilin k) ^ (2 * BkBilin k) ≤ (g : ℝ) → Cond95 k g) ∧
  (∀ k g : ℕ, 2 ≤ k → 1549 ≤ g → Cond95 k g →
    ∀ γ : ℝ, FreqOK g γ →
      ∃ σ : ℝ, 0 < σ ∧
        ∀ P : Polynomial ℤ, P.natDegree = k → 1 ≤ P.leadingCoeff →
          ∃ C : ℝ, 0 ≤ C ∧
            (∀ N : ℕ, 1 ≤ N →
              ‖((N : ℝ) : ℂ)⁻¹ *
                ∑ n ∈ Finset.range N,
                  (ArithmeticFunction.vonMangoldt n : ℂ) *
                    ePhase (γ * (digitSum g (polyNat P n) : ℝ))‖ ≤
                C * (N : ℝ) ^ (-σ)) ∧
            (∀ N : ℕ, 3 ≤ N →
              ‖((primeCountLt N : ℝ) : ℂ)⁻¹ *
                ∑ p ∈ (Finset.range N).filter Nat.Prime,
                  ePhase (γ * (digitSum g (polyNat P p) : ℝ))‖ ≤
                C * (N : ℝ) ^ (-σ)))

-- Series: H4 Corollary 9.6 (= Q1418 Corollary 9.6)
/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: c7336bc4ac1514918c2e45a96f1cfc2e
@spec-lines: 1269-1274
@spec-sha256: 5a02cee91bc9cc53549429304dd84bc370c4f2cb9c4b2ceab7df75a59b47f756
@spec-audit: UNAUDITED
@spec-label: cor:equidist-primes
-/
def cor_9_6 : Prop :=
  ∀ k g : ℕ, 2 ≤ k → 1549 ≤ g → Cond95 k g →
    ∀ m : ℕ, 2 ≤ m → Nat.gcd m (g - 1) = 1 →
      ∃ σ : ℝ, 0 < σ ∧
        ∀ P : Polynomial ℤ, P.natDegree = k → 1 ≤ P.leadingCoeff →
          ∃ C : ℝ, ∀ (b : ZMod m) (N : ℕ), 1 ≤ N →
            |((((Finset.range N).filter
                (fun p => p.Prime ∧ (digitSum g (polyNat P p) : ZMod m) = b)).card : ℝ)) -
              (primeCountLt N : ℝ) / (m : ℝ)| ≤
              C * (N : ℝ) ^ (1 - σ)

end Spec.D34
