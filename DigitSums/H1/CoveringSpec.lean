import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.SpecHeadline
import DigitSums.H1.RedMDefs

/-!
# Paper 1 v4.2 Three-Envelope Covering Theorem Specifications (`Q11230`)

STATEMENTS ONLY (concrete `Prop` and helper definitions; zero `theorem`, zero `sorry`,
zero `axiom`, zero free function/type parameters, zero circular Paper 1 hypotheses).

Imports `DigitSums.H1.Spec`, `DigitSums.H1.SpecHeadline`, and `DigitSums.H1.RedMDefs`
directly without re-declaring any frozen primitive.

Source: `series/H1/final-1217/v4.2/Paper1-v4.2.tex` (18 December 2026):
- `Spec_thm_covering_P1`: Theorem `thm:covering` (P1) — Fourier `L^p` spectral envelope
  (`⇒ 4/9 - ε` over all moduli, prime moduli included).
- `Spec_thm_covering_P2`: Theorem `thm:covering` (P2) — Cyclic-box structural decomposition
  (`q = 1`, `1/3 - ε`, `1/2 - ε` well-factorable, and Type I `1 - ε`).
- `Spec_prop_small_height`: Proposition `prop:small-height` — Small-height fixed twists below `1/2`.
- `Spec_thm_covering_P3`: Theorem `thm:covering` (P3) — Small-conductor fixed-twist envelope
  (`⇒` every `θ < 1/2`, prime moduli included).
- `Spec_cor_low_digits_p3`: Corollary `cor:low-digits-p3` — Low-order digit blocks below `1/2`
  via (P3).
-/

set_option linter.style.longLine false

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.Covering

open DigitSums.H1.Spec
open DigitSums.H1.SpecHeadline
open DigitSums.H1.RedM

/-! ## 1. Strictly Printed-Literature Input (Zero Paper 1 Statements) -/

/-- **Printed-Literature Input (Weil 1948 / Estermann 1961 / Iwaniec–Kowalski 2004 Cor. 11.12):**
Exact alias of `DigitSums.H1.RedM.WeilKloosterman`. -/
abbrev Lit_WeilKloosterman : Prop := RedM.WeilKloosterman

/-! ## 2. Concrete Common Primitives for `thm:covering` -/

/-- Exact discrete Fourier transform `F̂(h) = M⁻¹ ∑_{n < M} F(n) e(-h n / M)` on `ℤ / Mℤ`. -/
def dftOn (M : ℕ) (F : ℕ → ℂ) (h : ℕ) : ℂ :=
  ((M : ℂ)⁻¹) * ∑ n ∈ Finset.range M, F n * e (-((h : ℝ) * (n : ℝ) / (M : ℝ)))

/-- Progression sum `∑_{1 ≤ n ≤ y, n ≡ a (mod q)} f(n) F(n)`. -/
def sumAP (f F : ℕ → ℂ) (y q a : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y, if n ≡ a [MOD q] then f n * F n else 0

/-- Maximum over `1 ≤ y ≤ N` and `(a, q) = 1` of `‖term y q a‖`. -/
def maxAPMod (N q : ℕ) (term : ℕ → ℕ → ℕ → ℂ) : ℝ :=
  (Finset.Icc 1 N).fold max 0 fun y =>
    ((Finset.range q).filter (fun a => Nat.Coprime a q)).fold max 0 fun a =>
      ‖term y q a‖

/-! ## 3. Theorem `thm:covering` (P1) — Fourier `L^p` Spectral Envelope (`4/9 - ε`, all moduli) -/

/-- Admissible power-saving exponent `c ∈ (0, min(σ/4, ε/2, 1/10)]` for `thm:interior`
at level `θ + ε/2` and height threshold `N^(σ/2)`. -/
def IsAdmissibleInt (θ ε σ c : ℝ) : Prop :=
  0 < c ∧ c ≤ min (σ / 4) (min (ε / 2) (1 / 10)) ∧ ∃ K : ℝ, 0 < K ∧
    ∀ (N Q ξ : ℝ), 2 ≤ N → 1 / 2 ≤ Q → Q ≤ N ^ (θ + ε / 2) → heightAtLeast N ξ (N ^ (σ / 2)) →
    ∀ f ∈ ({vonMangoldtC, moebiusC, liouville, primeInd} : Set (ℕ → ℂ)),
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
    ∀ (L U : ℕ → ℝ), (∀ q, N ≤ L q ∧ U q ≤ 2 * N) →
      SfChoice f N Q ξ a L U ≤ K * N ^ (1 - c)

/-- Canonical admissible saving `δ_int(θ, ε, σ) = (1/2) sup { c : IsAdmissibleInt θ ε σ c }`. -/
def deltaInt (θ ε σ : ℝ) : ℝ :=
  (1 / 2) * sSup { c : ℝ | IsAdmissibleInt θ ε σ c }

open Classical in
/-- **Paper 1 v4.2, Theorem `thm:covering` (P1)** (Fourier `L^p` spectral envelope
`⇒ 4/9 - ε` over all moduli, prime moduli included).

Given base `b ≥ 2`, `θ ∈ (1/3, 4/9)`, `ε ∈ (0, min(4/9 - θ, 1/10))`, `σ ∈ (0, 1/2)`,
`δ₀ = deltaInt θ ε σ`, low-height decay `(c₀, C₀)`, and high-height `L^p` control
`p ∈ [1, 2)`, `γ ∈ [0, δ₀)` with subpower bound `C_η`:
uniformly over `f ∈ {Λ, μ, λ, 1_P}` and every `1`-bounded family `F_N` on `[0, b^{⌈log_b N⌉})`
satisfying (i) and (ii),
`∑_{q ≤ N^θ} max_{y ≤ N, (a,q)=1} |∑_{n ≤ y, n ≡ a (q)} f(n) F_N(n)| ≤ C · N^{1 - c}`. -/
def Spec_thm_covering_P1 : Prop :=
  ∀ (b : ℕ), 2 ≤ b →
  ∀ (θ ε σ : ℝ), 1 / 3 < θ → θ < 4 / 9 → 0 < ε → ε < min (4 / 9 - θ) (1 / 10) →
    0 < σ → σ < 1 / 2 →
  let δ₀ := deltaInt θ ε σ
  0 < δ₀ ∧
  ∀ (c₀ C₀ : ℝ), 0 < c₀ → 0 ≤ C₀ →
  ∀ (p γ : ℝ), 1 ≤ p → p < 2 → 0 ≤ γ → γ < δ₀ →
  ∀ (Cη : ℝ → ℝ), (∀ η > 0, 0 ≤ Cη η) →
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ), 2 ≤ N →
    let Ntilde : ℕ := b ^ (Nat.clog b N)
    ∀ (F : ℕ → ℂ), (∀ n, ‖F n‖ ≤ 1) →
      (Real.sqrt (∑ h ∈ (Finset.range Ntilde).filter
          (fun h : ℕ => ¬ heightAtLeast (Ntilde : ℝ) ((h : ℝ) / (Ntilde : ℝ)) ((N : ℝ) ^ σ)),
          ‖dftOn Ntilde F h‖ ^ 2) ≤ C₀ * (N : ℝ) ^ (-c₀)) →
      (∀ η : ℝ, 0 < η →
        (∑ h ∈ (Finset.range Ntilde).filter
            (fun h : ℕ => heightAtLeast (Ntilde : ℝ) ((h : ℝ) / (Ntilde : ℝ)) ((N : ℝ) ^ σ)),
            ‖dftOn Ntilde F h‖ ^ p) ^ (1 / p)
          ≤ Cη η * (N : ℝ) ^ (((2 - p) / p) * γ + η)) →
      ∀ f ∈ ({vonMangoldtC, moebiusC, liouville, primeInd} : Set (ℕ → ℂ)),
        ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊,
          maxAPMod N q (fun y q a => sumAP f F y q a)
          ≤ C * (N : ℝ) ^ (1 - c)

/-! ## 4. Theorem `thm:covering` (P2) — Cyclic-Box Structural Decomposition -/

/-- Well-factorable weight `λ_q` of level `D` (for every `D₁, D₂ ≥ 1` with `D₁ D₂ = D`,
`λ = α * β` with `α` supported on `[1, D₁]`, `β` supported on `[1, D₂]`, `|α|, |β| ≤ 1`). -/
def IsWellFactorable (D : ℝ) (lam : ℕ → ℝ) : Prop :=
  ∀ D1 D2 : ℝ, 1 ≤ D1 → 1 ≤ D2 → D1 * D2 = D →
    ∃ α β : ℕ → ℝ,
      (∀ m : ℕ, |α m| ≤ 1) ∧ (∀ m : ℕ, (m : ℝ) > D1 → α m = 0) ∧
      (∀ k : ℕ, |β k| ≤ 1) ∧ (∀ k : ℕ, (k : ℝ) > D2 → β k = 0) ∧
      ∀ q : ℕ, lam q = ∑ d ∈ q.divisors, α d * β (q / d)

/-- Stretched-exponential exponent `Z(n) = n^{1/3}` (Paper 1 `cor:base` / `thm:main`). -/
def Zexp (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)

/-- **Paper 1 v4.2, Theorem `thm:covering` (P2), Clause 1 (`q = 1`):**
Stretched-exponential interval estimate on `[1, b^n)` for `f₀ ∈ {μ, λ}` and degree-`≤ d`
digit cells `digitF b r n t Q Qs v`. -/
def Spec_thm_covering_P2_q1 : Prop :=
  ∀ (b r d : ℕ), 2 ≤ b → 2 ≤ r → 1 ≤ d →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (t : ℕ) (Q : MvPolynomial (Fin n) ℤ) (Qs : Fin t → MvPolynomial (Fin n) ℤ)
      (v : Fin t → ℤ), Q.totalDegree ≤ d → (∀ j, (Qs j).totalDegree ≤ d) →
    ∀ (L U : ℕ), 1 ≤ L → U < b ^ n →
    ∀ f ∈ ({moebiusC, liouville} : Set (ℕ → ℂ)),
      ‖∑ m ∈ Finset.Icc L U, f m * digitF b r n t Q Qs v m‖
        ≤ C * (b : ℝ) ^ n * Real.exp (-c * Zexp n)

/-- **Paper 1 v4.2, Theorem `thm:covering` (P2), Clause 2 (`1/3 - ε`, coprime moduli):**
`∑_{q ≤ N^{1/3-ε}, (q, W) = 1} max_{(a,q)=1} |Δ_{f·F}(I; q, a)| ≪ N n^{-A}`. -/
def Spec_thm_covering_P2_third : Prop :=
  ∀ (b r d : ℕ), 2 ≤ b → 2 ≤ r → 1 ≤ d →
  ∀ (ε A : ℝ), 0 < ε → ε < 1 / 10 → 0 < A →
  ∃ K : ℝ, 0 < K ∧
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (t : ℕ) (Q : MvPolynomial (Fin n) ℤ) (Qs : Fin t → MvPolynomial (Fin n) ℤ)
      (v : Fin t → ℤ), Q.totalDegree ≤ d → (∀ j, (Qs j).totalDegree ≤ d) →
    ∀ (L U : ℕ), 1 ≤ L → U < b ^ n →
    ∀ f ∈ ({vonMangoldtC, moebiusC, liouville, primeInd} : Set (ℕ → ℂ)),
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ (Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 3 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (rad (b * r))),
        ‖Delta (fun m => f m * digitF b r n t Q Qs v m) L U q (a q)‖
        ≤ K * (b : ℝ) ^ n * (n : ℝ) ^ (-A)

/-- **Paper 1 v4.2, Theorem `thm:covering` (P2), Clause 3 (`1/2 - ε`, well-factorable):**
`|∑_{q ≤ N^{1/2-ε}, (q, W a) = 1} λ_q Δ_{f·F}(I; q, a)| ≪ N n^{-A}`. -/
def Spec_thm_covering_P2_wf : Prop :=
  ∀ (b r d : ℕ), 2 ≤ b → 2 ≤ r → 1 ≤ d →
  ∀ (ε A : ℝ), 0 < ε → ε < 1 / 10 → 0 < A →
  ∃ K : ℝ, 0 < K ∧
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (t : ℕ) (Q : MvPolynomial (Fin n) ℤ) (Qs : Fin t → MvPolynomial (Fin n) ℤ)
      (v : Fin t → ℤ), Q.totalDegree ≤ d → (∀ j, (Qs j).totalDegree ≤ d) →
    ∀ (L U a : ℕ), 1 ≤ L → U < b ^ n → 1 ≤ a →
    ∀ (lam : ℕ → ℝ), IsWellFactorable (((b : ℝ) ^ n) ^ (1 / 2 - ε)) lam →
    ∀ f ∈ ({vonMangoldtC, moebiusC, liouville, primeInd} : Set (ℕ → ℂ)),
      ‖∑ q ∈ (Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 2 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (rad (b * r) * a)),
        (lam q : ℂ) * Delta (fun m => f m * digitF b r n t Q Qs v m) L U q a‖
        ≤ K * (b : ℝ) ^ n * (n : ℝ) ^ (-A)

/-- **Paper 1 v4.2, Theorem `thm:covering` (P2), Clause 4 (Type I level `1 - ε`):**
Exact alias of frozen `DigitSums.H1.Spec.typeIStatement`. -/
abbrev Spec_thm_covering_P2_typeI : Prop := Spec.typeIStatement

/-- **Paper 1 v4.2, Theorem `thm:covering` (P2)** (all four clauses combined). -/
def Spec_thm_covering_P2 : Prop :=
  Spec_thm_covering_P2_q1 ∧ Spec_thm_covering_P2_third ∧
  Spec_thm_covering_P2_wf ∧ Spec_thm_covering_P2_typeI

/-! ## 5. Proposition `prop:small-height`, Theorem `thm:covering` (P3), & `cor:low-digits-p3` -/

/-- Height `H = s (1 + N |β|)` of a frequency `ξ = h/s + β` with `(h, s) = 1`. -/
def smallHeight (N : ℝ) (s : ℕ) (β : ℝ) : ℝ :=
  (s : ℝ) * (1 + N * |β|)

/-- **Paper 1 v4.2, Proposition `prop:small-height`** (l. 2379):
For `η ∈ (0, 1)`, `ε > 0`, `f ∈ {Λ, μ}` on `[N, 2N]`, `Q ≥ 1/2`, and `ξ = h/s + β` with
`(h, s) = 1` and `Q² H ≤ N^{1 - η}`,
`S_f(Q, ξ) ≪_{η, ε} N^{1 + ε} H^{-1/2} + N^{1 - η/16 + ε}`. -/
def Spec_prop_small_height : Prop :=
  ∀ (η ε : ℝ), 0 < η → η < 1 → 0 < ε →
  ∃ K : ℝ, 0 < K ∧
    ∀ (N Q : ℝ), 2 ≤ N → 1 / 2 ≤ Q →
    ∀ (h : ℤ) (s : ℕ) (β : ℝ), 1 ≤ s → Nat.Coprime h.natAbs s →
      Q ^ 2 * smallHeight N s β ≤ N ^ (1 - η) →
    ∀ f ∈ ({vonMangoldtC, moebiusC} : Set (ℕ → ℂ)),
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
    ∀ (L U : ℕ → ℝ), (∀ q, N ≤ L q ∧ U q ≤ 2 * N) →
      SfChoice f N Q ((h : ℝ) / (s : ℝ) + β) a L U ≤
        K * (N ^ (1 + ε) * (smallHeight N s β) ^ (-(1 / 2 : ℝ)) + N ^ (1 - η / 16 + ε))

/-- Exact fixed-twist power-saving exponent `c_ft(θ, σ₀, σ₁) = (1/2) min(σ₀/2, (1 - 2θ - σ₁)/32)`
from Paper 1 v4.2, Proof of Theorem `thm:covering` (P3) (l. 2437). -/
def cft (θ σ₀ σ₁ : ℝ) : ℝ :=
  (1 / 2) * min (σ₀ / 2) ((1 - 2 * θ - σ₁) / 32)

/-- Dyadic-modulus Bombieri–Vinogradov sum for `f(n) F(n)` on `[N, 2N]`. -/
def SfWeightChoice (f F : ℕ → ℂ) (N Q : ℝ) (a : ℕ → ℕ) (L U : ℕ → ℝ) : ℝ :=
  ∑ q ∈ dyadic Q,
    ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
      if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then f n * F n else 0‖

/-- **Paper 1 v4.2, Theorem `thm:covering` (P3)** (l. 106–110):
Small-conductor fixed-twist envelope (`⇒` every `θ < 1/2`, prime moduli included).
For `θ ∈ [4/9, 1/2)`, `0 < σ₀ < σ₁ < 1 - 2θ`, `c_ft = cft θ σ₀ σ₁`, `0 ≤ ρ < c_ft`,
and `C_1 ≥ 0`: uniformly for every `M`-periodic `1`-bounded `F` (`1 ≤ M ≤ N^{σ₁}`) with
`F̂(0) = 0`, every `h ∈ [1, M)` with `F̂(h) ≠ 0` having reduced denominator `M / gcd(h, M) ≥ N^{σ₀}`,
and `∑_{h < M} ‖F̂(h)‖ ≤ C_1 N^ρ`, for all `f ∈ {Λ, μ, λ, 1_P}` and `1/2 ≤ Q ≤ N^θ`,
`∑_{Q < q ≤ 2Q} max_{(a,q)=1, I ⊂ [N, 2N]} |∑_{n ∈ I, n ≡ a (q)} f(n) F(n)| ≤ K N^{1 - (c_ft - ρ)}`. -/
def Spec_thm_covering_P3 : Prop :=
  ∀ (θ σ₀ σ₁ ρ C1 : ℝ), 4 / 9 ≤ θ → θ < 1 / 2 → 0 < σ₀ → σ₀ < σ₁ → σ₁ < 1 - 2 * θ →
    0 ≤ ρ → ρ < cft θ σ₀ σ₁ → 0 ≤ C1 →
  ∃ K : ℝ, 0 < K ∧
    ∀ (N Q : ℝ), 2 ≤ N → 1 / 2 ≤ Q → Q ≤ N ^ θ →
    ∀ (M : ℕ) (F : ℕ → ℂ), 1 ≤ M → (M : ℝ) ≤ N ^ σ₁ →
      (∀ n, ‖F n‖ ≤ 1) → (∀ n, F n = F (n % M)) →
      dftOn M F 0 = 0 →
      (∀ h ∈ Finset.Ico 1 M, dftOn M F h ≠ 0 → N ^ σ₀ ≤ ((M / Nat.gcd h M : ℕ) : ℝ)) →
      (∑ h ∈ Finset.range M, ‖dftOn M F h‖ ≤ C1 * N ^ ρ) →
    ∀ f ∈ ({vonMangoldtC, moebiusC, liouville, primeInd} : Set (ℕ → ℂ)),
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
    ∀ (L U : ℕ → ℝ), (∀ q, N ≤ L q ∧ U q ≤ 2 * N) →
      SfWeightChoice f F N Q a L U ≤ K * N ^ (1 - (cft θ σ₀ σ₁ - ρ))

/-- Low-digit block function `F(n) = g(⌊n / b^{j₀}⌋ mod b^m)`. -/
def lowDigitFn (b j₀ m : ℕ) (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  g ((n / b ^ j₀) % b ^ m)

/-- Mean `𝔼[F] = b^{-m} ∑_{u < b^m} g(u)`. -/
def lowDigitMean (b m : ℕ) (g : ℕ → ℂ) : ℂ :=
  ((b ^ m : ℕ) : ℂ)⁻¹ * ∑ u ∈ Finset.range (b ^ m), g u

/-- **Paper 1 v4.2, Corollary `cor:low-digits-p3`** (l. 2442–2448):
Low-order digit blocks below `1/2` via (P3). -/
def Spec_cor_low_digits_p3 : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (cm : ℝ), IsCmin b cm →
  ∀ (θ γ₀ γ₁ : ℝ), 4 / 9 ≤ θ → θ < 1 / 2 → 0 < γ₀ → γ₀ < γ₁ → γ₁ < 1 - 2 * θ →
  ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧
    ∀ (N Q : ℝ), 2 ≤ N → 1 / 2 ≤ Q → Q ≤ N ^ θ →
    ∀ (j₀ m : ℕ), 1 ≤ m → (m : ℝ) ≤ ρ₀ * (Real.log N / Real.log b) →
      N ^ γ₀ ≤ ((b ^ j₀ : ℕ) : ℝ) → ((b ^ (j₀ + m) : ℕ) : ℝ) ≤ N ^ γ₁ →
    ∀ (g : ℕ → ℂ), (∀ u < b ^ m, ‖g u‖ ≤ 1) →
    ∀ f ∈ ({vonMangoldtC, moebiusC, liouville, primeInd} : Set (ℕ → ℂ)),
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
    ∀ (L U : ℕ → ℝ), (∀ q, N ≤ L q ∧ U q ≤ 2 * N) →
      SfWeightChoice f (fun n => lowDigitFn b j₀ m g n - lowDigitMean b m g) N Q a L U
        ≤ K * N ^ (1 - c)

end DigitSums.H1.Covering
