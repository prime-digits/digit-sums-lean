import Mathlib

/-!
# Frozen statements for the credited H1 core (`DigitSums.H1.Spec`), run Q8148

STATEMENTS ONLY. Each theorem below is stated with `sorry` as its proof; this file is frozen
(its md5 is recorded in `notes/exchange/out/claude/Q8148/REPORT.md`) and is never edited.
Proofs, when they exist, live in `DigitSums/H1/Main.lean`, which imports this file unchanged.

Anchors (frozen sources, never the live papers):
* `series/H1/frozen/H1.FROZEN-bcc442b3.tex` (md5 bcc442b381f9654220914636b44141c4)
  - `typeI`          = Theorem `thm:typeI-level-one` (eq. `eq:typeI-level-one`), ll. 255-270;
  - `typeII`         = Theorem `thm:all-plain-bilinear-half` (eq. `eq:allplain-bv-main`), ll. 3086-3092;
  - `muLambdaHalf`   = Theorem `thm:all-plain-half-mobius-liouville` (a), eq. `eq:thm2a-dyadic`, ll. 3204-3212.
* `series/H1/frozen/Paper1-v2.FROZEN-f6687458.tex` (md5 f668745876eb00805bc83b016c4faa57)
  - `ternary`        = Theorem `thm:quarter` (Section `sec:quarter`), ll. 2108-2121
    (bundled credit H1-TERNARY; proofs in divisor-ambiguity / signed-modulus /
    four-denominators / primitive-fibres .FROZEN md files);
  - `reductionM`     = Proposition `prop:M` with criterion (M) and Theorem `thm:interior`,
    ll. 1958-1966 and 2264-2285 (credit H1-M; mobius-row-criterion.FROZEN-fb74849c.md,
    signed-density.FROZEN-0650c558.md). (M) is an explicit hypothesis, NOT an axiom.

Readings chosen where the source is informal (all recorded in REPORT.md):
* "max over residues/intervals" inside a sum over q is encoded by universally quantified choice
  functions `a q`, `L q`, `U q` (equivalent, since every max is over a finite set).
* "≪" becomes `∃ K, ... ≤ K * ...` with `K` chosen after the parameters the source lists as
  subscripts, and before everything the source says is uniform.
* "effective" implied constants are not encoded (Lean `∃` is not effective).
* "uniformly subpower bounded" coefficients: one bound function `Bd`, `‖u z‖ ≤ Bd η * N^η` for
  every `η > 0`; constants may depend on `Bd`.
* Intervals of integers are written `L ≤ n ≤ U` (closed) with real or natural endpoints; every
  integer subinterval is of this form.
-/

open Finset Complex
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.Spec

/-! ## Common notation -/

/-- `e(x) = exp(2πix)`. -/
def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- Distance to the nearest integer, `‖x‖`. -/
def dnint (x : ℝ) : ℝ := |x - round x|

/-- Radical: product of the distinct prime factors. -/
def rad (n : ℕ) : ℕ := n.primeFactors.prod id

/-- The `k`-fold divisor function `τ_k = 1 * ⋯ * 1` (`k` factors); `τ_1 = 1`, `τ_2 = τ`. -/
def tauK (k : ℕ) (n : ℕ) : ℝ := (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n : ℕ)

/-- Base-`b` digit vector `ε(m) = (ε_0(m), …, ε_{n-1}(m))` of `m`, as integers. -/
def digitVec (b n m : ℕ) : Fin n → ℤ := fun i => (((m / b ^ (i : ℕ)) % b : ℕ) : ℤ)

/-- The degree-`≤ d` polynomial digit cell and phase of `thm:level-base`:
`F(m) = 1_S(m) e(Q(ε(m))/r)`, `S = {m < N : Q_j(ε(m)) ≡ v_j mod r}`, `N = b^n`. -/
def digitF (b r n t : ℕ) (Q : MvPolynomial (Fin n) ℤ) (Qs : Fin t → MvPolynomial (Fin n) ℤ)
    (v : Fin t → ℤ) (m : ℕ) : ℂ :=
  if m < b ^ n ∧ ∀ j, (MvPolynomial.eval (digitVec b n m) (Qs j)) ≡ v j [ZMOD (r : ℤ)] then
    e ((MvPolynomial.eval (digitVec b n m) Q : ℤ) / (r : ℝ))
  else 0

/-- Liouville's function `λ(n) = (-1)^{Ω(n)}`. -/
def liouville (n : ℕ) : ℂ := (-1 : ℂ) ^ (ArithmeticFunction.cardFactors n)

def vonMangoldtC (n : ℕ) : ℂ := ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
def moebiusC (n : ℕ) : ℂ := ((ArithmeticFunction.moebius n : ℤ) : ℂ)
def primeInd (n : ℕ) : ℂ := if n.Prime then 1 else 0

/-- Integers `q` with `Q < q ≤ 2Q` (for real `Q ≥ 0`). -/
def dyadic (Q : ℝ) : Finset ℕ := Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊

/-- Twisted unit-centered discrepancy
`Δ_g(I; q, a) = Σ_{n∈I, n≡a (q)} g(n) - φ(q)^{-1} Σ_{n∈I, (n,q)=1} g(n)`, `I = [L, U] ∩ ℕ`. -/
def Delta (g : ℕ → ℂ) (L U q a : ℕ) : ℂ :=
  (∑ n ∈ Finset.Icc L U, if n ≡ a [MOD q] then g n else 0)
    - (1 / (Nat.totient q : ℂ)) * ∑ n ∈ Finset.Icc L U, if Nat.Coprime n q then g n else 0

/-! ## 1. Type I at level `1 - ε` (`thm:typeI-level-one`) -/

/-- Inner Type I discrepancy of `thm:typeI-level-one` for one `q` and one residue `a`. -/
def typeIInner (F : ℕ → ℂ) (α : ℕ → ℂ) (U0 : ℝ) (N L U q a : ℕ) : ℂ :=
  ∑ u ∈ (Finset.Icc 1 ⌊U0⌋₊).filter (fun u => Nat.Coprime u q),
    α u * ((∑ v ∈ Finset.range (N + 1),
              if L ≤ u * v ∧ u * v ≤ U ∧ u * v ≡ a [MOD q] then F (u * v) else 0)
          - (1 / (Nat.totient q : ℂ)) *
            ∑ v ∈ Finset.range (N + 1),
              if L ≤ u * v ∧ u * v ≤ U ∧ Nat.Coprime (u * v) q then F (u * v) else 0)

/-- `thm:typeI-level-one`. Fix `b, r ≥ 2`, `d ≥ 1`, `C₀ ≥ 1`, `ε ∈ (0, 1/100)`, `A > 0`.
Uniformly in `t`, the degree-`≤ d` polynomials `Q, Q_1, …, Q_t`, residues `v_j`, intervals
`I ⊂ [1, N)`, `U₀, Q₀ ≥ 1` with `U₀Q₀ ≤ N^{1-ε}`, and `|α_u| ≤ τ_{C₀}(u)`:
`Σ_{q ≤ Q₀, (q,W)=1} max_{(a,q)=1} |…| ≪_{b,r,d,C₀,ε,A} N n^{-A}`, `N = b^n`, `W = rad(br)`. -/
def typeIStatement : Prop :=
  ∀ (b r d C0 : ℕ), 2 ≤ b → 2 ≤ r → 1 ≤ d → 1 ≤ C0 →
  ∀ (ε : ℝ), 0 < ε → ε < 1 / 100 → ∀ (A : ℝ), 0 < A →
  ∃ K : ℝ, ∀ (n : ℕ), 1 ≤ n →
    ∀ (t : ℕ) (Q : MvPolynomial (Fin n) ℤ) (Qs : Fin t → MvPolynomial (Fin n) ℤ)
      (v : Fin t → ℤ), Q.totalDegree ≤ d → (∀ j, (Qs j).totalDegree ≤ d) →
    ∀ (L U : ℕ), 1 ≤ L → U < b ^ n →
    ∀ (U0 Q0 : ℝ), 1 ≤ U0 → 1 ≤ Q0 → U0 * Q0 ≤ ((b : ℝ) ^ n) ^ (1 - ε) →
    ∀ (α : ℕ → ℂ), (∀ u, ‖α u‖ ≤ tauK C0 u) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ (Finset.Icc 1 ⌊Q0⌋₊).filter (fun q => Nat.Coprime q (rad (b * r))),
          ‖typeIInner (digitF b r n t Q Qs v) α U0 (b ^ n) L U q (a q)‖
        ≤ K * (b : ℝ) ^ n * (n : ℝ) ^ (-A)

theorem typeI : typeIStatement := sorry

/-! ## 2. All-plain bilinear Type II up to `1/2` (`thm:all-plain-bilinear-half`) -/

/-- Dirichlet convolution of two sequences on `ℕ`. -/
def conv (α β : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ n.divisors, α p * β (n / p)

/-- `thm:all-plain-bilinear-half`, display `eq:allplain-bv-main` (GRH-free, every plain modulus,
no `(q,s)=1` restriction, zero exceptions). Reading: the implied constant may depend on `D`
(the log exponent does); it is otherwise absolute. -/
def typeIIStatement : Prop :=
  ∀ (D : ℝ), 0 ≤ D → ∃ K : ℝ, ∀ (x P M Q Cβ : ℝ), 2 ≤ x → 1 ≤ P → 1 ≤ M → 1 ≤ Q → P * M ≤ x →
    1 ≤ Cβ → ∀ (s : ℕ) (h : ℤ), 1 ≤ s → IsCoprime h (s : ℤ) →
    ∀ (α β : ℕ → ℂ),
      (∀ p, ‖α p‖ ≤ 1) → (∀ p : ℕ, ¬ (P < p ∧ (p : ℝ) ≤ 2 * P) → α p = 0) →
      (∀ m : ℕ, ¬ (M < m ∧ (m : ℝ) ≤ 2 * M) → β m = 0) →
      (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖ ^ 2) ≤ Cβ * M * (Real.log (2 * x)) ^ D →
    ∀ (L U : ℕ), 1 ≤ L → (U : ℝ) ≤ 2 * x →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ dyadic Q,
          ‖Delta (fun n => conv α β n * e (h * n / s)) L U q (a q)‖
        ≤ K * (Real.sqrt Cβ * (Real.log (2 * x)) ^ (19 + D / 2) *
                (x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q + x * P ^ (-(1 / 4 : ℝ))
                  + x * (s : ℝ) ^ (-(1 / 4 : ℝ)) + x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ))
              + Q / x * (∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖)
                      * (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖))

theorem typeII : typeIIStatement := sorry

/-! ## 3. `μ, λ` (every 1-bounded multiplicative `f`) at level `1/2 - 2η`
(`thm:all-plain-half-mobius-liouville` (a)) -/

/-- `thm:all-plain-half-mobius-liouville` (a), display `eq:thm2a-dyadic`: for every 1-bounded
multiplicative `f` (in particular `μ`, `λ`; uniformly in `f`, as stated), every
`1 ≤ Q ≤ x^{1/2-2η}`, `s ∈ [x^{2η}, x^{1-2η}]`, `(h,s)=1`, `I ⊆ (x, 2x]`:
`Σ_{Q<q≤2Q} max_{(a,q)=1} |Δ_{f e(h·/s)}(I;q,a)| ≪_η x log log x / log x`. GRH-free. -/
def muLambdaHalfStatement : Prop :=
  ∀ (η : ℝ), 0 < η → η < 1 / 16 → ∃ K : ℝ,
    ∀ (f : ArithmeticFunction ℂ), f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
    ∀ (x Q : ℝ), 10 ≤ x → 1 ≤ Q → Q ≤ x ^ (1 / 2 - 2 * η) →
    ∀ (s : ℕ) (h : ℤ), x ^ (2 * η) ≤ s → (s : ℝ) ≤ x ^ (1 - 2 * η) → IsCoprime h (s : ℤ) →
    ∀ (L U : ℕ), x < L → (U : ℝ) ≤ 2 * x →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ dyadic Q, ‖Delta (fun n => f n * e (h * n / s)) L U q (a q)‖
        ≤ K * x * Real.log (Real.log x) / Real.log x

theorem muLambdaHalf : muLambdaHalfStatement := sorry

/-- The two named instances, as consequences of the frozen form (`liouville` agrees with the
multiplicative function `(-1)^Ω`; `μ` is `ArithmeticFunction.moebius`). Stated, not proved here. -/
def muLambdaHalfInstances : Prop :=
  ∀ (η : ℝ), 0 < η → η < 1 / 16 → ∃ K : ℝ,
    ∀ g ∈ ({moebiusC, liouville} : Set (ℕ → ℂ)),
    ∀ (x Q : ℝ), 10 ≤ x → 1 ≤ Q → Q ≤ x ^ (1 / 2 - 2 * η) →
    ∀ (s : ℕ) (h : ℤ), x ^ (2 * η) ≤ s → (s : ℝ) ≤ x ^ (1 - 2 * η) → IsCoprime h (s : ℤ) →
    ∀ (L U : ℕ), x < L → (U : ℝ) ≤ 2 * x →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ dyadic Q, ‖Delta (fun n => g n * e (h * n / s)) L U q (a q)‖
        ≤ K * x * Real.log (Real.log x) / Real.log x

/-! ## Height of a real frequency -/

/-- `h_N(ξ) ≥ T`, where `h_N(ξ) = min_{j ≥ 1} (j + N‖jξ‖)`. -/
def heightAtLeast (N ξ T : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → T ≤ (j : ℝ) + N * dnint (j * ξ)

/-! ## 4. Ternary divisor-type triples (`thm:quarter`, credit H1-TERNARY) -/

/-- Uniformly subpower bounded by the bound function `Bd`: `‖c n‖ ≤ Bd(η) N^η` for all `η > 0`. -/
def SubpowerBy (Bd : ℝ → ℝ) (N : ℝ) (c : ℕ → ℂ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ n, ‖c n‖ ≤ Bd η * N ^ η

/-- Integers `x` with `A < x ≤ 2A`. -/
def dy (A : ℝ) : Finset ℕ := (Finset.range (⌊2 * A⌋₊ + 1)).filter (fun x => A < x)

/-- `thm:quarter` (Paper 1 v2). Let `ABC = N`; fixed margins `ε, δ, σ > 0`;
`N^{2/5} ≤ Q ≤ N^{1/2-ε}`, `Q^{1/2} N^δ ≤ C ≤ Q`, `A ≤ N^{1/4-δ}` (Q1). Uniformly for real `ξ`
with `h_N(ξ) ≥ N^σ` and uniformly subpower bounded `u_z, v_x`:
`Σ_{q∼Q} max_{b_q unit, I_q} |Σ_{z∼C, x∼A, y∼B, zxy∈I_q, zxy≡b_q (q)} u_z v_x e(ξzxy)| ≪ N^{1-c}`.
All moduli in the dyadic block participate; `y` is free. -/
def ternaryStatement : Prop :=
  ∀ (ε δ σ : ℝ), 0 < ε → 0 < δ → 0 < σ → ∀ (Bd : ℝ → ℝ),
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ,
    ∀ (N A B C Q ξ : ℝ), 2 ≤ N → 1 ≤ A → 1 ≤ B → 1 ≤ C → A * B * C = N →
      N ^ (2 / 5 : ℝ) ≤ Q → Q ≤ N ^ (1 / 2 - ε) →
      Q ^ (1 / 2 : ℝ) * N ^ δ ≤ C → C ≤ Q → A ≤ N ^ (1 / 4 - δ) →
      heightAtLeast N ξ (N ^ σ) →
    ∀ (u v : ℕ → ℂ), SubpowerBy Bd N u → SubpowerBy Bd N v →
    ∀ (bq : ℕ → ℕ), (∀ q, Nat.Coprime (bq q) q) →
    ∀ (L U : ℕ → ℝ),
      ∑ q ∈ dyadic Q,
          ‖∑ z ∈ dy C, ∑ x ∈ dy A, ∑ y ∈ dy B,
              if L q ≤ (z * x * y : ℕ) ∧ ((z * x * y : ℕ) : ℝ) ≤ U q ∧ z * x * y ≡ bq q [MOD q]
              then u z * v x * e (ξ * (z * x * y : ℕ)) else 0‖
        ≤ K * N ^ (1 - c)

theorem ternary : ternaryStatement := sorry

/-! ## 5. Reduction of H1 near `1/2` to criterion (M) (`prop:M`, credit H1-M) -/

/-- `S_f(Q, ξ)` with the maxima encoded by choice functions: residues `a q` (units) and
intervals `[L q, U q] ⊆ [N, 2N]`; `f` is restricted to `[N, 2N]`. -/
def SfChoice (f : ℕ → ℂ) (N Q ξ : ℝ) (a : ℕ → ℕ) (L U : ℕ → ℝ) : ℝ :=
  ∑ q ∈ dyadic Q,
    ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
        if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then f n * e (ξ * n) else 0‖

/-- `thm:interior` at level `θ` for `f ∈ {Λ, μ, λ, 1_P}`: for every `σ ∈ (0,1/2)` there is
`c > 0` with `S_f(Q, ξ) ≪ N^{1-c}` for `1/2 ≤ Q ≤ N^θ`, `h_N(ξ) ≥ N^σ`. -/
def interiorAt (θ : ℝ) : Prop :=
  ∀ (σ : ℝ), 0 < σ → σ < 1 / 2 → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ,
    ∀ (N Q ξ : ℝ), 2 ≤ N → 1 / 2 ≤ Q → Q ≤ N ^ θ → heightAtLeast N ξ (N ^ σ) →
    ∀ f ∈ ({vonMangoldtC, moebiusC, liouville, primeInd} : Set (ℕ → ℂ)),
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
    ∀ (L U : ℕ → ℝ), (∀ q, N ≤ L q ∧ U q ≤ 2 * N) →
      SfChoice f N Q ξ a L U ≤ K * N ^ (1 - c)

/-- `f_A(w) = Σ_{x∼A, x | w} μ(x)`. -/
def fA (A : ℝ) (w : ℤ) : ℂ :=
  ∑ x ∈ dy A, if (x : ℤ) ∣ w then moebiusC x else 0

/-- A common period of every `f_A(· + l) f_A(·)`: the lcm of `x ∼ A`. -/
def perA (A : ℝ) : ℕ := (dy A).lcm id

/-- Exact rational-frequency projection of an `M`-periodic `g : ℤ → ℂ` onto the frequencies
`k/M` whose reduced denominator `M / gcd(k, M)` is at least `T` (all numerators retained). -/
def projHigh (g : ℤ → ℂ) (M : ℕ) (T : ℝ) (w : ℤ) : ℂ :=
  ∑ k ∈ (Finset.range M).filter (fun k => T ≤ ((M / Nat.gcd k M : ℕ) : ℝ)),
    ((1 / (M : ℂ)) * ∑ y ∈ Finset.range M, g y * e (-(k * y : ℝ) / M)) * e ((k * w : ℝ) / M)

/-- `P_l(w)`: projection of `f_A(w + l) conj(f_A(w))` onto reduced denominators
`≥ K / (20 N^ω)`. -/
def Pl (A Kp N ω : ℝ) (l w : ℤ) : ℂ :=
  projHigh (fun y => fA A (y + l) * (starRingEnd ℂ) (fA A y)) (perA A) (Kp / (20 * N ^ ω)) w

/-- `L_l(w) = ψ((w+l)/W) ψ(w/W) P_l(w)`. -/
def Ll (ψ : ℝ → ℝ) (A W Kp N ω : ℝ) (l w : ℤ) : ℂ :=
  (ψ ((w + l : ℤ) / W) : ℂ) * (ψ ((w : ℤ) / W) : ℂ) * Pl A Kp N ω l w

/-- Admissible cutoff `ψ`: smooth, real, compactly supported in the positive axis, `= 1` on
`[1/2, 2]`. -/
def AdmPsi (ψ : ℝ → ℝ) : Prop :=
  (∀ k : ℕ, ContDiff ℝ k ψ) ∧ (∃ a b : ℝ, 0 < a ∧ ∀ y, (y < a ∨ b < y) → ψ y = 0) ∧
  (∀ y, 1 / 2 ≤ y → y ≤ 2 → ψ y = 1)

/-- Admissible modulus weight `Φ`: smooth, nonnegative, supported in `[1/2, 3]`, `≥ 1` on `[1,2]`. -/
def AdmPhi (Φ : ℝ → ℝ) : Prop :=
  (∀ k : ℕ, ContDiff ℝ k Φ) ∧ (∀ y, 0 ≤ Φ y) ∧ (∀ y, (y < 1 / 2 ∨ 3 < y) → Φ y = 0) ∧
  (∀ y, 1 ≤ y → y ≤ 2 → 1 ≤ Φ y)

/-- The left side of (M) (before taking real part). All sums are finitely supported for
admissible `ψ, Φ` (so `tsum` is a finite sum). -/
def Msum (ψ Φ : ℝ → ℝ) (A W Kp N ω Q : ℝ) : ℂ :=
  ∑' q : ℕ, if 1 ≤ q then (Φ (q / Q) : ℂ) *
    ∑' h : ℤ, if h ≠ 0 then
      ∑' i : ℤ, if i ≠ 0 ∧ i ≠ h ∧ i ≠ -h then
        ∑' w : ℤ, Ll ψ A W Kp N ω (q * h) w *
          (starRingEnd ℂ) (Ll ψ A W Kp N ω (q * h) (w + i * q))
      else 0
    else 0
  else 0

/-- Criterion (M) at `ε` (`θ = 1/2 - ε`) and projection exponent `ω`, for fixed `ψ, Φ`:
with some fixed `ν > 0`, uniformly in `N`, both scales `Q ∈ {N^θ, 2N^θ}` and all lengths
`N^{1/4-ε/10} ≪ A, C ≪ Q` (comparison constant `κ`),
`Re Σ_q Φ(q/Q) Σ_{h≠0} Σ_{i∉{0,±h}} Σ_w L_{qh}(w) conj L_{qh}(w+iq) ≪ W² H N^{-ν}`,
`W = N/C`, `K = W/Q`, `H = N/Q²`. OPEN; used only as a hypothesis. -/
def MCrit (ψ Φ : ℝ → ℝ) (ε ω : ℝ) : Prop :=
  ∀ κ : ℝ, 1 ≤ κ → ∃ ν : ℝ, 0 < ν ∧ ∃ Kc : ℝ,
    ∀ (N Q A C : ℝ), 2 ≤ N → (Q = N ^ (1 / 2 - ε) ∨ Q = 2 * N ^ (1 / 2 - ε)) →
      N ^ (1 / 4 - ε / 10) ≤ κ * A → A ≤ κ * Q →
      N ^ (1 / 4 - ε / 10) ≤ κ * C → C ≤ κ * Q →
      (Msum ψ Φ A (N / C) (N / C / Q) N ω Q).re
        ≤ Kc * (N / C) ^ 2 * (N / Q ^ 2) * N ^ (-ν)

/-- `prop:M`: if (M) holds (for some fixed admissible `ψ, Φ`, all sufficiently small `ω`) for
arbitrarily small fixed `ε > 0`, then `thm:interior` holds at every level `θ < 1/2`
(power-saving H1 with height `≥ N^σ`, all plain moduli, `Λ, μ, λ, 1_P`). -/
def reductionMStatement : Prop :=
  (∃ ψ Φ : ℝ → ℝ, AdmPsi ψ ∧ AdmPhi Φ ∧
      ∀ ε0 : ℝ, 0 < ε0 → ∃ ε : ℝ, 0 < ε ∧ ε < ε0 ∧ ε < 1 / 100 ∧
        ∃ ω0 : ℝ, 0 < ω0 ∧ ∀ ω : ℝ, 0 < ω → ω ≤ ω0 → MCrit ψ Φ ε ω) →
    ∀ θ : ℝ, 0 < θ → θ < 1 / 2 → interiorAt θ

theorem reductionM : reductionMStatement := sorry

end DigitSums.H1.Spec
