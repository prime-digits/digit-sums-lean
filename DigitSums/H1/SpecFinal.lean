import Mathlib
import DigitSums.H1.Spec

/-!
# Proposed statements from the FINAL text of Paper 1 (`DigitSums.H1.SpecFinal`), NOT YET FROZEN

STATEMENTS ONLY (definitions of `Prop`s; no theorem, no `sorry`, no axiom). Written Dec 17, 2026
for Martin to check and freeze, beside the frozen `Spec.lean` (md5
abc1fcb0cdbe47d752f639877ab4c9d0) and `Q2Statement.lean` (md5 9705f42c1b38a0b4df759bd2f9a1123b),
which are not touched. Until Martin freezes this file, nothing here is a target.

Source: `notes/duet/inputs-final-papers/Paper1-v2.5-final.tex` on `main` (commit 154bacad,
md5 1e9b938a9a5108665f759a022cd58100). Line numbers below are in that file. Why each statement is
here, and how the final text differs from the frozen specs, is in
`notes/duet/out/lean-coverage/H1.md` (section "Where the final text differs from the frozen specs").

Contents:
* `interiorFinalStatement`  = `thm:interior` (l. 2058), unconditional for `θ < 4/9`. No frozen spec
  states it (the frozen `reductionM` is only the conditional `prop:M`).
* `ternaryFinalStatement`   = `thm:quarter` (ll. 2214–2228) with everything the theorem
  environment asserts: comparison factors, extra intervals, optional log weight on `y`.
  The frozen `Spec.ternary` is its core case.
* `ternaryRangeAStatement`, `ternaryRangeBStatement` = the two "same conclusion covers" claims
  right after `thm:quarter` (l. 2229), in core form.
* `Q2FinalStatement`        = display (Q2) (ll. 2276–2278) with the `N`-dependent cutoff the text
  uses (l. 2238). The frozen `Q2Statement` is its fixed-cutoff case.
* `unifiedIIStatement`      = `thm:unified-II` (l. 2837), the final text's Type II statement.
* `wildDMuLambdaStatement`  = `cor:wildD-mu-lambda` (l. 3445), the final text's `μ, λ` statement
  at level `1/2 - ε`.
`typeI` and `reductionM` need no new statement (see H1.md).

Readings chosen where the text is informal (the same conventions as `Spec.lean` otherwise):
* "Fixed comparison factors are allowed" (l. 2220): one constant `κ ≥ 1` relaxes every relation of
  (Q1) and `ABC = N`. `c` is chosen BEFORE `κ` and before the coefficient bound function `Bd`
  ("for some fixed `c > 0`", read as depending on the margins only); `K` after both. If Martin
  prefers `c` to depend on `κ` or `Bd`, swap the quantifiers; the frozen `Spec.ternary` has `c`
  after `Bd`.
* The three extras of l. 2227 ("optional log by partial summation", "fixed individual y
  subintervals per x", "intervals on xy chosen per q,z") are encoded together in one statement;
  the trivial choices (no log, `Ly = 0`, `Uy, Uw` large) give back the core case.
* "`ψ` … derivatives of order `j` bounded by `O_j(N^{jη})`, `η` small relative to `ω`" (l. 2238):
  for every `θ > 0` there is `η₀ > 0` such that for `η ≤ η₀` and any constants `Cd j` the bound
  holds with `N^θ`. The support interval `[a, b] ⊂ (0, ∞)` is arbitrary (frozen: `b ≤ 8`).
* "`δ₁ > 0` small relative to `min(θ-1/3, 1/2-θ, σ)`" (l. 2840): there is a threshold `δ̄ > 0`
  depending on `θ, σ`, and the statement is for `0 < δ₁ < δ̄`.
* "divisor-bounded" (l. 2850): `‖α m‖ ≤ τ_k(m)` and `‖β n‖ ≤ τ_k(n)` for a fixed `k`; `c` depends
  on `θ, σ, δ₁` only, as the text says; `K` also on `k` and the comparison constant in `MN ≍ X`.
* `cor:wildD-mu-lambda`: the three modulus families of l. 3446 are all cases of "any `𝒬` with
  `𝒟(𝒬) ≪ 𝓛² log Q`" (plain moduli: `𝓛 ≍ 1`, `𝒟 ≪ log Q`; primes: `𝓛 ≍ 1/log N`), so one family
  condition with constant `CD` is stated; `K` may depend on `CD`. The corollary as written does
  NOT require `(q, b) = 1`, while its proof uses `thm:wildD-bilinear`, which does (l. 3433). The
  statement below follows the corollary as written; if the proof gives only the coprime case,
  add `∀ q ∈ 𝒬, Nat.Coprime q b` (a referee point, listed in H1.md).
* Rudin–Shapiro: `E_RS(n) = (-1)^{r(n)}` with `r(n)` the number of (possibly overlapping)
  occurrences of `11` in the binary expansion of `n` (standard; the text does not define `r`).
-/

open Finset Complex
open scoped BigOperators ContDiff

noncomputable section

namespace DigitSums.H1.SpecFinal

open Spec

/-! ## `thm:interior` (l. 2058), unconditional for `θ < 4/9` -/

/-- `thm:interior`: for fixed `0 < θ < 4/9`, `0 < σ < 1/2` there is `c(θ,σ) > 0` with
`S_f(Q, ξ) ≪_{θ,σ} N^{1-c}` for `1/2 ≤ Q ≤ N^θ`, `h_N(ξ) ≥ N^σ`, `f ∈ {Λ, μ, λ, 1_P}` on
`[N, 2N]`. Uses the frozen `Spec.interiorAt` unchanged. -/
def interiorFinalStatement : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 4 / 9 → interiorAt θ

/-! ## `thm:quarter` (ll. 2214–2228), as the final text states it -/

/-- The weight on `y`: `1`, or `log y` ("optional log by partial summation"). -/
def yWeight (logY : Bool) (y : ℕ) : ℂ := if logY then (Real.log y : ℂ) else 1

/-- The inner sum of `thm:quarter` for one modulus `q`, with every extra the text permits:
`zxy ∈ I_q = [L q, U q]`, `zxy ≡ b_q (mod q)`, `y ∈ [Ly x, Uy x]` (per `x`),
`xy ∈ [Lw q z, Uw q z]` (per `(q, z)`), and the weight `yWeight logY y`. -/
def ternaryInnerFinal (A B C ξ : ℝ) (u v : ℕ → ℂ) (logY : Bool) (q bq : ℕ) (L U : ℝ)
    (Ly Uy : ℕ → ℝ) (Lw Uw : ℕ → ℕ → ℝ) : ℂ :=
  ∑ z ∈ dy C, ∑ x ∈ dy A, ∑ y ∈ dy B,
    if L ≤ (z * x * y : ℕ) ∧ ((z * x * y : ℕ) : ℝ) ≤ U ∧ z * x * y ≡ bq [MOD q] ∧
        Ly x ≤ y ∧ (y : ℝ) ≤ Uy x ∧ Lw q z ≤ (x * y : ℕ) ∧ ((x * y : ℕ) : ℝ) ≤ Uw q z
    then u z * v x * yWeight logY y * e (ξ * (z * x * y : ℕ)) else 0

/-- `thm:quarter` (final text). Fixed margins `ε, δ, σ > 0`; there is a fixed `c > 0` such that
for every comparison constant `κ ≥ 1` and coefficient bound `Bd`, with (Q1) and `ABC = N` each
holding up to the factor `κ`, `h_N(ξ) ≥ N^σ`, uniformly subpower bounded `u, v`, units `b_q`,
intervals `I_q`, per-`x` intervals for `y`, per-`(q,z)` intervals for `xy`, and an optional
`log y` weight:
`Σ_{q∼Q} |inner sum| ≤ K N^{1-c}`, `K` depending on `ε, δ, σ, κ, Bd`. -/
def ternaryFinalStatement : Prop :=
  ∀ (ε δ σ : ℝ), 0 < ε → 0 < δ → 0 < σ →
  ∃ c : ℝ, 0 < c ∧ ∀ (κ : ℝ), 1 ≤ κ → ∀ (Bd : ℝ → ℝ), ∃ K : ℝ,
    ∀ (N A B C Q ξ : ℝ), 2 ≤ N → 1 ≤ A → 1 ≤ B → 1 ≤ C →
      N ≤ κ * (A * B * C) → A * B * C ≤ κ * N →
      N ^ (2 / 5 : ℝ) ≤ κ * Q → Q ≤ κ * N ^ (1 / 2 - ε) →
      Q ^ (1 / 2 : ℝ) * N ^ δ ≤ κ * C → C ≤ κ * Q → A ≤ κ * N ^ (1 / 4 - δ) →
      heightAtLeast N ξ (N ^ σ) →
    ∀ (u v : ℕ → ℂ), SubpowerBy Bd N u → SubpowerBy Bd N v →
    ∀ (logY : Bool) (bq : ℕ → ℕ), (∀ q, Nat.Coprime (bq q) q) →
    ∀ (L U : ℕ → ℝ) (Ly Uy : ℕ → ℝ) (Lw Uw : ℕ → ℕ → ℝ),
      ∑ q ∈ dyadic Q, ‖ternaryInnerFinal A B C ξ u v logY q (bq q) (L q) (U q) Ly Uy Lw Uw‖
        ≤ K * N ^ (1 - c)

/-- The core inner sum (no extras), as in `Spec.ternaryStatement`. -/
def ternaryInnerCore (A B C ξ : ℝ) (u v : ℕ → ℂ) (q bq : ℕ) (L U : ℝ) : ℂ :=
  ∑ z ∈ dy C, ∑ x ∈ dy A, ∑ y ∈ dy B,
    if L ≤ (z * x * y : ℕ) ∧ ((z * x * y : ℕ) : ℝ) ≤ U ∧ z * x * y ≡ bq [MOD q]
    then u z * v x * e (ξ * (z * x * y : ℕ)) else 0

/-- First claim after `thm:quarter` (l. 2229): "The same conclusion covers `N^{1/3} ≤ C ≤ Q`
and `A³ ≤ Q N^{-λ}` in this modulus range", i.e. with `N^{2/5} ≤ Q ≤ N^{1/2-ε}` kept and the
`C`, `A` conditions of (Q1) replaced; `λ > 0` is a fixed margin. Core form. -/
def ternaryRangeAStatement : Prop :=
  ∀ (ε lam σ : ℝ), 0 < ε → 0 < lam → 0 < σ → ∀ (Bd : ℝ → ℝ),
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ,
    ∀ (N A B C Q ξ : ℝ), 2 ≤ N → 1 ≤ A → 1 ≤ B → 1 ≤ C → A * B * C = N →
      N ^ (2 / 5 : ℝ) ≤ Q → Q ≤ N ^ (1 / 2 - ε) →
      N ^ (1 / 3 : ℝ) ≤ C → C ≤ Q → A ^ 3 ≤ Q * N ^ (-lam) →
      heightAtLeast N ξ (N ^ σ) →
    ∀ (u v : ℕ → ℂ), SubpowerBy Bd N u → SubpowerBy Bd N v →
    ∀ (bq : ℕ → ℕ), (∀ q, Nat.Coprime (bq q) q) → ∀ (L U : ℕ → ℝ),
      ∑ q ∈ dyadic Q, ‖ternaryInnerCore A B C ξ u v q (bq q) (L q) (U q)‖ ≤ K * N ^ (1 - c)

/-- Second claim after `thm:quarter` (l. 2229): "For `N^{1/3} ≤ C ≤ Q` it also covers
`A⁴ ≤ (N/C) H N^{-λ}`", `H = N/Q²`. Core form. -/
def ternaryRangeBStatement : Prop :=
  ∀ (ε lam σ : ℝ), 0 < ε → 0 < lam → 0 < σ → ∀ (Bd : ℝ → ℝ),
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ,
    ∀ (N A B C Q ξ : ℝ), 2 ≤ N → 1 ≤ A → 1 ≤ B → 1 ≤ C → A * B * C = N →
      N ^ (2 / 5 : ℝ) ≤ Q → Q ≤ N ^ (1 / 2 - ε) →
      N ^ (1 / 3 : ℝ) ≤ C → C ≤ Q → A ^ 4 ≤ (N / C) * (N / Q ^ 2) * N ^ (-lam) →
      heightAtLeast N ξ (N ^ σ) →
    ∀ (u v : ℕ → ℂ), SubpowerBy Bd N u → SubpowerBy Bd N v →
    ∀ (bq : ℕ → ℕ), (∀ q, Nat.Coprime (bq q) q) → ∀ (L U : ℕ → ℝ),
      ∑ q ∈ dyadic Q, ‖ternaryInnerCore A B C ξ u v q (bq q) (L q) (U q)‖ ≤ K * N ^ (1 - c)

/-! ## (Q2) (ll. 2276–2278) with the `N`-dependent cutoff of l. 2238 -/

/-- `g(w) = ψ(w/W) Σ_{x∼A, x|w} v_x` for `1 ≤ w ≤ M'` (zero elsewhere). -/
def gFinal (ψ : ℝ → ℝ) (W A : ℝ) (v : ℕ → ℂ) (M' : ℕ) (w : ℤ) : ℂ :=
  if 1 ≤ w ∧ w ≤ (M' : ℤ) then
    (ψ ((w : ℝ) / W) : ℂ) * ∑ x ∈ dy A, (if (x : ℤ) ∣ w then v x else 0)
  else 0

/-- `S(l, t) = Σ_{1 ≤ w ≤ M'} g(w + l) conj(g(w)) e(tw)`. -/
def corrFinal (g : ℤ → ℂ) (M' : ℕ) (l : ℤ) (t : ℝ) : ℂ :=
  ∑ w ∈ Icc (1 : ℤ) M', g (w + l) * (starRingEnd ℂ) (g w) * e (t * w)

/-- `V = Σ_{q∼Q} q⁻¹ Σ_{0<|h|≤M'/q} Σ_{d|q, d>D₀} Σ*_{j mod d} |S(qh, j/d)|²` with
`M' = ⌊bW⌋`, which covers the support of `g` when `supp ψ ⊆ [a, b]` (so `0 < |h| ≪ K`). -/
def VFinal (ψ : ℝ → ℝ) (bsup A W Q D0 : ℝ) (v : ℕ → ℂ) : ℝ :=
  ∑ q ∈ dyadic Q,
    ∑ h ∈ (Icc (-((⌊bsup * W⌋₊ / q : ℕ) : ℤ)) ((⌊bsup * W⌋₊ / q : ℕ) : ℤ)).erase 0,
      ∑ d ∈ q.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ D0),
        ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d),
          (1 / (q : ℝ)) *
            ‖corrFinal (gFinal ψ W A v ⌊bsup * W⌋₊) ⌊bsup * W⌋₊ ((q : ℤ) * h) ((j : ℝ) / d)‖ ^ 2

/-- (Q2) as the final text uses it: cutoffs `ψ` that may depend on `N`, supported in a fixed
`[a, b] ⊂ (0, ∞)`, with `‖ψ^{(j)}‖_∞ ≤ Cd j · N^{jη}`. For every `θ > 0` there is `η₀ > 0` such
that for `0 < η ≤ η₀`, under (Q1), `0 < ρ < δ`, `D₀ = C N^{-ρ}`, `W = AB`, `K = W/Q`:
`V ≤ K₀ W² N^θ (1 + K/D₀ + A⁴/Q²)`, `K₀` depending on `a, b, ε, δ, ρ, Bd, θ, η, Cd`. -/
def Q2FinalStatement : Prop :=
  ∀ (a b : ℝ), 0 < a → a < b →
  ∀ (ε δ ρ : ℝ), 0 < ε → 0 < δ → 0 < ρ → ρ < δ → ∀ (Bd : ℝ → ℝ) (θ : ℝ), 0 < θ →
  ∃ η0 : ℝ, 0 < η0 ∧ ∀ (η : ℝ), 0 < η → η ≤ η0 → ∀ (Cd : ℕ → ℝ),
  ∃ K0 : ℝ,
    ∀ (N A B C Q : ℝ), 2 ≤ N → 1 ≤ A → 1 ≤ B → 1 ≤ C → A * B * C = N →
      N ^ (2 / 5 : ℝ) ≤ Q → Q ≤ N ^ (1 / 2 - ε) →
      Q ^ (1 / 2 : ℝ) * N ^ δ ≤ C → C ≤ Q → A ≤ N ^ (1 / 4 - δ) →
    ∀ (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ → (∀ y : ℝ, ψ y ≠ 0 → a ≤ y ∧ y ≤ b) →
      (∀ (j : ℕ) (y : ℝ), ‖iteratedDeriv j ψ y‖ ≤ Cd j * N ^ ((j : ℝ) * η)) →
    ∀ (v : ℕ → ℂ), SubpowerBy Bd N v →
      VFinal ψ b A (A * B) Q (C * N ^ (-ρ)) v
        ≤ K0 * (A * B) ^ 2 * N ^ θ * (1 + (A * B / Q) / (C * N ^ (-ρ)) + A ^ 4 / Q ^ 2)

/-! ## `thm:unified-II` (l. 2837) -/

/-- `L_II(θ) = max(1 - 2θ, 2θ/3, 3θ - 1)`. -/
def LII (θ : ℝ) : ℝ := max (1 - 2 * θ) (max (2 * θ / 3) (3 * θ - 1))

/-- `thm:unified-II`. Fix `θ ∈ (1/3, 1/2)`, `σ ∈ (0, 1/2)`; for `δ₁` below a threshold `δ̄(θ,σ)`
there is `c(θ,σ,δ₁) > 0` such that for `τ_k`-bounded `α` on `m ∼ M`, `β` on `n ∼ N'`,
`MN' ≍ X` (factor `κ`), `log M / log X ∈ (L_II(θ)+δ₁, 1-L_II(θ)-δ₁)`, `h_X(ξ) ≥ X^σ`:
`S_{α*β}(X^θ, ξ) ≤ K X^{1-c}` (`S` over intervals `I_q ⊂ [X, 2X]`, units `a_q`). -/
def unifiedIIStatement : Prop :=
  ∀ (θ σ : ℝ), 1 / 3 < θ → θ < 1 / 2 → 0 < σ → σ < 1 / 2 →
  ∃ δbar : ℝ, 0 < δbar ∧ ∀ (δ1 : ℝ), 0 < δ1 → δ1 < δbar →
  ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (κ : ℝ), 1 ≤ κ → ∃ K : ℝ,
    ∀ (X M N' ξ : ℝ), 2 ≤ X → 1 ≤ M → 1 ≤ N' → X ≤ κ * (M * N') → M * N' ≤ κ * X →
      LII θ + δ1 < Real.log M / Real.log X → Real.log M / Real.log X < 1 - LII θ - δ1 →
      heightAtLeast X ξ (X ^ σ) →
    ∀ (α β : ℕ → ℂ), (∀ m, ‖α m‖ ≤ tauK k m) → (∀ n, ‖β n‖ ≤ tauK k n) →
      (∀ m, m ∉ dy M → α m = 0) → (∀ n, n ∉ dy N' → β n = 0) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L U : ℕ → ℝ),
      SfChoice (conv α β) X (X ^ θ) ξ a L U ≤ K * X ^ (1 - c)

/-! ## `cor:wildD-mu-lambda` (l. 3445) -/

/-- Base-`b` digit sum `s_b(n)`. -/
def digitSum (b n : ℕ) : ℕ := (Nat.digits b n).sum

/-- `r(n)`: number of (possibly overlapping) occurrences of `11` in the binary expansion of `n`. -/
def rsCount (n : ℕ) : ℕ :=
  ((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i ∧ n.testBit (i + 1))).card

/-- The admissible digit-type phases for base `b`: `e(α s_b(n))` with `(b-1)α ∉ ℤ`, or, when
`b = 2`, binary Rudin–Shapiro `(-1)^{r(n)}`. -/
def DigitPhase (b : ℕ) (E : ℕ → ℂ) : Prop :=
  (∃ α : ℝ, (∀ k : ℤ, ((b : ℝ) - 1) * α ≠ k) ∧ ∀ n, E n = e (α * digitSum b n)) ∨
  (b = 2 ∧ ∀ n, E n = (-1 : ℂ) ^ rsCount n)

/-- lcm-dispersion `𝒟(𝒬) = Σ_{q₁,q₂ ∈ 𝒬} 1/lcm(q₁,q₂)`. -/
def lcmDispersion (𝒬 : Finset ℕ) : ℝ :=
  ∑ q1 ∈ 𝒬, ∑ q2 ∈ 𝒬, 1 / (Nat.lcm q1 q2 : ℝ)

/-- `cor:wildD-mu-lambda`. Fix `b ≥ 2`, `ε ∈ (0, 1/100)`, a digit-type phase `E` and a dispersion
constant `CD`. For `ν ∈ {μ, λ}`, `2 ≤ Q ≤ N^{1/2-ε}`, any `𝒬 ⊆ (Q, 2Q]` with
`𝒟(𝒬) ≤ CD 𝓛² log Q` (`𝓛 = |𝒬|/Q`), units `a_q` and intervals `I_q = [L q, U q] ⊂ [1, N]`:
`Σ_{q∈𝒬} |Σ_{n∈I_q, n≡a_q} ν(n) E(n)| ≤ K 𝓛 N log log log N / √(log N)` for `N ≥ N₀`,
`K, N₀` depending on `b, E, ε, CD`. -/
def wildDMuLambdaStatement : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (ε : ℝ), 0 < ε → ε < 1 / 100 →
  ∀ (E : ℕ → ℂ), DigitPhase b E → ∀ (CD : ℝ),
  ∃ K N0 : ℝ, ∀ (N Q : ℝ), N0 ≤ N → 2 ≤ Q → Q ≤ N ^ (1 / 2 - ε) →
    ∀ (𝒬 : Finset ℕ), 𝒬 ⊆ dyadic Q →
      lcmDispersion 𝒬 ≤ CD * ((𝒬.card : ℝ) / Q) ^ 2 * Real.log Q →
    ∀ ν ∈ ({moebiusC, liouville} : Set (ℕ → ℂ)),
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
    ∀ (L U : ℕ → ℕ), (∀ q, 1 ≤ L q ∧ (U q : ℝ) ≤ N) →
      ∑ q ∈ 𝒬, ‖∑ n ∈ Icc (L q) (U q), if n ≡ a q [MOD q] then ν n * E n else 0‖
        ≤ K * ((𝒬.card : ℝ) / Q) * N * Real.log (Real.log (Real.log N)) / Real.sqrt (Real.log N)

end DigitSums.H1.SpecFinal
