import Mathlib

/-!
# D1220.EB — concrete statements of the literature inputs of prop:base-endblock(-char)

Each `Lit_*` below is stated on Mathlib's `DirichletCharacter.LFunction`, quoted against the
source as read on 20 Dec 2026 (WebFetch, arxiv.org only).  These are *hypotheses*: nothing here
is proved, and no main theorem depends on them yet (the abstract nodes of `EBAssembly` are not
derived from them; see the report).

* `Lit_Chang10` — M.-C. Chang, *Short character sums for composite moduli*, arXiv:1201.0299v2
  (7 May 2014), **Theorem 10**, read from the source: "Let `χ` be a primitive multiplicative
  character with modulus `q`, `𝒫 = max_{p|q} p`, `q' = ∏_{p|q} p`, and `K = log q / log q'`.
  For `T > 0`, let `θ = c min(1/log 𝒫, log log q' / ((log q') log 2K), 1/(log qT)^{1-c'})`.
  Then the Dirichlet L-function `L(s,χ)` … has no zeros in the region `ρ > 1 − θ`, `|t| < T`,
  except for possible Siegel zeros."  The paper says `c' = 1/10` may be taken.  VERIFIED (statement).
  "Siegel zero" is not defined in the quoted statement; it is formalized here as the weakest
  reading: a real zero of a real character (so the hypothesis below is the *weaker* one).
* `Lit_BanksSZ` — W. D. Banks, arXiv:2610.15483v1 (11 Oct 2026), abstract only (the body was
  not read): "every real zero `β ∈ (0,1)` of `L(s,χ)` satisfies `(1−β) log q ≥ δ0`", with
  `q0 = 10^10`, `δ0 = 3.0·10^{-3}`, and, with a computation of Lu–Zaman–Zhao, for every
  conductor `q ≥ 3`.  PARTIALLY VERIFIED (abstract only; the OpenAI manuscript [SZ] is not on
  arXiv and was not read).
* `Lit_LogFreeDensity` — the log-free zero-density estimate as stated in Bourgain,
  digitsII = arXiv:1307.0398v1, **(4.25)**: for `B < T < N^{1/100}`,
  `N(α) = Σ_{q≤Q} Σ^*_{χ mod q} N(α,T;χ) ≪ (TQ)^{8(1−α)}`, "(see [Bom], Theorem 14)".
  The primary source (Bombieri, *Le grand crible*, Thm 14) is not on arXiv: UNVERIFIED at the
  source; digitsII's restatement VERIFIED.  Here zeros are counted *without* multiplicity and an
  infinite zero set counts as `0` (`Set.ncard`), so this is weaker than (4.25).  The range of `α`
  and `Q` is not stated in the quoted text; `1/2 ≤ α ≤ 1`, `Q ≥ 1`, `T ≥ 2` are assumed.
-/

open Finset
open scoped BigOperators Classical

noncomputable section

namespace D1220.EB

/-- Largest prime factor `𝒫` of `q` (`0` for `q ≤ 1`). -/
def lpf (q : ℕ) : ℕ := q.primeFactors.sup id

/-- The core `q' = ∏_{p | q} p`. -/
def core (q : ℕ) : ℕ := ∏ p ∈ q.primeFactors, p

/-- Chang's width `θ` (Theorem 10), with constants `c, c'`. -/
def changTheta (c c' : ℝ) (q : ℕ) (T : ℝ) : ℝ :=
  c * min (1 / Real.log (lpf q))
    (min (Real.log (Real.log (core q)) / (Real.log (core q) *
        Real.log (2 * (Real.log q / Real.log (core q)))))
      (1 / (Real.log (q * T)) ^ (1 - c')))

/-- A real (quadratic or principal) character: all values real. -/
def IsRealChar {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop := ∀ a : ZMod q, (χ a).im = 0

/-- **[Chang, Thm 10]** (arXiv:1201.0299v2), with `c' = 1/10`. -/
def Lit_Chang10 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T : ℝ, 0 < T →
    ∀ s : ℂ, χ.LFunction s = 0 → |s.im| < T → 1 - changTheta c (1 / 10) q T < s.re →
      (s.im = 0 ∧ IsRealChar χ)

/-- **[Banks, arXiv:2610.15483v1, abstract]** `(1-β) log q ≥ 3·10^{-3}` for real zeros
`β ∈ (0,1)` of `L(s,χ)`, `χ` primitive of conductor `q ≥ 3`. -/
def Lit_BanksSZ : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ β : ℝ, 0 < β → β < 1 →
    χ.LFunction (β : ℂ) = 0 → (3 / 1000 : ℝ) ≤ (1 - β) * Real.log q

/-- Zeros of `L(s,χ)` with `α ≤ Re s ≤ 1`, `|Im s| ≤ T` (counted without multiplicity). -/
def zeroCount {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (α T : ℝ) : ℕ :=
  {s : ℂ | χ.LFunction s = 0 ∧ α ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T}.ncard

/-- **[digitsII (4.25)]** log-free zero density (from [Bom, Thm 14]). -/
def Lit_LogFreeDensity : Prop :=
  ∃ C : ℝ, ∀ Q : ℕ, 1 ≤ Q → ∀ T α : ℝ, 2 ≤ T → 1 / 2 ≤ α → α ≤ 1 →
    (∑ q ∈ Icc 1 Q, if h : q = 0 then (0 : ℝ) else
      haveI : NeZero q := ⟨h⟩
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
        (zeroCount χ α T : ℝ)) ≤ C * (T * Q) ^ (8 * (1 - α))

/-- The paper's bad characters (l. 1449): `η` primitive is *bad* if it is principal (conductor
`1`) or `L(s,η)` has a zero with `Re ρ > 1 − λ`, `|Im ρ| ≤ T`; here `λ = λ_K = K log n / log N`. -/
def IsBad {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q) (lam T : ℝ) : Prop :=
  q = 1 ∨ ∃ ρ : ℂ, η.LFunction ρ = 0 ∧ 1 - lam < ρ.re ∧ |ρ.im| ≤ T

end D1220.EB
