import Mathlib
import DigitSums.H1.Spec

/-!
# Definitions for the prop:M chain (RedM nodes): statements only

Source: `/tmp/final/P1.tex` (final text of Paper 1).
* `propBothStatement` = Proposition `prop:both`, ll. 2083–2097 (proof ll. 2102–2210).
* `WeilKloosterman` = Weil's bound for Kloosterman sums, the deep published input used in
  the zero-mode step of the proof of `prop:both` (l. 2189, "the classical Kloosterman bound").
  It is NOT an axiom: it is a `Prop`, carried as an explicit hypothesis of the theorems that
  use it.

Readings chosen (the text is informal):
* "`Q ≍ N^θ`, `A ≍ N^a`", "comparisons up to fixed constants": `N^θ ≤ κQ`, `Q ≤ κN^θ`, and the
  same for `A`, with the comparison constant `κ ≥ 1` fixed before the saving `δ`.
* "fixed positive margins in the strict inequalities": the margin `μ` of `3θ < 1 + a` is a fixed
  parameter; `θ < 1/2` is fixed with `θ`.
* "Also `a ≤ θ + ε` is allowed for sufficiently small `ε` relative to the margins": there is
  `ε₀ > 0`, chosen after `θ, σ, μ, k, κ`, such that every `a ∈ [1/3, θ + ε₀]` with
  `3θ + μ ≤ 1 + a` is allowed (this contains the case `a ≤ θ`).
* "divisor-bounded coefficients": `|c_m| ≤ τ_k(m)`, `|d_y| ≤ τ_k(y)` for a fixed order `k`.
* "`max_{(b_q,q)=1, I_q ⊂ [N,2N]}`": choice functions `b q` (units), `[L q, U q] ⊆ [N, 2N]`,
  as in `Spec.SfChoice`.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.RedM

/-- The Kloosterman sum `S(m, n; c) = Σ_{x mod c, (x,c)=1} e((m x + n x̄)/c)`, where `x̄` is the
inverse of `x` modulo `c` (taken as the representative `((x : ZMod c)⁻¹).val ∈ [0, c)`).
For `c = 1` it equals `1`. -/
def kloosterman (m n : ℤ) (c : ℕ) : ℂ :=
  ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c),
    Spec.e (((m * (x : ℤ) + n * (((x : ZMod c)⁻¹).val : ℤ) : ℤ) : ℝ) / c)

/-- **Weil's bound for Kloosterman sums** (general modulus):
`|S(m, n; c)| ≤ τ(c) · (m, n, c)^{1/2} · c^{1/2}` for all integers `m, n` and `c ≥ 1`.

Citations: A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. U.S.A. 34 (1948),
204–207 (prime modulus); T. Estermann, *On Kloosterman's sum*, Mathematika 8 (1961), 83–86
(prime powers and the general case); stated in this form as H. Iwaniec and E. Kowalski,
*Analytic Number Theory*, AMS Colloquium Publications 53 (2004), Corollary 11.12.

Not proved in Lean or Mathlib. Used only as an explicit hypothesis. -/
def WeilKloosterman : Prop :=
  ∀ (m n : ℤ) (c : ℕ), 1 ≤ c →
    ‖kloosterman m n c‖ ≤ ((Nat.divisors c).card : ℝ) *
      Real.sqrt (Nat.gcd (Int.gcd m n) c) * Real.sqrt c

/-- The inner bilinear sum of `prop:both` for one modulus `q`: `m ∼ A`, `y ∼ B = N/A`,
`my ∈ [L, U]`, `my ≡ b (mod q)`, weight `c_m d_y e(α m y)`. -/
def bothInner (A N α : ℝ) (c d : ℕ → ℂ) (q b : ℕ) (L U : ℝ) : ℂ :=
  ∑ m ∈ Spec.dy A, ∑ y ∈ Spec.dy (N / A),
    if L ≤ ((m * y : ℕ) : ℝ) ∧ ((m * y : ℕ) : ℝ) ≤ U ∧ m * y ≡ b [MOD q]
    then c m * d y * Spec.e (α * (m * y : ℕ)) else 0

/-- **Proposition `prop:both`** (`/tmp/final/P1.tex` ll. 2083–2097). Let `Q ≍ N^θ`,
`A ≍ N^a`, `B = N/A` with (B1): `.43 ≤ θ < 1/2`, `1/3 ≤ a ≤ θ`, `3θ < 1 + a` (margin `μ`).
For divisor-bounded coefficients and one real `α` with `h_N(α) ≥ N^σ`,
`Σ_{Q<q≤2Q} max_{(b_q,q)=1, I_q ⊂ [N,2N]} |Σ_{m∼A, y∼B, my∈I_q, my≡b_q (q)} c_m d_y e(αmy)|
≪ N^{1-δ}`, with `a ≤ θ + ε₀` allowed for some small `ε₀ > 0` (see the module docstring). -/
def propBothStatement : Prop :=
  ∀ (θ σ μ : ℝ), 43 / 100 ≤ θ → θ < 1 / 2 → 0 < σ → 0 < μ →
  ∀ (k : ℕ) (κ : ℝ), 1 ≤ κ →
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ,
    ∀ (a : ℝ), 1 / 3 ≤ a → a ≤ θ + ε0 → 3 * θ + μ ≤ 1 + a →
    ∀ (N Q A α : ℝ), 2 ≤ N →
      N ^ θ ≤ κ * Q → Q ≤ κ * N ^ θ → N ^ a ≤ κ * A → A ≤ κ * N ^ a →
      Spec.heightAtLeast N α (N ^ σ) →
    ∀ (c d : ℕ → ℂ), (∀ m, ‖c m‖ ≤ Spec.tauK k m) → (∀ y, ‖d y‖ ≤ Spec.tauK k y) →
    ∀ (b : ℕ → ℕ), (∀ q, Nat.Coprime (b q) q) →
    ∀ (L U : ℕ → ℝ), (∀ q, N ≤ L q ∧ U q ≤ 2 * N) →
      ∑ q ∈ Spec.dyadic Q, ‖bothInner A N α c d q (b q) (L q) (U q)‖ ≤ K * N ^ (1 - δ)

end DigitSums.H1.RedM
