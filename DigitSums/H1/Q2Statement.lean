import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.TernaryCoreSum

/-!
# The variance bound (Q2) of `thm:quarter`, stated

Source: `series/H1/Paper1-v2.5/Paper1-v2.5-final.tex`, proof of `thm:quarter`
(`\label{thm:quarter}`, Section `sec:quarter`), the display tagged `(Q2)`:

  `V / W² ≪ N^{O(ω)+o(1)} (1 + K/D₀ + A⁴/Q²)`,

where, in the paper's notation,
* `ABC = N`, `W = AB`, `K = W/Q`, `D₀ = C N^{-ρ}`, and (Q1) holds:
  `N^{2/5} ≤ Q ≤ N^{1/2-ε}`, `Q^{1/2} N^δ ≤ C ≤ Q`, `A ≤ N^{1/4-δ}`;
* `g(w) = ψ(w/W) Σ_{x∼A, x∣w} v_x`, with `v` uniformly subpower bounded;
* `S(l,t) = Σ_w g(w+l) conj(g(w)) e(tw)`;
* `V = Σ_{q∼Q} q⁻¹ Σ_{0<|h|≪K} Σ_{d∣q, d>D₀} Σ*_{j mod d} |S(qh, j/d)|²`.

How each piece is rendered here:
* `q ∼ Q` is `Spec.dyadic Q`, `x ∼ A` is `Spec.dy A`, `j mod d` reduced is `j < d` coprime to `d`.
* `0 < |h| ≪ K` is `hRange (AB) q`, i.e. `0 < |h| ≤ ⌊8W⌋/q`; since `q > Q` this is `|h| < 8K`.
* `g` is `gT ψ W A v ⌊8W⌋`, which is `g` cut off to `1 ≤ w ≤ ⌊8W⌋`. Because `ψ` vanishes
  outside `[a,b] ⊆ (0,8]` below, the cutoff changes nothing.
* `V` is `Vsum ψ A (AB) Q (C N^{-ρ}) v` (defined in `TernaryCoreSum`).
* The paper lets `ψ` depend on `N`, with derivatives of order `j` bounded by `O_j(N^{jη})` and `η`
  small relative to `ω`. Here `ψ` is one fixed smooth function (the case `η = 0`), which is the only
  case the Lean reduction `core_of_Q2` uses. The cutoff scale `X = N^ω` is internal to the paper's
  proof and `ω > 0` may be taken arbitrarily small, so for fixed `ψ` the factor `N^{O(ω)+o(1)}`
  is "for every `θ > 0`, `≪_θ N^θ`". The implied constant may depend on
  `ψ, a, b, ε, δ, ρ, Bd, θ`.
* The display sits inside the proof of `thm:quarter`, so the hypotheses of that context are kept:
  (Q1), and `0 < ρ < δ` ("Choose `0 < ρ < δ`").

How (Q2) is used (not formalized here): `K/D₀ = H Q N^ρ / C²` and `A⁴/Q² = H A⁴/N` with
`H = N/Q²`; under (Q1) `Q N^ρ / C² ≤ N^{ρ-2δ}`, `A⁴/N ≤ N^{-4δ}` and `1/H ≤ N^{-2ε}`, so
`Q2Statement` gives `Q2Prop ψ` (the input of `core_of_Q2`) with any `c < min(2ε, 2δ-ρ)`.

Rigor: statement only. Nothing is proved in this file, and nothing is yet proved from it.
-/

open Finset
open scoped BigOperators ContDiff
noncomputable section
namespace DigitSums.H1

/-- The paper's (Q2), for one fixed smooth cutoff `ψ` supported in `[a,b] ⊆ (0,8]`:
under (Q1), for `0 < ρ < δ`, `D₀ = C N^{-ρ}`, `W = AB`, `K = W/Q`, every `θ > 0` and
every uniformly subpower bounded `v`,
`V ≤ K₀ W² N^θ (1 + K/D₀ + A⁴/Q²)`. -/
def Q2Statement : Prop :=
  ∀ (ψ : ℝ → ℝ) (a b : ℝ), 0 < a → a < b → b ≤ 8 → ContDiff ℝ ∞ ψ →
    (∀ y : ℝ, ψ y ≠ 0 → a ≤ y ∧ y ≤ b) →
  ∀ (ε δ ρ : ℝ), 0 < ε → 0 < δ → 0 < ρ → ρ < δ → ∀ (Bd : ℝ → ℝ) (θ : ℝ), 0 < θ →
  ∃ K0 : ℝ,
    ∀ (N A B C Q : ℝ), 2 ≤ N → 1 ≤ A → 1 ≤ B → 1 ≤ C → A * B * C = N →
      N ^ (2 / 5 : ℝ) ≤ Q → Q ≤ N ^ (1 / 2 - ε) →
      Q ^ (1 / 2 : ℝ) * N ^ δ ≤ C → C ≤ Q → A ≤ N ^ (1 / 4 - δ) →
    ∀ (v : ℕ → ℂ), Spec.SubpowerBy Bd N v →
      Vsum ψ A (A * B) Q (C * N ^ (-ρ)) v
        ≤ K0 * (A * B) ^ 2 * N ^ θ
            * (1 + (A * B / Q) / (C * N ^ (-ρ)) + A ^ 4 / Q ^ 2)

end DigitSums.H1
