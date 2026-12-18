import DigitSums.H4P.HL.D.R8_Majorant

/-!
# Node R8 (Duet E): the Goldston–Yıldırım main term — definitions (Input request WITHDRAWN)

Paper: `H4-final-v7.3.tex`, `lem:majorant-m4`, statement l.294–314, proof l.316–330; the step
handled here is the main-term evaluation of l.325–329 ("We evaluate the main term on vertical
Mellin lines, following Green–Tao [GT10, Appendix D] and Tao–Ziegler [TZ18, Appendix A]").

STATUS: COMPILED by seat r8 on 2026-12-18 (Lean v4.37.0-rc1, rc=0, no `sorry`; `#print axioms` of
the main results: propext, Classical.choice, Quot.sound; see /home/claude/gatetools/ax-r8.lean).

## The abstract Goldston–Yıldırım sum

For a finite index set `ι` (one index per `ν`-factor, `ρ = |ι|`), a cutoff `χ`, a level `R`, the
`W`-trick parameter `w` (`W = ∏_{p ≤ w} p`) and local densities `ω_p(V)` (`V ⊆ ι`),

  `GYSum = ((φ(W)/W) log R)^ρ ∑_{d, d' : ι → [1,R]} ∏_a λ(d_a) λ(d'_a) ∏_{p ∣ ∏_a d_a d'_a} ω_p({a : p ∣ d_a d'_a})`,

with `λ(e) = 1_{(e,W)=1} μ(e) χ(log e / log R)`. This is exactly the main term of l.319–325: the
expansion of a product of `ρ` enveloping-sieve weights `ν` over a box, after replacing the box
count of `[d_a, d'_a] ∣ L_a` by its density `β = ∏_{p ∣ D_tot} ω_p(·)` (CRT; `d_a` squarefree).

`GYLocal w K δ ω` collects the local hypotheses the paper verifies at l.325:
singletons have density exactly `1/p` for `p > w`; outside an exceptional set `E` of primes
`> w` with `∑_{p ∈ E} 1/p ≤ δ`, every `V` with `|V| ≥ 2` has `|ω_p(V) - p^{-|V|}| ≤ K p^{-2}`;
and `ω_p` is a density (`0 ≤ ω_p ≤ 1`, antitone in `V`).

## WITHDRAWN Input request (Duet E, node R8): `Requested.GYMainTerm`

WITHDRAWN on 2026-12-18 (seat r8, on the moderator's direction: the main term is the paper's own
contour computation, l.325–329, and is to be done in house). `GYMainTerm` below is NOT an Input
and NOT requested; it is kept, unchanged, as the exact statement of the paper's own OPEN step
R8.6, used only for `MajorantM4` (R9's consumer). R15's route (`E/R8b_Node.lean`) does not use
it: it needs only the upper bound `GYUpperLocal` (`E/R8b_Chain.lean`, also the paper's own,
OPEN). The text below records the original request for the history.

* **Citation.** B. Green and T. Tao, *Linear equations in primes*, Ann. of Math. (2) 171 (2010),
  1753–1850, Appendix D ("The Goldston–Yıldırım method"), Theorem D.3 and its proof
  (numbering not verified by Duet E); the paper also cites T. Tao and T. Ziegler, *Polynomial
  patterns in the primes*, Forum Math. Pi 6 (2018), e1, Appendix A (arXiv numbering; not
  verified), and attributes the method to Goldston–Yıldırım.
* **Statement requested** (`GYMainTerm` below): for fixed `ρ`, admissible `χ` and `K`, for every
  `ε > 0` there are `δ > 0`, `w₀`, `R₀` such that for `w ≥ w₀`, `R ≥ R₀`, `w ≤ log log R`, every
  index set of size `≤ ρ` and every `ω` with `GYLocal w K δ ω`, `|GYSum χ R w ω - 1| ≤ ε`.
* **Where used.** The main-term step of `lem:majorant-m4` (v7.3 l.325–329), node R8.6 below
  (`E/R8_Majorant.lean`, `Requested.mainTermUnif_of`).
* **Caveat for the moderator.** As far as Duet E can tell, the published GT10 statement has a
  *fixed* bound on the coefficients of the forms and no exceptional primes above `w`; the
  version needed here allows an exceptional set `E` of primes `> w` (primes dividing `y`, or a
  non-constant coefficient or `2×2` determinant of size `exp(O(w))`) with `∑_{p∈E} 1/p → 0`.
  The paper asserts this extension in one sentence (l.325, "Thus `G = 1 + O(w^{-1/2} +
  (log w)^{-1})`"). If the moderator rules that the published result does not cover it, this
  node is the paper's own and has to be formalized (the contour computation of l.325–329; its
  analytic inputs appear to be elementary: `|ζ(s)| ≤ ζ(Re s)` and `|1/ζ(s)| ≤ ζ(Re s)` for
  `Re s > 1` from the Dirichlet series, `ζ(s) = 1/(s-1) + O(1)` near `s = 1`, and the rapid
  decay of `ϑ`), and nothing new is requested.

Everything that uses `GYMainTerm` lives in the namespace `H4P.HL.E.R8.Requested`.
-/

open Finset Real

namespace H4P.HL.E.R8

open H4P.HL.D.R8

/-- `λ(e) = 1_{(e,W)=1} μ(e) χ(log e / log R)`, the enveloping-sieve weight. -/
noncomputable def gyWeight (χ : ℝ → ℝ) (R : ℝ) (W e : ℕ) : ℝ :=
  if Nat.Coprime e W then (ArithmeticFunction.moebius e : ℝ) * χ (Real.log e / Real.log R)
  else 0

/-- The Goldston–Yıldırım main-term sum (l.319–325). `χ` vanishes outside `[-1,1]`, so the
`d`-sums over `[1, ⌊R⌋]` are the full sums. -/
noncomputable def GYSum {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : ℝ → ℝ) (R : ℝ) (w : ℕ)
    (ω : ℕ → Finset ι → ℝ) : ℝ :=
  ((Nat.totient (primorial w) : ℝ) / primorial w * Real.log R) ^ Fintype.card ι *
    ∑ dd ∈ Fintype.piFinset (fun _ : ι => Icc 1 ⌊R⌋₊),
      ∑ dd' ∈ Fintype.piFinset (fun _ : ι => Icc 1 ⌊R⌋₊),
        (∏ a, gyWeight χ R (primorial w) (dd a) * gyWeight χ R (primorial w) (dd' a)) *
          ∏ p ∈ (∏ a, dd a * dd' a).primeFactors,
            ω p (univ.filter fun a => p ∣ dd a * dd' a)

/-- The local hypotheses of the Goldston–Yıldırım evaluation (l.325). -/
structure GYLocal {ι : Type*} [Fintype ι] (w : ℕ) (K δ : ℝ) (ω : ℕ → Finset ι → ℝ) : Prop where
  nonneg : ∀ p V, 0 ≤ ω p V
  le_one : ∀ p V, ω p V ≤ 1
  anti : ∀ p V V', V ⊆ V' → ω p V' ≤ ω p V
  single : ∀ p : ℕ, p.Prime → w < p → ∀ a : ι, ω p {a} = 1 / p
  exc : ∃ E : Finset ℕ, (∀ p ∈ E, p.Prime ∧ w < p) ∧ ∑ p ∈ E, (1 : ℝ) / p ≤ δ ∧
    ∀ p : ℕ, p.Prime → w < p → p ∉ E → ∀ V : Finset ι, 2 ≤ V.card →
      |ω p V - (1 / (p : ℝ)) ^ V.card| ≤ K / (p : ℝ) ^ 2

namespace Requested

/-- **R8.6 (the paper's own, l.325–329; OPEN): the Goldston–Yıldırım main-term asymptotic.**
The earlier NEW INPUT REQUEST for it ([GT10, App. D]; [TZ18, App. A]) is WITHDRAWN; this is
not an Input. Theorems that assume it stay in this namespace and are CONDITIONAL on it. -/
def GYMainTerm : Prop :=
  ∀ (ρ : ℕ) (χ : ℝ → ℝ), ChiAdm χ → ∀ K : ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∃ w₀ : ℕ, ∃ R₀ : ℝ, ∀ w : ℕ, w₀ ≤ w → ∀ R : ℝ, R₀ ≤ R →
      (w : ℝ) ≤ Real.log (Real.log R) →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ ρ →
        ∀ ω : ℕ → Finset ι → ℝ, GYLocal w K δ ω → |GYSum χ R w ω - 1| ≤ ε

end Requested

end H4P.HL.E.R8
