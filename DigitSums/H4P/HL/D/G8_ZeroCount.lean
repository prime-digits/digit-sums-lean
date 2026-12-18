import DigitSums.H4P.HL.D.Case1_Defs

/-!
# Node G8 (Case 1 of `lem:grh-L2`, v7.1 l.240 and l.250): local zero count — INPUT ONLY

The paper uses "the Riemann–von Mangoldt zero-count bound
`N(T₀ + U, χ*) − N(T₀ − U, χ*) ≪ U log(q(|T₀| + U + 2))`" (l.250) and `|𝒵| ≪ T L` (l.240), and
gives NO citation for it (finding: citation missing at l.250).

This file only states the published input in the unit-window form (to be ruled on by the
moderator). The derivations of `Case1.G8_StatCount` (and of the window count used by G9) from it,
by covering `[a, b]` with `⌈b − a⌉ + 1` unit windows, are NOT done (time box): G8 stays OPEN.
-/

open Set
open H4P.SpecHL

namespace H4P.HL.D.Case1

/-- **Named input (not proved): local zero count for primitive Dirichlet `L`-functions.**
For `χ` primitive mod `r` and every real `t`, the nontrivial zeros `ρ = β + iγ` (`0 < β < 1`) of
`L(s, χ)` with `|γ − t| < 1` are finite in number and, counted with multiplicity, number
`O(log(r(|t| + 2)))`, the implied constant absolute.

Status: ACCEPTED as a published Input by the moderator (PR 20, 2026-12-18 01:22 UTC).

Citation (primary): H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I. Classical
Theory*, Cambridge Stud. Adv. Math. 97, CUP, 2007, Corollary 14.7 (primitive `χ` modulo `q > 1`,
`T ≥ 4`: the asymptotic for `N(T, χ)`) and Corollary 14.3 (the same for `ζ`, which covers `r = 1`).
The book states the count of ordinates in `[0, T]`, not the local count; this Input is the local
count obtained by differencing the asymptotic at `t ± 1` for ordinates `≥ 4`, together with
`N(5, χ) ≪ log 5q` below that (as written out in H4-final-v7.3, Case 1). So it is an immediate
consequence of the cited statements, not a verbatim display. Readings of Cor. 14.3 and 14.7 were
audited by the H4 session's confirm seat (CONFIRM5-S4); page numbers to be recorded.
Second reference: H. Davenport, *Multiplicative Number Theory*, 3rd ed. (rev. H. L. Montgomery),
GTM 74, Springer, 2000, Chapter 16 ("The number N(T, χ)"), and Chapter 15 for `ζ` (not re-read
here). The v7.1 paper (l.250) cites no source; v7.3 cites [MV07, Cor. 14.3 and 14.7]. -/
def Inputs.RvM_LocalCount : Prop :=
  ∃ C : ℝ, ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive → ∀ t : ℝ,
    {ρ | ρ ∈ NTZ χ ∧ |ρ.im - t| < 1}.Finite ∧
      ∑ᶠ ρ ∈ {ρ | ρ ∈ NTZ χ ∧ |ρ.im - t| < 1}, (mult χ ρ : ℝ)
        ≤ C * Real.log ((r : ℝ) * (|t| + 2))

end H4P.HL.D.Case1
