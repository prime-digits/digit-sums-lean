import DigitSums.H4P.HL.D.Case1_Defs

/-!
# Node G11 (Case 2 of `lem:grh-L2`, v7.1 l.265–270): the explicit formula — INPUT STATEMENT ONLY

The proof of `Case2.G11_ShortMeanSquare` (`D/Case2_CharExpand2.lean`) from GRH is NOT done
(time box). This file only states the published input the paper uses for it: the truncated
explicit formula for `ψ(x, χ)`, `χ` primitive and non-principal (Davenport, Ch. 19).

The principal case `r = 1` (`ψ(x)`, Davenport Ch. 17) is not stated here.

Possible paper finding (TO BE CHECKED against the book): v7.1 l.266 says the remainder of the
truncated explicit formula "at height `X` is `≪ (u/X) log²(ruX) + log u ≪ L²`", citing Davenport
Ch. 17 and 19. As far as I recall, Davenport's Ch. 19 statement for `χ` has remainder
`≪ x T^{-1} log²(qxT) + x^{1/4} log x` (the `x^{1/4} log x` being a crude bound for the term near
prime powers), which at `T = X` is NOT `≪ L²`; the form with `log x · min(1, x/(T⟨x⟩)) ≤ log x`
is Davenport's Ch. 17 form for `ζ`. The bound the paper needs does follow from the same proof
(the `x^{1/4}` is only a simplification), but then it is not a verbatim citation. The input
below is stated in the (recalled) Ch. 19 form; the moderator should check the exact display.
-/

open Set
open H4P.SpecHL

namespace H4P.HL.D.G11

open H4P.HL.D.Case1

/-- `ψ(x, χ) = ∑_{n ≤ x} Λ(n) χ(n)`. -/
noncomputable def psiChi {r : ℕ} (χ : DirichletCharacter ℂ r) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vM n : ℂ) * χ n

/-- `∑_{|γ| < T} x^ρ / ρ` over the nontrivial zeros of `L(s, χ)`, with multiplicity. -/
noncomputable def zeroSum {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (x T : ℝ) : ℂ :=
  ∑ᶠ ρ ∈ {ρ | ρ ∈ NTZ χ ∧ |ρ.im| < T}, (mult χ ρ : ℂ) * (x : ℂ) ^ ρ / ρ

/-- The parity `a(χ) ∈ {0, 1}`, `χ(−1) = (−1)^a`. -/
noncomputable def parity {r : ℕ} (χ : DirichletCharacter ℂ r) : ℕ :=
  if χ (-1) = 1 then 0 else 1

/-- **Named input (not proved): truncated explicit formula for `ψ(x, χ)`.**
For `χ` primitive and non-principal mod `r`, there is a constant `b(χ)` such that for
`2 ≤ T ≤ x`,
`ψ(x, χ) = −∑_{|γ|<T} x^ρ/ρ − (1 − a) log x − b(χ) + ∑_{m ≥ 1} x^{a−2m}/(2m − a) + R(x, T)`,
`|R(x, T)| ≤ C (x T^{-1} log²(r x T) + x^{1/4} log x)`, with `C` absolute.

Citation: H. Davenport, *Multiplicative Number Theory*, 3rd ed. (rev. H. L. Montgomery),
Graduate Texts in Mathematics 74, Springer, 2000, Chapter 19 ("The explicit formula for
`ψ(x, χ)`"), the final display of the chapter. Davenport gives `b(χ)` explicitly; here it is only
asserted to exist (a weaker statement). The exact form of the remainder is TO BE CHECKED by the
moderator (see the module note). -/
def Inputs.ExplicitFormulaChi : Prop :=
  ∃ C : ℝ, ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive → χ ≠ 1 →
    ∃ b : ℂ, ∀ x T : ℝ, 2 ≤ T → T ≤ x →
      ‖psiChi χ x + zeroSum χ x T + (1 - (parity χ : ℂ)) * (Real.log x : ℂ) + b -
          ((∑' m : ℕ, x ^ ((parity χ : ℝ) - 2 * (m + 1)) / (2 * (m + 1) - (parity χ : ℝ)) : ℝ)
            : ℂ)‖ ≤
        C * (x / T * Real.log (r * x * T) ^ 2 + x ^ (1 / 4 : ℝ) * Real.log x)

end H4P.HL.D.G11
