import DigitSums.UstarTypeII
import DigitSums.UstarBlock
import DigitSums.PaperIIIHypU

/-!
# Theorem U* (MU26), unconditional; Paper III's consequences with U* discharged (package U9)

* `thmUstar : ThmUstar`: Theorem U* of MU26 (`q = 2`, `K* = 4000`), with no hypothesis. It is
  `UstarBlock.ThmUstar_of_HypHII` (Part P5 with (H_I), `K_I = 15`) applied to
  `UstarTypeII.hypHII` ((H_II) with `K_II = max(2^{9/4}, K₈₆^{1/4}) < 14.938`).
* `thmUstarK : ThmUstarK (Kstar 15 KII)`: the same with Part P5's constant chain kept explicit.
* `hypUK`, `hypU`: Hypothesis U (Paper III, §2.6) with `K_U = 4000√3 < 6929`.
* `propB`, `propBp`, `propBpp`: Propositions B, B′, B″ of Paper III with the constants
  `max(1.02·4000√3, 5) < 7068` and `1.002·4000√3`.
* `hypUfam`: Hypothesis U_fam (Paper III, Remark `rem:whygamma`) with `A = 0`, `B = 4`,
  `c = 1/88800`.

Every statement here is the corresponding statement of `PaperIIIHypU` with the hypothesis
`ThmUstar` (or `HypUK`) discharged by `thmUstar`; nothing else changes. The inputs that remain
are those already inside `PaperIIIHypU`'s own proofs (`PaperIIILemma13c`, `LemmaApp`), which carry
no named `Prop` hypotheses (see `#print axioms` below).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.UstarFinal

open Finset Real ArithmeticFunction DigitSums

/-- **Theorem U*** (MU26, `q = 2`): for every `C ≥ 1`, non-decreasing `γ`, unimodular `f` with
carry constant `C` and (7) for `κ ≤ 10λ`, every `x ≥ 2` and `ϑ ∈ ℝ`,
`|Σ_{n ≤ x} Λ(n) f(n) e(ϑn)| ≤ 4000 C^{1/2} (log x)^4 x 2^{-γ(2⌊log₂x/80⌋)/20}`.
Paper: MU26, Theorem U*. Unconditional: no `Prop` hypothesis. -/
theorem thmUstar : ThmUstar :=
  UstarBlock.ThmUstar_of_HypHII UstarTypeII.hypHII UstarTypeII.KII_lt.le

/-- Theorem U* with the constant `K* = Kstar 15 K_II` of Part P5 (`K_I = 15`). -/
theorem thmUstarK : UstarPrimes.ThmUstarK (UstarPrimes.Kstar 15 UstarTypeII.KII) :=
  UstarBlock.ThmUstarK_of_HypHII UstarTypeII.hypHII

/-- **Hypothesis U** (Paper III, §2.6, "Status") with `K_U = 4000√3`, unconditional. -/
theorem hypUK : HypUK (4000 * Real.sqrt 3) := HypUK_of_ThmUstar thmUstar

/-- **Hypothesis U** (Paper III, §2.6), unconditional. -/
theorem hypU : HypU := HypU_of_ThmUstar thmUstar

/-- **Proposition B** (Paper III, §4), unconditional, with `K_B = max(1.02·4000√3, 5) < 7068`
(`DigitSums.KB_lt`): for `x ≥ 2`, real `α`, `ϑ`, `0 ≤ n < 2^Q`,
`|Σ_{u ≤ x} Λ(u) e(α[s(u) - s((n-u) mod 2^Q)] + ϑu)| ≤ K_B (log x)^4 x^{1 - ‖2α‖²/20000}`. -/
theorem propB {x : ℝ} (hx : 2 ≤ x) (α ϑ : ℝ) {Q n : ℕ} (hn : n < 2 ^ Q) :
    ‖∑ u ∈ Icc 1 ⌊x⌋₊, (Λ u : ℂ) * ee (α * ((s u : ℝ) - s (RQ Q n u)) + ϑ * u)‖ ≤
      max (1.02 * (4000 * Real.sqrt 3)) 5 * Real.log x ^ 4 * x ^ (1 - dnorm (2 * α) ^ 2 / 20000) :=
  propB_of_ThmUstar thmUstar hx α ϑ hn

/-- **Proposition B′** (Paper III, §7), unconditional, with `K_B′ = 1.002·4000√3`: for `n < 2^Q`
with no `R+1` consecutive equal digits below `Q`, `R ≥ 1`, `x ≥ 2`, `‖α - 1/2‖ ≤ 0.04`,
the sum of `propB` is at most `K_B′ (log x)^4 x^{1 - 1/(88800(R+5))}`. -/
theorem propBp {Q n R : ℕ} (hn : n < 2 ^ Q) (hR : 1 ≤ R) (hrun : NoRun n Q R) {x : ℝ}
    (hx : 2 ≤ x) (ϑ : ℝ) {α : ℝ} (hα : dnorm (α - 1 / 2) ≤ 0.04) :
    ‖∑ u ∈ Icc 1 ⌊x⌋₊, (Λ u : ℂ) * ee (α * ((s u : ℝ) - s (RQ Q n u)) + ϑ * u)‖ ≤
      1.002 * (4000 * Real.sqrt 3) * Real.log x ^ 4 * x ^ (1 - 1 / (88800 * ((R : ℝ) + 5))) :=
  propBp_explicit hypUK hn hR hrun hx ϑ hα

/-- **Proposition B″** (Paper III, §8.1), unconditional, with `K_B″ = 1.002·4000√3`: for
`Q ≥ 10^7`, `n < 2^Q`, `R ≥ 14` with no `R+1` consecutive equal digits below `⌊16Q/17⌋`, `x ≥ 2`,
`‖α - 1/2‖ ≤ 0.04`, the sum of `propB` is at most `K_B″ (log x)^4 x^{1 - 1/(266400(R+5))}`. -/
theorem propBpp {Q n R : ℕ} (hQ : 10 ^ 7 ≤ Q) (hn : n < 2 ^ Q) (hR : 14 ≤ R)
    (hrun : NoRun n (16 * Q / 17) R) {x : ℝ} (hx : 2 ≤ x) (ϑ : ℝ) {α : ℝ}
    (hα : dnorm (α - 1 / 2) ≤ 0.04) :
    ‖∑ u ∈ Icc 1 ⌊x⌋₊, (Λ u : ℂ) * ee (α * ((s u : ℝ) - s (RQ Q n u)) + ϑ * u)‖ ≤
      1.002 * (4000 * Real.sqrt 3) * Real.log x ^ 4 * x ^ (1 - 1 / (266400 * ((R : ℝ) + 5))) :=
  propBpp_explicit hypUK hQ hn hR hrun hx ϑ hα

/-- **Hypothesis U_fam** (Paper III, Remark `rem:whygamma`) with `A = 0`, `B = 4`,
`c = 1/88800`, unconditional; the constant is `max(max(1.02 K_U, 5), 1.002 K_U)`, `K_U = 4000√3`. -/
theorem hypUfam :
    HypUfam (max (max (1.02 * (4000 * Real.sqrt 3)) 5) (1.002 * (4000 * Real.sqrt 3))) 0 4
      (1 / 88800) :=
  HypUfam_of_HypUK hypUK

end DigitSums.UstarFinal

#print axioms DigitSums.UstarFinal.thmUstar
#print axioms DigitSums.UstarFinal.thmUstarK
#print axioms DigitSums.UstarFinal.hypUK
#print axioms DigitSums.UstarFinal.hypU
#print axioms DigitSums.UstarFinal.propB
#print axioms DigitSums.UstarFinal.propBp
#print axioms DigitSums.UstarFinal.propBpp
#print axioms DigitSums.UstarFinal.hypUfam
