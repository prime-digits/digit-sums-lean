import Mathlib

/-!
# Duet E seat `Sel_`: Halberstam–Richert, *Sieve Methods*, Theorem 5.7 (the Input)

Moderator ruling (PR 39, 18 Dec 02:12): "`SelbergUpperSieve`: change approved. HR Thm 5.7,
transcribed exactly with its hypothesis `E ≠ 0` and its `(log log 3|E|)/log y` error term, becomes
the Input. The corrected bound (prime-power count, `𝔖 = 0` case, log weights) becomes a proved
node."

This file contains only the Input (`HR_Thm5_7`) and the four auxiliary definitions it is stated
with. The proof of `C3.Inputs.SelbergUpperSieve d` from it is in `Sel_UpperSieve.lean`.

**Transcription status: PRINT-CHECKED 19 Dec 2026, HR74 p. 172 (8.2)–(8.3)** (moderator, Dover reprint;
report `notes/round4-2026-11-25/moderator-tools/backlog-1219/HR74-THM57-PRINTCHECK.md`). Earlier note: no copy of Halberstam–Richert (1974) could be read
by this seat or by the earlier checking seat (`duetE-work/T2/REPORT-T2.md`, §I3). The statement
below follows the earlier seat's account of a secondary quotation of the theorem in full
(arXiv 2510.04026, Prop. 1.2, citing "[HR74, Theorem 5.7]"); that account is a paraphrase, not a
verbatim copy of the printed page. The reading choices that a print check must confirm are listed
in the docstring of `HR_Thm5_7`.
-/

open Finset

namespace H4P.HL.E.Sel

/-- HR's `E = ∏_{i=1}^{g} a_i · ∏_{1 ≤ r < s ≤ g} (a_r b_s − a_s b_r)` for the forms
`a_i n + b_i` (indices `Fin g`). -/
def HR_E {g : ℕ} (a b : Fin g → ℤ) : ℤ :=
  (∏ i, a i) * ∏ q ∈ (univ : Finset (Fin g × Fin g)).filter (fun q => q.1 < q.2),
    (a q.1 * b q.2 - a q.2 * b q.1)

/-- HR's `ρ(p)`: the number of solutions `n mod p` of `∏_{i=1}^{g} (a_i n + b_i) ≡ 0 (mod p)`,
counted by the representatives `0 ≤ n < p`. -/
def HR_rho {g : ℕ} (a b : Fin g → ℤ) (p : ℕ) : ℕ :=
  ((range p).filter (fun n : ℕ => (((∏ i, (a i * (n : ℤ) + b i) : ℤ)) : ZMod p) = 0)).card

/-- HR's singular product `∏_p (1 − (ρ(p) − 1)/(p − 1)) (1 − 1/p)^{−(g−1)}` (Mathlib's
unconditional `tprod` over the primes; under the hypotheses of `HR_Thm5_7` the product is
absolutely convergent, so this is the printed product and not a junk value). -/
noncomputable def HR_prod {g : ℕ} (a b : Fin g → ℤ) : ℝ :=
  ∏' p : Nat.Primes,
    (1 - ((HR_rho a b (p : ℕ) : ℝ) - 1) / ((p : ℝ) - 1)) / (1 - 1 / (p : ℝ)) ^ (g - 1)

/-- The sifted count of HR Thm 5.7: the number of integers `n` with `x − y < n ≤ x` such that all
`g` numbers `a_i n + b_i` are (positive) primes. (`Ioc ⌊x − y⌋ ⌊x⌋` is exactly the set of integers
`n` with `x − y < n ≤ x`.) -/
noncomputable def HR_count {g : ℕ} (a b : Fin g → ℤ) (x y : ℝ) : ℕ :=
  ((Ioc ⌊x - y⌋ ⌊x⌋).filter
    (fun n : ℤ => ∀ i, 0 < a i * n + b i ∧ (a i * n + b i).natAbs.Prime)).card

/-- The bound of HR Thm 5.7 for `g` forms with the implied constant `K` (an `O_g`-constant). -/
def HR57Bound (g : ℕ) (K : ℝ) : Prop :=
  ∀ a b : Fin g → ℤ, HR_E a b ≠ 0 → (∀ p : ℕ, p.Prime → HR_rho a b p < p) →
    ∀ x y : ℝ, 1 < y → y ≤ x →
      (HR_count a b x y : ℝ) ≤
        2 ^ g * (g.factorial : ℝ) * HR_prod a b * (y / Real.log y ^ g) *
          (1 + K * ((Real.log (Real.log (3 * y)) +
            Real.log (Real.log (3 * |(HR_E a b : ℝ)|))) / Real.log y))

/-- **Input (H4): Halberstam–Richert, *Sieve Methods* (Academic Press, London, 1974),
Chapter 5, Theorem 5.7** (Selberg's upper bound sieve for `g` linear forms). Cited in H4 v7.3 at
l.250 as "Selberg's upper bound sieve [HR74, Theorem 5.7] (numbering not verified)".

Statement (as transcribed here). Let `g ≥ 1` and let `a_i, b_i` (`1 ≤ i ≤ g`) be integers with
`E := ∏_{i} a_i ∏_{1≤r<s≤g} (a_r b_s − a_s b_r) ≠ 0`, and let `ρ(p)` be the number of solutions of
`∏_i (a_i n + b_i) ≡ 0 (mod p)`; suppose `ρ(p) < p` for all primes `p`. Then for `1 < y ≤ x`,
```
#{n : x − y < n ≤ x, a_i n + b_i prime (1 ≤ i ≤ g)}
  ≤ 2^g g! ∏_p (1 − (ρ(p) − 1)/(p − 1)) (1 − 1/p)^{−(g−1)} · y / log^g y
      · {1 + O_g((log log 3y + log log 3|E|) / log y)},
```
the `O_g`-constant depending on `g` only (here: `∃ K` after `g`, before `a, b, x, y`).

**Transcription: PRINT-CHECKED 19 Dec 2026, HR74 p. 172 (8.2)–(8.3)** (all reading choices below confirmed). Original source used: the earlier checking seat's account
(`REPORT-T2.md` §I3) of the secondary quotation arXiv 2510.04026, Prop. 1.2 ("[HR74, Theorem
5.7]"); that account is not verbatim. Reading choices to confirm on the printed page:
* (R-HR1) "prime" read as *positive* prime (`0 < a_i n + b_i` and `|a_i n + b_i|` prime). This is
  the weaker reading: it is implied by a reading that counts `|a_i n + b_i|` prime.
* (R-HR2) `n` ranges over all integers in `(x − y, x]`.
* (R-HR3) no sign condition on the `a_i` (e.g. `a_i ≥ 1`) and no coprimality condition beyond
  `E ≠ 0` and `ρ(p) < p`. If the print has `a_i ≥ 1`, add it: the only use (`Sel_UpperSieve`) has
  `a_i = 1`.
* (R-HR4) the constant is exactly `2^g g!`, the product is HR's `𝔖` in the form above, and the
  error factor is `1 + O_g((log log 3y + log log 3|E|)/log y)`, read as an upper bound
  `1 + K · (…)` with `K = K(g)`.
* (R-HR5) the range is `1 < y ≤ x`.
Every one of these, if read the other way in print, changes the statement only in a direction that
the single use (`a_i = 1`, `b_i = shift h i ≥ 0`, `n = x ∈ (X, 2X]`, `y = X`) does not exercise,
except R-HR4 (the shape of the bound), which is used. -/
def HR_Thm5_7 : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ K : ℝ, HR57Bound g K

end H4P.HL.E.Sel
