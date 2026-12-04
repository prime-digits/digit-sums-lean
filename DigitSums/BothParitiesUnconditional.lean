import DigitSums.BothParities
import DigitSums.PrimeTwoThree

/-!
# Paper IIb: both parities of the number of carries occur, unconditionally

Paper: `papers/paper-IIb-primes/two_summands_primes.tex`, Section 4.2, "Both parities occur, for
every `n`". `both_parities` (`BothParities.lean`) took the existence of a prime in `(2N, 3N)` for
`N > 1` as a hypothesis (the paper cites it); `exists_prime_btwn_two_three` (`PrimeTwoThree.lean`)
proves it, so the statement holds without hypotheses: for every `n ≥ 4`, `n ≠ 5`, with `n + 1` not a
power of `2`, there are primes `p, p' < n` with `κ(n, p)` even and `κ(n, p')` odd.
-/

namespace DigitSums

/-- **Both parities occur, for every `n`** (unconditional). -/
theorem both_parities_unconditional {n : ℕ} (hn : 4 ≤ n) (hn5 : n ≠ 5)
    (hpow : ¬ ∃ k, n + 1 = 2 ^ k) :
    (∃ p, p.Prime ∧ p < n ∧ Even (kappa n p)) ∧ (∃ p, p.Prime ∧ p < n ∧ Odd (kappa n p)) :=
  both_parities (fun _ hN => exists_prime_btwn_two_three hN) hn hn5 hpow

end DigitSums

#print axioms DigitSums.both_parities_unconditional
