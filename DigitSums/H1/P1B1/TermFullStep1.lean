import Mathlib
import DigitSums.H1.App1219.TermFullRepaired

/-!
# prop:term-full Step 1: Brun–Titchmarsh on a cell and the high-divisor tail
(Duet E, thread p1b1, 20 Dec 2026)

Paper 1 (v4.2, prop:term-full, Step 1): "For `τ_{2C₀}(q) > n^{B₀}`, Brun–Titchmarsh [IK, Thm 6.6]
bounds `|Δ_f([0,N);q,a)| ≪ M_z n/φ(q)`, summing to `O(M_f n^{-A'})`."

A cell `z` fixes the top and bottom `l` digits: it is the set of `m` in an interval of length
`y = N b^{-l}` with `m ≡ r (mod b^l)`, of size `M_z = N b^{-2l}`. Counting primes there needs the
short-interval form of Brun–Titchmarsh. The Q11751 input `Lit_BrunTitchmarsh` counts primes in
`[1, x]` only; used on a cell it gives `N/φ(q)` instead of `M_z/φ(q)`, a loss `b^{2l} = N^{2κ}`.

* `Lit_BrunTitchmarsh_Short` — Montgomery–Vaughan, *The large sieve*, Mathematika 20 (1973),
  Theorem 2 (= Iwaniec–Kowalski, Theorem 6.6): for `1 ≤ q < y` and `(a,q) = 1`,
  `π(x+y; q, a) − π(x; q, a) ≤ 2y / (φ(q) log(y/q))` (integer `x, y`; the original has `<` and real
  `x`). A literature input.
* `brunTitchmarsh_of_short`: it implies Q11751's `Lit_BrunTitchmarsh` (the case `x = 0`), so the new
  input is no stronger than needed for the old statement.
* `cell_prime_count`: primes `p ∈ (x, x+y]` with `p ≡ a (q)` and `p ≡ r (b^l)`:
  at most `2y / (φ(q) φ(b^l) log(y/(q b^l)))` when `(q,b) = 1`, `(a,q) = (r,b) = 1`, `q b^l < y`.
* `rankin_tail`: `∑_{q ∈ Q, τ(q) > T} g(q) ≤ T⁻¹ ∑_{q ∈ Q} τ(q) g(q)` for `g ≥ 0`, `T > 0`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullStep1

open scoped BigOperators
open Real Finset

/-- **Literature input** (Montgomery–Vaughan 1973, Theorem 2; Iwaniec–Kowalski Theorem 6.6):
short-interval Brun–Titchmarsh. -/
def Lit_BrunTitchmarsh_Short : Prop :=
  ∀ (x y q a : ℕ), 1 ≤ q → q < y → Nat.Coprime a q →
    (((Finset.Ioc x (x + y)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) ≤
      2 * (y : ℝ) / ((q.totient : ℝ) * Real.log ((y : ℝ) / (q : ℝ)))

/-- The short form implies the Q11751 `[1, x]` form. -/
theorem brunTitchmarsh_of_short (h : Lit_BrunTitchmarsh_Short) :
    Q11751.TermFullRepaired.Lit_BrunTitchmarsh := by
  intro x q a hq hqx ha
  have h0 := h 0 x q a hq hqx ha
  have hset : (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ p % q = a % q) =
      (Finset.Ioc 0 (0 + x)).filter (fun p => Nat.Prime p ∧ p % q = a % q) := by
    ext p; simp only [mem_filter, mem_Icc, mem_Ioc, zero_add]; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h2⟩, h3⟩
  rw [hset]; exact h0

/-- Two congruences with coprime moduli are one congruence modulo the product; the combined
residue is a unit when both residues are. -/
lemma exists_crt_residue {q M : ℕ} (hco : Nat.Coprime q M) {a r : ℕ}
    (haq : Nat.Coprime a q) (hrM : Nat.Coprime r M) :
    ∃ c : ℕ, Nat.Coprime c (q * M) ∧
      ∀ p : ℕ, (p % q = a % q ∧ p % M = r % M) ↔ p % (q * M) = c % (q * M) := by
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hco a r
  have hcq : Nat.Coprime c q := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.ModEq.gcd_eq hc1]; exact haq
  have hcM : Nat.Coprime c M := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.ModEq.gcd_eq hc2]; exact hrM
  refine ⟨c, Nat.Coprime.mul_right hcq hcM, fun p => ?_⟩
  have key := (Nat.modEq_and_modEq_iff_modEq_mul (a := p) (b := c) hco)
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : p ≡ a [MOD q] := h1
    have h2' : p ≡ r [MOD M] := h2
    exact key.1 ⟨h1'.trans hc1.symm, h2'.trans hc2.symm⟩
  · intro h
    have h' : p ≡ c [MOD q * M] := h
    obtain ⟨k1, k2⟩ := key.2 h'
    exact ⟨k1.trans hc1, k2.trans hc2⟩

/-- **Brun–Titchmarsh on a cell.** -/
theorem cell_prime_count (hBT : Lit_BrunTitchmarsh_Short) {x y q a r b l : ℕ} (hb : 2 ≤ b)
    (hq : 1 ≤ q) (hqb : Nat.Coprime q b) (haq : Nat.Coprime a q) (hrb : Nat.Coprime r b)
    (hy : q * b ^ l < y) :
    (((Finset.Ioc x (x + y)).filter
        (fun p => Nat.Prime p ∧ p % q = a % q ∧ p % b ^ l = r % b ^ l)).card : ℝ) ≤
      2 * (y : ℝ) / ((q.totient : ℝ) * ((b ^ l).totient : ℝ) *
        Real.log ((y : ℝ) / ((q * b ^ l : ℕ) : ℝ))) := by
  have hco : Nat.Coprime q (b ^ l) := Nat.Coprime.pow_right l hqb
  obtain ⟨c, hcq, hc⟩ := exists_crt_residue hco haq (Nat.Coprime.pow_right l hrb)
  have hset : (Finset.Ioc x (x + y)).filter
        (fun p => Nat.Prime p ∧ p % q = a % q ∧ p % b ^ l = r % b ^ l) =
      (Finset.Ioc x (x + y)).filter (fun p => Nat.Prime p ∧ p % (q * b ^ l) = c % (q * b ^ l)) := by
    ext p; simp only [mem_filter]
    constructor
    · rintro ⟨hp, hpr, h1, h2⟩; exact ⟨hp, hpr, (hc p).1 ⟨h1, h2⟩⟩
    · rintro ⟨hp, hpr, h⟩; exact ⟨hp, hpr, ((hc p).2 h).1, ((hc p).2 h).2⟩
  rw [hset]
  have hqM : 1 ≤ q * b ^ l := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h := hBT x y (q * b ^ l) c hqM hy hcq
  rwa [Nat.totient_mul hco, Nat.cast_mul] at h

/-- **Rankin tail.** -/
theorem rankin_tail (Q : Finset ℕ) (τ : ℕ → ℝ) (g : ℕ → ℝ) (hg : ∀ q ∈ Q, 0 ≤ g q)
    (hτ : ∀ q ∈ Q, 0 ≤ τ q) {T : ℝ} (hT : 0 < T) :
    ∑ q ∈ Q.filter (fun q => T < τ q), g q ≤ T⁻¹ * ∑ q ∈ Q, τ q * g q := by
  rw [mul_sum]
  calc ∑ q ∈ Q.filter (fun q => T < τ q), g q
      ≤ ∑ q ∈ Q.filter (fun q => T < τ q), T⁻¹ * (τ q * g q) := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hqQ, hTq⟩ := mem_filter.mp hq
        rw [← mul_assoc, ← div_eq_inv_mul]
        have : 1 ≤ τ q / T := by rw [le_div_iff₀ hT]; linarith
        nlinarith [hg q hqQ]
    _ ≤ ∑ q ∈ Q, T⁻¹ * (τ q * g q) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ =>
          mul_nonneg (inv_nonneg.2 hT.le) (mul_nonneg (hτ q hq) (hg q hq))

end DigitSums.H1.P1B1.TermFullStep1

#print axioms DigitSums.H1.P1B1.TermFullStep1.brunTitchmarsh_of_short
#print axioms DigitSums.H1.P1B1.TermFullStep1.exists_crt_residue
#print axioms DigitSums.H1.P1B1.TermFullStep1.cell_prime_count
#print axioms DigitSums.H1.P1B1.TermFullStep1.rankin_tail
