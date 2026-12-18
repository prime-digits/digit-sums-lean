import Mathlib
import DigitSums.H1.Spec

/-!
# Shared definitions for the μ, λ chain (Spec 3; run Q8148, continuation 2). Definitions only.
Source: H1.FROZEN-bcc442b3.tex, proof of thm:all-plain-half-mobius-liouville (a), ll.3230-3266.
-/

open Finset

noncomputable section

namespace DigitSums.H1

/-- `s_Y(n) = ∏_{p^e ∥ n, p < Y} p^e`, the `Y`-smooth part of `n` (`s_Y(0) = 1`). -/
def smoothPart (Y : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < Y), p ^ n.factorization p

/-- `P^-(m) > z`: every prime factor of `m` exceeds `z` (true for `m = 1`). -/
def roughGt (z : ℝ) (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → z < p

/-- The four pieces of the partition of `(x, 2x]` (with `m = n / s_{Y0}(n)`). -/
def inA1 (x Y0 Pmax : ℝ) (n : ℕ) : Prop :=
  x < n ∧ (n : ℝ) ≤ 2 * x ∧ Pmax < smoothPart Y0 n
def inA2 (x Y0 Pmax : ℝ) (n : ℕ) : Prop :=
  x < n ∧ (n : ℝ) ≤ 2 * x ∧ Y0 ≤ smoothPart Y0 n ∧ (smoothPart Y0 n : ℝ) ≤ Pmax ∧
    roughGt Pmax (n / smoothPart Y0 n)
def inA3 (x Y0 Pmax : ℝ) (n : ℕ) : Prop :=
  x < n ∧ (n : ℝ) ≤ 2 * x ∧ (smoothPart Y0 n : ℝ) ≤ Pmax ∧ ¬ roughGt Pmax (n / smoothPart Y0 n)
def inR (x Y0 Pmax : ℝ) (n : ℕ) : Prop :=
  x < n ∧ (n : ℝ) ≤ 2 * x ∧ (smoothPart Y0 n : ℝ) < Y0 ∧ roughGt Pmax (n / smoothPart Y0 n)

/-- The parameters of the proof: `Y0 = (log x)^100`, `Pmax = x^{1-2θ-2η} = x^{1-2η}/Q²`. -/
def Y0of (x : ℝ) : ℝ := (Real.log x) ^ (100 : ℕ)
def Pmaxof (x Q η : ℝ) : ℝ := x ^ (1 - 2 * η) / Q ^ 2

open Classical in
/-- The bound on one piece `S` of the partition (shape of `Spec.muLambdaHalfStatement`), with the
right-hand side `B x`: for every `η ∈ (0, 1/16)` there is `K` such that, uniformly in 1-bounded
multiplicative `f`, `10 ≤ x`, `1 ≤ Q ≤ x^{1/2-2η}`, `s ∈ [x^{2η}, x^{1-2η}]`, `(h,s) = 1`,
`I = [L, U] ⊆ (x, 2x]` and residues `a q`,
`Σ_{Q<q≤2Q} |Δ_{f·1_S·e(h·/s)}(I; q, a q)| ≤ K · B x`, where `S` is taken with
`Y0 = (log x)^100`, `Pmax = x^{1-2η}/Q²`. -/
def PieceBound (S : ℝ → ℝ → ℝ → ℕ → Prop) (B : ℝ → ℝ) : Prop :=
  ∀ (η : ℝ), 0 < η → η < 1 / 16 → ∃ K : ℝ,
    ∀ (f : ArithmeticFunction ℂ), f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
    ∀ (x Q : ℝ), 10 ≤ x → 1 ≤ Q → Q ≤ x ^ (1 / 2 - 2 * η) →
    ∀ (s : ℕ) (h : ℤ), x ^ (2 * η) ≤ s → (s : ℝ) ≤ x ^ (1 - 2 * η) → IsCoprime h (s : ℤ) →
    ∀ (L U : ℕ), x < L → (U : ℝ) ≤ 2 * x →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Spec.dyadic Q,
          ‖Spec.Delta (fun n => (if S x (Y0of x) (Pmaxof x Q η) n then f n else 0) * Spec.e (h * n / s))
            L U q (a q)‖
        ≤ K * B x

end DigitSums.H1
