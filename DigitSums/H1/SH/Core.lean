import DigitSums.H1.SH.Defs
/-!
# `prop:small-height`: the interface between the core estimate and the outer reductions

`CoreSum` is the inner sum of the proof of `prop:small-height` after Step 0 (smoothing) and
Step 1 (removing the part of `q` dividing `s^∞`): moduli `q ≤ 2Q'` coprime to the twist
denominator `s'`, smooth weights `F_q = w_{I_q}(x) e(βx)` (`ϱ = Real.smoothTransition`,
`Δ = N^{1-η/16}`), twist `e(h'n/s')`.

`CoreBound f` is eq. `small-height-core` of the paper after its five terms are bounded by
`N (s'T)^{-1/2} + N^{1-η/16}` under `Q'² s' T ≤ N^{1-η}` (each of the four other terms is at
most `√2 N^{1-η/16}`; see the paper's proof, end of Step 1).
-/

open Finset

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec (e)

/-- The core sum `∑_{q ∈ Qs} |∑_{n ≡ a_q (q)} f(n) F_q(n) e(h'n/s')|`. -/
def CoreSum (f : ℕ → ℂ) (N η β : ℝ) (h' : ℤ) (s' : ℕ) (Qs : Finset ℕ) (a : ℕ → ℕ)
    (L U : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Qs, ‖∑ n ∈ Icc 1 ⌊2 * N⌋₊,
      if n ≡ a q [MOD q] then
        f n * Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β n *
          e ((h' : ℝ) * n / s')
      else 0‖

/-- The core estimate (eq. `small-height-core`, in the simplified form used for the assembly). -/
def CoreBound (f : ℕ → ℂ) : Prop :=
  ∀ η ε : ℝ, 0 < η → η < 1 → 0 < ε → ∃ K N0 : ℝ, ∀ N : ℝ, N0 ≤ N → 2 ≤ N →
    ∀ (β : ℝ) (h' : ℤ) (s' : ℕ), 1 ≤ s' → IsCoprime h' (s' : ℤ) →
    ∀ Q' : ℝ, 1 / 2 ≤ Q' → Q' ^ 2 * s' * (1 + N * |β|) ≤ N ^ (1 - η) →
    ∀ Qs : Finset ℕ, (∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ 2 * Q' ∧ Nat.Coprime q s') →
    ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
    ∀ L U : ℕ → ℝ,
      (∀ q ∈ Qs, N ≤ L q ∧ L q + 2 * N ^ (1 - η / 16) ≤ U q ∧ U q ≤ 2 * N) →
      CoreSum f N η β h' s' Qs a L U ≤
        K * N ^ ε * (N * ((s' : ℝ) * (1 + N * |β|)) ^ (-(1 / 2 : ℝ)) + N ^ (1 - η / 16))

end DigitSums.H1.SH
