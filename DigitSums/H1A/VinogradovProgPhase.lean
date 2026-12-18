import Mathlib
import DigitSums.H1A.VinogradovProgCorr
import DigitSums.H1A.VinogradovProgVanish
/-!
# Progression phase and its Type II block reduction (Q9117 persist round, piece (1) of `typeII_prog_block`)

`progPhase N Q s θ m = 1_{m ≤ N, m ≡ s (Q)} e(mθ)`.
`typeII_prog_linear_block`: Cauchy–Schwarz plus correlation for the Type II form with this phase.
`prog_corr_eq`: the correlation is the filtered geometric sum that `prog_corr_bound` and
`prog_corr_vanish` control.
-/

namespace H1AVinogradov

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
open scoped BigOperators

noncomputable section

/-- The phase `e(mθ)` cut to `m ≤ N`, `m ≡ s (mod Q)`. -/
def progPhase (N Q s : ℕ) (θ : ℝ) (m : ℕ) : ℂ :=
  if m ≤ N ∧ m % Q = s % Q then eC ((m : ℝ) * θ) else 0

theorem typeII_prog_linear_block (N Q s K : ℕ) (Bs : Finset ℕ) (θ : ℝ) (α β : ℕ → ℂ) :
    ‖∑ a ∈ Icc 1 K, α a * ∑ b ∈ Bs, β b * progPhase N Q s θ (a * b)‖ ^ 2 ≤
      (∑ a ∈ Icc 1 K, ‖α a‖ ^ 2) *
        ∑ b ∈ Bs, ∑ b' ∈ Bs, ‖β b‖ * ‖β b'‖ *
          ‖∑ a ∈ Icc 1 K, progPhase N Q s θ (a * b) * conj (progPhase N Q s θ (a * b'))‖ :=
  le_trans (H1AVaughan.typeII_cauchy_schwarz (Icc 1 K) (fun _ => Bs) α
      (fun a b => β b * progPhase N Q s θ (a * b)))
    (mul_le_mul_of_nonneg_left
      (H1AVaughan.typeII_correlation (Icc 1 K) Bs β (fun a b => progPhase N Q s θ (a * b)))
      (sum_nonneg fun _ _ => sq_nonneg _))

theorem prog_corr_eq (N Q s K b b' : ℕ) (θ : ℝ) :
    ∑ a ∈ Icc 1 K, progPhase N Q s θ (a * b) * conj (progPhase N Q s θ (a * b')) =
      ∑ a ∈ (Icc 1 K).filter (fun a => (a * b ≤ N ∧ a * b' ≤ N) ∧
          ((a * b) % Q = s % Q ∧ (a * b') % Q = s % Q)),
        eC ((a : ℝ) * (((b : ℝ) - b') * θ)) := by
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  unfold progPhase
  by_cases h1 : a * b ≤ N ∧ (a * b) % Q = s % Q <;>
    by_cases h2 : a * b' ≤ N ∧ (a * b') % Q = s % Q
  · rw [if_pos h1, if_pos h2, if_pos ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩, ← eC_neg, ← eC_add]
    congr 1; push_cast; ring
  · rw [if_pos h1, if_neg h2, map_zero, mul_zero, if_neg (fun h => h2 ⟨h.1.2, h.2.2⟩)]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 ⟨h.1.1, h.2.1⟩)]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 ⟨h.1.1, h.2.1⟩)]

/-- The progression correlation vanishes off the class of `b` (reduced `s`). -/
theorem prog_corr_zero (N Q s K b b' : ℕ) (θ : ℝ) (hs : Nat.Coprime s Q) (hne : b' % Q ≠ b % Q) :
    ‖∑ a ∈ Icc 1 K, progPhase N Q s θ (a * b) * conj (progPhase N Q s θ (a * b'))‖ = 0 := by
  rw [prog_corr_eq, prog_corr_vanish N K Q s b b' hs hne, sum_empty, norm_zero]

end

end H1AVinogradov

#print axioms H1AVinogradov.typeII_prog_linear_block
#print axioms H1AVinogradov.prog_corr_eq
#print axioms H1AVinogradov.prog_corr_zero
