import Mathlib
import DigitSums.H1A.VinogradovProgCol
import DigitSums.H1A.VinogradovProgression
/-!
# Type II correlations on a progression (Q9117 persist round, RESIDUAL 2(e)(iii), first brick)

`prog_Icc_bound`: `‖Σ_{1≤a≤L, a≡r (Q)} e(ax)‖ ≤ ⌊(L+1)/Q⌋ + 2`, and `≤ 1/(2‖Qx‖) + 1`.
`prog_corr_bound`: for `S = {m ≤ N : m ≡ s (Q)}`, `(b, Q) = 1` and `b' ≡ b (Q)`, the Type II correlation
`Σ_{a ≤ K : ab, ab' ∈ S} e(a(b − b')θ)` has norm `≤ ⌊(K+1)/Q⌋ + 2` and `≤ 1/(2‖Q(b−b')θ‖) + 1`.
With `b' = b + Qh`, the frequency is `h·Q²θ = hα₂` (frozen ll. 838–843).
-/

namespace H1AVinogradov

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
open scoped BigOperators

noncomputable section

theorem prog_Icc_bound (L Q r : ℕ) (hQ : 1 ≤ Q) (x : ℝ) :
    ‖∑ a ∈ (Icc 1 L).filter (fun a => a % Q = r % Q), eC ((a : ℝ) * x)‖ ≤
      (((L + 1) / Q : ℕ) : ℝ) + 1 + 1 ∧
    (distInt ((Q : ℝ) * x) ≠ 0 →
      ‖∑ a ∈ (Icc 1 L).filter (fun a => a % Q = r % Q), eC ((a : ℝ) * x)‖ ≤
        1 / (2 * distInt ((Q : ℝ) * x)) + 1) := by
  set f : ℕ → ℂ := fun n => if n % Q = r % Q then eC ((n : ℝ) * x) else 0 with hf
  have hfull : ∑ b ∈ (range (L + 1)).filter (fun b => b % Q = r % Q), eC ((b : ℝ) * x) =
      ∑ a ∈ (Icc 1 L).filter (fun a => a % Q = r % Q), eC ((a : ℝ) * x) + f 0 := by
    rw [sum_filter, sum_filter, sum_range_succ', sum_Icc_one_eq_range]
  have h0 : ‖f 0‖ ≤ 1 := by
    simp only [hf]; split_ifs
    · exact le_of_eq (eC_norm _)
    · simp
  have hb := prog_column_bound (L + 1) Q r hQ x
  rw [hfull] at hb
  have key : ∀ (S : ℂ) (B : ℝ), ‖S + f 0‖ ≤ B → ‖S‖ ≤ B + 1 := fun S B h => by
    calc ‖S‖ = ‖(S + f 0) - f 0‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖S + f 0‖ + ‖f 0‖ := norm_sub_le _ _
      _ ≤ B + 1 := add_le_add h h0
  exact ⟨key _ _ hb.1, fun hd => key _ _ (hb.2 hd)⟩

/-- **Type II correlation on a progression.** -/
theorem prog_corr_bound (N K Q s b b' : ℕ) (θ : ℝ) (hQ : 1 ≤ Q) (hb : Nat.Coprime b Q)
    (hbb : b' % Q = b % Q) :
    ‖∑ a ∈ (Icc 1 K).filter (fun a => (a * b ≤ N ∧ a * b' ≤ N) ∧
        ((a * b) % Q = s % Q ∧ (a * b') % Q = s % Q)),
      eC ((a : ℝ) * (((b : ℝ) - b') * θ))‖ ≤ (((K + 1) / Q : ℕ) : ℝ) + 1 + 1 ∧
    (distInt ((Q : ℝ) * (((b : ℝ) - b') * θ)) ≠ 0 →
      ‖∑ a ∈ (Icc 1 K).filter (fun a => (a * b ≤ N ∧ a * b' ≤ N) ∧
          ((a * b) % Q = s % Q ∧ (a * b') % Q = s % Q)),
        eC ((a : ℝ) * (((b : ℝ) - b') * θ))‖ ≤
        1 / (2 * distInt ((Q : ℝ) * (((b : ℝ) - b') * θ))) + 1) := by
  obtain ⟨r, hr⟩ := prog_residue_inv Q s b hQ hb
  obtain ⟨L, hLK, hL⟩ := filter_initial N K b b'
  have hset : (Icc 1 K).filter (fun a => (a * b ≤ N ∧ a * b' ≤ N) ∧
        ((a * b) % Q = s % Q ∧ (a * b') % Q = s % Q)) =
      (Icc 1 L).filter (fun a => a % Q = r % Q) := by
    rw [← filter_filter, hL]
    refine filter_congr fun a _ => ?_
    have hab' : (a * b') % Q = (a * b) % Q := by rw [Nat.mul_mod, hbb, ← Nat.mul_mod]
    rw [hab', and_self, mul_comm, hr a]
  rw [hset]
  have h := prog_Icc_bound L Q r hQ (((b : ℝ) - b') * θ)
  have hmono : (((L + 1) / Q : ℕ) : ℝ) ≤ (((K + 1) / Q : ℕ) : ℝ) := by
    have : (L + 1) / Q ≤ (K + 1) / Q := Nat.div_le_div_right (by omega)
    exact_mod_cast this
  exact ⟨by linarith [h.1], h.2⟩

/-- For `b' = b + Qh` the correlation frequency is `h·(Q²θ) = hα₂`. -/
theorem prog_corr_freq (Q b h : ℕ) (θ : ℝ) :
    distInt ((Q : ℝ) * (((b : ℝ) - ((b + Q * h : ℕ) : ℝ)) * θ)) =
      distInt ((h : ℝ) * ((Q : ℝ) ^ 2 * θ)) := by
  rw [show (Q : ℝ) * (((b : ℝ) - ((b + Q * h : ℕ) : ℝ)) * θ) = -((h : ℝ) * ((Q : ℝ) ^ 2 * θ)) by
    push_cast; ring]
  exact distInt_neg _

end

end H1AVinogradov

#print axioms H1AVinogradov.prog_Icc_bound
#print axioms H1AVinogradov.prog_corr_bound
#print axioms H1AVinogradov.prog_corr_freq
