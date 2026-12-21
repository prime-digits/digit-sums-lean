import Mathlib
import DigitSums.H4.IntPQUniformBlockExt

/-!
# The identity-line clause of `T9` fails at a glued corner (Q12957, continuation)

If a sample has a corner `ω ≠ 0` whose abstract slope equals the zero corner's slope (the glued
`(0, ω')` situation of the `y`-shift directions), and the first-clause resonance
`l/U + n/b^v = 0` is available at some endpoint `v` with `1 ≤ |l|,|n| ≤ L^100`, then
`claimPQ_block_deletion_T9` is false.  So the `N + r` copies `BDensityExtQU` etc. quantify over
samples that exclude every glued sample: they are vacuous on exactly the family that
`BlockDelExtQ0` needs.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQU

open H4.Int H4.IntPQ H4.IntPU

noncomputable section

theorem T9_false_of_glued (ct : Ctx) (ℓ : ℝ) {N : ℕ} (sp : claimPQ_block_deletion_Smp N)
    (ω : Fin N → Bool) (hω : ω ≠ fun _ => false)
    (hglue : sp.a ω = sp.a (fun _ => false)) (hY : 0 < ct.Y)
    (v : ℕ) (hv : v ∈ (IntQ.C2.endpts ct) ℓ) (l n : ℤ)
    (hl1 : 1 ≤ |l|) (hl2 : |l| ≤ (ct.L ℓ : ℤ) ^ 100)
    (hn1 : 1 ≤ |n|) (hn2 : |n| ≤ (ct.L ℓ : ℤ) ^ 100)
    (hres : (l : ℝ) / ((ct.b : ℝ) ^ (IntQ.C2.B ct)) + (n : ℝ) / (ct.b : ℝ) ^ v = 0) :
    ¬ claimPQ_block_deletion_T9 ct ℓ sp := by
  intro h
  unfold claimPQ_block_deletion_T9 at h
  obtain ⟨-, -, h3⟩ := h l n hl1 hl2 hn1 hn2 v hv ω
  rcases h3 with ⟨hω', -⟩ | h3
  · exact hω hω'
  · have e : (l : ℝ) * (claimPQ_block_deletion_a ct sp (fun _ => false) : ℝ)
          / ((ct.b : ℝ) ^ (IntQ.C2.B ct))
        + (n : ℝ) * (claimPQ_block_deletion_a ct sp ω : ℝ) / (ct.b : ℝ) ^ v = 0 := by
      have : claimPQ_block_deletion_a ct sp ω = claimPQ_block_deletion_a ct sp (fun _ => false) :=
        hglue
      rw [this]
      have := congrArg (fun t => t * (claimPQ_block_deletion_a ct sp (fun _ => false) : ℝ)) hres
      simp only [add_mul, zero_mul] at this
      rw [← this]; ring
    rw [e] at h3
    have h0 : H4.dist1 0 = 0 := by simp [H4.dist1]
    rw [h0] at h3
    have : (0 : ℝ) < (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hY) _
    linarith

end

end H4.IntPQU

#print axioms H4.IntPQU.T9_false_of_glued
