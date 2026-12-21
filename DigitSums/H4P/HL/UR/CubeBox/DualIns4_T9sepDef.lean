import DigitSums.H4P.HL.UR.CubeBox.DualIns4_T9sep
import DigitSums.H4.IntPQC_block_deletion

/-!
# DualIns4 (Q12999): `T9sep`, the value-dichotomy clause of the sampling event, and its wiring

`T9sep` is stated beside `claimPQ_block_deletion_T9` (same `Lc`, `Yq`, endpoint set; ranges `|n| ≤ 2 Lc`
because differences of two resonant indices live in that range).  It is a dichotomy on VALUES
(equal mod 1 or `Yq`-separated), not separation of indices: distinct indices share frequencies
(glued corners `a_ω = a_0`; `n L^j = n'` across endpoints).  OPEN content: that `T9sep` holds on the
passing samples with failure mass `≤ Y^{-c}` (a statement about the sampling law).
-/

open Finset BigOperators

namespace H4P.HL.UR.DC.DualIns4

open H4 H4.IntPQ H4.Int H4.IntP

noncomputable section

/-- **T9sep** (statement only; OPEN as a property of sampled schedules). -/
def T9sep (ct : Ctx) (ℓ : ℝ) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) : Prop :=
  let a : (Fin N → Bool) → ℝ := fun ω => ((claimPQ_block_deletion_a ct sp ω : ℤ) : ℝ)
  let Lc2 : ℤ := 2 * (ct.L ℓ : ℤ) ^ 100
  let Yq : ℝ := (ct.Y : ℝ) ^ (-(1 / 4 : ℝ))
  ∀ n n' : ℤ, 1 ≤ |n| → |n| ≤ Lc2 → 1 ≤ |n'| → |n'| ≤ Lc2 →
    ∀ v ∈ (IntQ.C2.endpts ct) ℓ, ∀ v' ∈ (IntQ.C2.endpts ct) ℓ, ∀ ω ω' : Fin N → Bool,
      (∃ z : ℤ, n * a ω / (ct.b : ℝ) ^ v - n' * a ω' / (ct.b : ℝ) ^ v' = z) ∨
        Yq ≤ dist1 (n * a ω / (ct.b : ℝ) ^ v - n' * a ω' / (ct.b : ℝ) ^ v')

/-- **PROVED (wiring)**: `T9sep` feeds the merged Fejér averaging on any finite family of resonant
terms `k ↦ (ω_k, v_k, n_k)` (frequency `n a_ω / b^v` in every coordinate `σ_j`, `r ≥ 1`). -/
theorem avg_of_T9sep (ct : Ctx) (ℓ : ℝ) {N : ℕ} (sp : claimPQ_block_deletion_Smp N)
    (hs : T9sep ct ℓ sp) (hY : 4 ≤ ct.Y) (r : ℕ) (hr : 0 < r) (m : ℕ) (c : Fin m → ℂ)
    (ω : Fin m → (Fin N → Bool)) (v : Fin m → ℕ) (nn : Fin m → ℤ)
    (hv : ∀ k, v k ∈ (IntQ.C2.endpts ct) ℓ) (hn1 : ∀ k, 1 ≤ |nn k|)
    (hn2 : ∀ k, |nn k| ≤ 2 * (ct.L ℓ : ℤ) ^ 100) :
    ∃ (S : Finset (Fin m)) (c' : Fin m → ℂ),
      (∑ k ∈ S, ‖c' k‖) ≤ ∑ k : Fin m, ‖c k‖ ∧
      ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-((Nat.sqrt ct.Y : ℕ) : ℤ)) (Nat.sqrt ct.Y : ℕ)),
        (∏ j : Fin r, fejerWeight (Nat.sqrt ct.Y) (σ j)) *
          ‖∑ k : Fin m, c k * Spec.e (∑ _j : Fin r,
              ((nn k : ℝ) * ((claimPQ_block_deletion_a ct sp (ω k) : ℤ) : ℝ) / (ct.b : ℝ) ^ v k) * (σ _j : ℝ))‖
      ≤ Real.sqrt (∑ k ∈ S, ‖c' k‖ ^ 2
          + (∑ k : Fin m, ‖c k‖) ^ 2 * (ct.Y : ℝ) ^ (-(1 / 2 : ℝ))) := by
  refine fejer_pi_avg_norm_sched_merge r ct.Y hY m c
    (fun k _ => (nn k : ℝ) * ((claimPQ_block_deletion_a ct sp (ω k) : ℤ) : ℝ) / (ct.b : ℝ) ^ v k) ?_
  intro k k'
  rcases hs (nn k) (nn k') (hn1 k) (hn2 k) (hn1 k') (hn2 k') (v k) (hv k) (v k') (hv k') (ω k) (ω k')
    with ⟨z, hz⟩ | h
  · left; intro j; exact ⟨z, hz⟩
  · right; exact ⟨⟨0, hr⟩, h⟩

end

end H4P.HL.UR.DC.DualIns4

#print axioms H4P.HL.UR.DC.DualIns4.avg_of_T9sep
