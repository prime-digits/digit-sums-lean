import Mathlib
import DigitSums.H4.IntPQUniformBlock

/-!
# Block deletion for the extended `(N + r)`-cube: the three N-copies (Q12957, step 3 of Q12889)

`BDensityExtQU`, `BJYExtQU`, `BKboundExtQU` are the statements `BDensityPQU`, `BJYPQU`, `BKboundPQU`
with the corner count `N` replaced by `N + r` (samples `Smp (N + r)`, `N ≤ Nmax`).

* `BJYExtQU = BJYPQU` and `BKboundExtQU = BKboundPQU` literally: neither statement mentions `N`
  (`J/Y` small and the endpoint count `E0` depend on the context only).
* `BDensityExtQU` is a corollary of `BDensityPQU` at `Nmax + r` (`N' = N + r ≤ Nmax + r`).

These are RENAMINGS: they count as nothing toward `BlockDelExtQ0All`.  The `T9` hypothesis of the
copies is the identity-line test on all `2^(N+r)` corners, which is exactly what fails for the
glued corners `(0, ω')`; so the copies say nothing about the glued samples (see REPORT.md).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQU

open H4.Int H4.IntPQ H4.IntPU
open H4.IntP hiding claimP_eq4_Ico_sum claimP_eq4_R3 claimP_eq4_Xi claimP_eq4_e1 claimP_eq4_e2 claimP_eq4_e3 claimP_eq4_e4 claimP_eq4_hasse_eval claimP_eq4_kbox_card claimP_eq4_mono claimP_eq4_pc claimP_eq4_sum_pi5
open H4.IntQ (muQ BexQ)

noncomputable section

/-- `BDensityPQU` for samples of the `(N + r)`-cube. -/
def BDensityExtQU (b d r : ℕ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
    FBQU b d u pr (fun P cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp (N + r),
      claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ n : Fin (IntQ.block_deletion_K (cts ν K) (N := N + r) ℓ D) → ZMod (b ^ (cts ν K).lexp ℓ),
      claim_block_deletion_E (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D)
          (claimPQ_block_deletion_π (cts ν K) sp ℓ ρ D)
          (fun h => if claim_block_deletion_nvec b ((cts ν K).lexp ℓ) _
              (claimPQ_block_deletion_alpha (cts ν K) sp h) = n then 1 else 0)
        ≤ C * ((cts ν K).L ℓ : ℝ) ^
              ((IntQ.block_deletion_K (cts ν K) (N := N + r) ℓ D : ℝ) * ρ) *
            ((b ^ (cts ν K).lexp ℓ : ℕ) : ℝ)⁻¹ ^
              (IntQ.block_deletion_K (cts ν K) (N := N + r) ℓ D)))

/-- `BJYPQU` does not involve `N`: the extended copy is the same statement. -/
def BJYExtQU (b d : ℕ) (u : ℝ) : Prop := BJYPQU b d u

/-- `BKboundPQU` does not involve `N`: the extended copy is the same statement. -/
def BKboundExtQU (b d : ℕ) (u : ℝ) : Prop := BKboundPQU b d u

theorem bJYExtQU_of (b d : ℕ) (u : ℝ) (h : BJYPQU b d u) : BJYExtQU b d u := h

theorem bKboundExtQU_of (b d : ℕ) (u : ℝ) (h : BKboundPQU b d u) : BKboundExtQU b d u := h

/-- **PROVED** (renaming): `BDensityPQU` at `Nmax + r` gives the extended-cube copy. -/
theorem bDensityExtQU_of (b d r D : ℕ) (u : ℝ) (h : BDensityPQU b d D u) :
    BDensityExtQU b d r D u := by
  refine pregimeQU_mono h ?_
  rintro pp ⟨ℓ0, hℓ0, H⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  have H1 := H ℓ hℓ hℓ' (Nmax + r) ρ hρ hρ'
  intro P hP hlead CP hCP
  have H2 := H1 P hP hlead CP hCP
  unfold claimPQ_block_deletion_FB at H2 ⊢
  intro ν1 bands hb
  obtain ⟨C, hC, ν0, hν⟩ := H2 ν1 bands hb
  exact ⟨C, hC, ν0, fun ν hν0 K hK N hN sp hT n =>
    hν ν hν0 K hK (N + r) (by omega) sp hT n⟩

end

end H4.IntPQU
