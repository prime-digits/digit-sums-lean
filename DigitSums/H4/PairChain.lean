import Mathlib
import DigitSums.H4.PairBridge
import DigitSums.H4.IntPairQuadSkeleton
import DigitSums.H4.IntPC_separation_exists
import DigitSums.H4.IntPC_bands_exist
import DigitSums.H4.IntPC_eq4
import DigitSums.H4.IntPC_eq5
import DigitSums.H4.IntPC_mass
import DigitSums.H4.IntPC_stability
import DigitSums.H4.IntPC_eq6
import DigitSums.H4.IntPC_guard
import DigitSums.H4.IntPC_cauchy_step
import DigitSums.H4.IntPC_sampling
import DigitSums.H4.IntPC_high_bands_deleted
import DigitSums.H4.IntPC_eq9
import DigitSums.H4.IntPC_block_deletion
import DigitSums.H4.IntPC_law_mass
import DigitSums.H4.IntPQC_separation_exists
import DigitSums.H4.IntPQC_bands_exist
import DigitSums.H4.IntPQC_eq4
import DigitSums.H4.IntPQC_eq5quad
import DigitSums.H4.IntPQC_mass
import DigitSums.H4.IntPQC_stability
import DigitSums.H4.IntPQC_eq6
import DigitSums.H4.IntPQC_guard
import DigitSums.H4.IntPQC_cauchy_step
import DigitSums.H4.IntPQC_sampling
import DigitSums.H4.IntPQC_high_bands_deleted
import DigitSums.H4.IntPQC_eq9
import DigitSums.H4.IntPQC_block_deletion
import DigitSums.H4.IntPQC_law_mass
import DigitSums.H4L.PQMixedHarm

/-!
# PairChain (Q8010b): the pair estimate `PairEst` for every degree `≥ 2`
-/

namespace H4

/-! ## The `d = 2` pair test (9): the legacy names, sorry-free

These three theorems used to sit in `H4/IntPQC_eq9.lean`, where `claimPQ_eq9_mixed_harm` was
proved by `sorry`. Same names, same statements; the proofs now go through the sorry-free
`H4L.PQ.mixed_harm : H4.IntPQ.MixedHarm` (`H4L/PQMixedHarm.lean`) and the copies
`claimPQ_eq9_bnd_T3path_of_harm`, `claimPQ_eq9_of_harm` of `H4L/PQClose.lean`. -/

section LegacyEq9

open Finset Polynomial
open scoped Classical

namespace IntPQ

open H4.Int H4.IntP
open H4.IntQ (muQ BexQ)

/-- the harmonics of the mixed phase at `ω ≠ 0` for the `d = 2` pair are power-small on average
over the pair sampling law (PR "Quadratics" l.50–72); proof: `H4L.PQ.mixed_harm`. -/
theorem claimPQ_eq9_mixed_harm (h5 : claimPQ_eq5quad) (hst : claimPQ_stability)
    (hms : claimPQ_mass) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ)
    (hu : 0 < u) :
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧
      ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∀ Nmax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ K, Kok b u ν K → ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
        ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → ∀ v ∈ H4.IntQ.C2.endpts (pcs ν K).base ℓ, ∀ i : Bool,
        ∀ ω : Fin N → Bool, (ω ≠ fun _ => false) → ∀ m : ℤ, m ≠ 0 →
        (|m| : ℝ) ≤ ((pcs ν K).base.Y : ℝ) ^ (0.001 : ℝ) →
          claimPQ_eq9_hsum (pcs ν K) s l n v i ω m ≤ C * (pcs ν K).Xr ^ (-θ))) :=
  H4L.PQ.mixed_harm h5 hst hms b hb P hd hlead γ hγ D u hu

/-- mixed test at `ω ≠ 0`, either label: Fejér majorant `claim_eq9_fejer` + harmonics
`claimPQ_eq9_mixed_harm` (INT `claim_eq9_mixed_path`). -/
theorem claimPQ_eq9_bnd_T3path (h5 : claimPQ_eq5quad) (hst : claimPQ_stability)
    (hms : claimPQ_mass) : claimPQ_eq9_Est claimPQ_eq9_F5 :=
  claimPQ_eq9_bnd_T3path_of_harm H4L.PQ.mixed_harm h5 hst hms

theorem claimPQ_eq9_of (h5 : claimPQ_eq5quad) (hst : claimPQ_stability)
    (hms : claimPQ_mass) : claimPQ_eq9 :=
  claimPQ_eq9_of_harm H4L.PQ.mixed_harm h5 hst hms

end IntPQ

end LegacyEq9

theorem pairClaims_holds : PairClaims := by
  have h4 := IntP.claimP_eq4_holds
  have hm := IntP.claimP_mass_holds h4
  have hst := IntP.claimP_stability_holds h4 hm
  have h6 := IntP.claimP_eq6_holds
  have hg := IntP.claimP_guard_holds hm hst
  have hcs := IntP.claimP_cauchy_step_holds h6
  have hsep := IntP.claimP_separation_exists_holds
  exact ⟨hsep, IntP.claimP_bands_exist_holds hsep, IntP.claimP_sampling_holds hm hst,
    IntP.claimP_high_bands_deleted_holds hm hg hcs,
    IntP.claimP_eq9_holds h4 IntP.claimP_eq5_holds hm hst,
    IntP.claimP_block_deletion_holds, IntP.claimP_law_mass_holds hm⟩

/-- PR's pair estimate for every degree `≥ 3`. -/
theorem pairEst_deg3 (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ)
    (hu : 0 < u) : PairEst b P γ u :=
  pairEst_deg3_of_claims pairClaims_holds b hb P hd hlead γ hγ u hu

/-- PR's pair estimate for quadratics. -/
theorem pairEst_quad (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ)
    (hu : 0 < u) : PairEst b P γ u := by
  have h4 := IntPQ.claimPQ_eq4_holds
  have hm := IntPQ.claimPQ_mass_holds
  have hst := IntPQ.claimPQ_stability_of hm
  have h6 := IntPQ.claimPQ_eq6_holds
  have hg := IntPQ.claimPQ_guard_of hm hst
  have hcs := IntPQ.claimPQ_cauchy_step_of h6
  exact IntPQ.pairQ_from_claims IntPQ.claimPQ_separation_exists_holds IntPQ.claimPQ_bands_exist_holds
    (IntPQ.claimPQ_sampling_of hm hst) (IntPQ.claimPQ_high_bands_deleted_of hm hg hcs)
    (IntPQ.claimPQ_eq9_of IntPQ.claimPQ_eq5quad_holds hst hm) IntPQ.claimPQ_block_deletion_holds
    IntPQ.claimPQ_law_mass_holds b hb P hd hlead γ hγ u hu

theorem pairEst_ge2 (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ)
    (hu : 0 < u) : PairEst b P γ u := by
  rcases (show P.natDegree = 2 ∨ 3 ≤ P.natDegree by omega) with h | h
  · exact pairEst_quad b hb P h hlead γ hγ u hu
  · exact pairEst_deg3 b hb P h hlead γ hγ u hu

end H4

#print axioms H4.pairEst_deg3
#print axioms H4.pairEst_quad
#print axioms H4.IntPQ.claimPQ_eq9_of
