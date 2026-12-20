import Mathlib
import DigitSums.H4.IntPQUniformBlockDen
import DigitSums.H4.IntPQC_eq9

/-!
# G2 pairs `d = 2`: `Eq9PQU` reduced to the five per-test estimates

Uniform forms of `claimPQ_eq9_Bnd` / `claimPQ_eq9_Est` (`BndQU`, `EstQU`: `θ`, `ℓ1` before `P`,
the constant and the threshold after), `bndQU_max`, `bndQU_mono`, and the port of
`claimPQ_eq9_of` (`eq9PQU_of_est`: `ℓ0 = min ℓ1 (θ/(800η₁))`, saving `θ/2`, before `P`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQU

open H4.Int H4.IntPQ H4.IntPU
open H4.IntP hiding claimP_eq4_Ico_sum claimP_eq4_R3 claimP_eq4_Xi claimP_eq4_e1 claimP_eq4_e2 claimP_eq4_e3 claimP_eq4_e4 claimP_eq4_hasse_eval claimP_eq4_kbox_card claimP_eq4_mono claimP_eq4_pc claimP_eq4_sum_pi5
open H4.IntQ (muQ BexQ)
noncomputable section

/-- `claimPQ_eq9_Bnd` for the regime choices `pp`, uniform: `θ`, `ℓ1` before `P`. -/
def BndQU (b d : ℕ) (u : ℝ) (pp : PPrm) (F : claimPQ_eq9_FT) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∀ Nmax : ℕ,
    ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
      ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → ∀ v ∈ H4.IntQ.C2.endpts (pcs ν K).base ℓ, ∀ i : Bool,
          ∀ ω : Fin N → Bool, F (pcs ν K) ℓ N s l n v i ω ≤ C * (pcs ν K).Xr ^ (-θ))

/-- `claimPQ_eq9_Est`, uniform form. -/
def EstQU (b d : ℕ) (u : ℝ) (F : claimPQ_eq9_FT) : Prop :=
  PRegimeQU d (fun pp => BndQU b d u pp F)

theorem bndQU_max (b d : ℕ) (hb : 2 ≤ b) (u : ℝ) (pp : PPrm) (F G : claimPQ_eq9_FT)
    (hF : BndQU b d u pp F) (hG : BndQU b d u pp G) :
    BndQU b d u pp (fun pc ℓ N s l n v i ω => max (F pc ℓ N s l n v i ω)
      (G pc ℓ N s l n v i ω)) := by
  obtain ⟨θ1, hθ1, ℓ1, hℓ1, H1⟩ := hF
  obtain ⟨θ2, hθ2, ℓ2, hℓ2, H2⟩ := hG
  refine ⟨min θ1 θ2, lt_min hθ1 hθ2, min ℓ1 ℓ2, lt_min hℓ1 hℓ2, fun ℓ hℓ hℓ' Nmax => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C1, hC1, ν1', K1⟩ := H1 ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax
    P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν2, K2⟩ := H2 ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)) Nmax
    P hPd hlead CP hCP ν1 bands hbands
  refine ⟨max C1 C2, le_trans hC1 (le_max_left _ _), max ν1' ν2,
    fun ν hν K hK N hN s hs l n h1 h2 h3 h4 v hv i ω => ?_⟩
  have hX : 1 ≤ ((⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ : PCtx)).Xr :=
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hX0 : 0 ≤ ((⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ : PCtx)).Xr := by linarith
  have mono : ∀ θ, min θ1 θ2 ≤ θ → ∀ C0, C0 ≤ max C1 C2 → 0 ≤ C0 →
      C0 * ((⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ : PCtx)).Xr ^ (-θ) ≤
        max C1 C2 * ((⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ : PCtx)).Xr ^ (-min θ1 θ2) := by
    intro θ hθ C0 hC0 hC00
    exact mul_le_mul hC0 (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
      (Real.rpow_nonneg hX0 _) (le_trans hC00 hC0)
  exact max_le
    ((K1 ν (le_of_max_le_left hν) K hK N hN s hs l n h1 h2 h3 h4 v hv i ω).trans
      (mono θ1 (min_le_left _ _) C1 (le_max_left _ _) hC1))
    ((K2 ν (le_of_max_le_right hν) K hK N hN s hs l n h1 h2 h3 h4 v hv i ω).trans
      (mono θ2 (min_le_right _ _) C2 (le_max_right _ _) hC2))

theorem bndQU_mono (b d : ℕ) (u : ℝ) (pp : PPrm) (F G : claimPQ_eq9_FT)
    (hFG : ∀ pc ℓ N s l n v i ω, F pc ℓ N s l n v i ω ≤ G pc ℓ N s l n v i ω)
    (hG : BndQU b d u pp G) : BndQU b d u pp F := by
  obtain ⟨θ, hθ, ℓ1, hℓ1, H⟩ := hG
  refine ⟨θ, hθ, ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, K⟩ := H ℓ hℓ hℓ' Nmax P hPd hlead CP hCP ν1 bands hbands
  exact ⟨C, hC, ν0, fun ν hν K' hK N hN s hs l n h1 h2 h3 h4 v hv i ω =>
    (hFG _ _ _ _ _ _ _ _ _).trans (K ν hν K' hK N hN s hs l n h1 h2 h3 h4 v hv i ω)⟩

/-- the small-parameter facts of `claimPQ_eq9_basic`, uniform form. -/
theorem eq9_basicQU (d : ℕ) : PRegimeQU d (fun pp => 0 < pp.η1 ∧ 0 < pp.χ ∧ pp.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha hc0
  exact ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 h1 _ => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h3, h4.le⟩⟩⟩⟩

/-- the small-parameter facts of `claimPQ_eq9_basic2`, uniform form. -/
theorem eq9_basic2QU (d : ℕ) :
    PRegimeQU d (fun pp => 0 < pp.η1 ∧ pp.η1 ≤ 1 / 1000 ∧ 0 < pp.χ ∧ pp.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha hc0
  exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
    ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩

set_option maxHeartbeats 2000000 in
/-- **PROVED** (from the five uniform per-test estimates): `Eq9PQU`, the proof of
`claimPQ_eq9_of` with `ℓ0` and the saving before `P`. -/
theorem eq9PQU_of_est (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (u : ℝ)
    (e1 : EstQU b d u claimPQ_eq9_F1) (e2 : EstQU b d u claimPQ_eq9_F2)
    (e3 : EstQU b d u claimPQ_eq9_F3) (e4 : EstQU b d u claimPQ_eq9_F4)
    (e5 : EstQU b d u claimPQ_eq9_F5) : Eq9PQU b d u := by
  refine pregimeQU_mono (pregimeQU_and (eq9_basicQU d) (pregimeQU_and e1 (pregimeQU_and e2
    (pregimeQU_and e3 (pregimeQU_and e4 e5))))) ?_
  rintro pp ⟨⟨hη, hχ, hχ1⟩, h1, h2, h3, h4, h5⟩
  have hall := bndQU_max b d hb u pp _ _
    (bndQU_max b d hb u pp _ _
      (bndQU_max b d hb u pp _ _
        (bndQU_max b d hb u pp _ _ h1 h2) h3) h4) h5
  obtain ⟨θ, hθ, ℓ1, hℓ1, H⟩ := hall
  refine ⟨min ℓ1 (θ / (800 * pp.η1)), lt_min hℓ1 (by positivity), fun ℓ hℓ hℓ0 Nmax => ?_⟩
  have hℓθ : 100 * (ℓ * pp.η1) ≤ θ / 8 := by
    have h := lt_of_lt_of_le hℓ0 (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨θ / 2, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HC⟩ := H ℓ hℓ (lt_of_lt_of_le hℓ0 (min_le_left _ _)) Nmax
    P hPd hlead CP hCP ν1 bands hbands
  refine ⟨90 * (2 + 1 / (θ / 4 * Real.log 2)) * 2 ^ Nmax * C, ?_, ν0,
    fun ν hν K hK N hN s hs => ?_⟩
  · have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact claimPQ_eq9_step (⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ : PCtx) hb hη hχ hχ1
    θ ℓ hθ hℓ hℓθ C hC Nmax hN s
    (fun l n a1 a2 a3 a4 v hv i ω => HC ν hν K hK N hN s hs l n a1 a2 a3 a4 v hv i ω)

/-- **G2 pairs `d = 2`**: the uniform pair estimate from the five per-test estimates. -/
theorem pairEst_quad_uniform_of_est (b : ℕ) (hb : 2 ≤ b)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) (D : ℕ)
    (e1 : EstQU b 2 u claimPQ_eq9_F1) (e2 : EstQU b 2 u claimPQ_eq9_F2)
    (e3 : EstQU b 2 u claimPQ_eq9_F3) (e4 : EstQU b 2 u claimPQ_eq9_F4)
    (e5 : EstQU b 2 u claimPQ_eq9_F5) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      PairEstC b P γ u D c :=
  pairEst_quad_uniform_of_eq9 b hb γ hγ u hu D (eq9PQU_of_est b hb 2 u e1 e2 e3 e4 e5)

end

end H4.IntPQU

#print axioms H4.IntPQU.bndQU_max
#print axioms H4.IntPQU.bndQU_mono
#print axioms H4.IntPQU.eq9PQU_of_est
#print axioms H4.IntPQU.pairEst_quad_uniform_of_est
