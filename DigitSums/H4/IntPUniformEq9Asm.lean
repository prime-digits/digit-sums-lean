import Mathlib
import DigitSums.H4.IntPUniformLow
import DigitSums.H4.IntPC_eq9

/-!
# G2 pairs, eq9 (thread peq9): per-test bounds and the assembly with savings before `P`

Uniform forms of `claimP_eq9_Bnd`, `claimP_eq9_bnd_max`, `claimP_eq9_bnd_mono` and the proof of
`claimP_eq9_holds` (`ℓ0 = min ℓ1 (θ/(800η₁))`, saving `θ/2`, both before `P`).
Conclusion: `eq9PU_of_bnds`, `Eq9PU` from the five per-test bounds in uniform form.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPU

open H4.Int H4.IntP

noncomputable section

/-- `claimP_eq9_Bnd`, uniform form: `θ` and `ℓ1` before `P`. -/
def Eq9BndPU (b d : ℕ) (u : ℝ) (F : claimP_eq9_FT) : Prop :=
  PRegimeU d (fun pp => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 →
    ∀ Nmax : ℕ, ForPPU b d u pp (fun P pcs =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ N ≤ Nmax,
      ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
      ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → ∀ v ∈ (pcs ν K).base.endpts ℓ, ∀ i : Bool,
          ∀ ω : Fin N → Bool, F (pcs ν K) ℓ N s l n v i ω ≤ C * (pcs ν K).Xr ^ (-θ)))

/-- `claimP_eq9_bnd_max`, uniform form. -/
theorem eq9_bnd_maxPU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (u : ℝ) (F G : claimP_eq9_FT)
    (hF : Eq9BndPU b d u F) (hG : Eq9BndPU b d u G) :
    Eq9BndPU b d u (fun pc ℓ N s l n v i ω => max (F pc ℓ N s l n v i ω)
      (G pc ℓ N s l n v i ω)) := by
  refine pregimeU_mono (pregimeU_and hF hG) ?_
  rintro pp ⟨⟨θ1, hθ1, ℓ1, hℓ1, H1⟩, ⟨θ2, hθ2, ℓ2, hℓ2, H2⟩⟩
  refine ⟨min θ1 θ2, lt_min hθ1 hθ2, min ℓ1 ℓ2, lt_min hℓ1 hℓ2, fun ℓ hℓ hℓ' Nmax => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C1, hC1, ν1', K1⟩ :=
    H1 ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν2, K2⟩ :=
    H2 ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)) Nmax P hPd hlead CP hCP ν1 bands hbands
  refine ⟨max C1 C2, le_trans hC1 (le_max_left _ _), max ν1' ν2,
    fun ν hν K hK N hN s hs l n h1 h2 h3 h4 v hv i ω => ?_⟩
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hX : 1 ≤ pc.Xr := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hX0 : 0 ≤ pc.Xr := by linarith
  have mono : ∀ θ, min θ1 θ2 ≤ θ → ∀ C0, C0 ≤ max C1 C2 → 0 ≤ C0 →
      C0 * pc.Xr ^ (-θ) ≤ max C1 C2 * pc.Xr ^ (-min θ1 θ2) := by
    intro θ hθ C0 hC0 hC00
    exact mul_le_mul hC0 (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
      (Real.rpow_nonneg hX0 _) (le_trans hC00 hC0)
  exact max_le
    ((K1 ν (le_of_max_le_left hν) K hK N hN s hs l n h1 h2 h3 h4 v hv i ω).trans
      (mono θ1 (min_le_left _ _) C1 (le_max_left _ _) hC1))
    ((K2 ν (le_of_max_le_right hν) K hK N hN s hs l n h1 h2 h3 h4 v hv i ω).trans
      (mono θ2 (min_le_right _ _) C2 (le_max_right _ _) hC2))

/-- `claimP_eq9_bnd_mono`, uniform form. -/
theorem eq9_bnd_monoPU (b d : ℕ) (u : ℝ) (F G : claimP_eq9_FT)
    (hFG : ∀ pc ℓ N s l n v i ω, F pc ℓ N s l n v i ω ≤ G pc ℓ N s l n v i ω)
    (hG : Eq9BndPU b d u G) : Eq9BndPU b d u F := by
  refine pregimeU_mono hG ?_
  rintro pp ⟨θ, hθ, ℓ1, hℓ1, H⟩
  refine ⟨θ, hθ, ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, K⟩ := H ℓ hℓ hℓ' Nmax P hPd hlead CP hCP ν1 bands hbands
  exact ⟨C, hC, ν0, fun ν hν K' hK N hN s hs l n h1 h2 h3 h4 v hv i ω =>
    (hFG _ _ _ _ _ _ _ _ _).trans (K ν hν K' hK N hN s hs l n h1 h2 h3 h4 v hv i ω)⟩

/-- `claimP_eq9_basic`, uniform form. -/
theorem eq9_basicPU (d : ℕ) : PRegimeU d (fun pp => 0 < pp.η1 ∧ 0 < pp.χ ∧ pp.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha hc0
  exact ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 h1 _ => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h3, h4.le⟩⟩⟩⟩

/-- `claimP_eq9_basic2`, uniform form. -/
theorem eq9_basic2PU (d : ℕ) :
    PRegimeU d (fun pp => 0 < pp.η1 ∧ pp.η1 ≤ 1 / 1000 ∧ 0 < pp.χ ∧ pp.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha hc0
  exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
    ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on the five per-test bounds in uniform form): `Eq9PU`, the proof of
`claimP_eq9_holds` with `ℓ0 = min ℓ1 (θ/(800η₁))` and the saving `θ/2` before `P`. -/
theorem eq9PU_of_bnds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (u : ℝ)
    (h1 : Eq9BndPU b d u claimP_eq9_F1) (h2 : Eq9BndPU b d u claimP_eq9_F2)
    (h3 : Eq9BndPU b d u claimP_eq9_F3) (h4 : Eq9BndPU b d u claimP_eq9_F4)
    (h5 : Eq9BndPU b d u claimP_eq9_F5) : Eq9PU b d u := by
  refine pregimeU_mono (pregimeU_and (eq9_basicPU d) (eq9_bnd_maxPU b hb d u _ _
    (eq9_bnd_maxPU b hb d u _ _ (eq9_bnd_maxPU b hb d u _ _
      (eq9_bnd_maxPU b hb d u _ _ h1 h2) h3) h4) h5)) ?_
  rintro pp ⟨⟨hη, hχ, hχ1⟩, ⟨θ, hθ, ℓ1, hℓ1, H⟩⟩
  refine ⟨min ℓ1 (θ / (800 * pp.η1)), lt_min hℓ1 (by positivity), fun ℓ hℓ hℓ0 Nmax => ?_⟩
  have hℓθ : 100 * (ℓ * pp.η1) ≤ θ / 8 := by
    have h := lt_of_lt_of_le hℓ0 (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨θ / 2, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HC⟩ :=
    H ℓ hℓ (lt_of_lt_of_le hℓ0 (min_le_left _ _)) Nmax P hPd hlead CP hCP ν1 bands hbands
  set pcs : ℕ → ℕ → PCtx := fun ν K => ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩
    with hpcs
  refine ⟨90 * (2 + 1 / (θ / 4 * Real.log 2)) * 2 ^ Nmax * C, ?_, ν0,
    fun ν hν K hK N hN s hs => ?_⟩
  · have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact claimP_eq9_step (pcs ν K) hb hη hχ hχ1 θ ℓ hθ hℓ hℓθ C hC Nmax hN s
    (fun l n a1 a2 a3 a4 v hv i ω => HC ν hν K hK N hN s hs l n a1 a2 a3 a4 v hv i ω)

end

end H4.IntPU

#print axioms H4.IntPU.eq9_bnd_maxPU
#print axioms H4.IntPU.eq9_bnd_monoPU
#print axioms H4.IntPU.eq9_basic2PU
#print axioms H4.IntPU.eq9PU_of_bnds
