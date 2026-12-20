import Mathlib
import DigitSums.H4.IntPQUniformHigh
import DigitSums.H4.IntPQC_block_deletion

/-!
# G2 pairs `d = 2`: block deletion reduced to five uniform inputs

Ports of `claimPQ_block_deletion_core` (`bCorePQU_of`) and `claimPQ_block_deletion_holds`
(`blockDelPQU_of_core`): `ℓ0 = min (ℓa, ℓu, ℓd)`, `Kmax = 2^Nmax E0 + D + 2` and the saving
`min (cJ, ca, cu)` are chosen before `P`, from the five uniform inputs `BDeletePQU`,
`BUniformPQU`, `BDensityPQU`, `BJYPQU`, `BKboundPQU` (closed `Prop`s, the pair analogues of the
public `claimPQ_block_deletion_delete/uniform/density/JY/Kbound`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQU

open H4.Int H4.IntPQ H4.IntPU
open H4.IntP hiding claimP_eq4_Ico_sum claimP_eq4_R3 claimP_eq4_Xi claimP_eq4_e1 claimP_eq4_e2 claimP_eq4_e3 claimP_eq4_e4 claimP_eq4_hasse_eval claimP_eq4_kbox_card claimP_eq4_mono claimP_eq4_pc claimP_eq4_sum_pi5
open H4.IntQ (muQ BexQ)

noncomputable section

/-- the block-deletion band quantifier (base contexts `cts ν K : Ctx`) after `P` and `C_P`. -/
def FBQU (b d : ℕ) (u : ℝ) (pp : PPrm) (Ψ : ℤ[X] → (ℕ → ℕ → Ctx) → Prop) : Prop :=
  ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → ∀ CP : ℕ, CPOKP b P CP →
    claimPQ_block_deletion_FB b P u (pwithCP pp CP) (Ψ P)

/-- `claimPQ_block_deletion_delete`, uniform form (open). -/
def BDeletePQU (b d : ℕ) (γ : ℝ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    FBQU b d u pr (fun P cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ τ ∈ Fintype.piFinset (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D),
      ‖avg (cts ν K).Y (claim_block_deletion_cube _ (τ - τ')
          (claimPQ_block_deletion_F0 (cts ν K) sp γ))‖
        ≤ ‖avg (cts ν K).Y (claim_block_deletion_cube _ (τ - τ')
            (claimPQ_block_deletion_g (cts ν K) sp γ ℓ))‖ + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `claimPQ_block_deletion_uniform`, uniform form (open). -/
def BUniformPQU (b d : ℕ) (γ : ℝ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    FBQU b d u pr (fun P cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ τ ∈ Fintype.piFinset (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D),
      ‖avg (cts ν K).Y (claim_block_deletion_cube _ (τ - τ')
          (claimPQ_block_deletion_g (cts ν K) sp γ ℓ))‖
        ≤ ‖claim_block_deletion_Phi b γ ((cts ν K).lexp ℓ) _
            (claimPQ_block_deletion_alpha (cts ν K) sp (τ - τ'))‖
          + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `claimPQ_block_deletion_density`, uniform form (open; no saving). -/
def BDensityPQU (b d : ℕ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
    FBQU b d u pr (fun P cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ n : Fin (IntQ.block_deletion_K (cts ν K) (N := N) ℓ D) → ZMod (b ^ (cts ν K).lexp ℓ),
      claim_block_deletion_E (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D)
          (claimPQ_block_deletion_π (cts ν K) sp ℓ ρ D)
          (fun h => if claim_block_deletion_nvec b ((cts ν K).lexp ℓ) _
              (claimPQ_block_deletion_alpha (cts ν K) sp h) = n then 1 else 0)
        ≤ C * ((cts ν K).L ℓ : ℝ) ^ ((IntQ.block_deletion_K (cts ν K) (N := N) ℓ D : ℝ) * ρ) *
            ((b ^ (cts ν K).lexp ℓ : ℕ) : ℝ)⁻¹ ^ (IntQ.block_deletion_K (cts ν K) (N := N) ℓ D)))

/-- `claimPQ_block_deletion_JY`, uniform form (open). -/
def BJYPQU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pr => ∃ c : ℝ, 0 < c ∧ FBQU b d u pr (fun P cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        1 ≤ (cts ν K).J ∧ ((cts ν K).J : ℝ) / (cts ν K).Y ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `claimPQ_block_deletion_Kbound`, uniform form (open): `E0` before `P`. -/
def BKboundPQU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pr => ∀ ℓ : ℝ, 0 < ℓ → ∃ E0 : ℕ, FBQU b d u pr (fun P cts => ∃ ν0 : ℕ,
    ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ((IntQ.C2.endpts (cts ν K)) ℓ).card ≤ E0))

/-- `claimPQ_block_deletion_core`, uniform form. -/
def BCorePQU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∃ Kmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    FBQU b d u pr (fun P cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N,
        claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            ‖avg (cts ν K).Y (fun y : ℤ => Spec.e (Rp.eval (y : ℝ)) *
                claimPQ_block_deletion_F0 (cts ν K) sp γ y)‖ ^ (2 ^ K')
              ≤ C * ((cts ν K).L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((cts ν K).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

set_option maxHeartbeats 4000000 in
/-- **PROVED** (from the five uniform inputs): `BCorePQU`, the proof of
`claimPQ_block_deletion_core` with `ℓ0`, `Kmax` and the saving before `P`. -/
theorem bCorePQU_of (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D : ℕ) (u : ℝ)
    (hA : BDeletePQU b d γ D u) (hU : BUniformPQU b d γ D u) (hDn : BDensityPQU b d D u)
    (hJY : BJYPQU b d u) (hKb : BKboundPQU b d u) : BCorePQU b hb d γ D u := by
  refine pregimeQU_mono (pregimeQU_and hA (pregimeQU_and hU (pregimeQU_and hDn
    (pregimeQU_and hJY hKb)))) ?_
  rintro pr ⟨⟨ℓa, hℓa, HA0⟩, ⟨ℓu, hℓu, HU0⟩, ⟨ℓd, hℓd, HD0⟩, ⟨cJ, hcJ, HJ0⟩, HK0⟩
  refine ⟨min (min ℓa ℓu) ℓd, lt_min (lt_min hℓa hℓu) hℓd, fun ℓ hℓ hℓ' Nmax => ?_⟩
  have hℓa' : ℓ < ℓa := lt_of_lt_of_le hℓ' (le_trans (min_le_left _ _) (min_le_left _ _))
  have hℓu' : ℓ < ℓu := lt_of_lt_of_le hℓ' (le_trans (min_le_left _ _) (min_le_right _ _))
  have hℓd' : ℓ < ℓd := lt_of_lt_of_le hℓ' (min_le_right _ _)
  obtain ⟨E0, HK1⟩ := HK0 ℓ hℓ
  refine ⟨2 ^ Nmax * E0 + D + 2, fun ρ hρ hρ' => ?_⟩
  obtain ⟨ca, hca, HA1⟩ := HA0 ℓ hℓ hℓa' Nmax ρ hρ hρ'
  obtain ⟨cu, hcu, HU1⟩ := HU0 ℓ hℓ hℓu' Nmax ρ hρ hρ'
  have HD1 := HD0 ℓ hℓ hℓd' Nmax ρ hρ hρ'
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  set c := min cJ (min ca cu) with hc
  have hc0 : 0 < c := lt_min hcJ (lt_min hca hcu)
  refine ⟨c, hc0, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Ca, hCa, νa, HA'⟩ := HA1 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cu, hCu, νu, HU'⟩ := HU1 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cd, hCd, νd, HD'⟩ := HD1 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CJ, hCJ, νJ, HJ⟩ := HJ0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νK, HK'⟩ := HK1 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ)), by positivity,
    max (max νJ νK) (max νa (max νu νd)), ?_⟩
  intro ν hν K hK Rp hRp N hN sp hp
  beta_reduce
  have hνJ : νJ ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνa : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνu : νu ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνd : νd ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set ct : Ctx := ⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ with hct
  obtain ⟨hJ1, hJY'⟩ := HJ ν hνJ K hK
  have hE0 := HK' ν hνK K hK
  set K' := IntQ.block_deletion_K ct (N := N) ℓ D with hK'
  have hK1 : D + 2 ≤ K' := IntQ.block_deletion_K_ge ct N ℓ D
  have hKle : K' ≤ Kmax := by
    have h1 := IntQ.block_deletion_K_le ct N ℓ D
    have h2 : 2 ^ N * ((IntQ.C2.endpts ct) ℓ).card ≤ 2 ^ Nmax * E0 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    omega
  refine ⟨K', by omega, hKle, ?_⟩
  set T := claimPQ_block_deletion_T ct sp ℓ ρ D with hT
  set π := claimPQ_block_deletion_π ct sp ℓ ρ D with hπ
  have hπ0 : ∀ i τ, 0 ≤ π i τ := claimPQ_block_deletion_π_nonneg ct sp ℓ ρ D
  have hπ1 : ∀ i, ∑ τ ∈ T i, π i τ = 1 := claimPQ_block_deletion_π_sum ct sp ℓ ρ D hJ1
  have hTb : ∀ i, ∀ τ ∈ T i, |τ| ≤ ct.J := fun i =>
    claimPQ_block_deletion_Tstep_bound ct sp ℓ ρ _
  have hJleY : ct.J ≤ ct.Y := Nat.sqrt_le_self _
  have hY1 : 1 ≤ ct.Y := le_trans hJ1 hJleY
  set F0 := claimPQ_block_deletion_F0 ct sp γ with hF0
  set F : ℤ → ℂ := fun y : ℤ => Spec.e (Rp.eval (y : ℝ)) * F0 y with hF
  set g := claimPQ_block_deletion_g ct sp γ ℓ with hg
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  -- (vdC)
  have hvdc := claim_block_deletion_vdc ct.Y hY1 ct.J K' T π hπ0 hπ1 hTb F
    (claimPQ_block_deletion_Fn ct sp γ Rp)
  -- (b) polynomial phase
  have hdeg : Rp.degree < K' := by
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    exact_mod_cast (show Rp.natDegree < K' by omega)
  have hFe : F = fun y : ℤ => Spec.e (Rp.eval (y : ℝ)) * F0 y := rfl
  have hpoly : ∀ h, claim_block_deletion_cube K' h F = claim_block_deletion_cube K' h F0 := by
    intro h; rw [hFe]; exact claim_block_deletion_poly K' h _ hdeg F0
  have h1 : claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h F)‖)
      = claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h F0)‖) := by
    simp only [hpoly]
  -- (a)
  have h2 : claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h F0)‖)
      ≤ claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h g)‖)
        + Ca * X ^ (-ca) := by
    rw [← claim_block_deletion_E_const T π hπ1]
    exact claim_block_deletion_E_mono T π hπ0 _ _ fun τ hτ τ' hτ' =>
      HA' ν hνa K hK N hN sp hp τ hτ τ' hτ'
  -- (c)
  have h3 : claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h g)‖)
      ≤ claim_block_deletion_E T π (fun h => ‖claim_block_deletion_Phi b γ (ct.lexp ℓ) K'
          (claimPQ_block_deletion_alpha ct sp h)‖) + Cu * X ^ (-cu) := by
    rw [← claim_block_deletion_E_const T π hπ1]
    exact claim_block_deletion_E_mono T π hπ0 _ _ fun τ hτ τ' hτ' =>
      HU' ν hνu K hK N hN sp hp τ hτ τ' hτ'
  -- (d)
  have : NeZero (b ^ ct.lexp ℓ) := ⟨pow_ne_zero _ (by omega)⟩
  have h4 := claim_block_deletion_d b hb γ (ct.lexp ℓ) K' T π hπ0
    (claimPQ_block_deletion_alpha ct sp) (Cd * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ))
    (HD' ν hνd K hK N hN sp hp)
  -- errors
  have hr0 : (0 : ℝ) ≤ (ct.J : ℝ) / ct.Y := by positivity
  have hr1 : (ct.J : ℝ) / ct.Y ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hY1)]; exact_mod_cast hJleY
  have herr : 2 ^ K' * (6 * (ct.J : ℝ) / ct.Y + 4 * ((ct.J : ℝ) / ct.Y) ^ 2)
      ≤ 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) := by
    have e1 : 6 * (ct.J : ℝ) / ct.Y + 4 * ((ct.J : ℝ) / ct.Y) ^ 2 ≤ 10 * ((ct.J : ℝ) / ct.Y) := by
      rw [mul_div_assoc]; nlinarith
    have e2 : (2 : ℝ) ^ K' ≤ 2 ^ Kmax := pow_le_pow_right₀ (by norm_num) hKle
    calc _ ≤ (2 : ℝ) ^ Kmax * (10 * ((ct.J : ℝ) / ct.Y)) :=
          mul_le_mul e2 e1 (by positivity) (by positivity)
      _ ≤ 2 ^ Kmax * (10 * (CJ * X ^ (-cJ))) := by gcongr
      _ = _ := by ring
  have hXc : ∀ c' : ℝ, c ≤ c' → X ^ (-c') ≤ X ^ (-c) := fun c' h =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXa := hXc ca (le_trans (min_le_right _ _) (min_le_left _ _))
  have hXu := hXc cu (le_trans (min_le_right _ _) (min_le_right _ _))
  have hXJ := hXc cJ (min_le_left _ _)
  have hSig : 0 ≤ (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
      cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun κ _ =>
      claim_block_deletion_cubeCarry_nonneg b hb γ _ _ _)
  have hXp : 0 ≤ X ^ (-c) := by positivity
  have hCa0 : 0 ≤ Ca * X ^ (-ca) := by positivity
  have hCu0 : 0 ≤ Cu * X ^ (-cu) := by positivity
  have k1 : Ca * X ^ (-ca) ≤ Ca * X ^ (-c) := mul_le_mul_of_nonneg_left hXa hCa
  have k2 : Cu * X ^ (-cu) ≤ Cu * X ^ (-c) := mul_le_mul_of_nonneg_left hXu hCu
  have k3 : 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) ≤ 2 ^ Kmax * (10 * CJ) * X ^ (-c) :=
    mul_le_mul_of_nonneg_left hXJ (by positivity)
  have k4 : Cd * ((ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
      cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))) ≤
      (Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ))) * ((ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
        ∑ κ : (Fin K' → Bool) → Fin (K' + 1), cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))) :=
    mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ Ca + Cu + 2 ^ Kmax * (10 * CJ) by positivity]) hSig
  have k5 : (Ca + Cu + 2 ^ Kmax * (10 * CJ)) * X ^ (-c) ≤
      (Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ))) * X ^ (-c) :=
    mul_le_mul_of_nonneg_right (by linarith) hXp
  rw [h1] at hvdc
  calc ‖avg ct.Y F‖ ^ (2 ^ K')
      ≤ Cd * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
          cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))
        + Ca * X ^ (-ca) + Cu * X ^ (-cu) + 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) := by linarith
    _ ≤ _ := by nlinarith

/-- **PROVED** (from `BCorePQU`): `BlockDelPQU`, the proof of `claimPQ_block_deletion_holds`. -/
theorem blockDelPQU_of_core (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D : ℕ) (u : ℝ)
    (hcore : BCorePQU b hb d γ D u) : BlockDelPQU b hb d γ D u := by
  refine pregimeQU_mono hcore ?_
  rintro pp ⟨ℓ0, hℓ0, H⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨Kmax, H2⟩ := H ℓ hℓ hℓ' (Nmax + 1)
  refine ⟨Kmax, fun ρ hρ hρ' => ?_⟩
  obtain ⟨c, hc, H2'⟩ := H2 ρ hρ hρ'
  refine ⟨c, hc, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, H3⟩ := H2' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C, hC, ν0, fun ν hν K hK Rf hRf N hN s hs k1 hk1 k2 hk2 x hx M hM uu huu t ht t' ht'
    hp => ?_⟩
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hdeg : (claim_block_deletion_Spoly pc.base (claimPQ_block_deletion_sb pc s) x M uu t t' (Rf k1 k2)).natDegree ≤ D :=
    (claim_block_deletion_Spoly_deg pc.base (claimPQ_block_deletion_sb pc s) x M uu t t' (Rf k1 k2)).trans (hRf k1 k2)
  obtain ⟨K', h1, h2, h3⟩ := H3 ν hν K hK _ hdeg (N + 1) (by omega)
    (claimPQ_block_deletion_psmp pc s x M k1 k2 uu t t')
    (claimPQ_block_deletion_T9_pair pc s ℓ x M k1 k2 uu t t' hp)
  refine ⟨K', h1, h2, ?_⟩
  have e := claimPQ_block_deletion_tmean pc hb s γ (Rf k1 k2) x M k1 k2 uu t t'
  show (pc.tmean s γ (Rf k1 k2) x M k1 k2 uu t t') ^ (2 ^ K') ≤ _
  rw [e]
  exact h3

/-- **G2 pairs**: the uniform pair estimate from `Eq9PQU` and the five block-deletion inputs. -/
theorem pairEst_quad_uniform_of_eq9_blockParts (b : ℕ) (hb : 2 ≤ b)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) (D : ℕ)
    (h9U : Eq9PQU b 2 u) (hA : BDeletePQU b 2 γ D u) (hU : BUniformPQU b 2 γ D u)
    (hDn : BDensityPQU b 2 D u) (hJY : BJYPQU b 2 u) (hKb : BKboundPQU b 2 u) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      PairEstC b P γ u D c :=
  pairEst_quad_uniform_of_eq9_blockDel b hb γ hγ u hu D h9U
    (blockDelPQU_of_core b hb 2 γ D u (bCorePQU_of b hb 2 γ D u hA hU hDn hJY hKb))

end

end H4.IntPQU

#print axioms H4.IntPQU.bCorePQU_of
#print axioms H4.IntPQU.blockDelPQU_of_core
#print axioms H4.IntPQU.pairEst_quad_uniform_of_eq9_blockParts
