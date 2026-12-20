import DigitSums.H4P.HL.UR.CubeBox.IntMCBlock

/-!
# mcL (G3-CORNERS §8): `BlockDelMC` from three family nodes

The proof of `claim_block_deletion_core` (INT §8: van der Corput over the `K'` steps, the twist
removed by `claim_block_deletion_poly`, then (a) delete, (c) uniform base, (d) density) for the
corner family, with `ℓ0`, `Kmax = 2^Nmax 2^q E0 + D + 2`, the saving and the offset exponent
before `P` (port of `H4.IntU.bCoreU_of`, `blockDelU_of_core`).

Open family nodes (closed `Prop`s, every corner `(path, label)`):
* `BDeleteMC` — (a): the cube of the digit part `F0F` is within a power of the cube of the
  retained block `gF` (corners `(0, ι ≠ lab0)` are "other corners", G3-CORNERS §8);
* `BUniformMC` — (c): the retained block's cube against the uniform base `Phi`;
* `BDensityMC` — (d): the density of the projected directions `nvec(alphaF)` under the
  family draw law.

PROVED: `bCoreMC_of : BDeleteMC → BUniformMC → BDensityMC → BCoreMC`,
`blockDelMC_of_core : BCoreMC → BlockDelMC` (via `MC.tmeanP_eq`), `blockDelMC_of_parts`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

/-- (a) for the family: OPEN (G3-CORNERS §8). -/
def BDeleteMC (b d : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ϱ : ℝ, 0 < ϱ → ϱ < 1 / 10 → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ,
    ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox ms.s, ∀ t' ∈ (cts ν).tbox ms.s, MC.pass9P (cts ν) m ρ ms ℓ x M u t t' →
    ∀ τ ∈ Fintype.piFinset (MC.TF (cts ν) m ρ ms x M u t t' ℓ ϱ D),
    ∀ τ' ∈ Fintype.piFinset (MC.TF (cts ν) m ρ ms x M u t t' ℓ ϱ D),
      ‖H4.avg (cts ν).Y (claim_block_deletion_cube _ (τ - τ')
          (MC.F0F (cts ν) m ρ ms x M u t t' ε γ))‖
        ≤ ‖H4.avg (cts ν).Y (claim_block_deletion_cube _ (τ - τ')
            (MC.gF (cts ν) m ρ ms x M u t t' ε γ ℓ))‖ + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- (c) for the family: the retained block against the uniform base. -/
def BUniformMC (b d : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ϱ : ℝ, 0 < ϱ → ϱ < 1 / 10 → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ,
    ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox ms.s, ∀ t' ∈ (cts ν).tbox ms.s, MC.pass9P (cts ν) m ρ ms ℓ x M u t t' →
    ∀ τ ∈ Fintype.piFinset (MC.TF (cts ν) m ρ ms x M u t t' ℓ ϱ D),
    ∀ τ' ∈ Fintype.piFinset (MC.TF (cts ν) m ρ ms x M u t t' ℓ ϱ D),
      ‖H4.avg (cts ν).Y (claim_block_deletion_cube _ (τ - τ')
          (MC.gF (cts ν) m ρ ms x M u t t' ε γ ℓ))‖
        ≤ ‖claim_block_deletion_Phi b γ ((cts ν).lexp ℓ) _
            (MC.alphaF (cts ν) m ρ ms x M u t t' (τ - τ'))‖ + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- (d) for the family: density of the projected directions (no saving). -/
def BDensityMC (b d : ℕ) (D q : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ϱ : ℝ, 0 < ϱ → ϱ < 1 / 10 → ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
    ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox ms.s, ∀ t' ∈ (cts ν).tbox ms.s, MC.pass9P (cts ν) m ρ ms ℓ x M u t t' →
    ∀ n : Fin (MC.KF (cts ν) (N := N) (q := q) ℓ D) → ZMod (b ^ (cts ν).lexp ℓ),
      claim_block_deletion_E (MC.TF (cts ν) m ρ ms x M u t t' ℓ ϱ D)
          (MC.πF (cts ν) m ρ ms x M u t t' ℓ ϱ D)
          (fun h => if claim_block_deletion_nvec b ((cts ν).lexp ℓ) _
              (MC.alphaF (cts ν) m ρ ms x M u t t' h) = n then 1 else 0)
        ≤ C * ((cts ν).L ℓ : ℝ) ^ ((MC.KF (cts ν) (N := N) (q := q) ℓ D : ℝ) * ϱ) *
            ((b ^ (cts ν).lexp ℓ : ℕ) : ℝ)⁻¹ ^ (MC.KF (cts ν) (N := N) (q := q) ℓ D)))

/-- the family form of `claim_block_deletion_core`. -/
def BCoreMC (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∃ Kmax : ℕ, ∀ ϱ : ℝ, 0 < ϱ → ϱ < 1 / 10 → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s →
        ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
        ∀ t ∈ (cts ν).tbox ms.s, ∀ t' ∈ (cts ν).tbox ms.s,
          MC.pass9P (cts ν) m ρ ms ℓ x M u t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            ‖H4.avg (cts ν).Y (MC.FF (cts ν) m ρ ms x M u t t' ε γ Rp)‖ ^ (2 ^ K')
              ≤ C * ((cts ν).L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((cts ν).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on `BDeleteMC`, `BUniformMC`, `BDensityMC`): the proof of
`claim_block_deletion_core` for the family (port of `bCoreU_of`). -/
theorem bCoreMC_of (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D q : ℕ)
    (hDel : BDeleteMC b d γ D q) (hUni : BUniformMC b d γ D q) (hDen : BDensityMC b d D q) :
    BCoreMC b hb d γ D q := by
  refine regimeU_mono (regimeU_and hDel (regimeU_and hUni (regimeU_and hDen
    (regimeU_and (bJYU_holds b hb d hd) (bKboundU_holds b hb d hd))))) ?_
  rintro pr ⟨⟨ℓa, hℓa, HA⟩, ⟨ℓu, hℓu, HU⟩, ⟨ℓd, hℓd, HD⟩, ⟨cJ, hcJ, HJ0⟩, HK⟩
  refine ⟨min (min ℓa ℓu) ℓd, lt_min (lt_min hℓa hℓu) hℓd, fun ℓ hℓ hℓ' Nmax => ?_⟩
  have hℓa' : ℓ < ℓa := lt_of_lt_of_le hℓ' (le_trans (min_le_left _ _) (min_le_left _ _))
  have hℓu' : ℓ < ℓu := lt_of_lt_of_le hℓ' (le_trans (min_le_left _ _) (min_le_right _ _))
  have hℓd' : ℓ < ℓd := lt_of_lt_of_le hℓ' (min_le_right _ _)
  obtain ⟨E0, HK0⟩ := HK ℓ hℓ
  refine ⟨2 ^ Nmax * 2 ^ q * E0 + D + 2, fun ϱ hϱ hϱ' => ?_⟩
  obtain ⟨ca, hca, ηa, hηa, HA0⟩ := HA ℓ hℓ hℓa' Nmax ϱ hϱ hϱ'
  obtain ⟨cu, hcu, ηu, hηu, HU0⟩ := HU ℓ hℓ hℓu' Nmax ϱ hϱ hϱ'
  obtain ⟨ηd, hηd, HD0⟩ := HD ℓ hℓ hℓd' Nmax ϱ hϱ hϱ'
  set Kmax := 2 ^ Nmax * 2 ^ q * E0 + D + 2 with hKmax
  set c := min cJ (min ca cu) with hc
  have hc0 : 0 < c := lt_min hcJ (lt_min hca hcu)
  set η := min ηa (min ηu ηd) with hηdef
  have hη : 0 < η := lt_min hηa (lt_min hηu hηd)
  refine ⟨c, hc0, η, hη, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CJ, hCJ, νJ, HJ⟩ := HJ0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νK, HK'⟩ := HK0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Ca, hCa, νa, HA'⟩ := HA0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cu, hCu, νu, HU'⟩ := HU0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cd, hCd, νd, HD'⟩ := HD0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ)), by positivity,
    max (max νJ νK) (max νa (max νu νd)), ?_⟩
  intro ν hν
  have hνJ : νJ ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνa : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνu : νu ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνd : νd ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  intro Rp hRp m ρ hF ε N hN ms hs x hx M hM u hu t ht t' ht' hp
  have hb1' : 1 ≤ b := by omega
  have hFa : FamOK b ν ηa m ρ := famOK_mono hb1' (min_le_left _ _) hF
  have hFu : FamOK b ν ηu m ρ :=
    famOK_mono hb1' ((min_le_right _ _).trans (min_le_left _ _)) hF
  have hFd : FamOK b ν ηd m ρ :=
    famOK_mono hb1' ((min_le_right _ _).trans (min_le_right _ _)) hF
  obtain ⟨hJ1, hJY'⟩ := HJ ν hνJ
  have hE0 := HK' ν hνK
  set K' := MC.KF ct (N := N) (q := q) ℓ D with hK'
  have hK1 : D + 2 ≤ K' := MC.KF_ge ct ℓ D
  have hKle : K' ≤ Kmax := by
    have h1 := MC.KF_le ct (N := N) (q := q) ℓ D
    have h2 : 2 ^ N * 2 ^ q * (ct.endpts ℓ).card ≤ 2 ^ Nmax * 2 ^ q * E0 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) le_rfl) hE0
    omega
  refine ⟨K', by omega, hKle, ?_⟩
  set T := MC.TF ct m ρ ms x M u t t' ℓ ϱ D with hT
  set π := MC.πF ct m ρ ms x M u t t' ℓ ϱ D with hπ
  have hπ0 : ∀ i τ, 0 ≤ π i τ := MC.πF_nonneg ct m ρ ms x M u t t' ℓ ϱ D
  have hπ1 : ∀ i, ∑ τ ∈ T i, π i τ = 1 := MC.πF_sum ct m ρ ms x M u t t' ℓ ϱ D hJ1
  have hTb : ∀ i, ∀ τ ∈ T i, |τ| ≤ ct.J := fun i =>
    MC.TstepF_bound ct m ρ ms x M u t t' ℓ ϱ _
  have hJleY : ct.J ≤ ct.Y := Nat.sqrt_le_self _
  have hY1 : 1 ≤ ct.Y := le_trans hJ1 hJleY
  set F := MC.FF ct m ρ ms x M u t t' ε γ Rp with hF'
  set F0 := MC.F0F ct m ρ ms x M u t t' ε γ with hF0
  set g := MC.gF ct m ρ ms x M u t t' ε γ ℓ with hg
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  -- (vdC)
  have hvdc := claim_block_deletion_vdc ct.Y hY1 ct.J K' T π hπ0 hπ1 hTb F
    (MC.FF_norm ct m ρ ms x M u t t' ε γ Rp)
  -- (b) polynomial phase
  have hdeg : (claim_block_deletion_Spoly ct ms.s x M u t t' Rp).degree < K' := by
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    have := (claim_block_deletion_Spoly_deg ct ms.s x M u t t' Rp).trans hRp
    exact_mod_cast (show (claim_block_deletion_Spoly ct ms.s x M u t t' Rp).natDegree < K' by
      omega)
  have hFe : F = fun y : ℤ =>
      H4.Spec.e ((claim_block_deletion_Spoly ct ms.s x M u t t' Rp).eval (y : ℝ)) * F0 y :=
    funext fun y => MC.FF_eq ct m ρ ms x M u t t' ε γ Rp y
  have hpoly : ∀ h, claim_block_deletion_cube K' h F = claim_block_deletion_cube K' h F0 := by
    intro h; rw [hFe]; exact claim_block_deletion_poly K' h _ hdeg F0
  have h1 : claim_block_deletion_E T π (fun h => ‖H4.avg ct.Y (claim_block_deletion_cube K' h F)‖)
      = claim_block_deletion_E T π
          (fun h => ‖H4.avg ct.Y (claim_block_deletion_cube K' h F0)‖) := by
    simp only [hpoly]
  -- (a)
  have h2 : claim_block_deletion_E T π
        (fun h => ‖H4.avg ct.Y (claim_block_deletion_cube K' h F0)‖)
      ≤ claim_block_deletion_E T π (fun h => ‖H4.avg ct.Y (claim_block_deletion_cube K' h g)‖)
        + Ca * X ^ (-ca) := by
    rw [← claim_block_deletion_E_const T π hπ1]
    exact claim_block_deletion_E_mono T π hπ0 _ _ fun τ hτ τ' hτ' =>
      HA' ν hνa m ρ hFa ε N hN ms hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  -- (c)
  have h3 : claim_block_deletion_E T π
        (fun h => ‖H4.avg ct.Y (claim_block_deletion_cube K' h g)‖)
      ≤ claim_block_deletion_E T π (fun h => ‖claim_block_deletion_Phi b γ (ct.lexp ℓ) K'
          (MC.alphaF ct m ρ ms x M u t t' h)‖) + Cu * X ^ (-cu) := by
    rw [← claim_block_deletion_E_const T π hπ1]
    exact claim_block_deletion_E_mono T π hπ0 _ _ fun τ hτ τ' hτ' =>
      HU' ν hνu m ρ hFu ε N hN ms hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  -- (d)
  have : NeZero (b ^ ct.lexp ℓ) := ⟨pow_ne_zero _ (by omega)⟩
  have h4 := claim_block_deletion_d b hb γ (ct.lexp ℓ) K' T π hπ0
    (MC.alphaF ct m ρ ms x M u t t') (Cd * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ))
    (HD' ν hνd m ρ hFd N hN ms hs x hx M hM u hu t ht t' ht' hp)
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
  have hSig : 0 ≤ (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) * ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
      cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun κ _ =>
      claim_block_deletion_cubeCarry_nonneg b hb γ _ _ _)
  have hXp : 0 ≤ X ^ (-c) := by positivity
  have k1 : Ca * X ^ (-ca) ≤ Ca * X ^ (-c) := mul_le_mul_of_nonneg_left hXa hCa
  have k2 : Cu * X ^ (-cu) ≤ Cu * X ^ (-c) := mul_le_mul_of_nonneg_left hXu hCu
  have k3 : 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) ≤ 2 ^ Kmax * (10 * CJ) * X ^ (-c) :=
    mul_le_mul_of_nonneg_left hXJ (by positivity)
  have k4 : Cd * ((ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) * ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
      cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))) ≤
      (Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ))) * ((ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) *
        ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
          cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))) :=
    mul_le_mul_of_nonneg_right
      (by linarith [show 0 ≤ Ca + Cu + 2 ^ Kmax * (10 * CJ) by positivity]) hSig
  have k5 : (Ca + Cu + 2 ^ Kmax * (10 * CJ)) * X ^ (-c) ≤
      (Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ))) * X ^ (-c) :=
    mul_le_mul_of_nonneg_right (by linarith) hXp
  rw [h1] at hvdc
  calc ‖H4.avg ct.Y F‖ ^ (2 ^ K')
      ≤ Cd * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) * ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
          cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))
        + Ca * X ^ (-ca) + Cu * X ^ (-cu) + 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) := by linarith
    _ ≤ _ := by nlinarith

/-- **PROVED** (from `BCoreMC`): `BlockDelMC` (`tmeanP = ‖avg_Y FF‖`, `MC.tmeanP_eq`). -/
theorem blockDelMC_of_core (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D q : ℕ)
    (hC : BCoreMC b hb d γ D q) : BlockDelMC b hb d γ D q := by
  refine regimeU_mono hC ?_
  intro pr h
  obtain ⟨ℓ0, hℓ0, H⟩ := h
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨Kmax, H2⟩ := H ℓ hℓ hℓ' Nmax
  refine ⟨Kmax, fun ϱ hϱ hϱ' => ?_⟩
  obtain ⟨c, hc, η, hη, H3⟩ := H2 ϱ hϱ hϱ'
  refine ⟨c, hc, η, hη, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, H4⟩ := H3 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C, hC, ν0, fun ν hν Rp hRp m ρ hF ε N hN ms hs x hx M hM u hu t ht t' ht' hp => ?_⟩
  rw [MC.tmeanP_eq _ m ρ ms x M u t t' hb]
  exact H4 ν hν Rp hRp m ρ hF ε N hN ms hs x hx M hM u hu t ht t' ht' hp

/-- **PROVED**: the three family nodes of §8 give `BlockDelMC`. -/
theorem blockDelMC_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D q : ℕ)
    (hDel : BDeleteMC b d γ D q) (hUni : BUniformMC b d γ D q) (hDen : BDensityMC b d D q) :
    BlockDelMC b hb d γ D q :=
  blockDelMC_of_core b hb d γ D q (bCoreMC_of b hb d hd γ D q hDel hUni hDen)

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.bCoreMC_of
#print axioms H4P.HL.UR.DC.IntMC.blockDelMC_of_core
#print axioms H4P.HL.UR.DC.IntMC.blockDelMC_of_parts
