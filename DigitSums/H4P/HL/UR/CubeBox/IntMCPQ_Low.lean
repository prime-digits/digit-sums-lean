import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ_Model
import DigitSums.H4P.HL.UR.CubeBox.IntMCPLow

/-!
# App. G, pairs in degree `d = 2`: splitting `LowMCPQ` (port of `IntMCP.lowMCPP_of_parts`)

* tests (9) for the `d = 2` pair family, `PMCQ.pass9PPQ`: `B = ⌊.03ν⌋` (`Q2.B`), the `d = 2`
  endpoints and `V₀` (`C2.v0`, `C2.endpts`). **Change from `d ≥ 3`**: at path `0` the mixed test is
  excluded on the identity line `l/U + n/V = 0` for every corner `ι` of the first dilate (not only
  `lab0`): at `d = 2` the slope difference `a_{0,(1,ι)} − a_{0,(1,0)} = 2a₂k₁²(ρ_ι − ρ₀)` is
  sample-independent, so the test is a constant there (as in `IntMCQ.pass9Q`, G3-CORNERS §15.3);
  for the second dilate the difference depends on the sample (`d1220-scripts/mcpq_checks.py`,
  check 3), so those tests are kept;
* closed nodes (OPEN): `Eq9MCPQ`, `BlockDelMCPQ`, `LawMassMCPQ`;
* **PROVED** `lowMCPQ_of_parts : Eq9MCPQ → BlockDelMCPQ → LawMassMCPQ → LowMCPQ` (the
  `lowMCPP_of_parts` proof; `L` growth from `H4.IntPQU.lGrowthPQU_holds`, terminal cube
  `terminal_uniform`) and `mcPairQ_of_open` (five open family nodes → `MCPair`, `d = 2`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

namespace PMCQ

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

/-- tests (9) over the corners `(path ω, label (i, ι))` for `d = 2`. -/
def pass9PPQ {N : ℕ} (s : PMSched pc.H N q) (ℓ : ℝ) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ)
    (t t' : Fin N → ℕ) : Prop :=
  let a : (Fin N → Bool) → Bool → (Fin q → Bool) → ℝ := fun ω i ι =>
    (((derivative (PMC.labC pc ρ (kOf k1 k2 i) ι).P).eval
      (pc.base.zc s.toSched x M u t t' ω) : ℤ) : ℝ)
  let a00 : ℝ := a (fun _ => false) false (lab0 q)
  let U : ℝ := (pc.b : ℝ) ^ Q2.B pc
  let V0 : ℝ := (pc.b : ℝ) ^ H4.IntQ.C2.v0 pc.base ℓ
  let Lc : ℤ := (pc.L ℓ : ℤ) ^ 100
  let Yq : ℝ := (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ))
  ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ Lc → 1 ≤ |n| → |n| ≤ Lc →
    ∀ v ∈ H4.IntQ.C2.endpts pc.base ℓ, ∀ ω : Fin N → Bool, ∀ i : Bool, ∀ ι : Fin q → Bool,
      Yq ≤ H4.dist1 (n * a ω i ι / (pc.b : ℝ) ^ v) ∧
      Yq ≤ H4.dist1 (l * V0 * a00 / U) ∧
      (((ω = fun _ => false) ∧ i = false) ∧ (l : ℝ) / U + n / (pc.b : ℝ) ^ v = 0 ∨
        Yq ≤ H4.dist1 (l * a00 / U + n * a ω i ι / (pc.b : ℝ) ^ v))

def failMassPPQ {N : ℕ} (s : PMSched pc.H N q) (ℓ : ℝ) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
      if pass9PPQ pc ρ s ℓ x M k1 k2 u t t' then 0 else lawWPPQ pc ρ s x M k1 k2 u t t'

theorem ZPPQ_nonneg (w : ℝ) : 0 ≤ ZPPQ pc w := by
  unfold ZPPQ
  refine tsum_nonneg fun n => ?_
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun τ _ => H4.ptentCoeff_nonneg _ _)
      (Finset.prod_nonneg fun τ _ => H4.ptentCoeff_nonneg _ _)
  · exact le_rfl

theorem jwPPQ_nonneg (x : ℤ) (M k1 k2 : ℕ) : 0 ≤ jwPPQ pc ρ x M k1 k2 := by
  unfold jwPPQ
  refine div_nonneg (div_nonneg ?_ (ZPPQ_nonneg pc 1)) (by positivity)
  unfold WextPPQ
  split_ifs
  · unfold WPPQ
    refine Finset.prod_nonneg fun τ _ => ?_
    have : 0 ≤ 1 * MC.sigP pc.base τ := by unfold MC.sigP Ctx.Xr; positivity
    unfold H4.ptent
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 this) (le_max_left _ _))
      (mul_nonneg (inv_nonneg.2 this) (le_max_left _ _))
  · exact le_rfl

theorem lawWPPQ_nonneg {N : ℕ} (s : PMSched pc.H N q) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) : 0 ≤ lawWPPQ pc ρ s x M k1 k2 u t t' := by
  unfold lawWPPQ
  refine mul_nonneg (mul_nonneg (jwPPQ_nonneg pc ρ x M k1 k2) ?_) ?_
  · exact Finset.prod_nonneg fun _ _ => by positivity
  · exact Finset.prod_nonneg fun i _ =>
      mul_nonneg (Ctx.dlaw_nonneg _ _ _ _ _ _) (Ctx.dlaw_nonneg _ _ _ _ _ _)

end PMCQ

/-! ## The three low nodes for the `d = 2` pair family (OPEN) -/

/-- failing samples are rare (`Eq9MCPP` on the `Q2` base, `d = 2` tests). OPEN. -/
def Eq9MCPQ (b q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ,
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPPU b 2 u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ →
        ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q, PMC.SchedOKPP (pcs ν K) s →
          PMCQ.failMassPPQ (pcs ν K) ρ s ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- passing samples: blocks deleted, terminal cube left (`BlockDelMCPP` on `Q2`). OPEN. -/
def BlockDelMCPQ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ, ∃ Kmax : ℕ,
    ∀ ρc : ℝ, 0 < ρc → ρc < 1 / 10 → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPPU b 2 u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
        ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ ε : (Fin q → Bool) → ℕ,
        ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q, PMC.SchedOKPP (pcs ν K) s →
        ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, ∀ x ∈ (pcs ν K).xret,
        ∀ M ∈ Q2.Mset (pcs ν K), ∀ uu ∈ (pcs ν K).base.ubox,
        ∀ t ∈ PMC.tboxPP (pcs ν K) s, ∀ t' ∈ PMC.tboxPP (pcs ν K) s,
          PMCQ.pass9PPQ (pcs ν K) ρ s ℓ x M k1 k2 uu t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            (PMC.tmeanPP (pcs ν K) ρ s γ ε (Rf k1 k2) x M k1 k2 uu t t') ^ (2 ^ K')
              ≤ C * ((pcs ν K).L ℓ : ℝ) ^ ((K' : ℝ) * ρc) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((pcs ν K).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the `d = 2` family sampling law has mass `≤ 2`. OPEN. -/
def LawMassMCPQ (b q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∃ η : ℝ, 0 < η ∧ ForPPU b 2 u pp (fun P pcs => ∀ Nmax : ℕ,
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ →
      ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q, PMC.SchedOKPP (pcs ν K) s →
        PMCQ.lawMassPPQ (pcs ν K) ρ s ≤ 2))

set_option maxHeartbeats 2000000 in
/-- **PROVED**: `LowMCPQ` from the three `d = 2` low nodes (the `lowMCPP_of_parts` proof; `η` the min of
the three). -/
theorem lowMCPQ_of_parts (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D q : ℕ) (u : ℝ) (hu : 0 < u)
    (h9U : Eq9MCPQ b q u) (hbdU : BlockDelMCPQ b hb γ D q u) (hlmU : LawMassMCPQ b q u) :
    LowMCPQ b γ D q u := by
  refine pregimeQU_mono (pregimeQU_and h9U (pregimeQU_and hbdU
    (pregimeQU_and hlmU (lGrowthPQU_holds b hb 2 rfl u hu)))) ?_
  rintro pp ⟨⟨ℓ0, hℓ0, H9⟩, ⟨ℓ1, hℓ1, HB⟩, ⟨ηM, hηM, hlm⟩, hLg⟩ Nmax
  have hℓpos : 0 < min ℓ0 ℓ1 / 2 := half_pos (lt_min hℓ0 hℓ1)
  have hℓ0' : min ℓ0 ℓ1 / 2 < ℓ0 := by have := min_le_left ℓ0 ℓ1; linarith
  have hℓ1' : min ℓ0 ℓ1 / 2 < ℓ1 := by have := min_le_right ℓ0 ℓ1; linarith
  set ℓ := min ℓ0 ℓ1 / 2 with hℓ
  obtain ⟨c9, hc9, η9, hη9, H9a⟩ := H9 ℓ hℓpos hℓ0' Nmax
  obtain ⟨Kmax, HB'⟩ := HB ℓ hℓpos hℓ1' Nmax
  obtain ⟨c5, hc5, C5, hC5, HT⟩ := terminal_uniform b hb γ hγ Kmax
  have hρpos : 0 < min (1 / 20) (c5 / (2 * (Kmax + 1))) := lt_min (by norm_num) (by positivity)
  have hρ1 : min (1 / 20) (c5 / (2 * (Kmax + 1))) < 1 / 10 :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set ρ := min (1 / 20 : ℝ) (c5 / (2 * (Kmax + 1))) with hρ
  obtain ⟨cB, hcB, ηB, hηB, HBa⟩ := HB' ρ hρpos hρ1
  obtain ⟨θ, hθ, HLa⟩ := hLg ℓ hℓpos
  set Nκ : ℝ := (((Kmax + 1) ^ (2 ^ Kmax) : ℕ) : ℝ) with hNκ
  have hc6 : 0 < min (θ * c5 / 2) cB := lt_min (by positivity) hcB
  set c6 := min (θ * c5 / 2) cB with hc6def
  set q : ℝ := (((2 ^ Kmax : ℕ) : ℝ))⁻¹ with hq
  have hq0 : 0 < q := by positivity
  refine ⟨min c9 (c6 * q), lt_min hc9 (mul_pos hc6 hq0), min η9 (min ηB ηM),
    lt_min hη9 (lt_min hηB hηM), ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C9, hC9, ν9, H9'⟩ := H9a P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CB, hCB, νB, HB''⟩ := HBa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HLa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νM, HM⟩ := hlm P hPd hlead CP hCP ν1 bands hbands Nmax
  set E : ℝ := CB * Nκ * C5 + CB with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨C9 + 2 * E ^ q, add_nonneg hC9 (by positivity), max ν9 (max νB (max νL νM)), ?_⟩
  intro ν hν K hK Rf hRf ρo hρo ε N hN s hs
  have hρ9 : FamOKP b ν η9 ρo := famOKP_mono (by omega) (min_le_left _ _) hρo
  have hρB : FamOKP b ν ηB ρo :=
    famOKP_mono (by omega) ((min_le_right _ _).trans (min_le_left _ _)) hρo
  have hρM : FamOKP b ν ηM ρo :=
    famOKP_mono (by omega) ((min_le_right _ _).trans (min_le_right _ _)) hρo

  have hν9 : ν9 ≤ ν := le_trans (le_max_left _ _) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνL : νL ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνM : νM ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  set ε' : ℝ := (E * X ^ (-c6)) ^ q with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have hLr : X ^ θ ≤ (pc.L ℓ : ℝ) := HL ν hνL K hK
  have hXθ : 0 < X ^ θ := by positivity
  have hLr1 : 1 ≤ (pc.L ℓ : ℝ) := le_trans (Real.one_le_rpow hX hθ.le) hLr
  have hLpos : 0 < (pc.L ℓ : ℝ) := by linarith
  have hLb : (pc.L ℓ : ℝ) = (b : ℝ) ^ (pc.lexp ℓ) := by
    unfold PCtx.L PCtx.lexp Ctx.L; push_cast; rfl
  have hpass : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∀ x ∈ pc.xret, ∀ M ∈ Q2.Mset pc,
      ∀ uu ∈ pc.base.ubox, ∀ t ∈ PMC.tboxPP pc s, ∀ t' ∈ PMC.tboxPP pc s, PMCQ.pass9PPQ pc ρo s ℓ x M k1 k2 uu t t' →
        PMC.tmeanPP pc ρo s γ ε (Rf k1 k2) x M k1 k2 uu t t' ≤ ε' := by
    intro k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht' hp
    obtain ⟨K', hK1, hK2, hbd'⟩ :=
      HB'' ν hνB K hK Rf hRf ρo hρB ε N hN s hs k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht' hp
    have hsum : ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
        cubeCarry b hb γ (pc.lexp ℓ) K' (fun ω => (κ ω : ℕ))
          ≤ Nκ * (C5 * (pc.L ℓ : ℝ) ^ (-c5)) := by
      have hterm : ∀ κ : (Fin K' → Bool) → Fin (K' + 1),
          cubeCarry b hb γ (pc.lexp ℓ) K' (fun ω => (κ ω : ℕ)) ≤ C5 * (pc.L ℓ : ℝ) ^ (-c5) := by
        intro κ
        refine (HT K' hK1 hK2 (pc.lexp ℓ) _).trans (le_of_eq ?_)
        rw [hLb, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
        congr 2; ring
      refine (Finset.sum_le_card_nsmul _ _ _ fun κ _ => hterm κ).trans ?_
      rw [nsmul_eq_mul, Finset.card_univ]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hNκ]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      exact_mod_cast Nat.pow_le_pow_of_le (by omega) (Nat.pow_le_pow_right (by norm_num) hK2)
        |>.trans (Nat.pow_le_pow_left (by omega) _)
    have hK'ρ : (K' : ℝ) * ρ ≤ c5 / 2 := by
      have hK : (K' : ℝ) ≤ Kmax := by exact_mod_cast hK2
      have hρle : ρ ≤ c5 / (2 * (Kmax + 1)) := min_le_right _ _
      have hpos : (0 : ℝ) < 2 * (Kmax + 1) := by positivity
      have : ρ * (2 * (Kmax + 1)) ≤ c5 := by
        have := (le_div_iff₀ hpos).1 hρle; linarith
      nlinarith [hρpos.le]
    have hLρ : (pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * (pc.L ℓ : ℝ) ^ (-c5) ≤ X ^ (-c6) := by
      rw [← Real.rpow_add hLpos]
      calc (pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ + -c5) ≤ (pc.L ℓ : ℝ) ^ (-(c5 / 2)) :=
            Real.rpow_le_rpow_of_exponent_le hLr1 (by linarith)
        _ ≤ (X ^ θ) ^ (-(c5 / 2)) := Real.rpow_le_rpow_of_nonpos hXθ hLr (by linarith)
        _ = X ^ (-(θ * c5 / 2)) := by rw [← Real.rpow_mul hX0.le]; congr 1; ring
        _ ≤ X ^ (-c6) := Real.rpow_le_rpow_of_exponent_le hX
            (by have := min_le_left (θ * c5 / 2) cB; linarith)
    have hX6b : X ^ (-cB) ≤ X ^ (-c6) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right (θ * c5 / 2) cB; linarith)
    have h1 := mul_le_mul_of_nonneg_left hsum
      (show 0 ≤ CB * (pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) by positivity)
    have h3 := mul_le_mul_of_nonneg_left hLρ (show 0 ≤ CB * Nκ * C5 by positivity)
    have h4 := mul_le_mul_of_nonneg_left hX6b hCB
    have hEX : E * X ^ (-c6) = CB * Nκ * C5 * X ^ (-c6) + CB * X ^ (-c6) := by rw [hE]; ring
    have h2 : CB * (pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * (Nκ * (C5 * (pc.L ℓ : ℝ) ^ (-c5)))
        = CB * Nκ * C5 * ((pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * (pc.L ℓ : ℝ) ^ (-c5)) := by ring
    have htm : (PMC.tmeanPP pc ρo s γ ε (Rf k1 k2) x M k1 k2 uu t t') ^ (2 ^ K') ≤ E * X ^ (-c6) := by
      rw [hEX]; linarith
    have ht0 : 0 ≤ PMC.tmeanPP pc ρo s γ ε (Rf k1 k2) x M k1 k2 uu t t' := norm_nonneg _
    have ht1 := tmeanPP_le_one pc ρo s γ ε (Rf k1 k2) x M k1 k2 uu t t'
    have htm' : (PMC.tmeanPP pc ρo s γ ε (Rf k1 k2) x M k1 k2 uu t t') ^ (2 ^ Kmax) ≤ E * X ^ (-c6) :=
      (pow_le_of_le_one' ht0 ht1 (Nat.pow_le_pow_right (by norm_num) hK2)).trans htm
    have hroot := Real.pow_rpow_inv_natCast ht0 (by positivity : (2 ^ Kmax : ℕ) ≠ 0)
    rw [← hroot]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast htm') hq0.le
  have hterm : PMCQ.termPPQ pc ρo s γ ε Rf ≤ PMCQ.failMassPPQ pc ρo s ℓ + ε' * PMCQ.lawMassPPQ pc ρo s := by
    have hle : PMCQ.termPPQ pc ρo s γ ε Rf ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret,
        ∑ M ∈ Q2.Mset pc, ∑ uu ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
          ((if PMCQ.pass9PPQ pc ρo s ℓ x M k1 k2 uu t t' then 0 else PMCQ.lawWPPQ pc ρo s x M k1 k2 uu t t')
            + ε' * PMCQ.lawWPPQ pc ρo s x M k1 k2 uu t t') := by
      unfold PMCQ.termPPQ
      gcongr with k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht'
      have hw := PMCQ.lawWPPQ_nonneg pc ρo s x M k1 k2 uu t t'
      have h1 := tmeanPP_le_one pc ρo s γ ε (Rf k1 k2) x M k1 k2 uu t t'
      split_ifs with hp
      · have := hpass k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht' hp
        nlinarith
      · nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    unfold PMCQ.failMassPPQ PMCQ.lawMassPPQ
    exact hle
  have hfail := H9' ν hν9 K hK ρo hρ9 N hN s hs
  have hmass := HM ν hνM K hK ρo hρM N hN s hs
  have hε'eq : ε' = E ^ q * X ^ (-c6 * q) := by
    rw [hε', Real.mul_rpow hE0 (by positivity), ← Real.rpow_mul hX0.le]
  have hc : min c9 (c6 * q) ≤ c9 := min_le_left _ _
  have hc' : min c9 (c6 * q) ≤ c6 * q := min_le_right _ _
  have e9 : X ^ (-c9) ≤ X ^ (-(min c9 (c6 * q))) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have e6 : X ^ (-c6 * q) ≤ X ^ (-(min c9 (c6 * q))) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hEq0 : 0 ≤ E ^ q := by positivity
  have k1 := mul_le_mul_of_nonneg_left e9 hC9
  have k2 := mul_le_mul_of_nonneg_left e6 hEq0
  have k3 := mul_le_mul_of_nonneg_left hmass hε'0
  rw [hε'eq] at k3
  nlinarith

/-- **The `d = 2` pair skeleton, current state**: five open family nodes give `MCPair` for every
quadratic `P`, with the saving and the offset exponent before `P`. -/
theorem mcPairQ_of_open (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hS : SamplingMCPQ b γ 0 q u) (hH : HighMCPQ b γ 0 q u) (h9 : Eq9MCPQ b q u)
    (hbd : BlockDelMCPQ b hb γ 0 q u) (hlm : LawMassMCPQ b q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPairQ_of_claims b hb γ q u hu hS hH (lowMCPQ_of_parts b hb γ hγ 0 q u hu h9 hbd hlm)

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.lowMCPQ_of_parts
#print axioms H4P.HL.UR.DC.IntMCPQ.mcPairQ_of_open
