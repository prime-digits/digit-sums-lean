import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_MarkGuard
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_State2

/-!
# App. G, pairs (`d ≥ 3`): `MarkMCPP` PROVED (the guard stage of §6 for the pair corner family)

* **`markMCPP_of_guard : GuardNodeMCPP → MassMCPP → HRatioMCPP → MarkMCPP`** (PROVED): by
  `PH.guardBackwardPP`, `markPP ≤ 2^N (GdPP (lab k) (lo k) c4 + 8 N Σ_h G_h/R_h)`; the lower edge
  `lo k` lies in `[1.79ν, top − w_{H−1}]` (from `SchedOK`, the bands and `ν ≥ 200`), so
  `GdPP ≤ C X^{-c}` (`GuardNodeMCPP`); `Σ_h G_h/R_h ≤ Hmax C X^{-c}` (`HRatioMCPP`, `Hbound`);
  the law mass `≤ 2` (`MassMCPP`).
* **`markMCPP_holds`** (`d ≥ 3`, `0 < u`): from `guardNodeMCPP_holds`, `MassMCPP`
  (`massMCPP_of_marg ∘ margMCPP_of_eq4`, `eq4MCPP_holds`) and `hRatioMCPP_holds`.
* **`mcPair_d3_of_mark`**: `mcPair_d3_of_three` with `MarkMCPP` discharged.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

set_option maxHeartbeats 8000000 in
/-- **`MarkMCPP` from the per-label guard node, the law mass and the band ratio** (PROVED). -/
theorem markMCPP_of_guard (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) (hGd : GuardNodeMCPP b d q u) (hMa : MassMCPP b d q u)
    (hRa : HRatioMCPP b d u) : MarkMCPP b d q u := by
  have hall := pregimeUP_and hGd (pregimeUP_and hMa hRa)
  intro m E hE a0 c0 l' ha hc0
  obtain ⟨k0, hk⟩ := hall m E hE a0 c0 l' ha hc0
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 hη1 hη1' => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1 hη1'
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  obtain ⟨⟨c40, hc40, Gg⟩, ⟨cM, hcM, ηM, hηM, GM⟩, ⟨cr, hcr, GR⟩⟩ :=
    G χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  refine ⟨c40, hc40, fun c4 hc4 hc4' Nmax => ?_⟩
  obtain ⟨cg, hcg, ηg, hηg, Gg'⟩ := Gg c4 hc4 hc4'
  set Hmax : ℕ := ⌈4 * (3 * (d : ℝ) + 3) / (2 * lam d / (m : ℝ) ^ k)⌉₊ with hHmax
  refine ⟨min cg cr, lt_min hcg hcr, min ηg ηM, lt_min hηg hηM, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cg, hCg, νg, Hg⟩ := Gg' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CM, _, νM, HM⟩ := GM P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cr, hCr, νR, HR⟩ := GR P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, hL⟩ := claim_high_bands_deleted_small b hb CM cM hcM
  refine ⟨2 ^ Nmax * (Cg + 8 * Nmax * (Hmax * Cr)), by positivity,
    max (max νg νM) (max (max νR νL) (ν1 + CP + 201)), ?_⟩
  intro ν hν K hK ρ hρ N hN s hsOK hsINT kk
  have hνg : νg ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνM : νM ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνR : νR ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνL : νL ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνB : ν1 + CP + 201 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hFg : FamOKP b ν ηg ρ := famOKP_mono (by omega) (min_le_left _ _) hρ
  have hFM : FamOKP b ν ηM ρ := famOKP_mono (by omega) (min_le_right _ _) hρ
  set pc : PCtx := ⟨b, P, (pwithCP (⟨m, E, a0, k, 0, η1, χ⟩ : PPrm) CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hbη : 0 ≤ pc.base.pr.η1 := hη1.le
  have hR : ∀ h, 1 ≤ pc.base.R h :=
    claim_high_bands_deleted_R_one_le pc.base (by show 1 ≤ b; omega) hbη
  have hG : ∀ h, 1 ≤ pc.base.G h :=
    claim_high_bands_deleted_G_one_le' pc.base (by show 1 ≤ b; omega) hbη
  have hY : 1 ≤ pc.base.Y := hR _
  have hjw : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
      PMC.jwPP pc ρ x M k1 k2 ≤ 2 := by
    have hm := HM ν hνM K hK ρ hFM
    have := (abs_le.1 hm).2
    have h3 := hL ν hνL
    linarith
  have hback := PH.guardBackwardPP pc ρ hR hG hY hjw s hsOK hsINT kk c4
  -- the lower edge of step `kk`
  have hB := hbands ν (by omega) K hK
  have hd' : 3 ≤ P.natDegree := hPd ▸ hd
  obtain ⟨ht0, ht2⟩ := tv_bounds hb (by omega : 1 ≤ ν) (Kok_one_le hb hu hK) hK.2
  have hOKk := hsOK kk
  have hlo1 : (1.79 : ℝ) * ν ≤ s.lo kk := by
    have h1 := hOKk.1
    have h2 := claimP_high_bands_deleted_bot_ge P ((pwithCP (⟨m, E, a0, k, 0, η1, χ⟩ : PPrm) CP).at b ν K) ν (bands ν K)
      (tv b ν K) hB (s.band kk) (s.band kk).2
    have h3 : (0.9 : ℝ) * ν - 1 ≤ (Aex ν : ℝ) := by
      unfold Aex; have := Nat.sub_one_lt_floor ((0.9 : ℝ) * ν); linarith
    have h4 : ((2 * Aex ν : ℕ) : ℝ) ≤ s.lo kk := by exact_mod_cast h2.trans h1
    push_cast at h4
    have h5 : (200 : ℝ) ≤ ν := by exact_mod_cast (show 200 ≤ ν by omega)
    linarith
  have hwdm : ∀ h : Fin pc.base.H, pc.base.wd (pc.H - 1) ≤ pc.base.wd h := by
    intro h
    show χ * (χ ^ (2 * (pc.H - 1)) * η1) * ν ≤ χ * (χ ^ (2 * (h : ℕ)) * η1) * ν
    have hk' : (h : ℕ) ≤ pc.H - 1 := Nat.le_sub_one_of_lt h.2
    have : χ ^ (2 * (pc.H - 1)) ≤ χ ^ (2 * (h : ℕ)) :=
      pow_le_of_le_one' hχ.le hχ1 (Nat.mul_le_mul_left 2 hk')
    have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
    have : χ * (χ ^ (2 * (pc.H - 1)) * η1) ≤ χ * (χ ^ (2 * (h : ℕ)) * η1) := by
      apply mul_le_mul_of_nonneg_left _ hχ.le
      exact mul_le_mul_of_nonneg_right this hη1.le
    exact mul_le_mul_of_nonneg_right this hν0
  have hlo2 : (s.lo kk : ℝ) + pc.base.wd (pc.H - 1) ≤ pc.top := by
    have h1 := hOKk.2.2.2.1
    have h2 := hOKk.2.2.1
    have h3 := claimP_high_bands_deleted_top_le P ((pwithCP (⟨m, E, a0, k, 0, η1, χ⟩ : PPrm) CP).at b ν K) ν (bands ν K)
      (tv b ν K) hB (s.band kk) (s.band kk).2
    have h4 : (s.hi kk : ℝ) ≤ pc.top := by exact_mod_cast h2.trans h3
    have h5 := hwdm (s.band kk)
    linarith
  have hGd := Hg ν hνg K hK ρ hFg (s.lab kk) (s.lo kk) hlo1 hlo2
  -- the band ratio
  have hH := claimP_high_bands_deleted_Hbound P hd' ((pwithCP (⟨m, E, a0, k, 0, η1, χ⟩ : PPrm) CP).at b ν K) hE.1 ν
    (tv b ν K) ht0 ht2 (bands ν K) hB (by show CP ≤ ν; omega) (by omega)
  have hH' : pc.H ≤ Hmax := by
    show (bands ν K).H ≤ Hmax
    rw [hHmax]; rw [hPd] at hH; exact hH
  have hrat : ∀ h : Fin pc.H, (pc.base.G h : ℝ) / pc.base.R h ≤ Cr * X ^ (-cr) :=
    fun h => HR ν hνR K hK h h.2
  have hsumGR : ∑ h : Fin pc.H, (pc.base.G h : ℝ) / pc.base.R h ≤ Hmax * (Cr * X ^ (-cr)) := by
    calc _ ≤ ∑ h : Fin pc.H, Cr * X ^ (-cr) := Finset.sum_le_sum fun h _ => hrat h
      _ = pc.H * (Cr * X ^ (-cr)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ Hmax * (Cr * X ^ (-cr)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hH') (by positivity)
  -- assemble
  have hpow : ∀ a : ℝ, min cg cr ≤ a → X ^ (-a) ≤ X ^ (-(min cg cr)) := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hX1 (neg_le_neg ha)
  have e1 := hpow cg (min_le_left _ _)
  have e2 := hpow cr (min_le_right _ _)
  have hNr : (N : ℝ) ≤ Nmax := by exact_mod_cast hN
  have h2N : (2 : ℝ) ^ N ≤ 2 ^ Nmax := pow_le_pow_right₀ (by norm_num) hN
  set Xc : ℝ := X ^ (-(min cg cr)) with hXc
  have hXc0 : 0 ≤ Xc := by positivity
  have hS0 : 0 ≤ ∑ h : Fin pc.H, (pc.base.G h : ℝ) / pc.base.R h :=
    Finset.sum_nonneg fun h _ => by positivity
  have hGd0 : 0 ≤ PH.GdPP pc ρ (s.lab kk) (s.lo kk) c4 := by
    unfold PH.GdPP
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun M _ => div_nonneg (mul_nonneg (jwPP_nonneg pc ρ _ _ _ _)
        (Nat.cast_nonneg _)) (by positivity)
  have hin : PH.GdPP pc ρ (s.lab kk) (s.lo kk) c4 +
      8 * N * ∑ h : Fin pc.H, (pc.base.G h : ℝ) / pc.base.R h
        ≤ (Cg + 8 * Nmax * (Hmax * Cr)) * Xc := by
    have f1 : PH.GdPP pc ρ (s.lab kk) (s.lo kk) c4 ≤ Cg * Xc :=
      hGd.trans (mul_le_mul_of_nonneg_left e1 hCg)
    have f2 : ∑ h : Fin pc.H, (pc.base.G h : ℝ) / pc.base.R h ≤ Hmax * Cr * Xc := by
      refine hsumGR.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hCr) (Nat.cast_nonneg _)
    have f3 : 8 * (N : ℝ) * ∑ h : Fin pc.H, (pc.base.G h : ℝ) / pc.base.R h ≤
        8 * Nmax * (Hmax * Cr * Xc) := by
      apply mul_le_mul (by linarith) f2 hS0 (by positivity)
    nlinarith
  have hin0 : 0 ≤ PH.GdPP pc ρ (s.lab kk) (s.lo kk) c4 +
      8 * N * ∑ h : Fin pc.H, (pc.base.G h : ℝ) / pc.base.R h := by positivity
  calc PH.markPP pc ρ s kk c4 ≤ _ := hback
    _ ≤ 2 ^ Nmax * ((Cg + 8 * Nmax * (Hmax * Cr)) * Xc) :=
        mul_le_mul h2N hin hin0 (by positivity)
    _ = _ := by ring

/-- **`MarkMCPP` PROVED** (`d ≥ 3`, `0 < u`). -/
theorem markMCPP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) : MarkMCPP b d q u :=
  markMCPP_of_guard b hb d hd q u hu (guardNodeMCPP_holds b hb d hd q u hu)
    (massMCPP_of_marg b d q u (margMCPP_of_eq4 b hb d q u hu (eq4MCPP_holds b hb d hd q u hu)))
    (hRatioMCPP_holds b hb d hd u hu)

/-- **`MCPair` for `d ≥ 3`** from the two remaining open inputs `CauchyStepMCPP` and the
eq. (9) test F4 (`MarkMCPP` discharged). -/
theorem mcPair_d3_of_mark (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hCS : CauchyStepMCPP b d q u) (f4 : Eq9BndMCPP b d u q PMC9.F4) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_d3_of_three b hb d hd γ hγ q u hu hCS (markMCPP_holds b hb d hd q u hu) f4

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.markMCPP_of_guard
#print axioms H4P.HL.UR.DC.IntMCPD.markMCPP_holds
#print axioms H4P.HL.UR.DC.IntMCPD.mcPair_d3_of_mark
