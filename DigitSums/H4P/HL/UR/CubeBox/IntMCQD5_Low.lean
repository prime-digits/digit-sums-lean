import DigitSums.H4P.HL.UR.CubeBox.IntMCQD5_Assembly

/-!
# App. G, d = 2 (MCQD5): `MCSingle` for quadratic `P` from `TerminalCfgQ` alone

The consumer `lowMCQ_of_parts` uses `TermAvgQ` at the single exponent `ℓ = min ℓ₀ ℓ₁ / 2`
(`ℓ₀`, `ℓ₁` from `Eq9MCQ`, `BlockDelMCQ`). Capping it at `1/2` (`ℓ = min (min ℓ₀ ℓ₁) 1 / 2`)
lets the restricted node `TermAvgQSmall` (PROVED from `TerminalCfgQ` in `IntMCQD5_Assembly`)
replace `TermAvgQ`:

* `lowMCQ_of_parts_small` (copy of `lowMCQ_of_parts` with that one change);
* **`mcSingle_deg2_of_terminal`**: `GammaOK b γ → TerminalCfgQ b hb γ q → MCSingle` for every
  quadratic `P` (all other inputs are the proved `samplingMCQ_holds`, `hCancelMCQ_holds`,
  `eq9MCQ_holds`, `blockDelMCQ_holds`, `lawMassMCQ_holds`).

So the equidistribution node of `IntMCQD4_TermAvg_wip` (item 2) and the assembly (item 3) are
closed; the only open input of the d = 2 row is `TerminalCfgQ b hb γ q` (equivalently, via
`terminalCfgQ_of_labelGowersγ`, `LabelGowersQ` for `q ≥ 1`).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4.Int (Prm Ctx Sched lam HaightOK CPOK)
open H4.IntU (withCP ForPU)
open H4.IntQ
open H4.IntQU (RegimeQU regimeQU_and regimeQU_mono LGrowthQU lGrowthQU_holds)
open scoped Classical

set_option maxHeartbeats 4000000 in
/-- **PROVED**: `lowMCQ_of_parts` with `TermAvgQ` weakened to `TermAvgQSmall` (the proof of
`lowMCQ_of_parts`, copied, with the restriction exponent capped at `1/2`). -/
theorem lowMCQ_of_parts_small (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) (D q : ℕ)
    (h9 : Eq9MCQ b q) (hbd : BlockDelMCQ b hb γ D q) (hta : H4P.HL.UR.DC.IntMCQD2.TermAvgQSmall b hb γ q)
    (hlm : LawMassMCQ b q) : LowMCQ b γ D q := by
  have hR := regimeQU_and h9 (regimeQU_and hbd (regimeQU_and (hta hγ)
    (regimeQU_and hlm (lGrowthQU_holds b hb 2 (by norm_num)))))
  intro mm Eh hEh a0 c0 l' ha1 ha2 hc0 hsep
  obtain ⟨k0, hk⟩ := hR mm Eh hEh a0 c0 l' ha1 ha2 hc0 hsep
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hl
  refine ⟨η0, hη0, fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1a hη1b
  refine ⟨χ0, hχ0, fun χ hχa hχb => ?_⟩
  obtain ⟨⟨ℓ0, hℓ0, H9⟩, ⟨ℓ1, hℓ1, HB⟩, HTA, hlm', hLg⟩ := G χ hχa hχb
  intro Nmax
  have hℓpos : 0 < min (min ℓ0 ℓ1) 1 / 2 := half_pos (lt_min (lt_min hℓ0 hℓ1) one_pos)
  have hℓ0' : min (min ℓ0 ℓ1) 1 / 2 < ℓ0 := by
    have := min_le_left (min ℓ0 ℓ1) 1; have := min_le_left ℓ0 ℓ1; linarith
  have hℓ1' : min (min ℓ0 ℓ1) 1 / 2 < ℓ1 := by
    have := min_le_left (min ℓ0 ℓ1) 1; have := min_le_right ℓ0 ℓ1; linarith
  have hℓh : min (min ℓ0 ℓ1) 1 / 2 ≤ 1 / 2 := by
    have := min_le_right (min ℓ0 ℓ1) 1; linarith
  set ℓ := min (min ℓ0 ℓ1) 1 / 2 with hℓ
  obtain ⟨c9, hc9, η9, hη9, H9'⟩ := H9 ℓ hℓpos hℓ0' Nmax
  obtain ⟨Kmax, HB'⟩ := HB ℓ hℓpos hℓ1' Nmax
  obtain ⟨c5, hc5, ηT, hηT, HT⟩ := HTA ℓ hℓpos hℓh Nmax Kmax
  have hρpos : 0 < min (1 / 20) (c5 / (2 * (Kmax + 1))) := lt_min (by norm_num) (by positivity)
  have hρ1 : min (1 / 20) (c5 / (2 * (Kmax + 1))) < 1 / 10 :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set ϱ := min (1 / 20 : ℝ) (c5 / (2 * (Kmax + 1))) with hϱ
  obtain ⟨cB, hcB, ηB, hηB, HB''⟩ := HB' ϱ hρpos hρ1
  obtain ⟨θ, hθ, HL⟩ := hLg ℓ hℓpos
  have hc6 : 0 < min (θ * c5 / 2) cB := lt_min (by positivity) hcB
  set c6 := min (θ * c5 / 2) cB with hc6def
  set p : ℕ := 2 ^ Kmax with hpdef
  have hp1 : 1 ≤ p := Nat.one_le_two_pow
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp1
  set η := min η9 (min ηB (min ηT 1)) with hηdef
  have hη : 0 < η := lt_min hη9 (lt_min hηB (lt_min hηT one_pos))
  refine ⟨min c9 (c6 / p), lt_min hc9 (div_pos hc6 hpR), η, hη, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C9, hC9, ν9, H9''⟩ := H9' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CB, hCB, νB, HB3⟩ := HB'' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CT, hCT, νT, HT3⟩ := HT P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL'⟩ := HL P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νM, HM⟩ := hlm' P hPd hlead CP hCP ν1 bands hbands Nmax
  dsimp (config := { zeta := false }) only [withCP] at H9'' HB3 HT3 HL' HM ⊢
  set pr : Prm := ⟨mm, Eh, a0, k, CP, η1, χ⟩ with hpr
  set E : ℝ := CB * CT + 2 * CB with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨C9 + 2 + E, by positivity, max ν9 (max νB (max νT (max νL νM))), ?_⟩
  intro ν hν Rp hRp m ρ hF ε N hN ms hs
  have hb1' : 1 ≤ b := by omega
  have hF9 : FamOK b ν η9 m ρ := famOK_mono hb1' (min_le_left _ _) hF
  have hFB : FamOK b ν ηB m ρ :=
    famOK_mono hb1' ((min_le_right _ _).trans (min_le_left _ _)) hF
  have hFT : FamOK b ν ηT m ρ :=
    famOK_mono hb1' ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hF
  have hν9 : ν9 ≤ ν := le_trans (le_max_left _ _) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνT : νT ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hν
  have hνM : νM ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hν
  revert ms
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro ms hs
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hLr : X ^ θ ≤ (ct.L ℓ : ℝ) := HL' ν hνL
  have hXθ : 0 < X ^ θ := by positivity
  have hLr1 : 1 ≤ (ct.L ℓ : ℝ) := le_trans (Real.one_le_rpow hX hθ.le) hLr
  have hLpos : 0 < (ct.L ℓ : ℝ) := by linarith
  set Lr : ℝ := (ct.L ℓ : ℝ) with hLrdef
  set σf : (Fin q → Bool) → ℤ := fun ι => ρ ι - ρ (lab0 q) with hσf
  set K1 : ℝ := CB * Lr ^ ((Kmax : ℝ) * ϱ) with hK1
  set K2 : ℝ := CB * X ^ (-cB) with hK2
  have hK10 : 0 ≤ K1 := by positivity
  have hK20 : 0 ≤ K2 := by positivity
  -- per passing sample
  have hpass : ∀ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∀ M ∈ C2.Mset ct, ∀ u ∈ ct.ubox,
      ∀ t ∈ ct.tbox ms.s, ∀ t' ∈ ct.tbox ms.s, MCQ.pass9Q ct m ρ ms ℓ x M u t t' →
        (MC.tmeanP ct m ρ ms ε γ Rp x M u t t') ^ p
          ≤ K1 * termCfg b hb γ (ct.lexp ℓ) Kmax σf ε (MCQ.phiQ ct m ρ ms ℓ x M u t t') + K2 := by
    intro x hx M hM u hu t ht t' ht' hp
    obtain ⟨K', hK1', hK2', hbd'⟩ :=
      HB3 ν hνB Rp hRp m ρ hFB ε N hN ms hs x hx M hM u hu t ht t' ht' hp
    have ht0 : 0 ≤ MC.tmeanP ct m ρ ms ε γ Rp x M u t t' := norm_nonneg _
    have ht1 := MC.tmeanP_le_one ct m ρ ms ε γ Rp x M u t t'
    have hmono : (MC.tmeanP ct m ρ ms ε γ Rp x M u t t') ^ p
        ≤ (MC.tmeanP ct m ρ ms ε γ Rp x M u t t') ^ (2 ^ K') :=
      H4.Int.pow_le_of_le_one' ht0 ht1 (Nat.pow_le_pow_right (by norm_num) hK2')
    have hsub := cfgCube_le_termCfg b hb γ (ct.lexp ℓ) Kmax K' hK2' σf ε
      (MCQ.phiQ ct m ρ ms ℓ x M u t t')
    have hLK : Lr ^ ((K' : ℝ) * ϱ) ≤ Lr ^ ((Kmax : ℝ) * ϱ) :=
      Real.rpow_le_rpow_of_exponent_le hLr1
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hK2') hρpos.le)
    have hS0 : 0 ≤ ∑ κ : (Fin K' → Bool) → (Fin q → Bool) → Fin (K' + 2),
        cfgCube b hb γ (ct.lexp ℓ) K' σf ε (MCQ.phiQ ct m ρ ms ℓ x M u t t')
          (fun ω ι => (κ ω ι : ℕ)) :=
      Finset.sum_nonneg fun _ _ => cfgCube_nonneg _ _ _ _ _ _ _ _ _
    have e1 := mul_le_mul hLK hsub hS0 (by positivity)
    have e2 := mul_le_mul_of_nonneg_left e1 hCB
    refine hmono.trans (hbd'.trans ?_)
    rw [hK1, hK2]
    nlinarith
  -- the average
  set δ : ℝ := X ^ (-(c6 / p)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hle : MCQ.termQ ct m ρ ms ε γ Rp ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn),
      ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
        ((if MCQ.pass9Q ct m ρ ms ℓ x M u t t' then 0 else MCQ.lawWQ ct m ρ ms x M u t t')
          + δ * MCQ.lawWQ ct m ρ ms x M u t t'
          + K1 / δ ^ (p - 1) * (MCQ.lawWQ ct m ρ ms x M u t t' *
              termCfg b hb γ (ct.lexp ℓ) Kmax σf ε (MCQ.phiQ ct m ρ ms ℓ x M u t t'))
          + K2 / δ ^ (p - 1) * MCQ.lawWQ ct m ρ ms x M u t t') := by
    unfold MCQ.termQ
    gcongr with x hx M hM u hu t ht t' ht'
    exact pt_bound _ _ _ _ δ K1 K2 p hp1 (MCQ.lawWQ_nonneg ct m ρ ms x M u t t') (norm_nonneg _)
      (MC.tmeanP_le_one ct m ρ ms ε γ Rp x M u t t') (termCfg_nonneg _ _ _ _ _ _ _ _) hδ0
      hK10 hK20 (hpass x hx M hM u hu t ht t' ht')
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
  have hfail := H9'' ν hν9 m ρ hF9 N hN ms hs
  have hmass := HM ν hνM m ρ N hN ms hs
  have havg := HT3 ν hνT m ρ hFT ε N hN ms hs
  have hfail' : MCQ.failMassQ ct m ρ ms ℓ = ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn),
      ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
        (if MCQ.pass9Q ct m ρ ms ℓ x M u t t' then 0 else MCQ.lawWQ ct m ρ ms x M u t t') := rfl
  have hmass' : MCQ.lawMassQ ct m ρ ms = ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn),
      ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
        MCQ.lawWQ ct m ρ ms x M u t t' := rfl
  rw [← hfail', ← hmass'] at hle
  set S := ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, MCQ.lawWQ ct m ρ ms x M u t t' *
        termCfg b hb γ (ct.lexp ℓ) Kmax σf ε (MCQ.phiQ ct m ρ ms ℓ x M u t t') with hSdef
  have hlm0 : 0 ≤ MCQ.lawMassQ ct m ρ ms :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => MCQ.lawWQ_nonneg _ _ _ _ _ _ _ _ _
  -- exponent bookkeeping
  have hKρ : (Kmax : ℝ) * ϱ ≤ c5 / 2 := by
    have hρle : ϱ ≤ c5 / (2 * (Kmax + 1)) := min_le_right _ _
    have hpos : (0 : ℝ) < 2 * (Kmax + 1) := by positivity
    have : ϱ * (2 * (Kmax + 1)) ≤ c5 := by
      have := (le_div_iff₀ hpos).1 hρle; linarith
    nlinarith [hρpos.le]
  have hL1 : Lr ^ ((Kmax : ℝ) * ϱ) * Lr ^ (-c5) ≤ X ^ (-c6) := by
    rw [← Real.rpow_add hLpos]
    calc Lr ^ ((Kmax : ℝ) * ϱ + -c5) ≤ Lr ^ (-(c5 / 2)) :=
          Real.rpow_le_rpow_of_exponent_le hLr1 (by linarith)
      _ ≤ (X ^ θ) ^ (-(c5 / 2)) := Real.rpow_le_rpow_of_nonpos hXθ hLr (by linarith)
      _ = X ^ (-(θ * c5 / 2)) := by rw [← Real.rpow_mul hX0.le]; congr 1; ring
      _ ≤ X ^ (-c6) := Real.rpow_le_rpow_of_exponent_le hX
          (by have := min_le_left (θ * c5 / 2) cB; linarith)
  have hXB : X ^ (-cB) ≤ X ^ (-c6) :=
    Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right (θ * c5 / 2) cB; linarith)
  -- K1 * S + K2 * lawMass ≤ E X^{-c6}
  have hKS : K1 * S + K2 * MCQ.lawMassQ ct m ρ ms ≤ E * X ^ (-c6) := by
    have a1 : K1 * S ≤ CB * CT * X ^ (-c6) := by
      have := mul_le_mul_of_nonneg_left havg hK10
      have h2 : K1 * (CT * Lr ^ (-c5)) = CB * CT * (Lr ^ ((Kmax : ℝ) * ϱ) * Lr ^ (-c5)) := by
        rw [hK1]; ring
      have h3 := mul_le_mul_of_nonneg_left hL1 (show 0 ≤ CB * CT by positivity)
      linarith
    have a2 : K2 * MCQ.lawMassQ ct m ρ ms ≤ 2 * CB * X ^ (-c6) := by
      have := mul_le_mul hXB hmass hlm0 (by positivity)
      have h2 := mul_le_mul_of_nonneg_left this hCB
      rw [hK2]; nlinarith
    rw [hE]; nlinarith
  -- δ^{p-1} and the final exponents
  have hδp : δ ^ (p - 1) = X ^ (-(c6 / p) * ((p - 1 : ℕ) : ℝ)) := by
    rw [hδ, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
  have hδinv : X ^ (-c6) / δ ^ (p - 1) = X ^ (-(c6 / p)) := by
    rw [hδp, ← Real.rpow_sub hX0]
    congr 1
    have : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp1]; simp
    rw [this]; field_simp; ring
  have hδpos : 0 < δ ^ (p - 1) := pow_pos hδ0 _
  have hlast : K1 / δ ^ (p - 1) * S + K2 / δ ^ (p - 1) * MCQ.lawMassQ ct m ρ ms
      ≤ E * X ^ (-(c6 / p)) := by
    have e : K1 / δ ^ (p - 1) * S + K2 / δ ^ (p - 1) * MCQ.lawMassQ ct m ρ ms
        = (K1 * S + K2 * MCQ.lawMassQ ct m ρ ms) / δ ^ (p - 1) := by
      field_simp
    rw [e, ← hδinv, mul_div_assoc']
    exact div_le_div_of_nonneg_right hKS hδpos.le
  have hc : min c9 (c6 / p) ≤ c9 := min_le_left _ _
  have hc' : min c9 (c6 / p) ≤ c6 / p := min_le_right _ _
  have e9 : X ^ (-c9) ≤ X ^ (-(min c9 (c6 / p))) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have e6 : X ^ (-(c6 / p)) ≤ X ^ (-(min c9 (c6 / p))) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have k1 := mul_le_mul_of_nonneg_left e9 hC9
  have k2 := mul_le_mul_of_nonneg_left e6 hE0
  have k3 : δ * MCQ.lawMassQ ct m ρ ms ≤ 2 * X ^ (-(min c9 (c6 / p))) := by
    have := mul_le_mul e6 hmass hlm0 (by positivity)
    rw [hδ]; linarith
  nlinarith


end H4P.HL.UR.DC.IntMCQ

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMCQ

/-- **App. G, d = 2 single sums from the configuration terminal alone** (PROVED, conditional on
`TerminalCfgQ` only; every `q`). -/
theorem mcSingle_deg2_of_terminal (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) (q : ℕ)
    (hT : TerminalCfgQ b hb γ q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c₁ η₁ :=
  mcSingleQ_of_claims b hb γ q (samplingMCQ_holds b hb γ 1 q)
    (highMCQ_of_cancel b hb γ 1 q (hCancelMCQ_holds b hb γ q))
    (lowMCQ_of_parts_small b hb γ hγ 1 q (eq9MCQ_holds b hb q) (blockDelMCQ_holds b hb γ 1 q)
      (termAvgQSmall_of_terminal b hb γ q hT) (lawMassMCQ_holds b hb q))

/-- **PROVED**: `MCSingle` (d = 2) from the averaged label Gowers bound (`LabelGowersQγ`). -/
theorem mcSingle_deg2_of_labelGowers (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) (q : ℕ)
    (hG : LabelGowersQγ b hb γ q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c₁ η₁ :=
  mcSingle_deg2_of_terminal b hb γ hγ q (terminalCfgQ_of_labelGowersγ b hb γ q hG)

/-- **PROVED** (sanity check of the new route at `q = 0`, independent of `termAvgQ_zero`). -/
theorem mcSingle_deg2_q0' (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCSingle b P γ 0 u₀ c₁ η₁ :=
  mcSingle_deg2_of_terminal b hb γ hγ 0 (terminalCfgQ_zero b hb γ)

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQ.lowMCQ_of_parts_small
#print axioms H4P.HL.UR.DC.IntMCQD2.mcSingle_deg2_of_terminal
#print axioms H4P.HL.UR.DC.IntMCQD2.mcSingle_deg2_of_labelGowers
#print axioms H4P.HL.UR.DC.IntMCQD2.mcSingle_deg2_q0'
