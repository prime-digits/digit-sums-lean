import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_High
import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ2_Law

/-!
# App. G, pairs in degree `d = 2` (IntMCPQ3): `HighMCPQ` split along `highMCPP_of_parts`

Port of `IntMCPD_High` (the `d ≥ 3` pair §6 split) to the `d = 2` pair family on the `Q2` base:
the stage law `PHQ.lawKPQ` uses the `d = 2` pair law `PMCQ.jwPPQ` (`M ∈ Q2.Mset`), the stage
quantity `PHQ.PhiPQ` sums over `Q2.Mset`; the deleted words `IntMCPD.PH.delsPP`, phases
`IntMCPD.PH.FdPP`, inner means `IntMCPD.PH.innerPP`, current band `IntMCPD.PH.hcPP` and schedule
shape `IntMCPD.PH.INTPP` are degree-free and reused.  The `(x, M, k₁, k₂)` mass is the proved
`massMCPQ_holds` (at `d = 2` the family law is the public `Q2` pair law, `IntMCPQ2_Law`).

Nodes (closed `Prop`s over `PRegimeQU 2`, as the `d ≥ 3` ones): `HSchedMCPQ`, `HStartMonoMCPQ`,
`HCauchyMCPQ`, `HCancelMCPQ`, `HFinishMCPQ`.

PROVED: `PHQ.lawKPQ_nonneg`, `PHQ.PhiPQ_nonneg`, `PHQ.modelPPQ_nonneg`, `PHQ.modelPPQ_le`,
**`highMCPQ_of_parts`** (`HSchedMCPQ → HStartMonoMCPQ → HCauchyMCPQ → HCancelMCPQ → HFinishMCPQ →
HighMCPQ`, mass discharged, `p = 2^Nmax`; generated from the `highMCPP_of_parts` proof by
`d1220-scripts/mcpq3_high_xform.py`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

namespace PHQ

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

/-- the law after `k` steps (draws of step `i` from (8) of its label), `(x, M, k₁, k₂)` from
the `d = 2` pair law `jwPPQ`. -/
def lawKPQ {N : ℕ} (s : PMSched pc.H N q) (k : ℕ) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  PMCQ.jwPPQ pc ρ x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
    ∏ i : Fin N, (if (i : ℕ) < k then
        (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
          (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t' i)
      else if t i = 0 ∧ t' i = 0 then 1 else 0)

/-- the `d = 2` pair family stage quantity (summed over the pair, `x ∈ [X, 2bX)`, `M ∈ Q2.Mset`). -/
def PhiPQ {N : ℕ} (s : PMSched pc.H N q) (k kd hc : ℕ) (γ : ℝ) (ε : (Fin q → Bool) → ℕ)
    (Rf : ℕ → ℕ → ℝ[X]) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
      lawKPQ pc ρ s k x M k1 k2 u t t' *
        ‖IntMCPD.PH.innerPP pc ρ s k kd hc γ ε (Rf k1 k2) x M k1 k2 u t t'‖

theorem lawKPQ_nonneg {N : ℕ} (s : PMSched pc.H N q) (k : ℕ) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) : 0 ≤ lawKPQ pc ρ s k x M k1 k2 u t t' := by
  unfold lawKPQ
  refine mul_nonneg (mul_nonneg (PMCQ.jwPPQ_nonneg pc ρ x M k1 k2)
    (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun i _ => ?_)
  split_ifs
  · exact mul_nonneg (Ctx.dlaw_nonneg _ _ _ _ _ _) (Ctx.dlaw_nonneg _ _ _ _ _ _)
  · exact zero_le_one
  · exact le_rfl

theorem PhiPQ_nonneg {N : ℕ} (s : PMSched pc.H N q) (k kd hc : ℕ) (γ : ℝ)
    (ε : (Fin q → Bool) → ℕ) (Rf : ℕ → ℕ → ℝ[X]) : 0 ≤ PhiPQ pc ρ s k kd hc γ ε Rf := by
  unfold PhiPQ
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (lawKPQ_nonneg pc ρ s k _ _ _ _ _ _ _) (norm_nonneg _)

theorem modelPPQ_nonneg (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rf : ℕ → ℕ → ℝ[X])
    (a a' : ℕ → ℕ → ℕ) : 0 ≤ PMCQ.modelPPQ pc ρ γ ε Rf a a' := by
  unfold PMCQ.modelPPQ
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun M _ => mul_nonneg (mul_nonneg (PMCQ.jwPPQ_nonneg pc ρ _ _ _ _) ?_)
      (norm_nonneg _)
  split_ifs <;> norm_num

theorem modelPPQ_le (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rf : ℕ → ℕ → ℝ[X]) (a a' : ℕ → ℕ → ℕ) :
    PMCQ.modelPPQ pc ρ γ ε Rf a a'
      ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
          PMCQ.jwPPQ pc ρ x M k1 k2 := by
  unfold PMCQ.modelPPQ
  refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
  have h0 := PMCQ.jwPPQ_nonneg pc ρ (x : ℤ) M k1 k2
  have h1 := IntMCPD.PH.modelPP_avg_le pc ρ γ ε (Rf k1 k2) k1 k2 x M
  have h2 := norm_nonneg (((∏ h : Fin pc.H, (pc.base.R h : ℂ)) * pc.base.Y)⁻¹ *
        ∑ u ∈ pc.base.ubox, ∑ y ∈ Finset.range pc.base.Y,
          PMC.FpF pc ρ γ ε (Rf k1 k2) k1 k2 (pc.base.pos x M u y))
  split_ifs <;> nlinarith

end PHQ

/-! ## The open §6 nodes for the `d = 2` pair family -/

/-- schedule existence (one step per word × earlier path × label `(i, ι)`), `Nmax` before `P`.
OPEN (the `d ≥ 3` statement `HSchedMCPP` on `PRegimeQU 2`). -/
def HSchedMCPQ (b q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∃ Nmax : ℕ, ForPPU b 2 u pp (fun P pcs =>
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∃ N ≤ Nmax, ∃ s : PMSched (pcs ν K).H N q,
      PMC.SchedOKPP (pcs ν K) s ∧ IntMCPD.PH.INTPP (pcs ν K) s))

/-- start (`model ≤ Φ₀`) and monotonicity in the current band. OPEN (structural). -/
def HStartMonoMCPQ (b : ℕ) (γ : ℝ) (q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ForPPU b 2 u pp (fun P pcs => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ K, Kok b u ν K → ∀ ρ : (Fin q → Bool) → ℤ, ∀ ε : (Fin q → Bool) → ℕ,
    ∀ Rf : ℕ → ℕ → ℝ[X], ∀ N : ℕ, ∀ s : PMSched (pcs ν K).H N q,
      (∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
        PMCQ.modelPPQ (pcs ν K) ρ γ ε Rf a a' ≤ PHQ.PhiPQ (pcs ν K) ρ s 0 0 0 γ ε Rf) ∧
      ∀ k kd hc hc' : ℕ, hc ≤ hc' → (∀ i : Fin N, (i : ℕ) < k → (s.band i : ℕ) ≤ hc) →
        PHQ.PhiPQ (pcs ν K) ρ s k kd hc γ ε Rf ≤ PHQ.PhiPQ (pcs ν K) ρ s k kd hc' γ ε Rf))

/-- the §6 Cauchy stage with the saving before `P`. OPEN. -/
def HCauchyMCPQ (b : ℕ) (γ : ℝ) (q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPPU b 2 u pp (fun P pcs => ∃ C : ℝ, 1 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ Rf : ℕ → ℕ → ℝ[X], ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ →
      ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q,
        PMC.SchedOKPP (pcs ν K) s → IntMCPD.PH.INTPP (pcs ν K) s → ∀ k < N,
          PHQ.PhiPQ (pcs ν K) ρ s k k (IntMCPD.PH.hcPP (pcs ν K) s k) γ ε Rf ^ 2
            ≤ C * PHQ.PhiPQ (pcs ν K) ρ s (k + 1) k (IntMCPD.PH.hcPP (pcs ν K) s k) γ ε Rf
              + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the §6 cancellation stage ((6) for the step's label `(i, ι)` on the pair support) with the
saving before `P`. OPEN. -/
def HCancelMCPQ (b : ℕ) (γ : ℝ) (q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPPU b 2 u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ Rf : ℕ → ℕ → ℝ[X], ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ →
      ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q,
        PMC.SchedOKPP (pcs ν K) s → IntMCPD.PH.INTPP (pcs ν K) s → ∀ k < N,
          PHQ.PhiPQ (pcs ν K) ρ s (k + 1) k (IntMCPD.PH.hcPP (pcs ν K) s k) γ ε Rf
            ≤ PHQ.PhiPQ (pcs ν K) ρ s (k + 1) (k + 1) (IntMCPD.PH.hcPP (pcs ν K) s k) γ ε Rf
              + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the §6 finish: after all steps only the digits below `2A` of every label remain. OPEN. -/
def HFinishMCPQ (b : ℕ) (γ : ℝ) (q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∃ η : ℝ, 0 < η ∧ ForPPU b 2 u pp (fun P pcs => ∀ Nmax : ℕ,
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ Rf : ℕ → ℕ → ℝ[X],
      ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ ε : (Fin q → Bool) → ℕ,
      ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q,
        PMC.SchedOKPP (pcs ν K) s → IntMCPD.PH.INTPP (pcs ν K) s →
          PHQ.PhiPQ (pcs ν K) ρ s N N (pcs ν K).H γ ε Rf ≤ PMCQ.termPPQ (pcs ν K) ρ s γ ε Rf))

set_option maxHeartbeats 4000000 in
/-- **PROVED** (conditional on the five `d = 2` §6 pair nodes; mass is `massMCPQ_holds`):
`HighMCPQ` (the `highMCPP_of_parts` proof on the `Q2` base, `p = 2^Nmax`). -/
theorem highMCPQ_of_parts (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) (u : ℝ) (hu : 0 < u)
    (hSU : HSchedMCPQ b q u) (hSM : HStartMonoMCPQ b γ q u)
    (hCU : HCauchyMCPQ b γ q u) (hNU : HCancelMCPQ b γ q u) (hFU : HFinishMCPQ b γ q u) :
    HighMCPQ b γ D q u := by
  have hMa : MassMCPQ b q u := massMCPQ_holds b hb q u hu

  have H := pregimeQU_and hSU (pregimeQU_and hSM (pregimeQU_and hMa
    (pregimeQU_and hCU (pregimeQU_and hNU hFU))))
  refine pregimeQU_mono H ?_
  rintro pp ⟨⟨Nmax, hS⟩, hSMa, ⟨cM, hcM, ηM, hηM, hMa'⟩, hCa, hCn, ⟨ηF, hηF, hF⟩⟩
  obtain ⟨c3, hc3, η3, hη3, hCa'⟩ := hCa Nmax
  obtain ⟨c4, hc4, η4, hη4, hCn'⟩ := hCn Nmax
  set c : ℝ := min c3 c4 with hc
  have hc0 : 0 < c := lt_min hc3 hc4
  set η : ℝ := min (min ηM ηF) (min η3 η4) with hηdef
  have hηpos : 0 < η := lt_min (lt_min hηM hηF) (lt_min hη3 hη4)
  refine ⟨2 ^ Nmax, Nat.one_le_two_pow, Nmax, c, hc0, η, hηpos, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νS, hSν⟩ := hS P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, hBν⟩ := hSMa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CM, hCM, νM, hMν⟩ := hMa' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C3, hC3, ν3, h3⟩ := hCa' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C4, hC4, ν4, h4⟩ := hCn' P hPd hlead CP hCP ν1 bands hbands
  have hFν := hF P hPd hlead CP hCP ν1 bands hbands Nmax
  obtain ⟨νF, hFν⟩ := hFν
  obtain ⟨νL, HL⟩ := claim_high_bands_deleted_small b hb CM cM hcM
  set Cs : ℝ := C3 * (1 + C4) with hCs
  have hCs1 : 1 ≤ Cs := by nlinarith
  set GG : ℝ := claim_high_bands_deleted_G Cs Nmax with hGG
  have hGG1 : 1 ≤ GG := claim_high_bands_deleted_G_one_le Cs hCs1 Nmax
  refine ⟨2 ^ (2 ^ Nmax) * GG, by positivity,
    max (max νS νB) (max (max ν3 ν4) (max νF (max νM νL))), ?_⟩
  intro ν hν K hK a a' haa Rf hRf ρ hFam ε
  have hνS : νS ≤ ν := by omega
  have hνB : νB ≤ ν := by omega
  have hν3 : ν3 ≤ ν := by omega
  have hν4 : ν4 ≤ ν := by omega
  have hνF : νF ≤ ν := by omega
  have hνM : νM ≤ ν := by omega
  have hνL : νL ≤ ν := by omega
  have hb1' : 1 ≤ b := by omega
  have eM : η ≤ ηM := by
    rw [hηdef]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have eF : η ≤ ηF := by
    rw [hηdef]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have e3' : η ≤ η3 := by
    rw [hηdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have e4' : η ≤ η4 := by
    rw [hηdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hFM : FamOKP b ν ηM ρ := famOKP_mono hb1' eM hFam
  have hFF : FamOKP b ν ηF ρ := famOKP_mono hb1' eF hFam
  have hF3 : FamOKP b ν η3 ρ := famOKP_mono hb1' e3' hFam
  have hF4 : FamOKP b ν η4 ρ := famOKP_mono hb1' e4' hFam
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  obtain ⟨N, hN, s, hsOK, hsINT⟩ := hSν ν hνS K hK
  obtain ⟨hstart0, hmono⟩ := hBν ν hνB K hK ρ ε Rf N s
  have hmass : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
      PMCQ.jwPPQ pc ρ x M k1 k2 ≤ 2 := by
    have hm := hMν ν hνM K hK ρ hFM
    have := (abs_le.1 hm).2
    have h3' := HL ν hνL
    linarith
  have hmod0 := PHQ.modelPPQ_nonneg pc ρ γ ε Rf a a'
  have hmod2 : PMCQ.modelPPQ pc ρ γ ε Rf a a' ≤ 2 :=
    (PHQ.modelPPQ_le pc ρ γ ε Rf a a').trans hmass
  refine ⟨N, hN, s, hsOK, ?_⟩
  have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  set E : ℝ := ((b : ℝ) ^ ν) ^ (-c) with hE
  have hE0 : 0 ≤ E := Real.rpow_nonneg (by positivity) _
  have hE1 : E ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb1 (by linarith)
  have hE3 : ((b : ℝ) ^ ν) ^ (-c3) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_left _ _)
  have hE4 : ((b : ℝ) ^ ν) ^ (-c4) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_right _ _)
  set Φ : ℕ → ℝ := fun k => PHQ.PhiPQ pc ρ s k k (IntMCPD.PH.hcPP pc s k) γ ε Rf with hΦ
  have hΦ0 : ∀ k, 0 ≤ Φ k := fun k => PHQ.PhiPQ_nonneg pc ρ s _ _ _ γ ε Rf
  have hstep : ∀ k < N, Φ k ^ 2 ≤ Cs * (Φ (k + 1) + E) := by
    intro k hk
    have e3 := h3 ν hν3 K hK Rf ρ hF3 ε N hN s hsOK hsINT k hk
    have e4 := h4 ν hν4 K hK Rf ρ hF4 ε N hN s hsOK hsINT k hk
    have hmono' : PHQ.PhiPQ pc ρ s (k + 1) (k + 1) (IntMCPD.PH.hcPP pc s k) γ ε Rf ≤ Φ (k + 1) := by
      apply hmono
      · unfold IntMCPD.PH.hcPP
        rw [dif_pos hk]
        by_cases hk1 : k + 1 < N
        · rw [dif_pos hk1]
          exact hsINT.1 _ _ (Fin.mk_le_mk.2 (by omega))
        · rw [dif_neg hk1]; exact le_of_lt (s.band ⟨k, hk⟩).2
      · intro i hi
        unfold IntMCPD.PH.hcPP
        rw [dif_pos hk]
        exact hsINT.1 _ _ (Fin.mk_le_mk.2 (by omega))
    have hC4E : C4 * ((b : ℝ) ^ ν) ^ (-c4) ≤ C4 * E := mul_le_mul_of_nonneg_left hE4 hC4
    have hC3E : C3 * ((b : ℝ) ^ ν) ^ (-c3) ≤ C3 * E :=
      mul_le_mul_of_nonneg_left hE3 (by linarith)
    have hΦk1 := hΦ0 (k + 1)
    calc Φ k ^ 2 ≤ C3 * PHQ.PhiPQ pc ρ s (k + 1) k (IntMCPD.PH.hcPP pc s k) γ ε Rf
              + C3 * ((b : ℝ) ^ ν) ^ (-c3) := e3
      _ ≤ C3 * (Φ (k + 1) + C4 * E) + C3 * E := by
          have := mul_le_mul_of_nonneg_left (e4.trans (add_le_add hmono' le_rfl))
            (by linarith : (0 : ℝ) ≤ C3)
          nlinarith
      _ ≤ Cs * (Φ (k + 1) + E) := by
          rw [hCs]; nlinarith [mul_nonneg hC4 hΦk1, mul_nonneg (by linarith : (0:ℝ) ≤ C3) hΦk1]
  have hit := claim_high_bands_deleted_iter Φ Cs E hCs1 hE0 hE1 hΦ0 N hstep N 0 (by omega)
  have hstart : PMCQ.modelPPQ pc ρ γ ε Rf a a' ≤ Φ 0 :=
    (hstart0 a a' haa).trans
      (hmono 0 0 0 _ (Nat.zero_le _) (fun i hi => absurd hi (Nat.not_lt_zero _)))
  have hfin : Φ N ≤ PMCQ.termPPQ pc ρ s γ ε Rf := by
    have := hFν ν hνF K hK Rf ρ hFF ε N hN s hsOK hsINT
    simp only [hΦ, IntMCPD.PH.hcPP, lt_irrefl, dif_neg, not_false_eq_true]
    exact this
  have hlift := claim_high_bands_deleted_lift _ _ hmod0 hmod2 hstart N Nmax hN
  have hGN : claim_high_bands_deleted_G Cs N ≤ GG := claim_high_bands_deleted_G_mono Cs hCs1 hN
  simp only [zero_add] at hit
  have hterm0 : 0 ≤ PMCQ.termPPQ pc ρ s γ ε Rf := (hΦ0 N).trans hfin
  calc PMCQ.modelPPQ pc ρ γ ε Rf a a' ^ 2 ^ Nmax ≤ 2 ^ (2 ^ Nmax) * Φ 0 ^ (2 ^ N) := hlift
    _ ≤ 2 ^ (2 ^ Nmax) * (claim_high_bands_deleted_G Cs N * (Φ N + E)) :=
        mul_le_mul_of_nonneg_left hit (by positivity)
    _ ≤ 2 ^ (2 ^ Nmax) * (GG * (PMCQ.termPPQ pc ρ s γ ε Rf + E)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hGN (add_le_add hfin le_rfl) (add_nonneg (hΦ0 N) hE0) (by linarith)
    _ = 2 ^ (2 ^ Nmax) * GG * PMCQ.termPPQ pc ρ s γ ε Rf + 2 ^ (2 ^ Nmax) * GG * E := by
        ring

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.PHQ.lawKPQ_nonneg
#print axioms H4P.HL.UR.DC.IntMCPQ.PHQ.PhiPQ_nonneg
#print axioms H4P.HL.UR.DC.IntMCPQ.PHQ.modelPPQ_le
#print axioms H4P.HL.UR.DC.IntMCPQ.highMCPQ_of_parts
