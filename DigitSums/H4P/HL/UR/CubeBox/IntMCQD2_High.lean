import DigitSums.H4P.HL.UR.CubeBox.IntMCQD2_Main
import DigitSums.H4P.HL.UR.CubeBox.IntMCHighD

/-!
# App. G, d = 2, §6: `HighMCQ` from five d = 2 family nodes (assembly PROVED)

Port of `IntMC.highMCM_of_parts` (G3-CORNERS §6, §15.2: at d = 2 the high-band deletion is "as
d ≥ 3 with labels") to the d = 2 family: the `(x, M)` law is the IntQ law `C2.jw` on `C2.Mset`
(no `S⁺` weight), so the stage law `MQH.lawKQ` and stage quantity `MQH.PhiHQ` replace `MC.lawKP`,
`MC.PhiP`; the deleted words `MC.delsP`, phases `MC.FdP`, inner means `MC.innerP` and schedule
shape `MC.INTP` are degree-generic and reused. The law mass is the proved `H4.IntQU.massQU_holds`
(no open mass node at d = 2).

Nodes (closed `Prop`s, as the d ≥ 3 ones): `HSchedMCQ`, `HStartMonoMCQ`, `HCauchyMCQ`,
`HCancelMCQ`, `HFinishMCQ`. PROVED: **`highMCQ_of_parts`**, `hStartMonoMCQ_holds` (port of
`IntMCHighA`), `hSchedMCQ_holds` (via `hbound_explicitQU`), `hFinishMCQ_holds` (via
`zRangeMCQd_holds`), `hCauchyMCQ_holds` (port of `IntMCHighD`, mass = `massQU_holds`, ratio =
`hRatioQUd_holds`), hence **`highMCQ_of_cancel : HCancelMCQ → HighMCQ`**.

Still OPEN: `HCancelMCQ` only. The d ≥ 3 route (`IntMCHighE/F/G`: `CSAt` = INT (6) per label on
the support of the family weight `W⁺`, which depends on `m, ρ`) does not transfer verbatim: the
d = 2 law `C2.jw` is the weight of `P` alone and does not control the phases of the label
polynomials `P(m · + ρ ι)`, so a d = 2 `CauchyStep` node needs a label-aware support predicate
(not stated here; not falsified).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open H4.Int H4.IntQ
open H4.IntU (withCP ForPU)
open H4.IntQU (RegimeQU regimeQU_and regimeQU_mono massQU_holds hbound_explicitQU hRatioQUd_holds)
open scoped Classical

namespace MQH

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

/-- the law after `k` steps (draws of step `i` from (8) of its label). -/
noncomputable def lawKQ {N : ℕ} (ms : MSched ct.H N q) (k : ℕ) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
    ∏ i : Fin N, (if (i : ℕ) < k then
        (MC.labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t i) *
          (MC.labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t' i)
      else if t i = 0 ∧ t' i = 0 then 1 else 0)

/-- the family stage quantity. -/
noncomputable def PhiHQ {N : ℕ} (ms : MSched ct.H N q) (k kd hc : ℕ) (ε : (Fin q → Bool) → ℕ)
    (γ : ℝ) (Rp : ℝ[X]) : ℝ :=
  ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s,
    ∑ t' ∈ ct.tbox ms.s, lawKQ ct m ρ ms k x M u t t' *
      ‖MC.innerP ct m ρ ms k kd hc ε γ Rp x M u t t'‖

theorem lawKQ_nonneg {N : ℕ} (ms : MSched ct.H N q) (k : ℕ) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : 0 ≤ lawKQ ct m ρ ms k x M u t t' := by
  unfold lawKQ
  refine mul_nonneg (mul_nonneg (C2.jw_nonneg ct x M)
    (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun i _ => ?_)
  split_ifs
  · exact mul_nonneg (Ctx.dlaw_nonneg _ _ _ _ _ _) (Ctx.dlaw_nonneg _ _ _ _ _ _)
  · exact zero_le_one
  · exact le_rfl

theorem PhiHQ_nonneg {N : ℕ} (ms : MSched ct.H N q) (k kd hc : ℕ) (ε : (Fin q → Bool) → ℕ)
    (γ : ℝ) (Rp : ℝ[X]) : 0 ≤ PhiHQ ct m ρ ms k kd hc ε γ Rp := by
  unfold PhiHQ
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
      mul_nonneg (lawKQ_nonneg ct m ρ ms k x M u t t') (norm_nonneg _)

theorem modelQ_avg_le (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (x : ℕ) (M : ℕ) :
    ‖((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
        ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y,
          famF ct.b ct.P γ m ρ ε Rp (ct.pos x M u y).toNat‖ ≤ 1 := by
  have hcard : ((ct.ubox.card * ct.Y : ℕ) : ℂ) = (∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y := by
    rw [Ctx.ubox, Fintype.card_piFinset]; simp
  have hS : ‖∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y,
      famF ct.b ct.P γ m ρ ε Rp (ct.pos x M u y).toNat‖ ≤ ((ct.ubox.card * ct.Y : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun u _ => norm_sum_le _ _).trans (le_of_eq ?_)
    simp [MC.norm_famF]
  rw [← hcard, norm_mul, norm_inv, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos (ct.ubox.card * ct.Y) with h0 | hpos
  · simp [h0]
  · calc ((ct.ubox.card * ct.Y : ℕ) : ℝ)⁻¹ * _
        ≤ ((ct.ubox.card * ct.Y : ℕ) : ℝ)⁻¹ * ((ct.ubox.card * ct.Y : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)

theorem modelQ_nonneg (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (a a' : ℕ) :
    0 ≤ MCQ.modelQ ct m ρ ε γ Rp a a' := by
  unfold MCQ.modelQ
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ =>
    mul_nonneg (mul_nonneg (C2.jw_nonneg ct x M) ?_) (norm_nonneg _)
  split_ifs <;> norm_num

theorem modelQ_le (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (a a' : ℕ) :
    MCQ.modelQ ct m ρ ε γ Rp a a'
      ≤ ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M := by
  unfold MCQ.modelQ
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
  have h0 := C2.jw_nonneg ct x M
  have h1 := modelQ_avg_le ct m ρ ε γ Rp x M
  have h2 := norm_nonneg (((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
        ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y,
          famF ct.b ct.P γ m ρ ε Rp (ct.pos x M u y).toNat)
  split_ifs <;> nlinarith

end MQH

/-! ### The open §6 nodes for the family (guard `CPOKM` inside `ForPU`) -/

/-- schedule existence with `Nmax` before `P` (every word × earlier path × label). PROVED below. -/
def HSchedMCQ (b q : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ Nmax : ℕ, ForPU b 2 pr (fun P cts => CPOKM b P (cts 0).pr.CP →
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∃ N ≤ Nmax, ∃ ms : MSched (cts ν).H N q,
      (cts ν).SchedOK ms.s ∧ MC.INTP (cts ν) ms))

/-- start (`model ≤ Φ₀`) and monotonicity in the current band of the family stage quantity.
PROVED below (structural: the proofs of `claim_high_bands_deleted_start`/`_mono` with `FdP`, `lawKQ`). -/
def HStartMonoMCQ (b : ℕ) (γ : ℝ) (q : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ForPU b 2 pr (fun _ cts => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, ∀ ε : (Fin q → Bool) → ℕ, ∀ Rp : ℝ[X], ∀ N : ℕ,
    ∀ ms : MSched (cts ν).H N q,
      (∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
        MCQ.modelQ (cts ν) m ρ ε γ Rp a a' ≤ MQH.PhiHQ (cts ν) m ρ ms 0 0 0 ε γ Rp) ∧
      ∀ k kd hc hc' : ℕ, hc ≤ hc' → (∀ i : Fin N, (i : ℕ) < k → (ms.s.band i : ℕ) ≤ hc) →
        MQH.PhiHQ (cts ν) m ρ ms k kd hc ε γ Rp ≤ MQH.PhiHQ (cts ν) m ρ ms k kd hc' ε γ Rp))

/-- the §6 Cauchy stage (guards for every label) with the saving before `P`. PROVED below. -/
def HCauchyMCQ (b : ℕ) (γ : ℝ) (q : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b 2 pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ C : ℝ, 1 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s → MC.INTP (cts ν) ms → ∀ k < N,
          MQH.PhiHQ (cts ν) m ρ ms k k (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp ^ 2
            ≤ C * MQH.PhiHQ (cts ν) m ρ ms (k + 1) k
                (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp
              + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the §6 cancellation stage ((6) for the step's label on the `S⁺` support) with the saving
before `P`. OPEN. -/
def HCancelMCQ (b : ℕ) (γ : ℝ) (q : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b 2 pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s → MC.INTP (cts ν) ms → ∀ k < N,
          MQH.PhiHQ (cts ν) m ρ ms (k + 1) k (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp
            ≤ MQH.PhiHQ (cts ν) m ρ ms (k + 1) (k + 1)
                (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp
              + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the §6 finish: after all steps only the digits below `2A` of every label remain. PROVED below. -/
def HFinishMCQ (b : ℕ) (γ : ℝ) (q : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ η : ℝ, 0 < η ∧ ForPU b 2 pr (fun P cts => CPOKM b P (cts 0).pr.CP →
    ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s → MC.INTP (cts ν) ms →
          MQH.PhiHQ (cts ν) m ρ ms N N (cts ν).H ε γ Rp ≤ MCQ.termQ (cts ν) m ρ ms ε γ Rp))

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on the five §6 d = 2 family nodes; the law mass is the proved IntQ
`massQU_holds`): `HighMCQ` (the proof of `highMCM_of_parts`, with `p = 2^Nmax`). -/
theorem highMCQ_of_parts (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ)
    (hSU : HSchedMCQ b q) (hSM : HStartMonoMCQ b γ q)
    (hCU : HCauchyMCQ b γ q) (hNU : HCancelMCQ b γ q) (hFU : HFinishMCQ b γ q) :
    HighMCQ b γ D q := by
  have H := regimeQU_and hSU (regimeQU_and hSM (regimeQU_and (massQU_holds b hb)
    (regimeQU_and hCU (regimeQU_and hNU hFU))))
  intro mm Eh hEh a0 c0 l' ha1 ha2 hc0' hsep
  obtain ⟨k0, hk⟩ := H mm Eh hEh a0 c0 l' ha1 ha2 hc0' hsep
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H1⟩ := hk k hk0 hl
  refine ⟨η0, hη0, fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H1 η1 hη1a hη1b
  refine ⟨χ0, hχ0, fun χ hχa hχb => ?_⟩
  obtain ⟨⟨Nmax, hS⟩, hSMa, ⟨cM, hcM, hMa'⟩, hCa, hCn, ⟨ηF, hηF, hF⟩⟩ := G χ hχa hχb
  set ηM : ℝ := 1 with hηMdef
  have hηM : (0 : ℝ) < ηM := one_pos
  obtain ⟨c3, hc3, η3, hη3, hCa'⟩ := hCa Nmax
  obtain ⟨c4, hc4, η4, hη4, hCn'⟩ := hCn Nmax
  set c : ℝ := min c3 c4 with hc
  have hc0 : 0 < c := lt_min hc3 hc4
  set η : ℝ := min (min ηM ηF) (min η3 η4) with hηdef
  have hηpos : 0 < η := lt_min (lt_min hηM hηF) (lt_min hη3 hη4)
  refine ⟨2 ^ Nmax, Nat.one_le_two_pow, Nmax, c, hc0, η, hηpos, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands hCPM
  obtain ⟨νS, hSν⟩ := hS P hPd hlead CP hCP ν1 bands hbands hCPM
  obtain ⟨νB, hBν⟩ := hSMa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CM, hCM, νM, hMν⟩ := hMa' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C3, hC3, ν3, h3⟩ := hCa' P hPd hlead CP hCP ν1 bands hbands hCPM
  obtain ⟨C4, hC4, ν4, h4⟩ := hCn' P hPd hlead CP hCP ν1 bands hbands hCPM
  obtain ⟨νF, hFν⟩ := hF P hPd hlead CP hCP ν1 bands hbands hCPM Nmax
  have hlim : Filter.Tendsto (fun ν : ℕ => CM * ((b : ℝ) ^ ν) ^ (-cM)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun ν : ℕ => (b : ℝ) ^ ν) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hb)
    have h2 := (tendsto_rpow_neg_atTop hcM).comp h1
    simpa using h2.const_mul CM
  obtain ⟨νL, HL⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  set cts : ℕ → Ctx := fun ν => ⟨b, P, withCP ⟨mm, Eh, a0, k, 0, η1, χ⟩ CP, ν, bands ν⟩ with hcts
  set Cs : ℝ := C3 * (1 + C4) with hCs
  have hCs1 : 1 ≤ Cs := by nlinarith
  set GG : ℝ := claim_high_bands_deleted_G Cs Nmax with hGG
  have hGG1 : 1 ≤ GG := claim_high_bands_deleted_G_one_le Cs hCs1 Nmax
  refine ⟨2 ^ (2 ^ Nmax) * GG, by positivity,
    max (max νS νB) (max (max ν3 ν4) (max νF (max νM νL))), ?_⟩
  intro ν hν a a' ha ha' Rp _hRp mf ρ hFam ε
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
  have hFM : FamOK b ν ηM mf ρ := famOK_mono hb1' eM hFam
  have hFF : FamOK b ν ηF mf ρ := famOK_mono hb1' eF hFam
  have hF3 : FamOK b ν η3 mf ρ := famOK_mono hb1' e3' hFam
  have hF4 : FamOK b ν η4 mf ρ := famOK_mono hb1' e4' hFam
  obtain ⟨N, hN, ms, hsOK, hsINT⟩ := hSν ν hνS
  obtain ⟨hstart0, hmono⟩ := hBν ν hνB mf ρ ε Rp N ms
  have hmass : ∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (C2.Mset (cts ν)),
      C2.jw (cts ν) x M ≤ 2 := by
    have hm := (hMν ν hνM).1
    have := (abs_le.1 hm).2
    have h3' := HL ν hνL
    linarith
  have hmod0 := MQH.modelQ_nonneg (cts ν) mf ρ ε γ Rp a a'
  have hmod2 : MCQ.modelQ (cts ν) mf ρ ε γ Rp a a' ≤ 2 :=
    (MQH.modelQ_le (cts ν) mf ρ ε γ Rp a a').trans hmass
  refine ⟨N, hN, ms, hsOK, ?_⟩
  have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  set E : ℝ := ((b : ℝ) ^ ν) ^ (-c) with hE
  have hE0 : 0 ≤ E := Real.rpow_nonneg (by positivity) _
  have hE1 : E ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb1 (by linarith)
  have hE3 : ((b : ℝ) ^ ν) ^ (-c3) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_left _ _)
  have hE4 : ((b : ℝ) ^ ν) ^ (-c4) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_right _ _)
  set Φ : ℕ → ℝ := fun k => MQH.PhiHQ (cts ν) mf ρ ms k k
    (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp with hΦ
  have hΦ0 : ∀ k, 0 ≤ Φ k := fun k => MQH.PhiHQ_nonneg (cts ν) mf ρ ms _ _ _ ε γ Rp
  have hstep : ∀ k < N, Φ k ^ 2 ≤ Cs * (Φ (k + 1) + E) := by
    intro k hk
    have e3 := h3 ν hν3 Rp mf ρ hF3 ε N hN ms hsOK hsINT k hk
    have e4 := h4 ν hν4 Rp mf ρ hF4 ε N hN ms hsOK hsINT k hk
    have hmono' : MQH.PhiHQ (cts ν) mf ρ ms (k + 1) (k + 1)
        (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp ≤ Φ (k + 1) := by
      apply hmono
      · unfold claim_high_bands_deleted_hc
        rw [dif_pos hk]
        by_cases hk1 : k + 1 < N
        · rw [dif_pos hk1]
          exact hsINT.1 _ _ (Fin.mk_le_mk.2 (by omega))
        · rw [dif_neg hk1]; exact le_of_lt (ms.s.band ⟨k, hk⟩).2
      · intro i hi
        unfold claim_high_bands_deleted_hc
        rw [dif_pos hk]
        exact hsINT.1 _ _ (Fin.mk_le_mk.2 (by omega))
    have hC4E : C4 * ((b : ℝ) ^ ν) ^ (-c4) ≤ C4 * E := mul_le_mul_of_nonneg_left hE4 hC4
    have hC3E : C3 * ((b : ℝ) ^ ν) ^ (-c3) ≤ C3 * E :=
      mul_le_mul_of_nonneg_left hE3 (by linarith)
    have hΦk1 := hΦ0 (k + 1)
    calc Φ k ^ 2 ≤ C3 * MQH.PhiHQ (cts ν) mf ρ ms (k + 1) k
            (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp
              + C3 * ((b : ℝ) ^ ν) ^ (-c3) := e3
      _ ≤ C3 * (Φ (k + 1) + C4 * E) + C3 * E := by
          have := mul_le_mul_of_nonneg_left (e4.trans (add_le_add hmono' le_rfl))
            (by linarith : (0 : ℝ) ≤ C3)
          nlinarith
      _ ≤ Cs * (Φ (k + 1) + E) := by
          rw [hCs]; nlinarith [mul_nonneg hC4 hΦk1, mul_nonneg (by linarith : (0:ℝ) ≤ C3) hΦk1]
  have hit := claim_high_bands_deleted_iter Φ Cs E hCs1 hE0 hE1 hΦ0 N hstep N 0 (by omega)
  have hstart : MCQ.modelQ (cts ν) mf ρ ε γ Rp a a' ≤ Φ 0 :=
    (hstart0 a a' ha ha').trans
      (hmono 0 0 0 _ (Nat.zero_le _) (fun i hi => absurd hi (Nat.not_lt_zero _)))
  have hfin : Φ N ≤ MCQ.termQ (cts ν) mf ρ ms ε γ Rp := by
    have := hFν ν hνF Rp mf ρ hFF ε N hN ms hsOK hsINT
    simp only [hΦ, claim_high_bands_deleted_hc, lt_irrefl, dif_neg, not_false_eq_true]
    exact this
  have hlift := claim_high_bands_deleted_lift _ _ hmod0 hmod2 hstart N Nmax hN
  have hGN : claim_high_bands_deleted_G Cs N ≤ GG := claim_high_bands_deleted_G_mono Cs hCs1 hN
  simp only [zero_add] at hit
  have hterm0 : 0 ≤ MCQ.termQ (cts ν) mf ρ ms ε γ Rp := (hΦ0 N).trans hfin
  calc MCQ.modelQ (cts ν) mf ρ ε γ Rp a a' ^ 2 ^ Nmax ≤ 2 ^ (2 ^ Nmax) * Φ 0 ^ (2 ^ N) := hlift
    _ ≤ 2 ^ (2 ^ Nmax) * (claim_high_bands_deleted_G Cs N * (Φ N + E)) :=
        mul_le_mul_of_nonneg_left hit (by positivity)
    _ ≤ 2 ^ (2 ^ Nmax) * (GG * (MCQ.termQ (cts ν) mf ρ ms ε γ Rp + E)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hGN (add_le_add hfin le_rfl) (add_nonneg (hΦ0 N) hE0) (by linarith)
    _ = 2 ^ (2 ^ Nmax) * GG * MCQ.termQ (cts ν) mf ρ ms ε γ Rp + 2 ^ (2 ^ Nmax) * GG * E := by
        ring


namespace MQH

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

/-- the family stage law reads only coordinates below `hc` when every step taken lies in a band
`≤ hc` (each step's law is that of its label, at the same formal-corner position). -/
theorem lawKQ_agree {N : ℕ} (ms : MSched ct.H N q) (k hc : ℕ)
    (hband : ∀ i : Fin N, (i : ℕ) < k → (ms.s.band i : ℕ) ≤ hc) (x : ℤ) (M : ℕ)
    (u v : Fin ct.H → ℕ) (huv : ∀ h : Fin ct.H, (h : ℕ) < hc → v h = u h) (t t' : Fin N → ℕ) :
    lawKQ ct m ρ ms k x M v t t' = lawKQ ct m ρ ms k x M u t t' := by
  unfold lawKQ
  refine congrArg (HMul.hMul _) (Finset.prod_congr rfl fun i _ => ?_)
  split_ifs with hi
  · have hsum : (∑ h : Fin ct.H, (if h < ms.s.band i then ct.q h M * (v h : ℤ) else 0))
        = ∑ h : Fin ct.H, (if h < ms.s.band i then ct.q h M * (u h : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      split_ifs with hh
      · rw [huv h (lt_of_lt_of_le (Fin.lt_def.1 hh) (hband i hi))]
      · rfl
    have hc : ct.cornerPos ms.s x M v t t' i = ct.cornerPos ms.s x M u t t' i := by
      unfold Ctx.cornerPos
      rw [hsum]
    rw [hc]
  all_goals rfl

/-- moving coordinates `u_h`, `hc ≤ h < hc'`, from inner to outer (triangle inequality). -/
theorem monoHQ (hR : ∀ h, 1 ≤ ct.R h) (hY : 1 ≤ ct.Y) {N : ℕ} (ms : MSched ct.H N q)
    (k kd hc hc' : ℕ) (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X])
    (hle : hc ≤ hc') (hband : ∀ i : Fin N, (i : ℕ) < k → (ms.s.band i : ℕ) ≤ hc) :
    PhiHQ ct m ρ ms k kd hc ε γ Rp ≤ PhiHQ ct m ρ ms k kd hc' ε γ Rp := by
  unfold PhiHQ
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := ct.ubox)]
  conv_rhs => rw [Finset.sum_comm, Finset.sum_comm (s := ct.ubox)]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t' _ => ?_
  set L := fun u => lawKQ ct m ρ ms k x M u t t' with hL
  set I' := fun v => ‖MC.innerP ct m ρ ms k kd hc' ε γ Rp x M v t t'‖ with hI'
  have hP := claim_high_bands_deleted_Pc_pos ct hR hc
  have hstep : ∀ u ∈ ct.ubox, L u * ‖MC.innerP ct m ρ ms k kd hc ε γ Rp x M u t t'‖
      ≤ ∑ v ∈ claim_high_bands_deleted_T ct hc u,
          (claim_high_bands_deleted_Pc ct hc)⁻¹ * (L v * I' v) := by
    intro u hu
    rw [MC.innerP_avg ct m ρ hR hY ms k kd hc hc' ε γ Rp hle x M u hu t t',
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hP.le]
    have hL0 : 0 ≤ L u := lawKQ_nonneg ct m ρ ms k x M u t t'
    calc L u * ((claim_high_bands_deleted_Pc ct hc)⁻¹ *
          ‖∑ v ∈ claim_high_bands_deleted_T ct hc u,
            MC.innerP ct m ρ ms k kd hc' ε γ Rp x M v t t'‖)
        ≤ L u * ((claim_high_bands_deleted_Pc ct hc)⁻¹ *
            ∑ v ∈ claim_high_bands_deleted_T ct hc u, I' v) := by
          apply mul_le_mul_of_nonneg_left _ hL0
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hP.le)
      _ = ∑ v ∈ claim_high_bands_deleted_T ct hc u,
            (claim_high_bands_deleted_Pc ct hc)⁻¹ * (L v * I' v) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hv' := ((claim_high_bands_deleted_T_mem ct hc u v).1 hv).2
          rw [hL]; simp only
          rw [lawKQ_agree ct m ρ ms k hc hband x M u v hv' t t']
          ring
  refine (Finset.sum_le_sum hstep).trans (le_of_eq ?_)
  have hswap : ∑ u ∈ ct.ubox, ∑ v ∈ claim_high_bands_deleted_T ct hc u,
        (claim_high_bands_deleted_Pc ct hc)⁻¹ * (L v * I' v)
      = ∑ v ∈ ct.ubox, ∑ u ∈ claim_high_bands_deleted_T ct hc v,
        (claim_high_bands_deleted_Pc ct hc)⁻¹ * (L v * I' v) := by
    refine Finset.sum_comm' fun u v => ?_
    simp only [claim_high_bands_deleted_T_mem]
    constructor
    · rintro ⟨hu, hv, hvu⟩; exact ⟨⟨hu, fun h hh => (hvu h hh).symm⟩, hv⟩
    · rintro ⟨⟨hu, huv⟩, hv⟩; exact ⟨hu, hv, fun h hh => (huv h hh).symm⟩
  rw [hswap]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_const, nsmul_eq_mul, claim_high_bands_deleted_T_card ct hc v hv]
  field_simp
  rfl

/-- §6 ¶2 (start) for the family: the model is at most the stage-`0` quantity. -/
theorem startHQ (hb : 1 ≤ ct.b) (hR : ∀ h, 1 ≤ ct.R h) (hG : ∀ h, 1 ≤ ct.G h)
    {N : ℕ} (ms : MSched ct.H N q) (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (a a' : ℕ)
    (ha : ct.Xn ≤ a) (ha' : a' ≤ 2 * ct.Xn) :
    MCQ.modelQ ct m ρ ε γ Rp a a' ≤ PhiHQ ct m ρ ms 0 0 0 ε γ Rp := by
  set I : ℤ → ℕ → ℂ := fun x M => ((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
    ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y,
      famF ct.b ct.P γ m ρ ε Rp (ct.pos x M u y).toNat with hI
  set g : ℤ → ℝ := fun x => ∑ M ∈ (C2.Mset ct), C2.jw ct x M * ‖I x M‖ with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun M _ =>
    mul_nonneg (C2.jw_nonneg ct x M) (norm_nonneg _)
  have hin : ∀ x M u t t', MC.innerP ct m ρ ms 0 0 0 ε γ Rp x M u t t' = I x M := by
    intro x M u t t'
    have hω : (Finset.univ.filter fun ω : Fin N → Bool => ∀ i : Fin N, 0 ≤ (i : ℕ) → ω i = false)
        = {fun _ => false} := by
      ext ω; simp [funext_iff]
    have hu : ct.ubox.filter (fun u' => ∀ h : Fin ct.H, (h : ℕ) < 0 → u' h = u h) = ct.ubox := by
      apply Finset.filter_true_of_mem; intro u' _ h hh; exact absurd hh (Nat.not_lt_zero _)
    have hdel : ∀ ω ι, MC.delsP ct ms 0 ω ι = ∅ := by
      intro ω ι; unfold MC.delsP; simp
    have hcp : ∀ z : ℂ, H4.cpow (fun _ : Fin N => false) z = z := by
      intro z; unfold H4.cpow; simp
    have hprod : (∏ h : Fin ct.H, (if 0 ≤ (h : ℕ) then (ct.R h : ℂ) else 1))
        = ∏ h : Fin ct.H, (ct.R h : ℂ) :=
      Finset.prod_congr rfl fun h _ => if_pos (Nat.zero_le _)
    have he0 : H4.Spec.e 0 = 1 := by simp [H4.Spec.e]
    unfold MC.innerP
    rw [hω, hu, hprod, hI]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u' _ =>
      Finset.sum_congr rfl fun y _ => ?_)
    rw [Finset.prod_singleton, hcp]
    unfold MC.FdP
    simp only [hdel, Finset.sum_empty, mul_zero, neg_zero, he0, MC.conjPow_one,
      Finset.prod_const_one, mul_one]
    congr 2
    unfold Ctx.zc Ctx.pos
    simp
  have hlaw : ∀ x M u (t t' : Fin N → ℕ), lawKQ ct m ρ ms 0 x M u t t' =
      C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * (if t = 0 ∧ t' = 0 then 1 else 0) := by
    intro x M u t t'
    unfold lawKQ
    simp only [Nat.not_lt_zero, if_false]
    rw [Fintype.prod_boole]
    congr 2
    simp [funext_iff, forall_and]
  have h0t : (0 : Fin N → ℕ) ∈ ct.tbox ms.s := by
    unfold Ctx.tbox; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  have hRne : (∏ h : Fin ct.H, (ct.R h : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun h _ => by have := hR h; positivity
  have hPhi : PhiHQ ct m ρ ms 0 0 0 ε γ Rp
      = ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), g x := by
    unfold PhiHQ
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hg]
    refine Finset.sum_congr rfl fun M _ => ?_
    simp only [hin, hlaw]
    have hts : ∀ c : ℝ, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
        c * (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) = c := by
      intro c
      rw [Finset.sum_eq_single (0 : Fin N → ℕ)]
      · rw [Finset.sum_eq_single (0 : Fin N → ℕ)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd h0t h
      · intro b _ hb
        exact Finset.sum_eq_zero fun t' _ => by simp [hb]
      · intro h; exact absurd h0t h
    have hts' : ∀ u : Fin ct.H → ℕ, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
        C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
          (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) * ‖I x M‖
          = C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ‖I x M‖ := by
      intro u
      have := hts (C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ‖I x M‖)
      rw [← this]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
      ring
    rw [Finset.sum_congr rfl fun u _ => hts' u, Finset.sum_const, nsmul_eq_mul,
      claim_high_bands_deleted_card_ubox, Finset.prod_inv_distrib]
    field_simp
  rw [hPhi]
  set S := (Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ct.Xn ≤ x ∧ x < 2 * ct.Xn) with hS
  have h1 : MCQ.modelQ ct m ρ ε γ Rp a a' ≤ ∑ x ∈ S, g x := by
    unfold MCQ.modelQ
    rw [hS, Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hc hx
    · simp only [hg, hI]
      refine Finset.sum_le_sum fun M _ => ?_
      rw [mul_one]
    · exfalso; apply hx
      obtain ⟨hc1, hc2⟩ := hc
      have hX95 : 0 < ct.Xr ^ (0.95 : ℝ) :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (claim_high_bands_deleted_Xr_one_le ct hb)) _
      have ha1 : (ct.Xn : ℝ) ≤ a := by exact_mod_cast ha
      have ha2 : (a' : ℝ) ≤ 2 * ct.Xn := by exact_mod_cast ha'
      constructor
      · have : (ct.Xn : ℝ) ≤ x := by linarith
        exact_mod_cast this
      · have : (x : ℝ) < 2 * ct.Xn := by linarith
        exact_mod_cast this
    · simp only [mul_zero, zero_mul, Finset.sum_const_zero]; exact hg0 _
    · simp
  have h2 : ∑ x ∈ S, g x = ∑ z ∈ S.image (fun x : ℕ => (x : ℤ)), g z :=
    (Finset.sum_image fun x _ y _ hxy => by exact_mod_cast hxy).symm
  have h3 : S.image (fun x : ℕ => (x : ℤ)) ⊆ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn) := by
    intro z hz
    simp only [Finset.mem_image, hS, Finset.mem_filter, Finset.mem_range] at hz
    obtain ⟨x, ⟨_, hx1, hx2⟩, rfl⟩ := hz
    simp only [Finset.mem_Ico]; constructor <;> omega
  rw [h2] at h1
  exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg h3 fun z _ _ => hg0 z)

end MQH

/-- **`HStartMonoMC` PROVED** (structural; `ν₀ = 0`). -/

theorem hStartMonoMCQ_holds (b : ℕ) (hb : 1 ≤ b) (γ : ℝ) (q : ℕ) :
    HStartMonoMCQ b γ q := by
  intro mm E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ _ _ => ?_⟩⟩⟩
  intro P _ _ CP _ ν1 bands _
  refine ⟨0, fun ν _ => ?_⟩
  intro m ρ ε Rp N ms
  set ct : Ctx := ⟨b, P, withCP ⟨mm, E, a0, k, 0, η1, χ⟩ CP, ν, bands ν⟩ with hct
  have hb1 : 1 ≤ ct.b := hb
  have hη : 0 ≤ ct.pr.η1 := hη1.le
  have hR := claim_high_bands_deleted_R_one_le ct hb1 hη
  have hG := claim_high_bands_deleted_G_one_le' ct hb1 hη
  have hY : 1 ≤ ct.Y := claim_high_bands_deleted_R_one_le ct hb1 hη _
  refine ⟨fun a a' ha ha' => MQH.startHQ ct m ρ hb1 hR hG ms ε γ Rp a a' ha ha', ?_⟩
  intro k' kd hc hc' hle hband
  exact MQH.monoHQ ct m ρ hR hY ms k' kd hc hc' ε γ Rp hle hband



/-! ### `HSchedMCQ` (port of `IntMCHighB.hSchedMC_holds` with `hbound_explicitQU`) -/

/-- `HSchedMCQ` with a degree variable (`d = 2`). -/
def HSchedMCQd (b d q : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ Nmax : ℕ, ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP →
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∃ N ≤ Nmax, ∃ ms : MSched (cts ν).H N q,
      (cts ν).SchedOK ms.s ∧ MC.INTP (cts ν) ms))

set_option maxHeartbeats 2000000 in
theorem hSchedMCQd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (q : ℕ) : HSchedMCQd b d q := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  have hm : (0 : ℝ) < m := by exact_mod_cast hE.1
  have hd0' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨0, fun k _ _ => ⟨2 * lam d / (m : ℝ) ^ k / 80, by unfold lam; positivity,
    fun η1 hη1 hη1' => ⟨1, one_pos, fun χ hχ hχ1 => ?_⟩⟩⟩
  set Δ : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔe'
  have hΔ : 0 < Δ := by rw [hΔe']; unfold lam; positivity
  set Hmax : ℕ := ⌈4 * ((d : ℝ) + 1) / Δ⌉₊ with hHmaxdef
  set cs : ℝ := χ ^ (2 * Hmax + 1) * η1 with hcs
  have hcs0 : 0 < cs := by positivity
  set Kn : ℕ := ⌈3 * Δ / cs⌉₊ with hKn
  set K : ℕ := Fintype.card (Fin q → Bool) with hKdef
  have hK : 0 < K := Fintype.card_pos
  set eι : (Fin q → Bool) ≃ Fin K := Fintype.equivFin _ with heι
  refine ⟨claim_high_bands_deleted_Bk (Kn * K) Hmax, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands _hCPM
  subst hPd
  dsimp (config := { zeta := false }) only [withCP] at hbands ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hΔdef : Δ = Dl P.natDegree pr := rfl
  have hΔe : Δ = 2 * lam P.natDegree / (m : ℝ) ^ k := rfl
  have hηΔ : η1 ≤ Δ / 80 := by rw [hΔe]; exact hη1'.le
  have hHmax : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax :=
    hbound_explicitQU P hd pr hE.1 ν1 bands hbands
  refine ⟨max (max ν1 (max CP 1)) (max ⌈2 / cs⌉₊ (⌈80 / (19 * Δ)⌉₊ + 1)), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνc : ⌈2 / cs⌉₊ ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνd : ⌈80 / (19 * Δ)⌉₊ + 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hH := hHmax ν hν1 hνCP hνone
  have hBOK := hbands ν hν1
  obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hBOK
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hνr : (0 : ℝ) < ν := by exact_mod_cast (by omega : 0 < ν)
  -- word widths
  have hwd_lo : ∀ h : Fin ct.H, cs * ν ≤ ct.wd h := by
    intro h
    show χ ^ (2 * Hmax + 1) * η1 * ν ≤ χ * (χ ^ (2 * (h : ℕ)) * η1) * ν
    have hh : (h : ℕ) ≤ Hmax := by have := h.2; have : ct.H = (bands ν).H := rfl; omega
    have : χ ^ (2 * Hmax + 1) ≤ χ * χ ^ (2 * (h : ℕ)) := by
      rw [pow_succ, mul_comm]
      apply mul_le_mul_of_nonneg_left _ hχ.le
      exact pow_le_of_le_one' hχ.le hχ1.le (by omega)
    have := mul_le_mul_of_nonneg_right this hη1.le
    nlinarith
  have hwd_hi : ∀ h : Fin ct.H, ct.wd h ≤ Δ / 80 * ν := by
    intro h
    show χ * (χ ^ (2 * (h : ℕ)) * η1) * ν ≤ Δ / 80 * ν
    have h1 : χ ^ (2 * (h : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1.le
    have h2 : χ * (χ ^ (2 * (h : ℕ)) * η1) ≤ η1 := by
      have : χ ^ (2 * (h : ℕ)) * η1 ≤ η1 := by nlinarith
      nlinarith
    nlinarith
  have hwd2 : ∀ h : Fin ct.H, 2 ≤ ct.wd h := by
    intro h
    have := hwd_lo h
    have h2 : 2 / cs ≤ ν := (Nat.le_ceil _).trans (by exact_mod_cast hνc)
    have : 2 ≤ cs * ν := by rw [div_le_iff₀ hcs0] at h2; linarith
    linarith
  set ω0 : Fin ct.H → ℕ := fun h => ⌈ct.wd h⌉₊ with hω0
  have hω0lo : ∀ h : Fin ct.H, ct.wd h ≤ ω0 h := fun h => Nat.le_ceil _
  have hω0hi : ∀ h : Fin ct.H, (ω0 h : ℝ) < ct.wd h + 1 := fun h =>
    Nat.ceil_lt_add_one (by linarith [hwd2 h])
  have hω01 : ∀ h : Fin ct.H, 1 ≤ ω0 h := fun h => by
    have := hω0lo h; have := hwd2 h
    exact_mod_cast (show (1 : ℝ) ≤ ω0 h by linarith)
  have hlenlo : ∀ h : Fin ct.H, Δ * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
    fun h => (hlen h h.2).1
  have hfit : ∀ h : Fin ct.H, (bands ν).bot h + ω0 h ≤ (bands ν).top h := by
    intro h
    have h1 := hω0hi h
    have h2 := hwd_hi h
    have h3 := hlenlo h
    have h4 : 80 / (19 * Δ) < ν := by
      have := Nat.le_ceil (80 / (19 * Δ))
      have : ((⌈80 / (19 * Δ)⌉₊ : ℕ) : ℝ) + 1 ≤ ν := by exact_mod_cast hνd
      linarith
    have h5 : 80 < 19 * Δ * ν := by
      rw [div_lt_iff₀ (by positivity)] at h4; linarith
    have : ((bands ν).bot h : ℝ) + ω0 h ≤ (bands ν).top h := by nlinarith
    exact_mod_cast this
  set nW : Fin ct.H → ℕ := fun h => ((bands ν).top h - (bands ν).bot h) / ω0 h with hnW
  have hWd := fun h : Fin ct.H => claim_high_bands_deleted_words ((bands ν).bot h) ((bands ν).top h)
    (ω0 h) (hω01 h) (hfit h)
  have hnWK : ∀ h, nW h ≤ Kn := by
    intro h
    have h1 : nW h * ω0 h ≤ (bands ν).top h - (bands ν).bot h := Nat.div_mul_le_self _ _
    have h2 := (hlen h h.2).2.1
    rw [← hΔdef] at h2
    have h3 : ((bands ν).top h - (bands ν).bot h : ℕ) = ((bands ν).top h : ℝ) - (bands ν).bot h := by
      have := hfit h; push_cast [Nat.cast_sub (by omega : (bands ν).bot h ≤ (bands ν).top h)]; ring
    have h4 : (nW h : ℝ) * ω0 h ≤ 3 * Δ * ν := by
      have : ((nW h * ω0 h : ℕ) : ℝ) ≤ ((((bands ν).top h - (bands ν).bot h : ℕ)) : ℝ) := by
        exact_mod_cast h1
      push_cast at this; rw [h3] at this; linarith
    have h5 : cs * ν ≤ ω0 h := (hwd_lo h).trans (hω0lo h)
    have h6 : (nW h : ℝ) * (cs * ν) ≤ 3 * Δ * ν :=
      le_trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)) h4
    have h7 : (nW h : ℝ) ≤ 3 * Δ / cs := by
      rw [le_div_iff₀ hcs0]; nlinarith
    exact_mod_cast h7.trans (Nat.le_ceil _)
  set nW' : Fin ct.H → ℕ := fun h => nW h * K with hnW'
  have hnWK' : ∀ h, nW' h ≤ Kn * K := fun h => Nat.mul_le_mul_right _ (hnWK h)
  set st := claim_high_bands_deleted_stg nW' ct.H with hst
  obtain ⟨J1, J2, J3, J4', J5⟩ := claim_high_bands_deleted_Inv_stg nW' ct.H le_rfl
  have J4 : ∀ i, st.word i / K < nW (st.band i) := fun i =>
    (Nat.div_lt_iff_lt_mul hK).2 (J4' i)
  have hN : st.S ≤ claim_high_bands_deleted_Bk (Kn * K) Hmax :=
    (claim_high_bands_deleted_stg_S nW' (Kn * K) hnWK' ct.H).trans
      (claim_high_bands_deleted_Bk_mono (Kn * K) hH)
  set sch : Sched ct.H st.S := ⟨st.band,
    fun i => claim_high_bands_deleted_wlo ((bands ν).bot (st.band i)) (ω0 (st.band i)) (st.word i / K),
    fun i => claim_high_bands_deleted_whi ((bands ν).bot (st.band i)) ((bands ν).top (st.band i))
      (ω0 (st.band i)) (st.word i / K), st.corner⟩ with hsch
  set ms : MSched ct.H st.S q := ⟨sch, fun i => eι.symm ⟨st.word i % K, Nat.mod_lt _ hK⟩⟩ with hms
  have hwp : ∀ i : Fin st.S, (bands ν).bot (st.band i) ≤ sch.lo i ∧ sch.lo i + ω0 (st.band i) ≤ sch.hi i ∧
      sch.hi i < sch.lo i + 2 * ω0 (st.band i) ∧ sch.hi i ≤ (bands ν).top (st.band i) :=
    fun i => (hWd (st.band i)).2.1 (st.word i / K) (J4 i)
  refine ⟨st.S, hN, ms, ?_, ?_⟩
  · change ct.SchedOK sch
    intro i
    obtain ⟨w1, w2, w3, w4⟩ := hwp i
    refine ⟨w1, by have := hω01 (st.band i); omega, w4, ?_, fun j hj => J3 i j hj⟩
    have : ((sch.lo i + ω0 (st.band i) : ℕ) : ℝ) ≤ sch.hi i := by exact_mod_cast w2
    push_cast at this
    have := hω0lo (st.band i)
    show ct.wd (st.band i) ≤ (sch.hi i : ℝ) - sch.lo i
    linarith
  · refine ⟨J2, ?_, ?_⟩
    · intro i
      obtain ⟨w1, w2, w3, w4⟩ := hwp i
      have h1 : (sch.hi i : ℝ) < sch.lo i + 2 * ω0 (st.band i) := by exact_mod_cast w3
      have h2 := hω0hi (st.band i)
      have h3 := hwd2 (st.band i)
      show (sch.hi i : ℝ) - sch.lo i ≤ 3 * ct.wd (st.band i)
      linarith
    · intro ω ι
      have hmemd : ∀ w, w ∈ MC.delsP ct ms st.S ω ι ↔
          ∃ i : Fin st.S, claim_high_bands_deleted_actsS st i ω ∧ ms.lab i = ι ∧
            (sch.lo i, sch.hi i) = w := by
        intro w
        unfold MC.delsP
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, ⟨_, ha, hl⟩, rfl⟩; exact ⟨i, ha, hl, rfl⟩
        · rintro ⟨i, ha, hl, rfl⟩; exact ⟨i, ⟨i.2, ha, hl⟩, rfl⟩
      constructor
      · intro w hw
        obtain ⟨i, _, _, rfl⟩ := (hmemd w).1 hw
        obtain ⟨w1, w2, w3, w4⟩ := hwp i
        have hb := claim_high_bands_deleted_bot_ge P pr ν (bands ν) ⟨hH1, hbot, htop, hcont, hlen⟩
          (st.band i) (st.band i).2
        have ht := claim_high_bands_deleted_top_le P pr ν (bands ν) ⟨hH1, hbot, htop, hcont, hlen⟩
          (st.band i) (st.band i).2
        have := hω01 (st.band i)
        exact ⟨by show 2 * Aex ν ≤ _; omega, by omega, by show _ ≤ P.natDegree * ν + pr.CP; omega⟩
      · intro mm hm1 hm2
        obtain ⟨hb, ⟨hbH, hb1, hb2⟩, hbu⟩ := claim_high_bands_deleted_bands_tile P pr ν (bands ν)
          ⟨hH1, hbot, htop, hcont, hlen⟩ mm hm1 hm2
        set hbF : Fin ct.H := ⟨hb, hbH⟩ with hhbF
        obtain ⟨wi, ⟨hwi, hwi1, hwi2⟩, hwiu⟩ := (hWd hbF).2.2 mm hb1 hb2
        set r : ℕ := (eι ι : ℕ) with hr
        have hrK : r < K := (eι ι).2
        have hwv : wi * K + r < nW' hbF := by
          show wi * K + r < nW hbF * K
          have : (wi + 1) * K ≤ nW hbF * K := Nat.mul_le_mul_right _ hwi
          nlinarith
        have hdiv : (wi * K + r) / K = wi := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hrK, zero_add]
        have hmod : (wi * K + r) % K = r := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrK]
        obtain ⟨i, hact, hbi, hwdi⟩ := J5 ω hbF (by have := hbF.2; exact this) _ hwv
        have hlab : ms.lab i = ι := by
          show eι.symm ⟨st.word i % K, Nat.mod_lt _ hK⟩ = ι
          have : (⟨st.word i % K, Nat.mod_lt _ hK⟩ : Fin K) = eι ι := by
            ext; simp only; rw [hwdi, hmod]
          rw [this, Equiv.symm_apply_apply]
        have hwd' : st.word i / K = wi := by rw [hwdi, hdiv]
        refine ⟨(sch.lo i, sch.hi i), ⟨(hmemd _).2 ⟨i, hact, hlab, rfl⟩, ?_, ?_⟩, ?_⟩
        · show claim_high_bands_deleted_wlo _ _ (st.word i / K) ≤ mm
          rw [hbi, hwd']; exact hwi1
        · show mm < claim_high_bands_deleted_whi _ _ _ (st.word i / K)
          rw [hbi, hwd']; exact hwi2
        · rintro w' ⟨hw', hw'1, hw'2⟩
          obtain ⟨i', _, _, rfl⟩ := (hmemd w').1 hw'
          obtain ⟨v1, v2, v3, v4⟩ := hwp i'
          have hband' : (st.band i' : ℕ) = hb := hbu (st.band i') ⟨(st.band i').2,
            le_trans v1 hw'1, lt_of_lt_of_le hw'2 v4⟩
          have hbF' : st.band i' = hbF := Fin.ext hband'
          have hword' : st.word i' / K = wi := by
            refine hwiu (st.word i' / K) ⟨?_, ?_, ?_⟩
            · have := J4 i'; rw [hbF'] at this; exact this
            · have : sch.lo i' ≤ mm := hw'1
              simp only [hsch] at this; rw [hbF'] at this; exact this
            · have : mm < sch.hi i' := hw'2
              simp only [hsch] at this; rw [hbF'] at this; exact this
          show (sch.lo i', sch.hi i') = (sch.lo i, sch.hi i)
          simp only [hsch]
          rw [hbF', hword', hbi, hwd']


/-- **`HSchedMCQ` PROVED.** -/
theorem hSchedMCQ_holds (b : ℕ) (hb : 2 ≤ b) (q : ℕ) : HSchedMCQ b q :=
  hSchedMCQd_holds b hb 2 rfl q


/-! ### `HFinishMCQ` (port of `IntMCHighC`, IntQ exponents `lam 2`, `muQ`) -/

/-- `HFinishMCQ` with a degree variable (`d = 2`). -/
def HFinishMCQd (b d : ℕ) (γ : ℝ) (q : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP →
    ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s → MC.INTP (cts ν) ms →
          MQH.PhiHQ (cts ν) m ρ ms N N (cts ν).H ε γ Rp ≤ MCQ.termQ (cts ν) m ρ ms ε γ Rp))

/-- the sample positions are within `X/2` of the base point (no constants). -/
def ZRangeMCQd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ForPU b d pr (fun _ cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, ∀ x ∈ Finset.Ico ((cts ν).Xn : ℤ) (2 * (cts ν).Xn),
      ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox, ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s,
      ∀ ω : Fin N → Bool, ∀ y < (cts ν).Y,
        |((((cts ν).zc s x M u t t' ω + ((cts ν).Q : ℤ) * y : ℤ)) : ℝ) - x| ≤ (b : ℝ) ^ ν / 2))

set_option maxHeartbeats 2000000 in
theorem zRangeMCQd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : ZRangeMCQd b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨0, fun k _ _ => ⟨1 / 100, by norm_num, fun η1 hη1 hη1' =>
    ⟨1, one_pos, fun χ hχ hχ1 => ?_⟩⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands Nmax
  subst hPd
  dsimp (config := { zeta := false }) only [withCP] at hbands ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  set d := P.natDegree with hdd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hΔ : 0 < Dl d pr := by
    unfold Dl lam; simp only [hpr]; positivity
  set Hmax : ℕ := ⌈4 * ((d : ℝ) + 1) / Dl d pr⌉₊ with hHmax
  have hHb : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax := by
    intro ν hν hCPν hν1
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν
    have tele : ∀ n, n < (bands ν).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν).top h : ℝ) - (bands ν).bot h) = (bands ν).top n - (bands ν).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν).H - 1) (by omega)
    rw [show (bands ν).H - 1 + 1 = (bands ν).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν).H,
        Dl d pr * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
    have hCPr : (CP : ℝ) ≤ ν := by exact_mod_cast hCPν
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    push_cast at hcn hA
    have key : ((bands ν).H : ℝ) * (Dl d pr * ν) ≤ 4 * (((d : ℝ) + 1) * ν) := by
      nlinarith
    have hle : ((bands ν).H : ℝ) ≤ 4 * ((d : ℝ) + 1) / Dl d pr := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  -- exponents
  have hlam : lam d ≤ 1 / 2000 := by
    unfold lam
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ d := by have h2 : d = 2 := hd; rw [h2]; norm_num
    nlinarith
  have hlam0 : 0 ≤ lam d := by unfold lam; positivity
  have hmu : muQ ≤ 1 / 20 := by unfold muQ; norm_num
  have hmu0 : 0 ≤ muQ := by unfold muQ; norm_num
  set e1 : ℝ := 3 * lam d + muQ with he1
  have he1le : e1 + η1 ≤ 0.91 := by rw [he1]; linarith
  have he2le : (0.9 : ℝ) + η1 ≤ 0.91 := by linarith
  set K : ℝ := 2 * (Hmax : ℝ) + 2 * Nmax + 1 with hK
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht1 : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ (0.09 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨νa, hνa⟩ := Filter.eventually_atTop.1 (ht1.eventually_ge_atTop (2 * K))
  obtain ⟨r0, hr0⟩ := claim_high_bands_deleted_P_nonneg P (by omega) hlead
  have ht2 : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν)) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hb1
  obtain ⟨νr, hνr⟩ := Filter.eventually_atTop.1 (ht2.eventually_ge_atTop (2 * |r0|))
  refine ⟨max (max ν1 (max CP 1)) (max νa νr), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνr' : νr ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hH := hHb ν hν1 hνCP hνone
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro N hN s x hx M hM u hu t ht t' ht' ω y hy
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXr : ct.Xr = X := rfl
  have hBOK := hbands ν hν1
  -- the pieces
  have hq : ∀ h : Fin ct.H, (ct.q h M : ℝ) ≤ 2 * X ^ e1 := by
    intro h
    have ha := claim_high_bands_deleted_a_le P pr ν (bands ν) hE ha1 ha2 hBOK h h.2
    have hbp : (b : ℝ) ^ ((bands ν).a h) ≤ X ^ (3 * lam d) :=
      claim_high_bands_deleted_rpow_nat b (by omega) _ ν _ ha
    have hMle : (M : ℝ) ≤ 2 * X ^ muQ := by
      have := (Finset.mem_Icc.1 hM).2
      have h2 : (0 : ℝ) ≤ 2 * X ^ muQ := by positivity
      exact (Nat.cast_le.2 this).trans (Nat.floor_le h2)
    show (((b : ℤ) ^ ((bands ν).a h) * (M : ℤ) : ℤ) : ℝ) ≤ 2 * X ^ e1
    push_cast
    rw [he1, Real.rpow_add hX0]
    calc (b : ℝ) ^ ((bands ν).a h) * M ≤ X ^ (3 * lam d) * (2 * X ^ muQ) :=
          mul_le_mul hbp hMle (by positivity) (by positivity)
      _ = 2 * (X ^ (3 * lam d) * X ^ muQ) := by ring
  have hηh : ∀ h : ℕ, ct.η h ≤ η1 := by
    intro h
    show χ ^ (2 * h) * η1 ≤ η1
    have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1.le
    nlinarith
  have hηh0 : ∀ h : ℕ, 0 ≤ ct.η h := fun h => by
    show 0 ≤ χ ^ (2 * h) * η1
    positivity
  have hXrn : 0 ≤ ct.Xr := by rw [hXr]; exact hX0.le
  have hR : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (hηh h)
  have hG : ∀ h : ℕ, (ct.G h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hηh h, hηh0 h])
  have hQ : (ct.Q : ℝ) ≤ X ^ (0.9 : ℝ) := by
    show ((b ^ Aex ν : ℕ) : ℝ) ≤ X ^ (0.9 : ℝ)
    push_cast
    apply claim_high_bands_deleted_rpow_nat b (by omega)
    exact Nat.floor_le (by positivity)
  have hE1 : X ^ (e1 + η1) ≤ X ^ (0.91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 he1le
  have hE2 : X ^ ((0.9 : ℝ) + η1) ≤ X ^ (0.91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 he2le
  -- the displacement
  have hS1 : |((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ)| ≤ Hmax * (2 * X ^ (0.91 : ℝ)) := by
    push_cast
    calc _ ≤ ∑ h : Fin ct.H, |(ct.q h M : ℝ) * (u h : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h : Fin ct.H, 2 * X ^ (0.91 : ℝ) := by
          refine Finset.sum_le_sum fun h _ => ?_
          have hu' : (u h : ℝ) ≤ X ^ η1 := by
            have := (Fintype.mem_piFinset.1 hu) h
            exact (Nat.cast_le.2 (Finset.mem_range.1 this).le).trans (hR h)
          have hq0 : (0 : ℝ) ≤ ct.q h M := by
            show (0 : ℝ) ≤ (((b : ℤ) ^ ((bands ν).a h) * (M : ℤ) : ℤ) : ℝ)
            push_cast; positivity
          rw [abs_of_nonneg (mul_nonneg hq0 (Nat.cast_nonneg _))]
          calc (ct.q h M : ℝ) * u h ≤ 2 * X ^ e1 * X ^ η1 :=
                mul_le_mul (hq h) hu' (Nat.cast_nonneg _) (by positivity)
            _ = 2 * X ^ (e1 + η1) := by rw [mul_assoc, ← Real.rpow_add hX0]
            _ ≤ 2 * X ^ (0.91 : ℝ) := by linarith
      _ = ct.H * (2 * X ^ (0.91 : ℝ)) := by simp
      _ ≤ Hmax * (2 * X ^ (0.91 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hH
  have hS2 : |((∑ i : Fin N, (if ω i then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ)|
      ≤ Nmax * (2 * X ^ (0.91 : ℝ)) := by
    push_cast
    calc _ ≤ ∑ i : Fin N, |(if ω i then (ct.q (s.band i) M : ℝ) * ((t i : ℝ) - t' i) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, 2 * X ^ (0.91 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · have hti : (t i : ℝ) ≤ X ^ η1 :=
              (Nat.cast_le.2 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht) i)).le).trans (hG _)
            have hti' : (t' i : ℝ) ≤ X ^ η1 :=
              (Nat.cast_le.2 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht') i)).le).trans (hG _)
            have hd' : |(t i : ℝ) - t' i| ≤ X ^ η1 := by
              rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (t i),
                Nat.cast_nonneg (α := ℝ) (t' i)]
            have hq0 : (0 : ℝ) ≤ ct.q (s.band i) M := by
              show (0 : ℝ) ≤ (((b : ℤ) ^ ((bands ν).a (s.band i)) * (M : ℤ) : ℤ) : ℝ)
              push_cast; positivity
            rw [abs_mul, abs_of_nonneg hq0]
            calc (ct.q (s.band i) M : ℝ) * |(t i : ℝ) - t' i| ≤ 2 * X ^ e1 * X ^ η1 :=
                  mul_le_mul (hq _) hd' (abs_nonneg _) (by positivity)
              _ = 2 * X ^ (e1 + η1) := by rw [mul_assoc, ← Real.rpow_add hX0]
              _ ≤ 2 * X ^ (0.91 : ℝ) := by linarith
          · simp; positivity
      _ = N * (2 * X ^ (0.91 : ℝ)) := by simp
      _ ≤ Nmax * (2 * X ^ (0.91 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hN
  have hS3 : |(((ct.Q : ℤ) * (y : ℤ) : ℤ) : ℝ)| ≤ X ^ (0.91 : ℝ) := by
    push_cast
    rw [abs_of_nonneg (by positivity)]
    have hy' : (y : ℝ) ≤ X ^ η1 := (Nat.cast_le.2 hy.le).trans (hR _)
    calc (ct.Q : ℝ) * y ≤ X ^ (0.9 : ℝ) * X ^ η1 :=
          mul_le_mul hQ hy' (Nat.cast_nonneg _) (by positivity)
      _ = X ^ ((0.9 : ℝ) + η1) := by rw [Real.rpow_add hX0]
      _ ≤ _ := hE2
  -- the position
  set n : ℤ := ct.zc s x M u t t' ω + (ct.Q : ℤ) * y with hn
  have hnx : |(n : ℝ) - x| ≤ K * X ^ (0.91 : ℝ) := by
    have e : (n : ℝ) - x = ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ) +
        ((∑ i : Fin N, (if ω i then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ) +
        (((ct.Q : ℤ) * (y : ℤ) : ℤ) : ℝ) := by
      rw [hn]; unfold Ctx.zc; push_cast; ring
    rw [e]
    calc _ ≤ |((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ)| +
          |((∑ i : Fin N, (if ω i then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ)| +
          |(((ct.Q : ℤ) * (y : ℤ) : ℤ) : ℝ)| := abs_add_three _ _ _
      _ ≤ Hmax * (2 * X ^ (0.91 : ℝ)) + Nmax * (2 * X ^ (0.91 : ℝ)) + X ^ (0.91 : ℝ) := by
          linarith
      _ = K * X ^ (0.91 : ℝ) := by rw [hK]; ring
  have hsmall : K * X ^ (0.91 : ℝ) ≤ X / 2 := by
    have h1 := hνa ν hνa'
    have hsplit : X = X ^ (0.91 : ℝ) * X ^ (0.09 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have h91 : 0 ≤ X ^ (0.91 : ℝ) := by positivity
    have : K * X ^ (0.91 : ℝ) * 2 ≤ X ^ (0.91 : ℝ) * X ^ (0.09 : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 h91]
    rw [← hsplit] at this
    linarith
  have hxr : (ct.Xn : ℝ) = X := by show ((b ^ ν : ℕ) : ℝ) = X; push_cast; rfl
  have hx1 : X ≤ (x : ℝ) := by
    have := (Finset.mem_Ico.1 hx).1
    rw [← hxr]; exact_mod_cast this
  have hx2 : (x : ℝ) < 2 * X := by
    have := (Finset.mem_Ico.1 hx).2
    rw [← hxr]; exact_mod_cast this
  have hn1 : X / 2 ≤ (n : ℝ) := by
    have := (abs_le.1 hnx).1; linarith
  have hn2 : (n : ℝ) ≤ 4 * X := by
    have := (abs_le.1 hnx).2; linarith
  exact hnx.trans hsmall


set_option maxHeartbeats 2000000 in
/-- **`HFinishMC` PROVED** (`η = 1/2`). -/
theorem hFinishMCQd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ) (q : ℕ) :
    HFinishMCQd b d γ q := by
  intro mm E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := zRangeMCQd_holds b hb d hd mm E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1a hη1b
  refine ⟨χ0, hχ0, fun χ hχa hχb => ?_⟩
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands hCPM Nmax
  obtain ⟨νR, hR⟩ := G χ hχa hχb P hPd hlead CP hCP ν1 bands hbands Nmax
  dsimp (config := { zeta := false }) only [withCP] at hR hCPM ⊢
  set pr : Prm := ⟨mm, E, a0, k, CP, η1, χ⟩ with hpr
  have hd1 : 1 ≤ P.natDegree := by omega
  obtain ⟨r0, hr0⟩ := claim_high_bands_deleted_P_nonneg P hd1 hlead
  obtain ⟨νs, hνs⟩ := tend_pow b hb (1 / 2) (by norm_num) (4 + |r0|)
  refine ⟨max νR νs, fun ν hν => ?_⟩
  have hνR : νR ≤ ν := le_trans (le_max_left _ _) hν
  have hνs' : νs ≤ ν := le_trans (le_max_right _ _) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro Rp m ρ hFam ε N hN ms _ hsINT
  obtain ⟨hm1, hm2, _, hρb⟩ := hFam
  apply le_of_eq
  have hbct : 2 ≤ ct.b := hb
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hX0 : 0 < X := by linarith
  have hsq : X = X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hX0]; norm_num
  have hs4 := hνs ν hνs'
  have hsqrt0 : 0 ≤ X ^ (1 / 2 : ℝ) := by positivity
  have hρ4 : X ^ (1 / 2 : ℝ) ≤ X / 4 := by nlinarith [abs_nonneg r0]
  have hr4 : r0 ≤ X / 4 := by nlinarith [le_abs_self r0, abs_nonneg r0]
  -- the label arguments at a sample position
  have hlab : ∀ z : ℤ, X / 2 ≤ (z : ℝ) → (z : ℝ) ≤ 5 * X / 2 → ∀ ι,
      0 ≤ ct.P.eval ((m : ℤ) * z + ρ ι) ∧
        ct.P.eval ((m : ℤ) * z + ρ ι) < (ct.b : ℤ) ^ (ct.d * ct.ν + ct.pr.CP) := by
    intro z hz1 hz2 ι
    have hmr1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hmr2 : (m : ℝ) + 1 ≤ b := by exact_mod_cast hm2
    have hρι : |(ρ ι : ℝ)| ≤ X / 4 := by
      have := hρb ι
      rw [Int.cast_abs] at this
      exact this.trans hρ4
    set n : ℤ := (m : ℤ) * z + ρ ι with hn
    have hnr : (n : ℝ) = (m : ℝ) * z + ρ ι := by rw [hn]; push_cast; ring
    have hn1 : X / 4 ≤ (n : ℝ) := by
      have := (abs_le.1 hρι).1
      nlinarith
    have hn2 : (n : ℝ) ≤ 4 * ((b : ℝ) * X) := by
      have := (abs_le.1 hρι).2
      nlinarith
    have hn0 : 0 ≤ n := by
      have : (0 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hn4 : n ≤ 4 * (b : ℤ) ^ (ν + 1) := by
      have : (n : ℝ) ≤ ((4 * (b : ℤ) ^ (ν + 1) : ℤ) : ℝ) := by
        push_cast; rw [pow_succ]; rw [hX] at hn2; linarith
      exact_mod_cast this
    refine ⟨hr0 n (by linarith), ?_⟩
    have := hCPM ν n hn0 hn4
    exact lt_of_le_of_lt (le_abs_self _) this
  unfold MQH.PhiHQ MCQ.termQ
  rw [show (2 * (ct.Xn : ℤ)) = ((2 * ct.Xn : ℕ) : ℤ) by push_cast; ring,
    claim_high_bands_deleted_Ico_cast]
  apply Finset.sum_congr rfl; intro x hx'
  have hx : (x : ℤ) ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn) := by
    rw [Finset.mem_Ico] at hx' ⊢
    exact ⟨by exact_mod_cast hx'.1, by push_cast at hx'; exact_mod_cast hx'.2⟩
  have hxr : (ct.Xn : ℝ) = X := by show ((b ^ ν : ℕ) : ℝ) = X; push_cast; rfl
  have hx1 : X ≤ ((x : ℤ) : ℝ) := by
    have := (Finset.mem_Ico.1 hx).1
    rw [← hxr]; exact_mod_cast this
  have hx2 : ((x : ℤ) : ℝ) < 2 * X := by
    have := (Finset.mem_Ico.1 hx).2
    rw [← hxr]; exact_mod_cast this
  apply Finset.sum_congr rfl; intro M hM
  apply Finset.sum_congr rfl; intro u hu
  apply Finset.sum_congr rfl; intro t ht
  apply Finset.sum_congr rfl; intro t' ht'
  have hlaw : MQH.lawKQ ct m ρ ms N x M u t t' = MCQ.lawWQ ct m ρ ms x M u t t' := by
    unfold MQH.lawKQ MCQ.lawWQ
    exact congrArg (HMul.hMul _) (Finset.prod_congr rfl fun i _ => if_pos i.2)
  have hT : claim_high_bands_deleted_T ct ct.H u = {u} := by
    rw [claim_high_bands_deleted_T_eq ct ct.H u hu]
    rw [show (fun h : Fin ct.H => if (h : ℕ) < ct.H then ({u h} : Finset ℕ) else Finset.range (ct.R h))
        = fun h => {u h} from funext fun h => if_pos h.2]
    exact Fintype.piFinset_singleton u
  have hPc : claim_high_bands_deleted_Pc ct ct.H = 1 := by
    unfold claim_high_bands_deleted_Pc
    exact Finset.prod_eq_one fun h _ => if_neg (by have := h.2; omega)
  have hω : (Finset.univ.filter fun ω : Fin N → Bool => ∀ i : Fin N, N ≤ (i : ℕ) → ω i = false)
      = Finset.univ := Finset.filter_true_of_mem fun ω _ i hi => absurd i.2 (by omega)
  have hinner : MC.innerP ct m ρ ms N N ct.H ε γ Rp x M u t t' =
      ((ct.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range ct.Y,
        ∏ ω : Fin N → Bool, H4.cpow ω
          (MC.flowFam ct m ρ ε γ Rp (ct.zc ms.s x M u t t' ω + (ct.Q : ℤ) * y)) := by
    rw [MC.innerP_eq, hT, Finset.sum_singleton, hPc, one_mul]
    unfold MC.SP
    rw [hω]
    push_cast
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun y hy => Finset.prod_congr rfl fun ω _ => ?_)
    have hr := hR ν hνR N hN ms.s x hx M hM u hu t ht t' ht' ω y (Finset.mem_range.1 hy)
    set z : ℤ := ct.zc ms.s x M u t t' ω + (ct.Q : ℤ) * y with hz
    have hz1 : X / 2 ≤ (z : ℝ) := by have := (abs_le.1 hr).1; linarith
    have hz2 : (z : ℝ) ≤ 5 * X / 2 := by have := (abs_le.1 hr).2; linarith
    have hz0 : 0 ≤ z := by
      have : (0 : ℝ) ≤ z := by linarith
      exact_mod_cast this
    rw [MC.FdP_full ct m ρ hbct ms ω ε γ Rp z hz0 (fun ι => (hsINT.2.2 ω ι).1)
      (fun ι => (hsINT.2.2 ω ι).2) (hlab z hz1 hz2)]
  rw [hlaw, hinner]
  rfl


/-- **`HFinishMCQ` PROVED.** -/
theorem hFinishMCQ_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) : HFinishMCQ b γ q :=
  hFinishMCQd_holds b hb 2 rfl γ q


/-! ### `HCauchyMCQ` (port of `IntMCHighD`; the `(x, M)` mass is the proved `massQU_holds`) -/

namespace MQH

open H4P.HL.UR.DC.IntMC.MC

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

theorem lawKQ_zero {N : ℕ} (ms : MSched ct.H N q) (k : Fin N)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (h : ¬(t k = 0 ∧ t' k = 0)) :
    lawKQ ct m ρ ms k x M u t t' = 0 := by
  unfold lawKQ
  rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [if_neg (lt_irrefl _), if_neg h]), mul_zero]

theorem lawKQ_succ {N : ℕ} (ms : MSched ct.H N q)
    (hOK : ct.SchedOK ms.s) (hsort : ∀ i j : Fin N, i ≤ j → ms.s.band i ≤ ms.s.band j) (k : Fin N)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ht : t k = 0) (ht' : t' k = 0)
    (a b : ℕ) :
    lawKQ ct m ρ ms ((k : ℕ) + 1) x M u (Function.update t k a) (Function.update t' k b) =
      lawKQ ct m ρ ms k x M u t t' * DP ct m ρ ms k x M u t t' a * DP ct m ρ ms k x M u t t' b := by
  unfold lawKQ DP
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  rw [if_pos (Nat.lt_succ_self _), if_neg (lt_irrefl _), if_pos ⟨ht, ht'⟩,
    Function.update_self, Function.update_self,
    claim_high_bands_deleted_cornerPos_update ct ms.s k k
      (claim_high_bands_deleted_corner_ne ct ms.s hOK hsort k k le_rfl) x M u t t' a b]
  have hrest : ∏ i ∈ Finset.univ.erase k, (if (i : ℕ) < (k : ℕ) + 1 then
        (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u (Function.update t k a) (Function.update t' k b) i)
            (Function.update t k a i) *
        (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u (Function.update t k a) (Function.update t' k b) i)
            (Function.update t' k b i)
      else if Function.update t k a i = 0 ∧ Function.update t' k b i = 0 then 1 else 0)
      = ∏ i ∈ Finset.univ.erase k, (if (i : ℕ) < (k : ℕ) then
        (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u t t' i) (t i) *
        (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u t t' i) (t' i)
      else if t i = 0 ∧ t' i = 0 then 1 else 0) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ k := Finset.ne_of_mem_erase hi
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
    by_cases hlt : (i : ℕ) < k
    · rw [if_pos (by omega), if_pos hlt,
        claim_high_bands_deleted_cornerPos_update ct ms.s i k
          (claim_high_bands_deleted_corner_ne ct ms.s hOK hsort i k (Fin.le_def.2 hlt.le))
          x M u t t' a b]
    · have : ¬ ((i : ℕ) < (k : ℕ) + 1) := by
        have : (i : ℕ) ≠ k := fun h => hne (Fin.ext h)
        omega
      rw [if_neg this, if_neg hlt]
  rw [hrest]
  ring

theorem reindexQ (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (ms : MSched ct.H N q)
    (hOK : ct.SchedOK ms.s) (hsort : ∀ i j : Fin N, i ≤ j → ms.s.band i ≤ ms.s.band j) (k : Fin N)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (F : (Fin N → ℕ) → (Fin N → ℕ) → ℝ) :
    ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKQ ct m ρ ms ((k : ℕ) + 1) x M u t t' * F t t' =
      ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKQ ct m ρ ms k x M u t t' *
        ∑ a ∈ Finset.range (ct.G (ms.s.band k)), ∑ b ∈ Finset.range (ct.G (ms.s.band k)),
          DP ct m ρ ms k x M u t t' a * DP ct m ρ ms k x M u t t' b *
            F (Function.update t k a) (Function.update t' k b) := by
  set S : Fin N → Finset ℕ := fun i => Finset.range (ct.G (ms.s.band i)) with hS
  have htb : ct.tbox ms.s = Fintype.piFinset S := rfl
  set S0 := Function.update S k {0} with hS0
  have hmem0 : ∀ t ∈ Fintype.piFinset S0, t k = 0 := by
    intro t ht
    have := (Fintype.mem_piFinset.1 ht) k
    simpa [hS0] using this
  have h0S : (0 : ℕ) ∈ S k := by
    simp only [hS, Finset.mem_range]; exact hG _
  have hSk : S k = Finset.range (ct.G (ms.s.band k)) := rfl
  rw [htb, ← hSk]
  have hLHS : ∑ t ∈ Fintype.piFinset S, ∑ t' ∈ Fintype.piFinset S,
        lawKQ ct m ρ ms ((k : ℕ) + 1) x M u t t' * F t t'
      = ∑ t0 ∈ Fintype.piFinset S0, ∑ a ∈ S k, ∑ t0' ∈ Fintype.piFinset S0, ∑ b ∈ S k,
            lawKQ ct m ρ ms k x M u t0 t0' * DP ct m ρ ms k x M u t0 t0' a *
              DP ct m ρ ms k x M u t0 t0' b *
                F (Function.update t0 k a) (Function.update t0' k b) := by
    rw [claim_high_bands_deleted_decomp S k]
    refine Finset.sum_congr rfl fun t0 ht0 => Finset.sum_congr rfl fun a _ => ?_
    rw [claim_high_bands_deleted_decomp S k]
    refine Finset.sum_congr rfl fun t0' ht0' => Finset.sum_congr rfl fun b _ => ?_
    rw [lawKQ_succ ct m ρ ms hOK hsort k x M u t0 t0' (hmem0 t0 ht0) (hmem0 t0' ht0') a b]
  have hRHS : ∑ t ∈ Fintype.piFinset S, ∑ t' ∈ Fintype.piFinset S,
        lawKQ ct m ρ ms k x M u t t' * ∑ a ∈ S k, ∑ b ∈ S k,
          DP ct m ρ ms k x M u t t' a * DP ct m ρ ms k x M u t t' b *
            F (Function.update t k a) (Function.update t' k b)
      = ∑ t0 ∈ Fintype.piFinset S0, ∑ t0' ∈ Fintype.piFinset S0,
          lawKQ ct m ρ ms k x M u t0 t0' * ∑ a ∈ S k, ∑ b ∈ S k,
            DP ct m ρ ms k x M u t0 t0' a * DP ct m ρ ms k x M u t0 t0' b *
                F (Function.update t0 k a) (Function.update t0' k b) := by
    rw [claim_high_bands_deleted_decomp S k]
    refine Finset.sum_congr rfl fun t0 ht0 => ?_
    have ht0k := hmem0 t0 ht0
    rw [Finset.sum_eq_single (0 : ℕ)]
    · rw [Function.update_eq_self_iff.2 ht0k.symm, claim_high_bands_deleted_decomp S k]
      refine Finset.sum_congr rfl fun t0' ht0' => ?_
      have ht0k' := hmem0 t0' ht0'
      rw [Finset.sum_eq_single (0 : ℕ)]
      · rw [Function.update_eq_self_iff.2 ht0k'.symm]
      · intro b' _ hb'
        rw [lawKQ_zero ct m ρ ms k x M u _ _ (by simp [Function.update_self, hb']), zero_mul]
      · intro h; exact absurd h0S h
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun t' _ => ?_
      rw [lawKQ_zero ct m ρ ms k x M u _ _ (by simp [Function.update_self, ha']), zero_mul]
    · intro h; exact absurd h0S h
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun t0 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t0' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem lawKQ0 {N : ℕ} (ms : MSched ct.H N q) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    lawKQ ct m ρ ms 0 x M u t t' =
      C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * (if t = 0 ∧ t' = 0 then 1 else 0) := by
  unfold lawKQ
  simp only [Nat.not_lt_zero, if_false]
  rw [Fintype.prod_boole]
  congr 2
  simp [funext_iff, forall_and]

theorem mass0Q (hR : ∀ h, 1 ≤ ct.R h) (hG : ∀ h, 1 ≤ ct.G h)
    {N : ℕ} (ms : MSched ct.H N q) (x : ℤ) (M : ℕ) :
    ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
      lawKQ ct m ρ ms 0 x M u t t' = C2.jw ct x M := by
  have h0t : (0 : Fin N → ℕ) ∈ ct.tbox ms.s := by
    unfold Ctx.tbox; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  have hRne : (∏ h : Fin ct.H, (ct.R h : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun h _ => by have := hR h; positivity
  simp only [lawKQ0]
  have hts : ∀ c : ℝ, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
      c * (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) = c := by
    intro c
    rw [Finset.sum_eq_single (0 : Fin N → ℕ)]
    · rw [Finset.sum_eq_single (0 : Fin N → ℕ)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd h0t h
    · intro b _ hb
      exact Finset.sum_eq_zero fun t' _ => by simp [hb]
    · intro h; exact absurd h0t h
  rw [Finset.sum_congr rfl fun u _ => hts _, Finset.sum_const, nsmul_eq_mul,
    claim_high_bands_deleted_card_ubox, Finset.prod_inv_distrib]
  field_simp

theorem massStageQ (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (ms : MSched ct.H N q) (hOK : ct.SchedOK ms.s)
    (hsort : ∀ i j : Fin N, i ≤ j → ms.s.band i ≤ ms.s.band j) (x : ℤ) (M : ℕ) :
    ∀ k ≤ N, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
      lawKQ ct m ρ ms k x M u t t' = C2.jw ct x M := by
  intro k
  induction k with
  | zero => intro _; exact mass0Q ct m ρ hR hG ms x M
  | succ k ih =>
    intro hk
    rw [← ih (by omega)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
          lawKQ ct m ρ ms (k + 1) x M u t t' * 1 =
        ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKQ ct m ρ ms k x M u t t' *
          ∑ a ∈ Finset.range (ct.G (ms.s.band ⟨k, by omega⟩)),
            ∑ b ∈ Finset.range (ct.G (ms.s.band ⟨k, by omega⟩)),
              DP ct m ρ ms ⟨k, by omega⟩ x M u t t' a *
                DP ct m ρ ms ⟨k, by omega⟩ x M u t t' b * 1 :=
      reindexQ ct m ρ hG ms hOK hsort ⟨k, by omega⟩ x M u (fun _ _ => 1)
    simp only [mul_one] at e
    rw [e]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    rw [← Finset.sum_mul_sum, DP_sum ct m ρ hG, mul_one, mul_one]

theorem massLeQ (hR : ∀ h, 1 ≤ ct.R h) (hG : ∀ h, 1 ≤ ct.G h)
    (hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M ≤ 2) {N : ℕ}
    (ms : MSched ct.H N q) (hOK : ct.SchedOK ms.s)
    (hsort : ∀ i j : Fin N, i ≤ j → ms.s.band i ≤ ms.s.band j) (k : ℕ) (hk : k ≤ N) :
    ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKQ ct m ρ ms k x M u t t' ≤ 2 := by
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ =>
    massStageQ ct m ρ hR hG ms hOK hsort x M k hk]
  rw [show (2 * (ct.Xn : ℤ)) = ((2 * ct.Xn : ℕ) : ℤ) by push_cast; ring,
    claim_high_bands_deleted_Ico_cast]
  refine le_trans ?_ hjw
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
    Finset.sum_nonneg fun M _ => C2.jw_nonneg ct _ M
  intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega

theorem cauchySumQ (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y) {N : ℕ} (ms : MSched ct.H N q) (hOK : ct.SchedOK ms.s)
    (hsort : ∀ i j : Fin N, i ≤ j → ms.s.band i ≤ ms.s.band j) (k : Fin N)
    (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X])
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (hu : u ∈ ct.ubox) :
    ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKQ ct m ρ ms k x M u t t' *
        ‖innerP ct m ρ ms k k (ms.s.band k) ε γ Rp x M u t t'‖ ^ 2
      ≤ ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKQ ct m ρ ms ((k : ℕ) + 1) x M u t t' *
          ‖innerP ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp x M u t t'‖
        + (∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKQ ct m ρ ms k x M u t t') *
          (16 * (ct.G (ms.s.band k) : ℝ) / ct.R (ms.s.band k)) := by
  rw [reindexQ ct m ρ hG ms hOK hsort k x M u
    (fun t t' => ‖innerP ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp x M u t t'‖),
    Finset.sum_mul]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (cauchyPointP ct m ρ hR hG hY ms hOK hsort k ε γ Rp x M u hu t t')
    (lawKQ_nonneg ct m ρ ms k x M u t t')

/-- the Cauchy step for the family stage quantity at one scale. -/
theorem cauchyCtQ (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y)
    (hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M ≤ 2) {N : ℕ}
    (ms : MSched ct.H N q) (hOK : ct.SchedOK ms.s)
    (hsort : ∀ i j : Fin N, i ≤ j → ms.s.band i ≤ ms.s.band j)
    (k : Fin N) (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) :
    PhiHQ ct m ρ ms k k (ms.s.band k) ε γ Rp ^ 2 ≤
      2 * (PhiHQ ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp +
        2 * (16 * (ct.G (ms.s.band k) : ℝ) / ct.R (ms.s.band k))) := by
  set E : ℝ := 16 * (ct.G (ms.s.band k) : ℝ) / ct.R (ms.s.band k) with hE
  have hE0 : 0 ≤ E := by positivity
  set W := ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKQ ct m ρ ms k x M u t t' with hW
  have hW2 : W ≤ 2 := massLeQ ct m ρ hR hG hjw ms hOK hsort k k.2.le
  set Q := ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKQ ct m ρ ms k x M u t t' *
        ‖innerP ct m ρ ms k k (ms.s.band k) ε γ Rp x M u t t'‖ ^ 2 with hQdef
  have hQ0 : 0 ≤ Q :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
        mul_nonneg (lawKQ_nonneg ct m ρ ms k x M u t t') (sq_nonneg _)
  have hQ : Q ≤ PhiHQ ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp + W * E := by
    have h1 : Q ≤ ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox,
        (∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
          lawKQ ct m ρ ms ((k : ℕ) + 1) x M u t t' *
            ‖innerP ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp x M u t t'‖
        + (∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKQ ct m ρ ms k x M u t t') * E) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u hu =>
        cauchySumQ ct m ρ hR hG hY ms hOK hsort k ε γ Rp x M u hu
    refine h1.trans (le_of_eq ?_)
    rw [hW]
    unfold PhiHQ
    simp only [Finset.sum_add_distrib, Finset.sum_mul]
  have hCS : PhiHQ ct m ρ ms k k (ms.s.band k) ε γ Rp ^ 2 ≤ W * Q := by
    unfold PhiHQ
    rw [hW, hQdef, claim_high_bands_deleted_flat, claim_high_bands_deleted_flat,
      claim_high_bands_deleted_flat]
    exact claim_high_bands_deleted_wcs _ _ _ fun p _ =>
      lawKQ_nonneg ct m ρ ms k _ _ _ _ _
  have hP1 := PhiHQ_nonneg ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp
  calc _ ≤ W * Q := hCS
    _ ≤ 2 * (PhiHQ ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp + W * E) :=
        mul_le_mul hW2 hQ hQ0 (by norm_num)
    _ ≤ 2 * (PhiHQ ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp + 2 * E) := by
        nlinarith [mul_le_mul_of_nonneg_right hW2 hE0]


end MQH

/-- `HCauchyMCQ` with a degree variable (`d = 2`). -/
def HCauchyMCQd (b d : ℕ) (γ : ℝ) (q : ℕ) : Prop :=
  RegimeQU d (fun pr => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ C : ℝ, 1 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s → MC.INTP (cts ν) ms → ∀ k < N,
          MQH.PhiHQ (cts ν) m ρ ms k k (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp ^ 2
            ≤ C * MQH.PhiHQ (cts ν) m ρ ms (k + 1) k
                (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp
              + C * ((b : ℝ) ^ ν) ^ (-c)))

set_option maxHeartbeats 2000000 in
/-- **`HCauchyMC` from `MassMC`** (PROVED): port of `hCauchyU_holds`, with the `S⁺` mass in
place of `claim_mass` and `η` the offset exponent of `MassMC`. -/
theorem hCauchyMCQd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ) (q : ℕ) :
    HCauchyMCQd b d γ q := by
  subst hd
  have H := regimeQU_and (massQU_holds b hb) (hRatioQUd_holds b hb 2 rfl)
  intro mm E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := H mm E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H2⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H2 η1 hη1a hη1b
  refine ⟨χ0, hχ0, fun χ hχa hχb => ?_⟩
  obtain ⟨⟨cM, hcM, hMa'⟩, ⟨cr, hcr, hRa⟩⟩ := G χ hχa hχb
  intro Nmax
  refine ⟨cr, hcr, 1, one_pos, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands _hCPM
  obtain ⟨CM, _, νM, hMν⟩ := hMa' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cr, hCr, νR, hRν⟩ := hRa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, hL⟩ := claim_high_bands_deleted_small b hb CM cM hcM
  dsimp (config := { zeta := false }) only [withCP] at hMν hRν ⊢
  set pr : Prm := ⟨mm, E, a0, k, CP, η1, χ⟩ with hpr
  refine ⟨2 + 64 * Cr, by linarith, max νM (max νR νL), fun ν hν => ?_⟩
  have hνM : νM ≤ ν := le_trans (le_max_left _ _) hν
  have hνR : νR ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro Rp m ρ hFam ε N hN ms hsOK hsINT k hk
  have hb1 : 1 ≤ ct.b := by show 1 ≤ b; omega
  have hη : 0 ≤ ct.pr.η1 := hη1a.le
  have hR := claim_high_bands_deleted_R_one_le ct hb1 hη
  have hG := claim_high_bands_deleted_G_one_le' ct hb1 hη
  have hY : 1 ≤ ct.Y := claim_high_bands_deleted_R_one_le ct hb1 hη _
  have hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M ≤ 2 := by
    have hm := (hMν ν hνM).1
    have := (abs_le.1 hm).2
    have h3 := hL ν hνL
    linarith
  have hrat := hRν ν hνR (ms.s.band ⟨k, hk⟩) (ms.s.band ⟨k, hk⟩).2
  have hstep := MQH.cauchyCtQ ct m ρ hR hG hY hjw ms hsOK hsINT.1 ⟨k, hk⟩ ε γ Rp
  have hhc : claim_high_bands_deleted_hc ct ms.s k = (ms.s.band ⟨k, hk⟩ : ℕ) := by
    unfold claim_high_bands_deleted_hc; rw [dif_pos hk]
  rw [hhc]
  have hXc : 0 ≤ ((b : ℝ) ^ ν) ^ (-cr) := Real.rpow_nonneg (by positivity) _
  have hP1 := MQH.PhiHQ_nonneg ct m ρ ms (k + 1) k (ms.s.band ⟨k, hk⟩) ε γ Rp
  have hE : 16 * (ct.G (ms.s.band ⟨k, hk⟩) : ℝ) / ct.R (ms.s.band ⟨k, hk⟩)
      ≤ 16 * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrat (by norm_num)
  refine hstep.trans ?_
  nlinarith [mul_nonneg hCr hP1, mul_nonneg hCr hXc]


/-- **`HCauchyMCQ` PROVED.** -/
theorem hCauchyMCQ_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) : HCauchyMCQ b γ q :=
  hCauchyMCQd_holds b hb 2 rfl γ q

/-- **`HighMCQ` from the one remaining d = 2 §6 node `HCancelMCQ`** (PROVED). -/
theorem highMCQ_of_cancel (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) (hNU : HCancelMCQ b γ q) :
    HighMCQ b γ D q :=
  highMCQ_of_parts b hb γ D q (hSchedMCQ_holds b hb q) (hStartMonoMCQ_holds b (by omega) γ q)
    (hCauchyMCQ_holds b hb γ q) hNU (hFinishMCQ_holds b hb γ q)

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.highMCQ_of_parts
#print axioms H4P.HL.UR.DC.IntMCQD2.hStartMonoMCQ_holds
#print axioms H4P.HL.UR.DC.IntMCQD2.hSchedMCQ_holds
#print axioms H4P.HL.UR.DC.IntMCQD2.hFinishMCQ_holds
#print axioms H4P.HL.UR.DC.IntMCQD2.hCauchyMCQ_holds
#print axioms H4P.HL.UR.DC.IntMCQD2.highMCQ_of_cancel
