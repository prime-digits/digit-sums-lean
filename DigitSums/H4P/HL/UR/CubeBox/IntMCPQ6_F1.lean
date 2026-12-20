import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ6_Easy
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq9F1

/-!
# App. G, `d = 2` pairs (IntMCPQ6): the single test T1 at every corner (`F1`)

Port of `IntMCPD_Eq9F1` (`d ≥ 3`) to the `d = 2` pair family. T1 at a corner `(ω, i, ι)` is an event
of `(k₁, k₂, z_ω)` alone (one offset): the base event `BEv … 0 n v i ι ι` at `z_ω`.

* `PMCQ9.smassQ_anti`, **`PMCQ9.undoQ`**: an event of `z_ω` has family failing mass at most the
  PUBLIC `claimPQ_eq9_tmass` of the event at `z₀` plus `(Σ Q2.jw) · Σ_i G_i/R_i` (generic
  `claimP_eq9_undo_core` with the label draw laws; `jwPPQ = Q2.jw`, `IntMCPQ2_Law`);
* **`eq9_baseTMCPQ`**: the public pair `tmass` of the base event `BEv` (any offsets) is
  `≤ C X^{-θ}` (public `transferQU_holds` + `PMCQ9.countSQ` / `countDQ`), `θ` before `P`;
* `PMCQ9.t1Q_of_bev`; **`eq9F1MCPQ : Eq9BndMCPQ b u q PMCQ9.F1`** (mass `massPQU_holds`,
  `G/R ≤ 2 X^{-θ_Y/2}`; saving `min θ_b (θ_Y/2)`, `ℓ₁ = 10⁻⁵`, offset exponent `η = 1`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

namespace PMCQ9

theorem smassQ_anti (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
    (Q Q' : ℤ → ℕ → ℕ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ x M k1 k2 u t t', Q' x M k1 k2 u t t' → Q x M k1 k2 u t t') :
    smass pc ρ s Q ≤ smass pc ρ s Q' := by
  unfold smass
  refine sum_le_sum fun k1 _ => sum_le_sum fun k2 _ => sum_le_sum fun x _ =>
    sum_le_sum fun M _ => sum_le_sum fun u _ => sum_le_sum fun t _ => sum_le_sum fun t' _ => ?_
  by_cases hq : Q' x M k1 k2 u t t'
  · rw [if_pos (h _ _ _ _ _ _ _ hq), if_pos hq]
  · rw [if_neg hq]
    split_ifs
    · exact PMCQ.lawWPPQ_nonneg pc ρ s _ _ _ _ _ _ _
    · exact le_rfl

/-- **PROVED: undoing the path shifts** (`d = 2` pair family, public `tmass`). -/
theorem undoQ (pc : PCtx) (hd2 : pc.P.natDegree = 2) (hK : 1 ≤ pc.K) {q : ℕ}
    (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
    (hs : PMC.SchedOKPP pc s) (ω : Fin N → Bool) (E : ℕ → ℕ → ℤ → Prop) :
    smass pc ρ s (fun x M k1 k2 u t t' => E k1 k2 (pc.base.zc s.toSched x M u t t' ω)) ≤
      claimPQ_eq9_tmass pc E +
      (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2) *
        ∑ i : Fin N, (pc.base.G (s.band i) : ℝ) / pc.base.R (s.band i) := by
  have hs' : pc.base.SchedOK s.toSched := hs
  unfold smass claimPQ_eq9_tmass
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k1 hk1 => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k2 hk2 => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun M _ => ?_
  have hk1' : k1 ≠ 0 := by
    have : pc.K ≤ k1 := (Finset.mem_Ico.1 hk1).1
    omega
  have hk2' : k2 ≠ 0 := by
    have : pc.K ≤ k2 := (Finset.mem_Ico.1 hk2).1
    omega
  refine (claimP_eq9_undo_core pc.base s.toSched hs' ω (E k1 k2) x M
    (PMCQ.jwPPQ pc ρ x M k1 k2) (PMCQ.jwPPQ_nonneg pc ρ _ _ _ _)
    (fun i => (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw)
    (fun i hb M p c t => Ctx.dlaw_nonneg _ _ _ _ _ _)
    (fun i hb M p c => labC_dl1 pc ρ _ _ hb M p c)).trans (le_of_eq ?_)
  rw [jwPPQ_eq_jw pc hd2 ρ (x : ℤ) M k1 k2 hk1' hk2']
  rfl

/-- the base event `(0, n, v, i, ι, ι)` at `z_ω` is the single test T1. -/
theorem t1Q_of_bev (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
    (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) (i : Bool) (ι : Fin q → Bool)
    (h : PMC9.BEv pc ρ 0 n v i ι ι k1 k2 (pc.base.zc s.toSched x M u t t' ω)) :
    T1 pc ρ s x M k1 k2 u t t' n v ω i ι := by
  unfold PMC9.BEv PMC9.fPair at h
  simp only [eval_add, eval_mul, eval_C, zero_mul, zero_add] at h
  unfold T1 aPP
  rw [labPC_P]
  push_cast at h ⊢
  exact h

end PMCQ9

set_option maxHeartbeats 4000000 in
/-- **PROVED: the base estimate in public-`tmass` form, any offsets** (`d = 2`). -/
theorem eq9_baseTMCPQ (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (u : ℝ) (hu : 0 < u) :
    PRegimeQU 2 (fun pp => ∃ θ : ℝ, 0 < θ ∧ ForPPU b 2 u pp (fun P pcs =>
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ (ρ : (Fin q → Bool) → ℤ) (k k' : ℤ) (w : ℕ) (i2 : Bool) (ι1 ι2 : Fin q → Bool),
          (i2 = true → (k ≠ 0 ∨ k' ≠ 0)) → (i2 = false → k + k' ≠ 0) →
          w ≤ (pcs ν K).base.A →
          (|(k : ℝ)| + |(k' : ℝ)|) * ((pcs ν K).base.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
          claimPQ_eq9_tmass (pcs ν K) (PMC9.BEv (pcs ν K) ρ k k' w i2 ι1 ι2) ≤
            C * (pcs ν K).Xr ^ (-θ))) := by
  refine pregimeQU_mono (pregimeQU_and (transferQU_holds b hb 2 rfl u hu)
    (lGrowthPQU_holds b hb 2 rfl u hu)) ?_
  rintro pp ⟨⟨ctr, hctr, Htr⟩, hLg⟩
  obtain ⟨θY, hθY, HL'⟩ := hLg 1 one_pos
  obtain ⟨θS, hθS, HS'⟩ := PMCQ9.countSQ b hb u hu θY hθY
  obtain ⟨θD, hθD, HD'⟩ := PMCQ9.countDQ b hb u hu θY hθY
  refine ⟨min (min θS θD) ctr, lt_min (lt_min hθS hθD) hctr, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Ct, hCt, νt, Ht⟩ := Htr P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CS, hCS, νS, HS⟩ := HS' P hPd
  obtain ⟨CD, hCD, νD, HD⟩ := HD' P hPd
  refine ⟨CS + CD + Ct, by positivity, max (max νt νL) (max (max νS νD) 1),
    fun ν hν K hK ρ k k' w i2 ι1 ι2 hk1 hk2 hw hkw => ?_⟩
  have hνt : νt ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνS : νS ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνD : νD ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : (1 : ℝ) ≤ X := one_le_pow₀ hb1.le
  have hY : X ^ θY ≤ (pc.base.Y : ℝ) := by
    have h1 : X ^ θY ≤ (pc.L 1 : ℝ) := HL ν hνL K hK
    have h2 := claim_eq9_L_le_Y pc.base hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow (one_lt_pow₀ hb1 (by omega)) hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (pc.base.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (pc.L 1 : ℝ) ≤ max 1 (pc.base.Y : ℝ) := h2
    linarith
  have hbw : (b : ℝ) ^ w ≤ X ^ (0.9 : ℝ) := by
    have hwA : w ≤ ⌊(0.9 : ℝ) * ν⌋₊ := hw
    calc (b : ℝ) ^ w ≤ (b : ℝ) ^ (⌊(0.9 : ℝ) * ν⌋₊) := pow_le_pow_right₀ hb1.le hwA
      _ = (b : ℝ) ^ ((⌊(0.9 : ℝ) * ν⌋₊ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (b : ℝ) ^ ((0.9 : ℝ) * ν) :=
          Real.rpow_le_rpow_of_exponent_le hb1.le (Nat.floor_le (by positivity))
      _ = X ^ (0.9 : ℝ) := by
          rw [hXdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
  have hB := Ht ν hνt K hK (PMC9.BEv pc ρ k k' w i2 ι1 ι2)
  have hpow : ∀ e, min (min θS θD) ctr ≤ e → X ^ (-e) ≤ X ^ (-min (min θS θD) ctr) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hdens : (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      (((Finset.range pc.xN).filter (fun x : ℕ => ¬ PMC9.BEv pc ρ k k' w i2 ι1 ι2 k1 k2 x)).card
        : ℝ)) / ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2) ≤ (CS + CD) * X ^ (-min (min θS θD) ctr) := by
    have aS := mul_le_mul_of_nonneg_left (hpow θS ((min_le_left _ _).trans (min_le_left _ _))) hCS
    have aD := mul_le_mul_of_nonneg_left (hpow θD ((min_le_left _ _).trans (min_le_right _ _))) hCD
    have hX0 : 0 ≤ X ^ (-min (min θS θD) ctr) := by positivity
    cases i2
    · have h := HS ν hνS K hK (pc.base.Y : ℝ) hY ρ ι1 ι2 k k' w (hk2 rfl) hbw hkw
      have h' : (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
          (((Finset.range pc.xN).filter
            (fun x : ℕ => ¬ PMC9.BEv pc ρ k k' w false ι1 ι2 k1 k2 x)).card : ℝ)) /
            ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2) ≤ CS * X ^ (-θS) := h
      nlinarith
    · have h := HD ν hνD K hK (pc.base.Y : ℝ) hY ρ ι1 ι2 k k' w (hk1 rfl) hbw hkw
      have h' : (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
          (((Finset.range pc.xN).filter
            (fun x : ℕ => ¬ PMC9.BEv pc ρ k k' w true ι1 ι2 k1 k2 x)).card : ℝ)) /
            ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2) ≤ CD * X ^ (-θD) := h
      nlinarith
  have a3 := mul_le_mul_of_nonneg_left (hpow ctr (min_le_right _ _)) hCt
  have hB' : claimPQ_eq9_tmass pc (PMC9.BEv pc ρ k k' w i2 ι1 ι2) ≤ (∑ k1 ∈ pc.kbox,
      ∑ k2 ∈ pc.kbox, (((Finset.range pc.xN).filter
        (fun x : ℕ => ¬ PMC9.BEv pc ρ k k' w i2 ι1 ι2 k1 k2 x)).card : ℝ)) /
      ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2) + Ct * X ^ (-ctr) := hB
  show claimPQ_eq9_tmass pc (PMC9.BEv pc ρ k k' w i2 ι1 ι2) ≤
    (CS + CD + Ct) * X ^ (-min (min θS θD) ctr)
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **PROVED: the single test T1, every corner** (`F1`), `d = 2` pair family. -/
theorem eq9F1MCPQ (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (u : ℝ) (hu : 0 < u) :
    Eq9BndMCPQ b u q PMCQ9.F1 := by
  refine pregimeQU_mono (pregimeQU_and (eq9_basic3QU 2 rfl)
    (pregimeQU_and (eq9_baseTMCPQ b hb q u hu)
      (pregimeQU_and (massPQU_holds b hb 2 rfl u hu) (lGrowthPQU_holds b hb 2 rfl u hu)))) ?_
  rintro pp ⟨⟨hη, -, hη', hχ, hχ1⟩, ⟨θb, hθb, hbase⟩, ⟨cm, hcm, hms⟩, hLg⟩
  obtain ⟨θY, hθY, HY'⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb θY hθY 2
  refine ⟨min θb (θY / 2), lt_min hθb (by positivity), 1 / 100000, by norm_num,
    fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ', hθ', HL'⟩ := hLg ℓ hℓ
  refine ⟨1, one_pos, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cb, hCb, νb, HB⟩ := hbase P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨Cb + (1 + Cm) * (Nmax * 2), by positivity,
    max (max (max νb νm) (max νY νL)) (max n2 100),
    fun ν hν K hK ρ hρ N hN s hs l n hl1 hl2 hn1 hn2 v hv ω i ι => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν100 : 100 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hlexp : 1 ≤ pc.lexp ℓ := by
    by_contra h0
    have h0' : pc.lexp ℓ = 0 := by omega
    have hL : X ^ θ' ≤ (pc.L ℓ : ℝ) := HL ν hνL K hK
    have hL1 : (pc.L ℓ : ℝ) = 1 := by
      show ((b ^ pc.lexp ℓ : ℕ) : ℝ) = 1
      rw [h0']; simp
    have := Real.one_lt_rpow hX1' hθ'
    rw [hL1] at hL
    linarith
  obtain ⟨hv0B, hBA, -, h4'⟩ := H4.IntQ.eq9_num pc.base hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100
  obtain ⟨hv0v, hvA⟩ := H4.IntQ.eq9_mem_endpts pc.base ℓ (hv0B.trans hBA) v hv
  have hpow : ∀ e, min θb (θY / 2) ≤ e → X ^ (-e) ≤ X ^ (-min θb (θY / 2)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  set E : ℕ → ℕ → ℤ → Prop := PMC9.BEv pc ρ 0 n v i ι ι with hE
  have h1 := PMCQ9.smassQ_anti pc ρ s
    (fun x M k1 k2 u t t' => PMCQ9.T1 pc ρ s x M k1 k2 u t t' n v ω i ι)
    (fun x M k1 k2 u t t' => E k1 k2 (pc.base.zc s.toSched x M u t t' ω))
    (fun x M k1 k2 u t t' h => PMCQ9.t1Q_of_bev pc ρ s x M k1 k2 u t t' n v ω i ι h)
  have h2 := PMCQ9.undoQ pc hPd hK1 ρ s hs ω E
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  have hb1' : (1 : ℝ) ≤ b := hb1.le
  have hsn : 2 * (|(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ)) ≤ (b : ℝ) ^ v :=
    (h4' n hn2).trans (pow_le_pow_right₀ hb1' hv0v)
  have hnn : (0 : ℝ) ≤ |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) := by positivity
  have h3 : claimPQ_eq9_tmass pc E ≤ Cb * X ^ (-θb) := by
    refine HB ν hνb K hK ρ 0 n v i ι ι (fun _ => Or.inr hn0) (fun _ => by simpa using hn0)
      hvA ?_
    simp only [Int.cast_zero, abs_zero, zero_add]
    linarith
  have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ Q2.jw pc x M k1 k2 := fun x M k1 k2 =>
    Q2.jw_nonneg pc x M k1 k2
  have h5 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
      Q2.jw pc x M k1 k2 ≤ 1 + Cm := by
    have hm1 : |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 - 1| ≤ Cm * X ^ (-cm) := (Hm ν hνm K hK).1
    have hsub : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
        Q2.jw pc x M k1 k2 ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 := by
      refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _ _ _
      intro x hx
      have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
      simp only [PCtx.xret, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    linarith
  have hY : X ^ θY ≤ (pc.base.Y : ℝ) := by
    have h1 : X ^ θY ≤ (pc.L 1 : ℝ) := HY ν hνY K hK
    have h2 := claim_eq9_L_le_Y pc.base hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (pc.base.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (pc.L 1 : ℝ) ≤ max 1 (pc.base.Y : ℝ) := h2
    linarith
  have hX2 : 2 ≤ X ^ θY := H2 ν hn2'
  have h6 : ∀ hh : Fin pc.H, (pc.base.G hh : ℝ) / pc.base.R hh ≤ 2 * X ^ (-(θY / 2)) := by
    intro hh
    have hηH : pc.base.η pc.base.H ≤ pc.base.η hh := by
      unfold Ctx.η
      have : pc.pr.χ ^ (2 * pc.base.H) ≤ pc.pr.χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by
          have h2 : (hh : ℕ) < pc.bd.H := hh.2
          show 2 * (hh : ℕ) ≤ 2 * pc.bd.H; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (pc.base.Y : ℝ) ≤ X ^ pc.base.η pc.base.H := by
      show ((⌊X ^ pc.base.η pc.base.H⌋₊ : ℕ) : ℝ) ≤ X ^ pc.base.η pc.base.H
      exact Nat.floor_le (by positivity)
    have hθη : θY ≤ pc.base.η hh := by
      have : X ^ θY ≤ X ^ pc.base.η pc.base.H := hY.trans hYle
      have := (Real.rpow_le_rpow_left_iff hX1').1 this
      linarith
    set η := pc.base.η hh with hηdef
    have hXη2 : 2 ≤ X ^ η := hX2.trans (Real.rpow_le_rpow_of_exponent_le hX1 hθη)
    have hG : (pc.base.G hh : ℝ) ≤ X ^ (η / 2) := by
      show ((⌊X ^ (η / 2)⌋₊ : ℕ) : ℝ) ≤ X ^ (η / 2)
      exact Nat.floor_le (by positivity)
    have hR : X ^ η / 2 ≤ (pc.base.R hh : ℝ) := by
      show X ^ η / 2 ≤ ((⌊X ^ η⌋₊ : ℕ) : ℝ)
      have := Nat.sub_one_lt_floor (X ^ η)
      linarith
    have hRpos : (0 : ℝ) < pc.base.R hh := by linarith
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← Real.rpow_add hX0]; ring_nf
    have hneg : X ^ (-(η / 2)) * X ^ (η / 2) = 1 := by rw [← Real.rpow_add hX0]; simp
    have hp : 0 < X ^ (η / 2) := by positivity
    have hmono : X ^ (-(η / 2)) ≤ X ^ (-(θY / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [div_le_iff₀ hRpos]
    calc (pc.base.G hh : ℝ) ≤ X ^ (η / 2) := hG
      _ = 2 * X ^ (-(η / 2)) * (X ^ η / 2) := by
          rw [← hsq]; field_simp; nlinarith [hneg]
      _ ≤ 2 * X ^ (-(θY / 2)) * (pc.base.R hh : ℝ) := by gcongr
  have h7 : ∑ i : Fin N, (pc.base.G (s.band i) : ℝ) / pc.base.R (s.band i) ≤
      Nmax * 2 * X ^ (-(θY / 2)) := by
    calc ∑ i : Fin N, (pc.base.G (s.band i) : ℝ) / pc.base.R (s.band i)
        ≤ ∑ _i : Fin N, 2 * X ^ (-(θY / 2)) := Finset.sum_le_sum fun i _ => h6 _
      _ = N * (2 * X ^ (-(θY / 2))) := by simp
      _ ≤ Nmax * (2 * X ^ (-(θY / 2))) := by
          gcongr
      _ = _ := by ring
  have hS0 : 0 ≤ ∑ i : Fin N, (pc.base.G (s.band i) : ℝ) / pc.base.R (s.band i) :=
    Finset.sum_nonneg fun i _ => by positivity
  have a1 := mul_le_mul_of_nonneg_left (hpow θb (min_le_left _ _)) hCb
  have a2 := hpow (θY / 2) (min_le_right _ _)
  have h8 : (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
      Q2.jw pc x M k1 k2) * ∑ i : Fin N, (pc.base.G (s.band i) : ℝ) / pc.base.R (s.band i) ≤
      (1 + Cm) * (Nmax * 2) * X ^ (-min θb (θY / 2)) := by
    calc _ ≤ (1 + Cm) * (Nmax * 2 * X ^ (-(θY / 2))) := mul_le_mul h5 h7 hS0 (by positivity)
      _ = (1 + Cm) * (Nmax * 2) * X ^ (-(θY / 2)) := by ring
      _ ≤ _ := by gcongr
  show PMCQ9.F1 pc ρ ℓ N s l n v ω i ι ≤ _
  refine le_trans h1 (le_trans h2 ?_)
  refine le_trans (add_le_add h3 h8) ?_
  change _ ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2))
  nlinarith

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ9.undoQ
#print axioms H4P.HL.UR.DC.IntMCPQ.eq9_baseTMCPQ
#print axioms H4P.HL.UR.DC.IntMCPQ.eq9F1MCPQ
