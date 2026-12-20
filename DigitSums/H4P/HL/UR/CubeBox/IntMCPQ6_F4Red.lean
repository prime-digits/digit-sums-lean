import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ6_Main

/-!
# App. G, `d = 2` pairs (IntMCPQ6): `F4` (mixed test at a path `ω ≠ 0`) REDUCED to the harmonics

Port of `IntMCPD_Eq9F4Red` (`d ≥ 3`, Fejér / Erdős–Turán over the law) to the `d = 2` pair family
(body generated from it by `d1220-scripts/q6_f4_gen.py`):

* `PMCQ9.mphQ` (the mixed phase `l a_{0,false,lab0}/U + n a_{ω,i,ι}/V` of `T3`, `U = b^{Q2.B}`),
  `PMCQ9.hsumQ` (its `m`-th harmonic under the family law `lawWPPQ`, norm of the full sum);
* `PMCQ9.lawMassQ_le` (PROVED): the family law mass is at most the public `Q2.jw` mass;
* `MixedHarmMCPQ` (closed `Prop`, OPEN): harmonics `0 < |m| ≤ Y^{0.001}` of the mixed phase at
  `ω ≠ 0` are power-small (`θ, ℓ₁` before `P`, offset exponent after `ℓ, N_max`);
* **`eq9F4MCPQ_of_harm : MixedHarmMCPQ b q u → Eq9BndMCPQ b u q PMCQ9.F4`** (PROVED; other
  inputs `massPQU_holds`, `lGrowthPQU_holds`); saving `min θ_h (θ_Y/1000)`;
* **`eq9MCPQ_of_harm`**, **`mcPairQ_of_harm`**.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

namespace PMCQ9

/-- the mixed phase of `T3` at the corner `(ω, i, ι)` (`d = 2`, `U = b^{Q2.B}`). -/
def mphQ (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
    (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) (i : Bool) (ι : Fin q → Bool) : ℝ :=
  l * aPP pc ρ s x M k1 k2 u t t' (fun _ => false) false (lab0 q) / (pc.b : ℝ) ^ Q2.B pc
    + n * aPP pc ρ s x M k1 k2 u t t' ω i ι / (pc.b : ℝ) ^ v

/-- the `m`-th harmonic of the mixed phase under the `d = 2` pair family law. -/
def hsumQ (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
    (l n : ℤ) (v : ℕ) (ω : Fin N → Bool) (i : Bool) (ι : Fin q → Bool) (m : ℤ) : ℝ :=
  ‖∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
      ((PMCQ.lawWPPQ pc ρ s x M k1 k2 u t t' : ℝ) : ℂ) *
        Spec.e (m * mphQ pc ρ s x M k1 k2 u t t' l n v ω i ι)‖

/-- **PROVED**: the `d = 2` pair family law mass is at most the public `Q2.jw` mass. -/
theorem lawMassQ_le (pc : PCtx) (hd2 : pc.P.natDegree = 2) (hK : 1 ≤ pc.K) {q : ℕ}
    (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q) (hs : PMC.SchedOKPP pc s) :
    ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, ∑ u ∈ pc.base.ubox,
      ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, PMCQ.lawWPPQ pc ρ s x M k1 k2 u t t'
    ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
        Q2.jw pc x M k1 k2 := by
  have h1 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
      ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
        PMCQ.lawWPPQ pc ρ s x M k1 k2 u t t' = smass pc ρ s (fun _ _ _ _ _ _ _ => False) := by
    unfold smass
    simp
  rw [h1]
  refine (smass_le_tmassQ pc hd2 hK ρ s hs _ (fun _ _ _ => False)
    (fun _ _ _ _ _ _ _ h => h.elim)).trans ?_
  unfold claimPQ_eq9_tmass
  refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
  simp only [if_false]
  rw [← Finset.mul_sum]
  have := claimPQ_eq9_sumu pc
  have h0 := Q2.jw_nonneg pc x M k1 k2
  nlinarith

end PMCQ9

/-- (closed `Prop`, OPEN): the harmonic bound of the mixed test at a path `ω ≠ 0` for the `d = 2`
pair corner family (pair-family form of `harmQU_holds`, labels `(k_i, ι)`, offsets `|ρ| ≤ X^η`). -/
def MixedHarmMCPQ (b q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 →
    ∀ Nmax : ℕ, ∃ η : ℝ, 0 < η ∧ ForPPU b 2 u pp (fun P pcs =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ →
      ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q, PMC.SchedOKPP (pcs ν K) s →
      ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → ∀ v ∈ H4.IntQ.C2.endpts (pcs ν K).base ℓ,
          ∀ ω : Fin N → Bool, (ω ≠ fun _ => false) → ∀ i : Bool, ∀ ι : Fin q → Bool,
          ∀ m : ℤ, m ≠ 0 → (|m| : ℝ) ≤ ((pcs ν K).base.Y : ℝ) ^ (0.001 : ℝ) →
            PMCQ9.hsumQ (pcs ν K) ρ s l n v ω i ι m ≤ C * (pcs ν K).Xr ^ (-θ)))

set_option maxHeartbeats 4000000 in
/-- **PROVED** (from `MixedHarmMCPQ`): the `F4` bound of the `d = 2` pair family. -/
theorem eq9F4MCPQ_of_harm (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (u : ℝ)
    (hu : 0 < u) (hH : MixedHarmMCPQ b q u) : Eq9BndMCPQ b u q PMCQ9.F4 := by
  refine pregimeQU_mono (pregimeQU_and hH (pregimeQU_and (massPQU_holds b hb 2 rfl u hu)
    (lGrowthPQU_holds b hb 2 rfl u hu))) ?_
  rintro pp ⟨⟨θh, hθh, ℓ1, hℓ1, hharm⟩, ⟨cm, hcm, hms⟩, hLg⟩
  obtain ⟨θY, hθY, HY'⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (0.249 * θY) (by positivity) 16
  refine ⟨min θh (0.001 * θY), lt_min hθh (by positivity), ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨ηh, hηh, Hh⟩ := hharm ℓ hℓ hℓ' Nmax
  refine ⟨ηh, hηh, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, νh, HC⟩ := Hh P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨4 * (1 + Cm) + 4 * C, by positivity, max (max νh νm) (max νY (max n2 1)),
    fun ν hν K hK ρ hρ N hN s hs l n hl1 hl2 hn1 hn2 v hv ω i ι => ?_⟩
  have hνh : νh ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hRHS0 : 0 ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY)) := by positivity
  by_cases hω : ω = fun _ => false
  · exact (PMCQ9.smassQ_true pc ρ s _ fun _ _ _ _ _ _ _ => Or.inl hω).le.trans hRHS0
  have hY : X ^ θY ≤ (pc.base.Y : ℝ) := by
    have h1 : X ^ θY ≤ (pc.L 1 : ℝ) := HY ν hνY K hK
    have h2 := claim_eq9_L_le_Y pc.base hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (pc.base.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (pc.L 1 : ℝ) ≤ max 1 (pc.base.Y : ℝ) := h2
    linarith
  have hY0 : (0 : ℝ) < pc.base.Y := lt_of_lt_of_le (by positivity) hY
  have hY1 : (1 : ℝ) ≤ pc.base.Y := le_trans (Real.one_le_rpow hX1 hθY.le) hY
  set Hn : ℕ := ⌊(pc.base.Y : ℝ) ^ (0.001 : ℝ)⌋₊ with hHn
  have hYa : (1 : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
  have hHle : (Hn : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ) := Nat.floor_le (by positivity)
  have hHlt : (pc.base.Y : ℝ) ^ (0.001 : ℝ) < Hn + 1 := Nat.lt_floor_add_one _
  have hδ : claimP_eq9_Yq pc ≤ 1 / (8 * ((Hn : ℝ) + 1)) := by
    have h16 : (16 : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.249 : ℝ) := by
      have := H2 ν hn2'
      calc (16 : ℝ) ≤ X ^ (0.249 * θY) := this
        _ = (X ^ θY) ^ (0.249 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hY (by norm_num)
    have hH1 : (Hn : ℝ) + 1 ≤ 2 * (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by linarith
    have hsplit : (pc.base.Y : ℝ) ^ (0.25 : ℝ) =
        (pc.base.Y : ℝ) ^ (0.249 : ℝ) * (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by
      rw [← Real.rpow_add hY0]; norm_num
    have hq : claimP_eq9_Yq pc = ((pc.base.Y : ℝ) ^ (0.25 : ℝ))⁻¹ := by
      unfold claimP_eq9_Yq; rw [Real.rpow_neg hY0.le]; norm_num
    rw [hq, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul,
      hsplit]
    have hp : 0 < (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by positivity
    nlinarith
  set θs : ℤ → ℕ → ℕ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ :=
    fun x M k1 k2 u t t' => PMCQ9.mphQ pc ρ s x M k1 k2 u t t' l n v ω i ι with hθs
  have h1 := PMCQ9.smassQ_anti pc ρ s
    (fun x M k1 k2 u t t' => (ω = fun _ => false) ∨ PMCQ9.T3 pc ρ s x M k1 k2 u t t' l n v ω i ι)
    (fun x M k1 k2 u t t' => claimP_eq9_Yq pc ≤ dist1 (θs x M k1 k2 u t t'))
    (fun x M k1 k2 u t t' h => Or.inr (Or.inr h))
  set PS := pc.kbox ×ˢ (pc.kbox ×ˢ (pc.xret ×ˢ (Q2.Mset pc ×ˢ (pc.base.ubox ×ˢ
      (PMC.tboxPP pc s ×ˢ PMC.tboxPP pc s))))) with hPS
  set wp : ℕ × ℕ × ℕ × ℕ × (Fin pc.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => PMCQ.lawWPPQ pc ρ s p.2.2.1 p.2.2.2.1 p.1 p.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2 with hwp
  set θp : ℕ × ℕ × ℕ × ℕ × (Fin pc.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => θs (p.2.2.1 : ℤ) p.2.2.2.1 p.1 p.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
    with hθp
  have h2 : PMCQ9.smass pc ρ s
      (fun x M k1 k2 u t t' => claimP_eq9_Yq pc ≤ dist1 (θs x M k1 k2 u t t')) ≤
      ∑ p ∈ PS, (if claimP_eq9_Yq pc < dist1 (θp p) then 0 else wp p) := by
    rw [hPS]
    simp only [Finset.sum_product]
    unfold PMCQ9.smass
    refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
    have hw := PMCQ.lawWPPQ_nonneg pc ρ s (x : ℤ) M k1 k2 u t t'
    by_cases ha : claimP_eq9_Yq pc ≤ dist1 (θs (x : ℤ) M k1 k2 u t t')
    · rw [if_pos ha]; split_ifs <;> linarith
    · rw [if_neg ha, if_neg (fun h => ha h.le)]
  have hε : ∀ m : ℤ, m ≠ 0 → |m| ≤ Hn →
      ‖∑ p ∈ PS, (wp p : ℂ) * DigitSums.ErdosTuran.e (m * θp p)‖ ≤ C * X ^ (-θh) := by
    intro m hm hmH
    have hmY : (|m| : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by
      have : (|m| : ℝ) ≤ (Hn : ℝ) := by exact_mod_cast hmH
      linarith
    have := HC ν hνh K hK ρ hρ N hN s hs l n hl1 hl2 hn1 hn2 v hv ω hω i ι m hm hmY
    refine le_of_eq_of_le ?_ this
    unfold PMCQ9.hsumQ
    rw [hPS]
    simp only [Finset.sum_product, H4.pac_e_eq, hθs, hθp, hwp]
    rfl
  have hfej := claim_eq9_fejer PS wp (fun p => PMCQ.lawWPPQ_nonneg pc ρ s _ _ _ _ _ _ _) θp Hn
    (claimP_eq9_Yq pc) hδ (C * X ^ (-θh)) (by positivity) hε
  have hW : ∑ p ∈ PS, wp p ≤ 1 + Cm := by
    have e : ∑ p ∈ PS, wp p = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret,
        ∑ M ∈ Q2.Mset pc, ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s,
          ∑ t' ∈ PMC.tboxPP pc s, PMCQ.lawWPPQ pc ρ s x M k1 k2 u t t' := by
      rw [hPS]; simp only [Finset.sum_product, hwp]
    rw [e]
    refine (PMCQ9.lawMassQ_le pc hPd hK1 ρ s hs).trans ?_
    have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ Q2.jw pc x M k1 k2 :=
      fun x M k1 k2 => Q2.jw_nonneg pc x M k1 k2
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
  have hHX : X ^ (0.001 * θY) ≤ (Hn : ℝ) + 1 := by
    calc X ^ (0.001 * θY) = (X ^ θY) ^ (0.001 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
      _ ≤ _ := hHlt.le
  have hW0 : 0 ≤ ∑ p ∈ PS, wp p :=
    Finset.sum_nonneg fun p _ => PMCQ.lawWPPQ_nonneg pc ρ s _ _ _ _ _ _ _
  have hfirst : 4 * (∑ p ∈ PS, wp p) / ((Hn : ℝ) + 1) ≤ 4 * (1 + Cm) * X ^ (-(0.001 * θY)) := by
    rw [Real.rpow_neg hX0.le, div_le_iff₀ (by positivity)]
    have hp : 0 < X ^ (0.001 * θY) := by positivity
    calc 4 * (∑ p ∈ PS, wp p) ≤ 4 * (1 + Cm) := by linarith
      _ = 4 * (1 + Cm) * ((X ^ (0.001 * θY))⁻¹ * X ^ (0.001 * θY)) := by
          rw [inv_mul_cancel₀ hp.ne']; ring
      _ ≤ 4 * (1 + Cm) * (X ^ (0.001 * θY))⁻¹ * ((Hn : ℝ) + 1) := by
          rw [← mul_assoc]; gcongr
  have hpow : ∀ e, min θh (0.001 * θY) ≤ e → X ^ (-e) ≤ X ^ (-min θh (0.001 * θY)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow _ (min_le_right _ _))
    (by positivity : (0 : ℝ) ≤ 4 * (1 + Cm))
  have a2 := mul_le_mul_of_nonneg_left (hpow _ (min_le_left _ _))
    (by positivity : (0 : ℝ) ≤ 4 * C)
  change PMCQ9.F4 pc ρ ℓ N s l n v ω i ι ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY))
  refine le_trans h1 (le_trans h2 (le_trans hfej ?_))
  nlinarith

/-- **PROVED**: `Eq9MCPQ` from the harmonic bound `MixedHarmMCPQ` alone. -/
theorem eq9MCPQ_of_harm (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hH : MixedHarmMCPQ b q u) : Eq9MCPQ b q u :=
  eq9MCPQ_of_F4 b hb q u hu (eq9F4MCPQ_of_harm b hb q u hu hH)

/-- **PROVED**: `MCPair` for quadratic `P` from `MixedHarmMCPQ` and `BlockDelMCPQ` alone. -/
theorem mcPairQ_of_harm (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hH : MixedHarmMCPQ b q u) (hbd : BlockDelMCPQ b hb γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPairQ_of_F4 b hb γ hγ q u hu (eq9F4MCPQ_of_harm b hb q u hu hH) hbd

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ9.lawMassQ_le
#print axioms H4P.HL.UR.DC.IntMCPQ.eq9F4MCPQ_of_harm
#print axioms H4P.HL.UR.DC.IntMCPQ.eq9MCPQ_of_harm
#print axioms H4P.HL.UR.DC.IntMCPQ.mcPairQ_of_harm
