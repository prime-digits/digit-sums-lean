import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq9FCount

/-!
# Duet D3 (20 Dec): `Eq9MCPP`, `d ≥ 3` — the path-`0` tests F2, F3, F5, F6

Route of `eq9F7MCPP_of_eq4` (F7): `PMC9.smass_le_tmass` (the test is implied by an event of
`(k₁, k₂, z₀)`), the pair transfer `eq9_transferMCPP_of_eq4`, and the counting `PMC9.countS` /
`PMC9.countD` (public counting with the general-polynomial leaf `eq9_countGoodG`).

* `PMC9.BEv`: the base event `‖(k g_{k₁,ι₁} + k' g_{k_{i₂},ι₂})(z₀)/b^w‖ ≥ Y^{-1/4}`;
* **`eq9_baseMCPP`** (from `Eq4MCPP`): the base estimate (port of `eq9_basePU`): its failing
  `tmass` is `≤ C X^{-θ}` whenever `w ≤ A`, `(|k| + |k'|) Y^{0.008} ≤ b^w` and the top coefficient
  is not identically zero (`k + k' ≠ 0` for the same dilate, `k ≠ 0 ∨ k' ≠ 0` for two dilates);
  `θ` before `P`, offset exponent `η` of the transfer;
* `PMC9.easy_ct` (port of `claimP_eq9_easy_ct`): at one scale, F2, F3, F5, F6 from the base
  estimate (numbers: `claim_eq9_num`, `claim_eq9_mem_endpts`);
* **`eq9F2MCPP_of_eq4`, `eq9F3MCPP_of_eq4`, `eq9F5MCPP_of_eq4`, `eq9F6MCPP_of_eq4`**.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCP

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace PMC9

/-- the base event at `z`: `‖(k g_{k₁,ι₁} + k' g_{k_{i₂},ι₂})(z)/b^w‖ ≥ Y^{-1/4}`. -/
def BEv (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (k k' : ℤ) (w : ℕ) (i2 : Bool)
    (ι1 ι2 : Fin q → Bool) : ℕ → ℕ → ℤ → Prop :=
  fun k1 k2 z => (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
    H4.dist1 ((((fPair pc.P ρ k k' k1 (kOf k1 k2 i2) ι1 ι2).eval z : ℤ) : ℝ) / (pc.b : ℝ) ^ w)

theorem aPP_zero' (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
    (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (i : Bool) (ι : Fin q → Bool) :
    aPP pc ρ s x M k1 k2 u t t' (fun _ => false) i ι =
      (((labPG pc.P ρ (kOf k1 k2 i) ι).eval (x + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ))
        : ℤ) : ℝ) := by
  unfold aPP
  rw [zc_false]
  rfl

theorem bev_iff (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
    (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (k k' : ℤ) (w : ℕ) (i2 : Bool)
    (ι1 ι2 : Fin q → Bool) :
    BEv pc ρ k k' w i2 ι1 ι2 k1 k2 (x + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) ↔
      (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤ H4.dist1 (((k : ℝ) *
        aPP pc ρ s x M k1 k2 u t t' (fun _ => false) false ι1 + (k' : ℝ) *
        aPP pc ρ s x M k1 k2 u t t' (fun _ => false) i2 ι2) / (pc.b : ℝ) ^ w) := by
  rw [aPP_zero', aPP_zero']
  unfold BEv fPair
  have e : kOf k1 k2 false = k1 := rfl
  rw [e]
  simp only [eval_add, eval_mul, eval_C]
  push_cast
  exact Iff.rfl

end PMC9

set_option maxHeartbeats 4000000 in
/-- **PROVED: the base estimate for the pair family** (port of `eq9_basePU`, through the pair
transfer): `θ` before `P`, offset exponent `η` of the transfer. -/
theorem eq9_baseMCPP (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (h4 : IntMCPD.Eq4MCPP b d q u) :
    PRegimeUP d (fun pp => ∃ θ : ℝ, 0 < θ ∧ ∃ η : ℝ, 0 < η ∧ ForPPU b d u pp (fun P pcs =>
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ →
        ∀ (k k' : ℤ) (w : ℕ) (i2 : Bool) (ι1 ι2 : Fin q → Bool),
          (i2 = true → (k ≠ 0 ∨ k' ≠ 0)) → (i2 = false → k + k' ≠ 0) →
          w ≤ (pcs ν K).base.A →
          (|(k : ℝ)| + |(k' : ℝ)|) * ((pcs ν K).base.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
          PMC9.tmass (pcs ν K) ρ (PMC9.BEv (pcs ν K) ρ k k' w i2 ι1 ι2) ≤
            C * (pcs ν K).Xr ^ (-θ))) := by
  have htr := eq9_transferMCPP_of_eq4 b hb d hd q u hu h4
  refine pregimeUP_mono (pregimeUP_and htr (pregimeUP_of_U (lGrowthPU_holds b hb d hd u hu))) ?_
  rintro pp ⟨⟨ctr, hctr, ηtr, hηtr, Htr⟩, hLg⟩
  obtain ⟨θY, hθY, HL'⟩ := hLg 1 one_pos
  obtain ⟨θS, hθS, HS'⟩ := PMC9.countS b hb d hd u hu θY hθY
  obtain ⟨θD, hθD, HD'⟩ := PMC9.countD b hb d hd u hu θY hθY
  refine ⟨min (min θS θD) ctr, lt_min (lt_min hθS hθD) hctr, ηtr, hηtr, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Ct, hCt, νt, Ht⟩ := Htr P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CS, hCS, νS, HS⟩ := HS' P hPd
  obtain ⟨CD, hCD, νD, HD⟩ := HD' P hPd
  refine ⟨CS + CD + Ct, by positivity, max (max νt νL) (max (max νS νD) 1),
    fun ν hν K hK ρ hρ k k' w i2 ι1 ι2 hk1 hk2 hw hkw => ?_⟩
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
  have hXr : pc.Xr = X := rfl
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
  have hB := Ht ν hνt K hK ρ hρ (PMC9.BEv pc ρ k k' w i2 ι1 ι2)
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
  have hB' : PMC9.tmass pc ρ (PMC9.BEv pc ρ k k' w i2 ι1 ι2) ≤ (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      (((Finset.range pc.xN).filter (fun x : ℕ => ¬ PMC9.BEv pc ρ k k' w i2 ι1 ι2 k1 k2 x)).card
        : ℝ)) / ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2) + Ct * X ^ (-ctr) := hB
  show PMC9.tmass pc ρ (PMC9.BEv pc ρ k k' w i2 ι1 ι2) ≤
    (CS + CD + Ct) * X ^ (-min (min θS θD) ctr)
  nlinarith

end

end H4P.HL.UR.DC.IntMCP

#print axioms H4P.HL.UR.DC.IntMCP.PMC9.bev_iff
#print axioms H4P.HL.UR.DC.IntMCP.eq9_baseMCPP
