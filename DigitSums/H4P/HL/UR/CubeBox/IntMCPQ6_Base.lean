import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ6_Count
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq9FEasy

/-!
# App. G, `d = 2` pairs (IntMCPQ6): the base estimate with two offsets

**`eq9_baseMCPQ`** (PROVED): through the `d = 2` family transfer `eq9_transferMCPQ` (uniform in
`ρ`) and the two-offset counting `PMCQ9.countSQ` / `PMCQ9.countDQ`: every test implied by the base
event `IntMCP.PMC9.BEv … k k' w i₂ ι₁ ι₂` at `z₀` (i.e. `‖(k g_{k₁,ι₁} + k' g_{k_{i₂},ι₂})(z₀)/b^w‖
≥ Y^{-1/4}`) has family failing mass `≤ C X^{-θ}` whenever `w ≤ A`,
`(|k| + |k'|) Y^{0.008} ≤ b^w` and the top coefficient is not identically zero (`k + k' ≠ 0` for one
dilate, `k ≠ 0 ∨ k' ≠ 0` for two); `θ` before `P`; NO condition on the offsets `ρ`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **PROVED: the base estimate of the `d = 2` pair family, any offsets.** -/
theorem eq9_baseMCPQ (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (u : ℝ) (hu : 0 < u) :
    PRegimeQU 2 (fun pp => ∃ θ : ℝ, 0 < θ ∧ ForPPU b 2 u pp (fun P pcs =>
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ ρ : (Fin q → Bool) → ℤ, ∀ N : ℕ, ∀ s : PMSched (pcs ν K).H N q,
        PMC.SchedOKPP (pcs ν K) s →
        ∀ (Q : ℤ → ℕ → ℕ → ℕ → (Fin (pcs ν K).H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
          (k k' : ℤ) (w : ℕ) (i2 : Bool) (ι1 ι2 : Fin q → Bool),
          (i2 = true → (k ≠ 0 ∨ k' ≠ 0)) → (i2 = false → k + k' ≠ 0) →
          w ≤ (pcs ν K).base.A →
          (|(k : ℝ)| + |(k' : ℝ)|) * ((pcs ν K).base.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
          (∀ x M k1 k2 uu t t', PMC9.BEv (pcs ν K) ρ k k' w i2 ι1 ι2 k1 k2
              ((x : ℤ) + ∑ h : Fin (pcs ν K).H, (pcs ν K).base.q h M * (uu h : ℤ)) →
            Q x M k1 k2 uu t t') →
          PMCQ9.smass (pcs ν K) ρ s Q ≤ C * (pcs ν K).Xr ^ (-θ))) := by
  refine pregimeQU_mono (pregimeQU_and (eq9_transferMCPQ b hb q u hu)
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
    fun ν hν K hK ρ N s hs Q k k' w i2 ι1 ι2 hk1 hk2 hw hkw hQ => ?_⟩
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
  have hB := Ht ν hνt K hK ρ N s hs Q (PMC9.BEv pc ρ k k' w i2 ι1 ι2) hQ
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
  have hB' : PMCQ9.smass pc ρ s Q ≤ (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      (((Finset.range pc.xN).filter (fun x : ℕ => ¬ PMC9.BEv pc ρ k k' w i2 ι1 ι2 k1 k2 x)).card
        : ℝ)) / ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2) + Ct * X ^ (-ctr) := hB
  show PMCQ9.smass pc ρ s Q ≤ (CS + CD + Ct) * X ^ (-min (min θS θD) ctr)
  nlinarith

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.eq9_baseMCPQ
