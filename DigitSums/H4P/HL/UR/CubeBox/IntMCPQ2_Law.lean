import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ2_Stab
import DigitSums.H4P.HL.UR.CubeBox.IntMCCauchyA
import DigitSums.H4.IntPQUniformEq4

/-!
# App. G, pairs in degree `d = 2`: the family law IS the public `d = 2` pair law

At `d = 2` every active `S⁺` slot is `(2, 0, 0, D)` (`r ≥ 2`, `r + j' ≤ 2`), so `S⁺ = S` and the
family slot function `M² (P_k(· + ρ₀))^{[2]}/b^D = M² a₂ k²/b^D` is the public pair slot function
of `Q2` (it depends neither on `x` nor on the corner offset `ρ₀`;
`d1220-scripts/mcpq_checks.py`, check 1). Hence, for `k₁, k₂ ≠ 0` and every offset map `ρ`:

* `WPPQ_eq_W : PMCQ.WPPQ pc ρ w x M k₁ k₂ = Q2.W pc w x M k₁ k₂`;
* `ZPPQ_eq_Z : PMCQ.ZPPQ pc w = Q2.Z pc w` (reindexing the zero-mode `tsum` along
  `activePPQ ≃ Q2.activeP`, `(r, j, j, D) ↔ (r, j, D)`);
* `jwPPQ_eq_jw : PMCQ.jwPPQ pc ρ x M k₁ k₂ = Q2.jw pc x M k₁ k₂`.

Consequences (PROVED, from the public proved `H4.IntPQU.massPQU_holds`, `eq4PQU_holds`):
* **`margMCPQ_holds : MargMCPQ b 2 q u`**, **`eq4MCPQ_holds : Eq4MCPQ b 2 q u`**,
  **`massMCPQ_holds : MassMCPQ b q u`**, **`samplingMCPQ_holds : SamplingMCPQ b γ D q u`**;
* **`mcPairQ_of_three : HighMCPQ → Eq9MCPQ → BlockDelMCPQ → MCPair`** (`d = 2`, every `u > 0`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

section law

variable (pc : PCtx) (hd2 : pc.P.natDegree = 2)
include hd2

/-- the active `S⁺` slots at `d = 2` are `(2, 0, 0, D)` and come from active `S` slots. -/
theorem activePPQ_shape {τ : ℕ × ℕ × ℕ × ℤ} (h : τ ∈ PMCQ.activePPQ pc) :
    τ.1 = 2 ∧ τ.2.1 = 0 ∧ τ.2.2.1 = 0 ∧ (τ.1, τ.2.1, τ.2.2.2) ∈ Q2.activeP pc := by
  obtain ⟨hs, hpos, hlt⟩ := Finset.mem_filter.1 h
  obtain ⟨h1, h2, h3⟩ := MC.mem_slotsP pc.base hs
  have hr : 2 ≤ τ.1 := ((claim_stability_mem_slots pc.base _).1 h1).1
  have hd : pc.base.d = 2 := hd2
  rw [hd] at h3
  have e1 : τ.1 = 2 := by omega
  have e2 : τ.2.2.1 = 0 := by omega
  have e3 : τ.2.1 = 0 := by omega
  refine ⟨e1, e3, e2, Finset.mem_filter.2 ⟨h1, hpos, ?_⟩⟩
  simp only at hlt ⊢
  rw [e3]; rw [e2] at hlt; exact hlt

theorem mem_activePPQ_of {σ : ℕ × ℕ × ℤ} (h : σ ∈ Q2.activeP pc) :
    (σ.1, σ.2.1, σ.2.1, σ.2.2) ∈ PMCQ.activePPQ pc := by
  obtain ⟨hs, hpos, hlt⟩ := Finset.mem_filter.1 h
  have hrj : σ.1 + σ.2.1 ≤ pc.base.d := ((claim_stability_mem_slots pc.base _).1 hs).2.1
  have hs' : (σ.1, σ.2.1, σ.2.1 + 0, σ.2.2) ∈ MC.slotsP pc.base :=
    MC.mem_slotsP_of pc.base σ.1 σ.2.1 0 σ.2.2 hs (by omega)
  exact Finset.mem_filter.2 ⟨by simpa using hs', hpos, hlt⟩

omit hd2 in
theorem Pk_hasse_const (k : ℕ) (hk : k ≠ 0) (hd2 : pc.P.natDegree = 2) (n : ℕ) (hn : 2 ≤ n)
    (z z' : ℤ) : (hasseDeriv n (Pk pc.P k)).eval z = (hasseDeriv n (Pk pc.P k)).eval z' := by
  have h0 : (hasseDeriv n (Pk pc.P k)).natDegree = 0 := by
    rw [natDegree_hasseDeriv, claimP_stability_Pk_deg pc.P k hk, hd2]; omega
  rw [eq_C_of_natDegree_eq_zero h0, eval_C, eval_C]

/-- the family slot function at an active slot is the public pair slot function. -/
theorem phiPP_eq_lab {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (k : ℕ) (hk : k ≠ 0)
    {τ : ℕ × ℕ × ℕ × ℤ} (h : τ ∈ PMCQ.activePPQ pc) (x : ℤ) (M : ℕ) :
    PMC.phiPP pc ρ k τ x M = (pc.lab k).phi (τ.1, τ.2.1, τ.2.2.2) x M := by
  obtain ⟨e1, e3, e2, -⟩ := activePPQ_shape pc hd2 h
  unfold PMC.phiPP Ctx.phi
  simp only
  rw [e2, e3]
  have hP : (PMC.labC pc ρ k (lab0 q)).P = (Pk pc.P k).comp (X + C (ρ (lab0 q))) := rfl
  have hL : (pc.lab k).P = Pk pc.P k := rfl
  rw [hP, hL, IntMCPD.hasse_comp_eval,
    Pk_hasse_const pc k hk hd2 (τ.1 + 0) (by omega) (x + ρ (lab0 q)) x]
  rfl

theorem WPPQ_eq_W {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (w : ℝ) (x : ℤ) (M k1 k2 : ℕ)
    (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0) : PMCQ.WPPQ pc ρ w x M k1 k2 = Q2.W pc w x M k1 k2 := by
  unfold PMCQ.WPPQ Q2.W
  refine Finset.prod_nbij' (fun τ => (τ.1, τ.2.1, τ.2.2.2)) (fun σ => (σ.1, σ.2.1, σ.2.1, σ.2.2))
    (fun τ hτ => (activePPQ_shape pc hd2 hτ).2.2.2) (fun σ hσ => mem_activePPQ_of pc hd2 hσ)
    (fun τ hτ => ?_) (fun σ _ => rfl) (fun τ hτ => ?_)
  · obtain ⟨-, e3, e2, -⟩ := activePPQ_shape pc hd2 hτ
    obtain ⟨a, b', c', D⟩ := τ
    simp only at e3 e2 ⊢
    rw [e3, e2]
  · obtain ⟨-, e3, e2, -⟩ := activePPQ_shape pc hd2 hτ
    have hs : MC.sigP pc.base τ = pc.base.sig (τ.1, τ.2.1, τ.2.2.2) := by
      unfold MC.sigP Ctx.sig; simp only; rw [e2, e3]
    rw [hs, phiPP_eq_lab pc hd2 ρ k1 hk1 hτ, phiPP_eq_lab pc hd2 ρ k2 hk2 hτ]

/-- the slot equivalence `activePPQ ≃ Q2.activeP`. -/
def slotEquiv : PMCQ.activePPQ pc ≃ Q2.activeP pc where
  toFun τ := ⟨(τ.1.1, τ.1.2.1, τ.1.2.2.2), (activePPQ_shape pc hd2 τ.2).2.2.2⟩
  invFun σ := ⟨(σ.1.1, σ.1.2.1, σ.1.2.1, σ.1.2.2), mem_activePPQ_of pc hd2 σ.2⟩
  left_inv τ := by
    obtain ⟨⟨a, b', c', D⟩, hτ⟩ := τ
    obtain ⟨-, e3, e2, -⟩ := activePPQ_shape pc hd2 hτ
    simp only at e3 e2
    subst e3; subst e2
    rfl
  right_inv σ := rfl

theorem ZPPQ_eq_Z (w : ℝ) : PMCQ.ZPPQ pc w = Q2.Z pc w := by
  set e := slotEquiv pc hd2 with he
  set F : (PMCQ.activePPQ pc → ℤ) × (PMCQ.activePPQ pc → ℤ) ≃
      (Q2.activeP pc → ℤ) × (Q2.activeP pc → ℤ) :=
    Equiv.prodCongr (e.arrowCongr (Equiv.refl ℤ)) (e.arrowCongr (Equiv.refl ℤ)) with hF
  have hfst : ∀ τ : PMCQ.activePPQ pc, (e τ).1.2.1 = τ.1.2.2.1 ∧ (e τ).1.1 = τ.1.1 ∧
      (e τ).1.2.2 = τ.1.2.2.2 := by
    intro τ
    obtain ⟨-, e3, e2, -⟩ := activePPQ_shape pc hd2 τ.2
    exact ⟨by show τ.1.2.1 = τ.1.2.2.1; rw [e3, e2], rfl, rfl⟩
  have hsig : ∀ τ : PMCQ.activePPQ pc, MC.sigP pc.base τ.1 = pc.base.sig (e τ).1 := by
    intro τ
    obtain ⟨-, e3, e2, -⟩ := activePPQ_shape pc hd2 τ.2
    show MC.sigP pc.base τ.1 = pc.base.sig (τ.1.1, τ.1.2.1, τ.1.2.2.2)
    unfold MC.sigP Ctx.sig; simp only; rw [e2, e3]
  have hzm : ∀ n : PMCQ.activePPQ pc → ℤ,
      PMCQ.zeroModePPQ pc n ↔ Q2.zeroModeP pc ((e.arrowCongr (Equiv.refl ℤ)) n) := by
    intro n
    unfold PMCQ.zeroModePPQ Q2.zeroModeP
    refine forall_congr' fun r => forall_congr' fun j => ?_
    rw [← Fintype.sum_equiv e (fun τ => if τ.1.1 = r ∧ τ.1.2.2.1 = j then
        (n τ : ℝ) * (pc.b : ℝ) ^ (-τ.1.2.2.2) else 0)]
    · intro τ
      obtain ⟨h1, h2, h3⟩ := hfst τ
      simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply,
        Equiv.symm_apply_apply, h1, h2, h3]
  have hpr : ∀ n : PMCQ.activePPQ pc → ℤ,
      (∏ τ : PMCQ.activePPQ pc, H4.ptentCoeff (w * MC.sigP pc.base τ.1) (n τ)) =
        ∏ σ : Q2.activeP pc, H4.ptentCoeff (w * pc.base.sig σ.1)
          (((e.arrowCongr (Equiv.refl ℤ)) n) σ) := by
    intro n
    refine Fintype.prod_equiv e _ _ fun τ => ?_
    simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply,
      Equiv.symm_apply_apply, hsig τ]
  unfold PMCQ.ZPPQ Q2.Z
  rw [← F.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [hF, Equiv.prodCongr_apply, Prod.map]
  rw [← hzm n.1, ← hzm n.2, ← hpr n.1, ← hpr n.2]

theorem jwPPQ_eq_jw {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (x : ℤ) (M k1 k2 : ℕ)
    (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0) : PMCQ.jwPPQ pc ρ x M k1 k2 = Q2.jw pc x M k1 k2 := by
  unfold PMCQ.jwPPQ Q2.jw PMCQ.WextPPQ Q2.Wext
  rw [WPPQ_eq_W pc hd2 ρ 1 x M k1 k2 hk1 hk2, ZPPQ_eq_Z pc hd2 1]

end law

/-! ## Consequences: the `d = 2` law nodes are the public proved `d = 2` pair statements -/

theorem kbox_ne_zero {b P pr ν K bd} (hK1 : 1 ≤ K) :
    ∀ k ∈ (⟨b, P, pr, ν, K, bd⟩ : PCtx).kbox, k ≠ 0 := by
  intro k hk
  have : K ≤ k := (Finset.mem_Ico.1 hk).1
  omega

/-- **PROVED**: `MargMCPQ` at `d = 2` (any offset exponent; it is the public `massPQU_holds`). -/
theorem margMCPQ_holds (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (u : ℝ) (hu : 0 < u) : MargMCPQ b 2 q u := by
  refine pregimeQU_mono (massPQU_holds b hb 2 rfl u hu) ?_
  rintro pp ⟨c, hc, F⟩
  refine ⟨c, hc, 1, one_pos, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hB
  obtain ⟨C, hC, ν0, H⟩ := F P hPd hlead CP hCP ν1 bands hB
  refine ⟨C, hC, ν0, fun ν hν K hK ρ hρ => ?_⟩
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  obtain ⟨h1, h2⟩ := H ν hν K hK
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hk := kbox_ne_zero (b := b) (P := P) (pr := (pwithCP pp CP).at b ν K) (ν := ν)
    (bd := bands ν K) hK1
  have e : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∀ (x : ℕ) (M : ℕ),
      PMCQ.jwPPQ pc ρ (x : ℤ) M k1 k2 = Q2.jw pc x M k1 k2 :=
    fun k1 hk1 k2 hk2 x M => jwPPQ_eq_jw pc hPd ρ x M k1 k2 (hk k1 hk1) (hk k2 hk2)
  have S1 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ (Q2.Mset pc),
      PMCQ.jwPPQ pc ρ (x : ℤ) M k1 k2
      = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ (Q2.Mset pc),
          Q2.jw pc (x : ℤ) M k1 k2 :=
    Finset.sum_congr rfl fun k1 hk1 => Finset.sum_congr rfl fun k2 hk2 =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => e k1 hk1 k2 hk2 x M
  have S2 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      |∑ M ∈ (Q2.Mset pc), PMCQ.jwPPQ pc ρ (x : ℤ) M k1 k2 - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹|
      = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          |∑ M ∈ (Q2.Mset pc), Q2.jw pc (x : ℤ) M k1 k2 - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹| :=
    Finset.sum_congr rfl fun k1 hk1 => Finset.sum_congr rfl fun k2 hk2 =>
      Finset.sum_congr rfl fun x _ => by
        rw [Finset.sum_congr rfl fun M _ => e k1 hk1 k2 hk2 x M]
  refine ⟨?_, ?_⟩
  · rw [S1]; exact h1
  · rw [S2]; exact h2

/-- **PROVED**: `Eq4MCPQ` at `d = 2` (it is the public `eq4PQU_holds`). -/
theorem eq4MCPQ_holds (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (u : ℝ) (hu : 0 < u) : Eq4MCPQ b 2 q u := by
  refine pregimeQU_mono (eq4PQU_holds b hb 2 rfl u hu) ?_
  rintro pp ⟨c, hc, F⟩
  refine ⟨c, hc, 1, one_pos, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hB
  obtain ⟨C, hC, ν0, H⟩ := F P hPd hlead CP hCP ν1 bands hB
  refine ⟨C, hC, ν0, fun ν hν K hK ρ hρ => ?_⟩
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  obtain ⟨h1, h2, h3⟩ := H ν hν K hK
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hk := kbox_ne_zero (b := b) (P := P) (pr := (pwithCP pp CP).at b ν K) (ν := ν)
    (bd := bands ν K) hK1
  have hZ : ∀ w, PMCQ.ZPPQ pc w = Q2.Z pc w := fun w => ZPPQ_eq_Z pc hPd w
  refine ⟨fun w hw => ?_, by rw [hZ, hZ]; exact h2, by rw [hZ]; exact h3⟩
  have S : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      ((((Q2.Mset pc).card : ℝ))⁻¹ * ∑ M ∈ (Q2.Mset pc), PMCQ.WPPQ pc ρ w (x : ℤ) M k1 k2
        - PMCQ.ZPPQ pc w) ^ 2
      = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      ((((Q2.Mset pc).card : ℝ))⁻¹ * ∑ M ∈ (Q2.Mset pc), Q2.W pc w (x : ℤ) M k1 k2
        - Q2.Z pc w) ^ 2 :=
    Finset.sum_congr rfl fun k1 hk1 => Finset.sum_congr rfl fun k2 hk2 =>
      Finset.sum_congr rfl fun x _ => by
        rw [hZ, Finset.sum_congr rfl fun M _ =>
          WPPQ_eq_W pc hPd ρ w (x : ℤ) M k1 k2 (hk k1 hk1) (hk k2 hk2)]
  have := h1 w hw
  rw [← S] at this
  exact this

/-- **PROVED**: `MassMCPQ` (the previous seat's open node). -/
theorem massMCPQ_holds (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (u : ℝ) (hu : 0 < u) : MassMCPQ b q u :=
  massMCPQ_of_marg b q u (margMCPQ_holds b hb q u hu)

/-- **PROVED**: `StabilityMCPQ` at `d = 2`. -/
theorem stabilityMCPQ_holds (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (u : ℝ) (hu : 0 < u) :
    StabilityMCPQ b 2 q u :=
  stabilityMCPQ_of_marg b hb 2 rfl q u hu (margMCPQ_holds b hb q u hu)

/-- **PROVED**: `SamplingMCPQ` (the previous seat's open node), every `D`. -/
theorem samplingMCPQ_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) (u : ℝ) (hu : 0 < u) :
    SamplingMCPQ b γ D q u :=
  samplingMCPQ_of_parts b hb 2 rfl γ D q u hu (margMCPQ_holds b hb q u hu)
    (stabilityMCPQ_holds b hb q u hu)

/-- **The `d = 2` pair skeleton, current state** (PROVED): `MCPair` for every quadratic `P`
with positive leading coefficient (saving and offset exponent before `P`, every `u > 0`) from the
three remaining family nodes `HighMCPQ`, `Eq9MCPQ`, `BlockDelMCPQ`. -/
theorem mcPairQ_of_three (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hH : HighMCPQ b γ 0 q u) (h9 : Eq9MCPQ b q u) (hbd : BlockDelMCPQ b hb γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPairQ_of_marg b hb γ hγ q u hu (margMCPQ_holds b hb q u hu) hH h9 hbd

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.WPPQ_eq_W
#print axioms H4P.HL.UR.DC.IntMCPQ.ZPPQ_eq_Z
#print axioms H4P.HL.UR.DC.IntMCPQ.jwPPQ_eq_jw
#print axioms H4P.HL.UR.DC.IntMCPQ.margMCPQ_holds
#print axioms H4P.HL.UR.DC.IntMCPQ.eq4MCPQ_holds
#print axioms H4P.HL.UR.DC.IntMCPQ.massMCPQ_holds
#print axioms H4P.HL.UR.DC.IntMCPQ.stabilityMCPQ_holds
#print axioms H4P.HL.UR.DC.IntMCPQ.samplingMCPQ_holds
#print axioms H4P.HL.UR.DC.IntMCPQ.mcPairQ_of_three
