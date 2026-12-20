import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ2_Samp

/-!
# App. G, pairs in degree `d = 2`: `MargMCPQ` from the `d = 2` pair (4)

Port of `IntMCPD_Marg` to the `Q2` base.

* `Eq4MCPQ` (OPEN, closed `Prop`): INT (4) for the `d = 2` pair weight `PMCQ.WPPQ` (slot set
  `activePPQ`, `M ∈ Q2.Mset`), the public `H4.IntPQU.Eq4PQU` statement with `W → WPPQ`,
  `Z → ZPPQ`, uniformly in the offsets `|ρ| ≤ X^η` (`Eq4MCPP` on `Q2`); used at `d = 2`;
* **PROVED** `margMCPQ_of_eq4 : Eq4MCPQ → MargMCPQ` (the `massPU_holds` proof, saving `c1/2`);
* **PROVED** `mcPairQ_of_open3 : Eq4MCPQ → StabilityMCPQ → HighMCPQ → Eq9MCPQ → BlockDelMCPQ → MCPair`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

/-- INT (4) for the `S⁺` pair weight (`w ∈ {1, 4}`), with `ZPP 4 ≤ ZPP 1` and `1 ≤ ZPP 1`,
uniformly in the offsets. OPEN. -/
def Eq4MCPQ (b d q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pp => ∃ c1 : ℝ, 0 < c1 ∧ ∃ η : ℝ, 0 < η ∧ ForPPU b d u pp (fun P pcs =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ →
        (∀ w ∈ ({1, 4} : Finset ℝ),
          (((pcs ν K).xN : ℝ) * (K : ℝ) ^ 2)⁻¹ *
            ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
              ((((Q2.Mset (pcs ν K)).card : ℝ))⁻¹ * ∑ M ∈ (Q2.Mset (pcs ν K)),
                PMCQ.WPPQ (pcs ν K) ρ w x M k1 k2 - PMCQ.ZPPQ (pcs ν K) w) ^ 2
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)) ∧
        PMCQ.ZPPQ (pcs ν K) 4 ≤ PMCQ.ZPPQ (pcs ν K) 1 ∧ 1 ≤ PMCQ.ZPPQ (pcs ν K) 1))

/-- **PROVED**: `MargMCPQ` from `Eq4MCPQ` (the `massPU_holds` proof, saving `c1/2`). -/
theorem margMCPQ_of_eq4 (b : ℕ) (hb : 2 ≤ b) (d q : ℕ) (u : ℝ) (hu : 0 < u)
    (h4 : Eq4MCPQ b d q u) : MargMCPQ b d q u := by
  refine pregimeQU_mono h4 ?_
  rintro pp ⟨c1, hc1, η, hη, F⟩
  refine ⟨c1 / 2, by positivity, η, hη, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hB
  obtain ⟨C, hC, ν0, H⟩ := F P hPd hlead CP hCP ν1 bands hB
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ν0, fun ν hν K hK ρ hρ => ?_⟩
  obtain ⟨h4, -, hZ1⟩ := H ν hν K hK ρ hρ

  have h4' := h4 1 (by simp)
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hXn : pc.Xn = b ^ ν := rfl
  have hXpos : 0 < pc.Xn := by rw [hXn]; exact pow_pos (by omega) _
  have hxN : pc.xN = 4 * b * pc.Xn := rfl
  have hxNpos : 0 < pc.xN := by
    rw [hxN]; have : 0 < b := by omega
    positivity
  have hkc : pc.kbox.card = K := by
    show (Finset.Ico K (2 * K)).card = K
    simp; omega
  set s : Finset (ℕ × ℕ × ℕ) := pc.kbox ×ˢ (pc.kbox ×ˢ Finset.range pc.xN) with hs
  have hscard : s.card = K * (K * pc.xN) := by
    rw [hs, Finset.card_product, Finset.card_product, hkc, Finset.card_range]
  have hsne : s.Nonempty := by
    rw [← Finset.card_pos, hscard]
    have : 0 < K := hK1
    have := hxNpos
    positivity
  have hscardR : ((s.card : ℕ) : ℝ) = (pc.xN : ℝ) * (K : ℝ) ^ 2 := by
    rw [hscard]; push_cast; ring
  set Z := PMCQ.ZPPQ pc 1 with hZdef
  set f : ℕ × ℕ × ℕ → ℝ := fun p =>
    ((Q2.Mset pc).card : ℝ)⁻¹ * ∑ M ∈ (Q2.Mset pc), PMCQ.WPPQ pc ρ 1 (p.2.2 : ℤ) M p.1 p.2.1 with hf
  have hZ0 : Z ≠ 0 := by have : (1:ℝ) ≤ Z := hZ1; linarith
  have hsumeq : ∀ (g : ℕ → ℕ → ℕ → ℝ),
      ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, g k1 k2 x
        = ∑ p ∈ s, g p.1 p.2.1 p.2.2 := by
    intro g
    rw [hs, Finset.sum_product]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.sum_product]
  have hjw : ∀ k1 k2 x, x ∈ Finset.range pc.xN →
      ∑ M ∈ (Q2.Mset pc), PMCQ.jwPPQ pc ρ (x : ℤ) M k1 k2
        = f (k1, k2, x) / Z / ((pc.xN : ℝ) * (K : ℝ) ^ 2) := by
    intro k1 k2 x hx
    have hx' : 0 ≤ (x : ℤ) ∧ (x : ℤ) < (pc.xN : ℤ) := by
      rw [Finset.mem_range] at hx
      exact ⟨by positivity, by exact_mod_cast hx⟩
    simp only [PMCQ.jwPPQ, PMCQ.WextPPQ, if_pos hx', hf]
    rw [← Finset.sum_div, ← Finset.sum_div]
    have hX0 : (pc.xN : ℝ) ≠ 0 := by exact_mod_cast hxNpos.ne'
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    by_cases hc : ((Q2.Mset pc).card : ℝ) = 0
    · simp [hc]
    · have hKK : pc.K = K := rfl
      have hZZ : PMCQ.ZPPQ pc 1 = Z := rfl
      rw [hKK, hZZ]
      field_simp
  have hS : ((s.card : ℝ))⁻¹ * ∑ p ∈ s, (f p - Z) ^ 2 ≤ C * ((b : ℝ) ^ ν) ^ (-c1) := by
    rw [hscardR, ← hsumeq (fun k1 k2 x => (f (k1, k2, x) - Z) ^ 2)]
    exact h4'
  obtain ⟨hm1, hm2⟩ := claimP_mass_core s hsne f Z _ hZ1 hS
  have hsq : Real.sqrt (C * ((b : ℝ) ^ ν) ^ (-c1))
      = Real.sqrt C * ((b : ℝ) ^ ν) ^ (-(c1 / 2)) := by
    rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow (((b : ℝ) ^ ν) ^ (-c1)),
      ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  rw [hsq] at hm1 hm2
  have hNr : (0 : ℝ) < (pc.xN : ℝ) * (K : ℝ) ^ 2 := by
    have : (0:ℝ) < pc.xN := by exact_mod_cast hxNpos
    have : (0:ℝ) < K := by exact_mod_cast hK1
    positivity
  rw [hscardR] at hm1 hm2
  constructor
  · have e1 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ (Q2.Mset pc), PMCQ.jwPPQ pc ρ (x : ℤ) M k1 k2 - 1
        = ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ * ∑ p ∈ s, (f p / Z - 1) := by
      rw [hsumeq (fun k1 k2 x => ∑ M ∈ (Q2.Mset pc), PMCQ.jwPPQ pc ρ (x : ℤ) M k1 k2)]
      rw [Finset.sum_congr rfl (fun p hp => by
        have hx : p.2.2 ∈ Finset.range pc.xN := (Finset.mem_product.1 (Finset.mem_product.1 hp).2).2
        exact hjw p.1 p.2.1 p.2.2 hx), Finset.sum_sub_distrib]
      have hc : ∑ p ∈ s, (1:ℝ) = (pc.xN : ℝ) * (K : ℝ) ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact hscardR
      rw [hc, ← Finset.sum_div]
      field_simp
    show |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ (Q2.Mset pc), PMCQ.jwPPQ pc ρ (x : ℤ) M k1 k2 - 1| ≤ _
    rw [e1]; exact hm1
  · have e2 : ∀ p ∈ s,
        |∑ M ∈ (Q2.Mset pc), PMCQ.jwPPQ pc ρ (p.2.2 : ℤ) M p.1 p.2.1 - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹|
          = ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ * |f p / Z - 1| := by
      intro p hp
      have hx : p.2.2 ∈ Finset.range pc.xN := (Finset.mem_product.1 (Finset.mem_product.1 hp).2).2
      rw [hjw p.1 p.2.1 p.2.2 hx]
      have : f p / Z / ((pc.xN : ℝ) * (K : ℝ) ^ 2) - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹
          = ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ * (f p / Z - 1) := by ring
      rw [this, abs_mul, abs_of_pos (inv_pos.mpr hNr)]
    show ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          |∑ M ∈ (Q2.Mset pc), PMCQ.jwPPQ pc ρ (x : ℤ) M k1 k2 - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹| ≤ _
    rw [hsumeq (fun k1 k2 x => |∑ M ∈ (Q2.Mset pc), PMCQ.jwPPQ pc ρ (x : ℤ) M k1 k2
        - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹|), Finset.sum_congr rfl e2, ← Finset.mul_sum]
    exact hm2

/-- **The `d = 2` pair skeleton, current state** (PROVED): `MCPair` for every quadratic `P` from
`Eq4MCPQ`, `StabilityMCPQ`, `HighMCPQ`, `Eq9MCPQ`, `BlockDelMCPQ`. -/
theorem mcPairQ_of_open3 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (h4 : Eq4MCPQ b 2 q u) (hSt : StabilityMCPQ b 2 q u) (hH : HighMCPQ b γ 0 q u)
    (h9 : Eq9MCPQ b q u) (hbd : BlockDelMCPQ b hb γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPairQ_of_open2 b hb γ hγ q u hu (margMCPQ_of_eq4 b hb 2 q u hu h4) hSt hH h9 hbd

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.margMCPQ_of_eq4
#print axioms H4P.HL.UR.DC.IntMCPQ.mcPairQ_of_open3
