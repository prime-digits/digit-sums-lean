import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Samp

/-!
# App. G, pairs (`d ≥ 3`): `MargMCPP` from the `S⁺` pair (4) (Duet D, 20 Dec)

* `Eq4MCPP` (OPEN, closed `Prop`): INT (4) for the `S⁺` pair weight `WPP` (both dilates, slot set
  `activePP`), the public `Eq4PU` statement with `W → WPP`, `Z → ZPP`, uniformly in the offsets
  `|ρ| ≤ X^η` (G3-CORNERS §18 rows "§4 (4)", "§4 (5)");
* **`margMCPP_of_eq4 : Eq4MCPP → MargMCPP`** (PROVED; the `massPU_holds` proof, saving `c1/2`);
* **`mcPair_of_open3`**: `Eq4MCPP`, `StabilityMCPP`, `HighMCPP`, `Eq9MCPP`, `BlockDelMCPP` → `MCPair`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

/-- INT (4) for the `S⁺` pair weight (`w ∈ {1, 4}`), with `ZPP 4 ≤ ZPP 1` and `1 ≤ ZPP 1`,
uniformly in the offsets. OPEN. -/
def Eq4MCPP (b d q : ℕ) (u : ℝ) : Prop :=
  PRegimeUP d (fun pp => ∃ c1 : ℝ, 0 < c1 ∧ ∃ η : ℝ, 0 < η ∧ ForPPU b d u pp (fun P pcs =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ →
        (∀ w ∈ ({1, 4} : Finset ℝ),
          (((pcs ν K).xN : ℝ) * (K : ℝ) ^ 2)⁻¹ *
            ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
              ((((pcs ν K).base.Mset.card : ℝ))⁻¹ * ∑ M ∈ (pcs ν K).base.Mset,
                PMC.WPP (pcs ν K) ρ w x M k1 k2 - PMC.ZPP (pcs ν K) w) ^ 2
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)) ∧
        PMC.ZPP (pcs ν K) 4 ≤ PMC.ZPP (pcs ν K) 1 ∧ 1 ≤ PMC.ZPP (pcs ν K) 1))

/-- **PROVED**: `MargMCPP` from `Eq4MCPP` (the `massPU_holds` proof, saving `c1/2`). -/
theorem margMCPP_of_eq4 (b : ℕ) (hb : 2 ≤ b) (d q : ℕ) (u : ℝ) (hu : 0 < u)
    (h4 : Eq4MCPP b d q u) : MargMCPP b d q u := by
  refine pregimeUP_mono h4 ?_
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
  set Z := PMC.ZPP pc 1 with hZdef
  set f : ℕ × ℕ × ℕ → ℝ := fun p =>
    (pc.base.Mset.card : ℝ)⁻¹ * ∑ M ∈ pc.base.Mset, PMC.WPP pc ρ 1 (p.2.2 : ℤ) M p.1 p.2.1 with hf
  have hZ0 : Z ≠ 0 := by have : (1:ℝ) ≤ Z := hZ1; linarith
  have hsumeq : ∀ (g : ℕ → ℕ → ℕ → ℝ),
      ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, g k1 k2 x
        = ∑ p ∈ s, g p.1 p.2.1 p.2.2 := by
    intro g
    rw [hs, Finset.sum_product]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.sum_product]
  have hjw : ∀ k1 k2 x, x ∈ Finset.range pc.xN →
      ∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ (x : ℤ) M k1 k2
        = f (k1, k2, x) / Z / ((pc.xN : ℝ) * (K : ℝ) ^ 2) := by
    intro k1 k2 x hx
    have hx' : 0 ≤ (x : ℤ) ∧ (x : ℤ) < (pc.xN : ℤ) := by
      rw [Finset.mem_range] at hx
      exact ⟨by positivity, by exact_mod_cast hx⟩
    simp only [PMC.jwPP, PMC.WextPP, if_pos hx', hf]
    rw [← Finset.sum_div, ← Finset.sum_div]
    have hX0 : (pc.xN : ℝ) ≠ 0 := by exact_mod_cast hxNpos.ne'
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    by_cases hc : (pc.base.Mset.card : ℝ) = 0
    · simp [hc]
    · have hKK : pc.K = K := rfl
      have hZZ : PMC.ZPP pc 1 = Z := rfl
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
          ∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ (x : ℤ) M k1 k2 - 1
        = ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ * ∑ p ∈ s, (f p / Z - 1) := by
      rw [hsumeq (fun k1 k2 x => ∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ (x : ℤ) M k1 k2)]
      rw [Finset.sum_congr rfl (fun p hp => by
        have hx : p.2.2 ∈ Finset.range pc.xN := (Finset.mem_product.1 (Finset.mem_product.1 hp).2).2
        exact hjw p.1 p.2.1 p.2.2 hx), Finset.sum_sub_distrib]
      have hc : ∑ p ∈ s, (1:ℝ) = (pc.xN : ℝ) * (K : ℝ) ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact hscardR
      rw [hc, ← Finset.sum_div]
      field_simp
    show |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ (x : ℤ) M k1 k2 - 1| ≤ _
    rw [e1]; exact hm1
  · have e2 : ∀ p ∈ s,
        |∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ (p.2.2 : ℤ) M p.1 p.2.1 - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹|
          = ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ * |f p / Z - 1| := by
      intro p hp
      have hx : p.2.2 ∈ Finset.range pc.xN := (Finset.mem_product.1 (Finset.mem_product.1 hp).2).2
      rw [hjw p.1 p.2.1 p.2.2 hx]
      have : f p / Z / ((pc.xN : ℝ) * (K : ℝ) ^ 2) - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹
          = ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ * (f p / Z - 1) := by ring
      rw [this, abs_mul, abs_of_pos (inv_pos.mpr hNr)]
    show ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          |∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ (x : ℤ) M k1 k2 - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹| ≤ _
    rw [hsumeq (fun k1 k2 x => |∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ (x : ℤ) M k1 k2
        - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹|), Finset.sum_congr rfl e2, ← Finset.mul_sum]
    exact hm2

/-- **`MCPair` for `d ≥ 3`, current state** (PROVED): from `Eq4MCPP`, `StabilityMCPP`,
`HighMCPP`, `Eq9MCPP`, `BlockDelMCPP`. -/
theorem mcPair_of_open3 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (h4 : Eq4MCPP b d q u) (hSt : StabilityMCPP b d q u) (hH : HighMCPP b d γ 0 q u)
    (h9 : Eq9MCPP b d q u) (hbd : BlockDelMCPP b hb d γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_of_open2 b hb d hd γ hγ q u hu (margMCPP_of_eq4 b hb d q u hu h4) hSt hH h9 hbd

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.margMCPP_of_eq4
#print axioms H4P.HL.UR.DC.IntMCPD.mcPair_of_open3
