import DigitSums.H4P.HL.UR.CubeBox.IntMCPLow
import DigitSums.H4.IntPC_law_mass

/-!
# App. G, pairs: law mass from mass (the `claimP_law_mass` proof for the family)

* `lawMassPP_le` (PROVED): the family sampling law on `x ∈ [X, 2bX)` has mass at most the
  `(k₁, k₂, x, M)`-mass of the `S⁺` pair law (each label's draw law (8) is a sub-probability on
  `[0, G_h)`, `G_h` of the base: `labC` changes `P` only).
* `MassMCPP` (OPEN, closed `Prop`): the `S⁺` pair law has total mass `1 + O(X^{-c})` (the first
  half of `MassPU` for `jwPP`; it follows from the `S⁺` pair (4) as `massPU_holds` from
  `eq4PU_holds`).
* `lawMassMCPP_of_mass : MassMCPP → LawMassMCPP` (PROVED), `mcPair_of_open'` (PROVED).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCP

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

theorem labC_dl1 (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (k : ℕ) (ι : Fin q → Bool)
    (hb : Fin pc.H) (M p : ℕ) (c : ℤ) :
    ∑ t ∈ Finset.range (pc.base.G hb), (PMC.labC pc ρ k ι).dlaw hb M p c t ≤ 1 :=
  claimP_law_mass_dl1 (PMC.labC pc ρ k ι) hb M p c

theorem lawMassPP_le (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
    (hs : PMC.SchedOKPP pc s) :
    PMC.lawMassPP pc ρ s ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      ∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ x M k1 k2 := by
  have hs' : pc.base.SchedOK s.toSched := hs
  have hux : ∀ (x : ℤ) (M k1 k2 : ℕ), ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
      PMC.lawWPP pc ρ s x M k1 k2 u t t' ≤ PMC.jwPP pc ρ x M k1 k2 := by
    intro x M k1 k2
    have hjw := jwPP_nonneg pc ρ x M k1 k2
    have hdraw : ∀ (u : Fin pc.H → ℕ),
        ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, ∏ i, ((PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M
            (s.hi i) (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
          (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t' i)) ≤ 1 := by
      intro u
      refine claim_law_mass_abs (fun i => Finset.range (pc.base.G (s.band i)))
        (fun i => (s.band i : ℕ))
        (fun i t t' => (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
          (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t' i))
        (fun i t t' => mul_nonneg (Ctx.dlaw_nonneg _ _ _ _ _ _) (Ctx.dlaw_nonneg _ _ _ _ _ _))
        ?_ ?_
      · intro i t t' t2 t2' h
        have hc : pc.base.cornerPos s.toSched x M u t t' i
            = pc.base.cornerPos s.toSched x M u t2 t2' i := by
          unfold Ctx.cornerPos
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : s.corner i j = true
          · have hlt := (hs' i).2.2.2.2 j hj
            have := h j (Or.inl (by exact_mod_cast hlt))
            simp [hj, this.1, this.2]
          · simp [hj]
        rw [hc, (h i (Or.inr rfl)).1, (h i (Or.inr rfl)).2]
      · intro i t t'
        have hc : ∀ a b, pc.base.cornerPos s.toSched x M u (Function.update t i a)
            (Function.update t' i b) i = pc.base.cornerPos s.toSched x M u t t' i := by
          intro a b
          unfold Ctx.cornerPos
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · subst hji
            have : s.corner j j = false := by
              by_contra hh
              have := (hs' j).2.2.2.2 j (by simpa using hh)
              exact lt_irrefl _ this
            simp [this]
          · simp [Function.update_of_ne hji]
        simp only [hc, Function.update_self]
        rw [← Finset.sum_mul_sum]
        exact mul_le_one₀ (labC_dl1 pc ρ _ _ _ _ _ _)
          (Finset.sum_nonneg fun _ _ => Ctx.dlaw_nonneg _ _ _ _ _ _)
          (labC_dl1 pc ρ _ _ _ _ _ _)
    have hA : ∀ u, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, PMC.lawWPP pc ρ s x M k1 k2 u t t'
        ≤ PMC.jwPP pc ρ x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ := by
      intro u
      have hA0 : 0 ≤ PMC.jwPP pc ρ x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ :=
        mul_nonneg hjw (Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
      calc ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, PMC.lawWPP pc ρ s x M k1 k2 u t t'
          = (PMC.jwPP pc ρ x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
            ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, ∏ i, ((PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw
              (s.band i) M (s.hi i) (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
              (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
                (pc.base.cornerPos s.toSched x M u t t' i) (t' i)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            rfl
        _ ≤ (PMC.jwPP pc ρ x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) * 1 :=
            mul_le_mul_of_nonneg_left (hdraw u) hA0
        _ = _ := mul_one _
    have hsumu : ∑ u ∈ pc.base.ubox, ∏ h : Fin pc.base.H, ((pc.base.R h : ℝ))⁻¹ ≤ 1 := by
      unfold Ctx.ubox
      rw [← Finset.prod_univ_sum (ι := Fin pc.base.H) (fun h => Finset.range (pc.base.R h))
        (fun h (_ : ℕ) => ((pc.base.R h : ℝ))⁻¹)]
      refine Finset.prod_le_one₀ (fun h _ => ?_) fun h _ => ?_
      · exact Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
      · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        by_cases h0 : (pc.base.R h : ℝ) = 0
        · simp [h0]
        · rw [mul_inv_cancel₀ h0]
    calc ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, PMC.lawWPP pc ρ s x M k1 k2 u t t'
        ≤ ∑ u ∈ pc.base.ubox, PMC.jwPP pc ρ x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ :=
          Finset.sum_le_sum fun u _ => hA u
      _ = PMC.jwPP pc ρ x M k1 k2 * ∑ u ∈ pc.base.ubox, ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ PMC.jwPP pc ρ x M k1 k2 * 1 := mul_le_mul_of_nonneg_left hsumu hjw
      _ = _ := mul_one _
  unfold PMC.lawMassPP
  refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
  calc _ ≤ ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ (x : ℤ) M k1 k2 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hux x M k1 k2
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
          Finset.sum_nonneg fun M _ => jwPP_nonneg pc ρ _ _ _ _
        intro x hx
        simp only [PCtx.xret, PCtx.xN, Finset.mem_Ico, Finset.mem_range] at hx ⊢
        have h2 : 2 * pc.b * pc.Xn ≤ 4 * pc.b * pc.Xn := by
          nlinarith [Nat.zero_le (pc.b * pc.Xn)]
        omega

/-- the `S⁺` pair law has total mass `1 + O(X^{-c})` (savings and `η` before `P`). OPEN. -/
def MassMCPP (b d q : ℕ) (u : ℝ) : Prop :=
  PRegimeUP d (fun pp => ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPPU b d u pp (fun P pcs =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ →
        |∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
            ∑ M ∈ (pcs ν K).base.Mset, PMC.jwPP (pcs ν K) ρ x M k1 k2 - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- **PROVED**: law mass from mass (the `claimP_law_mass_holds` proof). -/
theorem lawMassMCPP_of_mass (b : ℕ) (hb : 2 ≤ b) (d q : ℕ) (u : ℝ) (h : MassMCPP b d q u) :
    LawMassMCPP b d q u := by
  refine pregimeUP_mono h ?_
  rintro pp ⟨c, hc, η, hη, F⟩
  refine ⟨η, hη, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hB Nmax
  obtain ⟨C, hC, ν0, H⟩ := F P hPd hlead CP hCP ν1 bands hB
  have hlim : Filter.Tendsto (fun ν : ℕ => C * ((b : ℝ) ^ ν) ^ (-c)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun ν : ℕ => (b : ℝ) ^ ν) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hb)
    have h2 := (tendsto_rpow_neg_atTop hc).comp h1
    simpa using h2.const_mul C
  obtain ⟨ν3, H3⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  refine ⟨max ν0 ν3, fun ν hν K hK ρ hρ N _ s hs => ?_⟩
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hν3 : ν3 ≤ ν := le_trans (le_max_right _ _) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hm := H ν hν0 K hK ρ hρ
  have hl := lawMassPP_le pc ρ s hs
  have h3 := H3 ν hν3
  have hmm : (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      ∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ (x : ℤ) M k1 k2) ≤ 2 := by
    have := (abs_le.1 hm).2
    linarith
  exact le_trans hl hmm

/-- **The pair skeleton, current state** (`d ≥ 3`): `MCPair` (saving and offset exponent before
`P`) from `SamplingMCPP`, `HighMCPP`, `Eq9MCPP`, `BlockDelMCPP`, `MassMCPP`. -/
theorem mcPair_of_open' (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hS : SamplingMCPP b d γ 0 q u) (hH : HighMCPP b d γ 0 q u) (h9 : Eq9MCPP b d q u)
    (hbd : BlockDelMCPP b hb d γ 0 q u) (hm : MassMCPP b d q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_of_open b hb d hd γ hγ q u hu hS hH h9 hbd (lawMassMCPP_of_mass b hb d q u hm)

end

end H4P.HL.UR.DC.IntMCP

#print axioms H4P.HL.UR.DC.IntMCP.labC_dl1
#print axioms H4P.HL.UR.DC.IntMCP.lawMassPP_le
#print axioms H4P.HL.UR.DC.IntMCP.lawMassMCPP_of_mass
#print axioms H4P.HL.UR.DC.IntMCP.mcPair_of_open'
