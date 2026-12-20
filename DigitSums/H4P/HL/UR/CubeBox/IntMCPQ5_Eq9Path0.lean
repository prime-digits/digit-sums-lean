import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ5_Eq9Asm
import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ2_Law
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq9T3c
import DigitSums.H4.IntPQUniformEq9D

/-!
# App. G, `d = 2` pairs (IntMCPQ5): path-`0` tests reduce to the PUBLIC `d = 2` pair transfer

At `d = 2` the family law weight is the public `Q2` pair weight (`IntMCPQ2_Law.jwPPQ_eq_jw`), so
the `(k₁, k₂, x, M, u)`-part of the family law of an event of `z₀ = x + Σ q_h u_h` is EXACTLY the
public `claimPQ_eq9_tmass`, and the public uniform transfer `H4.IntPQU.transferQU_holds` applies
verbatim (no `d = 2` port of `IntMCPD_Eq9Transfer` is needed).

PROVED here:
* `PMCQ9.drawsQ_le` (label draws are sub-probabilities, `d = 2` law);
* **`PMCQ9.smass_le_tmassQ`**: a test implied by an event of `(k₁, k₂, z₀)` has family failing
  mass at most the PUBLIC `claimPQ_eq9_tmass` of that event (`d = 2`, `K ≥ 1`);
* `PMCQ9.aPPQ_zero`: the path-`0` slope of label `(false, ι)` is `labPG P ρ k₁ ι` at `z₀`;
* `PMCQ9.labPG_eval_deg2`: `labPG P ρ k ι` at `z` is the public slope `(Q_k)'` at `z + ρ_ι`;
* **`eq9_transferMCPQ`**: the family transfer at `d = 2` (from `transferQU_holds`): failing
  mass of any path-`0`-type test `≤` uniform count of its event `+ C X^{-c}`, `c` before `P`,
  uniformly in the offsets `ρ`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

namespace PMCQ9

theorem drawsQ_le (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
    (hs : PMC.SchedOKPP pc s) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) :
    ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, PMCQ.lawWPPQ pc ρ s x M k1 k2 u t t'
      ≤ PMCQ.jwPPQ pc ρ x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ := by
  have hs' : pc.base.SchedOK s.toSched := hs
  have hjw := PMCQ.jwPPQ_nonneg pc ρ x M k1 k2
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
  have hA0 : 0 ≤ PMCQ.jwPPQ pc ρ x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ :=
    mul_nonneg hjw (Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
  calc ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, PMCQ.lawWPPQ pc ρ s x M k1 k2 u t t'
      = (PMCQ.jwPPQ pc ρ x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
        ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, ∏ i,
          ((PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw
          (s.band i) M (s.hi i) (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
          (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t' i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        rfl
    _ ≤ (PMCQ.jwPPQ pc ρ x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) * 1 :=
        mul_le_mul_of_nonneg_left (hdraw u) hA0
    _ = _ := mul_one _

/-- **PROVED**: a test implied by an event of `(k₁, k₂, z₀)` has family failing mass at most
the PUBLIC `d = 2` pair `tmass` of that event. -/
theorem smass_le_tmassQ (pc : PCtx) (hd2 : pc.P.natDegree = 2) (hK : 1 ≤ pc.K) {q : ℕ}
    (ρ : (Fin q → Bool) → ℤ) {N : ℕ}
    (s : PMSched pc.H N q) (hs : PMC.SchedOKPP pc s)
    (Q : ℤ → ℕ → ℕ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (F : ℕ → ℕ → ℤ → Prop)
    (h : ∀ x M k1 k2 u t t', F k1 k2 ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) →
      Q x M k1 k2 u t t') :
    smass pc ρ s Q ≤ claimPQ_eq9_tmass pc F := by
  unfold smass claimPQ_eq9_tmass
  refine sum_le_sum fun k1 hk1 => sum_le_sum fun k2 hk2 => sum_le_sum fun x _ =>
    sum_le_sum fun M _ => sum_le_sum fun u _ => ?_
  have hk1' : k1 ≠ 0 := by
    have : pc.K ≤ k1 := (Finset.mem_Ico.1 hk1).1
    omega
  have hk2' : k2 ≠ 0 := by
    have : pc.K ≤ k2 := (Finset.mem_Ico.1 hk2).1
    omega
  by_cases hF : F k1 k2 ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ))
  · rw [if_pos hF]
    refine le_of_eq (Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun t' _ => ?_)
    rw [if_pos (h x M k1 k2 u t t' hF)]
  · rw [if_neg hF, ← jwPPQ_eq_jw pc hd2 ρ (x : ℤ) M k1 k2 hk1' hk2']
    refine le_trans (sum_le_sum fun t _ => sum_le_sum fun t' _ => ?_)
      (drawsQ_le pc ρ s hs x M k1 k2 u)
    split_ifs
    · exact PMCQ.lawWPPQ_nonneg pc ρ s _ _ _ _ _ _ _
    · exact le_rfl

/-- the path-`0` slope of the label `(false, ι)` is `labPG P ρ k₁ ι` at `z₀`. -/
theorem aPPQ_zero (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
    (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (i : Bool) (ι : Fin q → Bool) :
    aPP pc ρ s x M k1 k2 u t t' (fun _ => false) i ι =
      (((labPG pc.P ρ (kOf k1 k2 i) ι).eval
        (x + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) : ℤ) : ℝ) := by
  unfold aPP
  rw [IntMCP.PMC9.zc_false]
  rfl

/-- `labPG P ρ k ι` at `z` is the public slope `(Q_k)'` at `z + ρ_ι`. -/
theorem labPG_eval_shift (P : ℤ[X]) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (k : ℕ)
    (ι : Fin q → Bool) (z : ℤ) :
    (labPG P ρ k ι).eval z = (derivative (Pk P k)).eval (z + ρ ι) := by
  unfold labPG
  simp only [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]
  simp only [eval_comp, eval_add, eval_X, eval_C]

end PMCQ9

/-- **PROVED**: the `d = 2` pair-family transfer, uniformly in the offsets `ρ`, read off the public
`transferQU_holds`: the family failing mass of any test implied by an event `F` of
`(k₁, k₂, z₀)` is at most the uniform count of `¬ F` plus `C X^{-c}`, `c` before `P`. -/
theorem eq9_transferMCPQ (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (u : ℝ) (hu : 0 < u) :
    PRegimeQU 2 (fun pp => ∃ c : ℝ, 0 < c ∧ ForPPU b 2 u pp (fun P pcs =>
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ ρ : (Fin q → Bool) → ℤ, ∀ N : ℕ, ∀ s : PMSched (pcs ν K).H N q,
        PMC.SchedOKPP (pcs ν K) s →
        ∀ (Q : ℤ → ℕ → ℕ → ℕ → (Fin (pcs ν K).H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
          (F : ℕ → ℕ → ℤ → Prop),
        (∀ x M k1 k2 uu t t', F k1 k2 ((x : ℤ) + ∑ h : Fin (pcs ν K).H,
            (pcs ν K).base.q h M * (uu h : ℤ)) → Q x M k1 k2 uu t t') →
        PMCQ9.smass (pcs ν K) ρ s Q ≤ (∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox,
          (((Finset.range (pcs ν K).xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ)) /
          (((pcs ν K).xN : ℝ) * ((pcs ν K).K : ℝ) ^ 2) + C * (pcs ν K).Xr ^ (-c))) := by
  refine pregimeQU_mono (transferQU_holds b hb 2 rfl u hu) ?_
  rintro pp ⟨c, hc, H⟩
  refine ⟨c, hc, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HT⟩ := H P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C, hC, ν0, fun ν hν K hK ρ N s hs Q F hQF => ?_⟩
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  exact (PMCQ9.smass_le_tmassQ ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ hPd hK1 ρ s hs
    Q F hQF).trans (HT ν hν K hK F)

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ9.drawsQ_le
#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ9.smass_le_tmassQ
#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ9.aPPQ_zero
#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ9.labPG_eval_shift
#print axioms H4P.HL.UR.DC.IntMCPQ.eq9_transferMCPQ
