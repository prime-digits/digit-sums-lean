import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_HighCauchy
import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ3_Main
import DigitSums.H4.IntPQC_high_bands_deleted

/-!
# App. G, pairs in degree `d = 2` (IntMCPQ4): `HCauchyMCPQ` PROVED

Port of `IntMCPD_HighCauchy` (`hCauchyMCPP_of_mass_ratio`, `hRatioMCPP_holds`) to the `d = 2`
pair law `PMCQ.jwPPQ` on `Q2.Mset`. The pointwise Cauchy step `IntMCPD.PH.cauchyPointPP` (draw law
`IntMCPD.PH.DPP` of the step's label, phases `FdPP`) does not read the outer law and is reused; the
stage-law lemmas (`lawKPQ_succ`, `reindexPQ`, `massStagePQ`, `massLePQ`, `cauchySumPQ`,
`cauchyCtPQ`) are generated from the `d ≥ 3` proofs by `d1220-scripts/mcpq4_hcauchy_xform.py`
(`lawKPP → lawKPQ`, `PhiPP → PhiPQ`, `PMC.jwPP → PMCQ.jwPPQ`, `pc.base.Mset → Q2.Mset pc`).

* `HRatioMCPQ` (`G_h/R_h ≤ C X^{-c}`, `PRegimeQU 2`): **`hRatioMCPQ_holds`** (PROVED: band count
  `claimPQ_high_bands_deleted_Hbound`, ratio `claimP_high_bands_deleted_ratio_ct`);
* **`hCauchyMCPQ_of_mass_ratio`**: `MassMCPQ → HRatioMCPQ → HCauchyMCPQ`;
* **`hCauchyMCPQ_holds : HCauchyMCPQ b γ q u`** (`b ≥ 2`, `u > 0`; mass `massMCPQ_holds`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

namespace PHQ

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

theorem lawKPQ_zero {N : ℕ} (s : PMSched pc.H N q) (k : Fin N)
    (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ)
    (h : ¬(t k = 0 ∧ t' k = 0)) :
    lawKPQ pc ρ s k x M k1 k2 u t t' = 0 := by
  unfold lawKPQ
  rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [if_neg (lt_irrefl _), if_neg h]), mul_zero]


theorem lawKPQ_succ {N : ℕ} (s : PMSched pc.H N q)
    (hOK : pc.base.SchedOK s.toSched) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j)
    (k : Fin N) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ)
    (ht : t k = 0) (ht' : t' k = 0) (a b : ℕ) :
    lawKPQ pc ρ s ((k : ℕ) + 1) x M k1 k2 u (Function.update t k a) (Function.update t' k b) =
      lawKPQ pc ρ s k x M k1 k2 u t t' * IntMCPD.PH.DPP pc ρ s k x M k1 k2 u t t' a *
        IntMCPD.PH.DPP pc ρ s k x M k1 k2 u t t' b := by
  unfold lawKPQ IntMCPD.PH.DPP
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  rw [if_pos (Nat.lt_succ_self _), if_neg (lt_irrefl _), if_pos ⟨ht, ht'⟩,
    Function.update_self, Function.update_self,
    claim_high_bands_deleted_cornerPos_update pc.base s.toSched k k
      (claim_high_bands_deleted_corner_ne pc.base s.toSched hOK hsort k k le_rfl) x M u t t' a b]
  have hrest : ∏ i ∈ Finset.univ.erase k, (if (i : ℕ) < (k : ℕ) + 1 then
        (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
          (pc.base.cornerPos s.toSched x M u (Function.update t k a) (Function.update t' k b) i)
            (Function.update t k a i) *
        (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
          (pc.base.cornerPos s.toSched x M u (Function.update t k a) (Function.update t' k b) i)
            (Function.update t' k b i)
      else if Function.update t k a i = 0 ∧ Function.update t' k b i = 0 then 1 else 0)
      = ∏ i ∈ Finset.univ.erase k, (if (i : ℕ) < (k : ℕ) then
        (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
          (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
        (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
          (pc.base.cornerPos s.toSched x M u t t' i) (t' i)
      else if t i = 0 ∧ t' i = 0 then 1 else 0) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ k := Finset.ne_of_mem_erase hi
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
    by_cases hlt : (i : ℕ) < k
    · rw [if_pos (by omega), if_pos hlt,
        claim_high_bands_deleted_cornerPos_update pc.base s.toSched i k
          (claim_high_bands_deleted_corner_ne pc.base s.toSched hOK hsort i k
            (Fin.le_def.2 hlt.le)) x M u t t' a b]
    · have : ¬ ((i : ℕ) < (k : ℕ) + 1) := by
        have : (i : ℕ) ≠ k := fun h => hne (Fin.ext h)
        omega
      rw [if_neg this, if_neg hlt]
  rw [hrest]
  ring


theorem reindexPQ (hG : ∀ h, 1 ≤ pc.base.G h) {N : ℕ} (s : PMSched pc.H N q)
    (hOK : pc.base.SchedOK s.toSched) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j)
    (k : Fin N) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.base.H → ℕ)
    (F : (Fin N → ℕ) → (Fin N → ℕ) → ℝ) :
    ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
        lawKPQ pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' * F t t' =
      ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, lawKPQ pc ρ s k x M k1 k2 u t t' *
        ∑ a ∈ Finset.range (pc.base.G (s.band k)), ∑ b ∈ Finset.range (pc.base.G (s.band k)),
          IntMCPD.PH.DPP pc ρ s k x M k1 k2 u t t' a * IntMCPD.PH.DPP pc ρ s k x M k1 k2 u t t' b *
            F (Function.update t k a) (Function.update t' k b) := by
  set S : Fin N → Finset ℕ := fun i => Finset.range (pc.base.G (s.band i)) with hS
  have htb : PMC.tboxPP pc s = Fintype.piFinset S := rfl
  set S0 := Function.update S k {0} with hS0
  have hmem0 : ∀ t ∈ Fintype.piFinset S0, t k = 0 := by
    intro t ht
    have := (Fintype.mem_piFinset.1 ht) k
    simpa [hS0] using this
  have h0S : (0 : ℕ) ∈ S k := by
    simp only [hS, Finset.mem_range]; exact hG _
  have hSk : S k = Finset.range (pc.base.G (s.band k)) := rfl
  rw [htb, ← hSk]
  have hLHS : ∑ t ∈ Fintype.piFinset S, ∑ t' ∈ Fintype.piFinset S,
        lawKPQ pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' * F t t'
      = ∑ t0 ∈ Fintype.piFinset S0, ∑ a ∈ S k, ∑ t0' ∈ Fintype.piFinset S0, ∑ b ∈ S k,
            lawKPQ pc ρ s k x M k1 k2 u t0 t0' * IntMCPD.PH.DPP pc ρ s k x M k1 k2 u t0 t0' a *
              IntMCPD.PH.DPP pc ρ s k x M k1 k2 u t0 t0' b *
                F (Function.update t0 k a) (Function.update t0' k b) := by
    rw [claim_high_bands_deleted_decomp S k]
    refine Finset.sum_congr rfl fun t0 ht0 => Finset.sum_congr rfl fun a _ => ?_
    rw [claim_high_bands_deleted_decomp S k]
    refine Finset.sum_congr rfl fun t0' ht0' => Finset.sum_congr rfl fun b _ => ?_
    rw [lawKPQ_succ pc ρ s hOK hsort k x M k1 k2 u t0 t0' (hmem0 t0 ht0) (hmem0 t0' ht0') a b]
  have hRHS : ∑ t ∈ Fintype.piFinset S, ∑ t' ∈ Fintype.piFinset S,
        lawKPQ pc ρ s k x M k1 k2 u t t' * ∑ a ∈ S k, ∑ b ∈ S k,
          IntMCPD.PH.DPP pc ρ s k x M k1 k2 u t t' a * IntMCPD.PH.DPP pc ρ s k x M k1 k2 u t t' b *
            F (Function.update t k a) (Function.update t' k b)
      = ∑ t0 ∈ Fintype.piFinset S0, ∑ t0' ∈ Fintype.piFinset S0,
          lawKPQ pc ρ s k x M k1 k2 u t0 t0' * ∑ a ∈ S k, ∑ b ∈ S k,
            IntMCPD.PH.DPP pc ρ s k x M k1 k2 u t0 t0' a * IntMCPD.PH.DPP pc ρ s k x M k1 k2 u t0 t0' b *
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
        rw [lawKPQ_zero pc ρ s k x M k1 k2 u _ _ (by simp [Function.update_self, hb']), zero_mul]
      · intro h; exact absurd h0S h
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun t' _ => ?_
      rw [lawKPQ_zero pc ρ s k x M k1 k2 u _ _ (by simp [Function.update_self, ha']), zero_mul]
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


theorem lawKPQ0 {N : ℕ} (s : PMSched pc.H N q) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ) :
    lawKPQ pc ρ s 0 x M k1 k2 u t t' =
      PMCQ.jwPPQ pc ρ x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
        (if t = 0 ∧ t' = 0 then 1 else 0) := by
  unfold lawKPQ
  simp only [Nat.not_lt_zero, if_false]
  rw [Fintype.prod_boole]
  congr 2
  simp [funext_iff, forall_and]


theorem mass0PQ (hR : ∀ h, 1 ≤ pc.base.R h) (hG : ∀ h, 1 ≤ pc.base.G h)
    {N : ℕ} (s : PMSched pc.H N q) (x : ℤ) (M k1 k2 : ℕ) :
    ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
      lawKPQ pc ρ s 0 x M k1 k2 u t t' = PMCQ.jwPPQ pc ρ x M k1 k2 := by
  have h0t : (0 : Fin N → ℕ) ∈ PMC.tboxPP pc s := by
    unfold PMC.tboxPP; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  have hRne : (∏ h : Fin pc.H, (pc.base.R h : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun h _ => by have := hR h; positivity
  simp only [lawKPQ0]
  have hts : ∀ c : ℝ, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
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
  have e : (∏ x : Fin pc.base.H, (pc.base.R x : ℝ)) = ∏ h : Fin pc.H, (pc.base.R h : ℝ) := rfl
  rw [e]
  field_simp


theorem massStagePQ (hR : ∀ h, 1 ≤ pc.base.R h)
    (hG : ∀ h, 1 ≤ pc.base.G h) {N : ℕ} (s : PMSched pc.H N q)
    (hOK : pc.base.SchedOK s.toSched)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (x : ℤ) (M k1 k2 : ℕ) :
    ∀ k ≤ N, ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
      lawKPQ pc ρ s k x M k1 k2 u t t' = PMCQ.jwPPQ pc ρ x M k1 k2 := by
  intro k
  induction k with
  | zero => intro _; exact mass0PQ pc ρ hR hG s x M k1 k2
  | succ k ih =>
    intro hk
    rw [← ih (by omega)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
          lawKPQ pc ρ s (k + 1) x M k1 k2 u t t' * 1 =
        ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, lawKPQ pc ρ s k x M k1 k2 u t t' *
          ∑ a ∈ Finset.range (pc.base.G (s.band ⟨k, by omega⟩)),
            ∑ b ∈ Finset.range (pc.base.G (s.band ⟨k, by omega⟩)),
              IntMCPD.PH.DPP pc ρ s ⟨k, by omega⟩ x M k1 k2 u t t' a *
                IntMCPD.PH.DPP pc ρ s ⟨k, by omega⟩ x M k1 k2 u t t' b * 1 :=
      reindexPQ pc ρ hG s hOK hsort ⟨k, by omega⟩ x M k1 k2 u (fun _ _ => 1)
    simp only [mul_one] at e
    rw [e]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    rw [← Finset.sum_mul_sum, IntMCPD.PH.DPP_sum pc ρ hG, mul_one, mul_one]


theorem massLePQ (hR : ∀ h, 1 ≤ pc.base.R h) (hG : ∀ h, 1 ≤ pc.base.G h)
    (hjw : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
      PMCQ.jwPPQ pc ρ x M k1 k2 ≤ 2) {N : ℕ}
    (s : PMSched pc.H N q) (hOK : pc.base.SchedOK s.toSched)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : ℕ) (hk : k ≤ N) :
    ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, ∑ u ∈ pc.base.ubox,
      ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, lawKPQ pc ρ s k x M k1 k2 u t t' ≤ 2 := by
  refine le_trans ?_ hjw
  refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ =>
    massStagePQ pc ρ hR hG s hOK hsort x M k1 k2 k hk)) ?_
  have hsub : pc.xret ⊆ Finset.range pc.xN := by
    intro x hx
    simp only [PCtx.xret, Finset.mem_Ico] at hx
    simp only [Finset.mem_range, PCtx.xN]
    have : 2 * pc.b * pc.Xn ≤ 4 * pc.b * pc.Xn := by
      have := Nat.zero_le (pc.b * pc.Xn); nlinarith
    omega
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
    Finset.sum_nonneg fun M _ => PMCQ.jwPPQ_nonneg pc ρ _ M k1 k2


theorem cauchySumPQ (hR : ∀ h, 1 ≤ pc.base.R h)
    (hG : ∀ h, 1 ≤ pc.base.G h) (hY : 1 ≤ pc.base.Y) {N : ℕ} (s : PMSched pc.H N q) (hOK : pc.base.SchedOK s.toSched)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N)
    (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rp : ℝ[X]) (k1 k2 : ℕ)
    (x : ℤ) (M : ℕ) (u : Fin pc.base.H → ℕ) (hu : u ∈ pc.base.ubox) :
    ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, lawKPQ pc ρ s k x M k1 k2 u t t' *
        ‖IntMCPD.PH.innerPP pc ρ s k k (s.band k) γ ε Rp x M k1 k2 u t t'‖ ^ 2
      ≤ ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, lawKPQ pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' *
          ‖IntMCPD.PH.innerPP pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rp x M k1 k2 u t t'‖
        + (∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, lawKPQ pc ρ s k x M k1 k2 u t t') *
          (16 * (pc.base.G (s.band k) : ℝ) / pc.base.R (s.band k)) := by
  rw [reindexPQ pc ρ hG s hOK hsort k x M k1 k2 u
    (fun t t' => ‖IntMCPD.PH.innerPP pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rp x M k1 k2 u t t'‖),
    Finset.sum_mul]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (IntMCPD.PH.cauchyPointPP pc ρ hR hG hY s hOK hsort k γ ε Rp k1 k2 x M u hu t t')
    (lawKPQ_nonneg pc ρ s k x M k1 k2 u t t')




theorem cauchyCtPQ (hR : ∀ h, 1 ≤ pc.base.R h)
    (hG : ∀ h, 1 ≤ pc.base.G h) (hY : 1 ≤ pc.base.Y)
    (hjw : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
      PMCQ.jwPPQ pc ρ x M k1 k2 ≤ 2) {N : ℕ}
    (s : PMSched pc.H N q) (hOK : pc.base.SchedOK s.toSched)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j)
    (k : Fin N) (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rf : ℕ → ℕ → ℝ[X]) :
    PhiPQ pc ρ s k k (s.band k) γ ε Rf ^ 2 ≤
      2 * (PhiPQ pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rf +
        2 * (16 * (pc.base.G (s.band k) : ℝ) / pc.base.R (s.band k))) := by
  set E : ℝ := 16 * (pc.base.G (s.band k) : ℝ) / pc.base.R (s.band k) with hE
  have hE0 : 0 ≤ E := by positivity
  set W := ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
      ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
        lawKPQ pc ρ s k x M k1 k2 u t t' with hW
  have hW2 : W ≤ 2 := massLePQ pc ρ hR hG hjw s hOK hsort k k.2.le
  set Q := ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
      ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
        lawKPQ pc ρ s k x M k1 k2 u t t' *
          ‖IntMCPD.PH.innerPP pc ρ s k k (s.band k) γ ε (Rf k1 k2) x M k1 k2 u t t'‖ ^ 2 with hQdef
  have hQ0 : 0 ≤ Q :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
        mul_nonneg (lawKPQ_nonneg pc ρ s k _ _ _ _ _ t t') (sq_nonneg _)
  have hQ : Q ≤ PhiPQ pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rf + W * E := by
    have h1 : Q ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
        ∑ u ∈ pc.base.ubox,
        (∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
          lawKPQ pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' *
            ‖IntMCPD.PH.innerPP pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε (Rf k1 k2) x M k1 k2 u t t'‖
        + (∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
            lawKPQ pc ρ s k x M k1 k2 u t t') * E) :=
      Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u hu =>
        cauchySumPQ pc ρ hR hG hY s hOK hsort k γ ε (Rf k1 k2) k1 k2 x M u hu
    refine h1.trans (le_of_eq ?_)
    rw [hW]
    unfold PhiPQ
    simp only [Finset.sum_add_distrib, Finset.sum_mul]
  have hCS : PhiPQ pc ρ s k k (s.band k) γ ε Rf ^ 2 ≤ W * Q := by
    have h := claim_high_bands_deleted_wcs
      (pc.kbox ×ˢ (pc.kbox ×ˢ (pc.xret ×ˢ (Q2.Mset pc ×ˢ (pc.base.ubox ×ˢ
        (PMC.tboxPP pc s ×ˢ PMC.tboxPP pc s))))))
      (fun p => lawKPQ pc ρ s k p.2.2.1 p.2.2.2.1 p.1 p.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2)
      (fun p => ‖IntMCPD.PH.innerPP pc ρ s k k (s.band k) γ ε (Rf p.1 p.2.1) p.2.2.1 p.2.2.2.1 p.1 p.2.1
        p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2‖)
      (fun p _ => lawKPQ_nonneg pc ρ s k _ _ _ _ _ _ _)
    simp only [Finset.sum_product] at h
    unfold PhiPQ
    rw [hW, hQdef]
    exact h
  have hP1 := PhiPQ_nonneg pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rf
  calc _ ≤ W * Q := hCS
    _ ≤ 2 * (PhiPQ pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rf + W * E) :=
        mul_le_mul hW2 hQ hQ0 (by norm_num)
    _ ≤ 2 * (PhiPQ pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rf + 2 * E) := by
        nlinarith [mul_le_mul_of_nonneg_right hW2 hE0]


end PHQ

/-- the band ratio `G_h/R_h` is power-small for the `d = 2` pair contexts (saving before `P`). -/
def HRatioMCPQ (b : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∃ c : ℝ, 0 < c ∧ ForPPU b 2 u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ h < (pcs ν K).H,
      ((pcs ν K).base.G h : ℝ) / (pcs ν K).base.R h ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

theorem pregimeQU_eta : PRegimeQU 2 (fun pp => 0 < pp.η1) := by
  intro m E hE a0 c0 l' ha hc0
  exact ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 h1 _ => ⟨1, one_pos, fun χ _ _ => h1⟩⟩⟩

set_option maxHeartbeats 2000000 in
/-- **PROVED**: `HCauchyMCPQ` from `MassMCPQ` and `HRatioMCPQ` (the `hCauchyMCPP_of_mass_ratio`
proof on the `Q2` base). -/
theorem hCauchyMCPQ_of_mass_ratio (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) (u : ℝ)
    (hMa : MassMCPQ b q u) (hRa : HRatioMCPQ b u) : HCauchyMCPQ b γ q u := by
  refine pregimeQU_mono (pregimeQU_and hMa (pregimeQU_and hRa pregimeQU_eta)) ?_
  rintro pp ⟨⟨cM, hcM, ηM, hηM, hMa'⟩, ⟨cr, hcr, hRa'⟩, hη1⟩ Nmax
  refine ⟨cr, hcr, ηM, hηM, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CM, _, νM, hMν⟩ := hMa' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cr, hCr, νR, hRν⟩ := hRa' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, hL⟩ := claim_high_bands_deleted_small b hb CM cM hcM
  refine ⟨2 + 64 * Cr, by linarith, max νM (max νR νL), fun ν hν K hK => ?_⟩
  have hνM : νM ≤ ν := le_trans (le_max_left _ _) hν
  have hνR : νR ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  intro Rf ρ hFam ε N hN s hsOK hsINT k hk
  have hb1 : 1 ≤ pc.base.b := by show 1 ≤ b; omega
  have hη : 0 ≤ pc.base.pr.η1 := hη1.le
  have hR := claim_high_bands_deleted_R_one_le pc.base hb1 hη
  have hG := claim_high_bands_deleted_G_one_le' pc.base hb1 hη
  have hY : 1 ≤ pc.base.Y := claim_high_bands_deleted_R_one_le pc.base hb1 hη _
  have hjw : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
      PMCQ.jwPPQ pc ρ x M k1 k2 ≤ 2 := by
    have hm := hMν ν hνM K hK ρ hFam
    have := (abs_le.1 hm).2
    have h3 := hL ν hνL
    linarith
  have hrat := hRν ν hνR K hK (s.band ⟨k, hk⟩) (s.band ⟨k, hk⟩).2
  have hstep := PHQ.cauchyCtPQ pc ρ hR hG hY hjw s hsOK hsINT.1 ⟨k, hk⟩ γ ε Rf
  have hhc : IntMCPD.PH.hcPP pc s k = (s.band ⟨k, hk⟩ : ℕ) := by
    unfold IntMCPD.PH.hcPP; rw [dif_pos hk]
  rw [hhc]
  have hXc : 0 ≤ ((b : ℝ) ^ ν) ^ (-cr) := Real.rpow_nonneg (by positivity) _
  have hP1 := PHQ.PhiPQ_nonneg pc ρ s (k + 1) k (s.band ⟨k, hk⟩) γ ε Rf
  have hE : 16 * (pc.base.G (s.band ⟨k, hk⟩) : ℝ) / pc.base.R (s.band ⟨k, hk⟩)
      ≤ 16 * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrat (by norm_num)
  refine hstep.trans ?_
  nlinarith [mul_nonneg hCr hP1, mul_nonneg hCr hXc]

set_option maxHeartbeats 2000000 in
/-- **PROVED**: `HRatioMCPQ` (`claimPQ_high_bands_deleted_Hbound`, `_ratio_ct`; `Hmax` and the
saving before `P`). -/
theorem hRatioMCPQ_holds (b : ℕ) (hb : 2 ≤ b) (u : ℝ) (hu : 0 < u) : HRatioMCPQ b u := by
  intro m E hE a0 c0 l' ha hc0
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ hχ _ => ?_⟩⟩⟩
  set Hmax : ℕ := ⌈4 * (3 * ((2 : ℕ) : ℝ) + 3) / (2 * lam 2 / (m : ℝ) ^ k)⌉₊ with hHmax
  set ηs : ℝ := (min 1 χ) ^ (2 * Hmax) * η1 with hηs
  have hχm : 0 < min 1 χ := lt_min one_pos hχ
  have hηs0 : 0 < ηs := by positivity
  refine ⟨ηs / 2, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νa, hνa⟩ := claimP_high_bands_deleted_tend b hb ηs hηs0 2
  refine ⟨2, by norm_num, ν1 + CP + 1 + νa, fun ν hν K hK h hh => ?_⟩
  have hB := hbands ν (by omega) K hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb (by omega : 1 ≤ ν) (Kok_one_le hb hu hK) hK.2
  have hH := claimPQ_high_bands_deleted_Hbound P (by omega)
    ((pwithCP ⟨m, E, a0, k, 0, η1, χ⟩ CP).at b ν K) hE.1 ν (tv b ν K) ht0 ht2 (bands ν K) hB
    (by show CP ≤ ν; omega) (by omega)
  have hH' : (bands ν K).H ≤ Hmax := by
    rw [hHmax]; rw [hPd] at hH; exact hH
  set pc : PCtx := ⟨b, P, (pwithCP ⟨m, E, a0, k, 0, η1, χ⟩ CP).at b ν K, ν, K, bands ν K⟩
    with hpc
  exact claimP_high_bands_deleted_ratio_ct pc.base hb Hmax hH' hη1 hχ (hνa ν (by omega)) h hh

/-- **PROVED**: the `d = 2` §6 Cauchy stage `HCauchyMCPQ` (`b ≥ 2`, `u > 0`). -/
theorem hCauchyMCPQ_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) (u : ℝ) (hu : 0 < u) :
    HCauchyMCPQ b γ q u :=
  hCauchyMCPQ_of_mass_ratio b hb γ q u (massMCPQ_holds b hb q u hu) (hRatioMCPQ_holds b hb u hu)

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.PHQ.cauchyCtPQ
#print axioms H4P.HL.UR.DC.IntMCPQ.hRatioMCPQ_holds
#print axioms H4P.HL.UR.DC.IntMCPQ.hCauchyMCPQ_of_mass_ratio
#print axioms H4P.HL.UR.DC.IntMCPQ.hCauchyMCPQ_holds
