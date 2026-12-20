import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_HighStart
import DigitSums.H4.IntPC_high_bands_deleted

/-!
# App. G, pairs (`d ≥ 3`): the §6 Cauchy stage for the pair corner family (port of `IntMCHighD`)

Per pair `(k₁, k₂)` the argument of `MC.cauchyPointP` is verbatim, with the draw law of step `k`
the law (8) of its label `(i, ι)` (`labC (kOf k1 k2 i) ι`, a probability on the base box
`[0, G_h)`), and the phase `FdPP` (norm one; its deletions before step `k` do not read `ω_k`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace PH

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

/-- the draw law of step `k` (its label's law (8)) at the outer point. -/
def DPP {N : ℕ} (s : PMSched pc.H N q) (k : Fin N) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ) (a : ℕ) : ℝ :=
  (PMC.labC pc ρ (kOf k1 k2 (s.lab k).1) (s.lab k).2).dlaw (s.band k) M (s.hi k)
    (pc.base.cornerPos s.toSched x M u t t' k) a

theorem lawKPP_zero {N : ℕ} (s : PMSched pc.H N q) (k : Fin N)
    (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ)
    (h : ¬(t k = 0 ∧ t' k = 0)) :
    lawKPP pc ρ s k x M k1 k2 u t t' = 0 := by
  unfold lawKPP
  rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [if_neg (lt_irrefl _), if_neg h]), mul_zero]

theorem lawKPP_succ {N : ℕ} (s : PMSched pc.H N q)
    (hOK : pc.base.SchedOK s.toSched) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j)
    (k : Fin N) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ)
    (ht : t k = 0) (ht' : t' k = 0) (a b : ℕ) :
    lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u (Function.update t k a) (Function.update t' k b) =
      lawKPP pc ρ s k x M k1 k2 u t t' * DPP pc ρ s k x M k1 k2 u t t' a *
        DPP pc ρ s k x M k1 k2 u t t' b := by
  unfold lawKPP DPP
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

theorem reindexPP (hG : ∀ h, 1 ≤ pc.base.G h) {N : ℕ} (s : PMSched pc.H N q)
    (hOK : pc.base.SchedOK s.toSched) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j)
    (k : Fin N) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.base.H → ℕ)
    (F : (Fin N → ℕ) → (Fin N → ℕ) → ℝ) :
    ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
        lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' * F t t' =
      ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, lawKPP pc ρ s k x M k1 k2 u t t' *
        ∑ a ∈ Finset.range (pc.base.G (s.band k)), ∑ b ∈ Finset.range (pc.base.G (s.band k)),
          DPP pc ρ s k x M k1 k2 u t t' a * DPP pc ρ s k x M k1 k2 u t t' b *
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
        lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' * F t t'
      = ∑ t0 ∈ Fintype.piFinset S0, ∑ a ∈ S k, ∑ t0' ∈ Fintype.piFinset S0, ∑ b ∈ S k,
            lawKPP pc ρ s k x M k1 k2 u t0 t0' * DPP pc ρ s k x M k1 k2 u t0 t0' a *
              DPP pc ρ s k x M k1 k2 u t0 t0' b *
                F (Function.update t0 k a) (Function.update t0' k b) := by
    rw [claim_high_bands_deleted_decomp S k]
    refine Finset.sum_congr rfl fun t0 ht0 => Finset.sum_congr rfl fun a _ => ?_
    rw [claim_high_bands_deleted_decomp S k]
    refine Finset.sum_congr rfl fun t0' ht0' => Finset.sum_congr rfl fun b _ => ?_
    rw [lawKPP_succ pc ρ s hOK hsort k x M k1 k2 u t0 t0' (hmem0 t0 ht0) (hmem0 t0' ht0') a b]
  have hRHS : ∑ t ∈ Fintype.piFinset S, ∑ t' ∈ Fintype.piFinset S,
        lawKPP pc ρ s k x M k1 k2 u t t' * ∑ a ∈ S k, ∑ b ∈ S k,
          DPP pc ρ s k x M k1 k2 u t t' a * DPP pc ρ s k x M k1 k2 u t t' b *
            F (Function.update t k a) (Function.update t' k b)
      = ∑ t0 ∈ Fintype.piFinset S0, ∑ t0' ∈ Fintype.piFinset S0,
          lawKPP pc ρ s k x M k1 k2 u t0 t0' * ∑ a ∈ S k, ∑ b ∈ S k,
            DPP pc ρ s k x M k1 k2 u t0 t0' a * DPP pc ρ s k x M k1 k2 u t0 t0' b *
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
        rw [lawKPP_zero pc ρ s k x M k1 k2 u _ _ (by simp [Function.update_self, hb']), zero_mul]
      · intro h; exact absurd h0S h
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun t' _ => ?_
      rw [lawKPP_zero pc ρ s k x M k1 k2 u _ _ (by simp [Function.update_self, ha']), zero_mul]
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

theorem DPP_sum (hG : ∀ h, 1 ≤ pc.base.G h) {N : ℕ} (s : PMSched pc.H N q) (k : Fin N)
    (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ) :
    ∑ a ∈ Finset.range (pc.base.G (s.band k)), DPP pc ρ s k x M k1 k2 u t t' a = 1 :=
  claim_high_bands_deleted_dlaw_sum (PMC.labC pc ρ (kOf k1 k2 (s.lab k).1) (s.lab k).2)
    (fun h => hG h) _ _ _ _

theorem DPP_nonneg {N : ℕ} (s : PMSched pc.H N q) (k : Fin N) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ) (a : ℕ) :
    0 ≤ DPP pc ρ s k x M k1 k2 u t t' a :=
  claim_high_bands_deleted_dlaw_nonneg _ _ _ _ _ _

theorem lawKPP0 {N : ℕ} (s : PMSched pc.H N q) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ) :
    lawKPP pc ρ s 0 x M k1 k2 u t t' =
      PMC.jwPP pc ρ x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
        (if t = 0 ∧ t' = 0 then 1 else 0) := by
  unfold lawKPP
  simp only [Nat.not_lt_zero, if_false]
  rw [Fintype.prod_boole]
  congr 2
  simp [funext_iff, forall_and]

theorem mass0PP (hR : ∀ h, 1 ≤ pc.base.R h) (hG : ∀ h, 1 ≤ pc.base.G h)
    {N : ℕ} (s : PMSched pc.H N q) (x : ℤ) (M k1 k2 : ℕ) :
    ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
      lawKPP pc ρ s 0 x M k1 k2 u t t' = PMC.jwPP pc ρ x M k1 k2 := by
  have h0t : (0 : Fin N → ℕ) ∈ PMC.tboxPP pc s := by
    unfold PMC.tboxPP; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  have hRne : (∏ h : Fin pc.H, (pc.base.R h : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun h _ => by have := hR h; positivity
  simp only [lawKPP0]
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

theorem massStagePP (hR : ∀ h, 1 ≤ pc.base.R h)
    (hG : ∀ h, 1 ≤ pc.base.G h) {N : ℕ} (s : PMSched pc.H N q)
    (hOK : pc.base.SchedOK s.toSched)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (x : ℤ) (M k1 k2 : ℕ) :
    ∀ k ≤ N, ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
      lawKPP pc ρ s k x M k1 k2 u t t' = PMC.jwPP pc ρ x M k1 k2 := by
  intro k
  induction k with
  | zero => intro _; exact mass0PP pc ρ hR hG s x M k1 k2
  | succ k ih =>
    intro hk
    rw [← ih (by omega)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
          lawKPP pc ρ s (k + 1) x M k1 k2 u t t' * 1 =
        ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, lawKPP pc ρ s k x M k1 k2 u t t' *
          ∑ a ∈ Finset.range (pc.base.G (s.band ⟨k, by omega⟩)),
            ∑ b ∈ Finset.range (pc.base.G (s.band ⟨k, by omega⟩)),
              DPP pc ρ s ⟨k, by omega⟩ x M k1 k2 u t t' a *
                DPP pc ρ s ⟨k, by omega⟩ x M k1 k2 u t t' b * 1 :=
      reindexPP pc ρ hG s hOK hsort ⟨k, by omega⟩ x M k1 k2 u (fun _ _ => 1)
    simp only [mul_one] at e
    rw [e]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    rw [← Finset.sum_mul_sum, DPP_sum pc ρ hG, mul_one, mul_one]

/-- the stage law mass (pair sum, `x ∈ [X, 2bX)`) is at most the total law mass. -/
theorem massLePP (hR : ∀ h, 1 ≤ pc.base.R h) (hG : ∀ h, 1 ≤ pc.base.G h)
    (hjw : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
      PMC.jwPP pc ρ x M k1 k2 ≤ 2) {N : ℕ}
    (s : PMSched pc.H N q) (hOK : pc.base.SchedOK s.toSched)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : ℕ) (hk : k ≤ N) :
    ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
      ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, lawKPP pc ρ s k x M k1 k2 u t t' ≤ 2 := by
  refine le_trans ?_ hjw
  refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ =>
    massStagePP pc ρ hR hG s hOK hsort x M k1 k2 k hk)) ?_
  have hsub : pc.xret ⊆ Finset.range pc.xN := by
    intro x hx
    simp only [PCtx.xret, Finset.mem_Ico] at hx
    simp only [Finset.mem_range, PCtx.xN]
    have : 2 * pc.b * pc.Xn ≤ 4 * pc.b * pc.Xn := by
      have := Nat.zero_le (pc.b * pc.Xn); nlinarith
    omega
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
    Finset.sum_nonneg fun M _ => jwPP_nonneg pc ρ _ M k1 k2

theorem delsPP_update {N : ℕ} (s : PMSched pc.H N q)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N) (ω : Fin N → Bool)
    (lb : Bool × (Fin q → Bool)) :
    delsPP pc s k (Function.update ω k true) lb = delsPP pc s k ω lb := by
  unfold delsPP
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  unfold claim_high_bands_deleted_acts
  constructor
  · rintro ⟨hi, ha, hl⟩
    refine ⟨hi, fun j hj => ?_, hl⟩
    have hjk : j ≠ k := by
      rintro rfl
      exact absurd hj (not_lt.2 (hsort i j (Fin.le_def.2 hi.le)))
    rw [ha j hj, Function.update_of_ne hjk]
  · rintro ⟨hi, ha, hl⟩
    refine ⟨hi, fun j hj => ?_, hl⟩
    have hjk : j ≠ k := by
      rintro rfl
      exact absurd hj (not_lt.2 (hsort i j (Fin.le_def.2 hi.le)))
    rw [ha j hj, Function.update_of_ne hjk]

theorem FdPP_norm {N : ℕ} (s : PMSched pc.H N q) (kd : ℕ) (ω : Fin N → Bool) (γ : ℝ)
    (ε : (Fin q → Bool) → ℕ) (Rp : ℝ[X]) (k1 k2 : ℕ) (n : ℤ) :
    ‖FdPP pc ρ s kd ω γ ε Rp k1 k2 n‖ = 1 := by
  unfold FdPP
  rw [norm_mul, norm_FpF, one_mul, norm_prod]
  exact Finset.prod_eq_one fun ι _ => by rw [norm_conjPow, norm_eP]

theorem cauchyPointPP (hR : ∀ h, 1 ≤ pc.base.R h)
    (hG : ∀ h, 1 ≤ pc.base.G h) (hY : 1 ≤ pc.base.Y) {N : ℕ} (s : PMSched pc.H N q) (hOK : pc.base.SchedOK s.toSched)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N)
    (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rp : ℝ[X]) (k1 k2 : ℕ)
    (x : ℤ) (M : ℕ) (u : Fin pc.base.H → ℕ) (hu : u ∈ pc.base.ubox) (t t' : Fin N → ℕ) :
    ‖innerPP pc ρ s k k (s.band k) γ ε Rp x M k1 k2 u t t'‖ ^ 2 ≤
      ∑ a ∈ Finset.range (pc.base.G (s.band k)), ∑ b ∈ Finset.range (pc.base.G (s.band k)),
        DPP pc ρ s k x M k1 k2 u t t' a * DPP pc ρ s k x M k1 k2 u t t' b *
          ‖innerPP pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rp x M k1 k2 u
            (Function.update t k a) (Function.update t' k b)‖
      + 16 * (pc.base.G (s.band k) : ℝ) / pc.base.R (s.band k) := by
  set h : Fin pc.base.H := s.band k with hh
  set hc : ℕ := (h : ℕ) with hhc
  set Su : Fin pc.base.H → Finset ℕ :=
    fun h' => if (h' : ℕ) < hc then {u h'} else Finset.range (pc.base.R h') with hSu
  have hT : claim_high_bands_deleted_T pc.base hc u = Fintype.piFinset Su :=
    claim_high_bands_deleted_T_eq pc.base hc u hu
  have hSuh : Su h = Finset.range (pc.base.R h) := by simp only [hSu]; exact if_neg (lt_irrefl _)
  set W0 := Fintype.piFinset (Function.update Su h {0}) with hW0
  have hw0 : ∀ w ∈ W0, w h = 0 := by
    intro w hw
    have := (Fintype.mem_piFinset.1 hw) h
    simpa using this
  set Gz : ℤ → (Fin pc.base.H → ℕ) → ℕ → ℂ := fun c w y =>
    ∏ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
      H4.cpow ω (FdPP pc ρ s k ω γ ε Rp k1 k2 (pc.base.zc s.toSched x M w t t' ω + c + (pc.base.Q : ℤ) * y))
    with hGz
  set f : (Fin pc.base.H → ℕ) × ℕ → ℤ → ℂ := fun p v => Gz (pc.base.q h M * v) p.1 p.2 with hf
  have hf1 : ∀ p v, ‖f p v‖ ≤ 1 := by
    intro p v
    simp only [hf, hGz]
    rw [norm_prod]
    refine le_of_eq (Finset.prod_eq_one fun ω _ => ?_)
    rw [H4.GCSAux.norm_cpow, FdPP_norm pc ρ]
  have hFdu : ∀ ω n, FdPP pc ρ s k (Function.update ω k true) γ ε Rp k1 k2 n =
      FdPP pc ρ s k ω γ ε Rp k1 k2 n := by
    intro ω n
    unfold FdPP
    simp only [delsPP_update pc s hsort k ω]
  have hcard : ((((W0 ×ˢ Finset.range pc.base.Y).card * pc.base.R h : ℕ) : ℝ)) =
      claim_high_bands_deleted_Pc pc.base hc * pc.base.Y := by
    rw [Finset.card_product, Finset.card_range, hW0, Fintype.card_piFinset]
    unfold claim_high_bands_deleted_Pc
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h)]
    rw [Function.update_self, if_pos (le_refl hc)]
    have e : ∏ h' ∈ Finset.univ.erase h, (Function.update Su h {0} h').card =
        ∏ h' ∈ Finset.univ.erase h, (if hc ≤ (h' : ℕ) then pc.base.R h' else 1) := by
      refine Finset.prod_congr rfl fun h' hh' => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hh')]
      simp only [hSu]
      by_cases hlt : (h' : ℕ) < hc
      · rw [if_pos hlt, if_neg (by omega), Finset.card_singleton]
      · rw [if_neg hlt, if_pos (by omega), Finset.card_range]
    rw [e]
    push_cast
    simp only [Finset.card_singleton, Nat.cast_one, one_mul]
    ring
  have hnorm : ((claim_high_bands_deleted_Pc pc.base hc * pc.base.Y : ℝ) : ℂ)⁻¹ =
      ((((W0 ×ˢ Finset.range pc.base.Y).card * pc.base.R h : ℕ) : ℂ))⁻¹ := by
    rw [← hcard]; push_cast; rfl
  have hk_inner : innerPP pc ρ s k k hc γ ε Rp x M k1 k2 u t t' =
      ((((W0 ×ˢ Finset.range pc.base.Y).card * pc.base.R h : ℕ) : ℂ))⁻¹ *
        ∑ p ∈ W0 ×ˢ Finset.range pc.base.Y, ∑ v ∈ Finset.range (pc.base.R h), f p v := by
    rw [innerPP_eq pc ρ, hnorm, hT]
    refine congrArg (HMul.hMul _) ?_
    rw [claim_high_bands_deleted_decomp Su h, Finset.sum_product]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hSuh, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold SPP
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hf, hGz]
    refine Finset.prod_congr rfl fun ω _ => ?_
    rw [claim_high_bands_deleted_zc_coord pc.base s.toSched x M w h (hw0 w hw) v t t' ω]
  have hk1_inner : ∀ a b : ℕ, innerPP pc ρ s ((k : ℕ) + 1) k hc γ ε Rp x M k1 k2 u
      (Function.update t k a) (Function.update t' k b) =
      ((((W0 ×ˢ Finset.range pc.base.Y).card * pc.base.R h : ℕ) : ℂ))⁻¹ *
        ∑ p ∈ W0 ×ˢ Finset.range pc.base.Y, ∑ v ∈ Finset.range (pc.base.R h),
          f p v * (starRingEnd ℂ) (f p ((v : ℤ) + a - b)) := by
    intro a b
    rw [innerPP_eq pc ρ, hnorm, hT]
    refine congrArg (HMul.hMul _) ?_
    rw [claim_high_bands_deleted_decomp Su h, Finset.sum_product]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hSuh, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold SPP
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsplit := claim_high_bands_deleted_prod_split k (fun ω =>
      H4.cpow ω (FdPP pc ρ s k ω γ ε Rp k1 k2
        (pc.base.zc s.toSched x M (Function.update w h v) (Function.update t k a) (Function.update t' k b) ω +
          (pc.base.Q : ℤ) * y)))
    simp only [claim_high_bands_deleted_Om] at hsplit
    rw [hsplit]
    simp only [hf, hGz]
    rw [map_prod]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun ω hω => ?_
      have hωk : ω k = false := by
        simp only [claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        exact hω k le_rfl
      rw [(claim_high_bands_deleted_zc_step pc.base s.toSched x M _ k t t' a b ω hωk).1,
        claim_high_bands_deleted_zc_coord pc.base s.toSched x M w h (hw0 w hw) v t t' ω]
    · refine Finset.prod_congr rfl fun ω hω => ?_
      have hωk : ω k = false := by
        simp only [claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        exact hω k le_rfl
      rw [(claim_high_bands_deleted_zc_step pc.base s.toSched x M _ k t t' a b ω hωk).2,
        claim_high_bands_deleted_zc_coord pc.base s.toSched x M w h (hw0 w hw) v t t' ω,
        claim_high_bands_deleted_cpow_update k ω hωk, hFdu]
      have harg : pc.base.zc s.toSched x M w t t' ω + pc.base.q h M * (v : ℤ) +
          pc.base.q (s.band k) M * ((a : ℤ) - b) + (pc.base.Q : ℤ) * y =
          pc.base.zc s.toSched x M w t t' ω + pc.base.q h M * ((v : ℤ) + a - b) + (pc.base.Q : ℤ) * y := by
        rw [hh]; ring
      rw [harg]
  have hπ0 : ∀ a, 0 ≤ DPP pc ρ s k x M k1 k2 u t t' a := fun a => DPP_nonneg pc ρ s k x M k1 k2 u t t' a
  have hπ1 : ∑ a ∈ Finset.range (pc.base.G h), DPP pc ρ s k x M k1 k2 u t t' a = 1 :=
    DPP_sum pc ρ hG s k x M k1 k2 u t t'
  have hAB := claim_high_bands_deleted_AB (W0 ×ˢ Finset.range pc.base.Y) (pc.base.R h) (pc.base.G h) (hR h)
    (DPP pc ρ s k x M k1 k2 u t t') hπ0 hπ1 f hf1
  rw [hk_inner]
  simp only [hk1_inner]
  exact hAB

theorem cauchySumPP (hR : ∀ h, 1 ≤ pc.base.R h)
    (hG : ∀ h, 1 ≤ pc.base.G h) (hY : 1 ≤ pc.base.Y) {N : ℕ} (s : PMSched pc.H N q) (hOK : pc.base.SchedOK s.toSched)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N)
    (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rp : ℝ[X]) (k1 k2 : ℕ)
    (x : ℤ) (M : ℕ) (u : Fin pc.base.H → ℕ) (hu : u ∈ pc.base.ubox) :
    ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, lawKPP pc ρ s k x M k1 k2 u t t' *
        ‖innerPP pc ρ s k k (s.band k) γ ε Rp x M k1 k2 u t t'‖ ^ 2
      ≤ ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' *
          ‖innerPP pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rp x M k1 k2 u t t'‖
        + (∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, lawKPP pc ρ s k x M k1 k2 u t t') *
          (16 * (pc.base.G (s.band k) : ℝ) / pc.base.R (s.band k)) := by
  rw [reindexPP pc ρ hG s hOK hsort k x M k1 k2 u
    (fun t t' => ‖innerPP pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rp x M k1 k2 u t t'‖),
    Finset.sum_mul]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (cauchyPointPP pc ρ hR hG hY s hOK hsort k γ ε Rp k1 k2 x M u hu t t')
    (lawKPP_nonneg pc ρ s k x M k1 k2 u t t')



theorem flat7 {α β γ' δ ε' : Type*} (A : Finset α) (B : Finset β) (C : Finset γ')
    (D : Finset δ) (E : Finset ε') (f : α → α → β → γ' → δ → ε' → ε' → ℝ) :
    ∑ k1 ∈ A, ∑ k2 ∈ A, ∑ x ∈ B, ∑ M ∈ C, ∑ u ∈ D, ∑ t ∈ E, ∑ t' ∈ E, f k1 k2 x M u t t' =
      ∑ p ∈ A ×ˢ (A ×ˢ (B ×ˢ (C ×ˢ (D ×ˢ (E ×ˢ E))))),
        f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
  simp only [Finset.sum_product]

/-- the Cauchy step for the pair stage quantity at one scale. -/
theorem cauchyCtPP (hR : ∀ h, 1 ≤ pc.base.R h)
    (hG : ∀ h, 1 ≤ pc.base.G h) (hY : 1 ≤ pc.base.Y)
    (hjw : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
      PMC.jwPP pc ρ x M k1 k2 ≤ 2) {N : ℕ}
    (s : PMSched pc.H N q) (hOK : pc.base.SchedOK s.toSched)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j)
    (k : Fin N) (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rf : ℕ → ℕ → ℝ[X]) :
    PhiPP pc ρ s k k (s.band k) γ ε Rf ^ 2 ≤
      2 * (PhiPP pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rf +
        2 * (16 * (pc.base.G (s.band k) : ℝ) / pc.base.R (s.band k))) := by
  set E : ℝ := 16 * (pc.base.G (s.band k) : ℝ) / pc.base.R (s.band k) with hE
  have hE0 : 0 ≤ E := by positivity
  set W := ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
      ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
        lawKPP pc ρ s k x M k1 k2 u t t' with hW
  have hW2 : W ≤ 2 := massLePP pc ρ hR hG hjw s hOK hsort k k.2.le
  set Q := ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
      ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
        lawKPP pc ρ s k x M k1 k2 u t t' *
          ‖innerPP pc ρ s k k (s.band k) γ ε (Rf k1 k2) x M k1 k2 u t t'‖ ^ 2 with hQdef
  have hQ0 : 0 ≤ Q :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
        mul_nonneg (lawKPP_nonneg pc ρ s k _ _ _ _ _ t t') (sq_nonneg _)
  have hQ : Q ≤ PhiPP pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rf + W * E := by
    have h1 : Q ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
        ∑ u ∈ pc.base.ubox,
        (∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
          lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' *
            ‖innerPP pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε (Rf k1 k2) x M k1 k2 u t t'‖
        + (∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
            lawKPP pc ρ s k x M k1 k2 u t t') * E) :=
      Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u hu =>
        cauchySumPP pc ρ hR hG hY s hOK hsort k γ ε (Rf k1 k2) k1 k2 x M u hu
    refine h1.trans (le_of_eq ?_)
    rw [hW]
    unfold PhiPP
    simp only [Finset.sum_add_distrib, Finset.sum_mul]
  have hCS : PhiPP pc ρ s k k (s.band k) γ ε Rf ^ 2 ≤ W * Q := by
    have h := claim_high_bands_deleted_wcs
      (pc.kbox ×ˢ (pc.kbox ×ˢ (pc.xret ×ˢ (pc.base.Mset ×ˢ (pc.base.ubox ×ˢ
        (PMC.tboxPP pc s ×ˢ PMC.tboxPP pc s))))))
      (fun p => lawKPP pc ρ s k p.2.2.1 p.2.2.2.1 p.1 p.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2)
      (fun p => ‖innerPP pc ρ s k k (s.band k) γ ε (Rf p.1 p.2.1) p.2.2.1 p.2.2.2.1 p.1 p.2.1
        p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2‖)
      (fun p _ => lawKPP_nonneg pc ρ s k _ _ _ _ _ _ _)
    simp only [Finset.sum_product] at h
    unfold PhiPP
    rw [hW, hQdef]
    exact h
  have hP1 := PhiPP_nonneg pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rf
  calc _ ≤ W * Q := hCS
    _ ≤ 2 * (PhiPP pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rf + W * E) :=
        mul_le_mul hW2 hQ hQ0 (by norm_num)
    _ ≤ 2 * (PhiPP pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rf + 2 * E) := by
        nlinarith [mul_le_mul_of_nonneg_right hW2 hE0]

end PH

/-- the band ratio `G_h/R_h` is power-small for the pair contexts (the public
`claimP_high_bands_deleted_ratio_ct` with `Hbound`, saving before `P`). -/
def HRatioMCPP (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeUP d (fun pp => ∃ c : ℝ, 0 < c ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ h < (pcs ν K).H,
      ((pcs ν K).base.G h : ℝ) / (pcs ν K).base.R h ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

theorem pregimeUP_eta (d : ℕ) : PRegimeUP d (fun pp => 0 < pp.η1) := by
  intro m E hE a0 c0 l' ha hc0
  exact ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 h1 _ => ⟨1, one_pos, fun χ _ _ => h1⟩⟩⟩

set_option maxHeartbeats 2000000 in
/-- **`HCauchyMCPP` from `MassMCPP` and `HRatioMCPP`** (PROVED): port of `hCauchyMC_of_mass`. -/
theorem hCauchyMCPP_of_mass_ratio (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (q : ℕ) (u : ℝ)
    (hMa : MassMCPP b d q u) (hRa : HRatioMCPP b d u) : HCauchyMCPP b d γ q u := by
  refine pregimeUP_mono (pregimeUP_and hMa (pregimeUP_and hRa (pregimeUP_eta d))) ?_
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
  have hjw : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
      PMC.jwPP pc ρ x M k1 k2 ≤ 2 := by
    have hm := hMν ν hνM K hK ρ hFam
    have := (abs_le.1 hm).2
    have h3 := hL ν hνL
    linarith
  have hrat := hRν ν hνR K hK (s.band ⟨k, hk⟩) (s.band ⟨k, hk⟩).2
  have hstep := PH.cauchyCtPP pc ρ hR hG hY hjw s hsOK hsINT.1 ⟨k, hk⟩ γ ε Rf
  have hhc : PH.hcPP pc s k = (s.band ⟨k, hk⟩ : ℕ) := by
    unfold PH.hcPP; rw [dif_pos hk]
  rw [hhc]
  have hXc : 0 ≤ ((b : ℝ) ^ ν) ^ (-cr) := Real.rpow_nonneg (by positivity) _
  have hP1 := PH.PhiPP_nonneg pc ρ s (k + 1) k (s.band ⟨k, hk⟩) γ ε Rf
  have hE : 16 * (pc.base.G (s.band ⟨k, hk⟩) : ℝ) / pc.base.R (s.band ⟨k, hk⟩)
      ≤ 16 * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrat (by norm_num)
  refine hstep.trans ?_
  nlinarith [mul_nonneg hCr hP1, mul_nonneg hCr hXc]

end

end H4P.HL.UR.DC.IntMCPD
namespace H4P.HL.UR.DC.IntMCPD
open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU
noncomputable section

set_option maxHeartbeats 2000000 in
/-- **PROVED**: `HRatioMCPP` (the public `claimP_high_bands_deleted_Hbound` and `_ratio_ct`,
`Hmax` and the saving before `P`). -/
theorem hRatioMCPP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    HRatioMCPP b d u := by
  intro m E hE a0 c0 l' ha hc0
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ hχ _ => ?_⟩⟩⟩
  set Hmax : ℕ := ⌈4 * (3 * (d : ℝ) + 3) / (2 * lam d / (m : ℝ) ^ k)⌉₊ with hHmax
  set ηs : ℝ := (min 1 χ) ^ (2 * Hmax) * η1 with hηs
  have hχm : 0 < min 1 χ := lt_min one_pos hχ
  have hηs0 : 0 < ηs := by positivity
  refine ⟨ηs / 2, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νa, hνa⟩ := claimP_high_bands_deleted_tend b hb ηs hηs0 2
  refine ⟨2, by norm_num, ν1 + CP + 1 + νa, fun ν hν K hK h hh => ?_⟩
  have hd' : 3 ≤ P.natDegree := hPd ▸ hd
  have hB := hbands ν (by omega) K hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb (by omega : 1 ≤ ν) (Kok_one_le hb hu hK) hK.2
  have hH := claimP_high_bands_deleted_Hbound P hd'
    ((pwithCP ⟨m, E, a0, k, 0, η1, χ⟩ CP).at b ν K) hE.1 ν (tv b ν K) ht0 ht2 (bands ν K) hB
    (by show CP ≤ ν; omega) (by omega)
  have hH' : (bands ν K).H ≤ Hmax := by
    rw [hHmax]; rw [hPd] at hH; exact hH
  set pc : PCtx := ⟨b, P, (pwithCP ⟨m, E, a0, k, 0, η1, χ⟩ CP).at b ν K, ν, K, bands ν K⟩
    with hpc
  have := claimP_high_bands_deleted_ratio_ct pc.base hb Hmax hH' hη1 hχ (hνa ν (by omega)) h hh
  exact this

end
end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.hRatioMCPP_holds

#print axioms H4P.HL.UR.DC.IntMCPD.PH.cauchyPointPP
#print axioms H4P.HL.UR.DC.IntMCPD.PH.cauchyCtPP
#print axioms H4P.HL.UR.DC.IntMCPD.hCauchyMCPP_of_mass_ratio
