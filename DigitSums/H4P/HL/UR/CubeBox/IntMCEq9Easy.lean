import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9Poly
import DigitSums.H4P.HL.UR.CubeBox.IntMCLow

/-!
# mcL (G3-CORNERS §13.2–13.3): the same-path tests from the family base estimate (B)

Helpers (PROVED): `MC.drawP_le` (each label's draw law is a sub-probability), `MC.toBaseP`
(a test that holds whenever an arc test at the base point `z_0` holds has failing mass at most
the base mass), `MC.zc_false`, `MC.aP_zero`, `MC.smassP_true`, `MC.lead_num`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

namespace MC

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

theorem drawP_le {N : ℕ} (ms : MSched ct.H N q) (hs : ct.SchedOK ms.s) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) :
    ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawWP ct m ρ ms x M u t t'
      ≤ jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := by
  have hdraw :
      ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, ∏ i,
        ((labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t i) *
          (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t' i)) ≤ 1 := by
    have hdw0 : ∀ (ι : Fin q → Bool) (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ),
        0 ≤ (labCtx ct m ρ ι).dwt hb M p c t := fun ι hb M p c t =>
      Finset.prod_nonneg fun _ _ => le_max_left _ _
    have hdl1 : ∀ (ι : Fin q → Bool) (hb : Fin ct.H) (M p : ℕ) (c : ℤ),
        ∑ t ∈ Finset.range (ct.G hb), (labCtx ct m ρ ι).dlaw hb M p c t ≤ 1 := by
      intro ι hb M p c
      unfold Ctx.dlaw
      rw [← Finset.sum_div]
      exact div_le_one_of_le₀ le_rfl (Finset.sum_nonneg fun _ _ => hdw0 _ _ _ _ _ _)
    refine claim_law_mass_abs (fun i => Finset.range (ct.G (ms.s.band i)))
      (fun i => (ms.s.band i : ℕ))
      (fun i t t' => (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u t t' i) (t i) *
        (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u t t' i) (t' i))
      (fun i t t' => mul_nonneg (Ctx.dlaw_nonneg _ _ _ _ _ _) (Ctx.dlaw_nonneg _ _ _ _ _ _)) ?_ ?_
    · intro i t t' t2 t2' h
      have hc : ct.cornerPos ms.s x M u t t' i = ct.cornerPos ms.s x M u t2 t2' i := by
        unfold Ctx.cornerPos
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : ms.s.corner i j = true
        · have hlt := (hs i).2.2.2.2 j hj
          have := h j (Or.inl (by exact_mod_cast hlt))
          simp [hj, this.1, this.2]
        · simp [hj]
      rw [hc, (h i (Or.inr rfl)).1, (h i (Or.inr rfl)).2]
    · intro i t t'
      have hc : ∀ a b, ct.cornerPos ms.s x M u (Function.update t i a) (Function.update t' i b) i
          = ct.cornerPos ms.s x M u t t' i := by
        intro a b
        unfold Ctx.cornerPos
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji
          have : ms.s.corner j j = false := by
            by_contra hh
            have := (hs j).2.2.2.2 j (by simpa using hh)
            exact lt_irrefl _ this
          simp [this]
        · simp [Function.update_of_ne hji]
      simp only [hc, Function.update_self]
      rw [← Finset.sum_mul_sum]
      exact mul_le_one₀ (hdl1 _ _ _ _ _) (Finset.sum_nonneg fun _ _ => Ctx.dlaw_nonneg _ _ _ _ _ _)
        (hdl1 _ _ _ _ _)
  have hA0 : 0 ≤ jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ :=
    mul_nonneg (jwP_nonneg ct m ρ _ _) (Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
  calc ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawWP ct m ρ ms x M u t t'
      = (jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
        ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, ∏ i,
          ((labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t i) *
          (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t' i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        rfl
    _ ≤ (jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * 1 :=
        mul_le_mul_of_nonneg_left hdraw hA0
    _ = _ := mul_one _

/-- a test implied by an arc test at the base point has failing mass at most the base mass. -/
theorem toBaseP {N : ℕ} (ms : MSched ct.H N q) (hs : ct.SchedOK ms.s)
    (Q : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop) (B : ℤ → Prop)
    (h : ∀ x M u t t', B ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) → Q x M u t t') :
    smassP ct m ρ ms Q ≤ bmassP ct m ρ B := by
  unfold smassP bmassP
  refine sum_le_sum fun x _ => sum_le_sum fun M _ => sum_le_sum fun u _ => ?_
  by_cases hB : B ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ))
  · rw [if_pos hB]
    refine le_of_eq (Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun t' _ => ?_)
    rw [if_pos (h x M u t t' hB)]
  · rw [if_neg hB]
    refine le_trans (sum_le_sum fun t _ => sum_le_sum fun t' _ => ?_) (drawP_le ct m ρ ms hs x M u)
    split_ifs
    · exact lawWP_nonneg ct m ρ ms _ _ _ _ _
    · exact le_rfl

theorem smassP_true {N : ℕ} (ms : MSched ct.H N q)
    (Q : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ x M u t t', Q x M u t t') : smassP ct m ρ ms Q = 0 := by
  unfold smassP
  simp [h]

theorem zc_false {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) :
    ct.zc s x M u t t' (fun _ => false) = x + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ) := by
  simp [Ctx.zc]

theorem aP_zero {N : ℕ} (ms : MSched ct.H N q) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) (ι : Fin q → Bool) :
    aP ct m ρ ms x M u t t' (fun _ => false) ι =
      (((labG ct m ρ ι).eval (x + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) : ℤ) : ℝ) := by
  unfold aP labG
  rw [zc_false]

/-- the numerical step: `|L| ≤ |k| Y^{0.001}` and `|k| Y^{0.008} ≤ b^w` give
`|L| Y^{0.007} ≤ b^w`. -/
theorem lead_num (Y : ℝ) (hY : 0 < Y) (L k W : ℝ) (hL : |L| ≤ |k| * Y ^ (0.001 : ℝ))
    (hk : |k| * Y ^ (0.008 : ℝ) ≤ W) : |L| * Y ^ (0.007 : ℝ) ≤ W := by
  have e : Y ^ (0.008 : ℝ) = Y ^ (0.001 : ℝ) * Y ^ (0.007 : ℝ) := by
    rw [← Real.rpow_add hY]; norm_num
  have h7 : 0 ≤ Y ^ (0.007 : ℝ) := Real.rpow_nonneg hY.le _
  calc |L| * Y ^ (0.007 : ℝ) ≤ |k| * Y ^ (0.001 : ℝ) * Y ^ (0.007 : ℝ) :=
        mul_le_mul_of_nonneg_right hL h7
    _ = |k| * Y ^ (0.008 : ℝ) := by rw [e]; ring
    _ ≤ W := hk

/-- `C k * g`: degree and leading coefficient. -/
theorem C_mul_lead (k : ℤ) (hk : k ≠ 0) (g : ℤ[X]) :
    (Polynomial.C k * g).natDegree = g.natDegree ∧
      (Polynomial.C k * g).leadingCoeff = k * g.leadingCoeff := by
  refine ⟨natDegree_C_mul hk, ?_⟩
  rw [leadingCoeff_mul, leadingCoeff_C]

end MC

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MC.drawP_le
#print axioms H4P.HL.UR.DC.IntMC.MC.toBaseP
#print axioms H4P.HL.UR.DC.IntMC.MC.aP_zero
#print axioms H4P.HL.UR.DC.IntMC.MC.lead_num
#print axioms H4P.HL.UR.DC.IntMC.MC.C_mul_lead
