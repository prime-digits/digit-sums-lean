import DigitSums.H4L.PQMH_Defs

/-! # Q10117 / mixed_harm, step 4: the `(k₁,k₂,x,M)`-mean of the short-arc indicator, by the
Fejér majorant `claim_eq9_fejer`, from harmonic bounds (to be supplied by `claimPQ_eq5quad`). -/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4L.PQMH

open H4 H4.Int H4.IntP H4.IntPQ

noncomputable section

/-- the corner `c = x + ∑_{i<h} q_i u_i` of `claimPQ_eq5quad`. -/
def corner (pc : PCtx) (hh : Fin pc.base.H) (M : ℕ) (x : ℤ) (uu : Fin pc.base.H → ℕ) : ℤ :=
  x + ∑ i : Fin pc.base.H, (if i < hh then pc.base.q i M * (uu i : ℤ) else 0)

/-- the arc test phase `-θ + ∑ n_α f_α(c)`. -/
def bphase (pc : PCtx) (hh : Fin pc.base.H) (j : Bool) (p : ℕ) (uu : Fin pc.base.H → ℕ)
    (n : Mon pc hh → ℤ) (m l : ℤ) (k1 k2 M : ℕ) (x : ℤ) : ℝ :=
  -(thq pc m l k1 hh M) + nphase pc (kOf k1 k2 j) hh M p (corner pc hh M x uu) n

theorem mean_fejer (pc : PCtx) (hh : Fin pc.base.H) (j : Bool) (p : ℕ) (uu : Fin pc.base.H → ℕ)
    (n : Mon pc hh → ℤ) (m l : ℤ) (H : ℕ) (δ0 : ℝ) (hδ0 : δ0 ≤ 1 / (8 * ((H : ℝ) + 1)))
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ r : ℤ, r ≠ 0 → |r| ≤ H →
      ‖∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
        (Q2.jw pc x M k1 k2 : ℂ) * Spec.e (r * bphase pc hh j p uu n m l k1 k2 M x)‖ ≤ ε) :
    ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
        Q2.jw pc x M k1 k2 * (if δ0 < dist1 (bphase pc hh j p uu n m l k1 k2 M x) then 0 else 1)
      ≤ 4 * (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
          Q2.jw pc x M k1 k2) / ((H : ℝ) + 1) + 4 * ε := by
  have hE : ∀ y : ℝ, DigitSums.ErdosTuran.e y = Spec.e y := by
    intro y; unfold DigitSums.ErdosTuran.e Spec.e; congr 1; push_cast; ring
  set S : Finset (ℕ × ℕ × ℕ × ℕ) := pc.kbox ×ˢ pc.kbox ×ˢ Finset.range pc.xN ×ˢ Q2.Mset pc
    with hS
  set w : ℕ × ℕ × ℕ × ℕ → ℝ := fun t => Q2.jw pc (t.2.2.1 : ℤ) t.2.2.2 t.1 t.2.1 with hw
  set θ : ℕ × ℕ × ℕ × ℕ → ℝ :=
    fun t => bphase pc hh j p uu n m l t.1 t.2.1 t.2.2.2 (t.2.2.1 : ℤ) with hθ
  have hw0 : ∀ t, 0 ≤ w t := fun t => Q2.jw_nonneg pc _ _ _ _
  have F := claim_eq9_fejer S w hw0 θ H δ0 hδ0 ε hε0 (by
    intro r hr hrH
    simp only [hE, hS, hw, hθ, Finset.sum_product]
    exact hε r hr hrH)
  have hwsum : ∑ t ∈ S, w t = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 := by
    simp only [hS, hw, Finset.sum_product]
  have hisum : ∑ t ∈ S, (if δ0 < dist1 (θ t) then 0 else w t) =
      ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
        Q2.jw pc x M k1 k2 * (if δ0 < dist1 (bphase pc hh j p uu n m l k1 k2 M x) then 0 else 1) := by
    simp only [hS, hw, hθ, Finset.sum_product]
    refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
    split_ifs <;> simp
  have hsub : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
        Q2.jw pc x M k1 k2 * (if δ0 < dist1 (bphase pc hh j p uu n m l k1 k2 M x) then 0 else 1)
      ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
        Q2.jw pc x M k1 k2 * (if δ0 < dist1 (bphase pc hh j p uu n m l k1 k2 M x) then 0 else 1) := by
    refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
      Finset.sum_nonneg fun M _ => mul_nonneg (Q2.jw_nonneg pc _ _ _ _) (by split_ifs <;> norm_num)
    intro x hx
    have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
    simp only [PCtx.xret, Finset.mem_Ico, Finset.mem_range] at hx ⊢
    omega
  rw [hisum, hwsum] at F
  exact hsub.trans F

end

end H4L.PQMH
