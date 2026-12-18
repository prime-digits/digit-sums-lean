import DigitSums.H4L.PQMH_Move
import DigitSums.H4L.PQMH_Phase

/-! # Q10117 / mixed_harm, step 2 (pair): the harmonic is bounded by the law-average of the
coupled conditional mean `Tm` at the undone corner `x + ∑_{h<h0} q_h u_h`. -/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4L.PQMH

open H4 H4.Int H4.IntP H4.IntPQ

noncomputable section

/-- the corner of the moved step, written in shifted uniform coordinates. -/
theorem cornerPos_shift (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (hs : pc.SchedOKP s) (i0 : Fin N)
    (x : ℕ) (M : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    pc.base.cornerPos s.toSched x M u t t' i0 =
      (x : ℤ) + ∑ h : Fin pc.H, if h < s.band i0 then pc.base.q h M *
        ((u h : ℤ) + ∑ i, if s.corner i0 i = true ∧ s.band i = h then ((t i : ℤ) - t' i) else 0)
        else 0 := by
  have key : ∀ i, (∑ h : Fin pc.H, if h < s.band i0 then pc.base.q h M *
      (if s.corner i0 i = true ∧ s.band i = h then ((t i : ℤ) - t' i) else 0) else 0) =
      if s.corner i0 i = true then pc.base.q (s.band i) M * ((t i : ℤ) - t' i) else 0 := by
    intro i
    by_cases hc : s.corner i0 i = true
    · have hlt : s.band i < s.band i0 := (hs i0).2.2.2.2 i hc
      rw [Finset.sum_eq_single (s.band i)]
      · simp [hc, hlt]
      · intro h _ hne
        have : ¬ (s.band i = h) := fun e => hne e.symm
        simp [this]
      · simp
    · simp [hc]
  have e2 : ∀ h : Fin pc.H, (if h < s.band i0 then pc.base.q h M *
      ((u h : ℤ) + ∑ i, if s.corner i0 i = true ∧ s.band i = h then ((t i : ℤ) - t' i) else 0)
      else 0) = (if h < s.band i0 then pc.base.q h M * (u h : ℤ) else 0) +
      ∑ i, (if h < s.band i0 then pc.base.q h M *
        (if s.corner i0 i = true ∧ s.band i = h then ((t i : ℤ) - t' i) else 0) else 0) := by
    intro h
    split_ifs <;> simp [mul_add, Finset.mul_sum]
  have e3 : (∑ h : Fin pc.H, ∑ i, (if h < s.band i0 then pc.base.q h M *
      (if s.corner i0 i = true ∧ s.band i = h then ((t i : ℤ) - t' i) else 0) else 0)) =
      ∑ i, if s.corner i0 i = true then pc.base.q (s.band i) M * ((t i : ℤ) - t' i) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => key i
  rw [Finset.sum_congr rfl (fun h _ => e2 h), Finset.sum_add_distrib, e3]
  unfold Ctx.cornerPos
  exact add_assoc _ _ _

/-- the coupled bound `ψ` of the moved test. -/
def psiT (pc : PCtx) (kk : ℕ) (hh : Fin pc.H) (M p : ℕ) (x : ℕ) (β : ℝ) : (Fin pc.base.H → ℤ) → ℝ :=
  fun w' => Tm pc kk hh M p ((x : ℤ) + ∑ h : Fin pc.H, if h < hh then pc.base.q h M * w' h else 0) β

set_option maxHeartbeats 4000000 in
theorem move_coupled (pc : PCtx) (hd : pc.P.natDegree = 2)
    (hG : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.G hh)
    (hR : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.R hh) {N : ℕ} (s : PSched pc.H N)
    (hs : pc.SchedOKP s) (l n : ℤ) (v : ℕ) (i : Bool) (ω : Fin N → Bool)
    (hω : ω ≠ fun _ => false) (m : ℤ) :
    ∃ i0 : Fin N, claimPQ_eq9_hsum pc s l n v i ω m ≤
      ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 *
        (∑ u ∈ pc.base.ubox, (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
          Tm pc (kOf k1 k2 (s.lab i0)) (s.band i0) M (s.hi i0)
            ((x : ℤ) + ∑ h : Fin pc.H, if h < s.band i0 then pc.base.q h M * (u h : ℤ) else 0)
            (-(thq pc m l k1 (s.band i0) M)) +
        2 * ((pc.base.G (s.band i0) : ℝ) / pc.base.R (s.band i0)) +
          ∑ j : Fin N, (pc.base.G (s.band j) : ℝ) / pc.base.R (s.band j)) := by
  classical
  have hs' : pc.base.SchedOK s.toSched := hs
  have hne : (Finset.univ.filter (fun i => ω i = true)).Nonempty := by
    by_contra h
    apply hω
    funext i
    by_contra hi
    exact h ⟨i, by simpa using hi⟩
  obtain ⟨i0, hi0S, hmax⟩ := Finset.exists_max_image _ (fun i => s.band i) hne
  have hi0 : ω i0 = true := by simpa using hi0S
  have hmax0 : ∀ i, ω i = true → s.band i ≤ s.band i0 := fun i hi =>
    hmax i (by simpa using hi)
  refine ⟨i0, ?_⟩
  set w : ℝ := ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ with hw
  have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ Q2.jw pc x M k1 k2 := fun x M k1 k2 => Q2.jw_nonneg pc x M k1 k2
  have hfix : ∀ (k1 k2 x M : ℕ), ‖∑ u ∈ pc.base.ubox, ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
      (((∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
        ∏ j, ((pc.lab (kOf k1 k2 (s.lab j))).dlaw (s.band j) M (s.hi j)
          (pc.base.cornerPos s.toSched x M u t t' j) (t j) *
          (pc.lab (kOf k1 k2 (s.lab j))).dlaw (s.band j) M (s.hi j)
          (pc.base.cornerPos s.toSched x M u t t' j) (t' j)) : ℝ) : ℂ) *
        Spec.e (m * claimPQ_eq9_mphG pc.base s.toSched x M u t t' l n v ω
          (Pk pc.P (kOf k1 k2 false)) (Pk pc.P (kOf k1 k2 i)) (Q2.B pc))‖ ≤
      ∑ u ∈ pc.base.ubox, w * Tm pc (kOf k1 k2 (s.lab i0)) (s.band i0) M (s.hi i0)
            ((x : ℤ) + ∑ h : Fin pc.H, if h < s.band i0 then pc.base.q h M * (u h : ℤ) else 0)
            (-(thq pc m l k1 (s.band i0) M)) +
        2 * ((pc.base.G (s.band i0) : ℝ) / pc.base.R (s.band i0)) +
          ∑ j : Fin N, (pc.base.G (s.band j) : ℝ) / pc.base.R (s.band j) := by
    intro k1 k2 x M
    refine move_coupledG pc.base (Q2.B pc) (Pk pc.P (kOf k1 k2 false))
      (Pk pc.P (kOf k1 k2 i)) hG hR s.toSched hs' (fun j => (pc.lab (kOf k1 k2 (s.lab j))).dlaw)
      (fun j hb M p c a => (pc.lab _).dlaw_nonneg hb M p c a)
      (fun j (hb : Fin pc.base.H) M p c => claim_eq9_dlaw_sum (pc.lab _) hb M p c (hG hb))
      l n v ω m i0 hi0 hmax0 x M
      (psiT pc (kOf k1 k2 (s.lab i0)) (s.band i0) M (s.hi i0) x (-(thq pc m l k1 (s.band i0) M)))
      (fun w' => Tm_nonneg _ _ _ _ _ _ _) (fun w' => Tm_le_one _ _ _ _ _ _ _)
      ?_
    intro u t t'
    refine le_of_eq ((tsG_eq pc hd _ _ _ _ m l _).trans ?_)
    unfold psiT Tm
    rw [cornerPos_shift pc s hs i0 x M u t t', show kOf k1 k2 false = k1 from rfl]
    rfl
  unfold claimPQ_eq9_hsum
  have e : ∀ (k1 k2 x M : ℕ), ∑ u ∈ pc.base.ubox, ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
      ((Q2.lawW pc s x M k1 k2 u t t' : ℝ) : ℂ) *
        Spec.e (m * claimPQ_eq9_mphase pc s x M k1 k2 u t t' l n v i ω) =
      ((Q2.jw pc x M k1 k2 : ℝ) : ℂ) * ∑ u ∈ pc.base.ubox, ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
        (((∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
          ∏ j, ((pc.lab (kOf k1 k2 (s.lab j))).dlaw (s.band j) M (s.hi j)
            (pc.base.cornerPos s.toSched x M u t t' j) (t j) *
            (pc.lab (kOf k1 k2 (s.lab j))).dlaw (s.band j) M (s.hi j)
            (pc.base.cornerPos s.toSched x M u t t' j) (t' j)) : ℝ) : ℂ) *
          Spec.e (m * claimPQ_eq9_mphG pc.base s.toSched x M u t t' l n v ω
            (Pk pc.P (kOf k1 k2 false)) (Pk pc.P (kOf k1 k2 i)) (Q2.B pc)) := by
    intro k1 k2 x M
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    have hph : claimPQ_eq9_mphase pc s x M k1 k2 u t t' l n v i ω =
        claimPQ_eq9_mphG pc.base s.toSched x M u t t' l n v ω
          (Pk pc.P (kOf k1 k2 false)) (Pk pc.P (kOf k1 k2 i)) (Q2.B pc) := rfl
    rw [hph]
    simp only [Q2.lawW]
    push_cast
    ring
  simp only [e]
  calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 *
        (∑ u ∈ pc.base.ubox, w * Tm pc (kOf k1 k2 (s.lab i0)) (s.band i0) M (s.hi i0)
            ((x : ℤ) + ∑ h : Fin pc.H, if h < s.band i0 then pc.base.q h M * (u h : ℤ) else 0)
            (-(thq pc m l k1 (s.band i0) M)) +
        2 * ((pc.base.G (s.band i0) : ℝ) / pc.base.R (s.band i0)) +
          ∑ j : Fin N, (pc.base.G (s.band j) : ℝ) / pc.base.R (s.band j)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k1 _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k2 _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun M _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hjw0 _ _ _ _)]
        exact mul_le_mul_of_nonneg_left (hfix k1 k2 x M) (hjw0 _ _ _ _)
    _ = _ := rfl

end

end H4L.PQMH
