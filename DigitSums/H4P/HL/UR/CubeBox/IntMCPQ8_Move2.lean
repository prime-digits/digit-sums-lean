import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ8_Move

/-!
# App. G, `d = 2` pairs (IntMCPQ8): the family draw move (`fixQ8`, `moveQ8`)

`fixQ8`: the public `move_coupledG` at fixed `(k₁, k₂, x, M)` with the family draw laws
`labC (k_{i_j}, ι_j)`; its moved mean is the public `Tm` at the corner shifted by `ρ_{ι_{i0}}`
(`tsG_moved`). **`moveQ8`**: the harmonic `hsumQ` is bounded by the public moved bound at the
shifted corner (port of `H4L.PQMH.move_coupled`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU H4L.PQMH

noncomputable section

namespace PMCQ8

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

set_option maxHeartbeats 1000000 in
/-- the move at fixed `(k₁, k₂, x, M)` (public `move_coupledG` with the family draw laws). -/
theorem fixQ8 (hd : pc.P.natDegree = 2)
    (hG : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.G hh)
    (hR : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.R hh) {N : ℕ} (s : PMSched pc.H N q)
    (hs : PMC.SchedOKPP pc s) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool)
    (i : Bool) (ι : Fin q → Bool) (m : ℤ) (i0 : Fin N) (hi0 : ω i0 = true)
    (hmax0 : ∀ i, ω i = true → s.band i ≤ s.band i0) (k1 k2 x M : ℕ) :
    ‖∑ u ∈ pc.base.ubox, ∑ t ∈ pc.base.tbox s.toSched, ∑ t' ∈ pc.base.tbox s.toSched,
      (((∏ h : Fin pc.base.H, ((pc.base.R h : ℝ))⁻¹) *
        ∏ j, ((PMC.labC pc ρ (kOf k1 k2 (s.lab j).1) (s.lab j).2).dlaw (s.band j) M (s.hi j)
          (pc.base.cornerPos s.toSched x M u t t' j) (t j) *
          (PMC.labC pc ρ (kOf k1 k2 (s.lab j).1) (s.lab j).2).dlaw (s.band j) M (s.hi j)
          (pc.base.cornerPos s.toSched x M u t t' j) (t' j)) : ℝ) : ℂ) *
        Spec.e (m * claimPQ_eq9_mphG pc.base s.toSched x M u t t' l n v ω
          (PMC.labC pc ρ (kOf k1 k2 false) (lab0 q)).P (PMC.labC pc ρ (kOf k1 k2 i) ι).P
          (Q2.B pc))‖ ≤
      ∑ u ∈ pc.base.ubox, (∏ h : Fin pc.base.H, ((pc.base.R h : ℝ))⁻¹) *
        (fun w' : Fin pc.base.H → ℤ => Tm pc (kOf k1 k2 (s.lab i0).1) (s.band i0) M (s.hi i0)
            (((x : ℤ) + ρ (s.lab i0).2) +
              ∑ h : Fin pc.H, if h < s.band i0 then pc.base.q h M * w' h else 0)
            (-(thq pc m l k1 (s.band i0) M))) (fun h => (u h : ℤ)) +
        2 * ((pc.base.G (s.band i0) : ℝ) / pc.base.R (s.band i0)) +
          ∑ j : Fin N, (pc.base.G (s.band j) : ℝ) / pc.base.R (s.band j) := by
  have hs' : pc.base.SchedOK s.toSched := hs
  refine move_coupledG pc.base (Q2.B pc) (PMC.labC pc ρ (kOf k1 k2 false) (lab0 q)).P
      (PMC.labC pc ρ (kOf k1 k2 i) ι).P hG hR s.toSched hs'
      (fun j => (PMC.labC pc ρ (kOf k1 k2 (s.lab j).1) (s.lab j).2).dlaw)
      (fun j hb M p c a => Ctx.dlaw_nonneg (PMC.labC pc ρ (kOf k1 k2 (s.lab j).1) (s.lab j).2) hb M p c a)
      (fun j (hb : Fin pc.base.H) M p c =>
        labC_dlaw_sum pc ρ hG (kOf k1 k2 (s.lab j).1) (s.lab j).2 hb M p c)
      l n v ω m i0 hi0 hmax0 x M
      (fun w' => Tm pc (kOf k1 k2 (s.lab i0).1) (s.band i0) M (s.hi i0)
        (((x : ℤ) + ρ (s.lab i0).2) +
          ∑ h : Fin pc.H, if h < s.band i0 then pc.base.q h M * w' h else 0)
        (-(thq pc m l k1 (s.band i0) M)))
      (fun w' => Tm_nonneg pc (kOf k1 k2 (s.lab i0).1) (s.band i0) M (s.hi i0) _ _)
      (fun w' => Tm_le_one pc (kOf k1 k2 (s.lab i0).1) (s.band i0) M (s.hi i0) _ _) ?_
  intro u t t'
  have hc := cornerPos_shift pc (toPS s) hs i0 x M u t t'
  have hcor : pc.base.cornerPos s.toSched x M u t t' i0 + ρ (s.lab i0).2 =
      ((x : ℤ) + ρ (s.lab i0).2) + ∑ h : Fin pc.H, if h < s.band i0 then pc.base.q h M *
        ((u h : ℤ) + ∑ i, if s.corner i0 i = true ∧ s.band i = h then ((t i : ℤ) - t' i)
          else 0) else 0 := by
    have hc' : pc.base.cornerPos s.toSched x M u t t' i0 = (x : ℤ) + ∑ h : Fin pc.H,
        if h < s.band i0 then pc.base.q h M *
        ((u h : ℤ) + ∑ i, if s.corner i0 i = true ∧ s.band i = h then ((t i : ℤ) - t' i)
          else 0) else 0 := hc
    rw [hc']; ring
  refine le_of_eq ((tsG_moved pc ρ hd k1 k2 (s.lab i0).1 (s.lab i0).2 (s.band i0) M (s.hi i0)
    _ _ m l).trans ?_)
  rw [hcor]
  rfl

set_option maxHeartbeats 4000000 in
/-- **PROVED**: the draw move of the family harmonic (port of `H4L.PQMH.move_coupled`). -/
theorem moveQ8 (hd : pc.P.natDegree = 2)
    (hG : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.G hh)
    (hR : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.R hh) {N : ℕ} (s : PMSched pc.H N q)
    (hs : PMC.SchedOKPP pc s) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool)
    (hω : ω ≠ fun _ => false) (i : Bool) (ι : Fin q → Bool) (m : ℤ) :
    ∃ i0 : Fin N, PMCQ9.hsumQ pc ρ s l n v ω i ι m ≤
      ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
        PMCQ.jwPPQ pc ρ x M k1 k2 *
        (∑ u ∈ pc.base.ubox, (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
          Tm pc (kOf k1 k2 (s.lab i0).1) (s.band i0) M (s.hi i0)
            (((x : ℤ) + ρ (s.lab i0).2) +
              ∑ h : Fin pc.H, if h < s.band i0 then pc.base.q h M * (u h : ℤ) else 0)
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
  have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ PMCQ.jwPPQ pc ρ x M k1 k2 := fun x M k1 k2 =>
    PMCQ.jwPPQ_nonneg pc ρ x M k1 k2
  have hfix : ∀ (k1 k2 x M : ℕ), ‖∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s,
      ∑ t' ∈ PMC.tboxPP pc s,
      (((∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
        ∏ j, ((PMC.labC pc ρ (kOf k1 k2 (s.lab j).1) (s.lab j).2).dlaw (s.band j) M (s.hi j)
          (pc.base.cornerPos s.toSched x M u t t' j) (t j) *
          (PMC.labC pc ρ (kOf k1 k2 (s.lab j).1) (s.lab j).2).dlaw (s.band j) M (s.hi j)
          (pc.base.cornerPos s.toSched x M u t t' j) (t' j)) : ℝ) : ℂ) *
        Spec.e (m * claimPQ_eq9_mphG pc.base s.toSched x M u t t' l n v ω
          (PMC.labC pc ρ (kOf k1 k2 false) (lab0 q)).P (PMC.labC pc ρ (kOf k1 k2 i) ι).P
          (Q2.B pc))‖ ≤
      ∑ u ∈ pc.base.ubox, w * Tm pc (kOf k1 k2 (s.lab i0).1) (s.band i0) M (s.hi i0)
            (((x : ℤ) + ρ (s.lab i0).2) +
              ∑ h : Fin pc.H, if h < s.band i0 then pc.base.q h M * (u h : ℤ) else 0)
            (-(thq pc m l k1 (s.band i0) M)) +
        2 * ((pc.base.G (s.band i0) : ℝ) / pc.base.R (s.band i0)) +
          ∑ j : Fin N, (pc.base.G (s.band j) : ℝ) / pc.base.R (s.band j) :=
    fun k1 k2 x M => fixQ8 pc ρ hd hG hR s hs l n v ω i ι m i0 hi0 hmax0 k1 k2 x M
  unfold PMCQ9.hsumQ
  have e : ∀ (k1 k2 x M : ℕ), ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s,
      ∑ t' ∈ PMC.tboxPP pc s,
      ((PMCQ.lawWPPQ pc ρ s x M k1 k2 u t t' : ℝ) : ℂ) *
        Spec.e (m * PMCQ9.mphQ pc ρ s x M k1 k2 u t t' l n v ω i ι) =
      ((PMCQ.jwPPQ pc ρ x M k1 k2 : ℝ) : ℂ) * ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s,
        ∑ t' ∈ PMC.tboxPP pc s,
        (((∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
          ∏ j, ((PMC.labC pc ρ (kOf k1 k2 (s.lab j).1) (s.lab j).2).dlaw (s.band j) M (s.hi j)
            (pc.base.cornerPos s.toSched x M u t t' j) (t j) *
            (PMC.labC pc ρ (kOf k1 k2 (s.lab j).1) (s.lab j).2).dlaw (s.band j) M (s.hi j)
            (pc.base.cornerPos s.toSched x M u t t' j) (t' j)) : ℝ) : ℂ) *
          Spec.e (m * claimPQ_eq9_mphG pc.base s.toSched x M u t t' l n v ω
            (PMC.labC pc ρ (kOf k1 k2 false) (lab0 q)).P (PMC.labC pc ρ (kOf k1 k2 i) ι).P
            (Q2.B pc)) := by
    intro k1 k2 x M
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    have hph : PMCQ9.mphQ pc ρ s x M k1 k2 u t t' l n v ω i ι =
        claimPQ_eq9_mphG pc.base s.toSched x M u t t' l n v ω
          (PMC.labC pc ρ (kOf k1 k2 false) (lab0 q)).P (PMC.labC pc ρ (kOf k1 k2 i) ι).P
          (Q2.B pc) := rfl
    rw [hph]
    simp only [PMCQ.lawWPPQ]
    push_cast
    ring
  simp only [e]
  calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
        PMCQ.jwPPQ pc ρ x M k1 k2 *
        (∑ u ∈ pc.base.ubox, w * Tm pc (kOf k1 k2 (s.lab i0).1) (s.band i0) M (s.hi i0)
            (((x : ℤ) + ρ (s.lab i0).2) +
              ∑ h : Fin pc.H, if h < s.band i0 then pc.base.q h M * (u h : ℤ) else 0)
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

end PMCQ8

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ8.fixQ8
#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ8.moveQ8
