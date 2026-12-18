import DigitSums.H4L.PQMH_MovePair
import DigitSums.H4L.PQMH_Fourier
import DigitSums.H4L.PQMH_Mean

/-! # Q10117 / mixed_harm, step 5a: the deterministic core bound at one scale.

Coupled move (`move_coupled`) + pointwise Fourier bound (`Tm_fourier`) + Fejér mean
(`mean_fejer`), with the harmonic bounds `ε` (to come from `claimPQ_eq5quad`) as a hypothesis. -/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4L.PQMH

open H4 H4.Int H4.IntP H4.IntPQ

noncomputable section

/-- mass of the pair law over `x ∈ [0, 4bX)`. -/
def mF (pc : PCtx) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2

/-- mass of the pair law over the retained `x ∈ [X, 2bX)`. -/
def mR (pc : PCtx) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2

theorem natDegree_Pk (P : ℤ[X]) (k : ℕ) (hk : k ≠ 0) : (Pk P k).natDegree = P.natDegree := by
  unfold Pk
  rw [natDegree_comp]
  have : (Polynomial.C (k : ℤ) * Polynomial.X).natDegree = 1 :=
    natDegree_C_mul_X (k : ℤ) (by exact_mod_cast hk)
  rw [this, mul_one]

theorem monos_lab (pc : PCtx) (k : ℕ) (hk : k ≠ 0) (hh : Fin pc.base.H) :
    (pc.lab k).monos hh = pc.base.monos hh := by
  have hdk : (pc.lab k).d = pc.base.d := natDegree_Pk pc.P k hk
  unfold Ctx.monos
  rw [hdk]
  rfl

theorem kOf_mem (pc : PCtx) {k1 k2 : ℕ} (h1 : k1 ∈ pc.kbox) (h2 : k2 ∈ pc.kbox) (j : Bool) :
    kOf k1 k2 j ∈ pc.kbox := by
  cases j <;> simpa [kOf]

theorem kbox_ne_zero (pc : PCtx) (hK : 1 ≤ pc.K) {k : ℕ} (hk : k ∈ pc.kbox) : k ≠ 0 := by
  simp only [PCtx.kbox, Finset.mem_Ico] at hk
  omega

theorem flat4 (A B C D : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ k1 ∈ A, ∑ k2 ∈ B, ∑ x ∈ C, ∑ M ∈ D, f k1 k2 x M =
      ∑ q ∈ A ×ˢ (B ×ˢ (C ×ˢ D)), f q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  simp only [Finset.sum_product]

set_option maxHeartbeats 4000000 in
theorem core (pc : PCtx) (hd : pc.P.natDegree = 2) (hK : 1 ≤ pc.K)
    (hG : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.G hh) (hR : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.R hh)
    (hdco : ∀ hh : Fin pc.base.H, ∀ α ∈ pc.base.monos hh,
      0 < pc.base.dco hh α ∧ pc.base.dco hh α ≤ 1 / 2)
    {N : ℕ} (s : PSched pc.H N) (hs : pc.SchedOKP s) (l n : ℤ) (v : ℕ) (i : Bool)
    (ω : Fin N → Bool) (hω : ω ≠ fun _ => false) (m : ℤ)
    (H : Fin pc.base.H → ℕ) (N0 : ℕ) (hN0 : 1 ≤ N0) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ i0 : Fin N, ∀ uu : Fin pc.base.H → ℕ, (∀ h, uu h < pc.base.R h) →
      ∀ nn ∈ nbox pc (s.band i0) N0, ∀ r : ℤ, r ≠ 0 → |r| ≤ H (s.band i0) →
      ‖∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
        (Q2.jw pc x M k1 k2 : ℂ) *
          Spec.e (r * bphase pc (s.band i0) (s.lab i0) (s.hi i0) uu nn m l k1 k2 M x)‖ ≤ ε) :
    ∃ i0 : Fin N, claimPQ_eq9_hsum pc s l n v i ω m ≤
      Cn pc (s.band i0) * (4 * mF pc / ((H (s.band i0) : ℝ) + 1) + 4 * ε) +
      mR pc * (Cn pc (s.band i0) *
          (1 / (2 * (pc.base.G (s.band i0) : ℝ) * (1 / (8 * ((H (s.band i0) : ℝ) + 1)))) +
            ∑ α : Mon pc (s.band i0), 1 / (pc.base.dco (s.band i0) α.1 * N0)) +
        (2 * ((pc.base.G (s.band i0) : ℝ) / pc.base.R (s.band i0)) +
          ∑ j : Fin N, (pc.base.G (s.band j) : ℝ) / pc.base.R (s.band j))) := by
  obtain ⟨i0, h1⟩ := move_coupled pc hd hG hR s hs l n v i ω hω m
  refine ⟨i0, h1.trans ?_⟩
  set hh : Fin pc.base.H := s.band i0 with hhh
  set δ0 : ℝ := 1 / (8 * ((H hh : ℝ) + 1)) with hδ0
  have hδ0p : 0 < δ0 := by positivity
  set w : ℝ := ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ with hw
  have hw0 : 0 ≤ w := Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  set E : ℝ := 1 / (2 * (pc.base.G hh : ℝ) * δ0) +
    ∑ α : Mon pc hh, 1 / (pc.base.dco hh α.1 * N0) with hE
  set cost : ℝ := 2 * ((pc.base.G (s.band i0) : ℝ) / pc.base.R (s.band i0)) +
    ∑ j : Fin N, (pc.base.G (s.band j) : ℝ) / pc.base.R (s.band j) with hcost
  set C0 : ℝ := Cn pc hh with hC0
  have hC00 : 0 ≤ C0 := by
    simp only [hC0, Cn]; positivity
  have hE0 : 0 ≤ E := by
    have : ∀ α : Mon pc hh, 0 ≤ 1 / (pc.base.dco hh α.1 * N0) := fun α => by
      have := (hdco hh α.1 α.2).1; positivity
    have := Finset.sum_nonneg fun α (_ : α ∈ (Finset.univ : Finset (Mon pc hh))) => this α
    simp only [hE]; positivity
  set ind : ℕ → ℕ → ℕ → ℕ → (Fin pc.base.H → ℕ) → (Mon pc hh → ℤ) → ℝ := fun k1 k2 x M u nn =>
    if δ0 < dist1 (bphase pc hh (s.lab i0) (s.hi i0) u nn m l k1 k2 M x) then 0 else 1 with hind
  have hind0 : ∀ k1 k2 x M u nn, 0 ≤ ind k1 k2 x M u nn := by
    intro k1 k2 x M u nn; simp only [hind]; split_ifs <;> norm_num
  set S : ℕ → ℕ → ℕ → ℕ → (Fin pc.base.H → ℕ) → ℝ := fun k1 k2 x M u =>
    ∑ nn ∈ nbox pc hh N0, acoef pc hh nn * ind k1 k2 x M u nn with hS
  have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ Q2.jw pc x M k1 k2 := fun x M k1 k2 => Q2.jw_nonneg pc x M k1 k2
  have hac0 : ∀ nn, 0 ≤ acoef pc hh nn := fun nn => acoef_nonneg pc hh nn (fun α hα => (hdco hh α hα).1)
  -- pointwise
  have hT : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∀ (x M : ℕ) (u : Fin pc.base.H → ℕ),
      Tm pc (kOf k1 k2 (s.lab i0)) (s.band i0) M (s.hi i0)
        ((x : ℤ) + ∑ h : Fin pc.H, if h < s.band i0 then pc.base.q h M * (u h : ℤ) else 0)
        (-(thq pc m l k1 (s.band i0) M)) ≤ C0 * (S k1 k2 x M u + E) := by
    intro k1 hk1 k2 hk2 x M u
    have hmon := monos_lab pc _ (kbox_ne_zero pc hK (kOf_mem pc hk1 hk2 (s.lab i0))) hh
    have := Tm_fourier pc (kOf k1 k2 (s.lab i0)) hh hmon M (s.hi i0)
      ((x : ℤ) + ∑ h : Fin pc.H, if h < s.band i0 then pc.base.q h M * (u h : ℤ) else 0)
      (-(thq pc m l k1 (s.band i0) M)) N0 hN0 δ0 hδ0p (hG hh) (hdco hh)
    refine this.trans (le_of_eq ?_)
    simp only [hS, hind, hE, bphase, corner, add_assoc]
    rfl
  -- the Fejér mean for every `u`, `nn`
  set B : ℝ := 4 * mF pc / ((H hh : ℝ) + 1) + 4 * ε with hB
  have hmF0 : 0 ≤ mF pc := by
    unfold mF
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => hjw0 _ _ _ _
  have hB0 : 0 ≤ B := by simp only [hB]; positivity
  have hmean : ∀ u ∈ pc.base.ubox, ∀ nn ∈ nbox pc hh N0,
      ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
        Q2.jw pc x M k1 k2 * ind k1 k2 x M u nn ≤ B := by
    intro u hu nn hnn
    have hu' : ∀ h, u h < pc.base.R h := by
      intro h
      have := Fintype.mem_piFinset.1 hu h
      simpa using this
    exact mean_fejer pc hh (s.lab i0) (s.hi i0) u nn m l (H hh) δ0 le_rfl ε hε0
      (fun r hr hrH => hε i0 u hu' nn hnn r hr hrH)
  -- main chain
  set Kq := pc.kbox ×ˢ (pc.kbox ×ˢ (pc.xret ×ˢ Q2.Mset pc)) with hKq
  have hsum_u : ∑ u ∈ pc.base.ubox, w ≤ 1 := claimPQ_eq9_sumu pc
  have step1 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
      Q2.jw pc x M k1 k2 * (∑ u ∈ pc.base.ubox, w * Tm pc (kOf k1 k2 (s.lab i0)) (s.band i0) M
        (s.hi i0) ((x : ℤ) + ∑ h : Fin pc.H, if h < s.band i0 then pc.base.q h M * (u h : ℤ) else 0)
        (-(thq pc m l k1 (s.band i0) M)) + cost) ≤
      ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
        (Q2.jw pc x M k1 k2 * (∑ u ∈ pc.base.ubox, w * (C0 * S k1 k2 x M u)) +
          Q2.jw pc x M k1 k2 * (C0 * E + cost)) := by
    refine Finset.sum_le_sum fun k1 hk1 => Finset.sum_le_sum fun k2 hk2 =>
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hjw0 _ _ _ _)
    have h2 : ∑ u ∈ pc.base.ubox, w * Tm pc (kOf k1 k2 (s.lab i0)) (s.band i0) M
        (s.hi i0) ((x : ℤ) + ∑ h : Fin pc.H, if h < s.band i0 then pc.base.q h M * (u h : ℤ) else 0)
        (-(thq pc m l k1 (s.band i0) M)) ≤
        ∑ u ∈ pc.base.ubox, w * (C0 * S k1 k2 x M u) + C0 * E := by
      calc _ ≤ ∑ u ∈ pc.base.ubox, w * (C0 * (S k1 k2 x M u + E)) :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hT k1 hk1 k2 hk2 x M u) hw0
        _ = ∑ u ∈ pc.base.ubox, w * (C0 * S k1 k2 x M u) + (∑ u ∈ pc.base.ubox, w) * (C0 * E) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ => by ring
        _ ≤ _ := by
            have : (∑ u ∈ pc.base.ubox, w) * (C0 * E) ≤ 1 * (C0 * E) :=
              mul_le_mul_of_nonneg_right hsum_u (mul_nonneg hC00 hE0)
            linarith
    linarith
  -- the first part: swap and apply the mean
  have step2 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
      Q2.jw pc x M k1 k2 * (∑ u ∈ pc.base.ubox, w * (C0 * S k1 k2 x M u)) ≤ C0 * B := by
    rw [flat4]
    have e1 : ∀ q ∈ Kq, Q2.jw pc q.2.2.1 q.2.2.2 q.1 q.2.1 *
        (∑ u ∈ pc.base.ubox, w * (C0 * S q.1 q.2.1 q.2.2.1 q.2.2.2 u)) =
        ∑ u ∈ pc.base.ubox, ∑ nn ∈ nbox pc hh N0, w * C0 * acoef pc hh nn *
          (Q2.jw pc q.2.2.1 q.2.2.2 q.1 q.2.1 * ind q.1 q.2.1 q.2.2.1 q.2.2.2 u nn) := by
      intro q _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [hS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun nn _ => by ring
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    have e2 : ∀ u ∈ pc.base.ubox, ∑ q ∈ Kq, ∑ nn ∈ nbox pc hh N0, w * C0 * acoef pc hh nn *
        (Q2.jw pc q.2.2.1 q.2.2.2 q.1 q.2.1 * ind q.1 q.2.1 q.2.2.1 q.2.2.2 u nn) ≤
        ∑ nn ∈ nbox pc hh N0, w * C0 * acoef pc hh nn * B := by
      intro u hu
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun nn hnn => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by have := hac0 nn; positivity)
      have := hmean u hu nn hnn
      rw [flat4] at this
      exact this
    refine (Finset.sum_le_sum e2).trans ?_
    have e3 : ∀ u ∈ pc.base.ubox, ∑ nn ∈ nbox pc hh N0, w * C0 * acoef pc hh nn * B =
        w * (C0 * B * ∑ nn ∈ nbox pc hh N0, acoef pc hh nn) := by
      intro u _
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun nn _ => by ring
    rw [Finset.sum_congr rfl e3, ← Finset.sum_mul]
    have ha1 := acoef_sum_le pc hh N0 (hdco hh)
    have hCB : 0 ≤ C0 * B := mul_nonneg hC00 hB0
    have hx : C0 * B * ∑ nn ∈ nbox pc hh N0, acoef pc hh nn ≤ C0 * B := by
      nlinarith
    have hy : 0 ≤ C0 * B * ∑ nn ∈ nbox pc hh N0, acoef pc hh nn :=
      mul_nonneg hCB (Finset.sum_nonneg fun nn _ => hac0 nn)
    calc (∑ u ∈ pc.base.ubox, w) * (C0 * B * ∑ nn ∈ nbox pc hh N0, acoef pc hh nn)
        ≤ 1 * (C0 * B * ∑ nn ∈ nbox pc hh N0, acoef pc hh nn) :=
          mul_le_mul_of_nonneg_right hsum_u hy
      _ ≤ C0 * B := by linarith
  have step3 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
      Q2.jw pc x M k1 k2 * (C0 * E + cost) = mR pc * (C0 * E + cost) := by
    unfold mR
    simp only [Finset.sum_mul]
  refine le_trans (le_of_eq ?_) (step1.trans ?_)
  · simp only [hcost, add_assoc]
    rfl
  simp only [Finset.sum_add_distrib]
  rw [step3]
  have := step2
  linarith

end

end H4L.PQMH
