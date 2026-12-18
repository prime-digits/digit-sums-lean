import Mathlib
import DigitSums.H4.IntPairSkeleton

open Finset Polynomial
open scoped Classical
namespace H4.IntP

open H4.Int

noncomputable section

theorem claimP_law_mass_dl1 (ct : Ctx) (hb : Fin ct.H) (M p : ℕ) (c : ℤ) :
    ∑ t ∈ Finset.range (ct.G hb), ct.dlaw hb M p c t ≤ 1 := by
  have hdw0 : ∀ (t : ℕ), 0 ≤ ct.dwt hb M p c t := fun t =>
    Finset.prod_nonneg fun _ _ => le_max_left _ _
  unfold Ctx.dlaw
  rw [← Finset.sum_div]
  exact div_le_one_of_le₀ le_rfl (Finset.sum_nonneg fun _ _ => hdw0 _)

theorem claimP_law_mass_dl1' (pc : PCtx) (k : ℕ) (hb : Fin pc.H) (M p : ℕ) (c : ℤ) :
    ∑ t ∈ Finset.range (pc.base.G hb), (pc.lab k).dlaw hb M p c t ≤ 1 :=
  claimP_law_mass_dl1 (pc.lab k) hb M p c

theorem claimP_law_mass_ctx (pc : PCtx) {N : ℕ} (s : PSched pc.H N)
    (hs : pc.SchedOKP s) :
    pc.lawMass s ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 := by
  have hs' : pc.base.SchedOK s.toSched := hs
  have hux : ∀ (x : ℤ) (M k1 k2 : ℕ), ∑ u ∈ pc.base.ubox, ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
      pc.lawW s x M k1 k2 u t t' ≤ pc.jw x M k1 k2 := by
    intro x M k1 k2
    have hjw := pc.jw_nonneg x M k1 k2
    have hdraw : ∀ (u : Fin pc.H → ℕ),
        ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s, ∏ i, ((pc.lab (kOf k1 k2 (s.lab i))).dlaw (s.band i) M
            (s.hi i) (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
          (pc.lab (kOf k1 k2 (s.lab i))).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t' i)) ≤ 1 := by
      intro u
      refine claim_law_mass_abs (fun i => Finset.range (pc.base.G (s.band i)))
        (fun i => (s.band i : ℕ))
        (fun i t t' => (pc.lab (kOf k1 k2 (s.lab i))).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
          (pc.lab (kOf k1 k2 (s.lab i))).dlaw (s.band i) M (s.hi i)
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
        exact mul_le_one₀ (claimP_law_mass_dl1' pc _ _ _ _ _)
          (Finset.sum_nonneg fun _ _ => Ctx.dlaw_nonneg _ _ _ _ _ _)
          (claimP_law_mass_dl1' pc _ _ _ _ _)
    have hA : ∀ u, ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s, pc.lawW s x M k1 k2 u t t'
        ≤ pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ := by
      intro u
      have hA0 : 0 ≤ pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ :=
        mul_nonneg hjw (Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
      calc ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s, pc.lawW s x M k1 k2 u t t'
          = (pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
            ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s, ∏ i, ((pc.lab (kOf k1 k2 (s.lab i))).dlaw
              (s.band i) M (s.hi i) (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
              (pc.lab (kOf k1 k2 (s.lab i))).dlaw (s.band i) M (s.hi i)
                (pc.base.cornerPos s.toSched x M u t t' i) (t' i)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            rfl
        _ ≤ (pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) * 1 :=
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
    calc ∑ u ∈ pc.base.ubox, ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s, pc.lawW s x M k1 k2 u t t'
        ≤ ∑ u ∈ pc.base.ubox, pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ :=
          Finset.sum_le_sum fun u _ => hA u
      _ = pc.jw x M k1 k2 * ∑ u ∈ pc.base.ubox, ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ pc.jw x M k1 k2 * 1 := mul_le_mul_of_nonneg_left hsumu hjw
      _ = _ := mul_one _
  unfold PCtx.lawMass
  refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
  calc _ ≤ ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, pc.jw (x : ℤ) M k1 k2 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hux x M k1 k2
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
          Finset.sum_nonneg fun M _ => pc.jw_nonneg _ _ _ _
        intro x hx
        simp only [PCtx.xret, PCtx.xN, Finset.mem_Ico, Finset.mem_range] at hx ⊢
        have h2 : 2 * pc.b * pc.Xn ≤ 4 * pc.b * pc.Xn := by
          nlinarith [Nat.zero_le (pc.b * pc.Xn)]
        omega

theorem claimP_law_mass_holds (h_mass : claimP_mass) : claimP_law_mass := by
  intro b hb P hd hlead γ hγ D u hu
  refine pregime_mono (h_mass b hb P hd hlead γ hγ D u hu) ?_
  intro pp hpp ν1 bands hB Nmax
  obtain ⟨c, hc, C, hC, ν0, H⟩ := hpp ν1 bands hB
  have hlim : Filter.Tendsto (fun ν : ℕ => C * ((b : ℝ) ^ ν) ^ (-c)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun ν : ℕ => (b : ℝ) ^ ν) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hb)
    have h2 := (tendsto_rpow_neg_atTop hc).comp h1
    simpa using h2.const_mul C
  obtain ⟨ν3, H3⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  refine ⟨max ν0 ν3, fun ν hν K hK N _ s hs => ?_⟩
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hν3 : ν3 ≤ ν := le_trans (le_max_right _ _) hν
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  have hm := (H ν hν0 K hK).1
  have hl := claimP_law_mass_ctx pc s hs
  have h3 := H3 ν hν3
  have hmm : (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      ∑ M ∈ pc.base.Mset, pc.jw (x : ℤ) M k1 k2) ≤ 2 := by
    have := (abs_le.1 hm).2
    linarith
  exact le_trans hl hmm

end

end H4.IntP
