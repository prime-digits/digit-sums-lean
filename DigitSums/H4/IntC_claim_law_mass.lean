import Mathlib
import DigitSums.H4.IntSkeleton

open Finset Polynomial
namespace H4.Int

theorem claim_law_mass_decomp {N : ℕ} (S : Fin N → Finset ℕ) (i : Fin N)
    (g : (Fin N → ℕ) → ℝ) :
    ∑ t ∈ Fintype.piFinset S, g t =
      ∑ t ∈ Fintype.piFinset (Function.update S i {0}), ∑ a ∈ S i, g (Function.update t i a) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun x _ => Function.update x.1 i x.2)
    (fun t _ => ⟨Function.update t i 0, t i⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t, a⟩ h
    simp only [Finset.mem_sigma, Fintype.mem_piFinset] at h ⊢
    intro k
    by_cases hk : k = i
    · subst hk; simpa using h.2
    · have := h.1 k
      simpa [Function.update_of_ne hk, hk] using this
  · intro t h
    simp only [Finset.mem_sigma, Fintype.mem_piFinset] at h ⊢
    refine ⟨fun k => ?_, by simpa using h i⟩
    by_cases hk : k = i
    · subst hk; simp
    · simpa [Function.update_of_ne hk, hk] using h k
  · rintro ⟨t, a⟩ h
    simp only [Finset.mem_sigma, Fintype.mem_piFinset] at h
    have ht := h.1 i
    simp only [Function.update_self, Finset.mem_singleton] at ht
    simp [ht]
  · intro t h
    simp
  · intro x h
    rfl

theorem claim_law_mass_abs {N : ℕ} (S : Fin N → Finset ℕ) (r : Fin N → ℕ)
    (F : Fin N → (Fin N → ℕ) → (Fin N → ℕ) → ℝ)
    (hF0 : ∀ i t t', 0 ≤ F i t t')
    (hdep : ∀ i t t' t2 t2', (∀ j, (r j < r i ∨ j = i) → t j = t2 j ∧ t' j = t2' j) →
      F i t t' = F i t2 t2')
    (hnorm : ∀ i t t', ∑ a ∈ S i, ∑ b ∈ S i,
      F i (Function.update t i a) (Function.update t' i b) ≤ 1) :
    ∑ t ∈ Fintype.piFinset S, ∑ t' ∈ Fintype.piFinset S, ∏ j, F j t t' ≤ 1 := by
  classical
  have key : ∀ T : Finset (Fin N),
      ∑ t ∈ Fintype.piFinset (fun k => if k ∈ T then S k else {0}),
        ∑ t' ∈ Fintype.piFinset (fun k => if k ∈ T then S k else {0}), ∏ j ∈ T, F j t t' ≤ 1 := by
    intro T
    induction T using Finset.induction_on_max_value r with
    | empty => simp
    | insert i T hi hmax ih =>
      set S' : Fin N → Finset ℕ := fun k => if k ∈ insert i T then S k else {0} with hS'
      have hupd : Function.update S' i {0} = fun k => if k ∈ T then S k else {0} := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [hi]
        · simp [Function.update_of_ne hk, hS', hk]
      have hSi : S' i = S i := by simp [hS']
      rw [claim_law_mass_decomp S' i, hupd]
      set B := Fintype.piFinset (fun k => if k ∈ T then S k else {0}) with hB
      calc ∑ t ∈ B, ∑ a ∈ S' i, ∑ t' ∈ Fintype.piFinset S',
            ∏ j ∈ insert i T, F j (Function.update t i a) t'
          = ∑ t ∈ B, ∑ t' ∈ B, ∑ a ∈ S i, ∑ b ∈ S i,
              ∏ j ∈ insert i T, F j (Function.update t i a) (Function.update t' i b) := by
            refine Finset.sum_congr rfl fun t ht => ?_
            rw [hSi]
            have : ∀ a ∈ S i, ∑ t' ∈ Fintype.piFinset S',
                ∏ j ∈ insert i T, F j (Function.update t i a) t' =
                ∑ t' ∈ B, ∑ b ∈ S i,
                  ∏ j ∈ insert i T, F j (Function.update t i a) (Function.update t' i b) := by
              intro a _
              rw [claim_law_mass_decomp S' i, hupd, hSi]
            rw [Finset.sum_congr rfl this, Finset.sum_comm]
        _ ≤ ∑ t ∈ B, ∑ t' ∈ B, ∏ j ∈ T, F j t t' := by
            refine Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun t' ht' => ?_
            have hP : ∀ a b, ∏ j ∈ T, F j (Function.update t i a) (Function.update t' i b)
                = ∏ j ∈ T, F j t t' := by
              intro a b
              refine Finset.prod_congr rfl fun j hj => hdep j _ _ _ _ fun k hk => ?_
              have hji : j ≠ i := fun h => hi (h ▸ hj)
              have hki : k ≠ i := by
                rcases hk with hk | hk
                · have := hmax j hj
                  intro h; subst h; omega
                · exact hk ▸ hji
              simp [Function.update_of_ne hki]
            have hP0 : 0 ≤ ∏ j ∈ T, F j t t' := Finset.prod_nonneg fun j _ => hF0 _ _ _
            calc ∑ a ∈ S i, ∑ b ∈ S i, ∏ j ∈ insert i T,
                  F j (Function.update t i a) (Function.update t' i b)
                = (∑ a ∈ S i, ∑ b ∈ S i,
                    F i (Function.update t i a) (Function.update t' i b)) * ∏ j ∈ T, F j t t' := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun b _ => ?_
                  rw [Finset.prod_insert hi, hP]
              _ ≤ 1 * ∏ j ∈ T, F j t t' := mul_le_mul_of_nonneg_right (hnorm i t t') hP0
              _ = _ := one_mul _
        _ ≤ 1 := ih
  have := key Finset.univ
  simpa using this


theorem claim_law_mass_ctx (ct : Ctx) (hZ : 0 ≤ ct.Z 1) {N : ℕ} (s : Sched ct.H N)
    (hs : ct.SchedOK s) :
    ct.lawMass s ≤ ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M := by
  classical
  have hjw : ∀ x M, 0 ≤ ct.jw x M := by
    intro x M
    unfold Ctx.jw
    refine div_nonneg (div_nonneg ?_ hZ) (by positivity)
    unfold Ctx.Wext
    split_ifs
    · unfold Ctx.W
      refine Finset.prod_nonneg fun τ _ => ?_
      unfold ptent
      have hσ : 0 ≤ 1 * ct.sig τ := by
        unfold Ctx.sig Ctx.Xr
        rw [one_mul]
        exact Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _
      exact mul_nonneg (inv_nonneg.2 hσ) (le_max_left _ _)
    · exact le_refl _
  have hdw0 : ∀ (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ), 0 ≤ ct.dwt hb M p c t := fun hb M p c t =>
    Finset.prod_nonneg fun _ _ => le_max_left _ _
  have hdl0 : ∀ (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ), 0 ≤ ct.dlaw hb M p c t := fun hb M p c t =>
    div_nonneg (hdw0 _ _ _ _ _) (Finset.sum_nonneg fun _ _ => hdw0 _ _ _ _ _)
  have hdl1 : ∀ (hb : Fin ct.H) (M p : ℕ) (c : ℤ), ∑ t ∈ Finset.range (ct.G hb), ct.dlaw hb M p c t ≤ 1 := by
    intro hb M p c
    unfold Ctx.dlaw
    rw [← Finset.sum_div]
    exact div_le_one_of_le₀ le_rfl (Finset.sum_nonneg fun _ _ => hdw0 _ _ _ _ _)
  -- the draw part
  have hdraw : ∀ (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ),
      ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, ∏ i, (ct.dlaw (s.band i) M (s.hi i)
          (ct.cornerPos s x M u t t' i) (t i) *
        ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t' i)) ≤ 1 := by
    intro x M u
    refine claim_law_mass_abs (fun i => Finset.range (ct.G (s.band i))) (fun i => (s.band i : ℕ))
      (fun i t t' => ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t i) *
        ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t' i))
      (fun i t t' => mul_nonneg (hdl0 _ _ _ _ _) (hdl0 _ _ _ _ _)) ?_ ?_
    · intro i t t' t2 t2' h
      have hc : ct.cornerPos s x M u t t' i = ct.cornerPos s x M u t2 t2' i := by
        unfold Ctx.cornerPos
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : s.corner i j = true
        · have hlt := (hs i).2.2.2.2 j hj
          have := h j (Or.inl (by exact_mod_cast hlt))
          simp [hj, this.1, this.2]
        · simp [hj]
      rw [hc, (h i (Or.inr rfl)).1, (h i (Or.inr rfl)).2]
    · intro i t t'
      have hc : ∀ a b, ct.cornerPos s x M u (Function.update t i a) (Function.update t' i b) i
          = ct.cornerPos s x M u t t' i := by
        intro a b
        unfold Ctx.cornerPos
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji
          have : s.corner j j = false := by
            by_contra hh
            have := (hs j).2.2.2.2 j (by simpa using hh)
            exact lt_irrefl _ this
          simp [this]
        · simp [Function.update_of_ne hji]
      simp only [hc, Function.update_self]
      rw [← Finset.sum_mul_sum]
      exact mul_le_one₀ (hdl1 _ _ _ _) (Finset.sum_nonneg fun _ _ => hdl0 _ _ _ _ _) (hdl1 _ _ _ _)
  have hux : ∀ (x : ℤ) (M : ℕ), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, ct.lawW s x M u t t'
      ≤ ct.jw x M := by
    intro x M
    have hA : ∀ u, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, ct.lawW s x M u t t'
        ≤ ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := by
      intro u
      have hA0 : 0 ≤ ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ :=
        mul_nonneg (hjw _ _) (Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
      calc ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, ct.lawW s x M u t t'
          = (ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
            ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, ∏ i, (ct.dlaw (s.band i) M (s.hi i)
              (ct.cornerPos s x M u t t' i) (t i) *
            ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t' i)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            rfl
        _ ≤ (ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * 1 :=
            mul_le_mul_of_nonneg_left (hdraw x M u) hA0
        _ = _ := mul_one _
    have hsumu : ∑ u ∈ ct.ubox, ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ ≤ 1 := by
      unfold Ctx.ubox
      rw [← Finset.prod_univ_sum (ι := Fin ct.H) (fun h => Finset.range (ct.R h))
        (fun h (_ : ℕ) => ((ct.R h : ℝ))⁻¹)]
      refine Finset.prod_le_one₀ (fun h _ => ?_) fun h _ => ?_
      · exact Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
      · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        by_cases h0 : (ct.R h : ℝ) = 0
        · simp [h0]
        · rw [mul_inv_cancel₀ h0]
    calc ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, ct.lawW s x M u t t'
        ≤ ∑ u ∈ ct.ubox, ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ :=
          Finset.sum_le_sum fun u _ => hA u
      _ = ct.jw x M * ∑ u ∈ ct.ubox, ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ ct.jw x M * 1 := mul_le_mul_of_nonneg_left hsumu (hjw _ _)
      _ = _ := mul_one _
  unfold Ctx.lawMass
  calc _ ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hux x M
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
          Finset.sum_nonneg fun M _ => hjw _ _
        intro x hx
        simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
        omega


theorem claim_law_mass_proof (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s → (cts ν).lawMass s ≤ 2)) := by
  have h := regime_and (claim_eq4 b hb P hd hlead) (claim_mass b hb P hd hlead)
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  refine ⟨χ0, hχ0, fun χ hχ hχ' => ?_⟩
  have hG := G χ hχ hχ'
  intro ν1 bands hbands Nmax
  obtain ⟨c1, hc1, C1, hC1, ν01, H1⟩ := hG.1 ν1 bands hbands
  obtain ⟨c, hc, C, hC, ν02, H2⟩ := hG.2 ν1 bands hbands
  have hlim : Filter.Tendsto (fun ν : ℕ => C * ((b : ℝ) ^ ν) ^ (-c)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun ν : ℕ => (b : ℝ) ^ ν) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hb)
    have h2 := (tendsto_rpow_neg_atTop hc).comp h1
    simpa using h2.const_mul C
  obtain ⟨ν03, H3⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  refine ⟨max (max ν01 ν02) ν03, fun ν hν N _ s hs => ?_⟩
  have hν1 : ν01 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν2 : ν02 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν3 : ν03 ≤ ν := le_trans (le_max_right _ _) hν
  have hZ := (H1 ν hν1).2.2
  have hm := (H2 ν hν2).1
  have hl := claim_law_mass_ctx _ (by linarith) s hs
  have h3 := H3 ν hν3
  have hmm : (∑ x ∈ Finset.range (4 * ((⟨b, P, ⟨m, E, a0, k, CP, η1, χ⟩, ν, bands ν⟩ : Ctx)).Xn),
      ∑ M ∈ (⟨b, P, ⟨m, E, a0, k, CP, η1, χ⟩, ν, bands ν⟩ : Ctx).Mset,
        (⟨b, P, ⟨m, E, a0, k, CP, η1, χ⟩, ν, bands ν⟩ : Ctx).jw x M) ≤ 2 := by
    have := (abs_le.1 hm).2
    linarith
  exact le_trans hl hmm

example : type_of% @claim_law_mass_proof = type_of% @claim_law_mass := rfl

end H4.Int
