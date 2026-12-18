import DigitSums.H4L.PQMH_Defs

/-! # Q10117 / mixed_harm, step 2: the COUPLED draw move.

`claimPQ_eq9_move_fixedG` bounds the moved conditional mean by a bound `Λ' u` uniform in the corner
`c` of the moved draw (`sup_c`), which fails at `d = 2`.  Here the bound `ψ` is kept as a function
of the (shifted) uniform coordinates, so the corner stays coupled to `(x, u, t, t')`; the earlier
path shifts are then undone by `claim_eq9_undo_abs` (PR "Quadratics": "Undo the earlier path shifts
in reverse order in their uniform coordinates"). The proof is `claimPQ_eq9_move_fixedG`'s up to
the core bound (copied verbatim), then a new ending. -/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4L.PQMH

open H4 H4.Int H4.IntP H4.IntPQ

noncomputable section

set_option maxHeartbeats 2000000 in
theorem move_coupledG (ct : Ctx) (Bx : ℕ) (P1 P2 : ℤ[X]) (hG : ∀ hh : Fin ct.H, 1 ≤ ct.G hh)
    (hR : ∀ hh : Fin ct.H, 1 ≤ ct.R hh) {N : ℕ}
    (s : Sched ct.H N) (hs : ct.SchedOK s)
    (dlw : Fin N → Fin ct.H → ℕ → ℕ → ℤ → ℕ → ℝ)
    (hdw0 : ∀ i (hb : Fin ct.H) M p c a, 0 ≤ dlw i hb M p c a)
    (hdw1 : ∀ i (hb : Fin ct.H) M p c, ∑ a ∈ Finset.range (ct.G hb), dlw i hb M p c a = 1)
    (l n : ℤ) (v : ℕ) (ω : Fin N → Bool) (m : ℤ)
    (i0 : Fin N) (hi0 : ω i0 = true) (hmax0 : ∀ i, ω i = true → s.band i ≤ s.band i0)
    (x M : ℕ) (ψ : (Fin ct.H → ℤ) → ℝ) (hψ0 : ∀ w, 0 ≤ ψ w) (hψ1 : ∀ w, ψ w ≤ 1)
    (hψ : ∀ (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ),
      claimPQ_eq9_tsG ct (dlw i0 (s.band i0) M (s.hi i0) (ct.cornerPos s x M u t t' i0))
        (s.band i0) M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ))
        (((m * l : ℤ) : ℝ) / (ct.b : ℝ) ^ Bx) P1 ≤
      ψ (fun h => (u h : ℤ) + ∑ i, if s.corner i0 i = true ∧ s.band i = h then
        ((t i : ℤ) - t' i) else 0)) :
    ‖∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      (((∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ∏ i, (dlw i (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t i) * dlw i (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t' i)) : ℝ) : ℂ) *
        Spec.e (m * claimPQ_eq9_mphG ct s x M u t t' l n v ω P1 P2 Bx)‖ ≤
      ∑ u ∈ ct.ubox, (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ψ (fun h => (u h : ℤ)) +
        2 * ((ct.G (s.band i0) : ℝ) / ct.R (s.band i0)) +
        ∑ i : Fin N, (ct.G (s.band i) : ℝ) / ct.R (s.band i) := by
  classical
  set hh := s.band i0 with hhh
  set w : ℝ := ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ with hw
  have hw0 : 0 ≤ w := Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  set Gs : Fin N → ℕ := fun i => ct.G (s.band i) with hGs
  set dl : Fin N → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℕ → ℝ := fun i u t t' a =>
    dlw i (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) a with hdl
  set F : Fin N → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ := fun i u t t' =>
    dl i u t t' (t i) * dl i u t t' (t' i) with hF
  set Φ : (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℂ := fun u t t' =>
    Spec.e (m * claimPQ_eq9_mphG ct s x M u t t' l n v ω P1 P2 Bx) with hΦ
  have hdl0 : ∀ i u t t' a, 0 ≤ dl i u t t' a := fun i u t t' a => hdw0 _ _ _ _ _ _
  have hF0 : ∀ i u t t', 0 ≤ F i u t t' := fun i u t t' => mul_nonneg (hdl0 _ _ _ _ _) (hdl0 _ _ _ _ _)
  -- corner invariances
  have hcU : ∀ j u (h : Fin ct.H) a t t', s.band j ≤ h →
      ct.cornerPos s x M (Function.update u h a) t t' j = ct.cornerPos s x M u t t' j := by
    intro j u h a t t' hjh
    unfold Ctx.cornerPos
    congr 2
    refine Finset.sum_congr rfl fun h' _ => ?_
    by_cases hlt : h' < s.band j
    · have : h' ≠ h := fun e => by subst e; exact absurd hjh (not_le.2 hlt)
      simp [hlt, Function.update_of_ne this]
    · simp [hlt]
  have hcT : ∀ i u t t' t2 t2', (∀ j, ((s.band j : ℕ) < s.band i ∨ j = i) →
      t j = t2 j ∧ t' j = t2' j) → ct.cornerPos s x M u t t' i = ct.cornerPos s x M u t2 t2' i := by
    intro i u t t' t2 t2' h
    unfold Ctx.cornerPos
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : s.corner i j = true
    · have hlt := (hs i).2.2.2.2 j hj
      have := h j (Or.inl (by exact_mod_cast hlt))
      simp [hj, this.1, this.2]
    · simp [hj]
  have hcS : ∀ i u t t' a b, ct.cornerPos s x M u (Function.update t i a)
      (Function.update t' i b) i = ct.cornerPos s x M u t t' i := by
    intro i u t t' a b
    unfold Ctx.cornerPos
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      have : s.corner j j = false := by
        by_contra hh'
        have := (hs j).2.2.2.2 j (by simpa using hh')
        exact lt_irrefl _ this
      simp [this]
    · simp [Function.update_of_ne hji]
  have hFU : ∀ j u (h : Fin ct.H) a t t', s.band j ≤ h →
      F j (Function.update u h a) t t' = F j u t t' := by
    intro j u h a t t' hjh; simp only [hF, hdl, hcU j u h a t t' hjh]
  have hFT : ∀ i u t t' t2 t2', (∀ j, ((s.band j : ℕ) < s.band i ∨ j = i) →
      t j = t2 j ∧ t' j = t2' j) → F i u t t' = F i u t2 t2' := by
    intro i u t t' t2 t2' h
    simp only [hF, hdl]
    rw [hcT i u t t' t2 t2' h, (h i (Or.inr rfl)).1, (h i (Or.inr rfl)).2]
  have hnorm1 : ∀ i u t t', ∑ a ∈ Finset.range (Gs i), ∑ b ∈ Finset.range (Gs i),
      F i u (Function.update t i a) (Function.update t' i b) = 1 := by
    intro i u t t'
    simp only [hF, hdl, hcS, Function.update_self, hGs]
    rw [← Finset.sum_mul_sum, hdw1, one_mul]
  -- zc invariance
  have hzc : ∀ j u t t' a b (ω' : Fin N → Bool), ω' j = false →
      ct.zc s x M u (Function.update t j a) (Function.update t' j b) ω' = ct.zc s x M u t t' ω' := by
    intro j u t t' a b ω' hj
    unfold Ctx.zc
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [Function.update_of_ne hij]
  set J : Finset (Fin N) := Finset.univ.filter (fun j => (s.band i0 : ℕ) < s.band j) with hJ
  have hωJ : ∀ j ∈ J, ω j = false := by
    intro j hj
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra h
    have := hmax0 j (by simpa using h)
    have : (s.band j : ℕ) ≤ s.band i0 := this
    omega
  have hΦJ : ∀ j ∈ J, ∀ u t t' a b, Φ u (Function.update t j a) (Function.update t' j b) = Φ u t t' := by
    intro j hj u t t' a b
    simp only [hΦ, claimPQ_eq9_mphG]
    rw [hzc j u t t' a b ω (hωJ j hj), hzc j u t t' a b (fun _ => false) rfl]
  have hJr : ∀ j ∈ J, ∀ i ∉ J, (s.band i : ℕ) < s.band j := by
    intro j hj i hi
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj hi
    omega
  have hbox : ct.tbox s = claim_eq9_box Gs Finset.univ := by
    unfold claim_eq9_box Ctx.tbox; simp [hGs]
  -- step A/B: integrate out the later steps
  have hAB : ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      (((∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ∏ i, (dlw i (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t i) * dlw i (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t' i)) : ℝ) : ℂ) *
        Spec.e (m * claimPQ_eq9_mphG ct s x M u t t' l n v ω P1 P2 Bx) =
      ∑ u ∈ ct.ubox, (w : ℂ) * ∑ t ∈ claim_eq9_box Gs Jᶜ, ∑ t' ∈ claim_eq9_box Gs Jᶜ,
        ((∏ i ∈ Jᶜ, F i u t t' : ℝ) : ℂ) * Φ u t t' := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← claim_eq9_intout (fun i => (s.band i : ℕ)) Gs (fun i t t' => F i u t t')
      (fun i t t' t2 t2' h => hFT i u t t' t2 t2' h) (Φ u) J hJr
      (fun j hj t t' a b => hΦJ j hj u t t' a b) (fun j _ t t' => hnorm1 j u t t'), ← hbox,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    simp only [hF, hdl, hΦ, hw]
    push_cast
    ring
  rw [hAB]
  have hi0C : i0 ∈ Jᶜ := by simp [hJ]
  set C' := Jᶜ.erase i0 with hC'
  set S' : Fin N → Finset ℕ := fun k => if k ∈ Jᶜ then Finset.range (Gs k) else {0} with hS'
  have hupd : Function.update S' i0 {0} = fun k => if k ∈ C' then Finset.range (Gs k) else {0} := by
    funext k
    by_cases hk : k = i0
    · subst hk; simp [hC']
    · simp [Function.update_of_ne hk, hS', hC', hk]
  have hSi : S' i0 = Finset.range (Gs i0) := by
    show (if i0 ∈ Jᶜ then Finset.range (Gs i0) else {0}) = _
    rw [if_pos hi0C]
  have hbC : claim_eq9_box Gs Jᶜ = Fintype.piFinset S' := rfl
  have hbC' : claim_eq9_box Gs C' =
      Fintype.piFinset (fun k => if k ∈ C' then Finset.range (Gs k) else {0}) := rfl
  set Su : Fin ct.H → Finset ℕ := fun h => Finset.range (ct.R h) with hSu
  set U' := Fintype.piFinset (Function.update Su hh {0}) with hU'
  have hub : ct.ubox = Fintype.piFinset Su := rfl
  set κ : ℝ := ((m * l : ℤ) : ℝ) / (ct.b : ℝ) ^ Bx with hκ
  set κ2 : ℝ := ((m * n : ℤ) : ℝ) / (ct.b : ℝ) ^ v with hκ2
  set A1 : (Fin ct.H → ℕ) → ℤ → ℂ := fun u' w' => Spec.e (κ * (((derivative P1).eval
    (claim_eq9_z0' ct x M u' hh + ct.q hh M * w') : ℤ) : ℝ)) with hA1
  set B1 : (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℕ → ℤ → ℂ := fun u' t t' b w' =>
    Spec.e (κ2 * (((derivative P2).eval (claim_eq9_z0' ct x M u' hh + ct.q hh M * (w' - b) +
      claim_eq9_ssh ct s ω i0 M t t') : ℤ) : ℝ)) with hB1
  set Q : (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ := fun u' t t' =>
    ∏ i ∈ C', F i u' t t' with hQ
  have hQ0 : ∀ u' t t', 0 ≤ Q u' t t' := fun u' t t' => Finset.prod_nonneg fun i _ => hF0 _ _ _ _
  have hfac : ∀ u' t t' (a b c : ℕ),
      ((∏ i ∈ Jᶜ, F i (Function.update u' hh c) (Function.update t i0 a)
        (Function.update t' i0 b) : ℝ) : ℂ) *
        Φ (Function.update u' hh c) (Function.update t i0 a) (Function.update t' i0 b) =
      ((dl i0 u' t t' a * dl i0 u' t t' b * Q u' t t' : ℝ) : ℂ) *
        (A1 u' c * B1 u' t t' b ((c : ℤ) + a)) := by
    intro u' t t' a b c
    rw [← Finset.mul_prod_erase Jᶜ _ hi0C]
    have h1 : F i0 (Function.update u' hh c) (Function.update t i0 a) (Function.update t' i0 b) =
        dl i0 u' t t' a * dl i0 u' t t' b := by
      simp only [hF, hdl, Function.update_self]
      rw [hcU i0 u' hh c _ _ le_rfl, hcS]
    have h2 : ∏ i ∈ C', F i (Function.update u' hh c) (Function.update t i0 a)
        (Function.update t' i0 b) = Q u' t t' := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjC : j ∈ Jᶜ := Finset.mem_of_mem_erase hj
      have hj0 : j ≠ i0 := Finset.ne_of_mem_erase hj
      have hjh : s.band j ≤ hh := by
        simp only [hJ, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_lt] at hjC
        exact_mod_cast hjC
      rw [hFU j u' hh c _ _ hjh]
      refine hFT j u' _ _ _ _ fun k hk => ?_
      have hk0 : k ≠ i0 := by
        rcases hk with hk | hk
        · intro e; subst e
          have : (s.band j : ℕ) ≤ s.band k := by exact_mod_cast hjh
          omega
        · exact hk ▸ hj0
      simp [Function.update_of_ne hk0]
    rw [h1, h2]
    have h3 := claimPQ_eq9_phase_splitG ct Bx P1 P2 s l n v ω m i0 hi0 x M u' t t' a b c
    simp only [hΦ]
    rw [h3]
  -- decomposition
  have hdec : ∑ u ∈ ct.ubox, (w : ℂ) * ∑ t ∈ claim_eq9_box Gs Jᶜ, ∑ t' ∈ claim_eq9_box Gs Jᶜ,
      ((∏ i ∈ Jᶜ, F i u t t' : ℝ) : ℂ) * Φ u t t' =
      ∑ u' ∈ U', ∑ t ∈ claim_eq9_box Gs C', ∑ t' ∈ claim_eq9_box Gs C', ∑ b ∈ Finset.range (Gs i0),
        ((w * dl i0 u' t t' b * Q u' t t' : ℝ) : ℂ) *
          ∑ a ∈ Finset.range (Gs i0), ((dl i0 u' t t' a : ℝ) : ℂ) *
            ∑ c ∈ Finset.range (ct.R hh), A1 u' c * B1 u' t t' b ((c : ℤ) + a) := by
    rw [hub, claim_eq9_decomp Su hh]
    refine Finset.sum_congr rfl fun u' _ => ?_
    have e1 : ∀ c, (w : ℂ) * ∑ t ∈ claim_eq9_box Gs Jᶜ, ∑ t' ∈ claim_eq9_box Gs Jᶜ,
        ((∏ i ∈ Jᶜ, F i (Function.update u' hh c) t t' : ℝ) : ℂ) * Φ (Function.update u' hh c) t t' =
        ∑ t ∈ claim_eq9_box Gs C', ∑ a ∈ Finset.range (Gs i0), ∑ t' ∈ claim_eq9_box Gs C',
          ∑ b ∈ Finset.range (Gs i0), ((w * dl i0 u' t t' b * Q u' t t' : ℝ) : ℂ) *
            (((dl i0 u' t t' a : ℝ) : ℂ) * (A1 u' c * B1 u' t t' b ((c : ℤ) + a))) := by
      intro c
      rw [hbC, claim_eq9_decomp S' i0, hupd, hSi, ← hbC', Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [claim_eq9_decomp S' i0, hupd, hSi, ← hbC', Finset.mul_sum]
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hfac]
      push_cast
      ring
    have hSuh : Su hh = Finset.range (ct.R hh) := rfl
    rw [hSuh, Finset.sum_congr rfl fun c _ => e1 c, claim_eq9_perm5]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ =>
      Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hdec]
  have hrange : ∀ (R : ℕ) (g : ℤ → ℂ), ∑ c ∈ Finset.range R, g (c : ℤ) =
      ∑ c ∈ Finset.Ico (0 : ℤ) R, g c := by
    intro R g
    have hinj : Set.InjOn (fun a : ℕ => (a : ℤ)) ((Finset.range R : Finset ℕ) : Set ℕ) := by
      intro x _ y _ h; simpa using h
    have himg : (Finset.range R).image (fun a : ℕ => (a : ℤ)) = Finset.Ico (0 : ℤ) R := by
      ext z; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨a, ha, rfl⟩; omega
      · intro h; exact ⟨z.toNat, by omega, by omega⟩
    rw [← himg, Finset.sum_image (f := g) hinj]
  have hrangeR : ∀ (R : ℕ) (g : ℤ → ℝ), ∑ c ∈ Finset.range R, g (c : ℤ) =
      ∑ c ∈ Finset.Ico (0 : ℤ) R, g c := by
    intro R g
    have hinj : Set.InjOn (fun a : ℕ => (a : ℤ)) ((Finset.range R : Finset ℕ) : Set ℕ) := by
      intro x _ y _ h; simpa using h
    have himg : (Finset.range R).image (fun a : ℕ => (a : ℤ)) = Finset.Ico (0 : ℤ) R := by
      ext z; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨a, ha, rfl⟩; omega
      · intro h; exact ⟨z.toNat, by omega, by omega⟩
    rw [← himg, Finset.sum_image (f := g) hinj]
  set Φψ : (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ := fun u t t' =>
    ψ (fun h => (u h : ℤ) + ∑ i, if s.corner i0 i = true ∧ s.band i = h then
      ((t i : ℤ) - t' i) else 0) with hΦψ
  set L : (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ := fun u' t t' =>
    ∑ c ∈ Finset.range (ct.R hh), Φψ (Function.update u' hh c) t t' with hL
  have hL0 : ∀ u' t t', 0 ≤ L u' t t' := fun u' t t' => Finset.sum_nonneg fun c _ => hψ0 _
  have hcore : ∀ u' t t' b, ‖∑ a ∈ Finset.range (Gs i0), ((dl i0 u' t t' a : ℝ) : ℂ) *
      ∑ c ∈ Finset.range (ct.R hh), A1 u' c * B1 u' t t' b ((c : ℤ) + a)‖ ≤
      L u' t t' + 2 * (Gs i0 : ℝ) := by
    intro u' t t' b
    have e1 : ∀ a : ℕ, ∑ c ∈ Finset.range (ct.R hh), A1 u' c * B1 u' t t' b ((c : ℤ) + a) =
        ∑ c ∈ Finset.Ico (0 : ℤ) (ct.R hh), A1 u' c * B1 u' t t' b (c + a) :=
      fun a => hrange _ (fun c => A1 u' c * B1 u' t t' b (c + a))
    simp only [e1]
    have hc := claim_eq9_core1D (ct.R hh) (Gs i0) (hR hh) (dl i0 u' t t') (hdl0 i0 u' t t')
      (hdw1 _ _ _ _ _) (A1 u') (B1 u' t t' b)
      (fun w' => by simp only [hA1]; rw [H4.norm_e]) (fun w' => by simp only [hB1]; rw [H4.norm_e])
    refine hc.trans (add_le_add ?_ le_rfl)
    rw [← hrangeR (ct.R hh) (fun c => ‖∑ a ∈ Finset.range (Gs i0), ((dl i0 u' t t' a : ℝ) : ℂ) *
      A1 u' (c - a)‖)]
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 := hψ (Function.update u' hh c) t t'
    rw [hcU i0 u' hh c t t' le_rfl] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [← claimPQ_eq9_tsum_eqG ct P1 s i0 x M u' t t' c]
  have hdraw : ∀ u', ∑ t ∈ claim_eq9_box Gs C', ∑ t' ∈ claim_eq9_box Gs C',
      Q u' t t' * ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b ≤ 1 := by
    intro u'
    have hk := claim_eq9_key Gs (fun i => (s.band i : ℕ)) (fun j t t' => F j u' t t')
      (fun j t t' => hF0 _ _ _ _) (fun j t t' t2 t2' h => hFT j u' t t' t2 t2' h)
      (fun j t t' => (hnorm1 j u' t t').le) C'
    refine le_trans (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_) hk
    have h1 : ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b ≤ 1 := by
      rw [hdw1]
    calc Q u' t t' * ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b ≤ Q u' t t' * 1 :=
          mul_le_mul_of_nonneg_left h1 (hQ0 _ _ _)
      _ = _ := mul_one _
  have hU'w : ∑ u' ∈ U', w ≤ ((ct.R hh : ℝ))⁻¹ := claim_eq9_Uw ct hh
  have hone : ∀ u' t t', ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b = 1 :=
    fun u' t t' => hdw1 _ _ _ _ _
  -- the corner steps lie in `C'`
  have hsub : ∀ i, s.corner i0 i = true → i ∈ C' := by
    intro i hi
    have hlt := (hs i0).2.2.2.2 i hi
    have hlt' : (s.band i : ℕ) < s.band i0 := hlt
    simp only [hC', Finset.mem_erase, Finset.mem_compl, hJ, Finset.mem_filter, Finset.mem_univ,
      true_and, not_lt]
    refine ⟨fun e => ?_, ?_⟩
    · subst e; exact lt_irrefl _ hlt'
    · omega
  have hC'J : ∀ j ∈ C', s.band j ≤ hh := by
    intro j hj
    have hjC : j ∈ Jᶜ := Finset.mem_of_mem_erase hj
    simp only [hJ, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_lt] at hjC
    exact_mod_cast hjC
  set D : Fin N → ℕ → ℕ → ℤ := fun i a b => if s.corner i0 i = true then (a : ℤ) - b else 0
    with hD
  have hshift : ∀ (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ),
      ψ (fun h => (u h : ℤ) + ∑ i ∈ C', if s.band i = h then D i (t i) (t' i) else 0) =
        Φψ u t t' := by
    intro u t t'
    simp only [hΦψ]
    congr 1
    funext h
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ C')]
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : s.band i = h <;> by_cases h2 : s.corner i0 i = true <;> simp [hD, h1, h2]
    · intro i _ hi
      have : s.corner i0 i = false := by
        by_contra hc
        exact hi (hsub i (by simpa using hc))
      simp [this]
  have hundo : ∑ u ∈ ct.ubox, w * ∑ t ∈ claim_eq9_box Gs C', ∑ t' ∈ claim_eq9_box Gs C',
      (∏ j ∈ C', F j u t t') * Φψ u t t' ≤
      ∑ u ∈ ct.ubox, w * ψ (fun h => (u h : ℤ)) + ∑ i ∈ C', (Gs i : ℝ) / ct.R (s.band i) := by
    have habs := claim_eq9_undo_abs s.band (fun h => ct.R h) Gs F
      (fun i u t t' => hF0 i u t t') (fun j u h a t t' hjh => hFU j u h a t t' hjh)
      (fun i u t t' t2 t2' h => hFT i u t t' t2 t2' h) (fun i u t t' => (hnorm1 i u t t').le) D
      (by
        intro i a b ha hb
        simp only [hD]
        split_ifs
        · push_cast
          rw [abs_le]
          have : (a : ℝ) < Gs i := by exact_mod_cast ha
          have : (b : ℝ) < Gs i := by exact_mod_cast hb
          constructor <;> nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a),
            (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
        · simp)
      ψ hψ0 hψ1 C'
    simp only [hshift] at habs
    exact habs
  have hregroup : ∑ u' ∈ U', ∑ t ∈ claim_eq9_box Gs C', ∑ t' ∈ claim_eq9_box Gs C',
      w * Q u' t t' * L u' t t' =
      ∑ u ∈ ct.ubox, w * ∑ t ∈ claim_eq9_box Gs C', ∑ t' ∈ claim_eq9_box Gs C',
        (∏ j ∈ C', F j u t t') * Φψ u t t' := by
    rw [hub, claim_eq9_decomp Su hh]
    refine Finset.sum_congr rfl fun u' _ => ?_
    have hQc : ∀ (c : ℕ) t t', ∏ j ∈ C', F j (Function.update u' hh c) t t' = Q u' t t' := by
      intro c t t'
      exact Finset.prod_congr rfl fun j hj => hFU j u' hh c t t' (hC'J j hj)
    have hSuh : Su hh = Finset.range (ct.R hh) := rfl
    simp only [hQc, hL, Finset.mul_sum, hSuh]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun c _ => by ring
  have hGsub : ∑ i ∈ C', (Gs i : ℝ) / ct.R (s.band i) ≤
      ∑ i : Fin N, (ct.G (s.band i) : ℝ) / ct.R (s.band i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => by positivity
  calc _ ≤ ∑ u' ∈ U', ∑ t ∈ claim_eq9_box Gs C', ∑ t' ∈ claim_eq9_box Gs C',
        ∑ b ∈ Finset.range (Gs i0), (w * dl i0 u' t t' b * Q u' t t') *
          (L u' t t' + 2 * (Gs i0 : ℝ)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u' _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (mul_nonneg hw0 (hdl0 _ _ _ _ _)) (hQ0 _ _ _))]
        exact mul_le_mul_of_nonneg_left (hcore u' t t' b)
          (mul_nonneg (mul_nonneg hw0 (hdl0 _ _ _ _ _)) (hQ0 _ _ _))
    _ = ∑ u' ∈ U', ∑ t ∈ claim_eq9_box Gs C', ∑ t' ∈ claim_eq9_box Gs C',
          ∑ b ∈ Finset.range (Gs i0), ((w * Q u' t t' * L u' t t') * dl i0 u' t t' b +
            2 * (Gs i0 : ℝ) * (w * (Q u' t t' * dl i0 u' t t' b))) := by
        refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun b _ => by ring
    _ = (∑ u' ∈ U', ∑ t ∈ claim_eq9_box Gs C', ∑ t' ∈ claim_eq9_box Gs C',
          (w * Q u' t t' * L u' t t') * ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b) +
        2 * (Gs i0 : ℝ) * ∑ u' ∈ U', w * ∑ t ∈ claim_eq9_box Gs C',
          ∑ t' ∈ claim_eq9_box Gs C', Q u' t t' * ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (∑ u ∈ ct.ubox, w * ψ (fun h => (u h : ℤ)) + ∑ i ∈ C', (Gs i : ℝ) / ct.R (s.band i)) +
        2 * (Gs i0 : ℝ) * ∑ u' ∈ U', w * 1 := by
        refine add_le_add ?_ ?_
        · simp only [hone, mul_one]
          rw [hregroup]
          exact hundo
        · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u' _ =>
            mul_le_mul_of_nonneg_left (hdraw u') hw0) (by positivity)
    _ ≤ _ := by
        simp only [mul_one]
        have h2 : 2 * (Gs i0 : ℝ) * ∑ u' ∈ U', w ≤ 2 * ((ct.G hh : ℝ) / ct.R hh) := by
          have : (Gs i0 : ℝ) = ct.G hh := rfl
          rw [this, div_eq_mul_inv]
          have := mul_le_mul_of_nonneg_left hU'w (by positivity : (0 : ℝ) ≤ 2 * (ct.G hh : ℝ))
          linarith
        linarith

end

end H4L.PQMH
