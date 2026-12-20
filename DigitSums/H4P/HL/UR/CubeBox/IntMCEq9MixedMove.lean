import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9Final

/-!
# f4p: the draw move for the mixed test on the paths `ω ≠ 0` (family form of `claim_eq9_move`)

The mixed phase of the family at the corner `(ω, ι)` is `l g_{lab0}(z_0)/U + n g_ι(z_ω)/V`
(`g_ι = (P(m · + ρ_ι))'`). The draw move of INT §7 ¶4 reads verbatim with each step's label
draw law: take the step `i0` of `ω` with the largest band `h`; later steps integrate out; the
draws of band `h` do not depend on `u_h`, so the selected draw moves from the path factor
(polynomial `g_ι`) to the distinguished factor (polynomial `g_{lab0}`) at cost `2G_h/R_h`.
What remains is the conditional mean `MC.tsumP` of `e(κ g_{lab0}(z_0 - q_h t))` under the draw
law (8) of the **label of step `i0`** (`labCtx (ms.lab i0)`), at that step's corner.

PROVED (standard axioms): `MC.phase_splitP`, `MC.tsum_eqP`, `MC.move_fixedP`, `MC.moveP`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

namespace MC

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

/-- the mixed phase of the family test (T3): `l a_{0,lab0}/U + n a_{ω,ι}/V`. -/
noncomputable def mphaseP {N : ℕ} (ms : MSched ct.H N q) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool) (ι : Fin q → Bool) : ℝ :=
  l * aP ct m ρ ms x M u t t' (fun _ => false) (lab0 q) / (ct.b : ℝ) ^ ct.B +
    n * aP ct m ρ ms x M u t t' ω ι / (ct.b : ℝ) ^ v

/-- the `k`-th harmonic of the mixed phase in the family law. -/
noncomputable def hsumP {N : ℕ} (ms : MSched ct.H N q) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool)
    (ι : Fin q → Bool) (k : ℤ) : ℝ :=
  ‖∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s,
    ∑ t' ∈ ct.tbox ms.s, ((lawWP ct m ρ ms x M u t t' : ℝ) : ℂ) *
      H4.Spec.e (k * mphaseP ct m ρ ms x M u t t' l n v ω ι)‖

/-- the conditional mean, under the draw law (8) of the label `ιL`, of the moved distinguished
phase `κ g_{lab0}(z - q_h t)`. -/
noncomputable def tsumP (ιL : Fin q → Bool) (hh : Fin ct.H) (M p : ℕ) (c z : ℤ) (κ : ℝ) : ℝ :=
  ‖∑ t ∈ Finset.range (ct.G hh), (((labCtx ct m ρ ιL).dlaw hh M p c t : ℝ) : ℂ) *
    H4.Spec.e (κ * (((derivative (labCtx ct m ρ (lab0 q)).P).eval (z - ct.q hh M * t) : ℤ) : ℝ))‖

theorem labDlaw_nonneg (ι : Fin q → Bool) (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ) :
    0 ≤ (labCtx ct m ρ ι).dlaw hb M p c t := Ctx.dlaw_nonneg (labCtx ct m ρ ι) hb M p c t

theorem labDlaw_sum (ι : Fin q → Bool) (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (hG : 1 ≤ ct.G hb) :
    ∑ t ∈ Finset.range (ct.G hb), (labCtx ct m ρ ι).dlaw hb M p c t = 1 :=
  claim_eq9_dlaw_sum (labCtx ct m ρ ι) hb M p c hG

theorem tsumP_le_one (ιL : Fin q → Bool) (hh : Fin ct.H) (M p : ℕ) (c z : ℤ) (κ : ℝ) :
    tsumP ct m ρ ιL hh M p c z κ ≤ 1 := by
  unfold tsumP
  refine (norm_sum_le _ _).trans ?_
  have hdw0 : ∀ (t : ℕ), 0 ≤ (labCtx ct m ρ ιL).dwt hh M p c t :=
    fun t => Finset.prod_nonneg fun _ _ => le_max_left _ _
  calc ∑ t ∈ Finset.range (ct.G hh), ‖(((labCtx ct m ρ ιL).dlaw hh M p c t : ℝ) : ℂ) *
        H4.Spec.e (κ * (((derivative (labCtx ct m ρ (lab0 q)).P).eval (z - ct.q hh M * t) : ℤ) : ℝ))‖
      = ∑ t ∈ Finset.range (ct.G hh), (labCtx ct m ρ ιL).dlaw hh M p c t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [norm_mul, H4.norm_e, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (labDlaw_nonneg ct m ρ ιL hh M p c t)]
    _ ≤ 1 := by
        unfold Ctx.dlaw
        rw [← Finset.sum_div]
        exact div_le_one_of_le₀ le_rfl (Finset.sum_nonneg fun _ _ => hdw0 _)

theorem phase_splitP {N : ℕ} (ms : MSched ct.H N q) (l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) (ι : Fin q → Bool) (k : ℤ) (i0 : Fin N) (hi0 : ω i0 = true) (x M : ℕ)
    (u' : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (a b c : ℕ) :
    H4.Spec.e (k * mphaseP ct m ρ ms x M (Function.update u' (ms.s.band i0) c)
      (Function.update t i0 a) (Function.update t' i0 b) l n v ω ι) =
    H4.Spec.e ((((k * l : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B) *
      (((derivative (labCtx ct m ρ (lab0 q)).P).eval
        (claim_eq9_z0' ct x M u' (ms.s.band i0) + ct.q (ms.s.band i0) M * (c : ℤ)) : ℤ) : ℝ)) *
    H4.Spec.e ((((k * n : ℤ) : ℝ) / (ct.b : ℝ) ^ v) * (((derivative (labCtx ct m ρ ι).P).eval
      (claim_eq9_z0' ct x M u' (ms.s.band i0) + ct.q (ms.s.band i0) M * (((c : ℤ) + a) - b) +
        claim_eq9_ssh ct ms.s ω i0 M t t') : ℤ) : ℝ)) := by
  rw [← H4.wi_e_add]
  unfold mphaseP aP Ctx.zc
  rw [claim_eq9_qsum_update ct M u' (ms.s.band i0) c,
    claim_eq9_shsum_update ct ms.s M ω i0 hi0 t t' a b]
  have e0 : (∑ i, if (fun _ => false : Fin N → Bool) i = true then ct.q (ms.s.band i) M *
      (((Function.update t i0 a i : ℕ) : ℤ) - (Function.update t' i0 b i : ℕ)) else 0) = 0 := by
    simp
  rw [e0]
  have e1 : (x : ℤ) + (∑ h : Fin ct.H, ct.q h M * ((Function.update u' (ms.s.band i0) 0 h : ℕ) : ℤ) +
      ct.q (ms.s.band i0) M * c) + 0 =
      claim_eq9_z0' ct x M u' (ms.s.band i0) + ct.q (ms.s.band i0) M * c := by
    unfold claim_eq9_z0'; ring
  have e2 : (x : ℤ) + (∑ h : Fin ct.H, ct.q h M * ((Function.update u' (ms.s.band i0) 0 h : ℕ) : ℤ) +
      ct.q (ms.s.band i0) M * c) + (ct.q (ms.s.band i0) M * ((a : ℤ) - b) +
        ∑ i, if ω i ∧ i ≠ i0 then ct.q (ms.s.band i) M * ((t i : ℤ) - t' i) else 0) =
      claim_eq9_z0' ct x M u' (ms.s.band i0) + ct.q (ms.s.band i0) M * (((c : ℤ) + a) - b) +
        claim_eq9_ssh ct ms.s ω i0 M t t' := by
    unfold claim_eq9_z0' claim_eq9_ssh; ring
  rw [e1, e2]
  congr 1
  push_cast
  ring

theorem tsum_eqP {N : ℕ} (s : Sched ct.H N) (i0 : Fin N) (ιL : Fin q → Bool) (x M : ℕ)
    (u' : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (c : ℕ) (κ : ℝ) :
    ‖∑ a ∈ Finset.range (ct.G (s.band i0)), (((labCtx ct m ρ ιL).dlaw (s.band i0) M (s.hi i0)
        (ct.cornerPos s x M u' t t' i0) a : ℝ) : ℂ) *
        H4.Spec.e (κ * (((derivative (labCtx ct m ρ (lab0 q)).P).eval
        (claim_eq9_z0' ct x M u' (s.band i0) + ct.q (s.band i0) M * ((c : ℤ) - a)) : ℤ) : ℝ))‖ =
      tsumP ct m ρ ιL (s.band i0) M (s.hi i0) (ct.cornerPos s x M u' t t' i0)
        ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * ((Function.update u' (s.band i0) c h : ℕ) : ℤ)) κ := by
  unfold tsumP
  refine congrArg norm (Finset.sum_congr rfl fun a _ => ?_)
  rw [claim_eq9_qsum_update ct M u' (s.band i0) c]
  unfold claim_eq9_z0'
  congr 4
  ring

set_option maxHeartbeats 1000000 in
/-- the move at fixed `(x, M)` (port of `claim_eq9_move_fixed` with each step's label law). -/
theorem move_fixedP (hG : ∀ hh : Fin ct.H, 1 ≤ ct.G hh)
    (hR : ∀ hh : Fin ct.H, 1 ≤ ct.R hh) {N : ℕ}
    (ms : MSched ct.H N q) (hs : ct.SchedOK ms.s) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool)
    (ι : Fin q → Bool) (k : ℤ)
    (i0 : Fin N) (hi0 : ω i0 = true) (hmax0 : ∀ i, ω i = true → ms.s.band i ≤ ms.s.band i0)
    (x M : ℕ) (Λ' : (Fin ct.H → ℕ) → ℝ)
    (hΛ' : ∀ (u : Fin ct.H → ℕ) (p : ℕ) (c : ℤ),
      tsumP ct m ρ (ms.lab i0) (ms.s.band i0) M p c ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ))
        (((k * l : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B) ≤ Λ' u) :
    ‖∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
      (((∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ∏ i, ((labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
        (ct.cornerPos ms.s x M u t t' i) (t i) * (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
        (ct.cornerPos ms.s x M u t t' i) (t' i)) : ℝ) : ℂ) *
        H4.Spec.e (k * mphaseP ct m ρ ms x M u t t' l n v ω ι)‖ ≤
      ∑ u ∈ ct.ubox, (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * Λ' u +
        2 * ((ct.G (ms.s.band i0) : ℝ) / ct.R (ms.s.band i0)) := by
  classical
  set hh := ms.s.band i0 with hhh
  set w : ℝ := ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ with hw
  have hw0 : 0 ≤ w := Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  set Gs : Fin N → ℕ := fun i => ct.G (ms.s.band i) with hGs
  set dl : Fin N → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℕ → ℝ := fun i u t t' a =>
    (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i) (ct.cornerPos ms.s x M u t t' i) a with hdl
  set F : Fin N → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ := fun i u t t' =>
    dl i u t t' (t i) * dl i u t t' (t' i) with hF
  set Φ : (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℂ := fun u t t' =>
    H4.Spec.e (k * mphaseP ct m ρ ms x M u t t' l n v ω ι) with hΦ
  have hdl0 : ∀ i u t t' a, 0 ≤ dl i u t t' a := fun i u t t' a => labDlaw_nonneg ct m ρ _ _ _ _ _ _
  have hF0 : ∀ i u t t', 0 ≤ F i u t t' := fun i u t t' => mul_nonneg (hdl0 _ _ _ _ _) (hdl0 _ _ _ _ _)
  -- corner invariances
  have hcU : ∀ j u (h : Fin ct.H) a t t', ms.s.band j ≤ h →
      ct.cornerPos ms.s x M (Function.update u h a) t t' j = ct.cornerPos ms.s x M u t t' j := by
    intro j u h a t t' hjh
    unfold Ctx.cornerPos
    congr 2
    refine Finset.sum_congr rfl fun h' _ => ?_
    by_cases hlt : h' < ms.s.band j
    · have : h' ≠ h := fun e => by subst e; exact absurd hjh (not_le.2 hlt)
      simp [hlt, Function.update_of_ne this]
    · simp [hlt]
  have hcT : ∀ i u t t' t2 t2', (∀ j, ((ms.s.band j : ℕ) < ms.s.band i ∨ j = i) →
      t j = t2 j ∧ t' j = t2' j) → ct.cornerPos ms.s x M u t t' i = ct.cornerPos ms.s x M u t2 t2' i := by
    intro i u t t' t2 t2' h
    unfold Ctx.cornerPos
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : ms.s.corner i j = true
    · have hlt := (hs i).2.2.2.2 j hj
      have := h j (Or.inl (by exact_mod_cast hlt))
      simp [hj, this.1, this.2]
    · simp [hj]
  have hcS : ∀ i u t t' a b, ct.cornerPos ms.s x M u (Function.update t i a)
      (Function.update t' i b) i = ct.cornerPos ms.s x M u t t' i := by
    intro i u t t' a b
    unfold Ctx.cornerPos
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      have : ms.s.corner j j = false := by
        by_contra hh'
        have := (hs j).2.2.2.2 j (by simpa using hh')
        exact lt_irrefl _ this
      simp [this]
    · simp [Function.update_of_ne hji]
  have hFU : ∀ j u (h : Fin ct.H) a t t', ms.s.band j ≤ h →
      F j (Function.update u h a) t t' = F j u t t' := by
    intro j u h a t t' hjh; simp only [hF, hdl, hcU j u h a t t' hjh]
  have hFT : ∀ i u t t' t2 t2', (∀ j, ((ms.s.band j : ℕ) < ms.s.band i ∨ j = i) →
      t j = t2 j ∧ t' j = t2' j) → F i u t t' = F i u t2 t2' := by
    intro i u t t' t2 t2' h
    simp only [hF, hdl]
    rw [hcT i u t t' t2 t2' h, (h i (Or.inr rfl)).1, (h i (Or.inr rfl)).2]
  have hnorm1 : ∀ i u t t', ∑ a ∈ Finset.range (Gs i), ∑ b ∈ Finset.range (Gs i),
      F i u (Function.update t i a) (Function.update t' i b) = 1 := by
    intro i u t t'
    simp only [hF, hdl, hcS, Function.update_self, hGs]
    rw [← Finset.sum_mul_sum, labDlaw_sum ct m ρ _ _ _ _ _ (hG _), one_mul]
  -- zc invariance
  have hzc : ∀ j u t t' a b (ω' : Fin N → Bool), ω' j = false →
      ct.zc ms.s x M u (Function.update t j a) (Function.update t' j b) ω' = ct.zc ms.s x M u t t' ω' := by
    intro j u t t' a b ω' hj
    unfold Ctx.zc
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [Function.update_of_ne hij]
  set J : Finset (Fin N) := Finset.univ.filter (fun j => (ms.s.band i0 : ℕ) < ms.s.band j) with hJ
  have hωJ : ∀ j ∈ J, ω j = false := by
    intro j hj
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra h
    have := hmax0 j (by simpa using h)
    have : (ms.s.band j : ℕ) ≤ ms.s.band i0 := this
    omega
  have hΦJ : ∀ j ∈ J, ∀ u t t' a b, Φ u (Function.update t j a) (Function.update t' j b) = Φ u t t' := by
    intro j hj u t t' a b
    simp only [hΦ, mphaseP, aP]
    rw [hzc j u t t' a b ω (hωJ j hj), hzc j u t t' a b (fun _ => false) rfl]
  have hJr : ∀ j ∈ J, ∀ i ∉ J, (ms.s.band i : ℕ) < ms.s.band j := by
    intro j hj i hi
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj hi
    omega
  have hbox : ct.tbox ms.s = claim_eq9_box Gs Finset.univ := by
    unfold claim_eq9_box Ctx.tbox; simp [hGs]
  -- step A/B: integrate out the later steps
  have hAB : ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
      (((∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ∏ i, ((labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
        (ct.cornerPos ms.s x M u t t' i) (t i) * (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
        (ct.cornerPos ms.s x M u t t' i) (t' i)) : ℝ) : ℂ) *
        H4.Spec.e (k * mphaseP ct m ρ ms x M u t t' l n v ω ι) =
      ∑ u ∈ ct.ubox, (w : ℂ) * ∑ t ∈ claim_eq9_box Gs Jᶜ, ∑ t' ∈ claim_eq9_box Gs Jᶜ,
        ((∏ i ∈ Jᶜ, F i u t t' : ℝ) : ℂ) * Φ u t t' := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← claim_eq9_intout (fun i => (ms.s.band i : ℕ)) Gs (fun i t t' => F i u t t')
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
  set κ : ℝ := ((k * l : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B with hκ
  set κ2 : ℝ := ((k * n : ℤ) : ℝ) / (ct.b : ℝ) ^ v with hκ2
  set A1 : (Fin ct.H → ℕ) → ℤ → ℂ := fun u' w' => H4.Spec.e (κ * (((derivative (labCtx ct m ρ (lab0 q)).P).eval
    (claim_eq9_z0' ct x M u' hh + ct.q hh M * w') : ℤ) : ℝ)) with hA1
  set B1 : (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℕ → ℤ → ℂ := fun u' t t' b w' =>
    H4.Spec.e (κ2 * (((derivative (labCtx ct m ρ ι).P).eval (claim_eq9_z0' ct x M u' hh + ct.q hh M * (w' - b) +
      claim_eq9_ssh ct ms.s ω i0 M t t') : ℤ) : ℝ)) with hB1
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
      have hjh : ms.s.band j ≤ hh := by
        simp only [hJ, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_lt] at hjC
        exact_mod_cast hjC
      rw [hFU j u' hh c _ _ hjh]
      refine hFT j u' _ _ _ _ fun k hk => ?_
      have hk0 : k ≠ i0 := by
        rcases hk with hk | hk
        · intro e; subst e
          have : (ms.s.band j : ℕ) ≤ ms.s.band k := by exact_mod_cast hjh
          omega
        · exact hk ▸ hj0
      simp [Function.update_of_ne hk0]
    rw [h1, h2]
    have h3 := phase_splitP ct m ρ ms l n v ω ι k i0 hi0 x M u' t t' a b c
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
  have hΛ0 : ∀ u, 0 ≤ Λ' u := fun u => (norm_nonneg _).trans (hΛ' u 0 0)
  set L : (Fin ct.H → ℕ) → ℝ := fun u' => ∑ c ∈ Finset.range (ct.R hh),
    Λ' (Function.update u' hh c) with hL
  have hL0 : ∀ u', 0 ≤ L u' := fun u' => Finset.sum_nonneg fun c _ => hΛ0 _
  have hcore : ∀ u' t t' b, ‖∑ a ∈ Finset.range (Gs i0), ((dl i0 u' t t' a : ℝ) : ℂ) *
      ∑ c ∈ Finset.range (ct.R hh), A1 u' c * B1 u' t t' b ((c : ℤ) + a)‖ ≤
      L u' + 2 * (Gs i0 : ℝ) := by
    intro u' t t' b
    have e1 : ∀ a : ℕ, ∑ c ∈ Finset.range (ct.R hh), A1 u' c * B1 u' t t' b ((c : ℤ) + a) =
        ∑ c ∈ Finset.Ico (0 : ℤ) (ct.R hh), A1 u' c * B1 u' t t' b (c + a) :=
      fun a => hrange _ (fun c => A1 u' c * B1 u' t t' b (c + a))
    simp only [e1]
    have hc := claim_eq9_core1D (ct.R hh) (Gs i0) (hR hh) (dl i0 u' t t') (hdl0 i0 u' t t')
      (labDlaw_sum ct m ρ (ms.lab i0) _ _ _ _ (hG _)) (A1 u') (B1 u' t t' b)
      (fun w' => by simp only [hA1]; rw [H4.norm_e]) (fun w' => by simp only [hB1]; rw [H4.norm_e])
    refine hc.trans (add_le_add ?_ le_rfl)
    rw [← hrangeR (ct.R hh) (fun c => ‖∑ a ∈ Finset.range (Gs i0), ((dl i0 u' t t' a : ℝ) : ℂ) *
      A1 u' (c - a)‖)]
    refine Finset.sum_le_sum fun c _ => ?_
    refine le_trans (le_of_eq ?_) (hΛ' (Function.update u' hh c) (ms.s.hi i0)
      (ct.cornerPos ms.s x M u' t t' i0))
    rw [← tsum_eqP ct m ρ ms.s i0 (ms.lab i0) x M u' t t' c]
  -- the final bound
  have hdraw : ∀ u', ∑ t ∈ claim_eq9_box Gs C', ∑ t' ∈ claim_eq9_box Gs C',
      Q u' t t' * ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b ≤ 1 := by
    intro u'
    have hk := claim_eq9_key Gs (fun i => (ms.s.band i : ℕ)) (fun j t t' => F j u' t t')
      (fun j t t' => hF0 _ _ _ _) (fun j t t' t2 t2' h => hFT j u' t t' t2 t2' h)
      (fun j t t' => (hnorm1 j u' t t').le) C'
    refine le_trans (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_) hk
    have h1 : ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b ≤ 1 := by
      rw [labDlaw_sum ct m ρ (ms.lab i0) _ _ _ _ (hG _)]
    calc Q u' t t' * ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b ≤ Q u' t t' * 1 :=
          mul_le_mul_of_nonneg_left h1 (hQ0 _ _ _)
      _ = _ := mul_one _
  have hU'w : ∑ u' ∈ U', w ≤ ((ct.R hh : ℝ))⁻¹ := claim_eq9_Uw ct hh
  have hback : ∑ u' ∈ U', w * L u' = ∑ u ∈ ct.ubox, w * Λ' u := by
    rw [hub, claim_eq9_decomp Su hh (fun u => w * Λ' u)]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [hL, Finset.mul_sum]
  calc _ ≤ ∑ u' ∈ U', ∑ t ∈ claim_eq9_box Gs C', ∑ t' ∈ claim_eq9_box Gs C',
        ∑ b ∈ Finset.range (Gs i0), (w * dl i0 u' t t' b * Q u' t t') *
          (L u' + 2 * (Gs i0 : ℝ)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u' _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (mul_nonneg hw0 (hdl0 _ _ _ _ _)) (hQ0 _ _ _))]
        exact mul_le_mul_of_nonneg_left (hcore u' t t' b)
          (mul_nonneg (mul_nonneg hw0 (hdl0 _ _ _ _ _)) (hQ0 _ _ _))
    _ = ∑ u' ∈ U', (w * (L u' + 2 * (Gs i0 : ℝ))) * ∑ t ∈ claim_eq9_box Gs C',
          ∑ t' ∈ claim_eq9_box Gs C', Q u' t t' * ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b := by
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t' _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ ≤ ∑ u' ∈ U', (w * (L u' + 2 * (Gs i0 : ℝ))) * 1 := by
        refine Finset.sum_le_sum fun u' _ => mul_le_mul_of_nonneg_left (hdraw u') ?_
        have := hL0 u'
        positivity
    _ = ∑ u' ∈ U', w * L u' + 2 * (Gs i0 : ℝ) * ∑ u' ∈ U', w := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u' _ => ?_
        ring
    _ ≤ ∑ u ∈ ct.ubox, w * Λ' u + 2 * ((ct.G hh : ℝ) / ct.R hh) := by
        rw [hback]
        have h2 : 2 * (Gs i0 : ℝ) * ∑ u' ∈ U', w ≤ 2 * ((ct.G hh : ℝ) / ct.R hh) := by
          have : (Gs i0 : ℝ) = ct.G hh := rfl
          rw [this, div_eq_mul_inv]
          have := mul_le_mul_of_nonneg_left hU'w (by positivity : (0 : ℝ) ≤ 2 * (ct.G hh : ℝ))
          linarith
        linarith

set_option maxHeartbeats 1000000 in
/-- **PROVED**: the draw move for the family (port of `claim_eq9_move`): the harmonic of the
mixed phase at `(ω ≠ 0, ι)` is bounded by the `(x, M, u)`-average of a bound `Λ` for the
conditional means `tsumP` (any step label) plus `2G_h/R_h` times the `(x, M)`-mass. -/
theorem moveP (hG : ∀ hh : Fin ct.H, 1 ≤ ct.G hh)
    (hR : ∀ hh : Fin ct.H, 1 ≤ ct.R hh) {N : ℕ}
    (ms : MSched ct.H N q) (hs : ct.SchedOK ms.s) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool)
    (hω : ω ≠ fun _ => false) (ι : Fin q → Bool) (k : ℤ)
    (Λ : Fin ct.H → ℕ → ℕ → (Fin ct.H → ℕ) → ℝ)
    (hΛ : ∀ (ιL : Fin q → Bool) (hh : Fin ct.H) (x M : ℕ) (u : Fin ct.H → ℕ) (p : ℕ) (c : ℤ),
      tsumP ct m ρ ιL hh M p c ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ))
        (((k * l : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B) ≤ Λ hh x M u) :
    ∃ hh : Fin ct.H, hsumP ct m ρ ms l n v ω ι k ≤
      (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
        jwP ct m ρ x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * Λ hh x M u) +
      2 * ((ct.G hh : ℝ) / ct.R hh) * ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
        jwP ct m ρ x M := by
  classical
  have hne : (Finset.univ.filter (fun i => ω i = true)).Nonempty := by
    by_contra h
    apply hω
    funext i
    by_contra hi
    exact h ⟨i, by simpa using hi⟩
  obtain ⟨i0, hi0S, hmax⟩ := Finset.exists_max_image _ (fun i => ms.s.band i) hne
  have hi0 : ω i0 = true := by simpa using hi0S
  have hmax0 : ∀ i, ω i = true → ms.s.band i ≤ ms.s.band i0 := fun i hi =>
    hmax i (by simpa using hi)
  refine ⟨ms.s.band i0, ?_⟩
  set w : ℝ := ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ with hw
  have hjw0 : ∀ (x : ℤ) M, 0 ≤ jwP ct m ρ x M := fun x M => jwP_nonneg ct m ρ x M
  have hfix := fun (x M : ℕ) => move_fixedP ct m ρ hG hR ms hs l n v ω ι k i0 hi0 hmax0 x M
    (Λ (ms.s.band i0) x M) (fun u p c => hΛ (ms.lab i0) (ms.s.band i0) x M u p c)
  unfold hsumP
  have e : ∀ (x M : ℕ), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
      ((lawWP ct m ρ ms x M u t t' : ℝ) : ℂ) * H4.Spec.e (k * mphaseP ct m ρ ms x M u t t' l n v ω ι) =
      ((jwP ct m ρ x M : ℝ) : ℂ) * ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
        (((∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ∏ i, ((labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u t t' i) (t i) * (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u t t' i) (t' i)) : ℝ) : ℂ) *
          H4.Spec.e (k * mphaseP ct m ρ ms x M u t t' l n v ω ι) := by
    intro x M
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    simp only [lawWP]
    push_cast
    ring
  simp only [e]
  calc _ ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, jwP ct m ρ x M *
        (∑ u ∈ ct.ubox, w * Λ (ms.s.band i0) x M u + 2 * ((ct.G (ms.s.band i0) : ℝ) / ct.R (ms.s.band i0))) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun M _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hjw0 _ _)]
        exact mul_le_mul_of_nonneg_left (hfix x M) (hjw0 _ _)
    _ = _ := by
        rw [Finset.mul_sum]
        simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ =>
            Finset.sum_congr rfl fun u _ => ?_
          ring
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
          ring


end MC

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MC.phase_splitP
#print axioms H4P.HL.UR.DC.IntMC.MC.move_fixedP
#print axioms H4P.HL.UR.DC.IntMC.MC.moveP
