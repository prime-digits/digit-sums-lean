import DigitSums.H4P.HL.E.T1PETBox

/-!
# T1PET (linear phase, padding, terminal box shape)

`LinSt d k j s₁ D S β P`: `S` has `s₁` direction variables (kind `false`) followed by `D` pairs of
box variables (kind `true`); the class of `β` is exactly the list of `2^D` vertices
`β + ∑_i P_i X_{ω_i ? v_i : u_i}` at slot `j`; `P_i ≠ 0` with `k - 1 ≤ deg P_i ≤ d - 1`.
* `lin_step` / `lin_loop`: while some active node lies outside the class of `β`, a linear step
  removes its class (`LinRel`: every active node is `z`-linear relative to `β` with a
  `z`-coefficient in the direction variables; `cset` = the set of these coefficients).
* `pad_step` / `pad_loop`: steps with reference `β + z · X_0^{k-1}` add directions `-X_0^{k-1}`.
* `boxShape_of_linSt`: the terminal system is box-shaped (`BoxShape`), with
  `act ↔ ZFree (pos - β)`.
-/

open Finset MvPolynomial
open scoped Classical

namespace H4P.HL.E.T1GVN

/-- The state of the box stage. -/
structure LinSt (d k j s1 D : ℕ) (S : Sys) (β : Pol S.s) (P : Fin D → MvPolynomial (Fin s1) ℤ) :
    Prop where
  hs : S.s = s1 + 2 * D
  inv : Inv d S
  gks : GKS k S
  kind : ∀ x : Fin S.s, S.kind x = decide (s1 ≤ (x : ℕ))
  tgt : (S.nodes.filter fun n => decide (ZFree (n.pos - β))).Perm (vlist hs β P j)
  βdeg : β.totalDegree ≤ d
  Pb : ∀ i, P i ≠ 0 ∧ k - 1 ≤ (P i).totalDegree ∧ (P i).totalDegree ≤ d - 1

/-- Only the class of `β` is active. -/
def AllOne (S : Sys) (β : Pol S.s) : Prop := ∀ A ∈ S.nodes, A.act = true → ZFree (A.pos - β)

/-- Every active node is `z`-linear relative to `β`, with direction-variable `z`-coefficient. -/
def LinRel (S : Sys) (β : Pol S.s) {s1 : ℕ} (h : s1 ≤ S.s) : Prop :=
  ∀ A ∈ S.nodes, A.act = true → ∃ c, ZFree (A.pos - β - X none * rename (eF h) c)

/-- The `z`-coefficients of the active classes. -/
def cset (S : Sys) (β : Pol S.s) {s1 : ℕ} (h : s1 ≤ S.s) : Set (MvPolynomial (Fin s1) ℤ) :=
  {c | ∃ A ∈ S.nodes, A.act = true ∧ ZFree (A.pos - β - X none * rename (eF h) c)}

theorem cset_finite (S : Sys) (β : Pol S.s) {s1 : ℕ} (h : s1 ≤ S.s) : (cset S β h).Finite := by
  have hsub : cset S β h ⊆ ⋃ A ∈ {A | A ∈ S.nodes},
      {c | ZFree (A.pos - β - X none * rename (eF h) c)} := by
    rintro c ⟨A, hA, -, hc⟩
    exact Set.mem_biUnion hA hc
  refine Set.Finite.subset ((List.finite_toSet S.nodes).biUnion fun A _ => ?_) hsub
  refine Set.Subsingleton.finite fun c hc c' hc' => ?_
  exact lin_unique _ (eF_injective h) (eF_ne_none h) hc hc'

theorem LinSt.vertex {d k j s1 D : ℕ} {S : Sys} {β : Pol S.s} {P : Fin D → MvPolynomial (Fin s1) ℤ}
    (hL : LinSt d k j s1 D S β P) : ∃ V ∈ S.nodes, ZFree (V.pos - β) ∧ V.act = true := by
  set V := vtx (embF (le_of_hs hL.hs)) (uF hL.hs) (vF hL.hs) β P j (fun _ => false)
  have hV : V ∈ vlist hL.hs β P j :=
    List.mem_map.mpr ⟨fun _ => false, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  have := List.mem_filter.mp (hL.tgt.symm.subset hV)
  exact ⟨V, this.1, by simpa using this.2, rfl⟩

theorem LinSt.act_of_cls {d k j s1 D : ℕ} {S : Sys} {β : Pol S.s}
    {P : Fin D → MvPolynomial (Fin s1) ℤ} (hL : LinSt d k j s1 D S β P) {n : Node S.s}
    (hn : n ∈ S.nodes) (hz : ZFree (n.pos - β)) : n.act = true := by
  have : n ∈ S.nodes.filter fun n => decide (ZFree (n.pos - β)) :=
    List.mem_filter.mpr ⟨hn, by simpa using hz⟩
  obtain ⟨ω, -, rfl⟩ := List.mem_map.mp (hL.tgt.subset this)
  rfl

theorem kind_stepS_true {S : Sys} {s1 : ℕ} (ρ : Pol S.s) (h : s1 ≤ S.s)
    (hk : ∀ x : Fin S.s, S.kind x = decide (s1 ≤ (x : ℕ))) :
    ∀ x : Fin (S.s + 2), (stepS S ρ true).kind x = decide (s1 ≤ (x : ℕ)) := by
  intro x
  refine Fin.addCases (fun i => ?_) (fun i => ?_) x
  · show Fin.append S.kind (fun _ => true) (Fin.castAdd 2 i) = _
    rw [Fin.append_left, hk i, Fin.coe_castAdd]
  · show Fin.append S.kind (fun _ => true) (Fin.natAdd S.s i) = _
    rw [Fin.append_right, Fin.coe_natAdd]
    exact (decide_eq_true (by omega)).symm

/-- **A box step preserves the state.** -/
theorem linSt_step {d k j s1 D : ℕ} {S : Sys} {β : Pol S.s} {P : Fin D → MvPolynomial (Fin s1) ℤ}
    (hL : LinSt d k j s1 D S β P) {ρ Zb : Pol S.s} {b : MvPolynomial (Fin s1) ℤ}
    (hZb : ZFree Zb) (hb : b ≠ 0) (hβρ : β - ρ = Zb + X none * rename (eF (le_of_hs hL.hs)) b)
    (hρd : ρ.totalDegree ≤ d) (hρG : ∀ m ∈ S.nodes, GK k (m.pos - ρ))
    (hbk : k - 1 ≤ b.totalDegree) (hbd : b.totalDegree ≤ d - 1) :
    LinSt d k j s1 (D + 1) (stepS S ρ true) (liftP (β - ρ)) (Fin.snoc P b) where
  hs := by show S.s + 2 = _; have := hL.hs; omega
  inv := inv_step S ρ true hρd hL.inv
  gks := gks_step true hρG
  kind := kind_stepS_true ρ (le_of_hs hL.hs) hL.kind
  tgt := box_tgt hL.hs hL.tgt hZb hb hβρ
  βdeg := (totalDegree_liftP_le _).trans (totalDegree_sub_le' _ _ hL.βdeg hρd)
  Pb := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]; exact ⟨hb, hbk, hbd⟩
    · rw [Fin.snoc_castSucc]; exact hL.Pb i

/-- The class of a copy after a box step. -/
theorem cls_step {S : Sys} {s1 : ℕ} (h : s1 ≤ S.s) {β ρ Zb : Pol S.s} {b : MvPolynomial (Fin s1) ℤ}
    (hZb : ZFree Zb) (hβρ : β - ρ = Zb + X none * rename (eF h) b) {N : Node (S.s + 2)}
    (hN : N ∈ (stepS S ρ true).nodes) (ha : N.act = true) :
    ∃ A ∈ S.nodes, A.act = true ∧ ¬ ZFree (A.pos - ρ) ∧
      (ZFree (N.pos - liftP (β - ρ)) ↔ ZFree (A.pos - β)) ∧
      ∃ t : Fin 2, N.pos = shiftP t (A.pos - ρ) := by
  obtain ⟨A, hA, hAa, hAz, t, rfl⟩ := act_step hN ha
  exact ⟨A, hA, hAa, hAz, cls_shift h hZb hβρ t, t, rfl⟩

theorem allOne_step {S : Sys} {s1 : ℕ} (h : s1 ≤ S.s) {β ρ Zb : Pol S.s}
    {b : MvPolynomial (Fin s1) ℤ} (hZb : ZFree Zb) (hβρ : β - ρ = Zb + X none * rename (eF h) b)
    (hA : AllOne S β) : AllOne (stepS S ρ true) (liftP (β - ρ)) := by
  intro N hN ha
  obtain ⟨A, hA', hAa, -, hcls, -⟩ := cls_step h hZb hβρ hN ha
  exact hcls.mpr (hA A hA' hAa)

/-- The `z`-coefficient of a copy. -/
theorem lin_shift_rel {s s1 : ℕ} (h : s1 ≤ s) (h' : s1 ≤ s + 2) {β ρ Zb N : Pol s}
    {b c : MvPolynomial (Fin s1) ℤ} (hZb : ZFree Zb)
    (hβρ : β - ρ = Zb + X none * rename (eF h) b) (hN : ZFree (N - β - X none * rename (eF h) c))
    (t : Fin 2) :
    ZFree (shiftP t (N - ρ) - liftP (β - ρ) - X none * rename (eF h') c) := by
  have e : N - ρ = (N - β - X none * rename (eF h) c + Zb) + X none * rename (eF h) (c + b) := by
    rw [map_add]; linear_combination hβρ
  rw [e, shiftP_lin t (zfree_add hN hZb) (zfree_rename_eF h _), ← e]
  have e2 : liftP (N - ρ) + X (some (Fin.natAdd s t)) * liftP (rename (eF h) (c + b)) -
      liftP (β - ρ) - X none * rename (eF h') c =
      liftP (N - β - X none * rename (eF h) c) +
        X (some (Fin.natAdd s t)) * liftP (rename (eF h) (c + b)) := by
    simp only [map_sub, map_mul, liftP_X_none, liftP_rename_eF h h']; ring
  rw [e2]
  exact zfree_add ((zfree_liftP_iff _).mpr hN)
    (zfree_mul (zfree_X_some _) ((zfree_liftP_iff _).mpr (zfree_rename_eF h _)))

/-- **A linear step**: reference an active node outside the target class. -/
theorem lin_step {d k j s1 D : ℕ} {S : Sys} {β : Pol S.s} {P : Fin D → MvPolynomial (Fin s1) ℤ}
    (hL : LinSt d k j s1 D S β P) (hLR : LinRel S β (le_of_hs hL.hs)) {A : Node S.s}
    (hA : A ∈ S.nodes) (hAa : A.act = true) (hAβ : ¬ ZFree (A.pos - β)) :
    ∃ b : MvPolynomial (Fin s1) ℤ,
      LinSt d k j s1 (D + 1) (stepS S A.pos true) (liftP (β - A.pos)) (Fin.snoc P b) ∧
      LinRel (stepS S A.pos true) (liftP (β - A.pos)) (by have := hL.hs; show s1 ≤ S.s + 2; omega) ∧
      (cset (stepS S A.pos true) (liftP (β - A.pos))
        (by have := hL.hs; show s1 ≤ S.s + 2; omega)).ncard < (cset S β (le_of_hs hL.hs)).ncard := by
  have h1 := le_of_hs hL.hs
  have h1' : s1 ≤ S.s + 2 := by omega
  set E := eF h1
  obtain ⟨c, hc⟩ := hLR A hA hAa
  set Zb := -(A.pos - β - X none * rename E c)
  have hZb : ZFree Zb := zfree_neg hc
  have hβρ : β - A.pos = Zb + X none * rename E (-c) := by
    simp only [Zb, map_neg]; ring
  have hb : -c ≠ 0 := by
    intro h0
    rw [neg_eq_zero] at h0
    subst h0
    apply hAβ
    simpa using hc
  obtain ⟨V, hV, hVz, -⟩ := hL.vertex
  -- bounds on the new direction
  have eV : V.pos - A.pos = (V.pos - β + Zb) + X none * rename E (-c) := by
    linear_combination hβρ
  have hVd : (V.pos - A.pos).totalDegree ≤ d :=
    totalDegree_sub_le' _ _ (hL.inv.1 V hV).1 (hL.inv.1 A hA).1
  have hVG : GK k (V.pos - A.pos) := hL.gks V hV A hA
  rw [eV] at hVd hVG
  obtain ⟨hbk, hbd⟩ := lin_bounds E (eF_injective h1) (eF_ne_none h1) (zfree_add hVz hZb) hb
    hVd hVG
  refine ⟨-c, linSt_step hL hZb hb hβρ (hL.inv.1 A hA).1 (fun m hm => hL.gks m hm A hA) hbk hbd,
    ?_, ?_⟩
  · -- `LinRel` after the step
    intro N hN ha
    obtain ⟨B, hB, hBa, -, -, t, hNt⟩ := cls_step h1 hZb hβρ hN ha
    obtain ⟨cB, hcB⟩ := hLR B hB hBa
    refine ⟨cB, ?_⟩
    rw [hNt]
    exact lin_shift_rel h1 h1' hZb hβρ hcB t
  · -- one class disappears
    have hsub : cset (stepS S A.pos true) (liftP (β - A.pos)) h1' ⊆ cset S β h1 \ {c} := by
      rintro c' ⟨N, hN, ha, hc'⟩
      obtain ⟨B, hB, hBa, hBz, -, t, hNt⟩ := cls_step h1 hZb hβρ hN ha
      obtain ⟨cB, hcB⟩ := hLR B hB hBa
      have h2 := lin_shift_rel h1 h1' hZb hβρ hcB t
      rw [← hNt] at h2
      have : c' = cB := lin_unique _ (eF_injective h1') (eF_ne_none h1') hc' h2
      subst this
      refine ⟨⟨B, hB, hBa, hcB⟩, ?_⟩
      rintro rfl
      apply hBz
      have := zfree_sub hcB hc
      rwa [show B.pos - β - X none * rename E c' - (A.pos - β - X none * rename E c') =
        B.pos - A.pos by ring] at this
    have hfin := cset_finite S β h1
    calc (cset (stepS S A.pos true) (liftP (β - A.pos)) h1').ncard
        ≤ (cset S β h1 \ {c}).ncard := Set.ncard_le_ncard hsub hfin.diff
      _ < (cset S β h1).ncard := Set.ncard_diff_singleton_lt_of_mem ⟨A, hA, hAa, hc⟩ hfin

/-- **The linear phase.** -/
theorem lin_loop (d k j s1 : ℕ) : ∀ (n D : ℕ) (S : Sys) (β : Pol S.s)
    (P : Fin D → MvPolynomial (Fin s1) ℤ) (hL : LinSt d k j s1 D S β P),
    LinRel S β (le_of_hs hL.hs) → (cset S β (le_of_hs hL.hs)).ncard ≤ n →
    ∃ (T : Sys) (D' : ℕ) (β' : Pol T.s) (P' : Fin D' → MvPolynomial (Fin s1) ℤ),
      ReachD d S T ∧ LinSt d k j s1 D' T β' P' ∧ AllOne T β' := by
  intro n
  induction n with
  | zero =>
    intro D S β P hL hLR hn
    refine ⟨S, D, β, P, ReachD.refl S, hL, fun A hA ha => ?_⟩
    by_contra hAβ
    obtain ⟨c, hc⟩ := hLR A hA ha
    have := Set.ncard_pos (cset_finite S β (le_of_hs hL.hs)) |>.mpr ⟨c, A, hA, ha, hc⟩
    omega
  | succ n ih =>
    intro D S β P hL hLR hn
    by_cases hall : AllOne S β
    · exact ⟨S, D, β, P, ReachD.refl S, hL, hall⟩
    simp only [AllOne, not_forall] at hall
    obtain ⟨A, hA, ha, hAβ⟩ := hall
    obtain ⟨b, hL', hLR', hlt⟩ := lin_step hL hLR hA ha hAβ
    obtain ⟨T, D', β', P', hR, hLT, hAT⟩ :=
      ih (D + 1) (stepS S A.pos true) (liftP (β - A.pos)) (Fin.snoc P b) hL' hLR' (by omega)
    exact ⟨T, D', β', P', ReachD.step S A.pos true T (hL.inv.1 A hA).1 hR, hLT, hAT⟩

/-! ## Padding -/

theorem GK_of_isHomogeneous' {s k m : ℕ} {P : Pol s} (hP : P.IsHomogeneous m) (hm : k ≤ m) :
    GK k P := by
  intro n hn
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hP)]
  rw [if_neg (by omega)]
  exact zfree_zero

/-- **A padding step**: reference `β + z · X_0^{k-1}`. -/
theorem pad_step {d k j s1 D : ℕ} {S : Sys} {β : Pol S.s} {P : Fin D → MvPolynomial (Fin s1) ℤ}
    (hL : LinSt d k j s1 D S β P) (hA : AllOne S β) (hs1 : 1 ≤ s1) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    ∃ (ρ : Pol S.s) (b : MvPolynomial (Fin s1) ℤ), ρ.totalDegree ≤ d ∧
      LinSt d k j s1 (D + 1) (stepS S ρ true) (liftP (β - ρ)) (Fin.snoc P b) ∧
      AllOne (stepS S ρ true) (liftP (β - ρ)) := by
  have h1 := le_of_hs hL.hs
  set E := eF h1
  set q : MvPolynomial (Fin s1) ℤ := X ⟨0, hs1⟩ ^ (k - 1)
  have hq0 : q ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  have hqd : q.totalDegree = k - 1 := totalDegree_X_pow _ _
  set ρ : Pol S.s := β + X none * rename E q
  have hβρ : β - ρ = 0 + X none * rename E (-q) := by simp only [ρ, map_neg]; ring
  have hhom : (X none * rename E q : Pol S.s).IsHomogeneous k := by
    have h1' : (X none : Pol S.s).IsHomogeneous 1 := isHomogeneous_X _ _
    have h2 : (rename E q).IsHomogeneous (k - 1) :=
      ((isHomogeneous_X_pow _ _).rename_isHomogeneous)
    have := h1'.mul h2
    rwa [show 1 + (k - 1) = k by omega] at this
  have hρd : ρ.totalDegree ≤ d := by
    refine (totalDegree_add _ _).trans (max_le hL.βdeg ?_)
    rw [hhom.totalDegree (mul_ne_zero (X_ne_zero _)
      ((rename_injective _ (eF_injective h1)).ne_iff' (map_zero _) |>.mpr hq0))]
    exact hkd
  obtain ⟨V, hV, hVz, -⟩ := hL.vertex
  have hρG : ∀ m ∈ S.nodes, GK k (m.pos - ρ) := by
    intro m hm
    have e : m.pos - ρ = (m.pos - V.pos) + (V.pos - β) - X none * rename E q := by ring
    rw [e]
    exact GK_sub (GK_add (hL.gks m hm V hV) (GK_of_zfree hVz)) (GK_of_isHomogeneous' hhom le_rfl)
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq0
  have hnqd : (-q).totalDegree = k - 1 := by rw [totalDegree_neg, hqd]
  refine ⟨ρ, -q, hρd, linSt_step hL zfree_zero hnq hβρ hρd hρG (by omega) (by omega), ?_⟩
  exact allOne_step h1 zfree_zero hβρ hA

theorem pad_loop {d k j s1 : ℕ} (hs1 : 1 ≤ s1) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    ∀ (m D : ℕ) (S : Sys) (β : Pol S.s) (P : Fin D → MvPolynomial (Fin s1) ℤ),
    LinSt d k j s1 D S β P → AllOne S β →
    ∃ (T : Sys) (β' : Pol T.s) (P' : Fin (D + m) → MvPolynomial (Fin s1) ℤ),
      ReachD d S T ∧ LinSt d k j s1 (D + m) T β' P' ∧ AllOne T β' := by
  intro m
  induction m with
  | zero => intro D S β P hL hA; exact ⟨S, β, P, ReachD.refl S, hL, hA⟩
  | succ m ih =>
    intro D S β P hL hA
    obtain ⟨T, β', P', hR, hLT, hAT⟩ := ih D S β P hL hA
    obtain ⟨ρ, b, hρd, hL', hA'⟩ := pad_step hLT hAT hs1 hk1 hkd
    exact ⟨stepS T ρ true, liftP (β' - ρ), Fin.snoc P' b,
      hR.trans (ReachD.step T ρ true _ hρd (ReachD.refl _)), hL', hA'⟩

/-! ## The terminal box shape -/

theorem boxShape_of_linSt {d k j s1 D : ℕ} {T : Sys} {β : Pol T.s}
    {P : Fin D → MvPolynomial (Fin s1) ℤ} (hL : LinSt d k j s1 D T β P) (hA : AllOne T β) :
    (∀ n ∈ T.nodes, n.act = true ↔ ZFree (n.pos - β)) ∧ BoxShape T β j s1 D P := by
  have hact : ∀ n ∈ T.nodes, n.act = true ↔ ZFree (n.pos - β) :=
    fun n hn => ⟨hA n hn, hL.act_of_cls hn⟩
  refine ⟨hact, embF (le_of_hs hL.hs), uF hL.hs, vF hL.hs, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · have hs := hL.hs
      rintro (a | a | a) (b | b | b) hab <;>
        simp only [Sum.elim_inl, Sum.elim_inr, embF, uF, vF, Fin.mk.injEq] at hab
      all_goals first
        | rfl
        | (congr 1; exact Fin.ext (by omega))
        | (congr 2; exact Fin.ext (by omega))
        | (exfalso; have := a.2; have := b.2; omega)
    · simp only [Fintype.card_sum, Fintype.card_fin]
      have := hL.hs; omega
  · intro l; rw [hL.kind]; exact decide_eq_false (Nat.not_le.mpr l.2)
  · intro i; rw [hL.kind]; exact decide_eq_true (show s1 ≤ s1 + 2 * (i : ℕ) by omega)
  · intro i; rw [hL.kind]; exact decide_eq_true (show s1 ≤ s1 + 2 * (i : ℕ) + 1 by omega)
  · have e : T.nodes.filter (fun n => n.act) = T.nodes.filter fun n => decide (ZFree (n.pos - β)) := by
      refine List.filter_congr fun n hn => ?_
      by_cases h : ZFree (n.pos - β)
      · rw [(hact n hn).mpr h]; simp [h]
      · have : n.act = false := by
          cases hb : n.act
          · rfl
          · exact absurd ((hact n hn).mp hb) h
        rw [this]; simp [h]
    rw [e]
    exact hL.tgt

end H4P.HL.E.T1GVN

#print axioms H4P.HL.E.T1GVN.lin_loop
#print axioms H4P.HL.E.T1GVN.pad_loop
#print axioms H4P.HL.E.T1GVN.boxShape_of_linSt
