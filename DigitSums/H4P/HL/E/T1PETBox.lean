import DigitSums.H4P.HL.E.T1PETStep
import DigitSums.H4P.HL.E.T1GVNBox

/-!
# T1PET (linear phase and padding): reaching the box shape

After the PET phase (`s₁` direction variables, all active nodes within `z`-distance `1` of the
target `β`), van der Corput steps of kind `true` ("parallelopipedization") are applied:
* *linear steps*: reference an active node outside the class of `β`; the class of the target
  doubles into the vertices `β' + ∑_{i ≤ D} P_i X_{ω_i ? v_i : u_i}` with the new direction
  `P_D` = the `z`-coefficient of `β - ρ`; one active class disappears (`cset` decreases);
* *padding steps*: reference `β + z · X_0^{k-1}`, adding the direction `-X_0^{k-1}`, so that the
  number `D` of box directions can be made uniform.
`box_tgt` is the common computation of the new target class.
-/

open Finset MvPolynomial
open scoped Classical

namespace H4P.HL.E.T1GVN

/-! ## Variables of the box stage -/

def embF {s s1 : ℕ} (h : s1 ≤ s) : Fin s1 → Fin s := fun l => ⟨l, lt_of_lt_of_le l.2 h⟩

def eF {s s1 : ℕ} (h : s1 ≤ s) : Fin s1 → Option (Fin s) := fun l => some (embF h l)

def uF {s s1 D : ℕ} (h : s = s1 + 2 * D) : Fin D → Fin s := fun i => ⟨s1 + 2 * i, by omega⟩

def vF {s s1 D : ℕ} (h : s = s1 + 2 * D) : Fin D → Fin s := fun i => ⟨s1 + 2 * i + 1, by omega⟩

theorem le_of_hs {s s1 D : ℕ} (h : s = s1 + 2 * D) : s1 ≤ s := by omega

theorem eF_injective {s s1 : ℕ} (h : s1 ≤ s) : Function.Injective (eF h) := by
  intro a b hab
  simp only [eF, embF, Option.some.injEq, Fin.mk.injEq] at hab
  exact Fin.ext hab

theorem eF_ne_none {s s1 : ℕ} (h : s1 ≤ s) (l : Fin s1) : eF h l ≠ none := by simp [eF]

theorem zfree_rename_eF {s s1 : ℕ} (h : s1 ≤ s) (c : MvPolynomial (Fin s1) ℤ) :
    ZFree (rename (eF h) c) := by
  have : rename (eF h) c = rename some (rename (embF h) c) := by
    rw [rename_rename]; rfl
  rw [this]; exact zfree_rename_some _

theorem liftP_rename_eF {s s1 : ℕ} (h : s1 ≤ s) (h' : s1 ≤ s + 2) (c : MvPolynomial (Fin s1) ℤ) :
    liftP (rename (eF h) c) = rename (eF h') c := by
  unfold liftP
  rw [rename_rename]
  congr 1

/-- The list of vertices. -/
noncomputable def vlist {s s1 D : ℕ} (hs : s = s1 + 2 * D) (β : Pol s)
    (P : Fin D → MvPolynomial (Fin s1) ℤ) (j : ℕ) : List (Node s) :=
  (univ : Finset (Fin D → Bool)).toList.map (vtx (embF (le_of_hs hs)) (uF hs) (vF hs) β P j)

/-! ## Sums of `z`-free polynomials -/

theorem zfree_sum {s : ℕ} {ι : Type*} (t : Finset ι) (f : ι → Pol s) (h : ∀ i ∈ t, ZFree (f i)) :
    ZFree (∑ i ∈ t, f i) := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zfree_zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact zfree_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ## The class of the target after a box step -/

theorem cls_shift {s s1 : ℕ} (h : s1 ≤ s) {β ρ Zb n : Pol s} {b : MvPolynomial (Fin s1) ℤ}
    (hZb : ZFree Zb) (hβρ : β - ρ = Zb + X none * rename (eF h) b) (t : Fin 2) :
    ZFree (shiftP t (n - ρ) - liftP (β - ρ)) ↔ ZFree (n - β) := by
  have e1 : shiftP t (β - ρ) = liftP (β - ρ) + X (some (Fin.natAdd s t)) * liftP (rename (eF h) b) := by
    rw [hβρ]; exact shiftP_lin t hZb (zfree_rename_eF h b)
  have e2 : shiftP t (n - ρ) - liftP (β - ρ) =
      shiftP t (n - β) + X (some (Fin.natAdd s t)) * liftP (rename (eF h) b) := by
    rw [show n - ρ = (n - β) + (β - ρ) by ring, map_add, e1]; ring
  have hW : ZFree (X (some (Fin.natAdd s t)) * liftP (rename (eF h) b) : Pol (s + 2)) :=
    zfree_mul (zfree_X_some _) ((zfree_liftP_iff _).mpr (zfree_rename_eF h b))
  rw [e2, ← zfree_shiftP_iff t (n - β)]
  constructor
  · intro h1; have := zfree_sub h1 hW; rwa [add_sub_cancel_right] at this
  · intro h1; exact zfree_add h1 hW

theorem not_zfree_βρ {s s1 : ℕ} (h : s1 ≤ s) {β ρ Zb : Pol s} {b : MvPolynomial (Fin s1) ℤ}
    (hZb : ZFree Zb) (hb : b ≠ 0) (hβρ : β - ρ = Zb + X none * rename (eF h) b) :
    ¬ ZFree (β - ρ) := by
  rw [hβρ]; exact not_zfree_lin' _ (eF_injective h) (eF_ne_none h) hZb hb

/-- The vertices after a box step. -/
theorem vtx_shift {s s1 D j : ℕ} (hs : s = s1 + 2 * D) (hs' : s + 2 = s1 + 2 * (D + 1))
    {β ρ Zb : Pol s} {P : Fin D → MvPolynomial (Fin s1) ℤ} {b : MvPolynomial (Fin s1) ℤ}
    (hZb : ZFree Zb) (hβρ : β - ρ = Zb + X none * rename (eF (le_of_hs hs)) b) (t : Fin 2)
    (ω : Fin D → Bool) :
    (⟨shiftP t ((vtx (embF (le_of_hs hs)) (uF hs) (vF hs) β P j ω).pos - ρ),
      (vtx (embF (le_of_hs hs)) (uF hs) (vF hs) β P j ω).slot,
      (vtx (embF (le_of_hs hs)) (uF hs) (vF hs) β P j ω).act⟩ : Node (s + 2)) =
    vtx (embF (le_of_hs hs')) (uF hs') (vF hs') (liftP (β - ρ)) (Fin.snoc P b) j
      (Fin.snoc ω (decide (t = 1))) := by
  have h1 := le_of_hs hs
  have h1' := le_of_hs hs'
  unfold vtx
  simp only [Node.mk.injEq, and_true]
  -- the sum of the old vertex is `z`-free
  set So : Pol s := ∑ i, rename (fun l => some (embF h1 l)) (P i) *
    X (some (if ω i then vF hs i else uF hs i))
  have hSo : ZFree So := by
    refine zfree_sum _ _ fun i _ => zfree_mul (zfree_rename_eF h1 _) (zfree_X_some _)
  have e1 : shiftP t (β - ρ) =
      liftP (β - ρ) + X (some (Fin.natAdd s t)) * liftP (rename (eF h1) b) := by
    rw [hβρ]; exact shiftP_lin t hZb (zfree_rename_eF h1 b)
  rw [show β + So - ρ = (β - ρ) + So by ring, map_add, e1, shiftP_of_zfree t hSo,
    liftP_rename_eF h1 h1']
  -- the new sum
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hsel : ∀ i : Fin D, (if ω i then vF hs' (Fin.castSucc i) else uF hs' (Fin.castSucc i)) =
      Fin.castAdd 2 (if ω i then vF hs i else uF hs i) := by
    intro i; split_ifs <;> rfl
  have hlast : (if decide (t = 1) then vF hs' (Fin.last D) else uF hs' (Fin.last D)) =
      Fin.natAdd s t := by
    fin_cases t
    · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      ext; simp [uF]; omega
    · simp only [Fin.mk_one, Fin.isValue, decide_true, ↓reduceIte]
      ext; simp [vF]; omega
  simp only [hsel, hlast]
  have hL : liftP So = ∑ i : Fin D, rename (fun l => some (embF h1' l)) (P i) *
      X (some (Fin.castAdd 2 (if ω i then vF hs i else uF hs i))) := by
    simp only [So, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    · exact liftP_rename_eF h1 h1' (P i)
    · simp [liftP]
  rw [hL]
  have : (fun l => some (embF h1' l) : Fin s1 → Option (Fin (s + 2))) = eF h1' := rfl
  rw [this]
  ring

/-- Enumerating `{0,1}^{D+1}` by the last coordinate. -/
theorem perm_univ_snoc {α : Type*} {D : ℕ} (g : (Fin (D + 1) → Bool) → α) :
    ((univ : Finset (Fin (D + 1) → Bool)).toList.map g).Perm
      ((univ : Finset (Fin D → Bool)).toList.map (fun ω => g (Fin.snoc ω false)) ++
        (univ : Finset (Fin D → Bool)).toList.map (fun ω => g (Fin.snoc ω true))) := by
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, ← Multiset.map_coe, ← Multiset.map_coe,
    ← Multiset.map_coe, Finset.coe_toList, Finset.coe_toList]
  have key : ∀ {β : Type} [Fintype β] (h : β → α),
      (univ : Finset β).val.map h = ∑ x, ({h x} : Multiset α) := by
    intro β _ h
    rw [← Multiset.sum_map_singleton ((univ : Finset β).val.map h), Multiset.map_map]
    rfl
  rw [key, key, key]
  rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ => Bool) (fun p => ({g (Fin.snoc p.2 p.1)} : Multiset α))
    _ (fun p => rfl), Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

/-- **The target class after a box step.** -/
theorem box_tgt {S : Sys} {s1 D j : ℕ} (hs : S.s = s1 + 2 * D) {β ρ Zb : Pol S.s}
    {P : Fin D → MvPolynomial (Fin s1) ℤ} {b : MvPolynomial (Fin s1) ℤ}
    (htgt : (S.nodes.filter fun n => decide (ZFree (n.pos - β))).Perm (vlist hs β P j))
    (hZb : ZFree Zb) (hb : b ≠ 0) (hβρ : β - ρ = Zb + X none * rename (eF (le_of_hs hs)) b) :
    ((stepS S ρ true).nodes.filter fun n => decide (ZFree (n.pos - liftP (β - ρ)))).Perm
      (vlist (s := S.s + 2) (by omega : S.s + 2 = s1 + 2 * (D + 1)) (liftP (β - ρ))
        (Fin.snoc P b) j) := by
  have h1 := le_of_hs hs
  have hs' : S.s + 2 = s1 + 2 * (D + 1) := by omega
  have hβρz := not_zfree_βρ h1 hZb hb hβρ
  rw [filter_step S ρ true (fun n => decide (ZFree (n.pos - liftP (β - ρ))))]
  have e0 : (A0 S ρ).filter ((fun n : Node (S.s + 2) => decide (ZFree (n.pos - liftP (β - ρ)))) ∘
      fun n => (⟨liftP (n.pos - ρ), n.slot, false⟩ : Node (S.s + 2))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro n hn
    have hz : ZFree (n.pos - ρ) := (mem_A0.mp hn).2
    simp only [Function.comp_apply, decide_eq_true_eq]
    intro h
    rw [← map_sub, sub_sub_sub_cancel_right, zfree_liftP_iff] at h
    apply hβρz
    have := zfree_sub hz h
    rwa [sub_sub_sub_cancel_left] at this
  have e12 : ∀ t : Fin 2, (A1 S ρ).filter ((fun n : Node (S.s + 2) =>
      decide (ZFree (n.pos - liftP (β - ρ)))) ∘
      fun n => (⟨shiftP t (n.pos - ρ), n.slot, n.act⟩ : Node (S.s + 2))) =
      S.nodes.filter fun n => decide (ZFree (n.pos - β)) := by
    intro t
    unfold A1
    rw [List.filter_filter]
    refine List.filter_congr fun n _ => ?_
    simp only [Function.comp_apply]
    have hc := cls_shift h1 hZb hβρ t (n := n.pos)
    by_cases h : ZFree (n.pos - β)
    · have : ¬ ZFree (n.pos - ρ) := by
        intro h'
        apply hβρz
        have := zfree_sub h' h
        rwa [sub_sub_sub_cancel_left] at this
      rw [decide_eq_true (hc.mpr h), decide_eq_true h, decide_eq_true this]; rfl
    · have : ¬ ZFree (shiftP t (n.pos - ρ) - liftP (β - ρ)) := fun h' => h (hc.mp h')
      rw [decide_eq_false this, decide_eq_false h, Bool.false_and]
  rw [e0, e12 0, e12 1]
  simp only [List.map_nil, List.nil_append]
  refine ((htgt.map _).append (htgt.map _)).trans ?_
  unfold vlist
  rw [List.map_map, List.map_map]
  refine List.Perm.trans ?_ (perm_univ_snoc _).symm
  refine List.Perm.append (List.Perm.of_eq ?_) (List.Perm.of_eq ?_)
  · refine List.map_congr_left fun ω _ => ?_
    exact vtx_shift hs hs' hZb hβρ 0 ω
  · refine List.map_congr_left fun ω _ => ?_
    exact vtx_shift hs hs' hZb hβρ 1 ω

end H4P.HL.E.T1GVN

#print axioms H4P.HL.E.T1GVN.box_tgt
