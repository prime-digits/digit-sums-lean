import DigitSums.H4P.HL.E.T1Prop34K0mu

/-!
# T1P34 (products of duals): `𝒟^m_{a S}(F) · 𝒟^D_{a' S'}(G) = 𝒟^{m+D}_{(a,a')(S,S')}(F ⊗ G)`

The repaired route for the cases `K' = 1, 2` of [TZ18, Prop. 3.4]: after clearing denominators,
the `U^{D_*}` dual of the bounded functions times a box dual `𝒟_{P(h)}(g)` is a single
generalized dual on `□^{D_*+D}`. (TZ18 v1 instead expands `‖(ν-1) G‖^{2^{D_*}}_{U^{D_*}}` as an
`h`-average of `□^{D_*+D}` inner products with one `h`, which is not an identity: each of the
`2^{D_*}` copies of `G` carries its own `h`.)
-/

open Finset

namespace H4P.HL.E.T1Dens

open H4P.HL.E.R9f.CFZBox

/-- The combined tuple on `{0,1}^{m+D}`: `(ω, 0) ↦ F ω`, `(0, ω') ↦ G ω'` (`ω' ≠ 0`), else `1`. -/
def comb {N m D : ℕ} (F : (Fin m → Bool) → ZMod N → ℝ) (G : (Fin D → Bool) → ZMod N → ℝ) :
    (Fin (m + D) → Bool) → ZMod N → ℝ := fun Ω =>
  if (fun i => Ω (Fin.natAdd m i)) = (fun _ => false) then F (fun i => Ω (Fin.castAdd D i))
  else if (fun i => Ω (Fin.castAdd D i)) = (fun _ => false) then G (fun i => Ω (Fin.natAdd m i))
  else fun _ => 1

theorem comb_append {N m D : ℕ} (F : (Fin m → Bool) → ZMod N → ℝ)
    (G : (Fin D → Bool) → ZMod N → ℝ) (ω1 : Fin m → Bool) (ω2 : Fin D → Bool) :
    comb F G (Fin.append ω1 ω2) =
      if ω2 = (fun _ => false) then F ω1 else if ω1 = (fun _ => false) then G ω2
      else fun _ => 1 := by
  unfold comb
  have hL : (fun i : Fin m => Fin.append ω1 ω2 (Fin.castAdd D i)) = ω1 := by ext i; simp
  have hR : (fun i : Fin D => Fin.append ω1 ω2 (Fin.natAdd m i)) = ω2 := by ext i; simp
  rw [hL, hR]

theorem abs_comb_le {N m D : ℕ} (F : (Fin m → Bool) → ZMod N → ℝ)
    (G : (Fin D → Bool) → ZMod N → ℝ) (hF : ∀ ω y, |F ω y| ≤ 1)
    (hG : ∀ ω, ω ≠ (fun _ => false) → ∀ y, |G ω y| ≤ 1) (Ω : Fin (m + D) → Bool) (y : ZMod N) :
    |comb F G Ω y| ≤ 1 := by
  unfold comb
  split_ifs with h1 h2
  · exact hF _ _
  · exact hG _ h1 _
  · simp

/-- **Product of two generalized duals of different dimensions.** -/
theorem boxDualGen_mul_boxDualGen {N m D : ℕ} (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (a' : Fin D → ℤ) (S' : Fin D → Finset ℤ)
    (F : (Fin m → Bool) → ZMod N → ℝ) (G : (Fin D → Bool) → ZMod N → ℝ) (x : ZMod N) :
    boxDualGen a S F x * boxDualGen a' S' G x =
      boxDualGen (Fin.append a a') (Fin.append S S') (comb F G) x := by
  unfold boxDualGen diffAvg
  set P := Fintype.piFinset fun i : Fin m => S i ×ˢ S i
  set P' := Fintype.piFinset fun i : Fin D => S' i ×ˢ S' i
  set P2 := Fintype.piFinset fun i : Fin (m + D) => (Fin.append S S') i ×ˢ (Fin.append S S') i
  let eP : (Fin (m + D) → ℤ × ℤ) ≃ (Fin m → ℤ × ℤ) × (Fin D → ℤ × ℤ) :=
    { toFun := fun p => (fun i => p (Fin.castAdd D i), fun i => p (Fin.natAdd m i))
      invFun := fun pq => Fin.append pq.1 pq.2
      left_inv := fun p => by
        funext i; refine Fin.addCases (fun j => by simp) (fun j => by simp) i
      right_inv := fun ⟨p1, p2⟩ => by
        ext i <;> simp }
  have hPmem : ∀ p, p ∈ P2 ↔ eP p ∈ P ×ˢ P' := by
    intro p
    simp only [P2, P, P', Fintype.mem_piFinset, mem_product, eP, Equiv.coe_fn_mk]
    constructor
    · intro h
      exact ⟨fun i => by simpa using h (Fin.castAdd D i),
             fun i => by simpa using h (Fin.natAdd m i)⟩
    · intro ⟨h1, h2⟩ i
      refine Fin.addCases (fun j => by simpa using h1 j) (fun j => by simpa using h2 j) i
  have havg_eq : avg P2 (fun p =>
        ∏ ω ∈ (univ : Finset (Fin (m + D) → Bool)).erase (fun _ => false),
          comb F G ω (cubePt x (fun i => Fin.append a a' i * ((p i).1 - (p i).2)) ω)) =
      avg (P ×ˢ P') (fun pq =>
        ∏ ω ∈ (univ : Finset (Fin (m + D) → Bool)).erase (fun _ => false),
          comb F G ω (cubePt x (fun i => Fin.append a a' i *
            ((eP.symm pq i).1 - (eP.symm pq i).2)) ω)) := by
    unfold avg
    have hcard : P2.card = (P ×ˢ P').card :=
      Finset.card_bij (fun p _ => eP p) (fun p hp => (hPmem p).mp hp)
        (fun _ _ _ _ h => eP.injective h)
        (fun pq hpq => ⟨eP.symm pq, (hPmem _).mpr (by simpa using hpq), eP.apply_symm_apply pq⟩)
    rw [hcard]; congr 1
    refine Finset.sum_bij (fun p _ => eP p) (fun p hp => (hPmem p).mp hp)
      (fun _ _ _ _ h => eP.injective h)
      (fun pq hpq => ⟨eP.symm pq, (hPmem _).mpr (by simpa using hpq), eP.apply_symm_apply pq⟩)
      (fun p _ => by simp)
  rw [havg_eq, avg_product]
  have hprod_split : ∀ (p1 : Fin m → ℤ × ℤ) (p2 : Fin D → ℤ × ℤ),
      (∏ ω ∈ (univ : Finset (Fin (m + D) → Bool)).erase (fun _ => false),
        comb F G ω (cubePt x (fun i => Fin.append a a' i *
          ((eP.symm (p1, p2) i).1 - (eP.symm (p1, p2) i).2)) ω)) =
      (∏ ω1 ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false),
        F ω1 (cubePt x (fun i => a i * ((p1 i).1 - (p1 i).2)) ω1)) *
      (∏ ω2 ∈ (univ : Finset (Fin D → Bool)).erase (fun _ => false),
        G ω2 (cubePt x (fun i => a' i * ((p2 i).1 - (p2 i).2)) ω2)) := by
    intro p1 p2
    let h12 : Fin (m + D) → ℤ := fun i =>
      Fin.append a a' i * ((eP.symm (p1, p2) i).1 - (eP.symm (p1, p2) i).2)
    let eB : (Fin (m + D) → Bool) ≃ (Fin m → Bool) × (Fin D → Bool) :=
      { toFun := fun ω => (fun i => ω (Fin.castAdd D i), fun i => ω (Fin.natAdd m i))
        invFun := fun ω12 => Fin.append ω12.1 ω12.2
        left_inv := fun ω => by
          funext i; refine Fin.addCases (fun j => by simp) (fun j => by simp) i
        right_inv := fun ⟨ω1, ω2⟩ => by ext i <;> simp }
    set Z : Fin m → Bool := fun _ => false
    set Z' : Fin D → Bool := fun _ => false
    set Z2 : Fin (m + D) → Bool := fun _ => false
    have heBZ : eB Z2 = (Z, Z') := rfl
    have hbijB : (∏ ω ∈ (univ : Finset (Fin (m + D) → Bool)).erase Z2,
          comb F G ω (cubePt x h12 ω)) =
        ∏ ω12 ∈ (univ : Finset ((Fin m → Bool) × (Fin D → Bool))).erase (Z, Z'),
          comb F G (eB.symm ω12) (cubePt x h12 (eB.symm ω12)) := by
      refine Finset.prod_bij (fun ω _ => eB ω) ?_ (fun _ _ _ _ h => eB.injective h) ?_
        (fun ω _ => by simp)
      · intro ω hω; rw [mem_erase] at hω ⊢
        exact ⟨fun h => hω.1 (eB.injective (h.trans heBZ.symm)), mem_univ _⟩
      · intro ω12 hω12; rw [mem_erase] at hω12
        refine ⟨eB.symm ω12, mem_erase.mpr ⟨fun h => hω12.1 (by
          rw [← eB.apply_symm_apply ω12, h]; exact heBZ), mem_univ _⟩,
          eB.apply_symm_apply ω12⟩
    rw [hbijB]
    let S1 : Finset ((Fin m → Bool) × (Fin D → Bool)) :=
      ((univ : Finset (Fin m → Bool)).erase Z).image (fun ω1 => (ω1, Z'))
    let S2 : Finset ((Fin m → Bool) × (Fin D → Bool)) :=
      ((univ : Finset (Fin D → Bool)).erase Z').image (fun ω2 => (Z, ω2))
    have hsub : S1 ∪ S2 ⊆ (univ : Finset ((Fin m → Bool) × (Fin D → Bool))).erase (Z, Z') := by
      intro pq hpq
      rw [mem_erase]; refine ⟨?_, mem_univ _⟩
      rcases mem_union.mp hpq with h1 | h2
      · rcases mem_image.mp h1 with ⟨ω1, hω1, rfl⟩
        intro h; exact (mem_erase.mp hω1).1 (congrArg Prod.fst h)
      · rcases mem_image.mp h2 with ⟨ω2, hω2, rfl⟩
        intro h; exact (mem_erase.mp hω2).1 (congrArg Prod.snd h)
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_union]
      · congr 1
        · rw [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.fst h)]
          refine prod_congr rfl fun ω1 hω1 => ?_
          have hcube : cubePt x h12 (eB.symm (ω1, Z')) =
              cubePt x (fun i => a i * ((p1 i).1 - (p1 i).2)) ω1 := by
            unfold cubePt; congr 2
            rw [Fin.sum_univ_add]
            have hright : ∑ i : Fin D, (if (eB.symm (ω1, Z')) (Fin.natAdd m i) then
                h12 (Fin.natAdd m i) else 0) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_; simp [eB, Z']
            rw [hright, add_zero]
            refine sum_congr rfl fun i _ => ?_
            simp [eB, h12, eP]
          rw [hcube]
          change comb F G (Fin.append ω1 Z') _ = _
          rw [comb_append]; simp [Z']
        · rw [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.snd h)]
          refine prod_congr rfl fun ω2 hω2 => ?_
          have hne : ω2 ≠ Z' := (mem_erase.mp hω2).1
          have hcube : cubePt x h12 (eB.symm (Z, ω2)) =
              cubePt x (fun i => a' i * ((p2 i).1 - (p2 i).2)) ω2 := by
            unfold cubePt; congr 2
            rw [Fin.sum_univ_add]
            have hleft : ∑ i : Fin m, (if (eB.symm (Z, ω2)) (Fin.castAdd D i) then
                h12 (Fin.castAdd D i) else 0) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_; simp [eB, Z]
            rw [hleft, zero_add]
            refine sum_congr rfl fun i _ => ?_
            simp [eB, h12, eP]
          rw [hcube]
          change comb F G (Fin.append Z ω2) _ = _
          rw [comb_append, if_neg hne, if_pos rfl]
      · rw [Finset.disjoint_left]
        intro pq hp1 hp2
        rcases mem_image.mp hp1 with ⟨ω1, hω1, rfl⟩
        rcases mem_image.mp hp2 with ⟨ω2, hω2, heq⟩
        exact (mem_erase.mp hω1).1 (congrArg Prod.fst heq).symm
    · intro ⟨ω1, ω2⟩ hmem hnot
      have hne1 : ω1 ≠ Z := by
        intro h; subst h
        have hne2 : ω2 ≠ Z' := fun h2 => (mem_erase.mp hmem).1 (by rw [h2])
        exact hnot (mem_union_right S1 (mem_image.mpr ⟨ω2, mem_erase.mpr ⟨hne2, mem_univ _⟩, rfl⟩))
      have hne2 : ω2 ≠ Z' := by
        intro h; subst h
        exact hnot (mem_union_left S2 (mem_image.mpr ⟨ω1, mem_erase.mpr ⟨hne1, mem_univ _⟩, rfl⟩))
      change comb F G (Fin.append ω1 ω2) _ = _
      rw [comb_append, if_neg hne2, if_neg hne1]
  simp_rw [hprod_split]
  rw [T1Core.Densify.avg_mul_avg, avg_product]

end H4P.HL.E.T1Dens
