import DigitSums.H4P.HL.E.T1PETLin
import DigitSums.H4P.HL.E.T1GVNNode

/-!
# T1PET (node): `PETNode` is proved

For `d ≥ 2`, `1 ≤ k ≤ d`, `j ∈ J_k`: starting from `S0 d k` (nodes `z^i`, `i ∈ {0} ∪ [k,d]`) with
target `z^j` and the extreme reference `z^d` (or `z^0` if `j = d`):
1. PET phase (`pet_loop`, kind `false`) to `z`-distance `≤ 1` from the target;
2. linear phase (`lin_loop`, kind `true`) until only the target class is active;
3. padding (`pad_loop`) to a number `D` of box directions independent of `k, j`;
4. `boxShape_of_linSt` : the terminal system is box-shaped.
-/

open Finset MvPolynomial
open scoped Classical
open H4P.HL.E.R9

namespace H4P.HL.E.T1GVN

/-- `S0` as a reducible abbreviation. -/
noncomputable abbrev S0' (d k : ℕ) : Sys where
  s := 0
  kind := Fin.elim0
  nodes := (0 :: (Finset.Icc k d).toList).map fun i => (⟨X none ^ i, i, true⟩ : Node 0)

theorem S0'_eq (d k : ℕ) : S0' d k = S0 d k := rfl

theorem zd_Xpow_sub {s a b : ℕ} (h : b < a) : zd (X none ^ a - X none ^ b : Pol s) = a := by
  unfold zd
  rw [map_sub, map_pow, map_pow, optionEquivLeft_X_none,
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
    simp [Polynomial.natDegree_X_pow, h]

theorem zfree_Xpow_sub_iff {s a b : ℕ} : ZFree (X none ^ a - X none ^ b : Pol s) ↔ a = b := by
  constructor
  · intro h
    rw [zfree_iff] at h
    by_contra hab
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · rw [zd_sub_comm, zd_Xpow_sub hlt] at h; omega
    · rw [zd_Xpow_sub hlt] at h; omega
  · rintro rfl; rw [sub_self]; exact zfree_zero

theorem list_S0_nodup (d k : ℕ) (hk : 1 ≤ k) : (0 :: (Finset.Icc k d).toList).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, Finset.nodup_toList _⟩
  simp only [Finset.mem_toList, Finset.mem_Icc]; omega

theorem mem_list_S0 {d k j : ℕ} (hj : j ∈ Jk d k) : j ∈ 0 :: (Finset.Icc k d).toList := by
  simp only [Jk, Finset.mem_insert, Finset.mem_Icc] at hj
  simp only [List.mem_cons, Finset.mem_toList, Finset.mem_Icc]
  omega

theorem tgt_S0 {d k j : ℕ} (hk : 1 ≤ k) (hj : j ∈ Jk d k) :
    Tgt (S0' d k) (X none ^ j) j := by
  unfold Tgt
  show (((0 :: (Finset.Icc k d).toList).map fun i => (⟨X none ^ i, i, true⟩ : Node 0)).filter
    fun n => decide (ZFree (n.pos - X none ^ j))).Perm _
  rw [List.filter_map]
  have e : ((fun n : Node 0 => decide (ZFree (n.pos - X none ^ j))) ∘
      fun i => (⟨X none ^ i, i, true⟩ : Node 0)) = fun i => decide (i = j) := by
    funext i
    simp only [Function.comp_apply]
    exact decide_eq_decide.mpr zfree_Xpow_sub_iff
  rw [e, List.filter_eq, List.count_eq_one_of_mem (list_S0_nodup d k hk) (mem_list_S0 hj)]
  rfl

theorem gks_S0 (d k : ℕ) : GKS k (S0' d k) := by
  have h : ∀ n ∈ (S0' d k).nodes, GK k n.pos := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
    show GK k (X none ^ i : Pol 0)
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [pow_zero]
      have := zfree_C (s := 0) 1
      exact GK_of_zfree (by simpa using this)
    · simp only [Finset.mem_toList, Finset.mem_Icc] at hi
      exact GK_of_isHomogeneous' (isHomogeneous_X_pow _ _) hi.1
  exact fun n hn m hm => GK_sub (h n hn) (h m hm)

theorem ext_S0 {d k j : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (hj : j ∈ Jk d k) :
    Ext (S0' d k) (X none ^ j) (X none ^ (if j = d then 0 else d)) ∧
      2 ≤ zd ((X none ^ (if j = d then 0 else d) : Pol 0) - X none ^ j) := by
  have hjd : j ≤ d := by simp only [Jk, Finset.mem_insert, Finset.mem_Icc] at hj; omega
  have hval : zd ((X none ^ (if j = d then 0 else d) : Pol 0) - X none ^ j) = d := by
    split_ifs with h
    · subst h; rw [zd_sub_comm, zd_Xpow_sub (by omega)]
    · exact zd_Xpow_sub (by omega)
  refine ⟨⟨⟨⟨X none ^ (if j = d then 0 else d), if j = d then 0 else d, true⟩, ?_, rfl, rfl⟩, ?_⟩,
    by omega⟩
  · refine List.mem_map.mpr ⟨if j = d then 0 else d, ?_, rfl⟩
    split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (by simp only [Finset.mem_toList, Finset.mem_Icc]; omega)
  · intro A hA _
    rw [hval]
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
    have hid : i ≤ d := by
      rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · simp only [Finset.mem_toList, Finset.mem_Icc] at hi; omega
    refine (zd_le_totalDegree _).trans ?_
    exact totalDegree_sub_le' _ _ (by rw [totalDegree_X_pow]; exact hid)
      (by rw [totalDegree_X_pow]; exact hjd)

theorem vlist_zero {s j : ℕ} (hs : s = s + 2 * 0) (τ : Pol s) (P : Fin 0 → MvPolynomial (Fin s) ℤ) :
    vlist hs τ P j = [⟨τ, j, true⟩] := by
  unfold vlist
  rw [Finset.univ_unique, Finset.toList_singleton]
  simp [vtx]

theorem linSt_init {d k j : ℕ} {T : Sys} {τ : Pol T.s} (hI : Inv d T) (hG : GKS k T)
    (hK : ∀ x, T.kind x = false) (hT : Tgt T τ j) :
    LinSt d k j T.s 0 T τ Fin.elim0 where
  hs := by omega
  inv := hI
  gks := hG
  kind := fun x => by rw [hK x]; exact (decide_eq_false (Nat.not_le.mpr x.2)).symm
  tgt := by rw [vlist_zero]; exact hT
  βdeg := (hI.1 _ hT.mem).1
  Pb := fun i => i.elim0

theorem linRel_init {T : Sys} {τ : Pol T.s} (h : T.s ≤ T.s)
    (hlin : ∀ A ∈ T.nodes, A.act = true → zd (A.pos - τ) ≤ 1) : LinRel T τ h := by
  intro A hA ha
  obtain ⟨Z, c, hZ, e⟩ := lin_of_zd_le_one _ (hlin A hA ha)
  refine ⟨c, ?_⟩
  have hE : (eF h : Fin T.s → Option (Fin T.s)) = some := by
    funext l; simp only [eF, embF]
  rw [hE, e, add_sub_cancel_right]
  exact hZ

/-- **The node for one pair `(k, j)`**, for every large enough number of box directions. -/
theorem pet_kj {d k j : ℕ} (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d) (hj : j ∈ Jk d k) :
    ∃ D0 : ℕ, ∀ D, D0 ≤ D →
      ∃ (T : Sys) (β : Pol T.s) (s1 : ℕ) (P : Fin D → MvPolynomial (Fin s1) ℤ),
        ReachD d (S0 d k) T ∧ β.totalDegree ≤ d ∧
        (∀ n ∈ T.nodes, n.act = true ↔ ZFree (n.pos - β)) ∧ BoxShape T β j s1 D P ∧
        ∀ i, P i ≠ 0 ∧ k - 1 ≤ (P i).totalDegree ∧ (P i).totalDegree ≤ d - 1 := by
  obtain ⟨hE, h2⟩ := ext_S0 hd hk1 hkd hj
  have hI0 : Inv d (S0' d k) := inv_S0 d k hk1
  have hK0 : ∀ i, (S0' d k).kind i = false := fun i => i.elim0
  obtain ⟨T1, τ1, hR1, hI1, hG1, hK1, hT1, hlin1, -, hs1⟩ :=
    pet_loop d k j _ (S0' d k) (X none ^ j) _ rfl hI0 (gks_S0 d k) hK0 (tgt_S0 hk1 hj) hE
  have hT1s : 2 ≤ T1.s := by have := hs1 h2; simpa using this
  have hL0 := linSt_init hI1 hG1 hK1 hT1
  have hLR0 : LinRel T1 τ1 (le_of_hs hL0.hs) := linRel_init _ hlin1
  obtain ⟨T2, D2, β2, P2, hR2, hL2, hA2⟩ :=
    lin_loop d k j T1.s _ 0 T1 τ1 Fin.elim0 hL0 hLR0 le_rfl
  refine ⟨D2, fun D hD => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, D = D2 + m := ⟨D - D2, by omega⟩
  obtain ⟨T3, β3, P3, hR3, hL3, hA3⟩ :=
    pad_loop (by omega) hk1 hkd m D2 T2 β2 P2 hL2 hA2
  obtain ⟨hact, hbox⟩ := boxShape_of_linSt hL3 hA3
  exact ⟨T3, β3, T1.s, P3, hR1.trans (hR2.trans hR3), hL3.βdeg, hact, hbox, hL3.Pb⟩

/-- **The PET descent node is proved.** -/
theorem petNode_proved : PETNode := by
  intro d hd
  have hP : ∀ k j : ℕ, ∃ D0 : ℕ, (1 ≤ k ∧ k ≤ d ∧ j ∈ Jk d k) → ∀ D, D0 ≤ D →
      ∃ (T : Sys) (β : Pol T.s) (s1 : ℕ) (P : Fin D → MvPolynomial (Fin s1) ℤ),
        ReachD d (S0 d k) T ∧ β.totalDegree ≤ d ∧
        (∀ n ∈ T.nodes, n.act = true ↔ ZFree (n.pos - β)) ∧ BoxShape T β j s1 D P ∧
        ∀ i, P i ≠ 0 ∧ k - 1 ≤ (P i).totalDegree ∧ (P i).totalDegree ≤ d - 1 := by
    intro k j
    by_cases h : 1 ≤ k ∧ k ≤ d ∧ j ∈ Jk d k
    · obtain ⟨D0, hD0⟩ := pet_kj hd h.1 h.2.1 h.2.2
      exact ⟨D0, fun _ => hD0⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose f hf using hP
  refine ⟨1 + ∑ p ∈ Icc 1 d ×ˢ Icc 0 d, f p.1 p.2, by omega, fun k hk1 hkd j hj => ?_⟩
  have hjd : j ≤ d := by simp only [Jk, Finset.mem_insert, Finset.mem_Icc] at hj; omega
  have hmem : (k, j) ∈ Icc 1 d ×ˢ Icc 0 d := by
    simp only [Finset.mem_product, Finset.mem_Icc]; omega
  have hle : f k j ≤ ∑ p ∈ Icc 1 d ×ˢ Icc 0 d, f p.1 p.2 :=
    Finset.single_le_sum (f := fun p : ℕ × ℕ => f p.1 p.2) (fun _ _ => Nat.zero_le _) hmem
  exact hf k j ⟨hk1, hkd, hj⟩ _ (by omega)

end H4P.HL.E.T1GVN

#print axioms H4P.HL.E.T1GVN.petNode_proved
