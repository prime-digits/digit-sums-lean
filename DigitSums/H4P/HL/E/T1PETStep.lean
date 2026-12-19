import DigitSums.H4P.HL.E.T1PETPoly
import Mathlib.Data.DFinsupp.WellFounded

/-!
# T1PET (PET phase): the weight descent of [TZ18, Prop. `induct`]

The PET phase runs van der Corput steps of kind `false` (direction variables) with an *extreme*
reference `ρ` (an active node at maximal `z`-distance from the target `τ`), until every active
node is within `z`-distance `1` of the target. Invariants:
* `Inv d` (degrees, from `inv_step`), `GKS k` (low homogeneous components of node differences are
  `z`-free: gives the lower bound on the box directions), all fine variables of kind `false`;
* `Tgt S τ j` : the class of the target `τ` is the single active node `⟨τ, j, true⟩`
  (preserved because the copy `1` of the target differs from copy `0` by a finite difference of
  `z`-degree `≥ 1`).
Termination: the weight `w_ρ(S)_i = #{lc_z(A - ρ) : A active, deg_z(A - ρ) = i}` decreases
lexicographically from the top degree (`pet_step`), with the new extreme reference chosen as in
TZ18 (minimal `z`-degree, then maximal distance from the target).
-/

open Finset MvPolynomial
open scoped Classical

namespace H4P.HL.E.T1GVN

/-! ## Nodes of a step -/

/-- `step` as a reducible abbreviation, so that `(stepS S ρ κ).s` unfolds to `S.s + 2` at
instance transparency. -/
noncomputable abbrev stepS (S : Sys) (ρ : Pol S.s) (κ : Bool) : Sys where
  s := S.s + 2
  kind := Fin.append S.kind fun _ => κ
  nodes := (A0 S ρ).map (fun n => ⟨liftP (n.pos - ρ), n.slot, false⟩) ++
    (A1 S ρ).map (fun n => ⟨shiftP 0 (n.pos - ρ), n.slot, n.act⟩) ++
    (A1 S ρ).map (fun n => ⟨shiftP 1 (n.pos - ρ), n.slot, n.act⟩)

theorem stepS_eq (S : Sys) (ρ : Pol S.s) (κ : Bool) : stepS S ρ κ = step S ρ κ := rfl

theorem mem_A0 {S : Sys} {ρ : Pol S.s} {m : Node S.s} :
    m ∈ A0 S ρ ↔ m ∈ S.nodes ∧ ZFree (m.pos - ρ) := by
  unfold A0; simp

theorem mem_A1 {S : Sys} {ρ : Pol S.s} {m : Node S.s} :
    m ∈ A1 S ρ ↔ m ∈ S.nodes ∧ ¬ ZFree (m.pos - ρ) := by
  unfold A1; simp

theorem step_nodes (S : Sys) (ρ : Pol S.s) (κ : Bool) :
    (stepS S ρ κ).nodes =
      (A0 S ρ).map (fun n => (⟨liftP (n.pos - ρ), n.slot, false⟩ : Node (S.s + 2))) ++
      (A1 S ρ).map (fun n => (⟨shiftP 0 (n.pos - ρ), n.slot, n.act⟩ : Node (S.s + 2))) ++
      (A1 S ρ).map (fun n => (⟨shiftP 1 (n.pos - ρ), n.slot, n.act⟩ : Node (S.s + 2))) := rfl

theorem mem_step_iff {S : Sys} {ρ : Pol S.s} {κ : Bool} {n : Node (S.s + 2)} :
    n ∈ (stepS S ρ κ).nodes ↔
      (∃ m ∈ S.nodes, ZFree (m.pos - ρ) ∧ n = ⟨liftP (m.pos - ρ), m.slot, false⟩) ∨
      (∃ m ∈ S.nodes, ¬ ZFree (m.pos - ρ) ∧
        ∃ t : Fin 2, n = ⟨shiftP t (m.pos - ρ), m.slot, m.act⟩) := by
  rw [step_nodes]
  simp only [List.mem_append, List.mem_map, mem_A0, mem_A1]
  constructor
  · rintro ((⟨m, ⟨hm, hz⟩, rfl⟩ | ⟨m, ⟨hm, hz⟩, rfl⟩) | ⟨m, ⟨hm, hz⟩, rfl⟩)
    · exact Or.inl ⟨m, hm, hz, rfl⟩
    · exact Or.inr ⟨m, hm, hz, 0, rfl⟩
    · exact Or.inr ⟨m, hm, hz, 1, rfl⟩
  · rintro (⟨m, hm, hz, rfl⟩ | ⟨m, hm, hz, t, rfl⟩)
    · exact Or.inl (Or.inl ⟨m, ⟨hm, hz⟩, rfl⟩)
    · fin_cases t
      · exact Or.inl (Or.inr ⟨m, ⟨hm, hz⟩, rfl⟩)
      · exact Or.inr ⟨m, ⟨hm, hz⟩, rfl⟩

/-- Filtering the nodes of a step. -/
theorem filter_step (S : Sys) (ρ : Pol S.s) (κ : Bool) (p : Node (S.s + 2) → Bool) :
    (stepS S ρ κ).nodes.filter p =
      ((A0 S ρ).filter (p ∘ fun n => (⟨liftP (n.pos - ρ), n.slot, false⟩ : Node (S.s + 2)))).map
          (fun n => (⟨liftP (n.pos - ρ), n.slot, false⟩ : Node (S.s + 2))) ++
      ((A1 S ρ).filter (p ∘ fun n => (⟨shiftP 0 (n.pos - ρ), n.slot, n.act⟩ : Node (S.s + 2)))).map
          (fun n => (⟨shiftP 0 (n.pos - ρ), n.slot, n.act⟩ : Node (S.s + 2))) ++
      ((A1 S ρ).filter (p ∘ fun n => (⟨shiftP 1 (n.pos - ρ), n.slot, n.act⟩ : Node (S.s + 2)))).map
          (fun n => (⟨shiftP 1 (n.pos - ρ), n.slot, n.act⟩ : Node (S.s + 2))) := by
  rw [step_nodes, List.filter_append, List.filter_append, List.filter_map, List.filter_map,
    List.filter_map]

theorem mem_step_shift {S : Sys} {ρ : Pol S.s} {κ : Bool} {m : Node S.s} (hm : m ∈ S.nodes)
    (hz : ¬ ZFree (m.pos - ρ)) (t : Fin 2) :
    (⟨shiftP t (m.pos - ρ), m.slot, m.act⟩ : Node (S.s + 2)) ∈ (stepS S ρ κ).nodes :=
  mem_step_iff.mpr (Or.inr ⟨m, hm, hz, t, rfl⟩)

/-- Active nodes of a step are copies of active nodes of `𝒜₁`. -/
theorem act_step {S : Sys} {ρ : Pol S.s} {κ : Bool} {n : Node (S.s + 2)}
    (hn : n ∈ (stepS S ρ κ).nodes) (ha : n.act = true) :
    ∃ m ∈ S.nodes, m.act = true ∧ ¬ ZFree (m.pos - ρ) ∧
      ∃ t : Fin 2, n = ⟨shiftP t (m.pos - ρ), m.slot, m.act⟩ := by
  rcases mem_step_iff.mp hn with ⟨m, hm, hz, rfl⟩ | ⟨m, hm, hz, t, rfl⟩
  · simp at ha
  · exact ⟨m, hm, ha, hz, t, rfl⟩

theorem step_kind (S : Sys) (ρ : Pol S.s) (κ : Bool) :
    (stepS S ρ κ).kind = Fin.append S.kind (fun _ => κ) := rfl

theorem step_kind_false {S : Sys} (ρ : Pol S.s) (h : ∀ i, S.kind i = false) :
    ∀ i, (stepS S ρ false).kind i = false := by
  intro i
  rw [step_kind]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]; exact h i
  · rw [Fin.append_right]

theorem ReachD.trans {d : ℕ} {S T U : Sys} (h1 : ReachD d S T) (h2 : ReachD d T U) :
    ReachD d S U := by
  induction h1 with
  | refl => exact h2
  | step S ρ κ T hρ _ ih => exact ReachD.step S ρ κ U hρ (ih h2)

/-! ## The `GK` invariant -/

def GKS (k : ℕ) (S : Sys) : Prop := ∀ n ∈ S.nodes, ∀ m ∈ S.nodes, GK k (n.pos - m.pos)

theorem gks_step {k : ℕ} {S : Sys} {ρ : Pol S.s} (κ : Bool) (h : ∀ m ∈ S.nodes, GK k (m.pos - ρ)) :
    GKS k (stepS S ρ κ) := by
  have hpos : ∀ n ∈ (stepS S ρ κ).nodes, GK k n.pos := by
    intro n hn
    rcases mem_step_iff.mp hn with ⟨m, hm, _, rfl⟩ | ⟨m, hm, _, t, rfl⟩
    · exact GK_liftP (h m hm)
    · exact GK_shiftP t (h m hm)
  exact fun n hn m hm => GK_sub (hpos n hn) (hpos m hm)

/-! ## The target class -/

/-- The class of `τ` is the single active node `⟨τ, j, true⟩`. -/
def Tgt (S : Sys) (τ : Pol S.s) (j : ℕ) : Prop :=
  (S.nodes.filter fun n => decide (ZFree (n.pos - τ))).Perm [⟨τ, j, true⟩]

theorem Tgt.mem {S : Sys} {τ : Pol S.s} {j : ℕ} (h : Tgt S τ j) : (⟨τ, j, true⟩ : Node S.s) ∈ S.nodes := by
  have := h.symm.subset (List.mem_singleton_self _)
  exact (List.mem_filter.mp this).1

theorem Tgt.eq {S : Sys} {τ : Pol S.s} {j : ℕ} (h : Tgt S τ j) {n : Node S.s} (hn : n ∈ S.nodes)
    (hz : ZFree (n.pos - τ)) : n = ⟨τ, j, true⟩ := by
  have : n ∈ S.nodes.filter fun n => decide (ZFree (n.pos - τ)) :=
    List.mem_filter.mpr ⟨hn, by simpa using hz⟩
  exact List.mem_singleton.mp (h.subset this)

theorem tgt_step {S : Sys} {τ ρ : Pol S.s} {j : ℕ} (κ : Bool) (hT : Tgt S τ j)
    (h2 : 2 ≤ zd (τ - ρ)) : Tgt (stepS S ρ κ) (shiftP 0 (τ - ρ)) j := by
  have hτρ : ¬ ZFree (τ - ρ) := by rw [zfree_iff]; omega
  unfold Tgt
  rw [filter_step S ρ κ (fun n => decide (ZFree (n.pos - shiftP 0 (τ - ρ))))]
  have e0 : (A0 S ρ).filter ((fun n : Node (S.s + 2) =>
      decide (ZFree (n.pos - shiftP 0 (τ - ρ)))) ∘
      fun n => (⟨liftP (n.pos - ρ), n.slot, false⟩ : Node (S.s + 2))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro n hn
    have hz : ZFree (n.pos - ρ) := (mem_A0.mp hn).2
    simp only [Function.comp_apply, decide_eq_true_eq]
    intro h
    rw [← shiftP_of_zfree 0 hz, ← map_sub, sub_sub_sub_cancel_right, zfree_shiftP_iff] at h
    have hn' : n ∈ S.nodes := List.mem_of_mem_filter hn
    have := hT.eq hn' h
    subst this
    exact hτρ hz
  have e2 : (A1 S ρ).filter ((fun n : Node (S.s + 2) =>
      decide (ZFree (n.pos - shiftP 0 (τ - ρ)))) ∘
      fun n => (⟨shiftP 1 (n.pos - ρ), n.slot, n.act⟩ : Node (S.s + 2))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro n hn
    simp only [Function.comp_apply, decide_eq_true_eq]
    intro h
    have h' := zfree_of_shift_sub 1 0 h
    rw [sub_sub_sub_cancel_right] at h'
    have hn' : n ∈ S.nodes := List.mem_of_mem_filter hn
    have := hT.eq hn' h'
    subst this
    exact not_zfree_shift_diff _ h2 h
  have e1 : (A1 S ρ).filter ((fun n : Node (S.s + 2) =>
      decide (ZFree (n.pos - shiftP 0 (τ - ρ)))) ∘
      fun n => (⟨shiftP 0 (n.pos - ρ), n.slot, n.act⟩ : Node (S.s + 2))) =
      S.nodes.filter fun n => decide (ZFree (n.pos - τ)) := by
    unfold A1
    rw [List.filter_filter]
    refine List.filter_congr fun n _ => ?_
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, Bool.decide_and]
    rw [← map_sub, sub_sub_sub_cancel_right, zfree_shiftP_iff]
    by_cases h : ZFree (n.pos - τ)
    · have : ¬ ZFree (n.pos - ρ) := by
        intro h'
        apply hτρ
        have := zfree_sub h' h
        rwa [sub_sub_sub_cancel_left] at this
      simp [h, this]
    · simp [h]
  rw [e0, e2, e1]
  simp only [List.map_nil, List.nil_append, List.append_nil]
  exact (hT.map _).trans (by simp)

/-! ## Weights and extreme references -/

/-- Leading coefficients of the active nodes at `z`-distance `i` from `ρ`. -/
def wset (S : Sys) (ρ : Pol S.s) (i : ℕ) : Set (MvPolynomial (Fin S.s) ℤ) :=
  {c | ∃ n ∈ S.nodes, n.act = true ∧ zd (n.pos - ρ) = i ∧ zl (n.pos - ρ) = c}

theorem wset_finite (S : Sys) (ρ : Pol S.s) (i : ℕ) : (wset S ρ i).Finite := by
  refine ((S.nodes.map fun n => zl (n.pos - ρ)).toFinset.finite_toSet).subset ?_
  rintro c ⟨n, hn, -, -, rfl⟩
  simp only [List.coe_toFinset, Set.mem_setOf_eq, List.mem_map]
  exact ⟨n, hn, rfl⟩

/-- The weight, top degree first. -/
noncomputable def wkey (d : ℕ) (S : Sys) (ρ : Pol S.s) : Fin (d + 1) → ℕ :=
  fun i => (wset S ρ (d - i)).ncard

/-- `ρ` is (the position of) an active node at maximal `z`-distance from `τ`. -/
def Ext (S : Sys) (τ ρ : Pol S.s) : Prop :=
  (∃ α ∈ S.nodes, α.act = true ∧ α.pos = ρ) ∧
    ∀ A ∈ S.nodes, A.act = true → zd (A.pos - τ) ≤ zd (ρ - τ)

theorem Ext.dist {S : Sys} {τ ρ : Pol S.s} (h : Ext S τ ρ) {A : Node S.s} (hA : A ∈ S.nodes)
    (ha : A.act = true) : zd (A.pos - ρ) ≤ zd (τ - ρ) := by
  have e : A.pos - ρ = (A.pos - τ) - (ρ - τ) := by ring
  rw [e]
  refine (zd_sub_le _ _).trans (max_le ?_ ?_)
  · rw [zd_sub_comm τ]; exact h.2 A hA ha
  · rw [zd_sub_comm τ]

/-- **The PET step** ([TZ18, Prop. `induct`]): the weight relative to the new extreme reference
is lexicographically smaller. -/
theorem pet_step {d j : ℕ} {S : Sys} {τ ρ : Pol S.s} (hI : Inv d S) (hT : Tgt S τ j)
    (hE : Ext S τ ρ) (h2 : 2 ≤ zd (ρ - τ)) :
    ∃ ρ' : Pol (S.s + 2), Ext (stepS S ρ false) (shiftP 0 (τ - ρ)) ρ' ∧
      toLex (wkey d (stepS S ρ false) ρ') < toLex (wkey d S ρ) := by
  set S' := stepS S ρ false
  set τ' := shiftP 0 (τ - ρ)
  obtain ⟨⟨α, hα, hαa, rfl⟩, hext⟩ := hE
  have hE : Ext S τ α.pos := ⟨⟨α, hα, hαa, rfl⟩, hext⟩
  have h2' : 2 ≤ zd (τ - α.pos) := by rw [zd_sub_comm]; exact h2
  have hτm := hT.mem
  -- the minimal distance `d*`
  set Pset : Set ℕ := {e | ∃ A ∈ S.nodes, A.act = true ∧ ¬ ZFree (A.pos - α.pos) ∧
    zd (A.pos - α.pos) = e}
  have hPne : Pset.Nonempty :=
    ⟨_, ⟨τ, j, true⟩, hτm, rfl, by show ¬ ZFree (τ - α.pos); rw [zfree_iff]; omega, rfl⟩
  have hmemP := Nat.sInf_mem hPne
  have hleP : ∀ e ∈ Pset, sInf Pset ≤ e := fun e he => Nat.sInf_le he
  generalize sInf Pset = ds at hmemP hleP
  obtain ⟨At, hAt, hAta, hAtz, hAtd⟩ := hmemP
  have hds1 : 1 ≤ ds := by
    rw [zfree_iff] at hAtz; rw [← hAtd]; omega
  have hdsd : ds ≤ d := by
    rw [← hAtd]
    refine (zd_le_totalDegree _).trans ?_
    exact totalDegree_sub_le' _ _ (hI.1 At hAt).1 (hI.1 α hα).1
  -- active nodes of `S'`
  have hactS' : ∀ N ∈ S'.nodes, N.act = true → ∃ A ∈ S.nodes, A.act = true ∧
      ¬ ZFree (A.pos - α.pos) ∧ ds ≤ zd (A.pos - α.pos) ∧ zd (A.pos - α.pos) ≤ zd τ' ∧
      zd N.pos = zd (A.pos - α.pos) ∧ zl N.pos = rename (Fin.castAdd 2) (zl (A.pos - α.pos)) := by
    intro N hN ha
    obtain ⟨A, hA, hAa, hAz, t, rfl⟩ := act_step hN ha
    refine ⟨A, hA, hAa, hAz, hleP _ ⟨A, hA, hAa, hAz, rfl⟩, ?_, (zd_shiftP t _).1,
      (zd_shiftP t _).2⟩
    rw [(zd_shiftP 0 _).1]; exact hE.dist hA hAa
  -- the candidates and the new reference
  set cand : Finset (Node (S.s + 2)) :=
    S'.nodes.toFinset.filter fun N => N.act = true ∧ zd N.pos = ds
  have hcand : (⟨shiftP 0 (At.pos - α.pos), At.slot, At.act⟩ : Node (S.s + 2)) ∈ cand := by
    simp only [cand, Finset.mem_filter, List.mem_toFinset]
    exact ⟨mem_step_shift hAt hAtz 0, hAta, by rw [(zd_shiftP 0 _).1, hAtd]⟩
  obtain ⟨αt, hαt, hmax⟩ := Finset.exists_max_image cand (fun N => zd (N.pos - τ')) ⟨_, hcand⟩
  simp only [cand, Finset.mem_filter, List.mem_toFinset] at hαt
  obtain ⟨hαtm, hαta, hαtd⟩ := hαt
  refine ⟨αt.pos, ⟨⟨αt, hαtm, hαta, rfl⟩, ?_⟩, ?_⟩
  · -- extremeness
    intro N hN ha
    obtain ⟨A, hA, hAa, hAz, hdsA, hAτ, hNd, -⟩ := hactS' N hN ha
    rcases eq_or_lt_of_le hdsA with he | hlt
    · have : N ∈ cand := by
        simp only [cand, Finset.mem_filter, List.mem_toFinset]
        exact ⟨hN, ha, by rw [hNd, he]⟩
      exact hmax N this
    · have hτ' : ds < zd τ' := lt_of_lt_of_le hlt hAτ
      rw [zd_sub_of_lt' (P := αt.pos) (Q := τ') (by rw [hαtd]; exact hτ')]
      refine (zd_sub_le _ _).trans (max_le ?_ le_rfl)
      rw [hNd]; exact hAτ
  · -- the weight decreases
    set f : MvPolynomial (Fin S.s) ℤ → MvPolynomial (Fin (S.s + 2)) ℤ :=
      fun c => rename (R := ℤ) (Fin.castAdd 2 : Fin S.s → Fin (S.s + 2)) c
    have hf : Function.Injective f := rename_injective _ (Fin.castAdd_injective _ _)
    -- distances above `d*`
    have hA : ∀ i, ds < i → wset S' αt.pos i = f '' wset S α.pos i := by
      intro i hi
      ext c
      constructor
      · rintro ⟨N, hN, ha, hNi, rfl⟩
        obtain ⟨A, hA, hAa, -, hdsA, -, hNd, hNl⟩ := hactS' N hN ha
        rcases eq_or_lt_of_le hdsA with he | hlt
        · exfalso
          have := zd_sub_le N.pos αt.pos
          rw [hNd, ← he, hαtd, max_self] at this
          omega
        · have hlt' : zd αt.pos < zd N.pos := by rw [hαtd, hNd]; exact hlt
          obtain ⟨h1, h2⟩ := zd_sub_of_lt hlt'
          refine ⟨zl (A.pos - α.pos), ⟨A, hA, hAa, ?_, rfl⟩, ?_⟩
          · rw [← hNd, ← h1]; exact hNi
          · rw [h2, hNl]
      · rintro ⟨c0, ⟨A, hA, hAa, hAi, rfl⟩, rfl⟩
        have hAz : ¬ ZFree (A.pos - α.pos) := by rw [zfree_iff]; omega
        refine ⟨⟨shiftP 0 (A.pos - α.pos), A.slot, A.act⟩, mem_step_shift hA hAz 0, hAa, ?_, ?_⟩
        · have hlt' : zd αt.pos < zd (shiftP 0 (A.pos - α.pos)) := by
            rw [hαtd, (zd_shiftP 0 _).1, hAi]; exact hi
          rw [(zd_sub_of_lt hlt').1, (zd_shiftP 0 _).1, hAi]
        · have hlt' : zd αt.pos < zd (shiftP 0 (A.pos - α.pos)) := by
            rw [hαtd, (zd_shiftP 0 _).1, hAi]; exact hi
          rw [(zd_sub_of_lt hlt').2, (zd_shiftP 0 _).2]
    -- distance `d*`
    have hmemB : zl αt.pos ∈ f '' wset S α.pos ds := by
      obtain ⟨A, hA, hAa, -, -, -, hNd, hNl⟩ := hactS' αt hαtm hαta
      exact ⟨zl (A.pos - α.pos), ⟨A, hA, hAa, by rw [← hNd, hαtd], rfl⟩, hNl.symm⟩
    have hB : wset S' αt.pos ds ⊆
        (fun c => c - zl αt.pos) '' (f '' wset S α.pos ds \ {zl αt.pos}) := by
      rintro c ⟨N, hN, ha, hNi, rfl⟩
      obtain ⟨A, hA, hAa, -, hdsA, -, hNd, hNl⟩ := hactS' N hN ha
      have hNds : zd N.pos = ds := by
        rcases eq_or_lt_of_le hdsA with he | hlt
        · rw [hNd, he]
        · exfalso
          have hlt' : zd αt.pos < zd N.pos := by rw [hαtd, hNd]; exact hlt
          rw [(zd_sub_of_lt hlt').1, hNd] at hNi
          omega
      have hne : zl N.pos ≠ zl αt.pos := by
        intro hl
        have := zd_sub_lt_of_zl (by rw [hNds, hαtd]) hl (by rw [hNds]; exact hds1)
        rw [hNi, hNds] at this
        exact lt_irrefl _ this
      refine ⟨zl N.pos, ⟨⟨zl (A.pos - α.pos), ⟨A, hA, hAa, by rw [← hNd, hNds], rfl⟩,
        hNl.symm⟩, hne⟩, ?_⟩
      exact ((zd_sub_of_zl_ne (by rw [hNds, hαtd]) hne).2).symm
    have hfin : (f '' wset S α.pos ds).Finite := (wset_finite S α.pos ds).image f
    have hlt : (wset S' αt.pos ds).ncard < (wset S α.pos ds).ncard := by
      calc (wset S' αt.pos ds).ncard
          ≤ ((fun c => c - zl αt.pos) '' (f '' wset S α.pos ds \ {zl αt.pos})).ncard :=
            Set.ncard_le_ncard hB (((hfin.diff).image _))
        _ ≤ (f '' wset S α.pos ds \ {zl αt.pos}).ncard := Set.ncard_image_le hfin.diff
        _ < (f '' wset S α.pos ds).ncard := Set.ncard_diff_singleton_lt_of_mem hmemB hfin
        _ = (wset S α.pos ds).ncard := Set.ncard_image_of_injective _ hf
    refine ⟨⟨d - ds, by omega⟩, fun i hi => ?_, ?_⟩
    · have hi' : (i : ℕ) < d - ds := hi
      show (wset S' αt.pos (d - i)).ncard = (wset S α.pos (d - i)).ncard
      rw [hA (d - i) (by omega), Set.ncard_image_of_injective _ hf]
    · show (wset S' αt.pos (d - (d - ds))).ncard < (wset S α.pos (d - (d - ds))).ncard
      rw [show d - (d - ds) = ds by omega]
      exact hlt

/-! ## The PET loop -/

/-- **PET induction**: from an extreme reference, van der Corput steps of kind `false` reach a
system in which every active node is within `z`-distance `1` of the target. -/
theorem pet_loop (d k j : ℕ) : ∀ (x : Lex (Fin (d + 1) → ℕ)) (S : Sys) (τ ρ : Pol S.s),
    toLex (wkey d S ρ) = x → Inv d S → GKS k S → (∀ i, S.kind i = false) → Tgt S τ j →
    Ext S τ ρ →
    ∃ (T : Sys) (τT : Pol T.s), ReachD d S T ∧ Inv d T ∧ GKS k T ∧ (∀ i, T.kind i = false) ∧
      Tgt T τT j ∧ (∀ A ∈ T.nodes, A.act = true → zd (A.pos - τT) ≤ 1) ∧ S.s ≤ T.s ∧
      (2 ≤ zd (ρ - τ) → S.s + 2 ≤ T.s) := by
  intro x
  induction x using WellFoundedLT.induction with
  | _ x ih =>
  intro S τ ρ hx hI hG hK hT hE
  by_cases h1 : zd (ρ - τ) ≤ 1
  · exact ⟨S, τ, ReachD.refl S, hI, hG, hK, hT, fun A hA ha => (hE.2 A hA ha).trans h1,
      le_rfl, fun h => by omega⟩
  push Not at h1
  obtain ⟨ρ', hE', hlt⟩ := pet_step (d := d) hI hT hE h1
  obtain ⟨α, hα, hαa, rfl⟩ := hE.1
  have hρd : α.pos.totalDegree ≤ d := (hI.1 α hα).1
  have hI' : Inv d (stepS S α.pos false) := inv_step S α.pos false hρd hI
  have hG' : GKS k (stepS S α.pos false) := gks_step false fun m hm => hG m hm α hα
  have hK' := step_kind_false α.pos hK
  have hT' := tgt_step false hT (by rw [zd_sub_comm]; exact h1)
  obtain ⟨T, τT, hR, hIT, hGT, hKT, hTT, hlin, hs, -⟩ :=
    ih _ (hx ▸ hlt) (stepS S α.pos false) _ ρ' rfl hI' hG' hK' hT' hE'
  refine ⟨T, τT, ReachD.step S α.pos false T hρd hR, hIT, hGT, hKT, hTT, hlin, ?_, fun _ => ?_⟩
  · have : (stepS S α.pos false).s = S.s + 2 := rfl
    omega
  · have : (stepS S α.pos false).s = S.s + 2 := rfl
    omega

end H4P.HL.E.T1GVN

#print axioms H4P.HL.E.T1GVN.pet_step
#print axioms H4P.HL.E.T1GVN.pet_loop
