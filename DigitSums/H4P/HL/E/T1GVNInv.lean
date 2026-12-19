import DigitSums.H4P.HL.E.T1GVNSys
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# T1GVN (invariants): the polynomial-system axioms are preserved by the van der Corput step

`Inv d S`: every position has degree `≤ d` and slot `≤ d`, and the positions of any two distinct
nodes have a non-constant difference ([TZ18, Def. "polynomial system", first axiom], stated for
functions: `∃ a b, (P - Q)(a) ≠ (P - Q)(b)`). `inv_step` shows it is preserved by `step S ρ κ`
for `deg ρ ≤ d`; the only input is the defining property of `𝒜₁` (positions depending on `z`).
`Reach d` are derivations with references of degree `≤ d`.
-/

open Finset MvPolynomial

namespace H4P.HL.E.T1GVN

/-- `P` is not constant (as a function on `ℤ^σ`). -/
def NCf {σ : Type*} (P : MvPolynomial σ ℤ) : Prop := ∃ a b : σ → ℤ, eval a P ≠ eval b P

theorem NCf_neg {σ : Type*} {P : MvPolynomial σ ℤ} (h : NCf P) : NCf (-P) := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨a, b, by simpa using hab⟩

theorem NCf_sub_comm {σ : Type*} {P Q : MvPolynomial σ ℤ} (h : NCf (P - Q)) : NCf (Q - P) := by
  have := NCf_neg h; rwa [neg_sub] at this

/-- The relation between nodes. -/
def NodeNC {s : ℕ} (n n' : Node s) : Prop := NCf (n.pos - n'.pos)

instance {s : ℕ} : Std.Symm (@NodeNC s) := ⟨fun _ _ h => NCf_sub_comm h⟩

/-- The system invariants. -/
def Inv (d : ℕ) (S : Sys) : Prop :=
  (∀ n ∈ S.nodes, n.pos.totalDegree ≤ d ∧ n.slot ≤ d) ∧ S.nodes.Pairwise NodeNC

/-- Derivations whose references have degree `≤ d`. -/
inductive ReachD (d : ℕ) : Sys → Sys → Prop
  | refl (S : Sys) : ReachD d S S
  | step (S : Sys) (ρ : Pol S.s) (κ : Bool) (T : Sys) :
      ρ.totalDegree ≤ d → ReachD d (step S ρ κ) T → ReachD d S T

/-! ## Functional facts -/

/-- Points for the realized variables of `step`: `z`, the old fine variables, `u`, `v`. -/
def pt2 {s : ℕ} (z : ℤ) (h : Fin s → ℤ) (u v : ℤ) : Option (Fin (s + 2)) → ℤ :=
  fun o => Option.elim o z (Fin.append h ![u, v])

theorem eval_liftP' {s : ℕ} (P : Pol s) (z : ℤ) (h : Fin s → ℤ) (u v : ℤ) :
    eval (pt2 z h u v) (liftP P) = eval (fun o => Option.elim o z h) P := by
  unfold liftP
  rw [eval_rename]
  refine congrArg (fun g => eval g P) (funext fun o => ?_)
  cases o <;> simp [pt2]

theorem eval_shiftP' {s : ℕ} (t : Fin 2) (P : Pol s) (z : ℤ) (h : Fin s → ℤ) (u v : ℤ) :
    eval (pt2 z h u v) (shiftP t P) =
      eval (fun o => Option.elim o (z + ![u, v] t) h) P := by
  unfold shiftP
  rw [eval_aeval']
  refine congrArg (fun g => eval g P) (funext fun o => ?_)
  cases o with
  | none =>
    simp only [Option.elim, eval_add, eval_X, pt2]
    congr 1
    rw [show (Fin.natAdd s t : Fin (s + 2)) = Fin.natAdd s t from rfl, Fin.append_right]
  | some i => simp [pt2]

theorem eval_zfree_update {s : ℕ} (P : Pol s) (hP : ZFree P) (z z' : ℤ) (h : Fin s → ℤ) :
    eval (fun o => Option.elim o z h) P = eval (fun o => Option.elim o z' h) P := by
  rw [eval_eq, eval_eq]
  refine sum_congr rfl fun e he => ?_
  congr 1
  refine prod_congr rfl fun o ho => ?_
  cases o with
  | none => have : e none = 0 := hP e he; simp [this]
  | some i => rfl

/-- Every point is of the form `(z, h)`. -/
theorem pt_eq {s : ℕ} (a : Option (Fin s) → ℤ) :
    a = fun o => Option.elim o (a none) (fun i => a (some i)) := by
  funext o; cases o <;> rfl

/-- A polynomial that does not depend on `z` as a function is `z`-free. -/
theorem zfree_of_eval {s : ℕ} (P : Pol s)
    (h : ∀ (z z' : ℤ) (hh : Fin s → ℤ), eval (fun o => Option.elim o z hh) P =
      eval (fun o => Option.elim o z' hh) P) : ZFree P := by
  set P1 : MvPolynomial (Fin s) ℤ := aeval (fun o : Option (Fin s) =>
    Option.elim o (0 : MvPolynomial (Fin s) ℤ) X) P
  have hP : P = rename some P1 := by
    refine MvPolynomial.funext fun a => ?_
    rw [eval_rename, eval_aeval']
    rw [pt_eq a]
    rw [h (a none) 0 (fun i => a (some i))]
    refine congrArg (fun g => eval g P) (funext fun o => ?_)
    cases o <;> simp
  intro e he
  rw [hP] at he
  rw [mem_support_iff] at he
  by_contra hne
  apply he
  refine coeff_rename_eq_zero _ _ _ fun u hu => (hne ?_).elim
  rw [← hu]
  exact Finsupp.mapDomain_notin_range _ _ (by simp)

/-- A position that depends on `z` takes two values with the fine variables fixed. -/
theorem exists_z_of_not_zfree {s : ℕ} (P : Pol s) (hP : ¬ ZFree P) :
    ∃ (z z' : ℤ) (hh : Fin s → ℤ), eval (fun o => Option.elim o z hh) P ≠
      eval (fun o => Option.elim o z' hh) P := by
  by_contra hc
  push Not at hc
  exact hP (zfree_of_eval P hc)

theorem NCf_of_points {s : ℕ} {P : Pol s} (h : NCf P) :
    ∃ (z z' : ℤ) (hh hh' : Fin s → ℤ), eval (fun o => Option.elim o z hh) P ≠
      eval (fun o => Option.elim o z' hh') P := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a none, b none, fun i => a (some i), fun i => b (some i), ?_⟩
  rwa [← pt_eq a, ← pt_eq b]

/-! ## Degrees -/

theorem totalDegree_aeval_le {σ τ : Type*} (g : σ → MvPolynomial τ ℤ) (hg : ∀ a, (g a).totalDegree ≤ 1)
    (P : MvPolynomial σ ℤ) : (aeval g P).totalDegree ≤ P.totalDegree := by
  classical
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine totalDegree_finsetSum_le fun s hs => ?_
  refine (totalDegree_mul _ _).trans ?_
  have hC : ((algebraMap ℤ (MvPolynomial τ ℤ)) (P.coeff s)).totalDegree = 0 := by
    rw [MvPolynomial.algebraMap_eq]; exact totalDegree_C _
  rw [hC, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (g i ^ s i).totalDegree ≤ ∑ i ∈ s.support, s i := by
        refine sum_le_sum fun i _ => ?_
        refine (totalDegree_pow _ _).trans ?_
        have := hg i
        nlinarith
    _ = s.sum (fun _ e => e) := by rw [Finsupp.sum]
    _ ≤ P.totalDegree := le_totalDegree hs

theorem totalDegree_shiftP_le {s : ℕ} (t : Fin 2) (P : Pol s) :
    (shiftP t P).totalDegree ≤ P.totalDegree := by
  unfold shiftP
  refine totalDegree_aeval_le _ (fun o => ?_) P
  cases o with
  | none => exact (totalDegree_add _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  | some i => exact (totalDegree_X _).le

theorem totalDegree_liftP_le {s : ℕ} (P : Pol s) : (liftP P).totalDegree ≤ P.totalDegree :=
  totalDegree_rename_le _ _

theorem totalDegree_sub_le' {σ : Type*} (P Q : MvPolynomial σ ℤ) {d : ℕ}
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) : (P - Q).totalDegree ≤ d :=
  (totalDegree_sub _ _).trans (max_le hP hQ)

/-! ## Preservation -/

theorem pairwise_A0_A1 {S : Sys} (ρ : Pol S.s) (hP : S.nodes.Pairwise NodeNC) :
    (A0 S ρ).Pairwise NodeNC ∧ (A1 S ρ).Pairwise NodeNC ∧
      ∀ a ∈ A0 S ρ, ∀ b ∈ A1 S ρ, NodeNC a b := by
  classical
  have hperm := List.filter_append_perm (fun n : Node S.s => decide (ZFree (n.pos - ρ))) S.nodes
  have h := hperm.symm.pairwise hP (fun h => NCf_sub_comm h)
  rw [List.pairwise_append] at h
  unfold A0 A1
  convert h using 2

theorem inv_step {d : ℕ} (S : Sys) (ρ : Pol S.s) (κ : Bool) (hρ : ρ.totalDegree ≤ d)
    (hI : Inv d S) : Inv d (step S ρ κ) := by
  classical
  obtain ⟨hdeg, hpw⟩ := hI
  obtain ⟨h0, h1, h01⟩ := pairwise_A0_A1 ρ hpw
  have hmem0 : ∀ n ∈ A0 S ρ, n ∈ S.nodes := fun n hn => List.mem_of_mem_filter hn
  have hmem1 : ∀ n ∈ A1 S ρ, n ∈ S.nodes := fun n hn => List.mem_of_mem_filter hn
  have hz0 : ∀ n ∈ A0 S ρ, ZFree (n.pos - ρ) := fun n hn => by
    unfold A0 at hn; simpa using (List.mem_filter.mp hn).2
  have hz1 : ∀ n ∈ A1 S ρ, ¬ ZFree (n.pos - ρ) := fun n hn => by
    unfold A1 at hn; simpa using (List.mem_filter.mp hn).2
  show (∀ n ∈ (A0 S ρ).map (fun n => (⟨liftP (n.pos - ρ), n.slot, false⟩ : Node (S.s + 2))) ++
      (A1 S ρ).map (fun n => (⟨shiftP 0 (n.pos - ρ), n.slot, n.act⟩ : Node (S.s + 2))) ++
      (A1 S ρ).map (fun n => (⟨shiftP 1 (n.pos - ρ), n.slot, n.act⟩ : Node (S.s + 2))),
        n.pos.totalDegree ≤ d ∧ n.slot ≤ d) ∧
    ((A0 S ρ).map (fun n => (⟨liftP (n.pos - ρ), n.slot, false⟩ : Node (S.s + 2))) ++
      (A1 S ρ).map (fun n => (⟨shiftP 0 (n.pos - ρ), n.slot, n.act⟩ : Node (S.s + 2))) ++
      (A1 S ρ).map (fun n => (⟨shiftP 1 (n.pos - ρ), n.slot, n.act⟩ : Node (S.s + 2)))).Pairwise
        NodeNC
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [List.mem_append, List.mem_append, List.mem_map, List.mem_map, List.mem_map] at hn
    rcases hn with (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
    · exact ⟨(totalDegree_liftP_le _).trans (totalDegree_sub_le' _ _ (hdeg m (hmem0 m hm)).1 hρ),
        (hdeg m (hmem0 m hm)).2⟩
    · exact ⟨(totalDegree_shiftP_le _ _).trans
        (totalDegree_sub_le' _ _ (hdeg m (hmem1 m hm)).1 hρ), (hdeg m (hmem1 m hm)).2⟩
    · exact ⟨(totalDegree_shiftP_le _ _).trans
        (totalDegree_sub_le' _ _ (hdeg m (hmem1 m hm)).1 hρ), (hdeg m (hmem1 m hm)).2⟩
  -- pairwise non-constancy
  -- generic transport through `liftP` / `shiftP` (same `t`)
  have hlift : ∀ m m' : Node S.s, NodeNC m m' →
      NCf (liftP (m.pos - ρ) - liftP (m'.pos - ρ)) := by
    intro m m' hmm
    obtain ⟨z, z', hh, hh', hne⟩ := NCf_of_points hmm
    refine ⟨pt2 z hh 0 0, pt2 z' hh' 0 0, ?_⟩
    rw [← map_sub, eval_liftP', eval_liftP']
    simpa using hne
  have hshift : ∀ (t : Fin 2) (m m' : Node S.s), NodeNC m m' →
      NCf (shiftP t (m.pos - ρ) - shiftP t (m'.pos - ρ)) := by
    intro t m m' hmm
    obtain ⟨z, z', hh, hh', hne⟩ := NCf_of_points hmm
    refine ⟨pt2 z hh 0 0, pt2 z' hh' 0 0, ?_⟩
    rw [← map_sub, eval_shiftP', eval_shiftP']
    fin_cases t <;> simpa using hne
  -- `lift` (an `𝒜₀` node) against `shift t` (an `𝒜₁` node)
  have hls : ∀ (t : Fin 2) (m m' : Node S.s), ZFree (m.pos - ρ) → NodeNC m m' →
      NCf (liftP (m.pos - ρ) - shiftP t (m'.pos - ρ)) := by
    intro t m m' hz hmm
    obtain ⟨z, z', hh, hh', hne⟩ := NCf_of_points hmm
    refine ⟨pt2 (z - ![0, z] t) hh 0 z, pt2 (z' - ![0, z'] t) hh' 0 z', ?_⟩
    rw [map_sub (eval _), map_sub (eval _), eval_liftP', eval_liftP', eval_shiftP', eval_shiftP']
    rw [eval_zfree_update _ hz (z - ![0, z] t) (z - ![0, z] t + ![0, z] t) hh,
      eval_zfree_update _ hz (z' - ![0, z'] t) (z' - ![0, z'] t + ![0, z'] t) hh']
    have e1 : z - ![0, z] t + ![(0 : ℤ), z] t = z := by ring
    have e2 : z' - ![0, z'] t + ![(0 : ℤ), z'] t = z' := by ring
    have e3 : ![(0 : ℤ), z] t = ![(0 : ℤ), z] t := rfl
    simp only [e1, e2]
    have hne' : eval (fun o => Option.elim o z hh) (m.pos - ρ) -
        eval (fun o => Option.elim o z hh) (m'.pos - ρ) ≠
        eval (fun o => Option.elim o z' hh') (m.pos - ρ) -
        eval (fun o => Option.elim o z' hh') (m'.pos - ρ) := by
      simpa [map_sub] using hne
    fin_cases t
    · simpa using hne'
    · simpa using hne'
  -- copy `0` against copy `1`
  have h01' : ∀ m m' : Node S.s, (m = m' ∧ ¬ ZFree (m.pos - ρ)) ∨ NodeNC m m' →
      NCf (shiftP 0 (m.pos - ρ) - shiftP 1 (m'.pos - ρ)) := by
    intro m m' hc
    rcases hc with ⟨rfl, hz⟩ | hmm
    · obtain ⟨z, z', hh, hne⟩ := exists_z_of_not_zfree _ hz
      refine ⟨pt2 0 hh z z', pt2 0 hh 0 0, ?_⟩
      rw [map_sub (eval _), map_sub (eval _), eval_shiftP', eval_shiftP', eval_shiftP',
        eval_shiftP']
      intro h; apply hne
      simp only [map_sub] at h ⊢
      simp at h
      linarith
    · obtain ⟨z, z', hh, hh', hne⟩ := NCf_of_points hmm
      refine ⟨pt2 z hh 0 0, pt2 z' hh' 0 0, ?_⟩
      rw [map_sub (eval _), map_sub (eval _), eval_shiftP', eval_shiftP', eval_shiftP',
        eval_shiftP']
      intro h; apply hne
      simp only [map_sub] at h ⊢
      simp at h
      linarith
  have hpw1 : ∀ a ∈ A1 S ρ, ∀ b ∈ A1 S ρ, a ≠ b → NodeNC a b :=
    fun a ha b hb hab => List.Pairwise.forall h1 ha hb hab
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.pairwise_map]; exact h0.imp fun hmm => hlift _ _ hmm
  · rw [List.pairwise_map]; exact h1.imp fun hmm => hshift 0 _ _ hmm
  · intro a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨m, hm, rfl⟩ := ha; obtain ⟨m', hm', rfl⟩ := hb
    exact hls 0 m m' (hz0 m hm) (h01 m hm m' hm')
  · rw [List.pairwise_map]; exact h1.imp fun hmm => hshift 1 _ _ hmm
  · intro a ha b hb
    simp only [List.mem_append, List.mem_map] at ha hb
    obtain ⟨m', hm', rfl⟩ := hb
    rcases ha with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · exact hls 1 m m' (hz0 m hm) (h01 m hm m' hm')
    · show NCf (shiftP 0 (m.pos - ρ) - shiftP 1 (m'.pos - ρ))
      by_cases hmm : m = m'
      · exact h01' m m' (Or.inl ⟨hmm, hz1 m hm⟩)
      · exact h01' m m' (Or.inr (hpw1 m hm m' hm' hmm))

theorem inv_reach {d : ℕ} {S T : Sys} (h : ReachD d S T) (hI : Inv d S) : Inv d T := by
  induction h with
  | refl S => exact hI
  | step S ρ κ T hρ _ ih => exact ih (inv_step S ρ κ hρ hI)

end H4P.HL.E.T1GVN

#print axioms H4P.HL.E.T1GVN.inv_step
