import DigitSums.H4P.HL.E.T1GVNPel

/-!
# T1GVN (box shape): the terminal functional is an averaged box norm

If the active nodes of the terminal system are the `2^D` vertices
`β + ∑_i P_i(h_dir) · h_{ω_i ? v_i : u_i}` (slot `j`), with the fine variables split into
direction variables (kind `false`, range `[1, M]`) and the box variables `u_i, v_i` (kind `true`,
range `[-M, M]`), then
`Q_term = E_{h ∈ [M]^{s₁}} ‖g_j‖^{2^D}_{□(P(Wh)[-M,M])}` (`Qterm_eq_box`).
-/

open Finset MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R9
open H4P.HL.E.R9f.CFZBox H4P.HL.E.T1Dens

namespace H4P.HL.E.T1GVN

/-! ## Reindexing averages over boxes -/

theorem avg_pi_equiv {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (e : σ ≃ τ) (A : τ → Finset ℤ) (F : (τ → ℤ) → ℝ) :
    avg (Fintype.piFinset A) F =
      avg (Fintype.piFinset fun s => A (e s)) (fun h' => F fun t => h' (e.symm t)) := by
  unfold avg
  have hbij : ∀ Ψ : (τ → ℤ) → ℝ, ∑ h ∈ Fintype.piFinset A, Ψ h =
      ∑ h' ∈ Fintype.piFinset (fun s => A (e s)), Ψ (fun t => h' (e.symm t)) := by
    intro Ψ
    refine sum_nbij' (fun h s => h (e s)) (fun h' t => h' (e.symm t)) ?_ ?_ ?_ ?_ ?_
    · intro h hh; simp only [Fintype.mem_piFinset] at hh ⊢; intro s; exact hh _
    · intro h' hh; simp only [Fintype.mem_piFinset] at hh ⊢; intro t
      have := hh (e.symm t); simpa using this
    · intro h _; funext t; simp
    · intro h' _; funext s; simp
    · intro h _; congr 1; funext t; simp
  have hcard := hbij (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hcard
  rw [hcard, hbij]

theorem avg_pi_sum {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (A : σ ⊕ τ → Finset ℤ) (F : (σ ⊕ τ → ℤ) → ℝ) :
    avg (Fintype.piFinset A) F =
      avg (Fintype.piFinset fun s => A (Sum.inl s)) (fun a =>
        avg (Fintype.piFinset fun t => A (Sum.inr t)) (fun b => F (Sum.elim a b))) := by
  refine Eq.trans ?_ (avg_product _ _ (fun p => F (Sum.elim p.1 p.2)))
  unfold avg
  have hbij : ∀ Ψ : (σ ⊕ τ → ℤ) → ℝ, ∑ h ∈ Fintype.piFinset A, Ψ h =
      ∑ p ∈ Fintype.piFinset (fun s => A (Sum.inl s)) ×ˢ Fintype.piFinset (fun t => A (Sum.inr t)),
        Ψ (Sum.elim p.1 p.2) := by
    intro Ψ
    refine sum_nbij' (fun h => (fun s => h (Sum.inl s), fun t => h (Sum.inr t)))
      (fun p => Sum.elim p.1 p.2) ?_ ?_ ?_ ?_ ?_
    · intro h hh; simp only [Fintype.mem_piFinset, mem_product] at hh ⊢
      exact ⟨fun s => hh _, fun t => hh _⟩
    · intro p hp; simp only [Fintype.mem_piFinset, mem_product] at hp ⊢
      rintro (s | t)
      · exact hp.1 s
      · exact hp.2 t
    · intro h _; funext x; cases x <;> rfl
    · intro p _; rfl
    · intro h _; congr 1; funext x; cases x <;> rfl
  have hcard := hbij (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hcard
  rw [hcard, hbij]

theorem avg_pi_pair {D : ℕ} (S : Finset ℤ) (F : (Fin D ⊕ Fin D → ℤ) → ℝ) :
    avg (Fintype.piFinset fun _ : Fin D ⊕ Fin D => S) F =
      avg (Fintype.piFinset fun _ : Fin D => S ×ˢ S)
        (fun p => F (Sum.elim (fun i => (p i).1) (fun i => (p i).2))) := by
  unfold avg
  have hbij : ∀ Ψ : (Fin D ⊕ Fin D → ℤ) → ℝ, ∑ h ∈ Fintype.piFinset (fun _ : Fin D ⊕ Fin D => S), Ψ h =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin D => S ×ˢ S),
        Ψ (Sum.elim (fun i => (p i).1) (fun i => (p i).2)) := by
    intro Ψ
    refine sum_nbij' (fun h i => (h (Sum.inl i), h (Sum.inr i)))
      (fun p => Sum.elim (fun i => (p i).1) (fun i => (p i).2)) ?_ ?_ ?_ ?_ ?_
    · intro h hh; simp only [Fintype.mem_piFinset, mem_product] at hh ⊢
      exact fun i => ⟨hh _, hh _⟩
    · intro p hp; simp only [Fintype.mem_piFinset, mem_product] at hp ⊢
      rintro (i | i)
      · exact (hp i).1
      · exact (hp i).2
    · intro h _; funext x; cases x <;> rfl
    · intro p _; rfl
    · intro h _; congr 1; funext x; cases x <;> rfl
  have hcard := hbij (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hcard
  rw [hcard, hbij]

/-! ## The box shape of a terminal system -/

/-- The vertex nodes `β + ∑_i P_i · X_{ω_i ? v_i : u_i}` at slot `j`. -/
noncomputable def vtx {s s1 D : ℕ} (emb : Fin s1 → Fin s) (u v : Fin D → Fin s) (β : Pol s)
    (P : Fin D → MvPolynomial (Fin s1) ℤ) (j : ℕ) (ω : Fin D → Bool) : Node s :=
  ⟨β + ∑ i, rename (fun l => some (emb l)) (P i) * X (some (if ω i then v i else u i)), j, true⟩

/-- **The box shape**: the fine variables are `s₁` direction variables (kind `false`) and `D`
pairs of box variables (kind `true`), and the active nodes are the `2^D` vertices. -/
def BoxShape (T : Sys) (β : Pol T.s) (j s1 D : ℕ) (P : Fin D → MvPolynomial (Fin s1) ℤ) : Prop :=
  ∃ (emb : Fin s1 → Fin T.s) (u v : Fin D → Fin T.s),
    Function.Bijective (Sum.elim emb (Sum.elim u v)) ∧
    (∀ l, T.kind (emb l) = false) ∧ (∀ i, T.kind (u i) = true) ∧ (∀ i, T.kind (v i) = true) ∧
    (T.nodes.filter (fun n => n.act)).Perm
      ((univ : Finset (Fin D → Bool)).toList.map (vtx emb u v β P j))

/-- The realized box steps `P_i(W h)`. -/
noncomputable def aW {s1 D : ℕ} (W : ℕ) (P : Fin D → MvPolynomial (Fin s1) ℤ) (hd : Fin s1 → ℤ) :
    Fin D → ℤ := fun i => eval (fun l => (W : ℤ) * hd l) (P i)

theorem rpos_vtx {N : ℕ} [NeZero N] {s s1 D : ℕ} (W r : ℕ)
    (hWu : (W : ZMod N) * (W : ZMod N)⁻¹ = 1) (emb : Fin s1 → Fin s) (u v : Fin D → Fin s)
    (β : Pol s) (P : Fin D → MvPolynomial (Fin s1) ℤ) (j : ℕ) (ω : Fin D → Bool)
    (h : Fin s → ℤ) :
    rpos N W r ((vtx emb u v β P j ω).pos - β) j 0 h =
      (((∑ i, aW W P (fun l => h (emb l)) i * h (if ω i then v i else u i) : ℤ)) : ZMod N) -
        (W : ZMod N)⁻¹ * (r : ZMod N) ^ j := by
  unfold rpos vtx
  simp only [add_sub_cancel_left]
  have e : eval (ptv W r 0 h) (∑ i, rename (fun l => some (emb l)) (P i) *
      X (some (if ω i then v i else u i)) : Pol s) =
      (W : ℤ) * ∑ i, aW W P (fun l => h (emb l)) i * h (if ω i then v i else u i) := by
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, eval_X, eval_rename]
    simp only [ptv, Option.elim, aW, Function.comp_def]
    ring
  rw [e]
  push_cast
  rw [mul_sub, ← mul_assoc, mul_comm ((W : ZMod N)⁻¹), hWu, one_mul]

/-- **The terminal functional is an averaged box norm.** -/
theorem Qterm_eq_box (κ : ℝ) (d : ℕ) (w : ℝ → ℕ) (T : Sys) (β : Pol T.s) (j s1 D : ℕ)
    (P : Fin D → MvPolynomial (Fin s1) ℤ) (hD : 1 ≤ D) (hB : BoxShape T β j s1 D P)
    (hact : ∀ n ∈ T.nodes, n.act = true ↔ ZFree (n.pos - β))
    (X : ℝ) (H b r : ℕ) (hWu : (WP w X : ZMod (NtP d w X H)) * (WP w X : ZMod (NtP d w X H))⁻¹ = 1)
    (f : ℕ → ZMod (NtP d w X H) → ℝ) :
    Qterm κ d w T β X H b r f =
      avg (Fintype.piFinset fun _ : Fin s1 => Icc (1 : ℤ) (MP κ w X H)) (fun hd =>
        boxPow (aW (WP w X) P hd) (T1Core.SOf D (MP κ w X H)) (f j)) := by
  classical
  obtain ⟨emb, u, v, hbij, hke, hku, hkv, hperm⟩ := hB
  -- the active list
  have hA0 : A0 T β = T.nodes.filter (fun n => n.act) := by
    unfold A0
    refine List.filter_congr fun n hn => ?_
    have := hact n hn
    by_cases h : ZFree (n.pos - β)
    · simp [h, this.mpr h]
    · have h' : n.act = false := by
        cases hn' : n.act
        · rfl
        · exact absurd (this.mp hn') h
      simp [h, h']
  -- the integrand
  have hprod : ∀ (h : Fin T.s → ℤ) (x : ZMod (NtP d w X H)),
      ((A0 T β).map fun n => f n.slot (x + rpos (NtP d w X H) (WP w X) r (n.pos - β) n.slot 0 h)).prod =
      ∏ ω : Fin D → Bool, f j (x - (WP w X : ZMod (NtP d w X H))⁻¹ * (r : ZMod (NtP d w X H)) ^ j +
        (((∑ i, aW (WP w X) P (fun l => h (emb l)) i * h (if ω i then v i else u i) : ℤ)) : ZMod (NtP d w X H))) := by
    intro h x
    rw [hA0, (hperm.map _).prod_eq, List.map_map, prod_map_toList]
    refine prod_congr rfl fun ω _ => ?_
    simp only [Function.comp]
    rw [show (vtx emb u v β P j ω).slot = j from rfl, rpos_vtx (WP w X) r hWu]
    congr 1; ring
  -- reindex the fine variables
  let e : Fin s1 ⊕ (Fin D ⊕ Fin D) ≃ Fin T.s := Equiv.ofBijective _ hbij
  have he1 : ∀ l, e.symm (emb l) = Sum.inl l := fun l => e.symm_apply_eq.mpr rfl
  have he2 : ∀ i, e.symm (u i) = Sum.inr (Sum.inl i) := fun i => e.symm_apply_eq.mpr rfl
  have he3 : ∀ i, e.symm (v i) = Sum.inr (Sum.inr i) := fun i => e.symm_apply_eq.mpr rfl
  have hpos : 0 ≤ avg (Fintype.piFinset fun _ : Fin s1 => Icc (1 : ℤ) (MP κ w X H)) (fun hd =>
      boxPow (aW (WP w X) P hd) (T1Core.SOf D (MP κ w X H)) (f j)) :=
    avg_nonneg fun hd _ => boxPow_nonneg hD _ _ _
  unfold Qterm
  rw [← abs_of_nonneg hpos]
  refine congrArg abs ?_
  have hsh : ∀ h : Fin T.s → ℤ, avg univ (fun x : ZMod (NtP d w X H) => ∏ ω : Fin D → Bool,
      f j (x - (WP w X : ZMod (NtP d w X H))⁻¹ * (r : ZMod (NtP d w X H)) ^ j +
        (((∑ i, aW (WP w X) P (fun l => h (emb l)) i * h (if ω i then v i else u i) : ℤ)) :
          ZMod (NtP d w X H)))) =
      avg univ (fun x : ZMod (NtP d w X H) => ∏ ω : Fin D → Bool, f j (x +
        (((∑ i, aW (WP w X) P (fun l => h (emb l)) i * h (if ω i then v i else u i) : ℤ)) :
          ZMod (NtP d w X H)))) := by
    intro h
    rw [← avg_univ_shift _ ((WP w X : ZMod (NtP d w X H))⁻¹ * (r : ZMod (NtP d w X H)) ^ j)]
    refine avg_congr' fun x _ => prod_congr rfl fun ω _ => ?_
    rw [add_sub_cancel_right]
  simp only [hprod, hsh]
  unfold fbox
  rw [avg_pi_equiv e, avg_pi_sum]
  have hS1 : (Fintype.piFinset fun s : Fin s1 => krange (MP κ w X H) (T.kind (e (Sum.inl s)))) =
      Fintype.piFinset fun _ : Fin s1 => Icc (1 : ℤ) (MP κ w X H) := by
    congr 1; funext l
    show krange _ (T.kind (emb l)) = _
    rw [hke]; rfl
  have hS : (Fintype.piFinset fun t : Fin D ⊕ Fin D => krange (MP κ w X H) (T.kind (e (Sum.inr t)))) =
      Fintype.piFinset fun _ : Fin D ⊕ Fin D => Icc (-((MP κ w X H) : ℤ)) (MP κ w X H) := by
    congr 1; funext t
    rcases t with i | i
    · show krange _ (T.kind (u i)) = _; rw [hku]; rfl
    · show krange _ (T.kind (v i)) = _; rw [hkv]; rfl
  rw [hS1, hS]
  refine avg_congr' fun hd hhd => ?_
  rw [avg_pi_pair]
  unfold boxPow boxInner
  rw [avg_comm]
  refine avg_congr' fun x _ => avg_congr' fun p _ => ?_
  refine prod_congr rfl fun ω _ => ?_
  show f j _ = f j _
  unfold boxPt
  refine congrArg (fun t : ℤ => f j (x + (t : ZMod (NtP d w X H)))) ?_
  refine sum_congr rfl fun i _ => ?_
  simp only [he1, Sum.elim_inl]
  split_ifs with hω
  · simp only [he3, Sum.elim_inr]
  · simp only [he2, Sum.elim_inr, Sum.elim_inl]

end H4P.HL.E.T1GVN

#print axioms H4P.HL.E.T1GVN.Qterm_eq_box
