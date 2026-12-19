import DigitSums.H4P.HL.E.T1GVNEv
import DigitSums.H4P.HL.E.T1GVNInv

/-!
# T1GVN (step): the van der Corput step at the level of eventual bounds

`SysBound Q S` : there are `K, c > 0` with, for every `ε > 0`, for all large `X` uniformly in the
data, `|Λ(S)| ≤ K Q^c + ε` for every `f` with `|f_i| ≤ C(μ_i + 1)` (the inactive functions being
`C(μ_i + 1)`). `sysBound_step` : `Inv d S → SysBound Q (step S ρ κ) c → SysBound Q S (c/2)`, with the
majorant averages `B₁`, `B₂(T₁)`, `B₂(T₂)` of `lam_step` bounded by `formsZ_ev`.
-/

open Finset Filter MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R9
open H4P.HL.E.R9f.CFZBox H4P.HL.E.T1Dens

namespace H4P.HL.E.T1GVN

/-! ## Ranges and boxes -/

def kc (κ : Bool) : Fin 5 := if κ then 2 else 1

theorem krange_eq (M0 M : ℕ) (κ : Bool) : krange M κ = rangeC M0 M (kc κ) := by
  unfold krange kc; cases κ
  · simp [rangeC_1]
  · simp [rangeC_2]

theorem fbox_eq {s : ℕ} (kind : Fin s → Bool) (M0 M : ℕ) :
    fbox kind M = Fintype.piFinset fun i => rangeC M0 M (kc (kind i)) := by
  unfold fbox; congr 1; funext i; exact krange_eq M0 M _

/-- Splitting off the coordinate `none`. -/
theorem avg_pi_option {τ : Type*} [Fintype τ] [DecidableEq τ] (A : Option τ → Finset ℤ)
    (G : (Option τ → ℤ) → ℝ) :
    avg (Fintype.piFinset A) G =
      avg (A none ×ˢ Fintype.piFinset fun i => A (some i))
        (fun p => G fun o => Option.elim o p.1 p.2) := by
  unfold avg
  have hbij : ∀ Ψ : (Option τ → ℤ) → ℝ, ∑ v ∈ Fintype.piFinset A, Ψ v =
      ∑ p ∈ A none ×ˢ Fintype.piFinset (fun i => A (some i)),
        Ψ (fun o => Option.elim o p.1 p.2) := by
    intro Ψ
    refine Finset.sum_nbij' (fun v => (v none, fun i => v (some i)))
      (fun p o => Option.elim o p.1 p.2) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      rw [Fintype.mem_piFinset] at hv
      simp only [mem_product, Fintype.mem_piFinset]
      exact ⟨hv none, fun i => hv (some i)⟩
    · intro p hp
      simp only [mem_product, Fintype.mem_piFinset] at hp
      simp only [Fintype.mem_piFinset]
      rintro (_ | i)
      · exact hp.1
      · exact hp.2 i
    · intro v _; funext o; cases o <;> rfl
    · intro p _; rfl
    · intro v _
      congr 1; funext o; cases o <;> rfl
  have hcard := hbij (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hcard
  rw [hcard, hbij]

theorem avg_opt_const {τ : Type*} [Fintype τ] [DecidableEq τ] (A : Option τ → Finset ℤ)
    (hA : (A none).Nonempty) (F : (τ → ℤ) → ℝ) (G : (Option τ → ℤ) → ℝ)
    (hG : ∀ m h, G (fun o => Option.elim o m h) = F h) :
    avg (Fintype.piFinset A) G = avg (Fintype.piFinset fun i => A (some i)) F := by
  rw [avg_pi_option, avg_product]
  simp only [hG]
  exact avg_const hA _

theorem kappa_le_one {K : KappaData} {κ : ℝ} (hadm : K.Admissible κ) : κ ≤ 1 :=
  hadm.le_Lmax.trans (inv_le_one_of_one_le₀ (by
    have := K.Lmax_pos; have : (3 : ℝ) ≤ K.Lmax := by exact_mod_cast K.Lmax_ge.2.2.2.2
    linarith))

theorem realize_isNone {s : ℕ} (W r : ℕ) (v : Option (Fin s) → ℤ) :
    realize (fun o : Option (Fin s) => o.isNone) W r v = ptv W r (v none) (fun i => v (some i)) := by
  funext o; cases o <;> simp [realize, ptv]

theorem list_prod_fin {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).prod = ∏ i : Fin l.length, f (l.get i) := by
  simp only [List.get_eq_getElem]; exact (Fin.prod_univ_fun_getElem l f).symm

theorem prod_C_mul {ι : Type*} (T : Finset ι) (C : ℝ) (g : ι → ℝ) :
    ∏ i ∈ T, C * g i = C ^ #T * ∏ i ∈ T, g i := by
  rw [prod_mul_distrib, prod_const]


/-! ## Two copies of `z` -/

/-- `none ↦ z'`, `some none ↦ z`, `some (some i) ↦ h_i`. -/
def ptO {s : ℕ} (z' z : ℤ) (h : Fin s → ℤ) : Option (Option (Fin s)) → ℤ :=
  fun o => Option.elim o z' (fun o' => Option.elim o' z h)

def e2 {s : ℕ} : Option (Fin s) → Option (Option (Fin s)) :=
  fun o => Option.elim o none (fun i => some (some i))

/-- The copy at `z` (`false`) or at `z'` (`true`). -/
noncomputable def ren {s : ℕ} (c : Bool) (P : Pol s) : MvPolynomial (Option (Option (Fin s))) ℤ :=
  if c then rename e2 P else rename some P

theorem eval_ren {s : ℕ} (c : Bool) (P : Pol s) (z' z : ℤ) (h : Fin s → ℤ) :
    eval (ptO z' z h) (ren c P) = eval (fun o => Option.elim o (if c then z' else z) h) P := by
  unfold ren; split_ifs with hc <;> rw [eval_rename] <;>
    exact congrArg (fun g => eval g P) (funext fun o => by cases o <;> simp [ptO, e2, hc])

theorem nc_ren_diag {s : ℕ} (c c' : Bool) (P Q : Pol s) (h : NCf (P - Q)) :
    NCf (ren c P - ren c' Q) := by
  obtain ⟨z, z', hh, hh', hne⟩ := NCf_of_points h
  refine ⟨ptO z z hh, ptO z' z' hh', ?_⟩
  rw [map_sub (eval _), map_sub (eval _), eval_ren, eval_ren, eval_ren, eval_ren]
  simp only [ite_self]
  simpa [map_sub] using hne

theorem nc_ren_same {s : ℕ} (P : Pol s) (hP : ¬ ZFree P) : NCf (ren false P - ren true P) := by
  obtain ⟨z, z', hh, hne⟩ := exists_z_of_not_zfree P hP
  refine ⟨ptO z' z hh, ptO 0 0 hh, ?_⟩
  rw [map_sub (eval _), map_sub (eval _), eval_ren, eval_ren, eval_ren, eval_ren]
  simp only [Bool.false_eq_true, ↓reduceIte, sub_self]
  exact sub_ne_zero.mpr hne

theorem avg_piOpt2 {s : ℕ} (A : Option (Option (Fin s)) → Finset ℤ)
    (G : (Option (Option (Fin s)) → ℤ) → ℝ) :
    avg (Fintype.piFinset A) G = avg (A none) (fun m' => avg (A (some none)) (fun m =>
      avg (Fintype.piFinset fun i => A (some (some i))) (fun h => G (ptO m' m h)))) := by
  rw [avg_pi_option, avg_product]
  refine avg_congr' fun m' _ => ?_
  rw [avg_pi_option (fun o => A (some o)), avg_product]
  rfl

theorem realize_ptO {s : ℕ} (W r : ℕ) (v : Option (Option (Fin s)) → ℤ) (c : Bool) (P : Pol s) :
    eval (realize (fun o : Option (Option (Fin s)) => Option.elim o true (fun o' => o'.isNone)) W r v)
      (ren c P) = eval (ptv W r (if c then v none else v (some none))
        (fun i => v (some (some i)))) P := by
  unfold ren; split_ifs with hc <;> rw [eval_rename] <;>
    exact congrArg (fun g => eval g P) (funext fun o => by cases o <;> simp [realize, ptv, e2, hc])

/-! ## The system bound -/

/-- The inactive functions `C (μ_i + 1)`. -/
noncomputable def Gmaj (χ : ℝ → ℝ) (κ : ℝ) (d : ℕ) (w : ℝ → ℕ) (C : ℝ) (X : ℝ) (H b r : ℕ)
    (y u : ℤ) : ℕ → ZMod (NtP d w X H) → ℝ :=
  fun i z => C * (muP' χ κ d w X H b r y u i z + 1)

/-- **The eventual GVN bound for a system**, with box functional `Q`, exponent `c` and constant
`Kb` (both independent of `w`). -/
def SysBound (χ : ℝ → ℝ) (κ : ℝ) (d : ℕ) (η : ℝ) (w : ℝ → ℕ) (C : ℝ)
    (Q : ∀ (X : ℝ) (H b r : ℕ), (ℕ → ZMod (NtP d w X H) → ℝ) → ℝ) (S : Sys) (c Kb : ℝ) : Prop :=
  0 ≤ Kb ∧ ∀ ε : ℝ, 0 < ε → EvP d η w fun X H b r y u =>
    ∀ f : ℕ → ZMod (NtP d w X H) → ℝ,
      (∀ i z, |f i z| ≤ Gmaj χ κ d w C X H b r y u i z) →
      |lam (NtP d w X H) (WP w X) r (M0P w X H) (MP κ w X H) f (Gmaj χ κ d w C X H b r y u) S| ≤
        Kb * Q X H b r f ^ c + ε

theorem muP'_nonneg (χ : ℝ → ℝ) (κ : ℝ) (d : ℕ) (w : ℝ → ℕ) (X : ℝ) (H b r : ℕ) (y u : ℤ)
    (j : ℕ) (hR : 1 ≤ Rpar κ (w X) H) (z : ZMod (NtP d w X H)) : 0 ≤ muP' χ κ d w X H b r y u j z := by
  unfold muP' mT
  have := muP_ge χ (w X) (Rpar κ (w X) H) hR (bJ b r j) y (u + wrapN (NtP d w X H) ((z.val : ℕ) : ℤ))
  linarith

/-! ## `B₁` and `B₂` from the forms condition -/

section Glue

variable (χ : ℝ → ℝ) (hχ : ChiAdm χ) (d : ℕ) (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η) (K : KappaData)
  (κ : ℝ) (hadm : K.Admissible κ) (w : ℝ → ℕ) (hW : T1Core.WOK w) (C : ℝ) (hC : 1 ≤ C)

include hχ hd hη hadm hW hC in
/-- **`B₁` is bounded** (eventually): `B₁ ≤ 2 (2C)^{|𝒜₀|}`. -/
theorem bnd1_ev (S : Sys) (ρ : Pol S.s) (hρ : ρ.totalDegree ≤ d) (hI : Inv d S)
    (hL : (S.nodes.length : ℝ) ≤ K.Lmax) :
    EvP d η w fun X H b r y u =>
      bnd1 (fbox S.kind (MP κ w X H)) (hw0 (WP w X) r (Gmaj χ κ d w C X H b r y u) S ρ) ≤
        2 * (2 * C) ^ (A0 S ρ).length := by
  classical
  obtain ⟨hdeg, hpw⟩ := hI
  obtain ⟨h0, -, -⟩ := pairwise_A0_A1 ρ hpw
  set a := (A0 S ρ).length
  set Z : Fin a → Pol S.s := fun i => ((A0 S ρ).get i).pos - ρ
  set jj : Fin a → ℕ := fun i => ((A0 S ρ).get i).slot
  have hmem : ∀ i, (A0 S ρ).get i ∈ S.nodes := fun i => List.mem_of_mem_filter (List.get_mem _ _)
  have hz : ∀ i, ZFree (Z i) := fun i => by
    have hm := List.get_mem (A0 S ρ) i
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  have hnd : (A0 S ρ).Nodup := h0.imp fun {x y} hxy => fun hxy' => by
    subst hxy'; obtain ⟨p, q, hpq⟩ := hxy; simp at hpq
  have key := formsZ_ev χ hχ d hd η hη K κ hadm w hW (fun o : Option (Fin S.s) => o.isNone)
    (fun o => Option.elim o 0 (fun i => kc (S.kind i))) Z jj (fun i => (hdeg _ (hmem i)).2)
    (fun i => totalDegree_sub_le' _ _ (hdeg _ (hmem i)).1 hρ)
    (fun i i' hii' => by
      have hne : (A0 S ρ).get i ≠ (A0 S ρ).get i' := fun h => hii' (hnd.get_inj_iff.mp h)
      have := List.Pairwise.forall h0 (List.get_mem _ _) (List.get_mem _ _) hne
      have e : Z i - Z i' = ((A0 S ρ).get i).pos - ((A0 S ρ).get i').pos :=
        sub_sub_sub_cancel_right _ _ _
      rw [e]; exact this)
    (by
      simp only [Fintype.card_fin]
      have : (a : ℝ) ≤ S.nodes.length := by exact_mod_cast (List.filter_sublist).length_le
      linarith) 1 one_pos
  refine (key.and (EvP.of_evU (sizeFacts_ev κ hadm.pos (kappa_le_one hadm) d (by omega) η hη
    w hW.1 hW.2.1))).mono ?_
  intro X H b r y u ⟨hk, hSz⟩
  obtain ⟨-, hN1, -, hHrM, hHr1, -⟩ := hSz
  set Nt := NtP d w X H
  set M0 := M0P w X H
  set M := MP κ w X H
  have hM0 : 1 ≤ M0 := by
    have hN : Ns d (w X) H = primorial (w X) ^ (d - 1) * (2 * Hp (w X) H) ^ d := rfl
    rcases Nat.eq_zero_or_pos M0 with h | h
    · exfalso
      have h' : 2 * Hp (w X) H = 0 := h
      rw [hN, h', zero_pow (by omega), mul_zero] at hN1
      omega
    · exact h
  have hk' := avg2_prod_add_one (univ : Finset (ZMod Nt))
    (Fintype.piFinset fun o => rangeC M0 M (Option.elim o 0 (fun i => kc (S.kind i))))
    (fun x v i => muP' χ κ d w X H b r y u (jj i)
      (x + rposZ Nt (WP w X) r (fun o : Option (Fin S.s) => o.isNone) (Z i) (jj i) v))
    univ (fun T _ => hk T)
  have heq : bnd1 (fbox S.kind M) (hw0 (WP w X) r (Gmaj χ κ d w C X H b r y u) S ρ) =
      C ^ a * avg univ (fun x : ZMod Nt =>
        avg (Fintype.piFinset fun o => rangeC M0 M (Option.elim o 0 (fun i => kc (S.kind i))))
          (fun v => ∏ i ∈ (univ : Finset (Fin a)), (muP' χ κ d w X H b r y u (jj i)
            (x + rposZ Nt (WP w X) r (fun o : Option (Fin S.s) => o.isNone) (Z i) (jj i) v) + 1))) := by
    unfold bnd1
    rw [avg_comm, ← avg_const_mul]
    refine avg_congr' fun x _ => ?_
    rw [← avg_const_mul]
    symm
    rw [fbox_eq S.kind M0 M]
    refine avg_opt_const _ ⟨1, by simp [rangeC_0]; omega⟩ _ _ fun m h => ?_
    unfold hw0
    rw [list_prod_fin]
    simp only [Gmaj]
    rw [prod_C_mul, card_univ, Fintype.card_fin]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    congr 2
    unfold rposZ rpos
    rw [realize_isNone]
    simp only [Option.elim]
    rw [eval_ptv_zfree _ _ _ (hz i) m 0]
  rw [heq]
  have hle : avg univ (fun x : ZMod Nt =>
        avg (Fintype.piFinset fun o => rangeC M0 M (Option.elim o 0 (fun i => kc (S.kind i))))
          (fun v => ∏ i ∈ (univ : Finset (Fin a)), (muP' χ κ d w X H b r y u (jj i)
            (x + rposZ Nt (WP w X) r (fun o : Option (Fin S.s) => o.isNone) (Z i) (jj i) v) + 1))) ≤
      2 * 2 ^ a := by
    have := (abs_le.mp hk').2
    rw [card_univ, Fintype.card_fin] at this
    linarith
  have hC0 : 0 ≤ C ^ a := by positivity
  calc C ^ a * _ ≤ C ^ a * (2 * 2 ^ a) := mul_le_mul_of_nonneg_left hle hC0
    _ = 2 * (2 * C) ^ a := by rw [mul_pow]; ring


include hχ hd hη hadm hW hC in
/-- **`B₂(T)` is bounded** (eventually), for `T` one of the five ranges:
`B₂(T) ≤ 2 (2C)^{|𝒜₀| + 2|𝒜₁|}`. -/
theorem bnd2_ev (S : Sys) (ρ : Pol S.s) (hρ : ρ.totalDegree ≤ d) (hI : Inv d S)
    (hL : (2 * S.nodes.length : ℝ) ≤ K.Lmax) (cT : Fin 5) :
    EvP d η w fun X H b r y u =>
      bnd2 (fbox S.kind (MP κ w X H)) (rangeC (M0P w X H) (MP κ w X H) cT)
        (hw0 (WP w X) r (Gmaj χ κ d w C X H b r y u) S ρ)
        (kw1 (WP w X) r (Gmaj χ κ d w C X H b r y u) S ρ) ≤
        2 * (2 * C) ^ ((A0 S ρ).length + 2 * (A1 S ρ).length) := by
  classical
  obtain ⟨hdeg, hpw⟩ := hI
  obtain ⟨h0, h1, h01⟩ := pairwise_A0_A1 ρ hpw
  set a := (A0 S ρ).length
  set bb := (A1 S ρ).length
  have hnd0 : (A0 S ρ).Nodup := h0.imp fun {x y} hxy => fun hxy' => by
    subst hxy'; obtain ⟨p, q, hpq⟩ := hxy; simp at hpq
  have hnd1 : (A1 S ρ).Nodup := h1.imp fun {x y} hxy => fun hxy' => by
    subst hxy'; obtain ⟨p, q, hpq⟩ := hxy; simp at hpq
  have hndS : S.nodes.Nodup := hpw.imp fun {x y} hxy => fun hxy' => by
    subst hxy'; obtain ⟨p, q, hpq⟩ := hxy; simp at hpq
  have hmem0 : ∀ i, (A0 S ρ).get i ∈ S.nodes := fun i => List.mem_of_mem_filter (List.get_mem _ _)
  have hmem1 : ∀ i, (A1 S ρ).get i ∈ S.nodes := fun i => List.mem_of_mem_filter (List.get_mem _ _)
  have hz0 : ∀ i, ZFree (((A0 S ρ).get i).pos - ρ) := fun i =>
    of_decide_eq_true (List.mem_filter.mp (List.get_mem (A0 S ρ) i)).2
  have hz1 : ∀ i, ¬ ZFree (((A1 S ρ).get i).pos - ρ) := fun i => by
    have := (List.mem_filter.mp (List.get_mem (A1 S ρ) i)).2
    simpa using this
  set ι := Fin a ⊕ (Fin bb ⊕ Fin bb)
  let node : ι → Node S.s := fun t => Sum.elim (fun i => (A0 S ρ).get i)
    (Sum.elim (fun i => (A1 S ρ).get i) (fun i => (A1 S ρ).get i)) t
  let cpy : ι → Bool := fun t => Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (fun _ => true)) t
  let Z : ι → MvPolynomial (Option (Option (Fin S.s))) ℤ := fun t => ren (cpy t) ((node t).pos - ρ)
  let jj : ι → ℕ := fun t => (node t).slot
  have hmemN : ∀ t, node t ∈ S.nodes := by
    rintro (i | i | i)
    · exact hmem0 i
    · exact hmem1 i
    · exact hmem1 i
  have hdegZ : ∀ t, (Z t).totalDegree ≤ d := fun t => by
    have h := totalDegree_sub_le' _ _ (hdeg _ (hmemN t)).1 hρ
    simp only [Z, ren]; split_ifs
    · exact (totalDegree_rename_le _ _).trans h
    · exact (totalDegree_rename_le _ _).trans h
  have hncZ : ∀ t t', t ≠ t' → NCf (Z t - Z t') := by
    intro t t' htt
    by_cases hn : node t = node t'
    · -- the same node: necessarily the two copies of an `𝒜₁` node
      rcases t with i | i | i <;> rcases t' with i' | i' | i'
      · exact absurd (congrArg Sum.inl (hnd0.get_inj_iff.mp hn)) htt
      · exact absurd ((hz0 i)) (by simp only [node, Sum.elim_inl, Sum.elim_inr] at hn; rw [hn]; exact hz1 i')
      · exact absurd ((hz0 i)) (by simp only [node, Sum.elim_inl, Sum.elim_inr] at hn; rw [hn]; exact hz1 i')
      · exact absurd ((hz0 i')) (by simp only [node, Sum.elim_inl, Sum.elim_inr] at hn; rw [← hn]; exact hz1 i)
      · exact absurd (congrArg (fun j => (Sum.inr (Sum.inl j) : ι)) (hnd1.get_inj_iff.mp hn)) htt
      · simp only [Z, cpy, node, Sum.elim_inr, Sum.elim_inl] at hn ⊢
        rw [hn]; exact nc_ren_same _ (hz1 i')
      · exact absurd ((hz0 i')) (by simp only [node, Sum.elim_inl, Sum.elim_inr] at hn; rw [← hn]; exact hz1 i)
      · simp only [Z, cpy, node, Sum.elim_inr, Sum.elim_inl] at hn ⊢
        rw [hn]; exact NCf_sub_comm (nc_ren_same _ (hz1 i'))
      · exact absurd (congrArg (fun j => (Sum.inr (Sum.inr j) : ι)) (hnd1.get_inj_iff.mp hn)) htt
    · have := List.Pairwise.forall hpw (hmemN t) (hmemN t') hn
      refine nc_ren_diag _ _ _ _ ?_
      rw [sub_sub_sub_cancel_right]; exact this
  have key := formsZ_ev χ hχ d hd η hη K κ hadm w hW
    (fun o : Option (Option (Fin S.s)) => Option.elim o true (fun o' => o'.isNone))
    (fun o => Option.elim o cT (fun o' => Option.elim o' cT (fun i => kc (S.kind i))))
    Z jj (fun t => (hdeg _ (hmemN t)).2) hdegZ (fun t t' h => hncZ t t' h)
    (by
      have h0' : a ≤ S.nodes.length := (List.filter_sublist).length_le
      have h1' : bb ≤ S.nodes.length := (List.filter_sublist).length_le
      have : (Fintype.card ι : ℝ) = a + 2 * bb := by
        simp only [ι, Fintype.card_sum, Fintype.card_fin]; push_cast; ring
      rw [this]
      have : (a : ℝ) + bb ≤ S.nodes.length := by
        have : a + bb = S.nodes.length := by
          simp only [a, bb, A0, A1, decide_not]
          exact (List.length_eq_length_filter_add _).symm
        exact_mod_cast this.le
      have : (bb : ℝ) ≤ S.nodes.length := by exact_mod_cast h1'
      linarith) 1 one_pos
  refine (key.and (EvP.of_evU (sizeFacts_ev κ hadm.pos (kappa_le_one hadm) d (by omega) η hη
    w hW.1 hW.2.1))).mono ?_
  rintro X H b r y u ⟨hk, -⟩
  set Nt := NtP d w X H
  set M0 := M0P w X H
  set M := MP κ w X H
  have hk' := avg2_prod_add_one (univ : Finset (ZMod Nt))
    (Fintype.piFinset fun o => rangeC M0 M
      (Option.elim o cT (fun o' => Option.elim o' cT (fun i => kc (S.kind i)))))
    (fun x v t => muP' χ κ d w X H b r y u (jj t)
      (x + rposZ Nt (WP w X) r
        (fun o : Option (Option (Fin S.s)) => Option.elim o true (fun o' => o'.isNone))
        (Z t) (jj t) v))
    univ (fun T _ => hk T)
  have heq : bnd2 (fbox S.kind M) (rangeC M0 M cT) (hw0 (WP w X) r (Gmaj χ κ d w C X H b r y u) S ρ)
      (kw1 (WP w X) r (Gmaj χ κ d w C X H b r y u) S ρ) =
      C ^ (a + 2 * bb) * avg univ (fun x : ZMod Nt =>
        avg (Fintype.piFinset fun o => rangeC M0 M
            (Option.elim o cT (fun o' => Option.elim o' cT (fun i => kc (S.kind i)))))
          (fun v => ∏ t ∈ (univ : Finset ι), (muP' χ κ d w X H b r y u (jj t)
            (x + rposZ Nt (WP w X) r
              (fun o : Option (Option (Fin S.s)) => Option.elim o true (fun o' => o'.isNone))
              (Z t) (jj t) v) + 1))) := by
    rw [bnd2_eq, avg_comm, ← avg_const_mul]
    refine avg_congr' fun x _ => ?_
    rw [← avg_const_mul, avg_piOpt2]
    simp only [Option.elim]
    rw [fbox_eq S.kind M0 M, avg_comm, avg_product, avg_comm]
    refine avg_congr' fun m' _ => ?_
    refine avg_congr' fun m _ => ?_
    refine avg_congr' fun h _ => ?_
    -- the product
    have hr : ∀ t, rposZ Nt (WP w X) r
        (fun o : Option (Option (Fin S.s)) => Option.elim o true (fun o' => o'.isNone))
        (Z t) (jj t) (ptO m' m h) =
        rpos Nt (WP w X) r ((node t).pos - ρ) (node t).slot (if cpy t then m' else m) h := by
      intro t
      unfold rposZ rpos
      rw [realize_ptO]
      rfl
    simp only [Option.elim] at hr
    simp only [hr]
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    unfold hw0 kw1
    rw [list_prod_fin, list_prod_fin, list_prod_fin]
    simp only [Gmaj, prod_C_mul, card_univ, Fintype.card_fin, node, cpy, jj, Sum.elim_inl,
      Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]
    have e0 : ∀ i : Fin a, rpos Nt (WP w X) r (((A0 S ρ).get i).pos - ρ) ((A0 S ρ).get i).slot m h =
        rpos Nt (WP w X) r (((A0 S ρ).get i).pos - ρ) ((A0 S ρ).get i).slot 0 h := by
      intro i; unfold rpos; rw [eval_ptv_zfree _ _ _ (hz0 i) m 0]
    simp only [e0]
    rw [pow_add, two_mul, pow_add]
    ring
  rw [heq]
  have hle : avg univ (fun x : ZMod Nt =>
        avg (Fintype.piFinset fun o => rangeC M0 M
            (Option.elim o cT (fun o' => Option.elim o' cT (fun i => kc (S.kind i)))))
          (fun v => ∏ t ∈ (univ : Finset ι), (muP' χ κ d w X H b r y u (jj t)
            (x + rposZ Nt (WP w X) r
              (fun o : Option (Option (Fin S.s)) => Option.elim o true (fun o' => o'.isNone))
              (Z t) (jj t) v) + 1))) ≤ 2 * 2 ^ (a + 2 * bb) := by
    have := (abs_le.mp hk').2
    have hc : (univ : Finset ι).card = a + 2 * bb := by
      simp only [card_univ, ι, Fintype.card_sum, Fintype.card_fin]; ring
    rw [hc] at this
    linarith
  have hC0 : 0 ≤ C ^ (a + 2 * bb) := by positivity
  calc C ^ (a + 2 * bb) * _ ≤ C ^ (a + 2 * bb) * (2 * 2 ^ (a + 2 * bb)) :=
        mul_le_mul_of_nonneg_left hle hC0
    _ = 2 * (2 * C) ^ (a + 2 * bb) := by rw [mul_pow]; ring


include hW in
/-- `(2M/M₀)² → 0`. -/
theorem ratio_ev (δ : ℝ) (hδ : 0 < δ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    EvP d η w fun X H _ _ _ _ => (2 * (MP κ w X H : ℝ) / (M0P w X H)) ^ 2 ≤ δ := by
  set B : ℝ := 2 / Real.sqrt δ + 1
  have hev : ∀ᶠ X : ℝ in atTop, B ≤ (w X : ℝ) := by
    have := hW.1.eventually_ge_atTop ⌈B⌉₊
    filter_upwards [this] with X hX
    exact (Nat.le_ceil B).trans (by exact_mod_cast hX)
  unfold EvP EvU
  filter_upwards [hev] with X hX
  intro H b r _ y _ u _
  have hsd : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hA : B ≤ Apar κ (w X) := hX.trans ((by exact_mod_cast le_primorial_self :
    (w X : ℝ) ≤ primorial (w X)).trans (W_le_A hκ hκ1 (w X)))
  have hA0 : 0 < Apar κ (w X) := lt_of_lt_of_le (by positivity) hA
  set M0 : ℝ := (M0P w X H : ℝ)
  have hM : (MP κ w X H : ℝ) ≤ M0 / Apar κ (w X) := by
    unfold MP T1Core.Mbox
    refine (Nat.floor_le (by positivity)).trans ?_
    simp only [M0, M0P]; push_cast; rw [div_eq_inv_mul]
  have hq : 2 * (MP κ w X H : ℝ) / M0 ≤ Real.sqrt δ := by
    rcases eq_or_lt_of_le (Nat.cast_nonneg (M0P w X H) : (0 : ℝ) ≤ M0) with h0 | hpos
    · have e : M0 = 0 := h0.symm
      rw [e, div_zero]; exact hsd.le
    · rw [div_le_iff₀ hpos]
      have : 2 * (MP κ w X H : ℝ) ≤ 2 * (M0 / Apar κ (w X)) := by linarith
      have h2 : 2 * (M0 / Apar κ (w X)) ≤ Real.sqrt δ * M0 := by
        rw [mul_div_assoc', div_le_iff₀ hA0]
        have : 2 ≤ Real.sqrt δ * Apar κ (w X) := by
          have h3 : 2 / Real.sqrt δ ≤ Apar κ (w X) := by linarith
          rwa [div_le_iff₀ hsd, mul_comm] at h3
        nlinarith
      linarith
  have h0 : 0 ≤ 2 * (MP κ w X H : ℝ) / M0 := by positivity
  calc (2 * (MP κ w X H : ℝ) / M0) ^ 2 ≤ Real.sqrt δ ^ 2 := pow_le_pow_left₀ h0 hq 2
    _ = δ := Real.sq_sqrt hδ.le

include hχ hd hη hadm hW hC in
/-- **The induction step**: `Inv d S`, `SysBound Q (step S ρ κ')` ⟹ `SysBound Q S`. -/
theorem sysBound_step (Q : ∀ (X : ℝ) (H b r : ℕ), (ℕ → ZMod (NtP d w X H) → ℝ) → ℝ)
    (hQ : ∀ X H b r f, 0 ≤ Q X H b r f) (S : Sys) (ρ : Pol S.s) (κ' : Bool) (hρ : ρ.totalDegree ≤ d)
    (hI : Inv d S) (hL : (2 * S.nodes.length : ℝ) ≤ K.Lmax)
    (c' : ℝ) (hc' : 0 < c') (K' : ℝ) (hB : SysBound χ κ d η w C Q (step S ρ κ') c' K') :
    SysBound χ κ d η w C Q S (c' / 2) (Real.sqrt (2 * (2 * (2 * C) ^ (2 * S.nodes.length)) * K')) := by
  obtain ⟨hK', hB⟩ := hB
  set n := S.nodes.length
  set bmax : ℝ := 2 * (2 * C) ^ (2 * n)
  have h2C : 1 ≤ 2 * C := by linarith
  have hbmax : 0 < bmax := by positivity
  have hpow : ∀ k ≤ 2 * n, 2 * (2 * C) ^ k ≤ bmax := fun k hk => by
    have := pow_le_pow_right₀ h2C hk; simp only [bmax]; linarith
  have ha : (A0 S ρ).length ≤ 2 * n := by
    have : (A0 S ρ).length ≤ n := (List.filter_sublist).length_le; omega
  have hab : (A0 S ρ).length + 2 * (A1 S ρ).length ≤ 2 * n := by
    have : (A0 S ρ).length + (A1 S ρ).length = n := by
      simp only [n, A0, A1, decide_not]; exact (List.length_eq_length_filter_add _).symm
    omega
  refine ⟨Real.sqrt_nonneg _, fun ε hε => ?_⟩
  set ε' : ℝ := ε ^ 2 / (4 * bmax)
  set δ : ℝ := ε ^ 2 / (16 * bmax ^ 2)
  have hε' : 0 < ε' := by positivity
  have hδ : 0 < δ := by positivity
  have hκ := hadm.pos
  have hκ1 := kappa_le_one hadm
  have E := ((((hB ε' hε').and (bnd1_ev χ hχ d hd η hη K κ hadm w hW C hC S ρ hρ hI
    (by linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]))).and
    (bnd2_ev χ hχ d hd η hη K κ hadm w hW C hC S ρ hρ hI hL 3)).and
    (bnd2_ev χ hχ d hd η hη K κ hadm w hW C hC S ρ hρ hI hL 4)).and
    ((ratio_ev d η κ w hW δ hδ hκ hκ1).and (EvP.of_evU (sizeFacts_ev κ hκ hκ1 d (by omega) η hη
      w hW.1 hW.2.1)))
  refine E.mono ?_
  rintro X H b r y u ⟨⟨⟨⟨hl', hb1⟩, hb2a⟩, hb2b⟩, hrat, hSz⟩ f hf
  obtain ⟨-, hN1, hR1, hHrM, hHr1, -⟩ := hSz
  set G := Gmaj χ κ d w C X H b r y u
  have hM1 : 1 ≤ MP κ w X H := by
    have : (1 : ℝ) ≤ (MP κ w X H : ℝ) := hHr1.trans hHrM
    exact_mod_cast this
  have hM0 : 1 ≤ M0P w X H := by
    have hN : Ns d (w X) H = primorial (w X) ^ (d - 1) * (2 * Hp (w X) H) ^ d := rfl
    rcases Nat.eq_zero_or_pos (M0P w X H) with h | h
    · exfalso
      have h' : 2 * Hp (w X) H = 0 := h
      rw [hN, h', zero_pow (by omega), mul_zero] at hN1
      omega
    · exact h
  have hG0 : ∀ i z, 0 ≤ G i z := fun i z => by
    have := muP'_nonneg χ κ d w X H b r y u i hR1 z
    simp only [G, Gmaj]; positivity
  have hst := lam_step (N := NtP d w X H) (WP w X) r (M0P w X H) (MP κ w X H) hM0 hM1 f G hf hG0 S ρ κ'
  rw [← rangeC_3 (M0P w X H), ← rangeC_4 (M0P w X H)] at hst
  set L := lam (NtP d w X H) (WP w X) r (M0P w X H) (MP κ w X H) f G S
  set L' := lam (NtP d w X H) (WP w X) r (M0P w X H) (MP κ w X H) f G (step S ρ κ')
  set B1 := bnd1 (fbox S.kind (MP κ w X H)) (hw0 (WP w X) r G S ρ)
  set B2a := bnd2 (fbox S.kind (MP κ w X H)) (rangeC (M0P w X H) (MP κ w X H) 3)
    (hw0 (WP w X) r G S ρ) (kw1 (WP w X) r G S ρ)
  set B2b := bnd2 (fbox S.kind (MP κ w X H)) (rangeC (M0P w X H) (MP κ w X H) 4)
    (hw0 (WP w X) r G S ρ) (kw1 (WP w X) r G S ρ)
  set rat := (2 * (MP κ w X H : ℝ) / (M0P w X H)) ^ 2
  have hhw : ∀ h x, 0 ≤ hw0 (WP w X) r G S ρ h x := fun h x =>
    list_prod_nonneg _ _ fun n _ => hG0 _ _
  have hB1n : 0 ≤ B1 := avg_nonneg fun h _ => avg_nonneg fun x _ => hhw h x
  have hB2n : ∀ T : Finset ℤ, 0 ≤ bnd2 (fbox S.kind (MP κ w X H)) T (hw0 (WP w X) r G S ρ)
      (kw1 (WP w X) r G S ρ) := fun T =>
    avg_nonneg fun h _ => avg_nonneg fun x _ => mul_nonneg (hhw h x) (sq_nonneg _)
  have hL'n : 0 ≤ L' := by
    simp only [L']; rw [lam_step_eq]; exact lamAvg'_nonneg _ _ _ _ hhw _
  have hL' : L' ≤ K' * Q X H b r f ^ c' + ε' := (le_abs_self _).trans (hl' f hf)
  have hrat0 : 0 ≤ rat := sq_nonneg _
  have hB1 : B1 ≤ bmax := hb1.trans (hpow _ ha)
  have hB2a : B2a ≤ bmax := hb2a.trans (hpow _ hab)
  have hB2b : B2b ≤ bmax := hb2b.trans (hpow _ hab)
  set q := Q X H b r f ^ c'
  have hq0 : 0 ≤ q := Real.rpow_nonneg (hQ X H b r f) _
  set inner := 2 * L' + 4 * rat * (B2a + B2b)
  have hin0 : 0 ≤ inner := by
    have := hB2n (rangeC (M0P w X H) (MP κ w X H) 3)
    have := hB2n (rangeC (M0P w X H) (MP κ w X H) 4)
    positivity
  have hin : inner ≤ 2 * K' * q + 2 * ε' + 8 * δ * bmax := by
    have e3 := hB2n (rangeC (M0P w X H) (MP κ w X H) 3)
    have e4 := hB2n (rangeC (M0P w X H) (MP κ w X H) 4)
    have h1 : rat * (B2a + B2b) ≤ δ * (2 * bmax) :=
      mul_le_mul hrat (by linarith) (by linarith) hδ.le
    simp only [inner]; nlinarith
  have hsq : L ^ 2 ≤ 2 * bmax * K' * q + ε ^ 2 := by
    have h1 : L ^ 2 ≤ B1 * inner := hst
    have h2 : B1 * inner ≤ bmax * inner := mul_le_mul_of_nonneg_right hB1 hin0
    have h3 : bmax * inner ≤ bmax * (2 * K' * q + 2 * ε' + 8 * δ * bmax) :=
      mul_le_mul_of_nonneg_left hin hbmax.le
    have h4 : bmax * (2 * ε') = ε ^ 2 / 2 := by
      simp only [ε']; field_simp; ring
    have h5 : bmax * (8 * δ * bmax) = ε ^ 2 / 2 := by
      simp only [δ]; field_simp; ring
    nlinarith
  set A := 2 * bmax * K' * q
  have hA0 : 0 ≤ A := by positivity
  have hsA : Real.sqrt A = Real.sqrt (2 * bmax * K') * Q X H b r f ^ (c' / 2) := by
    simp only [A]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow q, ← Real.rpow_mul (hQ X H b r f)]
    ring_nf
  rw [← hsA]
  have hs0 := Real.sqrt_nonneg A
  have hs2 := Real.sq_sqrt hA0
  have habs : |L| ^ 2 ≤ (Real.sqrt A + ε) ^ 2 := by
    rw [sq_abs]; nlinarith
  nlinarith [abs_nonneg L]

end Glue

end H4P.HL.E.T1GVN

#print axioms H4P.HL.E.T1GVN.bnd2_ev
#print axioms H4P.HL.E.T1GVN.sysBound_step
