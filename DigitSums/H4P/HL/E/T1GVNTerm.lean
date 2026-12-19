import DigitSums.H4P.HL.E.T1GVNStep

/-!
# T1GVN (terminal): weight removal at the end of the van der Corput descent

At the end of the descent (`[TZ18, §4, "Final Cauchy–Schwarz"]`) the active nodes are exactly the
nodes in the class of a reference polynomial `β` (`pos - β` free of `z`), the inactive ones are
the others. Writing `Λ = E_{h,x} Φ · w` with `Φ` the product of the active functions
(independent of `m`) and `w = E_m ∏_{inactive} G`, weight removal (`weight_removal`) bounds
`|Λ| ≤ κ₀ |E Φ| + √(E Ψ · |E w²Ψ - 2κ₀ E wΨ + κ₀² EΨ|)`, `κ₀ = (2C)^{#inactive}`, and the three
majorant averages are `(2C)^{…}(1 + o(1))` by the forms condition (`formsZ_ev`); the `w²` term has
two independent copies of `m` (this is why `w` keeps the `m`-average inside, as in [TZ18]).
-/

open Finset Filter MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R9
open H4P.HL.E.R9f.CFZBox H4P.HL.E.T1Dens

namespace H4P.HL.E.T1GVN

section Asym

variable (χ : ℝ → ℝ) (hχ : ChiAdm χ) (d : ℕ) (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η) (K : KappaData)
  (κ : ℝ) (hadm : K.Admissible κ) (w : ℝ → ℕ) (hW : T1Core.WOK w) (C : ℝ) (hC : 1 ≤ C)

include hχ hd hη hadm hW hC in
/-- **`B₁ = (2C)^{|𝒜₀|} (1 + o(1))`**. -/
theorem bnd1_asym (S : Sys) (ρ : Pol S.s) (hρ : ρ.totalDegree ≤ d) (hI : Inv d S)
    (hL : (S.nodes.length : ℝ) ≤ K.Lmax) (ε : ℝ) (hε : 0 < ε) :
    EvP d η w fun X H b r y u =>
      |bnd1 (fbox S.kind (MP κ w X H)) (hw0 (WP w X) r (Gmaj χ κ d w C X H b r y u) S ρ) -
        (2 * C) ^ (A0 S ρ).length| ≤ (2 * C) ^ (A0 S ρ).length * ε := by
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
      linarith) ε hε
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
  have hC0 : 0 ≤ C ^ a := by positivity
  have hk2 := hk'
  rw [card_univ, Fintype.card_fin] at hk2
  have e : (2 * C) ^ a = C ^ a * 2 ^ a := by rw [mul_pow]; ring
  rw [e, ← mul_sub, abs_mul, abs_of_nonneg hC0, mul_assoc]
  exact mul_le_mul_of_nonneg_left hk2 hC0


include hχ hd hη hadm hW hC in
/-- **`B₂(T) = (2C)^{|𝒜₀| + 2|𝒜₁|} (1 + o(1))`**, for `T` one of the five ranges. -/
theorem bnd2_asym (S : Sys) (ρ : Pol S.s) (hρ : ρ.totalDegree ≤ d) (hI : Inv d S)
    (hL : (2 * S.nodes.length : ℝ) ≤ K.Lmax) (cT : Fin 5) (ε : ℝ) (hε : 0 < ε) :
    EvP d η w fun X H b r y u =>
      |bnd2 (fbox S.kind (MP κ w X H)) (rangeC (M0P w X H) (MP κ w X H) cT)
        (hw0 (WP w X) r (Gmaj χ κ d w C X H b r y u) S ρ)
        (kw1 (WP w X) r (Gmaj χ κ d w C X H b r y u) S ρ) -
        (2 * C) ^ ((A0 S ρ).length + 2 * (A1 S ρ).length)| ≤
        (2 * C) ^ ((A0 S ρ).length + 2 * (A1 S ρ).length) * ε := by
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
      linarith) ε hε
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
  have hC0 : 0 ≤ C ^ (a + 2 * bb) := by positivity
  have hk2 := hk'
  have hc : (univ : Finset ι).card = a + 2 * bb := by
    simp only [card_univ, ι, Fintype.card_sum, Fintype.card_fin]; ring
  rw [hc] at hk2
  have e : (2 * C) ^ (a + 2 * bb) = C ^ (a + 2 * bb) * 2 ^ (a + 2 * bb) := by rw [mul_pow]; ring
  rw [e, ← mul_sub, abs_mul, abs_of_nonneg hC0, mul_assoc]
  exact mul_le_mul_of_nonneg_left hk2 hC0


include hχ hd hη hadm hW hC in
/-- **The mixed average** `E_{h,x} H_h(x) E_m K_{m,h}(x) = (2C)^{|𝒜₀|+|𝒜₁|}(1 + o(1))`. -/
theorem bndMix_asym (S : Sys) (ρ : Pol S.s) (hρ : ρ.totalDegree ≤ d) (hI : Inv d S)
    (hL : (S.nodes.length : ℝ) ≤ K.Lmax) (ε : ℝ) (hε : 0 < ε) :
    EvP d η w fun X H b r y u =>
      |avg (fbox S.kind (MP κ w X H)) (fun h => avg univ (fun x =>
          hw0 (WP w X) r (Gmaj χ κ d w C X H b r y u) S ρ h x *
            avg (Icc (1 : ℤ) (M0P w X H)) (fun m =>
              kw1 (WP w X) r (Gmaj χ κ d w C X H b r y u) S ρ m h x))) -
        (2 * C) ^ ((A0 S ρ).length + (A1 S ρ).length)| ≤
        (2 * C) ^ ((A0 S ρ).length + (A1 S ρ).length) * ε := by
  classical
  obtain ⟨hdeg, hpw⟩ := hI
  obtain ⟨h0, h1, h01⟩ := pairwise_A0_A1 ρ hpw
  set a := (A0 S ρ).length
  set bb := (A1 S ρ).length
  have hnd0 : (A0 S ρ).Nodup := h0.imp fun {x y} hxy => fun hxy' => by
    subst hxy'; obtain ⟨p, q, hpq⟩ := hxy; simp at hpq
  have hnd1 : (A1 S ρ).Nodup := h1.imp fun {x y} hxy => fun hxy' => by
    subst hxy'; obtain ⟨p, q, hpq⟩ := hxy; simp at hpq
  have hmem0 : ∀ i, (A0 S ρ).get i ∈ S.nodes := fun i => List.mem_of_mem_filter (List.get_mem _ _)
  have hmem1 : ∀ i, (A1 S ρ).get i ∈ S.nodes := fun i => List.mem_of_mem_filter (List.get_mem _ _)
  have hz0 : ∀ i, ZFree (((A0 S ρ).get i).pos - ρ) := fun i =>
    of_decide_eq_true (List.mem_filter.mp (List.get_mem (A0 S ρ) i)).2
  have hz1 : ∀ i, ¬ ZFree (((A1 S ρ).get i).pos - ρ) := fun i => by
    have := (List.mem_filter.mp (List.get_mem (A1 S ρ) i)).2
    simpa using this
  set ι := Fin a ⊕ Fin bb
  let node : ι → Node S.s := fun t => Sum.elim (fun i => (A0 S ρ).get i) (fun i => (A1 S ρ).get i) t
  let Z : ι → Pol S.s := fun t => (node t).pos - ρ
  let jj : ι → ℕ := fun t => (node t).slot
  have hmemN : ∀ t, node t ∈ S.nodes := by
    rintro (i | i)
    · exact hmem0 i
    · exact hmem1 i
  have hncZ : ∀ t t', t ≠ t' → NCf (Z t - Z t') := by
    intro t t' htt
    have hn : node t ≠ node t' := by
      intro hn
      rcases t with i | i <;> rcases t' with i' | i'
      · exact htt (congrArg Sum.inl (hnd0.get_inj_iff.mp hn))
      · exact hz1 i' (by simp only [node, Sum.elim_inl, Sum.elim_inr] at hn; rw [← hn]; exact hz0 i)
      · exact hz1 i (by simp only [node, Sum.elim_inl, Sum.elim_inr] at hn; rw [hn]; exact hz0 i')
      · exact htt (congrArg Sum.inr (hnd1.get_inj_iff.mp hn))
    have := List.Pairwise.forall hpw (hmemN t) (hmemN t') hn
    have e : Z t - Z t' = (node t).pos - (node t').pos := sub_sub_sub_cancel_right _ _ _
    rw [e]; exact this
  have hcard : (Fintype.card ι : ℝ) = S.nodes.length := by
    have : a + bb = S.nodes.length := by
      simp only [a, bb, A0, A1, decide_not]
      exact (List.length_eq_length_filter_add _).symm
    simp only [ι, Fintype.card_sum, Fintype.card_fin]; exact_mod_cast this
  have key := formsZ_ev χ hχ d hd η hη K κ hadm w hW (fun o : Option (Fin S.s) => o.isNone)
    (fun o => Option.elim o 0 (fun i => kc (S.kind i))) Z jj (fun t => (hdeg _ (hmemN t)).2)
    (fun t => totalDegree_sub_le' _ _ (hdeg _ (hmemN t)).1 hρ) (fun t t' h => hncZ t t' h)
    (by rw [hcard]; exact hL) ε hε
  refine key.mono ?_
  rintro X H b r y u hk
  set Nt := NtP d w X H
  set M0 := M0P w X H
  set M := MP κ w X H
  have hk' := avg2_prod_add_one (univ : Finset (ZMod Nt))
    (Fintype.piFinset fun o => rangeC M0 M (Option.elim o 0 (fun i => kc (S.kind i))))
    (fun x v t => muP' χ κ d w X H b r y u (jj t)
      (x + rposZ Nt (WP w X) r (fun o : Option (Fin S.s) => o.isNone) (Z t) (jj t) v))
    univ (fun T _ => hk T)
  have heq : avg (fbox S.kind M) (fun h => avg univ (fun x =>
          hw0 (WP w X) r (Gmaj χ κ d w C X H b r y u) S ρ h x *
            avg (Icc (1 : ℤ) M0) (fun m => kw1 (WP w X) r (Gmaj χ κ d w C X H b r y u) S ρ m h x))) =
      C ^ (a + bb) * avg univ (fun x : ZMod Nt =>
        avg (Fintype.piFinset fun o => rangeC M0 M (Option.elim o 0 (fun i => kc (S.kind i))))
          (fun v => ∏ t ∈ (univ : Finset ι), (muP' χ κ d w X H b r y u (jj t)
            (x + rposZ Nt (WP w X) r (fun o : Option (Fin S.s) => o.isNone) (Z t) (jj t) v) + 1))) := by
    rw [avg_comm, ← avg_const_mul]
    refine avg_congr' fun x _ => ?_
    rw [avg_pi_option, avg_product, ← avg_const_mul]
    simp only [Option.elim]
    rw [rangeC_0, fbox_eq S.kind M0 M]
    simp_rw [← avg_const_mul]
    rw [avg_comm]
    refine avg_congr' fun m _ => ?_
    refine avg_congr' fun h _ => ?_
    have hr : ∀ t, rposZ Nt (WP w X) r (fun o : Option (Fin S.s) => o.isNone) (Z t) (jj t)
        (fun o => Option.elim o m h) = rpos Nt (WP w X) r (Z t) (jj t) m h := by
      intro t; unfold rposZ rpos; rw [realize_isNone]; rfl
    simp only [Option.elim] at hr
    simp only [hr]
    rw [Fintype.prod_sum_type]
    unfold hw0 kw1
    rw [list_prod_fin, list_prod_fin]
    simp only [Gmaj, prod_C_mul, card_univ, Fintype.card_fin, node, Z, jj, Sum.elim_inl,
      Sum.elim_inr]
    have e0 : ∀ i : Fin a, rpos (NtP d w X H) (WP w X) r (((A0 S ρ).get i).pos - ρ)
        ((A0 S ρ).get i).slot 0 h =
        rpos (NtP d w X H) (WP w X) r (((A0 S ρ).get i).pos - ρ) ((A0 S ρ).get i).slot m h := by
      intro i; unfold rpos; rw [eval_ptv_zfree _ _ _ (hz0 i) m 0]
    simp only [e0]
    rw [pow_add]
    ring
  rw [heq]
  have hC0 : 0 ≤ C ^ (a + bb) := by positivity
  have hk2 := hk'
  have hc : (univ : Finset ι).card = a + bb := by
    simp only [card_univ, ι, Fintype.card_sum, Fintype.card_fin]
  rw [hc] at hk2
  have e : (2 * C) ^ (a + bb) = C ^ (a + bb) * 2 ^ (a + bb) := by rw [mul_pow]; ring
  rw [e, ← mul_sub, abs_mul, abs_of_nonneg hC0, mul_assoc]
  exact mul_le_mul_of_nonneg_left hk2 hC0

end Asym

/-! ## The terminal bound -/

/-- The terminal functional `|E_h E_x ∏_{n ∈ 𝒜₀(β)} f_{slot n}(x + pos_n - β)|` (the active nodes are
those in the class of `β`). -/
noncomputable def Qterm (κ : ℝ) (d : ℕ) (w : ℝ → ℕ) (T : Sys) (β : Pol T.s) :
    ∀ (X : ℝ) (H b r : ℕ), (ℕ → ZMod (NtP d w X H) → ℝ) → ℝ :=
  fun X H _ r f => |avg (fbox T.kind (MP κ w X H)) (fun h => avg univ (fun x =>
    ((A0 T β).map fun n => f n.slot (x + rpos (NtP d w X H) (WP w X) r (n.pos - β) n.slot 0 h)).prod))|

theorem Qterm_nonneg (κ : ℝ) (d : ℕ) (w : ℝ → ℕ) (T : Sys) (β : Pol T.s) (X : ℝ) (H b r : ℕ)
    (f : ℕ → ZMod (NtP d w X H) → ℝ) : 0 ≤ Qterm κ d w T β X H b r f := abs_nonneg _

section TermSec

variable (χ : ℝ → ℝ) (hχ : ChiAdm χ) (d : ℕ) (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η) (K : KappaData)
  (κ : ℝ) (hadm : K.Admissible κ) (w : ℝ → ℕ) (hW : T1Core.WOK w) (C : ℝ) (hC : 1 ≤ C)

include hχ hd hη hadm hW hC in
/-- **The terminal bound** ([TZ18, §4, final Cauchy–Schwarz]): if the active nodes of `T` are
exactly the nodes in the class of `β`, then `|Λ(T)| ≤ (2C)^{#inactive} Q_term + o(1)`. -/
theorem term_sysBound (T : Sys) (β : Pol T.s) (hβ : β.totalDegree ≤ d) (hI : Inv d T)
    (hact : ∀ n ∈ T.nodes, n.act = true ↔ ZFree (n.pos - β))
    (hL : (2 * T.nodes.length : ℝ) ≤ K.Lmax) :
    SysBound χ κ d η w C (Qterm κ d w T β) T 1 ((2 * C) ^ (A1 T β).length) := by
  classical
  set na := (A0 T β).length
  set nb := (A1 T β).length
  set P : ℝ := 2 * C
  have hP0 : 0 < P := by simp only [P]; linarith
  refine ⟨by positivity, fun ε hε => ?_⟩
  set ε1 : ℝ := min 1 (ε ^ 2 / (8 * P ^ (2 * na + 2 * nb)))
  have hε1 : 0 < ε1 := lt_min one_pos (by positivity)
  have hε11 : ε1 ≤ 1 := min_le_left _ _
  have hε12 : ε1 ≤ ε ^ 2 / (8 * P ^ (2 * na + 2 * nb)) := min_le_right _ _
  have hlen : (T.nodes.length : ℝ) ≤ K.Lmax := by
    have := (T.nodes.length).cast_nonneg (α := ℝ); linarith
  have E := ((bnd1_asym χ hχ d hd η hη K κ hadm w hW C hC T β hβ hI hlen ε1 hε1).and
    (bnd2_asym χ hχ d hd η hη K κ hadm w hW C hC T β hβ hI hL 0 ε1 hε1)).and
    (bndMix_asym χ hχ d hd η hη K κ hadm w hW C hC T β hβ hI hlen ε1 hε1)
  refine E.mono ?_
  rintro X H b r y u ⟨⟨e1, e2⟩, e3⟩ f hf
  set G := Gmaj χ κ d w C X H b r y u
  set M := MP κ w X H
  set M0 := M0P w X H
  set Hs := fbox T.kind M
  set U := Hs ×ˢ (univ : Finset (ZMod (NtP d w X H)))
  let Φ : (Fin T.s → ℤ) × ZMod (NtP d w X H) → ℝ := fun p =>
    ((A0 T β).map fun n => f n.slot (p.2 + rpos (NtP d w X H) (WP w X) r (n.pos - β) n.slot 0 p.1)).prod
  let Ψ : (Fin T.s → ℤ) × ZMod (NtP d w X H) → ℝ := fun p => hw0 (WP w X) r G T β p.1 p.2
  let wt : (Fin T.s → ℤ) × ZMod (NtP d w X H) → ℝ := fun p =>
    avg (Icc (1 : ℤ) M0) fun m => kw1 (WP w X) r G T β m p.1 p.2
  have hΦ : ∀ p ∈ U, |Φ p| ≤ Ψ p := fun p _ => abs_list_prod_le _ _ _ fun n _ => hf _ _
  have WR := weight_removal U Φ Ψ wt hΦ (P ^ nb)
  have hlam : lam (NtP d w X H) (WP w X) r M0 M f G T = avg U (fun p => Φ p * wt p) := by
    rw [lam_eq_lamAvg (WP w X) r M0 M f G T β, avg_product]
    unfold lamAvg
    refine avg_congr' fun h _ => avg_congr' fun x _ => ?_
    rw [avg_const_mul]
    congr 1
    · show (List.map _ _).prod = (List.map _ _).prod
      congr 1
      refine List.map_congr_left fun n hn => ?_
      have hn' : n.act = true :=
        (hact n (List.mem_of_mem_filter hn)).2 (of_decide_eq_true (List.mem_filter.mp hn).2)
      simp [nfun, hn']
    · refine avg_congr' fun m _ => ?_
      unfold kw1
      show (List.map _ _).prod = (List.map _ _).prod
      congr 1
      refine List.map_congr_left fun n hn => ?_
      have hz : ¬ ZFree (n.pos - β) := by simpa using (List.mem_filter.mp hn).2
      have hn' : n.act = false := by
        cases h : n.act
        · rfl
        · exact absurd ((hact n (List.mem_of_mem_filter hn)).1 h) hz
      simp [nfun, hn']
  have hQ : Qterm κ d w T β X H b r f = |avg U Φ| := by
    simp only [Qterm, U, avg_product]; rfl
  have h1 : avg U Ψ = bnd1 Hs (hw0 (WP w X) r G T β) := by
    simp only [U, avg_product]; rfl
  have h2 : avg U (fun p => wt p ^ 2 * Ψ p) = bnd2 Hs (rangeC M0 M 0) (hw0 (WP w X) r G T β)
      (kw1 (WP w X) r G T β) := by
    rw [avg_product, rangeC_0]; unfold bnd2
    refine avg_congr' fun h _ => avg_congr' fun x _ => ?_
    simp only [wt, Ψ]; ring
  have h3 : avg U (fun p => wt p * Ψ p) = avg Hs (fun h => avg univ (fun x =>
      hw0 (WP w X) r G T β h x * avg (Icc (1 : ℤ) M0) (fun m => kw1 (WP w X) r G T β m h x))) := by
    rw [avg_product]
    refine avg_congr' fun h _ => avg_congr' fun x _ => ?_
    simp only [wt, Ψ]; ring
  rw [hlam, hQ, Real.rpow_one]
  rw [h1, h2, h3] at WR
  set B1 := bnd1 Hs (hw0 (WP w X) r G T β)
  set B2 := bnd2 Hs (rangeC M0 M 0) (hw0 (WP w X) r G T β) (kw1 (WP w X) r G T β)
  set Bm := avg Hs (fun h => avg univ (fun x =>
      hw0 (WP w X) r G T β h x * avg (Icc (1 : ℤ) M0) (fun m => kw1 (WP w X) r G T β m h x)))
  set pa := P ^ na
  set pb := P ^ nb
  have hpa : 0 < pa := by positivity
  have hpb : 0 < pb := by positivity
  have e2' : |B2 - pa * pb ^ 2| ≤ pa * pb ^ 2 * ε1 := by
    have : P ^ (na + 2 * nb) = pa * pb ^ 2 := by rw [pow_add, pow_mul']
    rw [← this]; exact e2
  have e3' : |Bm - pa * pb| ≤ pa * pb * ε1 := by
    have : P ^ (na + nb) = pa * pb := by rw [pow_add]
    rw [← this]; exact e3
  have e1' : |B1 - pa| ≤ pa * ε1 := e1
  obtain ⟨a1, b1⟩ := abs_le.mp e1'
  obtain ⟨a2, b2⟩ := abs_le.mp e2'
  obtain ⟨a3, b3⟩ := abs_le.mp e3'
  have hB1 : B1 ≤ 2 * pa := by nlinarith
  have hB10 : 0 ≤ B1 := by nlinarith
  have hX : |B2 - 2 * pb * Bm + pb ^ 2 * B1| ≤ 4 * (pa * pb ^ 2 * ε1) := by
    have k1 : 2 * pb * (Bm - pa * pb) ≤ 2 * pb * (pa * pb * ε1) :=
      mul_le_mul_of_nonneg_left b3 (by positivity)
    have k2 : 2 * pb * (-(pa * pb * ε1)) ≤ 2 * pb * (Bm - pa * pb) :=
      mul_le_mul_of_nonneg_left a3 (by positivity)
    have k3 : pb ^ 2 * (B1 - pa) ≤ pb ^ 2 * (pa * ε1) := mul_le_mul_of_nonneg_left b1 (by positivity)
    have k4 : pb ^ 2 * (-(pa * ε1)) ≤ pb ^ 2 * (B1 - pa) := mul_le_mul_of_nonneg_left a1 (by positivity)
    rw [abs_le]; constructor <;> nlinarith
  have hprod : B1 * |B2 - 2 * pb * Bm + pb ^ 2 * B1| ≤ ε ^ 2 := by
    have k : B1 * |B2 - 2 * pb * Bm + pb ^ 2 * B1| ≤ 2 * pa * (4 * (pa * pb ^ 2 * ε1)) :=
      mul_le_mul hB1 hX (abs_nonneg _) (by positivity)
    have hP2 : P ^ (2 * na + 2 * nb) = pa ^ 2 * pb ^ 2 := by
      rw [pow_add, pow_mul', pow_mul']
    have k' : 8 * (pa ^ 2 * pb ^ 2) * ε1 ≤ ε ^ 2 := by
      rw [← hP2]
      have h8 : 0 < 8 * P ^ (2 * na + 2 * nb) := by positivity
      calc 8 * P ^ (2 * na + 2 * nb) * ε1 ≤ 8 * P ^ (2 * na + 2 * nb) *
            (ε ^ 2 / (8 * P ^ (2 * na + 2 * nb))) := mul_le_mul_of_nonneg_left hε12 h8.le
        _ = ε ^ 2 := by field_simp
    nlinarith
  have hsq : Real.sqrt (B1 * |B2 - 2 * pb * Bm + pb ^ 2 * B1|) ≤ ε := by
    rw [show ε = Real.sqrt (ε ^ 2) from (Real.sqrt_sq hε.le).symm]
    exact Real.sqrt_le_sqrt hprod
  rw [abs_of_pos hpb] at WR
  linarith

end TermSec

/-! ## Along a derivation -/

theorem length_step (S : Sys) (ρ : Pol S.s) (κ : Bool) :
    S.nodes.length ≤ (step S ρ κ).nodes.length := by
  classical
  have h : (A0 S ρ).length + (A1 S ρ).length = S.nodes.length := by
    simp only [A0, A1, decide_not]; exact (List.length_eq_length_filter_add _).symm
  show S.nodes.length ≤ ((A0 S ρ).map _ ++ (A1 S ρ).map _ ++ (A1 S ρ).map _).length
  rw [List.length_append, List.length_append]
  erw [List.length_map, List.length_map, List.length_map]
  omega

theorem length_reach {d : ℕ} {S T : Sys} (h : ReachD d S T) : S.nodes.length ≤ T.nodes.length := by
  induction h with
  | refl S => exact le_rfl
  | step S ρ κ T _ _ ih => exact (length_step S ρ κ).trans ih

/-- The constants along a derivation of length `n` ending in a system with `L` nodes. -/
noncomputable def Kit (C : ℝ) (L : ℕ) (K0 : ℝ) : ℕ → ℝ
  | 0 => K0
  | n + 1 => Real.sqrt (2 * (2 * (2 * C) ^ (2 * L)) * Kit C L K0 n)

section ReachSec

variable (χ : ℝ → ℝ) (hχ : ChiAdm χ) (d : ℕ) (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η) (K : KappaData)
  (κ : ℝ) (hadm : K.Admissible κ) (w : ℝ → ℕ) (hW : T1Core.WOK w) (C : ℝ) (hC : 1 ≤ C)

theorem sysBound_mono (Q : ∀ (X : ℝ) (H b r : ℕ), (ℕ → ZMod (NtP d w X H) → ℝ) → ℝ)
    (hQ : ∀ X H b r f, 0 ≤ Q X H b r f) (S : Sys) (c Kb Kb' : ℝ) (hK : Kb ≤ Kb')
    (hB : SysBound χ κ d η w C Q S c Kb) : SysBound χ κ d η w C Q S c Kb' := by
  obtain ⟨hK0, hB⟩ := hB
  refine ⟨hK0.trans hK, fun ε hε => (hB ε hε).mono fun X H b r y u h f hf => (h f hf).trans ?_⟩
  have := Real.rpow_nonneg (hQ X H b r f) c
  nlinarith

include hχ hd hη hadm hW hC in
/-- **Bounds propagate back along a derivation** (with `w`-independent constants). -/
theorem reach_sysBound (Q : ∀ (X : ℝ) (H b r : ℕ), (ℕ → ZMod (NtP d w X H) → ℝ) → ℝ)
    (hQ : ∀ X H b r f, 0 ≤ Q X H b r f) {S T : Sys} (hR : ReachD d S T) (hI : Inv d S)
    (hL : (2 * T.nodes.length : ℝ) ≤ K.Lmax) (c : ℝ) (hc : 0 < c) (K0 : ℝ)
    (hB : SysBound χ κ d η w C Q T c K0) :
    ∃ n : ℕ, T.s = S.s + 2 * n ∧
      SysBound χ κ d η w C Q S (c / 2 ^ n) (Kit C T.nodes.length K0 n) := by
  induction hR with
  | refl S => exact ⟨0, by ring, by simpa [Kit] using hB⟩
  | step S ρ κ' T hρ hR' ih =>
    obtain ⟨n, hn, hB'⟩ := ih (inv_step S ρ κ' hρ hI) hL hB
    refine ⟨n + 1, ?_, ?_⟩
    · rw [hn]; show S.s + 2 + 2 * n = _; ring
    · have hlen : S.nodes.length ≤ T.nodes.length := (length_step S ρ κ').trans (length_reach hR')
      have h := sysBound_step χ hχ d hd η hη K κ hadm w hW C hC Q hQ S ρ κ' hρ hI ?_ (c / 2 ^ n)
        (by positivity) _ hB'
      · have e : c / 2 ^ n / 2 = c / 2 ^ (n + 1) := by rw [pow_succ]; ring
        rw [e] at h
        refine sysBound_mono χ d η κ w C Q hQ S _ _ _ ?_ h
        show _ ≤ Real.sqrt (2 * (2 * (2 * C) ^ (2 * T.nodes.length)) * Kit C T.nodes.length K0 n)
        refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ hB'.1)
        have : (2 * C) ^ (2 * S.nodes.length) ≤ (2 * C) ^ (2 * T.nodes.length) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        linarith
      · have : (S.nodes.length : ℝ) ≤ T.nodes.length := by exact_mod_cast hlen
        linarith

include hχ hd hη hadm hW hC in
/-- **GVN for any system with a terminal derivation**: if `S ⟶* T` (`n` steps, references of
degree `≤ d`) and the active nodes of `T` are exactly those in the class of `β`, then
`|Λ(S)| ≤ K_n Q_term(T, β)^{2^{-n}} + o(1)` with `K_n` depending only on `C`, `T`, `β`, `n`. -/
theorem reach_term_sysBound {S T : Sys} (hR : ReachD d S T) (hI : Inv d S) (β : Pol T.s)
    (hβ : β.totalDegree ≤ d) (hact : ∀ n ∈ T.nodes, n.act = true ↔ ZFree (n.pos - β))
    (hL : (2 * T.nodes.length : ℝ) ≤ K.Lmax) :
    ∃ n : ℕ, T.s = S.s + 2 * n ∧ SysBound χ κ d η w C (Qterm κ d w T β) S (1 / 2 ^ n)
      (Kit C T.nodes.length ((2 * C) ^ (A1 T β).length) n) :=
  reach_sysBound χ hχ d hd η hη K κ hadm w hW C hC _ (Qterm_nonneg κ d w T β) hR hI hL 1 one_pos _
    (term_sysBound χ hχ d hd η hη K κ hadm w hW C hC T β hβ (inv_reach hR hI) hact hL)

end ReachSec

end H4P.HL.E.T1GVN

#print axioms H4P.HL.E.T1GVN.bnd1_asym
#print axioms H4P.HL.E.T1GVN.bnd2_asym
#print axioms H4P.HL.E.T1GVN.bndMix_asym
#print axioms H4P.HL.E.T1GVN.term_sysBound
#print axioms H4P.HL.E.T1GVN.reach_sysBound
#print axioms H4P.HL.E.T1GVN.reach_term_sysBound
