import Mathlib
import DigitSums.H1.D1220.EBDigital
import DigitSums.H1.P1B1.WindowClip

/-!
# D1220.EB — tools for `Node_DigitalConcrete` (Paper 1 v4.3, l. 1440–1444)

* `base_digits_ii_fam`: Lemma lem:base-digits(ii) for a *family* `G u` of twisted cylinders that
  agree with a reference cylinder `C` on one window `[s0, s0+m')` (same prescribed positions and
  same phases `θ_s` there). One window serves every `u`; this is what the `max_g` inside the
  `u`-sum of `B*` (l. 1440) needs.
* `mkB`: a compatible block list of a window, cut only at "cut points" (prescribed positions,
  positions after them, run starts and run ends); `mkB_tcompat`, `length_mkB_le`.
* `exists_grid_blocks`: a family of disjoint `l`-blocks inside single segments, on a grid
  `[a + j l, a + (j+1) l)`, `j < J`, with at most `#(Z ∩ grid) + 2T` grid blocks lost.

No `sorry`, no `axiom`, no `native_decide`.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace D1220.EB

open DigitSums.H1.EndBlock DigitSums.H1.P1B1.TermFullDigital DigitSums.H1.P1B1.WindowClip

/-! ## Family form of lem:base-digits(ii) -/

/-- **lem:base-digits(ii), family form.** If every `G u` agrees with `C` on the window
`[s0, s0+m')` (prescribed positions and phases), then
`∑_{u∈Us} ∑*_a |V_{G u}(a/u)| ≤ 8 b^{p'} ∏_{J'}(3+|J'| log b)` with `p'`, `J'` read off `C`'s
window. -/
theorem base_digits_ii_fam (G : ℕ → TwCyl) (C : TwCyl) {b m : ℕ} (hb : 2 ≤ b)
    (hZ : ∀ u, (G u).Z ⊆ range m) {U : ℝ} (hU : 1 ≤ U) {s0 m' : ℕ} (hwin : s0 + m' ≤ m)
    (hUm : 4 * U ^ 2 ≤ (b : ℝ) ^ m') (hd : C.Disj) (bs : List Blk) (hbs : C.TCompat b s0 bs)
    (hlen : totLen bs = m')
    (hagZ : ∀ u, ∀ k < m', (s0 + k ∈ (G u).Z ↔ s0 + k ∈ C.Z))
    (hagθ : ∀ u, ∀ k < m', (G u).θ b (s0 + k) = C.θ b (s0 + k)) (Us : Finset ℕ)
    (hUs : ∀ u ∈ Us, U ≤ u ∧ (u : ℝ) < 2 * U ∧ Nat.Coprime u b) :
    ∑ u ∈ Us, ∑ a ∈ (range u).filter (fun a => Nat.Coprime a u), ‖(G u).V b m ((a : ℝ) / u)‖ ≤
      8 * (b : ℝ) ^ (winZ C.Z s0 m').card * (bs.map (segW b)).prod := by
  have hb1 : 1 ≤ b := by omega
  set Z' := winZ C.Z s0 m' with hZ'def
  set dv' : ℕ → ℕ := fun _ => 0
  set θ' : ℕ → ℝ := fun k => C.θ b (s0 + k)
  have hZ' : Z' ⊆ range m' := Finset.filter_subset _ _
  have hdv' : ∀ k ∈ Z', dv' k < b := fun _ _ => by simp only [dv']; omega
  set W : ℝ → ℂ := Vp b m' Z' dv' θ'
  set cW : ℕ → ℂ := fun x => ((cardZ b m' Z' dv' : ℂ))⁻¹ *
      (if inZ b Z' dv' x then ee (∑ s ∈ range m', (dig b s x : ℝ) * θ' s) else 0)
  have hWtp : ∀ w, W w = tp (b ^ m') cW w := fun w => Vp_eq_tp b m' Z' dv' θ' w
  have hpt : ∀ u ϑ, ‖(G u).V b m ϑ‖ ≤ ‖W ((b : ℝ) ^ s0 * ϑ)‖ := by
    intro u ϑ
    by_cases h : ∃ s ∈ (G u).Z, b ≤ (G u).dv s
    · rw [(G u).V_eq_zero_of_invalid hb1 h, norm_zero]; exact norm_nonneg _
    push Not at h
    rw [(G u).V_eq_Vp hb1, norm_Vp_eq hb1 (hZ u) h, norm_Vp_eq hb1 hZ' hdv']
    calc Pfree b (G u).Z ((G u).θ b) ϑ 0 m ≤ Pfree b (G u).Z ((G u).θ b) ϑ s0 (s0 + m') :=
          Pfree_le_window hb1 _ _ _ hwin
      _ = Pfree b (winZ (G u).Z s0 m') (fun k => (G u).θ b (s0 + k)) ((b : ℝ) ^ s0 * ϑ) 0 m' :=
          Pfree_window _ _ _ _ _
      _ = _ := by
          unfold Pfree
          refine Finset.prod_congr rfl fun k hk => ?_
          have hk' : k < m' := by simpa using hk
          have hmem : (k ∈ winZ (G u).Z s0 m' ↔ k ∈ Z') := by
            simp only [Z', winZ, mem_filter, mem_range]
            exact ⟨fun h => ⟨h.1, (hagZ u k hk').1 h.2⟩, fun h => ⟨h.1, (hagZ u k hk').2 h.2⟩⟩
          simp only [θ']
          rw [hagθ u k hk']
          by_cases hz : k ∈ Z'
          · rw [if_pos (hmem.2 hz), if_pos hz]
          · rw [if_neg (fun h' => hz (hmem.1 h')), if_neg hz]
  have hu1 : ∀ u ∈ Us, 1 ≤ u := by
    intro u hu; have := (hUs u hu).1; exact_mod_cast (by linarith : (1 : ℝ) ≤ u)
  have hstep1 : ∑ u ∈ Us, ∑ a ∈ red u, ‖(G u).V b m ((a : ℝ) / u)‖ ≤
      ∑ u ∈ Us, ∑ a ∈ red u, ‖W ((a : ℝ) / u)‖ := by
    refine Finset.sum_le_sum fun u hu => ?_
    have hcop : Nat.Coprime (b ^ s0) u := Nat.Coprime.pow_left s0 (hUs u hu).2.2.symm
    have hperm := sum_red_mul (fun w => ‖W w‖)
      (fun w k => by simp only [hWtp, tp_add_int]) (hu1 u hu) hcop
    calc ∑ a ∈ red u, ‖(G u).V b m ((a : ℝ) / u)‖
        ≤ ∑ a ∈ red u, ‖W ((b : ℝ) ^ s0 * ((a : ℝ) / u))‖ :=
          Finset.sum_le_sum fun a _ => hpt u _
      _ = ∑ a ∈ red u, ‖W (((b ^ s0 : ℕ) : ℝ) * a / u)‖ := by
          refine Finset.sum_congr rfl fun a _ => ?_; push_cast; rw [mul_div_assoc]
      _ = _ := hperm
  have hN1 : 1 ≤ b ^ m' := Nat.one_le_pow _ _ (by omega)
  have hstep2 := farey_L1 hN1 cW hU Us (fun u hu => ⟨(hUs u hu).1, (hUs u hu).2.1⟩)
  simp_rw [← hWtp] at hstep2
  have hcompat : PCompat b Z' θ' 0 bs :=
    pcompat_shift bs 0 (by simpa using C.pcompat_of_tcompat hd bs s0 hbs) (by omega)
  have hstep3 := integral_Vp_le hb hZ' hdv' θ' bs hcompat hlen
  have hNR : (0 : ℝ) < (b : ℝ) ^ m' := by positivity
  have hprod := segW_prod_nonneg hb1 bs
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  calc ∑ u ∈ Us, ∑ a ∈ (range u).filter (fun a => Nat.Coprime a u), ‖(G u).V b m ((a : ℝ) / u)‖
      = ∑ u ∈ Us, ∑ a ∈ red u, ‖(G u).V b m ((a : ℝ) / u)‖ := rfl
    _ ≤ ∑ u ∈ Us, ∑ a ∈ red u, ‖W ((a : ℝ) / u)‖ := hstep1
    _ ≤ (4 * U ^ 2 + 2 * Real.pi * ((b ^ m' : ℕ) : ℝ)) * ∫ w in (0 : ℝ)..1, ‖W w‖ := hstep2
    _ ≤ (4 * U ^ 2 + 2 * Real.pi * ((b ^ m' : ℕ) : ℝ)) *
          ((b : ℝ) ^ Z'.card / (b : ℝ) ^ m' * (bs.map (segW b)).prod) := by
        apply mul_le_mul_of_nonneg_left hstep3; positivity
    _ ≤ (8 * (b : ℝ) ^ m') * ((b : ℝ) ^ Z'.card / (b : ℝ) ^ m' * (bs.map (segW b)).prod) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        push_cast; nlinarith
    _ = 8 * (b : ℝ) ^ Z'.card * (bs.map (segW b)).prod := by field_simp

/-! ## Block lists cut at cut points -/

/-- Cut points: prescribed positions, positions right after them, run starts and run ends. -/
def IsCut (C : TwCyl) (j : ℕ) : Prop :=
  j ∈ C.Z ∨ (1 ≤ j ∧ j - 1 ∈ C.Z) ∨ ∃ t : Fin C.T, C.st t = j ∨ C.st t + C.len t = j

instance (C : TwCyl) : DecidablePred (IsCut C) := fun j => by unfold IsCut; infer_instance

lemma exists_next (C : TwCyl) (c i : ℕ) : ∃ j, i < j ∧ (c ≤ j ∨ IsCut C j) :=
  ⟨max c (i + 1), by omega, Or.inl (le_max_left _ _)⟩

/-- The next cut point after `i` (or `c`). -/
def nxt (C : TwCyl) (c i : ℕ) : ℕ := Nat.find (exists_next C c i)

lemma nxt_gt (C : TwCyl) (c i : ℕ) : i < nxt C c i := (Nat.find_spec (exists_next C c i)).1

lemma nxt_spec (C : TwCyl) (c i : ℕ) : c ≤ nxt C c i ∨ IsCut C (nxt C c i) :=
  (Nat.find_spec (exists_next C c i)).2

lemma nxt_le (C : TwCyl) {c i : ℕ} (h : i < c) : nxt C c i ≤ c :=
  Nat.find_min' (exists_next C c i) ⟨h, Or.inl le_rfl⟩

lemma nxt_min (C : TwCyl) {c i j : ℕ} (hij : i < j) (hj : j < nxt C c i) : ¬ IsCut C j := by
  intro h
  exact Nat.find_min (exists_next C c i) hj ⟨hij, Or.inr h⟩

/-- The block list of `[i, c)` cut at the cut points (fuel `f ≥ c - i`). -/
def mkB (C : TwCyl) (b c : ℕ) : ℕ → ℕ → List Blk
  | 0, _ => []
  | f + 1, i =>
      if i < c then
        (if i ∈ C.Z then .pres :: mkB C b c f (i + 1)
         else .seg (nxt C c i - i) (C.θ b i) :: mkB C b c f (nxt C c i))
      else []

lemma mkB_of_ge (C : TwCyl) (b c : ℕ) : ∀ f i, c ≤ i → mkB C b c f i = []
  | 0, _, _ => rfl
  | f + 1, i, h => by simp only [mkB, if_neg (show ¬ i < c by omega)]

theorem mkB_tcompat (C : TwCyl) {b c : ℕ} (hd : C.Disj) :
    ∀ f i, i ≤ c → c - i ≤ f → C.TCompat b i (mkB C b c f i) ∧ totLen (mkB C b c f i) = c - i
  | 0, i, hi, hf => by
      simp only [mkB, totLen]; exact ⟨trivial, by omega⟩
  | f + 1, i, hi, hf => by
      by_cases hic : i < c
      · simp only [mkB, if_pos hic]
        by_cases hiZ : i ∈ C.Z
        · rw [if_pos hiZ]
          have ih := mkB_tcompat C (b := b) (c := c) hd f (i + 1) (by omega) (by omega)
          refine ⟨⟨hiZ, ih.1⟩, ?_⟩
          simp only [totLen, Blk.len]; rw [ih.2]; omega
        · rw [if_neg hiZ]
          set j := nxt C c i with hj
          have hgt : i < j := nxt_gt C c i
          have hle : j ≤ c := nxt_le C hic
          have ih := mkB_tcompat C (b := b) (c := c) hd f j hle (by omega)
          refine ⟨⟨by omega, fun k hk => ?_, ?_, ?_⟩, ?_⟩
          · intro hk'
            rcases Nat.eq_zero_or_pos k with h0 | hpos
            · subst h0; exact hiZ (by simpa using hk')
            · exact nxt_min C (c := c) (show i < i + k by omega) (by omega) (Or.inl hk')
          · by_cases hex : ∃ t : Fin C.T, C.inR t i
            · obtain ⟨t, ht⟩ := hex
              refine Or.inl ⟨t, ht.1, ?_, C.θ_of_inR hd ht⟩
              by_contra hcon
              push Not at hcon
              exact nxt_min C (c := c) (show i < C.st t + C.len t from ht.2) (by omega)
                (Or.inr (Or.inr ⟨t, Or.inr rfl⟩))
            · push Not at hex
              refine Or.inr ⟨fun t k hk hin => ?_, C.θ_of_not_inR hex⟩
              have hnot := hex t
              unfold TwCyl.inR at hin hnot
              have hst : i < C.st t := by
                by_contra hcon; push Not at hcon; exact hnot ⟨hcon, by omega⟩
              exact nxt_min C (c := c) hst (by omega) (Or.inr (Or.inr ⟨t, Or.inl rfl⟩))
          · rw [show i + (j - i) = j by omega]; exact ih.1
          · simp only [totLen, Blk.len]; rw [ih.2]; omega
      · simp only [mkB, if_neg hic, totLen]; exact ⟨trivial, by omega⟩

lemma card_cut_step (C : TwCyl) {i j c : ℕ} (hij : i < j) (hjc : j < c) (hj : IsCut C j) :
    1 + ((Ioo j c).filter (IsCut C)).card ≤ ((Ioo i c).filter (IsCut C)).card := by
  have hnot : j ∉ (Ioo j c).filter (IsCut C) := by simp
  have hsub : insert j ((Ioo j c).filter (IsCut C)) ⊆ (Ioo i c).filter (IsCut C) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp only [mem_filter, mem_Ioo]; exact ⟨⟨hij, hjc⟩, hj⟩
    · simp only [mem_filter, mem_Ioo] at hx ⊢; exact ⟨⟨by omega, hx.1.2⟩, hx.2⟩
  have := card_le_card hsub
  rw [card_insert_of_notMem hnot] at this
  omega

theorem length_mkB_le (C : TwCyl) (b c : ℕ) :
    ∀ f i, (mkB C b c f i).length ≤ 1 + ((Ioo i c).filter (IsCut C)).card
  | 0, i => by simp [mkB]
  | f + 1, i => by
      by_cases hic : i < c
      · simp only [mkB, if_pos hic]
        by_cases hiZ : i ∈ C.Z
        · rw [if_pos hiZ, List.length_cons]
          by_cases h1 : c ≤ i + 1
          · rw [mkB_of_ge C b c f (i + 1) h1]; simp
          · have ih := length_mkB_le C b c f (i + 1)
            have hcut : IsCut C (i + 1) := Or.inr (Or.inl ⟨by omega, by simpa using hiZ⟩)
            have := card_cut_step C (c := c) (show i < i + 1 by omega) (by omega) hcut
            omega
        · rw [if_neg hiZ, List.length_cons]
          by_cases h1 : c ≤ nxt C c i
          · rw [mkB_of_ge C b c f _ h1]; simp
          · have ih := length_mkB_le C b c f (nxt C c i)
            have hcut : IsCut C (nxt C c i) := (nxt_spec C c i).resolve_left h1
            have := card_cut_step C (c := c) (nxt_gt C c i) (by omega) hcut
            omega
      · simp only [mkB, if_neg hic]; simp

/-- Cut points in `(a, c)` come from prescribed positions in `[a, c)` and run ends. -/
theorem card_cut_le (C : TwCyl) (a c : ℕ) :
    ((Ioo a c).filter (IsCut C)).card ≤
      2 * (C.Z.filter (fun z => a ≤ z ∧ z < c)).card + 2 * C.T := by
  set Zw := C.Z.filter (fun z => a ≤ z ∧ z < c)
  have hsub : (Ioo a c).filter (IsCut C) ⊆
      (Zw ∪ Zw.image (· + 1)) ∪ ((univ : Finset (Fin C.T)).image C.st ∪
        (univ : Finset (Fin C.T)).image (fun t => C.st t + C.len t)) := by
    intro x hx
    simp only [mem_filter, mem_Ioo] at hx
    obtain ⟨⟨hax, hxc⟩, hcut⟩ := hx
    rcases hcut with hz | ⟨h1, hz⟩ | ⟨t, ht | ht⟩
    · exact mem_union_left _ (mem_union_left _ (by simp [Zw, hz]; omega))
    · refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x - 1, ?_, by omega⟩))
      simp [Zw, hz]; omega
    · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨t, mem_univ _, ht⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨t, mem_univ _, ht⟩))
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  have h1 := card_union_le Zw (Zw.image (· + 1))
  have h2 := card_image_le (s := Zw) (f := (· + 1))
  have h3 := card_union_le ((univ : Finset (Fin C.T)).image C.st)
    ((univ : Finset (Fin C.T)).image (fun t => C.st t + C.len t))
  have h4 := card_image_le (s := (univ : Finset (Fin C.T))) (f := C.st)
  have h5 := card_image_le (s := (univ : Finset (Fin C.T))) (f := fun t => C.st t + C.len t)
  simp only [card_univ, Fintype.card_fin] at h4 h5
  omega

/-- **Window factor.** The block list `mkB` of a window `[a, a+M)` has
`8 b^{p'} ∏ segW ≤ 8 (b (3 + M log b))^{1 + 2 #(Z ∩ window) + 2T}`. -/
theorem window_factor_le (C : TwCyl) {b : ℕ} (hb : 1 ≤ b) (hd : C.Disj) (a M : ℕ) :
    C.TCompat b a (mkB C b (a + M) M a) ∧ totLen (mkB C b (a + M) M a) = M ∧
    8 * (b : ℝ) ^ (winZ C.Z a M).card * ((mkB C b (a + M) M a).map (segW b)).prod ≤
      8 * ((b : ℝ) * (3 + (M : ℝ) * Real.log b)) ^
        (1 + 2 * (C.Z.filter (fun z => a ≤ z ∧ z < a + M)).card + 2 * C.T) := by
  have htc := mkB_tcompat C (b := b) (c := a + M) hd M a (by omega) (by omega)
  rw [show a + M - a = M by omega] at htc
  refine ⟨htc.1, htc.2, ?_⟩
  set bs := mkB C b (a + M) M a
  have hlenB : bs.length ≤ 1 + 2 * (C.Z.filter (fun z => a ≤ z ∧ z < a + M)).card + 2 * C.T := by
    have h1 : bs.length ≤ 1 + ((Ioo a (a + M)).filter (IsCut C)).card := length_mkB_le C b (a + M) M a
    have h2 := card_cut_le C a (a + M)
    omega
  have hZ := card_winZ_le C hd a bs htc.1
  rw [htc.2] at hZ
  have hnp := npres_le_length bs
  have hW := prod_segW_le hb M bs htc.2.le
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hM : 1 ≤ 3 + (M : ℝ) * Real.log b := by nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have hbM : 1 ≤ (b : ℝ) * (3 + (M : ℝ) * Real.log b) := by nlinarith
  calc 8 * (b : ℝ) ^ (winZ C.Z a M).card * (bs.map (segW b)).prod
      ≤ 8 * (b : ℝ) ^ bs.length * (3 + (M : ℝ) * Real.log b) ^ bs.length := by
        apply mul_le_mul _ hW (segW_prod_nonneg hb bs) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (hZ.trans hnp)) (by norm_num)
    _ = 8 * ((b : ℝ) * (3 + (M : ℝ) * Real.log b)) ^ bs.length := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbM hlenB) (by norm_num)

/-! ## Grid blocks inside single segments -/

/-- Grid block `j` (`[a + j l, a + (j+1) l)`) is good: no prescribed position, no run boundary
strictly inside. -/
def GoodBlk (C : TwCyl) (a l j : ℕ) : Prop :=
  (∀ k < l, a + j * l + k ∉ C.Z) ∧
    ∀ t : Fin C.T, ¬ (a + j * l < C.st t ∧ C.st t < a + j * l + l) ∧
      ¬ (a + j * l < C.st t + C.len t ∧ C.st t + C.len t < a + j * l + l)

instance (C : TwCyl) (a l : ℕ) : DecidablePred (GoodBlk C a l) := fun j => by
  unfold GoodBlk; infer_instance

lemma insideSeg_of_good (C : TwCyl) {m a l j : ℕ} (hm : a + j * l + l ≤ m)
    (hg : GoodBlk C a l j) : C.InsideSeg m (a + j * l) l := by
  set i := a + j * l
  refine ⟨fun k hk => ⟨by omega, hg.1 k hk⟩, ?_⟩
  by_cases hex : ∃ t : Fin C.T, C.inR t i
  · obtain ⟨t, ht⟩ := hex
    refine Or.inl ⟨t, ht.1, ?_⟩
    by_contra hcon; push Not at hcon
    exact (hg.2 t).2 ⟨ht.2, hcon⟩
  · push Not at hex
    refine Or.inr fun t k hk hin => ?_
    have hnot := hex t
    unfold TwCyl.inR at hin hnot
    have hst : i < C.st t := by
      by_contra hcon; push Not at hcon; exact hnot ⟨hcon, by omega⟩
    exact (hg.2 t).1 ⟨hst, by omega⟩

/-- **Grid blocks.** On `[a, a + J l) ⊆ [0, m)`, the good grid blocks are disjoint `l`-blocks
inside single segments, and at most `#(Z ∩ [a, a+Jl)) + 2T` grid blocks are bad. -/
theorem exists_grid_blocks (C : TwCyl) {m a l J : ℕ} (hl : 1 ≤ l) (hfit : a + J * l ≤ m) :
    ∃ S : Finset ℕ, (∀ i ∈ S, C.InsideSeg m i l) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → i + l ≤ j ∨ j + l ≤ i) ∧
      J ≤ S.card + ((C.Z.filter (fun z => a ≤ z ∧ z < a + J * l)).card + 2 * C.T) := by
  set good := (range J).filter (GoodBlk C a l)
  set bad := (range J).filter (fun j => ¬ GoodBlk C a l j)
  have hinj : Set.InjOn (fun j => a + j * l) good := by
    intro x _ y _ h
    have h' : a + x * l = a + y * l := h
    exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel h')
  refine ⟨good.image (fun j => a + j * l), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    obtain ⟨hjJ, hg⟩ := mem_filter.mp hj
    have : (j + 1) * l ≤ J * l := Nat.mul_le_mul_right l (mem_range.mp hjJ)
    exact insideSeg_of_good C (by nlinarith) hg
  · intro i hi i' hi' hne
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    obtain ⟨j', _, rfl⟩ := mem_image.mp hi'
    rcases lt_trichotomy j j' with h | h | h
    · left; have : (j + 1) * l ≤ j' * l := Nat.mul_le_mul_right l h; nlinarith
    · exact absurd (by rw [h]) hne
    · right; have : (j' + 1) * l ≤ j * l := Nat.mul_le_mul_right l h; nlinarith
  · rw [card_image_of_injOn hinj]
    set Zw := C.Z.filter (fun z => a ≤ z ∧ z < a + J * l)
    set X := Zw ∪ ((univ : Finset (Fin C.T)).image C.st ∪
        (univ : Finset (Fin C.T)).image (fun t => C.st t + C.len t))
    have hdiv : ∀ j k, k < l → (a + j * l + k - a) / l = j := by
      intro j k hk
      rw [show a + j * l + k - a = l * j + k by rw [Nat.mul_comm]; omega,
        Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero]
    have hbad : bad ⊆ X.image (fun x => (x - a) / l) := by
      intro j hj
      obtain ⟨hjJ, hng⟩ := mem_filter.mp hj
      have hjJ' : (j + 1) * l ≤ J * l := Nat.mul_le_mul_right l (mem_range.mp hjJ)
      unfold GoodBlk at hng
      rw [not_and_or] at hng
      rcases hng with h | h
      · push Not at h
        obtain ⟨k, hk, hz⟩ := h
        refine mem_image.mpr ⟨a + j * l + k, mem_union_left _ ?_, hdiv j k hk⟩
        simp only [Zw, mem_filter]; exact ⟨hz, by omega, by nlinarith⟩
      · rw [not_forall] at h
        obtain ⟨t, ht⟩ := h
        rw [not_and_or, not_not, not_not] at ht
        by_cases h1 : a + j * l < C.st t ∧ C.st t < a + j * l + l
        · refine mem_image.mpr ⟨C.st t, mem_union_right _ (mem_union_left _
            (mem_image.mpr ⟨t, mem_univ _, rfl⟩)), ?_⟩
          have := hdiv j (C.st t - (a + j * l)) (by omega)
          rwa [show a + j * l + (C.st t - (a + j * l)) = C.st t by omega] at this
        · have h2 := ht.resolve_left h1
          refine mem_image.mpr ⟨C.st t + C.len t, mem_union_right _ (mem_union_right _
            (mem_image.mpr ⟨t, mem_univ _, rfl⟩)), ?_⟩
          have := hdiv j (C.st t + C.len t - (a + j * l)) (by omega)
          rwa [show a + j * l + (C.st t + C.len t - (a + j * l)) = C.st t + C.len t by omega]
            at this
    have hcb : bad.card ≤ Zw.card + 2 * C.T := by
      refine (card_le_card hbad).trans (card_image_le.trans ?_)
      refine (card_union_le _ _).trans ?_
      have h3 := card_union_le ((univ : Finset (Fin C.T)).image C.st)
        ((univ : Finset (Fin C.T)).image (fun t => C.st t + C.len t))
      have h4 := card_image_le (s := (univ : Finset (Fin C.T))) (f := C.st)
      have h5 := card_image_le (s := (univ : Finset (Fin C.T))) (f := fun t => C.st t + C.len t)
      simp only [card_univ, Fintype.card_fin] at h4 h5
      omega
    have hsplit : good.card + bad.card = J := by
      rw [← card_range J]; exact card_filter_add_card_filter_not _
    omega

end D1220.EB
