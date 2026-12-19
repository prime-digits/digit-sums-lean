import DigitSums.H4P.SpecHL

/-!
# H4P_UrDualElim — Simultaneous `r`-step physical-space dual-function elimination (`lem:dual-insert`)

Paper: `H4-final-v7.5.tex`, Section 4, Lemma `lem:dual-insert` (lines 425–452).

This module proves **unconditionally** (standard Lean 4 axioms only, zero `sorry`):
1. **Coordinate-peeling identities** for `H4P.SpecHL.dualFn` (`dualFn_succ_eq`,
   `norm_dualHead_le_one`, `dualTail_mul_conj`).
2. **Fejér weight properties** (`fejerWeight_nonneg`, `avg_diff_eq_fejer_sum`,
   `avg_diff_eq_fejer_sum_real`, `fejerWeight_sum_eq_one`).
3. **Single-step simultaneous elimination (`simul_dual_step_bound`)**: eliminates one dual
   coordinate `(h_0^{(1)}, …, h_0^{(m)}) ∈ (ℤ/Mℤ)^m` across ALL `m` copies of `U^{r+1}` dual
   functions simultaneously by averaging shifts `y ↦ y + t` (`t ∈ [0, J)`) and performing the
   simultaneous bijective translation `u_i = a_i + b_i(y + t) + h_0^{(i)} (mod M)`, incurring only
   the exact multiplicative factor `1 + (J - 1) / Y` (independent of `M`) and reducing order
   `r + 1` to order `r` on `1`-bounded differenced functions
   `g̃_i(x) = g_i(x) * conj(g_i(x + b_i s))`.
4. **Full `r`-step simultaneous elimination (`dual_insert_simultaneous_elim`)**: by induction on `r`,
   eliminates all `m` copies of `1`-bounded `U^r` dual functions simultaneously in `r` steps,
   bounding the `2^r`-th power of the normalized average by `(1 + (J - 1)/Y)^{2^r - 1}` times the
   Fejér-weighted `r`-dimensional cube average of `A`, with **zero dependence on `M`** and **zero
   additive error**.
5. **Rule 25 falsifier (`boundary_factor_sharp_at_Y1`)**: at `Y = 1, J = 2, r = 1`, the LHS equals
   `1` while the unscaled Fejér-weighted cube average equals `1/2`, proving that the boundary
   factor `(1 + (J - 1)/Y)^{2^r - 1}` cannot be dropped and is sharp.
-/

open Finset BigOperators

namespace H4P.HL.UR

open H4P.SpecHL

/-! ### Basic helpers for `Bool` tuples, `conjPow`, `cubeWeight`, and `dotZ` -/

/-- Non-dependent `Fin.cons` embedding for `Bool` tuples. -/
def consBool {r : ℕ} (b : Bool) : (Fin r → Bool) ↪ (Fin (r + 1) → Bool) where
  toFun ω' := @Fin.cons r (fun _ => Bool) b ω'
  inj' ω₁ ω₂ h := by
    funext i
    have hi := congr_fun h i.succ
    simpa using hi

@[simp] lemma consBool_zero {r : ℕ} (b : Bool) (ω' : Fin r → Bool) :
    consBool b ω' 0 = b := rfl

@[simp] lemma consBool_succ {r : ℕ} (b : Bool) (ω' : Fin r → Bool) (i : Fin r) :
    consBool b ω' i.succ = ω' i := rfl

lemma conjPow_mul (k : ℕ) (z w : ℂ) :
    conjPow k (z * w) = conjPow k z * conjPow k w := by
  unfold conjPow
  split_ifs
  · rfl
  · exact map_mul (starRingEnd ℂ) z w

lemma conjPow_prod {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → ℂ) :
    conjPow k (∏ i ∈ s, f i) = ∏ i ∈ s, conjPow k (f i) := by
  unfold conjPow
  split_ifs
  · rfl
  · exact map_prod (starRingEnd ℂ) f s

lemma conjPow_conj (k : ℕ) (z : ℂ) :
    conjPow k (starRingEnd ℂ z) = starRingEnd ℂ (conjPow k z) := by
  unfold conjPow
  split_ifs <;> rfl

lemma conjPow_add (k l : ℕ) (z : ℂ) :
    conjPow (k + l) z = conjPow k (conjPow l z) := by
  unfold conjPow
  by_cases hk : Even k <;> by_cases hl : Even l
  · have hkl : Even (k + l) := hk.add hl
    simp [hk, hl, hkl]
  · have hkl : ¬ Even (k + l) := by
      rw [Nat.even_add]; exact fun h => hl (h.mp hk)
    simp [hk, hl, hkl]
  · have hkl : ¬ Even (k + l) := by
      rw [Nat.even_add]; exact fun h => hk (h.mpr hl)
    simp [hk, hl, hkl]
  · have hkl : Even (k + l) := by
      rw [Nat.even_add]; exact ⟨fun h => (hk h).elim, fun h => (hl h).elim⟩
    simp [hk, hl, hkl]

lemma norm_conjPow (k : ℕ) (z : ℂ) : ‖conjPow k z‖ = ‖z‖ := by
  unfold conjPow
  split_ifs
  · rfl
  · exact Complex.norm_conj z

lemma cubeWeight_cons_false {r : ℕ} (ω' : Fin r → Bool) :
    cubeWeight (consBool false ω') = cubeWeight ω' := by
  unfold cubeWeight
  have h : (Finset.univ.filter (fun i : Fin (r + 1) => consBool false ω' i = true)) =
      (Finset.univ.filter (fun j : Fin r => ω' j = true)).map (Fin.succEmb r) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp [Fin.succEmb]
  rw [h, Finset.card_map]

lemma cubeWeight_cons_true {r : ℕ} (ω' : Fin r → Bool) :
    cubeWeight (consBool true ω') = cubeWeight ω' + 1 := by
  unfold cubeWeight
  have h : (Finset.univ.filter (fun i : Fin (r + 1) => consBool true ω' i = true)) =
      insert (0 : Fin (r + 1))
        ((Finset.univ.filter (fun j : Fin r => ω' j = true)).map (Fin.succEmb r)) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp [Fin.succEmb]
  rw [h, Finset.card_insert_of_notMem, Finset.card_map, add_comm]
  simp [Fin.succEmb]

lemma dotZ_cons_false {r M : ℕ} (ω' : Fin r → Bool) (h₀ : ZMod M) (h' : Fin r → ZMod M) :
    dotZ (consBool false ω') (@Fin.cons r (fun _ => ZMod M) h₀ h') = dotZ ω' h' := by
  unfold dotZ
  rw [Fin.sum_univ_succ]
  simp

lemma dotZ_cons_true {r M : ℕ} (ω' : Fin r → Bool) (h₀ : ZMod M) (h' : Fin r → ZMod M) :
    dotZ (consBool true ω') (@Fin.cons r (fun _ => ZMod M) h₀ h') = h₀ + dotZ ω' h' := by
  unfold dotZ
  rw [Fin.sum_univ_succ]
  simp

/-! ### Coordinate peeling for `dualFn` -/

/-- The `ω₀ = false` (tail) part of the `U^{r+1}` dual product, independent of `h₀`. -/
noncomputable def dualTail (r M : ℕ) (g : ZMod M → ℂ) (h' : Fin r → ZMod M) (n : ZMod M) : ℂ :=
  ∏ ω' ∈ Finset.univ.filter (fun ω' : Fin r → Bool => ω' ≠ fun _ => false),
    conjPow (cubeWeight ω') (g (n + dotZ ω' h'))

/-- The `ω₀ = true` (head) part of the `U^{r+1}` dual product, depending on `n, h₀` only
through `u = n + h₀`. -/
noncomputable def dualHead (r M : ℕ) (g : ZMod M → ℂ) (h' : Fin r → ZMod M) (u : ZMod M) : ℂ :=
  ∏ ω' : Fin r → Bool, conjPow (cubeWeight ω' + 1) (g (u + dotZ ω' h'))

lemma prod_norm_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, norm_mul]
    calc ‖f a‖ * ‖∏ i ∈ s, f i‖
        ≤ 1 * 1 := mul_le_mul (hf a (mem_insert_self a s))
          (ih fun i hi => hf i (mem_insert_of_mem hi)) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma norm_dualHead_le_one (r M : ℕ) (g : ZMod M → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (h' : Fin r → ZMod M) (u : ZMod M) : ‖dualHead r M g h' u‖ ≤ 1 := by
  unfold dualHead
  exact prod_norm_le_one _ _ fun ω' _ => by rw [norm_conjPow]; exact hg _

lemma dualTail_mul_conj (r M : ℕ) (g : ZMod M → ℂ) (h' : Fin r → ZMod M) (n c : ZMod M) :
    dualTail r M g h' n * starRingEnd ℂ (dualTail r M g h' (n + c)) =
      dualTail r M (fun x => g x * starRingEnd ℂ (g (x + c))) h' n := by
  unfold dualTail
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω' _ => ?_
  rw [conjPow_mul, conjPow_conj, add_right_comm]

lemma dualFn_zero (M : ℕ) [NeZero M] (g : ZMod M → ℂ) (n : ZMod M) :
    dualFn 0 M g n = 1 := by
  unfold dualFn
  have hfilt : (Finset.univ.filter (fun ω : Fin 0 → Bool => ω ≠ fun _ => false)) = ∅ := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_not]
    funext i; exact Fin.elim0 i
  rw [hfilt]
  simp

lemma dualFn_eq_avg_dualTail (r M : ℕ) [NeZero M] (g : ZMod M → ℂ) (n : ZMod M) :
    dualFn r M g n = ((M : ℂ) ^ r)⁻¹ * ∑ h' : Fin r → ZMod M, dualTail r M g h' n := rfl

lemma bool_univ_split (r : ℕ) :
    (Finset.univ : Finset (Fin (r + 1) → Bool)) =
      (Finset.univ.map (consBool (r := r) false)) ∪ (Finset.univ.map (consBool (r := r) true)) := by
  ext ω
  simp only [mem_univ, mem_union, mem_map, true_and, true_iff]
  cases h0 : ω 0
  · left; refine ⟨Fin.tail ω, ?_⟩
    funext i; refine Fin.cases h0.symm (fun _ => rfl) i
  · right; refine ⟨Fin.tail ω, ?_⟩
    funext i; refine Fin.cases h0.symm (fun _ => rfl) i

lemma bool_cons_disjoint (r : ℕ) (s₁ s₂ : Finset (Fin r → Bool)) :
    Disjoint (s₁.map (consBool false)) (s₂.map (consBool true)) := by
  rw [Finset.disjoint_left]
  intro ω h1 h2
  simp only [mem_map] at h1 h2
  rcases h1 with ⟨ω1, _, rfl⟩
  rcases h2 with ⟨ω2, _, h2⟩
  have := congr_fun h2 0
  simp at this

/-- Exact coordinate peeling of `dualFn (r + 1)` into `h' : Fin r → ZMod M` and `h₀ : ZMod M`. -/
theorem dualFn_succ_eq (r M : ℕ) [NeZero M] (g : ZMod M → ℂ) (n : ZMod M) :
    dualFn (r + 1) M g n =
      ((M : ℂ) ^ r)⁻¹ * ∑ h' : Fin r → ZMod M,
        dualTail r M g h' n * (((M : ℂ)⁻¹) * ∑ h₀ : ZMod M, dualHead r M g h' (n + h₀)) := by
  unfold dualFn
  have hsum : (∑ h : Fin (r + 1) → ZMod M,
      ∏ ω ∈ Finset.univ.filter (fun ω : Fin (r + 1) → Bool => ω ≠ fun _ => false),
        conjPow (cubeWeight ω) (g (n + dotZ ω h))) =
      ∑ h' : Fin r → ZMod M, ∑ h₀ : ZMod M,
        dualTail r M g h' n * dualHead r M g h' (n + h₀) := by
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) => ZMod M))]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h₀ _ => ?_
    have hsplit : (Finset.univ.filter (fun ω : Fin (r + 1) → Bool => ω ≠ fun _ => false)) =
        ((Finset.univ.filter (fun ω' : Fin r → Bool => ω' ≠ fun _ => false)).map (consBool false)) ∪
        (Finset.univ.map (consBool true)) := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_map]
      constructor
      · intro hne
        cases h0 : ω 0
        · left
          refine ⟨Fin.tail ω, ?_, ?_⟩
          · intro htail
            apply hne
            funext i
            refine Fin.cases h0 (fun j => congr_fun htail j) i
          · funext i
            refine Fin.cases h0.symm (fun _ => rfl) i
        · right
          refine ⟨Fin.tail ω, ?_⟩
          funext i
          refine Fin.cases h0.symm (fun _ => rfl) i
      · rintro (⟨ω', hω', rfl⟩ | ⟨ω', rfl⟩)
        · intro heq
          apply hω'
          funext j
          have := congr_fun heq j.succ
          simpa using this
        · intro heq
          have := congr_fun heq 0
          simp at this
    rw [hsplit, Finset.prod_union (bool_cons_disjoint r _ _), Finset.prod_map, Finset.prod_map]
    unfold dualTail dualHead
    congr 1
    · refine Finset.prod_congr rfl fun ω' _ => ?_
      change conjPow (cubeWeight (consBool false ω'))
          (g (n + dotZ (consBool false ω') (@Fin.cons r (fun _ => ZMod M) h₀ h'))) = _
      rw [cubeWeight_cons_false, dotZ_cons_false]
    · refine Finset.prod_congr rfl fun ω' _ => ?_
      change conjPow (cubeWeight (consBool true ω'))
          (g (n + dotZ (consBool true ω') (@Fin.cons r (fun _ => ZMod M) h₀ h'))) = _
      rw [cubeWeight_cons_true, dotZ_cons_true, add_assoc]
  rw [hsum, pow_succ, mul_inv]
  simp_rw [← Finset.mul_sum]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h' _ => by ring

/-! ### Fejér weight `w_J(s) = J⁻¹ (1 - |s|/J)_+` -/

/-- The discrete Fejér weight on `ℤ`: `w_J(s) = J⁻² · #{(t, t') ∈ [0, J)² : t' - t = s}`. -/
noncomputable def fejerWeight (J : ℕ) (s : ℤ) : ℝ :=
  if |s| < (J : ℤ) then ((J : ℝ) - (|s| : ℝ)) / (J : ℝ) ^ 2 else 0

lemma fejerWeight_nonneg (J : ℕ) (s : ℤ) : 0 ≤ fejerWeight J s := by
  unfold fejerWeight
  split_ifs with h
  · have hle : (|s| : ℝ) ≤ (J : ℝ) := by exact_mod_cast le_of_lt h
    exact div_nonneg (sub_nonneg.2 hle) (sq_nonneg _)
  · exact le_rfl

/-- Exact identity relating a double average over `t, t' ∈ [0, J)` to a Fejér-weighted sum over
`s ∈ (-J, J)`. -/
theorem avg_diff_eq_fejer_sum (J : ℕ) (hJ : 1 ≤ J) (F : ℤ → ℂ) :
    ((J : ℂ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J, F (t' - t) =
      ∑ s ∈ Ioo (-(J : ℤ)) J, (fejerWeight J s : ℂ) * F s := by
  have hJ0C : (J : ℂ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
  have hgroup : (∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J, F (t' - t)) =
      ∑ s ∈ Ioo (-(J : ℤ)) J,
        (((Ico (0 : ℤ) J).filter (fun t => t + s ∈ Ico (0 : ℤ) J)).card : ℂ) * F s := by
    rw [← Finset.sum_product']
    have hmaps : ∀ p ∈ Ico (0 : ℤ) J ×ˢ Ico (0 : ℤ) J, p.2 - p.1 ∈ Ioo (-(J : ℤ)) J := by
      intro p hp
      simp only [mem_product, mem_Ico] at hp
      simp only [mem_Ioo]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hcard : ((Ico (0 : ℤ) J ×ˢ Ico (0 : ℤ) J).filter (fun p => p.2 - p.1 = s)).card =
        ((Ico (0 : ℤ) J).filter (fun t => t + s ∈ Ico (0 : ℤ) J)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_product, mem_Ico] at hp ⊢
        omega
      · intro p1 hp1 p2 hp2 h1
        simp only [mem_filter, mem_product, mem_Ico] at hp1 hp2
        ext
        · exact h1
        · omega
      · intro t ht
        simp only [mem_filter, mem_Ico] at ht
        refine ⟨(t, t + s), ?_, rfl⟩
        simp only [mem_filter, mem_product, mem_Ico]
        omega
    have hconst : ∑ p ∈ (Ico (0 : ℤ) J ×ˢ Ico (0 : ℤ) J).filter (fun p => p.2 - p.1 = s),
        F (p.2 - p.1) =
        (((Ico (0 : ℤ) J ×ˢ Ico (0 : ℤ) J).filter (fun p => p.2 - p.1 = s)).card : ℂ) * F s := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [mem_filter] at hp
      rw [hp.2]
    rw [hconst, hcard]
  rw [hgroup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [mem_Ioo] at hs
  have habs : |s| < (J : ℤ) := abs_lt.2 hs
  have hcard_eq : (((Ico (0 : ℤ) J).filter (fun t => t + s ∈ Ico (0 : ℤ) J)).card : ℝ) =
      (J : ℝ) - (|s| : ℝ) := by
    have hset : (Ico (0 : ℤ) J).filter (fun t => t + s ∈ Ico (0 : ℤ) J) =
        Ico (max (0 : ℤ) (-s)) (min (J : ℤ) ((J : ℤ) - s)) := by
      ext t
      simp only [mem_filter, mem_Ico, max_le_iff, lt_min_iff]
      omega
    rw [hset, Int.card_Ico]
    have h1 : (min (J : ℤ) ((J : ℤ) - s) - max (0 : ℤ) (-s)).toNat =
        ((J : ℤ) - |s|).toNat := by
      congr 1
      rcases le_or_gt 0 s with hs0 | hs0
      · rw [abs_of_nonneg hs0, min_eq_right (by omega), max_eq_left (by omega)]; ring
      · rw [abs_of_neg hs0, min_eq_left (by omega), max_eq_right (by omega)]
    rw [h1]
    have hnn : 0 ≤ (J : ℤ) - |s| := by omega
    have hcast : (((J : ℤ) - |s|).toNat : ℤ) = (J : ℤ) - |s| := Int.toNat_of_nonneg hnn
    exact_mod_cast hcast
  unfold fejerWeight
  simp only [habs, ↓reduceIte]
  have hcardC : (((Ico (0 : ℤ) J).filter (fun t => t + s ∈ Ico (0 : ℤ) J)).card : ℂ) =
      ((J : ℂ) - ((|s| : ℝ) : ℂ)) := by
    exact_mod_cast hcard_eq
  rw [hcardC]
  push_cast
  field_simp [hJ0C]

theorem avg_diff_eq_fejer_sum_real (J : ℕ) (hJ : 1 ≤ J) (F : ℤ → ℝ) :
    ((J : ℝ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J, F (t' - t) =
      ∑ s ∈ Ioo (-(J : ℤ)) J, fejerWeight J s * F s := by
  have h := avg_diff_eq_fejer_sum J hJ (fun s => (F s : ℂ))
  have hre := congr_arg Complex.re h
  have hlhs : ((((J : ℂ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J, (F (t' - t) : ℂ))).re =
      ((J : ℝ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J, F (t' - t) := by
    have : (((((J : ℝ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J, F (t' - t)) : ℝ) : ℂ) =
        ((J : ℂ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J, (F (t' - t) : ℂ) := by
      push_cast; rfl
    rw [← this, Complex.ofReal_re]
  have hrhs : (∑ s ∈ Ioo (-(J : ℤ)) J, (fejerWeight J s : ℂ) * (F s : ℂ)).re =
      ∑ s ∈ Ioo (-(J : ℤ)) J, fejerWeight J s * F s := by
    have : ((∑ s ∈ Ioo (-(J : ℤ)) J, fejerWeight J s * F s : ℝ) : ℂ) =
        ∑ s ∈ Ioo (-(J : ℤ)) J, (fejerWeight J s : ℂ) * (F s : ℂ) := by
      push_cast; rfl
    rw [← this, Complex.ofReal_re]
  linarith

lemma fejerWeight_sum_eq_one (J : ℕ) (hJ : 1 ≤ J) :
    ∑ s ∈ Ioo (-(J : ℤ)) J, fejerWeight J s = 1 := by
  have h := avg_diff_eq_fejer_sum J hJ (fun _ => (1 : ℂ))
  have hJ0 : (J : ℂ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
  have hcard : (Ico (0 : ℤ) J).card = J := by simp
  simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one] at h
  have hlhs : ((J : ℂ) ^ 2)⁻¹ * ((J : ℂ) * (J : ℂ)) = 1 := by field_simp [hJ0]
  rw [hlhs] at h
  have hre := congr_arg Complex.re h
  simpa using hre.symm

/-! ### Simultaneous `r`-step physical-space dual-function elimination -/

/-- Product of `m` copies of (optionally conjugated) `U^r` dual functions evaluated at affine
arguments `a i + b i * y (mod M)`. -/
noncomputable def dualProd (r M m : ℕ) [NeZero M] (g : Fin m → ZMod M → ℂ) (ε : Fin m → ℕ)
    (a b : Fin m → ZMod M) (y : ℤ) : ℂ :=
  ∏ i : Fin m, conjPow (ε i) (dualFn r M (g i) (a i + b i * (y : ZMod M)))

/-- The `m`-fold tail product for simultaneous peeling. -/
noncomputable def dualProdTail (r M m : ℕ) (g : Fin m → ZMod M → ℂ) (ε : Fin m → ℕ)
    (a b : Fin m → ZMod M) (y : ℤ) (h' : Fin m → Fin r → ZMod M) : ℂ :=
  ∏ i : Fin m, conjPow (ε i) (dualTail r M (g i) (h' i) (a i + b i * (y : ZMod M)))

/-- The `m`-fold head product for simultaneous peeling (independent of `y` and `t` after
bijective translation). -/
noncomputable def dualProdHead (r M m : ℕ) (g : Fin m → ZMod M → ℂ) (ε : Fin m → ℕ)
    (h' : Fin m → Fin r → ZMod M) (u : Fin m → ZMod M) : ℂ :=
  ∏ i : Fin m, conjPow (ε i) (dualHead r M (g i) (h' i) (u i))

/-- The `r`-dimensional cube product of `A : ℤ → ℂ` at base `y` and steps `s : Fin r → ℤ`. -/
noncomputable def cubeProdZ {r : ℕ} (A : ℤ → ℂ) (y : ℤ) (s : Fin r → ℤ) : ℂ :=
  ∏ ω : Fin r → Bool, conjPow (cubeWeight ω) (A (y + ∑ j : Fin r, if ω j then s j else 0))

lemma norm_dualProdHead_le_one (r M m : ℕ) (g : Fin m → ZMod M → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1)
    (ε : Fin m → ℕ) (h' : Fin m → Fin r → ZMod M) (u : Fin m → ZMod M) :
    ‖dualProdHead r M m g ε h' u‖ ≤ 1 := by
  unfold dualProdHead
  exact prod_norm_le_one _ _ fun i _ => by
    rw [norm_conjPow]; exact norm_dualHead_le_one r M (g i) (hg i) (h' i) (u i)

lemma dualProd_succ_expand (r M m : ℕ) [NeZero M] (g : Fin m → ZMod M → ℂ) (ε : Fin m → ℕ)
    (a b : Fin m → ZMod M) (z : ℤ) :
    dualProd (r + 1) M m g ε a b z =
      ((M : ℂ) ^ (m * r))⁻¹ * ∑ h' : Fin m → Fin r → ZMod M,
        dualProdTail r M m g ε a b z h' *
          (((M : ℂ) ^ m)⁻¹ * ∑ u : Fin m → ZMod M, dualProdHead r M m g ε h' u) := by
  unfold dualProd dualProdTail dualProdHead
  simp_rw [dualFn_succ_eq]
  have h1 : ∀ i : Fin m,
      conjPow (ε i) (((M : ℂ) ^ r)⁻¹ * ∑ h'i : Fin r → ZMod M,
        dualTail r M (g i) h'i (a i + b i * (z : ZMod M)) *
          ((M : ℂ)⁻¹ * ∑ h₀ : ZMod M,
            dualHead r M (g i) h'i (a i + b i * (z : ZMod M) + h₀))) =
      ((M : ℂ) ^ r)⁻¹ * ∑ h'i : Fin r → ZMod M,
        conjPow (ε i) (dualTail r M (g i) h'i (a i + b i * (z : ZMod M))) *
          ((M : ℂ)⁻¹ * ∑ ui : ZMod M, conjPow (ε i) (dualHead r M (g i) h'i ui)) := by
    intro i
    have hre : ∀ h'i,
        (∑ h₀ : ZMod M, dualHead r M (g i) h'i (a i + b i * (z : ZMod M) + h₀)) =
        ∑ ui : ZMod M, dualHead r M (g i) h'i ui := fun h'i =>
      Equiv.sum_comp (Equiv.addLeft (a i + b i * (z : ZMod M)))
        (fun ui => dualHead r M (g i) h'i ui)
    simp_rw [hre]
    unfold conjPow
    split_ifs
    · rfl
    · simp only [map_mul, map_inv₀, map_pow, map_natCast, map_sum]
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← inv_pow, ← pow_mul, mul_comm r m, inv_pow]
  congr 1
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow]
  congr 1
  rw [Fintype.prod_sum]

lemma dualProdTail_avg_mul_conj (r M m : ℕ) [NeZero M] (g : Fin m → ZMod M → ℂ) (ε : Fin m → ℕ)
    (a b : Fin m → ZMod M) (y t t' : ℤ) :
    ((M : ℂ) ^ (m * r))⁻¹ * ∑ h' : Fin m → Fin r → ZMod M,
      dualProdTail r M m g ε a b (y + t) h' *
        starRingEnd ℂ (dualProdTail r M m g ε a b (y + t') h') =
    dualProd r M m
      (fun i x => g i x * starRingEnd ℂ (g i (x + b i * ((t' - t : ℤ) : ZMod M))))
      ε a b (y + t) := by
  have hT : ∀ h', dualProdTail r M m g ε a b (y + t) h' *
      starRingEnd ℂ (dualProdTail r M m g ε a b (y + t') h') =
      ∏ i : Fin m, conjPow (ε i) (dualTail r M
        (fun x => g i x * starRingEnd ℂ (g i (x + b i * ((t' - t : ℤ) : ZMod M))))
        (h' i) (a i + b i * ((y + t : ℤ) : ZMod M))) := by
    intro h'
    unfold dualProdTail
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have harg : a i + b i * ((y + t' : ℤ) : ZMod M) =
        (a i + b i * ((y + t : ℤ) : ZMod M)) + b i * ((t' - t : ℤ) : ZMod M) := by
      push_cast; ring
    rw [harg, ← conjPow_conj, ← conjPow_mul, dualTail_mul_conj]
  simp_rw [hT]
  unfold dualProd
  simp_rw [dualFn_eq_avg_dualTail]
  have hconj_pull : ∀ i : Fin m,
      conjPow (ε i) (((M : ℂ) ^ r)⁻¹ * ∑ h'i : Fin r → ZMod M,
        dualTail r M
          (fun x => g i x * starRingEnd ℂ (g i (x + b i * ((t' - t : ℤ) : ZMod M))))
          h'i (a i + b i * ((y + t : ℤ) : ZMod M))) =
      ((M : ℂ) ^ r)⁻¹ * ∑ h'i : Fin r → ZMod M,
        conjPow (ε i) (dualTail r M
          (fun x => g i x * starRingEnd ℂ (g i (x + b i * ((t' - t : ℤ) : ZMod M))))
          h'i (a i + b i * ((y + t : ℤ) : ZMod M))) := by
    intro i; unfold conjPow; split_ifs
    · rfl
    · simp only [map_mul, map_inv₀, map_pow, map_natCast, map_sum]
  simp_rw [hconj_pull]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  · rw [inv_pow, ← pow_mul, mul_comm]
  · rw [Fintype.prod_sum]

set_option maxHeartbeats 800000 in
/-- **Single-step simultaneous elimination (`simul_dual_step_bound`).**
Given `m` copies of `1`-bounded `U^{r+1}` dual functions at affine arguments `a_i + b_i y (mod M)`
and any `A : ℤ → ℂ` supported on `[0, Y)`, averaging over shifts `t ∈ [0, J)` and applying the
simultaneous bijective translation `u_i = a_i + b_i(y + t) + h_0^{(i)} (mod M)` on `(ℤ/Mℤ)^m`
eliminates all `m` copies of `h_0^{(i)}` simultaneously at multiplicative cost `1 + (J - 1) / Y`
(completely independent of `M`). -/
theorem simul_dual_step_bound (r M m : ℕ) [NeZero M] (Y J : ℕ) (hY : 1 ≤ Y) (hJ : 1 ≤ J)
    (A : ℤ → ℂ) (hAsupp : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → A y = 0)
    (g : Fin m → ZMod M → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1)
    (ε : Fin m → ℕ) (a b : Fin m → ZMod M) :
    ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, A y * dualProd (r + 1) M m g ε a b y‖ ^ 2 ≤
      (1 + ((J : ℝ) - 1) / (Y : ℝ)) *
        (((J : ℝ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J,
          ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y,
            (A y * starRingEnd ℂ (A (y + (t' - t)))) *
              dualProd r M m
                (fun i x => g i x * starRingEnd ℂ (g i (x + b i * ((t' - t : ℤ) : ZMod M))))
                ε a b y‖) := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hY0 : (Y : ℝ) ≠ 0 := by exact_mod_cast (by omega : Y ≠ 0)
  have hJ0C : (J : ℂ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
  set W : Finset ℤ := Ico (1 - (J : ℤ)) Y with hWdef
  have hWcard : (W.card : ℝ) = (Y : ℝ) + (J : ℝ) - 1 := by
    rw [hWdef, Int.card_Ico]
    have hnn : 0 ≤ (Y : ℤ) - (1 - (J : ℤ)) := by omega
    have hcast : (((Y : ℤ) - (1 - (J : ℤ))).toNat : ℤ) = (Y : ℤ) - (1 - (J : ℤ)) :=
      Int.toNat_of_nonneg hnn
    have hR : (((Y : ℤ) - (1 - (J : ℤ))).toNat : ℝ) = (Y : ℝ) - (1 - (J : ℝ)) := by
      exact_mod_cast hcast
    linarith
  have hshift : ∀ t ∈ Ico (0 : ℤ) J,
      (∑ y ∈ Ico (0 : ℤ) Y, A y * dualProd (r + 1) M m g ε a b y) =
      ∑ y ∈ W, A (y + t) * dualProd (r + 1) M m g ε a b (y + t) := by
    intro t ht
    simp only [mem_Ico] at ht
    have h1 : (∑ y ∈ Ico (0 : ℤ) Y, A y * dualProd (r + 1) M m g ε a b y) =
        ∑ y ∈ Ico (-t) ((Y : ℤ) - t), A (y + t) * dualProd (r + 1) M m g ε a b (y + t) := by
      refine Finset.sum_nbij' (fun y => y - t) (fun y => y + t) ?_ ?_ ?_ ?_ ?_
      · intro y hy; simp only [mem_Ico] at hy ⊢; omega
      · intro y hy; simp only [mem_Ico] at hy ⊢; omega
      · intro y _; ring
      · intro y _; ring
      · intro y _; simp
    rw [h1]
    refine Finset.sum_subset ?_ ?_
    · intro y hy; simp only [hWdef, mem_Ico] at hy ⊢; omega
    · intro y _ hnot
      have hnot0 : y + t ∉ Ico (0 : ℤ) Y := by
        simp only [mem_Ico] at hnot ⊢; omega
      rw [hAsupp (y + t) hnot0, zero_mul]
  set S : ℂ := ∑ y ∈ Ico (0 : ℤ) Y, A y * dualProd (r + 1) M m g ε a b y with hSdef
  have hS_avg : S = ((J : ℂ)⁻¹) * ∑ t ∈ Ico (0 : ℤ) J,
      ∑ y ∈ W, A (y + t) * dualProd (r + 1) M m g ε a b (y + t) := by
    have hsum_const : ∑ t ∈ Ico (0 : ℤ) J,
        ∑ y ∈ W, A (y + t) * dualProd (r + 1) M m g ε a b (y + t) = (J : ℂ) * S := by
      calc ∑ t ∈ Ico (0 : ℤ) J, ∑ y ∈ W, A (y + t) * dualProd (r + 1) M m g ε a b (y + t)
          = ∑ _t ∈ Ico (0 : ℤ) J, S := Finset.sum_congr rfl fun t ht => (hshift t ht).symm
        _ = (J : ℂ) * S := by simp [nsmul_eq_mul]
    rw [hsum_const, inv_mul_cancel_left₀ hJ0C]
  set C : ℤ → (Fin m → Fin r → ZMod M) → ℂ := fun y h' =>
    ((J : ℂ)⁻¹) * ∑ t ∈ Ico (0 : ℤ) J, A (y + t) * dualProdTail r M m g ε a b (y + t) h' with hCdef
  set Havg : (Fin m → Fin r → ZMod M) → ℂ := fun h' =>
    ((M : ℂ) ^ m)⁻¹ * ∑ u : Fin m → ZMod M, dualProdHead r M m g ε h' u with hHavgDef
  have hS_rew : S = ((M : ℂ) ^ (m * r))⁻¹ * ∑ h' : Fin m → Fin r → ZMod M,
      Havg h' * ∑ y ∈ W, C y h' := by
    rw [hS_avg]
    simp_rw [dualProd_succ_expand]
    have hstep1 : ∀ t ∈ Ico (0 : ℤ) J,
        (∑ y ∈ W, A (y + t) *
          (((M : ℂ) ^ (m * r))⁻¹ * ∑ h' : Fin m → Fin r → ZMod M,
            dualProdTail r M m g ε a b (y + t) h' * Havg h')) =
        ((M : ℂ) ^ (m * r))⁻¹ * ∑ h' : Fin m → Fin r → ZMod M,
          Havg h' * ∑ y ∈ W, A (y + t) * dualProdTail r M m g ε a b (y + t) h' := by
      intro t _
      have ha1 : ∀ y : ℤ, A (y + t) *
          (((M : ℂ) ^ (m * r))⁻¹ * ∑ h' : Fin m → Fin r → ZMod M,
            dualProdTail r M m g ε a b (y + t) h' * Havg h') =
          ((M : ℂ) ^ (m * r))⁻¹ * ∑ h' : Fin m → Fin r → ZMod M,
            (Havg h' * (A (y + t) * dualProdTail r M m g ε a b (y + t) h')) := by
        intro y
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h' _ => by ring
      simp_rw [ha1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h' _ => (Finset.mul_sum W _ (Havg h')).symm
    rw [Finset.sum_congr rfl hstep1, ← Finset.mul_sum, ← mul_assoc,
      mul_comm ((J : ℂ)⁻¹), mul_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((J : ℂ)⁻¹), mul_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
  have hHavg_le : ∀ h', ‖Havg h'‖ ≤ 1 := by
    intro h'
    rw [hHavgDef, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    calc ((M : ℝ) ^ m)⁻¹ * ‖∑ u : Fin m → ZMod M, dualProdHead r M m g ε h' u‖
        ≤ ((M : ℝ) ^ m)⁻¹ * ∑ u : Fin m → ZMod M, ‖dualProdHead r M m g ε h' u‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ((M : ℝ) ^ m)⁻¹ * ∑ _u : Fin m → ZMod M, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u _ => norm_dualProdHead_le_one r M m g hg ε h' u) (by positivity)
      _ = ((M : ℝ) ^ m)⁻¹ * (M : ℝ) ^ m := by simp
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero m hM0)
  have hS_norm_le : ‖S‖ ≤ ((M : ℝ) ^ (m * r))⁻¹ *
      ∑ h' : Fin m → Fin r → ZMod M, ∑ y ∈ W, ‖C y h'‖ := by
    rw [hS_rew, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h' _ => ?_)
    rw [norm_mul]
    calc ‖Havg h'‖ * ‖∑ y ∈ W, C y h'‖
        ≤ 1 * ‖∑ y ∈ W, C y h'‖ := mul_le_mul_of_nonneg_right (hHavg_le h') (norm_nonneg _)
      _ = ‖∑ y ∈ W, C y h'‖ := one_mul _
      _ ≤ ∑ y ∈ W, ‖C y h'‖ := norm_sum_le _ _
  have hCS : ‖S‖ ^ 2 ≤ (W.card : ℝ) * (((M : ℝ) ^ (m * r))⁻¹ *
      ∑ h' : Fin m → Fin r → ZMod M, ∑ y ∈ W, ‖C y h'‖ ^ 2) := by
    have hsq : ‖S‖ ^ 2 ≤ (((M : ℝ) ^ (m * r))⁻¹ *
        ∑ h' : Fin m → Fin r → ZMod M, ∑ y ∈ W, ‖C y h'‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hS_norm_le 2
    have hprod_sq : (∑ h' : Fin m → Fin r → ZMod M, ∑ y ∈ W, ‖C y h'‖) ^ 2 ≤
        ((M : ℝ) ^ (m * r) * (W.card : ℝ)) *
          (∑ h' : Fin m → Fin r → ZMod M, ∑ y ∈ W, ‖C y h'‖ ^ 2) := by
      have hcardP : ((Finset.univ ×ˢ W : Finset ((Fin m → Fin r → ZMod M) × ℤ)).card : ℝ) =
          (M : ℝ) ^ (m * r) * (W.card : ℝ) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_pi]
        simp [ZMod.card, pow_mul]
        left; rw [← pow_mul, ← pow_mul, mul_comm]
      rw [← Finset.sum_product', ← Finset.sum_product', ← hcardP]
      exact sq_sum_le_card_mul_sum_sq
    calc ‖S‖ ^ 2
        ≤ (((M : ℝ) ^ (m * r))⁻¹) ^ 2 *
            (∑ h' : Fin m → Fin r → ZMod M, ∑ y ∈ W, ‖C y h'‖) ^ 2 := by
          simpa [mul_pow] using hsq
      _ ≤ (((M : ℝ) ^ (m * r))⁻¹) ^ 2 *
            (((M : ℝ) ^ (m * r) * (W.card : ℝ)) *
              (∑ h' : Fin m → Fin r → ZMod M, ∑ y ∈ W, ‖C y h'‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod_sq (by positivity)
      _ = (W.card : ℝ) * (((M : ℝ) ^ (m * r))⁻¹ *
            ∑ h' : Fin m → Fin r → ZMod M, ∑ y ∈ W, ‖C y h'‖ ^ 2) := by
          have hMr : (M : ℝ) ^ (m * r) ≠ 0 := pow_ne_zero (m * r) hM0
          field_simp [hMr]
  -- Expand `∑ h' ∑ y ‖C y h'‖^2`
  have hexpand_sq : (((M : ℝ) ^ (m * r))⁻¹ *
      ∑ h' : Fin m → Fin r → ZMod M, ∑ y ∈ W, ‖C y h'‖ ^ 2) =
      ((((J : ℂ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J,
        ∑ y ∈ Ico (0 : ℤ) Y,
          (A y * starRingEnd ℂ (A (y + (t' - t)))) *
            dualProd r M m
              (fun i x => g i x * starRingEnd ℂ (g i (x + b i * ((t' - t : ℤ) : ZMod M))))
              ε a b y)).re := by
    have hlhs_re : (((M : ℝ) ^ (m * r))⁻¹ *
        ∑ h' : Fin m → Fin r → ZMod M, ∑ y ∈ W, ‖C y h'‖ ^ 2) =
        (((M : ℂ) ^ (m * r))⁻¹ *
          ∑ h' : Fin m → Fin r → ZMod M, ∑ y ∈ W, C y h' * starRingEnd ℂ (C y h')).re := by
      have hreal : ∀ h' y, ((‖C y h'‖ : ℂ) ^ 2) = C y h' * starRingEnd ℂ (C y h') := by
        intro h' y; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hcast : ((((M : ℝ) ^ (m * r))⁻¹ *
          ∑ h' : Fin m → Fin r → ZMod M, ∑ y ∈ W, ‖C y h'‖ ^ 2 : ℝ) : ℂ) =
          ((M : ℂ) ^ (m * r))⁻¹ *
            ∑ h' : Fin m → Fin r → ZMod M, ∑ y ∈ W, C y h' * starRingEnd ℂ (C y h') := by
        push_cast
        congr 1
        refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun y _ => hreal h' y
      rw [← hcast, Complex.ofReal_re]
    rw [hlhs_re]
    congr 1
    have hCsq : ∀ y h', C y h' * starRingEnd ℂ (C y h') =
        ((J : ℂ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J,
          (A (y + t) * starRingEnd ℂ (A (y + t'))) *
            (dualProdTail r M m g ε a b (y + t) h' *
              starRingEnd ℂ (dualProdTail r M m g ε a b (y + t') h')) := by
      intro y h'
      rw [hCdef, map_mul, map_inv₀, map_natCast, map_sum]
      rw [show ((J : ℂ)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, A (y + t) * dualProdTail r M m g ε a b (y + t) h') *
            ((J : ℂ)⁻¹ * ∑ t' ∈ Ico (0 : ℤ) J,
              starRingEnd ℂ (A (y + t') * dualProdTail r M m g ε a b (y + t') h')) =
          ((J : ℂ) ^ 2)⁻¹ * ((∑ t ∈ Ico (0 : ℤ) J, A (y + t) * dualProdTail r M m g ε a b (y + t) h') *
            (∑ t' ∈ Ico (0 : ℤ) J,
              starRingEnd ℂ (A (y + t') * dualProdTail r M m g ε a b (y + t') h'))) by ring]
      congr 1
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
      rw [map_mul]; ring
    simp_rw [hCsq, ← Finset.mul_sum]
    rw [← mul_assoc, mul_comm (((M : ℂ) ^ (m * r))⁻¹), mul_assoc]
    congr 1
    have hswap : ((M : ℂ) ^ (m * r))⁻¹ * ∑ h' : Fin m → Fin r → ZMod M,
        ∑ y ∈ W, ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J,
          (A (y + t) * starRingEnd ℂ (A (y + t'))) *
            (dualProdTail r M m g ε a b (y + t) h' *
              starRingEnd ℂ (dualProdTail r M m g ε a b (y + t') h')) =
        ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J, ∑ y ∈ W,
          (A (y + t) * starRingEnd ℂ (A (y + t'))) *
            (((M : ℂ) ^ (m * r))⁻¹ * ∑ h' : Fin m → Fin r → ZMod M,
              dualProdTail r M m g ε a b (y + t) h' *
                starRingEnd ℂ (dualProdTail r M m g ε a b (y + t') h')) := by
      rw [Finset.sum_comm]
      trans (∑ y ∈ W, ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J,
          (A (y + t) * starRingEnd ℂ (A (y + t'))) *
            (((M : ℂ) ^ (m * r))⁻¹ * ∑ h' : Fin m → Fin r → ZMod M,
              dualProdTail r M m g ε a b (y + t) h' *
                starRingEnd ℂ (dualProdTail r M m g ε a b (y + t') h')))
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t' _ => ?_
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm (((M : ℂ) ^ (m * r))⁻¹), mul_assoc]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun t' _ => ?_
    simp_rw [dualProdTail_avg_mul_conj]
    simp only [mem_Ico] at ht
    have hback : (∑ y ∈ Ico (0 : ℤ) Y,
        (A y * starRingEnd ℂ (A (y + (t' - t)))) *
          dualProd r M m
            (fun i x => g i x * starRingEnd ℂ (g i (x + b i * ((t' - t : ℤ) : ZMod M))))
            ε a b y) =
        ∑ y ∈ Ico (-t) ((Y : ℤ) - t),
          (A (y + t) * starRingEnd ℂ (A (y + t'))) *
            dualProd r M m
              (fun i x => g i x * starRingEnd ℂ (g i (x + b i * ((t' - t : ℤ) : ZMod M))))
              ε a b (y + t) := by
      refine Finset.sum_nbij' (fun y => y - t) (fun y => y + t) ?_ ?_ ?_ ?_ ?_
      · intro y hy; simp only [mem_Ico] at hy ⊢; omega
      · intro y hy; simp only [mem_Ico] at hy ⊢; omega
      · intro y _; ring
      · intro y _; ring
      · intro y _
        have h1 : y - t + t = y := by ring
        have h2 : y - t + t' = y + (t' - t) := by ring
        rw [h1, h2]
    rw [hback]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro y hy; simp only [hWdef, mem_Ico] at hy ⊢; omega
    · intro y _ hnot
      have hnot0 : y + t ∉ Ico (0 : ℤ) Y := by
        simp only [mem_Ico] at hnot ⊢; omega
      rw [hAsupp (y + t) hnot0, zero_mul, zero_mul]
  -- Finish by dividing by `Y^2` and taking `.re ≤ ‖·‖`
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  have hre_le : (((((J : ℂ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J,
        ∑ y ∈ Ico (0 : ℤ) Y,
          (A y * starRingEnd ℂ (A (y + (t' - t)))) *
            dualProd r M m
              (fun i x => g i x * starRingEnd ℂ (g i (x + b i * ((t' - t : ℤ) : ZMod M))))
              ε a b y)).re) ≤
      ((J : ℝ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J,
        ‖∑ y ∈ Ico (0 : ℤ) Y,
          (A y * starRingEnd ℂ (A (y + (t' - t)))) *
            dualProd r M m
              (fun i x => g i x * starRingEnd ℂ (g i (x + b i * ((t' - t : ℤ) : ZMod M))))
              ε a b y‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  have h1 := mul_le_mul_of_nonneg_left
    (hCS.trans (mul_le_mul_of_nonneg_left (hexpand_sq.le.trans hre_le) (Nat.cast_nonneg _)))
    (by positivity : 0 ≤ ((Y : ℝ)⁻¹) ^ 2)
  have hrhs_eq : ∀ t t',
      ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y,
        (A y * starRingEnd ℂ (A (y + (t' - t)))) *
          dualProd r M m
            (fun i x => g i x * starRingEnd ℂ (g i (x + b i * ((t' - t : ℤ) : ZMod M))))
            ε a b y‖ =
      (Y : ℝ)⁻¹ * ‖∑ y ∈ Ico (0 : ℤ) Y,
        (A y * starRingEnd ℂ (A (y + (t' - t)))) *
          dualProd r M m
            (fun i x => g i x * starRingEnd ℂ (g i (x + b i * ((t' - t : ℤ) : ZMod M))))
            ε a b y‖ := fun _ _ => by rw [norm_mul, norm_inv, Complex.norm_natCast]
  simp_rw [hrhs_eq, ← Finset.mul_sum]
  have hWY : (W.card : ℝ) / (Y : ℝ) = 1 + ((J : ℝ) - 1) / (Y : ℝ) := by
    rw [hWcard]; field_simp [hY0]; ring
  rw [← hWY]
  calc ((Y : ℝ)⁻¹) ^ 2 * ‖S‖ ^ 2
      ≤ ((Y : ℝ)⁻¹) ^ 2 * ((W.card : ℝ) * (((J : ℝ) ^ 2)⁻¹ *
          ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J,
            ‖∑ y ∈ Ico (0 : ℤ) Y,
              (A y * starRingEnd ℂ (A (y + (t' - t)))) *
                dualProd r M m
                  (fun i x => g i x * starRingEnd ℂ (g i (x + b i * ((t' - t : ℤ) : ZMod M))))
                  ε a b y‖)) := h1
    _ = ((W.card : ℝ) / (Y : ℝ)) * (((J : ℝ) ^ 2)⁻¹ * ((Y : ℝ)⁻¹ *
          ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J,
            ‖∑ y ∈ Ico (0 : ℤ) Y,
              (A y * starRingEnd ℂ (A (y + (t' - t)))) *
                dualProd r M m
                  (fun i x => g i x * starRingEnd ℂ (g i (x + b i * ((t' - t : ℤ) : ZMod M))))
                  ε a b y‖)) := by ring

lemma cubeProdZ_succ {r : ℕ} (A : ℤ → ℂ) (y s₀ : ℤ) (s' : Fin r → ℤ) :
    cubeProdZ (fun u => A u * starRingEnd ℂ (A (u + s₀))) y s' =
      cubeProdZ A y (@Fin.cons r (fun _ => ℤ) s₀ s') := by
  unfold cubeProdZ
  rw [bool_univ_split r, Finset.prod_union (bool_cons_disjoint r _ _),
    Finset.prod_map, Finset.prod_map, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω' _ => ?_
  simp only [cubeWeight_cons_false, cubeWeight_cons_true,
    Fin.sum_univ_succ, consBool_zero, consBool_succ, Fin.cons_zero, Fin.cons_succ,
    Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [conjPow_mul, conjPow_add]
  have h1 : conjPow 1 (A (y + (s₀ + ∑ j : Fin r, if ω' j = true then s' j else 0))) =
      starRingEnd ℂ (A (y + (∑ j : Fin r, if ω' j = true then s' j else 0) + s₀)) := by
    unfold conjPow
    simp only [Nat.not_even_one, ↓reduceIte]
    congr 2; ring
  rw [h1]

/-- **Full `r`-step simultaneous elimination (`dual_insert_simultaneous_elim`, `lem:dual-insert`).**
For any `r ≥ 0`, `m ≥ 0`, `M ≥ 1`, `Y ≥ 1`, `J ≥ 1`, any `A : ℤ → ℂ` supported on `[0, Y)`,
any affine arguments `a_i + b_i y (mod M)`, and any `m` copies of `1`-bounded `U^r` dual functions
`dualFn r M (g i)` with arbitrary conjugations `ε_i`, eliminating all `m` copies simultaneously in
`r` steps yields the exact Fejér-weighted `r`-cube bound with multiplicative boundary factor
`(1 + (J - 1) / Y)^{2^r - 1}`, **zero additive error**, and **zero dependence on `M`**. -/
theorem dual_insert_simultaneous_elim :
    ∀ (r : ℕ) (M m : ℕ) [NeZero M] (Y J : ℕ) (_hY : 1 ≤ Y) (_hJ : 1 ≤ J)
      (A : ℤ → ℂ) (_hAsupp : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → A y = 0)
      (g : Fin m → ZMod M → ℂ) (_hg : ∀ i x, ‖g i x‖ ≤ 1)
      (ε : Fin m → ℕ) (a b : Fin m → ZMod M),
    ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, A y * dualProd r M m g ε a b y‖ ^ (2 ^ r) ≤
      (1 + ((J : ℝ) - 1) / (Y : ℝ)) ^ (2 ^ r - 1) *
        ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
          (∏ j : Fin r, fejerWeight J (s j)) *
          ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ := by
  intro r
  induction r with
  | zero =>
    intro M m _ Y J _ _ A _ g _ ε a b
    have hdp : ∀ y, dualProd 0 M m g ε a b y = 1 := by
      intro y; unfold dualProd
      refine Finset.prod_eq_one fun i _ => ?_
      rw [dualFn_zero]; unfold conjPow; split_ifs <;> simp
    have hcp : ∀ y (s : Fin 0 → ℤ), cubeProdZ A y s = A y := by
      intro y s; unfold cubeProdZ
      have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {fun _ => false} := by
        ext ω; simp only [mem_univ, mem_singleton, true_iff]; funext i; exact Fin.elim0 i
      rw [huniv, Finset.prod_singleton]
      have hcw : cubeWeight (fun _ : Fin 0 => false) = 0 := by
        unfold cubeWeight; simp
      rw [hcw]; unfold conjPow; simp
    have hpi : Fintype.piFinset (fun _ : Fin 0 => Ioo (-(J : ℤ)) J) = {Fin.elim0} := by
      ext s
      simp only [Fintype.mem_piFinset, mem_singleton]
      constructor
      · intro _; funext i; exact Fin.elim0 i
      · intro _ i; exact Fin.elim0 i
    simp_rw [hdp, mul_one, hpi, Finset.sum_singleton, hcp]
    simp
  | succ r ih =>
    intro M m _ Y J hY hJ A hAsupp g hg ε a b
    have hstep := simul_dual_step_bound r M m Y J hY hJ A hAsupp g hg ε a b
    set F : ℤ → ℝ := fun s =>
      ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y,
        (A y * starRingEnd ℂ (A (y + s))) *
          dualProd r M m
            (fun i x => g i x * starRingEnd ℂ (g i (x + b i * (s : ZMod M))))
            ε a b y‖ with hFdef
    have hF_nn : ∀ s, 0 ≤ F s := fun s => norm_nonneg _
    rw [avg_diff_eq_fejer_sum_real J hJ F] at hstep
    have hfac_nn : 0 ≤ 1 + ((J : ℝ) - 1) / (Y : ℝ) := by
      have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
      have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
      positivity
    have hpow : ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y,
        A y * dualProd (r + 1) M m g ε a b y‖ ^ (2 ^ (r + 1)) ≤
        (1 + ((J : ℝ) - 1) / (Y : ℝ)) ^ (2 ^ r) *
          (∑ s ∈ Ioo (-(J : ℤ)) J, fejerWeight J s * F s) ^ (2 ^ r) := by
      have hexp : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      rw [hexp, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) hstep (2 ^ r)
    have hjensen : (∑ s ∈ Ioo (-(J : ℤ)) J, fejerWeight J s * F s) ^ (2 ^ r) ≤
        ∑ s ∈ Ioo (-(J : ℤ)) J, fejerWeight J s * (F s) ^ (2 ^ r) := by
      have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ (2 ^ r)) :=
        convexOn_pow (2 ^ r)
      simpa only [smul_eq_mul] using
        hconv.map_sum_le (fun s _ => fejerWeight_nonneg J s) (fejerWeight_sum_eq_one J hJ)
          (fun s _ => hF_nn s)
    have hih_all : ∑ s ∈ Ioo (-(J : ℤ)) J, fejerWeight J s * (F s) ^ (2 ^ r) ≤
        (1 + ((J : ℝ) - 1) / (Y : ℝ)) ^ (2 ^ r - 1) *
          ∑ s₀ ∈ Ioo (-(J : ℤ)) J, fejerWeight J s₀ *
            ∑ s' ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
              (∏ j : Fin r, fejerWeight J (s' j)) *
              ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y,
                cubeProdZ A y (@Fin.cons r (fun _ => ℤ) s₀ s')‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s₀ _ => ?_
      have hAsupp' : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → A y * starRingEnd ℂ (A (y + s₀)) = 0 := by
        intro y hy; rw [hAsupp y hy, zero_mul]
      have hg' : ∀ i x, ‖g i x * starRingEnd ℂ (g i (x + b i * (s₀ : ZMod M)))‖ ≤ 1 := by
        intro i x
        rw [norm_mul, Complex.norm_conj]
        calc ‖g i x‖ * ‖g i (x + b i * (s₀ : ZMod M))‖
            ≤ 1 * 1 := mul_le_mul (hg i x) (hg i _) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hih_s := ih M m Y J hY hJ (fun y => A y * starRingEnd ℂ (A (y + s₀))) hAsupp'
        (fun i x => g i x * starRingEnd ℂ (g i (x + b i * (s₀ : ZMod M)))) hg' ε a b
      simp_rw [cubeProdZ_succ] at hih_s
      have hmul := mul_le_mul_of_nonneg_left hih_s (fejerWeight_nonneg J s₀)
      linarith
    have hreindex : (∑ s₀ ∈ Ioo (-(J : ℤ)) J, fejerWeight J s₀ *
        ∑ s' ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
          (∏ j : Fin r, fejerWeight J (s' j)) *
          ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y,
            cubeProdZ A y (@Fin.cons r (fun _ => ℤ) s₀ s')‖) =
        ∑ s ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Ioo (-(J : ℤ)) J),
          (∏ j : Fin (r + 1), fejerWeight J (s j)) *
          ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [← Finset.sum_product']
      refine Finset.sum_nbij' (fun p => @Fin.cons r (fun _ => ℤ) p.1 p.2)
        (fun s => (s 0, Fin.tail s)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [mem_product, Fintype.mem_piFinset] at hp ⊢
        intro i; refine Fin.cases hp.1 (fun j => hp.2 j) i
      · intro s hs
        simp only [mem_product, Fintype.mem_piFinset] at hs ⊢
        exact ⟨hs 0, fun j => hs j.succ⟩
      · intro p _; ext <;> simp
      · intro s _; funext i; refine Fin.cases rfl (fun _ => rfl) i
      · intro p _
        congr 1
        rw [Fin.prod_univ_succ]
        simp
    have hexp_add : 2 ^ r + (2 ^ r - 1) = 2 ^ (r + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      omega
    calc ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y,
            A y * dualProd (r + 1) M m g ε a b y‖ ^ (2 ^ (r + 1))
        ≤ (1 + ((J : ℝ) - 1) / (Y : ℝ)) ^ (2 ^ r) *
            (∑ s ∈ Ioo (-(J : ℤ)) J, fejerWeight J s * F s) ^ (2 ^ r) := hpow
      _ ≤ (1 + ((J : ℝ) - 1) / (Y : ℝ)) ^ (2 ^ r) *
            (∑ s ∈ Ioo (-(J : ℤ)) J, fejerWeight J s * (F s) ^ (2 ^ r)) :=
          mul_le_mul_of_nonneg_left hjensen (pow_nonneg hfac_nn _)
      _ ≤ (1 + ((J : ℝ) - 1) / (Y : ℝ)) ^ (2 ^ r) *
            ((1 + ((J : ℝ) - 1) / (Y : ℝ)) ^ (2 ^ r - 1) *
              ∑ s₀ ∈ Ioo (-(J : ℤ)) J, fejerWeight J s₀ *
                ∑ s' ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
                  (∏ j : Fin r, fejerWeight J (s' j)) *
                  ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y,
                    cubeProdZ A y (@Fin.cons r (fun _ => ℤ) s₀ s')‖) :=
          mul_le_mul_of_nonneg_left hih_all (pow_nonneg hfac_nn _)
      _ = (1 + ((J : ℝ) - 1) / (Y : ℝ)) ^ (2 ^ (r + 1) - 1) *
            ∑ s ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Ioo (-(J : ℤ)) J),
              (∏ j : Fin (r + 1), fejerWeight J (s j)) *
              ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ := by
          rw [← mul_assoc, ← pow_add, hexp_add, hreindex]

/-! ### Rule 25 falsifier: the boundary factor `(1 + (J - 1) / Y)` cannot be dropped -/

/-- **Rule 25 falsifier (`boundary_factor_sharp_at_Y1`).**
At `Y = 1, J = 2, r = 1, m = 1, M = 1`, `A = 1_{[0,1)}`, `g = 1`, the LHS of
`dual_insert_simultaneous_elim` equals `1`, while the unscaled Fejér-weighted cube average equals
`fejerWeight 2 0 = 1/2`. Thus dropping the boundary factor `(1 + (J - 1)/Y) = 2` is false, and
our exact factor `(1 + (J - 1)/Y)^{2^r - 1}` is sharp at `Y = 1, J = 2, r = 1`. -/
theorem boundary_factor_sharp_at_Y1 :
    let A : ℤ → ℂ := fun y => if y = 0 then 1 else 0
    let g : Fin 1 → ZMod 1 → ℂ := fun _ _ => 1
    ‖((1 : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) 1, A y * dualProd 1 1 1 g (fun _ => 0) (fun _ => 0) (fun _ => 1) y‖ ^ (2 ^ 1) = 1 ∧
    (∑ s ∈ Fintype.piFinset (fun _ : Fin 1 => Ioo (-(2 : ℤ)) 2),
      (∏ j : Fin 1, fejerWeight 2 (s j)) *
      ‖((1 : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) 1, cubeProdZ A y s‖) = 1 / 2 := by
  constructor
  · have hdp : dualProd 1 1 1 (fun _ _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) 0 = 1 := by
      unfold dualProd dualFn conjPow
      simp
    simp [hdp]
  · have hpi : Fintype.piFinset (fun _ : Fin 1 => Ioo (-(2 : ℤ)) 2) =
        {fun _ => -1, fun _ => 0, fun _ => 1} := by
      ext s
      simp only [Fintype.mem_piFinset, mem_Ioo, mem_insert, mem_singleton]
      constructor
      · intro hs
        have h0 := hs 0
        have : s 0 = -1 ∨ s 0 = 0 ∨ s 0 = 1 := by omega
        rcases this with h | h | h
        · left; funext i; fin_cases i; exact h
        · right; left; funext i; fin_cases i; exact h
        · right; right; funext i; fin_cases i; exact h
      · rintro (rfl | rfl | rfl) i <;> dsimp only <;> omega
    have hcube0 : cubeProdZ (fun y : ℤ => if y = 0 then (1 : ℂ) else 0) 0 (fun _ : Fin 1 => (0 : ℤ)) = 1 := by
      unfold cubeProdZ conjPow
      refine Finset.prod_eq_one fun ω _ => ?_
      simp
    have hcubem1 : cubeProdZ (fun y : ℤ => if y = 0 then (1 : ℂ) else 0) 0 (fun _ : Fin 1 => (-1 : ℤ)) = 0 := by
      unfold cubeProdZ
      refine Finset.prod_eq_zero (i := fun _ => true) (Finset.mem_univ _) ?_
      unfold conjPow; simp
    have hcube1 : cubeProdZ (fun y : ℤ => if y = 0 then (1 : ℂ) else 0) 0 (fun _ : Fin 1 => (1 : ℤ)) = 0 := by
      unfold cubeProdZ
      refine Finset.prod_eq_zero (i := fun _ => true) (Finset.mem_univ _) ?_
      unfold conjPow; simp
    rw [hpi]
    have hne1 : (fun _ : Fin 1 => (-1 : ℤ)) ≠ (fun _ => 0) := by
      intro h; have := congr_fun h 0; omega
    have hne2 : (fun _ : Fin 1 => (-1 : ℤ)) ≠ (fun _ => 1) := by
      intro h; have := congr_fun h 0; omega
    have hne3 : (fun _ : Fin 1 => (0 : ℤ)) ≠ (fun _ => 1) := by
      intro h; have := congr_fun h 0; omega
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
      Finset.sum_singleton]
    have hIco : Ico (0 : ℤ) 1 = {0} := by ext x; simp; omega
    simp only [hIco, Finset.sum_singleton, hcubem1, hcube0, hcube1, mul_zero, norm_zero,
      mul_one, norm_one, inv_one, Fin.prod_univ_one]
    unfold fejerWeight
    norm_num

end H4P.HL.UR

#print axioms H4P.HL.UR.dualFn_succ_eq
#print axioms H4P.HL.UR.avg_diff_eq_fejer_sum
#print axioms H4P.HL.UR.simul_dual_step_bound
#print axioms H4P.HL.UR.dual_insert_simultaneous_elim
#print axioms H4P.HL.UR.boundary_factor_sharp_at_Y1
