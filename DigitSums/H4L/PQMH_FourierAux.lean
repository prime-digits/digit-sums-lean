import DigitSums.H4L.PQMH_Defs
import DigitSums.H4.GeomSum
import DigitSums.H4.DrawNormalizer
import DigitSums.H4.PeriodicTent

/-! # Q10117 / mixed_harm, step 3: generic helpers for `PQMH_Fourier`
(tent truncation, product telescoping, geometric sums, normalizer lower bound). -/

open Finset
open scoped Classical
set_option linter.unusedVariables false

namespace H4L.PQMH

open H4

noncomputable section

lemma dist1_nonneg' (x : ℝ) : 0 ≤ dist1 x := by unfold dist1; exact abs_nonneg _

lemma dist1_neg' (x : ℝ) : dist1 (-x) = dist1 x := by
  rw [dist1_eq_norm, dist1_eq_norm]
  have : ((-x : ℝ) : AddCircle (1:ℝ)) = -((x : ℝ) : AddCircle (1:ℝ)) := rfl
  rw [this, norm_neg]

lemma dist1_intCast' (z : ℤ) : dist1 (z : ℝ) = 0 := by simp [dist1]

lemma tent_le_one (x δ : ℝ) (hδ : 0 < δ) : max 0 (1 - dist1 x / δ) ≤ 1 :=
  max_le zero_le_one (by have := div_nonneg (dist1_nonneg' x) hδ.le; linarith)

lemma sum_Icc_coeff_le (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (N0 : ℕ) :
    ∑ n ∈ Icc (-(N0:ℤ)) N0, δ * ptentCoeff δ n ≤ 1 := by
  rw [← Finset.mul_sum]
  have h := sum_le_hasSum (Icc (-(N0:ℤ)) N0) (fun i _ => ptentCoeff_nonneg δ i)
    (ptent_mass δ hδ hδ')
  calc δ * ∑ n ∈ Icc (-(N0:ℤ)) N0, ptentCoeff δ n ≤ δ * δ⁻¹ :=
        mul_le_mul_of_nonneg_left h hδ.le
    _ = 1 := mul_inv_cancel₀ hδ.ne'

lemma sum_inv_sq_half (N0 : ℕ) (t : Finset ℤ) (hinj : Set.InjOn Int.natAbs t)
    (ht : ∀ n ∈ t, N0 < n.natAbs) :
    ∑ n ∈ t, ((n:ℝ) ^ 2)⁻¹ ≤ 2 / ((N0:ℝ) + 1) := by
  have h1 : ∑ n ∈ t, ((n:ℝ) ^ 2)⁻¹ = ∑ k ∈ t.image Int.natAbs, ((k:ℝ) ^ 2)⁻¹ := by
    rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [h1]
  have hsub : t.image Int.natAbs ⊆ Ioo N0 ((t.image Int.natAbs).sup id + 1) := by
    intro k hk
    rw [Finset.mem_Ioo]
    refine ⟨?_, ?_⟩
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk; exact ht n hn
    · have := Finset.le_sup (f := id) hk; simp only [id] at this; omega
  calc _ ≤ ∑ k ∈ Ioo N0 ((t.image Int.natAbs).sup id + 1), ((k:ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 / ((N0:ℝ) + 1) := sum_Ioo_inv_sq_le N0 _

lemma sum_inv_sq_int (N0 : ℕ) (s : Finset ℤ) (hs : ∀ n ∈ s, N0 < n.natAbs) :
    ∑ n ∈ s, ((n:ℝ) ^ 2)⁻¹ ≤ 4 / ((N0:ℝ) + 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun n => 0 < n)]
  have h1 := sum_inv_sq_half N0 (s.filter (fun n => 0 < n)) ?_
    (fun n hn => hs n (Finset.mem_filter.mp hn).1)
  have h2 := sum_inv_sq_half N0 (s.filter (fun n => ¬ 0 < n)) ?_
    (fun n hn => hs n (Finset.mem_filter.mp hn).1)
  · have : (4:ℝ) / ((N0:ℝ) + 1) = 2 / ((N0:ℝ) + 1) + 2 / ((N0:ℝ) + 1) := by ring
    linarith
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    rcases Int.natAbs_eq_natAbs_iff.mp hab with h | h <;> omega
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hs1 := hs a (Finset.mem_filter.mp ha).1
    rcases Int.natAbs_eq_natAbs_iff.mp hab with h | h
    · exact h
    · obtain rfl : b = 0 := by omega
      obtain rfl : a = 0 := by omega
      simp at hs1

/-- truncation error of one tent's Fourier series. -/
lemma tent_trunc (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (N0 : ℕ) (hN0 : 1 ≤ N0) (x : ℝ) :
    ‖((max 0 (1 - dist1 x / δ) : ℝ) : ℂ) -
      ∑ n ∈ Icc (-(N0:ℤ)) N0, ((δ * ptentCoeff δ n : ℝ) : ℂ) * Spec.e (n * x)‖
      ≤ 1 / (δ * N0) := by
  set I := Icc (-(N0:ℤ)) N0 with hI
  set F : ℤ → ℂ := fun n => ((δ * ptentCoeff δ n : ℝ) : ℂ) * Spec.e (n * x) with hFdef
  have hF := ptent_hasSum δ hδ hδ' x
  have hF' : HasSum F ((max 0 (1 - dist1 x / δ) : ℝ) : ℂ) := by
    have := hF.mul_left (δ : ℂ)
    convert this using 1
    · funext n; simp only [hFdef]; push_cast; ring
    · rw [ptent]; push_cast
      rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hδ.ne'), one_mul]
  have hfin : HasSum (fun n : ℤ => if n ∈ I then F n else 0) (∑ n ∈ I, F n) := by
    have : HasSum (fun n : ℤ => if n ∈ I then F n else 0) (∑ n ∈ I, if n ∈ I then F n else 0) :=
      hasSum_sum_of_ne_finset_zero (fun b hb => by simp [hb])
    convert this using 1
    exact Finset.sum_congr rfl (fun n hn => by simp [hn])
  have hg := hF'.sub hfin
  set r : ℤ → ℝ := fun n => if n ∉ I then δ * ptentCoeff δ n else 0 with hr
  have hrs : Summable r := by
    refine Summable.of_nonneg_of_le (f := fun n => δ * ptentCoeff δ n) (fun n => ?_) (fun n => ?_)
      ((ptentCoeff_summable δ hδ).mul_left δ)
    · simp only [hr]; split_ifs
      all_goals first | exact le_refl _ | exact mul_nonneg hδ.le (ptentCoeff_nonneg δ n)
    · simp only [hr]; split_ifs
      all_goals first | exact le_refl _ | exact mul_nonneg hδ.le (ptentCoeff_nonneg δ n)
  have hbound := hg.norm_le_of_bounded hrs.hasSum (fun n => by
    simp only [hr, hFdef]
    by_cases hn : n ∈ I
    · simp [hn]
    · simp only [hn, ite_false, not_false_eq_true, ite_true, sub_zero]
      rw [norm_mul, Complex.norm_real, norm_e, mul_one, Real.norm_of_nonneg
        (mul_nonneg hδ.le (ptentCoeff_nonneg δ n))])
  refine hbound.trans ?_
  have hπ : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hN0r : (1:ℝ) ≤ N0 := by exact_mod_cast hN0
  refine tsum_le_of_sum_le' (by positivity) (fun s => ?_)
  rw [← Finset.sum_filter]
  have hterm : ∀ n ∈ s.filter (fun n => n ∉ I),
      δ * ptentCoeff δ n ≤ (1 / (Real.pi ^ 2 * δ)) * ((n:ℝ) ^ 2)⁻¹ := by
    intro n hn
    have hn' := (Finset.mem_filter.mp hn).2
    have hn0 : n ≠ 0 := by
      intro h; apply hn'; rw [h, hI, Finset.mem_Icc]; omega
    have := ptentCoeff_le δ hδ n hn0
    calc δ * ptentCoeff δ n ≤ δ * (1 / (Real.pi ^ 2 * δ ^ 2 * (n:ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left this hδ.le
      _ = (1 / (Real.pi ^ 2 * δ)) * ((n:ℝ) ^ 2)⁻¹ := by
          have : (n:ℝ) ≠ 0 := by exact_mod_cast hn0
          field_simp
  have hsum := sum_inv_sq_int N0 (s.filter (fun n => n ∉ I)) (fun n hn => by
    have hn' := (Finset.mem_filter.mp hn).2
    rw [hI, Finset.mem_Icc] at hn'
    omega)
  calc ∑ n ∈ s.filter (fun n => n ∉ I), δ * ptentCoeff δ n
      ≤ ∑ n ∈ s.filter (fun n => n ∉ I), (1 / (Real.pi ^ 2 * δ)) * ((n:ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = (1 / (Real.pi ^ 2 * δ)) * ∑ n ∈ s.filter (fun n => n ∉ I), ((n:ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ (1 / (Real.pi ^ 2 * δ)) * (4 / ((N0:ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 1 / (δ * N0) := by
        rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hδ (by linarith : (0:ℝ) < N0 + 1), mul_pos hδ (by linarith : (0:ℝ) < N0)]

/-- product telescoping in the unit disc. -/
lemma norm_prod_sub_prod_le' {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have ha' : ∀ j ∈ s, ‖a j‖ ≤ 1 := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hb' : ∀ j ∈ s, ‖b j‖ ≤ 1 := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have hP : ‖∏ j ∈ s, b j‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) hb'
    have hai := ha i (Finset.mem_insert_self i s)
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j
        = a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j := by ring
    rw [e]
    calc _ ≤ ‖a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)‖ + ‖(a i - b i) * ∏ j ∈ s, b j‖ :=
          norm_add_le _ _
      _ ≤ 1 * ∑ j ∈ s, ‖a j - b j‖ + ‖a i - b i‖ * 1 := by
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul hai (ih ha' hb') (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
      _ = _ := by ring

lemma prod_e' {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ∏ i ∈ s, Spec.e (x i) = Spec.e (∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simp [Spec.e]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, wi_e_add]

lemma norm_sum_range_e_le (γ δ0 : ℝ) (hδ0 : 0 < δ0) (G : ℕ) :
    ‖∑ a ∈ range G, Spec.e (γ * a)‖ ≤ if δ0 < dist1 γ then 1 / (2 * δ0) else (G : ℝ) := by
  have hr : range G = Ico 0 (0 + G) := by rw [zero_add, Finset.range_eq_Ico]
  rw [hr]
  split_ifs with h
  · have hne : ∀ z : ℤ, γ ≠ z := by
      intro z hz; rw [hz, dist1_intCast'] at h; linarith
    calc _ ≤ 1 / (2 * dist1 γ) := norm_sum_e_le_inv γ hne 0 G
      _ ≤ 1 / (2 * δ0) := by
          apply one_div_le_one_div_of_le (by positivity); linarith
  · exact norm_sum_e_le_card γ 0 G

lemma card_le_sum_tent {ι : Type*} [Fintype ι] (G : ℕ) (f δ : ι → ℝ) (hδ : ∀ i, 0 < δ i)
    (S : Finset ℤ) (hS : ∀ s ∈ S, s.natAbs < G ∧ ∀ i, dist1 (f i * s) ≤ δ i / 2) :
    (S.card : ℝ) ≤ 2 ^ (Fintype.card ι + 1) *
      ∑ t ∈ range G, ∏ i, max 0 (1 - dist1 (f i * t) / δ i) := by
  set A : ℕ → ℝ := fun t => ∏ i, max 0 (1 - dist1 (f i * t) / δ i) with hA
  have hAnn : ∀ t, 0 ≤ A t := fun t => Finset.prod_nonneg (fun i _ => le_max_left _ _)
  set T := S.image Int.natAbs with hTdef
  have hT : T ⊆ range G := by
    intro k hk; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (hS s hs).1
  have hlow : ∀ k ∈ T, (1/2 : ℝ) ^ Fintype.card ι ≤ A k := by
    intro k hk; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
    simp only [hA]
    rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => ?_)
    have hd : dist1 (f i * ((s.natAbs : ℕ) : ℝ)) = dist1 (f i * s) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      rcases abs_choice (s:ℝ) with h | h
      · rw [h]
      · rw [h, mul_neg, dist1_neg']
    have h1 := (hS s hs).2 i
    have hδi := hδ i
    refine le_max_of_le_right ?_
    rw [hd]
    have : dist1 (f i * s) / δ i ≤ 1/2 := by rw [div_le_iff₀ hδi]; linarith
    linarith
  have hcardT : (S.card : ℝ) ≤ 2 * T.card := by
    have := Finset.card_le_mul_card_image S 2 (fun k hk => by
      calc (S.filter (fun a => a.natAbs = k)).card ≤ ({(k:ℤ), -(k:ℤ)} : Finset ℤ).card := by
            apply Finset.card_le_card
            intro a ha
            have hak := (Finset.mem_filter.mp ha).2
            rw [Finset.mem_insert, Finset.mem_singleton]
            rcases Int.natAbs_eq a with h | h
            · left; rw [h, hak]
            · right; rw [h, hak]
        _ ≤ 2 := Finset.card_le_two)
    exact_mod_cast this
  have hsumT : (T.card : ℝ) * (1/2) ^ Fintype.card ι ≤ ∑ t ∈ range G, A t := by
    calc (T.card : ℝ) * (1/2) ^ Fintype.card ι ≤ ∑ t ∈ T, A t := by
          rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum T A _ hlow
      _ ≤ ∑ t ∈ range G, A t := Finset.sum_le_sum_of_subset_of_nonneg hT (fun t _ _ => hAnn t)
  have h2 : (2:ℝ) ^ (Fintype.card ι + 1) * (1/2) ^ Fintype.card ι = 2 := by
    rw [one_div, inv_pow, pow_succ]; field_simp
  calc (S.card : ℝ) ≤ 2 * T.card := hcardT
    _ = 2 ^ (Fintype.card ι + 1) * ((T.card : ℝ) * (1/2) ^ Fintype.card ι) := by
        rw [mul_left_comm, h2]; ring
    _ ≤ 2 ^ (Fintype.card ι + 1) * ∑ t ∈ range G, A t :=
        mul_le_mul_of_nonneg_left hsumT (by positivity)

/-- the normalizer lower bound for the draw law (8), general index type. -/
lemma normalizer_gen {ι : Type*} [Fintype ι] (G : ℕ) (hG : 1 ≤ G) (f δ : ι → ℝ)
    (hδ : ∀ i, 0 < δ i ∧ δ i ≤ 1 / 2) :
    (G : ℝ) ≤ (2 ^ (Fintype.card ι + 1) * ∏ i, (⌈4 / δ i⌉₊ : ℝ)) *
      ∑ t ∈ range G, ∏ i, max 0 (1 - dist1 (f i * t) / δ i) := by
  set K := Fintype.card ι with hK
  set e := Fintype.equivFin ι with he
  have hDN := draw_normalizer G K hG (fun j => f (e.symm j)) (fun j => δ (e.symm j) / 2)
    (fun j => ⟨half_pos (hδ _).1, by linarith [(hδ (e.symm j)).2]⟩)
  have hprod : ∏ j : Fin K, (⌈2 / ((fun j => δ (e.symm j) / 2) j)⌉₊ : ℝ)
      = ∏ i, (⌈4 / δ i⌉₊ : ℝ) := by
    rw [← e.symm.prod_comp (fun i => (⌈4 / δ i⌉₊ : ℝ))]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have : 2 / (δ (e.symm j) / 2) = 4 / δ (e.symm j) := by ring
    simp only [this]
  rw [hprod] at hDN
  have hcard := card_le_sum_tent G f δ (fun i => (hδ i).1)
    ((Finset.Ioo (-(G : ℤ)) G).filter (fun s : ℤ =>
      ∀ α, dist1 ((fun j => f (e.symm j)) α * s) ≤ (fun j => δ (e.symm j) / 2) α))
    (fun s hs => by
      obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
      rw [Finset.mem_Ioo] at hs1
      refine ⟨?_, fun i => ?_⟩
      · rcases Int.natAbs_eq s with h | h <;> omega
      · have := hs2 (e i)
        simpa using this)
  have hC : 0 ≤ ∏ i, (⌈4 / δ i⌉₊ : ℝ) := Finset.prod_nonneg (fun _ _ => by positivity)
  calc (G : ℝ) ≤ _ := hDN
    _ ≤ (2 ^ (K + 1) * ∑ t ∈ range G, ∏ i, max 0 (1 - dist1 (f i * t) / δ i)) *
          ∏ i, (⌈4 / δ i⌉₊ : ℝ) := mul_le_mul_of_nonneg_right hcard hC
    _ = _ := by ring

end

end H4L.PQMH
