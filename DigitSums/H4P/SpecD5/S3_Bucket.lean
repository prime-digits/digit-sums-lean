import Mathlib

/-! Q13046 Step 3: spacing sums. Points `r_i` that are `1/Q`-separated: a sum of a function
bounded by `U` and by `1/(2|r|)` is `≲ U + Q log Q` (and its square `≲ UQ log Q + U²`). -/

open Finset

namespace H4P.SpecD5.LMS.S3

/-- Generic bucket bound: `F` dominates `g` on the bucket of `|r|Q`. -/
theorem bucket_gen {ι : Type*} [DecidableEq ι] (T : Finset ι) (r v : ι → ℝ) {Q : ℝ} (hQ : 0 < Q)
    (K : ℕ) (hK : ∀ i ∈ T, |r i| * Q < K)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 / Q ≤ |r i - r j|)
    (F : ℕ → ℝ) (hF0 : ∀ k, 0 ≤ F k)
    (hvF : ∀ i ∈ T, v i ≤ F ⌊|r i| * Q⌋₊) (hv0 : ∀ i ∈ T, 0 ≤ v i) :
    ∑ i ∈ T, v i ≤ 2 * ∑ k ∈ range K, F k := by
  classical
  set T₁ := T.filter (fun i => 0 ≤ r i)
  set T₂ := T.filter (fun i => ¬ 0 ≤ r i)
  have hsplit : ∑ i ∈ T, v i = ∑ i ∈ T₁, v i + ∑ i ∈ T₂, v i :=
    (sum_filter_add_sum_filter_not T _ _).symm
  -- side 1
  have h1 : ∑ i ∈ T₁, v i ≤ ∑ k ∈ range K, F k := by
    set κ : ι → ℕ := fun i => ⌊r i * Q⌋₊
    have hinj : Set.InjOn κ (T₁ : Set ι) := by
      intro i hi j hj hij
      by_contra hne
      have hi' := mem_filter.mp hi
      have hj' := mem_filter.mp hj
      have h := hsep i hi'.1 j hj'.1 hne
      have hi0 : 0 ≤ r i * Q := mul_nonneg hi'.2 hQ.le
      have hj0 : 0 ≤ r j * Q := mul_nonneg hj'.2 hQ.le
      have a1 := Nat.floor_le hi0
      have a2 := Nat.lt_floor_add_one (r i * Q)
      have b1 := Nat.floor_le hj0
      have b2 := Nat.lt_floor_add_one (r j * Q)
      have hk : (κ i : ℝ) = κ j := by exact_mod_cast hij
      have hk' : (⌊r i * Q⌋₊ : ℝ) = ⌊r j * Q⌋₊ := hk
      have hlt : |(r i - r j) * Q| < 1 := by
        rw [abs_lt, sub_mul]; constructor <;> linarith
      have : |r i - r j| * Q < 1 := by rwa [abs_mul, abs_of_pos hQ] at hlt
      have h' := mul_le_mul_of_nonneg_right h hQ.le
      rw [div_mul_cancel₀ _ hQ.ne'] at h'
      linarith
    calc ∑ i ∈ T₁, v i ≤ ∑ i ∈ T₁, F (κ i) := sum_le_sum (fun i hi => by
          have hi' := mem_filter.mp hi
          have : |r i| = r i := abs_of_nonneg hi'.2
          have := hvF i hi'.1
          rwa [abs_of_nonneg hi'.2] at this)
      _ = ∑ k ∈ T₁.image κ, F k := (sum_image hinj).symm
      _ ≤ ∑ k ∈ range K, F k := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => hF0 k)
          intro k hk
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
          have hi' := mem_filter.mp hi
          have := hK i hi'.1
          rw [abs_of_nonneg hi'.2] at this
          rw [mem_range]
          exact (Nat.floor_lt (mul_nonneg hi'.2 hQ.le)).mpr this
  have h2 : ∑ i ∈ T₂, v i ≤ ∑ k ∈ range K, F k := by
    set κ : ι → ℕ := fun i => ⌊-(r i) * Q⌋₊
    have hinj : Set.InjOn κ (T₂ : Set ι) := by
      intro i hi j hj hij
      by_contra hne
      have hi' := mem_filter.mp hi
      have hj' := mem_filter.mp hj
      have h := hsep i hi'.1 j hj'.1 hne
      have hi0 : 0 ≤ -(r i) * Q := mul_nonneg (by linarith [not_le.mp hi'.2]) hQ.le
      have hj0 : 0 ≤ -(r j) * Q := mul_nonneg (by linarith [not_le.mp hj'.2]) hQ.le
      have a1 := Nat.floor_le hi0
      have a2 := Nat.lt_floor_add_one (-(r i) * Q)
      have b1 := Nat.floor_le hj0
      have b2 := Nat.lt_floor_add_one (-(r j) * Q)
      have hk : (κ i : ℝ) = κ j := by exact_mod_cast hij
      have hk' : (⌊-(r i) * Q⌋₊ : ℝ) = ⌊-(r j) * Q⌋₊ := hk
      have hlt : |(r i - r j) * Q| < 1 := by
        rw [abs_lt, sub_mul]; constructor <;> linarith
      have : |r i - r j| * Q < 1 := by rwa [abs_mul, abs_of_pos hQ] at hlt
      have h' := mul_le_mul_of_nonneg_right h hQ.le
      rw [div_mul_cancel₀ _ hQ.ne'] at h'
      linarith
    calc ∑ i ∈ T₂, v i ≤ ∑ i ∈ T₂, F (κ i) := sum_le_sum (fun i hi => by
          have hi' := mem_filter.mp hi
          have hneg : r i < 0 := not_le.mp hi'.2
          have := hvF i hi'.1
          rwa [abs_of_neg hneg] at this)
      _ = ∑ k ∈ T₂.image κ, F k := (sum_image hinj).symm
      _ ≤ ∑ k ∈ range K, F k := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => hF0 k)
          intro k hk
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
          have hi' := mem_filter.mp hi
          have hneg : r i < 0 := not_le.mp hi'.2
          have := hK i hi'.1
          rw [abs_of_neg hneg] at this
          rw [mem_range]
          exact (Nat.floor_lt (mul_nonneg (by linarith) hQ.le)).mpr this
  rw [hsplit]; linarith

/-- Harmonic partial sum bound. -/
lemma sum_inv_le (K : ℕ) : ∑ k ∈ Ico 1 K, (1 : ℝ) / k ≤ 1 + Real.log K := by
  have h := harmonic_le_one_add_log K
  have e : (harmonic K : ℝ) = ∑ k ∈ Icc 1 K, (1 : ℝ) / k := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp
  rw [e] at h
  refine le_trans ?_ h
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk; rw [mem_Ico] at hk; rw [mem_Icc]; omega
  · intro k _ _; positivity

lemma sum_range_split (K : ℕ) (hK : 1 ≤ K) (F : ℕ → ℝ) :
    ∑ k ∈ range K, F k = F 0 + ∑ k ∈ Ico 1 K, F k := by
  rw [range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hK]
  simp

/-- Common bucket hypotheses: `v_i ∈ [0,U]`, `v_i ≤ 1/(2|r_i|)`, `|r_i| ≤ 1`, points `1/Q`-separated. -/
theorem spacing_sum1 {ι : Type*} [DecidableEq ι] (T : Finset ι) (r v : ι → ℝ) (Q : ℕ) (hQ : 1 ≤ Q)
    (U : ℝ) (hU : 0 ≤ U)
    (hr : ∀ i ∈ T, |r i| ≤ 1) (hv0 : ∀ i ∈ T, 0 ≤ v i) (hvU : ∀ i ∈ T, v i ≤ U)
    (hvr : ∀ i ∈ T, 0 < |r i| → v i ≤ 1 / (2 * |r i|))
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 / (Q : ℝ) ≤ |r i - r j|) :
    ∑ i ∈ T, v i ≤ 2 * U + Q * (1 + Real.log (Q + 1)) := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  set F : ℕ → ℝ := fun k => if k = 0 then U else (Q : ℝ) / (2 * k) with hF
  have hF0 : ∀ k, 0 ≤ F k := fun k => by
    simp only [hF]; split_ifs <;> positivity
  have hK : ∀ i ∈ T, |r i| * Q < ((Q + 1 : ℕ) : ℝ) := fun i hi => by
    push_cast
    have := mul_le_mul_of_nonneg_right (hr i hi) hQ0.le
    linarith
  have h := bucket_gen T r v hQ0 (Q + 1) hK hsep F hF0 (fun i hi => by
    set k := ⌊|r i| * Q⌋₊ with hk
    by_cases h0 : k = 0
    · simp only [hF, h0, if_true]; exact hvU i hi
    · simp only [hF, h0, if_false]
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h0
      have hkle : (k : ℝ) ≤ |r i| * Q := Nat.floor_le (mul_nonneg (abs_nonneg _) hQ0.le)
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      have hrpos : 0 < |r i| := by
        by_contra hnp
        have : |r i| = 0 := le_antisymm (not_lt.mp hnp) (abs_nonneg _)
        rw [this, zero_mul] at hkle; linarith
      refine (hvr i hi hrpos).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith) hv0
  refine h.trans ?_
  rw [sum_range_split (Q + 1) (by omega) F]
  have h0 : F 0 = U := by simp [hF]
  have h2 : ∑ k ∈ Ico 1 (Q + 1), F k = ∑ k ∈ Ico 1 (Q + 1), (Q : ℝ) / 2 * (1 / k) := by
    refine sum_congr rfl (fun k hk => ?_)
    have : k ≠ 0 := by rw [mem_Ico] at hk; omega
    simp only [hF, this, if_false]; field_simp
  rw [h0, h2, ← mul_sum]
  have h3 := sum_inv_le (Q + 1)
  have hl : Real.log ((Q + 1 : ℕ) : ℝ) = Real.log ((Q : ℝ) + 1) := by push_cast; rfl
  rw [hl] at h3
  have : (Q : ℝ) / 2 * ∑ k ∈ Ico 1 (Q + 1), (1 : ℝ) / k ≤ (Q : ℝ) / 2 * (1 + Real.log ((Q : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

theorem spacing_sum2 {ι : Type*} [DecidableEq ι] (T : Finset ι) (r v : ι → ℝ) (Q : ℕ) (hQ : 1 ≤ Q)
    (U : ℝ) (hU : 0 ≤ U)
    (hr : ∀ i ∈ T, |r i| ≤ 1) (hv0 : ∀ i ∈ T, 0 ≤ v i) (hvU : ∀ i ∈ T, v i ≤ U)
    (hvr : ∀ i ∈ T, 0 < |r i| → v i ≤ 1 / (2 * |r i|))
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 / (Q : ℝ) ≤ |r i - r j|) :
    ∑ i ∈ T, v i ^ 2 ≤ 2 * U ^ 2 + U * Q * (1 + Real.log (Q + 1)) := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  set F : ℕ → ℝ := fun k => if k = 0 then U ^ 2 else U * (Q : ℝ) / (2 * k) with hF
  have hF0 : ∀ k, 0 ≤ F k := fun k => by
    simp only [hF]; split_ifs <;> positivity
  have hK : ∀ i ∈ T, |r i| * Q < ((Q + 1 : ℕ) : ℝ) := fun i hi => by
    push_cast
    have := mul_le_mul_of_nonneg_right (hr i hi) hQ0.le
    linarith
  have h := bucket_gen T r (fun i => v i ^ 2) hQ0 (Q + 1) hK hsep F hF0 (fun i hi => by
    set k := ⌊|r i| * Q⌋₊ with hk
    by_cases h0 : k = 0
    · simp only [hF, h0, if_true]; exact pow_le_pow_left₀ (hv0 i hi) (hvU i hi) 2
    · simp only [hF, h0, if_false]
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h0
      have hkle : (k : ℝ) ≤ |r i| * Q := Nat.floor_le (mul_nonneg (abs_nonneg _) hQ0.le)
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      have hrpos : 0 < |r i| := by
        by_contra hnp
        have : |r i| = 0 := le_antisymm (not_lt.mp hnp) (abs_nonneg _)
        rw [this, zero_mul] at hkle; linarith
      have h1 : v i ≤ (Q : ℝ) / (2 * k) := by
        refine (hvr i hi hrpos).trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc v i ^ 2 = v i * v i := by ring
        _ ≤ U * ((Q : ℝ) / (2 * k)) := mul_le_mul (hvU i hi) h1 (hv0 i hi) hU
        _ = U * Q / (2 * k) := by ring) (fun i hi => by positivity)
  refine h.trans ?_
  rw [sum_range_split (Q + 1) (by omega) F]
  have h0 : F 0 = U ^ 2 := by simp [hF]
  have h2 : ∑ k ∈ Ico 1 (Q + 1), F k = ∑ k ∈ Ico 1 (Q + 1), U * (Q : ℝ) / 2 * (1 / k) := by
    refine sum_congr rfl (fun k hk => ?_)
    have : k ≠ 0 := by rw [mem_Ico] at hk; omega
    simp only [hF, this, if_false]; field_simp
  rw [h0, h2, ← mul_sum]
  have h3 := sum_inv_le (Q + 1)
  have hl : Real.log ((Q + 1 : ℕ) : ℝ) = Real.log ((Q : ℝ) + 1) := by push_cast; rfl
  rw [hl] at h3
  have : U * (Q : ℝ) / 2 * ∑ k ∈ Ico 1 (Q + 1), (1 : ℝ) / k ≤
      U * (Q : ℝ) / 2 * (1 + Real.log ((Q : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

end H4P.SpecD5.LMS.S3

#print axioms H4P.SpecD5.LMS.S3.bucket_gen
#print axioms H4P.SpecD5.LMS.S3.spacing_sum1
#print axioms H4P.SpecD5.LMS.S3.spacing_sum2
