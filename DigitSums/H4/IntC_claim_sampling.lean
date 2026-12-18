import Mathlib
import DigitSums.H4.IntSkeleton

open Finset Polynomial
open scoped Classical

namespace H4.Int

noncomputable section

/-- a sum over `range (4X)` of a function supported in `[0, 4X)` is the sum over `[-X, 5X)`. -/
theorem claim_sampling_rangeZ {E : Type*} [AddCommMonoid E] (Xn : ℕ) (φ : ℤ → E)
    (hφ : ∀ x, ¬ (0 ≤ x ∧ x < 4 * (Xn : ℤ)) → φ x = 0) :
    ∑ x ∈ range (4 * Xn), φ (x : ℤ) = ∑ x ∈ Ico (-(Xn : ℤ)) (5 * Xn), φ x := by
  have hm : ∑ x ∈ range (4 * Xn), φ (x : ℤ)
      = ∑ x ∈ (range (4 * Xn)).map (Nat.castEmbedding : ℕ ↪ ℤ), φ x := by
    rw [Finset.sum_map]; rfl
  rw [hm]
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simp only [Finset.mem_Ico]; omega
  · intro x _ hx
    apply hφ
    rintro ⟨h0, h1⟩
    apply hx
    simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    exact ⟨x.toNat, by omega, by omega⟩

/-- translation invariance of a sum over `[-X, 5X)` of a function supported in `[0, 4X)`,
for shifts `0 ≤ s ≤ X`. -/
theorem claim_sampling_shift {E : Type*} [AddCommMonoid E] (Xn : ℕ) (s : ℤ) (hs0 : 0 ≤ s)
    (hs : s ≤ Xn) (φ : ℤ → E) (hφ : ∀ x, ¬ (0 ≤ x ∧ x < 4 * (Xn : ℤ)) → φ x = 0) :
    ∑ x ∈ Ico (-(Xn : ℤ)) (5 * Xn), φ (x + s) = ∑ x ∈ Ico (-(Xn : ℤ)) (5 * Xn), φ x := by
  have h1 : ∑ x ∈ Ico (-(Xn : ℤ)) (5 * Xn), φ (x + s)
      = ∑ x ∈ Ico (-(Xn : ℤ) + s) (5 * Xn + s), φ x := by
    rw [← Finset.map_add_right_Ico, Finset.sum_map]; rfl
  have key : ∀ lo hi : ℤ, lo ≤ 0 → 4 * (Xn : ℤ) ≤ hi →
      ∑ x ∈ Ico lo hi, φ x = ∑ x ∈ Ico 0 (4 * (Xn : ℤ)), φ x := by
    intro lo hi hlo hhi
    symm
    apply Finset.sum_subset
    · intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega
    · intro x _ hx; apply hφ; simpa [Finset.mem_Ico] using hx
  rw [h1, key (-(Xn : ℤ) + s) (5 * Xn + s) (by omega) (by omega),
    key (-(Xn : ℤ)) (5 * Xn) (by omega) (by omega)]

/-- the counting bound for the boundary layer. -/
theorem claim_sampling_count (Xn a a' r : ℕ) :
    ∑ x ∈ range (4 * Xn), (if (x : ℤ) ∈ Ico ((a : ℤ) - r) (a + r) ∪ Ico ((a' : ℤ) - r) (a' + r)
      then (1 : ℝ) else 0) ≤ 4 * r := by
  rw [Finset.sum_boole]
  set U := Ico ((a : ℤ) - r) (a + r) ∪ Ico ((a' : ℤ) - r) (a' + r) with hU
  have h1 : ((range (4 * Xn)).filter (fun x : ℕ => (x : ℤ) ∈ U)).card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun x : ℕ => (x : ℤ))
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx
      exact hx.2
    · intro x _ y _ h; exact Nat.cast_injective h
  have h2 : U.card ≤ 4 * r := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Int.card_Ico, Int.card_Ico]
    omega
  exact_mod_cast h1.trans h2

/-- the abstract sampling step: the normalized sum over `[a, a')` is the average over shifts
`S i` (`0 ≤ S < ρ`, `S ≤ X`) of the law `J` restricted to retained `x`, up to the mass error
`em` (twice), the stability error `εs` and the boundary layer. -/
theorem claim_sampling_core (Xn : ℕ) (hXn : 1 ≤ Xn) (Ms : Finset ℕ) (J : ℤ → ℕ → ℝ)
    (hJ0 : ∀ x M, 0 ≤ J x M) (hJs : ∀ x M, ¬ (0 ≤ x ∧ x < 4 * (Xn : ℤ)) → J x M = 0)
    (f : ℤ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (a a' : ℕ) (ha : Xn ≤ a) (ha' : a' ≤ 2 * Xn)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    {ι : Type*} (T : Finset ι) (hT : T.Nonempty) (S : ι → ℕ → ℤ)
    (hS0 : ∀ i ∈ T, ∀ M ∈ Ms, 0 ≤ S i M) (hSρ : ∀ i ∈ T, ∀ M ∈ Ms, (S i M : ℝ) < ρ)
    (hSX : ∀ i ∈ T, ∀ M ∈ Ms, S i M ≤ Xn) (em εs : ℝ)
    (hem : ∑ x ∈ range (4 * Xn), |∑ M ∈ Ms, J x M - ((4 * Xn : ℕ) : ℝ)⁻¹| ≤ em)
    (hes : ∀ i ∈ T, ∑ x ∈ Ico (-(Xn : ℤ)) (5 * Xn), ∑ M ∈ Ms, |J (x + S i M) M - J x M| ≤ εs) :
    ‖∑ n ∈ Ico a a', f n‖ ≤
      4 * Xn * ∑ x ∈ range (4 * Xn), ∑ M ∈ Ms, J x M *
        (if (a : ℝ) + ρ ≤ x ∧ (x : ℝ) + ρ ≤ a' then 1 else 0) *
        ‖((T.card : ℂ))⁻¹ * ∑ i ∈ T, f (x + S i M)‖
      + 4 * Xn * (2 * em + εs) + 4 * (⌈ρ⌉₊ : ℝ) := by
  set X4 : ℝ := ((4 * Xn : ℕ) : ℝ) with hX4
  have hX4pos : 0 < X4 := by rw [hX4]; exact_mod_cast (by omega : 0 < 4 * Xn)
  have hX4' : X4 = 4 * (Xn : ℝ) := by rw [hX4]; push_cast; ring
  set g : ℤ → ℂ := fun n => if (a : ℤ) ≤ n ∧ n < a' then f n else 0 with hg
  have hg1 : ∀ n, ‖g n‖ ≤ 1 := by
    intro n
    simp only [hg]
    split_ifs
    · exact hf n
    · simp
  have hgs : ∀ x, ¬ (0 ≤ x ∧ x < 4 * (Xn : ℤ)) → g x = 0 := by
    intro x hx; simp only [hg]; rw [if_neg]; omega
  -- step 1: the sum over `[a, a')` as a sum of `g` over `range (4X)`
  have hSig : ∑ n ∈ Ico a a', f n = ∑ x ∈ range (4 * Xn), g x := by
    have : ∀ x ∈ range (4 * Xn), g x = if x ∈ Ico a a' then f x else 0 := by
      intro x _
      simp only [hg, Finset.mem_Ico, Nat.cast_le, Nat.cast_lt]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_mem, Finset.inter_eq_right.2]
    intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
  -- step 2: the `x`-marginal is uniform up to `em`
  set A0 : ℂ := ∑ x ∈ range (4 * Xn), ∑ M ∈ Ms, (J x M : ℂ) * g x with hA0
  have h2 : ‖(X4 : ℂ)⁻¹ * ∑ n ∈ Ico a a', f n - A0‖ ≤ em := by
    have e : (X4 : ℂ)⁻¹ * ∑ n ∈ Ico a a', f n - A0
        = ∑ x ∈ range (4 * Xn), (((X4⁻¹ - ∑ M ∈ Ms, J x M : ℝ)) : ℂ) * g x := by
      rw [hSig, hA0, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast; rw [sub_mul, Finset.sum_mul]
    rw [e]
    refine (norm_sum_le _ _).trans (le_trans ?_ hem)
    refine Finset.sum_le_sum fun x _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg1 _)
  -- step 3: stability under each shift
  have h3 : ∀ i ∈ T, ‖A0 - ∑ x ∈ range (4 * Xn), ∑ M ∈ Ms, (J x M : ℂ) * g (x + S i M)‖ ≤ εs := by
    intro i hi
    have eA0 : A0 = ∑ M ∈ Ms, ∑ x ∈ Ico (-(Xn : ℤ)) (5 * Xn),
        (J (x + S i M) M : ℂ) * g (x + S i M) := by
      rw [hA0, Finset.sum_comm]
      refine Finset.sum_congr rfl fun M hM => ?_
      rw [claim_sampling_shift Xn (S i M) (hS0 i hi M hM) (hSX i hi M hM)
        (fun x => (J x M : ℂ) * g x) (fun x hx => by simp [hgs x hx])]
      exact claim_sampling_rangeZ Xn (fun x => (J x M : ℂ) * g x) (fun x hx => by simp [hgs x hx])
    have eAi : ∑ x ∈ range (4 * Xn), ∑ M ∈ Ms, (J x M : ℂ) * g (x + S i M)
        = ∑ M ∈ Ms, ∑ x ∈ Ico (-(Xn : ℤ)) (5 * Xn), (J x M : ℂ) * g (x + S i M) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun M _ => ?_
      exact claim_sampling_rangeZ Xn (fun x => (J x M : ℂ) * g (x + S i M))
        (fun x hx => by simp [hJs x M hx])
    rw [eA0, eAi, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ M ∈ Ms, ‖∑ x ∈ Ico (-(Xn : ℤ)) (5 * Xn), (J (x + S i M) M : ℂ) * g (x + S i M)
          - ∑ x ∈ Ico (-(Xn : ℤ)) (5 * Xn), (J x M : ℂ) * g (x + S i M)‖
        ≤ ∑ M ∈ Ms, ∑ x ∈ Ico (-(Xn : ℤ)) (5 * Xn), |J (x + S i M) M - J x M| := by
          refine Finset.sum_le_sum fun M _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (hg1 _)
      _ = ∑ x ∈ Ico (-(Xn : ℤ)) (5 * Xn), ∑ M ∈ Ms, |J (x + S i M) M - J x M| := Finset.sum_comm
      _ ≤ εs := hes i hi
  -- step 4: restricting to retained `x` costs the boundary layer
  set rN : ℕ := ⌈ρ⌉₊ with hrN
  have hρr : ρ ≤ (rN : ℝ) := Nat.le_ceil ρ
  set U : Finset ℤ := Ico ((a : ℤ) - rN) (a + rN) ∪ Ico ((a' : ℤ) - rN) (a' + rN) with hU
  set ind : ℕ → ℝ := fun x => if (a : ℝ) + ρ ≤ x ∧ (x : ℝ) + ρ ≤ a' then 1 else 0 with hind
  set bd : ℕ → ℝ := fun x => if (x : ℤ) ∈ U then 1 else 0 with hbd
  have hpt : ∀ i ∈ T, ∀ M ∈ Ms, ∀ x : ℕ,
      ‖g (x + S i M) - ((ind x : ℝ) : ℂ) * f (x + S i M)‖ ≤ bd x := by
    intro i hi M hM x
    set s := S i M with hs
    have hs0 : 0 ≤ s := hS0 i hi M hM
    have hsρ : (s : ℝ) < ρ := hSρ i hi M hM
    have hsr : s < (rN : ℤ) := by
      have : (s : ℝ) < (rN : ℝ) := lt_of_lt_of_le hsρ hρr
      exact_mod_cast this
    have hbd0 : 0 ≤ bd x := by simp only [hbd]; split_ifs <;> norm_num
    by_cases hI : (a : ℝ) + ρ ≤ x ∧ (x : ℝ) + ρ ≤ a'
    · have hi1 : ind x = 1 := by simp only [hind]; rw [if_pos hI]
      have hlo : (a : ℤ) ≤ x + s := by
        have : (a : ℝ) ≤ (((x : ℤ) + s : ℤ) : ℝ) := by
          push_cast
          have : (0 : ℝ) ≤ s := by exact_mod_cast hs0
          linarith [hI.1]
        exact_mod_cast this
      have hhi : (x : ℤ) + s < a' := by
        have : (((x : ℤ) + s : ℤ) : ℝ) < (a' : ℝ) := by
          push_cast; linarith [hI.2]
        exact_mod_cast this
      have : g (x + s) = f (x + s) := by simp only [hg]; rw [if_pos ⟨hlo, hhi⟩]
      rw [hi1, this]; simpa using hbd0
    · have hi0 : ind x = 0 := by simp only [hind]; rw [if_neg hI]
      rw [hi0]
      simp only [Complex.ofReal_zero, zero_mul, sub_zero]
      by_cases hin : (a : ℤ) ≤ x + s ∧ (x : ℤ) + s < a'
      · have hxU : (x : ℤ) ∈ U := by
          rw [hU, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
          rcases not_and_or.1 hI with h | h
          · left
            have h' : (x : ℝ) < (a : ℝ) + rN := by linarith
            have h'' : (x : ℤ) < (a : ℤ) + rN := by exact_mod_cast h'
            omega
          · right
            have h' : (a' : ℝ) - rN < (x : ℝ) := by push_neg at h; linarith
            have h'' : (a' : ℤ) - rN < (x : ℤ) := by exact_mod_cast h'
            omega
        have : bd x = 1 := by simp only [hbd]; rw [if_pos hxU]
        rw [this]; exact hg1 _
      · have : g (x + s) = 0 := by simp only [hg]; rw [if_neg hin]
        rw [this, norm_zero]; exact hbd0
  set B : ι → ℂ := fun i => ∑ x ∈ range (4 * Xn), ∑ M ∈ Ms,
    ((J x M * ind x : ℝ) : ℂ) * f (x + S i M) with hB
  have h4 : ∀ i ∈ T, ‖∑ x ∈ range (4 * Xn), ∑ M ∈ Ms, (J x M : ℂ) * g (x + S i M) - B i‖
      ≤ em + X4⁻¹ * (4 * rN) := by
    intro i hi
    have e1 : ∑ x ∈ range (4 * Xn), ∑ M ∈ Ms, (J x M : ℂ) * g (x + S i M) - B i
        = ∑ x ∈ range (4 * Xn), ∑ M ∈ Ms, (J x M : ℂ) *
            (g (x + S i M) - ((ind x : ℝ) : ℂ) * f (x + S i M)) := by
      rw [hB, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun M _ => ?_
      push_cast; ring
    rw [e1]
    have e2 : ‖∑ x ∈ range (4 * Xn), ∑ M ∈ Ms, (J x M : ℂ) *
            (g (x + S i M) - ((ind x : ℝ) : ℂ) * f (x + S i M))‖
        ≤ ∑ x ∈ range (4 * Xn), (∑ M ∈ Ms, J x M) * bd x := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun M hM => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hJ0 _ _)]
      exact mul_le_mul_of_nonneg_left (hpt i hi M hM x) (hJ0 _ _)
    refine e2.trans ?_
    have e3 : ∀ x ∈ range (4 * Xn), (∑ M ∈ Ms, J x M) * bd x
        ≤ |∑ M ∈ Ms, J x M - X4⁻¹| + X4⁻¹ * bd x := by
      intro x _
      have hb0 : 0 ≤ bd x := by simp only [hbd]; split_ifs <;> norm_num
      have hb1 : bd x ≤ 1 := by simp only [hbd]; split_ifs <;> norm_num
      have hJn : 0 ≤ ∑ M ∈ Ms, J x M := Finset.sum_nonneg fun M _ => hJ0 _ _
      have := le_abs_self (∑ M ∈ Ms, J x M - X4⁻¹)
      have h' : (∑ M ∈ Ms, J x M - X4⁻¹) * bd x ≤ |∑ M ∈ Ms, J x M - X4⁻¹| := by
        rcases le_or_gt 0 (∑ M ∈ Ms, J x M - X4⁻¹) with h | h
        · calc _ ≤ (∑ M ∈ Ms, J x M - X4⁻¹) * 1 := mul_le_mul_of_nonneg_left hb1 h
            _ ≤ _ := by rw [mul_one]; exact this
        · have : (∑ M ∈ Ms, J x M - X4⁻¹) * bd x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le hb0
          linarith [abs_nonneg (∑ M ∈ Ms, J x M - X4⁻¹)]
      nlinarith
    refine (Finset.sum_le_sum e3).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hc := claim_sampling_count Xn a a' rN
    have : X4⁻¹ * ∑ x ∈ range (4 * Xn), bd x ≤ X4⁻¹ * (4 * rN) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    linarith
  -- step 5: combine and average over the shifts
  set β : ℝ := em + εs + (em + X4⁻¹ * (4 * rN)) with hβ
  have h5 : ∀ i ∈ T, ‖(X4 : ℂ)⁻¹ * ∑ n ∈ Ico a a', f n - B i‖ ≤ β := by
    intro i hi
    have e : (X4 : ℂ)⁻¹ * ∑ n ∈ Ico a a', f n - B i
        = ((X4 : ℂ)⁻¹ * ∑ n ∈ Ico a a', f n - A0)
          + (A0 - ∑ x ∈ range (4 * Xn), ∑ M ∈ Ms, (J x M : ℂ) * g (x + S i M))
          + (∑ x ∈ range (4 * Xn), ∑ M ∈ Ms, (J x M : ℂ) * g (x + S i M) - B i) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
    have := h3 i hi
    have := h4 i hi
    linarith [h2]
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hTc' : (T.card : ℂ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
  have h6 : ‖(X4 : ℂ)⁻¹ * ∑ n ∈ Ico a a', f n - ((T.card : ℂ))⁻¹ * ∑ i ∈ T, B i‖ ≤ β := by
    have e : (X4 : ℂ)⁻¹ * ∑ n ∈ Ico a a', f n - ((T.card : ℂ))⁻¹ * ∑ i ∈ T, B i
        = ((T.card : ℂ))⁻¹ * ∑ i ∈ T, ((X4 : ℂ)⁻¹ * ∑ n ∈ Ico a a', f n - B i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ hTc', one_mul]
    rw [e, norm_mul, norm_inv, Complex.norm_natCast]
    have : ‖∑ i ∈ T, ((X4 : ℂ)⁻¹ * ∑ n ∈ Ico a a', f n - B i)‖ ≤ T.card * β := by
      refine (norm_sum_le _ _).trans ?_
      have := Finset.sum_le_card_nsmul T _ β h5
      rw [nsmul_eq_mul] at this
      exact this
    calc (T.card : ℝ)⁻¹ * ‖∑ i ∈ T, ((X4 : ℂ)⁻¹ * ∑ n ∈ Ico a a', f n - B i)‖
        ≤ (T.card : ℝ)⁻¹ * (T.card * β) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = β := by field_simp
  set Rm : ℝ := ∑ x ∈ range (4 * Xn), ∑ M ∈ Ms, J x M *
        (if (a : ℝ) + ρ ≤ x ∧ (x : ℝ) + ρ ≤ a' then 1 else 0) *
        ‖((T.card : ℂ))⁻¹ * ∑ i ∈ T, f (x + S i M)‖ with hRm
  have h7 : ‖((T.card : ℂ))⁻¹ * ∑ i ∈ T, B i‖ ≤ Rm := by
    have e : ((T.card : ℂ))⁻¹ * ∑ i ∈ T, B i = ∑ x ∈ range (4 * Xn), ∑ M ∈ Ms,
        ((J x M * ind x : ℝ) : ℂ) * (((T.card : ℂ))⁻¹ * ∑ i ∈ T, f (x + S i M)) := by
      rw [hB, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun M _ => ?_))
    have hind0 : 0 ≤ ind x := by simp only [hind]; split_ifs <;> norm_num
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hJ0 _ _) hind0)]
  have h8 : ‖(X4 : ℂ)⁻¹ * ∑ n ∈ Ico a a', f n‖ ≤ Rm + β := by
    have := norm_sub_norm_le ((X4 : ℂ)⁻¹ * ∑ n ∈ Ico a a', f n)
      (((T.card : ℂ))⁻¹ * ∑ i ∈ T, B i)
    linarith
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hX4pos.le] at h8
  have h9 : ‖∑ n ∈ Ico a a', f n‖ ≤ X4 * (Rm + β) := by
    rw [inv_mul_le_iff₀ hX4pos] at h8; exact h8
  have hβ' : X4 * β = 4 * Xn * (2 * em + εs) + 4 * (rN : ℝ) := by
    rw [hβ, hX4']; field_simp; ring
  calc ‖∑ n ∈ Ico a a', f n‖ ≤ X4 * (Rm + β) := h9
    _ = 4 * Xn * Rm + 4 * Xn * (2 * em + εs) + 4 * (rN : ℝ) := by
        rw [mul_add, hβ', hX4']; ring

/-- the sampling step at one scale, for a concrete context. -/
theorem claim_sampling_at (ct : Ctx) (γ : ℝ) (Rp : ℝ[X]) (a a' : ℕ) (hXn : 1 ≤ ct.Xn)
    (ha : ct.Xn ≤ a) (ha' : a' ≤ 2 * ct.Xn) (em εs : ℝ)
    (hem : ∑ x ∈ range (4 * ct.Xn), |∑ M ∈ ct.Mset, ct.jw x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| ≤ em)
    (hes : ∀ (u : Fin ct.H → ℕ → ℤ) (y : ℕ → ℤ),
      (∀ h M, (|u h M| : ℝ) ≤ ct.Xr ^ (ct.Δ / 10)) → (∀ M, (|y M| : ℝ) ≤ ct.Xr ^ (ct.Δ / 10)) →
      ∑ x ∈ Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ ct.Mset,
        |ct.Wext 1 (x + ∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M) M - ct.Wext 1 x M|
          / ct.Z 1 / (4 * (ct.Xn : ℝ) * ct.Mset.card) ≤ εs)
    (hu : ∀ u ∈ ct.ubox, ∀ h, (u h : ℝ) ≤ ct.Xr ^ (ct.Δ / 10))
    (hy : ∀ y < ct.Y, (y : ℝ) ≤ ct.Xr ^ (ct.Δ / 10))
    (hS : ∀ M ∈ ct.Mset, ∀ u ∈ ct.ubox, ∀ y < ct.Y,
      ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ) < ct.Xr ^ (0.95 : ℝ) ∧
      ∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y ≤ ct.Xn)
    (hR : ∀ h, 1 ≤ ct.R h) (hY : 1 ≤ ct.Y) :
    ‖∑ n ∈ Ico a a', ct.F γ Rp n‖ ≤ 4 * ct.Xn * ct.model γ Rp a a'
      + 4 * ct.Xn * (2 * em + εs) + 4 * (⌈ct.Xr ^ (0.95 : ℝ)⌉₊ : ℝ) := by
  set T := ct.ubox ×ˢ range ct.Y with hTdef
  have hT : T.Nonempty := by
    refine ⟨(fun _ => 0, 0), ?_⟩
    simp only [hTdef, Finset.mem_product, Ctx.ubox, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun h => by have := hR h; omega, by omega⟩
  set S : (Fin ct.H → ℕ) × ℕ → ℕ → ℤ :=
    fun i M => ∑ h : Fin ct.H, ct.q h M * (i.1 h : ℤ) + (ct.Q : ℤ) * i.2 with hSdef
  have hJs : ∀ x M, ¬ (0 ≤ x ∧ x < 4 * (ct.Xn : ℤ)) → ct.jw x M = 0 := by
    intro x M hx
    unfold Ctx.jw Ctx.Wext
    rw [if_neg hx]; simp
  have hf : ∀ n, ‖ct.F γ Rp n‖ ≤ 1 := by
    intro n; unfold Ctx.F; rw [H4.norm_e]
  have hS0 : ∀ i ∈ T, ∀ M ∈ ct.Mset, 0 ≤ S i M := by
    intro i _ M _
    simp only [hSdef]
    refine add_nonneg (Finset.sum_nonneg fun h _ => mul_nonneg ?_ (by positivity)) (by positivity)
    unfold Ctx.q; positivity
  have hSρ : ∀ i ∈ T, ∀ M ∈ ct.Mset, (S i M : ℝ) < ct.Xr ^ (0.95 : ℝ) := by
    intro i hi M hM
    rw [hTdef, Finset.mem_product, Finset.mem_range] at hi
    exact (hS M hM i.1 hi.1 i.2 hi.2).1
  have hSX : ∀ i ∈ T, ∀ M ∈ ct.Mset, S i M ≤ ct.Xn := by
    intro i hi M hM
    rw [hTdef, Finset.mem_product, Finset.mem_range] at hi
    exact (hS M hM i.1 hi.1 i.2 hi.2).2
  have hes' : ∀ i ∈ T, ∑ x ∈ Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ ct.Mset,
      |ct.jw (x + S i M) M - ct.jw x M| ≤ εs := by
    intro i hi
    rw [hTdef, Finset.mem_product, Finset.mem_range] at hi
    have hb := hes (fun h _ => (i.1 h : ℤ)) (fun _ => (i.2 : ℤ))
      (fun h _ => by simpa using hu i.1 hi.1 h) (fun _ => by simpa using hy i.2 hi.2)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_) hb
    have hZ := ct.Z_nonneg 1
    have hK : (0 : ℝ) ≤ 4 * (ct.Xn : ℝ) * ct.Mset.card := by positivity
    unfold Ctx.jw
    rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_nonneg hZ, abs_of_nonneg hK, add_assoc]
  have core := claim_sampling_core ct.Xn hXn ct.Mset ct.jw ct.jw_nonneg hJs (ct.F γ Rp) hf a a'
    ha ha' (ct.Xr ^ (0.95 : ℝ)) (by unfold Ctx.Xr; positivity) T hT S hS0 hSρ hSX em εs hem hes'
  refine core.trans (le_of_eq ?_)
  have hc : ((T.card : ℕ) : ℂ) = (∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y := by
    rw [hTdef, Finset.card_product, Finset.card_range, Ctx.ubox, Fintype.card_piFinset]
    simp
  have e : ∀ (x : ℕ) (M : ℕ), ((T.card : ℂ))⁻¹ * ∑ i ∈ T, ct.F γ Rp (x + S i M)
      = ((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
          ∑ u ∈ ct.ubox, ∑ y ∈ range ct.Y, ct.F γ Rp (ct.pos x M u y) := by
    intro x M
    rw [hc, hTdef, Finset.sum_product]
    simp only [hSdef, Ctx.pos, add_assoc]
  unfold Ctx.model
  simp only [e]

theorem claim_sampling_digit_lt (m : ℕ) : ∀ (k : ℕ) (c : Fin k → ℕ), (∀ i, c i < m) →
    ∑ i : Fin k, c i * m ^ (i : ℕ) < m ^ k := by
  intro k
  induction k with
  | zero => intro c _; simp
  | succ k ih =>
    intro c hc
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => c (Fin.castSucc i)) (fun i => hc _)
    simp only [Fin.coe_castSucc, Fin.val_last] at h1 ⊢
    have h2 := hc (Fin.last k)
    have h3 : (c (Fin.last k) + 1) * m ^ k ≤ m * m ^ k := Nat.mul_le_mul_right _ h2
    rw [pow_succ]
    nlinarith

theorem claim_sampling_digitSet_lt (m : ℕ) (E : Finset ℕ) (k : ℕ) (hE : ∀ x ∈ E, x < m)
    (e : ℕ) (he : e ∈ digitSet m E k) : e < m ^ k := by
  unfold digitSet at he
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 he
  rw [Fintype.mem_piFinset] at hc
  exact claim_sampling_digit_lt m k c (fun i => hE (c i) (hc i))

theorem claim_sampling_powle (b ν n : ℕ) (hb : 1 ≤ b) (t : ℝ) (h : (n : ℝ) ≤ t * ν) :
    (b : ℝ) ^ n ≤ ((b : ℝ) ^ ν) ^ t := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  rw [← Real.rpow_natCast (b : ℝ) n, ← Real.rpow_natCast (b : ℝ) ν, ← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hb1 (by linarith [mul_comm (ν : ℝ) t])

/-- the band count is bounded (as in `claim_L_growth`). -/
theorem claim_sampling_Hbound (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands)
    (hB : BandsOK P pr ν bd) (hΔ : 0 < Dl P.natDegree pr) (hCPν : pr.CP ≤ ν) (hν1 : 1 ≤ ν) :
    (bd.H : ℝ) ≤ 4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr := by
  obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hB
  have tele : ∀ n, n < bd.H → ∑ h ∈ Finset.range (n + 1),
      ((bd.top h : ℝ) - bd.bot h) = bd.top n - bd.bot 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
      ring
  have hsum := tele (bd.H - 1) (by omega)
  rw [show bd.H - 1 + 1 = bd.H by omega, htop, hbot] at hsum
  have hlow : ∀ h ∈ Finset.range bd.H,
      Dl P.natDegree pr * ν / 4 ≤ ((bd.top h : ℝ) - bd.bot h) :=
    fun h hh => (hlen h (Finset.mem_range.1 hh)).1
  have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
  rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  have hCPr : (pr.CP : ℝ) ≤ ν := by exact_mod_cast hCPν
  have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
  push_cast at hcn hA
  have key : (bd.H : ℝ) * (Dl P.natDegree pr * ν) ≤ 4 * (((P.natDegree : ℝ) + 1) * ν) := by
    nlinarith
  rw [le_div_iff₀ hΔ]
  have hν0 : (0 : ℝ) < ν := by linarith
  nlinarith

set_option maxHeartbeats 2000000 in
theorem claim_sampling_proof (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
          ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + Rp.eval (n : ℝ))‖
            ≤ 4 * (b : ℝ) ^ ν * (cts ν).model γ Rp a a' + C * ((b : ℝ) ^ ν) ^ (1 - c))) := by
  have hreg := regime_and (claim_mass b hb P hd hlead) (claim_stability b hb P hd hlead)
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨k0, hk⟩ := hreg m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨k0, fun k hk0 hkl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hkl
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd3 : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
  have hlam : 0 < lam P.natDegree := by unfold lam; positivity
  have hlam' : lam P.natDegree ≤ 1 / 3000 := by
    unfold lam
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set Δ : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔdef
  have hΔ : 0 < Δ := by positivity
  refine ⟨min η0 (min (Δ / 10) (1 / 1000)),
    lt_min hη0 (lt_min (by positivity) (by norm_num)), fun η1 h1 h2 => ?_⟩
  have h2a : η1 < η0 := lt_of_lt_of_le h2 (min_le_left _ _)
  have h2b : η1 < Δ / 10 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_left _ _))
  have h2c : η1 < 1 / 1000 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2a
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  obtain ⟨hMass, hStab⟩ := G χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  intro ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, HM⟩ := hMass ν1 bands hbands
  obtain ⟨c2, hc2, Cs, hCs, νs, HS⟩ := hStab ν1 bands hbands
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hDl : Dl P.natDegree pr = Δ := rfl
  set HB : ℝ := 4 * ((P.natDegree : ℝ) + 1) / Δ with hHB
  have hHB0 : 0 ≤ HB := by positivity
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  have tend : ∀ s : ℝ, 0 < s → ∀ K : ℝ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → K ≤ ((b : ℝ) ^ ν) ^ s := by
    intro s hs K
    have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ s) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hs).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
    exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)
  obtain ⟨νa, hνa⟩ := tend 0.049 (by norm_num) 2
  obtain ⟨νb, hνb⟩ := tend 0.849 (by norm_num) (4 * HB + 1)
  have hc : 0 < min (min cm c2) (1 / 20) := lt_min (lt_min hcm hc2) (by norm_num)
  refine ⟨min (min cm c2) (1 / 20), hc, 8 * Cm + 4 * Cs + 8, by positivity,
    max (max ν1 (max CP 1)) (max (max νm νs) (max νa νb)), ?_⟩
  intro ν hν a a' ha ha' Rp hRp
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνm : νm ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνs : νs ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνa' : νa ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνb' : νb ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXr : ct.Xr = X := rfl
  have hXnr : (ct.Xn : ℝ) = X := by simp [Ctx.Xn, ct, X]
  have hXn1 : 1 ≤ ct.Xn := by
    have : (1 : ℝ) ≤ ct.Xn := by rw [hXnr]; exact hX1
    exact_mod_cast this
  have hBν := hbands ν hν1
  have hctΔ : ct.Δ = Δ := rfl
  -- coordinates
  have hηle : ∀ h : ℕ, ct.η h ≤ η1 := by
    intro h
    show χ ^ (2 * h) * η1 ≤ η1
    have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
    nlinarith
  have hη0' : ∀ h : ℕ, 0 ≤ ct.η h := fun h => by
    show 0 ≤ χ ^ (2 * h) * η1
    positivity
  have hRle : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hX0.le _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (hηle h)
  have hR1 : ∀ h : ℕ, 1 ≤ ct.R h := by
    intro h
    exact Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hX1 (hη0' h))
  have hXηΔ : X ^ η1 ≤ X ^ (Δ / 10) := Real.rpow_le_rpow_of_exponent_le hX1 h2b.le
  have hXη3 : X ^ η1 ≤ X ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 h2c.le
  have hu : ∀ u ∈ ct.ubox, ∀ h, (u h : ℝ) ≤ ct.Xr ^ (ct.Δ / 10) := by
    intro u hu h
    rw [Ctx.ubox, Fintype.mem_piFinset] at hu
    have h1 : u h < ct.R h := Finset.mem_range.1 (hu h)
    have h2 : (u h : ℝ) ≤ ct.R h := by exact_mod_cast h1.le
    rw [hXr, hctΔ]
    calc (u h : ℝ) ≤ ct.R h := h2
      _ ≤ X ^ η1 := hRle h
      _ ≤ X ^ (Δ / 10) := hXηΔ
  have huX : ∀ u ∈ ct.ubox, ∀ h, (u h : ℝ) ≤ X ^ (1 / 1000 : ℝ) := by
    intro u hu h
    rw [Ctx.ubox, Fintype.mem_piFinset] at hu
    have h1 : u h < ct.R h := Finset.mem_range.1 (hu h)
    have h2 : (u h : ℝ) ≤ ct.R h := by exact_mod_cast h1.le
    calc (u h : ℝ) ≤ ct.R h := h2
      _ ≤ X ^ η1 := hRle h
      _ ≤ X ^ (1 / 1000 : ℝ) := hXη3
  have hy : ∀ y < ct.Y, (y : ℝ) ≤ ct.Xr ^ (ct.Δ / 10) := by
    intro y hy
    have h2 : (y : ℝ) ≤ ct.Y := by exact_mod_cast hy.le
    rw [hXr, hctΔ]
    calc (y : ℝ) ≤ ct.Y := h2
      _ ≤ X ^ η1 := hRle ct.H
      _ ≤ X ^ (Δ / 10) := hXηΔ
  have hyX : ∀ y < ct.Y, (y : ℝ) ≤ X ^ (1 / 1000 : ℝ) := by
    intro y hy
    have h2 : (y : ℝ) ≤ ct.Y := by exact_mod_cast hy.le
    calc (y : ℝ) ≤ ct.Y := h2
      _ ≤ X ^ η1 := hRle ct.H
      _ ≤ X ^ (1 / 1000 : ℝ) := hXη3
  -- sizes of `b^{a_h}`, `M`, `Q`, `H`
  have hal : ∀ h : Fin ct.H, (b : ℝ) ^ (ct.bd.a h) ≤ X ^ (1 / 1000 : ℝ) := by
    intro h
    obtain ⟨-, -, -, -, l, -, -, e, he, e', -, -, hae⟩ := hBν.2.2.2.2 h h.2
    apply claim_sampling_powle b ν _ (by omega)
    have hemk : (e : ℝ) < (m : ℝ) ^ k := by
      exact_mod_cast claim_sampling_digitSet_lt m E k hE.2.1 e he
    have hmk : (0 : ℝ) < (m : ℝ) ^ k := by positivity
    have hfr : (e : ℝ) / (m : ℝ) ^ k ≤ 1 := (div_le_one hmk).2 hemk.le
    have hfr0 : 0 ≤ (e : ℝ) / (m : ℝ) ^ k := by positivity
    have hν0 : (0 : ℝ) ≤ ν := by positivity
    have hlo : 0 ≤ (a0 + lam P.natDegree * e / (m : ℝ) ^ k) * ν := by
      have : 0 ≤ lam P.natDegree * e / (m : ℝ) ^ k := by positivity
      nlinarith
    show ((bands ν).a h : ℝ) ≤ 1 / 1000 * ν
    rw [hae]
    refine (Nat.floor_le hlo).trans ?_
    have : lam P.natDegree * e / (m : ℝ) ^ k ≤ lam P.natDegree := by
      rw [mul_div_assoc]; nlinarith
    nlinarith
  have hMle : ∀ M ∈ ct.Mset, (M : ℝ) ≤ 2 * X ^ (1 / 20 : ℝ) := by
    intro M hM
    rw [Ctx.Mset, Finset.mem_Icc] at hM
    have h1 : (M : ℝ) ≤ 2 * ct.Xr ^ mu ct.d :=
      (Nat.cast_le.2 hM.2).trans (Nat.floor_le (by unfold Ctx.Xr; positivity))
    have hmu : mu ct.d ≤ 1 / 20 := by
      unfold mu
      split_ifs
      · norm_num
      · show lam P.natDegree ≤ 1 / 20
        linarith
    rw [hXr] at h1
    have := Real.rpow_le_rpow_of_exponent_le hX1 hmu
    linarith
  have hQ : (ct.Q : ℝ) ≤ X ^ (0.9 : ℝ) := by
    show ((b ^ Aex ν : ℕ) : ℝ) ≤ X ^ (0.9 : ℝ)
    push_cast
    apply claim_sampling_powle b ν _ (by omega)
    exact Nat.floor_le (by positivity)
  have hHle : (ct.H : ℝ) ≤ HB := by
    rw [hHB, ← hDl]
    exact claim_sampling_Hbound P pr ν (bands ν) hBν (by rw [hDl]; exact hΔ) hνCP hνone
  -- the shift bound
  have hXa := hνa ν hνa'
  have hXb := hνb ν hνb'
  have hS : ∀ M ∈ ct.Mset, ∀ u ∈ ct.ubox, ∀ y < ct.Y,
      ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ) < ct.Xr ^ (0.95 : ℝ) ∧
      ∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y ≤ ct.Xn := by
    intro M hM u hu y hy
    have hterm : ∀ h : Fin ct.H, ((ct.q h M * (u h : ℤ) : ℤ) : ℝ) ≤ 2 * X ^ (0.052 : ℝ) := by
      intro h
      have e1 : ((ct.q h M * (u h : ℤ) : ℤ) : ℝ) = (b : ℝ) ^ (ct.bd.a h) * M * u h := by
        unfold Ctx.q; push_cast; rfl
      rw [e1]
      have hp : X ^ (1 / 1000 : ℝ) * (2 * X ^ (1 / 20 : ℝ)) * X ^ (1 / 1000 : ℝ)
          = 2 * X ^ (0.052 : ℝ) := by
        rw [show (0.052 : ℝ) = 1 / 1000 + 1 / 20 + 1 / 1000 by norm_num,
          Real.rpow_add hX0, Real.rpow_add hX0]
        ring
      rw [← hp]
      have hu0 : (0 : ℝ) ≤ u h := by positivity
      have hM0 : (0 : ℝ) ≤ M := by positivity
      exact mul_le_mul (mul_le_mul (hal h) (hMle M hM) hM0 (by positivity)) (huX u hu h) hu0
        (by positivity)
    have hsum : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ) ≤ HB * (2 * X ^ (0.052 : ℝ)) := by
      rw [Int.cast_sum]
      calc ∑ h : Fin ct.H, ((ct.q h M * (u h : ℤ) : ℤ) : ℝ)
          ≤ ∑ h : Fin ct.H, 2 * X ^ (0.052 : ℝ) := Finset.sum_le_sum fun h _ => hterm h
        _ = (ct.H : ℝ) * (2 * X ^ (0.052 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ HB * (2 * X ^ (0.052 : ℝ)) := mul_le_mul_of_nonneg_right hHle (by positivity)
    have hQy : (((ct.Q : ℤ) * y : ℤ) : ℝ) ≤ X ^ (0.901 : ℝ) := by
      push_cast
      have hp : X ^ (0.9 : ℝ) * X ^ (1 / 1000 : ℝ) = X ^ (0.901 : ℝ) := by
        rw [← Real.rpow_add hX0]; norm_num
      rw [← hp]
      exact mul_le_mul (hQ) (hyX y hy) (by positivity) (by positivity)
    have hsplit1 : X ^ (0.901 : ℝ) = X ^ (0.849 : ℝ) * X ^ (0.052 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hsplit2 : X ^ (0.95 : ℝ) = X ^ (0.049 : ℝ) * X ^ (0.901 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hp52 : 0 < X ^ (0.052 : ℝ) := by positivity
    have hp901 : 0 < X ^ (0.901 : ℝ) := by positivity
    have k1 : HB * (2 * X ^ (0.052 : ℝ)) ≤ X ^ (0.901 : ℝ) / 2 := by
      rw [hsplit1]
      have := mul_le_mul_of_nonneg_right hXb hp52.le
      nlinarith
    have k2 : 2 * X ^ (0.901 : ℝ) ≤ X ^ (0.95 : ℝ) := by
      rw [hsplit2]; exact mul_le_mul_of_nonneg_right hXa hp901.le
    have hlt : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ)
        < X ^ (0.95 : ℝ) := by
      rw [Int.cast_add]
      linarith
    refine ⟨by rw [hXr]; exact hlt, ?_⟩
    have h95 : X ^ (0.95 : ℝ) ≤ X := by
      calc X ^ (0.95 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = X := Real.rpow_one X
    have : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ) ≤ ((ct.Xn : ℤ) : ℝ) := by
      rw [Int.cast_natCast, hXnr]; linarith
    exact_mod_cast this
  -- the sampling step at scale `ν`
  have hmain := claim_sampling_at ct γ Rp a a' hXn1 ha ha' (Cm * X ^ (-cm)) (Cs * X ^ (-c2))
    (HM ν hνm).2 (fun u y hu hy => HS ν hνs u y hu hy) hu hy hS hR1 (hR1 _)
  have hF : ∑ n ∈ Ico a a', ct.F γ Rp n
      = ∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + Rp.eval (n : ℝ)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [Ctx.F, ct]
  rw [hF, hXnr, hXr] at hmain
  refine hmain.trans ?_
  set c := min (min cm c2) (1 / 20 : ℝ) with hcdef
  have hcm' : c ≤ cm := (min_le_left _ _).trans (min_le_left _ _)
  have hc2' : c ≤ c2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc20 : c ≤ 1 / 20 := min_le_right _ _
  have ex : ∀ t : ℝ, c ≤ t → X * X ^ (-t) ≤ X ^ (1 - c) := by
    intro t ht
    rw [show X * X ^ (-t) = X ^ (1 - t) by
      rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have e1 := ex cm hcm'
  have e2 := ex c2 hc2'
  have hceil : (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ) ≤ 2 * X ^ (1 - c) := by
    have h1 : (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ) < X ^ (0.95 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : X ^ (0.95 : ℝ) ≤ X ^ (1 - c) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h3 : 1 ≤ X ^ (1 - c) := Real.one_le_rpow hX1 (by linarith)
    linarith
  have k1 := mul_le_mul_of_nonneg_left e1 hCm
  have k2 := mul_le_mul_of_nonneg_left e2 hCs
  have hrw : 4 * X * (2 * (Cm * X ^ (-cm)) + Cs * X ^ (-c2))
      = 8 * (Cm * (X * X ^ (-cm))) + 4 * (Cs * (X * X ^ (-c2))) := by ring
  rw [hrw]
  nlinarith

example : type_of% @claim_sampling_proof = type_of% @claim_sampling := rfl

end

end H4.Int
