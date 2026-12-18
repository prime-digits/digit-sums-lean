import Mathlib
import DigitSums.H4.IntPairSkeleton

/-!
# Q8010b, node `claimP_sampling` (PR l.82, INT §6 ¶2 l.109, pair version, `d ≥ 3`)

`claimP_sampling_holds` proves `claimP_sampling` from `claimP_mass` and `claimP_stability`.
Template: `IntC_claim_sampling.lean`.  The INT engines `claim_sampling_rangeZ`,
`claim_sampling_shift`, `claim_sampling_count`, `claim_sampling_digitSet_lt`,
`claim_sampling_powle` are called by name.  `claimP_sampling_core` is INT's
`claim_sampling_core` without the (unused) lower bound `X ≤ a` (windows here start at `X`
while `x` lives on `[0, 4bX)`, i.e. the core runs at `X' = bX`).  Per pair `(k₁, k₂)` the core
is applied to `J = K² · jw(·,·,k₁,k₂)`; the mass error is summed over pairs directly, and the
stability error per pair is the worst shift, realized by pair-dependent shifts (allowed in
`claimP_stability`).  The band count bound uses the pair upper edge `⌈d(1+t)ν⌉ + C_P`, `t ≤ 2`.
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntP

open H4.Int

noncomputable section

/-- the abstract sampling step: the normalized sum over `[a, a')` is the average over shifts
`S i` (`0 ≤ S < ρ`, `S ≤ X`) of the law `J` restricted to retained `x`, up to the mass error
`em` (twice), the stability error `εs` and the boundary layer. -/
theorem claimP_sampling_core (Xn : ℕ) (hXn : 1 ≤ Xn) (Ms : Finset ℕ) (J : ℤ → ℕ → ℝ)
    (hJ0 : ∀ x M, 0 ≤ J x M) (hJs : ∀ x M, ¬ (0 ≤ x ∧ x < 4 * (Xn : ℤ)) → J x M = 0)
    (f : ℤ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (a a' : ℕ) (ha' : a' ≤ 2 * Xn)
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

/-- widening the stability range: for `φ` supported in `[0, N)` and shifts `0 ≤ s ≤ Xs`, the
shift differences vanish outside `[-Xs, N + Xs)`. -/
theorem claimP_sampling_widen (Xs N W : ℕ) (hXs : Xs ≤ W) (hN : N + Xs ≤ 5 * W) (Ms : Finset ℕ)
    (φ : ℤ → ℕ → ℝ) (hφ : ∀ x M, ¬ (0 ≤ x ∧ x < (N : ℤ)) → φ x M = 0) (s : ℕ → ℤ)
    (hs : ∀ M ∈ Ms, 0 ≤ s M ∧ s M ≤ Xs) :
    ∑ x ∈ Ico (-(W : ℤ)) (5 * W), ∑ M ∈ Ms, |φ (x + s M) M - φ x M|
      = ∑ x ∈ Ico (-(Xs : ℤ)) ((N : ℤ) + Xs), ∑ M ∈ Ms, |φ (x + s M) M - φ x M| := by
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_Ico] at hx ⊢
    omega
  · intro x hx hx'
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hx hx'
    refine Finset.sum_eq_zero fun M hM => ?_
    obtain ⟨h0, h1⟩ := hs M hM
    rw [hφ (x + s M) M (by omega), hφ x M (by omega)]
    simp

/-- the band count is bounded, with the pair upper edge `⌈d(1+t)ν⌉ + C_P`, `0 ≤ t ≤ 2`. -/
theorem claimP_sampling_Hbound (P : ℤ[X]) (pr : Prm) (ν : ℕ) (s : ℝ) (bd : Bands)
    (hB : BandsOKP P pr ν s bd) (hΔ : 0 < Dl P.natDegree pr) (hCPν : pr.CP ≤ ν) (hν1 : 1 ≤ ν)
    (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    (bd.H : ℝ) ≤ 4 * (3 * (P.natDegree : ℝ) + 2) / Dl P.natDegree pr := by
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
  have htopb : ((topP P.natDegree ν s pr.CP : ℕ) : ℝ)
      ≤ 3 * (P.natDegree : ℝ) * ν + 1 + pr.CP := by
    unfold topP
    push_cast
    have h0 : 0 ≤ (P.natDegree : ℝ) * (1 + s) * ν := by positivity
    have h1 := Nat.ceil_lt_add_one h0
    have hd0 : 0 ≤ (P.natDegree : ℝ) * ν := by positivity
    have h2 : (P.natDegree : ℝ) * (1 + s) * ν ≤ 3 * (P.natDegree : ℝ) * ν := by nlinarith
    linarith
  push_cast at hcn hA
  have key : (bd.H : ℝ) * (Dl P.natDegree pr * ν)
      ≤ 4 * ((3 * (P.natDegree : ℝ) + 2) * ν) := by
    nlinarith
  rw [le_div_iff₀ hΔ]
  have hν0 : (0 : ℝ) < ν := by linarith
  nlinarith

/-- the sampling step at one scale `(ν, K)` and one pair `(k₁, k₂)`: the core at `X' = bX`
applied to `J = K² jw(·, ·, k₁, k₂)`. -/
theorem claimP_sampling_at (pc : PCtx) (k1 k2 : ℕ) (γ : ℝ) (Rp : ℝ[X]) (a a' : ℕ)
    (hXn : 1 ≤ pc.Xn) (hb : 1 ≤ pc.b) (ha' : a' ≤ 2 * (pc.b * pc.Xn)) (em εs : ℝ)
    (hem : ∑ x ∈ range pc.xN, |∑ M ∈ pc.base.Mset, (pc.K : ℝ) ^ 2 * pc.jw x M k1 k2
      - (pc.xN : ℝ)⁻¹| ≤ em)
    (hes : ∀ u ∈ pc.base.ubox, ∀ y < pc.base.Y,
      ∑ x ∈ Ico (-(pc.Xn : ℤ)) ((pc.xN : ℤ) + pc.Xn), ∑ M ∈ pc.base.Mset,
        |(pc.K : ℝ) ^ 2 * pc.jw (x + (∑ h : Fin pc.base.H, pc.base.q h M * (u h : ℤ)
            + (pc.base.Q : ℤ) * y)) M k1 k2 - (pc.K : ℝ) ^ 2 * pc.jw x M k1 k2| ≤ εs)
    (hS : ∀ M ∈ pc.base.Mset, ∀ u ∈ pc.base.ubox, ∀ y < pc.base.Y,
      ((∑ h : Fin pc.base.H, pc.base.q h M * (u h : ℤ) + (pc.base.Q : ℤ) * y : ℤ) : ℝ)
          < pc.Xr ^ (0.95 : ℝ) ∧
      ∑ h : Fin pc.base.H, pc.base.q h M * (u h : ℤ) + (pc.base.Q : ℤ) * y ≤ pc.Xn)
    (hR : ∀ h, 1 ≤ pc.base.R h) (hY : 1 ≤ pc.base.Y) :
    ‖∑ n ∈ Ico a a', pc.Fp γ Rp k1 k2 n‖ ≤ 4 * ((pc.b * pc.Xn : ℕ) : ℝ) * ((pc.K : ℝ) ^ 2 *
      ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 *
        (if (a : ℝ) + pc.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + pc.Xr ^ (0.95 : ℝ) ≤ a' then 1 else 0) *
        ‖((∏ h : Fin pc.H, (pc.base.R h : ℂ)) * pc.base.Y)⁻¹ *
          ∑ u ∈ pc.base.ubox, ∑ y ∈ Finset.range pc.base.Y,
            pc.Fp γ Rp k1 k2 (pc.base.pos x M u y)‖)
      + 4 * ((pc.b * pc.Xn : ℕ) : ℝ) * (2 * em + εs) + 4 * (⌈pc.Xr ^ (0.95 : ℝ)⌉₊ : ℝ) := by
  set Xn' : ℕ := pc.b * pc.Xn with hXn'
  have hxN : pc.xN = 4 * Xn' := by rw [hXn']; unfold PCtx.xN; ring
  have hXn'1 : 1 ≤ Xn' := by rw [hXn']; nlinarith
  have hXle : pc.Xn ≤ Xn' := by rw [hXn']; nlinarith
  set T := pc.base.ubox ×ˢ range pc.base.Y with hTdef
  have hT : T.Nonempty := by
    refine ⟨(fun _ => 0, 0), ?_⟩
    simp only [hTdef, Finset.mem_product, Ctx.ubox, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun h => by have := hR h; omega, by omega⟩
  set S : (Fin pc.base.H → ℕ) × ℕ → ℕ → ℤ :=
    fun i M => ∑ h : Fin pc.base.H, pc.base.q h M * (i.1 h : ℤ) + (pc.base.Q : ℤ) * i.2
    with hSdef
  set J : ℤ → ℕ → ℝ := fun x M => (pc.K : ℝ) ^ 2 * pc.jw x M k1 k2 with hJdef
  have hJ0 : ∀ x M, 0 ≤ J x M := fun x M => mul_nonneg (sq_nonneg _) (pc.jw_nonneg x M k1 k2)
  have hJs : ∀ x M, ¬ (0 ≤ x ∧ x < 4 * (Xn' : ℤ)) → J x M = 0 := by
    intro x M hx
    simp only [hJdef]
    unfold PCtx.jw PCtx.Wext
    rw [if_neg (by rw [hxN]; push_cast; exact hx)]; simp
  have hJs' : ∀ x M, ¬ (0 ≤ x ∧ x < (pc.xN : ℤ)) → J x M = 0 := by
    intro x M hx
    exact hJs x M (by rw [hxN] at hx; push_cast at hx; exact hx)
  have hf : ∀ n, ‖pc.Fp γ Rp k1 k2 n‖ ≤ 1 := by
    intro n; unfold PCtx.Fp; rw [H4.norm_e]
  have hS0 : ∀ i ∈ T, ∀ M ∈ pc.base.Mset, 0 ≤ S i M := by
    intro i _ M _
    simp only [hSdef]
    refine add_nonneg (Finset.sum_nonneg fun h _ => mul_nonneg ?_ (by positivity)) (by positivity)
    unfold Ctx.q; positivity
  have hSρ : ∀ i ∈ T, ∀ M ∈ pc.base.Mset, (S i M : ℝ) < pc.Xr ^ (0.95 : ℝ) := by
    intro i hi M hM
    rw [hTdef, Finset.mem_product, Finset.mem_range] at hi
    exact (hS M hM i.1 hi.1 i.2 hi.2).1
  have hSX0 : ∀ i ∈ T, ∀ M ∈ pc.base.Mset, S i M ≤ pc.Xn := by
    intro i hi M hM
    rw [hTdef, Finset.mem_product, Finset.mem_range] at hi
    exact (hS M hM i.1 hi.1 i.2 hi.2).2
  have hSX : ∀ i ∈ T, ∀ M ∈ pc.base.Mset, S i M ≤ Xn' := by
    intro i hi M hM
    have := hSX0 i hi M hM
    have h2 : (pc.Xn : ℤ) ≤ Xn' := by exact_mod_cast hXle
    omega
  have hes' : ∀ i ∈ T, ∑ x ∈ Ico (-(Xn' : ℤ)) (5 * Xn'), ∑ M ∈ pc.base.Mset,
      |J (x + S i M) M - J x M| ≤ εs := by
    intro i hi
    rw [claimP_sampling_widen pc.Xn pc.xN Xn' hXle (by rw [hxN]; omega) pc.base.Mset J hJs'
      (fun M => S i M) (fun M hM => ⟨hS0 i hi M hM, hSX0 i hi M hM⟩)]
    rw [hTdef, Finset.mem_product, Finset.mem_range] at hi
    exact hes i.1 hi.1 i.2 hi.2
  have hem' : ∑ x ∈ range (4 * Xn'), |∑ M ∈ pc.base.Mset, J x M - ((4 * Xn' : ℕ) : ℝ)⁻¹| ≤ em := by
    rw [← hxN]; exact hem
  have core := claimP_sampling_core Xn' hXn'1 pc.base.Mset J hJ0 hJs (pc.Fp γ Rp k1 k2) hf a a'
    ha' (pc.Xr ^ (0.95 : ℝ)) (by unfold PCtx.Xr; positivity) T hT S hS0 hSρ hSX em εs hem' hes'
  refine core.trans (le_of_eq ?_)
  have hc : ((T.card : ℕ) : ℂ) = (∏ h : Fin pc.H, (pc.base.R h : ℂ)) * pc.base.Y := by
    rw [hTdef, Finset.card_product, Finset.card_range, Ctx.ubox, Fintype.card_piFinset]
    simp
    first | rfl | (left; rfl)
  have e : ∀ (x : ℕ) (M : ℕ), ((T.card : ℂ))⁻¹ * ∑ i ∈ T, pc.Fp γ Rp k1 k2 (x + S i M)
      = ((∏ h : Fin pc.H, (pc.base.R h : ℂ)) * pc.base.Y)⁻¹ *
          ∑ u ∈ pc.base.ubox, ∑ y ∈ range pc.base.Y, pc.Fp γ Rp k1 k2 (pc.base.pos x M u y) := by
    intro x M
    rw [hc, hTdef, Finset.sum_product]
    simp only [hSdef, Ctx.pos, add_assoc]
  simp only [e, ← hxN]
  simp only [Finset.mul_sum (a := ((pc.K : ℝ) ^ 2)), hJdef, mul_assoc]


set_option maxHeartbeats 4000000 in
/-- PR l.82 + INT §6 ¶2 for the pair, from `claimP_mass` and `claimP_stability`. -/
theorem claimP_sampling_holds (h_mass : claimP_mass) (h_stability : claimP_stability) :
    claimP_sampling := by
  intro b hb P hd hlead γ hγ D u hu
  have hreg := pregime_and (h_mass b hb P hd hlead γ hγ D u hu)
    (h_stability b hb P hd hlead γ hγ D u hu)
  intro m E hE a0 c0 l' ha hc0 CP hCP
  obtain ⟨k0, hk⟩ := hreg m E hE a0 c0 l' ha hc0 CP hCP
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
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  set HB : ℝ := 4 * (3 * (P.natDegree : ℝ) + 2) / Δ with hHB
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
  refine ⟨min (min cm c2) (1 / 20), hc, 8 * b * Cm + 4 * b * Cs + 8, by positivity,
    max (max ν1 (max CP 1)) (max (max νm νs) (max νa νb)), ?_⟩
  intro ν hν K hK a a' haa' Rf hRf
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
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have ht := tv_bounds hb hνone hK1 hK.2
  have ha1 : lam P.natDegree ≤ a0 (tv b ν K) := (ha _ ht.1 ht.2).1
  have ha2 : a0 (tv b ν K) ≤ 2 * lam P.natDegree := (ha _ ht.1 ht.2).2.1
  have hBν : BandsOKP P (pp.at b ν K) ν (tv b ν K) (bands ν K) := hbands ν hν1 K hK
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  set ct : Ctx := pc.base with hct
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXr : ct.Xr = X := rfl
  have hXnr : (ct.Xn : ℝ) = X := by simp [Ctx.Xn, ct, pc, PCtx.base, X]
  have hXn1 : 1 ≤ ct.Xn := by
    have : (1 : ℝ) ≤ ct.Xn := by rw [hXnr]; exact hX1
    exact_mod_cast this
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
  -- sizes of `b^{a_h}` (`a_h ≤ 3λν`, `a0(t) ≤ 2λ`), `M`, `Q`, `H`
  have hal : ∀ h : Fin ct.H, (b : ℝ) ^ (ct.bd.a h) ≤ X ^ (1 / 1000 : ℝ) := by
    intro h
    obtain ⟨-, -, -, -, l, -, -, e, he, e', -, -, hae⟩ := hBν.2.2.2.2 h h.2
    have hae' : (bands ν K).a h = ⌊(a0 (tv b ν K) + lam P.natDegree * e / (m : ℝ) ^ k) * ν⌋₊ :=
      hae
    have he' : e ∈ digitSet m E k := he
    apply claim_sampling_powle b ν _ (by omega)
    have hemk : (e : ℝ) < (m : ℝ) ^ k := by
      exact_mod_cast claim_sampling_digitSet_lt m E k hE.2.1 e he'
    have hmk : (0 : ℝ) < (m : ℝ) ^ k := by positivity
    have hfr : (e : ℝ) / (m : ℝ) ^ k ≤ 1 := (div_le_one hmk).2 hemk.le
    have hfr0 : 0 ≤ (e : ℝ) / (m : ℝ) ^ k := by positivity
    have hν0 : (0 : ℝ) ≤ ν := by positivity
    have hlo : 0 ≤ (a0 (tv b ν K) + lam P.natDegree * e / (m : ℝ) ^ k) * ν := by
      have : 0 ≤ lam P.natDegree * e / (m : ℝ) ^ k := by positivity
      nlinarith
    show ((bands ν K).a h : ℝ) ≤ 1 / 1000 * ν
    rw [hae']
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
  have hHle : (ct.H : ℝ) ≤ HB :=
    claimP_sampling_Hbound P (pp.at b ν K) ν (tv b ν K) (bands ν K) hBν hΔ hνCP hνone ht.1 ht.2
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
    have : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ)
        ≤ ((ct.Xn : ℤ) : ℝ) := by
      rw [Int.cast_natCast, hXnr]; linarith
    exact_mod_cast this
  -- the per-pair sampling step
  have hb1' : 1 ≤ pc.b := by show 1 ≤ b; omega
  set T := ct.ubox ×ˢ range ct.Y with hTdef
  have hT : T.Nonempty := by
    refine ⟨(fun _ => 0, 0), ?_⟩
    simp only [hTdef, Finset.mem_product, Ctx.ubox, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun h => by have := hR1 h; omega, by have := hR1 ct.H; exact this⟩
  set Sf : (Fin ct.H → ℕ) × ℕ → ℕ → ℤ :=
    fun i M => ∑ h : Fin ct.H, ct.q h M * (i.1 h : ℤ) + (ct.Q : ℤ) * i.2 with hSf
  set stab : ℕ → ℕ → (Fin ct.H → ℕ) × ℕ → ℝ := fun k1 k2 i =>
    ∑ x ∈ Ico (-(pc.Xn : ℤ)) ((pc.xN : ℤ) + pc.Xn), ∑ M ∈ ct.Mset,
      |(K : ℝ) ^ 2 * pc.jw (x + Sf i M) M k1 k2 - (K : ℝ) ^ 2 * pc.jw x M k1 k2| with hstab
  set emf : ℕ → ℕ → ℝ := fun k1 k2 =>
    ∑ x ∈ range pc.xN, |∑ M ∈ ct.Mset, (K : ℝ) ^ 2 * pc.jw x M k1 k2 - (pc.xN : ℝ)⁻¹| with hemf
  set Inn : ℕ → ℕ → ℝ := fun k1 k2 =>
    ∑ x ∈ range pc.xN, ∑ M ∈ ct.Mset, pc.jw x M k1 k2 *
      (if (a k1 k2 : ℝ) + pc.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + pc.Xr ^ (0.95 : ℝ) ≤ a' k1 k2
        then 1 else 0) *
      ‖((∏ h : Fin pc.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
        ∑ uu ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y,
          pc.Fp γ (Rf k1 k2) k1 k2 (ct.pos x M uu y)‖ with hInn
  have hmodel : pc.model γ Rf a a' = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, Inn k1 k2 := rfl
  have hpair : ∀ k1 k2, ‖∑ n ∈ Ico (a k1 k2) (a' k1 k2), pc.Fp γ (Rf k1 k2) k1 k2 n‖
      ≤ 4 * ((pc.b * pc.Xn : ℕ) : ℝ) * ((K : ℝ) ^ 2 * Inn k1 k2)
        + 4 * ((pc.b * pc.Xn : ℕ) : ℝ) * (2 * emf k1 k2 + T.sup' hT (stab k1 k2))
        + 4 * (⌈pc.Xr ^ (0.95 : ℝ)⌉₊ : ℝ) := by
    intro k1 k2
    have ha'' : a' k1 k2 ≤ 2 * (pc.b * pc.Xn) := by
      have := (haa' k1 k2).2
      rw [pow_succ'] at this
      exact this
    have hes1 : ∀ uu ∈ ct.ubox, ∀ y < ct.Y, stab k1 k2 (uu, y) ≤ T.sup' hT (stab k1 k2) :=
      fun uu huu y hy => Finset.le_sup' (stab k1 k2)
        (Finset.mem_product.2 ⟨huu, Finset.mem_range.2 hy⟩)
    have hes2 : ∀ uu ∈ pc.base.ubox, ∀ y < pc.base.Y,
      ∑ x ∈ Ico (-(pc.Xn : ℤ)) ((pc.xN : ℤ) + pc.Xn), ∑ M ∈ pc.base.Mset,
        |(pc.K : ℝ) ^ 2 * pc.jw (x + (∑ h : Fin pc.base.H, pc.base.q h M * (uu h : ℤ)
            + (pc.base.Q : ℤ) * y)) M k1 k2 - (pc.K : ℝ) ^ 2 * pc.jw x M k1 k2|
          ≤ T.sup' hT (stab k1 k2) := by
      intro uu huu y hy
      have := hes1 uu huu y hy
      simp only [hstab, hSf] at this
      exact this
    have hem2 : ∑ x ∈ range pc.xN, |∑ M ∈ pc.base.Mset, (pc.K : ℝ) ^ 2 * pc.jw x M k1 k2
        - (pc.xN : ℝ)⁻¹| ≤ emf k1 k2 := le_rfl
    have := claimP_sampling_at pc k1 k2 γ (Rf k1 k2) (a k1 k2) (a' k1 k2) hXn1 hb1' ha''
      (emf k1 k2) (T.sup' hT (stab k1 k2)) hem2 hes2 hS hR1 (hR1 _)
    exact this
  -- the mass error summed over pairs
  have hKpos : (0 : ℝ) < (K : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    positivity
  have hxNpos : (0 : ℝ) < (pc.xN : ℝ) := by
    have : 0 < pc.xN := by
      show 0 < 4 * b * b ^ ν
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (pow_pos (by omega) ν)
    exact_mod_cast this
  have hM2 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      |∑ M ∈ ct.Mset, pc.jw x M k1 k2 - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹| ≤ Cm * X ^ (-cm) :=
    (HM ν hνm K hK).2
  have hemsum : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, emf k1 k2 ≤ (K : ℝ) ^ 2 * (Cm * X ^ (-cm)) := by
    have hk : (K : ℝ) ^ 2 * ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ = (pc.xN : ℝ)⁻¹ := by
      field_simp
    have e : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, emf k1 k2 = (K : ℝ) ^ 2 *
        ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          |∑ M ∈ ct.Mset, pc.jw x M k1 k2 - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹| := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
      simp only [hemf]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, ← hk, ← mul_sub, abs_mul, abs_of_pos hKpos]
    rw [e]
    exact mul_le_mul_of_nonneg_left hM2 hKpos.le
  -- the stability error summed over pairs (worst shift per pair)
  have hex : ∀ k1 k2, ∃ i ∈ T, T.sup' hT (stab k1 k2) = stab k1 k2 i :=
    fun k1 k2 => Finset.exists_mem_eq_sup' hT _
  choose istar histar hseq using hex
  have hmemT : ∀ k1 k2, (istar k1 k2).1 ∈ ct.ubox ∧ (istar k1 k2).2 < ct.Y := by
    intro k1 k2
    have := histar k1 k2
    rw [hTdef, Finset.mem_product, Finset.mem_range] at this
    exact this
  set uu : Fin pc.H → ℕ → ℕ → ℕ → ℤ := fun h M k1 k2 => ((istar k1 k2).1 h : ℤ) with huu
  set yy : ℕ → ℕ → ℕ → ℤ := fun M k1 k2 => ((istar k1 k2).2 : ℤ) with hyy
  have huub : ∀ h M k1 k2, (|uu h M k1 k2| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (pc.base.Δ / 10) := by
    intro h M k1 k2
    have := hu _ (hmemT k1 k2).1 h
    simp only [huu, Int.cast_abs, Int.cast_natCast, Nat.abs_cast]
    exact this
  have hyyb : ∀ M k1 k2, (|yy M k1 k2| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (pc.base.Δ / 10) := by
    intro M k1 k2
    have := hy _ (hmemT k1 k2).2
    simp only [hyy, Int.cast_abs, Int.cast_natCast, Nat.abs_cast]
    exact this
  have hS2 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ∑ x ∈ Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ ct.Mset,
        |pc.Wext 1 (x + ∑ h : Fin pc.H, ct.q h M * uu h M k1 k2 + (ct.Q : ℤ) * yy M k1 k2) M k1 k2
          - pc.Wext 1 x M k1 k2| / pc.Z 1 / ((pc.xN : ℝ) * ct.Mset.card * (K : ℝ) ^ 2)
        ≤ Cs * X ^ (-c2) :=
    HS ν hνs K hK uu yy huub hyyb
  have hZ := pc.Z_nonneg 1
  have hDen : (0 : ℝ) ≤ (pc.xN : ℝ) * ct.Mset.card * (K : ℝ) ^ 2 := by positivity
  have hepsum : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, T.sup' hT (stab k1 k2)
      ≤ (K : ℝ) ^ 2 * (Cs * X ^ (-c2)) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hS2 hKpos.le)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
    rw [hseq k1 k2]
    simp only [hstab]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
    simp only [hSf, huu, hyy, ← add_assoc]
    unfold PCtx.jw
    rw [← mul_sub, ← sub_div, ← sub_div, abs_mul, abs_div, abs_div, abs_of_nonneg hZ,
      abs_of_nonneg hDen, abs_of_pos hKpos]
    rfl
  -- assembling
  have hF : ∀ k1 k2 (x : ℕ), Spec.e (γ * (Spec.sb b (P.eval ((k1 * x : ℕ) : ℤ)) : ℝ)
      - γ * (Spec.sb b (P.eval ((k2 * x : ℕ) : ℤ)) : ℝ) + (Rf k1 k2).eval (x : ℝ))
        = pc.Fp γ (Rf k1 k2) k1 k2 (x : ℤ) := by
    intro k1 k2 x
    show _ = Spec.e (γ * (Spec.sb b ((Pk P k1).eval (x : ℤ)) : ℝ)
      - γ * (Spec.sb b ((Pk P k2).eval (x : ℤ)) : ℝ) + (Rf k1 k2).eval (((x : ℤ)) : ℝ))
    simp [Pk, eval_comp]
  have hcard : (pc.kbox.card : ℝ) = K := by
    show ((Finset.Ico K (2 * K)).card : ℝ) = K
    rw [Nat.card_Ico]
    congr 1
    omega
  have hXb : ((pc.b * pc.Xn : ℕ) : ℝ) = b * X := by
    show ((b * b ^ ν : ℕ) : ℝ) = b * X
    push_cast; rfl
  have hstep1 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ‖∑ x ∈ Ico (a k1 k2) (a' k1 k2), pc.Fp γ (Rf k1 k2) k1 k2 (x : ℤ)‖
      ≤ 4 * (b * X) * ((K : ℝ) ^ 2 * pc.model γ Rf a a')
        + 4 * (b * X) * (2 * ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, emf k1 k2
          + ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, T.sup' hT (stab k1 k2))
        + (K : ℝ) ^ 2 * (4 * (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ)) := by
    refine (Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => hpair k1 k2).trans
      (le_of_eq ?_)
    rw [hXb, hmodel]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard]
    have : pc.Xr = X := rfl
    rw [this]
    ring
  set c := min (min cm c2) (1 / 20 : ℝ) with hcdef
  have hcm' : c ≤ cm := (min_le_left _ _).trans (min_le_left _ _)
  have hc2' : c ≤ c2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc20 : c ≤ 1 / 20 := min_le_right _ _
  have ex : ∀ t : ℝ, c ≤ t → X * X ^ (-t) ≤ X ^ (1 - c) := by
    intro t ht
    rw [show X * X ^ (-t) = X ^ (1 - t) by
      rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have e1 := mul_le_mul_of_nonneg_left (ex cm hcm') hCm
  have e2 := mul_le_mul_of_nonneg_left (ex c2 hc2') hCs
  have hceil : (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ) ≤ 2 * X ^ (1 - c) := by
    have h1 : (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ) < X ^ (0.95 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : X ^ (0.95 : ℝ) ≤ X ^ (1 - c) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h3 : 1 ≤ X ^ (1 - c) := Real.one_le_rpow hX1 (by linarith)
    linarith
  have hfin : 8 * b * (Cm * (X * X ^ (-cm))) + 4 * b * (Cs * (X * X ^ (-c2)))
      + 4 * (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ) ≤ (8 * b * Cm + 4 * b * Cs + 8) * X ^ (1 - c) := by
    have f1 := mul_le_mul_of_nonneg_left e1 hb0.le
    have f2 := mul_le_mul_of_nonneg_left e2 hb0.le
    have r1 : (8 * b * Cm + 4 * b * Cs + 8) * X ^ (1 - c) = 8 * (b * (Cm * X ^ (1 - c)))
        + 4 * (b * (Cs * X ^ (1 - c))) + 8 * X ^ (1 - c) := by ring
    have r2 : 8 * b * (Cm * (X * X ^ (-cm))) + 4 * b * (Cs * (X * X ^ (-c2)))
        = 8 * (b * (Cm * (X * X ^ (-cm)))) + 4 * (b * (Cs * (X * X ^ (-c2)))) := by ring
    rw [r1, r2]
    linarith
  have hbX : 0 ≤ 4 * (b * X) := by positivity
  have hgoal : ∑ k1 ∈ Ico K (2 * K), ∑ k2 ∈ Ico K (2 * K),
      ‖∑ x ∈ Ico (a k1 k2) (a' k1 k2),
        Spec.e (γ * (Spec.sb b (P.eval ((k1 * x : ℕ) : ℤ)) : ℝ)
          - γ * (Spec.sb b (P.eval ((k2 * x : ℕ) : ℤ)) : ℝ) + (Rf k1 k2).eval (x : ℝ))‖
      ≤ (K : ℝ) ^ 2 * (4 * b * X * pc.model γ Rf a a' + (8 * b * Cm + 4 * b * Cs + 8) *
          X ^ (1 - c)) := by
    have e0 : ∀ k1 k2, ∑ x ∈ Ico (a k1 k2) (a' k1 k2),
        Spec.e (γ * (Spec.sb b (P.eval ((k1 * x : ℕ) : ℤ)) : ℝ)
          - γ * (Spec.sb b (P.eval ((k2 * x : ℕ) : ℤ)) : ℝ) + (Rf k1 k2).eval (x : ℝ))
        = ∑ x ∈ Ico (a k1 k2) (a' k1 k2), pc.Fp γ (Rf k1 k2) k1 k2 (x : ℤ) :=
      fun k1 k2 => Finset.sum_congr rfl fun x _ => hF k1 k2 x
    simp only [e0]
    refine hstep1.trans ?_
    calc 4 * (b * X) * ((K : ℝ) ^ 2 * pc.model γ Rf a a')
          + 4 * (b * X) * (2 * ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, emf k1 k2
            + ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, T.sup' hT (stab k1 k2))
          + (K : ℝ) ^ 2 * (4 * (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ))
        ≤ 4 * (b * X) * ((K : ℝ) ^ 2 * pc.model γ Rf a a')
          + 4 * (b * X) * (2 * ((K : ℝ) ^ 2 * (Cm * X ^ (-cm)))
            + (K : ℝ) ^ 2 * (Cs * X ^ (-c2)))
          + (K : ℝ) ^ 2 * (4 * (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ)) := by
          gcongr
      _ = (K : ℝ) ^ 2 * (4 * b * X * pc.model γ Rf a a'
          + (8 * b * (Cm * (X * X ^ (-cm))) + 4 * b * (Cs * (X * X ^ (-c2)))
            + 4 * (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ))) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hKpos.le
          linarith
  exact hgoal

end

end H4.IntP
