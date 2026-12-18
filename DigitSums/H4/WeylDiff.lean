import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

lemma weyl_sum_core {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℤ → M)
    (hf : ∀ n : ℤ, (n < 0 ∨ (N : ℤ) ≤ n) → f n = 0) (L U : ℤ) (hL : L ≤ 0)
    (hU : (N : ℤ) ≤ U) :
    ∑ n ∈ Finset.Ico L U, f n = ∑ n ∈ Finset.Ico (0 : ℤ) N, f n := by
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_Ico] at hx ⊢
    omega
  · intro x hx hx'
    apply hf
    simp only [Finset.mem_Ico] at hx hx'
    omega

lemma weyl_count (H : ℕ) (g : ℤ → ℝ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) H, ∑ s ∈ Finset.Ico (0 : ℤ) H, g (r - s)
      = ∑ h ∈ Finset.Ioo (-(H : ℤ)) H, ((H : ℝ) - |(h : ℝ)|) * g h := by
  have h1 : ∀ s ∈ Finset.Ico (0 : ℤ) H,
      ∑ r ∈ Finset.Ico (0 : ℤ) H, g (r - s)
        = ∑ h ∈ Finset.Ico (0 - s) ((H : ℤ) - s), g h := by
    intro s _
    have := Finset.sum_Ico_add' g 0 (H : ℤ) (-s)
    rw [show (0 : ℤ) - s = 0 + -s by ring, show (H : ℤ) - s = H + -s by ring, ← this]
    apply Finset.sum_congr rfl
    intro x _; congr 1
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := Finset.Ioo (-(H : ℤ)) H)
    (s' := fun h => Finset.Ico (max 0 (-h)) (min (H : ℤ) (H - h)))]
  · apply Finset.sum_congr rfl
    intro h hh
    rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
    simp only [Finset.mem_Ioo] at hh
    have key : ((min (H : ℤ) (H - h) - max 0 (-h) : ℤ) : ℝ) = (H : ℝ) - |(h : ℝ)| := by
      rcases le_or_gt 0 h with h0 | h0
      · rw [abs_of_nonneg (by exact_mod_cast h0), max_eq_left (by omega),
          min_eq_right (by omega)]
        push_cast; ring
      · rw [abs_of_neg (by exact_mod_cast h0), max_eq_right (by omega),
          min_eq_left (by omega)]
        push_cast; ring
    have hnn : (0 : ℤ) ≤ min (H : ℤ) (H - h) - max 0 (-h) := by omega
    have e : (((min (H : ℤ) (H - h) - max 0 (-h)).toNat : ℤ) : ℝ)
        = ((min (H : ℤ) (H - h) - max 0 (-h) : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg hnn]
    rw [← key]
    congr 1
  · intro s h
    simp only [Finset.mem_Ico, Finset.mem_Ioo]
    omega


lemma weyl_shift (N H : ℕ) (a : ℤ → ℂ)
    (ha : ∀ n : ℤ, (n < 0 ∨ (N : ℤ) ≤ n) → a n = 0) (r s : ℤ)
    (hr : r ∈ Finset.Ico (0 : ℤ) H) (hs : s ∈ Finset.Ico (0 : ℤ) H) :
    ∑ m ∈ Finset.Ico (1 - (H : ℤ)) N, a (m + r) * (starRingEnd ℂ) (a (m + s))
      = ∑ n ∈ Finset.Ico (-(H : ℤ)) (N + H), a (n + (r - s)) * (starRingEnd ℂ) (a n) := by
  simp only [Finset.mem_Ico] at hr hs
  have hF : ∀ n : ℤ, (n < 0 ∨ (N : ℤ) ≤ n) →
      a (n + (r - s)) * (starRingEnd ℂ) (a n) = 0 := by
    intro n hn; rw [ha n hn]; simp
  have e1 := Finset.sum_Ico_add' (fun n => a (n + (r - s)) * (starRingEnd ℂ) (a n))
    (1 - (H : ℤ)) N s
  have e2 : ∑ m ∈ Finset.Ico (1 - (H : ℤ)) N, a (m + r) * (starRingEnd ℂ) (a (m + s))
      = ∑ m ∈ Finset.Ico (1 - (H : ℤ)) N,
        (fun n => a (n + (r - s)) * (starRingEnd ℂ) (a n)) (m + s) := by
    apply Finset.sum_congr rfl
    intro m _
    simp only [show m + s + (r - s) = m + r by ring]
  rw [e2]
  simp only [] at e1 ⊢
  rw [e1, weyl_sum_core N _ hF _ _ (by omega) (by omega),
    weyl_sum_core N _ hF (-(H : ℤ)) (N + H) (by omega) (by omega)]

lemma weyl_total (N H : ℕ) (a : ℤ → ℂ)
    (ha : ∀ n : ℤ, (n < 0 ∨ (N : ℤ) ≤ n) → a n = 0) :
    (H : ℂ) * ∑ n ∈ Finset.Ico (0 : ℤ) N, a n
      = ∑ m ∈ Finset.Ico (1 - (H : ℤ)) N, ∑ r ∈ Finset.Ico (0 : ℤ) H, a (m + r) := by
  rw [Finset.sum_comm]
  have : ∀ r ∈ Finset.Ico (0 : ℤ) H,
      ∑ m ∈ Finset.Ico (1 - (H : ℤ)) N, a (m + r) = ∑ n ∈ Finset.Ico (0 : ℤ) N, a n := by
    intro r hr
    simp only [Finset.mem_Ico] at hr
    rw [Finset.sum_Ico_add' a (1 - (H : ℤ)) N r]
    exact weyl_sum_core N a ha _ _ (by omega) (by omega)
  rw [Finset.sum_congr rfl this, Finset.sum_const, Int.card_Ico]
  simp

theorem van_der_corput (N H : ℕ) (hH : 1 ≤ H) (a : ℤ → ℂ)
    (ha : ∀ n : ℤ, (n < 0 ∨ (N : ℤ) ≤ n) → a n = 0) :
    ‖∑ n ∈ Finset.Ico (0 : ℤ) N, a n‖ ^ 2
      ≤ (((N : ℝ) + H - 1) / H) * ∑ h ∈ Finset.Ioo (-(H : ℤ)) H,
          (1 - |(h : ℝ)| / H) *
            ‖∑ n ∈ Finset.Ico (-(H : ℤ)) (N + H), a (n + h) * (starRingEnd ℂ) (a n)‖ := by
  set S := ∑ n ∈ Finset.Ico (0 : ℤ) N, a n with hSdef
  set T := Finset.Ico (1 - (H : ℤ)) N with hT
  set b : ℤ → ℂ := fun m => ∑ r ∈ Finset.Ico (0 : ℤ) H, a (m + r) with hb
  set C : ℤ → ℝ := fun h =>
    ‖∑ n ∈ Finset.Ico (-(H : ℤ)) (N + H), a (n + h) * (starRingEnd ℂ) (a n)‖ with hC
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hcard : ((T.card : ℕ) : ℝ) = (N : ℝ) + H - 1 := by
    rw [hT, Int.card_Ico]
    have : (0 : ℤ) ≤ (N : ℤ) - (1 - (H : ℤ)) := by omega
    have e : (((N : ℤ) - (1 - (H : ℤ))).toNat : ℤ) = (N : ℤ) - (1 - (H : ℤ)) :=
      Int.toNat_of_nonneg this
    have e2 : (((((N : ℤ) - (1 - (H : ℤ))).toNat : ℕ) : ℤ) : ℝ) = (N : ℝ) + H - 1 := by
      rw [e]; push_cast; ring
    exact_mod_cast e2
  -- step 1: Cauchy-Schwarz
  have hHS : (H : ℂ) * S = ∑ m ∈ T, b m := weyl_total N H a ha
  have step1 : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ ((N : ℝ) + H - 1) * ∑ m ∈ T, ‖b m‖ ^ 2 := by
    have h1 : (H : ℝ) * ‖S‖ ≤ ∑ m ∈ T, ‖b m‖ := by
      have := norm_sum_le T b
      rw [← hHS, norm_mul] at this
      simpa using this
    have h2 := sq_sum_le_card_mul_sum_sq (s := T) (f := fun m => ‖b m‖)
    rw [hcard] at h2
    calc (H : ℝ) ^ 2 * ‖S‖ ^ 2 = ((H : ℝ) * ‖S‖) ^ 2 := by ring
      _ ≤ (∑ m ∈ T, ‖b m‖) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity) h1
      _ ≤ _ := h2
  -- step 2: expand
  have step2 : ∑ m ∈ T, ‖b m‖ ^ 2
      ≤ ∑ h ∈ Finset.Ioo (-(H : ℤ)) H, ((H : ℝ) - |(h : ℝ)|) * C h := by
    have e1 : (((∑ m ∈ T, ‖b m‖ ^ 2 : ℝ)) : ℂ)
        = ∑ r ∈ Finset.Ico (0 : ℤ) H, ∑ s ∈ Finset.Ico (0 : ℤ) H,
            ∑ m ∈ T, a (m + r) * (starRingEnd ℂ) (a (m + s)) := by
      push_cast
      have : ∀ m ∈ T, ((‖b m‖ : ℂ)) ^ 2 = ∑ r ∈ Finset.Ico (0 : ℤ) H,
          ∑ s ∈ Finset.Ico (0 : ℤ) H, a (m + r) * (starRingEnd ℂ) (a (m + s)) := by
        intro m _
        rw [← Complex.mul_conj', hb]
        simp only [map_sum]
        rw [Finset.sum_mul_sum]
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
    have e2 : ∑ m ∈ T, ‖b m‖ ^ 2 = ‖∑ r ∈ Finset.Ico (0 : ℤ) H, ∑ s ∈ Finset.Ico (0 : ℤ) H,
            ∑ m ∈ T, a (m + r) * (starRingEnd ℂ) (a (m + s))‖ := by
      rw [← e1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [e2]
    calc _ ≤ ∑ r ∈ Finset.Ico (0 : ℤ) H, ‖∑ s ∈ Finset.Ico (0 : ℤ) H,
            ∑ m ∈ T, a (m + r) * (starRingEnd ℂ) (a (m + s))‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.Ico (0 : ℤ) H, ∑ s ∈ Finset.Ico (0 : ℤ) H,
            ‖∑ m ∈ T, a (m + r) * (starRingEnd ℂ) (a (m + s))‖ := by
          apply Finset.sum_le_sum; intro r _; exact norm_sum_le _ _
      _ = ∑ r ∈ Finset.Ico (0 : ℤ) H, ∑ s ∈ Finset.Ico (0 : ℤ) H, C (r - s) := by
          apply Finset.sum_congr rfl; intro r hr
          apply Finset.sum_congr rfl; intro s hs
          rw [hT, weyl_shift N H a ha r s hr hs]
      _ = _ := weyl_count H C
  -- conclude
  have step3 : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ ((N : ℝ) + H - 1) *
      ∑ h ∈ Finset.Ioo (-(H : ℤ)) H, ((H : ℝ) - |(h : ℝ)|) * C h := by
    refine step1.trans (mul_le_mul_of_nonneg_left step2 ?_)
    have : (0 : ℝ) ≤ (T.card : ℝ) := by positivity
    rwa [hcard] at this
  have e : (((N : ℝ) + H - 1) / H) * ∑ h ∈ Finset.Ioo (-(H : ℤ)) H,
          (1 - |(h : ℝ)| / H) * C h
      = (((N : ℝ) + H - 1) * ∑ h ∈ Finset.Ioo (-(H : ℤ)) H,
          ((H : ℝ) - |(h : ℝ)|) * C h) / (H : ℝ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro h _
    field_simp
  show ‖S‖ ^ 2 ≤ (((N : ℝ) + H - 1) / H) * ∑ h ∈ Finset.Ioo (-(H : ℤ)) H,
          (1 - |(h : ℝ)| / H) * C h
  rw [e, le_div_iff₀ (by positivity)]
  linarith

end H4
