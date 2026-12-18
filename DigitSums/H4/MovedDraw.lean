import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.CauchyTranslate

open Finset

namespace H4

/-- uniform average over the integers `0 ≤ u < R`. -/
-- `avg` is `H4.avg` from CauchyTranslate.lean (identical definition; Q8010 moderator dedup)

lemma norm_sum_le_card (s : Finset ℤ) (h : ℤ → ℂ) (hh : ∀ w, ‖h w‖ ≤ 1) :
    ‖∑ w ∈ s, h w‖ ≤ s.card := by
  calc ‖∑ w ∈ s, h w‖ ≤ ∑ w ∈ s, ‖h w‖ := norm_sum_le _ _
    _ ≤ ∑ w ∈ s, (1 : ℝ) := sum_le_sum (fun w _ => hh w)
    _ = s.card := by simp

lemma shift_bound (R : ℕ) (t : ℤ) (h : ℤ → ℂ) (hh : ∀ w, ‖h w‖ ≤ 1) :
    ‖∑ w ∈ Finset.Ico t (R + t), h w - ∑ w ∈ Finset.Ico (0 : ℤ) R, h w‖ ≤ 2 * |t| := by
  set A := Finset.Ico t ((R : ℤ) + t)
  set B := Finset.Ico (0 : ℤ) R
  have e1 : ∑ w ∈ A, h w = ∑ w ∈ A ∩ B, h w + ∑ w ∈ A \ B, h w :=
    (sum_inter_add_sum_sdiff A B h).symm
  have e2 : ∑ w ∈ B, h w = ∑ w ∈ A ∩ B, h w + ∑ w ∈ B \ A, h w := by
    rw [inter_comm]; exact (sum_inter_add_sum_sdiff B A h).symm
  have : ∑ w ∈ A, h w - ∑ w ∈ B, h w = ∑ w ∈ A \ B, h w - ∑ w ∈ B \ A, h w := by
    rw [e1, e2]; ring
  rw [this]
  have c1 : ((A \ B).card : ℝ) ≤ |t| := by
    have : (A \ B).card ≤ t.natAbs := by
      rcases le_total 0 t with ht | ht
      all_goals first | have habs : |t| = t := abs_of_nonneg ht | have habs : |t| = -t := abs_of_nonpos ht
      · calc (A \ B).card ≤ (Finset.Ico (max (R : ℤ) t) ((R : ℤ) + t)).card := by
              apply card_le_card
              intro w hw
              simp only [A, B, mem_sdiff, mem_Ico, not_and, not_lt] at hw ⊢
              obtain ⟨⟨h1, h2⟩, h3⟩ := hw
              exact ⟨max_le (by by_contra hc; push Not at hc; have := h3 (by omega); omega) h1, h2⟩
          _ ≤ t.natAbs := by simp; omega
      · calc (A \ B).card ≤ (Finset.Ico t (min 0 ((R : ℤ) + t))).card := by
              apply card_le_card
              intro w hw
              simp only [A, B, mem_sdiff, mem_Ico, not_and, not_lt] at hw ⊢
              obtain ⟨⟨h1, h2⟩, h3⟩ := hw
              refine ⟨h1, lt_min ?_ h2⟩
              by_contra hc; push Not at hc
              have := h3 hc; omega
          _ ≤ t.natAbs := by simp; omega
    have h' : ((A \ B).card : ℤ) ≤ |t| := by
      have := Int.natCast_natAbs t ▸ (Nat.cast_le (α := ℤ)).2 this
      simpa using this
    exact_mod_cast h'
  have c2 : ((B \ A).card : ℝ) ≤ |t| := by
    have : (B \ A).card ≤ t.natAbs := by
      rcases le_total 0 t with ht | ht
      all_goals first | have habs : |t| = t := abs_of_nonneg ht | have habs : |t| = -t := abs_of_nonpos ht
      · calc (B \ A).card ≤ (Finset.Ico (0 : ℤ) (min (R : ℤ) t)).card := by
              apply card_le_card
              intro w hw
              simp only [A, B, mem_sdiff, mem_Ico, not_and, not_lt] at hw ⊢
              obtain ⟨⟨h1, h2⟩, h3⟩ := hw
              refine ⟨h1, lt_min h2 ?_⟩
              by_contra hc; push Not at hc
              have := h3 hc; omega
          _ ≤ t.natAbs := by simp; omega
      · calc (B \ A).card ≤ (Finset.Ico (max 0 ((R : ℤ) + t)) (R : ℤ)).card := by
              apply card_le_card
              intro w hw
              simp only [A, B, mem_sdiff, mem_Ico, not_and, not_lt] at hw ⊢
              obtain ⟨⟨h1, h2⟩, h3⟩ := hw
              refine ⟨max_le h1 ?_, h2⟩
              by_contra hc; push Not at hc
              have := h3 (by omega); omega
          _ ≤ t.natAbs := by simp; omega
    have h' : ((B \ A).card : ℤ) ≤ |t| := by
      have := Int.natCast_natAbs t ▸ (Nat.cast_le (α := ℤ)).2 this
      simpa using this
    exact_mod_cast h'
  calc ‖∑ w ∈ A \ B, h w - ∑ w ∈ B \ A, h w‖
      ≤ ‖∑ w ∈ A \ B, h w‖ + ‖∑ w ∈ B \ A, h w‖ := norm_sub_le _ _
    _ ≤ (A \ B).card + (B \ A).card :=
        add_le_add (norm_sum_le_card _ _ hh) (norm_sum_le_card _ _ hh)
    _ ≤ 2 * ((|t| : ℤ) : ℝ) := by linarith

theorem moved_draw_shift (R : ℕ) (hR : 1 ≤ R) (T : Finset ℤ) (π : ℤ → ℝ)
    (hπ0 : ∀ t, 0 ≤ π t) (hπ1 : ∑ t ∈ T, π t = 1) (S : ℕ) (hT : ∀ t ∈ T, |t| ≤ S)
    (Φ : ℤ → ℤ → ℂ) (hΦ : ∀ u v, ‖Φ u v‖ ≤ 1) :
    ‖∑ t ∈ T, (π t : ℂ) * avg R (fun u => Φ (u + t) u)
      - ∑ t ∈ T, (π t : ℂ) * avg R (fun u => Φ u (u - t))‖ ≤ 2 * (S : ℝ) / R := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have key : ∀ t ∈ T, ‖avg R (fun u => Φ (u + t) u) - avg R (fun u => Φ u (u - t))‖
      ≤ 2 * (S : ℝ) / R := by
    intro t ht
    have hsum : ∑ u ∈ Finset.Ico (0 : ℤ) R, Φ (u + t) u
        = ∑ w ∈ Finset.Ico t ((R : ℤ) + t), Φ w (w - t) := by
      have := Finset.sum_Ico_add' (fun w => Φ w (w - t)) (0 : ℤ) (R : ℤ) t
      simpa using this
    have hb := shift_bound R t (fun w => Φ w (w - t)) (fun w => hΦ _ _)
    rw [← hsum] at hb
    have : avg R (fun u => Φ (u + t) u) - avg R (fun u => Φ u (u - t))
        = ((R : ℂ))⁻¹ * (∑ u ∈ Finset.Ico (0 : ℤ) R, Φ (u + t) u
            - ∑ w ∈ Finset.Ico (0 : ℤ) R, Φ w (w - t)) := by
      unfold avg; ring
    rw [this, norm_mul, norm_inv]
    simp only [Complex.norm_natCast]
    have ht' : ((|t| : ℤ) : ℝ) ≤ S := by exact_mod_cast hT t ht
    have : ‖∑ u ∈ Finset.Ico (0 : ℤ) R, Φ (u + t) u - ∑ w ∈ Finset.Ico (0 : ℤ) R, Φ w (w - t)‖
        ≤ 2 * S := by
      linarith
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right this hRpos.le
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  calc ‖∑ t ∈ T, (π t : ℂ) * (avg R (fun u => Φ (u + t) u) - avg R (fun u => Φ u (u - t)))‖
      ≤ ∑ t ∈ T, ‖(π t : ℂ) * (avg R (fun u => Φ (u + t) u) - avg R (fun u => Φ u (u - t)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ t ∈ T, π t * (2 * (S : ℝ) / R) := by
        apply sum_le_sum
        intro t ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hπ0 t)]
        exact mul_le_mul_of_nonneg_left (key t ht) (hπ0 t)
    _ = 2 * (S : ℝ) / R := by rw [← sum_mul, hπ1, one_mul]

theorem moved_draw_quadratic (P : Polynomial ℤ) (z q : ℤ) :
    ((Polynomial.derivative P).comp (Polynomial.C z + Polynomial.C q * Polynomial.X)).coeff 2
      = q ^ 2 * (Polynomial.hasseDeriv 2 (Polynomial.derivative P)).eval z := by
  have h : (Polynomial.derivative P).comp (Polynomial.C z + Polynomial.C q * Polynomial.X)
      = (Polynomial.taylor z (Polynomial.derivative P)).comp (Polynomial.C q * Polynomial.X) := by
    rw [Polynomial.taylor_apply, Polynomial.comp_assoc]
    congr 1
    simp [add_comm]
  rw [h, Polynomial.comp_C_mul_X_coeff, Polynomial.taylor_coeff]
  ring

end H4
