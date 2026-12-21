import DigitSums.H4P.SpecD5.S3_Nodes
import DigitSums.H4P.SpecD5.LMS_Carry
import DigitSums.H4P.SpecD5.LMS_Product
import DigitSums.H4P.SpecD5.LMS_KernelWindow

/-! Q13046 Step 3: window vectors `wv` in `EuclideanSpace ℂ (Fin N)`, and the window bounds for the
unmodulated sequence `t^{(η)}_n = e(nη)`. -/

open Finset Real
open H4P.SpecHL H4P.SpecD5 H4P.SpecD5.LMS

namespace H4P.SpecD5.LMS.S3

lemma norm_sq_wv (s : Finset ℕ) (a : ℕ → ℂ) (U N : ℕ) :
    ‖wv s a U N‖ ^ 2 = ∑ m ∈ range N, ‖H4P.HL.D.G10.Gw s a U m‖ ^ 2 := by
  unfold wv
  rw [EuclideanSpace.norm_sq_eq]
  simp only [WithLp.ofLp_toLp]
  exact Fin.sum_univ_eq_sum_range (fun m => ‖H4P.HL.D.G10.Gw s a U m‖ ^ 2) N

/-- Linearity of the window vector in the sequence. -/
lemma wv_lin {ι : Type*} (T : Finset ι) (c : ι → ℂ) (a : ι → ℕ → ℂ) (s : Finset ℕ) (U N : ℕ) :
    wv s (fun n => ∑ i ∈ T, c i * a i n) U N = ∑ i ∈ T, c i • wv s (a i) U N := by
  ext m
  simp only [wv, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_toLp, smul_eq_mul]
  unfold H4P.HL.D.G10.Gw
  simp_rw [mul_sum]
  exact sum_comm

lemma wv_sub (s : Finset ℕ) (a a' : ℕ → ℂ) (c : ℂ) (U N : ℕ) :
    wv s (fun n => a n - c * a' n) U N = wv s a U N - c • wv s a' U N := by
  ext m
  simp only [wv, PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul]
  unfold H4P.HL.D.G10.Gw
  rw [mul_sum, ← sum_sub_distrib]

lemma filter_eq_Ico (X : ℝ) (U m : ℕ) :
    (lmsSet X).filter (fun n => n ≤ m ∧ m < n + U) =
      Ico (max (⌊X⌋₊ + 1) (m + 1 - U)) (min (⌊4 * X⌋₊ + 1) (m + 1)) := by
  ext n
  simp only [lmsSet, mem_filter, mem_Ioc, mem_Ico]
  omega

lemma card_window_le (X : ℝ) (U m : ℕ) :
    ((lmsSet X).filter (fun n => n ≤ m ∧ m < n + U)).card ≤ U := by
  rw [filter_eq_Ico, Nat.card_Ico]
  omega

lemma norm_geom_Ico (η : ℝ) (hη : 0 < nd η) (a b : ℕ) :
    ‖∑ n ∈ Ico a b, e ((n : ℝ) * η)‖ ≤ 1 / (2 * nd η) := by
  have hne : e η ≠ 1 := by
    intro h
    have h1 := norm_e_sub_one η
    rw [h, sub_self, norm_zero] at h1
    have h2 := sin_sq_lower η
    have h3 : sin (π * η) = 0 := by
      have : |sin (π * η)| = 0 := by linarith
      exact abs_eq_zero.mp this
    rw [h3] at h2
    nlinarith
  rcases le_or_gt b a with hba | hab
  · rw [Ico_eq_empty_of_le hba]; simp; positivity
  · simp_rw [e_nat_mul]
    rw [geom_sum_Ico hne hab.le, norm_div]
    have hn : ‖e η - 1‖ = 2 * |sin (π * η)| := norm_e_sub_one η
    have hs : 2 * nd η ≤ |sin (π * η)| := by
      have h := sin_sq_lower η
      have h0 : 0 ≤ 2 * nd η := by positivity
      have : (2 * nd η) ^ 2 ≤ |sin (π * η)| ^ 2 := by rw [sq_abs]; nlinarith
      exact le_of_sq_le_sq this (abs_nonneg _) |>.trans_eq rfl
    have hpos : 0 < ‖e η - 1‖ := by rw [hn]; linarith
    have h1 : ‖(e η) ^ b - (e η) ^ a‖ ≤ 2 := by
      calc ‖(e η) ^ b - (e η) ^ a‖ ≤ ‖(e η) ^ b‖ + ‖(e η) ^ a‖ := norm_sub_le _ _
        _ = 2 := by simp [norm_pow, norm_e]; norm_num
    rw [div_le_div_iff₀ hpos (by positivity)]
    nlinarith

/-- Every window sum of `t^{(η)}` is at most `U`. -/
lemma Gw_t_le_U (X η : ℝ) (U m : ℕ) :
    ‖H4P.HL.D.G10.Gw (lmsSet X) (tseq η) U m‖ ≤ U := by
  unfold H4P.HL.D.G10.Gw
  calc ‖∑ n ∈ (lmsSet X).filter (fun n => n ≤ m ∧ m < n + U), tseq η n‖
      ≤ ∑ n ∈ (lmsSet X).filter (fun n => n ≤ m ∧ m < n + U), ‖tseq η n‖ := norm_sum_le _ _
    _ = ((lmsSet X).filter (fun n => n ≤ m ∧ m < n + U)).card := by
        simp [tseq, norm_e]
    _ ≤ U := by exact_mod_cast card_window_le X U m

lemma Gw_t_le_inv (X η : ℝ) (U m : ℕ) (hη : 0 < nd η) :
    ‖H4P.HL.D.G10.Gw (lmsSet X) (tseq η) U m‖ ≤ 1 / (2 * nd η) := by
  unfold H4P.HL.D.G10.Gw
  rw [filter_eq_Ico]
  exact norm_geom_Ico η hη _ _

/-- Norm of the window vector of `t^{(η)}`: at most `√N · B` for a window bound `B`. -/
lemma wv_t_norm_le (X η : ℝ) (U N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ m, ‖H4P.HL.D.G10.Gw (lmsSet X) (tseq η) U m‖ ≤ B) :
    ‖wv (lmsSet X) (tseq η) U N‖ ≤ Real.sqrt N * B := by
  have h1 : ‖wv (lmsSet X) (tseq η) U N‖ ^ 2 ≤ N * B ^ 2 := by
    rw [norm_sq_wv]
    calc ∑ m ∈ range N, ‖H4P.HL.D.G10.Gw (lmsSet X) (tseq η) U m‖ ^ 2
        ≤ ∑ _m ∈ range N, B ^ 2 := sum_le_sum (fun m _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hw m) 2)
      _ = N * B ^ 2 := by simp
  have h2 : ‖wv (lmsSet X) (tseq η) U N‖ ≤ Real.sqrt (N * B ^ 2) :=
    Real.le_sqrt_of_sq_le h1
  rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB] at h2

end H4P.SpecD5.LMS.S3

#print axioms H4P.SpecD5.LMS.S3.wv_lin
#print axioms H4P.SpecD5.LMS.S3.norm_geom_Ico
#print axioms H4P.SpecD5.LMS.S3.wv_t_norm_le
