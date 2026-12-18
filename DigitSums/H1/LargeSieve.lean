import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace LargeSieveAux

open Complex

lemma e_add (x y : ℝ) : Spec.e (x + y) = Spec.e x * Spec.e y := by
  unfold Spec.e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_e (x : ℝ) : ‖Spec.e x‖ = 1 := by
  unfold Spec.e
  have : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma conj_e (x : ℝ) : (starRingEnd ℂ) (Spec.e x) = Spec.e (-x) := by
  unfold Spec.e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

lemma e_int (m : ℤ) : Spec.e (m : ℝ) = 1 := by
  unfold Spec.e
  rw [show 2 * Real.pi * Complex.I * (((m : ℝ)) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

lemma e_eq_of_sub_int {x y : ℝ} (k : ℤ) (h : x - y = k) : Spec.e x = Spec.e y := by
  have : x = y + k := by linarith
  rw [this, e_add, e_int, mul_one]

lemma continuous_e_mul (k : ℝ) : Continuous (fun β : ℝ => Spec.e (k * β)) := by
  unfold Spec.e
  fun_prop

lemma hasDerivAt_e_mul (k β : ℝ) :
    HasDerivAt (fun x : ℝ => Spec.e (k * x)) (2 * Real.pi * Complex.I * k * Spec.e (k * β)) β := by
  unfold Spec.e
  have h1 : HasDerivAt (fun x : ℝ => ((k * x : ℝ) : ℂ)) ((k * 1 : ℝ) : ℂ) β :=
    ((hasDerivAt_id β).const_mul k).ofReal_comp
  have h2 := (h1.const_mul (2 * Real.pi * Complex.I)).cexp
  convert h2 using 1
  push_cast; ring

lemma contDiff_e_mul (k : ℝ) : ContDiff ℝ 1 (fun β : ℝ => Spec.e (k * β)) := by
  unfold Spec.e
  have hlin : ContDiff ℝ 1 (fun x : ℝ => (2 * Real.pi * Complex.I : ℂ) * ((k * x : ℝ) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))
  exact Complex.contDiff_exp.comp hlin

lemma integral_e (m : ℤ) :
    ∫ β in (0 : ℝ)..2, Spec.e ((m : ℝ) * β) = if m = 0 then 2 else 0 := by
  split_ifs with hm
  · subst hm; simp [Spec.e]
  · have hc : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 := by
      have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    have hfun : (fun β : ℝ => Spec.e ((m : ℝ) * β)) =
        fun β : ℝ => Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (β : ℂ)) := by
      funext β; unfold Spec.e; congr 1; push_cast; ring
    rw [hfun, integral_exp_mul_complex hc]
    have h2 : Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * ((2 : ℝ) : ℂ)) = 1 := by
      rw [show (2 * Real.pi * Complex.I * (m : ℂ)) * ((2 : ℝ) : ℂ)
          = ((2 * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [h2]; simp

/-- Trigonometric polynomial with frequencies `n + t`, `n ∈ s`. -/
def trig (s : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) (β : ℝ) : ℂ :=
  ∑ n ∈ s, c n * Spec.e (((n : ℝ) + t) * β)

lemma continuous_trig (s : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : Continuous (trig s c t) := by
  unfold trig
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_e_mul _)

lemma contDiff_trig (s : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ContDiff ℝ 1 (trig s c t) := by
  unfold trig
  exact ContDiff.sum fun n _ => contDiff_const.mul (contDiff_e_mul _)

lemma hasDerivAt_trig (s : Finset ℕ) (c : ℕ → ℂ) (t β : ℝ) :
    HasDerivAt (trig s c t)
      (trig s (fun n => c n * (2 * Real.pi * Complex.I * (((n : ℝ) + t : ℝ) : ℂ))) t β) β := by
  unfold trig
  have := HasDerivAt.sum (u := s) (A := fun n x => c n * Spec.e (((n : ℝ) + t) * x))
    (A' := fun n => c n * (2 * Real.pi * Complex.I * (((n : ℝ) + t : ℝ) : ℂ) *
      Spec.e (((n : ℝ) + t) * β))) (x := β)
    (fun n _ => (hasDerivAt_e_mul _ β).const_mul (c n))
  convert this using 1
  · funext x; simp
  · refine Finset.sum_congr rfl fun n _ => ?_; ring

lemma trig_mul_conj (s : Finset ℕ) (c : ℕ → ℂ) (t β : ℝ) :
    trig s c t β * (starRingEnd ℂ) (trig s c t β) =
      ∑ n ∈ s, ∑ n' ∈ s, c n * (starRingEnd ℂ) (c n') *
        Spec.e ((((n : ℤ) - (n' : ℤ) : ℤ) : ℝ) * β) := by
  unfold trig
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n' _ => ?_
  rw [map_mul, conj_e]
  have : ((((n : ℤ) - (n' : ℤ) : ℤ) : ℝ)) * β = ((n : ℝ) + t) * β + -(((n' : ℝ) + t) * β) := by
    push_cast; ring
  rw [this, e_add]; ring

lemma integral_trig_sq (s : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    ∫ β in (0 : ℝ)..2, ‖trig s c t β‖ ^ 2 = 2 * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have h : ∀ β, (((‖trig s c t β‖ ^ 2 : ℝ)) : ℂ) = trig s c t β * (starRingEnd ℂ) (trig s c t β) := by
    intro β; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h, trig_mul_conj]
  rw [intervalIntegral.integral_finsetSum (fun n _ => ?_)]
  swap
  · refine (continuous_finsetSum _ fun n' _ => continuous_const.mul (continuous_e_mul _)).intervalIntegrable _ _
  have hinner : ∀ n ∈ s, ∫ β in (0 : ℝ)..2, ∑ n' ∈ s, c n * (starRingEnd ℂ) (c n') *
        Spec.e ((((n : ℤ) - (n' : ℤ) : ℤ) : ℝ) * β) = 2 * ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    intro n hn
    rw [intervalIntegral.integral_finsetSum (f := fun n' β => c n * (starRingEnd ℂ) (c n') *
        Spec.e ((((n : ℤ) - (n' : ℤ) : ℤ) : ℝ) * β))
      (fun n' _ => (continuous_const.mul (continuous_e_mul _)).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_const_mul, integral_e]
    have hsimp : ∀ n' ∈ s, c n * (starRingEnd ℂ) (c n') *
        (if ((n : ℤ) - (n' : ℤ)) = 0 then (2 : ℂ) else 0) =
          if n = n' then c n * (starRingEnd ℂ) (c n) * 2 else 0 := by
      intro n' _
      by_cases hnn : n = n'
      · subst hnn; simp
      · have : ((n : ℤ) - (n' : ℤ)) ≠ 0 := by omega
        simp [this, hnn]
    rw [Finset.sum_congr rfl hsimp, Finset.sum_ite_eq, if_pos hn, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  push_cast; ring

/-- Sobolev–Gallagher on `[0,2]` for `δ`-separated points (adapted from D14). -/
theorem sobolev_gallagher {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {δ : ℝ} (hδ : 0 < δ)
    (S : Finset ℝ)
    (hmem : ∀ x ∈ S, δ / 2 ≤ x ∧ x ≤ 2 - δ / 2)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    ∑ x ∈ S, ‖f x‖ ≤
      (1 / δ) * (∫ θ in (0 : ℝ)..2, ‖f θ‖) + (∫ θ in (0 : ℝ)..2, ‖deriv f θ‖) := by
  have hcont_f : Continuous (fun θ => ‖f θ‖) := hf.continuous.norm
  have hcont_df : Continuous (fun θ => ‖deriv f θ‖) := (hf.continuous_deriv (by simp)).norm
  have hcell : ∀ a b θ : ℝ, a < b → a ≤ θ → θ ≤ b →
      ‖f θ‖ ≤ (1 / (b - a)) * (∫ t in a..b, ‖f t‖) + (∫ t in a..b, ‖deriv f t‖) := by
    intro a b θ hab haθ hθb
    have hpt : ∀ t ∈ Set.Icc a b, ‖f θ‖ ≤ ‖f t‖ + ∫ u in a..b, ‖deriv f u‖ := by
      intro t ht
      have hftc : f θ - f t = ∫ u in t..θ, deriv f u :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ => (hf.differentiable (by simp) u).hasDerivAt)
          ((hf.continuous_deriv (by simp)).intervalIntegrable t θ)).symm
      have hdiff : ‖f θ - f t‖ ≤ ∫ u in a..b, ‖deriv f u‖ := by
        rw [hftc]
        rcases le_total t θ with htθ | hθt
        · calc ‖∫ u in t..θ, deriv f u‖
              ≤ ∫ u in t..θ, ‖deriv f u‖ := intervalIntegral.norm_integral_le_integral_norm htθ
            _ ≤ ∫ u in a..b, ‖deriv f u‖ := by
                have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
                  (a := a) (b := t) (c := θ) (hcont_df.intervalIntegrable _ _) (hcont_df.intervalIntegrable _ _)
                have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
                  (a := a) (b := θ) (c := b) (hcont_df.intervalIntegrable _ _) (hcont_df.intervalIntegrable _ _)
                have hn1 : 0 ≤ ∫ u in a..t, ‖deriv f u‖ :=
                  intervalIntegral.integral_nonneg ht.1 (fun _ _ => norm_nonneg _)
                have hn2 : 0 ≤ ∫ u in θ..b, ‖deriv f u‖ :=
                  intervalIntegral.integral_nonneg hθb (fun _ _ => norm_nonneg _)
                linarith
        · rw [intervalIntegral.integral_symm, norm_neg]
          calc ‖∫ u in θ..t, deriv f u‖
              ≤ ∫ u in θ..t, ‖deriv f u‖ := intervalIntegral.norm_integral_le_integral_norm hθt
            _ ≤ ∫ u in a..b, ‖deriv f u‖ := by
                have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
                  (a := a) (b := θ) (c := t) (hcont_df.intervalIntegrable _ _) (hcont_df.intervalIntegrable _ _)
                have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
                  (a := a) (b := t) (c := b) (hcont_df.intervalIntegrable _ _) (hcont_df.intervalIntegrable _ _)
                have hn1 : 0 ≤ ∫ u in a..θ, ‖deriv f u‖ :=
                  intervalIntegral.integral_nonneg haθ (fun _ _ => norm_nonneg _)
                have hn2 : 0 ≤ ∫ u in t..b, ‖deriv f u‖ :=
                  intervalIntegral.integral_nonneg ht.2 (fun _ _ => norm_nonneg _)
                linarith
      have htri : ‖f θ‖ ≤ ‖f t‖ + ‖f θ - f t‖ := by
        have : f θ = f t + (f θ - f t) := by ring
        conv_lhs => rw [this]
        exact norm_add_le _ _
      linarith
    have hint_le := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab.le
      (continuous_const.intervalIntegrable a b)
      ((hcont_f.intervalIntegrable a b).add (continuous_const.intervalIntegrable a b)) hpt
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add
      (hcont_f.intervalIntegrable a b) (continuous_const.intervalIntegrable a b),
      intervalIntegral.integral_const] at hint_le
    simp only [smul_eq_mul] at hint_le
    have hba : 0 < b - a := sub_pos.2 hab
    have hdiv := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 hba.le)
    rw [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul] at hdiv
    have hrhs : (b - a)⁻¹ * ((∫ t in a..b, ‖f t‖) + (b - a) * ∫ u in a..b, ‖deriv f u‖) =
        (1 / (b - a)) * (∫ t in a..b, ‖f t‖) + ∫ u in a..b, ‖deriv f u‖ := by
      field_simp [hba.ne']
    linarith
  have hsum_list : ∀ (g : ℝ → ℝ), Continuous g → (∀ t, 0 ≤ g t) →
      ∀ (L : List ℝ) (lo : ℝ), lo ≤ 2 →
        (∀ x ∈ L, lo + δ / 2 ≤ x ∧ x ≤ 2 - δ / 2) →
        L.Pairwise (fun x y => x + δ ≤ y) →
        (L.map (fun x => ∫ t in (x - δ / 2)..(x + δ / 2), g t)).sum ≤ ∫ t in lo..2, g t := by
    intro g hg_cont hg_nn L
    induction L with
    | nil =>
      intro lo hlo _ _
      simpa using intervalIntegral.integral_nonneg hlo (fun t _ => hg_nn t)
    | cons x xs ih =>
      intro lo hlo hmemL hpw
      rw [List.pairwise_cons] at hpw
      have hx_mem := hmemL x (List.mem_cons_self ..)
      have hx_lo : lo ≤ x - δ / 2 := by linarith [hx_mem.1]
      have hx_hi : x + δ / 2 ≤ 2 := by linarith [hx_mem.2]
      have htail := ih (x + δ / 2) hx_hi (fun y hy => by
        have hxy := hpw.1 y hy
        have hym := hmemL y (List.mem_cons_of_mem x hy)
        exact ⟨by linarith, hym.2⟩) hpw.2
      simp only [List.map_cons, List.sum_cons]
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (a := lo) (b := x - δ / 2) (c := x + δ / 2)
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (a := lo) (b := x + δ / 2) (c := 2)
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
      have hn1 : 0 ≤ ∫ t in lo..(x - δ / 2), g t :=
        intervalIntegral.integral_nonneg hx_lo (fun t _ => hg_nn t)
      linarith
  set L : List ℝ := S.sort (· ≤ ·)
  have hL_mem : ∀ x ∈ L, x ∈ S := fun x hx => (Finset.mem_sort (r := (· ≤ ·))).1 hx
  have hL_pw : L.Pairwise (fun x y => x + δ ≤ y) := by
    have hnd : L.Nodup := Finset.sort_nodup S (· ≤ ·)
    have hsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have hpair := List.Pairwise.and hnd hsorted
    refine hpair.imp_of_mem fun {x y} hx hy ⟨hne, hle⟩ => ?_
    have hs := hsep x (hL_mem x hx) y (hL_mem y hy) hne
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at hs
    linarith
  have hsum_cells : ∀ g : ℝ → ℝ, Continuous g → (∀ t, 0 ≤ g t) →
      ∑ x ∈ S, (∫ t in (x - δ / 2)..(x + δ / 2), g t) ≤ ∫ t in (0 : ℝ)..2, g t := by
    intro g hg_cont hg_nn
    have hlist_eq : ∑ x ∈ S, (∫ t in (x - δ / 2)..(x + δ / 2), g t) =
        (L.map (fun x => ∫ t in (x - δ / 2)..(x + δ / 2), g t)).sum := by
      have h1 : ∑ x ∈ S, (∫ t in (x - δ / 2)..(x + δ / 2), g t) =
          (S.toList.map (fun x => ∫ t in (x - δ / 2)..(x + δ / 2), g t)).sum := by
        rw [Finset.sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rw [h1]
      exact ((Finset.sort_perm_toList S (· ≤ ·)).map _).sum_eq.symm
    rw [hlist_eq]
    exact hsum_list g hg_cont hg_nn L 0 zero_le_two (fun x hx => by
      have hm := hmem x (hL_mem x hx); exact ⟨by linarith, hm.2⟩) hL_pw
  have hstep : ∑ x ∈ S, ‖f x‖ ≤
      (1 / δ) * ∑ x ∈ S, (∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖) +
      ∑ x ∈ S, (∫ t in (x - δ / 2)..(x + δ / 2), ‖deriv f t‖) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hlen : (x + δ / 2) - (x - δ / 2) = δ := by ring
    have hc := hcell (x - δ / 2) (x + δ / 2) x (by linarith) (by linarith) (by linarith)
    rwa [hlen] at hc
  have hs1 := hsum_cells (fun t => ‖f t‖) hcont_f (fun _ => norm_nonneg _)
  have hs2 := hsum_cells (fun t => ‖deriv f t‖) hcont_df (fun _ => norm_nonneg _)
  have h1 : (1 / δ) * ∑ x ∈ S, (∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖) ≤
      (1 / δ) * ∫ t in (0 : ℝ)..2, ‖f t‖ :=
    mul_le_mul_of_nonneg_left hs1 (by positivity)
  linarith

/-- Derivative coefficients. -/
def dcoef (c : ℕ → ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  c n * (2 * Real.pi * Complex.I * (((n : ℝ) + t : ℝ) : ℂ))

lemma two_mul_le_aux {x y L : ℝ} (hL : 0 < L) : 2 * x * y ≤ L * x ^ 2 + L⁻¹ * y ^ 2 := by
  have h : L * x ^ 2 + L⁻¹ * y ^ 2 - 2 * x * y = L⁻¹ * (L * x - y) ^ 2 := by
    field_simp; ring
  have : 0 ≤ L⁻¹ * (L * x - y) ^ 2 := by positivity
  linarith

lemma deriv_integral_bound (s : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) {L : ℝ} (hL : 0 < L) :
    ∫ θ in (0 : ℝ)..2, ‖deriv (fun β => trig s c t β * trig s c t β) θ‖ ≤
      L * (2 * ∑ n ∈ s, ‖c n‖ ^ 2) + L⁻¹ * (2 * ∑ n ∈ s, ‖dcoef c t n‖ ^ 2) := by
  have hd : deriv (fun β => trig s c t β * trig s c t β) =
      fun β => trig s (dcoef c t) t β * trig s c t β + trig s c t β * trig s (dcoef c t) t β := by
    funext β
    exact ((hasDerivAt_trig s c t β).mul (hasDerivAt_trig s c t β)).deriv
  rw [hd]
  have hP := continuous_trig s c t
  have hQ := continuous_trig s (dcoef c t) t
  have hcP2 : Continuous (fun β => ‖trig s c t β‖ ^ 2) := hP.norm.pow 2
  have hcQ2 : Continuous (fun β => ‖trig s (dcoef c t) t β‖ ^ 2) := hQ.norm.pow 2
  calc ∫ θ in (0 : ℝ)..2, ‖trig s (dcoef c t) t θ * trig s c t θ + trig s c t θ * trig s (dcoef c t) t θ‖
      ≤ ∫ θ in (0 : ℝ)..2, (L * ‖trig s c t θ‖ ^ 2 + L⁻¹ * ‖trig s (dcoef c t) t θ‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((((hQ.mul hP).add (hP.mul hQ)).norm).intervalIntegrable _ _)
          (((continuous_const.mul hcP2).add (continuous_const.mul hcQ2)).intervalIntegrable _ _)
          (fun θ _ => ?_)
        have h1 := norm_add_le (trig s (dcoef c t) t θ * trig s c t θ)
          (trig s c t θ * trig s (dcoef c t) t θ)
        rw [norm_mul, norm_mul] at h1
        have h2 := two_mul_le_aux (x := ‖trig s c t θ‖) (y := ‖trig s (dcoef c t) t θ‖) hL
        linarith
    _ = L * (∫ θ in (0 : ℝ)..2, ‖trig s c t θ‖ ^ 2) +
          L⁻¹ * (∫ θ in (0 : ℝ)..2, ‖trig s (dcoef c t) t θ‖ ^ 2) := by
        have i1 : IntervalIntegrable (fun θ => L * ‖trig s c t θ‖ ^ 2) MeasureTheory.volume 0 2 :=
          (continuous_const.mul hcP2).intervalIntegrable _ _
        have i2 : IntervalIntegrable (fun θ => L⁻¹ * ‖trig s (dcoef c t) t θ‖ ^ 2)
            MeasureTheory.volume 0 2 :=
          (continuous_const.mul hcQ2).intervalIntegrable _ _
        rw [intervalIntegral.integral_add i1 i2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = _ := by rw [integral_trig_sq, integral_trig_sq]

lemma pointwise_identity (s : Finset ℕ) (a : ℕ → ℂ) (N0 : ℕ) (δ α : ℝ) :
    ‖∑ n ∈ s, a n * Spec.e ((n : ℝ) * α)‖ =
      ‖trig s (fun n => a n * Spec.e (-(((n : ℝ) - N0) * (δ / 2)))) (-(N0 : ℝ))
        (Int.fract α + δ / 2)‖ := by
  have h : trig s (fun n => a n * Spec.e (-(((n : ℝ) - N0) * (δ / 2)))) (-(N0 : ℝ))
      (Int.fract α + δ / 2) = Spec.e (-(N0 : ℝ) * α) * ∑ n ∈ s, a n * Spec.e ((n : ℝ) * α) := by
    unfold trig
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_assoc, ← e_add, mul_left_comm, ← e_add]
    congr 1
    apply e_eq_of_sub_int (-(((n : ℤ) - N0) * ⌊α⌋))
    unfold Int.fract
    push_cast; ring
  rw [h, norm_mul, norm_e, one_mul]

lemma fract_sep {α β δ : ℝ} (h : δ ≤ Spec.dnint (α - β)) :
    δ ≤ |(Int.fract α + δ / 2) - (Int.fract β + δ / 2)| := by
  have h1 := round_le (α - β) (⌊α⌋ - ⌊β⌋)
  have h2 : (Int.fract α + δ / 2) - (Int.fract β + δ / 2) = (α - β) - ((⌊α⌋ - ⌊β⌋ : ℤ) : ℝ) := by
    unfold Int.fract; push_cast; ring
  rw [h2]
  unfold Spec.dnint at h
  linarith

end LargeSieveAux

theorem large_sieve : ∃ C : ℝ, 0 < C ∧ ∀ (N0 N : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
    ∀ (S : Finset ℝ), (∀ α ∈ S, ∀ β ∈ S, α ≠ β → δ ≤ Spec.dnint (α - β)) →
    ∀ (a : ℕ → ℂ),
      (∑ α ∈ S, ‖∑ n ∈ Finset.Ioc N0 (N0 + N), a n * Spec.e ((n : ℝ) * α)‖ ^ 2)
        ≤ C * ((N : ℝ) + 1 / δ) * ∑ n ∈ Finset.Ioc N0 (N0 + N), ‖a n‖ ^ 2 := by
  refine ⟨2 + 8 * Real.pi, by positivity, ?_⟩
  intro N0 N δ hδ hδ1 S hS a
  set s := Finset.Ioc N0 (N0 + N) with hs
  set A := ∑ n ∈ s, ‖a n‖ ^ 2 with hA
  set c : ℕ → ℂ := fun n => a n * Spec.e (-(((n : ℝ) - N0) * (δ / 2))) with hc
  set t : ℝ := -(N0 : ℝ) with ht
  set P := LargeSieveAux.trig s c t with hP
  set y : ℝ → ℝ := fun α => Int.fract α + δ / 2 with hy
  have hsep : ∀ α ∈ S, ∀ β ∈ S, α ≠ β → δ ≤ |y α - y β| := fun α hα β hβ hne =>
    LargeSieveAux.fract_sep (hS α hα β hβ hne)
  have hinj : Set.InjOn y ↑S := by
    intro α hα β hβ heq
    by_contra hne
    have := hsep α hα β hβ hne
    rw [heq, sub_self, abs_zero] at this
    linarith
  set T := S.image y with hT
  have hmemT : ∀ x ∈ T, δ / 2 ≤ x ∧ x ≤ 2 - δ / 2 := by
    intro x hx
    obtain ⟨α, _, rfl⟩ := Finset.mem_image.1 hx
    have h0 := Int.fract_nonneg α
    have h1 := Int.fract_lt_one α
    simp only [hy]; constructor <;> linarith
  have hsepT : ∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → δ ≤ |x - x'| := by
    intro x hx x' hx' hne
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hx'
    exact hsep α hα β hβ (fun h => hne (h ▸ rfl))
  have hf : ContDiff ℝ 1 (fun β => P β * P β) :=
    (LargeSieveAux.contDiff_trig s c t).mul (LargeSieveAux.contDiff_trig s c t)
  have hsg := LargeSieveAux.sobolev_gallagher hf hδ T hmemT hsepT
  have hlhs : ∑ α ∈ S, ‖∑ n ∈ s, a n * Spec.e ((n : ℝ) * α)‖ ^ 2 = ∑ x ∈ T, ‖P x * P x‖ := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun α _ => ?_
    have := LargeSieveAux.pointwise_identity s a N0 δ α
    rw [this, sq, ← norm_mul]
  have hcn : ∑ n ∈ s, ‖c n‖ ^ 2 = A := by
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hc, norm_mul, LargeSieveAux.norm_e, mul_one]
  have hint1 : ∫ θ in (0:ℝ)..2, ‖P θ * P θ‖ = 2 * A := by
    simp_rw [norm_mul, ← pow_two]
    rw [hP, LargeSieveAux.integral_trig_sq, hcn]
  have hdc : ∀ n ∈ s, ‖LargeSieveAux.dcoef c t n‖ ^ 2 ≤ (2 * Real.pi * N) ^ 2 * ‖a n‖ ^ 2 := by
    intro n hn
    have hn' := Finset.mem_Ioc.1 hn
    have habs : |(n : ℝ) + t| ≤ N := by
      rw [ht, abs_le]; constructor
      · have : (N0:ℝ) < n := by exact_mod_cast hn'.1
        linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
      · have : (n:ℝ) ≤ N0 + N := by exact_mod_cast hn'.2
        linarith
    have hnorm : ‖LargeSieveAux.dcoef c t n‖ = ‖a n‖ * (2 * Real.pi * |(n : ℝ) + t|) := by
      rw [LargeSieveAux.dcoef, hc]
      simp only [norm_mul, LargeSieveAux.norm_e, mul_one, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
    rw [hnorm, mul_pow, mul_comm (‖a n‖ ^ 2)]
    gcongr
  have hdsum : ∑ n ∈ s, ‖LargeSieveAux.dcoef c t n‖ ^ 2 ≤ (2 * Real.pi * N) ^ 2 * A := by
    rw [hA, Finset.mul_sum]; exact Finset.sum_le_sum hdc
  have hLpos : 0 < 2 * Real.pi * ((N:ℝ) + 1) := by positivity
  have hder := LargeSieveAux.deriv_integral_bound s c t hLpos
  rw [hcn] at hder
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hX : (2 * Real.pi * ((N:ℝ) + 1))⁻¹ * (2 * ∑ n ∈ s, ‖LargeSieveAux.dcoef c t n‖ ^ 2)
      ≤ 4 * Real.pi * ((N:ℝ) + 1) * A := by
    rw [inv_mul_le_iff₀ hLpos]
    have h1 : (2 * Real.pi * N) ^ 2 * A ≤ (2 * Real.pi * (N + 1)) ^ 2 * A := by
      gcongr; linarith
    have h2 : 2 * Real.pi * ((N:ℝ) + 1) * (4 * Real.pi * ((N:ℝ) + 1) * A) =
        2 * ((2 * Real.pi * (N + 1)) ^ 2 * A) := by ring
    linarith
  have hδinv : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [hlhs]
  have hInt : (1 / δ) * (∫ θ in (0:ℝ)..2, ‖P θ * P θ‖) +
      (∫ θ in (0:ℝ)..2, ‖deriv (fun β => P β * P β) θ‖) ≤
      (1 / δ) * (2 * A) + (2 * Real.pi * ((N:ℝ) + 1) * (2 * A) + 4 * Real.pi * ((N:ℝ) + 1) * A) := by
    rw [hint1]; linarith [hder, hX]
  refine hsg.trans (hInt.trans ?_)
  set u := 1 / δ
  have hpi := Real.pi_pos
  have k1 : 0 ≤ Real.pi * A * (u - 1) := mul_nonneg (mul_nonneg hpi.le hA0) (by linarith)
  have k2 : 0 ≤ (N:ℝ) * A := mul_nonneg hN0 hA0
  have k3 : 0 ≤ Real.pi * (N:ℝ) * A := mul_nonneg (mul_nonneg hpi.le hN0) hA0
  nlinarith

end DigitSums.H1
