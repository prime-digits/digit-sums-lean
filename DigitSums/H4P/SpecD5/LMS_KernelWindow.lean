import DigitSums.H4P.SpecD5.LMS_Kernel
import DigitSums.H4P.HL.D.G10_ShortLift

open Finset Real MeasureTheory
open H4P.SpecHL

namespace H4P.SpecD5.LMS

lemma e_eq_exp_I (t : ℝ) : e t = Complex.exp (Complex.I * ((2 * π * t : ℝ) : ℂ)) := by
  unfold e; congr 1; push_cast; ring

lemma norm_e_sub_one (t : ℝ) : ‖e t - 1‖ = 2 * |sin (π * t)| := by
  rw [e_eq_exp_I, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have : 2 * π * t / 2 = π * t := by ring
  rw [this]; norm_num

lemma e_nat_mul (j : ℕ) (β : ℝ) : e (j * β) = (e β) ^ j := by
  unfold e; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring

lemma norm_Dk_sq (U : ℕ) (β : ℝ) : ‖H4P.HL.D.G10.Dk U β‖ ^ 2 = Kd U β := by
  unfold H4P.HL.D.G10.Dk Kd
  simp_rw [e_nat_mul]
  split_ifs with h
  · have h1 : e β = 1 := by
      have := norm_e_sub_one β
      rw [h] at this; simp at this; exact sub_eq_zero.mp this
    simp [h1]
  · have hg := geom_sum_mul (e β) U
    have h2 : ‖e (U * β) - 1‖ = 2 * |sin (π * U * β)| := by
      have := norm_e_sub_one (U * β); rwa [show π * (U * β) = π * U * β by ring] at this
    have h3 : ‖e β - 1‖ = 2 * |sin (π * β)| := norm_e_sub_one β
    have h4 : (e β) ^ U = e (U * β) := (e_nat_mul U β).symm
    rw [h4] at hg
    have h5 : ‖∑ i ∈ range U, e β ^ i‖ * (2 * |sin (π * β)|) = 2 * |sin (π * U * β)| := by
      rw [← h3, ← h2, ← norm_mul, hg]
    have hpos : 0 < |sin (π * β)| := abs_pos.mpr h
    have : ‖∑ i ∈ range U, e β ^ i‖ = |sin (π * U * β)| / |sin (π * β)| := by
      field_simp; linarith
    rw [this, div_pow, sq_abs, sq_abs]

lemma nd_neg (η : ℝ) : nd (-η) = nd η := by
  apply le_antisymm
  · have := nd_le_abs_sub (-η) (-(round η))
    calc nd (-η) ≤ _ := this
      _ = nd η := by unfold nd; push_cast; rw [← abs_neg]; congr 1; ring
  · have := nd_le_abs_sub η (-(round (-η)))
    calc nd η ≤ _ := this
      _ = nd (-η) := by unfold nd; push_cast; rw [← abs_neg]; congr 1; ring

lemma e_one : e 1 = 1 := by
  unfold e; rw [show (2 * (π : ℂ) * Complex.I * ((1 : ℝ) : ℂ)) = 2 * π * Complex.I by push_cast; ring]
  exact Complex.exp_two_pi_mul_I

lemma e_add_nat (x : ℝ) (n : ℕ) : e (x + n) = e x := by
  rw [DigitSums.H4P.HL.C.e_add]
  have := e_nat_mul n 1
  rw [mul_one, e_one, one_pow] at this
  rw [this, mul_one]

lemma Kd_periodic (U : ℕ) : Function.Periodic (Kd U) 1 := by
  intro β
  rw [← norm_Dk_sq, ← norm_Dk_sq]
  unfold H4P.HL.D.G10.Dk
  congr 2
  refine sum_congr rfl (fun j _ => ?_)
  rw [mul_add, mul_one, e_add_nat]

noncomputable def ahat (s : Finset ℕ) (a : ℕ → ℂ) (ξ : ℝ) : ℂ := ∑ n ∈ s, a n * e (n * ξ)

lemma ahat_periodic (s : Finset ℕ) (a : ℕ → ℂ) : Function.Periodic (ahat s a) 1 := by
  intro β; unfold ahat
  refine sum_congr rfl (fun n _ => ?_)
  rw [mul_add, mul_one, e_add_nat]

noncomputable def Wsq (s : Finset ℕ) (a : ℕ → ℂ) (N U : ℕ) : ℝ :=
  ∑ m ∈ range (N + U), ‖H4P.HL.D.G10.Gw s a U m‖ ^ 2

/-- Parseval for the discrete window lift: `∑_m |W_U[a](m)|² = ∫₀¹ K_U |â|²`. -/
theorem Wsq_eq (s : Finset ℕ) (N : ℕ) (hs : s ⊆ range N) (a : ℕ → ℂ) (U : ℕ) :
    Wsq s a N U = ∫ ξ in (0 : ℝ)..1, Kd U ξ * ‖ahat s a ξ‖ ^ 2 := by
  have h := DigitSums.H4P.HL.C.parseval_torus (range (N + U)) (H4P.HL.D.G10.Gw s a U) 0
  rw [zero_add] at h
  unfold Wsq; rw [← h]
  refine intervalIntegral.integral_congr (fun ξ _ => ?_)
  rw [← H4P.HL.D.G10.sum_mul_Dk s N hs a U ξ, norm_mul, mul_pow, ← norm_Dk_sq, mul_comm]
  rfl

lemma ahat_shift (s : Finset ℕ) (a : ℕ → ℂ) (η : ℝ) (ξ : ℝ) :
    ahat s (fun n => a n * e (n * η)) ξ = ahat s a (ξ + η) := by
  unfold ahat
  refine sum_congr rfl (fun n _ => ?_)
  rw [mul_add, DigitSums.H4P.HL.C.e_add]; ring

lemma continuous_ahat (s : Finset ℕ) (a : ℕ → ℂ) : Continuous (ahat s a) :=
  H4P.HL.D.G10.continuous_sum_e s a

lemma continuous_Kd_aux (U : ℕ) : Continuous (fun ξ => Kd U ξ) := by
  have : (fun ξ => Kd U ξ) = fun ξ => ‖H4P.HL.D.G10.Dk U ξ‖ ^ 2 := by
    funext ξ; rw [norm_Dk_sq]
  rw [this]
  unfold H4P.HL.D.G10.Dk
  exact (continuous_finsetSum _ (fun j _ => DigitSums.H4P.HL.C.continuous_e.comp
    (continuous_const.mul continuous_id))).norm.pow 2

/-- **N3.7, window corollary.** With `u = 2^k`, `2u ≤ U`, `u‖η‖ ≤ 1`, `s ⊆ [0,N)`:
`∑_m |W_U[a e(η·)](m)|² ≤ 8π²(U/u)² ∑_{j≤k} ∑_m |W_{2^j}[a](m)|²`. -/
theorem window_kernel_domination (s : Finset ℕ) (N : ℕ) (hs : s ⊆ range N) (a : ℕ → ℂ)
    {U : ℕ} (hU : 2 ≤ U) (η : ℝ) {k : ℕ} (hk1 : 2 * 2 ^ k ≤ U) (hk2 : (2 : ℝ) ^ k * nd η ≤ 1) :
    Wsq s (fun n => a n * e (n * η)) N U ≤
      8 * π ^ 2 * ((U : ℝ) / 2 ^ k) ^ 2 * ∑ j ∈ range (k + 1), Wsq s a N (2 ^ j) := by
  set R : ℝ := 8 * π ^ 2 * ((U : ℝ) / 2 ^ k) ^ 2 with hR
  have hR0 : 0 ≤ R := by positivity
  -- the shifted functions
  set f : ℕ → ℝ → ℝ := fun j ξ => Kd (2 ^ j) ξ * ‖ahat s a ξ‖ ^ 2 with hf
  have hfc : ∀ j, Continuous (f j) := fun j =>
    (continuous_Kd_aux _).mul ((continuous_ahat s a).norm.pow 2)
  have hfp : ∀ j, Function.Periodic (f j) 1 := fun j ξ => by
    simp only [hf]; rw [Kd_periodic, ahat_periodic]
  have hshift : ∀ j, ∫ ξ in (0 : ℝ)..1, f j (ξ + η) = Wsq s a N (2 ^ j) := by
    intro j
    rw [intervalIntegral.integral_comp_add_right (f j) η, Wsq_eq s N hs a]
    have := (hfp j).intervalIntegral_add_eq (0 + η) 0
    simpa [add_comm, hf] using this
  have hU1 : Wsq s (fun n => a n * e (n * η)) N U =
      ∫ ξ in (0 : ℝ)..1, Kd U ξ * ‖ahat s a (ξ + η)‖ ^ 2 := by
    rw [Wsq_eq s N hs]
    refine intervalIntegral.integral_congr (fun ξ _ => ?_)
    simp only [ahat_shift]
  rw [hU1]
  have hrhs : R * ∑ j ∈ range (k + 1), Wsq s a N (2 ^ j) =
      ∫ ξ in (0 : ℝ)..1, R * ∑ j ∈ range (k + 1), f j (ξ + η) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1; exact sum_congr rfl (fun j _ => (hshift j).symm)
    · intro j _
      exact ((hfc j).comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  rw [hrhs]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (((continuous_Kd_aux U).mul
      (((continuous_ahat s a).comp (continuous_id.add continuous_const)).norm.pow 2))).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_finsetSum _ (fun j _ =>
      (hfc j).comp (continuous_id.add continuous_const)))).intervalIntegrable _ _
  · intro ξ _
    have hk := kernel_domination hU (-η) (ξ + η) hk1 (by rwa [nd_neg])
    rw [show ξ + η + -η = ξ by ring] at hk
    calc Kd U ξ * ‖ahat s a (ξ + η)‖ ^ 2
        ≤ (R * ∑ j ∈ range (k + 1), Kd (2 ^ j) (ξ + η)) * ‖ahat s a (ξ + η)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hk (by positivity)
      _ = R * ∑ j ∈ range (k + 1), f j (ξ + η) := by
          rw [mul_assoc, sum_mul]

#print axioms H4P.SpecD5.LMS.window_kernel_domination
end H4P.SpecD5.LMS
