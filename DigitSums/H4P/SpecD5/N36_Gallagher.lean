import DigitSums.H4P.SpecD5.N36_Gauss

/-!
# N3.6 part 2: Gaussian Gallagher inequality for finite exponential sums
-/

open MeasureTheory Complex Finset

namespace N36

theorem gauss_osc_integrable (a x : ℝ) :
    Integrable fun u : ℝ => ((Real.exp (-(u - a) ^ 2) : ℝ) : ℂ) * cexp (I * x * u) := by
  have h : ∀ u : ℝ, ((Real.exp (-(u - a) ^ 2) : ℝ) : ℂ) * cexp (I * x * u) =
      cexp ((-1 : ℂ) * (u : ℂ) ^ 2 + (2 * a + I * x) * u + (-(a : ℂ) ^ 2)) := by
    intro u
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  exact integrable_cexp_quadratic' (b := (-1 : ℂ)) (by simp) _ _

variable {ι : Type*} [Fintype ι]

/-- the Gaussian-weighted square as a double sum. -/
theorem sqnorm_expand (γ : ι → ℝ) (c : ι → ℂ) (u : ℝ) :
    (((‖∑ j, c j * cexp (I * γ j * u)‖ ^ 2 : ℝ)) : ℂ) =
      ∑ j, ∑ j', c j * (starRingEnd ℂ) (c j') * cexp (I * ((γ j - γ j' : ℝ) : ℂ) * u) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [map_mul, ← Complex.exp_conj]
  have : (starRingEnd ℂ) (I * (γ j' : ℂ) * (u : ℂ)) = -(I * γ j' * u) := by
    simp [Complex.conj_ofReal]
  rw [this]
  have h2 : cexp (I * ((γ j - γ j' : ℝ) : ℂ) * u) = cexp (I * γ j * u) * cexp (-(I * γ j' * u)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h2]; ring

theorem gallagher_gauss (γ : ι → ℝ) (c : ι → ℂ) (a K : ℝ)
    (hK : ∀ j, ∑ j', Real.exp (-(γ j - γ j') ^ 2 / 4) ≤ K) :
    Integrable (fun u : ℝ => Real.exp (-(u - a) ^ 2) * ‖∑ j, c j * cexp (I * γ j * u)‖ ^ 2) ∧
    ∫ u : ℝ, Real.exp (-(u - a) ^ 2) * ‖∑ j, c j * cexp (I * γ j * u)‖ ^ 2 ≤
      Real.sqrt Real.pi * K * ∑ j, ‖c j‖ ^ 2 := by
  set F : ℝ → ℂ := fun u => ∑ j, ∑ j', c j * (starRingEnd ℂ) (c j') *
      (((Real.exp (-(u - a) ^ 2) : ℝ) : ℂ) * cexp (I * ((γ j - γ j' : ℝ) : ℂ) * u)) with hF
  have hFeq : ∀ u : ℝ, ((Real.exp (-(u - a) ^ 2) * ‖∑ j, c j * cexp (I * γ j * u)‖ ^ 2 : ℝ) : ℂ)
      = F u := by
    intro u
    rw [Complex.ofReal_mul, sqnorm_expand, hF]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    ring
  have hFint : Integrable F := by
    refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => ?_
    exact (gauss_osc_integrable a _).const_mul _
  have hrint : Integrable (fun u : ℝ => Real.exp (-(u - a) ^ 2) *
      ‖∑ j, c j * cexp (I * γ j * u)‖ ^ 2) := by
    have := hFint.re
    refine this.congr ?_
    filter_upwards with u
    show (F u).re = _
    rw [← hFeq u]
    exact Complex.ofReal_re _
  refine ⟨hrint, ?_⟩
  have h1 : ((∫ u : ℝ, Real.exp (-(u - a) ^ 2) * ‖∑ j, c j * cexp (I * γ j * u)‖ ^ 2 : ℝ) : ℂ)
      = ∫ u, F u := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall hFeq)
  have h2 : ∫ u, F u = ∑ j, ∑ j', c j * (starRingEnd ℂ) (c j') *
      ∫ u : ℝ, ((Real.exp (-(u - a) ^ 2) : ℝ) : ℂ) * cexp (I * ((γ j - γ j' : ℝ) : ℂ) * u) := by
    rw [hF, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ =>
      (gauss_osc_integrable a _).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun j' _ => (gauss_osc_integrable a _).const_mul _]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [integral_const_mul]
  have h3 : ‖((∫ u : ℝ, Real.exp (-(u - a) ^ 2) * ‖∑ j, c j * cexp (I * γ j * u)‖ ^ 2 : ℝ) : ℂ)‖
      ≤ ∑ j, ∑ j', ‖c j‖ * ‖c j'‖ * (Real.sqrt Real.pi * Real.exp (-(γ j - γ j') ^ 2 / 4)) := by
    rw [h1, h2]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j' _ => ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_gauss_osc]
  refine (Real.le_norm_self _ |>.trans (by simpa [Complex.norm_real] using h3)).trans ?_
  -- AM-GM and symmetry
  have hκ : ∀ j j', 0 ≤ Real.sqrt Real.pi * Real.exp (-(γ j - γ j') ^ 2 / 4) :=
    fun _ _ => by positivity
  calc ∑ j, ∑ j', ‖c j‖ * ‖c j'‖ * (Real.sqrt Real.pi * Real.exp (-(γ j - γ j') ^ 2 / 4))
      ≤ ∑ j, ∑ j', (‖c j‖ ^ 2 / 2 + ‖c j'‖ ^ 2 / 2) *
          (Real.sqrt Real.pi * Real.exp (-(γ j - γ j') ^ 2 / 4)) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (hκ j j')
        nlinarith [sq_nonneg (‖c j‖ - ‖c j'‖)]
    _ = (∑ j, ‖c j‖ ^ 2 / 2 * (Real.sqrt Real.pi * ∑ j', Real.exp (-(γ j - γ j') ^ 2 / 4))) +
        (∑ j', ‖c j'‖ ^ 2 / 2 * (Real.sqrt Real.pi * ∑ j, Real.exp (-(γ j - γ j') ^ 2 / 4))) := by
        simp only [add_mul, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ Real.sqrt Real.pi * K * ∑ j, ‖c j‖ ^ 2 := by
        have hsym : ∀ j', ∑ j, Real.exp (-(γ j - γ j') ^ 2 / 4) ≤ K := by
          intro j'
          have := hK j'
          refine le_trans (le_of_eq ?_) this
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show (γ j - γ j') ^ 2 = (γ j' - γ j) ^ 2 by ring]
        have hsq := Real.sqrt_nonneg Real.pi
        have e1 : ∑ j, ‖c j‖ ^ 2 / 2 * (Real.sqrt Real.pi * ∑ j', Real.exp (-(γ j - γ j') ^ 2 / 4))
            ≤ ∑ j, ‖c j‖ ^ 2 / 2 * (Real.sqrt Real.pi * K) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hK j) hsq) (by positivity)
        have e2 : ∑ j', ‖c j'‖ ^ 2 / 2 * (Real.sqrt Real.pi * ∑ j, Real.exp (-(γ j - γ j') ^ 2 / 4))
            ≤ ∑ j', ‖c j'‖ ^ 2 / 2 * (Real.sqrt Real.pi * K) :=
          Finset.sum_le_sum fun j' _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hsym j') hsq) (by positivity)
        refine (add_le_add e1 e2).trans (le_of_eq ?_)
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

end N36
