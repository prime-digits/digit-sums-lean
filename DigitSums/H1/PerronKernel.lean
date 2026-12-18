import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.TypeIIDefs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace PerronKernelAux

open Real intervalIntegral MeasureTheory Filter Topology

/-- `S z = ∫_0^z sin u / u du`. -/
def S (z : ℝ) : ℝ := ∫ u in (0:ℝ)..z, Real.sinc u

lemma sinc_intInt (a b : ℝ) : IntervalIntegrable Real.sinc volume a b :=
  Real.continuous_sinc.intervalIntegrable a b

lemma S_sub (p q : ℝ) : S q - S p = ∫ u in p..q, Real.sinc u := by
  unfold S
  rw [sub_eq_iff_eq_add', integral_add_adjacent_intervals (sinc_intInt _ _) (sinc_intInt _ _)]

/-- integral of `x⁻²` -/
lemma integral_inv_sq {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∫ x in p..q, (x ^ 2)⁻¹ = p⁻¹ - q⁻¹ := by
  have hd : ∀ x ∈ Set.uIcc p q, HasDerivAt (fun x : ℝ => -x⁻¹) ((x ^ 2)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hpq] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hp hx.1).ne'
    have := (hasDerivAt_inv hx0).fun_neg
    simpa using this
  rw [integral_eq_sub_of_hasDerivAt hd]
  · ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀ (continuousOn_pow 2)
    intro x hx
    rw [Set.uIcc_of_le hpq] at hx
    have : 0 < x := lt_of_lt_of_le hp hx.1
    positivity

lemma tail {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) : |S q - S p| ≤ 2 / p := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  rw [S_sub]
  have hcongr : ∫ u in p..q, Real.sinc u = ∫ u in p..q, u⁻¹ * Real.sin u := by
    apply integral_congr
    intro x hx
    rw [Set.uIcc_of_le hpq] at hx
    have : 0 < x := lt_of_lt_of_le hp hx.1
    simp only
    rw [Real.sinc_of_ne_zero this.ne', div_eq_inv_mul]
  have hpos : ∀ x ∈ Set.uIcc p q, 0 < x := by
    intro x hx; rw [Set.uIcc_of_le hpq] at hx; exact lt_of_lt_of_le hp hx.1
  have hibp := integral_mul_deriv_eq_deriv_mul (a := p) (b := q) (u := fun x : ℝ => x⁻¹)
    (u' := fun x => -(x ^ 2)⁻¹) (v := fun x => -Real.cos x) (v' := Real.sin)
    (fun x hx => hasDerivAt_inv (hpos x hx).ne')
    (fun x _ => by simpa using (Real.hasDerivAt_cos x).fun_neg)
    (by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.neg
      apply ContinuousOn.inv₀ (continuousOn_pow 2)
      intro x hx; have := hpos x hx; positivity)
    (Real.continuous_sin.intervalIntegrable _ _)
  rw [hcongr, hibp]
  have hI : ∫ x in p..q, -(x ^ 2)⁻¹ * -Real.cos x = ∫ x in p..q, (x ^ 2)⁻¹ * Real.cos x := by
    apply integral_congr; intro x _; simp only; ring
  rw [hI]
  have hbound : |∫ x in p..q, (x ^ 2)⁻¹ * Real.cos x| ≤ p⁻¹ - q⁻¹ := by
    rw [← integral_inv_sq hp hpq, ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hpq
    · refine Filter.Eventually.of_forall (fun x hx => ?_)
      have : 0 < x := lt_of_lt_of_le hp (le_of_lt hx.1)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have := Real.abs_cos_le_one x
      have h2 : 0 < (x ^ 2)⁻¹ := by positivity
      nlinarith
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.inv₀ (continuousOn_pow 2)
      intro x hx; have := hpos x hx; positivity
  have hcq := Real.abs_cos_le_one q
  have hcp := Real.abs_cos_le_one p
  have hq' : 0 < q⁻¹ := inv_pos.mpr hq
  have hp' : 0 < p⁻¹ := inv_pos.mpr hp
  have hqp : q⁻¹ ≤ p⁻¹ := inv_anti₀ hp hpq
  have e1 : |q⁻¹ * -Real.cos q| ≤ q⁻¹ := by
    rw [abs_mul, abs_neg, abs_of_pos hq']; nlinarith [abs_nonneg (Real.cos q)]
  have e2 : |p⁻¹ * -Real.cos p| ≤ p⁻¹ := by
    rw [abs_mul, abs_neg, abs_of_pos hp']; nlinarith [abs_nonneg (Real.cos p)]
  have : 2 / p = 2 * p⁻¹ := by rw [div_eq_mul_inv]
  rw [this]
  calc |q⁻¹ * -Real.cos q - p⁻¹ * -Real.cos p - ∫ x in p..q, (x ^ 2)⁻¹ * Real.cos x|
      ≤ |q⁻¹ * -Real.cos q| + |p⁻¹ * -Real.cos p| + |∫ x in p..q, (x ^ 2)⁻¹ * Real.cos x| := by
        have := abs_sub (q⁻¹ * -Real.cos q - p⁻¹ * -Real.cos p) (∫ x in p..q, (x ^ 2)⁻¹ * Real.cos x)
        have := abs_sub (q⁻¹ * -Real.cos q) (p⁻¹ * -Real.cos p)
        linarith
    _ ≤ 2 * p⁻¹ := by linarith

lemma exists_lim : ∃ c : ℝ, Tendsto S atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  refine ⟨max 1 (4 / ε), fun n hn => ?_⟩
  have h1 : (0:ℝ) < max 1 (4 / ε) := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [Real.dist_eq]
  calc |S n - S (max 1 (4 / ε))| ≤ 2 / max 1 (4 / ε) := tail h1 hn
    _ < ε := by
      rw [div_lt_iff₀ h1]
      have : 4 / ε ≤ max 1 (4 / ε) := le_max_right _ _
      rw [div_le_iff₀ hε] at this
      linarith

/-- The Dirichlet constant (equal to π/2, not needed). -/
def c : ℝ := Classical.choose exists_lim

lemma tendsto_c : Tendsto S atTop (𝓝 c) := Classical.choose_spec exists_lim

lemma S_near_c {z : ℝ} (hz : 0 < z) : |S z - c| ≤ 2 / z := by
  have h : Tendsto (fun q => |S q - S z|) atTop (𝓝 (|c - S z|)) :=
    (tendsto_c.sub_const _).abs
  rw [abs_sub_comm]
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop z] with q hq
  exact tail hz hq

lemma S_one_ge : Real.sin 1 ≤ S 1 := by
  unfold S
  have : ∫ u in (0:ℝ)..1, Real.cos u = Real.sin 1 := by simp [integral_cos]
  rw [← this]
  apply integral_mono_on zero_le_one (Real.continuous_cos.intervalIntegrable _ _)
    (sinc_intInt _ _)
  intro x hx
  apply Real.cos_le_sinc
  rw [abs_of_nonneg hx.1]
  have := Real.pi_gt_three
  linarith [hx.2]

lemma S_pi_ge : S 1 ≤ S π := by
  have h := S_sub 1 π
  have : 0 ≤ ∫ u in (1:ℝ)..π, Real.sinc u := by
    apply integral_nonneg (by linarith [Real.pi_gt_three])
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le one_pos hx.1
    rw [Real.sinc_of_ne_zero hx0.ne']
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx0.le hx.2) hx0.le
  linarith

lemma c_pos : 0 < c := by
  have h1 := S_near_c Real.pi_pos
  have h2 := S_one_ge
  have h3 := S_pi_ge
  have h4 := Real.sin_gt_sub_cube one_pos
  have h5 := Real.pi_gt_three
  have h6 : 2 / π < 2 / 3 := div_lt_div_of_pos_left two_pos (by norm_num) h5
  have := (abs_le.mp h1).2
  norm_num at h4
  linarith


/-- `φ(x) = (e^{ix} - 1)/(ix)`, written so as to be visibly continuous. -/
def phi (x : ℝ) : ℂ :=
  (Real.sinc x : ℂ) + Complex.I * ((Real.sin (x / 2) * Real.sinc (x / 2) : ℝ) : ℂ)

lemma phi_cont : Continuous phi := by
  unfold phi
  have h2 : Continuous (fun x : ℝ => x / 2) := continuous_id.div_const 2
  exact (Complex.continuous_ofReal.comp Real.continuous_sinc).add
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((Real.continuous_sin.comp h2).mul (Real.continuous_sinc.comp h2))))

lemma phi_zero : phi 0 = 1 := by simp [phi]

lemma phi_add_neg (x : ℝ) : phi x + phi (-x) = 2 * (Real.sinc x : ℂ) := by
  unfold phi
  rw [Real.sinc_neg, neg_div, Real.sinc_neg, Real.sin_neg]
  push_cast
  ring

lemma cos_half (x : ℝ) : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_sq_add_sin_sq (x / 2)
  have h2 : Real.cos x = Real.cos (2 * (x / 2)) := by ring_nf
  rw [h2, Real.cos_two_mul]
  linarith

lemma phi_eq {x : ℝ} (hx : x ≠ 0) :
    phi x = (Complex.exp (Complex.I * x) - 1) / (Complex.I * x) := by
  have hx2 : x / 2 ≠ 0 := by positivity
  have hI : Complex.I * (x : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hx)
  rw [eq_div_iff hI, mul_comm Complex.I (x : ℂ), Complex.exp_mul_I]
  unfold phi
  rw [Real.sinc_of_ne_zero hx, Real.sinc_of_ne_zero hx2]
  have hc := cos_half x
  have hcC : Complex.cos (x : ℂ) = 1 - 2 * (Real.sin (x / 2) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_cos, hc]; push_cast; ring
  rw [hcC, ← Complex.ofReal_sin]
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

lemma S_neg (z : ℝ) : S (-z) = - S z := by
  unfold S
  have : ∫ u in (0:ℝ)..(-z), Real.sinc u = ∫ u in (0:ℝ)..(-z), Real.sinc (-u) := by
    simp_rw [Real.sinc_neg]
  rw [this, integral_comp_neg, neg_neg, neg_zero, integral_symm]

lemma int_sinc_symm (z : ℝ) : ∫ u in (-z)..z, Real.sinc u = 2 * S z := by
  rw [← integral_add_adjacent_intervals (b := 0) (sinc_intInt _ _) (sinc_intInt _ _)]
  have : ∫ u in (-z)..0, Real.sinc u = ∫ u in (-z)..0, Real.sinc (-u) := by
    simp_rw [Real.sinc_neg]
  rw [this, integral_comp_neg, neg_neg, neg_zero]
  unfold S; ring

lemma G_eq (z : ℝ) : ∫ x in (-z)..z, phi x = 2 * (S z : ℂ) := by
  have hint : IntervalIntegrable phi volume (-z) z := phi_cont.intervalIntegrable _ _
  have hint' : IntervalIntegrable (fun x => phi (-x)) volume (-z) z :=
    (phi_cont.comp continuous_neg).intervalIntegrable _ _
  have h1 : ∫ x in (-z)..z, phi (-x) = ∫ x in (-z)..z, phi x := by
    rw [integral_comp_neg, neg_neg]
  have h2 : (∫ x in (-z)..z, phi x) + ∫ x in (-z)..z, phi (-x)
      = 2 * ((∫ x in (-z)..z, Real.sinc x : ℝ) : ℂ) := by
    rw [← integral_add hint hint']
    simp_rw [phi_add_neg]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [h1, int_sinc_symm] at h2
  push_cast at h2
  linear_combination h2 / 2

lemma I_beta (T β : ℝ) : ∫ t in (-T)..T, (β : ℂ) * phi (t * β) = 2 * (S (T * β) : ℂ) := by
  have : ∫ t in (-T)..T, (β : ℂ) * phi (t * β) = β • ∫ t in (-T)..T, phi (β * t) := by
    rw [← intervalIntegral.integral_smul]
    apply integral_congr; intro t _
    simp only [Complex.real_smul, mul_comm t β]
  rw [this, smul_integral_comp_mul_left, mul_neg, G_eq, mul_comm β T]

lemma P1 {t : ℝ} (ht : t ≠ 0) (β : ℝ) :
    (β : ℂ) * phi (t * β) = (Complex.exp (Complex.I * ((t * β : ℝ) : ℂ)) - 1) / (Complex.I * t) := by
  rcases eq_or_ne β 0 with hβ | hβ
  · subst hβ; simp
  · have htβ : t * β ≠ 0 := mul_ne_zero ht hβ
    rw [phi_eq htβ]
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
    push_cast
    field_simp

lemma shift (t b a y : ℝ) :
    Complex.exp (Complex.I * ((t * (-y) : ℝ) : ℂ)) * ((b : ℂ) * phi (t * b) - (a : ℂ) * phi (t * a))
      = ((b - y : ℝ) : ℂ) * phi (t * (b - y)) - ((a - y : ℝ) : ℂ) * phi (t * (a - y)) := by
  rcases eq_or_ne t 0 with ht | ht
  · subst ht; simp [phi_zero]
  · rw [P1 ht, P1 ht, P1 ht, P1 ht]
    have hb : Complex.exp (Complex.I * ((t * (b - y) : ℝ) : ℂ))
        = Complex.exp (Complex.I * ((t * (-y) : ℝ) : ℂ)) * Complex.exp (Complex.I * ((t * b : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have ha : Complex.exp (Complex.I * ((t * (a - y) : ℝ) : ℂ))
        = Complex.exp (Complex.I * ((t * (-y) : ℝ) : ℂ)) * Complex.exp (Complex.I * ((t * a : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hb, ha]
    ring

lemma npow_eq {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    npow n t = Complex.exp (Complex.I * ((t * (-Real.log n) : ℝ) : ℂ)) := by
  unfold npow
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n)]
  congr 1
  push_cast
  ring


lemma majorant_cont {D : ℝ} (hD : 0 < D) : Continuous (fun t : ℝ => D / (1 + D * |t|)) := by
  apply continuous_const.div (continuous_const.add (continuous_const.mul continuous_abs))
  intro t; have := mul_nonneg hD.le (abs_nonneg t)
  show 1 + D * |t| ≠ 0
  exact ne_of_gt (by linarith)

lemma majorant_half {D T : ℝ} (hD : 0 < D) (hT : 0 ≤ T) :
    ∫ t in (0:ℝ)..T, D / (1 + D * |t|) = Real.log (1 + D * T) := by
  have hc : ∫ t in (0:ℝ)..T, D / (1 + D * |t|) = ∫ t in (0:ℝ)..T, D / (1 + D * t) := by
    apply integral_congr; intro t ht
    rw [Set.uIcc_of_le hT] at ht
    simp only [abs_of_nonneg ht.1]
  rw [hc]
  have hpos : ∀ t ∈ Set.uIcc 0 T, 0 < 1 + D * t := by
    intro t ht; rw [Set.uIcc_of_le hT] at ht; have := ht.1; positivity
  rw [integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (1 + D * t))]
  · simp
  · intro t ht
    have h1 : HasDerivAt (fun t => 1 + D * t) D t := by
      simpa using ((hasDerivAt_id t).const_mul D).const_add 1
    exact h1.log (hpos t ht).ne'
  · apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    intro t ht; exact (hpos t ht).ne'

lemma majorant_int {D T : ℝ} (hD : 0 < D) (hT : 0 ≤ T) :
    ∫ t in (-T)..T, D / (1 + D * |t|) = 2 * Real.log (1 + D * T) := by
  have hi := fun a b => (majorant_cont hD).intervalIntegrable (μ := volume) a b
  rw [← integral_add_adjacent_intervals (b := 0) (hi _ _) (hi _ _)]
  have : ∫ t in (-T)..0, D / (1 + D * |t|) = ∫ t in (-T)..0, D / (1 + D * |-t|) := by
    simp_rw [abs_neg]
  rw [this, integral_comp_neg (f := fun t => D / (1 + D * |t|)), neg_neg, neg_zero,
    majorant_half hD hT]
  ring

lemma aux_ineq {E D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (h2 : E ≤ 2) (h1 : E ≤ τ * D) :
    E / τ ≤ 4 * (D / (1 + D * τ)) := by
  have hden : 0 < 1 + D * τ := by positivity
  rw [div_le_iff₀ hτ, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hden]
  have h3 : E * (D * τ) ≤ 2 * (D * τ) := mul_le_mul_of_nonneg_right h2 (by positivity)
  nlinarith

lemma w_norm {a b : ℝ} (hab : a < b) (t : ℝ) :
    ‖((((4 * c)⁻¹ : ℝ) : ℂ) * ((b : ℂ) * phi (t * b) - (a : ℂ) * phi (t * a)))‖
      ≤ (b - a) / (1 + (b - a) * |t|) / c := by
  have hc := c_pos
  have hD : 0 < b - a := by linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have key : ‖(b : ℂ) * phi (t * b) - (a : ℂ) * phi (t * a)‖ ≤ 4 * ((b - a) / (1 + (b - a) * |t|)) := by
    rcases eq_or_ne t 0 with ht | ht
    · subst ht
      simp only [zero_mul, phi_zero, mul_one, abs_zero, mul_zero, add_zero, div_one]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
      linarith
    · rw [P1 ht, P1 ht, div_sub_div_same, sub_sub_sub_cancel_right]
      set E := ‖Complex.exp (Complex.I * ((t * b : ℝ) : ℂ)) - Complex.exp (Complex.I * ((t * a : ℝ) : ℂ))‖
      have hE2 : E ≤ 2 := by
        calc E ≤ ‖Complex.exp (Complex.I * ((t * b : ℝ) : ℂ))‖ + ‖Complex.exp (Complex.I * ((t * a : ℝ) : ℂ))‖ :=
              norm_sub_le _ _
          _ = 2 := by rw [Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal]; norm_num
      have hEt : E ≤ |t| * (b - a) := by
        have he : Complex.exp (Complex.I * ((t * b : ℝ) : ℂ)) - Complex.exp (Complex.I * ((t * a : ℝ) : ℂ))
            = Complex.exp (Complex.I * ((t * a : ℝ) : ℂ)) * (Complex.exp (Complex.I * ((t * (b - a) : ℝ) : ℂ)) - 1) := by
          rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
        have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * (b - a))
        simp only [E]
        rw [he, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
        calc _ ≤ ‖t * (b - a)‖ := this
          _ = |t| * (b - a) := by rw [Real.norm_eq_abs, abs_mul, abs_of_pos hD]
      have htpos : 0 < |t| := abs_pos.mpr ht
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact aux_ineq hD htpos hE2 hEt
  calc (4 * c)⁻¹ * ‖(b : ℂ) * phi (t * b) - (a : ℂ) * phi (t * a)‖
      ≤ (4 * c)⁻¹ * (4 * ((b - a) / (1 + (b - a) * |t|))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = (b - a) / (1 + (b - a) * |t|) / c := by field_simp

lemma sep {X u v : ℝ} (hX : 0 < X) (hu : 0 < u) (hv : 0 < v) (hu5 : u ≤ 5 * X) (hv5 : v ≤ 5 * X)
    (huv : 1 / 2 ≤ |u - v|) : 1 / (10 * X) ≤ |Real.log u - Real.log v| := by
  have gen : ∀ p q : ℝ, 0 < p → 0 < q → q ≤ 5 * X → p + 1 / 2 ≤ q →
      1 / (10 * X) ≤ Real.log q - Real.log p := by
    intro p q hp hq hq5 hpq
    have h1 := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne'] at h1
    have h2 : p / q ≤ 1 - 1 / (10 * X) := by
      rw [div_le_iff₀ hq]
      have : q / (10 * X) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have e : (1 - 1 / (10 * X)) * q = q - q / (10 * X) := by ring
      rw [e]; linarith
    linarith
  rcases le_or_gt u v with h | h
  · rw [abs_of_nonpos (by linarith)] at huv
    rw [abs_sub_comm, abs_of_nonneg (by
      have := gen u v hu hv hv5 (by linarith); have : 0 < 1 / (10 * X) := by positivity
      linarith)]
    exact gen u v hu hv hv5 (by linarith)
  · rw [abs_of_pos (by linarith)] at huv
    rw [abs_of_nonneg (by
      have := gen v u hv hu hu5 (by linarith); have : 0 < 1 / (10 * X) := by positivity
      linarith)]
    exact gen v u hv hu hu5 (by linarith)

lemma near {X z : ℝ} (hX : 0 < X) (hz : X / 10 ≤ |z|) :
    (0 < z → |S z - c| ≤ 20 / X) ∧ (z < 0 → |S z + c| ≤ 20 / X) := by
  constructor
  · intro h
    rw [abs_of_pos h] at hz
    refine (S_near_c h).trans ?_
    rw [div_le_div_iff₀ h hX]; linarith
  · intro h
    rw [abs_of_neg h] at hz
    have h' : 0 < -z := by linarith
    have := S_near_c h'
    rw [S_neg] at this
    rw [show S z + c = -(-S z - c) by ring, abs_neg]
    refine this.trans ?_
    rw [div_le_div_iff₀ h' hX]; linarith

lemma fin_bound {X s1 s2 p : ℝ} (hX : 0 < X)
    (h : |2 * c * p - (s1 - s2)| ≤ 40 / X) : |p - (s1 - s2) / (2 * c)| ≤ 20 / c / X := by
  have hc := c_pos
  have e : p - (s1 - s2) / (2 * c) = (2 * c * p - (s1 - s2)) / (2 * c) := by field_simp
  rw [e, abs_div, abs_of_pos (show (0:ℝ) < 2 * c by positivity), div_le_iff₀ (by positivity)]
  calc _ ≤ 40 / X := h
    _ = 20 / c / X * (2 * c) := by field_simp; ring

end PerronKernelAux


lemma PerronKernelAux.phib_cont (β : ℝ) : Continuous (fun t : ℝ => (β : ℂ) * PerronKernelAux.phi (t * β)) :=
  continuous_const.mul (PerronKernelAux.phi_cont.comp (continuous_id.mul continuous_const))

open PerronKernelAux in
theorem perron_kernel : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ L U : ℕ, 1 ≤ L → L ≤ U → (U : ℝ) ≤ 2 * X →
    ∃ w : ℝ → ℂ, IntervalIntegrable w MeasureTheory.volume (-(X ^ 2)) (X ^ 2) ∧
      (∫ t in (-(X ^ 2))..(X ^ 2), ‖w t‖) ≤ C * Real.log (2 * X) ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 4 * X →
        ‖(if L ≤ n ∧ n ≤ U then (1 : ℂ) else 0) - ∫ t in (-(X ^ 2))..(X ^ 2), w t * npow n t‖ ≤ C / X := by
  have hc := c_pos
  refine ⟨20 / c, by positivity, ?_⟩
  intro X hX L U hL hLU hU
  have hX0 : 0 < X := by linarith
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLUr : (L : ℝ) ≤ U := by exact_mod_cast hLU
  set A' : ℝ := (L : ℝ) - 1 / 2 with hA'
  set B' : ℝ := (U : ℝ) + 1 / 2 with hB'
  have hA'pos : 0 < A' := by rw [hA']; linarith
  have hAB : A' < B' := by rw [hA', hB']; linarith
  set a := Real.log A' with ha
  set b := Real.log B' with hb
  have hab : a < b := Real.log_lt_log hA'pos hAB
  have hD : 0 < b - a := by linarith
  set T : ℝ := X ^ 2 with hT
  have hT0 : 0 ≤ T := by positivity
  have hwc : Continuous (fun t : ℝ => (((4 * c)⁻¹ : ℝ) : ℂ) * ((b : ℂ) * phi (t * b) - (a : ℂ) * phi (t * a))) :=
    continuous_const.mul ((continuous_const.mul (phi_cont.comp (continuous_id.mul continuous_const))).sub
      (continuous_const.mul (phi_cont.comp (continuous_id.mul continuous_const))))
  refine ⟨fun t => (((4 * c)⁻¹ : ℝ) : ℂ) * ((b : ℂ) * phi (t * b) - (a : ℂ) * phi (t * a)),
    hwc.intervalIntegrable _ _, ?_, ?_⟩
  · -- L¹ bound
    have hle : (∫ t in (-T)..T, ‖(((4 * c)⁻¹ : ℝ) : ℂ) * ((b : ℂ) * phi (t * b) - (a : ℂ) * phi (t * a))‖)
        ≤ ∫ t in (-T)..T, (b - a) / (1 + (b - a) * |t|) / c := by
      apply intervalIntegral.integral_mono_on (by linarith) (hwc.norm.intervalIntegrable _ _)
        (((majorant_cont hD).div_const c).intervalIntegrable _ _)
      intro t _
      exact w_norm hab t
    rw [intervalIntegral.integral_div, majorant_int hD hT0] at hle
    -- bound log (1 + D T)
    have hDle : b - a ≤ 4 * X := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < B') hA'pos)
      rw [Real.log_div (by linarith) hA'pos.ne'] at h1
      have h2 : B' / A' ≤ 4 * X + 1 := by
        rw [div_le_iff₀ hA'pos, hB', hA']; nlinarith
      linarith
    have hlog : Real.log (1 + (b - a) * T) ≤ 3 * Real.log (2 * X) := by
      have e3 : 3 * Real.log (2 * X) = Real.log ((2 * X) ^ 3) := by rw [Real.log_pow]; norm_num
      rw [e3]
      apply Real.log_le_log (by positivity)
      rw [hT]
      have : (b - a) * X ^ 2 ≤ 4 * X * X ^ 2 := mul_le_mul_of_nonneg_right hDle (by positivity)
      nlinarith
    have hlog0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    calc _ ≤ 2 * Real.log (1 + (b - a) * T) / c := hle
      _ ≤ 2 * (3 * Real.log (2 * X)) / c := by gcongr
      _ ≤ 20 / c * Real.log (2 * X) := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hc.le
        nlinarith
  · intro n hn1 hn4
    set y := Real.log n with hy
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    -- the integral
    have hint : (∫ t in (-T)..T, (((4 * c)⁻¹ : ℝ) : ℂ) * ((b : ℂ) * phi (t * b) - (a : ℂ) * phi (t * a)) * npow n t)
        = (((S (T * (b - y)) - S (T * (a - y))) / (2 * c) : ℝ) : ℂ) := by
      have hcg : ∀ t, (((4 * c)⁻¹ : ℝ) : ℂ) * ((b : ℂ) * phi (t * b) - (a : ℂ) * phi (t * a)) * npow n t
          = (((4 * c)⁻¹ : ℝ) : ℂ) * (((b - y : ℝ) : ℂ) * phi (t * (b - y)) - ((a - y : ℝ) : ℂ) * phi (t * (a - y))) := by
        intro t
        rw [npow_eq hn1, ← shift t b a y]
        ring
      simp_rw [hcg]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        ((phib_cont (b - y)).intervalIntegrable _ _) ((phib_cont (a - y)).intervalIntegrable _ _),
        I_beta, I_beta]
      push_cast
      field_simp
      ring
    rw [hint]
    -- separation
    have hn5 : (n : ℝ) ≤ 5 * X := by linarith
    have hsepB : 1 / (10 * X) ≤ |b - y| := by
      rw [abs_sub_comm]
      apply sep hX0 (by linarith) (by linarith) hn5 (by rw [hB']; linarith)
      rcases le_or_gt n U with h | h
      · have : (n : ℝ) ≤ U := by exact_mod_cast h
        rw [hB', abs_of_nonpos (by linarith)]; linarith
      · have : (U : ℝ) + 1 ≤ n := by exact_mod_cast h
        rw [hB', abs_of_nonneg (by linarith)]; linarith
    have hsepA : 1 / (10 * X) ≤ |a - y| := by
      rw [abs_sub_comm]
      apply sep hX0 (by linarith) hA'pos hn5 (by rw [hA']; linarith)
      rcases lt_or_ge n L with h | h
      · have : (n : ℝ) + 1 ≤ L := by exact_mod_cast h
        rw [hA', abs_of_nonpos (by linarith)]; linarith
      · have : (L : ℝ) ≤ n := by exact_mod_cast h
        rw [hA', abs_of_nonneg (by linarith)]; linarith
    have hbig : ∀ β : ℝ, 1 / (10 * X) ≤ |β| → X / 10 ≤ |T * β| := by
      intro β hβ
      rw [abs_mul, abs_of_nonneg hT0, hT]
      have : X ^ 2 * (1 / (10 * X)) = X / 10 := by field_simp
      rw [← this]
      exact mul_le_mul_of_nonneg_left hβ (by positivity)
    obtain ⟨hB1, hB2⟩ := near hX0 (hbig _ hsepB)
    obtain ⟨hA1, hA2⟩ := near hX0 (hbig _ hsepA)
    have hTpos : 0 < T := by positivity
    have h40 : 40 / X = 2 * (20 / X) := by ring
    have hite : (if L ≤ n ∧ n ≤ U then (1 : ℂ) else 0)
        = ((if L ≤ n ∧ n ≤ U then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      split_ifs <;> simp
    rw [hite, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, div_div]
    rw [show 20 / (c * X) = 20 / c / X by rw [div_div]]
    apply fin_bound hX0
    split_ifs with hin
    · obtain ⟨h1, h2⟩ := hin
      have hy1 : a < y := Real.log_lt_log hA'pos (by
        have : (L : ℝ) ≤ n := by exact_mod_cast h1
        rw [hA']; linarith)
      have hy2 : y < b := Real.log_lt_log (by linarith) (by
        have : (n : ℝ) ≤ U := by exact_mod_cast h2
        rw [hB']; linarith)
      have e1 := hB1 (mul_pos hTpos (by linarith))
      have e2 := hA2 (mul_neg_of_pos_of_neg hTpos (by linarith))
      rw [abs_le] at e1 e2 ⊢
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, h40]
    · rcases not_and_or.mp hin with h | h
      · have hy1 : y < a := Real.log_lt_log (by linarith) (by
          have : (n : ℝ) + 1 ≤ L := by exact_mod_cast (Nat.lt_of_not_le h)
          rw [hA']; linarith)
        have e1 := hB1 (mul_pos hTpos (by linarith))
        have e2 := hA1 (mul_pos hTpos (by linarith))
        rw [abs_le] at e1 e2 ⊢
        constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, h40]
      · have hy1 : b < y := Real.log_lt_log (by linarith) (by
          have : (U : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.lt_of_not_le h)
          rw [hB']; linarith)
        have e1 := hB2 (mul_neg_of_pos_of_neg hTpos (by linarith))
        have e2 := hA2 (mul_neg_of_pos_of_neg hTpos (by linarith))
        rw [abs_le] at e1 e2 ⊢
        constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, h40]

end DigitSums.H1
