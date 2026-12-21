import DigitSums.H4P.SpecD5.Window

/-!
# H4P.SpecD5.TIB_Gallagher — the local `L²` (Gallagher-type) step of `cor:typeI-bilinear`

Paper 4 v8, App. L, proof of `cor:typeI-bilinear` (l.1592–1598): for `|α - θ| ≤ 1/(2V)` the
short-window kernel is bounded below, and the local `L²` integral of a trigonometric sum is
controlled by the `ℓ²` norm of its length-`H` window sums.

We replace the paper's Plancherel-on-`ℝ` argument by a discrete one with the same output
(constant `4` instead of `π²/9`):
* the kernel `K(α) = ∑_{h<H} e(-m(α-θ)h)` has `‖K‖ ≥ H/2` when `3mH ≤ V` (`cos ≥ 1/2` on `[-π/3, π/3]`);
* `F·K = ∑_x c_x e(αmx)` with `c_x = ∑_{h<H} z̃(x+h) e(θmh)` (exact reindexing);
* since `1/V ≤ 1/m`, the arc lies in one period of `α ↦ e(αmx)`, and Parseval on that period gives
  `∫ ‖F‖² ≤ (4/H²)(1/m) ∑_x ‖c_x‖²`.
-/

open Finset MeasureTheory intervalIntegral

namespace H4P.SpecD5.TIB

open H4P.SpecHL H4P.SpecD5

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e; rw [← Complex.exp_conj]; congr 1
  rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]; push_cast; ring

lemma e_zero : e 0 = 1 := by simp [e]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma e_re (x : ℝ) : (e x).re = Real.cos (2 * Real.pi * x) := by
  unfold e
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

lemma continuous_e : Continuous e := by
  unfold e; fun_prop

/-- `∫_a^{a+1/m} e(α m k) dα = [k = 0]/m`. -/
lemma integral_e_period (a : ℝ) (m : ℕ) (hm : 1 ≤ m) (k : ℤ) :
    ∫ α in a..a + 1 / m, e (α * ((m : ℝ) * k)) = if k = 0 then ((1 / m : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp [e_zero]
  · have hm0 : (m : ℝ) ≠ 0 := by positivity
    set c : ℂ := 2 * Real.pi * Complex.I * ((m : ℝ) * k : ℝ) with hc
    have hc0 : c ≠ 0 := by
      rw [hc]
      have : ((m : ℝ) * k : ℝ) ≠ 0 := mul_ne_zero hm0 (by exact_mod_cast hk)
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
      push_cast
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero) (mul_ne_zero hm' hk')
    have hfun : (fun α : ℝ => e (α * ((m : ℝ) * k))) = fun α : ℝ => Complex.exp (c * α) := by
      funext α; unfold e; rw [hc]; push_cast; ring_nf
    rw [hfun, integral_exp_mul_complex hc0]
    have : Complex.exp (c * ((a + 1 / m : ℝ) : ℂ)) = Complex.exp (c * a) := by
      have h1 : c * ((a + 1 / m : ℝ) : ℂ) = c * a + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
        rw [hc]; push_cast; field_simp
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [this, sub_self, zero_div]

/-- Expansion `‖∑ c_x e(α m x)‖² = ∑∑ c_x \bar c_y e(α m (x-y))`. -/
lemma normsq_expand (T : Finset ℤ) (c : ℤ → ℂ) (m : ℕ) (α : ℝ) :
    ((‖∑ x ∈ T, c x * e (α * ((m : ℝ) * x))‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ T, ∑ y ∈ T, c x * (starRingEnd ℂ) (c y) * e (α * ((m : ℝ) * ((x - y : ℤ) : ℝ))) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [map_mul, conj_e]
  have : α * ((m : ℝ) * ((x - y : ℤ) : ℝ)) = α * ((m : ℝ) * x) + -(α * ((m : ℝ) * y)) := by
    push_cast; ring
  rw [this, e_add]; ring

/-- **Parseval on one period.** `∫_a^{a+1/m} ‖∑_{x∈T} c_x e(αmx)‖² dα = (1/m) ∑ ‖c_x‖²`. -/
theorem parseval_period (T : Finset ℤ) (c : ℤ → ℂ) (m : ℕ) (hm : 1 ≤ m) (a : ℝ) :
    ∫ α in a..a + 1 / m, ‖∑ x ∈ T, c x * e (α * ((m : ℝ) * x))‖ ^ 2 =
      (1 / m) * ∑ x ∈ T, ‖c x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hint : ∀ x y : ℤ, IntervalIntegrable
      (fun α : ℝ => c x * (starRingEnd ℂ) (c y) * e (α * ((m : ℝ) * ((x - y : ℤ) : ℝ))))
      MeasureTheory.volume a (a + 1 / m) := by
    intro x y
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (continuous_e.comp (by fun_prop))
  have h1 : ((∫ α in a..a + 1 / m, ‖∑ x ∈ T, c x * e (α * ((m : ℝ) * x))‖ ^ 2 : ℝ) : ℂ) =
      ∫ α in a..a + 1 / m, ∑ x ∈ T, ∑ y ∈ T,
        c x * (starRingEnd ℂ) (c y) * e (α * ((m : ℝ) * ((x - y : ℤ) : ℝ))) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr (fun α _ => normsq_expand T c m α)
  have hcont : ∀ x : ℤ, Continuous (fun α : ℝ => ∑ y ∈ T,
      c x * (starRingEnd ℂ) (c y) * e (α * ((m : ℝ) * ((x - y : ℤ) : ℝ)))) := fun x =>
    continuous_finsetSum _ (fun y _ => continuous_const.mul (continuous_e.comp (by fun_prop)))
  rw [h1, intervalIntegral.integral_finsetSum (fun x _ => (hcont x).intervalIntegrable _ _)]
  have h2 : ∀ x ∈ T, (∫ α in a..a + 1 / m, ∑ y ∈ T,
        c x * (starRingEnd ℂ) (c y) * e (α * ((m : ℝ) * ((x - y : ℤ) : ℝ)))) =
      ((1 / m : ℝ) : ℂ) * (((‖c x‖ ^ 2 : ℝ)) : ℂ) := by
    intro x hx
    rw [intervalIntegral.integral_finsetSum (fun y _ => hint x y)]
    have h3 : ∀ y ∈ T, (∫ α in a..a + 1 / m,
        c x * (starRingEnd ℂ) (c y) * e (α * ((m : ℝ) * ((x - y : ℤ) : ℝ)))) =
        if x = y then ((1 / m : ℝ) : ℂ) * (((‖c x‖ ^ 2 : ℝ)) : ℂ) else 0 := by
      intro y _
      rw [intervalIntegral.integral_const_mul, integral_e_period a m hm]
      by_cases hxy : x = y
      · subst hxy; simp only [sub_self, if_true]
        rw [Complex.ofReal_pow, ← Complex.mul_conj']; ring
      · have : x - y ≠ 0 := sub_ne_zero.2 hxy
        simp [this, hxy]
    rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq T x, if_pos hx]
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  push_cast; ring

/-- Short-window kernel lower bound: if `|t|·H ≤ 1/6` then `‖∑_{h<H} e(-th)‖ ≥ H/2`. -/
lemma kernel_lb (H : ℕ) (t : ℝ) (ht : |t| * H ≤ 1 / 6) :
    (H : ℝ) / 2 ≤ ‖∑ h ∈ range H, e (-(t * h))‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  have hterm : ∀ h ∈ range H, (1 : ℝ) / 2 ≤ (e (-(t * h))).re := by
    intro h hh
    rw [e_re]
    have hhH : (h : ℝ) ≤ H := by exact_mod_cast (Finset.mem_range.1 hh).le
    have h1 : |t * h| ≤ 1 / 6 := by
      rw [abs_mul, Nat.abs_cast]
      exact le_trans (mul_le_mul_of_nonneg_left hhH (abs_nonneg t)) ht
    have h2 : |2 * Real.pi * -(t * h)| ≤ Real.pi / 3 := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h2
  calc (H : ℝ) / 2 = ∑ h ∈ range H, (1 : ℝ) / 2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum hterm

/-- Extension by zero. -/
noncomputable def zt (S : Finset ℤ) (z : ℤ → ℂ) (y : ℤ) : ℂ := if y ∈ S then z y else 0

lemma shift_sum (S T : Finset ℤ) (z f : ℤ → ℂ) (h : ℤ) (hT : ∀ n ∈ S, n - h ∈ T) :
    ∑ n ∈ S, z n * f (n - h) = ∑ x ∈ T, zt S z (x + h) * f x := by
  unfold zt
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun n => n - h) (fun x => x + h) ?_ ?_ ?_ ?_ ?_
  · intro n hn; simp only [Finset.mem_coe, Finset.mem_filter] at hn ⊢
    exact ⟨hT n hn, by simpa using hn⟩
  · intro x hx; simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢; exact hx.2
  · intro n _; simp
  · intro x _; simp
  · intro n _; simp

/-- `F(α)·K(α) = ∑_x c_x e(αmx)` with `c_x = ∑_{h<H} z̃(x+h) e(θmh)`. -/
lemma reindex (S T : Finset ℤ) (z : ℤ → ℂ) (H m : ℕ) (hT : ∀ n ∈ S, ∀ h < H, n - (h : ℤ) ∈ T)
    (α θ : ℝ) :
    (∑ n ∈ S, z n * e (α * ((m : ℝ) * n))) * ∑ h ∈ range H, e (-(((m : ℝ) * (α - θ)) * h)) =
      ∑ x ∈ T, (∑ h ∈ range H, zt S z (x + h) * e ((θ * m) * h)) * e (α * ((m : ℝ) * x)) := by
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  have hR : ∑ x ∈ T, (∑ h ∈ range H, zt S z (x + h) * e ((θ * m) * h)) * e (α * ((m : ℝ) * x)) =
      ∑ h ∈ range H, ∑ x ∈ T, zt S z (x + h) * e ((θ * m) * h) * e (α * ((m : ℝ) * x)) := by
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  rw [hR]
  refine Finset.sum_congr rfl (fun h hh => ?_)
  have hT' : ∀ n ∈ S, n - (h : ℤ) ∈ T := fun n hn => hT n hn h (Finset.mem_range.1 hh)
  calc ∑ n ∈ S, z n * e (α * ((m : ℝ) * n)) * e (-(((m : ℝ) * (α - θ)) * h))
      = ∑ n ∈ S, z n * (fun x : ℤ => e ((θ * m) * h) * e (α * ((m : ℝ) * x))) (n - (h : ℤ)) := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        simp only
        rw [mul_assoc, ← e_add, ← e_add]
        congr 2; push_cast; ring
    _ = ∑ x ∈ T, zt S z (x + (h : ℤ)) * (fun x : ℤ => e ((θ * m) * h) * e (α * ((m : ℝ) * x))) x :=
        shift_sum S T z (fun x : ℤ => e ((θ * m) * h) * e (α * ((m : ℝ) * x))) (h : ℤ) hT'
    _ = _ := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp only; push_cast; ring

/-- **Local `L²` bound (Gallagher step).** If `3mH ≤ V` and `T` contains every `n - h`
(`n ∈ S`, `h < H`), then
`∫_{|α-θ| ≤ 1/(2V)} ‖∑_{n∈S} z_n e(αmn)‖² ≤ (4/(mH²)) ∑_{x∈T} ‖∑_{h<H} z̃(x+h) e(θmh)‖²`. -/
theorem gallagher (S T : Finset ℤ) (z : ℤ → ℂ) (m H : ℕ) (hm : 1 ≤ m) (hH : 1 ≤ H)
    (V θ : ℝ) (hV : 3 * (m : ℝ) * H ≤ V) (hT : ∀ n ∈ S, ∀ h < H, n - (h : ℤ) ∈ T) :
    ∫ α in Set.Icc (θ - 1 / (2 * V)) (θ + 1 / (2 * V)), ‖∑ n ∈ S, z n * e (α * ((m : ℝ) * n))‖ ^ 2
      ≤ 4 / ((m : ℝ) * (H : ℝ) ^ 2) *
          ∑ x ∈ T, ‖∑ h ∈ range H, zt S z (x + h) * e ((θ * m) * h)‖ ^ 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hV0 : 0 < V := by nlinarith
  set δ := 1 / (2 * V) with hδ
  set c : ℤ → ℂ := fun x => ∑ h ∈ range H, zt S z (x + h) * e ((θ * m) * h) with hc
  set F : ℝ → ℂ := fun α => ∑ n ∈ S, z n * e (α * ((m : ℝ) * n)) with hF
  set G : ℝ → ℂ := fun α => ∑ x ∈ T, c x * e (α * ((m : ℝ) * x)) with hG
  have hFc : Continuous (fun α => ‖F α‖ ^ 2) :=
    (continuous_finsetSum _ (fun n _ => continuous_const.mul
      (continuous_e.comp (by fun_prop)))).norm.pow 2
  have hGc : Continuous (fun α => ‖G α‖ ^ 2) :=
    (continuous_finsetSum _ (fun n _ => continuous_const.mul
      (continuous_e.comp (by fun_prop)))).norm.pow 2
  -- pointwise
  have hpt : ∀ α ∈ Set.Icc (θ - δ) (θ + δ), ‖F α‖ ^ 2 ≤ 4 / (H : ℝ) ^ 2 * ‖G α‖ ^ 2 := by
    intro α hα
    have hαθ : |α - θ| ≤ δ := abs_sub_le_iff.2 ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have ht : |(m : ℝ) * (α - θ)| * H ≤ 1 / 6 := by
      rw [abs_mul, Nat.abs_cast]
      have : (m : ℝ) * |α - θ| * H ≤ m * δ * H := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hαθ (by positivity)
      refine le_trans this ?_
      rw [hδ, show (m : ℝ) * (1 / (2 * V)) * H = (3 * m * H) / (6 * V) by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hK := kernel_lb H ((m : ℝ) * (α - θ)) ht
    have hGFK : G α = F α * ∑ h ∈ range H, e (-(((m : ℝ) * (α - θ)) * h)) :=
      (reindex S T z H m hT α θ).symm
    have hnorm : ‖G α‖ = ‖F α‖ * ‖∑ h ∈ range H, e (-(((m : ℝ) * (α - θ)) * h))‖ := by
      rw [hGFK, norm_mul]
    have h2 : ‖F α‖ * ((H : ℝ) / 2) ≤ ‖G α‖ := by
      rw [hnorm]; exact mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    have hH0 : (0 : ℝ) < H := by linarith
    have h3 := mul_self_le_mul_self (by positivity) h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg (F α), norm_nonneg (G α)]
  have hstep1 : ∫ α in Set.Icc (θ - δ) (θ + δ), ‖F α‖ ^ 2 ≤
      ∫ α in Set.Icc (θ - δ) (θ + δ), 4 / (H : ℝ) ^ 2 * ‖G α‖ ^ 2 :=
    setIntegral_mono_on (hFc.integrableOn_Icc) ((continuous_const.mul hGc).integrableOn_Icc)
      measurableSet_Icc hpt
  have hsub : Set.Icc (θ - δ) (θ + δ) ⊆ Set.Icc (θ - δ) (θ - δ + 1 / m) := by
    apply Set.Icc_subset_Icc le_rfl
    have : 2 * δ ≤ 1 / m := by
      rw [hδ, show 2 * (1 / (2 * V)) = 1 / V by field_simp]
      apply one_div_le_one_div_of_le (by positivity); nlinarith
    linarith
  have hstep2 : ∫ α in Set.Icc (θ - δ) (θ + δ), ‖G α‖ ^ 2 ≤
      ∫ α in Set.Icc (θ - δ) (θ - δ + 1 / m), ‖G α‖ ^ 2 :=
    setIntegral_mono_set hGc.integrableOn_Icc
      (Filter.Eventually.of_forall (fun α => by positivity)) (Filter.Eventually.of_forall hsub)
  have hstep3 : ∫ α in Set.Icc (θ - δ) (θ - δ + 1 / m), ‖G α‖ ^ 2 =
      (1 / m) * ∑ x ∈ T, ‖c x‖ ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by
      have : (0 : ℝ) ≤ 1 / m := by positivity
      linarith)]
    exact parseval_period T c m hm (θ - δ)
  rw [MeasureTheory.integral_const_mul] at hstep1
  calc ∫ α in Set.Icc (θ - δ) (θ + δ), ‖F α‖ ^ 2
      ≤ 4 / (H : ℝ) ^ 2 * ∫ α in Set.Icc (θ - δ) (θ + δ), ‖G α‖ ^ 2 := hstep1
    _ ≤ 4 / (H : ℝ) ^ 2 * ((1 / m) * ∑ x ∈ T, ‖c x‖ ^ 2) := by
        rw [← hstep3]; exact mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = 4 / ((m : ℝ) * (H : ℝ) ^ 2) * ∑ x ∈ T, ‖c x‖ ^ 2 := by
        field_simp

end H4P.SpecD5.TIB
