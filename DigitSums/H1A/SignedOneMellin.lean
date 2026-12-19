import Mathlib
/-!
# Trapezoid weights, their Mellin transforms, and the smoothed Perron identity (`SignedOneMellin`)

v4.3 l. 1062: "convolve the endpoints with a smooth positive kernel at scale `h` ... Two
integrations by parts bound the Mellin transform".  We use the trapezoid (convolution of the
indicator of an interval with a box kernel), whose Mellin transform is explicit:

`W(s) = (a^{s+1} - (a+h)^{s+1} - (b-h)^{s+1} + b^{s+1}) / (h s (s+1))`.

* `mellin_trap` : `mellin (trap a b h) s = Wc a b h s` for `Re s > 0`;
* `Wc_norm_le_trivial`, `Wc_norm_le_decay` : the two bounds used in the contour argument;
* `perron_trap` : for bounded coefficients `f` and `c > 1`,
  `Σ_n f n · trap(n) = (2π)⁻¹ ∫ W(c+it) LSeries f (c+it) dt`.
-/

namespace SignedOne

open Complex MeasureTheory Set Filter

noncomputable section

/-- Positive part. -/
def ramp (x : ℝ) : ℝ := max x 0

/-- Trapezoid: `0` off `[a,b]`, linear on `[a,a+h]` and `[b-h,b]`, `1` on `[a+h,b-h]`. -/
def trap (a b h : ℝ) (u : ℝ) : ℝ :=
  (ramp (u - a) - ramp (u - a - h) - ramp (u - (b - h)) + ramp (u - b)) / h

/-- Its Mellin transform (closed form). -/
def Wc (a b h : ℝ) (s : ℂ) : ℂ :=
  ((a : ℂ) ^ (s + 1) - ((a + h : ℝ) : ℂ) ^ (s + 1) - ((b - h : ℝ) : ℂ) ^ (s + 1) +
    (b : ℂ) ^ (s + 1)) / (h * s * (s + 1))

section trapValues

variable {a b h : ℝ} (hh : 0 < h) (hab : a + 2 * h ≤ b)
include hh hab

lemma trap_of_le {u : ℝ} (hu : u ≤ a) : trap a b h u = 0 := by
  unfold trap ramp
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith)]; simp

lemma trap_of_ge {u : ℝ} (hu : b ≤ u) : trap a b h u = 0 := by
  unfold trap ramp
  rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith)]; field_simp; ring

lemma trap_up {u : ℝ} (h1 : a ≤ u) (h2 : u ≤ a + h) : trap a b h u = (u - a) / h := by
  unfold trap ramp
  rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith)]; ring

lemma trap_mid {u : ℝ} (h1 : a + h ≤ u) (h2 : u ≤ b - h) : trap a b h u = 1 := by
  unfold trap ramp
  rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith)]; field_simp; ring

lemma trap_down {u : ℝ} (h1 : b - h ≤ u) (h2 : u ≤ b) : trap a b h u = (b - u) / h := by
  unfold trap ramp
  rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_right (by linarith)]; ring

lemma trap_nonneg (u : ℝ) : 0 ≤ trap a b h u := by
  rcases le_or_gt u a with h1 | h1
  · rw [trap_of_le hh hab h1]
  rcases le_or_gt u (a + h) with h2 | h2
  · rw [trap_up hh hab h1.le h2]; exact div_nonneg (by linarith) hh.le
  rcases le_or_gt u (b - h) with h3 | h3
  · rw [trap_mid hh hab h2.le h3]; norm_num
  rcases le_or_gt u b with h4 | h4
  · rw [trap_down hh hab h3.le h4]; exact div_nonneg (by linarith) hh.le
  · rw [trap_of_ge hh hab h4.le]

lemma trap_le_one (u : ℝ) : trap a b h u ≤ 1 := by
  rcases le_or_gt u a with h1 | h1
  · rw [trap_of_le hh hab h1]; norm_num
  rcases le_or_gt u (a + h) with h2 | h2
  · rw [trap_up hh hab h1.le h2, div_le_one hh]; linarith
  rcases le_or_gt u (b - h) with h3 | h3
  · rw [trap_mid hh hab h2.le h3]
  rcases le_or_gt u b with h4 | h4
  · rw [trap_down hh hab h3.le h4, div_le_one hh]; linarith
  · rw [trap_of_ge hh hab h4.le]; norm_num

end trapValues

lemma continuous_ramp : Continuous ramp := continuous_id.max continuous_const

lemma continuous_trap (a b h : ℝ) : Continuous (trap a b h) := by
  unfold trap
  refine Continuous.div_const ?_ _
  have c := continuous_ramp
  fun_prop

/-! ## The Mellin transform -/

lemma cpow_succ_real {u : ℝ} (hu : 0 < u) (s : ℂ) : (u : ℂ) ^ (s + 1) = u * (u : ℂ) ^ s := by
  rw [cpow_add _ _ (by exact_mod_cast hu.ne'), cpow_one, mul_comm]

lemma cpow_pred_mul {u : ℝ} (hu : 0 < u) (s : ℂ) : (u : ℂ) ^ (s - 1) * u = (u : ℂ) ^ s := by
  have := cpow_succ_real hu (s - 1)
  rw [sub_add_cancel] at this; rw [this]; ring

theorem mellin_trap {a b h : ℝ} (ha : 0 < a) (hh : 0 < h) (hab : a + 2 * h ≤ b) {s : ℂ}
    (hs : 0 < s.re) : mellin (fun u => ((trap a b h u : ℝ) : ℂ)) s = Wc a b h s := by
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  set f : ℝ → ℂ := fun u => (u : ℂ) ^ (s - 1) • ((trap a b h u : ℝ) : ℂ) with hf
  unfold mellin
  -- restrict to `Ioc a b`
  have hsub : Ioc a b ⊆ Ioi 0 := fun u hu => lt_trans ha hu.1
  have hzero : ∀ u ∈ Ioi (0 : ℝ) \ Ioc a b, f u = 0 := by
    intro u hu
    simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and_or, not_lt, not_le] at hu
    rcases hu.2 with h1 | h1
    · simp [hf, trap_of_le hh hab h1]
    · simp [hf, trap_of_ge hh hab h1.le]
  change ∫ u in Ioi 0, f u = _
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub hzero,
    ← intervalIntegral.integral_of_le (by linarith)]
  -- continuity on `[a,b]`
  have hcont : ContinuousOn f (Icc a b) := by
    show ContinuousOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * ((trap a b h u : ℝ) : ℂ)) (Icc a b)
    apply ContinuousOn.mul
    · intro u hu
      exact (continuousAt_ofReal_cpow_const _ _ (Or.inr (by linarith [hu.1]))).continuousWithinAt
    · exact (Complex.continuous_ofReal.comp (continuous_trap a b h)).continuousOn
  have hii : ∀ x y, a ≤ x → x ≤ y → y ≤ b → IntervalIntegrable f volume x y := by
    intro x y hx hxy hy
    exact (hcont.mono (by rw [uIcc_of_le hxy]; exact Icc_subset_Icc hx hy)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a + h)
      (hii _ _ le_rfl (by linarith) (by linarith)) (hii _ _ (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (a := a + h) (b := b - h)
      (hii _ _ (by linarith) (by linarith) (by linarith)) (hii _ _ (by linarith) (by linarith) le_rfl)]
  have hnz : ∀ x y : ℝ, 0 < x → x ≤ y → (0 : ℝ) ∉ uIcc x y := by
    intro x y hx hxy h0; rw [uIcc_of_le hxy] at h0; linarith [h0.1]
  have hI : ∀ (r : ℂ) (x y : ℝ), 0 < x → x ≤ y →
      IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ r) volume x y :=
    fun r x y hx hxy => intervalIntegral.intervalIntegrable_cpow (Or.inr (hnz x y hx hxy))
  have hcp : ∀ (r : ℂ) (x y : ℝ), 0 < x → x ≤ y → r ≠ -1 →
      ∫ u in x..y, (u : ℂ) ^ r = ((y : ℂ) ^ (r + 1) - (x : ℂ) ^ (r + 1)) / (r + 1) :=
    fun r x y hx hxy hr => integral_cpow (Or.inr ⟨hr, hnz x y hx hxy⟩)
  have hsn1 : s ≠ -1 := fun h0 => hs1 (by rw [h0]; ring)
  have hs1n1 : s - 1 ≠ -1 := fun h0 => hs0 (by linear_combination h0)
  have hpos : ∀ u ∈ uIcc a b, 0 < u := fun u hu => by
    rw [uIcc_of_le (by linarith)] at hu; linarith [hu.1]
  -- piece 1
  have hp1 : ∫ u in a..a + h, f u = (1 / h) * ((∫ u in a..a + h, (u : ℂ) ^ s) -
      a * ∫ u in a..a + h, (u : ℂ) ^ (s - 1)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hI _ _ _ ha (by linarith)) ((hI _ _ _ ha (by linarith)).const_mul _),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by linarith)] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    simp only [hf, smul_eq_mul, trap_up hh hab hu.1 hu.2]
    rw [← cpow_pred_mul hu0 s]
    push_cast
    field_simp
  -- piece 2
  have hp2 : ∫ u in a + h..b - h, f u = ∫ u in a + h..b - h, (u : ℂ) ^ (s - 1) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by linarith)] at hu
    simp only [hf, smul_eq_mul, trap_mid hh hab hu.1 hu.2]; simp
  -- piece 3
  have hp3 : ∫ u in b - h..b, f u = (1 / h) * (b * (∫ u in b - h..b, (u : ℂ) ^ (s - 1)) -
      ∫ u in b - h..b, (u : ℂ) ^ s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hI _ _ _ (by linarith) (by linarith)).const_mul _) (hI _ _ _ (by linarith) (by linarith)),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by linarith)] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    simp only [hf, smul_eq_mul, trap_down hh hab hu.1 hu.2]
    rw [← cpow_pred_mul hu0 s]
    push_cast
    field_simp
  rw [hp1, hp2, hp3,
    hcp s a (a + h) ha (by linarith) hsn1, hcp (s - 1) a (a + h) ha (by linarith) hs1n1,
    hcp (s - 1) (a + h) (b - h) (by linarith) (by linarith) hs1n1,
    hcp (s - 1) (b - h) b (by linarith) (by linarith) hs1n1,
    hcp s (b - h) b (by linarith) (by linarith) hsn1]
  simp only [sub_add_cancel]
  unfold Wc
  rw [cpow_succ_real ha, cpow_succ_real (by linarith : 0 < a + h),
    cpow_succ_real (by linarith : 0 < b - h), cpow_succ_real (by linarith : 0 < b)]
  generalize (a : ℂ) ^ s = A
  generalize ((a + h : ℝ) : ℂ) ^ s = A'
  generalize ((b - h : ℝ) : ℂ) ^ s = B'
  generalize (b : ℂ) ^ s = B
  push_cast
  field_simp
  ring

/-! ## Bounds for `Wc` -/

/-- Trivial bound from the integral: `‖W(s)‖ ≤ (b-a) (a^{σ-1} + b^{σ-1})`. -/
theorem Wc_norm_le_trivial {a b h : ℝ} (ha : 0 < a) (hh : 0 < h) (hab : a + 2 * h ≤ b) {s : ℂ}
    (hs : 0 < s.re) : ‖Wc a b h s‖ ≤ (b - a) * (a ^ (s.re - 1) + b ^ (s.re - 1)) := by
  rw [← mellin_trap ha hh hab hs]
  unfold mellin
  have hsub : Ioc a b ⊆ Ioi 0 := fun u hu => lt_trans ha hu.1
  set f : ℝ → ℂ := fun u => (u : ℂ) ^ (s - 1) • ((trap a b h u : ℝ) : ℂ) with hf
  have hzero : ∀ u ∈ Ioi (0 : ℝ) \ Ioc a b, f u = 0 := by
    intro u hu
    simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and_or, not_lt, not_le] at hu
    rcases hu.2 with h1 | h1
    · simp [hf, trap_of_le hh hab h1]
    · simp [hf, trap_of_ge hh hab h1.le]
  change ‖∫ u in Ioi 0, f u‖ ≤ _
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub hzero,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hbound : ∀ u ∈ Set.uIoc a b, ‖f u‖ ≤ a ^ (s.re - 1) + b ^ (s.re - 1) := by
    intro u hu
    rw [uIoc_of_le (by linarith)] at hu
    have hu0 : 0 < u := lt_trans ha hu.1
    simp only [hf, smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (trap_nonneg hh hab u)]
    have ht := trap_le_one hh hab u
    have hpow : u ^ (s - 1).re ≤ a ^ (s.re - 1) + b ^ (s.re - 1) := by
      simp only [sub_re, one_re]
      rcases le_or_gt 0 (s.re - 1) with he | he
      · have := Real.rpow_le_rpow hu0.le hu.2 he
        have : 0 ≤ a ^ (s.re - 1) := Real.rpow_nonneg ha.le _
        linarith
      · have := Real.rpow_le_rpow_of_nonpos ha hu.1.le he.le
        have : 0 ≤ b ^ (s.re - 1) := Real.rpow_nonneg (by linarith) _
        linarith
    calc u ^ (s - 1).re * trap a b h u ≤ u ^ (s - 1).re * 1 :=
          mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hu0.le _)
      _ ≤ _ := by rw [mul_one]; exact hpow
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_nonneg (by linarith)] at this
  linarith

/-- Decay bound: `‖W(s)‖ ≤ 4 b^{σ+1} / (h ‖s‖ ‖s+1‖)` for `σ ≥ 0`. -/
theorem Wc_norm_le_decay {a b h : ℝ} (ha : 0 < a) (hh : 0 < h) (hab : a + 2 * h ≤ b) {s : ℂ}
    (hs : 0 < s.re) : ‖Wc a b h s‖ ≤ 4 * b ^ (s.re + 1) / (h * ‖s‖ * ‖s + 1‖) := by
  unfold Wc
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs
  have hs1 : ‖s + 1‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; intro h0; have := congrArg Complex.re h0; simp at this; linarith
  rw [norm_div]
  have hden : ‖(h : ℂ) * s * (s + 1)‖ = h * ‖s‖ * ‖s + 1‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  rw [hden]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hp : ∀ x : ℝ, 0 < x → x ≤ b → ‖(x : ℂ) ^ (s + 1)‖ ≤ b ^ (s.re + 1) := by
    intro x hx hxb
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp only [add_re, one_re]
    exact Real.rpow_le_rpow hx.le hxb (by linarith)
  have h1 := hp a ha (by linarith)
  have h2 := hp (a + h) (by linarith) (by linarith)
  have h3 := hp (b - h) (by linarith) (by linarith)
  have h4 := hp b (by linarith) le_rfl
  calc _ ≤ ‖(a : ℂ) ^ (s + 1)‖ + ‖((a + h : ℝ) : ℂ) ^ (s + 1)‖ + ‖((b - h : ℝ) : ℂ) ^ (s + 1)‖ +
        ‖(b : ℂ) ^ (s + 1)‖ := by
        refine le_trans (norm_add_le _ _) ?_
        gcongr
        refine le_trans (norm_sub_le _ _) ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ _ := by linarith

/-! ## Holomorphy, vertical bound, Perron identity -/

theorem Wc_differentiableOn (a b h : ℝ) (ha : 0 < a) (hh : 0 < h) (hab : a + 2 * h ≤ b) :
    DifferentiableOn ℂ (Wc a b h) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs : 0 < s.re := hs
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hc : ∀ x : ℝ, 0 < x → DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ (s + 1)) s :=
    fun x hx => (differentiableAt_id.add_const 1).const_cpow (Or.inl (by exact_mod_cast hx.ne'))
  have hN : DifferentiableAt ℂ (fun s : ℂ => (a : ℂ) ^ (s + 1) - ((a + h : ℝ) : ℂ) ^ (s + 1) -
      ((b - h : ℝ) : ℂ) ^ (s + 1) + (b : ℂ) ^ (s + 1)) s :=
    (((hc a ha).sub (hc (a + h) (by linarith))).sub (hc (b - h) (by linarith))).add
      (hc b (by linarith))
  have hD : DifferentiableAt ℂ (fun s : ℂ => (h : ℂ) * s * (s + 1)) s :=
    ((differentiableAt_const _).mul differentiableAt_id).mul (differentiableAt_id.add_const 1)
  have hne : (h : ℂ) * s * (s + 1) ≠ 0 := mul_ne_zero (mul_ne_zero hhc hs0) hs1
  exact (hN.div hD hne).differentiableWithinAt

lemma one_add_sq_le_norm_mul {c y : ℝ} (hc : 1 ≤ c) :
    1 + y ^ 2 ≤ ‖(c : ℂ) + y * I‖ * ‖(c : ℂ) + y * I + 1‖ := by
  have h1 : ‖(c : ℂ) + y * I‖ = Real.sqrt (c ^ 2 + y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp; ring_nf
  have h2 : ‖(c : ℂ) + y * I + 1‖ = Real.sqrt ((c + 1) ^ 2 + y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp; ring_nf
  rw [h1, h2]
  have e1 : Real.sqrt (1 + y ^ 2) ≤ Real.sqrt (c ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have e2 : Real.sqrt (1 + y ^ 2) ≤ Real.sqrt ((c + 1) ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have e3 : Real.sqrt (1 + y ^ 2) * Real.sqrt (1 + y ^ 2) = 1 + y ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  calc 1 + y ^ 2 = Real.sqrt (1 + y ^ 2) * Real.sqrt (1 + y ^ 2) := e3.symm
    _ ≤ _ := mul_le_mul e1 e2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem Wc_vert_le {a b h : ℝ} (ha : 0 < a) (hh : 0 < h) (hab : a + 2 * h ≤ b) {c : ℝ}
    (hc : 1 ≤ c) (y : ℝ) :
    ‖Wc a b h ((c : ℂ) + y * I)‖ ≤ 4 * b ^ (c + 1) / h * (1 + y ^ 2)⁻¹ := by
  have hre : ((c : ℂ) + y * I).re = c := by simp
  have := Wc_norm_le_decay ha hh hab (s := (c : ℂ) + y * I) (by rw [hre]; linarith)
  rw [hre] at this
  refine this.trans ?_
  have hpos : 0 < 1 + y ^ 2 := by positivity
  have hm := one_add_sq_le_norm_mul (y := y) hc
  have hNpos : 0 < ‖(c : ℂ) + y * I‖ * ‖(c : ℂ) + y * I + 1‖ := lt_of_lt_of_le hpos hm
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by rw [mul_assoc]; exact mul_pos hh hNpos)
    (by positivity)]
  have hb : 0 ≤ 4 * b ^ (c + 1) := by have : 0 ≤ b := by linarith
                                      positivity
  calc 4 * b ^ (c + 1) * h = 4 * b ^ (c + 1) * (1 + y ^ 2)⁻¹ * (h * (1 + y ^ 2)) := by
        field_simp
    _ ≤ 4 * b ^ (c + 1) * (1 + y ^ 2)⁻¹ * (h * (‖(c : ℂ) + y * I‖ * ‖(c : ℂ) + y * I + 1‖)) := by
        gcongr
    _ = _ := by ring

theorem Wc_vert_integrable {a b h : ℝ} (ha : 0 < a) (hh : 0 < h) (hab : a + 2 * h ≤ b) {c : ℝ}
    (hc : 1 ≤ c) : Integrable (fun y : ℝ => Wc a b h ((c : ℂ) + y * I)) := by
  have hcont : Continuous (fun y : ℝ => Wc a b h ((c : ℂ) + y * I)) := by
    have hd := Wc_differentiableOn a b h ha hh hab
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hmem : (c : ℂ) + y * I ∈ {s : ℂ | 0 < s.re} := by simp; linarith
    have hdiff := (hd _ hmem).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem)
    exact hdiff.continuousAt.comp (f := fun y : ℝ => (c : ℂ) + y * I) (by fun_prop)
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (4 * b ^ (c + 1) / h))
    hcont.aestronglyMeasurable (Eventually.of_forall fun y => Wc_vert_le ha hh hab hc y)

/-- **Smoothed Perron identity.** -/
theorem perron_trap (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) {a b h c : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hab : a + 2 * h ≤ b) (hc : 1 < c) :
    ∑' n : ℕ, f n * ((trap a b h n : ℝ) : ℂ) =
      (1 / (2 * Real.pi)) * ∫ y : ℝ, Wc a b h ((c : ℂ) + y * I) * LSeries f ((c : ℂ) + y * I) := by
  set w : ℝ → ℂ := fun u => ((trap a b h u : ℝ) : ℂ) with hw
  set W : ℝ → ℂ := fun y => Wc a b h ((c : ℂ) + y * I) with hW
  have hWint : Integrable W := Wc_vert_integrable ha hh hab hc.le
  have hre : ∀ y : ℝ, ((c : ℂ) + y * I).re = c := fun y => by simp
  -- Mellin inversion at each `n ≥ 1`
  have hconv : MellinConvergent w c := by
    unfold MellinConvergent
    have h1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((c : ℂ) - 1) • w t) (Icc a b) := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      show ContinuousOn (fun t : ℝ => (t : ℂ) ^ ((c : ℂ) - 1) * ((trap a b h t : ℝ) : ℂ)) (Icc a b)
      apply ContinuousOn.mul
      · intro u hu
        exact (continuousAt_ofReal_cpow_const _ _ (Or.inr (by linarith [hu.1]))).continuousWithinAt
      · exact (Complex.continuous_ofReal.comp (continuous_trap a b h)).continuousOn
    refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun u hu => ?_
    simp only [Set.mem_sdiff, mem_Ioi, mem_Icc, not_and_or, not_le] at hu
    rcases hu.2 with h2 | h2
    · simp [hw, trap_of_le hh hab h2.le]
    · simp [hw, trap_of_ge hh hab h2.le]
  have hvert : VerticalIntegrable (mellin w) c := by
    unfold VerticalIntegrable
    refine hWint.congr (Eventually.of_forall fun y => ?_)
    simp only [hW]
    rw [mellin_trap ha hh hab (by rw [hre]; linarith)]
  have hinv : ∀ n : ℕ, 1 ≤ n → w n =
      (1 / (2 * Real.pi)) * ∫ y : ℝ, (n : ℂ) ^ (-((c : ℂ) + y * I)) * W y := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have := mellinInv_mellin_eq c w hn0 hconv hvert
      ((Complex.continuous_ofReal.comp (continuous_trap a b h)).continuousAt)
    rw [← this]
    unfold mellinInv
    have hint : (∫ y : ℝ, (((n : ℝ) : ℂ)) ^ (-((c : ℂ) + y * I)) • mellin w ((c : ℂ) + y * I)) =
        ∫ y : ℝ, (n : ℂ) ^ (-((c : ℂ) + y * I)) * W y := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      simp only [smul_eq_mul, hW]
      rw [mellin_trap ha hh hab (by rw [hre]; linarith)]
      push_cast; rfl
    rw [hint, Complex.real_smul]
    push_cast; ring
  -- termwise
  set F : ℕ → ℝ → ℂ := fun n y => LSeries.term f ((c : ℂ) + y * I) n * W y with hF
  have hterm : ∀ n : ℕ, f n * w n = (1 / (2 * Real.pi)) * ∫ y : ℝ, F n y := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : w ((0 : ℕ) : ℝ) = 0 := by
        simp only [hw]; rw [trap_of_le hh hab (by simp; linarith)]; simp
      rw [h0]; simp [hF]
    · have e1 : ∀ y : ℝ, F n y = f n * ((n : ℂ) ^ (-((c : ℂ) + y * I)) * W y) := by
        intro y
        simp only [hF, LSeries.term_of_ne_zero hn.ne', cpow_neg, div_eq_mul_inv]
        ring
      have e2 : (∫ y : ℝ, F n y) = f n * ∫ y : ℝ, (n : ℂ) ^ (-((c : ℂ) + y * I)) * W y := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall e1)
      rw [hinv n hn, e2]
      ring
  have hFn : ∀ n : ℕ, ∀ y : ℝ, ‖F n y‖ ≤ (n : ℝ) ^ (-c) * ‖W y‖ := by
    intro n y
    simp only [hF, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; exact Real.rpow_nonneg le_rfl _
    · rw [LSeries.norm_term_eq, ite_eq_right hn.ne', hre]
      calc ‖f n‖ / (n : ℝ) ^ c ≤ 1 / (n : ℝ) ^ c := div_le_div_of_nonneg_right (hf n) (by positivity)
        _ = (n : ℝ) ^ (-c) := by rw [Real.rpow_neg (by positivity), one_div]
  have hFint : ∀ n, Integrable (F n) := by
    intro n
    have hcont : Continuous (fun y : ℝ => LSeries.term f ((c : ℂ) + y * I) n) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [LSeries.term_zero]; exact continuous_const
      · simp only [LSeries.term_of_ne_zero hn.ne']
        have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        apply Continuous.div continuous_const
        · exact Continuous.const_cpow (by fun_prop) (Or.inl hn0)
        · intro y; exact cpow_ne_zero_iff.mpr (Or.inl hn0)
    exact Integrable.mono' (hWint.norm.const_mul _) (hcont.aestronglyMeasurable.mul hWint.1)
      (Eventually.of_forall (hFn n))
  have hsumc : Summable (fun n : ℕ => (n : ℝ) ^ (-c)) := Real.summable_nat_rpow.mpr (by linarith)
  have hFsum : Summable (fun n => ∫ y, ‖F n y‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) (fun n => ?_)
      (hsumc.mul_right (∫ y, ‖W y‖))
    rw [← integral_const_mul] 
    exact integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
      (hWint.norm.const_mul _) (Eventually.of_forall (hFn n))
  have hswap := integral_tsum_of_summable_integral_norm hFint hFsum
  have hLS : ∀ y : ℝ, ∑' n, F n y = Wc a b h ((c : ℂ) + y * I) * LSeries f ((c : ℂ) + y * I) := by
    intro y
    show ∑' n, LSeries.term f ((c : ℂ) + y * I) n * W y = _
    rw [tsum_mul_right, LSeries, mul_comm]
  show ∑' n : ℕ, f n * w n = _
  simp_rw [hterm]
  rw [tsum_mul_left, hswap]
  congr 1
  exact integral_congr_ae (Eventually.of_forall hLS)

end

end SignedOne

#print axioms SignedOne.mellin_trap
#print axioms SignedOne.perron_trap
