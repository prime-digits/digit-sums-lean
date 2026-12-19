import DigitSums.H1.SH.Defs
/-!
# `lem:mellin-sd` (Paper 1 v4.3): Mellin transform of the smoothed interval weight

For `F(x) = w_I(x) e(βx)`, `w_I(x) = ϱ((x-L)/Δ) ϱ((U'-x)/Δ)`, `Δ = N^{1-δ}`,
`[L, U'] ⊆ [N, 2N]`, `F̃(t) = ∫_0^∞ F(x) x^{it-1} dx` (`mellinT F t`):

* (a) Mellin inversion `F(x) = (2π)⁻¹ ∫ F̃(t) x^{-it} dt` for every `x > 0`;
* (b) `|F̃(t)| ≤ C T^{-1/2}`, `T = 1 + N|β|` (weighted first/second derivative tests,
  Titchmarsh Lemmas 4.2 and 4.4 taken as hypotheses `C6_FirstDerivTest`, `C6_SecondDerivTest`);
* (c) `|F̃(t)| ≤ C_A N^{-A} (1+|t|)^{-2}` for `|t| ≥ T1 = N^{2δ}(1 + 8πN|β|)`
  (`k`-fold integration by parts with `D u = x (u/(t + 2πβx))'`, `k = ⌈A/δ⌉ + 4`).

`IsStep` (in `Defs.lean`) is a `C^∞` monotone step (`ContDiff ℝ ∞`); `IsStepC` below is the same
structure, kept as the working name; `isStepC_smoothTransition` shows it is satisfiable.
-/

open MeasureTheory Complex Set Filter Topology
open scoped ContDiff

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec (e)


/-- The intended hypothesis: a `C^∞` monotone step. -/
structure IsStepC (ϱ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ϱ
  mono : Monotone ϱ
  zero : ∀ x ≤ 0, ϱ x = 0
  one : ∀ x, 1 ≤ x → ϱ x = 1

theorem IsStep.isStepC {ϱ : ℝ → ℝ} (h : IsStep ϱ) : IsStepC ϱ :=
  ⟨h.smooth, h.mono, h.zero, h.one⟩

/-- `IsStepC` is satisfiable: Mathlib's smooth transition function is a `C^∞` step. -/
theorem isStepC_smoothTransition : IsStepC Real.smoothTransition :=
  ⟨Real.smoothTransition.contDiff, Real.smoothTransition.monotone,
    fun _ hx => Real.smoothTransition.zero_of_nonpos hx,
    fun _ hx => Real.smoothTransition.one_of_one_le hx⟩

namespace IsStepC

variable {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ)
include hϱ

lemma nonneg (y : ℝ) : 0 ≤ ϱ y := by
  rcases le_total y 0 with h | h
  · rw [hϱ.zero y h]
  · rw [← hϱ.zero 0 le_rfl]; exact hϱ.mono h

lemma le_one (y : ℝ) : ϱ y ≤ 1 := by
  rcases le_total y 1 with h | h
  · rw [← hϱ.one 1 le_rfl]; exact hϱ.mono h
  · rw [hϱ.one y h]

lemma abs_le_one (y : ℝ) : |ϱ y| ≤ 1 := by
  rw [abs_of_nonneg (hϱ.nonneg y)]; exact hϱ.le_one y

/-- Derivatives of order `≥ 1` vanish off `(0,1)`. -/
lemma iteratedDeriv_eq_zero {j : ℕ} (hj : 1 ≤ j) {y : ℝ} (hy : y ≤ 0 ∨ 1 ≤ y) :
    iteratedDeriv j ϱ y = 0 := by
  have hc : Continuous (iteratedDeriv j ϱ) := hϱ.smooth.continuous_iteratedDeriv j
    (by exact_mod_cast le_top)
  have hj0 : j ≠ 0 := by omega
  have hlo : ∀ z < 0, iteratedDeriv j ϱ z = 0 := by
    intro z hz
    have : ϱ =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds hz] with u hu using hϱ.zero u hu.le
    rw [this.iteratedDeriv_eq, iteratedDeriv_const]; simp [hj0]
  have hhi : ∀ z > 1, iteratedDeriv j ϱ z = 0 := by
    intro z hz
    have : ϱ =ᶠ[𝓝 z] fun _ => (1:ℝ) := by
      filter_upwards [Ioi_mem_nhds hz] with u hu using hϱ.one u hu.le
    rw [this.iteratedDeriv_eq, iteratedDeriv_const]; simp [hj0]
  have hcl : IsClosed {z | iteratedDeriv j ϱ z = 0} := isClosed_eq hc continuous_const
  rcases hy with hy | hy
  · have hsub : Iio (0:ℝ) ⊆ {z | iteratedDeriv j ϱ z = 0} := fun z hz => hlo z hz
    have := hcl.closure_subset_iff.mpr hsub
    rw [closure_Iio] at this
    exact this hy
  · have hsub : Ioi (1:ℝ) ⊆ {z | iteratedDeriv j ϱ z = 0} := fun z hz => hhi z hz
    have := hcl.closure_subset_iff.mpr hsub
    rw [closure_Ioi] at this
    exact this hy

lemma deriv_eq_zero {y : ℝ} (hy : y ≤ 0 ∨ 1 ≤ y) : deriv ϱ y = 0 := by
  have := hϱ.iteratedDeriv_eq_zero (j := 1) le_rfl hy
  simpa [iteratedDeriv_one] using this

/-- Every derivative of `ϱ` is bounded. -/
lemma exists_bound (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |iteratedDeriv j ϱ y| ≤ M := by
  have hc : Continuous (iteratedDeriv j ϱ) := hϱ.smooth.continuous_iteratedDeriv j
    (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 1, le_trans zero_le_one (le_max_right _ _), fun y => ?_⟩
  by_cases hy : y ∈ Icc (0:ℝ) 1
  · exact (hM y hy).trans (le_max_left _ _)
  · rcases j.eq_zero_or_pos with rfl | hj
    · simp only [iteratedDeriv_zero]
      exact (hϱ.abs_le_one y).trans (le_max_right _ _)
    · rw [hϱ.iteratedDeriv_eq_zero hj]
      · simp
      · simp only [mem_Icc, not_and_or, not_le] at hy
        rcases hy with h | h
        · exact Or.inl h.le
        · exact Or.inr h.le

/-- A single bound for all derivatives of order `≤ n`. -/
lemma exists_bound_le (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ n, ∀ y, |iteratedDeriv j ϱ y| ≤ M := by
  choose M hM0 hM using hϱ.exists_bound
  refine ⟨∑ j ∈ Finset.range (n + 1), M j, Finset.sum_nonneg (fun j _ => hM0 j), ?_⟩
  intro j hj y
  refine (hM j y).trans ?_
  exact Finset.single_le_sum (f := M) (fun i _ => hM0 i) (Finset.mem_range.mpr (by omega))

end IsStepC


/-- Leibniz, as an inequality, at a point of an open set where both factors are smooth. -/
lemma abs_iteratedDeriv_mul_le {f g : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S) {x : ℝ} (hx : x ∈ S) (n : ℕ) :
    |iteratedDeriv n (fun y => f y * g y) x| ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |iteratedDeriv i f x| *
        |iteratedDeriv (n - i) g x| := by
  have h := norm_iteratedFDerivWithin_mul_le (N := ∞) hf hg hS.uniqueDiffOn hx
    (n := n) (by exact_mod_cast le_top)
  simp only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at h
  rw [← iteratedDerivWithin_of_isOpen hS hx, ← Real.norm_eq_abs]
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [iteratedDerivWithin_of_isOpen hS hx, iteratedDerivWithin_of_isOpen hS hx,
    Real.norm_eq_abs, Real.norm_eq_abs]

/-- Leibniz with geometric bounds. -/
lemma abs_iteratedDeriv_mul_le_geom {f g : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S) {x : ℝ} (hx : x ∈ S) (n : ℕ)
    {A B q : ℝ} (_hq : 0 ≤ q)
    (hA : ∀ i ≤ n, |iteratedDeriv i f x| ≤ A * q ^ i)
    (hB : ∀ i ≤ n, |iteratedDeriv i g x| ≤ B * q ^ i) :
    |iteratedDeriv n (fun y => f y * g y) x| ≤ 2 ^ n * A * B * q ^ n := by
  refine (abs_iteratedDeriv_mul_le hS hf hg hx n).trans ?_
  have hB0 : 0 ≤ B := by
    have := hB 0 (Nat.zero_le _); simp at this; exact (abs_nonneg _).trans this
  have hterm : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |iteratedDeriv i f x| *
      |iteratedDeriv (n - i) g x| ≤ (n.choose i : ℝ) * (A * B * q ^ n) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := hA i hi'
    have h2 := hB (n - i) (Nat.sub_le _ _)
    have hA0 : 0 ≤ A * q ^ i := (abs_nonneg _).trans h1
    calc (n.choose i : ℝ) * |iteratedDeriv i f x| * |iteratedDeriv (n - i) g x|
        ≤ (n.choose i : ℝ) * (A * q ^ i) * (B * q ^ (n - i)) := by
          gcongr
      _ = (n.choose i : ℝ) * (A * B * q ^ n) := by
          rw [show q ^ n = q ^ i * q ^ (n - i) by rw [← pow_add, Nat.add_sub_cancel' hi']]
          ring
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  have : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [this]; ring

section W
variable {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ)
include hϱ

lemma wI_eq_zero {Δ L U' x : ℝ} (hΔ : 0 < Δ) (hx : x ≤ L ∨ U' ≤ x) : wI ϱ Δ L U' x = 0 := by
  unfold wI
  rcases hx with hx | hx
  · rw [hϱ.zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le), zero_mul]
  · rw [hϱ.zero ((U' - x) / Δ) (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le), mul_zero]

lemma wI_nonneg (Δ L U' x : ℝ) : 0 ≤ wI ϱ Δ L U' x := mul_nonneg (hϱ.nonneg _) (hϱ.nonneg _)

lemma wI_le_one (Δ L U' x : ℝ) : wI ϱ Δ L U' x ≤ 1 := by
  unfold wI
  calc ϱ ((x - L) / Δ) * ϱ ((U' - x) / Δ) ≤ 1 * 1 :=
        mul_le_mul (hϱ.le_one _) (hϱ.le_one _) (hϱ.nonneg _) zero_le_one
    _ = 1 := by norm_num

lemma wI_contDiff (Δ L U' : ℝ) : ContDiff ℝ ∞ (wI ϱ Δ L U') := by
  unfold wI
  exact (hϱ.smooth.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (hϱ.smooth.comp ((contDiff_const.sub contDiff_id).div_const _))

lemma wI_eq_one {Δ L U' x : ℝ} (hΔ : 0 < Δ) (h1 : L + Δ ≤ x) (h2 : x ≤ U' - Δ) :
    wI ϱ Δ L U' x = 1 := by
  unfold wI
  rw [hϱ.one _ ((one_le_div hΔ).mpr (by linarith)), hϱ.one _ ((one_le_div hΔ).mpr (by linarith)),
    one_mul]

lemma hasDerivAt_wI {Δ : ℝ} (L U' x : ℝ) :
    HasDerivAt (wI ϱ Δ L U')
      (deriv ϱ ((x - L) / Δ) * (1 / Δ) * ϱ ((U' - x) / Δ) +
        ϱ ((x - L) / Δ) * (deriv ϱ ((U' - x) / Δ) * (-1 / Δ))) x := by
  have hd : Differentiable ℝ ϱ := hϱ.smooth.differentiable (by simp)
  have h1 : HasDerivAt (fun y => (y - L) / Δ) (1 / Δ) x := by
    simpa using ((hasDerivAt_id x).sub_const L).div_const Δ
  have h2 : HasDerivAt (fun y => (U' - y) / Δ) (-1 / Δ) x := by
    simpa using ((hasDerivAt_id x).const_sub U').div_const Δ
  have := ((hd _).hasDerivAt.comp x h1).mul ((hd _).hasDerivAt.comp x h2)
  exact this

lemma abs_deriv_wI_le {M : ℝ} (hM : ∀ y, |deriv ϱ y| ≤ M) {Δ : ℝ} (hΔ : 0 < Δ) (L U' x : ℝ) :
    |deriv (wI ϱ Δ L U') x| ≤ 2 * M / Δ := by
  rw [(hasDerivAt_wI hϱ (Δ := Δ) L U' x).deriv]
  have ha := hϱ.nonneg ((x - L) / Δ); have hb := hϱ.le_one ((x - L) / Δ)
  have hc := hϱ.nonneg ((U' - x) / Δ); have hd := hϱ.le_one ((U' - x) / Δ)
  have e1 := hM ((x - L) / Δ); have e2 := hM ((U' - x) / Δ)
  have hΔi : 0 < 1 / Δ := by positivity
  calc |deriv ϱ ((x - L) / Δ) * (1 / Δ) * ϱ ((U' - x) / Δ) +
        ϱ ((x - L) / Δ) * (deriv ϱ ((U' - x) / Δ) * (-1 / Δ))|
      ≤ |deriv ϱ ((x - L) / Δ)| * (1 / Δ) * 1 + 1 * (|deriv ϱ ((U' - x) / Δ)| * (1 / Δ)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hΔi, abs_of_nonneg hc,
          abs_of_nonneg ha, show |(-1 / Δ)| = 1 / Δ by rw [neg_div, abs_neg, abs_of_pos hΔi]]
        gcongr
    _ ≤ M * (1 / Δ) * 1 + 1 * (M * (1 / Δ)) := by gcongr
    _ = 2 * M / Δ := by ring

lemma deriv_wI_eq_zero {Δ L U' x : ℝ} (hΔ : 0 < Δ) (h1 : L + Δ ≤ x) (h2 : x ≤ U' - Δ) :
    deriv (wI ϱ Δ L U') x = 0 := by
  rw [(hasDerivAt_wI hϱ (Δ := Δ) L U' x).deriv,
    hϱ.deriv_eq_zero (Or.inr ((one_le_div hΔ).mpr (by linarith))),
    hϱ.deriv_eq_zero (Or.inr ((one_le_div hΔ).mpr (by linarith)))]
  ring

/-- Derivative bounds for the weight: `|w^{(i)}| ≤ B Δ^{-i}`, `i ≤ n`. -/
lemma wI_iteratedDeriv_bound (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ Δ : ℝ, 0 < Δ → ∀ L U' : ℝ,
    ∀ i ≤ n, ∀ x, |iteratedDeriv i (wI ϱ Δ L U') x| ≤ B * Δ⁻¹ ^ i := by
  obtain ⟨M, hM0, hM⟩ := hϱ.exists_bound_le n
  refine ⟨2 ^ n * M * M, by positivity, fun Δ hΔ L U' i hi x => ?_⟩
  have hsm := hϱ.smooth
  set f1 : ℝ → ℝ := fun y => ϱ (Δ⁻¹ * y - L / Δ) with hf1
  set f2 : ℝ → ℝ := fun y => ϱ ((-Δ⁻¹) * y + U' / Δ) with hf2
  have hw : wI ϱ Δ L U' = fun y => f1 y * f2 y := by
    funext y; simp only [wI, hf1, hf2]; congr 1 <;> ring_nf
  have hc1 : ContDiff ℝ ∞ f1 :=
    hsm.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hc2 : ContDiff ℝ ∞ f2 :=
    hsm.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hb1 : ∀ j ≤ i, |iteratedDeriv j f1 x| ≤ M * Δ⁻¹ ^ j := by
    intro j hj
    have hg : ContDiff ℝ j (fun z => ϱ (z - L / Δ)) :=
      (hsm.comp (contDiff_id.sub contDiff_const)).of_le (by exact_mod_cast le_top)
    have := iteratedDeriv_comp_const_mul hg Δ⁻¹
    have e : f1 = fun y => (fun z => ϱ (z - L / Δ)) (Δ⁻¹ * y) := rfl
    rw [e, this, iteratedDeriv_comp_sub_const]
    simp only
    rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hΔ), mul_comm]
    gcongr
    exact hM j (hj.trans hi) _
  have hb2 : ∀ j ≤ i, |iteratedDeriv j f2 x| ≤ M * Δ⁻¹ ^ j := by
    intro j hj
    have hg : ContDiff ℝ j (fun z => ϱ (z + U' / Δ)) :=
      (hsm.comp (contDiff_id.add contDiff_const)).of_le (by exact_mod_cast le_top)
    have := iteratedDeriv_comp_const_mul hg (-Δ⁻¹)
    have e : f2 = fun y => (fun z => ϱ (z + U' / Δ)) ((-Δ⁻¹) * y) := rfl
    rw [e, this, iteratedDeriv_comp_add_const]
    simp only
    rw [abs_mul, abs_pow, abs_neg, abs_of_pos (inv_pos.mpr hΔ), mul_comm]
    gcongr
    exact hM j (hj.trans hi) _
  rw [hw]
  refine (abs_iteratedDeriv_mul_le_geom isOpen_univ hc1.contDiffOn hc2.contDiffOn
    (mem_univ x) i (by positivity) hb1 hb2).trans ?_
  have : (2:ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
  have hp : 0 ≤ Δ⁻¹ ^ i := by positivity
  calc 2 ^ i * M * M * Δ⁻¹ ^ i ≤ 2 ^ n * M * M * Δ⁻¹ ^ i := by gcongr

end W



/-- The phase `φ(x) = 2πβx + t log x`. -/
def ph (β t x : ℝ) : ℝ := 2 * Real.pi * β * x + t * Real.log x

lemma hasDerivAt_ph (β t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ph β t) (2 * Real.pi * β + t / x) x := by
  unfold ph
  have h1 : HasDerivAt (fun y => 2 * Real.pi * β * y) (2 * Real.pi * β) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * β)
  have h2 : HasDerivAt (fun y => t * Real.log y) (t * x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').const_mul t
  convert h1.add h2 using 1
  rw [div_eq_mul_inv]

lemma continuousOn_ph (β t : ℝ) : ContinuousOn (ph β t) (Ioi 0) := by
  unfold ph
  exact (continuousOn_const.mul continuousOn_id).add
    (continuousOn_const.mul (Real.continuousOn_log.mono fun x hx => ne_of_gt hx))

/-- The integrand `x^{it-1} F(x)` for `x > 0`. -/
lemma cpow_mul_Fw {ϱ : ℝ → ℝ} (Δ L U' β t : ℝ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ ((t : ℂ) * I - 1) • Fw ϱ Δ L U' β x =
      ((wI ϱ Δ L U' x / x : ℝ) : ℂ) * Complex.exp (I * (ph β t x : ℂ)) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [smul_eq_mul, Complex.cpow_def]
  simp only [hx0, ↓reduceIte]
  rw [← Complex.ofReal_log hx.le]
  unfold Fw e ph
  have hxe : Complex.exp (Real.log x : ℂ) = x := by
    rw [← Complex.ofReal_exp, Real.exp_log hx]
  have hsplit : (Real.log x : ℂ) * ((t : ℂ) * I - 1) = I * (t * Real.log x) - Real.log x := by
    ring
  rw [hsplit, Complex.exp_sub, hxe]
  push_cast
  rw [show I * (2 * (Real.pi : ℂ) * β * x + t * Real.log x) =
      2 * Real.pi * I * (β * x) + I * (t * Real.log x) by ring, Complex.exp_add]
  field_simp

/-- `F̃(t)` as an integral over `[L, U']`. -/
lemma mellinT_Fw_eq {ϱ : ℝ → ℝ} (hzero : ∀ x ≤ 0, ϱ x = 0) {Δ L U' : ℝ} (hΔ : 0 < Δ)
    (hL : 0 < L) (hLU : L ≤ U') (β t : ℝ) :
    mellinT (Fw ϱ Δ L U' β) t =
      ∫ x in L..U', ((wI ϱ Δ L U' x / x : ℝ) : ℂ) * Complex.exp (I * (ph β t x : ℂ)) := by
  unfold mellinT mellin
  have hw0 : ∀ x, x ≤ L ∨ U' ≤ x → wI ϱ Δ L U' x = 0 := by
    intro x hx
    unfold wI
    rcases hx with hx | hx
    · rw [hzero _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le), zero_mul]
    · rw [hzero ((U' - x) / Δ) (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le), mul_zero]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc L U') (t := Ioi (0:ℝ))
    measurableSet_Ioi (fun x hx => mem_Ioi.mpr (lt_trans hL hx.1))]
  · rw [intervalIntegral.integral_of_le hLU]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    exact cpow_mul_Fw Δ L U' β t (lt_trans hL hx.1)
  · intro x hx
    have hx' : x ≤ L ∨ U' ≤ x := by
      rcases hx with ⟨_, hx2⟩
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx2
      rcases hx2 with h | h
      · exact Or.inl h
      · exact Or.inr h.le
    simp [Fw, hw0 x hx']


/-! ## Weighted first and second derivative tests -/

lemma norm_integral_exp_neg {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ‖∫ x in a..b, Complex.exp (I * ((-F x : ℝ) : ℂ))‖ =
      ‖∫ x in a..b, Complex.exp (I * (F x : ℂ))‖ := by
  have h : ∀ x, Complex.exp (I * ((-F x : ℝ) : ℂ)) =
      (starRingEnd ℂ) (Complex.exp (I * (F x : ℂ))) := by
    intro x
    rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
  simp_rw [h]
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, integral_conj,
    Complex.norm_conj]

lemma firstDeriv_test' (h42 : C6_FirstDerivTest) (F F' : ℝ → ℝ) (a b m : ℝ) (hab : a ≤ b)
    (hm : 0 < m) (hF : ∀ x ∈ Icc a b, HasDerivAt F (F' x) x)
    (hmono : MonotoneOn F' (Icc a b) ∨ AntitoneOn F' (Icc a b))
    (hsign : (∀ x ∈ Icc a b, m ≤ F' x) ∨ (∀ x ∈ Icc a b, F' x ≤ -m)) :
    ‖∫ x in a..b, Complex.exp (I * F x)‖ ≤ 4 / m := by
  rcases hmono with hmono | hanti
  · exact h42 F F' a b m hab hm hF hmono hsign
  · have := h42 (fun x => -F x) (fun x => -F' x) a b m hab hm (fun x hx => (hF x hx).neg)
      hanti.neg ?_
    · rwa [norm_integral_exp_neg hab] at this
    · rcases hsign with h | h
      · right; intro x hx; linarith [h x hx]
      · left; intro x hx; linarith [h x hx]

/-- Integration by parts against a weight vanishing at both ends. -/
lemma norm_integral_mul_exp_le {g g' ψ : ℝ → ℝ} {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hg' : ContinuousOn g' (Icc a b))
    (hga : g a = 0) (hgb : g b = 0) (hψ : ContinuousOn ψ (Ioi 0))
    (hM : ∀ y ∈ Icc a b, ‖∫ x in a..y, Complex.exp (I * ψ x)‖ ≤ M) :
    ‖∫ x in a..b, (g x : ℂ) * Complex.exp (I * ψ x)‖ ≤ M * ∫ x in a..b, |g' x| := by
  set E : ℝ → ℂ := fun x => Complex.exp (I * ψ x) with hE
  have hEc : ContinuousOn E (Ioi 0) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hψ))
  set J : ℝ → ℂ := fun y => ∫ x in a..y, E x with hJ
  have hJd : ∀ y ∈ Icc a b, HasDerivAt J (E y) y := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    apply intervalIntegral.integral_hasDerivAt_right
    · refine ContinuousOn.intervalIntegrable (hEc.mono ?_)
      intro x hx
      rw [uIcc_of_le hy.1] at hx
      exact lt_of_lt_of_le ha hx.1
    · exact hEc.stronglyMeasurableAtFilter isOpen_Ioi y hy0
    · exact hEc.continuousAt (Ioi_mem_nhds hy0)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u := fun x => (g x : ℂ)) (v := J) (u' := fun x => (g' x : ℂ)) (v' := E)
    (fun x hx => (hg x (by rwa [uIcc_of_le hab] at hx)).ofReal_comp)
    (fun x hx => hJd x (by rwa [uIcc_of_le hab] at hx))
    (ContinuousOn.intervalIntegrable_of_Icc hab
      (Complex.continuous_ofReal.comp_continuousOn hg'))
    (ContinuousOn.intervalIntegrable_of_Icc hab (hEc.mono fun x hx => lt_of_lt_of_le ha hx.1))
  simp only [hga, hgb, ofReal_zero, zero_mul, sub_zero, zero_sub] at hibp
  rw [hibp, norm_neg]
  calc ‖∫ x in a..b, (g' x : ℂ) * J x‖ ≤ ∫ x in a..b, M * |g' x| := by
        apply intervalIntegral.norm_integral_le_of_norm_le hab
        · refine Filter.Eventually.of_forall fun x hx => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hM x ⟨hx.1.le, hx.2⟩) (abs_nonneg _)
        · exact ContinuousOn.intervalIntegrable_of_Icc hab (continuousOn_const.mul hg'.abs)
    _ = M * ∫ x in a..b, |g' x| := intervalIntegral.integral_const_mul _ _

/-- Total variation of the weight: `∫ |w'| ≤ 4 sup|ϱ'|`. -/
lemma integral_abs_deriv_wI_le {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ) {M : ℝ} (hM : ∀ y, |deriv ϱ y| ≤ M)
    {Δ L U' : ℝ} (hΔ : 0 < Δ) (h : L + 2 * Δ ≤ U') :
    ∫ x in L..U', |deriv (wI ϱ Δ L U') x| ≤ 4 * M := by
  have hc : Continuous (fun x => |deriv (wI ϱ Δ L U') x|) :=
    ((wI_contDiff hϱ Δ L U').continuous_deriv (by simp)).abs
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun x => |deriv (wI ϱ Δ L U') x|) volume a b :=
    fun a b => hc.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii L (L + Δ)) (hii (L + Δ) U'),
    ← intervalIntegral.integral_add_adjacent_intervals (hii (L + Δ) (U' - Δ)) (hii (U' - Δ) U')]
  have h1 : ∫ x in L..L + Δ, |deriv (wI ϱ Δ L U') x| ≤ 2 * M := by
    calc ∫ x in L..L + Δ, |deriv (wI ϱ Δ L U') x| ≤ ∫ _ in L..L + Δ, 2 * M / Δ :=
          intervalIntegral.integral_mono_on (by linarith) (hii _ _) intervalIntegrable_const
            (fun x _ => abs_deriv_wI_le hϱ hM hΔ L U' x)
      _ = 2 * M := by rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring
  have h2 : ∫ x in L + Δ..U' - Δ, |deriv (wI ϱ Δ L U') x| = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    simp only
    rw [deriv_wI_eq_zero hϱ hΔ hx.1 hx.2, abs_zero]
  have h3 : ∫ x in U' - Δ..U', |deriv (wI ϱ Δ L U') x| ≤ 2 * M := by
    calc ∫ x in U' - Δ..U', |deriv (wI ϱ Δ L U') x| ≤ ∫ _ in U' - Δ..U', 2 * M / Δ :=
          intervalIntegral.integral_mono_on (by linarith) (hii _ _) intervalIntegrable_const
            (fun x _ => abs_deriv_wI_le hϱ hM hΔ L U' x)
      _ = 2 * M := by rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring
  linarith
/-! ## Part (b): the uniform bound `F̃(t) ≪ T^{-1/2}` -/

lemma rpow_neg_half_eq {T : ℝ} (hT : 0 < T) : T ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
  rw [Real.rpow_neg hT.le, Real.sqrt_eq_rpow]

lemma hasDerivAt_wI_div {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ) (Δ L U' : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => wI ϱ Δ L U' y / y)
      (deriv (wI ϱ Δ L U') x / x - wI ϱ Δ L U' x / x ^ 2) x := by
  have hw : HasDerivAt (wI ϱ Δ L U') (deriv (wI ϱ Δ L U') x) x :=
    ((wI_contDiff hϱ Δ L U').differentiable (by simp) x).hasDerivAt
  convert hw.div (hasDerivAt_id x) hx.ne' using 1
  · rfl
  · simp only [id]; field_simp

lemma hasDerivAt_phDeriv (β t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y => 2 * Real.pi * β + t / y) (-t / x ^ 2) x := by
  have := (hasDerivAt_const x (2 * Real.pi * β)).add ((hasDerivAt_inv hx).const_mul t)
  convert this using 1
  · funext y; simp [div_eq_mul_inv]
  · field_simp; ring

lemma integral_abs_dwdiv_le {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ) {M : ℝ} (hM : ∀ y, |deriv ϱ y| ≤ M)
    {N Δ L U' : ℝ} (hN : 0 < N) (hNL : N ≤ L) (hΔ : 0 < Δ) (h : L + 2 * Δ ≤ U')
    (hU : U' ≤ 2 * N) :
    ∫ x in L..U', |deriv (wI ϱ Δ L U') x / x - wI ϱ Δ L U' x / x ^ 2| ≤ (4 * M + 1) / N := by
  have hLU : L ≤ U' := by linarith
  have hwc : Continuous (wI ϱ Δ L U') := (wI_contDiff hϱ Δ L U').continuous
  have hdc : Continuous (deriv (wI ϱ Δ L U')) :=
    (wI_contDiff hϱ Δ L U').continuous_deriv (by simp)
  have hpos : ∀ x ∈ Icc L U', 0 < x := fun x hx => lt_of_lt_of_le hN (hNL.trans hx.1)
  have hcont : ContinuousOn (fun x => |deriv (wI ϱ Δ L U') x / x - wI ϱ Δ L U' x / x ^ 2|)
      (Icc L U') := by
    refine ContinuousOn.abs (ContinuousOn.sub ?_ ?_)
    · exact hdc.continuousOn.div continuousOn_id fun x hx => (hpos x hx).ne'
    · exact hwc.continuousOn.div (continuousOn_id.pow 2) fun x hx =>
        pow_ne_zero 2 (hpos x hx).ne'
  have hc2 : Continuous (fun x => |deriv (wI ϱ Δ L U') x| * (1 / N) + 1 / N ^ 2) :=
    (hdc.abs.mul continuous_const).add continuous_const
  have hc3 : Continuous (fun x => |deriv (wI ϱ Δ L U') x| * (1 / N)) :=
    hdc.abs.mul continuous_const
  calc ∫ x in L..U', |deriv (wI ϱ Δ L U') x / x - wI ϱ Δ L U' x / x ^ 2|
      ≤ ∫ x in L..U', (|deriv (wI ϱ Δ L U') x| * (1 / N) + 1 / N ^ 2) := by
        refine intervalIntegral.integral_mono_on hLU
          (ContinuousOn.intervalIntegrable_of_Icc hLU hcont)
          (hc2.intervalIntegrable L U') fun x hx => ?_
        have hx0 := hpos x hx
        have hNx : N ≤ x := hNL.trans hx.1
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_div, abs_of_pos hx0, div_eq_mul_one_div]
          gcongr
        · rw [abs_div, abs_of_nonneg (wI_nonneg hϱ _ _ _ _), abs_of_pos (by positivity)]
          calc wI ϱ Δ L U' x / x ^ 2 ≤ 1 / x ^ 2 := by
                gcongr; exact wI_le_one hϱ _ _ _ _
            _ ≤ 1 / N ^ 2 := by gcongr
    _ = (∫ x in L..U', |deriv (wI ϱ Δ L U') x|) * (1 / N) + (U' - L) * (1 / N ^ 2) := by
        rw [intervalIntegral.integral_add (hc3.intervalIntegrable L U')
          intervalIntegrable_const, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (4 * M) * (1 / N) + N * (1 / N ^ 2) := by
        gcongr
        · exact integral_abs_deriv_wI_le hϱ hM hΔ h
        · linarith
    _ = (4 * M + 1) / N := by field_simp

lemma norm_integral_wdiv_exp_le_one {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ) {Δ L U' : ℝ} (hL : 0 < L)
    (hLU : L ≤ U') (hU : U' ≤ 2 * L) (ψ : ℝ → ℝ) :
    ‖∫ x in L..U', ((wI ϱ Δ L U' x / x : ℝ) : ℂ) * Complex.exp (I * (ψ x : ℂ))‖ ≤ 1 := by
  calc ‖∫ x in L..U', ((wI ϱ Δ L U' x / x : ℝ) : ℂ) * Complex.exp (I * (ψ x : ℂ))‖
      ≤ ∫ _ in L..U', 1 / L := by
        refine intervalIntegral.norm_integral_le_of_norm_le hLU
          (Filter.Eventually.of_forall fun x hx => ?_) intervalIntegrable_const
        have hx0 : 0 < x := lt_trans hL hx.1
        rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_div, abs_of_nonneg (wI_nonneg hϱ _ _ _ _), abs_of_pos hx0]
        calc wI ϱ Δ L U' x / x ≤ 1 / x := by gcongr; exact wI_le_one hϱ _ _ _ _
          _ ≤ 1 / L := by gcongr; exact hx.1.le
    _ = (U' - L) / L := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ 1 := by rw [div_le_one hL]; linarith

/-- Part (b), for any `Δ > 0`. -/
theorem mellin_uniform (h42 : C6_FirstDerivTest) (h44 : C6_SecondDerivTest) {ϱ : ℝ → ℝ}
    (hϱ : IsStepC ϱ) : ∃ C : ℝ, 0 < C ∧ ∀ N L U' β Δ : ℝ, 1 ≤ N → N ≤ L → 0 < Δ →
      L + 2 * Δ ≤ U' → U' ≤ 2 * N → ∀ t : ℝ,
        ‖mellinT (Fw ϱ Δ L U' β) t‖ ≤ C * (1 + N * |β|) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨M1, hM10, hM1⟩ := hϱ.exists_bound 1
  have hM1' : ∀ y, |deriv ϱ y| ≤ M1 := by simpa [iteratedDeriv_one] using hM1
  set K := 4 * M1 + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨16 * K + 2, by positivity, ?_⟩
  intro N L U' β Δ hN hNL hΔ hLU hU t
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < L := by linarith
  have hLU' : L ≤ U' := by linarith
  rw [mellinT_Fw_eq hϱ.zero hΔ hL0 hLU' β t]
  set T := 1 + N * |β| with hT
  have hT1 : 1 ≤ T := by have := mul_nonneg hN0.le (abs_nonneg β); linarith
  have hT0 : 0 < T := by linarith
  have hpos : ∀ x ∈ Icc L U', 0 < x := fun x hx => lt_of_lt_of_le hL0 hx.1
  have key : ∀ M, 0 ≤ M → (∀ y ∈ Icc L U',
      ‖∫ x in L..y, Complex.exp (I * (ph β t x : ℂ))‖ ≤ M) →
      ‖∫ x in L..U', ((wI ϱ Δ L U' x / x : ℝ) : ℂ) * Complex.exp (I * (ph β t x : ℂ))‖ ≤
        M * (K / N) := by
    intro M hM0 hM
    have := norm_integral_mul_exp_le (g := fun y => wI ϱ Δ L U' y / y)
      (g' := fun y => deriv (wI ϱ Δ L U') y / y - wI ϱ Δ L U' y / y ^ 2) (ψ := ph β t)
      hL0 hLU' (fun x hx => hasDerivAt_wI_div hϱ Δ L U' (hpos x hx)) ?_ ?_ ?_
      (continuousOn_ph β t) hM
    · refine this.trans (mul_le_mul_of_nonneg_left ?_ hM0)
      exact integral_abs_dwdiv_le hϱ hM1' hN0 hNL hΔ hLU hU
    · refine ContinuousOn.sub ?_ ?_
      · exact ((wI_contDiff hϱ Δ L U').continuous_deriv (by simp)).continuousOn.div
          continuousOn_id fun x hx => (hpos x hx).ne'
      · exact (wI_contDiff hϱ Δ L U').continuous.continuousOn.div (continuousOn_id.pow 2)
          fun x hx => pow_ne_zero 2 (hpos x hx).ne'
    · simp [wI_eq_zero hϱ hΔ (Or.inl le_rfl)]
    · simp [wI_eq_zero hϱ hΔ (Or.inr le_rfl)]
  have triv := norm_integral_wdiv_exp_le_one hϱ (Δ := Δ) hL0 hLU' (by linarith) (ph β t)
  rw [rpow_neg_half_eq hT0]
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have hsT1 : 1 ≤ Real.sqrt T := by rw [Real.one_le_sqrt]; exact hT1
  by_cases hcase1 : T ≤ |t|
  · -- second derivative test
    have ht0 : 0 < |t| := by linarith
    set r := |t| / (4 * N ^ 2) with hr
    have hr0 : 0 < r := by positivity
    have hM : ∀ y ∈ Icc L U', ‖∫ x in L..y, Complex.exp (I * (ph β t x : ℂ))‖ ≤
        8 / Real.sqrt r := by
      intro y hy
      apply h44 (ph β t) (fun x => 2 * Real.pi * β + t / x) (fun x => -t / x ^ 2) L y r hy.1 hr0
      · intro x hx; exact hasDerivAt_ph β t (lt_of_lt_of_le hL0 hx.1)
      · intro x hx; exact hasDerivAt_phDeriv β t (lt_of_lt_of_le hL0 hx.1).ne'
      · have hx2 : ∀ x ∈ Icc L y, 0 < x ^ 2 ∧ x ^ 2 ≤ 4 * N ^ 2 := by
          intro x hx
          have hx0 : 0 < x := lt_of_lt_of_le hL0 hx.1
          refine ⟨by positivity, ?_⟩
          have : x ≤ 2 * N := hx.2.trans (hy.2.trans hU)
          nlinarith
        rcases lt_or_gt_of_ne (abs_pos.mp ht0) with htn | htp
        · left; intro x hx
          obtain ⟨h1, h2⟩ := hx2 x hx
          rw [hr, abs_of_neg htn]
          exact div_le_div_of_nonneg_left (by linarith) h1 h2
        · right; intro x hx
          obtain ⟨h1, h2⟩ := hx2 x hx
          rw [hr, abs_of_pos htp, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left htp.le h1 h2
    have hb := key (8 / Real.sqrt r) (by positivity) hM
    have hsr : Real.sqrt r = Real.sqrt |t| / (2 * N) := by
      rw [hr, Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ 4 * N ^ 2),
        show (4 : ℝ) * N ^ 2 = (2 * N) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hst : 0 < Real.sqrt |t| := Real.sqrt_pos.mpr ht0
    have hsTt : Real.sqrt T ≤ Real.sqrt |t| := Real.sqrt_le_sqrt hcase1
    calc _ ≤ 8 / Real.sqrt r * (K / N) := hb
      _ = 16 * K / Real.sqrt |t| := by rw [hsr]; field_simp; ring
      _ ≤ 16 * K / Real.sqrt T := by gcongr
      _ ≤ (16 * K + 2) * (Real.sqrt T)⁻¹ := by
        rw [div_eq_mul_inv]; gcongr; linarith
  · push Not at hcase1
    by_cases hcase2 : N * |β| ≤ 3
    · have hT4 : Real.sqrt T ≤ 2 := by
        rw [show (2:ℝ) = Real.sqrt 4 by
          rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      calc _ ≤ 1 := triv
        _ ≤ 2 * (Real.sqrt T)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hsT]; linarith
        _ ≤ (16 * K + 2) * (Real.sqrt T)⁻¹ := by gcongr; linarith
    · push Not at hcase2
      have hb0 : 0 < |β| := by
        rcases (abs_nonneg β).eq_or_lt with h | h
        · rw [← h, mul_zero] at hcase2; norm_num at hcase2
        · exact h
      have hpi := Real.pi_gt_three
      have htb : |t| ≤ Real.pi * N * |β| := by nlinarith
      set m := Real.pi * |β| with hm
      have hm0 : 0 < m := by positivity
      have hdiv : ∀ x ∈ Icc L U', |t / x| ≤ m := by
        intro x hx
        have hx0 := hpos x hx
        rw [abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
        have : N ≤ x := hNL.trans hx.1
        calc |t| ≤ Real.pi * N * |β| := htb
          _ ≤ m * x := by rw [hm]; nlinarith [Real.pi_pos]
      have hM : ∀ y ∈ Icc L U', ‖∫ x in L..y, Complex.exp (I * (ph β t x : ℂ))‖ ≤ 4 / m := by
        intro y hy
        have hsub : ∀ x ∈ Icc L y, x ∈ Icc L U' := fun x hx => ⟨hx.1, hx.2.trans hy.2⟩
        apply firstDeriv_test' h42 (ph β t) (fun x => 2 * Real.pi * β + t / x) L y m hy.1 hm0
        · intro x hx; exact hasDerivAt_ph β t (lt_of_lt_of_le hL0 hx.1)
        · rcases le_total t 0 with ht | ht
          · left
            intro x1 hx1 x2 hx2 h12
            have h1 := hpos x1 (hsub x1 hx1)
            have h2 := hpos x2 (hsub x2 hx2)
            simp only
            have : t / x1 ≤ t / x2 := by
              rw [div_le_div_iff₀ h1 h2]; nlinarith
            linarith
          · right
            intro x1 hx1 x2 hx2 h12
            have h1 := hpos x1 (hsub x1 hx1)
            have h2 := hpos x2 (hsub x2 hx2)
            simp only
            have : t / x2 ≤ t / x1 := by
              rw [div_le_div_iff₀ h2 h1]; nlinarith
            linarith
        · rcases lt_or_gt_of_ne (abs_pos.mp hb0) with hβn | hβp
          · right; intro x hx
            have := (abs_le.mp (hdiv x (hsub x hx))).2
            rw [hm, abs_of_neg hβn] at this ⊢
            nlinarith [Real.pi_pos]
          · left; intro x hx
            have := (abs_le.mp (hdiv x (hsub x hx))).1
            rw [hm, abs_of_pos hβp] at this ⊢
            nlinarith [Real.pi_pos]
      have hb := key (4 / m) (by positivity) hM
      have hNb : 0 < N * |β| := by positivity
      have hT2 : T ≤ 2 * (N * |β|) := by linarith
      calc _ ≤ 4 / m * (K / N) := hb
        _ = 4 * K / (Real.pi * (N * |β|)) := by rw [hm]; field_simp
        _ ≤ 4 * K / (N * |β|) :=
            div_le_div_of_nonneg_left (by positivity) hNb (by nlinarith)
        _ ≤ 8 * K / T := by
            rw [div_le_div_iff₀ hNb hT0]; nlinarith
        _ ≤ 8 * K / Real.sqrt T := by
            gcongr
            calc Real.sqrt T ≤ Real.sqrt T * Real.sqrt T := by nlinarith
              _ = T := Real.mul_self_sqrt hT0.le
        _ ≤ (16 * K + 2) * (Real.sqrt T)⁻¹ := by
            rw [div_eq_mul_inv]; gcongr; linarith
/-! ## Part (c): repeated integration by parts -/

/-- `d(x) = x φ'(x) = t + 2πβx`. -/
def dd (β t x : ℝ) : ℝ := t + 2 * Real.pi * β * x

/-- The integration-by-parts operator `D u = x (u/d)'`. -/
def Dop (β t : ℝ) (u : ℝ → ℝ) : ℝ → ℝ :=
  fun x => x * deriv (fun y => u y * (dd β t y)⁻¹) x

lemma iteratedDeriv_inv_affine (a b : ℝ) (i : ℕ) {x : ℝ} (hx : a + b * x ≠ 0) :
    iteratedDeriv i (fun y => (a + b * y)⁻¹) x =
      (-1) ^ i * (i.factorial : ℝ) * b ^ i * ((a + b * x)⁻¹) ^ (i + 1) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ]
    have hU : IsOpen {y : ℝ | a + b * y ≠ 0} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    have hev : iteratedDeriv i (fun y => (a + b * y)⁻¹) =ᶠ[𝓝 x]
        fun y => (-1) ^ i * (i.factorial : ℝ) * b ^ i * ((a + b * y)⁻¹) ^ (i + 1) := by
      filter_upwards [hU.mem_nhds hx] with y hy using ih hy
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun y => a + b * y) b x := by
      simpa using ((hasDerivAt_id x).const_mul b).const_add a
    have h3 := ((h1.inv hx).pow (i + 1)).const_mul ((-1) ^ i * (i.factorial : ℝ) * b ^ i)
    refine h3.deriv.trans ?_
    simp only [Pi.inv_apply, Nat.add_sub_cancel, Nat.factorial_succ]
    rw [div_eq_mul_inv, ← inv_pow]
    push_cast
    ring

/-- Standing assumptions of the tail regime. -/
structure TailHyp (N L U' Δ β t : ℝ) : Prop where
  hN : 1 ≤ N
  hNL : N ≤ L
  hLU : L ≤ U'
  hU : U' ≤ 2 * N
  hΔ : 0 < Δ
  hΔN : Δ ≤ N
  ht1 : 1 ≤ |t|
  htβ : 8 * Real.pi * N * |β| ≤ |t|

namespace TailHyp
variable {N L U' Δ β t : ℝ} (H : TailHyp N L U' Δ β t)
include H

lemma abs_dd_ge {x : ℝ} (hx : x ∈ Icc L U') : |t| / 2 ≤ |dd β t x| := by
  have hN := H.hN; have hNL := H.hNL; have hU := H.hU; have htβ := H.htβ
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have h1 : |2 * Real.pi * β * x| ≤ |t| / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi), abs_of_nonneg hx0]
    have : x ≤ 2 * N := hx.2.trans hU
    have h2 : 2 * Real.pi * |β| * x ≤ 2 * Real.pi * |β| * (2 * N) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have := abs_sub_abs_le_abs_sub t (-(2 * Real.pi * β * x))
  rw [abs_neg, sub_neg_eq_add] at this
  unfold dd; linarith

lemma dd_ne {x : ℝ} (hx : x ∈ Icc L U') : dd β t x ≠ 0 := by
  have := H.abs_dd_ge hx
  have h1 := H.ht1
  intro h; rw [h, abs_zero] at this; linarith

lemma abs_iteratedDeriv_inv_dd_le {x : ℝ} (hx : x ∈ Icc L U') (i : ℕ) :
    |iteratedDeriv i (fun y => (dd β t y)⁻¹) x| ≤
      (i.factorial : ℝ) * (2 / |t|) * (1 / (2 * N)) ^ i := by
  have hd := H.abs_dd_ge hx
  have hN := H.hN; have htβ := H.htβ; have ht1 := H.ht1
  have ht0 : 0 < |t| := by linarith
  have hd0 : 0 < |dd β t x| := by linarith
  have e := iteratedDeriv_inv_affine t (2 * Real.pi * β) i (x := x) (H.dd_ne hx)
  unfold dd at e hd hd0 ⊢
  rw [e, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, Nat.abs_cast, abs_inv]
  have hb : |2 * Real.pi * β| * |t + 2 * Real.pi * β * x|⁻¹ ≤ 1 / (2 * N) := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hd0 (by positivity)]
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos, abs_nonneg β]
  have hi : |t + 2 * Real.pi * β * x|⁻¹ ≤ 2 / |t| := by
    rw [inv_eq_one_div, div_le_div_iff₀ hd0 ht0]; linarith
  calc (i.factorial : ℝ) * |2 * Real.pi * β| ^ i * |t + 2 * Real.pi * β * x|⁻¹ ^ (i + 1)
      = (i.factorial : ℝ) * |t + 2 * Real.pi * β * x|⁻¹ *
          (|2 * Real.pi * β| * |t + 2 * Real.pi * β * x|⁻¹) ^ i := by ring
    _ ≤ (i.factorial : ℝ) * (2 / |t|) * (1 / (2 * N)) ^ i := by
        gcongr

end TailHyp

/-- A function vanishing off `(L, U')` has derivative vanishing off `(L, U')`. -/
lemma deriv_eq_zero_off {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {L U' : ℝ}
    (h0 : ∀ x, x ≤ L ∨ U' ≤ x → f x = 0) {x : ℝ} (hx : x ≤ L ∨ U' ≤ x) : deriv f x = 0 := by
  have hc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hcl : IsClosed {z | deriv f z = 0} := isClosed_eq hc continuous_const
  rcases hx with hx | hx
  · have hsub : Iio L ⊆ {z | deriv f z = 0} := by
      intro z hz
      have : f =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
        filter_upwards [Iio_mem_nhds hz] with u hu using h0 u (Or.inl hu.le)
      simp [this.deriv_eq]
    have := hcl.closure_subset_iff.mpr hsub
    rw [closure_Iio] at this
    exact this hx
  · have hsub : Ioi U' ⊆ {z | deriv f z = 0} := by
      intro z hz
      have : f =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
        filter_upwards [Ioi_mem_nhds hz] with u hu using h0 u (Or.inr hu.le)
      simp [this.deriv_eq]
    have := hcl.closure_subset_iff.mpr hsub
    rw [closure_Ioi] at this
    exact this hx

namespace TailHyp
variable {N L U' Δ β t : ℝ} (H : TailHyp N L U' Δ β t)
include H

lemma contDiff_div_dd {u : ℝ → ℝ} (hs : ContDiff ℝ ∞ u)
    (h0 : ∀ x, x ≤ L ∨ U' ≤ x → u x = 0) :
    ContDiff ℝ ∞ (fun y => u y * (dd β t y)⁻¹) := by
  have hdd : ContDiff ℝ ∞ (dd β t) := by unfold dd; fun_prop
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : dd β t x = 0
  · have hx' : x < L ∨ U' < x := by
      by_contra h
      push Not at h
      exact H.dd_ne ⟨h.1, h.2⟩ hx
    have hev : (fun y => u y * (dd β t y)⁻¹) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      rcases hx' with hx' | hx'
      · filter_upwards [Iio_mem_nhds hx'] with y hy
        rw [h0 y (Or.inl hy.le), zero_mul]
      · filter_upwards [Ioi_mem_nhds hx'] with y hy
        rw [h0 y (Or.inr hy.le), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact hs.contDiffAt.mul (hdd.contDiffAt.inv hx)

lemma Dop_smooth {u : ℝ → ℝ} (hs : ContDiff ℝ ∞ u) (h0 : ∀ x, x ≤ L ∨ U' ≤ x → u x = 0) :
    ContDiff ℝ ∞ (Dop β t u) ∧ ∀ x, x ≤ L ∨ U' ≤ x → Dop β t u x = 0 := by
  have hv := H.contDiff_div_dd hs h0
  have hdv : ContDiff ℝ ∞ (deriv fun y => u y * (dd β t y)⁻¹) := by
    simpa using hv.iterate_deriv 1
  refine ⟨contDiff_id.mul hdv, fun x hx => ?_⟩
  have : deriv (fun y => u y * (dd β t y)⁻¹) x = 0 :=
    deriv_eq_zero_off hv (fun y hy => by simp [h0 y hy]) hx
  simp [Dop, this]

end TailHyp

/-- The class of amplitudes: smooth, supported in `[L, U']`, `|u^{(i)}| ≤ B Δ^{-i}` on `[L,U']`
for `i ≤ n`. -/
def Good (L U' Δ : ℝ) (n : ℕ) (B : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ (∀ x, x ≤ L ∨ U' ≤ x → u x = 0) ∧
    ∀ i ≤ n, ∀ x ∈ Icc L U', |iteratedDeriv i u x| ≤ B * Δ⁻¹ ^ i

lemma abs_iteratedDeriv_id_le {x : ℝ} {N Δ : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * N) (hΔ : 0 < Δ)
    (hΔN : Δ ≤ 2 * N) (j : ℕ) : |iteratedDeriv j (fun y : ℝ => y) x| ≤ 2 * N * Δ⁻¹ ^ j := by
  rcases j with _ | j
  · simp [abs_of_nonneg hx0, hx]
  · rw [iteratedDeriv_succ', deriv_id'', iteratedDeriv_const]
    rcases j with _ | j
    · simp only [ite_true, abs_one, zero_add, pow_one]
      rw [← div_eq_mul_inv, le_div_iff₀ hΔ]; linarith
    · simp only [Nat.add_one_ne_zero, ite_false, abs_zero]
      have : 0 ≤ N := by linarith
      positivity

namespace TailHyp
variable {N L U' Δ β t : ℝ} (H : TailHyp N L U' Δ β t)
include H

lemma good_step {n : ℕ} {B : ℝ} {u : ℝ → ℝ} (hu : Good L U' Δ (n + 1) B u) :
    Good L U' Δ n (2 ^ (2 * n + 3) * ((n + 1).factorial : ℝ) * (N / (|t| * Δ)) * B)
      (Dop β t u) := by
  obtain ⟨hs, h0, hb⟩ := hu
  obtain ⟨hDs, hD0⟩ := H.Dop_smooth hs h0
  refine ⟨hDs, hD0, fun i hi x hx => ?_⟩
  have hN := H.hN; have hΔ := H.hΔ; have hΔN := H.hΔN; have ht1 := H.ht1
  have ht0 : 0 < |t| := by linarith
  have hB0 : 0 ≤ B := by
    have := hb 0 (Nat.zero_le _) x hx; simp at this; exact (abs_nonneg _).trans this
  set v : ℝ → ℝ := fun y => u y * (dd β t y)⁻¹ with hv
  have hvs := H.contDiff_div_dd hs h0
  set S : Set ℝ := {y | dd β t y ≠ 0} with hS
  have hSo : IsOpen S := isOpen_ne_fun (by unfold dd; fun_prop) continuous_const
  have hxS : x ∈ S := H.dd_ne hx
  have hrS : ContDiffOn ℝ ∞ (fun y => (dd β t y)⁻¹) S := by
    have hdd : ContDiff ℝ ∞ (dd β t) := by unfold dd; fun_prop
    exact hdd.contDiffOn.inv fun y hy => hy
  set R : ℝ := ((n + 1).factorial : ℝ) * (2 / |t|) with hR
  have hr : ∀ j ≤ n + 1, |iteratedDeriv j (fun y => (dd β t y)⁻¹) x| ≤ R * Δ⁻¹ ^ j := by
    intro j hj
    refine (H.abs_iteratedDeriv_inv_dd_le hx j).trans ?_
    have h1 : (j.factorial : ℝ) ≤ (n + 1).factorial := by
      exact_mod_cast Nat.factorial_le hj
    have h2 : 1 / (2 * N) ≤ Δ⁻¹ := by
      rw [inv_eq_one_div]; gcongr; linarith
    rw [hR]
    gcongr
  have hvb : ∀ j ≤ n + 1, |iteratedDeriv j v x| ≤ (2 ^ (n + 1) * B * R) * Δ⁻¹ ^ j := by
    intro j hj
    have := abs_iteratedDeriv_mul_le_geom hSo hs.contDiffOn hrS hxS j (A := B) (B := R)
      (q := Δ⁻¹) (by positivity) (fun k hk => hb k (hk.trans hj) x hx)
      (fun k hk => hr k (hk.trans hj))
    refine this.trans ?_
    have h2 : (2:ℝ) ^ j ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) hj
    have : 0 ≤ R := by positivity
    gcongr
  have hdvb : ∀ j ≤ i, |iteratedDeriv j (deriv v) x| ≤
      (2 ^ (n + 1) * B * R * Δ⁻¹) * Δ⁻¹ ^ j := by
    intro j hj
    rw [← iteratedDeriv_succ']
    have := hvb (j + 1) (by omega)
    exact this.trans (le_of_eq (by ring))
  have hdvs : ContDiff ℝ ∞ (deriv v) := by simpa using hvs.iterate_deriv 1
  have hx0 : 0 ≤ x := by linarith [H.hNL, hx.1]
  have hid : ∀ j ≤ i, |iteratedDeriv j (fun y : ℝ => y) x| ≤ 2 * N * Δ⁻¹ ^ j :=
    fun j _ => abs_iteratedDeriv_id_le hx0 (hx.2.trans H.hU) hΔ (by linarith) j
  have := abs_iteratedDeriv_mul_le_geom isOpen_univ contDiff_id.contDiffOn hdvs.contDiffOn
    (mem_univ x) i (A := 2 * N) (B := 2 ^ (n + 1) * B * R * Δ⁻¹) (q := Δ⁻¹) (by positivity)
    hid hdvb
  have hD : Dop β t u = fun y => y * deriv v y := rfl
  rw [hD]
  refine this.trans ?_
  have h2 : (2:ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
  have hp : 0 ≤ Δ⁻¹ ^ i := by positivity
  have hX : 0 ≤ 2 * N * (2 ^ (n + 1) * B * R * Δ⁻¹) * Δ⁻¹ ^ i := by positivity
  calc 2 ^ i * (2 * N) * (2 ^ (n + 1) * B * R * Δ⁻¹) * Δ⁻¹ ^ i
      ≤ 2 ^ n * (2 * N) * (2 ^ (n + 1) * B * R * Δ⁻¹) * Δ⁻¹ ^ i := by gcongr
    _ = 2 ^ (2 * n + 3) * ((n + 1).factorial : ℝ) * (N / (|t| * Δ)) * B * Δ⁻¹ ^ i := by
        rw [hR]; field_simp; ring

end TailHyp

/-- Constants of the iteration. -/
def cst (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => cst n m * (2 ^ (2 * (n + m) + 3) * ((n + m + 1).factorial : ℝ))

lemma cst_pos (n m : ℕ) : 0 < cst n m := by
  induction m with
  | zero => simp [cst]
  | succ m ih => simp only [cst]; positivity

namespace TailHyp
variable {N L U' Δ β t : ℝ} (H : TailHyp N L U' Δ β t)
include H

lemma good_iter (m : ℕ) : ∀ (n : ℕ) (B : ℝ) (u : ℝ → ℝ), Good L U' Δ (n + m) B u →
    Good L U' Δ n (cst n m * (N / (|t| * Δ)) ^ m * B) ((Dop β t)^[m] u) := by
  induction m with
  | zero => intro n B u hu; simpa [cst] using hu
  | succ m ih =>
    intro n B u hu
    have h1 := H.good_step (n := n + m) (by simpa [Nat.add_assoc] using hu)
    have h2 := ih n _ _ h1
    rw [Function.iterate_succ_apply]
    have : cst n m * (N / (|t| * Δ)) ^ m *
        (2 ^ (2 * (n + m) + 3) * ((n + m + 1).factorial : ℝ) * (N / (|t| * Δ)) * B) =
        cst n (m + 1) * (N / (|t| * Δ)) ^ (m + 1) * B := by
      simp only [cst]; ring
    rwa [this] at h2

/-- One integration by parts. -/
lemma ibp_step {u : ℝ → ℝ} (hs : ContDiff ℝ ∞ u) (h0 : ∀ x, x ≤ L ∨ U' ≤ x → u x = 0) :
    ∫ x in L..U', ((u x / x : ℝ) : ℂ) * Complex.exp (I * (ph β t x : ℂ)) =
      I * ∫ x in L..U', ((Dop β t u x / x : ℝ) : ℂ) * Complex.exp (I * (ph β t x : ℂ)) := by
  have hL0 : 0 < L := by linarith [H.hN, H.hNL]
  have hLU := H.hLU
  have hpos : ∀ x ∈ uIcc L U', 0 < x := by
    intro x hx; rw [uIcc_of_le hLU] at hx; exact lt_of_lt_of_le hL0 hx.1
  set v : ℝ → ℝ := fun y => u y * (dd β t y)⁻¹ with hv
  have hvs := H.contDiff_div_dd hs h0
  have hvL : v L = 0 := by simp [hv, h0 L (Or.inl le_rfl)]
  have hvU : v U' = 0 := by simp [hv, h0 U' (Or.inr le_rfl)]
  set P : ℝ → ℂ := fun x => Complex.exp (I * (ph β t x : ℂ)) with hP
  have hPd : ∀ x, 0 < x →
      HasDerivAt P (I * ((2 * Real.pi * β + t / x : ℝ) : ℂ) * P x) x := by
    intro x hx
    have := (((hasDerivAt_ph β t hx).ofReal_comp).const_mul I).cexp
    convert this using 1
    ring
  have hPc : ContinuousOn P (Ioi 0) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_ph β t)))
  have hdvc : Continuous (deriv v) := hvs.continuous_deriv (by simp)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := L) (b := U')
    (u := fun x => (v x : ℂ)) (v := P) (u' := fun x => ((deriv v x : ℝ) : ℂ))
    (v' := fun x => I * ((2 * Real.pi * β + t / x : ℝ) : ℂ) * P x)
    (fun x _ => ((hvs.differentiable (by simp) x).hasDerivAt).ofReal_comp)
    (fun x hx => hPd x (hpos x hx))
    ((Complex.continuous_ofReal.comp hdvc).intervalIntegrable _ _)
    (by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) (hPc.mono fun x hx => hpos x hx)
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact continuousOn_const.add (continuousOn_const.div continuousOn_id
        fun x hx => (hpos x hx).ne'))
  simp only [hvL, hvU, ofReal_zero, zero_mul, sub_zero, zero_sub] at hibp
  have hA : ∫ x in L..U', (v x : ℂ) * (I * ((2 * Real.pi * β + t / x : ℝ) : ℂ) * P x) =
      I * ∫ x in L..U', ((u x / x : ℝ) : ℂ) * P x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    have hx0 := hpos x hx
    have hxI : x ∈ Icc L U' := by rwa [uIcc_of_le hLU] at hx
    have hd := H.dd_ne hxI
    have hreal : v x * (2 * Real.pi * β + t / x) = u x / x := by
      simp only [hv]; unfold dd at hd ⊢; field_simp; ring
    rw [← hreal]; push_cast; ring
  have hB : ∫ x in L..U', ((deriv v x : ℝ) : ℂ) * P x =
      ∫ x in L..U', ((Dop β t u x / x : ℝ) : ℂ) * P x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    have hx0 := hpos x hx
    simp only [Dop]
    rw [mul_div_cancel_left₀ _ hx0.ne']
  rw [hA, hB] at hibp
  linear_combination (-I) * hibp + (∫ x in L..U', ((u x / x : ℝ) : ℂ) * P x) * Complex.I_sq

lemma ibp_iter (k : ℕ) : ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → (∀ x, x ≤ L ∨ U' ≤ x → u x = 0) →
    ∫ x in L..U', ((u x / x : ℝ) : ℂ) * Complex.exp (I * (ph β t x : ℂ)) =
      I ^ k * ∫ x in L..U', (((Dop β t)^[k] u x / x : ℝ) : ℂ) *
        Complex.exp (I * (ph β t x : ℂ)) := by
  induction k with
  | zero => intro u _ _; simp
  | succ k ih =>
    intro u hs h0
    obtain ⟨hDs, hD0⟩ := H.Dop_smooth hs h0
    rw [H.ibp_step hs h0, ih _ hDs hD0, Function.iterate_succ_apply, pow_succ]
    ring

end TailHyp
/-- The tail estimate after `k` integrations by parts: `|F̃(t)| ≤ C_k (N/(|t|Δ))^k`. -/
theorem tail_core {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ) (k : ℕ) : ∃ Ck : ℝ, 0 < Ck ∧
    ∀ N L U' Δ β t : ℝ, TailHyp N L U' Δ β t →
      ‖mellinT (Fw ϱ Δ L U' β) t‖ ≤ Ck * (N / (|t| * Δ)) ^ k := by
  obtain ⟨B0, hB0, hB⟩ := wI_iteratedDeriv_bound hϱ k
  have hc := cst_pos 0 k
  refine ⟨cst 0 k * B0 + 1, by positivity, ?_⟩
  intro N L U' Δ β t H
  have hN0 : 0 < N := by linarith [H.hN]
  have hL0 : 0 < L := by linarith [H.hN, H.hNL]
  have hLU := H.hLU
  have hΔ := H.hΔ
  have ht0 : 0 < |t| := by linarith [H.ht1]
  have hgood : Good L U' Δ (0 + k) B0 (wI ϱ Δ L U') :=
    ⟨wI_contDiff hϱ Δ L U', fun x hx => wI_eq_zero hϱ hΔ hx,
      fun i hi x _ => hB Δ hΔ L U' i (by omega) x⟩
  obtain ⟨_, _, hb⟩ := H.good_iter k 0 B0 _ hgood
  set q := N / (|t| * Δ) with hq
  have hq0 : 0 ≤ q := by positivity
  set Bk := cst 0 k * q ^ k * B0 with hBk
  have hBk0 : 0 ≤ Bk := by positivity
  rw [mellinT_Fw_eq hϱ.zero hΔ hL0 hLU β t,
    H.ibp_iter k _ (wI_contDiff hϱ Δ L U') (fun x hx => wI_eq_zero hϱ hΔ hx), norm_mul,
    norm_pow, Complex.norm_I, one_pow, one_mul]
  calc ‖∫ x in L..U', (((Dop β t)^[k] (wI ϱ Δ L U') x / x : ℝ) : ℂ) *
        Complex.exp (I * (ph β t x : ℂ))‖ ≤ ∫ _ in L..U', Bk / L := by
        refine intervalIntegral.norm_integral_le_of_norm_le hLU
          (Filter.Eventually.of_forall fun x hx => ?_) intervalIntegrable_const
        have hx0 : 0 < x := lt_trans hL0 hx.1
        have hbx := hb 0 le_rfl x ⟨hx.1.le, hx.2⟩
        rw [iteratedDeriv_zero, pow_zero, mul_one] at hbx
        rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_div, abs_of_pos hx0]
        calc |(Dop β t)^[k] (wI ϱ Δ L U') x| / x ≤ Bk / x := by gcongr
          _ ≤ Bk / L := by gcongr; exact hx.1.le
    _ = (U' - L) / L * Bk := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ 1 * Bk := by
        gcongr
        rw [div_le_one hL0]; linarith [H.hU, H.hNL]
    _ ≤ (cst 0 k * B0 + 1) * q ^ k := by
        rw [hBk]; nlinarith [pow_nonneg hq0 k]

lemma tail_algebra {N δ A s : ℝ} {k : ℕ} (hN : 1 ≤ N) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hk : A + 4 * δ ≤ δ * k) (hs1 : 1 ≤ s) (hs : N ^ (2 * δ) ≤ s) :
    (N ^ δ / s) ^ k ≤ 4 * N ^ (-A) * (1 + s) ^ (-(2:ℝ)) := by
  have hN0 : 0 < N := by linarith
  have hs0 : 0 < s := by linarith
  have hk4 : 4 ≤ k := by
    have h1 : (4:ℝ) * δ ≤ δ * k := by linarith
    have h2 : (4:ℝ) ≤ k := by
      by_contra h; push Not at h; nlinarith
    exact_mod_cast h2
  set q := N ^ δ / s with hq
  have hNd : 0 < N ^ δ := Real.rpow_pos_of_pos hN0 δ
  have hq0 : 0 ≤ q := by positivity
  have hNmd : 0 ≤ N ^ (-δ) := (Real.rpow_pos_of_pos hN0 _).le
  have hq1 : q ≤ N ^ (-δ) := by
    rw [hq, div_le_iff₀ hs0]
    calc N ^ δ = N ^ (-δ) * N ^ (2 * δ) := by rw [← Real.rpow_add hN0]; ring_nf
      _ ≤ N ^ (-δ) * s := by gcongr
  have hsplit : q ^ k = q ^ 2 * q ^ (k - 2) := by rw [← pow_add]; congr 1; omega
  have h1 : q ^ (k - 2) ≤ (N ^ (-δ)) ^ (k - 2) := pow_le_pow_left₀ hq0 hq1 _
  have h2 : q ^ 2 = (N ^ δ) ^ 2 * (1 / s ^ 2) := by rw [hq, div_pow]; ring
  have h3 : (N ^ δ) ^ 2 * (N ^ (-δ)) ^ (k - 2) ≤ N ^ (-A) := by
    rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN
    have : ((k - 2 : ℕ) : ℝ) = (k:ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [this]; push_cast; nlinarith
  have h4 : (1 + s) ^ (-(2:ℝ)) = 1 / (1 + s) ^ 2 := by
    rw [Real.rpow_neg (by linarith), Real.rpow_two, one_div]
  have h5 : 1 / s ^ 2 ≤ 4 / (1 + s) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  calc q ^ k = q ^ 2 * q ^ (k - 2) := hsplit
    _ ≤ q ^ 2 * (N ^ (-δ)) ^ (k - 2) := by gcongr
    _ = (N ^ δ) ^ 2 * (N ^ (-δ)) ^ (k - 2) * (1 / s ^ 2) := by rw [h2]; ring
    _ ≤ N ^ (-A) * (4 / (1 + s) ^ 2) := by gcongr
    _ = 4 * N ^ (-A) * (1 + s) ^ (-(2:ℝ)) := by rw [h4]; ring

/-! ## Part (a): Mellin inversion -/

lemma continuous_Fw {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ) (Δ L U' β : ℝ) :
    Continuous (Fw ϱ Δ L U' β) := by
  unfold Fw e
  have := (wI_contDiff hϱ Δ L U').continuous
  fun_prop

lemma norm_mellinT_Fw_le_one {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ) {Δ L U' : ℝ} (hΔ : 0 < Δ)
    (hL : 0 < L) (hLU : L ≤ U') (hU : U' ≤ 2 * L) (β t : ℝ) :
    ‖mellinT (Fw ϱ Δ L U' β) t‖ ≤ 1 := by
  rw [mellinT_Fw_eq hϱ.zero hΔ hL hLU β t]
  exact norm_integral_wdiv_exp_le_one hϱ hL hLU hU _

lemma continuous_mellinT_Fw {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ) {Δ L U' : ℝ} (hΔ : 0 < Δ)
    (hL : 0 < L) (hLU : L ≤ U') (β : ℝ) :
    Continuous (fun t => mellinT (Fw ϱ Δ L U' β) t) := by
  have he : (fun t => mellinT (Fw ϱ Δ L U' β) t) = fun t =>
      ∫ x in L..U', ((wI ϱ Δ L U' x / x : ℝ) : ℂ) * Complex.exp (I * (ph β t x : ℂ)) := by
    funext t; exact mellinT_Fw_eq hϱ.zero hΔ hL hLU β t
  rw [he]
  have hsub : uIoc L U' ⊆ Ioi 0 := by
    intro x hx; rw [uIoc_of_le hLU] at hx; exact lt_trans hL hx.1
  have hwc := (wI_contDiff hϱ Δ L U').continuous
  apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ => 1 / L)
  · intro t
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine ContinuousOn.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp_continuousOn
        (hwc.continuousOn.div continuousOn_id fun x hx => (hsub hx).ne')
    · exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_ph β t).mono hsub)))
  · intro t
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le hLU] at hx
    have hx0 : 0 < x := lt_trans hL hx.1
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_nonneg (wI_nonneg hϱ _ _ _ _), abs_of_pos hx0]
    calc wI ϱ Δ L U' x / x ≤ 1 / x := by gcongr; exact wI_le_one hϱ _ _ _ _
      _ ≤ 1 / L := by gcongr; exact hx.1.le
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun x _ => ?_
    unfold ph
    fun_prop

theorem mellin_inversion_Fw {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ) {Δ L U' β : ℝ} (hΔ : 0 < Δ)
    (hL : 0 < L)
    (hint : Integrable (fun t : ℝ => mellinT (Fw ϱ Δ L U' β) t)) {x : ℝ} (hx : 0 < x) :
    Fw ϱ Δ L U' β x =
      (1 / (2 * Real.pi)) * ∫ t : ℝ, mellinT (Fw ϱ Δ L U' β) t * (x : ℂ) ^ (-((t : ℂ) * I)) := by
  set F := Fw ϱ Δ L U' β with hF
  have hFc : Continuous F := continuous_Fw hϱ Δ L U' β
  have hw0 : ∀ y, y ≤ L ∨ U' ≤ y → F y = 0 := by
    intro y hy; simp [hF, Fw, wI_eq_zero hϱ hΔ hy]
  have hconv : MellinConvergent F ((0:ℝ) : ℂ) := by
    unfold MellinConvergent
    have he : (fun t : ℝ => (t : ℂ) ^ (((0:ℝ) : ℂ) - 1) • F t) = fun t : ℝ => (t : ℂ)⁻¹ * F t := by
      funext t; rw [ofReal_zero, zero_sub, Complex.cpow_neg_one, smul_eq_mul]
    rw [he]
    have hIcc : IntegrableOn (fun t : ℝ => (t : ℂ)⁻¹ * F t) (Icc L U') := by
      refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
      refine ContinuousOn.mul ?_ hFc.continuousOn
      refine (Complex.continuous_ofReal.continuousOn).inv₀ fun t ht => ?_
      have : 0 < t := lt_of_lt_of_le hL ht.1
      exact_mod_cast this.ne'
    refine hIcc.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
    have : t ≤ L ∨ U' ≤ t := by
      rcases ht with ⟨_, ht2⟩
      simp only [mem_Icc, not_and_or, not_le] at ht2
      rcases ht2 with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le
    rw [hw0 t this, mul_zero]
  have hvi : Complex.VerticalIntegrable (mellin F) 0 := by
    unfold Complex.VerticalIntegrable
    simpa [mellinT] using hint
  have := mellinInv_mellin_eq 0 F hx hconv hvi hFc.continuousAt
  rw [← this]
  simp only [mellinInv, ofReal_zero, zero_add, smul_eq_mul, mellinT]
  rw [Complex.real_smul]
  push_cast
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only
  ring
/-! ## `lem:mellin-sd` -/

/-- Paper 1 v4.3, `lem:mellin-sd`, for a `C^∞` step `ϱ`. -/
theorem mellin_sd_of_isStepC (h42 : C6_FirstDerivTest) (h44 : C6_SecondDerivTest)
    (ϱ : ℝ → ℝ) (hϱ : IsStepC ϱ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 0 < A → ∃ CA : ℝ, 0 < CA ∧
      ∀ N L U' β : ℝ, 1 ≤ N → N ≤ L → L + 2 * N ^ (1 - δ) ≤ U' → U' ≤ 2 * N →
        let Δ := N ^ (1 - δ)
        let F := Fw ϱ Δ L U' β
        let T := 1 + N * |β|
        let T1 := N ^ (2 * δ) * (1 + 8 * Real.pi * N * |β|)
        (∀ x : ℝ, 0 < x → F x = (1 / (2 * Real.pi)) *
            ∫ t : ℝ, mellinT F t * (x : ℂ) ^ (-((t : ℂ) * I))) ∧
        (∀ t : ℝ, ‖mellinT F t‖ ≤ C * T ^ (-(1 / 2 : ℝ))) ∧
        (∀ t : ℝ, T1 ≤ |t| → ‖mellinT F t‖ ≤ CA * N ^ (-A) * (1 + |t|) ^ (-(2 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := mellin_uniform h42 h44 hϱ
  refine ⟨C, hC0, fun A hA => ?_⟩
  set k : ℕ := ⌈A / δ⌉₊ + 4 with hk
  obtain ⟨Ck, hCk0, hCk⟩ := tail_core hϱ k
  refine ⟨4 * Ck, by positivity, ?_⟩
  intro N L U' β hN hNL hLU hU Δ F T T1
  have hN0 : 0 < N := by linarith
  have hΔ0 : 0 < Δ := Real.rpow_pos_of_pos hN0 _
  have hΔN : Δ ≤ N := by
    calc Δ = N ^ (1 - δ) := rfl
      _ ≤ N ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      _ = N := Real.rpow_one N
  have hLU' : L ≤ U' := by linarith
  have hL0 : 0 < L := by linarith
  have hN2d : 1 ≤ N ^ (2 * δ) := Real.one_le_rpow hN (by positivity)
  have hX : 0 ≤ 8 * Real.pi * N * |β| := by positivity
  have hT1a : N ^ (2 * δ) ≤ T1 := by
    show N ^ (2 * δ) ≤ N ^ (2 * δ) * (1 + 8 * Real.pi * N * |β|)
    nlinarith
  have hT1b : 1 + 8 * Real.pi * N * |β| ≤ T1 := by
    show 1 + 8 * Real.pi * N * |β| ≤ N ^ (2 * δ) * (1 + 8 * Real.pi * N * |β|)
    nlinarith
  have hq : ∀ t : ℝ, N / (|t| * Δ) = N ^ δ / |t| := by
    intro t
    have hNe : N = N ^ δ * Δ := by
      show N = N ^ δ * N ^ (1 - δ)
      rw [← Real.rpow_add hN0, show δ + (1 - δ) = 1 by ring, Real.rpow_one]
    rcases (abs_nonneg t).eq_or_lt with h | h
    · rw [← h]; simp
    · conv_lhs => rw [hNe]
      field_simp
  -- the tail bound, used for (c) and for integrability in (a)
  have htail : ∀ t : ℝ, T1 ≤ |t| → ‖mellinT F t‖ ≤ 4 * Ck * N ^ (-A) * (1 + |t|) ^ (-(2 : ℝ)) := by
    intro t ht
    have H : TailHyp N L U' Δ β t :=
      ⟨hN, hNL, hLU', hU, hΔ0, hΔN, by linarith, by linarith⟩
    have h1 := hCk N L U' Δ β t H
    rw [hq t] at h1
    have hkA : A + 4 * δ ≤ δ * k := by
      have hc : A / δ ≤ (⌈A / δ⌉₊ : ℝ) := Nat.le_ceil _
      have : A ≤ δ * ⌈A / δ⌉₊ := by
        rw [div_le_iff₀ hδ0] at hc; linarith
      rw [hk]; push_cast; nlinarith
    have h2 := tail_algebra (s := |t|) hN hδ0 hA.le hkA (by linarith) (hT1a.trans ht)
    calc ‖mellinT F t‖ ≤ Ck * (N ^ δ / |t|) ^ k := h1
      _ ≤ Ck * (4 * N ^ (-A) * (1 + |t|) ^ (-(2 : ℝ))) := by gcongr
      _ = 4 * Ck * N ^ (-A) * (1 + |t|) ^ (-(2 : ℝ)) := by ring
  refine ⟨?_, ?_, htail⟩
  · -- (a)
    intro x hx
    have hint : Integrable (fun t : ℝ => mellinT F t) := by
      set K := 4 * Ck * N ^ (-A) + (1 + T1) ^ 2 with hK
      have hbound : ∀ t : ℝ, ‖mellinT F t‖ ≤ K * (1 + ‖t‖) ^ (-(2 : ℝ)) := by
        intro t
        rw [Real.norm_eq_abs]
        have hp : 0 < (1 + |t|) ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
        have hNA : 0 ≤ 4 * Ck * N ^ (-A) := by
          have := Real.rpow_pos_of_pos hN0 (-A); positivity
        by_cases ht : T1 ≤ |t|
        · calc ‖mellinT F t‖ ≤ 4 * Ck * N ^ (-A) * (1 + |t|) ^ (-(2 : ℝ)) := htail t ht
            _ ≤ K * (1 + |t|) ^ (-(2 : ℝ)) := by
                gcongr; rw [hK]; nlinarith [sq_nonneg (1 + T1)]
        · push Not at ht
          have h1 := norm_mellinT_Fw_le_one hϱ hΔ0 hL0 hLU' (by linarith) β t
          have h2 : 1 ≤ (1 + T1) ^ 2 * (1 + |t|) ^ (-(2 : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv,
              le_div_iff₀ (by positivity), one_mul]
            have : 0 ≤ |t| := abs_nonneg t
            nlinarith
          calc ‖mellinT F t‖ ≤ 1 := h1
            _ ≤ (1 + T1) ^ 2 * (1 + |t|) ^ (-(2 : ℝ)) := h2
            _ ≤ K * (1 + |t|) ^ (-(2 : ℝ)) := by gcongr; rw [hK]; linarith
      have hi : Integrable (fun t : ℝ => K * (1 + ‖t‖) ^ (-(2 : ℝ))) :=
        (integrable_one_add_norm (by simp)).const_mul K
      exact hi.mono' (continuous_mellinT_Fw hϱ hΔ0 hL0 hLU' β).aestronglyMeasurable
        (Filter.Eventually.of_forall hbound)
    exact mellin_inversion_Fw hϱ hΔ0 hL0 hint hx
  · -- (b)
    intro t
    exact hC N L U' β Δ hN hNL hΔ0 hLU hU t

/-- Paper 1 v4.3, `lem:mellin-sd`. -/
theorem mellin_sd (h42 : C6_FirstDerivTest) (h44 : C6_SecondDerivTest)
    (ϱ : ℝ → ℝ) (hϱ : IsStep ϱ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 0 < A → ∃ CA : ℝ, 0 < CA ∧
      ∀ N L U' β : ℝ, 1 ≤ N → N ≤ L → L + 2 * N ^ (1 - δ) ≤ U' → U' ≤ 2 * N →
        let Δ := N ^ (1 - δ)
        let F := Fw ϱ Δ L U' β
        let T := 1 + N * |β|
        let T1 := N ^ (2 * δ) * (1 + 8 * Real.pi * N * |β|)
        (∀ x : ℝ, 0 < x → F x = (1 / (2 * Real.pi)) *
            ∫ t : ℝ, mellinT F t * (x : ℂ) ^ (-((t : ℂ) * I))) ∧
        (∀ t : ℝ, ‖mellinT F t‖ ≤ C * T ^ (-(1 / 2 : ℝ))) ∧
        (∀ t : ℝ, T1 ≤ |t| → ‖mellinT F t‖ ≤ CA * N ^ (-A) * (1 + |t|) ^ (-(2 : ℝ))) :=
  mellin_sd_of_isStepC h42 h44 ϱ hϱ.isStepC δ hδ0 hδ1
end DigitSums.H1.SH

#print axioms DigitSums.H1.SH.mellin_sd
