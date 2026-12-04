import DigitSums.D1Wiring
import DigitSums.PublishedInputs

/-!
# D1 (three primes): display (`eq:reduced`) from P1 and P5

Paper: `papers/D1-three-primes/digit_sums_three_primes.tex`, Section 4 (`sec:reduce`):
the detection integral (`eq:detect`), the integral (`eq:Mint`), Parseval (`eq:parseval`), the
non-resonant bound (`eq:nonres`) with (`eq:save`), and the resonant boxes, giving (`eq:reduced`).
Builds on `DigitSums.D1Main` and `DigitSums.D1Wiring` (neither edited).
-/

namespace DigitSums.D1Reduced

open Finset Real ArithmeticFunction DigitSums DigitSums.D1Main DigitSums.D1Wiring
open scoped Interval ComplexConjugate

/-! ## Iterated integrals over a box `[a₀,b₀] × [a₁,b₁] × [a₂,b₂]` -/

/-- `∫_{a₀}^{b₀} ∫_{a₁}^{b₁} ∫_{a₂}^{b₂} f`. -/
noncomputable def boxI (a b : Fin 3 → ℝ) (f : ℝ → ℝ → ℝ → ℂ) : ℂ :=
  ∫ b1 in a 0..b 0, ∫ b2 in a 1..b 1, ∫ b3 in a 2..b 2, f b1 b2 b3

/-- The integral of a finite sum of products is the sum of the products of the integrals. -/
theorem boxI_sum_prod {ι : Type*} (s : Finset ι) (c : ι → ℂ) (h : Fin 3 → ι → ℝ → ℂ)
    (hc : ∀ i u, Continuous (h i u)) (a b : Fin 3 → ℝ) :
    boxI a b (fun b1 b2 b3 => ∑ u ∈ s, c u * (h 0 u b1 * h 1 u b2 * h 2 u b3)) =
      ∑ u ∈ s, c u * ((∫ t in a 0..b 0, h 0 u t) * (∫ t in a 1..b 1, h 1 u t) *
        (∫ t in a 2..b 2, h 2 u t)) := by
  unfold boxI
  have e3 : ∀ b1 b2 : ℝ, (∫ b3 in a 2..b 2, ∑ u ∈ s, c u * (h 0 u b1 * h 1 u b2 * h 2 u b3)) =
      ∑ u ∈ s, (c u * h 0 u b1 * h 1 u b2) * ∫ t in a 2..b 2, h 2 u t := by
    intro b1 b2
    rw [intervalIntegral.integral_finsetSum fun u _ =>
      (show Continuous fun t => c u * (h 0 u b1 * h 1 u b2 * h 2 u t) from
        continuous_const.mul (continuous_const.mul (hc 2 u))).intervalIntegrable _ _]
    refine sum_congr rfl fun u _ => ?_
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
  simp_rw [e3]
  have e2 : ∀ b1 : ℝ, (∫ b2 in a 1..b 1, ∑ u ∈ s, (c u * h 0 u b1 * h 1 u b2) *
      ∫ t in a 2..b 2, h 2 u t) =
      ∑ u ∈ s, (c u * h 0 u b1 * ∫ t in a 2..b 2, h 2 u t) * ∫ t in a 1..b 1, h 1 u t := by
    intro b1
    rw [intervalIntegral.integral_finsetSum fun u _ =>
      (show Continuous fun t => c u * h 0 u b1 * h 1 u t * ∫ t in a 2..b 2, h 2 u t from
        (continuous_const.mul (hc 1 u)).mul continuous_const).intervalIntegrable _ _]
    refine sum_congr rfl fun u _ => ?_
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
  simp_rw [e2]
  rw [intervalIntegral.integral_finsetSum fun u _ =>
    (show Continuous fun t => (c u * h 0 u t * ∫ t in a 2..b 2, h 2 u t) *
      ∫ t in a 1..b 1, h 1 u t from
      ((continuous_const.mul (hc 0 u)).mul continuous_const).mul continuous_const).intervalIntegrable _ _]
  refine sum_congr rfl fun u _ => ?_
  rw [show (∫ t in a 0..b 0, (c u * h 0 u t * ∫ t in a 2..b 2, h 2 u t) *
      ∫ t in a 1..b 1, h 1 u t) = ∫ t in a 0..b 0, (c u * (∫ t in a 2..b 2, h 2 u t) *
      ∫ t in a 1..b 1, h 1 u t) * h 0 u t by congr 1; ext t; ring,
    intervalIntegral.integral_const_mul]
  ring

/-- `|∫_box f| ≤ E · vol(box)` if `|f| ≤ E` on the box. -/
theorem norm_boxI_le {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) (f : ℝ → ℝ → ℝ → ℂ) {E : ℝ}
    (hf : ∀ b1 b2 b3, a 0 ≤ b1 → b1 ≤ b 0 → a 1 ≤ b2 → b2 ≤ b 1 → a 2 ≤ b3 → b3 ≤ b 2 →
      ‖f b1 b2 b3‖ ≤ E) :
    ‖boxI a b f‖ ≤ E * ((b 0 - a 0) * (b 1 - a 1) * (b 2 - a 2)) := by
  have hl : ∀ i, |b i - a i| = b i - a i := fun i => abs_of_nonneg (by linarith [hab i])
  unfold boxI
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := E * ((b 1 - a 1) * (b 2 - a 2))) fun b1 hb1 => ?_).trans (le_of_eq (by rw [hl]; ring))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := E * (b 2 - a 2))
    fun b2 hb2 => ?_).trans (le_of_eq (by rw [hl]; ring))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := E)
    fun b3 hb3 => ?_).trans (le_of_eq (by rw [hl]))
  rw [Set.uIoc_of_le (hab 0)] at hb1
  rw [Set.uIoc_of_le (hab 1)] at hb2
  rw [Set.uIoc_of_le (hab 2)] at hb3
  exact hf b1 b2 b3 hb1.1.le hb1.2 hb2.1.le hb2.2 hb3.1.le hb3.2

/-! ## One variable: orthogonality, and the split into resonant and non-resonant intervals -/

/-- Orthogonality on a unit interval `[c, c+1]`. -/
theorem integral_ee_int_unit (c : ℝ) (n : ℤ) :
    ∫ t in c..(c + 1), ee (t * n) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hc : (2 * π * Complex.I * n : ℂ) ≠ 0 := by
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, Complex.I_ne_zero, this]
    have e : ∀ t : ℝ, ee (t * n) = Complex.exp ((2 * π * Complex.I * n) * t) := by
      intro t; unfold ee; congr 1; push_cast; ring
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * π * Complex.I * n * ((c + 1 : ℝ) : ℂ)) =
        Complex.exp (2 * π * Complex.I * n * ((c : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨n, by push_cast; ring⟩
    rw [h1, sub_self, zero_div]

/-- `[-η, 1-η]` is the union of the resonant intervals `[κ/D - η, κ/D + η]` and the gaps
`[κ/D + η, (κ+1)/D - η]`, `0 ≤ κ < D`. -/
theorem integral_split (f : ℝ → ℂ) (hf : Continuous f) (D : ℕ) (hD : 0 < D) (η : ℝ) :
    ∫ t in (-η)..(1 - η), f t =
      ∑ κ ∈ range D, (∫ t in ((κ : ℝ) / D - η)..((κ : ℝ) / D + η), f t) +
        ∑ κ ∈ range D, ∫ t in ((κ : ℝ) / D + η)..(((κ : ℝ) + 1) / D - η), f t := by
  have hDR : (D : ℝ) ≠ 0 := by positivity
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
    (f := f) (a := fun κ : ℕ => (κ : ℝ) / D - η) (n := D)
    (fun k _ => hf.intervalIntegrable _ _)
  simp only [Nat.cast_zero, zero_div, zero_sub, div_self hDR] at h
  rw [← h, ← sum_add_distrib]
  refine sum_congr rfl fun κ _ => ?_
  rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]
  push_cast; rfl

/-- A point of a gap is non-resonant: if `κ/D + η ≤ t ≤ (κ+1)/D - η`, then `‖D t‖ ≥ η`. -/
theorem dnorm_gap {D : ℕ} (hD : 1 ≤ D) {η t : ℝ} (hη : 0 ≤ η) (κ : ℕ)
    (h1 : (κ : ℝ) / D + η ≤ t) (h2 : t ≤ ((κ : ℝ) + 1) / D - η) : η ≤ dnorm (D * t) := by
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have l1 : (κ : ℝ) + D * η ≤ D * t := by
    have := mul_le_mul_of_nonneg_left h1 hD0.le
    rw [mul_add, mul_div_cancel₀ _ hD0.ne'] at this; linarith
  have l2 : D * t ≤ (κ : ℝ) + 1 - D * η := by
    have := mul_le_mul_of_nonneg_left h2 hD0.le
    rw [mul_sub, mul_div_cancel₀ _ hD0.ne'] at this; linarith
  have hDη : η ≤ D * η := by nlinarith
  unfold dnorm
  rcases le_or_gt (round (D * t)) (κ : ℤ) with hz | hz
  · have : ((round (D * t) : ℤ) : ℝ) ≤ κ := by exact_mod_cast hz
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (κ : ℝ) + 1 ≤ ((round (D * t) : ℤ) : ℝ) := by exact_mod_cast hz
    rw [abs_of_nonpos (by linarith)]; linarith

/-! ## The resonant boxes and the non-resonant region (abstract form) -/

/-- `Σ_κ ∫_{κ/D-η}^{κ/D+η} e(tm) dt` (the resonant part of `[-η, 1-η]`). -/
noncomputable def resI (D : ℕ) (η : ℝ) (m : ℤ) : ℂ :=
  ∑ κ ∈ range D, ∫ t in ((κ : ℝ) / D - η)..((κ : ℝ) / D + η), ee (t * m)

theorem continuous_ee_mul (m : ℝ) : Continuous fun t : ℝ => ee (t * m) :=
  continuous_ee.comp (continuous_id.mul continuous_const)

/-- Bound for one box in which some coordinate runs over a non-resonant interval. -/
theorem box_bound {ι : Type*} (s : Finset ι) (w : ι → ℂ) (m : Fin 3 → ι → ℤ) (D : Fin 3 → ℕ)
    {η E : ℝ}
    (hF : ∀ b1 b2 b3 : ℝ, (η ≤ dnorm (D 0 * b1) ∨ η ≤ dnorm (D 1 * b2) ∨ η ≤ dnorm (D 2 * b3)) →
      ‖∑ u ∈ s, w u * (ee (b1 * m 0 u) * ee (b2 * m 1 u) * ee (b3 * m 2 u))‖ ≤ E)
    (a b : Fin 3 → ℝ) (hab : ∀ i, a i ≤ b i) (j : Fin 3)
    (hj : ∀ t, a j ≤ t → t ≤ b j → η ≤ dnorm (D j * t)) :
    ‖∑ u ∈ s, w u * ((∫ t in a 0..b 0, ee (t * m 0 u)) * (∫ t in a 1..b 1, ee (t * m 1 u)) *
      (∫ t in a 2..b 2, ee (t * m 2 u)))‖ ≤ E * ((b 0 - a 0) * (b 1 - a 1) * (b 2 - a 2)) := by
  rw [← boxI_sum_prod s w (fun i u t => ee (t * m i u)) (fun i u => continuous_ee_mul _) a b]
  refine norm_boxI_le hab _ fun b1 b2 b3 h1 h2 h3 h4 h5 h6 => hF b1 b2 b3 ?_
  fin_cases j
  · exact Or.inl (hj b1 h1 h2)
  · exact Or.inr (Or.inl (hj b2 h3 h4))
  · exact Or.inr (Or.inr (hj b3 h5 h6))

/-- **The reduction of Section 4, abstract form.** For a finite weighted family with integer
"exponents" `m_i(u)` (later `s^{(i)}(u_i) - k_i`), if the exponential sum
`F(γ) = Σ_u w_u ∏ e(γ_i m_i(u))` is at most `E` whenever some `γ_i` is non-resonant
(`‖D_i γ_i‖ ≥ η`), then the detected sum `Σ_u w_u ∏ [m_i(u) = 0]` differs from the sum over the
`D₁D₂D₃` resonant boxes by at most `E` (the non-resonant region has measure `≤ 1`).
Uses `2ηD_i ≤ 1` (so that the boxes are disjoint, from (C4)). -/
theorem reduction_abstract {ι : Type*} (s : Finset ι) (w : ι → ℂ) (m : Fin 3 → ι → ℤ)
    (D : Fin 3 → ℕ) (hD : ∀ i, 1 ≤ D i) {η E : ℝ} (hη : 0 ≤ η) (hηD : ∀ i, 2 * η * D i ≤ 1)
    (hE : 0 ≤ E)
    (hF : ∀ b1 b2 b3 : ℝ, (η ≤ dnorm (D 0 * b1) ∨ η ≤ dnorm (D 1 * b2) ∨ η ≤ dnorm (D 2 * b3)) →
      ‖∑ u ∈ s, w u * (ee (b1 * m 0 u) * ee (b2 * m 1 u) * ee (b3 * m 2 u))‖ ≤ E) :
    ‖∑ u ∈ s, w u * ((if m 0 u = 0 then 1 else 0) * (if m 1 u = 0 then 1 else 0) *
        (if m 2 u = 0 then 1 else 0)) -
      ∑ u ∈ s, w u * (resI (D 0) η (m 0 u) * resI (D 1) η (m 1 u) * resI (D 2) η (m 2 u))‖ ≤
      E := by
  have hDR : ∀ i, (1 : ℝ) ≤ D i := fun i => by exact_mod_cast hD i
  have hD0 : ∀ i, (0 : ℝ) < D i := fun i => by linarith [hDR i]
  -- notation
  set full : Fin 3 → ι → ℂ := fun i u => ∫ t in (-η)..(1 - η), ee (t * m i u) with hfull
  set gap : Fin 3 → ℕ → ι → ℂ := fun i κ u =>
    ∫ t in ((κ : ℝ) / D i + η)..(((κ : ℝ) + 1) / D i - η), ee (t * m i u) with hgap
  set res : Fin 3 → ℕ → ι → ℂ := fun i κ u =>
    ∫ t in ((κ : ℝ) / D i - η)..((κ : ℝ) / D i + η), ee (t * m i u) with hres
  have hite : ∀ i u, (if m i u = 0 then (1 : ℂ) else 0) = full i u := by
    intro i u
    simp only [hfull]
    rw [show 1 - η = -η + 1 by ring, integral_ee_int_unit]
  have hsplit : ∀ i u, full i u = resI (D i) η (m i u) + ∑ κ ∈ range (D i), gap i κ u := by
    intro i u
    exact integral_split _ (continuous_ee_mul _) (D i) (by have := hD i; omega) η
  -- interval facts
  have hgle : ∀ i (κ : ℕ), (κ : ℝ) / D i + η ≤ ((κ : ℝ) + 1) / D i - η := by
    intro i κ
    have : 2 * η ≤ 1 / D i := by rw [le_div_iff₀ (hD0 i)]; linarith [hηD i]
    have e : ((κ : ℝ) + 1) / D i = (κ : ℝ) / D i + 1 / D i := by ring
    linarith
  have hglen : ∀ i (κ : ℕ), ((κ : ℝ) + 1) / D i - η - ((κ : ℝ) / D i + η) = 1 / D i - 2 * η := by
    intro i κ; ring
  have hgapnr : ∀ i (κ : ℕ) t, (κ : ℝ) / D i + η ≤ t → t ≤ ((κ : ℝ) + 1) / D i - η →
      η ≤ dnorm (D i * t) := fun i κ t h1 h2 => dnorm_gap (hD i) hη κ h1 h2
  -- the decomposition
  have hdec : ∀ u, full 0 u * full 1 u * full 2 u -
      resI (D 0) η (m 0 u) * resI (D 1) η (m 1 u) * resI (D 2) η (m 2 u) =
      (∑ κ ∈ range (D 0), gap 0 κ u) * full 1 u * full 2 u +
      resI (D 0) η (m 0 u) * (∑ κ ∈ range (D 1), gap 1 κ u) * full 2 u +
      resI (D 0) η (m 0 u) * resI (D 1) η (m 1 u) * (∑ κ ∈ range (D 2), gap 2 κ u) := by
    intro u; rw [hsplit 0 u, hsplit 1 u, hsplit 2 u]; ring
  simp_rw [hite, ← sum_sub_distrib, ← mul_sub, hdec, mul_add, sum_add_distrib]
  -- the three terms as sums of boxes
  set r := fun i : Fin 3 => 2 * η * D i with hr
  have T1 : ‖∑ u ∈ s, w u * ((∑ κ ∈ range (D 0), gap 0 κ u) * full 1 u * full 2 u)‖ ≤
      E * (1 - r 0) := by
    have e : ∑ u ∈ s, w u * ((∑ κ ∈ range (D 0), gap 0 κ u) * full 1 u * full 2 u) =
        ∑ κ ∈ range (D 0), ∑ u ∈ s, w u * (gap 0 κ u * full 1 u * full 2 u) := by
      rw [sum_comm]; refine sum_congr rfl fun u _ => ?_; rw [sum_mul, sum_mul, mul_sum]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ κ ∈ range (D 0), ‖∑ u ∈ s, w u * (gap 0 κ u * full 1 u * full 2 u)‖
        ≤ ∑ κ ∈ range (D 0), E * (1 / D 0 - 2 * η) := sum_le_sum fun κ _ => by
          have := box_bound s w m D hF ![(κ : ℝ) / D 0 + η, -η, -η]
            ![((κ : ℝ) + 1) / D 0 - η, 1 - η, 1 - η]
            (fun i => by fin_cases i <;> simp [hgle]) 0
            (fun t h1 h2 => hgapnr 0 κ t h1 h2)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons] at this
          rw [hglen] at this
          simpa [hgap, hfull] using this
      _ = E * (1 - r 0) := by
          have h0 := (hD0 0).ne'
          rw [sum_const, card_range, nsmul_eq_mul, hr]; field_simp
  have T2 : ‖∑ u ∈ s, w u * (resI (D 0) η (m 0 u) * (∑ κ ∈ range (D 1), gap 1 κ u) *
      full 2 u)‖ ≤ E * (r 0 * (1 - r 1)) := by
    have e : ∑ u ∈ s, w u * (resI (D 0) η (m 0 u) * (∑ κ ∈ range (D 1), gap 1 κ u) * full 2 u) =
        ∑ κ ∈ range (D 0), ∑ κ' ∈ range (D 1), ∑ u ∈ s,
          w u * (res 0 κ u * gap 1 κ' u * full 2 u) := by
      have pu : ∀ u, w u * (resI (D 0) η (m 0 u) * (∑ κ ∈ range (D 1), gap 1 κ u) * full 2 u) =
          ∑ κ ∈ range (D 0), ∑ κ' ∈ range (D 1), w u * (res 0 κ u * gap 1 κ' u * full 2 u) := by
        intro u
        simp only [resI, hres]
        rw [sum_mul_sum, sum_mul, mul_sum]
        refine sum_congr rfl fun κ _ => ?_
        rw [sum_mul, mul_sum]
      simp_rw [pu]
      rw [sum_comm]; refine sum_congr rfl fun κ _ => ?_; rw [sum_comm]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ κ ∈ range (D 0), ‖∑ κ' ∈ range (D 1), ∑ u ∈ s,
          w u * (res 0 κ u * gap 1 κ' u * full 2 u)‖
        ≤ ∑ κ ∈ range (D 0), ∑ κ' ∈ range (D 1), E * (2 * η * (1 / D 1 - 2 * η)) :=
          sum_le_sum fun κ _ => (norm_sum_le _ _).trans (sum_le_sum fun κ' _ => by
          have := box_bound s w m D hF ![(κ : ℝ) / D 0 - η, (κ' : ℝ) / D 1 + η, -η]
            ![(κ : ℝ) / D 0 + η, ((κ' : ℝ) + 1) / D 1 - η, 1 - η]
            (fun i => by fin_cases i <;> simp [hgle] <;> linarith) 1
            (fun t h1 h2 => hgapnr 1 κ' t h1 h2)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons] at this
          rw [hglen] at this
          have e2 : (κ : ℝ) / D 0 + η - ((κ : ℝ) / D 0 - η) = 2 * η := by ring
          rw [e2] at this
          have e3 : (1 : ℝ) - η - -η = 1 := by ring
          rw [e3, mul_one] at this
          simpa [hres, hgap, hfull] using this)
      _ = E * (r 0 * (1 - r 1)) := by
          have h1 := (hD0 1).ne'
          simp only [sum_const, card_range, nsmul_eq_mul, hr]; field_simp
  have T3 : ‖∑ u ∈ s, w u * (resI (D 0) η (m 0 u) * resI (D 1) η (m 1 u) *
      (∑ κ ∈ range (D 2), gap 2 κ u))‖ ≤ E * (r 0 * r 1 * (1 - r 2)) := by
    have e : ∑ u ∈ s, w u * (resI (D 0) η (m 0 u) * resI (D 1) η (m 1 u) *
        (∑ κ ∈ range (D 2), gap 2 κ u)) =
        ∑ κ ∈ range (D 0), ∑ κ' ∈ range (D 1), ∑ κ'' ∈ range (D 2), ∑ u ∈ s,
          w u * (res 0 κ u * res 1 κ' u * gap 2 κ'' u) := by
      have pu : ∀ u, w u * (resI (D 0) η (m 0 u) * resI (D 1) η (m 1 u) *
          (∑ κ ∈ range (D 2), gap 2 κ u)) = ∑ κ ∈ range (D 0), ∑ κ' ∈ range (D 1),
            ∑ κ'' ∈ range (D 2), w u * (res 0 κ u * res 1 κ' u * gap 2 κ'' u) := by
        intro u
        simp only [resI, hres]
        rw [sum_mul_sum, sum_mul, mul_sum]
        refine sum_congr rfl fun κ _ => ?_
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun κ' _ => ?_
        rw [mul_sum, mul_sum]
      simp_rw [pu]
      rw [sum_comm]; refine sum_congr rfl fun κ _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun κ' _ => ?_
      rw [sum_comm]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ κ ∈ range (D 0), ‖∑ κ' ∈ range (D 1), ∑ κ'' ∈ range (D 2), ∑ u ∈ s,
          w u * (res 0 κ u * res 1 κ' u * gap 2 κ'' u)‖
        ≤ ∑ κ ∈ range (D 0), ∑ κ' ∈ range (D 1), ∑ κ'' ∈ range (D 2),
            E * (2 * η * (2 * η) * (1 / D 2 - 2 * η)) :=
          sum_le_sum fun κ _ => (norm_sum_le _ _).trans (sum_le_sum fun κ' _ =>
            (norm_sum_le _ _).trans (sum_le_sum fun κ'' _ => by
          have := box_bound s w m D hF ![(κ : ℝ) / D 0 - η, (κ' : ℝ) / D 1 - η,
              (κ'' : ℝ) / D 2 + η]
            ![(κ : ℝ) / D 0 + η, (κ' : ℝ) / D 1 + η, ((κ'' : ℝ) + 1) / D 2 - η]
            (fun i => by fin_cases i <;> simp [hgle] <;> linarith) 2
            (fun t h1 h2 => hgapnr 2 κ'' t h1 h2)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons] at this
          rw [hglen] at this
          have e2 : ∀ x : ℝ, x + η - (x - η) = 2 * η := fun x => by ring
          rw [e2, e2] at this
          exact (by simpa [hres, hgap, hfull] using this)))
      _ = E * (r 0 * r 1 * (1 - r 2)) := by
          have h2 := (hD0 2).ne'
          simp only [sum_const, card_range, nsmul_eq_mul, hr]; field_simp
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have hr0 : ∀ i, 0 ≤ r i := fun i => by simp only [hr]; positivity
  have hr1 : ∀ i, r i ≤ 1 := fun i => hηD i
  have : E * (1 - r 0) + E * (r 0 * (1 - r 1)) + E * (r 0 * r 1 * (1 - r 2)) ≤ E := by
    have h01 := mul_nonneg (hr0 0) (hr0 1)
    have := mul_nonneg (mul_nonneg h01 (hr0 2)) hE
    nlinarith
  linarith

/-! ## The resonant boxes: summing over `κ` -/

/-- `Σ_κ ∫_{κ/D-η}^{κ/D+η} e(tm) dt = D [D ∣ m] ∫_{-η}^{η} e(βm) dβ`. -/
theorem resI_eq (D : ℕ) (hD : 0 < D) (η : ℝ) (m : ℤ) :
    resI D η m = (if (D : ℤ) ∣ m then (D : ℂ) else 0) * ∫ β in (-η)..η, ee (β * m) := by
  unfold resI
  have h : ∀ κ : ℕ, (∫ t in ((κ : ℝ) / D - η)..((κ : ℝ) / D + η), ee (t * m)) =
      ee ((κ : ℝ) * m / D) * ∫ β in (-η)..η, ee (β * m) := by
    intro κ
    have := intervalIntegral.integral_comp_add_right (fun t => ee (t * m)) ((κ : ℝ) / D)
      (a := -η) (b := η)
    rw [show -η + (κ : ℝ) / D = (κ : ℝ) / D - η by ring, add_comm η] at this
    rw [← this, ← intervalIntegral.integral_const_mul]
    congr 1; ext β; rw [← ee_add]; congr 1; ring
  simp_rw [h]
  rw [← sum_mul, sum_ee_div hD]

/-! ## Parseval, the integral (`eq:Mint`) and the triple-product bound -/

/-- Parseval with arbitrary coefficients: `∫₀¹ |Σ_{v ∈ A} c_v e(aθv)|² dθ = Σ |c_v|²` (`a ≠ 0`). -/
theorem integral_normSq_coef (A : Finset ℕ) (c : ℕ → ℂ) {a : ℤ} (ha : a ≠ 0) :
    ∫ θ in (0 : ℝ)..1, ‖∑ v ∈ A, c v * ee (a * θ * v)‖ ^ 2 = ∑ v ∈ A, ‖c v‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpt : ∀ θ : ℝ, ((‖∑ v ∈ A, c v * ee (a * θ * v)‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ A, ∑ v ∈ A, (c v * conj (c u)) * ee (((a * ((v : ℤ) - u) : ℤ) : ℝ) * θ) := by
    intro θ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rw [map_sum, sum_mul_sum, sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [map_mul, conj_ee]
    have : ee (a * θ * v) * ee (-(a * θ * u)) = ee (((a * ((v : ℤ) - u) : ℤ) : ℝ) * θ) := by
      rw [← ee_add]; congr 1; push_cast; ring
    rw [← this]; ring
  simp_rw [hpt]
  have hc : ∀ u v : ℕ, Continuous (fun θ : ℝ => (c v * conj (c u)) *
      ee (((a * ((v : ℤ) - u) : ℤ) : ℝ) * θ)) := fun u v =>
    continuous_const.mul (continuous_ee.comp (continuous_const.mul continuous_id))
  have hint : ∀ u v : ℕ, IntervalIntegrable (fun θ : ℝ => (c v * conj (c u)) *
      ee (((a * ((v : ℤ) - u) : ℤ) : ℝ) * θ)) MeasureTheory.volume 0 1 := fun u v =>
    (hc u v).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum fun u _ =>
    (show Continuous fun θ : ℝ => ∑ v ∈ A, (c v * conj (c u)) *
      ee (((a * ((v : ℤ) - u) : ℤ) : ℝ) * θ) from
      continuous_finsetSum _ fun v _ => hc u v).intervalIntegrable _ _]
  have hin : ∀ u ∈ A, (∫ θ in (0 : ℝ)..1, ∑ v ∈ A, (c v * conj (c u)) *
      ee (((a * ((v : ℤ) - u) : ℤ) : ℝ) * θ)) = ((‖c u‖ ^ 2 : ℝ) : ℂ) := by
    intro u hu
    rw [intervalIntegral.integral_finsetSum fun v _ => hint u v]
    simp_rw [intervalIntegral.integral_const_mul, integral_ee_int]
    have hiff : ∀ v : ℕ, (a * ((v : ℤ) - u) = 0 ↔ v = u) := by
      intro v
      constructor
      · intro h
        rcases mul_eq_zero.1 h with h | h
        · exact absurd h ha
        · omega
      · rintro rfl; ring
    simp_rw [hiff, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq' A u, if_pos hu, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [sum_congr rfl hin]
  push_cast; ring

/-- Display (`eq:Mint`) with arbitrary phases:
`Σ_{a·u = n, u_i ∈ A_i} Λ(u₁)Λ(u₂)Λ(u₃) ∏ e(φ_i(u_i)) =
∫₀¹ ∏_i (Σ_{v ∈ A_i} Λ(v) e(φ_i(v) + a_iθv)) e(-nθ) dθ`. -/
theorem Mint (a : Fin 3 → ℤ) (n : ℤ) (A : Fin 3 → Finset ℕ) (φ : Fin 3 → ℕ → ℝ) :
    ∑ u ∈ SolA a n A, (wt3 u : ℂ) * (ee (φ 0 u.1) * ee (φ 1 u.2.1) * ee (φ 2 u.2.2)) =
      ∫ θ in (0 : ℝ)..1, (∑ v ∈ A 0, (Λ v : ℂ) * ee (φ 0 v + a 0 * θ * v)) *
        (∑ v ∈ A 1, (Λ v : ℂ) * ee (φ 1 v + a 1 * θ * v)) *
        (∑ v ∈ A 2, (Λ v : ℂ) * ee (φ 2 v + a 2 * θ * v)) * ee (-(n * θ)) := by
  have hpt : ∀ θ : ℝ, (∑ v ∈ A 0, (Λ v : ℂ) * ee (φ 0 v + a 0 * θ * v)) *
      (∑ v ∈ A 1, (Λ v : ℂ) * ee (φ 1 v + a 1 * θ * v)) *
      (∑ v ∈ A 2, (Λ v : ℂ) * ee (φ 2 v + a 2 * θ * v)) * ee (-(n * θ)) =
      ∑ u ∈ A 0 ×ˢ A 1 ×ˢ A 2, (wt3 u : ℂ) * (ee (φ 0 u.1) * ee (φ 1 u.2.1) * ee (φ 2 u.2.2)) *
        ee (((a 0 * u.1 + a 1 * u.2.1 + a 2 * u.2.2 - n : ℤ) : ℝ) * θ) := by
    intro θ
    rw [prod3_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [wt3]
    have : ee (φ 0 u.1 + a 0 * θ * u.1) * ee (φ 1 u.2.1 + a 1 * θ * u.2.1) *
        ee (φ 2 u.2.2 + a 2 * θ * u.2.2) * ee (-(n * θ)) =
        (ee (φ 0 u.1) * ee (φ 1 u.2.1) * ee (φ 2 u.2.2)) *
          ee (((a 0 * u.1 + a 1 * u.2.1 + a 2 * u.2.2 - n : ℤ) : ℝ) * θ) := by
      simp only [← ee_add]; congr 1; push_cast; ring
    push_cast at this ⊢
    linear_combination ((Λ u.1 : ℂ) * Λ u.2.1 * Λ u.2.2) * this
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro u _
    exact (continuous_const.mul (continuous_ee.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  simp_rw [intervalIntegral.integral_const_mul, integral_ee_int]
  unfold SolA
  rw [sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : a 0 * u.1 + a 1 * u.2.1 + a 2 * u.2.2 = n
  · rw [if_pos h, if_pos (by rw [h]; ring), mul_one]
  · rw [if_neg h, if_neg (by intro h'; apply h; linarith), mul_zero]

/-- If one fixed factor is at most `M` at every `θ`, and each factor has `∫₀¹ |f|² ≤ Q`, then
`|∫₀¹ f₀f₁f₂e| ≤ MQ` (the last display of Section 4, with `xy ≤ (x²+y²)/2` in place of
Cauchy–Schwarz). -/
theorem norm_integral_fixed_le (g p q e : ℝ → ℂ) (hg : Continuous g) (hp : Continuous p)
    (hq : Continuous q) (hec : Continuous e) (he : ∀ θ, ‖e θ‖ ≤ 1) {M Q : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ θ, ‖g θ‖ ≤ M) (hQp : ∫ θ in (0 : ℝ)..1, ‖p θ‖ ^ 2 ≤ Q)
    (hQq : ∫ θ in (0 : ℝ)..1, ‖q θ‖ ^ 2 ≤ Q) :
    ‖∫ θ in (0 : ℝ)..1, g θ * p θ * q θ * e θ‖ ≤ M * Q := by
  have hpt : ∀ θ, ‖g θ * p θ * q θ * e θ‖ ≤ M / 2 * (‖p θ‖ ^ 2 + ‖q θ‖ ^ 2) := by
    intro θ
    simp only [norm_mul]
    have n1 := norm_nonneg (p θ); have n2 := norm_nonneg (q θ)
    have n0 := norm_nonneg (g θ); have ne := norm_nonneg (e θ)
    have h3 : ‖g θ‖ * ‖p θ‖ * ‖q θ‖ * ‖e θ‖ ≤ ‖g θ‖ * ‖p θ‖ * ‖q θ‖ :=
      mul_le_of_le_one_right (by positivity) (he θ)
    refine h3.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right (hM θ) (mul_nonneg n1 n2), sq_nonneg (‖p θ‖ - ‖q θ‖)]
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
  have i1 : Continuous fun θ => ‖g θ * p θ * q θ * e θ‖ := (((hg.mul hp).mul hq).mul hec).norm
  have cp : Continuous fun θ => ‖p θ‖ ^ 2 := hp.norm.pow 2
  have cq : Continuous fun θ => ‖q θ‖ ^ 2 := hq.norm.pow 2
  refine (intervalIntegral.integral_mono_on (by norm_num) (i1.intervalIntegrable _ _)
    ((show Continuous fun θ => M / 2 * (‖p θ‖ ^ 2 + ‖q θ‖ ^ 2) from
      continuous_const.mul (cp.add cq)).intervalIntegrable _ _) (fun θ _ => hpt θ)).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (cp.intervalIntegrable _ _) (cq.intervalIntegrable _ _)]
  nlinarith

/-! ## The non-resonant bound (`eq:nonres`) from P1 and P5 -/

/-- `Σ_{u ≤ z} Λ(u) e(γ s_g(u) + θu)`, the sum of P1. -/
noncomputable def SP (g z : ℕ) (γ θ : ℝ) : ℂ :=
  ∑ u ∈ Icc 1 z, (Λ u : ℂ) * ee (γ * sg g u + θ * u)

/-- P1 for every `z ≤ X`, with the right side at `X` (it is non-decreasing in `x`). -/
theorem SP_bound {g : ℕ} {K c : ℝ} (h1 : D1Main.P1K g K c) (hK : 0 ≤ K) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {X z : ℕ} (hz : z ≤ X) (γ θ : ℝ) :
    ‖SP g z γ θ‖ ≤ K * Real.log X ^ 4 * (X : ℝ) ^ (1 - c * dnorm (((g : ℝ) - 1) * γ) ^ 2) := by
  set d := dnorm (((g : ℝ) - 1) * γ) with hdd
  have hd0 : 0 ≤ d := dnorm_nonneg _
  have hd : d ≤ 1 / 2 := abs_sub_round _
  have he : 0 ≤ 1 - c * d ^ 2 := by nlinarith
  have hlX : 0 ≤ Real.log X := Real.log_natCast_nonneg X
  have hRHS : 0 ≤ K * Real.log X ^ 4 * (X : ℝ) ^ (1 - c * d ^ 2) :=
    mul_nonneg (mul_nonneg hK (pow_nonneg hlX 4)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rcases Nat.lt_or_ge z 2 with hz2 | hz2
  · have : SP g z γ θ = 0 := by
      unfold SP; refine sum_eq_zero fun u hu => ?_; rw [mem_Icc] at hu
      have : u = 1 := by omega
      subst this; simp
    rw [this, norm_zero]; exact hRHS
  · refine (h1 γ θ z hz2).trans ?_
    have hzX : (z : ℝ) ≤ X := by exact_mod_cast hz
    have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
    have hl : Real.log z ^ 4 ≤ Real.log X ^ 4 :=
      pow_le_pow_left₀ (Real.log_nonneg hz1) (Real.log_le_log (by linarith) hzX) 4
    have hp : (z : ℝ) ^ (1 - c * d ^ 2) ≤ (X : ℝ) ^ (1 - c * d ^ 2) :=
      Real.rpow_le_rpow (by linarith) hzX he
    have h0 : 0 ≤ (z : ℝ) ^ (1 - c * d ^ 2) := Real.rpow_nonneg (by linarith) _
    calc K * Real.log z ^ 4 * (z : ℝ) ^ (1 - c * d ^ 2)
        ≤ K * Real.log X ^ 4 * (z : ℝ) ^ (1 - c * d ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hK) h0
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (mul_nonneg hK (pow_nonneg hlX 4))

/-- `T_i` with the phase `β(s_g(v) - k)`: `Σ_{v ∈ (x,y]} Λ(v) e(β(s_g(v)-k) + θv) =
e(-βk)(S_y - S_x)`. -/
theorem T_eq (g x y : ℕ) (hxy : x ≤ y) (b θ : ℝ) (k : ℤ) :
    ∑ v ∈ Ioc x y, (Λ v : ℂ) * ee (b * ((((sg g v : ℤ) - k : ℤ)) : ℝ) + θ * v) =
      ee (-(b * k)) * (SP g y b θ - SP g x b θ) := by
  have hdiff : SP g y b θ - SP g x b θ = ∑ v ∈ Ioc x y, (Λ v : ℂ) * ee (b * sg g v + θ * v) := by
    unfold SP
    rw [show Icc 1 y = Ioc 0 y from rfl, show Icc 1 x = Ioc 0 x from rfl,
      ← sum_Ioc_consecutive _ (Nat.zero_le x) hxy]
    ring
  rw [hdiff, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have : ee (b * ((((sg g v : ℤ) - k : ℤ)) : ℝ) + θ * v) = ee (-(b * k)) * ee (b * sg g v + θ * v) := by
    rw [← ee_add]; congr 1; push_cast; ring
  rw [this]; ring

/-- The exponents `m_i(u) = s^{(i)}(u_i) - k_i`. -/
def mexp (gb : Fin 3 → ℕ) (kk : Fin 3 → ℤ) (i : Fin 3) (u : ℕ × ℕ × ℕ) : ℤ :=
  (sg (gb i) (cmp u i) : ℤ) - kk i

/-- **Display (`eq:nonres`)**, first form. If some `γ_j` is non-resonant (`‖(g_j - 1)γ_j‖ ≥ η`),
then `|M(γ) e(-γ·k)| ≤ 2K₁ (log X)⁴ X^{1 - c₀η²} · 0.73 X L`. From P1 (with common constants
`K₁ ≥ 0`, `c₀ ∈ [0,1]` for the three bases), P5, (`eq:Mint`) and Parseval. -/
theorem nonres_bound (h5 : D1Main.P5) {K₁ c₀ : ℝ} (gb : Fin 3 → ℕ) (hP1 : ∀ i, D1Main.P1K (gb i) K₁ c₀)
    (hK₁ : 0 ≤ K₁) (hc0 : 0 ≤ c₀) (hc1 : c₀ ≤ 1) (a : Fin 3 → ℤ) (ha : ∀ i, a i ≠ 0) (n : ℤ)
    {X : ℕ} (hX : 1 ≤ X) (x y : Fin 3 → ℕ) (hxy : ∀ i, x i ≤ y i) (hyX : ∀ i, y i ≤ X)
    (kk : Fin 3 → ℤ) {η : ℝ} (hη : 0 ≤ η) (bv : Fin 3 → ℝ)
    (hnr : ∃ j, η ≤ dnorm (((gb j : ℝ) - 1) * bv j)) :
    ‖∑ u ∈ SolA a n (fun i => Ioc (x i) (y i)), (wt3 u : ℂ) *
        (ee (bv 0 * (mexp gb kk 0 u : ℝ)) * ee (bv 1 * (mexp gb kk 1 u : ℝ)) *
          ee (bv 2 * (mexp gb kk 2 u : ℝ)))‖ ≤
      2 * K₁ * Real.log X ^ 4 * (X : ℝ) ^ (1 - c₀ * η ^ 2) * (0.73 * X * Lof X) := by
  set φ : Fin 3 → ℕ → ℝ := fun i v => bv i * ((((sg (gb i) v : ℤ) - kk i : ℤ)) : ℝ) with hφ
  have hL : ∑ u ∈ SolA a n (fun i => Ioc (x i) (y i)), (wt3 u : ℂ) *
        (ee (bv 0 * (mexp gb kk 0 u : ℝ)) * ee (bv 1 * (mexp gb kk 1 u : ℝ)) *
          ee (bv 2 * (mexp gb kk 2 u : ℝ))) =
      ∑ u ∈ SolA a n (fun i => Ioc (x i) (y i)), (wt3 u : ℂ) *
        (ee (φ 0 u.1) * ee (φ 1 u.2.1) * ee (φ 2 u.2.2)) := rfl
  rw [hL, Mint]
  set f : Fin 3 → ℝ → ℂ := fun i θ => ∑ v ∈ Ioc (x i) (y i), (Λ v : ℂ) * ee (φ i v + a i * θ * v)
    with hf
  have hfc : ∀ i, Continuous (f i) := fun i => continuous_finsetSum _ fun v _ =>
    continuous_const.mul (continuous_ee.comp (by fun_prop))
  set M := 2 * K₁ * Real.log X ^ 4 * (X : ℝ) ^ (1 - c₀ * η ^ 2) with hM
  set Q := 0.73 * (X : ℝ) * Lof X with hQ
  have hlX : 0 ≤ Real.log X := Real.log_natCast_nonneg X
  have hM0 : 0 ≤ M :=
    mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hlX 4)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨j, hj⟩ := hnr
  have hfj : ∀ θ, ‖f j θ‖ ≤ M := by
    intro θ
    simp only [hf, hφ]
    rw [T_eq _ _ _ (hxy j), norm_mul, norm_ee, one_mul]
    have b1 := SP_bound (hP1 j) hK₁ hc0 hc1 (hyX j) (bv j) (a j * θ)
    have b2 := SP_bound (hP1 j) hK₁ hc0 hc1 ((hxy j).trans (hyX j)) (bv j) (a j * θ)
    have hmono : (X : ℝ) ^ (1 - c₀ * dnorm (((gb j : ℝ) - 1) * bv j) ^ 2) ≤
        (X : ℝ) ^ (1 - c₀ * η ^ 2) := by
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX)
      have := pow_le_pow_left₀ hη hj 2
      nlinarith
    have hK0 : 0 ≤ K₁ * Real.log X ^ 4 := mul_nonneg hK₁ (pow_nonneg hlX 4)
    have := mul_le_mul_of_nonneg_left hmono hK0
    refine (norm_sub_le _ _).trans ?_
    simp only [hM]
    nlinarith
  have hfQ : ∀ i, ∫ θ in (0 : ℝ)..1, ‖f i θ‖ ^ 2 ≤ Q := by
    intro i
    have e : ∀ θ : ℝ, f i θ =
        ∑ v ∈ Ioc (x i) (y i), ((Λ v : ℂ) * ee (φ i v)) * ee (a i * θ * v) := fun θ =>
      sum_congr rfl fun v _ => by rw [ee_add]; ring
    rw [intervalIntegral.integral_congr (g := fun θ : ℝ =>
        ‖∑ v ∈ Ioc (x i) (y i), ((Λ v : ℂ) * ee (φ i v)) * ee (a i * θ * v)‖ ^ 2)
      (fun θ _ => by simp only [e θ]), integral_normSq_coef _ _ (ha i)]
    simp only [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine le_trans ?_ (P5_sq h5 hX)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro v hv
    rw [mem_Ioc] at hv; rw [mem_Icc]
    exact ⟨by omega, hv.2.trans (hyX i)⟩
  have hec : Continuous fun θ : ℝ => ee (-(n * θ)) := continuous_ee.comp (by fun_prop)
  have he : ∀ θ : ℝ, ‖ee (-(n * θ))‖ ≤ 1 := fun θ => le_of_eq (norm_ee _)
  fin_cases j
  · exact norm_integral_fixed_le (f 0) (f 1) (f 2) _ (hfc 0) (hfc 1) (hfc 2) hec he hM0 hfj
      (hfQ 1) (hfQ 2)
  · have := norm_integral_fixed_le (f 1) (f 0) (f 2) _ (hfc 1) (hfc 0) (hfc 2) hec he hM0 hfj
      (hfQ 0) (hfQ 2)
    refine le_trans (le_of_eq (congrArg norm (intervalIntegral.integral_congr fun θ _ => ?_))) this
    ring
  · have := norm_integral_fixed_le (f 2) (f 0) (f 1) _ (hfc 2) (hfc 0) (hfc 1) hec he hM0 hfj
      (hfQ 0) (hfQ 1)
    refine le_trans (le_of_eq (congrArg norm (intervalIntegral.integral_congr fun θ _ => ?_))) this
    ring

/-- `X ≥ 2^{L-1}`, i.e. `(L - 1) ln 2 ≤ ln X`, for `X ≥ 1`. -/
theorem log_ge_L {X : ℕ} (hX : 1 ≤ X) : ((Lof X : ℝ) - 1) * Real.log 2 ≤ Real.log X := by
  have hp : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hpR : ((2 : ℝ) ^ Nat.log 2 X) ≤ X := by exact_mod_cast hp
  have := Real.log_le_log (by positivity) hpR
  rw [Real.log_pow] at this
  have e : ((Lof X : ℝ) - 1) = (Nat.log 2 X : ℝ) := by unfold Lof; push_cast; ring
  rw [e]; exact this

/-- **Display (`eq:save`)**: `X^{-c₀η²} ≤ L⁻⁷`, for `η = K₂ √(ln L / L)`, `K₂² ≥ 8/(c₀ ln 2)`,
`L ≥ 8`. -/
theorem eq_save {X : ℕ} (hL : 8 ≤ (Lof X : ℝ)) {c₀ K₂ η : ℝ} (hc : 0 < c₀)
    (hK : 8 / (c₀ * Real.log 2) ≤ K₂ ^ 2)
    (hη : η = K₂ * Real.sqrt (Real.log (Lof X) / Lof X)) :
    (X : ℝ) ^ (-(c₀ * η ^ 2)) ≤ 1 / (Lof X : ℝ) ^ 7 := by
  set L : ℝ := (Lof X : ℝ) with hLdef
  have hX : 1 ≤ X := by
    by_contra h; have : X = 0 := by omega
    rw [hLdef, this] at hL; simp [Lof] at hL
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hL0 : 0 < L := by linarith
  have hA : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hη2 : η ^ 2 = K₂ ^ 2 * (Real.log L / L) := by
    rw [hη, mul_pow, Real.sq_sqrt (div_nonneg hA hL0.le)]
  have hcK : 8 / Real.log 2 ≤ c₀ * K₂ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hK hc.le
    rwa [show c₀ * (8 / (c₀ * Real.log 2)) = 8 / Real.log 2 by field_simp] at this
  have hlogX := log_ge_L hX
  -- `c₀ η² ln X ≥ 7 ln L`
  have key : 7 * Real.log L ≤ c₀ * η ^ 2 * Real.log X := by
    rw [hη2]
    have h1 : c₀ * (K₂ ^ 2 * (Real.log L / L)) * Real.log X ≥
        8 / Real.log 2 * (Real.log L / L) * ((L - 1) * Real.log 2) := by
      have hq : 0 ≤ Real.log L / L := div_nonneg hA hL0.le
      have := mul_le_mul hcK hlogX (by nlinarith) (by nlinarith [hcK, show 0 < 8 / Real.log 2 by positivity])
      calc 8 / Real.log 2 * (Real.log L / L) * ((L - 1) * Real.log 2)
          = (8 / Real.log 2 * ((L - 1) * Real.log 2)) * (Real.log L / L) := by ring
        _ ≤ (c₀ * K₂ ^ 2 * Real.log X) * (Real.log L / L) := mul_le_mul_of_nonneg_right this hq
        _ = _ := by ring
    have h2 : 8 / Real.log 2 * (Real.log L / L) * ((L - 1) * Real.log 2) =
        8 * Real.log L * ((L - 1) / L) := by field_simp
    have h3 : 7 / 8 ≤ (L - 1) / L := by rw [le_div_iff₀ hL0]; linarith
    have : 7 * Real.log L ≤ 8 * Real.log L * ((L - 1) / L) := by nlinarith
    linarith
  rw [Real.rpow_def_of_pos hX0]
  have hLe : 1 / L ^ 7 = Real.exp (-(7 * Real.log L)) := by
    rw [Real.exp_neg, show (7 : ℝ) * Real.log L = ((7 : ℕ) : ℝ) * Real.log L by norm_num,
      ← Real.log_pow, Real.exp_log (by positivity)]; ring
  rw [hLe, Real.exp_le_exp]
  linarith

/-- **Display (`eq:nonres`)**: under the conditions of `eq_save`,
`2K₁ (log X)⁴ X^{1-c₀η²} · 0.73 X L ≤ 0.4 K₁ X² L⁻²`. -/
theorem eq_nonres_arith {X : ℕ} (hL : 8 ≤ (Lof X : ℝ)) {K₁ c₀ K₂ η : ℝ} (hK₁ : 0 ≤ K₁)
    (hc : 0 < c₀) (hK : 8 / (c₀ * Real.log 2) ≤ K₂ ^ 2)
    (hη : η = K₂ * Real.sqrt (Real.log (Lof X) / Lof X)) :
    2 * K₁ * Real.log X ^ 4 * (X : ℝ) ^ (1 - c₀ * η ^ 2) * (0.73 * X * Lof X) ≤
      0.4 * K₁ * (X : ℝ) ^ 2 / (Lof X : ℝ) ^ 2 := by
  set L : ℝ := (Lof X : ℝ) with hLdef
  have hX : 1 ≤ X := by
    by_contra h; have : X = 0 := by omega
    rw [hLdef, this] at hL; simp [Lof] at hL
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hL0 : 0 < L := by linarith
  have hs := eq_save hL hc hK hη
  have hsplit : (X : ℝ) ^ (1 - c₀ * η ^ 2) = X * (X : ℝ) ^ (-(c₀ * η ^ 2)) := by
    rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
  have hlog : Real.log X ^ 4 ≤ 0.24 * L ^ 4 := by
    have h1 := log_lt_L_mul_log_two hX
    have h0 : 0 ≤ Real.log X := Real.log_natCast_nonneg X
    have h2 := Real.log_two_lt_d9
    have h3 : Real.log X ^ 4 ≤ (L * Real.log 2) ^ 4 := pow_le_pow_left₀ h0 h1.le 4
    have h4 : Real.log 2 ^ 4 ≤ 0.24 := by
      have h5 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have : Real.log 2 ^ 4 ≤ 0.6931471808 ^ 4 := pow_le_pow_left₀ h5.le h2.le 4
      norm_num at this ⊢; linarith
    calc Real.log X ^ 4 ≤ (L * Real.log 2) ^ 4 := h3
      _ = L ^ 4 * Real.log 2 ^ 4 := by ring
      _ ≤ L ^ 4 * 0.24 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 0.24 * L ^ 4 := by ring
  rw [hsplit]
  have hp0 : 0 ≤ (X : ℝ) ^ (-(c₀ * η ^ 2)) := Real.rpow_nonneg hX0.le _
  have hl0 : 0 ≤ Real.log X ^ 4 := pow_nonneg (Real.log_natCast_nonneg X) 4
  calc 2 * K₁ * Real.log X ^ 4 * (X * (X : ℝ) ^ (-(c₀ * η ^ 2))) * (0.73 * X * L)
      = 1.46 * K₁ * X ^ 2 * L * (Real.log X ^ 4 * (X : ℝ) ^ (-(c₀ * η ^ 2))) := by ring
    _ ≤ 1.46 * K₁ * X ^ 2 * L * (0.24 * L ^ 4 * (1 / L ^ 7)) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul hlog hs hp0 (by positivity))
        positivity
    _ = 0.3504 * K₁ * X ^ 2 / L ^ 2 := by field_simp; ring
    _ ≤ 0.4 * K₁ * X ^ 2 / L ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : 0 ≤ K₁ * (X : ℝ) ^ 2 := by positivity
        nlinarith

/-! ## Assembly of (`eq:reduced`) -/

/-- Detection (`eq:detect`) in finite form: `R_k = Σ_u Λ(u₁)Λ(u₂)Λ(u₃) ∏ [s^{(i)}(u_i) = k_i]`. -/
theorem Rk_eq (gb : Fin 3 → ℕ) (a : Fin 3 → ℤ) (n : ℤ) (x y : Fin 3 → ℕ) (kk : Fin 3 → ℤ) :
    (Rk gb a n x y kk : ℂ) = ∑ u ∈ SolA a n (fun i => Ioc (x i) (y i)), (wt3 u : ℂ) *
      ((if mexp gb kk 0 u = 0 then 1 else 0) * (if mexp gb kk 1 u = 0 then 1 else 0) *
        (if mexp gb kk 2 u = 0 then 1 else 0)) := by
  unfold Rk
  push_cast
  rw [sum_filter]
  refine sum_congr rfl fun u _ => ?_
  have hiff : (∀ i, (sg (gb i) (cmp u i) : ℤ) = kk i) ↔
      mexp gb kk 0 u = 0 ∧ mexp gb kk 1 u = 0 ∧ mexp gb kk 2 u = 0 := by
    simp only [mexp, sub_eq_zero]
    exact ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩
  by_cases h : ∀ i, (sg (gb i) (cmp u i) : ℤ) = kk i
  · obtain ⟨h0, h1, h2⟩ := hiff.1 h
    simp [h, h0, h1, h2]
  · rw [if_neg h]
    rw [hiff] at h
    by_cases h0 : mexp gb kk 0 u = 0 <;> by_cases h1 : mexp gb kk 1 u = 0 <;>
      by_cases h2 : mexp gb kk 2 u = 0 <;> simp_all

/-- `(g-1) ∣ s_g(v) - k ↔ v ≡ k (mod g-1)` (since `s_g(v) ≡ v (mod g-1)`). -/
theorem dvd_mexp_iff (g : ℕ) (hg : 2 ≤ g) (v : ℕ) (k : ℤ) :
    ((g - 1 : ℕ) : ℤ) ∣ ((sg g v : ℤ) - k) ↔ (v : ℤ) ≡ k [ZMOD ((g - 1 : ℕ) : ℤ)] := by
  rcases Nat.lt_or_ge g 3 with h2 | h3
  · have : g - 1 = 1 := by omega
    rw [this]; simp [Int.ModEq, Int.emod_one]
  · have hgm : g % (g - 1) = 1 := by
      obtain ⟨d, rfl⟩ : ∃ d, g = d + 3 := ⟨g - 3, by omega⟩
      rw [show d + 3 - 1 = d + 2 by omega, show d + 3 = 1 + (d + 2) * 1 by ring,
        Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hm : v ≡ sg g v [MOD (g - 1)] := Nat.modEq_digits_sum (g - 1) g hgm v
    have hz : ((g - 1 : ℕ) : ℤ) ∣ ((sg g v : ℤ) - v) :=
      (Int.ModEq.dvd ((Int.natCast_modEq_iff).2 hm))
    rw [Int.modEq_iff_dvd]
    have e : ((sg g v : ℤ) - k) = ((sg g v : ℤ) - v) - (k - v) := by ring
    rw [e, dvd_sub_right hz]

/-- The resonant part: `Σ_u Λ³ ∏ (Σ_κ ∫_{κ/D_i ± η} e(t m_i)) = D ∫_𝒞 Σ* e(Σ β_i(s^{(i)} - k_i))`. -/
theorem resonant_eq (gb : Fin 3 → ℕ) (hgb : ∀ i, 2 ≤ gb i) (a : Fin 3 → ℤ) (n : ℤ)
    (x y : Fin 3 → ℕ) (kk : Fin 3 → ℤ) (η : ℝ) :
    ∑ u ∈ SolA a n (fun i => Ioc (x i) (y i)), (wt3 u : ℂ) *
        (resI (gb 0 - 1) η (mexp gb kk 0 u) * resI (gb 1 - 1) η (mexp gb kk 1 u) *
          resI (gb 2 - 1) η (mexp gb kk 2 u)) =
      (((gb 0 : ℝ) - 1) * ((gb 1 : ℝ) - 1) * ((gb 2 : ℝ) - 1) : ℝ) *
        box3 η (fun b1 b2 b3 => ∑ u ∈ Sstar gb a n x y kk, (wt3 u : ℂ) *
          ee (b1 * (sdig gb 0 u - kk 0) + b2 * (sdig gb 1 u - kk 1) +
            b3 * (sdig gb 2 u - kk 2))) := by
  set I : Fin 3 → ℕ × ℕ × ℕ → ℂ := fun i u => ∫ β in (-η)..η, ee (β * (mexp gb kk i u : ℝ))
    with hI
  have hD : ∀ i, 0 < gb i - 1 := fun i => by have := hgb i; omega
  have hDc : ∀ i, (((gb i - 1 : ℕ) : ℂ)) = ((gb i : ℝ) - 1 : ℝ) := fun i => by
    rw [Nat.cast_sub (by have := hgb i; omega)]; push_cast; ring
  -- the box as a sum over `Σ*`
  have hbox : box3 η (fun b1 b2 b3 => ∑ u ∈ Sstar gb a n x y kk, (wt3 u : ℂ) *
      ee (b1 * (sdig gb 0 u - kk 0) + b2 * (sdig gb 1 u - kk 1) + b3 * (sdig gb 2 u - kk 2))) =
      ∑ u ∈ Sstar gb a n x y kk, (wt3 u : ℂ) * (I 0 u * I 1 u * I 2 u) := by
    have e : (fun b1 b2 b3 => ∑ u ∈ Sstar gb a n x y kk, (wt3 u : ℂ) *
        ee (b1 * (sdig gb 0 u - kk 0) + b2 * (sdig gb 1 u - kk 1) + b3 * (sdig gb 2 u - kk 2))) =
        fun b1 b2 b3 => ∑ u ∈ Sstar gb a n x y kk, (wt3 u : ℂ) *
          (ee (b1 * (mexp gb kk 0 u : ℝ)) * ee (b2 * (mexp gb kk 1 u : ℝ)) *
            ee (b3 * (mexp gb kk 2 u : ℝ))) := by
      funext b1 b2 b3
      refine sum_congr rfl fun u _ => ?_
      rw [← ee_add, ← ee_add]; congr 2; simp only [mexp, sdig]; push_cast; ring
    rw [e]
    exact boxI_sum_prod _ _ (fun i u t => ee (t * (mexp gb kk i u : ℝ)))
      (fun i u => continuous_ee_mul _) (fun _ => -η) (fun _ => η)
  rw [hbox, mul_sum]
  -- `Σ*` as a filter
  have hS : Sstar gb a n x y kk = (SolA a n (fun i => Ioc (x i) (y i))).filter
      (fun u => ∀ i, (cmp u i : ℤ) ≡ kk i [ZMOD ((gb i - 1 : ℕ) : ℤ)]) := by
    ext u
    simp only [Sstar, SolA, D1Main.Aset, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h0, c0⟩, ⟨h1, c1⟩, ⟨h2, c2⟩⟩, he⟩
      refine ⟨⟨⟨h0, h1, h2⟩, he⟩, fun i => ?_⟩
      fin_cases i <;> simpa [D1Wiring.cmp]
    · rintro ⟨⟨⟨h0, h1, h2⟩, he⟩, hc⟩
      exact ⟨⟨⟨h0, by simpa [D1Wiring.cmp] using hc 0⟩, ⟨h1, by simpa [D1Wiring.cmp] using hc 1⟩,
        ⟨h2, by simpa [D1Wiring.cmp] using hc 2⟩⟩, he⟩
  rw [hS, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  simp only [resI_eq _ (hD _), dvd_mexp_iff _ (hgb _), mexp]
  have hcm : ∀ i, (cmp u i : ℤ) ≡ kk i [ZMOD ((gb i - 1 : ℕ) : ℤ)] ↔
      ((gb i - 1 : ℕ) : ℤ) ∣ ((sg (gb i) (cmp u i) : ℤ) - kk i) :=
    fun i => (dvd_mexp_iff _ (hgb i) _ _).symm
  by_cases h : ∀ i, (cmp u i : ℤ) ≡ kk i [ZMOD ((gb i - 1 : ℕ) : ℤ)]
  · rw [if_pos h, if_pos (h 0), if_pos (h 1), if_pos (h 2), hDc 0, hDc 1, hDc 2]
    simp only [hI, mexp]; push_cast; ring
  · rw [if_neg h]
    have : ¬ ((cmp u 0 : ℤ) ≡ kk 0 [ZMOD ((gb 0 - 1 : ℕ) : ℤ)] ∧
        (cmp u 1 : ℤ) ≡ kk 1 [ZMOD ((gb 1 - 1 : ℕ) : ℤ)] ∧
        (cmp u 2 : ℤ) ≡ kk 2 [ZMOD ((gb 2 - 1 : ℕ) : ℤ)]) := fun ⟨h0, h1, h2⟩ =>
      h fun i => by fin_cases i <;> assumption
    by_cases h0 : (cmp u 0 : ℤ) ≡ kk 0 [ZMOD ((gb 0 - 1 : ℕ) : ℤ)] <;>
      by_cases h1 : (cmp u 1 : ℤ) ≡ kk 1 [ZMOD ((gb 1 - 1 : ℕ) : ℤ)] <;>
      by_cases h2 : (cmp u 2 : ℤ) ≡ kk 2 [ZMOD ((gb 2 - 1 : ℕ) : ℤ)] <;> simp_all

theorem intervalIntegral_conj (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, conj (f x) = conj (∫ x in a..b, f x) := by
  simp only [intervalIntegral, integral_conj, map_sub]

/-- `∫_{-η}^{η} e(βm) dβ` is real. -/
theorem conj_integral_ee (η m : ℝ) :
    conj (∫ β in (-η)..η, ee (β * m)) = ∫ β in (-η)..η, ee (β * m) := by
  rw [← intervalIntegral_conj]
  simp_rw [conj_ee]
  have := intervalIntegral.integral_comp_neg (a := -η) (b := η) (fun β => ee (β * m))
  rw [neg_neg] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun β _ => ?_
  congr 1; ring

/-- The box integral of (`eq:reduced`) as a sum of products of one-variable integrals. -/
theorem box_eq (gb : Fin 3 → ℕ) (a : Fin 3 → ℤ) (n : ℤ) (x y : Fin 3 → ℕ) (kk : Fin 3 → ℤ)
    (η : ℝ) :
    box3 η (fun b1 b2 b3 => ∑ u ∈ Sstar gb a n x y kk, (wt3 u : ℂ) *
      ee (b1 * (sdig gb 0 u - kk 0) + b2 * (sdig gb 1 u - kk 1) + b3 * (sdig gb 2 u - kk 2))) =
      ∑ u ∈ Sstar gb a n x y kk, (wt3 u : ℂ) *
        ((∫ β in (-η)..η, ee (β * (mexp gb kk 0 u : ℝ))) *
          (∫ β in (-η)..η, ee (β * (mexp gb kk 1 u : ℝ))) *
          (∫ β in (-η)..η, ee (β * (mexp gb kk 2 u : ℝ)))) := by
  have e : (fun b1 b2 b3 => ∑ u ∈ Sstar gb a n x y kk, (wt3 u : ℂ) *
      ee (b1 * (sdig gb 0 u - kk 0) + b2 * (sdig gb 1 u - kk 1) + b3 * (sdig gb 2 u - kk 2))) =
      fun b1 b2 b3 => ∑ u ∈ Sstar gb a n x y kk, (wt3 u : ℂ) *
        (ee (b1 * (mexp gb kk 0 u : ℝ)) * ee (b2 * (mexp gb kk 1 u : ℝ)) *
          ee (b3 * (mexp gb kk 2 u : ℝ))) := by
    funext b1 b2 b3
    refine sum_congr rfl fun u _ => ?_
    rw [← ee_add, ← ee_add]; congr 2; simp only [mexp, sdig]; push_cast; ring
  rw [e]
  exact boxI_sum_prod _ _ (fun i u t => ee (t * (mexp gb kk i u : ℝ)))
    (fun i u => continuous_ee_mul _) (fun _ => -η) (fun _ => η)

theorem conj_box (gb : Fin 3 → ℕ) (a : Fin 3 → ℤ) (n : ℤ) (x y : Fin 3 → ℕ) (kk : Fin 3 → ℤ)
    (η : ℝ) :
    conj (box3 η (fun b1 b2 b3 => ∑ u ∈ Sstar gb a n x y kk, (wt3 u : ℂ) *
      ee (b1 * (sdig gb 0 u - kk 0) + b2 * (sdig gb 1 u - kk 1) + b3 * (sdig gb 2 u - kk 2)))) =
    box3 η (fun b1 b2 b3 => ∑ u ∈ Sstar gb a n x y kk, (wt3 u : ℂ) *
      ee (b1 * (sdig gb 0 u - kk 0) + b2 * (sdig gb 1 u - kk 1) + b3 * (sdig gb 2 u - kk 2))) := by
  rw [box_eq]
  simp only [map_sum, map_mul, Complex.conj_ofReal, conj_integral_ee]

/-- **Display (`eq:reduced`)**, from P1 and P5. Paper: D1 §4 (`sec:reduce`), (`eq:reduced`):
`R_k = D ∫_𝒞 Σ* e(Σ_i β_i(s^{(i)}(u_i) - k_i)) dβ + ξ · 0.4 K₁ X² L⁻²`, `|ξ| ≤ 1`.
Hypotheses: P1 for the three bases with common constants `K₁ > 0`, `c₀ ∈ (0,1]` (`hP1`; see
`P1_common` for obtaining them from `D1Main.P1`), P5, `L ≥ 8` ((C0)), `η = K₂√(ln L/L)` with
`K₂² ≥ 8/(c₀ ln 2)` (the choice of `K₂`), and `η ≤ 1/(2G)` ((C4)). The proof is the paper's:
detection (`eq:detect`), the resonant boxes, and (`eq:nonres`) from (`eq:Mint`), P1, Parseval
(`eq:parseval`), P5 and (`eq:save`). For integer `X`. Fully covered. -/
theorem eq_reduced (h5 : D1Main.P5) (gb : Fin 3 → ℕ) (hgb : ∀ i, 2 ≤ gb i) {K₁ c₀ K₂ η G : ℝ}
    (hP1 : ∀ i, D1Main.P1K (gb i) K₁ c₀) (hK₁ : 0 < K₁) (hc0 : 0 < c₀) (hc1 : c₀ ≤ 1)
    (a : Fin 3 → ℤ) (ha : ∀ i, a i ≠ 0) (n : ℤ) {X : ℕ} (x y : Fin 3 → ℕ)
    (hxy : ∀ i, x i ≤ y i) (hyX : ∀ i, y i ≤ X) (kk : Fin 3 → ℤ) (hL8 : 8 ≤ (Lof X : ℝ))
    (hK₂ : 8 / (c₀ * Real.log 2) ≤ K₂ ^ 2) (hK₂0 : 0 ≤ K₂)
    (hη : η = K₂ * Real.sqrt (Real.log (Lof X) / Lof X)) (hG : ∀ i, (gb i : ℝ) ≤ G)
    (hC4a : η ≤ 1 / (2 * G)) :
    ∃ ξ : ℝ, |ξ| ≤ 1 ∧ (Rk gb a n x y kk : ℂ) =
      (((gb 0 : ℝ) - 1) * ((gb 1 : ℝ) - 1) * ((gb 2 : ℝ) - 1) : ℝ) *
        box3 η (fun b1 b2 b3 => ∑ u ∈ Sstar gb a n x y kk, (wt3 u : ℂ) *
          ee (b1 * (sdig gb 0 u - kk 0) + b2 * (sdig gb 1 u - kk 1) +
            b3 * (sdig gb 2 u - kk 2))) +
        ((ξ * (0.4 * K₁ * (X : ℝ) ^ 2 / (Lof X : ℝ) ^ 2) : ℝ) : ℂ) := by
  have hX : 1 ≤ X := by
    by_contra h; have : X = 0 := by omega
    rw [this] at hL8; simp [Lof] at hL8
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hL0 : (0 : ℝ) < Lof X := by linarith
  set E := 0.4 * K₁ * (X : ℝ) ^ 2 / (Lof X : ℝ) ^ 2 with hE
  have hE0 : 0 < E := by positivity
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hg2 : ∀ i, (2 : ℝ) ≤ gb i := fun i => by exact_mod_cast hgb i
  have hG0 : 0 < G := by linarith [hg2 0, hG 0]
  have hDc : ∀ i, (((gb i - 1 : ℕ) : ℝ)) = (gb i : ℝ) - 1 := fun i => by
    rw [Nat.cast_sub (by have := hgb i; omega)]; push_cast; ring
  have hηD : ∀ i, 2 * η * ((gb i - 1 : ℕ) : ℝ) ≤ 1 := by
    intro i
    rw [hDc]
    have h1 : 2 * η * G ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hC4a; linarith
    nlinarith [hg2 i, hG i]
  have hred := reduction_abstract (SolA a n (fun i => Ioc (x i) (y i))) (fun u => (wt3 u : ℂ))
    (mexp gb kk) (fun i => gb i - 1) (fun i => by have := hgb i; omega) hη0 hηD hE0.le
    (by
      intro b1 b2 b3 hor
      have hnr : ∃ j, η ≤ dnorm (((gb j : ℝ) - 1) * ![b1, b2, b3] j) := by
        rcases hor with h | h | h
        · exact ⟨0, by rw [← hDc]; simpa using h⟩
        · exact ⟨1, by rw [← hDc]; simpa using h⟩
        · exact ⟨2, by rw [← hDc]; simpa using h⟩
      exact (nonres_bound h5 gb hP1 hK₁.le hc0.le hc1 a ha n hX x y hxy hyX kk hη0 ![b1, b2, b3]
        hnr).trans (eq_nonres_arith hL8 hK₁.le hc0 hK₂ hη))
  rw [← Rk_eq, resonant_eq gb hgb a n x y kk η] at hred
  set bx := box3 η (fun b1 b2 b3 => ∑ u ∈ Sstar gb a n x y kk, (wt3 u : ℂ) *
    ee (b1 * (sdig gb 0 u - kk 0) + b2 * (sdig gb 1 u - kk 1) + b3 * (sdig gb 2 u - kk 2)))
    with hbx
  set Dp : ℝ := ((gb 0 : ℝ) - 1) * ((gb 1 : ℝ) - 1) * ((gb 2 : ℝ) - 1) with hDp
  set r : ℂ := (Rk gb a n x y kk : ℂ) - (Dp : ℂ) * bx with hr
  have hconj : conj r = r := by
    rw [hr, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, hbx, conj_box]
  have hre : (r.re : ℂ) = r := Complex.conj_eq_iff_re.1 hconj
  refine ⟨r.re / E, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hE0, div_le_one hE0]
    exact (Complex.abs_re_le_norm r).trans hred
  · rw [div_mul_cancel₀ _ hE0.ne', hre, hr]; ring

/-- P1 for three bases gives common constants `K₁ = max K(g_i) ≥ 1` and `c₀ = min c(g_i) ∈ (0,1]`
(Section 2: "Put `K₁ = max_i K(g_i)` and `c₀ = min_i c(g_i)`"). -/
theorem P1_common (gb : Fin 3 → ℕ) (h1 : ∀ i, D1Main.P1 (gb i)) :
    ∃ K₁ c₀ : ℝ, 1 ≤ K₁ ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ i, D1Main.P1K (gb i) K₁ c₀ := by
  choose K c hK hc0 hc1 hP using h1
  refine ⟨max (K 0) (max (K 1) (K 2)), min (c 0) (min (c 1) (c 2)),
    le_max_of_le_left (hK 0), lt_min (hc0 0) (lt_min (hc0 1) (hc0 2)),
    (min_le_left _ _).trans (hc1 0), fun i => ?_⟩
  intro γ θ z hz
  refine (hP i γ θ z hz).trans ?_
  have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
  apply PublishedInputs.rhs_mono hz1
  · fin_cases i <;> simp
  · exact (hK 0).trans' (by norm_num) |>.trans (le_max_left _ _)
  · fin_cases i <;> simp

/-- **Theorem 1 (`thm:main`) from P1, P2, P5, the Lemma 5.1 data, and the parameter
conditions.** Paper: D1 §1.1, Theorem `thm:main`; proof in §§3–7.
This is `D1Wiring.thm_main_from_inputs` with its hypothesis (`eq:reduced`) removed: it is now
proved from P1 and P5 (`eq_reduced`). The constants: `K₁`, `c₀` are common P1 constants for the
three bases (`P1_common` obtains them from `D1Main.P1`), and `K₂ = max(√(8/(c₀ ln 2)),
√(2G log₂ G))` as in Section 3.

Remaining hypotheses: P1 (`h1`, with `1 ≤ K₁`, `0 < c₀ ≤ 1`), P2 (`h2`), P5 (`h5`); `h51`
(for each `β ∈ 𝒞`, the objects of Lemma 5.1 with (a), (b), (e)–(g), the grid spacing, and the
second statement of Lemma 6.2 for `ρ_i`, `V_i`); the parameter definitions (`μ, μ_i, λ_i, P, B,
η, K₂`); and the parameter conditions `L ≥ 8`, (C0) `P ≤ X^{2/5}`, `ℓ_i ≥ L/(2 log₂ g_i)`,
(C1) (in the form `2AF + 2AP/X < ⌊GP⌋⁻²`), (C3), (C4), with `K ≥ 1`, `Z ≥ 1`, `H + 1 > 0`.
That (C0)–(C3) hold for large `L` is not proved here. -/
theorem thm_main_from_inputs2 {C₂ K₁ c₀ : ℝ} (gb : Fin 3 → ℕ) (hgb : ∀ i, 2 ≤ gb i)
    (h1 : ∀ i, D1Main.P1K (gb i) K₁ c₀) (hK₁ : 1 ≤ K₁) (hc0 : 0 < c₀) (hc1 : c₀ ≤ 1)
    (h2 : D1Main.P2K C₂) (hC₂ : 0 ≤ C₂) (h5 : D1Main.P5)
    (a : Fin 3 → ℤ) (ha : ∀ i, a i ≠ 0) (n : ℤ)
    {X : ℕ} (x y : Fin 3 → ℕ) (hxy : ∀ i, x i ≤ y i) (hyX : ∀ i, y i ≤ X) (kk : Fin 3 → ℤ)
    (μ : ℕ) (μi lami : Fin 3 → ℕ) {G A F P K₂ η Z H B : ℝ} {K : ℕ}
    (hG : ∀ i, (gb i : ℝ) ≤ G) (hA : ∀ i, |(a i : ℝ)| ≤ A)
    (hL8 : 8 ≤ (Lof X : ℝ))
    (hK₂def : K₂ = max (Real.sqrt (8 / (c₀ * Real.log 2))) (Real.sqrt (2 * G * Real.logb 2 G)))
    (hηdef : η = K₂ * Real.sqrt (Real.log (Lof X) / Lof X))
    (hμdef : μ = ⌈Real.logb 2 (Lof X) ^ 3⌉₊)
    (hμi : ∀ i, μi i = ⌈(μ : ℝ) / Real.logb 2 (gb i)⌉₊)
    (hlami : ∀ i, lami i = ⌊Real.logb (gb i) ((X : ℝ) / 2 ^ μ)⌋₊)
    (hK : 1 ≤ K) (hZ : 1 ≤ Z) (hH : 0 < H + 1)
    (hPdef : P = (2 : ℝ) ^ ((μ : ℝ) / 8))
    (hBdef : B = 9 * C₂ * X ^ 2 * (Lof X : ℝ) ^ 5 * (2 : ℝ) ^ (-(μ : ℝ) / 16))
    (hP25 : P ≤ (X : ℝ) ^ (2 / 5 : ℝ))
    (hℓ : ∀ i, (Lof X : ℝ) / (2 * Real.logb 2 (gb i)) ≤ (ell μi lami i : ℝ))
    (hC1 : 2 * A * F + 2 * A * (P / X) < 1 / ((⌊G * P⌋₊ : ℕ) : ℝ) ^ 2)
    (hC3 : 2200 * (K : ℝ) ^ 6 * Z ^ (6 * K) * (1 / (H + 1) + B / (X : ℝ) ^ 2) ≤
      1 / (Lof X : ℝ) ^ 4)
    (hC4a : η ≤ 1 / (2 * G)) (hC4 : 144 * η ^ 3 ≤ 1)
    (h51 : ∀ b1 b2 b3 : ℝ, |b1| ≤ η → |b2| ≤ η → |b3| ≤ η →
      ∃ d : L51Data (Sstar gb a n x y kk)
        (fun i u => ee (![b1, b2, b3] i * (smid gb μi lami i u - mm gb μi lami i)))
        ![PhiE (gb 0) (ell μi lami 0) b1, PhiE (gb 1) (ell μi lami 1) b2,
          PhiE (gb 2) (ell μi lami 2) b3] (Lof X) Z H B G η K,
        (∀ i, ∀ t ∈ d.T i, |t| ≤ F) ∧ 2 * A * (P / X) ≤ d.ε) :
    |Rk gb a n x y kk - ((gb 0 : ℝ) - 1) * ((gb 1 : ℝ) - 1) * ((gb 2 : ℝ) - 1) *
        R0s (Sstar gb a n x y kk) * (pdist (gb 0) (ell μi lami 0) (kk 0) *
          pdist (gb 1) (ell μi lami 1) (kk 1) * pdist (gb 2) (ell μi lami 2) (kk 2))| ≤
      ((((gb 0 : ℝ) - 1) * ((gb 1 : ℝ) - 1) * ((gb 2 : ℝ) - 1)) *
          (96 * π * G * K₂ ^ 4 * (1 / Real.log 2 ^ 3 + 3) + 5) + 0.4 * K₁ +
          ((gb 0 : ℝ) - 1) * ((gb 1 : ℝ) - 1) * ((gb 2 : ℝ) - 1)) *
        (Real.log (Lof X) ^ 5 / (Lof X : ℝ) ^ 2) * R0s (Sstar gb a n x y kk) +
      ((((gb 0 : ℝ) - 1) * ((gb 1 : ℝ) - 1) * ((gb 2 : ℝ) - 1)) *
          (96 * π * G * K₂ ^ 4 * (1 / Real.log 2 ^ 3 + 3) + 5) + 0.4 * K₁ +
          ((gb 0 : ℝ) - 1) * ((gb 1 : ℝ) - 1) * ((gb 2 : ℝ) - 1)) *
        (X : ℝ) ^ 2 / (Lof X : ℝ) ^ 2 := by
  have hG2 : (2 : ℝ) ≤ G := (by exact_mod_cast hgb 0 : (2 : ℝ) ≤ gb 0).trans (hG 0)
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂def]; exact le_max_of_le_left (Real.sqrt_nonneg _)
  have hsq : ∀ t : ℝ, 0 ≤ t → Real.sqrt t ≤ K₂ → t ≤ K₂ ^ 2 := fun t ht h => by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg t) h 2
    rwa [Real.sq_sqrt ht] at this
  have hK₂a : 8 / (c₀ * Real.log 2) ≤ K₂ ^ 2 :=
    hsq _ (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
      (by rw [hK₂def]; exact le_max_left _ _)
  have hK₂b : 2 * G * Real.logb 2 G ≤ K₂ ^ 2 :=
    hsq _ (mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) (by linarith)))
      (by rw [hK₂def]; exact le_max_right _ _)
  have hred := eq_reduced h5 gb hgb h1 (by linarith) hc0 hc1 a ha n x y hxy hyX kk hL8 hK₂a
    hK₂0 hηdef hG hC4a
  exact thm_main_from_inputs h2 hC₂ h5 gb hgb a ha n x y hxy hyX kk μ μi lami hG hA
    (by linarith) hK₂0 hηdef hK₂b hμdef hμi hlami (by linarith) hK hZ hH hPdef hBdef hP25 hℓ
    hC1 hC3 hC4a hC4 hred h51

end DigitSums.D1Reduced

#print axioms DigitSums.D1Reduced.boxI_sum_prod
#print axioms DigitSums.D1Reduced.reduction_abstract
#print axioms DigitSums.D1Reduced.resI_eq
#print axioms DigitSums.D1Reduced.integral_normSq_coef
#print axioms DigitSums.D1Reduced.Mint
#print axioms DigitSums.D1Reduced.nonres_bound
#print axioms DigitSums.D1Reduced.eq_save
#print axioms DigitSums.D1Reduced.eq_nonres_arith
#print axioms DigitSums.D1Reduced.Rk_eq
#print axioms DigitSums.D1Reduced.resonant_eq
#print axioms DigitSums.D1Reduced.eq_reduced
#print axioms DigitSums.D1Reduced.P1_common
#print axioms DigitSums.D1Reduced.thm_main_from_inputs2
