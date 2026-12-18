import DigitSums.H4P.SpecHL

/-!
# Node L1b (Duet C): Parseval on `𝕋` and the boundary piece of the smooth cutoff

Blueprint node **L1b** (paper v3, lines 174–180; `BLUEPRINT.md` §1a), from the proof of
`lem:grh-L2`: with `w` a cutoff, `0 ≤ w ≤ 1`, `w ≡ 1` on `[X + X₁, 2X − X₁]`, and
`S_bd(α) = ∑_{X<n≤2X} Λ(n)(1 − w(n)) e(nα)`,
`∫_J |S_bd|² ≤ ∫_𝕋 |S_bd|² = ∑_{X<n≤2X} Λ(n)²(1 − w(n))² ≪ X₁ L²`.

Formalized here:
* `integral_e_int`: `∫_t^{t+1} e(kα) dα = 1_{k=0}` for `k ∈ ℤ`;
* `parseval_torus`: for any finite `s ⊆ ℕ` and coefficients `a`,
  `∫_t^{t+1} |∑_{n∈s} a(n) e(nα)|² dα = ∑_{n∈s} |a(n)|²` (any `t`);
* `arc_le_parseval`: for an arc `J = [t, t + ℓ]` with `0 ≤ ℓ ≤ 1`,
  `∫_J |∑ a(n) e(nα)|² ≤ ∑ |a(n)|²`;
* `boundary_sum_le`: for any `w` with `0 ≤ w ≤ 1` and `w(n) = 1` on `[X + X₁, 2X − X₁]`
  (`X ≥ 1`, `X₁ ≥ 0`): `∑_{X<n≤2X} Λ(n)²(1 − w(n))² ≤ (2X₁ + 2) (log 2X)²`;
* `boundary_piece`: the combination, for every arc `J = [t, t + 1/V]`, `V ≥ 1`:
  `∫_J |S_bd(α)|² dα ≤ (2X₁ + 2)(log 2X)²` (the paper's `≪ X₁L²`).

Round 2: the smooth cutoff itself. `cutoffW X X₁ x = φ((x − X)/X₁) φ((2X − x)/X₁)` with
`φ = Real.smoothTransition`; `exists_smooth_cutoff`: there are constants `C_j` (depending on `j`
only) such that for all `X` and `X₁ > 0` there is `w ∈ C^∞(ℝ)` with `0 ≤ w ≤ 1`, `w = 0` off
`(X, 2X)`, `w ≡ 1` on `[X + X₁, 2X − X₁]` and `|w^{(j)}(x)| ≤ C_j X₁^{-j}` for all `j, x`
(`cutoffW_deriv_bound`: Leibniz on the product, the chain rule for the affine maps, and
boundedness of every `φ^{(i)}`, which for `i ≥ 1` is continuous with support in `[0,1]`).
`boundary_piece_smooth`: `boundary_piece` for this `w`.
-/

open Finset MeasureTheory

namespace DigitSums.H4P.HL.C

open H4P.SpecHL

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e]; push_cast; rw [← Complex.exp_add]; ring_nf

lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  simp only [e, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  congr 1; push_cast; ring

lemma continuous_e : Continuous e := by
  unfold e; fun_prop

/-- `∫_t^{t+1} e(kα) dα = 1_{k = 0}`. -/
theorem integral_e_int (k : ℤ) (t : ℝ) :
    ∫ α in t..t + 1, e (k * α) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [e]
  · set c : ℂ := 2 * Real.pi * Complex.I * k with hc
    have hc0 : c ≠ 0 := by
      simp only [hc, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hk, or_self, not_false_eq_true]
    have h1 : ∀ α : ℝ, e (k * α) = Complex.exp (c * α) := by
      intro α; simp only [e, hc]; push_cast; ring_nf
    simp_rw [h1]
    rw [integral_exp_mul_complex hc0]
    have h2 : Complex.exp (c * ((t + 1 : ℝ) : ℂ)) = Complex.exp (c * (t : ℂ)) := by
      have : c * ((t + 1 : ℝ) : ℂ) = c * (t : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [hc]; push_cast; ring
      rw [this, Complex.exp_add]
      have := Complex.exp_int_mul_two_pi_mul_I k
      rw [this, mul_one]
    rw [h2, sub_self, zero_div]

/-- `|∑ a(n) e(nα)|² = ∑_{n,m} a(n) ā(m) e((n−m)α)` (as complex numbers). -/
lemma norm_sq_sum_e (s : Finset ℕ) (a : ℕ → ℂ) (α : ℝ) :
    ((‖∑ n ∈ s, a n * e (n * α)‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ s, ∑ m ∈ s, a n * (starRingEnd ℂ) (a m) * e (((n : ℤ) - m : ℤ) * α) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
  apply sum_congr rfl; intro n _; apply sum_congr rfl; intro m _
  rw [map_mul, conj_e]
  have : e (((n : ℤ) - m : ℤ) * α) = e (n * α) * e (-(m * α)) := by
    rw [← e_add]; congr 1; push_cast; ring
  rw [this]; ring

/-- **L1b, Parseval on `𝕋`.** `∫_t^{t+1} |∑_{n∈s} a(n) e(nα)|² dα = ∑_{n∈s} |a(n)|²`. -/
theorem parseval_torus (s : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ∫ α in t..t + 1, ‖∑ n ∈ s, a n * e (n * α)‖ ^ 2 = ∑ n ∈ s, ‖a n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [norm_sq_sum_e]
  have hint : ∀ n m : ℕ, IntervalIntegrable
      (fun α : ℝ => a n * (starRingEnd ℂ) (a m) * e (((n : ℤ) - m : ℤ) * α)) volume t (t + 1) := by
    intro n m
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
  have hint2 : ∀ n ∈ s, IntervalIntegrable
      (fun α : ℝ => ∑ m ∈ s, a n * (starRingEnd ℂ) (a m) * e (((n : ℤ) - m : ℤ) * α))
      volume t (t + 1) := by
    intro n _
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ (fun m _ =>
      continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id)))
  rw [intervalIntegral.integral_finsetSum hint2]
  have : ∀ n ∈ s, ∫ α in t..t + 1, ∑ m ∈ s, a n * (starRingEnd ℂ) (a m) *
      e (((n : ℤ) - m : ℤ) * α) = ((‖a n‖ ^ 2 : ℝ) : ℂ) := by
    intro n hn
    rw [intervalIntegral.integral_finsetSum (fun m _ => hint n m)]
    have h2 : ∀ m ∈ s, ∫ α in t..t + 1, a n * (starRingEnd ℂ) (a m) * e (((n : ℤ) - m : ℤ) * α)
        = if n = m then a n * (starRingEnd ℂ) (a m) else 0 := by
      intro m _
      rw [intervalIntegral.integral_const_mul, integral_e_int]
      by_cases h : n = m
      · subst h; simp
      · have : ((n : ℤ) - m : ℤ) ≠ 0 := by omega
        simp [this, h]
    rw [sum_congr rfl h2, sum_ite_eq, ite_eq_left_of_eq_true _ _ (eq_true hn), Complex.mul_conj', Complex.ofReal_pow]
  rw [sum_congr rfl this, Complex.ofReal_sum]

/-- **L1b, arcs.** For `J = [t, t + ℓ]`, `0 ≤ ℓ ≤ 1`: `∫_J |∑ a(n) e(nα)|² ≤ ∑ |a(n)|²`. -/
theorem arc_le_parseval (s : Finset ℕ) (a : ℕ → ℂ) (t ℓ : ℝ) (hℓ1 : ℓ ≤ 1) :
    ∫ α in Set.Icc t (t + ℓ), ‖∑ n ∈ s, a n * e (n * α)‖ ^ 2 ≤ ∑ n ∈ s, ‖a n‖ ^ 2 := by
  rw [← parseval_torus s a t, intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc]
  have hcont : Continuous (fun α : ℝ => ‖∑ n ∈ s, a n * e (n * α)‖ ^ 2) := by
    have : Continuous (fun α : ℝ => ∑ n ∈ s, a n * e (n * α)) :=
      continuous_finsetSum _ (fun n _ =>
        continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id)))
    exact this.norm.pow 2
  apply setIntegral_mono_set
  · exact hcont.integrableOn_Icc
  · exact Filter.Eventually.of_forall (fun _ => by positivity)
  · exact Filter.Eventually.of_forall (Set.Icc_subset_Icc_right (by linarith))

/-- `Λ(n) ≤ log(2X)` for `n ∈ (X, 2X]`, and `Λ ≥ 0`. -/
lemma vM_le_log (X : ℝ) (hX : 1 ≤ X) (n : ℕ) (hn : n ∈ win X) :
    0 ≤ vM n ∧ vM n ≤ Real.log (2 * X) := by
  refine ⟨ArithmeticFunction.vonMangoldt_nonneg, ?_⟩
  have hn' := Finset.mem_Ioc.mp hn
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hn2 : (n : ℝ) ≤ 2 * X := by
    have : (n : ℝ) ≤ ⌊2 * X⌋₊ := by exact_mod_cast hn'.2
    exact this.trans (Nat.floor_le (by linarith))
  calc vM n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    _ ≤ Real.log (2 * X) := Real.log_le_log (by linarith) hn2

/-- **L1b, boundary sum.** For `X ≥ 1`, `X₁ ≥ 0` and `w` with `0 ≤ w ≤ 1`, `w(n) = 1` for
`X + X₁ ≤ n ≤ 2X − X₁`: `∑_{X<n≤2X} Λ(n)² (1 − w(n))² ≤ (2X₁ + 2)(log 2X)²`. -/
theorem boundary_sum_le (X X₁ : ℝ) (hX : 1 ≤ X) (hX₁ : 0 ≤ X₁) (w : ℕ → ℝ)
    (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1)
    (hwmid : ∀ n : ℕ, X + X₁ ≤ n → (n : ℝ) ≤ 2 * X - X₁ → w n = 1) :
    ∑ n ∈ win X, vM n ^ 2 * (1 - w n) ^ 2 ≤ (2 * X₁ + 2) * Real.log (2 * X) ^ 2 := by
  classical
  set L := Real.log (2 * X) with hL
  set B₁ := (win X).filter (fun n : ℕ => (n : ℝ) < X + X₁) with hB₁
  set B₂ := (win X).filter (fun n : ℕ => 2 * X - X₁ < (n : ℝ)) with hB₂
  have hterm : ∀ n ∈ win X, vM n ^ 2 * (1 - w n) ^ 2 ≤
      (if n ∈ B₁ ∪ B₂ then L ^ 2 else 0) := by
    intro n hn
    obtain ⟨h0, hle⟩ := vM_le_log X hX n hn
    split_ifs with hB
    · have h1 : (1 - w n) ^ 2 ≤ 1 := by
        have := hw0 n; have := hw1 n; nlinarith
      have h2 : vM n ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ h0 hle 2
      calc vM n ^ 2 * (1 - w n) ^ 2 ≤ L ^ 2 * 1 :=
            mul_le_mul h2 h1 (sq_nonneg _) (sq_nonneg _)
        _ = L ^ 2 := mul_one _
    · have : w n = 1 := by
        apply hwmid
        · by_contra h; push Not at h
          exact hB (mem_union_left _ (mem_filter.mpr ⟨hn, h⟩))
        · by_contra h; push Not at h
          exact hB (mem_union_right _ (mem_filter.mpr ⟨hn, h⟩))
      rw [this]; simp
  have hcard1 : (B₁.card : ℝ) ≤ X₁ + 1 := by
    have : B₁.card ≤ ⌈X₁⌉₊ := by
      rw [← card_range ⌈X₁⌉₊]
      apply card_le_card_of_injOn (fun n => n - ⌊X⌋₊ - 1)
      · intro n hn
        simp only [hB₁, coe_filter, Set.mem_ofPred_eq, win, mem_Ioc] at hn
        simp only [coe_range, Set.mem_Iio]
        have h1 : (n : ℝ) < ⌊X⌋₊ + 1 + X₁ := by linarith [Nat.lt_floor_add_one X]
        have h2 : ((n - ⌊X⌋₊ - 1 : ℕ) : ℝ) < X₁ := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linarith
        exact_mod_cast h2.trans_le (Nat.le_ceil X₁)
      · intro n hn m hm hnm
        simp only [hB₁, coe_filter, Set.mem_ofPred_eq, win, mem_Ioc] at hn hm
        simp only at hnm; omega
    calc (B₁.card : ℝ) ≤ ⌈X₁⌉₊ := by exact_mod_cast this
      _ ≤ X₁ + 1 := (Nat.ceil_lt_add_one hX₁).le
  have hcard2 : (B₂.card : ℝ) ≤ X₁ + 1 := by
    have : B₂.card ≤ ⌈X₁⌉₊ := by
      rw [← card_range ⌈X₁⌉₊]
      apply card_le_card_of_injOn (fun n => ⌊2 * X⌋₊ - n)
      · intro n hn
        simp only [hB₂, coe_filter, Set.mem_ofPred_eq, win, mem_Ioc] at hn
        simp only [coe_range, Set.mem_Iio]
        have h1 : ((⌊2 * X⌋₊ - n : ℕ) : ℝ) < X₁ := by
          rw [Nat.cast_sub hn.1.2]
          have := Nat.floor_le (show (0 : ℝ) ≤ 2 * X by linarith)
          linarith [hn.2]
        exact_mod_cast h1.trans_le (Nat.le_ceil X₁)
      · intro n hn m hm hnm
        simp only [hB₂, coe_filter, Set.mem_ofPred_eq, win, mem_Ioc] at hn hm
        simp only at hnm; omega
    calc (B₂.card : ℝ) ≤ ⌈X₁⌉₊ := by exact_mod_cast this
      _ ≤ X₁ + 1 := (Nat.ceil_lt_add_one hX₁).le
  calc ∑ n ∈ win X, vM n ^ 2 * (1 - w n) ^ 2
      ≤ ∑ n ∈ win X, (if n ∈ B₁ ∪ B₂ then L ^ 2 else 0) := sum_le_sum hterm
    _ = ((win X).filter (fun n => n ∈ B₁ ∪ B₂)).card * L ^ 2 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ (B₁ ∪ B₂).card * L ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact_mod_cast card_le_card (fun n hn => (mem_filter.mp hn).2)
    _ ≤ (B₁.card + B₂.card : ℝ) * L ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact_mod_cast card_union_le B₁ B₂
    _ ≤ (2 * X₁ + 2) * L ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); linarith

/-- **L1b, the boundary piece.** For every arc `J = [t, t + 1/V]` with `V ≥ 1`, and `w` as in
`boundary_sum_le`, `∫_J |S_bd(α)|² dα ≤ (2X₁ + 2)(log 2X)²`, where
`S_bd(α) = ∑_{X<n≤2X} Λ(n)(1 − w(n)) e(nα)`. -/
theorem boundary_piece (X X₁ : ℝ) (hX : 1 ≤ X) (hX₁ : 0 ≤ X₁) (w : ℕ → ℝ)
    (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1)
    (hwmid : ∀ n : ℕ, X + X₁ ≤ n → (n : ℝ) ≤ 2 * X - X₁ → w n = 1)
    (V : ℝ) (hV : 1 ≤ V) (t : ℝ) :
    ∫ α in Set.Icc t (t + 1 / V),
        ‖∑ n ∈ win X, ((vM n * (1 - w n) : ℝ) : ℂ) * e (n * α)‖ ^ 2
      ≤ (2 * X₁ + 2) * Real.log (2 * X) ^ 2 := by
  have hV1 : 1 / V ≤ 1 := by rw [div_le_one (by linarith)]; exact hV
  refine (arc_le_parseval _ _ t _ hV1).trans (le_of_eq_of_le ?_ (boundary_sum_le X X₁ hX hX₁ w
    hw0 hw1 hwmid))
  apply sum_congr rfl; intro n _
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]

/-! ### Round 2: the smooth cutoff -/

/-- The derivative of the smooth transition `φ = Real.smoothTransition` vanishes off `[0,1]`. -/
lemma hasCompactSupport_deriv_smoothTransition :
    HasCompactSupport (deriv Real.smoothTransition) := by
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))
  intro x hx
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · have : Real.smoothTransition =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (show x < 0 from hx)] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]
  · have : Real.smoothTransition =ᶠ[nhds x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (show 1 < x from hx)] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]

/-- Every derivative of `φ = Real.smoothTransition` is bounded on `ℝ`. -/
lemma smoothTransition_iteratedDeriv_bounded (i : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |iteratedDeriv i Real.smoothTransition x| ≤ B := by
  rcases i with _ | k
  · refine ⟨1, zero_le_one, fun x => ?_⟩
    rw [iteratedDeriv_zero, abs_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one x
  · have hcont : Continuous (iteratedDeriv (k + 1) Real.smoothTransition) :=
      Real.smoothTransition.contDiff.continuous_iteratedDeriv (k + 1) (by exact_mod_cast le_top)
    have hsupp : HasCompactSupport (iteratedDeriv (k + 1) Real.smoothTransition) := by
      rw [iteratedDeriv_succ', iteratedDeriv_eq_iterate]
      clear hcont
      induction k with
      | zero => simpa using hasCompactSupport_deriv_smoothTransition
      | succ k ih => rw [Function.iterate_succ_apply']; exact ih.deriv
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hsupp
    exact ⟨max C 0, le_max_right _ _, fun x => by
      rw [← Real.norm_eq_abs]; exact (hC x).trans (le_max_left _ _)⟩

/-- The smooth cutoff of `lem:grh-L2` (paper v3, line 174):
`w(x) = φ((x − X)/X₁) φ((2X − x)/X₁)` with `φ = Real.smoothTransition`. -/
noncomputable def cutoffW (X X₁ x : ℝ) : ℝ :=
  Real.smoothTransition ((x - X) / X₁) * Real.smoothTransition ((2 * X - x) / X₁)

lemma cutoffW_contDiff (X X₁ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutoffW X X₁) := by
  unfold cutoffW
  apply ContDiff.mul
  · exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  · exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

lemma cutoffW_nonneg (X X₁ x : ℝ) : 0 ≤ cutoffW X X₁ x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma cutoffW_le_one (X X₁ x : ℝ) : cutoffW X X₁ x ≤ 1 := by
  unfold cutoffW
  calc _ ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `w` vanishes off `(X, 2X)`. -/
lemma cutoffW_eq_zero (X X₁ x : ℝ) (hX₁ : 0 < X₁) (hx : x ≤ X ∨ 2 * X ≤ x) :
    cutoffW X X₁ x = 0 := by
  unfold cutoffW
  rcases hx with hx | hx
  · have h : (x - X) / X₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hX₁.le
    rw [Real.smoothTransition.zero_of_nonpos h, zero_mul]
  · have h : (2 * X - x) / X₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hX₁.le
    rw [Real.smoothTransition.zero_of_nonpos h, mul_zero]

/-- `w ≡ 1` on `[X + X₁, 2X − X₁]`. -/
lemma cutoffW_eq_one (X X₁ x : ℝ) (hX₁ : 0 < X₁) (h1 : X + X₁ ≤ x) (h2 : x ≤ 2 * X - X₁) :
    cutoffW X X₁ x = 1 := by
  unfold cutoffW
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [le_div_iff₀ hX₁]; linarith
  · rw [le_div_iff₀ hX₁]; linarith

/-- Derivatives of `x ↦ φ((x − X)/X₁)` and `x ↦ φ((2X − x)/X₁)`. -/
lemma iteratedDeriv_left (X X₁ : ℝ) (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (fun x => Real.smoothTransition ((x - X) / X₁)) x| =
      |X₁⁻¹| ^ n * |iteratedDeriv n Real.smoothTransition ((x - X) / X₁)| := by
  have h1 : (fun x => Real.smoothTransition ((x - X) / X₁)) =
      fun z => Real.smoothTransition (X₁⁻¹ * (z - X)) := by
    funext z; rw [div_eq_inv_mul]
  have hA : iteratedDeriv n (fun z => Real.smoothTransition (X₁⁻¹ * (z - X))) x =
      iteratedDeriv n (fun y => Real.smoothTransition (X₁⁻¹ * y)) (x - X) :=
    congrFun (iteratedDeriv_comp_sub_const n (fun y => Real.smoothTransition (X₁⁻¹ * y)) X) x
  have hB : iteratedDeriv n (fun y => Real.smoothTransition (X₁⁻¹ * y)) (x - X) =
      X₁⁻¹ ^ n * iteratedDeriv n Real.smoothTransition (X₁⁻¹ * (x - X)) :=
    congrFun (iteratedDeriv_comp_const_mul (Real.smoothTransition.contDiff (n := n)) X₁⁻¹) _
  rw [h1, hA, hB, abs_mul, abs_pow, div_eq_inv_mul]

lemma iteratedDeriv_right (X X₁ : ℝ) (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (fun x => Real.smoothTransition ((2 * X - x) / X₁)) x| =
      |X₁⁻¹| ^ n * |iteratedDeriv n Real.smoothTransition ((2 * X - x) / X₁)| := by
  have h1 : (fun x => Real.smoothTransition ((2 * X - x) / X₁)) =
      fun z => Real.smoothTransition (X₁⁻¹ * (2 * X - z)) := by
    funext z; rw [div_eq_inv_mul]
  have hA : iteratedDeriv n (fun z => Real.smoothTransition (X₁⁻¹ * (2 * X - z))) x =
      (-1 : ℝ) ^ n • iteratedDeriv n (fun y => Real.smoothTransition (X₁⁻¹ * y)) (2 * X - x) :=
    congrFun (iteratedDeriv_comp_const_sub n (fun y => Real.smoothTransition (X₁⁻¹ * y))
      (2 * X)) x
  have hB : iteratedDeriv n (fun y => Real.smoothTransition (X₁⁻¹ * y)) (2 * X - x) =
      X₁⁻¹ ^ n * iteratedDeriv n Real.smoothTransition (X₁⁻¹ * (2 * X - x)) :=
    congrFun (iteratedDeriv_comp_const_mul (Real.smoothTransition.contDiff (n := n)) X₁⁻¹) _
  rw [h1, hA, hB, smul_eq_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, div_eq_inv_mul]

/-- **L1b, the smooth cutoff's derivative bounds.** For every `j` there is `C_j` (depending only
on `j`) with `|w^{(j)}(x)| ≤ C_j X₁^{-j}` for all `X`, all `X₁ > 0` and all `x`. -/
theorem cutoffW_deriv_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X X₁ : ℝ, 0 < X₁ → ∀ x : ℝ,
      |iteratedDeriv j (cutoffW X X₁) x| ≤ C * X₁⁻¹ ^ j := by
  choose B hB0 hB using smoothTransition_iteratedDeriv_bounded
  refine ⟨∑ i ∈ range (j + 1), (j.choose i : ℝ) * B i * B (j - i), ?_, ?_⟩
  · exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (hB0 i)) (hB0 _)
  intro X X₁ hX₁ x
  have hc : 0 < X₁⁻¹ := inv_pos.mpr hX₁
  have hfg : cutoffW X X₁ = (fun x => Real.smoothTransition ((x - X) / X₁)) *
      (fun x => Real.smoothTransition ((2 * X - x) / X₁)) := by
    funext z; rfl
  rw [hfg, iteratedDeriv_mul]
  rotate_left
  · exact (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).contDiffAt
  · exact (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const _)).contDiffAt
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  apply sum_le_sum; intro i hi
  have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [abs_mul, abs_mul, iteratedDeriv_left, iteratedDeriv_right, abs_of_pos hc,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ j.choose i)]
  have e : X₁⁻¹ ^ j = X₁⁻¹ ^ i * X₁⁻¹ ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hij]
  rw [e]
  have h1 := hB i ((x - X) / X₁)
  have h2 := hB (j - i) ((2 * X - x) / X₁)
  have hp1 : 0 ≤ X₁⁻¹ ^ i := by positivity
  have hp2 : 0 ≤ X₁⁻¹ ^ (j - i) := by positivity
  calc (j.choose i : ℝ) * (X₁⁻¹ ^ i * |iteratedDeriv i Real.smoothTransition ((x - X) / X₁)|) *
        (X₁⁻¹ ^ (j - i) * |iteratedDeriv (j - i) Real.smoothTransition ((2 * X - x) / X₁)|)
      ≤ (j.choose i : ℝ) * (X₁⁻¹ ^ i * B i) * (X₁⁻¹ ^ (j - i) * B (j - i)) := by
        have hBi := hB0 i
        have hBj := hB0 (j - i)
        gcongr
    _ = (j.choose i : ℝ) * B i * B (j - i) * (X₁⁻¹ ^ i * X₁⁻¹ ^ (j - i)) := by ring

/-- **L1b, existence of the smooth cutoff** (paper v3, line 174): for `X₁ > 0` there is
`w ∈ C^∞(ℝ)` with `0 ≤ w ≤ 1`, `w = 0` off `(X, 2X)`, `w ≡ 1` on `[X + X₁, 2X − X₁]`, and
`‖w^{(j)}‖_∞ ≤ C_j X₁^{-j}` with `C_j` depending on `j` only. -/
theorem exists_smooth_cutoff :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ X X₁ : ℝ, 0 < X₁ → ∃ w : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
      (∀ x, x ≤ X ∨ 2 * X ≤ x → w x = 0) ∧
      (∀ x, X + X₁ ≤ x → x ≤ 2 * X - X₁ → w x = 1) ∧
      (∀ j x, |iteratedDeriv j w x| ≤ C j * X₁⁻¹ ^ j) := by
  choose C hC0 hC using cutoffW_deriv_bound
  refine ⟨C, hC0, fun X X₁ hX₁ => ⟨cutoffW X X₁, cutoffW_contDiff X X₁,
    fun x => ⟨cutoffW_nonneg X X₁ x, cutoffW_le_one X X₁ x⟩,
    fun x hx => cutoffW_eq_zero X X₁ x hX₁ hx,
    fun x h1 h2 => cutoffW_eq_one X X₁ x hX₁ h1 h2,
    fun j x => hC j X X₁ hX₁ x⟩⟩

/-- **L1b with the smooth cutoff.** The boundary piece for `w = cutoffW X X₁` (`X₁ > 0`):
`∫_J |S_bd|² ≤ (2X₁ + 2)(log 2X)²` for every arc `J = [t, t + 1/V]`, `V ≥ 1`. -/
theorem boundary_piece_smooth (X X₁ : ℝ) (hX : 1 ≤ X) (hX₁ : 0 < X₁) (V : ℝ) (hV : 1 ≤ V)
    (t : ℝ) :
    ∫ α in Set.Icc t (t + 1 / V),
        ‖∑ n ∈ win X, ((vM n * (1 - cutoffW X X₁ n) : ℝ) : ℂ) * e (n * α)‖ ^ 2
      ≤ (2 * X₁ + 2) * Real.log (2 * X) ^ 2 :=
  boundary_piece X X₁ hX hX₁.le (fun n => cutoffW X X₁ n) (fun n => cutoffW_nonneg X X₁ n)
    (fun n => cutoffW_le_one X X₁ n) (fun n h1 h2 => cutoffW_eq_one X X₁ n hX₁ h1 h2) V hV t

end DigitSums.H4P.HL.C

#print axioms DigitSums.H4P.HL.C.integral_e_int
#print axioms DigitSums.H4P.HL.C.parseval_torus
#print axioms DigitSums.H4P.HL.C.arc_le_parseval
#print axioms DigitSums.H4P.HL.C.boundary_sum_le
#print axioms DigitSums.H4P.HL.C.boundary_piece
#print axioms DigitSums.H4P.HL.C.smoothTransition_iteratedDeriv_bounded
#print axioms DigitSums.H4P.HL.C.cutoffW_deriv_bound
#print axioms DigitSums.H4P.HL.C.exists_smooth_cutoff
#print axioms DigitSums.H4P.HL.C.boundary_piece_smooth
