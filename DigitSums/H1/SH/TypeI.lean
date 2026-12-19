import DigitSums.H1.SH.Defs
/-!
# Partial-summation inputs for `prop:small-height` (Paper 1 §6.3–6.4)

* `abel_norm_le`: Abel summation (Mathlib's `sum_mul_eq_sub_sub_integral_mul`) with a uniform
  bound `M` on the partial sums `A(t) = ∑_{a<n≤t} c n`.
* (T1) `T1`: Pólya–Vinogradov (C4) with a smooth weight.
* (T2) `T2`: geometric series `∑ g(n) e(γn)` with a smooth weight, `0 < |γ| ≤ 1/2`.

The weight hypothesis is `HasDerivAt g (g' x) x` on `[a, b]` with `g'` interval integrable on
`[a, b]`; a `g'` continuous on `Icc a b` qualifies via `ContinuousOn.intervalIntegrable_of_Icc`.
-/

open Finset MeasureTheory

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec (e)

/-- Abel summation with a uniform bound `M` on the partial sums
`A(t) = ∑_{a < n ≤ t} c n`, `t ∈ [a, b]`. -/
theorem abel_norm_le (c : ℕ → ℂ) {g g' : ℝ → ℂ} {a b M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg' : IntervalIntegrable g' volume a b)
    (hM : ∀ t ∈ Set.Icc a b, ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊t⌋₊, c n‖ ≤ M) :
    ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, c n * g n‖ ≤ M * (‖g b‖ + ∫ x in a..b, ‖g' x‖) := by
  set c' : ℕ → ℂ := fun k => if ⌊a⌋₊ < k then c k else 0 with hc'
  have hpart : ∀ t : ℝ, ∑ k ∈ Icc 0 ⌊t⌋₊, c' k = ∑ n ∈ Ioc ⌊a⌋₊ ⌊t⌋₊, c n := by
    intro t
    rw [hc', ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ g t :=
    fun t ht => (hg t ht).differentiableAt
  have hint' : IntegrableOn g' (Set.Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hg'
  have hint : IntegrableOn (deriv g) (Set.Icc a b) :=
    hint'.congr_fun (fun t ht => ((hg t ht).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c' ha hab hdiff hint
  have hlhs : ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, g k * c' k = ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, c n * g n := by
    apply Finset.sum_congr rfl
    intro k hk
    have : ⌊a⌋₊ < k := (Finset.mem_Ioc.mp hk).1
    simp only [hc', this, ite_true]; ring
  rw [hlhs, hpart b, hpart a, Finset.Ioc_self, Finset.sum_empty, mul_zero, sub_zero] at habel
  simp_rw [hpart] at habel
  rw [habel]
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM a ⟨le_rfl, hab⟩)
  have hIoc : IntegrableOn g' (Set.Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg'
  have hI : ‖∫ t in Set.Ioc a b, deriv g t * ∑ n ∈ Ioc ⌊a⌋₊ ⌊t⌋₊, c n‖
      ≤ ∫ t in Set.Ioc a b, ‖g' t‖ * M := by
    apply norm_integral_le_of_norm_le (hIoc.norm.mul_const M)
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro t ht
    have htI : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2⟩
    rw [(hg t htI).deriv, norm_mul]
    exact mul_le_mul_of_nonneg_left (hM t htI) (norm_nonneg _)
  have hI2 : ∫ t in Set.Ioc a b, ‖g' t‖ * M = (∫ x in a..b, ‖g' x‖) * M := by
    rw [intervalIntegral.integral_of_le hab, integral_mul_const]
  calc ‖g b * ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, c n
        - ∫ t in Set.Ioc a b, deriv g t * ∑ n ∈ Ioc ⌊a⌋₊ ⌊t⌋₊, c n‖
      ≤ ‖g b * ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, c n‖
        + ‖∫ t in Set.Ioc a b, deriv g t * ∑ n ∈ Ioc ⌊a⌋₊ ⌊t⌋₊, c n‖ := norm_sub_le _ _
    _ ≤ ‖g b‖ * M + (∫ x in a..b, ‖g' x‖) * M := by
        rw [norm_mul]
        gcongr
        · exact hM b ⟨hab, le_rfl⟩
        · exact hI.trans hI2.le
    _ = M * (‖g b‖ + ∫ x in a..b, ‖g' x‖) := by ring

/-- (T1) Pólya–Vinogradov with a smooth weight `g` (partial summation against (C4)). -/
theorem T1 (hPV : C4_PolyaVinogradov) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
      ∀ (a b : ℝ) (g g' : ℝ → ℂ), 0 ≤ a → a ≤ b →
        (∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) → IntervalIntegrable g' volume a b →
        ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, χ (n : ZMod m) * g n‖
          ≤ C * Real.sqrt m * Real.log m * (‖g b‖ + ∫ x in a..b, ‖g' x‖) := by
  obtain ⟨C, hC, hb⟩ := hPV
  refine ⟨C, hC, fun m hm χ hχ a b g g' ha hab hg hg' => ?_⟩
  apply abel_norm_le (fun n => χ (n : ZMod m)) ha hab hg hg'
  intro t ht
  have hf : ⌊a⌋₊ ≤ ⌊t⌋₊ := Nat.floor_le_floor ht.1
  have := hb m hm χ hχ ⌊a⌋₊ (⌊t⌋₊ - ⌊a⌋₊)
  rwa [Nat.add_sub_cancel' hf] at this

lemma norm_e_eq_one' (t : ℝ) : ‖e t‖ = 1 := by
  unfold DigitSums.H1.Spec.e
  have : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma e_mul_add_nat (γ : ℝ) (A k : ℕ) :
    e (γ * ((A + k : ℕ) : ℝ)) = e (γ * A) * (e γ) ^ k := by
  unfold DigitSums.H1.Spec.e
  rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma two_mul_abs_le_abs_sin_pi (γ : ℝ) (hγ : |γ| ≤ 1 / 2) :
    2 * |γ| ≤ |Real.sin (Real.pi * γ)| := by
  have hp := Real.pi_pos
  have key : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 → 2 * s ≤ Real.sin (Real.pi * s) := by
    intro s h0 h1
    have := Real.mul_le_sin (x := Real.pi * s) (by positivity) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * s) = 2 * s := by field_simp
    linarith
  rcases le_total 0 γ with h | h
  · rw [abs_of_nonneg h] at hγ ⊢
    exact (key γ h hγ).trans (le_abs_self _)
  · rw [abs_of_nonpos h] at hγ ⊢
    have : Real.sin (Real.pi * γ) = - Real.sin (Real.pi * (-γ)) := by
      rw [mul_neg, Real.sin_neg, neg_neg]
    rw [this, abs_neg]
    exact (key (-γ) (by linarith) hγ).trans (le_abs_self _)

/-- Geometric series: `|∑_{A<n≤A+K} e(γn)| ≤ 1/|sin πγ| ≤ 1/(2|γ|)` for `0 < |γ| ≤ 1/2`. -/
lemma norm_sum_e_Ioc_le (γ : ℝ) (hγ0 : 0 < |γ|) (hγ : |γ| ≤ 1 / 2) (A K : ℕ) :
    ‖∑ n ∈ Ioc A (A + K), e (γ * n)‖ ≤ 1 / (2 * |γ|) := by
  have hz : e γ = Complex.exp (Complex.I * ((2 * Real.pi * γ : ℝ) : ℂ)) := by
    unfold DigitSums.H1.Spec.e; congr 1; push_cast; ring
  have hn : ‖e γ - 1‖ = 2 * |Real.sin (Real.pi * γ)| := by
    rw [hz, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul]
    have : 2 * Real.pi * γ / 2 = Real.pi * γ := by ring
    rw [this]; simp
  have hs := two_mul_abs_le_abs_sin_pi γ hγ
  have hpos : 0 < ‖e γ - 1‖ := by rw [hn]; nlinarith
  have hne : e γ ≠ 1 := by
    intro h; rw [h] at hpos; simp at hpos
  have hsum : ∑ n ∈ Ioc A (A + K), e (γ * n) = e (γ * ((A + 1 : ℕ) : ℝ)) * ∑ k ∈ range K, (e γ) ^ k := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, show A + K + 1 = (A + 1) + K by omega,
      Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    simp only [add_tsub_cancel_left]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact_mod_cast e_mul_add_nat γ (A + 1) k
  rw [hsum, norm_mul, norm_e_eq_one', one_mul, geom_sum_eq hne, norm_div]
  have hnum : ‖e γ ^ K - 1‖ ≤ 2 := by
    calc ‖e γ ^ K - 1‖ ≤ ‖e γ ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e_eq_one']; norm_num
  rw [div_le_div_iff₀ hpos (by positivity), hn]
  nlinarith [hs]

/-- (T2) Geometric series with a smooth weight `g`. -/
theorem T2 (γ : ℝ) (hγ0 : 0 < |γ|) (hγ : |γ| ≤ 1 / 2) (a b : ℝ) (g g' : ℝ → ℂ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg' : IntervalIntegrable g' volume a b) :
    ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, g n * e (γ * n)‖
      ≤ (‖g b‖ + ∫ x in a..b, ‖g' x‖) * min (b - a + 1) (1 / (2 * |γ|)) := by
  rw [mul_comm]
  have hcomm : ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, g n * e (γ * n)
      = ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, e (γ * n) * g n :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hcomm]
  apply abel_norm_le (fun n => e (γ * n)) ha hab hg hg'
  intro t ht
  have hf : ⌊a⌋₊ ≤ ⌊t⌋₊ := Nat.floor_le_floor ht.1
  apply le_min
  · calc ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊t⌋₊, e (γ * n)‖ ≤ ∑ n ∈ Ioc ⌊a⌋₊ ⌊t⌋₊, ‖e (γ * n)‖ :=
          norm_sum_le _ _
      _ = ((⌊t⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) := by simp [norm_e_eq_one']
      _ ≤ b - a + 1 := by
          rw [Nat.cast_sub hf]
          have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (ha.trans ht.1)
          have h2 : a < ⌊a⌋₊ + 1 := Nat.lt_floor_add_one a
          linarith [ht.2]
  · have := norm_sum_e_Ioc_le γ hγ0 hγ ⌊a⌋₊ (⌊t⌋₊ - ⌊a⌋₊)
    rwa [Nat.add_sub_cancel' hf] at this

end DigitSums.H1.SH

#print axioms DigitSums.H1.SH.abel_norm_le
#print axioms DigitSums.H1.SH.T1
#print axioms DigitSums.H1.SH.T2
