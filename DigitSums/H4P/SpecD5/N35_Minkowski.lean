import DigitSums.H4P.SpecD5.N35_Sampling

namespace H4P.SpecD5.N35
noncomputable section
open Finset MeasureTheory Real

/-- Weighted-translate bound (Minkowski step of the Riesz route to `L^p` Bernstein):
if `G = ∑ a_j F(· + θ_j)` with `F` continuous and 1-periodic, then
`∫₀¹ ‖G‖^p ≤ (∑ |a_j|)^p ∫₀¹ ‖F‖^p`, `p ≥ 1`. -/
theorem shift_sum_bound {ι : Type*} (s : Finset ι) (a θ : ι → ℝ) (F : ℝ → ℂ)
    (hF : Continuous F) (hper : Function.Periodic F 1) {p : ℝ} (hp : 1 ≤ p) :
    ∫ x in (0 : ℝ)..1, ‖∑ j ∈ s, (a j : ℂ) * F (x + θ j)‖ ^ p ≤
      (∑ j ∈ s, |a j|) ^ p * ∫ x in (0 : ℝ)..1, ‖F x‖ ^ p := by
  classical
  set A := ∑ j ∈ s, |a j| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hFn : ∀ θ : ℝ, Continuous fun x => ‖F (x + θ)‖ ^ p := fun θ =>
    Continuous.rpow_const (hF.comp (continuous_id.add continuous_const)).norm
      (fun _ => Or.inr (by linarith))
  have hshift : ∀ θ : ℝ, ∫ x in (0 : ℝ)..1, ‖F (x + θ)‖ ^ p = ∫ x in (0 : ℝ)..1, ‖F x‖ ^ p := by
    intro θ
    have hP : Function.Periodic (fun x => ‖F x‖ ^ p) 1 := fun x => by simp [hper x]
    rw [intervalIntegral.integral_comp_add_right (fun x => ‖F x‖ ^ p) θ]
    have := hP.intervalIntegral_add_eq θ 0
    simp only [zero_add] at this
    rw [add_comm 1 θ, zero_add]; exact this
  rcases eq_or_lt_of_le hA0 with h0 | hpos
  · have hz : ∀ j ∈ s, a j = 0 := by
      intro j hj
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (a j))).1 h0.symm j hj
      exact abs_eq_zero.1 this
    have : ∀ x, ∑ j ∈ s, (a j : ℂ) * F (x + θ j) = 0 :=
      fun x => Finset.sum_eq_zero fun j hj => by simp [hz j hj]
    simp only [this, norm_zero]
    rw [← h0]
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have hpt : ∀ x, ‖∑ j ∈ s, (a j : ℂ) * F (x + θ j)‖ ^ p ≤
        A ^ p * ∑ j ∈ s, |a j| / A * ‖F (x + θ j)‖ ^ p := by
      intro x
      have h1 : ‖∑ j ∈ s, (a j : ℂ) * F (x + θ j)‖ ≤ A * ∑ j ∈ s, |a j| / A * ‖F (x + θ j)‖ := by
        calc _ ≤ ∑ j ∈ s, ‖(a j : ℂ) * F (x + θ j)‖ := norm_sum_le _ _
          _ = ∑ j ∈ s, |a j| * ‖F (x + θ j)‖ := by simp
          _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; field_simp
      have hw : ∑ j ∈ s, |a j| / A = 1 := by rw [← Finset.sum_div]; exact div_self hpos.ne'
      have hj := Real.rpow_arith_mean_le_arith_mean_rpow s (fun j => |a j| / A)
        (fun j => ‖F (x + θ j)‖) (fun j _ => div_nonneg (abs_nonneg _) hpos.le) hw
        (fun j _ => norm_nonneg _) hp
      calc _ ≤ (A * ∑ j ∈ s, |a j| / A * ‖F (x + θ j)‖) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith)
        _ = A ^ p * (∑ j ∈ s, |a j| / A * ‖F (x + θ j)‖) ^ p :=
            Real.mul_rpow hA0 (Finset.sum_nonneg fun j _ =>
              mul_nonneg (div_nonneg (abs_nonneg _) hpos.le) (norm_nonneg _))
        _ ≤ _ := by gcongr
    have hcG : Continuous fun x => ‖∑ j ∈ s, (a j : ℂ) * F (x + θ j)‖ ^ p :=
      Continuous.rpow_const (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (hF.comp (continuous_id.add continuous_const))).norm
        (fun _ => Or.inr (by linarith))
    have hcR : Continuous fun x => A ^ p * ∑ j ∈ s, |a j| / A * ‖F (x + θ j)‖ ^ p :=
      continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_const.mul (hFn (θ j)))
    calc _ ≤ ∫ x in (0 : ℝ)..1, A ^ p * ∑ j ∈ s, |a j| / A * ‖F (x + θ j)‖ ^ p :=
          intervalIntegral.integral_mono_on (by norm_num) (hcG.intervalIntegrable _ _)
            (hcR.intervalIntegrable _ _) fun x _ => hpt x
      _ = A ^ p * ∑ j ∈ s, |a j| / A * ∫ x in (0 : ℝ)..1, ‖F (x + θ j)‖ ^ p := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
          · congr 1; apply Finset.sum_congr rfl; intro j _
            rw [intervalIntegral.integral_const_mul]
          · intro j _
            exact (continuous_const.mul (hFn (θ j))).intervalIntegrable _ _
      _ = A ^ p * ∫ x in (0 : ℝ)..1, ‖F x‖ ^ p := by
          simp_rw [hshift]
          rw [← Finset.sum_mul]
          have hw : ∑ j ∈ s, |a j| / A = 1 := by rw [← Finset.sum_div]; exact div_self hpos.ne'
          rw [hw, one_mul]

/-- Riesz interpolation formula, period 1 (purely algebraic; proof in `PROOF_v2.md`):
`T'(x) = ∑_{j=1}^{2n} λ_j T(x+θ_j)`, `θ_j = (2j-1)/(4n)`,
`λ_j = 2π (-1)^{j+1} / (4n sin²((2j-1)π/(4n)))`, so `∑|λ_j| = 2πn`. -/
def RieszFormula : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (c : ℤ → ℂ) (x : ℝ),
    trigD n c x = ∑ j ∈ Finset.range (2 * n),
      ((2 * π * (-1) ^ j / (4 * n * Real.sin ((2 * j + 1) * π / (4 * n)) ^ 2) : ℝ) : ℂ) *
        trig n c (x + (2 * j + 1) / (4 * n))

/-- the mass identity `∑ |λ_j| = 2πn` (the second purely algebraic input). -/
def RieszMass : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∑ j ∈ Finset.range (2 * n),
      |2 * π * (-1) ^ j / (4 * n * Real.sin ((2 * j + 1) * π / (4 * n)) ^ 2)| = 2 * π * n

/-- `Lit_Zyg02_LpBernstein` follows from the two algebraic Riesz identities. -/
theorem bernstein_of_riesz (h1 : RieszFormula) (h2 : RieszMass) : Lit_Zyg02_LpBernstein := by
  intro n c p hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [trigD_zero]
    rw [Real.zero_rpow (by linarith)]; simp
  · have hF := continuous_trig n c
    have hper : Function.Periodic (trig n c) 1 := trig_periodic n c
    have := shift_sum_bound (Finset.range (2 * n))
      (fun j => 2 * π * (-1) ^ j / (4 * n * Real.sin ((2 * j + 1) * π / (4 * n)) ^ 2))
      (fun j => (2 * j + 1) / (4 * n)) (trig n c) hF hper hp
    rw [h2 n hn] at this
    have e : ∫ s in (0 : ℝ)..1, ‖trigD n c s‖ ^ p = ∫ x in (0 : ℝ)..1, ‖∑ j ∈ Finset.range (2 * n),
        ((2 * π * (-1) ^ j / (4 * n * Real.sin ((2 * j + 1) * π / (4 * n)) ^ 2) : ℝ) : ℂ) *
          trig n c (x + (2 * j + 1) / (4 * n))‖ ^ p :=
      intervalIntegral.integral_congr fun x _ => by simp only [h1 n hn c x]
    rw [e]; exact this

lemma ee_quarter (j n : ℕ) (hn : 1 ≤ n) :
    ee ((n : ℝ) * ((2 * j + 1) / (4 * n))) = Complex.I * (-1) ^ j := by
  unfold ee
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have : (2 * (π : ℂ) * Complex.I * (((n : ℝ) * ((2 * j + 1) / (4 * n)) : ℝ) : ℂ)) =
      (j : ℂ) * (π * Complex.I) + (π / 2 * Complex.I) := by
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn'
    push_cast; field_simp; ring
  rw [this, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
  have : Complex.exp (↑π / 2 * Complex.I) = Complex.I := by
    exact Complex.exp_pi_div_two_mul_I
  rw [this]; ring

lemma sin_quarter_pos (j n : ℕ) (hn : 1 ≤ n) (hj : j < 2 * n) :
    0 < Real.sin ((2 * j + 1) * π / (4 * n)) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have hn' : (0 : ℝ) < n := by positivity
    rw [div_lt_iff₀ (by positivity)]
    have : (2 * (j : ℝ) + 1) < 4 * n := by
      have : (j : ℝ) + 1 ≤ 2 * n := by exact_mod_cast hj
      linarith
    nlinarith [Real.pi_pos]

/-- `RieszMass` follows from `RieszFormula` (apply it to `T = e(n x)` at `x = 0`). -/
theorem mass_of_formula (h1 : RieszFormula) : RieszMass := by
  intro n hn
  set c : ℤ → ℂ := fun k => if k = (n : ℤ) then 1 else 0 with hc
  have hmem : (n : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := by
    simp
  have hT : ∀ x, trig n c x = ee ((n : ℝ) * x) := by
    intro x; unfold trig
    rw [Finset.sum_eq_single (n : ℤ)]
    · simp [hc]
    · intro b _ hb; simp [hc, hb]
    · intro h; exact absurd hmem h
  have hD : trigD n c 0 = 2 * (π : ℂ) * Complex.I * n := by
    unfold trigD
    rw [Finset.sum_eq_single (n : ℤ)]
    · simp [hc, ee]
    · intro b _ hb; simp [hc, hb]
    · intro h; exact absurd hmem h
  have key := h1 n hn c 0
  rw [hD] at key
  simp_rw [hT] at key
  have e2 : ∀ j ∈ Finset.range (2 * n),
      ((2 * π * (-1) ^ j / (4 * n * Real.sin ((2 * j + 1) * π / (4 * n)) ^ 2) : ℝ) : ℂ) *
        ee ((n : ℝ) * (0 + (2 * j + 1) / (4 * n))) =
      Complex.I * ((|2 * π * (-1) ^ j / (4 * n * Real.sin ((2 * j + 1) * π / (4 * n)) ^ 2)| : ℝ) : ℂ) := by
    intro j hj
    rw [zero_add, ee_quarter j n hn]
    have hs := sin_quarter_pos j n hn (Finset.mem_range.1 hj)
    have hd : 0 < 4 * (n : ℝ) * Real.sin ((2 * j + 1) * π / (4 * n)) ^ 2 := by positivity
    have hab : |2 * π * (-1) ^ j / (4 * n * Real.sin ((2 * j + 1) * π / (4 * n)) ^ 2)| =
        2 * π / (4 * n * Real.sin ((2 * j + 1) * π / (4 * n)) ^ 2) := by
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos hd,
        abs_of_pos (by positivity)]
    rw [hab]
    push_cast
    rcases neg_one_pow_eq_or ℂ j with h | h <;> rw [h] <;> ring
  rw [Finset.sum_congr rfl e2, ← Finset.mul_sum] at key
  have key2 : (((2 * π * n : ℝ)) : ℂ) = ((∑ j ∈ Finset.range (2 * n),
      |2 * π * (-1) ^ j / (4 * n * Real.sin ((2 * j + 1) * π / (4 * n)) ^ 2)| : ℝ) : ℂ) := by
    push_cast
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    apply mul_left_cancel₀ hI
    rw [← key]; ring
  exact_mod_cast key2.symm

end
end H4P.SpecD5.N35
