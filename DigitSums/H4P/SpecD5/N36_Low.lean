import DigitSums.H4P.SpecD5.N36_Cov
import DigitSums.H4P.SpecD5.N36_Count

/-!
# N3.6 part 7: the low-zero contribution

`((y+U)^ρ - y^ρ)/ρ = ∫_0^U (y+v)^{ρ-1} dv` (FTC), Cauchy–Schwarz in `v`, Fubini, and
`cov_bound` with `σ = -1/2` (coefficients `1`):
`∫_X^{4X} ‖Σ_{ρ low} ((y+U)^ρ - y^ρ)/ρ‖² dy ≤ U² e^{(log 4)²/4} √π (M Cκ) #low`.
-/

open MeasureTheory Complex Finset intervalIntegral

namespace N36

theorem cont_log_shift (y : ℝ) (hy : 0 < y) : ContinuousOn (fun v : ℝ => Real.log (y + v)) (Set.Ici 0) := by
  refine Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) ?_
  intro v hv
  have : (0:ℝ) ≤ v := hv
  show y + v ∈ {x : ℝ | x ≠ 0}
  simp only [Set.mem_setOf_eq]; linarith

theorem ftc_power (ρ : ℂ) (hρ : ρ ≠ 0) (y U : ℝ) (hy : 0 < y) (hU : 0 ≤ U) :
    (cexp (ρ * (Real.log (y + U) : ℂ)) - cexp (ρ * (Real.log y : ℂ))) / ρ =
      ∫ v in (0:ℝ)..U, cexp ((ρ - 1) * (Real.log (y + v) : ℂ)) := by
  have hd : ∀ v ∈ Set.uIcc (0:ℝ) U,
      HasDerivAt (fun v : ℝ => cexp (ρ * (Real.log (y + v) : ℂ)) / ρ)
        (cexp ((ρ - 1) * (Real.log (y + v) : ℂ))) v := by
    intro v hv
    have hv0 : 0 ≤ v := by rw [Set.uIcc_of_le hU] at hv; exact hv.1
    have hyv : 0 < y + v := by linarith
    have h1 : HasDerivAt (fun v : ℝ => Real.log (y + v)) (1 / (y + v)) v := by
      have := ((hasDerivAt_id v).const_add y).log hyv.ne'
      simpa using this
    have h2 := ((h1.ofReal_comp.const_mul ρ).cexp).div_const ρ
    convert h2 using 1
    have hL : cexp (-(Real.log (y + v) : ℂ)) = ((1 / (y + v) : ℝ) : ℂ) := by
      rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hyv]; push_cast; simp
    have : cexp ((ρ - 1) * (Real.log (y + v) : ℂ)) =
        cexp (ρ * (Real.log (y + v) : ℂ)) * ((1 / (y + v) : ℝ) : ℂ) := by
      rw [show (ρ - 1) * (Real.log (y + v) : ℂ) = ρ * (Real.log (y + v) : ℂ) + -(Real.log (y + v) : ℂ)
        by ring, Complex.exp_add, hL]
    rw [this]
    field_simp
  have hint : IntervalIntegrable (fun v : ℝ => cexp ((ρ - 1) * (Real.log (y + v) : ℂ))) volume 0 U := by
    refine ContinuousOn.intervalIntegrable ?_
    have hc := (cont_log_shift y hy).mono (show Set.uIcc (0:ℝ) U ⊆ Set.Ici 0 by
      rw [Set.uIcc_of_le hU]; exact fun v hv => hv.1)
    exact Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hc))
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  simp only [add_zero] at this
  rw [this, sub_div]

theorem cs_interval (f : ℝ → ℂ) (U : ℝ) (hU : 0 ≤ U) (hf : ContinuousOn f (Set.Icc 0 U)) :
    ‖∫ v in (0:ℝ)..U, f v‖ ^ 2 ≤ U * ∫ v in (0:ℝ)..U, ‖f v‖ ^ 2 := by
  have hg : ContinuousOn (fun v => ‖f v‖) (Set.Icc 0 U) := hf.norm
  have hgi : IntervalIntegrable (fun v => ‖f v‖) volume 0 U := by
    refine ContinuousOn.intervalIntegrable ?_; rwa [Set.uIcc_of_le hU]
  have hg2i : IntervalIntegrable (fun v => ‖f v‖ ^ 2) volume 0 U := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hU]; exact hg.pow 2
  have h1 : ‖∫ v in (0:ℝ)..U, f v‖ ≤ ∫ v in (0:ℝ)..U, ‖f v‖ :=
    intervalIntegral.norm_integral_le_integral_norm hU
  set I1 := ∫ v in (0:ℝ)..U, ‖f v‖ with hI1
  set I2 := ∫ v in (0:ℝ)..U, ‖f v‖ ^ 2 with hI2
  have h2 : I1 ^ 2 ≤ U * I2 := by
    rcases hU.eq_or_lt with h | h
    · subst h; simp [hI1]
    · set m := I1 / U with hm
      have hpos : 0 ≤ ∫ v in (0:ℝ)..U, (‖f v‖ - m) ^ 2 :=
        intervalIntegral.integral_nonneg hU fun v _ => sq_nonneg _
      have hexp : ∫ v in (0:ℝ)..U, (‖f v‖ - m) ^ 2 = I2 - 2 * m * I1 + m ^ 2 * U := by
        have : ∀ v, (‖f v‖ - m) ^ 2 = ‖f v‖ ^ 2 - 2 * m * ‖f v‖ + m ^ 2 := fun v => by ring
        simp_rw [this]
        rw [intervalIntegral.integral_add (hg2i.sub (hgi.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub hg2i (hgi.const_mul _), intervalIntegral.integral_const_mul]
        simp [hI1, hI2]; ring
      rw [hexp] at hpos
      have : m * U = I1 := by rw [hm]; field_simp
      nlinarith
  have h3 : 0 ≤ ‖∫ v in (0:ℝ)..U, f v‖ := norm_nonneg _
  calc ‖∫ v in (0:ℝ)..U, f v‖ ^ 2 ≤ I1 ^ 2 := pow_le_pow_left₀ h3 h1 2
    _ ≤ U * I2 := h2

theorem swap_box (F : ℝ → ℝ → ℝ) (a b c d : ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.Icc c d)) (hab : a ≤ b) (hcd : c ≤ d) :
    IntervalIntegrable (fun y => ∫ v in c..d, F y v) volume a b ∧
      IntervalIntegrable (fun v => ∫ y in a..b, F y v) volume c d ∧
      (∫ y in a..b, ∫ v in c..d, F y v) = ∫ v in c..d, ∫ y in a..b, F y v := by
  have hI0 : IntegrableOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.Icc c d) (volume.prod volume) :=
    hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) (μ := volume.prod volume)
  have hI1 : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact hI0.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have h := hI1.integral_prod_left
    simp only [Function.uncurry] at h
    simp only [intervalIntegral.integral_of_le hcd]
    exact h
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    have h := hI1.integral_prod_right
    simp only [Function.uncurry] at h
    simp only [intervalIntegral.integral_of_le hab]
    exact h
  · simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
    exact integral_integral_swap hI1

theorem low_int {ι : Type*} [Fintype ι] (γ : ι → ℝ) (M X U : ℝ) (L : Finset ι)
    (hZ : ∀ k : ℤ, ((Finset.univ.filter fun j => ⌊γ j⌋ = k).card : ℝ) ≤ M)
    (hX : 0 < X) (hU0 : 0 ≤ U) :
    ∫ y in X..4 * X, ‖∑ j ∈ L, (cexp ((((1 / 2 : ℝ) : ℂ) + I * γ j) * (Real.log (y + U) : ℂ)) -
        cexp ((((1 / 2 : ℝ) : ℂ) + I * γ j) * (Real.log y : ℂ))) /
          (((1 / 2 : ℝ) : ℂ) + I * γ j)‖ ^ 2 ≤
      U ^ 2 * (Real.exp (Real.log 4 ^ 2 / 4) * (Real.sqrt Real.pi * (M * Ckap) * (L.card : ℝ))) := by
  classical
  have hM : 0 ≤ M := le_trans (Nat.cast_nonneg _) (hZ 0)
  set ρ : ι → ℂ := fun j => ((1 / 2 : ℝ) : ℂ) + I * γ j with hρ
  have hρ0 : ∀ j, ρ j ≠ 0 := by
    intro j h
    have := congrArg Complex.re h
    simp [hρ] at this
  set f : ℝ → ℝ → ℂ := fun y v => ∑ j ∈ L, cexp ((ρ j - 1) * (Real.log (y + v) : ℂ)) with hf
  set G : ℝ → ℝ → ℝ := fun y v => ‖f y v‖ ^ 2 with hG
  have hGc : ContinuousOn (Function.uncurry G) (Set.Icc X (4 * X) ×ˢ Set.Icc 0 U) := by
    have hlog : ContinuousOn (fun p : ℝ × ℝ => Real.log (p.1 + p.2)) (Set.Icc X (4 * X) ×ˢ Set.Icc 0 U) := by
      refine Real.continuousOn_log.comp (continuous_fst.add continuous_snd).continuousOn ?_
      rintro ⟨y, v⟩ ⟨⟨hy, _⟩, ⟨hv, _⟩⟩
      show y + v ∈ {x : ℝ | x ≠ 0}
      simp only [Set.mem_setOf_eq]; simp only at hy hv; linarith
    show ContinuousOn (fun p : ℝ × ℝ => ‖f p.1 p.2‖ ^ 2) _
    refine ContinuousOn.pow (ContinuousOn.norm ?_) 2
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hlog))
  obtain ⟨hHint, hVint, hswap⟩ := swap_box G X (4 * X) 0 U hGc (by linarith) hU0
  -- pointwise Cauchy–Schwarz
  have hpt : ∀ y ∈ Set.Icc X (4 * X),
      ‖∑ j ∈ L, (cexp (ρ j * (Real.log (y + U) : ℂ)) - cexp (ρ j * (Real.log y : ℂ))) / ρ j‖ ^ 2 ≤
        U * ∫ v in (0:ℝ)..U, G y v := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hX hy.1
    have hcont : ∀ j ∈ L, ContinuousOn (fun v : ℝ => cexp ((ρ j - 1) * (Real.log (y + v) : ℂ)))
        (Set.Icc 0 U) := by
      intro j _
      have hc := (cont_log_shift y hy0).mono (show Set.Icc (0:ℝ) U ⊆ Set.Ici 0 from fun v hv => hv.1)
      exact Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hc))
    have hint : ∀ j ∈ L, IntervalIntegrable (fun v : ℝ => cexp ((ρ j - 1) * (Real.log (y + v) : ℂ)))
        volume 0 U := by
      intro j hj
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hU0]; exact hcont j hj
    have heq : ∑ j ∈ L, (cexp (ρ j * (Real.log (y + U) : ℂ)) - cexp (ρ j * (Real.log y : ℂ))) / ρ j =
        ∫ v in (0:ℝ)..U, f y v := by
      rw [hf]
      simp only
      rw [intervalIntegral.integral_finsetSum hint]
      exact Finset.sum_congr rfl fun j _ => ftc_power (ρ j) (hρ0 j) y U hy0 hU0
    rw [heq]
    exact cs_interval (f y) U hU0 (continuousOn_finsetSum _ hcont)
  -- the y-integral for fixed v
  have hy_int : ∀ v ∈ Set.Icc (0:ℝ) U, ∫ y in X..4 * X, G y v ≤
      Real.exp (Real.log 4 ^ 2 / 4) * (Real.sqrt Real.pi * (M * Ckap) * (L.card : ℝ)) := by
    intro v hv
    have hXv : 0 < X + v := by linarith [hv.1]
    set c : ι → ℂ := fun j => if j ∈ L then 1 else 0 with hc
    have h1 : ∀ y, G y v = ‖∑ j, c j * cexp ((((-1 / 2 : ℝ) : ℂ) + I * γ j) * (Real.log (y + v) : ℂ))‖ ^ 2 := by
      intro y
      have : ∑ j, c j * cexp ((((-1 / 2 : ℝ) : ℂ) + I * γ j) * (Real.log (y + v) : ℂ)) = f y v := by
        rw [hf]
        simp only [hc, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 2
        rw [hρ]; push_cast; ring
      rw [this]
    have h2 : ∫ y in X..4 * X, G y v = ∫ t in X + v..4 * X + v,
        ‖∑ j, c j * cexp ((((-1 / 2 : ℝ) : ℂ) + I * γ j) * (Real.log t : ℂ))‖ ^ 2 := by
      simp_rw [h1]
      exact intervalIntegral.integral_comp_add_right (fun t => ‖∑ j, c j * cexp ((((-1 / 2 : ℝ) : ℂ) + I * γ j) * (Real.log t : ℂ))‖ ^ 2) v
    rw [h2]
    have hK := fun j => sum_kernel_le γ M hZ j
    have hcov := cov_bound γ c (-1 / 2 : ℝ) (M * Ckap) (X + v) (4 * X + v) 1 hXv (by linarith) (fun u _ => by
      have : (2 * (-1 / 2 : ℝ) + 1) * u = 0 := by ring
      rw [this, Real.exp_zero]) hK
    have hcard : ∑ j, ‖c j‖ ^ 2 = (L.card : ℝ) := by
      have e : ∀ x, ‖c x‖ ^ 2 = if x ∈ L then (1 : ℝ) else 0 := by
        intro x; simp only [hc]; split_ifs <;> simp
      simp only [e]; rw [Finset.sum_ite_mem]; simp
    rw [hcard] at hcov
    refine hcov.trans ?_
    rw [one_mul]
    have hℓ0 : 0 ≤ Real.log (4 * X + v) - Real.log (X + v) :=
      sub_nonneg.mpr (Real.log_le_log hXv (by linarith))
    have hℓ : Real.log (4 * X + v) - Real.log (X + v) ≤ Real.log 4 := by
      have : Real.log (4 * X + v) ≤ Real.log (4 * (X + v)) :=
        Real.log_le_log (by linarith) (by linarith [hv.1])
      rw [Real.log_mul (by norm_num) hXv.ne'] at this
      linarith
    have hE : Real.exp ((Real.log (4 * X + v) - Real.log (X + v)) ^ 2 / 4) ≤ Real.exp (Real.log 4 ^ 2 / 4) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hC : 0 ≤ Real.sqrt Real.pi * (M * Ckap) * (L.card : ℝ) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hM Ckap_nonneg)) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right hE hC
  -- assemble
  have hLHS : IntervalIntegrable (fun y => ‖∑ j ∈ L, (cexp (ρ j * (Real.log (y + U) : ℂ)) -
      cexp (ρ j * (Real.log y : ℂ))) / ρ j‖ ^ 2) volume X (4 * X) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    have hlog : ContinuousOn Real.log (Set.Icc X (4 * X)) :=
      Real.continuousOn_log.mono (fun y hy => (lt_of_lt_of_le hX hy.1).ne')
    have hlog2 : ContinuousOn (fun y : ℝ => Real.log (y + U)) (Set.Icc X (4 * X)) := by
      refine Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) ?_
      intro y hy; show y + U ∈ {x : ℝ | x ≠ 0}
      simp only [Set.mem_setOf_eq]; linarith [hy.1]
    refine ContinuousOn.pow (ContinuousOn.norm (continuousOn_finsetSum _ fun j _ => ?_)) 2
    refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) _
    · exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn hlog2))
    · exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn hlog))
  have hstep1 := intervalIntegral.integral_mono_on (by linarith : X ≤ 4 * X) hLHS
    (hHint.const_mul U) hpt
  refine hstep1.trans ?_
  rw [intervalIntegral.integral_const_mul, hswap]
  have hbd : ∫ v in (0:ℝ)..U, ∫ y in X..4 * X, G y v ≤
      ∫ v in (0:ℝ)..U, Real.exp (Real.log 4 ^ 2 / 4) * (Real.sqrt Real.pi * (M * Ckap) * (L.card : ℝ)) := by
    exact intervalIntegral.integral_mono_on hU0 hVint intervalIntegrable_const (fun v hv => hy_int v hv)
  have hconst : ∫ v in (0:ℝ)..U, Real.exp (Real.log 4 ^ 2 / 4) * (Real.sqrt Real.pi * (M * Ckap) * (L.card : ℝ)) =
      U * (Real.exp (Real.log 4 ^ 2 / 4) * (Real.sqrt Real.pi * (M * Ckap) * (L.card : ℝ))) := by
    simp; ring
  rw [hconst] at hbd
  calc U * ∫ v in (0:ℝ)..U, ∫ y in X..4 * X, G y v ≤ U * (U * _) := mul_le_mul_of_nonneg_left hbd hU0
    _ = _ := by ring

end N36
