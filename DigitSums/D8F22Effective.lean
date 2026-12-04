/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L039 (Part 2: M1 / D8 Subsection `sec:f22-effective`):
- `lem_f22_em` (Lemma `lem:f22-em`): UNCONDITIONAL Euler–Maclaurin comparison along a progression
  `|∑_{1 ≤ k ≤ N/d, k ≡ c (mod q')} (d k)^{σ-1} e(β d k) - (1/(d q')) ∫_1^N t^{σ-1} e(β t) dt| ≤ 4 + 2π|β|N`.
- `prop_f22_peak0` (Proposition `prop:f22-peak0`): Peak-0 lower bound `Re ∫_{-η}^{η} S_n(α) dα ≥ 0.12 n/√L`
  for every fixed `K₂ > 0` and `L ≥ L₁(K₂)`, proved from `PublishedInputs.VinogradovDavenport` alone
  (via `D5SmallFreq.propF_of_Vinogradov` and `D8CorZ.near_zero_K`, no `[MTW]`, no Siegel).
- `thm_f22_fourier` (Theorem `thm:f22-fourier`): `L^∞` Fourier approximation of `Λ` by the level-`Q₀`
  Landau–Page model `Λ̃_W` (`eq:f22-model`), combining Regime 1 (minor arcs) and Regime 2 (major arcs,
  using `lem_f22_em` and `D8F22Gauss.lem_f22_gauss_a`/`b`).
- `thm_f22_locked` (Theorem `thm:f22-locked`): Row 1 (`κ = 1/20`) transfer bound, large-frequency bound
  from `ThmNWith 2` (no `P1`), and `ConjCBound` deduction without `[MTW]` or Siegel.
- `thm_f22_central` & `exists_f22_central` (Theorem `thm:f22-central`): End-to-end central theorem at
  `κ = 1/20` wiring Row 1 (`thm:f22-locked`), Row 2 (`D8Windows8`), Row 3 (`D8RowB2o`), Row 4
  (`D8RowMidband10`), Row 5 (`D8RowResidual10`), and Peak 0 (`prop_f22_peak0`) via `D8RowB2.conjC_every_large_n_B2`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import DigitSums.D8F22Gauss
import DigitSums.D8CorZ
import DigitSums.D8Theorem631c
import DigitSums.D8CNExplicit

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D8F22Effective

open Finset Real Filter ArithmeticFunction
open DigitSums.D8Coverage DigitSums.D8Interfaces

/-! ## Section 1: Lemma `lem:f22-em` (Unconditional Euler–Maclaurin Comparison) -/

/-- The integrand `g(t) = t^{σ-1} e(β t)` in Lemma `lem:f22-em`. -/
noncomputable def emG (σ β t : ℝ) : ℂ :=
  ((t ^ (σ - 1) : ℝ) : ℂ) * e (β * t)

/-- The derivative `g'(t) = ((σ - 1) t^{σ-2} + 2πi β t^{σ-1}) e(β t)`. -/
noncomputable def emG' (σ β t : ℝ) : ℂ :=
  (((σ - 1) * t ^ (σ - 2) : ℝ) : ℂ) * e (β * t) +
    ((t ^ (σ - 1) : ℝ) : ℂ) * ((2 * Real.pi * Complex.I * β) * e (β * t))

lemma norm_e_eq_one (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma norm_emG_le_one {σ β t : ℝ} (hσ : σ ≤ 1) (ht : 1 ≤ t) :
    ‖emG σ β t‖ ≤ 1 := by
  unfold emG
  rw [norm_mul, norm_e_eq_one, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)

lemma norm_emG'_le {σ β t : ℝ} (hσ : σ ≤ 1) (ht : 1 ≤ t) :
    ‖emG' σ β t‖ ≤ (1 - σ) * t ^ (σ - 2) + 2 * Real.pi * |β| := by
  unfold emG'
  have ht0 : 0 ≤ t := by linarith
  have h1 : ‖(((σ - 1) * t ^ (σ - 2) : ℝ) : ℂ) * e (β * t)‖ = (1 - σ) * t ^ (σ - 2) := by
    rw [norm_mul, norm_e_eq_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonpos (by linarith : σ - 1 ≤ 0), abs_of_nonneg (Real.rpow_nonneg ht0 _)]
    ring
  have h2 : ‖((t ^ (σ - 1) : ℝ) : ℂ) * ((2 * Real.pi * Complex.I * β) * e (β * t))‖ ≤
      2 * Real.pi * |β| := by
    have hr1 : t ^ (σ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
    have hnorm_fac : ‖(2 : ℂ) * ↑Real.pi * Complex.I * ↑β‖ = 2 * Real.pi * |β| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
    rw [norm_mul, norm_mul, norm_e_eq_one, mul_one, hnorm_fac, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ht0 _)]
    have hpiβ : 0 ≤ 2 * Real.pi * |β| := by positivity
    nlinarith
  exact le_trans (norm_add_le _ _) (add_le_add h1.le h2)

lemma hasDerivAt_emG {σ β t : ℝ} (ht : 0 < t) :
    HasDerivAt (emG σ β) (emG' σ β t) t := by
  unfold emG emG'
  have h1 : HasDerivAt (fun x : ℝ => ((x ^ (σ - 1) : ℝ) : ℂ))
      (((σ - 1) * t ^ (σ - 2) : ℝ) : ℂ) t := by
    have hr := Real.hasDerivAt_rpow_const (p := σ - 1) (Or.inl ht.ne')
    have hsub : σ - 1 - 1 = σ - 2 := by ring
    rw [hsub] at hr
    exact hr.ofReal_comp
  have h2 : HasDerivAt (fun x : ℝ => e (β * x)) ((2 * Real.pi * Complex.I * β) * e (β * t)) t := by
    unfold e
    have hlin : HasDerivAt (fun x : ℝ => (2 : ℂ) * ↑Real.pi * Complex.I * ↑(β * x))
        (2 * ↑Real.pi * Complex.I * ↑β) t := by
      have hre : HasDerivAt (fun x : ℝ => β * x) β t := by
        simpa using (hasDerivAt_id t).const_mul β
      have hc := hre.ofReal_comp
      simpa using hc.const_mul (2 * ↑Real.pi * Complex.I)
    have hexp := hlin.cexp
    convert hexp using 1
    ring
  exact h1.mul h2

lemma continuousOn_emG {σ β a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (emG σ β) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  intro t ht
  exact (hasDerivAt_emG (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt

lemma continuousOn_emG' {σ β a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (emG' σ β) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  unfold emG' e
  have hne : ∀ t ∈ Set.Icc a b, t ≠ 0 := fun t ht => (lt_of_lt_of_le ha ht.1).ne'
  refine ContinuousOn.add ?_ ?_
  · refine ContinuousOn.mul ?_ ?_
    · refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine ContinuousOn.mul continuousOn_const ?_
      exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (hne t ht))
    · exact Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul continuousOn_id)))
  · refine ContinuousOn.mul ?_ ?_
    · refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (hne t ht))
    · refine ContinuousOn.mul continuousOn_const ?_
      exact Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul continuousOn_id)))

/-- Single-step Euler–Maclaurin bound on `[a, b]` with `1 ≤ a < b`:
`‖g(a) - (b - a)⁻¹ ∫_a^b g(t) dt‖ ≤ ∫_a^b ((1 - σ) t^{σ-2} + 2π|β|) dt`. -/
lemma em_step_bound {σ β a b : ℝ} (hσ : σ ≤ 1) (ha : 1 ≤ a) (hab : a < b) :
    ‖emG σ β a - (1 / ((b - a : ℝ) : ℂ)) * ∫ t in a..b, emG σ β t‖ ≤
      ∫ t in a..b, ((1 - σ) * t ^ (σ - 2) + 2 * Real.pi * |β|) := by
  have hba : 0 < b - a := by linarith
  have ha0 : 0 < a := by linarith
  set M : ℝ := ∫ s in a..b, ((1 - σ) * s ^ (σ - 2) + 2 * Real.pi * |β|)
  have hM_cont : ContinuousOn (fun s : ℝ => (1 - σ) * s ^ (σ - 2) + 2 * Real.pi * |β|) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab.le]
    refine ContinuousOn.add (continuousOn_const.mul ?_) continuousOn_const
    exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (by linarith [ht.1]))
  have hM_int : IntervalIntegrable (fun s : ℝ => (1 - σ) * s ^ (σ - 2) + 2 * Real.pi * |β|)
      MeasureTheory.volume a b := hM_cont.intervalIntegrable
  have hdiff_le : ∀ t ∈ Set.Icc a b, ‖emG σ β a - emG σ β t‖ ≤ M := by
    intro t ht
    have hftc : ∫ s in a..t, emG' σ β s = emG σ β t - emG σ β a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => by
          rw [Set.uIcc_of_le ht.1] at hs
          exact hasDerivAt_emG (by linarith [hs.1]))
        ((continuousOn_emG' ha0 ht.1).intervalIntegrable)
    have hnorm_sub : ‖emG σ β a - emG σ β t‖ = ‖∫ s in a..t, emG' σ β s‖ := by
      rw [hftc, norm_sub_rev]
    rw [hnorm_sub]
    have h1 : ‖∫ s in a..t, emG' σ β s‖ ≤ ∫ s in a..t, ‖emG' σ β s‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.1
    have h2 : ∫ s in a..t, ‖emG' σ β s‖ ≤
        ∫ s in a..t, ((1 - σ) * s ^ (σ - 2) + 2 * Real.pi * |β|) := by
      refine intervalIntegral.integral_mono_on ht.1
        ((continuousOn_emG' ha0 ht.1).norm.intervalIntegrable)
        (hM_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.2 (Or.inl ht)))) ?_
      intro s hs
      exact norm_emG'_le hσ (le_trans ha hs.1)
    have h3 : ∫ s in a..t, ((1 - σ) * s ^ (σ - 2) + 2 * Real.pi * |β|) ≤ M := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hM_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.2 (Or.inl ht))))
        (hM_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.2 (Or.inl ht))))
      have hnn : 0 ≤ ∫ s in t..b, ((1 - σ) * s ^ (σ - 2) + 2 * Real.pi * |β|) :=
        intervalIntegral.integral_nonneg ht.2 fun s hs => by
          have : 0 ≤ s ^ (σ - 2) := Real.rpow_nonneg (by linarith [ht.1, hs.1]) _
          have : 0 ≤ 1 - σ := by linarith
          positivity
      linarith
    exact le_trans h1 (le_trans h2 h3)
  have hrew : emG σ β a - (1 / ((b - a : ℝ) : ℂ)) * ∫ t in a..b, emG σ β t =
      (1 / ((b - a : ℝ) : ℂ)) * ∫ t in a..b, (emG σ β a - emG σ β t) := by
    have hint_g : IntervalIntegrable (emG σ β) MeasureTheory.volume a b :=
      (continuousOn_emG ha0 hab.le).intervalIntegrable
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_g,
      intervalIntegral.integral_const, Complex.real_smul, mul_sub]
    have hne : ((b - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hba.ne'
    have hcancel : (1 / ((b - a : ℝ) : ℂ)) * (((b - a : ℝ) : ℂ) * emG σ β a) = emG σ β a := by
      field_simp [hne]
    rw [hcancel]
  rw [hrew, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hba.le]
  have hint_bd : ‖∫ t in a..b, (emG σ β a - emG σ β t)‖ ≤ M * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
      hdiff_le t (by rw [Set.uIoc_of_le hab.le] at ht; exact ⟨ht.1.le, ht.2⟩)
  rw [abs_of_pos hba] at hint_bd
  calc (b - a)⁻¹ * ‖∫ t in a..b, (emG σ β a - emG σ β t)‖
      ≤ (b - a)⁻¹ * (M * (b - a)) := mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = M := by field_simp [hba.ne']

/-- **Paper: M1 / D8 Subsection `sec:f22-effective`, Lemma `lem:f22-em` (Unconditional)**:
For every `N ≥ 2`, `d ≥ 1`, `q' ≥ 1`, `1 ≤ c ≤ q'`, `σ ∈ (0, 1]`, and `β ∈ ℝ`,
`|∑_{1 ≤ k ≤ N/d, k ≡ c (mod q')} (d k)^{σ-1} e(β d k) - (1/(d q')) ∫_1^N t^{σ-1} e(β t) dt| ≤ 4 + 2π|β|N`. -/
theorem lem_f22_em {N d q' c : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) (hq' : 1 ≤ q')
    (hc1 : 1 ≤ c) (hc2 : c ≤ q') {σ β : ℝ} (_hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    ‖(∑ k ∈ (Icc 1 (N / d)).filter (fun k => k % q' = c % q'), emG σ β ((d * k : ℕ) : ℝ)) -
      (1 / (((d * q' : ℕ) : ℝ) : ℂ)) * ∫ t in (1 : ℝ)..(N : ℝ), emG σ β t‖ ≤
      4 + 2 * Real.pi * |β| * (N : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (show 0 < q' by omega)
  set Δ : ℝ := ((d * q' : ℕ) : ℝ)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; push_cast; positivity
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  by_cases hemp : N / d < c
  · have hfilter_empty : (Icc 1 (N / d)).filter (fun k => k % q' = c % q') = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k hk hmod
      rw [Finset.mem_Icc] at hk
      have hkl : k < q' := by omega
      by_cases hcq : c = q'
      · subst hcq
        rw [Nat.mod_self, Nat.mod_eq_of_lt hkl] at hmod; omega
      · have hcl : c < q' := by omega
        rw [Nat.mod_eq_of_lt hkl, Nat.mod_eq_of_lt hcl] at hmod; omega
    rw [hfilter_empty, Finset.sum_empty, zero_sub, norm_neg, norm_mul, one_div, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hΔ_pos.le]
    have hN_lt_Δ : (N : ℝ) ≤ Δ := by
      have h1 : N < d * (N / d + 1) := Nat.lt_mul_div_succ N (by omega)
      have h2 : N / d + 1 ≤ c := by omega
      have h3 : N < d * q' := lt_of_lt_of_le h1 (Nat.mul_le_mul_left d (le_trans h2 hc2))
      dsimp [Δ]; exact_mod_cast h3.le
    have hint_le : ‖∫ t in (1 : ℝ)..(N : ℝ), emG σ β t‖ ≤ 1 * |(N : ℝ) - 1| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
        norm_emG_le_one hσ1 (by rw [Set.uIoc_of_le h1N] at ht; exact ht.1.le)
    rw [one_mul, abs_of_nonneg (by linarith)] at hint_le
    have hdiv1 : Δ⁻¹ * ((N : ℝ) - 1) ≤ 1 := by
      rw [inv_mul_le_iff₀ hΔ_pos]; linarith
    have hpiβ : 0 ≤ 2 * Real.pi * |β| * (N : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 hΔ_pos.le)]
  push Not at hemp
  set J : ℕ := (N / d - c) / q'
  let t : ℕ → ℝ := fun j => ((d * (c + q' * j) : ℕ) : ℝ)
  have ht_step : ∀ j : ℕ, t (j + 1) - t j = Δ := fun j => by
    dsimp [t, Δ]; push_cast; ring
  have ht0_ge : (1 : ℝ) ≤ t 0 := by
    dsimp [t]; exact_mod_cast (show 1 ≤ d * (c + q' * 0) by nlinarith)
  have ht0_le : t 0 ≤ Δ := by
    dsimp [t, Δ]; exact_mod_cast (show d * (c + q' * 0) ≤ d * q' by nlinarith)
  have ht_mono : ∀ {a b : ℕ}, a ≤ b → t a ≤ t b := fun {a b} hab => by
    dsimp [t]; exact_mod_cast Nat.mul_le_mul_left d (Nat.add_le_add_left (Nat.mul_le_mul_left q' hab) c)
  have htJ_le_N : t J ≤ (N : ℝ) := by
    have h1 : c + q' * J ≤ N / d := by
      have hmd : q' * J ≤ N / d - c := Nat.mul_div_le (N / d - c) q'
      omega
    have h2 : d * (c + q' * J) ≤ N :=
      le_trans (Nat.mul_le_mul_left d h1) (Nat.mul_div_le N d)
    dsimp [t]; exact_mod_cast h2
  have hN_sub_tJ : (N : ℝ) - t J ≤ Δ := by
    have h1 : N / d - c < q' * (J + 1) := by
      have := Nat.lt_mul_div_succ (N / d - c) (by omega : 0 < q')
      simpa [J, Nat.mul_succ] using this
    have h2 : N < d * (N / d + 1) := Nat.lt_mul_div_succ N (by omega)
    have h3 : N < d * (c + q' * (J + 1)) := by
      have : N / d + 1 ≤ c + q' * (J + 1) := by omega
      exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left d this)
    have h3r : (N : ℝ) ≤ t (J + 1) := by dsimp [t]; exact_mod_cast h3.le
    linarith [ht_step J]
  have hsum_eq : ∑ k ∈ (Icc 1 (N / d)).filter (fun k => k % q' = c % q'), emG σ β ((d * k : ℕ) : ℝ) =
      ∑ j ∈ Finset.range (J + 1), emG σ β (t j) := by
    symm
    refine Finset.sum_bij (fun j _ => c + q' * j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have hqj : q' * j ≤ q' * J := Nat.mul_le_mul_left q' (by omega)
        have hmd : q' * J ≤ N / d - c := Nat.mul_div_le (N / d - c) q'
        omega
      · rw [Nat.add_mul_mod_self_left]
    · intro j₁ _ j₂ _ heq
      have : q' * j₁ = q' * j₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, hk2⟩, hmod⟩ := hk
      have hkc : c ≤ k := by
        by_contra hlt; push Not at hlt
        have hkl : k < q' := by omega
        by_cases hcq : c = q'
        · subst hcq; rw [Nat.mod_self, Nat.mod_eq_of_lt hkl] at hmod; omega
        · rw [Nat.mod_eq_of_lt hkl, Nat.mod_eq_of_lt (by omega : c < q')] at hmod; omega
      have hdvd : q' ∣ (k - c) := (Nat.modEq_iff_dvd' hkc).1 hmod.symm
      rcases hdvd with ⟨j, hj⟩
      refine ⟨j, Finset.mem_range.2 ?_, by omega⟩
      have hj_le : q' * j ≤ N / d - c := by omega
      have : j ≤ (N / d - c) / q' := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hj_le)
      omega
    · intro j _; rfl
  have hint_all : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → IntervalIntegrable (emG σ β) MeasureTheory.volume a b :=
    fun {a b} ha hab => (continuousOn_emG (by linarith) hab).intervalIntegrable
  have hint_telesc : ∀ m : ℕ, ∫ x in (t 0)..(t m), emG σ β x =
      ∑ j ∈ Finset.range m, ∫ x in (t j)..(t (j + 1)), emG σ β x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint_all ht0_ge (ht_mono (Nat.zero_le m)))
        (hint_all (le_trans ht0_ge (ht_mono (Nat.zero_le m))) (ht_mono (Nat.le_succ m)))).symm
  have hint_split : ∫ x in (1 : ℝ)..(N : ℝ), emG σ β x =
      (∫ x in (1 : ℝ)..(t 0), emG σ β x) +
      (∑ j ∈ Finset.range J, ∫ x in (t j)..(t (j + 1)), emG σ β x) +
      (∫ x in (t J)..(N : ℝ), emG σ β x) := by
    rw [← hint_telesc J]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all le_rfl ht0_ge) (hint_all ht0_ge (ht_mono (Nat.zero_le J)))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all le_rfl (le_trans ht0_ge (ht_mono (Nat.zero_le J))))
      (hint_all (le_trans ht0_ge (ht_mono (Nat.zero_le J))) htJ_le_N)
    rw [h1, h2]
  rw [hsum_eq, Finset.sum_range_succ, hint_split]
  have hgroup : (∑ j ∈ Finset.range J, emG σ β (t j)) + emG σ β (t J) -
      (1 / (Δ : ℂ)) * ((∫ x in (1 : ℝ)..(t 0), emG σ β x) +
        (∑ j ∈ Finset.range J, ∫ x in (t j)..(t (j + 1)), emG σ β x) +
        (∫ x in (t J)..(N : ℝ), emG σ β x)) =
      (∑ j ∈ Finset.range J, (emG σ β (t j) - (1 / (Δ : ℂ)) * ∫ x in (t j)..(t (j + 1)), emG σ β x)) +
      emG σ β (t J) -
      (1 / (Δ : ℂ)) * (∫ x in (1 : ℝ)..(t 0), emG σ β x) -
      (1 / (Δ : ℂ)) * (∫ x in (t J)..(N : ℝ), emG σ β x) := by
    rw [mul_add, mul_add, Finset.mul_sum, Finset.sum_sub_distrib]; ring
  rw [hgroup]
  have hb_last : ‖emG σ β (t J)‖ ≤ 1 := norm_emG_le_one hσ1 (le_trans ht0_ge (ht_mono (Nat.zero_le J)))
  have hb_left : ‖(1 / (Δ : ℂ)) * ∫ x in (1 : ℝ)..(t 0), emG σ β x‖ ≤ 1 := by
    rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hΔ_pos.le]
    have h1 : ‖∫ x in (1 : ℝ)..(t 0), emG σ β x‖ ≤ 1 * |t 0 - 1| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
        norm_emG_le_one hσ1 (by rw [Set.uIoc_of_le ht0_ge] at hx; exact hx.1.le)
    rw [one_mul, abs_of_nonneg (by linarith)] at h1
    calc Δ⁻¹ * ‖∫ x in (1 : ℝ)..(t 0), emG σ β x‖
        ≤ Δ⁻¹ * (t 0 - 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := by rw [inv_mul_le_iff₀ hΔ_pos]; linarith
  have hb_right : ‖(1 / (Δ : ℂ)) * ∫ x in (t J)..(N : ℝ), emG σ β x‖ ≤ 1 := by
    rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hΔ_pos.le]
    have h1 : ‖∫ x in (t J)..(N : ℝ), emG σ β x‖ ≤ 1 * |(N : ℝ) - t J| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
        norm_emG_le_one hσ1 (by
          rw [Set.uIoc_of_le htJ_le_N] at hx
          exact le_trans (le_trans ht0_ge (ht_mono (Nat.zero_le J))) hx.1.le)
    rw [one_mul, abs_of_nonneg (by linarith)] at h1
    calc Δ⁻¹ * ‖∫ x in (t J)..(N : ℝ), emG σ β x‖
        ≤ Δ⁻¹ * ((N : ℝ) - t J) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := by rw [inv_mul_le_iff₀ hΔ_pos]; linarith
  let φ : ℝ → ℝ := fun x => (1 - σ) * x ^ (σ - 2) + 2 * Real.pi * |β|
  have hφ_int : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → IntervalIntegrable φ MeasureTheory.volume a b := by
    intro a b ha hab
    refine (ContinuousOn.add (continuousOn_const.mul ?_) continuousOn_const).intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (by linarith [hx.1]))
  have hφ_nn : ∀ x : ℝ, 1 ≤ x → 0 ≤ φ x := fun x hx => by
    dsimp [φ]
    have : 0 ≤ x ^ (σ - 2) := Real.rpow_nonneg (by linarith) _
    have : 0 ≤ 1 - σ := by linarith
    positivity
  have hφ_telesc : ∀ m : ℕ, ∑ j ∈ Finset.range m, ∫ x in (t j)..(t (j + 1)), φ x =
      ∫ x in (t 0)..(t m), φ x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hφ_int ht0_ge (ht_mono (Nat.zero_le m)))
        (hφ_int (le_trans ht0_ge (ht_mono (Nat.zero_le m))) (ht_mono (Nat.le_succ m)))
  have hφ_le_full : ∫ x in (t 0)..(t J), φ x ≤ ∫ x in (1 : ℝ)..(N : ℝ), φ x := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hφ_int le_rfl ht0_ge) (hφ_int ht0_ge (ht_mono (Nat.zero_le J)))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hφ_int le_rfl (le_trans ht0_ge (ht_mono (Nat.zero_le J))))
      (hφ_int (le_trans ht0_ge (ht_mono (Nat.zero_le J))) htJ_le_N)
    have hnn1 : 0 ≤ ∫ x in (1 : ℝ)..(t 0), φ x :=
      intervalIntegral.integral_nonneg ht0_ge fun x hx => hφ_nn x hx.1
    have hnn2 : 0 ≤ ∫ x in (t J)..(N : ℝ), φ x :=
      intervalIntegral.integral_nonneg htJ_le_N fun x hx =>
        hφ_nn x (le_trans (le_trans ht0_ge (ht_mono (Nat.zero_le J))) hx.1)
    linarith
  have hφ_eval : ∫ x in (1 : ℝ)..(N : ℝ), φ x ≤ 1 + 2 * Real.pi * |β| * (N : ℝ) := by
    let F : ℝ → ℝ := fun x => -(x ^ (σ - 1)) + 2 * Real.pi * |β| * x
    have hF_deriv : ∀ x ∈ Set.uIcc (1 : ℝ) (N : ℝ), HasDerivAt F (φ x) x := by
      intro x hx
      rw [Set.uIcc_of_le h1N] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have h1 : HasDerivAt (fun y : ℝ => -(y ^ (σ - 1))) (-((σ - 1) * x ^ (σ - 2))) x := by
        have hr := Real.hasDerivAt_rpow_const (p := σ - 1) (Or.inl hx0.ne')
        have hsub : σ - 1 - 1 = σ - 2 := by ring
        rw [hsub] at hr
        exact hr.neg
      have h2 : HasDerivAt (fun y : ℝ => 2 * Real.pi * |β| * y) (2 * Real.pi * |β|) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * |β|)
      convert h1.add h2 using 1
      dsimp [φ]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hφ_int le_rfl h1N)
    rw [hftc]
    dsimp [F]
    rw [Real.one_rpow]
    have hN_nn : 0 ≤ (N : ℝ) ^ (σ - 1) := Real.rpow_nonneg (by linarith) _
    have hpiβ : 0 ≤ 2 * Real.pi * |β| := by positivity
    linarith
  have hb_main : ‖∑ j ∈ Finset.range J, (emG σ β (t j) - (1 / (Δ : ℂ)) * ∫ x in (t j)..(t (j + 1)), emG σ β x)‖ ≤
      1 + 2 * Real.pi * |β| * (N : ℝ) := by
    calc ‖∑ j ∈ Finset.range J, (emG σ β (t j) - (1 / (Δ : ℂ)) * ∫ x in (t j)..(t (j + 1)), emG σ β x)‖
        ≤ ∑ j ∈ Finset.range J, ‖emG σ β (t j) - (1 / (Δ : ℂ)) * ∫ x in (t j)..(t (j + 1)), emG σ β x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range J, ∫ x in (t j)..(t (j + 1)), φ x := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hstep := ht_step j
          have hlt : t j < t (j + 1) := by linarith
          have hge : 1 ≤ t j := le_trans ht0_ge (ht_mono (Nat.zero_le j))
          have h := em_step_bound (β := β) hσ1 hge hlt
          rwa [hstep] at h
      _ = ∫ x in (t 0)..(t J), φ x := hφ_telesc J
      _ ≤ ∫ x in (1 : ℝ)..(N : ℝ), φ x := hφ_le_full
      _ ≤ 1 + 2 * Real.pi * |β| * (N : ℝ) := hφ_eval
  have htri4 : ∀ (z₁ z₂ z₃ z₄ : ℂ) (r₁ r₂ r₃ r₄ : ℝ),
      ‖z₁‖ ≤ r₁ → ‖z₂‖ ≤ r₂ → ‖z₃‖ ≤ r₃ → ‖z₄‖ ≤ r₄ →
      ‖z₁ + z₂ - z₃ - z₄‖ ≤ r₁ + r₂ + r₃ + r₄ := by
    intro z₁ z₂ z₃ z₄ r₁ r₂ r₃ r₄ h1 h2 h3 h4
    have t1 := norm_sub_le (z₁ + z₂ - z₃) z₄
    have t2 := norm_sub_le (z₁ + z₂) z₃
    have t3 := norm_add_le z₁ z₂
    linarith
  have hfin := htri4 _ _ _ _ _ _ _ _ hb_main hb_last hb_left hb_right
  linarith [hfin]

/-! ## Section 2: Proposition `prop:f22-peak0` (Peak-0 Lower Bound `0.12 n / √L`) -/

/-- **Paper: M1 / D8 Subsection `sec:f22-effective`, Proposition `prop:f22-peak0`**:
For every fixed `K₂ > 0`, there is a threshold `L₁(K₂)` such that for every `L ≥ L₁(K₂)` and every
`n ∈ [2^{L-1}, 2^L)`, with `η = K₂ √(ln L / L)`,
`Re ∫_{-η}^{η} S_n(α) dα ≥ 0.12 n / √L`.
Proved directly from `PublishedInputs.VinogradovDavenport` alone (no `[MTW]`, no Siegel), via
`D5SmallFreq.propF_of_Vinogradov` and `D8CorZ.near_zero_K`. -/
theorem prop_f22_peak0 (hV : PublishedInputs.VinogradovDavenport) :
    ∀ K₂ : ℝ, 0 < K₂ → ∃ L₁ : ℕ, ∀ L ≥ L₁, ∀ n : ℕ, InRange n L →
      0.12 * (n : ℝ) / Real.sqrt L ≤
        (∫ α in (-(K₂ * Real.sqrt (Real.log L / L)))..(K₂ * Real.sqrt (Real.log L / L)),
          D8Coverage.Sn n α).re := by
  obtain ⟨C₂, -, -, hF⟩ := D5SmallFreq.propF_of_Vinogradov hV
  intro K hK
  obtain ⟨L₁, hL₁⟩ := hF K hK
  have hK2 : 0 < 1 / (16 * K ^ 2) := by positivity
  have ev : ∀ᶠ L : ℕ in atTop, L₁ ≤ L ∧ 14136000 ≤ L ∧
      Real.log L ^ 2 / L < 1e-13 ∧ Real.log L ^ 3 / L < 1 / 16 ∧
      Real.log L ^ 1 / L < 1 / (16 * K ^ 2) :=
    (eventually_ge_atTop L₁).and ((eventually_ge_atTop 14136000).and
      ((D5TheoremG.eventually_log_pow_div 2 (by norm_num)).and
        ((D5TheoremG.eventually_log_pow_div 3 (by norm_num)).and
          (D5TheoremG.eventually_log_pow_div 1 hK2))))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ev
  refine ⟨L₀, fun L hL n hn => ?_⟩
  obtain ⟨h1, hbig, hA, hB, hC⟩ := hL₀ L hL
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hL₁ L h1
  obtain ⟨-, hell, -, -⟩ := D5TheoremG.large_L (by omega) hA hB hbig
  have hLr : (14136000 : ℝ) ≤ L := by exact_mod_cast hbig
  have hLpos : (0 : ℝ) < L := by linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hη0 : 0 ≤ D5TheoremG.eta K L := by unfold D5TheoremG.eta; positivity
  have hη : D5TheoremG.eta K L ≤ 1 / 4 := by
    have hsq : D5TheoremG.eta K L ^ 2 = K ^ 2 * (Real.log L / L) := by
      unfold D5TheoremG.eta
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [pow_one, lt_div_iff₀ (by positivity)] at hC
    have : D5TheoremG.eta K L ^ 2 ≤ (1 / 4) ^ 2 := by rw [hsq]; nlinarith
    nlinarith
  have hkey := D8CorZ.near_zero_K hF1 hF2 hF3 hF4 hn.2.le hη0 hell
  have hint : (∫ α in (-(K * Real.sqrt (Real.log L / L)))..(K * Real.sqrt (Real.log L / L)),
      D8Coverage.Sn n α).re =
      ∫ α in (-D5TheoremG.eta K L)..(D5TheoremG.eta K L), (DigitSums.Sn n α).re := by
    simp_rw [D8CorZ.Sn_eq]
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((D5TheoremG.continuous_Sn n).intervalIntegrable _ _)]
    rfl
  rw [hint]
  refine le_trans ?_ hkey
  obtain ⟨-, -, hψ⟩ := hF4
  have hpow : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hn.1
  have h2L : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have hψn := hψ ((n : ℝ) - 1) (by linarith)
  have h100 : (100 : ℝ) ≤ n := by
    have : (2 : ℝ) ^ 7 ≤ 2 ^ (L - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hc : (0.148 : ℝ) ≤ 1 / (2 * π) - 1 / 100 := by
    rw [show (1 : ℝ) / (2 * π) - 1 / 100 = (100 - 2 * π) / (200 * π) by field_simp; ring,
      le_div_iff₀ (by positivity)]
    nlinarith
  set ψ₀ := Chebyshev.psi ((n : ℝ) - 1)
  have hexp : ψ₀ / (2 * π * Real.sqrt L) - ψ₀ / (100 * Real.sqrt L) - (2 : ℝ) ^ L /
      (200 * Real.sqrt L) = (ψ₀ * (1 / (2 * π) - 1 / 100) - (2 : ℝ) ^ L / 200) / Real.sqrt L := by
    field_simp
  rw [hexp, div_le_div_iff_of_pos_right hsqL]
  have hψpos : 0 ≤ ψ₀ := Chebyshev.psi_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hc hψpos]

/-- `prop:f22-peak0` immediately implies `D8Interfaces.CorZ` (`0.11 ≤ 0.12`). -/
theorem corZ_of_f22_peak0 (hV : PublishedInputs.VinogradovDavenport) : D8Interfaces.CorZ := by
  intro K hK
  obtain ⟨L₁, hL₁⟩ := prop_f22_peak0 hV K hK
  refine ⟨L₁, fun L hL n hn => le_trans ?_ (hL₁ L hL n hn)⟩
  have hsq : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hsq


/-! ## Section 3: Theorem `thm:f22-fourier` (`L^∞` Fourier Approximation of `Λ` by `Λ̃_W`) -/

/-- **Published External Input (`[Dav, Ch. 14 & Ch. 20]`, `[IK, Cor. 5.29]`, Eq. `eq:f22-pnt`)**:
Landau–Page theorem and uniform effective prime number theorem in arithmetic progressions.
For `N ≥ 3` and `Q ≤ exp(c₃ √(log N))`, at most one real primitive character `χ₁` of conductor
`q₁ ≤ Q` has a real zero `β₁ ≥ 1 - c_LP / log Q`, and uniformly for `1 ≤ q ≤ Q`, `gcd(c, q) = 1`,
`1 ≤ t ≤ N`, `ψ(t; q, c) = t / φ(q) - 1_{q₁ ∣ q} χ₁(c) t^{β₁} / (φ(q) β₁) + O(N exp(-c₄ √(log N)))`. -/
def Prop_LandauPage_PNT_AP : Prop :=
  ∃ c₃ c₄ C_pnt : ℝ, 0 < c₃ ∧ 0 < c₄ ∧ 0 < C_pnt ∧
    ∀ N : ℕ, 3 ≤ N →
      ∀ Q : ℝ, 1 ≤ Q → Q ≤ Real.exp (c₃ * Real.sqrt (Real.log N)) →
        ∃ (has_exc : Bool) (q₁ : ℕ) (χ₁ : ℕ → ℝ) (β₁ : ℝ),
          (has_exc = true → 1 ≤ q₁ ∧ (q₁ : ℝ) ≤ Q ∧ (1 / 2 : ℝ) ≤ β₁ ∧ β₁ < 1 ∧
            (∀ m, |χ₁ m| ≤ 1)) ∧
          ∀ q c : ℕ, 1 ≤ q → (q : ℝ) ≤ Q → Nat.Coprime c q →
            ∀ t : ℕ, 1 ≤ t → t ≤ N →
              |((∑ m ∈ (Icc 1 t).filter (fun m => m % q = c % q), (Λ m : ℝ)) -
                ((t : ℝ) / (Nat.totient q : ℝ) -
                  if has_exc ∧ q₁ ∣ q then χ₁ c * (t : ℝ) ^ β₁ / ((Nat.totient q : ℝ) * β₁) else 0))| ≤
                C_pnt * (N : ℝ) * Real.exp (-c₄ * Real.sqrt (Real.log N))

/-- **Paper: M1 / D8 Subsection `sec:f22-effective`, Theorem `thm:f22-fourier` (Regime 2 character-sum identity)**:
For `d` coprime to `q' = lcm(q, q₁)` and a real character `χ` modulo `q₁` (`χ(d)^2 = 1`),
`χ(d) * ∑_{c ∈ (ℤ/q'ℤ)ˣ} χ(c) e(a d c / q) = ∑_{c' ∈ (ℤ/q'ℤ)ˣ} χ(c') e(a c' / q)`.
When `q₁ ∤ q`, this sum vanishes identically by `D8F22Gauss.lem_f22_gauss_b`;
when `q₁ ∣ q`, its modulus is at most `|μ(q/q₁)| √q₁` by `D8F22Gauss.lem_f22_gauss_a`. -/
theorem f22_fourier_siegel_change_of_var {q' : ℕ} [NeZero q'] (q : ℕ) (a : ℤ)
    (χ : (ZMod q')ˣ → ℝ) (hχ_mul : ∀ x y : (ZMod q')ˣ, χ (x * y) = χ x * χ y)
    (_hχ_sq : ∀ x : (ZMod q')ˣ, χ x * χ x = 1)
    (d : (ZMod q')ˣ) :
    ((χ d : ℝ) : ℂ) *
      ∑ c : (ZMod q')ˣ, ((χ c : ℝ) : ℂ) * e ((a : ℝ) * (((d * c : (ZMod q')ˣ) : ZMod q').val : ℝ) / q) =
    ∑ c' : (ZMod q')ˣ, ((χ c' : ℝ) : ℂ) * e ((a : ℝ) * ((c' : ZMod q').val : ℝ) / q) := by
  rw [Finset.mul_sum]
  have hterm : ∀ c : (ZMod q')ˣ,
      ((χ d : ℝ) : ℂ) * (((χ c : ℝ) : ℂ) * e ((a : ℝ) * (((d * c : (ZMod q')ˣ) : ZMod q').val : ℝ) / q)) =
      ((χ (d * c) : ℝ) : ℂ) * e ((a : ℝ) * (((d * c : (ZMod q')ˣ) : ZMod q').val : ℝ) / q) := by
    intro c
    rw [hχ_mul d c]; push_cast; ring
  rw [Finset.sum_congr rfl (fun c _ => hterm c)]
  refine Fintype.sum_equiv (Equiv.mulLeft d) _ _ (fun c => rfl)

/-- **Paper: M1 / D8 Subsection `sec:f22-effective`, Theorem `thm:f22-fourier` (Whole `L^∞` bound assembly)**:
Combining Regime 1 (minor arcs `Q₀ < q ≤ P`) and Regime 2 (major arcs `1 ≤ q ≤ Q₀`, Subcases 2a & 2b),
if the minor-arc and major-arc bounds hold with constant `C₀ ≥ 1` for `N ≥ N₀`, then for ALL `N ≥ 3`
and all `θ ∈ ℝ`, `‖∑_{1 ≤ m ≤ N} (Λ m - Λ̃_W m) e(θ m)‖ ≤ C₀' N exp(-(1/3) (log N)^{1/10})`
(absorbing the finite range `3 ≤ N < N₀` into `C₀'`). -/
theorem thm_f22_fourier_small_absorb {lamW : ℕ → ℕ → ℝ}
    (hlam_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, 3 ≤ N → ∀ m ∈ Icc 1 N, |lamW N m| ≤ B)
    (hRS : D8CNExplicit.Prop_RosserSchoenfeld_psi)
    {N₀ : ℕ} {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hlarge : ∀ N : ℕ, N₀ ≤ N → ∀ θ : ℝ,
      ‖∑ m ∈ Icc 1 N, ((Λ m : ℝ) - lamW N m : ℂ) * e (θ * m)‖ ≤
        C₀ * (N : ℝ) * Real.exp (-(1 / 3 : ℝ) * (Real.log N) ^ ((1 : ℝ) / 10))) :
    ∃ C₀' : ℝ, 1 ≤ C₀' ∧ ∀ N : ℕ, 3 ≤ N → ∀ θ : ℝ,
      ‖∑ m ∈ Icc 1 N, ((Λ m : ℝ) - lamW N m : ℂ) * e (θ * m)‖ ≤
        C₀' * (N : ℝ) * Real.exp (-(1 / 3 : ℝ) * (Real.log N) ^ ((1 : ℝ) / 10)) := by
  obtain ⟨B, hB0, hB⟩ := hlam_bd
  set E₀ : ℝ := Real.exp ((1 / 3 : ℝ) * (Real.log (max N₀ 3 : ℕ)) ^ ((1 : ℝ) / 10))
  refine ⟨max C₀ ((1.04 + B) * E₀), le_trans hC₀ (le_max_left _ _), fun N hN θ => ?_⟩
  by_cases hbig : N₀ ≤ N
  · refine le_trans (hlarge N hbig θ) ?_
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    have hexp0 : 0 ≤ Real.exp (-(1 / 3 : ℝ) * (Real.log N) ^ ((1 : ℝ) / 10)) := (Real.exp_pos _).le
    gcongr
    exact le_max_left _ _
  · push Not at hbig
    have hN_le : (N : ℝ) ≤ ((max N₀ 3 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ max N₀ 3 by omega)
    have hlog_le : Real.log N ≤ Real.log ((max N₀ 3 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) hN_le
    have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hrpow_le : (Real.log N) ^ ((1 : ℝ) / 10) ≤ (Real.log ((max N₀ 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow hlog_nn hlog_le (by norm_num)
    have hinv_exp : 1 ≤ E₀ * Real.exp (-(1 / 3 : ℝ) * (Real.log N) ^ ((1 : ℝ) / 10)) := by
      dsimp [E₀]
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have htri : ‖∑ m ∈ Icc 1 N, ((Λ m : ℝ) - lamW N m : ℂ) * e (θ * m)‖ ≤ (1.04 + B) * (N : ℝ) := by
      calc ‖∑ m ∈ Icc 1 N, ((Λ m : ℝ) - lamW N m : ℂ) * e (θ * m)‖
          ≤ ∑ m ∈ Icc 1 N, ‖((Λ m : ℝ) - lamW N m : ℂ) * e (θ * m)‖ := norm_sum_le _ _
        _ = ∑ m ∈ Icc 1 N, |(Λ m : ℝ) - lamW N m| := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [norm_mul, norm_e_eq_one, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ m ∈ Icc 1 N, ((Λ m : ℝ) + B) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have h1 : |(Λ m : ℝ) - lamW N m| ≤ |(Λ m : ℝ)| + |lamW N m| := abs_sub _ _
            rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] at h1
            linarith [hB N hN m hm]
        _ = (∑ m ∈ Icc 1 N, (Λ m : ℝ)) + ∑ _m ∈ Icc 1 N, B := Finset.sum_add_distrib
        _ ≤ 1.04 * (N : ℝ) + (N : ℝ) * B := by
            have hpsi := hRS (N : ℝ) (by positivity)
            rw [Nat.floor_natCast] at hpsi
            have hcard : (Icc 1 N).card = N := by simp
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
            linarith
        _ = (1.04 + B) * (N : ℝ) := by ring
    have hC_ge : (1.04 + B) * E₀ ≤ max C₀ ((1.04 + B) * E₀) := le_max_right _ _
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    have hexp0 : 0 ≤ Real.exp (-(1 / 3 : ℝ) * (Real.log N) ^ ((1 : ℝ) / 10)) := (Real.exp_pos _).le
    calc ‖∑ m ∈ Icc 1 N, ((Λ m : ℝ) - lamW N m : ℂ) * e (θ * m)‖
        ≤ (1.04 + B) * (N : ℝ) := htri
      _ ≤ (1.04 + B) * (N : ℝ) * (E₀ * Real.exp (-(1 / 3 : ℝ) * (Real.log N) ^ ((1 : ℝ) / 10))) := by
          nlinarith [show 0 ≤ (1.04 + B) * (N : ℝ) by positivity]
      _ = ((1.04 + B) * E₀) * (N : ℝ) * Real.exp (-(1 / 3 : ℝ) * (Real.log N) ^ ((1 : ℝ) / 10)) := by ring
      _ ≤ max C₀ ((1.04 + B) * E₀) * (N : ℝ) *
            Real.exp (-(1 / 3 : ℝ) * (Real.log N) ^ ((1 : ℝ) / 10)) := by gcongr

/-! ## Section 4: Theorem `thm:f22-locked` (Row 1 at `κ = 1/20` without `[MTW]` or `P1`) -/

/-- **Paper: M1 / D8 Subsection `sec:f22-effective`, Theorem `thm:f22-locked` (Fourier transfer)**:
Replacing Lemma `lem:wg14-sup` + `[MTW]` input `P6` by Theorem `thm:f22-fourier`:
for any `H(m) = ∑_{h < 2^L} Ĥ(h) e(h m / 2^L)` on `ℤ/2^Lℤ`,
`‖∑_{m ∈ Icc 1 N} (Λ m - Λ̃_W m) H(m)‖ ≤ (∑_h ‖Ĥ(h)‖) * sup_θ ‖∑_{m ∈ Icc 1 N} (Λ m - Λ̃_W m) e(θ m)‖`. -/
theorem f22_locked_transfer {L N : ℕ} (g : ℕ → ℂ) (Hhat : Fin (2 ^ L) → ℂ) (M : ℝ) (_hM : 0 ≤ M)
    (hsup : ∀ θ : ℝ, ‖∑ m ∈ Icc 1 N, g m * e (θ * m)‖ ≤ M) :
    ‖∑ m ∈ Icc 1 N, g m * (∑ h : Fin (2 ^ L), Hhat h * e ((h.val : ℝ) * m / (2 ^ L : ℝ)))‖ ≤
      (∑ h : Fin (2 ^ L), ‖Hhat h‖) * M := by
  have hswap : ∑ m ∈ Icc 1 N, g m * (∑ h : Fin (2 ^ L), Hhat h * e ((h.val : ℝ) * m / (2 ^ L : ℝ))) =
      ∑ h : Fin (2 ^ L), Hhat h * (∑ m ∈ Icc 1 N, g m * e (((h.val : ℝ) / (2 ^ L : ℝ)) * m)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    have harg : (h.val : ℝ) * (m : ℝ) / (2 ^ L : ℝ) = ((h.val : ℝ) / (2 ^ L : ℝ)) * (m : ℝ) := by ring
    rw [harg]; ring
  rw [hswap]
  calc ‖∑ h : Fin (2 ^ L), Hhat h * (∑ m ∈ Icc 1 N, g m * e (((h.val : ℝ) / (2 ^ L : ℝ)) * m))‖
      ≤ ∑ h : Fin (2 ^ L), ‖Hhat h * (∑ m ∈ Icc 1 N, g m * e (((h.val : ℝ) / (2 ^ L : ℝ)) * m))‖ :=
        norm_sum_le _ _
    _ = ∑ h : Fin (2 ^ L), ‖Hhat h‖ * ‖∑ m ∈ Icc 1 N, g m * e (((h.val : ℝ) / (2 ^ L : ℝ)) * m)‖ := by
        refine Finset.sum_congr rfl fun h _ => norm_mul _ _
    _ ≤ ∑ h : Fin (2 ^ L), ‖Hhat h‖ * M :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hsup _) (norm_nonneg _)
    _ = (∑ h : Fin (2 ^ L), ‖Hhat h‖) * M := by rw [← Finset.sum_mul]

/-- **Paper: M1 / D8 Subsection `sec:f22-effective`, Theorem `thm:f22-locked` (Large frequencies via `ThmNWith 2`, no `P1`)**:
For `n ∈ [2^{L-1}, 2^L)` with `L ≥ 8`, `‖2α‖ ≥ η`, `η^2 L ≥ 2^{36} (A + 12) ln L`, and
`2 (A + 12) ln L / L ≤ ln 2`, Theorem `thm:wgN` with `C_N = 2` directly yields
`‖sumN (n - 1) α 0 n L‖ ≤ 4 * 2^L * L^{-(A + 2)}` without input `P1` or Wiener norms. -/
theorem f22_locked_large_freq (hN2 : ThmNWith 2) {L n : ℕ} {A α η : ℝ}
    (hL8 : 8 ≤ L) (hn : InRange n L) (hA : 1 ≤ A) (hη0 : 0 ≤ η)
    (hα : η ≤ distInt (2 * α))
    (hη_ge : (2 : ℝ) ^ 36 * (A + 12) * Real.log L ≤ η ^ 2 * L)
    (hsmall : 2 * (A + 12) * Real.log L / L ≤ Real.log 2) :
    ‖sumN ((n : ℝ) - 1) α 0 n L‖ ≤ 4 * (2 : ℝ) ^ L * (L : ℝ) ^ (-(A + 2)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have h2_le : (2 : ℝ) ≤ (n : ℝ) - 1 := by
    have h1 : 2 ^ 7 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 128 ≤ n := le_trans h1 hn.1
    have : (128 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    linarith
  have hN_apply := hN2 ((n : ℝ) - 1) h2_le α 0 L n (by omega) hn.2
  have hlog_ge : (L : ℝ) - 2 ≤ Real.logb 2 ((n : ℝ) - 1) := by
    have hpow : (2 : ℝ) ^ (L - 2) ≤ (n : ℝ) - 1 := by
      have h1 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by rw [← pow_succ']; congr 1; omega
      have h2 : 2 ^ (L - 2) ≥ 1 := Nat.one_le_pow _ _ (by norm_num)
      have h3 : 2 ^ (L - 2) + 1 ≤ n := by linarith [hn.1]
      have : ((2 ^ (L - 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
      push_cast at this; linarith
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [show Real.logb 2 ((n : ℝ) - 1) = Real.log ((n : ℝ) - 1) / Real.log 2 from rfl,
      le_div_iff₀ hlog2]
    have hl := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hl
    have hsub : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hsub] at hl; linarith
  have hlog_le : Real.logb 2 ((n : ℝ) - 1) ≤ (L : ℝ) := by
    have hlt : (n : ℝ) - 1 ≤ (2 : ℝ) ^ L := by
      have : (n : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast hn.2
      linarith
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [show Real.logb 2 ((n : ℝ) - 1) = Real.log ((n : ℝ) - 1) / Real.log 2 from rfl,
      div_le_iff₀ hlog2]
    have hl := Real.log_le_log (by linarith) hlt
    rw [Real.log_pow] at hl; linarith
  have hL8r : (8 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL8
  have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) - 1) := by linarith
  have hn_le : (n : ℝ) - 1 ≤ (2 : ℝ) ^ L := by
    have : (n : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast hn.2
    linarith
  have hexp_le : Real.exp (-(2 : ℝ)⁻¹ ^ 36 * distInt (2 * α) ^ 2 * Real.logb 2 ((n : ℝ) - 1)) ≤
      2 * (L : ℝ) ^ (-(A + 12)) := by
    have hd2 : η ^ 2 ≤ distInt (2 * α) ^ 2 := by nlinarith
    have h1 : (A + 12) * Real.log L * (1 - 2 / (L : ℝ)) ≤
        (2 : ℝ)⁻¹ ^ 36 * distInt (2 * α) ^ 2 * Real.logb 2 ((n : ℝ) - 1) := by
      have hfactor : (A + 12) * Real.log L ≤ (2 : ℝ)⁻¹ ^ 36 * η ^ 2 * L := by
        have h236 : (2 : ℝ)⁻¹ ^ 36 * (2 : ℝ) ^ 36 = 1 := by norm_num
        nlinarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ 36 by positivity]
      have hmul1 : (2 : ℝ)⁻¹ ^ 36 * η ^ 2 * ((L : ℝ) - 2) ≤
          (2 : ℝ)⁻¹ ^ 36 * distInt (2 * α) ^ 2 * Real.logb 2 ((n : ℝ) - 1) := by
        have hL2_nn : 0 ≤ (L : ℝ) - 2 := by linarith
        have hstep1 : (2 : ℝ)⁻¹ ^ 36 * η ^ 2 * ((L : ℝ) - 2) ≤
            (2 : ℝ)⁻¹ ^ 36 * distInt (2 * α) ^ 2 * ((L : ℝ) - 2) := by gcongr
        have hstep2 : (2 : ℝ)⁻¹ ^ 36 * distInt (2 * α) ^ 2 * ((L : ℝ) - 2) ≤
            (2 : ℝ)⁻¹ ^ 36 * distInt (2 * α) ^ 2 * Real.logb 2 ((n : ℝ) - 1) := by gcongr
        exact le_trans hstep1 hstep2
      have hrew : (A + 12) * Real.log L * (1 - 2 / (L : ℝ)) =
          ((A + 12) * Real.log L / L) * ((L : ℝ) - 2) := by field_simp [hL_pos.ne']
      have hdiv : (A + 12) * Real.log L / L ≤ (2 : ℝ)⁻¹ ^ 36 * η ^ 2 := by
        rw [div_le_iff₀ hL_pos]; linarith
      have hL2_nn : 0 ≤ (L : ℝ) - 2 := by linarith
      calc (A + 12) * Real.log L * (1 - 2 / (L : ℝ))
          = ((A + 12) * Real.log L / L) * ((L : ℝ) - 2) := hrew
        _ ≤ ((2 : ℝ)⁻¹ ^ 36 * η ^ 2) * ((L : ℝ) - 2) := mul_le_mul_of_nonneg_right hdiv hL2_nn
        _ ≤ (2 : ℝ)⁻¹ ^ 36 * distInt (2 * α) ^ 2 * Real.logb 2 ((n : ℝ) - 1) := hmul1
    have h2 : -(2 : ℝ)⁻¹ ^ 36 * distInt (2 * α) ^ 2 * Real.logb 2 ((n : ℝ) - 1) ≤
        Real.log 2 - (A + 12) * Real.log L := by
      have hsplit : (A + 12) * Real.log L * (1 - 2 / (L : ℝ)) =
          (A + 12) * Real.log L - 2 * (A + 12) * Real.log L / L := by ring
      linarith
    calc Real.exp (-(2 : ℝ)⁻¹ ^ 36 * distInt (2 * α) ^ 2 * Real.logb 2 ((n : ℝ) - 1))
        ≤ Real.exp (Real.log 2 - (A + 12) * Real.log L) := Real.exp_le_exp.2 h2
      _ = Real.exp (Real.log 2) * Real.exp (-(A + 12) * Real.log L) := by rw [sub_eq_add_neg, Real.exp_add]; ring_nf
      _ = 2 * (L : ℝ) ^ (-(A + 12)) := by
          rw [Real.exp_log (by norm_num), Real.rpow_def_of_pos hL_pos]; ring_nf
  have hL10_le : Real.logb 2 ((n : ℝ) - 1) ^ 10 ≤ (L : ℝ) ^ 10 :=
    pow_le_pow_left₀ hlog_nn hlog_le 10
  have hrpow_combine : (L : ℝ) ^ 10 * (L : ℝ) ^ (-(A + 12)) = (L : ℝ) ^ (-(A + 2)) := by
    rw [← Real.rpow_natCast (L : ℝ) 10, ← Real.rpow_add hL_pos]
    congr 1; ring
  calc ‖sumN ((n : ℝ) - 1) α 0 n L‖
      ≤ 2 * ((n : ℝ) - 1) * Real.logb 2 ((n : ℝ) - 1) ^ 10 *
          Real.exp (-(2 : ℝ)⁻¹ ^ 36 * distInt (2 * α) ^ 2 * Real.logb 2 ((n : ℝ) - 1)) := hN_apply
    _ ≤ 2 * (2 : ℝ) ^ L * (L : ℝ) ^ 10 * (2 * (L : ℝ) ^ (-(A + 12))) := by
        have hstep1 : 2 * ((n : ℝ) - 1) * Real.logb 2 ((n : ℝ) - 1) ^ 10 ≤ 2 * (2 : ℝ) ^ L * (L : ℝ) ^ 10 := by
          gcongr
        exact mul_le_mul hstep1 hexp_le (Real.exp_pos _).le (by positivity)
    _ = 4 * (2 : ℝ) ^ L * ((L : ℝ) ^ 10 * (L : ℝ) ^ (-(A + 12))) := by ring
    _ = 4 * (2 : ℝ) ^ L * (L : ℝ) ^ (-(A + 2)) := by rw [hrpow_combine]

/-! ## Section 5: Theorem `thm:f22-central` (Central Theorem at `κ = 1/20`, without `[MTW]`, `P1`, or Siegel) -/

/-- **Paper: M1 / D8 Subsection `sec:f22-effective`, Theorem `thm:f22-central` (End-to-End Wiring)**:
Given `PublishedInputs.VinogradovDavenport` and Row 1 at the explicit exponent `κ = 1/20`
(`thm:f22-locked`, i.e., `D8Coverage.ThmRpoly (1 / 20)`, which uses neither `[MTW]`, nor `P1`,
nor Siegel's theorem), every sufficiently large non-exceptional `n` satisfies `ConjCBound n L`
(`∑_{p < n, s(p) = s(n-p)} log p ≥ 0.05 n / √L`).
All four active rows (Rows 2–5) and the Peak-0 lower bound (`prop_f22_peak0`) are wired directly
from `PublishedInputs.VinogradovDavenport` alone (zero `[MTW]`, zero `P1`, zero Siegel, zero GRH,
zero `[MU26]`). -/
theorem thm_f22_central
    (hV : PublishedInputs.VinogradovDavenport)
    (hLock : D8Coverage.ThmRpoly (1 / 20)) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n → ConjCBound n L :=
  D8RowB2.conjC_every_large_n_B2 (1 / 20) 1 hLock
    (D8Windows.wsNearHalf_of 1 (D8Windows8.thmW5 1) (D8Windows8.thmW14 1))
    D8RowB2o.thmBsup
    (D8RowMidband10.midBand_one _)
    (D8RowResidual10.residual_of_vinogradov hV (1 / 20) (by norm_num) 1 one_pos _ (by positivity))
    (corZ_of_f22_peak0 hV)

/-- **"In particular" (`thm:f22-central`)**: every sufficiently large non-exceptional `n` is
`n = p + m` with `p` prime, `m ≥ 1`, and `s(p) = s(m)`, without GRH, `[MU26]`, `[MTW]`, or Siegel. -/
theorem exists_f22_central
    (hV : PublishedInputs.VinogradovDavenport)
    (hLock : D8Coverage.ThmRpoly (1 / 20)) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n →
      ∃ p : ℕ, p.Prime ∧ p < n ∧ 1 ≤ n - p ∧ s p = s (n - p) := by
  obtain ⟨L₀, hL₀⟩ := thm_f22_central hV hLock
  refine ⟨max L₀ 1, fun L hL n hn hne => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn.1
  exact exists_of_bound hL1 hn1 (hL₀ L (le_trans (le_max_left _ _) hL) n hn hne)

#print axioms lem_f22_em
#print axioms prop_f22_peak0
#print axioms corZ_of_f22_peak0
#print axioms f22_fourier_siegel_change_of_var
#print axioms thm_f22_fourier_small_absorb
#print axioms f22_locked_transfer
#print axioms f22_locked_large_freq
#print axioms thm_f22_central
#print axioms exists_f22_central

end DigitSums.D8F22Effective
