import DigitSums.H1.SH.MellinGChain

/-!
# Tail of the Mellin transform of `w_I(x) R(c log x)` (Q13191, R2, step 3)

For a real `C^∞` function `R` with `|R^{(j)}| ≤ P Λ^j` (`j ≤ n`), the amplitude
`u(x) = w_I(x) R(c log x)` is `Good` at the scale `Δ'^{-1} = Δ_w^{-1} + (1+|c|Λ)/N`, so `n`
integrations by parts (`TailHyp.ibp_iter`, `β = 0`) give `|ũ(t)| ≤ C_n P (N q/|t|)^n`.
-/
open MeasureTheory Complex Set Filter Topology
open scoped ContDiff

noncomputable section
namespace DigitSums.H1.SH.MellinG
open DigitSums.H1.SH

lemma contDiff_amp {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ) {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R) (c : ℝ)
    {Δw L U' : ℝ} (hΔw : 0 < Δw) (hL : 0 < L) :
    ContDiff ℝ ∞ (fun x => wI ϱ Δw L U' x * R (c * Real.log x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x
  · exact ((wI_contDiff hϱ Δw L U').contDiffAt).mul
      (hR.contDiffAt.comp x (contDiffAt_const.mul (Real.contDiffAt_log.mpr hx.ne')))
  · have hxl : x < L := by linarith
    have hev : (fun y => wI ϱ Δw L U' y * R (c * Real.log y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hxl] with y hy
      rw [wI_eq_zero hϱ hΔw (Or.inl (le_of_lt hy)), zero_mul]
    exact (contDiffAt_const).congr_of_eventuallyEq hev

lemma good_amp {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ) (n : ℕ) :
    ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ (R : ℝ → ℝ), ContDiff ℝ ∞ R → ∀ (c Λ P : ℝ), 0 ≤ P → 0 ≤ Λ →
      (∀ j ≤ n, ∀ y, |iteratedDeriv j R y| ≤ P * Λ ^ j) →
      ∀ (N L U' Δw : ℝ), 0 < N → N ≤ L → L ≤ U' → 0 < Δw →
        Good L U' (Δw⁻¹ + (1 + |c| * Λ) / N)⁻¹ n (2 ^ n * B0 * ((n.factorial : ℝ) * P))
          (fun x => wI ϱ Δw L U' x * R (c * Real.log x)) := by
  obtain ⟨B0, hB0, hB⟩ := wI_iteratedDeriv_bound hϱ n
  refine ⟨B0, hB0, fun R hR c Λ P hP hΛ hRb N L U' Δw hN hNL hLU hΔw => ?_⟩
  have hL : 0 < L := by linarith
  set K : ℝ := 1 + |c| * Λ with hK
  have hK1 : 1 ≤ K := by have := mul_nonneg (abs_nonneg c) hΛ; linarith
  set q : ℝ := Δw⁻¹ + K / N with hq
  have hq0 : 0 < q := by positivity
  have hqe : (q⁻¹)⁻¹ = q := inv_inv q
  refine ⟨contDiff_amp hϱ hR c hΔw hL, fun x hx => ?_, fun i hi x hx => ?_⟩
  · show wI ϱ Δw L U' x * R (c * Real.log x) = 0
    rw [wI_eq_zero hϱ hΔw hx, zero_mul]
  · rw [hqe]
    have hx0 : 0 < x := lt_of_lt_of_le hL hx.1
    have hxN : N ≤ x := hNL.trans hx.1
    have hS : IsOpen (Ioi (0:ℝ)) := isOpen_Ioi
    have hf : ContDiffOn ℝ ∞ (wI ϱ Δw L U') (Ioi 0) := (wI_contDiff hϱ Δw L U').contDiffOn
    have hg : ContDiffOn ℝ ∞ (fun x => R (c * Real.log x)) (Ioi 0) := by
      intro y hy
      exact (hR.contDiffAt.comp y (contDiffAt_const.mul
        (Real.contDiffAt_log.mpr (ne_of_gt hy)))).contDiffWithinAt
    have hKN : 0 ≤ K / N := by positivity
    have hA : ∀ j ≤ i, |iteratedDeriv j (wI ϱ Δw L U' ) x| ≤ B0 * q ^ j := by
      intro j hj
      refine (hB Δw hΔw L U' j (hj.trans hi) x).trans ?_
      gcongr
      rw [hq]; linarith
    have hGb : ∀ j ≤ i, |iteratedDeriv j (fun x => R (c * Real.log x)) x| ≤
        ((i.factorial : ℝ) * P) * q ^ j := by
      intro j hj
      obtain ⟨a, ha, _, hform⟩ := iteratedDeriv_comp_log hR c j
      rw [hform x hx0]
      have hx1 : x⁻¹ ≤ N⁻¹ := inv_anti₀ hN hxN
      have hterm : ∀ m ∈ Finset.range (j + 1),
          |a m * (c ^ m * iteratedDeriv m R (c * Real.log x))| ≤ |a m| * (P * K ^ j) := by
        intro m hm
        have hm' : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [abs_mul, abs_mul, abs_pow]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |c| ^ m * |iteratedDeriv m R (c * Real.log x)|
            ≤ |c| ^ m * (P * Λ ^ m) := by
              gcongr; exact hRb m (hm'.trans (hj.trans hi)) _
          _ = P * (|c| * Λ) ^ m := by rw [mul_pow]; ring
          _ ≤ P * K ^ j := by
              gcongr
              calc (|c| * Λ) ^ m ≤ K ^ m := by gcongr; linarith
                _ ≤ K ^ j := pow_le_pow_right₀ hK1 hm'
      have hsum : |∑ m ∈ Finset.range (j + 1), a m * (c ^ m * iteratedDeriv m R (c * Real.log x))|
          ≤ (j.factorial : ℝ) * (P * K ^ j) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
        rw [← Finset.sum_mul]
        gcongr
      rw [abs_mul, abs_pow, abs_inv, abs_of_pos hx0]
      have hjf : (j.factorial : ℝ) ≤ i.factorial := by exact_mod_cast Nat.factorial_le hj
      calc x⁻¹ ^ j * |∑ m ∈ Finset.range (j + 1), a m * (c ^ m * iteratedDeriv m R (c * Real.log x))|
          ≤ N⁻¹ ^ j * ((j.factorial : ℝ) * (P * K ^ j)) :=
            mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hx0.le) hx1 j) hsum (abs_nonneg _)
              (by positivity)
        _ = (j.factorial : ℝ) * P * (K / N) ^ j := by rw [div_eq_mul_inv, mul_pow]; ring
        _ ≤ (i.factorial : ℝ) * P * q ^ j := by
            have : K / N ≤ q := by rw [hq]; linarith [inv_nonneg.mpr hΔw.le]
            gcongr
    have := abs_iteratedDeriv_mul_le_geom hS hf hg hx0 i (A := B0) (B := (i.factorial : ℝ) * P)
      (q := q) hq0.le hA hGb
    refine this.trans ?_
    have hi2 : (2:ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
    have hif : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
    have hqp : 0 ≤ q ^ i := by positivity
    calc 2 ^ i * B0 * (↑i.factorial * P) * q ^ i ≤ 2 ^ n * B0 * (↑n.factorial * P) * q ^ i := by
          gcongr
      _ = _ := by ring


/-- Tail bound after `k` integrations by parts for the real amplitude `w_I(x) R(c log x)`. -/
theorem tail_amp {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ) (k : ℕ) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ (R : ℝ → ℝ), ContDiff ℝ ∞ R → ∀ (c Λ P : ℝ), 0 ≤ P → 0 ≤ Λ →
      (∀ j ≤ k, ∀ y, |iteratedDeriv j R y| ≤ P * Λ ^ j) →
      ∀ (N L U' Δw t : ℝ), 1 ≤ N → N ≤ L → L ≤ U' → U' ≤ 2 * N → 0 < Δw → 1 ≤ |t| →
        ‖∫ x in L..U', ((wI ϱ Δw L U' x * R (c * Real.log x) / x : ℝ) : ℂ) *
            Complex.exp (I * (ph 0 t x : ℂ))‖ ≤
          Ck * P * (N * (Δw⁻¹ + (1 + |c| * Λ) / N) / |t|) ^ k := by
  obtain ⟨B0, hB0, hgood⟩ := good_amp hϱ k
  refine ⟨cst 0 k * (2 ^ k * B0 * (k.factorial : ℝ)),
    by have := cst_pos 0 k; positivity, ?_⟩
  intro R hR c Λ P hP hΛ hRb N L U' Δw t hN1 hNL hLU hU hΔw ht1
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < |t| := by linarith
  set K : ℝ := 1 + |c| * Λ with hK
  have hK1 : 1 ≤ K := by have := mul_nonneg (abs_nonneg c) hΛ; linarith
  set q : ℝ := Δw⁻¹ + K / N with hq
  have hq0 : 0 < q := by positivity
  set Δ' : ℝ := q⁻¹ with hΔ'
  have hΔ'0 : 0 < Δ' := inv_pos.mpr hq0
  have hΔ'N : Δ' ≤ N := by
    rw [hΔ']
    have : 1 / N ≤ q := by
      rw [hq]; have : 1 / N ≤ K / N := by gcongr
      linarith [inv_nonneg.mpr hΔw.le]
    calc q⁻¹ ≤ (1 / N)⁻¹ := by
          apply inv_anti₀ (by positivity) this
      _ = N := by simp
  have H : TailHyp N L U' Δ' 0 t :=
    ⟨hN1, hNL, hLU, hU, hΔ'0, hΔ'N, ht1, by simp⟩
  have hg := hgood R hR c Λ P hP hΛ hRb N L U' Δw hN0 hNL hLU hΔw
  set u : ℝ → ℝ := fun x => wI ϱ Δw L U' x * R (c * Real.log x) with hu
  have hs := hg.1
  have h0 := hg.2.1
  have hg' : Good L U' Δ' (0 + k) (2 ^ k * B0 * ((k.factorial : ℝ) * P)) u := by
    simpa [hΔ', hq, hK] using hg
  obtain ⟨_, _, hb⟩ := H.good_iter k 0 _ u hg'
  set Q := N / (|t| * Δ') with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set Bk := cst 0 k * Q ^ k * (2 ^ k * B0 * ((k.factorial : ℝ) * P)) with hBk
  have hBk0 : 0 ≤ Bk := by have := cst_pos 0 k; positivity
  rw [show (fun x => ((wI ϱ Δw L U' x * R (c * Real.log x) / x : ℝ) : ℂ) *
        Complex.exp (I * (ph 0 t x : ℂ))) =
      fun x => ((u x / x : ℝ) : ℂ) * Complex.exp (I * (ph 0 t x : ℂ)) from rfl]
  rw [H.ibp_iter k u hs h0, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  calc ‖∫ x in L..U', ((((Dop 0 t)^[k] u) x / x : ℝ) : ℂ) * Complex.exp (I * (ph 0 t x : ℂ))‖
      ≤ ∫ _ in L..U', Bk / L := by
        refine intervalIntegral.norm_integral_le_of_norm_le hLU
          (Filter.Eventually.of_forall fun x hx => ?_) intervalIntegrable_const
        have hx0 : 0 < x := lt_trans hL0 hx.1
        have hbx := hb 0 le_rfl x ⟨hx.1.le, hx.2⟩
        rw [iteratedDeriv_zero, pow_zero, mul_one] at hbx
        rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_div, abs_of_pos hx0]
        calc |(Dop 0 t)^[k] u x| / x ≤ Bk / x := by gcongr
          _ ≤ Bk / L := by gcongr; exact hx.1.le
    _ = (U' - L) / L * Bk := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ 1 * Bk := by
        gcongr
        rw [div_le_one hL0]; linarith
    _ = cst 0 k * (2 ^ k * B0 * (k.factorial : ℝ)) * P * (N * q / |t|) ^ k := by
        rw [one_mul, hBk, hQ, hΔ']
        rw [show N / (|t| * q⁻¹) = N * q / |t| by field_simp]
        ring

end DigitSums.H1.SH.MellinG
