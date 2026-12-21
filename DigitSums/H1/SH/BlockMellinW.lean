import DigitSums.H1.SH.CoreLamTypeII

/-!
# Weighted block Mellin bound (Step 3, Type II)

`block_mellin_w`: as `CoreLam.block_mellin`, but the sup bound `C1` of the transform on `[-T1, T1]`
is replaced by a continuous weight `φ(t) ≥ ‖F̃(t)‖`.  For the smoothed top-digit weight `G_Δ(log_b x)`
one has `‖F̃(t)‖ ≪ J/|t|` for `J < |t| < Δ^{-1}`; with `φ(t) = C1 min(1, J/|t|)` the dyadic large-sieve
cost `(J/T)(M + s R² T)` is `JM/T + J s R²`, independent of `T` (see RESIDUAL.md v3).
-/
open Finset MeasureTheory Complex
noncomputable section
namespace DigitSums.H1.SH
open CoreLam
namespace CoreLam

theorem block_mellin_w (F Ft : ℝ → ℂ) (hFt : Integrable Ft) (hFtc : Continuous Ft)
    (hinv : ∀ x : ℝ, 0 < x → F x = (1 / (2 * Real.pi)) * ∫ t : ℝ, Ft t * (x : ℂ) ^ (-((t : ℂ) * I)))
    (φ : ℝ → ℝ) (hφc : Continuous φ) (C2 T1 : ℝ) (hT1 : 0 ≤ T1) (hC2n : 0 ≤ C2) (hC1 : ∀ t, ‖Ft t‖ ≤ φ t)
    (hC2 : ∀ t, T1 ≤ |t| → ‖Ft t‖ ≤ C2 * (1 + |t|) ^ (-(2 : ℝ)))
    (S1 S2 : Finset ℕ) (hS1 : ∀ m ∈ S1, 1 ≤ m) (hS2 : ∀ k ∈ S2, 1 ≤ k) (u v : ℕ → ℂ) :
    ‖∑ m ∈ S1, ∑ k ∈ S2, u m * v k * F ((m * k : ℕ) : ℝ)‖
      ≤ (1 / (2 * Real.pi)) * ((∫ t in (-T1)..T1, φ t *
            (‖∑ m ∈ S1, u m * (m : ℂ) ^ (-((t : ℂ) * I))‖ *
              ‖∑ k ∈ S2, v k * (k : ℂ) ^ (-((t : ℂ) * I))‖))
          + C2 * I2 * ((∑ m ∈ S1, ‖u m‖) * ∑ k ∈ S2, ‖v k‖)) := by
  set A : ℝ → ℂ := fun t => ∑ m ∈ S1, u m * (m : ℂ) ^ (-((t : ℂ) * I)) with hA
  set B : ℝ → ℂ := fun t => ∑ k ∈ S2, v k * (k : ℂ) ^ (-((t : ℂ) * I)) with hB
  have hAc : Continuous A := continuous_dirSum S1 hS1 u
  have hBc : Continuous B := continuous_dirSum S2 hS2 v
  -- integrability of each term
  have hint : ∀ n : ℕ, 1 ≤ n → ∀ c : ℂ,
      Integrable (fun t : ℝ => c * (Ft t * (n : ℂ) ^ (-((t : ℂ) * I)))) := by
    intro n hn c
    refine (hFt.norm.const_mul ‖c‖).mono'
      ((continuous_const.mul (hFtc.mul (continuous_natCast_cpow hn))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_mul, norm_natCast_cpow_neg_tI hn, mul_one]
  -- the identity
  have hid : ∑ m ∈ S1, ∑ k ∈ S2, u m * v k * F ((m * k : ℕ) : ℝ)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, Ft t * (A t * B t) := by
    have hAB : ∀ t, Ft t * (A t * B t) = ∑ m ∈ S1, ∑ k ∈ S2,
        u m * v k * (Ft t * ((m * k : ℕ) : ℂ) ^ (-((t : ℂ) * I))) := by
      intro t
      simp only [hA, hB]
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.cast_mul, Complex.natCast_mul_cpow]
      ring
    simp_rw [hAB]
    rw [integral_finsetSum _ fun m hm => integrable_finsetSum _ fun k hk =>
      hint (m * k) (Nat.mul_le_mul (hS1 m hm) (hS2 k hk)) _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finsetSum _ fun k hk =>
      hint (m * k) (Nat.mul_le_mul (hS1 m hm) (hS2 k hk)) _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hpos : (0 : ℝ) < ((m * k : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul (hS1 m hm) (hS2 k hk)
    rw [hinv _ hpos, integral_const_mul]
    push_cast
    ring
  rw [hid, norm_mul]
  have h2pi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [show ((1 : ℂ) / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set SA := ∑ m ∈ S1, ‖u m‖
  set SB := ∑ k ∈ S2, ‖v k‖
  set g : ℝ → ℝ := fun t => (Set.Icc (-T1) T1).indicator (fun t => φ t * (‖A t‖ * ‖B t‖)) t
    + C2 * (SA * SB) * (1 + ‖t‖) ^ (-(2 : ℝ)) with hg
  have hC2' : ∀ t, T1 ≤ |t| → 0 ≤ C2 * (1 + |t|) ^ (-(2 : ℝ)) := fun t _ => by positivity
  have hpt : ∀ t, ‖Ft t * (A t * B t)‖ ≤ g t := by
    intro t
    rw [norm_mul, norm_mul]
    simp only [hg, Real.norm_eq_abs]
    by_cases ht : t ∈ Set.Icc (-T1) T1
    · rw [Set.indicator_of_mem ht]
      have h0 : 0 ≤ C2 * (SA * SB) * (1 + |t|) ^ (-(2 : ℝ)) := by positivity
      have := mul_le_mul_of_nonneg_right (hC1 t) (by positivity : 0 ≤ ‖A t‖ * ‖B t‖)
      linarith
    · rw [Set.indicator_of_notMem ht, zero_add]
      have hT : T1 ≤ |t| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have h1 := hC2 t hT
      have hA' := norm_dirSum_le S1 hS1 u t
      have hB' := norm_dirSum_le S2 hS2 v t
      calc ‖Ft t‖ * (‖A t‖ * ‖B t‖) ≤ (C2 * (1 + |t|) ^ (-(2 : ℝ))) * (SA * SB) :=
            mul_le_mul h1 (mul_le_mul hA' hB' (norm_nonneg _) (by positivity)) (by positivity)
              (hC2' t hT)
        _ = C2 * (SA * SB) * (1 + |t|) ^ (-(2 : ℝ)) := by ring
  have hgi : Integrable g := by
    refine Integrable.add ?_ (integrable_I2.const_mul _)
    refine (integrable_indicator_iff measurableSet_Icc).2 ?_
    exact (hφc.mul (hAc.norm.mul hBc.norm)).integrableOn_Icc
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (by
      refine (hFt.norm.mul_const (SA * SB)).mono' ?_ ?_ |>.norm
      · exact (hFtc.mul (hAc.mul hBc)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun t => ?_
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_dirSum_le S1 hS1 u t)
          (norm_dirSum_le S2 hS2 v t) (norm_nonneg _) (by positivity)) (norm_nonneg _))
    hgi hpt).trans (le_of_eq ?_))
  have h1 : Integrable (fun t => (Set.Icc (-T1) T1).indicator
      (fun t => φ t * (‖A t‖ * ‖B t‖)) t) :=
    (integrable_indicator_iff measurableSet_Icc).2
      (hφc.mul (hAc.norm.mul hBc.norm)).integrableOn_Icc
  have h2 : Integrable (fun t : ℝ => C2 * (SA * SB) * (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    integrable_I2.const_mul _
  have e : ∫ t, g t = (∫ t in (-T1)..T1, φ t * (‖A t‖ * ‖B t‖)) + C2 * I2 * (SA * SB) := by
    calc ∫ t, g t = (∫ t, (Set.Icc (-T1) T1).indicator (fun t => φ t * (‖A t‖ * ‖B t‖)) t)
          + ∫ t, C2 * (SA * SB) * (1 + ‖t‖) ^ (-(2 : ℝ)) := integral_add h1 h2
      _ = _ := by
        rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith), integral_const_mul]
        simp only [I2]
        ring
  rw [e]

end CoreLam
end DigitSums.H1.SH

#print axioms DigitSums.H1.SH.CoreLam.block_mellin_w
