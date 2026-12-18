import Mathlib
import DigitSums.H1.RedMPBCf

/-!
# `prop:both`, B-17: the six pieces of `sbound` against `A⁴/L³`
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.RedM

namespace B17C

open B17 B16

lemma mu_sq_le {μ A Q Z : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 4 * A * Z ^ 2 / Q + 1) (hA : 0 ≤ A)
    (hQ : 0 < Q) : μ ^ 2 ≤ 32 * A ^ 2 * Z ^ 4 / Q ^ 2 + 2 := by
  have h0 : 0 ≤ 4 * A * Z ^ 2 / Q := by positivity
  have h1 : μ ^ 2 ≤ (4 * A * Z ^ 2 / Q + 1) ^ 2 := pow_le_pow_left₀ hμ0 hμ 2
  have h2 : (4 * A * Z ^ 2 / Q + 1) ^ 2 ≤ 2 * (4 * A * Z ^ 2 / Q) ^ 2 + 2 := by
    nlinarith [sq_nonneg (4 * A * Z ^ 2 / Q - 1)]
  have h3 : 2 * (4 * A * Z ^ 2 / Q) ^ 2 = 32 * A ^ 2 * Z ^ 4 / Q ^ 2 := by
    field_simp; try ring
  linarith

/-- **Term 1** (`j ≠ 0`). -/
theorem t1_le (C L P Q A τ Z V Kτ K1 : ℝ) (μ W0 J0 T : ℕ) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hP : 0 < P) (hQ : 1 ≤ Q) (hA : 1 ≤ A) (hZ : 1 ≤ Z) (hV : 0 < V) (hτ1 : 1 ≤ τ)
    (hτ : τ ≤ Kτ * Z) (hLQ : L ≤ Q) (hLA : L ≤ A) (hF1 : L * V ≤ K1 * Q)
    (hF2 : Q * L * V ≤ K1 * A ^ 2) (hμ : (μ : ℝ) ≤ 4 * A * Z ^ 2 / Q + 1)
    (hW : (W0 : ℝ) ≤ 5 * Q / L) (hJ : (J0 : ℝ) ≤ 2 * Z * L) (hT : (T : ℝ) ≤ 2 * τ) :
    Real.sqrt (C / L * (2 * τ ^ 2 * (1 / P) / Q) * (3 * P * (τ * RJk A Q τ μ W0 J0 T))) *
      Real.sqrt (C / L * (2 * τ ^ 2 * (1 / P) / Q) * (3 * P * (τ * RJk A Q τ μ W0 J0 T)))
      ≤ 843744 * C * Kτ ^ 5 * K1 * Z ^ 10 / V * (A ^ 4 / L ^ 3) := by
  have hL0 : 0 < L := by linarith
  have hQ0 : 0 < Q := by linarith
  have hA0 : 0 < A := by linarith
  have hτ0 : 0 < τ := by linarith
  have hKτ : 0 ≤ Kτ := by
    by_contra h; push_neg at h; nlinarith
  have hK1 : 0 ≤ K1 := by
    by_contra h; push_neg at h; nlinarith [mul_pos hL0 hV]
  have hRn : 0 ≤ RJk A Q τ μ W0 J0 T := RJk_nonneg A Q τ hA0.le hQ0.le hτ0.le μ W0 J0 T
  rw [Real.mul_self_sqrt (by positivity)]
  have hcX : C / L * (2 * τ ^ 2 * (1 / P) / Q) * (3 * P * (τ * RJk A Q τ μ W0 J0 T))
      = 6 * C * τ ^ 3 / (L * Q) * RJk A Q τ μ W0 J0 T := by
    field_simp; try ring
  rw [hcX]
  -- the bracket
  have hJW : (J0 : ℝ) * W0 ≤ 10 * Z * Q := by
    calc (J0 : ℝ) * W0 ≤ (2 * Z * L) * (5 * Q / L) :=
          mul_le_mul hJ hW (Nat.cast_nonneg _) (by positivity)
      _ = 10 * Z * Q := by field_simp; try ring
  have hfrac : 2 * ((J0 : ℝ) * W0) / Q + 1 ≤ 21 * Z := by
    rw [div_add_one hQ0.ne', div_le_iff₀ hQ0]; nlinarith
  have hb1 : 4 * Q * (T * (2 * ((J0 : ℝ) * W0) / Q + 1)) * A * τ ≤ 168 * τ ^ 2 * Z * Q * A := by
    have : (T : ℝ) * (2 * ((J0 : ℝ) * W0) / Q + 1) ≤ 2 * τ * (21 * Z) :=
      mul_le_mul hT hfrac (by positivity) (by positivity)
    calc 4 * Q * (T * (2 * ((J0 : ℝ) * W0) / Q + 1)) * A * τ ≤ 4 * Q * (2 * τ * (21 * Z)) * A * τ := by
          gcongr
      _ = 168 * τ ^ 2 * Z * Q * A := by ring
  have hb2 : 2 * A * (J0 : ℝ) * τ ≤ 4 * τ ^ 2 * Z * Q * A := by
    have : (J0 : ℝ) ≤ 2 * Z * Q := hJ.trans (by gcongr)
    calc 2 * A * (J0 : ℝ) * τ ≤ 2 * A * (2 * Z * Q) * τ := by gcongr
      _ = 4 * τ * Z * Q * A := by ring
      _ ≤ 4 * τ ^ 2 * Z * Q * A := by gcongr; nlinarith
  have hb3 : 8 * Q * (J0 : ℝ) ≤ 16 * τ ^ 2 * Z * Q * A := by
    have : (J0 : ℝ) ≤ 2 * Z * A := hJ.trans (by gcongr)
    calc 8 * Q * (J0 : ℝ) ≤ 8 * Q * (2 * Z * A) := by gcongr
      _ = 16 * 1 * Z * Q * A := by ring
      _ ≤ 16 * τ ^ 2 * Z * Q * A := by gcongr; nlinarith
  have hbr : 4 * Q * (T * (2 * ((J0 : ℝ) * W0) / Q + 1)) * A * τ + 2 * A * J0 * τ + 8 * Q * J0
      ≤ 188 * τ ^ 2 * Z * Q * A := by linarith
  have hW1 : 2 * (W0 : ℝ) + 1 ≤ 11 * Q / L := by
    have : 1 ≤ Q / L := by rw [le_div_iff₀ hL0]; linarith
    have h2 : 2 * (W0 : ℝ) ≤ 10 * Q / L := by
      calc 2 * (W0 : ℝ) ≤ 2 * (5 * Q / L) := by gcongr
        _ = 10 * Q / L := by ring
    have h3 : 11 * Q / L = 10 * Q / L + Q / L := by ring
    linarith
  have hRJ : RJk A Q τ μ W0 J0 T ≤ 11 * Q / L * ((μ : ℝ) ^ 2 * (2 * A) * (188 * τ ^ 2 * Z * Q * A)) := by
    unfold RJk
    gcongr
    linarith
  have hμ2 := mu_sq_le (Nat.cast_nonneg μ) hμ hA0.le hQ0
  have hτ5 : τ ^ 5 ≤ Kτ ^ 5 * Z ^ 5 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hτ0.le hτ 5
  -- the ratios
  have r1 : L / Q ≤ K1 / V := by
    rw [div_le_div_iff₀ hQ0 hV]; linarith
  have r2 : Q * L / A ^ 2 ≤ K1 / V := by
    rw [div_le_div_iff₀ (by positivity) hV]; linarith
  calc 6 * C * τ ^ 3 / (L * Q) * RJk A Q τ μ W0 J0 T
      ≤ 6 * C * τ ^ 3 / (L * Q) * (11 * Q / L * ((μ : ℝ) ^ 2 * (2 * A) * (188 * τ ^ 2 * Z * Q * A))) := by
        gcongr
    _ = 24816 * C * τ ^ 5 * Z * ((μ : ℝ) ^ 2 * Q * A ^ 2 / L ^ 2) := by
        field_simp; try ring
    _ ≤ 24816 * C * (Kτ ^ 5 * Z ^ 5) * Z * ((32 * A ^ 2 * Z ^ 4 / Q ^ 2 + 2) * Q * A ^ 2 / L ^ 2) := by
        gcongr
    _ = 24816 * C * (Kτ ^ 5 * Z ^ 5) * Z * (A ^ 4 / L ^ 3) * (32 * Z ^ 4 * (L / Q) + 2 * (Q * L / A ^ 2)) := by
        field_simp; try ring
    _ ≤ 24816 * C * (Kτ ^ 5 * Z ^ 5) * Z * (A ^ 4 / L ^ 3) * (32 * Z ^ 4 * (K1 / V) + 2 * (K1 / V)) := by
        gcongr
    _ ≤ 24816 * C * (Kτ ^ 5 * Z ^ 5) * Z * (A ^ 4 / L ^ 3) * (32 * Z ^ 4 * (K1 / V) + 2 * Z ^ 4 * (K1 / V)) := by
        gcongr
        nlinarith [one_le_pow₀ hZ (n := 4)]
    _ = 843744 * C * Kτ ^ 5 * K1 * Z ^ 10 / V * (A ^ 4 / L ^ 3) := by
        field_simp; try ring

/-- `μL/A ≤ 5Z²K₁/V`. -/
lemma muL_le {μ A Q Z L V K1 : ℝ} (hμ : μ ≤ 4 * A * Z ^ 2 / Q + 1) (hA : 0 < A) (hQ : 0 < Q)
    (hL : 0 ≤ L) (hV : 0 < V) (hZ : 1 ≤ Z) (hF1 : L * V ≤ K1 * Q) (hF3 : L * V ≤ K1 * A) :
    μ * L / A ≤ 5 * Z ^ 2 * K1 / V := by
  have hK1 : 0 ≤ K1 := by
    by_contra h; push_neg at h; nlinarith [mul_nonneg hL hV.le]
  have r1 : L / Q ≤ K1 / V := by rw [div_le_div_iff₀ hQ hV]; linarith
  have r3 : L / A ≤ K1 / V := by rw [div_le_div_iff₀ hA hV]; linarith
  have hZ2 : 1 ≤ Z ^ 2 := one_le_pow₀ hZ
  calc μ * L / A ≤ (4 * A * Z ^ 2 / Q + 1) * L / A := by gcongr
    _ = 4 * Z ^ 2 * (L / Q) + L / A := by field_simp; try ring
    _ ≤ 4 * Z ^ 2 * (K1 / V) + K1 / V := by gcongr
    _ ≤ 4 * Z ^ 2 * (K1 / V) + Z ^ 2 * (K1 / V) := by
        gcongr; nlinarith [div_nonneg hK1 hV.le]
    _ = 5 * Z ^ 2 * K1 / V := by ring

/-- `μQ²/A³ ≤ 5Z²K₁/V`. -/
lemma muQ_le {μ A Q Z V K1 : ℝ} (hμ : μ ≤ 4 * A * Z ^ 2 / Q + 1) (hA : 0 < A) (hQ : 0 < Q)
    (hV : 0 < V) (hZ : 1 ≤ Z) (hF4 : Q * V ≤ K1 * A ^ 2) (hF5 : Q ^ 2 * V ≤ K1 * A ^ 3) :
    μ * Q ^ 2 / A ^ 3 ≤ 5 * Z ^ 2 * K1 / V := by
  have hK1 : 0 ≤ K1 := by
    by_contra h; push_neg at h; nlinarith [mul_pos hQ hV, pow_pos hA 2]
  have r4 : Q / A ^ 2 ≤ K1 / V := by rw [div_le_div_iff₀ (by positivity) hV]; linarith
  have r5 : Q ^ 2 / A ^ 3 ≤ K1 / V := by rw [div_le_div_iff₀ (by positivity) hV]; linarith
  have hZ2 : 1 ≤ Z ^ 2 := one_le_pow₀ hZ
  calc μ * Q ^ 2 / A ^ 3 ≤ (4 * A * Z ^ 2 / Q + 1) * Q ^ 2 / A ^ 3 := by gcongr
    _ = 4 * Z ^ 2 * (Q / A ^ 2) + Q ^ 2 / A ^ 3 := by field_simp; try ring
    _ ≤ 4 * Z ^ 2 * (K1 / V) + K1 / V := by gcongr
    _ ≤ 4 * Z ^ 2 * (K1 / V) + Z ^ 2 * (K1 / V) := by
        gcongr; nlinarith [div_nonneg hK1 hV.le]
    _ = 5 * Z ^ 2 * K1 / V := by ring

/-- **Term 2** (both zero lifts zero). -/
theorem t2_le (C L Q A Z V K1 : ℝ) (μ : ℕ) (hC : 0 ≤ C) (hL : 1 ≤ L) (hQ : 1 ≤ Q) (hA : 1 ≤ A)
    (hZ : 1 ≤ Z) (hV : 1 ≤ V) (hF1 : L * V ≤ K1 * Q) (hF3 : L * V ≤ K1 * A)
    (hμ : (μ : ℝ) ≤ 4 * A * Z ^ 2 / Q + 1) :
    (μ * (A + 1)) * (μ * (A + 1)) * (C / L * 9) ≤ 900 * C * K1 ^ 2 * Z ^ 4 / V * (A ^ 4 / L ^ 3) := by
  have hL0 : 0 < L := by linarith
  have hQ0 : 0 < Q := by linarith
  have hA0 : 0 < A := by linarith
  have hV0 : 0 < V := by linarith
  have h := muL_le hμ hA0 hQ0 hL0.le hV0 hZ hF1 hF3
  have hμL0 : 0 ≤ (μ : ℝ) * L / A := by positivity
  have h2 : ((μ : ℝ) * L / A) ^ 2 ≤ (5 * Z ^ 2 * K1 / V) ^ 2 := pow_le_pow_left₀ hμL0 h 2
  have hV2 : 1 / V ^ 2 ≤ 1 / V := by
    rw [div_le_div_iff₀ (by positivity) hV0]; nlinarith
  calc (μ * (A + 1)) * (μ * (A + 1)) * (C / L * 9) ≤ (μ * (2 * A)) * (μ * (2 * A)) * (C / L * 9) := by
        gcongr <;> linarith
    _ = 36 * C * (A ^ 4 / L ^ 3) * (((μ : ℝ) * L / A) ^ 2) := by field_simp; try ring
    _ ≤ 36 * C * (A ^ 4 / L ^ 3) * ((5 * Z ^ 2 * K1 / V) ^ 2) := by gcongr
    _ = 900 * C * K1 ^ 2 * Z ^ 4 * (1 / V ^ 2) * (A ^ 4 / L ^ 3) := by field_simp; try ring
    _ ≤ 900 * C * K1 ^ 2 * Z ^ 4 * (1 / V) * (A ^ 4 / L ^ 3) := by gcongr
    _ = 900 * C * K1 ^ 2 * Z ^ 4 / V * (A ^ 4 / L ^ 3) := by ring

/-- **Term 0** (the tail of B-11). -/
theorem t0_le (C L A Z V : ℝ) (J J0 : ℕ) (hC : 0 ≤ C) (hL : 1 ≤ L) (hA : 1 ≤ A) (hZ : 1 ≤ Z)
    (hV : 0 < V) (hJ0 : Z * L ≤ J0) (hZJ : L ^ 4 * V ≤ Z ^ J) :
    C / (J0 : ℝ) ^ J * (9 * ((4 * L) ^ (J + 1) * ((A + 1) ^ 2 * (A + 1) ^ 2)))
      ≤ 144 * 4 ^ (J + 1) * C / V * (A ^ 4 / L ^ 3) := by
  have hL0 : 0 < L := by linarith
  have hZL : 0 < Z * L := by positivity
  have hJ : (Z * L) ^ J ≤ (J0 : ℝ) ^ J := pow_le_pow_left₀ hZL.le hJ0 J
  have hA4 : (A + 1) ^ 2 * (A + 1) ^ 2 ≤ 16 * A ^ 4 := by
    have : (A + 1) ^ 2 ≤ 4 * A ^ 2 := by nlinarith
    nlinarith [sq_nonneg A]
  calc C / (J0 : ℝ) ^ J * (9 * ((4 * L) ^ (J + 1) * ((A + 1) ^ 2 * (A + 1) ^ 2)))
      ≤ C / (Z * L) ^ J * (9 * ((4 * L) ^ (J + 1) * (16 * A ^ 4))) := by
        gcongr
    _ = 144 * 4 ^ (J + 1) * C * (A ^ 4 / L ^ 3) * (L ^ 4 / Z ^ J) := by
        rw [mul_pow, mul_pow, pow_succ, pow_succ]
        field_simp; try ring
    _ ≤ 144 * 4 ^ (J + 1) * C * (A ^ 4 / L ^ 3) * (1 / V) := by
        have h4 : L ^ 4 / Z ^ J ≤ 1 / V := by
          rw [div_le_div_iff₀ (by positivity) hV]; linarith
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 144 * 4 ^ (J + 1) * C / V * (A ^ 4 / L ^ 3) := by ring

lemma sqrt_prod_le {X U W R : ℝ} (hX : 0 ≤ X) (hU : 0 ≤ U) (hR : 0 ≤ R)
    (h : X ^ 2 * (U * W) ≤ R ^ 2) : X * Real.sqrt U * Real.sqrt W ≤ R := by
  calc X * Real.sqrt U * Real.sqrt W = Real.sqrt (X ^ 2 * (U * W)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hX, Real.sqrt_mul hU]; ring
    _ ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt h
    _ = R := Real.sqrt_sq hR

set_option maxHeartbeats 1000000 in
/-- **Term 3** (one zero lift). -/
theorem t3_le (C L P Q A D τ ℓ Z V Kτ Kℓ K1 : ℝ) (μ W0 : ℕ) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hP : 0 < P) (hQ : 1 ≤ Q) (hA : 1 ≤ A) (hZ : 1 ≤ Z) (hV : 1 ≤ V) (hD : 0 < D)
    (hDZ : D ^ 2 ≤ Z ^ 2) (hτ1 : 1 ≤ τ) (hτ : τ ≤ Kτ * Z) (hℓ1 : 1 ≤ 3 + 2 * Real.log (2 * Q))
    (hℓ : 3 + 2 * Real.log (2 * Q) ≤ Kℓ * Z) (hK1 : 1 ≤ K1)
    (hF1 : L * V ≤ K1 * Q) (hF3 : L * V ≤ K1 * A) (hF4 : Q * V ≤ K1 * A ^ 2)
    (hF5 : Q ^ 2 * V ≤ K1 * A ^ 3) (hμ : (μ : ℝ) ≤ 4 * A * Z ^ 2 / Q + 1)
    (hW : (W0 : ℝ) ≤ 5 * Q / L) :
    (μ * (A + 1)) * Real.sqrt (2 * W0 * (C / L * 9)) *
        Real.sqrt (C / L * (2 * τ ^ 2 * (1 / P) / Q) * (3 * P * (τ * RZk A Q D τ μ W0)))
      ≤ 6000 * C * K1 ^ 2 * Kτ ^ 7 * Kℓ ^ 2 * Z ^ 12 / V * (A ^ 4 / L ^ 3) := by
  have hL0 : 0 < L := by linarith
  have hQ0 : 0 < Q := by linarith
  have hA0 : 0 < A := by linarith
  have hV0 : 0 < V := by linarith
  have hτ0 : 0 < τ := by linarith
  have hKτ : 0 ≤ Kτ := by by_contra h; push_neg at h; nlinarith
  have hKℓ : 0 ≤ Kℓ := by by_contra h; push_neg at h; nlinarith
  set ℓ := 3 + 2 * Real.log (2 * Q) with hℓdef
  have hRn : 0 ≤ RZk A Q D τ μ W0 := RZk_nonneg A Q D τ hA0.le hQ hτ0.le μ W0
  refine sqrt_prod_le (by positivity) (by positivity) (by positivity) ?_
  -- the product
  have hUW : 2 * W0 * (C / L * 9) * (C / L * (2 * τ ^ 2 * (1 / P) / Q) * (3 * P * (τ * RZk A Q D τ μ W0)))
      = 108 * C ^ 2 * W0 * τ ^ 3 / (L ^ 2 * Q) * RZk A Q D τ μ W0 := by
    field_simp; try ring
  rw [hUW]
  have hRZ : RZk A Q D τ μ W0 ≤ 2 * W0 * τ * (32 * τ ^ 9 * ℓ ^ 4 * A ^ 4 * D ^ 2 / Q
      + 4 * τ ^ 4 * ℓ ^ 2 * Q * μ * A) := by
    unfold RZk
    rw [← hℓdef]
    have e1 : τ * (τ * τ * ℓ) ^ 4 * (A + 1) ^ 4 / (Q / (2 * D ^ 2))
        = 2 * τ ^ 9 * ℓ ^ 4 * (A + 1) ^ 4 * D ^ 2 / Q := by field_simp; try ring
    have e2 : (τ * τ * ℓ) ^ 2 * (2 * Q) * (μ * (A + 1)) = 2 * τ ^ 4 * ℓ ^ 2 * Q * μ * (A + 1) := by
      ring
    rw [e1, e2]
    have hA16 : (A + 1) ^ 4 ≤ 16 * A ^ 4 := by
      have : A + 1 ≤ 2 * A := by linarith
      calc (A + 1) ^ 4 ≤ (2 * A) ^ 4 := pow_le_pow_left₀ (by linarith) this 4
        _ = 16 * A ^ 4 := by ring
    have hℓ0 : 0 ≤ ℓ := by linarith
    calc 2 * W0 * τ * (2 * τ ^ 9 * ℓ ^ 4 * (A + 1) ^ 4 * D ^ 2 / Q + 2 * τ ^ 4 * ℓ ^ 2 * Q * μ * (A + 1))
        ≤ 2 * W0 * τ * (2 * τ ^ 9 * ℓ ^ 4 * (16 * A ^ 4) * D ^ 2 / Q + 2 * τ ^ 4 * ℓ ^ 2 * Q * μ * (2 * A)) := by
          gcongr; linarith
      _ = 2 * W0 * τ * (32 * τ ^ 9 * ℓ ^ 4 * A ^ 4 * D ^ 2 / Q + 4 * τ ^ 4 * ℓ ^ 2 * Q * μ * A) := by ring
  have hx := muL_le hμ hA0 hQ0 hL0.le hV0 hZ hF1 hF3
  have hy := muQ_le hμ hA0 hQ0 hV0 hZ hF4 hF5
  set x := (μ : ℝ) * L / A with hx'
  set y := (μ : ℝ) * Q ^ 2 / A ^ 3 with hy'
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hW2 : (W0 : ℝ) ^ 2 ≤ 25 * Q ^ 2 / L ^ 2 := by
    calc (W0 : ℝ) ^ 2 ≤ (5 * Q / L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hW 2
      _ = 25 * Q ^ 2 / L ^ 2 := by ring
  have hBX : ((μ : ℝ) * (A + 1)) ^ 2 ≤ 4 * (μ : ℝ) ^ 2 * A ^ 2 := by
    have : (μ : ℝ) * (A + 1) ≤ μ * (2 * A) := by gcongr; linarith
    calc ((μ : ℝ) * (A + 1)) ^ 2 ≤ (μ * (2 * A)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = 4 * (μ : ℝ) ^ 2 * A ^ 2 := by ring
  have s1 : ((μ : ℝ) * (A + 1)) ^ 2 * (108 * C ^ 2 * W0 * τ ^ 3 / (L ^ 2 * Q) * RZk A Q D τ μ W0)
      ≤ 4 * (μ : ℝ) ^ 2 * A ^ 2 * (108 * C ^ 2 * W0 * τ ^ 3 / (L ^ 2 * Q) *
          (2 * W0 * τ * (32 * τ ^ 9 * ℓ ^ 4 * A ^ 4 * D ^ 2 / Q + 4 * τ ^ 4 * ℓ ^ 2 * Q * μ * A))) := by
    gcongr
  have s2 : 4 * (μ : ℝ) ^ 2 * A ^ 2 * (108 * C ^ 2 * W0 * τ ^ 3 / (L ^ 2 * Q) *
          (2 * W0 * τ * (32 * τ ^ 9 * ℓ ^ 4 * A ^ 4 * D ^ 2 / Q + 4 * τ ^ 4 * ℓ ^ 2 * Q * μ * A)))
      = 864 * C ^ 2 * (W0 : ℝ) ^ 2 * (L ^ 2 / Q ^ 2) * (A ^ 8 / L ^ 6) *
          (32 * τ ^ 13 * ℓ ^ 4 * D ^ 2 * x ^ 2 + 4 * τ ^ 8 * ℓ ^ 2 * x ^ 2 * y) := by
    rw [hx', hy']; field_simp; try ring
  have hτ13 : τ ^ 13 ≤ τ ^ 14 := pow_le_pow_right₀ hτ1 (by norm_num)
  have hτ8 : τ ^ 8 * ℓ ^ 2 ≤ τ ^ 14 * ℓ ^ 4 := by
    have h1 : τ ^ 8 ≤ τ ^ 14 := pow_le_pow_right₀ hτ1 (by norm_num)
    have h2 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ1 (by norm_num)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hX0 : x ^ 2 ≤ (5 * Z ^ 2 * K1 / V) ^ 2 := pow_le_pow_left₀ hx0 hx 2
  have hy1 : y ≤ 5 * Z ^ 2 * K1 := hy.trans (div_le_self (by positivity) hV)
  have hin : 32 * τ ^ 13 * ℓ ^ 4 * D ^ 2 * x ^ 2 + 4 * τ ^ 8 * ℓ ^ 2 * x ^ 2 * y
      ≤ τ ^ 14 * ℓ ^ 4 * (52 * K1 * Z ^ 2 * (5 * Z ^ 2 * K1 / V) ^ 2) := by
    have a1 : 32 * τ ^ 13 * ℓ ^ 4 * D ^ 2 * x ^ 2 ≤ 32 * τ ^ 14 * ℓ ^ 4 * Z ^ 2 * (5 * Z ^ 2 * K1 / V) ^ 2 := by
      gcongr
    have a2 : 4 * τ ^ 8 * ℓ ^ 2 * x ^ 2 * y ≤ 4 * (τ ^ 14 * ℓ ^ 4) * (5 * Z ^ 2 * K1 / V) ^ 2 * (5 * Z ^ 2 * K1) := by
      calc 4 * τ ^ 8 * ℓ ^ 2 * x ^ 2 * y = 4 * (τ ^ 8 * ℓ ^ 2) * x ^ 2 * y := by ring
        _ ≤ 4 * (τ ^ 14 * ℓ ^ 4) * (5 * Z ^ 2 * K1 / V) ^ 2 * (5 * Z ^ 2 * K1) := by gcongr
    have hT : 0 ≤ τ ^ 14 * ℓ ^ 4 * (5 * Z ^ 2 * K1 / V) ^ 2 * Z ^ 2 := by positivity
    nlinarith
  have hτ14 : τ ^ 14 ≤ (Kτ * Z) ^ 14 := pow_le_pow_left₀ hτ0.le hτ 14
  have hℓ4 : ℓ ^ 4 ≤ (Kℓ * Z) ^ 4 := pow_le_pow_left₀ hℓ0 hℓ 4
  have hLQ : L ^ 2 / Q ^ 2 * (W0 : ℝ) ^ 2 ≤ 25 := by
    calc L ^ 2 / Q ^ 2 * (W0 : ℝ) ^ 2 ≤ L ^ 2 / Q ^ 2 * (25 * Q ^ 2 / L ^ 2) := by gcongr
      _ = 25 := by field_simp
  have hK3 : K1 ^ 3 ≤ K1 ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
  calc ((μ : ℝ) * (A + 1)) ^ 2 * (108 * C ^ 2 * W0 * τ ^ 3 / (L ^ 2 * Q) * RZk A Q D τ μ W0)
      ≤ 864 * C ^ 2 * (W0 : ℝ) ^ 2 * (L ^ 2 / Q ^ 2) * (A ^ 8 / L ^ 6) *
          (32 * τ ^ 13 * ℓ ^ 4 * D ^ 2 * x ^ 2 + 4 * τ ^ 8 * ℓ ^ 2 * x ^ 2 * y) := s1.trans s2.le
    _ ≤ 864 * C ^ 2 * (W0 : ℝ) ^ 2 * (L ^ 2 / Q ^ 2) * (A ^ 8 / L ^ 6) *
          (τ ^ 14 * ℓ ^ 4 * (52 * K1 * Z ^ 2 * (5 * Z ^ 2 * K1 / V) ^ 2)) := by gcongr
    _ = 864 * C ^ 2 * (L ^ 2 / Q ^ 2 * (W0 : ℝ) ^ 2) * (A ^ 8 / L ^ 6) *
          (τ ^ 14 * ℓ ^ 4 * (1300 * K1 ^ 3 * Z ^ 6 / V ^ 2)) := by field_simp; try ring
    _ ≤ 864 * C ^ 2 * 25 * (A ^ 8 / L ^ 6) *
          ((Kτ * Z) ^ 14 * (Kℓ * Z) ^ 4 * (1300 * K1 ^ 4 * Z ^ 6 / V ^ 2)) := by gcongr
    _ ≤ (6000 * C * K1 ^ 2 * Kτ ^ 7 * Kℓ ^ 2 * Z ^ 12 / V * (A ^ 4 / L ^ 3)) ^ 2 := by
        have e : (6000 * C * K1 ^ 2 * Kτ ^ 7 * Kℓ ^ 2 * Z ^ 12 / V * (A ^ 4 / L ^ 3)) ^ 2
            = 36000000 * C ^ 2 * (A ^ 8 / L ^ 6) * (Kτ ^ 14 * Kℓ ^ 4 * K1 ^ 4 * Z ^ 24 / V ^ 2) := by
          field_simp; try ring
        rw [e]
        have e2 : 864 * C ^ 2 * 25 * (A ^ 8 / L ^ 6) *
            ((Kτ * Z) ^ 14 * (Kℓ * Z) ^ 4 * (1300 * K1 ^ 4 * Z ^ 6 / V ^ 2))
            = 28080000 * C ^ 2 * (A ^ 8 / L ^ 6) * (Kτ ^ 14 * Kℓ ^ 4 * K1 ^ 4 * Z ^ 24 / V ^ 2) := by
          field_simp; try ring
        rw [e2]
        have : 0 ≤ C ^ 2 * (A ^ 8 / L ^ 6) * (Kτ ^ 14 * Kℓ ^ 4 * K1 ^ 4 * Z ^ 24 / V ^ 2) := by positivity
        nlinarith

lemma sqrt_pair_le {X ℓ : ℝ} (hX : 0 ≤ X) (hℓ : 1 ≤ ℓ) :
    Real.sqrt X * Real.sqrt (ℓ * X) ≤ X * ℓ := by
  rw [mul_comm ℓ X, Real.sqrt_mul hX, ← mul_assoc, Real.mul_self_sqrt hX]
  gcongr
  calc Real.sqrt ℓ ≤ Real.sqrt (ℓ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = ℓ := Real.sqrt_sq (by linarith)

set_option maxHeartbeats 2000000 in
/-- **Term 5** (both lifts nonzero, b16). -/
theorem t5_le (C L P Q A D τ Z V Kτ Kℓ K1 a Xr : ℝ) (μ W0 D0 T0 : ℕ) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hP : 0 < P) (hQ : 1 ≤ Q) (hA : 1 ≤ A) (hZ : 1 ≤ Z) (hV : 1 ≤ V) (hD : 0 < D)
    (hDZ : D ^ 2 ≤ Z ^ 2) (hτ1 : 1 ≤ τ) (hτ : τ ≤ Kτ * Z) (hℓ1 : 1 ≤ 3 + 2 * Real.log (2 * Q))
    (hℓ : 3 + 2 * Real.log (2 * Q) ≤ Kℓ * Z) (hK1 : 1 ≤ K1)
    (hF4 : Q * V ≤ K1 * A ^ 2) (hF5 : Q ^ 2 * V ≤ K1 * A ^ 3) (hμ : (μ : ℝ) ≤ 4 * A * Z ^ 2 / Q + 1)
    (hW : (W0 : ℝ) ≤ 5 * Q / L) (hX0 : 0 ≤ Xr) (hX : Xr ≤ 10 * Q * P / L) (hT0 : (T0 : ℝ) ≤ 2 * τ)
    (ha1 : 1 ≤ a) (haV : V ≤ a) (haA : a ^ 4 ≤ A) (hD01 : 1 ≤ D0) (hD0a : (D0 : ℝ) ≤ a)
    (hD0a' : a ≤ 2 * D0) :
    Real.sqrt (C / L * (2 * τ ^ 2 * (1 / P) / Q) * RB A Q D τ a Xr (3 * P) μ W0 D0 T0) *
      Real.sqrt (C / L * (2 * τ ^ 2 * (1 / P) / Q) *
        ((3 + 2 * Real.log (2 * Q)) * RB A Q D τ a Xr (3 * P) μ W0 D0 T0))
      ≤ 2000000000 * C * Kτ ^ 12 * Kℓ ^ 5 * K1 * Z ^ 21 / V * (A ^ 4 / L ^ 3) := by
  have hL0 : 0 < L := by linarith
  have hQ0 : 0 < Q := by linarith
  have hA0 : 0 < A := by linarith
  have hV0 : 0 < V := by linarith
  have hτ0 : 0 < τ := by linarith
  have ha0 : 0 < a := by linarith
  have hKτ : 0 ≤ Kτ := by by_contra h; push_neg at h; nlinarith
  have hKℓ : 0 ≤ Kℓ := by by_contra h; push_neg at h; nlinarith
  set ℓ := 3 + 2 * Real.log (2 * Q) with hℓdef
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hD0r : (1 : ℝ) ≤ D0 := by exact_mod_cast hD01
  have hRBn := (RB_mono A Q D τ a Xr (3 * P) (3 * P) hA0.le hQ0.le hτ0.le (by positivity) le_rfl
    hℓ0 ha0.le hX0 μ W0 D0 T0).1
  have hc0 : 0 ≤ C / L * (2 * τ ^ 2 * (1 / P) / Q) := by positivity
  rw [mul_left_comm (C / L * (2 * τ ^ 2 * (1 / P) / Q))]
  refine (sqrt_pair_le (by positivity) hℓ1).trans ?_
  -- pieces of RB
  have hs : (D0 : ℝ) ^ 2 / (2 * (a ^ 10 / A)) + (A + 1) / (((D0 ^ 4 : ℕ) : ℝ) + 1) + 1
      ≤ 34 * A / a ^ 4 := by
    have e1 : (D0 : ℝ) ^ 2 / (2 * (a ^ 10 / A)) ≤ A / a ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (D0 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) hD0a 2
      have h2 : a ^ 6 ≤ 2 * a ^ 10 := by
        have : a ^ 6 ≤ a ^ 10 := pow_le_pow_right₀ ha1 (by norm_num)
        nlinarith [pow_pos ha0 6]
      calc (D0 : ℝ) ^ 2 * a ^ 4 ≤ a ^ 2 * a ^ 4 := by gcongr
        _ = a ^ 6 := by ring
        _ ≤ 2 * a ^ 10 := h2
        _ = A * (2 * (a ^ 10 / A)) := by field_simp
    have e2 : (A + 1) / (((D0 ^ 4 : ℕ) : ℝ) + 1) ≤ 32 * A / a ^ 4 := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : a ^ 4 ≤ 16 * (D0 : ℝ) ^ 4 := by
        calc a ^ 4 ≤ (2 * (D0 : ℝ)) ^ 4 := pow_le_pow_left₀ ha0.le hD0a' 4
          _ = 16 * (D0 : ℝ) ^ 4 := by ring
      nlinarith [pow_pos ha0 4]
    have e3 : (1 : ℝ) ≤ A / a ^ 4 := by rw [le_div_iff₀ (by positivity)]; linarith
    have e4 : 34 * A / a ^ 4 = A / a ^ 4 + 32 * A / a ^ 4 + A / a ^ 4 := by ring
    linarith
  have hi : (D0 : ℝ) ^ 2 * (τ * ((D0 : ℝ) ^ 2 / (2 * (a ^ 10 / A))
      + (A + 1) / (((D0 ^ 4 : ℕ) : ℝ) + 1) + 1)) ^ 4 ≤ 1336336 * τ ^ 9 * ℓ ^ 4 * A ^ 4 / a := by
    have h0 : 0 ≤ (D0 : ℝ) ^ 2 / (2 * (a ^ 10 / A)) + (A + 1) / (((D0 ^ 4 : ℕ) : ℝ) + 1) + 1 := by
      positivity
    calc (D0 : ℝ) ^ 2 * (τ * ((D0 : ℝ) ^ 2 / (2 * (a ^ 10 / A))
          + (A + 1) / (((D0 ^ 4 : ℕ) : ℝ) + 1) + 1)) ^ 4
        ≤ a ^ 2 * (τ * (34 * A / a ^ 4)) ^ 4 := by gcongr
      _ = 1336336 * τ ^ 4 * A ^ 4 / a * (1 / a ^ 13) := by field_simp; try ring
      _ ≤ 1336336 * τ ^ 4 * A ^ 4 / a * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; exact one_le_pow₀ ha1
      _ ≤ 1336336 * τ ^ 9 * ℓ ^ 4 * A ^ 4 / a := by
          rw [mul_one]
          have h1 : τ ^ 4 ≤ τ ^ 9 * ℓ ^ 4 := by
            have : τ ^ 4 ≤ τ ^ 9 := pow_le_pow_right₀ hτ1 (by norm_num)
            have : (1 : ℝ) ≤ ℓ ^ 4 := one_le_pow₀ hℓ1
            nlinarith [pow_pos hτ0 9]
          have e : ∀ t : ℝ, 1336336 * t * A ^ 4 / a = t * (1336336 * A ^ 4 / a) := by
            intro t; ring
          have e' : 1336336 * τ ^ 9 * ℓ ^ 4 * A ^ 4 / a = (τ ^ 9 * ℓ ^ 4) * (1336336 * A ^ 4 / a) := by
            ring
          rw [e, e']
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hii : τ * (τ * τ * ℓ) ^ 4 * (A + 1) ^ 4 / D0 ≤ 32 * τ ^ 9 * ℓ ^ 4 * A ^ 4 / a := by
    have hA16 : (A + 1) ^ 4 ≤ 16 * A ^ 4 := by
      calc (A + 1) ^ 4 ≤ (2 * A) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
        _ = 16 * A ^ 4 := by ring
    rw [div_le_div_iff₀ (by positivity) ha0]
    have : 0 ≤ τ ^ 9 * ℓ ^ 4 := by positivity
    calc τ * (τ * τ * ℓ) ^ 4 * (A + 1) ^ 4 * a ≤ τ ^ 9 * ℓ ^ 4 * (16 * A ^ 4) * (2 * D0) := by
          have e : τ * (τ * τ * ℓ) ^ 4 = τ ^ 9 * ℓ ^ 4 := by ring
          rw [e]; gcongr
      _ = 32 * τ ^ 9 * ℓ ^ 4 * A ^ 4 * D0 := by ring
  have hiii : (τ * τ * ℓ) ^ 2 * (2 * Q) * ((2 * Q) * (μ * (A + 1))) ≤ 8 * τ ^ 9 * ℓ ^ 4 * Q ^ 2 * μ * A := by
    have h1 : τ ^ 4 * ℓ ^ 2 ≤ τ ^ 9 * ℓ ^ 4 := by
      have : τ ^ 4 ≤ τ ^ 9 := pow_le_pow_right₀ hτ1 (by norm_num)
      have : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ1 (by norm_num)
      exact mul_le_mul (by assumption) (by assumption) (by positivity) (by positivity)
    calc (τ * τ * ℓ) ^ 2 * (2 * Q) * ((2 * Q) * (μ * (A + 1)))
        = 4 * (τ ^ 4 * ℓ ^ 2) * Q ^ 2 * μ * (A + 1) := by ring
      _ ≤ 4 * (τ ^ 9 * ℓ ^ 4) * Q ^ 2 * μ * (2 * A) := by gcongr; linarith
      _ = 8 * τ ^ 9 * ℓ ^ 4 * Q ^ 2 * μ * A := by ring
  have htail : a ^ 5 * T0 * (Xr / a ^ 10) * ((D0 : ℝ) ^ 2 * (A + 1) ^ 4)
      ≤ 320 * τ ^ 9 * ℓ ^ 4 * (Q * P / L) * A ^ 4 / a := by
    have hA16 : (A + 1) ^ 4 ≤ 16 * A ^ 4 := by
      calc (A + 1) ^ 4 ≤ (2 * A) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
        _ = 16 * A ^ 4 := by ring
    have h1 : τ ≤ τ ^ 9 * ℓ ^ 4 := by
      have : τ ≤ τ ^ 9 := by
        calc τ = τ ^ 1 := (pow_one τ).symm
          _ ≤ τ ^ 9 := pow_le_pow_right₀ hτ1 (by norm_num)
      have : (1 : ℝ) ≤ ℓ ^ 4 := one_le_pow₀ hℓ1
      nlinarith [pow_pos hτ0 9]
    calc a ^ 5 * T0 * (Xr / a ^ 10) * ((D0 : ℝ) ^ 2 * (A + 1) ^ 4)
        ≤ a ^ 5 * (2 * τ) * (10 * Q * P / L / a ^ 10) * (a ^ 2 * (16 * A ^ 4)) := by gcongr
      _ = 320 * τ * (Q * P / L) * A ^ 4 / a * (1 / a ^ 2) := by field_simp; try ring
      _ ≤ 320 * τ * (Q * P / L) * A ^ 4 / a * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; exact one_le_pow₀ ha1
      _ ≤ 320 * τ ^ 9 * ℓ ^ 4 * (Q * P / L) * A ^ 4 / a := by
          rw [mul_one]
          have e : 320 * τ * (Q * P / L) * A ^ 4 / a = τ * (320 * (Q * P / L) * A ^ 4 / a) := by ring
          have e' : 320 * τ ^ 9 * ℓ ^ 4 * (Q * P / L) * A ^ 4 / a
              = (τ ^ 9 * ℓ ^ 4) * (320 * (Q * P / L) * A ^ 4 / a) := by ring
          rw [e, e']
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hy := muQ_le hμ hA0 hQ0 hV0 hZ hF4 hF5
  set y := (μ : ℝ) * Q ^ 2 / A ^ 3 with hy'
  have hy0 : 0 ≤ y := by positivity
  have hτ12 : τ ^ 12 ≤ (Kτ * Z) ^ 12 := pow_le_pow_left₀ hτ0.le hτ 12
  have hℓ5 : ℓ ^ 5 ≤ (Kℓ * Z) ^ 5 := pow_le_pow_left₀ hℓ0 hℓ 5
  have hia : 1 / a ≤ 1 / V := one_div_le_one_div_of_le hV0 haV
  have hW2 : 3 * P * (2 * (W0 : ℝ)) ≤ 30 * (Q * P / L) := by
    calc 3 * P * (2 * (W0 : ℝ)) ≤ 3 * P * (2 * (5 * Q / L)) := by gcongr
      _ = 30 * (Q * P / L) := by ring
  have hpre : 2 * (W0 : ℝ) * τ / (Q / (2 * D ^ 2)) ≤ 20 * τ * Z ^ 2 / L := by
    calc 2 * (W0 : ℝ) * τ / (Q / (2 * D ^ 2)) ≤ 2 * (5 * Q / L) * τ / (Q / (2 * Z ^ 2)) := by
          gcongr
      _ = 20 * τ * Z ^ 2 / L := by field_simp; try ring
  unfold RB
  rw [← hℓdef]
  set X1 := (D0 : ℝ) ^ 2 * (τ * ((D0 : ℝ) ^ 2 / (2 * (a ^ 10 / A))
      + (A + 1) / (((D0 ^ 4 : ℕ) : ℝ) + 1) + 1)) ^ 4
      + τ * (τ * τ * ℓ) ^ 4 * (A + 1) ^ 4 / D0
      + (τ * τ * ℓ) ^ 2 * (2 * Q) * ((2 * Q) * (μ * (A + 1))) with hX1
  have hX1b : X1 ≤ 1336368 * τ ^ 9 * ℓ ^ 4 * A ^ 4 / a + 8 * τ ^ 9 * ℓ ^ 4 * Q ^ 2 * μ * A := by
    rw [hX1]
    have e : 1336368 * τ ^ 9 * ℓ ^ 4 * A ^ 4 / a = 1336336 * τ ^ 9 * ℓ ^ 4 * A ^ 4 / a
        + 32 * τ ^ 9 * ℓ ^ 4 * A ^ 4 / a := by ring
    linarith
  have hX10 : 0 ≤ X1 := by rw [hX1]; positivity
  have hbr : 3 * P * (2 * (W0 : ℝ)) * X1 + a ^ 5 * T0 * (Xr / a ^ 10) * ((D0 : ℝ) ^ 2 * (A + 1) ^ 4)
      ≤ (Q * P / L) * τ ^ 9 * ℓ ^ 4 * (40091360 * A ^ 4 / a + 240 * Q ^ 2 * μ * A) := by
    have h1 : 3 * P * (2 * (W0 : ℝ)) * X1 ≤ 30 * (Q * P / L) *
        (1336368 * τ ^ 9 * ℓ ^ 4 * A ^ 4 / a + 8 * τ ^ 9 * ℓ ^ 4 * Q ^ 2 * μ * A) :=
      mul_le_mul hW2 hX1b hX10 (by positivity)
    have e : (Q * P / L) * τ ^ 9 * ℓ ^ 4 * (40091360 * A ^ 4 / a + 240 * Q ^ 2 * μ * A)
        = 30 * (Q * P / L) * (1336368 * τ ^ 9 * ℓ ^ 4 * A ^ 4 / a + 8 * τ ^ 9 * ℓ ^ 4 * Q ^ 2 * μ * A)
          + 320 * τ ^ 9 * ℓ ^ 4 * (Q * P / L) * A ^ 4 / a := by ring
    linarith
  have hbr0 : 0 ≤ 3 * P * (2 * (W0 : ℝ)) * X1 + a ^ 5 * T0 * (Xr / a ^ 10) * ((D0 : ℝ) ^ 2 * (A + 1) ^ 4) := by
    positivity
  calc C / L * (2 * τ ^ 2 * (1 / P) / Q) * (2 * (W0 : ℝ) * τ / (Q / (2 * D ^ 2)) *
        (3 * P * (2 * (W0 : ℝ)) * X1 + a ^ 5 * T0 * (Xr / a ^ 10) * ((D0 : ℝ) ^ 2 * (A + 1) ^ 4))) * ℓ
      ≤ C / L * (2 * τ ^ 2 * (1 / P) / Q) * (20 * τ * Z ^ 2 / L *
        ((Q * P / L) * τ ^ 9 * ℓ ^ 4 * (40091360 * A ^ 4 / a + 240 * Q ^ 2 * μ * A))) * ℓ := by
        gcongr
    _ = 40 * C * τ ^ 12 * ℓ ^ 5 * Z ^ 2 * (A ^ 4 / L ^ 3) * (40091360 * (1 / a) + 240 * y) := by
        rw [hy']; field_simp; try ring
    _ ≤ 40 * C * (Kτ * Z) ^ 12 * (Kℓ * Z) ^ 5 * Z ^ 2 * (A ^ 4 / L ^ 3) *
          (40091360 * (1 / V) + 240 * (5 * Z ^ 2 * K1 / V)) := by gcongr
    _ ≤ 40 * C * (Kτ * Z) ^ 12 * (Kℓ * Z) ^ 5 * Z ^ 2 * (A ^ 4 / L ^ 3) *
          (40091360 * (Z ^ 2 * K1 / V) + 240 * (5 * Z ^ 2 * K1 / V)) := by
        gcongr
        nlinarith [one_le_pow₀ hZ (n := 2)]
    _ = 1603702400 * C * Kτ ^ 12 * Kℓ ^ 5 * K1 * Z ^ 21 / V * (A ^ 4 / L ^ 3) := by
        field_simp; try ring
    _ ≤ 2000000000 * C * Kτ ^ 12 * Kℓ ^ 5 * K1 * Z ^ 21 / V * (A ^ 4 / L ^ 3) := by
        have h0 : (0 : ℝ) ≤ C * Kτ ^ 12 * Kℓ ^ 5 * K1 * Z ^ 21 / V * (A ^ 4 / L ^ 3) := by
          have : (0 : ℝ) ≤ K1 := by linarith
          positivity
        have e1 : 1603702400 * C * Kτ ^ 12 * Kℓ ^ 5 * K1 * Z ^ 21 / V * (A ^ 4 / L ^ 3)
            = 1603702400 * (C * Kτ ^ 12 * Kℓ ^ 5 * K1 * Z ^ 21 / V * (A ^ 4 / L ^ 3)) := by ring
        have e2 : 2000000000 * C * Kτ ^ 12 * Kℓ ^ 5 * K1 * Z ^ 21 / V * (A ^ 4 / L ^ 3)
            = 2000000000 * (C * Kτ ^ 12 * Kℓ ^ 5 * K1 * Z ^ 21 / V * (A ^ 4 / L ^ 3)) := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right (by norm_num) h0

end B17C

end DigitSums.H1.RedM
