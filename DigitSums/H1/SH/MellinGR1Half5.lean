import Mathlib

/-!
# Q13277, part 5: the arithmetic of the `κ/2` Type II bound (real inequalities)

`Z_bound`: with `M ≤ K`, `MK ≤ 2N`, `U ≤ M`, `W ≤ W0`, `W T ≤ CJ`, `α ≤ M Lg`, `β ≤ K Lg`:
`W (2M+4R²)α/R · (CLS (K + 8 s R² T) β / R) ≤ CLS Lg² (8 W0 N²/R² + 48 CJ s N √N + 16 W0 N²/U
  + 64 CJ s N R²)`.
-/
noncomputable section
namespace DigitSums.H1.SH.R1Half

theorem Z_bound {M K R s N U W W0 CJ T α β CLS Lg : ℝ}
    (hR : 0 < R) (hM : 0 < M) (hK : 0 < K) (hU : 0 < U) (hs : 0 ≤ s) (hT : 1 ≤ T) (hW : 0 ≤ W)
    (hWW : W ≤ W0) (hWT : W * T ≤ CJ) (hCJ : 0 ≤ CJ) (hα : 0 ≤ α) (hαM : α ≤ M * Lg) (hβ : 0 ≤ β)
    (hβK : β ≤ K * Lg) (hLg : 0 ≤ Lg) (hCLS : 0 ≤ CLS) (hMK : M ≤ K) (hMKN : M * K ≤ 2 * N)
    (hUM : U ≤ M) (hN : 1 ≤ N) :
    W * ((2 * M + 4 * R ^ 2) * α / R) * ((1 / R) * (CLS * (K + s * (2 * R) ^ 2 * (2 * T)) * β))
      ≤ CLS * Lg ^ 2 * (8 * W0 * N ^ 2 / R ^ 2 + 48 * CJ * s * N * Real.sqrt N
          + 16 * W0 * N ^ 2 / U + 64 * CJ * s * N * R ^ 2) := by
  have hW0 : 0 ≤ W0 := hW.trans hWW
  have hN0 : 0 < N := by linarith
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0.le
  -- step 1: rewrite
  have e1 : W * ((2 * M + 4 * R ^ 2) * α / R) * ((1 / R) * (CLS * (K + s * (2 * R) ^ 2 * (2 * T)) * β))
      = (CLS * (α * β) / R ^ 2) * (W * ((2 * M + 4 * R ^ 2) * (K + 8 * s * R ^ 2 * T))) := by
    field_simp; ring
  -- step 2: the polynomial
  have hP : W * ((2 * M + 4 * R ^ 2) * (K + 8 * s * R ^ 2 * T))
      ≤ 2 * M * K * W0 + 16 * M * s * R ^ 2 * CJ + 4 * R ^ 2 * K * W0 + 32 * s * R ^ 4 * CJ := by
    have e : W * ((2 * M + 4 * R ^ 2) * (K + 8 * s * R ^ 2 * T))
        = 2 * M * K * W + 16 * M * s * R ^ 2 * (W * T) + 4 * R ^ 2 * K * W + 32 * s * R ^ 4 * (W * T) := by ring
    rw [e]
    have a1 : 2 * M * K * W ≤ 2 * M * K * W0 := mul_le_mul_of_nonneg_left hWW (by positivity)
    have a2 : 16 * M * s * R ^ 2 * (W * T) ≤ 16 * M * s * R ^ 2 * CJ := mul_le_mul_of_nonneg_left hWT (by positivity)
    have a3 : 4 * R ^ 2 * K * W ≤ 4 * R ^ 2 * K * W0 := mul_le_mul_of_nonneg_left hWW (by positivity)
    have a4 : 32 * s * R ^ 4 * (W * T) ≤ 32 * s * R ^ 4 * CJ := mul_le_mul_of_nonneg_left hWT (by positivity)
    linarith
  have hαβ : α * β ≤ M * K * Lg ^ 2 := by
    calc α * β ≤ (M * Lg) * (K * Lg) := mul_le_mul hαM hβK hβ (by positivity)
      _ = M * K * Lg ^ 2 := by ring
  rw [e1]
  have hP0 : 0 ≤ 2 * M * K * W0 + 16 * M * s * R ^ 2 * CJ + 4 * R ^ 2 * K * W0 + 32 * s * R ^ 4 * CJ := by positivity
  calc (CLS * (α * β) / R ^ 2) * (W * ((2 * M + 4 * R ^ 2) * (K + 8 * s * R ^ 2 * T)))
      ≤ (CLS * (M * K * Lg ^ 2) / R ^ 2) * (2 * M * K * W0 + 16 * M * s * R ^ 2 * CJ + 4 * R ^ 2 * K * W0 + 32 * s * R ^ 4 * CJ) := by
        refine mul_le_mul ?_ hP (by positivity) (by positivity)
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) hCLS
    _ = CLS * Lg ^ 2 * (2 * W0 * (M * K) ^ 2 / R ^ 2 + 16 * CJ * s * (M ^ 2 * K) + 4 * W0 * (M * K ^ 2)
          + 32 * CJ * s * (M * K) * R ^ 2) := by field_simp
    _ ≤ _ := by
        have hM2 : M ^ 2 ≤ 2 * N := by nlinarith
        have hMs : M ≤ Real.sqrt 2 * Real.sqrt N := by
          rw [← Real.sqrt_mul (by norm_num)]
          exact Real.le_sqrt_of_sq_le (by nlinarith)
        have hr2 : Real.sqrt 2 ≤ 3 / 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hM1 : M ≤ 3 / 2 * Real.sqrt N := hMs.trans (by nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg N])
        have hKU : K * U ≤ 2 * N := by nlinarith
        have t1 : 2 * W0 * (M * K) ^ 2 / R ^ 2 ≤ 8 * W0 * N ^ 2 / R ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have : (M * K) ^ 2 ≤ (2 * N) ^ 2 := pow_le_pow_left₀ (by positivity) hMKN 2
          nlinarith
        have t2 : 16 * CJ * s * (M ^ 2 * K) ≤ 48 * CJ * s * N * Real.sqrt N := by
          have : M ^ 2 * K = M * (M * K) := by ring
          have h3 : M * (M * K) ≤ (3 / 2 * Real.sqrt N) * (2 * N) :=
            mul_le_mul hM1 hMKN (by positivity) (by positivity)
          nlinarith [mul_nonneg hCJ hs]
        have t3 : 4 * W0 * (M * K ^ 2) ≤ 16 * W0 * N ^ 2 / U := by
          rw [le_div_iff₀ hU]
          have : M * K ^ 2 * U ≤ 4 * N ^ 2 := by
            have h4 : M * K ^ 2 * U = (M * K) * (K * U) := by ring
            rw [h4]
            calc (M * K) * (K * U) ≤ (2 * N) * (2 * N) := mul_le_mul hMKN hKU (by positivity) (by positivity)
              _ = 4 * N ^ 2 := by ring
          calc 4 * W0 * (M * K ^ 2) * U = 4 * W0 * (M * K ^ 2 * U) := by ring
            _ ≤ 4 * W0 * (4 * N ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
            _ = 16 * W0 * N ^ 2 := by ring
        have t4 : 32 * CJ * s * (M * K) * R ^ 2 ≤ 64 * CJ * s * N * R ^ 2 := by
          have : 0 ≤ CJ * s * R ^ 2 := by positivity
          nlinarith
        have : 0 ≤ CLS * Lg ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this

end DigitSums.H1.SH.R1Half

#print axioms DigitSums.H1.SH.R1Half.Z_bound
