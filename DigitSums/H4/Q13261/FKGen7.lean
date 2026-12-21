import Mathlib
import DigitSums.H4.Q13261.FKFinal
import DigitSums.H4.Q13261.FKGen1
import DigitSums.H4.Q13261.FKGen2
import DigitSums.H4.Q13261.FKGen3
import DigitSums.H4.Q13261.FKGen4
import DigitSums.H4.Q13261.FKGen5
import DigitSums.H4.Q13261.FKGen6

/-!
# Q13313 / FKGen7: Fejér–Khintchine for an arbitrary finite measure on `[0,1)`, with the equality edge
`8 r M E² ≤ I_2` (non-strict), and part (i) `I_2 ≤ 4 s_2`.
-/

namespace Q13313

open MeasureTheory Finset Filter Topology

lemma second_of_first (r : ℕ) (hr : 1 ≤ r) (I2 I2r : ℝ) (hI20 : 0 ≤ I2)
    (h1 : (2 / 5) * (r.factorial : ℝ) * (I2 / (8 * (⌈4 * Real.sqrt r⌉₊ : ℕ))) ^ r ≤ I2r) :
    ((1 / 18) * Real.sqrt (Real.sqrt r) * Real.sqrt I2) ^ (2 * r) ≤ I2r := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set s := Real.sqrt r with hs
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hrR
  have hs2 : s ^ 2 = r := Real.sq_sqrt (by linarith)
  set M : ℕ := ⌈4 * s⌉₊ with hMdef
  have hMge : 4 * s ≤ M := Nat.le_ceil _
  have hMlt : (M : ℝ) < 4 * s + 1 := Nat.ceil_lt_add_one (by linarith)
  have hMposR : (0 : ℝ) < M := by linarith
  have hLHS : ((1 / 18) * Real.sqrt s * Real.sqrt I2) ^ (2 * r) = (1 / 18) ^ (2 * r) * s ^ r * I2 ^ r := by
    rw [mul_pow, mul_pow, pow_mul (Real.sqrt s), pow_mul (Real.sqrt I2), Real.sq_sqrt (by linarith),
      Real.sq_sqrt hI20]
  rw [hLHS]
  refine le_trans ?_ h1
  have hM5 : (8 * (M : ℝ)) ≤ 40 * s := by linarith
  have hfac := factorial_ge r
  have key : (1 / 18 : ℝ) ^ (2 * r) * s ^ r * (8 * M) ^ r ≤ (2 / 5) * (r.factorial : ℝ) := by
    have e1 : (1 / 18 : ℝ) ^ (2 * r) * s ^ r * (8 * M) ^ r ≤ (1 / 18 : ℝ) ^ (2 * r) * s ^ r * (40 * s) ^ r := by
      gcongr
    have e2 : (1 / 18 : ℝ) ^ (2 * r) * s ^ r * (40 * s) ^ r = (40 / 324 * r) ^ r := by
      rw [pow_mul, ← mul_pow, ← mul_pow]
      congr 1
      nlinarith [hs2]
    have e3 : (40 / 324 * (r : ℝ)) ^ r = (10 / 27) ^ r * ((r : ℝ) / 3) ^ r := by
      rw [← mul_pow]; congr 1; ring
    have e4 : (10 / 27 : ℝ) ^ r ≤ 2 / 5 := by
      calc (10 / 27 : ℝ) ^ r ≤ (10 / 27) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
        _ ≤ 2 / 5 := by norm_num
    calc _ ≤ (40 / 324 * (r : ℝ)) ^ r := e1.trans (le_of_eq e2)
      _ = (10 / 27) ^ r * ((r : ℝ) / 3) ^ r := e3
      _ ≤ (2 / 5) * (r.factorial : ℝ) := by
          apply mul_le_mul e4 hfac (by positivity) (by norm_num)
  have hpos : (0 : ℝ) < (8 * M) ^ r := by positivity
  calc (1 / 18 : ℝ) ^ (2 * r) * s ^ r * I2 ^ r
      = (I2 ^ r / (8 * M) ^ r) * ((1 / 18 : ℝ) ^ (2 * r) * s ^ r * (8 * M) ^ r) := by
        field_simp
    _ ≤ (I2 ^ r / (8 * M) ^ r) * ((2 / 5) * (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left key (div_nonneg (pow_nonneg hI20 r) hpos.le)
    _ = 2 / 5 * (r.factorial : ℝ) * (I2 / (8 * M)) ^ r := by rw [div_pow]; ring

theorem FK_general_le (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0)
    (H : ℕ) [NeZero H] (r : ℕ) (hr : 1 ≤ r) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ k : Fin H, μ.real (Set.Ico ((k : ℝ) / H) (((k : ℝ) + 1) / H)) ≤ E)
    (hdisp : 8 * (r : ℝ) * (⌈4 * Real.sqrt r⌉₊ : ℕ) * E ^ 2 ≤ ImomG μ H 1) :
    (2 / 5) * (r.factorial : ℝ) * (ImomG μ H 1 / (8 * (⌈4 * Real.sqrt r⌉₊ : ℕ))) ^ r ≤ ImomG μ H r ∧
    ((1 / 18) * Real.sqrt (Real.sqrt r) * Real.sqrt (ImomG μ H 1)) ^ (2 * r) ≤ ImomG μ H r := by
  have hH : 1 ≤ H := Nat.pos_of_ne_zero (NeZero.ne H)
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set M : ℕ := ⌈4 * Real.sqrt r⌉₊ with hM
  have hs1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr hrR
  have hMge : 4 * Real.sqrt r ≤ M := Nat.le_ceil _
  have hMposR : (0 : ℝ) < M := by linarith
  have hMpos : 0 < M := by exact_mod_cast hMposR
  have : NeZero M := ⟨hMpos.ne'⟩
  have hM16 : (16 : ℝ) * r ≤ (M : ℝ) ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ r by linarith)
    nlinarith
  have t1 := tend_Imom μ hs H 1
  have tr := tend_Imom μ hs H r
  have n1 : 0 ≤ ImomG μ H 1 := ge_of_tendsto' t1 fun K => Imom_nonneg hH 1 _ _
  have nr : 0 ≤ ImomG μ H r := ge_of_tendsto' tr fun K => Imom_nonneg hH r _ _
  have first : (2 / 5) * (r.factorial : ℝ) * (ImomG μ H 1 / (8 * M)) ^ r ≤ ImomG μ H r := by
    rcases n1.eq_or_lt with h0 | hpos
    · rw [← h0]; simp [zero_pow (by omega : r ≠ 0)]; exact nr
    · set a := ImomG μ H 1 / (8 * M) with ha
      have hapos : 0 < a := by positivity
      have hηt : Tendsto (fun K : ℕ => max 0 (ImomG μ H 1 - Imom H 1 (gm μ (H * (K + 1))) (gx (H * (K + 1)))) / (8 * M))
          atTop (𝓝 0) := by
        have := ((tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := ImomG μ H 1)).sub t1)).div_const (8 * (M : ℝ))
        simpa using this
      set η : ℕ → ℝ := fun K => max 0 (ImomG μ H 1 - Imom H 1 (gm μ (H * (K + 1))) (gx (H * (K + 1)))) / (8 * M)
        with hη
      have tL : Tendsto (fun K : ℕ => Imom H 1 (gm μ (H * (K + 1))) (gx (H * (K + 1))) / (8 * M) - η K)
          atTop (𝓝 a) := by
        have := (t1.div_const (8 * (M : ℝ))).sub hηt
        simpa using this
      have ev : ∀ᶠ K : ℕ in atTop,
          (2 / 5) * (r.factorial : ℝ) * (Imom H 1 (gm μ (H * (K + 1))) (gx (H * (K + 1))) / (8 * M) - η K) ^ r ≤
            Imom H r (gm μ (H * (K + 1))) (gx (H * (K + 1))) := by
        filter_upwards [tL.eventually (lt_mem_nhds hapos)] with K hK
        have hη0 : 0 ≤ η K := div_nonneg (le_max_left _ _) (by positivity)
        refine partII_eta (H := H) (M := M) (ι := Fin (H * (K + 1))) r (gm μ (H * (K + 1)))
          (gx (H * (K + 1))) (fun j => measureReal_nonneg) (gx_nonneg_lt _) E hE0
          (fun k => by rw [arcMass_gen μ hs H K (H * (K + 1)) rfl k]; exact hE k) hM16 (η K) hη0
          (by linarith) ?_
        have h8 : 8 * (M : ℝ) * η K = max 0 (ImomG μ H 1 - Imom H 1 (gm μ (H * (K + 1))) (gx (H * (K + 1)))) := by
          simp only [hη]; field_simp
        rw [h8]
        have := le_max_right 0 (ImomG μ H 1 - Imom H 1 (gm μ (H * (K + 1))) (gx (H * (K + 1))))
        linarith
      refine le_of_tendsto_of_tendsto ?_ tr ev
      exact (tL.pow r).const_mul _
  exact ⟨first, second_of_first r hr _ _ n1 first⟩

end Q13313
