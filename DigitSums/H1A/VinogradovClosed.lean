import Mathlib
import DigitSums.H1A.VinogradovInterval
/-!
# Closed form of the explicit minor-arc bound (Q9117 persist round)

`vinogradov_closed`: for `N, U, V ≥ 1`, `v ≥ 2`, with `D = ⌊log₂ N⌋ + 1`, `H_v = Σ_{k≤v} 1/(k+1)`,
`minorRHS N U V v ≤ U log U + D (2 log N + log UV)(20N/v + 24 UV H_v + 4v H_v)
   + D √(2N log²N · Hs(2N)³ · (10N/V + 24N/v + 48(N/U) H_v + 8v H_v))`.
With `U = V = N^{2/5}` this is `≪ (N v^{-1/2} + N^{4/5} + (Nv)^{1/2}) (log 2N)^{7/2}` times
the harmonic factors, which is Vinogradov's bound.
-/

namespace H1AVinogradov

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
  H1AVaughan H1ADivisor
open scoped BigOperators

noncomputable section

theorem Hs_mono {A B : ℕ} (h : A ≤ B) : Hs A ≤ Hs B :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) fun _ _ _ => by positivity

/-- `H_v = Σ_{k≤v} 1/(k+1)`. -/
def Hv (v : ℕ) : ℝ := ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)

theorem Hv_nonneg (v : ℕ) : 0 ≤ Hv v := sum_nonneg fun _ _ => by positivity

/-- `⌊2B / ⌊v/2⌋⌋ ≤ 6B/v`. -/
theorem q_le (B v : ℕ) (hv : 2 ≤ v) :
    (((2 * B) / (v / 2) : ℕ) : ℝ) ≤ 6 * B / v := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have h1 : ((((2 * B) / (v / 2)) : ℕ) : ℝ) ≤ ((2 * B : ℕ) : ℝ) / ((v / 2 : ℕ) : ℝ) :=
    Nat.cast_div_le
  have h2 : (v : ℝ) ≤ 3 * ((v / 2 : ℕ) : ℝ) := by
    have : v ≤ 3 * (v / 2) := by omega
    exact_mod_cast this
  have h3 : (0 : ℝ) < ((v / 2 : ℕ) : ℝ) := by
    have : 0 < v / 2 := by omega
    exact_mod_cast this
  refine le_trans h1 ?_
  rw [div_le_div_iff₀ h3 hvR]
  push_cast
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  nlinarith

theorem divK_mul_le (N B : ℕ) : ((N / B : ℕ) : ℝ) * B ≤ N := by
  have : N / B * B ≤ N := Nat.div_mul_le_self _ _
  exact_mod_cast this

/-- Per-block Type I size. -/
theorem blockI_le (N v j : ℕ) (hv : 2 ≤ v) :
    blockI N v j ≤ 20 * N / v + 24 * 2 ^ j * Hv v + 4 * v * Hv v := by
  have hH := Hv_nonneg v
  unfold blockI
  rw [show (∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)) = Hv v from rfl]
  have hvR : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  split_ifs with h4
  · have : 0 ≤ 20 * (N : ℝ) / v := by positivity
    have : 0 ≤ 24 * (2 : ℝ) ^ j * Hv v := by positivity
    linarith
  · set q : ℝ := (((2 * 2 ^ j) / (v / 2) : ℕ) : ℝ) with hqdef
    set K : ℝ := ((N / 2 ^ j : ℕ) : ℝ) with hKdef
    have hq : q ≤ 6 * 2 ^ j / v := by
      have := q_le (2 ^ j) v hv; push_cast at this; exact this
    have hq0 : 0 ≤ q := Nat.cast_nonneg _
    have hK0 : 0 ≤ K := Nat.cast_nonneg _
    have hKB : K * 2 ^ j ≤ N := by
      have := divK_mul_le N (2 ^ j); push_cast at this; exact this
    have h4' : (v : ℝ) < 4 * 2 ^ j := by
      have : v < 4 * 2 ^ j := by omega
      exact_mod_cast this
    have hKv : K ≤ 4 * N / v := by
      rw [le_div_iff₀ hvR]; nlinarith
    have hqK : q * K ≤ 6 * N / v := by
      calc q * K ≤ 6 * 2 ^ j / v * K := mul_le_mul_of_nonneg_right hq hK0
        _ = 6 * (K * 2 ^ j) / v := by ring
        _ ≤ 6 * N / v := by gcongr
    have hqH : q * (4 * v * Hv v) ≤ 24 * 2 ^ j * Hv v := by
      calc q * (4 * v * Hv v) ≤ 6 * 2 ^ j / v * (4 * v * Hv v) :=
            mul_le_mul_of_nonneg_right hq (by positivity)
        _ = 24 * 2 ^ j * Hv v := by field_simp; ring
    have e : (q + 1) * (2 * K + 4 * v * Hv v) =
        2 * (q * K) + q * (4 * v * Hv v) + 2 * K + 4 * v * Hv v := by ring
    have e1 : 4 * (N : ℝ) / v = 4 * (N / v) := by ring
    have e2 : 6 * (N : ℝ) / v = 6 * (N / v) := by ring
    have e3 : 20 * (N : ℝ) / v = 20 * (N / v) := by ring
    rw [e, e3]; rw [e1] at hKv; rw [e2] at hqK
    linarith

/-- Per-block Type II size on the sharp range. -/
theorem typeII_term_le (N U V v j : ℕ) (hv : 2 ≤ v) (hU : 1 ≤ U) (hV : 1 ≤ V) (hj : 2 ^ j ≤ N)
    (hc : V + 1 < 2 * 2 ^ j ∧ U < N / 2 ^ j) :
    Real.sqrt (((N / 2 ^ j : ℕ) : ℝ) * Real.log ((N / 2 ^ j : ℕ) : ℝ) ^ 2 *
      (((2 * 2 ^ j : ℕ) : ℝ) * Hs (2 * 2 ^ j) ^ 3) *
      (((N / 2 ^ j : ℕ) : ℝ) + 2 * ((((2 * 2 ^ j) / (v / 2) : ℕ) + 1 : ℝ) *
        (2 * ((N / 2 ^ j : ℕ) : ℝ) + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1))))) ≤
    Real.sqrt (2 * N * Real.log N ^ 2 * Hs (2 * N) ^ 3 *
      (10 * N / V + 24 * N / v + 48 * (N / U) * Hv v + 8 * v * Hv v)) := by
  rw [show (∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)) = Hv v from rfl]
  have hH := Hv_nonneg v
  have hvR : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hUR : (0 : ℝ) < U := by exact_mod_cast (show 0 < U by omega)
  have hVR : (0 : ℝ) < V := by exact_mod_cast (show 0 < V by omega)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  set q : ℝ := (((2 * 2 ^ j) / (v / 2) : ℕ) : ℝ) with hqdef
  set K : ℝ := ((N / 2 ^ j : ℕ) : ℝ) with hKdef
  have hq : q ≤ 6 * 2 ^ j / v := by
    have := q_le (2 ^ j) v hv; push_cast at this; exact this
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) < 2 ^ j := by positivity
  have hKB : K * 2 ^ j ≤ N := by
    have := divK_mul_le N (2 ^ j); push_cast at this; exact this
  -- K ≤ 2N/V and 2^j ≤ N/U
  have hVB : (V : ℝ) + 1 ≤ 2 * 2 ^ j := by
    have : V + 1 ≤ 2 * 2 ^ j := le_of_lt hc.1
    exact_mod_cast this
  have hKV : K * V ≤ 2 * N := by nlinarith
  have hUK : (U : ℝ) ≤ K := by
    have : U ≤ N / 2 ^ j := le_of_lt hc.2
    rw [hKdef]; exact_mod_cast this
  have hBU : (2 : ℝ) ^ j * U ≤ N := by nlinarith
  have hKV' : K ≤ 2 * N / V := by rw [le_div_iff₀ hVR]; linarith
  have hBU' : (2 : ℝ) ^ j ≤ N / U := by rw [le_div_iff₀ hUR]; linarith
  have hqK : q * K ≤ 6 * N / v := by
    calc q * K ≤ 6 * 2 ^ j / v * K := mul_le_mul_of_nonneg_right hq hK0
      _ = 6 * (K * 2 ^ j) / v := by ring
      _ ≤ 6 * N / v := by gcongr
  have hqH : q * (4 * v * Hv v) ≤ 24 * (N / U) * Hv v := by
    calc q * (4 * v * Hv v) ≤ 6 * 2 ^ j / v * (4 * v * Hv v) :=
          mul_le_mul_of_nonneg_right hq (by positivity)
      _ = 24 * 2 ^ j * Hv v := by field_simp; ring
      _ ≤ 24 * (N / U) * Hv v := by gcongr
  have hinner : K + 2 * ((q + 1) * (2 * K + 4 * v * Hv v)) ≤
      10 * N / V + 24 * N / v + 48 * (N / U) * Hv v + 8 * v * Hv v := by
    have e : K + 2 * ((q + 1) * (2 * K + 4 * v * Hv v)) =
        5 * K + 4 * (q * K) + 2 * (q * (4 * v * Hv v)) + 8 * v * Hv v := by ring
    have e1 : 10 * (N : ℝ) / V = 5 * (2 * N / V) := by ring
    have e2 : 24 * (N : ℝ) / v = 4 * (6 * N / v) := by ring
    rw [e, e1, e2]
    linarith
  have hinner0 : 0 ≤ K + 2 * ((q + 1) * (2 * K + 4 * v * Hv v)) := by positivity
  apply Real.sqrt_le_sqrt
  have hlogK0 : 0 ≤ Real.log K := Real.log_natCast_nonneg _
  have hlogK : Real.log K ≤ Real.log N := log_nat_monotone (Nat.div_le_self N (2 ^ j))
  have hlog2 : Real.log K ^ 2 ≤ Real.log N ^ 2 := by nlinarith
  have hHs0 : 0 ≤ Hs (2 * 2 ^ j) := Hs_nonneg _
  have hHs : Hs (2 * 2 ^ j) ^ 3 ≤ Hs (2 * N) ^ 3 :=
    pow_le_pow_left₀ hHs0 (Hs_mono (by omega)) 3
  have hKB2 : K * ((2 * 2 ^ j : ℕ) : ℝ) ≤ 2 * N := by push_cast; nlinarith
  have e : K * Real.log K ^ 2 * (((2 * 2 ^ j : ℕ) : ℝ) * Hs (2 * 2 ^ j) ^ 3) *
      (K + 2 * ((q + 1) * (2 * K + 4 * v * Hv v))) =
      (K * ((2 * 2 ^ j : ℕ) : ℝ)) * Real.log K ^ 2 * Hs (2 * 2 ^ j) ^ 3 *
      (K + 2 * ((q + 1) * (2 * K + 4 * v * Hv v))) := by ring
  rw [e]
  have hA0 : 0 ≤ K * ((2 * 2 ^ j : ℕ) : ℝ) := by positivity
  refine mul_le_mul (mul_le_mul (mul_le_mul hKB2 hlog2 (sq_nonneg _) (by positivity))
    hHs (pow_nonneg hHs0 3) (by positivity)) hinner hinner0 ?_
  exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (pow_nonneg (Hs_nonneg _) 3)

/-- **Closed form of the minor-arc bound.** -/
theorem vinogradov_closed (N U V v : ℕ) (hN : 1 ≤ N) (hU : 1 ≤ U) (hV : 1 ≤ V) (hv : 2 ≤ v) :
    minorRHS N U V v ≤ U * Real.log U
      + (Nat.log 2 N + 1 : ℕ) * ((2 * Real.log N + Real.log ((U * V : ℕ) : ℝ)) *
          (20 * N / v + 24 * ((U * V : ℕ) : ℝ) * Hv v + 4 * v * Hv v))
      + (Nat.log 2 N + 1 : ℕ) * Real.sqrt (2 * N * Real.log N ^ 2 * Hs (2 * N) ^ 3 *
          (10 * N / V + 24 * N / v + 48 * (N / U) * Hv v + 8 * v * Hv v)) := by
  have hH := Hv_nonneg v
  have hvR : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hlogUV : 0 ≤ Real.log ((U * V : ℕ) : ℝ) := Real.log_natCast_nonneg _
  set X : ℝ := 20 * N / v + 24 * ((U * V : ℕ) : ℝ) * Hv v + 4 * v * Hv v with hX
  have hX0 : 0 ≤ X := by positivity
  have hVUV : V ≤ U * V := Nat.le_mul_of_pos_left V (by omega)
  have hbI : ∀ j, 2 ^ j ≤ U * V → blockI N v j ≤ X := fun j hj => by
    refine le_trans (blockI_le N v j hv) ?_
    have : ((2 : ℝ) ^ j) ≤ ((U * V : ℕ) : ℝ) := by exact_mod_cast hj
    have : 24 * (2 : ℝ) ^ j * Hv v ≤ 24 * ((U * V : ℕ) : ℝ) * Hv v := by gcongr
    linarith
  have h1 : ∑ j ∈ range (Nat.log 2 N + 1),
      (if 2 ^ j ≤ V then 2 * Real.log N * blockI N v j else 0) ≤
      (Nat.log 2 N + 1 : ℕ) * (2 * Real.log N * X) := by
    have := sum_le_card_nsmul (range (Nat.log 2 N + 1))
      (fun j => if 2 ^ j ≤ V then 2 * Real.log N * blockI N v j else 0) (2 * Real.log N * X)
      (fun j _ => by
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left (hbI j (le_trans h hVUV)) (by positivity)
        · positivity)
    rwa [card_range, nsmul_eq_mul] at this
  have h2 : ∑ j ∈ range (Nat.log 2 N + 1),
      (if 2 ^ j ≤ U * V then Real.log ((U * V : ℕ) : ℝ) * blockI N v j else 0) ≤
      (Nat.log 2 N + 1 : ℕ) * (Real.log ((U * V : ℕ) : ℝ) * X) := by
    have := sum_le_card_nsmul (range (Nat.log 2 N + 1))
      (fun j => if 2 ^ j ≤ U * V then Real.log ((U * V : ℕ) : ℝ) * blockI N v j else 0)
      (Real.log ((U * V : ℕ) : ℝ) * X)
      (fun j _ => by
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left (hbI j h) hlogUV
        · positivity)
    rwa [card_range, nsmul_eq_mul] at this
  have h3 : typeIIBoundSharp N U V v ≤ (Nat.log 2 N + 1 : ℕ) *
      Real.sqrt (2 * N * Real.log N ^ 2 * Hs (2 * N) ^ 3 *
        (10 * N / V + 24 * N / v + 48 * (N / U) * Hv v + 8 * v * Hv v)) := by
    unfold typeIIBoundSharp
    refine le_trans (sum_le_card_nsmul _ _ (Real.sqrt (2 * N * Real.log N ^ 2 * Hs (2 * N) ^ 3 *
        (10 * N / V + 24 * N / v + 48 * (N / U) * Hv v + 8 * v * Hv v))) fun j hj => ?_)
      (le_of_eq (by rw [card_range, nsmul_eq_mul]))
    beta_reduce
    split_ifs with h
    · have hjN : 2 ^ j ≤ N := by
        have hj' : j ≤ Nat.log 2 N := Nat.lt_succ_iff.mp (mem_range.mp hj)
        exact le_trans (Nat.pow_le_pow_right (by norm_num) hj')
          (Nat.pow_log_le_self 2 (by omega))
      exact typeII_term_le N U V v j hv hU hV hjN h
    · exact Real.sqrt_nonneg _
  unfold minorRHS
  have e : ((Nat.log 2 N + 1 : ℕ) : ℝ) * ((2 * Real.log N + Real.log ((U * V : ℕ) : ℝ)) * X) =
      ((Nat.log 2 N + 1 : ℕ) : ℝ) * (2 * Real.log N * X) +
        ((Nat.log 2 N + 1 : ℕ) : ℝ) * (Real.log ((U * V : ℕ) : ℝ) * X) := by ring
  rw [e]
  linarith

end

end H1AVinogradov

#print axioms H1AVinogradov.vinogradov_closed
