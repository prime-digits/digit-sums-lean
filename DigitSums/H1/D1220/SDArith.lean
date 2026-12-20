import DigitSums.H1.D1220.SDCyl

/-!
# D1220 / prop:struct-decomp: exponent bookkeeping (choice of `k`, absorbing constants)

Elementary real-power inequalities used to pass from the descent's output (paper form:
`M ≪ n^{m_i k}`, `u ≤ n^{-cK_i k/2}` with `cK_i/4 > m_i + 3`, light mass `n^{O(k)}`,
`K_0 = k' log n`) to the exact bounds of `D1220.B3.Node_StructDecomp`.
-/

namespace D1220.SD

open scoped BigOperators Classical
open Finset Real

lemma kappaQ1_pos {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) : 0 < D1220.B3.kappaQ1 b ε := by
  have hl : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  unfold D1220.B3.kappaQ1
  apply lt_min
  · apply div_pos _ (by positivity)
    exact lt_min (by norm_num) (by positivity)
  · exact lt_min (by norm_num) (by positivity)

lemma kappaQ1_le (b : ℕ) (ε : ℝ) : D1220.B3.kappaQ1 b ε ≤ 1 / 100 := by
  unfold D1220.B3.kappaQ1
  exact le_trans (min_le_right _ _) (min_le_left _ _)

lemma collar_pos {b n : ℕ} (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) (hn : 1 ≤ n) :
    1 ≤ D1220.B3.collar b ε n := by
  unfold D1220.B3.collar
  apply Nat.one_le_iff_ne_zero.2
  rw [Ne, Nat.ceil_eq_zero, not_le]
  exact mul_pos (kappaQ1_pos hb hε) (by exact_mod_cast hn)

lemma two_collar_le {b n : ℕ} (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) (hn : 3 ≤ n) :
    2 * D1220.B3.collar b ε n ≤ n := by
  unfold D1220.B3.collar
  have h0 : 0 ≤ D1220.B3.kappaQ1 b ε * n :=
    mul_nonneg (kappaQ1_pos hb hε).le (Nat.cast_nonneg _)
  have h1 := Nat.ceil_lt_add_one h0
  have h2 : D1220.B3.kappaQ1 b ε * n ≤ (1 / 100) * n :=
    mul_le_mul_of_nonneg_right (kappaQ1_le b ε) (Nat.cast_nonneg _)
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have : (2 * ⌈D1220.B3.kappaQ1 b ε * n⌉₊ : ℝ) < n + 1 := by nlinarith
  have : 2 * ⌈D1220.B3.kappaQ1 b ε * n⌉₊ < n + 1 := by exact_mod_cast this
  omega

lemma collar_le {b n : ℕ} (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) (hn : 1 ≤ n) :
    D1220.B3.collar b ε n ≤ n := by
  unfold D1220.B3.collar
  apply Nat.ceil_le.2
  have := kappaQ1_le b ε
  have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- High parts: `M ≤ n^{mk+1}`, `u ≤ n^{-2(m+3)k}`, `k ≥ A'+1` give `M u^{1/2} ≤ n^{-A'}`. -/
lemma high_bound {n : ℕ} (hn : 1 ≤ n) {M u m k A' : ℝ} (hM0 : 0 ≤ M) (hu0 : 0 ≤ u)
    (hM : M ≤ (n : ℝ) ^ (m * k + 1)) (hu : u ≤ (n : ℝ) ^ (-(2 * (m + 3) * k)))
    (hk : A' + 1 ≤ k) (hk0 : 0 ≤ k) (hm : 0 ≤ m) :
    M * u ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ (-A') := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu' : u ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ (-((m + 3) * k)) := by
    calc u ^ ((1 : ℝ) / 2) ≤ ((n : ℝ) ^ (-(2 * (m + 3) * k))) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow hu0 hu (by norm_num)
      _ = (n : ℝ) ^ (-((m + 3) * k)) := by
          rw [← Real.rpow_mul hn0.le]; congr 1; ring
  calc M * u ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ (m * k + 1) * (n : ℝ) ^ (-((m + 3) * k)) :=
        mul_le_mul hM hu' (by positivity) (by positivity)
    _ = (n : ℝ) ^ (1 - 3 * k) := by rw [← Real.rpow_add hn0]; congr 1; ring
    _ ≤ (n : ℝ) ^ (-A') := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

lemma rpow_mono_exp {n : ℕ} (hn : 1 ≤ n) {a c : ℝ} (h : a ≤ c) :
    (n : ℝ) ^ a ≤ (n : ℝ) ^ c :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h

/-- Light part: `b^{K_1} · Mass ≤ n^{Kc log b + Cl k}` when `K_1 ≤ Kc log n`, `Mass ≤ n^{Cl k}`. -/
lemma light_bound {b n K1 : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) {Kc Mass e : ℝ}
    (hK1 : (K1 : ℝ) ≤ Kc * Real.log n) (hM0 : 0 ≤ Mass) (hM : Mass ≤ (n : ℝ) ^ e) :
    (b : ℝ) ^ K1 * Mass ≤ (n : ℝ) ^ (Kc * Real.log b + e) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : (b : ℝ) ^ K1 ≤ (n : ℝ) ^ (Kc * Real.log b) := by
    rw [← Real.rpow_natCast]
    calc (b : ℝ) ^ (K1 : ℝ) ≤ (b : ℝ) ^ (Kc * Real.log n) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hb) hK1
      _ = (n : ℝ) ^ (Kc * Real.log b) := by
          rw [Real.rpow_def_of_pos hb0, Real.rpow_def_of_pos hn0]; congr 1; ring
  rw [Real.rpow_add hn0]
  exact mul_le_mul h1 hM hM0 (by positivity)

/-- Bounded `n`: `b^{n-c} ≤ n^{Kc log b + e}` when `c ≥ 1`, `n < Nst ≤ Kc log 2`, `e ≥ 0`. -/
lemma small_mass_bound {b n c Nst : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hc : 1 ≤ c) (hnN : n < Nst)
    {Kc e : ℝ} (hKc : (Nst : ℝ) ≤ Kc * Real.log 2) (he : 0 ≤ e) :
    (b : ℝ) ^ (n - c) ≤ (n : ℝ) ^ (Kc * Real.log b + e) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hlb : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb)
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · have : n - c = 0 := by omega
    rw [this, pow_zero]
    exact Real.one_le_rpow (by exact_mod_cast hn) (by
      have hKc0 : 0 ≤ Kc := by
        by_contra hneg; push_neg at hneg
        have : Kc * Real.log 2 < 0 := mul_neg_of_neg_of_pos hneg (Real.log_pos (by norm_num))
        have : (0 : ℝ) ≤ Nst := Nat.cast_nonneg _
        linarith
      positivity)
  · have hl2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast h2)
    have hKc0 : 0 ≤ Kc := by
      by_contra hneg; push_neg at hneg
      have : Kc * Real.log 2 < 0 := mul_neg_of_neg_of_pos hneg (Real.log_pos (by norm_num))
      have : (0 : ℝ) ≤ Nst := Nat.cast_nonneg _
      linarith
    calc (b : ℝ) ^ (n - c) ≤ (b : ℝ) ^ Nst :=
          pow_le_pow_right₀ (by exact_mod_cast hb) (by omega)
      _ = Real.exp (Nst * Real.log b) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb0]; ring_nf
      _ ≤ Real.exp (Real.log n * (Kc * Real.log b)) := by
          apply Real.exp_le_exp.2
          have : (Nst : ℝ) ≤ Kc * Real.log n :=
            le_trans hKc (mul_le_mul_of_nonneg_left hl2 hKc0)
          nlinarith
      _ = (n : ℝ) ^ (Kc * Real.log b) := by rw [Real.rpow_def_of_pos hn0]
      _ ≤ (n : ℝ) ^ (Kc * Real.log b + e) := rpow_mono_exp hn (by linarith)

/-- `K_0 ≤ k' log n` gives `K_0 + 1 ≤ (k'+2) log n` for `n ≥ 2`. -/
lemma K0_bound {n K0 : ℕ} (hn : 2 ≤ n) {k' : ℝ} (hk' : 0 ≤ k')
    (hK0 : (K0 : ℝ) ≤ k' * Real.log n) : ((K0 + 1 : ℕ) : ℝ) ≤ (k' + 2) * Real.log n := by
  have hl : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  push_cast; nlinarith

lemma norm_polyCellTest_le (b r nv t : ℕ) (Q : MvPolynomial (Fin nv) ℤ)
    (Qs : Fin t → MvPolynomial (Fin nv) ℤ) (vs : Fin t → ℤ) (m : ℕ) :
    ‖SpecB1B5.polyCellTest b r nv t Q Qs vs m‖ ≤ 1 := by
  unfold SpecB1B5.polyCellTest
  split_ifs
  · rw [ePhase_eq_ee, DigitSums.H1.EndBlock.norm_ee]
  · simp

end D1220.SD
