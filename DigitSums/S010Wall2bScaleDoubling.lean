import Mathlib

/-!
# S010 Wall #2b — Formalization of `Theorem W2b-SCALE-DOUBLING` & `R422` Item 1 (Karamata Core)

Machine-verifies the exact algebraic and analytic core of:
1. `Theorem W2b-SCALE-DOUBLING` (`wall2b_scale_doubling_and_bernstein_nogo.md` §1):
   - `scale_doubling_modular_nonvanishing`: for `q ≥ 2` coprime to `a, b1, b2`,
     the integer `N = a * b1^m * b2^n - q * u * b2^n - q * v * b1^m` is nonzero (`1 ≤ |N|`).
   - `scale_doubling_window_ineq`: combining `|γ - u / b1^m| ≤ E` and
     `|(a/q - γ) - v / b2^n| ≤ E` with `scale_doubling_modular_nonvanishing`
     forces `1 ≤ 2 * q * b1^m * b2^n * E`.
2. `R422` Item 1 (Karamata majorization of `h_a(θ)` in `wall2b_hybrid_and_microshift_primes.md`):
   - `karamata_odd_partial_sum_step`: if `S_{2K} ≥ T_{2K}`, `S_{2K+2} ≥ T_{2K+2}`,
     `p_{2K+1} ≥ p_{2K+2}`, and `q_{2K+1} = q_{2K+2}`, then `S_{2K+1} ≥ T_{2K+1}`.
   - `karamata_even_derivative_ratio_bound`: for `x ∈ (0, 1/2)` and `M0 ≥ 3/2`,
     `(3 * M0^2 * x + x^3) / ((M0^2 + x^2) * (M0^2 - x^2)) ≤ (3 / 2) * x`, which combined with
     `π * tan(π x) ≥ π^2 * x` yields `f_m'(θ) / (2 f_m(θ)) ≥ (π^2 - 3/2) * x > 0`.
-/

namespace S010Wall2b

/-- Modular non-vanishing core of `Theorem W2b-SCALE-DOUBLING`:
if `q ≥ 2` is coprime to `a`, `b1`, and `b2`, then
`a * b1^m * b2^n - q * u * b2^n - q * v * b1^m ≠ 0`. -/
lemma scale_doubling_modular_nonvanishing
    {q b1 b2 m n : ℕ} {a u v : ℤ}
    (hq : 2 ≤ q)
    (ha : IsCoprime a (q : ℤ))
    (hb1 : IsCoprime (b1 : ℤ) (q : ℤ))
    (hb2 : IsCoprime (b2 : ℤ) (q : ℤ)) :
    a * (b1 : ℤ) ^ m * (b2 : ℤ) ^ n - (q : ℤ) * u * (b2 : ℤ) ^ n - (q : ℤ) * v * (b1 : ℤ) ^ m ≠ 0 := by
  intro hzero
  have hdvd : (q : ℤ) ∣ a * (b1 : ℤ) ^ m * (b2 : ℤ) ^ n := by
    refine ⟨u * (b2 : ℤ) ^ n + v * (b1 : ℤ) ^ m, ?_⟩
    linarith
  have hcop : IsCoprime (a * (b1 : ℤ) ^ m * (b2 : ℤ) ^ n) (q : ℤ) :=
    (ha.mul_left (hb1.pow_left)).mul_left (hb2.pow_left)
  have hunit : IsUnit (q : ℤ) := hcop.isUnit_of_dvd' hdvd dvd_rfl
  have hq_abs : Int.natAbs (q : ℤ) = 1 := Int.isUnit_iff_natAbs_eq.mp hunit
  simp only [Int.natAbs_natCast] at hq_abs
  omega

/-- Simultaneous good-window inequality of `Theorem W2b-SCALE-DOUBLING`:
eliminating `γ` between `|γ - u / b1^m| ≤ E` and `|(a/q - γ) - v / b2^n| ≤ E`
and multiplying by `q * b1^m * b2^n` yields `1 ≤ 2 * q * b1^m * b2^n * E`. -/
lemma scale_doubling_window_ineq
    {q b1 b2 m n : ℕ} {a u v : ℤ} {γ E : ℝ}
    (hq : 2 ≤ q) (hb1_pos : 0 < b1) (hb2_pos : 0 < b2)
    (ha : IsCoprime a (q : ℤ))
    (hb1 : IsCoprime (b1 : ℤ) (q : ℤ))
    (hb2 : IsCoprime (b2 : ℤ) (q : ℤ))
    (h1 : |γ - (u : ℝ) / ((b1 : ℝ) ^ m)| ≤ E)
    (h2 : |((a : ℝ) / (q : ℝ) - γ) - (v : ℝ) / ((b2 : ℝ) ^ n)| ≤ E) :
    (1 : ℝ) ≤ 2 * (q : ℝ) * (b1 : ℝ) ^ m * (b2 : ℝ) ^ n * E := by
  have hN_ne : a * (b1 : ℤ) ^ m * (b2 : ℤ) ^ n - (q : ℤ) * u * (b2 : ℤ) ^ n -
      (q : ℤ) * v * (b1 : ℤ) ^ m ≠ 0 :=
    scale_doubling_modular_nonvanishing hq ha hb1 hb2
  have hN_abs_int : (1 : ℤ) ≤ |a * (b1 : ℤ) ^ m * (b2 : ℤ) ^ n - (q : ℤ) * u * (b2 : ℤ) ^ n -
      (q : ℤ) * v * (b1 : ℤ) ^ m| := by
    have hpos : 0 < |a * (b1 : ℤ) ^ m * (b2 : ℤ) ^ n - (q : ℤ) * u * (b2 : ℤ) ^ n -
        (q : ℤ) * v * (b1 : ℤ) ^ m| := abs_pos.mpr hN_ne
    omega
  have hN_abs : (1 : ℝ) ≤ |(a : ℝ) * (b1 : ℝ) ^ m * (b2 : ℝ) ^ n -
      (q : ℝ) * (u : ℝ) * (b2 : ℝ) ^ n - (q : ℝ) * (v : ℝ) * (b1 : ℝ) ^ m| := by
    exact_mod_cast hN_abs_int
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hb1m_pos : (0 : ℝ) < (b1 : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hb1_pos) m
  have hb2n_pos : (0 : ℝ) < (b2 : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hb2_pos) n
  have hsum : |(a : ℝ) / (q : ℝ) - (u : ℝ) / ((b1 : ℝ) ^ m) - (v : ℝ) / ((b2 : ℝ) ^ n)| ≤ 2 * E := by
    have hsplit : (a : ℝ) / (q : ℝ) - (u : ℝ) / ((b1 : ℝ) ^ m) - (v : ℝ) / ((b2 : ℝ) ^ n) =
        (γ - (u : ℝ) / ((b1 : ℝ) ^ m)) + (((a : ℝ) / (q : ℝ) - γ) - (v : ℝ) / ((b2 : ℝ) ^ n)) := by
      ring
    rw [hsplit]
    calc |(γ - (u : ℝ) / ((b1 : ℝ) ^ m)) + (((a : ℝ) / (q : ℝ) - γ) - (v : ℝ) / ((b2 : ℝ) ^ n))|
        ≤ |γ - (u : ℝ) / ((b1 : ℝ) ^ m)| + |((a : ℝ) / (q : ℝ) - γ) - (v : ℝ) / ((b2 : ℝ) ^ n)| :=
          abs_add_le _ _
      _ ≤ E + E := add_le_add h1 h2
      _ = 2 * E := by ring
  have hscale_pos : 0 < (q : ℝ) * (b1 : ℝ) ^ m * (b2 : ℝ) ^ n :=
    mul_pos (mul_pos hq_pos hb1m_pos) hb2n_pos
  have hid : (q : ℝ) * (b1 : ℝ) ^ m * (b2 : ℝ) ^ n *
      ((a : ℝ) / (q : ℝ) - (u : ℝ) / ((b1 : ℝ) ^ m) - (v : ℝ) / ((b2 : ℝ) ^ n)) =
      (a : ℝ) * (b1 : ℝ) ^ m * (b2 : ℝ) ^ n -
      (q : ℝ) * (u : ℝ) * (b2 : ℝ) ^ n - (q : ℝ) * (v : ℝ) * (b1 : ℝ) ^ m := by
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hb1m_ne : (b1 : ℝ) ^ m ≠ 0 := ne_of_gt hb1m_pos
    have hb2n_ne : (b2 : ℝ) ^ n ≠ 0 := ne_of_gt hb2n_pos
    field_simp [hq_ne, hb1m_ne, hb2n_ne]
  calc (1 : ℝ)
      ≤ |(a : ℝ) * (b1 : ℝ) ^ m * (b2 : ℝ) ^ n -
          (q : ℝ) * (u : ℝ) * (b2 : ℝ) ^ n - (q : ℝ) * (v : ℝ) * (b1 : ℝ) ^ m| := hN_abs
    _ = |(q : ℝ) * (b1 : ℝ) ^ m * (b2 : ℝ) ^ n *
          ((a : ℝ) / (q : ℝ) - (u : ℝ) / ((b1 : ℝ) ^ m) - (v : ℝ) / ((b2 : ℝ) ^ n))| := by
        rw [hid]
    _ = (q : ℝ) * (b1 : ℝ) ^ m * (b2 : ℝ) ^ n *
          |(a : ℝ) / (q : ℝ) - (u : ℝ) / ((b1 : ℝ) ^ m) - (v : ℝ) / ((b2 : ℝ) ^ n)| := by
        rw [abs_mul, abs_of_pos hscale_pos]
    _ ≤ (q : ℝ) * (b1 : ℝ) ^ m * (b2 : ℝ) ^ n * (2 * E) :=
        mul_le_mul_of_nonneg_left hsum (le_of_lt hscale_pos)
    _ = 2 * (q : ℝ) * (b1 : ℝ) ^ m * (b2 : ℝ) ^ n * E := by ring

/-- Odd-index Karamata majorization step (`R422` Item 1):
if `S_{2K} ≥ T_{2K}`, `S_{2K+2} ≥ T_{2K+2}`, `p_{2K+1} ≥ p_{2K+2}`,
and `q_{2K+1} = q_{2K+2}`, then `S_{2K+1} ≥ T_{2K+1}`. -/
lemma karamata_odd_partial_sum_step
    {S2K T2K p1 p2 q1 q2 : ℝ}
    (hEven1 : T2K ≤ S2K)
    (hEven2 : T2K + q1 + q2 ≤ S2K + p1 + p2)
    (hp : p2 ≤ p1)
    (hq : q1 = q2) :
    T2K + q1 ≤ S2K + p1 := by
  linarith

/-- Elementary rational derivative bound for the even-index Karamata majorization
proof (`R422` Item 1): for `x ∈ (0, 1/2)` and `M0 ≥ 3/2`,
`(3 * M0^2 * x + x^3) / ((M0^2 + x^2) * (M0^2 - x^2)) ≤ (3 / 2) * x`. -/
lemma karamata_even_derivative_ratio_bound
    {M0 x : ℝ} (hM0 : (3 : ℝ) / 2 ≤ M0) (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    (3 * M0 ^ 2 * x + x ^ 3) / ((M0 ^ 2 + x ^ 2) * (M0 ^ 2 - x ^ 2)) ≤ (3 / 2) * x := by
  have hden_pos : 0 < (M0 ^ 2 + x ^ 2) * (M0 ^ 2 - x ^ 2) := by
    have h1 : 0 < M0 ^ 2 + x ^ 2 := by nlinarith
    have h2 : 0 < M0 ^ 2 - x ^ 2 := by nlinarith
    exact mul_pos h1 h2
  rw [div_le_iff₀ hden_pos]
  -- Equivalently: 3*M0^2*x + x^3 ≤ (3/2)*x*(M0^4 - x^4)
  -- Since x > 0, suffices: 3*M0^2 + x^2 ≤ (3/2)*(M0^4 - x^4),
  -- i.e. 3*M0^2*(M0^2 - 2) ≥ 2*x^2 + 3*x^4.
  -- For M0 ≥ 3/2: M0^2 ≥ 9/4, so 3*M0^2*(M0^2 - 2) ≥ 3*(9/4)*(1/4) = 27/16 = 1.6875,
  -- while for x < 1/2: 2*x^2 + 3*x^4 < 2*(1/4) + 3*(1/16) = 11/16 = 0.6875!
  have hM2 : (9 : ℝ) / 4 ≤ M0 ^ 2 := by nlinarith
  have hx2 : x ^ 2 < 1 / 4 := by nlinarith
  have hcore : 3 * M0 ^ 2 + x ^ 2 ≤ (3 / 2) * ((M0 ^ 2 + x ^ 2) * (M0 ^ 2 - x ^ 2)) := by
    nlinarith [sq_nonneg x, sq_nonneg (M0 ^ 2 - 9 / 4)]
  nlinarith

end S010Wall2b
