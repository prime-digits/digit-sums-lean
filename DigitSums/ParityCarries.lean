import DigitSums.BrunShape

/-!
# Paper IIb, Theorem 6 (`thm:paritycarries`): the parity of the number of carries at primes

Paper: `papers/paper-IIb-primes/two_summands_primes.tex`, Section `sec:carryparity`,
Theorem `thm:paritycarries`.

`κ(n, u) = s(u) + s(n - u) - s(n)` is the number of carries in the addition `u + (n - u)`
(Kummer; `s_add` in `Obstructions.lean`). For `L ≥ 1`, `X = 2^L`, every real `ε` and any real
weight `ω` with `∑_{1 ≤ u ≤ X} ω(u)² ≤ X L`, all `n ∈ [1, X]` outside a set of at most
`9 L X^{log₂ 3 - 1 + 2ε}` of them satisfy `|∑_{u + v = n, u, v ≥ 1} ω(u) (-1)^{κ(n, u)}| ≤ X^{1-ε}`
(`paritycarries_weight`, the paper's remark "with 9 in place of 7 it works for every weight",
here for real weights). For `ω = Λ` and `ε ≥ 0` (the paper: `ε > 0`; `paritycarries`) this is
Theorem 6 with the constant `9` in place of `7`: the
paper's `7` uses `∑_{u ≤ X} Λ(u)² ≤ 0.73 L X`, which rests on `ψ(X) ≤ 1.04 X`
(Rosser–Schoenfeld); here `∑ Λ(u)² ≤ X L` is derived from Mathlib's Chebyshev bound
`ψ(x) ≤ x log 4 + 2 √x log x` for `L ≥ 18`, and for `L ≤ 17` the statement holds trivially.

Method, as in the paper: `(-1)^κ = t(n) t(u) t(v)` with `t(u) = (-1)^{s(u)}`; the sum is a
Fourier coefficient of `T W`, `W(θ) = ∑_{1 ≤ v ≤ X} t(v) e(θ v)`; `sup |W| ≤ 3 · 3^{L/2}`
(`norm_W_le`, from `∏ |1 - e(2^j θ)|` and `g_j² g_{j+1} ≤ 3^{3/2}`); Bessel's inequality is
replaced by the discrete Parseval identity modulo `N = 4X` (`sum_conv_sq_le`).
-/

namespace DigitSums

open Finset

/-! ### The Thue–Morse sum -/

/-- `t(u) = (-1)^{s(u)}`. -/
noncomputable def tm (u : ℕ) : ℝ := (-1) ^ s u

theorem tm_sq (u : ℕ) : tm u ^ 2 = 1 := by
  unfold tm; rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem abs_tm (u : ℕ) : |tm u| = 1 := by
  unfold tm; simp

/-- `∑_{0 ≤ v < 2^k} t(v) e(θ v) = ∏_{j < k} (1 - e(2^j θ))`. -/
theorem sum_tm_ee (θ : ℝ) : ∀ k : ℕ,
    ∑ v ∈ range (2 ^ k), (tm v : ℂ) * ee (θ * v) = ∏ j ∈ range k, (1 - ee (2 ^ j * θ)) := by
  intro k
  induction k with
  | zero => simp [tm]
  | succ k ih =>
    rw [prod_range_succ, ← ih, pow_succ, mul_two, sum_range_add, sum_mul]
    have h2 : ∑ v ∈ range (2 ^ k), (tm (2 ^ k + v) : ℂ) * ee (θ * ((2 ^ k + v : ℕ) : ℝ)) =
        ∑ v ∈ range (2 ^ k), -((tm v : ℂ) * ee (θ * v) * ee (2 ^ k * θ)) := by
      apply sum_congr rfl
      intro v hv
      have hv' : v < 2 ^ k := mem_range.1 hv
      have hs : s (2 ^ k + v) = s v + 1 := by
        have := s_add_two_pow_mul hv' 1
        rw [mul_one, s_one] at this
        rw [add_comm]; exact this
      have ht : (tm (2 ^ k + v) : ℂ) = - (tm v : ℂ) := by
        unfold tm; rw [hs, pow_succ]; push_cast; ring
      have he : ee (θ * ((2 ^ k + v : ℕ) : ℝ)) = ee (θ * v) * ee (2 ^ k * θ) := by
        rw [← ee_add]; congr 1; push_cast; ring
      rw [ht, he]; ring
    rw [h2, sum_neg_distrib, ← sub_eq_add_neg, ← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    ring

/-- `|1 - z|² + |1 + z|² = 4` for `|z| = 1`, and so `|1 - z|³ |1 + z| ≤ 3^{3/2}`. -/
theorem norm_one_sub_cube_mul_le {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - z‖ ^ 3 * ‖1 + z‖ ≤ Real.sqrt 27 := by
  have hpar : ‖1 - z‖ ^ 2 + ‖1 + z‖ ^ 2 = 4 := by
    have h1 : ‖1 - z‖ ^ 2 = Complex.normSq (1 - z) := Complex.sq_norm _
    have h2 : ‖1 + z‖ ^ 2 = Complex.normSq (1 + z) := Complex.sq_norm _
    have h3 : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz]; norm_num
    rw [h1, h2]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im] at h3 ⊢
    nlinarith
  set a := ‖1 - z‖ ^ 2
  have ha0 : 0 ≤ a := by positivity
  have hb : ‖1 + z‖ ^ 2 = 4 - a := by linarith
  have hkey : (‖1 - z‖ ^ 3 * ‖1 + z‖) ^ 2 ≤ 27 := by
    have e : (‖1 - z‖ ^ 3 * ‖1 + z‖) ^ 2 = a ^ 3 * (4 - a) := by
      rw [← hb]; simp only [a]; ring
    rw [e]
    nlinarith [sq_nonneg (a - 3),
      mul_nonneg (sq_nonneg (a - 3)) (by positivity : (0 : ℝ) ≤ a ^ 2 + 2 * a + 3)]
  calc ‖1 - z‖ ^ 3 * ‖1 + z‖ = Real.sqrt ((‖1 - z‖ ^ 3 * ‖1 + z‖) ^ 2) := by
        rw [Real.sqrt_sq (by positivity)]
    _ ≤ Real.sqrt 27 := Real.sqrt_le_sqrt hkey

/-- `g_j = |1 - e(2^j θ)|`. -/
noncomputable def gj (θ : ℝ) (j : ℕ) : ℝ := ‖1 - ee (2 ^ j * θ)‖

theorem gj_nonneg (θ : ℝ) (j : ℕ) : 0 ≤ gj θ j := norm_nonneg _

theorem gj_le_two (θ : ℝ) (j : ℕ) : gj θ j ≤ 2 := by
  unfold gj
  calc ‖1 - ee (2 ^ j * θ)‖ ≤ ‖(1 : ℂ)‖ + ‖ee (2 ^ j * θ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_ee]; norm_num

/-- `g_j² g_{j+1} ≤ 3^{3/2}`. -/
theorem gj_sq_mul_succ_le (θ : ℝ) (j : ℕ) : gj θ j ^ 2 * gj θ (j + 1) ≤ Real.sqrt 27 := by
  set z := ee (2 ^ j * θ)
  have hz : ‖z‖ = 1 := norm_ee _
  have hz2 : ee (2 ^ (j + 1) * θ) = z ^ 2 := by
    rw [← ee_mul_nat]; congr 1; push_cast; ring
  have : gj θ (j + 1) = ‖1 - z‖ * ‖1 + z‖ := by
    unfold gj; rw [hz2, ← norm_mul]; congr 1; ring
  rw [this]
  unfold gj
  rw [show ‖1 - ee (2 ^ j * θ)‖ ^ 2 * (‖1 - z‖ * ‖1 + z‖) = ‖1 - z‖ ^ 3 * ‖1 + z‖ by ring]
  exact norm_one_sub_cube_mul_le hz

/-- `(∏_{j < k} g_j)³ = g_0 g_{k-1}² ∏_{j < k-1} g_j² g_{j+1}` for `k ≥ 1`. -/
theorem prod_gj_cube (θ : ℝ) : ∀ k : ℕ,
    (∏ j ∈ range (k + 1), gj θ j) ^ 3 =
      gj θ 0 * gj θ k ^ 2 * ∏ j ∈ range k, (gj θ j ^ 2 * gj θ (j + 1)) := by
  intro k
  induction k with
  | zero => simp; ring
  | succ k ih =>
    rw [prod_range_succ, mul_pow, ih, prod_range_succ]
    ring

/-- `∏_{j < k} g_j ≤ 2 · 3^{(k-1)/2}` for `k ≥ 1`. -/
theorem prod_gj_le (θ : ℝ) (k : ℕ) :
    ∏ j ∈ range (k + 1), gj θ j ≤ 2 * Real.sqrt 3 ^ k := by
  have h27 : Real.sqrt 27 = Real.sqrt 3 ^ 3 := by
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.sqrt_eq_iff_mul_self_eq (by norm_num)
      (by positivity)]
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  have hP0 : 0 ≤ ∏ j ∈ range (k + 1), gj θ j := prod_nonneg (fun j _ => gj_nonneg θ j)
  have hcube : (∏ j ∈ range (k + 1), gj θ j) ^ 3 ≤ (2 * Real.sqrt 3 ^ k) ^ 3 := by
    rw [prod_gj_cube]
    have h1 : ∏ j ∈ range k, (gj θ j ^ 2 * gj θ (j + 1)) ≤ ∏ _j ∈ range k, Real.sqrt 27 :=
      prod_le_prod₀ (fun j _ => mul_nonneg (pow_nonneg (gj_nonneg θ j) 2) (gj_nonneg θ _))
        (fun j _ => gj_sq_mul_succ_le θ j)
    rw [prod_const, card_range, h27, ← pow_mul] at h1
    have h0 : 0 ≤ ∏ j ∈ range k, (gj θ j ^ 2 * gj θ (j + 1)) :=
      prod_nonneg (fun j _ => mul_nonneg (pow_nonneg (gj_nonneg θ j) 2) (gj_nonneg θ _))
    have hg0 := gj_le_two θ 0
    have hgk : gj θ k ^ 2 ≤ 4 := by
      have := gj_le_two θ k; have := gj_nonneg θ k; nlinarith
    calc gj θ 0 * gj θ k ^ 2 * ∏ j ∈ range k, (gj θ j ^ 2 * gj θ (j + 1))
        ≤ 2 * 4 * Real.sqrt 3 ^ (3 * k) := by
          apply mul_le_mul _ h1 h0 (by positivity)
          exact mul_le_mul hg0 hgk (by positivity) (by norm_num)
      _ = (2 * Real.sqrt 3 ^ k) ^ 3 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube

/-- `W(θ) = ∑_{1 ≤ v ≤ X} t(v) e(θ v)`, `X = 2^L`. -/
noncomputable def Wsum (L : ℕ) (θ : ℝ) : ℂ := ∑ v ∈ Icc 1 (2 ^ L), (tm v : ℂ) * ee (θ * v)

/-- **(eq:supW)**: `sup_θ |W(θ)| ≤ 3 · 3^{L/2}` for `L ≥ 1`. -/
theorem norm_W_le {L : ℕ} (hL : 1 ≤ L) (θ : ℝ) : ‖Wsum L θ‖ ≤ 3 * Real.sqrt 3 ^ L := by
  have hsplit : Wsum L θ = ∑ v ∈ range (2 ^ L), (tm v : ℂ) * ee (θ * v) - 1 +
      (tm (2 ^ L) : ℂ) * ee (θ * (2 ^ L : ℕ)) := by
    unfold Wsum
    have hins : range (2 ^ L + 1) = insert 0 (Icc 1 (2 ^ L)) := by
      ext v; simp only [mem_range, mem_insert, mem_Icc]
      generalize 2 ^ L = X
      omega
    have h0 : (0 : ℕ) ∉ Icc 1 (2 ^ L) := by simp
    have e1 := sum_range_succ (fun v : ℕ => (tm v : ℂ) * ee (θ * v)) (2 ^ L)
    rw [hins, sum_insert h0] at e1
    have hf0 : (tm 0 : ℂ) * ee (θ * ((0 : ℕ) : ℝ)) = 1 := by simp [tm, ee]
    linear_combination e1 - hf0
  rw [hsplit, sum_tm_ee]
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  have hP : ‖∏ j ∈ range (k + 1), (1 - ee (2 ^ j * θ))‖ ≤ 2 * Real.sqrt 3 ^ k := by
    rw [norm_prod]; exact prod_gj_le θ k
  have ht : ‖(tm (2 ^ (k + 1)) : ℂ) * ee (θ * (2 ^ (k + 1) : ℕ))‖ = 1 := by
    rw [norm_mul, norm_ee, Complex.norm_real, Real.norm_eq_abs, abs_tm]; norm_num
  have hs3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  set P := ∏ j ∈ range (k + 1), (1 - ee (2 ^ j * θ))
  set E := (tm (2 ^ (k + 1)) : ℂ) * ee (θ * (2 ^ (k + 1) : ℕ))
  have h1 : ‖P - 1 + E‖ ≤ ‖P - 1‖ + ‖E‖ := norm_add_le _ _
  have h2 : ‖P - 1‖ ≤ ‖P‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
  rw [norm_one] at h2
  have h3 : Real.sqrt 3 ^ k ≤ Real.sqrt 3 ^ (k + 1) := pow_le_pow_right₀ hs3 (by omega)
  have h4 : 1 ≤ Real.sqrt 3 ^ k := one_le_pow₀ hs3
  have h5 : 4 / 3 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h6 : Real.sqrt 3 ^ (k + 1) = Real.sqrt 3 ^ k * Real.sqrt 3 := pow_succ _ _
  nlinarith

/-! ### Discrete Parseval and the convolution bound (in place of Bessel's inequality) -/

theorem conj_ee (x : ℝ) : (starRingEnd ℂ) (ee x) = ee (-x) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem ofReal_norm_sq (z : ℂ) : ((‖z‖ : ℝ) : ℂ) ^ 2 = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring

/-- Orthogonality for `m, m' < N`: `∑_{k < N} e(k m/N) e(-k m'/N) = N [m = m']`. -/
theorem sum_ee_pair {N : ℕ} (hN : 0 < N) {m m' : ℕ} (hm : m < N) (hm' : m' < N) :
    ∑ k ∈ range N, ee ((k : ℝ) / N * m) * ee (-((k : ℝ) / N * m')) =
      if m = m' then (N : ℂ) else 0 := by
  have e : ∀ k : ℕ, ee ((k : ℝ) / N * m) * ee (-((k : ℝ) / N * m')) =
      ee ((k : ℝ) * (((m : ℤ) - m' : ℤ) : ℝ) / N) := by
    intro k; rw [← ee_add]; congr 1; push_cast; ring
  simp only [e]
  rw [sum_ee_div hN]
  have hiff : (N : ℤ) ∣ ((m : ℤ) - m') ↔ m = m' := by
    constructor
    · rintro ⟨c, hc⟩
      have h1 : |(N : ℤ) * c| < N := by rw [← hc]; rw [abs_lt]; constructor <;> omega
      rw [abs_mul, abs_of_pos (by exact_mod_cast hN)] at h1
      have : |c| < 1 := by nlinarith
      have hc0 : c = 0 := Int.abs_lt_one_iff.1 this
      rw [hc0, mul_zero] at hc; omega
    · rintro rfl; simp
  by_cases h : m = m'
  · rw [ite_eq_left h, ite_eq_left (hiff.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.1 h'))]

/-- **Discrete Parseval**: for `S ⊆ {0, …, N-1}`,
`∑_{k < N} |∑_{m ∈ S} f(m) e(k m / N)|² = N ∑_{m ∈ S} |f(m)|²`. -/
theorem parseval {N : ℕ} (hN : 0 < N) (S : Finset ℕ) (hS : S ⊆ range N) (f : ℕ → ℂ) :
    ∑ k ∈ range N, ‖∑ m ∈ S, f m * ee ((k : ℝ) / N * m)‖ ^ 2 = N * ∑ m ∈ S, ‖f m‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [ofReal_norm_sq, map_sum, map_mul, conj_ee, sum_mul_sum]
  rw [sum_comm]
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  rw [sum_comm]
  have hmN : m < N := mem_range.1 (hS hm)
  have step : ∀ m' ∈ S, ∑ k ∈ range N, f m * ee ((k : ℝ) / N * m) *
      ((starRingEnd ℂ) (f m') * ee (-((k : ℝ) / N * m'))) =
      if m = m' then (N : ℂ) * (f m * (starRingEnd ℂ) (f m')) else 0 := by
    intro m' hm'
    have hm'N : m' < N := mem_range.1 (hS hm')
    have : ∀ k : ℕ, f m * ee ((k : ℝ) / N * m) * ((starRingEnd ℂ) (f m') *
        ee (-((k : ℝ) / N * m'))) = f m * (starRingEnd ℂ) (f m') *
        (ee ((k : ℝ) / N * m) * ee (-((k : ℝ) / N * m'))) := fun k => by ring
    simp only [this, ← mul_sum, sum_ee_pair hN hmN hm'N]
    split_ifs <;> ring
  rw [sum_congr rfl step, sum_ite_eq S m (fun m' => (N : ℂ) * (f m * (starRingEnd ℂ) (f m'))),
    ite_eq_left hm]

/-- **Bessel's inequality for a convolution, discrete form**: with `N > 2X`,
`∑_{n < N} |∑_{u + v = n, u, v ≤ X} a(u) b(v)|² ≤ B² ∑_{u ≤ X} |a(u)|²` whenever
`|∑_{v ≤ X} b(v) e(θ v)| ≤ B` for every `θ`. -/
theorem sum_conv_sq_le {N X : ℕ} (hN : 2 * X < N) (a b : ℕ → ℂ) (B : ℝ)
    (hB : ∀ θ : ℝ, ‖∑ v ∈ range (X + 1), b v * ee (θ * v)‖ ≤ B) :
    ∑ n ∈ range N, ‖∑ u ∈ range (X + 1), ∑ v ∈ range (X + 1),
        (if u + v = n then a u * b v else 0)‖ ^ 2 ≤
      B ^ 2 * ∑ u ∈ range (X + 1), ‖a u‖ ^ 2 := by
  have hN0 : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  set c : ℕ → ℂ := fun n => ∑ u ∈ range (X + 1), ∑ v ∈ range (X + 1),
    (if u + v = n then a u * b v else 0)
  have hsub : range (X + 1) ⊆ range N := range_subset_range.2 (by omega)
  -- the transform of the convolution is the product of the transforms
  have hconv : ∀ k : ℕ, ∑ n ∈ range N, c n * ee ((k : ℝ) / N * n) =
      (∑ u ∈ range (X + 1), a u * ee ((k : ℝ) / N * u)) *
        (∑ v ∈ range (X + 1), b v * ee ((k : ℝ) / N * v)) := by
    intro k
    have hcn : ∀ n : ℕ, c n * ee ((k : ℝ) / N * n) = ∑ u ∈ range (X + 1), ∑ v ∈ range (X + 1),
        (if u + v = n then a u * b v * ee ((k : ℝ) / N * n) else 0) := by
      intro n; simp only [c, sum_mul, ite_mul, zero_mul]
    simp only [hcn]
    rw [sum_comm, sum_mul_sum]
    apply sum_congr rfl
    intro u hu
    rw [sum_comm]
    apply sum_congr rfl
    intro v hv
    have huv : u + v ∈ range N := by
      simp only [mem_range] at hu hv ⊢; omega
    rw [sum_ite_eq (range N) (u + v)
      (fun n => a u * b v * ee ((k : ℝ) / N * n)), ite_eq_left huv]
    rw [show ((u + v : ℕ) : ℝ) = (u : ℝ) + v by push_cast; ring, mul_add, ee_add]
    ring
  have hP1 := parseval hN0 (range N) subset_rfl c
  have hP2 := parseval hN0 (range (X + 1)) hsub a
  have hbound : ∀ k ∈ range N, ‖∑ n ∈ range N, c n * ee ((k : ℝ) / N * n)‖ ^ 2 ≤
      B ^ 2 * ‖∑ u ∈ range (X + 1), a u * ee ((k : ℝ) / N * u)‖ ^ 2 := by
    intro k _
    rw [hconv, norm_mul, mul_pow, mul_comm]
    have h := hB ((k : ℝ) / N)
    have h0 : 0 ≤ ‖∑ v ∈ range (X + 1), b v * ee ((k : ℝ) / N * v)‖ := norm_nonneg _
    gcongr
  have hsum := sum_le_sum hbound
  rw [hP1, ← mul_sum, hP2] at hsum
  have : (N : ℝ) * ∑ n ∈ range N, ‖c n‖ ^ 2 ≤ N * (B ^ 2 * ∑ u ∈ range (X + 1), ‖a u‖ ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left this hNR

/-! ### The number of carries -/

/-- `κ(n, u) = s(u) + s(n - u) - s(n)`: the number of carries in `u + (n - u)`, which is
`v₂ C(n, u)` (`s_add`). -/
def kappa (n u : ℕ) : ℕ := s u + s (n - u) - s n

theorem neg_one_pow_kappa {n u : ℕ} (hu : u ≤ n) :
    ((-1 : ℝ) ^ kappa n u) = tm n * (tm u * tm (n - u)) := by
  have h := s_add u (n - u)
  rw [Nat.add_sub_cancel' hu] at h
  have hk : kappa n u + s n = s u + s (n - u) := by unfold kappa; omega
  unfold tm
  have e : ((-1 : ℝ) ^ kappa n u) * (-1) ^ s n = (-1) ^ s u * (-1) ^ s (n - u) := by
    rw [← pow_add, ← pow_add, hk]
  have hsq : ((-1 : ℝ) ^ s n) * (-1) ^ s n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc ((-1 : ℝ) ^ kappa n u) = ((-1 : ℝ) ^ kappa n u) * ((-1) ^ s n * (-1) ^ s n) := by
        rw [hsq, mul_one]
    _ = (-1) ^ s n * ((-1 : ℝ) ^ kappa n u * (-1) ^ s n) := by ring
    _ = _ := by rw [e]

/-- The convolution in the form of `sum_conv_sq_le`, for `n ≤ X`. -/
theorem conv_eq {X n : ℕ} (hn : n ≤ X) (a b : ℕ → ℂ) :
    ∑ u ∈ range (X + 1), ∑ v ∈ range (X + 1), (if u + v = n then a u * b v else 0) =
      ∑ u ∈ range (n + 1), a u * b (n - u) := by
  have hin : ∀ u ∈ range (X + 1), ∑ v ∈ range (X + 1), (if u + v = n then a u * b v else 0) =
      if u ≤ n then a u * b (n - u) else 0 := by
    intro u _
    split_ifs with hun
    · rw [Finset.sum_eq_single (n - u)]
      · rw [ite_eq_left (by omega)]
      · intro v _ hv; rw [ite_eq_right (by omega)]
      · intro h; exfalso; apply h; simp only [mem_range]; omega
    · apply sum_eq_zero; intro v _; rw [ite_eq_right (by omega)]
  rw [sum_congr rfl hin, ← sum_filter]
  congr 1
  ext u; simp only [mem_filter, mem_range]; omega

/-! ### Theorem 6 for a general weight -/

theorem three_pow_eq_rpow (L : ℕ) : (3 : ℝ) ^ L = ((2 : ℝ) ^ L) ^ Real.logb 2 3 := by
  rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
    Real.rpow_natCast]

/-- **Theorem 6 (`thm:paritycarries`) for every weight** (the paper's remark after the proof):
for `L ≥ 1`, `X = 2^L` and a real weight `ω` with `∑_{1 ≤ u ≤ X} ω(u)² ≤ X L`, the number of
`n ∈ [1, X]` with `|∑_{u + v = n, u, v ≥ 1} ω(u) (-1)^{κ(n, u)}| > X^{1-ε}` is at most
`9 L X^{log₂ 3 - 1 + 2ε}`. -/
theorem paritycarries_weight {L : ℕ} (hL : 1 ≤ L) (ε : ℝ) (ω : ℕ → ℝ)
    (hω : ∑ u ∈ Icc 1 (2 ^ L), ω u ^ 2 ≤ 2 ^ L * L) :
    (((Icc 1 (2 ^ L)).filter (fun n => (2 ^ L : ℝ) ^ (1 - ε) <
        |∑ u ∈ Ioo 0 n, ω u * (-1) ^ kappa n u|)).card : ℝ) ≤
      9 * L * (2 ^ L : ℝ) ^ (Real.logb 2 3 - 1 + 2 * ε) := by
  set X := 2 ^ L with hXdef
  have hX1 : 1 ≤ X := Nat.one_le_two_pow
  set a : ℕ → ℂ := fun u => if 1 ≤ u then ((ω u * tm u : ℝ) : ℂ) else 0
  set b : ℕ → ℂ := fun v => if 1 ≤ v then ((tm v : ℝ) : ℂ) else 0
  set c : ℕ → ℂ := fun n => ∑ u ∈ range (X + 1), ∑ v ∈ range (X + 1),
    (if u + v = n then a u * b v else 0)
  set S : ℕ → ℝ := fun n => ∑ u ∈ Ioo 0 n, ω u * (-1) ^ kappa n u
  -- the sup bound for the transform of `b`
  have hfilt : (range (X + 1)).filter (fun v => 1 ≤ v) = Icc 1 X := by
    ext v; simp only [mem_filter, mem_range, mem_Icc]; omega
  have hB : ∀ θ : ℝ, ‖∑ v ∈ range (X + 1), b v * ee (θ * v)‖ ≤ 3 * Real.sqrt 3 ^ L := by
    intro θ
    have : ∑ v ∈ range (X + 1), b v * ee (θ * v) = Wsum L θ := by
      unfold Wsum
      simp only [b, ite_mul, zero_mul]
      rw [← sum_filter, hfilt]
    rw [this]; exact norm_W_le hL θ
  have ha : ∑ u ∈ range (X + 1), ‖a u‖ ^ 2 = ∑ u ∈ Icc 1 X, ω u ^ 2 := by
    have : ∀ u, ‖a u‖ ^ 2 = if 1 ≤ u then ω u ^ 2 else 0 := by
      intro u
      simp only [a]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_tm, mul_one, sq_abs]
      · simp
    simp only [this]
    rw [← sum_filter, hfilt]
  have hconv := sum_conv_sq_le (N := 4 * X) (by omega) a b _ hB
  rw [ha] at hconv
  -- `|S n| = |c n|` for `1 ≤ n ≤ X`
  have hSc : ∀ n ∈ Icc 1 X, |S n| = ‖c n‖ := by
    intro n hn
    have hn' := mem_Icc.1 hn
    have hcn : c n = ((∑ u ∈ Ioo 0 n, ω u * (tm u * tm (n - u)) : ℝ) : ℂ) := by
      simp only [c]
      rw [conv_eq hn'.2]
      have hsub : Ioo 0 n ⊆ range (n + 1) := by
        intro u hu; simp only [mem_Ioo] at hu; simp only [mem_range]; omega
      rw [← sum_subset hsub (fun u hu hu' => by
        simp only [mem_Ioo, not_and, not_lt] at hu'
        simp only [mem_range] at hu
        rcases Nat.eq_zero_or_pos u with rfl | hu0
        · simp [a]
        · have : n - u = 0 := by have := hu' hu0; omega
          simp [b, this])]
      push_cast
      apply sum_congr rfl
      intro u hu
      simp only [mem_Ioo] at hu
      simp only [a, b, ite_eq_left (show 1 ≤ u by omega), ite_eq_left (show 1 ≤ n - u by omega)]
      push_cast; ring
    have hSn : S n = tm n * ∑ u ∈ Ioo 0 n, ω u * (tm u * tm (n - u)) := by
      simp only [S, mul_sum]
      apply sum_congr rfl
      intro u hu
      simp only [mem_Ioo] at hu
      rw [neg_one_pow_kappa (by omega)]; ring
    rw [hcn, Complex.norm_real, Real.norm_eq_abs, hSn, abs_mul, abs_tm, one_mul]
  -- Markov's inequality
  set Y : ℝ := (X : ℝ) ^ (1 - ε)
  have hXR : (X : ℝ) = (2 : ℝ) ^ L := by simp [X]
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  set F := (Icc 1 X).filter (fun n => (2 ^ L : ℝ) ^ (1 - ε) < |S n|)
  have hmarkov : (F.card : ℝ) * Y ^ 2 ≤ ∑ n ∈ Icc 1 X, S n ^ 2 := by
    calc (F.card : ℝ) * Y ^ 2 = ∑ _n ∈ F, Y ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ F, S n ^ 2 := by
          apply sum_le_sum
          intro n hn
          have h := (mem_filter.1 hn).2
          rw [← hXR] at h
          have : Y ^ 2 ≤ |S n| ^ 2 := by gcongr
          rwa [sq_abs] at this
      _ ≤ ∑ n ∈ Icc 1 X, S n ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hIcc : ∑ n ∈ Icc 1 X, S n ^ 2 ≤ ∑ n ∈ range (4 * X), ‖c n‖ ^ 2 := by
    calc ∑ n ∈ Icc 1 X, S n ^ 2 = ∑ n ∈ Icc 1 X, ‖c n‖ ^ 2 := by
          apply sum_congr rfl; intro n hn; rw [← hSc n hn, sq_abs]
      _ ≤ ∑ n ∈ range (4 * X), ‖c n‖ ^ 2 := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro n hn; simp only [mem_Icc] at hn; simp only [mem_range]; omega
          · intro _ _ _; positivity
  have hB2 : (3 * Real.sqrt 3 ^ L) ^ 2 = 9 * 3 ^ L := by
    rw [mul_pow, ← pow_mul, mul_comm L 2, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
  have htot : (F.card : ℝ) * Y ^ 2 ≤ 9 * 3 ^ L * ((X : ℝ) * L) := by
    have h1 := hmarkov.trans (hIcc.trans hconv)
    rw [hB2] at h1
    refine h1.trans ?_
    have : ∑ u ∈ Icc 1 X, ω u ^ 2 ≤ (X : ℝ) * L := by rw [hXR]; exact hω
    gcongr
  -- the exponent
  have hY2 : Y ^ 2 = (X : ℝ) ^ (2 - 2 * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
  have h3 : (3 : ℝ) ^ L = (X : ℝ) ^ Real.logb 2 3 := by rw [hXR]; exact three_pow_eq_rpow L
  have hexp : (X : ℝ) ^ (Real.logb 2 3 - 1 + 2 * ε) =
      (X : ℝ) ^ Real.logb 2 3 * (X : ℝ) / (X : ℝ) ^ (2 - 2 * ε) := by
    rw [show Real.logb 2 3 - 1 + 2 * ε = (Real.logb 2 3 + 1) - (2 - 2 * ε) by ring,
      Real.rpow_sub hXpos, Real.rpow_add hXpos, Real.rpow_one]
  have hfinal : (F.card : ℝ) ≤ 9 * L * (X : ℝ) ^ (Real.logb 2 3 - 1 + 2 * ε) := by
    rw [hexp, ← h3, ← hY2]
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  rw [← hXR]
  exact hfinal

/-! ### Theorem 6 for the weight `Λ` -/

theorem sq_mul_le_two_pow {L : ℕ} (hL : 18 ≤ L) : L ^ 2 * 2 ^ 18 ≤ 324 * 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have h1 : (L + 1) ^ 2 ≤ 2 * L ^ 2 := by nlinarith
    calc (L + 1) ^ 2 * 2 ^ 18 ≤ 2 * L ^ 2 * 2 ^ 18 := Nat.mul_le_mul_right _ h1
      _ = 2 * (L ^ 2 * 2 ^ 18) := by ring
      _ ≤ 2 * (324 * 2 ^ L) := Nat.mul_le_mul_left _ ih
      _ = 324 * 2 ^ (L + 1) := by ring

open ArithmeticFunction in
/-- `∑_{1 ≤ u ≤ 2^L} Λ(u)² ≤ 2^L L` for `L ≥ 18`, from `Λ(u) ≤ log X` and Chebyshev's
`ψ(x) ≤ x log 4 + 2 √x log x` (Mathlib's `Chebyshev.psi_le`). -/
theorem sum_vonMangoldt_sq_le {L : ℕ} (hL : 18 ≤ L) :
    ∑ u ∈ Icc 1 (2 ^ L), (Λ u) ^ 2 ≤ 2 ^ L * L := by
  set X := 2 ^ L with hXdef
  have hX1 : 1 ≤ X := Nat.one_le_two_pow
  have hXR : (X : ℝ) = (2 : ℝ) ^ L := by simp [X]
  set ℓ := Real.log 2
  have hℓ0 : 0 < ℓ := Real.log_pos (by norm_num)
  have hℓ1 : ℓ < 0.6931471808 := Real.log_two_lt_d9
  have hlogX : Real.log (X : ℝ) = L * ℓ := by rw [hXR, Real.log_pow]
  have hlog4 : Real.log 4 = 2 * ℓ := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have h1 : ∑ u ∈ Icc 1 X, (Λ u) ^ 2 ≤ Real.log X * ∑ u ∈ Icc 1 X, Λ u := by
    rw [mul_sum]
    apply sum_le_sum
    intro u hu
    have hu' := mem_Icc.1 hu
    have h0 : 0 ≤ Λ u := vonMangoldt_nonneg
    have hle : Λ u ≤ Real.log X := vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hu'.1) (by exact_mod_cast hu'.2))
    rw [sq]
    exact mul_le_mul_of_nonneg_right hle h0
  have hpsi : ∑ u ∈ Icc 1 X, Λ u = Chebyshev.psi X := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    congr 1
  have hψ := Chebyshev.psi_le (x := (X : ℝ)) (by exact_mod_cast hX1)
  rw [hlog4, hlogX] at hψ
  set sX := Real.sqrt (X : ℝ)
  have hsX : sX * sX = X := Real.mul_self_sqrt (by positivity)
  have hs0 : 0 ≤ sX := Real.sqrt_nonneg _
  -- `28 L ≤ √X`
  have hnat : 784 * L ^ 2 ≤ X := by
    have := sq_mul_le_two_pow hL
    rw [← hXdef] at this
    omega
  have h28 : 28 * (L : ℝ) ≤ sX := by
    apply Real.le_sqrt_of_sq_le
    have : ((784 * L ^ 2 : ℕ) : ℝ) ≤ X := by exact_mod_cast hnat
    push_cast at this
    nlinarith
  have hLR : (0 : ℝ) ≤ L := by positivity
  have hXpos : (0 : ℝ) ≤ X := by positivity
  calc ∑ u ∈ Icc 1 X, (Λ u) ^ 2 ≤ L * ℓ * Chebyshev.psi X := by rw [← hpsi, ← hlogX]; exact h1
    _ ≤ L * ℓ * (2 * ℓ * X + 2 * sX * (L * ℓ)) := by gcongr
    _ = 2 * ℓ ^ 2 * L * (X + sX * L) := by ring
    _ ≤ 2 * ℓ ^ 2 * L * (X + X / 28) := by
        gcongr
        have : sX * L ≤ sX * (sX / 28) := by
          apply mul_le_mul_of_nonneg_left _ hs0; linarith
        calc sX * L ≤ sX * (sX / 28) := this
          _ = X / 28 := by rw [← hsX]; ring
    _ = (2 * ℓ ^ 2 * (29 / 28)) * (X * L) := by ring
    _ ≤ 1 * (X * L) := by
        gcongr
        nlinarith
    _ = 2 ^ L * L := by rw [one_mul, hXR]

/-- **Theorem 6** (`thm:paritycarries`) with the constant `9` in place of `7`: for `L ≥ 1`,
`X = 2^L` and `ε ≥ 0`, all `n ∈ [1, X]` outside a set of at most `9 L X^{log₂ 3 - 1 + 2ε}` of them
satisfy `|∑_{u + v = n, u, v ≥ 1} Λ(u) (-1)^{κ(n, u)}| ≤ X^{1-ε}`. -/
theorem paritycarries {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 ≤ ε) :
    (((Icc 1 (2 ^ L)).filter (fun n => (2 ^ L : ℝ) ^ (1 - ε) <
        |∑ u ∈ Ioo 0 n, ArithmeticFunction.vonMangoldt u * (-1) ^ kappa n u|)).card : ℝ) ≤
      9 * L * (2 ^ L : ℝ) ^ (Real.logb 2 3 - 1 + 2 * ε) := by
  rcases le_or_gt 18 L with h18 | h17
  · exact paritycarries_weight hL ε _ (sum_vonMangoldt_sq_le h18)
  · -- `L ≤ 17`: at most `X` integers, and `X ≤ 9 L X^{log₂ 3 - 1}`
    refine le_trans (Nat.cast_le.2 ((card_filter_le _ _).trans
      (le_of_eq (Nat.card_Icc 1 (2 ^ L))))) ?_
    rw [Nat.add_sub_cancel]
    push_cast
    set XR : ℝ := (2 : ℝ) ^ L
    have hXpos : 0 < XR := by positivity
    have hX1 : 1 ≤ XR := one_le_pow₀ (by norm_num)
    have hnat : 4 ^ L ≤ 9 * L * 3 ^ L := by interval_cases L <;> norm_num
    have hnatR : XR * XR ≤ 9 * L * 3 ^ L := by
      have : ((4 ^ L : ℕ) : ℝ) ≤ ((9 * L * 3 ^ L : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at this
      simp only [XR]; rw [← mul_pow]; norm_num; exact this
    have h3 : (3 : ℝ) ^ L = XR ^ Real.logb 2 3 := three_pow_eq_rpow L
    have hexp : XR ^ (Real.logb 2 3 - 1) = (3 : ℝ) ^ L / XR := by
      rw [Real.rpow_sub hXpos, Real.rpow_one, h3]
    have hmono : XR ^ (Real.logb 2 3 - 1) ≤ XR ^ (Real.logb 2 3 - 1 + 2 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    calc XR ≤ 9 * L * ((3 : ℝ) ^ L / XR) := by
          rw [mul_div_assoc', le_div_iff₀ hXpos]; linarith
      _ = 9 * L * XR ^ (Real.logb 2 3 - 1) := by rw [hexp]
      _ ≤ 9 * L * XR ^ (Real.logb 2 3 - 1 + 2 * ε) := by gcongr

end DigitSums

#print axioms DigitSums.paritycarries
#print axioms DigitSums.paritycarries_weight
