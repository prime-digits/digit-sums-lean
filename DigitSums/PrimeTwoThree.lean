import Mathlib

/-!
# A prime in `(2N, 3N)` for every `N > 1`

Used by Paper IIb, Section 4.2 ("Both parities occur, for every `n`"), where it was a cited theorem
(`hSGM` in `BothParities.lean`). The proof is Chebyshev's:

* `log_factorial_eq_sum` (Legendre): `log N! = Σ_{n ≤ N} Λ(n) ⌊N/n⌋`.
* `U N = log N! - log ⌊N/2⌋! - log ⌊N/3⌋! - log ⌊N/5⌋! + log ⌊N/30⌋!
  = Σ_{n ≤ N} Λ(n) ν(⌊N/n⌋)` with `ν(m) = m - ⌊m/2⌋ - ⌊m/3⌋ - ⌊m/5⌋ + ⌊m/30⌋ ∈ {0, 1}` and
  `ν(m) = 1` for `1 ≤ m ≤ 5`, so `ψ(N) - ψ(N/6) ≤ U(N) ≤ ψ(N)` (`chebU_le_psi`, `psi_sub_le_chebU`).
* Stirling's bounds for `log m!` give `A N - 2.5 log N - 3 ≤ U(N) ≤ A N + 4 log N + 2` for `N ≥ 30`,
  `A = (7/15) log 2 + (3/10) log 3 + (1/6) log 5 ∈ [0.8957, 0.9542]`.
* Hence `ψ(N) ≥ 0.8957 N - 2.5 log N - 3` (`psi_lower`) and, by induction over `N/6`,
  `ψ(N) ≤ 1.1451 N + 4 log² N + 101` (`psi_upper`), so
  `ψ(3n) - ψ(2n) > √(3n) log(3n)` for `n ≥ 810000`, which exceeds what the prime powers in `(2n, 3n]`
  can contribute (at most one power of each prime `p ≤ √(3n)`).
* For `2 ≤ n < 810000`, a chain of 34 primes from 3 to 1685527, each less than
  `1.5 (previous + 1)` (`chain_list_ok`).
-/

namespace DigitSums

open Finset Real ArithmeticFunction
open scoped Nat

/-- `ψ(N) = Σ_{1 ≤ n ≤ N} Λ(n)`. -/
noncomputable def chebPsi (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n

/-- **Legendre**: `log N! = Σ_{1 ≤ n ≤ N} Λ(n) ⌊N/n⌋`. -/
theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N ! : ℝ) = ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih]
    have hsplit : ∑ n ∈ Ioc 0 (N + 1), Λ n * (((N + 1) / n : ℕ) : ℝ) =
        ∑ n ∈ Ioc 0 (N + 1), Λ n * ((N / n : ℕ) : ℝ) +
          ∑ n ∈ (Ioc 0 (N + 1)).filter (· ∣ N + 1), Λ n := by
      rw [sum_filter, ← sum_add_distrib]
      apply sum_congr rfl; intro n hn
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    have hlast : ∑ n ∈ Ioc 0 (N + 1), Λ n * ((N / n : ℕ) : ℝ) =
        ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), Nat.div_eq_of_lt (Nat.lt_succ_self N)]
      simp
    have hdiv : (Ioc 0 (N + 1)).filter (· ∣ N + 1) = (N + 1).divisors := by
      ext d
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      constructor
      · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), Nat.le_of_dvd (by omega) h⟩, h⟩
    rw [hsplit, hlast, hdiv, vonMangoldt_sum]
    push_cast
    ring

/-- Chebyshev's weights: `ν(m) ∈ {0, 1}`, and `ν(m) = 1` for `1 ≤ m ≤ 5`. -/
theorem nu_le (m : ℕ) : m + m / 30 ≤ m / 2 + m / 3 + m / 5 + 1 := by omega

theorem nu_ge (m : ℕ) : m / 2 + m / 3 + m / 5 ≤ m + m / 30 := by omega

theorem nu_one {m : ℕ} (h1 : 1 ≤ m) (h5 : m ≤ 5) : m + m / 30 = m / 2 + m / 3 + m / 5 + 1 := by
  interval_cases m <;> rfl

/-- `ν` as a real number. -/
noncomputable def nuR (m : ℕ) : ℝ := (m : ℝ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 5 : ℕ) + (m / 30 : ℕ)

theorem nuR_nonneg (m : ℕ) : 0 ≤ nuR m := by
  unfold nuR
  have := nu_ge m
  have h : ((m / 2 + m / 3 + m / 5 : ℕ) : ℝ) ≤ ((m + m / 30 : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at h; linarith

theorem nuR_le_one (m : ℕ) : nuR m ≤ 1 := by
  unfold nuR
  have := nu_le m
  have h : ((m + m / 30 : ℕ) : ℝ) ≤ ((m / 2 + m / 3 + m / 5 + 1 : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at h; linarith

theorem nuR_eq_one {m : ℕ} (h1 : 1 ≤ m) (h5 : m ≤ 5) : nuR m = 1 := by
  unfold nuR
  have := nu_one h1 h5
  have h : ((m + m / 30 : ℕ) : ℝ) = ((m / 2 + m / 3 + m / 5 + 1 : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at h; linarith

/-- `log ⌊N/k⌋! = Σ_{1 ≤ n ≤ N} Λ(n) ⌊⌊N/n⌋/k⌋`. -/
theorem log_factorial_div_eq_sum (N k : ℕ) :
    Real.log ((N / k) ! : ℝ) = ∑ n ∈ Ioc 0 N, Λ n * (((N / n) / k : ℕ) : ℝ) := by
  rw [log_factorial_eq_sum]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  refine sum_subset (fun n hn => ?_) (fun n hn hn' => ?_) |>.trans (sum_congr rfl fun n _ => ?_)
  · rw [mem_Ioc] at hn ⊢; exact ⟨hn.1, hn.2.trans (Nat.div_le_self _ _)⟩
  · rw [mem_Ioc] at hn hn'
    have : N / k / n = 0 := Nat.div_eq_of_lt (by push Not at hn'; exact hn' hn.1)
    rw [this]; simp
  · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm k n]

/-- Chebyshev's `U(N)`. -/
noncomputable def chebU (N : ℕ) : ℝ :=
  Real.log (N ! : ℝ) - Real.log ((N / 2) ! : ℝ) - Real.log ((N / 3) ! : ℝ) -
    Real.log ((N / 5) ! : ℝ) + Real.log ((N / 30) ! : ℝ)

theorem chebU_eq_sum (N : ℕ) : chebU N = ∑ n ∈ Ioc 0 N, Λ n * nuR (N / n) := by
  unfold chebU nuR
  rw [log_factorial_eq_sum, log_factorial_div_eq_sum N 2, log_factorial_div_eq_sum N 3,
    log_factorial_div_eq_sum N 5, log_factorial_div_eq_sum N 30, ← sum_sub_distrib,
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro n _; ring

/-- `U(N) ≤ ψ(N)`. -/
theorem chebU_le_psi (N : ℕ) : chebU N ≤ chebPsi N := by
  rw [chebU_eq_sum, chebPsi]
  apply sum_le_sum; intro n _
  calc Λ n * nuR (N / n) ≤ Λ n * 1 :=
        mul_le_mul_of_nonneg_left (nuR_le_one _) vonMangoldt_nonneg
    _ = Λ n := mul_one _

/-- `ψ(N) - ψ(⌊N/6⌋) ≤ U(N)`. -/
theorem psi_sub_le_chebU (N : ℕ) : chebPsi N - chebPsi (N / 6) ≤ chebU N := by
  rw [chebU_eq_sum, chebPsi, chebPsi]
  have hsub : Ioc 0 (N / 6) ⊆ Ioc 0 N := Ioc_subset_Ioc_right (Nat.div_le_self _ _)
  rw [← sum_sdiff hsub, add_sub_cancel_right]
  calc ∑ n ∈ Ioc 0 N \ Ioc 0 (N / 6), Λ n
      = ∑ n ∈ Ioc 0 N \ Ioc 0 (N / 6), Λ n * nuR (N / n) := by
        apply sum_congr rfl; intro n hn
        rw [mem_sdiff, mem_Ioc, mem_Ioc] at hn
        have h1 : 1 ≤ N / n := (Nat.one_le_div_iff hn.1.1).2 hn.1.2
        have h5 : N / n ≤ 5 := by
          have : N / n < 6 := by
            rw [Nat.div_lt_iff_lt_mul hn.1.1]
            have : N / 6 < n := by push Not at hn; omega
            omega
          omega
        rw [nuR_eq_one h1 h5, mul_one]
    _ ≤ ∑ n ∈ Ioc 0 N, Λ n * nuR (N / n) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset
          (fun n _ _ => mul_nonneg vonMangoldt_nonneg (nuR_nonneg _))

/-! ### Stirling and the floor -/

/-- `m log m - m ≤ log m!` for `m ≥ 1`. -/
theorem log_factorial_ge {m : ℕ} (hm : 1 ≤ m) : (m : ℝ) * Real.log m - m ≤ Real.log (m ! : ℝ) := by
  have h := Stirling.le_log_factorial_stirling (n := m) (by omega)
  have h1 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have h2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  linarith

/-- `log m! ≤ m log m - m + (1/2) log m + 1` for `m ≥ 1`. -/
theorem log_factorial_le {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m ! : ℝ) ≤ (m : ℝ) * Real.log m - m + Real.log m / 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at hanti
  have hpos : (0 : ℝ) < √(2 * ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) / rexp 1) ^ (k + 1) := by
    positivity
  have hfac : (((k + 1)! : ℕ) : ℝ) ≤ rexp 1 / √2 *
      (√(2 * ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) / rexp 1) ^ (k + 1)) := by
    unfold Stirling.stirlingSeq at hanti
    rwa [div_le_iff₀ hpos] at hanti
  have hm0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlog := Real.log_le_log (by positivity) hfac
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_pow,
    Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_sqrt (by positivity),
    Real.log_sqrt (by positivity), Real.log_mul (by norm_num) hm0.ne'] at hlog
  push_cast at hlog ⊢
  linarith

/-- `F(y) = y log y - y`. -/
noncomputable def Fy (y : ℝ) : ℝ := y * Real.log y - y

/-- `F(m) ≤ F(y)` for `1 ≤ m ≤ y`. -/
theorem Fy_mono {m y : ℝ} (hm : 1 ≤ m) (hmy : m ≤ y) : Fy m ≤ Fy y := by
  unfold Fy
  have hy : 0 < y := by linarith
  have hm0 : 0 < m := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hy hm0)
  have h2 := Real.one_sub_inv_le_log_of_pos hy
  rw [Real.log_div hy.ne' hm0.ne', inv_div] at h1
  have e1 : m * (1 - m / y) = m - m * m / y := by ring
  have hmy' : m * m / y ≤ m := by rw [div_le_iff₀ hy]; nlinarith
  have hmlog : m * (1 - m / y) ≤ m * (Real.log y - Real.log m) :=
    mul_le_mul_of_nonneg_left h1 hm0.le
  have hylog : (y - m) * (1 - y⁻¹) ≤ (y - m) * Real.log y :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have key : (y - m) * (1 - y⁻¹) + (m - m * m / y) - (y - m) = (y - m) * (m - 1) / y := by
    field_simp; ring
  have hfin : 0 ≤ (y - m) * (m - 1) / y := by
    apply div_nonneg (mul_nonneg (by linarith) (by linarith)) hy.le
  nlinarith

/-- `F(y) - log y ≤ F(m)` for `1 ≤ m ≤ y ≤ m + 1`. -/
theorem Fy_floor {m y : ℝ} (hm : 1 ≤ m) (hmy : m ≤ y) (hy1 : y ≤ m + 1) :
    Fy y - Real.log y ≤ Fy m := by
  unfold Fy
  have hy : 0 < y := by linarith
  have hm0 : 0 < m := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy hm0)
  rw [Real.log_div hy.ne' hm0.ne'] at h1
  have hmlog : m * (Real.log y - Real.log m) ≤ m * (y / m - 1) :=
    mul_le_mul_of_nonneg_left h1 hm0.le
  have e : m * (y / m - 1) = y - m := by field_simp
  have hly : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have h3 : (y - m) * Real.log y ≤ Real.log y := by nlinarith
  nlinarith

/-- `log ⌊y⌋!` is within `[F(y) - log y, F(y) + (1/2) log y + 1]` for `y = N/k ≥ 1`. -/
theorem log_factorial_div_bounds {N k : ℕ} (hk : 0 < k) (hNk : k ≤ N) :
    Fy ((N : ℝ) / k) - Real.log ((N : ℝ) / k) ≤ Real.log ((N / k)! : ℝ) ∧
      Real.log ((N / k)! : ℝ) ≤ Fy ((N : ℝ) / k) + Real.log ((N : ℝ) / k) / 2 + 1 := by
  have hm1 : 1 ≤ N / k := (Nat.one_le_div_iff hk).2 hNk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hmy : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := Nat.cast_div_le
  have hy1 : (N : ℝ) / k ≤ ((N / k : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hkR]
    have := Nat.lt_div_mul_add hk (a := N)
    have h' : (N : ℝ) < ((N / k : ℕ) : ℝ) * k + k := by exact_mod_cast this
    nlinarith
  have hm1R : (1 : ℝ) ≤ ((N / k : ℕ) : ℝ) := by exact_mod_cast hm1
  constructor
  · have := Fy_floor hm1R hmy hy1
    have h2 := log_factorial_ge hm1
    unfold Fy at this ⊢
    linarith
  · have h1 := Fy_mono hm1R hmy
    have h2 := log_factorial_le hm1
    have h3 : Real.log ((N / k : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / k) :=
      Real.log_le_log (by linarith) hmy
    unfold Fy at h1 ⊢
    linarith

/-- Chebyshev's constant `A = (7/15) log 2 + (3/10) log 3 + (1/6) log 5`. -/
noncomputable def chebA : ℝ := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

theorem Fy_combination {N : ℝ} (hN : 0 < N) :
    Fy N - Fy (N / 2) - Fy (N / 3) - Fy (N / 5) + Fy (N / 30) = chebA * N := by
  unfold Fy chebA
  rw [Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num),
    Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num),
    show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]
  ring

/-- `0.8957 ≤ A ≤ 0.9542`. -/
theorem chebA_bounds : 0.8957 ≤ chebA ∧ chebA ≤ 0.9542 := by
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have h3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h5 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (5 : ℝ) = 2 * 2 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]; ring_nf
  have a1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  have a2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  have b1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
  have b2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
  norm_num at a1 a2 b1 b2
  unfold chebA
  rw [h3, h5]
  constructor <;> nlinarith

/-- **Chebyshev's bounds on `U`** for `N ≥ 30`. -/
theorem chebU_bounds {N : ℕ} (hN : 30 ≤ N) :
    chebA * N - 5 / 2 * Real.log N - 3 ≤ chebU N ∧
      chebU N ≤ chebA * N + 4 * Real.log N + 2 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have b1 := log_factorial_div_bounds (N := N) (k := 1) (by norm_num) (by omega)
  have b2 := log_factorial_div_bounds (N := N) (k := 2) (by norm_num) (by omega)
  have b3 := log_factorial_div_bounds (N := N) (k := 3) (by norm_num) (by omega)
  have b5 := log_factorial_div_bounds (N := N) (k := 5) (by norm_num) (by omega)
  have b30 := log_factorial_div_bounds (N := N) (k := 30) (by norm_num) hN
  simp only [Nat.div_one, Nat.cast_one, div_one] at b1
  have hc := Fy_combination hNR
  have hl : ∀ k : ℝ, 1 ≤ k → Real.log ((N : ℝ) / k) ≤ Real.log N := fun k hk =>
    Real.log_le_log (by positivity) (div_le_self hNR.le hk)
  have hl0 : ∀ k : ℝ, k ≤ N → 0 < k → 0 ≤ Real.log ((N : ℝ) / k) := fun k hk hk0 =>
    Real.log_nonneg (by rw [le_div_iff₀ hk0]; linarith)
  have hN30 : (30 : ℝ) ≤ N := by exact_mod_cast hN
  have l2 := hl 2 (by norm_num); have l3 := hl 3 (by norm_num); have l5 := hl 5 (by norm_num)
  have l30 := hl 30 (by norm_num)
  have m2 := hl0 2 (by linarith) (by norm_num); have m3 := hl0 3 (by linarith) (by norm_num)
  have m5 := hl0 5 (by linarith) (by norm_num); have m30 := hl0 30 hN30 (by norm_num)
  have lN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  push_cast at b2 b3 b5 b30
  have b1' := log_factorial_ge (m := N) (by omega)
  have hFN : Fy (N : ℝ) = (N : ℝ) * Real.log N - N := rfl
  unfold chebU
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b5.1, b5.2, b30.1, b30.2]

/-! ### Bounds on `ψ` -/

theorem log3_bounds : Real.log 2 + 1 / 3 ≤ Real.log 3 ∧ Real.log 3 ≤ Real.log 2 + 1 / 2 := by
  have h3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have a1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  have a2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  norm_num at a1 a2
  rw [h3]; constructor <;> linarith

theorem chebPsi_nonneg (N : ℕ) : 0 ≤ chebPsi N := sum_nonneg fun _ _ => vonMangoldt_nonneg

/-- `ψ(N) ≥ 0.8957 N - 2.5 log N - 3` for `N ≥ 30`. -/
theorem psi_lower {N : ℕ} (hN : 30 ≤ N) : 0.8957 * (N : ℝ) - 5 / 2 * Real.log N - 3 ≤ chebPsi N := by
  have h1 := chebU_le_psi N
  have h2 := (chebU_bounds hN).1
  have hA := chebA_bounds.1
  have hN0 : (0 : ℝ) ≤ N := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hA hN0]

/-- `ψ(N) ≤ 1.1451 N + 4 (log N)² + 101` for `N ≥ 1`. -/
theorem psi_upper : ∀ N : ℕ, 1 ≤ N → chebPsi N ≤ 1.1451 * (N : ℝ) + 4 * Real.log N ^ 2 + 101 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN1
    have hlN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
    rcases Nat.lt_or_ge N 30 with hsmall | hbig
    · -- `ψ(N) ≤ N log 32 < 101`
      have l2 := Real.log_two_lt_d9
      have h32 : Real.log 32 = 5 * Real.log 2 := by
        rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
      have hterm : ∀ n ∈ Ioc 0 N, Λ n ≤ 5 * Real.log 2 := by
        intro n hn
        rw [mem_Ioc] at hn
        calc Λ n ≤ Real.log n := vonMangoldt_le_log
          _ ≤ Real.log 32 := Real.log_le_log (by exact_mod_cast hn.1)
              (by exact_mod_cast (by omega : n ≤ 32))
          _ = 5 * Real.log 2 := h32
      have hsum : chebPsi N ≤ N * (5 * Real.log 2) := by
        calc chebPsi N ≤ ∑ _n ∈ Ioc 0 N, 5 * Real.log 2 := sum_le_sum hterm
          _ = N * (5 * Real.log 2) := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]; simp
      have hN29 : (N : ℝ) ≤ 29 := by exact_mod_cast (by omega : N ≤ 29)
      have hN0 : (0 : ℝ) ≤ N := by positivity
      nlinarith [sq_nonneg (Real.log N)]
    · have h6 : 1 ≤ N / 6 := by omega
      have IH := ih (N / 6) (by omega) h6
      have hU := (chebU_bounds hbig).2
      have hsub := psi_sub_le_chebU N
      have hA := chebA_bounds.2
      have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hd : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := Nat.cast_div_le
      have hd1 : (1 : ℝ) ≤ ((N / 6 : ℕ) : ℝ) := by exact_mod_cast h6
      have hl0 : 0 ≤ Real.log ((N / 6 : ℕ) : ℝ) := Real.log_nonneg hd1
      have hl1 : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log N - Real.log 6 := by
        rw [← Real.log_div hNR.ne' (by norm_num)]
        exact Real.log_le_log (by linarith) hd
      have hsq : Real.log ((N / 6 : ℕ) : ℝ) ^ 2 ≤ (Real.log N - Real.log 6) ^ 2 :=
        pow_le_pow_left₀ hl0 hl1 2
      -- `log 6 ∈ [1.7196, 1.8864]`, `log N ≥ log 16 ≥ 2.77`
      have l2a := Real.log_two_gt_d9
      have l2b := Real.log_two_lt_d9
      obtain ⟨l3a, l3b⟩ := log3_bounds
      have h6e : Real.log 6 = Real.log 2 + Real.log 3 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have hL : 4 * Real.log 2 ≤ Real.log N := by
        have e16 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
        rw [← e16]
        exact Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16 ≤ N))
      have hAN : chebA * N ≤ 0.9542 * N := mul_le_mul_of_nonneg_right hA hNR.le
      have hkey : 4 * (Real.log N - Real.log 6) ^ 2 + 4 * Real.log N + 2 ≤ 4 * Real.log N ^ 2 := by
        nlinarith
      nlinarith

/-! ### The prime powers in `(2n, 3n]` -/

/-- The non-prime `m ∈ (2n, 3n]` contribute at most `√(3n) log(3n)` to `ψ(3n) - ψ(2n)`: they
are prime powers `p^k`, `k ≥ 2`, with `p ≤ √(3n)` and at most one for each `p`. -/
theorem sum_nonprime_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ (Ioc (2 * n) (3 * n)).filter (fun m => ¬ m.Prime), Λ m ≤
      Real.sqrt (3 * n) * Real.log (3 * n) := by
  classical
  set A := (Ioc (2 * n) (3 * n)).filter (fun m => ¬ m.Prime) with hA
  set S := A.filter (fun m => Λ m ≠ 0) with hS
  have hsum : ∑ m ∈ A, Λ m = ∑ m ∈ S, Λ m := (sum_filter_ne_zero _).symm
  -- each `m ∈ S` is `p^k`, `k ≥ 2`
  have hpow : ∀ m ∈ S, ∃ p k, p.Prime ∧ 2 ≤ k ∧ p ^ k = m ∧ 2 * n < m ∧ m ≤ 3 * n := by
    intro m hm
    rw [hS, hA, mem_filter, mem_filter, mem_Ioc] at hm
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 (vonMangoldt_ne_zero_iff.1 hm.2)
    refine ⟨p, k, hp, ?_, rfl, hm.1.1.1, hm.1.1.2⟩
    by_contra h
    have : k = 1 := by omega
    subst this
    exact hm.1.2 (by simpa using hp)
  have hminFac : ∀ p k : ℕ, p.Prime → 1 ≤ k → (p ^ k).minFac = p := by
    intro p k hp hk
    have hne : p ^ k ≠ 1 := (Nat.one_lt_pow (by omega) hp.one_lt).ne'
    have hq := Nat.minFac_prime hne
    exact (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have hcard : S.card ≤ (Icc 1 (Nat.sqrt (3 * n))).card := by
    refine card_le_card_of_injOn (fun m => m.minFac) (fun m hm => ?_) (fun m₁ h₁ m₂ h₂ he => ?_)
    · obtain ⟨p, k, hp, hk, rfl, h2, h3⟩ := hpow m hm
      simp only [mem_coe, mem_Icc]
      rw [hminFac p k hp (by omega)]
      refine ⟨hp.one_lt.le, Nat.le_sqrt.2 ?_⟩
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
        _ ≤ 3 * n := h3
    · obtain ⟨p, a, hp, ha, rfl, h2a, h3a⟩ := hpow m₁ h₁
      obtain ⟨q, b, hq, hb, rfl, h2b, h3b⟩ := hpow m₂ h₂
      simp only at he
      rw [hminFac p a hp (by omega), hminFac q b hq (by omega)] at he
      subst he
      by_contra hne
      have hab : a ≠ b := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne hab with h | h
      · have : p ^ (a + 1) ≤ p ^ b := Nat.pow_le_pow_right hp.pos h
        rw [pow_succ] at this
        have : 2 * p ^ a ≤ p ^ a * p := by nlinarith [hp.two_le]
        omega
      · have : p ^ (b + 1) ≤ p ^ a := Nat.pow_le_pow_right hp.pos h
        rw [pow_succ] at this
        have : 2 * p ^ b ≤ p ^ b * p := by nlinarith [hp.two_le]
        omega
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have hlog : ∀ m ∈ S, Λ m ≤ Real.log (3 * n) := by
    intro m hm
    obtain ⟨-, -, -, -, -, h2, h3⟩ := hpow m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h3' : (m : ℝ) ≤ 3 * n := by exact_mod_cast h3
    calc Λ m ≤ Real.log m := vonMangoldt_le_log
      _ ≤ Real.log (3 * n) := Real.log_le_log hm0 h3'
  have hlog0 : 0 ≤ Real.log (3 * (n : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  rw [hsum]
  calc ∑ m ∈ S, Λ m ≤ ∑ _m ∈ S, Real.log (3 * n) := sum_le_sum hlog
    _ = S.card * Real.log (3 * n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Nat.sqrt (3 * n) : ℝ) * Real.log (3 * n) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog0
    _ ≤ Real.sqrt (3 * n) * Real.log (3 * n) := by
        apply mul_le_mul_of_nonneg_right _ hlog0
        have := Real.nat_sqrt_le_real_sqrt (a := 3 * n)
        push_cast at this; exact this

/-! ### Large `n` -/

/-- For `n ≥ 810000`, `ψ(3n) - ψ(2n) > √(3n) log(3n)`. -/
theorem key_large {n : ℕ} (hn : 810000 ≤ n) :
    Real.sqrt (3 * n) * Real.log (3 * n) < chebPsi (3 * n) - chebPsi (2 * n) := by
  set x : ℝ := (n : ℝ) with hx
  have hx0 : (810000 : ℝ) ≤ x := by rw [hx]; exact_mod_cast hn
  set t := Real.sqrt (Real.sqrt x) with ht
  have hsx : 900 ≤ Real.sqrt x := by
    rw [show (900 : ℝ) = Real.sqrt 810000 by
      rw [show (810000 : ℝ) = 900 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx0
  have ht30 : 30 ≤ t := by
    rw [ht, show (30 : ℝ) = Real.sqrt 900 by
      rw [show (900 : ℝ) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hsx
  have ht2 : t ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht4 : t ^ 4 = x := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2, Real.sq_sqrt (by linarith)]
  have hlogx : Real.log x ≤ 4 * t - 4 := by
    rw [← ht4, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < t)
    push_cast; linarith
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  obtain ⟨l3a, l3b⟩ := log3_bounds
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have h3x : Real.log (3 * x) = Real.log 3 + Real.log x :=
    Real.log_mul (by norm_num) (by linarith)
  have h2x : Real.log (2 * x) = Real.log 2 + Real.log x :=
    Real.log_mul (by norm_num) (by linarith)
  have hs3 : Real.sqrt (3 * x) ≤ 1.7321 * t ^ 2 := by
    rw [Real.sqrt_mul (by norm_num), ← ht2]
    have : Real.sqrt 3 ≤ 1.7321 := by
      rw [show (1.7321 : ℝ) = Real.sqrt (1.7321 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [sq_nonneg t]
  have low := psi_lower (N := 3 * n) (by omega)
  have up := psi_upper (2 * n) (by omega)
  push_cast at low up
  rw [h3x] at low ⊢
  rw [h2x] at up
  -- the bounds in terms of `t`
  have hL3 : Real.log 3 + Real.log x ≤ 4 * t := by linarith
  have hL30 : 0 ≤ Real.log 3 + Real.log x := by linarith
  have hL2 : Real.log 2 + Real.log x ≤ 4 * t := by linarith
  have hL20 : 0 ≤ Real.log 2 + Real.log x := by linarith
  have hsq : (Real.log 2 + Real.log x) ^ 2 ≤ 16 * t ^ 2 := by nlinarith
  have hprod : Real.sqrt (3 * x) * (Real.log 3 + Real.log x) ≤ 1.7321 * t ^ 2 * (4 * t) :=
    mul_le_mul hs3 hL3 hL30 (by positivity)
  have h1 : 30 * t ^ 3 ≤ t ^ 4 := by
    have := mul_le_mul_of_nonneg_right ht30 (by positivity : (0 : ℝ) ≤ t ^ 3); nlinarith
  have h2 : 30 * t ^ 2 ≤ t ^ 3 := by
    have := mul_le_mul_of_nonneg_right ht30 (by positivity : (0 : ℝ) ≤ t ^ 2); nlinarith
  have h3 : 30 * t ≤ t ^ 2 := by
    have := mul_le_mul_of_nonneg_right ht30 (by positivity : (0 : ℝ) ≤ t); nlinarith
  have hpoly : 1.7321 * t ^ 2 * (4 * t) < 0.3969 * t ^ 4 - 10 * t - 64 * t ^ 2 - 104 := by
    have e : 1.7321 * t ^ 2 * (4 * t) = 6.9284 * t ^ 3 := by ring
    rw [e]; linarith
  rw [ht4] at hpoly
  linarith

theorem prime_btwn_large {n : ℕ} (hn : 810000 ≤ n) : ∃ p, p.Prime ∧ 2 * n < p ∧ p < 3 * n := by
  by_contra hno
  push Not at hno
  have hall : (Ioc (2 * n) (3 * n)).filter (fun m => ¬ m.Prime) = Ioc (2 * n) (3 * n) := by
    apply filter_true_of_mem
    intro m hm hp
    rw [mem_Ioc] at hm
    have h3 := hno m hp hm.1
    have hm3 : m = 3 * n := by omega
    rw [hm3, Nat.prime_mul_iff] at hp
    rcases hp with ⟨-, h1⟩ | ⟨-, h1⟩ <;> omega
  have hdiff : chebPsi (3 * n) - chebPsi (2 * n) = ∑ m ∈ Ioc (2 * n) (3 * n), Λ m := by
    unfold chebPsi
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le (2 * n)) (by omega : 2 * n ≤ 3 * n)]
    ring
  have hle := sum_nonprime_le n (by omega)
  rw [hall, ← hdiff] at hle
  have := key_large hn
  linarith

/-! ### Small `n`: a chain of primes -/

/-- Consecutive entries `a, b` of the list: `b` is a prime `≥ 3` with `2b < 3(a + 1)`. -/
def chainOK : List ℕ → Prop
  | a :: b :: rest => 3 ≤ b ∧ b.Prime ∧ 2 * b < 3 * (a + 1) ∧ chainOK (b :: rest)
  | _ => True

theorem chain_cover : ∀ (L : List ℕ) (a : ℕ), chainOK (a :: L) → ∀ n, a < 2 * n →
    (∃ b ∈ L, 2 * n ≤ b) → ∃ p, p.Prime ∧ 2 * n < p ∧ p < 3 * n
  | [], _, _, _, _, ⟨_, hb, _⟩ => absurd hb List.not_mem_nil
  | b :: rest, a, h, n, han, ⟨c, hc, hnc⟩ => by
    obtain ⟨h3, hp, hstep, hrest⟩ := h
    by_cases hnb : 2 * n ≤ b
    · refine ⟨b, hp, ?_, by omega⟩
      rcases Nat.lt_or_ge (2 * n) b with h | h
      · exact h
      · exfalso
        have hb : b = 2 * n := by omega
        rcases hp.eq_one_or_self_of_dvd 2 ⟨n, hb⟩ with h2 | h2 <;> omega
    · push Not at hnb
      rcases List.mem_cons.1 hc with rfl | hc'
      · omega
      · exact chain_cover rest b hrest n hnb ⟨c, hc', hnc⟩

theorem chain_list_ok : chainOK [3, 5, 7, 11, 17, 23, 31, 47, 71, 107, 157, 233, 349, 523, 773,
    1153, 1723, 2579, 3863, 5791, 8681, 13009, 19507, 29251, 43867, 65789, 98669, 147997, 221989,
    332951, 499423, 749129, 1123693, 1685527] := by
  simp only [chainOK]
  norm_num

/-- **A prime in `(2N, 3N)` for every `N > 1`.** -/
theorem exists_prime_btwn_two_three {N : ℕ} (hN : 1 < N) :
    ∃ p, p.Prime ∧ 2 * N < p ∧ p < 3 * N := by
  rcases Nat.lt_or_ge N 810000 with h | h
  · exact chain_cover _ 3 chain_list_ok N (by omega) ⟨1685527, by simp, by omega⟩
  · exact prime_btwn_large h

end DigitSums

#print axioms DigitSums.log_factorial_eq_sum
#print axioms DigitSums.chebU_le_psi
#print axioms DigitSums.psi_sub_le_chebU
#print axioms DigitSums.log_factorial_le
#print axioms DigitSums.chebA_bounds
#print axioms DigitSums.chebU_bounds
#print axioms DigitSums.psi_lower
#print axioms DigitSums.psi_upper
#print axioms DigitSums.sum_nonprime_le
#print axioms DigitSums.key_large
#print axioms DigitSums.chain_list_ok
#print axioms DigitSums.exists_prime_btwn_two_three
