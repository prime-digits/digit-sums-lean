/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L025 (Part 3 — revision addressing R078 F5 & F6):
- `psi_sub_theta_le_three_sqrt`: unconditional `ψ(x) - θ(x) ≤ 3 √x` for all `x ≥ 0`.
- `cor_wg14_polylog_full`: `cor:wg14-polylog` including BOTH `2^L / (19 √L) ≤ primeSum n`
  AND the unweighted prime count `n / (14 * L^(3/2)) ≤ #{p < n prime : s(p) = s(n - p)}`,
  wired from the seven non-Vinogradov published inputs only.
- `cor_wgGJ_iii_a` and `cor_wgGJ_iii_b`: BOTH parts (iii)(a) and (iii)(b) of `cor:wgGJ`
  with the exact `+ 3 √n` remainder, wired unconditionally from `D8TheoremNI.thmNWith` /
  `D8TheoremNI.thmNpWith` (with `CN = 7068`, zero hypotheses), together with the parametric
  versions `cor_wgGJ_iii_a_with` / `cor_wgGJ_iii_b_with` for any `ThmNWith CN` / `ThmNpWith CN`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/
import Mathlib
import DigitSums.D8Assembly
import DigitSums.D8CorZ
import DigitSums.D8TheoremNI
import DigitSums.D8TheoremRpoly13
import DigitSums.D8Windows8

set_option autoImplicit false

namespace DigitSums.D8Section2v2

open Finset Real ArithmeticFunction DigitSums DigitSums.D8Coverage DigitSums.D8Interfaces
  DigitSums.D8Assembly
open Filter Topology

/-! ## 1. Unconditional Chebyshev prime-power bound `ψ(x) - θ(x) ≤ 3 √x` -/

/-- For every `x ≥ 16384 = 2^14`, `ψ(x) - θ(x) ≤ 3 √x`, proved from Mathlib's
`Chebyshev.psi_eq_sum_theta` and `Chebyshev.theta_le_log4_mul_x`. -/
private lemma psi_sub_theta_le_three_sqrt_large {x : ℝ} (hx : 16384 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 3 * Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
  have hlog4 : Real.log 4 < 1.3864 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
  set M := ⌊Real.log x / Real.log 2⌋₊
  have hM14 : 14 ≤ M := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlog2_pos]
    calc (14 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (14 : ℕ)) := by rw [Real.log_pow]; norm_num
      _ = Real.log 16384 := by norm_num
      _ ≤ Real.log x := Real.log_le_log (by norm_num) hx
  rw [Chebyshev.psi_eq_sum_theta hx0]
  have h1mem : 1 ∈ Icc 1 M := mem_Icc.2 ⟨le_rfl, by omega⟩
  have hIcc1 : Icc 1 M = insert 1 (Icc 2 M) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  rw [hIcc1, Finset.sum_insert (by simp)]
  simp only [Nat.cast_one, div_one, Real.rpow_one, add_sub_cancel_left]
  -- Split `Icc 2 M` into `2`, `3`, `4`, and `Icc 5 M`
  have hIcc2 : Icc 2 M = insert 2 (insert 3 (insert 4 (Icc 5 M))) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  rw [hIcc2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  -- Bound each term by `log 4 * x^(1/k)`
  have ht2 : Chebyshev.theta (x ^ (1 / (2 : ℝ))) ≤ Real.log 4 * Real.sqrt x := by
    rw [← Real.sqrt_eq_rpow]
    exact Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg x)
  have ht3 : Chebyshev.theta (x ^ (1 / (3 : ℝ))) ≤ Real.log 4 * x ^ (1 / (3 : ℝ)) :=
    Chebyshev.theta_le_log4_mul_x (by positivity)
  have ht4 : Chebyshev.theta (x ^ (1 / (4 : ℝ))) ≤ Real.log 4 * x ^ (1 / (4 : ℝ)) :=
    Chebyshev.theta_le_log4_mul_x (by positivity)
  have htail : ∑ k ∈ Icc 5 M, Chebyshev.theta (x ^ (1 / (k : ℝ))) ≤
      (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / (5 : ℝ))) := by
    have hterm : ∀ k ∈ Icc 5 M, Chebyshev.theta (x ^ (1 / (k : ℝ))) ≤ Real.log 4 * x ^ (1 / (5 : ℝ)) := by
      intro k hk
      have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.1 hk).1
      refine le_trans (Chebyshev.theta_le_log4_mul_x (by positivity)) ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num))
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (one_div_le_one_div_of_le (by norm_num) hk5)
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
    have hcard : ((M + 1 - 5 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : M + 1 - 5 ≤ M)
    exact le_trans hcard (Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le))
  -- Compare `x^(1/3)`, `x^(1/4)`, and `(log x / log 2) * x^(1/5)` to `√x`
  have hx_sqrt_eq : Real.sqrt x = x ^ (1 / (2 : ℝ)) := Real.sqrt_eq_rpow x
  have h3_le : x ^ (1 / (3 : ℝ)) ≤ (1 / 5 : ℝ) * Real.sqrt x := by
    rw [hx_sqrt_eq]
    have h1 : (5 : ℝ) ^ (6 : ℕ) ≤ x := by linarith
    have h2 : (5 : ℝ) ≤ x ^ (1 / (6 : ℝ)) := by
      have := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rwa [← Real.rpow_natCast (5 : ℝ) 6, ← Real.rpow_mul (by norm_num),
        show ((6 : ℕ) : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one] at this
    have h3 : x ^ (1 / (3 : ℝ)) * x ^ (1 / (6 : ℝ)) = x ^ (1 / (2 : ℝ)) := by
      rw [← Real.rpow_add hxpos]; norm_num
    nlinarith [Real.rpow_pos_of_pos hxpos (1 / 3 : ℝ)]
  have h4_le : x ^ (1 / (4 : ℝ)) ≤ (1 / 11 : ℝ) * Real.sqrt x := by
    rw [hx_sqrt_eq]
    have h1 : (11 : ℝ) ^ (4 : ℕ) ≤ x := by linarith
    have h2 : (11 : ℝ) ≤ x ^ (1 / (4 : ℝ)) := by
      have := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_natCast (11 : ℝ) 4, ← Real.rpow_mul (by norm_num),
        show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at this
    have h3 : x ^ (1 / (4 : ℝ)) * x ^ (1 / (4 : ℝ)) = x ^ (1 / (2 : ℝ)) := by
      rw [← Real.rpow_add hxpos]; norm_num
    nlinarith [Real.rpow_pos_of_pos hxpos (1 / 4 : ℝ)]
  have h5_le : (Real.log x / Real.log 2) * x ^ (1 / (5 : ℝ)) ≤ 0.85 * Real.sqrt x := by
    set u := x ^ (1 / (10 : ℝ))
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hxpos _
    have hu10 : u ^ (10 : ℕ) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
    have hu_ge : (2.6 : ℝ) ≤ u := by
      have h1 : (2.6 : ℝ) ^ (10 : ℕ) ≤ x := by norm_num at *; linarith
      have := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rwa [← Real.rpow_natCast (2.6 : ℝ) 10, ← Real.rpow_mul (by norm_num),
        show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at this
    have hlog26 : Real.log 2.6 < 0.956 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.956) 6
      simp [Finset.sum_range_succ, Nat.factorial] at hexp
      norm_num at hexp
      rw [show (0.956 : ℝ) = 239 / 250 by norm_num]
      linarith
    have hlogu : Real.log u ≤ 0.385 * u := by
      have h1 : Real.log (u / 2.6) ≤ u / 2.6 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hu_pos.ne' (by norm_num)] at h1
      have h2 : u / 2.6 ≤ 0.385 * u := (div_le_iff₀ (by norm_num)).2 (by linarith)
      linarith
    have hlogx : Real.log x = 10 * Real.log u := by
      rw [← hu10, Real.log_pow]; norm_num
    have hux : x ^ (1 / (5 : ℝ)) * u ^ (3 : ℕ) = Real.sqrt x := by
      rw [hx_sqrt_eq, ← Real.rpow_natCast u 3, show u = x ^ (1 / (10 : ℝ)) from rfl,
        ← Real.rpow_mul hx0, ← Real.rpow_add hxpos]
      norm_num
    have hdiv_le : Real.log x / Real.log 2 ≤ 0.85 * u ^ (3 : ℕ) := by
      rw [div_le_iff₀ hlog2_pos, hlogx]
      have hu3 : 6.76 * u ≤ u ^ (3 : ℕ) := by
        have hsq : 6.76 ≤ u * u := by nlinarith
        have hc : u ^ (3 : ℕ) = (u * u) * u := by ring
        rw [hc]; nlinarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hdiv_le (by positivity : (0 : ℝ) ≤ x ^ (1 / (5 : ℝ)))
    linarith [show 0.85 * u ^ (3 : ℕ) * x ^ (1 / (5 : ℝ)) = 0.85 * Real.sqrt x by linarith [hux]]
  -- Combine all four terms
  have hsum : Chebyshev.theta (x ^ (1 / (2 : ℝ))) +
      (Chebyshev.theta (x ^ (1 / (3 : ℝ))) +
        (Chebyshev.theta (x ^ (1 / (4 : ℝ))) +
          ∑ k ∈ Icc 5 M, Chebyshev.theta (x ^ (1 / (k : ℝ))))) ≤
      Real.log 4 * (Real.sqrt x + (1 / 5) * Real.sqrt x + (1 / 11) * Real.sqrt x + 0.85 * Real.sqrt x) := by
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h1 : Real.log 4 * x ^ (1 / (3 : ℝ)) ≤ Real.log 4 * ((1 / 5 : ℝ) * Real.sqrt x) :=
      mul_le_mul_of_nonneg_left h3_le hlog4_nn
    have h2 : Real.log 4 * x ^ (1 / (4 : ℝ)) ≤ Real.log 4 * ((1 / 11 : ℝ) * Real.sqrt x) :=
      mul_le_mul_of_nonneg_left h4_le hlog4_nn
    have h3 : (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / (5 : ℝ))) ≤
        Real.log 4 * (0.85 * Real.sqrt x) := by
      have := mul_le_mul_of_nonneg_left h5_le hlog4_nn
      linarith
    linarith
  have hcoeff : Real.log 4 * (1 + 1 / 5 + 1 / 11 + 0.85) ≤ 3 := by linarith
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  calc Chebyshev.theta (x ^ (1 / (2 : ℝ))) +
      (Chebyshev.theta (x ^ (1 / (3 : ℝ))) +
        (Chebyshev.theta (x ^ (1 / (4 : ℝ))) +
          ∑ k ∈ Icc 5 M, Chebyshev.theta (x ^ (1 / (k : ℝ)))))
      ≤ Real.log 4 * (1 + 1 / 5 + 1 / 11 + 0.85) * Real.sqrt x := by linarith
    _ ≤ 3 * Real.sqrt x := mul_le_mul_of_nonneg_right hcoeff hsqrt_nn

/-- Explicit list of all primes `p ≤ 127`. -/
private def primesLe127List : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

private def primesLe127 : Finset ℕ := primesLe127List.toFinset

private def hasSmallDiv (p : ℕ) : Bool :=
  [2, 3, 5, 7, 11].any (fun d => decide (d < p ∧ p % d = 0))

private lemma primesLe127_complete_bool :
    (List.range' 2 126).all (fun p => primesLe127List.contains p || hasSmallDiv p) = true := by
  decide

private lemma mem_primesLe127 {p : ℕ} (hp : p.Prime) (h127 : p ≤ 127) : p ∈ primesLe127 := by
  have hmem : p ∈ List.range' 2 126 := by
    have := hp.two_le
    rw [List.mem_range']; exact ⟨p - 2, by omega, by omega⟩
  have hcheck := List.all_eq_true.1 primesLe127_complete_bool p hmem
  rcases Bool.or_eq_true_iff.1 hcheck with hin | hdiv
  · rw [primesLe127, List.mem_toFinset]
    exact List.contains_iff_mem.1 hin
  · exfalso
    unfold hasSmallDiv at hdiv
    rcases List.any_eq_true.1 hdiv with ⟨d, hd_mem, hd_prop⟩
    have ⟨hlt, hmod⟩ := of_decide_eq_true hd_prop
    have hd2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
      rcases hd_mem with rfl | rfl | rfl | rfl | rfl <;> omega
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private lemma primesLe127_prime_bool :
    primesLe127List.all (fun p => decide (2 ≤ p ∧ p ≤ 127) && !hasSmallDiv p) = true := by
  decide

private lemma primesLe127_prime {p : ℕ} (hp : p ∈ primesLe127) : p.Prime := by
  rw [primesLe127, List.mem_toFinset] at hp
  have hcheck := List.all_eq_true.1 primesLe127_prime_bool p hp
  have ⟨hbounds, hnodiv⟩ := Bool.and_eq_true_iff.1 hcheck
  have ⟨h2, hp127⟩ := of_decide_eq_true hbounds
  have hnd : ∀ d ∈ [2, 3, 5, 7, 11], d < p → p % d ≠ 0 := by
    intro d hd hlt hmod
    have : hasSmallDiv p = true := List.any_eq_true.2 ⟨d, hd, decide_eq_true ⟨hlt, hmod⟩⟩
    simp [this] at hnodiv
  refine Nat.prime_def_lt'.2 ⟨by omega, fun m hm2 hmlt hdvd => ?_⟩
  have hle : m ≤ 11 ∨ p / m ≤ 11 := by
    by_contra h; push Not at h
    have h1 : 12 ≤ m := by omega
    have h2 : 12 ≤ p / m := by omega
    have h3 : m * (p / m) = p := Nat.mul_div_cancel' hdvd
    nlinarith
  have hprime_dvd : ∃ d ∈ [2, 3, 5, 7, 11], d < p ∧ p % d = 0 := by
    rcases hle with hm11 | hq11
    · set q := m.minFac
      have hq_pr : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd_m : q ∣ m := Nat.minFac_dvd m
      have hq_le : q ≤ 11 := le_trans (Nat.le_of_dvd (by omega) hq_dvd_m) hm11
      have hq_mem : q ∈ [2, 3, 5, 7, 11] := by
        have hq2 := hq_pr.two_le
        by_cases h : q ∈ [2, 3, 5, 7, 11]
        · exact h
        · exfalso
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
          have hcomp : q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 9 ∨ q = 10 := by omega
          rcases hcomp with hq | hq | hq | hq | hq <;> rw [hq] at hq_pr <;>
            exact absurd hq_pr (by decide)
      exact ⟨q, hq_mem, lt_of_le_of_lt (Nat.le_of_dvd (by omega) hq_dvd_m) hmlt,
        Nat.mod_eq_zero_of_dvd (dvd_trans hq_dvd_m hdvd)⟩
    · have hq2 : 2 ≤ p / m := by
        have h3 : m * (p / m) = p := Nat.mul_div_cancel' hdvd; nlinarith
      have hqlt : p / m < p := Nat.div_lt_self (by omega) (by omega)
      set q := (p / m).minFac
      have hq_pr : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ p / m := Nat.minFac_dvd (p / m)
      have hq_le : q ≤ 11 := le_trans (Nat.le_of_dvd (by omega) hq_dvd) hq11
      have hq_mem : q ∈ [2, 3, 5, 7, 11] := by
        have hq2' := hq_pr.two_le
        by_cases h : q ∈ [2, 3, 5, 7, 11]
        · exact h
        · exfalso
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
          have hcomp : q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 9 ∨ q = 10 := by omega
          rcases hcomp with hq | hq | hq | hq | hq <;> rw [hq] at hq_pr <;>
            exact absurd hq_pr (by decide)
      exact ⟨q, hq_mem, lt_of_le_of_lt (Nat.le_of_dvd (by omega) hq_dvd) hqlt,
        Nat.mod_eq_zero_of_dvd (dvd_trans hq_dvd (Nat.div_dvd_of_dvd hdvd))⟩
  rcases hprime_dvd with ⟨d, hd, hlt, hmod⟩
  exact hnd d hd hlt hmod

private lemma minFac_pow_prime {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : (p ^ k).minFac = p := by
  have hne : p ^ k ≠ 1 := by
    have : 2 ^ 1 ≤ p ^ k := (Nat.pow_le_pow_left hp.two_le 1).trans (Nat.pow_le_pow_right hp.pos hk)
    omega
  have hpr : (p ^ k).minFac.Prime := Nat.minFac_prime hne
  have hdvd : (p ^ k).minFac ∣ p := hpr.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
  exact (Nat.prime_dvd_prime_iff_eq hpr hp).1 hdvd

/-- Purely structural kernel-computable bit length for `n < 2^64`. -/
private def bitLenAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if n < 2 ^ k then bitLenAux k n else k + 1

private def bitLen (n : ℕ) : ℕ := bitLenAux 64 n

private lemma lt_two_pow_bitLenAux : ∀ k n : ℕ, n < 2 ^ k → n < 2 ^ bitLenAux k n
  | 0, n, h => h
  | k + 1, n, h => by
    unfold bitLenAux
    split_ifs with hlt
    · exact lt_two_pow_bitLenAux k n hlt
    · exact h

private lemma lt_two_pow_bitLen {n : ℕ} (hn : n < 2 ^ 64) : n < 2 ^ bitLen n :=
  lt_two_pow_bitLenAux 64 n hn

/-- Fast kernel-computable upper bound for `ψ(N) - θ(N)` (`N < 16384`) by summing directly over
primes `p ≤ 127` and exponents `2 ≤ k ≤ 13` with `p^k ≤ N`. -/
private def ppWeightBound (N : ℕ) : ℕ :=
  (primesLe127List.map fun p =>
    ((List.range' 2 12).countP (fun k => decide (p ^ k ≤ N))) * bitLen (p ^ 8)).sum

private lemma ppWeightBound_small_bool :
    (List.range' 2 12).all (fun j => decide ((ppWeightBound (2 ^ (j + 1) - 1) * 7) ^ 2 ≤ 240 ^ 2 * 2 ^ j)) = true := by
  decide

private lemma ppWeightBound_small_check {j : ℕ} (hj2 : 2 ≤ j) (hj13 : j ≤ 13) :
    (ppWeightBound (2 ^ (j + 1) - 1) * 7) ^ 2 ≤ 240 ^ 2 * 2 ^ j := by
  have hmem : j ∈ List.range' 2 12 := List.mem_range'.2 ⟨j - 2, by omega, by omega⟩
  exact of_decide_eq_true (List.all_eq_true.1 ppWeightBound_small_bool j hmem)

private lemma primesLe127List_nodup : primesLe127List.Nodup := by decide

private lemma list_map_sum_eq_toFinset_sum (l : List ℕ) (hl : l.Nodup) (f : ℕ → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x :=
  (List.sum_toFinset f hl).symm

private lemma ppWeightBound_eq_finset (N : ℕ) :
    ppWeightBound N = ∑ p ∈ primesLe127,
      ((Icc 2 13).filter (fun k => p ^ k ≤ N)).card * bitLen (p ^ 8) := by
  unfold ppWeightBound primesLe127
  rw [list_map_sum_eq_toFinset_sum primesLe127List primesLe127List_nodup]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  have hnodup : (List.range' 2 12).Nodup := List.nodup_range'
  have hset : (List.range' 2 12).toFinset = Icc 2 13 := by
    ext k; simp only [List.mem_toFinset, List.mem_range', mem_Icc]
    exact ⟨fun ⟨i, hi, heq⟩ => by omega, fun ⟨h1, h2⟩ => ⟨k - 2, by omega, by omega⟩⟩
  rw [← hset, List.countP_eq_length_filter]
  have hfnodup : ((List.range' 2 12).filter (fun k => decide (p ^ k ≤ N))).Nodup := hnodup.filter _
  rw [← List.toFinset_card_of_nodup hfnodup]
  congr 1
  ext k; simp [List.mem_filter]

set_option maxHeartbeats 400000 in
/-- **Unconditional Chebyshev prime-power bound:** `ψ(x) - θ(x) ≤ 3 √x` for all `x ≥ 0`. -/
theorem psi_sub_theta_le_three_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 3 * Real.sqrt x := by
  by_cases hbig : 16384 ≤ x
  · exact psi_sub_theta_le_three_sqrt_large hbig
  · push Not at hbig
    -- Express `ψ(x) - θ(x)` as a sum over proper prime powers `u ≤ ⌊x⌋₊`
    have hdiff_eq : Chebyshev.psi x - Chebyshev.theta x =
        ∑ u ∈ (Icc 4 ⌊x⌋₊).filter (fun u => ¬ u.Prime ∧ IsPrimePow u), Real.log u.minFac := by
      unfold Chebyshev.psi Chebyshev.theta
      rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
      have hsub : (Icc 4 ⌊x⌋₊).filter (fun u => ¬ u.Prime ∧ IsPrimePow u) ⊆ Ioc 0 ⌊x⌋₊ := by
        intro u hu; simp only [mem_filter, mem_Icc, mem_Ioc] at hu ⊢; omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun u hu => ?_
        have hu' := mem_filter.1 hu
        simp only [hu'.2.1, ↓reduceIte, sub_zero]
        rw [ArithmeticFunction.vonMangoldt_apply, if_pos hu'.2.2]
      · intro u hu hnot
        simp only [mem_filter, mem_Icc, mem_Ioc, not_and] at hu hnot
        by_cases hp : u.Prime
        · simp [hp, vonMangoldt_apply_prime hp]
        · simp only [hp, ↓reduceIte, sub_zero]
          by_cases hpp : IsPrimePow u
          · exfalso
            have hu4 : 4 ≤ u := by
              rcases hpp with ⟨p, k, hp', hk, rfl⟩
              have hp2 : 2 ≤ p := hp'.nat_prime.two_le
              have hk2 : 2 ≤ k := by
                by_contra h1; push Not at h1
                have hk1 : k = 1 := by omega
                subst hk1; simp at hp; exact hp hp'.nat_prime
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ p ^ k := (Nat.pow_le_pow_left hp2 2).trans (Nat.pow_le_pow_right (by omega) hk2)
            exact hnot ⟨hu4, hu.2⟩ hp hpp
          · rw [ArithmeticFunction.vonMangoldt_apply, if_neg hpp]
    by_cases hx4 : ⌊x⌋₊ < 4
    · rw [hdiff_eq, Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty]
      positivity
    · push Not at hx4
      set N := ⌊x⌋₊
      have hNlt : N < 16384 := by
        exact_mod_cast (lt_of_le_of_lt (Nat.floor_le hx) hbig)
      set j := Nat.log 2 N
      have hj2 : 2 ≤ j :=
        (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by omega)
      have hj13 : j ≤ 13 := by
        have hlt : N < 2 ^ 14 := by omega
        exact Nat.lt_succ_iff.1 ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).2 hlt)
      have hN_lo : 2 ^ j ≤ N := Nat.pow_log_le_self 2 (by omega)
      have hN_hi : N ≤ 2 ^ (j + 1) - 1 := by
        have hlt : N < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
        omega
      rw [hdiff_eq]
      have hlog_le : ∀ u ∈ (Icc 4 N).filter (fun u => ¬ u.Prime ∧ IsPrimePow u),
          Real.log (u.minFac : ℝ) ≤ (bitLen (u.minFac ^ 8) : ℝ) * (7 / 80 : ℝ) := by
        intro u hu
        have hp_pos : 0 < u.minFac := Nat.minFac_pos u
        have hmf_le : u.minFac ≤ N := le_trans (Nat.minFac_le (by have := (mem_Icc.1 (mem_filter.1 hu).1).1; omega)) (mem_Icc.1 (mem_filter.1 hu).1).2
        have hlt64 : u.minFac ^ 8 < 2 ^ 64 := by
          have h1 : u.minFac < 2 ^ 8 := by
            have hu' := mem_filter.1 hu
            rcases hu'.2.2 with ⟨p, k, hp', _, rfl⟩
            have hpr : p.Prime := hp'.nat_prime
            have hk2 : 2 ≤ k := by
              by_contra h1; push Not at h1
              have hk1 : k = 1 := by omega
              subst hk1; simp at hu'; exact hu'.2.1 hpr
            have hmf_p : (p ^ k).minFac = p := minFac_pow_prime hpr (by omega)
            rw [hmf_p]
            have hp2 : p ^ 2 ≤ N := le_trans (Nat.pow_le_pow_right hpr.pos hk2) (mem_Icc.1 hu'.1).2
            nlinarith
          have h2 : u.minFac ^ 8 < (2 ^ 8) ^ 8 := Nat.pow_lt_pow_left h1 (by omega)
          simpa [← pow_mul] using h2
        have hlt : u.minFac ^ 8 < 2 ^ bitLen (u.minFac ^ 8) := lt_two_pow_bitLen hlt64
        have hlt_r : ((u.minFac : ℝ) ^ (8 : ℕ)) < (2 : ℝ) ^ bitLen (u.minFac ^ 8) := by
          exact_mod_cast hlt
        have hlog1 : ((8 : ℕ) : ℝ) * Real.log (u.minFac : ℝ) ≤
            (bitLen (u.minFac ^ 8) : ℝ) * Real.log 2 := by
          have := Real.log_le_log (by positivity) hlt_r.le
          rwa [Real.log_pow, Real.log_pow] at this
        push_cast at hlog1
        have hlog2_hi : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
        have hnn : (0 : ℝ) ≤ (bitLen (u.minFac ^ 8) : ℝ) := by positivity
        nlinarith
      -- Bound the integer sum by `ppWeightBound (2^(j+1) - 1)` via `(p, k) ↦ p^k`
      have hnat_le : ∑ u ∈ (Icc 4 N).filter (fun u => ¬ u.Prime ∧ IsPrimePow u),
            bitLen (u.minFac ^ 8) ≤ ppWeightBound (2 ^ (j + 1) - 1) := by
        let S := (Icc 4 N).filter (fun u => ¬ u.Prime ∧ IsPrimePow u)
        let B : ℕ → Finset ℕ := fun p =>
          ((Icc 2 13).filter (fun k => p ^ k ≤ 2 ^ (j + 1) - 1)).image (fun k => p ^ k)
        let T := primesLe127.biUnion B
        have hST : S ⊆ T := by
          intro u hu
          simp only [S, mem_filter, mem_Icc] at hu
          rcases hu.2.2 with ⟨p, k, hp', hk, rfl⟩
          have hp : p.Prime := hp'.nat_prime
          have hk2 : 2 ≤ k := by
            by_contra h1; push Not at h1
            have hk1 : k = 1 := by omega
            subst hk1; simp at hu; exact hu.2.1 hp
          have hp127 : p ≤ 127 := by
            have h1 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
            nlinarith
          have hk13 : k ≤ 13 := by
            have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
            have h2 : 2 ^ k < 2 ^ 14 := by omega
            have h3 : k < 14 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h2
            omega
          exact mem_biUnion.2 ⟨p, mem_primesLe127 hp hp127,
            mem_image.2 ⟨k, mem_filter.2 ⟨mem_Icc.2 ⟨hk2, hk13⟩, by omega⟩, rfl⟩⟩
        have hdisj : Set.PairwiseDisjoint (primesLe127 : Set ℕ) B := by
          intro p₁ hp₁ p₂ hp₂ hne
          change Disjoint (B p₁) (B p₂)
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          rcases mem_image.1 hu₁ with ⟨k₁, hk₁, rfl⟩
          rcases mem_image.1 hu₂ with ⟨k₂, hk₂, hEq⟩
          have h1 : (p₁ ^ k₁).minFac = p₁ := minFac_pow_prime (primesLe127_prime hp₁) (by have := (mem_Icc.1 (mem_filter.1 hk₁).1).1; omega)
          have h2 : (p₂ ^ k₂).minFac = p₂ := minFac_pow_prime (primesLe127_prime hp₂) (by have := (mem_Icc.1 (mem_filter.1 hk₂).1).1; omega)
          exact hne (by rw [← h1, ← hEq, h2])
        calc ∑ u ∈ S, bitLen (u.minFac ^ 8)
            ≤ ∑ u ∈ T, bitLen (u.minFac ^ 8) := Finset.sum_le_sum_of_subset hST
          _ = ∑ p ∈ primesLe127, ∑ u ∈ B p, bitLen (u.minFac ^ 8) :=
              Finset.sum_biUnion hdisj
          _ = ppWeightBound (2 ^ (j + 1) - 1) := by
              rw [ppWeightBound_eq_finset]
              dsimp only [B]
              refine Finset.sum_congr rfl fun p hp => ?_
              have hpr : p.Prime := primesLe127_prime hp
              rw [Finset.sum_image (fun a _ b _ hab => Nat.pow_right_injective hpr.two_le hab)]
              have hmf : ∀ k ∈ (Icc 2 13).filter (fun k => p ^ k ≤ 2 ^ (j + 1) - 1),
                  (p ^ k).minFac = p := fun k hk =>
                minFac_pow_prime hpr (by have := (mem_Icc.1 (mem_filter.1 hk).1).1; omega)
              rw [Finset.sum_congr rfl (fun k hk => by rw [hmf k hk]), Finset.sum_const, smul_eq_mul]
      have hsum1 : ∑ u ∈ (Icc 4 N).filter (fun u => ¬ u.Prime ∧ IsPrimePow u), Real.log u.minFac ≤
          (ppWeightBound (2 ^ (j + 1) - 1) : ℝ) * (7 / 80 : ℝ) := by
        have hnat_cast : (∑ u ∈ (Icc 4 N).filter (fun u => ¬ u.Prime ∧ IsPrimePow u),
            (bitLen (u.minFac ^ 8) : ℝ)) =
            (((∑ u ∈ (Icc 4 N).filter (fun u => ¬ u.Prime ∧ IsPrimePow u),
                bitLen (u.minFac ^ 8) : ℕ)) : ℝ) := by
          rw [Nat.cast_sum]
        calc ∑ u ∈ (Icc 4 N).filter (fun u => ¬ u.Prime ∧ IsPrimePow u), Real.log u.minFac
            ≤ ∑ u ∈ (Icc 4 N).filter (fun u => ¬ u.Prime ∧ IsPrimePow u),
                (bitLen (u.minFac ^ 8) : ℝ) * (7 / 80 : ℝ) :=
              Finset.sum_le_sum hlog_le
          _ = (((∑ u ∈ (Icc 4 N).filter (fun u => ¬ u.Prime ∧ IsPrimePow u),
                bitLen (u.minFac ^ 8) : ℕ)) : ℝ) * (7 / 80 : ℝ) := by
              rw [← Finset.sum_mul, hnat_cast]
          _ ≤ (ppWeightBound (2 ^ (j + 1) - 1) : ℝ) * (7 / 80 : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hnat_le) (by norm_num)
      have hchk_nat := ppWeightBound_small_check hj2 hj13
      have hchk_r : (((ppWeightBound (2 ^ (j + 1) - 1) * 7) ^ 2 : ℕ) : ℝ) ≤
          ((240 ^ 2 * 2 ^ j : ℕ) : ℝ) := Nat.cast_le.2 hchk_nat
      simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hchk_r
      have h2j_le : (2 : ℝ) ^ j ≤ x := le_trans (by exact_mod_cast hN_lo) (Nat.floor_le hx)
      have hchk_sq : ((ppWeightBound (2 ^ (j + 1) - 1) : ℝ) * 7) ^ 2 ≤ (240 * Real.sqrt x) ^ 2 := by
        calc ((ppWeightBound (2 ^ (j + 1) - 1) : ℝ) * 7) ^ 2
            ≤ 240 ^ 2 * (2 : ℝ) ^ j := hchk_r
          _ ≤ 240 ^ 2 * x := mul_le_mul_of_nonneg_left h2j_le (by norm_num)
          _ = (240 * Real.sqrt x) ^ 2 := by rw [mul_pow, Real.sq_sqrt hx]
      have hchk : (ppWeightBound (2 ^ (j + 1) - 1) : ℝ) * 7 ≤ 240 * Real.sqrt x :=
        (sq_le_sq₀ (by positivity) (by positivity)).1 hchk_sq
      have hchk2 : (ppWeightBound (2 ^ (j + 1) - 1) : ℝ) * (7 / 80 : ℝ) ≤ 3 * Real.sqrt x := by
        have := mul_le_mul_of_nonneg_right hchk (by norm_num : (0 : ℝ) ≤ 1 / 80)
        linarith
      exact le_trans hsum1 hchk2

/-! ## 2. Corollary `cor:wg14-polylog` (full: weighted sum AND unweighted prime count) -/

/-- **Paper: D8 Section 2.1 / Section 4, Corollary `cor:wg14-polylog`** (complete statement,
including the unweighted prime-count lower bound `n / (14 L^{3/2})`), wired from the seven
non-Vinogradov published inputs only. -/
theorem cor_wg14_polylog_full
    (h1 : DigitSums.P1) (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6)
    (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7)
    (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor)
    (hLP : D8TheoremRpoly10.LandauPageComplex)
    {B : ℝ} (hB : 0 < B) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n →
      (Ttot n L : ℝ) ≤ Real.log L ^ B →
      (2 : ℝ) ^ L / (19 * Real.sqrt L) ≤ D8Coverage.primeSum n ∧
      (n : ℝ) / (14 * (L : ℝ) ^ (3 / 2 : ℝ)) ≤
        (((Ico 1 n).filter (fun p => p.Prime ∧ s p = s (n - p))).card : ℝ) := by
  obtain ⟨κ, hκ, -, L₁, hR⟩ :=
    D8TheoremRpoly13.thmRpoly_of_published h1 h5 h6 hFL h7 hNR hLP
  have htend : Tendsto (fun x : ℝ => Real.log x ^ B / x ^ κ) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ => Real.log x / x ^ (κ / B)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (div_pos hκ hB)).tendsto_div_nhds_zero
    have h1 := (hpow.rpow_const (p := B) (Or.inr (le_of_lt hB)))
    rw [Real.zero_rpow (ne_of_gt hB)] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (le_of_lt hx)
    rw [Real.div_rpow hlog0 (le_of_lt (Real.rpow_pos_of_pos hx0 _)),
      ← Real.rpow_mul (le_of_lt hx0), div_mul_cancel₀ _ (ne_of_gt hB)]
  have hev := (tendsto_order.1 (htend.comp tendsto_natCast_atTop_atTop)).2 1 (by norm_num)
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 2))
  refine ⟨max L₁ L₂, fun L hL n hn hne hT => ?_⟩
  have hL1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have ⟨hdiv, hL2⟩ := hL₂ L (le_trans (le_max_right _ _) hL)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLκ_pos : (0 : ℝ) < (L : ℝ) ^ κ := Real.rpow_pos_of_pos hLpos κ
  have hle : Real.log L ^ B ≤ (L : ℝ) ^ κ := le_of_lt ((div_lt_one hLκ_pos).mp hdiv)
  have hpsum : (2 : ℝ) ^ L / (19 * Real.sqrt L) ≤ D8Coverage.primeSum n :=
    hR L hL1 n hn hne (le_trans hT hle)
  refine ⟨hpsum, ?_⟩
  -- Unweighted prime count: each `p < n < 2^L` has `log p ≤ L * log 2`, and `19 * log 2 < 14`.
  have hsum_le : D8Coverage.primeSum n ≤
      (((Ico 1 n).filter (fun p => p.Prime ∧ s p = s (n - p))).card : ℝ) * ((L : ℝ) * Real.log 2) := by
    unfold D8Coverage.primeSum
    have hsub : (range n).filter (fun p => p.Prime ∧ s p = s (n - p)) =
        (Ico 1 n).filter (fun p => p.Prime ∧ s p = s (n - p)) := by
      ext p; simp only [mem_filter, mem_range, mem_Ico]
      exact ⟨fun ⟨hp, hpr, hs⟩ => ⟨⟨hpr.one_le, hp⟩, hpr, hs⟩, fun ⟨⟨_, hp⟩, hpr, hs⟩ => ⟨hp, hpr, hs⟩⟩
    rw [hsub]
    calc ∑ p ∈ (Ico 1 n).filter (fun p => p.Prime ∧ s p = s (n - p)), Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Ico 1 n).filter (fun p => p.Prime ∧ s p = s (n - p)), ((L : ℝ) * Real.log 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' := mem_filter.1 hp
          have hp_lt : (p : ℝ) < (2 : ℝ) ^ L := by
            exact_mod_cast lt_trans (mem_Ico.1 hp'.1).2 hn.2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.2.1.pos
          have := Real.log_le_log hp_pos hp_lt.le
          rwa [Real.log_pow] at this
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h19log2 : 19 * Real.log 2 < 14 := by linarith [Real.log_two_lt_d9]
  have hn_lt : (n : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast hn.2
  have hL32 : (L : ℝ) ^ (3 / 2 : ℝ) = (L : ℝ) * Real.sqrt L := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hLpos, Real.rpow_one]
  rw [hL32, div_le_iff₀ (by positivity)]
  have h1 : (2 : ℝ) ^ L / (19 * Real.sqrt L) ≤
      (((Ico 1 n).filter (fun p => p.Prime ∧ s p = s (n - p))).card : ℝ) * ((L : ℝ) * Real.log 2) :=
    le_trans hpsum hsum_le
  rw [div_le_iff₀ (by positivity)] at h1
  have hcard_nn : (0 : ℝ) ≤ (((Ico 1 n).filter (fun p => p.Prime ∧ s p = s (n - p))).card : ℝ) := by
    positivity
  nlinarith [mul_pos hLpos (Real.sqrt_pos.2 hLpos)]

/-! ## 3. Corollary `cor:wgGJ` (iii)(a) and (iii)(b) with exact `+ 3 √n` remainder -/

/-- Helper: `t ↦ (log₂ t)^10 * t^(1 - c)` is increasing for `t ≥ 2` and `0 < c ≤ 1`. -/
private lemma rpow_logb_mono {c x y : ℝ} (_hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx2 : 2 ≤ x) (hxy : x ≤ y) :
    x * Real.logb 2 x ^ 10 * Real.exp (-c * Real.log 2 * Real.logb 2 x) ≤
      y * Real.logb 2 y ^ 10 * Real.exp (-c * Real.log 2 * Real.logb 2 y) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heq : ∀ t : ℝ, 0 < t →
      t * Real.logb 2 t ^ 10 * Real.exp (-c * Real.log 2 * Real.logb 2 t) =
      t ^ (1 - c) * Real.logb 2 t ^ 10 := by
    intro t ht
    have hrew : -c * Real.log 2 * Real.logb 2 t = -c * Real.log t := by
      rw [Real.logb]; field_simp
    rw [hrew, Real.rpow_def_of_pos ht]
    calc t * Real.logb 2 t ^ 10 * Real.exp (-c * Real.log t)
        = (Real.exp (Real.log t) * Real.exp (-c * Real.log t)) * Real.logb 2 t ^ 10 := by
          rw [Real.exp_log ht]; ring
      _ = Real.exp (Real.log t * (1 - c)) * Real.logb 2 t ^ 10 := by
          rw [← Real.exp_add]; congr 2; ring
  rw [heq x hx0, heq y hy0]
  have hlogb_nn : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) (by linarith)
  have hlogb_le : Real.logb 2 x ≤ Real.logb 2 y :=
    Real.logb_le_logb_of_le (by norm_num) hx0 hxy
  exact mul_le_mul (Real.rpow_le_rpow hx0.le hxy (by linarith))
    (pow_le_pow_left₀ hlogb_nn hlogb_le 10) (by positivity) (by positivity)

/-- Helper: `distInt (2 * j / m) ≥ 1 / m` for odd `m ≥ 3` and `1 ≤ j < m`. -/
private lemma distInt_two_mul_div_ge {m j : ℕ} (hm3 : 3 ≤ m) (hmodd : Odd m)
    (hj1 : 1 ≤ j) (hjm : j < m) :
    (1 : ℝ) / (m : ℝ) ≤ distInt (2 * ((j : ℝ) / (m : ℝ))) := by
  unfold distInt
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set k : ℤ := round (2 * ((j : ℝ) / (m : ℝ)))
  have hne : (2 * (j : ℤ) - k * (m : ℤ)) ≠ 0 := by
    intro h0
    have hdvd : (m : ℤ) ∣ 2 * (j : ℤ) := ⟨k, by linarith⟩
    have hcop : IsCoprime (m : ℤ) 2 := by
      have : Nat.Coprime m 2 := Nat.coprime_two_right.2 hmodd
      exact this.isCoprime
    have hmj : (m : ℤ) ∣ (j : ℤ) := hcop.dvd_of_dvd_mul_left hdvd
    have hmj_nat : m ∣ j := by exact_mod_cast hmj
    have := Nat.le_of_dvd (by omega) hmj_nat
    omega
  have habs1 : (1 : ℝ) ≤ |(2 * (j : ℤ) - k * (m : ℤ) : ℤ)| := by
    have : (1 : ℤ) ≤ |2 * (j : ℤ) - k * (m : ℤ)| := Int.one_le_abs hne
    exact_mod_cast this
  rw [div_le_iff₀ hmpos]
  calc (1 : ℝ) ≤ |((2 * (j : ℤ) - k * (m : ℤ) : ℤ) : ℝ)| := by exact_mod_cast habs1
    _ = |2 * ((j : ℝ) / (m : ℝ)) - (k : ℝ)| * (m : ℝ) := by
        rw [← abs_of_pos hmpos, ← abs_mul, abs_of_pos hmpos]
        congr 1; push_cast; field_simp

private lemma char_orth_mod {m : ℕ} (hm : 1 ≤ m) (r k : ℤ) :
    ((if k % (m : ℤ) = r % (m : ℤ) then (1 : ℂ) else 0) - 1 / (m : ℂ)) =
    (1 / (m : ℂ)) * ∑ j ∈ Ico 1 m, e (-((j : ℝ) * (r : ℝ) / (m : ℝ))) * e (((j : ℝ) / (m : ℝ)) * (k : ℝ)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set z : ℂ := e (((k : ℝ) - (r : ℝ)) / (m : ℝ))
  have hsum_all : ∑ j ∈ range m, e (-((j : ℝ) * (r : ℝ) / (m : ℝ))) * e (((j : ℝ) / (m : ℝ)) * (k : ℝ)) =
      ∑ j ∈ range m, z ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [z, e]
    rw [← Complex.exp_add, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  have hgeom : ∑ j ∈ range m, z ^ j = if k % (m : ℤ) = r % (m : ℤ) then (m : ℂ) else 0 := by
    by_cases hmod : k % (m : ℤ) = r % (m : ℤ)
    · simp only [hmod, ↓reduceIte]
      have hdvd : (m : ℤ) ∣ (k - r) := by
        have : (k - r) % (m : ℤ) = 0 := by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod]
        exact Int.dvd_of_emod_eq_zero this
      rcases hdvd with ⟨q, hq⟩
      have hz1 : z = 1 := by
        unfold z e
        have : ((k : ℝ) - (r : ℝ)) / (m : ℝ) = (q : ℝ) := by
          have hqr : (k : ℝ) - (r : ℝ) = (m : ℝ) * (q : ℝ) := by exact_mod_cast hq
          rw [hqr, mul_div_cancel_left₀ _ hmpos.ne']
        rw [this, show 2 * (Real.pi : ℂ) * Complex.I * ((q : ℝ) : ℂ) = (q : ℤ) * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
      simp [hz1]
    · simp only [hmod, ↓reduceIte]
      have hz_ne : z ≠ 1 := by
        intro hz1
        unfold z e at hz1
        rw [Complex.exp_eq_one_iff] at hz1
        rcases hz1 with ⟨q, hq⟩
        have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hq' : (((k : ℝ) - (r : ℝ)) / (m : ℝ) : ℂ) = (q : ℂ) := by
          have : (2 * (Real.pi : ℂ) * Complex.I) * (((k : ℝ) - (r : ℝ)) / (m : ℝ) : ℂ) =
              (2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ) := by
            rw [mul_comm _ (q : ℂ)]; exact_mod_cast hq
          exact mul_left_cancel₀ hpi this
        have hqr : ((k : ℝ) - (r : ℝ)) / (m : ℝ) = (q : ℝ) := by exact_mod_cast hq'
        have hkr : (k : ℤ) - (r : ℤ) = (m : ℤ) * q := by
          have : (k : ℝ) - (r : ℝ) = (m : ℝ) * (q : ℝ) := by
            rw [← hqr, mul_div_cancel₀ _ hmpos.ne']
          exact_mod_cast this
        have h0 : (k - r) % (m : ℤ) = 0 := by rw [hkr]; exact Int.mul_emod_right _ _
        have h1 : k % (m : ℤ) = r % (m : ℤ) := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 h0
        exact hmod h1
      have hzm : z ^ m = 1 := by
        unfold z e
        rw [← Complex.exp_natCast_mul]
        have : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((((k : ℝ) - (r : ℝ)) / (m : ℝ) : ℝ) : ℂ)) =
            ((k - r : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast hmpos.ne'
          push_cast; field_simp [hmne]
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [geom_sum_eq hz_ne, hzm, sub_self, zero_div]
  have hsplit : ∑ j ∈ range m, e (-((j : ℝ) * (r : ℝ) / (m : ℝ))) * e (((j : ℝ) / (m : ℝ)) * (k : ℝ)) =
      1 + ∑ j ∈ Ico 1 m, e (-((j : ℝ) * (r : ℝ) / (m : ℝ))) * e (((j : ℝ) / (m : ℝ)) * (k : ℝ)) := by
    have hI : range m = insert 0 (Ico 1 m) := by
      ext j; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [hI, Finset.sum_insert (by simp)]
    simp [e]
  rw [hsum_all, hgeom] at hsplit
  have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast hmpos.ne'
  set S := ∑ j ∈ Ico 1 m, e (-((j : ℝ) * (r : ℝ) / (m : ℝ))) * e (((j : ℝ) / (m : ℝ)) * (k : ℝ))
  split_ifs at hsplit ⊢
  · have hS : S = (m : ℂ) - 1 := by linear_combination -hsplit
    rw [hS]; field_simp [hmne]
  · have hS : S = -1 := by linear_combination -hsplit
    rw [hS]; field_simp [hmne]; ring

private noncomputable def lamTerm (n m : ℕ) (r : ℤ) (u j : ℕ) : ℂ :=
  (1 / (m : ℂ)) * (e (-((j : ℝ) * (r : ℝ) / (m : ℝ))) *
    ((Λ u : ℂ) * e (((j : ℝ) / (m : ℝ)) * (((s u : ℤ) - s (n - u) : ℤ) : ℝ))))

private lemma lam_mod_eq_double_sum {n m : ℕ} (hm : 1 ≤ m) (r : ℤ) :
    (((∑ u ∈ (Ico 1 n).filter (fun u => ((s u : ℤ) - s (n - u)) % m = r % m), Λ u) -
        Chebyshev.psi ((n : ℝ) - 1) / (m : ℝ) : ℝ) : ℂ) =
    ∑ u ∈ Ico 1 n, ∑ j ∈ Ico 1 m, lamTerm n m r u j := by
  rw [D8Assembly.psi_eq_Ico, Finset.sum_filter, Finset.sum_div, ← Finset.sum_sub_distrib,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : ((((if ((s u : ℤ) - s (n - u)) % m = r % m then Λ u else 0) - Λ u / (m : ℝ) : ℝ) : ℂ)) =
      (Λ u : ℂ) * ((if ((s u : ℤ) - s (n - u)) % m = r % m then (1 : ℂ) else 0) - 1 / (m : ℂ)) := by
    split_ifs <;> simp [div_eq_mul_inv, mul_sub]
  rw [h1, char_orth_mod hm r ((s u : ℤ) - s (n - u)), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold lamTerm
  rw [← mul_assoc, ← mul_assoc, mul_comm (Λ u : ℂ) (1 / (m : ℂ)),
    mul_assoc (1 / (m : ℂ)), mul_assoc (1 / (m : ℂ))]
  congr 1
  rw [mul_comm (Λ u : ℂ) (e _), mul_assoc]

private lemma double_sum_eq_sum_Sn (n m : ℕ) (r : ℤ) :
    ∑ j ∈ Ico 1 m, ∑ u ∈ Ico 1 n, lamTerm n m r u j =
    (1 / (m : ℂ)) * ∑ j ∈ Ico 1 m, e (-((j : ℝ) * (r : ℝ) / (m : ℝ))) *
      D8Coverage.Sn n ((j : ℝ) / (m : ℝ)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold lamTerm
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hSn : ∑ u ∈ Ico 1 n, (Λ u : ℂ) * e (((j : ℝ) / (m : ℝ)) * (((s u : ℤ) - s (n - u) : ℤ) : ℝ)) =
      D8Coverage.Sn n ((j : ℝ) / (m : ℝ)) := by
    unfold D8Coverage.Sn
    refine Finset.sum_congr rfl fun u _ => ?_
    have hexp : e (((j : ℝ) / (m : ℝ)) * (((s u : ℤ) - s (n - u) : ℤ) : ℝ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((((j : ℝ) / (m : ℝ) : ℝ) : ℂ) * (((s u : ℝ) : ℂ) - (s (n - u) : ℂ)))) := by
      unfold e
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Complex.ofReal_mul,
        Complex.ofReal_sub, Complex.ofReal_natCast (s (n - u))]
    rw [hexp]
  rw [hSn]

private lemma lam_mod_eq_sum_Sn {n m : ℕ} (hm : 1 ≤ m) (r : ℤ) :
    (((∑ u ∈ (Ico 1 n).filter (fun u => ((s u : ℤ) - s (n - u)) % m = r % m), Λ u) -
        Chebyshev.psi ((n : ℝ) - 1) / (m : ℝ) : ℝ) : ℂ) =
    (1 / (m : ℂ)) * ∑ j ∈ Ico 1 m, e (-((j : ℝ) * (r : ℝ) / (m : ℝ))) *
      D8Coverage.Sn n ((j : ℝ) / (m : ℝ)) := by
  rw [lam_mod_eq_double_sum hm r, Finset.sum_comm, double_sum_eq_sum_Sn]

/-- **Paper: D8 Section 2.4, Corollary `cor:wgGJ` (iii)(a)** (parametric in `CN` for `ThmNWith CN`),
with the exact `+ 3 √n` remainder. -/
theorem cor_wgGJ_iii_a_with {CN : ℝ} (hCN : 0 ≤ CN) (hN : ThmNWith CN)
    {L n m : ℕ} (hL : 2 ≤ L) (hn : InRange n L) (hn3 : 3 ≤ n)
    (hm3 : 3 ≤ m) (hmodd : Odd m) (r : ℤ) :
    |(∑ p ∈ (Ico 1 n).filter (fun p => p.Prime ∧ ((s p : ℤ) - s (n - p)) % m = r % m),
        Real.log p) -
      Chebyshev.theta ((n : ℝ) - 1) / (m : ℝ)| ≤
      CN * Real.logb 2 (n : ℝ) ^ 10 *
        (n : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ 36 / ((m : ℝ) ^ 2 * Real.log 2)) +
      3 * Real.sqrt (n : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlam_eq := lam_mod_eq_sum_Sn (n := n) (by omega : 1 ≤ m) r
  -- Bound the `Λ` discrepancy using `hN`
  have hlam_bound : |(∑ u ∈ (Ico 1 n).filter (fun u => ((s u : ℤ) - s (n - u)) % m = r % m), Λ u) -
        Chebyshev.psi ((n : ℝ) - 1) / (m : ℝ)| ≤
      CN * Real.logb 2 (n : ℝ) ^ 10 *
        (n : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ 36 / ((m : ℝ) ^ 2 * Real.log 2)) := by
    have hnorm := congrArg (‖·‖) hlam_eq
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, norm_one,
      Complex.norm_natCast] at hnorm
    rw [hnorm]
    have hsum_le : ‖∑ j ∈ Ico 1 m, e (-((j : ℝ) * (r : ℝ) / (m : ℝ))) *
        D8Coverage.Sn n ((j : ℝ) / (m : ℝ))‖ ≤
        (m : ℝ) * (CN * Real.logb 2 (n : ℝ) ^ 10 *
          (n : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ 36 / ((m : ℝ) ^ 2 * Real.log 2))) := by
      refine le_trans (norm_sum_le _ _) ?_
      have hterm : ∀ j ∈ Ico 1 m, ‖e (-((j : ℝ) * (r : ℝ) / (m : ℝ))) *
          D8Coverage.Sn n ((j : ℝ) / (m : ℝ))‖ ≤
          CN * Real.logb 2 (n : ℝ) ^ 10 *
            (n : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ 36 / ((m : ℝ) ^ 2 * Real.log 2)) := by
        intro j hj
        rw [norm_mul, show ‖e (-((j : ℝ) * (r : ℝ) / (m : ℝ)))‖ = 1 by
          unfold e
          rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-((j : ℝ) * (r : ℝ) / (m : ℝ)) : ℝ) : ℂ) =
              ((2 * Real.pi * (-((j : ℝ) * (r : ℝ) / (m : ℝ))) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _, one_mul]
        have hNapp := hN ((n : ℝ) - 1) (by linarith) ((j : ℝ) / (m : ℝ)) 0 L n (by omega) hn.2
        rw [D8Assembly.sumN_eq_Sn hn.2] at hNapp
        have hdist := distInt_two_mul_div_ge hm3 hmodd (mem_Ico.1 hj).1 (mem_Ico.1 hj).2
        have hlogb_nn : 0 ≤ Real.logb 2 ((n : ℝ) - 1) := Real.logb_nonneg (by norm_num) (by linarith)
        have hexp_le : Real.exp (-(2 : ℝ)⁻¹ ^ 36 * distInt (2 * ((j : ℝ) / (m : ℝ))) ^ 2 *
              Real.logb 2 ((n : ℝ) - 1)) ≤
            Real.exp (-((2 : ℝ)⁻¹ ^ 36 / ((m : ℝ) ^ 2 * Real.log 2)) * Real.log 2 *
              Real.logb 2 ((n : ℝ) - 1)) := by
          apply Real.exp_le_exp.2
          have hsq : (1 / (m : ℝ)) ^ 2 ≤ distInt (2 * ((j : ℝ) / (m : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hdist 2
          have hrew : -((2 : ℝ)⁻¹ ^ 36 / ((m : ℝ) ^ 2 * Real.log 2)) * Real.log 2 =
              -((2 : ℝ)⁻¹ ^ 36 * (1 / (m : ℝ)) ^ 2) := by field_simp
          rw [hrew]
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 36 * Real.logb 2 ((n : ℝ) - 1) by positivity]
        have h1 : ‖D8Coverage.Sn n ((j : ℝ) / (m : ℝ))‖ ≤
            CN * (((n : ℝ) - 1) * Real.logb 2 ((n : ℝ) - 1) ^ 10 *
              Real.exp (-((2 : ℝ)⁻¹ ^ 36 / ((m : ℝ) ^ 2 * Real.log 2)) * Real.log 2 *
                Real.logb 2 ((n : ℝ) - 1))) := by
          have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
          have := mul_le_mul_of_nonneg_left hexp_le
            (show (0 : ℝ) ≤ CN * ((n : ℝ) - 1) * Real.logb 2 ((n : ℝ) - 1) ^ 10 by positivity)
          linarith [hNapp]
        have hc0 : 0 ≤ (2 : ℝ)⁻¹ ^ 36 / ((m : ℝ) ^ 2 * Real.log 2) := by positivity
        have hc1 : (2 : ℝ)⁻¹ ^ 36 / ((m : ℝ) ^ 2 * Real.log 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hlog2_lo : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hm3r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
          have hm9 : (9 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
          nlinarith [show (2 : ℝ)⁻¹ ^ 36 ≤ 1 by norm_num]
        have hmono := rpow_logb_mono hc0 hc1 (by linarith : (2 : ℝ) ≤ (n : ℝ) - 1) (by linarith : (n : ℝ) - 1 ≤ (n : ℝ))
        have h2 : (n : ℝ) * Real.logb 2 (n : ℝ) ^ 10 *
              Real.exp (-((2 : ℝ)⁻¹ ^ 36 / ((m : ℝ) ^ 2 * Real.log 2)) * Real.log 2 * Real.logb 2 (n : ℝ)) =
            Real.logb 2 (n : ℝ) ^ 10 * (n : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ 36 / ((m : ℝ) ^ 2 * Real.log 2)) := by
          have hrew : -((2 : ℝ)⁻¹ ^ 36 / ((m : ℝ) ^ 2 * Real.log 2)) * Real.log 2 * Real.logb 2 (n : ℝ) =
              -((2 : ℝ)⁻¹ ^ 36 / ((m : ℝ) ^ 2 * Real.log 2)) * Real.log (n : ℝ) := by
            rw [Real.logb]; field_simp
          rw [hrew, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < n)]
          calc (n : ℝ) * Real.logb 2 (n : ℝ) ^ 10 *
                  Real.exp (-((2 : ℝ)⁻¹ ^ 36 / ((m : ℝ) ^ 2 * Real.log 2)) * Real.log (n : ℝ))
              = Real.logb 2 (n : ℝ) ^ 10 * (Real.exp (Real.log (n : ℝ)) *
                  Real.exp (-((2 : ℝ)⁻¹ ^ 36 / ((m : ℝ) ^ 2 * Real.log 2)) * Real.log (n : ℝ))) := by
                rw [Real.exp_log (by linarith : (0 : ℝ) < n)]; ring
            _ = Real.logb 2 (n : ℝ) ^ 10 *
                  Real.exp (Real.log (n : ℝ) * (1 - (2 : ℝ)⁻¹ ^ 36 / ((m : ℝ) ^ 2 * Real.log 2))) := by
                rw [← Real.exp_add]; congr 2; ring
        have := mul_le_mul_of_nonneg_left hmono hCN
        rw [h2] at this
        linarith
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (by omega : m - 1 ≤ m)
    rw [one_div, inv_mul_le_iff₀ hmpos]
    exact hsum_le
  -- Remove proper prime powers using `psi_sub_theta_le_three_sqrt`
  have hpp_diff :
      |((∑ p ∈ (Ico 1 n).filter (fun p => p.Prime ∧ ((s p : ℤ) - s (n - p)) % m = r % m), Real.log p) -
          Chebyshev.theta ((n : ℝ) - 1) / (m : ℝ)) -
        ((∑ u ∈ (Ico 1 n).filter (fun u => ((s u : ℤ) - s (n - u)) % m = r % m), Λ u) -
          Chebyshev.psi ((n : ℝ) - 1) / (m : ℝ))| ≤
      Chebyshev.psi ((n : ℝ) - 1) - Chebyshev.theta ((n : ℝ) - 1) := by
    rw [D8Assembly.theta_eq_Ico, D8Assembly.psi_eq_Ico, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_filter, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hp : u.Prime
    · simp [hp, vonMangoldt_apply_prime hp]
    · simp only [hp, false_and, ↓reduceIte, zero_sub, zero_div, sub_zero]
      by_cases hmod : ((s u : ℤ) - s (n - u)) % m = r % m
      · rw [if_pos hmod, show -(Λ u - Λ u / (m : ℝ)) = -(Λ u * (1 - 1 / (m : ℝ))) by ring,
          abs_neg, abs_mul, abs_of_nonneg (vonMangoldt_nonneg (n := u))]
        have h1 : |1 - 1 / (m : ℝ)| ≤ 1 := by
          rw [abs_of_nonneg (by rw [sub_nonneg, div_le_one hmpos]; exact_mod_cast (by omega : 1 ≤ m))]
          have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
          linarith
        nlinarith [vonMangoldt_nonneg (n := u)]
      · rw [if_neg hmod, show -(0 - Λ u / (m : ℝ)) = Λ u / (m : ℝ) by ring,
          abs_of_nonneg (div_nonneg (vonMangoldt_nonneg (n := u)) hmpos.le)]
        exact div_le_self (vonMangoldt_nonneg (n := u)) (by exact_mod_cast (by omega : 1 ≤ m))
  have hcheb := psi_sub_theta_le_three_sqrt (x := (n : ℝ) - 1) (by linarith)
  have hsqrt_le : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have htri := abs_sub_le
    ((∑ p ∈ (Ico 1 n).filter (fun p => p.Prime ∧ ((s p : ℤ) - s (n - p)) % m = r % m), Real.log p) -
      Chebyshev.theta ((n : ℝ) - 1) / (m : ℝ))
    ((∑ u ∈ (Ico 1 n).filter (fun u => ((s u : ℤ) - s (n - u)) % m = r % m), Λ u) -
      Chebyshev.psi ((n : ℝ) - 1) / (m : ℝ)) 0
  rw [sub_zero, sub_zero] at htri
  linarith

/-- **Paper: D8 Section 2.4, Corollary `cor:wgGJ` (iii)(a)**, wired unconditionally from
`D8TheoremNI.thmNWith` (`CN = 7068`, zero hypotheses). -/
theorem cor_wgGJ_iii_a {L n m : ℕ} (hL : 2 ≤ L) (hn : InRange n L) (hn3 : 3 ≤ n)
    (hm3 : 3 ≤ m) (hmodd : Odd m) (r : ℤ) :
    |(∑ p ∈ (Ico 1 n).filter (fun p => p.Prime ∧ ((s p : ℤ) - s (n - p)) % m = r % m),
        Real.log p) -
      Chebyshev.theta ((n : ℝ) - 1) / (m : ℝ)| ≤
      7068 * Real.logb 2 (n : ℝ) ^ 10 *
        (n : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ 36 / ((m : ℝ) ^ 2 * Real.log 2)) +
      3 * Real.sqrt (n : ℝ) :=
  cor_wgGJ_iii_a_with (by norm_num) D8TheoremNI.thmNWith hL hn hn3 hm3 hmodd r

/-- **Paper: D8 Section 2.4, Corollary `cor:wgGJ` (iii)(b)** (parametric in `CN` for `ThmNpWith CN`),
with the exact `+ 3 √n` remainder. -/
theorem cor_wgGJ_iii_b_with {CN : ℝ} (hCN : 0 ≤ CN) (hNp : ThmNpWith CN)
    {L n R : ℕ} (hL : 2 ≤ L) (hn : InRange n L) (hn3 : 3 ≤ n) (hR : 1 ≤ R)
    (hno : D8Analytic4.NoRunLonger n L R) :
    |(∑ p ∈ (Ico 1 n).filter (fun p => p.Prime ∧ Even (s p + s (n - p))), Real.log p) -
      Chebyshev.theta ((n : ℝ) - 1) / 2| ≤
      CN * Real.logb 2 (n : ℝ) ^ 10 *
        (n : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ 37 / (((R : ℝ) + 1) * Real.log 2)) +
      3 * Real.sqrt (n : ℝ) := by
  have hSn_half : (D8Coverage.Sn n (1 / 2)).re =
      ∑ u ∈ Ico 1 n, Λ u * (-1 : ℝ) ^ (s u + s (n - u)) := by
    rw [D8Assembly.Sn_re]
    refine sum_congr rfl fun u _ => ?_
    congr 1
    have hcos : Real.cos (2 * π * (Dz n u : ℤ) * (1 / 2)) = (-1 : ℝ) ^ (Dz n u : ℤ) := by
      rw [show 2 * π * ((Dz n u : ℤ) : ℝ) * (1 / 2) = ((Dz n u : ℤ) : ℝ) * π by ring,
        Real.cos_int_mul_pi]
    rw [hcos]
    unfold Dz
    have hpar : Even ((s u : ℤ) - s (n - u)) ↔ Even (s u + s (n - u)) := by
      rw [Int.even_sub, Nat.even_add]; exact_mod_cast Iff.rfl
    rcases Nat.even_or_odd (s u + s (n - u)) with he | ho
    · rw [he.neg_one_pow, (hpar.mpr he).neg_one_zpow]
    · have hne : ¬ Even ((s u : ℤ) - s (n - u)) := fun h => (Nat.not_even_iff_odd.mpr ho) (hpar.mp h)
      rw [ho.neg_one_pow, (Int.not_even_iff_odd.mp hne).neg_one_zpow]
  have hprime_split : 2 * (∑ p ∈ (Ico 1 n).filter (fun p => p.Prime ∧ Even (s p + s (n - p))), Real.log p) -
      Chebyshev.theta ((n : ℝ) - 1) =
      ∑ p ∈ (Ico 1 n).filter Nat.Prime, Real.log p * (-1 : ℝ) ^ (s p + s (n - p)) := by
    rw [D8Assembly.theta_eq_Ico]
    have h1 : ∑ p ∈ (Ico 1 n).filter (fun p => p.Prime ∧ Even (s p + s (n - p))), Real.log p =
        ∑ p ∈ (Ico 1 n).filter Nat.Prime, if Even (s p + s (n - p)) then Real.log p else 0 := by
      rw [← Finset.sum_filter, Finset.filter_filter]
    rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases Nat.even_or_odd (s p + s (n - p)) with he | ho
    · simp only [he, ↓reduceIte, he.neg_one_pow, mul_one]; ring
    · have hne : ¬ Even (s p + s (n - p)) := Nat.not_even_iff_odd.mpr ho
      simp only [hne, ↓reduceIte, ho.neg_one_pow]; ring
  have hpp_diff : |(D8Coverage.Sn n (1 / 2)).re -
      ∑ p ∈ (Ico 1 n).filter Nat.Prime, Real.log p * (-1 : ℝ) ^ (s p + s (n - p))| ≤
      Chebyshev.psi ((n : ℝ) - 1) - Chebyshev.theta ((n : ℝ) - 1) := by
    rw [hSn_half, D8Assembly.psi_eq_Ico, D8Assembly.theta_eq_Ico, Finset.sum_filter,
      Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    calc |∑ u ∈ Ico 1 n, (Λ u * (-1 : ℝ) ^ (s u + s (n - u)) -
            if u.Prime then Real.log u * (-1 : ℝ) ^ (s u + s (n - u)) else 0)|
        ≤ ∑ u ∈ Ico 1 n, |Λ u * (-1 : ℝ) ^ (s u + s (n - u)) -
            if u.Prime then Real.log u * (-1 : ℝ) ^ (s u + s (n - u)) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ Ico 1 n, (Λ u - if u.Prime then Real.log u else 0) := by
          refine sum_le_sum fun u _ => ?_
          by_cases hp : u.Prime
          · simp [hp, vonMangoldt_apply_prime hp]
          · simp [hp, abs_mul, abs_pow, abs_of_nonneg (vonMangoldt_nonneg (n := u))]
  have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNp_app := hNp ((n : ℝ) - 1) (by linarith)
    (1 / 2) 0 L n R (by omega) hn.2 hn.1 hR hno (by unfold distInt; norm_num)
  rw [D8Assembly.sumN_eq_Sn hn.2] at hNp_app
  have hre_le : |(D8Coverage.Sn n (1 / 2)).re| ≤ ‖D8Coverage.Sn n (1 / 2)‖ := Complex.abs_re_le_norm _
  have hc0 : 0 ≤ (2 : ℝ)⁻¹ ^ 37 / (((R : ℝ) + 1) * Real.log 2) := by positivity
  have hc1 : (2 : ℝ)⁻¹ ^ 37 / (((R : ℝ) + 1) * Real.log 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have : (2 : ℝ) ≤ (R : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ R + 1)
    nlinarith [show (2 : ℝ)⁻¹ ^ 37 ≤ 1 by norm_num]
  have hmono := rpow_logb_mono hc0 hc1 (by linarith : (2 : ℝ) ≤ (n : ℝ) - 1) (by linarith : (n : ℝ) - 1 ≤ (n : ℝ))
  have hrew_lhs : -((2 : ℝ)⁻¹ ^ 37 / (((R : ℝ) + 1) * Real.log 2)) * Real.log 2 *
        Real.logb 2 ((n : ℝ) - 1) =
      -(2 : ℝ)⁻¹ ^ 37 * Real.logb 2 ((n : ℝ) - 1) / ((R : ℝ) + 1) := by field_simp
  rw [hrew_lhs] at hmono
  have hrew_rhs : (n : ℝ) * Real.logb 2 (n : ℝ) ^ 10 *
        Real.exp (-((2 : ℝ)⁻¹ ^ 37 / (((R : ℝ) + 1) * Real.log 2)) * Real.log 2 * Real.logb 2 (n : ℝ)) =
      Real.logb 2 (n : ℝ) ^ 10 * (n : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ 37 / (((R : ℝ) + 1) * Real.log 2)) := by
    have hrew : -((2 : ℝ)⁻¹ ^ 37 / (((R : ℝ) + 1) * Real.log 2)) * Real.log 2 * Real.logb 2 (n : ℝ) =
        -((2 : ℝ)⁻¹ ^ 37 / (((R : ℝ) + 1) * Real.log 2)) * Real.log (n : ℝ) := by
      rw [Real.logb]; field_simp
    rw [hrew, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < n)]
    calc (n : ℝ) * Real.logb 2 (n : ℝ) ^ 10 *
            Real.exp (-((2 : ℝ)⁻¹ ^ 37 / (((R : ℝ) + 1) * Real.log 2)) * Real.log (n : ℝ))
        = Real.logb 2 (n : ℝ) ^ 10 * (Real.exp (Real.log (n : ℝ)) *
            Real.exp (-((2 : ℝ)⁻¹ ^ 37 / (((R : ℝ) + 1) * Real.log 2)) * Real.log (n : ℝ))) := by
          rw [Real.exp_log (by linarith : (0 : ℝ) < n)]; ring
      _ = Real.logb 2 (n : ℝ) ^ 10 *
            Real.exp (Real.log (n : ℝ) * (1 - (2 : ℝ)⁻¹ ^ 37 / (((R : ℝ) + 1) * Real.log 2))) := by
          rw [← Real.exp_add]; congr 2; ring
  rw [hrew_rhs] at hmono
  have hSn_bound : |(D8Coverage.Sn n (1 / 2)).re| ≤
      CN * Real.logb 2 (n : ℝ) ^ 10 *
        (n : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ 37 / (((R : ℝ) + 1) * Real.log 2)) := by
    have := mul_le_mul_of_nonneg_left hmono hCN
    linarith [hre_le, hNp_app]
  have hcheb := psi_sub_theta_le_three_sqrt (x := (n : ℝ) - 1) (by linarith)
  have hsqrt_le : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have h2abs : |2 * ((∑ p ∈ (Ico 1 n).filter (fun p => p.Prime ∧ Even (s p + s (n - p))), Real.log p) -
      Chebyshev.theta ((n : ℝ) - 1) / 2)| ≤
      CN * Real.logb 2 (n : ℝ) ^ 10 *
        (n : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ 37 / (((R : ℝ) + 1) * Real.log 2)) +
      3 * Real.sqrt (n : ℝ) := by
    have heq : 2 * ((∑ p ∈ (Ico 1 n).filter (fun p => p.Prime ∧ Even (s p + s (n - p))), Real.log p) -
        Chebyshev.theta ((n : ℝ) - 1) / 2) =
        ∑ p ∈ (Ico 1 n).filter Nat.Prime, Real.log p * (-1 : ℝ) ^ (s p + s (n - p)) := by
      linarith [hprime_split]
    rw [heq]
    have htri := abs_sub_le (∑ p ∈ (Ico 1 n).filter Nat.Prime, Real.log p * (-1 : ℝ) ^ (s p + s (n - p)))
      (D8Coverage.Sn n (1 / 2)).re 0
    rw [sub_zero, sub_zero, abs_sub_comm] at htri
    linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2abs
  have hnn : 0 ≤ CN * Real.logb 2 (n : ℝ) ^ 10 *
      (n : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ 37 / (((R : ℝ) + 1) * Real.log 2)) + 3 * Real.sqrt (n : ℝ) := by
    positivity
  linarith

/-- **Paper: D8 Section 2.4, Corollary `cor:wgGJ` (iii)(b)**, wired unconditionally from
`D8TheoremNI.thmNpWith` (`CN = 7068`, zero hypotheses) with exact `+ 3 √n` remainder. -/
theorem cor_wgGJ_iii_b {L n R : ℕ} (hL : 2 ≤ L) (hn : InRange n L) (hn3 : 3 ≤ n) (hR : 1 ≤ R)
    (hno : D8Analytic4.NoRunLonger n L R) :
    |(∑ p ∈ (Ico 1 n).filter (fun p => p.Prime ∧ Even (s p + s (n - p))), Real.log p) -
      Chebyshev.theta ((n : ℝ) - 1) / 2| ≤
      7068 * Real.logb 2 (n : ℝ) ^ 10 *
        (n : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ 37 / (((R : ℝ) + 1) * Real.log 2)) +
      3 * Real.sqrt (n : ℝ) :=
  cor_wgGJ_iii_b_with (by norm_num) D8TheoremNI.thmNpWith hL hn hn3 hR hno

#print axioms psi_sub_theta_le_three_sqrt
#print axioms cor_wg14_polylog_full
#print axioms cor_wgGJ_iii_a_with
#print axioms cor_wgGJ_iii_a
#print axioms cor_wgGJ_iii_b_with
#print axioms cor_wgGJ_iii_b

end DigitSums.D8Section2v2
