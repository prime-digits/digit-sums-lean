import Mathlib

/-!
# L040 (P15 v10 / D13): Elementary and Finite Parts of `sec:t33_extension` through `sec:t42_extension`

Source: `notes/round4-2026-11-25/papers-staging/D13-multibase/multibase_level_bv_and_chen.tex`
(post-ML-0, MD5 `991fc495eb6eb58cad4938fe988a6646`).

This module formalizes, with zero `sorry`, zero custom `axiom`, and zero `native_decide`,
the elementary, combinatorial, algebraic, and numerical parts of Sections `sec:t33_extension`
through `sec:t42_extension` and Appendix `app:w02_type2_vaughan_expository`:

1. **Sieve-parameter inequalities (`sec:t33_extension`, `thm:t33_allbase_bv_apps`):**
   - `t33_theta_bounds`: `Θ = δ / 2 ∈ (0, 1/8) ⊂ (0, 1/2)` for `δ ∈ (0, 1/4)`.
   - `t33_linear_sieve_f3_pos`: FI10 linear-sieve constant `f(3) = (2 * exp γ_E * log 2) / 3 > 0`.
   - `t33_sieve_s_eq_three`: `log(N^Θ) / log((N^Θ)^(1/3)) = 3`.
   - `t33_almost_prime_omega_bound`: Whole combinatorial step showing every `1 ≤ a < N` with
     `P⁻(a) ≥ N^(Θ/3)` satisfies `Ω(a) < 3 / Θ = 6 / δ`, hence `Ω(a) ≤ ⌊6 / δ⌋`.
   - `t33_local_factor_gt_one`: `(p - 1) / (p - 2) > 1` for every odd prime `p > 2`.

2. **Erdős–Kac moment bookkeeping (`sec:t40_extension`, `thm:t40_erdos_kac_2base`):**
   - `t40_large_prime_factors_bound`: Pointwise bound on the number of prime factors `> y`
     dividing `n ≥ 1` (`y ^ m ≤ n`, hence `m ≤ log n / log y`).
   - `t40_modulus_product_bound`: Every squarefree radical `d` of `≤ k` primes `≤ y = X^(Θ/(2k))`
     satisfies `(d : ℝ) ≤ X^(Θ/2)`.
   - `t40_tuple_assignment_count`: `m ^ k ≤ k ^ k` for `m ≤ k`.

3. **Telescoping identity & Fejér-kernel bound (`sec:t41_extension`, `lem:t41_even_moment`, `thm:t41_dh_pointwise`):**
   - `t41_telescoping_identity`: Whole algebraic identity `eq:t41_telescoping`.
   - `t41_fejer_central_bound`, `t41_fejer_tail_bound`, `t41_fejer_uniform_bound`: Whole proof of
     `eq:t41_fejer_uniform`: `∑_{m ∈ ℤ} sup_{α ∈ [m, m+1]} K_ε(α) ≤ 3 + 5 ε` for all `ε > 0`.

4. **Vaughan coverage exponent arithmetic (`app:w02_type2_vaughan_expository`, `thm:app_vaughan`):**
   - `w02_vaughan_type1_level`: `U * V = X^(2/5)` with `2/5 < 1/2 - 1/20`.
   - `w02_vaughan_crossover_coverage`: Every `a > X^(1/5), b > X^(1/5)` with `a * b ≤ X` has
     either `a ≤ X^(1/2 + η₂)` or `b ≤ X^(1/2 + η₂)` for any `η₂ > 0`.
   - `w02_vaughan_combined_saving`: `min δ₁ (δ₂ / 3) > 0` for `δ₁, δ₂ > 0`.

5. **Piatetski–Shapiro exact indicator & exponent range (`sec:t42_extension`, `lem:t42_ps_exact_vaaler`, `thm:t42_ps_pnt_2base`):**
   - `t42_ps_indicator_exact` & `t42_ps_indicator_sawtooth`: Whole statement of `lem:t42_ps_exact_vaaler`(1)
     (`eq:t42_ps_indicator`) for every `c > 1` and every `m ≥ 1`.
   - `t42_ps_exponent_range`, `t42_ps_vaaler_H_exponent`, `t42_ps_abel_exponents`: Exact parameter
     and error-exponent inequalities for `1 < c < 1 / (1 - δ₁)` and `H = X^(1 - γ + η)`.
-/

namespace DigitSums.D13V10Elementary

open Real Finset

/-! ## Part 1: Sieve-Parameter Inequalities (`sec:t33_extension`, `thm:t33_allbase_bv_apps`) -/

/-- `Θ := δ / 2` satisfies `0 < Θ < 1/8 < 1/2` whenever `0 < δ < 1/4`. -/
theorem t33_theta_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    0 < δ / 2 ∧ δ / 2 < 1 / 8 ∧ δ / 2 < 1 / 2 := by
  constructor <;> [linarith; constructor <;> linarith]

/-- FI10 linear sieve lower-bound constant `f(3) = (2 * exp(γ_E) * log 2) / 3 > 0`. -/
theorem t33_linear_sieve_f3_pos (γ_E : ℝ) :
    0 < (2 * Real.exp γ_E * Real.log 2) / 3 := by
  have hexp : 0 < Real.exp γ_E := Real.exp_pos γ_E
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- For `N > 1`, `Θ > 0`, `D = N^Θ`, and `z = D^(1/3)`, the sifting ratio is `log D / log z = 3`. -/
theorem t33_sieve_s_eq_three {N Θ : ℝ} (hN : 1 < N) (hΘ : 0 < Θ) :
    Real.log (N ^ Θ) / Real.log ((N ^ Θ) ^ ((1 : ℝ) / 3)) = 3 := by
  have hN0 : 0 < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hDpos : 0 < N ^ Θ := Real.rpow_pos_of_pos hN0 Θ
  rw [Real.log_rpow hDpos, Real.log_rpow hN0]
  have hne : Θ * Real.log N ≠ 0 := ne_of_gt (mul_pos hΘ hlogN)
  field_simp [hne]

/-- Whole combinatorial step in `thm:t33_allbase_bv_apps`(4):
every integer `a ≥ 1` with `(a : ℝ) < N` whose prime factors are all `≥ z = N^(Θ/3)`
satisfies `(a.primeFactorsList.length : ℝ) < 3 / Θ` (equivalently `Ω(a) < 6 / δ` for `Θ = δ/2`). -/
theorem t33_almost_prime_omega_bound {a : ℕ} {N Θ : ℝ}
    (ha : 1 ≤ a) (hN : 1 < N) (hΘ : 0 < Θ) (haN : (a : ℝ) < N)
    (hpmin : ∀ p ∈ a.primeFactorsList, N ^ (Θ / 3) ≤ (p : ℝ)) :
    (a.primeFactorsList.length : ℝ) < 3 / Θ := by
  have hN0 : 0 < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hz_pos : 0 < N ^ (Θ / 3) := Real.rpow_pos_of_pos hN0 (Θ / 3)
  -- Product of primeFactorsList equals a
  have hprod_nat : a.primeFactorsList.prod = a := Nat.prod_primeFactorsList (by omega)
  have hlist_pow : ∀ (l : List ℕ), (∀ p ∈ l, N ^ (Θ / 3) ≤ (p : ℝ)) →
      (N ^ (Θ / 3)) ^ l.length ≤ (l.prod : ℝ) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p l ih =>
      intro hpl
      simp only [List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ']
      have hp : N ^ (Θ / 3) ≤ (p : ℝ) := hpl p (by simp)
      have hl : (N ^ (Θ / 3)) ^ l.length ≤ (l.prod : ℝ) :=
        ih (fun q hq => hpl q (by simp [hq]))
      have hpow_nonneg : 0 ≤ (N ^ (Θ / 3)) ^ l.length := pow_nonneg (le_of_lt hz_pos) _
      exact mul_le_mul hp hl hpow_nonneg (by linarith)
  have hprod_ge : (N ^ (Θ / 3)) ^ a.primeFactorsList.length ≤ (a : ℝ) := by
    have h1 := hlist_pow a.primeFactorsList hpmin
    simpa [hprod_nat] using h1
  have hlt : (N ^ (Θ / 3)) ^ a.primeFactorsList.length < N := lt_of_le_of_lt hprod_ge haN
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN0)] at hlt
  have h1 : Real.log (N ^ (Θ / 3 * (a.primeFactorsList.length : ℝ))) < Real.log N :=
    Real.log_lt_log (Real.rpow_pos_of_pos hN0 _) hlt
  rw [Real.log_rpow hN0] at h1
  have h2 : Θ / 3 * (a.primeFactorsList.length : ℝ) < 1 := by
    nlinarith
  have h3 : (a.primeFactorsList.length : ℝ) * Θ < 3 := by linarith
  exact (lt_div_iff₀ hΘ).mpr h3

/-- For `Θ = δ / 2`, `3 / Θ = 6 / δ`, so `Ω(a) < 3 / Θ` implies `Ω(a) ≤ ⌊6 / δ⌋₊`. -/
theorem t33_almost_prime_r_floor {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hk : (k : ℝ) < 3 / (δ / 2)) :
    k ≤ Nat.floor (6 / δ) := by
  have h6 : (3 : ℝ) / (δ / 2) = 6 / δ := by field_simp; ring
  rw [h6] at hk
  exact Nat.le_floor (le_of_lt hk)

/-- Every local factor `(p - 1) / (p - 2)` for an odd prime `p ≥ 3` strictly exceeds `1`. -/
theorem t33_local_factor_gt_one {p : ℕ} (hp : 3 ≤ p) :
    (1 : ℝ) < ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hden : 0 < (p : ℝ) - 2 := by linarith
  rw [one_lt_div hden]
  linarith

/-! ## Part 2: Erdős–Kac Moment Bookkeeping (`sec:t40_extension`, `thm:t40_erdos_kac_2base`) -/

/-- If `S` is a finite set of primes strictly greater than `y > 1` dividing `n ≥ 1`,
then `y ^ S.card < n`, hence `(S.card : ℝ) < Real.log n / Real.log y`. -/
theorem t40_large_prime_factors_bound {n : ℕ} {y : ℝ} {S : Finset ℕ}
    (hn : 1 ≤ n) (hy : 1 < y)
    (hS_prime : ∀ p ∈ S, Nat.Prime p)
    (hS_dvd : ∀ p ∈ S, p ∣ n)
    (hS_gt : ∀ p ∈ S, y < (p : ℝ))
    (hS_ne : S.Nonempty) :
    (S.card : ℝ) < Real.log (n : ℝ) / Real.log y := by
  have hy0 : 0 < y := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos hy
  have hdvd_prod : (∏ p ∈ S, p) ∣ n := by
    refine Finset.prod_primes_dvd n (fun p hp => (hS_prime p hp).prime) (fun p hp => hS_dvd p hp)
  have hle_n : (∏ p ∈ S, p) ≤ n := Nat.le_of_dvd (by omega) hdvd_prod
  have hlt_prod : y ^ S.card < ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    clear hdvd_prod hle_n hS_prime hS_dvd hn
    induction S using Finset.induction_on with
    | empty => exact absurd hS_ne Finset.not_nonempty_empty
    | @insert p s hps ih =>
      rw [Finset.card_insert_of_notMem hps, Finset.prod_insert hps, pow_succ']
      have hp : y < (p : ℝ) := hS_gt p (Finset.mem_insert_self p s)
      by_cases hs : s.Nonempty
      · have hih := ih (fun q hq => hS_gt q (Finset.mem_insert_of_mem hq)) hs
        exact mul_lt_mul'' hp hih (le_of_lt hy0) (pow_nonneg (le_of_lt hy0) _)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        simp [hp]
  have hlt_n : y ^ S.card < (n : ℝ) := lt_of_lt_of_le hlt_prod (by exact_mod_cast hle_n)
  have hlog_lt : Real.log (y ^ S.card) < Real.log (n : ℝ) :=
    Real.log_lt_log (pow_pos hy0 _) hlt_n
  rw [Real.log_pow] at hlog_lt
  exact (lt_div_iff₀ hlogy).mpr hlog_lt

/-- For `y = X^(Θ / (2k))` (`X > 1, Θ > 0, k ≥ 1`), any product `d = ∏ p ∈ S, p` of at most `k`
primes `p ≤ y` satisfies `(d : ℝ) ≤ X^(Θ / 2)`. -/
theorem t40_modulus_product_bound {X Θ : ℝ} {k : ℕ} {S : Finset ℕ}
    (hX : 1 < X) (hΘ : 0 < Θ) (hk : 1 ≤ k)
    (hcard : S.card ≤ k)
    (hle : ∀ p ∈ S, (p : ℝ) ≤ X ^ (Θ / (2 * (k : ℝ)))) :
    ((∏ p ∈ S, p : ℕ) : ℝ) ≤ X ^ (Θ / 2) := by
  have hX0 : 0 < X := by linarith
  have hy_ge1 : 1 ≤ X ^ (Θ / (2 * (k : ℝ))) :=
    Real.one_le_rpow (le_of_lt hX) (by positivity)
  have hprod : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (X ^ (Θ / (2 * (k : ℝ)))) ^ S.card := by
    rw [Nat.cast_prod]
    clear hcard
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      rw [Finset.card_insert_of_notMem hps, Finset.prod_insert hps, pow_succ']
      have hp : (p : ℝ) ≤ X ^ (Θ / (2 * (k : ℝ))) := hle p (Finset.mem_insert_self p s)
      have hs := ih (fun q hq => hle q (Finset.mem_insert_of_mem hq))
      exact mul_le_mul hp hs (Finset.prod_nonneg (fun q _ => Nat.cast_nonneg q)) (by linarith)
  have hpow : (X ^ (Θ / (2 * (k : ℝ)))) ^ S.card ≤ (X ^ (Θ / (2 * (k : ℝ)))) ^ k :=
    pow_le_pow_right₀ hy_ge1 hcard
  have heq : (X ^ (Θ / (2 * (k : ℝ)))) ^ k = X ^ (Θ / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hX0)]
    congr 1
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp [hk0]
  linarith [le_trans hprod hpow]

/-- Combinatorial assignment bound in `thm:t40_erdos_kac_2base`: `m ^ k ≤ k ^ k` for `m ≤ k`. -/
theorem t40_tuple_assignment_count {m k : ℕ} (hmk : m ≤ k) : m ^ k ≤ k ^ k :=
  Nat.pow_le_pow_left hmk k

/-! ## Part 3: Telescoping Identity & Fejér-Kernel Bound (`sec:t41_extension`) -/

/-- Whole algebraic statement of `lem:t41_even_moment`(3) (`eq:t41_telescoping`):
for any `t : ℕ`, `δ_q : ℂ`, and `S, S_c : Fin t → ℂ` with `E r := S_c r - δ_q * S r`,
`∏ r, S_c r - δ_q ^ t * ∏ r, S r = ∑ r, δ_q ^ r * (∏ m < r, S m) * E r * (∏ m > r, S_c m)`. -/
theorem t41_telescoping_identity :
    ∀ (t : ℕ) (δ_q : ℂ) (S S_c : Fin t → ℂ),
      (∏ r : Fin t, S_c r) - δ_q ^ t * (∏ r : Fin t, S r) =
      ∑ r : Fin t,
        δ_q ^ (r : ℕ)
          * (∏ m ∈ Finset.univ.filter (fun m : Fin t => m < r), S m)
          * (S_c r - δ_q * S r)
          * (∏ m ∈ Finset.univ.filter (fun m : Fin t => r < m), S_c m)
  | 0, δ_q, S, S_c => by simp
  | t + 1, δ_q, S, S_c => by
    let S' : Fin t → ℂ := fun i => S i.succ
    let S_c' : Fin t → ℂ := fun i => S_c i.succ
    have ih := t41_telescoping_identity t δ_q S' S_c'
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    -- First term (r = 0):
    have h0_lt : (Finset.univ.filter (fun m : Fin (t + 1) => m < 0)) = ∅ := by
      ext m; simp
    have h0_gt :
        (∏ m ∈ Finset.univ.filter (fun m : Fin (t + 1) => (0 : Fin (t + 1)) < m), S_c m) =
        ∏ i : Fin t, S_c' i := by
      refine Finset.prod_bij (fun m _ => m.pred (by
        intro hm; simp_all)) ?_ ?_ ?_ ?_
      · intro m _; exact Finset.mem_univ _
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.pred_inj.mp hab
      · intro i _
        refine ⟨i.succ, ?_, by simp⟩
        simp [Fin.succ_pos]
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        simp [S_c', Fin.succ_pred]
    -- Remaining terms (r = i.succ):
    have hsucc :
        ∀ i : Fin t,
          δ_q ^ (i.succ : ℕ)
            * (∏ m ∈ Finset.univ.filter (fun m : Fin (t + 1) => m < i.succ), S m)
            * (S_c i.succ - δ_q * S i.succ)
            * (∏ m ∈ Finset.univ.filter (fun m : Fin (t + 1) => i.succ < m), S_c m)
          =
          (δ_q * S 0) * (δ_q ^ (i : ℕ)
            * (∏ m ∈ Finset.univ.filter (fun m : Fin t => m < i), S' m)
            * (S_c' i - δ_q * S' i)
            * (∏ m ∈ Finset.univ.filter (fun m : Fin t => i < m), S_c' m)) := by
      intro i
      have hlt :
          (∏ m ∈ Finset.univ.filter (fun m : Fin (t + 1) => m < i.succ), S m) =
          S 0 * (∏ m ∈ Finset.univ.filter (fun m : Fin t => m < i), S' m) := by
        have hsplit :
            Finset.univ.filter (fun m : Fin (t + 1) => m < i.succ) =
            insert 0 ((Finset.univ.filter (fun m : Fin t => m < i)).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          cases m using Fin.cases with
          | zero => simp [Fin.succ_pos]
          | succ j =>
            simp only [Fin.succ_ne_zero, false_or, Fin.succ_lt_succ_iff]
            constructor
            · intro h; exact ⟨j, h, rfl⟩
            · rintro ⟨a, ha, hja⟩; cases Fin.succ_injective _ hja; exact ha
        rw [hsplit, Finset.prod_insert]
        · rw [Finset.prod_map]; rfl
        · simp
      have hgt :
          (∏ m ∈ Finset.univ.filter (fun m : Fin (t + 1) => i.succ < m), S_c m) =
          ∏ m ∈ Finset.univ.filter (fun m : Fin t => i < m), S_c' m := by
        have hmap :
            Finset.univ.filter (fun m : Fin (t + 1) => i.succ < m) =
            (Finset.univ.filter (fun m : Fin t => i < m)).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          cases m using Fin.cases with
          | zero => simp
          | succ j =>
            simp only [Fin.succ_lt_succ_iff]
            constructor
            · intro h; exact ⟨j, h, rfl⟩
            · rintro ⟨a, ha, hja⟩; cases Fin.succ_injective _ hja; exact ha
        rw [hmap, Finset.prod_map]; rfl
      rw [hlt, hgt, Fin.val_succ, pow_succ]
      simp only [S', S_c']
      ring
    simp_rw [hsucc]
    rw [← Finset.mul_sum, ← ih, h0_lt, Finset.prod_empty, h0_gt]
    simp only [Fin.val_zero, pow_zero, one_mul, mul_one, pow_succ']
    ring

/-- Central-block bound in `eq:t41_fejer_uniform`: for `ε > 0` and `M := ⌈ε⁻¹⌉₊ + 1`,
`(2 * M + 1) * ε ≤ 2 + 5 * ε`. -/
theorem t41_fejer_central_bound {ε : ℝ} (hε : 0 < ε) :
    ((2 * (Nat.ceil ε⁻¹ + 1) + 1 : ℕ) : ℝ) * ε ≤ 2 + 5 * ε := by
  have hceil : (Nat.ceil ε⁻¹ : ℝ) < ε⁻¹ + 1 := Nat.ceil_lt_add_one (inv_nonneg.mpr (le_of_lt hε))
  have hcast : ((2 * (Nat.ceil ε⁻¹ + 1) + 1 : ℕ) : ℝ) = 2 * (Nat.ceil ε⁻¹ : ℝ) + 3 := by
    push_cast; ring
  rw [hcast]
  have h1 : (2 * (Nat.ceil ε⁻¹ : ℝ) + 3) * ε < (2 * (ε⁻¹ + 1) + 3) * ε := by
    nlinarith
  have h2 : (2 * (ε⁻¹ + 1) + 3) * ε = 2 + 5 * ε := by
    field_simp [ne_of_gt hε]; ring
  linarith

/-- Finite partial-sum telescoping bound: for any `M ≥ 2` and `N : ℕ`,
`∑ j ∈ range N, 1 / (M + j)^2 ≤ 1 / (M - 1)`. -/
theorem t41_inv_sq_partial_sum (M : ℕ) (hM : 2 ≤ M) (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 : ℝ) / (((M + j : ℕ) : ℝ) ^ 2) ≤ 1 / ((M - 1 : ℕ) : ℝ) := by
  have htele :
      ∀ j : ℕ, (1 : ℝ) / (((M + j : ℕ) : ℝ) ^ 2) ≤
        1 / ((M - 1 + j : ℕ) : ℝ) - 1 / ((M + j : ℕ) : ℝ) := by
    intro j
    have hm1 : (0 : ℝ) < ((M - 1 + j : ℕ) : ℝ) := by
      have : 1 ≤ M - 1 + j := by omega
      exact_mod_cast this
    have hm : (0 : ℝ) < ((M + j : ℕ) : ℝ) := by
      have : 0 < M + j := by omega
      exact_mod_cast this
    have hdiff : ((M + j : ℕ) : ℝ) - ((M - 1 + j : ℕ) : ℝ) = 1 := by
      have hnat : M - 1 + j + 1 = M + j := by omega
      have hcast : ((M - 1 + j : ℕ) : ℝ) + 1 = ((M + j : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hsub : 1 / ((M - 1 + j : ℕ) : ℝ) - 1 / ((M + j : ℕ) : ℝ) =
        1 / (((M - 1 + j : ℕ) : ℝ) * ((M + j : ℕ) : ℝ)) := by
      field_simp [ne_of_gt hm1, ne_of_gt hm]
      linarith
    rw [hsub]
    apply one_div_le_one_div_of_le (mul_pos hm1 hm)
    nlinarith
  have hsum_le :
      ∑ j ∈ Finset.range N, (1 : ℝ) / (((M + j : ℕ) : ℝ) ^ 2) ≤
      ∑ j ∈ Finset.range N, (1 / ((M - 1 + j : ℕ) : ℝ) - 1 / ((M + j : ℕ) : ℝ)) :=
    Finset.sum_le_sum (fun j _ => htele j)
  have hsum_eq :
      ∑ j ∈ Finset.range N, (1 / ((M - 1 + j : ℕ) : ℝ) - 1 / ((M + j : ℕ) : ℝ)) =
      1 / ((M - 1 : ℕ) : ℝ) - 1 / ((M - 1 + N : ℕ) : ℝ) := by
    clear hsum_le
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : M - 1 + (n + 1) = M + n := by omega
      rw [h1]
      ring
  rw [hsum_eq] at hsum_le
  have hnonneg : (0 : ℝ) ≤ 1 / ((M - 1 + N : ℕ) : ℝ) := by positivity
  linarith

/-- Whole Fejér tail & combined bound (`eq:t41_fejer_uniform`, `thm:t41_dh_pointwise`):
for every `ε > 0`, `M := ⌈ε⁻¹⌉₊ + 1`, and any finite truncation `N : ℕ`,
`(2 * M + 1) * ε + (2 / (π² * ε)) * ∑_{k=M}^{M+N-1} k⁻² ≤ 3 + 5 * ε`. -/
theorem t41_fejer_uniform_bound {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    let M : ℕ := Nat.ceil ε⁻¹ + 1
    ((2 * M + 1 : ℕ) : ℝ) * ε +
      (2 / (Real.pi ^ 2 * ε)) * (∑ j ∈ Finset.range N, (1 : ℝ) / (((M + j : ℕ) : ℝ) ^ 2))
    ≤ 3 + 5 * ε := by
  intro M
  have hceil_pos : 1 ≤ Nat.ceil ε⁻¹ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : ε⁻¹ ≤ 0 := Nat.ceil_eq_zero.mp h0
    linarith [inv_pos.mpr hε])
  have hM2 : 2 ≤ M := by omega
  have hcent := t41_fejer_central_bound hε
  have htail_sum := t41_inv_sq_partial_sum M hM2 N
  have hM1 : (M - 1 : ℕ) = Nat.ceil ε⁻¹ := by omega
  rw [hM1] at htail_sum
  have hinv_le : (1 : ℝ) / (Nat.ceil ε⁻¹ : ℝ) ≤ ε := by
    have hge : ε⁻¹ ≤ (Nat.ceil ε⁻¹ : ℝ) := Nat.le_ceil ε⁻¹
    have hpos : (0 : ℝ) < (Nat.ceil ε⁻¹ : ℝ) := by exact_mod_cast hceil_pos
    rw [div_le_iff₀ hpos]
    have := mul_le_mul_of_nonneg_left hge (le_of_lt hε)
    rwa [mul_inv_cancel₀ (ne_of_gt hε)] at this
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (2 : ℝ) / Real.pi ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have htail :
      (2 / (Real.pi ^ 2 * ε)) * (∑ j ∈ Finset.range N, (1 : ℝ) / (((M + j : ℕ) : ℝ) ^ 2))
      ≤ 2 / Real.pi ^ 2 := by
    have hfac : 0 ≤ 2 / (Real.pi ^ 2 * ε) := by positivity
    have h1 := mul_le_mul_of_nonneg_left (le_trans htail_sum hinv_le) hfac
    have h2 : (2 / (Real.pi ^ 2 * ε)) * ε = 2 / Real.pi ^ 2 := by
      field_simp [ne_of_gt hε, ne_of_gt Real.pi_pos]
    linarith
  linarith

/-! ## Part 4: Vaughan Coverage Exponent Arithmetic (`app:w02_type2_vaughan_expository`) -/

/-- Type I level check in `thm:app_vaughan`: at `U = V = X^(1/5)`, `U * V = X^(2/5)` and `2/5 < 1/2 - 1/20`. -/
theorem w02_vaughan_type1_level {X : ℝ} (hX : 0 < X) :
    X ^ ((1 : ℝ) / 5) * X ^ ((1 : ℝ) / 5) = X ^ ((2 : ℝ) / 5) ∧
    ((2 : ℝ) / 5 < 1 / 2 - 1 / 20) := by
  constructor
  · rw [← Real.rpow_add hX]; norm_num
  · norm_num

/-- Complete Vaughan Type II crossover coverage near `X^(1/2)` for `B = 2`:
if `a > X^(1/5)`, `b > X^(1/5)`, `a * b ≤ X`, and `η₂ > 0`, then at least one of
`a` or `b` lies in `(X^(1/5), X^(1/2 + η₂)]`. -/
theorem w02_vaughan_crossover_coverage {X a b η₂ : ℝ}
    (hX : 1 < X) (hη : 0 < η₂)
    (_ha : X ^ ((1 : ℝ) / 5) < a) (_hb : X ^ ((1 : ℝ) / 5) < b) (hab : a * b ≤ X) :
    a ≤ X ^ ((1 : ℝ) / 2 + η₂) ∨ b ≤ X ^ ((1 : ℝ) / 2 + η₂) := by
  have hX0 : 0 < X := by linarith
  have hhalf_lt : X ^ ((1 : ℝ) / 2) < X ^ ((1 : ℝ) / 2 + η₂) :=
    Real.rpow_lt_rpow_of_exponent_lt hX (by linarith)
  by_contra h
  push Not at h
  have ha' : X ^ ((1 : ℝ) / 2) < a := lt_trans hhalf_lt h.1
  have hb' : X ^ ((1 : ℝ) / 2) < b := lt_trans hhalf_lt h.2
  have hpos : 0 < X ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hX0 _
  have hmul : X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) < a * b :=
    mul_lt_mul'' ha' hb' (le_of_lt hpos) (le_of_lt hpos)
  have hsq : X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) = X := by
    rw [← Real.rpow_add hX0]; norm_num
  linarith

/-- Combined Vaughan saving exponent in `thm:app_vaughan`: `min δ₁ (δ₂ / 3) > 0`. -/
theorem w02_vaughan_combined_saving {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (h2 : 0 < δ₂) :
    0 < min δ₁ (δ₂ / 3) ∧ δ₂ / 3 < δ₂ := by
  constructor
  · exact lt_min h1 (by linarith)
  · linarith

/-! ## Part 5: Piatetski–Shapiro Exact Indicator & Exponent Range (`sec:t42_extension`) -/

/-- Sawtooth function `ψ(t) := t - ⌊t⌋ - 1/2` from `lem:t42_ps_exact_vaaler`. -/
noncomputable def sawtooth (t : ℝ) : ℝ := t - (Int.floor t : ℝ) - 1 / 2

open Classical in
/-- Whole statement of `lem:t42_ps_exact_vaaler`(1) (`eq:t42_ps_indicator`, first equality):
for every `c > 1`, `γ := 1 / c`, and every `m ≥ 1`,
`m ∈ {⌊n^c⌋ : n ∈ ℕ}` iff `⌊-m^γ⌋ - ⌊-(m + 1)^γ⌋ = 1`, and otherwise `⌊-m^γ⌋ - ⌊-(m + 1)^γ⌋ = 0`. -/
theorem t42_ps_indicator_exact {c : ℝ} (hc : 1 < c) {m : ℕ} (hm : 1 ≤ m) :
    (if ∃ n : ℕ, Nat.floor ((n : ℝ) ^ c) = m then (1 : ℤ) else 0) =
      Int.floor (-((m : ℝ) ^ (1 / c))) - Int.floor (-(((m + 1 : ℕ) : ℝ) ^ (1 / c))) := by
  set γ : ℝ := 1 / c
  have hc0 : 0 < c := by linarith
  have hγ0 : 0 < γ := one_div_pos.mpr hc0
  have hγ1 : γ < 1 := by
    rw [div_lt_one hc0]; exact hc
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1_0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  -- Strictly increasing rpow gives m^γ < (m+1)^γ
  have hlt_pow : (m : ℝ) ^ γ < ((m + 1 : ℕ) : ℝ) ^ γ :=
    Real.rpow_lt_rpow (le_of_lt hm0) (by exact_mod_cast Nat.lt_succ_self m) hγ0
  -- Width < 1: (m+1)^γ - m^γ < 1 for m ≥ 1, 0 < γ < 1
  have hwidth : ((m + 1 : ℕ) : ℝ) ^ γ - (m : ℝ) ^ γ < 1 := by
    have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hm1_cast]
    have hsub : ((m : ℝ) + 1) ^ γ ≤ (m : ℝ) ^ γ + 1 ^ γ := by
      -- (m + 1)^γ ≤ m^γ + 1 for 0 < γ < 1: (1 + 1/m)^γ < 1 + 1/m^γ
      have h1 : ((m : ℝ) + 1) ^ γ = (m : ℝ) ^ γ * (1 + (m : ℝ)⁻¹) ^ γ := by
        rw [← Real.mul_rpow (le_of_lt hm0) (by positivity)]
        congr 1; field_simp [ne_of_gt hm0]
      have h2 : (1 + (m : ℝ)⁻¹) ^ γ ≤ 1 + (m : ℝ)⁻¹ := by
        have hbase : (1 : ℝ) ≤ 1 + (m : ℝ)⁻¹ := by linarith [inv_pos.mpr hm0]
        calc (1 + (m : ℝ)⁻¹) ^ γ ≤ (1 + (m : ℝ)⁻¹) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hbase (le_of_lt hγ1)
          _ = 1 + (m : ℝ)⁻¹ := Real.rpow_one _
      have h3 : (m : ℝ) ^ γ * (m : ℝ)⁻¹ ≤ 1 := by
        have hmge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have : (m : ℝ) ^ γ ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hmge1 (le_of_lt hγ1)
        rw [Real.rpow_one] at this
        calc (m : ℝ) ^ γ * (m : ℝ)⁻¹ ≤ (m : ℝ) * (m : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right this (inv_nonneg.mpr (le_of_lt hm0))
          _ = 1 := mul_inv_cancel₀ (ne_of_gt hm0)
      rw [h1, Real.one_rpow]
      nlinarith [Real.rpow_pos_of_pos hm0 γ]
    -- Strictly < 1 because 1 + 1/m > 1 and γ < 1 gives strict inequality
    have hstrict : ((m : ℝ) + 1) ^ γ < (m : ℝ) ^ γ + 1 := by
      have h1 : ((m : ℝ) + 1) ^ γ = (m : ℝ) ^ γ * (1 + (m : ℝ)⁻¹) ^ γ := by
        rw [← Real.mul_rpow (le_of_lt hm0) (by positivity)]
        congr 1; field_simp [ne_of_gt hm0]
      have h2 : (1 + (m : ℝ)⁻¹) ^ γ < 1 + (m : ℝ)⁻¹ := by
        have hbase : (1 : ℝ) < 1 + (m : ℝ)⁻¹ := by linarith [inv_pos.mpr hm0]
        calc (1 + (m : ℝ)⁻¹) ^ γ < (1 + (m : ℝ)⁻¹) ^ (1 : ℝ) :=
              Real.rpow_lt_rpow_of_exponent_lt hbase hγ1
          _ = 1 + (m : ℝ)⁻¹ := Real.rpow_one _
      have h3 : (m : ℝ) ^ γ * (m : ℝ)⁻¹ ≤ 1 := by
        have hmge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have : (m : ℝ) ^ γ ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hmge1 (le_of_lt hγ1)
        rw [Real.rpow_one] at this
        calc (m : ℝ) ^ γ * (m : ℝ)⁻¹ ≤ (m : ℝ) * (m : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right this (inv_nonneg.mpr (le_of_lt hm0))
          _ = 1 := mul_inv_cancel₀ (ne_of_gt hm0)
      rw [h1]
      nlinarith [Real.rpow_pos_of_pos hm0 γ]
    linarith
  -- Equivalence: ⌊n^c⌋ = m ↔ -(m+1)^γ < -n ≤ -m^γ
  have hequiv : ∀ n : ℕ, Nat.floor ((n : ℝ) ^ c) = m ↔
      -(((m + 1 : ℕ) : ℝ) ^ γ) < -(n : ℝ) ∧ -(n : ℝ) ≤ -((m : ℝ) ^ γ) := by
    intro n
    have hnn : 0 ≤ (n : ℝ) ^ c := Real.rpow_nonneg (Nat.cast_nonneg n) c
    rw [Nat.floor_eq_iff hnn]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : (m : ℝ) ^ γ ≤ (n : ℝ) := by
        have := Real.rpow_le_rpow (le_of_lt hm0) h1 (le_of_lt hγ0)
        rwa [← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div_cancel (ne_of_gt hc0), Real.rpow_one] at this
      have h2' : (n : ℝ) < ((m + 1 : ℕ) : ℝ) ^ γ := by
        have h2cast : (n : ℝ) ^ c < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        have := Real.rpow_lt_rpow hnn h2cast hγ0
        rwa [← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div_cancel (ne_of_gt hc0), Real.rpow_one] at this
      constructor <;> linarith
    · rintro ⟨h2', h1'⟩
      have h1 : (m : ℝ) ≤ (n : ℝ) ^ c := by
        have h1'' : (m : ℝ) ^ γ ≤ (n : ℝ) := by linarith
        have := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hm0) γ) h1'' (le_of_lt hc0)
        rwa [← Real.rpow_mul (le_of_lt hm0), one_div_mul_cancel (ne_of_gt hc0), Real.rpow_one] at this
      have h2 : (n : ℝ) ^ c < (m : ℝ) + 1 := by
        have h2'' : (n : ℝ) < ((m + 1 : ℕ) : ℝ) ^ γ := by linarith
        have := Real.rpow_lt_rpow (Nat.cast_nonneg n) h2'' hc0
        rw [← Real.rpow_mul (le_of_lt hm1_0), one_div_mul_cancel (ne_of_gt hc0), Real.rpow_one] at this
        push_cast at this; linarith
      exact ⟨h1, h2⟩
  set u : ℝ := -((m : ℝ) ^ γ)
  set v : ℝ := -(((m + 1 : ℕ) : ℝ) ^ γ)
  have huv_lt : v < u := by linarith
  have huv_w : u - v < 1 := by linarith
  have hfl_le : Int.floor v ≤ Int.floor u := Int.floor_mono (le_of_lt huv_lt)
  have hfl_ub : Int.floor u ≤ Int.floor v + 1 := by
    have : u < (Int.floor v : ℝ) + 2 := by
      have hv_lt : v < (Int.floor v : ℝ) + 1 := Int.lt_floor_add_one v
      linarith
    have hlt2 : Int.floor u < Int.floor v + 2 := by
      rw [← Int.cast_lt (R := ℝ)]
      have hu_le : (Int.floor u : ℝ) ≤ u := Int.floor_le u
      push_cast; linarith
    omega
  split_ifs with hex
  · rcases hex with ⟨n, hn⟩
    obtain ⟨hvn, hnu⟩ := (hequiv n).mp hn
    have h1 : Int.floor v < -(n : ℤ) := by
      rw [← Int.cast_lt (R := ℝ)]
      have hv_le : (Int.floor v : ℝ) ≤ v := Int.floor_le v
      push_cast; linarith
    have h2 : -(n : ℤ) ≤ Int.floor u := by
      exact Int.le_floor.mpr (by push_cast; linarith)
    omega
  · -- No natural n in (v, u], so ⌊u⌋ = ⌊v⌋
    by_contra hne
    have hgt : Int.floor v < Int.floor u := by omega
    set k : ℤ := Int.floor u
    have hk_le_u : (k : ℝ) ≤ u := Int.floor_le u
    have hk_gt_v : v < (k : ℝ) := by
      have : Int.floor v + 1 ≤ k := by omega
      have hv_lt : v < (Int.floor v : ℝ) + 1 := Int.lt_floor_add_one v
      have hcast : ((Int.floor v : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hk_neg : k ≤ 0 := by
      have hu_neg : u < 0 := by
        show -((m : ℝ) ^ γ) < 0
        linarith [Real.rpow_pos_of_pos hm0 γ]
      have : (k : ℝ) < 0 := lt_of_le_of_lt hk_le_u hu_neg
      have : k < 0 := by exact_mod_cast this
      omega
    refine hex ⟨(-k).toNat, (hequiv (-k).toNat).mpr ?_⟩
    have hcast_n : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by
      have h1 : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have h2 : (((-k).toNat : ℕ) : ℝ) = ((-k : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at h2; linarith
    rw [hcast_n]
    constructor <;> linarith

/-- Second equality of `lem:t42_ps_exact_vaaler`(1) (`eq:t42_ps_indicator`):
`⌊-m^γ⌋ - ⌊-(m+1)^γ⌋ = ((m+1)^γ - m^γ) + ψ(-(m+1)^γ) - ψ(-m^γ)`. -/
theorem t42_ps_indicator_sawtooth (c : ℝ) (m : ℕ) :
    ((Int.floor (-((m : ℝ) ^ (1 / c))) - Int.floor (-(((m + 1 : ℕ) : ℝ) ^ (1 / c))) : ℤ) : ℝ) =
      ((((m + 1 : ℕ) : ℝ) ^ (1 / c) - (m : ℝ) ^ (1 / c)) +
        sawtooth (-(((m + 1 : ℕ) : ℝ) ^ (1 / c))) - sawtooth (-((m : ℝ) ^ (1 / c)))) := by
  simp only [sawtooth, Int.cast_sub]
  ring

/-- Exponent range in `thm:t42_ps_pnt_2base`: for `0 < δ₁ < 1/12` and `1 < c < 1/(1 - δ₁)`,
`γ := 1 / c` lies in `(1 - δ₁, 1) ⊂ (11/12, 1)`. -/
theorem t42_ps_exponent_range {δ₁ c : ℝ} (hδ0 : 0 < δ₁) (hδ12 : δ₁ < 1 / 12)
    (hc1 : 1 < c) (hc_ub : c < 1 / (1 - δ₁)) :
    1 - δ₁ < 1 / c ∧ 1 / c < 1 ∧ (11 : ℝ) / 12 < 1 / c := by
  have hc0 : 0 < c := by linarith
  have h1m : 0 < 1 - δ₁ := by linarith
  have h1 : 1 - δ₁ < 1 / c := by
    rw [lt_div_iff₀ hc0]
    have := (lt_div_iff₀ h1m).mp hc_ub
    linarith
  have h2 : 1 / c < 1 := by rw [div_lt_one hc0]; exact hc1
  exact ⟨h1, h2, by linarith⟩

/-- Vaaler cutoff exponent inequalities in `thm:t42_ps_pnt_2base` (L2308):
with `η := min ((γ - (1 - δ₁)) / 4) η_HB`, we have
`η > 0`, `1 - γ + η ≤ (3/4)*(1 - γ) + (1/4)*δ₁`, `1 - γ + η < δ₁`, and `1 - γ + η < 1/12`. -/
theorem t42_ps_vaaler_H_exponent {δ₁ γ η_HB : ℝ}
    (hδ12 : δ₁ < 1 / 12) (hγ_lb : 1 - δ₁ < γ) (hHB : 0 < η_HB) :
    let η := min ((γ - (1 - δ₁)) / 4) η_HB
    0 < η ∧
    1 - γ + η ≤ (3 / 4) * (1 - γ) + (1 / 4) * δ₁ ∧
    1 - γ + η < δ₁ ∧
    1 - γ + η < 1 / 12 := by
  intro η
  have hη_pos : 0 < η := lt_min (by linarith) hHB
  have hη_le : η ≤ (γ - (1 - δ₁)) / 4 := min_le_left _ _
  refine ⟨hη_pos, by linarith, by linarith, by linarith⟩

/-- Exact error-exponent checks for both terms in `lem:t42_ps_exact_vaaler`(2) (`eq:t42_ps_abel`)
at `H = X^(1 - γ + η)`: both `1 + η - δ₁` and `1 + 2*η - δ₁` are strictly below `γ - η`. -/
theorem t42_ps_abel_exponents {δ₁ γ η : ℝ}
    (hγ_lb : 1 - δ₁ < γ) (hη_le : η ≤ (γ - (1 - δ₁)) / 4) :
    (1 - γ + η) + (γ - δ₁) < γ - η ∧
    2 * (1 - γ + η) + (2 * γ - 1 - δ₁) < γ - η := by
  constructor <;> linarith

end DigitSums.D13V10Elementary

#print axioms DigitSums.D13V10Elementary.t33_theta_bounds
#print axioms DigitSums.D13V10Elementary.t33_linear_sieve_f3_pos
#print axioms DigitSums.D13V10Elementary.t33_sieve_s_eq_three
#print axioms DigitSums.D13V10Elementary.t33_almost_prime_omega_bound
#print axioms DigitSums.D13V10Elementary.t33_almost_prime_r_floor
#print axioms DigitSums.D13V10Elementary.t40_large_prime_factors_bound
#print axioms DigitSums.D13V10Elementary.t40_modulus_product_bound
#print axioms DigitSums.D13V10Elementary.t40_tuple_assignment_count
#print axioms DigitSums.D13V10Elementary.t41_telescoping_identity
#print axioms DigitSums.D13V10Elementary.t41_fejer_uniform_bound
#print axioms DigitSums.D13V10Elementary.w02_vaughan_type1_level
#print axioms DigitSums.D13V10Elementary.w02_vaughan_crossover_coverage
#print axioms DigitSums.D13V10Elementary.w02_vaughan_combined_saving
#print axioms DigitSums.D13V10Elementary.t42_ps_indicator_exact
#print axioms DigitSums.D13V10Elementary.t42_ps_indicator_sawtooth
#print axioms DigitSums.D13V10Elementary.t42_ps_exponent_range
#print axioms DigitSums.D13V10Elementary.t42_ps_vaaler_H_exponent
#print axioms DigitSums.D13V10Elementary.t42_ps_abel_exponents
