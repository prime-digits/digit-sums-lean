/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L052 Target 2 (Periodic Ostrowski Extension):
For an arbitrary purely periodic continued fraction `[0; \overline{a_0, …, a_{p-1}}]` of period
`p ≥ 1` with positive integer partial quotients `a_j ≥ 1`:
1. Exact monodromy matrix `M = A(a_{p-1}) ⋯ A(a_0)`, `det M = (-1)^p`, discriminant `Δ ≥ 5 > 0`,
   eigenvalues `λ_+ > 1` and `λ_- = (-1)^p / λ_+ ∈ (-1, 1) \ {0}`, and quadratic irrational
   `α ∈ (0, 1)`.
2. Exact period-`p` Galois-conjugate identity (`eq_periodic_galois_id`):
   `perTheta (i + p) = λ_- * perTheta i` and `perTheta (i + k * p) = λ_- ^ k * perTheta i`
   for all `i, k : ℕ`, plus strict sign alternation `0 < (-1)^i * perTheta i` and exact
   telescoping `∑_{k < T} a_{i + 2k + 1} |θ_{i + 2k + 1}| = |θ_i| - |θ_{i + 2T}|`.
3. Canonical periodic Ostrowski representation (`IsPerOstAdmissible`, uniqueness, existence) and
   exact Galois-conjugate carry bound (`lem_periodic_carry_bound`):
   for any sum `S = ∑_{s < K} n_s > 0` of `K ≥ 1` integers supported on `[M, ∞)`,
   `M - m₀ ≤ p * ⌊log K / log λ_+⌋ + 2 * p + 2`.
4. Exact periodic monotone-span theorem (`lem_periodic_monotone_spans`):
   for every `m ≥ 1` and `r` sufficiently large (`m * |θ_r| < 1/2` and `1 ≤ minSupp (m * q_r)`):
   - exact real lift `perOstGalois (m * q_r) = m * θ_r`,
   - even lower-span parity `Even (r - minSupp (m * q_r))`,
   - exact interval characterization `|θ_{m₀ + 1}| < m * |θ_r| < |θ_{m₀ - 1}|`,
   - monotonicity in `m` for fixed `r`: both `U(m, r)` and `L(m, r)` are non-decreasing in `m`,
   - exact period-`p` invariance: `L(m, r + k * p) = L(m, r)`.
5. Explicit counterexample (`periodic_span_not_r_invariant_counterexample`):
   for period `p = 2` with `[0; \overline{1, 10}]`, `U(2, 2) = 1 ≠ 0 = U(2, 3)`, showing that
   the `r`-independent closed forms of `lem:ostrowski_spans`(b) (valid for `p = 1`) do NOT
   hold without fixing the residue class `r mod p` when `p ≥ 2`.
-/
import Mathlib

set_option autoImplicit false

namespace DigitSums.D14OstrowskiPeriodic

open Finset Real Matrix
open scoped Matrix

/-! ## 1. Purely Periodic Continued Fraction Data, Convergents, and Monodromy Matrix -/

/-- A purely periodic continued fraction `[0; \overline{a_0, …, a_{p-1}}]` of period `p ≥ 1`. -/
structure PeriodicCF where
  p : ℕ
  hp : 1 ≤ p
  a : ℕ → ℕ
  ha_pos : ∀ i, 1 ≤ a i
  ha_per : ∀ i, a (i + p) = a i

namespace PeriodicCF

variable (cf : PeriodicCF)

/-- Convergent denominators `q_i`: `q_0 = 1`, `q_1 = a_0`, `q_{i+2} = a_{i+1} q_{i+1} + q_i`. -/
def perQ : ℕ → ℕ
  | 0 => 1
  | 1 => cf.a 0
  | n + 2 => cf.a (n + 1) * perQ (n + 1) + perQ n

/-- Convergent numerators `p_i`: `p_0 = 0`, `p_1 = 1`, `p_{i+2} = a_{i+1} p_{i+1} + p_i`. -/
def perP : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => cf.a (n + 1) * perP (n + 1) + perP n

lemma perQ_pos : ∀ i, 0 < cf.perQ i
  | 0 => by simp [perQ]
  | 1 => by simp [perQ]; exact cf.ha_pos 0
  | n + 2 => by
      rw [perQ]
      have h1 := cf.ha_pos (n + 1)
      have h2 := perQ_pos (n + 1)
      have h3 := perQ_pos n
      nlinarith

lemma perQ_mono : Monotone cf.perQ := by
  refine monotone_nat_of_le_succ fun n => ?_
  match n with
  | 0 => simp [perQ]; exact cf.ha_pos 0
  | k + 1 =>
      rw [perQ]
      have h1 := cf.ha_pos (k + 1)
      have h2 := cf.perQ_pos (k + 1)
      nlinarith

lemma perQ_strictMono_ge_one {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    cf.perQ i < cf.perQ j := by
  induction hij with
  | refl =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [Nat.succ_eq_add_one, show k + 1 + 1 = k + 2 by omega, perQ]
      have h1 := cf.ha_pos (k + 1)
      have h2 := cf.perQ_pos k
      have h3 := cf.perQ_pos (k + 1)
      nlinarith
  | @step m hm ih =>
      rw [Nat.succ_eq_add_one]
      have hle : cf.perQ m ≤ cf.perQ (m + 1) := cf.perQ_mono (Nat.le_succ m)
      omega

lemma perP_le_perQ : ∀ i, cf.perP i ≤ cf.perQ i
  | 0 => by simp [perP, perQ]
  | 1 => by simp [perP, perQ]; exact cf.ha_pos 0
  | n + 2 => by
      rw [perP, perQ]
      have h1 := perP_le_perQ (n + 1)
      have h2 := perP_le_perQ n
      nlinarith

lemma perP_add_lt_perQ_add : ∀ i, 1 ≤ i → cf.perP i + cf.perP (i - 1) < cf.perQ i + cf.perQ (i - 1)
  | 0, h => by omega
  | 1, _ => by simp [perP, perQ]; exact cf.ha_pos 0
  | n + 2, _ => by
      rw [show n + 2 - 1 = n + 1 by omega, perP, perQ]
      have h1 := cf.perP_le_perQ (n + 1)
      have h2 := cf.perP_le_perQ n
      have h3 := perP_add_lt_perQ_add (n + 1) (by omega)
      have ha := cf.ha_pos (n + 1)
      rw [show n + 1 - 1 = n by omega] at h3
      nlinarith

/-- Elementary `2 × 2` continued-fraction step matrix `A(c) = [[c, 1], [1, 0]]`. -/
def stepMat (c : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(c : ℤ), 1; 1, 0]

lemma det_stepMat (c : ℕ) : Matrix.det (stepMat c) = -1 := by
  simp [stepMat, Matrix.det_fin_two]

/-- Prefix product `cfMat k = A(a_{k-1}) ⋯ A(a_0)`. -/
def cfMat : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | k + 1 => stepMat (cf.a k) * cfMat k

lemma det_cfMat (k : ℕ) : Matrix.det (cf.cfMat k) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp [cfMat]
  | succ k ih =>
      rw [cfMat, Matrix.det_mul, det_stepMat, ih, pow_succ]; ring

lemma cfMat_entries (k : ℕ) :
    cf.cfMat (k + 1) = !![(cf.perQ (k + 1) : ℤ), (cf.perP (k + 1) : ℤ);
                          (cf.perQ k : ℤ), (cf.perP k : ℤ)] := by
  induction k with
  | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp [cfMat, stepMat, perQ, perP]
  | succ k ih =>
      rw [cfMat, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [stepMat, perQ, perP, Matrix.mul_apply, Fin.sum_univ_two]

/-- Period-`p` monodromy matrix `M = A(a_{p-1}) ⋯ A(a_0)`. -/
def monodromy : Matrix (Fin 2) (Fin 2) ℤ := cf.cfMat cf.p

lemma cfMat_add_period (i : ℕ) : cf.cfMat (i + cf.p) = cf.cfMat i * cf.monodromy := by
  induction i with
  | zero => simp [cfMat, monodromy]
  | succ i ih =>
      rw [show i + 1 + cf.p = (i + cf.p) + 1 by omega, cfMat, cf.ha_per i, ih, cfMat, Matrix.mul_assoc]

lemma monodromy_entries :
    cf.monodromy = !![(cf.perQ cf.p : ℤ), (cf.perP cf.p : ℤ);
                      (cf.perQ (cf.p - 1) : ℤ), (cf.perP (cf.p - 1) : ℤ)] := by
  unfold monodromy
  have hp : cf.p = (cf.p - 1) + 1 := by have := cf.hp; omega
  conv_lhs => rw [hp]
  rw [cf.cfMat_entries (cf.p - 1), ← hp]

lemma det_monodromy : Matrix.det cf.monodromy = (-1 : ℤ) ^ cf.p :=
  cf.det_cfMat cf.p

/-- Trace of the monodromy matrix `T = q_p + p_{p-1}`. -/
def monoTrace : ℕ := cf.perQ cf.p + cf.perP (cf.p - 1)

lemma monoTrace_ge_three_of_ge_two (hp2 : 2 ≤ cf.p) : 3 ≤ cf.monoTrace := by
  unfold monoTrace
  have hq2 : 2 ≤ cf.perQ 2 := by
    rw [perQ]; have h0 := cf.ha_pos 0; have h1 := cf.ha_pos 1; simp [perQ]; nlinarith
  have hqp : 2 ≤ cf.perQ cf.p := le_trans hq2 (cf.perQ_mono hp2)
  have hp1 : 1 ≤ cf.perP (cf.p - 1) := by
    have hmono : ∀ n, 1 ≤ n → 1 ≤ cf.perP n := by
      intro n hn
      induction n using Nat.strong_induction_on with
      | ind m ih =>
        match m with
        | 0 => omega
        | 1 => simp [perP]
        | k + 2 =>
          rw [perP]
          have h1 := ih (k + 1) (by omega) (by omega)
          have ha := cf.ha_pos (k + 1)
          nlinarith
    exact hmono (cf.p - 1) (by omega)
  omega

/-- Discriminant `Δ = T^2 - 4 * (-1)^p ≥ 5 > 0` of the monodromy matrix. -/
noncomputable def monoDisc : ℝ :=
  (cf.monoTrace : ℝ) ^ 2 - 4 * (-1 : ℝ) ^ cf.p

lemma monoDisc_ge_five : 5 ≤ cf.monoDisc := by
  unfold monoDisc
  rcases Nat.even_or_odd cf.p with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hp2 : 2 ≤ cf.p := by have := cf.hp; omega
    have hT3 : (3 : ℝ) ≤ (cf.monoTrace : ℝ) := by exact_mod_cast cf.monoTrace_ge_three_of_ge_two hp2
    have hneg : (-1 : ℝ) ^ cf.p = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
    rw [hneg]; nlinarith
  · have hT1 : (1 : ℝ) ≤ (cf.monoTrace : ℝ) := by
      unfold monoTrace
      have hq := cf.perQ_pos cf.p
      have : 1 ≤ cf.perQ cf.p + cf.perP (cf.p - 1) := by omega
      exact_mod_cast this
    have hneg : (-1 : ℝ) ^ cf.p = -1 := by rw [hk, pow_add, pow_mul]; norm_num
    rw [hneg]; nlinarith

lemma monoDisc_pos : 0 < cf.monoDisc := by linarith [cf.monoDisc_ge_five]

/-- Leading eigenvalue `λ_+ = (T + √Δ) / 2 > 1` of the monodromy matrix. -/
noncomputable def lamPlus : ℝ :=
  ((cf.monoTrace : ℝ) + Real.sqrt cf.monoDisc) / 2

/-- Conjugate eigenvalue `λ_- = (T - √Δ) / 2 = (-1)^p / λ_+ ∈ (-1, 1) \ {0}`. -/
noncomputable def lamMinus : ℝ :=
  ((cf.monoTrace : ℝ) - Real.sqrt cf.monoDisc) / 2

lemma lamPlus_gt_one : 1 < cf.lamPlus := by
  unfold lamPlus
  have h1 : (1 : ℝ) ≤ (cf.monoTrace : ℝ) := by
    unfold monoTrace; have := cf.perQ_pos cf.p; exact_mod_cast (by omega : 1 ≤ cf.perQ cf.p + cf.perP (cf.p - 1))
  have h2 : (2 : ℝ) < Real.sqrt cf.monoDisc := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [cf.monoDisc_ge_five]
  linarith

lemma lamPlus_pos : 0 < cf.lamPlus := by linarith [cf.lamPlus_gt_one]

lemma lam_mul : cf.lamPlus * cf.lamMinus = (-1 : ℝ) ^ cf.p := by
  have h1 : cf.lamPlus * cf.lamMinus = ((cf.monoTrace : ℝ) ^ 2 - Real.sqrt cf.monoDisc ^ 2) / 4 := by
    unfold lamPlus lamMinus; ring
  rw [h1, Real.sq_sqrt cf.monoDisc_pos.le]
  unfold monoDisc; ring

lemma lam_add : cf.lamPlus + cf.lamMinus = (cf.monoTrace : ℝ) := by
  unfold lamPlus lamMinus; ring

lemma lamMinus_eq_div : cf.lamMinus = (-1 : ℝ) ^ cf.p / cf.lamPlus := by
  have hpos := cf.lamPlus_pos
  rw [eq_div_iff hpos.ne', mul_comm]
  exact cf.lam_mul

lemma abs_lamMinus : |cf.lamMinus| = (cf.lamPlus)⁻¹ := by
  rw [cf.lamMinus_eq_div, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos cf.lamPlus_pos, one_div]

lemma abs_lamMinus_lt_one : |cf.lamMinus| < 1 := by
  rw [cf.abs_lamMinus]
  exact inv_lt_one_of_one_lt₀ cf.lamPlus_gt_one

lemma lamMinus_char : cf.lamMinus ^ 2 - (cf.monoTrace : ℝ) * cf.lamMinus + (-1 : ℝ) ^ cf.p = 0 := by
  have h1 := cf.lam_add
  have h2 := cf.lam_mul
  rw [← h1, ← h2]; ring

/-! ## 2. Quadratic Irrational `α` and Exact Period-`p` Galois-Conjugate Identity -/

/-- The purely periodic continued fraction value `α = (p_{p-1} - λ_-) / q_{p-1} ∈ (0, 1)`. -/
noncomputable def alpha : ℝ :=
  ((cf.perP (cf.p - 1) : ℝ) - cf.lamMinus) / (cf.perQ (cf.p - 1) : ℝ)

lemma alpha_bounds : 0 < cf.alpha ∧ cf.alpha < 1 := by
  unfold alpha
  have hq_pos : (0 : ℝ) < (cf.perQ (cf.p - 1) : ℝ) := by exact_mod_cast cf.perQ_pos (cf.p - 1)
  have hdet : (cf.perQ cf.p : ℝ) * (cf.perP (cf.p - 1) : ℝ) -
      (cf.perP cf.p : ℝ) * (cf.perQ (cf.p - 1) : ℝ) = (-1 : ℝ) ^ cf.p := by
    have hd := cf.det_monodromy
    rw [cf.monodromy_entries, Matrix.det_fin_two] at hd
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hd
    have hcast : (((cf.perQ cf.p : ℤ) * (cf.perP (cf.p - 1) : ℤ) -
        (cf.perP cf.p : ℤ) * (cf.perQ (cf.p - 1) : ℤ) : ℤ) : ℝ) = (((-1 : ℤ) ^ cf.p : ℤ) : ℝ) := by
      exact_mod_cast hd
    simpa using hcast
  have hpp_pos : (0 : ℝ) < (cf.perP cf.p : ℝ) := by
    have h1 : 1 ≤ cf.perP cf.p := by
      have hmono : ∀ n, 1 ≤ n → 1 ≤ cf.perP n := by
        intro n hn
        induction n using Nat.strong_induction_on with
        | ind m ih =>
          match m with
          | 0 => omega
          | 1 => simp [perP]
          | k + 2 =>
            rw [perP]
            have h1 := ih (k + 1) (by omega) (by omega)
            have ha := cf.ha_pos (k + 1)
            nlinarith
      exact hmono cf.p cf.hp
    exact_mod_cast h1
  have hsq : Real.sqrt cf.monoDisc ^ 2 = cf.monoDisc := Real.sq_sqrt cf.monoDisc_pos.le
  have hT : (cf.monoTrace : ℝ) = (cf.perQ cf.p : ℝ) + (cf.perP (cf.p - 1) : ℝ) := by
    unfold monoTrace; push_cast; ring
  have hdisc_eq : cf.monoDisc =
      ((cf.perQ cf.p : ℝ) - (cf.perP (cf.p - 1) : ℝ)) ^ 2 +
        4 * (cf.perP cf.p : ℝ) * (cf.perQ (cf.p - 1) : ℝ) := by
    unfold monoDisc; rw [hT, ← hdet]; ring
  constructor
  · rw [div_pos_iff_of_pos_right hq_pos]
    unfold lamMinus
    have hgt : (cf.perQ cf.p : ℝ) - (cf.perP (cf.p - 1) : ℝ) < Real.sqrt cf.monoDisc := by
      by_cases hnn : (cf.perQ cf.p : ℝ) - (cf.perP (cf.p - 1) : ℝ) ≤ 0
      · linarith [Real.sqrt_pos.mpr cf.monoDisc_pos]
      · push Not at hnn
        rw [Real.lt_sqrt hnn.le, hdisc_eq]
        nlinarith
    linarith
  · rw [div_lt_one hq_pos]
    unfold lamMinus
    have hsum_pos : 0 < (cf.perQ cf.p : ℝ) - (cf.perP (cf.p - 1) : ℝ) + 2 * (cf.perQ (cf.p - 1) : ℝ) := by
      have hle : (cf.perP (cf.p - 1) : ℝ) ≤ (cf.perQ (cf.p - 1) : ℝ) := by
        exact_mod_cast cf.perP_le_perQ (cf.p - 1)
      have hqp_pos : (0 : ℝ) < (cf.perQ cf.p : ℝ) := by exact_mod_cast cf.perQ_pos cf.p
      linarith
    have hlt_sqrt : Real.sqrt cf.monoDisc <
        (cf.perQ cf.p : ℝ) - (cf.perP (cf.p - 1) : ℝ) + 2 * (cf.perQ (cf.p - 1) : ℝ) := by
      rw [Real.sqrt_lt' hsum_pos, hdisc_eq]
      have hstrict : (cf.perP cf.p : ℝ) + (cf.perP (cf.p - 1) : ℝ) <
          (cf.perQ cf.p : ℝ) + (cf.perQ (cf.p - 1) : ℝ) := by
        exact_mod_cast cf.perP_add_lt_perQ_add cf.p cf.hp
      nlinarith
    linarith

/-- Galois-conjugate error `θ_i = q_i α - p_i`. -/
noncomputable def perTheta (i : ℕ) : ℝ :=
  (cf.perQ i : ℝ) * cf.alpha - (cf.perP i : ℝ)

lemma perTheta_zero : cf.perTheta 0 = cf.alpha := by
  simp [perTheta, perQ, perP]

lemma perTheta_recurrence (i : ℕ) :
    cf.perTheta (i + 2) = (cf.a (i + 1) : ℝ) * cf.perTheta (i + 1) + cf.perTheta i := by
  unfold perTheta
  rw [perQ, perP]; push_cast; ring

/-- Right eigenvector property: `M *ᵥ ![α, -1] = λ_- • ![α, -1]`. -/
lemma monodromy_eigenvector :
    (cf.monodromy.map (Int.cast : ℤ → ℝ)) *ᵥ ![cf.alpha, -1] = cf.lamMinus • ![cf.alpha, -1] := by
  have hq_pos : (0 : ℝ) < (cf.perQ (cf.p - 1) : ℝ) := by exact_mod_cast cf.perQ_pos (cf.p - 1)
  have hdet : (cf.perQ cf.p : ℝ) * (cf.perP (cf.p - 1) : ℝ) -
      (cf.perP cf.p : ℝ) * (cf.perQ (cf.p - 1) : ℝ) = (-1 : ℝ) ^ cf.p := by
    have hd := cf.det_monodromy
    rw [cf.monodromy_entries, Matrix.det_fin_two] at hd
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hd
    have hcast : (((cf.perQ cf.p : ℤ) * (cf.perP (cf.p - 1) : ℤ) -
        (cf.perP cf.p : ℤ) * (cf.perQ (cf.p - 1) : ℤ) : ℤ) : ℝ) = (((-1 : ℤ) ^ cf.p : ℤ) : ℝ) := by
      exact_mod_cast hd
    simpa using hcast
  have hT : (cf.monoTrace : ℝ) = (cf.perQ cf.p : ℝ) + (cf.perP (cf.p - 1) : ℝ) := by
    unfold monoTrace; push_cast; ring
  have hchar := cf.lamMinus_char
  rw [hT] at hchar
  ext i
  fin_cases i
  · simp [cf.monodromy_entries, Matrix.mulVec, dotProduct, Fin.sum_univ_two, alpha]
    field_simp [hq_pos.ne']
    nlinarith
  · simp [cf.monodromy_entries, Matrix.mulVec, dotProduct, Fin.sum_univ_two, alpha]
    field_simp [hq_pos.ne']
    ring

/-- **Exact Period-`p` Galois-Conjugate Identity**:
For every purely periodic continued fraction of period `p ≥ 1` and every `i ≥ 0`:
`θ_{i + p} = λ_- * θ_i = ((-1)^p / λ_+) * θ_i`. -/
theorem eq_periodic_galois_id (i : ℕ) :
    cf.perTheta (i + cf.p) = cf.lamMinus * cf.perTheta i := by
  have hmat := cf.cfMat_add_period (i + 1)
  have hmap : (cf.cfMat (i + 1 + cf.p)).map (Int.cast : ℤ → ℝ) =
      (cf.cfMat (i + 1)).map (Int.cast : ℤ → ℝ) * cf.monodromy.map (Int.cast : ℤ → ℝ) := by
    rw [hmat]
    ext r c
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hvec : ((cf.cfMat (i + 1 + cf.p)).map (Int.cast : ℤ → ℝ) *ᵥ ![cf.alpha, -1]) 1 =
      cf.lamMinus * ((cf.cfMat (i + 1)).map (Int.cast : ℤ → ℝ) *ᵥ ![cf.alpha, -1]) 1 := by
    rw [hmap, ← Matrix.mulVec_mulVec, cf.monodromy_eigenvector, Matrix.mulVec_smul]
    simp [smul_eq_mul]
  have h1 : ((cf.cfMat (i + 1)).map (Int.cast : ℤ → ℝ) *ᵥ ![cf.alpha, -1]) 1 = cf.perTheta i := by
    rw [cf.cfMat_entries i]
    simp [perTheta, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have h2 : ((cf.cfMat (i + 1 + cf.p)).map (Int.cast : ℤ → ℝ) *ᵥ ![cf.alpha, -1]) 1 = cf.perTheta (i + cf.p) := by
    rw [show i + 1 + cf.p = (i + cf.p) + 1 by omega, cf.cfMat_entries (i + cf.p)]
    simp [perTheta, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [h2, h1] at hvec
  exact hvec

theorem eq_periodic_galois_id_iter (i k : ℕ) :
    cf.perTheta (i + k * cf.p) = cf.lamMinus ^ k * cf.perTheta i := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show i + (k + 1) * cf.p = (i + k * cf.p) + cf.p by ring,
          cf.eq_periodic_galois_id, ih, pow_succ]; ring

/-- Strict sign alternation `0 < (-1)^i * θ_i` for every `i : ℕ`. -/
theorem perTheta_sign (i : ℕ) : 0 < (-1 : ℝ) ^ i * cf.perTheta i := by
  have hno_same : ∀ (k : ℕ) (s : ℝ), (s = 1 ∨ s = -1) →
      0 ≤ s * cf.perTheta k → 0 ≤ s * cf.perTheta (k + 1) →
      0 < s * cf.perTheta k + s * cf.perTheta (k + 1) → False := by
    intro k s hs hk0 hk1 hpos
    have hgrow : ∀ m : ℕ, 2 ≤ m →
        s * cf.perTheta k + s * cf.perTheta (k + 1) ≤ s * cf.perTheta (k + m) ∧
        0 ≤ s * cf.perTheta (k + m - 1) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm2 : m = 1
        · subst hm2
          have hrec := cf.perTheta_recurrence k
          have ha1 : (1 : ℝ) ≤ (cf.a (k + 1) : ℝ) := by exact_mod_cast cf.ha_pos (k + 1)
          have h1 : s * cf.perTheta (k + 2) = (cf.a (k + 1) : ℝ) * (s * cf.perTheta (k + 1)) + s * cf.perTheta k := by
            rw [hrec]; ring
          refine ⟨?_, by simpa using hk1⟩
          rw [h1]; nlinarith
        · have hm_ge2 : 2 ≤ m := by omega
          obtain ⟨ih1, ih2⟩ := ih hm_ge2
          have hrec := cf.perTheta_recurrence (k + m - 1)
          have heq1 : k + m - 1 + 2 = k + (m + 1) := by omega
          have heq2 : k + m - 1 + 1 = k + m := by omega
          rw [heq1, heq2] at hrec
          have ha1 : (1 : ℝ) ≤ (cf.a (k + m) : ℝ) := by exact_mod_cast cf.ha_pos (k + m)
          have h1 : s * cf.perTheta (k + (m + 1)) =
              (cf.a (k + m) : ℝ) * (s * cf.perTheta (k + m)) + s * cf.perTheta (k + m - 1) := by
            rw [hrec]; ring
          refine ⟨?_, by simpa [Nat.add_sub_cancel] using (le_trans hpos.le ih1)⟩
          rw [h1]; nlinarith
    have h2p : 2 ≤ 2 * cf.p := by have := cf.hp; omega
    have hge := (hgrow (2 * cf.p) h2p).1
    have hper := cf.eq_periodic_galois_id_iter k 2
    have hlam2_lt1 : cf.lamMinus ^ 2 < 1 := by
      have h1 := cf.abs_lamMinus_lt_one
      rw [← sq_abs]; nlinarith [abs_nonneg cf.lamMinus]
    rw [hper] at hge
    have h1 : s * (cf.lamMinus ^ 2 * cf.perTheta k) = cf.lamMinus ^ 2 * (s * cf.perTheta k) := by ring
    rw [h1] at hge
    nlinarith
  induction i with
  | zero => simp [perTheta_zero, cf.alpha_bounds.1]
  | succ i ih =>
    set s : ℝ := (-1 : ℝ) ^ i
    have hs : s = 1 ∨ s = -1 := by
      dsimp [s]
      rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left; rw [← two_mul, pow_mul]; norm_num
      · right; rw [pow_add, pow_mul]; norm_num
    have hstep : (-1 : ℝ) ^ (i + 1) * cf.perTheta (i + 1) = -(s * cf.perTheta (i + 1)) := by
      dsimp [s]; rw [pow_succ]; ring
    rw [hstep]
    by_contra hle
    push Not at hle
    have hge : 0 ≤ s * cf.perTheta (i + 1) := by linarith
    exact hno_same i s hs ih.le hge (by linarith)

lemma abs_perTheta_eq (i : ℕ) : |cf.perTheta i| = (-1 : ℝ) ^ i * cf.perTheta i := by
  have hpos := cf.perTheta_sign i
  have h1 : |(-1 : ℝ) ^ i * cf.perTheta i| = |cf.perTheta i| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← h1, abs_of_pos hpos]

lemma abs_perTheta_pos (i : ℕ) : 0 < |cf.perTheta i| := by
  rw [cf.abs_perTheta_eq]; exact cf.perTheta_sign i

lemma abs_perTheta_step (i : ℕ) :
    |cf.perTheta i| - |cf.perTheta (i + 2)| = (cf.a (i + 1) : ℝ) * |cf.perTheta (i + 1)| := by
  rw [cf.abs_perTheta_eq i, cf.abs_perTheta_eq (i + 1), cf.abs_perTheta_eq (i + 2),
      cf.perTheta_recurrence i, pow_succ, pow_succ]
  ring

lemma abs_perTheta_strictAnti : StrictAnti (fun i => |cf.perTheta i|) := by
  refine strictAnti_nat_of_succ_lt fun i => ?_
  have hstep := cf.abs_perTheta_step i
  have ha1 : (1 : ℝ) ≤ (cf.a (i + 1) : ℝ) := by exact_mod_cast cf.ha_pos (i + 1)
  have hpos1 := cf.abs_perTheta_pos (i + 1)
  have hpos2 := cf.abs_perTheta_pos (i + 2)
  nlinarith

/-- Exact telescoping identity for any continued fraction:
`∑_{k < T} a_{i + 2k + 1} |θ_{i + 2k + 1}| = |θ_i| - |θ_{i + 2T}| < |θ_i|`. -/
theorem perTheta_telescoping (i T : ℕ) :
    ∑ k ∈ range T, (cf.a (i + 2 * k + 1) : ℝ) * |cf.perTheta (i + 2 * k + 1)| =
      |cf.perTheta i| - |cf.perTheta (i + 2 * T)| := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep := cf.abs_perTheta_step (i + 2 * T)
      have heq2 : i + 2 * T + 2 = i + 2 * (T + 1) := by omega
      rw [heq2] at hstep
      linarith

lemma perTheta_telescoping_lt (i T : ℕ) :
    ∑ k ∈ range T, (cf.a (i + 2 * k + 1) : ℝ) * |cf.perTheta (i + 2 * k + 1)| < |cf.perTheta i| := by
  rw [cf.perTheta_telescoping i T]
  linarith [cf.abs_perTheta_pos (i + 2 * T)]

/-! ## 3. Periodic Ostrowski Admissibility, Representation, and Carry Bound -/

/-- Markov admissibility of an Ostrowski digit sequence `d : ℕ → ℕ` for `cf`. -/
def IsPerOstAdmissible (d : ℕ → ℕ) : Prop :=
  (∃ N, ∀ i ≥ N, d i = 0) ∧
  d 0 < cf.a 0 ∧
  (∀ i, d i ≤ cf.a i) ∧
  (∀ i, d (i + 1) = cf.a (i + 1) → d i = 0)

lemma perQ_sum_lt {d : ℕ → ℕ} (hd : cf.IsPerOstAdmissible d) (N : ℕ) :
    ∑ i ∈ range N, d i * cf.perQ i < cf.perQ N := by
  induction N using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [perQ]
    | 1 =>
        simp only [range_one, sum_singleton, perQ, mul_one]
        exact hd.2.1
    | k + 2 =>
        rw [Finset.sum_range_succ]
        have hdle := hd.2.2.1 (k + 1)
        by_cases htop : d (k + 1) = cf.a (k + 1)
        · have hprev : d k = 0 := hd.2.2.2 k htop
          rw [Finset.sum_range_succ, hprev, zero_mul, add_zero, htop, perQ]
          have hlt := ih k (by omega)
          omega
        · have hlt_a : d (k + 1) ≤ cf.a (k + 1) - 1 := by omega
          have hlt_prev := ih (k + 1) (by omega)
          have hmul : d (k + 1) * cf.perQ (k + 1) ≤ (cf.a (k + 1) - 1) * cf.perQ (k + 1) :=
            Nat.mul_le_mul_right _ hlt_a
          have ha_pos := cf.ha_pos (k + 1)
          have heq : (cf.a (k + 1) - 1) * cf.perQ (k + 1) + cf.perQ (k + 1) =
              cf.a (k + 1) * cf.perQ (k + 1) := by
            cases h : cf.a (k + 1) with
            | zero => omega
            | succ a' => simp [Nat.succ_mul]
          rw [perQ]; omega

/-- Uniqueness of periodic Ostrowski representations. -/
theorem perOstDigit_unique {d₁ d₂ : ℕ → ℕ}
    (h₁ : cf.IsPerOstAdmissible d₁) (h₂ : cf.IsPerOstAdmissible d₂)
    {N : ℕ} (hN₁ : ∀ i ≥ N, d₁ i = 0) (hN₂ : ∀ i ≥ N, d₂ i = 0)
    (heq : ∑ i ∈ range N, d₁ i * cf.perQ i = ∑ i ∈ range N, d₂ i * cf.perQ i) :
    d₁ = d₂ := by
  funext i
  by_contra hne
  have hex : ∃ j ∈ range N, d₁ j ≠ d₂ j := by
    by_cases hi : i < N
    · exact ⟨i, mem_range.mpr hi, hne⟩
    · exfalso; exact hne (by rw [hN₁ i (by omega), hN₂ i (by omega)])
  set S := (range N).filter (fun j => d₁ j ≠ d₂ j)
  have hSne : S.Nonempty := by
    rcases hex with ⟨j, hj, hne'⟩
    exact ⟨j, mem_filter.mpr ⟨hj, hne'⟩⟩
  set M := S.max' hSne
  have hM_mem : M ∈ S := max'_mem S hSne
  have hM_lt : M < N := mem_range.mp (mem_filter.mp hM_mem).1
  have hM_ne : d₁ M ≠ d₂ M := (mem_filter.mp hM_mem).2
  have h_above : ∀ j, M < j → j < N → d₁ j = d₂ j := by
    intro j hMj hjN; by_contra hne'
    have hle := le_max' S j (mem_filter.mpr ⟨mem_range.mpr hjN, hne'⟩)
    omega
  have hsplit : ∀ d : ℕ → ℕ,
      ∑ j ∈ range N, d j * cf.perQ j =
        (∑ j ∈ range (M + 1), d j * cf.perQ j) + ∑ j ∈ Ico (M + 1) N, d j * cf.perQ j :=
    fun d => (Finset.sum_range_add_sum_Ico _ (by omega : M + 1 ≤ N)).symm
  have htail : ∑ j ∈ Ico (M + 1) N, d₁ j * cf.perQ j = ∑ j ∈ Ico (M + 1) N, d₂ j * cf.perQ j :=
    Finset.sum_congr rfl fun j hj => by rw [h_above j (by rw [mem_Ico] at hj; omega) (mem_Ico.mp hj).2]
  rw [hsplit d₁, hsplit d₂, htail] at heq
  have hlow := add_right_cancel heq
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hlow
  have hlt1 := cf.perQ_sum_lt h₁ M
  have hlt2 := cf.perQ_sum_lt h₂ M
  rcases lt_or_gt_of_ne hM_ne with hlt | hgt
  · have : (d₁ M + 1) * cf.perQ M ≤ d₂ M * cf.perQ M := Nat.mul_le_mul_right _ hlt
    rw [add_mul, one_mul] at this; omega
  · have : (d₂ M + 1) * cf.perQ M ≤ d₁ M * cf.perQ M := Nat.mul_le_mul_right _ hgt
    rw [add_mul, one_mul] at this; omega

/-- Existence of a greedy periodic Ostrowski representation for every `n : ℕ`. -/
theorem perOstrowski_exists (n : ℕ) :
    ∃ d : ℕ → ℕ, cf.IsPerOstAdmissible d ∧ ∃ N, (∀ i ≥ N, d i = 0) ∧ ∑ i ∈ range N, d i * cf.perQ i = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨fun _ => 0, ⟨⟨0, fun _ _ => rfl⟩, cf.ha_pos 0, fun _ => Nat.zero_le _, fun _ _ => rfl⟩,
        0, fun _ _ => rfl, by simp⟩
    · have hex_gt : ∃ m, n < cf.perQ m := by
        refine ⟨n + 2, ?_⟩
        have hmono : ∀ m, m < cf.perQ (m + 1) := by
          intro m; induction m with
          | zero => simp [perQ]; exact cf.ha_pos 0
          | succ m ihm =>
            have hlt := cf.perQ_strictMono_ge_one (by omega : 1 ≤ m + 1) (Nat.lt_succ_self (m + 1))
            rw [Nat.succ_eq_add_one] at hlt; omega
        exact lt_trans (Nat.lt_succ_self n) (hmono (n + 1))
      set m_top := Nat.find hex_gt
      have hm_gt : n < cf.perQ m_top := Nat.find_spec hex_gt
      have hm_pos : 0 < m_top := by
        by_contra h0; have hm0 : m_top = 0 := by omega
        rw [hm0, perQ] at hm_gt; omega
      set k := m_top - 1
      have hk_le : cf.perQ k ≤ n := by
        have := Nat.find_min hex_gt (show k < m_top by omega); omega
      have hk1_gt : n < cf.perQ (k + 1) := by rwa [show k + 1 = m_top by omega]
      set qk := cf.perQ k
      have hqk_pos : 0 < qk := cf.perQ_pos k
      set c := n / qk
      set r := n % qk
      have hc_pos : 1 ≤ c := Nat.div_pos hk_le hqk_pos
      have hr_lt_qk : r < qk := Nat.mod_lt n hqk_pos
      have hr_lt_n : r < n := lt_of_lt_of_le hr_lt_qk hk_le
      have hdm : c * qk + r = n := by dsimp [c, r]; have := Nat.div_add_mod n qk; linarith
      obtain ⟨dr, hdr_adm, Nr, hNr_zero, hNr_sum⟩ := ih r hr_lt_n
      have hdr_ge_k : ∀ j ≥ k, dr j = 0 := by
        intro j hj; by_contra hne
        have hj_lt : j < Nr := by by_contra hge; exact hne (hNr_zero j (by omega))
        have hle : cf.perQ j ≤ ∑ i ∈ range Nr, dr i * cf.perQ i :=
          le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne))
            (Finset.single_le_sum (f := fun i => dr i * cf.perQ i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj_lt))
        rw [hNr_sum] at hle
        have hqj_ge : qk ≤ cf.perQ j := cf.perQ_mono hj
        omega
      let d : ℕ → ℕ := fun j => if j = k then c else dr j
      have hd_zero : ∀ j ≥ k + 1, d j = 0 := fun j hj => by
        dsimp [d]; simp [show j ≠ k by omega]; exact hdr_ge_k j (by omega)
      have hd_sum : ∑ i ∈ range (k + 1), d i * cf.perQ i = n := by
        rw [Finset.sum_range_succ]
        have hlow : ∑ i ∈ range k, d i * cf.perQ i = r := by
          have h1 : ∑ i ∈ range k, d i * cf.perQ i = ∑ i ∈ range k, dr i * cf.perQ i :=
            Finset.sum_congr rfl fun i hi => by dsimp [d]; simp [show i ≠ k by rw [mem_range] at hi; omega]
          rw [h1, ← hNr_sum]
          rcases le_or_gt k Nr with hle | hgt
          · rw [← Finset.sum_range_add_sum_Ico _ hle]
            have h0 : ∑ i ∈ Ico k Nr, dr i * cf.perQ i = 0 :=
              Finset.sum_eq_zero fun i hi => by rw [hdr_ge_k i (mem_Ico.mp hi).1, zero_mul]
            rw [h0, add_zero]
          · rw [← Finset.sum_range_add_sum_Ico _ hgt.le]
            have h0 : ∑ i ∈ Ico Nr k, dr i * cf.perQ i = 0 :=
              Finset.sum_eq_zero fun i hi => by rw [hNr_zero i (mem_Ico.mp hi).1, zero_mul]
            rw [h0, add_zero]
        rw [hlow]; simp [d]; linarith
      have hc_le : c ≤ cf.a k := by
        have hlt_a1 : cf.perQ (k + 1) ≤ (cf.a k + 1) * cf.perQ k := by
          cases hk_c : k with
          | zero => simp [perQ]
          | succ k' =>
            rw [perQ]
            have := cf.perQ_mono (show k' ≤ k' + 1 by omega)
            nlinarith
        have : c < cf.a k + 1 := Nat.div_lt_of_lt_mul (by nlinarith)
        omega
      have hc0 : k = 0 → c < cf.a 0 := by
        intro hk0
        have hq0 : qk = 1 := by dsimp [qk]; rw [hk0]; rfl
        rw [hk0, zero_add, perQ] at hk1_gt
        dsimp [c]; rw [hq0, Nat.div_one]; exact hk1_gt
      refine ⟨d, ⟨⟨k + 1, hd_zero⟩, ?_, ?_, ?_⟩, k + 1, hd_zero, hd_sum⟩
      · dsimp [d]; split_ifs with h0k
        · exact hc0 h0k.symm
        · exact hdr_adm.2.1
      · intro i; dsimp [d]; split_ifs with hik
        · rw [hik]; exact hc_le
        · exact hdr_adm.2.2.1 i
      · intro i hi; dsimp [d] at hi ⊢
        by_cases hik : i = k
        · rw [hik] at hi ⊢; simp only [show k + 1 ≠ k by omega, ↓reduceIte] at hi
          have := hdr_ge_k (k + 1) (by omega); have := cf.ha_pos (k + 1); omega
        · simp only [hik, ↓reduceIte]
          by_cases hi1k : i + 1 = k
          · simp only [hi1k, ↓reduceIte] at hi
            have hr_lt_qi : r < cf.perQ i := by
              have hk_eq : k = i + 1 := hi1k.symm
              have hq_rec : cf.perQ (k + 1) = cf.a k * cf.perQ k + cf.perQ i := by
                rw [hk_eq, perQ]
              dsimp [qk] at hdm; rw [hi] at hdm; omega
            by_contra hne
            have hi_lt : i < Nr := by by_contra hge; exact hne (hNr_zero i (by omega))
            have hle_r : cf.perQ i ≤ r := by
              rw [← hNr_sum]
              exact le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne))
                (Finset.single_le_sum (f := fun j => dr j * cf.perQ j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi_lt))
            omega
          · simp only [hi1k, ↓reduceIte] at hi
            exact hdr_adm.2.2.2 i hi

/-- Canonical periodic Ostrowski digits. -/
noncomputable def perOstDigit (n : ℕ) : ℕ → ℕ :=
  Classical.choose (cf.perOstrowski_exists n)

lemma perOstDigit_spec (n : ℕ) :
    cf.IsPerOstAdmissible (cf.perOstDigit n) ∧
    ∃ N, (∀ i ≥ N, cf.perOstDigit n i = 0) ∧ ∑ i ∈ range N, cf.perOstDigit n i * cf.perQ i = n :=
  Classical.choose_spec (cf.perOstrowski_exists n)

/-- Support of `perOstDigit n`. -/
noncomputable def perOstSupp (n : ℕ) : Finset ℕ :=
  (range (Classical.choose (cf.perOstDigit_spec n).2)).filter (fun i => cf.perOstDigit n i ≠ 0)

lemma mem_perOstSupp_iff {n i : ℕ} : i ∈ cf.perOstSupp n ↔ cf.perOstDigit n i ≠ 0 := by
  unfold perOstSupp; rw [mem_filter, mem_range]
  have hspec := Classical.choose_spec (cf.perOstDigit_spec n).2
  exact ⟨fun h => h.2, fun hne => ⟨by by_contra hge; exact hne (hspec.1 i (by omega)), hne⟩⟩

lemma perOstSupp_nonempty {n : ℕ} (hn : 0 < n) : (cf.perOstSupp n).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h0 : ∀ i, cf.perOstDigit n i = 0 := fun i => by
    by_contra hne; have := cf.mem_perOstSupp_iff.mpr hne; rw [hemp] at this; exact Finset.notMem_empty i this
  obtain ⟨N, _, hsum⟩ := (cf.perOstDigit_spec n).2
  have : ∑ i ∈ range N, cf.perOstDigit n i * cf.perQ i = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [h0 i, zero_mul]
  omega

lemma perOstSum_eval (n : ℕ) :
    ∑ i ∈ cf.perOstSupp n, cf.perOstDigit n i * cf.perQ i = n := by
  obtain ⟨N, hN_zero, hN_sum⟩ := (cf.perOstDigit_spec n).2
  calc ∑ i ∈ cf.perOstSupp n, cf.perOstDigit n i * cf.perQ i
      = ∑ i ∈ range N, cf.perOstDigit n i * cf.perQ i := by
        refine Finset.sum_subset ?_ fun i _ hnot => ?_
        · intro i hi; rw [cf.mem_perOstSupp_iff] at hi; rw [mem_range]
          by_contra hge; exact hi (hN_zero i (by omega))
        · rw [cf.mem_perOstSupp_iff, not_not] at hnot; rw [hnot, zero_mul]
    _ = n := hN_sum

noncomputable def perOstMinSupp (n : ℕ) (hn : 0 < n) : ℕ :=
  (cf.perOstSupp n).min' (cf.perOstSupp_nonempty hn)

noncomputable def perOstMaxSupp (n : ℕ) (hn : 0 < n) : ℕ :=
  (cf.perOstSupp n).max' (cf.perOstSupp_nonempty hn)

lemma perOstDigit_lt_minSupp {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i < cf.perOstMinSupp n hn) :
    cf.perOstDigit n i = 0 := by
  by_contra hne
  have hle := Finset.min'_le _ _ (cf.mem_perOstSupp_iff.mpr hne)
  unfold perOstMinSupp at hi; omega

lemma perOstDigit_minSupp_pos {n : ℕ} (hn : 0 < n) :
    0 < cf.perOstDigit n (cf.perOstMinSupp n hn) :=
  Nat.pos_of_ne_zero (cf.mem_perOstSupp_iff.mp (Finset.min'_mem _ (cf.perOstSupp_nonempty hn)))

lemma perQ_maxSupp_le {n : ℕ} (hn : 0 < n) : cf.perQ (cf.perOstMaxSupp n hn) ≤ n := by
  have hmem := Finset.max'_mem (cf.perOstSupp n) (cf.perOstSupp_nonempty hn)
  have hpos : 0 < cf.perOstDigit n (cf.perOstMaxSupp n hn) :=
    Nat.pos_of_ne_zero (cf.mem_perOstSupp_iff.mp hmem)
  calc cf.perQ (cf.perOstMaxSupp n hn)
      ≤ cf.perOstDigit n (cf.perOstMaxSupp n hn) * cf.perQ (cf.perOstMaxSupp n hn) :=
        Nat.le_mul_of_pos_left _ hpos
    _ ≤ ∑ i ∈ cf.perOstSupp n, cf.perOstDigit n i * cf.perQ i :=
        Finset.single_le_sum (f := fun i => cf.perOstDigit n i * cf.perQ i) (fun _ _ => Nat.zero_le _) hmem
    _ = n := cf.perOstSum_eval n

lemma lt_perQ_maxSupp_succ {n : ℕ} (hn : 0 < n) : n < cf.perQ (cf.perOstMaxSupp n hn + 1) := by
  have hsum : ∑ i ∈ cf.perOstSupp n, cf.perOstDigit n i * cf.perQ i =
      ∑ i ∈ range (cf.perOstMaxSupp n hn + 1), cf.perOstDigit n i * cf.perQ i := by
    refine Finset.sum_subset ?_ fun i _ hnot => ?_
    · intro i hi; rw [mem_range]
      have hle := Finset.le_max' (cf.perOstSupp n) i hi
      unfold perOstMaxSupp; omega
    · rw [cf.mem_perOstSupp_iff, not_not] at hnot; rw [hnot, zero_mul]
  calc n = ∑ i ∈ cf.perOstSupp n, cf.perOstDigit n i * cf.perQ i := (cf.perOstSum_eval n).symm
    _ = ∑ i ∈ range (cf.perOstMaxSupp n hn + 1), cf.perOstDigit n i * cf.perQ i := hsum
    _ < cf.perQ (cf.perOstMaxSupp n hn + 1) := cf.perQ_sum_lt (cf.perOstDigit_spec n).1 _

/-- Galois-conjugate evaluation `G(n) = ∑_{i ∈ supp(n)} d_i(n) θ_i`. -/
noncomputable def perOstGalois (n : ℕ) : ℝ :=
  ∑ i ∈ cf.perOstSupp n, (cf.perOstDigit n i : ℝ) * cf.perTheta i

lemma perOstGalois_int_shift (n : ℕ) :
    ∃ K : ℤ, (n : ℝ) * cf.alpha - cf.perOstGalois n = (K : ℝ) := by
  refine ⟨∑ i ∈ cf.perOstSupp n, (cf.perOstDigit n i : ℤ) * (cf.perP i : ℤ), ?_⟩
  unfold perOstGalois
  have hn : (n : ℝ) = ∑ i ∈ cf.perOstSupp n, (cf.perOstDigit n i : ℝ) * (cf.perQ i : ℝ) := by
    exact_mod_cast (cf.perOstSum_eval n).symm
  rw [hn, Finset.sum_mul, ← Finset.sum_sub_distrib, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold perTheta; push_cast; ring

/-- Tail upper bound: if `n` is supported on `[M, ∞)` with `1 ≤ M`, then `|G(n)| < |θ_{M - 1}|`. -/
lemma abs_perOstGalois_lt {n M : ℕ} (hM1 : 1 ≤ M) (hM : ∀ i < M, cf.perOstDigit n i = 0) :
    |cf.perOstGalois n| < |cf.perTheta (M - 1)| := by
  obtain ⟨N, hN_zero, _⟩ := (cf.perOstDigit_spec n).2
  set T := N + 1
  have hrewrite : cf.perOstGalois n =
      (-1 : ℝ) ^ M *
        ((∑ t ∈ range T, (cf.perOstDigit n (M + 2 * t) : ℝ) * |cf.perTheta (M + 2 * t)|) -
         (∑ t ∈ range T, (cf.perOstDigit n (M + 2 * t + 1) : ℝ) * |cf.perTheta (M + 2 * t + 1)|)) := by
    unfold perOstGalois
    have hsub : cf.perOstSupp n ⊆ Ico M (M + 2 * T) := by
      intro i hi; rw [cf.mem_perOstSupp_iff] at hi; rw [mem_Ico]
      exact ⟨by by_contra hlt; exact hi (hM i (by omega)), by by_contra hge; exact hi (hN_zero i (by omega))⟩
    have hsum_Ico : ∑ i ∈ cf.perOstSupp n, (cf.perOstDigit n i : ℝ) * cf.perTheta i =
        ∑ i ∈ Ico M (M + 2 * T), (cf.perOstDigit n i : ℝ) * cf.perTheta i :=
      Finset.sum_subset hsub fun i _ hnot => by rw [cf.mem_perOstSupp_iff, not_not] at hnot; simp [hnot]
    rw [hsum_Ico, Finset.sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_left]
    have hpair : ∀ (f : ℕ → ℝ) (K : ℕ), ∑ j ∈ range (2 * K), f j =
        (∑ t ∈ range K, f (2 * t)) + (∑ t ∈ range K, f (2 * t + 1)) := by
      intro f K; induction K with
      | zero => simp
      | succ K ih =>
        rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            ih, Finset.sum_range_succ, Finset.sum_range_succ]; ring
    rw [hpair]
    have hsign_eq : ∀ j : ℕ, cf.perTheta j = (-1 : ℝ) ^ j * |cf.perTheta j| := by
      intro j
      have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
        rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
      rw [cf.abs_perTheta_eq j, ← mul_assoc, hsq, one_mul]
    have heven : ∑ t ∈ range T, (cf.perOstDigit n (M + 2 * t) : ℝ) * cf.perTheta (M + 2 * t) =
        (-1 : ℝ) ^ M * ∑ t ∈ range T, (cf.perOstDigit n (M + 2 * t) : ℝ) * |cf.perTheta (M + 2 * t)| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [hsign_eq, pow_add, pow_mul]; norm_num; ring
    have hodd : ∑ t ∈ range T, (cf.perOstDigit n (M + (2 * t + 1)) : ℝ) * cf.perTheta (M + (2 * t + 1)) =
        -((-1 : ℝ) ^ M * ∑ t ∈ range T, (cf.perOstDigit n (M + 2 * t + 1) : ℝ) * |cf.perTheta (M + 2 * t + 1)|) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [hsign_eq, show M + (2 * t + 1) = M + 2 * t + 1 by omega, pow_add, pow_add, pow_mul]; norm_num; ring
    rw [heven, hodd]; ring
  rw [hrewrite, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  set E := ∑ t ∈ range T, (cf.perOstDigit n (M + 2 * t) : ℝ) * |cf.perTheta (M + 2 * t)|
  set O := ∑ t ∈ range T, (cf.perOstDigit n (M + 2 * t + 1) : ℝ) * |cf.perTheta (M + 2 * t + 1)|
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hO_nn : 0 ≤ O := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hadm := (cf.perOstDigit_spec n).1.2.2.1
  have hE_lt : E < |cf.perTheta (M - 1)| := by
    calc E ≤ ∑ t ∈ range T, (cf.a (M - 1 + 2 * t + 1) : ℝ) * |cf.perTheta (M - 1 + 2 * t + 1)| := by
            refine Finset.sum_le_sum fun t _ => ?_
            have heq : M - 1 + 2 * t + 1 = M + 2 * t := by omega
            rw [heq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hadm _) (abs_nonneg _)
      _ < |cf.perTheta (M - 1)| := cf.perTheta_telescoping_lt (M - 1) T
  have hO_lt : O < |cf.perTheta (M - 1)| := by
    calc O ≤ ∑ t ∈ range T, (cf.a (M + 2 * t + 1) : ℝ) * |cf.perTheta (M + 2 * t + 1)| :=
            Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hadm _) (abs_nonneg _)
      _ < |cf.perTheta M| := cf.perTheta_telescoping_lt M T
      _ < |cf.perTheta (M - 1)| := cf.abs_perTheta_strictAnti (by omega)
  rw [abs_lt]; constructor <;> linarith

/-- Exact sign and two-sided distance bounds on `G(n)` for `n > 0`:
setting `m₀ = perOstMinSupp n`, we have `|θ_{m₀ + 1}| < (-1)^{m₀} G(n) < 1 - |θ_{m₀ + 1}|`. -/
lemma perOstGalois_dist_bounds {n : ℕ} (hn : 0 < n) :
    let m₀ := cf.perOstMinSupp n hn
    |cf.perTheta (m₀ + 1)| < (-1 : ℝ) ^ m₀ * cf.perOstGalois n ∧
    (-1 : ℝ) ^ m₀ * cf.perOstGalois n < 1 - |cf.perTheta (m₀ + 1)| := by
  intro m₀
  obtain ⟨N, hN_zero, _⟩ := (cf.perOstDigit_spec n).2
  set T := N + 1
  have hM : ∀ i < m₀, cf.perOstDigit n i = 0 := fun i hi => cf.perOstDigit_lt_minSupp hn hi
  have hrewrite : (-1 : ℝ) ^ m₀ * cf.perOstGalois n =
      (∑ t ∈ range T, (cf.perOstDigit n (m₀ + 2 * t) : ℝ) * |cf.perTheta (m₀ + 2 * t)|) -
      (∑ t ∈ range T, (cf.perOstDigit n (m₀ + 2 * t + 1) : ℝ) * |cf.perTheta (m₀ + 2 * t + 1)|) := by
    unfold perOstGalois
    have hsub : cf.perOstSupp n ⊆ Ico m₀ (m₀ + 2 * T) := by
      intro i hi; rw [cf.mem_perOstSupp_iff] at hi; rw [mem_Ico]
      exact ⟨by by_contra hlt; exact hi (hM i (by omega)), by by_contra hge; exact hi (hN_zero i (by omega))⟩
    have hsum_Ico : ∑ i ∈ cf.perOstSupp n, (cf.perOstDigit n i : ℝ) * cf.perTheta i =
        ∑ i ∈ Ico m₀ (m₀ + 2 * T), (cf.perOstDigit n i : ℝ) * cf.perTheta i :=
      Finset.sum_subset hsub fun i _ hnot => by rw [cf.mem_perOstSupp_iff, not_not] at hnot; simp [hnot]
    rw [hsum_Ico, Finset.sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_left]
    have hpair : ∀ (f : ℕ → ℝ) (K : ℕ), ∑ j ∈ range (2 * K), f j =
        (∑ t ∈ range K, f (2 * t)) + (∑ t ∈ range K, f (2 * t + 1)) := by
      intro f K; induction K with
      | zero => simp
      | succ K ih =>
        rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            ih, Finset.sum_range_succ, Finset.sum_range_succ]; ring
    rw [hpair]
    have hsign_eq : ∀ j : ℕ, cf.perTheta j = (-1 : ℝ) ^ j * |cf.perTheta j| := by
      intro j
      have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
        rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
      rw [cf.abs_perTheta_eq j, ← mul_assoc, hsq, one_mul]
    have hsq1 : (-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ m₀ = 1 := by
      rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
    have heven : (-1 : ℝ) ^ m₀ * ∑ t ∈ range T, (cf.perOstDigit n (m₀ + 2 * t) : ℝ) * cf.perTheta (m₀ + 2 * t) =
        ∑ t ∈ range T, (cf.perOstDigit n (m₀ + 2 * t) : ℝ) * |cf.perTheta (m₀ + 2 * t)| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [hsign_eq, pow_add, pow_mul]; norm_num
      linear_combination ((cf.perOstDigit n (m₀ + 2 * t) : ℝ) * |cf.perTheta (m₀ + 2 * t)|) * hsq1
    have hodd : (-1 : ℝ) ^ m₀ * ∑ t ∈ range T, (cf.perOstDigit n (m₀ + (2 * t + 1)) : ℝ) * cf.perTheta (m₀ + (2 * t + 1)) =
        -(∑ t ∈ range T, (cf.perOstDigit n (m₀ + 2 * t + 1) : ℝ) * |cf.perTheta (m₀ + 2 * t + 1)|) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [hsign_eq, show m₀ + (2 * t + 1) = m₀ + 2 * t + 1 by omega, pow_add, pow_add, pow_one, pow_mul]
      have hneg1 : ((-1 : ℝ) ^ 2) ^ t = 1 := by norm_num
      rw [hneg1, mul_one]
      linear_combination -((cf.perOstDigit n (m₀ + 2 * t + 1) : ℝ) * |cf.perTheta (m₀ + 2 * t + 1)|) * hsq1
    rw [mul_add, heven, hodd]; ring
  rw [hrewrite]
  set E := ∑ t ∈ range T, (cf.perOstDigit n (m₀ + 2 * t) : ℝ) * |cf.perTheta (m₀ + 2 * t)|
  set O := ∑ t ∈ range T, (cf.perOstDigit n (m₀ + 2 * t + 1) : ℝ) * |cf.perTheta (m₀ + 2 * t + 1)|
  have hT_pos : 0 < T := Nat.succ_pos N
  have hadm := (cf.perOstDigit_spec n).1
  have hd0_pos : 1 ≤ cf.perOstDigit n m₀ := cf.perOstDigit_minSupp_pos hn
  have hd1_le : cf.perOstDigit n (m₀ + 1) ≤ cf.a (m₀ + 1) - 1 := by
    have hle := hadm.2.2.1 (m₀ + 1)
    by_contra hgt
    have heq : cf.perOstDigit n (m₀ + 1) = cf.a (m₀ + 1) := by omega
    have := hadm.2.2.2 m₀ heq; omega
  have hE_ge : |cf.perTheta m₀| ≤ E := by
    have h0 : (cf.perOstDigit n m₀ : ℝ) * |cf.perTheta m₀| ≤ E := by
      have h := Finset.single_le_sum
        (f := fun t => (cf.perOstDigit n (m₀ + 2 * t) : ℝ) * |cf.perTheta (m₀ + 2 * t)|)
        (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (mem_range.mpr hT_pos)
      simpa [E] using h
    calc |cf.perTheta m₀| = 1 * |cf.perTheta m₀| := (one_mul _).symm
      _ ≤ (cf.perOstDigit n m₀ : ℝ) * |cf.perTheta m₀| :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hd0_pos) (abs_nonneg _)
      _ ≤ E := h0
  have hO_lt : O < |cf.perTheta m₀| - |cf.perTheta (m₀ + 1)| := by
    have hT_eq : T = (T - 1) + 1 := by omega
    have hO_split : O = (cf.perOstDigit n (m₀ + 1) : ℝ) * |cf.perTheta (m₀ + 1)| +
        ∑ t ∈ range (T - 1), (cf.perOstDigit n (m₀ + 2 * (t + 1) + 1) : ℝ) * |cf.perTheta (m₀ + 2 * (t + 1) + 1)| := by
      conv_lhs => dsimp [O]; rw [hT_eq, Finset.sum_range_succ']
      simp only [mul_zero, add_zero]; rw [add_comm]
    have htail_lt : ∑ t ∈ range (T - 1), (cf.perOstDigit n (m₀ + 2 * (t + 1) + 1) : ℝ) * |cf.perTheta (m₀ + 2 * (t + 1) + 1)| <
        |cf.perTheta (m₀ + 2)| := by
      calc _ ≤ ∑ t ∈ range (T - 1), (cf.a (m₀ + 2 + 2 * t + 1) : ℝ) * |cf.perTheta (m₀ + 2 + 2 * t + 1)| := by
              refine Finset.sum_le_sum fun t _ => ?_
              have heq : m₀ + 2 + 2 * t + 1 = m₀ + 2 * (t + 1) + 1 := by omega
              rw [heq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hadm.2.2.1 _) (abs_nonneg _)
        _ < |cf.perTheta (m₀ + 2)| := cf.perTheta_telescoping_lt (m₀ + 2) (T - 1)
    have hfirst_le : (cf.perOstDigit n (m₀ + 1) : ℝ) * |cf.perTheta (m₀ + 1)| ≤
        ((cf.a (m₀ + 1) : ℝ) - 1) * |cf.perTheta (m₀ + 1)| := by
      have h1 : (cf.perOstDigit n (m₀ + 1) : ℝ) ≤ ((cf.a (m₀ + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hd1_le
      rw [Nat.cast_sub (cf.ha_pos (m₀ + 1)), Nat.cast_one] at h1
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hstep := cf.abs_perTheta_step m₀
    linarith
  have hO_nn : 0 ≤ O := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hE_lt : E < 1 - |cf.perTheta (m₀ + 1)| := by
    by_cases hm0 : m₀ = 0
    · rw [hm0]
      have hT_eq : T = (T - 1) + 1 := by omega
      have hE_split : E = (cf.perOstDigit n 0 : ℝ) * |cf.perTheta 0| +
          ∑ t ∈ range (T - 1), (cf.perOstDigit n (2 * (t + 1)) : ℝ) * |cf.perTheta (2 * (t + 1))| := by
        conv_lhs => dsimp [E]; rw [hm0, hT_eq, Finset.sum_range_succ']
        simp only [zero_add, mul_zero]; rw [add_comm]
      have htail_lt : ∑ t ∈ range (T - 1), (cf.perOstDigit n (2 * (t + 1)) : ℝ) * |cf.perTheta (2 * (t + 1))| <
          |cf.perTheta 1| := by
        calc _ ≤ ∑ t ∈ range (T - 1), (cf.a (1 + 2 * t + 1) : ℝ) * |cf.perTheta (1 + 2 * t + 1)| := by
                refine Finset.sum_le_sum fun t _ => ?_
                have heq : 1 + 2 * t + 1 = 2 * (t + 1) := by omega
                rw [heq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hadm.2.2.1 _) (abs_nonneg _)
          _ < |cf.perTheta 1| := cf.perTheta_telescoping_lt 1 (T - 1)
      have hd0_le : cf.perOstDigit n 0 ≤ cf.a 0 - 1 := by have := hadm.2.1; omega
      have hfirst_le : (cf.perOstDigit n 0 : ℝ) * |cf.perTheta 0| ≤ ((cf.a 0 : ℝ) - 1) * |cf.perTheta 0| := by
        have h1 : (cf.perOstDigit n 0 : ℝ) ≤ ((cf.a 0 - 1 : ℕ) : ℝ) := by exact_mod_cast hd0_le
        rw [Nat.cast_sub (cf.ha_pos 0), Nat.cast_one] at h1
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      have hsum1 : (cf.a 0 : ℝ) * |cf.perTheta 0| + |cf.perTheta 1| = 1 := by
        rw [cf.abs_perTheta_eq 0, cf.abs_perTheta_eq 1]
        simp [perTheta, perQ, perP]
      have hmono01 : |cf.perTheta 1| < |cf.perTheta 0| := cf.abs_perTheta_strictAnti (by omega)
      linarith
    · have hm0_ge1 : 1 ≤ m₀ := by omega
      have hE_ub : E < |cf.perTheta (m₀ - 1)| := by
        calc E ≤ ∑ t ∈ range T, (cf.a (m₀ - 1 + 2 * t + 1) : ℝ) * |cf.perTheta (m₀ - 1 + 2 * t + 1)| := by
                refine Finset.sum_le_sum fun t _ => ?_
                have heq : m₀ - 1 + 2 * t + 1 = m₀ + 2 * t := by omega
                rw [heq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hadm.2.2.1 _) (abs_nonneg _)
          _ < |cf.perTheta (m₀ - 1)| := cf.perTheta_telescoping_lt (m₀ - 1) T
      have hsum1 : |cf.perTheta (m₀ - 1)| + |cf.perTheta (m₀ + 1)| ≤ 1 := by
        have h0_le : |cf.perTheta (m₀ - 1)| ≤ |cf.perTheta 0| := cf.abs_perTheta_strictAnti.antitone (Nat.zero_le _)
        have h1_le : |cf.perTheta (m₀ + 1)| ≤ |cf.perTheta 1| := cf.abs_perTheta_strictAnti.antitone (by omega)
        have hsum01 : (cf.a 0 : ℝ) * |cf.perTheta 0| + |cf.perTheta 1| = 1 := by
          rw [cf.abs_perTheta_eq 0, cf.abs_perTheta_eq 1]; simp [perTheta, perQ, perP]
        have ha0 : (1 : ℝ) ≤ (cf.a 0 : ℝ) := by exact_mod_cast cf.ha_pos 0
        have hpos0 := cf.abs_perTheta_pos 0
        nlinarith
      linarith
  exact ⟨by linarith, by linarith⟩

/-- **Periodic Galois-Conjugate Carry Bound** (exact period-`p` generalization of `lem:ostrowski_spans`(a)):
Any sum `S = ∑_{s < K} n_s > 0` of `K ≥ 1` integers supported on `[M, ∞)` (with `1 ≤ M`) satisfies:
1. `|θ_{m₀ + 1}| < K * |θ_{M - 1}|`, and
2. `(M : ℤ) - (m₀ : ℤ) ≤ p * ⌊log K / log λ_+⌋ + 2 * p + 2`. -/
theorem lem_periodic_carry_bound {K M : ℕ} (hK : 1 ≤ K) (hM1 : 1 ≤ M) (ns : ℕ → ℕ)
    (hsupp : ∀ s < K, ∀ i < M, cf.perOstDigit (ns s) i = 0)
    (hS : 0 < ∑ s ∈ range K, ns s) :
    let S := ∑ s ∈ range K, ns s
    let m₀ := cf.perOstMinSupp S hS
    |cf.perTheta (m₀ + 1)| < (K : ℝ) * |cf.perTheta (M - 1)| ∧
    ((M : ℤ) - (m₀ : ℤ)) ≤ (cf.p : ℤ) * ⌊Real.log (K : ℝ) / Real.log cf.lamPlus⌋ + 2 * (cf.p : ℤ) + 2 := by
  intro S m₀
  obtain ⟨KS, hKS⟩ := cf.perOstGalois_int_shift S
  have hKs : ∃ Ks : ℕ → ℤ, ∀ s, (ns s : ℝ) * cf.alpha - cf.perOstGalois (ns s) = (Ks s : ℝ) :=
    ⟨fun s => Classical.choose (cf.perOstGalois_int_shift (ns s)),
     fun s => Classical.choose_spec (cf.perOstGalois_int_shift (ns s))⟩
  obtain ⟨Ks, hKs⟩ := hKs
  set D_int : ℤ := (∑ s ∈ range K, Ks s) - KS
  have hdiff_int : cf.perOstGalois S - ∑ s ∈ range K, cf.perOstGalois (ns s) = (D_int : ℝ) := by
    have hS_real : (S : ℝ) * cf.alpha = ∑ s ∈ range K, (ns s : ℝ) * cf.alpha := by
      dsimp [S]; push_cast; rw [Finset.sum_mul]
    have hsum_Ks : ∑ s ∈ range K, ((ns s : ℝ) * cf.alpha - cf.perOstGalois (ns s)) = ∑ s ∈ range K, (Ks s : ℝ) :=
      Finset.sum_congr rfl fun s _ => hKs s
    rw [Finset.sum_sub_distrib] at hsum_Ks
    dsimp [D_int]; push_cast; linarith
  obtain ⟨hlb, hub⟩ := cf.perOstGalois_dist_bounds hS
  have habs_G : |cf.perOstGalois S| = (-1 : ℝ) ^ m₀ * cf.perOstGalois S := by
    have h1 : |(-1 : ℝ) ^ m₀ * cf.perOstGalois S| = |cf.perOstGalois S| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← h1, abs_of_pos (lt_trans (cf.abs_perTheta_pos _) hlb)]
  have hdist_ge : |cf.perTheta (m₀ + 1)| < |cf.perOstGalois S - (D_int : ℝ)| := by
    rcases eq_or_ne D_int 0 with h0 | hne
    · rw [h0, Int.cast_zero, sub_zero, habs_G]; exact hlb
    · have hge1 : (1 : ℝ) ≤ |(D_int : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have htri : |(D_int : ℝ)| - |cf.perOstGalois S| ≤ |cf.perOstGalois S - (D_int : ℝ)| := by
        have := abs_sub_abs_le_abs_sub (D_int : ℝ) (cf.perOstGalois S)
        rwa [abs_sub_comm] at this
      linarith
  have hdist_lt : |cf.perOstGalois S - (D_int : ℝ)| < (K : ℝ) * |cf.perTheta (M - 1)| := by
    rw [show cf.perOstGalois S - (D_int : ℝ) = ∑ s ∈ range K, cf.perOstGalois (ns s) by linarith]
    calc |∑ s ∈ range K, cf.perOstGalois (ns s)|
        ≤ ∑ s ∈ range K, |cf.perOstGalois (ns s)| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _s ∈ range K, |cf.perTheta (M - 1)| :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
            (fun s hs => cf.abs_perOstGalois_lt hM1 (hsupp s (mem_range.mp hs)))
      _ = (K : ℝ) * |cf.perTheta (M - 1)| := by simp
  have htheta_lt : |cf.perTheta (m₀ + 1)| < (K : ℝ) * |cf.perTheta (M - 1)| := lt_trans hdist_ge hdist_lt
  refine ⟨htheta_lt, ?_⟩
  by_cases hle : M ≤ m₀ + 2 * cf.p + 2
  · have hlog_nn : 0 ≤ ⌊Real.log (K : ℝ) / Real.log cf.lamPlus⌋ :=
      Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg (by exact_mod_cast hK)) (Real.log_pos cf.lamPlus_gt_one).le)
    have hmul_nn : 0 ≤ (cf.p : ℤ) * ⌊Real.log (K : ℝ) / Real.log cf.lamPlus⌋ := by positivity
    omega
  · set q := (M - 1 - (m₀ + 1)) / cf.p
    have hqp_le : m₀ + 1 + q * cf.p ≤ M - 1 := by
      have h1 : q * cf.p ≤ M - 1 - (m₀ + 1) := Nat.div_mul_le_self (M - 1 - (m₀ + 1)) cf.p
      omega
    have htheta_ratio : |cf.perTheta (M - 1)| ≤ cf.lamPlus ^ (-(q : ℤ)) * |cf.perTheta (m₀ + 1)| := by
      have h1 : |cf.perTheta (M - 1)| ≤ |cf.perTheta (m₀ + 1 + q * cf.p)| :=
        cf.abs_perTheta_strictAnti.antitone hqp_le
      rw [cf.eq_periodic_galois_id_iter (m₀ + 1) q, abs_mul, abs_pow, cf.abs_lamMinus,
          inv_pow, ← zpow_natCast, ← _root_.zpow_neg] at h1
      exact h1
    have hpow_lt : cf.lamPlus ^ q < (K : ℝ) := by
      have hpos_m := cf.abs_perTheta_pos (m₀ + 1)
      have h1 : |cf.perTheta (m₀ + 1)| < (K : ℝ) * (cf.lamPlus ^ (-(q : ℤ)) * |cf.perTheta (m₀ + 1)|) :=
        lt_of_lt_of_le htheta_lt (mul_le_mul_of_nonneg_left htheta_ratio (Nat.cast_nonneg K))
      have h2 : 1 < (K : ℝ) * (cf.lamPlus ^ q)⁻¹ := by
        rw [_root_.zpow_neg, zpow_natCast] at h1
        have h3 : 1 * |cf.perTheta (m₀ + 1)| < ((K : ℝ) * (cf.lamPlus ^ q)⁻¹) * |cf.perTheta (m₀ + 1)| := by
          linarith
        exact lt_of_mul_lt_mul_right h3 hpos_m.le
      have h3 := mul_lt_mul_of_pos_right h2 (pow_pos cf.lamPlus_pos q)
      rw [one_mul, mul_assoc, inv_mul_cancel₀ (pow_pos cf.lamPlus_pos q).ne', mul_one] at h3
      exact h3
    have hlog_lt : (q : ℝ) < Real.log (K : ℝ) / Real.log cf.lamPlus := by
      rw [lt_div_iff₀ (Real.log_pos cf.lamPlus_gt_one)]
      have h := Real.log_lt_log (pow_pos cf.lamPlus_pos q) hpow_lt
      rwa [Real.log_pow] at h
    have hq_le_fl : (q : ℤ) ≤ ⌊Real.log (K : ℝ) / Real.log cf.lamPlus⌋ :=
      Int.le_floor.mpr hlog_lt.le
    have hdiv_rem : M - 1 - (m₀ + 1) < (q + 1) * cf.p := by
      have hp_pos : 0 < cf.p := cf.hp
      have hdm : q * cf.p + (M - 1 - (m₀ + 1)) % cf.p = M - 1 - (m₀ + 1) := by
        dsimp [q]; rw [mul_comm]; exact Nat.div_add_mod _ _
      have hmod := Nat.mod_lt (M - 1 - (m₀ + 1)) hp_pos
      rw [add_mul, one_mul]; omega
    have hmul_le : (q : ℤ) * (cf.p : ℤ) ≤ (cf.p : ℤ) * ⌊Real.log (K : ℝ) / Real.log cf.lamPlus⌋ := by
      rw [mul_comm (q : ℤ)]
      exact mul_le_mul_of_nonneg_left hq_le_fl (Nat.cast_nonneg cf.p)
    have hdiv_z : ((M : ℤ) - 1 - ((m₀ : ℤ) + 1)) < ((q : ℤ) + 1) * (cf.p : ℤ) := by
      have hge : m₀ + 1 ≤ M - 1 := by omega
      have h1 : ((M - 1 - (m₀ + 1) : ℕ) : ℤ) < (((q + 1) * cf.p : ℕ) : ℤ) := by exact_mod_cast hdiv_rem
      rw [Nat.cast_sub hge, Nat.cast_sub hM1, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
      exact h1
    linarith

/-! ## 4. Exact Periodic Monotone-Span Theorem and Period-`p` Counterexample -/

/-- Exact real lift `G(m * q_r) = m * θ_r` when `m * |θ_r| < 1/2` and `|G(m * q_r)| < 1/2`. -/
lemma perOstGalois_mul_perQ_lift {m r : ℕ}
    (hG : |cf.perOstGalois (m * cf.perQ r)| < 1 / 2)
    (hM : (m : ℝ) * |cf.perTheta r| < 1 / 2) :
    cf.perOstGalois (m * cf.perQ r) = (m : ℝ) * cf.perTheta r := by
  obtain ⟨K1, hK1⟩ := cf.perOstGalois_int_shift (m * cf.perQ r)
  have hK2 : ((m * cf.perQ r : ℕ) : ℝ) * cf.alpha - (m : ℝ) * cf.perTheta r = ((m * cf.perP r : ℕ) : ℝ) := by
    unfold perTheta; push_cast; ring
  have hdiff : cf.perOstGalois (m * cf.perQ r) - (m : ℝ) * cf.perTheta r =
      (((m * cf.perP r : ℤ) - K1 : ℤ) : ℝ) := by
    push_cast at hK1 hK2 ⊢; linarith
  have habs : |(((m * cf.perP r : ℤ) - K1 : ℤ) : ℝ)| < 1 := by
    rw [← hdiff]
    have hm_abs : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg (Nat.cast_nonneg m)
    calc |cf.perOstGalois (m * cf.perQ r) - (m : ℝ) * cf.perTheta r|
        ≤ |cf.perOstGalois (m * cf.perQ r)| + |(m : ℝ) * cf.perTheta r| := abs_sub _ _
      _ = |cf.perOstGalois (m * cf.perQ r)| + (m : ℝ) * |cf.perTheta r| := by
          rw [abs_mul (m : ℝ), hm_abs]
      _ < 1 := by linarith
  have habs_z : |(m * cf.perP r : ℤ) - K1| < 1 := by exact_mod_cast habs
  have hzero : (m * cf.perP r : ℤ) - K1 = 0 := by have := abs_lt.mp habs_z; omega
  rw [hzero, Int.cast_zero] at hdiff; linarith

/-- **Exact Periodic Monotone-Span Theorem** (period-`p` version of `lem:ostrowski_spans`(b)):
For any purely periodic continued fraction of period `p ≥ 1`:
1. **Upper-span monotonicity** holds unconditionally for every `r ≥ 1` and `1 ≤ m₁ ≤ m₂`:
   `perOstMaxSupp (m₁ * q_r) ≤ perOstMaxSupp (m₂ * q_r)`.
2. **Exact lower-span interval characterization & parity**: whenever `m ≥ 1`, `m * |θ_r| < 1/2`,
   and `m₀ := perOstMinSupp (m * q_r)` satisfies `1 ≤ m₀` and `|θ_{m₀ - 1}| ≤ 1/2`:
   - `Even ((r : ℤ) - (m₀ : ℤ))`, and
   - `|θ_{m₀ + 1}| < m * |θ_r| < |θ_{m₀ - 1}|`.
3. **Lower-span monotonicity in `m` for fixed `r`**: if `1 ≤ m₁ ≤ m₂` both satisfy the
   condition in (2), then `r - perOstMinSupp (m₁ * q_r) ≤ r - perOstMinSupp (m₂ * q_r)`.
4. **Exact period-`p` invariance of `L(m, r)`**: if both `(m, r)` and `(m, r + k * p)` satisfy
   the condition in (2), then
   `(r + k * p : ℤ) - perOstMinSupp (m * q_{r + k * p}) = (r : ℤ) - perOstMinSupp (m * q_r)`. -/
theorem lem_periodic_monotone_spans :
    (∀ {r m₁ m₂ : ℕ} (_hr : 1 ≤ r) (hm₁ : 1 ≤ m₁) (hm12 : m₁ ≤ m₂),
      cf.perOstMaxSupp (m₁ * cf.perQ r) (Nat.mul_pos hm₁ (cf.perQ_pos r)) ≤
      cf.perOstMaxSupp (m₂ * cf.perQ r) (Nat.mul_pos (le_trans hm₁ hm12) (cf.perQ_pos r))) ∧
    (∀ {r m : ℕ} (hm : 1 ≤ m),
      let hpos := Nat.mul_pos hm (cf.perQ_pos r)
      let m₀ := cf.perOstMinSupp (m * cf.perQ r) hpos
      (m : ℝ) * |cf.perTheta r| < 1 / 2 → 1 ≤ m₀ → |cf.perTheta (m₀ - 1)| ≤ 1 / 2 →
      Even ((r : ℤ) - (m₀ : ℤ)) ∧
      |cf.perTheta (m₀ + 1)| < (m : ℝ) * |cf.perTheta r| ∧
      (m : ℝ) * |cf.perTheta r| < |cf.perTheta (m₀ - 1)|) ∧
    (∀ {r m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm12 : m₁ ≤ m₂),
      let hpos₁ := Nat.mul_pos hm₁ (cf.perQ_pos r)
      let hpos₂ := Nat.mul_pos (le_trans hm₁ hm12) (cf.perQ_pos r)
      let m₀₁ := cf.perOstMinSupp (m₁ * cf.perQ r) hpos₁
      let m₀₂ := cf.perOstMinSupp (m₂ * cf.perQ r) hpos₂
      (m₂ : ℝ) * |cf.perTheta r| < 1 / 2 → 1 ≤ m₀₁ → 1 ≤ m₀₂ →
      |cf.perTheta (m₀₁ - 1)| ≤ 1 / 2 → |cf.perTheta (m₀₂ - 1)| ≤ 1 / 2 →
      m₀₂ ≤ m₀₁) ∧
    (∀ {r k m : ℕ} (hm : 1 ≤ m),
      let hpos₁ := Nat.mul_pos hm (cf.perQ_pos r)
      let hpos₂ := Nat.mul_pos hm (cf.perQ_pos (r + k * cf.p))
      let m₀₁ := cf.perOstMinSupp (m * cf.perQ r) hpos₁
      let m₀₂ := cf.perOstMinSupp (m * cf.perQ (r + k * cf.p)) hpos₂
      (m : ℝ) * |cf.perTheta r| < 1 / 2 → 1 ≤ m₀₁ → 1 ≤ m₀₂ →
      |cf.perTheta (m₀₁ - 1)| ≤ 1 / 2 → |cf.perTheta (m₀₂ - 1)| ≤ 1 / 2 →
      (r + k * cf.p : ℤ) - (m₀₂ : ℤ) = (r : ℤ) - (m₀₁ : ℤ)) := by
  have hpart1 : ∀ {r m₁ m₂ : ℕ} (_hr : 1 ≤ r) (hm₁ : 1 ≤ m₁) (hm12 : m₁ ≤ m₂),
      cf.perOstMaxSupp (m₁ * cf.perQ r) (Nat.mul_pos hm₁ (cf.perQ_pos r)) ≤
      cf.perOstMaxSupp (m₂ * cf.perQ r) (Nat.mul_pos (le_trans hm₁ hm12) (cf.perQ_pos r)) := by
    intro r m₁ m₂ _hr hm₁ hm12
    by_contra hgt
    push Not at hgt
    have hpos₁ := Nat.mul_pos hm₁ (cf.perQ_pos r)
    have hpos₂ := Nat.mul_pos (le_trans hm₁ hm12) (cf.perQ_pos r)
    have h1 := cf.perQ_maxSupp_le hpos₁
    have h2 := cf.lt_perQ_maxSupp_succ hpos₂
    have hq_le : cf.perQ (cf.perOstMaxSupp (m₂ * cf.perQ r) hpos₂ + 1) ≤
        cf.perQ (cf.perOstMaxSupp (m₁ * cf.perQ r) hpos₁) := cf.perQ_mono (by omega)
    have hm_le : m₁ * cf.perQ r ≤ m₂ * cf.perQ r := Nat.mul_le_mul_right _ hm12
    omega
  have hpart2 : ∀ {r m : ℕ} (hm : 1 ≤ m),
      let hpos := Nat.mul_pos hm (cf.perQ_pos r)
      let m₀ := cf.perOstMinSupp (m * cf.perQ r) hpos
      (m : ℝ) * |cf.perTheta r| < 1 / 2 → 1 ≤ m₀ → |cf.perTheta (m₀ - 1)| ≤ 1 / 2 →
      Even ((r : ℤ) - (m₀ : ℤ)) ∧
      |cf.perTheta (m₀ + 1)| < (m : ℝ) * |cf.perTheta r| ∧
      (m : ℝ) * |cf.perTheta r| < |cf.perTheta (m₀ - 1)| := by
    intro r m hm hpos m₀ hM hm₀1 hth_half
    have hG_ub : |cf.perOstGalois (m * cf.perQ r)| < |cf.perTheta (m₀ - 1)| :=
      cf.abs_perOstGalois_lt hm₀1 (fun i hi => cf.perOstDigit_lt_minSupp hpos hi)
    have hlift : cf.perOstGalois (m * cf.perQ r) = (m : ℝ) * cf.perTheta r :=
      cf.perOstGalois_mul_perQ_lift (lt_of_lt_of_le hG_ub hth_half) hM
    have hdist := (cf.perOstGalois_dist_bounds hpos).1
    rw [hlift] at hdist hG_ub
    have hsign_r := cf.perTheta_sign r
    have hprod_pos : 0 < (-1 : ℝ) ^ (m₀ + r) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have h1 : 0 < (-1 : ℝ) ^ m₀ * ((m : ℝ) * cf.perTheta r) :=
        lt_trans (cf.abs_perTheta_pos _) hdist
      have h2 : (-1 : ℝ) ^ m₀ * ((m : ℝ) * cf.perTheta r) =
          (-1 : ℝ) ^ (m₀ + r) * ((m : ℝ) * |cf.perTheta r|) := by
        rw [cf.abs_perTheta_eq r, pow_add]
        have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
          rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
        calc (-1 : ℝ) ^ m₀ * ((m : ℝ) * cf.perTheta r)
            = (-1 : ℝ) ^ m₀ * (((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) * ((m : ℝ) * cf.perTheta r)) := by rw [hsq, one_mul]
          _ = (-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ r * ((m : ℝ) * ((-1 : ℝ) ^ r * cf.perTheta r)) := by ring
      rw [h2] at h1
      exact pos_of_mul_pos_left h1 (mul_nonneg hm_pos.le (abs_nonneg _))
    have hev_nat : Even (m₀ + r) := by
      rcases Nat.even_or_odd (m₀ + r) with he | ⟨t, ht⟩
      · exact he
      · rw [ht, pow_add, pow_mul] at hprod_pos; norm_num at hprod_pos
    have hev : Even ((r : ℤ) - (m₀ : ℤ)) := by
      rcases hev_nat with ⟨t, ht⟩
      exact ⟨(t : ℤ) - (m₀ : ℤ), by omega⟩
    have habs_eq : |cf.perTheta (m₀ + 1)| < (m : ℝ) * |cf.perTheta r| := by
      have h1 : |(-1 : ℝ) ^ m₀ * ((m : ℝ) * cf.perTheta r)| = (m : ℝ) * |cf.perTheta r| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      rw [← h1, abs_of_pos (lt_trans (cf.abs_perTheta_pos _) hdist)]; exact hdist
    have hub_eq : (m : ℝ) * |cf.perTheta r| < |cf.perTheta (m₀ - 1)| := by
      rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hG_ub
    exact ⟨hev, habs_eq, hub_eq⟩
  have hpart3 : ∀ {r m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm12 : m₁ ≤ m₂),
      let hpos₁ := Nat.mul_pos hm₁ (cf.perQ_pos r)
      let hpos₂ := Nat.mul_pos (le_trans hm₁ hm12) (cf.perQ_pos r)
      let m₀₁ := cf.perOstMinSupp (m₁ * cf.perQ r) hpos₁
      let m₀₂ := cf.perOstMinSupp (m₂ * cf.perQ r) hpos₂
      (m₂ : ℝ) * |cf.perTheta r| < 1 / 2 → 1 ≤ m₀₁ → 1 ≤ m₀₂ →
      |cf.perTheta (m₀₁ - 1)| ≤ 1 / 2 → |cf.perTheta (m₀₂ - 1)| ≤ 1 / 2 →
      m₀₂ ≤ m₀₁ := by
    intro r m₁ m₂ hm₁ hm12 hpos₁ hpos₂ m₀₁ m₀₂ hM2 h1 h2 hth1 hth2
    have hM1 : (m₁ : ℝ) * |cf.perTheta r| < 1 / 2 := by
      have hle : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm12
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (abs_nonneg _)) hM2
    obtain ⟨hev1, hlb1, _hub1⟩ := hpart2 hm₁ hM1 h1 hth1
    obtain ⟨hev2, _hlb2, hub2⟩ := hpart2 (le_trans hm₁ hm12) hM2 h2 hth2
    by_contra hgt
    push Not at hgt
    have hstep2 : m₀₁ + 1 ≤ m₀₂ - 1 := by
      rcases hev1 with ⟨s₁, hs₁⟩
      rcases hev2 with ⟨s₂, hs₂⟩
      omega
    have hanti : |cf.perTheta (m₀₂ - 1)| ≤ |cf.perTheta (m₀₁ + 1)| :=
      cf.abs_perTheta_strictAnti.antitone hstep2
    have hle : (m₁ : ℝ) * |cf.perTheta r| ≤ (m₂ : ℝ) * |cf.perTheta r| :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm12) (abs_nonneg _)
    linarith
  have hpart4 : ∀ {r k m : ℕ} (hm : 1 ≤ m),
      let hpos₁ := Nat.mul_pos hm (cf.perQ_pos r)
      let hpos₂ := Nat.mul_pos hm (cf.perQ_pos (r + k * cf.p))
      let m₀₁ := cf.perOstMinSupp (m * cf.perQ r) hpos₁
      let m₀₂ := cf.perOstMinSupp (m * cf.perQ (r + k * cf.p)) hpos₂
      (m : ℝ) * |cf.perTheta r| < 1 / 2 → 1 ≤ m₀₁ → 1 ≤ m₀₂ →
      |cf.perTheta (m₀₁ - 1)| ≤ 1 / 2 → |cf.perTheta (m₀₂ - 1)| ≤ 1 / 2 →
      (r + k * cf.p : ℤ) - (m₀₂ : ℤ) = (r : ℤ) - (m₀₁ : ℤ) := by
    intro r k m hm hpos₁ hpos₂ m₀₁ m₀₂ hM1 h1 h2 hth1 hth2
    have hM2 : (m : ℝ) * |cf.perTheta (r + k * cf.p)| < 1 / 2 := by
      have hle : |cf.perTheta (r + k * cf.p)| ≤ |cf.perTheta r| :=
        cf.abs_perTheta_strictAnti.antitone (Nat.le_add_right r _)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg m)) hM1
    obtain ⟨hev1, hlb1, hub1⟩ := hpart2 hm hM1 h1 hth1
    obtain ⟨hev2, hlb2, hub2⟩ := hpart2 hm hM2 h2 hth2
    have hlamk_pos : 0 < |cf.lamMinus| ^ k := pow_pos (by rw [cf.abs_lamMinus]; exact inv_pos.mpr cf.lamPlus_pos) k
    have hscale : ∀ j : ℕ, |cf.perTheta (j + k * cf.p)| = |cf.lamMinus| ^ k * |cf.perTheta j| := by
      intro j; rw [cf.eq_periodic_galois_id_iter j k, abs_mul, abs_pow]
    have hlb1' : |cf.perTheta (m₀₁ + k * cf.p + 1)| < (m : ℝ) * |cf.perTheta (r + k * cf.p)| := by
      rw [show m₀₁ + k * cf.p + 1 = (m₀₁ + 1) + k * cf.p by omega, hscale (m₀₁ + 1), hscale r]
      have h := mul_lt_mul_of_pos_left hlb1 hlamk_pos; linarith
    have hub1' : (m : ℝ) * |cf.perTheta (r + k * cf.p)| < |cf.perTheta (m₀₁ + k * cf.p - 1)| := by
      rw [show m₀₁ + k * cf.p - 1 = (m₀₁ - 1) + k * cf.p by omega, hscale (m₀₁ - 1), hscale r]
      have h := mul_lt_mul_of_pos_left hub1 hlamk_pos; linarith
    have heq_m0 : m₀₂ = m₀₁ + k * cf.p := by
      rcases lt_trichotomy m₀₂ (m₀₁ + k * cf.p) with hlt | heq | hgt
      · exfalso
        have hstep2 : m₀₂ + 1 ≤ m₀₁ + k * cf.p - 1 := by
          rcases hev1 with ⟨s₁, hs₁⟩; rcases hev2 with ⟨s₂, hs₂⟩; omega
        have := cf.abs_perTheta_strictAnti.antitone hstep2
        linarith
      · exact heq
      · exfalso
        have hstep2 : m₀₁ + k * cf.p + 1 ≤ m₀₂ - 1 := by
          rcases hev1 with ⟨s₁, hs₁⟩; rcases hev2 with ⟨s₂, hs₂⟩; omega
        have := cf.abs_perTheta_strictAnti.antitone hstep2
        linarith
    omega
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end PeriodicCF

/-! ## 5. Explicit Counterexample: `U(m, r)` is NOT `r`-Independent for Period `p = 2` -/

/-- Period-2 continued fraction `[0; \overline{1, 10}]`. -/
def cf1_10 : PeriodicCF where
  p := 2
  hp := by omega
  a := fun i => if i % 2 = 0 then 1 else 10
  ha_pos := fun i => by split_ifs <;> omega
  ha_per := fun i => by simp

/-- **Counterexample to `r`-independence of `U(m, r)` for period `p ≥ 2`**:
For `[0; \overline{1, 10}]`, we have `q_2 = 11`, `q_3 = 12`, `q_4 = 131`:
- At `r = 2`: `2 * q_2 = 22 ∈ [q_3, q_4)`, so `maxSupp (2 * q_2) - 2 = 3 - 2 = 1`.
- At `r = 3`: `2 * q_3 = 24 ∈ [q_3, q_4)`, so `maxSupp (2 * q_3) - 3 = 3 - 3 = 0`.
Hence `U(2, 2) = 1 ≠ 0 = U(2, 3)`: the single-constant formula `U_a(m) = ⌊log_β m⌋` of
`lem:ostrowski_spans`(b) fails for `p ≥ 2` unless one restricts to a fixed residue class `r mod p`. -/
theorem periodic_span_not_r_invariant_counterexample :
    let h2 : 0 < 2 * cf1_10.perQ 2 := Nat.mul_pos (by omega) (cf1_10.perQ_pos 2)
    let h3 : 0 < 2 * cf1_10.perQ 3 := Nat.mul_pos (by omega) (cf1_10.perQ_pos 3)
    ((cf1_10.perOstMaxSupp (2 * cf1_10.perQ 2) h2 : ℤ) - 2 = 1) ∧
    ((cf1_10.perOstMaxSupp (2 * cf1_10.perQ 3) h3 : ℤ) - 3 = 0) := by
  intro h2 h3
  have hq2 : cf1_10.perQ 2 = 11 := by decide
  have hq3 : cf1_10.perQ 3 = 12 := by decide
  have hq4 : cf1_10.perQ 4 = 131 := by decide
  have hmax_of_bounds : ∀ {n : ℕ} (hn : 0 < n), cf1_10.perQ 3 ≤ n → n < cf1_10.perQ 4 →
      cf1_10.perOstMaxSupp n hn = 3 := by
    intro n hn hlo hhi
    have hge : 3 ≤ cf1_10.perOstMaxSupp n hn := by
      by_contra hlt; have h1 := cf1_10.lt_perQ_maxSupp_succ hn
      have h2' := cf1_10.perQ_mono (show cf1_10.perOstMaxSupp n hn + 1 ≤ 3 by omega)
      omega
    have hle : cf1_10.perOstMaxSupp n hn ≤ 3 := by
      by_contra hgt; have h1 := cf1_10.perQ_maxSupp_le hn
      have h2' := cf1_10.perQ_mono (show 4 ≤ cf1_10.perOstMaxSupp n hn by omega)
      omega
    omega
  have hm2 : cf1_10.perOstMaxSupp (2 * cf1_10.perQ 2) h2 = 3 := hmax_of_bounds h2 (by omega) (by omega)
  have hm3 : cf1_10.perOstMaxSupp (2 * cf1_10.perQ 3) h3 = 3 := hmax_of_bounds h3 (by omega) (by omega)
  rw [hm2, hm3]; norm_num

#print axioms PeriodicCF.eq_periodic_galois_id
#print axioms PeriodicCF.eq_periodic_galois_id_iter
#print axioms PeriodicCF.perTheta_sign
#print axioms PeriodicCF.perTheta_telescoping
#print axioms PeriodicCF.lem_periodic_carry_bound
#print axioms PeriodicCF.lem_periodic_monotone_spans
#print axioms periodic_span_not_r_invariant_counterexample

end DigitSums.D14OstrowskiPeriodic
