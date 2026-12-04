import DigitSums.D8RowMidband10
import DigitSums.D8RowMidband4
import DigitSums.D8B3v2Props

/-!
# Paper D8 Section 8 — Explicit Row 4 (`prop:b3v2-row4` and `prop:f26v2-row4`)

Formalizes Row 4 as printed at the explicit paper thresholds with zero existential `∃ L₄`:
* `taylor_split_explicit`: explicit Taylor-Wiener split for `ln L ≥ 2.30 × 10⁸`,
  `K ≤ 6 × 10⁵`, `A ≤ 20`, giving `‖P‖_A ≤ exp(10¹⁵ (ln L)²)` and L² tail `≤ 2 n L^{-(2A+10)}`.
* `flo_decay_explicit`: unified explicit `Flo` exponential decay
  `‖∑_{1≤x<n} Λ(x) Flo n a' x e(ϑx)‖ ≤ 200 n exp(-4 (ln L)^{k_dec})`
  covering both `(k_ρ, k_K0, k_dec) = (7, 11, 9)` (variant, `ln L ≥ 2.30 × 10⁸`)
  and `(k_ρ, k_K0, k_dec) = (5, 8, 7)` (standard, `ln L ≥ 1.33 × 10²⁴`).
* `prop_b3v2_row4_explicit`: Paper D8 §8.5 Proposition `prop:b3v2-row4` at `ln L ≥ 2.30 × 10⁸`,
  giving `sup_{|β| ≤ 5·10⁵ √(ln L / L)} |S_n(1/2 + β)| ≤ n L^{-10}`.
* `prop_f26v2_row4_explicit`: Paper D8 §8.2 Proposition `prop:f26v2-row4` at `ln L ≥ 1.33 × 10²⁴`,
  giving `sup_{|β| ≤ 5·10⁵ √(ln L / L)} |S_n(1/2 + β)| ≤ n L^{-10}`.
-/

set_option autoImplicit false

namespace DigitSums.D8Sec8Row4

open Finset BigOperators ArithmeticFunction ClassicalIneq Real
open DigitSums.D8Analytic DigitSums.D8Analytic5 DigitSums.D8Coverage
open DigitSums.D8RowMidband DigitSums.D8RowMidband2 DigitSums.D8RowMidband4
open DigitSums.D8RowMidband7 DigitSums.D8RowMidband8 DigitSums.D8RowMidband9
open DigitSums.D8RowMidband10 DigitSums.D8RowResidual3 DigitSums.D8RowResidual4
open DigitSums.D8B3v2Variant DigitSums.D8B3v2Props DigitSums.D8DivMoments DigitSums.D8RowResidual

/-! ## Part 1: Elementary helpers and explicit Taylor-Wiener split -/

lemma L_pos_of_log_ge {L : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L) : (0 : ℝ) < (L : ℝ) := by
  by_contra h; push Not at h
  have h0 : L = 0 := Nat.le_zero.1 (by exact_mod_cast h)
  subst h0; simp at hlogL; linarith

lemma exp_ge_x25 {L : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L) :
    (10 : ℝ) ^ 25 * Real.log L ^ 25 ≤ (L : ℝ) := by
  have hLpos := L_pos_of_log_ge hlogL
  set x := Real.log L
  have h1 : x / 1600 ≤ Real.exp (x / 1600) := by linarith [Real.add_one_le_exp (x / 1600)]
  have h2 : 10 * x ≤ (x / 1600) ^ 2 := by nlinarith
  have h3 : 10 * x ≤ Real.exp (x / 800) := by
    have heq : (Real.exp (x / 1600)) ^ 2 = Real.exp (x / 800) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    calc 10 * x ≤ (x / 1600) ^ 2 := h2
      _ ≤ (Real.exp (x / 1600)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (x / 800) := heq
  have h25 : (10 * x) ^ 25 ≤ Real.exp (x / 32) := by
    have heq : (Real.exp (x / 800)) ^ 25 = Real.exp (x / 32) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    calc (10 * x) ^ 25 ≤ (Real.exp (x / 800)) ^ 25 := pow_le_pow_left₀ (by positivity) h3 25
      _ = Real.exp (x / 32) := heq
  have hLge : Real.exp (x / 32) ≤ (L : ℝ) := by
    rw [← Real.exp_log hLpos]; exact Real.exp_le_exp.mpr (by linarith)
  rw [mul_pow] at h25
  linarith

/-- Explicit-threshold Taylor-Wiener split for `ln L ≥ 2.30 × 10⁸`, `0 < K ≤ 6 × 10⁵`, `1 ≤ A ≤ 20`. -/
theorem taylor_split_explicit {L n : ℕ} {K A β : ℝ}
    (hlogL : 230 * 10 ^ 6 ≤ Real.log L) (hn : InRange n L)
    (hKpos : 0 < K) (hKle : K ≤ 6 * 10 ^ 5) (_hA1 : 1 ≤ A) (hAle : A ≤ 20)
    (hβ : |β| < K * Real.sqrt (Real.log L / L)) :
    ∃ P : ℕ → ℂ,
      D8Analytic5.W (2 ^ L) P ≤ Real.exp (10 ^ 15 * Real.log L ^ 2) ∧
      ∑ x ∈ range n, ‖Complex.exp (2 * Real.pi * Complex.I * (β * D8RowMidband2.Yfun n L x)) -
        P x‖ ^ 2 ≤ 2 * n * (L : ℝ) ^ (-(2 * A + 10)) := by
  have hLpos := L_pos_of_log_ge hlogL
  have hbigL := exp_ge_x25 hlogL
  set x := Real.log L
  have hx : (230 * 10 ^ 6 : ℝ) ≤ x := hlogL
  have hx1 : 1 ≤ x := by linarith
  have h1x25 : (1 : ℝ) ≤ x ^ 25 := one_le_pow₀ hx1 (n := 25)
  have hL2 : 2 ≤ L := by
    have : (2 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have htail := taylorTail K A hL2 hn hβ
  set C := max (16 * Real.pi ^ 2 * Real.exp 1 * K ^ 2) ((2 * A + 10) / Real.log 2)
  set D₀ := ⌈C * x⌉₊ - 1
  set P : ℕ → ℂ := fun u => ∑ k ∈ range (D₀ + 1),
    (2 * Real.pi * Complex.I * (β * D8RowMidband2.Yfun n L u)) ^ k / (k.factorial : ℂ)
  refine ⟨P, ?_, htail⟩
  have hpi := Real.pi_lt_d6
  have he := Real.exp_one_lt_d9
  have hl2 := Real.log_two_gt_d9
  have hC_le : C ≤ 16 * 10 ^ 13 := by
    apply max_le
    · have hpi2 : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
      have hK2 : K ^ 2 ≤ (6 * 10 ^ 5 : ℝ) ^ 2 := by nlinarith
      have h1 : 16 * Real.pi ^ 2 * Real.exp 1 < 430 := by
        have : Real.pi ^ 2 * Real.exp 1 < (3.141593 : ℝ) ^ 2 * 2.7182818286 :=
          mul_lt_mul'' hpi2 he (sq_nonneg _) (Real.exp_pos 1).le
        linarith
      nlinarith
    · rw [div_le_iff₀ (by linarith)]; linarith
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set D := D₀ + 1
  have hD_eq : D = ⌈C * x⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.2 (by positivity))
  have hD_le : (D : ℝ) ≤ 16 * 10 ^ 13 * x + 1 := by
    rw [hD_eq]
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ C * x by positivity)
    nlinarith
  have hWY : D8Analytic5.W (2 ^ L) (Yc n L) ≤ 2 * (L : ℝ) ^ 2 := by
    refine (W_Y_le hn.2).trans ?_
    have hsum2 : ∑ j ∈ range L, ((j : ℝ) + 2) ≤ (L : ℝ) ^ 2 := by
      have hid : ∀ N : ℕ, 2 * ∑ j ∈ range N, ((j : ℝ) + 2) = (N : ℝ) * ((N : ℝ) + 3) := by
        intro N
        induction N with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
      have hidL := hid L
      have hL3 : (L : ℝ) + 3 ≤ 2 * (L : ℝ) := by linarith
      nlinarith
    linarith
  set a := 2 * Real.pi * |β| * D8Analytic5.W (2 ^ L) (Yc n L)
  have ha0 : 0 ≤ a := mul_nonneg (by positivity) (W_nonneg _ _)
  have ha_le : a + 1 ≤ (L : ℝ) ^ 3 := by
    have hsqrt : Real.sqrt (x / (L : ℝ)) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one hLpos]
      have : x ≤ x ^ 25 := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ 25 by norm_num)
      linarith
    have hβ_le : |β| ≤ 6 * 10 ^ 5 := by nlinarith
    have h2pi : 2 * Real.pi * |β| ≤ 4 * 10 ^ 6 := by nlinarith [Real.pi_pos]
    have ha_le1 : a ≤ 8 * 10 ^ 6 * (L : ℝ) ^ 2 := by
      calc a ≤ (4 * 10 ^ 6) * (2 * (L : ℝ) ^ 2) :=
            mul_le_mul h2pi hWY (W_nonneg _ _) (by positivity)
        _ = 8 * 10 ^ 6 * (L : ℝ) ^ 2 := by ring
    nlinarith
  refine (W_P_le n L D β).trans ?_
  have hterm : ∀ k ∈ range D, a ^ k / (k.factorial : ℝ) ≤ (a + 1) ^ D := by
    intro k hk
    have hkD : k ≤ D := (mem_range.1 hk).le
    have hf1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    calc a ^ k / (k.factorial : ℝ) ≤ a ^ k := div_le_self (by positivity) hf1
      _ ≤ (a + 1) ^ k := pow_le_pow_left₀ ha0 (by linarith) k
      _ ≤ (a + 1) ^ D := pow_le_pow_right₀ (by linarith) hkD
  have hsum_le : ∑ k ∈ range D, a ^ k / (k.factorial : ℝ) ≤ (D : ℝ) * (L : ℝ) ^ (3 * D) := by
    calc _ ≤ ∑ _k ∈ range D, (a + 1) ^ D := sum_le_sum hterm
      _ = (D : ℝ) * (a + 1) ^ D := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (D : ℝ) * ((L : ℝ) ^ 3) ^ D := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ha_le D) (by positivity)
      _ = (D : ℝ) * (L : ℝ) ^ (3 * D) := by rw [← pow_mul]
  refine hsum_le.trans ?_
  have hD_exp : (D : ℝ) ≤ Real.exp (x ^ 2) := by
    have hx_le_25 : x ≤ x ^ 25 := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ 25 by norm_num)
    have hDL : (D : ℝ) ≤ (L : ℝ) := by nlinarith
    have hLx : (L : ℝ) = Real.exp x := (Real.exp_log hLpos).symm
    have hxx2 : x ≤ x ^ 2 := by nlinarith
    exact hDL.trans (hLx.le.trans (Real.exp_le_exp.2 hxx2))
  have hL3D : (L : ℝ) ^ (3 * D) = Real.exp ((3 * (D : ℝ)) * x) := by
    rw [← Real.exp_log hLpos, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [hL3D]
  calc (D : ℝ) * Real.exp (3 * (D : ℝ) * x)
      ≤ Real.exp (x ^ 2) * Real.exp (3 * (D : ℝ) * x) := mul_le_mul_of_nonneg_right hD_exp (Real.exp_pos _).le
    _ = Real.exp (x ^ 2 + 3 * (D : ℝ) * x) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (10 ^ 15 * x ^ 2) := Real.exp_le_exp.2 (by nlinarith)

private theorem sum_inv_sqrt_Icc_le (U : ℕ) :
    ∑ m ∈ Icc 1 U, (1 : ℝ) / Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (U : ℝ) := by
  induction U with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 1 k := by simp [mem_Icc]
    rw [hIcc, sum_insert hnot]
    have hstep : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
      have hk1 : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
      have hsq : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        push_cast; ring
      have hle : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        have : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
        linarith
      rw [div_le_iff₀ hk1]
      have hdiff_nn : 0 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) := by
        have : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
        linarith
      nlinarith
    linarith

private theorem sum_Ioc_dyadic {α : Type*} [AddCommMonoid α] (k1 k2 : ℕ) (hk : k1 ≤ k2) (g : ℕ → α) :
    ∑ m ∈ Ioc (2 ^ k1) (2 ^ k2), g m =
      ∑ k ∈ Icc (k1 + 1) k2, ∑ m ∈ Ioc (2 ^ (k - 1)) (2 * 2 ^ (k - 1)), g m := by
  induction k2, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : Ioc (2 ^ k1) (2 ^ (m + 1)) = Ioc (2 ^ k1) (2 ^ m) ∪ Ioc (2 ^ m) (2 ^ (m + 1)) := by
      ext x; simp only [mem_Ioc, mem_union]
      have h1 : 2 ^ k1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hdisj : Disjoint (Ioc (2 ^ k1) (2 ^ m)) (Ioc (2 ^ m) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Ioc] at hx1 hx2; omega
    have hIcc : Icc (k1 + 1) (m + 1) = insert (m + 1) (Icc (k1 + 1) m) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : m + 1 ∉ Icc (k1 + 1) m := by simp [mem_Icc]
    rw [hsplit, sum_union hdisj, ih, hIcc, sum_insert hnotmem, add_comm]
    congr 1; rw [Nat.add_sub_cancel, ← pow_succ']

private theorem sum_inv_Icc_two_pow_le (u : ℕ) :
    ∑ m ∈ Icc (1 : ℕ) (2 ^ u), (1 : ℝ) / (m : ℝ) ≤ (u : ℝ) + 1 := by
  have hspl : Icc (1 : ℕ) (2 ^ u) = insert 1 (Ioc (2 ^ 0) (2 ^ u)) := by
    ext m; simp only [mem_Icc, mem_insert, mem_Ioc, pow_zero]
    have : 1 ≤ 2 ^ u := Nat.one_le_two_pow; omega
  have hsum_spl : ∑ m ∈ Icc (1 : ℕ) (2 ^ u), (1 : ℝ) / (m : ℝ) =
      (1 : ℝ) / ((1 : ℕ) : ℝ) + ∑ m ∈ Ioc (2 ^ 0 : ℕ) (2 ^ u), (1 : ℝ) / (m : ℝ) := by
    rw [hspl, sum_insert (by simp [mem_Ioc])]
  rw [hsum_spl, sum_Ioc_dyadic 0 u (Nat.zero_le u)]
  have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
  rw [h1]
  have hblk : ∀ k ∈ Icc 1 u, ∑ m ∈ Ioc (2 ^ (k - 1) : ℕ) (2 * 2 ^ (k - 1)), (1 : ℝ) / (m : ℝ) ≤ 1 := by
    intro k _
    calc ∑ m ∈ Ioc (2 ^ (k - 1) : ℕ) (2 * 2 ^ (k - 1)), (1 : ℝ) / (m : ℝ)
        ≤ ∑ _m ∈ Ioc (2 ^ (k - 1) : ℕ) (2 * 2 ^ (k - 1)), (1 : ℝ) / ((2 ^ (k - 1) : ℕ) : ℝ) := by
          apply sum_le_sum; intro m hm
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Ioc.1 hm).1.le)
      _ = 1 := by
          rw [sum_const, Nat.card_Ioc, show 2 * 2 ^ (k - 1) - 2 ^ (k - 1) = 2 ^ (k - 1) by omega,
            nsmul_eq_mul, mul_one_div_cancel (by positivity)]
  have htot : ∑ k ∈ Icc 1 u, ∑ m ∈ Ioc (2 ^ (k - 1) : ℕ) (2 * 2 ^ (k - 1)), (1 : ℝ) / (m : ℝ) ≤ (u : ℝ) := by
    calc _ ≤ ∑ _k ∈ Icc 1 u, (1 : ℝ) := sum_le_sum hblk
      _ = (u : ℝ) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp
  linarith

private theorem vonMangoldt_le_L {L m : ℕ} (hm : m ≤ 2 ^ L) : (Λ m : ℝ) ≤ (L : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  have h1 : (Λ m : ℝ) ≤ Real.log (m : ℝ) := ArithmeticFunction.vonMangoldt_le_log
  have h2 : Real.log (m : ℝ) ≤ Real.log ((2 ^ L : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hm)
  have h3 : Real.log ((2 ^ L : ℕ) : ℝ) = (L : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) L]

private theorem sum_tau_sq_Ioc_le {L μ : ℕ} (hL : 200 ≤ L) (hμ1 : 1 ≤ μ) (hμL : μ ≤ L) :
    ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), ((tauk 2 a : ℝ)) ^ 2 ≤ ((2 ^ (μ - 1) : ℕ) : ℝ) * (L : ℝ) ^ 3 := by
  set A := 2 ^ (μ - 1)
  have h2A : 2 * A = 2 ^ μ := by simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
  have h1 : ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 2 ≤ ∑ a ∈ Ioc 0 (2 * A), ((tauk 2 a : ℝ)) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le A)) (fun _ _ _ => sq_nonneg _)
  have hX1 : (1 : ℝ) ≤ ((2 * A : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * A by rw [h2A]; exact Nat.one_le_two_pow)
  have h2 := D8DivMoments.sum_tau_sq_le (X := ((2 * A : ℕ) : ℝ)) hX1
  rw [Nat.floor_natCast] at h2
  have hlog : Real.log ((2 * A : ℕ) : ℝ) + 3 ≤ (L : ℝ) := by
    have hle : Real.log ((2 * A : ℕ) : ℝ) ≤ (L : ℝ) * Real.log 2 := by
      rw [h2A, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hμL) (Real.log_nonneg (by norm_num))
    have hlog2 : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
    have hL200 : (200 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    nlinarith
  have hcube : (Real.log ((2 * A : ℕ) : ℝ) + 3) ^ 3 ≤ (L : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg hX1]) hlog 3
  have hA2 : (1 / 6 : ℝ) * ((2 * A : ℕ) : ℝ) ≤ (A : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) A]
  exact (h1.trans h2).trans (mul_le_mul hA2 hcube (by positivity) (by positivity))

private theorem sum_tau_pow_four_Ioc_le {L μ : ℕ} (hL : 200 ≤ L) (hμ1 : 1 ≤ μ) (hμL : μ ≤ L) :
    ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), ((tauk 2 a : ℝ)) ^ 4 ≤ ((2 ^ (μ - 1) : ℕ) : ℝ) * (L : ℝ) ^ 15 := by
  set A := 2 ^ (μ - 1)
  have h2A : 2 * A = 2 ^ μ := by simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
  have h1 : ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 4 ≤ ∑ a ∈ Ioc 0 (2 * A), ((tauk 2 a : ℝ)) ^ 4 :=
    sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le A)) (fun _ _ _ => by positivity)
  have hX1 : (1 : ℝ) ≤ ((2 * A : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * A by rw [h2A]; exact Nat.one_le_two_pow)
  have h2 := D8DivMoments.sum_tau_pow_four_le (X := ((2 * A : ℕ) : ℝ)) hX1
  rw [Nat.floor_natCast] at h2
  have hlog : Real.log ((2 * A : ℕ) : ℝ) + 15 ≤ (L : ℝ) := by
    have hle : Real.log ((2 * A : ℕ) : ℝ) ≤ (L : ℝ) * Real.log 2 := by
      rw [h2A, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hμL) (Real.log_nonneg (by norm_num))
    have hlog2 : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
    have hL200 : (200 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    nlinarith
  have hpow15 : (Real.log ((2 * A : ℕ) : ℝ) + 15) ^ 15 ≤ (L : ℝ) ^ 15 :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg hX1]) hlog 15
  have hfac : (1 / ((15 : ℕ).factorial : ℝ)) * ((2 * A : ℕ) : ℝ) ≤ (A : ℝ) := by
    have h15 : (2 : ℝ) ≤ ((15 : ℕ).factorial : ℝ) := by norm_num [Nat.factorial]
    push_cast; rw [one_div, inv_mul_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) A]
  exact (h1.trans h2).trans (mul_le_mul hfac hpow15 (by positivity) (by positivity))

private theorem sum_vonMangoldt_sq_Ioc_le {L μ : ℕ} (hμ18 : 18 ≤ μ) (hμL : μ ≤ L) :
    ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (Λ a : ℝ) ^ 2 ≤ 2 * ((2 ^ (μ - 1) : ℕ) : ℝ) * (L : ℝ) := by
  set A := 2 ^ (μ - 1)
  have h2A : 2 * A = 2 ^ μ := by simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
  have hsub : Ioc A (2 * A) ⊆ Icc 1 (2 ^ μ) := by
    intro a ha; simp only [mem_Ioc, mem_Icc] at ha ⊢; have : 1 ≤ A := Nat.one_le_two_pow; omega
  calc ∑ a ∈ Ioc A (2 * A), (Λ a : ℝ) ^ 2
      ≤ ∑ a ∈ Icc 1 (2 ^ μ), (Λ a : ℝ) ^ 2 := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ (2 : ℝ) ^ μ * (μ : ℝ) := DigitSums.sum_vonMangoldt_sq_le hμ18
    _ ≤ (2 : ℝ) ^ μ * (L : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hμL) (by positivity)
    _ = 2 * (A : ℝ) * (L : ℝ) := by
        have : (2 : ℝ) ^ μ = 2 * (A : ℝ) := by simp only [A]; push_cast; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
        rw [this]

private theorem abs_moebius_le_one (n : ℕ) : |(moebius n : ℝ)| ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

private theorem abs_cGF_le_L (L U a : ℕ) (ha : a ≤ 2 ^ L) :
    let F : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then Λ n else 0, by simp⟩
    let G : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then (moebius n : ℝ) else 0, by simp⟩
    |(G * F) a| ≤ (L : ℝ) := by
  intro F G
  by_cases ha0 : a = 0
  · subst ha0; simp
  rw [ArithmeticFunction.mul_apply]
  have h1 := abs_sum_le_sum_abs (fun p : ℕ × ℕ => G p.1 * F p.2) (Nat.divisorsAntidiagonal a)
  have h2 : ∑ p ∈ Nat.divisorsAntidiagonal a, |G p.1 * F p.2| ≤ ∑ p ∈ Nat.divisorsAntidiagonal a, (Λ p.2 : ℝ) := by
    apply sum_le_sum; intro p _; rw [abs_mul]
    have hG : |G p.1| ≤ 1 := by simp only [G, ArithmeticFunction.coe_mk]; split_ifs; exact abs_moebius_le_one p.1; norm_num
    have hF : |F p.2| ≤ Λ p.2 := by
      simp only [F, ArithmeticFunction.coe_mk]; split_ifs
      · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      · simp [ArithmeticFunction.vonMangoldt_nonneg]
    exact (mul_le_mul_of_nonneg_right hG (abs_nonneg _)).trans (by rw [one_mul]; exact hF)
  have h3 : ∑ p ∈ Nat.divisorsAntidiagonal a, (Λ p.2 : ℝ) = Real.log (a : ℝ) := by
    rw [← ArithmeticFunction.vonMangoldt_sum]
    refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
    · intro p hp; rw [Nat.mem_divisorsAntidiagonal] at hp; exact Nat.mem_divisors.2 ⟨⟨p.1, by linarith [hp.1]⟩, hp.2⟩
    · intro p1 hp1 p2 hp2 heq; rw [Nat.mem_divisorsAntidiagonal] at hp1 hp2
      have hpos : 0 < p1.2 := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hp1; exact hp1.2 hp1.1.symm)
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hpos (by rw [hp1.1, heq, hp2.1])) heq
    · intro d hd; obtain ⟨⟨k, hk⟩, hne⟩ := Nat.mem_divisors.1 hd
      exact ⟨(k, d), Nat.mem_divisorsAntidiagonal.2 ⟨by linarith, hne⟩, rfl⟩
    · intro _ _; rfl
  have h4 : Real.log (a : ℝ) ≤ (L : ℝ) := by
    have hle := Real.log_le_log (by positivity) (by exact_mod_cast ha : (a : ℝ) ≤ ((2 ^ L : ℕ) : ℝ))
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hle
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  exact h1.trans (h2.trans (h3.le.trans h4))

private theorem abs_apr_le_tauk2 (U a : ℕ) :
    let G : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then (moebius n : ℝ) else 0, by simp⟩
    |((((moebius : ArithmeticFunction ℝ) - G) * (zeta : ArithmeticFunction ℝ)) a)| ≤ (tauk 2 a : ℝ) := by
  intro G
  by_cases ha0 : a = 0
  · subst ha0; simp
  rw [ArithmeticFunction.mul_apply]
  have h1 := abs_sum_le_sum_abs (fun p : ℕ × ℕ => ((moebius : ArithmeticFunction ℝ) - G) p.1 * (zeta : ArithmeticFunction ℝ) p.2)
    (Nat.divisorsAntidiagonal a)
  have h2 : ∑ p ∈ Nat.divisorsAntidiagonal a, |((moebius : ArithmeticFunction ℝ) - G) p.1 * (zeta : ArithmeticFunction ℝ) p.2| ≤
      ∑ _p ∈ Nat.divisorsAntidiagonal a, (1 : ℝ) := by
    apply sum_le_sum; intro p hp; rw [Nat.mem_divisorsAntidiagonal] at hp
    have hp2 : p.2 ≠ 0 := fun h => by rw [h, mul_zero] at hp; exact hp.2 hp.1.symm
    rw [UstarBlock.zeta_apply_pos hp2, mul_one]
    change |(moebius p.1 : ℝ) - G p.1| ≤ 1; simp only [G, ArithmeticFunction.coe_mk]
    split_ifs; simp; rw [sub_zero]; exact abs_moebius_le_one p.1
  have h3 : (∑ _p ∈ Nat.divisorsAntidiagonal a, (1 : ℝ)) = (tauk 2 a : ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Nat.divisorsAntidiagonal a).card = tauk 2 a := by
      rw [tauk_two_eq_sigma_zero, ArithmeticFunction.sigma_zero_apply]
      exact Finset.card_bij (fun p _ => p.1)
        (fun p hp => Nat.mem_divisors.2 ⟨⟨p.2, (Nat.mem_divisorsAntidiagonal.1 hp).1.symm⟩, (Nat.mem_divisorsAntidiagonal.1 hp).2⟩)
        (fun p1 hp1 p2 hp2 heq => by
          rw [Nat.mem_divisorsAntidiagonal] at hp1 hp2
          have hpos : 0 < p1.1 := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at hp1; exact hp1.2 hp1.1.symm)
          exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hpos (by rw [hp1.1, heq, hp2.1])))
        (fun d hd => by obtain ⟨⟨k, hk⟩, hne⟩ := Nat.mem_divisors.1 hd
                        exact ⟨(d, k), Nat.mem_divisorsAntidiagonal.2 ⟨hk.symm, hne⟩, rfl⟩)
    exact_mod_cast hcard
  exact h1.trans (h2.trans h3.le)

private theorem vaughan_split_Icc (x U : ℕ) (hU1 : 1 ≤ U) (hUx : U ≤ x) (f : ℕ → ℂ) :
    let F : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then Λ n else 0, by simp⟩
    let G : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then (moebius n : ℝ) else 0, by simp⟩
    let cGF : ℕ → ℝ := fun a => (G * F) a
    let apr : ℕ → ℝ := fun a => (((moebius : ArithmeticFunction ℝ) - G) * (zeta : ArithmeticFunction ℝ)) a
    ∑ m ∈ Icc 1 x, (Λ m : ℂ) * f m =
      (∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m) +
      (∑ a ∈ Icc 1 U, ((moebius a : ℝ) : ℂ) * ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b)) -
      (∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)) -
      (∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)) +
      (∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b)) := by
  intro F G cGF apr
  have hvid := UstarBlock.vaughan_identity' F G
  have hpt : ∀ m ∈ Icc 1 x, (Λ m : ℂ) * f m =
      ((F m : ℝ) : ℂ) * f m +
      (((G * ArithmeticFunction.log) m : ℝ) : ℂ) * f m -
      ((((G * F) * (zeta : ArithmeticFunction ℝ)) m : ℝ) : ℂ) * f m +
      (((((moebius : ArithmeticFunction ℝ) - G) * ((Λ - F) * (zeta : ArithmeticFunction ℝ))) m : ℝ) : ℂ) * f m := by
    intro m _
    have hm := congrArg (fun (h : ArithmeticFunction ℝ) => h m) hvid
    change Λ m = F m + (G * ArithmeticFunction.log) m - ((G * F) * (zeta : ArithmeticFunction ℝ)) m +
        (((moebius : ArithmeticFunction ℝ) - G) * ((Λ - F) * (zeta : ArithmeticFunction ℝ))) m at hm
    rw [hm]; push_cast; ring
  rw [sum_congr rfl hpt, sum_add_distrib, sum_sub_distrib, sum_add_distrib]
  have hconv : ∀ (h1 h2 : ArithmeticFunction ℝ),
      ∑ m ∈ Icc 1 x, (((h1 * h2) m : ℝ) : ℂ) * f m =
        ∑ a ∈ Icc 1 x, (h1 a : ℂ) * ∑ b ∈ Icc 1 (x / a), (h2 b : ℂ) * f (a * b) := by
    intro h1 h2
    have h1' : ∑ m ∈ Icc 1 x, (((h1 * h2) m : ℝ) : ℂ) * f m =
        ∑ q ∈ (Icc 1 x).sigma (fun m => Nat.divisorsAntidiagonal m), (h1 q.2.1 : ℂ) * (h2 q.2.2 : ℂ) * f q.1 := by
      rw [Finset.sum_sigma]; apply sum_congr rfl; intro m _; rw [ArithmeticFunction.mul_apply]; push_cast; rw [sum_mul]
    rw [h1']
    have h2' : ∑ a ∈ Icc 1 x, (h1 a : ℂ) * ∑ b ∈ Icc 1 (x / a), (h2 b : ℂ) * f (a * b) =
        ∑ p ∈ (Icc 1 x).sigma (fun a => Icc 1 (x / a)), (h1 p.1 : ℂ) * (h2 p.2 : ℂ) * f (p.1 * p.2) := by
      rw [sum_sigma]; apply sum_congr rfl; intro a _; rw [mul_sum]; apply sum_congr rfl; intro b _; ring
    rw [h2']
    refine Finset.sum_bij (fun q _ => ⟨q.2.1, q.2.2⟩) ?_ ?_ ?_ ?_
    · intro q hq; simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hq ⊢
      have hmul : q.2.1 * q.2.2 = q.1 := hq.2.1; have hne : q.1 ≠ 0 := by omega
      have h1pos : 1 ≤ q.2.1 := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at hmul; exact hne hmul.symm)
      have h2pos : 1 ≤ q.2.2 := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hmul; exact hne hmul.symm)
      exact ⟨⟨h1pos, by nlinarith⟩, ⟨h2pos, (Nat.le_div_iff_mul_le h1pos).2 (by nlinarith)⟩⟩
    · intro q1 hq1 q2 hq2 heq; simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hq1 hq2
      have hf : q1.2.1 = q2.2.1 := congrArg Sigma.fst heq
      have hs : q1.2.2 = q2.2.2 := by simpa using congrArg Sigma.snd heq
      have hm : q1.1 = q2.1 := by rw [← hq1.2.1, ← hq2.2.1, hf, hs]
      cases q1; cases q2; simp only at hm hf hs; subst hm; congr 1; exact Prod.ext hf hs
    · intro p hp; simp only [mem_sigma, mem_Icc] at hp
      have hmul_le : p.1 * p.2 ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.1.1).1 hp.2.2
      have hmul_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos hp.1.1 hp.2.1
      exact ⟨⟨p.1 * p.2, (p.1, p.2)⟩, mem_sigma.2 ⟨mem_Icc.2 ⟨hmul_pos, hmul_le⟩,
        Nat.mem_divisorsAntidiagonal.2 ⟨rfl, Nat.ne_of_gt hmul_pos⟩⟩, rfl⟩
    · intro q hq; simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hq; rw [hq.2.1]
  have hT1 : ∑ m ∈ Icc 1 x, ((F m : ℝ) : ℂ) * f m = ∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m := by
    rw [← sum_subset (Icc_subset_Icc_right hUx)]
    · apply sum_congr rfl; intro m hm; simp only [F, ArithmeticFunction.coe_mk, (mem_Icc.1 hm).2, ↓reduceIte]
    · intro m hm hnot; simp only [mem_Icc] at hm hnot; simp [F, show ¬ m ≤ U by omega]
  have hT2 : ∑ m ∈ Icc 1 x, (((G * ArithmeticFunction.log) m : ℝ) : ℂ) * f m =
      ∑ a ∈ Icc 1 U, ((moebius a : ℝ) : ℂ) * ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b) := by
    rw [hconv G ArithmeticFunction.log, ← sum_subset (Icc_subset_Icc_right hUx)]
    · apply sum_congr rfl; intro a ha
      simp only [G, ArithmeticFunction.coe_mk, (mem_Icc.1 ha).2, ↓reduceIte]; simp [ArithmeticFunction.log_apply]
    · intro a ha hnot; simp only [mem_Icc] at ha hnot; simp [G, show ¬ a ≤ U by omega]
  have hcGF_zero : ∀ a, U ^ 2 < a → cGF a = 0 := by
    intro a ha; dsimp only [cGF]; rw [ArithmeticFunction.mul_apply]
    apply sum_eq_zero; intro p hp; rw [Nat.mem_divisorsAntidiagonal] at hp
    by_cases h1 : p.1 ≤ U
    · by_cases h2 : p.2 ≤ U
      · exfalso; have : p.1 * p.2 ≤ U * U := Nat.mul_le_mul h1 h2; rw [hp.1] at this; nlinarith
      · simp [F, h2]
    · simp [G, h1]
  have hT3 : ∑ m ∈ Icc 1 x, ((((G * F) * (zeta : ArithmeticFunction ℝ)) m : ℝ) : ℂ) * f m =
      (∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)) +
      (∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)) := by
    rw [hconv (G * F) (zeta : ArithmeticFunction ℝ)]
    have hzeta : ∀ a, ∑ b ∈ Icc 1 (x / a), (((zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) * f (a * b) =
        ∑ b ∈ Icc 1 (x / a), f (a * b) := by
      intro a; apply sum_congr rfl; intro b hb
      rw [UstarBlock.zeta_apply_pos (by have := (mem_Icc.1 hb).1; omega)]; simp
    simp_rw [hzeta]
    have hsplit : Icc 1 x = Icc 1 U ∪ Ioc U x := by ext a; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (Icc 1 U) (Ioc U x) := by
      rw [Finset.disjoint_left]; intro a h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
    rw [hsplit, sum_union hdisj]; congr 1
    have hmin : ∑ a ∈ Ioc U x, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) =
        ∑ a ∈ Ioc U (min x (U ^ 2)), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) := by
      rw [← sum_subset (Ioc_subset_Ioc_right (min_le_left x (U ^ 2)))]
      intro a ha hnot; simp only [mem_Ioc] at ha hnot; rw [hcGF_zero a (by omega)]; simp
    have hmin2 : ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) =
        ∑ a ∈ Ioc U (min x (U ^ 2)), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) := by
      rw [← sum_subset (Ioc_subset_Ioc_right (min_le_right x (U ^ 2)))]
      intro a ha hnot; simp only [mem_Ioc] at ha hnot; rw [Nat.div_eq_of_lt (by omega)]; simp
    rw [hmin, hmin2]
  have hT4 : ∑ m ∈ Icc 1 x, (((((moebius : ArithmeticFunction ℝ) - G) * ((Λ - F) * (zeta : ArithmeticFunction ℝ))) m : ℝ) : ℂ) * f m =
      ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) := by
    have hassoc : ((moebius : ArithmeticFunction ℝ) - G) * ((Λ - F) * (zeta : ArithmeticFunction ℝ)) =
        (((moebius : ArithmeticFunction ℝ) - G) * (zeta : ArithmeticFunction ℝ)) * (Λ - F) := by ring
    rw [hassoc, hconv]
    have hapr0 : ∀ a, a ≤ U → apr a = 0 := by
      intro a ha; dsimp only [apr]; rw [ArithmeticFunction.mul_apply]
      apply sum_eq_zero; intro p hp; rw [Nat.mem_divisorsAntidiagonal] at hp
      have hp1 : p.1 ≤ U := by
        have : 1 ≤ p.2 := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hp; exact hp.2 hp.1.symm)
        nlinarith
      have : ((moebius : ArithmeticFunction ℝ) - G) p.1 = 0 := by change (moebius p.1 : ℝ) - G p.1 = 0; simp [G, hp1]
      rw [this, zero_mul]
    rw [← sum_subset (by intro a ha; simp only [mem_Ioc, mem_Icc] at ha ⊢; omega : Ioc U x ⊆ Icc 1 x)]
    · apply sum_congr rfl; intro a ha; have ha1 := mem_Ioc.1 ha; congr 1
      have hflt : (Ioc U x).filter (fun b => a * b ≤ x) = Ioc U (x / a) := by
        ext b; simp only [mem_filter, mem_Ioc]
        constructor
        · rintro ⟨⟨hb1, _⟩, hmul⟩; exact ⟨hb1, (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hmul)⟩
        · rintro ⟨hb1, hb2⟩
          have hmul : a * b ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).1 hb2
          exact ⟨⟨hb1, by nlinarith⟩, hmul⟩
      rw [hflt, ← sum_subset (by intro b hb; simp only [mem_Ioc, mem_Icc] at hb ⊢; omega : Ioc U (x / a) ⊆ Icc 1 (x / a))]
      · apply sum_congr rfl; intro b hb
        have : (Λ - F) b = Λ b := by change Λ b - F b = Λ b; simp [F, show ¬ b ≤ U by have := (mem_Ioc.1 hb).1; omega]
        rw [this]
      · intro b hb hnot; simp only [mem_Icc, mem_Ioc] at hb hnot
        have : (Λ - F) b = 0 := by change Λ b - F b = 0; simp [F, show b ≤ U by omega]
        rw [this]; simp
    · intro a ha hnot; simp only [mem_Icc, mem_Ioc] at ha hnot; change (apr a : ℂ) * _ = 0; rw [hapr0 a (by omega)]; simp
  rw [hT1, hT2, hT3, hT4]; ring

private theorem bilinear_swap (A B x : ℕ) (α β f : ℕ → ℂ) :
    ∑ a ∈ Ioc A (2 * A), α a * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), β b * f (a * b) =
      ∑ b ∈ Ioc B (2 * B), β b * ∑ a ∈ (Ioc A (2 * A)).filter (fun a => b * a ≤ x), α a * f (b * a) := by
  have h1 : ∀ a ∈ Ioc A (2 * A), α a * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), β b * f (a * b) =
      ∑ b ∈ Ioc B (2 * B), if a * b ≤ x then α a * β b * f (a * b) else 0 := by
    intro a _; rw [mul_sum, sum_filter]; apply sum_congr rfl; intro b _; split_ifs <;> ring
  have h2 : ∀ b ∈ Ioc B (2 * B), β b * ∑ a ∈ (Ioc A (2 * A)).filter (fun a => b * a ≤ x), α a * f (b * a) =
      ∑ a ∈ Ioc A (2 * A), if a * b ≤ x then α a * β b * f (a * b) else 0 := by
    intro b _; rw [mul_sum, sum_filter]; apply sum_congr rfl; intro a _; rw [mul_comm b a]; split_ifs <;> ring
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_comm]


set_option maxHeartbeats 800000 in
/-- **Single ordered Type II box bound** for `Flo n a'` (using `midband_typeII_box` + `split_window_blocks`),
giving `≤ 60 * n * exp(-4 * (ln L)^7) / L^4`. -/
private theorem midband_typeII_box_ordered_gen (k_K0 k_dec L n a' ρ τ ν μ j0 j1 x : ℕ) (ϑ : ℝ) (α β : ℕ → ℂ)
    (hL : 10000 ≤ L) (hn : InRange n L) (hρ : 24 ≤ ρ)
    (h100ρ : 2000 * ρ + 200 * τ + 2000 ≤ L)
    (hA0 : ⌈0.26 * (L : ℝ)⌉₊ ≤ j0) (hj : j0 ≤ j1) (hj1B : j1 ≤ ⌈(L : ℝ) / 2⌉₊) (hj_len : j1 - j0 ≤ ρ)
    (hK0 : Real.log L ^ k_K0 ≤ (((Ico j0 j1).filter (fun j => bit n j ≠ bit n (j + 1))).card : ℝ))
    (hlog8 : (10000 : ℝ) ≤ Real.log L ^ k_K0)
    (hμ_lo : ⌊0.255 * (L : ℝ)⌋₊ + 1 ≤ μ) (hμν : μ ≤ ν)
    (hνμ_lo : L - τ - 2 ≤ ν + μ) (hνμ_hi : ν + μ ≤ L + 1)
    (ha'_lo : (L : ℝ) / 2 + 2 * (ρ : ℝ) + 4 < (a' : ℝ)) (ha'_hi : a' ≤ L) (hxn : x ≤ n)
    (hE1 : (L : ℝ) ^ 10 * Real.exp (-((2 : ℝ) ^ (-42 : ℤ) * Real.log L ^ k_K0)) ≤ Real.exp (-4 * Real.log L ^ k_dec))
    (hE2 : (L : ℝ) ^ 10 * (2 : ℝ) ^ (-(ρ : ℝ) / 8) ≤ Real.exp (-4 * Real.log L ^ k_dec))
    (hMK2 : (∑ m ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), ‖β m‖ ^ 2) *
            (∑ k ∈ Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1)), ‖α k‖ ^ 2) ≤
            4 * ((2 ^ (μ - 1) : ℕ) : ℝ) * ((2 ^ (ν - 1) : ℕ) : ℝ) * (L : ℝ) ^ 4)
    (hMK4 : (∑ m ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), ‖β m‖ ^ 2) ^ 2 *
            (∑ k ∈ Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1)), ‖α k‖ ^ 4) ≤
            4 * ((2 ^ (μ - 1) : ℕ) : ℝ) ^ 2 * ((2 ^ (ν - 1) : ℕ) : ℝ) * (L : ℝ) ^ 17) :
    let K := 2 ^ (ν - 1)
    let M := 2 ^ (μ - 1)
    ‖∑ k ∈ Ioc K (2 * K), α k *
        ∑ m ∈ (Ioc M (2 * M)).filter (fun m => k * m ≤ x),
          β m * (Flo n a' (k * m) * eC (ϑ * ((k * m : ℕ) : ℝ)))‖ ≤
      60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 4 := by
  intro K M
  obtain ⟨j0', j1', Bs, hj0_le, hj'_sub, hj1'_le, hcase, hBs_lo, hBs_hi, hBs_gap, hBs_tr, hBs_card⟩ :=
    split_window_blocks n j0 j1 μ hj
  have hLr : (10000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hj0_geR : 0.26 * (L : ℝ) ≤ (j0' : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (hj0_le.trans' hA0))
  have hj1_leR : (j1' : ℝ) ≤ (L : ℝ) / 2 + 1 :=
    (by exact_mod_cast (hj1'_le.trans hj1B) : (j1' : ℝ) ≤ (⌈(L : ℝ) / 2⌉₊ : ℝ)).trans
      (Nat.ceil_lt_add_one (by positivity)).le
  have hμ_geR : 0.255 * (L : ℝ) ≤ (μ : ℝ) := by
    have h1 : 0.255 * (L : ℝ) - 1 ≤ (⌊0.255 * (L : ℝ)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (0.255 * (L : ℝ))]
    have h2 : (⌊0.255 * (L : ℝ)⌋₊ : ℝ) + 1 ≤ (μ : ℝ) := by exact_mod_cast hμ_lo
    linarith
  have hμ_leR : (μ : ℝ) ≤ (L : ℝ) / 2 + 1 := by
    have : 2 * μ ≤ L + 1 := by omega
    have : 2 * (μ : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hν_geR : (L : ℝ) / 2 - (τ : ℝ) / 2 - 1 ≤ (ν : ℝ) := by
    have h1 : L - τ - 2 ≤ 2 * ν := by omega
    have h1R : ((L - τ - 2 : ℕ) : ℝ) ≤ 2 * (ν : ℝ) := by exact_mod_cast h1
    have hsub : ((L - τ - 2 : ℕ) : ℝ) = (L : ℝ) - (τ : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub] at h1R; linarith
  have h100ρR : 2000 * (ρ : ℝ) + 200 * (τ : ℝ) + 2000 ≤ (L : ℝ) := by exact_mod_cast h100ρ
  have hμ_ge : 6 * ρ + 10 ≤ μ := by
    have : 6 * (ρ : ℝ) + 10 ≤ (μ : ℝ) := by linarith
    exact_mod_cast this
  have hj0_ge : 6 * ρ + 10 ≤ j0' := by
    have : 6 * (ρ : ℝ) + 10 ≤ (j0' : ℝ) := by linarith
    exact_mod_cast this
  have hmaxR : ((max μ j0' : ℕ) : ℝ) ≤ (L : ℝ) / 2 + 1 := by
    rw [Nat.cast_max]; exact max_le hμ_leR (le_trans (by exact_mod_cast hj'_sub) hj1_leR)
  have hminR : 0.255 * (L : ℝ) ≤ ((min μ j0' : ℕ) : ℝ) := by
    rw [Nat.cast_min]; exact le_min hμ_geR (by linarith)
  have hJq : max μ j0' + 5 * ρ + 3 ≤ 2 * (min μ j0' - 2 * ρ) := by
    have hR : ((max μ j0' : ℕ) : ℝ) + 9 * (ρ : ℝ) + 3 ≤ 2 * ((min μ j0' : ℕ) : ℝ) := by linarith
    have hN : max μ j0' + 9 * ρ + 3 ≤ 2 * min μ j0' := by exact_mod_cast hR
    omega
  have hJK1 : 2 * (max μ j0' + 2 * ρ + 2 - (min μ j0' - 2 * ρ)) + 3 * ρ ≤ ν := by
    have hR : 2 * (((max μ j0' : ℕ) : ℝ) - ((min μ j0' : ℕ) : ℝ)) + 11 * (ρ : ℝ) + 4 ≤ (ν : ℝ) := by linarith
    have hN : 2 * (max μ j0' - min μ j0') + 11 * ρ + 4 ≤ ν := by
      have h1 : ((max μ j0' - min μ j0' : ℕ) : ℝ) = ((max μ j0' : ℕ) : ℝ) - ((min μ j0' : ℕ) : ℝ) :=
        Nat.cast_sub (min_le_max)
      rw [← h1] at hR; exact_mod_cast hR
    omega
  have hμ2_a' : max μ j0' + 2 * ρ + 2 ≤ a' := by
    have hR : ((max μ j0' : ℕ) : ℝ) + 2 * (ρ : ℝ) + 2 ≤ (a' : ℝ) := by linarith
    exact_mod_cast hR
  have hbox := midband_typeII_box L n a' ρ ν μ j0' j1' x ϑ α β Bs (by omega) hρ hμ_ge hj0_ge
    hj'_sub (by omega) hcase hJq hJK1 hμ2_a' (hμ2_a'.trans ha'_hi) (by omega) hxn
    hBs_lo hBs_hi hBs_gap hBs_tr
  -- Bound `K * M ≤ n`, `M2 * K2`, `M2^2 * K4`, and the two decay factors!
  set M2 := ∑ m ∈ Ioc M (2 * M), ‖β m‖ ^ 2
  set K2 := ∑ k ∈ Ioc K (2 * K), ‖α k‖ ^ 2
  set K4 := ∑ k ∈ Ioc K (2 * K), ‖α k‖ ^ 4
  have hM2nn : 0 ≤ M2 := sum_nonneg fun _ _ => sq_nonneg _
  have hK2nn : 0 ≤ K2 := sum_nonneg fun _ _ => sq_nonneg _
  have hK4nn : 0 ≤ K4 := sum_nonneg fun _ _ => by positivity
  have hKM_le_n : (K : ℝ) * (M : ℝ) ≤ (n : ℝ) := by
    have h1 : K * M = 2 ^ (ν + μ - 2) := by simp only [K, M, ← pow_add]; congr 1; omega
    have h2 : 2 ^ (ν + μ - 2) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (h1.le.trans (h2.trans hn.1))
  have hF1 : ((K : ℝ) * (M : ℝ) * M2 * K2) ^ (1 / 2 : ℝ) ≤ 2 * (n : ℝ) * (L : ℝ) ^ 2 := by
    have h1 : (K : ℝ) * (M : ℝ) * M2 * K2 ≤ (2 * (K : ℝ) * (M : ℝ) * (L : ℝ) ^ 2) ^ 2 := by
      have hMK2' : M2 * K2 ≤ 4 * (M : ℝ) * (K : ℝ) * (L : ℝ) ^ 4 := by simpa [K, M, M2, K2] using hMK2
      have := mul_le_mul_of_nonneg_left hMK2' (show 0 ≤ (K : ℝ) * (M : ℝ) by positivity)
      linarith
    calc _ ≤ ((2 * (K : ℝ) * (M : ℝ) * (L : ℝ) ^ 2) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = 2 * ((K : ℝ) * (M : ℝ)) * (L : ℝ) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]; ring
      _ ≤ 2 * (n : ℝ) * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKM_le_n (by norm_num)) (by positivity)
  have hF2 : ((K : ℝ) ^ 3 * (M : ℝ) ^ 2 * M2 ^ 2 * K4) ^ (1 / 4 : ℝ) ≤ 2 * (n : ℝ) * (L : ℝ) ^ (17 / 4 : ℝ) := by
    have h1 : (K : ℝ) ^ 3 * (M : ℝ) ^ 2 * M2 ^ 2 * K4 ≤ (2 * (K : ℝ) * (M : ℝ) * (L : ℝ) ^ (17 / 4 : ℝ)) ^ 4 := by
      have hL17 : ((L : ℝ) ^ (17 / 4 : ℝ)) ^ 4 = (L : ℝ) ^ 17 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hMK4' : M2 ^ 2 * K4 ≤ 4 * (M : ℝ) ^ 2 * (K : ℝ) * (L : ℝ) ^ 17 := by simpa [K, M, M2, K4] using hMK4
      have h2 := mul_le_mul_of_nonneg_left hMK4' (show 0 ≤ (K : ℝ) ^ 3 * (M : ℝ) ^ 2 by positivity)
      have h3 : (2 * (K : ℝ) * (M : ℝ) * (L : ℝ) ^ (17 / 4 : ℝ)) ^ 4 = 16 * (K : ℝ) ^ 4 * (M : ℝ) ^ 4 * (L : ℝ) ^ 17 := by
        rw [mul_pow, mul_pow, mul_pow, hL17]; ring
      linarith [show 0 ≤ (K : ℝ) ^ 4 * (M : ℝ) ^ 4 * (L : ℝ) ^ 17 by positivity]
    calc _ ≤ ((2 * (K : ℝ) * (M : ℝ) * (L : ℝ) ^ (17 / 4 : ℝ)) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = 2 * ((K : ℝ) * (M : ℝ)) * (L : ℝ) ^ (17 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]; ring
      _ ≤ 2 * (n : ℝ) * (L : ℝ) ^ (17 / 4 : ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKM_le_n (by norm_num)) (by positivity)
  -- Bound `(1 - 2^(-35))^((Bs.card - 1)/4) ≤ exp(-2^(-42) * (ln L)^8)`
  have hBs_exp : (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ ((Bs.card - 1 : ℕ) / (4 : ℝ)) ≤
      Real.exp (-((2 : ℝ) ^ (-42 : ℤ) * Real.log L ^ k_K0)) := by
    have hbase : 1 - (2 : ℝ) ^ (-35 : ℤ) ≤ Real.exp (-((2 : ℝ) ^ (-35 : ℤ))) := by
      linarith [Real.add_one_le_exp (-((2 : ℝ) ^ (-35 : ℤ)))]
    have hBs_ge : Real.log L ^ k_K0 / 32 ≤ ((Bs.card - 1 : ℕ) : ℝ) := by
      have h1 : Real.log L ^ k_K0 ≤ 24 * (Bs.card : ℝ) + 22 := hK0.trans (by exact_mod_cast hBs_card)
      have hBs1 : 1 ≤ Bs.card := by
        have : (1 : ℝ) ≤ (Bs.card : ℝ) := by linarith
        exact_mod_cast this
      rw [Nat.cast_sub hBs1]; push_cast; linarith
    calc (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ ((Bs.card - 1 : ℕ) / (4 : ℝ))
        ≤ (Real.exp (-((2 : ℝ) ^ (-35 : ℤ)))) ^ ((Bs.card - 1 : ℕ) / (4 : ℝ)) :=
          Real.rpow_le_rpow (by rw [zpow_neg]; norm_num) hbase (by positivity)
      _ = Real.exp (-((2 : ℝ) ^ (-35 : ℤ)) * (((Bs.card - 1 : ℕ) : ℝ) / 4)) := by rw [← Real.exp_mul]
      _ ≤ Real.exp (-((2 : ℝ) ^ (-42 : ℤ) * Real.log L ^ k_K0)) := by
          apply Real.exp_le_exp.2
          have h35 : (2 : ℝ) ^ (-35 : ℤ) = 128 * (2 : ℝ) ^ (-42 : ℤ) := by norm_num
          rw [h35]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-42 : ℤ) by positivity]
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by linarith
  have hL_6 : (L : ℝ) ^ (37 / 8 : ℝ) ≤ (L : ℝ) ^ (6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hL_26 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ (6 : ℝ) := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hL_176 : (L : ℝ) ^ (17 / 4 : ℝ) ≤ (L : ℝ) ^ (6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hL17_38 : (L : ℝ) ^ (17 / 4 : ℝ) * (L : ℝ) ^ (3 / 8 : ℝ) = (L : ℝ) ^ (37 / 8 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
  have hρ_le : (2 : ℝ) ^ (-(ρ : ℝ) / 2) ≤ (2 : ℝ) ^ (-(ρ : ℝ) / 8) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) ρ])
  have hE1' : (L : ℝ) ^ (6 : ℝ) * Real.exp (-((2 : ℝ) ^ (-42 : ℤ) * Real.log L ^ k_K0)) ≤ Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have : (L : ℝ) ^ (6 : ℝ) * Real.exp (-((2 : ℝ) ^ (-42 : ℤ) * Real.log L ^ k_K0)) * (L : ℝ) ^ 4 =
        (L : ℝ) ^ 10 * Real.exp (-((2 : ℝ) ^ (-42 : ℤ) * Real.log L ^ k_K0)) := by
      rw [show (L : ℝ) ^ (6 : ℝ) = (L : ℝ) ^ 6 by norm_cast]; ring
    rw [this]; exact hE1
  have hE2' : (L : ℝ) ^ (6 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 8) ≤ Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have : (L : ℝ) ^ (6 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 8) * (L : ℝ) ^ 4 = (L : ℝ) ^ 10 * (2 : ℝ) ^ (-(ρ : ℝ) / 8) := by
      rw [show (L : ℝ) ^ (6 : ℝ) = (L : ℝ) ^ 6 by norm_cast]; ring
    rw [this]; exact hE2
  refine hbox.trans ?_
  have ht1 : 2 * ((K : ℝ) * (M : ℝ) * M2 * K2) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) ≤
      4 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 4 := by
    calc _ ≤ 2 * (2 * (n : ℝ) * (L : ℝ) ^ 2) * (2 : ℝ) ^ (-(ρ : ℝ) / 8) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hF1 (by norm_num)) hρ_le (by positivity) (by positivity)
      _ ≤ 4 * (n : ℝ) * ((L : ℝ) ^ (6 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 8)) := by
          have := mul_le_mul_of_nonneg_right hL_26 (show 0 ≤ (2 : ℝ) ^ (-(ρ : ℝ) / 8) by positivity)
          have := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 * (n : ℝ) by positivity); linarith
      _ ≤ 4 * (n : ℝ) * (Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hE2' (by positivity)
      _ = _ := by ring
  have ht2 : 13 * ((K : ℝ) ^ 3 * (M : ℝ) ^ 2 * M2 ^ 2 * K4) ^ (1 / 4 : ℝ) *
        ((1 - (2 : ℝ) ^ (-35 : ℤ)) ^ ((Bs.card - 1 : ℕ) / (4 : ℝ)) + (L : ℝ) ^ (3 / 8 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 8)) ≤
      52 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 4 := by
    calc _ ≤ 13 * (2 * (n : ℝ) * (L : ℝ) ^ (17 / 4 : ℝ)) *
            (Real.exp (-((2 : ℝ) ^ (-42 : ℤ) * Real.log L ^ k_K0)) + (L : ℝ) ^ (3 / 8 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 8)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hF2 (by norm_num)) (add_le_add hBs_exp le_rfl)
            (add_nonneg (Real.rpow_nonneg (by rw [zpow_neg]; norm_num) _) (by positivity)) (by positivity)
      _ = 26 * (n : ℝ) * ((L : ℝ) ^ (17 / 4 : ℝ) * Real.exp (-((2 : ℝ) ^ (-42 : ℤ) * Real.log L ^ k_K0))) +
          26 * (n : ℝ) * (((L : ℝ) ^ (17 / 4 : ℝ) * (L : ℝ) ^ (3 / 8 : ℝ)) * (2 : ℝ) ^ (-(ρ : ℝ) / 8)) := by ring
      _ ≤ 26 * (n : ℝ) * ((L : ℝ) ^ (6 : ℝ) * Real.exp (-((2 : ℝ) ^ (-42 : ℤ) * Real.log L ^ k_K0))) +
          26 * (n : ℝ) * ((L : ℝ) ^ (6 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 8)) := by
          rw [hL17_38]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL_176 (by positivity)) (by positivity))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL_6 (by positivity)) (by positivity))
      _ ≤ 26 * (n : ℝ) * (Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 4) +
          26 * (n : ℝ) * (Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 4) :=
          add_le_add (mul_le_mul_of_nonneg_left hE1' (by positivity)) (mul_le_mul_of_nonneg_left hE2' (by positivity))
      _ = _ := by ring
  refine (add_le_add ht1 ht2).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) by positivity]) (by positivity)



/-! ## Part 2: Unified explicit-threshold `Flo` exponential decay -/

set_option maxHeartbeats 2400000 in
/-- Unified explicit-threshold `Flo` exponential decay for `ln L ≥ 2.30 × 10⁸`. -/
theorem flo_decay_explicit {k_ρ k_K0 k_dec L n a' : ℕ}
    (hlogL : 230 * 10 ^ 6 ≤ Real.log L)
    (hn : InRange n L)
    (hk_ρ1 : 1 ≤ k_ρ) (hk_ρ10 : k_ρ ≤ 10)
    (hk_dec7 : 7 ≤ k_dec) (hk_dec10 : k_dec ≤ 10)
    (_hk_K015 : k_K0 ≤ 15)
    (hK0_dom : 5 * Real.log L ^ k_dec ≤ (2 : ℝ) ^ (-42 : ℤ) * Real.log L ^ k_K0)
    (hTj : Real.log L ^ (k_ρ + k_K0) ≤ (Tj n L (0.26 * (L : ℝ)) ((L : ℝ) / 2) : ℝ))
    (ha'_lo : (L : ℝ) / 2 + 2 * (⌊(L : ℝ) / Real.log L ^ k_ρ⌋₊ : ℝ) + 4 < (a' : ℝ))
    (ha'_hi : a' ≤ L)
    (ϑ : ℝ) :
    ‖∑ x ∈ Ico 1 n, (Λ x : ℂ) * D8RowMidband2.Flo n a' x *
        Complex.exp (2 * Real.pi * Complex.I * (ϑ * x))‖ ≤
      200 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := by
  have hLpos := L_pos_of_log_ge hlogL
  have hbigL := exp_ge_x25 hlogL
  have hlog_pos : (230 * 10 ^ 6 : ℝ) ≤ Real.log L := hlogL
  have hx1 : (1 : ℝ) ≤ Real.log L := by linarith
  have h1x25 : (1 : ℝ) ≤ Real.log L ^ 25 := one_le_pow₀ hx1 (n := 25)
  have hL1000 : 10000 ≤ L := by
    have : (10000 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hρ_pow_le25 : Real.log L ^ k_ρ ≤ Real.log L ^ 25 := pow_le_pow_right₀ hx1 (by omega)
  have hdec_pow_le25 : Real.log L ^ k_dec ≤ Real.log L ^ 25 := pow_le_pow_right₀ hx1 (by omega)
  have hsum_pow_le25 : Real.log L ^ (k_ρ + k_dec) ≤ Real.log L ^ 25 := pow_le_pow_right₀ hx1 (by omega)
  have hρ_hi : (⌊(L : ℝ) / Real.log L ^ k_ρ⌋₊ : ℝ) ≤ (L : ℝ) / Real.log L ^ k_ρ := Nat.floor_le (by positivity)
  have hdiv_ge : (1000 : ℝ) ≤ (L : ℝ) / Real.log L ^ k_ρ := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hρ_lo : (L : ℝ) / (2 * Real.log L ^ k_ρ) ≤ (⌊(L : ℝ) / Real.log L ^ k_ρ⌋₊ : ℝ) := by
    have h1 : (L : ℝ) / Real.log L ^ k_ρ - 1 ≤ (⌊(L : ℝ) / Real.log L ^ k_ρ⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((L : ℝ) / Real.log L ^ k_ρ)]
    have h2 : (L : ℝ) / (2 * Real.log L ^ k_ρ) = (L : ℝ) / Real.log L ^ k_ρ / 2 := by ring
    linarith
  have hρ24 : 24 ≤ ⌊(L : ℝ) / Real.log L ^ k_ρ⌋₊ := by
    have : (24 : ℝ) ≤ (⌊(L : ℝ) / Real.log L ^ k_ρ⌋₊ : ℝ) := by
      have hhalf : (L : ℝ) / (2 * Real.log L ^ k_ρ) = (L : ℝ) / Real.log L ^ k_ρ / 2 := by ring
      linarith
    exact_mod_cast this
  have hτ_lo : 20 * Real.log L ^ k_dec ≤ (⌈20 * Real.log L ^ k_dec⌉₊ : ℝ) := Nat.le_ceil _
  have hτ_hi : (⌈20 * Real.log L ^ k_dec⌉₊ : ℝ) ≤ 20 * Real.log L ^ k_dec + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h100_dec : 200 * Real.log L ^ k_dec * Real.log L ^ k_ρ ≤ (L : ℝ) := by
    rw [mul_assoc, ← pow_add, add_comm k_dec k_ρ]; nlinarith
  have hτ_le_ρ : (⌈20 * Real.log L ^ k_dec⌉₊ : ℝ) ≤ (⌊(L : ℝ) / Real.log L ^ k_ρ⌋₊ : ℝ) := by
    have h1 : 20 * Real.log L ^ k_dec + 1 ≤ (L : ℝ) / (2 * Real.log L ^ k_ρ) := by
      rw [le_div_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ Real.log L ^ k_dec := one_le_pow₀ hx1 (n := k_dec)
      nlinarith
    linarith
  have h100ρ : 2000 * ⌊(L : ℝ) / Real.log L ^ k_ρ⌋₊ + 200 * ⌈20 * Real.log L ^ k_dec⌉₊ + 2000 ≤ L := by
    have hkρ_ge : (10000 : ℝ) ≤ Real.log L ^ k_ρ := by
      have : Real.log L ≤ Real.log L ^ k_ρ := by simpa using pow_le_pow_right₀ hx1 hk_ρ1
      linarith
    have hρ_small : (⌊(L : ℝ) / Real.log L ^ k_ρ⌋₊ : ℝ) ≤ (L : ℝ) / 10000 :=
      hρ_hi.trans (div_le_div_of_nonneg_left hLpos.le (by norm_num) hkρ_ge)
    have hR : 2000 * (⌊(L : ℝ) / Real.log L ^ k_ρ⌋₊ : ℝ) + 200 * (⌈20 * Real.log L ^ k_dec⌉₊ : ℝ) + 2000 ≤ (L : ℝ) := by
      nlinarith [one_le_pow₀ hx1 (n := k_dec)]
    exact_mod_cast hR
  have huL_hi : (⌊0.255 * (L : ℝ)⌋₊ : ℝ) ≤ 0.255 * (L : ℝ) := Nat.floor_le (by positivity)
  have huL_lo : 0.255 * (L : ℝ) - 1 ≤ (⌊0.255 * (L : ℝ)⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (0.255 * (L : ℝ))]
  have h7L : 1000 * Real.log L ^ k_dec + 500 ≤ (L : ℝ) := by nlinarith
  have hlog10 : (L : ℝ) ^ 10 = Real.exp (10 * Real.log L) := by
    rw [show (10 : ℝ) * Real.log L = Real.log L * ((10 : ℕ) : ℝ) by push_cast; ring,
      Real.exp_mul, Real.exp_log hLpos, Real.rpow_natCast]
  have hlog_le_dec : 10 * Real.log L ≤ Real.log L ^ k_dec := by
    have h2 : Real.log L ^ 2 ≤ Real.log L ^ k_dec := pow_le_pow_right₀ hx1 (by omega)
    nlinarith
  have hlog2_ge : (0.6 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hE1 : (L : ℝ) ^ 10 * Real.exp (-((2 : ℝ) ^ (-42 : ℤ) * Real.log L ^ k_K0)) ≤ Real.exp (-4 * Real.log L ^ k_dec) := by
    rw [hlog10, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
  have hE2 : (L : ℝ) ^ 10 * (2 : ℝ) ^ (-(⌊(L : ℝ) / Real.log L ^ k_ρ⌋₊ : ℝ) / 8) ≤ Real.exp (-4 * Real.log L ^ k_dec) := by
    rw [hlog10, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hρ_big : 100 * Real.log L ^ k_dec ≤ (⌊(L : ℝ) / Real.log L ^ k_ρ⌋₊ : ℝ) := by
      have : 100 * Real.log L ^ k_dec ≤ (L : ℝ) / (2 * Real.log L ^ k_ρ) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    nlinarith [pow_nonneg (show 0 ≤ Real.log (L : ℝ) by linarith) k_dec]
  have hE3 : (L : ℝ) ^ 10 * (2 : ℝ) ^ (-(⌈20 * Real.log L ^ k_dec⌉₊ : ℝ) / 2) ≤ Real.exp (-4 * Real.log L ^ k_dec) := by
    rw [hlog10, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [pow_nonneg (show 0 ≤ Real.log (L : ℝ) by linarith) k_dec]
  have hE4 : (L : ℝ) ^ 10 * (2 : ℝ) ^ (-(0.10 : ℝ) * (L : ℝ)) ≤ Real.exp (-4 * Real.log L ^ k_dec) := by
    rw [hlog10, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [pow_nonneg (show 0 ≤ Real.log (L : ℝ) by linarith) k_dec]
  have hlog8 : (10000 : ℝ) ≤ Real.log L ^ k_K0 := by
    have h5 : (5 : ℝ) ≤ Real.log L ^ k_dec := by
      have : Real.log L ≤ Real.log L ^ k_dec := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ k_dec by omega)
      linarith
    have : 5 * (5 : ℝ) ≤ (2 : ℝ) ^ (-42 : ℤ) * Real.log L ^ k_K0 := by linarith
    have h42 : (2 : ℝ) ^ (-42 : ℤ) = 1 / (2 : ℝ) ^ 42 := by norm_num
    rw [h42] at this
    nlinarith
  set ρ := ⌊(L : ℝ) / Real.log L ^ k_ρ⌋₊
  set uL := ⌊0.255 * (L : ℝ)⌋₊
  set U := 2 ^ uL
  set τ := ⌈20 * Real.log L ^ k_dec⌉₊
  set x := n - 1
  have hLr : (10000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1000
  have hn_pos : 2 ≤ n := by
    have : 2 ^ 1 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hn.1; omega
  have hx_lt : x < 2 ^ L := by have := hn.2; omega
  have hx_le : x ≤ 2 ^ L := hx_lt.le
  have hU1 : 1 ≤ U := Nat.one_le_two_pow
  have huL_lt_L : uL + 10 ≤ L - 1 := by
    have : (uL : ℝ) + 10 ≤ ((L - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; linarith
    exact_mod_cast this
  have hU_le_x : U ≤ x := by
    have h1 : 2 ^ uL * 2 ≤ 2 ^ (L - 1) := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hn.1; omega
  -- Stage 2: find a window `W = [j0, j1) ⊆ [⌈0.26 L⌉, ⌈L/2⌉)` with `≥ (ln L)^8` transitions
  set A0 := ⌈0.26 * (L : ℝ)⌉₊
  set B0 := ⌈(L : ℝ) / 2⌉₊
  have hAB : A0 ≤ B0 := Nat.ceil_mono (by linarith)
  have hTT_eq : TT n A0 B0 = Tj n L (0.26 * L) ((L : ℝ) / 2) := TT_eq_Tj n L (by linarith)
  obtain ⟨j0, j1, hj0A, hj01, hj1B, hj_len, hwin⟩ := stage2_window n A0 B0 ρ (by omega) hAB
  have hK0 : Real.log L ^ k_K0 ≤ (((Ico j0 j1).filter (fun j => bit n j ≠ bit n (j + 1))).card : ℝ) := by
    set Mw := (B0 - A0) / ρ + 1
    have hlog5_pos : (0 : ℝ) < Real.log L ^ k_ρ := by
      have : (0 : ℝ) < Real.log L := by linarith
      positivity
    have hMw_le : (Mw : ℝ) ≤ Real.log L ^ k_ρ := by
      have hB0 : (B0 : ℝ) ≤ (L : ℝ) / 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hA0 : 0.26 * (L : ℝ) ≤ (A0 : ℝ) := Nat.le_ceil _
      have hdiv : (((B0 - A0) / ρ : ℕ) : ℝ) ≤ ((B0 - A0 : ℕ) : ℝ) / (ρ : ℝ) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self (B0 - A0) ρ
      have hBA : ((B0 - A0 : ℕ) : ℝ) ≤ 0.24 * (L : ℝ) + 1 := by rw [Nat.cast_sub hAB]; linarith
      have hdiv2 : ((B0 - A0 : ℕ) : ℝ) / (ρ : ℝ) ≤ (0.24 * (L : ℝ) + 1) / ((L : ℝ) / (2 * Real.log L ^ k_ρ)) :=
        div_le_div₀ (by positivity) hBA (by positivity) hρ_lo
      have hsimp : (0.24 * (L : ℝ) + 1) / ((L : ℝ) / (2 * Real.log L ^ k_ρ)) =
          (0.48 + 2 / (L : ℝ)) * Real.log L ^ k_ρ := by field_simp; ring
      have h2L : 2 / (L : ℝ) ≤ 0.02 := by rw [div_le_iff₀ (by positivity)]; linarith
      have hlog5_ge : (2 : ℝ) ≤ Real.log L ^ k_ρ := by
        have hlog_ge2 : (2 : ℝ) ≤ Real.log L := by
          by_contra hlt; push Not at hlt
          linarith
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (2 : ℝ) ^ k_ρ := pow_le_pow_right₀ (by norm_num) hk_ρ1
          _ ≤ Real.log L ^ k_ρ := pow_le_pow_left₀ (by norm_num) hlog_ge2 k_ρ
      have hMwR : (Mw : ℝ) = (((B0 - A0) / ρ : ℕ) : ℝ) + 1 := by simp only [Mw]; push_cast; ring
      rw [hsimp] at hdiv2; rw [hMwR]; nlinarith [hlog5_pos]
    have hTj' : Real.log L ^ (k_ρ + k_K0) ≤ (TT n A0 B0 : ℝ) := by rw [hTT_eq]; linarith
    have hwinR : (TT n A0 B0 : ℝ) ≤ (Mw : ℝ) * (((Ico j0 j1).filter (fun j => bit n j ≠ bit n (j + 1))).card : ℝ) := by
      exact_mod_cast hwin
    have hmul : Real.log L ^ k_ρ * Real.log L ^ k_K0 ≤
        Real.log L ^ k_ρ * (((Ico j0 j1).filter (fun j => bit n j ≠ bit n (j + 1))).card : ℝ) := by
      calc Real.log L ^ k_ρ * Real.log L ^ k_K0 = Real.log L ^ (k_ρ + k_K0) := (pow_add _ _ _).symm
        _ ≤ (Mw : ℝ) * (((Ico j0 j1).filter (fun j => bit n j ≠ bit n (j + 1))).card : ℝ) := hTj'.trans hwinR
        _ ≤ Real.log L ^ k_ρ * (((Ico j0 j1).filter (fun j => bit n j ≠ bit n (j + 1))).card : ℝ) :=
            mul_le_mul_of_nonneg_right hMw_le (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_left hmul hlog5_pos
  -- Rewrite the goal sum as `∑ m ∈ Icc 1 x, (Λ m : ℂ) * f m` and apply `vaughan_split_Icc`
  set f : ℕ → ℂ := fun m => Flo n a' m * eC (ϑ * (m : ℝ))
  have hf1 : ∀ m, ‖f m‖ ≤ 1 := fun m => by
    simp only [f, Flo, norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_eC, mul_one, le_refl]
  have hgoal_eq : ∑ m ∈ Ico 1 n, (Λ m : ℂ) * Flo n a' m * Complex.exp (2 * Real.pi * Complex.I * (ϑ * m)) =
      ∑ m ∈ Icc 1 x, (Λ m : ℂ) * f m := by
    have hset : Ico 1 n = Icc 1 x := by ext m; simp only [mem_Ico, mem_Icc]; omega
    rw [hset]; apply sum_congr rfl; intro m _; simp only [f, eC]; push_cast; ring
  rw [hgoal_eq]
  let F : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then Λ m else 0, by simp⟩
  let G : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then (moebius m : ℝ) else 0, by simp⟩
  let cGF : ℕ → ℝ := fun a => (G * F) a
  let apr : ℕ → ℝ := fun a => (((moebius : ArithmeticFunction ℝ) - G) * (zeta : ArithmeticFunction ℝ)) a
  have hVsplit := vaughan_split_Icc x U hU1 hU_le_x f
  -- Extract 12-separated blocks `BsI` on `[j0, j1)` for Type I
  obtain ⟨BsI, hBsI_lo, hBsI_hi, hBsI_gap, hBsI_tr, hBsI_card⟩ := extract_blocks12 n j0 j1
  have hBsI_exp : (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (BsI.card / 2) ≤ Real.exp (-((2 : ℝ) ^ (-42 : ℤ) * Real.log L ^ k_K0)) := by
    have hbase : 1 - (2 : ℝ) ^ (-23 : ℤ) ≤ Real.exp (-((2 : ℝ) ^ (-23 : ℤ))) := by
      linarith [Real.add_one_le_exp (-((2 : ℝ) ^ (-23 : ℤ)))]
    have hge : Real.log L ^ k_K0 / 32 ≤ ((BsI.card / 2 : ℕ) : ℝ) := by
      have h1 : Real.log L ^ k_K0 ≤ 12 * (BsI.card : ℝ) + 11 := hK0.trans (by exact_mod_cast hBsI_card)
      have h2 : BsI.card ≤ 2 * (BsI.card / 2) + 1 := by omega
      have h2R : (BsI.card : ℝ) ≤ 2 * ((BsI.card / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
      linarith
    calc (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (BsI.card / 2)
        ≤ (Real.exp (-((2 : ℝ) ^ (-23 : ℤ)))) ^ (BsI.card / 2) :=
          pow_le_pow_left₀ (by rw [zpow_neg]; norm_num) hbase _
      _ = Real.exp (((BsI.card / 2 : ℕ) : ℝ) * -((2 : ℝ) ^ (-23 : ℤ))) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp (-((2 : ℝ) ^ (-42 : ℤ) * Real.log L ^ k_K0)) := by
          apply Real.exp_le_exp.2
          have h23 : (2 : ℝ) ^ (-23 : ℤ) = 524288 * (2 : ℝ) ^ (-42 : ℤ) := by norm_num
          rw [h23]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-42 : ℤ) by positivity]
  have huL_le_j0 : uL ≤ j0 := by
    have hA0 : 0.26 * (L : ℝ) ≤ (A0 : ℝ) := Nat.le_ceil _
    have hj0A' : (A0 : ℝ) ≤ (j0 : ℝ) := by exact_mod_cast hj0A
    have h1 : (uL : ℝ) ≤ (j0 : ℝ) := by linarith
    exact_mod_cast h1
  have ha'_lo' : (L : ℝ) / 2 + 2 * (ρ : ℝ) + 4 < (a' : ℝ) := ha'_lo
  have ha'_j0 : j0 + 2 * ρ + 4 ≤ a' := by
    by_cases hLpar : Even L
    · obtain ⟨k, hLk⟩ := hLpar
      have hB0 : B0 = k := by
        simp only [B0, hLk]; rw [show ((k + k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring, Nat.ceil_natCast]
      have ha'k : k + 2 * ρ + 4 < a' := by
        have hLR : (L : ℝ) = (k : ℝ) + (k : ℝ) := by exact_mod_cast hLk
        have : ((k + 2 * ρ + 4 : ℕ) : ℝ) < (a' : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    · rw [Nat.not_even_iff_odd] at hLpar
      obtain ⟨k, hLk⟩ := hLpar
      have hB0 : B0 = k + 1 := by
        simp only [B0, hLk]
        apply (Nat.ceil_eq_iff (by omega)).2
        push_cast; constructor <;> linarith
      have ha'k : k + 1 + 2 * ρ + 4 ≤ a' := by
        have hLR : (L : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hLk
        have : ((k + 2 * ρ + 4 : ℕ) : ℝ) < (a' : ℝ) := by push_cast; linarith
        have hN : k + 2 * ρ + 4 < a' := by exact_mod_cast this
        omega
      omega
  -- Common Type I sum bound: `∑_{m=1}^U M(m, x/m) ≤ 12 * n * exp(-4 * (ln L)^7) / L^2`
  set lam0 := j0 + 2 * ρ + 4
  have hlam0_le : (lam0 : ℝ) ≤ (L : ℝ) / 2 + 2 * (ρ : ℝ) + 5 := by
    have h1 : (j0 : ℝ) ≤ (L : ℝ) / 2 + 1 :=
      (by exact_mod_cast (hj01.trans hj1B) : (j0 : ℝ) ≤ (B0 : ℝ)).trans (Nat.ceil_lt_add_one (by positivity)).le
    simp only [lam0]; push_cast; linarith
  have hU_lam0 : (U : ℝ) * (2 : ℝ) ^ lam0 ≤ (n : ℝ) * (2 : ℝ) ^ (-(0.20 : ℝ) * (L : ℝ)) := by
    have hn_ge : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hUR : (U : ℝ) * (2 : ℝ) ^ lam0 = (2 : ℝ) ^ ((uL : ℝ) + (lam0 : ℝ)) := by
      simp only [U]; push_cast; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    rw [hUR]
    have h100ρR : 2000 * (ρ : ℝ) + 200 * (τ : ℝ) + 2000 ≤ (L : ℝ) := by exact_mod_cast h100ρ
    have hexp : (uL : ℝ) + (lam0 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) + -(0.20 : ℝ) * (L : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    calc (2 : ℝ) ^ ((uL : ℝ) + (lam0 : ℝ))
        ≤ (2 : ℝ) ^ (((L - 1 : ℕ) : ℝ) + -(0.20 : ℝ) * (L : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (2 : ℝ) ^ (L - 1) * (2 : ℝ) ^ (-(0.20 : ℝ) * (L : ℝ)) := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
      _ ≤ (n : ℝ) * (2 : ℝ) ^ (-(0.20 : ℝ) * (L : ℝ)) := mul_le_mul_of_nonneg_right hn_ge (by positivity)
  have hTypeI_tot : ∑ m ∈ Icc 1 U,
        (2 * ((x / m : ℕ) : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) +
         3 * Real.sqrt (((x / m : ℕ) : ℝ) * (2 : ℝ) ^ lam0) +
         2 * (2 : ℝ) ^ lam0 +
         2 * ((x / m : ℕ) : ℝ) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (BsI.card / 2)) ≤
      12 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 2 := by
    have hdiv_le : ∀ m : ℕ, ((x / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
      intro m; by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [le_div_iff₀ (by positivity : (0 : ℝ) < m)]
        exact_mod_cast (Nat.div_mul_le_self x m).trans (Nat.sub_le n 1)
    have hsum_inv : ∑ m ∈ Icc 1 U, (1 : ℝ) / (m : ℝ) ≤ (L : ℝ) :=
      (sum_inv_Icc_two_pow_le uL).trans (by exact_mod_cast (by omega : uL + 1 ≤ L))
    have hsum_div : ∑ m ∈ Icc 1 U, ((x / m : ℕ) : ℝ) ≤ (n : ℝ) * (L : ℝ) := by
      calc _ ≤ ∑ m ∈ Icc 1 U, (n : ℝ) * ((1 : ℝ) / (m : ℝ)) :=
            sum_le_sum fun m _ => (hdiv_le m).trans (le_of_eq (by ring))
        _ = (n : ℝ) * ∑ m ∈ Icc 1 U, (1 : ℝ) / (m : ℝ) := (mul_sum _ _ _).symm
        _ ≤ (n : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_left hsum_inv (by positivity)
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by linarith
    have hL310 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 10 := pow_le_pow_right₀ hL1 (by norm_num)
    have hL210 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 10 := pow_le_pow_right₀ hL1 (by norm_num)
    have h1' : ∑ m ∈ Icc 1 U, 2 * ((x / m : ℕ) : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) ≤
        2 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 2 := by
      have hρ_le : (2 : ℝ) ^ (-(ρ : ℝ) / 2) ≤ (2 : ℝ) ^ (-(ρ : ℝ) / 8) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) ρ])
      rw [le_div_iff₀ (by positivity)]
      calc (∑ m ∈ Icc 1 U, 2 * ((x / m : ℕ) : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2)) * (L : ℝ) ^ 2
          = 2 * (∑ m ∈ Icc 1 U, ((x / m : ℕ) : ℝ)) * (L : ℝ) ^ 2 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
            rw [← sum_mul, ← mul_sum]; ring
        _ ≤ 2 * ((n : ℝ) * (L : ℝ)) * (L : ℝ) ^ 2 * (2 : ℝ) ^ (-(ρ : ℝ) / 8) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_div (by norm_num)) (by positivity))
              hρ_le (by positivity) (by positivity)
        _ = 2 * (n : ℝ) * ((L : ℝ) ^ 3 * (2 : ℝ) ^ (-(ρ : ℝ) / 8)) := by ring
        _ ≤ 2 * (n : ℝ) * ((L : ℝ) ^ 10 * (2 : ℝ) ^ (-(ρ : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL310 (by positivity)) (by positivity)
        _ ≤ 2 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := mul_le_mul_of_nonneg_left hE2 (by positivity)
    have h2' : ∑ m ∈ Icc 1 U, 3 * Real.sqrt (((x / m : ℕ) : ℝ) * (2 : ℝ) ^ lam0) ≤
        6 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 2 := by
      have hsq : ∑ m ∈ Icc 1 U, Real.sqrt (((x / m : ℕ) : ℝ) * (2 : ℝ) ^ lam0) ≤
          2 * (n : ℝ) * (2 : ℝ) ^ (-(0.10 : ℝ) * (L : ℝ)) := by
        calc _ ≤ ∑ m ∈ Icc 1 U, Real.sqrt ((n : ℝ) * (2 : ℝ) ^ lam0) * ((1 : ℝ) / Real.sqrt (m : ℝ)) := by
              apply sum_le_sum; intro m _
              have hle : ((x / m : ℕ) : ℝ) * (2 : ℝ) ^ lam0 ≤ (n : ℝ) * (2 : ℝ) ^ lam0 * ((1 : ℝ) / (m : ℝ)) := by
                calc _ ≤ ((n : ℝ) / (m : ℝ)) * (2 : ℝ) ^ lam0 := mul_le_mul_of_nonneg_right (hdiv_le m) (by positivity)
                  _ = _ := by ring
              refine (Real.sqrt_le_sqrt hle).trans (le_of_eq ?_)
              rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_one]
          _ = Real.sqrt ((n : ℝ) * (2 : ℝ) ^ lam0) * ∑ m ∈ Icc 1 U, (1 : ℝ) / Real.sqrt (m : ℝ) := (mul_sum _ _ _).symm
          _ ≤ Real.sqrt ((n : ℝ) * (2 : ℝ) ^ lam0) * (2 * Real.sqrt (U : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le U) (Real.sqrt_nonneg _)
          _ = 2 * Real.sqrt ((n : ℝ) * ((U : ℝ) * (2 : ℝ) ^ lam0)) := by
              rw [show Real.sqrt ((n : ℝ) * (2 : ℝ) ^ lam0) * (2 * Real.sqrt (U : ℝ)) =
                2 * (Real.sqrt ((n : ℝ) * (2 : ℝ) ^ lam0) * Real.sqrt (U : ℝ)) by ring,
                ← Real.sqrt_mul (by positivity)]; congr 2; ring
          _ ≤ 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) * (2 : ℝ) ^ (-(0.20 : ℝ) * (L : ℝ)))) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hU_lam0 (by positivity))) (by norm_num)
          _ = 2 * (n : ℝ) * (2 : ℝ) ^ (-(0.10 : ℝ) * (L : ℝ)) := by
              have hsq2 : ((n : ℝ) * (2 : ℝ) ^ (-(0.10 : ℝ) * (L : ℝ))) ^ 2 =
                  (n : ℝ) * ((n : ℝ) * (2 : ℝ) ^ (-(0.20 : ℝ) * (L : ℝ))) := by
                rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
                have : -(0.10 : ℝ) * (L : ℝ) * ((2 : ℕ) : ℝ) = -(0.20 : ℝ) * (L : ℝ) := by push_cast; ring
                rw [this]; ring
              rw [← hsq2, Real.sqrt_sq (by positivity)]; ring
      rw [← mul_sum, le_div_iff₀ (by positivity)]
      calc 3 * (∑ m ∈ Icc 1 U, Real.sqrt (((x / m : ℕ) : ℝ) * (2 : ℝ) ^ lam0)) * (L : ℝ) ^ 2
          ≤ 3 * (2 * (n : ℝ) * (2 : ℝ) ^ (-(0.10 : ℝ) * (L : ℝ))) * (L : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
        _ = 6 * (n : ℝ) * ((L : ℝ) ^ 2 * (2 : ℝ) ^ (-(0.10 : ℝ) * (L : ℝ))) := by ring
        _ ≤ 6 * (n : ℝ) * ((L : ℝ) ^ 10 * (2 : ℝ) ^ (-(0.10 : ℝ) * (L : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL210 (by positivity)) (by positivity)
        _ ≤ 6 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := mul_le_mul_of_nonneg_left hE4 (by positivity)
    have h3' : ∑ _m ∈ Icc 1 U, (2 : ℝ) * (2 : ℝ) ^ lam0 ≤
        2 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 2 := by
      have h20_10 : (2 : ℝ) ^ (-(0.20 : ℝ) * (L : ℝ)) ≤ (2 : ℝ) ^ (-(0.10 : ℝ) * (L : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [sum_const, Nat.card_Icc, show U + 1 - 1 = U by omega, nsmul_eq_mul, le_div_iff₀ (by positivity)]
      calc (U : ℝ) * (2 * (2 : ℝ) ^ lam0) * (L : ℝ) ^ 2
          = 2 * ((U : ℝ) * (2 : ℝ) ^ lam0) * (L : ℝ) ^ 2 := by ring
        _ ≤ 2 * ((n : ℝ) * (2 : ℝ) ^ (-(0.20 : ℝ) * (L : ℝ))) * (L : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU_lam0 (by norm_num)) (by positivity)
        _ ≤ 2 * (n : ℝ) * ((L : ℝ) ^ 10 * (2 : ℝ) ^ (-(0.10 : ℝ) * (L : ℝ))) := by
            have := mul_le_mul hL210 h20_10 (by positivity) (by positivity)
            have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * (n : ℝ) by positivity); linarith
        _ ≤ 2 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := mul_le_mul_of_nonneg_left hE4 (by positivity)
    have h4' : ∑ m ∈ Icc 1 U, 2 * ((x / m : ℕ) : ℝ) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (BsI.card / 2) ≤
        2 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc (∑ m ∈ Icc 1 U, 2 * ((x / m : ℕ) : ℝ) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (BsI.card / 2)) * (L : ℝ) ^ 2
          = 2 * (∑ m ∈ Icc 1 U, ((x / m : ℕ) : ℝ)) * (L : ℝ) ^ 2 * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (BsI.card / 2) := by
            rw [← sum_mul, ← mul_sum]; ring
        _ ≤ 2 * ((n : ℝ) * (L : ℝ)) * (L : ℝ) ^ 2 * Real.exp (-((2 : ℝ) ^ (-42 : ℤ) * Real.log L ^ k_K0)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_div (by norm_num)) (by positivity))
              hBsI_exp (pow_nonneg (by rw [zpow_neg]; norm_num) _) (by positivity)
        _ = 2 * (n : ℝ) * ((L : ℝ) ^ 3 * Real.exp (-((2 : ℝ) ^ (-42 : ℤ) * Real.log L ^ k_K0))) := by ring
        _ ≤ 2 * (n : ℝ) * ((L : ℝ) ^ 10 * Real.exp (-((2 : ℝ) ^ (-42 : ℤ) * Real.log L ^ k_K0))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL310 (by positivity)) (by positivity)
        _ ≤ 2 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := mul_le_mul_of_nonneg_left hE1 (by positivity)
    simp_rw [sum_add_distrib]
    exact (add_le_add (add_le_add (add_le_add h1' h2') h3') h4').trans (le_of_eq (by ring))
  -- Piece 1: `S_small` (`m ≤ U`)
  have hP1 : ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m‖ ≤ (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := by
    have hU_le_n : (U : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (-(0.10 : ℝ) * (L : ℝ)) := by
      have hn_ge : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
      have hUR : (U : ℝ) = (2 : ℝ) ^ (uL : ℝ) := by simp only [U, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      rw [hUR]
      have hexp : (uL : ℝ) ≤ ((L - 1 : ℕ) : ℝ) + -(0.10 : ℝ) * (L : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; linarith
      calc (2 : ℝ) ^ (uL : ℝ) ≤ (2 : ℝ) ^ (((L - 1 : ℕ) : ℝ) + -(0.10 : ℝ) * (L : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = (2 : ℝ) ^ (L - 1) * (2 : ℝ) ^ (-(0.10 : ℝ) * (L : ℝ)) := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
        _ ≤ (n : ℝ) * (2 : ℝ) ^ (-(0.10 : ℝ) * (L : ℝ)) := mul_le_mul_of_nonneg_right hn_ge (by positivity)
    have hL110 : (L : ℝ) ≤ (L : ℝ) ^ 10 := by
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by linarith
      calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (L : ℝ) ^ 10 := pow_le_pow_right₀ hL1 (by norm_num)
    calc ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m‖
        ≤ ∑ m ∈ Icc 1 U, (L : ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun m hm => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hf1 m)).trans
            (vonMangoldt_le_L ((mem_Icc.1 hm).2.trans (hU_le_x.trans hx_le))))
      _ = (U : ℝ) * (L : ℝ) := by rw [sum_const, Nat.card_Icc, show U + 1 - 1 = U by omega, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((L : ℝ) ^ 10 * (2 : ℝ) ^ (-(0.10 : ℝ) * (L : ℝ))) := by
          have := mul_le_mul hU_le_n hL110 (by positivity) (by positivity); linarith
      _ ≤ (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := mul_le_mul_of_nonneg_left hE4 (by positivity)
  -- Piece 2: `S_I1` via `typeI_bound_log`
  have hP2 : ‖∑ a ∈ Icc 1 U, ((moebius a : ℝ) : ℂ) * ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b)‖ ≤
      24 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := by
    calc _ ≤ ∑ a ∈ Icc 1 U, ‖((moebius a : ℝ) : ℂ)‖ * ‖∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b)‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun a _ => le_of_eq (norm_mul _ _))
      _ ≤ ∑ a ∈ Icc 1 U, 2 * (L : ℝ) *
            (2 * ((x / a : ℕ) : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) +
             3 * Real.sqrt (((x / a : ℕ) : ℝ) * (2 : ℝ) ^ lam0) +
             2 * (2 : ℝ) ^ lam0 +
             2 * ((x / a : ℕ) : ℝ) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (BsI.card / 2)) := by
          apply sum_le_sum; intro a ha
          have ha1 := (mem_Icc.1 ha).1; have haU := (mem_Icc.1 ha).2
          have hμ1 : ‖((moebius a : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact abs_moebius_le_one a
          have hI := typeI_bound_log n a' j0 ρ a (x / a) BsI ϑ (by omega) ha1
            (haU.trans (Nat.pow_le_pow_right (by norm_num) huL_le_j0)) ha'_j0
            ((Nat.mul_div_le x a).trans (Nat.sub_le n 1))
            hBsI_lo (fun lo hlo => (hBsI_hi lo hlo).trans (by omega)) hBsI_gap hBsI_tr
          have hlog_le : Real.log ((max (x / a) 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
            have hle : max (x / a) 1 ≤ 2 ^ L := max_le ((Nat.div_le_self x a).trans hx_le) Nat.one_le_two_pow
            have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (max (x / a) 1 : ℕ)) (by exact_mod_cast hle : ((max (x / a) 1 : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ))
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
            have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
            nlinarith
          exact (mul_le_of_le_one_left (norm_nonneg _) hμ1).trans
            (hI.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
              (add_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity)) (by positivity))
                (mul_nonneg (by positivity) (pow_nonneg (by rw [zpow_neg]; norm_num) _)))))
      _ = 2 * (L : ℝ) * ∑ a ∈ Icc 1 U, _ := (mul_sum _ _ _).symm
      _ ≤ 2 * (L : ℝ) * (12 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hTypeI_tot (by positivity)
      _ ≤ 24 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := by
          have h1 : 2 * (L : ℝ) * (12 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 2) =
              24 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) := by field_simp; ring
          rw [h1]; exact div_le_self (by positivity) (by linarith)
  -- Piece 3: `S_I2` via `typeI_bound_unit`
  have hP3 : ‖∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)‖ ≤
      12 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := by
    calc _ ≤ ∑ a ∈ Icc 1 U, ‖(cGF a : ℂ)‖ * ‖∑ b ∈ Icc 1 (x / a), f (a * b)‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun a _ => le_of_eq (norm_mul _ _))
      _ ≤ ∑ a ∈ Icc 1 U, (L : ℝ) *
            (2 * ((x / a : ℕ) : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) +
             3 * Real.sqrt (((x / a : ℕ) : ℝ) * (2 : ℝ) ^ lam0) +
             2 * (2 : ℝ) ^ lam0 +
             2 * ((x / a : ℕ) : ℝ) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (BsI.card / 2)) := by
          apply sum_le_sum; intro a ha
          have ha1 := (mem_Icc.1 ha).1; have haU := (mem_Icc.1 ha).2
          have hc : ‖(cGF a : ℂ)‖ ≤ (L : ℝ) := by rw [Complex.norm_real]; exact abs_cGF_le_L L U a (haU.trans (hU_le_x.trans hx_le))
          have hI := typeI_bound_unit n a' j0 ρ a (x / a) BsI ϑ (by omega) ha1
            (haU.trans (Nat.pow_le_pow_right (by norm_num) huL_le_j0)) ha'_j0
            ((Nat.mul_div_le x a).trans (Nat.sub_le n 1))
            hBsI_lo (fun lo hlo => (hBsI_hi lo hlo).trans (by omega)) hBsI_gap hBsI_tr
          exact mul_le_mul hc hI (norm_nonneg _) (by positivity)
      _ = (L : ℝ) * ∑ a ∈ Icc 1 U, _ := (mul_sum _ _ _).symm
      _ ≤ (L : ℝ) * (12 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hTypeI_tot (by positivity)
      _ ≤ 12 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := by
          have h1 : (L : ℝ) * (12 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 2) =
              12 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) := by field_simp
          rw [h1]; exact div_le_self (by positivity) (by linarith)
  -- Helper: dropped box bound for `μ + ν ≤ L - τ - 3`
  have hdrop_pow : ∀ μ ν : ℕ, 1 ≤ μ → 1 ≤ ν → μ + ν ≤ L - τ - 3 →
      ((2 ^ (μ - 1) : ℕ) : ℝ) * ((2 ^ (ν - 1) : ℕ) : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (-(τ : ℝ) / 2) := by
    intro μ ν hμ1 hν1 hdrop
    have hn_ge : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hAB_eq : ((2 ^ (μ - 1) : ℕ) : ℝ) * ((2 ^ (ν - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((μ + ν - 2 : ℕ) : ℝ) := by
      push_cast; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      congr 1; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hexp : ((μ + ν - 2 : ℕ) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) + -(τ : ℝ) / 2 := by
      have h1 : μ + ν - 2 + τ ≤ L - 1 := by omega
      have h1R : ((μ + ν - 2 : ℕ) : ℝ) + (τ : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith [Nat.cast_nonneg (α := ℝ) τ]
    rw [hAB_eq]
    calc (2 : ℝ) ^ ((μ + ν - 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((L - 1 : ℕ) : ℝ) + -(τ : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (2 : ℝ) ^ (L - 1) * (2 : ℝ) ^ (-(τ : ℝ) / 2) := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
      _ ≤ (n : ℝ) * (2 : ℝ) ^ (-(τ : ℝ) / 2) := mul_le_mul_of_nonneg_right hn_ge (by positivity)
  -- Piece 4: `S_II1` (`U < a ≤ U^2`)
  have hP4 : ‖∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)‖ ≤
      62 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := by
    have hrewrite : ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) =
        (∑ a ∈ Ioc U (U ^ 2), if a ≤ x then (cGF a : ℂ) * f a else 0) +
        ∑ μ ∈ Icc (uL + 1) (2 * uL), ∑ ν ∈ Icc 1 L,
          ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (cGF a : ℂ) *
            ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), f (a * b) := by
      have hper_a : ∀ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) =
          (if a ≤ x then (cGF a : ℂ) * f a else 0) +
          (cGF a : ℂ) * ∑ b ∈ (Ioc (2 ^ 0) (2 ^ L)).filter (fun b => a * b ≤ x), f (a * b) := by
        intro a ha; have ha1 : 1 ≤ a := by have := (mem_Ioc.1 ha).1; omega
        by_cases hax : a ≤ x
        · simp only [hax, ↓reduceIte]
          have hdiv1 : 1 ≤ x / a := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
          have hspl : Icc 1 (x / a) = insert 1 (Ioc 1 (x / a)) := by ext b; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
          have hflt : (Ioc (2 ^ 0) (2 ^ L)).filter (fun b => a * b ≤ x) = Ioc 1 (x / a) := by
            ext b; simp only [mem_filter, mem_Ioc, pow_zero]
            constructor
            · rintro ⟨⟨hb1, _⟩, hmul⟩; exact ⟨hb1, (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hmul)⟩
            · rintro ⟨hb1, hb2⟩
              have hmul : a * b ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).1 hb2
              exact ⟨⟨hb1, le_trans (by nlinarith) hx_le⟩, hmul⟩
          rw [hspl, sum_insert (by simp [mem_Ioc]), mul_add, mul_one, hflt]
        · simp only [hax, ↓reduceIte, zero_add]
          have hemp : (Ioc (2 ^ 0) (2 ^ L)).filter (fun b => a * b ≤ x) = ∅ := by
            rw [filter_eq_empty_iff]; intro b hb; simp only [mem_Ioc, pow_zero] at hb; nlinarith
          rw [Nat.div_eq_of_lt (by omega), hemp]; simp
      rw [sum_congr rfl hper_a, sum_add_distrib]; congr 1
      have hU2 : U ^ 2 = 2 ^ (2 * uL) := by simp only [U, ← pow_mul, mul_comm]
      rw [hU2, sum_Ioc_dyadic uL (2 * uL) (by omega)]
      apply sum_congr rfl; intro μ _
      have hdyad_b : ∀ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)),
          (cGF a : ℂ) * ∑ b ∈ (Ioc (2 ^ 0) (2 ^ L)).filter (fun b => a * b ≤ x), f (a * b) =
            ∑ ν ∈ Icc 1 L, (cGF a : ℂ) *
              ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), f (a * b) := by
        intro a _; rw [← mul_sum]; refine congrArg ((cGF a : ℂ) * ·) ?_; simp_rw [sum_filter]
        exact sum_Ioc_dyadic 0 L (by omega) (fun b => if a * b ≤ x then f (a * b) else 0)
      rw [sum_congr rfl hdyad_b, sum_comm]
    rw [hrewrite]
    have hb1_le : ‖∑ a ∈ Ioc U (U ^ 2), if a ≤ x then (cGF a : ℂ) * f a else 0‖ ≤
        (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := by
      have hU2_le_n : ((U ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (-(0.10 : ℝ) * (L : ℝ)) := by
        have hn_ge : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
        have hU2R : ((U ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ ((2 * uL : ℕ) : ℝ) := by
          rw [show U ^ 2 = 2 ^ (2 * uL) by simp only [U, ← pow_mul, mul_comm], Real.rpow_natCast]; push_cast; rfl
        rw [hU2R]
        have hexp : ((2 * uL : ℕ) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) + -(0.10 : ℝ) * (L : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; linarith
        calc (2 : ℝ) ^ ((2 * uL : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((L - 1 : ℕ) : ℝ) + -(0.10 : ℝ) * (L : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = (2 : ℝ) ^ (L - 1) * (2 : ℝ) ^ (-(0.10 : ℝ) * (L : ℝ)) := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
          _ ≤ (n : ℝ) * (2 : ℝ) ^ (-(0.10 : ℝ) * (L : ℝ)) := mul_le_mul_of_nonneg_right hn_ge (by positivity)
      have hL110 : (L : ℝ) ≤ (L : ℝ) ^ 10 := by
        calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (L : ℝ) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc _ ≤ ∑ a ∈ Ioc U (U ^ 2), (L : ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun a _ => by
            split_ifs with hax
            · rw [norm_mul, Complex.norm_real]
              exact (mul_le_of_le_one_right (abs_nonneg _) (hf1 a)).trans (abs_cGF_le_L L U a (hax.trans hx_le))
            · simp)
        _ ≤ ((U ^ 2 : ℕ) : ℝ) * (L : ℝ) := by
            rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le (U ^ 2) U) (by positivity)
        _ ≤ (n : ℝ) * ((L : ℝ) ^ 10 * (2 : ℝ) ^ (-(0.10 : ℝ) * (L : ℝ))) := by
            have := mul_le_mul hU2_le_n hL110 (by positivity) (by positivity); linarith
        _ ≤ (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := mul_le_mul_of_nonneg_left hE4 (by positivity)
    have hbox : ∀ μ ∈ Icc (uL + 1) (2 * uL), ∀ ν ∈ Icc 1 L,
        ‖∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (cGF a : ℂ) *
          ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), f (a * b)‖ ≤
          60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 4 := by
      intro μ hμ ν hν; simp only [mem_Icc] at hμ hν
      set A := 2 ^ (μ - 1); set B := 2 ^ (ν - 1)
      by_cases hdrop : μ + ν ≤ L - τ - 3
      · have hAB := hdrop_pow μ ν (by omega) (by omega) hdrop
        have hL510 : (L : ℝ) ^ 5 ≤ (L : ℝ) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
        rw [le_div_iff₀ (by positivity)]
        calc ‖∑ a ∈ Ioc A (2 * A), (cGF a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), f (a * b)‖ * (L : ℝ) ^ 4
            ≤ ((A : ℝ) * (B : ℝ) * (L : ℝ)) * (L : ℝ) ^ 4 := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              calc _ ≤ ∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), ‖f (a * b)‖ :=
                    (norm_sum_le _ _).trans (sum_le_sum fun a _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _))
                _ ≤ ∑ _a ∈ Ioc A (2 * A), (L : ℝ) * (B : ℝ) := by
                    apply sum_le_sum; intro a ha
                    have ha_le : a ≤ 2 ^ L := by
                      have : 2 * A = 2 ^ μ := by simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
                      exact (mem_Ioc.1 ha).2.trans (by rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
                    have hc : ‖(cGF a : ℂ)‖ ≤ (L : ℝ) := by rw [Complex.norm_real]; exact abs_cGF_le_L L U a ha_le
                    have hb : ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), ‖f (a * b)‖ ≤ (B : ℝ) := by
                      calc _ ≤ ∑ _b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (1 : ℝ) := sum_le_sum fun b _ => hf1 (a * b)
                        _ ≤ ((Ioc B (2 * B)).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast card_le_card (filter_subset _ _)
                        _ = (B : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast (show 2 * B - B = B by omega)
                    exact mul_le_mul hc hb (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
                _ = (A : ℝ) * (B : ℝ) * (L : ℝ) := by
                    rw [sum_const, Nat.card_Ioc, show 2 * A - A = A by omega, nsmul_eq_mul]; ring
          _ ≤ (n : ℝ) * ((L : ℝ) ^ 10 * (2 : ℝ) ^ (-(τ : ℝ) / 2)) := by
              have := mul_le_mul hAB hL510 (by positivity) (by positivity); linarith
          _ ≤ 60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := by
              have := mul_le_mul_of_nonneg_left hE3 (show 0 ≤ (n : ℝ) by positivity)
              linarith [show 0 ≤ (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) by positivity]
      · push Not at hdrop
        by_cases hhi : L + 2 ≤ μ + ν
        · have hemp : ∀ a ∈ Ioc A (2 * A), (Ioc B (2 * B)).filter (fun b => a * b ≤ x) = ∅ := by
            intro a ha; rw [filter_eq_empty_iff]; intro b hb
            have hAB : 2 ^ L ≤ A * B := by simp only [A, B, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
            have := Nat.mul_lt_mul'' (mem_Ioc.1 ha).1 (mem_Ioc.1 hb).1; omega
          have hz : ∑ a ∈ Ioc A (2 * A), (cGF a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), f (a * b) = 0 :=
            sum_eq_zero fun a ha => by rw [hemp a ha]; simp
          rw [hz, norm_zero]; positivity
        · push Not at hhi
          have hcardA : ((Ioc A (2 * A)).card : ℝ) = (A : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast (show 2 * A - A = A by omega)
          have hcardB : ((Ioc B (2 * B)).card : ℝ) = (B : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast (show 2 * B - B = B by omega)
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by linarith
          have hc2 : ∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2 ≤ (A : ℝ) * (L : ℝ) ^ 2 := by
            calc _ ≤ ∑ _a ∈ Ioc A (2 * A), (L : ℝ) ^ 2 := sum_le_sum fun a ha => by
                  have ha_le : a ≤ 2 ^ L := by
                    have : 2 * A = 2 ^ μ := by simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
                    exact (mem_Ioc.1 ha).2.trans (by rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
                  rw [Complex.norm_real]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_cGF_le_L L U a ha_le) 2
              _ = (A : ℝ) * (L : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul, hcardA]
          have hc4 : ∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 4 ≤ (A : ℝ) * (L : ℝ) ^ 4 := by
            calc _ ≤ ∑ _a ∈ Ioc A (2 * A), (L : ℝ) ^ 4 := sum_le_sum fun a ha => by
                  have ha_le : a ≤ 2 ^ L := by
                    have : 2 * A = 2 ^ μ := by simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
                    exact (mem_Ioc.1 ha).2.trans (by rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
                  rw [Complex.norm_real]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_cGF_le_L L U a ha_le) 4
              _ = (A : ℝ) * (L : ℝ) ^ 4 := by rw [sum_const, nsmul_eq_mul, hcardA]
          have h12 : ∑ _b ∈ Ioc B (2 * B), ‖(1 : ℂ)‖ ^ 2 = (B : ℝ) := by rw [sum_const, nsmul_eq_mul, norm_one, one_pow, mul_one, hcardB]
          have h14 : ∑ _b ∈ Ioc B (2 * B), ‖(1 : ℂ)‖ ^ 4 = (B : ℝ) := by rw [sum_const, nsmul_eq_mul, norm_one, one_pow, mul_one, hcardB]
          have hrew1 : ∑ a ∈ Ioc A (2 * A), (cGF a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), f (a * b) =
              ∑ a ∈ Ioc A (2 * A), (cGF a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (1 : ℂ) * f (a * b) :=
            sum_congr rfl fun a _ => congrArg ((cGF a : ℂ) * ·) (sum_congr rfl fun b _ => by ring)
          rw [hrew1]
          have hL24 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
          have hL417 : (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 17 := pow_le_pow_right₀ hL1 (by norm_num)
          have hν_lo : uL + 1 ≤ ν := by
            have : 3 * uL + τ + 10 ≤ L := by
              have : 3 * (uL : ℝ) + (τ : ℝ) + 10 ≤ (L : ℝ) := by
                have h100ρR : 2000 * (ρ : ℝ) + 200 * (τ : ℝ) + 2000 ≤ (L : ℝ) := by exact_mod_cast h100ρ
                linarith
              exact_mod_cast this
            omega
          by_cases hord : ν ≤ μ
          · -- `ν ≤ μ`: `k = a` (outer, size `A = 2^(μ-1)`), `m = b` (inner, size `B = 2^(ν-1)`)!
            have hMK2 : (∑ _b ∈ Ioc B (2 * B), ‖(1 : ℂ)‖ ^ 2) * (∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2) ≤
                4 * (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 := by
              rw [h12]; calc (B : ℝ) * _ ≤ (B : ℝ) * ((A : ℝ) * (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hc2 (by positivity)
                _ ≤ (B : ℝ) * ((A : ℝ) * (L : ℝ) ^ 4) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL24 (by positivity)) (by positivity)
                _ ≤ _ := by linarith [show 0 ≤ (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 by positivity]
            have hMK4 : (∑ _b ∈ Ioc B (2 * B), ‖(1 : ℂ)‖ ^ 2) ^ 2 * (∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 4) ≤
                4 * (B : ℝ) ^ 2 * (A : ℝ) * (L : ℝ) ^ 17 := by
              rw [h12]; calc (B : ℝ) ^ 2 * _ ≤ (B : ℝ) ^ 2 * ((A : ℝ) * (L : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hc4 (by positivity)
                _ ≤ (B : ℝ) ^ 2 * ((A : ℝ) * (L : ℝ) ^ 17) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL417 (by positivity)) (by positivity)
                _ ≤ _ := by linarith [show 0 ≤ (B : ℝ) ^ 2 * (A : ℝ) * (L : ℝ) ^ 17 by positivity]
            exact midband_typeII_box_ordered_gen k_K0 k_dec L n a' ρ τ μ ν j0 j1 x ϑ (fun a => (cGF a : ℂ)) (fun _ => (1 : ℂ))
              hL1000 hn hρ24 h100ρ hj0A hj01 hj1B hj_len hK0 hlog8 hν_lo hord (by omega) (by omega)
              ha'_lo ha'_hi (Nat.sub_le n 1) hE1 hE2 hMK2 hMK4
          · -- `μ < ν`: swap `a` and `b`!
            rw [bilinear_swap A B x (fun a => (cGF a : ℂ)) (fun _ => (1 : ℂ)) f]
            have hMK2 : (∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2) * (∑ _b ∈ Ioc B (2 * B), ‖(1 : ℂ)‖ ^ 2) ≤
                4 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by
              rw [h12]; calc _ * (B : ℝ) ≤ ((A : ℝ) * (L : ℝ) ^ 2) * (B : ℝ) := mul_le_mul_of_nonneg_right hc2 (by positivity)
                _ ≤ ((A : ℝ) * (L : ℝ) ^ 4) * (B : ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL24 (by positivity)) (by positivity)
                _ ≤ _ := by linarith [show 0 ≤ (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 by positivity]
            have hMK4 : (∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2) ^ 2 * (∑ _b ∈ Ioc B (2 * B), ‖(1 : ℂ)‖ ^ 4) ≤
                4 * (A : ℝ) ^ 2 * (B : ℝ) * (L : ℝ) ^ 17 := by
              rw [h14]
              have hc2sq := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hc2 2
              calc _ ≤ ((A : ℝ) * (L : ℝ) ^ 2) ^ 2 * (B : ℝ) := mul_le_mul_of_nonneg_right hc2sq (by positivity)
                _ = (A : ℝ) ^ 2 * (B : ℝ) * (L : ℝ) ^ 4 := by ring
                _ ≤ (A : ℝ) ^ 2 * (B : ℝ) * (L : ℝ) ^ 17 := mul_le_mul_of_nonneg_left hL417 (by positivity)
                _ ≤ _ := by linarith [show 0 ≤ (A : ℝ) ^ 2 * (B : ℝ) * (L : ℝ) ^ 17 by positivity]
            exact midband_typeII_box_ordered_gen k_K0 k_dec L n a' ρ τ ν μ j0 j1 x ϑ (fun _ => (1 : ℂ)) (fun a => (cGF a : ℂ))
              hL1000 hn hρ24 h100ρ hj0A hj01 hj1B hj_len hK0 hlog8 hμ.1 (by omega) (by omega) (by omega)
              ha'_lo ha'_hi (Nat.sub_le n 1) hE1 hE2 hMK2 hMK4
    have hsum_box : ‖∑ μ ∈ Icc (uL + 1) (2 * uL), ∑ ν ∈ Icc 1 L,
          ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (cGF a : ℂ) *
            ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), f (a * b)‖ ≤
        60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := by
      calc _ ≤ ∑ μ ∈ Icc (uL + 1) (2 * uL), ∑ ν ∈ Icc 1 L, (60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 4) :=
            (norm_sum_le _ _).trans (sum_le_sum fun μ hμ => (norm_sum_le _ _).trans (sum_le_sum fun ν hν => hbox μ hμ ν hν))
        _ = ((Icc (uL + 1) (2 * uL)).card : ℝ) * ((Icc 1 L).card : ℝ) * (60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 4) := by
            simp_rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ (L : ℝ) * (L : ℝ) * (60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 4) := by
            have hc1 : ((Icc (uL + 1) (2 * uL)).card : ℝ) ≤ (L : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * uL + 1 - (uL + 1) ≤ L)
            have hc2 : ((Icc 1 L).card : ℝ) = (L : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (show L + 1 - 1 = L by omega)
            rw [hc2]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (by positivity)) (by positivity)
        _ ≤ 60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := by
            have h1 : (L : ℝ) * (L : ℝ) * (60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 4) =
                60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 2 := by field_simp
            rw [h1]; exact div_le_self (by positivity) (by nlinarith)
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) + 60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := add_le_add hb1_le hsum_box
      _ ≤ _ := by linarith [show 0 ≤ (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) by positivity]
  -- Piece 5: `S_II2` (`U < a, b ≤ x`)
  have hP5 : ‖∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b)‖ ≤
      60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := by
    have hrewrite : ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) =
        ∑ μ ∈ Icc (uL + 1) L, ∑ ν ∈ Icc (uL + 1) L,
          ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (apr a : ℂ) *
            ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) := by
      have h1 : ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) =
          ∑ a ∈ Ioc (2 ^ uL) (2 ^ L), (apr a : ℂ) * ∑ b ∈ (Ioc (2 ^ uL) (2 ^ L)).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) := by
        rw [← sum_subset (Ioc_subset_Ioc_right hx_le)]
        · apply sum_congr rfl; intro a ha; refine congrArg ((apr a : ℂ) * ·) ?_; refine sum_congr ?_ (fun _ _ => rfl)
          ext b; simp only [mem_filter, mem_Ioc]; have ha1 : 1 ≤ a := by have := (mem_Ioc.1 ha).1; omega
          constructor
          · rintro ⟨⟨hb1, hb2⟩, hmul⟩; exact ⟨⟨hb1, hb2.trans hx_le⟩, hmul⟩
          · rintro ⟨⟨hb1, _⟩, hmul⟩; exact ⟨⟨hb1, by nlinarith⟩, hmul⟩
        · intro a ha hnot; simp only [mem_Ioc] at ha hnot
          have hxa : x < a := by omega
          have hemp : (Ioc (2 ^ uL) (2 ^ L)).filter (fun b => a * b ≤ x) = ∅ := by
            rw [filter_eq_empty_iff]; intro b hb; simp only [mem_Ioc] at hb
            have hb1 : 1 ≤ b := by omega
            nlinarith
          rw [hemp]; simp
      rw [h1, sum_Ioc_dyadic uL L (by omega)]
      apply sum_congr rfl; intro μ _
      have hdyad_b : ∀ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)),
          (apr a : ℂ) * ∑ b ∈ (Ioc (2 ^ uL) (2 ^ L)).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) =
            ∑ ν ∈ Icc (uL + 1) L, (apr a : ℂ) *
              ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) := by
        intro a _; rw [← mul_sum]; refine congrArg ((apr a : ℂ) * ·) ?_; simp_rw [sum_filter]
        exact sum_Ioc_dyadic uL L (by omega) (fun b => if a * b ≤ x then (Λ b : ℂ) * f (a * b) else 0)
      rw [sum_congr rfl hdyad_b, sum_comm]
    rw [hrewrite]
    have hbox : ∀ μ ∈ Icc (uL + 1) L, ∀ ν ∈ Icc (uL + 1) L,
        ‖∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (apr a : ℂ) *
          ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b)‖ ≤
          60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 4 := by
      intro μ hμ ν hν; simp only [mem_Icc] at hμ hν
      set A := 2 ^ (μ - 1); set B := 2 ^ (ν - 1)
      by_cases hdrop : μ + ν ≤ L - τ - 3
      · have hAB := hdrop_pow μ ν (by omega) (by omega) hdrop
        have hsum_a : ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ≤ (A : ℝ) * (L : ℝ) ^ 3 := by
          calc _ ≤ ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 2 := sum_le_sum fun a _ => by
                rw [Complex.norm_real]; exact (abs_apr_le_tauk2 U a).trans (by exact_mod_cast Nat.le_self_pow (by norm_num) (tauk 2 a))
            _ ≤ (A : ℝ) * (L : ℝ) ^ 3 := sum_tau_sq_Ioc_le (by omega) (by omega) hμ.2
        have hsum_b : ∀ a, ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), ‖(Λ b : ℂ) * f (a * b)‖ ≤ (B : ℝ) * (L : ℝ) := by
          intro a
          calc _ ≤ ∑ _b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (L : ℝ) := sum_le_sum fun b hb => by
                have hb_le : b ≤ 2 ^ L := by
                  have : 2 * B = 2 ^ ν := by simp only [B]; rw [← pow_succ', show ν - 1 + 1 = ν by omega]
                  exact (mem_Ioc.1 (mem_filter.1 hb).1).2.trans (by rw [this]; exact Nat.pow_le_pow_right (by norm_num) hν.2)
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hf1 (a * b))).trans (vonMangoldt_le_L hb_le)
            _ ≤ ((Ioc B (2 * B)).card : ℝ) * (L : ℝ) := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset _ _)) (by positivity)
            _ = (B : ℝ) * (L : ℝ) := by rw [Nat.card_Ioc, show 2 * B - B = B by omega]
        have hL810 : (L : ℝ) ^ 8 ≤ (L : ℝ) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
        rw [le_div_iff₀ (by positivity)]
        calc ‖∑ a ∈ Ioc A (2 * A), (apr a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b)‖ * (L : ℝ) ^ 4
            ≤ ((A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4) * (L : ℝ) ^ 4 := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              calc _ ≤ ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ * ((B : ℝ) * (L : ℝ)) :=
                    (norm_sum_le _ _).trans (sum_le_sum fun a _ => by
                      rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (hsum_b a)) (norm_nonneg _))
                _ = (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖) * ((B : ℝ) * (L : ℝ)) := (sum_mul _ _ _).symm
                _ ≤ ((A : ℝ) * (L : ℝ) ^ 3) * ((B : ℝ) * (L : ℝ)) := mul_le_mul_of_nonneg_right hsum_a (by positivity)
                _ = _ := by ring
          _ ≤ (n : ℝ) * ((L : ℝ) ^ 10 * (2 : ℝ) ^ (-(τ : ℝ) / 2)) := by
              have := mul_le_mul hAB hL810 (by positivity) (by positivity); linarith
          _ ≤ 60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := by
              have := mul_le_mul_of_nonneg_left hE3 (show 0 ≤ (n : ℝ) by positivity)
              linarith [show 0 ≤ (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) by positivity]
      · push Not at hdrop
        by_cases hhi : L + 2 ≤ μ + ν
        · have hemp : ∀ a ∈ Ioc A (2 * A), (Ioc B (2 * B)).filter (fun b => a * b ≤ x) = ∅ := by
            intro a ha; rw [filter_eq_empty_iff]; intro b hb
            have hAB : 2 ^ L ≤ A * B := by simp only [A, B, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
            have := Nat.mul_lt_mul'' (mem_Ioc.1 ha).1 (mem_Ioc.1 hb).1; omega
          have hz : ∑ a ∈ Ioc A (2 * A), (apr a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) = 0 :=
            sum_eq_zero fun a ha => by rw [hemp a ha]; simp
          rw [hz, norm_zero]; positivity
        · push Not at hhi
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by linarith
          have hapr2 : ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2 ≤ (A : ℝ) * (L : ℝ) ^ 3 :=
            (sum_le_sum fun a _ => by rw [Complex.norm_real]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_apr_le_tauk2 U a) 2).trans
              (sum_tau_sq_Ioc_le (by omega) (by omega) hμ.2)
          have hapr4 : ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 4 ≤ (A : ℝ) * (L : ℝ) ^ 15 :=
            (sum_le_sum fun a _ => by rw [Complex.norm_real]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_apr_le_tauk2 U a) 4).trans
              (sum_tau_pow_four_Ioc_le (by omega) (by omega) hμ.2)
          have hν18 : 18 ≤ ν := by
            have : (18 : ℝ) ≤ (ν : ℝ) := by linarith [show (uL : ℝ) + 1 ≤ (ν : ℝ) by exact_mod_cast hν.1]
            exact_mod_cast this
          have hΛ2 : ∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2 ≤ 2 * (B : ℝ) * (L : ℝ) := by
            have heq : ∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2 = ∑ b ∈ Ioc B (2 * B), (Λ b : ℝ) ^ 2 :=
              sum_congr rfl fun b _ => by rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            rw [heq]; exact sum_vonMangoldt_sq_Ioc_le hν18 hν.2
          have hΛ4 : ∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 4 ≤ 2 * (B : ℝ) * (L : ℝ) ^ 3 := by
            calc _ ≤ ∑ b ∈ Ioc B (2 * B), (L : ℝ) ^ 2 * ‖(Λ b : ℂ)‖ ^ 2 := sum_le_sum fun b hb => by
                  have hb_le : b ≤ 2 ^ L := by
                    have : 2 * B = 2 ^ ν := by simp only [B]; rw [← pow_succ', show ν - 1 + 1 = ν by omega]
                    exact (mem_Ioc.1 hb).2.trans (by rw [this]; exact Nat.pow_le_pow_right (by norm_num) hν.2)
                  have hLb : ‖(Λ b : ℂ)‖ ≤ (L : ℝ) := by
                    rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]; exact vonMangoldt_le_L hb_le
                  have hsq := pow_le_pow_left₀ (norm_nonneg _) hLb 2
                  rw [show ‖(Λ b : ℂ)‖ ^ 4 = ‖(Λ b : ℂ)‖ ^ 2 * ‖(Λ b : ℂ)‖ ^ 2 by ring]
                  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
              _ = (L : ℝ) ^ 2 * ∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2 := (mul_sum _ _ _).symm
              _ ≤ (L : ℝ) ^ 2 * (2 * (B : ℝ) * (L : ℝ)) := mul_le_mul_of_nonneg_left hΛ2 (by positivity)
              _ = 2 * (B : ℝ) * (L : ℝ) ^ 3 := by ring
          by_cases hord : ν ≤ μ
          · have hMK2 : (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2) * (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2) ≤
                4 * (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 := by
              calc _ ≤ (2 * (B : ℝ) * (L : ℝ)) * ((A : ℝ) * (L : ℝ) ^ 3) :=
                    mul_le_mul hΛ2 hapr2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
                _ ≤ _ := by linarith [show 0 ≤ (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 by positivity]
            have hMK4 : (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2) ^ 2 * (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 4) ≤
                4 * (B : ℝ) ^ 2 * (A : ℝ) * (L : ℝ) ^ 17 := by
              have hΛ2sq := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hΛ2 2
              calc _ ≤ (2 * (B : ℝ) * (L : ℝ)) ^ 2 * ((A : ℝ) * (L : ℝ) ^ 15) :=
                    mul_le_mul hΛ2sq hapr4 (sum_nonneg fun _ _ => by positivity) (by positivity)
                _ = _ := by ring
            exact midband_typeII_box_ordered_gen k_K0 k_dec L n a' ρ τ μ ν j0 j1 x ϑ (fun a => (apr a : ℂ)) (fun b => (Λ b : ℂ))
              hL1000 hn hρ24 h100ρ hj0A hj01 hj1B hj_len hK0 hlog8 hν.1 hord (by omega) (by omega)
              ha'_lo ha'_hi (Nat.sub_le n 1) hE1 hE2 hMK2 hMK4
          · rw [bilinear_swap A B x (fun a => (apr a : ℂ)) (fun b => (Λ b : ℂ)) f]
            have hMK2 : (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2) * (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2) ≤
                4 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by
              calc _ ≤ ((A : ℝ) * (L : ℝ) ^ 3) * (2 * (B : ℝ) * (L : ℝ)) :=
                    mul_le_mul hapr2 hΛ2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
                _ ≤ _ := by linarith [show 0 ≤ (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 by positivity]
            have hMK4 : (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2) ^ 2 * (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 4) ≤
                4 * (A : ℝ) ^ 2 * (B : ℝ) * (L : ℝ) ^ 17 := by
              have hapr2sq := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hapr2 2
              have hL917 : (L : ℝ) ^ 9 ≤ (L : ℝ) ^ 17 := pow_le_pow_right₀ hL1 (by norm_num)
              calc _ ≤ ((A : ℝ) * (L : ℝ) ^ 3) ^ 2 * (2 * (B : ℝ) * (L : ℝ) ^ 3) :=
                    mul_le_mul hapr2sq hΛ4 (sum_nonneg fun _ _ => by positivity) (by positivity)
                _ = 2 * (A : ℝ) ^ 2 * (B : ℝ) * (L : ℝ) ^ 9 := by ring
                _ ≤ 2 * (A : ℝ) ^ 2 * (B : ℝ) * (L : ℝ) ^ 17 := mul_le_mul_of_nonneg_left hL917 (by positivity)
                _ ≤ _ := by linarith [show 0 ≤ (A : ℝ) ^ 2 * (B : ℝ) * (L : ℝ) ^ 17 by positivity]
            exact midband_typeII_box_ordered_gen k_K0 k_dec L n a' ρ τ ν μ j0 j1 x ϑ (fun b => (Λ b : ℂ)) (fun a => (apr a : ℂ))
              hL1000 hn hρ24 h100ρ hj0A hj01 hj1B hj_len hK0 hlog8 hμ.1 (by omega) (by omega) (by omega)
              ha'_lo ha'_hi (Nat.sub_le n 1) hE1 hE2 hMK2 hMK4
    calc _ ≤ ∑ μ ∈ Icc (uL + 1) L, ∑ ν ∈ Icc (uL + 1) L, (60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 4) :=
          (norm_sum_le _ _).trans (sum_le_sum fun μ hμ => (norm_sum_le _ _).trans (sum_le_sum fun ν hν => hbox μ hμ ν hν))
      _ = ((Icc (uL + 1) L).card : ℝ) * ((Icc (uL + 1) L).card : ℝ) * (60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 4) := by
          simp_rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ (L : ℝ) * (L : ℝ) * (60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 4) := by
          have hc : ((Icc (uL + 1) L).card : ℝ) ≤ (L : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : L + 1 - (uL + 1) ≤ L)
          exact mul_le_mul_of_nonneg_right (mul_le_mul hc hc (by positivity) (by positivity)) (by positivity)
      _ ≤ 60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) := by
          have h1 : (L : ℝ) * (L : ℝ) * (60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 4) =
              60 * (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) / (L : ℝ) ^ 2 := by field_simp
          rw [h1]; exact div_le_self (by positivity) (by nlinarith)
  -- Assemble all 5 Vaughan pieces!
  rw [hVsplit]
  set T1 := ∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m
  set T2 := ∑ a ∈ Icc 1 U, ((moebius a : ℝ) : ℂ) * ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b)
  set T3 := ∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)
  set T4 := ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)
  set T5 := ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b)
  have htri : ‖T1 + T2 - T3 - T4 + T5‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ + ‖T4‖ + ‖T5‖ := by
    calc ‖T1 + T2 - T3 - T4 + T5‖
        ≤ ‖T1 + T2 - T3 - T4‖ + ‖T5‖ := norm_add_le _ _
      _ ≤ (‖T1 + T2 - T3‖ + ‖T4‖) + ‖T5‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖T1 + T2‖ + ‖T3‖) + ‖T4‖) + ‖T5‖ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ (((‖T1‖ + ‖T2‖) + ‖T3‖) + ‖T4‖) + ‖T5‖ := add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
      _ = _ := by ring
  linarith [htri, hP1, hP2, hP3, hP4, hP5, show 0 ≤ (n : ℝ) * Real.exp (-4 * Real.log L ^ k_dec) by positivity]


/-! ## Part 3: Paper D8 §8.5 `prop:b3v2-row4` and §8.2 `prop:f26v2-row4` as printed -/

set_option maxHeartbeats 1200000 in
/-- Unified Stage 1 + Taylor-Wiener + `flo_decay_explicit` assembly yielding
`‖Sn n (1/2 + β)‖ ≤ n / L^10` for all `|β| ≤ 5·10⁵ √(ln L / L)`. -/
private theorem row4_stage1_to_nearHalf {L n k_E k_ρ k_K0 k_dec : ℕ} {C0 : ℝ}
    (hlogL : 230 * 10 ^ 6 ≤ Real.log L)
    (hn : InRange n L)
    (hC0pos : 1 ≤ C0)
    (hk_E : k_E = 6 ∨ k_E = 8)
    (hk_dec_eq : k_dec = k_E + 1)
    (hk_ρ1 : 1 ≤ k_ρ) (hk_ρ10 : k_ρ ≤ 10)
    (_hk_K015 : k_K0 ≤ 15)
    (hrun_dom : 7 * C0 * Real.log L ^ 4 ≤ Real.log L ^ k_ρ)
    (hWF_dom : C0 * Real.log L ^ 4 ≤ (1 / 4 : ℝ) * Real.log L ^ k_E)
    (hK0_dom : 5 * Real.log L ^ k_dec ≤ (2 : ℝ) ^ (-42 : ℤ) * Real.log L ^ k_K0)
    (hrow_top : (Tj n L ((L : ℝ) / 2) ((L : ℝ) - Real.log L ^ k_E) : ℝ) < C0 * Real.log L ^ 4)
    (hrow_mid : Real.log L ^ (k_ρ + k_K0) ≤ (Tj n L (0.26 * (L : ℝ)) ((L : ℝ) / 2) : ℝ)) :
    ∀ β : ℝ, |β| ≤ 5 * 10 ^ 5 * Real.sqrt (Real.log L / L) →
      ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ (n : ℝ) / (L : ℝ) ^ 10 := by
  have hLpos := L_pos_of_log_ge hlogL
  have hbigL := exp_ge_x25 hlogL
  set l := Real.log L with hl
  have hl_ge : (230 * 10 ^ 6 : ℝ) ≤ l := hlogL
  have hl1 : (1 : ℝ) ≤ l := by linarith
  have h1l25 : (1 : ℝ) ≤ l ^ 25 := one_le_pow₀ hl1 (n := 25)
  have hLexp : Real.exp l = (L : ℝ) := Real.exp_log hLpos
  have hηpos : 0 < 5 * 10 ^ 5 * Real.sqrt (l / (L : ℝ)) := by positivity
  apply D8RowMidband.closed_of_open hηpos
  intro β hβ
  rw [← D8RowMidband.halfSum_eq_Sn]
  have hlE_le25 : l ^ k_E ≤ l ^ 25 := pow_le_pow_right₀ hl1 (by omega)
  have hlρ_le25 : l ^ k_ρ ≤ l ^ 25 := pow_le_pow_right₀ hl1 (by omega)
  have hldec_le25 : l ^ k_dec ≤ l ^ 25 := pow_le_pow_right₀ hl1 (by omega)
  -- Stage 1 pigeonhole run inside `[A₁, B₁)` where `A₁ = ⌈L/2⌉₊` and `B₁ = ⌊L - l^{k_E}⌋₊`
  set A₁ := ⌈(L : ℝ) / 2⌉₊
  set B₁ := ⌊(L : ℝ) - l ^ k_E⌋₊
  have hA1_ge : (L : ℝ) / 2 ≤ (A₁ : ℝ) := Nat.le_ceil _
  have hA1_lt : (A₁ : ℝ) < (L : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hB1_le : (B₁ : ℝ) ≤ (L : ℝ) - l ^ k_E := Nat.floor_le (by linarith)
  have hB1_gt : (L : ℝ) - l ^ k_E - 1 < (B₁ : ℝ) := Nat.sub_one_lt_floor ((L : ℝ) - l ^ k_E)
  have hA1_lt_B1 : A₁ < B₁ := by
    have : (A₁ : ℝ) < (B₁ : ℝ) := by linarith
    exact_mod_cast this
  have hB1_lt_L : B₁ < L := by
    have hlE_ge2 : (2 : ℝ) ≤ l ^ k_E := by
      have : l ≤ l ^ k_E := by simpa using pow_le_pow_right₀ hl1 (show 1 ≤ k_E by omega)
      linarith
    have : (B₁ : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast this
  have hTr1 : Tj n L A₁ B₁ ≤ ⌊C0 * l ^ 4⌋₊ := by
    have hm : Tj n L A₁ B₁ ≤ Tj n L ((L : ℝ) / 2) ((L : ℝ) - l ^ k_E) := Tj_mono' hA1_ge hB1_le
    exact Nat.le_floor ((by exact_mod_cast hm : (Tj n L A₁ B₁ : ℝ) ≤ _).trans hrow_top.le)
  obtain ⟨a, b, ha, hab, hb, hlen, hrun_raw⟩ :=
    exists_run n L ⌊C0 * l ^ 4⌋₊ A₁ B₁ hA1_lt_B1 hB1_lt_L.le hTr1
  have hbL : b < L := lt_of_le_of_lt hb hB1_lt_L
  -- Set `ρ = ⌊L / l^{k_ρ}⌋₊` and prove `a + 3 * ρ ≤ b`
  set ρ := ⌊(L : ℝ) / l ^ k_ρ⌋₊
  have hρ_le : (ρ : ℝ) ≤ (L : ℝ) / l ^ k_ρ := Nat.floor_le (by positivity)
  have hρ_ge : (L : ℝ) / l ^ k_ρ - 1 < (ρ : ℝ) := Nat.sub_one_lt_floor ((L : ℝ) / l ^ k_ρ)
  have hρ_ge5 : 5 ≤ ρ := by
    have : (5 : ℝ) ≤ (ρ : ℝ) := by
      have : 6 ≤ (L : ℝ) / l ^ k_ρ := by rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
    exact_mod_cast this
  have hab3 : a + 3 * ρ ≤ b := by
    have hlenR : (B₁ : ℝ) - (A₁ : ℝ) ≤ ((b : ℝ) - (a : ℝ)) * ((⌊C0 * l ^ 4⌋₊ : ℝ) + 1) := by
      have h1 := (Nat.cast_le (α := ℝ)).2 hlen
      rw [Nat.cast_sub hA1_lt_B1.le, Nat.cast_mul, Nat.cast_sub hab.le] at h1
      push_cast at h1; exact h1
    have hfl : (⌊C0 * l ^ 4⌋₊ : ℝ) ≤ C0 * l ^ 4 := Nat.floor_le (by positivity)
    have hba0 : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab.le
      linarith
    have hgap : (L : ℝ) / 2 - l ^ k_E - 2 ≤ (C0 * l ^ 4 + 1) * ((b : ℝ) - (a : ℝ)) := by nlinarith
    have h3ρ_le : (C0 * l ^ 4 + 1) * (3 * (ρ : ℝ)) ≤ (L : ℝ) / 2 - l ^ k_E - 2 := by
      have h1 : 3 * (ρ : ℝ) * (C0 * l ^ 4) ≤ 3 / 7 * (L : ℝ) := by
        have hρ_l : (ρ : ℝ) * l ^ k_ρ ≤ (L : ℝ) := (le_div_iff₀ (by positivity)).1 hρ_le
        have hmul : (ρ : ℝ) * (7 * C0 * l ^ 4) ≤ (ρ : ℝ) * l ^ k_ρ :=
          mul_le_mul_of_nonneg_left hrun_dom (Nat.cast_nonneg _)
        linarith
      have h2 : 3 * (ρ : ℝ) ≤ (L : ℝ) / 100 := by
        have hρ_l : (ρ : ℝ) * l ^ k_ρ ≤ (L : ℝ) := (le_div_iff₀ (by positivity)).1 hρ_le
        have hlρ300 : (300 : ℝ) ≤ l ^ k_ρ := by
          have : l ≤ l ^ k_ρ := by simpa using pow_le_pow_right₀ hl1 hk_ρ1
          linarith
        have : 300 * (ρ : ℝ) ≤ (ρ : ℝ) * l ^ k_ρ := by nlinarith [Nat.cast_nonneg (α := ℝ) ρ]
        linarith
      nlinarith
    have hC0pos' : 0 < C0 * l ^ 4 + 1 := by positivity
    have hba_ge : 3 * (ρ : ℝ) ≤ (b : ℝ) - (a : ℝ) :=
      le_of_mul_le_mul_left (h3ρ_le.trans hgap) hC0pos'
    have : ((a + 3 * ρ : ℕ) : ℝ) ≤ (b : ℝ) := by push_cast; linarith
    exact_mod_cast this
  -- Apply `taylor_split_explicit` at `K = 5 * 10^5`, `A = 12`
  obtain ⟨P, hWP, htail⟩ := taylor_split_explicit hlogL hn (by norm_num : (0 : ℝ) < 5 * 10 ^ 5)
    (by norm_num) (by norm_num : (1 : ℝ) ≤ 12) (by norm_num : (12 : ℝ) ≤ 20) hβ
  -- Apply `flo_decay_explicit` at `a' = a + 3 * ρ`
  have ha'_lo : (L : ℝ) / 2 + 2 * (ρ : ℝ) + 4 < ((a + 3 * ρ : ℕ) : ℝ) := by
    have ha_ge : (L : ℝ) / 2 ≤ (a : ℝ) := hA1_ge.trans (by exact_mod_cast ha)
    have hρ5R : (5 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ_ge5
    push_cast; linarith
  have hflo : ∀ ϑ : ℝ, ‖∑ x ∈ Ico 1 n, (Λ x : ℂ) * D8RowMidband2.Flo n (a + 3 * ρ) x *
      Complex.exp (2 * Real.pi * Complex.I * (ϑ * x))‖ ≤ 200 * (n : ℝ) * Real.exp (-4 * l ^ k_dec) :=
    fun ϑ => flo_decay_explicit hlogL hn hk_ρ1 hk_ρ10 (by omega) (by omega) _hk_K015 hK0_dom hrow_mid
      ha'_lo (by omega) ϑ
  -- Combine via `D8RowMidband4.stage1_core`
  set d := bit n a
  have hd1 : d ≤ 1 := bit_le_one n a
  have hcore := stage1_core β P (2 * n * (L : ℝ) ^ (-(2 * (12 : ℝ) + 10)))
    (200 * (n : ℝ) * Real.exp (-4 * l ^ k_dec)) hn hd1 hab3 hbL hrun_raw htail hflo
  -- Bound `WF = W (2^L) (Fhi n L b d) ≤ exp(3 * l^{k_dec} + 2 * l)`
  have hT_collar : (Tj n L b L : ℝ) ≤ (3 / 2 : ℝ) * l ^ k_E := by
    have h1 : Tj n L b L ≤ Tj n L ((L : ℝ) / 2) L :=
      Tj_mono' (hA1_ge.trans (by exact_mod_cast (ha.trans hab.le))) le_rfl
    have h2 := Tj_split n L ((L : ℝ) / 2) ((L : ℝ) - (⌈l ^ k_E⌉₊ : ℕ)) L
    have h3 := Tj_top_le n L ⌈l ^ k_E⌉₊
    have h4 : Tj n L ((L : ℝ) / 2) ((L : ℝ) - (⌈l ^ k_E⌉₊ : ℕ)) ≤ Tj n L ((L : ℝ) / 2) ((L : ℝ) - l ^ k_E) :=
      Tj_mono' le_rfl (by linarith [Nat.le_ceil (l ^ k_E)])
    have h5 : (Tj n L b L : ℝ) ≤ (Tj n L ((L : ℝ) / 2) ((L : ℝ) - l ^ k_E) : ℝ) + (⌈l ^ k_E⌉₊ : ℝ) + 1 := by
      have : Tj n L b L ≤ Tj n L ((L : ℝ) / 2) ((L : ℝ) - l ^ k_E) + ⌈l ^ k_E⌉₊ + 1 := by omega
      exact_mod_cast this
    have hceil : (⌈l ^ k_E⌉₊ : ℝ) < l ^ k_E + 1 := Nat.ceil_lt_add_one (by positivity)
    have hlE_big : (100 : ℝ) ≤ l ^ k_E := by
      have : l ≤ l ^ k_E := by simpa using pow_le_pow_right₀ hl1 (show 1 ≤ k_E by omega)
      linarith
    linarith
  have hWF : D8Analytic5.W (2 ^ L) (fun x => ((D8Coverage.Fhi n L b d x : ℤ) : ℂ)) ≤
      Real.exp (3 * l ^ k_dec + 2 * l) := by
    refine (W_Fhi_le n L b d hbL).trans ?_
    set T := Tj n L b L
    have hT_le : (T : ℝ) ≤ (3 / 2 : ℝ) * l ^ k_E := hT_collar
    rw [← hLexp, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.2
    push_cast
    have hpow : l * l ^ k_E = l ^ k_dec := by rw [hk_dec_eq, pow_succ']
    nlinarith
  -- Bound all 3 terms by `(1 / 3) * n / L ^ 10`!
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hL10_eq : (L : ℝ) ^ 10 = Real.exp (10 * l) := by
    rw [← hLexp, ← Real.exp_natCast_mul]; norm_num
  -- Term 1 (Taylor tail): `√(n L² · 2 n L^{-34}) ≤ (1/3) n / L^10`
  have hT1 : Real.sqrt ((n : ℝ) * (L : ℝ) ^ 2 * (2 * (n : ℝ) * (L : ℝ) ^ (-(2 * (12 : ℝ) + 10)))) ≤
      (1 / 3 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 := by
    have he1 : (L : ℝ) ^ (-(2 * (12 : ℝ) + 10)) = ((L : ℝ) ^ 34)⁻¹ := by
      rw [show -(2 * (12 : ℝ) + 10) = -(34 : ℝ) by norm_num, Real.rpow_neg hLpos.le]; norm_cast
    have he2 : (n : ℝ) * (L : ℝ) ^ 2 * (2 * (n : ℝ) * ((L : ℝ) ^ 34)⁻¹) =
        ((1 / 3 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10) ^ 2 * (18 / (L : ℝ) ^ 12) := by field_simp; ring
    rw [he1, he2]
    have h18 : 18 / (L : ℝ) ^ 12 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hL2 : (2 : ℝ) ≤ (L : ℝ) := by linarith
      calc (18 : ℝ) ≤ 2 ^ 12 := by norm_num
        _ ≤ (L : ℝ) ^ 12 := pow_le_pow_left₀ (by norm_num) hL2 12
    calc Real.sqrt (((1 / 3 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10) ^ 2 * (18 / (L : ℝ) ^ 12))
        ≤ Real.sqrt (((1 / 3 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10) ^ 2) :=
          Real.sqrt_le_sqrt (mul_le_of_le_one_right (sq_nonneg _) h18)
      _ = (1 / 3 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 := Real.sqrt_sq (by positivity)
  -- Term 2 (Main Flo term): `WF * WP * (200 n exp(-4 l^{k_dec})) ≤ (1/3) n / L^10`
  have hT2 : D8Analytic5.W (2 ^ L) (fun x => ((D8Coverage.Fhi n L b d x : ℤ) : ℂ)) *
      D8Analytic5.W (2 ^ L) P * (200 * (n : ℝ) * Real.exp (-4 * l ^ k_dec)) ≤
      (1 / 3 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 := by
    have h200 : (600 : ℝ) ≤ Real.exp l := by linarith [Real.add_one_le_exp l]
    have hkey : (3 * l ^ k_dec + 2 * l) + 10 ^ 15 * l ^ 2 + l + (-4 * l ^ k_dec) ≤ -10 * l := by
      have hl5 : (230 * 10 ^ 6 : ℝ) ^ 5 ≤ l ^ 5 := pow_le_pow_left₀ (by norm_num) hl_ge 5
      have hldec7 : l ^ 7 ≤ l ^ k_dec := pow_le_pow_right₀ hl1 (by omega)
      have hl7 : l ^ 7 = l ^ 2 * l ^ 5 := by ring
      nlinarith
    have hmul : D8Analytic5.W (2 ^ L) (fun x => ((D8Coverage.Fhi n L b d x : ℤ) : ℂ)) *
        D8Analytic5.W (2 ^ L) P * (200 * (n : ℝ) * Real.exp (-4 * l ^ k_dec)) * 3 ≤
        (n : ℝ) * Real.exp (-10 * l) := by
      have h1 : D8Analytic5.W (2 ^ L) (fun x => ((D8Coverage.Fhi n L b d x : ℤ) : ℂ)) *
          D8Analytic5.W (2 ^ L) P * (200 * (n : ℝ) * Real.exp (-4 * l ^ k_dec)) * 3 =
          D8Analytic5.W (2 ^ L) (fun x => ((D8Coverage.Fhi n L b d x : ℤ) : ℂ)) *
          D8Analytic5.W (2 ^ L) P * (600 * (n : ℝ) * Real.exp (-4 * l ^ k_dec)) := by ring
      rw [h1]
      calc _ ≤ Real.exp (3 * l ^ k_dec + 2 * l) * Real.exp (10 ^ 15 * l ^ 2) *
              (Real.exp l * (n : ℝ) * Real.exp (-4 * l ^ k_dec)) := by
            have hW1 := W_nonneg (2 ^ L) (fun x => ((D8Coverage.Fhi n L b d x : ℤ) : ℂ))
            have hW2 := W_nonneg (2 ^ L) P
            gcongr
        _ = (n : ℝ) * Real.exp ((3 * l ^ k_dec + 2 * l) + 10 ^ 15 * l ^ 2 + l + (-4 * l ^ k_dec)) := by
            have e1 : Real.exp (3 * l ^ k_dec + 2 * l) * Real.exp (10 ^ 15 * l ^ 2) *
                (Real.exp l * (n : ℝ) * Real.exp (-4 * l ^ k_dec)) =
                (n : ℝ) * (Real.exp (3 * l ^ k_dec + 2 * l) * Real.exp (10 ^ 15 * l ^ 2) *
                  Real.exp l * Real.exp (-4 * l ^ k_dec)) := by ring
            rw [e1, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        _ ≤ (n : ℝ) * Real.exp (-10 * l) := by gcongr
    have hdiv : (n : ℝ) * Real.exp (-10 * l) = (n : ℝ) / (L : ℝ) ^ 10 := by
      rw [hL10_eq, div_eq_mul_inv, ← Real.exp_neg]; ring_nf
    have h3 : (1 / 3 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 = ((n : ℝ) / (L : ℝ) ^ 10) / 3 := by ring
    rw [h3]; linarith
  -- Term 3 (Exceptional set `Eset`): `≤ (1/3) n / L^10`
  have hT3 : 2 * (n : ℝ) * ((2 : ℝ) ^ (3 * ρ))⁻¹ * (L : ℝ) *
      (D8Analytic5.W (2 ^ L) P +
        D8Analytic5.W (2 ^ L) (fun x => ((D8Coverage.Fhi n L b d x : ℤ) : ℂ)) *
        D8Analytic5.W (2 ^ L) P) ≤ (1 / 3 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 := by
    have h8 : ((2 : ℝ) ^ (3 * ρ))⁻¹ ≤ Real.exp (-2 * (ρ : ℝ)) := by
      have he2 : Real.exp 2 ≤ 8 := by
        have := Real.exp_one_lt_d9
        have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [e]; nlinarith [Real.exp_pos 1]
      have : Real.exp (2 * (ρ : ℝ)) ≤ (2 : ℝ) ^ (3 * ρ) := by
        rw [show (2 * (ρ : ℝ)) = (ρ : ℝ) * 2 by ring, Real.exp_natCast_mul, pow_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 2).le (by norm_num; linarith) ρ
      rw [show (-2 * (ρ : ℝ)) = -(2 * (ρ : ℝ)) by ring, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) this
    have hρ_huge : 10 * l ^ k_dec + 10 ^ 15 * l ^ 2 + 20 * l ≤ 2 * (ρ : ℝ) := by
      have hρ_lo : (L : ℝ) / (2 * l ^ k_ρ) ≤ (ρ : ℝ) := by
        have h1 : (1000 : ℝ) ≤ (L : ℝ) / l ^ k_ρ := by rw [le_div_iff₀ (by positivity)]; nlinarith
        have h2 : (L : ℝ) / (2 * l ^ k_ρ) = (L : ℝ) / l ^ k_ρ / 2 := by ring
        linarith
      have h1 : (10 * l ^ k_dec + 10 ^ 15 * l ^ 2 + 20 * l) * l ^ k_ρ ≤ (L : ℝ) := by
        have hl2 : l ^ 2 ≤ l ^ k_dec := pow_le_pow_right₀ hl1 (by omega)
        have hl1' : l ≤ l ^ k_dec := by simpa using pow_le_pow_right₀ hl1 (show 1 ≤ k_dec by omega)
        have hsum25 : l ^ k_dec * l ^ k_ρ ≤ l ^ 25 := by
          rw [← pow_add]; exact pow_le_pow_right₀ hl1 (by omega)
        have : 10 * l ^ k_dec + 10 ^ 15 * l ^ 2 + 20 * l ≤ (10 ^ 15 + 30) * l ^ k_dec := by nlinarith
        have hmul : (10 * l ^ k_dec + 10 ^ 15 * l ^ 2 + 20 * l) * l ^ k_ρ ≤
            (10 ^ 15 + 30) * (l ^ k_dec * l ^ k_ρ) := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ l) k_ρ]
        nlinarith
      have h2 : 10 * l ^ k_dec + 10 ^ 15 * l ^ 2 + 20 * l ≤ (L : ℝ) / l ^ k_ρ :=
        (le_div_iff₀ (by positivity)).2 h1
      have hhalf : (L : ℝ) / (2 * l ^ k_ρ) = (L : ℝ) / l ^ k_ρ / 2 := by ring
      linarith
    have hsum : D8Analytic5.W (2 ^ L) P +
        D8Analytic5.W (2 ^ L) (fun x => ((D8Coverage.Fhi n L b d x : ℤ) : ℂ)) * D8Analytic5.W (2 ^ L) P ≤
        2 * Real.exp (10 ^ 15 * l ^ 2) * Real.exp (3 * l ^ k_dec + 2 * l) := by
      have h1X : 1 ≤ Real.exp (3 * l ^ k_dec + 2 * l) := Real.one_le_exp (by positivity)
      have hW1 := W_nonneg (2 ^ L) (fun x => ((D8Coverage.Fhi n L b d x : ℤ) : ℂ))
      have hW2 := W_nonneg (2 ^ L) P
      have heq : D8Analytic5.W (2 ^ L) P +
          D8Analytic5.W (2 ^ L) (fun x => ((D8Coverage.Fhi n L b d x : ℤ) : ℂ)) * D8Analytic5.W (2 ^ L) P =
          D8Analytic5.W (2 ^ L) P * (1 + D8Analytic5.W (2 ^ L) (fun x => ((D8Coverage.Fhi n L b d x : ℤ) : ℂ))) := by ring
      rw [heq]
      calc _ ≤ Real.exp (10 ^ 15 * l ^ 2) * (Real.exp (3 * l ^ k_dec + 2 * l) + Real.exp (3 * l ^ k_dec + 2 * l)) := by gcongr
        _ = 2 * Real.exp (10 ^ 15 * l ^ 2) * Real.exp (3 * l ^ k_dec + 2 * l) := by ring
    have h12 : (12 : ℝ) ≤ Real.exp l := by linarith [Real.add_one_le_exp l]
    have hmul : 2 * (n : ℝ) * ((2 : ℝ) ^ (3 * ρ))⁻¹ * (L : ℝ) *
        (D8Analytic5.W (2 ^ L) P +
          D8Analytic5.W (2 ^ L) (fun x => ((D8Coverage.Fhi n L b d x : ℤ) : ℂ)) * D8Analytic5.W (2 ^ L) P) * 3 ≤
        (n : ℝ) * Real.exp (-10 * l) := by
      have hW1 := W_nonneg (2 ^ L) (fun x => ((D8Coverage.Fhi n L b d x : ℤ) : ℂ))
      have hW2 := W_nonneg (2 ^ L) P
      calc _ ≤ 2 * (n : ℝ) * Real.exp (-2 * (ρ : ℝ)) * (L : ℝ) *
              (2 * Real.exp (10 ^ 15 * l ^ 2) * Real.exp (3 * l ^ k_dec + 2 * l)) * 3 := by gcongr
        _ = (n : ℝ) * (12 * Real.exp l) * Real.exp (10 ^ 15 * l ^ 2) *
              Real.exp (3 * l ^ k_dec + 2 * l) * Real.exp (-2 * (ρ : ℝ)) := by rw [← hLexp]; ring
        _ ≤ (n : ℝ) * (Real.exp l * Real.exp l) * Real.exp (10 ^ 15 * l ^ 2) *
              Real.exp (3 * l ^ k_dec + 2 * l) * Real.exp (-2 * (ρ : ℝ)) := by gcongr
        _ = (n : ℝ) * Real.exp (2 * l + 10 ^ 15 * l ^ 2 + (3 * l ^ k_dec + 2 * l) + (-2 * (ρ : ℝ))) := by
            have e1 : (n : ℝ) * (Real.exp l * Real.exp l) * Real.exp (10 ^ 15 * l ^ 2) *
                Real.exp (3 * l ^ k_dec + 2 * l) * Real.exp (-2 * (ρ : ℝ)) =
                (n : ℝ) * ((Real.exp l * Real.exp l) * Real.exp (10 ^ 15 * l ^ 2) *
                  Real.exp (3 * l ^ k_dec + 2 * l) * Real.exp (-2 * (ρ : ℝ))) := by ring
            rw [e1, ← Real.exp_add l l, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 2; ring
        _ ≤ (n : ℝ) * Real.exp (-10 * l) := by
            apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [pow_nonneg (by linarith : (0 : ℝ) ≤ l) k_dec])) hn0
    have hdiv : (n : ℝ) * Real.exp (-10 * l) = (n : ℝ) / (L : ℝ) ^ 10 := by
      rw [hL10_eq, div_eq_mul_inv, ← Real.exp_neg]; ring_nf
    have h3 : (1 / 3 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 = ((n : ℝ) / (L : ℝ) ^ 10) / 3 := by ring
    rw [h3]; linarith
  have hsum3 : (1 / 3 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 + (1 / 3 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 +
      (1 / 3 : ℝ) * (n : ℝ) / (L : ℝ) ^ 10 = (n : ℝ) / (L : ℝ) ^ 10 := by ring
  linarith

/-- **Paper: D8 §8.5, Proposition `prop:b3v2-row4` (as printed, explicit threshold `ln L ≥ 2.30 × 10⁸`)**:
For every `L` with `ln L ≥ 2.30 × 10⁸` and every `n ∈ [2^{L-1}, 2^L)` satisfying `Row4Var C0Var n L`
(i.e. `T(n; [L/2, L - (ln L)^8)) < (4.77 × 10²³ + 1) (ln L)^4` and `T(n; [0.26 L, L/2)) ≥ (ln L)^18`),
`∀ β : ℝ, |β| ≤ 5 × 10⁵ √(ln L / L) → ‖Sn n (1/2 + β)‖ ≤ n / L^10`. -/
theorem prop_b3v2_row4_explicit {L n : ℕ}
    (hlogL : 230 * 10 ^ 6 ≤ Real.log L) (hn : InRange n L) (hrow : Row4Var C0Var n L) :
    ∀ β : ℝ, |β| ≤ 5 * 10 ^ 5 * Real.sqrt (Real.log L / L) →
      ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ (n : ℝ) / (L : ℝ) ^ 10 := by
  set x := Real.log L
  have hx : (230 * 10 ^ 6 : ℝ) ≤ x := hlogL
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hrun_dom : 7 * C0Var * x ^ 4 ≤ x ^ 7 := by
    unfold C0Var
    have hx3 : (230 * 10 ^ 6 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
    have h7 : x ^ 7 = x ^ 4 * x ^ 3 := by ring
    nlinarith [pow_nonneg (show 0 ≤ x by linarith) 4]
  have hWF_dom : C0Var * x ^ 4 ≤ (1 / 4 : ℝ) * x ^ 8 := by
    unfold C0Var
    have hx4 : (230 * 10 ^ 6 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
    have h8 : x ^ 8 = x ^ 4 * x ^ 4 := by ring
    nlinarith [pow_nonneg (show 0 ≤ x by linarith) 4]
  have hK0_dom : 5 * x ^ 9 ≤ (2 : ℝ) ^ (-42 : ℤ) * x ^ 11 := by
    have hx2 : (230 * 10 ^ 6 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
    have h11 : x ^ 11 = x ^ 9 * x ^ 2 := by ring
    have h42 : (2 : ℝ) ^ (-42 : ℤ) = 1 / (2 : ℝ) ^ 42 := by norm_num
    rw [h42, h11]
    nlinarith [pow_nonneg (show 0 ≤ x by linarith) 9]
  exact row4_stage1_to_nearHalf (k_E := 8) (k_ρ := 7) (k_K0 := 11) (k_dec := 9) (C0 := C0Var)
    hlogL hn (by unfold C0Var; norm_num) (Or.inr rfl) rfl (by norm_num) (by norm_num) (by norm_num)
    hrun_dom hWF_dom hK0_dom hrow.1 hrow.2

/-- **Paper: D8 §8.2, Proposition `prop:f26v2-row4` (as printed, explicit threshold `ln L ≥ 1.33 × 10²⁴`)**:
For every `L` with `ln L ≥ 1.33 × 10²⁴` and every `n ∈ [2^{L-1}, 2^L)` with
`T(n; [L/2, L - (ln L)^6)) < (1.65 × 10²³ + 1) (ln L)^4` and `T(n; [0.26 L, L/2)) ≥ (ln L)^13`,
`∀ β : ℝ, |β| ≤ 5 × 10⁵ √(ln L / L) → ‖Sn n (1/2 + β)‖ ≤ n / L^10`. -/
theorem prop_f26v2_row4_explicit {L n : ℕ}
    (hlogL : 133 * 10 ^ 22 ≤ Real.log L) (hn : InRange n L)
    (htop : (Tj n L ((L : ℝ) / 2) ((L : ℝ) - Real.log L ^ 6) : ℝ) < (165 * 10 ^ 21 + 1) * Real.log L ^ 4)
    (hmid : Real.log L ^ 13 ≤ (Tj n L (0.26 * (L : ℝ)) ((L : ℝ) / 2) : ℝ)) :
    ∀ β : ℝ, |β| ≤ 5 * 10 ^ 5 * Real.sqrt (Real.log L / L) →
      ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ (n : ℝ) / (L : ℝ) ^ 10 := by
  have hlogL0 : 230 * 10 ^ 6 ≤ Real.log L := by linarith
  set x := Real.log L
  have hx : (133 * 10 ^ 22 : ℝ) ≤ x := hlogL
  have hrun_dom : 7 * (165 * 10 ^ 21 + 1) * x ^ 4 ≤ x ^ 5 := by
    have h5 : x ^ 5 = x ^ 4 * x := by ring
    nlinarith [pow_nonneg (show 0 ≤ x by linarith) 4]
  have hWF_dom : (165 * 10 ^ 21 + 1) * x ^ 4 ≤ (1 / 4 : ℝ) * x ^ 6 := by
    have hx2 : (133 * 10 ^ 22 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
    have h6 : x ^ 6 = x ^ 4 * x ^ 2 := by ring
    nlinarith [pow_nonneg (show 0 ≤ x by linarith) 4]
  have hK0_dom : 5 * x ^ 7 ≤ (2 : ℝ) ^ (-42 : ℤ) * x ^ 8 := by
    have h8 : x ^ 8 = x ^ 7 * x := by ring
    have h42 : (2 : ℝ) ^ (-42 : ℤ) = 1 / (2 : ℝ) ^ 42 := by norm_num
    rw [h42, h8]
    nlinarith [pow_nonneg (show 0 ≤ x by linarith) 7]
  exact row4_stage1_to_nearHalf (k_E := 6) (k_ρ := 5) (k_K0 := 8) (k_dec := 7) (C0 := 165 * 10 ^ 21 + 1)
    hlogL0 hn (by norm_num) (Or.inl rfl) rfl (by norm_num) (by norm_num) (by norm_num)
    hrun_dom hWF_dom hK0_dom htop hmid

#print axioms taylor_split_explicit
#print axioms flo_decay_explicit
#print axioms prop_b3v2_row4_explicit
#print axioms prop_f26v2_row4_explicit

end DigitSums.D8Sec8Row4
