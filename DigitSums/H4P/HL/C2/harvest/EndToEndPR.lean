import Mathlib

/-!
# H4 End-to-End PR Arithmetic Assembly for All Bases `b ≥ 2` (Q10497)

Machine-checked Lean 4 formalization completing the end-to-end PR arithmetic assembly
from shift-free extended-shell Type I and Type II pair bounds on `[b^(ν - 1), 2 b^ν)`
directly to `H4.Spec.primes` (`Weight.vonMangoldt`) for EVERY base `b ≥ 2` and EVERY
polynomial `P : ℤ[X]` with `2 ≤ P.natDegree` and `0 < P.leadingCoeff`:

1. `divisor_card_le_rpow`: Elementary Bernoulli-based divisor bound
   `∀ ε > 0, ∃ C > 0, ∀ m ≥ 1, (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ ε`.
2. `vaughan_term2_coeff_bound` & `vaughan_term3_coeff_bound`: Exact Vaughan coefficient
   bounds `|a_m| ≤ log m` and `|b_m| ≤ τ(m)`.
3. `abel_log_mul_Ico` & `typeI_log_single_shell_masked`: Exact telescoping Abel summation
   for the `log k` weight in Term 1 of Vaughan's identity, inside ONE extended shell
   `[b^(ν - 1), 2 b^ν)`.
4. `bilinear_dyadic_partition` & `typeII_box_swap`: Exact dyadic hyperbola decomposition
   with Type II swap symmetry `m ↔ k`, cutting the required Type II outer range in half
   to `M ≤ √(2N)` and `L ≥ √N / 2`.
5. `pr_assembly_end_to_end` & `primes_spec_from_typeI_typeII`: Complete end-to-end
   assembly theorem deducing `H4.Spec.primes` (`Weight.vonMangoldt`) with explicit saving
   exponent `c = (1/2) * min ((1 - 2θ) δ₁, θ / 2, δ₂ / 4)` from `TypeIShellSpec` and
   `TypeIIShellSpec`.
6. `standard_shift_to_extended_typeI` & `standard_shift_to_extended_typeII`: Optimal
   greedy-halving dilation upgrade from standard radix shells `[b^ν, 2 b^ν)` with bounded
   relative affine shifts `1 ≤ k ≤ b`, `0 ≤ r < k` to extended shells `[b^(ν - 1), 2 b^ν)`
   at minimal cost `S*(b) + 1 ≤ b + ⌊log₂(b - 1)⌋`.
-/

open Polynomial Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace H4P.HL.C2.harvest.EndToEndPR

/-- Base-`b` digit sum of an integer (identical to `H4.Spec.sb`). -/
def sb (b : ℕ) (n : ℤ) : ℕ := (Nat.digits b n.toNat).sum

/-- `e(t) = exp(2πit)` (identical to `H4.Spec.e`). -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- Frozen `H4.Spec.primes` statement for `Weight.vonMangoldt` (`2 ≤ P.natDegree`, all `b ≥ 2`). -/
def PrimesSpecVonMangoldt : Prop :=
  ∀ (b : ℕ) (_hb : 2 ≤ b) (P : ℤ[X]) (_hd : 2 ≤ P.natDegree)
    (_hlead : 0 < P.leadingCoeff) (γ : ℝ) (_hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ),
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', ((Λ n : ℝ) : ℂ) * e (γ * (sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c)

/-- Shift-free extended-shell Type I input on `[b^(ν - 1), 2 b^ν)` for `1 ≤ m ≤ N^θ₁`. -/
def TypeIShellSpec (b : ℕ) (P : ℤ[X]) (γ : ℝ) (D : ℕ) (θ₁ δ₁ : ℝ) : Prop :=
  ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
    ∀ m L : ℕ, 1 ≤ m → (m : ℝ) ≤ (N : ℝ) ^ θ₁ → 1 ≤ L →
      N < 4 * m * L → m * L < 2 * N →
      ∀ u v : ℕ, b ^ (Nat.log b L) ≤ u → v ≤ 2 * b ^ (Nat.log b L + 1) →
        ∀ R : ℝ[X], R.natDegree ≤ D →
          ‖∑ n ∈ Ico u v, e (γ * (sb b (P.eval ((m * n : ℕ) : ℤ)) : ℝ) + R.eval ((m * n : ℕ) : ℝ))‖
            ≤ C₁ * ((b ^ (Nat.log b L + 1) : ℕ) : ℝ) ^ (1 - δ₁)

/-- Shift-free extended-shell Type II pair input on `[b^(ν - 1), 2 b^ν)` for
`N^θ₂ ≤ M ≤ √(2N)` (half the range, thanks to Type II swap symmetry `m ↔ k`). -/
def TypeIIShellSpec (b : ℕ) (P : ℤ[X]) (γ : ℝ) (D : ℕ) (θ₂ δ₂ : ℝ) : Prop :=
  ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N →
    ∀ M L : ℕ, 1 ≤ M → (N : ℝ) ^ θ₂ ≤ (M : ℝ) → M * M < 2 * N → 1 ≤ L →
      N < 4 * M * L → M * L < 2 * N →
      ∀ m₁ ∈ Ico M (2 * M), ∀ m₂ ∈ Ico M (2 * M), m₁ ≠ m₂ →
        ∀ u v : ℕ, b ^ (Nat.log b L) ≤ u → v ≤ 2 * b ^ (Nat.log b L + 1) →
          ∀ R : ℝ[X], R.natDegree ≤ D →
            ‖∑ n ∈ Ico u v,
                e (γ * (sb b (P.eval ((m₁ * n : ℕ) : ℤ)) : ℝ) + R.eval ((m₁ * n : ℕ) : ℝ)) *
                starRingEnd ℂ (e (γ * (sb b (P.eval ((m₂ * n : ℕ) : ℤ)) : ℝ) + R.eval ((m₂ * n : ℕ) : ℝ)))‖
              ≤ C₂ * ((b ^ (Nat.log b L + 1) : ℕ) : ℝ) ^ (1 - δ₂)

/-! ### 1. Elementary Bernoulli-Based Divisor Bound `τ(m) ≤ C_ε * m^ε` -/

lemma nat_add_one_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => norm_num
  | succ k ih =>
    calc k + 1 + 1 ≤ 2 * (k + 1) := by omega
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

lemma add_one_le_const_mul_pow {r : ℝ} (hr : 1 < r) (a : ℕ) :
    (a : ℝ) + 1 ≤ (1 + (r - 1)⁻¹) * r ^ a := by
  have hr0 : 0 < r - 1 := sub_pos.mpr hr
  have hbern : 1 + (a : ℝ) * (r - 1) ≤ r ^ a := by
    have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) a
    simpa [add_sub_cancel] using h
  have hK : (a : ℝ) + 1 ≤ (1 + (r - 1)⁻¹) * (1 + (a : ℝ) * (r - 1)) := by
    have hmul : (r - 1)⁻¹ * ((a : ℝ) * (r - 1)) = (a : ℝ) := by
      field_simp [ne_of_gt hr0]
    have h1 : (1 + (r - 1)⁻¹) * (1 + (a : ℝ) * (r - 1)) =
        1 + (a : ℝ) * (r - 1) + (r - 1)⁻¹ + (r - 1)⁻¹ * ((a : ℝ) * (r - 1)) := by ring
    rw [h1, hmul]
    have hnn1 : 0 ≤ (a : ℝ) * (r - 1) := by positivity
    have hnn2 : 0 ≤ (r - 1)⁻¹ := by positivity
    linarith
  have hKnn : 0 ≤ 1 + (r - 1)⁻¹ := by positivity
  exact le_trans hK (mul_le_mul_of_nonneg_left hbern hKnn)

lemma card_divisors_eq_prod_factorization (m : ℕ) (hm : m ≠ 0) :
    m.divisors.card = ∏ p ∈ m.primeFactors, (m.factorization p + 1) := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => exact absurd rfl hm
  | prime_pow p k hp =>
    by_cases hk : k = 0
    · subst hk; simp
    · rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range,
          Nat.primeFactors_pow p hk, hp.primeFactors, Finset.prod_singleton,
          hp.factorization_pow, Finsupp.single_eq_same]
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hdiv : (a * b).divisors.card = a.divisors.card * b.divisors.card := by
      rw [hcop.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product]
    rw [hdiv, iha ha0, ihb hb0, Nat.primeFactors_mul ha0 hb0,
        Finset.prod_union hcop.disjoint_primeFactors]
    congr 1
    · apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply]
      have hnot : p ∉ b.primeFactors := Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
      have hb_zero : b.factorization p = 0 := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hnot
        exact hnot
      rw [hb_zero, add_zero]
    · apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply]
      have hnot : p ∉ a.primeFactors := Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
      have ha_zero : a.factorization p = 0 := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hnot
        exact hnot
      rw [ha_zero, zero_add]

/-- **Elementary Divisor Bound**: For every `ε > 0`, there exists `C > 0` such that
`(m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ ε` for all `m ≥ 1`. -/
theorem divisor_card_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ ε := by
  let r : ℝ := (2 : ℝ) ^ ε
  have hr : 1 < r := by
    have : (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by simp
    rw [this]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hε
  let K : ℝ := 1 + (r - 1)⁻¹
  have hK1 : 1 ≤ K := by
    have : 0 < (r - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hr)
    dsimp [K]; linarith
  let P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε)) + 1
  refine ⟨K ^ P₀, by positivity, ?_⟩
  intro m hm
  have hm0 : m ≠ 0 := by omega
  rw [card_divisors_eq_prod_factorization m hm0]
  push_cast
  have hprod_m : (m : ℝ) ^ ε = ∏ p ∈ m.primeFactors, (((p : ℝ) ^ ε) ^ (m.factorization p)) := by
    have hm_eq : (m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p)) := by
      have h1 := Nat.prod_factorization_pow_eq_self hm0
      rw [Finsupp.prod, Nat.support_factorization] at h1
      exact_mod_cast h1.symm
    have hprod_rpow : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ p ∈ s, 0 ≤ f p) →
        (∏ p ∈ s, f p) ^ ε = ∏ p ∈ s, (f p) ^ ε := by
      intro s f
      induction s using Finset.induction_on with
      | empty => intro _; simp [Real.one_rpow]
      | insert p s hps ih =>
        intro hf
        rw [Finset.prod_insert hps, Finset.prod_insert hps,
            Real.mul_rpow (hf p (mem_insert_self p s))
              (Finset.prod_nonneg fun q hq => hf q (mem_insert_of_mem hq)),
            ih (fun q hq => hf q (mem_insert_of_mem hq))]
    rw [hm_eq, hprod_rpow _ _ (fun p _ => by positivity)]
    apply Finset.prod_congr rfl
    intro p _
    rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (by positivity), mul_comm,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
  rw [hprod_m]
  have hterm : ∀ p ∈ m.primeFactors,
      ((m.factorization p : ℝ) + 1) ≤
        (if p < P₀ then K else 1) * ((p : ℝ) ^ ε) ^ (m.factorization p) := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_cases hlt : p < P₀
    · simp only [hlt, ↓reduceIte]
      have h1 := add_one_le_const_mul_pow hr (m.factorization p)
      have h2 : r ^ (m.factorization p) ≤ ((p : ℝ) ^ ε) ^ (m.factorization p) := by
        apply pow_le_pow_left₀ (by positivity)
        exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hprime.two_le) (le_of_lt hε)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    · simp only [hlt, ↓reduceIte, one_mul]
      have hp_ge : P₀ ≤ p := le_of_not_gt hlt
      have h2_le_pe : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have hceil : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ (1 / ε)) ≤ p))
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one]
          _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hceil (le_of_lt hε)
      have h1 : ((m.factorization p : ℝ) + 1) ≤ (2 : ℝ) ^ (m.factorization p) := by
        exact_mod_cast nat_add_one_le_two_pow (m.factorization p)
      exact le_trans h1 (pow_le_pow_left₀ (by norm_num) h2_le_pe _)
  have hprod_le : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ m.primeFactors) →
      ∏ p ∈ s, ((m.factorization p : ℝ) + 1) ≤
        ∏ p ∈ s, ((if p < P₀ then K else 1) * ((p : ℝ) ^ ε) ^ (m.factorization p)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert p s hps ih =>
      intro hs
      rw [Finset.prod_insert hps, Finset.prod_insert hps]
      exact mul_le_mul (hterm p (hs p (mem_insert_self p s)))
        (ih fun q hq => hs q (mem_insert_of_mem hq))
        (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  calc ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ m.primeFactors, ((if p < P₀ then K else 1) * ((p : ℝ) ^ ε) ^ (m.factorization p)) :=
        hprod_le m.primeFactors (fun _ h => h)
    _ = (∏ p ∈ m.primeFactors, (if p < P₀ then K else 1)) *
          (∏ p ∈ m.primeFactors, ((p : ℝ) ^ ε) ^ (m.factorization p)) := Finset.prod_mul_distrib
    _ ≤ K ^ P₀ * (∏ p ∈ m.primeFactors, ((p : ℝ) ^ ε) ^ (m.factorization p)) := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => by positivity)
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        have hsub : m.primeFactors.filter (· < P₀) ⊆ range P₀ := by
          intro p hp; exact mem_range.mpr (mem_filter.mp hp).2
        have hcard : (m.primeFactors.filter (· < P₀)).card ≤ P₀ := by
          simpa using Finset.card_le_card hsub
        exact pow_le_pow_right₀ hK1 hcard

/-! ### 2. Vaughan Coefficient Bounds & Term 1 `log k` Abel Summation -/

lemma abs_moebius_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  by_cases h : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp [abs_pow]
  · simp [ArithmeticFunction.moebius, h]

/-- Exact Vaughan Term 2 coefficient bound:
`|∑_{d|m, d≤U, m/d≤V} μ(d) Λ(m/d)| ≤ log m`. -/
theorem vaughan_term2_coeff_bound (m U V : ℕ) (hm : 1 ≤ m) :
    |∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V), (μ d : ℝ) * Λ (m / d)|
      ≤ Real.log (m : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  calc |∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V), (μ d : ℝ) * Λ (m / d)|
      ≤ ∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V), |(μ d : ℝ) * Λ (m / d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V), Λ (m / d) := by
        apply Finset.sum_le_sum; intro d _
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (abs_moebius_le_one d)
    _ ≤ ∑ d ∈ m.divisors, Λ (m / d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = ∑ e ∈ m.divisors, Λ e := by
        apply Finset.sum_nbij' (fun d => m / d) (fun e => m / e)
        · intro d hd; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm0⟩
        · intro e he; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he), hm0⟩
        · intro d hd; exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm0
        · intro e he; exact Nat.div_div_self (Nat.dvd_of_mem_divisors he) hm0
        · intro _ _; rfl
    _ = Real.log (m : ℝ) := ArithmeticFunction.vonMangoldt_sum

/-- Exact Vaughan Term 3 coefficient bound:
`|∑_{d|m, d≤U} μ(d)| ≤ τ(m)`. -/
theorem vaughan_term3_coeff_bound (m U : ℕ) :
    |∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ)| ≤ (m.divisors.card : ℝ) := by
  calc |∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ)|
      ≤ ∑ d ∈ m.divisors.filter (· ≤ U), |(μ d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ m.divisors.filter (· ≤ U), (1 : ℝ) := by
        apply Finset.sum_le_sum; intro d _
        exact abs_moebius_le_one d
    _ = ((m.divisors.filter (· ≤ U)).card : ℝ) := by simp
    _ ≤ (m.divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _

/-- Exact telescoping Abel summation for a `(log k)` weight on `Ico u v`:
if `‖∑_{k ∈ [u, x)} f k‖ ≤ B` for every `x ∈ [u, v]`, then
`‖∑_{k ∈ [u, v)} (log k) f k‖ ≤ 2 * log (max v 1) * B`. -/
theorem abel_log_mul_Ico (f : ℕ → ℂ) (u v : ℕ) (hu : 1 ≤ u) (B : ℝ) (hB : 0 ≤ B)
    (hS : ∀ x : ℕ, u ≤ x → x ≤ v → ‖∑ k ∈ Ico u x, f k‖ ≤ B) :
    ‖∑ k ∈ Ico u v, ((Real.log (k : ℝ) : ℝ) : ℂ) * f k‖ ≤ 2 * Real.log ((max v 1 : ℕ) : ℝ) * B := by
  by_cases huv : v ≤ u
  · rw [Ico_eq_empty_of_le huv, sum_empty, norm_zero]
    have hlog : 0 ≤ Real.log ((max v 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (le_max_right v 1))
    positivity
  · have hlt : u < v := Nat.lt_of_not_ge huv
    let S : ℕ → ℂ := fun x => ∑ k ∈ Ico u x, f k
    let w : ℕ → ℝ := fun k => Real.log (k : ℝ)
    have hsbp : ∀ K : ℕ, 1 ≤ K →
        ∑ k ∈ Ico u (u + K), ((w k : ℝ) : ℂ) * f k =
        ((w (u + K - 1) : ℝ) : ℂ) * S (u + K) -
          ∑ k ∈ Ico u (u + K - 1), (((w (k + 1) - w k) : ℝ) : ℂ) * S (k + 1) := by
      intro K hK
      induction K with
      | zero => omega
      | succ j ih =>
        by_cases hj : j = 0
        · subst hj
          simp only [Nat.zero_add, Nat.add_sub_cancel, Ico_self, sum_empty, sub_zero]
          have hIco : Ico u (u + 1) = {u} := Nat.Ico_succ_singleton u
          rw [hIco, sum_singleton]; simp [S, hIco]
        · have hj1 : 1 ≤ j := by omega
          have hstep : Ico u (u + (j + 1)) = insert (u + j) (Ico u (u + j)) := by
            ext x; simp only [mem_Ico, mem_insert]; omega
          have hnot : u + j ∉ Ico u (u + j) := by simp
          rw [hstep, sum_insert hnot, ih hj1]
          have hstep2 : Ico u (u + (j + 1) - 1) = insert (u + j - 1) (Ico u (u + j - 1)) := by
            ext x; simp only [mem_Ico, mem_insert]; omega
          have hnot2 : u + j - 1 ∉ Ico u (u + j - 1) := by simp
          rw [hstep2, sum_insert hnot2]
          have hSsucc : S (u + (j + 1)) = S (u + j) + f (u + j) := by
            simp only [S, hstep, sum_insert hnot, add_comm]
          have hsub1 : u + j - 1 + 1 = u + j := by omega
          have hsub2 : u + (j + 1) - 1 = u + j := by omega
          rw [hSsucc, hsub1, hsub2]
          push_cast; ring
    have hv_eq : v = u + (v - u) := by omega
    conv_lhs => rw [hv_eq, hsbp (v - u) (by omega)]
    have hw_nn : ∀ k, u ≤ k → 0 ≤ w k := fun k hk =>
      Real.log_nonneg (by exact_mod_cast (le_trans hu hk))
    have hw_mono : ∀ k, u ≤ k → 0 ≤ w (k + 1) - w k := by
      intro k hk
      have h1 : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast Nat.le_succ k)
      dsimp [w]; linarith
    have htele : ∑ k ∈ Ico u (u + (v - u) - 1), (w (k + 1) - w k) = w (u + (v - u) - 1) - w u := by
      have hgen : ∀ d : ℕ, ∑ k ∈ Ico u (u + d), (w (k + 1) - w k) = w (u + d) - w u := by
        intro d
        induction d with
        | zero => simp
        | succ j ih =>
          have hIco : Ico u (u + (j + 1)) = insert (u + j) (Ico u (u + j)) := by
            ext x; simp only [mem_Ico, mem_insert]; omega
          rw [hIco, sum_insert (by simp), ih]
          have : u + (j + 1) = u + j + 1 := by omega
          rw [this]; ring
      have hEq : u + (v - u) - 1 = u + (v - u - 1) := by omega
      rw [hEq, hgen (v - u - 1)]
    have hw_le : w (u + (v - u) - 1) ≤ Real.log ((max v 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < u + (v - u) - 1))
        (by exact_mod_cast (le_trans (by omega : u + (v - u) - 1 ≤ v) (le_max_left v 1)))
    calc ‖((w (u + (v - u) - 1) : ℝ) : ℂ) * S (u + (v - u)) -
            ∑ k ∈ Ico u (u + (v - u) - 1), (((w (k + 1) - w k) : ℝ) : ℂ) * S (k + 1)‖
        ≤ ‖((w (u + (v - u) - 1) : ℝ) : ℂ) * S (u + (v - u))‖ +
            ‖∑ k ∈ Ico u (u + (v - u) - 1), (((w (k + 1) - w k) : ℝ) : ℂ) * S (k + 1)‖ :=
          norm_sub_le _ _
      _ ≤ w (u + (v - u) - 1) * B + ∑ k ∈ Ico u (u + (v - u) - 1), (w (k + 1) - w k) * B := by
          apply add_le_add
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn _ (by omega))]
            exact mul_le_mul_of_nonneg_left (hS (u + (v - u)) (by omega) (by omega)) (hw_nn _ (by omega))
          · refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k hk => ?_)
            have hk1 : u ≤ k := (mem_Ico.mp hk).1
            have hk2 : k + 1 ≤ v := by have := (mem_Ico.mp hk).2; omega
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_mono k hk1)]
            exact mul_le_mul_of_nonneg_left (hS (k + 1) (by omega) hk2) (hw_mono k hk1)
      _ = (2 * w (u + (v - u) - 1) - w u) * B := by
          rw [← Finset.sum_mul, htele]; ring
      _ ≤ (2 * Real.log ((max v 1 : ℕ) : ℝ)) * B := by
          apply mul_le_mul_of_nonneg_right _ hB
          have hwu := hw_nn u (le_refl u)
          linarith

/-! ### 3. Single-Shell Covering, Type I (Log & Unweighted), and Type II Swap Symmetry -/

lemma single_shell_cover (b L : ℕ) (hb : 2 ≤ b) (hL : 1 ≤ L) :
    b ^ (Nat.log b L) ≤ L ∧ L < b ^ (Nat.log b L + 1) ∧
      2 * L ≤ 2 * b ^ (Nat.log b L + 1) ∧ b ^ (Nat.log b L + 1) ≤ b * L := by
  have h1 : b ^ (Nat.log b L) ≤ L := Nat.pow_log_le_self b (by omega)
  have h2 : L < b ^ (Nat.log b L + 1) := Nat.lt_pow_succ_log_self hb L
  have h3 : 2 * L ≤ 2 * b ^ (Nat.log b L + 1) := by omega
  have h4 : b ^ (Nat.log b L + 1) ≤ b * L := by
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left b h1
  exact ⟨h1, h2, h3, h4⟩

lemma ceil_div_le_iff' {m a n : ℕ} (hm : 1 ≤ m) :
    (a + m - 1) / m ≤ n ↔ a ≤ m * n := by
  constructor
  · intro h
    have h1 : a + m - 1 < m * (n + 1) := by
      have := Nat.lt_mul_of_div_lt (Nat.lt_succ_of_le h) hm
      rwa [Nat.mul_comm] at this
    have h2 : m * (n + 1) = m * n + m := by ring
    omega
  · intro h
    rw [Nat.div_le_iff_le_mul_add_pred hm]
    have h1 : n * m = m * n := Nat.mul_comm n m
    omega

lemma lt_ceil_div_iff' {m a' n : ℕ} (hm : 1 ≤ m) :
    n < (a' + m - 1) / m ↔ m * n < a' := by
  constructor
  · intro h
    have h1 : m * (n + 1) ≤ a' + m - 1 := by
      have := Nat.mul_le_of_le_div m (n + 1) (a' + m - 1) (Nat.succ_le_of_lt h)
      rwa [Nat.mul_comm] at this
    have h2 : m * (n + 1) = m * n + m := by ring
    omega
  · intro h
    rw [Nat.lt_div_iff_mul_lt hm]
    have h1 : n * m = m * n := Nat.mul_comm n m
    omega

lemma filter_mul_Ico_eq_Ico (L m a a' : ℕ) (hm : 1 ≤ m) :
    (Ico L (2 * L)).filter (fun n => a ≤ m * n ∧ m * n < a') =
      Ico (max L ((a + m - 1) / m)) (min (2 * L) ((a' + m - 1) / m)) := by
  ext n
  simp only [mem_filter, mem_Ico, max_le_iff, lt_min_iff, ceil_div_le_iff' hm, lt_ceil_div_iff' hm]
  tauto

/-- **Shift-Free Single-Shell Type I Bound (masked to `α m ≠ 0` and `m * L < a'`)**. -/
theorem typeI_single_shell_masked (b M L a a' : ℕ) (hb : 2 ≤ b) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (α F : ℕ → ℂ) (B₁ : ℝ) (hB₁ : 0 ≤ B₁)
    (hShell : ∀ m ∈ Ico M (2 * M), α m ≠ 0 → m * L < a' →
      ∀ u v : ℕ, b ^ (Nat.log b L) ≤ u → v ≤ 2 * b ^ (Nat.log b L + 1) →
        ‖∑ n ∈ Ico u v, F (m * n)‖ ≤ B₁) :
    ‖∑ m ∈ Ico M (2 * M), α m *
        ∑ n ∈ (Ico L (2 * L)).filter (fun n => a ≤ m * n ∧ m * n < a'), F (m * n)‖
      ≤ (∑ m ∈ Ico M (2 * M), ‖α m‖) * B₁ := by
  obtain ⟨hlo, _, hhi, _⟩ := single_shell_cover b L hb hL
  rw [Finset.sum_mul]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
  intro m hm
  by_cases hα : α m = 0
  · simp [hα]
  · by_cases hmL : m * L < a'
    · have hm1 : 1 ≤ m := le_trans hM (mem_Ico.mp hm).1
      rw [norm_mul, filter_mul_Ico_eq_Ico L m a a' hm1]
      have hu : b ^ (Nat.log b L) ≤ max L ((a + m - 1) / m) := le_trans hlo (le_max_left _ _)
      have hv : min (2 * L) ((a' + m - 1) / m) ≤ 2 * b ^ (Nat.log b L + 1) :=
        le_trans (min_le_left _ _) hhi
      exact mul_le_mul_of_nonneg_left (hShell m hm hα hmL _ _ hu hv) (norm_nonneg _)
    · have hemp : (Ico L (2 * L)).filter (fun n => a ≤ m * n ∧ m * n < a') = ∅ := by
        ext n; simp only [mem_filter, mem_Ico, notMem_empty, iff_false, not_and]
        intro hn _ hlt
        have : m * L ≤ m * n := Nat.mul_le_mul_left m hn.1
        omega
      rw [hemp, sum_empty, mul_zero, norm_zero]
      exact mul_nonneg (norm_nonneg _) hB₁

/-- **Shift-Free Single-Shell Type I Bound with `log k` Weight (Term 1 of Vaughan)**. -/
theorem typeI_log_single_shell_masked (b M L a a' : ℕ) (hb : 2 ≤ b) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (α F : ℕ → ℂ) (B₁ : ℝ) (hB₁ : 0 ≤ B₁)
    (hShell : ∀ m ∈ Ico M (2 * M), α m ≠ 0 → m * L < a' →
      ∀ u v : ℕ, b ^ (Nat.log b L) ≤ u → v ≤ 2 * b ^ (Nat.log b L + 1) →
        ‖∑ n ∈ Ico u v, F (m * n)‖ ≤ B₁) :
    ‖∑ m ∈ Ico M (2 * M), α m *
        ∑ n ∈ (Ico L (2 * L)).filter (fun n => a ≤ m * n ∧ m * n < a'),
          ((Real.log (n : ℝ) : ℝ) : ℂ) * F (m * n)‖
      ≤ (2 * Real.log ((2 * L : ℕ) : ℝ)) * (∑ m ∈ Ico M (2 * M), ‖α m‖) * B₁ := by
  obtain ⟨hlo, _, hhi, _⟩ := single_shell_cover b L hb hL
  have hlog_nn : 0 ≤ Real.log ((2 * L : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * L))
  have hrhs : (2 * Real.log ((2 * L : ℕ) : ℝ)) * (∑ m ∈ Ico M (2 * M), ‖α m‖) * B₁ =
      ∑ m ∈ Ico M (2 * M), ‖α m‖ * (2 * Real.log ((2 * L : ℕ) : ℝ) * B₁) := by
    rw [← Finset.sum_mul]; ring
  rw [hrhs]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
  intro m hm
  by_cases hα : α m = 0
  · simp [hα]
  · by_cases hmL : m * L < a'
    · have hm1 : 1 ≤ m := le_trans hM (mem_Ico.mp hm).1
      rw [norm_mul, filter_mul_Ico_eq_Ico L m a a' hm1]
      let u := max L ((a + m - 1) / m)
      let v := min (2 * L) ((a' + m - 1) / m)
      have hu1 : 1 ≤ u := le_trans hL (le_max_left _ _)
      have hu : b ^ (Nat.log b L) ≤ u := le_trans hlo (le_max_left _ _)
      have hv_le : v ≤ 2 * L := min_le_left _ _
      have habel := abel_log_mul_Ico (fun n => F (m * n)) u v hu1 B₁ hB₁ (fun x _ hxv =>
        hShell m hm hα hmL u x hu (le_trans (le_trans hxv hv_le) hhi))
      have hlog_le : Real.log ((max v 1 : ℕ) : ℝ) ≤ Real.log ((2 * L : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < max v 1))
          (by exact_mod_cast (max_le hv_le (by omega)))
      have hinner : ‖∑ n ∈ Ico u v, ((Real.log (n : ℝ) : ℝ) : ℂ) * F (m * n)‖ ≤
          2 * Real.log ((2 * L : ℕ) : ℝ) * B₁ := by
        refine le_trans habel ?_
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0 : ℝ) ≤ 2)) hB₁
        linarith
      exact mul_le_mul_of_nonneg_left hinner (norm_nonneg (α m))
    · have hemp : (Ico L (2 * L)).filter (fun n => a ≤ m * n ∧ m * n < a') = ∅ := by
        ext n; simp only [mem_filter, mem_Ico, notMem_empty, iff_false, not_and]
        intro hn _ hlt
        have : m * L ≤ m * n := Nat.mul_le_mul_left m hn.1
        omega
      rw [hemp, sum_empty, mul_zero, norm_zero]
      positivity

/-- **Shift-Free Single-Shell Type II (Cauchy-Schwarz) Bound**. -/
theorem typeII_cauchy_schwarz_single_shell (b M L a a' : ℕ) (hb : 2 ≤ b) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (α β F : ℕ → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) (B₂ : ℝ) (hB₂ : 0 ≤ B₂)
    (hPair : ∀ m₁ ∈ Ico M (2 * M), ∀ m₂ ∈ Ico M (2 * M), m₁ ≠ m₂ →
      ∀ u v : ℕ, b ^ (Nat.log b L) ≤ u → v ≤ 2 * b ^ (Nat.log b L + 1) →
        ‖∑ n ∈ Ico u v, F (m₁ * n) * starRingEnd ℂ (F (m₂ * n))‖ ≤ B₂) :
    ‖∑ m ∈ Ico M (2 * M), α m *
        ∑ n ∈ (Ico L (2 * L)).filter (fun n => a ≤ m * n ∧ m * n < a'), β n * F (m * n)‖ ^ 2
      ≤ (∑ n ∈ Ico L (2 * L), ‖β n‖ ^ 2) *
        ((L : ℝ) * (∑ m ∈ Ico M (2 * M), ‖α m‖ ^ 2) + B₂ * (∑ m ∈ Ico M (2 * M), ‖α m‖) ^ 2) := by
  obtain ⟨hlo, _, hhi, _⟩ := single_shell_cover b L hb hL
  let ind : ℕ → ℕ → ℂ := fun m n => if a ≤ m * n ∧ m * n < a' then F (m * n) else 0
  have hrewrite :
      ∑ m ∈ Ico M (2 * M), α m *
        ∑ n ∈ (Ico L (2 * L)).filter (fun n => a ≤ m * n ∧ m * n < a'), β n * F (m * n) =
      ∑ n ∈ Ico L (2 * L), β n * (∑ m ∈ Ico M (2 * M), α m * ind m n) := by
    have h1 : ∀ m ∈ Ico M (2 * M),
        α m * ∑ n ∈ (Ico L (2 * L)).filter (fun n => a ≤ m * n ∧ m * n < a'), β n * F (m * n) =
        ∑ n ∈ Ico L (2 * L), β n * (α m * ind m n) := by
      intro m _
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _
      by_cases h : a ≤ m * n ∧ m * n < a'
      · simp [ind, h]; ring
      · simp [ind, h]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro n _
    rw [Finset.mul_sum]
  rw [hrewrite]
  have hcs :
      ‖∑ n ∈ Ico L (2 * L), β n * (∑ m ∈ Ico M (2 * M), α m * ind m n)‖ ^ 2 ≤
      (∑ n ∈ Ico L (2 * L), ‖β n‖ ^ 2) *
        (∑ n ∈ Ico L (2 * L), ‖∑ m ∈ Ico M (2 * M), α m * ind m n‖ ^ 2) := by
    have hnorm : ‖∑ n ∈ Ico L (2 * L), β n * (∑ m ∈ Ico M (2 * M), α m * ind m n)‖ ≤
        ∑ n ∈ Ico L (2 * L), ‖β n‖ * ‖∑ m ∈ Ico M (2 * M), α m * ind m n‖ :=
      le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => by rw [norm_mul])
    calc ‖∑ n ∈ Ico L (2 * L), β n * (∑ m ∈ Ico M (2 * M), α m * ind m n)‖ ^ 2
        ≤ (∑ n ∈ Ico L (2 * L), ‖β n‖ * ‖∑ m ∈ Ico M (2 * M), α m * ind m n‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (∑ n ∈ Ico L (2 * L), ‖β n‖ ^ 2) *
            (∑ n ∈ Ico L (2 * L), ‖∑ m ∈ Ico M (2 * M), α m * ind m n‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hexpand :
      ∑ n ∈ Ico L (2 * L), ‖∑ m ∈ Ico M (2 * M), α m * ind m n‖ ^ 2 ≤
        (L : ℝ) * (∑ m ∈ Ico M (2 * M), ‖α m‖ ^ 2) + B₂ * (∑ m ∈ Ico M (2 * M), ‖α m‖) ^ 2 := by
    have hreal :
        ((∑ n ∈ Ico L (2 * L), ‖∑ m ∈ Ico M (2 * M), α m * ind m n‖ ^ 2 : ℝ) : ℂ) =
        ∑ m₁ ∈ Ico M (2 * M), ∑ m₂ ∈ Ico M (2 * M),
          (α m₁ * starRingEnd ℂ (α m₂)) *
            ∑ n ∈ Ico L (2 * L), ind m₁ n * starRingEnd ℂ (ind m₂ n) := by
      push_cast
      have hterm : ∀ n ∈ Ico L (2 * L),
          ((‖∑ m ∈ Ico M (2 * M), α m * ind m n‖ : ℝ) : ℂ) ^ 2 =
          ∑ m₁ ∈ Ico M (2 * M), ∑ m₂ ∈ Ico M (2 * M),
            (α m₁ * starRingEnd ℂ (α m₂)) * (ind m₁ n * starRingEnd ℂ (ind m₂ n)) := by
        intro n _
        rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro m₁ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m₂ _
        rw [map_mul]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m₂ _
      rw [Finset.mul_sum]
    have hnn : 0 ≤ ∑ n ∈ Ico L (2 * L), ‖∑ m ∈ Ico M (2 * M), α m * ind m n‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hnorm_eq : ∑ n ∈ Ico L (2 * L), ‖∑ m ∈ Ico M (2 * M), α m * ind m n‖ ^ 2 =
        ‖((∑ n ∈ Ico L (2 * L), ‖∑ m ∈ Ico M (2 * M), α m * ind m n‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [hnorm_eq, hreal]
    have htri :
        ‖∑ m₁ ∈ Ico M (2 * M), ∑ m₂ ∈ Ico M (2 * M),
          (α m₁ * starRingEnd ℂ (α m₂)) *
            ∑ n ∈ Ico L (2 * L), ind m₁ n * starRingEnd ℂ (ind m₂ n)‖ ≤
        ∑ m₁ ∈ Ico M (2 * M), ∑ m₂ ∈ Ico M (2 * M),
          ‖α m₁‖ * ‖α m₂‖ * ‖∑ n ∈ Ico L (2 * L), ind m₁ n * starRingEnd ℂ (ind m₂ n)‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m₁ _ => ?_)
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m₂ _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
    refine le_trans htri ?_
    have hbound_each : ∀ m₁ ∈ Ico M (2 * M), ∀ m₂ ∈ Ico M (2 * M),
        ‖α m₁‖ * ‖α m₂‖ * ‖∑ n ∈ Ico L (2 * L), ind m₁ n * starRingEnd ℂ (ind m₂ n)‖ ≤
        (if m₁ = m₂ then (L : ℝ) * ‖α m₁‖ ^ 2 else 0) + B₂ * (‖α m₁‖ * ‖α m₂‖) := by
      intro m₁ hm₁ m₂ hm₂
      by_cases heq : m₁ = m₂
      · subst heq
        simp only [↓reduceIte]
        have hdiag : ‖∑ n ∈ Ico L (2 * L), ind m₁ n * starRingEnd ℂ (ind m₁ n)‖ ≤ (L : ℝ) := by
          calc ‖∑ n ∈ Ico L (2 * L), ind m₁ n * starRingEnd ℂ (ind m₁ n)‖
              ≤ ∑ n ∈ Ico L (2 * L), ‖ind m₁ n * starRingEnd ℂ (ind m₁ n)‖ := norm_sum_le _ _
            _ ≤ ∑ _n ∈ Ico L (2 * L), (1 : ℝ) := by
                apply Finset.sum_le_sum; intro n _
                rw [norm_mul, Complex.norm_conj]
                by_cases h : a ≤ m₁ * n ∧ m₁ * n < a'
                · simp [ind, h]; have := hF (m₁ * n); nlinarith [norm_nonneg (F (m₁ * n))]
                · simp [ind, h]
            _ = (L : ℝ) := by
                simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
                have : 2 * L - L = L := by omega
                rw [this]
        have h1 : ‖α m₁‖ * ‖α m₁‖ * ‖∑ n ∈ Ico L (2 * L), ind m₁ n * starRingEnd ℂ (ind m₁ n)‖
            ≤ (L : ℝ) * ‖α m₁‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hdiag (mul_nonneg (norm_nonneg (α m₁)) (norm_nonneg (α m₁)))
          rw [sq]; linarith
        have h2 : 0 ≤ B₂ * (‖α m₁‖ * ‖α m₁‖) := by positivity
        linarith
      · simp only [heq, ↓reduceIte, zero_add]
        have hm1_1 : 1 ≤ m₁ := le_trans hM (mem_Ico.mp hm₁).1
        have hm2_1 : 1 ≤ m₂ := le_trans hM (mem_Ico.mp hm₂).1
        let u := max (max L ((a + m₁ - 1) / m₁)) ((a + m₂ - 1) / m₂)
        let v := min (min (2 * L) ((a' + m₁ - 1) / m₁)) ((a' + m₂ - 1) / m₂)
        have hinner :
            ∑ n ∈ Ico L (2 * L), ind m₁ n * starRingEnd ℂ (ind m₂ n) =
            ∑ n ∈ Ico u v, F (m₁ * n) * starRingEnd ℂ (F (m₂ * n)) := by
          have hfilt :
              (Ico L (2 * L)).filter (fun n => (a ≤ m₁ * n ∧ m₁ * n < a') ∧ (a ≤ m₂ * n ∧ m₂ * n < a')) =
              Ico u v := by
            ext n
            simp only [mem_filter, mem_Ico, u, v, max_le_iff, lt_min_iff,
              ceil_div_le_iff' hm1_1, lt_ceil_div_iff' hm1_1,
              ceil_div_le_iff' hm2_1, lt_ceil_div_iff' hm2_1]
            tauto
          rw [← hfilt, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro n _
          by_cases h1 : a ≤ m₁ * n ∧ m₁ * n < a' <;> by_cases h2 : a ≤ m₂ * n ∧ m₂ * n < a' <;>
            simp [ind, h1, h2]
        rw [hinner]
        have hu : b ^ (Nat.log b L) ≤ u := le_trans hlo (le_trans (le_max_left _ _) (le_max_left _ _))
        have hv : v ≤ 2 * b ^ (Nat.log b L + 1) := le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) hhi
        have hp := hPair m₁ hm₁ m₂ hm₂ heq u v hu hv
        have := mul_le_mul_of_nonneg_left hp (mul_nonneg (norm_nonneg (α m₁)) (norm_nonneg (α m₂)))
        linarith
    calc ∑ m₁ ∈ Ico M (2 * M), ∑ m₂ ∈ Ico M (2 * M),
            ‖α m₁‖ * ‖α m₂‖ * ‖∑ n ∈ Ico L (2 * L), ind m₁ n * starRingEnd ℂ (ind m₂ n)‖
        ≤ ∑ m₁ ∈ Ico M (2 * M), ∑ m₂ ∈ Ico M (2 * M),
            ((if m₁ = m₂ then (L : ℝ) * ‖α m₁‖ ^ 2 else 0) + B₂ * (‖α m₁‖ * ‖α m₂‖)) :=
          Finset.sum_le_sum fun m₁ hm₁ => Finset.sum_le_sum fun m₂ hm₂ => hbound_each m₁ hm₁ m₂ hm₂
      _ = (L : ℝ) * (∑ m ∈ Ico M (2 * M), ‖α m‖ ^ 2) + B₂ * (∑ m ∈ Ico M (2 * M), ‖α m‖) ^ 2 := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m₁ hm₁; simp [hm₁]
          · rw [sq, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m₁ _
            rw [Finset.mul_sum, Finset.mul_sum]
  exact le_trans hcs (mul_le_mul_of_nonneg_left hexpand (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- **Type II Swap Symmetry (`m ↔ k`)**: Swapping the roles of `m ∈ [M, 2M)` and `k ∈ [L, 2L)`
preserves the bilinear sum identically, so Cauchy-Schwarz can always place the smaller
variable `min M L < √a'` on the outside and the larger variable `max M L > √a / 2` on the inside. -/
theorem typeII_box_swap (M L a a' : ℕ) (α β F : ℕ → ℂ) :
    ∑ m ∈ Ico M (2 * M), α m *
        ∑ k ∈ (Ico L (2 * L)).filter (fun k => a ≤ m * k ∧ m * k < a'), β k * F (m * k) =
      ∑ k ∈ Ico L (2 * L), β k *
        ∑ m ∈ (Ico M (2 * M)).filter (fun m => a ≤ k * m ∧ k * m < a'), α m * F (k * m) := by
  have h1 : ∀ m ∈ Ico M (2 * M),
      α m * ∑ k ∈ (Ico L (2 * L)).filter (fun k => a ≤ m * k ∧ m * k < a'), β k * F (m * k) =
      ∑ k ∈ Ico L (2 * L), if a ≤ m * k ∧ m * k < a' then α m * (β k * F (m * k)) else 0 := by
    intro m _; rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring
  have h2 : ∀ k ∈ Ico L (2 * L),
      β k * ∑ m ∈ (Ico M (2 * M)).filter (fun m => a ≤ k * m ∧ k * m < a'), α m * F (k * m) =
      ∑ m ∈ Ico M (2 * M), if a ≤ m * k ∧ m * k < a' then α m * (β k * F (m * k)) else 0 := by
    intro k _; rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _
    rw [Nat.mul_comm k m]; split_ifs <;> ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

/-! ### 4. Dyadic Hyperbola Partition -/

lemma sum_Ico_pow_two_partition {α : Type*} [AddCommMonoid α] (f : ℕ → α) (K : ℕ) :
    ∑ n ∈ Ico 1 (2 ^ K), f n = ∑ i ∈ range K, ∑ n ∈ Ico (2 ^ i) (2 ^ (i + 1)), f n := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
    exact (Finset.sum_Ico_consecutive f h1 h2).symm

/-- Exact dyadic partition of a bilinear sum over `1 ≤ m < a'`, `1 ≤ k < a'`, `a ≤ m * k < a'`. -/
theorem bilinear_dyadic_partition (a a' : ℕ) (_ha : 1 ≤ a) (_ha' : 1 ≤ a') (α β F : ℕ → ℂ) :
    let K := Nat.log 2 a' + 1
    ∑ m ∈ Ico 1 a', α m *
        ∑ k ∈ (Ico 1 a').filter (fun k => a ≤ m * k ∧ m * k < a'), β k * F (m * k) =
      ∑ i ∈ range K, ∑ j ∈ range K,
        ∑ m ∈ Ico (2 ^ i) (2 ^ (i + 1)), α m *
          ∑ k ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter (fun k => a ≤ m * k ∧ m * k < a'),
            β k * F (m * k) := by
  intro K
  have ha'_lt : a' < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) a'
  have houter :
      ∑ m ∈ Ico 1 a', α m *
        ∑ k ∈ (Ico 1 a').filter (fun k => a ≤ m * k ∧ m * k < a'), β k * F (m * k) =
      ∑ m ∈ Ico 1 (2 ^ K), α m *
        ∑ k ∈ (Ico 1 (2 ^ K)).filter (fun k => a ≤ m * k ∧ m * k < a'), β k * F (m * k) := by
    have hsub : Ico 1 a' ⊆ Ico 1 (2 ^ K) := Finset.Ico_subset_Ico_right (le_of_lt ha'_lt)
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro m hm
      congr 1
      have hfilt : (Ico 1 a').filter (fun k => a ≤ m * k ∧ m * k < a') =
          (Ico 1 (2 ^ K)).filter (fun k => a ≤ m * k ∧ m * k < a') := by
        ext k; simp only [mem_filter, mem_Ico]
        have hm1 : 1 ≤ m := (mem_Ico.mp hm).1
        constructor
        · rintro ⟨⟨hk1, hka'⟩, hcond⟩; exact ⟨⟨hk1, lt_trans hka' ha'_lt⟩, hcond⟩
        · rintro ⟨⟨hk1, _⟩, hlo, hhi⟩
          have hka' : k < a' := lt_of_le_of_lt (Nat.le_mul_of_pos_left k (by omega)) hhi
          exact ⟨⟨hk1, hka'⟩, hlo, hhi⟩
      rw [hfilt]
    · intro m hm hnot
      have hma' : a' ≤ m := by simp only [mem_Ico] at hm hnot; omega
      have hemp : (Ico 1 (2 ^ K)).filter (fun k => a ≤ m * k ∧ m * k < a') = ∅ := by
        ext k; simp only [mem_filter, mem_Ico, notMem_empty, iff_false, not_and]
        intro hk _ hlt
        have : a' ≤ m * k := le_trans hma' (Nat.le_mul_of_pos_right m (by omega))
        omega
      rw [hemp, sum_empty, mul_zero]
  rw [houter, sum_Ico_pow_two_partition _ K]
  apply Finset.sum_congr rfl; intro i _
  have hinner : ∀ m ∈ Ico (2 ^ i) (2 ^ (i + 1)),
      α m * ∑ k ∈ (Ico 1 (2 ^ K)).filter (fun k => a ≤ m * k ∧ m * k < a'), β k * F (m * k) =
      ∑ j ∈ range K, α m *
        ∑ k ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter (fun k => a ≤ m * k ∧ m * k < a'), β k * F (m * k) := by
    intro m _
    rw [← Finset.mul_sum]; congr 1
    simp_rw [Finset.sum_filter]
    exact sum_Ico_pow_two_partition _ K
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]

lemma bilinear_box_eq_zero_of_hyperbola (M L a a' : ℕ) (α β F : ℕ → ℂ)
    (h : 4 * M * L ≤ a ∨ a' ≤ M * L) :
    ∑ m ∈ Ico M (2 * M), α m *
        ∑ k ∈ (Ico L (2 * L)).filter (fun k => a ≤ m * k ∧ m * k < a'), β k * F (m * k) = 0 := by
  apply Finset.sum_eq_zero; intro m hm
  have hemp : (Ico L (2 * L)).filter (fun k => a ≤ m * k ∧ m * k < a') = ∅ := by
    ext k; simp only [mem_filter, mem_Ico, notMem_empty, iff_false, not_and]
    intro hk hlo hhi
    rcases mem_Ico.mp hm with ⟨hm1, hm2⟩
    rcases hk with ⟨hk1, hk2⟩
    rcases h with h1 | h2
    · have : m * k < 2 * M * (2 * L) := Nat.mul_lt_mul'' hm2 hk2
      have : 2 * M * (2 * L) = 4 * M * L := by ring
      omega
    · have : M * L ≤ m * k := Nat.mul_le_mul hm1 hk1
      omega
  rw [hemp, sum_empty, mul_zero]

/-! ### 5. Exact Vaughan Bilinear Identity (Masked Form) -/

private theorem vaughan_identity_local (n U V : ℕ) (hU : 1 ≤ U) (hn : V < n) :
    Λ n =
      (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ))
      - (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) *
          ∑ e ∈ (n / d).divisors.filter (· ≤ V), Λ e)
      - (∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
          (∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / m)) := by
  have hn0 : n ≠ 0 := by omega
  have h12 :
      (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ))
      - (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) *
          ∑ e ∈ (n / d).divisors.filter (· ≤ V), Λ e) =
      ∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) *
        ∑ k ∈ (n / d).divisors.filter (V < ·), Λ k := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro d _
    rw [← mul_sub]; congr 1
    rw [(ArithmeticFunction.vonMangoldt_sum).symm]
    have hpart := Finset.sum_filter_add_sum_filter_not (n / d).divisors (· ≤ V) (fun k => Λ k)
    have hnot : (n / d).divisors.filter (fun k => ¬ k ≤ V) =
        (n / d).divisors.filter (V < ·) := by ext k; simp only [mem_filter, not_le]
    rw [hnot] at hpart; linarith
  have hswap :
      ∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) *
        ∑ k ∈ (n / d).divisors.filter (V < ·), Λ k =
      ∑ m ∈ n.divisors.filter (fun m => V < n / m),
        (∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / m) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    apply Finset.sum_nbij'
      (fun p : Σ _ : ℕ, ℕ => (⟨n / p.2, p.1⟩ : Σ _ : ℕ, ℕ))
      (fun q : Σ _ : ℕ, ℕ => (⟨q.2, n / q.1⟩ : Σ _ : ℕ, ℕ))
    · intro p hp; rcases p with ⟨d, k⟩
      simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨⟨hd_dvd, _⟩, hdU⟩, ⟨⟨hk_dvd, _⟩, hkV⟩⟩
      have hd0 : d ≠ 0 := by rintro rfl; simp at hd_dvd; exact hn0 hd_dvd
      have hdk_dvd : d * k ∣ n := by
        obtain ⟨q, hq⟩ := hk_dvd; refine ⟨q, ?_⟩
        calc n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm
          _ = d * (k * q) := by rw [hq]
          _ = d * k * q := by ring
      have hk_dvd_n : k ∣ n := dvd_trans (dvd_mul_left k d) hdk_dvd
      have hnk_dvd : n / k ∣ n := Nat.div_dvd_of_dvd hk_dvd_n
      have hnnk : n / (n / k) = k := Nat.div_div_self hk_dvd_n hn0
      have hd_dvd_nk : d ∣ n / k := by
        obtain ⟨q, hq⟩ := hdk_dvd; refine ⟨q, ?_⟩
        have h1 : k * (n / k) = n := Nat.mul_div_cancel' hk_dvd_n
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) (by linarith)
      have hnk0 : n / k ≠ 0 := by
        intro h0; have := Nat.mul_div_cancel' hk_dvd_n; rw [h0, mul_zero] at this; exact hn0 this.symm
      exact ⟨⟨⟨hnk_dvd, hn0⟩, by rwa [hnnk]⟩, ⟨⟨hd_dvd_nk, hnk0⟩, hdU⟩⟩
    · intro q hq; rcases q with ⟨m, d⟩
      simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hq ⊢
      rcases hq with ⟨⟨⟨hm_dvd, _⟩, hnmV⟩, ⟨⟨hd_dvd_m, hm0⟩, hdU⟩⟩
      have hd_dvd_n : d ∣ n := dvd_trans hd_dvd_m hm_dvd
      have hd0 : d ≠ 0 := by rintro rfl; simp at hd_dvd_m; exact hm0 hd_dvd_m
      have hnd0 : n / d ≠ 0 := by
        intro h0; have := Nat.mul_div_cancel' hd_dvd_n; rw [h0, mul_zero] at this; exact hn0 this.symm
      have hnm_dvd : n / m ∣ n / d := by
        obtain ⟨q, hq⟩ := hd_dvd_m; refine ⟨q, ?_⟩
        have h1 := Nat.mul_div_cancel' hd_dvd_n
        have h2 := Nat.mul_div_cancel' hm_dvd
        have h3 : d * (n / d) = d * ((n / m) * q) := by
          calc d * (n / d) = n := h1
            _ = m * (n / m) := h2.symm
            _ = (d * q) * (n / m) := by rw [hq]
            _ = d * ((n / m) * q) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) h3
      exact ⟨⟨⟨hd_dvd_n, hn0⟩, hdU⟩, ⟨⟨hnm_dvd, hnd0⟩, hnmV⟩⟩
    · intro p hp; rcases p with ⟨d, k⟩
      simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hp
      rcases hp with ⟨⟨⟨hd_dvd, _⟩, _⟩, ⟨⟨hk_dvd, _⟩, _⟩⟩
      have hk_dvd_n : k ∣ n := by
        obtain ⟨q, hq⟩ := hk_dvd; refine ⟨d * q, ?_⟩
        calc n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm
          _ = d * (k * q) := by rw [hq]
          _ = k * (d * q) := by ring
      ext
      · rfl
      · exact heq_of_eq (Nat.div_div_self hk_dvd_n hn0)
    · intro q hq; rcases q with ⟨m, d⟩
      simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hq
      ext
      · exact Nat.div_div_self hq.1.1.1 hn0
      · rfl
    · intro p hp; rcases p with ⟨d, k⟩
      simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hp
      rcases hp with ⟨⟨⟨hd_dvd, _⟩, _⟩, ⟨⟨hk_dvd, _⟩, _⟩⟩
      have hk_dvd_n : k ∣ n := by
        obtain ⟨q, hq⟩ := hk_dvd; refine ⟨d * q, ?_⟩
        calc n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm
          _ = d * (k * q) := by rw [hq]
          _ = k * (d * q) := by ring
      simp [Nat.div_div_self hk_dvd_n hn0]
  rw [h12, hswap]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (n.divisors.filter (fun m => V < n / m)) (· ≤ U)
    (fun m => (∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / m))
  have hlow :
      ∑ m ∈ (n.divisors.filter (fun m => V < n / m)).filter (· ≤ U),
        (∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / m) = Λ n := by
    have h1mem : 1 ∈ (n.divisors.filter (fun m => V < n / m)).filter (· ≤ U) := by
      simp [Nat.mem_divisors, hn0, hn, hU]
    rw [← Finset.add_sum_erase _ _ h1mem]
    have h1val : (∑ d ∈ (1 : ℕ).divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / 1) = Λ n := by
      have hfilt : (1 : ℕ).divisors.filter (· ≤ U) = {1} := by
        ext d; simp only [Nat.divisors_one, mem_filter, mem_singleton]
        constructor
        · exact And.left
        · rintro rfl; exact ⟨rfl, hU⟩
      rw [hfilt, sum_singleton, Nat.div_one]; simp
    have hrest :
        ∑ m ∈ ((n.divisors.filter (fun m => V < n / m)).filter (· ≤ U)).erase 1,
          (∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / m) = 0 := by
      apply Finset.sum_eq_zero; intro m hm
      simp only [mem_erase, mem_filter, Nat.mem_divisors] at hm
      rcases hm with ⟨hm1, ⟨⟨hm_dvd, _⟩, _⟩, hmU⟩
      have hm0 : m ≠ 0 := by rintro rfl; simp at hm_dvd; exact hn0 hm_dvd
      have hfilt : m.divisors.filter (· ≤ U) = m.divisors := by
        ext d; simp only [mem_filter, and_iff_left_iff_imp]
        intro hd; exact le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hmU
      rw [hfilt]
      have hmob : (∑ d ∈ m.divisors, (μ d : ℤ)) = 0 := by
        have h : (moebius * (zeta : ArithmeticFunction ℤ)) m = ∑ d ∈ m.divisors, (μ d : ℤ) :=
          ArithmeticFunction.coe_mul_zeta_apply
        rw [ArithmeticFunction.moebius_mul_coe_zeta] at h
        have h1 : (1 : ArithmeticFunction ℤ) m = 0 := by simp [hm1]
        linarith
      have hmob_r : (∑ d ∈ m.divisors, (μ d : ℝ)) = 0 := by exact_mod_cast hmob
      rw [hmob_r, zero_mul]
    rw [h1val, hrest, add_zero]
  have hhigh :
      ((n.divisors.filter (fun m => V < n / m)).filter (fun m => ¬ m ≤ U)) =
      n.divisors.filter (fun m => U < m ∧ V < n / m) := by ext m; simp only [mem_filter, not_le]; tauto
  rw [hlow, hhigh] at hsplit; linarith

/-- Masked bilinear Vaughan decomposition on `Ico 1 a' × Ico 1 a'` (ready for dyadic partition). -/
theorem vaughan_bilinear_masked (a a' U V : ℕ) (hU : 1 ≤ U) (hVa : V < a) (F : ℕ → ℂ) :
    let α₁ : ℕ → ℂ := fun d => if d ≤ U then ((μ d : ℝ) : ℂ) else 0
    let α₂ : ℕ → ℂ := fun m => if m ≤ U * V then
      ((∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V), (μ d : ℝ) * Λ (m / d) : ℝ) : ℂ) else 0
    let α₃ : ℕ → ℂ := fun m => if U < m then ((∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ) : ℝ) : ℂ) else 0
    let β₃ : ℕ → ℂ := fun k => if V < k then ((Λ k : ℝ) : ℂ) else 0
    ∑ n ∈ Ico a a', ((Λ n : ℝ) : ℂ) * F n =
      (∑ d ∈ Ico 1 a', α₁ d *
        ∑ k ∈ (Ico 1 a').filter (fun k => a ≤ d * k ∧ d * k < a'),
          ((Real.log (k : ℝ) : ℝ) : ℂ) * F (d * k))
      - (∑ m ∈ Ico 1 a', α₂ m *
          ∑ k ∈ (Ico 1 a').filter (fun k => a ≤ m * k ∧ m * k < a'), F (m * k))
      - (∑ m ∈ Ico 1 a', α₃ m *
          ∑ k ∈ (Ico 1 a').filter (fun k => a ≤ m * k ∧ m * k < a'), β₃ k * F (m * k)) := by
  intro α₁ α₂ α₃ β₃
  have ha1 : 1 ≤ a := by omega
  have hreidx : ∀ (g : ℕ → ℕ → ℂ),
      ∑ n ∈ Ico a a', ∑ m ∈ n.divisors, g m (n / m) =
        ∑ m ∈ Ico 1 a', ∑ k ∈ (Ico 1 a').filter (fun k => a ≤ m * k ∧ m * k < a'), g m k := by
    intro g
    rw [Finset.sum_sigma', Finset.sum_sigma']
    apply Finset.sum_nbij'
      (fun p : Σ _ : ℕ, ℕ => (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ))
      (fun q : Σ _ : ℕ, ℕ => (⟨q.1 * q.2, q.1⟩ : Σ _ : ℕ, ℕ))
    · intro p hp; rcases p with ⟨n, m⟩
      simp only [mem_sigma, mem_Ico, mem_filter, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨han, hna'⟩, hm_dvd, hn0⟩
      have hm1 : 1 ≤ m := Nat.pos_of_dvd_of_pos hm_dvd (by omega)
      have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm_dvd
      have hnm1 : 1 ≤ n / m := by
        by_contra hlt
        have h0 : n / m = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hlt)
        rw [h0, mul_zero] at hmul
        exact hn0 hmul.symm
      have hma' : m < a' := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hm_dvd) hna'
      have hnma' : n / m < a' := lt_of_le_of_lt (Nat.div_le_self n m) hna'
      refine ⟨⟨hm1, hma'⟩, ⟨hnm1, hnma'⟩, ?_, ?_⟩
      · rwa [hmul]
      · rwa [hmul]
    · intro q hq; rcases q with ⟨m, k⟩
      simp only [mem_sigma, mem_Ico, mem_filter, Nat.mem_divisors] at hq ⊢
      rcases hq with ⟨⟨hm1, _⟩, ⟨hk1, _⟩, hlo, hhi⟩
      exact ⟨⟨hlo, hhi⟩, dvd_mul_right m k, by omega⟩
    · intro p hp; rcases p with ⟨n, m⟩
      simp only [mem_sigma, Nat.mem_divisors] at hp
      ext
      · exact Nat.mul_div_cancel' hp.2.1
      · rfl
    · intro q hq; rcases q with ⟨m, k⟩
      simp only [mem_sigma, mem_Ico] at hq
      ext
      · rfl
      · exact heq_of_eq (Nat.mul_div_cancel_left k (by omega : 0 < m))
    · intro _ _; rfl
  have hpt :
      ∑ n ∈ Ico a a', ((Λ n : ℝ) : ℂ) * F n =
        (∑ n ∈ Ico a a', ∑ d ∈ n.divisors, α₁ d * (((Real.log ((n / d : ℕ) : ℝ) : ℝ) : ℂ) * F n))
        - (∑ n ∈ Ico a a', ∑ m ∈ n.divisors, α₂ m * F n)
        - (∑ n ∈ Ico a a', ∑ m ∈ n.divisors, α₃ m * (β₃ (n / m) * F n)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro n hn
    have hVn : V < n := lt_of_lt_of_le hVa (mem_Ico.mp hn).1
    have hn0 : n ≠ 0 := by omega
    have hv := congrArg (fun x : ℝ => (x : ℂ) * F n) (vaughan_identity_local n U V hU hVn)
    simp only [Complex.ofReal_sub, sub_mul] at hv
    rw [hv]; congr 1; congr 1
    · rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro d _
      by_cases hd : d ≤ U
      · simp only [α₁, hd, ↓reduceIte, Complex.ofReal_mul]; ring
      · simp [α₁, hd]
    · have hgroup :
          ∑ d ∈ n.divisors.filter (· ≤ U),
            (μ d : ℝ) * ∑ e ∈ (n / d).divisors.filter (· ≤ V), Λ e =
          ∑ m ∈ n.divisors.filter (· ≤ U * V),
            ∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V), (μ d : ℝ) * Λ (m / d) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma', Finset.sum_sigma']
        apply Finset.sum_nbij'
          (fun p : Σ _ : ℕ, ℕ => (⟨p.1 * p.2, p.1⟩ : Σ _ : ℕ, ℕ))
          (fun q : Σ _ : ℕ, ℕ => (⟨q.2, q.1 / q.2⟩ : Σ _ : ℕ, ℕ))
        · intro p hp; rcases p with ⟨d, e⟩
          simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hp ⊢
          rcases hp with ⟨⟨⟨hd_dvd, _⟩, hdU⟩, ⟨⟨he_dvd, _⟩, heV⟩⟩
          have hd0 : d ≠ 0 := by rintro rfl; simp at hd_dvd; exact hn0 hd_dvd
          have hde_dvd : d * e ∣ n := by
            obtain ⟨q, hq⟩ := he_dvd; refine ⟨q, ?_⟩
            calc n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm
              _ = d * (e * q) := by rw [hq]
              _ = d * e * q := by ring
          have hde0 : d * e ≠ 0 := by rintro h0; rw [h0] at hde_dvd; exact hn0 (zero_dvd_iff.mp hde_dvd)
          exact ⟨⟨⟨hde_dvd, hn0⟩, Nat.mul_le_mul hdU heV⟩,
            ⟨dvd_mul_right d e, hde0⟩, hdU, by rwa [Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd0)]⟩
        · intro q hq; rcases q with ⟨m, d⟩
          simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hq ⊢
          rcases hq with ⟨⟨⟨hm_dvd, _⟩, _⟩, ⟨⟨hd_dvd_m, hm0⟩, hdU, hmdV⟩⟩
          have hd_dvd_n : d ∣ n := dvd_trans hd_dvd_m hm_dvd
          have hd0 : d ≠ 0 := by rintro rfl; simp at hd_dvd_m; exact hm0 hd_dvd_m
          have hnd0 : n / d ≠ 0 := by
            intro h0; have := Nat.mul_div_cancel' hd_dvd_n; rw [h0, mul_zero] at this; exact hn0 this.symm
          have hmd_dvd_nd : m / d ∣ n / d := by
            obtain ⟨q, hq⟩ := hm_dvd; refine ⟨q, ?_⟩
            have h1 := Nat.mul_div_cancel' hd_dvd_n
            have h2 := Nat.mul_div_cancel' hd_dvd_m
            have h3 : d * (n / d) = d * ((m / d) * q) := by
              calc d * (n / d) = n := h1
                _ = m * q := hq
                _ = (d * (m / d)) * q := by rw [h2]
                _ = d * ((m / d) * q) := by ring
            exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) h3
          exact ⟨⟨⟨hd_dvd_n, hn0⟩, hdU⟩, ⟨⟨hmd_dvd_nd, hnd0⟩, hmdV⟩⟩
        · intro p hp; rcases p with ⟨d, e⟩
          simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hp
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hp.1.1.1 (Nat.pos_of_ne_zero hn0)
          ext
          · rfl
          · exact heq_of_eq (Nat.mul_div_cancel_left e hdpos)
        · intro q hq; rcases q with ⟨m, d⟩
          simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hq
          ext
          · exact Nat.mul_div_cancel' hq.2.1.1
          · rfl
        · intro p hp; rcases p with ⟨d, e⟩
          simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hp
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hp.1.1.1 (Nat.pos_of_ne_zero hn0)
          rw [Nat.mul_div_cancel_left e hdpos]
      rw [hgroup, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro m _
      by_cases hm : m ≤ U * V <;> simp [α₂, hm]
    · rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro m _
      by_cases h1 : U < m <;> by_cases h2 : V < n / m <;> simp [α₃, β₃, h1, h2, mul_assoc]
  rw [hpt]
  congr 1; congr 1
  · have := hreidx (fun d k => α₁ d * (((Real.log (k : ℝ) : ℝ) : ℂ) * F (d * k)))
    convert this using 1
    · apply Finset.sum_congr rfl; intro n _; apply Finset.sum_congr rfl; intro d hd
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    · apply Finset.sum_congr rfl; intro d _; rw [Finset.mul_sum]
  · have := hreidx (fun m k => α₂ m * F (m * k))
    convert this using 1
    · apply Finset.sum_congr rfl; intro n _; apply Finset.sum_congr rfl; intro m hm
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)]
    · apply Finset.sum_congr rfl; intro m _; rw [Finset.mul_sum]
  · have := hreidx (fun m k => α₃ m * (β₃ k * F (m * k)))
    convert this using 1
    · apply Finset.sum_congr rfl; intro n _; apply Finset.sum_congr rfl; intro m hm
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)]
    · apply Finset.sum_congr rfl; intro m _; rw [Finset.mul_sum]

/-! ### 6. End-to-End PR Arithmetic Assembly Theorem -/

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  simp only [e]
  have h : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma log_le_rpow_div (x ε : ℝ) (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 ε)
  rw [Real.log_rpow hx0] at h1
  exact (le_div_iff₀ hε).mpr (by linarith)

lemma rpow_shell_le (b L : ℕ) (hb : 2 ≤ b) (hL : 1 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ((b ^ (Nat.log b L + 1) : ℕ) : ℝ) ^ (1 - δ) ≤ (b : ℝ) * (L : ℝ) ^ (1 - δ) := by
  obtain ⟨_, _, _, h4⟩ := single_shell_cover b L hb hL
  have hcast : ((b ^ (Nat.log b L + 1) : ℕ) : ℝ) ≤ (b : ℝ) * (L : ℝ) := by exact_mod_cast h4
  have h1 : ((b ^ (Nat.log b L + 1) : ℕ) : ℝ) ^ (1 - δ) ≤ ((b : ℝ) * (L : ℝ)) ^ (1 - δ) :=
    Real.rpow_le_rpow (by positivity) hcast (by linarith)
  rw [Real.mul_rpow (by positivity) (by positivity)] at h1
  have hb_rpow : (b : ℝ) ^ (1 - δ) ≤ (b : ℝ) := by
    calc (b : ℝ) ^ (1 - δ) ≤ (b : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ b)) (by linarith)
      _ = (b : ℝ) := Real.rpow_one _
  exact le_trans h1 (mul_le_mul_of_nonneg_right hb_rpow (by positivity))

set_option maxHeartbeats 800000 in
/-- **End-to-End PR Arithmetic Assembly Theorem (`pr_assembly_end_to_end`)**:
For EVERY base `b ≥ 2`, EVERY `P : ℤ[X]`, EVERY `γ : ℝ`, EVERY `D : ℕ`, and ANY exponents
`0 < θ₂ < min (θ₁ / 2) (1 / 3)` and `0 < δ₁, δ₂ ≤ 1 / 2`:
Shift-free extended-shell Type I (`TypeIShellSpec`) and Type II (`TypeIIShellSpec`) bounds
on `[b^(ν - 1), 2 b^ν)` imply an explicit power-saving bound on
`∑_{n ∈ [a, a')} Λ(n) e(γ s_b(P(n)) + R(n))` for all `N ≤ a ≤ a' ≤ 2N` and `deg R ≤ D`,
with explicit exponent `c = (1/2) * min ((1 - 2θ) δ₁, θ / 2, δ₂ / 4)`! -/
theorem pr_assembly_end_to_end
    (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (γ : ℝ) (D : ℕ)
    (θ₁ θ₂ δ₁ δ₂ : ℝ)
    (hθ₂ : 0 < θ₂) (hθ_gap : θ₂ < min (θ₁ / 2) (1 / 3))
    (hδ₁ : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1 / 2) (hδ₂ : 0 < δ₂) (hδ₂_le : δ₂ ≤ 1 / 2)
    (hT1 : TypeIShellSpec b P γ D θ₁ δ₁)
    (hT2 : TypeIIShellSpec b P γ D θ₂ δ₂) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', ((Λ n : ℝ) : ℂ) * e (γ * (sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) := by
  obtain ⟨C₁, hC₁_nn, N₁, hT1_bound⟩ := hT1
  obtain ⟨C₂, hC₂_nn, N₂, hT2_bound⟩ := hT2
  let θ : ℝ := (θ₂ + min (θ₁ / 2) (1 / 3)) / 2
  have hθ_gt_θ₂ : θ₂ < θ := by dsimp [θ]; linarith
  have hθ_lt_min : θ < min (θ₁ / 2) (1 / 3) := by dsimp [θ]; linarith
  have hθ_lt_half_θ₁ : 2 * θ < θ₁ := by have := lt_of_lt_of_le hθ_lt_min (min_le_left _ _); linarith
  have hθ_lt_third : θ < 1 / 3 := lt_of_lt_of_le hθ_lt_min (min_le_right _ _)
  have hθ_pos : 0 < θ := lt_trans hθ₂ hθ_gt_θ₂
  have h1m2θ_pos : 0 < 1 - 2 * θ := by linarith
  let c_raw : ℝ := min ((1 - 2 * θ) * δ₁) (min (θ / 2) (δ₂ / 4))
  have hc_raw_pos : 0 < c_raw := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hc_raw_le : c_raw ≤ 1 / 6 :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
  let c : ℝ := c_raw / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  let ε : ℝ := c / 8
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C_div, hC_div_pos, hdiv_bound⟩ := divisor_card_le_rpow ε hε_pos
  have hev_U : ∀ᶠ N : ℕ in Filter.atTop,
      4 ≤ (N : ℝ) ^ θ ∧ 2 * (N : ℝ) ^ θ₂ + 4 ≤ (N : ℝ) ^ θ := by
    have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (θ - θ₂)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < θ - θ₂)).comp tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ θ) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hθ_pos).comp tendsto_natCast_atTop_atTop
    filter_upwards [h1.eventually_ge_atTop 4, h2.eventually_ge_atTop 8, Filter.eventually_ge_atTop 16]
      with N hN1 hN2 hN16
    refine ⟨by linarith, ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hsplit : (N : ℝ) ^ θ = (N : ℝ) ^ θ₂ * (N : ℝ) ^ (θ - θ₂) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ θ₂ := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (le_of_lt hθ₂)
    have h4 : 4 * (N : ℝ) ^ θ₂ ≤ (N : ℝ) ^ θ := by rw [hsplit]; nlinarith
    linarith
  rw [Filter.eventually_atTop] at hev_U
  obtain ⟨N_U, hN_U⟩ := hev_U
  let N₀ : ℕ := max (max N₁ N₂) (max N_U 16)
  let L_const : ℝ := 4 / ε
  let C_box : ℝ := (2 * L_const) ^ 2
  let C_T1 : ℝ := C_box * (2 * L_const) * (8 * (b : ℝ) * C₁)
  let C_T2 : ℝ := C_box * L_const * (8 * (b : ℝ) * C₁)
  let C_A : ℝ := max (C_div * 2) L_const
  let C_T3 : ℝ := C_box * (4 * C_A ^ 2 + 3 * Real.sqrt (C₂ * (b : ℝ)) * C_A ^ 2)
  refine ⟨c, hc_pos, C_T1 + C_T2 + C_T3, N₀, ?_⟩
  intro N hN a a' ha ha' R hR
  have hN16 : 16 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNU := hN_U N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  by_cases haa' : a' ≤ a
  · rw [Ico_eq_empty_of_le haa', sum_empty, norm_zero]
    have hnn : 0 ≤ C_T1 + C_T2 + C_T3 := by
      dsimp [C_T1, C_T2, C_T3, C_box, L_const, C_A]; positivity
    positivity
  have ha_lt_a' : a < a' := Nat.lt_of_not_ge haa'
  have ha1 : 1 ≤ a := by omega
  have ha'1 : 1 ≤ a' := by omega
  let U : ℕ := Nat.floor ((N : ℝ) ^ θ)
  have hU_le_rpow : (U : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by positivity)
  have hrpow_lt_U1 : (N : ℝ) ^ θ < (U : ℝ) + 1 := Nat.lt_floor_add_one _
  have hU_ge3 : 3 ≤ U := by
    have : (3 : ℝ) < (U : ℝ) := by linarith [hNU.1]
    exact_mod_cast le_of_lt this
  have hU_lt_N : U < N := by
    have h1 : (N : ℝ) ^ θ < (N : ℝ) := by
      calc (N : ℝ) ^ θ < (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < N)) (by linarith)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast lt_of_le_of_lt hU_le_rpow h1
  have hUa : U < a := lt_of_lt_of_le hU_lt_N ha
  have hU2_le_N2θ : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 * θ) := by
    push_cast
    calc (U : ℝ) * (U : ℝ) ≤ (N : ℝ) ^ θ * (N : ℝ) ^ θ :=
          mul_le_mul hU_le_rpow hU_le_rpow (by positivity) (by positivity)
      _ = (N : ℝ) ^ (2 * θ) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
  have hU2_le_Nθ₁ : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ θ₁ :=
    le_trans hU2_le_N2θ (Real.rpow_le_rpow_of_exponent_le hN_ge1 (le_of_lt hθ_lt_half_θ₁))
  have hU_le_Nθ₁ : (U : ℝ) ≤ (N : ℝ) ^ θ₁ :=
    le_trans (by exact_mod_cast Nat.le_mul_self U) hU2_le_Nθ₁
  have h2N_rpow_ε : (2 * (N : ℝ)) ^ ε ≤ 2 * (N : ℝ) ^ ε := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc (2 : ℝ) ^ ε ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [ε, c]; linarith)
      _ = 2 := Real.rpow_one 2
  have hlog2N_half : Real.log (2 * (N : ℝ)) ≤ (L_const / 2) * (N : ℝ) ^ ε := by
    have h1 := log_le_rpow_div (2 * (N : ℝ)) ε (by linarith) hε_pos
    calc Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ ε / ε := h1
      _ ≤ (2 * (N : ℝ) ^ ε) / ε := div_le_div_of_nonneg_right h2N_rpow_ε (le_of_lt hε_pos)
      _ = (L_const / 2) * (N : ℝ) ^ ε := by dsimp [L_const]; ring
  have hlog2N : Real.log (2 * (N : ℝ)) ≤ L_const * (N : ℝ) ^ ε := by
    have : (0 : ℝ) ≤ L_const * (N : ℝ) ^ ε := by dsimp [L_const]; positivity
    linarith
  have hlog4N : Real.log (4 * (N : ℝ)) ≤ L_const * (N : ℝ) ^ ε := by
    have h1 : Real.log (4 * (N : ℝ)) = Real.log 2 + Real.log (2 * (N : ℝ)) := by
      rw [show (4 * (N : ℝ)) = 2 * (2 * (N : ℝ)) by ring, Real.log_mul (by norm_num) (by positivity)]
    have hlog2 : Real.log 2 ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  let K : ℕ := Nat.log 2 a' + 1
  have hK_ub : (K : ℝ) ≤ 2 * L_const * (N : ℝ) ^ ε := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 a') ≤ (a' : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : a' ≠ 0)
    have hlog_pow : (Nat.log 2 a' : ℝ) * Real.log 2 ≤ Real.log (a' : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
    have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hloga'_le : Real.log (a' : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by exact_mod_cast ha'1) (by exact_mod_cast ha')
    have hlog_le : (Nat.log 2 a' : ℝ) ≤ 2 * Real.log (2 * (N : ℝ)) := by nlinarith
    have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN_ge1 (le_of_lt hε_pos)
    have hL_ge : (1 : ℝ) ≤ L_const := by
      dsimp [L_const]; rw [le_div_iff₀ hε_pos]; dsimp [ε, c]; linarith
    have hKcast : (K : ℝ) = (Nat.log 2 a' : ℝ) + 1 := by simp [K]
    nlinarith
  have hK2_ub : ((K : ℝ) ^ 2) ≤ C_box * (N : ℝ) ^ (2 * ε) := by
    have h1 : (K : ℝ) ^ 2 ≤ (2 * L_const * (N : ℝ) ^ ε) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hK_ub 2
    have h2 : (2 * L_const * (N : ℝ) ^ ε) ^ 2 = C_box * (N : ℝ) ^ (2 * ε) := by
      dsimp [C_box]
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ε) 2, ← Real.rpow_mul (by positivity)]
      congr 2; push_cast; ring
    linarith
  -- Helper for Type I geometric factor: M * (b * L^(1 - δ₁)) ≤ 8 * b * N^(1 - (1 - 2θ)δ₁)
  have hTI_geom : ∀ M L : ℕ, 1 ≤ M → M ≤ U * U → 1 ≤ L → N < 4 * M * L → M * L < 2 * N →
      (M : ℝ) * ((b : ℝ) * (L : ℝ) ^ (1 - δ₁)) ≤ 8 * (b : ℝ) * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁) := by
    intro M L hM1 hMU2 hL1 hML_lo hML_hi
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hM_le_N2θ : (M : ℝ) ≤ (N : ℝ) ^ (2 * θ) := le_trans (by exact_mod_cast hMU2) hU2_le_N2θ
    have hL_ge : (N : ℝ) ^ (1 - 2 * θ) / 4 ≤ (L : ℝ) := by
      have h1 : (N : ℝ) < 4 * (M : ℝ) * (L : ℝ) := by exact_mod_cast hML_lo
      have h2 : 4 * (M : ℝ) * (L : ℝ) ≤ 4 * (N : ℝ) ^ (2 * θ) * (L : ℝ) := by nlinarith
      have h3 : (N : ℝ) / (4 * (N : ℝ) ^ (2 * θ)) ≤ (L : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have h4 : (N : ℝ) / (4 * (N : ℝ) ^ (2 * θ)) = (N : ℝ) ^ (1 - 2 * θ) / 4 := by
        rw [Real.rpow_sub hN_pos, Real.rpow_one]; ring
      linarith
    have hL_neg_δ₁ : (L : ℝ) ^ (-δ₁) ≤ 4 * (N : ℝ) ^ (-((1 - 2 * θ) * δ₁)) := by
      have h1 : (L : ℝ) ^ (-δ₁) ≤ ((N : ℝ) ^ (1 - 2 * θ) / 4) ^ (-δ₁) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hL_ge (by linarith)
      rw [Real.div_rpow (by positivity) (by norm_num),
          ← Real.rpow_mul (by positivity)] at h1
      have h4inv : ((4 : ℝ) ^ (-δ₁))⁻¹ = (4 : ℝ) ^ δ₁ := by
        rw [Real.rpow_neg (by norm_num), inv_inv]
      have h4le : (4 : ℝ) ^ δ₁ ≤ 4 := by
        calc (4 : ℝ) ^ δ₁ ≤ (4 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := Real.rpow_one 4
      rw [div_eq_mul_inv, h4inv] at h1
      have hmul : (N : ℝ) ^ ((1 - 2 * θ) * -δ₁) * (4 : ℝ) ^ δ₁ ≤
          4 * (N : ℝ) ^ (-((1 - 2 * θ) * δ₁)) := by
        have heq : (1 - 2 * θ) * -δ₁ = -((1 - 2 * θ) * δ₁) := by ring
        rw [heq, mul_comm]
        exact mul_le_mul_of_nonneg_right h4le (by positivity)
      exact le_trans h1 hmul
    have hML_r : (M : ℝ) * (L : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast le_of_lt hML_hi
    have hsplitL : (L : ℝ) ^ (1 - δ₁) = (L : ℝ) * (L : ℝ) ^ (-δ₁) := by
      rw [sub_eq_add_neg, Real.rpow_add hL_pos, Real.rpow_one]
    have hsplitN : (N : ℝ) * (N : ℝ) ^ (-((1 - 2 * θ) * δ₁)) = (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁) := by
      have heq : (1 - (1 - 2 * θ) * δ₁ : ℝ) = 1 + -((1 - 2 * θ) * δ₁) := by ring
      rw [heq, Real.rpow_add hN_pos, Real.rpow_one]
    calc (M : ℝ) * ((b : ℝ) * (L : ℝ) ^ (1 - δ₁))
        = (b : ℝ) * ((M : ℝ) * (L : ℝ)) * (L : ℝ) ^ (-δ₁) := by rw [hsplitL]; ring
      _ ≤ (b : ℝ) * (2 * (N : ℝ)) * (4 * (N : ℝ) ^ (-((1 - 2 * θ) * δ₁))) := by
          apply mul_le_mul _ hL_neg_δ₁ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hML_r (by positivity)
      _ = 8 * (b : ℝ) * ((N : ℝ) * (N : ℝ) ^ (-((1 - 2 * θ) * δ₁))) := by ring
      _ = 8 * (b : ℝ) * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁) := by rw [hsplitN]
  -- Define F(x) = e(γ s_b(P(x)) + R(x))
  let F : ℕ → ℂ := fun x => e (γ * (sb b (P.eval (x : ℤ)) : ℝ) + R.eval (x : ℝ))
  have hF_norm : ∀ x, ‖F x‖ ≤ 1 := fun x => le_of_eq (norm_e _)
  rw [vaughan_bilinear_masked a a' U U (by omega) hUa F]
  let α₁ : ℕ → ℂ := fun d => if d ≤ U then ((μ d : ℝ) : ℂ) else 0
  let α₂ : ℕ → ℂ := fun m => if m ≤ U * U then
    ((∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ U), (μ d : ℝ) * Λ (m / d) : ℝ) : ℂ) else 0
  let α₃ : ℕ → ℂ := fun m => if U < m then ((∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ) : ℝ) : ℂ) else 0
  let β₃ : ℕ → ℂ := fun k => if U < k then ((Λ k : ℝ) : ℂ) else 0
  -- Term 1 bound
  have hTerm1 :
      ‖∑ d ∈ Ico 1 a', α₁ d *
          ∑ k ∈ (Ico 1 a').filter (fun k => a ≤ d * k ∧ d * k < a'),
            ((Real.log (k : ℝ) : ℝ) : ℂ) * F (d * k)‖ ≤ C_T1 * (N : ℝ) ^ (1 - c) := by
    rw [bilinear_dyadic_partition a a' ha1 ha'1 α₁ (fun k => ((Real.log (k : ℝ) : ℝ) : ℂ)) F]
    have hbox : ∀ i ∈ range K, ∀ j ∈ range K,
        ‖∑ d ∈ Ico (2 ^ i) (2 ^ (i + 1)), α₁ d *
            ∑ k ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter (fun k => a ≤ d * k ∧ d * k < a'),
              ((Real.log (k : ℝ) : ℝ) : ℂ) * F (d * k)‖ ≤
          (2 * L_const) * (8 * (b : ℝ) * C₁) * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁ + ε) := by
      intro i _ j _
      let M := 2 ^ i
      let L := 2 ^ j
      have hM1 : 1 ≤ M := Nat.one_le_pow i 2 (by norm_num)
      have hL1 : 1 ≤ L := Nat.one_le_pow j 2 (by norm_num)
      have h2M : 2 ^ (i + 1) = 2 * M := by dsimp [M]; ring
      have h2L : 2 ^ (j + 1) = 2 * L := by dsimp [L]; ring
      rw [h2M, h2L]
      by_cases hhyp : 4 * M * L ≤ a ∨ a' ≤ M * L
      · rw [bilinear_box_eq_zero_of_hyperbola M L a a' α₁ _ F hhyp, norm_zero]
        dsimp [L_const]; positivity
      push Not at hhyp
      rcases hhyp with ⟨hML_lo, hML_hi⟩
      by_cases hMU : U < M
      · have : ∑ d ∈ Ico M (2 * M), α₁ d *
            ∑ k ∈ (Ico L (2 * L)).filter (fun k => a ≤ d * k ∧ d * k < a'),
              ((Real.log (k : ℝ) : ℝ) : ℂ) * F (d * k) = 0 := by
          apply Finset.sum_eq_zero; intro d hd
          have := (mem_Ico.mp hd).1
          simp [α₁, not_le.mpr (lt_of_lt_of_le hMU this)]
        rw [this, norm_zero]; dsimp [L_const]; positivity
      have hM_le_U : M ≤ U := le_of_not_gt hMU
      have hN_lt_4ML : N < 4 * M * L := lt_of_le_of_lt ha hML_lo
      have hML_lt_2N : M * L < 2 * N := lt_of_lt_of_le hML_hi ha'
      let B₁ : ℝ := C₁ * ((b ^ (Nat.log b L + 1) : ℕ) : ℝ) ^ (1 - δ₁)
      have hB₁_nn : 0 ≤ B₁ := by positivity
      have hShell : ∀ d ∈ Ico M (2 * M), α₁ d ≠ 0 → d * L < a' →
          ∀ u v : ℕ, b ^ (Nat.log b L) ≤ u → v ≤ 2 * b ^ (Nat.log b L + 1) →
            ‖∑ k ∈ Ico u v, F (d * k)‖ ≤ B₁ := by
        intro d hd hα hdL u v hu hv
        have hdU : d ≤ U := by by_contra h; exact hα (by simp [α₁, h])
        have hd1 : 1 ≤ d := le_trans hM1 (mem_Ico.mp hd).1
        have hd_le_Nθ₁ : (d : ℝ) ≤ (N : ℝ) ^ θ₁ := le_trans (by exact_mod_cast hdU) hU_le_Nθ₁
        have h4dL : N < 4 * d * L := by have := (mem_Ico.mp hd).1; nlinarith
        exact hT1_bound N hN1 d L hd1 hd_le_Nθ₁ hL1 h4dL (lt_of_lt_of_le hdL ha') u v hu hv R hR
      have hti := typeI_log_single_shell_masked b M L a a' hb hM1 hL1 α₁ F B₁ hB₁_nn hShell
      have hsum_α₁ : ∑ d ∈ Ico M (2 * M), ‖α₁ d‖ ≤ (M : ℝ) := by
        calc ∑ d ∈ Ico M (2 * M), ‖α₁ d‖ ≤ ∑ _d ∈ Ico M (2 * M), (1 : ℝ) := by
              apply Finset.sum_le_sum; intro d _
              by_cases hd : d ≤ U
              · simp only [α₁, hd, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
                exact abs_moebius_le_one d
              · simp [α₁, hd]
          _ = (M : ℝ) := by
              simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
              have hsub : 2 * M - M = M := by omega
              rw [hsub]
      have hlog2L : Real.log ((2 * L : ℕ) : ℝ) ≤ L_const * (N : ℝ) ^ ε := by
        have h2L_le : ((2 * L : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
          have : L < 2 * N := lt_of_le_of_lt (Nat.le_mul_of_pos_left L (by omega)) hML_lt_2N
          exact_mod_cast (by omega : 2 * L ≤ 4 * N)
        exact le_trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * L)) h2L_le) hlog4N
      have hB₁_le : B₁ ≤ C₁ * ((b : ℝ) * (L : ℝ) ^ (1 - δ₁)) :=
        mul_le_mul_of_nonneg_left (rpow_shell_le b L hb hL1 hδ₁ (by linarith)) hC₁_nn
      have hgeom := hTI_geom M L hM1 (le_trans hM_le_U (Nat.le_mul_self U)) hL1 hN_lt_4ML hML_lt_2N
      have hMB : (∑ d ∈ Ico M (2 * M), ‖α₁ d‖) * B₁ ≤
          8 * (b : ℝ) * C₁ * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁) := by
        calc (∑ d ∈ Ico M (2 * M), ‖α₁ d‖) * B₁
            ≤ (M : ℝ) * (C₁ * ((b : ℝ) * (L : ℝ) ^ (1 - δ₁))) :=
              mul_le_mul hsum_α₁ hB₁_le hB₁_nn (by positivity)
          _ = C₁ * ((M : ℝ) * ((b : ℝ) * (L : ℝ) ^ (1 - δ₁))) := by ring
          _ ≤ C₁ * (8 * (b : ℝ) * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁)) :=
              mul_le_mul_of_nonneg_left hgeom hC₁_nn
          _ = 8 * (b : ℝ) * C₁ * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁) := by ring
      calc ‖∑ d ∈ Ico M (2 * M), α₁ d *
              ∑ k ∈ (Ico L (2 * L)).filter (fun k => a ≤ d * k ∧ d * k < a'),
                ((Real.log (k : ℝ) : ℝ) : ℂ) * F (d * k)‖
          ≤ (2 * Real.log ((2 * L : ℕ) : ℝ)) * ((∑ d ∈ Ico M (2 * M), ‖α₁ d‖) * B₁) := by linarith
        _ ≤ (2 * (L_const * (N : ℝ) ^ ε)) * (8 * (b : ℝ) * C₁ * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁)) :=
            mul_le_mul (by linarith) hMB (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hB₁_nn)
              (by dsimp [L_const]; positivity)
        _ = (2 * L_const) * (8 * (b : ℝ) * C₁) * ((N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁) * (N : ℝ) ^ ε) := by ring
        _ = (2 * L_const) * (8 * (b : ℝ) * C₁) * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁ + ε) := by
            rw [← Real.rpow_add hN_pos]
    have hsum_box :
        ‖∑ i ∈ range K, ∑ j ∈ range K,
            ∑ d ∈ Ico (2 ^ i) (2 ^ (i + 1)), α₁ d *
              ∑ k ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter (fun k => a ≤ d * k ∧ d * k < a'),
                ((Real.log (k : ℝ) : ℝ) : ℂ) * F (d * k)‖ ≤
          (K : ℝ) ^ 2 * ((2 * L_const) * (8 * (b : ℝ) * C₁) * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁ + ε)) := by
      calc ‖∑ i ∈ range K, ∑ j ∈ range K, _‖
          ≤ ∑ i ∈ range K, ‖∑ j ∈ range K, _‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ range K, ∑ j ∈ range K, ‖_‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
        _ ≤ ∑ _i ∈ range K, ∑ _j ∈ range K,
              ((2 * L_const) * (8 * (b : ℝ) * C₁) * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁ + ε)) :=
            Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hbox i hi j hj
        _ = (K : ℝ) ^ 2 * ((2 * L_const) * (8 * (b : ℝ) * C₁) * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁ + ε)) := by
            simp [sq]; ring
    have hexp : 1 - (1 - 2 * θ) * δ₁ + ε + 2 * ε ≤ 1 - c := by
      have h1 : c_raw ≤ (1 - 2 * θ) * δ₁ := min_le_left _ _
      dsimp [ε, c]; linarith
    calc ‖∑ i ∈ range K, ∑ j ∈ range K, _‖
        ≤ (C_box * (N : ℝ) ^ (2 * ε)) *
            ((2 * L_const) * (8 * (b : ℝ) * C₁) * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁ + ε)) :=
          le_trans hsum_box (mul_le_mul_of_nonneg_right hK2_ub (by dsimp [L_const]; positivity))
      _ = C_T1 * ((N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁ + ε) * (N : ℝ) ^ (2 * ε)) := by dsimp [C_T1]; ring
      _ = C_T1 * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁ + ε + 2 * ε) := by rw [← Real.rpow_add hN_pos]
      _ ≤ C_T1 * (N : ℝ) ^ (1 - c) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp)
            (by dsimp [C_T1, C_box, L_const]; positivity)
  -- Term 2 bound
  have hTerm2 :
      ‖∑ m ∈ Ico 1 a', α₂ m *
          ∑ k ∈ (Ico 1 a').filter (fun k => a ≤ m * k ∧ m * k < a'), F (m * k)‖
        ≤ C_T2 * (N : ℝ) ^ (1 - c) := by
    have h1 : ∑ m ∈ Ico 1 a', α₂ m *
          ∑ k ∈ (Ico 1 a').filter (fun k => a ≤ m * k ∧ m * k < a'), F (m * k) =
        ∑ m ∈ Ico 1 a', α₂ m *
          ∑ k ∈ (Ico 1 a').filter (fun k => a ≤ m * k ∧ m * k < a'), (1 : ℂ) * F (m * k) := by
      simp
    rw [h1, bilinear_dyadic_partition a a' ha1 ha'1 α₂ (fun _ => (1 : ℂ)) F]
    simp_rw [one_mul]
    have hbox : ∀ i ∈ range K, ∀ j ∈ range K,
        ‖∑ m ∈ Ico (2 ^ i) (2 ^ (i + 1)), α₂ m *
            ∑ k ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter (fun k => a ≤ m * k ∧ m * k < a'), F (m * k)‖ ≤
          L_const * (8 * (b : ℝ) * C₁) * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁ + ε) := by
      intro i _ j _
      let M := 2 ^ i
      let L := 2 ^ j
      have hM1 : 1 ≤ M := Nat.one_le_pow i 2 (by norm_num)
      have hL1 : 1 ≤ L := Nat.one_le_pow j 2 (by norm_num)
      have h2M : 2 ^ (i + 1) = 2 * M := by dsimp [M]; ring
      have h2L : 2 ^ (j + 1) = 2 * L := by dsimp [L]; ring
      rw [h2M, h2L]
      by_cases hhyp : 4 * M * L ≤ a ∨ a' ≤ M * L
      · have hz := bilinear_box_eq_zero_of_hyperbola M L a a' α₂ (fun _ => (1 : ℂ)) F hhyp
        simp_rw [one_mul] at hz
        rw [hz, norm_zero]; dsimp [L_const]; positivity
      push Not at hhyp
      rcases hhyp with ⟨hML_lo, hML_hi⟩
      by_cases hMU2 : U * U < M
      · have : ∑ m ∈ Ico M (2 * M), α₂ m *
            ∑ k ∈ (Ico L (2 * L)).filter (fun k => a ≤ m * k ∧ m * k < a'), F (m * k) = 0 := by
          apply Finset.sum_eq_zero; intro m hm
          have := (mem_Ico.mp hm).1
          simp [α₂, not_le.mpr (lt_of_lt_of_le hMU2 this)]
        rw [this, norm_zero]; dsimp [L_const]; positivity
      have hM_le_U2 : M ≤ U * U := le_of_not_gt hMU2
      have hN_lt_4ML : N < 4 * M * L := lt_of_le_of_lt ha hML_lo
      have hML_lt_2N : M * L < 2 * N := lt_of_lt_of_le hML_hi ha'
      let B₁ : ℝ := C₁ * ((b ^ (Nat.log b L + 1) : ℕ) : ℝ) ^ (1 - δ₁)
      have hB₁_nn : 0 ≤ B₁ := by positivity
      have hShell : ∀ m ∈ Ico M (2 * M), α₂ m ≠ 0 → m * L < a' →
          ∀ u v : ℕ, b ^ (Nat.log b L) ≤ u → v ≤ 2 * b ^ (Nat.log b L + 1) →
            ‖∑ k ∈ Ico u v, F (m * k)‖ ≤ B₁ := by
        intro m hm hα hmL u v hu hv
        have hmU2 : m ≤ U * U := by by_contra h; exact hα (by simp [α₂, h])
        have hm1 : 1 ≤ m := le_trans hM1 (mem_Ico.mp hm).1
        have hm_le_Nθ₁ : (m : ℝ) ≤ (N : ℝ) ^ θ₁ := le_trans (by exact_mod_cast hmU2) hU2_le_Nθ₁
        have h4mL : N < 4 * m * L := by have := (mem_Ico.mp hm).1; nlinarith
        exact hT1_bound N hN1 m L hm1 hm_le_Nθ₁ hL1 h4mL (lt_of_lt_of_le hmL ha') u v hu hv R hR
      have hti := typeI_single_shell_masked b M L a a' hb hM1 hL1 α₂ F B₁ hB₁_nn hShell
      have hsum_α₂ : ∑ m ∈ Ico M (2 * M), ‖α₂ m‖ ≤ (M : ℝ) * (L_const * (N : ℝ) ^ ε) := by
        calc ∑ m ∈ Ico M (2 * M), ‖α₂ m‖
            ≤ ∑ _m ∈ Ico M (2 * M), (L_const * (N : ℝ) ^ ε) := by
              apply Finset.sum_le_sum; intro m hm
              by_cases hmU2 : m ≤ U * U
              · simp only [α₂, hmU2, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
                have hm1 : 1 ≤ m := le_trans hM1 (mem_Ico.mp hm).1
                have hcb := vaughan_term2_coeff_bound m U U hm1
                have hm_le_2N : (m : ℝ) ≤ 2 * (N : ℝ) := by
                  have h1 : (m : ℝ) ≤ (N : ℝ) ^ (2 * θ) := le_trans (by exact_mod_cast hmU2) hU2_le_N2θ
                  have h2 : (N : ℝ) ^ (2 * θ) ≤ (N : ℝ) := by
                    calc (N : ℝ) ^ (2 * θ) ≤ (N : ℝ) ^ (1 : ℝ) :=
                          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
                      _ = (N : ℝ) := Real.rpow_one _
                  linarith
                exact le_trans hcb (le_trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) hm_le_2N) hlog2N)
              · simp [α₂, hmU2]; dsimp [L_const]; positivity
          _ = (M : ℝ) * (L_const * (N : ℝ) ^ ε) := by
              simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
              have hsub : 2 * M - M = M := by omega
              rw [hsub]
      have hB₁_le : B₁ ≤ C₁ * ((b : ℝ) * (L : ℝ) ^ (1 - δ₁)) :=
        mul_le_mul_of_nonneg_left (rpow_shell_le b L hb hL1 hδ₁ (by linarith)) hC₁_nn
      have hgeom := hTI_geom M L hM1 hM_le_U2 hL1 hN_lt_4ML hML_lt_2N
      calc ‖∑ m ∈ Ico M (2 * M), α₂ m *
              ∑ k ∈ (Ico L (2 * L)).filter (fun k => a ≤ m * k ∧ m * k < a'), F (m * k)‖
          ≤ ((M : ℝ) * (L_const * (N : ℝ) ^ ε)) * (C₁ * ((b : ℝ) * (L : ℝ) ^ (1 - δ₁))) :=
            le_trans hti (mul_le_mul hsum_α₂ hB₁_le hB₁_nn (by dsimp [L_const]; positivity))
        _ = (L_const * (N : ℝ) ^ ε) * (C₁ * ((M : ℝ) * ((b : ℝ) * (L : ℝ) ^ (1 - δ₁)))) := by ring
        _ ≤ (L_const * (N : ℝ) ^ ε) * (C₁ * (8 * (b : ℝ) * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom hC₁_nn) (by dsimp [L_const]; positivity)
        _ = L_const * (8 * (b : ℝ) * C₁) * ((N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁) * (N : ℝ) ^ ε) := by ring
        _ = L_const * (8 * (b : ℝ) * C₁) * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁ + ε) := by
            rw [← Real.rpow_add hN_pos]
    have hsum_box :
        ‖∑ i ∈ range K, ∑ j ∈ range K,
            ∑ m ∈ Ico (2 ^ i) (2 ^ (i + 1)), α₂ m *
              ∑ k ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter (fun k => a ≤ m * k ∧ m * k < a'), F (m * k)‖ ≤
          (K : ℝ) ^ 2 * (L_const * (8 * (b : ℝ) * C₁) * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁ + ε)) := by
      calc ‖∑ i ∈ range K, ∑ j ∈ range K, _‖
          ≤ ∑ i ∈ range K, ‖∑ j ∈ range K, _‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ range K, ∑ j ∈ range K, ‖_‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
        _ ≤ ∑ _i ∈ range K, ∑ _j ∈ range K,
              (L_const * (8 * (b : ℝ) * C₁) * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁ + ε)) :=
            Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hbox i hi j hj
        _ = (K : ℝ) ^ 2 * (L_const * (8 * (b : ℝ) * C₁) * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁ + ε)) := by
            simp [sq]; ring
    have hexp : 1 - (1 - 2 * θ) * δ₁ + ε + 2 * ε ≤ 1 - c := by
      have h1 : c_raw ≤ (1 - 2 * θ) * δ₁ := min_le_left _ _
      dsimp [ε, c]; linarith
    calc ‖∑ i ∈ range K, ∑ j ∈ range K, _‖
        ≤ (C_box * (N : ℝ) ^ (2 * ε)) *
            (L_const * (8 * (b : ℝ) * C₁) * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁ + ε)) :=
          le_trans hsum_box (mul_le_mul_of_nonneg_right hK2_ub (by dsimp [L_const]; positivity))
      _ = C_T2 * ((N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁ + ε) * (N : ℝ) ^ (2 * ε)) := by dsimp [C_T2]; ring
      _ = C_T2 * (N : ℝ) ^ (1 - (1 - 2 * θ) * δ₁ + ε + 2 * ε) := by rw [← Real.rpow_add hN_pos]
      _ ≤ C_T2 * (N : ℝ) ^ (1 - c) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp)
            (by dsimp [C_T2, C_box, L_const]; positivity)
  -- Term 3 (Type II with swap symmetry m ↔ k) bound
  have hTerm3 :
      ‖∑ m ∈ Ico 1 a', α₃ m *
          ∑ k ∈ (Ico 1 a').filter (fun k => a ≤ m * k ∧ m * k < a'), β₃ k * F (m * k)‖
        ≤ C_T3 * (N : ℝ) ^ (1 - c) := by
    rw [bilinear_dyadic_partition a a' ha1 ha'1 α₃ β₃ F]
    let A : ℝ := C_A * (N : ℝ) ^ ε
    have hA_nn : 0 ≤ A := by dsimp [A, C_A, L_const]; positivity
    have hα₃_le : ∀ m : ℕ, 1 ≤ m → m < 2 * N → ‖α₃ m‖ ≤ A := by
      intro m hm1 hm2N
      by_cases hUm : U < m
      · simp only [α₃, hUm, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
        have h1 := vaughan_term3_coeff_bound m U
        have h2 := hdiv_bound m hm1
        have h3 : (m : ℝ) ^ ε ≤ (2 * (N : ℝ)) ^ ε :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast le_of_lt hm2N) (le_of_lt hε_pos)
        calc |∑ d ∈ m.divisors.filter (· ≤ U), (μ d : ℝ)| ≤ C_div * (m : ℝ) ^ ε := le_trans h1 h2
          _ ≤ C_div * (2 * (N : ℝ)) ^ ε := mul_le_mul_of_nonneg_left h3 (le_of_lt hC_div_pos)
          _ ≤ C_div * (2 * (N : ℝ) ^ ε) := mul_le_mul_of_nonneg_left h2N_rpow_ε (le_of_lt hC_div_pos)
          _ = (C_div * 2) * (N : ℝ) ^ ε := by ring
          _ ≤ C_A * (N : ℝ) ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · simp [α₃, hUm, hA_nn]
    have hβ₃_le : ∀ k : ℕ, 1 ≤ k → k < 2 * N → ‖β₃ k‖ ≤ A := by
      intro k hk1 hk2N
      by_cases hUk : U < k
      · simp only [β₃, hUk, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have h1 : Λ k ≤ Real.log (k : ℝ) := ArithmeticFunction.vonMangoldt_le_log
        have h2 : Real.log (k : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast le_of_lt hk2N)
        exact le_trans h1 (le_trans h2 (le_trans hlog2N (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))
      · simp [β₃, hUk, hA_nn]
    -- Helper bounding ANY oriented Type II box with M_out ≤ L_in
    have hTII_oriented : ∀ (M_out L_in : ℕ) (α_out β_in : ℕ → ℂ),
        1 ≤ M_out → 1 ≤ L_in → M_out ≤ L_in → U + 2 ≤ 2 * M_out →
        N < 4 * M_out * L_in → M_out * L_in < 2 * N →
        (∀ m ∈ Ico M_out (2 * M_out), ‖α_out m‖ ≤ A) →
        (∀ k ∈ Ico L_in (2 * L_in), ‖β_in k‖ ≤ A) →
        ‖∑ m ∈ Ico M_out (2 * M_out), α_out m *
            ∑ k ∈ (Ico L_in (2 * L_in)).filter (fun k => a ≤ m * k ∧ m * k < a'),
              β_in k * F (m * k)‖ ≤
          (4 * C_A ^ 2 + 3 * Real.sqrt (C₂ * (b : ℝ)) * C_A ^ 2) * (N : ℝ) ^ (1 - c_raw + 2 * ε) := by
      intro M_out L_in α_out β_in hMo1 hLi1 hMoLi hMoU hlo hhi hαb hβb
      have hMo_ge_Nθ₂ : (N : ℝ) ^ θ₂ ≤ (M_out : ℝ) := by
        have h1 : (U : ℝ) + 2 ≤ 2 * (M_out : ℝ) := by exact_mod_cast hMoU
        linarith [hNU.2, hrpow_lt_U1]
      have hMo_ge_Nθ : (N : ℝ) ^ θ / 4 ≤ (M_out : ℝ) := by
        have h1 : (U : ℝ) + 2 ≤ 2 * (M_out : ℝ) := by exact_mod_cast hMoU
        linarith [hrpow_lt_U1]
      have hMo2_lt : M_out * M_out < 2 * N := lt_of_le_of_lt (Nat.mul_le_mul_left M_out hMoLi) hhi
      have hLi2_gt : N < 4 * L_in * L_in := lt_of_lt_of_le hlo (by nlinarith)
      let B₂ : ℝ := C₂ * ((b ^ (Nat.log b L_in + 1) : ℕ) : ℝ) ^ (1 - δ₂)
      have hB₂_nn : 0 ≤ B₂ := by positivity
      have hcs := typeII_cauchy_schwarz_single_shell b M_out L_in a a' hb hMo1 hLi1 α_out β_in F
        hF_norm B₂ hB₂_nn (fun m₁ hm₁ m₂ hm₂ hne u v hu hv =>
          hT2_bound N hN2 M_out L_in hMo1 hMo_ge_Nθ₂ hMo2_lt hLi1 hlo hhi m₁ hm₁ m₂ hm₂ hne u v hu hv R hR)
      have hsum_β2 : ∑ k ∈ Ico L_in (2 * L_in), ‖β_in k‖ ^ 2 ≤ (L_in : ℝ) * A ^ 2 := by
        calc ∑ k ∈ Ico L_in (2 * L_in), ‖β_in k‖ ^ 2 ≤ ∑ _k ∈ Ico L_in (2 * L_in), A ^ 2 :=
              Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _) (hβb k hk) 2
          _ = (L_in : ℝ) * A ^ 2 := by
              simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
              have hsub : 2 * L_in - L_in = L_in := by omega
              rw [hsub]
      have hsum_α2 : ∑ m ∈ Ico M_out (2 * M_out), ‖α_out m‖ ^ 2 ≤ (M_out : ℝ) * A ^ 2 := by
        calc ∑ m ∈ Ico M_out (2 * M_out), ‖α_out m‖ ^ 2 ≤ ∑ _m ∈ Ico M_out (2 * M_out), A ^ 2 :=
              Finset.sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hαb m hm) 2
          _ = (M_out : ℝ) * A ^ 2 := by
              simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
              have hsub : 2 * M_out - M_out = M_out := by omega
              rw [hsub]
      have hsum_α1 : ∑ m ∈ Ico M_out (2 * M_out), ‖α_out m‖ ≤ (M_out : ℝ) * A := by
        calc ∑ m ∈ Ico M_out (2 * M_out), ‖α_out m‖ ≤ ∑ _m ∈ Ico M_out (2 * M_out), A :=
              Finset.sum_le_sum fun m hm => hαb m hm
          _ = (M_out : ℝ) * A := by
              simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
              have hsub : 2 * M_out - M_out = M_out := by omega
              rw [hsub]
      have hB₂_le : B₂ ≤ C₂ * ((b : ℝ) * (L_in : ℝ) ^ (1 - δ₂)) :=
        mul_le_mul_of_nonneg_left (rpow_shell_le b L_in hb hLi1 hδ₂ (by linarith)) hC₂_nn
      have hML_r : (M_out : ℝ) * (L_in : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast le_of_lt hhi
      have hLi_pos : (0 : ℝ) < (L_in : ℝ) := by exact_mod_cast (by omega : 0 < L_in)
      -- Diagonal term squared ≤ 16 * A^4 * N^(2 - θ)
      have hdiag : ((L_in : ℝ) * A ^ 2) * ((L_in : ℝ) * ((M_out : ℝ) * A ^ 2)) ≤
          16 * A ^ 4 * (N : ℝ) ^ (2 - θ) := by
        have hLi_ub : (L_in : ℝ) ≤ 8 * (N : ℝ) ^ (1 - θ) := by
          have h1 : (L_in : ℝ) ≤ 2 * (N : ℝ) / (M_out : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < M_out))]; linarith
          have h2 : 2 * (N : ℝ) / (M_out : ℝ) ≤ 2 * (N : ℝ) / ((N : ℝ) ^ θ / 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hMo_ge_Nθ
          have h3 : 2 * (N : ℝ) / ((N : ℝ) ^ θ / 4) = 8 * (N : ℝ) ^ (1 - θ) := by
            rw [Real.rpow_sub hN_pos, Real.rpow_one]; ring
          linarith
        have hN2θ : (N : ℝ) * (N : ℝ) ^ (1 - θ) = (N : ℝ) ^ (2 - θ) := by
          have h2θ : (2 - θ : ℝ) = 1 + (1 - θ) := by ring
          rw [h2θ, Real.rpow_add hN_pos, Real.rpow_one]
        calc ((L_in : ℝ) * A ^ 2) * ((L_in : ℝ) * ((M_out : ℝ) * A ^ 2))
            = A ^ 4 * ((M_out : ℝ) * (L_in : ℝ)) * (L_in : ℝ) := by ring
          _ ≤ A ^ 4 * (2 * (N : ℝ)) * (8 * (N : ℝ) ^ (1 - θ)) := by
              apply mul_le_mul _ hLi_ub (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left hML_r (by positivity)
          _ = 16 * A ^ 4 * ((N : ℝ) * (N : ℝ) ^ (1 - θ)) := by ring
          _ = 16 * A ^ 4 * (N : ℝ) ^ (2 - θ) := by rw [hN2θ]
      -- Off-diagonal term squared ≤ 8 * C₂ * b * A^4 * N^(2 - δ₂ / 2)
      have hoff : ((L_in : ℝ) * A ^ 2) * (B₂ * ((M_out : ℝ) * A) ^ 2) ≤
          9 * (C₂ * (b : ℝ)) * A ^ 4 * (N : ℝ) ^ (2 - δ₂ / 2) := by
        have hLi_ge_sqrt : Real.sqrt (N : ℝ) / 2 ≤ (L_in : ℝ) := by
          have h1 : (N : ℝ) ≤ (2 * (L_in : ℝ)) ^ 2 := by
            have : (N : ℝ) < 4 * (L_in : ℝ) * (L_in : ℝ) := by exact_mod_cast hLi2_gt
            nlinarith
          have h2 : Real.sqrt (N : ℝ) ≤ 2 * (L_in : ℝ) := by
            rw [Real.sqrt_le_left (by positivity)]; exact h1
          linarith
        have hLi_neg_δ₂ : (L_in : ℝ) ^ (-δ₂) ≤ 2 * (N : ℝ) ^ (-(δ₂ / 2)) := by
          have h1 : (L_in : ℝ) ^ (-δ₂) ≤ (Real.sqrt (N : ℝ) / 2) ^ (-δ₂) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hLi_ge_sqrt (by linarith)
          rw [Real.div_rpow (by positivity) (by norm_num), Real.sqrt_eq_rpow,
              ← Real.rpow_mul (by positivity)] at h1
          have h2inv : ((2 : ℝ) ^ (-δ₂))⁻¹ = (2 : ℝ) ^ δ₂ := by
            rw [Real.rpow_neg (by norm_num), inv_inv]
          have h2le : (2 : ℝ) ^ δ₂ ≤ 2 := by
            calc (2 : ℝ) ^ δ₂ ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2 := Real.rpow_one 2
          rw [div_eq_mul_inv, h2inv] at h1
          have heq : (1 / 2 : ℝ) * -δ₂ = -(δ₂ / 2) := by ring
          rw [heq] at h1
          calc (L_in : ℝ) ^ (-δ₂) ≤ (N : ℝ) ^ (-(δ₂ / 2)) * (2 : ℝ) ^ δ₂ := h1
            _ ≤ (N : ℝ) ^ (-(δ₂ / 2)) * 2 := mul_le_mul_of_nonneg_left h2le (by positivity)
            _ = 2 * (N : ℝ) ^ (-(δ₂ / 2)) := by ring
        have hsplitL : (L_in : ℝ) ^ (1 - δ₂) = (L_in : ℝ) * (L_in : ℝ) ^ (-δ₂) := by
          rw [sub_eq_add_neg, Real.rpow_add hLi_pos, Real.rpow_one]
        have hN2δ : (N : ℝ) ^ 2 * (N : ℝ) ^ (-(δ₂ / 2)) = (N : ℝ) ^ (2 - δ₂ / 2) := by
          have heq : (2 - δ₂ / 2 : ℝ) = ((2 : ℕ) : ℝ) + -(δ₂ / 2) := by push_cast; ring
          rw [heq, Real.rpow_add hN_pos, Real.rpow_natCast]
        calc ((L_in : ℝ) * A ^ 2) * (B₂ * ((M_out : ℝ) * A) ^ 2)
            ≤ ((L_in : ℝ) * A ^ 2) * ((C₂ * ((b : ℝ) * (L_in : ℝ) ^ (1 - δ₂))) * ((M_out : ℝ) * A) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_right hB₂_le (by positivity)
          _ = (C₂ * (b : ℝ)) * A ^ 4 * ((M_out : ℝ) * (L_in : ℝ)) ^ 2 * (L_in : ℝ) ^ (-δ₂) := by
              rw [hsplitL]; ring
          _ ≤ (C₂ * (b : ℝ)) * A ^ 4 * (2 * (N : ℝ)) ^ 2 * (2 * (N : ℝ) ^ (-(δ₂ / 2))) := by
              apply mul_le_mul _ hLi_neg_δ₂ (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hML_r 2) (by positivity)
          _ = 8 * (C₂ * (b : ℝ)) * A ^ 4 * ((N : ℝ) ^ 2 * (N : ℝ) ^ (-(δ₂ / 2))) := by ring
          _ = 8 * (C₂ * (b : ℝ)) * A ^ 4 * (N : ℝ) ^ (2 - δ₂ / 2) := by rw [hN2δ]
          _ ≤ 9 * (C₂ * (b : ℝ)) * A ^ 4 * (N : ℝ) ^ (2 - δ₂ / 2) := by
              have hnn : 0 ≤ (C₂ * (b : ℝ)) * A ^ 4 * (N : ℝ) ^ (2 - δ₂ / 2) := by positivity
              linarith
      -- Combine CS squared bound and take square root
      have hsq :
          ‖∑ m ∈ Ico M_out (2 * M_out), α_out m *
              ∑ k ∈ (Ico L_in (2 * L_in)).filter (fun k => a ≤ m * k ∧ m * k < a'),
                β_in k * F (m * k)‖ ^ 2 ≤
            (4 * A ^ 2 * (N : ℝ) ^ (1 - θ / 2)) ^ 2 +
              (3 * Real.sqrt (C₂ * (b : ℝ)) * A ^ 2 * (N : ℝ) ^ (1 - δ₂ / 4)) ^ 2 := by
        have hsq1 : (4 * A ^ 2 * (N : ℝ) ^ (1 - θ / 2)) ^ 2 = 16 * A ^ 4 * (N : ℝ) ^ (2 - θ) := by
          have : ((N : ℝ) ^ (1 - θ / 2)) ^ 2 = (N : ℝ) ^ (2 - θ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
          calc (4 * A ^ 2 * (N : ℝ) ^ (1 - θ / 2)) ^ 2 = 16 * A ^ 4 * ((N : ℝ) ^ (1 - θ / 2)) ^ 2 := by ring
            _ = 16 * A ^ 4 * (N : ℝ) ^ (2 - θ) := by rw [this]
        have hsq2 : (3 * Real.sqrt (C₂ * (b : ℝ)) * A ^ 2 * (N : ℝ) ^ (1 - δ₂ / 4)) ^ 2 =
            9 * (C₂ * (b : ℝ)) * A ^ 4 * (N : ℝ) ^ (2 - δ₂ / 2) := by
          have h1 : (Real.sqrt (C₂ * (b : ℝ))) ^ 2 = C₂ * (b : ℝ) := Real.sq_sqrt (by positivity)
          have h2 : ((N : ℝ) ^ (1 - δ₂ / 4)) ^ 2 = (N : ℝ) ^ (2 - δ₂ / 2) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
          calc (3 * Real.sqrt (C₂ * (b : ℝ)) * A ^ 2 * (N : ℝ) ^ (1 - δ₂ / 4)) ^ 2
              = 9 * (Real.sqrt (C₂ * (b : ℝ))) ^ 2 * A ^ 4 * ((N : ℝ) ^ (1 - δ₂ / 4)) ^ 2 := by ring
            _ = 9 * (C₂ * (b : ℝ)) * A ^ 4 * (N : ℝ) ^ (2 - δ₂ / 2) := by rw [h1, h2]
        rw [hsq1, hsq2]
        have hstep :
            (∑ k ∈ Ico L_in (2 * L_in), ‖β_in k‖ ^ 2) *
              ((L_in : ℝ) * (∑ m ∈ Ico M_out (2 * M_out), ‖α_out m‖ ^ 2) +
                B₂ * (∑ m ∈ Ico M_out (2 * M_out), ‖α_out m‖) ^ 2) ≤
            ((L_in : ℝ) * A ^ 2) * ((L_in : ℝ) * ((M_out : ℝ) * A ^ 2) + B₂ * ((M_out : ℝ) * A) ^ 2) := by
          apply mul_le_mul hsum_β2 _ (by positivity) (by positivity)
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hsum_α2 (by positivity)
          · exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hsum_α1 2) hB₂_nn
        rw [mul_add] at hstep
        linarith
      have hroot :
          ‖∑ m ∈ Ico M_out (2 * M_out), α_out m *
              ∑ k ∈ (Ico L_in (2 * L_in)).filter (fun k => a ≤ m * k ∧ m * k < a'),
                β_in k * F (m * k)‖ ≤
            4 * A ^ 2 * (N : ℝ) ^ (1 - θ / 2) +
              3 * Real.sqrt (C₂ * (b : ℝ)) * A ^ 2 * (N : ℝ) ^ (1 - δ₂ / 4) := by
        let t1 : ℝ := 4 * A ^ 2 * (N : ℝ) ^ (1 - θ / 2)
        let t2 : ℝ := 3 * Real.sqrt (C₂ * (b : ℝ)) * A ^ 2 * (N : ℝ) ^ (1 - δ₂ / 4)
        have hnn1 : 0 ≤ t1 := by dsimp [t1]; positivity
        have hnn2 : 0 ≤ t2 := by dsimp [t2]; positivity
        have hle_sq : t1 ^ 2 + t2 ^ 2 ≤ (t1 + t2) ^ 2 := by
          have hexp : (t1 + t2) ^ 2 = t1 ^ 2 + t2 ^ 2 + 2 * (t1 * t2) := by ring
          linarith [mul_nonneg hnn1 hnn2]
        have hcombined : ‖∑ m ∈ Ico M_out (2 * M_out), α_out m *
            ∑ k ∈ (Ico L_in (2 * L_in)).filter (fun k => a ≤ m * k ∧ m * k < a'),
              β_in k * F (m * k)‖ ^ 2 ≤ (t1 + t2) ^ 2 := le_trans hsq hle_sq
        exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg hnn1 hnn2)).mp hcombined
      have hA2 : A ^ 2 = C_A ^ 2 * (N : ℝ) ^ (2 * ε) := by
        dsimp [A]
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ε) 2, ← Real.rpow_mul (by positivity)]
        congr 2; push_cast; ring
      have hc1 : (N : ℝ) ^ (1 - θ / 2) ≤ (N : ℝ) ^ (1 - c_raw) := by
        have hcle : c_raw ≤ θ / 2 :=
          le_trans (min_le_right ((1 - 2 * θ) * δ₁) _) (min_le_left (θ / 2) (δ₂ / 4))
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      have hc2 : (N : ℝ) ^ (1 - δ₂ / 4) ≤ (N : ℝ) ^ (1 - c_raw) := by
        have hcle : c_raw ≤ δ₂ / 4 :=
          le_trans (min_le_right ((1 - 2 * θ) * δ₁) _) (min_le_right (θ / 2) (δ₂ / 4))
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      calc ‖∑ m ∈ Ico M_out (2 * M_out), α_out m *
              ∑ k ∈ (Ico L_in (2 * L_in)).filter (fun k => a ≤ m * k ∧ m * k < a'),
                β_in k * F (m * k)‖
          ≤ 4 * A ^ 2 * (N : ℝ) ^ (1 - c_raw) + 3 * Real.sqrt (C₂ * (b : ℝ)) * A ^ 2 * (N : ℝ) ^ (1 - c_raw) := by
            apply le_trans hroot (add_le_add _ _)
            · exact mul_le_mul_of_nonneg_left hc1 (by positivity)
            · exact mul_le_mul_of_nonneg_left hc2 (by positivity)
        _ = (4 * C_A ^ 2 + 3 * Real.sqrt (C₂ * (b : ℝ)) * C_A ^ 2) *
              ((N : ℝ) ^ (1 - c_raw) * (N : ℝ) ^ (2 * ε)) := by rw [hA2]; ring
        _ = (4 * C_A ^ 2 + 3 * Real.sqrt (C₂ * (b : ℝ)) * C_A ^ 2) * (N : ℝ) ^ (1 - c_raw + 2 * ε) := by
            rw [← Real.rpow_add hN_pos]
    have hbox : ∀ i ∈ range K, ∀ j ∈ range K,
        ‖∑ m ∈ Ico (2 ^ i) (2 ^ (i + 1)), α₃ m *
            ∑ k ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter (fun k => a ≤ m * k ∧ m * k < a'),
              β₃ k * F (m * k)‖ ≤
          (4 * C_A ^ 2 + 3 * Real.sqrt (C₂ * (b : ℝ)) * C_A ^ 2) * (N : ℝ) ^ (1 - c_raw + 2 * ε) := by
      intro i _ j _
      let M := 2 ^ i
      let L := 2 ^ j
      have hM1 : 1 ≤ M := Nat.one_le_pow i 2 (by norm_num)
      have hL1 : 1 ≤ L := Nat.one_le_pow j 2 (by norm_num)
      have h2M : 2 ^ (i + 1) = 2 * M := by dsimp [M]; ring
      have h2L : 2 ^ (j + 1) = 2 * L := by dsimp [L]; ring
      rw [h2M, h2L]
      by_cases hhyp : 4 * M * L ≤ a ∨ a' ≤ M * L
      · rw [bilinear_box_eq_zero_of_hyperbola M L a a' α₃ β₃ F hhyp, norm_zero]; positivity
      push Not at hhyp
      rcases hhyp with ⟨hML_lo, hML_hi⟩
      by_cases hMU : 2 * M ≤ U + 1
      · have : ∑ m ∈ Ico M (2 * M), α₃ m *
            ∑ k ∈ (Ico L (2 * L)).filter (fun k => a ≤ m * k ∧ m * k < a'), β₃ k * F (m * k) = 0 := by
          apply Finset.sum_eq_zero; intro m hm
          have := (mem_Ico.mp hm).2; simp [α₃, not_lt.mpr (by omega : m ≤ U)]
        rw [this, norm_zero]; positivity
      by_cases hLU : 2 * L ≤ U + 1
      · have : ∑ m ∈ Ico M (2 * M), α₃ m *
            ∑ k ∈ (Ico L (2 * L)).filter (fun k => a ≤ m * k ∧ m * k < a'), β₃ k * F (m * k) = 0 := by
          apply Finset.sum_eq_zero; intro m _
          have : ∑ k ∈ (Ico L (2 * L)).filter (fun k => a ≤ m * k ∧ m * k < a'), β₃ k * F (m * k) = 0 := by
            apply Finset.sum_eq_zero; intro k hk
            have := (mem_Ico.mp (mem_filter.mp hk).1).2; simp [β₃, not_lt.mpr (by omega : k ≤ U)]
          rw [this, mul_zero]
        rw [this, norm_zero]; positivity
      have hMU2 : U + 2 ≤ 2 * M := by omega
      have hLU2 : U + 2 ≤ 2 * L := by omega
      have hN_lt_4ML : N < 4 * M * L := lt_of_le_of_lt ha hML_lo
      have hML_lt_2N : M * L < 2 * N := lt_of_lt_of_le hML_hi ha'
      have h2M_lt_2N : 2 * M ≤ 2 * N := by
        have : M < 2 * N := lt_of_le_of_lt (Nat.le_mul_of_pos_right M (by omega)) hML_lt_2N
        -- Wait: M * L < 2 * N and L ≥ 2 (since 2 * L ≥ U + 2 ≥ 5, so L ≥ 3), so 2 * M < 2 * N!
        have hL2 : 2 ≤ L := by omega
        have : 2 * M ≤ M * L := by rw [Nat.mul_comm 2 M]; exact Nat.mul_le_mul_left M hL2
        omega
      have h2L_lt_2N : 2 * L ≤ 2 * N := by
        have hM2 : 2 ≤ M := by omega
        have : 2 * L ≤ M * L := Nat.mul_le_mul_right L hM2
        omega
      have hα_box : ∀ m ∈ Ico M (2 * M), ‖α₃ m‖ ≤ A := fun m hm =>
        hα₃_le m (le_trans hM1 (mem_Ico.mp hm).1) (lt_of_lt_of_le (mem_Ico.mp hm).2 h2M_lt_2N)
      have hβ_box : ∀ k ∈ Ico L (2 * L), ‖β₃ k‖ ≤ A := fun k hk =>
        hβ₃_le k (le_trans hL1 (mem_Ico.mp hk).1) (lt_of_lt_of_le (mem_Ico.mp hk).2 h2L_lt_2N)
      by_cases hML : M ≤ L
      · exact hTII_oriented M L α₃ β₃ hM1 hL1 hML hMU2 hN_lt_4ML hML_lt_2N hα_box hβ_box
      · rw [typeII_box_swap M L a a' α₃ β₃ F]
        exact hTII_oriented L M β₃ α₃ hL1 hM1 (le_of_not_ge hML) hLU2
          (by rwa [Nat.mul_assoc, Nat.mul_comm L M, ← Nat.mul_assoc])
          (by rwa [Nat.mul_comm L M]) hβ_box hα_box
    have hsum_box :
        ‖∑ i ∈ range K, ∑ j ∈ range K,
            ∑ m ∈ Ico (2 ^ i) (2 ^ (i + 1)), α₃ m *
              ∑ k ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter (fun k => a ≤ m * k ∧ m * k < a'),
                β₃ k * F (m * k)‖ ≤
          (K : ℝ) ^ 2 * ((4 * C_A ^ 2 + 3 * Real.sqrt (C₂ * (b : ℝ)) * C_A ^ 2) *
            (N : ℝ) ^ (1 - c_raw + 2 * ε)) := by
      calc ‖∑ i ∈ range K, ∑ j ∈ range K, _‖
          ≤ ∑ i ∈ range K, ‖∑ j ∈ range K, _‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ range K, ∑ j ∈ range K, ‖_‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
        _ ≤ ∑ _i ∈ range K, ∑ _j ∈ range K,
              ((4 * C_A ^ 2 + 3 * Real.sqrt (C₂ * (b : ℝ)) * C_A ^ 2) * (N : ℝ) ^ (1 - c_raw + 2 * ε)) :=
            Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hbox i hi j hj
        _ = (K : ℝ) ^ 2 * ((4 * C_A ^ 2 + 3 * Real.sqrt (C₂ * (b : ℝ)) * C_A ^ 2) *
              (N : ℝ) ^ (1 - c_raw + 2 * ε)) := by simp [sq]; ring
    have hexp : 1 - c_raw + 2 * ε + 2 * ε ≤ 1 - c := by dsimp [ε, c]; linarith
    calc ‖∑ i ∈ range K, ∑ j ∈ range K, _‖
        ≤ (C_box * (N : ℝ) ^ (2 * ε)) *
            ((4 * C_A ^ 2 + 3 * Real.sqrt (C₂ * (b : ℝ)) * C_A ^ 2) * (N : ℝ) ^ (1 - c_raw + 2 * ε)) :=
          le_trans hsum_box (mul_le_mul_of_nonneg_right hK2_ub (by positivity))
      _ = C_T3 * ((N : ℝ) ^ (1 - c_raw + 2 * ε) * (N : ℝ) ^ (2 * ε)) := by dsimp [C_T3]; ring
      _ = C_T3 * (N : ℝ) ^ (1 - c_raw + 2 * ε + 2 * ε) := by rw [← Real.rpow_add hN_pos]
      _ ≤ C_T3 * (N : ℝ) ^ (1 - c) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp)
            (by dsimp [C_T3, C_box, L_const]; positivity)
  -- Combine Terms 1, 2, 3 via triangle inequality
  calc ‖_ - _ - _‖ ≤ ‖_ - _‖ + ‖_‖ := norm_sub_le _ _
    _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_sub_le _ _) (le_refl _)
    _ ≤ (C_T1 * (N : ℝ) ^ (1 - c) + C_T2 * (N : ℝ) ^ (1 - c)) + C_T3 * (N : ℝ) ^ (1 - c) :=
        add_le_add (add_le_add hTerm1 hTerm2) hTerm3
    _ = (C_T1 + C_T2 + C_T3) * (N : ℝ) ^ (1 - c) := by ring

/-- **Corollary (`primes_spec_from_typeI_typeII`)**:
`TypeIShellSpec` and `TypeIIShellSpec` imply the exact frozen `H4.Spec.primes` statement
for `Weight.vonMangoldt` across every base `b ≥ 2` and every `P : ℤ[X]` with `2 ≤ P.natDegree`
and `0 < P.leadingCoeff`! -/
theorem primes_spec_from_typeI_typeII
    (hInputs : ∀ (b : ℕ) (_hb : 2 ≤ b) (P : ℤ[X]) (_hd : 2 ≤ P.natDegree)
      (_hlead : 0 < P.leadingCoeff) (γ : ℝ) (_hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ),
      ∃ θ₁ θ₂ δ₁ δ₂ : ℝ, 0 < θ₂ ∧ θ₂ < min (θ₁ / 2) (1 / 3) ∧
        0 < δ₁ ∧ δ₁ ≤ 1 / 2 ∧ 0 < δ₂ ∧ δ₂ ≤ 1 / 2 ∧
        TypeIShellSpec b P γ D θ₁ δ₁ ∧ TypeIIShellSpec b P γ D θ₂ δ₂) :
    PrimesSpecVonMangoldt := by
  intro b hb P hd hlead γ hγ D
  obtain ⟨θ₁, θ₂, δ₁, δ₂, hθ₂, hgap, hδ₁, hδ₁_le, hδ₂, hδ₂_le, hT1, hT2⟩ :=
    hInputs b hb P hd hlead γ hγ D
  exact pr_assembly_end_to_end b hb P γ D θ₁ θ₂ δ₁ δ₂ hθ₂ hgap hδ₁ hδ₁_le hδ₂ hδ₂_le hT1 hT2

/-! ### 7. Optimal Greedy-Halving Upgrade: Standard `[b^ν, 2 b^ν)` → Extended `[b^(ν-1), 2 b^ν)` -/

/-- Exact DP-minimal lower-shell cost `S*(b)` for covering `[1, b)` by dilated standard shells. -/
def optimalShellCost : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    let k := (n + 3) / 2
    k + optimalShellCost k

lemma optimalShellCost_le (b : ℕ) (hb : 2 ≤ b) :
    optimalShellCost b + 1 ≤ b + Nat.log 2 (b - 1) := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    match b with
    | 0 | 1 => omega
    | 2 => simp [optimalShellCost]
    | 3 =>
      have h1 : optimalShellCost 3 = 3 := by simp [optimalShellCost]
      have h2 : Nat.log 2 (3 - 1) = 1 := by decide
      omega
    | n + 4 =>
      let b' := n + 4
      let k := (b' + 1) / 2
      have hk_ge : 2 ≤ k := by omega
      have hk_lt : k < b' := by omega
      have hrec : optimalShellCost b' = k + optimalShellCost k := by
        simp [optimalShellCost, b', k]
      have hih := ih k hk_lt hk_ge
      have hlog : Nat.log 2 (k - 1) + 1 ≤ Nat.log 2 (b' - 1) := by
        have h2 : 2 * (k - 1) ≤ b' - 1 := by omega
        have hne : k - 1 ≠ 0 := by omega
        have hmul : Nat.log 2 (2 * (k - 1)) = Nat.log 2 (k - 1) + 1 := by
          rw [Nat.mul_comm, Nat.log_mul_base (by norm_num) hne]
        rw [← hmul]
        exact Nat.log_mono_right h2
      have hstep : 2 * k ≤ b' + 1 := by omega
      change optimalShellCost b' + 1 ≤ b' + Nat.log 2 (b' - 1)
      omega

lemma sum_Ico_mod_split (f : ℕ → ℂ) (k a a' : ℕ) (hk : 1 ≤ k) :
    ∑ n ∈ Ico a a', f n =
      ∑ r ∈ range k, ∑ t ∈ Ico ((a + k - 1 - r) / k) ((a' + k - 1 - r) / k), f (k * t + r) := by
  have hk0 : 0 < k := hk
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_nbij'
    (fun p : Σ _ : ℕ, ℕ => k * p.2 + p.1)
    (fun n : ℕ => (⟨n % k, n / k⟩ : Σ _ : ℕ, ℕ))
  · intro p hp
    rcases p with ⟨r, t⟩
    simp only [mem_sigma, mem_range, mem_Ico] at hp ⊢
    rcases hp with ⟨hr, htlo, hthi⟩
    have h1 : a ≤ k * t + r := by
      have h := Nat.lt_mul_of_div_lt (Nat.lt_succ_of_le htlo) hk0
      rw [Nat.succ_eq_add_one, Nat.mul_comm] at h
      have : k * (t + 1) = k * t + k := by ring
      omega
    have h2 : k * t + r < a' := by
      have h := Nat.mul_le_of_le_div k (t + 1) (a' + k - 1 - r) (Nat.succ_le_of_lt hthi)
      rw [Nat.mul_comm] at h
      have : k * (t + 1) = k * t + k := by ring
      omega
    exact ⟨h1, h2⟩
  · intro n hn
    simp only [mem_Ico, mem_sigma, mem_range] at hn ⊢
    have hmod : n % k < k := Nat.mod_lt n hk0
    have hdiv : k * (n / k) + n % k = n := Nat.div_add_mod n k
    refine ⟨hmod, ?_, ?_⟩
    · rw [Nat.div_le_iff_le_mul_add_pred hk0]
      have : (n / k) * k = k * (n / k) := Nat.mul_comm _ _
      omega
    · rw [Nat.lt_div_iff_mul_lt hk0]
      have : (n / k) * k = k * (n / k) := Nat.mul_comm _ _
      omega
  · intro p hp
    rcases p with ⟨r, t⟩
    simp only [mem_sigma, mem_range] at hp
    ext
    · rw [Nat.mul_comm]; exact Nat.mul_add_mod_of_lt hp.1
    · exact heq_of_eq (by rw [Nat.mul_add_div hk0, Nat.div_eq_of_lt hp.1, add_zero])
  · intro n _
    exact Nat.div_add_mod n k
  · intro _ _; rfl

lemma sum_Ico_split_mid (f : ℕ → ℂ) (a a' m : ℕ) :
    ∑ n ∈ Ico a a', f n =
      (∑ n ∈ Ico a (min a' m), f n) + (∑ n ∈ Ico (max a m) a', f n) := by
  by_cases hle : a ≤ a'
  · by_cases h1 : m ≤ a
    · rw [min_eq_right (le_trans h1 hle), max_eq_left h1, Ico_eq_empty_of_le h1, sum_empty, zero_add]
    · by_cases h2 : a' ≤ m
      · rw [min_eq_left h2, max_eq_right (le_of_not_ge h1), Ico_eq_empty_of_le h2, sum_empty, add_zero]
      · rw [min_eq_right (le_of_not_ge h2), max_eq_right (le_of_not_ge h1)]
        exact (Finset.sum_Ico_consecutive f (le_of_not_ge h1) (le_of_not_ge h2)).symm
  · have hlt : a' ≤ a := le_of_not_ge hle
    simp [Ico_eq_empty_of_le hlt,
          Ico_eq_empty_of_le (le_trans (min_le_left a' m) hlt),
          Ico_eq_empty_of_le (le_trans hlt (le_max_left a m))]

/-- **Optimal Extended-Shell Cover**: Any sum over `[u, v) ⊆ [X₀, 2 b X₀)` splits into
at most `optimalShellCost b + 1 ≤ b + ⌊log₂(b - 1)⌋` standard radix shells:
one top shell on `[b X₀, 2 b X₀)` and `optimalShellCost b` dilated shells `f(k t + r)` on `[X₀, 2 X₀)`
with `1 ≤ k ≤ b` and `0 ≤ r < k`. -/
theorem optimal_extended_shell_cover (f : ℕ → ℂ) (b X₀ u v : ℕ) (hb : 2 ≤ b) (_hX : 1 ≤ X₀)
    (hu : X₀ ≤ u) (hv : v ≤ 2 * b * X₀) (B : ℝ) (_hB : 0 ≤ B)
    (hTop : ∀ u' v' : ℕ, b * X₀ ≤ u' → v' ≤ 2 * b * X₀ → ‖∑ n ∈ Ico u' v', f n‖ ≤ B)
    (hLow : ∀ k : ℕ, 1 ≤ k → k ≤ b → ∀ r < k,
      ∀ u' v' : ℕ, X₀ ≤ u' → v' ≤ 2 * X₀ → ‖∑ t ∈ Ico u' v', f (k * t + r)‖ ≤ B) :
    ‖∑ n ∈ Ico u v, f n‖ ≤ ((optimalShellCost b + 1 : ℕ) : ℝ) * B := by
  -- Helper: cover [u, v) ⊆ [X₀, c * X₀) in optimalShellCost c dilated shells
  have hlower : ∀ c : ℕ, 1 ≤ c → c ≤ b → ∀ a a' : ℕ, X₀ ≤ a → a' ≤ c * X₀ →
      ‖∑ n ∈ Ico a a', f n‖ ≤ (optimalShellCost c : ℝ) * B := by
    intro c
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      intro hc1 hcb a a' ha ha'
      match c with
      | 0 => omega
      | 1 =>
        simp only [one_mul] at ha'
        rw [Ico_eq_empty_of_le (le_trans ha' ha), sum_empty, norm_zero]
        simp [optimalShellCost]
      | n + 2 =>
        let c' := n + 2
        let k := (c' + 1) / 2
        have hk1 : 1 ≤ k := by omega
        have hk_lt : k < c' := by omega
        have hk_le_b : k ≤ b := le_trans (le_of_lt hk_lt) hcb
        have hc'_le_2k : c' ≤ 2 * k := by omega
        have hrec : optimalShellCost c' = k + optimalShellCost k := by
          simp [optimalShellCost, c', k]
        rw [sum_Ico_split_mid f a a' (k * X₀)]
        have hleft := ih k hk_lt hk1 hk_le_b a (min a' (k * X₀)) ha (min_le_right _ _)
        have hright : ‖∑ n ∈ Ico (max a (k * X₀)) a', f n‖ ≤ (k : ℝ) * B := by
          rw [sum_Ico_mod_split f k (max a (k * X₀)) a' hk1]
          calc ‖∑ r ∈ range k, ∑ t ∈ Ico ((max a (k * X₀) + k - 1 - r) / k) ((a' + k - 1 - r) / k), f (k * t + r)‖
              ≤ ∑ r ∈ range k, ‖∑ t ∈ Ico ((max a (k * X₀) + k - 1 - r) / k) ((a' + k - 1 - r) / k), f (k * t + r)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _r ∈ range k, B := by
                apply Finset.sum_le_sum; intro r hr
                have hrk : r < k := mem_range.mp hr
                have hlo' : X₀ ≤ (max a (k * X₀) + k - 1 - r) / k := by
                  rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
                  have h1 : k * X₀ ≤ max a (k * X₀) := le_max_right _ _
                  have h2 : X₀ * k = k * X₀ := Nat.mul_comm _ _
                  omega
                have hhi' : (a' + k - 1 - r) / k ≤ 2 * X₀ := by
                  rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < k)]
                  have h1 : a' ≤ k * (2 * X₀) := by
                    calc a' ≤ c' * X₀ := ha'
                      _ ≤ (2 * k) * X₀ := Nat.mul_le_mul_right X₀ hc'_le_2k
                      _ = k * (2 * X₀) := by ring
                  omega
                exact hLow k hk1 hk_le_b r hrk _ _ hlo' hhi'
            _ = (k : ℝ) * B := by simp
        rw [hrec]; push_cast
        calc ‖(∑ n ∈ Ico a (min a' (k * X₀)), f n) + (∑ n ∈ Ico (max a (k * X₀)) a', f n)‖
            ≤ ‖∑ n ∈ Ico a (min a' (k * X₀)), f n‖ + ‖∑ n ∈ Ico (max a (k * X₀)) a', f n‖ := norm_add_le _ _
          _ ≤ (optimalShellCost k : ℝ) * B + (k : ℝ) * B := add_le_add hleft hright
          _ = ((k : ℝ) + (optimalShellCost k : ℝ)) * B := by ring
  rw [sum_Ico_split_mid f u v (b * X₀)]
  have h1 := hlower b (by omega) (le_refl b) u (min v (b * X₀)) hu (min_le_right _ _)
  have h2 := hTop (max u (b * X₀)) v (le_max_right _ _) hv
  push_cast
  calc ‖(∑ n ∈ Ico u (min v (b * X₀)), f n) + (∑ n ∈ Ico (max u (b * X₀)) v, f n)‖
      ≤ ‖∑ n ∈ Ico u (min v (b * X₀)), f n‖ + ‖∑ n ∈ Ico (max u (b * X₀)) v, f n‖ := norm_add_le _ _
    _ ≤ (optimalShellCost b : ℝ) * B + B := add_le_add h1 h2
    _ = ((optimalShellCost b : ℝ) + 1) * B := by ring

/-- Standard-shell Type I input on `[b^ν, 2 b^ν)` allowing bounded relative affine shifts
`n = k * t + r` (`1 ≤ k ≤ b`, `0 ≤ r < k`). -/
def TypeIStandardShiftSpec (b : ℕ) (P : ℤ[X]) (γ : ℝ) (D : ℕ) (θ₁ δ₁ : ℝ) : Prop :=
  ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
    ∀ m L : ℕ, 1 ≤ m → (m : ℝ) ≤ (N : ℝ) ^ θ₁ → 1 ≤ L →
      N < 4 * m * L → m * L < 2 * N →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        (∀ u v : ℕ, b ^ (Nat.log b L + 1) ≤ u → v ≤ 2 * b ^ (Nat.log b L + 1) →
          ‖∑ n ∈ Ico u v, e (γ * (sb b (P.eval ((m * n : ℕ) : ℤ)) : ℝ) + R.eval ((m * n : ℕ) : ℝ))‖
            ≤ C₁ * ((b ^ (Nat.log b L + 1) : ℕ) : ℝ) ^ (1 - δ₁))
        ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ b → ∀ r < k,
          ∀ u v : ℕ, b ^ (Nat.log b L) ≤ u → v ≤ 2 * b ^ (Nat.log b L) →
            ‖∑ t ∈ Ico u v,
                e (γ * (sb b (P.eval ((m * (k * t + r) : ℕ) : ℤ)) : ℝ) +
                  R.eval ((m * (k * t + r) : ℕ) : ℝ))‖
              ≤ C₁ * ((b ^ (Nat.log b L + 1) : ℕ) : ℝ) ^ (1 - δ₁))

/-- Standard-shell Type II pair input on `[b^ν, 2 b^ν)` allowing bounded relative affine shifts
`n = k * t + r` (`1 ≤ k ≤ b`, `0 ≤ r < k`). -/
def TypeIIStandardShiftSpec (b : ℕ) (P : ℤ[X]) (γ : ℝ) (D : ℕ) (θ₂ δ₂ : ℝ) : Prop :=
  ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N →
    ∀ M L : ℕ, 1 ≤ M → (N : ℝ) ^ θ₂ ≤ (M : ℝ) → M * M < 2 * N → 1 ≤ L →
      N < 4 * M * L → M * L < 2 * N →
      ∀ m₁ ∈ Ico M (2 * M), ∀ m₂ ∈ Ico M (2 * M), m₁ ≠ m₂ →
        ∀ R : ℝ[X], R.natDegree ≤ D →
          (∀ u v : ℕ, b ^ (Nat.log b L + 1) ≤ u → v ≤ 2 * b ^ (Nat.log b L + 1) →
            ‖∑ n ∈ Ico u v,
                e (γ * (sb b (P.eval ((m₁ * n : ℕ) : ℤ)) : ℝ) + R.eval ((m₁ * n : ℕ) : ℝ)) *
                starRingEnd ℂ (e (γ * (sb b (P.eval ((m₂ * n : ℕ) : ℤ)) : ℝ) + R.eval ((m₂ * n : ℕ) : ℝ)))‖
              ≤ C₂ * ((b ^ (Nat.log b L + 1) : ℕ) : ℝ) ^ (1 - δ₂))
          ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ b → ∀ r < k,
            ∀ u v : ℕ, b ^ (Nat.log b L) ≤ u → v ≤ 2 * b ^ (Nat.log b L) →
              ‖∑ t ∈ Ico u v,
                  e (γ * (sb b (P.eval ((m₁ * (k * t + r) : ℕ) : ℤ)) : ℝ) +
                    R.eval ((m₁ * (k * t + r) : ℕ) : ℝ)) *
                  starRingEnd ℂ (e (γ * (sb b (P.eval ((m₂ * (k * t + r) : ℕ) : ℤ)) : ℝ) +
                    R.eval ((m₂ * (k * t + r) : ℕ) : ℝ)))‖
                ≤ C₂ * ((b ^ (Nat.log b L + 1) : ℕ) : ℝ) ^ (1 - δ₂))

/-- **Optimal-Shell Upgrade (Type I)**: Standard-shell Type I with bounded relative affine
shifts `1 ≤ k ≤ b, 0 ≤ r < k` upgrades to `TypeIShellSpec` on `[b^(ν-1), 2 b^ν)` at
exact DP-minimal cost `optimalShellCost b + 1 ≤ b + ⌊log₂(b - 1)⌋` with ZERO exponent loss. -/
theorem standard_shift_to_extended_typeI
    (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (γ : ℝ) (D : ℕ) (θ₁ δ₁ : ℝ)
    (hStd : TypeIStandardShiftSpec b P γ D θ₁ δ₁) :
    TypeIShellSpec b P γ D θ₁ δ₁ := by
  obtain ⟨C₁, hC₁_nn, N₁, hBound⟩ := hStd
  refine ⟨((optimalShellCost b + 1 : ℕ) : ℝ) * C₁, by positivity, N₁, ?_⟩
  intro N hN m L hm1 hmθ hL1 hlo hhi u v hu hv R hR
  obtain ⟨hTop, hLow⟩ := hBound N hN m L hm1 hmθ hL1 hlo hhi R hR
  let X₀ := b ^ (Nat.log b L)
  have hX₀ : 1 ≤ X₀ := Nat.one_le_pow _ b (by omega)
  have hbX : b * X₀ = b ^ (Nat.log b L + 1) := by dsimp [X₀]; rw [pow_succ, Nat.mul_comm]
  have h2bX : 2 * b * X₀ = 2 * b ^ (Nat.log b L + 1) := by rw [← hbX]; ring
  let B := C₁ * ((b ^ (Nat.log b L + 1) : ℕ) : ℝ) ^ (1 - δ₁)
  have hcov := optimal_extended_shell_cover
    (fun n => e (γ * (sb b (P.eval ((m * n : ℕ) : ℤ)) : ℝ) + R.eval ((m * n : ℕ) : ℝ)))
    b X₀ u v hb hX₀ hu (by rwa [h2bX]) B (by positivity)
    (fun u' v' hu' hv' => hTop u' v' (by rwa [← hbX]) (by rwa [← h2bX]))
    (fun k hk1 hkb r hr u' v' hu' hv' => hLow k hk1 hkb r hr u' v' hu' hv')
  simpa [B, mul_assoc] using hcov

/-- **Optimal-Shell Upgrade (Type II)**: Standard-shell Type II pair bounds with bounded
relative affine shifts `1 ≤ k ≤ b, 0 ≤ r < k` upgrade to `TypeIIShellSpec` on `[b^(ν-1), 2 b^ν)`
at exact DP-minimal cost `optimalShellCost b + 1 ≤ b + ⌊log₂(b - 1)⌋` with ZERO exponent loss. -/
theorem standard_shift_to_extended_typeII
    (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (γ : ℝ) (D : ℕ) (θ₂ δ₂ : ℝ)
    (hStd : TypeIIStandardShiftSpec b P γ D θ₂ δ₂) :
    TypeIIShellSpec b P γ D θ₂ δ₂ := by
  obtain ⟨C₂, hC₂_nn, N₂, hBound⟩ := hStd
  refine ⟨((optimalShellCost b + 1 : ℕ) : ℝ) * C₂, by positivity, N₂, ?_⟩
  intro N hN M L hM1 hMθ hM2 hL1 hlo hhi m₁ hm₁ m₂ hm₂ hne u v hu hv R hR
  obtain ⟨hTop, hLow⟩ := hBound N hN M L hM1 hMθ hM2 hL1 hlo hhi m₁ hm₁ m₂ hm₂ hne R hR
  let X₀ := b ^ (Nat.log b L)
  have hX₀ : 1 ≤ X₀ := Nat.one_le_pow _ b (by omega)
  have hbX : b * X₀ = b ^ (Nat.log b L + 1) := by dsimp [X₀]; rw [pow_succ, Nat.mul_comm]
  have h2bX : 2 * b * X₀ = 2 * b ^ (Nat.log b L + 1) := by rw [← hbX]; ring
  let B := C₂ * ((b ^ (Nat.log b L + 1) : ℕ) : ℝ) ^ (1 - δ₂)
  have hcov := optimal_extended_shell_cover
    (fun n => e (γ * (sb b (P.eval ((m₁ * n : ℕ) : ℤ)) : ℝ) + R.eval ((m₁ * n : ℕ) : ℝ)) *
      starRingEnd ℂ (e (γ * (sb b (P.eval ((m₂ * n : ℕ) : ℤ)) : ℝ) + R.eval ((m₂ * n : ℕ) : ℝ))))
    b X₀ u v hb hX₀ hu (by rwa [h2bX]) B (by positivity)
    (fun u' v' hu' hv' => hTop u' v' (by rwa [← hbX]) (by rwa [← h2bX]))
    (fun k hk1 hkb r hr u' v' hu' hv' => hLow k hk1 hkb r hr u' v' hu' hv')
  simpa [B, mul_assoc] using hcov

/-- **Unified End-to-End PR Pipeline (`primes_spec_from_standard_shift`)**:
For every base `b ≥ 2`, polynomial `P : ℤ[X]` with `deg P ≥ 2` and `leadingCoeff P > 0`,
`γ : ℝ` with `(b - 1) γ ∉ ℤ`, and `D : ℕ`, standard-shell Type I & Type II estimates
with bounded relative affine shifts `1 ≤ k ≤ b, 0 ≤ r < k` upgrade via the DP-minimal
shell cover (`optimalShellCost b + 1 ≤ b + ⌊log₂(b - 1)⌋`, zero exponent loss) and
assemble via Vaughan's identity directly into `PrimesSpecVonMangoldt`
(`H4.Spec.primes` for `Weight.vonMangoldt`). -/
theorem primes_spec_from_standard_shift
    (hInputs : ∀ (b : ℕ) (_hb : 2 ≤ b) (P : ℤ[X]) (_hd : 2 ≤ P.natDegree)
      (_hlead : 0 < P.leadingCoeff) (γ : ℝ) (_hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ),
      ∃ θ₁ θ₂ δ₁ δ₂ : ℝ, 0 < θ₂ ∧ θ₂ < min (θ₁ / 2) (1 / 3) ∧
        0 < δ₁ ∧ δ₁ ≤ 1 / 2 ∧ 0 < δ₂ ∧ δ₂ ≤ 1 / 2 ∧
        TypeIStandardShiftSpec b P γ D θ₁ δ₁ ∧ TypeIIStandardShiftSpec b P γ D θ₂ δ₂) :
    PrimesSpecVonMangoldt :=
  primes_spec_from_typeI_typeII fun b hb P hd hlead γ hγ D => by
    obtain ⟨θ₁, θ₂, δ₁, δ₂, hθ₂, hgap, hδ₁, hδ₁_le, hδ₂, hδ₂_le, hT1, hT2⟩ :=
      hInputs b hb P hd hlead γ hγ D
    exact ⟨θ₁, θ₂, δ₁, δ₂, hθ₂, hgap, hδ₁, hδ₁_le, hδ₂, hδ₂_le,
      standard_shift_to_extended_typeI b hb P γ D θ₁ δ₁ hT1,
      standard_shift_to_extended_typeII b hb P γ D θ₂ δ₂ hT2⟩

#print axioms divisor_card_le_rpow
#print axioms vaughan_term2_coeff_bound
#print axioms vaughan_term3_coeff_bound
#print axioms abel_log_mul_Ico
#print axioms typeI_log_single_shell_masked
#print axioms typeII_box_swap
#print axioms bilinear_dyadic_partition
#print axioms vaughan_bilinear_masked
#print axioms pr_assembly_end_to_end
#print axioms primes_spec_from_typeI_typeII
#print axioms optimal_extended_shell_cover
#print axioms standard_shift_to_extended_typeI
#print axioms standard_shift_to_extended_typeII
#print axioms primes_spec_from_standard_shift

end H4P.HL.C2.harvest.EndToEndPR
