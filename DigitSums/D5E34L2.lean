import Mathlib
import DigitSums.D5E34L

/-!
# D5 §14: Theorem `thm:e34-L` (A local law on average over the intervals)

Paper: `notes/round4-2026-11-25/papers-staging/D5-prime-plus-integer/prime_plus_integer_every_n.tex`,
Section `sec:e34-short` (`thm:e34-L`) and `sec:e34-proofL`.

Proves unconditionally (zero hypotheses):
* `thm_e34_L`: for all `L ≥ 10^11`, `(19/30) L + 5 ≤ ℓ ≤ L - 7`, every coefficient function `c`
  (`‖c t‖ ≤ 1`), and any map `k : ℕ → ℤ`,
  `‖∑ t ∈ Ico (2^(A-1)) (2^A), c t * (Ht ℓ t (k t) - b_ell ℓ (k t) * thetaI ℓ t)‖ ≤ EL L * 2^L`
  where `A = L - ℓ` and `EL L = 3e11 * (log₂ L)^3 / L`.
* `thm_e34_L_exceptional`: the "In particular" corollary bounding the number of exceptional `t`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D5E34L2

open Finset Real DigitSums ComplexConjugate
open DigitSums.D5E34 DigitSums.D5E34B DigitSums.D5E34L DigitSums.D5FromUstarProof
open scoped Nat

/-! ## Definitions matching D5 §14 -/

/-- `b_ℓ(k) = C(ℓ-1, k-1) * 2^{1-ℓ}` for `1 ≤ k ≤ ℓ` (and `0` otherwise). -/
noncomputable def b_ell (ℓ : ℕ) (k : ℤ) : ℝ :=
  if 1 ≤ k ∧ k ≤ ℓ then ((ℓ - 1).choose (k - 1).toNat : ℝ) / (2 : ℝ) ^ (ℓ - 1) else 0

/-- `H_t(k) = ∑_{p ∈ I_t, p prime, s(v(p)) = k} log p`. -/
noncomputable def Ht (ℓ t : ℕ) (k : ℤ) : ℝ :=
  ∑ p ∈ (Ico (t * 2 ^ ℓ) ((t + 1) * 2 ^ ℓ)).filter (fun p => p.Prime ∧ (s (p % 2 ^ ℓ) : ℤ) = k),
    Real.log (p : ℝ)

/-- `θ(I_t) = ∑_{p ∈ I_t, p prime} log p`. -/
noncomputable def thetaI (ℓ t : ℕ) : ℝ :=
  ∑ p ∈ (Ico (t * 2 ^ ℓ) ((t + 1) * 2 ^ ℓ)).filter Nat.Prime, Real.log (p : ℝ)

/-- `E_L = 3 * 10^11 * (log₂ L)^3 / L`. -/
noncomputable def EL (L : ℕ) : ℝ := 3e11 * (Real.logb 2 (L : ℝ)) ^ 3 / (L : ℝ)

/-- `Ψ_c(β) = ∑_{p ∈ 𝔅_L, p prime} log p * c(T(p)) * e(β s(v(p)))`. -/
noncomputable def Psi (L ℓ : ℕ) (c : ℕ → ℂ) (β : ℝ) : ℂ :=
  ∑ p ∈ (Ioc (2 ^ (L - 1)) (2 ^ L)).filter Nat.Prime,
    (Real.log (p : ℝ) : ℂ) * c (p / 2 ^ ℓ) * ee (β * (s (p % 2 ^ ℓ) : ℝ))

/-- `Θ_c = Ψ_c(0)`. -/
noncomputable def Theta (L ℓ : ℕ) (c : ℕ → ℂ) : ℂ := Psi L ℓ c 0

/-- `Δ_c(β) = ‖Ψ_c(β) - e(β(ℓ+1)/2) cos^{ℓ-1}(πβ) Θ_c‖`. -/
noncomputable def DeltaC (L ℓ : ℕ) (c : ℕ → ℂ) (β : ℝ) : ℝ :=
  ‖Psi L ℓ c β - ee (β * (((ℓ : ℝ) + 1) / 2)) * (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) * Theta L ℓ c‖

/-! ## Part 1: Elementary prime bounds (`θ(𝔅_L) ≤ 1.04 · 2^L` and prime-power removal) -/

/-- `θ(𝔅_L) ≤ (log 2) · 2^L ≤ 1.04 · 2^L` via the central binomial coefficient `C(2^L, 2^{L-1})`. -/
theorem theta_BL_le {L : ℕ} (hL : 2 ≤ L) :
    ∑ p ∈ (Ioc (2 ^ (L - 1)) (2 ^ L)).filter Nat.Prime, Real.log (p : ℝ) ≤ 1.04 * (2 : ℝ) ^ L := by
  set M := 2 ^ (L - 1)
  have h2M : 2 ^ L = 2 * M := by simp only [M]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  set P := (Ioc M (2 * M)).filter Nat.Prime
  have hdvd : (∏ p ∈ P, p) ∣ Nat.choose (2 * M) M := by
    refine Finset.prod_primes_dvd _ (fun p hp => (mem_filter.1 hp).2.prime) (fun p hp => ?_)
    have hp' := mem_filter.1 hp
    have hM_lt : M < p := (mem_Ioc.1 hp'.1).1
    have hp_le : p ≤ 2 * M := (mem_Ioc.1 hp'.1).2
    have h1 : p ∣ (2 * M)! := hp'.2.dvd_factorial.2 hp_le
    have h2 : ¬ p ∣ M ! := by rw [hp'.2.dvd_factorial]; omega
    have h3 : (2 * M)! = Nat.choose (2 * M) M * (M ! * M !) := by
      have := Nat.choose_mul_factorial_mul_factorial (show M ≤ 2 * M by omega)
      rw [show 2 * M - M = M by omega] at this
      linarith
    rw [h3] at h1
    rcases hp'.2.dvd_mul.1 h1 with h | h
    · exact h
    · exfalso; rcases hp'.2.dvd_mul.1 h with h' | h' <;> exact h2 h'
  have hpos : 0 < Nat.choose (2 * M) M := Nat.choose_pos (by omega)
  have hle_choose : ∏ p ∈ P, p ≤ Nat.choose (2 * M) M := Nat.le_of_dvd hpos hdvd
  have hchoose_le : Nat.choose (2 * M) M ≤ 2 ^ (2 * M) := by
    calc Nat.choose (2 * M) M ≤ ∑ k ∈ range (2 * M + 1), Nat.choose (2 * M) k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
      _ = 2 ^ (2 * M) := Nat.sum_range_choose (2 * M)
  have hprod_le : (∏ p ∈ P, (p : ℝ)) ≤ (2 : ℝ) ^ (2 * M) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (hle_choose.trans hchoose_le)
  have hprod_pos : (0 : ℝ) < ∏ p ∈ P, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (mem_filter.1 hp).2.pos
  have hlog := Real.log_le_log hprod_pos hprod_le
  rw [Real.log_prod (fun p hp => by exact_mod_cast (mem_filter.1 hp).2.ne_zero), Real.log_pow] at hlog
  rw [← h2M] at hlog
  have hlog2 : Real.log 2 ≤ 1.04 := by have := Real.log_two_lt_d9; linarith
  calc ∑ p ∈ (Ioc (2 ^ (L - 1)) (2 ^ L)).filter Nat.Prime, Real.log (p : ℝ)
      = ∑ p ∈ P, Real.log (p : ℝ) := by simp only [P, M, h2M]
    _ ≤ ((2 ^ L : ℕ) : ℝ) * Real.log 2 := hlog
    _ ≤ 1.04 * (2 : ℝ) ^ L := by push_cast; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L by positivity]

/-- Prime powers in `𝔅_L` contribute at most `2 * L * 2^{L/2}` to any `Λ`-sum with `|w| ≤ 1`. -/
theorem prime_power_err_le {L : ℕ} (hL : 4 ≤ L) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ‖∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L), (ArithmeticFunction.vonMangoldt n : ℂ) * w n -
      ∑ p ∈ (Ioc (2 ^ (L - 1)) (2 ^ L)).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * w p‖ ≤
      2 * (L : ℝ) * (2 : ℝ) ^ ((L : ℝ) / 2) := by
  set B := Ioc (2 ^ (L - 1)) (2 ^ L)
  have hsplit : ∑ n ∈ B, (ArithmeticFunction.vonMangoldt n : ℂ) * w n -
      ∑ p ∈ B.filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * w p =
      ∑ n ∈ B.filter (fun n => ¬ n.Prime), (ArithmeticFunction.vonMangoldt n : ℂ) * w n := by
    rw [← Finset.sum_filter_add_sum_filter_not B Nat.Prime]
    have hp : ∑ n ∈ B.filter Nat.Prime, (ArithmeticFunction.vonMangoldt n : ℂ) * w n =
        ∑ p ∈ B.filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * w p := by
      apply sum_congr rfl; intro p hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.1 hp).2]
    rw [hp]; ring
  rw [hsplit]
  have h1 : ‖∑ n ∈ B.filter (fun n => ¬ n.Prime), (ArithmeticFunction.vonMangoldt n : ℂ) * w n‖ ≤
      ∑ n ∈ B.filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hw n)
  have h2 : ∑ n ∈ B.filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      Chebyshev.psi ((2 : ℝ) ^ L) - Chebyshev.theta ((2 : ℝ) ^ L) := by
    have hsub : B.filter (fun n => ¬ n.Prime) ⊆ (Icc 1 (2 ^ L)).filter (fun n => ¬ n.Prime) := by
      intro n hn; simp only [B, mem_filter, mem_Ioc, mem_Icc] at hn ⊢
      exact ⟨⟨by have : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow; omega, hn.1.2⟩, hn.2⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg).trans (le_of_eq ?_)
    unfold Chebyshev.psi Chebyshev.theta
    rw [show ⌊(2 : ℝ) ^ L⌋₊ = 2 ^ L by rw [← Nat.cast_two, ← Nat.cast_pow, Nat.floor_natCast]]
    have hIoc : Ioc 0 (2 ^ L) = Icc 1 (2 ^ L) := by ext n; simp only [mem_Ioc, mem_Icc]; omega
    rw [hIoc, ← Finset.sum_filter_add_sum_filter_not (Icc 1 (2 ^ L)) Nat.Prime]
    have hp : ∑ n ∈ (Icc 1 (2 ^ L)).filter Nat.Prime, ArithmeticFunction.vonMangoldt n =
        ∑ p ∈ (Icc 1 (2 ^ L)).filter Nat.Prime, Real.log (p : ℝ) :=
      sum_congr rfl fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.1 hp).2
    rw [hp]; ring
  have h3 := Chebyshev.psi_sub_theta_le (x := (2 : ℝ) ^ L) (one_le_pow₀ (by norm_num))
  have hsqrt : Real.sqrt ((2 : ℝ) ^ L) = (2 : ℝ) ^ ((L : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hlog : Real.log ((2 : ℝ) ^ L) ≤ (L : ℝ) := by
    rw [Real.log_pow]; have := Real.log_two_lt_d9; nlinarith [Nat.cast_nonneg (α := ℝ) L]
  rw [hsqrt] at h3
  calc _ ≤ Chebyshev.psi ((2 : ℝ) ^ L) - Chebyshev.theta ((2 : ℝ) ^ L) := h1.trans h2
    _ ≤ 2 * (2 : ℝ) ^ ((L : ℝ) / 2) * Real.log ((2 : ℝ) ^ L) := h3
    _ ≤ 2 * (L : ℝ) * (2 : ℝ) ^ ((L : ℝ) / 2) := by
        have : 0 ≤ (2 : ℝ) ^ ((L : ℝ) / 2) := by positivity
        nlinarith

/-! ## Part 2: Integral identities and reduction to `∫ Δ` -/

theorem int_ee_int_half (k : ℤ) :
    ∫ β in (-1 / 2 : ℝ)..(1 / 2), ee (β * (k : ℝ)) = if k = 0 then (1 : ℂ) else 0 := by
  have h := UstarBlock.integral_ee_int k
  have e : (fun β : ℝ => ee (β * (k : ℝ))) = (fun β : ℝ => ee ((k : ℝ) * β)) := by
    funext β; rw [mul_comm]
  rw [e]; exact h

/-- `∫_{-1/2}^{1/2} e(β((ℓ+1)/2 - k)) cos(πβ)^{ℓ-1} dβ = b_ℓ(k)`. -/
theorem int_cos_pow_ee {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℤ) :
    ∫ β in (-1 / 2 : ℝ)..(1 / 2),
      ee (β * (((ℓ : ℝ) + 1) / 2 - (k : ℝ))) * (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) =
      (b_ell ℓ k : ℂ) := by
  have hpt : ∀ β : ℝ,
      ee (β * (((ℓ : ℝ) + 1) / 2 - (k : ℝ))) * (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) =
      (((2 : ℝ) ^ (ℓ - 1) : ℝ) : ℂ)⁻¹ *
        ∑ j ∈ range ℓ, (((ℓ - 1).choose j : ℕ) : ℂ) * ee (β * (((j : ℤ) + 1 - k : ℤ) : ℝ)) := by
    intro β
    have hcos : (Real.cos (Real.pi * β) : ℂ) = (ee (β / 2) + ee (-(β / 2))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      unfold ee
      congr 1; congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    have hfac : ee (β / 2) + ee (-(β / 2)) = ee (-(β / 2)) * (ee β + 1) := by
      rw [mul_add, mul_one, ← ee_add, show -(β / 2) + β = β / 2 by ring]
    rw [hcos, div_pow, hfac, mul_pow, add_pow]
    simp only [one_pow, mul_one]
    have hpow : (ee (-(β / 2))) ^ (ℓ - 1) = ee (-(β * ((ℓ - 1 : ℕ) : ℝ) / 2)) := by
      rw [← ee_mul_nat]; congr 1; ring
    rw [hpow, show range (ℓ - 1 + 1) = range ℓ by congr 1; omega]
    have hcast : (((2 : ℝ) ^ (ℓ - 1) : ℝ) : ℂ)⁻¹ = ((2 : ℂ) ^ (ℓ - 1))⁻¹ := by push_cast; rfl
    set z1 : ℂ := ee (β * (((ℓ : ℝ) + 1) / 2 - (k : ℝ)))
    set z2 : ℂ := ee (-(β * ((ℓ - 1 : ℕ) : ℝ) / 2))
    set inv2 : ℂ := ((2 : ℂ) ^ (ℓ - 1))⁻¹
    rw [hcast, div_eq_mul_inv]
    rw [show z1 * (z2 * (∑ x ∈ range ℓ, ee β ^ x * ↑((ℓ - 1).choose x)) * inv2) =
        inv2 * ∑ x ∈ range ℓ, ↑((ℓ - 1).choose x) * (z1 * z2 * ee β ^ x) by
      rw [mul_sum]; simp only [mul_sum, sum_mul]; apply sum_congr rfl; intro j _; ring]
    congr 1; apply sum_congr rfl; intro j _; congr 1
    simp only [z1, z2]; rw [← ee_mul_nat, ← ee_add, ← ee_add]; congr 1
    rw [Nat.cast_sub hℓ]; push_cast; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  have hci : ∀ j ∈ range ℓ, IntervalIntegrable
      (fun β : ℝ => (((ℓ - 1).choose j : ℕ) : ℂ) * ee (β * (((j : ℤ) + 1 - k : ℤ) : ℝ))) MeasureTheory.volume (-1 / 2) (1 / 2) :=
    fun j _ => (continuous_const.mul (UstarBlock.cont_ee.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hci]
  simp_rw [intervalIntegral.integral_const_mul, int_ee_int_half]
  unfold b_ell
  by_cases hk : 1 ≤ k ∧ k ≤ ℓ
  · rw [if_pos hk]
    set j0 := (k - 1).toNat
    have hj0 : j0 ∈ range ℓ := mem_range.2 (by omega)
    rw [Finset.sum_eq_single j0]
    · have h0 : ((j0 : ℤ) + 1 - k) = 0 := by omega
      rw [if_pos h0, mul_one, div_eq_inv_mul]; push_cast; ring
    · intro j _ hne
      have hne0 : (j : ℤ) + 1 - k ≠ 0 := by omega
      rw [if_neg hne0, mul_zero]
    · intro hnot; exact absurd hj0 hnot
  · rw [if_neg hk]
    have h0 : ∑ j ∈ range ℓ, (((ℓ - 1).choose j : ℕ) : ℂ) *
        (if (j : ℤ) + 1 - k = 0 then (1 : ℂ) else 0) = 0 := by
      apply sum_eq_zero; intro j hj
      have hj' := mem_range.1 hj
      rw [if_neg (by omega), mul_zero]
    rw [h0, mul_zero]; simp

/-- Reduction of the target sum to `∫_{-1/2}^{1/2} [Ψ_{c_β}(β) - e(β(ℓ+1)/2) cos^{ℓ-1}(πβ) Θ_{c_β}] dβ`. -/
theorem target_eq_integral {L ℓ : ℕ} (hL : 10 ≤ L) (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ < L)
    (c : ℕ → ℂ) (k : ℕ → ℤ) :
    let A := L - ℓ
    let cβ : ℝ → ℕ → ℂ := fun β t => c t * ee (-(β * (k t : ℝ)))
    ∑ t ∈ Ico (2 ^ (A - 1)) (2 ^ A), c t * ((Ht ℓ t (k t) : ℂ) - (b_ell ℓ (k t) : ℂ) * (thetaI ℓ t : ℂ)) =
      ∫ β in (-1 / 2 : ℝ)..(1 / 2),
        (Psi L ℓ (cβ β) β - ee (β * (((ℓ : ℝ) + 1) / 2)) * (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) * Theta L ℓ (cβ β)) := by
  intro A cβ
  have hA1 : 1 ≤ A := by omega
  -- First show `Ico (2^(L-1)) (2^L)` and `Ioc (2^(L-1)) (2^L)` have the same primes!
  have hP_eq : (Ioc (2 ^ (L - 1)) (2 ^ L)).filter Nat.Prime = (Ico (2 ^ (L - 1)) (2 ^ L)).filter Nat.Prime := by
    ext p; simp only [mem_filter, mem_Ioc, mem_Ico]
    have hnot1 : ¬ (2 ^ (L - 1)).Prime := fun hp => by
      have h2 : 2 ∣ 2 ^ (L - 1) := dvd_pow_self 2 (by omega)
      rcases (Nat.dvd_prime hp).1 h2 with h | h
      · omega
      · have : 2 ^ 2 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    have hnot2 : ¬ (2 ^ L).Prime := fun hp => by
      have h2 : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega)
      rcases (Nat.dvd_prime hp).1 h2 with h | h
      · omega
      · have : 2 ^ 2 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨h1.le, lt_of_le_of_ne h2 (fun heq => hnot2 (heq ▸ hp))⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨lt_of_le_of_ne h1 (fun heq => hnot1 (heq.symm ▸ hp)), h2.le⟩, hp⟩
  -- Partition `(Ico (2^(L-1)) (2^L)).filter Prime` by `t = p / 2^ℓ ∈ Ico (2^(A-1)) (2^A)`
  have hpart : ∀ (F : ℕ → ℂ),
      ∑ p ∈ (Ioc (2 ^ (L - 1)) (2 ^ L)).filter Nat.Prime, F p =
      ∑ t ∈ Ico (2 ^ (A - 1)) (2 ^ A),
        ∑ p ∈ (Ico (t * 2 ^ ℓ) ((t + 1) * 2 ^ ℓ)).filter Nat.Prime, F p := by
    intro F; rw [hP_eq]
    have hmaps : ∀ p ∈ (Ico (2 ^ (L - 1)) (2 ^ L)).filter Nat.Prime, p / 2 ^ ℓ ∈ Ico (2 ^ (A - 1)) (2 ^ A) := by
      intro p hp; simp only [mem_filter, mem_Ico] at hp ⊢
      have hP0 : 0 < 2 ^ ℓ := by positivity
      constructor
      · rw [Nat.le_div_iff_mul_le hP0, ← pow_add, show A - 1 + ℓ = L - 1 by omega]; exact hp.1.1
      · rw [Nat.div_lt_iff_lt_mul hP0, ← pow_add, show A + ℓ = L by omega]; exact hp.1.2
    rw [← sum_fiberwise_of_maps_to hmaps]
    apply sum_congr rfl; intro t ht; apply sum_congr
    · ext p; simp only [mem_filter, mem_Ico]
      have ht' := mem_Ico.1 ht
      have hP0 : 0 < 2 ^ ℓ := by positivity
      constructor
      · rintro ⟨⟨_, hp⟩, rfl⟩
        exact ⟨⟨Nat.div_mul_le_self p (2 ^ ℓ), by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hP0⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        have hdiv : p / 2 ^ ℓ = t := div_eq_iff_two_pow.2 ⟨h1, by linarith⟩
        have hlo : 2 ^ (L - 1) ≤ p := by
          calc 2 ^ (L - 1) = 2 ^ (A - 1) * 2 ^ ℓ := by rw [← pow_add, show A - 1 + ℓ = L - 1 by omega]
            _ ≤ t * 2 ^ ℓ := Nat.mul_le_mul_right _ ht'.1
            _ ≤ p := h1
        have hhi : p < 2 ^ L := by
          calc p < (t + 1) * 2 ^ ℓ := h2
            _ ≤ 2 ^ A * 2 ^ ℓ := Nat.mul_le_mul_right _ ht'.2
            _ = 2 ^ L := by rw [← pow_add, show A + ℓ = L by omega]
        exact ⟨⟨⟨hlo, hhi⟩, hp⟩, hdiv⟩
    · intro _ _; rfl
  -- Now rewrite the integrand via `hpart` and pull the integral inside the finite sums!
  have hint_rew : ∀ β : ℝ,
      Psi L ℓ (cβ β) β - ee (β * (((ℓ : ℝ) + 1) / 2)) * (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) * Theta L ℓ (cβ β) =
      ∑ t ∈ Ico (2 ^ (A - 1)) (2 ^ A), c t *
        ((∑ p ∈ (Ico (t * 2 ^ ℓ) ((t + 1) * 2 ^ ℓ)).filter Nat.Prime,
            (Real.log (p : ℝ) : ℂ) * ee (β * (((s (p % 2 ^ ℓ) : ℤ) - k t : ℤ) : ℝ))) -
          (ee (β * (((ℓ : ℝ) + 1) / 2 - (k t : ℝ))) * (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1)) * (thetaI ℓ t : ℂ)) := by
    intro β
    unfold Theta; unfold Psi
    rw [hpart, hpart, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro t _
    rw [mul_sub, mul_sum, mul_sum]
    congr 1
    · apply sum_congr rfl; intro p hp
      have hp' := (mem_filter.1 hp).1; simp only [mem_Ico] at hp'
      have hdiv : p / 2 ^ ℓ = t := div_eq_iff_two_pow.2 ⟨hp'.1, by linarith⟩
      rw [hdiv]; simp only [cβ]
      have hee : ee (-(β * (k t : ℝ))) * ee (β * (s (p % 2 ^ ℓ) : ℝ)) =
          ee (β * (((s (p % 2 ^ ℓ) : ℤ) - k t : ℤ) : ℝ)) := by
        rw [← ee_add]; congr 1; push_cast; ring
      calc (Real.log (p : ℝ) : ℂ) * (c t * ee (-(β * (k t : ℝ)))) * ee (β * (s (p % 2 ^ ℓ) : ℝ))
          = c t * ((Real.log (p : ℝ) : ℂ) * (ee (-(β * (k t : ℝ))) * ee (β * (s (p % 2 ^ ℓ) : ℝ)))) := by ring
        _ = _ := by rw [hee]
    · unfold thetaI; rw [Complex.ofReal_sum, mul_sum, mul_sum]
      apply sum_congr rfl; intro p hp
      have hp' := (mem_filter.1 hp).1; simp only [mem_Ico] at hp'
      have hdiv : p / 2 ^ ℓ = t := div_eq_iff_two_pow.2 ⟨hp'.1, by linarith⟩
      rw [hdiv]; simp only [cβ, zero_mul, ee_zero, mul_one]
      have hee : ee (β * (((ℓ : ℝ) + 1) / 2)) * ee (-(β * (k t : ℝ))) =
          ee (β * (((ℓ : ℝ) + 1) / 2 - (k t : ℝ))) := by
        rw [← ee_add]; congr 1; ring
      calc ee (β * (((ℓ : ℝ) + 1) / 2)) * (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) *
            ((Real.log (p : ℝ) : ℂ) * (c t * ee (-(β * (k t : ℝ)))))
          = c t * (ee (β * (((ℓ : ℝ) + 1) / 2)) * ee (-(β * (k t : ℝ))) *
              (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) * (Real.log (p : ℝ) : ℂ)) := by ring
        _ = _ := by rw [hee]
  simp_rw [hint_rew]
  have hcont_t : ∀ t : ℕ, Continuous (fun β : ℝ => c t *
      ((∑ p ∈ (Ico (t * 2 ^ ℓ) ((t + 1) * 2 ^ ℓ)).filter Nat.Prime,
          (Real.log (p : ℝ) : ℂ) * ee (β * (((s (p % 2 ^ ℓ) : ℤ) - k t : ℤ) : ℝ))) -
        (ee (β * (((ℓ : ℝ) + 1) / 2 - (k t : ℝ))) * (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1)) * (thetaI ℓ t : ℂ))) := fun t => by
    refine continuous_const.mul ((continuous_finsetSum _ fun p _ =>
      continuous_const.mul (UstarBlock.cont_ee.comp (continuous_id.mul continuous_const))).sub ?_)
    exact ((UstarBlock.cont_ee.comp (continuous_id.mul continuous_const)).mul
      ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).pow _)).mul continuous_const
  rw [intervalIntegral.integral_finsetSum (fun t _ => (hcont_t t).intervalIntegrable _ _)]
  apply sum_congr rfl; intro t _
  rw [intervalIntegral.integral_const_mul]; congr 1
  have hcont1 : Continuous (fun β : ℝ => ∑ p ∈ (Ico (t * 2 ^ ℓ) ((t + 1) * 2 ^ ℓ)).filter Nat.Prime,
      (Real.log (p : ℝ) : ℂ) * ee (β * (((s (p % 2 ^ ℓ) : ℤ) - k t : ℤ) : ℝ))) :=
    continuous_finsetSum _ fun p _ => continuous_const.mul (UstarBlock.cont_ee.comp (continuous_id.mul continuous_const))
  have hcont2 : Continuous (fun β : ℝ =>
      (ee (β * (((ℓ : ℝ) + 1) / 2 - (k t : ℝ))) * (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1)) * (thetaI ℓ t : ℂ)) :=
    ((UstarBlock.cont_ee.comp (continuous_id.mul continuous_const)).mul
      ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).pow _)).mul continuous_const
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
  congr 1
  · have hcp : ∀ p ∈ (Ico (t * 2 ^ ℓ) ((t + 1) * 2 ^ ℓ)).filter Nat.Prime, IntervalIntegrable
        (fun β : ℝ => (Real.log (p : ℝ) : ℂ) * ee (β * (((s (p % 2 ^ ℓ) : ℤ) - k t : ℤ) : ℝ))) MeasureTheory.volume (-1 / 2) (1 / 2) :=
      fun p _ => (continuous_const.mul (UstarBlock.cont_ee.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hcp]
    simp_rw [intervalIntegral.integral_const_mul, int_ee_int_half]
    unfold Ht; rw [Complex.ofReal_sum]
    have hflt : ((Ico (t * 2 ^ ℓ) ((t + 1) * 2 ^ ℓ)).filter Nat.Prime).filter (fun p => (s (p % 2 ^ ℓ) : ℤ) - k t = 0) =
        (Ico (t * 2 ^ ℓ) ((t + 1) * 2 ^ ℓ)).filter (fun p => p.Prime ∧ (s (p % 2 ^ ℓ) : ℤ) = k t) := by
      ext p; simp only [mem_filter]; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by omega⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by omega⟩
    rw [← hflt, Finset.sum_filter]
    apply sum_congr rfl; intro p _; split_ifs <;> ring
  · rw [intervalIntegral.integral_mul_const, int_cos_pow_ee hℓ1 (k t)]

/-! ## Part 3: Pointwise bounds on `Δ_c(β)` (Parts (a) and (c)) -/

/-- `dnorm β = |β|` for `|β| ≤ 1/2`. -/
private theorem dnorm_eq_abs {β : ℝ} (hβ : |β| ≤ 1 / 2) : dnorm β = |β| := by
  unfold dnorm
  rcases eq_or_lt_of_le (abs_le.1 hβ).2 with rfl | hlt
  · have hr : round (1 / 2 : ℝ) = 1 := by rw [round_eq]; norm_num
    rw [hr]; norm_num
  · have hge : -(1 / 2 : ℝ) ≤ β := (abs_le.1 hβ).1
    have hr : round β = 0 := by
      rw [round_eq]
      exact Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hr]; simp

/-- `36 ≤ log₂ L` for `L ≥ 10^11`. -/
private theorem logb2_ge_36 {L : ℕ} (hL : 10 ^ 11 ≤ L) : 36 ≤ Real.logb 2 (L : ℝ) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  rw [show (2 : ℝ) ^ (36 : ℝ) = (2 : ℝ) ^ (36 : ℕ) by norm_cast]
  have h2 : (2 : ℕ) ^ 36 ≤ 10 ^ 11 := by norm_num
  exact_mod_cast h2.trans hL

/-- `log₂ L ≤ 37 * (L / 10^11)^{1/4}` for `L ≥ 10^11`. -/
private theorem logb2_le_37_quartic {L : ℕ} (hL : 10 ^ 11 ≤ L) :
    Real.logb 2 (L : ℝ) ≤ 37 * Real.sqrt (Real.sqrt ((L : ℝ) / (10 : ℝ) ^ 11)) := by
  set y : ℝ := (L : ℝ) / (10 : ℝ) ^ 11
  have hy1 : 1 ≤ y := by rw [one_le_div (by positivity)]; exact_mod_cast hL
  set u : ℝ := Real.sqrt (Real.sqrt y)
  have hu1 : 1 ≤ u := Real.one_le_sqrt.2 (Real.one_le_sqrt.2 hy1)
  have hu4 : u ^ 4 = y := by
    have hsq : u ^ 2 = Real.sqrt y := Real.sq_sqrt (Real.sqrt_nonneg y)
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt y) ^ 2 := by rw [hsq]
      _ = y := Real.sq_sqrt (by linarith)
  have hL_eq : (L : ℝ) = (10 : ℝ) ^ 11 * u ^ 4 := by rw [hu4]; simp only [y]; field_simp
  have hlogL : Real.log (L : ℝ) = Real.log ((10 : ℝ) ^ 11) + 4 * Real.log u := by
    rw [hL_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow u 4]; ring
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h10 : Real.log ((10 : ℝ) ^ 11) ≤ 37 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    apply Real.log_le_log (by positivity)
    rw [show (2 : ℝ) ^ (37 : ℝ) = (2 : ℝ) ^ (37 : ℕ) by norm_cast]; norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  rw [Real.logb, div_le_iff₀ hlog2_pos, hlogL]
  nlinarith

private theorem logb2_sq_le_L {L : ℕ} (hL : 10 ^ 11 ≤ L) :
    600000 * (Real.logb 2 (L : ℝ)) ^ 2 ≤ (L : ℝ) / 20 := by
  have h1 := logb2_le_37_quartic hL
  set y : ℝ := (L : ℝ) / (10 : ℝ) ^ 11
  have hy1 : 1 ≤ y := by rw [one_le_div (by positivity)]; exact_mod_cast hL
  have hlog_nonneg : 0 ≤ Real.logb 2 (L : ℝ) := by linarith [logb2_ge_36 hL]
  have hsq : (Real.logb 2 (L : ℝ)) ^ 2 ≤ 37 ^ 2 * Real.sqrt y := by
    calc (Real.logb 2 (L : ℝ)) ^ 2
        ≤ (37 * Real.sqrt (Real.sqrt y)) ^ 2 := by nlinarith
      _ = 37 ^ 2 * (Real.sqrt (Real.sqrt y)) ^ 2 := by ring
      _ = 37 ^ 2 * Real.sqrt y := by rw [Real.sq_sqrt (Real.sqrt_nonneg y)]
  have hsy : Real.sqrt y ≤ y := by
    have : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
    nlinarith [Real.one_le_sqrt.2 hy1]
  have hL_eq : (L : ℝ) = (10 : ℝ) ^ 11 * y := by simp only [y]; field_simp
  nlinarith

/-- The cutoff `β₀(L) = 70 * √(log₂ L / L)`. -/
noncomputable def beta0 (L : ℕ) : ℝ := 70 * Real.sqrt (Real.logb 2 (L : ℝ) / (L : ℝ))

private theorem beta0_pos {L : ℕ} (hL : 10 ^ 11 ≤ L) : 0 < beta0 L := by
  unfold beta0
  have hge := logb2_ge_36 hL
  have hLpos : (0 : ℝ) < L := by positivity
  have : 0 < Real.logb 2 (L : ℝ) / (L : ℝ) := div_pos (by linarith) hLpos
  positivity

private theorem beta0_lt_1_div_20 {L : ℕ} (hL : 10 ^ 11 ≤ L) : beta0 L < 1 / 20 := by
  unfold beta0
  have hsq := logb2_sq_le_L hL
  have hge := logb2_ge_36 hL
  have hLpos : (0 : ℝ) < L := by positivity
  have hrat : Real.logb 2 (L : ℝ) / (L : ℝ) < 1 / 2000000 := by
    rw [div_lt_iff₀ hLpos]; nlinarith
  have hrt : Real.sqrt (Real.logb 2 (L : ℝ) / (L : ℝ)) < 1 / 1400 := by
    rw [show (1 / 1400 : ℝ) = Real.sqrt (1 / 1960000) by
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  linarith

/-- `2 * L^2 ≤ 2^(L/2)` for `L ≥ 10^11`. -/
private theorem two_L_sq_le_two_pow_half {L : ℕ} (hL : 10 ^ 11 ≤ L) :
    2 * (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((L : ℝ) / 2) := by
  have h1 := logb2_sq_le_L hL
  have hge := logb2_ge_36 hL
  have hlog : 1 + 2 * Real.logb 2 (L : ℝ) ≤ (L : ℝ) / 2 := by nlinarith
  have h2 : (2 : ℝ) ^ (1 + 2 * Real.logb 2 (L : ℝ)) ≤ (2 : ℝ) ^ ((L : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
  refine le_trans (le_of_eq ?_) h2
  rw [show 1 + 2 * Real.logb 2 (L : ℝ) = 1 + Real.logb 2 (L : ℝ) * 2 by ring,
    Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  norm_cast

/-- Part (a): for `β₀(L) ≤ |β| ≤ 1/2`, `Δ_c(β) ≤ 1003 * 2^L / L`. -/
theorem delta_large_beta {L ℓ : ℕ} (hL : 10 ^ 11 ≤ L)
    (hℓ1 : (19 : ℝ) / 30 * (L : ℝ) + 5 ≤ (ℓ : ℝ)) (hℓ2 : ℓ + 7 ≤ L)
    {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1) {β : ℝ} (hβ_lo : beta0 L ≤ |β|) (hβ_hi : |β| ≤ 1 / 2) :
    DeltaC L ℓ c β ≤ 1003 * (2 : ℝ) ^ L / (L : ℝ) := by
  unfold DeltaC
  have hLpos : (0 : ℝ) < L := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : 36 ≤ Real.logb 2 (L : ℝ) := logb2_ge_36 hL
  have hβsq : 4900 * Real.logb 2 (L : ℝ) / (L : ℝ) ≤ β ^ 2 := by
    have h0 : 0 ≤ beta0 L := (beta0_pos hL).le
    have hsq := mul_self_le_mul_self h0 hβ_lo
    have habs : |β| * |β| = β ^ 2 := by rw [← sq, sq_abs]
    rw [habs] at hsq
    unfold beta0 at hsq
    have hr : (70 * Real.sqrt (Real.logb 2 (L : ℝ) / (L : ℝ))) *
        (70 * Real.sqrt (Real.logb 2 (L : ℝ) / (L : ℝ))) = 4900 * (Real.logb 2 (L : ℝ) / (L : ℝ)) := by
      have : Real.sqrt (Real.logb 2 (L : ℝ) / (L : ℝ)) * Real.sqrt (Real.logb 2 (L : ℝ) / (L : ℝ)) =
          Real.logb 2 (L : ℝ) / (L : ℝ) := Real.mul_self_sqrt (by positivity)
      linarith
    linarith [show 4900 * (Real.logb 2 (L : ℝ) / (L : ℝ)) = 4900 * Real.logb 2 (L : ℝ) / (L : ℝ) by ring]
  -- Bound 1: `‖Psi L ℓ c β‖ ≤ 1001 * 2^L / L`
  have hPsi : ‖Psi L ℓ c β‖ ≤ 1001 * (2 : ℝ) ^ L / (L : ℝ) := by
    have hA := D5E34.thm_e34_A hc β 0 (L := L) (ℓ := ℓ) (by omega) hℓ1 (by omega)
    have herr := prime_power_err_le (L := L) (by omega)
      (fun n => c (n / 2 ^ ℓ) * ee (β * (s (n % 2 ^ ℓ) : ℝ)))
      (fun n => by rw [norm_mul, norm_ee, mul_one]; exact hc _)
    have htri : ‖Psi L ℓ c β‖ ≤
        ‖∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L),
          (ArithmeticFunction.vonMangoldt n : ℂ) * c (n / 2 ^ ℓ) * ee (β * (s (n % 2 ^ ℓ) : ℝ) + 0 * n)‖ +
        2 * (L : ℝ) * (2 : ℝ) ^ ((L : ℝ) / 2) := by
      have heq1 : ∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L),
            (ArithmeticFunction.vonMangoldt n : ℂ) * (c (n / 2 ^ ℓ) * ee (β * (s (n % 2 ^ ℓ) : ℝ))) =
          ∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L),
            (ArithmeticFunction.vonMangoldt n : ℂ) * c (n / 2 ^ ℓ) * ee (β * (s (n % 2 ^ ℓ) : ℝ) + 0 * n) :=
        sum_congr rfl fun n _ => by simp only [zero_mul, add_zero]; ring
      have heq2 : ∑ p ∈ (Ioc (2 ^ (L - 1)) (2 ^ L)).filter Nat.Prime,
            (Real.log (p : ℝ) : ℂ) * (c (p / 2 ^ ℓ) * ee (β * (s (p % 2 ^ ℓ) : ℝ))) =
          Psi L ℓ c β := by unfold Psi; exact sum_congr rfl fun p _ => by ring
      rw [heq1, heq2] at herr
      have := norm_sub_le (∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L),
          (ArithmeticFunction.vonMangoldt n : ℂ) * c (n / 2 ^ ℓ) * ee (β * (s (n % 2 ^ ℓ) : ℝ) + 0 * n))
        (∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L),
          (ArithmeticFunction.vonMangoldt n : ℂ) * c (n / 2 ^ ℓ) * ee (β * (s (n % 2 ^ ℓ) : ℝ) + 0 * n) -
          Psi L ℓ c β)
      simp only [sub_sub_cancel] at this; linarith
    have hgam : 5 * Real.logb 2 (L : ℝ) ≤ gammaBeta β (2 * ((L / 60 : ℕ) : ℝ)) / 20 := by
      unfold gammaBeta
      rw [dnorm_eq_abs hβ_hi, sq_abs]
      have hfl : (⌊(2 * ((L / 60 : ℕ) : ℝ)) / 2⌋₊ : ℝ) = ((L / 60 : ℕ) : ℝ) := by
        rw [show (2 * ((L / 60 : ℕ) : ℝ)) / 2 = ((L / 60 : ℕ) : ℝ) by ring, Nat.floor_natCast]
      rw [hfl]
      have hdiv : (L : ℝ) / 61 ≤ ((L / 60 : ℕ) : ℝ) := by
        have h1 : L ≤ 60 * (L / 60) + 59 := by omega
        have h2 : (L : ℝ) ≤ 60 * ((L / 60 : ℕ) : ℝ) + 59 := by exact_mod_cast h1
        have h3 : (10 : ℝ) ^ 11 ≤ (L : ℝ) := by exact_mod_cast hL
        linarith
      have hpi : 3.14 < Real.pi := Real.pi_gt_d2
      have hlog2 : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
      have hc1 : (0.07 : ℝ) ≤ Real.pi ^ 2 / (200 * Real.log 2) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hprod : 4900 * Real.logb 2 (L : ℝ) / 61 ≤ β ^ 2 * ((L / 60 : ℕ) : ℝ) := by
        have h1 := mul_le_mul hβsq hdiv (by positivity) (sq_nonneg β)
        have h2 : (4900 * Real.logb 2 (L : ℝ) / (L : ℝ)) * ((L : ℝ) / 61) = 4900 * Real.logb 2 (L : ℝ) / 61 := by
          field_simp
        linarith
      have hrew : Real.pi ^ 2 / (10 * Real.log 2) * β ^ 2 * ((L / 60 : ℕ) : ℝ) / 20 =
          (Real.pi ^ 2 / (200 * Real.log 2)) * (β ^ 2 * ((L / 60 : ℕ) : ℝ)) := by ring
      rw [hrew]
      have h3 : 0.07 * (4900 * Real.logb 2 (L : ℝ) / 61) ≤
          (Real.pi ^ 2 / (200 * Real.log 2)) * (β ^ 2 * ((L / 60 : ℕ) : ℝ)) :=
        mul_le_mul hc1 hprod (by positivity) (by positivity)
      linarith
    have h2pow : (2 : ℝ) ^ ((L : ℝ) - gammaBeta β (2 * ((L / 60 : ℕ) : ℝ)) / 20) ≤ (2 : ℝ) ^ L / (L : ℝ) ^ 5 := by
      have h1 : (2 : ℝ) ^ ((L : ℝ) - gammaBeta β (2 * ((L / 60 : ℕ) : ℝ)) / 20) ≤
          (2 : ℝ) ^ ((L : ℝ) - 5 * Real.logb 2 (L : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      refine h1.trans (le_of_eq ?_)
      rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, mul_comm (5 : ℝ), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hLpos]
      norm_cast
    have hterm1 : 1000 * (L : ℝ) ^ 4 * (2 : ℝ) ^ ((L : ℝ) - gammaBeta β (2 * ((L / 60 : ℕ) : ℝ)) / 20) ≤
        1000 * (2 : ℝ) ^ L / (L : ℝ) := by
      calc _ ≤ 1000 * (L : ℝ) ^ 4 * ((2 : ℝ) ^ L / (L : ℝ) ^ 5) :=
            mul_le_mul_of_nonneg_left h2pow (by positivity)
        _ = 1000 * (2 : ℝ) ^ L / (L : ℝ) := by field_simp
    have hterm2 : 2 * (L : ℝ) * (2 : ℝ) ^ ((L : ℝ) / 2) ≤ (2 : ℝ) ^ L / (L : ℝ) := by
      rw [le_div_iff₀ hLpos]
      have h2eq : (2 : ℝ) ^ L = (2 : ℝ) ^ ((L : ℝ) / 2) * (2 : ℝ) ^ ((L : ℝ) / 2) := by
        rw [← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast]
      rw [h2eq]
      have hle := two_L_sq_le_two_pow_half hL
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) / 2) by positivity]
    linarith [show 1000 * (2 : ℝ) ^ L / (L : ℝ) + (2 : ℝ) ^ L / (L : ℝ) = 1001 * (2 : ℝ) ^ L / (L : ℝ) by ring]
  -- Bound 2: `|cos(πβ)|^(ℓ-1) * ‖Theta L ℓ c‖ ≤ 2 * 2^L / L`
  have hCos : ‖ee (β * (((ℓ : ℝ) + 1) / 2)) * (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) * Theta L ℓ c‖ ≤
      2 * (2 : ℝ) ^ L / (L : ℝ) := by
    rw [norm_mul, norm_mul, norm_ee, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hTh : ‖Theta L ℓ c‖ ≤ 1.04 * (2 : ℝ) ^ L := by
      unfold Theta Psi
      refine (norm_sum_le _ _).trans ((sum_le_sum fun p _ => ?_).trans (theta_BL_le (by omega)))
      rw [norm_mul, norm_mul, zero_mul, norm_ee, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_natCast_nonneg p)]
      exact mul_le_of_le_one_right (Real.log_natCast_nonneg p) (hc _)
    have hcos_le : |Real.cos (Real.pi * β)| ^ (ℓ - 1) ≤ 1 / (L : ℝ) := by
      have h1 := D5FromUstarProof.abs_cos_pi_le β
      rw [dnorm_eq_abs hβ_hi, sq_abs] at h1
      have hpow : |Real.cos (Real.pi * β)| ^ (ℓ - 1) ≤
          Real.exp (-((ℓ - 1 : ℕ) : ℝ) * (Real.pi ^ 2 * β ^ 2 / 2)) := by
        calc |Real.cos (Real.pi * β)| ^ (ℓ - 1)
            ≤ (Real.exp (-(Real.pi ^ 2 * β ^ 2 / 2))) ^ (ℓ - 1) := pow_le_pow_left₀ (abs_nonneg _) h1 _
          _ = Real.exp (((ℓ - 1 : ℕ) : ℝ) * -(Real.pi ^ 2 * β ^ 2 / 2)) := by rw [← Real.exp_natCast_mul]
          _ = _ := by ring_nf
      refine hpow.trans ?_
      rw [show (1 : ℝ) / (L : ℝ) = Real.exp (-Real.log (L : ℝ)) by
        rw [Real.exp_neg, Real.exp_log hLpos, one_div]]
      apply Real.exp_le_exp.2
      have hℓ1_nat : 1 ≤ ℓ := by
        have : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
        exact_mod_cast this
      have hℓ_sub : (0.6 : ℝ) * (L : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hℓ1_nat]; push_cast; linarith
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hlog_eq : Real.log (L : ℝ) ≤ Real.logb 2 (L : ℝ) := by
        rw [Real.logb, le_div_iff₀ hlog2_pos]
        have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ L by exact_mod_cast (by omega : 1 ≤ L))]
      have hprod : (0.6 * (L : ℝ)) * (9 * (4900 * Real.logb 2 (L : ℝ) / (L : ℝ)) / 2) ≤
          ((ℓ - 1 : ℕ) : ℝ) * (Real.pi ^ 2 * β ^ 2 / 2) := by
        apply mul_le_mul hℓ_sub _ (by positivity) (by positivity)
        have : 9 * (4900 * Real.logb 2 (L : ℝ) / (L : ℝ)) ≤ Real.pi ^ 2 * β ^ 2 :=
          mul_le_mul (by nlinarith) hβsq (by positivity) (by positivity)
        linarith
      have hsimp : (0.6 * (L : ℝ)) * (9 * (4900 * Real.logb 2 (L : ℝ) / (L : ℝ)) / 2) =
          13230 * Real.logb 2 (L : ℝ) := by field_simp; ring
      linarith
    calc |Real.cos (Real.pi * β)| ^ (ℓ - 1) * ‖Theta L ℓ c‖
        ≤ (1 / (L : ℝ)) * (1.04 * (2 : ℝ) ^ L) := mul_le_mul hcos_le hTh (norm_nonneg _) (by positivity)
      _ ≤ 2 * (2 : ℝ) ^ L / (L : ℝ) := by
          have : 0 ≤ (2 : ℝ) ^ L / (L : ℝ) := by positivity
          linarith [show (1 / (L : ℝ)) * (1.04 * (2 : ℝ) ^ L) = 1.04 * ((2 : ℝ) ^ L / (L : ℝ)) by ring,
            show 2 * (2 : ℝ) ^ L / (L : ℝ) = 2 * ((2 : ℝ) ^ L / (L : ℝ)) by ring]
  have hsub := norm_sub_le (Psi L ℓ c β)
    (ee (β * (((ℓ : ℝ) + 1) / 2)) * (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) * Theta L ℓ c)
  linarith [show 1001 * (2 : ℝ) ^ L / (L : ℝ) + 2 * (2 : ℝ) ^ L / (L : ℝ) = 1003 * (2 : ℝ) ^ L / (L : ℝ) by ring]

/-- `lamL L ≤ log₂ L + 2` for `L ≥ 2`. -/
private theorem lamL_le_logb2 {L : ℕ} (hL : 2 ≤ L) :
    (lamL L : ℝ) ≤ Real.logb 2 (L : ℝ) + 2 := by
  unfold lamL
  by_cases h0 : Nat.clog 2 (L + 1) ≤ 2
  · have hnn : 0 ≤ Real.logb 2 (L : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ L))
    have : (Nat.clog 2 (L + 1) : ℝ) ≤ 2 := by exact_mod_cast h0
    linarith
  · push Not at h0
    have hlt : 2 ^ (Nat.clog 2 (L + 1) - 1) < L + 1 := by
      by_contra h; push Not at h
      have hle' := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2 h
      omega
    have hle : 2 ^ (Nat.clog 2 (L + 1) - 1) ≤ L := by omega
    have hleR : (2 : ℝ) ^ ((Nat.clog 2 (L + 1) - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hle
    have hlb : ((Nat.clog 2 (L + 1) - 1 : ℕ) : ℝ) ≤ Real.logb 2 (L : ℝ) :=
      (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).2 hleR
    rw [Nat.cast_sub (by omega)] at hlb; push_cast at hlb; linarith

/-- `1 - x^m ≤ m * (1 - x)` for `0 ≤ x ≤ 1`. -/
private theorem one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, 1 - x ^ m ≤ (m : ℝ) * (1 - x)
  | 0 => by simp
  | m + 1 => by
    have ih := one_sub_pow_le hx0 hx1 m
    have hpow : x ^ m ≤ 1 := pow_le_one₀ hx0 hx1
    rw [pow_succ]; push_cast; nlinarith

/-- `s(p % 2^ℓ) = (ℓ + 1)/2 + Zs D p + Zs (Ico 1 ℓ \ D) p` for odd `p` and `D ⊆ Ico 1 ℓ`. -/
private theorem s_mod_eq_Zs {ℓ p : ℕ} (hℓ : 1 ≤ ℓ) (hodd : Odd p) {D : Finset ℕ} (hD : D ⊆ Ico 1 ℓ) :
    (s (p % 2 ^ ℓ) : ℝ) = ((ℓ : ℝ) + 1) / 2 + Zs D p + Zs (Ico 1 ℓ \ D) p := by
  have hs : s (p % 2 ^ ℓ) = ∑ j ∈ range ℓ, bit p j := by
    have h1 := s_eq_sum_bit (Nat.mod_lt p (by positivity : 0 < 2 ^ ℓ))
    rw [h1]; exact sum_congr rfl fun j hj => bit_mod_two_pow (mem_range.1 hj)
  have hsplit_r : range ℓ = insert 0 (Ico 1 ℓ) := by
    ext j; simp only [mem_range, mem_insert, mem_Ico]; omega
  have h0_not : (0 : ℕ) ∉ Ico 1 ℓ := by simp
  have hbit0 : bit p 0 = 1 := by
    unfold bit; rw [pow_zero, Nat.div_one]; exact Nat.odd_iff.1 hodd
  have hsum_all : (s (p % 2 ^ ℓ) : ℝ) = 1 + ∑ j ∈ Ico 1 ℓ, (bit p j : ℝ) := by
    rw [hs, hsplit_r, sum_insert h0_not, hbit0]; push_cast; rfl
  have hpart : ∑ j ∈ Ico 1 ℓ, (bit p j : ℝ) =
      ∑ j ∈ D, (bit p j : ℝ) + ∑ j ∈ Ico 1 ℓ \ D, (bit p j : ℝ) :=
    (Finset.sum_sdiff hD).symm.trans (add_comm _ _)
  have hZs_id : ∀ S : Finset ℕ, ∑ j ∈ S, (bit p j : ℝ) = Zs S p + (S.card : ℝ) / 2 := by
    intro S; unfold Zs; rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  have hcard : (D.card : ℝ) + ((Ico 1 ℓ \ D).card : ℝ) = (ℓ : ℝ) - 1 := by
    have h1 : D.card + (Ico 1 ℓ \ D).card = (Ico 1 ℓ).card := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card hD]
    rw [Nat.card_Ico] at h1
    have h2 : ((D.card + (Ico 1 ℓ \ D).card : ℕ) : ℝ) = ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_add, Nat.cast_sub hℓ, Nat.cast_one] at h2; exact h2
  rw [hsum_all, hpart, hZs_id D, hZs_id (Ico 1 ℓ \ D)]; linarith

set_option maxHeartbeats 1600000 in
/-- Part (c): for `|β| ≤ β₀(L)`, `Δ_c(β)` is bounded by the boundary-digit error plus `6 * 2^L / L`. -/
theorem delta_small_beta {L ℓ : ℕ} (hL : 10 ^ 11 ≤ L)
    (hℓ1 : (19 : ℝ) / 30 * (L : ℝ) + 5 ≤ (ℓ : ℝ)) (hℓ2 : ℓ + 7 ≤ L)
    {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1) {β : ℝ} (hβ : |β| ≤ beta0 L) :
    DeltaC L ℓ c β ≤
      (Real.pi * (1801000 * (Real.logb 2 (L : ℝ)) ^ 2) * |β| +
        (1801000 * (Real.logb 2 (L : ℝ)) ^ 2) * (Real.pi * β) ^ 2 / 2) * (1.04 * (2 : ℝ) ^ L) +
      6 * (2 : ℝ) ^ L / (L : ℝ) := by
  have hLpos : (0 : ℝ) < L := by positivity
  have hlog_ge : 36 ≤ Real.logb 2 (L : ℝ) := logb2_ge_36 hL
  have hsqL : 600000 * (Real.logb 2 (L : ℝ)) ^ 2 ≤ (L : ℝ) / 20 := logb2_sq_le_L hL
  have hβ0_pos : 0 < beta0 L := beta0_pos hL
  have hβ0_lt : beta0 L < 1 / 20 := beta0_lt_1_div_20 hL
  set w : ℕ := ⌊600000 * (Real.logb 2 (L : ℝ)) ^ 2⌋₊ with hw_def
  have hw_le : (w : ℝ) ≤ 600000 * (Real.logb 2 (L : ℝ)) ^ 2 := Nat.floor_le (by positivity)
  have hw_ge : 600000 * (Real.logb 2 (L : ℝ)) ^ 2 - 1 ≤ (w : ℝ) := by
    have := Nat.lt_floor_add_one (600000 * (Real.logb 2 (L : ℝ)) ^ 2); linarith
  have hw2 : 2 ≤ w := by
    have : (2 : ℝ) ≤ (w : ℝ) := by nlinarith
    exact_mod_cast this
  have hwL : (w : ℝ) ≤ (L : ℝ) / 20 := hw_le.trans hsqL
  have hlam : (lamL L : ℝ) ≤ Real.logb 2 (L : ℝ) + 2 := lamL_le_logb2 (by omega)
  have hℓ_ge_half : (L : ℝ) / 2 + 2 + 2 * (w : ℝ) ≤ (ℓ : ℝ) := by linarith
  set D : Finset ℕ := Icc (w - 1) (ℓ - 3 - 2 * w - lamL L) with hD_def
  set R : Finset ℕ := Ico 1 ℓ \ D with hR_def
  have hD_sub : D ⊆ Ico 1 ℓ := by
    intro j hj; simp only [D, mem_Icc, mem_Ico] at hj ⊢; omega
  have hD_nonempty_bounds : w - 1 ≤ ℓ - 3 - 2 * w - lamL L := by
    have h1 : 3 * (w : ℝ) + (lamL L : ℝ) + 5 ≤ (ℓ : ℝ) := by nlinarith
    have h2 : 3 * w + lamL L + 5 ≤ ℓ := by exact_mod_cast h1
    omega
  have hR_card : (R.card : ℝ) ≤ 1801000 * (Real.logb 2 (L : ℝ)) ^ 2 := by
    have h1 : R.card + D.card = (Ico 1 ℓ).card := Finset.card_sdiff_add_card_eq_card hD_sub
    have hD_card : D.card = (ℓ - 3 - 2 * w - lamL L) + 1 - (w - 1) := by simp [D]
    have hR_eq : R.card = 3 * w + lamL L := by
      rw [Nat.card_Ico] at h1; omega
    rw [hR_eq]; push_cast; nlinarith
  set P : Finset ℕ := (Ioc (2 ^ (L - 1)) (2 ^ L)).filter Nat.Prime with hP_def
  set wp : ℕ → ℂ := fun p => (Real.log (p : ℝ) : ℂ) * c (p / 2 ^ ℓ) with hwp_def
  set u : ℕ → ℝ := fun p => Real.log (p : ℝ) with hu_def
  have hP_odd : ∀ p ∈ P, Odd p := by
    intro p hp
    have hp' := mem_filter.1 hp
    have h2lt : 2 < p := by
      have : 2 ≤ 2 ^ (L - 1) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ L - 1))
      exact lt_of_le_of_lt this (mem_Ioc.1 hp'.1).1
    exact hp'.2.odd_of_ne_two (by omega)
  have hwu : ∀ p ∈ P, ‖wp p‖ ≤ u p := fun p _ => by
    simp only [wp, u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg p)]
    exact mul_le_of_le_one_right (Real.log_natCast_nonneg p) (hc _)
  have hu_sum : ∑ p ∈ P, u p ≤ 1.04 * (2 : ℝ) ^ L := theta_BL_le (by omega)
  have hwp_sum : ‖∑ p ∈ P, wp p‖ ≤ 1.04 * (2 : ℝ) ^ L :=
    (norm_sum_le _ _).trans ((sum_le_sum hwu).trans hu_sum)
  -- Factor out `ee (β * ((ℓ + 1) / 2))` of norm 1
  have hfactor : DeltaC L ℓ c β =
      ‖∑ p ∈ P, wp p * ee (β * (Zs D p + Zs R p)) -
        (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) * ∑ p ∈ P, wp p‖ := by
    unfold DeltaC
    have h1 : Psi L ℓ c β - ee (β * (((ℓ : ℝ) + 1) / 2)) * (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) * Theta L ℓ c =
        ee (β * (((ℓ : ℝ) + 1) / 2)) *
          (∑ p ∈ P, wp p * ee (β * (Zs D p + Zs R p)) -
            (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) * ∑ p ∈ P, wp p) := by
      rw [mul_sub, mul_sum]
      congr 1
      · unfold Psi; apply sum_congr rfl; intro p hp
        have hs := s_mod_eq_Zs (by omega : 1 ≤ ℓ) (hP_odd p hp) hD_sub
        rw [hs, mul_add, mul_add, ee_add, ee_add, mul_add, ee_add]
        simp only [wp]; ring
      · unfold Theta; unfold Psi
        have hth : ∑ p ∈ P, (Real.log (p : ℝ) : ℂ) * c (p / 2 ^ ℓ) * ee (0 * (s (p % 2 ^ ℓ) : ℝ)) =
            ∑ p ∈ P, wp p := sum_congr rfl fun p _ => by simp [wp, ee_zero]
        rw [hth]; ring
    rw [h1, norm_mul, norm_ee, one_mul]
  rw [hfactor]
  -- Split into 3 pieces
  have hsplit3 : ∑ p ∈ P, wp p * ee (β * (Zs D p + Zs R p)) -
        (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) * ∑ p ∈ P, wp p =
      (∑ p ∈ P, wp p * (ee (β * (Zs D p + Zs R p)) - ee (β * Zs D p))) +
      (∑ p ∈ P, wp p * ee (β * Zs D p) - (Real.cos (Real.pi * β) : ℂ) ^ D.card * ∑ p ∈ P, wp p) +
      (((Real.cos (Real.pi * β) : ℂ) ^ D.card - (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1)) * ∑ p ∈ P, wp p) := by
    have hsum_add : ∑ p ∈ P, wp p * (ee (β * (Zs D p + Zs R p)) - ee (β * Zs D p)) +
        ∑ p ∈ P, wp p * ee (β * Zs D p) = ∑ p ∈ P, wp p * ee (β * (Zs D p + Zs R p)) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun p _ => by ring
    linear_combination -hsum_add
  -- Piece 1: boundary digits in `ee`
  have hP1 : ‖∑ p ∈ P, wp p * (ee (β * (Zs D p + Zs R p)) - ee (β * Zs D p))‖ ≤
      Real.pi * (1801000 * (Real.logb 2 (L : ℝ)) ^ 2) * |β| * (1.04 * (2 : ℝ) ^ L) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ P, ‖wp p * (ee (β * (Zs D p + Zs R p)) - ee (β * Zs D p))‖
        ≤ ∑ p ∈ P, u p * (Real.pi * (R.card : ℝ) * |β|) := by
          apply sum_le_sum; intro p hp
          have he : ee (β * (Zs D p + Zs R p)) - ee (β * Zs D p) =
              ee (β * Zs D p) * (ee (β * Zs R p) - 1) := by
            rw [mul_add, ee_add]; ring
          rw [he, ← mul_assoc, norm_mul, norm_mul, norm_ee, mul_one, norm_ee_sub_one]
          have hsin : 2 * |Real.sin (Real.pi * (β * Zs R p))| ≤ Real.pi * (R.card : ℝ) * |β| := by
            have h1 := Real.abs_sin_le_abs (x := Real.pi * (β * Zs R p))
            have hZR : |Zs R p| ≤ (R.card : ℝ) / 2 := by
              unfold Zs
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              calc ∑ j ∈ R, |(bit p j : ℝ) - 1 / 2|
                  ≤ ∑ _j ∈ R, (1 / 2 : ℝ) := sum_le_sum fun j _ => by
                    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (bit_le_one p j) with h | h <;> rw [h] <;> norm_num
                _ = (R.card : ℝ) / 2 := by rw [sum_const, nsmul_eq_mul]; ring
            have habs : |Real.pi * (β * Zs R p)| = Real.pi * |β| * |Zs R p| := by
              rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]; ring
            calc 2 * |Real.sin (Real.pi * (β * Zs R p))|
                ≤ 2 * |Real.pi * (β * Zs R p)| := by linarith
              _ = 2 * (Real.pi * |β| * |Zs R p|) := by rw [habs]
              _ ≤ 2 * (Real.pi * |β| * ((R.card : ℝ) / 2)) := by gcongr
              _ = Real.pi * (R.card : ℝ) * |β| := by ring
          exact mul_le_mul (hwu p hp) hsin (by positivity) (by linarith [norm_nonneg (wp p), hwu p hp])
      _ = Real.pi * (R.card : ℝ) * |β| * ∑ p ∈ P, u p := by rw [← sum_mul]; ring
      _ ≤ Real.pi * (1801000 * (Real.logb 2 (L : ℝ)) ^ 2) * |β| * (1.04 * (2 : ℝ) ^ L) := by
          have h1 : Real.pi * (R.card : ℝ) * |β| ≤ Real.pi * (1801000 * (Real.logb 2 (L : ℝ)) ^ 2) * |β| := by
            gcongr
          exact mul_le_mul h1 hu_sum (sum_nonneg fun p hp => by linarith [norm_nonneg (wp p), hwu p hp]) (by positivity)
  -- Piece 3: boundary digits in `cos`
  have hP3 : ‖((Real.cos (Real.pi * β) : ℂ) ^ D.card - (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1)) * ∑ p ∈ P, wp p‖ ≤
      (1801000 * (Real.logb 2 (L : ℝ)) ^ 2) * (Real.pi * β) ^ 2 / 2 * (1.04 * (2 : ℝ) ^ L) := by
    rw [norm_mul]
    have hcos0 : 0 ≤ Real.cos (Real.pi * β) := Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [(abs_le.1 (hβ.trans hβ0_lt.le)).1, Real.pi_pos],
       by nlinarith [(abs_le.1 (hβ.trans hβ0_lt.le)).2, Real.pi_pos]⟩
    have hcos1 : Real.cos (Real.pi * β) ≤ 1 := Real.cos_le_one _
    have hsub_eq : ℓ - 1 = D.card + R.card := by
      have h1 : R.card + D.card = (Ico 1 ℓ).card := Finset.card_sdiff_add_card_eq_card hD_sub
      rw [Nat.card_Ico] at h1; omega
    have hdiff : ‖(Real.cos (Real.pi * β) : ℂ) ^ D.card - (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1)‖ ≤
        (R.card : ℝ) * (Real.pi * β) ^ 2 / 2 := by
      rw [show (Real.cos (Real.pi * β) : ℂ) ^ D.card - (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) =
        ((Real.cos (Real.pi * β) ^ D.card - Real.cos (Real.pi * β) ^ (ℓ - 1) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, hsub_eq, pow_add]
      have hnn : 0 ≤ Real.cos (Real.pi * β) ^ D.card - Real.cos (Real.pi * β) ^ D.card * Real.cos (Real.pi * β) ^ R.card := by
        have : Real.cos (Real.pi * β) ^ R.card ≤ 1 := pow_le_one₀ hcos0 hcos1
        nlinarith [pow_nonneg hcos0 D.card]
      rw [abs_of_nonneg hnn]
      have h1 : Real.cos (Real.pi * β) ^ D.card - Real.cos (Real.pi * β) ^ D.card * Real.cos (Real.pi * β) ^ R.card =
          Real.cos (Real.pi * β) ^ D.card * (1 - Real.cos (Real.pi * β) ^ R.card) := by ring
      rw [h1]
      have h2 := one_sub_pow_le hcos0 hcos1 R.card
      have h3 : 1 - Real.cos (Real.pi * β) ≤ (Real.pi * β) ^ 2 / 2 := by
        linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi * β)]
      have h4 : 1 - Real.cos (Real.pi * β) ^ R.card ≤ (R.card : ℝ) * ((Real.pi * β) ^ 2 / 2) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
      have h5 : Real.cos (Real.pi * β) ^ D.card ≤ 1 := pow_le_one₀ hcos0 hcos1
      calc _ ≤ 1 * ((R.card : ℝ) * ((Real.pi * β) ^ 2 / 2)) :=
            mul_le_mul h5 h4 (by linarith [pow_le_one₀ hcos0 hcos1 (n := R.card)]) zero_le_one
        _ = (R.card : ℝ) * (Real.pi * β) ^ 2 / 2 := by ring
    exact mul_le_mul (hdiff.trans (by gcongr)) hwp_sum (norm_nonneg _) (by positivity)
  -- Piece 2: `moment_method` on `D`
  have hP2 : ‖∑ p ∈ P, wp p * ee (β * Zs D p) - (Real.cos (Real.pi * β) : ℂ) ^ D.card * ∑ p ∈ P, wp p‖ ≤
      6 * (2 : ℝ) ^ L / (L : ℝ) := by
    set η : ℕ → ℝ := fun k => (ℓ : ℝ) ^ k * (60 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) with hη_def
    have hη_nn : ∀ k, 0 ≤ η k := fun k => by positivity
    have hη_mono : Monotone η := fun a b hab => by
      dsimp only [η]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ ℓ)) hab) (by positivity)
    have hwalsh : ∀ (c' : ℕ → ℂ), (∀ t, ‖c' t‖ ≤ 1) → ∀ J ⊆ D, J.Nonempty →
        ‖∑ p ∈ P, ((Real.log (p : ℝ) : ℂ) * c' (p / 2 ^ ℓ)) * (rJ J p : ℂ)‖ ≤ η J.card := by
      intro c' hc' J hJ hne
      have hW := D5E34L.walsh_correl hc' (L := L) (w := w) (ℓ := ℓ) (by omega) hw2 hwL hℓ_ge_half hℓ2 J hJ hne
      have herr := prime_power_err_le (L := L) (by omega)
        (fun n => c' (n / 2 ^ ℓ) * (rJ J n : ℂ))
        (fun n => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_rJ, mul_one]; exact hc' _)
      have heq1 : ∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L),
            (ArithmeticFunction.vonMangoldt n : ℂ) * (c' (n / 2 ^ ℓ) * (rJ J n : ℂ)) =
          ∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L),
            ((ArithmeticFunction.vonMangoldt n : ℂ) * c' (n / 2 ^ ℓ)) * (rJ J n : ℂ) :=
        sum_congr rfl fun n _ => by ring
      have heq2 : ∑ p ∈ P, (Real.log (p : ℝ) : ℂ) * (c' (p / 2 ^ ℓ) * (rJ J p : ℂ)) =
          ∑ p ∈ P, ((Real.log (p : ℝ) : ℂ) * c' (p / 2 ^ ℓ)) * (rJ J p : ℂ) :=
        sum_congr rfl fun p _ => by ring
      rw [heq1, heq2] at herr
      have htri : ‖∑ p ∈ P, ((Real.log (p : ℝ) : ℂ) * c' (p / 2 ^ ℓ)) * (rJ J p : ℂ)‖ ≤
          (ℓ : ℝ) ^ J.card * (30 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) +
          2 * (L : ℝ) * (2 : ℝ) ^ ((L : ℝ) / 2) := by
        have := norm_sub_le (∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L),
            ((ArithmeticFunction.vonMangoldt n : ℂ) * c' (n / 2 ^ ℓ)) * (rJ J n : ℂ))
          (∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L),
            ((ArithmeticFunction.vonMangoldt n : ℂ) * c' (n / 2 ^ ℓ)) * (rJ J n : ℂ) -
            ∑ p ∈ P, ((Real.log (p : ℝ) : ℂ) * c' (p / 2 ^ ℓ)) * (rJ J p : ℂ))
        simp only [sub_sub_cancel] at this; linarith
      refine htri.trans ?_
      have hpp : 2 * (L : ℝ) * (2 : ℝ) ^ ((L : ℝ) / 2) ≤
          (ℓ : ℝ) ^ J.card * (30 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) := by
        have h1 : (2 : ℝ) ^ ((L : ℝ) / 2) ≤ (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hwL])
        have h2 : (1 : ℝ) ≤ (ℓ : ℝ) ^ J.card := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ ℓ))
        have h3 : 2 * (L : ℝ) ≤ 30 * (L : ℝ) ^ 3 := by
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
          have hLsq : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
          nlinarith
        calc 2 * (L : ℝ) * (2 : ℝ) ^ ((L : ℝ) / 2)
            ≤ 1 * (30 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) := by
              rw [one_mul]; exact mul_le_mul h3 h1 (by positivity) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
      dsimp only [η]; linarith
    set K' : ℕ := ⌊71000 * Real.logb 2 (L : ℝ)⌋₊ with hK'_def
    set K : ℕ := 2 * K' with hK_def
    set t : ℝ := 4 * Real.pi * beta0 L with ht_def
    have ht_pos : 0 < t := by positivity
    have hwu_all : ∀ n : ℕ, ‖wp n‖ ≤ u n := fun n => by
      simp only [wp, u, norm_mul, Complex.norm_real]
      have hln : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
      rw [Real.norm_of_nonneg hln]
      exact mul_le_of_le_one_right hln (hc _)
    have hmm := D5E34L.moment_method (lam0 := ℓ) (by omega) hD_sub P wp u hwu_all η hη_nn hη_mono K'
      (fun J hJ hne _ => hwalsh c hc J hJ hne)
      (fun J hJ hne _ => by
        have h1 := hwalsh (fun _ => 1) (fun _ => by simp) J hJ hne
        simpa only [mul_one] using h1)
      β ht_pos
    rw [← hK_def] at hmm
    refine hmm.trans ?_
    have h2piβ_le : 2 * Real.pi * |β| ≤ 1 := by
      have : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith [hβ, hβ0_lt]
    have hD_le_L : (D.card : ℝ) / 2 ≤ (L : ℝ) := by
      have h1 : D.card ≤ ℓ := (Finset.card_le_card hD_sub).trans (by rw [Nat.card_Ico]; omega)
      have : (D.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast h1.trans (by omega)
      linarith
    have hK_le : (K : ℝ) ≤ 142000 * Real.logb 2 (L : ℝ) := by
      have h1 : (K' : ℝ) ≤ 71000 * Real.logb 2 (L : ℝ) := Nat.floor_le (by positivity)
      rw [hK_def]; push_cast; linarith
    have hK_ge : 142000 * Real.logb 2 (L : ℝ) - 2 ≤ (K : ℝ) := by
      have h1 : 71000 * Real.logb 2 (L : ℝ) - 1 < (K' : ℝ) := by
        have := Nat.lt_floor_add_one (71000 * Real.logb 2 (L : ℝ)); linarith
      rw [hK_def]; push_cast; linarith
    have hwalsh_term : ∀ k ≤ K,
        (2 * Real.pi * |β|) ^ k / (k ! : ℝ) * (((D.card : ℝ) / 2) ^ k * η k) ≤
        (L : ℝ) ^ (2 * K) * (60 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) := by
      intro k hk
      have h1 : (2 * Real.pi * |β|) ^ k / (k ! : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact (pow_le_one₀ (by positivity) h2piβ_le).trans (by exact_mod_cast Nat.factorial_pos k)
      have h2 : ((D.card : ℝ) / 2) ^ k * (ℓ : ℝ) ^ k ≤ (L : ℝ) ^ (2 * K) := by
        calc ((D.card : ℝ) / 2) ^ k * (ℓ : ℝ) ^ k
            ≤ (L : ℝ) ^ k * (L : ℝ) ^ k :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hD_le_L k)
                (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : ℓ ≤ L)) k)
                (by positivity) (by positivity)
          _ = (L : ℝ) ^ (2 * k) := by rw [← pow_add, two_mul]
          _ ≤ (L : ℝ) ^ (2 * K) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ L)) (by omega)
      have hB_nn : 0 ≤ 60 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2) := by positivity
      dsimp only [η]
      calc (2 * Real.pi * |β|) ^ k / (k ! : ℝ) * (((D.card : ℝ) / 2) ^ k * ((ℓ : ℝ) ^ k * (60 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2))))
          ≤ 1 * (((D.card : ℝ) / 2) ^ k * ((ℓ : ℝ) ^ k * (60 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)))) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (((D.card : ℝ) / 2) ^ k * (ℓ : ℝ) ^ k) * (60 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) := by ring
        _ ≤ (L : ℝ) ^ (2 * K) * (60 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right h2 hB_nn
    have hWalsh_tot :
        ∑ k ∈ range K, (2 * Real.pi * |β|) ^ k / (k ! : ℝ) * (((D.card : ℝ) / 2) ^ k * η k) +
        (2 * Real.pi * |β|) ^ K / (K ! : ℝ) * (((D.card : ℝ) / 2) ^ K * η K) ≤
        (2 : ℝ) ^ L / (L : ℝ) := by
      have hsum := sum_le_sum fun k hk => hwalsh_term k (mem_range.1 hk).le
      rw [sum_const, card_range, nsmul_eq_mul] at hsum
      have hlast := hwalsh_term K le_rfl
      have htot : ((K : ℝ) + 1) * ((L : ℝ) ^ (2 * K) * (60 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2))) ≤
          (2 : ℝ) ^ L / (L : ℝ) := by
        have hK1 : ((K : ℝ) + 1) * (60 * (L : ℝ) ^ 3) * (L : ℝ) ≤ (L : ℝ) ^ 6 := by
          have hK_lt : (K : ℝ) + 1 ≤ (L : ℝ) / 60 := by nlinarith
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
          calc ((K : ℝ) + 1) * (60 * (L : ℝ) ^ 3) * (L : ℝ)
              ≤ ((L : ℝ) / 60) * (60 * (L : ℝ) ^ 3) * (L : ℝ) := by
                have : 0 ≤ (60 * (L : ℝ) ^ 3) * (L : ℝ) := by positivity
                nlinarith
            _ = (L : ℝ) ^ 5 := by ring
            _ ≤ (L : ℝ) ^ 6 := by
                have : 0 ≤ (L : ℝ) ^ 5 := by positivity
                rw [show (L : ℝ) ^ 6 = (L : ℝ) ^ 5 * (L : ℝ) by ring]; nlinarith
        rw [le_div_iff₀ hLpos]
        have hLpow : (L : ℝ) ^ (2 * K) * (L : ℝ) ^ 6 = (2 : ℝ) ^ (((2 * (K : ℝ) + 6) * Real.logb 2 (L : ℝ))) := by
          rw [← pow_add, ← Real.rpow_natCast, mul_comm (2 * (K : ℝ) + 6), Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hLpos]; push_cast; rfl
        have hexp : (2 * (K : ℝ) + 6) * Real.logb 2 (L : ℝ) ≤ (w : ℝ) / 2 := by nlinarith
        have hrpow : (2 : ℝ) ^ ((2 * (K : ℝ) + 6) * Real.logb 2 (L : ℝ)) * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2) ≤
            (2 : ℝ) ^ L := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast (2 : ℝ) L]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        calc ((K : ℝ) + 1) * ((L : ℝ) ^ (2 * K) * (60 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2))) * (L : ℝ)
            = (((K : ℝ) + 1) * (60 * (L : ℝ) ^ 3) * (L : ℝ)) * ((L : ℝ) ^ (2 * K) * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) := by ring
          _ ≤ (L : ℝ) ^ 6 * ((L : ℝ) ^ (2 * K) * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right hK1 (by positivity)
          _ = ((L : ℝ) ^ (2 * K) * (L : ℝ) ^ 6) * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2) := by ring
          _ ≤ (2 : ℝ) ^ L := by rw [hLpow]; exact hrpow
      linarith
    have hTail :
        (2 * Real.pi * |β|) ^ K / (K ! : ℝ) *
          ((∑ n ∈ P, u n + ‖∑ n ∈ P, wp n‖) * (2 * ((K ! : ℝ) / t ^ K) * Real.cosh (t / 2) ^ D.card)) ≤
        5 * (2 : ℝ) ^ L / (L : ℝ) := by
      have hKfac : (K ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero K)
      have htK : t ^ K ≠ 0 := pow_ne_zero K ht_pos.ne'
      set S_u := ∑ n ∈ P, u n + ‖∑ n ∈ P, wp n‖
      set C_ch := Real.cosh (t / 2) ^ D.card
      have hsimp : (2 * Real.pi * |β|) ^ K / (K ! : ℝ) * (S_u * (2 * ((K ! : ℝ) / t ^ K) * C_ch)) =
          2 * S_u * ((2 * Real.pi * |β| / t) ^ K * C_ch) := by
        rw [div_pow]; field_simp [hKfac, htK]
      rw [hsimp]
      have hrat : 2 * Real.pi * |β| / t ≤ 1 / 2 := by
        rw [ht_def, div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hβ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        linarith
      have hcosh : C_ch ≤ Real.exp ((L : ℝ) * t ^ 2 / 8) := by
        have hc1 := Real.cosh_le_exp_half_sq (t / 2)
        calc C_ch
            ≤ (Real.exp ((t / 2) ^ 2 / 2)) ^ D.card := pow_le_pow_left₀ (Real.cosh_pos _).le hc1 _
          _ = Real.exp ((D.card : ℝ) * ((t / 2) ^ 2 / 2)) := by rw [← Real.exp_natCast_mul]
          _ ≤ Real.exp ((L : ℝ) * t ^ 2 / 8) := by
              apply Real.exp_le_exp.2
              have h1 : (D.card : ℝ) ≤ (L : ℝ) := by
                have := (Finset.card_le_card hD_sub).trans (by rw [Nat.card_Ico]; omega : (Ico 1 ℓ).card ≤ L)
                exact_mod_cast this
              have h2 : (t / 2) ^ 2 / 2 = t ^ 2 / 8 := by ring
              rw [h2]; nlinarith [sq_nonneg t]
      have htsq : (L : ℝ) * t ^ 2 / 8 ≤ 97000 * Real.logb 2 (L : ℝ) := by
        have hβ0sq : beta0 L ^ 2 = 4900 * Real.logb 2 (L : ℝ) / (L : ℝ) := by
          unfold beta0
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
        have h1 : (L : ℝ) * t ^ 2 / 8 = 2 * Real.pi ^ 2 * (L : ℝ) * beta0 L ^ 2 := by rw [ht_def]; ring
        rw [h1, hβ0sq]
        have h2 : 2 * Real.pi ^ 2 * (L : ℝ) * (4900 * Real.logb 2 (L : ℝ) / (L : ℝ)) =
            9800 * Real.pi ^ 2 * Real.logb 2 (L : ℝ) := by
          have : (L : ℝ) ≠ 0 := hLpos.ne'
          field_simp; ring
        rw [h2]
        have hpi2 : Real.pi ^ 2 < 9.87 := by nlinarith [Real.pi_pos]
        nlinarith
      have hprod_le : (2 * Real.pi * |β| / t) ^ K * C_ch ≤ 1 / (L : ℝ) := by
        calc (2 * Real.pi * |β| / t) ^ K * C_ch
            ≤ (1 / 2 : ℝ) ^ K * Real.exp (97000 * Real.logb 2 (L : ℝ)) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hrat K) (hcosh.trans (Real.exp_le_exp.2 htsq))
                (by positivity) (by positivity)
          _ = Real.exp (97000 * Real.logb 2 (L : ℝ) - (K : ℝ) * Real.log 2) := by
              rw [one_div, inv_pow, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ K),
                Real.log_pow, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-Real.log (L : ℝ)) := by
              apply Real.exp_le_exp.2
              have hlog2_gt : 0.693 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
              have hlog_le : Real.log (L : ℝ) ≤ Real.logb 2 (L : ℝ) := by
                rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
                have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
                nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ L by exact_mod_cast (by omega : 1 ≤ L))]
              nlinarith
          _ = 1 / (L : ℝ) := by rw [Real.exp_neg, Real.exp_log hLpos, one_div]
      calc 2 * S_u * ((2 * Real.pi * |β| / t) ^ K * C_ch)
          ≤ 2 * (1.04 * (2 : ℝ) ^ L + 1.04 * (2 : ℝ) ^ L) * (1 / (L : ℝ)) :=
            mul_le_mul (by linarith) hprod_le (by positivity) (by positivity)
        _ ≤ 5 * (2 : ℝ) ^ L / (L : ℝ) := by
            have : 0 ≤ (2 : ℝ) ^ L / (L : ℝ) := by positivity
            linarith [show 2 * (1.04 * (2 : ℝ) ^ L + 1.04 * (2 : ℝ) ^ L) * (1 / (L : ℝ)) =
              4.16 * ((2 : ℝ) ^ L / (L : ℝ)) by ring,
              show 5 * (2 : ℝ) ^ L / (L : ℝ) = 5 * ((2 : ℝ) ^ L / (L : ℝ)) by ring]
    rw [mul_add]
    linarith [show (2 : ℝ) ^ L / (L : ℝ) + 5 * (2 : ℝ) ^ L / (L : ℝ) = 6 * (2 : ℝ) ^ L / (L : ℝ) by ring]
  rw [hsplit3]
  have h1 := norm_add_le
    ((∑ p ∈ P, wp p * (ee (β * (Zs D p + Zs R p)) - ee (β * Zs D p))) +
      (∑ p ∈ P, wp p * ee (β * Zs D p) - (Real.cos (Real.pi * β) : ℂ) ^ D.card * ∑ p ∈ P, wp p))
    (((Real.cos (Real.pi * β) : ℂ) ^ D.card - (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1)) * ∑ p ∈ P, wp p)
  have h2 := norm_add_le
    (∑ p ∈ P, wp p * (ee (β * (Zs D p + Zs R p)) - ee (β * Zs D p)))
    (∑ p ∈ P, wp p * ee (β * Zs D p) - (Real.cos (Real.pi * β) : ℂ) ^ D.card * ∑ p ∈ P, wp p)
  linarith

/-! ## Part 4: Main Theorem `thm:e34-L` and its exceptional-set corollary -/

/-- **Theorem `thm:e34-L` (D5 §14)**: unconditionally, for all `L ≥ 10^11`,
`(19/30) L + 5 ≤ ℓ ≤ L - 7`, `A = L - ℓ`, any `c : ℕ → ℂ` with `‖c t‖ ≤ 1`, and any `k : ℕ → ℤ`,
`‖∑_{t ∈ [2^{A-1}, 2^A)} c(t) (H_t(k(t)) - b_ℓ(k(t)) θ(I_t))‖ ≤ E_L · 2^L`
where `E_L = 3 · 10^11 (log₂ L)^3 / L`. -/
theorem thm_e34_L {L ℓ : ℕ} (hL : 10 ^ 11 ≤ L)
    (hℓ1 : (19 : ℝ) / 30 * (L : ℝ) + 5 ≤ (ℓ : ℝ)) (hℓ2 : ℓ + 7 ≤ L)
    {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1) (k : ℕ → ℤ) :
    let A := L - ℓ
    ‖∑ t ∈ Ico (2 ^ (A - 1)) (2 ^ A),
      c t * ((Ht ℓ t (k t) : ℂ) - (b_ell ℓ (k t) : ℂ) * (thetaI ℓ t : ℂ))‖ ≤
      EL L * (2 : ℝ) ^ L := by
  intro A
  set cβ : ℝ → ℕ → ℂ := fun β t => c t * ee (-(β * (k t : ℝ)))
  have hcβ : ∀ β t, ‖cβ β t‖ ≤ 1 := fun β t => by
    simp only [cβ, norm_mul, norm_ee, mul_one]; exact hc t
  have hℓ1_nat : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast this
  rw [target_eq_integral (by omega) hℓ1_nat (by omega) c k]
  set F : ℝ → ℂ := fun β =>
    Psi L ℓ (cβ β) β - ee (β * (((ℓ : ℝ) + 1) / 2)) * (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) * Theta L ℓ (cβ β)
  have hF_cont : Continuous F := by
    dsimp only [F, Theta, Psi, cβ]
    refine (continuous_finsetSum _ fun p _ => ?_).sub ?_
    · exact (continuous_const.mul (continuous_const.mul (UstarBlock.cont_ee.comp (continuous_id.mul continuous_const).neg))).mul
        (UstarBlock.cont_ee.comp (continuous_id.mul continuous_const))
    · refine ((UstarBlock.cont_ee.comp (continuous_id.mul continuous_const)).mul
        ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).pow _)).mul ?_
      exact continuous_finsetSum _ fun p _ =>
        (continuous_const.mul (continuous_const.mul (UstarBlock.cont_ee.comp (continuous_id.mul continuous_const).neg))).mul continuous_const
  set b0 := beta0 L
  have hb0_pos : 0 < b0 := beta0_pos hL
  have hb0_lt : b0 < 1 / 20 := beta0_lt_1_div_20 hL
  have hsplit : ∫ β in (-1 / 2 : ℝ)..(1 / 2), F β =
      (∫ β in (-1 / 2 : ℝ)..(-b0), F β) +
      (∫ β in (-b0)..b0, F β) +
      (∫ β in b0..(1 / 2 : ℝ), F β) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hF_cont.intervalIntegrable (-1 / 2) (-b0)) (hF_cont.intervalIntegrable (-b0) b0)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hF_cont.intervalIntegrable (-1 / 2) b0) (hF_cont.intervalIntegrable b0 (1 / 2))
    rw [← h1] at h2; exact h2.symm
  rw [hsplit]
  have hLpos : (0 : ℝ) < L := by positivity
  have hlog_ge : 36 ≤ Real.logb 2 (L : ℝ) := logb2_ge_36 hL
  have hleft : ‖∫ β in (-1 / 2 : ℝ)..(-b0), F β‖ ≤ 1003 * (2 : ℝ) ^ L / (L : ℝ) * (1 / 2 - b0) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1 / 2) (b := -b0)
      (C := 1003 * (2 : ℝ) ^ L / (L : ℝ)) (f := F) fun β hβ => by
        rw [Set.uIoc_of_le (by linarith)] at hβ
        exact delta_large_beta hL hℓ1 hℓ2 (hcβ β) (by rw [abs_of_neg (by linarith [hβ.2])]; linarith [hβ.2])
          (abs_le.2 ⟨by linarith [hβ.1], by linarith [hβ.2]⟩)
    rw [show |-b0 - -1 / 2| = 1 / 2 - b0 by rw [abs_of_nonneg (by linarith)]; ring] at h
    exact h
  have hright : ‖∫ β in b0..(1 / 2 : ℝ), F β‖ ≤ 1003 * (2 : ℝ) ^ L / (L : ℝ) * (1 / 2 - b0) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := b0) (b := 1 / 2)
      (C := 1003 * (2 : ℝ) ^ L / (L : ℝ)) (f := F) fun β hβ => by
        rw [Set.uIoc_of_le (by linarith)] at hβ
        exact delta_large_beta hL hℓ1 hℓ2 (hcβ β) (by rw [abs_of_pos (by linarith [hβ.1])]; linarith [hβ.1])
          (abs_le.2 ⟨by linarith [hβ.1], by linarith [hβ.2]⟩)
    rw [show |1 / 2 - b0| = 1 / 2 - b0 by rw [abs_of_nonneg (by linarith)]] at h
    exact h
  set M1 : ℝ := Real.pi * (1801000 * (Real.logb 2 (L : ℝ)) ^ 2) * (1.04 * (2 : ℝ) ^ L)
  set M2 : ℝ := (1801000 * (Real.logb 2 (L : ℝ)) ^ 2) * Real.pi ^ 2 / 2 * (1.04 * (2 : ℝ) ^ L)
  set M0 : ℝ := 6 * (2 : ℝ) ^ L / (L : ℝ)
  have hmid : ‖∫ β in (-b0)..b0, F β‖ ≤ M1 * b0 ^ 2 + M2 * (2 / 3 * b0 ^ 3) + M0 * (2 * b0) := by
    have hbound : ∀ β ∈ Set.Ioc (-b0) b0, ‖F β‖ ≤ M1 * |β| + M2 * β ^ 2 + M0 := by
      intro β hβ
      have h := delta_small_beta hL hℓ1 hℓ2 (hcβ β) (abs_le.2 ⟨by linarith [hβ.1], hβ.2⟩)
      unfold DeltaC at h
      calc ‖F β‖ ≤ _ := h
        _ = M1 * |β| + M2 * β ^ 2 + M0 := by simp only [M1, M2, M0]; ring
    have hg_cont : Continuous (fun β : ℝ => M1 * |β| + M2 * β ^ 2 + M0) :=
      ((continuous_const.mul continuous_abs).add (continuous_const.mul (continuous_pow 2))).add continuous_const
    have hle := intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Filter.Eventually.of_forall hbound) (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-b0) b0)
    refine hle.trans (le_of_eq ?_)
    have hint_abs : ∫ β in (-b0)..b0, |β| = b0 ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (continuous_abs.intervalIntegrable (μ := MeasureTheory.volume) (-b0) 0)
        (continuous_abs.intervalIntegrable (μ := MeasureTheory.volume) 0 b0)]
      have h1 : ∫ β in (-b0)..0, |β| = ∫ β in (-b0)..0, (-β) := by
        apply intervalIntegral.integral_congr; intro β hβ
        rw [Set.uIcc_of_le (by linarith)] at hβ; exact abs_of_nonpos hβ.2
      have h2 : ∫ β in (0 : ℝ)..b0, |β| = ∫ β in (0 : ℝ)..b0, β := by
        apply intervalIntegral.integral_congr; intro β hβ
        rw [Set.uIcc_of_le (by linarith)] at hβ; exact abs_of_nonneg hβ.1
      rw [h1, h2, intervalIntegral.integral_neg, integral_id, integral_id]; ring
    have hint_sq : ∫ β in (-b0)..b0, β ^ 2 = 2 / 3 * b0 ^ 3 := by
      rw [integral_pow]; ring
    have hint_c : ∫ _β in (-b0)..b0, M0 = M0 * (2 * b0) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hi1 : IntervalIntegrable (fun β : ℝ => M1 * |β|) MeasureTheory.volume (-b0) b0 :=
      (continuous_const.mul continuous_abs).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun β : ℝ => M2 * β ^ 2) MeasureTheory.volume (-b0) b0 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have hi0 : IntervalIntegrable (fun _β : ℝ => M0) MeasureTheory.volume (-b0) b0 :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.add hi2) hi0,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hint_abs, hint_sq, hint_c]
  have htri1 := norm_add_le
    ((∫ β in (-1 / 2 : ℝ)..(-b0), F β) + ∫ β in (-b0)..b0, F β)
    (∫ β in b0..(1 / 2 : ℝ), F β)
  have htri2 := norm_add_le
    (∫ β in (-1 / 2 : ℝ)..(-b0), F β)
    (∫ β in (-b0)..b0, F β)
  have hb0sq : b0 ^ 2 = 4900 * Real.logb 2 (L : ℝ) / (L : ℝ) := by
    simp only [b0, beta0]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  set U : ℝ := Real.logb 2 (L : ℝ) ^ 3 / (L : ℝ) * (2 : ℝ) ^ L
  have hU_nn : 0 ≤ U := by positivity
  have hM1 : M1 * b0 ^ 2 ≤ 3e10 * U := by
    rw [hb0sq]; simp only [M1, U]
    have hrew : Real.pi * (1801000 * Real.logb 2 (L : ℝ) ^ 2) * (1.04 * (2 : ℝ) ^ L) *
        (4900 * Real.logb 2 (L : ℝ) / (L : ℝ)) =
        (Real.pi * 1801000 * 1.04 * 4900) * (Real.logb 2 (L : ℝ) ^ 3 / (L : ℝ) * (2 : ℝ) ^ L) := by ring
    rw [hrew]
    have hcoeff : Real.pi * 1801000 * 1.04 * 4900 ≤ 3e10 := by nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff hU_nn
  have hM2 : M2 * (2 / 3 * b0 ^ 3) ≤ 3e9 * U := by
    have hb03 : b0 ^ 3 = b0 * b0 ^ 2 := by ring
    rw [hb03, hb0sq]; simp only [M2, U]
    have hrew : 1801000 * Real.logb 2 (L : ℝ) ^ 2 * Real.pi ^ 2 / 2 * (1.04 * (2 : ℝ) ^ L) *
        (2 / 3 * (b0 * (4900 * Real.logb 2 (L : ℝ) / (L : ℝ)))) =
        (1801000 * Real.pi ^ 2 / 3 * 1.04 * 4900 * b0) *
          (Real.logb 2 (L : ℝ) ^ 3 / (L : ℝ) * (2 : ℝ) ^ L) := by ring
    rw [hrew]
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
    have hcoeff : 1801000 * Real.pi ^ 2 / 3 * 1.04 * 4900 * b0 ≤ 3e9 := by nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff hU_nn
  have hrest : 1003 * (2 : ℝ) ^ L / (L : ℝ) * (1 / 2 - b0) +
      1003 * (2 : ℝ) ^ L / (L : ℝ) * (1 / 2 - b0) + M0 * (2 * b0) ≤
      2000 * U := by
    simp only [M0, U]
    have hlog3 : 1 ≤ Real.logb 2 (L : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have hnn : 0 ≤ (2 : ℝ) ^ L / (L : ℝ) := by positivity
    have h1 : 1003 * (2 : ℝ) ^ L / (L : ℝ) * (1 / 2 - b0) +
        1003 * (2 : ℝ) ^ L / (L : ℝ) * (1 / 2 - b0) + 6 * (2 : ℝ) ^ L / (L : ℝ) * (2 * b0) =
        (1003 - 1994 * b0) * ((2 : ℝ) ^ L / (L : ℝ)) := by ring
    have h2 : 2000 * (Real.logb 2 (L : ℝ) ^ 3 / (L : ℝ) * (2 : ℝ) ^ L) =
        (2000 * Real.logb 2 (L : ℝ) ^ 3) * ((2 : ℝ) ^ L / (L : ℝ)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (by linarith) hnn
  have hEL_eq : EL L * (2 : ℝ) ^ L = 3e11 * U := by unfold EL; simp only [U]; ring
  rw [hEL_eq]; linarith

open Classical in
/-- "In particular" corollary of `thm:e34-L`: for any `η > 0`, the number of `t ∈ [2^{A-1}, 2^A)`
having `∃ k, |H_t(k) - b_ℓ(k) θ(I_t)| > η · 2^ℓ / √L` is at most `(E_L √L / η) · 2^A`. -/
theorem thm_e34_L_exceptional {L ℓ : ℕ} (hL : 10 ^ 11 ≤ L)
    (hℓ1 : (19 : ℝ) / 30 * (L : ℝ) + 5 ≤ (ℓ : ℝ)) (hℓ2 : ℓ + 7 ≤ L)
    {η : ℝ} (hη : 0 < η) :
    let A := L - ℓ
    (((Ico (2 ^ (A - 1)) (2 ^ A)).filter (fun t =>
        ∃ k : ℤ, η * (2 : ℝ) ^ ℓ / Real.sqrt (L : ℝ) < |Ht ℓ t k - b_ell ℓ k * thetaI ℓ t|)).card : ℝ) ≤
      (EL L * Real.sqrt (L : ℝ) / η) * (2 : ℝ) ^ A := by
  intro A
  set S := (Ico (2 ^ (A - 1)) (2 ^ A)).filter (fun t =>
    ∃ k : ℤ, η * (2 : ℝ) ^ ℓ / Real.sqrt (L : ℝ) < |Ht ℓ t k - b_ell ℓ k * thetaI ℓ t|)
  let k : ℕ → ℤ := fun t =>
    if h : ∃ k0 : ℤ, η * (2 : ℝ) ^ ℓ / Real.sqrt (L : ℝ) < |Ht ℓ t k0 - b_ell ℓ k0 * thetaI ℓ t|
    then Classical.choose h else 0
  let c : ℕ → ℂ := fun t =>
    if t ∈ S then
      if 0 ≤ Ht ℓ t (k t) - b_ell ℓ (k t) * thetaI ℓ t then (1 : ℂ) else (-1 : ℂ)
    else 0
  have hc : ∀ t, ‖c t‖ ≤ 1 := fun t => by
    simp only [c]; split_ifs <;> simp
  have hmain := thm_e34_L hL hℓ1 hℓ2 hc k
  dsimp only at hmain
  have hSsub : S ⊆ Ico (2 ^ (A - 1)) (2 ^ A) := Finset.filter_subset _ _
  have hsum_eq : ∑ t ∈ Ico (2 ^ (A - 1)) (2 ^ A),
        c t * ((Ht ℓ t (k t) : ℂ) - (b_ell ℓ (k t) : ℂ) * (thetaI ℓ t : ℂ)) =
      ((∑ t ∈ S, |Ht ℓ t (k t) - b_ell ℓ (k t) * thetaI ℓ t| : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← Finset.sum_subset hSsub]
    · apply sum_congr rfl; intro t ht
      simp only [c, if_pos ht]
      split_ifs with hnn
      · rw [abs_of_nonneg hnn]; push_cast; ring
      · rw [abs_of_neg (lt_of_not_ge hnn)]; push_cast; ring
    · intro t _ hnot; simp only [c, if_neg hnot, zero_mul]
  rw [hsum_eq, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)] at hmain
  have hlow : (S.card : ℝ) * (η * (2 : ℝ) ^ ℓ / Real.sqrt (L : ℝ)) ≤
      ∑ t ∈ S, |Ht ℓ t (k t) - b_ell ℓ (k t) * thetaI ℓ t| := by
    calc (S.card : ℝ) * (η * (2 : ℝ) ^ ℓ / Real.sqrt (L : ℝ))
        = ∑ _t ∈ S, (η * (2 : ℝ) ^ ℓ / Real.sqrt (L : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ S, |Ht ℓ t (k t) - b_ell ℓ (k t) * thetaI ℓ t| := by
          apply sum_le_sum; intro t ht
          have hex : ∃ k0 : ℤ, η * (2 : ℝ) ^ ℓ / Real.sqrt (L : ℝ) < |Ht ℓ t k0 - b_ell ℓ k0 * thetaI ℓ t| :=
            (mem_filter.1 ht).2
          have hspec := Classical.choose_spec hex
          simp only [k, dif_pos hex]
          exact hspec.le
  have hAL : (2 : ℝ) ^ L = (2 : ℝ) ^ A * (2 : ℝ) ^ ℓ := by
    rw [← pow_add, show A + ℓ = L by omega]
  have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 (by positivity)
  have h2ℓ_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have h1 : (S.card : ℝ) * (η * (2 : ℝ) ^ ℓ / Real.sqrt (L : ℝ)) ≤ EL L * ((2 : ℝ) ^ A * (2 : ℝ) ^ ℓ) := by
    rw [← hAL]; exact hlow.trans hmain
  have h2 : (S.card : ℝ) * η * (2 : ℝ) ^ ℓ ≤ EL L * Real.sqrt (L : ℝ) * (2 : ℝ) ^ A * (2 : ℝ) ^ ℓ := by
    have hdiv : (S.card : ℝ) * (η * (2 : ℝ) ^ ℓ / Real.sqrt (L : ℝ)) * Real.sqrt (L : ℝ) =
        (S.card : ℝ) * η * (2 : ℝ) ^ ℓ := by field_simp
    have hmul := mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
    linarith
  have h3 : (S.card : ℝ) * η ≤ EL L * Real.sqrt (L : ℝ) * (2 : ℝ) ^ A :=
    le_of_mul_le_mul_right h2 h2ℓ_pos
  rw [show EL L * Real.sqrt (L : ℝ) / η * (2 : ℝ) ^ A = (EL L * Real.sqrt (L : ℝ) * (2 : ℝ) ^ A) / η by ring,
    le_div_iff₀ hη]
  exact h3

end DigitSums.D5E34L2

#print axioms DigitSums.D5E34L2.thm_e34_L
#print axioms DigitSums.D5E34L2.thm_e34_L_exceptional

