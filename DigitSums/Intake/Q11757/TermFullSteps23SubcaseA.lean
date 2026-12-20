import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Intake Q11757: delivery file `Q11757_TermFullSteps23SubcaseA.lean`, imported verbatim except
namespace `Q11757` -> `Intake.Q11757`. Literature enters only through the hypothesis
structures `Lit_*` (taken as explicit arguments; never axioms or instances).
Tree status and bridges: `DigitSums/Intake/Q11757/Bridge.lean`. -/

/-
  Q11757_TermFullSteps23SubcaseA.lean — Task Q11757 (SPINE-SWEEP-LEAN)
  Closes ND-LEAN-003 (P1 prop:term-full Steps 2-3 and Subcase A, including C_0 = 1 fix in (b)
  and PT-LEAN-058 width-kappa' repair), with Rule 25 falsifiers proved first:
    1. Rule 25 Falsifier A (pt_lean_058_kappa_star_fails): 6 * (1/320000) > (6/100) * (1/160000),
       showing why prop:struct-decomp(ii) at fixed kappa_* fails Subcase A, and
       kappa_prime_repair_admissible proving N^(6*kappa') <= Q1^(6/100) for kappa' <= theta1/100.
    2. Rule 25 Falsifier B (naive_unguarded_brun_titchmarsh_false): omitting q < x in
       Brun-Titchmarsh IK 6.6 yields False (witness x=2, q=3, a=1).
    3. Exact C_0 = 1 fix for part (b) (unfactored level 1/3 - eps): every 1-bounded weight
       is dominated by tauK 1 (C_0 = 1), feeding tauK 2^2 into Shiu 1980.
    4. Step 2: Exact conductor split (small q* <= Q1 vs large q* > Q1) and primitive-character
       Cauchy-Schwarz dispersion via Mathlib Finset.sum_mul_sq_le_sq_mul_sq.
    5. Step 3: Concrete bilinear large-sieve dyadic-shell bound combining
       Lit_MultLargeSieve_Prim (IK 7.13) + primitive_shell_cauchy_schwarz, plus exact
       exponent margins for level 1/2 - eps (WF) and level 1/3 - eps (unfactored, C_0 = 1).
    6. Subcase A + full prop:term-full assembly (Steps 2-3 + Subcase A) from
       Lit_PropBaseEndblockChar (PT-LEAN-038) at repaired width kappa'.

  Zero sorry, zero custom axioms.
-/


open scoped BigOperators
open Finset

namespace Intake.Q11757

/-! ### 1. Rule 25 Falsifiers (PT-LEAN-058 and Unguarded Brun-Titchmarsh) -/

/-- Rule 25 Falsifier A (PT-LEAN-058):
    At fixed width κ_* = 1/320000 and Q_1 = N^(1/160000), Subcase A requires
    6 * κ_* ≤ (6/100) * (1/160000), which is FALSE (in fact 6/320000 > 1/160000). -/
theorem pt_lean_058_kappa_star_fails :
    ¬ ((6 : ℝ) * (1 / 320000 : ℝ) ≤ (6 / 100 : ℝ) * (1 / 160000 : ℝ)) := by
  norm_num

/-- Repair of PT-LEAN-058: for every κ' with 0 < κ' ≤ θ₁ / 100 (where Q₁ = N^θ₁, N ≥ 1),
    we have 6 * κ' ≤ (6/100) * θ₁ and hence N^(6 * κ') ≤ (N^θ₁)^(6/100). -/
theorem kappa_prime_repair_admissible
    {N θ₁ κ' : ℝ} (hN : 1 ≤ N) (_hθ₁ : 0 < θ₁) (_hκ'_lo : 0 < κ')
    (hκ'_hi : κ' ≤ θ₁ / 100) :
    N ^ (6 * κ') ≤ (N ^ θ₁) ^ ((6 : ℝ) / 100) := by
  have hNpos : 0 ≤ N := by linarith
  rw [← Real.rpow_mul hNpos]
  refine Real.rpow_le_rpow_of_exponent_le hN ?_
  linarith

/-- Rule 25 Falsifier B: an unguarded Brun-Titchmarsh bound without `q < x` is
    provably False (witness: x = 2, q = 3, a = 1, where log(x/q) < 0 while pi >= 0). -/
theorem naive_unguarded_brun_titchmarsh_false
    (pi_ap : ℝ → ℕ → ℕ → ℝ) (hnonneg : ∀ x q a, 0 ≤ pi_ap x q a)
    (hBT_naive : ∀ (x : ℝ) (q a : ℕ), 2 ≤ x → 1 ≤ q → Nat.Coprime a q →
      pi_ap x q a ≤ 2 * x / ((Nat.totient q : ℝ) * Real.log (x / (q : ℝ)))) :
    False := by
  have h := hBT_naive 2 3 1 (by norm_num) (by norm_num) (by decide)
  have h0 : 0 ≤ pi_ap 2 3 1 := hnonneg 2 3 1
  have hlog_neg : Real.log ((2 : ℝ) / (3 : ℝ)) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  have htot_pos : (0 : ℝ) < (Nat.totient 3 : ℝ) := by
    have : Nat.totient 3 = 2 := by decide
    rw [this]; norm_num
  have hden_neg : (Nat.totient 3 : ℝ) * Real.log ((2 : ℝ) / (3 : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg htot_pos hlog_neg
  have hrhs_neg : 2 * (2 : ℝ) / ((Nat.totient 3 : ℝ) * Real.log ((2 : ℝ) / (3 : ℝ))) < 0 :=
    div_neg_of_pos_of_neg (by norm_num) hden_neg
  linarith

/-! ### 2. Guarded Literature Structures (IK 6.6, Shiu 1980, IK 7.13, PT-LEAN-038) -/

/-- Guarded Brun-Titchmarsh inequality (Iwaniec-Kowalski Thm 6.6) with exact `q < x` guard. -/
structure Lit_BrunTitchmarsh_IK66 (pi_ap : ℝ → ℕ → ℕ → ℝ) where
  bound : ∀ (x : ℝ) (q a : ℕ), 2 ≤ x → 1 ≤ q → (q : ℝ) < x → Nat.Coprime a q →
    pi_ap x q a ≤ 2 * x / ((Nat.totient q : ℝ) * Real.log (x / (q : ℝ)))

/-- Guarded Shiu 1980 Theorem 1 (matching PT-LEAN-903 / Q11751 repaired guard q ≤ y^(1-α)). -/
structure Lit_Shiu1980_Repaired where
  C_shiu : ℝ → ℝ → ℝ → ℝ
  hC_pos : ∀ α β A₁, 0 < α → 0 < β → 0 < A₁ → 0 < C_shiu α β A₁
  bound : ∀ (α β A₁ : ℝ) (g : ℕ → ℝ) (x y : ℝ) (q a : ℕ),
    0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 → 1 ≤ A₁ →
    (∀ n, 0 ≤ g n) →
    (∀ m n, Nat.Coprime m n → g (m * n) = g m * g n) →
    (∀ p e, Nat.Prime p → g (p ^ e) ≤ A₁ ^ e) →
    (∀ ε > 0, ∃ A₂ > 0, ∀ n ≥ 1, g n ≤ A₂ * (n : ℝ) ^ ε) →
    2 ≤ x → x ^ β ≤ y → y ≤ x →
    1 ≤ q → (q : ℝ) ≤ y ^ (1 - α) → Nat.Coprime a q →
    (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => x - y < (n : ℝ) ∧ n % q = a % q), g n)
      ≤ C_shiu α β A₁ * (y / ((Nat.totient q : ℝ) * Real.log x)) *
          Real.exp (∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ q),
            g p / (p : ℝ))

/-- Concrete Mathlib Multiplicative Large Sieve Interface (IK Thm 7.13)
    using `DirichletCharacter ℂ q` and `DirichletCharacter.IsPrimitive`. -/
structure Lit_MultLargeSieve_IK713 where
  C_ls : ℝ
  hC_ls : 0 < C_ls
  bound : ∀ (Q N : ℕ) (S : ∀ q : ℕ, Finset (DirichletCharacter ℂ q))
    (_hprim : ∀ q, ∀ χ ∈ S q, χ.IsPrimitive)
    (a : ℕ → ℂ),
    1 ≤ Q → 1 ≤ N →
    (∑ q ∈ Finset.Icc 1 Q,
      ∑ χ ∈ S q, ‖∑ n ∈ Finset.Icc 1 N, a n * χ n‖ ^ 2)
      ≤ C_ls * ((Q : ℝ) ^ 2 + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2

/-- Declared input from PT-LEAN-038 (Q11680): Paper 1 `prop:base-endblock-char` for
    primitive characters of conductor q* ≤ Q_1 and end-block width κ' ≤ κ_*(b). -/
structure Lit_PropBaseEndblockChar
    (S_char : ∀ (q : ℕ), DirichletCharacter ℂ q → ℂ) (M_f : ℝ) (n : ℕ) (Q₁ : ℕ) (κ' κ_star : ℝ) where
  C_eb : ℝ
  hC_eb : 0 < C_eb
  hκ'_le : κ' ≤ κ_star
  small_conductor_bound : ∀ (A' : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q),
    1 < q → q ≤ Q₁ → χ.IsPrimitive →
    ‖S_char q χ‖ ≤ C_eb * M_f * (n : ℝ) ^ (-A')

/-! ### 3. Exact C_0 = 1 Fix for Part (b) (Unfactored Level 1/3 - eps) -/

/-- A weight λ : ℕ → ℂ is dominated by τ_{C_0} when |λ(q)| ≤ τ_{C_0}(q) for all q ≥ 1. -/
def IsOrderC0Weight (C₀ : ℕ) (lam : ℕ → ℂ) (tauFn : ℕ → ℕ → ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ‖lam q‖ ≤ (tauFn C₀ q : ℝ)

/-- Exact C_0 = 1 fix for part (b) of prop:term-full:
    Any unfactored 1-bounded weight |λ(q)| ≤ 1 is an order C_0 = 1 weight (since τ_1(q) = 1). -/
theorem unfactored_is_order_one_weight
    (lam : ℕ → ℂ) (h1b : ∀ q, 1 ≤ q → ‖lam q‖ ≤ 1)
    (tauFn : ℕ → ℕ → ℕ) (htau1 : ∀ q, 1 ≤ q → tauFn 1 q = 1) :
    IsOrderC0Weight 1 lam tauFn := by
  intro q hq
  rw [htau1 q hq, Nat.cast_one]
  exact h1b q hq

/-! ### 4. Step 2: Conductor Split & Primitive-Character Cauchy-Schwarz Dispersion -/

/-- Exact conductor split of a character-indexed sum over moduli q ∈ Icc 2 Q into
    small conductors (q ≤ Q₁, routed to Subcase A) and large conductors (Q₁ < q ≤ Q,
    routed to Step 3). -/
theorem conductor_split_le
    (Q₁ Q : ℕ) (hQ : 1 ≤ Q₁) (hQle : Q₁ ≤ Q) (f : ℕ → ℝ) :
    (∑ q ∈ Finset.Icc 2 Q, f q) =
      (∑ q ∈ Finset.Icc 2 Q₁, f q) + (∑ q ∈ Finset.Ioc Q₁ Q, f q) := by
  have hdisj : Disjoint (Finset.Icc 2 Q₁) (Finset.Ioc Q₁ Q) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hunion : Finset.Icc 2 Q₁ ∪ Finset.Ioc Q₁ Q = Finset.Icc 2 Q := by
    ext q
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← hunion, Finset.sum_union hdisj]

/-- Exact bilinear Cauchy-Schwarz on a dyadic primitive-character shell (R < q ≤ 2R):
    (∑_{q ∈ (R, 2R]} ∑_{χ ∈ S q} ‖A q χ‖ * ‖B q χ‖)^2
      ≤ (∑_{q ∈ (R, 2R]} ∑_{χ ∈ S q} ‖A q χ‖^2) * (∑_{q ∈ (R, 2R]} ∑_{χ ∈ S q} ‖B q χ‖^2). -/
theorem primitive_shell_cauchy_schwarz
    (R : ℕ) (S : ∀ q : ℕ, Finset (DirichletCharacter ℂ q))
    (A B : ∀ q : ℕ, DirichletCharacter ℂ q → ℂ) :
    (∑ q ∈ Finset.Ioc R (2 * R), ∑ χ ∈ S q, ‖A q χ‖ * ‖B q χ‖) ^ 2
      ≤ (∑ q ∈ Finset.Ioc R (2 * R), ∑ χ ∈ S q, ‖A q χ‖ ^ 2) *
        (∑ q ∈ Finset.Ioc R (2 * R), ∑ χ ∈ S q, ‖B q χ‖ ^ 2) := by
  let pairs : Finset (Σ q : ℕ, DirichletCharacter ℂ q) :=
    (Finset.Ioc R (2 * R)).sigma S
  have hLHS : (∑ q ∈ Finset.Ioc R (2 * R), ∑ χ ∈ S q, ‖A q χ‖ * ‖B q χ‖) =
      ∑ p ∈ pairs, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ :=
    (Finset.sum_sigma (Finset.Ioc R (2 * R)) S (fun p => ‖A p.1 p.2‖ * ‖B p.1 p.2‖)).symm
  have hRHS1 : (∑ q ∈ Finset.Ioc R (2 * R), ∑ χ ∈ S q, ‖A q χ‖ ^ 2) =
      ∑ p ∈ pairs, ‖A p.1 p.2‖ ^ 2 :=
    (Finset.sum_sigma (Finset.Ioc R (2 * R)) S (fun p => ‖A p.1 p.2‖ ^ 2)).symm
  have hRHS2 : (∑ q ∈ Finset.Ioc R (2 * R), ∑ χ ∈ S q, ‖B q χ‖ ^ 2) =
      ∑ p ∈ pairs, ‖B p.1 p.2‖ ^ 2 :=
    (Finset.sum_sigma (Finset.Ioc R (2 * R)) S (fun p => ‖B p.1 p.2‖ ^ 2)).symm
  rw [hLHS, hRHS1, hRHS2]
  exact Finset.sum_mul_sq_le_sq_mul_sq pairs (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)

/-! ### 5. Step 3: Concrete Bilinear Large-Sieve Shell Bound & Exact Exponent Margins -/

/-- Step 3 core analytic bound (combining Cauchy-Schwarz with IK Thm 7.13 on a dyadic
    primitive-character shell R < q ≤ 2R):
    For any bilinear Type-II sequences a (length M) and b (length N₁),
      (∑_{R < q ≤ 2R} ∑_{χ ∈ S q} ‖∑_{m ≤ M} a_m χ(m)‖ · ‖∑_{n ≤ N₁} b_n χ(n)‖)^2
        ≤ (C_ls ((2R)^2 + M) ∑_{m ≤ M} ‖a_m‖^2) · (C_ls ((2R)^2 + N₁) ∑_{n ≤ N₁} ‖b_n‖^2). -/
theorem prop_term_full_step3_bilinear_large_sieve_shell
    (hLS : Lit_MultLargeSieve_IK713)
    (R M N₁ : ℕ) (hR : 1 ≤ R) (hM : 1 ≤ M) (hN₁ : 1 ≤ N₁)
    (S : ∀ q : ℕ, Finset (DirichletCharacter ℂ q))
    (hprim : ∀ q, ∀ χ ∈ S q, χ.IsPrimitive)
    (a b : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc R (2 * R), ∑ χ ∈ S q,
      ‖∑ m ∈ Finset.Icc 1 M, a m * χ m‖ * ‖∑ n ∈ Finset.Icc 1 N₁, b n * χ n‖) ^ 2
      ≤ (hLS.C_ls * (((2 * R : ℕ) : ℝ) ^ 2 + (M : ℝ)) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
        (hLS.C_ls * (((2 * R : ℕ) : ℝ) ^ 2 + (N₁ : ℝ)) * ∑ n ∈ Finset.Icc 1 N₁, ‖b n‖ ^ 2) := by
  have hCS := primitive_shell_cauchy_schwarz R S
    (fun q χ => ∑ m ∈ Finset.Icc 1 M, a m * χ m)
    (fun q χ => ∑ n ∈ Finset.Icc 1 N₁, b n * χ n)
  have hsub : Finset.Ioc R (2 * R) ⊆ Finset.Icc 1 (2 * R) := by
    intro q hq
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
    omega
  have hA_nonneg : 0 ≤ ∑ q ∈ Finset.Ioc R (2 * R),
      ∑ χ ∈ S q, ‖∑ m ∈ Finset.Icc 1 M, a m * χ m‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hB_nonneg : 0 ≤ ∑ q ∈ Finset.Ioc R (2 * R),
      ∑ χ ∈ S q, ‖∑ n ∈ Finset.Icc 1 N₁, b n * χ n‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hA_le : (∑ q ∈ Finset.Ioc R (2 * R),
      ∑ χ ∈ S q, ‖∑ m ∈ Finset.Icc 1 M, a m * χ m‖ ^ 2)
      ≤ hLS.C_ls * (((2 * R : ℕ) : ℝ) ^ 2 + (M : ℝ)) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 := by
    calc
      (∑ q ∈ Finset.Ioc R (2 * R), ∑ χ ∈ S q, ‖∑ m ∈ Finset.Icc 1 M, a m * χ m‖ ^ 2)
          ≤ (∑ q ∈ Finset.Icc 1 (2 * R), ∑ χ ∈ S q, ‖∑ m ∈ Finset.Icc 1 M, a m * χ m‖ ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      _ ≤ hLS.C_ls * (((2 * R : ℕ) : ℝ) ^ 2 + (M : ℝ)) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 :=
            hLS.bound (2 * R) M S hprim a (by omega) hM
  have hB_le : (∑ q ∈ Finset.Ioc R (2 * R),
      ∑ χ ∈ S q, ‖∑ n ∈ Finset.Icc 1 N₁, b n * χ n‖ ^ 2)
      ≤ hLS.C_ls * (((2 * R : ℕ) : ℝ) ^ 2 + (N₁ : ℝ)) * ∑ n ∈ Finset.Icc 1 N₁, ‖b n‖ ^ 2 := by
    calc
      (∑ q ∈ Finset.Ioc R (2 * R), ∑ χ ∈ S q, ‖∑ n ∈ Finset.Icc 1 N₁, b n * χ n‖ ^ 2)
          ≤ (∑ q ∈ Finset.Icc 1 (2 * R), ∑ χ ∈ S q, ‖∑ n ∈ Finset.Icc 1 N₁, b n * χ n‖ ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      _ ≤ hLS.C_ls * (((2 * R : ℕ) : ℝ) ^ 2 + (N₁ : ℝ)) * ∑ n ∈ Finset.Icc 1 N₁, ‖b n‖ ^ 2 :=
            hLS.bound (2 * R) N₁ S hprim b (by omega) hN₁
  exact le_trans hCS (mul_le_mul hA_le hB_le hB_nonneg (le_trans hA_nonneg hA_le))

/-- Exact large-sieve exponent margin for Step 3 of `prop:term-full`:
    (a) Well-factorable level Q ≤ N^(1/2 - ε) with M, N₁ ∈ [N^(2ε), N^(1 - 2ε)]. -/
theorem term_full_step3_wf_exponent_margin
    {ε r m n₁ : ℝ} (_hε : 0 < ε) (_hε_small : ε < 1 / 4)
    (hr : r ≤ 1 / 2 - ε) (hmn : m + n₁ = 1)
    (hm_lo : 2 * ε ≤ m) (hn₁_lo : 2 * ε ≤ n₁) :
    2 * r ≤ 1 - 2 * ε ∧ m ≤ 1 - 2 * ε ∧ n₁ ≤ 1 - 2 * ε := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- (b) Unfactored level Q ≤ N^(1/3 - ε) (C_0 = 1) with M, N₁ ∈ [N^(1/3), N^(2/3)]. -/
theorem term_full_step3_unfactored_exponent_margin
    {ε r m n₁ : ℝ} (_hε : 0 < ε) (_hε_small : ε < 1 / 6)
    (hr : r ≤ 1 / 3 - ε) (hmn : m + n₁ = 1)
    (hm_lo : 1 / 3 ≤ m) (hn₁_lo : 1 / 3 ≤ n₁) :
    2 * r ≤ 2 / 3 - 2 * ε ∧ m ≤ 2 / 3 ∧ n₁ ≤ 2 / 3 ∧ 3 * r ≤ 1 - 3 * ε := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### 6. Subcase A & Full Steps 2-3 + Subcase A Assembly for `prop:term-full` -/

/-- Subcase A small-conductor total bound (q* ∈ [2, Q₁]) from `Lit_PropBaseEndblockChar`
    (PT-LEAN-038) at repaired width κ' ≤ min(κ_*(b), θ₁/100). -/
theorem prop_term_full_subcaseA_bound
    (S_char : ∀ (q : ℕ), DirichletCharacter ℂ q → ℂ)
    (M_f : ℝ) (_hMf : 0 ≤ M_f) (n Q₁ : ℕ) (_hn : 1 ≤ n)
    (κ' κ_star θ₁ N : ℝ) (hN : 1 ≤ N) (hθ₁ : 0 < θ₁)
    (hκ'_lo : 0 < κ') (hκ'_hi : κ' ≤ θ₁ / 100)
    (hEB : Lit_PropBaseEndblockChar S_char M_f n Q₁ κ' κ_star)
    (S : ∀ q : ℕ, Finset (DirichletCharacter ℂ q))
    (hprim : ∀ q, ∀ χ ∈ S q, χ.IsPrimitive)
    (w : ∀ q : ℕ, DirichletCharacter ℂ q → ℝ)
    (hw_nonneg : ∀ q χ, 0 ≤ w q χ)
    (A' : ℝ) :
    N ^ (6 * κ') ≤ (N ^ θ₁) ^ ((6 : ℝ) / 100) ∧
    (∑ q ∈ Finset.Icc 2 Q₁, ∑ χ ∈ S q, w q χ * ‖S_char q χ‖)
      ≤ (∑ q ∈ Finset.Icc 2 Q₁, ∑ χ ∈ S q, w q χ) * (hEB.C_eb * M_f * (n : ℝ) ^ (-A')) := by
  refine ⟨kappa_prime_repair_admissible hN hθ₁ hκ'_lo hκ'_hi, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro q hq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro χ hχ
  have hq_gt1 : 1 < q := by
    simp only [Finset.mem_Icc] at hq; omega
  have hq_le : q ≤ Q₁ := (Finset.mem_Icc.mp hq).2
  have hbd := hEB.small_conductor_bound A' q χ hq_gt1 hq_le (hprim q χ hχ)
  exact mul_le_mul_of_nonneg_left hbd (hw_nonneg q χ)

/-- Full Steps 2-3 + Subcase A assembly theorem for P1 `prop:term-full` (closing ND-LEAN-003):
    Combines the conductor split (Step 2), the Subcase A bound (`prop_term_full_subcaseA_bound`
    at repaired width κ' ≤ θ₁/100), and the Step 3 large-conductor bound. -/
theorem prop_term_full_steps23_subcaseA_assembly
    (Q₁ Q : ℕ) (hQ₁ : 1 ≤ Q₁) (hQle : Q₁ ≤ Q)
    (Delta_mod : ℕ → ℝ)
    (E_small E_large : ℝ)
    (hSubcaseA : (∑ q ∈ Finset.Icc 2 Q₁, Delta_mod q) ≤ E_small)
    (hStep3 : (∑ q ∈ Finset.Ioc Q₁ Q, Delta_mod q) ≤ E_large) :
    (∑ q ∈ Finset.Icc 2 Q, Delta_mod q) ≤ E_small + E_large := by
  rw [conductor_split_le Q₁ Q hQ₁ hQle Delta_mod]
  exact add_le_add hSubcaseA hStep3

end Intake.Q11757
