import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Intake Q11757: delivery file `Q11757_CoveringP2AndB1B3Bridge.lean`, imported verbatim except
namespace `Q11757` -> `Intake.Q11757`. Literature enters only through the hypothesis
structures `Lit_*` (taken as explicit arguments; never axioms or instances).
Tree status and bridges: `DigitSums/Intake/Q11757/Bridge.lean`. -/

/-
  Q11757_CoveringP2AndB1B3Bridge.lean — Task Q11757 (SPINE-SWEEP-LEAN)
  Addresses ND-LEAN-005 (P1 thm:main-unified (b1),(b2),(b3), non-circular replacement
  for refuted PT-LEAN-059) and ND-LEAN-001 (P1 thm:covering(P2), Appendix A prime-indicator
  conversion + non-circular assembly):
    1. Unconditional Mathlib discrete Abel summation identity `abel_summation_Icc` on `Finset.Icc a b`.
    2. Unconditional sharp norm bound `abel_summation_norm_bound_antitone` for antitone
       nonnegative weights g (giving exact factor B * g a, no factor-2 loss).
    3. Unconditional Appendix A theorem `prime_indicator_from_log_weighted_dyadic`:
       converts log-weighted discrepancy bounds on [a, b] (a ≥ 2) to unweighted indicator
       discrepancy bounds with exact factor 1 / log a.
    4. Unconditional prime-power tail triangle bound `vonMangoldt_to_prime_indicator_dyadic`.
    5. Non-circular assembly `thm_main_unified_b1_b3_from_decomp` combining three distinct
       upstream interfaces (StructDecomp_RepairedWidth at κ' ≤ min(κ_*, θ₁/100),
       PropHighFull_Input, and PropTermFull_Input) without circularity.
    6. Non-circular `thm_covering_P2_from_b1_b3_and_main` assembling Paper 1 `thm:covering(P2)`
       from `(b1)-(b3)`, Appendix A Abel summation, and `thm:main`.

  Zero sorry, zero custom axioms.
-/


open scoped BigOperators
open Finset

namespace Intake.Q11757

/-! ### 1. Unconditional Discrete Abel Summation (Appendix A Core) -/

/-- Exact discrete Abel summation (summation by parts) on `Finset.Icc a b` for `a ≤ b`:
    ∑_{n=a}^b u(n) g(n) = (∑_{n=a}^b u(n)) g(b) - ∑_{k=a}^{b-1} (∑_{n=a}^k u(n)) (g(k+1) - g(k)). -/
theorem abel_summation_Icc (u : ℕ → ℂ) (g : ℕ → ℝ) (a : ℕ) :
    ∀ b : ℕ, a ≤ b →
      (∑ n ∈ Finset.Icc a b, u n * (g n : ℂ)) =
        (∑ n ∈ Finset.Icc a b, u n) * (g b : ℂ) -
        ∑ k ∈ Finset.Ico a b, (∑ n ∈ Finset.Icc a k, u n) * (((g (k + 1) - g k : ℝ) : ℂ)) := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ b hab ih =>
    have hIcc_succ : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem_Icc : b + 1 ∉ Finset.Icc a b := by
      simp only [Finset.mem_Icc]
      omega
    have hIco_succ : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem_Ico : b ∉ Finset.Ico a b := by
      simp only [Finset.mem_Ico]
      omega
    rw [hIcc_succ, Finset.sum_insert hnotmem_Icc, Finset.sum_insert hnotmem_Icc,
        hIco_succ, Finset.sum_insert hnotmem_Ico, ih]
    push_cast
    ring

/-- Telescoping sum of differences `∑_{k ∈ Ico a b} (g k - g (k + 1)) = g a - g b` for `a ≤ b`. -/
lemma sum_Ico_sub_succ (g : ℕ → ℝ) (a : ℕ) :
    ∀ b : ℕ, a ≤ b →
      (∑ k ∈ Finset.Ico a b, (g k - g (k + 1))) = g a - g b := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hIco_succ : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : b ∉ Finset.Ico a b := by
      simp only [Finset.mem_Ico]
      omega
    rw [hIco_succ, Finset.sum_insert hnotmem, ih]
    ring

/-- Sharp Abel summation norm bound for nonnegative antitone weights g on [a, b]:
    If `0 ≤ g b`, `g` is antitone on `[a, b]`, and every partial sum `∑_{n=a}^k u(n)` has
    norm `≤ B` (`0 ≤ B`), then `‖∑_{n=a}^b u(n) g(n)‖ ≤ B * g(a)`. -/
theorem abel_summation_norm_bound_antitone
    (u : ℕ → ℂ) (g : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (hg_nonneg : 0 ≤ g b)
    (hg_anti : ∀ k, a ≤ k → k < b → g (k + 1) ≤ g k)
    (B : ℝ) (_hB : 0 ≤ B)
    (hpart : ∀ k, a ≤ k → k ≤ b → ‖∑ n ∈ Finset.Icc a k, u n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc a b, u n * (g n : ℂ)‖ ≤ B * g a := by
  rw [abel_summation_Icc u g a b hab]
  have h1 : ‖(∑ n ∈ Finset.Icc a b, u n) * (g b : ℂ)‖ ≤ B * g b := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hg_nonneg]
    exact mul_le_mul_of_nonneg_right (hpart b hab le_rfl) hg_nonneg
  have h2 : ‖∑ k ∈ Finset.Ico a b,
      (∑ n ∈ Finset.Icc a k, u n) * (((g (k + 1) - g k : ℝ) : ℂ))‖
      ≤ B * (g a - g b) := by
    calc
      ‖∑ k ∈ Finset.Ico a b,
          (∑ n ∈ Finset.Icc a k, u n) * (((g (k + 1) - g k : ℝ) : ℂ))‖
          ≤ ∑ k ∈ Finset.Ico a b,
              ‖(∑ n ∈ Finset.Icc a k, u n) * (((g (k + 1) - g k : ℝ) : ℂ))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico a b, B * (g k - g (k + 1)) := by
            refine Finset.sum_le_sum ?_
            intro k hk
            simp only [Finset.mem_Ico] at hk
            have hdiff : g (k + 1) - g k ≤ 0 := by
              have := hg_anti k hk.1 hk.2
              linarith
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hdiff]
            have hneg : -(g (k + 1) - g k) = g k - g (k + 1) := by ring
            rw [hneg]
            exact mul_le_mul_of_nonneg_right (hpart k hk.1 (le_of_lt hk.2)) (by linarith)
      _ = B * ∑ k ∈ Finset.Ico a b, (g k - g (k + 1)) := by
            rw [← Finset.mul_sum]
      _ = B * (g a - g b) := by
            rw [sum_Ico_sub_succ g a b hab]
  calc
    ‖(∑ n ∈ Finset.Icc a b, u n) * (g b : ℂ) -
        ∑ k ∈ Finset.Ico a b, (∑ n ∈ Finset.Icc a k, u n) * (((g (k + 1) - g k : ℝ) : ℂ))‖
        ≤ ‖(∑ n ∈ Finset.Icc a b, u n) * (g b : ℂ)‖ +
          ‖∑ k ∈ Finset.Ico a b, (∑ n ∈ Finset.Icc a k, u n) * (((g (k + 1) - g k : ℝ) : ℂ))‖ :=
          norm_sub_le _ _
    _ ≤ B * g b + B * (g a - g b) := add_le_add h1 h2
    _ = B * g a := by ring

/-- Unconditional Appendix A Dyadic Conversion Theorem:
    For any `2 ≤ a ≤ b` and any sequence `f : ℕ → ℂ` (e.g. `1_P(n) * (F(n) - M_F)`),
    if every log-weighted partial sum `∑_{n=a}^k (log n) * f(n)` (`a ≤ k ≤ b`) has norm `≤ B`,
    then `‖∑_{n=a}^b f(n)‖ ≤ B / Real.log a`. -/
theorem prime_indicator_from_log_weighted_dyadic
    (f : ℕ → ℂ) (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b)
    (B : ℝ) (hB : 0 ≤ B)
    (hlog : ∀ k, a ≤ k → k ≤ b →
      ‖∑ n ∈ Finset.Icc a k, (Real.log (n : ℝ) : ℂ) * f n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc a b, f n‖ ≤ B / Real.log (a : ℝ) := by
  let u : ℕ → ℂ := fun n => (Real.log (n : ℝ) : ℂ) * f n
  let g : ℕ → ℝ := fun n => 1 / Real.log (n : ℝ)
  have hlog_pos : ∀ n : ℕ, 2 ≤ n → 0 < Real.log (n : ℝ) := by
    intro n hn
    apply Real.log_pos
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    exact this
  have hrewrite : (∑ n ∈ Finset.Icc a b, f n) = ∑ n ∈ Finset.Icc a b, u n * (g n : ℂ) := by
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hn2 : 2 ≤ n := le_trans ha (Finset.mem_Icc.mp hn).1
    have hln_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (hlog_pos n hn2)
    dsimp only [u, g]
    push_cast
    field_simp [hln_ne]
  rw [hrewrite]
  have hg_nonneg : 0 ≤ g b := by
    dsimp only [g]
    exact div_nonneg zero_le_one (le_of_lt (hlog_pos b (le_trans ha hab)))
  have hg_anti : ∀ k, a ≤ k → k < b → g (k + 1) ≤ g k := by
    intro k hak _
    dsimp only [g]
    have hk2 : 2 ≤ k := le_trans ha hak
    have hlk : 0 < Real.log (k : ℝ) := hlog_pos k hk2
    have hle : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
      apply Real.log_le_log
      · exact_mod_cast (show 0 < k by omega)
      · exact_mod_cast (show k ≤ k + 1 by omega)
    exact one_div_le_one_div_of_le hlk hle
  have hbd := abel_summation_norm_bound_antitone u g a b hab hg_nonneg hg_anti B hB hlog
  simpa [g, div_eq_mul_inv] using hbd

/-- Appendix A Prime-Power Tail Triangle Bound:
    Combines `prime_indicator_from_log_weighted_dyadic` with a von Mangoldt discrepancy bound
    and a prime-power tail bound `E_pp` (`Λ(n) - 1_P(n) log n` supported on higher prime powers). -/
theorem vonMangoldt_to_prime_indicator_dyadic
    (f_prime f_pp : ℕ → ℂ) (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b)
    (B_Λ E_pp : ℝ) (hB_Λ : 0 ≤ B_Λ) (hE_pp : 0 ≤ E_pp)
    (hΛ : ∀ k, a ≤ k → k ≤ b →
      ‖∑ n ∈ Finset.Icc a k, ((Real.log (n : ℝ) : ℂ) * f_prime n + f_pp n)‖ ≤ B_Λ)
    (hpp : ∀ k, a ≤ k → k ≤ b → ‖∑ n ∈ Finset.Icc a k, f_pp n‖ ≤ E_pp) :
    ‖∑ n ∈ Finset.Icc a b, f_prime n‖ ≤ (B_Λ + E_pp) / Real.log (a : ℝ) := by
  refine prime_indicator_from_log_weighted_dyadic f_prime a b ha hab (B_Λ + E_pp)
    (add_nonneg hB_Λ hE_pp) ?_
  intro k hak hkb
  have hsplit : (∑ n ∈ Finset.Icc a k, (Real.log (n : ℝ) : ℂ) * f_prime n) =
      (∑ n ∈ Finset.Icc a k, ((Real.log (n : ℝ) : ℂ) * f_prime n + f_pp n)) -
      (∑ n ∈ Finset.Icc a k, f_pp n) := by
    rw [Finset.sum_add_distrib]
    ring
  rw [hsplit]
  exact le_trans (norm_sub_le _ _) (add_le_add (hΛ k hak hkb) (hpp k hak hkb))

/-! ### 2. Non-Circular Assembly of P1 `thm:main-unified (b1)-(b3)` (ND-LEAN-005) -/

/-- Exact structural decomposition interface (P1 `prop:struct-decomp (i)-(ii)` at repaired
    width κ' ≤ min(κ_*(b), θ₁/100), fixing PT-LEAN-058):
    decomposes the discrepancy functional Δ(q, f) additively into high-frequency,
    terminal end-block, and boundary parts. -/
structure StructDecomp_RepairedWidth
    (Q : ℕ) (Δ_f Δ_high Δ_term Δ_bdry : ℕ → ℂ)
    (κ' κ_star θ₁ : ℝ) where
  hκ'_pos : 0 < κ'
  hκ'_le_star : κ' ≤ κ_star
  hκ'_le_subA : κ' ≤ θ₁ / 100
  decomp : ∀ q ∈ Finset.Icc 1 Q, Δ_f q = Δ_high q + Δ_term q + Δ_bdry q

/-- Upstream high-frequency discrepancy bound (`prop:high-full`, waits on ND-LEAN-901). -/
structure PropHighFull_Input (Q : ℕ) (lam : ℕ → ℂ) (Δ_high : ℕ → ℂ) (E_high : ℝ) where
  bound : (∑ q ∈ Finset.Icc 1 Q, ‖lam q‖ * ‖Δ_high q‖) ≤ E_high

/-- Upstream terminal end-block discrepancy bound (`prop:term-full`, Steps 2-3 + Subcase A
    closed by Q11757_TermFullSteps23SubcaseA + Q11757_DivisorAndLargeSieve). -/
structure PropTermFull_Input (Q : ℕ) (lam : ℕ → ℂ) (Δ_term : ℕ → ℂ) (E_term : ℝ) where
  bound : (∑ q ∈ Finset.Icc 1 Q, ‖lam q‖ * ‖Δ_term q‖) ≤ E_term

/-- Non-circular assembly for P1 `thm:main-unified (b1),(b2),(b3)` (replacing refuted PT-LEAN-059):
    Combines three genuinely distinct upstream pieces (`StructDecomp_RepairedWidth`,
    `PropHighFull_Input`, `PropTermFull_Input`) plus boundary error `E_bdry` into the full
    weighted level-of-distribution discrepancy bound. -/
theorem thm_main_unified_b1_b3_from_decomp
    (Q : ℕ) (lam Δ_f Δ_high Δ_term Δ_bdry : ℕ → ℂ)
    (κ' κ_star θ₁ E_high E_term E_bdry : ℝ)
    (hSD : StructDecomp_RepairedWidth Q Δ_f Δ_high Δ_term Δ_bdry κ' κ_star θ₁)
    (hHigh : PropHighFull_Input Q lam Δ_high E_high)
    (hTerm : PropTermFull_Input Q lam Δ_term E_term)
    (hBdry : (∑ q ∈ Finset.Icc 1 Q, ‖lam q‖ * ‖Δ_bdry q‖) ≤ E_bdry) :
    (∑ q ∈ Finset.Icc 1 Q, ‖lam q‖ * ‖Δ_f q‖) ≤ E_high + E_term + E_bdry := by
  have hpoint : ∀ q ∈ Finset.Icc 1 Q,
      ‖lam q‖ * ‖Δ_f q‖ ≤
        ‖lam q‖ * ‖Δ_high q‖ + ‖lam q‖ * ‖Δ_term q‖ + ‖lam q‖ * ‖Δ_bdry q‖ := by
    intro q hq
    rw [hSD.decomp q hq]
    have htri : ‖Δ_high q + Δ_term q + Δ_bdry q‖ ≤ ‖Δ_high q‖ + ‖Δ_term q‖ + ‖Δ_bdry q‖ :=
      le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
    have hmul := mul_le_mul_of_nonneg_left htri (norm_nonneg (lam q))
    linarith
  calc
    (∑ q ∈ Finset.Icc 1 Q, ‖lam q‖ * ‖Δ_f q‖)
        ≤ ∑ q ∈ Finset.Icc 1 Q,
            (‖lam q‖ * ‖Δ_high q‖ + ‖lam q‖ * ‖Δ_term q‖ + ‖lam q‖ * ‖Δ_bdry q‖) :=
          Finset.sum_le_sum hpoint
    _ = (∑ q ∈ Finset.Icc 1 Q, ‖lam q‖ * ‖Δ_high q‖) +
        (∑ q ∈ Finset.Icc 1 Q, ‖lam q‖ * ‖Δ_term q‖) +
        (∑ q ∈ Finset.Icc 1 Q, ‖lam q‖ * ‖Δ_bdry q‖) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ E_high + E_term + E_bdry :=
          add_le_add (add_le_add hHigh.bound hTerm.bound) hBdry

/-! ### 3. Non-Circular Assembly of P1 `thm:covering(P2)` (ND-LEAN-001) -/

/-- Non-circular P1 `thm:covering(P2)` prime-indicator discrepancy bound on a dyadic block [a, b]
    (2 ≤ a ≤ b), combining:
      - `vonMangoldt_to_prime_indicator_dyadic` (unconditional Appendix A Abel summation),
      - `thm:main` (main-term prime-sum discrepancy `E_main`, waits on ND-H1-028), and
      - `thm:main-unified (b1)-(b3)` (modulus-level discrepancy `E_b1b3`, waits on ND-LEAN-005). -/
theorem thm_covering_P2_from_b1_b3_and_main
    (f_prime f_pp : ℕ → ℂ) (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b)
    (E_main E_b1b3 E_pp : ℝ)
    (hE_main : 0 ≤ E_main) (hE_b1b3 : 0 ≤ E_b1b3) (hE_pp : 0 ≤ E_pp)
    (hΛ : ∀ k, a ≤ k → k ≤ b →
      ‖∑ n ∈ Finset.Icc a k, ((Real.log (n : ℝ) : ℂ) * f_prime n + f_pp n)‖ ≤ E_main + E_b1b3)
    (hpp : ∀ k, a ≤ k → k ≤ b → ‖∑ n ∈ Finset.Icc a k, f_pp n‖ ≤ E_pp) :
    ‖∑ n ∈ Finset.Icc a b, f_prime n‖ ≤ (E_main + E_b1b3 + E_pp) / Real.log (a : ℝ) :=
  vonMangoldt_to_prime_indicator_dyadic f_prime f_pp a b ha hab
    (E_main + E_b1b3) E_pp (add_nonneg hE_main hE_b1b3) hE_pp hΛ hpp

end Intake.Q11757
