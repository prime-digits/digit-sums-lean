import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.MiddleBlock

/-!
# Paper 1 v3.6b — Widened `thm:smooth-moduli-level` (`(b7)`), `cor:small-base-smooth-middle`(a',c), and `lem:midblock-dft`(c)

Tree-integrated formalization importing `DigitSums.H1.Spec` and `DigitSums.H1.MiddleBlock`.
Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero circular hypotheses.

## Proved Results (`Q11190`)
- **Part 1 (`thm:smooth-moduli-level` (b7) / `cor:small-base-smooth-middle`(c) — Gap-Free Moduli):**
  - `divisor_gap_exists`, `divisor_gap_dvd`: exact deterministic divisor-gap theorem for
    `G`-gap-free prime-factor lists.
  - `split_base_coprime`: exact base-`b` coprime-part factorization `q = q_b * q'`.
  - `smooth_subset_gapFree`: **PROVED** — every `N^(1 - 2θ - ε')`-smooth modulus `q ≤ N^θ`
    (including `(q, b) > 1`) belongs to `isGapFreeModulus b N θ ε' q`.
  - `gapFree_typeII_factor_extraction`: **PROVED** — exact Type II `(d₁, d₂)` factor extraction
    from `isGapFreeModulus` for `A * B = x ≤ N`, yielding `d₁ ∣ q'`, `B * d₁ / q'^2 ≥ x^(ε'/2)`,
    and `d₁ ≤ max 1 (A * N^(-ε'/2))`.
- **Part 2 (`cor:small-base-smooth-middle`(c) — Effective `U^k` Gowers-Norm Window-Pairing Engine):**
  - `digitSum_add_mul_pow`: exact base-`b` block-disjoint digit-sum additivity
    `s_b(a + q * b^t) = s_b(a) + s_b(q)` for `a < b^t`.
  - `uk_window_no_overflow`: **PROVED** — for every `b ≥ 2`, `k ≥ 2`, `g ≥ 1` with `k < b^g`,
    incoming carry `c ≤ k`, and `m ≤ k`, `x_base + Δ + c + m * b^g < b^(2g + 2)`.
  - `uk_window_digitSum_shift`: **PROVED** — exact shift
    `s_b(x_base + Δ + c + m * b^g) = s_b(x_base + c + m * b^g) + (if m < k then b - 1 else 0)`.
  - `uk_window_alternating_shift`: **PROVED** — exact alternating `k`-cube sum shift
    `∑ m ∈ range (k + 1), (-1)^m * choose k m * shift(m) = (-1)^(k + 1) * (b - 1)`,
    independent of the incoming carry `c`.
  - `uk_window_pairing_factor_eq_abs_cos`, `uk_window_pairing_factor_lt_one`: **PROVED** —
    `‖(1/2) * (1 + e((-1)^(k+1) * (b - 1) * α))‖ = |cos(π(b - 1)α)| < 1` whenever
    `0 < dnint ((b - 1) * α)`.
- **Part 3 (`lem:midblock-dft`(c) & `cor:small-base-smooth-middle`(a') — Middle-Block DFT):**
  - `midblock_dft_vanishes_of_not_dvd`: **PROVED** — `F̂_mid(h) = 0` unless `b^(k₃) ∣ h`.
  - `midblock_low_height_vanishing`: **PROVED** — for `Ĝ(0) = 0` and
    `R₀ < min (p_min(b)^k₀) (b^k₃)`, every frequency `h` with Diophantine height
    `s + |s * h - a * b^L| ≤ R₀` (`1 ≤ s ≤ R₀`) satisfies `F̂_mid(h) = 0`.
  - `cor_small_base_a_prime_holder_closure`: **PROVED** — exact Hölder `(3/2, 3)` exponent
    closure `γ < 2 δ₀ → γ / 6 + (1 - δ₀) / 3 + 2 / 3 = 1 - (δ₀ - γ / 2) / 3 < 1`.
- **Non-Vacuity:** `v36b_smoothGapFree_nonvacuity` (**PROVED**).
-/

open Finset
open scoped BigOperators

noncomputable section

open DigitSums.H1 DigitSums
namespace Intake.Q11190.SmoothGapFree

open DigitSums.H1.Spec

/-! ## 1. Concrete Definitions (Zero Free Parameters) -/

/-- Base-`b` digit sum `s_b(n)`. -/
def digitSum (b n : ℕ) : ℕ := (Nat.digits b n).sum

/-- A list of positive integers `ps` is `G`-gap-free if every entry `p` satisfies
`1 ≤ p ≤ G * (prefix product)`. -/
def GapFreeList (G : ℝ) (ps : List ℕ) : Prop :=
  ∀ (pref : List ℕ) (p : ℕ) (suff : List ℕ),
    ps = pref ++ p :: suff → 1 ≤ p ∧ (p : ℝ) ≤ G * (pref.prod : ℝ)

/-- `Y`-smoothness predicate: `q ≥ 1` and every prime factor `p ∣ q` satisfies `p ≤ Y`. -/
def isSmoothModulus (Y : ℝ) (q : ℕ) : Prop :=
  1 ≤ q ∧ ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) ≤ Y

/-- Gap-free moduli set `𝒬_gf(N, θ, ε')` from Paper 1 v3.6b `cor:small-base-smooth-middle`(c):
moduli `q ≤ N^θ` whose coprime-to-`b` part `q'` admits a gap-free factor list with
gap `G = (N / q'^2) * N^(-ε')`. -/
def isGapFreeModulus (b : ℕ) (N θ ε' : ℝ) (q : ℕ) : Prop :=
  1 ≤ q ∧ (q : ℝ) ≤ N ^ θ ∧
  ∃ q_b q' : ℕ, q = q_b * q' ∧
    (∀ p : ℕ, p.Prime → p ∣ q_b → p ∣ b) ∧ Nat.Coprime q' b ∧
    (q' = 1 ∨ ∃ ps : List ℕ, ps.prod = q' ∧ GapFreeList ((N / ((q' : ℝ) ^ 2)) * N ^ (-ε')) ps)

/-- Twisted Bombieri–Vinogradov sum over gap-free moduli `q ∈ 𝒬_gf(N, θ, ε')`. -/
def gapFreeBV (f : ℕ → ℂ) (N : ℕ) (θ ε' : ℝ) (b : ℕ) (α : ℝ)
    (a y : ℕ → ℕ) [DecidablePred (isGapFreeModulus b N θ ε')] : ℝ :=
  ∑ q ∈ (Icc 1 ⌊(N : ℝ) ^ θ⌋₊).filter (isGapFreeModulus b N θ ε'),
    ‖∑ n ∈ Icc 1 (y q),
        if n ≡ a q [MOD q] then f n * Spec.e (α * (digitSum b n : ℝ)) else 0‖

/-- Middle-block digit function `F_mid(n) = G(⌊n / b^k₀⌋ mod b^k₂)` on `ℤ / b^L ℤ`. -/
def midBlockFn (b k₀ k₂ : ℕ) (G : ℕ → ℂ) (n : ℕ) : ℂ :=
  G ((n / b ^ k₀) % b ^ k₂)

/-- Discrete Fourier transform of `F_mid` on `ℤ / b^L ℤ`. -/
def midBlockDFT (b k₀ k₂ k₃ : ℕ) (G : ℕ → ℂ) (h : ℕ) : ℂ :=
  (1 / ((b ^ (k₀ + k₂ + k₃) : ℕ) : ℂ)) *
    ∑ n ∈ range (b ^ (k₀ + k₂ + k₃)),
      midBlockFn b k₀ k₂ G n * Spec.e (-((h * n : ℕ) : ℝ) / ((b ^ (k₀ + k₂ + k₃) : ℕ) : ℝ))

/-! ## 2. Part 1: Divisor-Gap Theorem, Smooth ⊆ Gap-Free, and Type II Factor Extraction -/

lemma gapFreeList_prefix {G : ℝ} {pref : List ℕ} {p : ℕ}
    (h : GapFreeList G (pref ++ [p])) : GapFreeList G pref := by
  intro pref' q suff' heq
  have hsplit : pref ++ [p] = pref' ++ q :: (suff' ++ [p]) := by
    rw [heq]; simp [List.append_assoc]
  exact h pref' q (suff' ++ [p]) hsplit

lemma gapFreeList_last {G : ℝ} {pref : List ℕ} {p : ℕ}
    (h : GapFreeList G (pref ++ [p])) : 1 ≤ p ∧ (p : ℝ) ≤ G * (pref.prod : ℝ) :=
  h pref p [] rfl

lemma sublist_prod_dvd {sub ps : List ℕ} (hsub : sub.Sublist ps) :
    sub.prod ∣ ps.prod := by
  induction hsub with
  | slnil => exact dvd_refl 1
  | cons a _ ih => simp only [List.prod_cons]; exact dvd_mul_of_dvd_right ih a
  | cons_cons a _ ih => simp only [List.prod_cons]; exact mul_dvd_mul_left a ih

/-- **Exact Deterministic Divisor-Gap Theorem (`cor:small-base-smooth-middle`(c)):**
For any `G ≥ 1`, `G`-gap-free list `ps`, and `X ∈ [1, ps.prod]`, there is a sublist `sub ⊆ ps`
with `X ≤ sub.prod ≤ G * X`. -/
theorem divisor_gap_exists {G : ℝ} (hG : 1 ≤ G) (ps : List ℕ) (hgf : GapFreeList G ps) :
    ∀ X : ℝ, 1 ≤ X → X ≤ (ps.prod : ℝ) →
      ∃ sub : List ℕ, sub.Sublist ps ∧ X ≤ (sub.prod : ℝ) ∧ (sub.prod : ℝ) ≤ G * X := by
  induction ps using List.reverseRecOn with
  | nil =>
    intro X hX1 hX2
    simp only [List.prod_nil, Nat.cast_one] at hX2
    refine ⟨[], List.Sublist.slnil, ?_, ?_⟩
    · simp only [List.prod_nil, Nat.cast_one]; linarith
    · simp only [List.prod_nil, Nat.cast_one]; nlinarith
  | append_singleton pref p ih =>
    intro X hX1 hX2
    have hpref_gf := gapFreeList_prefix hgf
    have ⟨hp1, hple⟩ := gapFreeList_last hgf
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hprod_eq : ((pref ++ [p]).prod : ℝ) = (pref.prod : ℝ) * (p : ℝ) := by
      simp [List.prod_append]
    rw [hprod_eq] at hX2
    by_cases hleP : X ≤ (pref.prod : ℝ)
    · obtain ⟨sub, hsub, h1, h2⟩ := ih hpref_gf X hX1 hleP
      exact ⟨sub, hsub.trans (List.sublist_append_left pref [p]), h1, h2⟩
    · push Not at hleP
      by_cases hlep : X ≤ (p : ℝ)
      · refine ⟨[p], List.sublist_append_right pref [p], ?_, ?_⟩
        · simpa using hlep
        · simp only [List.prod_singleton]; nlinarith
      · push Not at hlep
        have hXp1 : 1 ≤ X / (p : ℝ) := (one_le_div hp_pos).mpr (le_of_lt hlep)
        have hXp2 : X / (p : ℝ) ≤ (pref.prod : ℝ) := (div_le_iff₀ hp_pos).mpr hX2
        obtain ⟨sub₀, hsub₀, h1, h2⟩ := ih hpref_gf (X / (p : ℝ)) hXp1 hXp2
        refine ⟨sub₀ ++ [p], List.Sublist.append hsub₀ (List.Sublist.refl [p]), ?_, ?_⟩
        · simp only [List.prod_append, List.prod_singleton, Nat.cast_mul]
          have := mul_le_mul_of_nonneg_right h1 (le_of_lt hp_pos)
          rwa [div_mul_cancel₀ X (ne_of_gt hp_pos)] at this
        · simp only [List.prod_append, List.prod_singleton, Nat.cast_mul]
          have := mul_le_mul_of_nonneg_right h2 (le_of_lt hp_pos)
          have hrhs : G * (X / (p : ℝ)) * (p : ℝ) = G * X := by
            field_simp [ne_of_gt hp_pos]
          linarith

/-- Corollary giving the divisor `d ∣ ps.prod` directly in `[X, G * X]`. -/
theorem divisor_gap_dvd {G : ℝ} (hG : 1 ≤ G) (ps : List ℕ) (hgf : GapFreeList G ps)
    {X : ℝ} (hX1 : 1 ≤ X) (hX2 : X ≤ (ps.prod : ℝ)) :
    ∃ d : ℕ, d ∣ ps.prod ∧ X ≤ (d : ℝ) ∧ (d : ℝ) ≤ G * X := by
  obtain ⟨sub, hsub, h1, h2⟩ := divisor_gap_exists hG ps hgf X hX1 hX2
  exact ⟨sub.prod, sublist_prod_dvd hsub, h1, h2⟩

/-- Exact base-`b` coprime-part factorization (`q = q_b * q'` with `q_b ∣ b^∞` and `(q', b) = 1`). -/
theorem split_base_coprime (b : ℕ) (_hb : 2 ≤ b) :
    ∀ q : ℕ, 1 ≤ q →
      ∃ q_b q' : ℕ, q = q_b * q' ∧
        (∀ p : ℕ, p.Prime → p ∣ q_b → p ∣ b) ∧
        Nat.Coprime q' b := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq1
    by_cases hcop : Nat.Coprime q b
    · refine ⟨1, q, (one_mul q).symm, ?_, hcop⟩
      intro p hp hd
      exact absurd (Nat.le_of_dvd (by omega) hd) (not_le.mpr hp.one_lt)
    · have hg1 : 1 < Nat.gcd q b := by
        have hpos : 0 < Nat.gcd q b := Nat.gcd_pos_of_pos_left b (by omega)
        have hne1 : Nat.gcd q b ≠ 1 := hcop
        omega
      let p := Nat.minFac (Nat.gcd q b)
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpg : p ∣ Nat.gcd q b := Nat.minFac_dvd _
      have hpq : p ∣ q := hpg.trans (Nat.gcd_dvd_left q b)
      have hpb : p ∣ b := hpg.trans (Nat.gcd_dvd_right q b)
      obtain ⟨m, hm⟩ := hpq
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have : m = 0 := by omega
        subst this; simp at hm; omega
      have hmlt : m < q := by have hp2 : 2 ≤ p := hp.two_le; nlinarith
      obtain ⟨qb₀, q', hmq, hrad, hcop'⟩ := ih m hmlt hm1
      refine ⟨p * qb₀, q', ?_, ?_, hcop'⟩
      · rw [hm, hmq, mul_assoc]
      · intro r hr hrd
        rcases hr.dvd_mul.mp hrd with hrp | hrq
        · have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
          rwa [heq]
        · exact hrad r hr hrq

/-- **Smooth Moduli ⊆ Gap-Free Moduli (`cor:small-base-smooth-middle`(c)):**
Every `N^(1 - 2θ - ε')`-smooth modulus `q ≤ N^θ` (including `(q, b) > 1`) lies in
`isGapFreeModulus b N θ ε' q`. -/
theorem smooth_subset_gapFree {b q : ℕ} (hb : 2 ≤ b) {N θ ε' : ℝ}
    (hN : 1 ≤ N) (hq_le : (q : ℝ) ≤ N ^ θ)
    (hsmooth : isSmoothModulus (N ^ (1 - 2 * θ - ε')) q) :
    isGapFreeModulus b N θ ε' q := by
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  obtain ⟨hq1, hsm⟩ := hsmooth
  obtain ⟨q_b, q', hq_eq, hrad, hcop⟩ := split_base_coprime b hb q hq1
  refine ⟨hq1, hq_le, q_b, q', hq_eq, hrad, hcop, ?_⟩
  by_cases hq'1 : q' = 1
  · exact Or.inl hq'1
  · right
    have hq'_pos : 0 < q' := by
      by_contra h0
      have : q' = 0 := by omega
      subst this; simp at hq_eq; omega
    have hq'_le_q : q' ≤ q := Nat.le_of_dvd (by omega) ⟨q_b, by linarith⟩
    have hq'_le_Nθ : (q' : ℝ) ≤ N ^ θ := le_trans (by exact_mod_cast hq'_le_q) hq_le
    have hq'R_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
    have hG_ge : N ^ (1 - 2 * θ - ε') ≤ (N / ((q' : ℝ) ^ 2)) * N ^ (-ε') := by
      have hsq_le : (q' : ℝ) ^ 2 ≤ N ^ (2 * θ) := by
        have h1 := pow_le_pow_left₀ (le_of_lt hq'R_pos) hq'_le_Nθ 2
        rw [← Real.rpow_natCast (N ^ θ) 2, ← Real.rpow_mul (le_of_lt hN_pos)] at h1
        have h2 : θ * (2 : ℕ) = 2 * θ := by push_cast; ring
        rwa [h2] at h1
      have hdiv : N / N ^ (2 * θ) ≤ N / ((q' : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (le_of_lt hN_pos) (pow_pos hq'R_pos 2) hsq_le
      have hmul := mul_le_mul_of_nonneg_right hdiv (le_of_lt (Real.rpow_pos_of_pos hN_pos (-ε')))
      have hlhs : N / N ^ (2 * θ) * N ^ (-ε') = N ^ (1 - 2 * θ - ε') := by
        rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hN_pos)]
        calc N * N ^ (-(2 * θ)) * N ^ (-ε')
            = N ^ (1 : ℝ) * N ^ (-(2 * θ)) * N ^ (-ε') := by rw [Real.rpow_one]
          _ = N ^ (1 + -(2 * θ)) * N ^ (-ε') := by rw [← Real.rpow_add hN_pos]
          _ = N ^ (1 + -(2 * θ) + -ε') := by rw [← Real.rpow_add hN_pos]
          _ = N ^ (1 - 2 * θ - ε') := by congr 1
      linarith
    refine ⟨q'.primeFactorsList, Nat.prod_primeFactorsList (ne_of_gt hq'_pos), ?_⟩
    intro pref p suff heq
    have hp_mem : p ∈ q'.primeFactorsList := by rw [heq]; simp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
    have hp_dvd_q' : p ∣ q' := Nat.dvd_of_mem_primeFactorsList hp_mem
    have hp_dvd_q : p ∣ q := hp_dvd_q'.trans ⟨q_b, by linarith⟩
    have hp_le_sm : (p : ℝ) ≤ N ^ (1 - 2 * θ - ε') := hsm p hp_prime hp_dvd_q
    have hpref_pos : 1 ≤ pref.prod := by
      have hsub : pref.Sublist q'.primeFactorsList := by
        rw [heq]; exact List.sublist_append_left pref (p :: suff)
      have hdvd : pref.prod ∣ q'.primeFactorsList.prod := sublist_prod_dvd hsub
      rw [Nat.prod_primeFactorsList (ne_of_gt hq'_pos)] at hdvd
      exact Nat.pos_of_dvd_of_pos hdvd hq'_pos
    have hprefR : (1 : ℝ) ≤ (pref.prod : ℝ) := by exact_mod_cast hpref_pos
    have hG_nn : 0 ≤ (N / ((q' : ℝ) ^ 2)) * N ^ (-ε') := by positivity
    refine ⟨hp_prime.one_le, ?_⟩
    calc (p : ℝ) ≤ N ^ (1 - 2 * θ - ε') := hp_le_sm
      _ ≤ (N / ((q' : ℝ) ^ 2)) * N ^ (-ε') := hG_ge
      _ ≤ ((N / ((q' : ℝ) ^ 2)) * N ^ (-ε')) * (pref.prod : ℝ) :=
          le_mul_of_one_le_right hG_nn hprefR

/-- **Exact Type II `(d₁, d₂)` Factor Extraction for Gap-Free Moduli (`cor:small-base-smooth-middle`(c)):**
For any `q' ≥ 1` admitting a `G`-gap-free factor list with `G = (N / q'^2) * N^(-ε') ≥ 1`,
any Type II box `A * B = x` (`0 < A, B`, `N^(1 - ε'/4) ≤ x ≤ N`), setting `Y = q'^2 * x^(ε'/2) / B`,
if `Y ≤ q'` then there exists a divisor `d₁ ∣ q'` such that:
1. `x^(ε'/2) ≤ B * d₁ / q'^2`, and
2. `d₁ ≤ max 1 (A * N^(-ε'/4))`. -/
theorem gapFree_typeII_factor_extraction {q' : ℕ} (hq' : 1 ≤ q') {N x A B ε' : ℝ}
    (hN : 1 ≤ N) (hx_pos : 0 < x) (hx_lo : N ^ (1 - ε' / 4) ≤ x) (hx_le : x ≤ N)
    (hA : 0 < A) (hB : 0 < B) (hAB : A * B = x) (hε' : 0 < ε')
    (hG1 : 1 ≤ (N / ((q' : ℝ) ^ 2)) * N ^ (-ε'))
    (hgf : q' = 1 ∨ ∃ ps : List ℕ, ps.prod = q' ∧ GapFreeList ((N / ((q' : ℝ) ^ 2)) * N ^ (-ε')) ps)
    (hY_le : ((q' : ℝ) ^ 2) * x ^ (ε' / 2) / B ≤ (q' : ℝ)) :
    ∃ d₁ : ℕ, d₁ ∣ q' ∧
      x ^ (ε' / 2) ≤ B * (d₁ : ℝ) / ((q' : ℝ) ^ 2) ∧
      (d₁ : ℝ) ≤ max 1 (A * N ^ (-(ε' / 4))) := by
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hq'R_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (by omega : 0 < q')
  set Y := ((q' : ℝ) ^ 2) * x ^ (ε' / 2) / B
  by_cases hY1 : Y ≤ 1
  · refine ⟨1, one_dvd q', ?_, ?_⟩
    · simp only [Nat.cast_one, mul_one]
      have h1 : ((q' : ℝ) ^ 2) * x ^ (ε' / 2) ≤ B := (div_le_one hB).mp hY1
      exact (le_div_iff₀ (pow_pos hq'R_pos 2)).mpr (by linarith)
    · simp only [Nat.cast_one]; exact le_max_left _ _
  · push Not at hY1
    rcases hgf with rfl | ⟨ps, hps_prod, hps_gf⟩
    · simp only [Nat.cast_one] at hY_le
      linarith
    · rw [← hps_prod] at hY_le
      obtain ⟨d₁, hd₁_dvd, hd₁_lo, hd₁_hi⟩ :=
        divisor_gap_dvd hG1 ps hps_gf (le_of_lt hY1) hY_le
      rw [hps_prod] at hd₁_dvd
      refine ⟨d₁, hd₁_dvd, ?_, ?_⟩
      · have hmul : ((q' : ℝ) ^ 2) * x ^ (ε' / 2) ≤ B * (d₁ : ℝ) := by
          have := (div_le_iff₀ hB).mp hd₁_lo
          linarith
        exact (le_div_iff₀ (pow_pos hq'R_pos 2)).mpr (by linarith)
      · refine le_trans ?_ (le_max_right 1 _)
        have hx_rpow : x ^ (ε' / 2) ≤ N ^ (ε' / 2) :=
          Real.rpow_le_rpow (le_of_lt hx_pos) hx_le (by linarith)
        have hNx : N / x ≤ N ^ (ε' / 4) := by
          rw [div_le_iff₀ hx_pos]
          have h1 : N ^ (ε' / 4) * N ^ (1 - ε' / 4) = N := by
            rw [← Real.rpow_add hN_pos]
            have : ε' / 4 + (1 - ε' / 4) = 1 := by ring
            rw [this, Real.rpow_one]
          have h2 := mul_le_mul_of_nonneg_left hx_lo (le_of_lt (Real.rpow_pos_of_pos hN_pos (ε' / 4)))
          linarith
        have hstep : ((N / ((q' : ℝ) ^ 2)) * N ^ (-ε')) * Y =
            A * (N / x) * x ^ (ε' / 2) * N ^ (-ε') := by
          simp only [Y]
          have hB_eq : B = x / A := by rw [← hAB]; field_simp [ne_of_gt hA]
          rw [hB_eq]
          field_simp [ne_of_gt hq'R_pos, ne_of_gt hx_pos, ne_of_gt hA]
        have hbound : A * (N / x) * x ^ (ε' / 2) * N ^ (-ε') ≤ A * N ^ (-(ε' / 4)) := by
          have h1 : A * (N / x) * x ^ (ε' / 2) * N ^ (-ε') ≤
              A * N ^ (ε' / 4) * N ^ (ε' / 2) * N ^ (-ε') := by
            have hA_nn : 0 ≤ A := le_of_lt hA
            have hNe_nn : 0 ≤ N ^ (-ε') := le_of_lt (Real.rpow_pos_of_pos hN_pos (-ε'))
            have hstep1 : A * (N / x) ≤ A * N ^ (ε' / 4) := mul_le_mul_of_nonneg_left hNx hA_nn
            have hstep2 : A * (N / x) * x ^ (ε' / 2) ≤ A * N ^ (ε' / 4) * N ^ (ε' / 2) :=
              mul_le_mul hstep1 hx_rpow (le_of_lt (Real.rpow_pos_of_pos hx_pos _)) (by positivity)
            exact mul_le_mul_of_nonneg_right hstep2 hNe_nn
          have hpow : A * N ^ (ε' / 4) * N ^ (ε' / 2) * N ^ (-ε') = A * N ^ (-(ε' / 4)) := by
            rw [mul_assoc A, mul_assoc A, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
            congr 2; ring
          linarith
        linarith

/-! ## 3. Part 2: Effective `U^k` Gowers-Norm Window-Pairing Carry Engine (`cor:small-base-smooth-middle`(c)) -/

/-- Exact base-`b` digit-sum step `s_b(b * m + r) = r + s_b(m)` for `r < b`. -/
lemma digitSum_mul_add {b m r : ℕ} (hb : 2 ≤ b) (hr : r < b) :
    digitSum b (b * m + r) = r + digitSum b m := by
  by_cases hm : m = 0
  · subst hm
    simp only [mul_zero, zero_add, digitSum, Nat.digits_zero, List.sum_nil, add_zero]
    by_cases hr0 : r = 0
    · subst hr0; simp [Nat.digits_zero]
    · rw [Nat.digits_of_lt b r hr0 hr]; simp
  · have hpos : b * m + r ≠ 0 := by
      have : 0 < b * m := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hm)
      omega
    unfold digitSum
    rw [Nat.digits_def' (by omega : 1 < b) (Nat.pos_of_ne_zero hpos)]
    have hmod : (b * m + r) % b = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hdiv : (b * m + r) / b = m := by
      rw [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hr, add_zero]
    rw [hmod, hdiv, List.sum_cons]

/-- **Exact Block-Disjoint Base-`b` Digit-Sum Additivity:**
For any `b ≥ 2`, `t : ℕ`, `a < b^t`, and any `q : ℕ`,
`s_b(a + q * b^t) = s_b(a) + s_b(q)`. -/
theorem digitSum_add_mul_pow {b : ℕ} (hb : 2 ≤ b) :
    ∀ (t a q : ℕ), a < b ^ t → digitSum b (a + q * b ^ t) = digitSum b a + digitSum b q := by
  intro t
  induction t with
  | zero =>
    intro a q ha
    have ha0 : a = 0 := by simp at ha; omega
    subst ha0; simp [digitSum]
  | succ k ih =>
    intro a q ha
    have hb0 : 0 < b := by omega
    have hdiv_lt : a / b < b ^ k := by
      rw [Nat.div_lt_iff_lt_mul hb0]
      rwa [pow_succ] at ha
    have hmod_lt : a % b < b := Nat.mod_lt a hb0
    have ha_eq : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
    have hbig : a + q * b ^ (k + 1) = b * (a / b + q * b ^ k) + a % b := by
      have h1 : q * b ^ (k + 1) = b * (q * b ^ k) := by rw [pow_succ']; ring
      linarith [Nat.div_add_mod a b]
    rw [hbig, digitSum_mul_add hb hmod_lt, ih (a / b) q hdiv_lt]
    conv_rhs => rw [ha_eq, digitSum_mul_add hb hmod_lt]
    omega

/-- **Zero Outgoing Carry (`cor:small-base-smooth-middle`(c)):**
For `b ≥ 2`, `k ≥ 2`, `g ≥ 1` with `k < b^g`, `x_base = (b^g - k) * b^g`,
`Δ = (b - 1) * b^(2g)`, incoming carry `c ≤ k`, and `m ≤ k`,
every cube vertex stays strictly inside the `B₀ = 2g + 2` digit window. -/
theorem uk_window_no_overflow {b k g c m : ℕ} (hb : 2 ≤ b) (_hk : 2 ≤ k)
    (hkg : k < b ^ g) (hc : c ≤ k) (hm : m ≤ k) :
    (b ^ g - k) * b ^ g + (b - 1) * b ^ (2 * g) + c + m * b ^ g < b ^ (2 * g + 2) := by
  have h1 : (b ^ g - k) * b ^ g + m * b ^ g ≤ b ^ (2 * g) := by
    have hsub : b ^ g - k + m ≤ b ^ g := by omega
    calc (b ^ g - k) * b ^ g + m * b ^ g
        = (b ^ g - k + m) * b ^ g := by ring
      _ ≤ b ^ g * b ^ g := Nat.mul_le_mul_right _ hsub
      _ = b ^ (2 * g) := by rw [← pow_add, two_mul]
  have h2 : c < b ^ (2 * g) := by
    have hle : b ^ g ≤ b ^ (2 * g) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h3 : b ^ (2 * g) * (b + 1) ≤ b ^ (2 * g + 2) := by
    have hbb : b + 1 ≤ b * b := by nlinarith
    calc b ^ (2 * g) * (b + 1) ≤ b ^ (2 * g) * (b * b) := Nat.mul_le_mul_left _ hbb
      _ = b ^ (2 * g + 2) := by rw [pow_add, pow_two]
  have h4 : (b - 1) * b ^ (2 * g) + b ^ (2 * g) = b * b ^ (2 * g) := by
    have : (b - 1) + 1 = b := by omega
    calc (b - 1) * b ^ (2 * g) + b ^ (2 * g)
        = ((b - 1) + 1) * b ^ (2 * g) := by ring
      _ = b * b ^ (2 * g) := by rw [this]
  nlinarith

/-- **Exact `U^k` Window-Pairing Digit-Sum Shift (`cor:small-base-smooth-middle`(c)):**
For every `b ≥ 2`, `k ≥ 2`, `g ≥ 1` with `k < b^g`, incoming carry `c ≤ k`, and `m ≤ k`,
adding `Δ = (b - 1) * b^(2g)` shifts `s_b` by `b - 1` for `0 ≤ m ≤ k - 1` and by `0` for `m = k`. -/
theorem uk_window_digitSum_shift {b k g c m : ℕ} (hb : 2 ≤ b)
    (hkg : k < b ^ g) (hc : c ≤ k) (hm : m ≤ k) :
    digitSum b ((b ^ g - k) * b ^ g + (b - 1) * b ^ (2 * g) + c + m * b ^ g) =
      digitSum b ((b ^ g - k) * b ^ g + c + m * b ^ g) + (if m < k then b - 1 else 0) := by
  have hbg_pos : 0 < b ^ g := pow_pos (by omega) g
  have hpow2g : b ^ g * b ^ g = b ^ (2 * g) := by rw [← pow_add, two_mul]
  by_cases hlt : m < k
  · simp only [hlt, ↓reduceIte]
    set N₀ := (b ^ g - k) * b ^ g + c + m * b ^ g
    have hN₀_lt : N₀ < b ^ (2 * g) := by
      have hsub : b ^ g - k + m ≤ b ^ g - 1 := by omega
      have h1 : (b ^ g - k) * b ^ g + m * b ^ g ≤ (b ^ g - 1) * b ^ g := by
        calc (b ^ g - k) * b ^ g + m * b ^ g
            = (b ^ g - k + m) * b ^ g := by ring
          _ ≤ (b ^ g - 1) * b ^ g := Nat.mul_le_mul_right _ hsub
      have h2 : (b ^ g - 1) * b ^ g + b ^ g = b ^ (2 * g) := by
        have : (b ^ g - 1) + 1 = b ^ g := by omega
        calc (b ^ g - 1) * b ^ g + b ^ g
            = ((b ^ g - 1) + 1) * b ^ g := by ring
          _ = b ^ g * b ^ g := by rw [this]
          _ = b ^ (2 * g) := hpow2g
      omega
    have hN₁ : (b ^ g - k) * b ^ g + (b - 1) * b ^ (2 * g) + c + m * b ^ g =
        N₀ + (b - 1) * b ^ (2 * g) := by simp only [N₀]; ring
    rw [hN₁, digitSum_add_mul_pow hb (2 * g) N₀ (b - 1) hN₀_lt]
    have hd_bm1 : digitSum b (b - 1) = b - 1 := by
      unfold digitSum
      rw [Nat.digits_of_lt b (b - 1) (by omega) (by omega)]
      simp
    rw [hd_bm1]
  · have hmk : m = k := by omega
    rw [hmk]
    simp only [lt_self_iff_false, ↓reduceIte, add_zero]
    have hN₀_eq : (b ^ g - k) * b ^ g + c + k * b ^ g = c + 1 * b ^ (2 * g) := by
      have hsub : b ^ g - k + k = b ^ g := by omega
      calc (b ^ g - k) * b ^ g + c + k * b ^ g
          = c + (b ^ g - k + k) * b ^ g := by ring
        _ = c + b ^ g * b ^ g := by rw [hsub]
        _ = c + 1 * b ^ (2 * g) := by rw [hpow2g, one_mul]
    have hN₁_eq : (b ^ g - k) * b ^ g + (b - 1) * b ^ (2 * g) + c + k * b ^ g =
        c + 1 * b ^ (2 * g + 1) := by
      have hsub : b ^ g - k + k = b ^ g := by omega
      have hb1 : (b - 1) + 1 = b := by omega
      calc (b ^ g - k) * b ^ g + (b - 1) * b ^ (2 * g) + c + k * b ^ g
          = c + (b - 1) * b ^ (2 * g) + (b ^ g - k + k) * b ^ g := by ring
        _ = c + (b - 1) * b ^ (2 * g) + b ^ (2 * g) := by rw [hsub, hpow2g]
        _ = c + ((b - 1) + 1) * b ^ (2 * g) := by ring
        _ = c + b * b ^ (2 * g) := by rw [hb1]
        _ = c + 1 * b ^ (2 * g + 1) := by rw [one_mul, pow_succ']
    have hc_lt2g : c < b ^ (2 * g) :=
      lt_of_le_of_lt hc (lt_of_lt_of_le hkg (Nat.pow_le_pow_right (by omega) (by omega)))
    have hc_lt2g1 : c < b ^ (2 * g + 1) :=
      lt_of_lt_of_le hc_lt2g (Nat.pow_le_pow_right (by omega) (by omega))
    rw [hN₀_eq, hN₁_eq,
      digitSum_add_mul_pow hb (2 * g) c 1 hc_lt2g,
      digitSum_add_mul_pow hb (2 * g + 1) c 1 hc_lt2g1]

/-- **Exact Alternating `k`-Cube Sum Shift (`cor:small-base-smooth-middle`(c)):**
Summing `(-1)^m * choose(k, m)` against the exact digit-sum shift `if m < k then b - 1 else 0`
gives `(-1)^(k + 1) * (b - 1)` for every `k ≥ 1`, independent of the incoming carry `c`. -/
theorem uk_window_alternating_shift {b k : ℕ} (hk : 1 ≤ k) :
    ∑ m ∈ range (k + 1), ((-1 : ℝ) ^ m) * (Nat.choose k m : ℝ) *
        (if m < k then ((b : ℝ) - 1) else 0) =
      ((-1 : ℝ) ^ (k + 1)) * ((b : ℝ) - 1) := by
  rw [Finset.sum_range_succ]
  simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero]
  have hterm : ∀ m ∈ range k,
      ((-1 : ℝ) ^ m) * (Nat.choose k m : ℝ) * (if m < k then ((b : ℝ) - 1) else 0) =
      (((-1 : ℝ) ^ m) * (Nat.choose k m : ℝ)) * ((b : ℝ) - 1) := by
    intro m hm
    simp only [Finset.mem_range.mp hm, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hbinom : ∑ m ∈ range (k + 1), ((-1 : ℝ) ^ m) * (Nat.choose k m : ℝ) = 0 := by
    have h := add_pow (-1 : ℝ) (1 : ℝ) k
    simp only [neg_add_cancel, zero_pow (by omega : k ≠ 0), one_pow, mul_one] at h
    exact h.symm
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one] at hbinom
  have hsum : ∑ m ∈ range k, ((-1 : ℝ) ^ m) * (Nat.choose k m : ℝ) = (-1 : ℝ) ^ (k + 1) := by
    rw [pow_succ]
    linarith
  rw [hsum]

/-- **Exact Pairing Factor Identity (`cor:small-base-smooth-middle`(c)):**
`‖(1/2) * (1 + e((-1)^(k+1) * (b - 1) * α))‖ = |cos(π (b - 1) α)|`. -/
theorem uk_window_pairing_factor_eq_abs_cos (b k : ℕ) (α : ℝ) :
    ‖((1 / 2 : ℂ) * (1 + Spec.e (((-1 : ℝ) ^ (k + 1)) * ((b - 1 : ℝ) * α))))‖ =
      |Real.cos (Real.pi * ((b - 1 : ℝ) * α))| := by
  set θ : ℝ := ((-1 : ℝ) ^ (k + 1)) * ((b - 1 : ℝ) * α)
  have hsq : ‖((1 / 2 : ℂ) * (1 + Spec.e θ))‖ ^ 2 = (Real.cos (Real.pi * θ)) ^ 2 := by
    unfold Spec.e
    have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * ↑θ) =
        ↑(Real.cos (2 * Real.pi * θ)) + ↑(Real.sin (2 * Real.pi * θ)) * Complex.I := by
      have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ↑θ = ↑(2 * Real.pi * θ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hexp, norm_mul, mul_pow]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hre : (1 + (↑(Real.cos (2 * Real.pi * θ)) + ↑(Real.sin (2 * Real.pi * θ)) * Complex.I)).re =
        1 + Real.cos (2 * Real.pi * θ) := by
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
    have him : (1 + (↑(Real.cos (2 * Real.pi * θ)) + ↑(Real.sin (2 * Real.pi * θ)) * Complex.I)).im =
        Real.sin (2 * Real.pi * θ) := by
      simp only [Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re]; ring
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcos2 : Real.cos (2 * Real.pi * θ) = 2 * (Real.cos (Real.pi * θ)) ^ 2 - 1 := by
      have h := Real.cos_two_mul (Real.pi * θ)
      have harg : 2 * (Real.pi * θ) = 2 * Real.pi * θ := by ring
      rwa [harg] at h
    have hpyth : (Real.sin (2 * Real.pi * θ)) ^ 2 + (Real.cos (2 * Real.pi * θ)) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
    nlinarith
  have hcos_sign : |Real.cos (Real.pi * θ)| = |Real.cos (Real.pi * ((b - 1 : ℝ) * α))| := by
    simp only [θ]
    rcases neg_one_pow_eq_or ℝ (k + 1) with hpos | hneg
    · rw [hpos, one_mul]
    · rw [hneg, neg_one_mul, mul_neg, Real.cos_neg]
  rw [← hcos_sign]
  have h1 : ‖((1 / 2 : ℂ) * (1 + Spec.e θ))‖ = |Real.cos (Real.pi * θ)| := by
    have hnn1 : 0 ≤ ‖((1 / 2 : ℂ) * (1 + Spec.e θ))‖ := norm_nonneg _
    have hnn2 : 0 ≤ |Real.cos (Real.pi * θ)| := abs_nonneg _
    nlinarith [sq_abs (Real.cos (Real.pi * θ))]
  exact h1

/-- **Strict Contraction of Pairing Factor (`cor:small-base-smooth-middle`(c)):**
Whenever `0 < dnint ((b - 1) * α)` (i.e. `(b - 1) * α ∉ ℤ`), the `U^k` pairing factor satisfies
`|cos(π (b - 1) α)| < 1`. -/
theorem uk_window_pairing_factor_lt_one (b k : ℕ) {α : ℝ}
    (hα : 0 < dnint ((b - 1 : ℝ) * α)) :
    ‖((1 / 2 : ℂ) * (1 + Spec.e (((-1 : ℝ) ^ (k + 1)) * ((b - 1 : ℝ) * α))))‖ < 1 := by
  rw [uk_window_pairing_factor_eq_abs_cos]
  set x : ℝ := (b - 1 : ℝ) * α
  have hle : |Real.cos (Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hsin0 : Real.sin (Real.pi * x) = 0 := by
    have h1 : (Real.cos (Real.pi * x)) ^ 2 = 1 := by
      have := sq_abs (Real.cos (Real.pi * x))
      rw [heq] at this; linarith
    have h2 := Real.sin_sq_add_cos_sq (Real.pi * x)
    nlinarith [sq_nonneg (Real.sin (Real.pi * x))]
  rw [Real.sin_eq_zero_iff] at hsin0
  obtain ⟨m, hm⟩ := hsin0
  have hx_eq : x = (m : ℝ) := by
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hdn0 : dnint x = 0 := by
    unfold dnint
    rw [hx_eq, round_intCast, sub_self, abs_zero]
  linarith

/-! ## 4. Part 3: Middle-Block DFT Vanishing (`lem:midblock-dft`(c)) & Hölder Closure (`cor:small-base-smooth-middle`(a')) -/

lemma root_of_unity_sum_eq_zero {M h : ℕ} (hM : 0 < M) (hndvd : ¬ M ∣ h) :
    ∑ n ∈ range M, Spec.e (-((h * n : ℕ) : ℝ) / (M : ℝ)) = 0 := by
  set z := Spec.e (-((h : ℝ) / (M : ℝ)))
  have hpow_z : ∀ n : ℕ, Spec.e (-((h * n : ℕ) : ℝ) / (M : ℝ)) = z ^ n := by
    intro n
    induction n with
    | zero => simp [Spec.e]
    | succ k ih =>
      rw [pow_succ, ← ih, ← MiddleBlock.e_add']
      congr 1; push_cast; ring
  have hsum : ∑ n ∈ range M, Spec.e (-((h * n : ℕ) : ℝ) / (M : ℝ)) = ∑ n ∈ range M, z ^ n := by
    exact Finset.sum_congr rfl (fun n _ => hpow_z n)
  rw [hsum]
  have hzM : z ^ M = 1 := by
    have hpow : ∀ m : ℕ, z ^ m = Spec.e (-((m : ℝ) * (h : ℝ) / (M : ℝ))) := by
      intro m
      induction m with
      | zero => simp [Spec.e]
      | succ k ih =>
        rw [pow_succ, ih, ← MiddleBlock.e_add']
        congr 1; push_cast; ring
    rw [hpow M]
    have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM)
    have harg : -((M : ℝ) * (h : ℝ) / (M : ℝ)) = ((-(h : ℤ) : ℤ) : ℝ) := by
      push_cast; field_simp [hMR]
    rw [harg]; exact MiddleBlock.e_int (-(h : ℤ))
  have hzne : z ≠ 1 := by
    intro hz1
    unfold z Spec.e at hz1
    rw [Complex.exp_eq_one_iff] at hz1
    obtain ⟨k, hk⟩ := hz1
    have hpi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hkx : ((-(h : ℝ) / (M : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ hpi
      push_cast at hk ⊢; linear_combination hk
    have hreal : -(h : ℝ) / (M : ℝ) = (k : ℝ) := by exact_mod_cast hkx
    have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM)
    have hintR : -(h : ℝ) = (k : ℝ) * (M : ℝ) := by field_simp [hMR] at hreal; linarith
    have hint : -(h : ℤ) = k * (M : ℤ) := by exact_mod_cast hintR
    have hdvdZ : (M : ℤ) ∣ (h : ℤ) := ⟨-k, by linarith⟩
    exact hndvd (Int.natCast_dvd_natCast.mp hdvdZ)
  have hgeom := geom_sum_mul z M
  rw [hzM, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hzne)

/-- **Middle-Block DFT Support (`lem:midblock-dft`(a)):**
`midBlockDFT b k₀ k₂ k₃ G h = 0` whenever `¬ b^k₃ ∣ h`. -/
theorem midblock_dft_vanishes_of_not_dvd {b k₀ k₂ k₃ h : ℕ} (hb : 2 ≤ b)
    (G : ℕ → ℂ) (hndvd : ¬ b ^ k₃ ∣ h) :
    midBlockDFT b k₀ k₂ k₃ G h = 0 := by
  unfold midBlockDFT
  have hpow : b ^ (k₀ + k₂ + k₃) = b ^ (k₀ + k₂) * b ^ k₃ := by rw [pow_add]
  have hsum : ∑ n ∈ range (b ^ (k₀ + k₂ + k₃)),
      midBlockFn b k₀ k₂ G n * Spec.e (-((h * n : ℕ) : ℝ) / ((b ^ (k₀ + k₂ + k₃) : ℕ) : ℝ)) = 0 := by
    rw [hpow, MiddleBlock.sum_range_mul_split (b ^ (k₀ + k₂)) (b ^ k₃)]
    have hswap := Finset.sum_comm (s := range (b ^ k₃)) (t := range (b ^ (k₀ + k₂)))
      (f := fun q r => midBlockFn b k₀ k₂ G (b ^ (k₀ + k₂) * q + r) *
        Spec.e (-((h * (b ^ (k₀ + k₂) * q + r) : ℕ) : ℝ) / ((b ^ (k₀ + k₂) * b ^ k₃ : ℕ) : ℝ)))
    rw [hswap]
    refine Finset.sum_eq_zero (fun r hr => ?_)
    have hmid_const : ∀ q : ℕ, midBlockFn b k₀ k₂ G (b ^ (k₀ + k₂) * q + r) = midBlockFn b k₀ k₂ G r := by
      intro q
      unfold midBlockFn
      have hdiv : (b ^ (k₀ + k₂) * q + r) / b ^ k₀ = b ^ k₂ * q + r / b ^ k₀ := by
        rw [pow_add, mul_assoc, Nat.mul_add_div (pow_pos (by omega : 0 < b) k₀)]
      rw [hdiv, Nat.mul_add_mod]
    have hfactor : ∀ q ∈ range (b ^ k₃),
        midBlockFn b k₀ k₂ G (b ^ (k₀ + k₂) * q + r) *
          Spec.e (-((h * (b ^ (k₀ + k₂) * q + r) : ℕ) : ℝ) / ((b ^ (k₀ + k₂) * b ^ k₃ : ℕ) : ℝ)) =
        (midBlockFn b k₀ k₂ G r *
          Spec.e (-((h * r : ℕ) : ℝ) / ((b ^ (k₀ + k₂) * b ^ k₃ : ℕ) : ℝ))) *
          Spec.e (-((h * q : ℕ) : ℝ) / ((b ^ k₃ : ℕ) : ℝ)) := by
      intro q _
      rw [hmid_const q, mul_assoc, ← MiddleBlock.e_add']
      congr 2
      have hpos1 : ((b ^ (k₀ + k₂) : ℕ) : ℝ) ≠ 0 := by positivity
      have hpos2 : ((b ^ k₃ : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hpos1, hpos2]; ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum,
      root_of_unity_sum_eq_zero (pow_pos (by omega : 0 < b) k₃) hndvd, mul_zero]
  rw [hsum, mul_zero]

/-- **Diophantine Low-Height Vanishing (`lem:midblock-dft`(c)):**
If `G` has zero mean on `range (b^k₂)`, `1 ≤ s`, and `s + |s h - a b^L| ≤ R₀ < min(p_min(b)^k₀, b^k₃)`,
then `midBlockDFT b k₀ k₂ k₃ G h = 0`. -/
theorem midblock_low_height_vanishing {b k₀ k₂ k₃ h s R₀ : ℕ} {a : ℤ}
    (hb : 2 ≤ b) (_hk₀ : 1 ≤ k₀) (_hk₂ : 1 ≤ k₂) (_hk₃ : 1 ≤ k₃)
    (G : ℕ → ℂ) (hG0 : ∑ y ∈ range (b ^ k₂), G y = 0)
    (hs1 : 1 ≤ s) (hR₀_lt1 : R₀ < b.minFac ^ k₀) (hR₀_lt2 : R₀ < b ^ k₃)
    (hheight : (s : ℤ) + |(s : ℤ) * (h : ℤ) - a * ((b ^ (k₀ + k₂ + k₃) : ℕ) : ℤ)| ≤ (R₀ : ℤ)) :
    midBlockDFT b k₀ k₂ k₃ G h = 0 := by
  by_cases hdvd : b ^ k₃ ∣ h
  · obtain ⟨h', hh'⟩ := hdvd
    have hbk3_pos : (0 : ℤ) < ((b ^ k₃ : ℕ) : ℤ) := by positivity
    have habs_lt : |(s : ℤ) * (h : ℤ) - a * ((b ^ (k₀ + k₂ + k₃) : ℕ) : ℤ)| < ((b ^ k₃ : ℕ) : ℤ) := by
      omega
    have hfactorZ : (s : ℤ) * (h : ℤ) - a * ((b ^ (k₀ + k₂ + k₃) : ℕ) : ℤ) =
        ((b ^ k₃ : ℕ) : ℤ) * ((s : ℤ) * (h' : ℤ) - a * ((b ^ (k₀ + k₂) : ℕ) : ℤ)) := by
      rw [hh', pow_add]; push_cast; ring
    rw [hfactorZ, abs_mul, abs_of_pos hbk3_pos] at habs_lt
    have hdiff0 : (s : ℤ) * (h' : ℤ) - a * ((b ^ (k₀ + k₂) : ℕ) : ℤ) = 0 := by
      by_contra hne
      have hge1 : (1 : ℤ) ≤ |(s : ℤ) * (h' : ℤ) - a * ((b ^ (k₀ + k₂) : ℕ) : ℤ)| :=
        Int.one_le_abs hne
      nlinarith
    have heqZ : (s : ℤ) * (h' : ℤ) = a * ((b ^ (k₀ + k₂) : ℕ) : ℤ) := by linarith
    have ha_nn : 0 ≤ a := by
      have hpos : (0 : ℤ) < ((b ^ (k₀ + k₂) : ℕ) : ℤ) := by positivity
      have hlhs_nn : (0 : ℤ) ≤ (s : ℤ) * (h' : ℤ) := by positivity
      nlinarith
    set aN : ℕ := a.toNat
    have haN_eq : (aN : ℤ) = a := Int.toNat_of_nonneg ha_nn
    have heqN : s * h' = aN * b ^ (k₀ + k₂) := by
      have : ((s * h' : ℕ) : ℤ) = ((aN * b ^ (k₀ + k₂) : ℕ) : ℤ) := by
        push_cast; rw [haN_eq]; exact heqZ
      exact_mod_cast this
    set g := Nat.gcd s aN
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left aN (by omega)
    set s₀ := s / g
    set a₀ := aN / g
    have hs₀_pos : 0 < s₀ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left s aN)) hg_pos
    have hs₀_le : s₀ ≤ s := Nat.div_le_self s g
    have hs_le_R₀ : s ≤ R₀ := by
      have : (0 : ℤ) ≤ |(s : ℤ) * (h : ℤ) - a * ((b ^ (k₀ + k₂ + k₃) : ℕ) : ℤ)| := abs_nonneg _
      omega
    have hs₀_lt : s₀ < b.minFac ^ k₀ := by omega
    have hcop : Nat.Coprime s₀ a₀ := Nat.coprime_div_gcd_div_gcd hg_pos
    have heq_red : s₀ * h' = a₀ * b ^ (k₀ + k₂) := by
      have hs_eq : g * s₀ = s := Nat.mul_div_cancel' (Nat.gcd_dvd_left s aN)
      have ha_eq : g * a₀ = aN := Nat.mul_div_cancel' (Nat.gcd_dvd_right s aN)
      have hmul : g * (s₀ * h') = g * (a₀ * b ^ (k₀ + k₂)) := by
        calc g * (s₀ * h') = (g * s₀) * h' := by ring
          _ = s * h' := by rw [hs_eq]
          _ = aN * b ^ (k₀ + k₂) := heqN
          _ = (g * a₀) * b ^ (k₀ + k₂) := by rw [ha_eq]
          _ = g * (a₀ * b ^ (k₀ + k₂)) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
    have hs₀_dvd_b12 : s₀ ∣ b ^ (k₀ + k₂) := hcop.dvd_of_dvd_mul_left ⟨h', by linarith⟩
    have hs₀_dvd_bk0 : s₀ ∣ b ^ k₀ := by
      rw [← Nat.factorization_le_iff_dvd (ne_of_gt hs₀_pos) (ne_of_gt (pow_pos (by omega : 0 < b) k₀))]
      intro p
      by_cases hp : p.Prime ∧ p ∣ s₀
      · obtain ⟨hpr, hps₀⟩ := hp
        have hpb : p ∣ b := hpr.dvd_of_dvd_pow (hps₀.trans hs₀_dvd_b12)
        have hmin_le : b.minFac ≤ p := Nat.minFac_le_of_dvd hpr.two_le hpb
        have hpow_le_s₀ : p ^ (s₀.factorization p) ≤ s₀ :=
          Nat.le_of_dvd hs₀_pos (Nat.ordProj_dvd s₀ p)
        have hpow_lt : p ^ (s₀.factorization p) < p ^ k₀ := by
          calc p ^ (s₀.factorization p) ≤ s₀ := hpow_le_s₀
            _ < b.minFac ^ k₀ := hs₀_lt
            _ ≤ p ^ k₀ := Nat.pow_le_pow_left hmin_le k₀
        have hexp_lt : s₀.factorization p < k₀ :=
          (Nat.pow_lt_pow_iff_right hpr.one_lt).mp hpow_lt
        have hbfac_ge1 : 1 ≤ b.factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            (Nat.support_factorization b ▸ Nat.mem_primeFactors.mpr ⟨hpr, hpb, by omega⟩))
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        nlinarith
      · have hzero : s₀.factorization p = 0 := by
          by_contra hne
          have hmem : p ∈ s₀.primeFactors := by
            rw [← Nat.support_factorization]
            exact Finsupp.mem_support_iff.mpr hne
          rw [Nat.mem_primeFactors] at hmem
          exact hp ⟨hmem.1, hmem.2.1⟩
        rw [hzero]; exact Nat.zero_le _
    obtain ⟨t, ht⟩ := hs₀_dvd_bk0
    have hh'_eq : h' = a₀ * t * b ^ k₂ := by
      have hmul : s₀ * h' = s₀ * (a₀ * t * b ^ k₂) := by
        rw [heq_red, pow_add, ht]; ring
      exact Nat.eq_of_mul_eq_mul_left hs₀_pos hmul
    set q_h := a₀ * t
    have hh_eq : h = b ^ (k₂ + k₃) * q_h := by
      rw [hh', hh'_eq, pow_add]; ring
    unfold midBlockDFT
    have hsum0 : ∑ n ∈ range (b ^ (k₀ + k₂ + k₃)),
        midBlockFn b k₀ k₂ G n * Spec.e (-((h * n : ℕ) : ℝ) / ((b ^ (k₀ + k₂ + k₃) : ℕ) : ℝ)) = 0 := by
      have hpow1 : b ^ (k₀ + k₂ + k₃) = b ^ (k₀ + k₂) * b ^ k₃ := by rw [pow_add]
      have hpow2 : b ^ (k₀ + k₂) = b ^ k₀ * b ^ k₂ := by rw [pow_add]
      rw [hpow1, MiddleBlock.sum_range_mul_split (b ^ (k₀ + k₂)) (b ^ k₃)]
      refine Finset.sum_eq_zero (fun n₂ _ => ?_)
      rw [hpow2, MiddleBlock.sum_range_mul_split (b ^ k₀) (b ^ k₂)]
      have hswap := Finset.sum_comm (s := range (b ^ k₂)) (t := range (b ^ k₀))
        (f := fun n₁ n₀ =>
          midBlockFn b k₀ k₂ G (b ^ k₀ * b ^ k₂ * n₂ + (b ^ k₀ * n₁ + n₀)) *
          Spec.e (-((h * (b ^ k₀ * b ^ k₂ * n₂ + (b ^ k₀ * n₁ + n₀)) : ℕ) : ℝ) /
            ((b ^ k₀ * b ^ k₂ * b ^ k₃ : ℕ) : ℝ)))
      rw [hswap]
      refine Finset.sum_eq_zero (fun n₀ hn₀ => ?_)
      have hn₀_lt : n₀ < b ^ k₀ := Finset.mem_range.mp hn₀
      have hterm : ∀ n₁ ∈ range (b ^ k₂),
          midBlockFn b k₀ k₂ G (b ^ k₀ * b ^ k₂ * n₂ + (b ^ k₀ * n₁ + n₀)) *
            Spec.e (-((h * (b ^ k₀ * b ^ k₂ * n₂ + (b ^ k₀ * n₁ + n₀)) : ℕ) : ℝ) /
              ((b ^ k₀ * b ^ k₂ * b ^ k₃ : ℕ) : ℝ)) =
          G n₁ * Spec.e (-((q_h * n₀ : ℕ) : ℝ) / ((b ^ k₀ : ℕ) : ℝ)) := by
        intro n₁ hn₁
        have hn₁_lt : n₁ < b ^ k₂ := Finset.mem_range.mp hn₁
        have hmid : midBlockFn b k₀ k₂ G (b ^ k₀ * b ^ k₂ * n₂ + (b ^ k₀ * n₁ + n₀)) = G n₁ := by
          unfold midBlockFn
          have h1 : b ^ k₀ * b ^ k₂ * n₂ + (b ^ k₀ * n₁ + n₀) =
              b ^ k₀ * (b ^ k₂ * n₂ + n₁) + n₀ := by ring
          rw [h1, Nat.mul_add_div (pow_pos (by omega : 0 < b) k₀),
            Nat.div_eq_of_lt hn₀_lt, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hn₁_lt]
        have he_eq :
            Spec.e (-((h * (b ^ k₀ * b ^ k₂ * n₂ + (b ^ k₀ * n₁ + n₀)) : ℕ) : ℝ) /
              ((b ^ k₀ * b ^ k₂ * b ^ k₃ : ℕ) : ℝ)) =
            Spec.e (-((q_h * n₀ : ℕ) : ℝ) / ((b ^ k₀ : ℕ) : ℝ)) := by
          have hL : (b ^ k₀ * b ^ k₂ * b ^ k₃ : ℕ) = b ^ k₀ * b ^ (k₂ + k₃) := by
            rw [pow_add]; ring
          have hbk0_ne : ((b ^ k₀ : ℕ) : ℝ) ≠ 0 := by positivity
          have hbk23_ne : ((b ^ (k₂ + k₃) : ℕ) : ℝ) ≠ 0 := by positivity
          have harg :
              -((h * (b ^ k₀ * b ^ k₂ * n₂ + (b ^ k₀ * n₁ + n₀)) : ℕ) : ℝ) /
                ((b ^ k₀ * b ^ k₂ * b ^ k₃ : ℕ) : ℝ) =
              ((-(q_h * (b ^ k₂ * n₂ + n₁) : ℤ) : ℤ) : ℝ) +
                (-((q_h * n₀ : ℕ) : ℝ) / ((b ^ k₀ : ℕ) : ℝ)) := by
            rw [hL, hh_eq]
            push_cast
            field_simp [hbk0_ne, hbk23_ne]
            ring
          rw [harg, MiddleBlock.e_add', MiddleBlock.e_int, one_mul]
        rw [hmid, he_eq]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hG0, zero_mul]
    rw [hsum0, mul_zero]
  · exact midblock_dft_vanishes_of_not_dvd hb G hdvd

/-- **Exact Hölder `(3/2, 3)` Exponent Closure (`cor:small-base-smooth-middle`(a')):**
Whenever `γ < 2 δ₀`, `γ / 6 + (1 - δ₀) / 3 + 2 / 3 = 1 - (δ₀ - γ / 2) / 3 < 1`. -/
theorem cor_small_base_a_prime_holder_closure {γ δ₀ : ℝ} (hγ : γ < 2 * δ₀) :
    γ / 6 + (1 - δ₀) / 3 + 2 / 3 = 1 - (δ₀ - γ / 2) / 3 ∧
    γ / 6 + (1 - δ₀) / 3 + 2 / 3 < 1 := by
  constructor <;> linarith

/-! ## 5. Target Headline Statement (Concrete, Zero Circular Hypotheses — Status: OPEN) -/

/-- Exact concrete statement of widened `thm:smooth-moduli-level` (b7) /
`cor:small-base-smooth-middle`(c).
Status: **OPEN** (zero circular hypotheses; `divisor_gap_dvd`, `split_base_coprime`,
`smooth_subset_gapFree`, and the complete `U^k` window-pairing carry engine
`uk_window_no_overflow`/`uk_window_digitSum_shift`/`uk_window_alternating_shift`/
`uk_window_pairing_factor_lt_one` are proved above; remaining internal step is wiring
the `U^k` Gowers-norm decay and Type II `(d₁, d₂)` factorization into `prop:high-full`). -/
def thm_smooth_gapFree_b7_statement : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (θ ε ε' α : ℝ),
    1 / 3 < θ → θ < 1 / 2 - ε → 0 < ε → 0 < ε' → ε' < (1 - 2 * θ) / 4 →
    0 < dnint ((b - 1 : ℝ) * α) →
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ,
      ∀ (N : ℕ), 2 ≤ N →
      ∀ [DecidablePred (isGapFreeModulus b N θ ε')],
      ∀ f ∈ ({vonMangoldtC, moebiusC, liouville, primeInd} : Set (ℕ → ℂ)),
      ∀ (a y : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → (∀ q, y q ≤ N) →
        gapFreeBV f N θ ε' b α a y ≤ K * (N : ℝ) ^ (1 - c)

/-! ## 6. Non-Vacuity Check -/

/-- Explicit non-vacuity check:
1. `GapFreeList 2 [2, 3]` holds,
2. Binary `U^2` window (`b = 2, k = 2, g = 2, c = 1, m = 0`) has exact shift `+1`,
3. Decimal `U^3` window (`b = 10, k = 3, g = 1, c = 2, m = 3`) has exact shift `0`,
4. Binary Thue–Morse (`b = 2, α = 1/2`) has pairing factor `< 1`. -/
theorem v36b_smoothGapFree_nonvacuity :
    GapFreeList 2 [2, 3] ∧
    digitSum 2 ((2 ^ 2 - 2) * 2 ^ 2 + (2 - 1) * 2 ^ (2 * 2) + 1 + 0 * 2 ^ 2) =
      digitSum 2 ((2 ^ 2 - 2) * 2 ^ 2 + 1 + 0 * 2 ^ 2) + 1 ∧
    digitSum 10 ((10 ^ 1 - 3) * 10 ^ 1 + (10 - 1) * 10 ^ (2 * 1) + 2 + 3 * 10 ^ 1) =
      digitSum 10 ((10 ^ 1 - 3) * 10 ^ 1 + 2 + 3 * 10 ^ 1) ∧
    ‖((1 / 2 : ℂ) * (1 + Spec.e (((-1 : ℝ) ^ (2 + 1)) * ((2 - 1 : ℝ) * (1 / 2)))))‖ < 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pref p suff heq
    cases pref with
    | nil => simp at heq; obtain ⟨rfl, _⟩ := heq; norm_num
    | cons a tl =>
      cases tl with
      | nil => simp at heq; obtain ⟨rfl, rfl, _⟩ := heq; norm_num
      | cons b tl' => simp at heq
  · simpa using uk_window_digitSum_shift (b := 2) (k := 2) (g := 2) (c := 1) (m := 0)
      (by omega) (by norm_num) (by omega) (by omega)
  · simpa using uk_window_digitSum_shift (b := 10) (k := 3) (g := 1) (c := 2) (m := 3)
      (by omega) (by norm_num) (by omega) (by omega)
  · apply uk_window_pairing_factor_lt_one 2 2
    unfold dnint
    have hround : round ((2 - 1 : ℝ) * (1 / 2)) = 1 := by
      rw [show (2 - 1 : ℝ) * (1 / 2) = (1 / 2 : ℝ) by norm_num]
      norm_num [round_eq]
    norm_num [hround]

end Intake.Q11190.SmoothGapFree
