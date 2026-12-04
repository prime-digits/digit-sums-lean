import Mathlib

/-!
# L082: Arithmetic Cores of the S011 Short-Shift Theorems (`S011ShortShiftCores`)

Formalizes `notes/lean-exchange/tasks/L082-s011-short-shift-arithmetic-cores.md`, backing
`notes/round4-2026-11-25/papers-staging/D30-short-shifts-digit-sets/short_shifts_digit_sets.tex`
(staged `D30` = A4 Part II, `MD5: 9b710b58c113ab1efb86582c5d112cf1`; source `Q176` v4 / `Q209` v3).

## Statement Map (`D30` Label → Lean Theorem Name)

1. **`ss-lem-35` (Lemma 3.1 / "Lemma 2", Legendre–Vaughan `3/5` decomposition):**
   - `ss_lem_35_far_minor_exponents`: On `𝔪₁` (`2/5 ≤ α_q ≤ 3/5`, i.e., `X^{2/5}/2 < q ≤ 2X^{3/5}`),
     `2 * α_q ≤ α_q + 3/5` (Vaughan's `|α - a/q| ≤ q⁻²` hypothesis) and
     `max (1 - α_q / 2) (max (4 / 5) (1 / 2 + α_q / 2)) = 4 / 5` (`m₁` sup bound `X^{4/5}`).
   - `ss_lem_35_near_arc_small_beta`: For `0 ≤ α_q ≤ 2/5` (`B ≤ 1`),
     `4 / 5 ≤ 1 - α_q / 2 ∧ 1 / 2 + α_q / 2 ≤ 1 - α_q / 2`.
   - `ss_lem_35_legendre_next_convergent`: For `0 ≤ α_q`, `0 ≤ β_B`, and `s := α_q + β_B ≤ 2/5`
     (`1 < B ≤ X^{2/5}/(2q)`), `2 * α_q + (β_B - 1) ≤ -1 / 5` (Legendre's `q²|β| < 1/2`), and
     evaluating Vaughan's three exponents at the next-convergent scale `α' = 1 - s` gives
     `1 - α' / 2 = (1 + s) / 2`, `1 / 2 + α' / 2 = 1 - s / 2`, and
     `(1 + s) / 2 ≤ 4 / 5 ∧ 4 / 5 ≤ 1 - s / 2 ≤ 1` (so `X (qB)^{-1/2}` dominates).
   - `ss_lem_35_digit_room_and_spacing`: Part (3) well-spacing (`β_B - 1 ≤ -3/5 - α_D ≤ -2 * α_D`,
     plus concrete `8^5 ≤ 10^5` for `X ≥ 10^5`), full-scale digit room (`2 * α_D + β_B ≤ 4 / 5`),
     and band-limited digit room on `F₁` (`θ > 4/5`).
   - `ss_eq_threshold_holder`: Hölder `(p, p/(p-1))` identity `(4/5)*(2/p) + (1 - 1/p) = 1 + 3/(5*p)`
     (and binary `(4/5)*(1/p) + (1 - 1/(2*p)) = 1 + 3/(10*p)`), proving
     `1 + 3 / (5 * p) - β / p < 1 ↔ β > 3 / 5` for all `p > 0`.

2. **`ss-cor-zerocarry` (Corollary 4.1 / "Corollary 1", Zero-Carry Family `3 ≤ g ≤ 302` & `g = 303`):**
   - `centralBinom_eq_choose`: Linear-time recursion `centralBinom n = Nat.choose (2 * n) n`.
   - `cor_zerocarry_nat_3_to_302` & `cor_zerocarry_nat_303_fails`: Exact kernel-`decide` proofs that
     `C(2g-2, g-1)^5 * g^3 < 4^{5(g-1)}` for all `3 ≤ g ≤ 302`, and reverse strict inequality at `g = 303`.
   - `cor_zerocarry_real_3_to_302` & `cor_zerocarry_real_303_fails`: Real-logarithm closed-form lifts
     `betaZeroCarry g (g - 1) > 3 / 5` for all `3 ≤ g ≤ 302` and `betaZeroCarry 303 302 < 3 / 5`.
   - `cor_zerocarry_base10_p5_and_p4`: `betaZeroCarry 10 5 > 3 / 5 ∧ betaZeroCarry 10 4 < 3 / 5`.

3. **`ss-thm-hierarchy` & `ss-thm-main` (`ss-tab-thm8` & `ss-tab-thm9`, Margin Ledgers Fixing `H = X^{0.97879}`):**
   - `log10_two_enclosure`: `205 / 681 < d10 ∧ d10 < 146 / 485` (`d10 = log 2 / log 10`).
   - `beta10_zero_carry_rational_enclosures`: Unconditional proved rational lower bounds for
     `betaZeroCarry 10 p` across all `p ∈ {1, …, 8}` used in the `𝔪₂` staircases and Slice A.
   - `carry_matrix_p14_collatz_wielandt` & `beta10_28_cw_gt_rat`: Exact `3 × 3` carry matrix `M14` on
     `{-1, 0, 1}`, Collatz–Wielandt witness `v14 = ![325761, 348479, 325761]`, iteration bound
     `(M14^R e_0)_0 ≤ (348479 / 325761) * lam14Hi^R`, and `-log_10(lam14Hi) > 217 / 263`.
   - `thm9_m1_binding_margin`, `thm9_m1_binding_unconditional`, & `m1_tail_above_26`: Proves
     `1 - θ_{𝔪₁}^{new}(14) > 2121 / 100000 = 0.02121` (fixing `H = X^{0.97879}`) and `< 0.02121`
     for all `p ≥ 27` whenever `β < 1`.
   - `thm8_minor_and_structural_ledger`: Proves all `200` tiers of `ℰ_{𝔪₂} > 831 / 50000 = 0.01662`
     (`H = X^{0.98338}`), Slice A `g₁(0.2340) > 1731 / 100000`, DH `g₁(0.24999) > 1849 / 100000`
     (`H = X^{0.98151}`), Dirichlet uniqueness `≤ 285 / 1000 < 2 / 5`, and `E_Tay(4) = -3469 / 5000 < 0`.
   - `thm9_minor_and_structural_ledger`: Proves all `200` tiers of `ℰ_{𝔪₂} > 2123 / 100000 > 0.02121`,
     Slice A `g₁(0.2880) > 2131 / 100000`, `η_B^(200) = 24356 / 1136755 > 21425 / 1000000`,
     Dirichlet uniqueness `≤ 95853029 / 284188750 < 2 / 5`, Primal LS digit room `576/1000 < 720/1000`,
     `E_Tay(6) = -6377 / 20000 < 0`, and coprime prime-power exponent `-309 / 1000 < 0`.
   - `thm8_zero_density_ledger` & `thm9_zero_density_ledger`: Taking the published Montgomery (1971),
     Huxley (1972/1975), and Jutila (1977) zero-density exponent functions as explicit hypotheses,
     proves **universally for all continuous `σ ∈ [1/2, 4/5]` and `ϱ ∈ [0, η_Q^(ℓ)]`** (via exact
     tangent/secant convex-concave bounds, upgrading the `301`-point grid check) that Interval 1 `< 0`
     across all `200` tiers (`≤ -999 / 1000000` for Thm 8; `≤ -10808 / 1000000` for Thm 9), Interval 2
     slopes `< 0` (`≤ -5085 / 100000` for Thm 8; `≤ -5010 / 1000000` for Thm 9 with Montgomery `5/2`,
     and `≤ -8181 / 100000` with Jutila `2.002`), and Interval 3 log-power net `< -3078 < -3000`.
-/

namespace DigitSums.S011ShortShiftCores

set_option exponentiation.threshold 4096
set_option maxRecDepth 2000000

/-! ## 1. Lemma 2 (`ss-lem-35`) & Hölder `3/5` Threshold (`ss-eq-threshold`) -/

/-- `D30` Lemma 3.1(1) (`ss-lem-35`, `ss-eq-m1`): On `𝔪₁` (`2/5 ≤ α_q ≤ 3/5`), the Dirichlet width
satisfies `2 * α_q ≤ α_q + 3/5` (`q⁻² ≥ (q X^{3/5})⁻¹`) and Vaughan's three exponent terms satisfy
`max (1 - α_q / 2) (max (4 / 5) (1 / 2 + α_q / 2)) = 4 / 5`. -/
theorem ss_lem_35_far_minor_exponents {α_q : ℚ} (hlo : 2 / 5 ≤ α_q) (hhi : α_q ≤ 3 / 5) :
    2 * α_q ≤ α_q + 3 / 5 ∧
    1 - α_q / 2 ≤ 4 / 5 ∧
    1 / 2 + α_q / 2 ≤ 4 / 5 ∧
    max (1 - α_q / 2) (max (4 / 5 : ℚ) (1 / 2 + α_q / 2)) = 4 / 5 := by
  have h1 : 2 * α_q ≤ α_q + 3 / 5 := by linarith
  have h2 : 1 - α_q / 2 ≤ 4 / 5 := by linarith
  have h3 : 1 / 2 + α_q / 2 ≤ 4 / 5 := by linarith
  refine ⟨h1, h2, h3, ?_⟩
  rw [max_eq_left h3, max_eq_right h2]

/-- `D30` Lemma 3.1(2) (`B ≤ 1` subcase): For `0 ≤ α_q ≤ 2/5`, `1 - α_q / 2` dominates `4/5` and
`1/2 + α_q / 2`. -/
theorem ss_lem_35_near_arc_small_beta {α_q : ℚ} (_h0 : 0 ≤ α_q) (hhi : α_q ≤ 2 / 5) :
    4 / 5 ≤ 1 - α_q / 2 ∧ 1 / 2 + α_q / 2 ≤ 1 - α_q / 2 := by
  constructor <;> linarith

/-- `D30` Lemma 3.1(2) (`1 < B ≤ X^{2/5}/(2q)` subcase, `ss-eq-nextconv`):
With `s = α_q + β_B ≤ 2/5`, Legendre's criterion has exponent `2 * α_q + (β_B - 1) ≤ -1/5 < 0`,
and at the next-convergent exponent `α' = 1 - s`, Vaughan's bound is dominated by
`1/2 + α'/2 = 1 - s/2` (corresponding to `X (qB)^{-1/2}`). -/
theorem ss_lem_35_legendre_next_convergent {α_q β_B : ℚ}
    (hα : 0 ≤ α_q) (hβ : 0 ≤ β_B) (hs : α_q + β_B ≤ 2 / 5) :
    let s := α_q + β_B
    let α' := 1 - s
    2 * α_q + (β_B - 1) ≤ -1 / 5 ∧
    1 - α' / 2 = (1 + s) / 2 ∧
    1 / 2 + α' / 2 = 1 - s / 2 ∧
    (1 + s) / 2 ≤ 4 / 5 ∧
    4 / 5 ≤ 1 - s / 2 ∧
    1 - s / 2 ≤ 1 := by
  dsimp only
  refine ⟨by linarith, by ring, by ring, by linarith, by linarith, by linarith⟩

/-- `D30` Lemma 3.1(3) (`ss-lem-35(3)`): Exponent inequalities for `1/(8D²)` well-spacing (with
`8^5 ≤ 10^5` for `X ≥ 10^5`), full-scale two-block digit room (`2*α_D + β_B ≤ 4/5 < 1`), and
band-limited two-block digit room inside `F₁` at scale `H' ≥ X^θ` (`θ > 4/5`). -/
theorem ss_lem_35_digit_room_and_spacing {α_D β_B θ : ℚ}
    (_hD0 : 0 ≤ α_D) (hD : α_D ≤ 2 / 5) (_hB0 : 0 ≤ β_B)
    (hDB : α_D + β_B ≤ 2 / 5) (hθ : 4 / 5 < θ) :
    (8 : ℕ) ^ 5 ≤ 10 ^ 5 ∧
    β_B - 1 ≤ -3 / 5 - α_D ∧
    -3 / 5 - α_D ≤ -2 * α_D ∧
    2 * α_D + β_B ≤ 4 / 5 ∧
    (β_B ≤ 1 - θ → 2 * α_D < θ) ∧
    (β_B > 1 - θ → 2 * α_D + (β_B + θ - 1) ≤ θ - 1 / 5 ∧ θ - 1 / 5 < θ) := by
  refine ⟨by norm_num, by linarith, by linarith, by linarith, fun _ => by linarith, fun _ => ?_⟩
  exact ⟨by linarith, by linarith⟩

/-- `D30` Section 4 (`ss-eq-threshold`): Hölder `(p, p/(p-1))` exponent bookkeeping on `𝔪₁`
lowering the Cantor `L^{2p}` threshold from `2/3` to `3/5`. -/
theorem ss_eq_threshold_holder {p β : ℚ} (hp : 0 < p) :
    (4 / 5 : ℚ) * (2 / p) + (1 - 1 / p) = 1 + 3 / (5 * p) ∧
    (4 / 5 : ℚ) * (1 / p) + (1 - 1 / (2 * p)) = 1 + 3 / (10 * p) ∧
    (1 + 3 / (5 * p) - β / p < 1 ↔ β > 3 / 5) := by
  have hp_ne : p ≠ 0 := hp.ne'
  refine ⟨by field_simp; ring, by field_simp; ring, ?_⟩
  constructor
  · intro h
    have h1 : (3 / 5 - β) / p < 0 := by
      have heq : 1 + 3 / (5 * p) - β / p - 1 = (3 / 5 - β) / p := by field_simp; ring
      linarith
    have h2 : 3 / 5 - β < 0 := by
      by_contra hge
      have hnonneg : 0 ≤ (3 / 5 - β) / p := div_nonneg (by linarith) hp.le
      linarith
    linarith
  · intro h
    have h1 : (3 / 5 - β) / p < 0 := div_neg_of_neg_of_pos (by linarith) hp
    have heq : 1 + 3 / (5 * p) - β / p = 1 + (3 / 5 - β) / p := by field_simp; ring
    linarith

/-! ## 2. Corollary 1 (`ss-cor-zerocarry`): Zero-Carry Family `3 ≤ g ≤ 302` & Failure at `g = 303` -/

private lemma succ_mul_choose_eq (m k : ℕ) :
    (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k := by
  induction m generalizing k with
  | zero =>
    rcases k with _ | k
    · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2),
          Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1)]
      simp
  | succ m ih =>
    rcases k with _ | k
    · simp
    · rw [Nat.choose_succ_succ (m + 1) (k + 1)]
      calc (k + 2) * (Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 2))
          = ((k + 1) * Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 1)) +
              (k + 2) * Nat.choose (m + 1) (k + 2) := by ring
        _ = ((m + 1) * Nat.choose m k + Nat.choose (m + 1) (k + 1)) +
              (m + 1) * Nat.choose m (k + 1) := by rw [ih k, ih (k + 1)]
        _ = (m + 1) * (Nat.choose m k + Nat.choose m (k + 1)) +
              Nat.choose (m + 1) (k + 1) := by ring
        _ = (m + 1) * Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 1) := by
              rw [← Nat.choose_succ_succ m k]
        _ = (m + 2) * Nat.choose (m + 1) (k + 1) := by ring

/-- Fast linear-time recursive central binomial coefficient `C(2n, n)`. -/
def centralBinom : ℕ → ℕ
  | 0 => 1
  | n + 1 => centralBinom n * (4 * n + 2) / (n + 1)

lemma centralBinom_eq_choose : ∀ n : ℕ, centralBinom n = Nat.choose (2 * n) n
  | 0 => rfl
  | n + 1 => by
    rw [centralBinom, centralBinom_eq_choose n]
    have h1 : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) =
        (2 * n + 2) * Nat.choose (2 * n + 1) n := by
      have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      have h2n' : (2 * n + 1) + 1 = 2 * n + 2 := by omega
      rw [h2n, succ_mul_choose_eq (2 * n + 1) n, h2n']
    have h2 : (n + 1) * Nat.choose (2 * n + 1) (n + 1) =
        (2 * n + 1) * Nat.choose (2 * n) n :=
      succ_mul_choose_eq (2 * n) n
    have hsym : Nat.choose (2 * n + 1) n = Nat.choose (2 * n + 1) (n + 1) := by
      have hle : n ≤ 2 * n + 1 := by omega
      have hsub : 2 * n + 1 - n = n + 1 := by omega
      rw [← Nat.choose_symm hle, hsub]
    have h3 : Nat.choose (2 * n) n * (4 * n + 2) =
        (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) := by
      have h2' : (n + 1) * Nat.choose (2 * n + 1) n = (2 * n + 1) * Nat.choose (2 * n) n := by
        rwa [hsym]
      have hmul : (n + 1) * ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1)) =
          (n + 1) * (Nat.choose (2 * n) n * (4 * n + 2)) := by
        calc (n + 1) * ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1))
            = (n + 1) * ((2 * n + 2) * Nat.choose (2 * n + 1) n) := by rw [h1]
          _ = (2 * n + 2) * ((n + 1) * Nat.choose (2 * n + 1) n) := by ring
          _ = (2 * n + 2) * ((2 * n + 1) * Nat.choose (2 * n) n) := by rw [h2']
          _ = (n + 1) * (Nat.choose (2 * n) n * (4 * n + 2)) := by ring
      exact (Nat.mul_right_inj (by omega : n + 1 ≠ 0)).mp hmul.symm
    rw [h3, Nat.mul_div_right _ (by omega)]

/-- Computable single-pass loop checking `centralBinom (g - 1) ^ 5 * g ^ 3 < 4 ^ (5 * (g - 1))`
for `m` consecutive bases starting at `g_cur`. -/
def zeroCarryLoop : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | m + 1, g_cur, c, q =>
    decide (c ^ 5 * g_cur ^ 3 < q) &&
      zeroCarryLoop m (g_cur + 1) (c * (4 * (g_cur - 1) + 2) / g_cur) (q * 1024)

private lemma zeroCarryLoop_sound :
    ∀ (rem g0 cb p4 : ℕ),
      2 ≤ g0 →
      cb = centralBinom (g0 - 1) →
      p4 = 4 ^ (5 * (g0 - 1)) →
      ((∀ k : ℕ, k < rem →
          centralBinom (g0 + k - 1) ^ 5 * (g0 + k) ^ 3 < 4 ^ (5 * (g0 + k - 1))) ↔
        zeroCarryLoop rem g0 cb p4 = true) := by
  intro rem
  induction rem with
  | zero =>
    intro g0 cb p4 _ _ _
    simp [zeroCarryLoop]
  | succ m ih =>
    intro g0 cb p4 hg0 hcb hp4
    simp only [zeroCarryLoop, Bool.and_eq_true, decide_eq_true_eq]
    have hcb' : cb * (4 * (g0 - 1) + 2) / g0 = centralBinom g0 := by
      have hg_sub : g0 - 1 + 1 = g0 := by omega
      rw [hcb, ← hg_sub, centralBinom, hg_sub]
    have hp4' : p4 * 1024 = 4 ^ (5 * g0) := by
      have hg_sub : 5 * g0 = 5 * (g0 - 1) + 5 := by omega
      rw [hp4, hg_sub, pow_add]
      norm_num
    have step := ih (g0 + 1) (cb * (4 * (g0 - 1) + 2) / g0) (p4 * 1024) (by omega)
      (by simpa using hcb') (by simpa using hp4')
    constructor
    · intro hall
      refine ⟨?_, ?_⟩
      · have h0 := hall 0 (by omega)
        simpa [hcb, hp4] using h0
      · rw [← step]
        intro k hk
        have hk1 := hall (k + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hk1
    · rintro ⟨h0, hrest⟩ k hk
      rcases k with _ | k'
      · simpa [hcb, hp4] using h0
      · have hrest' := step.mpr hrest k' (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hrest'

/-- Computable Boolean certificate checking all `300` bases `3 ≤ g ≤ 302`. -/
def zeroCarry302Cert : Bool := zeroCarryLoop 300 3 6 1048576

lemma zeroCarry302Cert_true : zeroCarry302Cert = true := by decide

/-- **Corollary 1 (Integer form, `3 ≤ g ≤ 302`):**
For every integer base `3 ≤ g ≤ 302`, `C(2g - 2, g - 1)^5 * g^3 < 4^{5(g - 1)}`. -/
theorem cor_zerocarry_nat_3_to_302 :
    ∀ g ∈ Finset.Icc 3 302,
      (Nat.choose (2 * (g - 1)) (g - 1)) ^ 5 * g ^ 3 < 4 ^ (5 * (g - 1)) := by
  have hcert := (zeroCarryLoop_sound 300 3 6 1048576 (by omega) rfl rfl).mpr
    zeroCarry302Cert_true
  intro g hg
  simp only [Finset.mem_Icc] at hg
  have hk := hcert (g - 3) (by omega)
  have hg_eq : 3 + (g - 3) = g := by omega
  rw [hg_eq] at hk
  rwa [← centralBinom_eq_choose (g - 1)]

/-- **Corollary 1 (Failure at `g = 303`):**
At `g = 303` (`2p = 604`), `4^{5 * 302} < C(604, 302)^5 * 303^3`. -/
theorem cor_zerocarry_nat_303_fails :
    4 ^ (5 * 302) < (Nat.choose (2 * 302) 302) ^ 5 * 303 ^ 3 := by
  rw [← centralBinom_eq_choose 302]
  decide

/-- **Base-10 minimal zero-carry moment (`p = 5` passes, `p = 4` fails):** -/
theorem cor_zerocarry_base10_nat_p5_and_p4 :
    (Nat.choose 10 5) ^ 5 * 10 ^ 3 < 4 ^ 25 ∧
    4 ^ 20 < (Nat.choose 8 4) ^ 5 * 10 ^ 3 := by
  norm_num [Nat.choose]

/-- Closed-form zero-carry Cantor `L^{2p}` saving exponent
`β_g(2p) := log_g(4^p / C(2p, p)) = log(4^p / C(2p, p)) / log g`. -/
noncomputable def betaZeroCarry (g p : ℕ) : ℝ :=
  Real.log (((4 : ℝ) ^ p) / (Nat.choose (2 * p) p : ℝ)) / Real.log (g : ℝ)

private lemma betaZeroCarry_gt_iff {g p a b : ℕ} (hg : 2 ≤ g) (hb : 0 < b)
    (hineq : (Nat.choose (2 * p) p) ^ b * g ^ a < 4 ^ (b * p)) :
    (a : ℝ) / (b : ℝ) < betaZeroCarry g p := by
  unfold betaZeroCarry
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
  have hlog_g : 0 < Real.log (g : ℝ) := Real.log_pos hg_gt1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hc_pos_nat : 0 < Nat.choose (2 * p) p := Nat.choose_pos (by omega)
  have hc_pos : (0 : ℝ) < (Nat.choose (2 * p) p : ℝ) := by exact_mod_cast hc_pos_nat
  rw [div_lt_div_iff₀ hb_pos hlog_g]
  have hcast : ((Nat.choose (2 * p) p : ℝ) ^ b) * (g : ℝ) ^ a < ((4 : ℝ) ^ p) ^ b := by
    have h1 : (((Nat.choose (2 * p) p) ^ b * g ^ a : ℕ) : ℝ) < ((4 ^ (b * p) : ℕ) : ℝ) := by
      exact_mod_cast hineq
    have h2 : ((4 ^ (b * p) : ℕ) : ℝ) = ((4 : ℝ) ^ p) ^ b := by
      rw [mul_comm b p, pow_mul]; push_cast; rfl
    rw [h2] at h1
    push_cast at h1
    exact h1
  have hdiv : (g : ℝ) ^ a < (((4 : ℝ) ^ p) / (Nat.choose (2 * p) p : ℝ)) ^ b := by
    rw [div_pow, lt_div_iff₀ (pow_pos hc_pos b)]
    linarith
  have hlog := Real.log_lt_log (by positivity) hdiv
  rw [Real.log_pow, Real.log_pow] at hlog
  linarith

private lemma betaZeroCarry_lt_iff {g p a b : ℕ} (hg : 2 ≤ g) (hb : 0 < b)
    (hineq : 4 ^ (b * p) < (Nat.choose (2 * p) p) ^ b * g ^ a) :
    betaZeroCarry g p < (a : ℝ) / (b : ℝ) := by
  unfold betaZeroCarry
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
  have hlog_g : 0 < Real.log (g : ℝ) := Real.log_pos hg_gt1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hc_pos : (0 : ℝ) < (Nat.choose (2 * p) p : ℝ) := by
    exact_mod_cast (Nat.choose_pos (by omega))
  rw [div_lt_div_iff₀ hlog_g hb_pos]
  have hcast : ((4 : ℝ) ^ p) ^ b < ((Nat.choose (2 * p) p : ℝ) ^ b) * (g : ℝ) ^ a := by
    have h1 : ((4 ^ (b * p) : ℕ) : ℝ) < (((Nat.choose (2 * p) p) ^ b * g ^ a : ℕ) : ℝ) := by
      exact_mod_cast hineq
    have h2 : ((4 ^ (b * p) : ℕ) : ℝ) = ((4 : ℝ) ^ p) ^ b := by
      rw [mul_comm b p, pow_mul]; push_cast; rfl
    rw [h2] at h1
    push_cast at h1
    exact h1
  have hdiv : (((4 : ℝ) ^ p) / (Nat.choose (2 * p) p : ℝ)) ^ b < (g : ℝ) ^ a := by
    rw [div_pow, div_lt_iff₀ (pow_pos hc_pos b)]
    linarith
  have hlog := Real.log_lt_log (by positivity) hdiv
  rw [Real.log_pow, Real.log_pow] at hlog
  linarith

/-- **`D30` Corollary 4.1 (`ss-cor-zerocarry`, Real closed form for `3 ≤ g ≤ 302`):**
For every integer base `3 ≤ g ≤ 302`, `β_g(2g - 2) = log_g(4^{g-1} / C(2g-2, g-1)) > 3 / 5`. -/
theorem cor_zerocarry_real_3_to_302 :
    ∀ g ∈ Finset.Icc 3 302, betaZeroCarry g (g - 1) > 3 / 5 := by
  intro g hg
  have hnat := cor_zerocarry_nat_3_to_302 g hg
  simp only [Finset.mem_Icc] at hg
  have h := betaZeroCarry_gt_iff (by omega : 2 ≤ g) (by norm_num : 0 < 5) hnat
  norm_num at h
  exact h

/-- **`D30` Corollary 4.1 (Real closed form failure at `g = 303`):**
`β_{303}(604) < 3 / 5`. -/
theorem cor_zerocarry_real_303_fails : betaZeroCarry 303 302 < 3 / 5 := by
  have h := betaZeroCarry_lt_iff (by norm_num : 2 ≤ 303) (by norm_num : 0 < 5)
    cor_zerocarry_nat_303_fails
  norm_num at h
  exact h

/-- **`D30` Corollary 4.1 (Base-10 minimal zero-carry moment `2p = 10`):** -/
theorem cor_zerocarry_base10_p5_and_p4 :
    betaZeroCarry 10 5 > 3 / 5 ∧ betaZeroCarry 10 4 < 3 / 5 := by
  obtain ⟨h5, h4⟩ := cor_zerocarry_base10_nat_p5_and_p4
  refine ⟨?_, ?_⟩
  · have h := betaZeroCarry_gt_iff (g := 10) (p := 5) (a := 3) (b := 5)
      (by norm_num) (by norm_num) h5
    norm_num at h; exact h
  · have h := betaZeroCarry_lt_iff (g := 10) (p := 4) (a := 3) (b := 5)
      (by norm_num) (by norm_num) h4
    norm_num at h; exact h

/-! ## 3. Theorem 8 (`ss-tab-thm8`) & Theorem 9 (`ss-tab-thm9`) Margin Ledgers -/

/-- Base-10 Cantor dimension `d10 := log_{10}(2) = log 2 / log 10`. -/
noncomputable def d10 : ℝ := Real.log 2 / Real.log 10

/-- Tight rational enclosure `205 / 681 < log_{10}(2) < 146 / 485` proved from integer powers. -/
theorem log10_two_enclosure : (205 / 681 : ℝ) < d10 ∧ d10 < (146 / 485 : ℝ) := by
  unfold d10
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hlog10]
    have hp : (10 : ℝ) ^ (205 : ℕ) < (2 : ℝ) ^ (681 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by positivity) hp
    rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith
  · rw [div_lt_div_iff₀ hlog10 (by norm_num)]
    have hp : (2 : ℝ) ^ (485 : ℕ) < (10 : ℝ) ^ (146 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by positivity) hp
    rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith

/-- Certified rational lower bounds `beta10Lo p` for `β_{10}(2p)` (`1 ≤ p ≤ 8`), all zero-carry. -/
def beta10Lo : ℕ → ℚ
  | 1 => 59 / 196
  | 2 => 23 / 54
  | 3 => 197 / 390
  | 4 => 165 / 293
  | 5 => 137 / 225
  | 6 => 205 / 317
  | 7 => 167 / 246
  | 8 => 41 / 58
  | _ => 0

/-- Proves `beta10Lo p < betaZeroCarry 10 p` for every `p ∈ {1, …, 8}` unconditionally. -/
theorem beta10_zero_carry_rational_enclosures :
    ∀ p ∈ Finset.Icc 1 8, (beta10Lo p : ℝ) < betaZeroCarry 10 p := by
  intro p hp
  simp only [Finset.mem_Icc] at hp
  rcases hp with ⟨hp1, hp8⟩
  interval_cases p
  · simpa [beta10Lo] using betaZeroCarry_gt_iff (g := 10) (p := 1) (a := 59) (b := 196)
      (by norm_num) (by norm_num) (by norm_num [Nat.choose])
  · simpa [beta10Lo] using betaZeroCarry_gt_iff (g := 10) (p := 2) (a := 23) (b := 54)
      (by norm_num) (by norm_num) (by norm_num [Nat.choose])
  · simpa [beta10Lo] using betaZeroCarry_gt_iff (g := 10) (p := 3) (a := 197) (b := 390)
      (by norm_num) (by norm_num) (by norm_num [Nat.choose])
  · simpa [beta10Lo] using betaZeroCarry_gt_iff (g := 10) (p := 4) (a := 165) (b := 293)
      (by norm_num) (by norm_num) (by norm_num [Nat.choose])
  · simpa [beta10Lo] using betaZeroCarry_gt_iff (g := 10) (p := 5) (a := 137) (b := 225)
      (by norm_num) (by norm_num) (by norm_num [Nat.choose])
  · simpa [beta10Lo] using betaZeroCarry_gt_iff (g := 10) (p := 6) (a := 205) (b := 317)
      (by norm_num) (by norm_num) (by norm_num [Nat.choose])
  · simpa [beta10Lo] using betaZeroCarry_gt_iff (g := 10) (p := 7) (a := 167) (b := 246)
      (by norm_num) (by norm_num) (by norm_num [Nat.choose])
  · simpa [beta10Lo] using betaZeroCarry_gt_iff (g := 10) (p := 8) (a := 41) (b := 58)
      (by norm_num) (by norm_num) (by norm_num [Nat.choose])

/-! ### 3.1 Exact `3 × 3` Carry Transfer Matrix & Collatz–Wielandt Bound at `p = 14` -/

/-- Exact `3 × 3` carry transfer matrix `M_{10, 14}` on reachable carry states `{-1, 0, 1}`
for `g = 10, p = 14, D = {0, 1}`: entry `(i, j)` is `C(28, 14 + 10*c_j - c_i) / 4^{14}`. -/
def M14 : Fin 3 → Fin 3 → ℚ
  | 0, 0 => 98280 / 268435456
  | 0, 1 => 37442160 / 268435456
  | 0, 2 => 3276 / 268435456
  | 1, 0 => 20475 / 268435456
  | 1, 1 => 40116600 / 268435456
  | 1, 2 => 20475 / 268435456
  | 2, 0 => 3276 / 268435456
  | 2, 1 => 37442160 / 268435456
  | 2, 2 => 98280 / 268435456

/-- Entries of `M14` match `Nat.choose 28 (14 + 10*c_j - c_i) / 4^{14}` exactly. -/
theorem M14_entries_eq_choose :
    M14 0 0 = (Nat.choose 28 5 : ℚ) / 4 ^ 14 ∧
    M14 0 1 = (Nat.choose 28 15 : ℚ) / 4 ^ 14 ∧
    M14 0 2 = (Nat.choose 28 25 : ℚ) / 4 ^ 14 ∧
    M14 1 0 = (Nat.choose 28 4 : ℚ) / 4 ^ 14 ∧
    M14 1 1 = (Nat.choose 28 14 : ℚ) / 4 ^ 14 ∧
    M14 1 2 = (Nat.choose 28 24 : ℚ) / 4 ^ 14 ∧
    M14 2 0 = (Nat.choose 28 3 : ℚ) / 4 ^ 14 ∧
    M14 2 1 = (Nat.choose 28 13 : ℚ) / 4 ^ 14 ∧
    M14 2 2 = (Nat.choose 28 23 : ℚ) / 4 ^ 14 := by
  norm_num [M14, Nat.choose]

/-- Positive Collatz–Wielandt rational witness `v14` and spectral-radius upper bound `lam14Hi`. -/
def v14 : Fin 3 → ℚ
  | 0 => 325761
  | 1 => 348479
  | 2 => 325761

def lam14Hi : ℚ := 6996566282175 / 46772059635712

/-- Matrix-vector action on `Fin 3 → ℚ` and iterated application `matIter3 M R w`. -/
def matVec3 (M : Fin 3 → Fin 3 → ℚ) (w : Fin 3 → ℚ) (i : Fin 3) : ℚ :=
  M i 0 * w 0 + M i 1 * w 1 + M i 2 * w 2

def matIter3 (M : Fin 3 → Fin 3 → ℚ) : ℕ → (Fin 3 → ℚ) → (Fin 3 → ℚ)
  | 0, w => w
  | R + 1, w => matVec3 M (matIter3 M R w)

/-- **Collatz–Wielandt eigenvalue bound for `M14` (`p = 14`):**
`(M14 v14)_i ≤ lam14Hi * v14_i` for every `i ∈ {0, 1, 2}`, and iterating on `(0, 1, 0)` bounds the
`R`-digit normalized `L^{28}` moment `(M14^R e_0)_0 ≤ (348479 / 325761) * lam14Hi^R` for all `R`. -/
theorem carry_matrix_p14_collatz_wielandt :
    (∀ i : Fin 3, matVec3 M14 v14 i ≤ lam14Hi * v14 i) ∧
    (∀ R : ℕ, ∀ i : Fin 3,
      matIter3 M14 R (fun j => if j = 1 then 1 else 0) i ≤
        (1 / 325761 : ℚ) * lam14Hi ^ R * v14 i) := by
  have hcw : ∀ i : Fin 3, matVec3 M14 v14 i ≤ lam14Hi * v14 i := by
    intro i; fin_cases i <;> norm_num [matVec3, M14, v14, lam14Hi]
  have hM_nonneg : ∀ i j : Fin 3, 0 ≤ M14 i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [M14]
  refine ⟨hcw, ?_⟩
  intro R
  induction R with
  | zero =>
    intro i
    fin_cases i <;> norm_num [matIter3, v14]
  | succ R ih =>
    intro i
    simp only [matIter3, matVec3]
    have h0 := mul_le_mul_of_nonneg_left (ih 0) (hM_nonneg i 0)
    have h1 := mul_le_mul_of_nonneg_left (ih 1) (hM_nonneg i 1)
    have h2 := mul_le_mul_of_nonneg_left (ih 2) (hM_nonneg i 2)
    have hci := hcw i
    simp only [matVec3] at hci
    have hc_pos : (0 : ℚ) ≤ (1 / 325761 : ℚ) * lam14Hi ^ R := by
      unfold lam14Hi; positivity
    have hmul := mul_le_mul_of_nonneg_left hci hc_pos
    calc M14 i 0 * matIter3 M14 R (fun j => if j = 1 then 1 else 0) 0 +
          M14 i 1 * matIter3 M14 R (fun j => if j = 1 then 1 else 0) 1 +
          M14 i 2 * matIter3 M14 R (fun j => if j = 1 then 1 else 0) 2
        ≤ M14 i 0 * ((1 / 325761) * lam14Hi ^ R * v14 0) +
          M14 i 1 * ((1 / 325761) * lam14Hi ^ R * v14 1) +
          M14 i 2 * ((1 / 325761) * lam14Hi ^ R * v14 2) := by linarith
      _ = (1 / 325761) * lam14Hi ^ R * (M14 i 0 * v14 0 + M14 i 1 * v14 1 + M14 i 2 * v14 2) := by
          ring
      _ ≤ (1 / 325761) * lam14Hi ^ R * (lam14Hi * v14 i) := hmul
      _ = (1 / 325761) * lam14Hi ^ (R + 1) * v14 i := by rw [pow_succ]; ring

/-- Certified real bound `-log_{10}(lam14Hi) > 217 / 263` (`= 0.825095057…`), proved from
`(1 / lam14Hi)^{263} > 10^{217}`. -/
theorem beta10_28_cw_gt_rat :
    (217 / 263 : ℝ) < -Real.log (lam14Hi : ℝ) / Real.log 10 := by
  have hpow : (10 : ℝ) ^ (217 : ℕ) * (6996566282175 : ℝ) ^ (263 : ℕ) <
      (46772059635712 : ℝ) ^ (263 : ℕ) := by norm_num
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) hlog10]
  have hdiv : (10 : ℝ) ^ (217 : ℕ) < ((lam14Hi : ℝ)⁻¹) ^ (263 : ℕ) := by
    unfold lam14Hi
    push_cast
    rw [inv_div, div_pow, lt_div_iff₀ (by positivity)]
    linarith
  have hl := Real.log_lt_log (by positivity) hdiv
  rw [Real.log_pow, Real.log_pow, Real.log_inv] at hl
  push_cast at hl
  linarith

/-! ### 3.2 Far-Minor-Arc Saving (`ss-eq-theta`), Binding `0.97879` Margin, and `p ≥ 27` Tail -/

/-- `D30` eq. (`ss-eq-theta`): `1 - θ_{𝔪₁}^{new}(p) = ((β - 3/5) / p) / (1 - d + β / p)`. -/
noncomputable def m1SavingReal (d : ℝ) (p : ℕ) (β : ℝ) : ℝ :=
  ((β - 3 / 5) / (p : ℝ)) / (1 - d + β / (p : ℝ))

def m1SavingRat (d : ℚ) (p : ℕ) (β : ℚ) : ℚ :=
  ((β - 3 / 5) / (p : ℚ)) / (1 - d + β / (p : ℚ))

/-- **Binding `H = X^{0.97879}` margin (`D30` Theorem 5.1(3) & Theorem 6.1, Table 2 row 1):**
For any `d ≥ 205 / 681` and `β ≥ 217 / 263` (both proved above for `d10 = log_{10} 2` and
`β_{10}(28)`), `m1SavingReal d 14 β > 2121 / 100000 = 0.02121` (with `1 - 2121/100000 = 97879/100000`). -/
theorem thm9_m1_binding_margin {d β : ℝ}
    (hd_lo : 205 / 681 ≤ d) (hd_lt1 : d < 1) (hβ : 217 / 263 ≤ β) :
    (2121 / 100000 : ℝ) < m1SavingReal d 14 β ∧
    (1 : ℚ) - 2121 / 100000 = 97879 / 100000 := by
  refine ⟨?_, by norm_num⟩
  unfold m1SavingReal
  norm_num only [Nat.cast_ofNat]
  have hden_pos : 0 < 1 - d + β / 14 := by linarith
  rw [lt_div_iff₀ hden_pos]
  nlinarith

/-- Unconditional specialisation of `thm9_m1_binding_margin` to `d10` and `-log_{10}(lam14Hi)`. -/
theorem thm9_m1_binding_unconditional :
    (2121 / 100000 : ℝ) < m1SavingReal d10 14 (-Real.log (lam14Hi : ℝ) / Real.log 10) :=
  (thm9_m1_binding_margin log10_two_enclosure.1.le
    (lt_trans log10_two_enclosure.2 (by norm_num)) beta10_28_cw_gt_rat.le).1

/-- Analytic tail bound (`D30` Section 5, below eq. `ss-eq-theta`): for every `p ≥ 27`, `β < 1`,
and `d < 146 / 485`, `m1SavingReal d p β < 2121 / 100000` (so `p ≥ 27` cannot beat `p = 14`). -/
theorem m1_tail_above_26 {d β : ℝ} {p : ℕ}
    (hp : 27 ≤ p) (hd_hi : d < 146 / 485) (hβ_pos : 3 / 5 < β) (hβ_lt1 : β < 1) :
    m1SavingReal d p β < 2121 / 100000 := by
  unfold m1SavingReal
  have hp_real : (27 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hden_pos : 0 < 1 - d + β / (p : ℝ) := by
    have : 0 < β / (p : ℝ) := div_pos (by linarith) hp_pos
    linarith
  rw [div_lt_iff₀ hden_pos, div_lt_iff₀ hp_pos]
  have heq : (2121 / 100000 : ℝ) * (1 - d + β / (p : ℝ)) * (p : ℝ) =
      (2121 / 100000 : ℝ) * ((p : ℝ) * (1 - d) + β) := by
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    field_simp
  rw [heq]
  have h1 : (27 : ℝ) * (1 - 146 / 485) ≤ (p : ℝ) * (1 - d) := by nlinarith
  nlinarith

/-! ### 3.3 Minor-Arc `200`-Tier Staircases & Structural Ledgers (`ss-tab-thm8` & `ss-tab-thm9`) -/

def dLoQ : ℚ := 205 / 681
def dHiQ : ℚ := 146 / 485

def DsaveQ (p : ℕ) (β : ℚ) : ℚ := (2 * β - 1) / (p : ℚ)
def BsaveQ (p : ℕ) (β : ℚ) : ℚ := β / (p : ℚ)

def g1LoQ (α : ℚ) (p : ℕ) (β : ℚ) : ℚ := (α * DsaveQ p β) / (1 - dLoQ)
def g1HiQ (α : ℚ) (p : ℕ) (β : ℚ) : ℚ := (α * DsaveQ p β) / (1 - dHiQ)
def g2LoQ (α ηB : ℚ) (p : ℕ) (β : ℚ) : ℚ :=
  (α * DsaveQ p β + ηB * BsaveQ p β) / (1 - dLoQ + BsaveQ p β)

/-- Conservative rational lower bound for a tier `(α, ηB)` at a chosen `p ∈ {1, …, 8}`:
evaluates at `bp := beta10Lo p`, using `g2LoQ` when `ηB ≥ g1HiQ α p bp` and `g1LoQ` otherwise. -/
def tierValLoQ (α ηB : ℚ) (p : ℕ) : ℚ :=
  let bp := beta10Lo p
  if g1HiQ α p bp ≤ ηB then g2LoQ α ηB p bp else g1LoQ α p bp

/-- Optimal `p ∈ {1, …, 8}` witness per tier `(α, ηB)`. -/
def bestTierLoQ (α ηB : ℚ) : ℚ :=
  List.foldl max 0 ([1, 2, 3, 4, 5, 6, 7, 8].map (tierValLoQ α ηB))

/-- `D30` Theorem 5.1(1) (`ss-thm-hierarchy(1)`) `200`-tier staircase parameters (`ℚ` enclosures). -/
def etaQ8 (ℓ : ℕ) : ℚ := (ℓ : ℚ) * (234 / 1000) / 200

def etaB8Lo (ℓ : ℕ) : ℚ :=
  let eq := etaQ8 ℓ
  min (120 / 1000) (min ((486 / 1000 - 2 * eq) / (101 / 100))
    ((2465 / 10000 - (12005 / 10000 - dLoQ / 2) * eq) / (6062525 / 10000000)))

def etaB8Hi (ℓ : ℕ) : ℚ :=
  let eq := etaQ8 ℓ
  min (120 / 1000) (min ((486 / 1000 - 2 * eq) / (101 / 100))
    ((2465 / 10000 - (12005 / 10000 - dHiQ / 2) * eq) / (6062525 / 10000000)))

/-- `D30` Theorem 6.1 (`ss-thm-main`) `200`-tier staircase parameters (exact `ℚ`, independent of `d`). -/
def etaQ9 (ℓ : ℕ) : ℚ := (ℓ : ℚ) * (288 / 1000) / 200

def etaB9 (ℓ : ℕ) : ℚ :=
  let eq := etaQ9 ℓ
  min (115 / 1000) (min (385 / 1000 - eq)
    ((985 / 1000 - (3251 / 1000) * eq) / (227351 / 100000)))

/-! #### Internal Pure-`ℤ` Fraction Evaluator for Fast Kernel `decide` over `200` Tiers -/

private structure QFrac where
  n : ℤ
  d : ℤ

private def qfToQ (x : QFrac) : ℚ := (x.n : ℚ) / (x.d : ℚ)
private def qfAdd (x y : QFrac) : QFrac := ⟨x.n * y.d + y.n * x.d, x.d * y.d⟩
private def qfSub (x y : QFrac) : QFrac := ⟨x.n * y.d - y.n * x.d, x.d * y.d⟩
private def qfMul (x y : QFrac) : QFrac := ⟨x.n * y.n, x.d * y.d⟩
private def qfDivPos (x y : QFrac) : QFrac := ⟨x.n * y.d, x.d * y.n⟩
private def qfLeB (x y : QFrac) : Bool := decide (x.n * y.d ≤ y.n * x.d)
private def qfLtB (x y : QFrac) : Bool := decide (x.n * y.d < y.n * x.d)
private def qfMin (x y : QFrac) : QFrac := if qfLeB x y then x else y
private def qfMax (x y : QFrac) : QFrac := if qfLeB x y then y else x

@[simp] private lemma qfMk_n (a b : ℤ) : (⟨a, b⟩ : QFrac).n = a := rfl
@[simp] private lemma qfMk_d (a b : ℤ) : (⟨a, b⟩ : QFrac).d = b := rfl
@[simp] private lemma qfMk_toQ (a b : ℤ) : qfToQ ⟨a, b⟩ = (a : ℚ) / (b : ℚ) := rfl
@[simp] private lemma qfAdd_n (x y : QFrac) : (qfAdd x y).n = x.n * y.d + y.n * x.d := rfl
@[simp] private lemma qfAdd_d (x y : QFrac) : (qfAdd x y).d = x.d * y.d := rfl
@[simp] private lemma qfSub_n (x y : QFrac) : (qfSub x y).n = x.n * y.d - y.n * x.d := rfl
@[simp] private lemma qfSub_d (x y : QFrac) : (qfSub x y).d = x.d * y.d := rfl
@[simp] private lemma qfMul_n (x y : QFrac) : (qfMul x y).n = x.n * y.n := rfl
@[simp] private lemma qfMul_d (x y : QFrac) : (qfMul x y).d = x.d * y.d := rfl
@[simp] private lemma qfDivPos_n (x y : QFrac) : (qfDivPos x y).n = x.n * y.d := rfl
@[simp] private lemma qfDivPos_d (x y : QFrac) : (qfDivPos x y).d = x.d * y.n := rfl

@[simp] private lemma qfMul_toQ (x y : QFrac) :
    qfToQ (qfMul x y) = qfToQ x * qfToQ y := by
  simp only [qfToQ, qfMul]; push_cast
  exact (div_mul_div_comm _ _ _ _).symm

@[simp] private lemma qfDivPos_toQ (x y : QFrac) :
    qfToQ (qfDivPos x y) = qfToQ x / qfToQ y := by
  simp only [qfToQ, qfDivPos]; push_cast
  by_cases hxd : (x.d : ℚ) = 0
  · simp [hxd]
  · by_cases hyn : (y.n : ℚ) = 0
    · simp [hyn]
    · by_cases hyd : (y.d : ℚ) = 0
      · simp [hyd]
      · field_simp

private lemma qfAdd_toQ {x y : QFrac} (hx : x.d ≠ 0) (hy : y.d ≠ 0) :
    qfToQ (qfAdd x y) = qfToQ x + qfToQ y := by
  simp only [qfToQ, qfAdd]; push_cast
  have hxd : (x.d : ℚ) ≠ 0 := by exact_mod_cast hx
  have hyd : (y.d : ℚ) ≠ 0 := by exact_mod_cast hy
  field_simp

private lemma qfSub_toQ {x y : QFrac} (hx : x.d ≠ 0) (hy : y.d ≠ 0) :
    qfToQ (qfSub x y) = qfToQ x - qfToQ y := by
  simp only [qfToQ, qfSub]; push_cast
  have hxd : (x.d : ℚ) ≠ 0 := by exact_mod_cast hx
  have hyd : (y.d : ℚ) ≠ 0 := by exact_mod_cast hy
  field_simp

private lemma qfLeB_iff {x y : QFrac} (hx : 0 < x.d) (hy : 0 < y.d) :
    (qfLeB x y = true) ↔ qfToQ x ≤ qfToQ y := by
  simp only [qfLeB, qfToQ, decide_eq_true_eq]
  have hxd : (0 : ℚ) < (x.d : ℚ) := by exact_mod_cast hx
  have hyd : (0 : ℚ) < (y.d : ℚ) := by exact_mod_cast hy
  rw [div_le_div_iff₀ hxd hyd]
  exact_mod_cast Iff.rfl

private lemma qfLtB_iff {x y : QFrac} (hx : 0 < x.d) (hy : 0 < y.d) :
    (qfLtB x y = true) ↔ qfToQ x < qfToQ y := by
  simp only [qfLtB, qfToQ, decide_eq_true_eq]
  have hxd : (0 : ℚ) < (x.d : ℚ) := by exact_mod_cast hx
  have hyd : (0 : ℚ) < (y.d : ℚ) := by exact_mod_cast hy
  rw [div_lt_div_iff₀ hxd hyd]
  exact_mod_cast Iff.rfl

private lemma qfMin_spec {x y : QFrac} (hx : 0 < x.d) (hy : 0 < y.d) :
    0 < (qfMin x y).d ∧ qfToQ (qfMin x y) = min (qfToQ x) (qfToQ y) := by
  unfold qfMin
  by_cases h : qfLeB x y = true
  · simp only [h, ↓reduceIte]
    exact ⟨hx, (min_eq_left ((qfLeB_iff hx hy).mp h)).symm⟩
  · have hf : qfLeB x y = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hnle : ¬ qfToQ x ≤ qfToQ y := fun hle => h ((qfLeB_iff hx hy).mpr hle)
    exact ⟨hy, (min_eq_right (le_of_not_ge hnle)).symm⟩

private lemma qfMax_spec {x y : QFrac} (hx : 0 < x.d) (hy : 0 < y.d) :
    0 < (qfMax x y).d ∧ qfToQ (qfMax x y) = max (qfToQ x) (qfToQ y) := by
  unfold qfMax
  by_cases h : qfLeB x y = true
  · simp only [h, ↓reduceIte]
    exact ⟨hy, (max_eq_right ((qfLeB_iff hx hy).mp h)).symm⟩
  · have hf : qfLeB x y = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hnle : ¬ qfToQ x ≤ qfToQ y := fun hle => h ((qfLeB_iff hx hy).mpr hle)
    exact ⟨hx, (max_eq_left (le_of_not_ge hnle)).symm⟩

private def beta10LoF : ℕ → QFrac
  | 1 => ⟨59, 196⟩
  | 2 => ⟨23, 54⟩
  | 3 => ⟨197, 390⟩
  | 4 => ⟨165, 293⟩
  | 5 => ⟨137, 225⟩
  | 6 => ⟨205, 317⟩
  | 7 => ⟨167, 246⟩
  | 8 => ⟨41, 58⟩
  | _ => ⟨0, 1⟩

private lemma beta10LoF_spec (p : ℕ) (hp1 : 1 ≤ p) (hp8 : p ≤ 8) :
    0 < (beta10LoF p).d ∧ 0 < (beta10LoF p).n ∧ qfToQ (beta10LoF p) = beta10Lo p := by
  interval_cases p <;> norm_num [beta10LoF, beta10Lo, qfToQ]

private def dLoF : QFrac := ⟨205, 681⟩
private def dHiF : QFrac := ⟨146, 485⟩

private def DsaveF (p : ℕ) (β : QFrac) : QFrac :=
  qfDivPos (qfSub (qfMul ⟨2, 1⟩ β) ⟨1, 1⟩) ⟨(p : ℤ), 1⟩

private def BsaveF (p : ℕ) (β : QFrac) : QFrac :=
  qfDivPos β ⟨(p : ℤ), 1⟩

private def g1LoF (α : QFrac) (p : ℕ) (β : QFrac) : QFrac :=
  qfDivPos (qfMul α (DsaveF p β)) (qfSub ⟨1, 1⟩ dLoF)

private def g1HiF (α : QFrac) (p : ℕ) (β : QFrac) : QFrac :=
  qfDivPos (qfMul α (DsaveF p β)) (qfSub ⟨1, 1⟩ dHiF)

private def g2LoF (α ηB : QFrac) (p : ℕ) (β : QFrac) : QFrac :=
  qfDivPos (qfAdd (qfMul α (DsaveF p β)) (qfMul ηB (BsaveF p β)))
    (qfAdd (qfSub ⟨1, 1⟩ dLoF) (BsaveF p β))

private def tierValLoF (α ηB : QFrac) (p : ℕ) : QFrac :=
  let bp := beta10LoF p
  if qfLeB (g1HiF α p bp) ηB then g2LoF α ηB p bp else g1LoF α p bp

private def bestTierLoF (α ηB : QFrac) : QFrac :=
  List.foldl qfMax ⟨0, 1⟩ ([1, 2, 3, 4, 5, 6, 7, 8].map (tierValLoF α ηB))

private lemma DsaveF_spec (p : ℕ) {β : QFrac} (hb : 0 < β.d) :
    (p : ℤ) > 0 → 0 < (DsaveF p β).d ∧ qfToQ (DsaveF p β) = DsaveQ p (qfToQ β) := by
  intro hpz
  refine ⟨by simp [DsaveF]; positivity, ?_⟩
  unfold DsaveF DsaveQ
  rw [qfDivPos_toQ, qfSub_toQ (ne_of_gt (by simp; positivity)) (by norm_num), qfMul_toQ]
  simp only [qfMk_toQ, Int.cast_ofNat, Int.cast_one, Int.cast_natCast, div_one]

private lemma BsaveF_spec (p : ℕ) {β : QFrac} (hb : 0 < β.d) (hpz : (0 : ℤ) < (p : ℤ)) :
    0 < (BsaveF p β).d ∧ qfToQ (BsaveF p β) = BsaveQ p (qfToQ β) := by
  refine ⟨by simp [BsaveF]; positivity, ?_⟩
  unfold BsaveF BsaveQ
  rw [qfDivPos_toQ]
  simp only [qfMk_toQ, Int.cast_natCast, Int.cast_one, div_one]

private lemma tierValLoF_spec {α ηB : QFrac} (hα : 0 < α.d) (hη : 0 < ηB.d)
    (p : ℕ) (hp1 : 1 ≤ p) (hp8 : p ≤ 8) :
    0 < (tierValLoF α ηB p).d ∧
    qfToQ (tierValLoF α ηB p) = tierValLoQ (qfToQ α) (qfToQ ηB) p := by
  obtain ⟨hbd, hbn, hbq⟩ := beta10LoF_spec p hp1 hp8
  have hpz : (0 : ℤ) < (p : ℤ) := by omega
  obtain ⟨hDs_d, hDs_q⟩ := DsaveF_spec p hbd hpz
  obtain ⟨hBs_d, hBs_q⟩ := BsaveF_spec p hbd hpz
  have hg1Lo_d : 0 < (g1LoF α p (beta10LoF p)).d := by simp [g1LoF, dLoF]; positivity
  have hg1Hi_d : 0 < (g1HiF α p (beta10LoF p)).d := by simp [g1HiF, dHiF]; positivity
  have hg2Lo_d : 0 < (g2LoF α ηB p (beta10LoF p)).d := by
    simp only [g2LoF, dLoF, BsaveF, qfDivPos_d, qfAdd_d, qfAdd_n, qfSub_n, qfSub_d, qfMul_d]
    norm_num
    positivity
  have hg1Lo_eq : qfToQ (g1LoF α p (beta10LoF p)) = g1LoQ (qfToQ α) p (beta10Lo p) := by
    unfold g1LoF g1LoQ dLoF dLoQ
    rw [qfDivPos_toQ, qfMul_toQ, hDs_q, hbq, qfSub_toQ (by norm_num) (by norm_num)]
    simp only [qfMk_toQ, Int.cast_one, Int.cast_ofNat, div_one]
  have hg1Hi_eq : qfToQ (g1HiF α p (beta10LoF p)) = g1HiQ (qfToQ α) p (beta10Lo p) := by
    unfold g1HiF g1HiQ dHiF dHiQ
    rw [qfDivPos_toQ, qfMul_toQ, hDs_q, hbq, qfSub_toQ (by norm_num) (by norm_num)]
    simp only [qfMk_toQ, Int.cast_one, Int.cast_ofNat, div_one]
  have hg2Lo_eq : qfToQ (g2LoF α ηB p (beta10LoF p)) =
      g2LoQ (qfToQ α) (qfToQ ηB) p (beta10Lo p) := by
    unfold g2LoF g2LoQ dLoF dLoQ
    rw [qfDivPos_toQ,
        qfAdd_toQ (ne_of_gt (by simp; positivity)) (ne_of_gt (by simp; positivity)),
        qfAdd_toQ (by norm_num) hBs_d.ne',
        qfSub_toQ (by norm_num) (by norm_num),
        qfMul_toQ, qfMul_toQ, hDs_q, hBs_q, hbq]
    simp only [qfMk_toQ, Int.cast_one, Int.cast_ofNat, div_one]
  unfold tierValLoF tierValLoQ
  dsimp only
  by_cases hcond : qfLeB (g1HiF α p (beta10LoF p)) ηB = true
  · have hq : g1HiQ (qfToQ α) p (beta10Lo p) ≤ qfToQ ηB := by
      rw [← hg1Hi_eq]; exact (qfLeB_iff hg1Hi_d hη).mp hcond
    simp only [hcond, hq, ↓reduceIte]
    exact ⟨hg2Lo_d, hg2Lo_eq⟩
  · have hf : qfLeB (g1HiF α p (beta10LoF p)) ηB = false := Bool.eq_false_iff.mpr hcond
    have hnq : ¬ g1HiQ (qfToQ α) p (beta10Lo p) ≤ qfToQ ηB := by
      rw [← hg1Hi_eq]; exact fun hle => hcond ((qfLeB_iff hg1Hi_d hη).mpr hle)
    simp only [hf, hnq, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hg1Lo_d, hg1Lo_eq⟩

private lemma foldl_qfMax_spec :
    ∀ (ps : List ℕ) (acc : QFrac),
      0 < acc.d →
      (∀ p ∈ ps, 1 ≤ p ∧ p ≤ 8) →
      ∀ {α ηB : QFrac}, 0 < α.d → 0 < ηB.d →
        0 < (List.foldl qfMax acc (ps.map (tierValLoF α ηB))).d ∧
        qfToQ (List.foldl qfMax acc (ps.map (tierValLoF α ηB))) =
          List.foldl max (qfToQ acc) (ps.map (tierValLoQ (qfToQ α) (qfToQ ηB)))
  | [], acc, hacc, _, _, _, _, _ => ⟨hacc, rfl⟩
  | p :: ps, acc, hacc, hps, α, ηB, hα, hη => by
    simp only [List.map_cons, List.foldl_cons]
    have hp := hps p (List.mem_cons.mpr (Or.inl rfl))
    have htv := tierValLoF_spec hα hη p hp.1 hp.2
    have hm := qfMax_spec hacc htv.1
    have ih := foldl_qfMax_spec ps (qfMax acc (tierValLoF α ηB p)) hm.1
      (fun q hq => hps q (List.mem_cons.mpr (Or.inr hq))) hα hη
    rw [hm.2, htv.2] at ih
    exact ih

private lemma bestTierLoF_spec {α ηB : QFrac} (hα : 0 < α.d) (hη : 0 < ηB.d) :
    0 < (bestTierLoF α ηB).d ∧
    qfToQ (bestTierLoF α ηB) = bestTierLoQ (qfToQ α) (qfToQ ηB) := by
  have h := foldl_qfMax_spec [1, 2, 3, 4, 5, 6, 7, 8] ⟨0, 1⟩ (by norm_num)
    (by decide) hα hη
  have h0 : qfToQ ⟨0, 1⟩ = (0 : ℚ) := by norm_num [qfToQ]
  rw [h0] at h
  exact h

private def etaQ8F (ℓ : ℕ) : QFrac :=
  qfDivPos (qfMul ⟨(ℓ : ℤ), 1⟩ ⟨234, 1000⟩) ⟨200, 1⟩

private def etaB8LoF (ℓ : ℕ) : QFrac :=
  let eq := etaQ8F ℓ
  qfMin ⟨120, 1000⟩ (qfMin
    (qfDivPos (qfSub ⟨486, 1000⟩ (qfMul ⟨2, 1⟩ eq)) ⟨101, 100⟩)
    (qfDivPos (qfSub ⟨2465, 10000⟩ (qfMul (qfSub ⟨12005, 10000⟩ (qfDivPos dLoF ⟨2, 1⟩)) eq))
      ⟨6062525, 10000000⟩))

private def etaB8HiF (ℓ : ℕ) : QFrac :=
  let eq := etaQ8F ℓ
  qfMin ⟨120, 1000⟩ (qfMin
    (qfDivPos (qfSub ⟨486, 1000⟩ (qfMul ⟨2, 1⟩ eq)) ⟨101, 100⟩)
    (qfDivPos (qfSub ⟨2465, 10000⟩ (qfMul (qfSub ⟨12005, 10000⟩ (qfDivPos dHiF ⟨2, 1⟩)) eq))
      ⟨6062525, 10000000⟩))

private def etaQ9F (ℓ : ℕ) : QFrac :=
  qfDivPos (qfMul ⟨(ℓ : ℤ), 1⟩ ⟨288, 1000⟩) ⟨200, 1⟩

private def etaB9F (ℓ : ℕ) : QFrac :=
  let eq := etaQ9F ℓ
  qfMin ⟨115, 1000⟩ (qfMin (qfSub ⟨385, 1000⟩ eq)
    (qfDivPos (qfSub ⟨985, 1000⟩ (qfMul ⟨3251, 1000⟩ eq)) ⟨227351, 100000⟩))

private lemma etaQ8F_spec (ℓ : ℕ) : 0 < (etaQ8F ℓ).d ∧ qfToQ (etaQ8F ℓ) = etaQ8 ℓ := by
  refine ⟨by simp [etaQ8F], ?_⟩
  simp [etaQ8F, etaQ8]

private lemma etaB8LoF_spec (ℓ : ℕ) : 0 < (etaB8LoF ℓ).d ∧ qfToQ (etaB8LoF ℓ) = etaB8Lo ℓ := by
  obtain ⟨heq_d, heq_q⟩ := etaQ8F_spec ℓ
  let b1 := qfDivPos (qfSub ⟨486, 1000⟩ (qfMul ⟨2, 1⟩ (etaQ8F ℓ))) ⟨101, 100⟩
  let b2 := qfDivPos (qfSub ⟨2465, 10000⟩
    (qfMul (qfSub ⟨12005, 10000⟩ (qfDivPos dLoF ⟨2, 1⟩)) (etaQ8F ℓ))) ⟨6062525, 10000000⟩
  have hb1_d : 0 < b1.d := by dsimp [b1]; simp; positivity
  have hb2_d : 0 < b2.d := by dsimp [b2, dLoF]; simp; positivity
  have hm1 := qfMin_spec hb1_d hb2_d
  have hm0 := qfMin_spec (by norm_num : 0 < (⟨120, 1000⟩ : QFrac).d) hm1.1
  refine ⟨hm0.1, ?_⟩
  change qfToQ (qfMin ⟨120, 1000⟩ (qfMin b1 b2)) = etaB8Lo ℓ
  rw [hm0.2, hm1.2]
  unfold etaB8Lo dLoQ
  dsimp only [b1, b2, dLoF]
  rw [qfDivPos_toQ, qfSub_toQ (by norm_num) (ne_of_gt (by simp; positivity)),
      qfMul_toQ,
      qfDivPos_toQ, qfSub_toQ (by norm_num) (ne_of_gt (by simp; positivity)),
      qfMul_toQ, qfSub_toQ (by norm_num) (by norm_num), qfDivPos_toQ, heq_q]
  simp only [qfMk_toQ, Int.cast_ofNat, Int.cast_one, div_one]

private lemma etaB8HiF_spec (ℓ : ℕ) : 0 < (etaB8HiF ℓ).d ∧ qfToQ (etaB8HiF ℓ) = etaB8Hi ℓ := by
  obtain ⟨heq_d, heq_q⟩ := etaQ8F_spec ℓ
  let b1 := qfDivPos (qfSub ⟨486, 1000⟩ (qfMul ⟨2, 1⟩ (etaQ8F ℓ))) ⟨101, 100⟩
  let b2 := qfDivPos (qfSub ⟨2465, 10000⟩
    (qfMul (qfSub ⟨12005, 10000⟩ (qfDivPos dHiF ⟨2, 1⟩)) (etaQ8F ℓ))) ⟨6062525, 10000000⟩
  have hb1_d : 0 < b1.d := by dsimp [b1]; simp; positivity
  have hb2_d : 0 < b2.d := by dsimp [b2, dHiF]; simp; positivity
  have hm1 := qfMin_spec hb1_d hb2_d
  have hm0 := qfMin_spec (by norm_num : 0 < (⟨120, 1000⟩ : QFrac).d) hm1.1
  refine ⟨hm0.1, ?_⟩
  change qfToQ (qfMin ⟨120, 1000⟩ (qfMin b1 b2)) = etaB8Hi ℓ
  rw [hm0.2, hm1.2]
  unfold etaB8Hi dHiQ
  dsimp only [b1, b2, dHiF]
  rw [qfDivPos_toQ, qfSub_toQ (by norm_num) (ne_of_gt (by simp; positivity)),
      qfMul_toQ,
      qfDivPos_toQ, qfSub_toQ (by norm_num) (ne_of_gt (by simp; positivity)),
      qfMul_toQ, qfSub_toQ (by norm_num) (by norm_num), qfDivPos_toQ, heq_q]
  simp only [qfMk_toQ, Int.cast_ofNat, Int.cast_one, div_one]

private lemma etaQ9F_spec (ℓ : ℕ) : 0 < (etaQ9F ℓ).d ∧ qfToQ (etaQ9F ℓ) = etaQ9 ℓ := by
  refine ⟨by simp [etaQ9F], ?_⟩
  simp [etaQ9F, etaQ9]

private lemma etaB9F_spec (ℓ : ℕ) : 0 < (etaB9F ℓ).d ∧ qfToQ (etaB9F ℓ) = etaB9 ℓ := by
  obtain ⟨heq_d, heq_q⟩ := etaQ9F_spec ℓ
  let b1 := qfSub ⟨385, 1000⟩ (etaQ9F ℓ)
  let b2 := qfDivPos (qfSub ⟨985, 1000⟩ (qfMul ⟨3251, 1000⟩ (etaQ9F ℓ))) ⟨227351, 100000⟩
  have hb1_d : 0 < b1.d := by dsimp [b1]; simp; positivity
  have hb2_d : 0 < b2.d := by dsimp [b2]; simp; positivity
  have hm1 := qfMin_spec hb1_d hb2_d
  have hm0 := qfMin_spec (by norm_num : 0 < (⟨115, 1000⟩ : QFrac).d) hm1.1
  refine ⟨hm0.1, ?_⟩
  change qfToQ (qfMin ⟨115, 1000⟩ (qfMin b1 b2)) = etaB9 ℓ
  rw [hm0.2, hm1.2]
  unfold etaB9
  dsimp only [b1, b2]
  rw [qfSub_toQ (by norm_num) heq_d.ne',
      qfDivPos_toQ, qfSub_toQ (by norm_num) (ne_of_gt (by simp; positivity)),
      qfMul_toQ, heq_q]
  simp only [qfMk_toQ, Int.cast_ofNat]

private lemma etaB8Hi_nonneg {ℓ : ℕ} (hℓ : ℓ ≤ 200) : 0 ≤ etaB8Hi ℓ := by
  unfold etaB8Hi etaQ8 dHiQ
  have hℓq : (ℓ : ℚ) ≤ 200 := by exact_mod_cast hℓ
  refine le_min (by norm_num) (le_min ?_ ?_)
  · exact div_nonneg (by linarith) (by norm_num)
  · exact div_nonneg (by linarith) (by norm_num)

private lemma etaB9_nonneg {ℓ : ℕ} (hℓ : ℓ ≤ 200) : 0 ≤ etaB9 ℓ := by
  unfold etaB9 etaQ9
  have hℓq : (ℓ : ℚ) ≤ 200 := by exact_mod_cast hℓ
  refine le_min (by norm_num) (le_min (by linarith) ?_)
  exact div_nonneg (by linarith) (by norm_num)

/-- **`D30` Table 1 (`ss-tab-thm8`) Minor-Arc & Structural Margin Ledger:**
1. All `200` tiers of `ℰ_{𝔪₂}` exceed `831 / 50000 = 0.01662` (fixing `H = X^{0.98338}`);
2. Slice A `g₁(0.2340)` at `p = 8` exceeds `1731 / 100000 > 831 / 50000`;
3. Density Hypothesis (`η_Q = 24999 / 100000 < 1/4`) at `p = 8` exceeds `1849 / 100000` (`H = X^{0.98151}`);
4. Dirichlet `Q₁`-uniqueness `η_Q^(ℓ) + η_B^(ℓ) ≤ 285 / 1000 < 2 / 5` across all `200` tiers;
5. Order-`4` Taylor remainder `E_Tay(4) = -3469 / 5000 = -0.6938 < 0`. -/
theorem thm8_minor_and_structural_ledger :
    (∀ ℓ ∈ Finset.Icc 1 200, (831 / 50000 : ℚ) < bestTierLoQ (etaQ8 (ℓ - 1)) (etaB8Lo ℓ)) ∧
    (1731 / 100000 : ℚ) < g1LoQ (234 / 1000) 8 (beta10Lo 8) ∧
    (1849 / 100000 : ℚ) < g1LoQ (24999 / 100000) 8 (beta10Lo 8) ∧
    (∀ ℓ ∈ Finset.Icc 1 200, etaQ8 ℓ + etaB8Hi ℓ ≤ 285 / 1000 ∧ (285 / 1000 : ℚ) < 2 / 5) ∧
    (5 : ℚ) * (60 / 100 + 120 / 1000 - 1) + (5 / 2) * (234 / 1000) + (101 / 100) * (120 / 1000) =
      -3469 / 5000 := by
  have hm2_dec : ∀ ℓ ∈ Finset.Icc 1 200,
      qfLtB ⟨831, 50000⟩ (bestTierLoF (etaQ8F (ℓ - 1)) (etaB8LoF ℓ)) = true := by decide
  have hdir_dec : ∀ ℓ ∈ Finset.Icc 1 200,
      qfLeB (qfAdd (etaQ8F ℓ) (etaB8HiF ℓ)) ⟨285, 1000⟩ = true := by decide
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · intro ℓ hℓ
    have hb := bestTierLoF_spec (etaQ8F_spec (ℓ - 1)).1 (etaB8LoF_spec ℓ).1
    have hlt := (qfLtB_iff (by norm_num) hb.1).mp (hm2_dec ℓ hℓ)
    rw [hb.2, (etaQ8F_spec (ℓ - 1)).2, (etaB8LoF_spec ℓ).2] at hlt
    simpa [qfMk_toQ] using hlt
  · norm_num [g1LoQ, DsaveQ, beta10Lo, dLoQ]
  · norm_num [g1LoQ, DsaveQ, beta10Lo, dLoQ]
  · intro ℓ hℓ
    obtain ⟨heq_d, heq_q⟩ := etaQ8F_spec ℓ
    obtain ⟨heb_d, heb_q⟩ := etaB8HiF_spec ℓ
    have hle := (qfLeB_iff (by simp; positivity) (by norm_num)).mp (hdir_dec ℓ hℓ)
    rw [qfAdd_toQ heq_d.ne' heb_d.ne', heq_q, heb_q] at hle
    simp only [qfMk_toQ, Int.cast_ofNat] at hle
    exact ⟨hle, by norm_num⟩

/-- **`D30` Table 2 (`ss-tab-thm9`) Minor-Arc & Structural Margin Ledger:**
1. All `200` tiers of `ℰ_{𝔪₂}` exceed `2123 / 100000 > 2121 / 100000 = 0.02121`;
2. Slice A `g₁(0.2880)` at `p = 8` exceeds `2131 / 100000 > 2121 / 100000`;
3. Tier `200` width `η_B^(200) = 24356 / 1136755 > 21425 / 1000000 > 21215 / 1000000`;
4. Dirichlet `Q₁`-uniqueness `max_ℓ (η_Q^(ℓ) + η_B^(ℓ)) ≤ 95853029 / 284188750 < 2 / 5`;
5. Primal LS digit room `2 * (288 / 1000) = 576 / 1000 < 720 / 1000`;
6. Order-`6` Taylor remainder `E_Tay(6) = -6377 / 20000 = -0.31885 < 0`;
7. Coprime prime-power exponent `2 * (288 / 1000) + 115 / 1000 - 1 = -309 / 1000 < 0`. -/
theorem thm9_minor_and_structural_ledger :
    (∀ ℓ ∈ Finset.Icc 1 200, (2123 / 100000 : ℚ) < bestTierLoQ (etaQ9 (ℓ - 1)) (etaB9 ℓ)) ∧
    (2131 / 100000 : ℚ) < g1LoQ (288 / 1000) 8 (beta10Lo 8) ∧
    etaB9 200 = 24356 / 1136755 ∧
    (21425 / 1000000 : ℚ) < etaB9 200 ∧
    (∀ ℓ ∈ Finset.Icc 1 200,
      etaQ9 ℓ + etaB9 ℓ ≤ 95853029 / 284188750 ∧ (95853029 / 284188750 : ℚ) < 2 / 5) ∧
    (2 : ℚ) * (288 / 1000) < 720 / 1000 ∧
    (7 : ℚ) * (720 / 1000 + 115 / 1000 - 1) + (5 / 2) * (288 / 1000) +
      (101 / 100) * (115 / 1000) = -6377 / 20000 ∧
    (2 : ℚ) * (288 / 1000) + 115 / 1000 - 1 = -309 / 1000 := by
  have hm2_dec : ∀ ℓ ∈ Finset.Icc 1 200,
      qfLtB ⟨2123, 100000⟩ (bestTierLoF (etaQ9F (ℓ - 1)) (etaB9F ℓ)) = true := by decide
  have hdir_dec : ∀ ℓ ∈ Finset.Icc 1 200,
      qfLeB (qfAdd (etaQ9F ℓ) (etaB9F ℓ)) ⟨95853029, 284188750⟩ = true := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · intro ℓ hℓ
    have hb := bestTierLoF_spec (etaQ9F_spec (ℓ - 1)).1 (etaB9F_spec ℓ).1
    have hlt := (qfLtB_iff (by norm_num) hb.1).mp (hm2_dec ℓ hℓ)
    rw [hb.2, (etaQ9F_spec (ℓ - 1)).2, (etaB9F_spec ℓ).2] at hlt
    simpa [qfMk_toQ] using hlt
  · norm_num [g1LoQ, DsaveQ, beta10Lo, dLoQ]
  · norm_num [etaB9, etaQ9]
  · norm_num [etaB9, etaQ9]
  · intro ℓ hℓ
    obtain ⟨heq_d, heq_q⟩ := etaQ9F_spec ℓ
    obtain ⟨heb_d, heb_q⟩ := etaB9F_spec ℓ
    have hle := (qfLeB_iff (by simp; positivity) (by norm_num)).mp (hdir_dec ℓ hℓ)
    rw [qfAdd_toQ heq_d.ne' heb_d.ne', heq_q, heb_q] at hle
    simp only [qfMk_toQ, Int.cast_ofNat] at hle
    exact ⟨hle, by norm_num⟩

/-! ### 3.4 Universal Continuous Zero-Density Ledgers (`ss-tab-thm8` & `ss-tab-thm9`, Intervals 1–3) -/

/-- Exact tangent line of the concave Montgomery exponent `3(1 - σ)/(2 - σ)` at `s₀`. -/
def montTangent (σ s0 : ℚ) : ℚ :=
  3 * (1 - s0) / (2 - s0) - 3 * (σ - s0) / ((2 - s0) ^ 2)

/-- Exact secant line of the convex Huxley exponent `3(1 - σ)/(3σ - 1)` across `[a, b]`. -/
def huxSecant (σ a b : ℚ) : ℚ :=
  let ga := 3 * (1 - a) / (3 * a - 1)
  let gb := 3 * (1 - b) / (3 * b - 1)
  ga + (gb - ga) / (b - a) * (σ - a)

/-- Algebraic concavity upper bound: `3(1 - σ)/(2 - σ) ≤ montTangent σ s0` for all `σ, s0 < 2`. -/
lemma montgomery_tangent_ub {σ s0 : ℚ} (hσ : σ < 2) (hs0 : s0 < 2) :
    3 * (1 - σ) / (2 - σ) ≤ montTangent σ s0 := by
  unfold montTangent
  have h1 : 0 < 2 - σ := by linarith
  have hdiff : (3 * (1 - s0) / (2 - s0) - 3 * (σ - s0) / ((2 - s0) ^ 2)) -
      3 * (1 - σ) / (2 - σ) = 3 * (σ - s0) ^ 2 / ((2 - s0) ^ 2 * (2 - σ)) := by
    have h1' : 2 - σ ≠ 0 := h1.ne'
    have h2' : 2 - s0 ≠ 0 := by linarith
    field_simp
    ring
  have hnonneg : 0 ≤ 3 * (σ - s0) ^ 2 / ((2 - s0) ^ 2 * (2 - σ)) := by positivity
  linarith

/-- Algebraic convexity upper bound: `3(1 - σ)/(3σ - 1) ≤ huxSecant σ a b` for `1/3 < a ≤ σ ≤ b`. -/
lemma huxley_secant_ub {σ a b : ℚ} (ha : 1 / 3 < a) (hab : a < b) (hlo : a ≤ σ) (hhi : σ ≤ b) :
    3 * (1 - σ) / (3 * σ - 1) ≤ huxSecant σ a b := by
  unfold huxSecant
  dsimp only
  have h1 : 0 < 3 * a - 1 := by linarith
  have h2 : 0 < 3 * b - 1 := by linarith
  have h3 : 0 < 3 * σ - 1 := by linarith
  have hba : b - a ≠ 0 := by linarith
  have hdiff : (3 * (1 - a) / (3 * a - 1) +
      (3 * (1 - b) / (3 * b - 1) - 3 * (1 - a) / (3 * a - 1)) / (b - a) * (σ - a)) -
      3 * (1 - σ) / (3 * σ - 1) =
      18 * (σ - a) * (b - σ) / ((3 * a - 1) * (3 * b - 1) * (3 * σ - 1)) := by
    have h1' : 3 * a - 1 ≠ 0 := h1.ne'
    have h2' : 3 * b - 1 ≠ 0 := h2.ne'
    have h3' : 3 * σ - 1 ≠ 0 := h3.ne'
    field_simp
    ring
  have hnum : 0 ≤ 18 * (σ - a) * (b - σ) := by nlinarith
  have hden : 0 < (3 * a - 1) * (3 * b - 1) * (3 * σ - 1) := by positivity
  have hq : 0 ≤ 18 * (σ - a) * (b - σ) / ((3 * a - 1) * (3 * b - 1) * (3 * σ - 1)) :=
    div_nonneg hnum hden.le
  linarith

/-- Any separately affine function `f : ℚ → ℚ → ℚ` on `[x0, x1] × [y0, y1]` is bounded above by
`M` whenever all four rectangle corners satisfy `≤ M`. -/
private lemma rect_max_of_biv_affine (f : ℚ → ℚ → ℚ) {x0 x1 y0 y1 x y M : ℚ}
    (hx_aff : ∀ u v, (x1 - x0) * f u v = (x1 - u) * f x0 v + (u - x0) * f x1 v)
    (hy_aff : ∀ u v, (y1 - y0) * f u v = (y1 - v) * f u y0 + (v - y0) * f u y1)
    (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hy0 : y0 ≤ y) (hy1 : y ≤ y1)
    (h00 : f x0 y0 ≤ M) (h01 : f x0 y1 ≤ M) (h10 : f x1 y0 ≤ M) (h11 : f x1 y1 ≤ M) :
    f x y ≤ M := by
  have hy_x0 : f x0 y ≤ M := by
    rcases eq_or_lt_of_le (le_trans hy0 hy1) with heq | hlt
    · have : y = y0 := le_antisymm (heq ▸ hy1) hy0; subst this; exact h00
    · have hid := hy_aff x0 y
      have hb : (y1 - y) * f x0 y0 + (y - y0) * f x0 y1 ≤ (y1 - y0) * M := by nlinarith
      nlinarith
  have hy_x1 : f x1 y ≤ M := by
    rcases eq_or_lt_of_le (le_trans hy0 hy1) with heq | hlt
    · have : y = y0 := le_antisymm (heq ▸ hy1) hy0; subst this; exact h10
    · have hid := hy_aff x1 y
      have hb : (y1 - y) * f x1 y0 + (y - y0) * f x1 y1 ≤ (y1 - y0) * M := by nlinarith
      nlinarith
  rcases eq_or_lt_of_le (le_trans hx0 hx1) with heq | hlt
  · have : x = x0 := le_antisymm (heq ▸ hx1) hx0; subst this; exact hy_x0
  · have hid := hx_aff x y
    have hb : (x1 - x) * f x0 y + (x - x0) * f x1 y ≤ (x1 - x0) * M := by nlinarith
    nlinarith

private def montTangentF (σ s0 : QFrac) : QFrac :=
  let d2s := qfSub ⟨2, 1⟩ s0
  qfSub (qfDivPos (qfMul ⟨3, 1⟩ (qfSub ⟨1, 1⟩ s0)) d2s)
    (qfDivPos (qfMul ⟨3, 1⟩ (qfSub σ s0)) (qfMul d2s d2s))

private def huxEndpointF (a : QFrac) : QFrac :=
  qfDivPos (qfMul ⟨3, 1⟩ (qfSub ⟨1, 1⟩ a)) (qfSub (qfMul ⟨3, 1⟩ a) ⟨1, 1⟩)

private lemma montTangentF_spec {σ s0 : QFrac} (hσ : 0 < σ.d) (hs0 : 0 < s0.d)
    (hs0_lt2 : s0.n < 2 * s0.d) :
    0 < (montTangentF σ s0).d ∧
    qfToQ (montTangentF σ s0) = montTangent (qfToQ σ) (qfToQ s0) := by
  have hd2s_n : 0 < 2 * s0.d - s0.n := by omega
  have hd : 0 < (montTangentF σ s0).d := by
    simp only [montTangentF, qfSub_d, qfDivPos_d, qfMul_d, qfSub_n, qfMul_n]
    have : 2 * s0.d - s0.n * 1 = 2 * s0.d - s0.n := by ring
    rw [this]
    positivity
  refine ⟨hd, ?_⟩
  unfold montTangentF montTangent
  dsimp only
  have hd2s_pos : 0 < (qfSub ⟨2, 1⟩ s0).d := by simp; positivity
  have hd2s_n_pos : 0 < (qfSub ⟨2, 1⟩ s0).n := by simp; omega
  rw [qfSub_toQ (ne_of_gt (by simp; positivity)) (ne_of_gt (by simp; positivity)),
      qfDivPos_toQ, qfDivPos_toQ, qfMul_toQ, qfMul_toQ, qfMul_toQ,
      qfSub_toQ (by norm_num) hs0.ne',
      qfSub_toQ (by norm_num) hs0.ne',
      qfSub_toQ hσ.ne' hs0.ne']
  simp only [qfMk_toQ, Int.cast_ofNat, Int.cast_one, div_one]
  ring

private lemma huxEndpointF_at_left {a b : QFrac} (ha : 0 < a.d)
    (ha_gt : a.d < 3 * a.n) :
    0 < (huxEndpointF a).d ∧
    qfToQ (huxEndpointF a) = huxSecant (qfToQ a) (qfToQ a) (qfToQ b) := by
  have h3a_n : 0 < 3 * a.n - a.d := by omega
  have hd : 0 < (huxEndpointF a).d := by
    simp only [huxEndpointF, qfDivPos_d, qfMul_d, qfSub_d, qfSub_n, qfMul_n]
    have : 3 * a.n * 1 - 1 * (1 * a.d) = 3 * a.n - a.d := by ring
    rw [this]
    positivity
  refine ⟨hd, ?_⟩
  unfold huxEndpointF huxSecant
  dsimp only
  rw [qfDivPos_toQ, qfMul_toQ, qfSub_toQ (by norm_num) ha.ne',
      qfSub_toQ (ne_of_gt (by simp; positivity)) (by norm_num), qfMul_toQ]
  simp only [qfMk_toQ, Int.cast_ofNat, Int.cast_one, div_one]
  ring

private lemma huxEndpointF_at_right {a b : QFrac} (hb : 0 < b.d)
    (hb_gt : b.d < 3 * b.n) (hab : qfToQ a < qfToQ b) :
    0 < (huxEndpointF b).d ∧
    qfToQ (huxEndpointF b) = huxSecant (qfToQ b) (qfToQ a) (qfToQ b) := by
  have h3b_n : 0 < 3 * b.n - b.d := by omega
  have hd : 0 < (huxEndpointF b).d := by
    simp only [huxEndpointF, qfDivPos_d, qfMul_d, qfSub_d, qfSub_n, qfMul_n]
    have : 3 * b.n * 1 - 1 * (1 * b.d) = 3 * b.n - b.d := by ring
    rw [this]
    positivity
  refine ⟨hd, ?_⟩
  unfold huxEndpointF huxSecant
  dsimp only
  have hne : qfToQ b - qfToQ a ≠ 0 := by linarith
  rw [qfDivPos_toQ, qfMul_toQ, qfSub_toQ (by norm_num) hb.ne',
      qfSub_toQ (ne_of_gt (by simp; positivity)) (by norm_num), qfMul_toQ]
  simp only [qfMk_toQ, Int.cast_ofNat, Int.cast_one, div_one]
  rw [div_mul_cancel₀ _ hne]
  ring

private def thm8ValF (a2val rho sig tau : QFrac) : QFrac :=
  qfSub (qfSub (qfMul a2val (qfAdd (qfMul ⟨2, 1⟩ rho) tau))
    (qfMul ⟨99, 100⟩ (qfSub ⟨1, 1⟩ sig)))
    (qfMul ⟨205, 1362⟩ rho)

private lemma thm8ValF_le_iff {a2val rho sig tau : QFrac}
    (ha2 : 0 < a2val.d) (hr : 0 < rho.d) (hs : 0 < sig.d) (ht : 0 < tau.d) :
    (qfLeB (thm8ValF a2val rho sig tau) ⟨-999, 1000000⟩ = true) ↔
      qfToQ a2val * (2 * qfToQ rho + qfToQ tau) - (99 / 100) * (1 - qfToQ sig) -
        (dLoQ / 2) * qfToQ rho ≤ -999 / 1000000 := by
  have hd : 0 < (thm8ValF a2val rho sig tau).d := by simp [thm8ValF]; positivity
  rw [qfLeB_iff hd (by norm_num)]
  unfold thm8ValF dLoQ
  rw [qfSub_toQ (ne_of_gt (by simp; positivity)) (ne_of_gt (by simp; positivity)),
      qfSub_toQ (ne_of_gt (by simp; positivity)) (ne_of_gt (by simp; positivity)),
      qfMul_toQ, qfAdd_toQ (ne_of_gt (by simp; positivity)) ht.ne',
      qfMul_toQ, qfMul_toQ, qfSub_toQ (by norm_num) hs.ne', qfMul_toQ]
  simp only [qfMk_toQ, Int.cast_ofNat, Int.cast_one, Int.cast_neg, div_one]
  have hdlo : (205 : ℚ) / 1362 = 205 / 681 / 2 := by norm_num
  have hrhs : (-999 : ℚ) / 1000000 = -(999 / 1000000) := by norm_num
  rw [hdlo, hrhs]

private def thm9ValF (a1val a2val rho sig tau : QFrac) : QFrac :=
  qfAdd (qfSub (qfSub
    (qfMul ⟨1, 2⟩ (qfAdd (qfMul a1val (qfAdd rho tau))
      (qfMul a2val (qfAdd (qfMul ⟨2, 1⟩ rho) tau))))
    (qfMul ⟨99, 100⟩ (qfSub ⟨1, 1⟩ sig)))
    (qfMul ⟨205, 1362⟩ rho))
    ⟨2, 10000⟩

private lemma thm9ValF_le_iff {a1val a2val rho sig tau : QFrac}
    (ha1 : 0 < a1val.d) (ha2 : 0 < a2val.d) (hr : 0 < rho.d) (hs : 0 < sig.d) (ht : 0 < tau.d) :
    (qfLeB (thm9ValF a1val a2val rho sig tau) ⟨-10808, 1000000⟩ = true) ↔
      (1 / 2) * (qfToQ a1val * (qfToQ rho + qfToQ tau) +
          qfToQ a2val * (2 * qfToQ rho + qfToQ tau)) -
        (99 / 100) * (1 - qfToQ sig) - (dLoQ / 2) * qfToQ rho + 2 / 10000 ≤ -10808 / 1000000 := by
  have hd : 0 < (thm9ValF a1val a2val rho sig tau).d := by simp [thm9ValF]; positivity
  rw [qfLeB_iff hd (by norm_num)]
  unfold thm9ValF dLoQ
  rw [qfAdd_toQ (ne_of_gt (by simp; positivity)) (by norm_num),
      qfSub_toQ (ne_of_gt (by simp; positivity)) (ne_of_gt (by simp; positivity)),
      qfSub_toQ (ne_of_gt (by simp; positivity)) (ne_of_gt (by simp; positivity)),
      qfMul_toQ, qfAdd_toQ (ne_of_gt (by simp; positivity)) (ne_of_gt (by simp; positivity)),
      qfMul_toQ, qfAdd_toQ hr.ne' ht.ne',
      qfMul_toQ, qfAdd_toQ (ne_of_gt (by simp; positivity)) ht.ne',
      qfMul_toQ, qfMul_toQ, qfSub_toQ (by norm_num) hs.ne', qfMul_toQ]
  simp only [qfMk_toQ, Int.cast_ofNat, Int.cast_one, Int.cast_neg, div_one]
  have hdlo : (205 : ℚ) / 1362 = 205 / 681 / 2 := by norm_num
  have hrhs : (-10808 : ℚ) / 1000000 = -(10808 / 1000000) := by norm_num
  rw [hdlo, hrhs]

private lemma thm8_combine_ub {A σ ϱ tau d ub M : ℚ}
    (hAu : A * (1 - σ) ≤ ub)
    (htau_pos : 0 ≤ 2 * ϱ + tau)
    (hd : dLoQ ≤ d) (hϱ : 0 ≤ ϱ)
    (hlin : ub * (2 * ϱ + tau) - (99 / 100) * (1 - σ) - (dLoQ / 2) * ϱ ≤ M) :
    (A * (2 * ϱ + tau) - 99 / 100) * (1 - σ) - (d / 2) * ϱ ≤ M := by
  have hm := mul_le_mul_of_nonneg_right hAu htau_pos
  have hd_mul : (dLoQ / 2) * ϱ ≤ (d / 2) * ϱ :=
    mul_le_mul_of_nonneg_right (by linarith) hϱ
  linarith

private lemma thm9_combine_ub {A1 A2 σ ϱ tau d ub1 ub2 M : ℚ}
    (hA1u : A1 * (1 - σ) ≤ ub1) (hA2u : A2 * (1 - σ) ≤ ub2)
    (ht1 : 0 ≤ ϱ + tau) (ht2 : 0 ≤ 2 * ϱ + tau)
    (hd : dLoQ ≤ d) (hϱ : 0 ≤ ϱ)
    (hlin : (1 / 2) * (ub1 * (ϱ + tau) + ub2 * (2 * ϱ + tau)) -
      (99 / 100) * (1 - σ) - (dLoQ / 2) * ϱ + 2 / 10000 ≤ M) :
    ((1 / 2) * (A1 * (ϱ + tau) + A2 * (2 * ϱ + tau)) - 99 / 100) * (1 - σ) -
      (d / 2) * ϱ + 2 / 10000 ≤ M := by
  have hm1 := mul_le_mul_of_nonneg_right hA1u ht1
  have hm2 := mul_le_mul_of_nonneg_right hA2u ht2
  have hd_mul : (dLoQ / 2) * ϱ ≤ (d / 2) * ϱ :=
    mul_le_mul_of_nonneg_right (by linarith) hϱ
  linarith

private def thm8Int1CornerF (ℓ : ℕ) : Bool :=
  let eq := etaQ8F ℓ
  let tau := qfMul ⟨101, 100⟩ (etaB8HiF ℓ)
  let chkM (a b s0 : QFrac) : Bool :=
    [⟨0, 1⟩, eq].all fun rho =>
      [a, b].all fun sig =>
        qfLeB (thm8ValF (montTangentF sig s0) rho sig tau) ⟨-999, 1000000⟩
  let chkH (a b : QFrac) : Bool :=
    [⟨0, 1⟩, eq].all fun rho =>
      qfLeB (thm8ValF (qfAdd (huxEndpointF a) (qfMul ⟨1, 1000⟩ (qfSub ⟨1, 1⟩ a))) rho a tau)
        ⟨-999, 1000000⟩ &&
      qfLeB (thm8ValF (qfAdd (huxEndpointF b) (qfMul ⟨1, 1000⟩ (qfSub ⟨1, 1⟩ b))) rho b tau)
        ⟨-999, 1000000⟩
  chkM ⟨1, 2⟩ ⟨5, 8⟩ ⟨1, 2⟩ &&
    (chkM ⟨5, 8⟩ ⟨3, 4⟩ ⟨3, 4⟩ &&
      (chkH ⟨3, 4⟩ ⟨31, 40⟩ && chkH ⟨31, 40⟩ ⟨4, 5⟩))

private def thm9Int1CornerF (ℓ : ℕ) : Bool :=
  let eq := etaQ9F ℓ
  let tau := qfMul ⟨101, 100⟩ (etaB9F ℓ)
  let chkM (a b s0 : QFrac) : Bool :=
    [⟨0, 1⟩, eq].all fun rho =>
      [a, b].all fun sig =>
        let tm := montTangentF sig s0
        qfLeB (thm9ValF tm tm rho sig tau) ⟨-10808, 1000000⟩
  let chkH (a b : QFrac) : Bool :=
    [⟨0, 1⟩, eq].all fun rho =>
      qfLeB (thm9ValF (montTangentF a ⟨3, 4⟩)
        (qfAdd (huxEndpointF a) (qfMul ⟨1, 1000⟩ (qfSub ⟨1, 1⟩ a))) rho a tau)
        ⟨-10808, 1000000⟩ &&
      qfLeB (thm9ValF (montTangentF b ⟨3, 4⟩)
        (qfAdd (huxEndpointF b) (qfMul ⟨1, 1000⟩ (qfSub ⟨1, 1⟩ b))) rho b tau)
        ⟨-10808, 1000000⟩
  chkM ⟨1, 2⟩ ⟨5, 8⟩ ⟨1, 2⟩ &&
    (chkM ⟨5, 8⟩ ⟨3, 4⟩ ⟨3, 4⟩ &&
      (chkH ⟨3, 4⟩ ⟨31, 40⟩ && chkH ⟨31, 40⟩ ⟨4, 5⟩))

private lemma thm8_int1_corners_dec : ∀ ℓ ∈ Finset.Icc 1 200, thm8Int1CornerF ℓ = true := by decide
private lemma thm9_int1_corners_dec : ∀ ℓ ∈ Finset.Icc 1 200, thm9Int1CornerF ℓ = true := by decide

/-- **`D30` Theorem 5.1(1) (`ss-tab-thm8`) Complete Zero-Density Ledger (Intervals 1 & 2):**
Taking the published Montgomery (`A ≤ 3/(2-σ)` on `[1/2, 3/4]`), Huxley (`A ≤ 3/(3σ-1) + 1/1000`
on `[3/4, 4/5]`), and Jutila (`A ≤ 2001/1000` on `[4/5, 1]`) family zero-density exponents as
hypotheses, proves **universally for all `ℓ ∈ [1, 200]`, all `ϱ ∈ [0, η_Q^(ℓ)]`, and all
`σ ∈ [1/2, 4/5]`** that the Interval-1 exponent is `≤ -999 / 1000000 < 0`, and on `[4/5, 1]` the
slope is `≤ -5085 / 100000 < 0`. -/
theorem thm8_zero_density_ledger :
    (∀ ℓ ∈ Finset.Icc 1 200, ∀ d : ℚ, dLoQ ≤ d → d ≤ dHiQ →
      ∀ ϱ σ A : ℚ, 0 ≤ ϱ → ϱ ≤ etaQ8 ℓ → 1 / 2 ≤ σ → σ ≤ 4 / 5 →
      (σ ≤ 3 / 4 → A ≤ 3 / (2 - σ)) →
      (3 / 4 ≤ σ → A ≤ 3 / (3 * σ - 1) + 1 / 1000) →
      (A * (2 * ϱ + (101 / 100) * etaB8Hi ℓ) - 99 / 100) * (1 - σ) - (d / 2) * ϱ ≤
        -999 / 1000000) ∧
    (∀ ℓ ∈ Finset.Icc 1 200, ∀ A : ℚ, A ≤ 2001 / 1000 →
      A * (2 * etaQ8 ℓ + (101 / 100) * etaB8Hi ℓ) - 99 / 100 ≤ -5085 / 100000) := by
  constructor
  · intro ℓ hℓ d hd_lo _ ϱ σ A hϱ0 hϱ1 hσ0 hσ1 hM hH
    have hc := thm8_int1_corners_dec ℓ hℓ
    unfold thm8Int1CornerF at hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hc
    obtain ⟨⟨⟨hm1_0a, hm1_0b⟩, ⟨hm1_1a, hm1_1b⟩⟩,
            ⟨⟨hm2_0a, hm2_0b⟩, ⟨hm2_1a, hm2_1b⟩⟩,
            ⟨⟨hh1_0a, hh1_0b⟩, ⟨hh1_1a, hh1_1b⟩⟩,
            ⟨⟨hh2_0a, hh2_0b⟩, ⟨hh2_1a, hh2_1b⟩⟩⟩ := hc
    obtain ⟨heq_d, heq_q⟩ := etaQ8F_spec ℓ
    obtain ⟨heb_d, heb_q⟩ := etaB8HiF_spec ℓ
    have htau_d : 0 < (qfMul ⟨101, 100⟩ (etaB8HiF ℓ)).d := by simp; positivity
    have htau_eq : qfToQ (qfMul ⟨101, 100⟩ (etaB8HiF ℓ)) = (101 / 100) * etaB8Hi ℓ := by
      simp [heb_q]
    have hℓ_hi : ℓ ≤ 200 := (Finset.mem_Icc.mp hℓ).2
    have heb_nonneg : 0 ≤ etaB8Hi ℓ := etaB8Hi_nonneg hℓ_hi
    have h2rt_nonneg : 0 ≤ 2 * ϱ + (101 / 100) * etaB8Hi ℓ := by linarith
    have h1s_nonneg : 0 ≤ 1 - σ := by linarith
    rcases le_total σ (5 / 8) with h58 | h58
    · have hA := hM (by linarith)
      have hAu : A * (1 - σ) ≤ montTangent σ (1 / 2) := by
        calc A * (1 - σ) ≤ (3 / (2 - σ)) * (1 - σ) := mul_le_mul_of_nonneg_right hA h1s_nonneg
          _ = 3 * (1 - σ) / (2 - σ) := by ring
          _ ≤ montTangent σ (1 / 2) := montgomery_tangent_ub (by linarith) (by norm_num)
      have ht_a := montTangentF_spec (σ := ⟨1, 2⟩) (s0 := ⟨1, 2⟩) (by norm_num) (by norm_num)
        (by norm_num)
      have ht_b := montTangentF_spec (σ := ⟨5, 8⟩) (s0 := ⟨1, 2⟩) (by norm_num) (by norm_num)
        (by norm_num)
      have hc00 := (thm8ValF_le_iff ht_a.1 (by norm_num) (by norm_num) htau_d).mp hm1_0a
      have hc01 := (thm8ValF_le_iff ht_b.1 (by norm_num) (by norm_num) htau_d).mp hm1_0b
      have hc10 := (thm8ValF_le_iff ht_a.1 heq_d (by norm_num) htau_d).mp hm1_1a
      have hc11 := (thm8ValF_le_iff ht_b.1 heq_d (by norm_num) htau_d).mp hm1_1b
      rw [ht_a.2, htau_eq] at hc00 hc10
      rw [ht_b.2, htau_eq] at hc01 hc11
      rw [heq_q] at hc10 hc11
      simp only [qfMk_toQ, Int.cast_zero, Int.cast_one, Int.cast_ofNat, zero_div] at hc00 hc01 hc10 hc11
      have hlin := rect_max_of_biv_affine
        (fun u v => montTangent v (1 / 2) * (2 * u + (101 / 100) * etaB8Hi ℓ) -
          (99 / 100) * (1 - v) - (dLoQ / 2) * u)
        (x0 := 0) (x1 := etaQ8 ℓ) (y0 := 1 / 2) (y1 := 5 / 8) (M := -999 / 1000000)
        (fun u v => by ring) (fun u v => by unfold montTangent; ring)
        hϱ0 hϱ1 hσ0 h58 hc00 hc01 hc10 hc11
      exact thm8_combine_ub hAu h2rt_nonneg hd_lo hϱ0 hlin
    · rcases le_total σ (3 / 4) with h34 | h34
      · have hA := hM h34
        have hAu : A * (1 - σ) ≤ montTangent σ (3 / 4) := by
          calc A * (1 - σ) ≤ (3 / (2 - σ)) * (1 - σ) := mul_le_mul_of_nonneg_right hA h1s_nonneg
            _ = 3 * (1 - σ) / (2 - σ) := by ring
            _ ≤ montTangent σ (3 / 4) := montgomery_tangent_ub (by linarith) (by norm_num)
        have ht_a := montTangentF_spec (σ := ⟨5, 8⟩) (s0 := ⟨3, 4⟩) (by norm_num) (by norm_num)
          (by norm_num)
        have ht_b := montTangentF_spec (σ := ⟨3, 4⟩) (s0 := ⟨3, 4⟩) (by norm_num) (by norm_num)
          (by norm_num)
        have hc00 := (thm8ValF_le_iff ht_a.1 (by norm_num) (by norm_num) htau_d).mp hm2_0a
        have hc01 := (thm8ValF_le_iff ht_b.1 (by norm_num) (by norm_num) htau_d).mp hm2_0b
        have hc10 := (thm8ValF_le_iff ht_a.1 heq_d (by norm_num) htau_d).mp hm2_1a
        have hc11 := (thm8ValF_le_iff ht_b.1 heq_d (by norm_num) htau_d).mp hm2_1b
        rw [ht_a.2, htau_eq] at hc00 hc10
        rw [ht_b.2, htau_eq] at hc01 hc11
        rw [heq_q] at hc10 hc11
        simp only [qfMk_toQ, Int.cast_zero, Int.cast_one, Int.cast_ofNat, zero_div] at hc00 hc01 hc10 hc11
        have hlin := rect_max_of_biv_affine
          (fun u v => montTangent v (3 / 4) * (2 * u + (101 / 100) * etaB8Hi ℓ) -
            (99 / 100) * (1 - v) - (dLoQ / 2) * u)
          (x0 := 0) (x1 := etaQ8 ℓ) (y0 := 5 / 8) (y1 := 3 / 4) (M := -999 / 1000000)
          (fun u v => by ring) (fun u v => by unfold montTangent; ring)
          hϱ0 hϱ1 h58 h34 hc00 hc01 hc10 hc11
        exact thm8_combine_ub hAu h2rt_nonneg hd_lo hϱ0 hlin
      · rcases le_total σ (31 / 40) with h31 | h31
        · have hA := hH h34
          have hAu : A * (1 - σ) ≤ huxSecant σ (3 / 4) (31 / 40) + (1 / 1000) * (1 - σ) := by
            have hs := huxley_secant_ub (a := 3 / 4) (b := 31 / 40) (by norm_num) (by norm_num)
              h34 h31
            have hmul := mul_le_mul_of_nonneg_right hA h1s_nonneg
            have heq : (3 / (3 * σ - 1) + 1 / 1000) * (1 - σ) =
                3 * (1 - σ) / (3 * σ - 1) + (1 / 1000) * (1 - σ) := by ring
            linarith
          obtain ⟨hh_a_d, hh_a_q⟩ := huxEndpointF_at_left (a := ⟨3, 4⟩) (b := ⟨31, 40⟩) (by norm_num)
            (by norm_num)
          obtain ⟨hh_b_d, hh_b_q⟩ := huxEndpointF_at_right (a := ⟨3, 4⟩) (b := ⟨31, 40⟩) (by norm_num)
            (by norm_num) (by norm_num [qfMk_toQ])
          have ha2_a_d : 0 < (qfAdd (huxEndpointF ⟨3, 4⟩)
              (qfMul ⟨1, 1000⟩ (qfSub ⟨1, 1⟩ ⟨3, 4⟩))).d := by simp; positivity
          have ha2_b_d : 0 < (qfAdd (huxEndpointF ⟨31, 40⟩)
              (qfMul ⟨1, 1000⟩ (qfSub ⟨1, 1⟩ ⟨31, 40⟩))).d := by simp; positivity
          have hc00 := (thm8ValF_le_iff ha2_a_d (by norm_num) (by norm_num) htau_d).mp hh1_0a
          have hc01 := (thm8ValF_le_iff ha2_b_d (by norm_num) (by norm_num) htau_d).mp hh1_0b
          have hc10 := (thm8ValF_le_iff ha2_a_d heq_d (by norm_num) htau_d).mp hh1_1a
          have hc11 := (thm8ValF_le_iff ha2_b_d heq_d (by norm_num) htau_d).mp hh1_1b
          rw [qfAdd_toQ hh_a_d.ne' (by norm_num), qfMul_toQ,
              qfSub_toQ (by norm_num) (by norm_num), hh_a_q, htau_eq] at hc00 hc10
          rw [qfAdd_toQ hh_b_d.ne' (by norm_num), qfMul_toQ,
              qfSub_toQ (by norm_num) (by norm_num), hh_b_q, htau_eq] at hc01 hc11
          rw [heq_q] at hc10 hc11
          simp only [qfMk_toQ, Int.cast_zero, Int.cast_one, Int.cast_ofNat, div_one] at hc00 hc01 hc10 hc11
          have hlin := rect_max_of_biv_affine
            (fun u v => (huxSecant v (3 / 4) (31 / 40) + (1 / 1000) * (1 - v)) *
              (2 * u + (101 / 100) * etaB8Hi ℓ) - (99 / 100) * (1 - v) - (dLoQ / 2) * u)
            (x0 := 0) (x1 := etaQ8 ℓ) (y0 := 3 / 4) (y1 := 31 / 40) (M := -999 / 1000000)
            (fun u v => by ring) (fun u v => by unfold huxSecant; dsimp only; ring)
            hϱ0 hϱ1 h34 h31 hc00 hc01 hc10 hc11
          exact thm8_combine_ub hAu h2rt_nonneg hd_lo hϱ0 hlin
        · have hA := hH h34
          have hAu : A * (1 - σ) ≤ huxSecant σ (31 / 40) (4 / 5) + (1 / 1000) * (1 - σ) := by
            have hs := huxley_secant_ub (a := 31 / 40) (b := 4 / 5) (by norm_num) (by norm_num)
              h31 hσ1
            have hmul := mul_le_mul_of_nonneg_right hA h1s_nonneg
            have heq : (3 / (3 * σ - 1) + 1 / 1000) * (1 - σ) =
                3 * (1 - σ) / (3 * σ - 1) + (1 / 1000) * (1 - σ) := by ring
            linarith
          obtain ⟨hh_a_d, hh_a_q⟩ := huxEndpointF_at_left (a := ⟨31, 40⟩) (b := ⟨4, 5⟩) (by norm_num)
            (by norm_num)
          obtain ⟨hh_b_d, hh_b_q⟩ := huxEndpointF_at_right (a := ⟨31, 40⟩) (b := ⟨4, 5⟩) (by norm_num)
            (by norm_num) (by norm_num [qfMk_toQ])
          have ha2_a_d : 0 < (qfAdd (huxEndpointF ⟨31, 40⟩)
              (qfMul ⟨1, 1000⟩ (qfSub ⟨1, 1⟩ ⟨31, 40⟩))).d := by simp; positivity
          have ha2_b_d : 0 < (qfAdd (huxEndpointF ⟨4, 5⟩)
              (qfMul ⟨1, 1000⟩ (qfSub ⟨1, 1⟩ ⟨4, 5⟩))).d := by simp; positivity
          have hc00 := (thm8ValF_le_iff ha2_a_d (by norm_num) (by norm_num) htau_d).mp hh2_0a
          have hc01 := (thm8ValF_le_iff ha2_b_d (by norm_num) (by norm_num) htau_d).mp hh2_0b
          have hc10 := (thm8ValF_le_iff ha2_a_d heq_d (by norm_num) htau_d).mp hh2_1a
          have hc11 := (thm8ValF_le_iff ha2_b_d heq_d (by norm_num) htau_d).mp hh2_1b
          rw [qfAdd_toQ hh_a_d.ne' (by norm_num), qfMul_toQ,
              qfSub_toQ (by norm_num) (by norm_num), hh_a_q, htau_eq] at hc00 hc10
          rw [qfAdd_toQ hh_b_d.ne' (by norm_num), qfMul_toQ,
              qfSub_toQ (by norm_num) (by norm_num), hh_b_q, htau_eq] at hc01 hc11
          rw [heq_q] at hc10 hc11
          simp only [qfMk_toQ, Int.cast_zero, Int.cast_one, Int.cast_ofNat, div_one] at hc00 hc01 hc10 hc11
          have hlin := rect_max_of_biv_affine
            (fun u v => (huxSecant v (31 / 40) (4 / 5) + (1 / 1000) * (1 - v)) *
              (2 * u + (101 / 100) * etaB8Hi ℓ) - (99 / 100) * (1 - v) - (dLoQ / 2) * u)
            (x0 := 0) (x1 := etaQ8 ℓ) (y0 := 31 / 40) (y1 := 4 / 5) (M := -999 / 1000000)
            (fun u v => by ring) (fun u v => by unfold huxSecant; dsimp only; ring)
            hϱ0 hϱ1 h31 hσ1 hc00 hc01 hc10 hc11
          exact thm8_combine_ub hAu h2rt_nonneg hd_lo hϱ0 hlin
  · have hdec : ∀ ℓ ∈ Finset.Icc 1 200,
        qfLeB (qfSub (qfMul ⟨2001, 1000⟩
          (qfAdd (qfMul ⟨2, 1⟩ (etaQ8F ℓ)) (qfMul ⟨101, 100⟩ (etaB8HiF ℓ)))) ⟨99, 100⟩)
          ⟨-5085, 100000⟩ = true := by decide
    intro ℓ hℓ A hA
    obtain ⟨heq_d, heq_q⟩ := etaQ8F_spec ℓ
    obtain ⟨heb_d, heb_q⟩ := etaB8HiF_spec ℓ
    have hd_lhs : 0 < (qfSub (qfMul ⟨2001, 1000⟩
        (qfAdd (qfMul ⟨2, 1⟩ (etaQ8F ℓ)) (qfMul ⟨101, 100⟩ (etaB8HiF ℓ)))) ⟨99, 100⟩).d := by
      simp; positivity
    have h1 := (qfLeB_iff hd_lhs (by norm_num)).mp (hdec ℓ hℓ)
    rw [qfSub_toQ (ne_of_gt (by simp; positivity)) (by norm_num),
        qfMul_toQ, qfAdd_toQ (ne_of_gt (by simp; positivity)) (ne_of_gt (by simp; positivity)),
        qfMul_toQ, qfMul_toQ, heq_q, heb_q] at h1
    simp only [qfMk_toQ, Int.cast_ofNat, Int.cast_one, Int.cast_neg, div_one] at h1
    have hℓ_hi : ℓ ≤ 200 := (Finset.mem_Icc.mp hℓ).2
    have heb_pos : 0 ≤ etaB8Hi ℓ := etaB8Hi_nonneg hℓ_hi
    have heq_pos : 0 ≤ etaQ8 ℓ := by unfold etaQ8; positivity
    have hpos : 0 ≤ 2 * etaQ8 ℓ + (101 / 100) * etaB8Hi ℓ := by linarith
    have hmul := mul_le_mul_of_nonneg_right hA hpos
    linarith

/-- **`D30` Theorem 6.1 (`ss-tab-thm9`) Complete Zero-Density Ledger (Intervals 1, 2, & 3):**
1. **Interval 1 (`σ ∈ [1/2, 4/5]`, `ϱ ∈ [0, η_Q^(ℓ)]`):** Under Montgomery (`A₁ ≤ 3/(2-σ)`) and
   Montgomery/Huxley (`A₂ ≤ 3/(2-σ)` on `[1/2, 3/4]`, `A₂ ≤ 3/(3σ-1) + 1/1000` on `[3/4, 4/5]`),
   the exponent is `≤ -10808 / 1000000 < 0` universally across all `200` tiers and continuous `(ϱ, σ)`.
2. **Interval 2 (`σ ∈ [4/5, 1]`):** With Montgomery `A₁ ≤ 5/2` and Jutila `A₂ ≤ 2001/1000`, the
   slope is `≤ -5010 / 1000000 < 0` across all `200` tiers; with Jutila `A₁, A₂ ≤ 2002/1000`,
   the slope deepens to `≤ -8181 / 100000 < 0`.
3. **Interval 3 (`r > R_VK = (log X)^{100000}`):** `max_ℓ (2η_Q^(ℓ) + 1.01η_B^(ℓ)) = 168161 / 281375`,
   and for any `d ≥ 205 / 681`, `-100000 * (d / 2) + (2001 / 1000) * (168161 / 281375) * 10000 + 14 < -3078`. -/
theorem thm9_zero_density_ledger :
    (∀ ℓ ∈ Finset.Icc 1 200, ∀ d : ℚ, dLoQ ≤ d →
      ∀ ϱ σ A1 A2 : ℚ, 0 ≤ ϱ → ϱ ≤ etaQ9 ℓ → 1 / 2 ≤ σ → σ ≤ 4 / 5 →
      A1 ≤ 3 / (2 - σ) →
      (σ ≤ 3 / 4 → A2 ≤ 3 / (2 - σ)) →
      (3 / 4 ≤ σ → A2 ≤ 3 / (3 * σ - 1) + 1 / 1000) →
      ((1 / 2) * (A1 * (ϱ + (101 / 100) * etaB9 ℓ) + A2 * (2 * ϱ + (101 / 100) * etaB9 ℓ)) -
        99 / 100) * (1 - σ) - (d / 2) * ϱ + 2 / 10000 ≤ -10808 / 1000000) ∧
    (∀ ℓ ∈ Finset.Icc 1 200, ∀ A1 A2 : ℚ, A1 ≤ 5 / 2 → A2 ≤ 2001 / 1000 →
      (1 / 2) * (A1 * (etaQ9 ℓ + (101 / 100) * etaB9 ℓ) +
        A2 * (2 * etaQ9 ℓ + (101 / 100) * etaB9 ℓ)) - 99 / 100 ≤ -5010 / 1000000) ∧
    (∀ ℓ ∈ Finset.Icc 1 200, ∀ A1 A2 : ℚ, A1 ≤ 2002 / 1000 → A2 ≤ 2002 / 1000 →
      (1 / 2) * (A1 * (etaQ9 ℓ + (101 / 100) * etaB9 ℓ) +
        A2 * (2 * etaQ9 ℓ + (101 / 100) * etaB9 ℓ)) - 99 / 100 ≤ -8181 / 100000) ∧
    (∀ ℓ ∈ Finset.Icc 1 200, 2 * etaQ9 ℓ + (101 / 100) * etaB9 ℓ ≤ 168161 / 281375) ∧
    (∀ d : ℚ, dLoQ ≤ d →
      -100000 * (d / 2) + (2001 / 1000) * (168161 / 281375) * 10000 + 14 < -3078) := by
  have hi3_dec : ∀ ℓ ∈ Finset.Icc 1 200,
      qfLeB (qfAdd (qfMul ⟨2, 1⟩ (etaQ9F ℓ)) (qfMul ⟨101, 100⟩ (etaB9F ℓ)))
        ⟨168161, 281375⟩ = true := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ d hd_lo ϱ σ A1 A2 hϱ0 hϱ1 hσ0 hσ1 hA1 hM hH
    have hc := thm9_int1_corners_dec ℓ hℓ
    unfold thm9Int1CornerF at hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hc
    obtain ⟨⟨⟨hm1_0a, hm1_0b⟩, ⟨hm1_1a, hm1_1b⟩⟩,
            ⟨⟨hm2_0a, hm2_0b⟩, ⟨hm2_1a, hm2_1b⟩⟩,
            ⟨⟨hh1_0a, hh1_0b⟩, ⟨hh1_1a, hh1_1b⟩⟩,
            ⟨⟨hh2_0a, hh2_0b⟩, ⟨hh2_1a, hh2_1b⟩⟩⟩ := hc
    obtain ⟨heq_d, heq_q⟩ := etaQ9F_spec ℓ
    obtain ⟨heb_d, heb_q⟩ := etaB9F_spec ℓ
    have htau_d : 0 < (qfMul ⟨101, 100⟩ (etaB9F ℓ)).d := by simp; positivity
    have htau_eq : qfToQ (qfMul ⟨101, 100⟩ (etaB9F ℓ)) = (101 / 100) * etaB9 ℓ := by
      simp [heb_q]
    have hℓ_hi : ℓ ≤ 200 := (Finset.mem_Icc.mp hℓ).2
    have heb_nonneg : 0 ≤ etaB9 ℓ := etaB9_nonneg hℓ_hi
    have hrt_nonneg : 0 ≤ ϱ + (101 / 100) * etaB9 ℓ := by linarith
    have h2rt_nonneg : 0 ≤ 2 * ϱ + (101 / 100) * etaB9 ℓ := by linarith
    have h1s_nonneg : 0 ≤ 1 - σ := by linarith
    rcases le_total σ (5 / 8) with h58 | h58
    · have hA2 := hM (by linarith)
      have hA1u : A1 * (1 - σ) ≤ montTangent σ (1 / 2) := by
        calc A1 * (1 - σ) ≤ (3 / (2 - σ)) * (1 - σ) := mul_le_mul_of_nonneg_right hA1 h1s_nonneg
          _ = 3 * (1 - σ) / (2 - σ) := by ring
          _ ≤ montTangent σ (1 / 2) := montgomery_tangent_ub (by linarith) (by norm_num)
      have hA2u : A2 * (1 - σ) ≤ montTangent σ (1 / 2) := by
        calc A2 * (1 - σ) ≤ (3 / (2 - σ)) * (1 - σ) := mul_le_mul_of_nonneg_right hA2 h1s_nonneg
          _ = 3 * (1 - σ) / (2 - σ) := by ring
          _ ≤ montTangent σ (1 / 2) := montgomery_tangent_ub (by linarith) (by norm_num)
      have ht_a := montTangentF_spec (σ := ⟨1, 2⟩) (s0 := ⟨1, 2⟩) (by norm_num) (by norm_num)
        (by norm_num)
      have ht_b := montTangentF_spec (σ := ⟨5, 8⟩) (s0 := ⟨1, 2⟩) (by norm_num) (by norm_num)
        (by norm_num)
      have hc00 := (thm9ValF_le_iff ht_a.1 ht_a.1 (by norm_num) (by norm_num) htau_d).mp hm1_0a
      have hc01 := (thm9ValF_le_iff ht_b.1 ht_b.1 (by norm_num) (by norm_num) htau_d).mp hm1_0b
      have hc10 := (thm9ValF_le_iff ht_a.1 ht_a.1 heq_d (by norm_num) htau_d).mp hm1_1a
      have hc11 := (thm9ValF_le_iff ht_b.1 ht_b.1 heq_d (by norm_num) htau_d).mp hm1_1b
      rw [ht_a.2, htau_eq] at hc00 hc10
      rw [ht_b.2, htau_eq] at hc01 hc11
      rw [heq_q] at hc10 hc11
      simp only [qfMk_toQ, Int.cast_zero, Int.cast_one, Int.cast_ofNat, zero_div] at hc00 hc01 hc10 hc11
      have hlin := rect_max_of_biv_affine
        (fun u v => (1 / 2) * (montTangent v (1 / 2) * (u + (101 / 100) * etaB9 ℓ) +
          montTangent v (1 / 2) * (2 * u + (101 / 100) * etaB9 ℓ)) -
          (99 / 100) * (1 - v) - (dLoQ / 2) * u + 2 / 10000)
        (x0 := 0) (x1 := etaQ9 ℓ) (y0 := 1 / 2) (y1 := 5 / 8) (M := -10808 / 1000000)
        (fun u v => by ring) (fun u v => by unfold montTangent; ring)
        hϱ0 hϱ1 hσ0 h58 hc00 hc01 hc10 hc11
      exact thm9_combine_ub hA1u hA2u hrt_nonneg h2rt_nonneg hd_lo hϱ0 hlin
    · have hA1u : A1 * (1 - σ) ≤ montTangent σ (3 / 4) := by
        calc A1 * (1 - σ) ≤ (3 / (2 - σ)) * (1 - σ) := mul_le_mul_of_nonneg_right hA1 h1s_nonneg
          _ = 3 * (1 - σ) / (2 - σ) := by ring
          _ ≤ montTangent σ (3 / 4) := montgomery_tangent_ub (by linarith) (by norm_num)
      rcases le_total σ (3 / 4) with h34 | h34
      · have hA2 := hM h34
        have hA2u : A2 * (1 - σ) ≤ montTangent σ (3 / 4) := by
          calc A2 * (1 - σ) ≤ (3 / (2 - σ)) * (1 - σ) := mul_le_mul_of_nonneg_right hA2 h1s_nonneg
            _ = 3 * (1 - σ) / (2 - σ) := by ring
            _ ≤ montTangent σ (3 / 4) := montgomery_tangent_ub (by linarith) (by norm_num)
        have ht_a := montTangentF_spec (σ := ⟨5, 8⟩) (s0 := ⟨3, 4⟩) (by norm_num) (by norm_num)
          (by norm_num)
        have ht_b := montTangentF_spec (σ := ⟨3, 4⟩) (s0 := ⟨3, 4⟩) (by norm_num) (by norm_num)
          (by norm_num)
        have hc00 := (thm9ValF_le_iff ht_a.1 ht_a.1 (by norm_num) (by norm_num) htau_d).mp hm2_0a
        have hc01 := (thm9ValF_le_iff ht_b.1 ht_b.1 (by norm_num) (by norm_num) htau_d).mp hm2_0b
        have hc10 := (thm9ValF_le_iff ht_a.1 ht_a.1 heq_d (by norm_num) htau_d).mp hm2_1a
        have hc11 := (thm9ValF_le_iff ht_b.1 ht_b.1 heq_d (by norm_num) htau_d).mp hm2_1b
        rw [ht_a.2, htau_eq] at hc00 hc10
        rw [ht_b.2, htau_eq] at hc01 hc11
        rw [heq_q] at hc10 hc11
        simp only [qfMk_toQ, Int.cast_zero, Int.cast_one, Int.cast_ofNat, zero_div] at hc00 hc01 hc10 hc11
        have hlin := rect_max_of_biv_affine
          (fun u v => (1 / 2) * (montTangent v (3 / 4) * (u + (101 / 100) * etaB9 ℓ) +
            montTangent v (3 / 4) * (2 * u + (101 / 100) * etaB9 ℓ)) -
            (99 / 100) * (1 - v) - (dLoQ / 2) * u + 2 / 10000)
          (x0 := 0) (x1 := etaQ9 ℓ) (y0 := 5 / 8) (y1 := 3 / 4) (M := -10808 / 1000000)
          (fun u v => by ring) (fun u v => by unfold montTangent; ring)
          hϱ0 hϱ1 h58 h34 hc00 hc01 hc10 hc11
        exact thm9_combine_ub hA1u hA2u hrt_nonneg h2rt_nonneg hd_lo hϱ0 hlin
      · rcases le_total σ (31 / 40) with h31 | h31
        · have hA2 := hH h34
          have hA2u : A2 * (1 - σ) ≤ huxSecant σ (3 / 4) (31 / 40) + (1 / 1000) * (1 - σ) := by
            have hs := huxley_secant_ub (a := 3 / 4) (b := 31 / 40) (by norm_num) (by norm_num)
              h34 h31
            have hmul := mul_le_mul_of_nonneg_right hA2 h1s_nonneg
            have heq : (3 / (3 * σ - 1) + 1 / 1000) * (1 - σ) =
                3 * (1 - σ) / (3 * σ - 1) + (1 / 1000) * (1 - σ) := by ring
            linarith
          have ht_a := montTangentF_spec (σ := ⟨3, 4⟩) (s0 := ⟨3, 4⟩) (by norm_num) (by norm_num)
            (by norm_num)
          have ht_b := montTangentF_spec (σ := ⟨31, 40⟩) (s0 := ⟨3, 4⟩) (by norm_num) (by norm_num)
            (by norm_num)
          obtain ⟨hh_a_d, hh_a_q⟩ := huxEndpointF_at_left (a := ⟨3, 4⟩) (b := ⟨31, 40⟩) (by norm_num)
            (by norm_num)
          obtain ⟨hh_b_d, hh_b_q⟩ := huxEndpointF_at_right (a := ⟨3, 4⟩) (b := ⟨31, 40⟩) (by norm_num)
            (by norm_num) (by norm_num [qfMk_toQ])
          have ha2_a_d : 0 < (qfAdd (huxEndpointF ⟨3, 4⟩)
              (qfMul ⟨1, 1000⟩ (qfSub ⟨1, 1⟩ ⟨3, 4⟩))).d := by simp; positivity
          have ha2_b_d : 0 < (qfAdd (huxEndpointF ⟨31, 40⟩)
              (qfMul ⟨1, 1000⟩ (qfSub ⟨1, 1⟩ ⟨31, 40⟩))).d := by simp; positivity
          have hc00 := (thm9ValF_le_iff ht_a.1 ha2_a_d (by norm_num) (by norm_num) htau_d).mp hh1_0a
          have hc01 := (thm9ValF_le_iff ht_b.1 ha2_b_d (by norm_num) (by norm_num) htau_d).mp hh1_0b
          have hc10 := (thm9ValF_le_iff ht_a.1 ha2_a_d heq_d (by norm_num) htau_d).mp hh1_1a
          have hc11 := (thm9ValF_le_iff ht_b.1 ha2_b_d heq_d (by norm_num) htau_d).mp hh1_1b
          rw [htau_eq, ht_a.2, qfAdd_toQ hh_a_d.ne' (by norm_num), qfMul_toQ,
              qfSub_toQ (by norm_num) (by norm_num), hh_a_q] at hc00 hc10
          rw [htau_eq, ht_b.2, qfAdd_toQ hh_b_d.ne' (by norm_num), qfMul_toQ,
              qfSub_toQ (by norm_num) (by norm_num), hh_b_q] at hc01 hc11
          rw [heq_q] at hc10 hc11
          simp only [qfMk_toQ, Int.cast_zero, Int.cast_one, Int.cast_ofNat, div_one] at hc00 hc01 hc10 hc11
          have hlin := rect_max_of_biv_affine
            (fun u v => (1 / 2) * (montTangent v (3 / 4) * (u + (101 / 100) * etaB9 ℓ) +
              (huxSecant v (3 / 4) (31 / 40) + (1 / 1000) * (1 - v)) *
                (2 * u + (101 / 100) * etaB9 ℓ)) -
              (99 / 100) * (1 - v) - (dLoQ / 2) * u + 2 / 10000)
            (x0 := 0) (x1 := etaQ9 ℓ) (y0 := 3 / 4) (y1 := 31 / 40) (M := -10808 / 1000000)
            (fun u v => by ring) (fun u v => by unfold montTangent huxSecant; dsimp only; ring)
            hϱ0 hϱ1 h34 h31 hc00 hc01 hc10 hc11
          exact thm9_combine_ub hA1u hA2u hrt_nonneg h2rt_nonneg hd_lo hϱ0 hlin
        · have hA2 := hH h34
          have hA2u : A2 * (1 - σ) ≤ huxSecant σ (31 / 40) (4 / 5) + (1 / 1000) * (1 - σ) := by
            have hs := huxley_secant_ub (a := 31 / 40) (b := 4 / 5) (by norm_num) (by norm_num)
              h31 hσ1
            have hmul := mul_le_mul_of_nonneg_right hA2 h1s_nonneg
            have heq : (3 / (3 * σ - 1) + 1 / 1000) * (1 - σ) =
                3 * (1 - σ) / (3 * σ - 1) + (1 / 1000) * (1 - σ) := by ring
            linarith
          have ht_a := montTangentF_spec (σ := ⟨31, 40⟩) (s0 := ⟨3, 4⟩) (by norm_num) (by norm_num)
            (by norm_num)
          have ht_b := montTangentF_spec (σ := ⟨4, 5⟩) (s0 := ⟨3, 4⟩) (by norm_num) (by norm_num)
            (by norm_num)
          obtain ⟨hh_a_d, hh_a_q⟩ := huxEndpointF_at_left (a := ⟨31, 40⟩) (b := ⟨4, 5⟩) (by norm_num)
            (by norm_num)
          obtain ⟨hh_b_d, hh_b_q⟩ := huxEndpointF_at_right (a := ⟨31, 40⟩) (b := ⟨4, 5⟩) (by norm_num)
            (by norm_num) (by norm_num [qfMk_toQ])
          have ha2_a_d : 0 < (qfAdd (huxEndpointF ⟨31, 40⟩)
              (qfMul ⟨1, 1000⟩ (qfSub ⟨1, 1⟩ ⟨31, 40⟩))).d := by simp; positivity
          have ha2_b_d : 0 < (qfAdd (huxEndpointF ⟨4, 5⟩)
              (qfMul ⟨1, 1000⟩ (qfSub ⟨1, 1⟩ ⟨4, 5⟩))).d := by simp; positivity
          have hc00 := (thm9ValF_le_iff ht_a.1 ha2_a_d (by norm_num) (by norm_num) htau_d).mp hh2_0a
          have hc01 := (thm9ValF_le_iff ht_b.1 ha2_b_d (by norm_num) (by norm_num) htau_d).mp hh2_0b
          have hc10 := (thm9ValF_le_iff ht_a.1 ha2_a_d heq_d (by norm_num) htau_d).mp hh2_1a
          have hc11 := (thm9ValF_le_iff ht_b.1 ha2_b_d heq_d (by norm_num) htau_d).mp hh2_1b
          rw [htau_eq, ht_a.2, qfAdd_toQ hh_a_d.ne' (by norm_num), qfMul_toQ,
              qfSub_toQ (by norm_num) (by norm_num), hh_a_q] at hc00 hc10
          rw [htau_eq, ht_b.2, qfAdd_toQ hh_b_d.ne' (by norm_num), qfMul_toQ,
              qfSub_toQ (by norm_num) (by norm_num), hh_b_q] at hc01 hc11
          rw [heq_q] at hc10 hc11
          simp only [qfMk_toQ, Int.cast_zero, Int.cast_one, Int.cast_ofNat, div_one] at hc00 hc01 hc10 hc11
          have hlin := rect_max_of_biv_affine
            (fun u v => (1 / 2) * (montTangent v (3 / 4) * (u + (101 / 100) * etaB9 ℓ) +
              (huxSecant v (31 / 40) (4 / 5) + (1 / 1000) * (1 - v)) *
                (2 * u + (101 / 100) * etaB9 ℓ)) -
              (99 / 100) * (1 - v) - (dLoQ / 2) * u + 2 / 10000)
            (x0 := 0) (x1 := etaQ9 ℓ) (y0 := 31 / 40) (y1 := 4 / 5) (M := -10808 / 1000000)
            (fun u v => by ring) (fun u v => by unfold montTangent huxSecant; dsimp only; ring)
            hϱ0 hϱ1 h31 hσ1 hc00 hc01 hc10 hc11
          exact thm9_combine_ub hA1u hA2u hrt_nonneg h2rt_nonneg hd_lo hϱ0 hlin
  · have hdec : ∀ ℓ ∈ Finset.Icc 1 200,
        qfLeB (qfSub (qfMul ⟨1, 2⟩ (qfAdd
          (qfMul ⟨5, 2⟩ (qfAdd (etaQ9F ℓ) (qfMul ⟨101, 100⟩ (etaB9F ℓ))))
          (qfMul ⟨2001, 1000⟩ (qfAdd (qfMul ⟨2, 1⟩ (etaQ9F ℓ)) (qfMul ⟨101, 100⟩ (etaB9F ℓ))))))
          ⟨99, 100⟩) ⟨-5010, 1000000⟩ = true := by decide
    intro ℓ hℓ A1 A2 hA1 hA2
    obtain ⟨heq_d, heq_q⟩ := etaQ9F_spec ℓ
    obtain ⟨heb_d, heb_q⟩ := etaB9F_spec ℓ
    have hd_lhs : 0 < (qfSub (qfMul ⟨1, 2⟩ (qfAdd
        (qfMul ⟨5, 2⟩ (qfAdd (etaQ9F ℓ) (qfMul ⟨101, 100⟩ (etaB9F ℓ))))
        (qfMul ⟨2001, 1000⟩ (qfAdd (qfMul ⟨2, 1⟩ (etaQ9F ℓ)) (qfMul ⟨101, 100⟩ (etaB9F ℓ))))))
        ⟨99, 100⟩).d := by simp only [qfSub_d, qfMul_d, qfAdd_d]; positivity
    have h1 := (qfLeB_iff hd_lhs (by norm_num)).mp (hdec ℓ hℓ)
    rw [qfSub_toQ (ne_of_gt (by simp only [qfMul_d, qfAdd_d]; positivity)) (by norm_num),
        qfMul_toQ,
        qfAdd_toQ (ne_of_gt (by simp only [qfMul_d, qfAdd_d]; positivity))
          (ne_of_gt (by simp only [qfMul_d, qfAdd_d]; positivity)),
        qfMul_toQ, qfAdd_toQ heq_d.ne' (ne_of_gt (by simp only [qfMul_d]; positivity)),
        qfMul_toQ, qfMul_toQ,
        qfAdd_toQ (ne_of_gt (by simp only [qfMul_d]; positivity))
          (ne_of_gt (by simp only [qfMul_d]; positivity)),
        qfMul_toQ, qfMul_toQ, heq_q, heb_q] at h1
    simp only [qfMk_toQ, Int.cast_ofNat, Int.cast_one, Int.cast_neg, div_one] at h1
    have hℓ_hi : ℓ ≤ 200 := (Finset.mem_Icc.mp hℓ).2
    have heb_pos : 0 ≤ etaB9 ℓ := etaB9_nonneg hℓ_hi
    have heq_pos : 0 ≤ etaQ9 ℓ := by unfold etaQ9; positivity
    have hp1 : 0 ≤ etaQ9 ℓ + (101 / 100) * etaB9 ℓ := by linarith
    have hp2 : 0 ≤ 2 * etaQ9 ℓ + (101 / 100) * etaB9 ℓ := by linarith
    have hm1 := mul_le_mul_of_nonneg_right hA1 hp1
    have hm2 := mul_le_mul_of_nonneg_right hA2 hp2
    linarith
  · have hdec : ∀ ℓ ∈ Finset.Icc 1 200,
        qfLeB (qfSub (qfMul ⟨1, 2⟩ (qfAdd
          (qfMul ⟨2002, 1000⟩ (qfAdd (etaQ9F ℓ) (qfMul ⟨101, 100⟩ (etaB9F ℓ))))
          (qfMul ⟨2002, 1000⟩ (qfAdd (qfMul ⟨2, 1⟩ (etaQ9F ℓ)) (qfMul ⟨101, 100⟩ (etaB9F ℓ))))))
          ⟨99, 100⟩) ⟨-8181, 100000⟩ = true := by decide
    intro ℓ hℓ A1 A2 hA1 hA2
    obtain ⟨heq_d, heq_q⟩ := etaQ9F_spec ℓ
    obtain ⟨heb_d, heb_q⟩ := etaB9F_spec ℓ
    have hd_lhs : 0 < (qfSub (qfMul ⟨1, 2⟩ (qfAdd
        (qfMul ⟨2002, 1000⟩ (qfAdd (etaQ9F ℓ) (qfMul ⟨101, 100⟩ (etaB9F ℓ))))
        (qfMul ⟨2002, 1000⟩ (qfAdd (qfMul ⟨2, 1⟩ (etaQ9F ℓ)) (qfMul ⟨101, 100⟩ (etaB9F ℓ))))))
        ⟨99, 100⟩).d := by simp only [qfSub_d, qfMul_d, qfAdd_d]; positivity
    have h1 := (qfLeB_iff hd_lhs (by norm_num)).mp (hdec ℓ hℓ)
    rw [qfSub_toQ (ne_of_gt (by simp only [qfMul_d, qfAdd_d]; positivity)) (by norm_num),
        qfMul_toQ,
        qfAdd_toQ (ne_of_gt (by simp only [qfMul_d, qfAdd_d]; positivity))
          (ne_of_gt (by simp only [qfMul_d, qfAdd_d]; positivity)),
        qfMul_toQ, qfAdd_toQ heq_d.ne' (ne_of_gt (by simp only [qfMul_d]; positivity)),
        qfMul_toQ, qfMul_toQ,
        qfAdd_toQ (ne_of_gt (by simp only [qfMul_d]; positivity))
          (ne_of_gt (by simp only [qfMul_d]; positivity)),
        qfMul_toQ, qfMul_toQ, heq_q, heb_q] at h1
    simp only [qfMk_toQ, Int.cast_ofNat, Int.cast_one, Int.cast_neg, div_one] at h1
    have hℓ_hi : ℓ ≤ 200 := (Finset.mem_Icc.mp hℓ).2
    have heb_pos : 0 ≤ etaB9 ℓ := etaB9_nonneg hℓ_hi
    have heq_pos : 0 ≤ etaQ9 ℓ := by unfold etaQ9; positivity
    have hp1 : 0 ≤ etaQ9 ℓ + (101 / 100) * etaB9 ℓ := by linarith
    have hp2 : 0 ≤ 2 * etaQ9 ℓ + (101 / 100) * etaB9 ℓ := by linarith
    have hm1 := mul_le_mul_of_nonneg_right hA1 hp1
    have hm2 := mul_le_mul_of_nonneg_right hA2 hp2
    linarith
  · intro ℓ hℓ
    obtain ⟨heq_d, heq_q⟩ := etaQ9F_spec ℓ
    obtain ⟨heb_d, heb_q⟩ := etaB9F_spec ℓ
    have hd_lhs : 0 < (qfAdd (qfMul ⟨2, 1⟩ (etaQ9F ℓ)) (qfMul ⟨101, 100⟩ (etaB9F ℓ))).d := by
      simp; positivity
    have h1 := (qfLeB_iff hd_lhs (by norm_num)).mp (hi3_dec ℓ hℓ)
    rw [qfAdd_toQ (ne_of_gt (by simp; positivity)) (ne_of_gt (by simp; positivity)),
        qfMul_toQ, qfMul_toQ, heq_q, heb_q] at h1
    simp only [qfMk_toQ, Int.cast_ofNat, Int.cast_one, div_one] at h1
    exact h1
  · intro d hd
    unfold dLoQ at hd
    linarith

/-! ## 4. `#print axioms` Verification for Every Exported Theorem -/

#print axioms ss_lem_35_far_minor_exponents
#print axioms ss_lem_35_near_arc_small_beta
#print axioms ss_lem_35_legendre_next_convergent
#print axioms ss_lem_35_digit_room_and_spacing
#print axioms ss_eq_threshold_holder
#print axioms centralBinom_eq_choose
#print axioms cor_zerocarry_nat_3_to_302
#print axioms cor_zerocarry_nat_303_fails
#print axioms cor_zerocarry_base10_nat_p5_and_p4
#print axioms cor_zerocarry_real_3_to_302
#print axioms cor_zerocarry_real_303_fails
#print axioms cor_zerocarry_base10_p5_and_p4
#print axioms log10_two_enclosure
#print axioms beta10_zero_carry_rational_enclosures
#print axioms M14_entries_eq_choose
#print axioms carry_matrix_p14_collatz_wielandt
#print axioms beta10_28_cw_gt_rat
#print axioms thm9_m1_binding_margin
#print axioms thm9_m1_binding_unconditional
#print axioms m1_tail_above_26
#print axioms thm8_minor_and_structural_ledger
#print axioms thm9_minor_and_structural_ledger
#print axioms thm8_zero_density_ledger
#print axioms thm9_zero_density_ledger

end DigitSums.S011ShortShiftCores
