import Mathlib

/-!
# P18 / Q063: Step 1 & Step 2 Exponent Bookkeeping, Gate Reduction, and Rung Audit (`L072`)

Formalizes the algebraic exponent identities and certified rational rung checks from
`out/gemini/Q063/p18_base_ladder_v1.md` (Lemma 2.1, Theorem 2.2, Rungs 1b, 2, 2s) and
`out/gemini/Q063/q063_p18_ladder_certificate.txt`, cross-checked against
`views/current/P18-missing-digit-gaps.tex` (`prop:bv` and Remark `rem:b0`).

## Main formalizations and diagnostic findings
1. **Step 1 `(p, p')`-Hölder + `L^2`–`L^∞` interpolation gate (`Theorem 2.2(1)`):**
   - Exact `θ`-coefficient cancellation `2 * (2 - p) + 2 * (p - 1) = 2`;
   - Exact net `X`-exponent identity:
     `-1 + τ_p / p + ((2 - p) / p) * (4/5 + 2θ) + (2 * (p - 1) / p) * (1 + θ)`
     `= (1 / p) * (τ_p - ((2 - p) / 5 - 2θ))`;
   - For `p > 0`, strict negativity holds iff `τ_p < (2 - p) / 5 - 2θ`.
   - **Diagnostic finding A (inexact parenthetical in `Q063` §1 line 25):**
     At `p = 1`, `(2 - 1)/5 - 2θ = 1/5 - 2θ` equals `0.1980` at `θ = 1/1000` (not `0.1975`)
     and `0.1998` at `θ = 1/10000` (not `0.1995`). In `P18`, `0.1975 < 0.1979 = 1/5 - 2θ - ε`
     (`ε = 10⁻⁴`) and `0.1995` are stricter rounded thresholds, not `1/5 - 2θ` itself.
2. **Step 2 intermediate-shell gate (`Theorem 2.2(2)`):**
   - Exact exponent `(2/5) * (2 * σ_1) + (4/5 + 2θ) - 1 < 0 ↔ σ_1 < 1/4 - (5/2) * θ`
     (combined with `2 * σ_1 - 1/2 < 0 ↔ σ_1 < 1/4`).
   - At `P18` `prop:bv`'s main level `θ = 1/1000`, the Step 2 gate is **`σ_1 < 0.2475`**
     (`99 / 400`), whereas at `P18` Remark `rem:b0`'s `θ = 1/10000`, the Step 2 gate is
     **`σ_1 < 0.24975`** (`999 / 4000`).
3. **Diagnostic finding B on the certified rungs (`q063_p18_ladder_certificate.txt`):**
   - **Every claimed pass rung clears `P18` Remark `rem:b0`'s `θ = 1/10000` gate** (`0.24975` for
     Rungs 2 & 2s, `0.1998` for Rung 1b), which suffices for bounded gaps (`thm:main` needs only
     some fixed `θ > 0`, choosing `k` with `(θ/3) M_k > m - 1`).
   - **However, at `P18` `prop:bv`'s fixed `θ = 1/1000` (`Step 2 gate = 0.2475`, `Step 1 gate = 0.1980`):**
     - `b = 37, 38` (all `a_0`), `b = 45, 50` (`{0, 1}`), `b = 75` (`{0, 1}`), and `b = 80`
       (`{0, 1}` & `{26, 53}`) **CLEAR** `0.2475`;
     - **`b = 35` (`0.249568 > 0.2475`), `b = 36` (`0.248248 > 0.2475`), `b = 22` endpoints
       (`0.247917 > 0.2475`), and `b = 75` `{25, 50}` (`0.248308 > 0.2475`) FAIL at `θ = 1/1000`**
       (requiring `θ < 1.728 × 10⁻⁴`, `7.008 × 10⁻⁴`, `8.332 × 10⁻⁴`, and `6.768 × 10⁻⁴`
       respectively, e.g. `θ = 1/10000`);
     - **Rung 1b (`b = 140`: `0.199428`, `b = 68`: `0.199653`) also FAILS at `θ = 1/1000`**
       (`> 0.1980 > 0.1975`), so Rung 1b requires lowering `P18`'s `θ = 1/1000` to `θ = 1/10000`
       (and at `θ = 1/10000`, `b = 68` clears `1/5 - 2θ = 0.1998` with `ε < 0.000147`, though
       `0.199653 > 0.1995`).
-/

namespace DigitSums.P18Q063Exponents

/-! ## 1. Step 1 Exponent Cancellation & Gate Reduction (`L072` Item 1) -/

/-- **(1a) Exact `θ`-coefficient cancellation:** `2(2 - p) + 2(p - 1) = 2` for all `p : ℝ`. -/
theorem theta_coeff_cancellation (p : ℝ) :
    2 * (2 - p) + 2 * (p - 1) = 2 := by
  ring

/-- Interpolation weights in `(p, p')`-Hölder + `L^2`–`L^∞` interpolation (`p' = p / (p - 1)`):
    `1 - 2 / p' = (2 - p) / p` and `2 / p' = 2 * (p - 1) / p`, summing to `1`. -/
theorem holder_l2_linf_weights {p p' : ℝ} (hp : p ≠ 0) (hp1 : p - 1 ≠ 0)
    (hp' : p' = p / (p - 1)) :
    1 - 2 / p' = (2 - p) / p ∧
    2 / p' = 2 * (p - 1) / p ∧
    (2 - p) / p + 2 * (p - 1) / p = 1 := by
  subst hp'
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hp, hp1] <;> ring

/-- **(1b) Exact Step 1 net `X`-exponent identity (`Q063` Theorem 2.2(1)):**
    Combining `(∑ |F̃^*|^p)^{1/p} ≪ X^{τ_p / p}`, `‖G‖_{L^∞}^{(2-p)/p} ≪ X^{(2-p)(4/5 + 2θ)/p}`,
    `‖G‖_{L^2}^{2(p-1)/p} ≪ X^{2(p-1)(1 + θ)/p}`, and the `1 / X` normalization gives
    `(1 / p) * (τ_p - ((2 - p) / 5 - 2θ))`. -/
theorem step1_net_exponent_eq {p tau_p theta : ℝ} (hp : p ≠ 0) :
    -1 + tau_p / p + ((2 - p) / p) * (4 / 5 + 2 * theta)
      + (2 * (p - 1) / p) * (1 + theta)
      = (1 / p) * (tau_p - ((2 - p) / 5 - 2 * theta)) := by
  field_simp [hp]
  ring

/-- **(1c) Step 1 gate equivalence:** For every `p > 0` (in particular `p ∈ [1, 2)`),
    the Step 1 net exponent is strictly negative iff `τ_p < (2 - p) / 5 - 2θ`. -/
theorem step1_gate_iff {p tau_p theta : ℝ} (hp : 0 < p) :
    -1 + tau_p / p + ((2 - p) / p) * (4 / 5 + 2 * theta)
      + (2 * (p - 1) / p) * (1 + theta) < 0 ↔
    tau_p < (2 - p) / 5 - 2 * theta := by
  rw [step1_net_exponent_eq hp.ne']
  have hp_inv : 0 < 1 / p := one_div_pos.mpr hp
  constructor
  · intro h
    have hneg : tau_p - ((2 - p) / 5 - 2 * theta) < 0 := by
      by_contra hge
      push_neg at hge
      have : 0 ≤ (1 / p) * (tau_p - ((2 - p) / 5 - 2 * theta)) :=
        mul_nonneg hp_inv.le hge
      linarith
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg hp_inv (by linarith)

/-- **Diagnostic check on `Q063` §1 line 25:**
    `1 / 5 - 2 * (1 / 1000) = 0.198` (`≠ 0.1975`) and `1 / 5 - 2 * (1 / 10000) = 0.1998`
    (`≠ 0.1995`). `P18`'s `0.1975` equals `1 / 5 - 2 * (1 / 1000) - 1 / 2000`. -/
theorem q063_line25_step1_values :
    (1 : ℚ) / 5 - 2 * (1 / 1000) = 1980 / 10000 ∧
    (1 : ℚ) / 5 - 2 * (1 / 1000) ≠ 1975 / 10000 ∧
    (1 : ℚ) / 5 - 2 * (1 / 10000) = 19980 / 100000 ∧
    (1 : ℚ) / 5 - 2 * (1 / 10000) ≠ 19950 / 100000 := by
  norm_num

/-! ## 2. Step 2 Gate Reduction & Evaluation at `P18`'s `θ` (`L072` Item 2) -/

/-- **(2a) Step 2 shell exponent equivalence (`R ≤ X^{2/5}`):**
    Both Step 2 conditions `2 * σ_1 - 1/2 < 0` and `(2/5) * (2 * σ_1) + (4/5 + 2θ) - 1 < 0`
    hold (for `θ ≥ 0`) iff `σ_1 < 1/4 - (5/2) * θ`. -/
theorem step2_gate_iff {sigma1 theta : ℝ} (htheta : 0 ≤ theta) :
    (2 * sigma1 - 1 / 2 < 0 ∧ (2 / 5) * (2 * sigma1) + (4 / 5 + 2 * theta) - 1 < 0) ↔
    sigma1 < 1 / 4 - (5 / 2) * theta := by
  constructor
  · rintro ⟨_, h2⟩
    linarith
  · intro h
    constructor <;> linarith

/-- `P18` `prop:bv` main level `θ = 1 / 1000` and Remark `rem:b0` alternative `θ = 1 / 10000`. -/
def theta_P18_main : ℚ := 1 / 1000
def theta_P18_rem : ℚ := 1 / 10000

/-- Step 2 rational gate `1/4 - (5/2) * θ`. -/
def step2Gate (theta : ℚ) : ℚ := 1 / 4 - (5 / 2) * theta

/-- Step 1 `p = 1` rational gate `1/5 - 2 * θ`. -/
def step1GateP1 (theta : ℚ) : ℚ := 1 / 5 - 2 * theta

/-- **(2b) Exact Step 2 gate values at `P18`'s `θ = 1/1000` (`0.2475`) and `θ = 1/10000` (`0.24975`).** -/
theorem step2Gate_values :
    step2Gate theta_P18_main = 2475 / 10000 ∧
    step2Gate theta_P18_rem = 24975 / 100000 := by
  unfold step2Gate theta_P18_main theta_P18_rem
  norm_num

/-! ## 3. Rational Audit of Every Certified Rung (`q063_p18_ladder_certificate.txt`, `L072` Item 3) -/

/-- Certified worst-case `FE_UPWARD` `σ_1` upper bounds quoted verbatim from
    `out/gemini/Q063/q063_p18_ladder_certificate.txt`. -/
def cert_b35_all : ℚ := 249568 / 1000000      -- b = 35, all a_0 (worst a_0 = 11, N = 2500)
def cert_b36_all : ℚ := 248248 / 1000000      -- b = 36, all a_0 (worst a_0 = 17, N = 2000)
def cert_b37_all : ℚ := 246542 / 1000000      -- b = 37, all a_0 (worst a_0 = 17, N = 2000)
def cert_b38_all : ℚ := 245776 / 1000000      -- b = 38, all a_0 (worst a_0 = 12, N = 2000)
def cert_b22_end : ℚ := 247917 / 1000000      -- b = 22, endpoints a_0 ∈ {0, 21} (N = 4000)
def cert_b140_all : ℚ := 199428 / 1000000     -- b = 140, Rung 1b all a_0 (worst a_0 = 46, N = 2000)
def cert_b68_end : ℚ := 199653 / 1000000      -- b = 68, Rung 1b endpoints (N = 4000)
def cert_b45_01 : ℚ := 233748 / 1000000       -- b = 45, s = 2 {0, 1} (N = 2000)
def cert_b45_15_30 : ℚ := 274043 / 1000000    -- b = 45, s = 2 {15, 30} (FAIL in cert)
def cert_b75_01 : ℚ := 212998 / 1000000       -- b = 75, s = 2 {0, 1} (N = 2000)
def cert_b75_25_50 : ℚ := 248308 / 1000000    -- b = 75, s = 2 {25, 50} (N = 2000)
def cert_b80_01 : ℚ := 210778 / 1000000       -- b = 80, s = 2 {0, 1} (N = 2000)
def cert_b80_26_53 : ℚ := 230946 / 1000000    -- b = 80, s = 2 {26, 53} (N = 2000)

/-- **(3a) All claimed pass rungs clear `P18` Remark `rem:b0`'s `θ = 1/10000` Step 2 gate (`0.24975`)
    (and `θ → 0⁺` gate `0.25`), which suffices for `thm:main` at `θ = 1/10000`.** -/
theorem rungs_2_and_2s_clear_at_theta_1e4 :
    cert_b35_all < step2Gate theta_P18_rem ∧
    cert_b36_all < step2Gate theta_P18_rem ∧
    cert_b37_all < step2Gate theta_P18_rem ∧
    cert_b38_all < step2Gate theta_P18_rem ∧
    cert_b22_end < step2Gate theta_P18_rem ∧
    cert_b45_01 < step2Gate theta_P18_rem ∧
    cert_b75_01 < step2Gate theta_P18_rem ∧
    cert_b75_25_50 < step2Gate theta_P18_rem ∧
    cert_b80_01 < step2Gate theta_P18_rem ∧
    cert_b80_26_53 < step2Gate theta_P18_rem := by
  unfold cert_b35_all cert_b36_all cert_b37_all cert_b38_all cert_b22_end
    cert_b45_01 cert_b75_01 cert_b75_25_50 cert_b80_01 cert_b80_26_53
    step2Gate theta_P18_rem
  norm_num

/-- **(3b) Rungs that ALSO clear `P18` `prop:bv`'s fixed `θ = 1/1000` Step 2 gate (`0.2475`):**
    `b = 37`, `b = 38`, `b = 45 {0,1}`, `b = 75 {0,1}`, and `b = 80` (`{0,1}` and `{26,53}`). -/
theorem rungs_clearing_at_theta_1e3 :
    cert_b37_all < step2Gate theta_P18_main ∧
    cert_b38_all < step2Gate theta_P18_main ∧
    cert_b45_01 < step2Gate theta_P18_main ∧
    cert_b75_01 < step2Gate theta_P18_main ∧
    cert_b80_01 < step2Gate theta_P18_main ∧
    cert_b80_26_53 < step2Gate theta_P18_main := by
  unfold cert_b37_all cert_b38_all cert_b45_01 cert_b75_01 cert_b80_01 cert_b80_26_53
    step2Gate theta_P18_main
  norm_num

/-- **(3c) Diagnostic obstruction at `P18` `prop:bv`'s fixed `θ = 1/1000` (`0.2475`):**
    `b = 35` (`0.249568`), `b = 36` (`0.248248`), `b = 22` endpoints (`0.247917`), and
    `b = 75 {25, 50}` (`0.248308`) EXCEED `step2Gate (1/1000) = 0.2475` (so `θ` must be lowered
    below `1/1000`, e.g. to `θ = 1/10000`), while `b = 45 {15, 30}` (`0.274043`) exceeds `1/4`
    for every `θ ≥ 0`. -/
theorem rungs_failing_at_theta_1e3 :
    cert_b35_all > step2Gate theta_P18_main ∧
    cert_b36_all > step2Gate theta_P18_main ∧
    cert_b22_end > step2Gate theta_P18_main ∧
    cert_b75_25_50 > step2Gate theta_P18_main ∧
    cert_b45_15_30 > 1 / 4 := by
  unfold cert_b35_all cert_b36_all cert_b22_end cert_b75_25_50 cert_b45_15_30
    step2Gate theta_P18_main
  norm_num

/-- **(3d) Diagnostic check on Rung 1b (`b = 140` all `a_0`, `b = 68` endpoints):**
    Claimed in `Q063` Table 3.2 with "ZERO change to P18 Step 1":
    - Both fail at `P18` `prop:bv`'s `θ = 1/1000` (`> 0.1980 > 0.1975`);
    - At `θ = 1/10000`, both clear `step1GateP1 (1/10000) = 0.1998` (with `b = 140` also
      clearing `P18`'s `0.1995`, whereas `b = 68` exceeds `0.1995` by `0.000153`). -/
theorem rung_1b_theta_audit :
    cert_b140_all > step1GateP1 theta_P18_main ∧
    cert_b68_end > step1GateP1 theta_P18_main ∧
    cert_b140_all < 1995 / 10000 ∧
    cert_b68_end > 1995 / 10000 ∧
    cert_b68_end < step1GateP1 theta_P18_rem := by
  unfold cert_b140_all cert_b68_end step1GateP1 theta_P18_main theta_P18_rem
  norm_num

/-- **(3e) Rung 2s Step 1 check (`Q063` Table 3.2: `τ_{1.5} ≤ 0.061 < (2 - 1.5)/5 - 2θ`):**
    Clears at both `θ = 1/1000` (`0.098`) and `θ = 1/10000` (`0.0998`). -/
theorem rung_2s_step1_check :
    (61 : ℚ) / 1000 < (2 - 3 / 2) / 5 - 2 * theta_P18_main ∧
    (61 : ℚ) / 1000 < (2 - 3 / 2) / 5 - 2 * theta_P18_rem := by
  unfold theta_P18_main theta_P18_rem
  norm_num

#print axioms theta_coeff_cancellation
#print axioms holder_l2_linf_weights
#print axioms step1_net_exponent_eq
#print axioms step1_gate_iff
#print axioms q063_line25_step1_values
#print axioms step2_gate_iff
#print axioms step2Gate_values
#print axioms rungs_2_and_2s_clear_at_theta_1e4
#print axioms rungs_clearing_at_theta_1e3
#print axioms rungs_failing_at_theta_1e3
#print axioms rung_1b_theta_audit
#print axioms rung_2s_step1_check

end DigitSums.P18Q063Exponents
