import Mathlib

/-!
# S011: Greaves `P_r` Margins, Hölder Identities, and Palindromic `P_r` Table (`L071`)

Formalizes in exact arithmetic (with real-logarithm verification for the palindromic dimensions):
1. **Base-10 `{0, 1}` unconditional `P_{12}` margin** (`out/gemini/Q066/s011_sky_v4.md` Thms 1.2–1.4,
   `scoping/out/gemini/S011/S011_base10_01_unconditional_P12.md`, and `p12_base10_v2_certificate.txt`):
   `theta_unequal_lo = 0.0842158598 > 1 / (12 - 0.124821)` (Greaves 2001, *Sieves in Number Theory*,
   Springer, Ch. 5, pp. 174–175, Table 5.1: `δ_r = 0.124821` for `r ≥ 5`; also checked at
   `y_exp = theta_unequal_lo - 2 * 10⁻⁶ = 0.0842138598` and against Greaves 1982, *Acta Arith.* 40,
   p. 331 `Δ_{12} = 0.124819` and `Q066`'s rounded `0.1249`).
2. **Exact Hölder exponent identities and `(Ω_3)` exponent cancellations**:
   - `5 / p_1 + 1 / p_2 = 1` for `p_1 = 1179 / 200`, `p_2 = 1179 / 179`;
   - Palindromic 3-block `(Ω_3)` exponent cancellation (`2 / l + 1 / (2 * K) = 1`):
     both `(1 / Q^2) * (Q^2)^(2 / l) * Q^(1 / (2 * K)) = Q^(-1 / (2 * K))` (from the `L071` / `Q080`
     formulation) and `(1 / Q^2) * (Q^3)^(2 / l) * (Q^3)^(1 / (2 * K)) = Q` (at the `s^M = Q`
     balance in `S011_ellipsephic_palindromes_unconditional.md`, Proof of Theorem 2).
3. **All 8 rows of the ellipsephic palindromes `P_r` table**
   (`scoping/out/gemini/S011/S011_ellipsephic_palindromes_unconditional.md`, Theorem 3):
   - Unconditional monotonicity of `θ(d) = d / (2 + d)` on `(-2, ∞)`;
   - Rigorous rational lower and upper bounds `d_lo ≤ log s / (2 log 10) ≤ d_hi` proved directly
     from integer power inequalities `10^a ≤ s^200` and `s^200 ≤ 10^b` (zero unproved `Prop`s);
   - Exact verification for every row `s ∈ {9, 8, 7, 6, 5, 4, 3, 2}` that `θ(d)` clears Greaves's
     `P_r` threshold `1 / (r - δ_r)` (using `d_lo`) and does not clear `P_{r-1}` (using `d_hi`),
     where `δ_5 = 0.124821`..`δ_{15} = 0.124821` (Greaves 2001, pp. 174–175; Greaves 1982, p. 331).
-/

namespace DigitSums.S011GreavesMargins

/-! ## 1. Greaves Weighted Linear Sieve Constants & Base-10 `{0, 1}` `P_{12}` Margins -/

/-- Greaves's weighted linear sieve constant `δ_r = 0.124821` for `r ≥ 5`
    (G. Greaves, *Sieves in Number Theory*, Springer, 2001, Ch. 5, pp. 174–175, Table 5.1;
     building on G. Greaves, *Acta Arith.* **40** (1982), 297–332, Corollary 1 & p. 331,
     and *Acta Arith.* **47** (1986), 71–96). -/
def greavesDeltaGe5 : ℚ := 124821 / 1000000

/-- Greaves (1982, *Acta Arith.* **40**, eq. (1.24) & p. 331) `R = 12` constant `Δ_{12} = 0.124819`
    quoted in `S011_base10_01_unconditional_P12.md` (Proof of Theorem 3). -/
def greavesDelta12_1982 : ℚ := 124819 / 1000000

/-- Rounded constant `0.1249` used in `Q066/s011_sky_v4.md` Theorem 1.4 table. -/
def greavesDeltaRoundedQ066 : ℚ := 1249 / 10000

/-- Greaves threshold `1 / (r - δ_r)` for `P_r` (`r ≥ 5`) using Greaves (2001) `δ_r = 0.124821`. -/
def greavesThreshold (r : ℕ) : ℚ := 1 / ((r : ℚ) - greavesDeltaGe5)

/-- Certified unequal-block Type I level lower bound `θ_unequal_lo = 0.0842158598`
    quoted from the 50-digit outward-rounded certificate (`N_grid = 5000`, `h = 10⁻⁴`,
    `p12_base10_v2_certificate.txt`). -/
def theta_unequal_lo : ℚ := 842158598 / 10000000000

/-- Sieve level exponent `y_exp = θ_unequal_lo - 2 * 10⁻⁶ = 0.0842138598` (`ε = 10⁻⁶`). -/
def y_exp_p12 : ℚ := theta_unequal_lo - 2 / 1000000

/-- **(1a) Main `P_{12}` margin (`L071` Item 1):**
    `0.0842158598 > 1 / (12 - 0.124821)` with exact positive rational margin
    `+6.602805... × 10⁻⁶`. -/
theorem p12_margin_greaves2001 :
    theta_unequal_lo > greavesThreshold 12 ∧
    theta_unequal_lo - greavesThreshold 12 > 66 / 10000000 := by
  unfold theta_unequal_lo greavesThreshold greavesDeltaGe5
  norm_num

/-- **(1b) `P_{12}` margin after subtracting `2ε = 2 × 10⁻⁶` and against Greaves (1982) `Δ_{12}`
    and `Q066`'s `0.1249`:** all clear unconditionally, while `θ_unequal_lo < 1 / (11 - 0.124821)`
    (`P_{11}` is not reached). -/
theorem p12_margin_variants_and_p11_ceiling :
    y_exp_p12 > greavesThreshold 12 ∧
    y_exp_p12 > 1 / (12 - greavesDelta12_1982) ∧
    theta_unequal_lo > 1 / (12 - greavesDeltaRoundedQ066) ∧
    theta_unequal_lo < greavesThreshold 11 := by
  unfold y_exp_p12 theta_unequal_lo greavesThreshold
    greavesDeltaGe5 greavesDelta12_1982 greavesDeltaRoundedQ066
  norm_num

/-! ## 2. Hölder Exponent Identities & `(Ω_3)` Exponent Cancellation (`L071` Item 2) -/

/-- Unequal-block Hölder exponents `p_1 = 1179 / 200 = 5.895` and `p_2 = 1179 / 179`. -/
def p1_p12 : ℚ := 1179 / 200
def p2_p12 : ℚ := 1179 / 179

/-- **(2a) Exact 6-block Hölder identity:** `5 / p_1 + 1 / p_2 = 1`. -/
theorem holder_p12_identity : 5 / p1_p12 + 1 / p2_p12 = 1 := by
  unfold p1_p12 p2_p12
  norm_num

/-- **(2b) Algebraic `(Ω_3)` exponent cancellation (rational exponent form):**
    Whenever `2 / l + 1 / (2 * K) = 1` (`l ≠ 0`, `K ≠ 0`),
    - `-2 + 2 * (2 / l) + 1 / (2 * K) = -1 / (2 * K)` (the `Q` prefactor cancellation in `L071`), and
    - `-2 + 3 * (2 / l) + 3 * (1 / (2 * K)) = 1` (the `s^M = Q` balanced `Q^3 / Q^2 = Q^1` identity in
      `S011_ellipsephic_palindromes_unconditional.md`, Proof of Theorem 2). -/
theorem omega3_exponent_identities_rat {l K : ℚ} (hHolder : 2 / l + 1 / (2 * K) = 1) :
    -2 + 2 * (2 / l) + 1 / (2 * K) = -1 / (2 * K) ∧
    -2 + 3 * (2 / l) + 3 * (1 / (2 * K)) = 1 := by
  have hneg : -1 / (2 * K) = -(1 / (2 * K)) := by ring
  rw [hneg]
  constructor <;> linarith

/-- **(2c) Real-power `(Ω_3)` cancellation (`L071` Item 2 verbatim):**
    For every real `Q > 0` and real exponents `l, K` satisfying `2 / l + 1 / (2 * K) = 1`,
    `(1 / Q^2) * (Q^2)^(2 / l) * Q^(1 / (2 * K)) = Q^(-1 / (2 * K))`. -/
theorem omega3_rpow_cancellation {Q l K : ℝ} (hQ : 0 < Q)
    (hHolder : 2 / l + 1 / (2 * K) = 1) :
    (1 / Q ^ (2 : ℝ)) * ((Q ^ (2 : ℝ)) ^ (2 / l)) * (Q ^ (1 / (2 * K)))
      = Q ^ (-1 / (2 * K)) := by
  have hQ_nonneg : 0 ≤ Q := hQ.le
  rw [one_div, ← Real.rpow_neg hQ_nonneg, ← Real.rpow_mul hQ_nonneg,
      ← Real.rpow_add hQ, ← Real.rpow_add hQ]
  congr 1
  have hneg : -1 / (2 * K) = -(1 / (2 * K)) := by ring
  rw [hneg]
  linarith

/-! ## 3. Ellipsephic Palindromes `P_r` Table (`L071` Item 3) -/

/-- Palindromic level of distribution `θ(d) = d / (2 + d)` (over `ℝ`). -/
noncomputable def thetaPalReal (d : ℝ) : ℝ := d / (2 + d)

/-- Palindromic level of distribution `θ(d) = d / (2 + d)` (over `ℚ`). -/
def thetaPalRat (d : ℚ) : ℚ := d / (2 + d)

/-- Strict monotonicity of `θ(d) = d / (2 + d)` for `d₁, d₂ > -2`:
    Justifies bounding `θ(d)` from below using a rational lower bound `d_lo ≤ d`,
    and from above using a rational upper bound `d ≤ d_hi`. -/
theorem thetaPalReal_mono {d₁ d₂ : ℝ} (h₁ : -2 < d₁) (hle : d₁ ≤ d₂) :
    thetaPalReal d₁ ≤ thetaPalReal d₂ := by
  unfold thetaPalReal
  have hd₁ : 0 < 2 + d₁ := by linarith
  have hd₂ : 0 < 2 + d₂ := by linarith
  rw [div_le_div_iff₀ hd₁ hd₂]
  nlinarith

/-- Base-10 palindromic dimension `d(s) = log s / (2 log 10)` (`b = 10` in Theorem 3). -/
noncomputable def palDimBase10 (s : ℕ) : ℝ :=
  Real.log (s : ℝ) / (2 * Real.log 10)

/-- General helper deriving `a / (2 * N) ≤ palDimBase10 s ≤ b / (2 * N)` from exact natural-number
    power inequalities `10^a ≤ s^N` and `s^N ≤ 10^b` (`N > 0`, `s ≥ 2`). -/
lemma palDimBase10_bounds {s N a b : ℕ} (hs : 2 ≤ s) (hN : 0 < N)
    (hlo : 10 ^ a ≤ s ^ N) (hhi : s ^ N ≤ 10 ^ b) :
    (a : ℝ) / (2 * (N : ℝ)) ≤ palDimBase10 s ∧
    palDimBase10 s ≤ (b : ℝ) / (2 * (N : ℝ)) := by
  unfold palDimBase10
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hs)
  have h10_pos : (0 : ℝ) < (10 : ℝ) := by norm_num
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdenom_pos : 0 < 2 * Real.log 10 := by positivity
  have hlo_r : (10 : ℝ) ^ a ≤ (s : ℝ) ^ N := by exact_mod_cast hlo
  have hhi_r : (s : ℝ) ^ N ≤ (10 : ℝ) ^ b := by exact_mod_cast hhi
  have hlog_lo : (a : ℝ) * Real.log 10 ≤ (N : ℝ) * Real.log (s : ℝ) := by
    have := Real.log_le_log (by positivity) hlo_r
    simpa [Real.log_pow] using this
  have hlog_hi : (N : ℝ) * Real.log (s : ℝ) ≤ (b : ℝ) * Real.log 10 := by
    have := Real.log_le_log (by positivity) hhi_r
    simpa [Real.log_pow] using this
  constructor
  · rw [div_le_div_iff₀ (by positivity) hdenom_pos]
    linarith
  · rw [div_le_div_iff₀ hdenom_pos (by positivity)]
    linarith

lemma thetaPalRat_cast (d : ℚ) : (thetaPalRat d : ℝ) = thetaPalReal (d : ℝ) := by
  unfold thetaPalRat thetaPalReal
  push_cast
  rfl

/-- Bundle certifying a single row `(s, r)` of the Theorem 3 palindromes `P_r` table:
    1. `d_lo ≤ palDimBase10 s ≤ d_hi` (correct rounding direction on `d`);
    2. `thetaPalRat d_lo > greavesThreshold r` (rational check clearing `P_r`);
    3. `thetaPalReal (palDimBase10 s) > (greavesThreshold r : ℝ)` (real level clears `P_r`);
    4. `thetaPalReal (palDimBase10 s) < (greavesThreshold (r - 1) : ℝ)` (`P_{r-1}` is not cleared,
       so `P_r` is the sharp integer index for `θ(d)`). -/
def PalindromeRowCertified (s r : ℕ) (d_lo d_hi : ℚ) : Prop :=
  (d_lo : ℝ) ≤ palDimBase10 s ∧
  palDimBase10 s ≤ (d_hi : ℝ) ∧
  thetaPalRat d_lo > greavesThreshold r ∧
  thetaPalRat d_hi < greavesThreshold (r - 1) ∧
  thetaPalReal (palDimBase10 s) > (greavesThreshold r : ℝ) ∧
  thetaPalReal (palDimBase10 s) < (greavesThreshold (r - 1) : ℝ)

lemma certify_row {s r a b : ℕ} (hs : 2 ≤ s)
    (hd_lo_nonneg : (-2 : ℝ) < (((a : ℚ) / 200 : ℚ) : ℝ))
    (hpow_lo : 10 ^ a ≤ s ^ 100) (hpow_hi : s ^ 100 ≤ 10 ^ b)
    (hpass : thetaPalRat ((a : ℚ) / 200) > greavesThreshold r)
    (hsharp : thetaPalRat ((b : ℚ) / 200) < greavesThreshold (r - 1)) :
    PalindromeRowCertified s r ((a : ℚ) / 200) ((b : ℚ) / 200) := by
  have hbds0 := palDimBase10_bounds hs (by norm_num : 0 < 100) hpow_lo hpow_hi
  have hbds1 : (((a : ℚ) / 200 : ℚ) : ℝ) ≤ palDimBase10 s := by
    have := hbds0.1; push_cast at this ⊢; linarith
  have hbds2 : palDimBase10 s ≤ (((b : ℚ) / 200 : ℚ) : ℝ) := by
    have := hbds0.2; push_cast at this ⊢; linarith
  refine ⟨hbds1, hbds2, hpass, hsharp, ?_, ?_⟩
  · have hmono := thetaPalReal_mono hd_lo_nonneg hbds1
    have hpass_r : (greavesThreshold r : ℝ) < (thetaPalRat ((a : ℚ) / 200) : ℝ) := by
      exact_mod_cast hpass
    rw [thetaPalRat_cast] at hpass_r
    linarith
  · have hd_pos : -2 < palDimBase10 s := lt_of_lt_of_le hd_lo_nonneg hbds1
    have hmono := thetaPalReal_mono hd_pos hbds2
    have hsharp_r : (thetaPalRat ((b : ℚ) / 200) : ℝ) < (greavesThreshold (r - 1) : ℝ) := by
      exact_mod_cast hsharp
    rw [thetaPalRat_cast] at hsharp_r
    linarith

/-- **Row 1 (`s = 9`, missing 1 digit):** `0.475 ≤ d ≤ 0.480`, clears **`P_6`** (not `P_5`). -/
theorem row1_base10_s9_P6 : PalindromeRowCertified 9 6 (95 / 200) (96 / 200) :=
  certify_row (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold thetaPalRat greavesThreshold greavesDeltaGe5; norm_num)
    (by unfold thetaPalRat greavesThreshold greavesDeltaGe5; norm_num)

/-- **Row 2 (`s = 8`, missing 2 digits):** `0.450 ≤ d ≤ 0.455`, clears **`P_6`** (not `P_5`). -/
theorem row2_base10_s8_P6 : PalindromeRowCertified 8 6 (90 / 200) (91 / 200) :=
  certify_row (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold thetaPalRat greavesThreshold greavesDeltaGe5; norm_num)
    (by unfold thetaPalRat greavesThreshold greavesDeltaGe5; norm_num)

/-- **Row 3 (`s = 7`, missing 3 digits):** `0.420 ≤ d ≤ 0.425`, clears **`P_6`** (not `P_5`). -/
theorem row3_base10_s7_P6 : PalindromeRowCertified 7 6 (84 / 200) (85 / 200) :=
  certify_row (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold thetaPalRat greavesThreshold greavesDeltaGe5; norm_num)
    (by unfold thetaPalRat greavesThreshold greavesDeltaGe5; norm_num)

/-- **Row 4 (`s = 6`, missing 4 digits):** `0.385 ≤ d ≤ 0.390`, clears **`P_7`** (not `P_6`). -/
theorem row4_base10_s6_P7 : PalindromeRowCertified 6 7 (77 / 200) (78 / 200) :=
  certify_row (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold thetaPalRat greavesThreshold greavesDeltaGe5; norm_num)
    (by unfold thetaPalRat greavesThreshold greavesDeltaGe5; norm_num)

/-- **Row 5 (`s = 5`, `{0,1,2,3,4}`):** `0.345 ≤ d ≤ 0.350`, clears **`P_7`** (not `P_6`). -/
theorem row5_base10_s5_P7 : PalindromeRowCertified 5 7 (69 / 200) (70 / 200) :=
  certify_row (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold thetaPalRat greavesThreshold greavesDeltaGe5; norm_num)
    (by unfold thetaPalRat greavesThreshold greavesDeltaGe5; norm_num)

/-- **Row 6 (`s = 4`, `{0,1,2,3}`):** `0.300 ≤ d ≤ 0.305`, clears **`P_8`** (not `P_7`). -/
theorem row6_base10_s4_P8 : PalindromeRowCertified 4 8 (60 / 200) (61 / 200) :=
  certify_row (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold thetaPalRat greavesThreshold greavesDeltaGe5; norm_num)
    (by unfold thetaPalRat greavesThreshold greavesDeltaGe5; norm_num)

/-- **Row 7 (`s = 3`, `{0,1,2}`):** `0.235 ≤ d ≤ 0.240`, clears **`P_{10}`** (not `P_9`). -/
theorem row7_base10_s3_P10 : PalindromeRowCertified 3 10 (47 / 200) (48 / 200) :=
  certify_row (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold thetaPalRat greavesThreshold greavesDeltaGe5; norm_num)
    (by unfold thetaPalRat greavesThreshold greavesDeltaGe5; norm_num)

/-- **Row 8 (`s = 2`, `{0,1}`):** `0.150 ≤ d ≤ 0.155`, clears **`P_{15}`** (not `P_{14}`). -/
theorem row8_base10_s2_P15 : PalindromeRowCertified 2 15 (30 / 200) (31 / 200) :=
  certify_row (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold thetaPalRat greavesThreshold greavesDeltaGe5; norm_num)
    (by unfold thetaPalRat greavesThreshold greavesDeltaGe5; norm_num)

/-- Master theorem packaging all 8 rows of the `S011` ellipsephic palindromes `P_r` table. -/
theorem s011_palindromes_all_8_rows :
    PalindromeRowCertified 9 6 (95 / 200) (96 / 200) ∧
    PalindromeRowCertified 8 6 (90 / 200) (91 / 200) ∧
    PalindromeRowCertified 7 6 (84 / 200) (85 / 200) ∧
    PalindromeRowCertified 6 7 (77 / 200) (78 / 200) ∧
    PalindromeRowCertified 5 7 (69 / 200) (70 / 200) ∧
    PalindromeRowCertified 4 8 (60 / 200) (61 / 200) ∧
    PalindromeRowCertified 3 10 (47 / 200) (48 / 200) ∧
    PalindromeRowCertified 2 15 (30 / 200) (31 / 200) :=
  ⟨row1_base10_s9_P6, row2_base10_s8_P6, row3_base10_s7_P6, row4_base10_s6_P7,
   row5_base10_s5_P7, row6_base10_s4_P8, row7_base10_s3_P10, row8_base10_s2_P15⟩

#print axioms p12_margin_greaves2001
#print axioms p12_margin_variants_and_p11_ceiling
#print axioms holder_p12_identity
#print axioms omega3_exponent_identities_rat
#print axioms omega3_rpow_cancellation
#print axioms thetaPalReal_mono
#print axioms s011_palindromes_all_8_rows

end DigitSums.S011GreavesMargins
