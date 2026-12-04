import Mathlib.Data.Rat.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# L081: Finite and Arithmetic Cores for P20 (D17) and P22 (D18)

Formalizes the uncovered finite, combinatorial, matrix-primitivity, and exact
rational arithmetic statements underlying:
- **P20** (`views/P20-tilted-digit-sum-primes/build/tilted_digit_sum_primes.tex`, D17):
  large-base circle-method exponent margins (`thm:C6`, `cor:BV`), small-base
  almost-prime margins and base-2 tilted Fourier identity (`prop:B2`), and
  base-2 `L^{3/2}` keyhole-contour margins (`lem:cert`, `thm:A`, `tab:base2_margins`).
- **P22** (`views/P22-forbidden-block-primes/build/forbidden_block_primes.tex`, D18):
  exact KMP transition matrices, primitivity (`decide`), Perron–Frobenius root
  enclosures, and Maynard/circle-method/two-base rational gates (`thm:base10`,
  `tab:cert10`, `lem:contract10`, `thm:base2`, `lem:major2`, `tab:cert2`,
  `thm:asymp_lp`, `cor:asymp_four_words`, `tab:cert_lp_four`, `tab:cert_base10_all_L`,
  `cor:twobase_p3_base10`, `thm:twobase_lower`, `thm:d18-base10-all`, `thm:d18-all-bases`).

Already covered in `L001`–`L080` (not duplicated here):
- `L064` (`D18Reflection.lean`, `D18FailureMajorize.lean`): digit-reflection
  symmetry `d ↦ 9 - d`, KMP failure majorization for non-decreasing witnesses,
  and the 14 non-constant Bell patterns at `L = 4` (`thm:asymp_base10_all`).

All proofs use exact `ℚ`/`ℕ` arithmetic (`norm_num`, `linarith`, `ring`, `decide`).
Zero `sorry`, zero `axiom`, zero `native_decide`.
-/

namespace DigitSums.P20P22Cores

/-! ## Part 1: P20 (Tilted Digit-Sum Primes, D17) -/

/-- P20 `thm:C6` (`sec:proof_C6`, line 218): Far minor-arc saving `η - 1/20 < -1/50`
under `η < 1/40`. -/
theorem p20_thmC6_far_minor_margin {η : ℚ} (hη : η < 1 / 40) :
    η - 1 / 20 < -1 / 50 := by
  linarith

/-- P20 `thm:C6` (`sec:proof_C6`, line 235): Intermediate-arc saving `3η - 1/2 < -1/4`
under `η < 1/40`. -/
theorem p20_thmC6_interm_margin {η : ℚ} (hη : η < 1 / 40) :
    3 * η - 1 / 2 < -1 / 4 := by
  linarith

/-- P20 `thm:C6` (`sec:proof_C6`, line 291): Entropy-condition lower bound
`10^(39/40) > 4`, expressed in exact integer powers as `10^39 > 4^40`. -/
theorem p20_thmC6_entropy_pow : (4 : ℕ) ^ 40 < 10 ^ 39 := by
  norm_num

/-- P20 `cor:BV` (`sec:proof_BV`, lines 313, 322, 327, 331, 333):
At `θ = 1/10`, `ε₀ = 1/6 - θ = 1/15`, `ε₀/10 = 1/150`, `R₁^(-1/6) = X^(-1/900)`;
for `η < 1/1800` and `A > 0` with `C = 12(A + 10)`:
(1) far minor arcs `η - 1/900 < -1/1800`,
(2) intermediate arcs `3η - 1/6 < -3/20`,
(3) log exponent `9 - (3/20) C < -A - 2`. -/
theorem p20_corBV_exponents {η A : ℚ} (hη : η < 1 / 1800) (hA : 0 < A) :
    (1 / 6 - (1 / 10 : ℚ) = 1 / 15) ∧
    ((1 / 15 : ℚ) / 10 = 1 / 150) ∧
    ((1 / 150 : ℚ) * (1 / 6) = 1 / 900) ∧
    (η - 1 / 900 < -1 / 1800) ∧
    (3 * η - 1 / 6 < -3 / 20) ∧
    (9 - (3 / 20) * (12 * (A + 10)) < -A - 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by linarith, by linarith, by linarith⟩

/-- P20 `prop:B2` (`item:B2_1`, `sec:proof_B2`, lines 112, 368–378):
Exact rational comparisons for small bases `g = 3, 4` against Greaves' `P_3`
threshold `0.361` and `P_2` threshold `0.54464`. -/
theorem p20_propB2_small_base_margins :
    let η3 : ℚ := 464974 / 1000000
    let η4 : ℚ := 442888 / 1000000
    let η4_ub : ℚ := 45476 / 100000
    let greavesP2 : ℚ := 54464 / 100000
    let greavesP3 : ℚ := 361 / 1000
    η3 < 1 / 2 ∧
    (1 - η3) - greavesP3 > 17 / 100 ∧
    η4 < η4_ub ∧
    1 - η4_ub = 54524 / 100000 ∧
    1 - η4_ub > greavesP2 ∧
    (1 - η4) - greavesP2 > 11 / 1000 := by
  norm_num

/-- P20 `prop:B2` (`item:B2_2`, line 114, 382) and `sec:base2_L1` (line 444):
Exact algebraic identity for the base-2 tilted single-bit squared modulus:
with `α = 1/2 + δ` and `c² + s² = 1` (representing `cos²(πξ) + sin²(πξ) = 1`),
`(1 - α)² + α² + 2α(1 - α)(1 - 2s²) = 1 - (1 - 4δ²)s² = c² + 4δ²s²`,
and the half-shift pair sum `(c² + 4δ²s²) + (s² + 4δ²c²) = 1 + 4δ² > 1` for `δ ≠ 0`. -/
theorem p20_base2_tilted_modulus_sq (δ c s : ℚ) (hcs : c ^ 2 + s ^ 2 = 1) :
    let α := 1 / 2 + δ
    (1 - α) ^ 2 + α ^ 2 + 2 * α * (1 - α) * (1 - 2 * s ^ 2) = 1 - (1 - 4 * δ ^ 2) * s ^ 2 ∧
    1 - (1 - 4 * δ ^ 2) * s ^ 2 = c ^ 2 + 4 * δ ^ 2 * s ^ 2 ∧
    (c ^ 2 + 4 * δ ^ 2 * s ^ 2) + (s ^ 2 + 4 * δ ^ 2 * c ^ 2) = 1 + 4 * δ ^ 2 := by
  refine ⟨by ring, ?_, ?_⟩
  · have hc : c ^ 2 = 1 - s ^ 2 := by linarith
    rw [hc]; ring
  · have hc : c ^ 2 = 1 - s ^ 2 := by linarith
    rw [hc]; ring

/-- P20 `lem:cert` (line 483): Certified Collatz–Wielandt upper bound
`CW_max ≤ 1.047870694933942 < 131/125 = 1.048`, and `(131/125)^1000 < 2^68`,
proving `log₂(CW_max) < 68/1000 = 0.068 = σ_{3/2} < 1/12`.
We prove `(131/125)^250 < 2^17` and raise both sides to the 4th power. -/
theorem p20_lemCert_cw_bound :
    (1047870694933942 : ℚ) / 10 ^ 15 < 131 / 125 ∧
    ((131 : ℚ) / 125) ^ 1000 < (2 : ℚ) ^ 68 ∧
    (68 : ℚ) / 1000 < 1 / 12 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  have h250 : ((131 : ℚ) / 125) ^ 250 < (2 : ℚ) ^ 17 := by norm_num
  have h0 : (0 : ℚ) ≤ ((131 : ℚ) / 125) ^ 250 := by positivity
  calc ((131 : ℚ) / 125) ^ 1000
      = (((131 : ℚ) / 125) ^ 250) ^ 4 := by ring
    _ < ((2 : ℚ) ^ 17) ^ 4 := by gcongr
    _ = (2 : ℚ) ^ 68 := by ring

/-- P20 `thm:A` (`sec:base2_proof` Part 1, lines 526, 535–538):
Saddle-arc `L^{3/2}` exponent margins with `σ_{3/2} = 68/1000`, `θ₀ = 40/1000`, `C = 200`. -/
theorem p20_thmA_saddle_exponents :
    let σ : ℚ := 68 / 1000
    let θ0 : ℚ := 40 / 1000
    (2 / 3 : ℚ) * σ - 1 / 20 = -7 / 1500 ∧
    (2 / 3 : ℚ) * σ - 1 / 20 < -46 / 10000 ∧
    2 * σ - 1 / 6 = -23 / 750 ∧
    2 * σ - 1 / 6 < -306 / 10000 ∧
    (8 / 3 : ℚ) - 200 * (306 / 10000) < -3 ∧
    θ0 < 1 / 16 ∧
    4 * (200 : ℕ) + 4 = 804 := by
  norm_num

/-- P20 `thm:A` (`sec:base2_proof` Parts 2–4 & `tab:base2_margins`, lines 542–586):
Exact rational verification of the balanced radial saving, net power-saving
margin at `δ₀ = 0.0020`, and top-bit truncation `(502/1000)^4 < 2^(-7/2)`
(which implies `1.5 + 4 log₂(0.502) < -2`). -/
theorem p20_thmA_keyhole_margins :
    let σ : ℚ := 68 / 1000
    let c_rad : ℚ := 6327285 / 10 ^ 10
    let c_q : ℚ := c_rad / (3 / 2 + 1 / 6 - 2 * σ)
    let rad_save : ℚ := 1267662 / 10 ^ 11
    let dmr_save : ℚ := 2260 / 10 ^ 8
    let deficit : ℚ := 1154174 / 10 ^ 11
    let net_margin : ℚ := 1134871 / 10 ^ 12
    c_rad - (3 / 2) * c_q = c_q * (1 / 6 - 2 * σ) ∧
    c_rad - (3 / 2) * c_q ≥ rad_save ∧
    rad_save < dmr_save ∧
    rad_save - deficit > net_margin ∧
    net_margin > 1 / 10 ^ 6 ∧
    (502 : ℕ) ^ 8 * 2 ^ 7 < 1000 ^ 8 := by
  norm_num

/-! ## Part 2: P22 (Forbidden-Block Primes, D18) -/

/-- Exact KMP adjacency matrix `M_{00}(0)` (2×2) for decimal word `00`. -/
def mat00 : Matrix (Fin 2) (Fin 2) ℕ := !![9, 1; 9, 0]

/-- Exact KMP adjacency matrix `M_{13}(0)` (2×2) for decimal word `13`. -/
def mat13 : Matrix (Fin 2) (Fin 2) ℕ := !![9, 1; 8, 1]

/-- Exact KMP adjacency matrix `M_{000}(0)` (3×3) for decimal word `000`. -/
def mat000 : Matrix (Fin 3) (Fin 3) ℕ := !![9, 1, 0; 9, 0, 1; 9, 0, 0]

/-- Exact KMP adjacency matrix `M_{137}(0)` (3×3) for decimal word `137`. -/
def mat137 : Matrix (Fin 3) (Fin 3) ℕ := !![9, 1, 0; 8, 1, 1; 8, 1, 0]

/-- Exact KMP adjacency matrix `M_{1^4}(0)` (4×4) for binary word `1111`. -/
def mat1111 : Matrix (Fin 4) (Fin 4) ℕ :=
  !![1, 1, 0, 0;
     1, 0, 1, 0;
     1, 0, 0, 1;
     1, 0, 0, 0]

/-- Exact KMP adjacency matrix `M_{1^5}(0)` (5×5) for binary word `11111`. -/
def mat11111 : Matrix (Fin 5) (Fin 5) ℕ :=
  !![1, 1, 0, 0, 0;
     1, 0, 1, 0, 0;
     1, 0, 0, 1, 0;
     1, 0, 0, 0, 1;
     1, 0, 0, 0, 0]

/-- P22 `sec:setup10` (line 268): Primitivity of `M_{00}(0)` (`M^2 > 0`) and `M_{13}(0)` (`M^2 > 0`). -/
theorem p22_base10_2state_primitive :
    (∀ i j : Fin 2, 0 < (mat00 * mat00) i j) ∧
    (∀ i j : Fin 2, 0 < (mat13 * mat13) i j) := by
  decide

/-- P22 `sec:setup10` (line 268): Primitivity of `M_{000}(0)` (`M^3 > 0`) and `M_{137}(0)` (`M^3 > 0`). -/
theorem p22_base10_3state_primitive :
    (∀ i j : Fin 3, 0 < (mat000 * mat000 * mat000) i j) ∧
    (∀ i j : Fin 3, 0 < (mat137 * mat137 * mat137) i j) := by
  decide

/-- P22 `sec:base2` (line 524): Primitivity of `M_{1^4}(0)` (`M^4 > 0`) and `M_{1^5}(0)` (`M^5 > 0`). -/
theorem p22_base2_primitive :
    (∀ i j : Fin 4, 0 < (mat1111 * mat1111 * mat1111 * mat1111) i j) ∧
    (∀ i j : Fin 5, 0 < (mat11111 * mat11111 * mat11111 * mat11111 * mat11111) i j) := by
  decide

/-- P22 `tab:cert10` (lines 302–316) and `lem:contract10` (line 388):
Characteristic-polynomial root enclosures verifying that each `ρ_lo` in `tab:cert10`
is strictly below the Perron–Frobenius root `ρ_w`, and `ρ_w < 10` (hence `4/ρ_w > 0.40`).
- `00`: `p(x) = x² - 9x - 9`, `p(ρ_lo) < 0 < p(10)`
- `000`: `p(x) = x³ - 9x² - 9x - 9`, `p(ρ_lo) < 0 < p(10)`
- `13`: `p(x) = x² - 10x + 1`, `p(ρ_lo) < 0 < p(10)`
- `137`: `p(x) = x³ - 10x² + 1`, `p(ρ_lo) < 0 < p(10)`. -/
theorem p22_base10_pf_enclosures :
    let r00 : ℚ := 9908326913 / 10 ^ 9
    let r000 : ℚ := 9990975590 / 10 ^ 9
    let r13 : ℚ := 9898979485 / 10 ^ 9
    let r137 : ℚ := 9989979929 / 10 ^ 9
    (r00 ^ 2 - 9 * r00 - 9 < 0 ∧ (10 : ℚ) ^ 2 - 9 * 10 - 9 > 0) ∧
    (r000 ^ 3 - 9 * r000 ^ 2 - 9 * r000 - 9 < 0 ∧ (10 : ℚ) ^ 3 - 9 * 10 ^ 2 - 9 * 10 - 9 > 0) ∧
    (r13 ^ 2 - 10 * r13 + 1 < 0 ∧ (10 : ℚ) ^ 2 - 10 * 10 + 1 > 0) ∧
    (r137 ^ 3 - 10 * r137 ^ 2 + 1 < 0 ∧ (10 : ℚ) ^ 3 - 10 * 10 ^ 2 + 1 > 0) := by
  norm_num

/-- P22 `lem:contract10` (line 388): `4 / ρ > 40 / 100` whenever `0 < ρ < 10`. -/
theorem p22_lemContract10_cw {ρ : ℚ} (hpos : 0 < ρ) (hlt : ρ < 10) :
    (40 : ℚ) / 100 < 4 / ρ := by
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 100) hpos]
  linarith

/-- P22 `tab:cert10` (lines 302–316), `tab:cert3` (lines 1560–1571), `prop:typeI` (line 438),
and `sec:certificates` (line 1552):
All 12 Maynard gate inequalities for `tab:cert10` and `tab:cert3`, the exact Type I
level `θ_I = 1 - σ₁ ≥ 0.680608 > 16/25`, and `59/433 < 23(2 - 235/154)/80 = 1679/12320`. -/
theorem p22_tabCert10_and_cert3_gates :
    let g1 : ℚ := 27 / 77
    let g2 : ℚ := 23 / 160
    let g3 : ℚ := 59 / 433
    -- tab:cert10 worst-case bounds (00, 000, 13, 137)
    (319392 / 10 ^ 6 < g1) ∧
    (128997 / 10 ^ 6 < g2) ∧
    (123754 / 10 ^ 6 < g3) ∧
    -- prop:typeI level
    (1 - (319392 : ℚ) / 10 ^ 6 = 680608 / 10 ^ 6) ∧
    ((680608 : ℚ) / 10 ^ 6 > 16 / 25) ∧
    -- tab:cert3 cross-check worst-case bounds (137)
    (346725 / 10 ^ 6 < g1) ∧
    (142288 / 10 ^ 6 < g2) ∧
    (135142 / 10 ^ 6 < g3) ∧
    -- sec:certificates line 1552 rounded vs exact gate
    (23 * (2 - (235 : ℚ) / 154) / 80 = 1679 / 12320) ∧
    (g3 < 1679 / 12320) := by
  norm_num

/-- P22 `thm:base2`, `lem:major2`, `tab:cert2` (lines 534, 585, 605, 620–624, 1574–1594):
Perron–Frobenius root enclosures for `1111` (`x⁴ - x³ - x² - x - 1`) and `11111`
(`x⁵ - x⁴ - x³ - x² - x - 1`), contraction constants `c_R = 4 / ρ_R³`,
Type I levels `θ_I > 1/2`, and Kuhn/Jurkat–Richert sieve parameters `β_R, α_R, s_R`. -/
theorem p22_base2_enclosures_and_sieve :
    let r4 : ℚ := 1927561975 / 10 ^ 9
    let r5 : ℚ := 1965948236 / 10 ^ 9
    let θ4 : ℚ := 527655 / 10 ^ 6
    let θ5 : ℚ := 542682 / 10 ^ 6
    let β4 : ℚ := θ4 / 2 - 5 / 10 ^ 4
    let β5 : ℚ := θ5 / 2 - 5 / 10 ^ 4
    let α4 : ℚ := 1 - 3 * β4
    let α5 : ℚ := 1 - 3 * β5
    -- PF root enclosures (strictly below root, and root < 2)
    (r4 ^ 4 - r4 ^ 3 - r4 ^ 2 - r4 - 1 < 0 ∧ (2 : ℚ) ^ 4 - 2 ^ 3 - 2 ^ 2 - 2 - 1 > 0) ∧
    (r5 ^ 5 - r5 ^ 4 - r5 ^ 3 - r5 ^ 2 - r5 - 1 < 0 ∧ (2 : ℚ) ^ 5 - 2 ^ 4 - 2 ^ 3 - 2 ^ 2 - 2 - 1 > 0) ∧
    -- lem:major2 contraction constants at upper bounds r4_hi = 1.9276, r5_hi = 1.9660
    ((19276 / 10 ^ 4 : ℚ) ^ 4 - (19276 / 10 ^ 4) ^ 3 - (19276 / 10 ^ 4) ^ 2 - (19276 / 10 ^ 4) - 1 > 0) ∧
    (4 / (19276 / 10 ^ 4 : ℚ) ^ 3 > 55 / 100) ∧
    ((19660 / 10 ^ 4 : ℚ) ^ 5 - (19660 / 10 ^ 4) ^ 4 - (19660 / 10 ^ 4) ^ 3 - (19660 / 10 ^ 4) ^ 2 - (19660 / 10 ^ 4) - 1 > 0) ∧
    (4 / (19660 / 10 ^ 4 : ℚ) ^ 3 > 52 / 100) ∧
    -- Type I margins and Kuhn/Jurkat-Richert parameters
    (2 * θ4 - 1 = 5531 / 10 ^ 5 ∧ θ5 > θ4) ∧
    (β4 = 2633275 / 10 ^ 7 ∧ α4 = 2100175 / 10 ^ 7 ∧ 2 < θ4 / α4 ∧ θ4 / α4 < 3) ∧
    (β5 = 2708410 / 10 ^ 7 ∧ α5 = 1874770 / 10 ^ 7 ∧ 2 < θ5 / α5 ∧ θ5 / α5 < 3) ∧
    (2 * β4 = θ4 - 1 / 1000 ∧ 2 * β5 = θ5 - 1 / 1000) := by
  norm_num

/-- P22 `thm:asymp_lp` (lines 853–877): Conjugate-exponent algebra and positivity of
both minor-arc saving exponents under the `L^p` gate `σ_p < (2 - p)/5` for `p ∈ (1, 2)`. -/
theorem p22_thmAsympLp_gate_algebra {p σ : ℚ} (hp1 : 1 < p) (hp2 : p < 2)
    (hgate : σ < (2 - p) / 5) :
    let q := p / (p - 1)
    (1 / q = (p - 1) / p) ∧
    (1 - 2 / q = (2 - p) / p) ∧
    (0 < (2 - p) / 2 - 2 * σ) ∧
    (σ - (2 - p) / 5 < 0) := by
  have hp0 : p ≠ 0 := by linarith
  have hpm1 : p - 1 ≠ 0 := by linarith
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · field_simp
  · field_simp; ring

/-- P22 `cor:asymp_four_words` (`tab:cert_lp_four`, lines 1608–1620) and
`thm:asymp_base10_all` (`tab:cert_base10_all_L`, lines 1672–1689):
All four short words and all 8 base-10 regimes clear `σ_p < (2 - p)/5`. -/
theorem p22_asymp_base10_all_gates :
    -- tab:cert_lp_four (p = 3/2, gate = 1/10)
    (88373 / 10 ^ 6 < (2 - (3 / 2 : ℚ)) / 5) ∧
    (91707 / 10 ^ 6 < (2 - (3 / 2 : ℚ)) / 5) ∧
    (93995 / 10 ^ 6 < (2 - (3 / 2 : ℚ)) / 5) ∧
    (92672 / 10 ^ 6 < (2 - (3 / 2 : ℚ)) / 5) ∧
    -- tab:cert_base10_all_L (all 8 regimes)
    (98256 / 10 ^ 6 < (2 - (3 / 2 : ℚ)) / 5) ∧
    (97921 / 10 ^ 6 < (2 - (3 / 2 : ℚ)) / 5) ∧
    (92402 / 10 ^ 6 < (2 - (3 / 2 : ℚ)) / 5) ∧
    (86884 / 10 ^ 6 < (2 - (3 / 2 : ℚ)) / 5) ∧
    (61554 / 10 ^ 6 < (2 - (8 / 5 : ℚ)) / 5) ∧
    (48686 / 10 ^ 6 < (2 - (31 / 20 : ℚ)) / 5) ∧
    (42484 / 10 ^ 6 < (2 - (3 / 2 : ℚ)) / 5) ∧
    (97537 / 10 ^ 6 < (2 - (3 / 2 : ℚ)) / 5) := by
  norm_num

/-- P22 `cor:twobase_p3_base10` (`tab:twobase_p3_base10`, lines 1143–1155):
All four base-10 words with their Ehlich–Zeller upper bounds clear `Γ_joint < 1/2`. -/
theorem p22_twobase_p3_table :
    ((285897 : ℚ) / 10 ^ 6 + 210229 / 10 ^ 6 < 1 / 2) ∧
    ((292208 : ℚ) / 10 ^ 6 + 201748 / 10 ^ 6 < 1 / 2) ∧
    ((315471 : ℚ) / 10 ^ 6 + 178547 / 10 ^ 6 < 1 / 2) ∧
    ((319394 : ℚ) / 10 ^ 6 + 178547 / 10 ^ 6 < 1 / 2) := by
  norm_num

/-- P22 `thm:twobase_lower` (lines 1327–1346): Exact arithmetic core of the
Cantor-gap avoidance induction for `A_{10,d} ∩ A_{3,2}`:
1. Case A (`ρ ∈ [3, 81/10]`): `(10/9) ρ ∈ [10/3, 9] ⊆ [3, 9]`.
2. Case B (`ρ ∈ (81/10, 9]`): `(10/27) ρ ∈ (3, 10/3] ⊆ [3, 9]`.
3. Witness count exponent: `a + b = M - 1` and `2a + 3b = k_init - 2` imply `a + 2b + 1 = k_init - M`.
4. Gap-separation check: `3^k ≥ 6 · 10^(m-1)` implies `(3^(k-1) + 1)/2 > 10^(m-1) - 1`,
   and `3^k ≤ 18 · 10^(m-1)` implies `(3^k - 1)/2 < 9 · 10^(m-1)`. -/
theorem p22_twobase_lower_induction_core :
    (∀ ρ : ℚ, 3 ≤ ρ → ρ ≤ 81 / 10 → 3 ≤ (10 / 9) * ρ ∧ (10 / 9) * ρ ≤ 9) ∧
    (∀ ρ : ℚ, 81 / 10 < ρ → ρ ≤ 9 → 3 < (10 / 27) * ρ ∧ (10 / 27) * ρ ≤ 9) ∧
    (∀ a b M k_init : ℤ, a + b = M - 1 → 2 * a + 3 * b = k_init - 2 →
      a + 2 * b + 1 = k_init - M) ∧
    (∀ (k m : ℕ), 1 ≤ k → 1 ≤ m →
      6 * 10 ^ (m - 1) ≤ 3 ^ k → 3 ^ k ≤ 18 * 10 ^ (m - 1) →
      ((3 ^ (k - 1) : ℚ) + 1) / 2 > (10 ^ (m - 1) : ℚ) - 1 ∧
      ((3 ^ k : ℚ) - 1) / 2 < 9 * (10 ^ (m - 1) : ℚ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ρ h1 h2; constructor <;> linarith
  · intro ρ h1 h2; constructor <;> linarith
  · intro a b M k_init h1 h2; linarith
  · intro k m hk _hm hlo hhi
    have h3k : (3 : ℚ) ^ k = 3 * (3 : ℚ) ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => simp [pow_succ, mul_comm]
    have hlo_q : (6 : ℚ) * (10 : ℚ) ^ (m - 1) ≤ (3 : ℚ) ^ k := by exact_mod_cast hlo
    have hhi_q : (3 : ℚ) ^ k ≤ 18 * (10 : ℚ) ^ (m - 1) := by exact_mod_cast hhi
    constructor <;> linarith

/-- P22 `thm:d18-base10-all` (line 1471) and `thm:d18-all-bases` (line 1530):
Universal positivity lower bounds on the local density factor `S_{b,w}`:
(1) in base 10, `(5 / (2ρ)) * 3 > 3/4` for `0 < ρ < 10`;
(2) for any `b ≥ 3` with `φ(b) ≥ 2` and `0 < ρ < b`, `b(φ - 1)/(φ ρ) > 1/2`. -/
theorem p22_universal_local_factor_bounds :
    (∀ ρ : ℚ, 0 < ρ → ρ < 10 → (5 / (2 * ρ)) * 3 > 3 / 4) ∧
    (∀ b φ ρ : ℚ, 3 ≤ b → 2 ≤ φ → 0 < ρ → ρ < b → b * (φ - 1) / (φ * ρ) > 1 / 2) := by
  constructor
  · intro ρ hpos hlt
    have h2 : 0 < 2 * ρ := by linarith
    rw [gt_iff_lt, div_mul_eq_mul_div, div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 4) h2]
    linarith
  · intro b φ ρ hb hφ hpos hlt
    have hφρ : 0 < φ * ρ := by positivity
    rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hφρ]
    nlinarith

/-- P22 `tab:d18-base10-partition` (lines 1450–1466) and `tab:d18-all-bases` (lines 1502–1523):
Worst-case exponents across all universal regimes clear all four Maynard gates
`1 - d < 1/21`, `σ₁ < 27/77`, `σ_{3/2} < 23/160`, `σ_{235/154} < 59/433`. -/
theorem p22_universal_maynard_gates :
    let gd : ℚ := 1 / 21
    let g1 : ℚ := 27 / 77
    let g2 : ℚ := 23 / 160
    let g3 : ℚ := 59 / 433
    -- tab:d18-base10-partition worst-case across L ≥ 2
    (45 / 10 ^ 4 < gd) ∧
    (333674 / 10 ^ 6 < g1) ∧
    (137134 / 10 ^ 6 < g2) ∧
    (131777 / 10 ^ 6 < g3) ∧
    -- tab:d18-all-bases worst-case across all b ≥ 2
    (417 / 10 ^ 6 < gd) ∧
    (34871 / 10 ^ 5 < g1) ∧
    (14146 / 10 ^ 5 < g2) ∧
    (13552 / 10 ^ 5 < g3) := by
  norm_num

end DigitSums.P20P22Cores

#print axioms DigitSums.P20P22Cores.p20_thmC6_far_minor_margin
#print axioms DigitSums.P20P22Cores.p20_thmC6_interm_margin
#print axioms DigitSums.P20P22Cores.p20_thmC6_entropy_pow
#print axioms DigitSums.P20P22Cores.p20_corBV_exponents
#print axioms DigitSums.P20P22Cores.p20_propB2_small_base_margins
#print axioms DigitSums.P20P22Cores.p20_base2_tilted_modulus_sq
#print axioms DigitSums.P20P22Cores.p20_lemCert_cw_bound
#print axioms DigitSums.P20P22Cores.p20_thmA_saddle_exponents
#print axioms DigitSums.P20P22Cores.p20_thmA_keyhole_margins
#print axioms DigitSums.P20P22Cores.p22_base10_2state_primitive
#print axioms DigitSums.P20P22Cores.p22_base10_3state_primitive
#print axioms DigitSums.P20P22Cores.p22_base2_primitive
#print axioms DigitSums.P20P22Cores.p22_base10_pf_enclosures
#print axioms DigitSums.P20P22Cores.p22_lemContract10_cw
#print axioms DigitSums.P20P22Cores.p22_tabCert10_and_cert3_gates
#print axioms DigitSums.P20P22Cores.p22_base2_enclosures_and_sieve
#print axioms DigitSums.P20P22Cores.p22_thmAsympLp_gate_algebra
#print axioms DigitSums.P20P22Cores.p22_asymp_base10_all_gates
#print axioms DigitSums.P20P22Cores.p22_twobase_p3_table
#print axioms DigitSums.P20P22Cores.p22_twobase_lower_induction_core
#print axioms DigitSums.P20P22Cores.p22_universal_local_factor_bounds
#print axioms DigitSums.P20P22Cores.p22_universal_maynard_gates
