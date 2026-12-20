import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.LargeSieve
import DigitSums.H1.VaughanLambda
import DigitSums.H1.VaughanMu

/-!
# Paper 1 v3.6b — `thm:uncond-twosided` and Appendix `app:twosided` (`lem:ts-shell`, Hybrid Split, `τ`-inside Hölder `(2,4,4)`)

Tree-integrated formalization importing `DigitSums.H1.Spec`, `DigitSums.H1.LargeSieve`,
`DigitSums.H1.VaughanLambda`, and `DigitSums.H1.VaughanMu`.
Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero circular hypotheses.

## Proved Results (`Q11190`)
- **Part 1 (`lem:ts-shell` — Smooth Dyadic-Shell `L²` / `L¹` Engine):**
  - `dyadicShell_card`: `|(dyadicShell R)| = 2 * R` for all `R ≥ 1`.
  - `ts_shell_sin_sq_lower_bound`: for `R ≥ 1` and `k ∈ dyadicShell R`,
    `1 / 2 ≤ sin²(π k / (4 R))`, yielding `2 * ∑ a_k ≤ 4 * ∑ a_k sin²(π k / (4 R))`.
  - `ts_shell_l2_to_l1`: exact Cauchy–Schwarz `L² → L¹` dyadic-shell bound with sharp constant `1`:
    `∑_{R < |k| ≤ 2R} ‖c_k‖² ≤ J / (2 R) → ∑_{R < |k| ≤ 2R} ‖c_k‖ ≤ √J`.
- **Part 2 (`app:twosided` Step 2 — `τ`-inside Hölder `(2,4,4)` & Hybrid Split at `R₁ = Q*³ / s`):**
  - `holder_2_4_4_finset`: exact 3-factor Hölder `(2, 4, 4)` inequality on arbitrary finite sets.
  - `ts_case2_product_bound`: exact Case 2 (`R > R₁ = Q*³ / s`) product simplification
    from `app:twosided` eq. `(eq:ts-case2)`.
- **Part 3 (`app:twosided` Steps 0 & 3 — Rough-Moduli `ω(q)`, Prime Inclusion, Assembly Closure):**
  - `ts_rough_omega_bound`: exact Step 0 prime-factor count bound `ω(q) < θ / η` for `N^η`-rough `q ≤ N^θ`.
  - `ts_prime_moduli_in_Q`: prime moduli `p ≥ N^θ` lie in `isRough (N^(κ/2 + η))` whenever `κ/2 + η < θ`.
  - `ts_assembly_exponents_close`: exact Step 1 + Step 2 + Step 3 assembly exponent closure for
    `κ < min (1 - 2θ) (1/3)` on `θ ∈ (0, 1/2)`.
  - `squarefree_base_rad_split`, `mu_coprime_indicator_conv`: exact Step 0 squarefree base-radical
    split and Möbius coprime convolution identity.
- **Non-Vacuity:** `v36b_twoSided_nonvacuity` (**PROVED**).
-/

open Finset
open scoped BigOperators
open scoped Classical

noncomputable section

open DigitSums.H1 DigitSums
namespace Intake.Q11190.TwoSidedUncond

open DigitSums.H1.Spec ArithmeticFunction

/-! ## 1. Concrete Definitions (Zero Free Parameters) -/

/-- Base-`b` digit sum `s_b(n)`. -/
def digitSum (b n : ℕ) : ℕ := (Nat.digits b n).sum

/-- Two-sided base-`b` digit sum: sum of `k_top` most-significant digits and `k_low`
least-significant digits. -/
def twoSidedDigitSum (b L k_top k_low n : ℕ) : ℕ :=
  digitSum b (n / b ^ (L - k_top)) + digitSum b (n % b ^ k_low)

/-- `Q₀`-roughness predicate: `q ≥ 1` and every prime factor of `q` strictly exceeds `Q₀`. -/
def isRough (Q₀ : ℝ) (q : ℕ) : Prop :=
  1 ≤ q ∧ ∀ p : ℕ, p.Prime → p ∣ q → Q₀ < (p : ℝ)

/-- Two-sided digit-sum BV sum over `Q₀`-rough moduli `q ≤ N^θ` coprime to `b`. -/
def twoSidedRoughBV (f : ℕ → ℂ) (N : ℕ) (θ Q₀ : ℝ) (b L k_top k_low : ℕ) (α : ℝ)
    (a y : ℕ → ℕ) [DecidablePred (isRough Q₀)] : ℝ :=
  ∑ q ∈ ((Icc 1 ⌊(N : ℝ) ^ θ⌋₊).filter (fun q => Nat.Coprime q b)).filter (isRough Q₀),
    ‖∑ n ∈ Icc 1 (y q),
        if n ≡ a q [MOD q] then
          f n * Spec.e (α * (twoSidedDigitSum b L k_top k_low n : ℝ))
        else 0‖

/-- Symmetric integer dyadic shell `{k ∈ ℤ : R < |k| ≤ 2R}`. -/
def dyadicShell (R : ℕ) : Finset ℤ :=
  (Icc (-(2 * (R : ℤ))) (2 * (R : ℤ))).filter (fun k => (R : ℤ) < |k|)

/-- Paper 1 v3.6b `thm:uncond-twosided` window `min(1 - 2θ, 1/3)`. -/
def tsWindow (θ : ℝ) : ℝ := min (1 - 2 * θ) (1 / 3)

/-! ## 2. Part 1: `lem:ts-shell` Smooth Dyadic-Shell `L²` / `L¹` Engine -/

/-- **Exact Cardinality of the Symmetric Dyadic Shell:**
`|(dyadicShell R)| = 2 * R` for all `R : ℕ`. -/
theorem dyadicShell_card (R : ℕ) : (dyadicShell R).card = 2 * R := by
  have hsplit : dyadicShell R =
      Icc ((R : ℤ) + 1) (2 * (R : ℤ)) ∪ Icc (-(2 * (R : ℤ))) (-((R : ℤ) + 1)) := by
    ext k
    simp only [dyadicShell, mem_filter, mem_Icc, mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases lt_or_ge k 0 with hk | hk
      · right
        rw [abs_of_neg hk] at h3
        omega
      · left
        rw [abs_of_nonneg hk] at h3
        omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨⟨by omega, h2⟩, ?_⟩
        rw [abs_of_nonneg (by omega)]; omega
      · refine ⟨⟨h1, by omega⟩, ?_⟩
        rw [abs_of_neg (by omega)]; omega
  have hdisj : Disjoint (Icc ((R : ℤ) + 1) (2 * (R : ℤ)))
      (Icc (-(2 * (R : ℤ))) (-((R : ℤ) + 1))) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [mem_Icc] at hk1 hk2
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Int.card_Icc, Int.card_Icc]
  have h1 : (2 * (R : ℤ) + 1 - ((R : ℤ) + 1)).toNat = R := by
    have : 2 * (R : ℤ) + 1 - ((R : ℤ) + 1) = (R : ℤ) := by ring
    rw [this]; exact Int.toNat_natCast R
  have h2 : (-((R : ℤ) + 1) + 1 - -(2 * (R : ℤ))).toNat = R := by
    have : -((R : ℤ) + 1) + 1 - -(2 * (R : ℤ)) = (R : ℤ) := by ring
    rw [this]; exact Int.toNat_natCast R
  rw [h1, h2]; ring

/-- **Trigonometric Core of `lem:ts-shell`:**
For every `R ≥ 1` and `k ∈ dyadicShell R`, `sin²(π k / (4 R)) ≥ 1/2`. -/
theorem ts_shell_sin_sq_ge_half {R : ℕ} (hR : 1 ≤ R) {k : ℤ} (hk : k ∈ dyadicShell R) :
    (1 / 2 : ℝ) ≤ (Real.sin (Real.pi * (k : ℝ) / (4 * (R : ℝ)))) ^ 2 := by
  simp only [dyadicShell, mem_filter, mem_Icc] at hk
  obtain ⟨⟨hlo, hhi⟩, hgt⟩ := hk
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have habs_lo : (R : ℝ) < |(k : ℝ)| := by exact_mod_cast hgt
  have habs_hi : |(k : ℝ)| ≤ 2 * (R : ℝ) := by
    have : |k| ≤ 2 * (R : ℤ) := abs_le.mpr ⟨hlo, hhi⟩
    exact_mod_cast this
  set θ : ℝ := Real.pi * |(k : ℝ)| / (4 * (R : ℝ))
  have hsin_eq : (Real.sin (Real.pi * (k : ℝ) / (4 * (R : ℝ)))) ^ 2 = (Real.sin θ) ^ 2 := by
    rcases le_or_gt 0 (k : ℝ) with hk0 | hk0
    · simp only [θ, abs_of_nonneg hk0]
    · simp only [θ, abs_of_neg hk0]
      have harg : Real.pi * -(k : ℝ) / (4 * (R : ℝ)) = -(Real.pi * (k : ℝ) / (4 * (R : ℝ))) := by ring
      rw [harg, Real.sin_neg, neg_sq]
  rw [hsin_eq]
  have hθ_lo : Real.pi / 4 ≤ θ := by
    simp only [θ]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity)]
    nlinarith [Real.pi_pos]
  have hθ_hi : θ ≤ Real.pi / 2 := by
    simp only [θ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hsin_ge : Real.sin (Real.pi / 4) ≤ Real.sin θ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ_hi hθ_lo
  have hsin_pi4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hnn : 0 ≤ Real.sin (Real.pi / 4) := by rw [hsin_pi4]; positivity
  have hsq : (Real.sin (Real.pi / 4)) ^ 2 ≤ (Real.sin θ) ^ 2 :=
    pow_le_pow_left₀ hnn hsin_ge 2
  rw [hsin_pi4] at hsq
  have hhalf : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  linarith

/-- **Sum-Level Trigonometric Inequality of `lem:ts-shell`:**
For any nonnegative weights `a : ℤ → ℝ` and `R ≥ 1`,
`2 * ∑_{R < |k| ≤ 2R} a_k ≤ 4 * ∑_{R < |k| ≤ 2R} a_k sin²(π k / (4 R))`. -/
theorem ts_shell_sin_sq_lower_bound {R : ℕ} (hR : 1 ≤ R) (a : ℤ → ℝ)
    (ha : ∀ k ∈ dyadicShell R, 0 ≤ a k) :
    2 * ∑ k ∈ dyadicShell R, a k ≤
      4 * ∑ k ∈ dyadicShell R, a k * (Real.sin (Real.pi * (k : ℝ) / (4 * (R : ℝ)))) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun k hk => ?_)
  have h1 := ts_shell_sin_sq_ge_half hR hk
  have h2 := ha k hk
  nlinarith

/-- **Sharp Dyadic-Shell `L² → L¹` Bound (`lem:ts-shell` eq. `(eq:ts-shell-l2)`):**
For any `R ≥ 1`, `J ≥ 0`, and `c : ℤ → ℂ`,
if `∑_{R < |k| ≤ 2R} ‖c k‖² ≤ J / (2 R)`, then `∑_{R < |k| ≤ 2R} ‖c k‖ ≤ √J`. -/
theorem ts_shell_l2_to_l1 {R : ℕ} (hR : 1 ≤ R) {J : ℝ} (_hJ : 0 ≤ J) (c : ℤ → ℂ)
    (hl2 : ∑ k ∈ dyadicShell R, ‖c k‖ ^ 2 ≤ J / (2 * (R : ℝ))) :
    ∑ k ∈ dyadicShell R, ‖c k‖ ≤ Real.sqrt J := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (dyadicShell R) (fun _ => (1 : ℝ)) (fun k => ‖c k‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [dyadicShell_card R] at hcs
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hsq : (∑ k ∈ dyadicShell R, ‖c k‖) ^ 2 ≤ J := by
    calc (∑ k ∈ dyadicShell R, ‖c k‖) ^ 2
        ≤ ((2 * R : ℕ) : ℝ) * ∑ k ∈ dyadicShell R, ‖c k‖ ^ 2 := hcs
      _ ≤ ((2 * R : ℕ) : ℝ) * (J / (2 * (R : ℝ))) :=
          mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = J := by push_cast; field_simp [ne_of_gt hR_pos]
  have hnn : 0 ≤ ∑ k ∈ dyadicShell R, ‖c k‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  exact Real.le_sqrt_of_sq_le hsq

/-! ## 3. Part 2: `τ`-Inside Hölder `(2, 4, 4)` & Hybrid Split at `R₁ = Q*³ / s` -/

/-- **Exact 3-Factor Hölder `(2, 4, 4)` Inequality on Finite Sets (`app:twosided` Step 2 Case 2):**
For any finite set `S` and `a, b, c : ι → ℝ`,
`∑ i ∈ S, |a i * b i * c i| ≤ (∑ (a i)²)^(1/2) * (∑ (b i)⁴)^(1/4) * (∑ (c i)⁴)^(1/4)`. -/
theorem holder_2_4_4_finset {ι : Type*} (S : Finset ι) (a b c : ι → ℝ) :
    ∑ i ∈ S, |a i * b i * c i| ≤
      (∑ i ∈ S, (a i) ^ 2) ^ (1 / 2 : ℝ) *
      (∑ i ∈ S, (b i) ^ 4) ^ (1 / 4 : ℝ) *
      (∑ i ∈ S, (c i) ^ 4) ^ (1 / 4 : ℝ) := by
  have hA : 0 ≤ ∑ i ∈ S, (a i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : 0 ≤ ∑ i ∈ S, (b i) ^ 4 := Finset.sum_nonneg (fun _ _ => by positivity)
  have hC : 0 ≤ ∑ i ∈ S, (c i) ^ 4 := Finset.sum_nonneg (fun _ _ => by positivity)
  have hLHS_nn : 0 ≤ ∑ i ∈ S, |a i * b i * c i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => |a i|) (fun i => |b i * c i|)
  have h1 : (∑ i ∈ S, |a i * b i * c i|) ^ 2 ≤
      (∑ i ∈ S, (a i) ^ 2) * (∑ i ∈ S, (b i) ^ 2 * (c i) ^ 2) := by
    have heq1 : ∑ i ∈ S, |a i| * |b i * c i| = ∑ i ∈ S, |a i * b i * c i| := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← abs_mul, mul_assoc]
    have heq2 : ∑ i ∈ S, |a i| ^ 2 = ∑ i ∈ S, (a i) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => sq_abs (a i))
    have heq3 : ∑ i ∈ S, |b i * c i| ^ 2 = ∑ i ∈ S, (b i) ^ 2 * (c i) ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sq_abs, mul_pow]
    rwa [heq1, heq2, heq3] at hcs1
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => (b i) ^ 2) (fun i => (c i) ^ 2)
  have h2 : (∑ i ∈ S, (b i) ^ 2 * (c i) ^ 2) ^ 2 ≤
      (∑ i ∈ S, (b i) ^ 4) * (∑ i ∈ S, (c i) ^ 4) := by
    have heqB : ∑ i ∈ S, ((b i) ^ 2) ^ 2 = ∑ i ∈ S, (b i) ^ 4 :=
      Finset.sum_congr rfl (fun i _ => by ring)
    have heqC : ∑ i ∈ S, ((c i) ^ 2) ^ 2 = ∑ i ∈ S, (c i) ^ 4 :=
      Finset.sum_congr rfl (fun i _ => by ring)
    rwa [heqB, heqC] at hcs2
  have h4 : (∑ i ∈ S, |a i * b i * c i|) ^ 4 ≤
      (∑ i ∈ S, (a i) ^ 2) ^ 2 * ((∑ i ∈ S, (b i) ^ 4) * (∑ i ∈ S, (c i) ^ 4)) := by
    have hsq1 : ((∑ i ∈ S, |a i * b i * c i|) ^ 2) ^ 2 ≤
        ((∑ i ∈ S, (a i) ^ 2) * (∑ i ∈ S, (b i) ^ 2 * (c i) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    calc (∑ i ∈ S, |a i * b i * c i|) ^ 4
        = ((∑ i ∈ S, |a i * b i * c i|) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ i ∈ S, (a i) ^ 2) * (∑ i ∈ S, (b i) ^ 2 * (c i) ^ 2)) ^ 2 := hsq1
      _ = (∑ i ∈ S, (a i) ^ 2) ^ 2 * (∑ i ∈ S, (b i) ^ 2 * (c i) ^ 2) ^ 2 := by ring
      _ ≤ (∑ i ∈ S, (a i) ^ 2) ^ 2 * ((∑ i ∈ S, (b i) ^ 4) * (∑ i ∈ S, (c i) ^ 4)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hRHS_4 :
      ((∑ i ∈ S, (a i) ^ 2) ^ (1 / 2 : ℝ) *
       (∑ i ∈ S, (b i) ^ 4) ^ (1 / 4 : ℝ) *
       (∑ i ∈ S, (c i) ^ 4) ^ (1 / 4 : ℝ)) ^ 4 =
      (∑ i ∈ S, (a i) ^ 2) ^ 2 * ((∑ i ∈ S, (b i) ^ 4) * (∑ i ∈ S, (c i) ^ 4)) := by
    rw [mul_pow, mul_pow]
    have ha4 : ((∑ i ∈ S, (a i) ^ 2) ^ (1 / 2 : ℝ)) ^ (4 : ℕ) = (∑ i ∈ S, (a i) ^ 2) ^ 2 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hA]
      norm_num
    have hb4 : ((∑ i ∈ S, (b i) ^ 4) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = ∑ i ∈ S, (b i) ^ 4 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hB]
      norm_num
    have hc4 : ((∑ i ∈ S, (c i) ^ 4) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = ∑ i ∈ S, (c i) ^ 4 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hC]
      norm_num
    rw [ha4, hb4, hc4]; ring
  rw [← hRHS_4] at h4
  have hRHS_nn : 0 ≤ (∑ i ∈ S, (a i) ^ 2) ^ (1 / 2 : ℝ) *
      (∑ i ∈ S, (b i) ^ 4) ^ (1 / 4 : ℝ) * (∑ i ∈ S, (c i) ^ 4) ^ (1 / 4 : ℝ) := by positivity
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hRHS_nn h4

/-- **Exact Case 2 (`R > R₁ = Q*³ / s`) Product Simplification (`app:twosided` eq. `(eq:ts-case2)`):**
Multiplying the three Hölder `(2, 4, 4)` factors and substituting `R > Q*³ / s` yields
`Q* (J s)^(1/2) + Q*^(-1/4) (J s)^(1/2) U`. -/
theorem ts_case2_product_bound {Qstar J s U R : ℝ}
    (hQ : 0 < Qstar) (hJ : 0 < J) (hs : 0 < s) (hU : 0 < U) (hR : 0 < R)
    (hsplit : Qstar ^ 3 / s < R) :
    (Qstar ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ))) *
    (Qstar ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ) + Qstar ^ (-(1 / 4 : ℝ)) * U) *
    (Qstar ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ)) ≤
      Qstar * (J * s) ^ (1 / 2 : ℝ) + Qstar ^ (-(1 / 4 : ℝ)) * (J * s) ^ (1 / 2 : ℝ) * U := by
  have hJS : (J * s) ^ (1 / 2 : ℝ) = J ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) :=
    Real.mul_rpow (le_of_lt hJ) (le_of_lt hs)
  have hterm1 :
      (Qstar ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ))) *
      (Qstar ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ)) *
      (Qstar ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ)) =
      Qstar * (J * s) ^ (1 / 2 : ℝ) := by
    rw [hJS]
    have hq1 : Qstar ^ (1 / 2 : ℝ) * Qstar ^ (1 / 4 : ℝ) * Qstar ^ (1 / 4 : ℝ) = Qstar := by
      rw [← Real.rpow_add hQ, ← Real.rpow_add hQ]; norm_num
    have hs1 : s ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) = s ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hs]; norm_num
    have hr1 : R ^ (-(1 / 2 : ℝ)) * R ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hR, ← Real.rpow_add hR]; norm_num
    calc (Qstar ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ))) *
         (Qstar ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ)) *
         (Qstar ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ))
        = (Qstar ^ (1 / 2 : ℝ) * Qstar ^ (1 / 4 : ℝ) * Qstar ^ (1 / 4 : ℝ)) *
          (J ^ (1 / 2 : ℝ) * (s ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ))) *
          (R ^ (-(1 / 2 : ℝ)) * R ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ)) := by ring
      _ = Qstar * (J ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) * 1 := by rw [hq1, hs1, hr1]
      _ = Qstar * (J ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) := mul_one _
  have hterm2_eq :
      (Qstar ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ))) *
      (Qstar ^ (-(1 / 4 : ℝ)) * U) *
      (Qstar ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ)) =
      Qstar ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) * s ^ (1 / 4 : ℝ) * U * R ^ (-(1 / 4 : ℝ)) := by
    have hq2 : Qstar ^ (-(1 / 4 : ℝ)) * Qstar ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hQ]; norm_num
    have hr2 : R ^ (-(1 / 2 : ℝ)) * R ^ (1 / 4 : ℝ) = R ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hR]; norm_num
    calc (Qstar ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ))) *
         (Qstar ^ (-(1 / 4 : ℝ)) * U) *
         (Qstar ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ))
        = Qstar ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) * s ^ (1 / 4 : ℝ) * U *
          (Qstar ^ (-(1 / 4 : ℝ)) * Qstar ^ (1 / 4 : ℝ)) *
          (R ^ (-(1 / 2 : ℝ)) * R ^ (1 / 4 : ℝ)) := by ring
      _ = Qstar ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) * s ^ (1 / 4 : ℝ) * U * 1 * R ^ (-(1 / 4 : ℝ)) := by
          rw [hq2, hr2]
      _ = Qstar ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) * s ^ (1 / 4 : ℝ) * U * R ^ (-(1 / 4 : ℝ)) := by ring
  have hR_bound : R ^ (-(1 / 4 : ℝ)) ≤ Qstar ^ (-(3 / 4 : ℝ)) * s ^ (1 / 4 : ℝ) := by
    have h1 : (Qstar ^ 3 / s) ^ (1 / 4 : ℝ) ≤ R ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (le_of_lt hsplit) (by norm_num)
    have h2 : (Qstar ^ 3 / s) ^ (1 / 4 : ℝ) = Qstar ^ (3 / 4 : ℝ) / s ^ (1 / 4 : ℝ) := by
      rw [Real.div_rpow (by positivity) (le_of_lt hs),
        ← Real.rpow_natCast Qstar 3, ← Real.rpow_mul (le_of_lt hQ)]
      norm_num
    rw [h2] at h1
    rw [Real.rpow_neg (le_of_lt hR), Real.rpow_neg (le_of_lt hQ), inv_mul_eq_div, inv_eq_one_div]
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hR _) (Real.rpow_pos_of_pos hQ _)]
    have h3 := (div_le_iff₀ (Real.rpow_pos_of_pos hs _)).mp h1
    linarith
  have hterm2_le :
      Qstar ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) * s ^ (1 / 4 : ℝ) * U * R ^ (-(1 / 4 : ℝ)) ≤
      Qstar ^ (-(1 / 4 : ℝ)) * (J * s) ^ (1 / 2 : ℝ) * U := by
    have hmul := mul_le_mul_of_nonneg_left hR_bound
      (by positivity : 0 ≤ Qstar ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) * s ^ (1 / 4 : ℝ) * U)
    have hrhs_eq :
        Qstar ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) * s ^ (1 / 4 : ℝ) * U *
          (Qstar ^ (-(3 / 4 : ℝ)) * s ^ (1 / 4 : ℝ)) =
        Qstar ^ (-(1 / 4 : ℝ)) * (J * s) ^ (1 / 2 : ℝ) * U := by
      rw [hJS]
      have hq3 : Qstar ^ (1 / 2 : ℝ) * Qstar ^ (-(3 / 4 : ℝ)) = Qstar ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hQ]; norm_num
      have hs3 : s ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) = s ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hs]; norm_num
      calc Qstar ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) * s ^ (1 / 4 : ℝ) * U *
             (Qstar ^ (-(3 / 4 : ℝ)) * s ^ (1 / 4 : ℝ))
          = (Qstar ^ (1 / 2 : ℝ) * Qstar ^ (-(3 / 4 : ℝ))) *
            (J ^ (1 / 2 : ℝ) * (s ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ))) * U := by ring
        _ = Qstar ^ (-(1 / 4 : ℝ)) * (J ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) * U := by rw [hq3, hs3]
    linarith
  have hexpand :
      (Qstar ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ))) *
      (Qstar ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ) + Qstar ^ (-(1 / 4 : ℝ)) * U) *
      (Qstar ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ)) =
      (Qstar ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ))) *
      (Qstar ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ)) *
      (Qstar ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ)) +
      (Qstar ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ))) *
      (Qstar ^ (-(1 / 4 : ℝ)) * U) *
      (Qstar ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ)) := by ring
  rw [hexpand, hterm1, hterm2_eq]
  linarith

/-! ## 4. Part 3: Rough-Moduli `ω(q)` Bound, Prime Inclusion, and Assembly Closure -/

/-- **Step 0 Prime-Factor Count Bound (`app:twosided`):**
If `N ≥ 2`, `0 < η`, `0 < θ`, `(q : ℝ) ≤ N^θ`, and `isRough (N^η) q`, then
`ω(q) = q.primeFactors.card < θ / η`. -/
theorem ts_rough_omega_bound {N q : ℕ} (hN : 2 ≤ N) {θ η : ℝ}
    (hθ : 0 < θ) (hη : 0 < η) (hq_le : (q : ℝ) ≤ (N : ℝ) ^ θ)
    (hrough : isRough ((N : ℝ) ^ η) q) :
    (q.primeFactors.card : ℝ) < θ / η := by
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  by_cases hemp : q.primeFactors = ∅
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  · have hne : q.primeFactors.Nonempty := Finset.ne_empty_iff_nonempty.mp hemp
    have hprod_lt : ((N : ℝ) ^ η) ^ q.primeFactors.card <
        ∏ p ∈ q.primeFactors, (p : ℝ) := by
      have hconst : ((N : ℝ) ^ η) ^ q.primeFactors.card =
          ∏ _p ∈ q.primeFactors, (N : ℝ) ^ η := by
        rw [Finset.prod_const]
      rw [hconst]
      obtain ⟨p₀, hp₀⟩ := hne
      rw [← Finset.mul_prod_erase _ _ hp₀, ← Finset.mul_prod_erase _ _ hp₀]
      have hp₀_lt : (N : ℝ) ^ η < (p₀ : ℝ) :=
        hrough.2 p₀ (Nat.mem_primeFactors.mp hp₀).1 (Nat.mem_primeFactors.mp hp₀).2.1
      have hrest_le : ∏ _p ∈ q.primeFactors.erase p₀, (N : ℝ) ^ η ≤
          ∏ p ∈ q.primeFactors.erase p₀, (p : ℝ) := by
        have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, (N : ℝ) ^ η ≤ (p : ℝ)) →
            ∏ _p ∈ S, (N : ℝ) ^ η ≤ ∏ p ∈ S, (p : ℝ) := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro hS
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have ha_le : (N : ℝ) ^ η ≤ (a : ℝ) := hS a (Finset.mem_insert_self a s)
            have hs_le := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
            have h1 : 0 ≤ (N : ℝ) ^ η := le_of_lt (Real.rpow_pos_of_pos hN_pos η)
            have h2 : 0 ≤ ∏ _p ∈ s, (N : ℝ) ^ η :=
              Finset.prod_nonneg (fun _ _ => h1)
            exact mul_le_mul ha_le hs_le h2 (le_trans h1 ha_le)
        exact hgen _ (fun p hp => by
          have hp' := Finset.mem_of_mem_erase hp
          exact le_of_lt (hrough.2 p (Nat.mem_primeFactors.mp hp').1 (Nat.mem_primeFactors.mp hp').2.1))
      have hrest_pos : 0 < ∏ _p ∈ q.primeFactors.erase p₀, (N : ℝ) ^ η :=
        Finset.prod_pos (fun _ _ => Real.rpow_pos_of_pos hN_pos η)
      have hp₀_pos : 0 < (p₀ : ℝ) := lt_trans (Real.rpow_pos_of_pos hN_pos η) hp₀_lt
      nlinarith
    have hprod_le_q : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ (q : ℝ) := by
      have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hrough.1
      have hdvd : (∏ p ∈ q.primeFactors, p) ∣ q := Nat.prod_primeFactors_dvd q
      have hle : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd hq_pos hdvd
      rw [← Nat.cast_prod]
      exact_mod_cast hle
    have hpow_lt : (N : ℝ) ^ (η * (q.primeFactors.card : ℝ)) < (N : ℝ) ^ θ := by
      have hlhs : ((N : ℝ) ^ η) ^ q.primeFactors.card =
          (N : ℝ) ^ (η * (q.primeFactors.card : ℝ)) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ η) q.primeFactors.card,
          ← Real.rpow_mul (le_of_lt hN_pos)]
      linarith
    have hexp_lt : η * (q.primeFactors.card : ℝ) < θ :=
      (Real.rpow_lt_rpow_left_iff hN_gt1).mp hpow_lt
    exact (lt_div_iff₀ hη).mpr (by linarith)

/-- **Prime-Moduli Inclusion (`thm:uncond-twosided`):**
Every prime modulus `p ≥ N^θ` belongs to `isRough (N^(κ/2 + η))` whenever `κ/2 + η < θ`. -/
theorem ts_prime_moduli_in_Q {N p : ℕ} (hN : 2 ≤ N) (hp : p.Prime)
    {θ κ η : ℝ} (hgap : κ / 2 + η < θ) (hp_ge : (N : ℝ) ^ θ ≤ (p : ℝ)) :
    isRough ((N : ℝ) ^ (κ / 2 + η)) p := by
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  refine ⟨hp.one_le, ?_⟩
  intro r hr hrd
  have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrd
  subst hrp
  have hlt : (N : ℝ) ^ (κ / 2 + η) < (N : ℝ) ^ θ :=
    (Real.rpow_lt_rpow_left_iff hN_gt1).mpr hgap
  linarith

/-- **Exact Assembly Exponent Closure (`app:twosided` Steps 1–3):**
For every `θ ∈ (0, 1/2)` and `0 ≤ κ < min(1 - 2θ, 1/3)`, choosing `η, ε > 0` sufficiently
small closes every Type I and Type II exponent simultaneously, and on `[1/3, 1/2)` the
window equals `1 - 2θ` identically. -/
theorem ts_assembly_exponents_close {θ κ : ℝ} (hθ1 : 0 < θ) (_hθ2 : θ < 1 / 2)
    (_hκ0 : 0 ≤ κ) (hκ : κ < tsWindow θ) :
    (∃ η ε : ℝ, 0 < η ∧ 0 < ε ∧
      1 / 2 + θ + κ / 2 + ε < 1 ∧
      1 / 2 + 3 * κ / 2 + 2 * η + ε < 1 ∧
      θ + κ / 2 < 1 / 2 ∧
      θ + κ < 1) ∧
    (1 / 3 ≤ θ → tsWindow θ = 1 - 2 * θ) := by
  unfold tsWindow at hκ ⊢
  have h1 : κ < 1 - 2 * θ := lt_of_lt_of_le hκ (min_le_left _ _)
  have h2 : κ < 1 / 3 := lt_of_lt_of_le hκ (min_le_right _ _)
  refine ⟨?_, fun hθ3 => min_eq_left (by linarith)⟩
  set δ := min (1 / 2 - θ - κ / 2) (1 / 2 - 3 * κ / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ / 6, δ / 6, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · have : δ ≤ 1 / 2 - θ - κ / 2 := min_le_left _ _
    linarith
  · have : δ ≤ 1 / 2 - 3 * κ / 2 := min_le_right _ _
    linarith
  · linarith
  · linarith

/-! ## 5. Step 0 Number-Theoretic Core (Squarefree Base-Radical Split & Möbius Coprime Convolution) -/

lemma split_rad_coprime (r : ℕ) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ a m : ℕ, n = a * m ∧
        (∀ p : ℕ, p.Prime → p ∣ a → p ∣ r) ∧
        Nat.Coprime m r := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1
    by_cases hcop : Nat.Coprime n r
    · refine ⟨1, n, (one_mul n).symm, ?_, hcop⟩
      intro p hp hd
      exact absurd (Nat.le_of_dvd (by omega) hd) (not_le.mpr hp.one_lt)
    · have hg1 : 1 < Nat.gcd n r := by
        have hpos : 0 < Nat.gcd n r := Nat.gcd_pos_of_pos_left r (by omega)
        have hne1 : Nat.gcd n r ≠ 1 := hcop
        omega
      let p := Nat.minFac (Nat.gcd n r)
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpg : p ∣ Nat.gcd n r := Nat.minFac_dvd _
      have hpn : p ∣ n := hpg.trans (Nat.gcd_dvd_left n r)
      have hpr : p ∣ r := hpg.trans (Nat.gcd_dvd_right n r)
      obtain ⟨k, hk⟩ := hpn
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this; simp at hk; omega
      have hklt : k < n := by have hp2 : 2 ≤ p := hp.two_le; nlinarith
      obtain ⟨a₀, m, hkm, hrad, hcop'⟩ := ih k hklt hk1
      refine ⟨p * a₀, m, ?_, ?_, hcop'⟩
      · rw [hk, hkm, mul_assoc]
      · intro q hq hqd
        rcases hq.dvd_mul.mp hqd with hqp | hqa
        · have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
          rwa [heq]
        · exact hrad q hq hqa

/-- **Step 0 Squarefree Base-Radical Split (`app:twosided`):** -/
theorem squarefree_base_rad_split {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    ∃ g m₀ : ℕ, n = g * m₀ ∧
      (∀ p : ℕ, p.Prime → p ∣ g → p ∣ b) ∧
      Nat.Coprime m₀ b ∧
      moebius n = moebius g * moebius m₀ ∧
      (Squarefree n → g ∣ Spec.rad b) := by
  obtain ⟨g, m₀, hgm, hrad, hcop⟩ := split_rad_coprime b n hn
  have hcop_gm : Nat.Coprime g m₀ := by
    apply Nat.coprime_of_dvd
    intro p hp hpg hpm
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm (hrad p hp hpg))
  refine ⟨g, m₀, hgm, hrad, hcop, ?_, ?_⟩
  · rw [hgm]; exact isMultiplicative_moebius.map_mul_of_coprime hcop_gm
  · intro hsq
    have hsq_g : Squarefree g := hsq.squarefree_of_dvd (hgm ▸ dvd_mul_right g m₀)
    have hb_ne0 : b ≠ 0 := by omega
    have hrad_eq : g.primeFactors.prod id = g := Nat.prod_primeFactors_of_squarefree hsq_g
    rw [← hrad_eq]
    unfold Spec.rad
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, hrad p hp.1 hp.2.1, hb_ne0⟩

/-- **Step 0 Exact Rough-Modulus Möbius Coprime Convolution Identity (`app:twosided`):** -/
theorem mu_coprime_indicator_conv {n r : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors.filter (fun d => ∀ p : ℕ, p.Prime → p ∣ d → p ∣ r), moebius (n / d) =
      if Nat.Coprime n r then moebius n else 0 := by
  obtain ⟨a, m, ham, hrad, hcop_mr⟩ := split_rad_coprime r n hn
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0; simp at ham; omega
  have hcop_am : Nat.Coprime a m := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpm
    exact hp.not_dvd_one (hcop_mr.gcd_eq_one ▸ Nat.dvd_gcd hpm (hrad p hp hpa))
  have hfilt_eq : n.divisors.filter (fun d => ∀ p : ℕ, p.Prime → p ∣ d → p ∣ r) = a.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdn, _⟩, hdr⟩
      refine ⟨?_, ne_of_gt ha_pos⟩
      have hcop_dm : Nat.Coprime d m := by
        apply Nat.coprime_of_dvd
        intro p hp hpd hpm
        exact hp.not_dvd_one (hcop_mr.gcd_eq_one ▸ Nat.dvd_gcd hpm (hdr p hp hpd))
      rw [ham] at hdn
      exact hcop_dm.dvd_of_dvd_mul_right hdn
    · rintro ⟨hda, _⟩
      refine ⟨⟨hda.trans (ham ▸ dvd_mul_right a m), by omega⟩, ?_⟩
      intro p hp hpd
      exact hrad p hp (hpd.trans hda)
  rw [hfilt_eq]
  have hterm : ∀ d ∈ a.divisors, moebius (n / d) = moebius (a / d) * moebius m := by
    intro d hd
    have hda : d ∣ a := (Nat.mem_divisors.mp hd).1
    have hdiv : n / d = (a / d) * m := by rw [ham, Nat.mul_div_right_comm hda]
    have hcop_ad_m : Nat.Coprime (a / d) m :=
      hcop_am.coprime_dvd_left (Nat.div_dvd_of_dvd hda)
    rw [hdiv]
    exact isMultiplicative_moebius.map_mul_of_coprime hcop_ad_m
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hsum_mu : ∑ d ∈ a.divisors, moebius (a / d) = if a = 1 then 1 else 0 := by
    have hzeta : (moebius * (↑(zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)) a =
        (1 : ArithmeticFunction ℤ) a := by
      rw [ArithmeticFunction.moebius_mul_coe_zeta]
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at hzeta
    rw [Nat.sum_divisorsAntidiagonal' (fun d e => moebius d * ((if e = 0 then (0 : ℕ) else 1 : ℕ) : ℤ))] at hzeta
    have hsimp : ∑ d ∈ a.divisors, moebius (a / d) * ((if d = 0 then (0 : ℕ) else 1 : ℕ) : ℤ) =
        ∑ d ∈ a.divisors, moebius (a / d) := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hd_ne : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 ha_pos)
      simp [hd_ne]
    rw [← hsimp]; exact hzeta
  rw [hsum_mu]
  have hcop_iff : Nat.Coprime n r ↔ a = 1 := by
    constructor
    · intro hcnr
      by_contra ha1
      have ha_gt1 : 1 < a := by omega
      let p := Nat.minFac a
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpa : p ∣ a := Nat.minFac_dvd a
      have hpn : p ∣ n := hpa.trans (ham ▸ dvd_mul_right a m)
      have hpr : p ∣ r := hrad p hp hpa
      exact hp.not_dvd_one (hcnr.gcd_eq_one ▸ Nat.dvd_gcd hpn hpr)
    · intro ha1; rw [ham, ha1, one_mul]; exact hcop_mr
  by_cases hcnr : Nat.Coprime n r
  · have ha1 : a = 1 := hcop_iff.mp hcnr
    simp only [ha1, ↓reduceIte, one_mul]
    rw [ham, ha1, one_mul]; simp [hcop_mr]
  · have ha1 : a ≠ 1 := fun h => hcnr (hcop_iff.mpr h)
    simp only [hcnr, ha1, ↓reduceIte, zero_mul]

/-! ## 6. Target Headline Statement (Concrete, Zero Circular Hypotheses — Status: OPEN) -/

/-- Exact concrete statement of **`thm:uncond-twosided`** (Paper 1 v3.6b).
Status: **OPEN** (zero circular hypotheses; `dyadicShell_card`, `ts_shell_sin_sq_lower_bound`,
`ts_shell_l2_to_l1`, `holder_2_4_4_finset`, `ts_case2_product_bound`, `ts_rough_omega_bound`,
`ts_prime_moduli_in_Q`, `ts_assembly_exponents_close`, `squarefree_base_rad_split`, and
`mu_coprime_indicator_conv` are proved above; remaining internal step is wiring Vaughan's
identity, the fixed-twist hybrid large sieve `lem:fixed-twist-ls`, and Perron contour shift
into `twoSidedRoughBV`). -/
def thm_uncond_twosided_statement : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (θ κ_top κ_low α η : ℝ),
    0 < θ → θ < 1 / 2 → 0 ≤ κ_top → 0 ≤ κ_low →
    κ_top + κ_low < tsWindow θ → 0 < η →
    0 < dnint ((b - 1 : ℝ) * α) →
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ,
      ∀ (N : ℕ), 2 ≤ N →
      ∀ (L k_top_n k_low_n : ℕ),
        (k_top_n : ℝ) ≤ κ_top * (Real.log N / Real.log b) →
        (k_low_n : ℝ) ≤ κ_low * (Real.log N / Real.log b) →
      ∀ [DecidablePred (isRough ((N : ℝ) ^ ((κ_top + κ_low) / 2 + η)))],
      ∀ f ∈ ({vonMangoldtC, moebiusC, primeInd} : Set (ℕ → ℂ)),
      ∀ (a y : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → (∀ q, y q ≤ N) →
        twoSidedRoughBV f N θ ((N : ℝ) ^ ((κ_top + κ_low) / 2 + η)) b L k_top_n k_low_n α a y
          ≤ K * (N : ℝ) ^ (1 - c)

/-! ## 7. Non-Vacuity Check -/

/-- Explicit non-vacuity check: `|(dyadicShell 5)| = 10`, `tsWindow (2/5) = 1/5`,
and `11` is `7`-rough. -/
theorem v36b_twoSided_nonvacuity :
    (dyadicShell 5).card = 10 ∧
    tsWindow (2 / 5) = 1 / 5 ∧
    isRough 7 11 := by
  refine ⟨dyadicShell_card 5, ?_, ?_⟩
  · unfold tsWindow; norm_num
  · refine ⟨by omega, ?_⟩
    intro p hp hd
    have hp11 : p = 11 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp hd
    subst hp11; norm_num

end Intake.Q11190.TwoSidedUncond
