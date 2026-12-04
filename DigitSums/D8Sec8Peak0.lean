import DigitSums.D5SmallFreq
import DigitSums.D8CorZ

/-!
# D8 Section 8: Proposition `prop:f26v2-peak0` (Explicit `L₁(K₂)` in `prop:f22-peak0`)

Formalizes **Proposition `prop:f26v2-peak0`** (`notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
lines 4077–4099) **exactly as printed**, with no existential `L₀`:

For every `L ≥ ⌈exp(2.85 × 10¹⁴)⌉` at `K₂ = 5 · 10⁵`, and for every `L ≥ ⌈exp(2.15 × 10¹⁴)⌉` at
`K₂ = 2¹⁷ √11`, and every `n ∈ [2^{L-1}, 2^L)`, with `η = K₂ √(ln L / L)`:
`Re ∫_{-η}^{η} S_n(α) dα ≥ 0.12 n / √L`.

## Published inputs (named Props, quoting sources verbatim)
- `D5SmallFreq.P2C 10`: Vinogradov's estimate in Vaughan's form with explicit constant `C₂ = 10`
  (H. Davenport, *Multiplicative Number Theory*, Ch. 25; explicit constant `prop:f26v2-vino`).
- `RosserSchoenfeldPsiLower`: J. B. Rosser and L. Schoenfeld, *Approximate formulas for some
  functions of prime numbers*, Illinois J. Math. 6 (1962), 64–94, Theorem 9/12:
  `ψ(x) ≥ 0.9 x` for all `x ≥ 10⁴`.
- `PublishedInputs.RosserSchoenfeldThm12`: Rosser–Schoenfeld (1962), Theorem 12:
  `ψ(x) < 1.03883 x` for all `x > 0`.
-/

namespace DigitSums.D8Sec8Peak0

open Real Filter
open DigitSums.D5SmallFreq

/-- **Published input (Rosser–Schoenfeld 1962, Theorem 9/12)**:
J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*,
Illinois J. Math. 6 (1962), 64–94: `ψ(x) ≥ 0.9 x` for all `x ≥ 10⁴`. -/
def RosserSchoenfeldPsiLower : Prop :=
  ∀ x : ℝ, 10000 ≤ x → 0.9 * x ≤ Chebyshev.psi x

/-- Elementary lower bound `(x / n)^n ≤ exp x` for `x ≥ 0` and `n ≥ 1`. -/
private lemma div_pow_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 1 ≤ n) :
    (x / (n : ℝ)) ^ n ≤ Real.exp x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : x / (n : ℝ) ≤ Real.exp (x / (n : ℝ)) := by
    linarith [Real.add_one_le_exp (x / (n : ℝ))]
  have h2 : (x / (n : ℝ)) ^ n ≤ (Real.exp (x / (n : ℝ))) ^ n :=
    pow_le_pow_left₀ (by positivity) h1 n
  rw [← Real.exp_natCast_mul] at h2
  have h3 : (n : ℝ) * (x / (n : ℝ)) = x := mul_div_cancel₀ x (ne_of_gt hn0)
  rwa [h3] at h2

/-- Tight lower bound on `μ = ⌈(log₂ L)³⌉`: `(μ / 8) * ln 2 ≥ 0.26015 * (ln L)³`. -/
private lemma mu_div8_mul_log2_ge {L : ℕ} (ht : 1 ≤ Real.log L) :
    0.26015 * Real.log L ^ 3 ≤ ((D5TheoremG.mu L : ℝ) / 8) * Real.log 2 := by
  set t := Real.log L
  have hl2_lt : Real.log 2 < 0.69315 := by linarith [Real.log_two_lt_d9]
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht0 : 0 ≤ t := by linarith
  have hμ_ge : (t / Real.log 2) ^ 3 ≤ (D5TheoremG.mu L : ℝ) := by
    unfold D5TheoremG.mu; exact Nat.le_ceil _
  have h1 : (t / Real.log 2) ^ 3 / 8 * Real.log 2 ≤ ((D5TheoremG.mu L : ℝ) / 8) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hl2_pos.le
  have h2 : (t / Real.log 2) ^ 3 / 8 * Real.log 2 = t ^ 3 / (8 * Real.log 2 ^ 2) := by
    field_simp [ne_of_gt hl2_pos]
  rw [h2] at h1
  have h3 : 0.26015 * t ^ 3 ≤ t ^ 3 / (8 * Real.log 2 ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : 8 * Real.log 2 ^ 2 < 8 * (0.69315 : ℝ) ^ 2 := by nlinarith
    have hnum : (0.26015 : ℝ) * (8 * (0.69315 : ℝ) ^ 2) < 1 := by norm_num
    have hprod : 0.26015 * (8 * Real.log 2 ^ 2) < 1 := by linarith
    have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg ht0 3
    nlinarith
  linarith

private lemma four_pi_sq_exp_sq_lt : 4 * π ^ 2 * Real.exp 1 ^ 2 < 291.72 := by
  have hpi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi0 : (0 : ℝ) < π := Real.pi_pos
  have he : Real.exp 1 < (2.71829 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hpi2 : π ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have he2 : Real.exp 1 ^ 2 < (2.71829 : ℝ) ^ 2 := by nlinarith
  nlinarith

private lemma exp_neg25_le : Real.exp (-25 : ℝ) ≤ 1e-10 := by
  rw [Real.exp_neg]
  have h1 : (1e10 : ℝ) ≤ Real.exp 25 := by
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (2.7 : ℝ) ^ 25 ≤ Real.exp 25 := by
      rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by norm_num) he 25
    have h3 : (1e10 : ℝ) ≤ (2.7 : ℝ) ^ 25 := by norm_num
    linarith
  rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  nlinarith

private lemma t_pow12_le_L {L : ℕ} (ht : (1.8e14 : ℝ) ≤ Real.log L) :
    Real.log L ^ 12 ≤ (L : ℝ) := by
  set t := Real.log L
  have ht0 : 0 ≤ t := by linarith
  have hL_pos : (0 : ℝ) < L := by
    by_contra h
    have hle : (L : ℝ) ≤ 0 := le_of_not_gt h
    have hL0 : L = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg L)
    subst hL0; simp [t] at ht; linarith
  have h14 : (t / 14) ^ 14 ≤ (L : ℝ) := by
    rw [← Real.exp_log hL_pos]; exact div_pow_le_exp ht0 14 (by omega)
  have hsq : (14 : ℝ) ^ 14 ≤ t ^ 2 := by nlinarith
  have hmul : t ^ 12 * (14 : ℝ) ^ 14 ≤ t ^ 14 := by
    calc t ^ 12 * (14 : ℝ) ^ 14 ≤ t ^ 12 * t ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (pow_nonneg ht0 12)
      _ = t ^ 14 := by ring
  have hdiv : (t / 14) ^ 14 = t ^ 14 / (14 : ℝ) ^ 14 := div_pow t 14 14
  have hle : t ^ 12 ≤ (t / 14) ^ 14 := by
    rw [hdiv, le_div_iff₀ (by positivity)]; exact hmul
  linarith

private lemma t_pow10_le_L {L : ℕ} (ht : (1.8e14 : ℝ) ≤ Real.log L) :
    Real.log L ^ 10 ≤ (L : ℝ) := by
  have h12 := t_pow12_le_L ht
  have ht1 : 1 ≤ Real.log L := by linarith
  have h1 : Real.log L ^ 10 ≤ Real.log L ^ 12 := pow_le_pow_right₀ ht1 (by omega)
  linarith

private lemma thirteen_t5_le_exp {t : ℝ} (ht : (1.8e14 : ℝ) ≤ t) :
    13 * t ^ 5 ≤ Real.exp (0.0001 * t) := by
  have ht0 : 0 ≤ t := by linarith
  have hstep := div_pow_le_exp (show (0 : ℝ) ≤ 0.0001 * t by positivity) 12 (by omega)
  have ht9 : (10 ^ 9 : ℝ) ≤ t := by linarith
  have ht7 : (10 ^ 63 : ℝ) ≤ t ^ 7 := by
    calc (10 ^ 63 : ℝ) = ((10 ^ 9 : ℝ)) ^ 7 := by norm_num
      _ ≤ t ^ 7 := pow_le_pow_left₀ (by positivity) ht9 7
  have hconst : (13 : ℝ) * (12 / 0.0001) ^ 12 ≤ 10 ^ 63 := by norm_num
  have hmul : 13 * t ^ 5 * (12 / 0.0001) ^ 12 ≤ t ^ 12 := by
    calc 13 * t ^ 5 * (12 / 0.0001) ^ 12
        = (13 * (12 / 0.0001) ^ 12) * t ^ 5 := by ring
      _ ≤ t ^ 7 * t ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht0 5)
      _ = t ^ 12 := by ring
  have hdiv : (0.0001 * t / 12) ^ 12 = t ^ 12 / (12 / 0.0001) ^ 12 := by ring
  have h12 : 13 * t ^ 5 ≤ (0.0001 * t / 12) ^ 12 := by
    rw [hdiv, le_div_iff₀ (by positivity)]; exact hmul
  linarith

/-- Core exponential domination: `K² Z^{2K} L⁵ 2^{-μ/8} ≤ 10⁻¹⁰` whenever `ln L ≥ 1135 K₂²`
and `K₂ ∈ [4 · 10⁵, 10⁶]`. -/
private lemma core_dom_bound {K₂ : ℝ} {L : ℕ}
    (hKlo : 4 * 10 ^ 5 ≤ K₂) (htK : 1135 * K₂ ^ 2 ≤ Real.log L)
    (hK_pos : 0 < D5TheoremG.Kpar K₂ L)
    (hK_le : (D5TheoremG.Kpar K₂ L : ℝ) ≤ 291.74 * K₂ ^ 2 * Real.log L)
    (hZ_ge1 : 1 ≤ D5TheoremG.Zpar K₂ L)
    (hlogZ_le : Real.log (D5TheoremG.Zpar K₂ L) ≤ 0.5001 * Real.log L) :
    (D5TheoremG.Kpar K₂ L : ℝ) ^ 2 * D5TheoremG.Zpar K₂ L ^ (2 * D5TheoremG.Kpar K₂ L) *
      (L : ℝ) ^ 5 * (2 : ℝ) ^ (-(D5TheoremG.mu L : ℝ) / 8) ≤ 1e-10 := by
  set t := Real.log L with ht_def
  set K := D5TheoremG.Kpar K₂ L
  set Z := D5TheoremG.Zpar K₂ L
  set μ := D5TheoremG.mu L
  have hK2_pos : 0 < K₂ := by linarith
  have ht_big : (1.8e14 : ℝ) ≤ t := by nlinarith
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have ht10 := t_pow10_le_L ht_big
  have hL_pos : (0 : ℝ) < L := by
    have : (0 : ℝ) < t ^ 10 := by positivity
    linarith
  have hK_pos_r : (0 : ℝ) < K := by exact_mod_cast hK_pos
  have hZ_pos : 0 < Z := by linarith
  have hpos : 0 < (K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 5 * (2 : ℝ) ^ (-(μ : ℝ) / 8) := by
    positivity
  have hlogK : Real.log K ≤ t := by
    have hKle : (K : ℝ) ≤ Real.exp t := by
      rw [Real.exp_log hL_pos]
      have h1 : 291.74 * K₂ ^ 2 * t ≤ t ^ 2 := by nlinarith
      have h2 : t ^ 2 ≤ t ^ 10 := by
        have : (1 : ℝ) ≤ t ^ 8 := one_le_pow₀ ht1
        calc t ^ 2 = t ^ 2 * 1 := (mul_one _).symm
          _ ≤ t ^ 2 * t ^ 8 := mul_le_mul_of_nonneg_left this (pow_nonneg ht_pos.le 2)
          _ = t ^ 10 := by ring
      linarith
    exact (Real.log_le_iff_le_exp hK_pos_r).2 hKle
  have h2KlogZ : ((2 * K : ℕ) : ℝ) * Real.log Z ≤ 292 * K₂ ^ 2 * t ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have ha : 2 * (K : ℝ) * Real.log Z ≤ 2 * (K : ℝ) * (0.5001 * t) :=
      mul_le_mul_of_nonneg_left hlogZ_le (by positivity)
    have hb : 2 * (K : ℝ) * (0.5001 * t) ≤ 2 * (291.74 * K₂ ^ 2 * t) * (0.5001 * t) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hc : 2 * (291.74 * K₂ ^ 2 * t) * (0.5001 * t) = 291.798348 * K₂ ^ 2 * t ^ 2 := by ring
    have hd : 291.798348 * (K₂ ^ 2 * t ^ 2) ≤ 292 * (K₂ ^ 2 * t ^ 2) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hμ_term := mu_div8_mul_log2_ge ht1
  have hdiff : 292 * K₂ ^ 2 * t ^ 2 + 7 * t + 25 ≤ 0.26015 * t ^ 3 := by
    have hmain : 295 * K₂ ^ 2 ≤ 0.26015 * t := by nlinarith
    have hmain2 : 295 * K₂ ^ 2 * t ^ 2 ≤ 0.26015 * t ^ 3 := by
      calc 295 * K₂ ^ 2 * t ^ 2 ≤ (0.26015 * t) * t ^ 2 :=
            mul_le_mul_of_nonneg_right hmain (pow_nonneg ht_pos.le 2)
        _ = 0.26015 * t ^ 3 := by ring
    have hK1 : (1 : ℝ) ≤ K₂ ^ 2 := by nlinarith
    have ht2 : t ≤ t ^ 2 := by nlinarith
    have hrem : 7 * t + 25 ≤ 3 * K₂ ^ 2 * t ^ 2 := by nlinarith
    linarith
  have hlog_lhs :
      Real.log ((K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 5 * (2 : ℝ) ^ (-(μ : ℝ) / 8)) ≤ -25 := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    have hneg : (-(μ : ℝ) / 8) * Real.log 2 = -(((μ : ℝ) / 8) * Real.log 2) := by ring
    rw [hneg]
    simp only [Nat.cast_ofNat]
    linarith
  calc (K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 5 * (2 : ℝ) ^ (-(μ : ℝ) / 8)
      = Real.exp (Real.log ((K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 5 * (2 : ℝ) ^ (-(μ : ℝ) / 8))) :=
        (Real.exp_log hpos).symm
    _ ≤ Real.exp (-25) := Real.exp_le_exp.mpr hlog_lhs
    _ ≤ 1e-10 := exp_neg25_le

set_option maxHeartbeats 2400000 in
/-- Explicit parametric form of Proposition `prop:f26v2-peak0`:
holds for every `K₂ ∈ [4 · 10⁵, 10⁶]` and every `L` with `ln L ≥ 1135 K₂²`. -/
theorem prop_f26v2_peak0_general
    (hP2 : P2C 10)
    (hRS9 : RosserSchoenfeldPsiLower)
    (hRS12 : PublishedInputs.RosserSchoenfeldThm12)
    {K₂ : ℝ} (hKlo : 4 * 10 ^ 5 ≤ K₂) (_hKhi : K₂ ≤ 10 ^ 6)
    {L : ℕ} (htK : 1135 * K₂ ^ 2 ≤ Real.log L)
    {n : ℕ} (hn : D8Coverage.InRange n L) :
    0.12 * (n : ℝ) / Real.sqrt L ≤
      (∫ α in (-(K₂ * Real.sqrt (Real.log L / L)))..(K₂ * Real.sqrt (Real.log L / L)),
        D8Coverage.Sn n α).re := by
  set t := Real.log L with ht_def
  set μ := D5TheoremG.mu L with hμ_def
  set η := D5TheoremG.eta K₂ L with hη_def
  set K := D5TheoremG.Kpar K₂ L with hK_def
  set Z := D5TheoremG.Zpar K₂ L with hZ_def
  set ℓ := D5TheoremG.ell L with hℓ_def
  have hK2_pos : 0 < K₂ := by linarith
  have ht_big : (1.8e14 : ℝ) ≤ t := by nlinarith
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have ht10_le_L : t ^ 10 ≤ (L : ℝ) := t_pow10_le_L ht_big
  have hL_pos : (0 : ℝ) < L := by
    have : (0 : ℝ) < t ^ 10 := by positivity
    linarith
  have hL_eq_exp : (L : ℝ) = Real.exp t := (Real.exp_log hL_pos).symm
  have ht5_le_sqL : t ^ 5 ≤ Real.sqrt L := by
    rw [← Real.sqrt_sq (pow_nonneg ht_pos.le 5)]
    exact Real.sqrt_le_sqrt (by rwa [show (t ^ 5) ^ 2 = t ^ 10 by ring])
  have hL_huge : (10 ^ 20 : ℝ) ≤ L := by
    have h1 : (10 ^ 2 : ℝ) ≤ t := by linarith
    have h2 : (10 ^ 20 : ℝ) ≤ t ^ 10 := by
      calc (10 ^ 20 : ℝ) = ((10 ^ 2 : ℝ)) ^ 10 := by norm_num
        _ ≤ t ^ 10 := pow_le_pow_left₀ (by positivity) h1 10
    linarith
  have hL_nat_big : 1000 ≤ L := by
    have : (1000 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hpi_gt : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_lt : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hl2_gt : (0.69314 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_lt : Real.log 2 < (0.69315 : ℝ) := by linarith [Real.log_two_lt_d9]
  obtain ⟨hμ_lo, hμ_hi⟩ := mu_bounds ht1
  rw [← ht_def, ← hμ_def] at hμ_lo hμ_hi
  have hμ1 : 1 ≤ μ := by
    have ht3 : (1 : ℝ) ≤ t ^ 3 := one_le_pow₀ ht1
    have : (1 : ℝ) ≤ μ := by linarith
    exact_mod_cast this
  have h4μ_le_L : 4 * (μ : ℝ) ≤ L := by
    have h2 : (20 : ℝ) ≤ t ^ 7 := by
      calc (20 : ℝ) ≤ t := by linarith
        _ = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ 7 := pow_le_pow_right₀ ht1 (by omega)
    have h1 : 20 * t ^ 3 ≤ t ^ 10 := by
      calc 20 * t ^ 3 ≤ t ^ 7 * t ^ 3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg ht_pos.le 3)
        _ = t ^ 10 := by ring
    linarith
  have h2μ_lt_L : 2 * μ < L := by
    have : (2 * μ : ℝ) < L := by linarith
    exact_mod_cast this
  have hℓ_ge_half : (L : ℝ) / 2 ≤ ℓ := by
    have hℓ_cast : (ℓ : ℝ) = (L : ℝ) - 2 * (μ : ℝ) := by
      dsimp only [ℓ, D5TheoremG.ell]
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hℓ_pos : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ ℓ := by linarith
    exact_mod_cast this
  have hℓ_le_L : (ℓ : ℝ) ≤ L := by
    exact_mod_cast (show ℓ ≤ L by dsimp only [ℓ, D5TheoremG.ell]; omega)
  have hη_pos : 0 < η := by dsimp only [η, D5TheoremG.eta]; positivity
  have hη_sq : η ^ 2 = K₂ ^ 2 * (t / L) := by
    dsimp only [η, D5TheoremG.eta]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hη_le_quarter : η ≤ 1 / 4 := by
    have hsq : η ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [hη_sq, mul_div_assoc', div_le_iff₀ hL_pos]
      have hK2t : K₂ ^ 2 * t ≤ t ^ 2 := by nlinarith
      have h1 : (16 : ℝ) ≤ t ^ 8 := by
        calc (16 : ℝ) ≤ t := by linarith
          _ = t ^ 1 := (pow_one t).symm
          _ ≤ t ^ 8 := pow_le_pow_right₀ ht1 (by omega)
      have ht2_le : 16 * t ^ 2 ≤ t ^ 10 := by
        calc 16 * t ^ 2 ≤ t ^ 8 * t ^ 2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg ht_pos.le 2)
          _ = t ^ 10 := by ring
      nlinarith
    nlinarith
  have hη_ge_F1 : 1 / (2 * π * Real.sqrt ℓ) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    have hprod_pos : 0 ≤ η * (2 * π * Real.sqrt ℓ) := by positivity
    have hsq : 1 ≤ (η * (2 * π * Real.sqrt ℓ)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hη_sq]
      have h1 : (L : ℝ) / 2 * (t / L) = t / 2 := by field_simp [ne_of_gt hL_pos]
      have h2 : (L : ℝ) / 2 * (t / L) ≤ (ℓ : ℝ) * (t / L) :=
        mul_le_mul_of_nonneg_right hℓ_ge_half (by positivity)
      have hpi2 : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith
      have hKt : (1 : ℝ) ≤ K₂ ^ 2 * (t / 2) := by nlinarith
      have h3 : (1 : ℝ) ≤ (2 * π) ^ 2 * (K₂ ^ 2 * (t / 2)) := by nlinarith
      have h4 : K₂ ^ 2 * (t / L) * (2 ^ 2 * π ^ 2 * (ℓ : ℝ)) =
          (2 * π) ^ 2 * (K₂ ^ 2 * ((ℓ : ℝ) * (t / L))) := by ring
      rw [h4]
      have h5 : K₂ ^ 2 * (t / 2) ≤ K₂ ^ 2 * ((ℓ : ℝ) * (t / L)) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hK2_pos.le 2)
      have h6 : (2 * π) ^ 2 * (K₂ ^ 2 * (t / 2)) ≤ (2 * π) ^ 2 * (K₂ ^ 2 * ((ℓ : ℝ) * (t / L))) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      linarith
    nlinarith
  -- Bounds on `K`, `a*`, `Z`
  obtain ⟨hK_lo, hK_hi⟩ := Kpar_bounds (K₂ := K₂) (L := L) ht_pos.le
  rw [← ht_def, ← hK_def] at hK_lo hK_hi
  have hK_le : (K : ℝ) ≤ 291.74 * K₂ ^ 2 * t := by
    have h1 : 4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 ≤ 291.72 * K₂ ^ 2 :=
      mul_le_mul_of_nonneg_right four_pi_sq_exp_sq_lt.le (pow_nonneg hK2_pos.le 2)
    have h2 : (4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 + 3) * t ≤ (291.72 * K₂ ^ 2 + 3) * t :=
      mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
    have hKsq : (10 ^ 11 : ℝ) ≤ K₂ ^ 2 := by nlinarith
    have h3 : 3 * t + 1 ≤ 0.02 * K₂ ^ 2 * t := by
      have h4 : (4 : ℝ) ≤ 0.02 * K₂ ^ 2 := by linarith
      have h5 : 4 * t ≤ (0.02 * K₂ ^ 2) * t := mul_le_mul_of_nonneg_right h4 ht_pos.le
      linarith
    linarith
  have hK_ge1 : 1 ≤ K := by
    have h0 : 0 ≤ 4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 := by positivity
    have h1 : 3 * t ≤ (4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 + 3) * t :=
      mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
    have : (1 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  obtain ⟨hH_lo, hH_hi, hH_le⟩ := Hpar_bounds L
  rw [← hμ_def] at hH_lo hH_hi hH_le
  have hastar_ge : 3 / 2 ≤ D5TheoremG.astar L := by
    unfold D5TheoremG.astar
    have ht3 : (100 : ℝ) ≤ t ^ 3 := by
      calc (100 : ℝ) ≤ (10 : ℝ) ^ 3 := by norm_num
        _ ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have hμ100 : (100 : ℝ) ≤ μ := by linarith
    have hlogH : 10 ≤ Real.log (D5TheoremG.Hpar L) := by
      have : (100 : ℝ) / 4 * 0.69314 ≤ (μ : ℝ) / 4 * Real.log 2 :=
        mul_le_mul (by linarith) hl2_gt.le (by norm_num) (by positivity)
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hastar_le : D5TheoremG.astar L ≤ 3 * t ^ 3 := by
    unfold D5TheoremG.astar
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have ht3 : (1 : ℝ) ≤ t ^ 3 := one_le_pow₀ ht1
    have hlogH_hi : Real.log (D5TheoremG.Hpar L) ≤ (5 * t ^ 3 / 4 + 1) * 0.69315 :=
      le_trans hH_hi (mul_le_mul (by linarith) hl2_lt.le (by linarith) (by positivity))
    have h3pi : 2 * (1 + (5 * t ^ 3 / 4 + 1) * 0.69315) ≤ 3 * t ^ 3 * 3.1415 := by linarith
    have h3pi2 : 3 * t ^ 3 * 3.1415 ≤ 3 * t ^ 3 * π :=
      mul_le_mul_of_nonneg_left hpi_gt.le (by positivity)
    linarith
  have hZ_ge1 : 1 ≤ Z := by
    dsimp only [Z, D5TheoremG.Zpar]
    have hsqℓ : (1 : ℝ) ≤ Real.sqrt ℓ := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hdivℓ : (ℓ : ℝ) / Real.sqrt ℓ = Real.sqrt ℓ := Real.div_sqrt
    have hprod : 2 * Real.sqrt ℓ ≤ 4 * π * (ℓ : ℝ) * η := by
      have h1 : 4 * π * (ℓ : ℝ) * (1 / (2 * π * Real.sqrt ℓ)) ≤ 4 * π * (ℓ : ℝ) * η :=
        mul_le_mul_of_nonneg_left hη_ge_F1 (by positivity)
      have hsimp : 4 * π * (ℓ : ℝ) * (1 / (2 * π * Real.sqrt ℓ)) = 2 * Real.sqrt ℓ := by
        rw [show 4 * π * (ℓ : ℝ) * (1 / (2 * π * Real.sqrt ℓ)) = 2 * ((ℓ : ℝ) / Real.sqrt ℓ) by
          field_simp [ne_of_gt (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < ℓ)), ne_of_gt Real.pi_pos]; ring,
          hdivℓ]
      linarith
    nlinarith
  have hZ_pos : 0 < Z := by linarith
  have hZ_le : Z ≤ 13 * t ^ 5 * Real.sqrt L := by
    dsimp only [Z, D5TheoremG.Zpar]
    have hη_le' : η ≤ K₂ * t / Real.sqrt L := by
      dsimp only [η, D5TheoremG.eta]
      rw [Real.sqrt_div ht_pos.le, mul_div_assoc']
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      have hsqt : Real.sqrt t ≤ t := by
        calc Real.sqrt t ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = t := Real.sqrt_sq ht_pos.le
      nlinarith
    have h1 : 4 * π * (ℓ : ℝ) * η ≤ 4 * π * (L : ℝ) * (K₂ * t / Real.sqrt L) := by
      have ha : 4 * π * (ℓ : ℝ) * η ≤ 4 * π * (L : ℝ) * η :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_le_L (by positivity)) hη_pos.le
      have hb : 4 * π * (L : ℝ) * η ≤ 4 * π * (L : ℝ) * (K₂ * t / Real.sqrt L) :=
        mul_le_mul_of_nonneg_left hη_le' (by positivity)
      linarith
    have h2 : 4 * π * (L : ℝ) * (K₂ * t / Real.sqrt L) = 4 * π * K₂ * t * Real.sqrt L := by
      have hdivL : (L : ℝ) / Real.sqrt L = Real.sqrt L := Real.div_sqrt
      rw [show 4 * π * (L : ℝ) * (K₂ * t / Real.sqrt L) = 4 * π * K₂ * t * ((L : ℝ) / Real.sqrt L) by ring,
        hdivL]
    rw [h2] at h1
    have h3 : 4 * π * K₂ * t * Real.sqrt L * D5TheoremG.astar L ≤
        (4 * π * K₂ * t * Real.sqrt L) * (3 * t ^ 3) :=
      mul_le_mul_of_nonneg_left hastar_le (by positivity)
    have h4 : 4 * π * K₂ * t * Real.sqrt L * (3 * t ^ 3) =
        (12 * π * K₂ * t ^ 4) * Real.sqrt L := by ring
    have h5 : 12 * π * K₂ * t ^ 4 ≤ 13 * t ^ 5 := by
      have : 12 * π * K₂ ≤ 13 * t := by nlinarith
      calc 12 * π * K₂ * t ^ 4 ≤ (13 * t) * t ^ 4 :=
            mul_le_mul_of_nonneg_right this (pow_nonneg ht_pos.le 4)
        _ = 13 * t ^ 5 := by ring
    have h6 : (12 * π * K₂ * t ^ 4) * Real.sqrt L ≤ 13 * t ^ 5 * Real.sqrt L :=
      mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)
    have h7 : 4 * π * (ℓ : ℝ) * η * D5TheoremG.astar L ≤
        4 * π * K₂ * t * Real.sqrt L * D5TheoremG.astar L :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    linarith
  have hlogZ_le : Real.log Z ≤ 0.5001 * t := by
    have h13 := thirteen_t5_le_exp ht_big
    have hsqL_exp : Real.sqrt L = Real.exp (0.5 * t) := by
      rw [hL_eq_exp, ← Real.exp_half]; ring_nf
    have hZ_exp : Z ≤ Real.exp (0.5001 * t) := by
      calc Z ≤ 13 * t ^ 5 * Real.sqrt L := hZ_le
        _ ≤ Real.exp (0.0001 * t) * Real.exp (0.5 * t) := by
          rw [hsqL_exp]; exact mul_le_mul_of_nonneg_right h13 (Real.exp_pos _).le
        _ = Real.exp (0.5001 * t) := by rw [← Real.exp_add]; ring_nf
    exact (Real.log_le_iff_le_exp hZ_pos).2 hZ_exp
  have hcore_dom := core_dom_bound hKlo htK (by omega) hK_le hZ_ge1 hlogZ_le
  -- Verify (F1), (F2), (F3), (F4)
  have hF1 : D5TheoremG.F1 K₂ L := F1_of hℓ_pos hη_ge_F1 hη_le_quarter
  have hF2 : D5TheoremG.F2 K₂ L := F2_of (by omega)
  have hR : (2 * ((K * Hn L * 2 ^ (D5TheoremG.lam0 L - μ) : ℕ) : ℝ)) *
      2 ^ ((μ : ℝ) / 4) ≤ 2 ^ D5TheoremG.lam0 L := by
    have h16K : 16 * (K : ℝ) ≤ (2 : ℝ) ^ ((μ : ℝ) / 2) := by
      have hlog : Real.log (16 * (K : ℝ)) ≤ ((μ : ℝ) / 2) * Real.log 2 := by
        have h16K_le : 16 * (K : ℝ) ≤ Real.exp (2 * t) := by
          have h1a : 16 * 291.74 * K₂ ^ 2 ≤ t ^ 2 := by nlinarith
          have h1 : 16 * (291.74 * K₂ ^ 2 * t) ≤ t ^ 3 := by
            calc 16 * (291.74 * K₂ ^ 2 * t) = (16 * 291.74 * K₂ ^ 2) * t := by ring
              _ ≤ t ^ 2 * t := mul_le_mul_of_nonneg_right h1a ht_pos.le
              _ = t ^ 3 := by ring
          have h2 : t ^ 3 ≤ (L : ℝ) := by
            have : (1 : ℝ) ≤ t ^ 7 := one_le_pow₀ ht1
            calc t ^ 3 = t ^ 3 * 1 := (mul_one _).symm
              _ ≤ t ^ 3 * t ^ 7 := mul_le_mul_of_nonneg_left this (pow_nonneg ht_pos.le 3)
              _ = t ^ 10 := by ring
              _ ≤ (L : ℝ) := ht10_le_L
          have h3 : (L : ℝ) ≤ Real.exp (2 * t) := by
            rw [hL_eq_exp]; exact Real.exp_le_exp.mpr (by linarith)
          linarith
        have h1 := (Real.log_le_iff_le_exp (by positivity)).2 h16K_le
        have hμt := mu_div8_mul_log2_ge ht1
        rw [← ht_def, ← hμ_def] at hμt
        have ht2 : (10 : ℝ) ≤ t ^ 2 := by nlinarith
        have ht3 : 10 * t ≤ t ^ 3 := by
          calc 10 * t ≤ t ^ 2 * t := mul_le_mul_of_nonneg_right ht2 ht_pos.le
            _ = t ^ 3 := by ring
        linarith
      rw [← Real.exp_log (show (0 : ℝ) < 16 * K by positivity),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr (by linarith)
    have hH : (Hn L : ℝ) ≤ 2 * (2 : ℝ) ^ ((μ : ℝ) / 4) := by rw [Hn_cast]; exact hH_le
    have hpow_split : (2 : ℝ) ^ D5TheoremG.lam0 L =
        (2 : ℝ) ^ (D5TheoremG.lam0 L - μ) * (2 : ℝ) ^ (μ : ℝ) := by
      rw [Real.rpow_natCast, ← pow_add, Nat.sub_add_cancel (by unfold D5TheoremG.lam0; omega)]
    have hpow_half : (2 : ℝ) ^ ((μ : ℝ) / 2) * (2 : ℝ) ^ ((μ : ℝ) / 4) * (2 : ℝ) ^ ((μ : ℝ) / 4) =
        (2 : ℝ) ^ (μ : ℝ) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
    push_cast
    rw [hpow_split, ← hpow_half]
    have hK4 : 4 * (K : ℝ) ≤ (2 : ℝ) ^ ((μ : ℝ) / 2) := by linarith
    have h1 : 2 * ((K : ℝ) * (Hn L : ℝ) * (2 : ℝ) ^ (D5TheoremG.lam0 L - μ)) * (2 : ℝ) ^ ((μ : ℝ) / 4)
        ≤ 2 * ((K : ℝ) * (2 * (2 : ℝ) ^ ((μ : ℝ) / 4)) * (2 : ℝ) ^ (D5TheoremG.lam0 L - μ)) * (2 : ℝ) ^ ((μ : ℝ) / 4) := by
      gcongr
    have h2 : 2 * ((K : ℝ) * (2 * (2 : ℝ) ^ ((μ : ℝ) / 4)) * (2 : ℝ) ^ (D5TheoremG.lam0 L - μ)) * (2 : ℝ) ^ ((μ : ℝ) / 4)
        = (2 : ℝ) ^ (D5TheoremG.lam0 L - μ) * ((4 * (K : ℝ)) * (2 : ℝ) ^ ((μ : ℝ) / 4) * (2 : ℝ) ^ ((μ : ℝ) / 4)) := by ring
    rw [h2] at h1
    have h3 : (2 : ℝ) ^ (D5TheoremG.lam0 L - μ) * ((4 * (K : ℝ)) * (2 : ℝ) ^ ((μ : ℝ) / 4) * (2 : ℝ) ^ ((μ : ℝ) / 4))
        ≤ (2 : ℝ) ^ (D5TheoremG.lam0 L - μ) * ((2 : ℝ) ^ ((μ : ℝ) / 2) * (2 : ℝ) ^ ((μ : ℝ) / 4) * (2 : ℝ) ^ ((μ : ℝ) / 4)) := by
      gcongr
    linarith
  have hP : (2 : ℝ) ^ ((μ : ℝ) / 8) ≤ ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have hM1 : 4 * π ^ 2 * Real.exp 1 ^ 2 * (ℓ : ℕ) * η ^ 2 ≤ K ∧ 3 * Real.log L ≤ K := by
    constructor
    · have h1 : (ℓ : ℝ) * η ^ 2 ≤ K₂ ^ 2 * t := by
        rw [hη_sq]
        have : (ℓ : ℝ) * (K₂ ^ 2 * (t / L)) = K₂ ^ 2 * t * ((ℓ : ℝ) / L) := by ring
        rw [this]
        have hdiv : (ℓ : ℝ) / L ≤ 1 := (div_le_one hL_pos).2 hℓ_le_L
        nlinarith [mul_nonneg (pow_nonneg hK2_pos.le 2) ht_pos.le]
      have h2 : 4 * π ^ 2 * Real.exp 1 ^ 2 * ((ℓ : ℝ) * η ^ 2) ≤
          4 * π ^ 2 * Real.exp 1 ^ 2 * (K₂ ^ 2 * t) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith [show 4 * π ^ 2 * Real.exp 1 ^ 2 * (ℓ : ℝ) * η ^ 2 =
          4 * π ^ 2 * Real.exp 1 ^ 2 * ((ℓ : ℝ) * η ^ 2) by ring,
        show (4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 + 3) * t =
          4 * π ^ 2 * Real.exp 1 ^ 2 * (K₂ ^ 2 * t) + 3 * t by ring]
    · rw [← ht_def]
      have h0 : 0 ≤ 4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 * t := by positivity
      linarith [show (4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 + 3) * t =
          4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 * t + 3 * t by ring]
  have hF3 : D5TheoremG.F3 10 K₂ L :=
    F3_of hP2 (by norm_num) hμ1 h2μ_lt_L hR hP hK_ge1 hM1 ⟨hZ_ge1, hastar_ge⟩
  have hF4 : D5TheoremG.F4 10 K₂ L := by
    have hsqL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have h2μ4_le : (2 : ℝ) ^ (-(μ : ℝ) / 4) ≤ (2 : ℝ) ^ (-(μ : ℝ) / 8) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hsqle : Real.sqrt L ≤ L := by
      calc Real.sqrt L ≤ Real.sqrt ((L : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = L := Real.sqrt_sq hL_pos.le
    have hL5_ge : Real.sqrt L ≤ (L : ℝ) ^ 5 := by
      have : (1 : ℝ) ≤ L := by linarith
      have h2 : (L : ℝ) ≤ (L : ℝ) ^ 5 := by
        calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ this (by omega)
      linarith
    refine ⟨?_, ?_, ?_⟩
    · have hterm1 : 16 * π * η ^ 2 * (μ : ℝ) ≤ 1 / (300 * Real.sqrt L) := by
        rw [hη_sq, le_div_iff₀ (by positivity)]
        have h1 : 16 * π * (K₂ ^ 2 * (t / L)) * (μ : ℝ) * (300 * Real.sqrt L) =
            4800 * π * K₂ ^ 2 * t * (μ : ℝ) / Real.sqrt L := by
          have hdivL : (L : ℝ) / Real.sqrt L = Real.sqrt L := Real.div_sqrt
          rw [show 16 * π * (K₂ ^ 2 * (t / L)) * (μ : ℝ) * (300 * Real.sqrt L) =
              4800 * π * K₂ ^ 2 * t * (μ : ℝ) / ((L : ℝ) / Real.sqrt L) by
            field_simp [ne_of_gt hL_pos, ne_of_gt hsqL_pos]; ring, hdivL]
        rw [h1, div_le_one hsqL_pos]
        have h2 : 4800 * π * K₂ ^ 2 * t * (μ : ℝ) ≤ 4800 * 3.1416 * K₂ ^ 2 * t * (5 * t ^ 3) := by
          gcongr
        have ht6_le_sqL : t ^ 6 ≤ Real.sqrt L := by
          rw [← Real.sqrt_sq (pow_nonneg ht_pos.le 6)]
          exact Real.sqrt_le_sqrt (by rw [show (t ^ 6) ^ 2 = t ^ 12 by ring]; exact t_pow12_le_L ht_big)
        have h4 : 4800 * 3.1416 * 5 * K₂ ^ 2 ≤ t ^ 2 := by nlinarith only [htK, ht_big]
        have h3 : 4800 * 3.1416 * K₂ ^ 2 * t * (5 * t ^ 3) ≤ t ^ 6 := by
          calc 4800 * 3.1416 * K₂ ^ 2 * t * (5 * t ^ 3)
              = (4800 * 3.1416 * 5 * K₂ ^ 2) * t ^ 4 := by ring
            _ ≤ t ^ 2 * t ^ 4 := mul_le_mul_of_nonneg_right h4 (pow_nonneg ht_pos.le 4)
            _ = t ^ 6 := by ring
        linarith only [h2, h3, ht6_le_sqL]
      have hterm2 : 2 * η * (4 * ((L : ℝ) ^ 3)⁻¹) ≤ 1 / (300 * Real.sqrt L) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 2 * η * (4 * ((L : ℝ) ^ 3)⁻¹) * (300 * Real.sqrt L) ≤
            2 * (1 / 4) * (4 * ((L : ℝ) ^ 3)⁻¹) * (300 * (L : ℝ)) := by gcongr
        have h2 : 2 * (1 / 4 : ℝ) * (4 * ((L : ℝ) ^ 3)⁻¹) * (300 * (L : ℝ)) = 600 / (L : ℝ) ^ 2 := by
          field_simp [ne_of_gt hL_pos]; ring
        rw [h2] at h1
        have h3 : 600 / (L : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hL_huge]
        linarith only [h1, h3]
      have hterm3 : 2 * η * (12 * (K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 4)) ≤
          1 / (300 * Real.sqrt L) := by
        rw [le_div_iff₀ (by positivity)]
        have hdom : (K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 5 * (2 : ℝ) ^ (-(μ : ℝ) / 8) ≤ 1e-10 := hcore_dom
        have hKZ_nn : 0 ≤ (K : ℝ) ^ 2 * Z ^ (2 * K) := by positivity
        have h1 : 2 * η * (12 * (K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 4)) * (300 * Real.sqrt L)
            = (7200 * η) * ((K : ℝ) ^ 2 * Z ^ (2 * K)) * ((2 : ℝ) ^ (-(μ : ℝ) / 4) * Real.sqrt L) := by ring
        have h2 : (2 : ℝ) ^ (-(μ : ℝ) / 4) * Real.sqrt L ≤ (2 : ℝ) ^ (-(μ : ℝ) / 8) * (L : ℝ) ^ 5 :=
          mul_le_mul h2μ4_le hL5_ge (Real.sqrt_nonneg _) (by positivity)
        have h3 : (7200 * η) * ((K : ℝ) ^ 2 * Z ^ (2 * K)) ≤ 1800 * ((K : ℝ) ^ 2 * Z ^ (2 * K)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hη_le_quarter]) hKZ_nn
        have h4 := mul_le_mul h3 h2 (by positivity) (by positivity)
        have h5 : 1800 * ((K : ℝ) ^ 2 * Z ^ (2 * K)) * ((2 : ℝ) ^ (-(μ : ℝ) / 8) * (L : ℝ) ^ 5)
            = 1800 * ((K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 5 * (2 : ℝ) ^ (-(μ : ℝ) / 8)) := by ring
        linarith only [h1, h4, h5, hdom]
      have hsplit : 2 * η * (4 * ((L : ℝ) ^ 3)⁻¹ +
          12 * (K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 4)) =
          2 * η * (4 * ((L : ℝ) ^ 3)⁻¹) +
          2 * η * (12 * (K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 4)) := by ring
      rw [hsplit]
      have h300 : 1 / (300 * Real.sqrt L) + 1 / (300 * Real.sqrt L) + 1 / (300 * Real.sqrt L) =
          1 / (100 * Real.sqrt L) := by field_simp [ne_of_gt hsqL_pos]; ring
      linarith
    · rw [le_div_iff₀ (by positivity)]
      have hdom : (K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 5 * (2 : ℝ) ^ (-(μ : ℝ) / 8) ≤ 1e-10 := hcore_dom
      have h1 : 72 * (10 : ℝ) * η * (K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 4 *
          (2 : ℝ) ^ (-(μ : ℝ) / 8) * (200 * Real.sqrt L)
          = (144000 * η * Real.sqrt L) * ((K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 4 * (2 : ℝ) ^ (-(μ : ℝ) / 8)) := by ring
      have h2 : 144000 * η * Real.sqrt L ≤ 36000 * (L : ℝ) := by
        have ha : 144000 * η ≤ 36000 := by linarith only [hη_le_quarter]
        exact mul_le_mul ha hsqle (Real.sqrt_nonneg _) (by norm_num)
      have h3 := mul_le_mul_of_nonneg_right h2
        (show 0 ≤ (K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 4 * (2 : ℝ) ^ (-(μ : ℝ) / 8) by positivity)
      have h4 : 36000 * (L : ℝ) * ((K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 4 * (2 : ℝ) ^ (-(μ : ℝ) / 8))
          = 36000 * ((K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 5 * (2 : ℝ) ^ (-(μ : ℝ) / 8)) := by ring
      linarith only [h1, h3, h4, hdom]
    · intro x hx
      apply hRS9
      have h2L : (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  have hkey := D8CorZ.near_zero_K hF1 hF2 hF3 hF4 hn.2.le hη_pos.le hℓ_pos
  have hint : (∫ α in (-(K₂ * Real.sqrt (Real.log L / L)))..(K₂ * Real.sqrt (Real.log L / L)),
      D8Coverage.Sn n α).re =
      ∫ α in (-η)..η, (DigitSums.Sn n α).re := by
    simp_rw [D8CorZ.Sn_eq]
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((D5TheoremG.continuous_Sn n).intervalIntegrable _ _)]
    rfl
  rw [hint]
  refine le_trans ?_ hkey
  obtain ⟨-, -, hψ⟩ := hF4
  have hpow : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hn.1
  have h2L : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have hψn := hψ ((n : ℝ) - 1) (by linarith)
  have h1000 : (1000 : ℝ) ≤ n := by
    have : (2 : ℝ) ^ 10 ≤ 2 ^ (L - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hψn_hi : Chebyshev.psi ((n : ℝ) - 1) ≤ 1.04 * (n : ℝ) := by
    have hlt := hRS12 ((n : ℝ) - 1) (by linarith)
    linarith
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hc : (0.148 : ℝ) ≤ 1 / (2 * π) - 1 / 100 := by
    rw [show (1 : ℝ) / (2 * π) - 1 / 100 = (100 - 2 * π) / (200 * π) by field_simp; ring,
      le_div_iff₀ (by positivity)]
    nlinarith
  set ψ₀ := Chebyshev.psi ((n : ℝ) - 1)
  have hexp : ψ₀ / (2 * π * Real.sqrt L) - ψ₀ / (100 * Real.sqrt L) - (2 : ℝ) ^ L /
      (200 * Real.sqrt L) = (ψ₀ * (1 / (2 * π) - 1 / 100) - (2 : ℝ) ^ L / 200) / Real.sqrt L := by
    field_simp
  rw [hexp, div_le_div_iff_of_pos_right hsqL]
  have hψpos : 0 ≤ ψ₀ := Chebyshev.psi_nonneg _
  have hmulc := mul_le_mul_of_nonneg_left hc hψpos
  linarith only [hψn, hpow, h2L, h1000, hmulc]

/-- **Proposition `prop:f26v2-peak0`, first threshold (`K₂ = 5 · 10⁵`)**:
`L₁(5 · 10⁵) = ⌈exp(2.85 × 10¹⁴)⌉`. -/
theorem prop_f26v2_peak0_5e5
    (hP2 : P2C 10)
    (hRS9 : RosserSchoenfeldPsiLower)
    (hRS12 : PublishedInputs.RosserSchoenfeldThm12)
    {L : ℕ} (hL : ⌈Real.exp (2.85e14 : ℝ)⌉₊ ≤ L)
    {n : ℕ} (hn : D8Coverage.InRange n L) :
    0.12 * (n : ℝ) / Real.sqrt L ≤
      (∫ α in (-((5e5 : ℝ) * Real.sqrt (Real.log L / L)))..((5e5 : ℝ) * Real.sqrt (Real.log L / L)),
        D8Coverage.Sn n α).re := by
  have hL_ge : Real.exp (2.85e14 : ℝ) ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hL)
  have hlog : (2.85e14 : ℝ) ≤ Real.log L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hL_ge
    rwa [Real.log_exp] at h1
  exact prop_f26v2_peak0_general hP2 hRS9 hRS12 (by norm_num) (by norm_num) (by norm_num at *; linarith) hn

/-- **Proposition `prop:f26v2-peak0`, second threshold (`K₂ = 2¹⁷ √11`)**:
`L₁(2¹⁷ √11) = ⌈exp(2.15 × 10¹⁴)⌉`. -/
theorem prop_f26v2_peak0_row3
    (hP2 : P2C 10)
    (hRS9 : RosserSchoenfeldPsiLower)
    (hRS12 : PublishedInputs.RosserSchoenfeldThm12)
    {L : ℕ} (hL : ⌈Real.exp (2.15e14 : ℝ)⌉₊ ≤ L)
    {n : ℕ} (hn : D8Coverage.InRange n L) :
    0.12 * (n : ℝ) / Real.sqrt L ≤
      (∫ α in (-((2 ^ 17 * Real.sqrt 11) * Real.sqrt (Real.log L / L)))..((2 ^ 17 * Real.sqrt 11) * Real.sqrt (Real.log L / L)),
        D8Coverage.Sn n α).re := by
  have hL_ge : Real.exp (2.15e14 : ℝ) ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hL)
  have hlog : (2.15e14 : ℝ) ≤ Real.log L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hL_ge
    rwa [Real.log_exp] at h1
  have hsq11_lo : (3.31 : ℝ) ≤ Real.sqrt 11 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq11_hi : Real.sqrt 11 ≤ (3.32 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hKsq : (2 ^ 17 * Real.sqrt 11) ^ 2 = (2 : ℝ) ^ 34 * 11 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact prop_f26v2_peak0_general hP2 hRS9 hRS12
    (by nlinarith) (by nlinarith) (by rw [hKsq]; norm_num at *; linarith) hn

/-! ## Axiom audit -/

#print axioms prop_f26v2_peak0_general
#print axioms prop_f26v2_peak0_5e5
#print axioms prop_f26v2_peak0_row3

end DigitSums.D8Sec8Peak0
