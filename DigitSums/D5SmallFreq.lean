import DigitSums.D5SmallFreqCore
import DigitSums.TheoremRAsymp

/-!
# D5 Proposition F (§5.2) with `K₂ = 210` (§5.3), and D3 `prop:smallfreq` — package B1

Paper: `papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex`, Sections 5.1–5.3
(`sec:param`, Proposition F in `sec:quoted`, `sec:K2`), quoting
`papers/D3-pascal/primes_in_pascals_triangle.tex`, Section 4 (`prop:smallfreq`).

Main results (statements use `DigitSums.D5TheoremG`'s definitions verbatim):
* `prop_smallfreq` (D3 `prop:smallfreq`, Proposition D3.14): for one `L` satisfying the
  conditions on the parameters that the proof uses (parts of (E0), (E4), (M1), (M2), listed as
  hypotheses), (eq:midprime) = (F2) and (eq:momprime) = (F3) hold for every `n ≤ 2^L` and
  `|γ| ≤ η`, from P2 (`P2C C₂`).
* `propF_of_P2 : P2C C₂ → 0 ≤ C₂ → D5TheoremG.PropF C₂`: Proposition F — for every fixed
  `K₂ > 0` there is `L₁` with (F1)–(F4) for all `L ≥ L₁` — from P2 alone. (F4)'s
  `ψ(x) ≥ 0.9x` is Mathlib's prime number theorem; nothing else is assumed.
* `propFAt_210 : D5TheoremG.PropFAt C₂ 210` (the form Theorem G's assembly uses), and
  `theoremG_of_P2`: D5 Theorem G from P2 (`PublishedInputs.VinogradovDavenport`) alone.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.D5SmallFreq

open Finset Real ArithmeticFunction DigitSums Filter

/-! ## Bounds on the parameters in terms of `t = ln L` -/

theorem log_two_bounds : 0.69 < Real.log 2 ∧ Real.log 2 < 0.7 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

theorem mu_bounds {L : ℕ} (ht : 1 ≤ Real.log L) :
    Real.log L ^ 3 ≤ D5TheoremG.mu L ∧ (D5TheoremG.mu L : ℝ) ≤ 5 * Real.log L ^ 3 := by
  obtain ⟨h1, h2⟩ := log_two_bounds
  set t := Real.log L
  have hx : Real.logb 2 L = t / Real.log 2 := rfl
  have hle : t ≤ t / Real.log 2 := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hge : t / Real.log 2 ≤ 1.45 * t := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have ht0 : 0 ≤ t := by linarith
  constructor
  · refine le_trans ?_ (Nat.le_ceil _)
    rw [hx]; exact pow_le_pow_left₀ ht0 hle 3
  · have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Real.logb 2 L ^ 3 by rw [hx]; positivity)
    unfold D5TheoremG.mu
    have h3 : (t / Real.log 2) ^ 3 ≤ (1.45 * t) ^ 3 := pow_le_pow_left₀ (by positivity) hge 3
    rw [hx] at hc ⊢
    have h4 : (1 : ℝ) ≤ t ^ 3 := one_le_pow₀ ht
    have h5 : (1.45 * t) ^ 3 = 3.048625 * t ^ 3 := by ring
    linarith

theorem Kpar_bounds {K₂ : ℝ} {L : ℕ} (_ht : 0 ≤ Real.log L) :
    (4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 + 3) * Real.log L ≤ D5TheoremG.Kpar K₂ L ∧
      (D5TheoremG.Kpar K₂ L : ℝ) ≤ (4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 + 3) * Real.log L + 1 := by
  unfold D5TheoremG.Kpar
  refine ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩

theorem Hpar_bounds (L : ℕ) :
    (D5TheoremG.mu L : ℝ) / 4 * Real.log 2 ≤ Real.log (D5TheoremG.Hpar L) ∧
      Real.log (D5TheoremG.Hpar L) ≤ ((D5TheoremG.mu L : ℝ) / 4 + 1) * Real.log 2 ∧
      D5TheoremG.Hpar L ≤ 2 * (2 : ℝ) ^ ((D5TheoremG.mu L : ℝ) / 4) := by
  have hx : (0 : ℝ) ≤ (D5TheoremG.mu L : ℝ) / 4 := by positivity
  have hc1 := Nat.le_ceil ((D5TheoremG.mu L : ℝ) / 4)
  have hc2 := Nat.ceil_lt_add_one hx
  have hl : Real.log (D5TheoremG.Hpar L) = (⌈(D5TheoremG.mu L : ℝ) / 4⌉₊ : ℝ) * Real.log 2 := by
    unfold D5TheoremG.Hpar; rw [Real.log_pow]
  have h2 := log_two_bounds
  refine ⟨?_, ?_, ?_⟩
  · rw [hl]; exact mul_le_mul_of_nonneg_right hc1 (by linarith)
  · rw [hl]; exact mul_le_mul_of_nonneg_right hc2.le (by linarith)
  · unfold D5TheoremG.Hpar
    rw [← Real.rpow_natCast, show (2 : ℝ) * 2 ^ ((D5TheoremG.mu L : ℝ) / 4) =
      2 ^ ((D5TheoremG.mu L : ℝ) / 4 + 1) by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2.le

/-- `c_K = 4π²e²K₂² + 3`. -/
noncomputable def cK (K₂ : ℝ) : ℝ := 4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 + 3

/-- The constant of the `t²` term in `ln(K² Z^{2K} L⁵)`. -/
noncomputable def Cq (K₂ : ℝ) : ℝ := 6 * (cK K₂ + 1) + 5

theorem cK_pos (K₂ : ℝ) : 3 ≤ cK K₂ := by
  unfold cK; have : 0 ≤ 4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 := by positivity
  linarith

set_option maxHeartbeats 4000000 in
/-- **Proposition F for one `L`**: (F1)–(F4) hold for every `L` satisfying explicit "large `L`"
conditions (all of the form `t ≥ c`, `t^k ≤ c L`, `t^4 ≤ c √L`, `L ≥ c` with `t = ln L`, and the
prime number theorem bound of (F4)), given P2. This is where the paper's "(E0), (E1), (E4) hold
for all large `L`, for every fixed `K₂`" (Section 5.3) is proved. -/
theorem propF_at_L {C₂ K₂ : ℝ} {L : ℕ} (hP2 : P2C C₂) (hC : 0 ≤ C₂) (hK2 : 0 < K₂)
    (ht2 : 2 ≤ Real.log L)
    (htA : 1 / (2 * π ^ 2 * K₂ ^ 2) ≤ Real.log L)
    (htB : 4 * (cK K₂ + 1) / 0.34 ≤ Real.log L ^ 2)
    (htC : (Cq K₂ + 1) / 0.08 ≤ Real.log L)
    (hL1 : 20 * Real.log L ^ 3 ≤ L)
    (hL2 : 16 * K₂ ^ 2 * Real.log L ≤ L)
    (hL3 : 6 * π * Real.log L ^ 3 ≤ L)
    (hL4 : 24000 * π * K₂ ^ 2 * Real.log L ^ 4 ≤ Real.sqrt L)
    (hL5 : 3600 * C₂ + 1800 ≤ L)
    (hpsi : ∀ x : ℝ, (2 : ℝ) ^ L / 2 - 1 ≤ x → 0.9 * x ≤ Chebyshev.psi x) :
    D5TheoremG.F1 K₂ L ∧ D5TheoremG.F2 K₂ L ∧ D5TheoremG.F3 C₂ K₂ L ∧
      D5TheoremG.F4 C₂ K₂ L := by
  set t := Real.log L with htdef
  set μ := D5TheoremG.mu L with hμdef
  set η := D5TheoremG.eta K₂ L with hηdef
  set K := D5TheoremG.Kpar K₂ L with hKdef
  set Z := D5TheoremG.Zpar K₂ L with hZdef
  set ℓ := D5TheoremG.ell L with hℓdef
  obtain ⟨hl2a, hl2b⟩ := log_two_bounds
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hLr : (1800 : ℝ) ≤ L := by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 3600) hC]
  have hL0 : (0 : ℝ) < L := by linarith
  have ht3 : (8 : ℝ) ≤ t ^ 3 := by nlinarith
  obtain ⟨hμ1, hμ2⟩ := mu_bounds ht1
  have hμ8 : (8 : ℝ) ≤ μ := by linarith
  have h4μ : 4 * μ ≤ L := by
    have : (4 * μ : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hμ1' : 1 ≤ μ := by
    have : (1 : ℝ) ≤ μ := by linarith
    exact_mod_cast this
  have h2μ : 2 * μ < L := by omega
  -- `ℓ`
  have hℓR : (ℓ : ℝ) = L - 2 * μ := by
    rw [hℓdef, D5TheoremG.ell, Nat.cast_sub (by omega)]; push_cast; ring
  have hℓ1 : (L : ℝ) / 2 ≤ ℓ := by rw [hℓR]; linarith
  have hℓ2 : (ℓ : ℝ) ≤ L := by rw [hℓR]; have : (0 : ℝ) ≤ μ := Nat.cast_nonneg _; linarith
  have hℓpos : (0 : ℝ) < ℓ := by linarith
  have hℓnat : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ ℓ := by linarith
    exact_mod_cast this
  -- `η`
  have hη0 : 0 ≤ η := by rw [hηdef, D5TheoremG.eta]; positivity
  have hη2 : η ^ 2 = K₂ ^ 2 * (t / L) := by
    rw [hηdef, D5TheoremG.eta, mul_pow, Real.sq_sqrt (by positivity)]
  have hηq : η ≤ 1 / 4 := by
    have : η ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [hη2, mul_div_assoc', div_le_iff₀ hL0]; nlinarith
    nlinarith
  have hηlow : 1 / (2 * π * Real.sqrt ℓ) ≤ η := by
    have ha0 : 0 ≤ 1 / (2 * π * Real.sqrt ℓ) := by positivity
    rw [← pow_le_pow_iff_left₀ ha0 hη0 (two_ne_zero), hη2, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hℓpos.le, one_pow, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ 2 * π ^ 2 * K₂ ^ 2 * t := by
      rw [div_le_iff₀ (by positivity)] at htA; linarith
    have : K₂ ^ 2 * (t / L) * (2 ^ 2 * π ^ 2 * ℓ) =
        2 * π ^ 2 * K₂ ^ 2 * t * (2 * (ℓ : ℝ) / L) := by
      field_simp
    rw [this]
    have h2 : (1 : ℝ) ≤ 2 * (ℓ : ℝ) / L := by rw [le_div_iff₀ hL0]; linarith
    nlinarith
  -- `K`
  obtain ⟨hK1, hK2'⟩ := Kpar_bounds (K₂ := K₂) ht0
  rw [← hKdef] at hK1 hK2'
  have hcK := cK_pos K₂
  have hKlow : cK K₂ * t ≤ K := by unfold cK; exact hK1
  have hKc : (K : ℝ) ≤ (cK K₂ + 1) * t := by
    have e : (cK K₂ + 1) * t = (4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 + 3) * t + t := by
      unfold cK; ring
    linarith
  have h3t : 3 * t ≤ cK K₂ * t := mul_le_mul_of_nonneg_right hcK ht0
  have hK1R : (1 : ℝ) ≤ K := by linarith
  have hKnat : 1 ≤ K := by exact_mod_cast hK1R
  -- (M1)
  have hM1 : 4 * π ^ 2 * Real.exp 1 ^ 2 * (ℓ : ℕ) * η ^ 2 ≤ K ∧ 3 * t ≤ K := by
    constructor
    · have : (ℓ : ℝ) * η ^ 2 ≤ K₂ ^ 2 * t := by
        rw [hη2]
        calc (ℓ : ℝ) * (K₂ ^ 2 * (t / L)) ≤ L * (K₂ ^ 2 * (t / L)) := by gcongr
          _ = K₂ ^ 2 * t := by field_simp
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      calc 4 * π ^ 2 * Real.exp 1 ^ 2 * (ℓ : ℝ) * η ^ 2 =
          4 * π ^ 2 * Real.exp 1 ^ 2 * ((ℓ : ℝ) * η ^ 2) := by ring
        _ ≤ 4 * π ^ 2 * Real.exp 1 ^ 2 * (K₂ ^ 2 * t) := by gcongr
        _ ≤ cK K₂ * t := by
            unfold cK
            have e : (4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 + 3) * t =
                4 * π ^ 2 * Real.exp 1 ^ 2 * (K₂ ^ 2 * t) + 3 * t := by ring
            linarith
        _ ≤ K := hKlow
    · linarith
  -- `H`, `a*`
  obtain ⟨hH1, hH2, hH3⟩ := Hpar_bounds L
  rw [← hμdef] at hH1 hH2 hH3
  have hlogH : 1.38 ≤ Real.log (D5TheoremG.Hpar L) := by nlinarith
  have hast : 3 / 2 ≤ D5TheoremG.astar L := by
    unfold D5TheoremG.astar
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; nlinarith
  have hastU : D5TheoremG.astar L ≤ 6 * t ^ 3 := by
    unfold D5TheoremG.astar
    have h1 : 2 / π ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith
    have h2 : 0 ≤ 1 + Real.log (D5TheoremG.Hpar L) := by linarith
    calc 2 / π * (1 + Real.log (D5TheoremG.Hpar L)) ≤ 1 * (1 + Real.log (D5TheoremG.Hpar L)) := by
          gcongr
      _ ≤ 6 * t ^ 3 := by nlinarith
  -- `Z`
  have hZdef' : Z = 4 * π * ℓ * η * D5TheoremG.astar L := rfl
  have hZ1 : 1 ≤ Z := by
    have hlη : 1 ≤ (6 * π * ℓ * η) ^ 2 := by
      have : (6 * π * ℓ * η) ^ 2 = 36 * π ^ 2 * ((ℓ : ℝ) ^ 2 * η ^ 2) := by ring
      rw [this, hη2]
      have h1 : 1 ≤ 2 * π ^ 2 * K₂ ^ 2 * t := by
        rw [div_le_iff₀ (by positivity)] at htA; linarith
      have h3 : (ℓ : ℝ) ^ 2 * (K₂ ^ 2 * (t / L)) ≥ L / 4 * (K₂ ^ 2 * t) := by
        have : (ℓ : ℝ) ^ 2 ≥ (L / 2) ^ 2 := by nlinarith
        calc (ℓ : ℝ) ^ 2 * (K₂ ^ 2 * (t / L)) ≥ (L / 2) ^ 2 * (K₂ ^ 2 * (t / L)) := by gcongr
          _ = L / 4 * (K₂ ^ 2 * t) := by field_simp; ring
      nlinarith
    have hpos : 0 ≤ 6 * π * ℓ * η := by positivity
    have h6 : 1 ≤ 6 * π * ℓ * η := by nlinarith
    rw [hZdef']
    calc (1 : ℝ) ≤ 6 * π * ℓ * η := h6
      _ = 4 * π * ℓ * η * (3 / 2) := by ring
      _ ≤ 4 * π * ℓ * η * D5TheoremG.astar L := by gcongr
  have hZU : Z ≤ (L : ℝ) ^ 2 := by
    rw [hZdef']
    calc 4 * π * ℓ * η * D5TheoremG.astar L ≤ 4 * π * L * (1 / 4) * (6 * t ^ 3) := by gcongr
      _ = 6 * π * t ^ 3 * L := by ring
      _ ≤ L * L := by gcongr
      _ = (L : ℝ) ^ 2 := by ring
  have hZ0 : 0 < Z := by linarith
  have hlogZ : Real.log Z ≤ 2 * t := by
    have := Real.log_le_log hZ0 hZU
    rwa [Real.log_pow] at this
  have hlogZ0 : 0 ≤ Real.log Z := Real.log_nonneg hZ1
  -- the key quantity `Q = K² Z^{2K} L⁵ 2^{-μ/8} ≤ 1/L`
  have hK0 : (0 : ℝ) < K := by linarith
  have hQ : (K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 5 * (2 : ℝ) ^ (-(μ : ℝ) / 8) ≤ 1 / L := by
    have hKe : (K : ℝ) ^ 2 = Real.exp (2 * Real.log K) := by
      rw [show 2 * Real.log K = Real.log ((K : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
    have hZe : Z ^ (2 * K) = Real.exp (2 * K * Real.log Z) := by
      rw [show 2 * (K : ℝ) * Real.log Z = Real.log (Z ^ (2 * K)) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
    have hLe : (L : ℝ) ^ 5 = Real.exp (5 * t) := by
      rw [show 5 * t = Real.log ((L : ℝ) ^ 5) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
    have h2e : (2 : ℝ) ^ (-(μ : ℝ) / 8) = Real.exp (-((μ : ℝ) / 8 * Real.log 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
    rw [hKe, hZe, hLe, h2e, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have hlogK : Real.log K ≤ K := by linarith [Real.log_le_sub_one_of_pos hK0]
    have hKZ : (K : ℝ) * Real.log Z ≤ (cK K₂ + 1) * t * (2 * t) :=
      mul_le_mul hKc hlogZ hlogZ0 (by positivity)
    have hμl : t ^ 3 / 8 * 0.69 ≤ (μ : ℝ) / 8 * Real.log 2 := by
      have := mul_le_mul hμ1 hl2a.le (by norm_num) (Nat.cast_nonneg _)
      linarith
    have htt : t ≤ t ^ 2 := by nlinarith
    have hC1 : (Cq K₂ + 1) ≤ 0.08 * t := by
      rw [div_le_iff₀ (by norm_num)] at htC; linarith
    have hS : 2 * Real.log K + 2 * K * Real.log Z + 5 * t + -((μ : ℝ) / 8 * Real.log 2) ≤ -t := by
      have h1 : (Cq K₂ + 1) * t ^ 2 ≤ 0.08 * t * t ^ 2 := by
        have : (0 : ℝ) ≤ t ^ 2 := by positivity
        nlinarith
      unfold Cq at h1
      nlinarith
    calc Real.exp (2 * Real.log K + 2 * K * Real.log Z + 5 * t + -((μ : ℝ) / 8 * Real.log 2))
        ≤ Real.exp (-t) := Real.exp_le_exp.2 hS
      _ = 1 / L := by rw [Real.exp_neg, htdef, Real.exp_log hL0, one_div]
  have hQ0 : 0 ≤ (K : ℝ) ^ 2 * Z ^ (2 * K) := by positivity
  -- the frequency condition (from (E0): `16K < 2^{μ/2}`) and `P ≤ X^{1/5}`
  have hrp : ∀ a b : ℝ, (2 : ℝ) ^ (a + b) = 2 ^ a * 2 ^ b := fun a b => Real.rpow_add (by norm_num) a b
  have hR : (2 * ((K * Hn L * 2 ^ (D5TheoremG.lam0 L - μ) : ℕ) : ℝ)) * 2 ^ ((μ : ℝ) / 4) ≤
      2 ^ D5TheoremG.lam0 L := by
    have hlam : D5TheoremG.lam0 L = (D5TheoremG.lam0 L - μ) + μ := by
      unfold D5TheoremG.lam0; omega
    have h4K : 4 * (K : ℝ) ≤ 2 ^ ((μ : ℝ) / 2) := by
      have he : (2 : ℝ) ^ ((μ : ℝ) / 2) = Real.exp ((μ : ℝ) / 2 * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
      rw [he]
      have := Real.add_one_le_exp ((μ : ℝ) / 2 * Real.log 2)
      have h1 : 4 * (cK K₂ + 1) ≤ 0.34 * t ^ 2 := by
        rw [div_le_iff₀ (by norm_num)] at htB; linarith
      have h2 : 4 * (cK K₂ + 1) * t ≤ 0.34 * t ^ 3 := by nlinarith
      nlinarith
    have hμμ : (2 : ℝ) ^ ((μ : ℝ) / 4) * 2 ^ ((μ : ℝ) / 4) * 2 ^ ((μ : ℝ) / 2) = 2 ^ μ := by
      rw [← hrp, ← hrp, ← Real.rpow_natCast]; congr 1; ring
    push_cast
    rw [Hn_cast]
    conv_rhs => rw [hlam, pow_add]
    have hp0 : (0 : ℝ) ≤ 2 ^ (D5TheoremG.lam0 L - μ) := by positivity
    have hq0 : (0 : ℝ) ≤ 2 ^ ((μ : ℝ) / 4) := by positivity
    calc 2 * ((K : ℝ) * D5TheoremG.Hpar L * 2 ^ (D5TheoremG.lam0 L - μ)) * 2 ^ ((μ : ℝ) / 4)
        ≤ 2 * ((K : ℝ) * (2 * 2 ^ ((μ : ℝ) / 4)) * 2 ^ (D5TheoremG.lam0 L - μ)) *
            2 ^ ((μ : ℝ) / 4) := by gcongr
      _ = 2 ^ (D5TheoremG.lam0 L - μ) * ((4 * K) * (2 ^ ((μ : ℝ) / 4) * 2 ^ ((μ : ℝ) / 4))) := by
          ring
      _ ≤ 2 ^ (D5TheoremG.lam0 L - μ) * (2 ^ ((μ : ℝ) / 2) * (2 ^ ((μ : ℝ) / 4) *
            2 ^ ((μ : ℝ) / 4))) := by gcongr
      _ = 2 ^ (D5TheoremG.lam0 L - μ) * 2 ^ μ := by rw [← hμμ]; ring
  have hP : (2 : ℝ) ^ ((μ : ℝ) / 8) ≤ ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (μ : ℝ) ≤ L := by linarith
    linarith
  -- assemble
  have hsq : Real.sqrt L ≤ L := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hsq0 : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hsqsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
  refine ⟨F1_of hℓnat hηlow hηq, F2_of h2μ.le, F3_of hP2 hC hμ1' h2μ hR hP hKnat hM1
    ⟨hZ1, hast⟩, ?_, ?_, hpsi⟩
  · -- (E1)
    have hμ4 : (2 : ℝ) ^ (-(μ : ℝ) / 4) ≤ 2 ^ (-(μ : ℝ) / 8) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (0 : ℝ) ≤ μ := Nat.cast_nonneg _; linarith)
    have hL5' : (L : ℝ) ^ 5 ≥ 1 := one_le_pow₀ (by linarith)
    have hX : (K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 8) ≤ 1 / (L : ℝ) ^ 6 := by
      have : (K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 8) * (L : ℝ) ^ 5 ≤ 1 / L := by
        calc (K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 8) * (L : ℝ) ^ 5 =
            (K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 5 * (2 : ℝ) ^ (-(μ : ℝ) / 8) := by ring
          _ ≤ (1 : ℝ) / L := hQ
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hL0] at this
      calc (K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 8) * (L : ℝ) ^ 6 =
          (K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 8) * (L : ℝ) ^ 5 * L := by ring
        _ ≤ 1 := this
    -- three pieces, each `≤ 1/(300√L)`
    have p1 : 16 * π * η ^ 2 * μ ≤ 1 / (300 * Real.sqrt L) := by
      rw [hη2, le_div_iff₀ (by positivity)]
      have : 16 * π * (K₂ ^ 2 * (t / L)) * μ * (300 * Real.sqrt L) ≤
          16 * π * (K₂ ^ 2 * (t / L)) * (5 * t ^ 3) * (300 * Real.sqrt L) := by gcongr
      refine this.trans (le_of_eq_of_le (b := 24000 * π * K₂ ^ 2 * t ^ 4 * Real.sqrt L / L) ?_ ?_)
      · field_simp; ring
      · rw [div_le_one hL0]
        calc 24000 * π * K₂ ^ 2 * t ^ 4 * Real.sqrt L ≤ Real.sqrt L * Real.sqrt L := by gcongr
          _ = L := hsqsq
    have p2 : 2 * η * (4 * ((L : ℝ) ^ 3)⁻¹) ≤ 1 / (300 * Real.sqrt L) := by
      rw [le_div_iff₀ (by positivity)]
      have : 2 * η * (4 * ((L : ℝ) ^ 3)⁻¹) * (300 * Real.sqrt L) ≤
          2 * (1 / 4) * (4 * ((L : ℝ) ^ 3)⁻¹) * (300 * L) := by gcongr
      refine this.trans ?_
      rw [show 2 * (1 / 4 : ℝ) * (4 * ((L : ℝ) ^ 3)⁻¹) * (300 * L) = 600 / L ^ 2 by
        field_simp; ring, div_le_one (by positivity)]
      nlinarith
    have p3 : 2 * η * (12 * (K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 4)) ≤
        1 / (300 * Real.sqrt L) := by
      calc 2 * η * (12 * (K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 4))
          = 24 * η * ((K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 4)) := by ring
        _ ≤ 24 * (1 / 4) * ((K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 8)) := by
            have h := mul_le_mul_of_nonneg_left hμ4 hQ0
            have h0 : 0 ≤ (K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 4) := by positivity
            exact mul_le_mul (by linarith) h h0 (by norm_num)
        _ ≤ 24 * (1 / 4) * (1 / (L : ℝ) ^ 6) := by gcongr
        _ = 6 / (L : ℝ) ^ 6 := by ring
        _ ≤ 1 / (300 * Real.sqrt L) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (L : ℝ) ^ 6 ≥ 1800 * L := by
              have : (L : ℝ) ^ 5 ≥ 1800 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hLr 5)
              nlinarith
            nlinarith
    have e : 16 * π * η ^ 2 * μ + 2 * η * (4 * ((L : ℝ) ^ 3)⁻¹ +
        12 * (K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 4)) =
        16 * π * η ^ 2 * μ + 2 * η * (4 * ((L : ℝ) ^ 3)⁻¹) +
          2 * η * (12 * (K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 4)) := by ring
    rw [e, show 1 / (100 * Real.sqrt L) = 3 * (1 / (300 * Real.sqrt L)) by field_simp; norm_num]
    linarith
  · -- (E4)
    have : 72 * C₂ * η * (K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 4 * (2 : ℝ) ^ (-(μ : ℝ) / 8) =
        72 * C₂ * η * ((K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 5 * (2 : ℝ) ^ (-(μ : ℝ) / 8)) / L := by
      field_simp
    rw [this, div_le_div_iff₀ hL0 (by positivity)]
    have h1 : 72 * C₂ * η * ((K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 5 * (2 : ℝ) ^ (-(μ : ℝ) / 8)) ≤
        72 * C₂ * (1 / 4) * (1 / L) := by gcongr
    have h2 : 72 * C₂ * (1 / 4) * (1 / (L : ℝ)) * (200 * Real.sqrt L) ≤ 1 * L := by
      rw [show 72 * C₂ * (1 / 4) * (1 / (L : ℝ)) * (200 * Real.sqrt L) =
        3600 * C₂ * (Real.sqrt L / L) by field_simp; ring]
      have : Real.sqrt L / L ≤ 1 := by rw [div_le_one hL0]; exact hsq
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 200 * Real.sqrt L)]

/-- **D3 `prop:smallfreq`** (Proposition D3.14, primes at small frequencies, for every `n`):
for one `L` satisfying the conditions on the parameters that the proof uses (the paper assumes
"(E0) and (E4)"; the parts used are listed: `μ ≥ 1`, `2μ < L`, the frequency bound
`2KH2^{λ-μ}·2^{μ/4} ≤ 2^λ`, `P ≤ X^{1/5}`, `K ≥ 1`, (M1), (M2)), (eq:midprime) and
(eq:momprime) hold for every `n ≤ X` and `|γ| ≤ η`, given P2. -/
theorem prop_smallfreq {C₂ K₂ : ℝ} {L : ℕ} (hP2 : P2C C₂) (hC : 0 ≤ C₂)
    (hμ1 : 1 ≤ D5TheoremG.mu L) (hμL : 2 * D5TheoremG.mu L < L)
    (hR : (2 * ((D5TheoremG.Kpar K₂ L * Hn L * 2 ^ (D5TheoremG.lam0 L - D5TheoremG.mu L) : ℕ) : ℝ)) *
      2 ^ ((D5TheoremG.mu L : ℝ) / 4) ≤ 2 ^ D5TheoremG.lam0 L)
    (hP : (2 : ℝ) ^ ((D5TheoremG.mu L : ℝ) / 8) ≤ ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 5))
    (hK : 1 ≤ D5TheoremG.Kpar K₂ L)
    (hM1 : 4 * π ^ 2 * Real.exp 1 ^ 2 * (D5TheoremG.ell L : ℕ) * D5TheoremG.eta K₂ L ^ 2 ≤
      D5TheoremG.Kpar K₂ L ∧ 3 * Real.log L ≤ D5TheoremG.Kpar K₂ L)
    (hM2 : 1 ≤ D5TheoremG.Zpar K₂ L ∧ 3 / 2 ≤ D5TheoremG.astar L) :
    D5TheoremG.F2 K₂ L ∧ D5TheoremG.F3 C₂ K₂ L :=
  ⟨F2_of hμL.le, F3_of hP2 hC hμ1 hμL hR hP hK hM1 hM2⟩

/-! ## Proposition F for all large `L` -/

theorem ev_log_le (k : ℕ) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ L : ℕ in atTop, Real.log L ^ k ≤ c * (L : ℝ) ^ s := by
  have h := eventually_le_of_tendsto_zero (tendsto_logrpow_div_rpow (k : ℝ) hs) hc
  filter_upwards [h, eventually_ge_atTop 1] with L hL hL1
  have hL0 : (0 : ℝ) < (L : ℝ) ^ s := Real.rpow_pos_of_pos (by exact_mod_cast hL1) s
  rw [Real.rpow_natCast, div_le_iff₀ hL0] at hL
  exact hL

theorem ev_log_ge (c : ℝ) : ∀ᶠ L : ℕ in atTop, c ≤ Real.log L :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

/-- `ψ(x) ≥ 0.9 x` for large `x` (the prime number theorem, proved in Mathlib). -/
theorem psi_ge_09 : ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → 0.9 * x ≤ Chebyshev.psi x := by
  have h1 : ∀ᶠ x in atTop, 0.9 < Chebyshev.psi x / x :=
    (tendsto_order.1 Chebyshev.tendsto_psi_div_atTop).1 0.9 (by norm_num)
  obtain ⟨X₀, hX⟩ := eventually_atTop.1 (h1.and (eventually_gt_atTop 0))
  refine ⟨X₀, fun x hx => ?_⟩
  obtain ⟨h, hpos⟩ := hX x hx
  rw [lt_div_iff₀ hpos] at h
  linarith

/-- **Proposition F** (D5 §5.2, quoted from IIb / D3 `prop:smallfreq`; §5.3: any fixed
`K₂ > 0`), in the exact form of `D5TheoremG.PropF`: for every `K₂ > 0` there is `L₁` such that
(F1)–(F4) hold for all `L ≥ L₁`. Hypotheses: P2 with the constant `C₂ ≥ 0` only. -/
theorem propF_of_P2 {C₂ : ℝ} (hP2 : P2C C₂) (hC : 0 ≤ C₂) : D5TheoremG.PropF C₂ := by
  intro K₂ hK2
  obtain ⟨X₀, hX₀⟩ := psi_ge_09
  have hpow : Tendsto (fun L : ℕ => (2 : ℝ) ^ L / 2 - 1) atTop atTop := by
    have := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    exact tendsto_atTop_add_const_right _ (-1)
      (this.atTop_div_const (by norm_num : (0 : ℝ) < 2)) |>.congr fun L => by ring
  have hK2' : 0 < K₂ ^ 2 := by positivity
  have ev := (ev_log_ge 2).and ((ev_log_ge (1 / (2 * π ^ 2 * K₂ ^ 2))).and
    ((ev_log_ge (max 1 (4 * (cK K₂ + 1) / 0.34))).and ((ev_log_ge ((Cq K₂ + 1) / 0.08)).and
    ((ev_log_le 3 (s := 1) one_pos (by norm_num : (0 : ℝ) < 1 / 20)).and
    ((ev_log_le 1 (s := 1) one_pos (by positivity : (0 : ℝ) < 1 / (16 * K₂ ^ 2))).and
    ((ev_log_le 3 (s := 1) one_pos (by positivity : (0 : ℝ) < 1 / (6 * π))).and
    ((ev_log_le 4 (s := 1 / 2) (by norm_num) (by positivity : (0 : ℝ) < 1 / (24000 * π * K₂ ^ 2))).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (3600 * C₂ + 1800)).and
    (hpow.eventually_ge_atTop X₀)))))))))
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 ev
  refine ⟨L₁, fun L hL => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hL₁ L hL
  have hLpos : (0 : ℝ) < L := by
    have : (0 : ℝ) ≤ 3600 * C₂ := by positivity
    linarith
  rw [Real.rpow_one] at e5 e6 e7
  rw [← Real.sqrt_eq_rpow] at e8
  refine propF_at_L hP2 hC hK2 e1 e2 ?_ e4 ?_ ?_ ?_ ?_ e9 (fun x hx => hX₀ x (e10.trans hx))
  · have h1 := le_max_left 1 (4 * (cK K₂ + 1) / 0.34)
    have h2 := le_max_right 1 (4 * (cK K₂ + 1) / 0.34)
    nlinarith
  · rw [mul_comm, ← le_div_iff₀ (by norm_num), div_eq_mul_inv]; linarith [e5]
  · rw [pow_one] at e6
    have : 16 * K₂ ^ 2 * Real.log L = (16 * K₂ ^ 2) * Real.log L := rfl
    have h := mul_le_mul_of_nonneg_left e6 (by positivity : (0 : ℝ) ≤ 16 * K₂ ^ 2)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h
    exact h
  · have h := mul_le_mul_of_nonneg_left e7 (by positivity : (0 : ℝ) ≤ 6 * π)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h
    exact h
  · have h := mul_le_mul_of_nonneg_left e8 (by positivity : (0 : ℝ) ≤ 24000 * π * K₂ ^ 2)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h
    linarith

/-- **Proposition F with `K₂ = 210`** (D5 §5.3), the form used by Theorem G's assembly
(`D5TheoremG.theoremG_of_PropFAt`). -/
theorem propFAt_210 {C₂ : ℝ} (hP2 : P2C C₂) (hC : 0 ≤ C₂) : D5TheoremG.PropFAt C₂ 210 :=
  propF_of_P2 hP2 hC 210 (by norm_num)

/-- Proposition F from the published input as stated in `PublishedInputs` (Vinogradov's estimate,
Davenport Ch. 25): there is a constant `C₂` (the constant of P2) with `PropF C₂`. -/
theorem propF_of_Vinogradov (h : PublishedInputs.VinogradovDavenport) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ P2C C₂ ∧ D5TheoremG.PropF C₂ := by
  obtain ⟨C, hC⟩ := h
  have hP : P2C (max C 0) := by
    intro α a q hq hco happ N hN
    refine (hC α a q hq hco happ N hN).trans ?_
    have hs := PublishedInputs.vino_shape_nonneg (x := N) (by linarith) q
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hs
  exact ⟨max C 0, le_max_right _ _, hP, propF_of_P2 hP (le_max_right _ _)⟩

/-- **D5 Theorem G** from P2 (`PublishedInputs.VinogradovDavenport`) alone, through
`propFAt_210` and `D5TheoremG.theoremG_of_PropFAt` (which uses Proposition B, a theorem now
that Theorem U* is proved). -/
theorem theoremG_of_Vinogradov (h : PublishedInputs.VinogradovDavenport) : D5TheoremG.TheoremG := by
  obtain ⟨C₂, hC, hP, hF⟩ := propF_of_Vinogradov h
  exact D5TheoremG.theoremG_of_PropFAt (hF 210 (by norm_num))

end DigitSums.D5SmallFreq

#print axioms DigitSums.D5SmallFreq.prop_smallfreq
#print axioms DigitSums.D5SmallFreq.propF_at_L
#print axioms DigitSums.D5SmallFreq.propF_of_P2
#print axioms DigitSums.D5SmallFreq.propFAt_210
#print axioms DigitSums.D5SmallFreq.propF_of_Vinogradov
#print axioms DigitSums.D5SmallFreq.theoremG_of_Vinogradov
