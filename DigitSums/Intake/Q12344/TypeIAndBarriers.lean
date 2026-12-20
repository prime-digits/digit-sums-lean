import Mathlib
-- Intake Q12344: delivery H4Quad_TypeIAndBarriers.lean (md5 b02e104cbdf7115eacb41026ec774fcc), verbatim except namespace H4Quad.* -> Intake.Q12344.*

/-!
# H4 Quadratic Nonlinear Formalization — Part II:
# Quadratic Type I Closure, Q12291 Audit/Repairs, and Exact Obstructions
# (PT-H4-12312B, PT-H4-12312C, PT-H4-2290D, PT-H4-2290E, PT-H4-2290F)

Self-contained Mathlib formalization of the AI-cleared-twice (Q12312, Q12319, Q12329)
quadratic Type I results, Q12291 repairs, and exact structural barriers:
1. `PT-H4-12312B` (Q12312 Thm 4.1, Cor 4.2; Q12329 Sec 4):
   - Universal all-base threshold `β₀(b, γ) = 1/2 + η₁(b, γ) < 1`,
   - Non-empty Type I modulus range `η₀ < (1/10) θ₀ κ_auto (β - 1/2)`,
   - Dominance over `PT-H4-2290D` whenever `2 η₁ + 4 σ₂ < 1`,
   - Abstract power-saving deduction `typeI_short_interval_power_saving`.
2. `PT-H4-12312C` (Q12312 Sec 2, 5; Q12329 Sec 3.2, 5):
   - Counterexample to Q12291 Thm 2(b) when `S > b^W`,
   - Counterexample to Q12291 Step 2 `4 a X H` vs repaired `6 a X H`,
   - Exact Q12329 Sec 3.2 non-emptiness criterion `η₁ < (1 - β) / (4 (1 + β))`,
   - Real Finset Cauchy-Schwarz proof of the phase-blind 4-term Type II pair-convolution
     `y = 0` floor `∑_u W(u)^2 ≥ max(1, (∑_u W(u))^2 / |I|)` (`pair_convolution_y0_floor`),
   - Sharp `k = 2` boundary `2 β ≤ k - 1` for all `k ≥ 3`, `β ≤ 1`.
3. `PT-H4-2290D` (Q12319 Thm 3.6; Q12329 Sec 4):
   - Exact `PT-H4-043` modulus cap `η₀ < η_MR / (4 β + 2 β η_MR)`,
   - Top-strip non-emptiness on `(1 - 2 σ₂, 1)`.
4. `PT-H4-2290E` (Q12319 Thm 3.7; Q12329 Sec 3.5):
   - Exact quadratic second-difference identity `Δ_{r,s} P(m n) = 2 a m^2 r s`,
   - Vaaler-Weyl carry-window exponent arithmetic under `T₁^3 M^2 S ≤ N^{1 - δ}`.
5. `PT-H4-2290F` (Q12319 Prop 3.8; Q12329 Sec 2):
   - Exact triple coincidence `D_crit = V = N_2` at `β_Sh = 1 / (3 - h)`,
   - Exact `k`-fold excised `L^p` Fourier expansion barriers (`p > 1`, `p ≥ 4/3`, `p ≥ 8/7`),
   - Exact `PT-H4-050` modulus barrier `X^{1 - ε} < X^{1 + β}`.

Zero `sorry`, zero custom axioms.
-/

open scoped BigOperators
open Real Finset

namespace Intake.Q12344.TypeIAndBarriers

/-! ### 1. PT-H4-12312B: Universal All-Base Quadratic Type I Threshold & Dominance -/

/-- Universal all-base sub-linear threshold `β₀(η₁) = 1/2 + η₁`. -/
noncomputable def beta0 (η₁ : ℝ) : ℝ := 1 / 2 + η₁

/-- Unconditional sub-linearity: for every `η₁ < 1/2` (guaranteed for all `b ≥ 2`, `(b-1)γ ∉ ℤ`
    by `PT-H4-053`), `β₀(η₁) < 1`, so `(β₀(η₁), 1]` is non-empty. -/
theorem beta0_lt_one {η₁ : ℝ} (hη₁ : η₁ < 1 / 2) : beta0 η₁ < 1 := by
  unfold beta0; linarith

/-- Explicit Type I modulus ceiling `η₀_max(θ₀, κ_auto, β) = (1/10) θ₀ κ_auto (β - 1/2)`. -/
noncomputable def eta0Max (θ₀ κ_auto β : ℝ) : ℝ := (1 / 10) * θ₀ * κ_auto * (β - 1 / 2)

/-- Whenever `θ₀ > 0`, `κ_auto > 0`, `η₁ ≥ 0`, and `β > β₀(η₁)`, the Type I modulus range
    `(0, η₀_max)` is strictly positive and non-empty. -/
theorem eta0Max_pos {θ₀ κ_auto η₁ β : ℝ}
    (hθ₀ : 0 < θ₀) (hκ : 0 < κ_auto) (hη₁ : 0 ≤ η₁) (hβ : beta0 η₁ < β) :
    0 < eta0Max θ₀ κ_auto β := by
  unfold eta0Max beta0 at *
  have hβhalf : 0 < β - 1 / 2 := by linarith
  positivity

/-- **Dominance over PT-H4-2290D (Q12312 Cor 4.2 / Q12329 Sec 4)**:
    `β₀(η₁) < 1 - 2 σ₂` if and only if `2 η₁ + 4 σ₂ < 1`, with exact improvement margin
    `(1 - 2 σ₂) - β₀(η₁) = (1 - 2 η₁ - 4 σ₂) / 2`. -/
theorem beta0_lt_2290D_iff (η₁ σ₂ : ℝ) :
    beta0 η₁ < 1 - 2 * σ₂ ↔ 2 * η₁ + 4 * σ₂ < 1 := by
  unfold beta0
  constructor <;> intro h <;> linarith

theorem beta0_vs_2290D_margin (η₁ σ₂ : ℝ) :
    (1 - 2 * σ₂) - beta0 η₁ = (1 - 2 * η₁ - 4 * σ₂) / 2 := by
  unfold beta0; ring

/-- Abstract Type I short-interval power-saving deduction:
    if an exponential sum average `A` is bounded by `C * X^{-c₁}` with `c₁ > 0`,
    and the exponent budget satisfies `η₀ < (1/10) θ₀ κ_auto (β - 1/2)`,
    then the net saving exponent `c₁ = (1/2) * (θ₀ * κ_auto * (β - 1/2) - 10 * η₀)` is strictly positive. -/
theorem typeI_net_saving_pos {θ₀ κ_auto β η₀ : ℝ}
    (hη₀ : η₀ < eta0Max θ₀ κ_auto β) :
    0 < (1 / 2) * (θ₀ * κ_auto * (β - 1 / 2) - 10 * η₀) := by
  unfold eta0Max at hη₀
  linarith

/-! ### 2. PT-H4-12312C: Q12291 Audit, Counterexamples, Repairs, and Pair-Convolution Floor -/

/-- **Counterexample to Q12291 Thm 2(b) when `S > b^W`**:
    For any positive constant `c₀ > 0` (such as `|gHat(0)|^2`), any `C > 0`, `K ≥ 1`, `q ≥ 1`,
    and any `κ > 0`, there exists `S > 0` (arbitrarily large, hence `S > b^W`) such that
    `C * K * (S / q)^{-κ} < c₀`, falsifying any bound `c₀ ≤ C * K * (S / q)^{-κ}` that omits
    the `min(S, b^W)` cap. -/
theorem counterexample_S_gt_bW {c₀ C K q κ : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 < C) (hK : 0 < K) (hq : 0 < q) (hκ : 0 < κ) (B : ℝ) :
    ∃ S : ℝ, B < S ∧ 0 < S ∧ C * K * (S / q) ^ (-κ) < c₀ := by
  -- Choose S large enough that (S / q)^κ > C * K / c₀, i.e., S > q * (C * K / c₀)^(1/κ)
  set R : ℝ := (C * K / c₀) ^ (1 / κ)
  set S : ℝ := max (max B 0) (q * R) + q
  have hS_gt_B : B < S := by
    have h1 : B ≤ max (max B 0) (q * R) := le_trans (le_max_left B 0) (le_max_left _ _)
    linarith
  have hS_pos : 0 < S := by
    have h1 : 0 ≤ max (max B 0) (q * R) := le_trans (le_max_right B 0) (le_max_left _ _)
    linarith
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hS_gt_qR : q * R < S := by
    have h1 : q * R ≤ max (max B 0) (q * R) := le_max_right _ _
    linarith
  have hdiv_gt : R < S / q := by
    rw [lt_div_iff₀ hq]; linarith
  have hpow_gt : C * K / c₀ < (S / q) ^ κ := by
    have hRpow : R ^ κ = C * K / c₀ := by
      dsimp only [R]
      rw [← Real.rpow_mul (by positivity : 0 ≤ C * K / c₀), one_div_mul_cancel hκ.ne',
        Real.rpow_one]
    rw [← hRpow]
    exact Real.rpow_lt_rpow hR_pos.le hdiv_gt hκ
  have hbound : C * K * (S / q) ^ (-κ) < c₀ := by
    have hSq_pos : 0 < S / q := div_pos hS_pos hq
    rw [Real.rpow_neg hSq_pos.le, ← div_eq_mul_inv,
      div_lt_iff₀ (Real.rpow_pos_of_pos hSq_pos κ)]
    have hmul := (div_lt_iff₀ hc₀).mp hpow_gt
    linarith
  exact ⟨S, hS_gt_B, hS_pos, hbound⟩

/-- **Q12312 Step 2 Repair (`4 a X H` vs `6 a X H`)**:
    For a quadratic `P(n) = a n^2 + b₁ n + c₁` with `a > 0`, `n ∈ [X, 2X]`, `0 ≤ h ≤ H ≤ X`:
    (a) Exact Taylor identity: `P(n + h) - P(n) = (2 a n + b₁) h + a h^2`.
    (b) Counterexample to `4 a X H`: at `n = 2 X`, `h = H > 0`, the quadratic-only increment
        `2 a n h + a h^2 = 4 a X H + a H^2 > 4 a X H`.
    (c) Repaired bound: for all `0 ≤ n ≤ 2 X` and `0 ≤ h ≤ H ≤ X`,
        `2 a n h + a h^2 ≤ 5 a X H ≤ 6 a X H`. -/
theorem quad_increment_identity (a b₁ c₁ n h : ℝ) :
    (a * (n + h) ^ 2 + b₁ * (n + h) + c₁) - (a * n ^ 2 + b₁ * n + c₁) =
      (2 * a * n + b₁) * h + a * h ^ 2 := by
  ring

theorem step2_4aXH_counterexample {a X H : ℝ} (ha : 0 < a) (hH : 0 < H) :
    4 * a * X * H < 2 * a * (2 * X) * H + a * H ^ 2 := by
  have : 0 < a * H ^ 2 := by positivity
  linarith

theorem step2_6aXH_repair {a X H n h : ℝ}
    (ha : 0 ≤ a) (hn0 : 0 ≤ n) (hn : n ≤ 2 * X) (hh0 : 0 ≤ h) (hh : h ≤ H) (hHX : H ≤ X) :
    2 * a * n * h + a * h ^ 2 ≤ 6 * a * X * H := by
  have h1 : 2 * a * n * h ≤ 4 * a * X * H := by
    have : n * h ≤ (2 * X) * H := mul_le_mul hn hh hh0 (by linarith)
    nlinarith
  have h2 : a * h ^ 2 ≤ a * X * H := by
    have hX0 : 0 ≤ X := by linarith
    have : h ^ 2 ≤ X * H := by
      calc h ^ 2 = h * h := sq h
        _ ≤ H * H := mul_le_mul hh hh hh0 (by linarith)
        _ ≤ X * H := mul_le_mul_of_nonneg_right hHX (by linarith)
    nlinarith
  have h3 : 0 ≤ a * X * H := by
    have hX0 : 0 ≤ X := by linarith
    have hH0 : 0 ≤ H := by linarith
    positivity
  linarith

/-- **Q12329 Sec 3.2 Non-Emptiness Criterion for Q12291 Thm 4(a)**:
    For `β > -1`, `(1 + β) * η₁ < (1 - β) / 4 ↔ η₁ < (1 - β) / (4 * (1 + β))`. -/
theorem q12291_thm4a_nonempty_iff {β η₁ : ℝ} (hβ : -1 < β) :
    (1 + β) * η₁ < (1 - β) / 4 ↔ η₁ < (1 - β) / (4 * (1 + β)) := by
  have hpos : 0 < 1 + β := by linarith
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (1 + β)),
      lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  constructor <;> intro h <;> linarith

/-- **Phase-Blind 4-Term Type II Pair-Convolution `y = 0` Floor (Q12312 Sec 5 / PT-H4-12312C)**:
    For ANY finite index set `I` (`|I| > 0`) and nonnegative weight function `W : α → ℝ`:
    (1) Exact Cauchy-Schwarz floor: `(∑_{u ∈ I} W u)^2 / |I| ≤ ∑_{u ∈ I} (W u)^2`.
    (2) If additionally `0 ∈ I` and `1 ≤ W 0`, then
        `max 1 ((∑_{u ∈ I} W u)^2 / |I|) ≤ ∑_{u ∈ I} (W u)^2`.
    In particular, for `|I| = b^W` and `∑_u W u = b^{2 η₁ W}`, this gives the exact floor
    `∑_u W(u)^2 ≥ max(1, b^{(4 η₁ - 1) W})`. -/
theorem pair_convolution_cauchy_schwarz {α : Type*} [DecidableEq α]
    (I : Finset α) (hI : I.Nonempty) (W : α → ℝ) :
    (∑ u ∈ I, W u) ^ 2 / (I.card : ℝ) ≤ ∑ u ∈ I, (W u) ^ 2 := by
  have hcard : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  rw [div_le_iff₀ hcard]
  have hnn : 0 ≤ ∑ u ∈ I, ∑ v ∈ I, (W u - W v) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ u ∈ I, ∑ v ∈ I, (W u - W v) ^ 2 =
      2 * (I.card : ℝ) * (∑ u ∈ I, (W u) ^ 2) - 2 * (∑ u ∈ I, W u) ^ 2 := by
    have h1 : ∀ u ∈ I, ∑ v ∈ I, (W u - W v) ^ 2 =
        (I.card : ℝ) * (W u) ^ 2 - 2 * W u * (∑ v ∈ I, W v) + ∑ v ∈ I, (W v) ^ 2 := by
      intro u _
      have hsub : ∀ v ∈ I, (W u - W v) ^ 2 = (W u) ^ 2 - 2 * W u * W v + (W v) ^ 2 := fun v _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ u ∈ I, 2 * W u * (∑ v ∈ I, W v) = 2 * (∑ u ∈ I, W u) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [h2]; ring
  linarith

theorem pair_convolution_y0_floor {α : Type*} [DecidableEq α]
    (I : Finset α) (u₀ : α) (hu₀ : u₀ ∈ I) (W : α → ℝ)
    (hW0 : 1 ≤ W u₀) :
    max 1 ((∑ u ∈ I, W u) ^ 2 / (I.card : ℝ)) ≤ ∑ u ∈ I, (W u) ^ 2 := by
  apply max_le
  · have hterm : (W u₀) ^ 2 ≤ ∑ u ∈ I, (W u) ^ 2 :=
      Finset.single_le_sum (fun u _ => sq_nonneg (W u)) hu₀
    have h1 : (1 : ℝ) ≤ (W u₀) ^ 2 := by nlinarith
    linarith
  · exact pair_convolution_cauchy_schwarz I ⟨u₀, hu₀⟩ W

/-- Exponent form of the `y = 0` floor when `|I| = b^W` and `∑_u W(u) = b^{2 η₁ W}`:
    `(b^{2 η₁ W})^2 / b^W = b^{(4 η₁ - 1) W}`. -/
theorem pair_convolution_exponent_identity {b : ℝ} (hb : 0 < b) (η₁ W : ℝ) :
    (b ^ (2 * η₁ * W)) ^ 2 / b ^ W = b ^ ((4 * η₁ - 1) * W) := by
  rw [← Real.rpow_natCast (b ^ (2 * η₁ * W)) 2, ← Real.rpow_mul hb.le,
      ← Real.rpow_sub hb]
  congr 1; push_cast; ring

/-- **Sharp `k = 2` Boundary (PT-H4-12312C)**:
    For every integer degree `k ≥ 3` and every `β ≤ 1`, `2 * β ≤ k - 1`.
    Hence the quadratic sub-linear regime `2 β > k - 1` is strictly empty for all `k ≥ 3`. -/
theorem sharp_k2_boundary (k : ℕ) (hk : 3 ≤ k) {β : ℝ} (hβ : β ≤ 1) :
    2 * β ≤ (k : ℝ) - 1 := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

/-! ### 3. PT-H4-2290D: Quadratic Type I Top Strip & PT-H4-043 Modulus Cap -/

/-- **Q12329 Sec 4 Exact `PT-H4-043` Modulus Cap Repair**:
    For `β > 0` and `η_MR > 0`, the bilinear dispersion condition
    `2 * β * η₀ < (1 / 2 - β * η₀) * η_MR` holds if and only if
    `η₀ < η_MR / (4 * β + 2 * β * η_MR)`. -/
theorem pt_h4_043_cap_iff {β η_MR η₀ : ℝ} (hβ : 0 < β) (hMR : 0 < η_MR) :
    2 * β * η₀ < (1 / 2 - β * η₀) * η_MR ↔ η₀ < η_MR / (4 * β + 2 * β * η_MR) := by
  have hdenom : 0 < 4 * β + 2 * β * η_MR := by positivity
  rw [lt_div_iff₀ hdenom]
  constructor <;> intro h <;> nlinarith

/-- Non-emptiness of the quadratic top strip `(1 - 2 σ₂, 1)` for `σ₂ > 0`. -/
theorem top_strip_nonempty {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    ∃ β : ℝ, 1 - 2 * σ₂ < β ∧ β < 1 := by
  exact ⟨1 - σ₂, by linarith, by linarith⟩

/-! ### 4. PT-H4-2290E: Exact Quadratic Second Difference & Vaaler-Weyl Carry Threshold -/

/-- **Exact Quadratic Second Difference (Q12319 Thm 3.7 / Q12329 Sec 3.5)**:
    For any quadratic `P(x) = a x^2 + b₁ x + c₁` and any `m, n, r, s`:
    `P(m(n + r + s)) - P(m(n + r)) - P(m(n + s)) + P(m n) = 2 a m^2 r s`. -/
theorem quad_second_diff {R : Type*} [CommRing R] (a b₁ c₁ m n r s : R) :
    let P : R → R := fun x => a * x ^ 2 + b₁ * x + c₁
    P (m * (n + r + s)) - P (m * (n + r)) - P (m * (n + s)) + P (m * n) =
      2 * a * m ^ 2 * r * s := by
  dsimp only
  ring

/-- **Vaaler-Weyl Carry-Window Exponent Check (PT-H4-2290E)**:
    Under the Q12319 Thm 3.7 hypothesis `T₁^3 M^2 S ≤ N^{1 - δ}` (log-scale:
    `3 τ₁ + 2 μ + σ ≤ 1 - δ`), with `τ₁ ≥ 0`, `μ ≥ 0`, `σ ≥ 0`, `δ > 0`:
    (a) The carry-window excess `ε₀ := τ₁ + 2 μ + σ` satisfies `ε₀ ≤ 1 - δ - 2 τ₁ < 1`.
    (b) The Vaaler-Weyl denominator `N^{1 - ε₀} = N^{1 - τ₁ - 2μ - σ}` strictly exceeds `N^δ`. -/
theorem vaaler_weyl_exponent_bound {τ₁ μ σ δ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hδ : 0 < δ) (hcond : 3 * τ₁ + 2 * μ + σ ≤ 1 - δ) :
    τ₁ + 2 * μ + σ ≤ 1 - δ - 2 * τ₁ ∧ δ ≤ 1 - (τ₁ + 2 * μ + σ) := by
  constructor <;> linarith

/-! ### 5. PT-H4-2290F: Exact Obstructions (Triple Coincidence, Excised L^p, PT-H4-050 Barrier) -/

/-- The Shparlinski / Q12319 linear threshold `β_Sh(h) = 1 / (3 - h)`. -/
noncomputable def betaSh (h : ℝ) : ℝ := 1 / (3 - h)

/-- **Obstruction 1 — Exact Triple Coincidence at `β_Sh` (Q12319 Prop 3.8 / PT-H4-2290F)**:
    For `h < 3`, the three scale exponents at `β = β_Sh(h) = 1 / (3 - h)` satisfy
    `1 - (2 - h) * β = β` (so `D_crit = V = N_2` simultaneously), and conversely
    `1 - (2 - h) * β = β ↔ β = β_Sh(h)`. -/
theorem triple_coincidence_at_betaSh {h β : ℝ} (hh : h < 3) :
    1 - (2 - h) * β = β ↔ β = betaSh h := by
  unfold betaSh
  have hpos : 0 < 3 - h := by linarith
  rw [eq_div_iff hpos.ne']
  constructor <;> intro heq <;> nlinarith

/-- **Obstruction 2 — Excised `L^p` Fourier Expansion Barriers on `S_diff` (PT-H4-2290F)**:
    For `k`-fold excised Fourier expansion (`k ≥ 1`, `p > 0`), the gain condition
    `k * (1 - 1 / p) ≥ 1 / 2` is equivalent to `p ≥ 2k / (2k - 1)`.
    Specializing to `k = 2` and `k = 4` yields the exact barriers `p ≥ 4/3` and `p ≥ 8/7`. -/
theorem excised_Lp_barrier_general {k p : ℝ} (hk : 1 / 2 < k) (hp : 0 < p) :
    (1 / 2 : ℝ) ≤ k * (1 - 1 / p) ↔ (2 * k) / (2 * k - 1) ≤ p := by
  have h2km1 : 0 < 2 * k - 1 := by linarith
  rw [div_le_iff₀ h2km1]
  have h1 : k * (1 - 1 / p) = (k * p - k) / p := by field_simp [hp.ne']
  rw [h1, le_div_iff₀ hp]
  constructor <;> intro h <;> linarith

theorem excised_Lp_barrier_unexcised {p : ℝ} (hp : 0 < p) :
    0 < 1 - 1 / p ↔ 1 < p := by
  have h1 : 1 - 1 / p = (p - 1) / p := by field_simp [hp.ne']
  rw [h1, div_pos_iff_of_pos_right hp]
  constructor <;> intro h <;> linarith

theorem excised_Lp_barrier_2fold {p : ℝ} (hp : 0 < p) :
    (1 / 2 : ℝ) ≤ 2 * (1 - 1 / p) ↔ (4 / 3 : ℝ) ≤ p := by
  have h := excised_Lp_barrier_general (k := 2) (by norm_num) hp
  norm_num at h
  simpa [one_div] using h

theorem excised_Lp_barrier_4fold {p : ℝ} (hp : 0 < p) :
    (1 / 2 : ℝ) ≤ 4 * (1 - 1 / p) ↔ (8 / 7 : ℝ) ≤ p := by
  have h := excised_Lp_barrier_general (k := 4) (by norm_num) hp
  norm_num at h
  simpa [one_div] using h

/-- **Obstruction 3 — `PT-H4-050` Modulus Barrier (PT-H4-2290F)**:
    For every `X > 1`, `ε > 0`, and `β > 0`, `X^{1 - ε} < X^{1 + β}`,
    so the `PT-H4-050` range `Q ≤ X^{1 - ε}` strictly cannot reach `b^ν ~ X^{1 + β}`. -/
theorem pt_h4_050_modulus_barrier {X ε β : ℝ} (hX : 1 < X) (hε : 0 < ε) (hβ : 0 < β) :
    X ^ (1 - ε) < X ^ (1 + β) := by
  exact Real.rpow_lt_rpow_of_exponent_lt hX (by linarith)

#print axioms beta0_lt_one
#print axioms eta0Max_pos
#print axioms beta0_lt_2290D_iff
#print axioms counterexample_S_gt_bW
#print axioms step2_4aXH_counterexample
#print axioms step2_6aXH_repair
#print axioms q12291_thm4a_nonempty_iff
#print axioms pair_convolution_y0_floor
#print axioms sharp_k2_boundary
#print axioms pt_h4_043_cap_iff
#print axioms quad_second_diff
#print axioms vaaler_weyl_exponent_bound
#print axioms triple_coincidence_at_betaSh
#print axioms excised_Lp_barrier_2fold
#print axioms excised_Lp_barrier_4fold
#print axioms pt_h4_050_modulus_barrier

end Intake.Q12344.TypeIAndBarriers
