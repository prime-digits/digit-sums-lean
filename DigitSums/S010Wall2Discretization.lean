import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# S010 Wall #2 — Exact Discretization Lemma & Core Structural Lemmas

Formalizes the core algebraic and discretization ingredients of the S010 Wall #2
campaign (`Theorem W2-UNCOND`, `Theorem P5`, `Route 1` curved identity, and
`Theorem W2-JPR` at `p = 3/2`):

1. `exact_discretization_equal_floor`: For `b₁, b₂ ≥ 1`, `k₁, k₂ : ℕ`, `λ = b₂^k₂ / b₁^k₁`,
   and `x ∈ [0, 1)`, setting `y = x / λ` gives `⌊(b₂^k₂ : ℝ) * y⌋ = ⌊(b₁^k₁ : ℝ) * x⌋`,
   with `0 ≤ ⌊(b₁^k₁ : ℝ) * x⌋ < b₁^k₁`.
2. `rescaling_lambda_bounds` & `uniform_maxgap_interleaving`: Under
   `b₁^k₁ ≤ b₂^k₂ < b₂ * b₁^k₁`, `1 ≤ λ < b₂`, and any gap bound `g < (b₂ : ℝ)⁻¹`
   satisfies `λ * g < 1` uniformly in `λ`.
3. `greedy_dyadic_drop_triangle`: Core shift-elimination inequality of Theorem P5
   (`3 * chg(u) + 1 ≥ chg(u - u₀)` whenever `chg(u₀) ≤ 2 * chg(u)`).
4. `joint_min_power_three_halves`: Exact `p = 3/2` algebraic bound
   `a^2 * b^2 ≤ min a b * (a^3 + b^3)` for `a, b ≥ 0`.
5. `curved_separation_exact`: For distinct `n₁, n₂ ∈ (X/2, X]`,
   `|n₁^2 - n₂^2| > X` (exact scale-`X` separation for Route 1).
-/

namespace S010Wall2

/-- Exact Discretization Lemma (core scaling identity):
if `λ = (b₂^k₂ : ℝ) / (b₁^k₁ : ℝ)` and `y = x / λ`, then
`(b₂^k₂ : ℝ) * y = (b₁^k₁ : ℝ) * x`, hence both floors produce the exact same integer. -/
theorem exact_discretization_equal_floor
    {b₁ b₂ k₁ k₂ : ℕ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (x : ℝ) :
    let lam : ℝ := ((b₂ ^ k₂ : ℕ) : ℝ) / ((b₁ ^ k₁ : ℕ) : ℝ)
    ⌊((b₂ ^ k₂ : ℕ) : ℝ) * (x / lam)⌋ = ⌊((b₁ ^ k₁ : ℕ) : ℝ) * x⌋ := by
  intro lam
  have h1 : ((b₁ ^ k₁ : ℕ) : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (pow_pos hb₁ k₁))
  have h2 : ((b₂ ^ k₂ : ℕ) : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (pow_pos hb₂ k₂))
  have hEq : ((b₂ ^ k₂ : ℕ) : ℝ) * (x / lam) = ((b₁ ^ k₁ : ℕ) : ℝ) * x := by
    dsimp [lam]
    field_simp [h1, h2]
  rw [hEq]

/-- Range bound of the discretized integer `n(x) = ⌊b₁^k₁ * x⌋` for `x ∈ [0, 1)`. -/
theorem exact_discretization_natFloor_lt
    {b₁ k₁ : ℕ} (hb₁ : 0 < b₁) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Nat.floor (((b₁ ^ k₁ : ℕ) : ℝ) * x) < b₁ ^ k₁ := by
  have hpos : (0 : ℝ) < ((b₁ ^ k₁ : ℕ) : ℝ) := by
    exact Nat.cast_pos.mpr (pow_pos hb₁ k₁)
  rw [Nat.floor_lt (mul_nonneg hpos.le hx0)]
  nlinarith

/-- Uniform scale bounds `1 ≤ λ < b₂` for `λ = b₂^k₂ / b₁^k₁` when `b₁^k₁ ≤ b₂^k₂ < b₂ * b₁^k₁`. -/
theorem rescaling_lambda_bounds
    {b₁ b₂ k₁ k₂ : ℕ} (hb₁ : 0 < b₁)
    (hle : b₁ ^ k₁ ≤ b₂ ^ k₂) (hlt : b₂ ^ k₂ < b₂ * b₁ ^ k₁) :
    let lam : ℝ := ((b₂ ^ k₂ : ℕ) : ℝ) / ((b₁ ^ k₁ : ℕ) : ℝ)
    1 ≤ lam ∧ lam < (b₂ : ℝ) := by
  intro lam
  have hpos : (0 : ℝ) < ((b₁ ^ k₁ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (pow_pos hb₁ k₁)
  have hleR : ((b₁ ^ k₁ : ℕ) : ℝ) ≤ ((b₂ ^ k₂ : ℕ) : ℝ) := Nat.cast_le.mpr hle
  have hltR : ((b₂ ^ k₂ : ℕ) : ℝ) < (b₂ : ℝ) * ((b₁ ^ k₁ : ℕ) : ℝ) := by
    exact_mod_cast hlt
  constructor
  · exact (one_le_div hpos).mpr hleR
  · exact (div_lt_iff₀ hpos).mpr hltR

/-- Uniform gap interleaving: if `1 ≤ λ < b₂` and `g < b₂⁻¹`, then `λ * g < 1`. -/
theorem uniform_maxgap_interleaving
    {b₂ : ℕ} (hb₂ : 0 < b₂) {lam g : ℝ}
    (hlam : lam < (b₂ : ℝ))
    (hg0 : 0 ≤ g) (hg : g < ((b₂ : ℝ)⁻¹)) :
    lam * g < 1 := by
  have hb₂pos : (0 : ℝ) < (b₂ : ℝ) := Nat.cast_pos.mpr hb₂
  have h1 : lam * g ≤ (b₂ : ℝ) * g := mul_le_mul_of_nonneg_right hlam.le hg0
  have h2 : (b₂ : ℝ) * g < (b₂ : ℝ) * (b₂ : ℝ)⁻¹ := mul_lt_mul_of_pos_left hg hb₂pos
  rw [mul_inv_cancel₀ hb₂pos.ne'] at h2
  exact lt_of_le_of_lt h1 h2

/-- Greedy Dyadic-Drop Record elimination inequality (Theorem P5):
if `chg_diff ≤ chg_u + chg_u0 + 1` and `chg_u0 ≤ 2 * chg_u`, then `chg_diff ≤ 3 * chg_u + 1`. -/
theorem greedy_dyadic_drop_triangle
    {chg_u chg_u0 chg_diff : ℕ}
    (htri : chg_diff ≤ chg_u + chg_u0 + 1)
    (hrec : chg_u0 ≤ 2 * chg_u) :
    chg_diff ≤ 3 * chg_u + 1 := by
  omega

/-- Exact `p = 3/2` pointwise min-max inequality (Theorem W2-JPR):
for all `a, b ≥ 0`, `a^2 * b^2 ≤ min a b * (a^3 + b^3)`. -/
theorem joint_min_power_three_halves {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 * b ^ 2 ≤ min a b * (a ^ 3 + b ^ 3) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    have h1 : a * b ^ 2 ≤ b ^ 3 := by nlinarith [sq_nonneg b]
    have h2 : a ^ 2 * b ^ 2 ≤ a * b ^ 3 := by nlinarith
    have h3 : 0 ≤ a * a ^ 3 := by positivity
    linarith
  · rw [min_eq_right hba]
    have h1 : b * a ^ 2 ≤ a ^ 3 := by nlinarith [sq_nonneg a]
    have h2 : a ^ 2 * b ^ 2 ≤ b * a ^ 3 := by nlinarith
    have h3 : 0 ≤ b * b ^ 3 := by positivity
    linarith

/-- Route 1 exact curved separation at scale `X`:
for distinct integers `n₁, n₂` with `2 * n₁ > X` and `2 * n₂ > X`,
`|n₁^2 - n₂^2| > X`. -/
theorem curved_separation_exact {X n₁ n₂ : ℤ}
    (hX : 0 ≤ X) (h1 : X < 2 * n₁) (h2 : X < 2 * n₂) (hne : n₁ ≠ n₂) :
    X < |n₁ ^ 2 - n₂ ^ 2| := by
  have hsum : X < n₁ + n₂ := by omega
  have hdiff : 1 ≤ |n₁ - n₂| := by
    have hnz : n₁ - n₂ ≠ 0 := sub_ne_zero.mpr hne
    exact Int.one_le_abs hnz
  have hfac : |n₁ ^ 2 - n₂ ^ 2| = |n₁ - n₂| * |n₁ + n₂| := by
    rw [show n₁ ^ 2 - n₂ ^ 2 = (n₁ - n₂) * (n₁ + n₂) by ring, abs_mul]
  have hpos : 0 ≤ n₁ + n₂ := by omega
  have habs : |n₁ + n₂| = n₁ + n₂ := abs_of_nonneg hpos
  rw [hfac, habs]
  nlinarith

end S010Wall2
