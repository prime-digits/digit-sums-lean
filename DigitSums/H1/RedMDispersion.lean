import Mathlib

/-!
# Algebra of the dispersion in `prop:both`: Bézout representation, lifts and the four-lift phase

Source: `/tmp/final/P1.tex`, proof of `prop:both`.
* `crt_rep` (ll. 2117–2124): "Choose `uv + wp = 1`. … On units put `X_x = u b_{q₁} x̄/q₁`,
  `Y_y = w b_{q₂} ȳ/q₂ (mod 1)`. For compatible pairs `X_x + Y_y` is the common CRT
  representative divided by `l`." We prove: if `uv + wp = 1`, `q₁ = gp`, `q₂ = gv`,
  `l = gpv` and `n ≡ r₁ (q₁)`, `n ≡ r₂ (q₂)`, then `l ∣ uv r₁ + wp r₂ - n`, i.e.
  `n/l ≡ u r₁/q₁ + w r₂/q₂ (mod 1)`. Every shift `(u + kp, w - kv)` is again a Bézout pair
  (`shift_bezout`), so the representation holds for each shift, as the text uses.
* `lift_eq` (ll. 2147–2148): "The four lifts … can be written `t, t + z/q₁, t + n/q₂,
  t + z/q₁ + n/q₂` using the lift of `t` near zero, since `L` tends to infinity": two lifts in
  `(0, δ)`, `δ ≤ 1/4`, differing by `a` modulo `1` with `|a| ≤ 1/2`, differ by exactly `a`.
* `four_lift_phase` (ll. 2148–2151): the alternating phase of
  `K(x',y) K̄(x,y) K̄(x',y') K(x,y')` is exactly `α v z (y' - y) - α p n (x' - x)`.

Rigor: proved in Lean (standard axioms).
-/

noncomputable section

namespace DigitSums.H1.RedM

/-- Shifts of a Bézout pair are Bézout pairs: `(u + kp) v + (w - kv) p = uv + wp`. -/
theorem shift_bezout (u w p v k : ℤ) : (u + k * p) * v + (w - k * v) * p = u * v + w * p := by
  ring

/-- **Bézout/CRT representation** (`prop:both`, ll. 2117–2124). -/
theorem crt_rep (g p v u w r1 r2 n : ℤ) (hb : u * v + w * p = 1)
    (h1 : g * p ∣ n - r1) (h2 : g * v ∣ n - r2) :
    g * p * v ∣ u * v * r1 + w * p * r2 - n := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  refine ⟨-(u * s + w * t), ?_⟩
  have : u * v * r1 + w * p * r2 - n = u * v * (r1 - n) + w * p * (r2 - n) := by
    linear_combination n * hb
  rw [this, show r1 - n = -(n - r1) by ring, show r2 - n = -(n - r2) by ring, hs, ht]
  ring

/-- The same statement as a congruence of reals modulo `1`. -/
theorem crt_rep_real (g p v u w r1 r2 n : ℤ) (hg : g ≠ 0) (hp : p ≠ 0) (hv : v ≠ 0)
    (hb : u * v + w * p = 1) (h1 : g * p ∣ n - r1) (h2 : g * v ∣ n - r2) :
    ∃ m : ℤ, (n : ℝ) / (g * p * v) = (u * r1 : ℝ) / (g * p) + (w * r2 : ℝ) / (g * v) + m := by
  obtain ⟨m, hm⟩ := crt_rep g p v u w r1 r2 n hb h1 h2
  refine ⟨-m, ?_⟩
  have hm' : ((u * v * r1 + w * p * r2 - n : ℤ) : ℝ) = ((g * p * v * m : ℤ) : ℝ) := by
    exact_mod_cast hm
  push_cast at hm'
  have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast hg
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  push_cast
  field_simp
  linear_combination -hm'

/-- **Lifts near zero** (`prop:both`, ll. 2147–2148). -/
theorem lift_eq (τ1 τ2 a δ : ℝ) (hδ : δ ≤ 1 / 4) (h1 : 0 < τ1) (h1' : τ1 < δ)
    (h2 : 0 < τ2) (h2' : τ2 < δ) (ha : |a| ≤ 1 / 2) (k : ℤ) (hk : τ2 - τ1 = a + k) :
    τ2 = τ1 + a := by
  have hk0 : |(k : ℝ)| < 1 := by
    have : (k : ℝ) = τ2 - τ1 - a := by linarith
    rw [this]
    have hτ : |τ2 - τ1| < 1 / 4 := by rw [abs_lt]; constructor <;> linarith
    calc |τ2 - τ1 - a| ≤ |τ2 - τ1| + |a| := abs_sub _ _
      _ < 1 := by linarith
  have : k = 0 := by
    rw [← Int.cast_abs] at hk0
    have : |k| < 1 := by exact_mod_cast hk0
    exact Int.abs_lt_one_iff.mp this
  rw [this] at hk; push_cast at hk; linarith

/-- **Four-lift phase** (`prop:both`, ll. 2148–2151): with lifts `τ, τ + z/q₁, τ + n/q₂,
`τ + z/q₁ + n/q₂`, `l = q₁ v = q₂ p`, the phases `α l (x - y)(lift)` of
`K(x',y) K̄(x,y) K̄(x',y') K(x,y')` add up to `α v z (y' - y) - α p n (x' - x)`. -/
theorem four_lift_phase (α l x x' y y' τ z n q1 q2 p v : ℝ) (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0)
    (hl1 : l = q1 * v) (hl2 : l = q2 * p) :
    α * l * (x' - y) * (τ + z / q1) - α * l * (x - y) * τ
      - α * l * (x' - y') * (τ + z / q1 + n / q2) + α * l * (x - y') * (τ + n / q2)
      = α * v * z * (y' - y) - α * p * n * (x' - x) := by
  have e1 : l * (z / q1) = v * z := by rw [hl1]; field_simp
  have e2 : l * (n / q2) = p * n := by rw [hl2]; field_simp
  linear_combination (α * (y' - y)) * e1 - (α * (x' - x)) * e2

end DigitSums.H1.RedM
