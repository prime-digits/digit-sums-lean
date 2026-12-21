import DigitSums.H4P.SpecD5.S3_Reduce

/-!
# Q13168: `Step3Rest` split into its two halves

* `Step3RestII` = eq:arc-ii for `Mvec` (needs only `U ≤ b^L ≤ 2bUX`, no hypotheses on `γ`).
* `Step3RestIII` = eq:arc-iii for `Mvec` (the hypotheses `H(p,ω)`, sup-decay).
-/

open Finset
open H4P.SpecHL H4P.SpecD5 H4P.SpecD5.LMS

namespace H4P.SpecD5.LMS.S3

/-- eq:arc-ii for `Mvec`. -/
def Step3RestII : Prop :=
  ∀ (b : ℕ), 2 ≤ b →
    ∃ C4 : ℝ, 0 < C4 ∧
      ∀ (X : ℝ) (U L : ℕ) (θ : ℝ), 2 ≤ X → 16 * b ^ 2 ≤ U → (U : ℝ) ≤ X → U ≤ b ^ L →
        (b : ℝ) ^ L ≤ 2 * (b : ℝ) * U * X → 1 ≤ L →
          (∑ h ∈ range (b ^ L),
            ‖wv (lmsSet X) (coefA (θ + (h : ℝ) / (b : ℝ) ^ L)) U (⌊4 * X⌋₊ + 1 + U) -
                Mvec X U (θ + (h : ℝ) / (b : ℝ) ^ L)‖ ^ 2 ≤
              C4 * X * ((b : ℝ) ^ L) * U * Real.log (4 * X))

/-- eq:arc-iii for `Mvec`. -/
def Step3RestIII : Prop :=
  ∀ (b : ℕ) (γ p ω CH κ Cκ : ℝ), 2 ≤ b → 1 < p → p < 2 → 0 ≤ ω → ω < (2 - p) / 4 →
    (∀ k : ℕ, 1 ≤ k → ∀ y : ℝ, Fk b γ p k y ≤ CH * (b : ℝ) ^ (ω * k)) → 0 < κ → 0 < Cκ →
    (∀ (i₀ k : ℕ) (x : ℝ), ‖∏ i ∈ Finset.Ico i₀ (i₀ + k), phiB b (γ - (b : ℝ) ^ i * x)‖ ≤
        Cκ * (b : ℝ) ^ (-(κ * k))) →
    ∃ C5 : ℝ, 0 < C5 ∧
      ∀ (X : ℝ) (U L : ℕ) (θ : ℝ), 2 ≤ X → 16 * b ^ 2 ≤ U → (U : ℝ) ≤ X → U ≤ b ^ L →
        (b : ℝ) ^ L ≤ 2 * (b : ℝ) * U * X → 1 ≤ L →
          (∑ h ∈ range (b ^ L), ‖chat b γ L ((h : ℝ) / (b : ℝ) ^ L)‖ *
              ‖Mvec X U (θ + (h : ℝ) / (b : ℝ) ^ L)‖ ≤
            C5 * X ^ (1 / 2 : ℝ) * ((b : ℝ) ^ L) ^ (1 - κ / 2) * Real.log (2 * X) ^ 3)

theorem rest_of_II_III (h2 : Step3RestII) (h3 : Step3RestIII) : Step3Rest := by
  intro b γ p ω CH κ Cκ hb hp1 hp2 hω0 hω1 hH hκ hCκ hsup
  obtain ⟨C4, hC4, h4⟩ := h2 b hb
  obtain ⟨C5, hC5, h5⟩ := h3 b γ p ω CH κ Cκ hb hp1 hp2 hω0 hω1 hH hκ hCκ hsup
  exact ⟨C4, C5, hC4, hC5, fun X U L θ hX hU hUX hUQ hQ hL =>
    ⟨h4 X U L θ hX hU hUX hUQ hQ hL, h5 X U L θ hX hU hUX hUQ hQ hL⟩⟩

end H4P.SpecD5.LMS.S3
