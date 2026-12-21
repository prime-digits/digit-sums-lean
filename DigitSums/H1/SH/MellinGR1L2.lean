import DigitSums.H1.SH.MellinGR1Exponents

/-!
# R3(c), l2 route (Q13248 continuation 1)

`holder_l2`: `∑ c_i X_i Y_i ≤ (sup X) · ‖c‖₂ · ‖Y‖₂` (Cauchy–Schwarz, finite sums, `X,Y,c ≥ 0`).
Used twice in PROOF_v2.md: over the frequencies `j` of `g_top` (`‖c‖₂² ≪ J/T`) and over `ψ mod s`
(Parseval: `∑_ψ |ĉ_ψ|² ≤ 1`); the sieve term becomes `R0 √(s J H) √N` (`H = N^δ` window).
`typeII_exponents_l2`: the three exponents `1-ρ, 1-η, 1/2+θ+κ/2+δ/2` are `≤ 1-c` on the whole
range `κ < min (1-2θ) (1/3)` of `PrimSmoothedStatement`.
-/
open Finset
namespace DigitSums.H1.SH.R1Exponents

theorem holder_l2 {ι : Type*} (S : Finset ι) (c X Y : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hc : ∀ i, 0 ≤ c i) (hX : ∀ i ∈ S, 0 ≤ X i ∧ X i ≤ M) (hY : ∀ i, 0 ≤ Y i) :
    ∑ i ∈ S, c i * X i * Y i ≤ M * Real.sqrt (∑ i ∈ S, c i ^ 2) * Real.sqrt (∑ i ∈ S, Y i ^ 2) := by
  calc ∑ i ∈ S, c i * X i * Y i ≤ ∑ i ∈ S, M * (c i * Y i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have := (hX i hi).2
        have h1 := mul_nonneg (hc i) (hY i)
        nlinarith [mul_le_mul_of_nonneg_right this h1]
    _ = M * ∑ i ∈ S, c i * Y i := by rw [Finset.mul_sum]
    _ ≤ M * (Real.sqrt (∑ i ∈ S, c i ^ 2) * Real.sqrt (∑ i ∈ S, Y i ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt S c Y) hM
    _ = _ := by ring

theorem typeII_exponents_l2 {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 ≤ κ)
    (h : κ < min (1 - 2 * θ) (1 / 3)) :
    ∃ η₀ δ₀ : ℝ, 0 < η₀ ∧ 0 < δ₀ ∧ ∀ η δ : ℝ, 0 < η → η < η₀ → 0 < δ → δ < δ₀ → ∃ c : ℝ, 0 < c ∧
      1 - (κ / 2 + η) ≤ 1 - c ∧ 1 - η ≤ 1 - c ∧ 1 / 2 + θ + κ / 2 + δ / 2 ≤ 1 - c := by
  have h1 : κ < 1 - 2 * θ := lt_of_lt_of_le h (min_le_left _ _)
  have h2 : κ < 1 / 3 := lt_of_lt_of_le h (min_le_right _ _)
  set m := min (1 - 2 * θ - κ) (1 / 3 - κ) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have hm1 : m ≤ 1 - 2 * θ - κ := min_le_left _ _
  refine ⟨m / 4, m / 4, by positivity, by positivity, fun η δ hη hη0 hδ hδ0 => ?_⟩
  refine ⟨min η (m / 4), lt_min hη (by positivity), ?_⟩
  have a1 : min η (m / 4) ≤ η := min_le_left _ _
  have a2 : min η (m / 4) ≤ m / 4 := min_le_right _ _
  refine ⟨by linarith, by linarith, by linarith⟩

end DigitSums.H1.SH.R1Exponents

#print axioms DigitSums.H1.SH.R1Exponents.holder_l2
#print axioms DigitSums.H1.SH.R1Exponents.typeII_exponents_l2
