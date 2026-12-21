import DigitSums.H1.SH.MellinGR1Assembly

/-!
# R3(c) (Q13248): exponent bookkeeping of the weighted Type II bound

The bound of `typeII_Fg_summed_r1_lit` has three terms, with `s ≈ N^{κl}`, `B ≈ J ≈ N^{κt}`
(`κ := κt + κl`), `R0 ≈ N^θ`, `R1 ≈ N^ρ`, `ρ = κ/2 + η`, `U0 ≈ N^{κ+2η}`, `M K ≤ 2N`:

* diagonal  `N / R1`                         : exponent `1 - ρ`;
* cross     `N √(s B / U0)`                  : exponent `1 - η`;
* sieve     `R0 s B √N`                      : exponent `1/2 + θ + κ`.

`typeII_exponents`: all three are `≤ 1 - c` exactly when `κ < 1/2 - θ` (with `κ < 1/3`).
`paper_region_not_covered`: for `θ = 3/10`, `κ = 3/10` the hypothesis of `PrimSmoothedStatement`
(`κ < min (1 - 2θ) (1/3)`) holds but the sieve exponent is `1.1 > 1`: this tool does not reach the
whole stated range.  (The recorded exponent in `UncondTwoSided.exponents`, `1/2 + θ + κ/2`, is the
paper's accounting; the Lean bound has `κ` in place of `κ/2`.)
-/
namespace DigitSums.H1.SH.R1Exponents

theorem typeII_exponents {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 ≤ κ) (h1 : κ < 1 / 3)
    (h2 : κ < 1 / 2 - θ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ → ∃ c : ℝ, 0 < c ∧
      1 - (κ / 2 + η) ≤ 1 - c ∧ 1 - η ≤ 1 - c ∧ 1 / 2 + θ + κ ≤ 1 - c := by
  set m := min (1 / 2 - θ - κ) (1 / 3 - κ) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have hm1 : m ≤ 1 / 2 - θ - κ := min_le_left _ _
  refine ⟨m, hm0, fun η hη hη0 => ⟨min η (m / 2), lt_min hη (by positivity), ?_⟩⟩
  have a1 : min η (m / 2) ≤ η := min_le_left _ _
  have a2 : min η (m / 2) ≤ m / 2 := min_le_right _ _
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The paper's parameter region is strictly larger than what the chain reaches. -/
theorem paper_region_not_covered :
    ∃ θ κ : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 0 ≤ κ ∧ κ < min (1 - 2 * θ) (1 / 3) ∧ ¬ (κ < 1 / 2 - θ) := by
  refine ⟨3 / 10, 3 / 10, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  rw [lt_min_iff]; constructor <;> norm_num

end DigitSums.H1.SH.R1Exponents

#print axioms DigitSums.H1.SH.R1Exponents.typeII_exponents
#print axioms DigitSums.H1.SH.R1Exponents.paper_region_not_covered
