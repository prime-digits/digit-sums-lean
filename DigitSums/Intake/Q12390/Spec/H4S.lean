import Mathlib
import DigitSums.Intake.Q12390.Spec.D34
-- Intake Q12390: vendored verbatim from d1220-wt/series/H4/lean/H4-LEAN/spec/proposed/Spec/H4S.lean (md5 9b4d80034cab5290bfafd1f2a980a04d); the d1220 tree has no Spec.H4S module.

/-!
# Frozen statement specification for H4 Theorem `thm:cw-sharp` (Section 10)

Live source: `series/H4/digit_sums_polynomial_values.tex` (MD5 `13d8dddf32c59d9a50931390bdd7d38a`).
Pure statement definitions. The operator, the spectral radius and `Λ_*` are the Gemini blueprint's
(`notes/exchange/out/gemini/Q2397/specs.lean`, read in R2409); `L_g` is `Spec.D34.lebesgueConst`, the closed form
`(1/g) ∑_a 1/sin(π(1/(2g) + a/g))` printed in Lemma `lem:lebesgue` (l. 843-846) as the value of the supremum
that defines `L_g` there; `e`, `‖·‖` are `Spec.D34.ePhase`, `Spec.D34.distInt`.

The spectral radius of the positive operator `L_{g,γ}` on `C([0,1])` is encoded as the growth rate of
`L^K 1` on `[0,1]`: `inf{r ≥ 0 : ∃ C > 0, ∀ K, ∀ x ∈ [0,1], (L^K 1)(x) ≤ C r^K}` (for a positive operator on
`C([0,1])`, `‖L^K‖ = ‖L^K 1‖_∞`, so this is Gelfand's `lim ‖L^K‖^{1/K}`).
-/

namespace Spec.H4S

open scoped BigOperators
open Finset Spec.D34

/-- `φ_g(t) = (1/g) ∑_{d<g} e(dt)` (l. 802). -/
noncomputable def phiG (g : ℕ) (t : ℝ) : ℂ :=
  ((g : ℝ)⁻¹ : ℂ) * ∑ d ∈ Finset.range g, ePhase ((d : ℝ) * t)

/-- `(L_{g,γ} f)(x) = ∑_{a<g} |φ_g(γ - (x+a)/g)| f((x+a)/g)` (eq. `eq:ruelle-def`, l. 804). -/
noncomputable def ruelleOp (g : ℕ) (γ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ a ∈ Finset.range g, ‖phiG g (γ - (x + (a : ℝ)) / (g : ℝ))‖ * f ((x + (a : ℝ)) / (g : ℝ))

/-- `ρ(L_{g,γ})`, the growth rate of `L^K 1` on `[0,1]`. -/
noncomputable def ruelleSpectralRadius (g : ℕ) (γ : ℝ) : ℝ :=
  sInf { r : ℝ | 0 ≤ r ∧ ∃ C : ℝ, 0 < C ∧
    ∀ K : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, (ruelleOp g γ)^[K] (fun _ => (1 : ℝ)) x ≤ C * r ^ K }

/-- `Λ_*(g, Δ) = 1 + (√(b² + 4 L_g s) - b)/2`, `s = sin(πΔ)`, `b = 1 - cos(πΔ) - L_g s` (eq. `eq:cw-sharp`). -/
noncomputable def lambdaStar (g : ℕ) (Δ : ℝ) : ℝ :=
  let s := Real.sin (Real.pi * Δ)
  let L := lebesgueConst g
  let b := 1 - Real.cos (Real.pi * Δ) - L * s
  1 + (Real.sqrt (b ^ 2 + 4 * L * s) - b) / 2

/-!
@spec-paper: series/H4/digit_sums_polynomial_values.tex
@spec-md5: 13d8dddf32c59d9a50931390bdd7d38a
@spec-lines: 1340-1345
@spec-sha256: 4e9ad8620de546ec67e57d23bb3d83a60bb803dfb3d349159972b73ae684499c
@spec-audit: UNAUDITED
@spec-label: thm:cw-sharp
-/
def thm_cw_sharp : Prop :=
  ∀ (g : ℕ) (γ : ℝ), 2 ≤ g →
    let Δ := distInt (((g : ℝ) - 1) * γ)
    0 < Δ →
    ruelleSpectralRadius g γ ≤ lambdaStar g Δ ∧
    lambdaStar g Δ ≤
      1 + Real.sqrt (lebesgueConst g * Real.sin (Real.pi * Δ))
        + lebesgueConst g * Real.sin (Real.pi * Δ)

end Spec.H4S
