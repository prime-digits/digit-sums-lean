import Mathlib
import DigitSums.H4P.SpecHL
import DigitSums.H4P.HL.C_L1b
import DigitSums.H4P.HL.C2.harvest.GRHForms
import DigitSums.H4P.HL.C3.G1_ScaleReduce

/-!
# Case 1 of `lem:grh-L2` (v7.1 l.200–257): objects and node statements G5–G9

Paper: `notes/duet/out/lean-h4c/final-papers/v7.1/H4-final-v7.1.tex`, proof of `lem:grh-L2`,
"Case 1: Far frequencies (`|λ| V > 2R`)", l.200–257.

This file fixes the objects of Case 1 and states, as `def … : Prop`, the steps of the paper's
argument exactly as the paper uses them. Nothing here is assumed; `Case1.lean` proves `C3.Case1`
from these statements, and `G8_ZeroCount.lean` proves `G8_StatCount` from a named published input.

Objects (paper notation → Lean):
* `X₁ = X L^{-A-10}` (l.202) → `X1 A X`; `w` (l.202) → `wc A X = cutoffW X X₁` (node G3, `C_L1b`).
* `S_w(ξ, χ) = ∑_n Λ(n) χ(n) w(n) e(nξ)` (l.215) → `Sw A X ξ χ` (`w(n) = 0` for `n ≥ 2X`).
* `𝓜_{w,ξ}(s) = ∫_0^∞ w(x) e(ξx) x^{s-1} dx` (l.217) → `Mw A X ξ s`.
* nontrivial zeros of `L(s, χ)` (`0 < Re ρ < 1`) → `NTZ χ`; the multiplicity of a zero → `mult χ ρ`
  (the order of vanishing, `analyticOrderNatAt`); "`∑_ρ`" (l.218) is a sum with multiplicity.
* the stationary set `𝒵` (l.224) → `Zst χ X λ` (`sgn γ = −sgn λ` is written `γ λ < 0`; `T = X|λ|`).
* `c_± = e(±1/8)`, `± = sgn λ` (l.236) → `cpm λ`; the stationary main term of l.234 → `statMain`;
  `M(ξ, χ*)` (l.240) → `mainTerm`.
* the far-frequency regime (l.200 with the Dirichlet data of l.197) → `FarRegime`; the
  `ξ`-window `|ξ − λ| ≤ 1/(2V)` → `Win λ V`.

`≪` is read as "there is a constant `C`, chosen after `A, δ` and before everything else", as in
`C3.Case1`. Each statement is asserted for all `X ≥ 2` (bounded `X` are absorbed into `C`).
-/

open MeasureTheory Set Complex
open H4P.SpecHL
open scoped Real

namespace H4P.HL.D.Case1

open H4P.HL.C3

/-! ### Objects -/

/-- `X₁ = X L^{-A-10}` (l.202). -/
noncomputable def X1 (A X : ℝ) : ℝ := X * Real.log X ^ (-A - 10)

/-- The smooth cutoff `w ∈ C_c^∞([X, 2X])` of l.202 (`cutoffW` of node G3, `C_L1b`). -/
noncomputable def wc (A X : ℝ) (x : ℝ) : ℝ := DigitSums.H4P.HL.C.cutoffW X (X1 A X) x

/-- `S_w(ξ, χ) = ∑_n Λ(n) χ(n) w(n) e(nξ)` (l.215). Since `w(x) = 0` for `x ≥ 2X`, the sum is over
`n ≤ ⌊2X⌋`. -/
noncomputable def Sw (A X ξ : ℝ) {r : ℕ} (χ : DirichletCharacter ℂ r) : ℂ :=
  ∑ n ∈ Finset.range (⌊2 * X⌋₊ + 1), (vM n : ℂ) * χ n * (wc A X n : ℂ) * e (n * ξ)

/-- The Mellin transform `𝓜_{w,ξ}(s) = ∫_0^∞ w(x) e(ξx) x^{s-1} dx` (l.217). -/
noncomputable def Mw (A X ξ : ℝ) (s : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), (wc A X x : ℂ) * e (ξ * x) * (x : ℂ) ^ (s - 1)

/-- The nontrivial zeros of `L(s, χ)`: `0 < Re ρ < 1`, `L(ρ, χ) = 0`. -/
def NTZ {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) : Set ℂ :=
  {ρ | 0 < ρ.re ∧ ρ.re < 1 ∧ DirichletCharacter.LFunction χ ρ = 0}

/-- The multiplicity of `ρ` as a zero of `L(s, χ)` (order of vanishing). -/
noncomputable def mult {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ

/-- The stationary set `𝒵 = {ρ = 1/2 + iγ : sgn γ = −sgn λ, (π/2) T ≤ |γ| ≤ 10π T}` of l.224, with
`T = X|λ|` (l.200). (Under GRH every nontrivial zero has `Re ρ = 1/2`; the set is defined for all
nontrivial zeros.) -/
noncomputable def Zst {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (X lam : ℝ) : Set ℂ :=
  {ρ | ρ ∈ NTZ χ ∧ ρ.im * lam < 0 ∧ π / 2 * (X * |lam|) ≤ |ρ.im| ∧ |ρ.im| ≤ 10 * π * (X * |lam|)}

/-- `c_± = e(±1/8)` with `± = sgn λ` (l.236). -/
noncomputable def cpm (lam : ℝ) : ℂ := if 0 < lam then e (1 / 8) else e (-1 / 8)

/-- The stationary-phase main term of l.234:
`c_± |ξ|^{-1/2} (|γ| / (2π e |ξ|))^{iγ} w(|γ| / (2π|ξ|))`. -/
noncomputable def statMain (A X lam ξ γ : ℝ) : ℂ :=
  cpm lam * ((|ξ| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    (((|γ| / (2 * π * Real.exp 1 * |ξ|) : ℝ) : ℂ) ^ ((γ : ℂ) * I)) *
    (wc A X (|γ| / (2 * π * |ξ|)) : ℂ)

/-- `M(ξ, χ*) = c_± |ξ|^{-1/2} ∑_{ρ ∈ 𝒵} (|γ|/(2πe|ξ|))^{iγ} w(|γ|/(2π|ξ|))` (l.240), the sum
with multiplicity. -/
noncomputable def mainTerm {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (A X lam ξ : ℝ) : ℂ :=
  ∑ᶠ ρ ∈ Zst χ X lam, (mult χ ρ : ℂ) * statMain A X lam ξ ρ.im

/-- The full zero sum `∑_ρ 𝓜_{w,ξ}(ρ)` of l.218 (with multiplicity). -/
noncomputable def zsum {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (A X ξ : ℝ) : ℂ :=
  ∑' ρ : NTZ χ, (mult χ ρ : ℂ) * Mw A X ξ ρ

/-- The part `∑_{ρ ∈ 𝒵} 𝓜_{w,ξ}(ρ)` of the zero sum over the stationary set. -/
noncomputable def zsumZ {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (A X lam ξ : ℝ) : ℂ :=
  ∑ᶠ ρ ∈ Zst χ X lam, (mult χ ρ : ℂ) * Mw A X ξ ρ

/-- The far-frequency regime of Case 1 (l.197 and l.200): `X ≥ 2`, `X^δ ≤ V ≤ X^{1/2}`,
`1 ≤ q ≤ Q = L^B`, `|λ| ≤ 1/(qQ)`, and `|λ| V > 2R = 2L^K`. -/
def FarRegime (A δ X V : ℝ) (q : ℕ) (lam : ℝ) : Prop :=
  2 ≤ X ∧ X ^ δ ≤ V ∧ V ≤ X ^ (1 / 2 : ℝ) ∧ 1 ≤ q ∧ (q : ℝ) ≤ Real.log X ^ expB A ∧
    |lam| ≤ 1 / ((q : ℝ) * Real.log X ^ expB A) ∧ 2 * Real.log X ^ expK A < |lam| * V

/-- The `ξ`-window `|ξ − λ| ≤ 1/(2V)` (l.207, l.215). -/
noncomputable def Win (lam V : ℝ) : Set ℝ := Icc (lam - 1 / (2 * V)) (lam + 1 / (2 * V))

/-! ### The node statements -/

/-- **Step `eq:case1-char` (l.204–215; nodes G3 + G4 + assembly).** Boundary piece (Parseval),
removal of `(n, q) > 1`, character expansion of `e(an/q)`, `|τ(χ̄)| ≤ √q`, Cauchy–Schwarz over
`χ mod q`, and `χ ↦ χ*`:
`∫_J |S|² ≪ (q/φ(q)) ∑_{χ mod q} ∫_{|ξ−λ| ≤ 1/(2V)} |S_w(ξ, χ*)|² dξ + X L^{-A}`.
(The ingredients are proved in `C_L1b`, `C_L1c`; their assembly into this display is not.) -/
def CharReduction : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ,
    ∀ X V t : ℝ, ∀ (q : ℕ) [NeZero q], ∀ (a : ℤ) (lam : ℝ),
      2 ≤ X → X ^ δ ≤ V → V ≤ X ^ (1 / 2 : ℝ) → CenterApprox X A t V q a lam →
        2 * Real.log X ^ expK A < |lam| * V →
          ∫ α in Icc t (t + 1 / V), ‖S X α‖ ^ 2 ≤
            C * (((q : ℝ) / (q.totient : ℝ)) *
              ∑ χ : DirichletCharacter ℂ q, ∫ ξ in Win lam V, ‖Sw A X ξ χ.primitiveCharacter‖ ^ 2)
            + C * X * Real.log X ^ (-A)

/-- **Node G5 (l.217–222): explicit formula and the line `Re s = −1/2`.** Under GRH ([Alp26]),
for primitive `χ* mod r` with `r ≤ L^B` and `0 < |ξ| ≤ 2`: the zero sum converges absolutely and
`S_w(ξ, χ*) = δ_{χ* = χ₀} 𝓜_{w,ξ}(1) − ∑_ρ 𝓜_{w,ξ}(ρ) + O(X^{1/2} L)`, the `O`-term collecting
the `Re s = −1/2` integral (`O(X^{1/2} L)`, l.221) and the `O(X^{-1})` of l.218. (`χ* = χ₀`
means `r = 1`.) Ingredients: truncated explicit formula / contour shift (Davenport, Ch. 17, 19)
and `|L'/L(−1/2+it, χ*)| ≪ log(q(|t|+2))` (Davenport, Ch. 16), plus two-fold integration by
parts for `𝓜`. OPEN. -/
def G5_ExplicitFormula : Prop :=
  Inputs.DirichletGRH → ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ ξ : ℝ, ξ ≠ 0 → |ξ| ≤ 2 →
    ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
      (r : ℝ) ≤ Real.log X ^ expB A →
        Summable (fun ρ : NTZ χ => (mult χ ρ : ℂ) * Mw A X ξ ρ) ∧
        ‖Sw A X ξ χ - ((if r = 1 then Mw A X ξ 1 else 0) - zsum χ A X ξ)‖
          ≤ C * Real.sqrt X * Real.log X

/-- **Node G6 (l.222–226): non-stationary integration by parts.** In the far regime, for
`|ξ − λ| ≤ 1/(2V)`: the pole term is `|𝓜_{w,ξ}(1)| ≪ X^{-1}` (4-fold integration by parts,
l.222), and the zeros outside `𝒵` contribute `∑_{ρ ∉ 𝒵} |𝓜_{w,ξ}(ρ)| ≪ X^{-2}` (6-fold
integration by parts, summed with the zero count, l.226). Under GRH. OPEN. -/
def G6_NonStationary : Prop :=
  Inputs.DirichletGRH → ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ,
    ∀ (X V : ℝ) (q : ℕ) (lam : ℝ), FarRegime A δ X V q lam → ∀ ξ ∈ Win lam V,
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive → r ≤ q →
        ‖Mw A X ξ 1‖ ≤ C * X⁻¹ ∧ ‖zsum χ A X ξ - zsumZ χ A X lam ξ‖ ≤ C * (X ^ 2)⁻¹

/-- **Node G7 (l.228–240): stationary phase with the explicit remainder.** In the far regime, for
`|ξ − λ| ≤ 1/(2V)` and `γ` in the stationary range (`sgn γ = −sgn λ`, `(π/2)T ≤ |γ| ≤ 10πT`,
`T = X|λ|`): `𝓜_{w,ξ}(1/2 + iγ) = c_± |ξ|^{-1/2} (|γ|/(2πe|ξ|))^{iγ} w(|γ|/(2π|ξ|))
+ O(X^{1/2} L^{2A+20} T^{-3/2})` (display l.234). Ingredient: [BKY13, Prop. 8.2, (8.9)–(8.10)].
OPEN. -/
def G7_StationaryPhase : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ,
    ∀ (X V : ℝ) (q : ℕ) (lam : ℝ), FarRegime A δ X V q lam → ∀ ξ ∈ Win lam V, ∀ γ : ℝ,
      γ * lam < 0 → π / 2 * (X * |lam|) ≤ |γ| → |γ| ≤ 10 * π * (X * |lam|) →
        ‖Mw A X ξ (1 / 2 + γ * I) - statMain A X lam ξ γ‖
          ≤ C * Real.sqrt X * Real.log X ^ (2 * A + 20) / ((X * |lam|) * Real.sqrt (X * |lam|))

/-- **Node G8, first use (l.240): `|𝒵| ≪ T L`.** In the far regime, for primitive `χ* mod r`,
`r ≤ q`: `𝒵` is finite and has `≪ T L` elements counted with multiplicity (`T = X|λ|`).
Proved from the Riemann–von Mangoldt local count in `G8_ZeroCount.lean`. -/
def G8_StatCount : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ,
    ∀ (X V : ℝ) (q : ℕ) (lam : ℝ), FarRegime A δ X V q lam →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive → r ≤ q →
        (Zst χ X lam).Finite ∧
          ∑ᶠ ρ ∈ Zst χ X lam, (mult χ ρ : ℝ) ≤ C * (X * |lam|) * Real.log X

/-- **Node G9 (l.240–251): `L²` of the main term.** In the far regime, for primitive `χ* mod r`,
`r ≤ q`: `∫_{|ξ−λ| ≤ 1/(2V)} |M(ξ, χ*)|² dξ ≪ |λ| X L^{2A+22}` (the integral exists).
Ingredients: Mellin inversion of `w`, Cauchy–Schwarz in `τ`, `v = log(|ξ|/|λ|)`, the Fejér
majorant and the local zero count (G8, second use). OPEN (its Fejér core is
`G9_Fejer.lean`, if present). -/
def G9_MainL2 : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ,
    ∀ (X V : ℝ) (q : ℕ) (lam : ℝ), FarRegime A δ X V q lam →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive → r ≤ q →
        IntegrableOn (fun ξ => ‖mainTerm χ A X lam ξ‖ ^ 2) (Win lam V) ∧
          ∫ ξ in Win lam V, ‖mainTerm χ A X lam ξ‖ ^ 2 ≤ C * |lam| * X * Real.log X ^ (2 * A + 22)

/-- **The per-character bound (assembly of G5–G9, l.217–251).** In the far regime, for primitive
`χ* mod r`, `r ≤ q`:
`∫_{|ξ−λ|≤1/(2V)} |S_w(ξ,χ*)|² ≪ |λ| X L^{2A+22} + V^{-1}(X L² + X^{1/2} L^{4A+42} + 1)`. -/
def PerCharBound : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ,
    ∀ (X V : ℝ) (q : ℕ) (lam : ℝ), FarRegime A δ X V q lam →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive → r ≤ q →
        ∫ ξ in Win lam V, ‖Sw A X ξ χ‖ ^ 2 ≤
          C * (|lam| * X * Real.log X ^ (2 * A + 22) +
            (X * Real.log X ^ 2 + Real.sqrt X * Real.log X ^ (4 * A + 42) + 1) / V)

end H4P.HL.D.Case1
