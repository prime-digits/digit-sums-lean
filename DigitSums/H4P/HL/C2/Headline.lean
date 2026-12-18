import Mathlib
import DigitSums.H4P.SpecHL
import DigitSums.H4P.HL.C2.Inputs

/-!
# `H4P.HL.C2.Headline` — FOR FREEZE: Theorem 1.1, Theorem 1.2 and Lemma 2.1 of the H4 paper v7.1

**STATEMENT FILE. Every theorem below is `:= by sorry` BY DESIGN. To be checked and frozen by the
moderator before any proof is built on it.** Proofs go elsewhere (`C2/Assembly.lean` derives the
headline from the node statements with standard axioms only).

Paper: `notes/duet/out/lean-h4c/final-papers/v7.1/H4-final-v7.1.tex` (v7.1; same labels as v7).
* `thm:main-grh` (l.71–84) ↦ `Stmt.MainGRH` (main display `eq:HL-moment`, l.73–76),
  `Stmt.MainGRH_ae` ("In particular … outside a set of `o(X^{1/d})` exceptions", l.77),
  `Stmt.MainGRH_natural` (the natural scale `H = ⌊X^{1/d}⌋` named in l.77–80),
  `Stmt.SmallDegree`, `Stmt.SmallDegree_natural` (item (1), l.80),
  `Stmt.MidDegree` (item (2), second sentence, l.81).
* `thm:reduction` (l.90–92) ↦ `Stmt.Reduction`.
* `lem:grh-L2` (l.193–195) ↦ `Stmt.GrhL2`.
* `eq:all-center-L2` (l.85–88) ↦ `H4P.SpecHL.AllCenterL2` (reused, see below).

## Definitions reused from `H4P.SpecHL` (checked against v7.1, Notation l.49–67)
* `T d X h = ∑_{x ∈ win X} ∏_{j=0}^{d} Λ(x + shift h j)` with `shift h 0 = 0`, `shift h j = h^j`
  (`j ≥ 1`): this is v7.1's `T_d(X;h) = ∑_{X<x≤2X} Λ(x) ∏_{j=1}^{d} Λ(x + h^j)` (position 0
  carries `x`, l.54); `win X = (⌊X⌋₊, ⌊2X⌋₊]` is the set of integers `X < x ≤ 2X` (`X ≥ 0`).
* `nu d h p = |{0, h, …, h^d} mod p|`, `Sd d h = ∏'_p (1 - ν_p(h)/p)/(1 - 1/p)^{d+1}` (Mathlib
  unconditional `tprod`; v7.1 l.56–58 asserts convergence: proving `Multipliable` for every
  `h ≥ 1` is tree node R0 — if it failed, `tprod` would read `1`).
* `distZ`, `majorArcs X b D` (`q ≤ (log X)^b`, `(a,q) = 1`, `‖α - a/q‖ ≤ (log X)^D / X`),
  `minorArcs = (majorArcs)ᶜ`, both `1`-periodic subsets of `ℝ` (l.59–64);
  `S X α = ∑_{X<n≤2X} Λ(n) e(nα)` (l.65).
* `AllCenterL2 θ` = `eq:all-center-L2` at level `θ` (l.85–88): `∀ A δ > 0, ∃ b D > 0, ∃ C,
  ∀ X ≥ 2, ∀ V ∈ [X^{θ+δ}, X], ∀ t, ∫_{[t, t+1/V] ∩ 𝔪_{b,D}} |S|² ≤ C X (log X)^{-A}`
  (an arc `J ⊂ 𝕋` of length `1/V ≤ 1` is lifted to `[t, t + 1/V] ⊂ ℝ`).
* `avgPow H s g = H^{-1} ∑_{1≤h≤H} |g h|^s` (= `‖g‖^s_{L^s(h≤H)}`, l.67);
  `momentHL d s X H` = left side of `eq:HL-moment`;
  `NaturalScaleHL d d s` = `momentHL d s X ⌊X^{1/d}⌋₊ → 0`.
* `Inputs.DirichletGRH` (GRH for all Dirichlet `L`, [Alp26]).
Not reused: `SpecHL.HLMoment` / `AdmissibleScale` (reading R1 "for every function `H(X)` with
`X^η ≤ H(X) ≤ X^{1/d}` eventually") — at `η = 1/d` that reading is vacuous (no such function on
`X ∈ ℝ`), see finding H1 in TREE.md. v7.1's "uniformly for `X^η ≤ H ≤ X^{1/d}`" is transcribed
literally as `HLUniform` below; `Assembly.lean` proves `HLUniform → SpecHL.HLMoment`.

## Reading choices (each listed in TREE.md § Findings)
* H1. `o_{d,η,s}(1)` "uniformly for `X^η ≤ H ≤ X^{1/d}`" = `∀ ε > 0, ∀ᶠ X, ∀ H ∈ ℕ` in the range,
  `momentHL ≤ ε` (`H` is an integer: `L^s(h ≤ H)` is normalised counting measure on `{1,…,H}`).
* H2. "for all `h ≤ X^{1/d}` outside a set of `o(X^{1/d})` exceptions" with "`+o(1)`" =
  for every `ε > 0`, `#{1 ≤ h ≤ X^{1/d} : |T_d(X;h)/X − 𝔖_d(h)| > ε} / X^{1/d} → 0`.
* H3. Item (1) "uses no GRH input" = the statement with `Inputs.MRT_MinorArc` in place of
  `Inputs.DirichletGRH`, for `η ∈ (8/33, 1/d]` (it includes `H = ⌊X^{1/d}⌋`: `Stmt.SmallDegree_natural`).
* H4. Item (2), second sentence ("for `5 ≤ d ≤ 8` at `H = ⌊X^{1/d}⌋` [GRH] is used at one step
  only: the bound `eq:all-center-L2` at the single scale `V = H`") = natural-scale `eq:HL-moment`
  from `Inputs.MRT_MinorArc` plus `AllCenterL2At (fun X => ⌊X^{1/d}⌋₊)` (Duet B's definition,
  finding F7). Its proof needs a scale-by-scale form of `thm:reduction` (tree node H0d).
* H5. Constants depending on `d` only / "no uniformity in `d`": built into the quantifier order.
  "No explicit rate", `κ(d)`, `L_max(d)` (l.84): no mathematical claim, not transcribed.
* H6. INPUT SLOT. The paper's statements name only [Alp26] and [MRT19, Prop. 3.4]. The proof of
  `thm:reduction` uses further published results (Peluse [Pel20, Thm 3.3], Siegel–Walfisz, …,
  TREE.md § Inputs). Under the standard "Lean-checked assuming published inputs as named
  Inputs", the final theorem is `Inputs.ReductionInputs → Stmt.Reduction` where
  `Inputs.ReductionInputs` is the conjunction of those transcriptions, each to be approved
  separately. What is frozen here is the conclusion and the paper's own hypotheses.
-/

open Filter Finset
open H4P.SpecHL

namespace H4P.HL.C2

/-! ### New definitions -/

/-- `eq:HL-moment` read literally (H1): for fixed `d, η, s`,
`H^{-1} ∑_{1≤h≤H} |T_d(X;h)/X − 𝔖_d(h)|^s = o(1)` as `X → ∞`, uniformly in integers
`X^η ≤ H ≤ X^{1/d}`. -/
def HLUniform (d : ℕ) (η s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ H : ℕ,
    X ^ η ≤ (H : ℝ) → (H : ℝ) ≤ X ^ (1 / (d : ℝ)) → momentHL d s X H ≤ ε

/-- The number of exceptional steps `1 ≤ h ≤ X^{1/d}` with `|T_d(X;h)/X − 𝔖_d(h)| > ε`. -/
noncomputable def excCount (d : ℕ) (ε X : ℝ) : ℕ :=
  ((Icc 1 ⌊X ^ (1 / (d : ℝ))⌋₊).filter (fun h => ε < |T d X h / X - Sd d h|)).card

/-- "`T_d(X;h) = (𝔖_d(h) + o(1)) X` for all `h ≤ X^{1/d}` outside a set of `o(X^{1/d})`
exceptions" (H2). -/
def AlmostAllSteps (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun X : ℝ => (excCount d ε X : ℝ) / X ^ (1 / (d : ℝ))) atTop (nhds 0)

/-- `eq:all-center-L2` at the single scale `V = V(X)` (H4; Duet B's `SpecHL.AllCenterL2At`,
finding F7, copied verbatim): for every `A > 0` there are `b, D > 0` and `C` such that for all
`X ≥ 2` and all arcs `J = [t, t + 1/V(X)]`, `∫_{J ∩ 𝔪_{b,D}} |S(α)|² dα ≤ C X (log X)^{-A}`. -/
def AllCenterL2At (V : ℝ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∃ C : ℝ,
    ∀ X : ℝ, 2 ≤ X → ∀ t : ℝ,
      ∫ α in Set.Icc t (t + 1 / V X) ∩ minorArcs X b D, ‖S X α‖ ^ 2
        ≤ C * X * Real.log X ^ (-A)

/-! ### The statements (as `Prop`s, so that implications between them can be proved) -/

namespace Stmt

/-- **`lem:grh-L2` (v7.1 l.193–195).** Using GRH for Dirichlet `L`-functions [Alp26], for every
`A > 0` and `δ > 0` there exist `b, D > 0` such that `eq:all-center-L2` holds for all `X ≥ 2`,
all `V ∈ [X^δ, X]` and all arcs of length `1/V`; i.e. `AllCenterL2 0`. -/
def GrhL2 : Prop := Inputs.DirichletGRH → AllCenterL2 0

/-- **`thm:reduction` (v7.1 l.90–92).** Let `θ ∈ [0, 1/3)` and suppose `eq:all-center-L2` holds at
level `θ`. Then for every fixed `d ≥ 2`, `η ∈ (θ, 1/d]` and `1 ≤ s < ∞`, `eq:HL-moment` holds
uniformly for `X^η ≤ H ≤ X^{1/d}`. (Input slot: H6.) -/
def Reduction : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ < 1 / 3 → AllCenterL2 θ →
    ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, θ < η → η ≤ 1 / (d : ℝ) → ∀ s : ℝ, 1 ≤ s → HLUniform d η s

/-- **`thm:main-grh`, main display (v7.1 l.71–76)**, with GRH [Alp26] as the input (the proof
uses it for `d ≥ 5`, and for `2 ≤ d ≤ 4` with `η ≤ 8/33`; with it, every case is covered). -/
def MainGRH : Prop :=
  Inputs.DirichletGRH →
    ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, 0 < η → η ≤ 1 / (d : ℝ) → ∀ s : ℝ, 1 ≤ s → HLUniform d η s

/-- **`thm:main-grh`, "In particular" (v7.1 l.77)** (H2). -/
def MainGRH_ae : Prop := Inputs.DirichletGRH → ∀ d : ℕ, 2 ≤ d → AlmostAllSteps d

/-- **`thm:main-grh` at the natural scale `H = ⌊X^{1/d}⌋`** (named in l.77–80). -/
def MainGRH_natural : Prop :=
  Inputs.DirichletGRH → ∀ d : ℕ, 2 ≤ d → ∀ s : ℝ, 1 ≤ s → NaturalScaleHL d d s

/-- **`thm:main-grh` item (1) (v7.1 l.80)** (H3): for `2 ≤ d ≤ 4` and `η ∈ (8/33, 1/d]` the
asymptotic holds with no GRH input, using [MRT19, Proposition 3.4]. -/
def SmallDegree : Prop :=
  Inputs.MRT_MinorArc →
    ∀ d : ℕ, 2 ≤ d → d ≤ 4 → ∀ η : ℝ, 8 / 33 < η → η ≤ 1 / (d : ℝ) →
      ∀ s : ℝ, 1 ≤ s → HLUniform d η s

/-- Item (1) "in particular at `H = ⌊X^{1/d}⌋`". -/
def SmallDegree_natural : Prop :=
  Inputs.MRT_MinorArc → ∀ d : ℕ, 2 ≤ d → d ≤ 4 → ∀ s : ℝ, 1 ≤ s → NaturalScaleHL d d s

/-- **`thm:main-grh` item (2), second sentence (v7.1 l.81)** (H4): for `5 ≤ d ≤ 8` at
`H = ⌊X^{1/d}⌋`, GRH enters only through `eq:all-center-L2` at the single scale `V = H`. -/
def MidDegree : Prop :=
  Inputs.MRT_MinorArc → ∀ d : ℕ, 5 ≤ d → d ≤ 8 →
    AllCenterL2At (fun X => (⌊X ^ (1 / (d : ℝ))⌋₊ : ℝ)) →
      ∀ s : ℝ, 1 ≤ s → NaturalScaleHL d d s

end Stmt

/-! ### The theorems (FOR FREEZE; `sorry` by design) -/

/-- `lem:grh-L2`. -/
theorem grh_L2 : Stmt.GrhL2 := by
  sorry

/-- `thm:reduction` (input slot H6). -/
theorem reduction : Stmt.Reduction := by
  sorry

/-- `thm:main-grh`, main display. -/
theorem main_grh : Stmt.MainGRH := by
  sorry

/-- `thm:main-grh`, density form. -/
theorem main_grh_ae : Stmt.MainGRH_ae := by
  sorry

/-- `thm:main-grh` at `H = ⌊X^{1/d}⌋`. -/
theorem main_grh_natural : Stmt.MainGRH_natural := by
  sorry

/-- `thm:main-grh` (1). -/
theorem main_small_degree : Stmt.SmallDegree := by
  sorry

/-- `thm:main-grh` (1) at `H = ⌊X^{1/d}⌋`. -/
theorem main_small_degree_natural : Stmt.SmallDegree_natural := by
  sorry

/-- `thm:main-grh` (2), second sentence. -/
theorem main_mid_degree : Stmt.MidDegree := by
  sorry

end H4P.HL.C2
