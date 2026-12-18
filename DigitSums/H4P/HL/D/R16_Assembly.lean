import DigitSums.H4P.HL.D.R2_BaseTerm
import DigitSums.H4P.HL.C3.R1_ReduceToL2
import DigitSums.H4P.HL.C3.R3_SingularTailL2
import DigitSums.H4P.HL.C3.R5_WTrickBU
import DigitSums.H4P.HL.C3.G1_ScaleReduce
import DigitSums.H4P.HL.C2.Assembly

/-!
# Node R16 (Duet D): `thm:reduction` assembled from the node statements

Paper: `notes/duet/out/lean-h4c/final-papers/v7.1/H4-final-v7.1.tex`, proof of Theorems 1.1/1.2
(l.503–560). The proof of `thm:reduction` runs:

1. Hölder + Selberg's upper sieve reduce `eq:HL-moment` to `s = 2` (R1 = R1a + R1b,
   `C3/R1_ReduceToL2.reduction_of_L2`);
2. choose `w = w(X) → ∞` slowly with `W ≤ (log log X)^{1/100}` (R14);
3. bottom-up telescoping, triangle inequality in `L²(h ≤ H)` (R4,
   `C3/R4_Telescope.bottomUp_reduction_ptwise`);
4. base term `S_{d,d+1} = 𝔖_{d,w} + o(1)` by Siegel–Walfisz (R2, `D/R2_BaseTerm.baseTerm`);
5. `‖𝔖_{d,w} − 𝔖_d‖_{L²} = o(1)` (R3, `C3/R3_SingularTailL2.singular_tail_L2_Sdw`);
6. for each `k ∈ {1,…,d}`, the W-trick reduces the step to `max_{(b,r) adm} Ṽ^bu_k = o(1)`
   (R5, `C3/R5_WTrickBU.stepBU_of_Vbu_goal`);
7. `max_{(b,r) adm} Ṽ^bu_k = o(1)` (l.516–560: Fubini R6, exceptional set R7, majorant R8,
   transference R9, Peluse R10–R11, pigeonhole R12, Parseval R13, contradiction R15).

This file proves the assembly 1–6: `Stmt.Reduction` follows from the two PUBLISHED Inputs used in
1–6 (`SelbergUpperSieve`, `SiegelWalfisz`) and the statement `VbuGoal` of step 7 (the conclusion
of R15, still OPEN). With `C3/G1_ScaleReduce` and `C2/Assembly` it also gives the whole headline
from `VbuGoal`, the two cases of `lem:grh-L2` (G1's `Case1`, `Case2`, still OPEN) and those
Inputs (`headline_of_nodes`).

Main results:
* `hsing_of_tendsto` : R3 in the hypothesis form `hsing` of R4, along any `w(X) → ∞`.
* `hlUniform_two_of_Vbu` : `HLUniform d η 2` from SW and the step-7 goal for a given `w`.
* `reduction_of_VbuGoal` : **R16** `SelbergUpperSieve ∧ SiegelWalfisz ∧ VbuGoal → Stmt.Reduction`.
* `headline_of_nodes` : the five headline statements from the above and G1's two cases.
-/

open Finset Filter Topology Real
open H4P.SpecHL H4P.HL2a H4P.HL.C3

namespace H4P.HL.D

/-- `R4`'s `Sdk` and `R5BU`'s `SdkBU` are the same function (same body). -/
theorem Sdk_eq_SdkBU (d k w : ℕ) (X : ℝ) (h : ℕ) : Sdk d k w X h = R5BU.SdkBU d k w X h := rfl

/-- `R4`'s `SdTrunc` and `R0`'s `Sdw` are the same function (same body). -/
theorem SdTrunc_eq_Sdw (d w h : ℕ) : SdTrunc d w h = Sdw d w h := rfl

/-- **Step 7 goal for one `w`** (eq:Vk-goal, bottom-up, l.516): for every `k ∈ {1,…,d}`,
`max_{(b,r) adm} Ṽ^bu_k(X;b,r,w(X)) → 0`, uniformly in integers `X^η ≤ H ≤ X^{1/d}`. -/
def VbuSmall (d : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ k ∈ Icc 1 d, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ H : ℕ,
    X ^ η ≤ (H : ℝ) → (H : ℝ) ≤ X ^ (1 / (d : ℝ)) → R5BU.VmaxAllBU d k (w X) X H ≤ ε

/-- **Step 7 (the conclusion of R15, OPEN).** Under `eq:all-center-L2` at level `θ`, for every
`d ≥ 2` and `η ∈ (θ, 1/d]` there is `w(X) → ∞` with `W(X) ≤ log X` eventually such that
`max_{(b,r) adm} Ṽ^bu_k(X;b,r,w(X)) = o(1)` for every `k ∈ {1,…,d}`, uniformly in
`X^η ≤ H ≤ X^{1/d}`. -/
def VbuGoal : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ < 1 / 3 → AllCenterL2 θ →
    ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, θ < η → η ≤ 1 / (d : ℝ) →
      ∃ w : ℝ → ℕ, Tendsto w atTop atTop ∧
        (∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) ∧ VbuSmall d η w

/-- R3 in the hypothesis form `hsing` of R4 along any `w(X) → ∞` (`d ≥ 1`, `η > 0`). -/
theorem hsing_of_tendsto (d : ℕ) (hd : 1 ≤ d) (η : ℝ) (hη : 0 < η) (w : ℝ → ℕ)
    (hw : Tendsto w atTop atTop) :
    UnifL2Small d η fun X h => SdTrunc d (w X) h - Sd d h := by
  intro ε hε
  obtain ⟨w₀, hw₀⟩ := singular_tail_L2_Sdw d hd ε hε
  filter_upwards [hw.eventually_ge_atTop w₀, eventually_gt_atTop (0 : ℝ)] with X hX hX0 H hH1 _
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 η) hH1
  have hH : 1 ≤ H := by exact_mod_cast hHpos
  exact hw₀ (w X) hX H hH

/-- Steps 3–6 for one `w`: `HLUniform d η 2` from Siegel–Walfisz and the step-7 goal. -/
theorem hlUniform_two_of_Vbu (hSW : Inputs.SiegelWalfisz) (d : ℕ) (hd : 2 ≤ d) (η : ℝ)
    (hη : 0 < η) (w : ℝ → ℕ) (hw : Tendsto w atTop atTop)
    (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) (hV : VbuSmall d η w) :
    H4P.HL.C2.HLUniform d η 2 := by
  refine bottomUp_reduction_ptwise d η w ?_ (hsing_of_tendsto d (by omega) η hη w hw) ?_
  · intro ε hε
    filter_upwards [baseTerm hSW d w hW ε hε] with X hX h _ _
    exact hX h
  · intro k hk
    have hk' := mem_Icc.1 hk
    have hW4 : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log (4 * X) := by
      filter_upwards [hW, eventually_gt_atTop (0 : ℝ)] with X hX hX0
      exact hX.trans (Real.log_le_log hX0 (by linarith))
    exact R5BU.stepBU_of_Vbu_goal d k hk'.1 hk'.2 hη w hW4 (hV k hk)

/-- **Node R16 (`thm:reduction`, assembly).** Selberg's upper sieve, Siegel–Walfisz and the
step-7 goal `VbuGoal` give `thm:reduction` (`Stmt.Reduction`, frozen in `C2/Headline.lean`). -/
theorem reduction_of_VbuGoal (hsieve : ∀ d : ℕ, 2 ≤ d → C3.Inputs.SelbergUpperSieve d)
    (hSW : Inputs.SiegelWalfisz) (hV : VbuGoal) : H4P.HL.C2.Stmt.Reduction := by
  refine reduction_of_L2 hsieve ?_
  intro θ hθ0 hθ hL d hd η hθη hη
  obtain ⟨w, hw, hW, hVw⟩ := hV θ hθ0 hθ hL d hd η hθη hη
  exact hlUniform_two_of_Vbu hSW d hd η (lt_of_le_of_lt hθ0 hθη) w hw hW hVw

/-- **The headline from the node statements.** With the PUBLISHED Inputs (Selberg upper sieve,
Siegel–Walfisz; GRH [Alp26] and MRT [MRT19, Prop. 3.4] appear inside the statements), the step-7
goal `VbuGoal` (R15) and the two cases of `lem:grh-L2` (G1's `Case1`, `Case2`), all five proved
headline statements of `C2/Assembly.headline_of` follow. -/
theorem headline_of_nodes (hsieve : ∀ d : ℕ, 2 ≤ d → C3.Inputs.SelbergUpperSieve d)
    (hSW : Inputs.SiegelWalfisz) (hV : VbuGoal)
    (h1 : H4P.SpecHL.Inputs.DirichletGRH → Case1) (h2 : H4P.SpecHL.Inputs.DirichletGRH → Case2) :
    H4P.HL.C2.Stmt.MainGRH ∧ H4P.HL.C2.Stmt.MainGRH_natural ∧ H4P.HL.C2.Stmt.MainGRH_ae ∧
      H4P.HL.C2.Stmt.SmallDegree ∧ H4P.HL.C2.Stmt.SmallDegree_natural :=
  H4P.HL.C2.headline_of (reduction_of_VbuGoal hsieve hSW hV) (grhL2_of_cases h1 h2)

end H4P.HL.D
