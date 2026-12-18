import DigitSums.H4P.HL.E.H0d_R15Scale
import DigitSums.H4P.HL.E.H0d_ChainScale

/-!
# Node H0d (Duet E seat): `thm:main-grh` item (2), second sentence — `Stmt.MidDegree`

Paper: v7.3 (`notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex`), `thm:main-grh` item (2) (l.78):
"For `5 ≤ d ≤ 8` at `H = ⌊X^{1/d}⌋` it [GRH] is used at one step only: the bound
`eq:all-center-L2` below at the single scale `V = H`, which handles the shift `h`. The higher
shifts `h², …, h^d` are handled with no GRH input, since `H² ≍ X^{2/d} > X^{8/33}`."
Proof in the paper: `rem:uncond-obstruction` (l.244) and the parenthesis at l.353 ("step
`k ∈ {2,…,d}` uses `eq:all-center-L2` solely at scale `V = H^k ≥ H²`, so for `5 ≤ d ≤ 8` at
`H = ⌊X^{1/d}⌋` all steps `k ≥ 2` hold using no GRH input via [MRT19, Prop. 3.4] and only `k = 1`
uses [Alp26]"), with `lem:parseval-sharp` (l.260–262), whose hypothesis is
"`eq:all-center-L2` holds at scale `V = H^k`" and `kη > θ`.

Frozen statement: `H4P.HL.C2.Stmt.MidDegree` (`C2/Headline.lean` l.140):
`MRT_MinorArc → ∀ d, 5 ≤ d → d ≤ 8 → AllCenterL2At (⌊X^{1/d}⌋) → ∀ s ≥ 1, NaturalScaleHL d d s`.
It matches v7.3 l.78 read as an implication (MRT for the higher shifts, the single-scale bound for
the shift `h`); SpecHL's `main_grh_mid_degree` (without the MRT hypothesis) is not what the paper
claims and is not used.

## Why D's child statements do not suffice

D's assembly (`R13.headline_of_childrenP`, `R16.headline_of_nodes`) takes the children of R15 in
the packaged form `R15ChildrenP`: "under `eq:all-center-L2` at level `θ`, for every `η ∈ (θ, 1/d]`,
there are `K, κ, w` with the children for every `k`, uniformly in `X^η ≤ H ≤ X^{1/d}`".
For `5 ≤ d ≤ 8` the only level available without GRH is `θ = 8/33` (MRT), and
`(8/33, 1/d]` is empty (`1/d ≤ 1/5 < 8/33`). The paper's argument is scale-by-scale (`kη > θ`
per step, not `η > θ`), and at step `k = 1` the bound is known only at `V = ⌊X^{1/d}⌋`, so the
children can only hold at the natural scale. Hence a new child statement is needed:
`R15ChildrenScale` below (OPEN), the natural-scale, scale-by-scale form of `R15ChildrenP`.

## Sub-node plan

* H0d.1 `H0d_Children.lean` — R15's children over a general range of `H` (bodies copied from D),
  bridges from D's uniform forms, R13 ⇒ `ParsevalSum` over any range. PROVED-if-compiles (DRAFT).
* H0d.2 `H0d_R15Scale.lean` — R15's contradiction over a general range (D's proof). DRAFT.
* H0d.3 `H0d_ChainScale.lean` — R1, R2, R3, R4, R5 at one scale `H(X)`. DRAFT.
* H0d.4 (this file) — the new child `R15ChildrenScale` (OPEN) and the assembly:
  `natural_of_childrenScale` (scale-by-scale `thm:reduction` at `H = ⌊X^{1/d}⌋`) and
  `midDegree_of_childrenScale : … → Stmt.MidDegree`. DRAFT.

Inputs used (all accepted): `C3.Inputs.SelbergUpperSieve`, `D.Inputs.SiegelWalfisz`,
`D.Inputs.PeluseThm33` (the same as D's `headline_of_childrenP`), and `C2.Inputs.MRT_MinorArc`
(a hypothesis of the frozen statement, through `C2.L2.allCenterL2_of_MRT`). No GRH input.
-/

open Finset Filter Topology Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3

namespace H4P.HL.E.H0d

/-- **H0d.4, the new child statement (OPEN): R15's children at the natural scale, scale by
scale.** If `eq:all-center-L2` holds at level `θ ∈ [0, 1/3)` with `θ < 2/d` (this covers every
step `k ≥ 2`: `V = H^k ≥ H² ≈ X^{2/d}`, i.e. `kη > θ` in `lem:parseval-sharp` for some `η < 1/d`),
and at the single scale `V = ⌊X^{1/d}⌋` (step `k = 1`), then for every choice `(e, B_b)` of
Peluse's exponent and `b`-bound there are `KappaData` with `C_Pel ≥ e`, `B_Pel ≥ B_b`, an
admissible `κ` and `w(X) → ∞` with `W(X) ≤ log X`, such that every step `k ∈ [1, d]` has, at
`H = ⌊X^{1/d}⌋`: the second moment (Selberg's upper sieve, l.534), R9 applied (`TransferT1`) and
R13 in its all-`y` form (`PairCorrMS`).

This is D's `R13.R15ChildrenP` with (i) `η ∈ (θ, 1/d]` replaced by the per-step condition of
`lem:parseval-sharp` and the single-scale bound for `k = 1`, (ii) the range `X^η ≤ H ≤ X^{1/d}`
replaced by `H = ⌊X^{1/d}⌋`. The `SecondMoment` and `TransferT1` parts do not use
`eq:all-center-L2`; D's uniform versions of them at the same `K, κ, w` imply these
(`H0d_Children.secondMomentG_of`, `transferT1G_of`). -/
def R15ChildrenScale : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ < 1 / 3 → H4P.SpecHL.AllCenterL2 θ →
    ∀ d : ℕ, 2 ≤ d → θ < 2 / (d : ℝ) →
      H4P.HL.C2.AllCenterL2At (fun X => (⌊X ^ (1 / (d : ℝ))⌋₊ : ℝ)) →
      ∀ e : ℝ, ∀ Bb : ℕ,
        ∃ K : KappaData, e ≤ K.Cpel ∧ (Bb : ℝ) ≤ K.Bpel ∧ ∃ κ : ℝ, K.Admissible κ ∧
          ∃ w : ℝ → ℕ, Tendsto w atTop atTop ∧
            (∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) ∧
            ∀ k ∈ Icc 1 d, SecondMomentG d k (NatRg d) w ∧ TransferT1G K κ d k (NatRg d) w ∧
              PairCorrMSG K κ d k (NatRg d) w

/-- **Scale-by-scale `thm:reduction` at the natural scale.** With Selberg's upper sieve,
Siegel–Walfisz, Peluse [Pel20, Thm 3.3] and the new child `R15ChildrenScale`: if
`eq:all-center-L2` holds at a level `θ ∈ [0, 1/3)` with `θ < 2/d` and at the single scale
`V = ⌊X^{1/d}⌋`, then `eq:HL-moment` holds at `H = ⌊X^{1/d}⌋` for every `s ≥ 1`. -/
theorem natural_of_childrenScale
    (hsieve : ∀ d : ℕ, 2 ≤ d → C3.Inputs.SelbergUpperSieve d)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hP : H4P.HL.D.Inputs.PeluseThm33)
    (h : R15ChildrenScale) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 3)
    (hL : H4P.SpecHL.AllCenterL2 θ) (d : ℕ) (hd : 2 ≤ d) (h2d : θ < 2 / (d : ℝ))
    (hAt : H4P.HL.C2.AllCenterL2At (fun X => (⌊X ^ (1 / (d : ℝ))⌋₊ : ℝ)))
    (s : ℝ) (hs : 1 ≤ s) : NaturalScaleHL d d s := by
  obtain ⟨e, _, Bb, hstep⟩ := H4P.HL.D.peluseStep_of_input hP d
  obtain ⟨K, hKC, hKB, κ, hκ, w, hw, hW, hk⟩ := h θ hθ0 hθ hL d hd h2d hAt e Bb
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hη : (0 : ℝ) < 1 / (2 * (d : ℝ)) := by positivity
  have hadm : AdmissibleScale d (1 / (2 * (d : ℝ))) (fun X => ⌊X ^ (1 / (d : ℝ))⌋₊) :=
    DigitSums.H4P.HL.C.natural_scale_admissible_half d (by omega)
  have hRg := natRg_in_range d hadm
  have hV : ∀ k ∈ Icc 1 d, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      C3.R5BU.VmaxAllBU d k (w X) X ⌊X ^ (1 / (d : ℝ))⌋₊ ≤ ε := by
    intro k hk' ε hε
    have hk1 := mem_Icc.1 hk'
    obtain ⟨h1, h2, h3⟩ := hk k hk'
    have hN : NodeHypsG K κ d k (NatRg d) w :=
      ⟨h1, h2, peluseStepG_of hRg K (hstep K hKC hKB k hk1.1 hk1.2 _ hη w hW),
        parsevalSumBG_of_G (parsevalSumG_of_pairCorrG K κ d k (NatRg d) w h3)⟩
    filter_upwards [vbuSmallG_k_of_nodes K κ hκ d k hd hk1.1 hk1.2 _ hη (NatRg d) hRg w hw hW
      hN ε hε] with X hX
    exact hX ⌊X ^ (1 / (d : ℝ))⌋₊ rfl
  have h2 := l2_at_scale hSW d hd hη (fun X => ⌊X ^ (1 / (d : ℝ))⌋₊) hadm w hw hW hV
  exact hls_at_scale d hη (hsieve d hd) (fun X => ⌊X ^ (1 / (d : ℝ))⌋₊) hadm h2 s hs

/-- **H0d: `thm:main-grh` item (2), second sentence (`Stmt.MidDegree`, frozen).** From the same
PUBLISHED Inputs as D's `headline_of_childrenP` (Selberg upper sieve, Siegel–Walfisz, Peluse) and
the new child `R15ChildrenScale`. Inside the statement: MRT [MRT19, Prop. 3.4] gives
`eq:all-center-L2` at level `8/33 < 2/8 ≤ 2/d` (`C2.L2.allCenterL2_of_MRT`), which handles the
steps `k ≥ 2`; the single-scale bound at `V = ⌊X^{1/d}⌋` handles `k = 1`. -/
theorem midDegree_of_childrenScale
    (hsieve : ∀ d : ℕ, 2 ≤ d → C3.Inputs.SelbergUpperSieve d)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hP : H4P.HL.D.Inputs.PeluseThm33)
    (h : R15ChildrenScale) : H4P.HL.C2.Stmt.MidDegree := by
  intro hMRT d hd5 hd8 hAt s hs
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h2d : (8 / 33 : ℝ) < 2 / (d : ℝ) := by
    rw [lt_div_iff₀ hd0]
    have : (d : ℝ) ≤ 8 := by exact_mod_cast hd8
    linarith
  exact natural_of_childrenScale hsieve hSW hP h (8 / 33) (by norm_num) (by norm_num)
    (H4P.HL.C2.L2.allCenterL2_of_MRT hMRT) d (by omega) h2d hAt s hs

end H4P.HL.E.H0d
