import Mathlib
import DigitSums.H4P.SpecHL

/-!
# `H4P.HL.C2.Inputs` — named published inputs on the headline path of the H4 paper (v7.1)

Every published input is a `def … : Prop`, passed as an explicit hypothesis; there is no `axiom`.

* `H4P.SpecHL.Inputs.DirichletGRH` — GRH for Dirichlet `L`-functions, [Alp26]. Defined in
  `SpecHL.lean` (not repeated here); used by `lem:grh-L2` (v7.1 l.193) only.
* `Inputs.MRT_MinorArc` (below) — [MRT19, Proposition 3.4] = Matomäki–Radziwiłł–Tao,
  *Correlations of the von Mangoldt and higher divisor functions I. Long shift ranges*,
  arXiv:1707.01315, Proposition 3.4 ("Minor arc estimate", label `minor`), parts (i) and (ii).
  Used by `thm:main-grh` (1) and (2) (v7.1 l.80–81) through `rem:uncond-obstruction` (l.273).
  The block below (`dk`, `Sf`, `Sf_vM`, `shiftedL2`, `Inputs.MRT_MinorArc`) is moved VERBATIM
  from Duet B's `HL/L2_MRT.lean` (origin/duetB/lean-h4-2026-12-17, 139b68a0; moderator rulings
  PR 10 05:46, PR 5 08:36 and 09:56 "acceptable"), namespace `H4P.HL.L2` → `H4P.HL.C2`.
  The transcription notes are in `C2/L2/L2_MRT.lean`'s module docstring.

Further published inputs needed by the proof of `thm:reduction` (Peluse [Pel20, Theorem 3.3],
Siegel–Walfisz, the Selberg upper-bound sieve, Tao–Ziegler [TZ18], Blomer–Khan–Young
[BKY13, Proposition 8.2], the Riemann–von Mangoldt local zero count and the truncated explicit
formula for `ψ(x,χ)`) are listed in `notes/duet/out/lean-h4c/headline/TREE.md` (§ Inputs); none is
transcribed yet.
-/

open MeasureTheory Set Filter
open H4P.SpecHL

namespace H4P.HL.C2

/-! ### The verbatim input -/

/-- `d_k(n)`, the `k`-th divisor function, as the `k`-th Dirichlet power of `ζ = 1` (READING). -/
noncomputable def dk (k : ℕ) (n : ℕ) : ℝ :=
  (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n : ℝ)

/-- `S_f(α) = ∑_n f(n) 1_{(X,2X]}(n) e(nα)`. For `f = vM` this is `H4P.SpecHL.S` (`Sf_vM`). -/
noncomputable def Sf (f : ℕ → ℝ) (X α : ℝ) : ℂ := ∑ n ∈ win X, (f n : ℂ) * e (n * α)

theorem Sf_vM : Sf vM = S := rfl

/-- `∫_{θ ∈ U} |S_f(a/q + θ)|² dθ`. -/
noncomputable def shiftedL2 (f : ℕ → ℝ) (X : ℝ) (a : ℤ) (q : ℕ) (U : Set ℝ) : ℝ :=
  ∫ θ in U, ‖Sf f X ((a : ℝ) / (q : ℝ) + θ)‖ ^ 2

/-- **Admitted input** (moderator rulings PR 10 05:46, PR 5 08:36): MRT, *Correlations I*,
Proposition 3.4 (i)+(ii), quantified as in the source (see the module docstring). UNCOMPILED.

Source sentences (MRT, `MRT-CorrelationsI-1707.01315.tex`): line 155, "$d_k$ ... is the
$k^{\operatorname{th}}$ divisor function"; line 401, "We use $A = O(B)$, $A \ll B$, or
$B \gg A$ to denote the bound $|A| \leq C B$ for some constant $C$."

TRANSCRIPTION NOTE (moderator ruling, PR 5, 2026-12-17 09:56Z: "acceptable"). Two readings are
recorded here. (1) `d_k` is the coefficient sequence of `ζ^k`, i.e. the `k`-th Dirichlet power of
`ζ = 1` (`dk` above); this is the definition, the source gives no other. (2) The `≪` in the
integration ranges and in the range of `β` is read as "for all fixed `c > 0` there is `C`"
(`∀ c₁ c₂ ... ∃ C`, `∀ c₃ c₄ ... ∃ C`); this is the meaning of the source's convention (line 401)
that implied constants may depend on fixed constants. -/
def Inputs.MRT_MinorArc : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
  ∀ A : ℝ, 0 < A → ∀ k : ℕ, 2 ≤ k →
  ∃ B₀ : ℝ, ∀ B : ℝ, 0 < B → B₀ ≤ B →
    -- (i): `B'` sufficiently large depending on `A, B, k`
    (∃ B'₀ : ℝ, ∀ B' : ℝ, 0 < B' → B'₀ ≤ B' →
      ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ → ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ a : ℤ, Int.gcd a q = 1 →
        ∀ f : ℕ → ℝ, (f = vM ∨ f = dk k) →
          shiftedL2 f X a q
              {θ | c₁ * (X⁻¹ * Real.log X ^ B') ≤ |θ| ∧ |θ| ≤ c₂ * X ^ (-(1 / 6 : ℝ) - ε)}
            ≤ C * (X * Real.log X ^ (-A))) ∧
    -- (ii): every `σ ≥ 8/33`, every admissible centre `β`; `C` does not depend on `σ`
    (∀ c₃ c₄ : ℝ, 0 < c₃ → 0 < c₄ → ∃ C : ℝ, ∀ σ : ℝ, 8 / 33 ≤ σ → ∀ X : ℝ, 2 ≤ X →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ a : ℤ, Int.gcd a q = 1 →
        ∀ f : ℕ → ℝ, (f = vM ∨ f = dk k) →
        ∀ β : ℝ, c₄ * X ^ (-(1 / 6 : ℝ) - ε) ≤ |β| → |β| ≤ 1 / ((q : ℝ) * Real.log X ^ B) →
          shiftedL2 f X a q {θ | |θ - β| ≤ c₃ * X ^ (-σ - ε)} ≤ C * (X * Real.log X ^ (-A)))

end H4P.HL.C2
