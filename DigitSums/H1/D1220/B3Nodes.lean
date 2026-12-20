import DigitSums.H1.D1220.B3Linear

/-!
# D1220 / (b3): the named nodes of the proof of `thm:typeI-level-one`

Paper 1 v4.3, proof of Theorem 1.2 (b3), l.1769-2003. The proof has three parts:

* **Low tail** (l.1776-1781, in the form of the shell reduction l.1500-1503): the
  integers `m < b^(n - ⌊εn/4⌋)` contribute trivially.  Node `Node_Tail`
  (stated for every `1`-bounded test function).
* **High parts** (l.1790-1857): on a top shell, expand the cell conditions in characters
  and decompose `F = Σ_i H_i + H_heavy + T` (prop:struct-decomp, used as an identity of
  digit functions, l.1793-1800); Step 1 (one-slope column bound of prop:sampler and
  rem:nonunit-slopes, exceptional slopes, bad specializations) bounds the Type I sum of
  `F - T = Σ_i H_i + H_heavy`.  Node `Node_DecompHigh`: there is a terminal combination
  `T` of twisted end-block cylinders of width `κ` (eq:Q1-kappa) with the per-cell mass
  bound eq:T-pointwise such that the Type I sum of `F - T` is `≪ N n^{-A}`.
* **Terminal part** (Steps 2-3, l.1858-2000): for every combination of twisted end-block
  cylinders on top cells with the shape and mass of eq:T-pointwise, the Type I sum is
  `≪ N n^{-A}` (endpoint cells, the tail `s_u > S_0`, eq:per-cylinder via Fejér
  truncation and the Dirichlet dichotomy).  Node `Node_Terminal`.  It involves no
  polynomial digit cell and no sampler.

The assembly `(b3) ⇐ Node_Tail ∧ Node_DecompHigh ∧ Node_Terminal` is proved in
`B3Assembly.lean`.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

/-! ## Twisted end-block cylinders (Section 4, l.1355-1360; used at l.1805-1815) -/

/-- Data of a base-`b` twisted end-block cylinder on a top cell
`z = {m : ⌊m / b^(n-l)⌋ = top, m ≡ rz mod b^l}`:
`f = 1_{Z_f} ∏_t e(u_t x_{R_t} / r0)`, where `Z_f ⊂ z` prescribes the digits in `pres`
(values `pval`) and each run `R_t = [i_t, j_t)` carries the twist `u_t`. -/
structure TwCyl where
  top : ℕ
  rz : ℕ
  r0 : ℕ
  pres : Finset ℕ
  pval : ℕ → ℕ
  runs : List (ℕ × ℕ × ℤ)

/-- The value `x_R(m) = ⌊m / b^i⌋ mod b^(j-i)` of the digit run `R = [i, j)`. -/
def runVal (b i j m : ℕ) : ℕ := (m / b ^ i) % b ^ (j - i)

/-- Evaluation of a twisted end-block cylinder at scale `N = b^n`, collar `l`. -/
noncomputable def TwCyl.eval (b n l : ℕ) (f : TwCyl) (m : ℕ) : ℂ :=
  if m / b ^ (n - l) = f.top ∧ m % b ^ l = f.rz ∧ ∀ i ∈ f.pres, digitBase b i m = f.pval i then
    (f.runs.map (fun x => ePhase ((x.2.2 : ℝ) * (runVal b x.1 x.2.1 m : ℝ) / (f.r0 : ℝ)))).prod
  else 0

/-- Shape constraints of l.1810-1813: the cell is a top cell, `(r0, b) = 1`,
`rad(b r0) | W = rad(b r)`, at most `K` prescribed interior digits and at most `K` runs,
all inside `[l, n - l)`. -/
def TwCyl.WF (b r n l : ℕ) (K : ℝ) (f : TwCyl) : Prop :=
  f.top < b ^ l ∧ f.rz < b ^ l ∧ 1 ≤ f.r0 ∧ Nat.Coprime f.r0 b ∧
  (∀ p : ℕ, p.Prime → p ∣ f.r0 → p ∣ b * r) ∧
  (∀ i ∈ f.pres, l ≤ i ∧ i < n - l) ∧ ((f.pres.card : ℕ) : ℝ) ≤ K ∧
  ((f.runs.length : ℕ) : ℝ) ≤ K ∧
  ∀ x ∈ f.runs, l ≤ x.1 ∧ x.1 < x.2.1 ∧ x.2.1 ≤ n - l

/-- A terminal combination `T = Σ_f c_f f`. -/
noncomputable def termEval (b n l : ℕ) (T : List (ℂ × TwCyl)) (m : ℕ) : ℂ :=
  (T.map (fun p => p.1 * p.2.eval b n l m)).sum

/-- Well-formed terminal combination: every cylinder satisfies `TwCyl.WF`, and on each top
cell the coefficient mass is at most `n^{c_T}` (eq:T-pointwise). -/
def TermWF (b r n l : ℕ) (K cT : ℝ) (T : List (ℂ × TwCyl)) : Prop :=
  (∀ p ∈ T, p.2.WF b r n l K) ∧
  ∀ τ ρ : ℕ, ((T.filter (fun p => decide (p.2.top = τ ∧ p.2.rz = ρ))).map
      (fun p => ‖p.1‖)).sum ≤ (n : ℝ) ^ cT

/-- `κ` of eq:Q1-kappa (l.1517-1521), with `δ = ε/100`. -/
noncomputable def kappaQ1 (b : ℕ) (ε : ℝ) : ℝ :=
  min (min (1 / 160000) ((ε / 100) * Real.log b / 10) / (100 * Real.log b))
    (min (1 / 100) (ε / 10000))

/-- The collar `l = ⌈κ n⌉` of the top cells (l.1801). -/
noncomputable def collar (b : ℕ) (ε : ℝ) (n : ℕ) : ℕ := ⌈kappaQ1 b ε * n⌉₊

/-! ## The three nodes -/

/-- **Node_Tail** (l.1776-1781 / l.1500-1503): the integers below `b^(n - ⌊εn/4⌋)`
contribute `≪ N n^{-A}` to the Type I sum, for every `1`-bounded test function. -/
def Node_Tail (b r C0 : ℕ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ C0 →
  ∀ ε A : ℝ, 0 < ε → ε < 1 / 100 → 0 < A →
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (G : ℕ → ℂ), (∀ m, ‖G m‖ ≤ 1) →
      ∀ (L R : ℕ), 1 ≤ L → L ≤ R → R ≤ b ^ n →
      ∀ (U0 Q0 : ℕ) (α : ℕ → ℂ),
        ((U0 : ℝ) * (Q0 : ℝ)) ≤ ((b ^ n : ℕ) : ℝ) ^ (1 - ε) →
        (∀ u, ‖α u‖ ≤ (tauK C0 u : ℝ)) →
        typeISum (radNat (b * r)) G
            ((Finset.Ico L R).filter (fun m => m < b ^ (n - ⌊ε * n / 4⌋₊))) U0 Q0 α
          ≤ C * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A)

/-- **Node_DecompHigh** (struct-decomp as an identity of digit functions, l.1790-1800,
plus Step 1, l.1830-1857): on a top shell `I ⊂ [b^{n-1}, b^n)` there is a well-formed
terminal combination `T` (width `κ`, at most `K_c log n` prescribed digits and runs,
per-cell mass `n^{c_T}`) such that the Type I sum of `F - T` is `≪ N n^{-A}`.
The constants `K_c, c_T` depend on `b, r, d, C_0, ε, A` (they come from `k, k'`).
The polynomials may have `nv ≥ n` digit variables (on the shell `F` restricts to
`n`-digit words, l.1503-1504). -/
def Node_DecompHigh (b r d C0 : ℕ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ d → 1 ≤ C0 →
  ∀ ε A : ℝ, 0 < ε → ε < 1 / 100 → 0 < A →
    ∃ Kc cT C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (nv : ℕ), n ≤ nv →
      ∀ (t : ℕ) (Q : MvPolynomial (Fin nv) ℤ) (Qs : Fin t → MvPolynomial (Fin nv) ℤ)
        (vs : Fin t → ℤ), Q.totalDegree ≤ d → (∀ j, (Qs j).totalDegree ≤ d) →
      ∀ (L R : ℕ), b ^ (n - 1) ≤ L → L ≤ R → R ≤ b ^ n →
      ∀ (U0 Q0 : ℕ) (α : ℕ → ℂ),
        ((U0 : ℝ) * (Q0 : ℝ)) ≤ ((b ^ n : ℕ) : ℝ) ^ (1 - ε) →
        (∀ u, ‖α u‖ ≤ (tauK C0 u : ℝ)) →
        ∃ T : List (ℂ × TwCyl),
          TermWF b r n (collar b ε n) (Kc * Real.log n) cT T ∧
          typeISum (radNat (b * r))
              (fun m => polyCellTest b r nv t Q Qs vs m - termEval b n (collar b ε n) T m)
              (Finset.Ico L R) U0 Q0 α
            ≤ C * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A)

/-- **Node_Terminal** (Steps 2-3, l.1858-2000): for every well-formed terminal combination
on a top shell, the Type I sum is `≪ N n^{-A}`, uniformly in the combination, for any
fixed `K_c, c_T`. -/
def Node_Terminal (b r C0 : ℕ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ C0 →
  ∀ ε A Kc cT : ℝ, 0 < ε → ε < 1 / 100 → 0 < A →
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (L R : ℕ), b ^ (n - 1) ≤ L → L ≤ R → R ≤ b ^ n →
      ∀ (U0 Q0 : ℕ) (α : ℕ → ℂ),
        ((U0 : ℝ) * (Q0 : ℝ)) ≤ ((b ^ n : ℕ) : ℝ) ^ (1 - ε) →
        (∀ u, ‖α u‖ ≤ (tauK C0 u : ℝ)) →
      ∀ T : List (ℂ × TwCyl), TermWF b r n (collar b ε n) (Kc * Real.log n) cT T →
        typeISum (radNat (b * r)) (termEval b n (collar b ε n) T) (Finset.Ico L R) U0 Q0 α
          ≤ C * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A)

end D1220.B3
