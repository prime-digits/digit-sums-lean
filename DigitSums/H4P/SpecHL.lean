import Mathlib

/-!
# H4P.SpecHL — statements of the five Hardy–Littlewood-part main results of the H4 paper

Statements only (every theorem is `:= by sorry` by design). This file is meant to be checked and
frozen by the moderator before any proof is built on it.

Statement source: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3), Section 1:
* `thm:reduction`      (lines 68–78)   ↦ `reduction`
* `thm:main-grh`       (lines 80–91)   ↦ `main_grh`, `main_grh_small_degree`, `main_grh_mid_degree`
* `cor:digits`         (lines 95–106)  ↦ `cor_digits_single`, `cor_digits_peel`,
                                         `cor_digits_single_slot`, `cor_digits_low`
* `thm:ur-uniform`     (lines 114–123) ↦ `ur_uniform`
* `cor:prime-tuples`   (lines 125–127) ↦ `prime_tuples`
Definitions used by them: v3 lines 45–62 (`T_d`, `𝔖_d`, `𝔐_{b,D}`, `𝔪_{b,D}`, `S(α)`), plus
`Λ_W` (line 257), `S_χ` and the single-slot bound (lines 576–579), the dual-function form
(line 617) and the normalisation of `U^r(ℤ/Mℤ)` (line 647).

The only outside input is `Inputs.DirichletGRH` (GRH for Dirichlet L-functions, [Alp26]), taken as
an explicit hypothesis. There is no `axiom` in this file.

## Global reading choices (each is a finding in `notes/duet/out/lean-h4/SPECHL-FINDINGS.md`)

* **R0 (position 0 has shift 0).** The paper writes the pattern `x, x+h, …, x+h^d` but defines
  `T_d(X;h) = ∑ ∏_{j=0}^{d} Λ(x+h^j)`, whose `j = 0` factor is literally `Λ(x+1)`, while
  `ν_p(h) = |{0,h,…,h^d} mod p|` uses shift `0`. Read literally the main theorem is false
  (finding F1). We use `shift h 0 = 0`, `shift h j = h^j` (`j ≥ 1`) everywhere a slot index `j`
  is attached to `x + h^j` (in `T_d`, `𝔖_d`, `T_{d,J}`, and the digit conditions of
  `cor:digits`).
* **R1 (`o(1)` with `X^η ≤ H ≤ X^{1/d}`).** "For every `X^η ≤ H ≤ X^{1/d}` … `= o_{d,η,s}(1)`" is
  read as: for every choice `H = H(X) ∈ ℕ` with `X^η ≤ H(X) ≤ X^{1/d}` for all large `X`, the
  quantity tends to `0` as `X → ∞`. This is equivalent to uniformity in `H`.
* **R2 (`L^s(h ≤ H)`).** Normalised counting measure on `{1,…,H}`:
  `‖g‖_{L^s(h≤H)}^s = H^{-1} ∑_{1≤h≤H} |g(h)|^s` (as in `eq:HL-moment`). "`‖g‖ = o(1)`" is stated
  for the `s`-th power, which is equivalent.
* **R3 (sums over `X < x ≤ 2X`).** `X` is real; the integers `X < n ≤ 2X` are
  `Finset.Ioc ⌊X⌋₊ ⌊2X⌋₊`.
* **R4 (arcs).** The torus is `ℝ` mod `1`; `𝔐_{b,D}` is the `1`-periodic subset of `ℝ` given by the
  paper's union (with `a` ranging over all integers coprime to `q`), `𝔪_{b,D}` its complement in
  `ℝ`; an arc of length `1/V` is a closed interval `[t, t + 1/V]`, `t ∈ ℝ`.
* **R5 (digit sums).** `s_b` of a negative integer is read as `s_b(0)`, as in `H4L/Spec.lean`.
-/

open Polynomial Finset Filter MeasureTheory

namespace H4P.SpecHL

/-! ### Conventions copied from `H4L/Spec.lean` (not imported) -/

/-- base-`b` digit sum of an integer (negative arguments read as `0`). -/
def sb (b : ℕ) (n : ℤ) : ℕ := (Nat.digits b n.toNat).sum

/-- `e(t) = exp(2πit)`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- the five arithmetic weights `1, Λ, 1_P, μ, λ`. -/
def IsWeight (f : ℕ → ℝ) : Prop :=
  f = (fun _ => 1) ∨
  f = (fun n => ArithmeticFunction.vonMangoldt n) ∨
  f = (fun n => if n.Prime then 1 else 0) ∨
  f = (fun n => (ArithmeticFunction.moebius n : ℝ)) ∨
  f = (fun n => (ArithmeticFunction.liouville n : ℝ))

/-! ### The outside input -/

/-- **GRH for `GL₁` Dirichlet L-functions (including `ζ`)**, the single allowed outside input
([Alp26]). Weakest natural form: no Dirichlet `L`-function, of any modulus `N ≥ 1`, primitive or
not, has a zero with `1/2 < Re s < 1`.

READING CHOICE. Modulus `1` gives `ζ` (`DirichletCharacter.LFunction_modOne_eq`), so `ζ` is
included. Zeros with `Re s ≥ 1` are already excluded in Mathlib
(`DirichletCharacter.LFunction_ne_zero_of_one_le_re`). By the functional equation (zeros of a
primitive `L(s,χ)` in the strip are symmetric under `s ↦ 1 - s̄`; an imprimitive `L(s,χ)` has the
same zeros in `0 < Re s < 1` as the primitive character inducing it) this one-sided form is
equivalent to "every zero in the critical strip has real part `1/2`" (Standard). -/
def Inputs.DirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s ≠ 0

/-! ### Definitions of Section 1 (v3 lines 45–62) -/

/-- `Λ(n)` as a real number. -/
noncomputable def vM (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n

/-- The shift of slot `j` in the pattern `x, x+h, …, x+h^d` (READING CHOICE R0: `shift h 0 = 0`). -/
def shift (h j : ℕ) : ℕ := if j = 0 then 0 else h ^ j

/-- The integers `X < n ≤ 2X` (R3). -/
noncomputable def win (X : ℝ) : Finset ℕ := Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊

/-- `T_d(X;h) = ∑_{X<x≤2X} ∏_{j=0}^{d} Λ(x + h^j)` (with R0). For `d = 1` this is the pair count
`∑ Λ(x)Λ(x+h)`. -/
noncomputable def T (d : ℕ) (X : ℝ) (h : ℕ) : ℝ :=
  ∑ x ∈ win X, ∏ j ∈ range (d + 1), vM (x + shift h j)

/-- `ν_p(h) = |{0, h, h^2, …, h^d} mod p|`. -/
def nu (d h p : ℕ) : ℕ :=
  ((range (d + 1)).image (fun j => ((shift h j : ℕ) : ZMod p))).card

/-- The singular series `𝔖_d(h) = ∏_p (1 - ν_p(h)/p) / (1 - 1/p)^{d+1}`.

READING CHOICE: Mathlib's unconditional product `tprod` over the primes. (Sketch) For every
`h ≥ 1` the product converges: if some factor vanishes (e.g. `p = 2` and `h` odd) all large
partial products are `0`; otherwise `h` is even, `ν_p(h) = d+1` for every `p ∤ h ∏_{k≤d}(h^k-1)`,
and those factors are `1 + O_d(p^{-2})`. -/
noncomputable def Sd (d h : ℕ) : ℝ :=
  ∏' p : Nat.Primes, (1 - (nu d h p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ (d + 1)

/-- `‖t‖ = dist(t, ℤ)`. -/
noncomputable def distZ (t : ℝ) : ℝ := |t - round t|

/-- Major arcs `𝔐_{b,D}` with `L = log X`, as a `1`-periodic subset of `ℝ` (R4). -/
def majorArcs (X b D : ℝ) : Set ℝ :=
  {α | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log X ^ b ∧
    ∃ a : ℤ, Int.gcd a q = 1 ∧ distZ (α - a / q) ≤ Real.log X ^ D / X}

/-- Minor arcs `𝔪_{b,D} = 𝕋 \ 𝔐_{b,D}` (R4). -/
def minorArcs (X b D : ℝ) : Set ℝ := (majorArcs X b D)ᶜ

/-- `S(α) = ∑_{X<n≤2X} Λ(n) e(nα)`. -/
noncomputable def S (X α : ℝ) : ℂ := ∑ n ∈ win X, (vM n : ℂ) * e (n * α)

/-- Hypothesis `eq:all-center-L2` at exponent `θ`: for every `A, δ > 0` there are `b, D > 0`
(and an implied constant `C = C(A, δ)`, chosen after `b, D`) such that for all `X ≥ 2`, all
`V ∈ [X^{θ+δ}, X]` and all arcs `J = [t, t + 1/V]`,
`∫_{J ∩ 𝔪_{b,D}} |S(α)|² dα ≤ C X (log X)^{-A}`. -/
def AllCenterL2 (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ δ : ℝ, 0 < δ → ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∃ C : ℝ,
    ∀ X : ℝ, 2 ≤ X → ∀ V : ℝ, X ^ (θ + δ) ≤ V → V ≤ X → ∀ t : ℝ,
      ∫ α in Set.Icc t (t + 1 / V) ∩ minorArcs X b D, ‖S X α‖ ^ 2
        ≤ C * X * Real.log X ^ (-A)

/-- `eq:all-center-L2` at the single scale `V = V(X)` (finding F7, corrected text item (2) of
`thm:main-grh`): for every `A > 0` there are `b, D > 0` and `C` such that for all `X ≥ 2` and all
arcs `J = [t, t + 1/V(X)]`, `∫_{J ∩ 𝔪_{b,D}} |S(α)|² dα ≤ C X (log X)^{-A}`. -/
def AllCenterL2At (V : ℝ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∃ C : ℝ,
    ∀ X : ℝ, 2 ≤ X → ∀ t : ℝ,
      ∫ α in Set.Icc t (t + 1 / V X) ∩ minorArcs X b D, ‖S X α‖ ^ 2
        ≤ C * X * Real.log X ^ (-A)

/-- `H^{-1} ∑_{1≤h≤H} |g(h)|^s` (R2). -/
noncomputable def avgPow (H : ℕ) (s : ℝ) (g : ℕ → ℝ) : ℝ :=
  (1 / (H : ℝ)) * ∑ h ∈ Icc 1 H, |g h| ^ s

/-- The left side of `eq:HL-moment`: `H^{-1} ∑_{h≤H} |T_d(X;h)/X - 𝔖_d(h)|^s`. -/
noncomputable def momentHL (d : ℕ) (s X : ℝ) (H : ℕ) : ℝ :=
  avgPow H s (fun h => T d X h / X - Sd d h)

/-- `H = H(X)` satisfies `X^η ≤ H ≤ X^{1/d}` for all large `X` (R1). -/
def AdmissibleScale (d : ℕ) (η : ℝ) (H : ℝ → ℕ) : Prop :=
  ∀ᶠ X in atTop, X ^ η ≤ (H X : ℝ) ∧ (H X : ℝ) ≤ X ^ (1 / (d : ℝ))

/-- `eq:HL-moment` for fixed `d, η, s`, read with R1. -/
def HLMoment (d : ℕ) (η s : ℝ) : Prop :=
  ∀ H : ℝ → ℕ, AdmissibleScale d η H →
    Tendsto (fun X => momentHL d s X (H X)) atTop (nhds 0)

/-- `eq:HL-moment` at the natural scale `H = ⌊X^{1/d}⌋` for the pattern of degree `d'`
(`d' = 1` is the pair `(x, x+h)`). -/
def NaturalScaleHL (d' d : ℕ) (s : ℝ) : Prop :=
  Tendsto (fun X => momentHL d' s X ⌊X ^ (1 / (d : ℝ))⌋₊) atTop (nhds 0)

/-! ### `thm:reduction` -/

/-- **`thm:reduction` (v3 lines 68–78).** If `eq:all-center-L2` holds at a fixed `θ ∈ [0, 1/3)`,
then for every `d ≥ 2`, `η ∈ (θ, 1/d]`, `1 ≤ s < ∞`, `eq:HL-moment` holds (R0, R1, R2). -/
theorem reduction (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 3) (hL2 : AllCenterL2 θ)
    (d : ℕ) (hd : 2 ≤ d) (η : ℝ) (hη1 : θ < η) (hη2 : η ≤ 1 / (d : ℝ))
    (s : ℝ) (hs : 1 ≤ s) : HLMoment d η s := by
  sorry

/-! ### `thm:main-grh` -/

/-- **`thm:main-grh`, main part (v3 lines 80–86).** Under `Inputs.DirichletGRH`:
`eq:all-center-L2` holds with `θ = 0`; `eq:HL-moment` holds for every `d ≥ 2`, `η ∈ (0, 1/d]`,
`1 ≤ s < ∞`; in particular at the natural scale `H = ⌊X^{1/d}⌋`.

READING CHOICE: "for almost every admissible `h ≤ X^{1/d}`, `T_d(X;h) = (𝔖_d(h)+o(1))X`" is
stated as the `L^s` statement at `H = ⌊X^{1/d}⌋` (last conjunct), from which the density-one form
follows by Chebyshev. The final sentence (dependence of constants on `d`; no uniformity in `d`)
is built into the quantifier order (`d` fixed before every limit). -/
theorem main_grh (hGRH : Inputs.DirichletGRH) :
    AllCenterL2 0 ∧
    (∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, 0 < η → η ≤ 1 / (d : ℝ) → ∀ s : ℝ, 1 ≤ s → HLMoment d η s) ∧
    (∀ d : ℕ, 2 ≤ d → ∀ s : ℝ, 1 ≤ s → NaturalScaleHL d d s) := by
  sorry

/-- **`thm:main-grh` item (1) (v3 line 87).** For `2 ≤ d ≤ 4`, `eq:HL-moment` holds without
`Inputs.DirichletGRH`.

READING CHOICE: the item rests on `eq:all-center-L2` at `θ = 8/33` ([MRT19, Prop. 3.4]) fed into
`thm:reduction`, so the `η`-range is read as `η ∈ (8/33, 1/d]` (non-empty since `1/d ≥ 1/4`; it
contains the natural scale `H = ⌊X^{1/d}⌋`). NOTE: a proof needs [MRT19, Prop. 3.4], an outside
input other than GRH (moderator decision, `INPUTS.md`). -/
theorem main_grh_small_degree (d : ℕ) (hd2 : 2 ≤ d) (hd4 : d ≤ 4) (η : ℝ) (hη1 : 8 / 33 < η)
    (hη2 : η ≤ 1 / (d : ℝ)) (s : ℝ) (hs : 1 ≤ s) : HLMoment d η s := by
  sorry

/-- **`thm:main-grh` item (2) (v3 line 88).** For `5 ≤ d ≤ 8`, without `Inputs.DirichletGRH`,
the prime-pair asymptotic for `(x, x+h)` at `H = ⌊X^{1/d}⌋` (in every `L^s`) implies
`eq:HL-moment` at `H = ⌊X^{1/d}⌋` (in every `L^s`).

FIX APPLIED (finding F7): the earlier text said "is equivalent … to the prime-pair asymptotic";
only one direction is argued, and the base step of Section 3 uses `eq:all-center-L2` at `V = H`,
not the plain pair asymptotic. The corrected text `H4-final-duet.tex` states: `eq:HL-moment` at
`H = ⌊X^{1/d}⌋` follows from `eq:all-center-L2` at the single scale `V = H`; that is the hypothesis
here (`AllCenterL2At`). NOTE: a proof needs [MRT19, Prop. 3.4] (outside input, see INPUTS.md). -/
theorem main_grh_mid_degree (d : ℕ) (hd5 : 5 ≤ d) (hd8 : d ≤ 8)
    (hpair : AllCenterL2At (fun X => (⌊X ^ (1 / (d : ℝ))⌋₊ : ℝ))) :
    ∀ s : ℝ, 1 ≤ s → NaturalScaleHL d d s := by
  sorry

/-! ### `cor:digits` -/

/-- Data attached to the slots `j ∈ J`: nonconstant `P_j ∈ ℤ[t]` with positive leading
coefficient, base `b_j ≥ 2`, modulus `m_j ≥ 1` with `(m_j, b_j - 1) = 1`. -/
def DigitData (J : Finset ℕ) (P : ℕ → ℤ[X]) (b m : ℕ → ℕ) : Prop :=
  ∀ j ∈ J, 1 ≤ (P j).natDegree ∧ 0 < (P j).leadingCoeff ∧ 2 ≤ b j ∧ 1 ≤ m j ∧
    Nat.Coprime (m j) (b j - 1)

/-- The `Λ`-weighted count, normalised by `1/X`, of `X < x ≤ 2X` with
`s_{b_j}(P_j(x + h^j)) ≡ a_j (mod m_j)` for all `j ∈ J` (R0 for `j = 0`). -/
noncomputable def freqCount (d : ℕ) (J : Finset ℕ) (P : ℕ → ℤ[X]) (b m a : ℕ → ℕ)
    (X : ℝ) (h : ℕ) : ℝ :=
  (1 / X) * ∑ x ∈ win X,
    (∏ j ∈ J, if sb (b j) ((P j).eval ((x + shift h j : ℕ) : ℤ)) % m j = a j % m j
      then (1 : ℝ) else 0) *
    ∏ j ∈ range (d + 1), vM (x + shift h j)

/-- `L^s(h ≤ H)` discrepancy of the simultaneous frequencies `∏_{j∈J} m_j^{-1}`.

READING CHOICE: "relative frequency `m^{-1}` along `x, x+h, …, x+h^d` in `L^s(h ≤ H)`" is read
as `H^{-1} ∑_h |X^{-1} ∑_x 1_{cond}(x,h) ∏_j Λ(x+h^j) - (∏_{j∈J} m_j^{-1}) 𝔖_d(h)|^s → 0`
(the main term named in the proof of `cor:digits`, v3 line 593). -/
noncomputable def freqMoment (d : ℕ) (J : Finset ℕ) (P : ℕ → ℤ[X]) (b m a : ℕ → ℕ)
    (s X : ℝ) (H : ℕ) : ℝ :=
  avgPow H s (fun h => freqCount d J P b m a X h - (∏ j ∈ J, (1 / (m j : ℝ))) * Sd d h)

/-- The hypothesis regime of `cor:digits` (v3 line 96): "unconditional via [Alp26], and avoiding
[Alp26] for `2 ≤ d ≤ 4` at `H = ⌊X^{1/d}⌋`". READING CHOICE: either GRH, or `d ≤ 4` and `H` is
the natural scale (the second branch needs [MRT19, Prop. 3.4], an outside input). -/
def DigitsRegime (d : ℕ) (H : ℝ → ℕ) : Prop :=
  Inputs.DirichletGRH ∨ (d ≤ 4 ∧ ∀ᶠ X in atTop, H X = ⌊X ^ (1 / (d : ℝ))⌋₊)

/-- **`cor:digits` (1), every single position (v3 line 98).** For every `j₀ ∈ {0,…,d}` the
congruence `s_b(P(x + h^{j₀})) ≡ a (mod m)` has relative frequency `1/m` along the pattern in
`L^s(h ≤ H)` (reading of `freqMoment`, R0–R2). "Hence for almost every admissible `h`" is the
`L^s` statement itself. -/
theorem cor_digits_single (d : ℕ) (hd : 2 ≤ d) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / (d : ℝ))
    (s : ℝ) (hs : 1 ≤ s) (H : ℝ → ℕ) (hH : AdmissibleScale d η H) (hreg : DigitsRegime d H)
    (j₀ : ℕ) (hj₀ : j₀ ≤ d) (P : ℤ[X]) (b m a : ℕ)
    (hdata : DigitData {j₀} (fun _ => P) (fun _ => b) (fun _ => m)) :
    Tendsto (fun X => freqMoment d {j₀} (fun _ => P) (fun _ => b) (fun _ => m) (fun _ => a)
      s X (H X)) atTop (nhds 0) := by
  sorry

/-- The multi-slot twisted count `T_{d,J}(X;h)` of `eq:multislot-T` (v3 line 532), with R0:
`X^{-1} ∑_x ∏_{j∈J} Λ(x+h^j)χ_j(x+h^j) ∏_{j∉J} Λ(x+h^j)`. -/
noncomputable def TJ (d : ℕ) (J : Finset ℕ) (χ : ℕ → ℕ → ℂ) (X : ℝ) (h : ℕ) : ℂ :=
  (1 / (X : ℂ)) * ∑ x ∈ win X, ∏ j ∈ range (d + 1),
    (vM (x + shift h j) : ℂ) * (if j ∈ J then χ j (x + shift h j) else 1)

/-- `Λ_W(n) = (W/φ(W)) 1_{(n,W)=1}`, `W = ∏_{p≤w} p` (v3 line 257). -/
noncomputable def LambdaW (w n : ℕ) : ℝ :=
  ((primorial w : ℝ) / (Nat.totient (primorial w) : ℝ)) *
    (if Nat.Coprime n (primorial w) then 1 else 0)

/-- `T_{d,J}` with every unrestricted slot `j ∉ J` peeled to `Λ_W`. -/
noncomputable def TJW (d : ℕ) (J : Finset ℕ) (χ : ℕ → ℕ → ℂ) (w : ℕ) (X : ℝ) (h : ℕ) : ℂ :=
  (1 / (X : ℂ)) * ∑ x ∈ win X, ∏ j ∈ range (d + 1),
    (if j ∈ J then (vM (x + shift h j) : ℂ) * χ j (x + shift h j)
      else (LambdaW w (x + shift h j) : ℂ))

/-- **`cor:digits` (2), first sentence: multi-slot peeling (v3 line 99, citing
`prop:multislot-peeling`).** For nonempty `J ⊆ {0,…,d}` and `1`-bounded `χ_j` (`j ∈ J`), all
unrestricted slots peel down to `Λ_W` in `L^s(h ≤ H)`, sending `X → ∞` and then `w → ∞`:
`lim_{w→∞} limsup_{X→∞} H^{-1}∑_h |T_{d,J}(X;h) - T^{W}_{d,J}(X;h)|^s = 0`.

READING CHOICES: (i) `χ_j` arbitrary `1`-bounded, as in `prop:multislot-peeling` (the digital
characters of `cor:digits` are a special case); (ii) "peel down" is read as `L^s`-invariance of
the whole count under replacing `Λ` by `Λ_W` at every `j ∉ J` simultaneously; (iii) the double
limit `lim_w limsup_X a(w,X) = 0` of a non-negative quantity is written
`∀ ε > 0, ∀ᶠ w, ∀ᶠ X, a(w,X) ≤ ε` (equivalent). -/
theorem cor_digits_peel (d : ℕ) (hd : 2 ≤ d) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / (d : ℝ))
    (s : ℝ) (hs : 1 ≤ s) (H : ℝ → ℕ) (hH : AdmissibleScale d η H) (hreg : DigitsRegime d H)
    (J : Finset ℕ) (hJ : J.Nonempty) (hJd : J ⊆ range (d + 1))
    (χ : ℕ → ℕ → ℂ) (hχ : ∀ j ∈ J, ∀ n, ‖χ j n‖ ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ w in atTop, ∀ᶠ X in atTop,
      avgPow (H X) s (fun h => ‖TJ d J χ X h - TJW d J χ w X h‖) ≤ ε := by
  sorry

/-- `S_χ(α) = ∑_{X<n≤2X} Λ(n) χ(n) e(nα)` (v3 line 576). -/
noncomputable def Schi (χ : ℕ → ℂ) (X α : ℝ) : ℂ :=
  ∑ n ∈ win X, (vM n : ℂ) * χ n * e (n * α)

/-- The single-slot digital local `L²` bound `eq:single-slot-L2` at scale `V = V(X)`:
`sup_θ ∫_{θ-1/V}^{θ+1/V} |S_χ(β)|² dβ = o(X / log X)` as `X → ∞`. -/
def SingleSlotL2 (χ : ℕ → ℂ) (V : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ θ : ℝ,
    ∫ β in Set.Icc (θ - 1 / V X) (θ + 1 / V X), ‖Schi χ X β‖ ^ 2 ≤ ε * (X / Real.log X)

/-- **`cor:digits` (2), "Consequently …" (v3 line 99, citing `cor:single-scale-reduction`).**
For every nonempty character-support set `J' ⊆ {0,…,d}` with `j_max = max J' ≥ 1` and
`1`-bounded `χ_j` (`j ∈ J'`): if `S_{χ_{j_max}}` satisfies the single-slot local `L²` bound at
`V = H^{j_max}`, then `‖T_{d,J'}(X;·)‖_{L^s(h≤H)} → 0`, whatever the lower characters are.

READING CHOICES: (i) `χ_{j_max}` (undefined in `cor:digits`) is any `1`-bounded function, as in
`cor:single-scale-reduction` (2); the digital characters `n ↦ e(t s_b(P(n))/m)` arising from the
expansion of the congruence indicators are the case used in `cor:digits`; (ii) "the simultaneous
`L^s` discrepancy reduces solely to" is read as this implication, one character tuple at a time;
(iii) the case `j_max = 0` is `cor:single-scale-reduction` (1), covered by `cor_digits_single`.
OMITTED: "Establishing that single-slot digital local `L²` bound at `V ≤ X^{1/3}` remains open"
(no mathematical claim). -/
theorem cor_digits_single_slot (d : ℕ) (hd : 2 ≤ d) (η : ℝ) (hη0 : 0 < η)
    (hη1 : η ≤ 1 / (d : ℝ)) (s : ℝ) (hs : 1 ≤ s) (H : ℝ → ℕ) (hH : AdmissibleScale d η H)
    (hreg : DigitsRegime d H)
    (J' : Finset ℕ) (hJ' : J'.Nonempty) (hJ'd : J' ⊆ range (d + 1)) (hjmax : 1 ≤ J'.max' hJ')
    (χ : ℕ → ℕ → ℂ) (hχ : ∀ j ∈ J', ∀ n, ‖χ j n‖ ≤ 1)
    (hL2 : SingleSlotL2 (χ (J'.max' hJ')) (fun X => (H X : ℝ) ^ (J'.max' hJ'))) :
    Tendsto (fun X => avgPow (H X) s (fun h => ‖TJ d J' χ X h‖)) atTop (nhds 0) := by
  sorry

/-- The digital character `n ↦ e(t · s_b(P(n)) / m)`. -/
noncomputable def digitChar (P : ℤ[X]) (b m t : ℕ) (n : ℕ) : ℂ :=
  e ((t : ℝ) * (sb b (P.eval (n : ℤ)) : ℝ) / (m : ℝ))

/-- The low-scale set `S_low(H) = {j ∈ J : (deg P_j = 1 ∧ H^j ≤ X^{1/3+ε₀}) ∨
(deg P_j ≥ 2 ∧ H^j < X^{1/2})}` (v3 line 102). -/
noncomputable def SLow (J : Finset ℕ) (P : ℕ → ℤ[X]) (ε₀ X : ℝ) (H : ℕ) : Finset ℕ := by
  classical
  exact J.filter (fun j => ((P j).natDegree = 1 ∧ (H : ℝ) ^ j ≤ X ^ (1 / 3 + ε₀)) ∨
    (2 ≤ (P j).natDegree ∧ (H : ℝ) ^ j < X ^ (1 / 2 : ℝ)))

/-- **`cor:digits` (3) (v3 lines 100–104).** Given the higher-scale "local dual digit estimates",
whenever `|S_low(H)| ≤ 1` the simultaneous relative frequencies `∏_{j∈J} m_j^{-1}` hold in
`L^s(h ≤ H)`.

READING CHOICES (finding F13): (i) "local dual digit estimates at scales above `N^{1/2}`
(nonlinear) and `N^{1/3}` (affine)" is undefined in the paper; it is read as the single-slot
local `L²` bound `SingleSlotL2` for every nontrivial digital character `e(t s_{b_j}(P_j(n))/m_j)`,
`1 ≤ t < m_j`, of every slot `j ∈ J`, at every scale `V(X) ≤ X` with `V(X) ≥ X^{1/2}`
(`deg P_j ≥ 2`) or `V(X) > X^{1/3}` (`deg P_j = 1`) for large `X`, and `N` is read as `X`;
(ii) "a small fixed `ε₀ > 0`" is read as "every `ε₀ > 0`" (a smaller `ε₀` only shrinks `S_low`);
(iii) `|S_low(H)| ≤ 1` is required for all large `X`.
OMITTED: the second clause "whenever `|S_low(H)| ≥ 2`, every sub-tuple `J' ⊆ S_low(H)` reduces
via (2) …", which is the special case `J' ⊆ S_low(H)` of `cor_digits_single_slot`.
FIX APPLIED (finding F12, accepted by the moderator): the paper's hypothesis `|S_low(H)| ≤ 1`
is replaced by `S_low(H) ⊆ {min J}`, as in the corrected text `H4-final-duet.tex`. With
`|S_low| ≤ 1` the proof's step "`j_max ∈ S_low` ⟹ `J' = {j_max}`" fails when `j_max` is a low
nonlinear slot above a non-low affine slot (e.g. `d = 20`, `J = {7, 9}`, `deg P_7 = 1`,
`deg P_9 ≥ 2`, `H = ⌊X^{1/20}⌋`); with `S_low ⊆ {min J}` every `J'` with `max J' ∈ S_low` is
`{min J}`. -/
theorem cor_digits_low (d : ℕ) (hd : 2 ≤ d) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / (d : ℝ))
    (s : ℝ) (hs : 1 ≤ s) (H : ℝ → ℕ) (hH : AdmissibleScale d η H) (hreg : DigitsRegime d H)
    (J : Finset ℕ) (hJ : J.Nonempty) (hJd : J ⊆ range (d + 1))
    (P : ℕ → ℤ[X]) (b m a : ℕ → ℕ) (hdata : DigitData J P b m)
    (hdual : ∀ j ∈ J, ∀ t : ℕ, 1 ≤ t → t < m j → ∀ V : ℝ → ℝ,
      (∀ᶠ X in atTop, V X ≤ X ∧
        (((P j).natDegree = 1 ∧ X ^ (1 / 3 : ℝ) < V X) ∨
          (2 ≤ (P j).natDegree ∧ X ^ (1 / 2 : ℝ) ≤ V X))) →
      SingleSlotL2 (digitChar (P j) (b j) (m j) t) V)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (hlow : ∀ᶠ X in atTop, SLow J P ε₀ X (H X) ⊆ {J.min' hJ}) :
    Tendsto (fun X => freqMoment d J P b m a s X (H X)) atTop (nhds 0) := by
  sorry

/-! ### `thm:ur-uniform` -/

/-- `|ω|` for `ω ∈ {0,1}^r`. -/
def cubeWeight {r : ℕ} (ω : Fin r → Bool) : ℕ := (Finset.univ.filter (fun i => ω i = true)).card

/-- `𝒞^k z`: complex conjugation applied `k` times. -/
noncomputable def conjPow (k : ℕ) (z : ℂ) : ℂ := if Even k then z else (starRingEnd ℂ) z

/-- `ω · h = ∑_i ω_i h_i` in `ℤ/Mℤ`. -/
def dotZ {r M : ℕ} (ω : Fin r → Bool) (h : Fin r → ZMod M) : ZMod M :=
  ∑ i, if ω i then h i else 0

/-- `‖F‖_{U^r(ℤ/Mℤ)}^{2^r} = 𝔼_{x ∈ ℤ/Mℤ, h ∈ (ℤ/Mℤ)^r} ∏_{ω∈{0,1}^r} 𝒞^{|ω|} F(x + ω·h)`.

READING CHOICE: normalised expectation (the normalisation under which the identity
`‖F‖_{U^r(ℤ/Mℤ)}^{2^r} = (4N/M)^{r+1} ‖F‖_{U^r(ℤ/4Nℤ)}^{2^r}` of v3 line 647 holds); the real
part is taken (the expectation is a non-negative real). -/
noncomputable def gowersPow (r M : ℕ) [NeZero M] (F : ZMod M → ℂ) : ℝ :=
  (((M : ℂ) ^ (r + 1))⁻¹ * ∑ x : ZMod M, ∑ h : Fin r → ZMod M,
    ∏ ω : Fin r → Bool, conjPow (cubeWeight ω) (F (x + dotZ ω h))).re

/-- A `U^r` dual function on `ℤ/Mℤ` in the averaged form of `lem:dual-insert` (v3 line 617):
`D(n) = 𝔼_{h ∈ (ℤ/Mℤ)^r} ∏_{ω ≠ 0} 𝒞^{|ω|} g(n + ω·h)`; it is `1`-bounded when `|g| ≤ 1`. -/
noncomputable def dualFn (r M : ℕ) [NeZero M] (g : ZMod M → ℂ) (n : ZMod M) : ℂ :=
  ((M : ℂ) ^ r)⁻¹ * ∑ h : Fin r → ZMod M,
    ∏ ω ∈ Finset.univ.filter (fun ω : Fin r → Bool => ω ≠ fun _ => false),
      conjPow (cubeWeight ω) (g (n + dotZ ω h))

/-- `F(n) = f₀(n) e(γ s_b(P(n)) + R(n)) 1_I(n)` on `ℕ`, with `I = [a, a')`. -/
noncomputable def Fur (f₀ : ℕ → ℝ) (b : ℕ) (P : ℤ[X]) (γ : ℝ) (R : ℝ[X]) (a a' n : ℕ) : ℂ :=
  if n ∈ Ico a a' then
    (f₀ n : ℂ) * e (γ * (sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))
  else 0

/-- **`thm:ur-uniform` (v3 lines 114–123).** For `b ≥ 2`, `d ≥ 1`, `γ` with `(b-1)γ ∉ ℤ`,
`D₀ ≥ 0`, `r ≥ 2` there are `c, c' > 0` (depending only on `b, d, γ, D₀, r`) such that for every
`P ∈ ℤ[x]` of degree `d` with positive leading coefficient and every weight
`f₀ ∈ {1, Λ, 1_P, μ, λ}` there is `C` with: for all `N ≥ 1`, all integer intervals
`I = [a, a') ⊆ [N, 2N)`, all real `R` of degree `≤ D₀`, all `M ≥ 4N`,
`‖F‖_{U^r(ℤ/Mℤ)}^{2^r} ≤ C (N/M)^{r+1} N^{-c}` (with `F` placed on `ℤ/Mℤ` via `n ↦ n mod M`),
and `|∑_{n∈I} F(n) D(n)| ≤ C N^{1-c'}` for every dual function `D` of order `r` on `ℤ/Mℤ`
built from a `1`-bounded `g`.

READING CHOICES (finding F15): (i) `c = c(b,d,γ,D₀,r)` is taken literally: `c` is chosen before
`P` and `f₀` (so it is uniform in the coefficients of `P`; this is stronger than
`thm:gelfond-main`, whose `c` is chosen after `P`); (ii) `c'` is not quantified in the paper; it
is read as `∃ c' > 0` with the same dependence as `c`; (iii) "`1`-bounded dual function of order
`r`" is the averaged form of `lem:dual-insert` (`dualFn` with `|g| ≤ 1`); (iv) `U^r(ℤ/Mℤ)` is
normalised as in `gowersPow`; (v) the implied constant depends on `b, P, γ, D₀, r` (and `f₀`,
one of five). -/
theorem ur_uniform (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 1 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D₀ r : ℕ) (hr : 2 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∃ c' : ℝ, 0 < c' ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      ∀ f₀ : ℕ → ℝ, IsWeight f₀ → ∃ C : ℝ,
        ∀ N : ℕ, 1 ≤ N → ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
        ∀ R : ℝ[X], R.natDegree ≤ D₀ →
        ∀ (M : ℕ) [NeZero M], 4 * N ≤ M →
          gowersPow r M (fun x => Fur f₀ b P γ R a a' x.val)
              ≤ C * ((N : ℝ) / M) ^ (r + 1) * (N : ℝ) ^ (-c) ∧
          ∀ g : ZMod M → ℂ, (∀ x, ‖g x‖ ≤ 1) →
            ‖∑ n ∈ Ico a a', Fur f₀ b P γ R a a' n * dualFn r M g (n : ZMod M)‖
              ≤ C * (N : ℝ) ^ (1 - c') := by
  sorry

/-! ### `cor:prime-tuples` -/

/-- `Λ` on `ℤ` (`0` for `n ≤ 0`). -/
noncomputable def vMZ (n : ℤ) : ℝ := vM n.toNat

/-- **`cor:prime-tuples` (v3 lines 125–127).** Let `Q_1,…,Q_ℓ ∈ ℤ[h]` have pairwise distinct
coefficients of `h^d` (`d ≥ 1`, all `deg Q_i ≤ d`, so `deg(Q_i - Q_j) = d` for `i ≠ j`),
`P_i ∈ ℤ[x]` nonconstant with positive leading coefficients, bases `b_i ≥ 2`, moduli `m_i ≥ 1`
with `(m_i, b_i - 1) = 1`, residues `a_i`. For `H ≍ N^{1/d}` the digit-sum congruences are
asymptotically independent along `x + Q_1(h), …, x + Q_ℓ(h)` with power-saving discrepancy
`≪ H N^{1-δ}` in the correlation sum:
`|∑_{x≤N, h≤H} ∏_i Λ(x+Q_i(h)) 1[s_{b_i}(P_i(x+Q_i(h))) ≡ a_i (m_i)]
   - (∏_i m_i^{-1}) ∑_{x≤N, h≤H} ∏_i Λ(x+Q_i(h))| ≤ C H N^{1-δ}`.

READING CHOICES (finding F16): (i) ranges `x ∈ [1, N]`, `h ∈ [1, H]` and weight `Λ` taken from the
proof (v3 line 651); (ii) `H ≍ N^{1/d}`: for any fixed `0 < κ₁ ≤ κ₂`, uniformly in
`κ₁ N^{1/d} ≤ H ≤ κ₂ N^{1/d}`, with `δ, C` depending on all the fixed data; (iii) "distinct
degree-`d` leading coefficients" read as `deg Q_i ≤ d` with pairwise distinct `h^d`-coefficients
(admits e.g. `Q_1 = 0`); (iv) the residues `a_i` are not introduced in the paper's statement;
(v) OMITTED: "matching the [MTW26] asymptotic (and [TZ18] when `Q_i(0) = 0`)", which would import
an outside asymptotic for the unweighted count; the discrepancy statement above does not need it. -/
theorem prime_tuples (d : ℕ) (hd : 1 ≤ d) (ℓ : ℕ) (Q : Fin ℓ → ℤ[X])
    (hQdeg : ∀ i, (Q i).natDegree ≤ d)
    (hQ : ∀ i i', i ≠ i' → (Q i).coeff d ≠ (Q i').coeff d)
    (P : Fin ℓ → ℤ[X]) (hP : ∀ i, 1 ≤ (P i).natDegree ∧ 0 < (P i).leadingCoeff)
    (b m a : Fin ℓ → ℕ) (hb : ∀ i, 2 ≤ b i) (hm : ∀ i, 1 ≤ m i)
    (hcop : ∀ i, Nat.Coprime (m i) (b i - 1))
    (κ₁ κ₂ : ℝ) (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ H : ℕ,
      κ₁ * (N : ℝ) ^ (1 / (d : ℝ)) ≤ H → (H : ℝ) ≤ κ₂ * (N : ℝ) ^ (1 / (d : ℝ)) →
        |∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, vMZ ((x : ℤ) + (Q i).eval (h : ℤ)) *
              (if sb (b i) ((P i).eval ((x : ℤ) + (Q i).eval (h : ℤ))) % m i = a i % m i
                then 1 else 0)
          - (∏ i, (1 / (m i : ℝ))) *
              ∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, vMZ ((x : ℤ) + (Q i).eval (h : ℤ))|
          ≤ C * H * (N : ℝ) ^ (1 - δ) := by
  sorry

end H4P.SpecHL
