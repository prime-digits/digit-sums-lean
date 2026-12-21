import Mathlib

/-! # Q13060 Spec: Paper 4 v10.16, `thm:all-d-popular-dig`, `lem:cfh-stable`, `cor:all-d-dig-equiv`.

Statements frozen from `CURRENT/working/Paper-4-source.tex` (lines ~120-150).  Conventions of the paper:
position `0` carries `x`, position `j ≥ 1` carries `x + h^j`; `ν_p(h) = |{0,h,…,h^d} mod p|`;
`S_d(h) = ∏_p (1-ν_p(h)/p)/(1-1/p)^{d+1}`; `s_b(n) = 0` for `n < 0`.

Published inputs are NOT axioms: they are `def … : Prop` named `Lit_*` below, to be taken as hypotheses. -/

namespace Q13060
open Finset ArithmeticFunction

/-- base-`b` digit sum, `0` for negative arguments (paper's convention). -/
def digitSum (b : ℕ) (n : ℤ) : ℕ := if n < 0 then 0 else (Nat.digits b n.toNat).sum

/-- offset carried by position `j`: `0` at `j = 0`, `h^j` at `j ≥ 1`. -/
def shift (h : ℕ) (j : ℕ) : ℕ := if j = 0 then 0 else h ^ j

/-- `ν_p(h) = |{0,h,…,h^d} mod p|`. -/
def nu (d p h : ℕ) : ℕ :=
  (insert (0 : ZMod p) ((Finset.Icc 1 d).image fun j => ((h : ZMod p) ^ j))).card

/-- admissible step: `ν_p(h) < p` for every prime `p`. -/
def Admissible (d h : ℕ) : Prop := ∀ p : ℕ, p.Prime → nu d p h < p

/-- the singular series `S_d(h) = ∏_p (1-ν_p(h)/p) (1-1/p)^{-(d+1)}`. -/
noncomputable def Sfrak (d h : ℕ) : ℝ :=
  ∏' p : Nat.Primes, (1 - (nu d p h : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ (d + 1)

/-- `T_d(X;h) = ∑_{X<x≤2X} Λ(x) ∏_{j=1}^d Λ(x+h^j)`. -/
noncomputable def Td (d : ℕ) (X : ℝ) (h : ℕ) : ℝ :=
  ∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, (Λ x) * ∏ j ∈ Finset.Icc 1 d, Λ (x + h ^ j)

/-- `Z_d(X,h) = T_d(X;h)/X`. -/
noncomputable def Zd (d : ℕ) (X : ℝ) (h : ℕ) : ℝ := Td d X h / X

/-- `H_X = ⌊X^{1/d}⌋`. -/
noncomputable def HX (d : ℕ) (X : ℝ) : ℕ := ⌊X ^ (1 / (d : ℝ))⌋₊

/-- `‖f‖_{L^s(h ≤ H)}` for the uniform probability measure on `{1,…,H}`. -/
noncomputable def Lnorm (s : ℝ) (H : ℕ) (f : ℕ → ℝ) : ℝ :=
  ((∑ h ∈ Finset.Icc 1 H, |f h| ^ s) / H) ^ (1 / s)

/-- digit data for positions `0..d`: base, modulus, polynomial. -/
structure DigitData (d : ℕ) where
  b : Fin (d + 1) → ℕ
  m : Fin (d + 1) → ℕ
  P : Fin (d + 1) → Polynomial ℤ
  hb : ∀ j, 2 ≤ b j
  hm : ∀ j, 1 ≤ m j ∧ Nat.Coprime (m j) (b j - 1)
  hP : ∀ j, 0 < (P j).natDegree ∧ 0 < (P j).leadingCoeff

/-- entry carried by position `j` at `(x,h)`. -/
def entry (d : ℕ) (x h : ℕ) (j : Fin (d + 1)) : ℕ := x + shift h j.val

/-- digit condition at position `j`, residue class `a j` mod `m j`. -/
def DigitOK {d : ℕ} (D : DigitData d) (a : ∀ j, ZMod (D.m j)) (x h : ℕ) : Prop :=
  ∀ j : Fin (d + 1), ((digitSum (D.b j) ((D.P j).eval (entry d x h j : ℤ)) : ℕ) : ZMod (D.m j)) = a j

open Classical in
/-- `Z^dig_d` restricted to the finite set `xs`, normalised by `nrm`:
`nrm⁻¹ ∑_{x∈xs} ∏_j 1_{digit cond_j} Λ(entry_j)`. -/
noncomputable def ZdigOn {d : ℕ} (D : DigitData d) (a : ∀ j, ZMod (D.m j)) (xs : Finset ℕ)
    (nrm : ℝ) (h : ℕ) : ℝ :=
  (∑ x ∈ xs, if DigitOK D a x h then ∏ j : Fin (d + 1), Λ (entry d x h j) else 0) / nrm

open Classical in
/-- unweighted count: `#{x ∈ xs : all entries prime, digit conditions hold}`. -/
noncomputable def PrimeCountOn {d : ℕ} (D : DigitData d) (a : ∀ j, ZMod (D.m j)) (xs : Finset ℕ)
    (h : ℕ) : ℝ :=
  ((xs.filter fun x => (∀ j : Fin (d + 1), (entry d x h j).Prime) ∧ DigitOK D a x h).card : ℝ)

/-- the digit weight `∏_j 1/m_j`. -/
noncomputable def digWeight {d : ℕ} (D : DigitData d) : ℝ := ∏ j : Fin (d + 1), (1 : ℝ) / (D.m j)

open Classical in
/-- the set of good steps of `thm:all-d-popular-dig`, main clause: `r = 1`, `I = (X,2X]`. -/
noncomputable def GoodSteps {d : ℕ} (D : DigitData d) (Q : ℕ) (ε X : ℝ) (H : ℕ) : Finset ℕ :=
  (Finset.Icc 1 H).filter fun h =>
    Admissible d h ∧ Q ∣ h ∧
      ∀ a : (∀ j, ZMod (D.m j)),
        (1 - ε) * digWeight D * Sfrak d h ≤ ZdigOn D a (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊) X h ∧
        (1 - ε) * digWeight D * Sfrak d h * X / (Real.log X) ^ (d + 1) ≤
          PrimeCountOn D a (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊) h

/-- **FROZEN** `thm:all-d-popular-dig`, main clause (the constant `c` is independent of the digit
data; `X₀` depends on it). -/
def AllDPopularDigMain : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (η ε : ℝ), 0 < η → η ≤ 1 / (d : ℝ) → 0 < ε → ε < 1 →
    ∀ Q : ℕ, Squarefree Q →
      ∃ c : ℝ, 0 < c ∧ ∀ D : DigitData d, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ H : ℕ,
        X ^ η ≤ (H : ℝ) → (H : ℝ) ≤ X ^ (1 / (d : ℝ)) →
          c * H ≤ ((GoodSteps D Q ε X H).card : ℝ)

open Classical in
/-- good steps of the `Moreover` clause: modulus `r`, class `a` (coprime), subinterval `I = (u,v]`,
with `X` replaced by `|I|/φ(r)`. -/
noncomputable def GoodStepsI {d : ℕ} (D : DigitData d) (Q r : ℕ) (a0 : ℕ) (u v : ℕ) (ε : ℝ) (H : ℕ) :
    Finset ℕ :=
  (Finset.Icc 1 H).filter fun h =>
    Admissible d h ∧ Nat.lcm Q r ∣ h ∧
      ∀ a : (∀ j, ZMod (D.m j)),
        (1 - ε) * digWeight D * Sfrak d h ≤
          ZdigOn D a ((Finset.Ioc u v).filter fun x => x % r = a0 % r)
            (((v - u : ℕ) : ℝ) / (Nat.totient r)) h

/-- **FROZEN** `thm:all-d-popular-dig`, `Moreover` clause. -/
def AllDPopularDigMoreover : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (η ε : ℝ), 0 < η → η ≤ 1 / (d : ℝ) → 0 < ε → ε < 1 →
    ∀ Q : ℕ, Squarefree Q → ∀ r : ℕ, 1 ≤ r → ∀ a0 : ℕ, Nat.Coprime a0 r → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ c' : ℝ, 0 < c' ∧ ∀ D : DigitData d, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ H : ℕ,
        X ^ η ≤ (H : ℝ) → (H : ℝ) ≤ X ^ (1 / (d : ℝ)) →
        ∀ u v : ℕ, ⌊X⌋₊ ≤ u → u ≤ v → v ≤ ⌊2 * X⌋₊ → δ * X ≤ ((v - u : ℕ) : ℝ) →
          c' * H ≤ ((GoodStepsI D Q r a0 u v ε H).card : ℝ)

/-- **FROZEN** `thm:all-d-popular-dig` (both clauses). -/
def AllDPopularDig : Prop := AllDPopularDigMain ∧ AllDPopularDigMoreover

/-- **FROZEN** `lem:cfh-stable`. Averaging is over the exponents `s^j`, `j = 1..d`
(`T_j` is `T ⟨j-1,_⟩`).  `κ = 0` iff `τ = 0` is the reading of "(with `κ=0` when `τ=0`, and
`κ ≥ τ²/(4C)` when `τ>0`)". -/
def CfhStable : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ C : ℝ, 1 ≤ C → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ τ : ℝ, 0 ≤ τ →
    ∃ (Smax : ℕ) (κ : ℝ), 1 ≤ Smax ∧ 0 ≤ κ ∧ (τ = 0 → κ = 0) ∧ (0 < τ → τ ^ 2 / (4 * C) ≤ κ) ∧
      ∀ (Y : Type) [MeasurableSpace Y] (μ : MeasureTheory.Measure Y)
        [MeasureTheory.IsProbabilityMeasure μ]
        (T : Fin d → Y → Y), (∀ j, MeasureTheory.MeasurePreserving (T j) μ μ) →
        (∀ i j, T i ∘ T j = T j ∘ T i) →
        ∀ (F U : Y → ℝ), Measurable F → Measurable U →
          (∀ y, 0 ≤ F y ∧ F y ≤ C) → (∀ y, -1 ≤ U y ∧ U y ≤ 1) →
          ∫ y, F y ∂μ = 1 →
          (∀ hd : 0 < d, U ∘ T ⟨0, hd⟩ =ᵐ[μ] U) →
          τ ≤ ∫ y, (F y - 1) * U y ∂μ →
          ∃ s : ℕ, 1 ≤ s ∧ s ≤ Smax ∧
            1 + κ - ε ≤ ∫ y, F y * ∏ j : Fin d, F ((T j)^[s ^ (j.val + 1)] y) ∂μ

/-- `(1)` of `cor:all-d-dig-equiv`: `thm:joint-headline` at degree `d` (every fixed `s`, all
admissible digit data, all residue tuples). -/
def JointHeadlineAt (d : ℕ) : Prop :=
  ∀ s : ℝ, 1 ≤ s → ∀ D : DigitData d, ∀ a : (∀ j, ZMod (D.m j)),
    Filter.Tendsto
      (fun X : ℝ => Lnorm s (HX d X)
        (fun h => ZdigOn D a (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊) X h - digWeight D * Sfrak d h))
      Filter.atTop (nhds 0)

/-- `(2)`. -/
def L2Statement (d : ℕ) : Prop :=
  ∀ s : ℝ, 1 ≤ s → Filter.Tendsto
    (fun X : ℝ => Lnorm s (HX d X) (fun h => Zd d X h - Sfrak d h)) Filter.atTop (nhds 0)

open Classical in
/-- `(3)`. -/
def ExcessStatement (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Filter.Tendsto
    (fun X : ℝ => (((Finset.Icc 1 (HX d X)).filter fun h => (1 + ε) * Sfrak d h < Zd d X h).card : ℝ)
      / (HX d X)) Filter.atTop (nhds 0)

/-- `(4)`: pair asymptotic at scale `X^{1/d}` (`Z_1`, `S_1` are `Zd 1`, `Sfrak 1`). -/
def PairStatement (d : ℕ) : Prop :=
  ∀ s : ℝ, 1 ≤ s → Filter.Tendsto
    (fun X : ℝ => Lnorm s (HX d X) (fun h => Zd 1 X h - Sfrak 1 h)) Filter.atTop (nhds 0)

/-- **FROZEN** `cor:all-d-dig-equiv`. -/
def AllDDigEquiv : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    List.TFAE [JointHeadlineAt d, L2Statement d, ExcessStatement d, PairStatement d]

/-! ## Published inputs, as named hypotheses (never axioms) -/

/-- `x ↦ F_j` is the conditional expectation of `F` on the `T`-invariant sigma-algebra,
characterised by `T`-invariance and `∫ F G = ∫ F_j G` for all bounded `T`-invariant `G`. -/
def IsInvProj {Y : Type} [MeasurableSpace Y] (μ : MeasureTheory.Measure Y) (T : Y → Y)
    (F Fj : Y → ℝ) : Prop :=
  Measurable Fj ∧ Fj ∘ T =ᵐ[μ] Fj ∧
    ∀ G : Y → ℝ, Measurable G → (∃ B : ℝ, ∀ y, |G y| ≤ B) → G ∘ T =ᵐ[μ] G →
      ∫ y, F y * G y ∂μ = ∫ y, Fj y * G y ∂μ

/-- `Lit_CFH11`: [CFH11] (Chu–Frantzikinakis–Host), Proposition 7.3, in the form printed in
`lem:cfh-stable` (distinct-degree polynomial recurrence; liminf form of the displayed
`sup_t lim_M ≥`).  For commuting measure-preserving `T_1..T_d`, `F : Y → [0,C]` and
`F_j = E[F | I(T_j)]`:  for every `ε>0` there is `t ≥ 1` such that the Cesàro means of
`∫ F ∏_j T_j^{(tm)^j} F` have `liminf ≥ ∫ F ∏ F_j - ε`.  Source number printed in Paper 4:
[CFH11, Prop. 7.3]; NOT re-verified against the source in this run. -/
def Lit_CFH11 : Prop :=
  ∀ (d : ℕ) (C : ℝ) (Y : Type) [MeasurableSpace Y] (μ : MeasureTheory.Measure Y)
    [MeasureTheory.IsProbabilityMeasure μ] (T : Fin d → Y → Y),
    (∀ j, MeasureTheory.MeasurePreserving (T j) μ μ) → (∀ i j, T i ∘ T j = T j ∘ T i) →
    ∀ (F : Y → ℝ) (Fj : Fin d → Y → ℝ), Measurable F → (∀ y, 0 ≤ F y ∧ F y ≤ C) →
      (∀ j, IsInvProj μ (T j) F (Fj j)) →
      ∀ ε : ℝ, 0 < ε → ∃ t : ℕ, 1 ≤ t ∧
        ∫ y, F y * ∏ j, Fj j y ∂μ - ε ≤
          Filter.liminf (fun M : ℕ => (1 / (M : ℝ)) * ∑ m ∈ Finset.Icc 1 M,
            ∫ y, F y * ∏ j : Fin d, F ((T j)^[(t * m) ^ (j.val + 1)] y) ∂μ) Filter.atTop

end Q13060
