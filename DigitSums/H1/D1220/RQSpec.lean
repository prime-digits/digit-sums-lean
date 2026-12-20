import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.SpecHeadline
import DigitSums.H1.V36aItem6_RealQuadratic

/-!
# D1220 — `thm:real-quad` (Thm 1.5), `prop:rq-col` (C.1), `prop:rq-res` (C.2): Lean statements

Spec layer only (definitions + `Prop` statements; no proofs). Built on the concrete objects of
`DigitSums.H1.V36a.Item6` (`intervalExpAvg`, `siegelCorrectedModel`, `WQ0`, `WZ`, `gowersU3Norm8`).

* `Lit_Leng2212_09635v3_Thm2`  — literature input (Leng, arXiv:2212.09635v3, Theorem 2).
* `ThmRealQuad`                — the three clauses of frozen `thm:real-quad` / `eq:rq-main`.
* `RQ_col`                     — frozen `prop:rq-col` / `eq:rq-col-tv` (one- and two-slope clauses).
* `prop:rq-res`                — NOT stated: see the spec-check note at the end of this file.
* Named intermediate nodes used by `RQAssembly.lean`:
  `N_boxCS`, `N_passes`, `N_siegelRough`, `N_roughZQ`.
-/

noncomputable section

namespace DigitSums.H1.D1220.RQ

open scoped BigOperators Classical
open Real Complex
open DigitSums.H1.Spec DigitSums.H1.SpecHeadline DigitSums.H1.V36a.Item6

/-! ## Siegel data -/

/-- Admissible Siegel datum at level `Q₀ = Q0Scale n`: either none, or a real (values in
`{0, ±1}`), completely multiplicative, `f`-periodic character supported on `(x, f) = 1`, non-principal,
of conductor `f ≤ Q₀`, with a real point `1/2 < σ < 1`.  The *zero* condition `L(σ, χ) = 0` (and any
"exceptional" threshold) is NOT encoded: neither the frozen text nor Leng defines it (Leng defers to
[TT]); see the spec report. -/
def IsSiegelData (n : ℕ) : Option ((ℕ → ℂ) × ℝ) → Prop
  | none => True
  | some (χ, σ) =>
      (∃ f : ℕ, 1 ≤ f ∧ (f : ℝ) ≤ Q0Scale n ∧ (∀ x, χ (x + f) = χ x) ∧
        (∀ x, Nat.Coprime x f → χ x = 1 ∨ χ x = -1) ∧ (∀ x, ¬ Nat.Coprime x f → χ x = 0) ∧
        (∀ x y, χ (x * y) = χ x * χ y) ∧ (∃ x, χ x = -1)) ∧ 1 / 2 < σ ∧ σ < 1

/-- The difference `Λ - Λ_S` at scale `2^n`. -/
def gRQ (exc : ℕ → Option ((ℕ → ℂ) × ℝ)) (n : ℕ) (x : ℕ) : ℂ :=
  vonMangoldtC x - siegelCorrectedModel n (exc n) x

/-- `Λ - Λ_S` truncated to `[1, 2^n)` (the function whose `U³(ℤ/8Xℤ)` norm Leng bounds). -/
def fRQ (exc : ℕ → Option ((ℕ → ℂ) × ℝ)) (n : ℕ) (x : ℕ) : ℂ :=
  if 1 ≤ x ∧ x < 2 ^ n then gRQ exc n x else 0

/-! ## Literature input -/

/-- **Literature input (Leng).** Source read: J. Leng, *Improved quadratic Gowers uniformity for the
Möbius function*, arXiv:2212.09635**v3** (20 Mar 2023), Theorem 2, verbatim:

> "There exists a large constant C ≫ 1 such that for all sufficiently large N,
>  ‖Λ − Λ_Siegel‖_{U^3([N])} ≪ exp(−O(log^{1/C}(N))),  ‖μ − μ_Siegel‖_{U^3([N])} ≪ exp(−O(log^{1/C}(N)))."

with (Section 2, verbatim) "Let Q = exp(log^{1/10}(N))", "P(Q) := ∏_{p<Q, p prime} p",
"Λ_Q := P(Q)/φ(P(Q)) 1_{(n,P(Q))=1}", "Λ_Siegel := Λ_Q(1 − n^{β−1} χ_Siegel(n))",
"Let β be a possible Siegel zero of level Q with conductor q_Siegel ≤ Q", and
"‖f‖_{U^s([N])} := ‖f1_{[N]}‖_{U^s(Z)} / ‖1_{[N]}‖_{U^s(Z)}"; Remark after Thm 1: "If there is no
Siegel zero, then … Λ_Siegel = Λ_Q".

Formalization (only the `Λ` half is used): at `N = 2^n`, `Q = Q0Scale n`, `Λ_Q = WQ0 n`,
`Λ_Siegel = siegelCorrectedModel n (exc n)`; the normalized `U³([N])` norm is replaced by
`gowersU3Norm8 (8·2^n)` of `1_{[1,2^n)}(Λ - Λ_S)` (cubes of a function supported on `[1,2^n)` lift
from `ℤ/8·2^nℤ` to `ℤ`, and `‖1_{[N]}‖_{U³(ℤ)}^8 ≍ N^4`, so the two differ by a bounded factor);
`exp(−O(log^{1/C} N))` is read as `exp(−c·n^{1/C})`, i.e. `K·exp(−n^ρ)` with `ρ>0`, constants absorbing
the finitely many small `n`.  `exc` is the Siegel-datum sequence (Leng's `β, χ_Siegel`). -/
def Lit_Leng2212_09635v3_Thm2 (exc : ℕ → Option ((ℕ → ℂ) × ℝ)) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ, 0 < K ∧
    ∀ n : ℕ, 1 ≤ n → gowersU3Norm8 (8 * 2 ^ n) (fRQ exc n) ≤ (K * Real.exp (-(n : ℝ) ^ ρ)) ^ 8

/-! ## Frozen `thm:real-quad` (`eq:rq-main`) -/

/-- First bound of `eq:rq-main`: `|E 1_I (Λ − Λ_S) e(G)| ≪ e^{−n^c}`, uniformly in intervals and
real `a, l, A`. -/
def ThmRealQuad_first (exc : ℕ → Option ((ℕ → ℂ) × ℝ)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧
    ∀ n : ℕ, 1 ≤ n → ∀ L U : ℕ, L ≤ U → U ≤ 2 ^ n →
      ∀ (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
        ‖intervalExpAvg n L U (gRQ exc n) a l A‖ ≤ K * Real.exp (-(n : ℝ) ^ c)

/-- Rough model `W_Y`, `Y ∈ {Q₀, Z₀}` (`useZ = true` ↦ `Z₀ = exp(κ√n)`). -/
def WY (κ : ℝ) (useZ : Bool) (n x : ℕ) : ℂ := if useZ then WZ κ n x else WQ0 n x

/-- Second bound of `eq:rq-main`: `|E 1_I (Λ − W_Y) e(G)| ≪_B n^{−B}` for every `B>0`. -/
def ThmRealQuad_second (κ : ℝ) : Prop :=
  ∀ useZ : Bool, ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧
    ∀ n : ℕ, 1 ≤ n → ∀ L U : ℕ, L ≤ U → U ≤ 2 ^ n →
      ∀ (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
        ‖intervalExpAvg n L U (fun x => vonMangoldtC x - WY κ useZ n x) a l A‖
          ≤ K * (n : ℝ) ^ (-B)

/-- Last sentence of `thm:real-quad`: under exclusion of Siegel zeros (`Λ_S ≡ W_{Q₀}`), both
uncorrected bounds are `≪ e^{−n^c}`. -/
def ThmRealQuad_SZ (κ : ℝ) : Prop :=
  ∀ useZ : Bool, ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧
    ∀ n : ℕ, 1 ≤ n → ∀ L U : ℕ, L ≤ U → U ≤ 2 ^ n →
      ∀ (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
        ‖intervalExpAvg n L U (fun x => vonMangoldtC x - WY κ useZ n x) a l A‖
          ≤ K * Real.exp (-(n : ℝ) ^ c)

/-- `thm:real-quad` for the Siegel-datum sequence `exc` and `Z₀ = exp(κ√n)`. The SZ clause is
stated as an implication from `exc = none` (it is about the Siegel-free world). -/
def ThmRealQuad (κ : ℝ) (exc : ℕ → Option ((ℕ → ℂ) × ℝ)) : Prop :=
  ThmRealQuad_first exc ∧ ThmRealQuad_second κ ∧ (exc = (fun _ => none) → ThmRealQuad_SZ κ)

/-! ## Frozen `prop:rq-col` (`eq:rq-col-tv`) -/

/-- Pattern of the bits of `y` on the bit set `S`. -/
def pat (S : Finset ℕ) (y : ℕ) : Finset ℕ := S.filter (fun i => digitAt 2 i y = 1)

/-- Mean TV distance between the conditional law of `v(a₁h+h₁)` given
`(Z₁(a₁h+h₁), Z₂(a₂h+h₂))` over `0 ≤ h < ℓ` (in `ℤ/Mℤ`) and uniform on `{0,1}^{|v|}`:
`½ Σ_{w,z₁,z₂} |P(v=w, Z=z) − P(Z=z) 2^{−|v|}|` (this equals `Σ_z P(Z=z)·TV(law(v|Z=z), unif)`).
One slope = `Z₂ = ∅`. -/
def meanTV (M ℓ : ℕ) (v Z₁ Z₂ : Finset ℕ) (a₁ a₂ h₁ h₂ : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ w ∈ v.powerset, ∑ z₁ ∈ Z₁.powerset, ∑ z₂ ∈ Z₂.powerset,
    |(((Finset.range ℓ).filter (fun h => pat v ((a₁ * h + h₁) % M) = w ∧
          pat Z₁ ((a₁ * h + h₁) % M) = z₁ ∧ pat Z₂ ((a₂ * h + h₂) % M) = z₂)).card : ℝ) / ℓ -
      (((Finset.range ℓ).filter (fun h => pat Z₁ ((a₁ * h + h₁) % M) = z₁ ∧
          pat Z₂ ((a₂ * h + h₂) % M) = z₂)).card : ℝ) / ℓ / 2 ^ v.card|

/-- `S` is a union of at most `k` intervals (blocks). -/
def UnionOfBlocks (S : Finset ℕ) (k : ℕ) : Prop :=
  ∃ I : Fin k → ℕ × ℕ, S = Finset.univ.biUnion (fun j => Finset.Ico (I j).1 (I j).2)

/-- Conditions (G1)–(G3) of App. C for an observed set `O` (with `N₀ = n−1`, `T = ⌊n/10⁴⌋`,
`T₀ = ⌊n/(2·10⁵)⌋`). -/
def G123 (n r : ℕ) (O : Finset ℕ) : Prop :=
  ((O.card : ℝ) < (n / 10 ^ 4 : ℕ) / 100) ∧
  (∀ u : ℕ, 1 ≤ u → u ≤ 24 * (n / 10 ^ 4) →
    (((O.filter (fun i => i < u ∨ n - 1 - u ≤ i)).card : ℝ) < ((u : ℝ) + r) / 100)) ∧
  (∃ s : ℕ, n / 4 ≤ s ∧ s + 100 * (n / (2 * 10 ^ 5)) ≤ n / 2 ∧
    ∀ i ∈ O, ¬ (s ≤ i ∧ i < s + 100 * (n / (2 * 10 ^ 5))))

/-- Hypotheses of `prop:rq-col` on the configuration (`v` a block in `[201r, N₀−201r)`, `Z₁, Z₂`
unions of `≤ Cb (log₂ n + 1)` blocks disjoint from `v`, (G1)–(G3) for `v ∪ Z₁ ∪ Z₂`, and
`A, B_c, ℓ` as in the statement). -/
def RQColConfig (Cb n r : ℕ) (v Z₁ Z₂ : Finset ℕ) (A Bc : ℝ) (ℓ : ℕ) : Prop :=
  (∃ p q : ℕ, v = Finset.Ico p q ∧ p < q ∧ 201 * r ≤ p ∧ q + 201 * r ≤ n - 1) ∧
  UnionOfBlocks Z₁ (Cb * (Nat.log 2 n + 1)) ∧ UnionOfBlocks Z₂ (Cb * (Nat.log 2 n + 1)) ∧
  Disjoint v Z₁ ∧ Disjoint v Z₂ ∧ G123 n r (v ∪ Z₁ ∪ Z₂) ∧
  1 ≤ A ∧ 1 ≤ Bc ∧ (2 : ℝ) ^ ((n : ℝ) - r) ≤ A * Bc ∧ (2 : ℝ) ^ (2 * (n : ℝ) / 5) ≤ Bc ∧
  A ≤ (2 : ℝ) ^ ((n : ℝ) / 2) ∧ Bc * (2 : ℝ) ^ (-(5 * (r : ℝ) + 10)) ≤ ℓ

/-- Integers `a ∈ [A, 2A)`. -/
def aRange (A : ℝ) : Finset ℕ := Finset.Ico ⌈A⌉₊ ⌈2 * A⌉₊

/-- **`prop:rq-col` (frozen C.1).** For every margin sequence `r(n)` with `log² n = o(r)`, and every
block-count constant `Cb`, there is `C` such that for all large `n` with `r ≤ T/100`, all
configurations, all `ℓ`, `h₁, h₂`: the one-slope average (`Z₂ = ∅`) and, when `A ≥ 2^{n/11}`, the
two-slope average are `≤ C·2^{−25r}`. (`M = 2^{N₀}`, `N₀ = n−1`.) -/
def RQ_col : Prop :=
  ∀ r : ℕ → ℕ, Filter.Tendsto (fun n : ℕ => (Real.log n) ^ 2 / (r n : ℝ)) Filter.atTop (nhds 0) →
  ∀ Cb : ℕ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ r n → 100 * r n ≤ n / 10 ^ 4 →
    ∀ (v Z₁ Z₂ : Finset ℕ) (A Bc : ℝ) (ℓ : ℕ), RQColConfig Cb n (r n) v Z₁ Z₂ A Bc ℓ →
    ∀ h₁ h₂ : ℕ,
      (Z₂ = ∅ → (1 / A) * ∑ a₁ ∈ aRange A, meanTV (2 ^ (n - 1)) ℓ v Z₁ ∅ a₁ 0 h₁ 0
          ≤ C * (2 : ℝ) ^ (-(25 * (r n : ℝ)))) ∧
      ((2 : ℝ) ^ ((n : ℝ) / 11) ≤ A →
        (1 / A ^ 2) * ∑ a₁ ∈ aRange A, ∑ a₂ ∈ aRange A, meanTV (2 ^ (n - 1)) ℓ v Z₁ Z₂ a₁ a₂ h₁ h₂
          ≤ C * (2 : ℝ) ^ (-(25 * (r n : ℝ))))

/-! ## Named intermediate nodes -/

/-- Box Cauchy–Schwarz on `ℤ/Nℤ` (standard; numerically checked by
`d1220-scripts/rq_boxcs_check.py`). -/
def N_boxCS : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℂ) (F₁ F₂ F₃ : ℕ → ℕ → ℂ), 0 < N →
    (∀ u v, ‖F₁ u v‖ ≤ 1) → (∀ u v, ‖F₂ u v‖ ≤ 1) → (∀ u v, ‖F₃ u v‖ ≤ 1) →
    ‖(1 / (N : ℂ) ^ 3) * ∑ y₁ ∈ Finset.range N, ∑ y₂ ∈ Finset.range N, ∑ y₃ ∈ Finset.range N,
        f ((y₁ + y₂ + y₃) % N) * F₁ y₂ y₃ * F₂ y₁ y₃ * F₃ y₁ y₂‖ ^ 8 ≤ gowersU3Norm8 N f

/-- **Three-pass inverse node (stages (2)–(3) and the pigeonhole part of (4) of the completion of
the proof of `thm:real-quad`; this is where `prop:rq-col` and `prop:rq-res` are consumed).**
For every `ε > 0` there is `c₀ > 0` such that, for large `n`, a correlation
`|E 1_I (Λ−Λ_S) e(G)| ≥ e^{−n^{c₀}}` yields 1-bounded pair functions `F₁, F₂, F₃` on
`ℋ = ℤ/(8·2^n)ℤ` with `|E_{y ∈ ℋ³} f(y₁+y₂+y₃) F₁(y₂,y₃) F₂(y₁,y₃) F₃(y₁,y₂)| ≥ e^{−n^ε}`,
`f = 1_{[1,2^n)}(Λ − Λ_S)`. -/
def N_passes (exc : ℕ → Option ((ℕ → ℂ) × ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ L U : ℕ, L ≤ U → U ≤ 2 ^ n → ∀ (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
      Real.exp (-(n : ℝ) ^ c₀) ≤ ‖intervalExpAvg n L U (gRQ exc n) a l A‖ →
      ∃ F₁ F₂ F₃ : ℕ → ℕ → ℂ,
        (∀ u v, ‖F₁ u v‖ ≤ 1) ∧ (∀ u v, ‖F₂ u v‖ ≤ 1) ∧ (∀ u v, ‖F₃ u v‖ ≤ 1) ∧
        Real.exp (-(n : ℝ) ^ ε) ≤
          ‖(1 / ((8 * 2 ^ n : ℕ) : ℂ) ^ 3) *
            ∑ y₁ ∈ Finset.range (8 * 2 ^ n), ∑ y₂ ∈ Finset.range (8 * 2 ^ n),
              ∑ y₃ ∈ Finset.range (8 * 2 ^ n),
                fRQ exc n ((y₁ + y₂ + y₃) % (8 * 2 ^ n)) * F₁ y₂ y₃ * F₂ y₁ y₃ * F₃ y₁ y₂‖

/-- **Siegel-removal node** (last paragraph of the proof: three-word Weil bound for large `f`,
Siegel's theorem for `f ≤ n^{C_B}`, and the `W_{Z₀}`/`W_{Q₀}` comparison):
`|E 1_I (Λ_S − W_Y) e(G)| ≪_B n^{−B}`. -/
def N_siegelRough (κ : ℝ) (exc : ℕ → Option ((ℕ → ℂ) × ℝ)) : Prop :=
  ∀ useZ : Bool, ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧
    ∀ n : ℕ, 1 ≤ n → ∀ L U : ℕ, L ≤ U → U ≤ 2 ^ n →
      ∀ (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
        ‖intervalExpAvg n L U
            (fun x => siegelCorrectedModel n (exc n) x - WY κ useZ n x) a l A‖
          ≤ K * (n : ℝ) ^ (-B)

/-- **Effective `W_{Q₀}`/`W_{Z₀}` node** (SZ clause: "direct mixed-moment cube calculation"
`‖W_{Z₀} − W_{Q₀}‖_{U³} ≪ Q₀^{−1/8} + e^{−c'√n}` fed through the same passes):
`|E 1_I (W_{Q₀} − W_{Z₀}) e(G)| ≪ e^{−n^c}`. -/
def N_roughZQ (κ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧
    ∀ n : ℕ, 1 ≤ n → ∀ L U : ℕ, L ≤ U → U ≤ 2 ^ n →
      ∀ (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
        ‖intervalExpAvg n L U (fun x => WQ0 n x - WZ κ n x) a l A‖ ≤ K * Real.exp (-(n : ℝ) ^ c)

/-! ## Spec note on `prop:rq-res` (frozen C.2)
Not stated in Lean: the frozen text uses objects that the paper never defines precisely —
"simultaneous incoming phase", forms `L_z, M_z`, `DA_{vu}`, "eligible residue class of
`v`-switches", "normalized correlation", "affine edits", and the implicit `C` in `P = exp(C log² n)`.
It enters the assembly only through `N_passes`. -/

end DigitSums.H1.D1220.RQ
