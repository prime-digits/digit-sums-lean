import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.SpecB7LargeBase
import DigitSums.H1.V36aItem6_RealQuadratic

/-!
# Q13119: frozen statements for the statements that are NEW in Paper 1 v7.1

STATEMENTS ONLY (each is a `Prop` definition; nothing here is assumed or proved).
Sources (md5 read at write time):
* `series/H1/final-1217/v7.1/Paper1-v7.1.tex` (md5 1c6933b65b27a04cd834fdfb3ea532d1):
  - `thm:twofifths`        ll. 339-357  (Level 2/5 over prime moduli, GRH-free, power saving);
  - `thm:separated-blocks` ll. 360-390  (Separated digit blocks at prime moduli, with the 2-adic alternative).
* `series/H1/final-1217/v7.1/HELD-COMPANION.tex` (companion appendix of the same v7.1 folder; the labels
  `thm:band-real` (l. 59) and `cor:dense-real` (l. 277) are NOT in Paper1-v7.1.tex itself):
  - `thm:band-real`, `cor:dense-real`.

READINGS (every choice where the source is informal; flagged for the blind reader):
* `max over a, y` inside the sum over q  = universally quantified choice functions `a`, `y`
  (every max is over a finite set), as in `DigitSums.H1.Spec`.  `Delta g 1 y q a` is the unit-centred
  discrepancy on `1 ≤ n ≤ y`; for prime `q`, `φ(q) = q-1` and `(n,q)=1 ⇔ q ∤ n`, so it is the printed expression.
* `≪_{params}` = `∃ K` chosen after the parameters, before everything uniform.
* `η_b(α)` = real `limsup` of `(1/L) log_b Σ_h |F̂_L(h)|`; the sequence lies in `[0,1/2]`,
  so the real `limsup` is the true one.
* `thm:separated-blocks` second assertion ("for even b and α=1/2 one may instead take any nonempty such union with
  |J| ≤ γ log_b N + O(1) whose top position + 1 lies in [σ log_b N,(1-σ) log_b N]"): READING R-ALT keeps the
  hypothesis `γ η_b(1/2) < (2-5θ)/8` and the bound `|J| ≤ γ log_b N + C0`, and replaces `|J| = γ log_b N + O(1)` by
  `≤` plus the position window.  (The proof uses `‖F̂‖_1 ≤ N^{γ η + o(1)}`, which needs exactly `|J| ≤ γ log_b N + O(1)`.)
* `thm:band-real`: all objects (`Q0Scale`, `ZScale`, `roughSieveWeight`, `WQ0`, `WZ`, `bitVec`, `quadDigitPhase`,
  `gowersU3Norm8`) are the concrete, already-audited definitions of `DigitSums.H1.V36a.Item6`
  (`H1/V36aItem6_RealQuadratic.lean`, Q11125/Q11767).  "The stated interval U^3 comparison with Λ_S and the exclusion
  of exceptional zeros" is the named literature hypothesis `Lit_LengU3_NoExc`: Leng's stretched-exponential U^3
  comparison (printed form `Item6.LengU3PrimeInput`) specialised to `exc = none`, i.e. `Λ_S = W_{Q0}` after the
  exclusion of exceptional zeros [SZ] (house rule: counts as published).  `κ0` "fixed and small": READING
  `∃ κ1 > 0, ∀ κ0 ∈ (0,κ1]`.  The real polynomial `P` of degree ≤ 2 is `a1 m + a2 m^2` (its constant is `a0`
  inside `quadDigitPhase`).
* `cor:dense-real`: "sufficiently small fixed ζ" is `∃ ζ0 > 0, ∀ ζ ∈ (0, ζ0]`, with `ζ0` depending on `B, C`;
  operator norm `≤ n^C` is `|U v|_2 ≤ n^C |v|_2` for all real vectors `v`.
-/

open Finset
open scoped BigOperators Classical

noncomputable section

namespace DigitSums.H1.Q13119NS.Spec

open DigitSums.H1.Spec (e Delta liouville vonMangoldtC moebiusC)
open SpecB7LargeBase (digitSum digitAt)

/-! ## Common definitions -/

/-- `F̂_L(h) = b^{-L} Σ_{n<b^L} e(α s_b(n) - h n / b^L)` (Paper 1, §"Prime moduli"). -/
def FhatL (b : ℕ) (α : ℝ) (L h : ℕ) : ℂ :=
  (((b ^ L : ℕ) : ℂ))⁻¹ *
    ∑ n ∈ range (b ^ L), e (α * (digitSum b n : ℝ) - (h : ℝ) * (n : ℝ) / ((b ^ L : ℕ) : ℝ))

/-- The Fourier `L^1` exponent `η_b(α) = limsup_L (1/L) log_b Σ_{h mod b^L} |F̂_L(h)|`. -/
def etaB (b : ℕ) (α : ℝ) : ℝ :=
  Filter.limsup (fun L : ℕ => (1 / (L : ℝ)) *
    Real.logb (b : ℝ) (∑ h ∈ range (b ^ L), ‖FhatL b α L h‖)) Filter.atTop

/-- `f ∈ {Λ, μ, λ}`. -/
def IsArithWeight (f : ℕ → ℂ) : Prop :=
  f = vonMangoldtC ∨ f = moebiusC ∨ f = liouville

/-- Primes `q ≤ N^θ`. -/
def primesUpTo (N : ℕ) (θ : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊).filter Nat.Prime

/-- `J` is a union of at most `r` intervals of positions. -/
def UnionOfIntervals (J : Finset ℕ) (r : ℕ) : Prop :=
  ∃ s l : Fin r → ℕ, J = Finset.univ.biUnion (fun i => Finset.Ico (s i) (s i + l i))

/-- Block phase `F(n) = e(α Σ_{j∈J} ε_j(n))`, base `b`. -/
def blockPhase (b : ℕ) (α : ℝ) (J : Finset ℕ) (n : ℕ) : ℂ :=
  e (α * ((∑ j ∈ J, digitAt b j n : ℕ) : ℝ))

/-- The prime-moduli level sum for a weight `g` (`max` over `a`, `y ≤ N` as choice functions). -/
def primeLevelSum (g : ℕ → ℂ) (N : ℕ) (θ : ℝ) (a y : ℕ → ℕ) : ℝ :=
  ∑ q ∈ primesUpTo N θ, ‖Delta g 1 (y q) q (a q)‖

/-! ## `thm:twofifths` (Paper1-v7.1.tex ll. 339-357) -/

/-- `thm:twofifths`: `b ≥ 2`, `(b-1)α ∉ ℤ`, `f ∈ {Λ,μ,λ}`, `θ ∈ [1/3, 2/5)`,
`η_b(α) < min((2-5θ)/4, (1-2θ)/6)`; then `∃ c>0`, GRH-free power saving `N^{1-c}` over prime moduli
`q ≤ N^θ`, uniformly in `a` and `y ≤ N`. -/
def twofifthsStatement : Prop :=
  ∀ (b : ℕ) (α θ : ℝ), 2 ≤ b → (∀ k : ℤ, ((b : ℝ) - 1) * α ≠ k) →
    1 / 3 ≤ θ → θ < 2 / 5 →
    etaB b α < min ((2 - 5 * θ) / 4) ((1 - 2 * θ) / 6) →
  ∃ c K : ℝ, 0 < c ∧ ∀ f : ℕ → ℂ, IsArithWeight f →
    ∀ N : ℕ, 2 ≤ N → ∀ a y : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) → (∀ q, y q ≤ N) →
      primeLevelSum (fun n => f n * e (α * (digitSum b n : ℝ))) N θ a y ≤ K * (N : ℝ) ^ (1 - c)

/-! ## `thm:separated-blocks` (Paper1-v7.1.tex ll. 360-390) -/

/-- First assertion of `thm:separated-blocks`. -/
def sepBlocksMain : Prop :=
  ∀ (b : ℕ) (α : ℝ) (r : ℕ) (θ γ C0 : ℝ), 2 ≤ b → (∀ k : ℤ, ((b : ℝ) - 1) * α ≠ k) →
    1 ≤ r → 1 / 3 < θ → θ < 2 / 5 → 0 < γ → 0 ≤ C0 →
    γ * etaB b α < (2 - 5 * θ) / 8 →
  ∃ c K : ℝ, 0 < c ∧ ∀ f : ℕ → ℂ, IsArithWeight f →
    ∀ N : ℕ, 2 ≤ N → ∀ J : Finset ℕ,
      J ⊆ range ⌈Real.logb (b : ℝ) (2 * N)⌉₊ → UnionOfIntervals J r →
      |(J.card : ℝ) - γ * Real.logb (b : ℝ) N| ≤ C0 →
    ∀ a y : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) → (∀ q, y q ≤ N) →
      primeLevelSum (fun n => f n * blockPhase b α J n) N θ a y ≤ K * (N : ℝ) ^ (1 - c)

/-- Second assertion (READING R-ALT, see header): even `b`, `α = 1/2`, nonempty `J` with
`|J| ≤ γ log_b N + C0` and `σ log_b N ≤ max J + 1 ≤ (1-σ) log_b N`; constants depend on `σ`. -/
def sepBlocksEven : Prop :=
  ∀ (b : ℕ) (r : ℕ) (θ γ C0 σ : ℝ), 2 ≤ b → Even b →
    1 ≤ r → 1 / 3 < θ → θ < 2 / 5 → 0 < γ → 0 ≤ C0 → 0 < σ → σ < 1 / 2 →
    γ * etaB b (1 / 2) < (2 - 5 * θ) / 8 →
  ∃ c K : ℝ, 0 < c ∧ ∀ f : ℕ → ℂ, IsArithWeight f →
    ∀ N : ℕ, 2 ≤ N → ∀ J : Finset ℕ, J.Nonempty →
      J ⊆ range ⌈Real.logb (b : ℝ) (2 * N)⌉₊ → UnionOfIntervals J r →
      (J.card : ℝ) ≤ γ * Real.logb (b : ℝ) N + C0 →
      σ * Real.logb (b : ℝ) N ≤ ((J.sup id : ℕ) : ℝ) + 1 →
      ((J.sup id : ℕ) : ℝ) + 1 ≤ (1 - σ) * Real.logb (b : ℝ) N →
    ∀ a y : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) → (∀ q, y q ≤ N) →
      primeLevelSum (fun n => f n * blockPhase b (1 / 2) J n) N θ a y ≤ K * (N : ℝ) ^ (1 - c)

/-- `thm:separated-blocks` (both assertions). -/
def sepBlocksStatement : Prop := sepBlocksMain ∧ sepBlocksEven

/-! ## Companion: `thm:band-real` and `cor:dense-real` (HELD-COMPANION.tex ll. 59, 277) -/

open DigitSums.H1.V36a.Item6 (bitVec Q0Scale ZScale roughSieveWeight WQ0 WZ gowersU3Norm8 quadDigitPhase)

/-- LITERATURE HYPOTHESIS (status CITED): Leng's stretched-exponential `U^3` comparison of `Λ` with
`Λ_S`, in the case `Λ_S = W_{Q0}` (no exceptional zero, [SZ]).  It is `Item6.LengU3PrimeInput` with `exc := none`. -/
def Lit_LengU3_NoExc : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    gowersU3Norm8 (8 * 2 ^ n)
      (fun x => if 1 ≤ x ∧ x < 2 ^ n then vonMangoldtC x - WQ0 n x else 0)
      ≤ (K * Real.exp (-(n : ℝ) ^ ρ)) ^ 8

/-- Every long non-integer edge (`j - i > B`, `A_ij ∉ ℤ`) meets the position set `S`. -/
def EdgesMeet {n : ℕ} (B : ℕ) (A : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j → B < (j : ℕ) - (i : ℕ) → (¬ ∃ z : ℤ, A i j = z) → i ∈ S ∨ j ∈ S

/-- Phase `P(m) + G_bits(m)`, `P = a1 m + a2 m²` real, `G_bits = quadDigitPhase`. -/
def bandPhase {n : ℕ} (a0 a1 a2 : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (m : ℕ) : ℝ :=
  a1 * m + a2 * (m : ℝ) ^ 2 + quadDigitPhase a0 l A m

/-- `thm:band-real`: for each fixed `B` there is `τ > 0` with, uniformly in intervals `I = [L,U) ⊆ [0,2^n)` and
real coefficients whose long non-integer edges all meet a set of `≤ n^τ` positions,
`N^{-1} |Σ_{m∈I} (Λ(m) - W_Y(m)) e(G(m))| ≪_B exp(-n^τ)`, `Y = Q_0, Z_0`. -/
def bandRealStatement : Prop :=
  Lit_LengU3_NoExc →
  ∃ κ1 : ℝ, 0 < κ1 ∧ ∀ κ0 : ℝ, 0 < κ0 → κ0 ≤ κ1 → ∀ B : ℕ,
  ∃ τ K : ℝ, 0 < τ ∧ ∀ n : ℕ, 1 ≤ n → ∀ L U : ℕ, U ≤ 2 ^ n →
    ∀ (a0 a1 a2 : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (S : Finset (Fin n)),
      (S.card : ℝ) ≤ (n : ℝ) ^ τ → EdgesMeet B A S →
    ∀ W : ℕ → ℂ, (W = WQ0 n ∨ W = WZ κ0 n) →
      (1 / ((2 : ℝ) ^ n)) *
        ‖∑ m ∈ Finset.Ico L U, (vonMangoldtC m - W m) * e (bandPhase a0 a1 a2 l A m)‖
        ≤ K * Real.exp (-((n : ℝ) ^ τ))

/-- The added dense real quadratic `x^T (U + V) x` on the bit vector `x(m)`. -/
def denseForm {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (U + V) i j * bitVec n m i * bitVec n m j

/-- `cor:dense-real`: same inputs; add `x^T(U+V)x` with symmetric `U, V`, `rank U ≤ n^ζ`, `‖U‖_op ≤ n^C`,
`Σ V_ij² ≤ n^ζ`, for sufficiently small fixed `ζ`; the exponent may shrink. -/
def denseRealStatement : Prop :=
  Lit_LengU3_NoExc →
  ∃ κ1 : ℝ, 0 < κ1 ∧ ∀ κ0 : ℝ, 0 < κ0 → κ0 ≤ κ1 → ∀ (B : ℕ) (C : ℝ),
  ∃ ζ0 : ℝ, 0 < ζ0 ∧ ∀ ζ : ℝ, 0 < ζ → ζ ≤ ζ0 →
  ∃ τ K : ℝ, 0 < τ ∧ ∀ n : ℕ, 1 ≤ n → ∀ L U : ℕ, U ≤ 2 ^ n →
    ∀ (a0 a1 a2 : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (S : Finset (Fin n)),
      (S.card : ℝ) ≤ (n : ℝ) ^ τ → EdgesMeet B A S →
    ∀ (Um Vm : Matrix (Fin n) (Fin n) ℝ), Um.IsSymm → Vm.IsSymm →
      (Um.rank : ℝ) ≤ (n : ℝ) ^ ζ →
      (∀ v : Fin n → ℝ, ∑ i, (Um.mulVec v i) ^ 2 ≤ ((n : ℝ) ^ C) ^ 2 * ∑ i, (v i) ^ 2) →
      (∑ i, ∑ j, (Vm i j) ^ 2) ≤ (n : ℝ) ^ ζ →
    ∀ W : ℕ → ℂ, (W = WQ0 n ∨ W = WZ κ0 n) →
      (1 / ((2 : ℝ) ^ n)) *
        ‖∑ m ∈ Finset.Ico L U, (vonMangoldtC m - W m) *
            e (bandPhase a0 a1 a2 l A m + denseForm Um Vm m)‖
        ≤ K * Real.exp (-((n : ℝ) ^ τ))

end DigitSums.H1.Q13119NS.Spec
