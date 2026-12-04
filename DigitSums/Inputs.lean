import Mathlib
import DigitSums.PublishedInputs
import DigitSums.NoExcZero2
import DigitSums.D1Main
import DigitSums.D1Reduced
import DigitSums.FewRunsTransfer
import DigitSums.D4Families
import DigitSums.D5SmallFreqCore
import DigitSums.D5TheoremJ
import DigitSums.D7Class
import DigitSums.D7Tuples
import DigitSums.D12Finish3
import DigitSums.UstarFinal
import DigitSums.Vaaler

/-!
# Every published input, stated once (work package A8, blueprint row X1)

This file is the single index of the published theorems that the project's Lean files take as
hypotheses. Each published input has **one canonical name** in `DigitSums.Inputs`, with a
docstring giving the source, the theorem number and the exact form. Where the statement was
already written, close to its source, in `DigitSums.PublishedInputs` or `DigitSums.NoExcZero2`,
the canonical name is an `abbrev` of that statement (so it is stated once in the project, not
twice); the rest are stated here.

For every per-file hypothesis `Prop` that plays the role of a published input, the file proves
the implication (or equivalence) from the canonical statement. In particular it settles the
base-2 / base-`g` duplication of P1 and P2:

* `D1Main.P1 2 ↔ DigitSums.P1` (`P1_base2_iff`): D1's base-`g` form at `g = 2` and Paper III's
  base-2 form are equivalent (only the normalisation `c ≤ 1` versus `c < 1` differs).
* `D1Main.P2 ↔ VinogradovDavenport ↔ ∃ C₂, D5SmallFreq.P2C C₂` (`P2_D1_iff`, `P2C_iff`):
  the natural-number form, the real-`N` form and the source are equivalent.
* `D1Main.P2 → DigitSums.P2` (`P2_base2_of_D1`): Paper III's P2 (exact rational frequencies
  only) is a special case.

Papers' **own** claims that enter as `Prop` hypotheses (not published inputs) are listed in the
report `notes/round4-2026-11-25/lean-ledger/reports/A8.md`, not here; the two that look like
published inputs, D7's `PolymathDHL` and D12's per-sequence `BKMTheoremA`, are discussed at the
corresponding canonical statement.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums
namespace Inputs

open Finset Real ArithmeticFunction

/-! ## P1: Martin–Mauduit–Rivat (exponential sums over primes twisted by digits) -/

/-- **[P1] Martin–Mauduit–Rivat, Théorème A, formula (14)**, B. Martin, C. Mauduit, J. Rivat,
*Nombres premiers avec contraintes digitales multiples*, Bull. SMF 147 (2019), 259–287, §3
(= [MMR14, Théorèmes 1–2], Acta Arith. 165 (2014)): for the base `q ≥ 2` there is `c₀ = c₀(q) > 0`
with, uniformly in `x ≥ 2`, `β ∈ ℝ` and `g = Σ_{k<q} α_k |·|_k`,
`Σ_{n≤x} Λ(n) e(g(n) + βn) ≪ (log x)^4 x^{1 - c₀‖(q-1)(α_1-α_0)‖²}`.
Statement: `PublishedInputs.MMR19ThmA` (text checked against the journal PDF there). -/
abbrev MMR19ThmA (q : ℕ) : Prop := PublishedInputs.MMR19ThmA q

/-- **P1 ⇒ D1's base-`g` P1** (`D1Main.P1 g`). -/
theorem D1_P1 {g : ℕ} (hg : 2 ≤ g) (h : MMR19ThmA g) : D1Main.P1 g :=
  PublishedInputs.D1_P1_of_MMR19 hg h

/-- **P1 (base 2) ⇒ Paper III's base-2 P1** (`DigitSums.P1`). -/
theorem P1_base2 (h : MMR19ThmA 2) : DigitSums.P1 := PublishedInputs.P1_of_MMR19 h

/-- The base-2 instance of D1's `P1K` is Paper III's `P1K` (constants in the other order). -/
theorem P1K_base2_iff (K c : ℝ) : D1Main.P1K 2 K c ↔ DigitSums.P1K c K := by
  have e : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  unfold D1Main.P1K DigitSums.P1K
  simp only [e, one_mul]
  rfl

/-- **The base-2 / base-`g` duplication of P1 is settled**: D1's `P1 2` and Paper III's `P1`
are equivalent. (D1 normalises `0 < c ≤ 1`, Paper III `0 < c < 1`; halving `c` passes from one to
the other, since a smaller `c` gives a weaker bound.) -/
theorem P1_base2_iff : D1Main.P1 2 ↔ DigitSums.P1 := by
  constructor
  · rintro ⟨K, c, hK, hc, hc1, hb⟩
    refine ⟨c / 2, K, by positivity, by linarith, hK, ?_⟩
    have hb' := (P1K_base2_iff K c).1 hb
    intro γ ϑ x hx
    refine (hb' γ ϑ x hx).trans ?_
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
    exact PublishedInputs.rhs_mono hx1 le_rfl (by linarith) (by linarith)
  · rintro ⟨c, K, hc, hc1, hK, hb⟩
    exact ⟨K, c, hK, hc, hc1.le, (P1K_base2_iff K c).2 hb⟩

/-- The form of P1 that D4 (`D4Families.cor_paritypairs`) takes: `P1K c₁ K₁` with
`0 < c₁ ≤ 1 ≤ K₁`, from the canonical P1. -/
theorem P1K_D4 (h : MMR19ThmA 2) :
    ∃ c₁ K₁ : ℝ, DigitSums.P1K c₁ K₁ ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧ 1 ≤ K₁ := by
  obtain ⟨c, K, hc, hc1, hK, hb⟩ := P1_base2 h
  exact ⟨c, K, hb, hc, hc1.le, hK⟩

/-- The form of P1 that D1's main theorem (`D1Reduced.thm_main_from_inputs2`) takes: common
constants `K₁ ≥ 1`, `0 < c₀ ≤ 1` for three bases, from the canonical P1 in each base. -/
theorem P1K_D1_common (gb : Fin 3 → ℕ) (hgb : ∀ i, 2 ≤ gb i) (h : ∀ i, MMR19ThmA (gb i)) :
    ∃ K₁ c₀ : ℝ, 1 ≤ K₁ ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ i, D1Main.P1K (gb i) K₁ c₀ :=
  D1Reduced.P1_common gb fun i => D1_P1 (hgb i) (h i)

/-- **Mauduit–Rivat 2010, Théorème 1** (Ann. of Math. 171 (2010), §2, p. 1596): the qualitative
Gelfond theorem. Statement: `PublishedInputs.MR10Thm1`. It implies no per-file `Prop` (no
rotation `e(θn)`, exponent depending on `α`); it is listed for completeness. -/
abbrev MR10Thm1 (q : ℕ) : Prop := PublishedInputs.MR10Thm1 q

/-! ## P2: Vinogradov's estimate (Davenport Ch. 25) -/

/-- **[P2] Vinogradov's estimate**, H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74,
Chapter 25 (main theorem, via Vaughan's identity): if `|α - a/q| ≤ q^{-2}`, `(a,q) = 1`, then
`Σ_{n≤N} Λ(n)e(αn) ≪ (N q^{-1/2} + N^{4/5} + N^{1/2} q^{1/2})(log N)^4`, absolute constant.
Statement: `PublishedInputs.VinogradovDavenport` (display number not re-checked; whether the
source has `≤` or `<` in `|α - a/q| ≤ q^{-2}` was not re-checked either). -/
abbrev VinogradovDavenport : Prop := PublishedInputs.VinogradovDavenport

/-- D5's `P2C` is the body of the source statement: definitional equivalence. -/
theorem P2C_iff : VinogradovDavenport ↔ ∃ C₂, D5SmallFreq.P2C C₂ := Iff.rfl

/-- **P2 ⇒ D1's P2** (`D1Main.P2`). -/
theorem D1_P2 (h : VinogradovDavenport) : D1Main.P2 := PublishedInputs.D1_P2_of_Vinogradov h

/-- The shape of P2 is monotone in the length: `x ≤ N` (both `≥ 1`) gives a smaller bound. -/
theorem vino_shape_mono {x N : ℝ} (hx : 1 ≤ x) (hxN : x ≤ N) (q : ℕ) :
    Real.log x ^ 4 * (x / Real.sqrt q + x ^ (4 / 5 : ℝ) + Real.sqrt x * Real.sqrt q) ≤
      Real.log N ^ 4 * (N / Real.sqrt q + N ^ (4 / 5 : ℝ) + Real.sqrt N * Real.sqrt q) := by
  have h0 : (0 : ℝ) ≤ x := by linarith
  have hl : Real.log x ≤ Real.log N := Real.log_le_log (by linarith) hxN
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h4 : Real.log x ^ 4 ≤ Real.log N ^ 4 := pow_le_pow_left₀ hl0 hl 4
  have hsq : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  have t1 : x / Real.sqrt q ≤ N / Real.sqrt q := div_le_div_of_nonneg_right hxN hsq
  have t2 : x ^ (4 / 5 : ℝ) ≤ N ^ (4 / 5 : ℝ) := Real.rpow_le_rpow h0 hxN (by norm_num)
  have t3 : Real.sqrt x * Real.sqrt q ≤ Real.sqrt N * Real.sqrt q :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxN) hsq
  have hs0 := PublishedInputs.vino_shape_nonneg hx q
  have hA : 0 ≤ x / Real.sqrt q + x ^ (4 / 5 : ℝ) + Real.sqrt x * Real.sqrt q := by
    have := div_nonneg h0 hsq
    have := Real.rpow_nonneg h0 (4 / 5 : ℝ)
    have := mul_nonneg (Real.sqrt_nonneg x) hsq
    linarith
  calc Real.log x ^ 4 * (x / Real.sqrt q + x ^ (4 / 5 : ℝ) + Real.sqrt x * Real.sqrt q)
      ≤ Real.log N ^ 4 * (x / Real.sqrt q + x ^ (4 / 5 : ℝ) + Real.sqrt x * Real.sqrt q) :=
        mul_le_mul_of_nonneg_right h4 hA
    _ ≤ Real.log N ^ 4 * (N / Real.sqrt q + N ^ (4 / 5 : ℝ) + Real.sqrt N * Real.sqrt q) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (le_trans hl0 hl) 4)

/-- **D1's P2 is equivalent to the source statement**: the natural-number form (`x ∈ ℕ`) and the
real form (`N ∈ ℝ`, sum to `⌊N⌋`) say the same thing, since the bound is monotone in the length. -/
theorem P2_D1_iff : D1Main.P2 ↔ VinogradovDavenport := by
  refine ⟨fun ⟨C, hC0, hC⟩ => ⟨C, fun α a q hq hco happ N hN => ?_⟩, D1_P2⟩
  have hx2 : 2 ≤ ⌊N⌋₊ := Nat.le_floor (by exact_mod_cast hN)
  have hb := hC α a q hq hco happ ⌊N⌋₊ hx2
  have hx1 : (1 : ℝ) ≤ (⌊N⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊N⌋₊)
  have hxN : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le (by linarith)
  refine hb.trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (vino_shape_mono hx1 hxN q) hC0

/-- **P2 ⇒ Paper III's base-2 P2** (`DigitSums.P2`: exact rational frequencies `a/q`). -/
theorem P2_base2 (h : VinogradovDavenport) : DigitSums.P2 := PublishedInputs.P2_of_Vinogradov h

/-- Paper III's P2 is a special case of D1's (the converse direction does not follow formally:
`DigitSums.P2` says nothing at irrational `α`). -/
theorem P2_base2_of_D1 (h : D1Main.P2) : DigitSums.P2 := P2_base2 (P2_D1_iff.1 h)

/-! ## P5 and the Rosser–Schoenfeld bounds -/

/-- **[P5] Rosser–Schoenfeld 1962, Theorem 12** (Illinois J. Math. 6, 64–94): `ψ(x) < 1.03883 x`
for `x > 0`. Statement: `PublishedInputs.RosserSchoenfeldThm12` (from memory of the source; page
not re-checked). -/
abbrev RosserSchoenfeldThm12 : Prop := PublishedInputs.RosserSchoenfeldThm12

/-- **P5 ⇒ D1's P5** (`D1Main.P5`: `Σ_{u≤x} Λ(u) ≤ 1.04 x`). -/
theorem D1_P5 (h : RosserSchoenfeldThm12) : D1Main.P5 := PublishedInputs.D1_P5_of_RS h

open Chebyshev in
/-- **Rosser–Schoenfeld 1962, Theorem 13** (same paper): `ψ(x) - θ(x) < 1.42620 √x` for `x > 0`
(statement as quoted in `D5TheoremJ.RSpsiTheta`, from memory of the source; not re-checked
against the paper). `ψ`, `θ` are Mathlib's `Chebyshev.psi`, `Chebyshev.theta`. -/
def RosserSchoenfeldThm13 : Prop := ∀ x : ℝ, 0 < x → ψ x - θ x < 1.42620 * Real.sqrt x

/-- **Rosser–Schoenfeld Theorem 13 ⇒ D5's rounded form** (`D5TheoremJ.RSpsiTheta`,
`ψ(x) - θ(x) < 1.43 √x`). -/
theorem RSpsiTheta_of_Thm13 (h : RosserSchoenfeldThm13) : D5TheoremJ.RSpsiTheta := by
  intro x hx
  have h1 := h x hx
  have : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  linarith

/-! ## P3, PNT2: the prime number theorem with the classical error term -/

/-- **[PNT in progressions] Davenport, *Multiplicative Number Theory*, Ch. 20, with the
exceptional zero read as in Ch. 14** (a real zero of the `L`-function of a real character), for
every sufficiently small zero-free-region constant `c`: for `q ≤ exp(C₀ √(log x))` without an
exceptional zero, `ψ(x;q,a) = x/φ(q) + O(x exp(-c' √(log x)))`. Statement:
`NoExcZero2.PNTAPDavenportRealSmall` (the literal reading of the source; the reduction from
Davenport's single constant `c_D` to all `c ≤ c_D` is part of the reading, see there). -/
abbrev PNTAPDavenport : Prop := NoExcZero2.PNTAPDavenportRealSmall

/-- **PNT in progressions ⇒ Paper III's PNT2** (`DigitSums.PNT2`), with no further hypothesis:
the absence of exceptional zeros for the moduli `2^k` is Lean-checked in `NoExcZero2`. -/
theorem PNT2_of_PNTAP (h : PNTAPDavenport) : DigitSums.PNT2 :=
  NoExcZero2.PNT2_of_DavenportRealSmall h

/-- **PNT in progressions ⇒ the all-character form** `PublishedInputs.PNTAPDavenport` (the
condition "no exceptional zero for every character" is stronger, so that form is weaker). -/
theorem PNTAPall_of_PNTAP (h : PNTAPDavenport) : PublishedInputs.PNTAPDavenport := by
  obtain ⟨c₁, hc₁, hb⟩ := h
  exact ⟨c₁, hc₁, NoExcZero2.PNTAPDavenportC_of_real (hb c₁ hc₁ le_rfl)⟩

/-- **Davenport Ch. 14, zero-free region for complex characters.** Statement:
`NoExcZero2.ZeroFreeComplexDavenport`. With the all-character form of the PNT in progressions
it gives PNT2 (`NoExcZero2.PNT2_of_Davenport`); with the canonical `PNTAPDavenport` it is not
needed. -/
abbrev ZeroFreeComplexDavenport (c₁ : ℝ) : Prop := NoExcZero2.ZeroFreeComplexDavenport c₁

open Chebyshev in
/-- **[P3] The prime number theorem with the de la Vallée Poussin error term**, Davenport,
*Multiplicative Number Theory*, Ch. 18: `ψ(x) = x + O(x exp(-c √(log x)))` for an absolute
`c > 0`. No per-file `Prop` of the project has this form (D3 §6 uses it in an unformalized part);
it follows from the canonical `PNTAPDavenport` at `q = 1` (`P3_of_PNTAP`). -/
def PNTClassical : Prop :=
  ∃ c K : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x → |ψ x - x| ≤ K * x * Real.exp (-(c * Real.sqrt (Real.log x)))

open Chebyshev in
/-- **P3 from the PNT in progressions at `q = 1`** (the exceptional-zero condition is empty for
`q = 1`, since `log 1 = 0`). -/
theorem P3_of_PNTAP (h : PNTAPDavenport) : PNTClassical := by
  obtain ⟨c₁, hc₁, hb⟩ := h
  obtain ⟨c', K, hc', hK⟩ := hb c₁ hc₁ le_rfl 1 one_pos
  refine ⟨c', K, hc', fun x hx => ?_⟩
  have hne : NoExcZero2.NoExcZeroReal c₁ 1 := by
    intro χ _ β h1 h2
    simp at h1
    linarith
  have := hK x hx 1 inferInstance (by
    have := Real.add_one_le_exp (1 * Real.sqrt (Real.log x))
    have : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
    push_cast; linarith) hne 0 (Nat.coprime_zero_left 1 |>.2 rfl)
  have hpsi : PublishedInputs.psiQA x 1 0 = ψ x := by
    rw [PublishedInputs.psiQA, Chebyshev.psi]
    congr 1
    ext n
    simp [Nat.mod_one]
  rw [hpsi] at this
  simpa using this

/-- **Siegel–Walfisz**, Davenport Ch. 22, in its standard form: for every `N > 0` there are
`C = C(N) > 0` and `K = K(N)` such that `|ψ(x; q, a) - x/φ(q)| ≤ K x exp(-C √(log x))` for
`q ≤ (log x)^N`, `(a, q) = 1`. The constant `C` depends on `N`. `PublishedInputs.SiegelWalfisz`
(one `C` for all `N`) is stronger than the published theorem and is not a canonical input; it
implies this one (`D5SWFix.siegelWalfiszN_of_SW`). This is the statement of
`D5SWFix.SiegelWalfiszN`, the input of Theorem S (`D5SWFix.theoremS_of_publishedN`, used at
`N = 5`). D7's own claim `Sec6Hyp1` uses it inside an unformalized proof. -/
def SiegelWalfisz : Prop :=
  ∀ N : ℝ, 0 < N → ∃ C : ℝ, 0 < C ∧ ∃ K : ℝ,
    ∀ x : ℝ, 2 ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ N → ∀ a : ℕ, Nat.Coprime a q →
      |PublishedInputs.psiQA x q a - x / (Nat.totient q : ℝ)| ≤
        K * x * Real.exp (-(C * Real.sqrt (Real.log x)))

/-- **Bombieri–Vinogradov**, Bombieri 1965 Theorem 17 / Davenport Ch. 28. Statement:
`PublishedInputs.BombieriVinogradov`. No per-file `Prop` uses it. -/
abbrev BombieriVinogradov : Prop := PublishedInputs.BombieriVinogradov

/-- **The generalised Riemann hypothesis for Dirichlet `L`-functions**: every zero of
`L(s, χ)` in the critical strip `0 < Re s < 1` has `Re s = 1/2`. Used by D1 App. A, D3 §8.2,
D4 §6, D5 §§10, 13 in parts that are not formalized; no per-file `Prop` has this form. -/
def GRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-! ## P6: the Goldbach function in mean square (D4) -/

/-- **[P6] The Goldbach function in mean square**, as quoted in D4 §2 from Zaccagnini (2012,
Thm 4.1) and Vaughan, *The Hardy–Littlewood Method*, §3.2 (neither source available): for every
`A > 0`, `Σ_{m≤X, m even} (r₂'(m) - m𝔖_G(m))² ≪_A X³ (log X)^{-A}`, prime weights
`log p₁ log p₂`. Statement: `PublishedInputs.GoldbachMeanSquare`. -/
abbrev GoldbachMeanSquare : Prop := PublishedInputs.GoldbachMeanSquare

/-- **P6 (Λ-weighted form, with a comparison function `S ≥ 9/8`) ⇒ D4's `P6exc`**. The passage
from the canonical `GoldbachMeanSquare` (prime weights, `S = 𝔖_G`) to the `Λ`-weighted form
`PublishedInputs.GoldbachMeanSquareLam` (prime powers, `O(√m (log m)²)` per `m`) and the bound
`𝔖_G ≥ 9/8` are **not** Lean-checked; this is the remaining gap between P6 and `P6exc`. -/
theorem P6exc_of_P6Lam (S : ℕ → ℝ) (hS : ∀ m, 9 / 8 ≤ S m)
    (h : PublishedInputs.GoldbachMeanSquareLam S) : D4Families.P6exc :=
  PublishedInputs.P6exc_of_meanSquareLam S hS h

/-! ## Bounded gaps: Polymath8b and Maynard 2016 -/

/-- **[Poly8b] Polymath8b, Theorem 3.2 (i)**: `DHL[50, 2]` (Res. Math. Sci. 1 (2014), Art. 12,
arXiv:1407.4897, §3). Statement: `PublishedInputs.Polymath8bThm32i`.

It does **not** imply D7's `D7Tuples.PolymathDHL 50 M`, which restricts `n ∈ [x, 2x]` to an
arbitrary admissible class `b` modulo `W' = lcm(2^M, W)`, uniformly in `b`. That `Prop` is D7's
own Theorem `claim:polymath` (proved in D7 by re-running the Polymath argument with `W'`), so it
is listed among the papers' own claims, not among the inputs. -/
abbrev Polymath8bThm32i : Prop := PublishedInputs.Polymath8bThm32i

/-- **Polymath8b, Theorem 3.2 (xii)**, conclusion `DHL[3,2]` (the hypothesis GEH is not
formalized). Statement: `PublishedInputs.Polymath8bThm32xii_conclusion`. -/
abbrev Polymath8bThm32xii_conclusion : Prop := PublishedInputs.Polymath8bThm32xii_conclusion

/-- **[May16] Maynard, *Dense clusters of primes in subsets*, Compos. Math. 152 (2016),
Theorem 3.1** (arXiv:1405.2593, §3), both clauses, in the reading of `D7Class` (`α = 1`, fixed
data, `x` large, "at least one `n`"): the main clause `D7Class.May16Thm31` and the last clause
("the primes can be taken consecutive", `P = ℙ`, a common leading coefficient)
`D7Class.May16Thm31Consecutive`. The source text was checked against the arXiv PDF in
`D7Class`. -/
def May16Thm31 : Prop := D7Class.May16Thm31 ∧ D7Class.May16Thm31Consecutive

/-- **May16 ⇒ D7's `May16Thm31Consecutive`** (the form `D7Class.thm_gapclass` takes). -/
theorem May16_consecutive (h : May16Thm31) : D7Class.May16Thm31Consecutive := h.2

/-- **May16 ⇒ the main clause** `D7Class.May16Thm31` (used by no headline theorem). -/
theorem May16_main (h : May16Thm31) : D7Class.May16Thm31 := h.1

/-! ## Automatic sequences: Byszewski–Konieczny–Müllner -/

/-- `f` is `g`-automatic: there is a finite automaton (states `σ`, initial state `s₀`,
transition `δ`, output `τ`) such that `f(n)` is the output after reading the base-`g` digits of
`n` from the least significant one (`Nat.digits g n`, no leading zeros). Reading from the least
or from the most significant digit, with or without leading zeros, gives the same class of
sequences (a classical fact of automata theory, not formalized here); this is the direction
D12 §1 uses for `f_t`. -/
def IsAutomatic (g : ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (s₀ : σ) (δ : σ → ℕ → σ) (τ : σ → ℂ),
    ∀ n, f n = τ ((Nat.digits g n).foldl δ s₀)

/-- **[BKM] Byszewski–Konieczny–Müllner 2023, Theorem A**, in the form D12 §1 quotes it: an
automatic sequence that does not correlate with periodic sequences is Gowers uniform with power
saving (`‖f‖_{U^k[N]} ≪_k N^{-κ_k}` for every `k ≥ 2`). The definitions of "does not correlate"
(`D12Finish2.NoCorr`) and of the Gowers norm on `[N]` (`D12Gowers.gowersInt`, through
`D12Finish3.GowersUPS`) are D12's; the exact wording and normalisation of BKM's Theorem A were not
re-checked against the paper for this module. -/
def BKMThmA : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ f : ℕ → ℂ, IsAutomatic g f → D12Finish2.NoCorr f → D12Finish3.GowersUPS f

/-- **BKM ⇒ D12's per-sequence `BKMTheoremA f`**, for an automatic `f`. D12's
`criterion_last` takes `BKMTheoremA f_t` for `f_t = e((t/b)Φ_r)`; that `f_t` is automatic is
stated in D12 §1 (an automaton remembering the last `r - 1` digits and the partial sum of `φ`
modulo `b`) but is **not** Lean-checked, so the bridge needs it as a hypothesis. -/
theorem BKMTheoremA_of_BKM (h : BKMThmA) {g : ℕ} (hg : 2 ≤ g) {f : ℕ → ℂ}
    (hf : IsAutomatic g f) : D12Finish3.BKMTheoremA f :=
  h g hg f hf

/-! ## Mauduit–Rivat 2015 (no longer an input: a consequence of the formalized Theorem U*) -/

/-- **Mauduit–Rivat 2015, Theorem 1** (`q = 2`, J. Eur. Math. Soc. 17 (2015), (8), p. 2598).
Statement: `PublishedInputs.MR15Thm1`. -/
abbrev MR15Thm1 : Prop := PublishedInputs.MR15Thm1

/-- The carry property gets weaker as the constant grows. -/
theorem carryConst_mono {C C' : ℝ} {f : ℕ → ℂ} (h : CarryConst C f) (hC : C ≤ C') :
    CarryConst C' f := by
  intro lam κ ρ hρ
  refine (h lam κ ρ hρ).trans ?_
  exact mul_le_mul_of_nonneg_right hC (by positivity)

/-- **Mauduit–Rivat 2015, Theorem 1 (`q = 2`) is a theorem of the project**: it follows from
Theorem U* (`UstarFinal.thmUstar`, Lean-checked with no hypothesis), with `c₁ = 4000 √max(C,1)`,
`c₂ = 4` (the assumption `γ → ∞` is not needed). So MR15 is not an input of any Lean theorem. -/
theorem MR15Thm1_holds : MR15Thm1 := by
  intro γ hγ _ f hf ⟨C, hC⟩ hF
  refine ⟨4000 * Real.sqrt (max C 1), 4, fun x hx ϑ => ?_⟩
  have := UstarFinal.thmUstar (max C 1) (le_max_right _ _) γ hγ f hf
    (carryConst_mono hC (le_max_left _ _)) hF x hx ϑ
  have e : Real.log x ^ (4 : ℝ) = Real.log x ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  rw [e]
  exact this

/-! ## Vaaler (no longer an input) -/

/-- **[P4] Vaaler 1985, Theorems 18–19**: D1's `D1Wiring.P4` is Lean-checked with no hypothesis
(`Vaaler.P4_holds`), so it is not an input. -/
theorem P4_holds : D1Wiring.P4 := Vaaler.P4_holds

end Inputs
end DigitSums

#print axioms DigitSums.Inputs.D1_P1
#print axioms DigitSums.Inputs.P1_base2
#print axioms DigitSums.Inputs.P1K_base2_iff
#print axioms DigitSums.Inputs.P1_base2_iff
#print axioms DigitSums.Inputs.P1K_D4
#print axioms DigitSums.Inputs.P1K_D1_common
#print axioms DigitSums.Inputs.P2C_iff
#print axioms DigitSums.Inputs.D1_P2
#print axioms DigitSums.Inputs.vino_shape_mono
#print axioms DigitSums.Inputs.P2_D1_iff
#print axioms DigitSums.Inputs.P2_base2
#print axioms DigitSums.Inputs.P2_base2_of_D1
#print axioms DigitSums.Inputs.D1_P5
#print axioms DigitSums.Inputs.RSpsiTheta_of_Thm13
#print axioms DigitSums.Inputs.PNT2_of_PNTAP
#print axioms DigitSums.Inputs.PNTAPall_of_PNTAP
#print axioms DigitSums.Inputs.P3_of_PNTAP
#print axioms DigitSums.Inputs.P6exc_of_P6Lam
#print axioms DigitSums.Inputs.May16_consecutive
#print axioms DigitSums.Inputs.May16_main
#print axioms DigitSums.Inputs.BKMTheoremA_of_BKM
#print axioms DigitSums.Inputs.carryConst_mono
#print axioms DigitSums.Inputs.MR15Thm1_holds
#print axioms DigitSums.Inputs.P4_holds
