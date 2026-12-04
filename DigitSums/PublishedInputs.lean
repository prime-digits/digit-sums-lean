import Mathlib
import DigitSums.D1Main
import DigitSums.FewRunsTransfer
import DigitSums.D4Families
import DigitSums.D7Tuples
import DigitSums.PaperIIIHypU

/-!
# Published inputs, stated once and as close to the sources as possible

This module states each published theorem that the project's papers take as an input, as a
`def … : Prop` whose docstring gives the reference and the exact form of the source, and proves,
where possible, that the source statement implies the per-file hypothesis `Prop`s used elsewhere
in the project (`DigitSums.P1`, `DigitSums.D1Main.P1`, `DigitSums.P2`, `DigitSums.D1Main.P2`,
`DigitSums.D1Main.P5`, …).

Conventions. `ee x = exp(2πix)`, `dnorm x = |x - round x|` (distance to the nearest integer),
`Λ` is `ArithmeticFunction.vonMangoldt`, and a source's sum `∑_{n ≤ x}` over a real `x` is written
`∑ n ∈ Icc 1 ⌊x⌋₊` (the term `n = 0` vanishes since `Λ 0 = 0`). A source's `O(·)`, `≪` is written
with an explicit existential constant whose dependencies are exactly those of the source.

What Mathlib proves outright is marked as such: Mathlib proves the prime number theorem
`ψ(x) ~ x` (`Chebyshev.tendsto_psi_div_atTop`), hence `psi_le_104_eventually` (the bound of P5 for
all large `x`), but not the bound of P5 for every `x` (Rosser–Schoenfeld), which stays a hypothesis.
-/

namespace DigitSums
namespace PublishedInputs

open Finset Real ArithmeticFunction

/-! ## Digit counts -/

/-- `|n|_k`: the number of digits `k` in the base-`q` expansion of `n` (no leading zeros;
`Nat.digits q n` is the expansion with the least significant digit first). -/
def digitCount (q k n : ℕ) : ℕ := (Nat.digits q n).count k

/-- `s_q(n) = ∑_{0 ≤ k < q} k |n|_k`. -/
theorem digitSum_eq_sum_count {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (Nat.digits q n).sum = ∑ k ∈ range q, k * digitCount q k n := by
  classical
  rw [Finset.sum_list_count_of_subset (Nat.digits q n) (range q)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_eq_mul, mul_comm]; rfl
  · intro d hd
    rw [List.mem_toFinset] at hd
    exact Finset.mem_range.2 (Nat.digits_lt_base (by omega) hd)

/-! ## Martin–Mauduit–Rivat: the exponential sum over primes twisted by a digital function -/

/-- **Martin–Mauduit–Rivat, Théorème A, formula (14)** of
B. Martin, C. Mauduit, J. Rivat, *Nombres premiers avec contraintes digitales multiples*,
Bull. Soc. Math. France 147 (2019), 259–287, §3, p. 266 (text checked against the journal PDF).
There it is stated as a reformulation of Théorèmes 1 and 2 of [MMR14] = B. Martin, C. Mauduit,
J. Rivat, *Théorème des nombres premiers pour les fonctions digitales*, Acta Arith. 165 (2014),
11–45 (the MMR14 text itself was not available to us).

Source: "Il existe `c₀ = c₀(q) > 0` tel que l'on a uniformément pour tous `x ⩾ 2`, `β ∈ ℝ` et
`g = ∑_{0⩽k<q} α_k |·|_k` (avec `(α_0, …, α_{q-1}) ∈ ℝ^q`),
`∑_{n⩽x} Λ(n) e(g(n) + βn) ≪ (log x)^4 x^{1 - c₀ ‖(q-1)(α_1 - α_0)‖²}`."

Formal reading: for the base `q ≥ 2` there are `c₀ > 0` and `K` (depending on `q` only) such that
for all real `x ≥ 2`, all real `β` and all coefficients `α` (only `α 0, …, α (q-1)` are used) the
bound holds. -/
def MMR19ThmA (q : ℕ) : Prop :=
  2 ≤ q → ∃ c₀ K : ℝ, 0 < c₀ ∧ ∀ x : ℝ, 2 ≤ x → ∀ β : ℝ, ∀ α : ℕ → ℝ,
    ‖∑ n ∈ Icc 1 ⌊x⌋₊,
        (Λ n : ℂ) * ee (∑ k ∈ range q, α k * digitCount q k n + β * n)‖ ≤
      K * Real.log x ^ 4 * x ^ (1 - c₀ * dnorm (((q : ℝ) - 1) * (α 1 - α 0)) ^ 2)

/-- **Mauduit–Rivat 2010, Théorème 1**: C. Mauduit, J. Rivat, *Sur un problème de Gelfond : la
somme des chiffres des nombres premiers*, Ann. of Math. 171 (2010), 1591–1646, §2, p. 1596 (text
checked against the journal PDF in `sources/ideas-run2/`): "Pour `q ⩾ 2` et `α` tels que
`(q-1)α ∈ ℝ ∖ ℤ`, il existe `σ_q(α) > 0` tel que `∑_{n⩽x} Λ(n) e(α s_q(n)) = O_{q,α}(x^{1-σ_q(α)})`."
This is qualitative (the exponent and the constant depend on `α`, and there is no rotation
`e(θn)`), so it does **not** imply either per-file P1; `MMR19ThmA` is the input that does. -/
def MR10Thm1 (q : ℕ) : Prop :=
  2 ≤ q → ∀ α : ℝ, (¬ ∃ m : ℤ, ((q : ℝ) - 1) * α = m) → ∃ σ K : ℝ, 0 < σ ∧ ∀ x : ℝ, 2 ≤ x →
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℂ) * ee (α * ((Nat.digits q n).sum : ℕ))‖ ≤ K * x ^ (1 - σ)

/-- Decreasing the exponent constant and increasing the leading constant keeps the bound. -/
theorem rhs_mono {K K' c c' d x : ℝ} (hx : 1 ≤ x) (hK : K ≤ K') (hK' : 0 ≤ K') (hc : c' ≤ c) :
    K * Real.log x ^ 4 * x ^ (1 - c * d ^ 2) ≤ K' * Real.log x ^ 4 * x ^ (1 - c' * d ^ 2) := by
  have hl : 0 ≤ Real.log x ^ 4 := pow_nonneg (Real.log_nonneg hx) 4
  have hp : x ^ (1 - c * d ^ 2) ≤ x ^ (1 - c' * d ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le hx (by nlinarith [sq_nonneg d])
  have h0 : 0 ≤ x ^ (1 - c * d ^ 2) := Real.rpow_nonneg (by linarith) _
  calc K * Real.log x ^ 4 * x ^ (1 - c * d ^ 2)
      ≤ K' * Real.log x ^ 4 * x ^ (1 - c * d ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ h0
        exact mul_le_mul_of_nonneg_right hK hl
    _ ≤ K' * Real.log x ^ 4 * x ^ (1 - c' * d ^ 2) := by
        apply mul_le_mul_of_nonneg_left hp
        exact mul_nonneg hK' hl

/-- `∑_{k<q} (γ k) |n|_k = γ s_q(n)`. -/
theorem sum_linear_count {q : ℕ} (hq : 2 ≤ q) (γ : ℝ) (n : ℕ) :
    ∑ k ∈ range q, γ * (k : ℕ) * (digitCount q k n : ℝ) = γ * ((Nat.digits q n).sum : ℕ) := by
  rw [digitSum_eq_sum_count hq, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast; ring

/-- The specialisation of `MMR19ThmA` to `g = γ s_q`, with the constants normalised to
`K ≥ 1` and `c ≤ cmax`. -/
theorem MMR19ThmA_sq {q : ℕ} (hq : 2 ≤ q) (h : MMR19ThmA q) {cmax : ℝ} (hcmax : 0 < cmax) :
    ∃ K c : ℝ, 1 ≤ K ∧ 0 < c ∧ c ≤ cmax ∧ ∀ γ θ : ℝ, ∀ x : ℕ, 2 ≤ x →
      ‖∑ u ∈ Icc 1 x, (Λ u : ℂ) * ee (γ * ((Nat.digits q u).sum : ℕ) + θ * u)‖ ≤
        K * Real.log x ^ 4 * (x : ℝ) ^ (1 - c * dnorm (((q : ℝ) - 1) * γ) ^ 2) := by
  obtain ⟨c₀, K, hc₀, hb⟩ := h hq
  refine ⟨max K 1, min c₀ cmax, le_max_right _ _, lt_min hc₀ hcmax, min_le_right _ _, ?_⟩
  intro γ θ x hx
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have := hb x hx' θ (fun k => γ * k)
  rw [Nat.floor_natCast] at this
  have e1 : ∀ u : ℕ, ∑ k ∈ range q, (fun k : ℕ => γ * (k : ℝ)) k * (digitCount q k u : ℝ)
      + θ * u = γ * ((Nat.digits q u).sum : ℕ) + θ * u := fun u => by
    rw [← sum_linear_count hq γ u]
  simp only [e1] at this
  have e2 : (fun k : ℕ => γ * (k : ℝ)) 1 - (fun k : ℕ => γ * (k : ℝ)) 0 = γ := by simp
  rw [e2] at this
  refine this.trans (rhs_mono (by linarith) (le_max_left _ _) (by positivity) (min_le_left _ _))

/-- **`MMR19ThmA` implies D1's P1** (`DigitSums.D1Main.P1 g`) for every base `g ≥ 2`. -/
theorem D1_P1_of_MMR19 {g : ℕ} (hg : 2 ≤ g) (h : MMR19ThmA g) : D1Main.P1 g := by
  obtain ⟨K, c, hK, hc, hc1, hb⟩ := MMR19ThmA_sq hg h one_pos
  exact ⟨K, c, hK, hc, hc1, fun γ θ x hx => hb γ θ x hx⟩

/-- **`MMR19ThmA` (base 2) implies Paper III's P1** (`DigitSums.P1`, with `0 < c₁ < 1 ≤ K₁`). -/
theorem P1_of_MMR19 (h : MMR19ThmA 2) : DigitSums.P1 := by
  obtain ⟨K, c, hK, hc, hc1, hb⟩ := MMR19ThmA_sq le_rfl h (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨c, K, hc, by linarith, hK, fun γ ϑ x hx => ?_⟩
  have := hb γ ϑ x hx
  have e : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [e, one_mul] at this
  exact this

/-! ## Vinogradov's estimate for exponential sums over primes (Vaughan's identity form) -/

/-- **Vinogradov's estimate**, in the form of H. Davenport, *Multiplicative Number Theory*,
3rd ed., Springer GTM 74 (2000), Chapter 25 ("An Exponential Sum Formed with Primes"), main
theorem of the chapter (proved there with Vaughan's identity); page and display number not
re-checked against the book for this module:

"If `|α - a/q| ≤ q^{-2}`, `(a, q) = 1`, then
`S(α) = ∑_{n ≤ N} Λ(n) e(αn) ≪ (N q^{-1/2} + N^{4/5} + N^{1/2} q^{1/2}) (log N)^4`",
with an absolute implied constant. Formal reading: there is an absolute `C` such that for all real
`α`, integers `a`, `q ≥ 1` with `(a, q) = 1` and `|α - a/q| ≤ 1/q²`, and all real `N ≥ 2`, the
bound holds. (Iwaniec–Kowalski, Theorem 13.6, is a closely related form; we did not check its
exponent of `log` for this module.) -/
def VinogradovDavenport : Prop :=
  ∃ C : ℝ, ∀ α : ℝ, ∀ a : ℤ, ∀ q : ℕ, 1 ≤ q → IsCoprime a (q : ℤ) →
    |α - a / q| ≤ 1 / (q : ℝ) ^ 2 → ∀ N : ℝ, 2 ≤ N →
      ‖∑ n ∈ Icc 1 ⌊N⌋₊, (Λ n : ℂ) * ee (α * n)‖ ≤
        C * Real.log N ^ 4 * (N / Real.sqrt q + N ^ (4 / 5 : ℝ) + Real.sqrt N * Real.sqrt q)

/-- The shape `(log x)^4 (x q^{-1/2} + x^{4/5} + x^{1/2} q^{1/2})` is non-negative for `x ≥ 1`. -/
theorem vino_shape_nonneg {x : ℝ} (hx : 1 ≤ x) (q : ℕ) :
    0 ≤ Real.log x ^ 4 * (x / Real.sqrt q + x ^ (4 / 5 : ℝ) + Real.sqrt x * Real.sqrt q) := by
  have h0 : (0 : ℝ) ≤ x := by linarith
  apply mul_nonneg (pow_nonneg (Real.log_nonneg hx) 4)
  have := Real.rpow_nonneg h0 (4 / 5 : ℝ)
  have := div_nonneg h0 (Real.sqrt_nonneg (q : ℝ))
  have := mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg (q : ℝ))
  linarith

/-- The normalised form: the constant may be taken `≥ lo` for any `lo`. -/
theorem Vinogradov_normalised (h : VinogradovDavenport) (lo : ℝ) :
    ∃ C : ℝ, lo ≤ C ∧ ∀ α : ℝ, ∀ a : ℤ, ∀ q : ℕ, 1 ≤ q → IsCoprime a (q : ℤ) →
      |α - a / q| ≤ 1 / (q : ℝ) ^ 2 → ∀ x : ℕ, 2 ≤ x →
        ‖∑ n ∈ Icc 1 x, (Λ n : ℂ) * ee (α * n)‖ ≤
          C * Real.log x ^ 4 * (x / Real.sqrt q + (x : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt x * Real.sqrt q) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C lo, le_max_right _ _, fun α a q hq hco happ x hx => ?_⟩
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have := hC α a q hq hco happ x hx'
  rw [Nat.floor_natCast] at this
  refine this.trans ?_
  have hs := vino_shape_nonneg (x := (x : ℝ)) (by linarith) q
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hs

/-- **Vinogradov (Davenport Ch. 25) implies D1's P2** (`DigitSums.D1Main.P2`). -/
theorem D1_P2_of_Vinogradov (h : VinogradovDavenport) : D1Main.P2 := by
  obtain ⟨C, hC0, hC⟩ := Vinogradov_normalised h 0
  exact ⟨C, hC0, fun θ a q hq hco happ x hx => hC θ a q hq hco happ x hx⟩

/-- **Vinogradov (Davenport Ch. 25) implies Paper III's P2** (`DigitSums.P2`, rational
frequencies `a/q` with `(a, q) = 1`, constant `C₂ ≥ 1`). -/
theorem P2_of_Vinogradov (h : VinogradovDavenport) : DigitSums.P2 := by
  obtain ⟨C, hC1, hC⟩ := Vinogradov_normalised h 1
  refine ⟨C, hC1, fun a q x hco hq hx => ?_⟩
  have hco' : IsCoprime ((a : ℕ) : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 hco
  have := hC ((a : ℝ) / q) (a : ℤ) q hq hco' (by
    have : (((a : ℤ) : ℝ)) = (a : ℝ) := by push_cast; rfl
    rw [this, sub_self, abs_zero]; positivity) x hx
  have e : ∀ u : ℕ, (a : ℝ) / q * u = (a : ℝ) * u / q := fun u => by ring
  simp only [e] at this
  exact this

/-! ## Chebyshev's bound `ψ(x) ≤ 1.04 x` -/

open Chebyshev in
/-- **Rosser–Schoenfeld, Theorem 12**: J. B. Rosser, L. Schoenfeld, *Approximate formulas for some
functions of prime numbers*, Illinois J. Math. 6 (1962), 64–94: "`ψ(x) < 1.03883 x` for `x > 0`"
(statement from memory of the source; the page was not re-checked for this module). `ψ` is
Mathlib's `Chebyshev.psi x = ∑_{0 < n ≤ ⌊x⌋} Λ(n)`. -/
def RosserSchoenfeldThm12 : Prop := ∀ x : ℝ, 0 < x → ψ x < 1.03883 * x

open Chebyshev in
/-- **Rosser–Schoenfeld Theorem 12 implies D1's P5** (`DigitSums.D1Main.P5`:
`∑_{u ≤ x} Λ(u) ≤ 1.04 x` for natural `x`). -/
theorem D1_P5_of_RS (h : RosserSchoenfeldThm12) : D1Main.P5 := by
  intro x
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have hpsi : ψ (x : ℝ) = ∑ u ∈ Icc 1 x, Λ u := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    rfl
  have := h x (by exact_mod_cast hx)
  rw [hpsi] at this
  have : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  linarith

open Chebyshev Filter in
/-- **Proved from Mathlib (no hypothesis):** `ψ(x) ≤ 1.04 x` for all sufficiently large real `x`,
from the prime number theorem `Chebyshev.tendsto_psi_div_atTop`. The threshold is not explicit,
so this does not give D1's P5 for every `x`; P5 for every `x` stays the hypothesis
`RosserSchoenfeldThm12` (or `D1Main.P5`). -/
theorem psi_le_104_eventually : ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ψ x ≤ 1.04 * x := by
  have h1 : ∀ᶠ x in atTop, ψ x / x < 1.04 :=
    (tendsto_order.1 tendsto_psi_div_atTop).2 1.04 (by norm_num)
  have h2 : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
  obtain ⟨X₀, hX⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨X₀, fun x hx => ?_⟩
  obtain ⟨hlt, hpos⟩ := hX x hx
  rw [div_lt_iff₀ hpos] at hlt
  linarith

/-- **Proved from Mathlib:** D1's P5 holds for all sufficiently large natural `x`. -/
theorem D1_P5_eventually : ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x → ∑ u ∈ Icc 1 x, Λ u ≤ 1.04 * x := by
  obtain ⟨X₀, hX⟩ := psi_le_104_eventually
  refine ⟨⌈X₀⌉₊, fun x hx => ?_⟩
  have := hX x (le_trans (Nat.le_ceil X₀) (by exact_mod_cast hx))
  rw [Chebyshev.psi, Nat.floor_natCast] at this
  exact this

/-! ## The prime number theorem in progressions, with the classical error term -/

/-- `ψ(x; q, a) = ∑_{n ≤ x, n ≡ a (q)} Λ(n)` for real `x`. -/
noncomputable def psiQA (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => n % q = a % q), Λ n

/-- "The modulus `q` has no exceptional zero (for the constant `c`)": no Dirichlet `L`-function
modulo `q` vanishes at a real point `β` with `1 - c / log q < β < 1`. (Davenport, Ch. 14, defines
the exceptional zero as a real zero `β₁ > 1 - c/log q` of `L(s, χ₁)` for at most one real `χ₁`;
asking it for every `χ` modulo `q` is a stronger condition on `q`, which only makes the theorem
`PNTAPDavenport` below weaker.) -/
def NoExcZero (c : ℝ) (q : ℕ) [NeZero q] : Prop :=
  ∀ χ : DirichletCharacter ℂ q, ∀ β : ℝ, 1 - c / Real.log q < β → β < 1 →
    DirichletCharacter.LFunction χ (β : ℂ) ≠ 0

/-- **The prime number theorem for arithmetic progressions with the de la Vallée Poussin error
term, for moduli without an exceptional zero**: H. Davenport, *Multiplicative Number Theory*,
3rd ed., Chapter 20 (formula for `ψ(x; q, a)` at the end of the chapter, derived from the explicit
formula of Ch. 19–20 and the zero-free region of Ch. 14): for `q ≤ exp(C (log x)^{1/2})`,
`ψ(x; q, a) = x/φ(q) - χ₁(a) x^{β₁} / (φ(q) β₁) + O(x exp(-c' (log x)^{1/2}))`, the middle term
present only if an exceptional zero `β₁` exists. Here only the case with no exceptional zero is
stated (the exceptional term is then absent). Display number not re-checked for this module.

Formal reading, for a zero-free-region constant `c > 0`: for every `C₀ > 0` there are `c' > 0`
and `K` with: for all real `x ≥ 2`, all `q ≥ 1` with `q ≤ exp(C₀ √(log x))` and no exceptional zero
for `c`, and all `a` prime to `q`, `|ψ(x; q, a) - x/φ(q)| ≤ K x exp(-c' √(log x))`. The source
gives this for some absolute `c > 0` (`PNTAPDavenport`). Note that `PNTAPDavenportC c` gets weaker
as `c` grows (the condition `NoExcZero c q` gets stronger), and that `NoExcZero c q` is false for
large `c` (trivial zeros at negative `β`), so the constant must be the source's small `c`. -/
def PNTAPDavenportC (c : ℝ) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ c' K : ℝ, 0 < c' ∧
    ∀ x : ℝ, 2 ≤ x → ∀ q : ℕ, ∀ _ : NeZero q, (q : ℝ) ≤ Real.exp (C₀ * Real.sqrt (Real.log x)) →
      NoExcZero c q → ∀ a : ℕ, Nat.Coprime a q →
        |psiQA x q a - x / (Nat.totient q : ℝ)| ≤ K * x * Real.exp (-(c' * Real.sqrt (Real.log x)))

/-- The source statement: `PNTAPDavenportC c` for some absolute `c > 0`. -/
def PNTAPDavenport : Prop := ∃ c : ℝ, 0 < c ∧ PNTAPDavenportC c

/-- **The paper's own claim** (Paper III, `sec:fr-inputs`, the argument for PNT2), for the
constant `c`: no modulus `2^k`, `k ≥ 1`, has an exceptional zero for `c`. The real characters
modulo `2^k` are induced from the conductors `1, 4, 8`, so for `c` small enough this reduces to the
absence of real zeros of four fixed `L`-functions near `1`; it is not a published theorem in this
form and is not formalized. It is stated so that the gap between `PNTAPDavenportC` and the
per-file `DigitSums.PNT2` is explicit. -/
def NoExcZeroPow2 (c : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → NoExcZero c (2 ^ k)

/-- **`PNTAPDavenportC c` and `NoExcZeroPow2 c` imply Paper III's PNT2** (`DigitSums.PNT2`). -/
theorem PNT2_of_PNTAP {c : ℝ} (h : PNTAPDavenportC c) (h2 : NoExcZeroPow2 c) :
    DigitSums.PNT2 := by
  obtain ⟨c', K, hc', hb⟩ := h 1 one_pos
  refine ⟨1, c', max K 0, one_pos, hc', le_max_right _ _, ?_⟩
  intro x hx k hk hk2 a ha
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hq : ((2 ^ k : ℕ) : ℝ) ≤ Real.exp (1 * Real.sqrt (Real.log x)) := by
    push_cast; exact hk2
  have hco : Nat.Coprime a (2 ^ k) :=
    Nat.Coprime.pow_right k (Nat.coprime_two_right.2 (Nat.odd_iff.2 ha))
  have := hb x hx' (2 ^ k) inferInstance hq (h2 k hk) a hco
  have ht : (Nat.totient (2 ^ k) : ℝ) = (2 : ℝ) ^ (k - 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
    push_cast; ring
  rw [ht] at this
  have hpsi : psiQA (x : ℝ) (2 ^ k) a = psiAP x (2 ^ k) a := by
    rw [psiQA, Nat.floor_natCast]; rfl
  rw [hpsi] at this
  refine this.trans ?_
  have : 0 ≤ (x : ℝ) * Real.exp (-(c' * Real.sqrt (Real.log x))) := by positivity
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) this

/-- **Siegel–Walfisz**: Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 22, the
theorem stated there: for any fixed `N > 0`, `ψ(x; q, a) = x/φ(q) + O(x exp(-C (log x)^{1/2}))`
uniformly for `q ≤ (log x)^N` and `(a, q) = 1`, with a positive absolute `C`, the implied
constant depending (ineffectively) on `N` only. Stated for completeness: it does **not** imply
`DigitSums.PNT2`, which needs the much larger range `2^k ≤ exp(c₃ √(log x))`; that range is
what `PNTAPDavenport` plus the absence of exceptional zeros for `2^k` provides. -/
def SiegelWalfisz : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 0 < N → ∃ K : ℝ,
    ∀ x : ℝ, 2 ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ N → ∀ a : ℕ, Nat.Coprime a q →
      |psiQA x q a - x / (Nat.totient q : ℝ)| ≤ K * x * Real.exp (-(C * Real.sqrt (Real.log x)))

/-- **Bombieri–Vinogradov**: E. Bombieri, *On the large sieve*, Mathematika 12 (1965), 201–225,
Theorem 17; in the form of Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 28:
for every `A > 0` there is `B = B(A)` such that, with `Q = x^{1/2} (log x)^{-B}`,
`∑_{q ≤ Q} max_{y ≤ x} max_{(a,q)=1} |ψ(y; q, a) - y/φ(q)| ≪_A x (log x)^{-A}`.
No per-file `Prop` of the project is this statement (it is used inside papers' proofs that are
not formalized); stated for completeness. The maxima over `y ≤ x` and over `a` are written as
a bound for one arbitrary choice `y q`, `a q` per modulus. -/
def BombieriVinogradov : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ y : ℕ → ℝ, ∀ a : ℕ → ℕ,
    (∀ q, 1 ≤ y q ∧ y q ≤ x) → (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊,
          |psiQA (y q) q (a q) - y q / (Nat.totient q : ℝ)| ≤ K * x / Real.log x ^ A

/-! ## Bounded gaps: the Polymath8b theorem -/

/-- An admissible tuple of integers ([Pol14, §3, before Claim 3.1]): for every prime `p` the
tuple avoids at least one residue class modulo `p`. -/
def AdmissibleZ (H : List ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ a : ℤ, ∀ h ∈ H, ¬ h ≡ a [ZMOD p]

open Classical in
/-- The number of primes among `n + h₁, …, n + h_k`. -/
noncomputable def primesIn (H : List ℤ) (n : ℤ) : ℕ :=
  (H.filter (fun h => decide (0 < n + h ∧ (n + h).toNat.Prime))).length

/-- **`DHL[k, j]`**, D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals
containing many primes*, Res. Math. Sci. 1 (2014), Art. 12 (arXiv:1407.4897), Claim 3.1 (text
checked against the arXiv PDF): "For any admissible `k`-tuple `H = (h₁, …, h_k)` there exist
infinitely many translates `n + H = (n + h₁, …, n + h_k)` of `H` which contain at least `j`
primes." An admissible `k`-tuple is a tuple of `k` increasing integers `h₁ < … < h_k` avoiding a
residue class modulo every prime. -/
def DHL (k j : ℕ) : Prop :=
  ∀ H : List ℤ, H.length = k → H.Pairwise (· < ·) → AdmissibleZ H →
    Set.Infinite {n : ℤ | j ≤ primesIn H n}

/-- **Polymath8b, Theorem 3.2 (i)** (arXiv:1407.4897, §3, "Unconditionally, we have the following
claims: (i) `DHL[50, 2]`"). It does **not** imply D7's `DigitSums.D7Tuples.PolymathDHL 50 M`:
that hypothesis restricts `n ∈ [x, 2x]` to a residue class `b` modulo `W' = lcm(2^M, W)`, uniformly
in `b`; D7 proves it (Theorem `claim:polymath`) by re-running the Polymath argument with `W'` in
place of `W` (through [Pol14, Lemma 3.4, Theorem 3.6, …], not through the statement of
Theorem 3.2). So `PolymathDHL` is the paper's own derived claim, not a published statement. -/
def Polymath8bThm32i : Prop := DHL 50 2

/-- **Polymath8b, Theorem 3.2 (xii)**: assuming `GEH[ϑ]` for all `0 < ϑ < 1`, `DHL[3, 2]`. The
hypothesis `GEH` ([Pol14, Claim 2.6]) is not formalized here; the conclusion is stated. -/
def Polymath8bThm32xii_conclusion : Prop := DHL 3 2

/-! ## The Goldbach function in mean square (D4's P6) -/

/-- `r₂'(m) = ∑_{p₁ + p₂ = m} log p₁ log p₂` (primes only). -/
noncomputable def r2prime (m : ℕ) : ℝ :=
  ∑ u ∈ (Ioo 0 m).filter (fun u => u.Prime ∧ (m - u).Prime), Real.log u * Real.log (m - u : ℕ)

/-- The twin-prime constant `Π₂ = ∏_{p > 2} (1 - (p-1)^{-2})`, as Mathlib's unconditional `tprod`
(which is the infinite product, the product being absolutely convergent). -/
noncomputable def twinConst : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p : ℝ) - 1) ^ 2)

/-- The singular series `𝔖_G(m) = 2 Π₂ ∏_{p | m, p > 2} (p-1)/(p-2)`. -/
noncomputable def singG (m : ℕ) : ℝ :=
  2 * twinConst * ∏ p ∈ m.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- **The Goldbach function in mean square**, as quoted in D4 §2 (P6) from A. Zaccagnini,
*Additive problems with prime variables* (lecture notes, Parma, 2012), Theorem 4.1, and
R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed. (1997), §3.2 (neither source was available
to us; the form is the one D4 quotes, with the source's prime weights `log p₁ log p₂`):
for every `A > 0`, `∑_{m ≤ X, m even} (r₂'(m) - m 𝔖_G(m))² ≪_A X³ (log X)^{-A}`. -/
def GoldbachMeanSquare : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K : ℝ, ∀ X : ℕ, 2 ≤ X →
    ∑ m ∈ (Icc 1 X).filter Even, (r2prime m - m * singG m) ^ 2 ≤
      K * (X : ℝ) ^ 3 / Real.log X ^ A

/-- The intermediate form D4 actually uses: the mean square with the weights `Λ(u₁)Λ(u₂)`
(`DigitSums.rG2`) and an arbitrary comparison function `S`. D4 obtains it from
`GoldbachMeanSquare` by the remark that the two weighted counts differ by at most
`4 √m (ln m)²` (prime powers), which is not formalized here. -/
def GoldbachMeanSquareLam (S : ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K : ℝ, ∀ X : ℕ, 2 ≤ X →
    ∑ m ∈ (Icc 1 X).filter Even, (rG2 m - m * S m) ^ 2 ≤ K * (X : ℝ) ^ 3 / Real.log X ^ A

/-- **The mean square bound with a singular series `S ≥ 9/8` implies D4's `P6exc`**
(`DigitSums.D4Families.P6exc`): the Markov (Chebyshev) step of D4 §2. If `r₂(m) < m` for an even
`m ∈ (X/2, X]` then `m S(m) - r₂(m) > m/8 > X/16`, so there are at most
`256 K X / (log X)^A` such `m`. The lower bound `𝔖_G(m) ≥ 9/8` (D4 says `≥ 1.32`) follows from
`Π₂ ≥ ∏_{n ≥ 2, n ≠ 3}(1 - n^{-2}) = 9/16`, which is not formalized here. -/
theorem P6exc_of_meanSquareLam (S : ℕ → ℝ) (hS : ∀ m, 9 / 8 ≤ S m)
    (h : GoldbachMeanSquareLam S) : D4Families.P6exc := by
  intro A hA
  obtain ⟨K, hK⟩ := h A hA
  refine ⟨256 * max K 0 / Real.log 2 ^ A, fun L hL => ?_⟩
  set X : ℕ := 2 ^ L with hXdef
  have hX2 : 2 ≤ X := by
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hL
    simpa [hXdef] using this
  have hXr : ((2 : ℝ) ^ L) = (X : ℝ) := by simp [hXdef]
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  set bad := (Ioc (2 ^ (L - 1)) (2 ^ L)).filter (fun m => Even m ∧ rG2 m < m) with hbad
  -- each bad `m` contributes at least `(X/16)²`
  have hsub : bad ⊆ (Icc 1 X).filter Even := by
    intro m hm
    simp only [hbad, Finset.mem_filter, Finset.mem_Ioc] at hm
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨lt_of_le_of_lt (Nat.zero_le _) hm.1.1, hm.1.2⟩, hm.2.1⟩
  have hhalf : ∀ m ∈ bad, (X : ℝ) / 2 ≤ m := by
    intro m hm
    simp only [hbad, Finset.mem_filter, Finset.mem_Ioc] at hm
    have h1 : 2 ^ (L - 1) < m := hm.1.1
    have h2 : X = 2 * 2 ^ (L - 1) := by
      rw [hXdef, ← pow_succ']; congr 1; omega
    have : (X : ℝ) = 2 * ((2 ^ (L - 1) : ℕ) : ℝ) := by rw [h2]; push_cast; ring
    have h1' : ((2 ^ (L - 1) : ℕ) : ℝ) ≤ m := by exact_mod_cast h1.le
    linarith
  have hlow : ∀ m ∈ bad, ((X : ℝ) / 16) ^ 2 ≤ (rG2 m - m * S m) ^ 2 := by
    intro m hm
    have hm' := hm
    simp only [hbad, Finset.mem_filter] at hm'
    have hr : rG2 m < m := hm'.2.2
    have hh := hhalf m hm
    have hSm := hS m
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : (X : ℝ) / 16 ≤ m * S m - rG2 m := by nlinarith
    have h0 : 0 ≤ (X : ℝ) / 16 := by positivity
    nlinarith
  have hsum : (bad.card : ℝ) * ((X : ℝ) / 16) ^ 2 ≤ K * (X : ℝ) ^ 3 / Real.log X ^ A := by
    calc (bad.card : ℝ) * ((X : ℝ) / 16) ^ 2 = ∑ m ∈ bad, ((X : ℝ) / 16) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ bad, (rG2 m - m * S m) ^ 2 := Finset.sum_le_sum hlow
      _ ≤ ∑ m ∈ (Icc 1 X).filter Even, (rG2 m - m * S m) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ K * (X : ℝ) ^ 3 / Real.log X ^ A := hK X hX2
  have hlog : Real.log X = L * Real.log 2 := by
    rw [← hXr, Real.log_pow]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hlogA : Real.log X ^ A = (L : ℝ) ^ A * Real.log 2 ^ A := by
    rw [hlog, Real.mul_rpow hLpos.le hlog2.le]
  have hLA : 0 < (L : ℝ) ^ A := Real.rpow_pos_of_pos hLpos A
  have h2A : 0 < Real.log 2 ^ A := Real.rpow_pos_of_pos hlog2 A
  rw [hlogA] at hsum
  -- divide by `(X/16)²`
  have hXsq : 0 < ((X : ℝ) / 16) ^ 2 := by positivity
  have key : (bad.card : ℝ) ≤ 256 * K * X / ((L : ℝ) ^ A * Real.log 2 ^ A) := by
    rw [le_div_iff₀ (mul_pos hLA h2A)]
    have : (bad.card : ℝ) * ((L : ℝ) ^ A * Real.log 2 ^ A) * ((X : ℝ) / 16) ^ 2 ≤
        256 * K * X * ((X : ℝ) / 16) ^ 2 := by
      have e : 256 * K * X * ((X : ℝ) / 16) ^ 2 = K * (X : ℝ) ^ 3 := by ring
      rw [e]
      have := (le_div_iff₀ (mul_pos hLA h2A)).1 hsum
      nlinarith [this]
    exact le_of_mul_le_mul_right this hXsq
  rw [← hXr] at key
  have e : 256 * max K 0 / Real.log 2 ^ A * 2 ^ L / (L : ℝ) ^ A =
      256 * max K 0 * 2 ^ L / ((L : ℝ) ^ A * Real.log 2 ^ A) := by
    field_simp
  rw [e]
  refine key.trans (div_le_div_of_nonneg_right ?_ (mul_pos hLA h2A).le)
  have hXp : (0 : ℝ) < 2 ^ L := by positivity
  have hK0 : K ≤ max K 0 := le_max_left _ _
  nlinarith

/-! ## Mauduit–Rivat 2015 (carry and Fourier properties) and Hypothesis U -/

/-- **Mauduit–Rivat 2015, Theorem 1** for `q = 2`: C. Mauduit, J. Rivat, *Prime numbers along
Rudin–Shapiro sequences*, J. Eur. Math. Soc. 17 (2015), 2595–2642, Theorem 1, (8), p. 2598 (as
read in `papers/paper-III-every-n/MR15_uniformity_audit.md`; the PDF is not in the repository).
For `f : ℕ → 𝕌` with the carry property (Definition 1) and the Fourier property `f ∈ 𝓕_{γ,c}`
(Definition 2, here `c = 10`) with `γ` non-decreasing and `γ(λ) → ∞`, uniformly in `ϑ ∈ ℝ`,
`|∑_{n ≤ x} Λ(n) f(n) e(ϑn)| ≤ c₁(q) (log x)^{c₂(q)} x q^{-γ(2⌊log x / (80 log q)⌋)/20}`.

Stated here in its weakest reading: the constants `c₁`, `c₂` may depend on `f` (through its carry
constant and `γ`). With this reading it does **not** imply the per-file `DigitSums.HypU` or
`DigitSums.ThmUstar`: those need one constant for the whole class (carry constant `3`, `γ`
affine in `𝒢`) and the exponent `c₂(2) = 4`; that uniformity is the content of the note [MU26]
(M. Miller, *A uniform form of the Mauduit–Rivat theorem*, November 2026, Theorem U*), which is
the project's own unpublished claim. -/
def MR15Thm1 : Prop :=
  ∀ γ : ℝ → ℝ, Monotone γ → Filter.Tendsto γ Filter.atTop Filter.atTop →
    ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ = 1) → (∃ C : ℝ, CarryConst C f) → InF γ 10 f →
      ∃ c₁ c₂ : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ ϑ : ℝ,
        ‖primeSum f x ϑ‖ ≤ c₁ * Real.log x ^ c₂ * x * decay γ x

end PublishedInputs
end DigitSums

#print axioms DigitSums.PublishedInputs.digitSum_eq_sum_count
#print axioms DigitSums.PublishedInputs.MMR19ThmA_sq
#print axioms DigitSums.PublishedInputs.D1_P1_of_MMR19
#print axioms DigitSums.PublishedInputs.P1_of_MMR19
#print axioms DigitSums.PublishedInputs.Vinogradov_normalised
#print axioms DigitSums.PublishedInputs.D1_P2_of_Vinogradov
#print axioms DigitSums.PublishedInputs.P2_of_Vinogradov
#print axioms DigitSums.PublishedInputs.D1_P5_of_RS
#print axioms DigitSums.PublishedInputs.psi_le_104_eventually
#print axioms DigitSums.PublishedInputs.D1_P5_eventually
#print axioms DigitSums.PublishedInputs.PNT2_of_PNTAP
#print axioms DigitSums.PublishedInputs.P6exc_of_meanSquareLam
