import Mathlib

/-!
# Frozen Specification File: Paper 1, Theorem 1.1(b7), Corollary `cor:small-base-smooth-middle`,
and Corollary `cor:large-base-full`

Frozen Lean 4 statements transcribed verbatim from `Paper1-v3.6.tex` (17 Dec 2026):
1. `Spec_cor_small_base_smooth_middle_a_middle` (`cor:small-base-smooth-middle`(a), middle-block `F_J`)
2. `Spec_cor_small_base_smooth_middle_a_thue_morse` (`cor:small-base-smooth-middle`(a), `F_{M,r_0}`)
3. `Spec_cor_small_base_smooth_middle_b` (`cor:small-base-smooth-middle`(b), smooth-moduli polynomial cells)
4. `Spec_cor_small_base_smooth_middle_c` (`cor:small-base-smooth-middle`(c), smooth-moduli digit-sum twists)
5. `Spec_thm_smooth_moduli_level` (`thm:smooth-moduli-level`, Theorem 1.1(b7))
6. `Spec_cor_large_base_full_a` (`cor:large-base-full`(a), large-base full sum of digits)
7. `Spec_cor_large_base_full_b` (`cor:large-base-full`(b), large-base full mod-`r` digit functions)

Zero `sorry`, zero `axiom`, zero `native_decide`.
-/

namespace SpecB7LargeBase

open Real Complex Finset
open scoped Classical

set_option linter.unusedVariables false

/-- Standard additive character `e(t) = exp(2πit)`. -/
noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

/-- Base-`b` sum of digits `s_b(n)`. -/
def digitSum (b n : ℕ) : ℕ :=
  (Nat.digits b n).sum

/-- Base-`b` digit at position `j`: `ε_j(n) = (n / b^j) % b`. -/
def digitAt (b j n : ℕ) : ℕ :=
  (n / b ^ j) % b

/-- `isSmooth P q` holds when every prime factor of `q` is at most `P` (`P^+(q) ≤ P`). -/
def isSmooth (P : ℝ) (q : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) ≤ P

/-- Radical `rad(n)` of a positive integer (product of distinct prime factors). -/
def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- Normalized geometric-sum kernel `Φ_q(t) = q⁻¹ ∑_{z < q} e(z t)`. -/
noncomputable def Phi (q : ℕ) (t : ℝ) : ℂ :=
  ((q : ℂ)⁻¹) * ∑ z ∈ Finset.range q, e ((z : ℝ) * t)

/-- Modulus kernel `φ_q(t) = ‖Φ_q(t)‖` (equals `|sin(π q t)| / (q |sin(π t)|)` for `t ∉ ℤ`). -/
noncomputable def phi (q : ℕ) (t : ℝ) : ℝ :=
  ‖Phi q t‖

/-- Single-digit `L^p` kernel sum `∑_{d < b} φ_b((t + d) / b)^p`. -/
noncomputable def MpSum (b : ℕ) (p t : ℝ) : ℝ :=
  ∑ d ∈ Finset.range b, (phi b ((t + (d : ℝ)) / (b : ℝ))) ^ p

/-- `M_p(b) = sup_{t ∈ [0, 1)} ∑_{d < b} φ_b((t + d)/b)^p`. -/
noncomputable def Mp (b : ℕ) (p : ℝ) : ℝ :=
  sSup (Set.image (MpSum b p) (Set.Ico (0 : ℝ) 1))

/-- Single-digit entropy sum `∑_{d < b} φ_b((t + d)/b)^2 * log(1 / φ_b((t + d)/b))`. -/
noncomputable def CstarSum (b : ℕ) (t : ℝ) : ℝ :=
  ∑ d ∈ Finset.range b,
    let u := phi b ((t + (d : ℝ)) / (b : ℝ))
    u ^ 2 * (-Real.log u)

/-- `C*(b) = sup_{t ∈ [0, 1)} ∑_{d < b} φ_b((t + d)/b)^2 log(1 / φ_b((t + d)/b))`. -/
noncomputable def Cstar (b : ℕ) : ℝ :=
  sSup (Set.image (CstarSum b) (Set.Ico (0 : ℝ) 1))

/-- `c_min(b) := min_{p | b} (v_p(b) log p) / log b` (for `b ≥ 2`). -/
noncomputable def cMin (b : ℕ) : ℝ :=
  sInf (Set.image (fun p : ℕ => ((b.factorization p : ℝ) * Real.log (p : ℝ)) / Real.log (b : ℝ))
    {p : ℕ | p.Prime ∧ p ∣ b})

/-- Arithmetic weight tag `f ∈ {Λ, μ, λ}`. -/
inductive ArithWeight
  | vonMangoldt
  | mobius
  | liouville
  deriving DecidableEq

/-- Arithmetic progression discrepancy `Δ_{f,F}([1, y]; q, a)`:
`∑_{1 ≤ m ≤ y, m ≡ a (mod q)} f(m) F(m) - (1 / φ(q)) ∑_{1 ≤ m ≤ y, (m, q) = 1} f(m) F(m)`. -/
noncomputable def deltaAP (f : ℕ → ℝ) (F : ℕ → ℂ) (y q a : ℕ) : ℂ :=
  (∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q), (f m : ℂ) * F m) -
  (((Nat.totient q : ℂ)⁻¹) *
    ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q), (f m : ℂ) * F m)

/-- Uncentered AP sum `∑_{1 ≤ m ≤ y, m ≡ a (mod q)} f(m) F(m)`. -/
noncomputable def sumAP (f : ℕ → ℝ) (F : ℕ → ℂ) (y q a : ℕ) : ℂ :=
  ∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q), (f m : ℂ) * F m

/-- Per-modulus maximum `max_{1 ≤ y ≤ N} max_{a < q, (a, q) = 1} ‖term(y, q, a)‖`
(using `Finset.fold max 0`, which is nonnegative and equals the exact maximum). -/
noncomputable def maxAPMod (N q : ℕ) (term : ℕ → ℕ → ℕ → ℂ) : ℝ :=
  (Finset.Icc 1 N).fold max (0 : ℝ) fun y =>
    ((Finset.range q).filter (fun a => Nat.Coprime a q)).fold max (0 : ℝ) fun a =>
      ‖term y q a‖

/-- Middle-block digit function `F_J(n) = Ψ(ε_{j₁}(n), ..., ε_{j₂-1}(n))` on `[0, b^L)`. -/
def middleBlockFn (b j1 j2 : ℕ) (Ψ : ℕ → ℂ) (n : ℕ) : ℂ :=
  Ψ ((n / b ^ j1) % b ^ (j2 - j1))

/-- Empirical expectation `E[F_J] = b^{-(j₂-j₁)} ∑_{x < b^{j₂-j₁}} Ψ(x)`. -/
noncomputable def middleBlockMean (b j1 j2 : ℕ) (Ψ : ℕ → ℂ) : ℂ :=
  (((b ^ (j2 - j1) : ℕ) : ℂ)⁻¹) * ∑ x ∈ Finset.range (b ^ (j2 - j1)), Ψ x

/-- Shifted block-base Thue–Morse weight `F_{M, r₀}(n) = (-1)^{s_{2^M}(⌊n / 2^{r₀}⌋)}`. -/
noncomputable def shiftedBlockTM (M r0 : ℕ) (n : ℕ) : ℂ :=
  ((-1 : ℂ)) ^ (digitSum (2 ^ M) (n / 2 ^ r0))

/-- A `1`-bounded polynomial digit cell `F = 1_S · e(Q(ε) / r)` of degree `≤ d`
in base `b` and modulus `r` on `[0, b^L)` (abstractly packaged by its parameters and boundedness). -/
structure PolyDigitCell (b r d L : ℕ) where
  val : ℕ → ℂ
  bounded : ∀ n < b ^ L, ‖val n‖ ≤ 1

/-- A `1`-bounded full mod-`r` digit function `F(n) = Ψ(ε_0(n) mod r, ..., ε_{L-1}(n) mod r)`
on `[0, b^L)`. -/
def isModRDigitFn (b r L : ℕ) (F : ℕ → ℂ) : Prop :=
  (∀ n < b ^ L, ‖F n‖ ≤ 1) ∧
  ∀ m n : ℕ, m < b ^ L → n < b ^ L →
    (∀ j < L, digitAt b j m % r = digitAt b j n % r) → F m = F n

/-- Explicit threshold `b_0^{sd}(θ, ε) = ⌈exp(3 / (2 δ₀))⌉ + 1` from `cor:large-base-full`(a). -/
noncomputable def b0SD (δ₀ : ℝ) : ℕ :=
  Nat.ceil (Real.exp (3 / (2 * δ₀))) + 1

/-- Explicit threshold `b_0(r, θ, ε)` from `cor:large-base-full`(b). -/
noncomputable def b0Full (r : ℕ) (δ_star : ℝ) : ℕ :=
  max (Nat.ceil (Real.exp 600))
    (max (r ^ (Nat.ceil (2 / δ_star) + 80))
      (Nat.ceil (Real.exp ((8 / δ_star) * Real.log (8 / δ_star))))) + 1

/-! ### Frozen Target Specifications (Paper 1 v3.6) -/

/-- **Spec 1**: Paper 1, Corollary `cor:small-base-smooth-middle`(a), first statement
(Arbitrary middle-block digit functions over all moduli `q ≤ N^θ`). -/
def Spec_cor_small_base_smooth_middle_a_middle
    (weightVal : ArithWeight → ℕ → ℝ)
    (b : ℕ) (hb : 2 ≤ b)
    (f : ArithWeight)
    (ε θ σ₂ δ₀ ρ : ℝ)
    (hε : 0 < ε ∧ ε < 1 / 100)
    (hθ : 1 / 3 < θ ∧ θ < 4 / 9 - ε)
    (hσ₂ : 0 < σ₂ ∧ σ₂ < 1 / 2)
    (hδ₀ : 0 < δ₀)
    (hρ : 0 < ρ ∧ ρ < 2 * δ₀ ∧ σ₂ < cMin b * (1 - ρ) / (1 + cMin b)) : Prop :=
  ∃ (c : ℝ), 0 < c ∧ ∃ (C : ℝ), 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
    let a₂ := (1 + cMin b * ρ) / (1 + cMin b)
    let j₂ := Nat.floor (a₂ * (L : ℝ))
    let j₁ := j₂ - Nat.floor (ρ * (L : ℝ))
    ∀ Ψ : ℕ → ℂ, (∀ x < b ^ (j₂ - j₁), ‖Ψ x‖ ≤ 1) →
      let F_J := middleBlockFn b j₁ j₂ Ψ
      let μ_J := middleBlockMean b j₁ j₂ Ψ
      ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
        maxAPMod N q (sumAP (weightVal f) (fun n => F_J n - μ_J)) ≤
          C * (N : ℝ) ^ (1 - c)

/-- **Spec 2**: Paper 1, Corollary `cor:small-base-smooth-middle`(a), second statement
(Shifted block-base Thue–Morse weight `F_{M,r₀}` over all odd moduli `q ≤ N^θ`). -/
def Spec_cor_small_base_smooth_middle_a_thue_morse
    (weightVal : ArithWeight → ℕ → ℝ)
    (f : ArithWeight)
    (ε θ σ₂ δ₀ : ℝ)
    (hε : 0 < ε ∧ ε < 1 / 100)
    (hθ : 1 / 3 < θ ∧ θ < 4 / 9 - ε)
    (hσ₂ : 0 < σ₂ ∧ σ₂ < 1 / 2)
    (hδ₀ : 0 < δ₀)
    (M r₀ : ℕ) (hM : 1 ≤ M) (hr₀ : r₀ < M)
    (hCstar : Cstar (2 ^ M) / ((M : ℝ) * Real.log 2) < δ₀) : Prop :=
  ∃ (c : ℝ), 0 < c ∧ ∃ (C : ℝ), 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    ∑ q ∈ (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter (fun q => Odd q),
      maxAPMod N q (sumAP (weightVal f) (shiftedBlockTM M r₀)) ≤
        C * (N : ℝ) ^ (1 - c)

/-- **Spec 3**: Paper 1, Corollary `cor:small-base-smooth-middle`(b)
(Full polynomial digit cells over `N^{1 - 2θ - ε'}`-smooth moduli with modulus-dependent endpoints). -/
def Spec_cor_small_base_smooth_middle_b
    (weightVal : ArithWeight → ℕ → ℝ)
    (b r d : ℕ) (hb : 2 ≤ b) (hr : 2 ≤ r) (hd : 1 ≤ d)
    (f : ArithWeight)
    (ε θ ε' A₀ : ℝ)
    (hε : 0 < ε ∧ ε < 1 / 100)
    (hθ : 1 / 3 < θ ∧ θ < 1 / 2 - ε)
    (hε' : 0 < ε' ∧ ε' < (1 - 2 * θ) / 4)
    (hA₀ : 0 < A₀) : Prop :=
  let W := rad (b * r)
  ∃ (C : ℝ), 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
    ∀ cell : PolyDigitCell b r d L,
      ∑ q ∈ (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter
          (fun q => Nat.Coprime q W ∧ isSmooth ((N : ℝ) ^ (1 - 2 * θ - ε')) q),
        maxAPMod N q (deltaAP (weightVal f) cell.val) ≤
          C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀)

/-- **Spec 4**: Paper 1, Corollary `cor:small-base-smooth-middle`(c)
(`1/2 - ε` uncentered power saving for digit-sum twists `e(α s_b(n))` on `N^{1 - 2θ - ε'}`-smooth moduli). -/
def Spec_cor_small_base_smooth_middle_c
    (weightVal : ArithWeight → ℕ → ℝ)
    (b : ℕ) (hb : 2 ≤ b)
    (f : ArithWeight)
    (ε θ ε' α : ℝ)
    (hε : 0 < ε ∧ ε < 1 / 100)
    (hθ : 1 / 3 < θ ∧ θ < 1 / 2 - ε)
    (hε' : 0 < ε' ∧ ε' < (1 - 2 * θ) / 4)
    (hα : ∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n) : Prop :=
  ∃ (c : ℝ), 0 < c ∧ ∃ (C : ℝ), 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    ∑ q ∈ (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter
        (fun q => Nat.Coprime q b ∧ isSmooth ((N : ℝ) ^ (1 - 2 * θ - ε')) q),
      maxAPMod N q (sumAP (weightVal f) (fun n => e (α * (digitSum b n : ℝ)))) ≤
        C * (N : ℝ) ^ (1 - c)

/-- **Spec 5**: Paper 1, Theorem 1.1(b7) (`thm:smooth-moduli-level`)
Combining full polynomial cells (log-power saving) and uncentered digit-sum twists (power saving)
over `N^{1 - 2θ - ε'}`-smooth moduli `q ≤ N^θ`. -/
def Spec_thm_smooth_moduli_level
    (weightVal : ArithWeight → ℕ → ℝ)
    (b r d : ℕ) (hb : 2 ≤ b) (hr : 2 ≤ r) (hd : 1 ≤ d)
    (f : ArithWeight)
    (ε θ ε' A₀ α : ℝ)
    (hε : 0 < ε ∧ ε < 1 / 100)
    (hθ : 1 / 3 < θ ∧ θ < 1 / 2 - ε)
    (hε' : 0 < ε' ∧ ε' < (1 - 2 * θ) / 4)
    (hA₀ : 0 < A₀)
    (hα : ∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n) : Prop :=
  Spec_cor_small_base_smooth_middle_b weightVal b r d hb hr hd f ε θ ε' A₀ hε hθ hε' hA₀ ∧
  Spec_cor_small_base_smooth_middle_c weightVal b hb f ε θ ε' α hε hθ hε' hα

/-- **Spec 6**: Paper 1, Corollary `cor:large-base-full`(a)
(Full sum of digits `e(α s_b(n))` in large bases `b > exp(C*(b) / δ₀)`, in particular `b ≥ b_0^{sd}(θ, ε)`). -/
def Spec_cor_large_base_full_a
    (weightVal : ArithWeight → ℕ → ℝ)
    (f : ArithWeight)
    (θ ε δ₀ α : ℝ)
    (hθ : 1 / 3 < θ ∧ θ < 4 / 9)
    (hε : 0 < ε ∧ ε < min (4 / 9 - θ) (1 / 10))
    (hδ₀ : 0 < δ₀)
    (b : ℕ) (hb : 2 ≤ b)
    (hbig : Real.exp (Cstar b / δ₀) < (b : ℝ))
    (hα : ∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n) : Prop :=
  ∃ (c : ℝ), 0 < c ∧ ∃ (C : ℝ), 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
      maxAPMod N q (sumAP (weightVal f) (fun n => e (α * (digitSum b n : ℝ)))) ≤
        C * (N : ℝ) ^ (1 - c)

/-- **Spec 7**: Paper 1, Corollary `cor:large-base-full`(b)
(Full mod-`r` digit functions in large bases `b > 2r` satisfying the two log conditions,
in particular `b ≥ b_0(r, θ, ε)`). -/
def Spec_cor_large_base_full_b
    (weightVal : ArithWeight → ℕ → ℝ)
    (f : ArithWeight)
    (r b : ℕ) (hr : 2 ≤ r) (hb : 2 * r < b)
    (θ ε δ_star A₀ : ℝ)
    (hθ : 1 / 3 < θ ∧ θ < 4 / 9)
    (hε : 0 < ε ∧ ε < min (4 / 9 - θ) (1 / 10))
    (hδ : 0 < δ_star ∧ δ_star ≤ 1 / 20)
    (hcond1 : 2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) < 1 / 20)
    (hcond2 : ((1 / 2) * Real.log (r : ℝ) + Real.log (Mp b 1)) / Real.log (b : ℝ) < (1 / 2) * δ_star)
    (hA₀ : 0 < A₀) : Prop :=
  let W := rad (b * r)
  ∃ (C : ℝ), 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
    ∀ F : ℕ → ℂ, isModRDigitFn b r L F →
      ∑ q ∈ (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter (fun q => Nat.Coprime q W),
        maxAPMod N q (deltaAP (weightVal f) F) ≤
          C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀)

end SpecB7LargeBase
