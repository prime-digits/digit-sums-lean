import Mathlib

/-!
# FROZEN 19 Dec 2026 (Duet E): Q11760 proposal with the R10786 repair

Source: `app-lean-1219/SpecB7LargeBase_FROZEN_PROPOSAL.lean` (duetE/mailbox 1ecaca10), with one change
ruled by the moderator on PR #56 (comment 7875719627, blind reading R10786): `isModRDigitFn` also
requires `F n = 0` for `n ≥ b^L` (as `PolyDigitCell.val` and `SpecB1B5.inPolyCell`), because the
proposal's Spec 7 is false at `n = b^L` for `f = liouville` without it. Specs 3 and 5 are not used
for any count. Nothing else changed.
-/


/-!
# Proposed Frozen Specification File: Paper 1, Theorem 1.1(b7),
Corollary `cor:small-base-smooth-middle`, and Corollary `cor:large-base-full`

Audit proposal from Task Q11760 (`P1-LEAN-SPEC-AUDIT-B7`) for Duet A to freeze in
`DigitSums/H1/SpecB7LargeBase.lean`.

## Exact Diff vs. Prior Frozen `SpecB7LargeBase.lean` (Q11088)
1. Added `evalDigitPoly b L Q n := MvPolynomial.eval (fun j : Fin L => (digitAt b j.val n : ℤ)) Q`,
   matching `DigitSums.H1.B1B5.SpecB1B5.evalDigitPoly` verbatim.
2. Replaced the phantom-`(r, d)`, boundary-unconstrained `structure PolyDigitCell (b r d L : ℕ)`
   with the faithful Paper 1 polynomial digit cell structure:
   - fields `t : ℕ`, `Q : MvPolynomial (Fin L) ℤ`, `Qs : Fin t → MvPolynomial (Fin L) ℤ`,
     `vs : Fin t → ℤ`, `deg_Q : Q.totalDegree ≤ d`, `deg_Qs : ∀ j : Fin t, (Qs j).totalDegree ≤ d`,
   - evaluation `PolyDigitCell.val` on `[0, b^L)` matching `SpecB1B5.inPolyCell` / `polyCellTest`
     verbatim (`0` outside `[0, b^L)`, hence globally `1`-bounded on all `n : ℕ`),
   - helper lemma `PolyDigitCell.norm_val_le_one : ∀ n, ‖cell.val n‖ ≤ 1`.
3. `Spec_cor_small_base_smooth_middle_b` (Spec 3) and `Spec_thm_smooth_moduli_level` (Spec 5)
   keep the **exact same signatures and quantifiers** as before, now ranging over the faithful
   `PolyDigitCell`. (Proven in `SpecB7AuditProofs.lean` to be equivalent both to `t = 0` pure
   phases with the exact same constant `C`, and to the `b^L`-periodic boundary convention.)
4. Specs 1, 2, 4, 6, 7 are preserved verbatim. (Note: `B7LargeBaseWire.spec7_frozen_false_liouville`
   independently disproved Spec 7 at the single boundary point `n = b^L` because `isModRDigitFn`
   only bounds `n < b^L`; if Duet A bundles a Spec 7 repair, change `∀ n < b ^ L, ‖F n‖ ≤ 1` in
   `isModRDigitFn` to `(∀ n < b ^ L, ‖F n‖ ≤ 1) ∧ (∀ n, b ^ L ≤ n → F n = 0)` or `∀ n, ‖F n‖ ≤ 1`.)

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

/-- Evaluation of a multivariate integer polynomial `Q ∈ ℤ[X_0, ..., X_{L-1}]` on the base-`b`
digit vector `(ε_0(n), ..., ε_{L-1}(n))` (matches `DigitSums.H1.B1B5.SpecB1B5.evalDigitPoly`). -/
def evalDigitPoly (b L : ℕ) (Q : MvPolynomial (Fin L) ℤ) (n : ℕ) : ℤ :=
  MvPolynomial.eval (fun j : Fin L => (digitAt b j.val n : ℤ)) Q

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

/-- **FAITHFULLY REPAIRED `PolyDigitCell`** (Paper 1 canonical polynomial digit cell,
matching `DigitSums.H1.B1B5.SpecB1B5.inPolyCell` / `polyCellTest` verbatim):
`F(n) = 1_S(n) · e(Q(ε_0(n), ..., ε_{L-1}(n)) / r)` on `[0, b^L)`, where
`S = {n < b^L : ∀ j < t, Q_j(ε(n)) ≡ v_j (mod r)}` with `deg Q ≤ d` and `deg Q_j ≤ d`. -/
structure PolyDigitCell (b r d L : ℕ) where
  t : ℕ
  Q : MvPolynomial (Fin L) ℤ
  Qs : Fin t → MvPolynomial (Fin L) ℤ
  vs : Fin t → ℤ
  deg_Q : Q.totalDegree ≤ d
  deg_Qs : ∀ j : Fin t, (Qs j).totalDegree ≤ d

/-- Pointwise evaluation of a polynomial digit cell `F = 1_S · e(Q(ε) / r)` on `[0, b^L)`,
extended by `0` for `n ≥ b^L` (matching `SpecB1B5.polyCellTest` verbatim). -/
noncomputable def PolyDigitCell.val {b r d L : ℕ} (cell : PolyDigitCell b r d L) (n : ℕ) : ℂ :=
  if n < b ^ L ∧ ∀ j : Fin cell.t, evalDigitPoly b L (cell.Qs j) n ≡ cell.vs j [ZMOD (r : ℤ)] then
    e ((evalDigitPoly b L cell.Q n : ℝ) / (r : ℝ))
  else 0

lemma PolyDigitCell.norm_val_le_one {b r d L : ℕ} (cell : PolyDigitCell b r d L) (n : ℕ) :
    ‖cell.val n‖ ≤ 1 := by
  unfold PolyDigitCell.val
  split_ifs
  · let t : ℝ := (evalDigitPoly b L cell.Q n : ℝ) / (r : ℝ)
    change ‖e t‖ ≤ 1
    unfold e
    rw [show 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.norm_exp_ofReal_mul_I]
  · simp

/-- A `1`-bounded full mod-`r` digit function `F(n) = Ψ(ε_0(n) mod r, ..., ε_{L-1}(n) mod r)`
on `[0, b^L)`. -/
def isModRDigitFn (b r L : ℕ) (F : ℕ → ℂ) : Prop :=
  (∀ n < b ^ L, ‖F n‖ ≤ 1) ∧
  (∀ m n : ℕ, m < b ^ L → n < b ^ L →
    (∀ j < L, digitAt b j m % r = digitAt b j n % r) → F m = F n) ∧
  (∀ n : ℕ, b ^ L ≤ n → F n = 0)

/-- Explicit threshold `b_0^{sd}(θ, ε) = ⌈exp(3 / (2 δ₀))⌉ + 1` from `cor:large-base-full`(a). -/
noncomputable def b0SD (δ₀ : ℝ) : ℕ :=
  Nat.ceil (Real.exp (3 / (2 * δ₀))) + 1

/-- Explicit threshold `b_0(r, θ, ε)` from `cor:large-base-full`(b). -/
noncomputable def b0Full (r : ℕ) (δ_star : ℝ) : ℕ :=
  max (Nat.ceil (Real.exp 600))
    (max (r ^ (Nat.ceil (2 / δ_star) + 80))
      (Nat.ceil (Real.exp ((8 / δ_star) * Real.log (8 / δ_star))))) + 1

/-! ### Target Specifications (Specs 1, 2, 4, 6, 7 Verbatim; Specs 3 & 5 with Faithful `PolyDigitCell`) -/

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

/-- **Spec 3 (FAITHFULLY REPAIRED)**: Paper 1, Corollary `cor:small-base-smooth-middle`(b)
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

/-- **Spec 5 (FAITHFULLY REPAIRED)**: Paper 1, Theorem 1.1(b7) (`thm:smooth-moduli-level`)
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

#print axioms SpecB7LargeBase.PolyDigitCell.norm_val_le_one
