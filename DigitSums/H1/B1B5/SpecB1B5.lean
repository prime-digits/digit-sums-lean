import Mathlib

/-!
# Frozen Specification for Paper 1, Theorem 1.1(b1)–(b5)

This file encodes the exact mathematical definitions and theorem statements of
Theorem 1.1(b1)–(b5) (`thm:level-base`, `thm:level-signed`, `thm:typeI-level-one`,
`cor:deg-indep-clusters`, `thm:level`) from `Paper1-v3.6.tex` (Sections 1, 6, 7).

All published external results cited by the paper enter as explicit `Prop`
definitions/hypotheses; all proofs rely only on standard Lean/Mathlib foundations.
-/

-- === SPEC_START ===
namespace SpecB1B5

open scoped BigOperators Classical
open Complex Finset

/-- Base-`b` digit `ε_i(m) = ⌊m / b^i⌋ mod b`. -/
def digitBase (b i m : ℕ) : ℕ := (m / b ^ i) % b

/-- Additive character `e(t) = exp(2π i t)`. -/
noncomputable def ePhase (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

/-- Radical `rad(m) = ∏_{p | m} p`. -/
def radNat (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- Local sieve weight `Λ_W(m) = (W / φ(W)) · 1_{(m,W)=1}`. -/
noncomputable def lambdaW (W m : ℕ) : ℝ :=
  if Nat.Coprime m W then (W : ℝ) / (Nat.totient W : ℝ) else 0

/-- Von Mangoldt function `Λ(m)` as a real-valued function. -/
noncomputable def vonMangoldtReal (m : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt m

/-- Möbius function `μ(m)` as a real-valued function. -/
def mobiusReal (m : ℕ) : ℝ :=
  (ArithmeticFunction.moebius m : ℝ)

/-- Liouville function `λ(m) = (-1)^{Ω(m)}` for `m ≥ 1`, and `0` for `m = 0`. -/
def liouvilleReal (m : ℕ) : ℝ :=
  if m = 0 then 0 else (-1 : ℝ) ^ m.primeFactorsList.length

/-- `k`-fold divisor function `τ_k(m)` counting ordered `k`-tuples with product `m`. -/
def tauK : ℕ → ℕ → ℕ
  | 0, m => if m = 1 then 1 else 0
  | k + 1, m => ∑ d ∈ m.divisors, tauK k d

/-- Dirichlet convolution of two complex-valued arithmetic functions. -/
def dirichletConv (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, f d * g (n / d)

/-- Well-factorable weight `λ_q` of level `Q₀` and order `C₀` (Section 6, `sec:endblock`):
for every real factorization `R * S = Q₀` with `R, S ≥ 1`, `λ = γ * η` with
`supp(γ) ⊆ [1, R]`, `supp(η) ⊆ [1, S]`, and `‖γ(d)‖, ‖η(d)‖ ≤ τ_{C₀}(d)`. -/
def IsWellFactorable (Q0 : ℝ) (C0 : ℕ) (lam : ℕ → ℂ) : Prop :=
  ∀ R S : ℝ, 1 ≤ R → 1 ≤ S → R * S = Q0 →
    ∃ γ η : ℕ → ℂ,
      (∀ d, γ d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ R) ∧
      (∀ d, η d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ S) ∧
      (∀ d, ‖γ d‖ ≤ (tauK C0 d : ℝ)) ∧
      (∀ d, ‖η d‖ ≤ (tauK C0 d : ℝ)) ∧
      (∀ q, 1 ≤ q → lam q = dirichletConv γ η q)

/-- Evaluation of an `n`-variable integer polynomial `Q` on the base-`b` digits of `m`. -/
noncomputable def evalDigitPoly (b n : ℕ) (Q : MvPolynomial (Fin n) ℤ) (m : ℕ) : ℤ :=
  MvPolynomial.eval (fun i : Fin n => (digitBase b i.val m : ℤ)) Q

/-- Membership in a polynomial digit cell
`S = {m < b^n : Q_j(ε(m)) ≡ v_j (mod r), 1 ≤ j ≤ t}`. -/
def inPolyCell (b r n t : ℕ)
    (Qs : Fin t → MvPolynomial (Fin n) ℤ) (vs : Fin t → ℤ) (m : ℕ) : Prop :=
  m < b ^ n ∧ ∀ j : Fin t, evalDigitPoly b n (Qs j) m ≡ vs j [ZMOD (r : ℤ)]

/-- Polynomial digit-cell test function `F(m) = 1_S(m) e(Q(ε(m)) / r)`. -/
noncomputable def polyCellTest (b r n t : ℕ)
    (Q : MvPolynomial (Fin n) ℤ)
    (Qs : Fin t → MvPolynomial (Fin n) ℤ) (vs : Fin t → ℤ) (m : ℕ) : ℂ :=
  if inPolyCell b r n t Qs vs m then
    ePhase ((evalDigitPoly b n Q m : ℝ) / (r : ℝ))
  else 0

/-- Discrete interval `I = [L, R) ⊆ [1, N)`. -/
def discInterval (L R : ℕ) : Finset ℕ := Finset.Ico L R

/-- Unit-centered progression discrepancy
`Δ_{f,F}(I; q, a) = ∑_{m ∈ I, m ≡ a (mod q)} f(m)F(m) - φ(q)⁻¹ ∑_{m ∈ I, (m,q)=1} f(m)F(m)`. -/
noncomputable def deltaDisc (f : ℕ → ℝ) (F : ℕ → ℂ) (I : Finset ℕ) (q a : ℕ) : ℂ :=
  (∑ m ∈ I.filter (fun m => m % q = a % q), (f m : ℂ) * F m) -
  ((Nat.totient q : ℂ)⁻¹ *
    ∑ m ∈ I.filter (fun m => Nat.Coprime m q), (f m : ℂ) * F m)

/-- Maximum of `‖g a‖` over reduced residues `a ∈ [0, q)` with `(a, q) = 1`. -/
noncomputable def maxUnitNorm (q : ℕ) (g : ℕ → ℂ) : ℝ :=
  (((Finset.range q).filter (fun a => Nat.Coprime a q)).sup (fun a => ‖g a‖₊) : NNReal)

/-- Type I unit-centered progression discrepancy for weight `α`, test `F`,
interval `I`, modulus `q`, residue `a`, and cutoff `U₀`. -/
noncomputable def typeIDisc (F : ℕ → ℂ) (I : Finset ℕ) (U0 : ℕ) (α : ℕ → ℂ) (q a : ℕ) : ℂ :=
  ∑ u ∈ (Finset.Icc 1 U0).filter (fun u => Nat.Coprime u q),
    α u * (
      (∑ m ∈ I.filter (fun m => u ∣ m ∧ m % q = a % q), F m) -
      ((Nat.totient q : ℂ)⁻¹ *
        ∑ m ∈ I.filter (fun m => u ∣ m ∧ Nat.Coprime m q), F m))

/-- Well-factorable level `1/2 - ε` bound for a weight `f` (`eq:full-level-wf`). -/
def LevelHalfWF (f : ℕ → ℝ) (b r d C0 : ℕ) (ε A : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (t : ℕ) (Q : MvPolynomial (Fin n) ℤ) (Qs : Fin t → MvPolynomial (Fin n) ℤ) (vs : Fin t → ℤ),
      Q.totalDegree ≤ d → (∀ j, (Qs j).totalDegree ≤ d) →
    ∀ (L R : ℕ), 1 ≤ L → L ≤ R → R ≤ b ^ n →
    ∀ (a : ℤ), a ≠ 0 →
    ∀ (Q0 : ℝ) (lam : ℕ → ℂ),
      1 ≤ Q0 → Q0 ≤ ((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - ε) →
      IsWellFactorable Q0 C0 lam →
      ‖∑ q ∈ (Finset.Icc 1 ⌊Q0⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r)) ∧ Nat.Coprime q a.natAbs),
          lam q * deltaDisc f (polyCellTest b r n t Q Qs vs) (discInterval L R) q (a.natAbs % q)‖
        ≤ C * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A)

/-- Unfactored level `1/3 - ε` bound for a weight `f` (`eq:full-level-unfactored`). -/
def LevelThirdUnfactored (f : ℕ → ℝ) (b r d : ℕ) (ε A : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (t : ℕ) (Q : MvPolynomial (Fin n) ℤ) (Qs : Fin t → MvPolynomial (Fin n) ℤ) (vs : Fin t → ℤ),
      Q.totalDegree ≤ d → (∀ j, (Qs j).totalDegree ≤ d) →
    ∀ (L R : ℕ), 1 ≤ L → L ≤ R → R ≤ b ^ n →
      ∑ q ∈ (Finset.Icc 1 ⌊((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 3 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r))),
        maxUnitNorm q (fun a => deltaDisc f (polyCellTest b r n t Q Qs vs) (discInterval L R) q a)
      ≤ C * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A)

/-- Theorem 1.1(b1) (`thm:level-base`): `f = Λ`, both well-factorable (`1/2 - ε`) and
unfactored (`1/3 - ε`). -/
def SpecB1_wf (b r d C0 : ℕ) (ε A : ℝ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ d → 1 ≤ C0 → 0 < ε → ε < 1 / 100 → 0 < A →
    LevelHalfWF vonMangoldtReal b r d C0 ε A

def SpecB1_unfactored (b r d : ℕ) (ε A : ℝ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ d → 0 < ε → ε < 1 / 100 → 0 < A →
    LevelThirdUnfactored vonMangoldtReal b r d ε A

/-- Theorem 1.1(b2) (`thm:level-signed`): `f ∈ {μ, λ}`, both well-factorable and unfactored. -/
def SpecB2_wf (b r d C0 : ℕ) (ε A : ℝ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ d → 1 ≤ C0 → 0 < ε → ε < 1 / 100 → 0 < A →
    LevelHalfWF mobiusReal b r d C0 ε A ∧ LevelHalfWF liouvilleReal b r d C0 ε A

def SpecB2_unfactored (b r d : ℕ) (ε A : ℝ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ d → 0 < ε → ε < 1 / 100 → 0 < A →
    LevelThirdUnfactored mobiusReal b r d ε A ∧ LevelThirdUnfactored liouvilleReal b r d ε A

/-- Theorem 1.1(b3) (`thm:typeI-level-one`): Type I level `1 - ε` uniformly in `U₀ Q₀ ≤ N^{1-ε}`
and `‖α_u‖ ≤ τ_{C₀}(u)`. -/
def SpecB3_typeI (b r d C0 : ℕ) (ε A : ℝ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ d → 1 ≤ C0 → 0 < ε → ε < 1 / 100 → 0 < A →
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (t : ℕ) (Q : MvPolynomial (Fin n) ℤ) (Qs : Fin t → MvPolynomial (Fin n) ℤ) (vs : Fin t → ℤ),
        Q.totalDegree ≤ d → (∀ j, (Qs j).totalDegree ≤ d) →
      ∀ (L R : ℕ), 1 ≤ L → L ≤ R → R ≤ b ^ n →
      ∀ (U0 Q0 : ℕ) (α : ℕ → ℂ),
        ((U0 : ℝ) * (Q0 : ℝ)) ≤ ((b ^ n : ℕ) : ℝ) ^ (1 - ε) →
        (∀ u, ‖α u‖ ≤ (tauK C0 u : ℝ)) →
        ∑ q ∈ (Finset.Icc 1 Q0).filter (fun q => Nat.Coprime q (radNat (b * r))),
          maxUnitNorm q (fun a => typeIDisc (polyCellTest b r n t Q Qs vs) (discInterval L R) U0 α q a)
        ≤ C * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A)

/-- Theorem 1.1(b4) (`cor:deg-indep-clusters`): Degree-independent prime clusters in `[N/2, N)`.
Note the quantifier order: the interval length `H` depends ONLY on `b, r, ℓ, δ` (independent of `d`). -/
def SpecB4_clusters (b r ℓ : ℕ) (δ : ℝ) : Prop :=
  2 ≤ b → 2 ≤ r → 2 ≤ ℓ → 0 < δ →
    ∃ H : ℕ,
      ∀ (d : ℕ), 1 ≤ d →
        ∃ n0 : ℕ, ∀ (n : ℕ), n0 ≤ n →
          ∀ (t : ℕ) (Qs : Fin t → MvPolynomial (Fin n) ℤ) (vs : Fin t → ℤ),
            (∀ j, (Qs j).totalDegree ≤ d) →
            (∑ m ∈ (Finset.Ico (b ^ n / 2) (b ^ n)).filter (fun m => inPolyCell b r n t Qs vs m),
              lambdaW (radNat (b * r)) m) ≥ δ * ((b ^ n : ℕ) : ℝ) →
            ∃ x : ℕ, b ^ n / 2 ≤ x ∧ x + H ≤ b ^ n ∧
              ℓ ≤ ((Finset.Ico x (x + H)).filter
                (fun m => Nat.Prime m ∧ inPolyCell b r n t Qs vs m)).card

/-- Binary vector `x(m) ∈ (ZMod 2)^n` for `m < 2^n`. -/
def binVec (n m : ℕ) : Fin n → ZMod 2 :=
  fun i => (digitBase 2 i.val m : ZMod 2)

/-- Discrete derivative `Δ_h P(x) = P(x + h) - P(x)` on `(ZMod 2)^n → ℝ/ℤ`. -/
def binDiff {n : ℕ} (h : Fin n → ZMod 2)
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) :
    (Fin n → ZMod 2) → AddCircle (1 : ℝ) :=
  fun x => P (x + h) - P x

/-- Iterated discrete derivative `Δ_{h_0} ⋯ Δ_{h_{k-1}} P`. -/
def iterBinDiff {n : ℕ} :
    ∀ k : ℕ, (Fin k → Fin n → ZMod 2) →
      ((Fin n → ZMod 2) → AddCircle (1 : ℝ)) →
      ((Fin n → ZMod 2) → AddCircle (1 : ℝ))
  | 0, _, P => P
  | k + 1, hs, P => binDiff (hs 0) (iterBinDiff k (fun i => hs i.succ) P)

/-- Binary additive degree at most `d`: all `(d+1)`-fold differences vanish identically. -/
def BinaryAdditiveDegLe (n d : ℕ) (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) : Prop :=
  ∀ hs : Fin (d + 1) → Fin n → ZMod 2, ∀ x : Fin n → ZMod 2,
    iterBinDiff (d + 1) hs P x = 0

/-- Additive character `e(θ)` on `ℝ/ℤ = AddCircle 1`. -/
noncomputable def eCircle (θ : AddCircle (1 : ℝ)) : ℂ :=
  Quotient.liftOn' θ ePhase (by
    intro a b hab
    rw [QuotientAddGroup.leftRel_apply] at hab
    rcases AddSubgroup.mem_zmultiples_iff.mp hab with ⟨k, hk⟩
    have hb : b = a + (k : ℝ) := by
      simp only [zsmul_eq_mul, mul_one] at hk
      linarith
    rw [hb]
    simp only [ePhase]
    have hsplit : ((2 * Real.pi * (a + (k : ℝ)) : ℝ) * Complex.I) =
        ((2 * Real.pi * a : ℝ) * Complex.I) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])

/-- Binary additive-phase cell `C = {m < 2^n : P_j(x(m)) = v_j, 1 ≤ j ≤ t}`. -/
def inBinaryCell (n t : ℕ)
    (Ps : Fin t → (Fin n → ZMod 2) → AddCircle (1 : ℝ))
    (vs : Fin t → AddCircle (1 : ℝ)) (m : ℕ) : Prop :=
  m < 2 ^ n ∧ ∀ j : Fin t, Ps j (binVec n m) = vs j

/-- Binary additive-phase test function `F(m) = 1_C(m) e(P(x(m)))`. -/
noncomputable def binaryCellTest (n t : ℕ)
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ))
    (Ps : Fin t → (Fin n → ZMod 2) → AddCircle (1 : ℝ))
    (vs : Fin t → AddCircle (1 : ℝ)) (m : ℕ) : ℂ :=
  if inBinaryCell n t Ps vs m then eCircle (P (binVec n m)) else 0

/-- Theorem 1.1(b5) (`thm:level`): Binary specialization (`b = 2, r = 2^d, W = 2`)
giving both well-factorable (`1/2 - ε`), unfactored (`1/3 - ε`), and degree-independent
prime clusters for arbitrary binary additive phases of degree `≤ d`. -/
def SpecB5_binary (d C0 ℓ : ℕ) (ε A δ : ℝ) : Prop :=
  1 ≤ d → 1 ≤ C0 → 2 ≤ ℓ → 0 < ε → ε < 1 / 100 → 0 < A → 0 < δ →
    (∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (t : ℕ) (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ))
        (Ps : Fin t → (Fin n → ZMod 2) → AddCircle (1 : ℝ))
        (vs : Fin t → AddCircle (1 : ℝ)),
        BinaryAdditiveDegLe n d P → (∀ j, BinaryAdditiveDegLe n d (Ps j)) →
      ∀ (L R : ℕ), 1 ≤ L → L ≤ R → R ≤ 2 ^ n →
      ∀ (a : ℤ), a ≠ 0 →
      ∀ (Q0 : ℝ) (lam : ℕ → ℂ),
        1 ≤ Q0 → Q0 ≤ ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - ε) →
        IsWellFactorable Q0 C0 lam →
        ‖∑ q ∈ (Finset.Icc 1 ⌊Q0⌋₊).filter
            (fun q => Nat.Coprime q 2 ∧ Nat.Coprime q a.natAbs),
            lam q * deltaDisc vonMangoldtReal (binaryCellTest n t P Ps vs)
              (discInterval L R) q (a.natAbs % q)‖
          ≤ C * ((2 ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A))
    ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (t : ℕ) (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ))
        (Ps : Fin t → (Fin n → ZMod 2) → AddCircle (1 : ℝ))
        (vs : Fin t → AddCircle (1 : ℝ)),
        BinaryAdditiveDegLe n d P → (∀ j, BinaryAdditiveDegLe n d (Ps j)) →
      ∀ (L R : ℕ), 1 ≤ L → L ≤ R → R ≤ 2 ^ n →
        ∑ q ∈ (Finset.Icc 1 ⌊((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 3 - ε)⌋₊).filter
            (fun q => Nat.Coprime q 2),
          maxUnitNorm q (fun a => deltaDisc vonMangoldtReal (binaryCellTest n t P Ps vs)
            (discInterval L R) q a)
        ≤ C * ((2 ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A))
    ∧
    (∃ H : ℕ, ∃ n0 : ℕ, ∀ (n : ℕ), n0 ≤ n →
      ∀ (t : ℕ) (Ps : Fin t → (Fin n → ZMod 2) → AddCircle (1 : ℝ))
        (vs : Fin t → AddCircle (1 : ℝ)),
        (∀ j, BinaryAdditiveDegLe n d (Ps j)) →
        (∑ m ∈ (Finset.Ico (2 ^ n / 2) (2 ^ n)).filter (fun m => inBinaryCell n t Ps vs m),
          lambdaW 2 m) ≥ δ * ((2 ^ n : ℕ) : ℝ) →
        ∃ x : ℕ, 2 ^ n / 2 ≤ x ∧ x + H ≤ 2 ^ n ∧
          ℓ ≤ ((Finset.Ico x (x + H)).filter
            (fun m => Nat.Prime m ∧ inBinaryCell n t Ps vs m)).card)

/-- Admissibility of an integer shift tuple `h : Fin k → ℕ`:
for every prime `p`, the residues `h i mod p` do not cover all of `ZMod p`. -/
def IsAdmissibleTuple (k : ℕ) (h : Fin k → ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∃ r : ZMod p, ∀ i : Fin k, (h i : ZMod p) ≠ r

/-- Explicit `Prop` encoding of Maynard [maynard, Hypothesis 1 & Theorem 3.1]
specialized to the ambient set `ℕ`, primes in a subset `S ⊆ [N/2, N)`, level `θ = 1/4`,
and bad-modulus parameter `B = W`. -/
def MaynardThm31 (W ℓ : ℕ) (δ : ℝ) : Prop :=
  1 ≤ W → 2 ≤ ℓ → 0 < δ →
    ∃ k : ℕ, 1 ≤ k ∧
      ∀ (h : Fin k → ℕ), IsAdmissibleTuple k h → StrictMono h →
        ∃ N0 : ℕ, ∀ (N : ℕ) (S : ℕ → Prop),
          N0 ≤ N →
          (∃ C1 : ℝ, 0 < C1 ∧
            ∀ (L R : ℕ), N / 2 ≤ L → L ≤ R → R ≤ N →
              ∑ q ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ ((1 : ℝ) / 4)⌋₊).filter (fun q => Nat.Coprime q W),
                maxUnitNorm q (fun a =>
                  deltaDisc vonMangoldtReal (fun m => if S m then 1 else 0) (discInterval L R) q a)
              ≤ C1 * (N : ℝ) * (Real.log N) ^ (-(100 * (k : ℝ) ^ 2 + 5))) →
          (∑ _m ∈ (Finset.Ico (N / 2) N).filter (fun m => Nat.Prime m ∧ S m), (1 : ℝ))
            ≥ (δ * (Nat.totient W : ℝ) / (3 * (W : ℝ))) * ((N : ℝ) / Real.log N) →
          ∃ x : ℕ, N / 2 ≤ x ∧ x + (Finset.univ.sup h + 1) ≤ N ∧
            ℓ ≤ ((Finset.Ico x (x + (Finset.univ.sup h + 1))).filter
              (fun m => Nat.Prime m ∧ S m)).card

/-- Explicit `Prop` encoding of Paper 1 Theorem 1.1(a) (`cor:base`) ordinary-prime
lower bound: if `∑_{m ∈ S ∩ [N/2, N)} Λ_W(m) ≥ δ N`, then for all sufficiently large `n`,
`S ∩ [N/2, N)` contains at least `(δ φ(W) / (3W)) * N / log N` primes. -/
def Paper1CorBasePrimeDensity (b r d : ℕ) (δ : ℝ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ d → 0 < δ →
    ∃ n0 : ℕ, ∀ (n : ℕ), n0 ≤ n →
      ∀ (t : ℕ) (Qs : Fin t → MvPolynomial (Fin n) ℤ) (vs : Fin t → ℤ),
        (∀ j, (Qs j).totalDegree ≤ d) →
        (∑ m ∈ (Finset.Ico (b ^ n / 2) (b ^ n)).filter (fun m => inPolyCell b r n t Qs vs m),
          lambdaW (radNat (b * r)) m) ≥ δ * ((b ^ n : ℕ) : ℝ) →
        (∑ _m ∈ (Finset.Ico (b ^ n / 2) (b ^ n)).filter
            (fun m => Nat.Prime m ∧ inPolyCell b r n t Qs vs m), (1 : ℝ))
          ≥ (δ * (Nat.totient (radNat (b * r)) : ℝ) / (3 * (radNat (b * r) : ℝ))) *
            (((b ^ n : ℕ) : ℝ) / Real.log ((b ^ n : ℕ) : ℝ))

end SpecB1B5
-- === SPEC_END ===
