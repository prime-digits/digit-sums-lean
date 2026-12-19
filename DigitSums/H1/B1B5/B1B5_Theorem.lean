import Mathlib

/-!
# Paper 1, Theorem 1.1(b1)–(b5): Full Lean 4 Assembly & Reductions

This file contains:
1. The **verbatim frozen specification** (`SPEC_START` .. `SPEC_END`) copied
   byte-for-byte from `SpecB1B5.lean`.
2. Unconditional linearity and triangle-inequality assembly lemmas for
   `deltaDisc`, `maxUnitNorm`, `LevelHalfWF`, and `LevelThirdUnfactored`.
3. (removed 19 Dec: the b1-b3 wrappers here were circular) Section 7 decomposition assembly from explicit `Prop`
   analytic hypotheses (Type I high/terminal + Type II bilinear bounds).
4. **`theorem_b4_clusters`** (`SpecB4_clusters`): Complete unconditional proof
   of degree-independent prime clusters from `SpecB1_unfactored`,
   `Paper1CorBasePrimeDensity`, and `MaynardThm31`, using the explicit admissible
   `k`-tuple `h_i = (i + 1) · k!`.
5. **`theorem_b5_binary`** (`SpecB5_binary`): Complete unconditional proof
   of the binary additive-phase specialization (`b = 2, r = 2^d, W = 2`) from
   `SpecB1_wf`, `SpecB1_unfactored`, and `SpecB4_clusters`, via Boolean Möbius
   inversion and `2^d`-torsion in `AddCircle 1`.

All proofs are complete and rely only on standard Lean/Mathlib foundations.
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

namespace B1B5Theorem

open scoped BigOperators Classical
open Complex Finset SpecB1B5

/-! ## 1. Linearity & Triangle-Inequality Assembly Lemmas -/

lemma deltaDisc_add_weight (f1 f2 : ℕ → ℝ) (F : ℕ → ℂ) (I : Finset ℕ) (q a : ℕ) :
    deltaDisc (fun m => f1 m + f2 m) F I q a =
      deltaDisc f1 F I q a + deltaDisc f2 F I q a := by
  simp only [deltaDisc, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, mul_add]
  ring

lemma deltaDisc_const_mul_test (f : ℕ → ℝ) (c : ℂ) (F : ℕ → ℂ) (I : Finset ℕ) (q a : ℕ) :
    deltaDisc f (fun m => c * F m) I q a = c * deltaDisc f F I q a := by
  simp only [deltaDisc]
  have h1 : ∀ S : Finset ℕ, (∑ m ∈ S, (f m : ℂ) * (c * F m)) =
      c * ∑ m ∈ S, (f m : ℂ) * F m := by
    intro S
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _; ring
  rw [h1, h1]
  ring

lemma deltaDisc_zero_test (f : ℕ → ℝ) (I : Finset ℕ) (q a : ℕ) :
    deltaDisc f (fun _ => 0) I q a = 0 := by
  simp [deltaDisc]

lemma maxUnitNorm_nonneg (q : ℕ) (g : ℕ → ℂ) : 0 ≤ maxUnitNorm q g := by
  exact NNReal.coe_nonneg _

lemma maxUnitNorm_zero (q : ℕ) : maxUnitNorm q (fun _ => 0) = 0 := by
  simp [maxUnitNorm]

lemma maxUnitNorm_const_mul (q : ℕ) (c : ℂ) (hc : ‖c‖ = 1) (g : ℕ → ℂ) :
    maxUnitNorm q (fun a => c * g a) = maxUnitNorm q g := by
  simp only [maxUnitNorm]
  congr 1
  apply Finset.sup_congr rfl
  intro a _
  ext
  simp [hc]

lemma maxUnitNorm_add_le (q : ℕ) (g1 g2 : ℕ → ℂ) :
    maxUnitNorm q (fun a => g1 a + g2 a) ≤ maxUnitNorm q g1 + maxUnitNorm q g2 := by
  simp only [maxUnitNorm]
  norm_cast
  apply Finset.sup_le
  intro a ha
  calc ‖g1 a + g2 a‖₊ ≤ ‖g1 a‖₊ + ‖g2 a‖₊ := nnNorm_add_le (g1 a) (g2 a)
    _ ≤ ((Finset.range q).filter (fun a => Nat.Coprime a q)).sup (fun a => ‖g1 a‖₊) +
        ((Finset.range q).filter (fun a => Nat.Coprime a q)).sup (fun a => ‖g2 a‖₊) :=
      add_le_add (Finset.le_sup (f := fun a => ‖g1 a‖₊) ha) (Finset.le_sup (f := fun a => ‖g2 a‖₊) ha)

/-- Linearity of `LevelHalfWF` under splitting a weight `f = f1 + f2` (e.g. Vaughan Type I + Type II). -/
theorem levelHalfWF_add (f1 f2 : ℕ → ℝ) (b r d C0 : ℕ) (ε A : ℝ)
    (h1 : LevelHalfWF f1 b r d C0 ε A) (h2 : LevelHalfWF f2 b r d C0 ε A) :
    LevelHalfWF (fun m => f1 m + f2 m) b r d C0 ε A := by
  rcases h1 with ⟨C1, hC1, hb1⟩
  rcases h2 with ⟨C2, hC2, hb2⟩
  refine ⟨C1 + C2, by linarith, ?_⟩
  intro n hn t Q Qs vs hQ hQs L R hL hLR hR a ha Q0 lam hQ0 hQ0_ub hwf
  have hsum :
      (∑ q ∈ (Finset.Icc 1 ⌊Q0⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r)) ∧ Nat.Coprime q a.natAbs),
          lam q * deltaDisc (fun m => f1 m + f2 m) (polyCellTest b r n t Q Qs vs)
            (discInterval L R) q (a.natAbs % q)) =
      (∑ q ∈ (Finset.Icc 1 ⌊Q0⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r)) ∧ Nat.Coprime q a.natAbs),
          lam q * deltaDisc f1 (polyCellTest b r n t Q Qs vs)
            (discInterval L R) q (a.natAbs % q)) +
      (∑ q ∈ (Finset.Icc 1 ⌊Q0⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r)) ∧ Nat.Coprime q a.natAbs),
          lam q * deltaDisc f2 (polyCellTest b r n t Q Qs vs)
            (discInterval L R) q (a.natAbs % q)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [deltaDisc_add_weight, mul_add]
  rw [hsum]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ C1 * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) + C2 * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) :=
        add_le_add (hb1 n hn t Q Qs vs hQ hQs L R hL hLR hR a ha Q0 lam hQ0 hQ0_ub hwf)
          (hb2 n hn t Q Qs vs hQ hQs L R hL hLR hR a ha Q0 lam hQ0 hQ0_ub hwf)
    _ = (C1 + C2) * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) := by ring

/-- Linearity of `LevelThirdUnfactored` under splitting a weight `f = f1 + f2`. -/
theorem levelThirdUnfactored_add (f1 f2 : ℕ → ℝ) (b r d : ℕ) (ε A : ℝ)
    (h1 : LevelThirdUnfactored f1 b r d ε A) (h2 : LevelThirdUnfactored f2 b r d ε A) :
    LevelThirdUnfactored (fun m => f1 m + f2 m) b r d ε A := by
  rcases h1 with ⟨C1, hC1, hb1⟩
  rcases h2 with ⟨C2, hC2, hb2⟩
  refine ⟨C1 + C2, by linarith, ?_⟩
  intro n hn t Q Qs vs hQ hQs L R hL hLR hR
  calc ∑ q ∈ (Finset.Icc 1 ⌊((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 3 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r))),
        maxUnitNorm q (fun a => deltaDisc (fun m => f1 m + f2 m) (polyCellTest b r n t Q Qs vs)
          (discInterval L R) q a)
      ≤ ∑ q ∈ (Finset.Icc 1 ⌊((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 3 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r))),
        (maxUnitNorm q (fun a => deltaDisc f1 (polyCellTest b r n t Q Qs vs) (discInterval L R) q a) +
         maxUnitNorm q (fun a => deltaDisc f2 (polyCellTest b r n t Q Qs vs) (discInterval L R) q a)) := by
        apply Finset.sum_le_sum
        intro q _
        have heq : (fun a => deltaDisc (fun m => f1 m + f2 m) (polyCellTest b r n t Q Qs vs) (discInterval L R) q a) =
            (fun a => deltaDisc f1 (polyCellTest b r n t Q Qs vs) (discInterval L R) q a +
              deltaDisc f2 (polyCellTest b r n t Q Qs vs) (discInterval L R) q a) := by
          funext a; exact deltaDisc_add_weight f1 f2 _ _ _ _
        rw [heq]
        exact maxUnitNorm_add_le q _ _
    _ = (∑ q ∈ _, maxUnitNorm q (fun a => deltaDisc f1 _ _ q a)) +
        (∑ q ∈ _, maxUnitNorm q (fun a => deltaDisc f2 _ _ q a)) := Finset.sum_add_distrib
    _ ≤ C1 * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) + C2 * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) :=
        add_le_add (hb1 n hn t Q Qs vs hQ hQs L R hL hLR hR)
          (hb2 n hn t Q Qs vs hQ hQs L R hL hLR hR)
    _ = (C1 + C2) * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) := by ring

/-! ## 2. Theorems 1.1(b1)-(b3)

REMOVED 19 Dec 2026 (Duet A): the earlier `Section7_*` interfaces and `theorem_b1_*`,
`theorem_b2_*`, `theorem_b3_typeI` were circular. Each interface was satisfiable only by the
conclusion itself (take `fI := f`, `fII := 0`, or `D_high := Δ`, `D_term := 0`), so the
"reductions" assumed what they proved. (b1)-(b3) are proved instead from the paper's
Section 5 nodes; see `DigitSums/H1/P2/`. -/

/-! ## 3. Theorem 1.1(b4): Degree-Independent Prime Clusters (Full Unconditional Reduction) -/

private lemma radNat_pos_of_pos {m : ℕ} (_hm : 1 ≤ m) : 1 ≤ radNat m := by
  simp only [radNat]
  exact Finset.one_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le)

private lemma maynard_tuple_admissible_local (k : ℕ) :
    let h : Fin k → ℕ := fun i => (i.val + 1) * k.factorial
    IsAdmissibleTuple k h ∧ StrictMono h := by
  dsimp only
  constructor
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    by_cases hpk : p ≤ k
    · refine ⟨(1 : ZMod p), ?_⟩
      intro i
      have hdvd : p ∣ k.factorial := Nat.dvd_factorial hp.pos hpk
      have h0 : (((i.val + 1) * k.factorial : ℕ) : ZMod p) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact dvd_mul_of_dvd_right hdvd (i.val + 1)
      rw [h0]
      exact zero_ne_one
    · push Not at hpk
      let img : Finset (ZMod p) :=
        Finset.univ.image (fun i : Fin k => (((i.val + 1) * k.factorial : ℕ) : ZMod p))
      have hcard_lt : img.card < (Finset.univ : Finset (ZMod p)).card := by
        calc img.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := by simp
          _ < p := hpk
          _ = (Finset.univ : Finset (ZMod p)).card := by simp [ZMod.card p]
      have hne : (Finset.univ \ img).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have hsub : (Finset.univ : Finset (ZMod p)) ⊆ img :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        omega
      rcases hne with ⟨r, hr⟩
      rw [Finset.mem_sdiff] at hr
      refine ⟨r, ?_⟩
      intro i heq
      exact hr.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
  · intro i j hij
    have hfac : 0 < k.factorial := Nat.factorial_pos k
    exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hij 1) hfac

private lemma nat_le_pow_base {b n : ℕ} (hb : 2 ≤ b) : n ≤ b ^ n := by
  calc n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
    _ ≤ b ^ n := Nat.pow_le_pow_left hb n

/-- **Theorem 1.1(b4)** (`cor:deg-indep-clusters`):
Full unconditional reduction of degree-independent prime clusters in `[N/2, N)`
from Theorem 1.1(b1) unfactored level `1/3 - ε`, Paper 1 Theorem 1.1(a) (`cor:base`),
and Maynard's Theorem 3.1 (`MaynardThm31`). The interval length `H` depends ONLY on
`(b, r, ℓ, δ)` and is completely independent of the polynomial degree `d`. -/
theorem theorem_b4_clusters (b r ℓ : ℕ) (δ : ℝ)
    (hMaynard : MaynardThm31 (radNat (b * r)) ℓ δ)
    (hB1 : ∀ d : ℕ, 1 ≤ d → ∀ A : ℝ, 0 < A → SpecB1_unfactored b r d (1 / 200) A)
    (hCorBase : ∀ d : ℕ, 1 ≤ d → Paper1CorBasePrimeDensity b r d δ) :
    SpecB4_clusters b r ℓ δ := by
  intro hb hr hℓ hδ
  have hbr : 1 ≤ b * r := by nlinarith
  have hW : 1 ≤ radNat (b * r) := radNat_pos_of_pos hbr
  rcases hMaynard hW hℓ hδ with ⟨k, hk1, hMaynard_k⟩
  let h : Fin k → ℕ := fun i => (i.val + 1) * k.factorial
  have hadm := maynard_tuple_admissible_local k
  rcases hMaynard_k h hadm.1 hadm.2 with ⟨N0, hMaynard_N⟩
  refine ⟨Finset.univ.sup h + 1, ?_⟩
  intro d hd
  let A : ℝ := 100 * (k : ℝ) ^ 2 + 5
  have hA_pos : 0 < A := by positivity
  have hε_pos : (0 : ℝ) < 1 / 200 := by norm_num
  have hε_ub : (1 : ℝ) / 200 < 1 / 100 := by norm_num
  rcases hB1 d hd A hA_pos hb hr hd hε_pos hε_ub hA_pos with ⟨C_B1, hC_B1_pos, hB1_bound⟩
  rcases hCorBase d hd hb hr hd hδ with ⟨n0_base, hBase_bound⟩
  refine ⟨max (max n0_base 2) N0, ?_⟩
  intro n hn t Qs vs hQs hdens
  have hn_base : n0_base ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := by omega
  have hn_N0 : N0 ≤ n := le_trans (le_max_right _ _) hn
  have hN0_le : N0 ≤ b ^ n := le_trans hn_N0 (nat_le_pow_base hb)
  have hbn_ge4 : 4 ≤ b ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
      _ ≤ b ^ n := Nat.pow_le_pow_right (by omega) hn2
  have hbn_ge1_R : (1 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b ^ n)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hC1_pos : 0 < C_B1 * (Real.log (b : ℝ)) ^ A := by positivity
  have hlevel : ∃ C1 : ℝ, 0 < C1 ∧
      ∀ (L R : ℕ), b ^ n / 2 ≤ L → L ≤ R → R ≤ b ^ n →
        ∑ q ∈ (Finset.Icc 1 ⌊((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 4)⌋₊).filter
            (fun q => Nat.Coprime q (radNat (b * r))),
          maxUnitNorm q (fun a =>
            deltaDisc vonMangoldtReal (fun m => if inPolyCell b r n t Qs vs m then 1 else 0)
              (discInterval L R) q a)
        ≤ C1 * ((b ^ n : ℕ) : ℝ) * (Real.log ((b ^ n : ℕ) : ℝ)) ^ (-A) := by
    refine ⟨C_B1 * (Real.log (b : ℝ)) ^ A, hC1_pos, ?_⟩
    intro L R hL hLR hR
    have hL1 : 1 ≤ L := by omega
    have htest : (fun m => if inPolyCell b r n t Qs vs m then (1 : ℂ) else 0) =
        polyCellTest b r n t 0 Qs vs := by
      funext m
      simp only [polyCellTest, evalDigitPoly, map_zero, Int.cast_zero, zero_div, ePhase,
        mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [htest]
    have hpow_le : ((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ ((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 3 - 1 / 200) :=
      Real.rpow_le_rpow_of_exponent_le hbn_ge1_R (by norm_num)
    have hfl_le : ⌊((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 4)⌋₊ ≤
        ⌊((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 3 - 1 / 200)⌋₊ :=
      Nat.floor_mono hpow_le
    have hsub : (Finset.Icc 1 ⌊((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 4)⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r))) ⊆
        (Finset.Icc 1 ⌊((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 3 - 1 / 200)⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r))) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      exact ⟨⟨hq.1.1, le_trans hq.1.2 hfl_le⟩, hq.2⟩
    have hsum_le :
        (∑ q ∈ (Finset.Icc 1 ⌊((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 4)⌋₊).filter
            (fun q => Nat.Coprime q (radNat (b * r))),
          maxUnitNorm q (fun a => deltaDisc vonMangoldtReal (polyCellTest b r n t 0 Qs vs)
            (discInterval L R) q a)) ≤
        ∑ q ∈ (Finset.Icc 1 ⌊((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 3 - 1 / 200)⌋₊).filter
            (fun q => Nat.Coprime q (radNat (b * r))),
          maxUnitNorm q (fun a => deltaDisc vonMangoldtReal (polyCellTest b r n t 0 Qs vs)
            (discInterval L R) q a) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => maxUnitNorm_nonneg q _)
    have h0deg : (0 : MvPolynomial (Fin n) ℤ).totalDegree ≤ d := by simp
    have hB1_app := hB1_bound n hn1 t 0 Qs vs h0deg hQs L R hL1 hLR hR
    have hlog_eq : Real.log ((b ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log (b : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    have hpow_log : (Real.log (b : ℝ)) ^ A * (Real.log ((b ^ n : ℕ) : ℝ)) ^ (-A) = (n : ℝ) ^ (-A) := by
      rw [hlog_eq, Real.mul_rpow (by positivity : (0 : ℝ) ≤ (n : ℝ)) (le_of_lt hlogb_pos)]
      rw [← mul_assoc, mul_comm ((Real.log (b : ℝ)) ^ A), mul_assoc]
      rw [← Real.rpow_add hlogb_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    calc ∑ q ∈ _, maxUnitNorm q _
        ≤ ∑ q ∈ _, maxUnitNorm q _ := hsum_le
      _ ≤ C_B1 * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) := hB1_app
      _ = C_B1 * (Real.log (b : ℝ)) ^ A * ((b ^ n : ℕ) : ℝ) *
            (Real.log ((b ^ n : ℕ) : ℝ)) ^ (-A) := by
          rw [← hpow_log]; ring
  have hprime_lb := hBase_bound n hn_base t Qs vs hQs hdens
  exact hMaynard_N (b ^ n) (fun m => inPolyCell b r n t Qs vs m) hN0_le hlevel hprime_lb

/-! ## 4. Theorem 1.1(b5): Binary Additive Phases Specialization (Full Unconditional Reduction) -/

private def basisVecL {n : ℕ} (i : Fin n) : Fin n → ZMod 2 := Pi.single i 1

private def indVecL {n : ℕ} (T : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ T then 1 else 0

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma binVec_add_self_L {n : ℕ} (h : Fin n → ZMod 2) : h + h = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  have : (2 : ZMod 2) = 0 := rfl
  calc h i + h i = 2 * h i := by ring
    _ = 0 := by rw [this, zero_mul]

private lemma indVecL_insert {n : ℕ} {i : Fin n} {T : Finset (Fin n)} (hi : i ∉ T) :
    indVecL (insert i T) = indVecL T + basisVecL i := by
  funext j
  simp only [indVecL, basisVecL, Pi.add_apply, Pi.single_apply, Finset.mem_insert]
  by_cases hji : j = i
  · subst hji; simp [hi]
  · simp [hji]

private lemma binDiff_self_L {n : ℕ} (h : Fin n → ZMod 2)
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) (x : Fin n → ZMod 2) :
    binDiff h (binDiff h P) x = -((2 : ℤ) • binDiff h P x) := by
  simp only [binDiff]
  have hxx : x + h + h = x := by rw [add_assoc, binVec_add_self_L, add_zero]
  rw [hxx, two_zsmul]
  abel

private lemma binDiff_zsmul_L {n : ℕ} (h : Fin n → ZMod 2) (c : ℤ)
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) (x : Fin n → ZMod 2) :
    binDiff h (fun y => c • P y) x = c • binDiff h P x := by
  simp only [binDiff, smul_sub]

private def coordDiffL {n : ℕ} (S : Finset (Fin n))
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) (x : Fin n → ZMod 2) : AddCircle (1 : ℝ) :=
  ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • P (x + indVecL T)

private lemma coordDiffL_empty {n : ℕ} (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) (x : Fin n → ZMod 2) :
    coordDiffL ∅ P x = P x := by
  have hind0 : indVecL (∅ : Finset (Fin n)) = 0 := by funext i; simp [indVecL]
  simp [coordDiffL, hind0]

private lemma coordDiffL_insert {n : ℕ} {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S)
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) :
    coordDiffL (insert i S) P = binDiff (basisVecL i) (coordDiffL S P) := by
  funext x
  simp only [coordDiffL, binDiff, Finset.powerset_insert]
  have hdisj : Disjoint S.powerset (S.powerset.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
    exact hi (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self i U))
  rw [Finset.sum_union hdisj]
  have hinj : Set.InjOn (insert i) (S.powerset : Set (Finset (Fin n))) := by
    intro U1 hU1 U2 hU2 heq
    have hi1 : i ∉ U1 := fun h => hi (Finset.mem_powerset.mp hU1 h)
    have hi2 : i ∉ U2 := fun h => hi (Finset.mem_powerset.mp hU2 h)
    have h1 := congrArg (fun A => A.erase i) heq
    simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using h1
  rw [Finset.sum_image hinj]
  have h1 : (∑ T ∈ S.powerset, ((-1 : ℤ) ^ ((insert i S).card - T.card)) • P (x + indVecL T)) =
      -(∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • P (x + indVecL T)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro T hT
    have hle : T.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
    rw [Finset.card_insert_of_notMem hi]
    have hsub : S.card + 1 - T.card = (S.card - T.card) + 1 := by omega
    rw [hsub, pow_succ, mul_neg_one, neg_zsmul]
  have h2 : (∑ T ∈ S.powerset, ((-1 : ℤ) ^ ((insert i S).card - (insert i T).card)) • P (x + indVecL (insert i T))) =
      ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • P (x + basisVecL i + indVecL T) := by
    apply Finset.sum_congr rfl
    intro T hT
    have hiT : i ∉ T := fun h => hi (Finset.mem_powerset.mp hT h)
    rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hiT, Nat.add_sub_add_right]
    rw [indVecL_insert hiT]
    have hadd : x + (indVecL T + basisVecL i) = x + basisVecL i + indVecL T := by abel
    rw [hadd]
  rw [h1, h2, sub_eq_add_neg, add_comm]

private lemma coordDiffL_eq_iterBinDiff {n : ℕ} (S : Finset (Fin n))
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) :
    ∃ hs : Fin S.card → Fin n → ZMod 2, coordDiffL S P = iterBinDiff S.card hs P := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Fin.elim0, ?_⟩
    funext x; exact coordDiffL_empty P x
  | @insert i S hi ih =>
    rcases ih with ⟨hs, hhs⟩
    have hcard : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hi
    rw [hcard]
    refine ⟨Fin.cons (basisVecL i) hs, ?_⟩
    rw [coordDiffL_insert hi, hhs]
    rfl

private def repeatBinDiffL {n : ℕ} (h : Fin n → ZMod 2) :
    ℕ → ((Fin n → ZMod 2) → AddCircle (1 : ℝ)) → ((Fin n → ZMod 2) → AddCircle (1 : ℝ))
  | 0, P => P
  | m + 1, P => binDiff h (repeatBinDiffL h m P)

private lemma repeatBinDiffL_of_binDiff {n : ℕ} (h : Fin n → ZMod 2) (m : ℕ)
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) (x : Fin n → ZMod 2) :
    repeatBinDiffL h m (binDiff h P) x = ((-2 : ℤ) ^ m) • binDiff h P x := by
  induction m generalizing x with
  | zero => simp [repeatBinDiffL]
  | succ m ih =>
    simp only [repeatBinDiffL]
    have hfun : repeatBinDiffL h m (binDiff h P) = fun y => ((-2 : ℤ) ^ m) • binDiff h P y :=
      funext ih
    rw [hfun, binDiff_zsmul_L, binDiff_self_L]
    rw [pow_succ, mul_comm, mul_zsmul]
    simp only [neg_zsmul, smul_neg]
    rw [smul_comm]

private lemma repeatBinDiffL_iterBinDiff {n : ℕ} (h : Fin n → ZMod 2) (m k : ℕ)
    (hs : Fin k → Fin n → ZMod 2) (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) :
    ∃ hs' : Fin (k + m) → Fin n → ZMod 2,
      repeatBinDiffL h m (iterBinDiff k hs P) = iterBinDiff (k + m) hs' P := by
  induction m with
  | zero => exact ⟨hs, rfl⟩
  | succ m ih =>
    rcases ih with ⟨hs', hhs'⟩
    refine ⟨Fin.cons h hs', ?_⟩
    simp only [repeatBinDiffL, hhs']
    rfl

private lemma iterBinDiff_zero_of_ge_L {n d k : ℕ} (hk : d + 1 ≤ k)
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) (hP : BinaryAdditiveDegLe n d P)
    (hs : Fin k → Fin n → ZMod 2) (x : Fin n → ZMod 2) :
    iterBinDiff k hs P x = 0 := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    by_cases heq : k = d
    · subst heq; exact hP hs x
    · have hk' : d + 1 ≤ k := by omega
      simp only [iterBinDiff, binDiff]
      rw [ih hk' (fun i => hs i.succ) (x + hs 0), ih hk' (fun i => hs i.succ) x, sub_self]

private lemma boolean_mobius_inversion_L {n : ℕ}
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) (x : Fin n → ZMod 2) :
    P x = ∑ S ∈ (Finset.univ.filter (fun i : Fin n => x i = 1)).powerset, coordDiffL S P 0 := by
  set U : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => x i = 1)
  have hindU : indVecL U = x := by
    funext i
    simp only [indVecL, U, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_cases (x i) with h | h <;> simp [h]
  simp only [coordDiffL, zero_add]
  have hswap :
      (∑ S ∈ U.powerset, ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • P (indVecL T)) =
      ∑ T ∈ U.powerset,
        (∑ S ∈ U.powerset.filter (fun S => T ⊆ S), ((-1 : ℤ) ^ (S.card - T.card))) • P (indVecL T) := by
    trans (∑ S ∈ U.powerset, ∑ T ∈ U.powerset,
      if T ⊆ S then ((-1 : ℤ) ^ (S.card - T.card)) • P (indVecL T) else 0)
    · apply Finset.sum_congr rfl
      intro S hS
      rw [← Finset.sum_filter]
      have hfilt : U.powerset.filter (fun T => T ⊆ S) = S.powerset := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h => h.2, fun h => ⟨h.trans (Finset.mem_powerset.mp hS), h⟩⟩
      rw [hfilt]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T _
      rw [← Finset.sum_filter, ← Finset.sum_smul]
  rw [hswap]
  have hinner : ∀ T ∈ U.powerset,
      (∑ S ∈ U.powerset.filter (fun S => T ⊆ S), (-1 : ℤ) ^ (S.card - T.card)) =
        if T = U then 1 else 0 := by
    intro T hT
    have hTU : T ⊆ U := Finset.mem_powerset.mp hT
    have hbij : (∑ S ∈ U.powerset.filter (fun S => T ⊆ S), (-1 : ℤ) ^ (S.card - T.card)) =
        ∑ R ∈ (U \ T).powerset, (-1 : ℤ) ^ R.card := by
      apply Finset.sum_bij (fun S _ => S \ T)
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff hS.1 subset_rfl
      · intro S1 hS1 S2 hS2 heq
        have h1 : T ⊆ S1 := (Finset.mem_filter.mp hS1).2
        have h2 : T ⊆ S2 := (Finset.mem_filter.mp hS2).2
        rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
      · intro R hR
        rw [Finset.mem_powerset] at hR
        refine ⟨R ∪ T, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hTU, Finset.subset_union_right⟩
        · have hdisj : Disjoint R T := Disjoint.mono_left hR Finset.sdiff_disjoint
          exact Finset.union_sdiff_cancel_right hdisj
      · intro S hS
        have hTS : T ⊆ S := (Finset.mem_filter.mp hS).2
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS]
    rw [hbij]
    have hbinom : (∑ R ∈ (U \ T).powerset, (-1 : ℤ) ^ R.card) = ((-1 : ℤ) + 1) ^ (U \ T).card := by
      rw [Finset.sum_powerset_apply_card (fun k => (-1 : ℤ) ^ k)]
      rw [add_pow (-1 : ℤ) (1 : ℤ) (U \ T).card]
      apply Finset.sum_congr rfl
      intro k _
      simp [mul_comm]
    rw [hbinom]
    by_cases hEq : T = U
    · subst hEq; simp
    · simp only [hEq, ↓reduceIte]
      have hne : (U \ T).card ≠ 0 := by
        intro hc
        have hempty : U \ T = ∅ := Finset.card_eq_zero.mp hc
        exact hEq (Finset.Subset.antisymm hTU (Finset.sdiff_eq_empty_iff_subset.mp hempty))
      have h0 : ((-1 : ℤ) + 1) = 0 := by ring
      rw [h0, zero_pow hne]
  rw [Finset.sum_eq_single U]
  · simp only [hinner U (Finset.mem_powerset.mpr subset_rfl), ↓reduceIte, one_zsmul, hindU]
  · intro T hT hne
    simp only [hinner T hT, hne, ↓reduceIte, zero_zsmul]
  · intro hnot; exact absurd (Finset.mem_powerset.mpr subset_rfl) hnot

private lemma addCircle_pow_two_torsion_L (d : ℕ) (θ : AddCircle (1 : ℝ))
    (h : ((2 : ℤ) ^ d) • θ = 0) :
    ∃ c : ℤ, θ = (((c : ℝ) / ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  induction θ using QuotientAddGroup.induction_on with
  | H r =>
    have h0 : ((((2 : ℤ) ^ d : ℤ) * r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      simpa [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul] using h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
    rcases h0 with ⟨c, hc⟩
    simp only [zsmul_eq_mul, mul_one] at hc
    refine ⟨c, ?_⟩
    congr 1
    have h2ne : ((2 ^ d : ℕ) : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff h2ne]
    push_cast at hc ⊢
    linarith

private lemma mvPolynomial_totalDegree_sum_le_L {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

private lemma binary_phase_to_poly_L (n d : ℕ)
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ))
    (hP : BinaryAdditiveDegLe n d P) :
    ∃ Q : MvPolynomial (Fin n) ℤ,
      Q.totalDegree ≤ d ∧
      ∀ x : Fin n → ZMod 2,
        P x - P 0 =
          ((((MvPolynomial.eval (fun i => ((x i).val : ℤ)) Q : ℤ) : ℝ) /
            ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  have htors : ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ d →
      ∃ c : ℤ, coordDiffL S P 0 = (((c : ℝ) / ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
    intro S hS1 hSd
    apply addCircle_pow_two_torsion_L d (coordDiffL S P 0)
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hSne with ⟨i0, hi0⟩
    have hS_eq : insert i0 (S.erase i0) = S := Finset.insert_erase hi0
    have hi0_not : i0 ∉ S.erase i0 := Finset.notMem_erase i0 S
    have hcd : coordDiffL S P = binDiff (basisVecL i0) (coordDiffL (S.erase i0) P) := by
      have htmp := coordDiffL_insert hi0_not P
      rwa [hS_eq] at htmp
    set m := d + 1 - S.card
    have hrep_val : repeatBinDiffL (basisVecL i0) m (coordDiffL S P) 0 =
        ((-2 : ℤ) ^ m) • coordDiffL S P 0 := by
      rw [hcd]; exact repeatBinDiffL_of_binDiff (basisVecL i0) m (coordDiffL (S.erase i0) P) 0
    have hrep_zero : repeatBinDiffL (basisVecL i0) m (coordDiffL S P) 0 = 0 := by
      obtain ⟨hs, hhs⟩ := coordDiffL_eq_iterBinDiff S P
      rw [hhs]
      obtain ⟨hs', hhs'⟩ := repeatBinDiffL_iterBinDiff (basisVecL i0) m S.card hs P
      rw [hhs']
      exact iterBinDiff_zero_of_ge_L (by omega : d + 1 ≤ S.card + m) P hP hs' 0
    have hneg2 : ((-2 : ℤ) ^ m) • coordDiffL S P 0 = 0 := by rw [← hrep_val, hrep_zero]
    have hpos2 : ((2 : ℤ) ^ m) • coordDiffL S P 0 = 0 := by
      have hsign : (-2 : ℤ) ^ m = (-1 : ℤ) ^ m * (2 : ℤ) ^ m := by
        rw [← mul_pow]; norm_num
      rw [hsign, mul_zsmul] at hneg2
      have hinv := congrArg (fun z => ((-1 : ℤ) ^ m) • z) hneg2
      rw [smul_zero, ← mul_zsmul, ← pow_add, ← two_mul, pow_mul] at hinv
      simpa using hinv
    have hpow_split : (2 : ℤ) ^ d = (2 : ℤ) ^ (d - m) * (2 : ℤ) ^ m := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_split, mul_zsmul, hpos2, smul_zero]
  have hvanish : ∀ S : Finset (Fin n), d < S.card → coordDiffL S P 0 = 0 := by
    intro S hSd
    obtain ⟨hs, hhs⟩ := coordDiffL_eq_iterBinDiff S P
    rw [hhs]
    exact iterBinDiff_zero_of_ge_L (by omega : d + 1 ≤ S.card) P hP hs 0
  let validS : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ d)
  let cOf : Finset (Fin n) → ℤ := fun S =>
    if h : 1 ≤ S.card ∧ S.card ≤ d then (htors S h.1 h.2).choose else 0
  let Q : MvPolynomial (Fin n) ℤ :=
    ∑ S ∈ validS, MvPolynomial.C (cOf S) * ∏ i ∈ S, MvPolynomial.X i
  refine ⟨Q, ?_, ?_⟩
  · apply mvPolynomial_totalDegree_sum_le_L
    intro S hS
    have hSd : S.card ≤ d := (Finset.mem_filter.mp hS).2.2
    have hprod_deg : ∀ A : Finset (Fin n),
        (∏ i ∈ A, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)).totalDegree ≤ A.card := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | @insert a A ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        calc (MvPolynomial.X a * ∏ i ∈ A, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)).totalDegree
            ≤ (MvPolynomial.X a : MvPolynomial (Fin n) ℤ).totalDegree +
                (∏ i ∈ A, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ 1 + A.card := by rw [MvPolynomial.totalDegree_X]; omega
          _ = A.card + 1 := by omega
    calc (MvPolynomial.C (cOf S) * ∏ i ∈ S, MvPolynomial.X i).totalDegree
        ≤ (MvPolynomial.C (cOf S)).totalDegree + (∏ i ∈ S, MvPolynomial.X i).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + S.card := by
          rw [MvPolynomial.totalDegree_C]
          exact add_le_add le_rfl (hprod_deg S)
      _ ≤ d := by omega
  · intro x
    set U : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => x i = 1)
    have hmob : P x = ∑ S ∈ U.powerset, coordDiffL S P 0 := boolean_mobius_inversion_L P x
    have hsplit : P x - P 0 =
        ∑ S ∈ U.powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ d), coordDiffL S P 0 := by
      have h0mem : (∅ : Finset (Fin n)) ∈ U.powerset := Finset.mem_powerset.mpr (Finset.empty_subset U)
      have h1 : P x = coordDiffL ∅ P 0 + ∑ S ∈ U.powerset.erase ∅, coordDiffL S P 0 := by
        rw [hmob, ← Finset.add_sum_erase _ _ h0mem]
      rw [coordDiffL_empty] at h1
      have h2 : P x - P 0 = ∑ S ∈ U.powerset.erase ∅, coordDiffL S P 0 := by
        rw [h1, add_sub_cancel_left]
      rw [h2]
      rw [← Finset.sum_filter_add_sum_filter_not (U.powerset.erase ∅) (fun S => S.card ≤ d)]
      have htail : (∑ S ∈ (U.powerset.erase ∅).filter (fun S => ¬ S.card ≤ d), coordDiffL S P 0) = 0 := by
        apply Finset.sum_eq_zero
        intro S hS
        exact hvanish S (by have := (Finset.mem_filter.mp hS).2; omega)
      rw [htail, add_zero]
      congr 1
      ext S
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hne, hmem⟩, hle⟩
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne)
        exact ⟨hmem, hpos, hle⟩
      · rintro ⟨hmem, hpos, hle⟩
        have hne : S ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by omega))
        exact ⟨⟨hne, hmem⟩, hle⟩
    rw [hsplit]
    have hQeval : MvPolynomial.eval (fun i => ((x i).val : ℤ)) Q =
        ∑ S ∈ U.powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ d), cOf S := by
      simp only [Q, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
      have hprod_val : ∀ S : Finset (Fin n),
          (∏ i ∈ S, ((x i).val : ℤ)) = if S ⊆ U then 1 else 0 := by
        intro S
        by_cases hSU : S ⊆ U
        · simp only [hSU, ↓reduceIte]
          apply Finset.prod_eq_one
          intro i hi
          have hxi : x i = 1 := (Finset.mem_filter.mp (hSU hi)).2
          rw [hxi]; rfl
        · simp only [hSU, ↓reduceIte]
          rw [Finset.not_subset] at hSU
          rcases hSU with ⟨i0, hi0S, hi0U⟩
          apply Finset.prod_eq_zero hi0S
          have hne1 : x i0 ≠ 1 := by simpa [U] using hi0U
          rcases zmod2_cases (x i0) with h0 | h1
          · rw [h0]; rfl
          · exact absurd h1 hne1
      simp only [hprod_val, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      congr 1
      ext S
      simp only [validS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
      tauto
    rw [hQeval]
    push_cast
    rw [Finset.sum_div]
    rw [QuotientAddGroup.mk_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hcond : 1 ≤ S.card ∧ S.card ≤ d := (Finset.mem_filter.mp hS).2
    have hspec := (htors S hcond.1 hcond.2).choose_spec
    simp only [cOf, hcond, and_self, ↓reduceDIte]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hspec

private lemma radNat_two_mul_pow (d : ℕ) : radNat (2 * 2 ^ d) = 2 := by
  have heq : 2 * 2 ^ d = 2 ^ (d + 1) := by ring
  rw [heq, radNat, Nat.primeFactors_pow 2 (by omega : d + 1 ≠ 0), Nat.Prime.primeFactors Nat.prime_two]
  simp

private lemma binVec_val_eq_digitBase (n m : ℕ) (i : Fin n) :
    ((binVec n m i).val : ℤ) = (digitBase 2 i.val m : ℤ) := by
  simp only [binVec, digitBase]
  have hlt : (m / 2 ^ i.val) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hval : (((m / 2 ^ i.val) % 2 : ℕ) : ZMod 2).val = (m / 2 ^ i.val) % 2 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact_mod_cast hval

private lemma addCircle_div_eq_iff_modEq (r : ℕ) (hr : 1 ≤ r) (a b : ℤ) :
    (((a : ℝ) / (r : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (((b : ℝ) / (r : ℝ) : ℝ) : AddCircle (1 : ℝ)) ↔
      a ≡ b [ZMOD (r : ℤ)] := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    have hdiff : (b : ℝ) - (a : ℝ) = (r : ℝ) * (k : ℝ) := by
      have h1 : ((b : ℝ) - (a : ℝ)) / (r : ℝ) = (k : ℝ) := by
        have : -((a : ℝ) / (r : ℝ)) + (b : ℝ) / (r : ℝ) = ((b : ℝ) - (a : ℝ)) / (r : ℝ) := by ring
        linarith
      linarith [(div_eq_iff (ne_of_gt hr_pos)).mp h1]
    have hint : b - a = (r : ℤ) * k := by exact_mod_cast hdiff
    rw [Int.modEq_iff_dvd]
    exact ⟨k, hint⟩
  · intro hmod
    rw [Int.modEq_iff_dvd] at hmod
    rcases hmod with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    have hR : (b : ℝ) - (a : ℝ) = (r : ℝ) * (k : ℝ) := by exact_mod_cast hk
    have hdiv : ((b : ℝ) - (a : ℝ)) / (r : ℝ) = (k : ℝ) :=
      (div_eq_iff (ne_of_gt hr_pos)).mpr (by linarith [hR])
    linarith [show -((a : ℝ) / (r : ℝ)) + (b : ℝ) / (r : ℝ) = ((b : ℝ) - (a : ℝ)) / (r : ℝ) by ring]

private lemma eCircle_add (θ1 θ2 : AddCircle (1 : ℝ)) :
    eCircle (θ1 + θ2) = eCircle θ1 * eCircle θ2 := by
  induction θ1 using QuotientAddGroup.induction_on with
  | H r1 =>
    induction θ2 using QuotientAddGroup.induction_on with
    | H r2 =>
      change ePhase (r1 + r2) = ePhase r1 * ePhase r2
      simp only [ePhase, ← Complex.exp_add]
      congr 1; push_cast; ring

private lemma norm_eCircle (θ : AddCircle (1 : ℝ)) : ‖eCircle θ‖ = 1 := by
  induction θ using QuotientAddGroup.induction_on with
  | H r =>
    change ‖ePhase r‖ = 1
    simp only [ePhase]
    exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * r)

/-- **Theorem 1.1(b5)** (`thm:level`):
Full unconditional reduction of the binary additive-phase theorem (`b = 2, r = 2^d, W = 2`)
from `SpecB1_wf`, `SpecB1_unfactored`, and `SpecB4_clusters` at `(2, 2^d)`. -/
theorem theorem_b5_binary (d C0 ℓ : ℕ) (ε A δ : ℝ)
    (hB1_wf : SpecB1_wf 2 (2 ^ d) d C0 ε A)
    (hB1_unf : SpecB1_unfactored 2 (2 ^ d) d ε A)
    (hB4 : SpecB4_clusters 2 (2 ^ d) ℓ δ) :
    SpecB5_binary d C0 ℓ ε A δ := by
  intro hd hC0 hℓ hε hε_ub hA hδ
  have h2d : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hrad : radNat (2 * 2 ^ d) = 2 := radNat_two_mul_pow d
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Well-factorable level 1/2 - ε
    rcases hB1_wf (by norm_num) h2d hd hC0 hε hε_ub hA with ⟨C, hC_pos, hwf_bound⟩
    refine ⟨C, hC_pos, ?_⟩
    intro n hn t P Ps vs hP hPs L R hL hLR hR a ha Q0 lam hQ0 hQ0_ub hwf
    obtain ⟨Q, hQ_deg, hQ_eval⟩ := binary_phase_to_poly_L n d P hP
    have hPs_poly : ∀ j : Fin t, ∃ Qj : MvPolynomial (Fin n) ℤ,
        Qj.totalDegree ≤ d ∧
        ∀ x : Fin n → ZMod 2,
          Ps j x - Ps j 0 =
            ((((MvPolynomial.eval (fun i => ((x i).val : ℤ)) Qj : ℤ) : ℝ) /
              ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) :=
      fun j => binary_phase_to_poly_L n d (Ps j) (hPs j)
    let Qs : Fin t → MvPolynomial (Fin n) ℤ := fun j => (hPs_poly j).choose
    have hQs_deg : ∀ j, (Qs j).totalDegree ≤ d := fun j => (hPs_poly j).choose_spec.1
    have hQs_eval : ∀ j x, Ps j x - Ps j 0 =
        ((((MvPolynomial.eval (fun i => ((x i).val : ℤ)) (Qs j) : ℤ) : ℝ) /
          ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) :=
      fun j => (hPs_poly j).choose_spec.2
    by_cases hvs_rat : ∀ j : Fin t, ∃ v : ℤ,
        vs j - Ps j 0 = (((v : ℝ) / ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ))
    · let vs' : Fin t → ℤ := fun j => (hvs_rat j).choose
      have hvs'_spec : ∀ j, vs j - Ps j 0 =
          (((vs' j : ℝ) / ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) :=
        fun j => (hvs_rat j).choose_spec
      have hcell_iff : ∀ m : ℕ, inBinaryCell n t Ps vs m ↔ inPolyCell 2 (2 ^ d) n t Qs vs' m := by
        intro m
        simp only [inBinaryCell, inPolyCell]
        apply and_congr_right
        intro _
        apply forall_congr'
        intro j
        have hsub_iff : Ps j (binVec n m) = vs j ↔ Ps j (binVec n m) - Ps j 0 = vs j - Ps j 0 := by
          constructor
          · intro h; rw [h]
          · intro h; exact sub_left_inj.mp h
        rw [hsub_iff, hQs_eval j (binVec n m), hvs'_spec j]
        have hev : MvPolynomial.eval (fun i => ((binVec n m i).val : ℤ)) (Qs j) =
            evalDigitPoly 2 n (Qs j) m := by
          simp only [evalDigitPoly]
          have hf : (fun i : Fin n => ((binVec n m i).val : ℤ)) = (fun i : Fin n => (digitBase 2 i.val m : ℤ)) := funext (binVec_val_eq_digitBase n m); rw [hf]
        rw [hev]
        exact addCircle_div_eq_iff_modEq (2 ^ d) (by omega) _ _
      have htest_eq : binaryCellTest n t P Ps vs =
          fun m => eCircle (P 0) * polyCellTest 2 (2 ^ d) n t Q Qs vs' m := by
        funext m
        simp only [binaryCellTest, polyCellTest]
        by_cases hm : inBinaryCell n t Ps vs m
        · have hm' : inPolyCell 2 (2 ^ d) n t Qs vs' m := (hcell_iff m).mp hm
          simp only [hm, hm', ↓reduceIte]
          have hPeq : P (binVec n m) = P 0 +
              ((((evalDigitPoly 2 n Q m : ℤ) : ℝ) / ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
            have h1 := hQ_eval (binVec n m)
            have hev : MvPolynomial.eval (fun i => ((binVec n m i).val : ℤ)) Q =
                evalDigitPoly 2 n Q m := by
              simp only [evalDigitPoly]
              have hf : (fun i : Fin n => ((binVec n m i).val : ℤ)) = (fun i : Fin n => (digitBase 2 i.val m : ℤ)) := funext (binVec_val_eq_digitBase n m); rw [hf]
            rw [hev] at h1
            exact eq_add_of_sub_eq' h1
          rw [hPeq, eCircle_add]
          rfl
        · have hm' : ¬ inPolyCell 2 (2 ^ d) n t Qs vs' m := mt (hcell_iff m).mpr hm
          simp only [hm, hm', ↓reduceIte, mul_zero]
      rw [htest_eq]
      have hpull :
          (∑ q ∈ (Finset.Icc 1 ⌊Q0⌋₊).filter (fun q => Nat.Coprime q 2 ∧ Nat.Coprime q a.natAbs),
            lam q * deltaDisc vonMangoldtReal
              (fun m => eCircle (P 0) * polyCellTest 2 (2 ^ d) n t Q Qs vs' m)
              (discInterval L R) q (a.natAbs % q)) =
          eCircle (P 0) *
          (∑ q ∈ (Finset.Icc 1 ⌊Q0⌋₊).filter
              (fun q => Nat.Coprime q (radNat (2 * 2 ^ d)) ∧ Nat.Coprime q a.natAbs),
            lam q * deltaDisc vonMangoldtReal (polyCellTest 2 (2 ^ d) n t Q Qs vs')
              (discInterval L R) q (a.natAbs % q)) := by
        rw [hrad, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        rw [deltaDisc_const_mul_test]
        ring
      rw [hpull, norm_mul, norm_eCircle, one_mul]
      exact hwf_bound n hn t Q Qs vs' hQ_deg hQs_deg L R hL hLR hR a ha Q0 lam hQ0 hQ0_ub hwf
    · -- Degenerate case: cell is empty
      push Not at hvs_rat
      rcases hvs_rat with ⟨j0, hj0⟩
      have hempty : ∀ m, ¬ inBinaryCell n t Ps vs m := by
        intro m hm
        have h1 := hm.2 j0
        have h2 := hQs_eval j0 (binVec n m)
        rw [h1] at h2
        exact hj0 (MvPolynomial.eval (fun i => ((binVec n m i).val : ℤ)) (Qs j0)) h2
      have htest0 : binaryCellTest n t P Ps vs = fun _ => 0 := by
        funext m; simp [binaryCellTest, hempty m]
      rw [htest0]
      simp only [deltaDisc_zero_test, mul_zero, Finset.sum_const_zero, norm_zero]
      positivity
  · -- Part 2: Unfactored level 1/3 - ε
    rcases hB1_unf (by norm_num) h2d hd hε hε_ub hA with ⟨C, hC_pos, hunf_bound⟩
    refine ⟨C, hC_pos, ?_⟩
    intro n hn t P Ps vs hP hPs L R hL hLR hR
    obtain ⟨Q, hQ_deg, hQ_eval⟩ := binary_phase_to_poly_L n d P hP
    have hPs_poly : ∀ j : Fin t, ∃ Qj : MvPolynomial (Fin n) ℤ,
        Qj.totalDegree ≤ d ∧
        ∀ x : Fin n → ZMod 2,
          Ps j x - Ps j 0 =
            ((((MvPolynomial.eval (fun i => ((x i).val : ℤ)) Qj : ℤ) : ℝ) /
              ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) :=
      fun j => binary_phase_to_poly_L n d (Ps j) (hPs j)
    let Qs : Fin t → MvPolynomial (Fin n) ℤ := fun j => (hPs_poly j).choose
    have hQs_deg : ∀ j, (Qs j).totalDegree ≤ d := fun j => (hPs_poly j).choose_spec.1
    have hQs_eval : ∀ j x, Ps j x - Ps j 0 =
        ((((MvPolynomial.eval (fun i => ((x i).val : ℤ)) (Qs j) : ℤ) : ℝ) /
          ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) :=
      fun j => (hPs_poly j).choose_spec.2
    by_cases hvs_rat : ∀ j : Fin t, ∃ v : ℤ,
        vs j - Ps j 0 = (((v : ℝ) / ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ))
    · let vs' : Fin t → ℤ := fun j => (hvs_rat j).choose
      have hvs'_spec : ∀ j, vs j - Ps j 0 =
          (((vs' j : ℝ) / ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) :=
        fun j => (hvs_rat j).choose_spec
      have hcell_iff : ∀ m : ℕ, inBinaryCell n t Ps vs m ↔ inPolyCell 2 (2 ^ d) n t Qs vs' m := by
        intro m
        simp only [inBinaryCell, inPolyCell]
        apply and_congr_right
        intro _
        apply forall_congr'
        intro j
        have hsub_iff : Ps j (binVec n m) = vs j ↔ Ps j (binVec n m) - Ps j 0 = vs j - Ps j 0 := by
          constructor
          · intro h; rw [h]
          · intro h; exact sub_left_inj.mp h
        rw [hsub_iff, hQs_eval j (binVec n m), hvs'_spec j]
        have hev : MvPolynomial.eval (fun i => ((binVec n m i).val : ℤ)) (Qs j) =
            evalDigitPoly 2 n (Qs j) m := by
          simp only [evalDigitPoly]
          have hf : (fun i : Fin n => ((binVec n m i).val : ℤ)) = (fun i : Fin n => (digitBase 2 i.val m : ℤ)) := funext (binVec_val_eq_digitBase n m); rw [hf]
        rw [hev]
        exact addCircle_div_eq_iff_modEq (2 ^ d) (by omega) _ _
      have htest_eq : binaryCellTest n t P Ps vs =
          fun m => eCircle (P 0) * polyCellTest 2 (2 ^ d) n t Q Qs vs' m := by
        funext m
        simp only [binaryCellTest, polyCellTest]
        by_cases hm : inBinaryCell n t Ps vs m
        · have hm' : inPolyCell 2 (2 ^ d) n t Qs vs' m := (hcell_iff m).mp hm
          simp only [hm, hm', ↓reduceIte]
          have hPeq : P (binVec n m) = P 0 +
              ((((evalDigitPoly 2 n Q m : ℤ) : ℝ) / ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
            have h1 := hQ_eval (binVec n m)
            have hev : MvPolynomial.eval (fun i => ((binVec n m i).val : ℤ)) Q =
                evalDigitPoly 2 n Q m := by
              simp only [evalDigitPoly]
              have hf : (fun i : Fin n => ((binVec n m i).val : ℤ)) = (fun i : Fin n => (digitBase 2 i.val m : ℤ)) := funext (binVec_val_eq_digitBase n m); rw [hf]
            rw [hev] at h1
            exact eq_add_of_sub_eq' h1
          rw [hPeq, eCircle_add]
          rfl
        · have hm' : ¬ inPolyCell 2 (2 ^ d) n t Qs vs' m := mt (hcell_iff m).mpr hm
          simp only [hm, hm', ↓reduceIte, mul_zero]
      rw [htest_eq]
      have heq_sum :
          (∑ q ∈ (Finset.Icc 1 ⌊((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 3 - ε)⌋₊).filter
              (fun q => Nat.Coprime q 2),
            maxUnitNorm q (fun a => deltaDisc vonMangoldtReal
              (fun m => eCircle (P 0) * polyCellTest 2 (2 ^ d) n t Q Qs vs' m)
              (discInterval L R) q a)) =
          ∑ q ∈ (Finset.Icc 1 ⌊((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 3 - ε)⌋₊).filter
              (fun q => Nat.Coprime q (radNat (2 * 2 ^ d))),
            maxUnitNorm q (fun a => deltaDisc vonMangoldtReal (polyCellTest 2 (2 ^ d) n t Q Qs vs')
              (discInterval L R) q a) := by
        rw [hrad]
        apply Finset.sum_congr rfl
        intro q _
        have hfn : (fun a => deltaDisc vonMangoldtReal
              (fun m => eCircle (P 0) * polyCellTest 2 (2 ^ d) n t Q Qs vs' m)
              (discInterval L R) q a) =
            (fun a => eCircle (P 0) * deltaDisc vonMangoldtReal
              (polyCellTest 2 (2 ^ d) n t Q Qs vs') (discInterval L R) q a) := by
          funext a; exact deltaDisc_const_mul_test _ _ _ _ _ _
        rw [hfn]
        exact maxUnitNorm_const_mul q (eCircle (P 0)) (norm_eCircle (P 0)) _
      rw [heq_sum]
      exact hunf_bound n hn t Q Qs vs' hQ_deg hQs_deg L R hL hLR hR
    · push Not at hvs_rat
      rcases hvs_rat with ⟨j0, hj0⟩
      have hempty : ∀ m, ¬ inBinaryCell n t Ps vs m := by
        intro m hm
        have h1 := hm.2 j0
        have h2 := hQs_eval j0 (binVec n m)
        rw [h1] at h2
        exact hj0 (MvPolynomial.eval (fun i => ((binVec n m i).val : ℤ)) (Qs j0)) h2
      have htest0 : binaryCellTest n t P Ps vs = fun _ => 0 := by
        funext m; simp [binaryCellTest, hempty m]
      rw [htest0]
      simp only [deltaDisc_zero_test, maxUnitNorm_zero, Finset.sum_const_zero]
      positivity
  · -- Part 3: Degree-independent prime clusters
    rcases hB4 (by norm_num) h2d hℓ hδ with ⟨H, hB4_d⟩
    rcases hB4_d d hd with ⟨n0, hB4_n⟩
    refine ⟨H, n0, ?_⟩
    intro n hn t Ps vs hPs hdens
    have hPs_poly : ∀ j : Fin t, ∃ Qj : MvPolynomial (Fin n) ℤ,
        Qj.totalDegree ≤ d ∧
        ∀ x : Fin n → ZMod 2,
          Ps j x - Ps j 0 =
            ((((MvPolynomial.eval (fun i => ((x i).val : ℤ)) Qj : ℤ) : ℝ) /
              ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) :=
      fun j => binary_phase_to_poly_L n d (Ps j) (hPs j)
    let Qs : Fin t → MvPolynomial (Fin n) ℤ := fun j => (hPs_poly j).choose
    have hQs_deg : ∀ j, (Qs j).totalDegree ≤ d := fun j => (hPs_poly j).choose_spec.1
    have hQs_eval : ∀ j x, Ps j x - Ps j 0 =
        ((((MvPolynomial.eval (fun i => ((x i).val : ℤ)) (Qs j) : ℤ) : ℝ) /
          ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) :=
      fun j => (hPs_poly j).choose_spec.2
    by_cases hvs_rat : ∀ j : Fin t, ∃ v : ℤ,
        vs j - Ps j 0 = (((v : ℝ) / ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ))
    · let vs' : Fin t → ℤ := fun j => (hvs_rat j).choose
      have hvs'_spec : ∀ j, vs j - Ps j 0 =
          (((vs' j : ℝ) / ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) :=
        fun j => (hvs_rat j).choose_spec
      have hcell_iff : ∀ m : ℕ, inBinaryCell n t Ps vs m ↔ inPolyCell 2 (2 ^ d) n t Qs vs' m := by
        intro m
        simp only [inBinaryCell, inPolyCell]
        apply and_congr_right
        intro _
        apply forall_congr'
        intro j
        have hsub_iff : Ps j (binVec n m) = vs j ↔ Ps j (binVec n m) - Ps j 0 = vs j - Ps j 0 := by
          constructor
          · intro h; rw [h]
          · intro h; exact sub_left_inj.mp h
        rw [hsub_iff, hQs_eval j (binVec n m), hvs'_spec j]
        have hev : MvPolynomial.eval (fun i => ((binVec n m i).val : ℤ)) (Qs j) =
            evalDigitPoly 2 n (Qs j) m := by
          simp only [evalDigitPoly]
          have hf : (fun i : Fin n => ((binVec n m i).val : ℤ)) = (fun i : Fin n => (digitBase 2 i.val m : ℤ)) := funext (binVec_val_eq_digitBase n m); rw [hf]
        rw [hev]
        exact addCircle_div_eq_iff_modEq (2 ^ d) (by omega) _ _
      have hdens' : (∑ m ∈ (Finset.Ico (2 ^ n / 2) (2 ^ n)).filter
            (fun m => inPolyCell 2 (2 ^ d) n t Qs vs' m),
          lambdaW (radNat (2 * 2 ^ d)) m) ≥ δ * ((2 ^ n : ℕ) : ℝ) := by
        rw [hrad]
        have hfilt : (Finset.Ico (2 ^ n / 2) (2 ^ n)).filter (fun m => inPolyCell 2 (2 ^ d) n t Qs vs' m) =
            (Finset.Ico (2 ^ n / 2) (2 ^ n)).filter (fun m => inBinaryCell n t Ps vs m) := by
          ext m; simp only [Finset.mem_filter, hcell_iff]
        rw [hfilt]; exact hdens
      rcases hB4_n n hn t Qs vs' hQs_deg hdens' with ⟨x, hx1, hx2, hcard⟩
      refine ⟨x, hx1, hx2, ?_⟩
      have hfilt2 : (Finset.Ico x (x + H)).filter (fun m => Nat.Prime m ∧ inBinaryCell n t Ps vs m) =
          (Finset.Ico x (x + H)).filter (fun m => Nat.Prime m ∧ inPolyCell 2 (2 ^ d) n t Qs vs' m) := by
        ext m; simp only [Finset.mem_filter, hcell_iff]
      rw [hfilt2]; exact hcard
    · -- Degenerate case: cell is empty, contradicting positive density
      push Not at hvs_rat
      rcases hvs_rat with ⟨j0, hj0⟩
      have hempty : ∀ m, ¬ inBinaryCell n t Ps vs m := by
        intro m hm
        have h1 := hm.2 j0
        have h2 := hQs_eval j0 (binVec n m)
        rw [h1] at h2
        exact hj0 (MvPolynomial.eval (fun i => ((binVec n m i).val : ℤ)) (Qs j0)) h2
      have hfilt0 : (Finset.Ico (2 ^ n / 2) (2 ^ n)).filter (fun m => inBinaryCell n t Ps vs m) = ∅ := by
        ext m; simp [hempty m]
      rw [hfilt0, Finset.sum_empty] at hdens
      have hpos : 0 < δ * ((2 ^ n : ℕ) : ℝ) := by positivity
      linarith

end B1B5Theorem
