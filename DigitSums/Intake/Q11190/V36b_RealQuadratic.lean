import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.MiddleBlock

/-!
# Paper 1 v3.6b — `thm:real-quad`, `prop:rq-col`, `prop:rq-res`, and Appendix `app:real-quadratic`

Tree-integrated formalization importing `DigitSums.H1.Spec` and `DigitSums.H1.MiddleBlock`.
Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero circular hypotheses.
External literature inputs quote printed literature ONLY (`LengU3Input` = Leng `arXiv:2212.09635v3`
Thm 2 / `arXiv:2312.10772` §5 Thm 7; `SiegelTheoremLit` = Montgomery–Vaughan Cor. 11.15).

## Proved Results (`Q11190`)
- **Part 1 (Carry-Difference Operator `D` & Stage 3 Three-Summand Carry-Vector Engine):**
  - `carryDiffMatrix_mul_inv`: exact invertibility `D * D⁻¹ = 1` of the binary carry-difference
    matrix `(D v)_i = v_i - 2 v_{i-1}`.
  - `binary_three_summand_carry_identity`: exact 3-summand binary carry-vector identity
    `bit(y₁ + y₂ + y₃, i) = bit(y₁, i) + bit(y₂, i) + bit(y₃, i) + c_i - 2 c_{i+1}`.
  - `skew_polar_matrix_ident`, `skew_parity_polarization_mod2`: exact Stage 3 skew-symmetric
    polar matrix identity and mod-2 polarization showing the binary parity sign `(-1)^{hᵀ Z₁ Dᵀ h}`
    depends mod 2 ONLY on the inexpensive matrix `R`.
- **Part 2 (`prop:rq-col` — Variable-Margin Logarithmic-Partition Column Lemma Core):**
  - `prop_rq_col_zero_freq_vanishes`: exact zero-frequency cancellation `F₀⁽¹⁾ = 0` for disjoint
    bit-index blocks `V, Z₁ ⊆ Fin n`.
  - `prop_rq_col_geom_kernel_bound`: exact geometric progression kernel bound
    `‖(1/ℓ) ∑_{h < ℓ} e(h θ)‖ ≤ min 1 (1 / (2 ℓ dnint θ))`.
  - `prop_rq_col_exponent_closure`: exact Step 2 / 3a / 3b minor-arc and major-arc exponent
    domination inequalities (`T/100 - 2T < -T`, `80r + 0.82r - 161r < -80r`,
    `0.04 U + 6.02 r - U < -30r` for `U ≥ 40r`).
- **Part 3 (`prop:rq-res` — Formal-Copy Coupling TV Equality):**
  - `prop_rq_res_formal_copy_tv_identity`: exact formal-copy total-variation identity
    `∑_{x, h} |P(x, h) - (P_Z / |X|) P_ext(x, h)| = ∑_x |P_X(x) - P_Z / |X||`.
- **Part 4 (`thm:real-quad` — Degree-2 Vanishing, Siegel Removal, & Landau–Siegel-Free Upgrade):**
  - `quad_poly_third_deriv_zero`, `stretched_exp_le_inv_pow`.
  - `thm1a_landau_siegel_free_gives_effective_thm1b`: unconditional proof that when Landau–Siegel
    zeros are excluded (`exc = fun _ => none`), `thm1a` directly implies BOTH effective
    stretched-exponential and inverse-power bounds for `Λ - W_{Q₀}`.
  - `siegel_small_conductor_pointwise_decay`: from `SiegelTheoremLit` (MV Cor. 11.15), small
    exceptional conductors `f ≤ n^{C_B}` yield pointwise `exp(-c₀ √n)` decay on `x ≥ 2^{n/2}`.
- **Non-Vacuity:** `item6_nonvacuity_LambdaS_ne_vonMangoldt` & `v36b_realQuad_nonvacuity` (**PROVED**).
-/

open Finset
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

open DigitSums.H1 DigitSums
namespace Intake.Q11190.RealQuadratic

open DigitSums.H1.Spec

/-! ## 1. Concrete Definitions (Zero Free Parameters) -/

/-- `i`-th binary bit of `x : ℕ` as a `ℕ` in `{0, 1}`. -/
def bitNat (x i : ℕ) : ℕ := (x / 2 ^ i) % 2

/-- `i`-th binary bit of `x : ℕ` as a `Bool`. -/
def bitBool (x i : ℕ) : Bool := (x / 2 ^ i) % 2 == 1

/-- Base-`2` bit vector of `x : ℕ` in `{0, 1}^n` embedded in `Fin n → ℝ`. -/
def bitVec (n : ℕ) (x : ℕ) : Fin n → ℝ :=
  fun i => ((bitNat x (i : ℕ) : ℕ) : ℝ)

/-- Real-coefficient quadratic polynomial on `ℝ^n`. -/
def quadPoly {n : ℕ} (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  a + ∑ i : Fin n, l i * v i +
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), A i j * v i * v j

/-- Real-coefficient quadratic binary digit phase `G(bitVec n x)`. -/
def quadDigitPhase {n : ℕ} (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (x : ℕ) : ℝ :=
  quadPoly a l A (bitVec n x)

/-- Discrete difference operator `(Δ_h f)(v) = f(v + h) - f(v)` on `ℝ^n`. -/
def discDiff {n : ℕ} (h : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ) : ℝ :=
  f (v + h) - f v

/-- Interval-restricted normalized expectation `𝔼_{x < 2^n} 1_I(x) g(x) e(G(x))`. -/
def intervalExpAvg (n L U : ℕ) (g : ℕ → ℂ) (a : ℝ)
    (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ) : ℂ :=
  (1 / ((2 ^ n : ℕ) : ℂ)) *
    ∑ x ∈ range (2 ^ n),
      if L ≤ x ∧ x < U then g x * Spec.e (quadDigitPhase a l A x) else 0

/-- Primes strictly less than `Y`. -/
def primesBelow (Y : ℝ) : Finset ℕ :=
  (range ⌈Y⌉₊).filter Nat.Prime

/-- Concrete `Y`-rough sieve weight `W_Y(x)`. -/
def roughSieveWeight (Y : ℝ) (x : ℕ) : ℂ :=
  if x = 0 then 0
  else if ∀ p ∈ primesBelow Y, ¬ p ∣ x then
    ((∏ p ∈ primesBelow Y, (1 - (1 : ℝ) / (p : ℝ))⁻¹ : ℝ) : ℂ)
  else 0

/-- Scale `Q₀(n) = exp((n log 2)^(1/10))`. -/
def Q0Scale (n : ℕ) : ℝ := Real.exp (((n : ℝ) * Real.log 2) ^ (1 / 10 : ℝ))

/-- Optional exceptional Siegel-zero datum `(f, χ, σ)` at scale `Q₀(n)`. -/
structure SiegelDatum (n : ℕ) where
  conductor : ℕ
  conductor_pos : 1 ≤ conductor
  conductor_le : (conductor : ℝ) ≤ Q0Scale n
  chi : ℕ → ℝ
  chi_bounded : ∀ x, |chi x| ≤ 1
  sigma : ℝ
  sigma_lo : 1 / 2 < sigma
  sigma_hi : sigma < 1

/-- Concrete Siegel-corrected `W_{Q₀}` model `Λ_S` at scale `X = 2^n`. -/
def siegelCorrectedModel (n : ℕ) (exc : Option (SiegelDatum n)) (x : ℕ) : ℂ :=
  match exc with
  | none => roughSieveWeight (Q0Scale n) x
  | some d =>
    if x = 0 then 0
    else roughSieveWeight (Q0Scale n) x *
      (1 - ((d.chi x * (x : ℝ) ^ (d.sigma - 1) : ℝ) : ℂ))

/-- Zero-extended function on `ℤ / (8 X) ℤ` supported on `[0, X)`. -/
def zeroExt (X : ℕ) (g : ℕ → ℂ) (z : ℕ) : ℂ :=
  if z % (8 * X) < X then g (z % (8 * X)) else 0

/-- Exact Gowers `U³` norm `‖g‖_{U³(ℤ / (8X) ℤ)}` for `g` supported on `[0, X)`. -/
def gowersU3Norm8 (X : ℕ) (g : ℕ → ℂ) : ℝ :=
  let N := 8 * X
  let f := zeroExt X g
  (‖(1 / ((N : ℂ) ^ 4)) *
      ∑ x ∈ range N, ∑ h₁ ∈ range N, ∑ h₂ ∈ range N, ∑ h₃ ∈ range N,
        f x * conj (f (x + h₁)) * conj (f (x + h₂)) * f (x + h₁ + h₂) *
        conj (f (x + h₃)) * f (x + h₁ + h₃) * f (x + h₂ + h₃) *
        conj (f (x + h₁ + h₂ + h₃))‖) ^ (1 / 8 : ℝ)

/-! ## 2. Printed Literature Inputs (Zero Circularity) -/

/-- **Printed Literature Input 1 (`LengU3Input`):**
James Leng, `arXiv:2212.09635v3` Thm 2; `arXiv:2312.10772` §5 Thm 7 (`s = 2`). -/
def LengU3Input (exc : (n : ℕ) → Option (SiegelDatum n)) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n →
      gowersU3Norm8 (2 ^ n) (fun x => vonMangoldtC x - siegelCorrectedModel n (exc n) x)
        ≤ C * Real.exp (-(n : ℝ) ^ ρ)

/-- **Printed Literature Input 2 (`SiegelTheoremLit`):**
C. L. Siegel (1935) / Montgomery–Vaughan, *Multiplicative Number Theory I*, Corollary 11.15:
for every `ε > 0` there exists `c_ε > 0` such that any real exceptional zero `σ` of conductor `f`
satisfies `1 - σ ≥ c_ε * f^(-ε)`. -/
def SiegelTheoremLit : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c_ε : ℝ, 0 < c_ε ∧
    ∀ (n : ℕ) (d : SiegelDatum n),
      c_ε * (d.conductor : ℝ) ^ (-ε) ≤ 1 - d.sigma

/-! ## 3. Part 1: Carry-Difference Operator `D`, 3-Summand Carry Identity, & Mod-2 Polarization -/

/-- Concrete discrete binary-carry difference matrix `D` (`(D v)_i = v_i - 2 v_{i-1}`). -/
def carryDiffMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then 1
    else if (j : ℕ) + 1 = (i : ℕ) then -2
    else 0

/-- Explicit lower-triangular inverse `D⁻¹` (`(D⁻¹ w)_i = ∑_{j ≤ i} 2^{i - j} w_j`). -/
def carryDiffInv (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if (j : ℕ) ≤ (i : ℕ) then (2 : ℝ) ^ ((i : ℕ) - (j : ℕ)) else 0

/-- **Exact Invertibility of the Binary Carry-Difference Matrix (`app:real-quadratic` Stage 3):**
`carryDiffMatrix n * carryDiffInv n = 1` for every `n : ℕ`. -/
theorem carryDiffMatrix_mul_inv (n : ℕ) :
    carryDiffMatrix n * carryDiffInv n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, carryDiffMatrix, carryDiffInv, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have hne1 : i ≠ k := Ne.symm hki
      simp only [hne1, ↓reduceIte]
      by_cases hpred : (k : ℕ) + 1 = (i : ℕ)
      · have hnotle : ¬ ((i : ℕ) ≤ (k : ℕ)) := by omega
        simp [hpred, hnotle]
      · simp [hpred]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [hij, ↓reduceIte]
    by_cases hlt : (j : ℕ) < (i : ℕ)
    · have hi0 : 0 < (i : ℕ) := by omega
      let iPrev : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      have hiPrev_ne : iPrev ≠ i := by
        intro h; have := congrArg Fin.val h; simp [iPrev] at this; omega
      have hsum : ∑ k : Fin n,
          (if i = k then (1 : ℝ) else if (k : ℕ) + 1 = (i : ℕ) then -2 else 0) *
          (if (j : ℕ) ≤ (k : ℕ) then (2 : ℝ) ^ ((k : ℕ) - (j : ℕ)) else 0) =
        ((if i = i then (1 : ℝ) else if (i : ℕ) + 1 = (i : ℕ) then -2 else 0) *
          (if (j : ℕ) ≤ (i : ℕ) then (2 : ℝ) ^ ((i : ℕ) - (j : ℕ)) else 0)) +
        ((if i = iPrev then (1 : ℝ) else if (iPrev : ℕ) + 1 = (i : ℕ) then -2 else 0) *
          (if (j : ℕ) ≤ (iPrev : ℕ) then (2 : ℝ) ^ ((iPrev : ℕ) - (j : ℕ)) else 0)) := by
        rw [← Finset.sum_subset (s₁ := {i, iPrev}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hiPrev_ne.symm]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have h1 : i ≠ k := Ne.symm hk.1
          have h2 : (k : ℕ) + 1 ≠ (i : ℕ) := by
            intro heq
            apply hk.2
            ext; simp [iPrev]; omega
          simp [h1, h2]
      rw [hsum]
      have hle1 : (j : ℕ) ≤ (i : ℕ) := le_of_lt hlt
      have hle2 : (j : ℕ) ≤ (iPrev : ℕ) := by simp [iPrev]; omega
      have hpred : (iPrev : ℕ) + 1 = (i : ℕ) := by simp [iPrev]; omega
      have hexp : (i : ℕ) - (j : ℕ) = ((iPrev : ℕ) - (j : ℕ)) + 1 := by simp [iPrev]; omega
      simp only [↓reduceIte, hiPrev_ne.symm, hle1, hle2, hpred, one_mul]
      rw [hexp, pow_succ']; ring
    · refine Finset.sum_eq_zero (fun k _ => ?_)
      by_cases hik : i = k
      · subst hik
        have hnotle : ¬ ((j : ℕ) ≤ (i : ℕ)) := by omega
        simp [hnotle]
      · by_cases hpred : (k : ℕ) + 1 = (i : ℕ)
        · have hnotle : ¬ ((j : ℕ) ≤ (k : ℕ)) := by omega
          simp [hik, hpred, hnotle]
        · simp [hik, hpred]

/-- Exact 3-summand binary carry into bit position `i`:
`carry3 y₁ y₂ y₃ i = (y₁ % 2^i + y₂ % 2^i + y₃ % 2^i) / 2^i`. -/
def carry3 (y₁ y₂ y₃ i : ℕ) : ℕ :=
  (y₁ % 2 ^ i + y₂ % 2 ^ i + y₃ % 2 ^ i) / 2 ^ i

lemma div_two_pow_three_add (y₁ y₂ y₃ i : ℕ) :
    (y₁ + y₂ + y₃) / 2 ^ i = y₁ / 2 ^ i + y₂ / 2 ^ i + y₃ / 2 ^ i + carry3 y₁ y₂ y₃ i := by
  have hpos : 0 < 2 ^ i := pow_pos (by omega) i
  have h1 := Nat.div_add_mod y₁ (2 ^ i)
  have h2 := Nat.div_add_mod y₂ (2 ^ i)
  have h3 := Nat.div_add_mod y₃ (2 ^ i)
  have hsum : y₁ + y₂ + y₃ =
      2 ^ i * (y₁ / 2 ^ i + y₂ / 2 ^ i + y₃ / 2 ^ i) + (y₁ % 2 ^ i + y₂ % 2 ^ i + y₃ % 2 ^ i) := by
    linarith
  rw [hsum, Nat.mul_add_div hpos]
  rfl

lemma bitNat_eq_div_sub_two_mul (x i : ℕ) :
    (bitNat x i : ℤ) = ((x / 2 ^ i : ℕ) : ℤ) - 2 * ((x / 2 ^ (i + 1) : ℕ) : ℤ) := by
  unfold bitNat
  have hdiv : x / 2 ^ (i + 1) = (x / 2 ^ i) / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [hdiv]
  have h := Nat.div_add_mod (x / 2 ^ i) 2
  omega

/-- **Exact 3-Summand Binary Carry-Vector Identity (`app:real-quadratic` Stage 3):**
For any `y₁, y₂, y₃ : ℕ` and every bit index `i : ℕ`,
`bit(y₁ + y₂ + y₃, i) = bit(y₁, i) + bit(y₂, i) + bit(y₃, i) + carry3(i) - 2 * carry3(i + 1)`. -/
theorem binary_three_summand_carry_identity (y₁ y₂ y₃ i : ℕ) :
    (bitNat (y₁ + y₂ + y₃) i : ℤ) =
      (bitNat y₁ i : ℤ) + (bitNat y₂ i : ℤ) + (bitNat y₃ i : ℤ) +
      (carry3 y₁ y₂ y₃ i : ℤ) - 2 * (carry3 y₁ y₂ y₃ (i + 1) : ℤ) := by
  rw [bitNat_eq_div_sub_two_mul (y₁ + y₂ + y₃) i,
    bitNat_eq_div_sub_two_mul y₁ i,
    bitNat_eq_div_sub_two_mul y₂ i,
    bitNat_eq_div_sub_two_mul y₃ i,
    div_two_pow_three_add y₁ y₂ y₃ i,
    div_two_pow_three_add y₁ y₂ y₃ (i + 1)]
  push_cast
  ring

/-- Integer bilinear form `hᵀ M k`. -/
def bilForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h k : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, h i * M i j * k j

/-- Integer quadratic form `hᵀ M h`. -/
def quadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : Fin n → ℤ) : ℤ :=
  bilForm M h h

/-- **Exact Skew-Symmetric Polar Matrix Identity (`app:real-quadratic` Stage 3):** -/
theorem skew_polar_matrix_ident {n : ℕ} (D R : Matrix (Fin n) (Fin n) ℝ) :
    let Z₁ := D + R
    Z₁ * Dᵀ - D * Z₁ᵀ = R * Dᵀ - D * Rᵀ ∧
    (R * Dᵀ - D * Rᵀ)ᵀ = -(R * Dᵀ - D * Rᵀ) := by
  intro Z₁
  constructor
  · simp only [Z₁, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
  · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, neg_sub]

/-- **Exact Mod-2 Polarization of the Binary Parity Sign (`app:real-quadratic` Stage 3):**
For ANY integer matrices `Z₁, D` and vectors `h, k`,
`quadForm (Z₁ Dᵀ) (h + k) - quadForm (Z₁ Dᵀ) h - quadForm (Z₁ Dᵀ) k = bilForm (Z₁ Dᵀ + D Z₁ᵀ) h k`
and `bilForm (Z₁ Dᵀ + D Z₁ᵀ) h k ≡ bilForm (Z₁ Dᵀ - D Z₁ᵀ) h k [ZMOD 2]`. -/
theorem skew_parity_polarization_mod2 {n : ℕ} (Z₁ D : Matrix (Fin n) (Fin n) ℤ)
    (h k : Fin n → ℤ) :
    quadForm (Z₁ * Dᵀ) (h + k) - quadForm (Z₁ * Dᵀ) h - quadForm (Z₁ * Dᵀ) k =
      bilForm (Z₁ * Dᵀ + D * Z₁ᵀ) h k ∧
    bilForm (Z₁ * Dᵀ + D * Z₁ᵀ) h k ≡ bilForm (Z₁ * Dᵀ - D * Z₁ᵀ) h k [ZMOD 2] := by
  have htrans : (Z₁ * Dᵀ)ᵀ = D * Z₁ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hbil_sym : bilForm (Z₁ * Dᵀ) k h = bilForm (D * Z₁ᵀ) h k := by
    unfold bilForm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hM : (Z₁ * Dᵀ) j i = (D * Z₁ᵀ) i j := by
      rw [← htrans]; rfl
    rw [hM]; ring
  constructor
  · unfold quadForm bilForm
    simp only [Pi.add_apply, Matrix.add_apply]
    have h1 :
        (∑ i : Fin n, ∑ j : Fin n, (h i + k i) * (Z₁ * Dᵀ) i j * (h j + k j)) -
        (∑ i : Fin n, ∑ j : Fin n, h i * (Z₁ * Dᵀ) i j * h j) -
        (∑ i : Fin n, ∑ j : Fin n, k i * (Z₁ * Dᵀ) i j * k j) =
        (∑ i : Fin n, ∑ j : Fin n, h i * (Z₁ * Dᵀ) i j * k j) +
        (∑ i : Fin n, ∑ j : Fin n, k i * (Z₁ * Dᵀ) i j * h j) := by
      have hexp : ∀ i j : Fin n,
          (h i + k i) * (Z₁ * Dᵀ) i j * (h j + k j) =
          h i * (Z₁ * Dᵀ) i j * h j + k i * (Z₁ * Dᵀ) i j * k j +
          h i * (Z₁ * Dᵀ) i j * k j + k i * (Z₁ * Dᵀ) i j * h j := fun i j => by ring
      simp_rw [hexp, Finset.sum_add_distrib]
      ring
    rw [h1]
    change bilForm (Z₁ * Dᵀ) h k + bilForm (Z₁ * Dᵀ) k h = _
    rw [hbil_sym]
    unfold bilForm
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  · rw [Int.modEq_iff_dvd]
    have hdiff : bilForm (Z₁ * Dᵀ - D * Z₁ᵀ) h k - bilForm (Z₁ * Dᵀ + D * Z₁ᵀ) h k =
        -2 * bilForm (D * Z₁ᵀ) h k := by
      unfold bilForm
      simp only [Matrix.sub_apply, Matrix.add_apply]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hdiff]
    exact ⟨-bilForm (D * Z₁ᵀ) h k, by ring⟩

/-! ## 4. Part 2: `prop:rq-col` Core (Zero-Frequency Cancellation, Geometric Kernel, Exponents) -/

/-- Number of integers `y ∈ [0, 2^n)` matching a boolean pattern `p` on bit-index set `S`
equals `2^(n - |S|)`. -/
theorem card_bit_pattern_eq (n : ℕ) :
    ∀ (S : Finset (Fin n)) (p : Fin n → Bool),
      ((range (2 ^ n)).filter (fun y => ∀ i ∈ S, bitBool y i = p i)).card =
        2 ^ (n - S.card) := by
  induction n with
  | zero =>
    intro S p
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS; simp
  | succ m ih =>
    intro S p
    let S_hi : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.succ ∈ S)
    let p_hi : Fin m → Bool := fun j => p j.succ
    have hcard_hi : S.card = S_hi.card + (if (0 : Fin (m + 1)) ∈ S then 1 else 0) := by
      have hbij : (S.erase (0 : Fin (m + 1))).card = S_hi.card := by
        apply Finset.card_bij (fun i _ => i.pred (by
          intro h0; exact (Finset.ne_of_mem_erase ‹_›) h0))
        · intro i hi
          simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Fin.succ_pred]
          exact Finset.mem_of_mem_erase hi
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 := congrArg Fin.succ heq
          rwa [Fin.succ_pred, Fin.succ_pred] at h1
        · intro j hj
          simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, hj⟩, ?_⟩
          simp
      by_cases h0 : (0 : Fin (m + 1)) ∈ S
      · simp only [h0, ↓reduceIte]
        have := Finset.card_erase_add_one h0
        omega
      · simp only [h0, ↓reduceIte, add_zero]
        rw [Finset.erase_eq_of_notMem h0] at hbij
        exact hbij
    have hhi_le : S_hi.card ≤ m := by
      calc S_hi.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
        _ = m := Fintype.card_fin m
    have hbit0 : ∀ (q r : ℕ), r < 2 → bitBool (2 * q + r) 0 = (r == 1) := by
      intro q r hr
      unfold bitBool
      simp only [pow_zero, Nat.div_one, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hbit_succ : ∀ (q r j : ℕ), r < 2 → bitBool (2 * q + r) (j + 1) = bitBool q j := by
      intro q r j hr
      unfold bitBool
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by omega : 0 < 2),
        Nat.div_eq_of_lt hr, add_zero]
    -- Count via indicator sum over range (2^(m+1)) = 2 * 2^m
    have hcard_as_sum :
        (((range (2 ^ (m + 1))).filter (fun y => ∀ i ∈ S, bitBool y i = p i)).card : ℂ) =
        ∑ y ∈ range (2 * 2 ^ m),
          if ∀ i ∈ S, bitBool y i = p i then (1 : ℂ) else 0 := by
      rw [pow_succ', Finset.sum_boole]
    have hsplit_sum :
        (∑ y ∈ range (2 * 2 ^ m), if ∀ i ∈ S, bitBool y i = p i then (1 : ℂ) else 0) =
        (if (0 : Fin (m + 1)) ∈ S then (1 : ℂ) else 2) *
          (((range (2 ^ m)).filter (fun q => ∀ j ∈ S_hi, bitBool q j = p_hi j)).card : ℂ) := by
      rw [MiddleBlock.sum_range_mul_split 2 (2 ^ m), ← Finset.sum_boole, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      have hinner :
          (∑ r ∈ range 2, if ∀ i ∈ S, bitBool (2 * q + r) i = p i then (1 : ℂ) else 0) =
          (if (0 : Fin (m + 1)) ∈ S then (1 : ℂ) else 2) *
            (if ∀ j ∈ S_hi, bitBool q j = p_hi j then (1 : ℂ) else 0) := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        have hcond : ∀ r : ℕ, r < 2 →
            ((∀ i ∈ S, bitBool (2 * q + r) i = p i) ↔
              ((0 : Fin (m + 1)) ∈ S → (r == 1) = p 0) ∧
              (∀ j ∈ S_hi, bitBool q j = p_hi j)) := by
          intro r hr
          constructor
          · intro hall
            refine ⟨fun h0 => ?_, fun j hj => ?_⟩
            · have := hall 0 h0
              simpa [hbit0 q r hr] using this
            · simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have := hall j.succ hj
              simpa [p_hi, Fin.val_succ, hbit_succ q r (j : ℕ) hr] using this
          · rintro ⟨h0, hhi⟩ i hi
            cases i using Fin.cases with
            | zero =>
              simpa [hbit0 q r hr] using h0 hi
            | succ j =>
              have hj : j ∈ S_hi := by
                simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi
              simpa [p_hi, Fin.val_succ, hbit_succ q r (j : ℕ) hr] using hhi j hj
        have h0eq : (∀ i ∈ S, bitBool (2 * q + 0) i = p i) ↔
            ((0 : Fin (m + 1)) ∈ S → false = p 0) ∧ (∀ j ∈ S_hi, bitBool q j = p_hi j) := by
          simpa using hcond 0 (by omega)
        have h1eq : (∀ i ∈ S, bitBool (2 * q + 1) i = p i) ↔
            ((0 : Fin (m + 1)) ∈ S → true = p 0) ∧ (∀ j ∈ S_hi, bitBool q j = p_hi j) := by
          simpa using hcond 1 (by omega)
        simp only [h0eq, h1eq]
        by_cases hhi_ok : ∀ j ∈ S_hi, bitBool q j = p_hi j <;>
        by_cases h0 : (0 : Fin (m + 1)) ∈ S <;>
        cases hp0 : p 0 <;>
        simp only [hhi_ok, h0, true_implies, false_implies, and_false, ↓reduceIte,
          Bool.false_eq_true, Bool.true_eq_false, true_and, false_and] <;>
        ring
      exact hinner
    rw [ih S_hi p_hi] at hsplit_sum
    have hnat_eq :
        ((range (2 ^ (m + 1))).filter (fun y => ∀ i ∈ S, bitBool y i = p i)).card =
        (if (0 : Fin (m + 1)) ∈ S then 1 else 2) * 2 ^ (m - S_hi.card) := by
      have hC : (((range (2 ^ (m + 1))).filter (fun y => ∀ i ∈ S, bitBool y i = p i)).card : ℂ) =
          (((if (0 : Fin (m + 1)) ∈ S then 1 else 2) * 2 ^ (m - S_hi.card) : ℕ) : ℂ) := by
        rw [hcard_as_sum, hsplit_sum]
        split_ifs <;> push_cast <;> rfl
      exact_mod_cast hC
    rw [hnat_eq]
    by_cases h0 : (0 : Fin (m + 1)) ∈ S
    · simp only [h0, ↓reduceIte, one_mul] at hcard_hi ⊢
      congr 1; omega
    · simp only [h0, ↓reduceIte, add_zero] at hcard_hi ⊢
      rw [← pow_succ']
      congr 1; omega

/-- **Exact Zero-Frequency Cancellation (`prop:rq-col`, `F₀⁽¹⁾ = 0`):**
For any disjoint bit-index sets `V, Z₁ : Finset (Fin n)` and fixed patterns `w, z₁ : Fin n → Bool`,
the centered block indicator `f_{w, z₁}(y) = (1_{V=w} - 2^{-|V|}) 1_{Z₁=z₁}` has exact zero sum
on `[0, 2^n)`. -/
theorem prop_rq_col_zero_freq_vanishes {n : ℕ} (V Z₁ : Finset (Fin n)) (hdisj : Disjoint V Z₁)
    (w z₁ : Fin n → Bool) :
    ∑ y ∈ range (2 ^ n),
      ((if ∀ i ∈ V, bitBool y i = w i then (1 : ℝ) else 0) - (2 : ℝ) ^ (-(V.card : ℤ))) *
      (if ∀ i ∈ Z₁, bitBool y i = z₁ i then (1 : ℝ) else 0) = 0 := by
  let pat : Fin n → Bool := fun i => if i ∈ V then w i else z₁ i
  have hsplit : ∀ y ∈ range (2 ^ n),
      ((if ∀ i ∈ V, bitBool y i = w i then (1 : ℝ) else 0) - (2 : ℝ) ^ (-(V.card : ℤ))) *
      (if ∀ i ∈ Z₁, bitBool y i = z₁ i then (1 : ℝ) else 0) =
      (if ∀ i ∈ V ∪ Z₁, bitBool y i = pat i then (1 : ℝ) else 0) -
      (2 : ℝ) ^ (-(V.card : ℤ)) * (if ∀ i ∈ Z₁, bitBool y i = z₁ i then (1 : ℝ) else 0) := by
    intro y _
    have hiff : (∀ i ∈ V ∪ Z₁, bitBool y i = pat i) ↔
        (∀ i ∈ V, bitBool y i = w i) ∧ (∀ i ∈ Z₁, bitBool y i = z₁ i) := by
      constructor
      · intro h
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have := h i (Finset.mem_union_left Z₁ hi)
          simpa [pat, hi] using this
        · have hnotV : i ∉ V := Finset.disjoint_right.mp hdisj hi
          have := h i (Finset.mem_union_right V hi)
          simpa [pat, hnotV] using this
      · rintro ⟨hV, hZ⟩ i hi
        rcases Finset.mem_union.mp hi with hiV | hiZ
        · simpa [pat, hiV] using hV i hiV
        · have hnotV : i ∉ V := Finset.disjoint_right.mp hdisj hiZ
          simpa [pat, hnotV] using hZ i hiZ
    simp only [hiff]
    have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (c : ℝ),
        ((if P then (1 : ℝ) else 0) - c) * (if Q then 1 else 0) =
        (if P ∧ Q then 1 else 0) - c * (if Q then 1 else 0) := by
      intro P Q _ _ c; by_cases P <;> by_cases Q <;> simp [*]
    exact hite _ _ _
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole,
    card_bit_pattern_eq n (V ∪ Z₁) pat, card_bit_pattern_eq n Z₁ z₁,
    Finset.card_union_of_disjoint hdisj]
  have hle : V.card + Z₁.card ≤ n := by
    calc V.card + Z₁.card = (V ∪ Z₁).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hexp : n - Z₁.card = (n - (V.card + Z₁.card)) + V.card := by omega
  push_cast
  rw [hexp, pow_add, zpow_neg, zpow_natCast]
  have h2ne : (2 : ℝ) ^ V.card ≠ 0 := by positivity
  field_simp [h2ne]; ring

/-- Elementary trigonometric lower bound `2 * dnint θ ≤ |sin (π θ)|`. -/
lemma two_mul_dnint_le_abs_sin_pi (θ : ℝ) :
    2 * dnint θ ≤ |Real.sin (Real.pi * θ)| := by
  set k : ℤ := round θ
  set u : ℝ := θ - (k : ℝ)
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round θ
  have hdn : dnint θ = |u| := rfl
  have hsin_shift : |Real.sin (Real.pi * θ)| = |Real.sin (Real.pi * u)| := by
    have hθ : Real.pi * θ = Real.pi * u + (k : ℝ) * Real.pi := by simp only [u]; ring
    rw [hθ, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hdn, hsin_shift]
  have hsin_abs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]
      have h1 : 0 ≤ Real.pi * u := by nlinarith [Real.pi_pos]
      have h2 : Real.pi * u ≤ Real.pi := by nlinarith [Real.pi_pos, abs_of_nonneg hu0]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h1 h2)
    · rw [abs_of_neg hu0, mul_neg, Real.sin_neg]
      have h1 : 0 ≤ Real.pi * (-u) := by nlinarith [Real.pi_pos]
      have h2 : Real.pi * (-u) ≤ Real.pi := by nlinarith [Real.pi_pos, abs_of_neg hu0]
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
      have hnp : Real.sin (Real.pi * u) ≤ 0 := by
        have := Real.sin_neg (Real.pi * u); rw [← mul_neg] at this; linarith
      exact abs_of_nonpos hnp
  rw [hsin_abs]
  have hbound : 2 / Real.pi * (Real.pi * |u|) ≤ Real.sin (Real.pi * |u|) :=
    Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
  have hlhs : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by
    field_simp [Real.pi_ne_zero]
  linarith

/-- **Exact Geometric Progression Kernel Bound (`prop:rq-col`):**
For every `ℓ ≥ 1` and `θ : ℝ` with `0 < dnint θ`,
`‖(1 / ℓ) * ∑_{h < ℓ} e(h θ)‖ ≤ min 1 (1 / (2 ℓ dnint θ))`. -/
theorem prop_rq_col_geom_kernel_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {θ : ℝ} (hθ : 0 < dnint θ) :
    ‖(1 / (ℓ : ℂ)) * ∑ h ∈ range ℓ, Spec.e ((h : ℝ) * θ)‖ ≤
      min 1 (1 / (2 * (ℓ : ℝ) * dnint θ)) := by
  have hℓR_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  apply le_min
  · rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have htri : ‖∑ h ∈ range ℓ, Spec.e ((h : ℝ) * θ)‖ ≤ (ℓ : ℝ) := by
      calc ‖∑ h ∈ range ℓ, Spec.e ((h : ℝ) * θ)‖
          ≤ ∑ h ∈ range ℓ, ‖Spec.e ((h : ℝ) * θ)‖ := norm_sum_le _ _
        _ = ∑ _h ∈ range ℓ, (1 : ℝ) := by
            refine Finset.sum_congr rfl (fun h _ => ?_)
            unfold Spec.e
            have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ↑((h : ℝ) * θ) =
                ↑(2 * Real.pi * ((h : ℝ) * θ)) * Complex.I := by push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
        _ = (ℓ : ℝ) := by simp
    rw [one_div_mul_eq_div, div_le_one hℓR_pos]
    exact htri
  · set z := Spec.e θ
    have hpow : ∀ h : ℕ, Spec.e ((h : ℝ) * θ) = z ^ h := by
      intro h
      induction h with
      | zero => simp [Spec.e]
      | succ k ih =>
        push_cast; rw [add_mul, one_mul, MiddleBlock.e_add', ih, pow_succ]
    have hsum : ∑ h ∈ range ℓ, Spec.e ((h : ℝ) * θ) = ∑ h ∈ range ℓ, z ^ h :=
      Finset.sum_congr rfl (fun h _ => hpow h)
    rw [hsum]
    have hgeom : (∑ h ∈ range ℓ, z ^ h) * (z - 1) = z ^ ℓ - 1 := geom_sum_mul z ℓ
    have hnorm_z : ‖z‖ = 1 := by
      unfold z Spec.e
      have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ↑θ = ↑(2 * Real.pi * θ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hnorm_zm1 : ‖z - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
      have hsq : ‖z - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * θ)|) ^ 2 := by
        unfold z Spec.e
        have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * ↑θ) =
            ↑(Real.cos (2 * Real.pi * θ)) + ↑(Real.sin (2 * Real.pi * θ)) * Complex.I := by
          have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ↑θ = ↑(2 * Real.pi * θ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        rw [hexp, Complex.sq_norm, Complex.normSq_apply]
        have hre : (↑(Real.cos (2 * Real.pi * θ)) + ↑(Real.sin (2 * Real.pi * θ)) * Complex.I - 1).re =
            Real.cos (2 * Real.pi * θ) - 1 := by
          simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
        have him : (↑(Real.cos (2 * Real.pi * θ)) + ↑(Real.sin (2 * Real.pi * θ)) * Complex.I - 1).im =
            Real.sin (2 * Real.pi * θ) := by
          simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im,
            Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]; ring
        rw [hre, him]
        have hcos2 : Real.cos (2 * Real.pi * θ) = 1 - 2 * (Real.sin (Real.pi * θ)) ^ 2 := by
          have h := Real.cos_two_mul' (Real.pi * θ)
          have hpyth := Real.sin_sq_add_cos_sq (Real.pi * θ)
          have harg : 2 * (Real.pi * θ) = 2 * Real.pi * θ := by ring
          rw [harg] at h; linarith
        have hpyth2 := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
        have habs2 := sq_abs (Real.sin (Real.pi * θ))
        nlinarith
      have hnn1 : 0 ≤ ‖z - 1‖ := norm_nonneg _
      have hnn2 : 0 ≤ 2 * |Real.sin (Real.pi * θ)| := by positivity
      nlinarith
    have hsin_ge : 4 * dnint θ ≤ ‖z - 1‖ := by
      rw [hnorm_zm1]; linarith [two_mul_dnint_le_abs_sin_pi θ]
    have hzm1_pos : 0 < ‖z - 1‖ := by linarith
    have hnum_le : ‖z ^ ℓ - 1‖ ≤ 2 := by
      calc ‖z ^ ℓ - 1‖ ≤ ‖z ^ ℓ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ ^ ℓ + 1 := by rw [norm_pow, norm_one]
        _ = 2 := by rw [hnorm_z, one_pow]; norm_num
    have hsum_le : ‖∑ h ∈ range ℓ, z ^ h‖ ≤ 2 / (4 * dnint θ) := by
      have hmul : ‖∑ h ∈ range ℓ, z ^ h‖ * ‖z - 1‖ ≤ 2 := by
        rw [← norm_mul, hgeom]; exact hnum_le
      have h1 : ‖∑ h ∈ range ℓ, z ^ h‖ * (4 * dnint θ) ≤ 2 :=
        le_trans (mul_le_mul_of_nonneg_left hsin_ge (norm_nonneg _)) hmul
      exact (le_div_iff₀ (by positivity)).mpr h1
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    calc (1 / (ℓ : ℝ)) * ‖∑ h ∈ range ℓ, z ^ h‖
        ≤ (1 / (ℓ : ℝ)) * (2 / (4 * dnint θ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 / (2 * (ℓ : ℝ) * dnint θ) := by field_simp [ne_of_gt hℓR_pos, ne_of_gt hθ]; ring

/-- **Exact Exponent Domination Inequalities of `prop:rq-col` (Steps 2, 3a, 3b):** -/
theorem prop_rq_col_exponent_closure {T r U : ℝ} (hT : 0 < T) (hr : 0 < r) (hU : 40 * r ≤ U) :
    T / 100 - 2 * T < -T ∧
    80 * r + 0.82 * r - 161 * r < -80 * r ∧
    0.04 * U + 6.02 * r - U < -30 * r := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## 5. Part 3: `prop:rq-res` Formal-Copy Coupling TV Equality -/

/-- **Exact Formal-Copy Total-Variation Identity (`prop:rq-res`):**
For any finite types `X` (`Nonempty X`) and `H`, any nonnegative joint distribution `P : X → H → ℝ`
with `X`-marginal `P_X x = ∑ h, P x h` and total mass `P_Z = ∑ x, P_X x`, and any extended
conditional kernel `P_ext : X → H → ℝ` satisfying:
1. `0 ≤ P_ext x h`,
2. `∑ h, P_ext x h = 1` for all `x`,
3. `P x h = P_X x * P_ext x h` whenever `P_X x ≠ 0`,
the formal-copy replacement `P_formal x h := (P_Z / |X|) * P_ext x h` has exact `L¹` (twice TV)
distance equal to the `X`-marginal distance:
`∑ x, ∑ h, |P x h - P_formal x h| = ∑ x, |P_X x - P_Z / |X||`. -/
theorem prop_rq_res_formal_copy_tv_identity {X H : Type*} [Fintype X] [Fintype H] [Nonempty X]
    (P P_ext : X → H → ℝ)
    (hP_nn : ∀ x h, 0 ≤ P x h)
    (hExt_nn : ∀ x h, 0 ≤ P_ext x h)
    (hExt_sum : ∀ x, ∑ h : H, P_ext x h = 1)
    (hExt_cond : ∀ x h, (∑ h' : H, P x h') ≠ 0 → P x h = (∑ h' : H, P x h') * P_ext x h) :
    let P_X : X → ℝ := fun x => ∑ h : H, P x h
    let P_Z : ℝ := ∑ x : X, P_X x
    ∑ x : X, ∑ h : H, |P x h - (P_Z / (Fintype.card X : ℝ)) * P_ext x h| =
      ∑ x : X, |P_X x - P_Z / (Fintype.card X : ℝ)| := by
  intro P_X P_Z
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hPx : P_X x = 0
  · have hP_zero : ∀ h : H, P x h = 0 := by
      have hsum0 : ∑ h : H, P x h = 0 := hPx
      intro h
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun h' _ => hP_nn x h')).mp hsum0 h (Finset.mem_univ h)
    have hterm : ∀ h : H,
        |P x h - (P_Z / (Fintype.card X : ℝ)) * P_ext x h| =
        |P_X x - P_Z / (Fintype.card X : ℝ)| * P_ext x h := by
      intro h
      rw [hP_zero h, hPx, zero_sub, zero_sub, abs_neg, abs_neg, abs_mul, abs_of_nonneg (hExt_nn x h)]
    rw [Finset.sum_congr rfl (fun h _ => hterm h), ← Finset.mul_sum, hExt_sum x, mul_one]
  · have hterm : ∀ h : H,
        |P x h - (P_Z / (Fintype.card X : ℝ)) * P_ext x h| =
        |P_X x - P_Z / (Fintype.card X : ℝ)| * P_ext x h := by
      intro h
      rw [hExt_cond x h hPx, ← sub_mul, abs_mul, abs_of_nonneg (hExt_nn x h)]
    rw [Finset.sum_congr rfl (fun h _ => hterm h), ← Finset.mul_sum, hExt_sum x, mul_one]

/-! ## 6. Part 4: Degree-2 Vanishing, Stretched-Exp Domination, & Siegel-Zero Removal -/

/-- **Exact Third Discrete Derivative Vanishing (`U³` degree-2 property):** -/
theorem quad_poly_third_deriv_zero {n : ℕ} (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x h₁ h₂ h₃ : Fin n → ℝ) :
    discDiff h₁ (discDiff h₂ (discDiff h₃ (quadPoly a l A))) x = 0 := by
  have hdiff1 : ∀ v : Fin n → ℝ,
      discDiff h₃ (quadPoly a l A) v =
        (∑ i : Fin n, l i * h₃ i) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          A i j * (v i * h₃ j + h₃ i * v j + h₃ i * h₃ j) := by
    intro v
    unfold discDiff quadPoly
    simp only [Pi.add_apply]
    have hlin : (∑ i : Fin n, l i * (v i + h₃ i)) - (∑ i : Fin n, l i * v i) =
        ∑ i : Fin n, l i * h₃ i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have hquad :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          A i j * (v i + h₃ i) * (v j + h₃ j)) -
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          A i j * v i * v j) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          A i j * (v i * h₃ j + h₃ i * v j + h₃ i * h₃ j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    linarith
  have hdiff2 : ∀ v : Fin n → ℝ,
      discDiff h₂ (discDiff h₃ (quadPoly a l A)) v =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          A i j * (h₂ i * h₃ j + h₃ i * h₂ j) := by
    intro v
    change discDiff h₃ (quadPoly a l A) (v + h₂) - discDiff h₃ (quadPoly a l A) v = _
    rw [hdiff1 (v + h₂), hdiff1 v]
    simp only [Pi.add_apply]
    have hsub :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          A i j * ((v i + h₂ i) * h₃ j + h₃ i * (v j + h₂ j) + h₃ i * h₃ j)) -
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          A i j * (v i * h₃ j + h₃ i * v j + h₃ i * h₃ j)) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          A i j * (h₂ i * h₃ j + h₃ i * h₂ j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    linarith
  change discDiff h₂ (discDiff h₃ (quadPoly a l A)) (x + h₁) -
    discDiff h₂ (discDiff h₃ (quadPoly a l A)) x = 0
  rw [hdiff2 (x + h₁), hdiff2 x, sub_self]

/-- **Exact Stretched-Exponential vs. Inverse-Power Domination:** -/
theorem stretched_exp_le_inv_pow {c B : ℝ} (hc : 0 < c) (_hB : 0 < B) :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ n : ℕ, 1 ≤ n →
      Real.exp (-(n : ℝ) ^ c) ≤ C_B * (n : ℝ) ^ (-B) := by
  set k := ⌈B / c⌉₊
  have hk_ge : B / c ≤ (k : ℝ) := Nat.le_ceil (B / c)
  have hck_ge : B ≤ c * (k : ℝ) := by
    have := mul_le_mul_of_nonneg_left hk_ge (le_of_lt hc)
    rwa [mul_div_cancel₀ B (ne_of_gt hc)] at this
  refine ⟨(Nat.factorial k : ℝ), by positivity, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set x := (n : ℝ) ^ c
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hn_pos c
  have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
  have hpow_le : x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x (le_of_lt hx_pos) k
  have hexp_le : Real.exp (-x) ≤ (Nat.factorial k : ℝ) / x ^ k := by
    have hmul := mul_le_mul_of_nonneg_right hpow_le (le_of_lt (Real.exp_pos (-x)))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    have hxpow_pos : 0 < x ^ k := pow_pos hx_pos k
    rw [le_div_iff₀ hxpow_pos]
    have hmul2 := mul_le_mul_of_nonneg_left hmul (le_of_lt hfact_pos)
    have hlhs : (Nat.factorial k : ℝ) * (x ^ k / (Nat.factorial k : ℝ) * Real.exp (-x)) =
        Real.exp (-x) * x ^ k := by field_simp [ne_of_gt hfact_pos]
    linarith
  have hxk_ge : (n : ℝ) ^ B ≤ x ^ k := by
    simp only [x]
    rw [← Real.rpow_natCast ((n : ℝ) ^ c) k, ← Real.rpow_mul (le_of_lt hn_pos)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hck_ge
  have hinv_le : (Nat.factorial k : ℝ) / x ^ k ≤ (Nat.factorial k : ℝ) * (n : ℝ) ^ (-B) := by
    rw [Real.rpow_neg (le_of_lt hn_pos), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (le_of_lt hfact_pos) (Real.rpow_pos_of_pos hn_pos B) hxk_ge
  exact le_trans hexp_le hinv_le

/-- Exact concrete statement of `thm:real-quad` (part 1a, Siegel-corrected model `Λ_S`). -/
def thm_real_quad_1a_statement (exc : (n : ℕ) → Option (SiegelDatum n)) : Prop :=
  LengU3Input exc →
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (L U : ℕ), L ≤ U → U ≤ 2 ^ n →
      ∀ (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
        ‖intervalExpAvg n L U (fun x => vonMangoldtC x - siegelCorrectedModel n (exc n) x) a l A‖
          ≤ K * Real.exp (-(n : ℝ) ^ c)

/-- Exact concrete statement of `thm:real-quad` (part 1b, uncorrected `W_{Q₀}` model). -/
def thm_real_quad_1b_statement (exc : (n : ℕ) → Option (SiegelDatum n)) : Prop :=
  LengU3Input exc →
    ∀ B : ℝ, 0 < B →
      ∃ K_B : ℝ, 0 < K_B ∧
        ∀ (n : ℕ), 1 ≤ n →
        ∀ (L U : ℕ), L ≤ U → U ≤ 2 ^ n →
        ∀ (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
          ‖intervalExpAvg n L U (fun x => vonMangoldtC x - roughSieveWeight (Q0Scale n) x) a l A‖
            ≤ K_B * (n : ℝ) ^ (-B)

/-- **Landau–Siegel-Free Effective Upgrade (`thm:real-quad`, `[SZ, SZbanks]` case):**
When no exceptional Siegel zero occurs at level `Q₀` (`exc = fun _ => none`),
`thm_real_quad_1a_statement` immediately yields BOTH the effective stretched-exponential
bound for `Λ - W_{Q₀}` AND `thm_real_quad_1b_statement`. -/
theorem thm1a_landau_siegel_free_gives_effective_thm1b
    (h1a : thm_real_quad_1a_statement (fun _ => none)) :
    (LengU3Input (fun _ => none) →
      ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧
        ∀ (n : ℕ), 1 ≤ n →
        ∀ (L U : ℕ), L ≤ U → U ≤ 2 ^ n →
        ∀ (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
          ‖intervalExpAvg n L U (fun x => vonMangoldtC x - roughSieveWeight (Q0Scale n) x) a l A‖
            ≤ K * Real.exp (-(n : ℝ) ^ c)) ∧
    thm_real_quad_1b_statement (fun _ => none) := by
  have heq : ∀ n x, siegelCorrectedModel n none x = roughSieveWeight (Q0Scale n) x := fun _ _ => rfl
  refine ⟨fun hL => ?_, fun hL B hB => ?_⟩
  · simpa [heq] using h1a hL
  · obtain ⟨c, hc, K, hK, hbound⟩ := h1a hL
    obtain ⟨C_B, hCB, hdom⟩ := stretched_exp_le_inv_pow hc hB
    refine ⟨K * C_B, mul_pos hK hCB, ?_⟩
    intro n hn L U hLU hU a l A
    calc ‖intervalExpAvg n L U (fun x => vonMangoldtC x - roughSieveWeight (Q0Scale n) x) a l A‖
        = ‖intervalExpAvg n L U (fun x => vonMangoldtC x - siegelCorrectedModel n none x) a l A‖ := rfl
      _ ≤ K * Real.exp (-(n : ℝ) ^ c) := hbound n hn L U hLU hU a l A
      _ ≤ K * (C_B * (n : ℝ) ^ (-B)) := mul_le_mul_of_nonneg_left (hdom n hn) (le_of_lt hK)
      _ = (K * C_B) * (n : ℝ) ^ (-B) := by ring

/-- **Small-Conductor Siegel-Zero Pointwise Decay (from `SiegelTheoremLit`, MV Cor. 11.15):**
For any `C_B > 0`, Siegel's theorem gives `c₀ > 0` such that for all `n ≥ 2`, any
`d : SiegelDatum n` with `d.conductor ≤ n ^ C_B`, and any `x : ℕ` with `2 ^ (n / 2) ≤ x`,
the Siegel correction factor obeys `|d.chi x * x^(d.sigma - 1)| ≤ exp(-c₀ * √n)`. -/
theorem siegel_small_conductor_pointwise_decay (hSiegel : SiegelTheoremLit)
    {C_B : ℝ} (hCB : 0 < C_B) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (d : SiegelDatum n), (d.conductor : ℝ) ≤ (n : ℝ) ^ C_B →
      ∀ (x : ℕ), 2 ^ (n / 2) ≤ x →
        |d.chi x * (x : ℝ) ^ (d.sigma - 1)| ≤ Real.exp (-c₀ * Real.sqrt (n : ℝ)) := by
  set ε : ℝ := 1 / (2 * C_B)
  have hε : 0 < ε := by positivity
  obtain ⟨c_ε, hc_ε, hS⟩ := hSiegel ε hε
  refine ⟨c_ε * (Real.log 2 / 4), by positivity, ?_⟩
  intro n hn d hf_le x hx_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    have h2pos : 0 < 2 ^ (n / 2) := pow_pos (by omega) _
    exact_mod_cast (lt_of_lt_of_le h2pos hx_ge)
  have hf_pos : (0 : ℝ) < (d.conductor : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one d.conductor_pos)
  have h1 : |d.chi x * (x : ℝ) ^ (d.sigma - 1)| ≤ (x : ℝ) ^ (d.sigma - 1) := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
    calc |d.chi x| * (x : ℝ) ^ (d.sigma - 1)
        ≤ 1 * (x : ℝ) ^ (d.sigma - 1) :=
          mul_le_mul_of_nonneg_right (d.chi_bounded x) (le_of_lt (Real.rpow_pos_of_pos hx_pos _))
      _ = (x : ℝ) ^ (d.sigma - 1) := one_mul _
  have hlogx : (n : ℝ) * (Real.log 2 / 4) ≤ Real.log (x : ℝ) := by
    have h2 : (2 : ℝ) ^ (n / 2) ≤ (x : ℝ) := by exact_mod_cast hx_ge
    have hlog2_le : Real.log ((2 : ℝ) ^ (n / 2)) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at hlog2_le
    have hndiv : (n : ℝ) / 4 ≤ ((n / 2 : ℕ) : ℝ) := by
      have : n ≤ 4 * (n / 2) := by omega
      have hcast : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have hsig : c_ε * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 - d.sigma := by
    have hf_rpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (d.conductor : ℝ) ^ (-ε) := by
      have h1' : (d.conductor : ℝ) ^ ε ≤ ((n : ℝ) ^ C_B) ^ ε :=
        Real.rpow_le_rpow (le_of_lt hf_pos) hf_le (le_of_lt hε)
      have h2' : ((n : ℝ) ^ C_B) ^ ε = (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (le_of_lt hn_pos)]
        congr 1; simp only [ε]; field_simp [ne_of_gt hCB]
      rw [h2'] at h1'
      rw [Real.rpow_neg (le_of_lt hn_pos), Real.rpow_neg (le_of_lt hf_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hf_pos ε) h1'
    exact le_trans (mul_le_mul_of_nonneg_left hf_rpow (le_of_lt hc_ε)) (hS n d)
  have hexp_eq : (x : ℝ) ^ (d.sigma - 1) = Real.exp ((d.sigma - 1) * Real.log (x : ℝ)) := by
    rw [Real.rpow_def_of_pos hx_pos]; ring_nf
  have hprod_ge : c_ε * (Real.log 2 / 4) * Real.sqrt (n : ℝ) ≤ (1 - d.sigma) * Real.log (x : ℝ) := by
    have hsqrt : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) = Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ)
          = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (-(1 / 2 : ℝ) + 1) := by rw [← Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ (1 / 2 : ℝ) := by norm_num
    have hmul : (c_ε * (n : ℝ) ^ (-(1 / 2 : ℝ))) * ((n : ℝ) * (Real.log 2 / 4)) ≤
        (1 - d.sigma) * Real.log (x : ℝ) :=
      mul_le_mul hsig hlogx (by positivity) (by linarith [d.sigma_hi])
    have hlhs : (c_ε * (n : ℝ) ^ (-(1 / 2 : ℝ))) * ((n : ℝ) * (Real.log 2 / 4)) =
        c_ε * (Real.log 2 / 4) * Real.sqrt (n : ℝ) := by
      calc (c_ε * (n : ℝ) ^ (-(1 / 2 : ℝ))) * ((n : ℝ) * (Real.log 2 / 4))
          = c_ε * (Real.log 2 / 4) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ)) := by ring
        _ = c_ε * (Real.log 2 / 4) * Real.sqrt (n : ℝ) := by rw [hsqrt]
    linarith
  calc |d.chi x * (x : ℝ) ^ (d.sigma - 1)|
      ≤ (x : ℝ) ^ (d.sigma - 1) := h1
    _ = Real.exp ((d.sigma - 1) * Real.log (x : ℝ)) := hexp_eq
    _ ≤ Real.exp (-(c_ε * (Real.log 2 / 4)) * Real.sqrt (n : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)

/-! ## 7. Explicit Non-Vacuity Proofs -/

lemma two_mem_primesBelow_Q0 (n : ℕ) (hn : 1 ≤ n) : 2 ∈ primesBelow (Q0Scale n) := by
  unfold primesBelow
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, Nat.prime_two⟩
  have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : (0.693 : ℝ) ≤ (n : ℝ) * Real.log 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hpow : (0.9 : ℝ) ≤ ((n : ℝ) * Real.log 2) ^ (1 / 10 : ℝ) := by
    have hbase : (0.9 : ℝ) ^ (10 : ℕ) < (0.693 : ℝ) := by norm_num
    have h09 : (0 : ℝ) ≤ 0.9 := by norm_num
    have hlt : (0.9 : ℝ) ^ (10 : ℕ) ≤ (n : ℝ) * Real.log 2 := le_trans hbase.le h1
    have hr := Real.rpow_le_rpow (pow_nonneg h09 10) hlt (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_natCast (0.9 : ℝ) 10, ← Real.rpow_mul h09] at hr
    norm_num at hr
    linarith
  have hexp : (2 : ℝ) < Q0Scale n := by
    unfold Q0Scale
    have h2 : (2 : ℝ) < Real.exp (0.9 : ℝ) := by
      have h1' := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.9) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h1'
      linarith
    exact lt_of_lt_of_le h2 (Real.exp_le_exp.mpr hpow)
  have hceil : (2 : ℝ) < (⌈Q0Scale n⌉₊ : ℝ) := lt_of_lt_of_le hexp (Nat.le_ceil _)
  exact_mod_cast hceil

/-- **Explicit Non-Vacuity Theorem (Structurally Ruling Out `Λ_S = Λ`):** -/
theorem item6_nonvacuity_LambdaS_ne_vonMangoldt (n : ℕ) (hn : 1 ≤ n)
    (exc : Option (SiegelDatum n)) :
    siegelCorrectedModel n exc 4 = 0 ∧ vonMangoldtC 4 ≠ 0 ∧
    siegelCorrectedModel n exc 4 ≠ vonMangoldtC 4 := by
  have hW4 : roughSieveWeight (Q0Scale n) 4 = 0 := by
    unfold roughSieveWeight
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [ite_eq_right_iff]
    intro hall
    exact absurd (by decide : 2 ∣ 4) (hall 2 (two_mem_primesBelow_Q0 n hn))
  have hLS4 : siegelCorrectedModel n exc 4 = 0 := by
    cases exc with
    | none => simpa [siegelCorrectedModel] using hW4
    | some d => simp [siegelCorrectedModel, hW4]
  have hL4 : vonMangoldtC 4 ≠ 0 := by
    unfold vonMangoldtC
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, ArithmeticFunction.vonMangoldt_apply_pow (by omega : 2 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    exact_mod_cast hlog
  exact ⟨hLS4, hL4, by rw [hLS4]; exact hL4.symm⟩

/-- **Concrete Non-Vacuity Check on Carry-Difference Invertibility & 3-Summand Carry Identity:** -/
theorem v36b_realQuad_nonvacuity :
    carryDiffMatrix 3 * carryDiffInv 3 = 1 ∧
    (bitNat (5 + 6 + 7) 1 : ℤ) =
      (bitNat 5 1 : ℤ) + (bitNat 6 1 : ℤ) + (bitNat 7 1 : ℤ) +
      (carry3 5 6 7 1 : ℤ) - 2 * (carry3 5 6 7 2 : ℤ) :=
  ⟨carryDiffMatrix_mul_inv 3, binary_three_summand_carry_identity 5 6 7 1⟩

end Intake.Q11190.RealQuadratic
