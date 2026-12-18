import Mathlib

namespace DigitSums.H1A.Spec

open Finset
open scoped BigOperators Classical

noncomputable section

/-!
# Frozen Headline Specifications for Paper 1 v2 (`DigitSums.H1A.Spec`)

Re-anchored and frozen against:
  `~/prime-digit-sums/series/H1/frozen/Paper1-v2.FROZEN-f6687458.tex`
  (MD5 `f668745876eb00805bc83b016c4faa57`).

Consolidates the three Paper 1 v2 headline statements (`thm:main`, `thm:signed`, `cor:base`)
from `notes/lean-exchange/Spec/{D40,D40c,H1}.lean` (statements only; zero proofs, zero `sorry`).
Note: `Paper1-v2.FROZEN-f6687458.tex` ll. 50–72, 108–121, 138–149 are byte-identical to
`series/H1/H1.tex` ll. 132–154, 61–74, 104–115.
-/

/-! ## Binary polynomial phases and `thm:main` helpers (from `Spec.D40`) -/

abbrev Word (n : ℕ) := Fin n → ZMod 2
abbrev Phase (n : ℕ) := Word n → AddCircle (1 : ℝ)

/-- The order-zero case says all first differences vanish. -/
def degreeLE {n : ℕ} : ℕ → Phase n → Prop
  | 0, P => ∀ x y, P x = P y
  | j + 1, P => ∀ h, degreeLE j (fun x => P (x + h) - P x)

def bits (n m : ℕ) : Word n := fun i => if m.testBit i.val then 1 else 0

/-- One normalized summand, including the ambient factor 1/N. -/
def term {n : ℕ} (P : Phase n) (m : ℕ) : ℂ :=
  (((ArithmeticFunction.vonMangoldt m - (if m % 2 = 1 then 2 else 0) : ℝ) : ℂ) *
    (AddCircle.toCircle (P (bits n m)) : ℂ)) / (2 : ℂ) ^ n

abbrev Label := ℕ × ℕ

def label (n l m : ℕ) : Label := (m % 2 ^ l, m / 2 ^ (n - l))

def cells (n l : ℕ) : Finset Label := (range (2 ^ n)).image (label n l)

def inInterval {n : ℕ} (P : Phase n) (L U m : ℕ) : ℂ :=
  if L ≤ m ∧ m < U then term P m else 0

def cellSum {n : ℕ} (l : ℕ) (z : Label) (P : Phase n) (L U : ℕ) : ℂ :=
  ∑ m ∈ (range (2 ^ n)).filter (fun m => label n l m = z), inInterval P L U m

def globalSum {n : ℕ} (P : Phase n) (L U : ℕ) : ℂ :=
  ∑ m ∈ range (2 ^ n), inInterval P L U m

def Z (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log (2 * n)) ^ (7 / 4 : ℝ)

/-- k supplies effective positive constants a = 1/(k+2), c = 1/(k+1), C = 2(k+1).
The single envelope is cofinal by refining a smaller collar to a larger one. -/
def width (n k : ℕ) : ℕ := n / (k + 2)

def scale (k : ℕ) : ℝ := (k : ℝ) + 1

def sharp (d k : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (P : Label → Phase n) (L U : Label → ℕ),
    (∀ z ∈ cells n (width n k), degreeLE d (P z)) →
    (∀ z ∈ cells n (width n k), L z ≤ U z) →
    ∑ z ∈ cells n (width n k), ‖cellSum (width n k) z (P z) (L z) (U z)‖ ≤
      2 * scale k * Real.exp (-(Z n / scale k))

def pureRate (d : ℕ) : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 / 4 → ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ n : ℕ, 1 ≤ n → ∀ P : Phase n, degreeLE d P → ∀ L U : ℕ, L ≤ U →
      ‖globalSum P L U‖ ≤ C * Real.exp (-c * (n : ℝ) ^ β)

/-- Body of `thm_main` for the supplied constant function `k` (rule E, at2). -/
def thm_main_at (k : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → sharp d (k d) ∧ pureRate d

/-!
@spec-paper: series/H1/frozen/Paper1-v2.FROZEN-f6687458.tex
@spec-md5: f668745876eb00805bc83b016c4faa57
@spec-lines: 108-121
@spec-sha256: 7f354c3b80ebef9302d8c4a6912f581ccb439aef5e8fa9ebc62276cce6baa4b2
@spec-label: thm:main
-/
def thm_main : Prop :=
  ∃ k : ℕ → ℕ, Computable k ∧ thm_main_at k

/-! ## Shared arithmetic & Gowers helpers (from `Spec.D40c`) -/

/-- Complex exponential `e(x) = exp(2π i x)`. -/
def eC (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- Evaluation of a circle-valued binary phase `P : Phase n` at `x : Word n`. -/
def phaseVal {n : ℕ} (P : Phase n) (x : Word n) : ℂ :=
  (AddCircle.toCircle (P x) : ℂ)

/-- Evaluation of a binary phase `P : Phase n` on the bits of `m : ℕ`. -/
def phaseAt {n : ℕ} (P : Phase n) (m : ℕ) : ℂ :=
  phaseVal P (bits n m)

/-- Integer value `[x] = ∑_{i < n} 2^i x_i` of a binary word `x : Word n`. -/
def wordNat {n : ℕ} (x : Word n) : ℕ :=
  ∑ i : Fin n, ZMod.val (x i) * 2 ^ i.val

/-- Möbius function as a real-valued arithmetic function (`μ(0) = 0`). -/
def weightMob (m : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius m : ℤ) : ℝ)

/-- Liouville function `λ(m) = (-1)^{Ω(m)}` as a real-valued function (`λ(0) = 0`). -/
def weightLiouville (m : ℕ) : ℝ :=
  if m = 0 then 0 else (-1 : ℝ) ^ m.primeFactorsList.length

/-- Complex conjugation raised to a natural-number parity. -/
def conjBy (k : ℕ) (z : ℂ) : ℂ :=
  if k % 2 = 0 then z else starRingEnd ℂ z

/-- Binary Gowers `U^s(V_n)` norm of `f : Word n → ℂ`. -/
def wordGowersNorm (n s : ℕ) (f : Word n → ℂ) : ℝ :=
  let avg : ℂ :=
    (∑ x : Word n, ∑ h : Fin s → Word n,
      ∏ ω : Fin s → Bool,
        conjBy (Finset.univ.filter (fun i : Fin s => ω i = true)).card
          (f (x + ∑ i : Fin s, if ω i then h i else 0))) /
    ((2 : ℂ) ^ (n * (s + 1)))
  (‖avg‖) ^ ((1 : ℝ) / (2 : ℝ) ^ s)

/-- Local sieve weight `Λ_M(x) = (M / φ(M)) · 1_{(x, M) = 1}`. -/
def lamSieve (M x : ℕ) : ℝ :=
  if Nat.Coprime x M then (M : ℝ) / (Nat.totient M : ℝ) else 0

/-! ## General-base & signed helpers (from `Spec.H1`) -/

/-- Base-`b` digit `ε_i(m)` (position `i`, least significant digit at `i = 0`). -/
def bDigit (b i m : ℕ) : ℕ := m / b ^ i % b

/-- Radical `rad(k) = ∏_{p ∣ k} p` (`rad 0 = 1`, unused here since `b, r ≥ 2`). -/
def radNat (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors, p

/-- `W = rad(br)`. -/
def Wbr (b r : ℕ) : ℕ := radNat (b * r)

/-- von Mangoldt `Λ` as a real function (`Λ(0) = 0`). -/
def vM (m : ℕ) : ℝ := ArithmeticFunction.vonMangoldt m

/-- Value `Q(ε(m)) ∈ ℤ` of an integer polynomial in the first `n` base-`b` digits of `m`. -/
def polyAt (b n : ℕ) (Q : MvPolynomial (Fin n) ℤ) (m : ℕ) : ℤ :=
  MvPolynomial.eval (fun i : Fin n => ((bDigit b i.val m : ℕ) : ℤ)) Q

/-- The test `e(Q(ε(m))/r)`. -/
def rPhase (b r n : ℕ) (Q : MvPolynomial (Fin n) ℤ) (m : ℕ) : ℂ :=
  eC ((polyAt b n Q m : ℝ) / (r : ℝ))

/-- Base-`b` exterior label: the low `l` digits and the digits above position `n - l`.
For `l ≥ n` the label determines `m < b^n`, i.e. every digit is fixed (singleton cells). -/
def bLabel (b n l m : ℕ) : ℕ × ℕ := (m % b ^ l, m / b ^ (n - l))

/-- The cells of width `l` (labels of `m < b^n`). -/
def bCells (b n l : ℕ) : Finset (ℕ × ℕ) := (range (b ^ n)).image (bLabel b n l)

/-- Cell width `⌊a n⌋` for `a = 1/(K+2)`. -/
def bWidth (n K : ℕ) : ℕ := n / (K + 2)

/-- Envelope `C e^{-c Z(n)}` with `c = 1/(K+1)`, `C = K+1`. -/
def envZ (K n : ℕ) : ℝ := ((K : ℝ) + 1) * Real.exp (-(Z n / ((K : ℝ) + 1)))

/-- `∑_{1 ≤ m < b^n, m ∈ z ∩ [L,U)} f(m) e(Q(ε(m))/r)`. -/
def bCellSum (f : ℕ → ℝ) (b r n l : ℕ) (z : ℕ × ℕ) (Q : MvPolynomial (Fin n) ℤ)
    (L U : ℕ) : ℂ :=
  ∑ m ∈ (range (b ^ n)).filter (fun m => 1 ≤ m ∧ bLabel b n l m = z ∧ L ≤ m ∧ m < U),
    ((f m : ℝ) : ℂ) * rPhase b r n Q m

/-- `N^{-1} ∑_z |∑_{m ∈ z ∩ I_z} f(m) e(Q_z(ε(m))/r)|` for one choice of `(Q_z, I_z)` per cell. -/
def bCellTotal (f : ℕ → ℝ) (b r n l : ℕ) (Q : ℕ × ℕ → MvPolynomial (Fin n) ℤ)
    (L U : ℕ × ℕ → ℕ) : ℝ :=
  ((b : ℝ) ^ n)⁻¹ * ∑ z ∈ bCells b n l, ‖bCellSum f b r n l z (Q z) (L z) (U z)‖

/-- A list of congruences `Q_j(ε(m)) ≡ v_j (mod r)`, `j < t`. -/
structure CongList (n : ℕ) where
  t : ℕ
  Q : Fin t → MvPolynomial (Fin n) ℤ
  v : Fin t → ℤ

/-- Every polynomial of every list has total degree at most `d`. -/
def CongDeg {n : ℕ} (d : ℕ) (cs : ℕ × ℕ → CongList n) : Prop :=
  ∀ z (j : Fin (cs z).t), ((cs z).Q j).totalDegree ≤ d

/-- `m ∈ S`: `1 ≤ m < b^n`, `m ∈ I_z` and `m` solves the list of its own cell `z`
(`S` is the union over the cells `z` of the solutions in `z ∩ I_z`). -/
def inS (b r n l : ℕ) (L U : ℕ × ℕ → ℕ) (cs : ℕ × ℕ → CongList n) (m : ℕ) : Prop :=
  1 ≤ m ∧ m < b ^ n ∧ L (bLabel b n l m) ≤ m ∧ m < U (bLabel b n l m) ∧
    ∀ j : Fin (cs (bLabel b n l m)).t,
      polyAt b n ((cs (bLabel b n l m)).Q j) m ≡ (cs (bLabel b n l m)).v j [ZMOD (r : ℤ)]

/-- The finite set `S ⊂ [1, b^n)`. -/
def Sset (b r n l : ℕ) (L U : ℕ × ℕ → ℕ) (cs : ℕ × ℕ → CongList n) : Finset ℕ :=
  (range (b ^ n)).filter (inS b r n l L U cs)

/-- Clause 1 of `cor:base` (cells) for the constants coded by `K`. -/
def corBaseCells (b r d K : ℕ) : Prop :=
  ∀ f ∈ ({fun m => vM m - lamSieve (Wbr b r) m, weightMob, weightLiouville} : Set (ℕ → ℝ)),
    ∀ n : ℕ, 1 ≤ n → ∀ (Q : ℕ × ℕ → MvPolynomial (Fin n) ℤ) (L U : ℕ × ℕ → ℕ),
      (∀ z, (Q z).totalDegree ≤ d) →
        bCellTotal f b r n (bWidth n K) Q L U ≤ envZ K n

/-- Clause 2 of `cor:base`: `|∑_{m∈S} Λ(m) - M_S| ≤ C N e^{-cZ(n)}`, uniformly in the lists. -/
def corBasePrimes (b r d K : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (L U : ℕ × ℕ → ℕ) (cs : ℕ × ℕ → CongList n), CongDeg d cs →
    |∑ m ∈ Sset b r n (bWidth n K) L U cs, vM m -
        ∑ m ∈ Sset b r n (bWidth n K) L U cs, lamSieve (Wbr b r) m| ≤
      (b : ℝ) ^ n * envZ K n

/-- Clause 3 of `cor:base`: the ordinary-prime count of `S` against
`∑_{m ∈ S, m ≥ 2} Λ_W(m)/log m`, error `O_{b,r,d}(N e^{-cZ(n)}/log N)` (same `c`). -/
def corBaseCount (b r d K : ℕ) : Prop :=
  ∃ C' > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ (L U : ℕ × ℕ → ℕ) (cs : ℕ × ℕ → CongList n),
    CongDeg d cs →
      |(((Sset b r n (bWidth n K) L U cs).filter Nat.Prime).card : ℝ) -
          ∑ m ∈ (Sset b r n (bWidth n K) L U cs).filter (fun m => 2 ≤ m),
            lamSieve (Wbr b r) m / Real.log (m : ℝ)| ≤
        C' * (b : ℝ) ^ n * Real.exp (-(Z n / ((K : ℝ) + 1))) / Real.log ((b : ℝ) ^ n)

/-- Clause 4 of `cor:base`: if `M_S ≥ 2 C N e^{-cZ(n)}` then, for all large `n`,
`S` holds at least `M_S / (4 log N)` primes. -/
def corBaseMany (b r d K : ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (L U : ℕ × ℕ → ℕ) (cs : ℕ × ℕ → CongList n),
    CongDeg d cs →
      2 * ((b : ℝ) ^ n * envZ K n) ≤
          ∑ m ∈ Sset b r n (bWidth n K) L U cs, lamSieve (Wbr b r) m →
        (∑ m ∈ Sset b r n (bWidth n K) L U cs, lamSieve (Wbr b r) m) /
            (4 * Real.log ((b : ℝ) ^ n)) ≤
          (((Sset b r n (bWidth n K) L U cs).filter Nat.Prime).card : ℝ)

/-- Clause 5 of `cor:base`: for fixed `H` with `W ∣ W_H = ∏_{p ≤ H} p`, replacing `Λ_W`
by `Λ_H` in the cell estimate costs an additional `O_{b,r,d,H}(e^{-c_{b,r,d,H} n})`. -/
def corBaseSieve (b r d K : ℕ) : Prop :=
  ∀ H : ℕ, Wbr b r ∣ primorial H → ∃ c' > (0 : ℝ), ∃ C' > (0 : ℝ),
    ∀ n : ℕ, 1 ≤ n → ∀ (Q : ℕ × ℕ → MvPolynomial (Fin n) ℤ) (L U : ℕ × ℕ → ℕ),
      (∀ z, (Q z).totalDegree ≤ d) →
        bCellTotal (fun m => vM m - lamSieve (primorial H) m) b r n (bWidth n K) Q L U ≤
          envZ K n + C' * Real.exp (-c' * (n : ℝ))

/-- Body of `thm_signed_part_interval` for the supplied constant function `k` (rule E, at2). -/
def thm_signed_part_interval_at (k : ℕ → ℕ) : Prop :=
  ∀ ν ∈ ({weightMob, weightLiouville} : Set (ℕ → ℝ)), ∀ d : ℕ, 1 ≤ d →
    ∀ n : ℕ, 1 ≤ n → ∀ P : Phase n, degreeLE d P → ∀ L U : ℕ, 1 ≤ L → U ≤ 2 ^ n →
      ((2 : ℝ) ^ n)⁻¹ * ‖∑ m ∈ Ico L U, ((ν m : ℝ) : ℂ) * phaseAt P m‖ ≤ envZ (k d) n

/-- Body of `cor_base_part_cells` for the supplied constant function `k` (rule E, at2). -/
def cor_base_part_cells_at (k : ℕ × ℕ × ℕ → ℕ) : Prop :=
  ∀ b r d : ℕ, 2 ≤ b → 2 ≤ r → 1 ≤ d → corBaseCells b r d (k (b, r, d))

/-- Body of `cor_base_part_primes` for the supplied constant function `k` (rule E, at2). -/
def cor_base_part_primes_at (k : ℕ × ℕ × ℕ → ℕ) : Prop :=
  ∀ b r d : ℕ, 2 ≤ b → 2 ≤ r → 1 ≤ d → corBasePrimes b r d (k (b, r, d))

/-- Body of `cor_base_part_count` for the supplied constant function `k` (rule E, at2). -/
def cor_base_part_count_at (k : ℕ × ℕ × ℕ → ℕ) : Prop :=
  ∀ b r d : ℕ, 2 ≤ b → 2 ≤ r → 1 ≤ d → corBaseCount b r d (k (b, r, d))

/-- Body of `cor_base_part_many` for the supplied constant function `k` (rule E, at2). -/
def cor_base_part_many_at (k : ℕ × ℕ × ℕ → ℕ) : Prop :=
  ∀ b r d : ℕ, 2 ≤ b → 2 ≤ r → 1 ≤ d → corBaseMany b r d (k (b, r, d))

/-- Body of `cor_base_part_sieve` for the supplied constant function `k` (rule E, at2). -/
def cor_base_part_sieve_at (k : ℕ × ℕ × ℕ → ℕ) : Prop :=
  ∀ b r d : ℕ, 2 ≤ b → 2 ≤ r → 1 ≤ d → corBaseSieve b r d (k (b, r, d))

/-- Body of `cor_base` for the supplied constant function `k` (rule E, at2). -/
def cor_base_at (k : ℕ × ℕ × ℕ → ℕ) : Prop :=
  ∀ b r d : ℕ, 2 ≤ b → 2 ≤ r → 1 ≤ d →
    corBaseCells b r d (k (b, r, d)) ∧ corBasePrimes b r d (k (b, r, d)) ∧
      corBaseCount b r d (k (b, r, d)) ∧ corBaseMany b r d (k (b, r, d)) ∧
        corBaseSieve b r d (k (b, r, d))

/-! ## Frozen Headline Specifications (`thm:signed`, `cor:base`) -/

/-!
@spec-paper: series/H1/frozen/Paper1-v2.FROZEN-f6687458.tex
@spec-md5: f668745876eb00805bc83b016c4faa57
@spec-lines: 138-149
@spec-sha256: f5191678114600c6e8ed3ad1ac83f3bdec47f85f1bf8629941c0b1d389a84ed4
@spec-label: thm:signed
-/
def thm_signed_part_interval : Prop :=
  ∃ k : ℕ → ℕ, Computable k ∧ thm_signed_part_interval_at k

/-!
@spec-paper: series/H1/frozen/Paper1-v2.FROZEN-f6687458.tex
@spec-md5: f668745876eb00805bc83b016c4faa57
@spec-lines: 138-149
@spec-sha256: f5191678114600c6e8ed3ad1ac83f3bdec47f85f1bf8629941c0b1d389a84ed4
@spec-label: thm:signed
-/
def thm_signed_part_gowers : Prop :=
  ∀ ν ∈ ({weightMob, weightLiouville} : Set (ℕ → ℝ)), ∀ d : ℕ, 1 ≤ d →
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      wordGowersNorm n (d + 1) (fun x => ((ν (wordNat x) : ℝ) : ℂ)) ≤ ε

/-!
@spec-paper: series/H1/frozen/Paper1-v2.FROZEN-f6687458.tex
@spec-md5: f668745876eb00805bc83b016c4faa57
@spec-lines: 138-149
@spec-sha256: f5191678114600c6e8ed3ad1ac83f3bdec47f85f1bf8629941c0b1d389a84ed4
@spec-label: thm:signed
-/
def thm_signed : Prop :=
  thm_signed_part_interval ∧ thm_signed_part_gowers

/-!
@spec-paper: series/H1/frozen/Paper1-v2.FROZEN-f6687458.tex
@spec-md5: f668745876eb00805bc83b016c4faa57
@spec-lines: 50-72
@spec-sha256: 95505147dd769f8cf586cc7cf05d4b84110de7353991194678cdcd507fa92198
@spec-label: cor:base
-/
def cor_base_part_cells : Prop :=
  ∃ k : ℕ × ℕ × ℕ → ℕ, Computable k ∧ cor_base_part_cells_at k

/-!
@spec-paper: series/H1/frozen/Paper1-v2.FROZEN-f6687458.tex
@spec-md5: f668745876eb00805bc83b016c4faa57
@spec-lines: 50-72
@spec-sha256: 95505147dd769f8cf586cc7cf05d4b84110de7353991194678cdcd507fa92198
@spec-label: cor:base
-/
def cor_base_part_primes : Prop :=
  ∃ k : ℕ × ℕ × ℕ → ℕ, Computable k ∧ cor_base_part_primes_at k

/-!
@spec-paper: series/H1/frozen/Paper1-v2.FROZEN-f6687458.tex
@spec-md5: f668745876eb00805bc83b016c4faa57
@spec-lines: 50-72
@spec-sha256: 95505147dd769f8cf586cc7cf05d4b84110de7353991194678cdcd507fa92198
@spec-label: cor:base
-/
def cor_base_part_count : Prop :=
  ∃ k : ℕ × ℕ × ℕ → ℕ, Computable k ∧ cor_base_part_count_at k

/-!
@spec-paper: series/H1/frozen/Paper1-v2.FROZEN-f6687458.tex
@spec-md5: f668745876eb00805bc83b016c4faa57
@spec-lines: 50-72
@spec-sha256: 95505147dd769f8cf586cc7cf05d4b84110de7353991194678cdcd507fa92198
@spec-label: cor:base
-/
def cor_base_part_many : Prop :=
  ∃ k : ℕ × ℕ × ℕ → ℕ, Computable k ∧ cor_base_part_many_at k

/-!
@spec-paper: series/H1/frozen/Paper1-v2.FROZEN-f6687458.tex
@spec-md5: f668745876eb00805bc83b016c4faa57
@spec-lines: 50-72
@spec-sha256: 95505147dd769f8cf586cc7cf05d4b84110de7353991194678cdcd507fa92198
@spec-label: cor:base
-/
def cor_base_part_sieve : Prop :=
  ∃ k : ℕ × ℕ × ℕ → ℕ, Computable k ∧ cor_base_part_sieve_at k

/-!
@spec-paper: series/H1/frozen/Paper1-v2.FROZEN-f6687458.tex
@spec-md5: f668745876eb00805bc83b016c4faa57
@spec-lines: 50-72
@spec-sha256: 95505147dd769f8cf586cc7cf05d4b84110de7353991194678cdcd507fa92198
@spec-label: cor:base
-/
def cor_base : Prop :=
  ∃ k : ℕ × ℕ × ℕ → ℕ, Computable k ∧ cor_base_at k

end

end DigitSums.H1A.Spec
