/-
  ReadB/Spec.lean — FROZEN SPECIFICATION (lane P7, written 20 Dec 2026 before any proof).

  Paper: series/READB-NOVELTY/paper-v1.1/readb-paper.tex
    "Boolean nondeterministic branching programs with one linear-length accepting path
     per input need exponential size" (17 Dec 2026).

  This file contains only definitions and the target statements as `Prop`s; it contains
  no proofs and no `sorry`.  The line-by-line match with the paper is in SPEC-NOTES.md.
  Change it only with a written reason recorded in SPEC-NOTES.md (section "Spec changes").
-/
import Mathlib

open Polynomial Finset

namespace ReadB

/-! ## Words and literals (paper §1.1, §1.2, §2.1) -/

/-- A word on `n` Boolean variables `x_0, …, x_{n-1}`. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- A literal `x_i` (`val = true`) or `¬x_i` (`val = false`). -/
structure Lit (n : ℕ) where
  var : Fin n
  val : Bool
deriving DecidableEq

/-- A literal is true at `x`. -/
def Lit.holds {n : ℕ} (l : Lit n) (x : Word n) : Prop := x l.var = l.val

/-! ## Nondeterministic branching programs (paper §1.1, displayed definition) -/

/-- An edge between vertices `src → dst` of a program with `m` vertices; it is
unconditional (`lab = none`) or labelled by a literal. -/
structure Edge (n m : ℕ) where
  src : Fin m
  dst : Fin m
  lab : Option (Lit n)
deriving DecidableEq

/-- `IsWalk E u w v`: the list `w` of edges of `E` is a directed walk from `u` to `v`. -/
def IsWalk {n m : ℕ} (E : List (Edge n m)) : Fin m → List (Edge n m) → Fin m → Prop
  | u, [], v => u = v
  | u, e :: es, v => e ∈ E ∧ e.src = u ∧ IsWalk E e.dst es v

/-- A nondeterministic branching program on `n` Boolean variables: a finite directed
acyclic (multi)graph with a source and a sink, each edge unconditional or labelled by a
literal.  Edges form a list, so parallel copies are allowed and counted. -/
structure BP (n : ℕ) where
  m : ℕ
  edges : List (Edge n m)
  source : Fin m
  sink : Fin m
  acyclic : ∀ (u : Fin m) (w : List (Edge n m)), IsWalk edges u w u → w = []

/-- Size = number of vertices + number of edges. -/
def BP.size {n : ℕ} (B : BP n) : ℕ := B.m + B.edges.length

/-- The literals tested along a list of edges, in order, with repetition. -/
def lits {n m : ℕ} (w : List (Edge n m)) : List (Lit n) := w.filterMap Edge.lab

/-- Cost of a path: its number of labelled edges, counted with repetition. -/
def cost {n m : ℕ} (w : List (Edge n m)) : ℕ := (lits w).length

/-- A source-to-sink path of `B`. -/
def BP.IsPath {n : ℕ} (B : BP n) (w : List (Edge n B.m)) : Prop :=
  IsWalk B.edges B.source w B.sink

/-- An accepting path for `x`: a source-to-sink path all of whose literals are true at `x`. -/
def BP.AcceptingPath {n : ℕ} (B : BP n) (x : Word n) (w : List (Edge n B.m)) : Prop :=
  B.IsPath w ∧ ∀ l ∈ lits w, l.holds x

/-- `B` accepts `x` if `x` has an accepting path. -/
def BP.Accepts {n : ℕ} (B : BP n) (x : Word n) : Prop := ∃ w, B.AcceptingPath x w

/-- A path is consistent if it never tests both `x_i` and `¬x_i`. -/
def Consistent {n m : ℕ} (w : List (Edge n m)) : Prop :=
  ∀ l ∈ lits w, ∀ l' ∈ lits w, l.var = l'.var → l.val = l'.val

/-- Semantic read-`b`: along every consistent source-to-sink path no variable is tested
more than `b` times (inconsistent paths are unrestricted). -/
def BP.SemanticReadB {n : ℕ} (B : BP n) (b : ℕ) : Prop :=
  ∀ w, B.IsPath w → Consistent w → ∀ i : Fin n, (lits w).countP (fun l => l.var = i) ≤ b

/-! ## Terms, DNFs, rectangles (paper §1.2, §2.1) -/

/-- A term: a finite set of literals. -/
abbrev Term (n : ℕ) := Finset (Lit n)

/-- A term contains no complementary pair. -/
def Term.Consistent {n : ℕ} (t : Term n) : Prop :=
  ∀ l ∈ t, ∀ l' ∈ t, l.var = l'.var → l.val = l'.val

/-- Tested set `S(t)`. -/
def Term.tested {n : ℕ} (t : Term n) : Finset (Fin n) := t.image Lit.var

/-- Width = size of the tested set. -/
def Term.width {n : ℕ} (t : Term n) : ℕ := t.tested.card

/-- `x` satisfies `t`. -/
def Term.Sat {n : ℕ} (t : Term n) (x : Word n) : Prop := ∀ l ∈ t, l.holds x

/-- A DNF: a finite set of terms. -/
abbrev DNF (n : ℕ) := Finset (Term n)

/-- `x` satisfies the DNF if it satisfies one of its terms. -/
def DNF.Sat {n : ℕ} (F : DNF n) (x : Word n) : Prop := ∃ t ∈ F, t.Sat x

open Classical in
/-- The intersection of `F_1, …, F_k`: words satisfying all of them. -/
noncomputable def inter {n k : ℕ} (F : Fin k → DNF n) : Finset (Word n) :=
  univ.filter fun x => ∀ j, (F j).Sat x

/-- The word that is `y` on `A`, `z` on `B` and `ξ` elsewhere (`A`, `B` disjoint). -/
def rectWord {n : ℕ} (A B : Finset (Fin n)) (ξ : Word n) (y : A → Bool) (z : B → Bool) :
    Word n :=
  fun i => if h : i ∈ A then y ⟨i, h⟩ else if h' : i ∈ B then z ⟨i, h'⟩ else ξ i

/-- `S` contains a rectangle of leg size at least `D`: disjoint nonempty `A, B`, a word `ξ`,
lists `Y ⊆ {0,1}^A`, `Z ⊆ {0,1}^B` of distinct fillings with `min(|Y|,|Z|) ≥ D`, all of
whose `|Y||Z|` words lie in `S`. -/
def HasRect {n : ℕ} (S : Set (Word n)) (D : ℝ) : Prop :=
  ∃ (A B : Finset (Fin n)) (ξ : Word n) (Y : Finset (A → Bool)) (Z : Finset (B → Bool)),
    Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧ D ≤ Y.card ∧ D ≤ Z.card ∧
    ∀ y ∈ Y, ∀ z ∈ Z, rectWord A B ξ y z ∈ S

/-! ## The explicit language 𝒫 (paper §9, "Definition of 𝒫") -/

/-- Bits `b_0 … b_{k-1}` as the polynomial `∑ b_j y^j` over `𝔽₂` (coefficient vector,
least significant coefficient first). -/
noncomputable def bitsPoly (bs : List Bool) : (ZMod 2)[X] :=
  ∑ j : Fin bs.length, if bs.get j then (X : (ZMod 2)[X]) ^ (j : ℕ) else 0

/-- Bits read as a binary integer, most significant bit first. -/
def bitsNat (bs : List Bool) : ℕ := bs.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

/-- The `len` bits of `u` starting at position `start` (0-based). -/
def seg (u : List Bool) (start len : ℕ) : List Bool := (u.drop start).take len

/-- Bitwise exclusive-or of the blocks `blk 0, …, blk (s-1)`, each of length `n`. -/
def xorBlocks (n s : ℕ) (blk : ℕ → List Bool) : List Bool :=
  (List.range s).foldl (fun acc p => List.zipWith xor acc (blk p)) (List.replicate n false)

/-- The language 𝒫 ⊆ {0,1}^* (paper §9).  For `u` of length `N`, `ℓ = ⌈log₂(N+1)⌉`;
the first `2ℓ` bits are `D` and `β`; reject if `D < 2`; `s = D²+1`; `n` is the largest
integer with `2ℓ + 2sn ≤ N` (reject if none, or `n < 1`, or `β ∉ [1,n]`); then come `n`
bits for the monic modulus `g`, `D²n` bits for `a_0,…,a_{D²-1}`, and `sn` bits for the
blocks `x^{(1)},…,x^{(s)}`; remaining bits are ignored.  Accept iff the first `β`
coefficients of `∑ a_i ξ^i mod g` vanish, `ξ` the exclusive-or of the blocks. -/
def InP (u : List Bool) : Prop :=
  let N := u.length
  let ℓ := Nat.clog 2 (N + 1)
  let D := bitsNat (seg u 0 ℓ)
  let β := bitsNat (seg u ℓ ℓ)
  let s := D ^ 2 + 1
  let n := (N - 2 * ℓ) / (2 * s)
  2 ≤ D ∧ 2 * ℓ ≤ N ∧ 1 ≤ n ∧ 1 ≤ β ∧ β ≤ n ∧
    let g : (ZMod 2)[X] := X ^ n + bitsPoly (seg u (2 * ℓ) n)
    let a : ℕ → (ZMod 2)[X] := fun i => bitsPoly (seg u (2 * ℓ + n + i * n) n)
    let ξ : (ZMod 2)[X] :=
      bitsPoly (xorBlocks n s fun p => seg u (2 * ℓ + n + D ^ 2 * n + p * n) n)
    let val : (ZMod 2)[X] := (∑ i ∈ range (D ^ 2), a i * ξ ^ i) %ₘ g
    ∀ j < β, val.coeff j = 0

/-! ## Target statements -/

/-- Theorem 1.1 (thm:main), for a given language `P` (to be instantiated with `InP`).
For every fixed `C ≥ 1` there is `c_C > 0` such that for all sufficiently large `N`: a
program on `N` variables that accepts exactly the length-`N` words of `P`, each of which
has an accepting path of cost `≤ CN`, has size `≥ exp(c_C N)`. -/
def MainStatement (P : List Bool → Prop) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ B : BP N,
    (∀ x : Word N, B.Accepts x ↔ P (List.ofFn x)) →
    (∀ x : Word N, P (List.ofFn x) → ∃ w, B.AcceptingPath x w ∧ (cost w : ℝ) ≤ C * N) →
    Real.exp (c * N) ≤ B.size

/-- Corollary 1.2 (cor:readb), for a given language `P`. -/
def ReadBStatement (P : List Bool → Prop) : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ B : BP N,
    B.SemanticReadB b →
    (∀ x : Word N, B.Accepts x ↔ P (List.ofFn x)) →
    Real.exp (c * N) ≤ B.size

/-- Theorem 1.4 (thm:rect). -/
def RectStatement : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∃ k : ℕ, 2 ≤ k ∧ ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ F : Fin k → DNF n,
      (∀ j, ∀ t ∈ F j, t.Consistent ∧ (t.width : ℝ) ≤ L * n / k) →
      (2 : ℝ) ^ n * Real.exp (-(c * n)) ≤ (inter F).card →
      HasRect {x | x ∈ inter F} (Real.exp (c * n))

open Classical in
/-- Theorem 1.5 (thm:density), branching-program half.  (The circuit half is stated in the
paper as well; it is not part of this spec — see SPEC-NOTES.md.) -/
def DensityStatementBP : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ D : ℕ, 2 ≤ D → Real.log D ≤ ε * n →
    ∀ f : Word n → Prop, ¬ HasRect {x | f x} D →
    ∀ B : BP n, (∀ x, B.Accepts x → f x) → (B.size : ℝ) ≤ Real.exp (ε * n) →
      (((univ : Finset (Word n)).filter
          (fun x => ∃ w, B.AcceptingPath x w ∧ (cost w : ℝ) ≤ C * n)).card : ℝ)
        < 2 ^ n * Real.exp (-(ε * n))

/-- The final targets of lane P7:
`MainStatement InP`, `ReadBStatement InP`, `RectStatement`, `DensityStatementBP`. -/
def P7Targets : Prop :=
  MainStatement InP ∧ ReadBStatement InP ∧ RectStatement ∧ DensityStatementBP

end ReadB
