import DigitSums.H1.D1220.B3Nodes
import DigitSums.H1.TypeIBoxNorm

/-!
# D1220 / (b3): the high-part node `Node_DecompHigh` split into the paper's ingredients

Paper 1 v4.3, proof of `thm:typeI-level-one` (l.1769-2003), the paragraph l.1790-1800 and
Step 1 (l.1830-1857).  The previous seat's node `Node_DecompHigh` asserted the existence of a
terminal combination `T` with a Type I bound for `F - T`; with `T = 0` it is shell-level (b3),
so it was not strictly smaller than (b3).  Here it is DERIVED (`node_decompHigh_of_parts`) from
three nodes, none of which mentions Type I sums of polynomial cells:

* `Node_StructDecomp` (a): the content of `prop:struct-decomp` used at l.1790-1800, as an
  identity of digit functions on the shell: `F = Σ_E E + E_bad + T`, each high part `E` in the
  explicit sampler class `SamplerClass` (l.391-401 and rem:nonunit-slopes, radix `B = b^h`) with
  `M_E u_E^{1/2} ≤ n^{-A'}`, the bad specializations `E_bad` bounded cellwise on the cells of
  l.1849-1851, and `T` a well-formed terminal combination (eq:T-pointwise).  No Type I sum.
* `Node_SamplerTypeI` (b): Step 1 for ANY function of the sampler class: the Type I sum is
  `≪ n^C N (M u^{1/2} + (M + M_0) b^{-cn})` (one-slope column bound of prop:sampler and
  rem:nonunit-slopes, the `s > B^{η_1 n_B}` tail, exceptional slopes).  It says nothing about
  polynomial cells.
* `Node_CellTriv`: eq:triv-cell summed over cells (elementary counting, l.1816-1828).

Why each is strictly smaller than (b3):
* (a) contains no Type I sum, no modulus `q` and no weight `α`; it is a statement about the
  digit expansion of `F` only.
* (b) is a statement about the class `SamplerClass`, defined by block tables and Cartesian
  cyclic box norms.  It gives a saving only when the distinguished table has small box norm;
  for the degree-`1` cell `e(x_k(m)/r)` (`x_k` one block word, `(r,b) = 1`) the table carrying
  `x_k` has box norm `≥ c(r) > 0` independent of `n` (its largest Fourier coefficient on
  `ℤ/B^{len}` is `≫_r 1`), so (b) alone gives only `O(n^C N)` there.  The descent (a) is what
  moves `F` into the class with `M u^{1/2} ≤ n^{-A'}` (plus `T`).

Parameter-order point (reported, not changed): the sampler hypothesis `1 ≤ l ≤ wn + 1` on the
exterior label (l.392-393) forces the descent's label width below the sampler width; the paper
fixes the collar fraction `a` before shrinking `w` (l.1525-1533, eq:Ws-bound).  Node (a) below
takes `w` first and asks for labels of width `≤ w n_B + 1`, which is what prop:sampler needs.
* `Node_CellTriv` is a trivial (absolute-value) bound for functions supported cellwise with a
  mass bound; it has no cancellation content.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

/-! ## Blocks, tables, products (l.391-401, radix `B = b^h`, rem:nonunit-slopes) -/

/-- The modulus of a word of `len` radix-`B` digits: `(B^len - 1) + 1`, which is `B^len` for
`B ≥ 1` (written so that `NeZero` is automatic). -/
abbrev wmod (B len : ℕ) : ℕ := (B ^ len - 1) + 1

/-- A block structure: `nb` blocks `[bd k, bd (k+1))` of radix-`B` digit positions. -/
structure Blocks where
  nb : ℕ
  bd : ℕ → ℕ

/-- Length of block `k`. -/
def Blocks.len (P : Blocks) (k : Fin P.nb) : ℕ := P.bd (k.1 + 1) - P.bd k.1

/-- l.391-392: the blocks partition the `n_B` radix-`B` digits into at most `b_0` nonempty
intervals, each of width `≤ w n_B + 1`. -/
def Blocks.WF (P : Blocks) (nB b0 : ℕ) (w : ℝ) : Prop :=
  1 ≤ P.nb ∧ P.nb ≤ b0 ∧ P.bd 0 = 0 ∧ P.bd P.nb = nB ∧
  ∀ k < P.nb, P.bd k < P.bd (k + 1) ∧ ((P.bd (k + 1) - P.bd k : ℕ) : ℝ) ≤ w * nB + 1

/-- The block words `x_k(m) = ⌊m / B^{bd k}⌋ mod B^{len k}`. -/
def Blocks.words (P : Blocks) (B m : ℕ) : Fin P.nb → ℕ :=
  fun k => (m / B ^ P.bd k.1) % B ^ P.len k

/-- The word group `∏_k ℤ/B^{len k}` (cyclic addition within words, no carries between words). -/
abbrev WordGrp (P : Blocks) (B : ℕ) := (k : Fin P.nb) → ZMod (wmod B (P.len k))

/-- The projection onto the coordinate group of word `k`. -/
def wordProj (P : Blocks) (B : ℕ) (k : Fin P.nb) : WordGrp P B →+ WordGrp P B :=
  (AddMonoidHom.single (fun k => ZMod (wmod B (P.len k))) k).comp
    (Pi.evalAddMonoidHom (fun k => ZMod (wmod B (P.len k))) k)

/-- A table: a complex function of the named block words (l.389). -/
structure Table (nb : ℕ) where
  blk : Finset (Fin nb)
  fn : (Fin nb → ℕ) → ℂ

/-- A table has modulus at most one and depends only on the words of its blocks. -/
def Table.WF {nb : ℕ} (τ : Table nb) : Prop :=
  (∀ x, ‖τ.fn x‖ ≤ 1) ∧ ∀ x y : Fin nb → ℕ, (∀ k ∈ τ.blk, x k = y k) → τ.fn x = τ.fn y

/-- The Cartesian cyclic box norm `‖τ‖_{□(s)}` of a table, on the word group (l.337-341;
`DigitSums.H1.TypeI.boxNorm`). -/
noncomputable def tableBoxNorm (P : Blocks) (B : ℕ) (τ : Table P.nb) (s : Fin P.nb → ℕ) : ℝ :=
  DigitSums.H1.TypeI.boxNorm (wordProj P B) s (fun x => τ.fn (fun k => (x k).val))

/-- A product `c · G · ∏ (other tables)` with a distinguished table `G`. -/
structure Product (nb : ℕ) where
  c : ℂ
  dist : Table nb
  others : List (Table nb)

/-- Value of a product at the block words `x`. -/
noncomputable def Product.eval {nb : ℕ} (p : Product nb) (x : Fin nb → ℕ) : ℂ :=
  p.c * p.dist.fn x * (p.others.map (fun τ => τ.fn x)).prod

/-- l.396-401: at most `⌊S/2⌋` tables; the distinguished table is on `1 ≤ t ≤ D` blocks at
distance `≥ κ n_B` from either end; each other table omits one of those blocks; every
distinguished cyclic box norm of orders in `[2, S + 2D]` is at most `u`. -/
def Product.WF (P : Blocks) (B nB D S : ℕ) (κ u : ℝ) (p : Product P.nb) : Prop :=
  p.dist.WF ∧ (∀ τ ∈ p.others, τ.WF ∧ ¬ p.dist.blk ⊆ τ.blk) ∧
  1 ≤ p.dist.blk.card ∧ p.dist.blk.card ≤ D ∧ p.others.length + 1 ≤ S / 2 ∧
  (∀ k ∈ p.dist.blk, κ * nB ≤ (P.bd k.1 : ℝ) ∧ (P.bd (k.1 + 1) : ℝ) + κ * nB ≤ nB) ∧
  ∀ s : Fin P.nb → ℕ, (∀ k ∈ p.dist.blk, 2 ≤ s k ∧ s k ≤ S + 2 * D) →
    (∀ k ∉ p.dist.blk, s k = 0) → tableBoxNorm P B p.dist s ≤ u

/-- **The sampler class** (hypotheses of prop:sampler, l.391-401, in the grouped radix
`B = b^h` of rem:nonunit-slopes, on the shell `[b^{n-1}, b^n)`, all integers): `n_B = ⌈n/h⌉`;
a block partition; an exterior label fixing the low and high `l` radix-`B` digits,
`1 ≤ l ≤ w n_B + 1`; `|E| ≤ M_0`; on each label `E` is a sum of products of coefficient mass
`≤ M`, each well formed with distinguished norm `≤ u`.  Tables and coefficients may depend on
the label. -/
def SamplerClass (b h n nB b0 D S : ℕ) (w κ M M0 u : ℝ) (E : ℕ → ℂ) : Prop :=
  n ≤ h * nB ∧ h * nB < n + h ∧
  ∃ (P : Blocks) (l : ℕ) (prods : ℕ → ℕ → List (Product P.nb)),
    P.WF nB b0 w ∧ 1 ≤ l ∧ (l : ℝ) ≤ w * nB + 1 ∧
    (∀ m, b ^ (n - 1) ≤ m → m < b ^ n → ‖E m‖ ≤ M0) ∧
    ∀ lo hi : ℕ, (∀ p ∈ prods lo hi, p.WF P (b ^ h) nB D S κ u) ∧
      ((prods lo hi).map (fun p => ‖p.c‖)).sum ≤ M ∧
      ∀ m, b ^ (n - 1) ≤ m → m < b ^ n → m % (b ^ h) ^ l = lo → m / (b ^ h) ^ (nB - l) = hi →
        E m = ((prods lo hi).map (fun p => p.eval (P.words (b ^ h) m))).sum

/-! ## Bad specializations: functions bounded cellwise (l.1849-1851) -/

/-- `E_b` is bounded on the cell `{top l' digits = τ, bottom l' digits = ρ}` of the shell by
`μ τ ρ ≥ 0`. -/
def CellBad (b n l' : ℕ) (μ : ℕ → ℕ → ℝ) (Eb : ℕ → ℂ) : Prop :=
  (∀ τ ρ, 0 ≤ μ τ ρ) ∧
  ∀ m, b ^ (n - 1) ≤ m → m < b ^ n → ‖Eb m‖ ≤ μ (m / b ^ (n - l')) (m % b ^ l')

/-- The `M_z`-weighted mass `Σ_z μ_z M_z`, `M_z = b^{n-2l'}`. -/
noncomputable def cellMass (b n l' : ℕ) (μ : ℕ → ℕ → ℝ) : ℝ :=
  ∑ τ ∈ Finset.range (b ^ l'), ∑ ρ ∈ Finset.range (b ^ l'), μ τ ρ * ((b ^ (n - 2 * l') : ℕ) : ℝ)

/-! ## The three nodes -/

/-- **Node (a) `Node_StructDecomp`** (prop:struct-decomp as used at l.1790-1800, with the
parameter order of l.1525-1535: `D = max(d,2)` and the distance `κ` first, then the sampler width
`w`, then `h, S, b_0`; then `k, k'` in terms of the target saving `A'`): on the shell
`[b^{n-1}, b^n)`, `F = Σ_E E + E_b + T` exactly, with at most `N_E` high parts, each in the
sampler class with `M_E u_E^{1/2} ≤ n^{-A'}` and `M_E + M_{0,E} ≤ n^{C_m}` (l.1484 and l.1801:
`M_E ≪ n^{m_i k}`, `u_E ≤ n^{-cK_i k/2}`, `cK_i/4 > m_i + 3`); the bad specializations bounded
cellwise at depth `l' ≤ ⌈κ n⌉` with `μ ≤ n^{C_m}` and `Σ_z μ_z M_z ≤ N n^{-A'}`; and `T` a
well-formed terminal combination (eq:T-pointwise).  The polynomials may have `nv ≥ n`
variables (l.1503-1504). -/
def Node_StructDecomp (b r d : ℕ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ d →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
  ∃ (D : ℕ) (κs : ℝ), 2 ≤ D ∧ 0 < κs ∧ κs < 1 / 4 ∧
  ∀ w : ℝ, 0 < w → w < 1 →
  ∃ (h S b0 NE : ℕ), 1 ≤ h ∧
  ∀ A' : ℝ, 0 < A' →
  ∃ Kc cT Cm : ℝ,
    ∀ (n : ℕ), 1 ≤ n → ∀ (nv : ℕ), n ≤ nv →
    ∀ (t : ℕ) (Q : MvPolynomial (Fin nv) ℤ) (Qs : Fin t → MvPolynomial (Fin nv) ℤ)
      (vs : Fin t → ℤ), Q.totalDegree ≤ d → (∀ j, (Qs j).totalDegree ≤ d) →
    ∃ (nB : ℕ) (Es : List ((ℕ → ℂ) × ℝ × ℝ × ℝ)) (l' : ℕ) (μ : ℕ → ℕ → ℝ) (Eb : ℕ → ℂ)
      (T : List (ℂ × TwCyl)),
      Es.length ≤ NE ∧
      (∀ e ∈ Es, SamplerClass b h n nB b0 D S w κs e.2.1 e.2.2.1 e.2.2.2 e.1 ∧
        0 ≤ e.2.1 ∧ 0 ≤ e.2.2.1 ∧ 0 ≤ e.2.2.2 ∧
        e.2.1 * e.2.2.2 ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ (-A') ∧ e.2.1 + e.2.2.1 ≤ (n : ℝ) ^ Cm) ∧
      2 * l' ≤ n ∧ l' ≤ collar b ε n ∧ CellBad b n l' μ Eb ∧ (∀ τ ρ, μ τ ρ ≤ (n : ℝ) ^ Cm) ∧
      cellMass b n l' μ ≤ ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A') ∧
      TermWF b r n (collar b ε n) (Kc * Real.log n) cT T ∧
      ∀ m, b ^ (n - 1) ≤ m → m < b ^ n →
        polyCellTest b r nv t Q Qs vs m =
          (Es.map (fun e => e.1 m)).sum + Eb m + termEval b n (collar b ε n) T m

/-- **Node (b) `Node_SamplerTypeI`** (Step 1, l.1830-1848: the one-slope column bound of
prop:sampler and rem:nonunit-slopes at column exponent `ε`, the `s > B^{η_1 n_B}` tail and the
exceptional slopes): for every function of the sampler class on the shell, the Type I sum is
`≪ n^C N (M u^{1/2} + (M + M_0) b^{-cn})`.  Parameter order as in l.391-393 and l.1838:
`w = w(D, κ, ε)` first; the constants may depend on `D, κ, ε, w, h, S, b_0`. -/
def Node_SamplerTypeI (b r C0 : ℕ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ C0 →
  ∀ (D : ℕ) (κs ε : ℝ), 2 ≤ D → 0 < κs → κs < 1 / 4 → 0 < ε → ε < 1 / 100 →
  ∃ w0 : ℝ, 0 < w0 ∧ ∀ w : ℝ, 0 < w → w ≤ w0 → ∀ (h S b0 : ℕ), 1 ≤ h →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ (nB : ℕ) (M M0 u : ℝ) (E : ℕ → ℂ), 0 ≤ M → 0 ≤ M0 → 0 ≤ u →
      SamplerClass b h n nB b0 D S w κs M M0 u E →
      ∀ (L R : ℕ), b ^ (n - 1) ≤ L → L ≤ R → R ≤ b ^ n →
      ∀ (U0 Q0 : ℕ) (α : ℕ → ℂ),
        ((U0 : ℝ) * (Q0 : ℝ)) ≤ ((b ^ n : ℕ) : ℝ) ^ (1 - ε) →
        (∀ u, ‖α u‖ ≤ (tauK C0 u : ℝ)) →
        typeISum (radNat (b * r)) E (Finset.Ico L R) U0 Q0 α
          ≤ C * (n : ℝ) ^ C * ((b ^ n : ℕ) : ℝ) *
              (M * u ^ ((1 : ℝ) / 2) + (M + M0) * (b : ℝ) ^ (-(c * n)))

/-- **`Node_CellTriv`** (eq:triv-cell, l.1816-1828, summed over cells): for a function bounded
by `μ_z` on the cells of depth `l'` (`2l' ≤ n`), the Type I sum is
`≪ n^{C_5} Σ_z μ_z (M_z + U_0 Q_0)`.  Elementary (no cancellation). -/
def Node_CellTriv (b r C0 : ℕ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ C0 →
  ∃ C C5 : ℝ, 0 < C ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ (l' : ℕ), 2 * l' ≤ n → ∀ (μ : ℕ → ℕ → ℝ) (Eb : ℕ → ℂ),
      CellBad b n l' μ Eb →
      ∀ (L R : ℕ), b ^ (n - 1) ≤ L → L ≤ R → R ≤ b ^ n →
      ∀ (U0 Q0 : ℕ) (α : ℕ → ℂ), U0 ≤ b ^ n → Q0 ≤ b ^ n →
        (∀ u, ‖α u‖ ≤ (tauK C0 u : ℝ)) →
        typeISum (radNat (b * r)) Eb (Finset.Ico L R) U0 Q0 α
          ≤ C * (n : ℝ) ^ C5 * ∑ τ ∈ Finset.range (b ^ l'), ∑ ρ ∈ Finset.range (b ^ l'),
              μ τ ρ * (((b ^ (n - 2 * l') : ℕ) : ℝ) + (U0 : ℝ) * (Q0 : ℝ))

end D1220.B3
