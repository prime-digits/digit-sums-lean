import Mathlib
import DigitSums.H1.EndBlockDigits
import DigitSums.H1.D1220.EBCharReduce

/-!
# D1220.EB — statements of prop:base-endblock (row 4.2) and prop:base-endblock-char (row 4.3)

Paper 1 v4.3, l. 1355–1366 (twisted end-block cylinders), l. 1402–1414 (prop:base-endblock),
l. 1455–1464 (prop:base-endblock-char); identical to FROZEN-STATEMENTS.md §4.2, §4.3.

No Lean statement of either proposition existed in the repo (grep `base_endblock`,
`BaseEndblock`, `endblock_char`: no hits), so they are stated here.

Conventions.
* The cylinder is the repo's `EndBlock.TwCyl` (`f = 1_Z ∏_t e(u_t x_{R_t}/r_0)`, `f = C.g b`).
  `IsTwEndBlock b n κ r0 C` records the paper's conditions: `Z ⊆ [0,n)`, `Z ⊇ [0,⌈κn⌉) ∪
  [n-⌈κn⌉,n)`, at most `n^{0.4}` further prescribed positions, units digit prescribed and prime
  to `b`, `T ≤ n^{0.4}` pairwise disjoint free intervals (inside the free positions), denominator
  `C.r0 = r0`.  The fields are those of `StructDecompTerminal.IsEndBlockCyl` with
  `c = ⌈κn⌉`, `K1 = Truns = ⌊n^{0.4}⌋` (cardinals are integers), `r' = r0`, plus the units
  digit; `IsEndBlockCyl.inside` (runs avoid the collars) is implied by `free` and `collar_sub`.
* `M_f = #(Z ∩ [0,N)) = cardZ b n Z dv`, `N = b^n`, weight `Λ f`.
* `≪_{b,r0,W0,A}` is read as: `∃ K` (depending on `b, r0, W0, A` only) with the bound for
  every `n ≥ 1` and every admissible cylinder.
* "`W_0` a fixed multiple of `rad(b r_0)`": `W_0 ≠ 0` and every prime factor of `b r_0`
  divides `W_0`.
* `max_{(c,q)=1}` is expressed through an arbitrary choice `c : ℕ → ℕ` with `(c q, q) = 1`.
* `κ_*` depends on `b` only (quantified before `r_0, W_0, A`), as in the paper.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace D1220.EB

open DigitSums.H1.EndBlock

/-- The two end collars `[0,c) ∪ [n-c,n)`. -/
def collar2 (n c : ℕ) : Finset ℕ := range c ∪ Ico (n - c) n

/-- `C` is a twisted end-block cylinder of width `κ` and denominator `r0` on `n` base-`b`
digits (Paper 1, l. 1355–1366). -/
structure IsTwEndBlock (b n : ℕ) (κ : ℝ) (r0 : ℕ) (C : TwCyl) : Prop where
  Zsub : C.Z ⊆ range n
  collar_sub : collar2 n ⌈κ * n⌉₊ ⊆ C.Z
  interior : ((C.Z \ collar2 n ⌈κ * n⌉₊).card : ℝ) ≤ (n : ℝ) ^ (0.4 : ℝ)
  units : 0 ∈ C.Z ∧ Nat.Coprime (C.dv 0) b
  runs : (C.T : ℝ) ≤ (n : ℝ) ^ (0.4 : ℝ)
  disj : C.Disj
  free : ∀ t, ∀ k < C.len t, C.st t + k ∉ C.Z
  r0eq : C.r0 = r0

/-- The weight `Λ f` as a complex function. -/
def LamF (b : ℕ) (C : TwCyl) (m : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt m : ℂ) * C.g b m

/-- `M_f`. -/
def Mf (b n : ℕ) (C : TwCyl) : ℝ := (cardZ b n C.Z C.dv : ℝ)

/-- `D = exp(n/160000)` (as the integer range bound `⌊D⌋`). -/
def Dn (n : ℕ) : ℕ := ⌊Real.exp ((n : ℝ) / 160000)⌋₊

/-- `W_0` is a nonzero multiple of `rad(b r_0)`. -/
def RadMultiple (b r0 W0 : ℕ) : Prop := W0 ≠ 0 ∧ (b * r0).primeFactors ⊆ W0.primeFactors

/-- Left side of prop:base-endblock-char:
`Σ_{1<q*≤exp(n/160000),(q*,W0)=1} φ(q*)⁻¹ Σ^*_{χ* mod q*} |Σ_{m<N} Λ(m) f(m) χ*(m)|`. -/
def charLHS (b n W0 : ℕ) (C : TwCyl) : ℝ :=
  ∑ d ∈ (Icc 2 (Dn n)).filter (fun d => Nat.Coprime d W0),
    ((d.totient : ℝ))⁻¹ * primSum (LamF b C) (b ^ n) d

/-- Left side of prop:base-endblock: `Σ_{1<q≤exp(n/160000),(q,W0)=1} |Δ_f(q,c_q)|`. -/
def progLHS (b n W0 : ℕ) (C : TwCyl) (c : ℕ → ℕ) : ℝ :=
  ∑ q ∈ (Icc 2 (Dn n)).filter (fun q => Nat.Coprime q W0), ‖Delta (LamF b C) (b ^ n) q (c q)‖

/-- **prop:base-endblock-char** (Paper 1 v4.3 l. 1455; FROZEN §4.3). -/
def Spec_BaseEndblockChar : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ κs : ℝ, 0 < κs ∧
    ∀ r0 W0 : ℕ, 1 ≤ r0 → Nat.Coprime r0 b → RadMultiple b r0 W0 →
    ∀ A : ℝ, 0 < A → ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ κ : ℝ, κ ≤ κs → ∀ C : TwCyl,
      IsTwEndBlock b n κ r0 C →
        charLHS b n W0 C ≤ K * Mf b n C * (n : ℝ) ^ (-A)

/-- **prop:base-endblock** (Paper 1 v4.3 l. 1402; FROZEN §4.2). -/
def Spec_BaseEndblock : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ κs : ℝ, 0 < κs ∧
    ∀ r0 W0 : ℕ, 1 ≤ r0 → Nat.Coprime r0 b → RadMultiple b r0 W0 →
    ∀ A : ℝ, 0 < A → ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ κ : ℝ, κ ≤ κs → ∀ C : TwCyl,
      IsTwEndBlock b n κ r0 C → ∀ c : ℕ → ℕ, (∀ q, Nat.Coprime (c q) q) →
        progLHS b n W0 C c ≤ K * Mf b n C * (n : ℝ) ^ (-A)

/-- The progression sum is controlled by the character sum (instance of `sum_Delta_le`). -/
theorem progLHS_le (b n W0 : ℕ) (C : TwCyl) (c : ℕ → ℕ) (hc : ∀ q, Nat.Coprime (c q) q) :
    progLHS b n W0 C c ≤
      (∑ k ∈ Icc 1 (Dn n), ((k.totient : ℝ))⁻¹) * charLHS b n W0 C +
      ∑ q ∈ (Icc 2 (Dn n)).filter (fun q => Nat.Coprime q W0),
        (q : ℝ) * ((q.totient : ℝ))⁻¹ * nonCopMass (LamF b C) (b ^ n) q :=
  sum_Delta_le (LamF b C) (b ^ n) (Dn n) W0 c hc

end D1220.EB
