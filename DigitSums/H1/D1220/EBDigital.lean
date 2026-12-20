import Mathlib
import DigitSums.H1.P1B1.TermFullDigital
import DigitSums.H1.D1220.EBAssembly

/-!
# D1220.EB — the concrete digital-savings node eq:eb-digital-base (Paper 1 v4.3, l. 1440–1444)

`B* := Σ_{1<u≤P², (u,b)=1, u∤r0} τ(u)²/√u · max_g Σ^*_{a mod u} |V_g(a/u)| ≪ exp(−c√n)`,
`P = exp(n/10000)`.

The `max_g` runs over the subcell cylinders `g` of l. 1430–1434: twisted cylinders on
`m' ≥ 0.48 n` digits with prescribed positions in `[0,n/100) ∪ [m'−n/100, m')` plus `≤ n^{0.4}`
others and `≤ n^{0.4}+2` runs, "whose interior depends only on `f` and `ξ`".  Since the max sits
*inside* the `u`-sum, it is formalized as an arbitrary choice `G : ℕ → TwCyl` (one cylinder per
`u`) of subcell cylinders sharing one interior (`SameInterior`).  Without the shared interior the
dyadic bound via lem:base-digits(ii) does not apply (the window must be the same for every
`g` in the max; the paper says the window is "independent of `χ, ν`").

`Node_DigitalConcrete b r0` is the concrete node; `digital_of_concrete` shows that it yields the
abstract `Node_Digital` bound `B* ≤ exp(−c' √n)` (with `c' = c/2`) for all large `n`.
It is NOT proved here (see the report: `digital_savings_explicit` reduces it to the existence of
a block list, an `l`-block family and windows for each subcell cylinder, plus a divisor bound
`τ(u) ≪_ε u^ε`).
-/

open Finset
open scoped BigOperators

noncomputable section

namespace D1220.EB

open DigitSums.H1.EndBlock DigitSums.H1.P1B1.TermFullDigital

/-- The collars `[0, ⌈n/100⌉) ∪ [m' − ⌈n/100⌉, m')` of a subcell cylinder. -/
def subCollar (n m' : ℕ) : Finset ℕ := range ⌈(n : ℝ) / 100⌉₊ ∪ Ico (m' - ⌈(n : ℝ) / 100⌉₊) m'

/-- Subcell cylinder `g` of the end-block cylinder (paper l. 1430–1434). -/
structure IsSubcell (b n r0 m' : ℕ) (g : TwCyl) : Prop where
  mlo : (0.48 : ℝ) * n ≤ m'
  mhi : m' ≤ n
  Zsub : g.Z ⊆ range m'
  interior : ((g.Z \ subCollar n m').card : ℝ) ≤ (n : ℝ) ^ (0.4 : ℝ)
  runs : (g.T : ℝ) ≤ (n : ℝ) ^ (0.4 : ℝ) + 2
  disj : g.Disj
  free : ∀ t, ∀ k < g.len t, g.st t + k ∉ g.Z
  runsIn : ∀ t, g.st t + g.len t ≤ m'
  r0eq : g.r0 = r0

/-- Two subcell cylinders with the same interior: same prescribed interior positions and digits,
same runs and phases. -/
def SameInterior (n m' : ℕ) (g g' : TwCyl) : Prop :=
  g.Z \ subCollar n m' = g'.Z \ subCollar n m' ∧
    (∀ s ∈ g.Z \ subCollar n m', g.dv s = g'.dv s) ∧
    ∃ h : g.T = g'.T, ∀ t : Fin g.T,
      g.st t = g'.st (Fin.cast h t) ∧ g.len t = g'.len (Fin.cast h t) ∧ g.u t = g'.u (Fin.cast h t)

/-- `1 < u ≤ P² = exp(n/5000)`, `(u,b) = 1`, `u ∤ r0`. -/
def BUset (b r0 n : ℕ) : Finset ℕ :=
  (Icc 2 ⌊Real.exp ((n : ℝ) / 5000)⌋₊).filter (fun u => Nat.Coprime u b ∧ ¬ u ∣ r0)

/-- `B*` with the max over `g` realized by a choice `G u` for each `u`. -/
def BstarFam (b r0 n m' : ℕ) (G : ℕ → TwCyl) : ℝ :=
  ∑ u ∈ BUset b r0 n, ((u.divisors.card : ℝ)) ^ 2 / Real.sqrt u * redSum (G u) b m' u

lemma BstarFam_nonneg (b r0 n m' : ℕ) (G : ℕ → TwCyl) : 0 ≤ BstarFam b r0 n m' G :=
  sum_nonneg fun u _ => mul_nonneg (by positivity) (redSum_nonneg _ _ _ _)

/-- **Node_Digital (concrete)**: eq:eb-digital-base, uniformly over shared-interior families. -/
def Node_DigitalConcrete (b r0 : ℕ) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ ∀ n m' : ℕ, 1 ≤ n → ∀ G : ℕ → TwCyl,
    (∀ u, IsSubcell b n r0 m' (G u)) → (∀ u v, SameInterior n m' (G u) (G v)) →
      BstarFam b r0 n m' G ≤ K * Real.exp (-c * Real.sqrt n)

/-- The concrete node gives the abstract `Node_Digital` (with `c/2`) for `n ≥ n0`. -/
theorem digital_of_concrete {b r0 : ℕ} (h : Node_DigitalConcrete b r0) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ n0 : ℕ, ∀ n m' : ℕ, n0 ≤ n → 1 ≤ n → ∀ G : ℕ → TwCyl,
      (∀ u, IsSubcell b n r0 m' (G u)) → (∀ u v, SameInterior n m' (G u) (G v)) →
      ∀ d : CMData, d.Bstar = BstarFam b r0 n m' G → Node_Digital d n c' := by
  obtain ⟨c, K, hc, hK⟩ := h
  refine ⟨c / 2, by positivity, ?_⟩
  -- `K ≤ exp((c/2) √n)` for `n ≥ n0`
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → K ≤ Real.exp (c / 2 * Real.sqrt n) := by
    refine ⟨⌈(2 * |K| / c) ^ 2⌉₊, fun n hn => ?_⟩
    have h1 : (2 * |K| / c) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h2 : 2 * |K| / c ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; exact h1
    have h3 : |K| ≤ c / 2 * Real.sqrt n := by
      have : 2 * |K| ≤ Real.sqrt n * c := (div_le_iff₀ hc).1 h2
      linarith
    calc K ≤ |K| := le_abs_self K
      _ ≤ c / 2 * Real.sqrt n := h3
      _ ≤ c / 2 * Real.sqrt n + 1 := by linarith
      _ ≤ Real.exp (c / 2 * Real.sqrt n) := Real.add_one_le_exp _
  refine ⟨n0, fun n m' hn hn1 G hG hS d hd => ⟨hd ▸ BstarFam_nonneg _ _ _ _ _, ?_⟩⟩
  rw [hd]
  refine (hK n m' hn1 G hG hS).trans ?_
  have hK' := hn0 n hn
  have hpos : 0 < Real.exp (-(c / 2) * Real.sqrt n) := Real.exp_pos _
  have hone : Real.exp (c / 2 * Real.sqrt n) * Real.exp (-(c / 2) * Real.sqrt n) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have he : Real.exp (-c * Real.sqrt n) =
      Real.exp (-(c / 2) * Real.sqrt n) * Real.exp (-(c / 2) * Real.sqrt n) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  calc K * (Real.exp (-(c / 2) * Real.sqrt n) * Real.exp (-(c / 2) * Real.sqrt n))
      ≤ Real.exp (c / 2 * Real.sqrt n) *
          (Real.exp (-(c / 2) * Real.sqrt n) * Real.exp (-(c / 2) * Real.sqrt n)) := by gcongr
    _ = Real.exp (-(c / 2) * Real.sqrt n) := by
        rw [← mul_assoc, hone, one_mul]

end D1220.EB

namespace D1220.EB

open DigitSums.H1.EndBlock DigitSums.H1.P1B1.TermFullDigital

/-- The seven nodes other than `Node_Digital`. -/
def NodesButDigital (d : CMData) (n : ℕ) (Mf charL C0 C1 C2 T0 K CK E : ℝ) : Prop :=
  Node_Split d charL ∧ Lit_BourgainMinor d n Mf C0 ∧ Node_Freeze d n Mf C0 ∧
    Node_aBound d n C1 ∧ Lit_LeafGood d n K CK ∧ Node_Inner d n Mf C2 T0 ∧
    Lit_BadConductor d n E

/-- `NodesHyp` with `B*` pinned to the concrete `BstarFam` of a shared-interior subcell family. -/
def NodesHypD : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ κs : ℝ, 0 < κs ∧
    ∀ r0 W0 : ℕ, 1 ≤ r0 → Nat.Coprime r0 b → RadMultiple b r0 W0 →
    ∃ C0 C1 C2 T0 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ T0 ∧
    ∀ K E : ℝ, 0 < K → 0 < E → ∃ CK : ℝ, 0 ≤ CK ∧ ∃ n0 : ℕ,
      ∀ n : ℕ, n0 ≤ n → 1 ≤ n → ∀ κ : ℝ, κ ≤ κs → ∀ C : TwCyl, IsTwEndBlock b n κ r0 C →
        ∃ (d : CMData) (m' : ℕ) (G : ℕ → TwCyl), (∀ u, IsSubcell b n r0 m' (G u)) ∧
          (∀ u v, SameInterior n m' (G u) (G v)) ∧ d.Bstar = BstarFam b r0 n m' G ∧
          NodesButDigital d n (Mf b n C) (charLHS b n W0 C) C0 C1 C2 T0 K CK E

end D1220.EB
