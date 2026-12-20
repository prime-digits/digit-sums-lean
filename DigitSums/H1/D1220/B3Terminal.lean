import DigitSums.H1.D1220.B3CellTriv

/-!
# D1220 / (b3): the named pieces of `Node_Terminal` (Steps 2-3, l.1858-2000)

Paper 1 v4.3, proof of `thm:typeI-level-one`, Step 2 and Step 3.  Write `u = s_u u'` with
`s_u ∣ b^∞`, `(u', b) = 1` (`sPart`), `M_F = ⌊n^{B_F}⌋`, `S_0 = M_F^{1/8}` (l.1861-1862).
The terminal combination `T` (eq:T-pointwise) splits into
* **endpoint cells** (l.1863-1865): the cylinders whose top cell is not contained in
  `I = [L, R)`.  Node `Node_TermEndpoint`: their Type I sum is `≪ N n^{-A}` (the paper's
  `O(N^{1-κ/2})`), for every `τ_{C_0}`-bounded weight;
* **the tail `s_u > S_0`** (l.1866-1871): for every function with `|G| ≤ M_G` on the shell and the
  weight restricted to `s_u > S_0`, the Type I sum is `≪ n^{C} M_G (N S_0^{-1/2} + U_0 Q_0)`.
  Node `Node_TermSTail`;
* **eq:per-cylinder** (l.1874-1878, proved at l.1880-1996 by Fejér truncation (Step 2) and the
  Dirichlet dichotomy, Subcases A and B (Step 3)): for one cylinder `f` on one interior cell `z`
  and the weight restricted to `s_u ≤ S_0`,
  `T_f ≪ (M_z + U_0Q_0) n^{C_6 - B_F/16} + M_z e^{-√n/16} + U_0Q_0 e^{3√n}`.
  Node `Node_PerCylinder`.

The paper fixes `a_q, c_q` (l.1770-1772), so `T_f` is a linear functional; its bounds are
uniform in `a_q, c_q`, which is the same as bounding `Σ_q max_a |Δ_f(q,a)|` (`typeISum`).
The assembly `Node_Terminal ⇐ Node_TermEndpoint ∧ Node_TermSTail ∧ Node_PerCylinder` is in
`B3TerminalAssembly.lean`.

Strictly smaller than `Node_Terminal`:
* `Node_TermEndpoint` concerns only the cylinders on the at most `2 b^l` endpoint top cells
  (no interior cell, no Fejér truncation, no dichotomy); it is a trivial bound (eq:triv-cell);
* `Node_TermSTail` is a trivial (absolute value) bound for an arbitrary bounded function and a
  weight supported on `s_u > S_0`; no cylinder structure;
* `Node_PerCylinder` is one cylinder on one interior cell, with the weight restricted to
  `s_u ≤ S_0`; no sum over cells, no endpoint cells, no tail.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

/-- The `b^∞`-part `s_u = gcd(u, b^u)` of `u` (for `u ≥ 1`: the largest divisor of `u`
dividing a power of `b`). -/
def sPart (b u : ℕ) : ℕ := Nat.gcd u (b ^ u)

/-- The weight restricted to `s_u ≤ S`. -/
noncomputable def alphaLow (b : ℕ) (S : ℝ) (α : ℕ → ℂ) (u : ℕ) : ℂ :=
  if (sPart b u : ℝ) ≤ S then α u else 0

/-- The weight restricted to `s_u > S`. -/
noncomputable def alphaHigh (b : ℕ) (S : ℝ) (α : ℕ → ℂ) (u : ℕ) : ℂ :=
  if (sPart b u : ℝ) ≤ S then 0 else α u

/-- `M_F = ⌊n^{B_F}⌋` (l.1861). -/
noncomputable def MF (BF : ℝ) (n : ℕ) : ℝ := (⌊(n : ℝ) ^ BF⌋₊ : ℝ)

/-- `S_0 = M_F^{1/8}` (l.1861). -/
noncomputable def S0F (BF : ℝ) (n : ℕ) : ℝ := MF BF n ^ ((1 : ℝ) / 8)

/-- The top cell of a cylinder is contained in `[L, R)` (an *interior* cell, l.1866). -/
def TwCyl.Interior (b n l L R : ℕ) (f : TwCyl) : Prop :=
  L ≤ f.top * b ^ (n - l) ∧ (f.top + 1) * b ^ (n - l) ≤ R

/-- **Node_TermEndpoint** (l.1863-1865): the cylinders of a well-formed terminal combination
whose top cell is not interior contribute `≪ N n^{-A}`, for every `τ_{C_0}`-bounded weight. -/
def Node_TermEndpoint (b r C0 : ℕ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ C0 →
  ∀ ε A Kc cT : ℝ, 0 < ε → ε < 1 / 100 → 0 < A →
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (L R : ℕ), b ^ (n - 1) ≤ L → L ≤ R → R ≤ b ^ n →
      ∀ (U0 Q0 : ℕ) (α : ℕ → ℂ),
        ((U0 : ℝ) * (Q0 : ℝ)) ≤ ((b ^ n : ℕ) : ℝ) ^ (1 - ε) →
        (∀ u, ‖α u‖ ≤ (tauK C0 u : ℝ)) →
      ∀ T : List (ℂ × TwCyl), TermWF b r n (collar b ε n) (Kc * Real.log n) cT T →
        typeISum (radNat (b * r))
            (termEval b n (collar b ε n)
              (T.filter (fun p => ¬ p.2.Interior b n (collar b ε n) L R)))
            (Finset.Ico L R) U0 Q0 α
          ≤ C * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A)

/-- **Node_TermSTail** (l.1866-1871): for `|G| ≤ M_G` on the shell and the weight restricted
to `s_u > S`, the Type I sum is `≪ n^{C'} M_G (N S^{-1/2} + U_0 Q_0)`. -/
def Node_TermSTail (b r C0 : ℕ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ C0 →
    ∃ C C' : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (S MG : ℝ), 1 ≤ S → 0 ≤ MG →
      ∀ (G : ℕ → ℂ), (∀ m, b ^ (n - 1) ≤ m → m < b ^ n → ‖G m‖ ≤ MG) →
      ∀ (L R : ℕ), b ^ (n - 1) ≤ L → L ≤ R → R ≤ b ^ n →
      ∀ (U0 Q0 : ℕ) (α : ℕ → ℂ), U0 ≤ b ^ n → Q0 ≤ b ^ n →
        (∀ u, ‖α u‖ ≤ (tauK C0 u : ℝ)) →
        typeISum (radNat (b * r)) G (Finset.Ico L R) U0 Q0 (alphaHigh b S α)
          ≤ C * (n : ℝ) ^ C' * MG *
              (((b ^ n : ℕ) : ℝ) * S ^ (-(1 : ℝ) / 2) + (U0 : ℝ) * (Q0 : ℝ))

/-- **Node_PerCylinder** = eq:per-cylinder (l.1874-1878): one well-formed cylinder `f` on an
interior top cell `z`, weight restricted to `s_u ≤ S_0`:
`T_f ≪ (M_z + U_0Q_0) n^{C_6 - B_F/16} + M_z e^{-√n/16} + U_0Q_0 e^{3√n}`,
`M_z = b^{n-2l}`.  `C_6` does not depend on `B_F` (l.1999). -/
def Node_PerCylinder (b r C0 : ℕ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ C0 →
  ∀ ε Kc : ℝ, 0 < ε → ε < 1 / 100 →
    ∃ C6 : ℝ, ∀ BF : ℝ, 0 < BF →
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (L R : ℕ), b ^ (n - 1) ≤ L → L ≤ R → R ≤ b ^ n →
      ∀ (U0 Q0 : ℕ) (α : ℕ → ℂ),
        ((U0 : ℝ) * (Q0 : ℝ)) ≤ ((b ^ n : ℕ) : ℝ) ^ (1 - ε) →
        (∀ u, ‖α u‖ ≤ (tauK C0 u : ℝ)) →
      ∀ f : TwCyl, f.WF b r n (collar b ε n) (Kc * Real.log n) →
        f.Interior b n (collar b ε n) L R →
        typeISum (radNat (b * r)) (f.eval b n (collar b ε n)) (Finset.Ico L R) U0 Q0
            (alphaLow b (S0F BF n) α)
          ≤ C * ((((b ^ (n - 2 * collar b ε n) : ℕ) : ℝ) + (U0 : ℝ) * Q0) *
                (n : ℝ) ^ (C6 - BF / 16) +
              ((b ^ (n - 2 * collar b ε n) : ℕ) : ℝ) * Real.exp (-Real.sqrt n / 16) +
              (U0 : ℝ) * Q0 * Real.exp (3 * Real.sqrt n))

end D1220.B3
