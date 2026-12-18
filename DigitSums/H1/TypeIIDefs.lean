import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.Defs

/-!
# Shared definitions for the Type II chain (run Q8148, continuation 2). Definitions only.
Source: H1.FROZEN-bcc442b3.tex, proof of thm:all-plain-bilinear-half (ll.3093-3141).
-/

open Finset

noncomputable section

namespace DigitSums.H1

/-- The twisted bilinear sequence `n ↦ (α*β)(n) e(hn/s)`. -/
def twistG (α β : ℕ → ℂ) (h : ℤ) (s : ℕ) (n : ℕ) : ℂ :=
  Spec.conv α β n * Spec.e ((h : ℝ) * n / s)

/-- `L_d(Q')` of Step 2 (with `Q' = Q/d`): sum over `q' ∈ (Q/d, 2Q/d]`, reduced `1 ≤ j' < q'`. -/
def Ld (α β : ℕ → ℂ) (P M Q : ℝ) (d : ℕ) (h : ℤ) (s : ℕ) : ℝ :=
  ∑ q' ∈ Spec.dyadic (Q / d), ∑ j ∈ (Finset.Ico 1 q').filter (fun j : ℕ => Nat.Coprime j q'),
    ‖∑ m ∈ Spec.dyadic M, β m *
        ∑ p ∈ (Spec.dyadic P).filter (fun p : ℕ => Nat.Coprime p q' ∧ Nat.Coprime p d),
          α p * Spec.e ((p : ℝ) * m * ((h : ℝ) / s + (j : ℝ) / q'))‖

/-- The Step 3 / Step 4 inner sum `Σ_{p∼P} e(kph/s) Σ_{q'∼Q', (q',p)=1} c_{q'}(k)`. -/
def fejerInner (P Q' : ℝ) (h : ℤ) (s : ℕ) (k : ℤ) : ℂ :=
  ∑ p ∈ Spec.dyadic P, Spec.e ((k : ℝ) * p * h / s) *
    ∑ q ∈ (Spec.dyadic Q').filter (fun q : ℕ => Nat.Coprime q p), ramanujan q k

/-- Fejér tent length `K = 2⌈M⌉ + 2`. -/
def fejerK (M : ℝ) : ℕ := 2 * ⌈M⌉₊ + 2

/-- `n^{-it}` for a natural `n`. -/
def npow (n : ℕ) (t : ℝ) : ℂ := (n : ℂ) ^ (-((t : ℂ) * Complex.I))

end DigitSums.H1
