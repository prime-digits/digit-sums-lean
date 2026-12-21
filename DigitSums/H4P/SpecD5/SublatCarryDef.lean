import DigitSums.H4P.SpecD5.SublatBase

/-! Q13048: shared definitions for the proof of `cor:shifted-sublattice-contraction`. -/

open Finset
open scoped BigOperators

namespace H4P.SpecD5
open H4P.SpecHL

/-- `A_W(h) = b^{-W} ∑_{x<b^W} e(γ (s_b((x+h) mod b^W) - s_b(x)))`, the cyclic autocorrelation of `g_W`. -/
noncomputable def autoA (b : ℕ) (γ : ℝ) (W h : ℕ) : ℂ :=
  (1 / ((b : ℂ) ^ W)) * ∑ x ∈ range (b ^ W),
    e (γ * ((sb b (((x + h) % b ^ W : ℕ) : ℤ) : ℝ) - (sb b (x : ℤ) : ℝ)))

/-- `M(h_{m+L-1}) ⋯ M(h_{m+1}) M(h_m)`, `h_j = (h / b^j) % b` the `j`-th base-`b` digit of `h`. -/
noncomputable def prodFrom (b : ℕ) (γ : ℝ) (h m : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | L + 1 => carryM b γ ((h / b ^ (m + L)) % b) * prodFrom b γ h m L

end H4P.SpecD5
