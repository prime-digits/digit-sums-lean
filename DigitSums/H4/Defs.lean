import Mathlib
import DigitSums.H4.Spec

/-!
# H4 shared definitions (Q8010)

* `nfold E r` — the `r`-fold sumset `rE = E + ⋯ + E` (`0E = {0}`), INT §2 "dE".
* `digitSet m E k` — `E_k`: the `k`-digit base-`m` integers with digits in `E`, INT §2 ¶2.
* `dist1 t` — `‖t‖`, distance to the nearest integer.
-/

open Finset Pointwise

namespace H4

/-- `r`-fold sumset; `nfold E 0 = {0}`. -/
def nfold {G : Type*} [AddCommMonoid G] [DecidableEq G] (E : Finset G) : ℕ → Finset G
  | 0 => {0}
  | n + 1 => nfold E n + E

/-- `E_k`: integers `∑_{i<k} c_i m^i` with every digit `c_i ∈ E`. -/
def digitSet (m : ℕ) (E : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (Fintype.piFinset (fun _ : Fin k => E)).image (fun c => ∑ i : Fin k, c i * m ^ (i : ℕ))

/-- distance to the nearest integer. -/
noncomputable def dist1 (t : ℝ) : ℝ := |t - round t|

end H4
