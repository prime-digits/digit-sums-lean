import Mathlib
import DigitSums.H4P.Spec
import DigitSums.H4.PairLinear
import DigitSums.H4.SingleLinear
import DigitSums.H4.IntervalAll

/-!
# `H4P.SpecLinear`: degree 1 of `thm:gelfond-main` and `cor:res`, every weight, primes included

Added beside `H4P/Spec.lean` (which is not edited). Now that `H4.pair_linear` is sorry-free,
the degree-1 prime case closes by the same assembly as degree `≥ 2`:
`H4.glbound_of_single_pair` with `H4.single_linear_D` and `H4.pair_linear`.

Results (all PROVED, standard axioms):
* `glbound_linear`: the per-polynomial bound for every weight, `deg P = 1`.
* `gelfond_main_linear_of_H4`: `thm:gelfond-main` at `d = 1`, the five weights, every `N ≥ 2`,
  `c` chosen after `f` and `P` (gap M2 of `SPEC-DIFF.md` still applies: the paper's `c`
  depends on `b, d, γ, D₀` only).
* `gelfond_main_all_of_H4`: the same for every `d ≥ 1` (degree 1 here, degree `≥ 2` from
  `H4P.Spec.gelfond_main_of_H4L`).
* `res_coprime_all_of_H4`: `cor:res` for `g = 1`, every `d ≥ 1`, integers and primes, limit form
  (frequency `1/m`, no rate; gap M4 still applies).
-/

open Polynomial Finset Filter
open H4L.Spec (sb e IsWeight)

namespace H4P.Spec

/-- the per-polynomial bound for every weight, `deg P = 1` (PROVED). -/
theorem glbound_linear (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (w : H4.Spec.Weight) : H4.GLBound w b P :=
  H4.glbound_of_single_pair b hb P (by omega) hlead
    (fun γ hγ D => H4.single_linear_D b hb P hd hlead γ hγ D)
    (fun γ hγ u hu => H4.pair_linear b hb P hd hlead γ hγ u hu) w

/-- `thm:gelfond-main` for `d = 1`, `P ∈ ℤ[x]`, the five weights, every `N ≥ 2`, `c` chosen after
`f` and `P` (PROVED). -/
theorem gelfond_main_linear_of_H4 (f : ℕ → ℝ) (hf : IsWeight f) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X])
    (hd : P.natDegree = 1) (hlead : 0 < P.leadingCoeff) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D₀ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N → ∀ R : ℝ[X], R.natDegree ≤ D₀ →
        ‖expSum f b (fun n => P.eval n) γ R a a'‖ ≤ C * (N : ℝ) ^ (1 - c) :=
  extend_from_N0 f b _ γ D₀
    (H4L.Main.primes_of_gl b hb P (glbound_linear b hb P hd hlead) f hf γ hγ D₀)

/-- `thm:gelfond-main`, every degree `d ≥ 1`, `P ∈ ℤ[x]`, the five weights, every `N ≥ 2`, `c`
chosen after `f` and `P` (PROVED). -/
theorem gelfond_main_all_of_H4 (f : ℕ → ℝ) (hf : IsWeight f) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X])
    (hd : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D₀ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N → ∀ R : ℝ[X], R.natDegree ≤ D₀ →
        ‖expSum f b (fun n => P.eval n) γ R a a'‖ ≤ C * (N : ℝ) ^ (1 - c) := by
  rcases (show P.natDegree = 1 ∨ 2 ≤ P.natDegree by omega) with h1 | h2
  · exact gelfond_main_linear_of_H4 f hf b hb P h1 hlead γ hγ D₀
  · exact gelfond_main_of_H4L f hf b hb P h2 hlead γ hγ D₀

/-- `cor:res` for `g = (m, b − 1) = 1`, `d = 1`, `P ∈ ℤ[x]`, limit form, integers and primes
(PROVED). -/
theorem res_coprime_linear_of_H4 (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 2 ≤ m) (hcop : Nat.Coprime m (b - 1)) (a : ℤ) :
    Tendsto (fun x : ℕ => (cntInt b m (fun n => P.eval n) a (x : ℝ) : ℝ) / x)
        atTop (nhds (1 / (m : ℝ))) ∧
    Tendsto (fun x : ℕ => (cntPrime b m (fun n => P.eval n) a (x : ℝ) : ℝ)
        / (Nat.primeCounting x : ℝ)) atTop (nhds (1 / (m : ℝ))) := by
  obtain ⟨hI, hP⟩ := H4.gelfond_of_gl b hb P (by omega) hlead
    (glbound_linear b hb P hd hlead .one) (glbound_linear b hb P hd hlead .primeInd) m
    (by omega) hcop (a % m).toNat
  have hp : ∀ n : ℕ, (sb b (P.eval (n : ℤ)) % m = (a % m).toNat % m) ↔
      ((sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD m]) := fun n =>
    (modEq_iff_nat m (by omega) a _).symm
  refine ⟨tendsto_cntInt b m _ a _ hp _ hI, ?_⟩
  refine (hP.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply]
  rw [cntPrime_nat b m _ a x _ hp, primeCounting_eq_card]
  rfl

/-- `cor:res` for `g = 1`, every degree `d ≥ 1`, `P ∈ ℤ[x]`, limit form, integers and primes
(PROVED). -/
theorem res_coprime_all_of_H4 (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 2 ≤ m) (hcop : Nat.Coprime m (b - 1)) (a : ℤ) :
    Tendsto (fun x : ℕ => (cntInt b m (fun n => P.eval n) a (x : ℝ) : ℝ) / x)
        atTop (nhds (1 / (m : ℝ))) ∧
    Tendsto (fun x : ℕ => (cntPrime b m (fun n => P.eval n) a (x : ℝ) : ℝ)
        / (Nat.primeCounting x : ℝ)) atTop (nhds (1 / (m : ℝ))) := by
  rcases (show P.natDegree = 1 ∨ 2 ≤ P.natDegree by omega) with h1 | h2
  · exact res_coprime_linear_of_H4 b hb P h1 hlead m hm hcop a
  · exact res_coprime_of_H4L b hb P h2 hlead m hm hcop a

end H4P.Spec

#print axioms H4P.Spec.glbound_linear
#print axioms H4P.Spec.gelfond_main_linear_of_H4
#print axioms H4P.Spec.gelfond_main_all_of_H4
#print axioms H4P.Spec.res_coprime_linear_of_H4
#print axioms H4P.Spec.res_coprime_all_of_H4
