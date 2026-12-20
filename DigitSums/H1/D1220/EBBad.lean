import Mathlib
import DigitSums.H1.D1220.EBLit

/-!
# D1220.EB — the bad-character dichotomy from [Chang Thm 10] and [Banks] (paper l. 1471–1475)

A primitive `η mod q` (`q ≥ 3`) with a zero `ρ` of `L(s,η)` in `Re ρ > 1 − λ`, `|Im ρ| ≤ T`
(`0 < λ < 1`, the paper's "bad" with `λ = λ_K`) satisfies, under `Lit_Chang10` and
`Lit_BanksSZ` (both stated in `EBLit` on Mathlib's `LFunction`):

  `θ_Chang(q, T+1) < λ`  or  (`η` real and `3·10⁻³ ≤ λ log q`)          (`bad_dichotomy`)

and with `Lit_RealCond` (real primitive characters have conductor `q ≤ 8 rad q`, the
fundamental-discriminant fact used implicitly at l. 1474, "`(1−β) log(8 W_0 s_o) ≥ c`"):

  `θ_Chang(q, T+1) < λ`  or  `3·10⁻³ ≤ λ log(8 rad q)`                   (`bad_dichotomy'`).

What remains for `Lit_BadConductor` is real analysis only (`Node_BadAsymp`): with
`λ = K log n / (n log b)`, `T = P^{12}`, `q ≤ DP`, `rad q ≤ W_0 s_o`, `𝒫 ≤ max(W_0,s_o)`, both
alternatives force `s_o ≥ n^{E'}` for `n ≥ n_0`.
-/

open Finset
open scoped BigOperators Classical

noncomputable section

namespace D1220.EB

/-- Real primitive characters have conductor `q ≤ 8 · rad q` (`q = |d|`, `d` a fundamental
discriminant).  Classical; not in Mathlib. -/
def Lit_RealCond : Prop :=
  ∀ (q : ℕ) [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → IsRealChar χ →
    q ≤ 8 * core q

lemma ne_one_of_prim {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  rintro rfl
  rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hχ
  omega

/-- **Bad-character dichotomy** from Chang's zero-free region and Banks' real-zero bound. -/
theorem bad_dichotomy (hC : Lit_Chang10) (hB : Lit_BanksSZ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → ∀ lam T : ℝ, 0 < lam → lam < 1 → 0 ≤ T →
      (∃ ρ : ℂ, χ.LFunction ρ = 0 ∧ 1 - lam < ρ.re ∧ |ρ.im| ≤ T) →
      changTheta c (1 / 10) q (T + 1) < lam ∨ (IsRealChar χ ∧ 3 / 1000 ≤ lam * Real.log q) := by
  obtain ⟨c, hc, hCh⟩ := hC
  refine ⟨c, hc, fun q _ hq χ hχ lam T hl0 hl1 hT ⟨ρ, hρ0, hρre, hρim⟩ => ?_⟩
  by_cases hreg : 1 - changTheta c (1 / 10) q (T + 1) < ρ.re
  · have hS := hCh q χ hχ (T + 1) (by linarith) ρ hρ0 (by linarith) hreg
    right
    refine ⟨hS.2, ?_⟩
    have hρ : ρ = (ρ.re : ℂ) := by
      apply Complex.ext <;> simp [hS.1]
    have hβ1 : ρ.re < 1 := by
      by_contra hge'
      have hge := not_lt.1 hge'
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
        (Or.inl (ne_one_of_prim (by omega) hχ)) hge hρ0
    have hb := hB q hq χ hχ ρ.re (by linarith) hβ1 (by rw [← hρ]; exact hρ0)
    have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    nlinarith
  · left
    have := not_lt.1 hreg
    linarith

/-- With `Lit_RealCond`: the real alternative becomes `3·10⁻³ ≤ λ log(8 rad q)`. -/
theorem bad_dichotomy' (hC : Lit_Chang10) (hB : Lit_BanksSZ) (hR : Lit_RealCond) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → ∀ lam T : ℝ, 0 < lam → lam < 1 → 0 ≤ T →
      (∃ ρ : ℂ, χ.LFunction ρ = 0 ∧ 1 - lam < ρ.re ∧ |ρ.im| ≤ T) →
      changTheta c (1 / 10) q (T + 1) < lam ∨
        3 / 1000 ≤ lam * Real.log (8 * core q) := by
  obtain ⟨c, hc, h⟩ := bad_dichotomy hC hB
  refine ⟨c, hc, fun q _ hq χ hχ lam T hl0 hl1 hT hρ => ?_⟩
  rcases h q hq χ hχ lam T hl0 hl1 hT hρ with h1 | ⟨hreal, h2⟩
  · exact Or.inl h1
  · right
    have hle : (q : ℝ) ≤ 8 * core q := by exact_mod_cast hR q χ hχ hreal
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have := Real.log_le_log hq0 hle
    nlinarith

/-- The remaining real-analysis node for `Lit_BadConductor`: for the paper's parameters both
alternatives of `bad_dichotomy'` force the `W_0`-coprime part `s_o` to be `≥ n^{E}`. -/
def Node_BadAsymp (b W0 : ℕ) (c E K : ℝ) (n0 : ℕ) : Prop :=
  ∀ n : ℕ, n0 ≤ n → ∀ q so : ℕ, 3 ≤ q → 3 ≤ core q →
    (q : ℝ) ≤ Real.exp ((n : ℝ) / 160000) * Real.exp ((n : ℝ) / 10000) →
    core q ≤ W0 * so → lpf q ≤ max W0 so →
    (changTheta c (1 / 10) q (Real.exp ((n : ℝ) / 10000) ^ 12 + 1) <
        K * Real.log n / ((n : ℝ) * Real.log b) ∨
      3 / 1000 ≤ K * Real.log n / ((n : ℝ) * Real.log b) * Real.log (8 * core q)) →
    (n : ℝ) ^ E ≤ so

end D1220.EB
