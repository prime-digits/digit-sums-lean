import Mathlib
import DigitSums.D8Analytic4

/-!
# D8: shared statements of Theorems N, N′, Z and Corollary Z (interfaces for the Theorem 6.31 programme)

Paper: `papers/D8-central-without-note/central_without_the_note.tex`, Section 3
(`thm:wgN`, `thm:wgNp`, `thm:wgZ`, `cor:wgZ`). These are the statements that Theorem
`pvcc-thm:conjC-all-n` (Theorem 6.31) grants, written once so that the writers who prove them and
the writers who use them (`D8Coverage.AssemblyNZ`, the row results) work against the same `Prop`.
Nothing is proved here; each `def` is a statement, not an assumption of the project.
-/

set_option autoImplicit false

namespace DigitSums.D8Interfaces

open Finset ArithmeticFunction DigitSums.D8Coverage

/-- `e(t) = exp(2πi t)`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- `s_Q(z) = s(z mod 2^Q)` for `z ∈ ℤ` (the paper's `s_λ`). -/
def sQ (Q : ℕ) (z : ℤ) : ℕ := s ((z % (2 ^ Q : ℤ)).toNat)

/-- The paired function `f_{n,Q,α}(u) = e(α [s(u) - s_Q(n - u)])` (for `Q = 0` this is
`e(α s(u))`, the paper's `f_{n,0,α}`, since `s_0 = 0`). -/
noncomputable def fNQ (n Q : ℕ) (α : ℝ) (u : ℕ) : ℂ :=
  e (α * ((s u : ℝ) - (sQ Q ((n : ℤ) - u) : ℝ)))

/-- `‖t‖`, the distance from `t` to the nearest integer. -/
noncomputable def distInt (t : ℝ) : ℝ := |t - round t|

/-- The sum of Theorems N and N′: `Σ_{u ≤ x} Λ(u) f_{n,Q,α}(u) e(ϑ u)`. -/
noncomputable def sumN (x α ϑ : ℝ) (n Q : ℕ) : ℂ :=
  ∑ u ∈ Icc 1 ⌊x⌋₊, (Λ u : ℂ) * fNQ n Q α u * e (ϑ * u)

/-- **Theorem N (`thm:wgN`) with constant `C_N`:** for all `x ≥ 2`, real `α, ϑ`, `Q ≥ 1`,
`0 ≤ n < 2^Q`, with `L = log₂ x`,
`|Σ_{u≤x} Λ(u) f_{n,Q,α}(u) e(ϑu)| ≤ C_N x L^{10} exp(-2^{-36} ‖2α‖² L)`. -/
def ThmNWith (CN : ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → ∀ α ϑ : ℝ, ∀ Q n : ℕ, 1 ≤ Q → n < 2 ^ Q →
    ‖sumN x α ϑ n Q‖ ≤
      CN * x * Real.logb 2 x ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * distInt (2 * α) ^ 2 * Real.logb 2 x)

/-- **Theorem N′ (`thm:wgNp`) with constant `C_N`:** if moreover `‖α - 1/2‖ ≤ 0.04` and `n` has
exactly `Q` binary digits and no run longer than `R ≥ 1`, the sum is at most
`C_N x L^{10} exp(-2^{-37} L/(R+1))`. -/
def ThmNpWith (CN : ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → ∀ α ϑ : ℝ, ∀ Q n R : ℕ, 1 ≤ Q → n < 2 ^ Q → 2 ^ (Q - 1) ≤ n → 1 ≤ R →
    D8Analytic4.NoRunLonger n Q R → distInt (α - 1 / 2) ≤ 0.04 →
    ‖sumN x α ϑ n Q‖ ≤
      CN * x * Real.logb 2 x ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 37 * Real.logb 2 x / (R + 1))

/-- **Theorems N and N′** with one absolute constant `C_N`, as printed. -/
def ThmN : Prop := ∃ CN : ℝ, ThmNWith CN ∧ ThmNpWith CN

/-- `L(n)`, the number of binary digits of `n ≥ 1` (`n ∈ [2^{L-1}, 2^L)`). -/
def Lof (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- `D(m) = s(m) - s(n - m)` for `m ≤ n`. -/
noncomputable def Dn (n m : ℕ) : ℝ := (s m : ℝ) - s (n - m)

/-- **Theorem Z (`thm:wgZ`):** for `K, A > 0`, with `L = L(n)` and `η = K √(ln L / L)`, uniformly
in `n` and `|α| ≤ η`, `S_n(α) = 2 Σ_{1 ≤ m < n, m odd} e(α D(m)) + O_{K,A}(n L^{-A})`. -/
def ThmZ : Prop :=
  ∀ K A : ℝ, 0 < K → 0 < A → ∃ C : ℝ, ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ Lof n → ∀ α : ℝ,
    |α| ≤ K * Real.sqrt (Real.log (Lof n) / Lof n) →
    ‖Sn n α - 2 * ∑ m ∈ (Ico 1 n).filter Odd, e (α * Dn n m)‖ ≤ C * n * (Lof n : ℝ) ^ (-A)

/-- **Corollary Z (`cor:wgZ`):** for `L ≥ L₀(K)` and every `n ∈ [2^{L-1}, 2^L)`,
`Re ∫_{-η}^{η} S_n(α) dα ≥ 0.11 n/√L`, `η = K √(ln L/L)`. -/
def CorZ : Prop :=
  ∀ K : ℝ, 0 < K → ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L →
    0.11 * (n : ℝ) / Real.sqrt L ≤
      (∫ α in (-(K * Real.sqrt (Real.log L / L)))..(K * Real.sqrt (Real.log L / L)), Sn n α).re

end DigitSums.D8Interfaces
