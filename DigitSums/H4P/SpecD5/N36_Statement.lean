import Mathlib
import DigitSums.Inputs

/-!
# N3.6 (`lem:selberg`) — statement, named literature inputs

Paper 4 (`CURRENT/working/Paper-4-source.tex`, `lem:selberg`):
under GRH for Dirichlet `L`-functions, for `ψ mod q ≤ X` and `1 ≤ U₁ ≤ X`,
`‖W_{U₁}[z_ψ]‖² ≤ C₁ U₁ X log⁴(2X)`, `z_n = (Λ(n)ψ(n) - δ_ψ) 1_{X<n≤4X}`.

Inputs (never axioms; hypotheses of any theorem that uses them):
* GRH: `DigitSums.Inputs.GRH` (the project's `Lit_Alp26_GRH`).
* `Lit_Dav00_Ch20_psi_GRH`: [Dav00, Ch. 20]: `ψ(y,ψ) - δ_ψ y ≪ y^{1/2} log²(2qy)` under GRH.
* `Lit_Dav00_Ch16_17_19_explicit`: truncated explicit formula [Dav00, Chs. 17, 19] for a
  primitive `ψ` at `T = X²` in differenced form, together with the zero count
  `#{ρ : γ ∈ [k,k+1)} ≪ log(2X)` [Dav00, Ch. 16] (the exact numbered theorem is NOT confirmed:
  [Dav00] is not available to this run; see REPORT.md).
-/

open ArithmeticFunction

namespace N36

/-- `ψ(y,ψ) = Σ_{n ≤ y} Λ(n) ψ(n)`. -/
noncomputable def psiC {q : ℕ} (ψ : DirichletCharacter ℂ q) (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (vonMangoldt n : ℂ) * ψ n

/-- `δ_ψ = 1` if `ψ` is principal, `0` otherwise. -/
noncomputable def deltaPsi {q : ℕ} (ψ : DirichletCharacter ℂ q) : ℝ :=
  open Classical in if ψ = 1 then 1 else 0

/-- `z_n = (Λ(n)ψ(n) - δ_ψ) 1_{X<n≤4X}`. -/
noncomputable def zseq {q : ℕ} (ψ : DirichletCharacter ℂ q) (X : ℝ) (n : ℕ) : ℂ :=
  open Classical in
  if X < n ∧ (n : ℝ) ≤ 4 * X then (vonMangoldt n : ℂ) * ψ n - deltaPsi ψ else 0

/-- `W_U[z](m) = Σ_{m < n ≤ m+U} z_n`. -/
noncomputable def Wwin {q : ℕ} (ψ : DirichletCharacter ℂ q) (X : ℝ) (U : ℕ) (m : ℤ) : ℂ :=
  ∑ n ∈ (Finset.range (⌊4 * X⌋₊ + 1)).filter (fun n : ℕ => m < (n : ℤ) ∧ (n : ℤ) ≤ m + U),
    zseq ψ X n

/-- **Target of N3.6.** -/
def SelbergWindow : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (X : ℝ), 2 ≤ X → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X →
    ∀ (ψ : DirichletCharacter ℂ q) (U : ℕ), 1 ≤ U → (U : ℝ) ≤ X →
      ∑ m ∈ Finset.Ico (-(U : ℤ)) ((⌊4 * X⌋₊ : ℤ) + 1), ‖Wwin ψ X U m‖ ^ 2 ≤
        C₁ * U * X * Real.log (2 * X) ^ 4

/-- `Lit_Dav00_Ch20_psi_GRH`: under GRH, `ψ(y,ψ) - δ_ψ y ≪ y^{1/2} log²(2qy)` uniformly
(Davenport, *Multiplicative Number Theory*, Ch. 20; stated here for all `ψ mod q`). The GRH
assumption is a separate hypothesis `DigitSums.Inputs.GRH` of the theorem using this. -/
def Lit_Dav00_Ch20_psi_GRH : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (y : ℝ), 2 ≤ y →
    ‖psiC ψ y - (deltaPsi ψ : ℂ) * y‖ ≤ C * Real.sqrt y * Real.log (2 * q * y) ^ 2

/-- `Lit_Dav00_Ch16_17_19_explicit`: differenced truncated explicit formula at `T = X²` for a
primitive `ψ mod q ≤ X` and integer `U ∈ [1,X]`, with the zero list `ρ_j` (nontrivial zeros of
`L(s,ψ)` with multiplicity, `|Im ρ_j| ≤ X²`), the unit-block zero count, and error `O(log 2X)`
at points `y ∈ [X,4X]` at distance `≥ 1/4` from `ℤ` (the constant terms cancel). -/
def Lit_Dav00_Ch16_17_19_explicit : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 2 ≤ X → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X →
    ∀ (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive → ∀ (U : ℕ), 1 ≤ U → (U : ℝ) ≤ X →
      ∃ (ι : Type) (_ : Fintype ι) (ρ : ι → ℂ),
        (∀ j, DirichletCharacter.LFunction ψ (ρ j) = 0 ∧ 0 < (ρ j).re ∧ (ρ j).re < 1 ∧
          |(ρ j).im| ≤ X ^ 2) ∧
        (∀ k : ℤ, ((Finset.univ.filter fun j => ⌊(ρ j).im⌋ = k).card : ℝ) ≤ C * Real.log (2 * X)) ∧
        ∀ y : ℝ, X ≤ y → y ≤ 4 * X → (∀ n : ℤ, 1 / 4 ≤ |y - n|) →
          (∀ n : ℤ, 1 / 4 ≤ |y + U - n|) →
          ‖psiC ψ (y + U) - psiC ψ y - (deltaPsi ψ : ℂ) * U +
              ∑ j, (((y + U : ℝ) : ℂ) ^ (ρ j) - ((y : ℝ) : ℂ) ^ (ρ j)) / ρ j‖ ≤
            C * Real.log (2 * X)

/-- The reduction proved by this run is stated as an implication of the target from these inputs
only in REPORT.md; the full implication is the residual. -/
def N36_Residual : Prop :=
  DigitSums.Inputs.GRH → Lit_Dav00_Ch20_psi_GRH → Lit_Dav00_Ch16_17_19_explicit → SelbergWindow

end N36
