/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L014 Follow-up (R136 tightening of `IwaniecRosserSieve2` & `DHRSieve2`):
- `IsIwaniecRosserFuncs F f`: exact delay-differential specification of Iwaniec (1980), (1.8)–(1.9),
  fixing `β = 1 + r₀` (where `r₀` is the largest root of `g(s) = s^3 - 6 s^2 + 9 s - 8/3`),
  `A = 2 (β - 1) / h(β - 1)`, `s^2 F(s) = A` on `(0, β + 1]`, `f(s) = 0` on `(0, β]`,
  `(s^2 F(s))' = 2 s f(s - 1)` for `s > β + 1`, `(s^2 f(s))' = 2 s F(s - 1)` for `s > β`.
- `iwaniec_beta_unique_enclosure`: unconditional proof that `g(s) = s^3 - 6 s^2 + 9 s - 8/3`
  is strictly increasing on `[3, ∞)` and has a unique root `r₀ ∈ (3.83398, 3.83399)`
  (hence `β = 1 + r₀ ∈ (4.83398, 4.83399)`).
- `IsDHRFuncs2 F₂ f₂`: exact delay-differential specification of Diamond–Halberstam–Richert (2008),
  Theorem 6.1 & (6.7)–(6.8), fixing the Ankeny–Onishi function `σ₂`, `(α₂, β₂)` in the certified
  enclosure `[5.35754, 5.35792] × [4.26626, 4.26664]`, `F₂(s) = 1 / σ₂(s)` on `(0, α₂]`,
  `f₂(s) = 0` on `(0, β₂]`, and the exact delay-ODEs for `s > α₂` and `s > β₂`.
- `IwaniecRosserSieve2Strict` and `DHRSieve2Strict`: tightened published-input `Prop`s fixing
  `F, f` and `F₂, f₂` per R136.
-/
import Mathlib
import DigitSums.D2BrunUpper

set_option autoImplicit false

namespace DigitSums.D2SieveSpecs

open Real Filter Topology DigitSums.D2BrunUpper
open scoped Classical

/-! ## 1. Exact Iwaniec–Rosser dimension-2 sieve functions (`Iwaniec 1980`, (1.8)–(1.9)) -/

/-- Iwaniec's cubic `g(s) = s^3 - 6 s^2 + 9 s - 8/3` whose largest root is `β - 1`. -/
noncomputable def iwaniecCubic (s : ℝ) : ℝ := s ^ 3 - 6 * s ^ 2 + 9 * s - 8 / 3

/-- Unconditional enclosure & uniqueness of `β - 1`: `iwaniecCubic` is strictly increasing on
`[3, ∞)` and has a unique root `r₀ ∈ (3.83398, 3.83399)`, hence `β = 1 + r₀ ∈ (4.83398, 4.83399)`. -/
theorem iwaniec_beta_unique_enclosure :
    (∀ s₁ s₂ : ℝ, 3 ≤ s₁ → s₁ < s₂ → iwaniecCubic s₁ < iwaniecCubic s₂) ∧
    (∃! r₀ : ℝ, 3.83398 < r₀ ∧ r₀ < 3.83399 ∧ iwaniecCubic r₀ = 0) := by
  have hmono : ∀ s₁ s₂ : ℝ, 3 ≤ s₁ → s₁ < s₂ → iwaniecCubic s₁ < iwaniecCubic s₂ := by
    intro s₁ s₂ h3 hlt
    unfold iwaniecCubic
    have hdiff : (s₂ ^ 3 - 6 * s₂ ^ 2 + 9 * s₂ - 8 / 3) - (s₁ ^ 3 - 6 * s₁ ^ 2 + 9 * s₁ - 8 / 3) =
        (s₂ - s₁) * ((s₂ - 3) ^ 2 + (s₂ - 3) * (s₁ - 3) + (s₁ - 3) ^ 2 + 3 * (s₂ - 3) + 3 * (s₁ - 3)) := by
      ring
    have hpos1 : 0 < s₂ - s₁ := by linarith
    have hpos2 : 0 < (s₂ - 3) ^ 2 + (s₂ - 3) * (s₁ - 3) + (s₁ - 3) ^ 2 + 3 * (s₂ - 3) + 3 * (s₁ - 3) := by
      nlinarith
    linarith [mul_pos hpos1 hpos2]
  refine ⟨hmono, ?_⟩
  have hlo : iwaniecCubic 3.83398 < 0 := by unfold iwaniecCubic; norm_num
  have hhi : 0 < iwaniecCubic 3.83399 := by unfold iwaniecCubic; norm_num
  have hcont : ContinuousOn iwaniecCubic (Set.Icc 3.83398 3.83399) := by
    unfold iwaniecCubic; fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (iwaniecCubic 3.83398) (iwaniecCubic 3.83399) :=
    ⟨hlo.le, hhi.le⟩
  obtain ⟨r₀, ⟨hrlo, hrhi⟩, hroot⟩ :=
    intermediate_value_Icc (by norm_num : (3.83398 : ℝ) ≤ 3.83399) hcont hmem
  have hrlo' : 3.83398 < r₀ := by
    rcases eq_or_lt_of_le hrlo with rfl | hlt
    · linarith
    · exact hlt
  have hrhi' : r₀ < 3.83399 := by
    rcases eq_or_lt_of_le hrhi with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨r₀, ⟨hrlo', hrhi', hroot⟩, ?_⟩
  rintro r₁ ⟨h1lo, _, h1root⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono r₁ r₀ (by linarith) hlt; linarith
  · have := hmono r₀ r₁ (by linarith) hgt; linarith

/-- Exact specification of the Iwaniec–Rosser dimension-2 sieve functions `(F, f)`
(Iwaniec 1980, (1.8)–(1.9) & §7, p. 196), fixing `F` and `f` uniquely by their delay-ODEs. -/
def IsIwaniecRosserFuncs (F f : ℝ → ℝ) : Prop :=
  ∃ β A : ℝ,
    4.83398 < β ∧ β < 4.83399 ∧ iwaniecCubic (β - 1) = 0 ∧
    43.4968870 ≤ A ∧ A ≤ 43.4968877 ∧
    ContinuousOn F (Set.Ioi 0) ∧ ContinuousOn f (Set.Ioi 0) ∧
    (∀ s : ℝ, 0 < s → s ≤ β + 1 → s ^ 2 * F s = A) ∧
    (∀ s : ℝ, 0 < s → s ≤ β → f s = 0) ∧
    (∀ s : ℝ, β + 1 < s → HasDerivAt (fun t => t ^ 2 * F t) (2 * s * f (s - 1)) s) ∧
    (∀ s : ℝ, β < s → HasDerivAt (fun t => t ^ 2 * f t) (2 * s * F (s - 1)) s) ∧
    (∀ s : ℝ, β < s → 0 < f s ∧ f s < 1 ∧ 1 < F s) ∧
    Tendsto F atTop (𝓝 1) ∧ Tendsto f atTop (𝓝 1)

/-- **Tightened Iwaniec–Rosser sieve in dimension `κ = 2`** (per R136):
fixes `(F, f)` to the exact Iwaniec (1980) delay-ODE solution `IsIwaniecRosserFuncs F f`. -/
def IwaniecRosserSieve2Strict : Prop :=
  ∀ F f : ℝ → ℝ, IsIwaniecRosserFuncs F f → IwaniecRosserSieve2 F f

/-! ## 2. Exact Diamond–Halberstam–Richert dimension-2 sieve functions (`DH08`, Thm 6.1) -/

/-- Exact specification of the Ankeny–Onishi function `σ₂` (DH08, (6.7)–(6.8), p. 68):
`s^{-2} σ₂(s) = e^{-2γ}/8` on `(0, 2]` and `(s^{-2} σ₂(s))' = -2 s^{-3} σ₂(s - 2)` for `s > 2`. -/
def IsAnkenyOnishi2 (σ₂ : ℝ → ℝ) : Prop :=
  ContinuousOn σ₂ (Set.Ioi 0) ∧
  (∀ s : ℝ, 0 < s → 0 < σ₂ s) ∧
  (∀ s : ℝ, 0 < s → s ≤ 2 →
    s ^ (-(2 : ℤ)) * σ₂ s = Real.exp (-2 * Real.eulerMascheroniConstant) / 8) ∧
  (∀ s : ℝ, 2 < s →
    HasDerivAt (fun t => t ^ (-(2 : ℤ)) * σ₂ t) (-2 * s ^ (-(3 : ℤ)) * σ₂ (s - 2)) s)

/-- Exact specification of the Diamond–Halberstam–Richert dimension-2 sieve functions `(F₂, f₂)`
(DH08, Theorem 6.1, pp. 67–68), fixing `(F₂, f₂)` uniquely by `σ₂`, their delay-ODEs, and the
exponential-decay condition `|F₂(s) - 1|, |f₂(s) - 1| ≤ C exp(-s)` for `s ≥ 1` (pinning `(α₂, β₂)`). -/
def IsDHRFuncs2 (F₂ f₂ : ℝ → ℝ) : Prop :=
  ∃ (σ₂ : ℝ → ℝ) (α₂ β₂ : ℝ),
    IsAnkenyOnishi2 σ₂ ∧
    5.35754 ≤ α₂ ∧ α₂ ≤ 5.35792 ∧
    4.26626 ≤ β₂ ∧ β₂ ≤ 4.26664 ∧
    ContinuousOn F₂ (Set.Ioi 0) ∧ ContinuousOn f₂ (Set.Ioi 0) ∧
    (∀ s : ℝ, 0 < s → s ≤ α₂ → F₂ s = (σ₂ s)⁻¹) ∧
    (∀ s : ℝ, 0 < s → s ≤ β₂ → f₂ s = 0) ∧
    (∀ s : ℝ, α₂ < s → HasDerivAt (fun t => t ^ 2 * F₂ t) (2 * s * f₂ (s - 1)) s) ∧
    (∀ s : ℝ, β₂ < s → HasDerivAt (fun t => t ^ 2 * f₂ t) (2 * s * F₂ (s - 1)) s) ∧
    AntitoneOn F₂ (Set.Ioi 0) ∧ MonotoneOn f₂ (Set.Ioi 0) ∧
    Tendsto F₂ atTop (𝓝 1) ∧ Tendsto f₂ atTop (𝓝 1) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s →
      |F₂ s - 1| ≤ C * Real.exp (-s) ∧ |f₂ s - 1| ≤ C * Real.exp (-s))

/-- **Tightened Diamond–Halberstam–Richert sieve in dimension `κ = 2`** (per R136 & R138):
fixes `(F₂, f₂)` to the exact DH08 Theorem 6.1 delay-ODE solution `IsDHRFuncs2 F₂ f₂` and
restricts the domain to `y ≥ e` (as in DH08 Theorem 9.1, (9.9)–(9.10), p. 104). -/
def DHRSieve2Strict : Prop :=
  ∀ F₂ f₂ : ℝ → ℝ, IsDHRFuncs2 F₂ f₂ →
    ∀ (K : ℝ) (ω : ℕ → ℝ), SieveDim2 ω K →
      ∃ C_K : ℝ, 0 < C_K ∧
      ∀ (X y z : ℝ) (S_cnt : ℝ) (r : ℕ → ℝ),
        0 < X → 2 ≤ z → z ≤ y → Real.exp 1 ≤ y →
        let Vz := ∏ p ∈ (Finset.range ⌈z⌉₊).filter Nat.Prime, (1 - ω p / (p : ℝ))
        let s := Real.log y / Real.log z
        let err := C_K * (Real.log (Real.log y)) ^ 2 / (Real.log y) ^ (1 / 6 : ℝ)
        let Rsum := 2 * ∑ m ∈ (Finset.range ⌈y⌉₊).filter (fun m => 1 ≤ m ∧ Squarefree m ∧
          ∀ p : ℕ, p ∈ m.primeFactors → (p : ℝ) < z), ((m.divisors.card : ℝ) ^ 2) * |r m|
        (∀ (C_seq : Finset ℕ),
          S_cnt = ((C_seq.filter (fun c => ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬ p ∣ c)).card : ℝ) →
          (∀ m : ℕ, 1 ≤ m → Squarefree m → (∀ p : ℕ, p ∈ m.primeFactors → (p : ℝ) < z) →
            ((C_seq.filter (fun c => m ∣ c)).card : ℝ) =
              X * (∏ p ∈ m.primeFactors, ω p / (p : ℝ)) + r m) →
          S_cnt ≤ X * Vz * (F₂ s + err) + Rsum ∧
          S_cnt ≥ X * Vz * (f₂ s - err) - Rsum)

#print axioms iwaniec_beta_unique_enclosure

end DigitSums.D2SieveSpecs
