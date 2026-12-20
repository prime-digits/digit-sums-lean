import DigitSums.H4P.SpecHL

/-!
# H4P.SpecD5.Window — frozen statements of the window principle (Paper 4 v8, §1.4, App. L)

Statements only, as `def Spec_… : Prop` (no `theorem`, no `sorry`, no `axiom`).
Source: `d1220-docs/p4v8/Paper-4-source.tex` (Paper 4 v8, 20 Dec 2026; v8.1 differs only in
App. F.1 and App. G §8, which none of these statements touches):
* `thm:window-autocorr` (l.195–201) ↦ `Spec_thm_window_autocorr`
* `thm:short-typeI`     (l.203–210) ↦ `Spec_thm_short_typeI`
* `cor:typeI-bilinear`  (l.212–226) ↦ `Spec_cor_typeI_bilinear`
Constants: `eq:short-constants` (l.188–193).

Reused from the frozen `H4P/SpecHL.lean` (definitions identical to the paper's):
`H4P.SpecHL.sb` (`s_b`, with `s_b(n) = 0` for `n < 0`, exactly the paper's Notation, l.54),
`H4P.SpecHL.e` (`e(t) = exp(2πit)`), `H4P.SpecHL.distZ` (`‖t‖ = dist(t, ℤ)`).

Every reading choice is listed in `d1220-docs/p4v8/FROZEN-P4-D5.md`.
-/

open Finset Filter MeasureTheory

namespace H4P.SpecD5

open H4P.SpecHL

/-! ### Shared notation (also used by `Joint` and `AppM`) -/

/-- `(b - 1)γ ∉ ℤ`. -/
def NonRes (b : ℕ) (γ : ℝ) : Prop := ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ (z : ℝ)

/-- The digit character `g(n) = e(γ s_b(n))` on integers (`s_b(n) = 0` for `n < 0`). -/
noncomputable def gDig (b : ℕ) (γ : ℝ) (n : ℤ) : ℂ := e (γ * (sb b n : ℝ))

/-- `Q(x) = A x² + B x + C` on integers. -/
def quadZ (A B C x : ℤ) : ℤ := A * x ^ 2 + B * x + C

/-! ### `eq:short-constants` (l.188–193) -/

/-- `ρ_b^* = 1 - 8‖(b-1)γ‖² / (b (b+1)²)`. -/
noncomputable def rhoStar (b : ℕ) (γ : ℝ) : ℝ :=
  1 - 8 * distZ (((b : ℝ) - 1) * γ) ^ 2 / ((b : ℝ) * ((b : ℝ) + 1) ^ 2)

/-- `σ^* = log_b(1/ρ_b^*)`. -/
noncomputable def sigmaStar (b : ℕ) (γ : ℝ) : ℝ := Real.logb b (1 / rhoStar b γ)

/-- `c^* = σ^*/25`. -/
noncomputable def cStar (b : ℕ) (γ : ℝ) : ℝ := sigmaStar b γ / 25

/-- `δ_1^* = σ^*/40`. -/
noncomputable def delta1Star (b : ℕ) (γ : ℝ) : ℝ := sigmaStar b γ / 40

/-- Hypotheses on `Q = Ax² + Bx + C` in `thm:window-autocorr`, with ceiling exponent `δ₁`:
`A ≥ 1`, `2A ≤ X^{δ₁}`, `|B| ≤ AX`, and `Q > 0` on the real interval `[X, 4X]` (reading W2). -/
def QuadHyp (δ₁ X : ℝ) (A B C : ℤ) : Prop :=
  1 ≤ A ∧ 2 * (A : ℝ) ≤ X ^ δ₁ ∧ |(B : ℝ)| ≤ (A : ℝ) * X ∧
    ∀ t : ℝ, X ≤ t → t ≤ 4 * X → 0 < (A : ℝ) * t ^ 2 + (B : ℝ) * t + (C : ℝ)

/-- The normalised autocorrelation `|I|⁻¹ ∑_{x∈I} g(Q(x+r)) \overline{g(Q(x))}` on the integer
interval `I = [lo, hi)`. -/
noncomputable def autoCorr (b : ℕ) (γ : ℝ) (A B C r lo hi : ℤ) : ℂ :=
  (1 / ((Ico lo hi).card : ℂ)) * ∑ x ∈ Ico lo hi,
    gDig b γ (quadZ A B C (x + r)) * (starRingEnd ℂ) (gDig b γ (quadZ A B C x))

/-- The autocorrelation bound `eq:window-autocorr` for one regime: ceiling exponent `δ₁`,
saving `c`, and minimal interval length `ℓ(X)`; every integer interval `I ⊂ [X, 7X/2)` with
`|I| ≥ ℓ(X)`, every admissible `Q`, every integer `1 ≤ r ≤ X^{δ₁}`. -/
def AutoCorrBound (b : ℕ) (γ : ℝ) (δ₁ c : ℝ) (ℓ : ℝ → ℝ) (X₀ C : ℝ) : Prop :=
  ∀ X : ℝ, X₀ ≤ X → ∀ lo hi : ℤ,
    (∀ x ∈ Ico lo hi, X ≤ (x : ℝ) ∧ (x : ℝ) < 7 * X / 2) → ℓ X ≤ ((Ico lo hi).card : ℝ) →
    ∀ A B C' : ℤ, QuadHyp δ₁ X A B C' → ∀ r : ℤ, 1 ≤ r → (r : ℝ) ≤ X ^ δ₁ →
      ‖autoCorr b γ A B C' r lo hi‖ ≤ C * X ^ (-c)

/-- **`thm:window-autocorr` (l.195–201).** For `b ≥ 2` and `(b-1)γ ∉ ℤ` there is `X₀ = X₀(b,γ) ≥ 2`
(and an implied constant `C = C(b,γ)`) such that the dyadic bound (`|I| ≥ X/2`, `δ₁^*`, `c^*`)
and the sub-dyadic bound (`|I| ≥ X^{1-σ^*/24}`, `δ_{1,sub} = σ^*/48`, `c_sub = σ^*/35`) hold for all
`X ≥ X₀`. (One `X₀`, one `C` for both: equivalent to separate ones, by taking maxima.) -/
def Spec_thm_window_autocorr : Prop :=
  ∀ (b : ℕ) (γ : ℝ), 2 ≤ b → NonRes b γ →
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∃ C : ℝ,
      AutoCorrBound b γ (delta1Star b γ) (cStar b γ) (fun X => X / 2) X₀ C ∧
      AutoCorrBound b γ (sigmaStar b γ / 48) (sigmaStar b γ / 35)
        (fun X => X ^ (1 - sigmaStar b γ / 24)) X₀ C

/-- **`thm:short-typeI` (l.203–210).** Under the hypotheses of `thm:window-autocorr`: there are
`X₀ = X₀(b,γ) ≥ 2` and `C = C(b,γ)` such that for all `X ≥ X₀`, every admissible `Q` (`δ₁^*`),
every real `1 ≤ H ≤ X`, every `θ ∈ ℝ` and every integer interval `I₀ ⊂ [X, 2X)` with `|I₀| ≥ X/2`,
`|I₀|⁻¹ ∑_{x∈I₀} |H⁻¹ ∑_{0≤h<H} g(Q(x+h)) e(θh)|² ≤ C (X^{-c^*} + min(H, X^{δ₁^*})⁻¹)`.
The integers `0 ≤ h < H` are `range ⌈H⌉₊`. -/
def Spec_thm_short_typeI : Prop :=
  ∀ (b : ℕ) (γ : ℝ), 2 ≤ b → NonRes b γ →
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∃ C : ℝ,
      ∀ X : ℝ, X₀ ≤ X → ∀ A B C' : ℤ, QuadHyp (delta1Star b γ) X A B C' →
      ∀ H : ℝ, 1 ≤ H → H ≤ X → ∀ θ : ℝ, ∀ lo hi : ℤ,
        (∀ x ∈ Ico lo hi, X ≤ (x : ℝ) ∧ (x : ℝ) < 2 * X) → X / 2 ≤ ((Ico lo hi).card : ℝ) →
          (1 / ((Ico lo hi).card : ℝ)) * ∑ x ∈ Ico lo hi,
              ‖(1 / (H : ℂ)) * ∑ h ∈ range ⌈H⌉₊,
                  gDig b γ (quadZ A B C' (x + h)) * e (θ * h)‖ ^ 2
            ≤ C * (X ^ (-cStar b γ) + (min H (X ^ delta1Star b γ))⁻¹)

/-! ### `cor:typeI-bilinear` (l.212–226) -/

/-- The integers `m` with `M ≤ m < 2M`. -/
noncomputable def dyadM (M : ℝ) : Finset ℕ :=
  (range ⌈2 * M⌉₊).filter (fun m => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)

/-- The integers `n ≥ 0` with `X < mn ≤ 2X`. -/
noncomputable def hypN (X : ℝ) (m : ℕ) : Finset ℕ :=
  (range (⌊2 * X⌋₊ + 1)).filter (fun n => X < (m : ℝ) * n ∧ (m : ℝ) * n ≤ 2 * X)

/-- `S_I(α) = ∑_{M≤m<2M} a_m ∑_{X<mn≤2X} g(P(mn)) e(αmn)`, `P(y) = a₂y² + a₁y + a₀`. -/
noncomputable def SI (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (X M : ℝ) (a : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ m ∈ dyadM M, a m * ∑ n ∈ hypN X m,
    gDig b γ (quadZ a₂ a₁ a₀ ((m * n : ℕ) : ℤ)) * e (α * ((m * n : ℕ) : ℝ))

/-- `S_I^{log}(α) = ∑_{M≤m<2M} a_m ∑_{X<mn≤2X} (log n) g(P(mn)) e(αmn)`. -/
noncomputable def SIlog (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (X M : ℝ) (a : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ m ∈ dyadM M, a m * ∑ n ∈ hypN X m,
    (Real.log n : ℂ) * gDig b γ (quadZ a₂ a₁ a₀ ((m * n : ℕ) : ℤ)) * e (α * ((m * n : ℕ) : ℝ))

/-- The left side of `eq:typeI-bilinear` at centre `θ`:
`∫_{|α-θ|≤1/(2V)} (|S_I(α)|² + (log X)^{-2} |S_I^{log}(α)|²) dα`. -/
noncomputable def bilinLHS (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (X M V : ℝ) (a : ℕ → ℂ) (θ : ℝ) : ℝ :=
  ∫ α in Set.Icc (θ - 1 / (2 * V)) (θ + 1 / (2 * V)),
    (‖SI b γ a₂ a₁ a₀ X M a α‖ ^ 2 + ((Real.log X) ^ 2)⁻¹ * ‖SIlog b γ a₂ a₁ a₀ X M a α‖ ^ 2)

/-- `τ_k(m)`, the `k`-fold divisor function (ordered `k`-tuples with product `m`). -/
def tauK (k m : ℕ) : ℕ := (Nat.finMulAntidiag k m).card

/-- **`cor:typeI-bilinear` (l.212–226).** Fix `b ≥ 2`, `(b-1)γ ∉ ℤ`, `P(y) = a₂y² + a₁y + a₀` with
`a₂ ≥ 1`. Main bound: there are `X₁ = X₁(b,γ,P) ≥ 2` and `C = C(b,γ,P)`, both chosen before
`β ∈ (0,1]` (reading B1), such that for `V = X^β`, all `X ≥ X₁`, every real `1 ≤ M ≤
min(X^{(9/20)δ₁^*}, V/6)` (reading B2), all `(a_m)` and every centre `θ`,
`LHS ≤ C (M⁻¹ ∑_{M≤m<2M} |a_m|²) X (X^{-σ^*/41} + M/V)`.
"In particular": there are `X₁(β)` and `C(k)` (Skolem functions: `X₁` depends on `b,γ,P,β`, not
on `k`; `C` on `b,γ,P,k`, not on `β`) such that for `1 ≤ M ≤ X^{min((9/20)δ₁^*, β/2)}` and
`|a_m| ≤ τ_k(m)`, `LHS ≤ C(k) (log X)^{k²-1} X^{1 - min(σ^*/41, β/2)}` for `X ≥ X₁(β)`. -/
def Spec_cor_typeI_bilinear : Prop :=
  ∀ (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ), 2 ≤ b → NonRes b γ → 1 ≤ a₂ →
    (∃ X₁ : ℝ, 2 ≤ X₁ ∧ ∃ C : ℝ, ∀ β : ℝ, 0 < β → β ≤ 1 →
      ∀ X : ℝ, X₁ ≤ X → ∀ M : ℝ, 1 ≤ M →
        M ≤ min (X ^ ((9 / 20) * delta1Star b γ)) (X ^ β / 6) →
        ∀ (a : ℕ → ℂ) (θ : ℝ),
          bilinLHS b γ a₂ a₁ a₀ X M (X ^ β) a θ
            ≤ C * ((1 / M) * ∑ m ∈ dyadM M, ‖a m‖ ^ 2) * X *
                (X ^ (-(sigmaStar b γ / 41)) + M / X ^ β)) ∧
    (∃ (X₁ : ℝ → ℝ) (C : ℕ → ℝ), ∀ β : ℝ, 0 < β → β ≤ 1 → ∀ k : ℕ, 1 ≤ k →
      ∀ X : ℝ, X₁ β ≤ X → ∀ M : ℝ, 1 ≤ M →
        M ≤ X ^ (min ((9 / 20) * delta1Star b γ) (β / 2)) →
        ∀ a : ℕ → ℂ, (∀ m ∈ dyadM M, ‖a m‖ ≤ (tauK k m : ℝ)) → ∀ θ : ℝ,
          bilinLHS b γ a₂ a₁ a₀ X M (X ^ β) a θ
            ≤ C k * Real.log X ^ (k ^ 2 - 1) * X ^ (1 - min (sigmaStar b γ / 41) (β / 2)))

end H4P.SpecD5
