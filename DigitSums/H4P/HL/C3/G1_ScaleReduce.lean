import Mathlib
import DigitSums.H4P.SpecHL
import DigitSums.H4P.HL.C2.Headline
import DigitSums.H4P.HL.C2.L2.L2a_Dirichlet
import DigitSums.H4P.HL.C2.L2.L2_MRT

/-!
# Node G1 (Duet C3): the skeleton of the proof of `lem:grh-L2`

Paper: `final-papers/v7.1/H4-final-v7.1.tex`, proof of `lem:grh-L2`, l.196–271.

The proof is organised as follows (this file formalises everything except the two cases):

* **Scale reduction (l.197, first sentence).** "For `V > X^{1/2}`, an arc of length `1/V` is
  contained in an arc of length `1/X^{1/2}`, so it suffices to treat `X^δ ≤ V ≤ X^{1/2}`."
  (`arcL2_anti`, `allCenterL2_zero_of_smallScale`.)
* **Parameters (l.197).** "Fix `A ≥ 1` and choose `B = 3A+30`, `K = 2B+10`, `b = B+K+2`,
  `D = 4b+A+20`, `Q = L^B`, `R = L^K`" (`L = log X`). (`expB`, `expK`, `expb`, `expD`.)
* **Dirichlet (l.197).** "the center `γ` of `J` writes as `γ = a/q + λ` with `1 ≤ q ≤ Q`,
  `(a,q) = 1`, `|λ| ≤ 1/(qQ)`." (`CenterApprox`, via Duet B's `dirichlet_arc`.)
* **Case 1 (l.200–257):** far frequencies `|λ| V > 2R`. (`Case1`.)
* **Case 2 (l.259–270):** near frequencies `|λ| V ≤ 2R`. (`Case2`.)

The case split is on `|λ| V` (the position of the arc's centre relative to its Dirichlet
fraction, measured in units of the arc length), NOT on `V`. The only split in `V` is the scale
reduction `V > X^{1/2} ↦ V = X^{1/2}`; both cases are then proved for `V ∈ [X^δ, X^{1/2}]`.

Main results:
* `smallScale_of_cases : Case1 → Case2 → SmallScale`;
* `allCenterL2_zero_of_smallScale : SmallScale → AllCenterL2 0`;
* `allCenterL2_zero_of_cases : Case1 → Case2 → AllCenterL2 0`;
* `grhL2_of_cases : (DirichletGRH → Case1) → (DirichletGRH → Case2) → Stmt.GrhL2`.

Reading choices (see `nodes/G1.md`):
* The arc `J` of length `1/V` is `Icc t (t + 1/V)` (SpecHL R4), so its centre is `t + 1/(2V)`.
* "`≪_{A,δ}`" in each case: a constant `C` chosen after `A, δ` and before `X, V, J, q, a, λ`.
* For `2 ≤ X < e` one has `Q = L^B < 1` and Dirichlet's theorem with `1 ≤ q ≤ Q` is empty;
  the paper does not mention this. Those `X` are bounded and are handled here by the trivial
  bound `|S| ≤ 2X log 4X` (`small_X_bound`); the case `Prop`s are vacuous there.
* "Fix `A ≥ 1`": the cases are stated for `A ≥ 1`; `A ∈ (0,1)` is reduced to `max A 1`.
-/

open MeasureTheory Set
open H4P.SpecHL

namespace H4P.HL.C3

/-! ### The paper's parameters (l.197) -/

/-- `B = 3A + 30` (so `Q = L^B`). -/
noncomputable def expB (A : ℝ) : ℝ := 3 * A + 30

/-- `K = 2B + 10` (so `R = L^K`). -/
noncomputable def expK (A : ℝ) : ℝ := 2 * expB A + 10

/-- `b = B + K + 2` (the major-arc denominator exponent of `𝔪_{b,D}`). -/
noncomputable def expb (A : ℝ) : ℝ := expB A + expK A + 2

/-- `D = 4b + A + 20` (the major-arc width exponent of `𝔪_{b,D}`). -/
noncomputable def expD (A : ℝ) : ℝ := 4 * expb A + A + 20

/-- The left side of `eq:all-center-L2` for the arc `J = [t, t + 1/V]`:
`∫_{J ∩ 𝔪_{b,D}} |S(α)|² dα`. -/
noncomputable def arcL2 (X b D t V : ℝ) : ℝ :=
  ∫ α in Icc t (t + 1 / V) ∩ minorArcs X b D, ‖S X α‖ ^ 2

/-- **Dirichlet data of the centre (l.197).** The centre `γ = t + 1/(2V)` of `J = [t, t + 1/V]`
writes as `γ = a/q + λ` with `1 ≤ q ≤ Q = L^B`, `(a, q) = 1` and `|λ| ≤ 1/(qQ)`. -/
def CenterApprox (X A t V : ℝ) (q : ℕ) (a : ℤ) (lam : ℝ) : Prop :=
  1 ≤ q ∧ (q : ℝ) ≤ Real.log X ^ expB A ∧ Int.gcd a q = 1 ∧
    t + 1 / (2 * V) = (a : ℝ) / (q : ℝ) + lam ∧
    |lam| ≤ 1 / ((q : ℝ) * Real.log X ^ expB A)

/-- **Case 1 of `lem:grh-L2` (v7.1 l.200–257), far frequencies `|λ| V > 2R`.** For every `A ≥ 1`
and `δ > 0` there is `C` such that for all `X ≥ 2`, `V ∈ [X^δ, X^{1/2}]`, arcs
`J = [t, t + 1/V]` and Dirichlet data `(q, a, λ)` of the centre of `J` (`CenterApprox`) with
`|λ| V > 2 L^K`: `∫_{J ∩ 𝔪_{b,D}} |S|² ≤ C X L^{-A}` (the display at l.251–256), with the
parameters `b = expb A`, `D = expD A` of l.197. -/
def Case1 : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ,
    ∀ X : ℝ, 2 ≤ X → ∀ V : ℝ, X ^ δ ≤ V → V ≤ X ^ (1 / 2 : ℝ) →
      ∀ (t : ℝ) (q : ℕ) (a : ℤ) (lam : ℝ), CenterApprox X A t V q a lam →
        2 * Real.log X ^ expK A < |lam| * V →
          arcL2 X (expb A) (expD A) t V ≤ C * X * Real.log X ^ (-A)

/-- **Case 2 of `lem:grh-L2` (v7.1 l.259–270), near frequencies `|λ| V ≤ 2R`.** Same as `Case1`
with the condition `|λ| V ≤ 2 L^K` (conclusion: the display at l.261–265 followed by the bound
`≪ X L^{-A}` of l.270). -/
def Case2 : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ,
    ∀ X : ℝ, 2 ≤ X → ∀ V : ℝ, X ^ δ ≤ V → V ≤ X ^ (1 / 2 : ℝ) →
      ∀ (t : ℝ) (q : ℕ) (a : ℤ) (lam : ℝ), CenterApprox X A t V q a lam →
        |lam| * V ≤ 2 * Real.log X ^ expK A →
          arcL2 X (expb A) (expD A) t V ≤ C * X * Real.log X ^ (-A)

/-- **The reduced range (l.197: "it suffices to treat `X^δ ≤ V ≤ X^{1/2}`").** For every `A ≥ 1`
and `δ > 0` there is `C` with `∫_{J ∩ 𝔪_{b,D}} |S|² ≤ C X L^{-A}` for all `X ≥ 2`,
`V ∈ [X^δ, X^{1/2}]` and arcs `J = [t, t + 1/V]`, where `b = expb A`, `D = expD A`. -/
def SmallScale : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ,
    ∀ X : ℝ, 2 ≤ X → ∀ V : ℝ, X ^ δ ≤ V → V ≤ X ^ (1 / 2 : ℝ) → ∀ t : ℝ,
      arcL2 X (expb A) (expD A) t V ≤ C * X * Real.log X ^ (-A)

/-! ### Elementary facts -/

theorem expB_pos {A : ℝ} (hA : 0 ≤ A) : 0 < expB A := by unfold expB; linarith

theorem expK_pos {A : ℝ} (hA : 0 ≤ A) : 0 < expK A := by
  unfold expK; linarith [expB_pos hA]

theorem expb_pos {A : ℝ} (hA : 0 ≤ A) : 0 < expb A := by
  unfold expb; linarith [expB_pos hA, expK_pos hA]

theorem expD_pos {A : ℝ} (hA : 0 ≤ A) : 0 < expD A := by
  unfold expD; linarith [expb_pos hA]

theorem arcL2_nonneg (X b D t V : ℝ) : 0 ≤ arcL2 X b D t V :=
  setIntegral_nonneg_of_ae_restrict (Filter.Eventually.of_forall fun _ => sq_nonneg _)

/-- **Monotonicity in the arc length (l.197).** An arc of length `1/V` starting at `t` is
contained in the arc of length `1/V'` starting at `t` when `0 < V' ≤ V`, and the integrand is
`≥ 0`; so the left side of `eq:all-center-L2` does not decrease. -/
theorem arcL2_anti {X b D t V V' : ℝ} (hV' : 0 < V') (hVV : V' ≤ V) :
    arcL2 X b D t V ≤ arcL2 X b D t V' := by
  unfold arcL2
  have h1 : 1 / V ≤ 1 / V' := one_div_le_one_div_of_le hV' hVV
  have hsub : Icc t (t + 1 / V) ∩ minorArcs X b D ⊆ Icc t (t + 1 / V') ∩ minorArcs X b D :=
    fun α hα => ⟨⟨hα.1.1, le_trans hα.1.2 (by linarith)⟩, hα.2⟩
  exact setIntegral_mono_set
    ((H4P.HL.C2.L2.continuous_normSq_S X).integrableOn_Icc.mono_set inter_subset_left)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)

/-- The constant of the trivial bound for `2 ≤ X < e`. -/
noncomputable def K0 : ℝ := (6 * Real.log 12) ^ 2

/-- **Bounded `X` (`2 ≤ X`, `log X < 1`).** The trivial bound `|S| ≤ 2X log 4X` gives
`∫_{J ∩ 𝔪} |S|² ≤ K0 ≤ K0 X L^{-A}` for every arc of length `1/V ≤ 1` and every `A > 0`. -/
theorem small_X_bound {X V A : ℝ} (b D t : ℝ) (hX : 2 ≤ X) (hL : Real.log X < 1) (hV : 1 ≤ V)
    (hA : 0 < A) : arcL2 X b D t V ≤ K0 * X * Real.log X ^ (-A) := by
  have hX1 : 1 ≤ X := by linarith
  have hL0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hX3 : X ≤ 3 := by
    have h := Real.exp_one_lt_d9
    have : X < Real.exp 1 := by
      rw [← Real.exp_log (show 0 < X by linarith)]
      exact Real.exp_lt_exp.mpr hL
    linarith
  have htriv := H4P.HL.C2.L2.integral_le_trivial hX1 hV t (minorArcs X b D)
  have hlog : Real.log (4 * X) ≤ Real.log 12 := Real.log_le_log (by linarith) (by linarith)
  have hlog0 : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
  have hM : (2 * X * Real.log (4 * X)) ^ 2 ≤ K0 := by
    unfold K0
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) hlog0)
      (mul_le_mul (by linarith) hlog hlog0 (by norm_num)) 2
  have hK0 : 0 ≤ K0 := by unfold K0; exact sq_nonneg _
  have hLA : 1 ≤ Real.log X ^ (-A) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hL0 hL.le (by linarith)
  have h1 : (1 : ℝ) ≤ X * Real.log X ^ (-A) := by nlinarith
  calc arcL2 X b D t V ≤ (2 * X * Real.log (4 * X)) ^ 2 := htriv
    _ ≤ K0 := hM
    _ = K0 * 1 := (mul_one _).symm
    _ ≤ K0 * (X * Real.log X ^ (-A)) := mul_le_mul_of_nonneg_left h1 hK0
    _ = K0 * X * Real.log X ^ (-A) := by ring

/-! ### Case 1 and Case 2 give the reduced range -/

/-- **Dirichlet splitting (l.197–200, l.259).** `Case1` and `Case2` together give the bound for
all `V ∈ [X^δ, X^{1/2}]`: for `log X ≥ 1` (so `Q = L^B ≥ 1`) Dirichlet's theorem
(`dirichlet_arc`, Duet B's L2a) gives data `(q, a, λ)` of the centre of `J`, and exactly one of
`|λ| V > 2R`, `|λ| V ≤ 2R` holds. -/
theorem smallScale_of_cases (h1 : Case1) (h2 : Case2) : SmallScale := by
  intro A hA δ hδ
  obtain ⟨C₁, hC₁⟩ := h1 A hA δ hδ
  obtain ⟨C₂, hC₂⟩ := h2 A hA δ hδ
  refine ⟨max C₁ 0 + max C₂ 0 + K0, ?_⟩
  intro X hX V hV1 hV2 t
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hA0 : 0 < A := by linarith
  have hL0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hLA : 0 ≤ Real.log X ^ (-A) := Real.rpow_nonneg hL0.le _
  have hXL : 0 ≤ X * Real.log X ^ (-A) := mul_nonneg hX0.le hLA
  have hV1' : 1 ≤ V := le_trans (Real.one_le_rpow hX1 hδ.le) hV1
  have hK0 : 0 ≤ K0 := by unfold K0; exact sq_nonneg _
  have hsplit : ∀ C : ℝ, C ≤ max C₁ 0 + max C₂ 0 + K0 →
      C * X * Real.log X ^ (-A) ≤ (max C₁ 0 + max C₂ 0 + K0) * X * Real.log X ^ (-A) := by
    intro C hC
    have := mul_le_mul_of_nonneg_right hC hXL
    simpa [mul_assoc] using this
  by_cases hL : Real.log X < 1
  · refine le_trans (small_X_bound _ _ t hX hL hV1' hA0) (hsplit K0 ?_)
    linarith [le_max_right C₁ 0, le_max_right C₂ 0]
  · have hL1 : 1 ≤ Real.log X := not_lt.mp hL
    have hQ1 : 1 ≤ Real.log X ^ expB A := Real.one_le_rpow hL1 (expB_pos hA0.le).le
    obtain ⟨q, hq, hqQ, a, hg, happ⟩ := H4P.HL.C2.L2.dirichlet_arc (t + 1 / (2 * V))
      (Real.log X ^ expB A) hQ1
    have hdata : CenterApprox X A t V q a (t + 1 / (2 * V) - (a : ℝ) / (q : ℝ)) :=
      ⟨hq, hqQ, hg, by ring, happ⟩
    by_cases hfar : 2 * Real.log X ^ expK A < |t + 1 / (2 * V) - (a : ℝ) / (q : ℝ)| * V
    · refine le_trans (hC₁ X hX V hV1 hV2 t q a _ hdata hfar) (hsplit C₁ ?_)
      linarith [le_max_left C₁ 0, le_max_right C₂ 0]
    · refine le_trans (hC₂ X hX V hV1 hV2 t q a _ hdata (not_lt.mp hfar)) (hsplit C₂ ?_)
      linarith [le_max_right C₁ 0, le_max_left C₂ 0]

/-! ### The reduced range gives `eq:all-center-L2` at `θ = 0` -/

/-- `L^{-A'} ≤ L^{-A}` for `L ≥ 1`, `A ≤ A'`. -/
theorem rpow_neg_mono {L A A' : ℝ} (hL : 1 ≤ L) (hAA : A ≤ A') : L ^ (-A') ≤ L ^ (-A) :=
  Real.rpow_le_rpow_of_exponent_le hL (by linarith)

/-- **Scale reduction (l.197, first sentence).** The bound on `X^δ ≤ V ≤ X^{1/2}` (for `A ≥ 1`)
gives `eq:all-center-L2` at level `θ = 0` for all `V ∈ [X^δ, X]` and all `A > 0`: an arc of
length `1/V` with `V > X^{1/2}` lies in the arc of length `X^{-1/2}` with the same left end
(`arcL2_anti`); `δ` is replaced by `min δ (1/2)` so that `V = X^{1/2}` is in the reduced range,
and `A ∈ (0, 1)` by `max A 1` ("Fix `A ≥ 1`", l.197). -/
theorem allCenterL2_zero_of_smallScale (h : SmallScale) : AllCenterL2 0 := by
  intro A hA δ hδ
  set A' := max A 1 with hA'
  set δ' := min δ (1 / 2) with hδ'
  have hA'1 : 1 ≤ A' := le_max_right _ _
  have hAA' : A ≤ A' := le_max_left _ _
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  obtain ⟨C, hC⟩ := h A' hA'1 δ' hδ'0
  refine ⟨expb A', expD A', expb_pos (by linarith), expD_pos (by linarith),
    max C 0 + K0, ?_⟩
  intro X hX V hV1 hV2 t
  rw [zero_add] at hV1
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hL0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hLA : 0 ≤ Real.log X ^ (-A) := Real.rpow_nonneg hL0.le _
  have hXL : 0 ≤ X * Real.log X ^ (-A) := mul_nonneg hX0.le hLA
  have hV1' : 1 ≤ V := le_trans (Real.one_le_rpow hX1 hδ.le) hV1
  have hK0 : 0 ≤ K0 := by unfold K0; exact sq_nonneg _
  change arcL2 X (expb A') (expD A') t V ≤ (max C 0 + K0) * X * Real.log X ^ (-A)
  have hsplit : ∀ C' : ℝ, C' ≤ max C 0 + K0 →
      C' * X * Real.log X ^ (-A) ≤ (max C 0 + K0) * X * Real.log X ^ (-A) := by
    intro C' hC'
    have := mul_le_mul_of_nonneg_right hC' hXL
    simpa [mul_assoc] using this
  by_cases hL : Real.log X < 1
  · refine le_trans (small_X_bound _ _ t hX hL hV1' hA) (hsplit K0 ?_)
    linarith [le_max_right C 0]
  · have hL1 : 1 ≤ Real.log X := not_lt.mp hL
    -- the reduced scale `V' = min V X^{1/2}`
    set V' := min V (X ^ (1 / 2 : ℝ)) with hV'
    have hXd : X ^ δ' ≤ X ^ δ := Real.rpow_le_rpow_of_exponent_le hX1 (min_le_left _ _)
    have hXh : X ^ δ' ≤ X ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (min_le_right _ _)
    have hV'1 : X ^ δ' ≤ V' := le_min (le_trans hXd hV1) hXh
    have hV'2 : V' ≤ X ^ (1 / 2 : ℝ) := min_le_right _ _
    have hV'0 : 0 < V' := lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 _) hV'1
    have hV'V : V' ≤ V := min_le_left _ _
    have hLA' : Real.log X ^ (-A') ≤ Real.log X ^ (-A) := rpow_neg_mono hL1 hAA'
    calc arcL2 X (expb A') (expD A') t V ≤ arcL2 X (expb A') (expD A') t V' := arcL2_anti hV'0 hV'V
      _ ≤ C * X * Real.log X ^ (-A') := hC X hX V' hV'1 hV'2 t
      _ ≤ max C 0 * X * Real.log X ^ (-A') := by
          have := mul_le_mul_of_nonneg_right (le_max_left C 0)
            (mul_nonneg hX0.le (Real.rpow_nonneg hL0.le (-A')))
          simpa [mul_assoc] using this
      _ ≤ max C 0 * X * Real.log X ^ (-A) := by
          have := mul_le_mul_of_nonneg_left hLA' (mul_nonneg (le_max_right C 0) hX0.le)
          simpa [mul_assoc] using this
      _ ≤ (max C 0 + K0) * X * Real.log X ^ (-A) := hsplit _ (by linarith)

/-! ### The skeleton of `lem:grh-L2` -/

/-- **G1 main theorem.** `Case 1 → Case 2 → eq:all-center-L2 at θ = 0`. -/
theorem allCenterL2_zero_of_cases (h1 : Case1) (h2 : Case2) : AllCenterL2 0 :=
  allCenterL2_zero_of_smallScale (smallScale_of_cases h1 h2)

/-- **Skeleton of `lem:grh-L2` for G0.** If both cases follow from GRH [Alp26], then
`Stmt.GrhL2` (frozen in `C2/Headline.lean`). -/
theorem grhL2_of_cases (h1 : Inputs.DirichletGRH → Case1) (h2 : Inputs.DirichletGRH → Case2) :
    H4P.HL.C2.Stmt.GrhL2 := fun hGRH => allCenterL2_zero_of_cases (h1 hGRH) (h2 hGRH)

end H4P.HL.C3
