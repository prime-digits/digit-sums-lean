import Mathlib
import DigitSums.H4P.HL.D.Case2_FromLift

/-!
# Case 2 of `lem:grh-L2`: assembly from the short-interval lift (Duet D)

Paper: `final-papers/v7.1/H4-final-v7.1.tex`, l.259–265 (Case 2, near frequencies `|λ| V ≤ 2R`).

Main result: `case2_of_lift : LiftMeanSquare → C3.Case2`.

Proof (bookkeeping around the lemmas of `Case2_FromLift`):
* `p = a/q`, `R = L^K`. On `J = [t, t+1/V]`: `|α - p| ≤ 1/(2V) + |λ| ≤ 3R/V` (`abs_sub_le_of_mem`).
* On `J ∩ 𝔪_{b,D}`: `L^D/X < distZ(α - p) ≤ |α - p|` since `q ≤ L^B ≤ L^b`
  (`gt_of_minor`).
* `|S(α)|² ≤ 2|F(α-p)|² + 2|kq M(α-p)|²` (`S_split`).
* `h = ⌊V/(32R)⌋`: `h |α - p| ≤ 3/32 ≤ 1/6` on `J`, so `F_part_le` and `LiftMeanSquare` bound the
  `F` piece by `2 C X L^{-A}`; `integral_M_le` with `c = L^D/X` bounds the `M` piece by
  `X L^{-D} ≤ X L^{-A}`.
* Degenerate ranges, outside the paper's argument:
  - `log X < 1`: `small_X_bound` (as in `G1`);
  - `V < 64 L^K`: then `X^δ < 64 L^K`, so `X < X₁` for some `X₁ = X₁(A, δ)`
    (`isLittleO_log_rpow_rpow_atTop`), and the trivial bound `integral_le_trivial` is used
    (the paper's `y = V/(32R)` is `< 2` there; the paper does not mention this range);
  - `L^D/X > 1/2`: then `J ∩ 𝔪 = ∅` (every point would have `1/2 < |α - p| ≤ 1/2`).

The parameters supplied to `LiftMeanSquare` are exactly those in its definition:
`log X ≥ 1`, `1 ≤ q ≤ L^B`, `(a,q) = 1`, `1 ≤ h`, `X^δ ≤ V ≤ 64 h L^K`, `h ≤ V ≤ X^{1/2}`.
So no corrected `LiftMeanSquare'` is needed.
-/

open MeasureTheory
open H4P.SpecHL H4P.HL.C3

namespace H4P.HL.D.Case2

lemma distZ_le_abs (x : ℝ) : distZ x ≤ |x| := by
  have := round_le x 0
  simpa [distZ] using this

/-- On `J = [t, t + 1/V]` with centre `t + 1/(2V) = p + λ`: `|α - p| ≤ 1/(2V) + |λ|`. -/
lemma abs_sub_le_of_mem {t V p lam α : ℝ} (hV : 0 < V) (hc : t + 1 / (2 * V) = p + lam)
    (hα : α ∈ Set.Icc t (t + 1 / V)) : |α - p| ≤ 1 / (2 * V) + |lam| := by
  have h1 : α - p = (α - (t + 1 / (2 * V))) + lam := by rw [hc]; ring
  have hV2 : 1 / V = 2 * (1 / (2 * V)) := by field_simp
  have h2 : |α - (t + 1 / (2 * V))| ≤ 1 / (2 * V) := by
    rw [abs_le]
    constructor <;> linarith [hα.1, hα.2]
  rw [h1]; exact (abs_add_le _ _).trans (by linarith)

/-- On the minor arcs `𝔪_{b,D}`, for `1 ≤ q ≤ L^b`, `(a,q) = 1`: `L^D/X < distZ(α - a/q)`. -/
lemma gt_of_minor {X b D α : ℝ} {q : ℕ} {a : ℤ} (hq : 1 ≤ q) (hqb : (q : ℝ) ≤ Real.log X ^ b)
    (hg : Int.gcd a q = 1) (hα : α ∈ minorArcs X b D) :
    Real.log X ^ D / X < distZ (α - (a : ℝ) / (q : ℝ)) := by
  by_contra hcon
  exact hα ⟨q, hq, hqb, a, hg, not_lt.mp hcon⟩

/-- `(x + y)² ≤ 2x² + 2y²` for norms. -/
lemma norm_add_sq_le (u v : ℂ) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h := norm_add_le u v
  have h0 := norm_nonneg (u + v)
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg u, norm_nonneg v]

/-- **Bounded `X` from `V < 64 L^K`.** For `δ > 0`, `K` there is `X₁ ≥ 2` such that
`X ≥ X₁ → 64 (log X)^K ≤ X^δ`. -/
lemma exists_X1 (K δ : ℝ) (hδ : 0 < δ) :
    ∃ X1 : ℝ, 2 ≤ X1 ∧ ∀ X : ℝ, X1 ≤ X → 64 * Real.log X ^ K ≤ X ^ δ := by
  have hlo := isLittleO_log_rpow_rpow_atTop K hδ
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (hlo.bound (show (0 : ℝ) < 1 / 64 by norm_num))
  refine ⟨max X0 2, le_max_right _ _, fun X hX => ?_⟩
  have h := hX0 X (le_trans (le_max_left _ _) hX)
  have hX1 : 1 ≤ X := by linarith [le_max_right X0 2]
  have hL : 0 ≤ Real.log X := Real.log_nonneg hX1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h
  linarith

/-- **Case 2 of `lem:grh-L2` (v7.1 l.259–270) from the lift mean square.** -/
theorem case2_of_lift (hLift : LiftMeanSquare) : C3.Case2 := by
  intro A hA δ hδ
  obtain ⟨CL, hCL⟩ := hLift A hA δ hδ
  have hA0 : 0 < A := by linarith
  have hK0 : 0 < expK A := expK_pos hA0.le
  obtain ⟨X1, hX12, hX1⟩ := exists_X1 (expK A) δ hδ
  set M0 : ℝ := (2 * X1 * Real.log (4 * X1)) ^ 2 with hM0
  set L0 : ℝ := Real.log X1 with hL0def
  have hM0nn : 0 ≤ M0 := sq_nonneg _
  have hL0pos : 0 < L0 := Real.log_pos (by linarith)
  have hKK0 : 0 ≤ K0 := by unfold K0; exact sq_nonneg _
  have hT0 : 0 ≤ M0 * L0 ^ A := mul_nonneg hM0nn (Real.rpow_nonneg hL0pos.le _)
  have hCL0 : 0 ≤ max CL 0 := le_max_right _ _
  refine ⟨2 * max CL 0 + 1 + K0 + M0 * L0 ^ A, ?_⟩
  intro X hX V hV1 hV2 t q a lam hca hnear
  obtain ⟨hq1, hqB, hg, hcen, hlamQ⟩ := hca
  have hX0 : 0 < X := by linarith
  have hXone : 1 ≤ X := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  set L := Real.log X with hLdef
  have hLA : 0 ≤ L ^ (-A) := Real.rpow_nonneg hLpos.le _
  have hXL : 0 ≤ X * L ^ (-A) := mul_nonneg hX0.le hLA
  have hV1' : 1 ≤ V := le_trans (Real.one_le_rpow hXone hδ.le) hV1
  have hV0 : 0 < V := by linarith
  have hsplit : ∀ C' : ℝ, C' ≤ 2 * max CL 0 + 1 + K0 + M0 * L0 ^ A →
      C' * X * L ^ (-A) ≤ (2 * max CL 0 + 1 + K0 + M0 * L0 ^ A) * X * L ^ (-A) := by
    intro C' hC'
    have := mul_le_mul_of_nonneg_right hC' hXL
    simpa [mul_assoc] using this
  -- (i) `log X < 1`
  by_cases hLsmall : L < 1
  · exact le_trans (small_X_bound _ _ t hX hLsmall hV1' hA0) (hsplit K0 (by linarith))
  have hL1 : 1 ≤ L := not_lt.mp hLsmall
  set R := L ^ expK A with hRdef
  have hR1 : 1 ≤ R := Real.one_le_rpow hL1 hK0.le
  have hR0 : 0 < R := by linarith
  -- (ii) `V < 64 R`: bounded `X`
  by_cases hVsmall : V < 64 * R
  · have hXX1 : X < X1 := by
      by_contra hcon
      have := hX1 X (not_lt.mp hcon)
      linarith
    have htriv := H4P.HL.C2.L2.integral_le_trivial hXone hV1' t
      (minorArcs X (expb A) (expD A))
    have hlog4 : Real.log (4 * X) ≤ Real.log (4 * X1) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog40 : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
    have hM : (2 * X * Real.log (4 * X)) ^ 2 ≤ M0 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hlog40)
        (mul_le_mul (by linarith) hlog4 hlog40 (by linarith)) 2
    have hLL0 : L ≤ L0 := Real.log_le_log hX0 hXX1.le
    have hLApos : 0 < L ^ A := Real.rpow_pos_of_pos hLpos _
    have hLAle : L ^ A ≤ L0 ^ A := Real.rpow_le_rpow hLpos.le hLL0 hA0.le
    have hkey : M0 ≤ M0 * L0 ^ A * X * L ^ (-A) := by
      rw [Real.rpow_neg hLpos.le]
      rw [show M0 * L0 ^ A * X * (L ^ A)⁻¹ = M0 * (L0 ^ A / L ^ A) * X by
        field_simp]
      have h1 : 1 ≤ L0 ^ A / L ^ A := by rw [le_div_iff₀ hLApos]; linarith
      have h2 : M0 ≤ M0 * (L0 ^ A / L ^ A) := le_mul_of_one_le_right hM0nn h1
      nlinarith
    calc arcL2 X (expb A) (expD A) t V ≤ (2 * X * Real.log (4 * X)) ^ 2 := htriv
      _ ≤ M0 := hM
      _ ≤ M0 * L0 ^ A * X * L ^ (-A) := hkey
      _ ≤ _ := hsplit _ (by linarith)
  have hVR : 64 * R ≤ V := not_lt.mp hVsmall
  -- geometry of the arc
  set p : ℝ := (a : ℝ) / (q : ℝ) with hpdef
  have hlam : |lam| ≤ 2 * R / V := by rw [le_div_iff₀ hV0]; linarith
  have hgeo : ∀ α ∈ Set.Icc t (t + 1 / V), |α - p| ≤ 3 * R / V := by
    intro α hα
    have h1 := abs_sub_le_of_mem hV0 hcen hα
    have h2 : 1 / (2 * V) ≤ R / V := by
      rw [div_le_div_iff₀ (by linarith) hV0]; nlinarith
    have h3 : 1 / (2 * V) + |lam| ≤ 3 * R / V := by
      have : 3 * R / V = R / V + 2 * R / V := by ring
      linarith
    linarith
  have h3RV : 3 * R / V ≤ 1 / 2 := by
    rw [div_le_iff₀ hV0]; linarith
  -- minor-arc lower bound
  have hBb : expB A ≤ expb A := by
    unfold expb; linarith [expK_pos hA0.le]
  have hqb : (q : ℝ) ≤ L ^ expb A :=
    le_trans hqB (Real.rpow_le_rpow_of_exponent_le hL1 hBb)
  set c : ℝ := L ^ expD A / X with hcdef
  have hc0 : 0 < c := div_pos (Real.rpow_pos_of_pos hLpos _) hX0
  have hEgeo : ∀ α ∈ Set.Icc t (t + 1 / V) ∩ minorArcs X (expb A) (expD A),
      c < |α - p| ∧ |α - p| ≤ 1 / 2 := by
    intro α hα
    have h1 := gt_of_minor hq1 hqb hg hα.2
    have h2 := distZ_le_abs (α - p)
    exact ⟨lt_of_lt_of_le h1 h2, le_trans (hgeo α hα.1) h3RV⟩
  -- (iii) `c > 1/2`: the set is empty
  by_cases hcbig : 1 / 2 < c
  · have hempty : Set.Icc t (t + 1 / V) ∩ minorArcs X (expb A) (expD A) = ∅ := by
      ext α
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hα
      have := hEgeo α hα
      linarith [this.1, this.2]
    have h0 : arcL2 X (expb A) (expD A) t V = 0 := by
      unfold arcL2; rw [hempty]; simp
    rw [h0]
    have : 0 ≤ 2 * max CL 0 + 1 + K0 + M0 * L0 ^ A := by linarith
    exact mul_nonneg (mul_nonneg this hX0.le) hLA
  have hc2 : c ≤ 1 / 2 := not_lt.mp hcbig
  -- the lift parameter `h = ⌊V/(32R)⌋`
  set y : ℝ := V / (32 * R) with hydef
  have hy2 : 2 ≤ y := by rw [hydef, le_div_iff₀ (by linarith)]; linarith
  set h : ℕ := ⌊y⌋₊ with hhdef
  have hhy : (h : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hyh : y < h + 1 := Nat.lt_floor_add_one y
  have hh1 : 1 ≤ h := Nat.le_floor (by norm_num; linarith)
  have hh1' : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hhgeo : ∀ α ∈ Set.Icc t (t + 1 / V), (h : ℝ) * |α - p| ≤ 1 / 6 := by
    intro α hα
    have h1 := hgeo α hα
    have h2 : (h : ℝ) * |α - p| ≤ y * (3 * R / V) :=
      mul_le_mul hhy h1 (abs_nonneg _) (by linarith)
    have h3 : y * (3 * R / V) = 3 / 32 := by
      rw [hydef]; field_simp
    linarith
  have hXd : X ^ δ ≤ 64 * h * L ^ expK A := by
    have : V < 64 * h * R := by
      have h1 : y < 2 * h := by linarith
      rw [hydef, div_lt_iff₀ (by linarith)] at h1
      linarith
    linarith
  have hhX : (h : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
    have : y ≤ V := div_le_self hV0.le (by linarith)
    linarith
  have hLift := hCL X hX hL1 q a hq1 hqB hg h hh1 hXd hhX
  -- the decomposition
  set E := Set.Icc t (t + 1 / V) ∩ minorArcs X (expb A) (expD A) with hEdef
  have hEmeas : MeasurableSet E :=
    measurableSet_Icc.inter (DigitSums.H4P.HL.C.measurableSet_minorArcs X _ _)
  set fF : ℝ → ℝ := fun α => ‖∑ n ∈ win X, coef q a n * e (n * (α - p))‖ ^ 2 with hfF
  set fM : ℝ → ℝ := fun α => ‖(kq q : ℂ) * Mg X (α - p)‖ ^ 2 with hfM
  have hcF : Continuous fF :=
    ((G10.continuous_sum_e (win X) (coef q a)).comp
      (continuous_id.sub continuous_const)).norm.pow 2
  have hcM : Continuous fM := (continuous_const.mul (continuous_Mg X p)).norm.pow 2
  have hcS : Continuous (fun α => ‖S X α‖ ^ 2) := H4P.HL.C2.L2.continuous_normSq_S X
  have hIF : IntegrableOn fF E := hcF.integrableOn_Icc.mono_set Set.inter_subset_left
  have hIM : IntegrableOn fM E := hcM.integrableOn_Icc.mono_set Set.inter_subset_left
  have hIS : IntegrableOn (fun α => ‖S X α‖ ^ 2) E :=
    hcS.integrableOn_Icc.mono_set Set.inter_subset_left
  have hpt : ∀ α ∈ E, ‖S X α‖ ^ 2 ≤ 2 * fF α + 2 * fM α := by
    intro α _
    have : S X α = S X (p + (α - p)) := by congr 1; ring
    rw [this, hpdef, S_split]
    exact norm_add_sq_le _ _
  have hstep1 : ∫ α in E, ‖S X α‖ ^ 2 ≤ ∫ α in E, (2 * fF α + 2 * fM α) :=
    setIntegral_mono_on hIS ((hIF.const_mul 2).add (hIM.const_mul 2)) hEmeas hpt
  have hstep2 : ∫ α in E, (2 * fF α + 2 * fM α) =
      2 * (∫ α in E, fF α) + 2 * (∫ α in E, fM α) := by
    rw [integral_add (hIF.const_mul 2) (hIM.const_mul 2), integral_const_mul,
      integral_const_mul]
  have hF1 : ∫ α in E, fF α ≤ ∫ α in Set.Icc t (t + 1 / V), fF α :=
    setIntegral_mono_set hcF.integrableOn_Icc
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall Set.inter_subset_left)
  have hV1inv : 1 / V ≤ 1 := by rw [div_le_one hV0]; exact hV1'
  have hF2 := F_part_le X p t (1 / V) (by positivity) hV1inv q a h hh1 hhgeo
  have hM1 : ∫ α in E, fM α ≤ 1 / (2 * c) :=
    integral_M_le X p c (kq q) E hX0.le hc0 hc2 (abs_kq_le q hq1) hEgeo
  have hDA : A ≤ expD A := by unfold expD; linarith [expb_pos hA0.le]
  have hcinv : 1 / c = X * L ^ (-expD A) := by
    rw [hcdef, Real.rpow_neg hLpos.le]; field_simp
  have hLD : L ^ (-expD A) ≤ L ^ (-A) := rpow_neg_mono hL1 hDA
  have hCLX : CL * X * L ^ (-A) ≤ max CL 0 * X * L ^ (-A) := by
    have := mul_le_mul_of_nonneg_right (le_max_left CL 0) hXL
    simpa [mul_assoc] using this
  change ∫ α in E, ‖S X α‖ ^ 2 ≤ _
  calc ∫ α in E, ‖S X α‖ ^ 2
      ≤ 2 * (∫ α in E, fF α) + 2 * (∫ α in E, fM α) := hstep2 ▸ hstep1
    _ ≤ 2 * (max CL 0 * X * L ^ (-A)) + 2 * (1 / (2 * c)) := by
        gcongr
        exact le_trans hF1 (le_trans hF2 (le_trans hLift hCLX))
    _ = 2 * max CL 0 * X * L ^ (-A) + X * L ^ (-expD A) := by
        rw [← hcinv]; field_simp
    _ ≤ 2 * max CL 0 * X * L ^ (-A) + X * L ^ (-A) := by
        gcongr
    _ = (2 * max CL 0 + 1) * X * L ^ (-A) := by ring
    _ ≤ _ := hsplit _ (by linarith)

end H4P.HL.D.Case2

#print axioms H4P.HL.D.Case2.case2_of_lift
