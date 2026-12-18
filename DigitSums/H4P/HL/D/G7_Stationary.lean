import DigitSums.H4P.HL.D.G6_Assembly

/-!
# Node G7 (Case 1 of `lem:grh-L2`, v7.1 l.228–240): stationary phase — REDUCTION

Paper: `final-papers/v7.1/H4-final-v7.1.tex`, l.228–237.

We reduce G7 (OURS, no inputs) to a normalized one-variable stationary-phase statement
`NormSP` (OPEN, not an Input), by the exact substitution `x = y(1 + t)` at the stationary point
`y = x_* = |γ|/(2π|ξ|)`:
`𝓜_{w,ξ}(1/2 + iγ) = y^{1/2} e^{iγ(log y − 1)} ∫ w(y(1+t)) (1+t)^{-1/2} e^{-iγ ψ(t)} dt`,
`ψ(t) = t − log(1 + t)` (`ψ(0) = ψ'(0) = 0`, `ψ''(0) = 1`), and
`statMain = c_± |ξ|^{-1/2} e^{iγ(log y − 1)} w(y)`, `|ξ|^{-1/2} = y^{1/2} (2π/|γ|)^{1/2}`.

* `Mw_rescale`, `statMain_rescale`: the two identities;
* `fR_symB`, `fR_tsupport`: `t ↦ w(y(1+t))` is a symbol at scale `X₁/y` supported in
  `[X/y − 1, 2X/y − 1]`;
* `g7_of_normSP : NormSP → G7_StationaryPhase`;
* toward `NormSP`: `normSP_nonstat`, the part of the normalized integral away from the critical
  point (`|t| ≥ η`) is `O_k((|a| V)^{-k})` (`k`-fold integration by parts via `nonstat` of G6);
* corollaries `case1_of_grh_G5_normSP`, `grhL2_of_nodes_G5_normSP`.
-/

open MeasureTheory Set Complex
open H4P.SpecHL
open scoped Real

namespace H4P.HL.D.Case1

open H4P.HL.C3

/-! ### The normalized stationary-phase statement -/

/-- The normalized phase `ψ(t) = t − log(1 + t)`. -/
noncomputable def psiSP (t : ℝ) : ℝ := t - Real.log (1 + t)

/-- The Fresnel constant `e(∓1/8)` for the phase `e^{-iaψ}`, `∓ = sgn a`. -/
noncomputable def cSP (a : ℝ) : ℂ := if 0 < a then e (-1 / 8) else e (1 / 8)

/-- **Normalized stationary phase (OPEN; a standard lemma, not an Input).** For a symbol `h`
(`‖h^{(j)}‖ ≤ C_j V^{-j}` for all `j`) supported in `[-9/10, 9]`, with `0 < V ≤ 1`, `|a| ≥ 1`
and `V² |a| ≥ c₀`:
`∫_{-19/20}^{10} h(t) (1+t)^{-1/2} e^{-iaψ(t)} dt = e(∓1/8) (2π/|a|)^{1/2} h(0) + O(V^{-2} |a|^{-3/2})`,
the constant depending on `(C_j)` and `c₀` only. (Second-order stationary phase at the
nondegenerate critical point `t = 0`, `ψ''(0) = 1`; the `O`-term is the first correction
`p₁ ≍ ‖h''‖/|a|` of [BKY13, (8.9)–(8.10)].) -/
def NormSP : Prop :=
  ∀ Cs : ℕ → ℝ, (∀ j, 0 ≤ Cs j) → ∀ c0 : ℝ, 0 < c0 → ∃ K : ℝ,
    ∀ (V a : ℝ) (h : ℝ → ℂ), 0 < V → V ≤ 1 → 1 ≤ |a| → c0 ≤ V ^ 2 * |a| →
      SymB Cs 1 V h → tsupport h ⊆ Icc (-9 / 10) 9 →
        ‖(∫ t in (-19 / 20 : ℝ)..10, h t * ((((1 + t) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) *
            exp (-(((a * psiSP t : ℝ) : ℂ) * I)))
          - cSP a * ((Real.sqrt (2 * π / |a|) : ℝ) : ℂ) * h 0‖
          ≤ K / (V ^ 2 * |a| * Real.sqrt |a|)

/-! ### Symbols -/

/-- Shrinking the scale keeps the symbol bounds. -/
theorem SymB.mono_V {C : ℕ → ℝ} {U V V' : ℝ} {f : ℝ → ℂ} (h : SymB C U V f) (hC : ∀ j, 0 ≤ C j)
    (hU : 0 ≤ U) (hV' : 0 < V') (hVV : V' ≤ V) : SymB C U V' f := by
  refine ⟨h.1, fun j x => (h.2 j x).trans ?_⟩
  exact div_le_div_of_nonneg_left (mul_nonneg (hC j) hU) (pow_pos hV' _)
    (pow_le_pow_left₀ hV'.le hVV _)

/-- The rescaled cutoff `t ↦ w(y(t + 1))`. -/
noncomputable def fR (A X y : ℝ) : ℝ → ℂ := fun t => (wc A X (y * (t + 1)) : ℂ)

theorem fR_symB (A X y : ℝ) (hy : 0 < y) (h1 : 0 < X1 A X) :
    SymB Cw 1 (X1 A X / y) (fR A X y) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun t => wc A X (y * (t + 1))) :=
    (DigitSums.H4P.HL.C.cutoffW_contDiff X (X1 A X)).comp
      (contDiff_const.mul (contDiff_id.add contDiff_const))
  refine ⟨ofRealCLM.contDiff.comp hc, fun j x => ?_⟩
  refine (norm_iteratedDeriv_ofReal_le j hc.contDiffAt).trans ?_
  have e1 : iteratedDeriv j (fun t => wc A X (y * (t + 1))) x =
      iteratedDeriv j (fun s => wc A X (y * s)) (x + 1) :=
    congrFun (iteratedDeriv_comp_add_const j (fun s => wc A X (y * s)) 1) x
  have e2 : iteratedDeriv j (fun s => wc A X (y * s)) (x + 1) =
      y ^ j * iteratedDeriv j (wc A X) (y * (x + 1)) :=
    congrFun (iteratedDeriv_comp_const_mul
      ((DigitSums.H4P.HL.C.cutoffW_contDiff X (X1 A X)).of_le (by exact_mod_cast le_top)) y) _
  rw [e1, e2, abs_mul, abs_of_pos (pow_pos hy _)]
  have := (Classical.choose_spec (DigitSums.H4P.HL.C.cutoffW_deriv_bound j)).2 X (X1 A X) h1
    (y * (x + 1))
  have hb : |iteratedDeriv j (wc A X) (y * (x + 1))| ≤ Cw j * (X1 A X)⁻¹ ^ j := this
  calc y ^ j * |iteratedDeriv j (wc A X) (y * (x + 1))| ≤ y ^ j * (Cw j * (X1 A X)⁻¹ ^ j) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg hy.le _)
    _ = Cw j * 1 / (X1 A X / y) ^ j := by
        rw [div_pow, inv_pow]; field_simp

theorem fR_tsupport (A X y : ℝ) (hy : 0 < y) (h1 : 0 < X1 A X) :
    tsupport (fR A X y) ⊆ Icc (X / y - 1) (2 * X / y - 1) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hn
  apply ht
  have : y * (t + 1) ≤ X ∨ 2 * X ≤ y * (t + 1) := by
    rcases not_and_or.mp hn with h | h
    · left
      have h' : t + 1 < X / y := by linarith [not_le.mp h]
      rw [lt_div_iff₀ hy] at h'; linarith
    · right
      have h' : 2 * X / y < t + 1 := by linarith [not_le.mp h]
      rw [div_lt_iff₀ hy] at h'; linarith
  simp [fR, wc, DigitSums.H4P.HL.C.cutoffW_eq_zero X (X1 A X) _ h1 this]

/-! ### The substitution `x = y(1 + t)` -/

/-- The pointwise identity behind `Mw_rescale`. -/
theorem integrand_rescale (A X ξ γ y t : ℝ) (hX : 0 < X) (h1 : 0 < X1 A X) (hy : 0 < y)
    (hst : 2 * π * ξ * y = -γ) :
    (wc A X (y * t + y) : ℂ) * e (ξ * (y * t + y)) * ((y * t + y : ℝ) : ℂ) ^ ((1 / 2 + γ * I) - 1)
      = (((Real.sqrt y)⁻¹ : ℝ) : ℂ) * exp (((γ * (Real.log y - 1) : ℝ) : ℂ) * I) *
        (fR A X y t * ((((1 + t) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) *
          exp (-(((γ * psiSP t : ℝ) : ℂ) * I))) := by
  by_cases hw : wc A X (y * t + y) = 0
  · have : fR A X y t = 0 := by
      simp only [fR]; rw [show y * (t + 1) = y * t + y by ring, hw, ofReal_zero]
    rw [hw, this]; simp
  have hpos : X < y * t + y := by
    by_contra hc
    exact hw (by simp [wc, DigitSums.H4P.HL.C.cutoffW_eq_zero X (X1 A X) _ h1 (Or.inl (not_lt.mp hc))])
  have ht : 0 < 1 + t := by
    have : 0 < y * (1 + t) := by nlinarith
    exact pos_of_mul_pos_right this hy.le
  have hx : 0 < y * t + y := by linarith
  rw [cpow_half_line hx]
  have hxy : y * t + y = y * (1 + t) := by ring
  have hfR : fR A X y t = (wc A X (y * t + y) : ℂ) := by
    simp only [fR]; rw [show y * (t + 1) = y * t + y by ring]
  rw [hfR, hxy, Real.mul_rpow hy.le ht.le, Real.log_mul hy.ne' ht.ne']
  have hsq : y ^ (-1 / 2 : ℝ) = (Real.sqrt y)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hy.le]; norm_num
  rw [hsq]
  unfold e psiSP
  have hst' : (2 * π * ξ * y : ℂ) = -γ := by exact_mod_cast hst
  have key : 2 * ↑π * I * ((ξ * (y * (1 + t)) : ℝ) : ℂ) +
      ((γ * (Real.log y + Real.log (1 + t)) : ℝ) : ℂ) * I =
      ((γ * (Real.log y - 1) : ℝ) : ℂ) * I + -(((γ * (t - Real.log (1 + t)) : ℝ) : ℂ) * I) := by
    push_cast
    linear_combination (I * (1 + t)) * hst'
  have : exp (2 * ↑π * I * ((ξ * (y * (1 + t)) : ℝ) : ℂ)) *
      exp (((γ * (Real.log y + Real.log (1 + t)) : ℝ) : ℂ) * I) =
      exp (((γ * (Real.log y - 1) : ℝ) : ℂ) * I) *
        exp (-(((γ * (t - Real.log (1 + t)) : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, key]
  rw [ofReal_mul ((√y)⁻¹)]
  linear_combination ((wc A X (y * (1 + t)) : ℂ) * (((√y)⁻¹ : ℝ) : ℂ) *
    ((((1 + t) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ)) * this

/-- **The substitution (OURS).** For `y > 0` with `2πξy = −γ` (the stationary point) and
`y/20 ≤ X`, `2X ≤ 11y`:
`𝓜_{w,ξ}(1/2 + iγ) = y^{1/2} e^{iγ(log y − 1)} ∫_{-19/20}^{10} w(y(1+t)) (1+t)^{-1/2} e^{-iγψ(t)} dt`. -/
theorem Mw_rescale (A X ξ γ y : ℝ) (hX : 0 < X) (h1 : 0 < X1 A X) (hy : 0 < y)
    (hy1 : y ≤ 20 * X) (hy2 : 2 * X ≤ 11 * y) (hst : 2 * π * ξ * y = -γ) :
    Mw A X ξ (1 / 2 + γ * I) = ((Real.sqrt y : ℝ) : ℂ) *
      exp (((γ * (Real.log y - 1) : ℝ) : ℂ) * I) *
      ∫ t in (-19 / 20 : ℝ)..10, fR A X y t * ((((1 + t) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) *
        exp (-(((γ * psiSP t : ℝ) : ℂ) * I)) := by
  set F : ℝ → ℂ := fun x => (wc A X x : ℂ) * e (ξ * x) * (x : ℂ) ^ ((1 / 2 + γ * I) - 1) with hF
  have hMw : Mw A X ξ (1 / 2 + γ * I) = ∫ x in Ioi (0 : ℝ), F x := rfl
  have hA : ∫ x in Ioi (0 : ℝ), F x = ∫ x in (y / 20)..(11 * y), F x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun x hx => mem_Ioi.mpr (by linarith [hx.1])) (fun x hx => ?_)
    have hx2 : x ≤ X ∨ 2 * X ≤ x := by
      by_cases hc : x ≤ y / 20
      · left; linarith
      · right
        have : 11 * y < x := by
          by_contra hc'; exact hx.2 ⟨not_le.mp hc, not_lt.mp hc'⟩
        linarith
    simp [hF, wc, DigitSums.H4P.HL.C.cutoffW_eq_zero X (X1 A X) x h1 hx2]
  have hB : ∫ x in (y / 20)..(11 * y), F x = y • ∫ t in (-19 / 20 : ℝ)..10, F (y * t + y) := by
    rw [intervalIntegral.smul_integral_comp_mul_add]
    congr 1 <;> ring
  have hC : ∫ t in (-19 / 20 : ℝ)..10, F (y * t + y) =
      (((Real.sqrt y)⁻¹ : ℝ) : ℂ) * exp (((γ * (Real.log y - 1) : ℝ) : ℂ) * I) *
      ∫ t in (-19 / 20 : ℝ)..10, fR A X y t * ((((1 + t) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) *
        exp (-(((γ * psiSP t : ℝ) : ℂ) * I)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [hF]
    have := integrand_rescale A X ξ γ y t hX h1 hy hst
    push_cast at this ⊢
    exact this
  rw [hMw, hA, hB, hC, Complex.real_smul]
  have hs : (y : ℂ) * (((Real.sqrt y)⁻¹ : ℝ) : ℂ) = ((Real.sqrt y : ℝ) : ℂ) := by
    rw [← ofReal_mul]; congr 1
    have := Real.sq_sqrt hy.le
    have h0 : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    field_simp; nlinarith
  rw [← hs]; ring

/-- **The main term at the stationary point (OURS).** With `y = |γ|/(2π|ξ|)`:
`statMain = c_± · y^{1/2} (2π/|γ|)^{1/2} · e^{iγ(log y − 1)} · w(y)`. -/
theorem statMain_rescale (A X lam ξ γ : ℝ) (hξ : ξ ≠ 0) (hγ : γ ≠ 0) :
    statMain A X lam ξ γ = cpm lam *
      ((Real.sqrt (|γ| / (2 * π * |ξ|)) * Real.sqrt (2 * π / |γ|) : ℝ) : ℂ) *
      exp (((γ * (Real.log (|γ| / (2 * π * |ξ|)) - 1) : ℝ) : ℂ) * I) *
      fR A X (|γ| / (2 * π * |ξ|)) 0 := by
  set y := |γ| / (2 * π * |ξ|) with hydef
  have hξa : 0 < |ξ| := abs_pos.mpr hξ
  have hγa : 0 < |γ| := abs_pos.mpr hγ
  have hy : 0 < y := by positivity
  unfold statMain
  have h1 : |ξ| ^ (-(1 / 2 : ℝ)) = Real.sqrt y * Real.sqrt (2 * π / |γ|) := by
    rw [← Real.sqrt_mul hy.le, Real.rpow_neg hξa.le, ← Real.sqrt_eq_rpow, hydef]
    rw [show |γ| / (2 * π * |ξ|) * (2 * π / |γ|) = (|ξ|)⁻¹ by field_simp, Real.sqrt_inv]
  have h2 : |γ| / (2 * π * Real.exp 1 * |ξ|) = y / Real.exp 1 := by
    rw [hydef]; field_simp
  have h3 : (((|γ| / (2 * π * Real.exp 1 * |ξ|) : ℝ) : ℂ) ^ ((γ : ℂ) * I)) =
      exp (((γ * (Real.log y - 1) : ℝ) : ℂ) * I) := by
    rw [h2, cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by positivity)),
      ← ofReal_log (by positivity), Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp]
    congr 1; push_cast; ring
  have h4 : fR A X y 0 = (wc A X y : ℂ) := by simp [fR]
  rw [h1, h3, h4]

/-! ### G7 from the normalized statement -/

/-- The Fresnel constants agree: `cSP γ = c_±` when `γ λ < 0`. -/
theorem cSP_eq_cpm {γ lam : ℝ} (h : γ * lam < 0) : cSP γ = cpm lam := by
  unfold cSP cpm
  rcases lt_or_gt_of_ne (show lam ≠ 0 by rintro rfl; simp at h) with hl | hl
  · have : 0 < γ := by nlinarith
    simp [this, not_lt.mpr hl.le]
  · have : γ < 0 := by nlinarith
    simp [not_lt.mpr this.le, hl]

set_option maxHeartbeats 1600000 in
/-- **G7 from `NormSP` (OURS).** The substitution `x = y(1+t)` at the stationary point
`y = |γ|/(2π|ξ|) ∈ [X/5, 20X/3]` turns `𝓜_{w,ξ}(1/2 + iγ) − statMain` into
`y^{1/2} e^{iγ(log y − 1)} (J − c_± (2π/|γ|)^{1/2} w(y))`, `J` the normalized integral with
`h = w(y(1+·))` (a symbol at scale `V = 3X₁/(20X)`, supported in `[-17/20, 9]`), `a = γ`;
`NormSP` bounds the bracket by `K V^{-2} |γ|^{-3/2} ≪ L^{2A+20} T^{-3/2}`. -/
theorem g7_of_normSP (hN : NormSP) : G7_StationaryPhase := by
  intro A hA δ hδ
  obtain ⟨K, hK⟩ := hN Cw Cw_nonneg (1 / 1000) (by norm_num)
  set K' := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  refine ⟨400 / 3 * K', ?_⟩
  intro X V q lam hF ξ hξ γ hγl hγ1 hγ2
  obtain ⟨hL1, hV0, hU, hsqT, hlam1, -⟩ := far_facts hA hF
  obtain ⟨hX2, -, hV2, -, -, -, hfar⟩ := hF
  have hX : 0 < X := by linarith
  set L := Real.log X with hLdef
  have hL0 : 0 < L := by linarith
  have h1 : 0 < X1 A X := by unfold X1; positivity
  set N := X / X1 A X with hNdef
  have hNL : N = L ^ (A + 10) := X_div_X1 A X hX hL0
  have hN1 : 1 ≤ N := by rw [hNL]; exact Real.one_le_rpow hL1 (by linarith)
  have hN2 : N ^ 2 = L ^ (2 * A + 20) := by
    rw [hNL, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; push_cast; ring
  have hX1X : X1 A X = X / N := by rw [hNdef]; field_simp
  -- the window
  have hlam0 : 0 < |lam| := by
    have : 0 < 1 / V := by positivity
    linarith
  have hd : |ξ - lam| < |lam| / 4 := by
    obtain ⟨hξ1, hξ2⟩ := hξ
    have h2V : 1 / (2 * V) = (1 / V) / 2 := by field_simp
    have : |ξ - lam| ≤ 1 / (2 * V) := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [h2V] at this; linarith
  have hξlo : 3 / 4 * |lam| ≤ |ξ| := by
    have := abs_sub_abs_le_abs_sub lam ξ
    rw [abs_sub_comm] at this; linarith
  have hξhi : |ξ| ≤ 5 / 4 * |lam| := by
    have := abs_sub_abs_le_abs_sub ξ lam; linarith
  have hξ0 : 0 < |ξ| := by linarith
  have hξne : ξ ≠ 0 := abs_pos.mp hξ0
  have hγne : γ ≠ 0 := by rintro rfl; simp at hγl
  have hγ0 : 0 < |γ| := abs_pos.mpr hγne
  set T := X * |lam| with hTdef
  have hT0 : 0 < T := by positivity
  -- the stationary point
  set y := |γ| / (2 * π * |ξ|) with hydef
  have hy : 0 < y := by positivity
  have hst : 2 * π * ξ * y = -γ := by
    rw [hydef]
    rcases lt_or_gt_of_ne (show lam ≠ 0 from abs_pos.mp hlam0) with hl | hl
    · have hξn : ξ < 0 := by
        have : |ξ - lam| < -lam / 4 := by rwa [abs_of_neg hl] at hd
        have := (abs_lt.mp this).2; linarith
      have hγp : 0 < γ := by nlinarith
      rw [abs_of_neg hξn, abs_of_pos hγp]; field_simp
    · have hξp : 0 < ξ := by
        have : |ξ - lam| < lam / 4 := by rwa [abs_of_pos hl] at hd
        have := (abs_lt.mp this).1; linarith
      have hγn : γ < 0 := by nlinarith
      rw [abs_of_pos hξp, abs_of_neg hγn]; field_simp
  have hylo : X / 5 ≤ y := by
    rw [hydef, le_div_iff₀ (by positivity)]
    have : 2 * π * |ξ| * X ≤ 2 * π * (5 / 4 * |lam|) * X := by gcongr
    nlinarith [Real.pi_pos]
  have hyhi : y ≤ 20 * X / 3 := by
    rw [hydef, div_le_iff₀ (by positivity)]
    have : 2 * π * (3 / 4 * |lam|) * X ≤ 2 * π * |ξ| * X := by gcongr
    nlinarith [Real.pi_pos]
  -- the normalized data
  set Vs := 3 * X1 A X / (20 * X) with hVs
  have hVs0 : 0 < Vs := by positivity
  have hVsN : Vs = 3 / (20 * N) := by rw [hVs, hX1X]; field_simp
  have hVs1 : Vs ≤ 1 := by
    rw [hVsN, div_le_one (by positivity)]; linarith
  have hVsy : Vs ≤ X1 A X / y := by
    rw [hVs, div_le_div_iff₀ (by positivity) hy]
    have : 0 < X1 A X := h1
    nlinarith
  have hsymb : SymB Cw 1 Vs (fR A X y) :=
    (fR_symB A X y hy h1).mono_V Cw_nonneg zero_le_one hVs0 hVsy
  have hsupp : tsupport (fR A X y) ⊆ Icc (-9 / 10) 9 := by
    refine (fR_tsupport A X y hy h1).trans (Icc_subset_Icc ?_ ?_)
    · have : 3 / 20 ≤ X / y := by rw [le_div_iff₀ hy]; linarith
      linarith
    · have : 2 * X / y ≤ 10 := by rw [div_le_iff₀ hy]; linarith
      linarith
  have hγT : π / 2 * T ≤ |γ| := hγ1
  have hsqX : 1 ≤ Real.sqrt X := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hT1 : 1 ≤ T := le_trans hsqX hsqT
  have hTγ : T ≤ |γ| := by nlinarith [Real.pi_gt_three]
  have hγ1' : 1 ≤ |γ| := le_trans hT1 hTγ
  -- `T ≥ 2 N²`
  have hTN : 2 * N ^ 2 ≤ T := by
    have hKe : 2 * A + 20 ≤ expK A := by unfold expK expB; linarith
    have hLK : L ^ (2 * A + 20) ≤ L ^ expK A := Real.rpow_le_rpow_of_exponent_le hL1 hKe
    have hVX : V ≤ Real.sqrt X := by rwa [Real.sqrt_eq_rpow]
    have hXs : Real.sqrt X ≤ X := by
      have := Real.sqrt_le_sqrt (show X ≤ X * X by nlinarith)
      rwa [Real.sqrt_mul_self hX.le] at this
    have : |lam| * V ≤ T := by
      rw [hTdef]
      calc |lam| * V ≤ |lam| * X := by gcongr; linarith
        _ = X * |lam| := by ring
    rw [hN2]; linarith
  have hc0 : 1 / 1000 ≤ Vs ^ 2 * |γ| := by
    rw [hVsN]
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have key := hK Vs γ (fR A X y) hVs0 hVs1 hγ1' hc0 hsymb hsupp
  -- assemble
  have hdiff : Mw A X ξ (1 / 2 + γ * I) - statMain A X lam ξ γ =
      (((Real.sqrt y : ℝ) : ℂ) * exp (((γ * (Real.log y - 1) : ℝ) : ℂ) * I)) *
      ((∫ t in (-19 / 20 : ℝ)..10, fR A X y t * ((((1 + t) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) *
          exp (-(((γ * psiSP t : ℝ) : ℂ) * I)))
        - cSP γ * ((Real.sqrt (2 * π / |γ|) : ℝ) : ℂ) * fR A X y 0) := by
    rw [Mw_rescale A X ξ γ y hX h1 hy (by linarith) (by linarith) hst, statMain_rescale A X lam ξ γ hξne hγne,
      ← hydef, cSP_eq_cpm hγl, ofReal_mul (Real.sqrt y)]
    ring
  have hnE : ‖exp (((γ * (Real.log y - 1) : ℝ) : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I _
  rw [hdiff, norm_mul, norm_mul, hnE, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have key' := key.trans (div_le_div_of_nonneg_right (le_max_left K 0) (by positivity))
  have hsy : Real.sqrt y ≤ 3 * Real.sqrt X := by
    have : Real.sqrt y ≤ Real.sqrt (9 * X) := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at this
  have hsT : Real.sqrt T ≤ Real.sqrt |γ| := Real.sqrt_le_sqrt hTγ
  have hsT0 : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  calc Real.sqrt y * ‖_‖ ≤ Real.sqrt y * (K' / (Vs ^ 2 * |γ| * Real.sqrt |γ|)) :=
        mul_le_mul_of_nonneg_left key' (Real.sqrt_nonneg _)
    _ = Real.sqrt y * (K' * (400 / 9) * N ^ 2 / (|γ| * Real.sqrt |γ|)) := by
        rw [hVsN]; field_simp; ring
    _ ≤ (3 * Real.sqrt X) * (K' * (400 / 9) * N ^ 2 / (T * Real.sqrt T)) := by
        gcongr
    _ = 400 / 3 * K' * Real.sqrt X * Real.log X ^ (2 * A + 20) /
          ((X * |lam|) * Real.sqrt (X * |lam|)) := by
        rw [hN2]; ring

/-! ### Toward `NormSP`: the non-stationary part -/

/-- Constants of `(1+t)^{-1/2}` on `[-9/10, 9]`. -/
noncomputable def Cg : ℕ → ℝ := fun j => Cr j * 10 ^ (j + 1)

theorem Cg_nonneg (j : ℕ) : 0 ≤ Cg j := mul_nonneg (abs_nonneg _) (by positivity)

theorem g_half_bound (j : ℕ) {t : ℝ} (ht : t ∈ Icc (-9 / 10 : ℝ) 9) :
    |iteratedDeriv j (fun t : ℝ => (1 + t) ^ (-1 / 2 : ℝ)) t| ≤ Cg j := by
  have h1t : 1 / 10 ≤ 1 + t := by linarith [ht.1]
  have h0 : 0 < 1 + t := by linarith
  have e1 : iteratedDeriv j (fun t : ℝ => (1 + t) ^ (-1 / 2 : ℝ)) t =
      iteratedDeriv j (fun s : ℝ => s ^ (-1 / 2 : ℝ)) (1 + t) :=
    congrFun (iteratedDeriv_comp_const_add j (fun s : ℝ => s ^ (-1 / 2 : ℝ)) 1) t
  rw [e1, iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos h0 _)]
  unfold Cg Cr
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc (1 + t) ^ ((-1 / 2 : ℝ) - j) ≤ (1 / 10 : ℝ) ^ ((-1 / 2 : ℝ) - j) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h1t (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
    _ = (10 : ℝ) ^ ((1 / 2 : ℝ) + j) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
    _ ≤ (10 : ℝ) ^ (((j + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    _ = 10 ^ (j + 1) := Real.rpow_natCast _ _

theorem hg_symB {Cs : ℕ → ℝ} (hCs : ∀ j, 0 ≤ Cs j) {V : ℝ} (hV : 0 < V) (hV1 : V ≤ 1)
    {h : ℝ → ℂ} (hh : SymB Cs 1 V h) (hs : tsupport h ⊆ Icc (-9 / 10) 9) :
    SymB (fun j => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cs i * Cg (j - i)) (1 * 1) V
      (h * fun t => ((((1 + t) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ)) := by
  have hcd : ∀ t : ℝ, -1 < t → ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => (1 + t) ^ (-1 / 2 : ℝ)) t :=
    fun t ht => (Real.contDiffAt_rpow_const_of_ne (by linarith : (1 + t) ≠ 0)).comp t
      (contDiffAt_const.add contDiffAt_id)
  refine SymB.mul_on hh hs (isOpen_Ioi (a := (-1 : ℝ))) (fun t ht => mem_Ioi.mpr (by linarith [ht.1]))
    (fun t ht => (ofRealCLM.contDiff.contDiffAt.comp t (hcd t (mem_Ioi.mp ht))).contDiffWithinAt)
    (fun j t ht => ?_) hCs Cg_nonneg zero_le_one zero_le_one hV
  refine (norm_iteratedDeriv_ofReal_le j (hcd t (by linarith [ht.1]))).trans
    ((g_half_bound j ht).trans ?_)
  rw [mul_one, le_div_iff₀ (pow_pos hV _)]
  exact mul_le_of_le_one_right (Cg_nonneg j) (pow_le_one₀ hV.le hV1)

/-- `1/θ'` for `θ = −aψ`: `ψ_inv(t) = −1/a − (1/a) t⁻¹`. -/
noncomputable def psiInv (a : ℝ) : ℝ → ℝ := fun t => -(1 / a) + (-(1 / a)) * Inv.inv t

theorem psiInv_iter (a : ℝ) (j : ℕ) (t : ℝ) :
    iteratedDeriv (j + 1) (psiInv a) t =
      -(1 / a) * ((-1) ^ (j + 1) * ((j + 1).factorial : ℝ) * t ^ (-1 - ((j + 1 : ℕ) : ℤ))) := by
  rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply]
  have h1 : deriv (psiInv a) = deriv (fun t => (-(1 / a)) * Inv.inv t) := by
    unfold psiInv; exact deriv_const_add' _
  rw [h1, ← Function.iterate_succ_apply, iter_deriv_const_mul_aux]
  beta_reduce
  rw [iter_deriv_inv]

/-- Constants of `ψ_inv` on `|t| ≥ η`. -/
noncomputable def Cpi (η : ℝ) : ℕ → ℝ := fun j => (j.factorial : ℝ) * (1 + η⁻¹) ^ (j + 1)

theorem psiInv_bound {a η t : ℝ} (ha : a ≠ 0) (hη : 0 < η) (ht : η ≤ |t|) (j : ℕ) :
    |iteratedDeriv j (psiInv a) t| ≤ Cpi η j * (1 / |a|) := by
  have ht0 : 0 < |t| := lt_of_lt_of_le hη ht
  have hinv : |t|⁻¹ ≤ η⁻¹ := inv_anti₀ hη ht
  have hη0 : 0 ≤ η⁻¹ := by positivity
  rcases j with _ | j
  · rw [iteratedDeriv_zero]
    unfold psiInv Cpi
    have : |-(1 / a) + -(1 / a) * t⁻¹| = (1 / |a|) * |1 + t⁻¹| := by
      rw [show -(1 / a) + -(1 / a) * t⁻¹ = -(1 / a) * (1 + t⁻¹) by ring, abs_mul, abs_neg,
        abs_div, abs_one]
    rw [this]
    have h2 : |1 + t⁻¹| ≤ 1 + η⁻¹ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_inv]; linarith
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, pow_one]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  · rw [psiInv_iter]
    have ez : t ^ (-1 - ((j + 1 : ℕ) : ℤ)) = (t ^ (j + 2))⁻¹ := by
      rw [show (-1 - ((j + 1 : ℕ) : ℤ)) = -((j + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
        zpow_natCast]
    rw [ez, abs_mul, abs_neg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast, abs_inv, abs_pow, abs_div, abs_one]
    unfold Cpi
    have h3 : (|t| ^ (j + 2))⁻¹ ≤ (1 + η⁻¹) ^ (j + 1 + 1) := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hf : (0 : ℝ) ≤ ((j + 1).factorial : ℝ) := Nat.cast_nonneg _
    calc 1 / |a| * (((j + 1).factorial : ℝ) * (|t| ^ (j + 2))⁻¹)
        ≤ 1 / |a| * (((j + 1).factorial : ℝ) * (1 + η⁻¹) ^ (j + 1 + 1)) := by gcongr
      _ = _ := by ring

/-- **The non-stationary part of `NormSP` (OURS).** If `h` is a symbol at scale `V ≤ 1`
supported in `[-9/10, 9]` away from the critical point (`|t| ≥ η`), then for every `k`
`|∫_{-19/20}^{10} h(t) (1+t)^{-1/2} e^{-iaψ(t)} dt| ≤ C_k (|a| V)^{-k}`
(`k`-fold integration by parts, `nonstat`). -/
theorem normSP_nonstat {Cs : ℕ → ℝ} (hCs : ∀ j, 0 ≤ Cs j) {η : ℝ} (hη : 0 < η) (k : ℕ) :
    ∃ C : ℝ, ∀ (V a : ℝ) (h : ℝ → ℂ), 0 < V → V ≤ 1 → a ≠ 0 → SymB Cs 1 V h →
      tsupport h ⊆ Icc (-9 / 10) 9 \ Ioo (-η) η →
        ‖∫ t in (-19 / 20 : ℝ)..10, h t * ((((1 + t) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) *
            exp (-(((a * psiSP t : ℝ) : ℂ) * I))‖ ≤ C * (1 / (|a| * V)) ^ k := by
  set C' : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cs i * Cg (j - i)
  have hC' : ∀ j, 0 ≤ C' j := fun j => Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCs i)) (Cg_nonneg _)
  refine ⟨(10 - -19 / 20) * ((nxt (Cpi η))^[k] C' 0), ?_⟩
  intro V a h hV hV1 ha hh hs
  have hs' : tsupport h ⊆ Icc (-9 / 10) 9 := hs.trans sdiff_subset
  have hf := hg_symB hCs hV hV1 hh hs'
  set f : ℝ → ℂ := h * fun t => ((((1 + t) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) with hfdef
  have hfK : tsupport f ⊆ Icc (-9 / 10) 9 \ Ioo (-η) η :=
    (tsupport_mul_subset_left).trans hs
  set θ : ℝ → ℝ := fun t => -(a * psiSP t) with hθdef
  set θ' : ℝ → ℝ := fun t => -(a * (1 - 1 / (1 + t))) with hθ'def
  have hab : (-19 / 20 : ℝ) ≤ 10 := by norm_num
  have hθ : ∀ x ∈ uIcc (-19 / 20 : ℝ) 10, HasDerivAt θ (θ' x) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have h1 := ((hasDerivAt_id x).const_add 1).log hx1
    have h2 := ((hasDerivAt_id x).sub h1).const_mul a
    have h3 := h2.neg
    simp only [id] at h3
    convert h3 using 1
    funext y; simp only [hθdef, psiSP, Pi.neg_apply, Pi.sub_apply, id]
  have hθc : ContinuousOn θ' (uIcc (-19 / 20 : ℝ) 10) := by
    rw [uIcc_of_le hab]
    refine ContinuousOn.neg (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun x hx => (by linarith [hx.1] : (0 : ℝ) < 1 + x).ne')))
  set S : Set ℝ := {t | t ≠ 0} with hSdef
  have hSo : IsOpen S := isOpen_ne
  have hKS : Icc (-9 / 10 : ℝ) 9 \ Ioo (-η) η ⊆ S := by
    intro t ht h0
    exact ht.2 ⟨by rw [h0]; linarith, by rw [h0]; exact hη⟩
  have habs : ∀ t ∈ Icc (-9 / 10 : ℝ) 9 \ Ioo (-η) η, η ≤ |t| := by
    intro t ht
    by_contra hc
    exact ht.2 (abs_lt.mp (not_le.mp hc))
  have hpsiC : ContDiffOn ℝ (⊤ : ℕ∞) (psiInv a) S := by
    unfold psiInv
    exact contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_inv ℝ))
  have hψb : ∀ j, ∀ x ∈ Icc (-9 / 10 : ℝ) 9 \ Ioo (-η) η,
      ‖iteratedDeriv j (fun y => (psiInv a y : ℂ)) x‖ ≤ Cpi η j * (1 / |a|) / V ^ j := by
    intro j x hx
    refine (norm_iteratedDeriv_ofReal_le j (hpsiC.contDiffAt (hSo.mem_nhds (hKS hx)))).trans
      ((psiInv_bound ha hη (habs x hx) j).trans ?_)
    rw [le_div_iff₀ (pow_pos hV _)]
    exact mul_le_of_le_one_right (by unfold Cpi; positivity) (pow_le_one₀ hV.le hV1)
  have hψθ : ∀ x ∈ Icc (-9 / 10 : ℝ) 9 \ Ioo (-η) η,
      (fun y => (psiInv a y : ℂ)) x * ((θ' x : ℝ) : ℂ) = 1 := by
    intro x hx
    have hx0 : x ≠ 0 := hKS hx
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1.1]
    simp only
    rw [← ofReal_mul, ofReal_eq_one]
    simp only [psiInv, hθ'def]
    field_simp
    ring
  have key := nonstat hab hθ hθc (K := Icc (-9 / 10 : ℝ) 9 \ Ioo (-η) η)
    (fun h => by linarith [h.1.1]) (fun h => by linarith [h.1.2]) hSo hKS
    (ofRealCLM.contDiff.comp_contDiffOn hpsiC) hψb hψθ (fun j => by unfold Cpi; positivity)
    (by positivity) hV k C' 1 f (by simpa using hf) hfK hC' zero_le_one
  have hint : ∫ t in (-19 / 20 : ℝ)..10, h t * ((((1 + t) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) *
      exp (-(((a * psiSP t : ℝ) : ℂ) * I)) = ∫ x in (-19 / 20 : ℝ)..10, f x * exp (θ x * I) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [hfdef, hθdef, Pi.mul_apply]
    push_cast; ring_nf
  rw [hint]
  refine key.trans (le_of_eq ?_)
  rw [div_div, one_div]; ring


/-! ### Consequences: G7 discharged modulo `NormSP` -/

/-- Case 1 of `lem:grh-L2` from GRH, the local zero count, G5 and `NormSP`
(G6, G7-reduction, G8, G9 proved). -/
theorem case1_of_grh_G5_normSP (hGRH : Inputs.DirichletGRH) (hR : Inputs.RvM_LocalCount)
    (h5 : G5_ExplicitFormula) (hN : NormSP) : C3.Case1 :=
  case1_of_grh_G57 hGRH hR h5 (g7_of_normSP hN)

end H4P.HL.D.Case1

namespace H4P.HL.D

/-- **G0 modulo G5, `NormSP` and `LiftMeanSquare`.** -/
theorem grhL2_of_nodes_G5_normSP (hR : Case1.Inputs.RvM_LocalCount)
    (h5 : Inputs.DirichletGRH → Case1.G5_ExplicitFormula) (hN : Case1.NormSP)
    (hL : Inputs.DirichletGRH → Case2.LiftMeanSquare) :
    H4P.HL.C2.Stmt.GrhL2 :=
  grhL2_of_nodes_G57 hR h5 (fun _ => Case1.g7_of_normSP hN) hL

end H4P.HL.D

#print axioms H4P.HL.D.Case1.Mw_rescale
#print axioms H4P.HL.D.Case1.statMain_rescale
#print axioms H4P.HL.D.Case1.g7_of_normSP
#print axioms H4P.HL.D.Case1.normSP_nonstat
#print axioms H4P.HL.D.Case1.case1_of_grh_G5_normSP
#print axioms H4P.HL.D.grhL2_of_nodes_G5_normSP
