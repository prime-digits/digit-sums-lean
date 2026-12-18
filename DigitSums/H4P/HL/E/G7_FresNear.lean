import DigitSums.H4P.HL.E.G7_FresFar

/-!
# Node G7.3b/c (Duet E seat): the near part, and `FresnelSF`

* `thetaC = χ(s) e^{-s²/2}` (`χ = 1` on `[-1/2, 1/2]`, supported in `[-1, 1]`): the comparison
  function, whose Fresnel integral is evaluated in `G7_FresBase.lean` (`FresBase`, node G7.3d).
* `fres_near` (OURS, from `FresBase`): for `γ` a symbol at scale 1 supported in `[-1/2, 1/2]`,
  `fresJ A γ = e(∓1/8)(2π/|A|)^{1/2} γ(0) + O(|A|^{-3/2})`. Proof: `γ = γ(0)θ + s·G`
  (`G = dsl`), `G' = G'(0)θ + s·H`, two integrations by parts (`fresC_ibp`):
  `fresJ γ = γ(0) fresJ θ + (iA)⁻¹ G'(0) fresJ θ + (iA)⁻² fresJ H'`.
* `fresnelSF_of_base` (OURS): `FresBase → FresnelSF`, by the split `γ = χ₄γ + (1-χ₄)γ`
  (`χ₄ = 1` on `[-1/4, 1/4]`, supported in `[-1/2, 1/2]`) into `fres_near` and `fres_far`.
-/

open MeasureTheory Set Complex Filter
open scoped Real Topology

namespace H4P.HL.E.G7

open H4P.HL.D.Case1 H4P.SpecHL

/-! ### Small helpers -/

theorem contDiff_qE (b : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (qE b) := by
  unfold qE
  first
  | fun_prop
  | exact Complex.contDiff_exp.comp ((contDiff_const.mul (ofRealCLM.contDiff.comp
      ((contDiff_id.pow 2).div_const 2))).neg)

theorem tsupport_subset_Icc' {f : ℝ → ℂ} {a b : ℝ} (h : ∀ x, x ∉ Icc a b → f x = 0) :
    tsupport f ⊆ Icc a b :=
  closure_minimal (fun x hx => by_contra fun hn => hx (h x hn)) isClosed_Icc

theorem zero_of_tsupport' {f : ℝ → ℂ} {a b : ℝ} (h : tsupport f ⊆ Icc a b) {x : ℝ}
    (hx : x ∉ Icc a b) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hx (h h')

theorem SymB.const_mul' {B : ℕ → ℝ} {θ : ℝ → ℂ} (hθ : SymB B 1 1 θ) {c : ℂ} {M : ℝ}
    (hc : ‖c‖ ≤ M) (hB : ∀ j, 0 ≤ B j) : SymB (fun j => M * B j) 1 1 (fun s => c * θ s) := by
  refine ⟨contDiff_const.mul hθ.1, fun j x => ?_⟩
  rw [iteratedDeriv_const_mul c (hθ.1.contDiffAt.of_le (by exact_mod_cast le_top)), norm_mul]
  have h := hθ.2 j x
  simp only [one_pow, div_one, mul_one] at h ⊢
  exact mul_le_mul hc h (norm_nonneg _) ((norm_nonneg _).trans hc)

theorem norm_e' (t : ℝ) : ‖e t‖ = 1 := by
  simp only [e]
  rw [show (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_cSP (a : ℝ) : ‖cSP a‖ = 1 := by
  unfold cSP
  split_ifs <;> exact norm_e' _

theorem norm_IA_inv (A : ℝ) : ‖((A : ℂ) * I)⁻¹‖ = |A|⁻¹ := by
  rw [norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem re_IA (A : ℝ) : 0 ≤ ((A : ℂ) * I).re := by simp

theorem IA_ne {A : ℝ} (hA : A ≠ 0) : (A : ℂ) * I ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr hA) I_ne_zero

theorem inv_mul_inv_le {c0 a : ℝ} (hc0 : 0 < c0) (ha : c0 ≤ a) :
    a⁻¹ * a⁻¹ ≤ (Real.sqrt c0)⁻¹ * (a * Real.sqrt a)⁻¹ := by
  have ha0 : 0 < a := lt_of_lt_of_le hc0 ha
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hss : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
  have e : a⁻¹ * a⁻¹ = (Real.sqrt a)⁻¹ * (a * Real.sqrt a)⁻¹ := by
    calc a⁻¹ * a⁻¹ = (Real.sqrt a * Real.sqrt a)⁻¹ * (Real.sqrt a * Real.sqrt a)⁻¹ := by
          rw [hss]
      _ = (Real.sqrt a)⁻¹ * ((Real.sqrt a * Real.sqrt a) * Real.sqrt a)⁻¹ := by ring
      _ = (Real.sqrt a)⁻¹ * (a * Real.sqrt a)⁻¹ := by rw [hss]
  rw [e]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (Real.sqrt_pos.mpr hc0) (Real.sqrt_le_sqrt ha)) (by positivity)

/-! ### The comparison function -/

/-- `θ(s) = χ(s) e^{-s²/2}`, `χ = cbump (1/2)`. -/
noncomputable def thetaC : ℝ → ℂ := fun s => cbump (1 / 2) one_half_pos s * qE 1 s

theorem thetaC_contDiff : ContDiff ℝ (⊤ : ℕ∞) thetaC :=
  (cbump_contDiff _ _).mul (contDiff_qE 1)

theorem thetaC_compact : HasCompactSupport thetaC :=
  (cbump_hasCompactSupport (1 / 2) one_half_pos).mul_right (f' := qE 1)

theorem thetaC_tsupport : tsupport thetaC ⊆ Icc (-1) 1 := by
  have h := cbump_tsupport (1 / 2) one_half_pos
  norm_num at h
  exact (tsupport_mul_subset_left (f := cbump (1 / 2) one_half_pos) (g := qE 1)).trans h

theorem thetaC_zero : thetaC 0 = 1 := by
  have h1 : cbump (1 / 2) one_half_pos 0 = 1 :=
    cbump_eq_one (1 / 2) one_half_pos (by norm_num)
  show cbump (1 / 2) one_half_pos 0 * qE 1 0 = 1
  rw [h1, one_mul]
  simp [qE]

/-- **Node G7.3d: the base Fresnel evaluation.** Proved in `G7_FresBase.lean` (`fresBase`). -/
def FresBase : Prop :=
  ∀ c0 : ℝ, 0 < c0 → ∃ K : ℝ, ∀ A : ℝ, c0 ≤ |A| →
    ‖fresJ A thetaC - cSP A * ((Real.sqrt (2 * π / |A|) : ℝ) : ℂ)‖ ≤ K / (|A| * Real.sqrt |A|)

/-! ### One step of the near expansion -/

/-- `γ - γ(0)θ = s·G` with `G` a symbol supported in `[-1, 1]`; hence
`fresJ A γ = γ(0) fresJ A θ + (iA)⁻¹ fresJ A G'`. -/
theorem near_step {Bθ : ℕ → ℝ} (hBθ0 : ∀ j, 0 ≤ Bθ j) (hθ : SymB Bθ 1 1 thetaC)
    {C : ℕ → ℝ} (hC : ∀ j, 0 ≤ C j) {A : ℝ} (hA : A ≠ 0) {γ : ℝ → ℂ} (hγ : SymB C 1 1 γ)
    (hγs : tsupport γ ⊆ Icc (-1) 1) :
    ∃ G : ℝ → ℂ, SymB (fun j => C (j + 1) + C 0 * Bθ (j + 1)) 1 1 G ∧
      tsupport G ⊆ Icc (-1) 1 ∧
      fresJ A γ = γ 0 * fresJ A thetaC + ((A : ℂ) * I)⁻¹ * fresJ A (deriv G) := by
  have hγ0 : ‖γ 0‖ ≤ C 0 := by simpa using hγ.2 0 0
  set F : ℝ → ℂ := γ - fun s => γ 0 * thetaC s with hFdef
  have hF : SymB (fun j => C j + C 0 * Bθ j) 1 1 F := SymB.sub' hγ (SymB.const_mul' hθ hγ0 hBθ0)
  have hF0 : F 0 = 0 := by
    show γ 0 - γ 0 * thetaC 0 = 0
    rw [thetaC_zero, mul_one, sub_self]
  have hFs : tsupport F ⊆ Icc (-1) 1 := by
    refine tsupport_subset_Icc' fun x hx => ?_
    show γ x - γ 0 * thetaC x = 0
    rw [zero_of_tsupport' hγs hx, zero_of_tsupport' thetaC_tsupport hx]
    ring
  obtain ⟨hG, hFG⟩ := dslope_symB hF hF0
  have hGs : tsupport (dsl F 0) ⊆ Icc (-1) 1 := tsupport_dsl hFG zero_le_one hFs
  have hGc : HasCompactSupport (dsl F 0) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hGs
  refine ⟨dsl F 0, hG, hGs, ?_⟩
  have hγc : HasCompactSupport γ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hγs
  have d1 : fresJ A F = fresJ A γ - γ 0 * fresJ A thetaC := by
    unfold fresJ
    rw [← fresC_const_mul]
    exact fresC_sub _ hγ.1.continuous hγc (continuous_const.mul thetaC_contDiff.continuous)
      (HasCompactSupport.mul_left (f := fun _ => γ 0) thetaC_compact)
  have e1 : fresJ A F = ((A : ℂ) * I)⁻¹ * fresJ A (deriv (dsl F 0)) := by
    unfold fresJ
    have h := fresC_ibp (IA_ne hA) (hG.1.of_le (by exact_mod_cast le_top)) hGc
    rw [show (fun s : ℝ => (s : ℂ) * dsl F 0 s) = F from funext fun s => (hFG s).symm] at h
    exact h
  linear_combination e1 - d1

/-- **The near part (OURS, from `FresBase`).** -/
theorem fres_near (hB : FresBase) {Cs : ℕ → ℝ} (hCs : ∀ j, 0 ≤ Cs j) {c0 : ℝ} (hc0 : 0 < c0) :
    ∃ K : ℝ, ∀ (A : ℝ) (γ : ℝ → ℂ), c0 ≤ |A| → SymB Cs 1 1 γ →
      tsupport γ ⊆ Icc (-1 / 2) (1 / 2) →
      ‖fresJ A γ - cSP A * ((Real.sqrt (2 * π / |A|) : ℝ) : ℂ) * γ 0‖ ≤
        K / (|A| * Real.sqrt |A|) := by
  obtain ⟨Kb₀, hKb₀⟩ := hB c0 hc0
  have hKb0 : 0 ≤ max Kb₀ 0 := le_max_right _ _
  have hKb : ∀ A : ℝ, c0 ≤ |A| →
      ‖fresJ A thetaC - cSP A * ((Real.sqrt (2 * π / |A|) : ℝ) : ℂ)‖ ≤
        max Kb₀ 0 / (|A| * Real.sqrt |A|) := fun A hA =>
    (hKb₀ A hA).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨Bθ, hBθ0, hθ⟩ := symB_of_compact thetaC_contDiff thetaC_compact
  -- constants after the first and the second step
  set C1 : ℕ → ℝ := fun j => Cs (j + 1) + Cs 0 * Bθ (j + 1) with hC1
  have hC10 : ∀ j, 0 ≤ C1 j := fun j => add_nonneg (hCs _) (mul_nonneg (hCs 0) (hBθ0 _))
  set D1 : ℕ → ℝ := fun j => C1 (j + 1) with hD1
  have hD10 : ∀ j, 0 ≤ D1 j := fun j => hC10 _
  set C2 : ℕ → ℝ := fun j => D1 (j + 1) + D1 0 * Bθ (j + 1) with hC2
  have hC20 : ∀ j, 0 ≤ C2 j := fun j => add_nonneg (hD10 _) (mul_nonneg (hD10 0) (hBθ0 _))
  set Kb := max Kb₀ 0 with hKbdef
  refine ⟨Cs 0 * Kb + D1 0 * Real.sqrt (2 * π) + D1 0 * Kb * c0⁻¹ +
    C2 1 * 4 * (Real.sqrt c0)⁻¹, fun A γ hA hγ hγs => ?_⟩
  have hApos : 0 < |A| := lt_of_lt_of_le hc0 hA
  have hA0 : A ≠ 0 := abs_pos.mp hApos
  have hsA : 0 < Real.sqrt |A| := Real.sqrt_pos.mpr hApos
  have hγs' : tsupport γ ⊆ Icc (-1) 1 :=
    hγs.trans (Icc_subset_Icc (by norm_num) (by norm_num))
  have hγ0 : ‖γ 0‖ ≤ Cs 0 := by simpa using hγ.2 0 0
  -- first step
  obtain ⟨G, hG, hGs, e1⟩ := near_step hBθ0 hθ hCs hA0 hγ hγs'
  have hG' : SymB D1 1 1 (deriv G) := by
    have h := hG.deriv
    rw [div_one] at h
    exact h
  have hG's : tsupport (deriv G) ⊆ Icc (-1) 1 := tsupport_deriv_subset.trans hGs
  -- second step
  obtain ⟨H, hH, hHs, e2⟩ := near_step hBθ0 hθ hD10 hA0 hG' hG's
  have hG'0 : ‖deriv G 0‖ ≤ D1 0 := by simpa using hG'.2 0 0
  have hH'b : ∀ x, ‖deriv H x‖ ≤ C2 1 := by
    intro x
    have h := hH.2 1 x
    simp only [iteratedDeriv_one, one_pow, div_one, mul_one] at h
    exact h
  have hfH : ‖fresJ A (deriv H)‖ ≤ C2 1 * 4 := by
    have h := norm_fresC_le (re_IA A) zero_le_one hH'b (tsupport_deriv_subset.trans hHs)
    unfold fresJ
    norm_num at h ⊢
    linarith
  -- assembling
  set z : ℂ := ((A : ℂ) * I)⁻¹ with hz
  set fθ := fresJ A thetaC with hfθ
  set w : ℂ := cSP A * ((Real.sqrt (2 * π / |A|) : ℝ) : ℂ) with hw
  have key : fresJ A γ - w * γ 0 =
      γ 0 * (fθ - w) + z * (deriv G 0 * fθ) + z * (z * fresJ A (deriv H)) := by
    rw [e1, e2]
    ring
  have hsq : Real.sqrt (2 * π / |A|) = Real.sqrt (2 * π) / Real.sqrt |A| :=
    Real.sqrt_div (by positivity) _
  have hwn : ‖w‖ = Real.sqrt (2 * π) / Real.sqrt |A| := by
    rw [hw, norm_mul, norm_cSP, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), hsq]
  have hfθb : ‖fθ‖ ≤ Real.sqrt (2 * π) / Real.sqrt |A| + Kb / (|A| * Real.sqrt |A|) := by
    calc ‖fθ‖ = ‖(fθ - w) + w‖ := by rw [sub_add_cancel]
      _ ≤ ‖fθ - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ Kb / (|A| * Real.sqrt |A|) + Real.sqrt (2 * π) / Real.sqrt |A| := by
          rw [hwn]; exact add_le_add (hKb A hA) le_rfl
      _ = _ := add_comm _ _
  have hzn : ‖z‖ = |A|⁻¹ := norm_IA_inv A
  have t1 : ‖γ 0‖ * ‖fθ - w‖ ≤ Cs 0 * (Kb / (|A| * Real.sqrt |A|)) :=
    mul_le_mul hγ0 (hKb A hA) (norm_nonneg _) (hCs 0)
  have t2 : ‖deriv G 0‖ * ‖fθ‖ ≤
      D1 0 * (Real.sqrt (2 * π) / Real.sqrt |A| + Kb / (|A| * Real.sqrt |A|)) :=
    mul_le_mul hG'0 hfθb (norm_nonneg _) (hD10 0)
  have hAi : 0 ≤ |A|⁻¹ := inv_nonneg.mpr (abs_nonneg A)
  have bound : ‖fresJ A γ - w * γ 0‖ ≤
      Cs 0 * (Kb / (|A| * Real.sqrt |A|)) +
        |A|⁻¹ * (D1 0 * (Real.sqrt (2 * π) / Real.sqrt |A| + Kb / (|A| * Real.sqrt |A|))) +
        |A|⁻¹ * (|A|⁻¹ * (C2 1 * 4)) := by
    rw [key]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul]; exact t1
    · rw [norm_mul, norm_mul, hzn]; exact mul_le_mul_of_nonneg_left t2 hAi
    · rw [norm_mul, norm_mul, hzn]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfH hAi) hAi
  -- the arithmetic
  have hss : Real.sqrt |A| * Real.sqrt |A| = |A| := Real.mul_self_sqrt (abs_nonneg A)
  have p1 : |A|⁻¹ * (Real.sqrt (2 * π) / Real.sqrt |A|) =
      Real.sqrt (2 * π) * (|A| * Real.sqrt |A|)⁻¹ := by
    rw [mul_inv]; ring
  have p2 : |A|⁻¹ * (|A| * Real.sqrt |A|)⁻¹ ≤ c0⁻¹ * (|A| * Real.sqrt |A|)⁻¹ :=
    mul_le_mul_of_nonneg_right (inv_anti₀ hc0 hA) (by positivity)
  have p3 : |A|⁻¹ * |A|⁻¹ ≤ (Real.sqrt c0)⁻¹ * (|A| * Real.sqrt |A|)⁻¹ := inv_mul_inv_le hc0 hA
  have q2 := mul_le_mul_of_nonneg_left p2 (mul_nonneg (hD10 0) hKb0)
  have q3 := mul_le_mul_of_nonneg_left p3 (mul_nonneg (hC20 1) (by norm_num : (0 : ℝ) ≤ 4))
  show ‖fresJ A γ - w * γ 0‖ ≤ _
  refine bound.trans ?_
  have hsum : Cs 0 * (Kb / (|A| * Real.sqrt |A|)) +
        |A|⁻¹ * (D1 0 * (Real.sqrt (2 * π) / Real.sqrt |A| + Kb / (|A| * Real.sqrt |A|))) +
        |A|⁻¹ * (|A|⁻¹ * (C2 1 * 4)) =
      (Cs 0 * Kb * (|A| * Real.sqrt |A|)⁻¹ +
          D1 0 * (|A|⁻¹ * (Real.sqrt (2 * π) / Real.sqrt |A|))) +
        D1 0 * Kb * (|A|⁻¹ * (|A| * Real.sqrt |A|)⁻¹) + C2 1 * 4 * (|A|⁻¹ * |A|⁻¹) := by
    ring
  rw [hsum, p1]
  calc _ ≤ (Cs 0 * Kb * (|A| * Real.sqrt |A|)⁻¹ +
          D1 0 * (Real.sqrt (2 * π) * (|A| * Real.sqrt |A|)⁻¹)) +
        D1 0 * Kb * (c0⁻¹ * (|A| * Real.sqrt |A|)⁻¹) +
          C2 1 * 4 * ((Real.sqrt c0)⁻¹ * (|A| * Real.sqrt |A|)⁻¹) :=
        add_le_add (add_le_add le_rfl q2) q3
    _ = _ := by ring

/-! ### `FresnelSF` from the near and the far parts -/

/-- **`FresnelSF` (OURS, from `FresBase`).** -/
theorem fresnelSF_of_base (hB : FresBase) : FresnelSF := by
  intro Cs hCs c0 hc0
  set χ : ℝ → ℂ := cbump (1 / 4) (by norm_num) with hχ
  obtain ⟨Bχ, hBχ0, hχB⟩ := symB_of_compact (cbump_contDiff (1 / 4) (by norm_num))
    (cbump_hasCompactSupport (1 / 4) (by norm_num))
  -- constants of `χ γ` and of `(1 - χ) γ`
  set Cn : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Bχ i * Cs (j - i)
    with hCn
  have hCn0 : ∀ j, 0 ≤ Cn j := leib_nonneg hBχ0 hCs
  set Cf : ℕ → ℝ := fun j => Cs j + Cn j with hCf
  have hCf0 : ∀ j, 0 ≤ Cf j := fun j => add_nonneg (hCs j) (hCn0 j)
  obtain ⟨Kn, hKn⟩ := fres_near hB hCn0 hc0
  obtain ⟨Kf, hKf0, hKf⟩ := fres_far hCf0
  refine ⟨Kn + Kf * (Real.sqrt c0)⁻¹, fun A γ hA hγ hγc => ?_⟩
  have hApos : 0 < |A| := lt_of_lt_of_le hc0 hA
  have hA0 : A ≠ 0 := abs_pos.mp hApos
  have hsA : 0 < Real.sqrt |A| := Real.sqrt_pos.mpr hApos
  -- the near piece
  have hN : SymB Cn 1 1 (χ * γ) := SymB.mul' hχB hγ hBχ0 hCs one_pos
  have hNs : tsupport (χ * γ) ⊆ Icc (-1 / 2) (1 / 2) :=
    (tsupport_mul_subset_left (f := χ) (g := γ)).trans
      ((cbump_tsupport (1 / 4) (by norm_num)).trans
        (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hN0 : (χ * γ) 0 = γ 0 := by
    show χ 0 * γ 0 = γ 0
    rw [hχ, cbump_eq_one (1 / 4) (by norm_num) (by norm_num), one_mul]
  have near := hKn A (χ * γ) hA hN hNs
  rw [hN0] at near
  -- the far piece
  have hγ' : SymB Cs 1 1 γ := hγ
  have hFar : SymB Cf 1 1 (γ - χ * γ) := SymB.sub' hγ' hN
  have hFarc : HasCompactSupport (γ - χ * γ) := by
    refine IsCompact.of_isClosed_subset hγc (isClosed_tsupport _) ?_
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport γ)
    by_contra hn
    apply hx
    show γ x - χ x * γ x = 0
    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero, sub_zero]
  have hFarz : ∀ s, |s| < 1 / 4 → (γ - χ * γ) s = 0 := by
    intro s hs
    show γ s - χ s * γ s = 0
    rw [hχ, cbump_eq_one (1 / 4) (by norm_num) hs.le, one_mul, sub_self]
  have far := hKf ((A : ℂ) * I) (γ - χ * γ) (IA_ne hA0) (re_IA A) hFar hFarc hFarz
  have hnA : ‖(A : ℂ) * I‖ = |A| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hnA] at far
  -- splitting the integral
  have hsplit : fresJ A γ = fresJ A (χ * γ) + fresJ A (γ - χ * γ) := by
    have h := fresC_sub ((A : ℂ) * I) hγ.1.continuous hγc hN.1.continuous
      (hγc.mul_left (f := χ))
    unfold fresJ
    have e : fresC ((A : ℂ) * I) (γ - χ * γ) =
        fresC ((A : ℂ) * I) γ - fresC ((A : ℂ) * I) (χ * γ) := h
    rw [e]
    ring
  rw [hsplit]
  have hfar' : Kf / |A| ^ 2 ≤ Kf * (Real.sqrt c0)⁻¹ / (|A| * Real.sqrt |A|) :=
    calc Kf / |A| ^ 2 = Kf * (|A|⁻¹ * |A|⁻¹) := by ring
      _ ≤ Kf * ((Real.sqrt c0)⁻¹ * (|A| * Real.sqrt |A|)⁻¹) :=
          mul_le_mul_of_nonneg_left (inv_mul_inv_le hc0 hA) hKf0
      _ = Kf * (Real.sqrt c0)⁻¹ / (|A| * Real.sqrt |A|) := by ring
  calc ‖fresJ A (χ * γ) + fresJ A (γ - χ * γ) -
        cSP A * ((Real.sqrt (2 * π / |A|) : ℝ) : ℂ) * γ 0‖
      = ‖(fresJ A (χ * γ) - cSP A * ((Real.sqrt (2 * π / |A|) : ℝ) : ℂ) * γ 0) +
          fresJ A (γ - χ * γ)‖ := by congr 1; ring
    _ ≤ ‖fresJ A (χ * γ) - cSP A * ((Real.sqrt (2 * π / |A|) : ℝ) : ℂ) * γ 0‖ +
          ‖fresJ A (γ - χ * γ)‖ := norm_add_le _ _
    _ ≤ Kn / (|A| * Real.sqrt |A|) + Kf * (Real.sqrt c0)⁻¹ / (|A| * Real.sqrt |A|) :=
        add_le_add near (far.trans hfar')
    _ = (Kn + Kf * (Real.sqrt c0)⁻¹) / (|A| * Real.sqrt |A|) := by rw [add_div]

end H4P.HL.E.G7
