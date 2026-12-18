import DigitSums.H4P.HL.D.G8_StatCount

/-!
# Node G6 (Case 1 of `lem:grh-L2`, v7.1 l.222–226): non-stationary integration by parts

This file proves the analytic core of G6 (OURS, no inputs). The node itself is assembled in
`D/G6_Assembly.lean` (`Case1.g6_nonStationary`, from `Inputs.RvM_LocalCount` only).

* Part A, `nonstat`: the abstract `k`-fold integration-by-parts bound
  `|∫_a^b f e^{iθ}| ≤ (b − a) C^{(k)}_0 U (W/V)^k` for `f` smooth with `f^{(j)} ≤ C_j U V^{-j}`,
  `tsupport f ⊆ K ∌ a, b`, and `ψ = 1/θ'` on `K` with `ψ^{(j)} ≤ Cψ_j W V^{-j}` on `K`
  (`ψ` smooth only on an open `S ⊇ K`); the constants `C^{(k)} = nxt^k C` depend on `k`, `C`, `Cψ`
  only (`SymB.mul_on` = Leibniz, `SymB.deriv`, `ibp_once`).
* Part B, `pole_bound`: `|𝓜_{w,ξ}(1)| ≤ C_k X (2π|ξ| X₁)^{-k}` (l.222, with `k = 4`).
* Part C, `zero_bound`: for `ρ = 1/2 + iγ` with `|2πξx + γ| ≥ N/4` on `[X, 2X]`, `|γ| ≤ N`,
  `|2πξ| ≤ 4πN/X`: `|𝓜_{w,ξ}(ρ)| ≤ C_k X^{1/2} (X/(N X₁))^k` (l.226, `N = |γ| + T`).

The far-regime geometry and the summation over zeros `ρ ∉ 𝒵` are in `D/G6_Assembly.lean`.
-/

open MeasureTheory Set Complex Filter Topology
open H4P.SpecHL
open scoped Real

namespace H4P.HL.D.Case1

open H4P.HL.C3

/-! ### Part A: the abstract non-stationary phase lemma -/

/-- Uniform symbol bounds with an explicit constant sequence: `f` is smooth and
`‖f^{(j)}(x)‖ ≤ C_j U V^{-j}` for all `j`, `x`. -/
def SymB (C : ℕ → ℝ) (U V : ℝ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ j x, ‖iteratedDeriv j f x‖ ≤ C j * U / V ^ j

/-- Derivative: `f ∈ S(U, V) ⟹ f' ∈ S(U/V, V)`. -/
theorem SymB.deriv {C : ℕ → ℝ} {U V : ℝ} {f : ℝ → ℂ} (h : SymB C U V f) :
    SymB (fun j => C (j + 1)) (U / V) V (deriv f) := by
  refine ⟨?_, fun j x => ?_⟩
  · have := ContDiff.iterate_deriv 1 h.1
    simpa using this
  · have := h.2 (j + 1) x
    rw [iteratedDeriv_succ'] at this
    refine this.trans (le_of_eq ?_)
    rw [pow_succ]; ring_nf


/-- Product with a function `ψ` smooth on an open set `S ⊇ K ⊇ tsupport f`, with bounds on `K`
only: `f ∈ S(U, V)`, `ψ^{(j)} ≪ W V^{-j}` on `K` ⟹ `f ψ ∈ S(U W, V)` (Leibniz). -/
theorem SymB.mul_on {Cf Cψ : ℕ → ℝ} {U W V : ℝ} {f ψ : ℝ → ℂ} {K S : Set ℝ}
    (hf : SymB Cf U V f) (hsupp : tsupport f ⊆ K) (hS : IsOpen S) (hKS : K ⊆ S)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ S)
    (hψb : ∀ j, ∀ x ∈ K, ‖iteratedDeriv j ψ x‖ ≤ Cψ j * W / V ^ j)
    (hCf : ∀ j, 0 ≤ Cf j) (hCψ : ∀ j, 0 ≤ Cψ j) (hU : 0 ≤ U) (hW : 0 ≤ W) (hV : 0 < V) :
    SymB (fun j => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cf i * Cψ (j - i))
      (U * W) V (f * ψ) := by
  have hzero : ∀ x, x ∉ tsupport f → (f * ψ) =ᶠ[𝓝 x] 0 := by
    intro x hx
    have h0 := (notMem_tsupport_iff_eventuallyEq).mp hx
    filter_upwards [h0] with y hy
    simp [hy]
  refine ⟨?_, fun j x => ?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ S
    · exact hf.1.contDiffAt.mul (hψ.contDiffAt (hS.mem_nhds hx))
    · have hx' : x ∉ tsupport f := fun h => hx (hKS (hsupp h))
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (hzero x hx')
  · have hnn : 0 ≤ (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cf i * Cψ (j - i)) *
        (U * W) / V ^ j := by
      apply div_nonneg _ (pow_nonneg hV.le _)
      exact mul_nonneg (Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCf i)) (hCψ _)) (mul_nonneg hU hW)
    by_cases hx : x ∈ tsupport f
    · have hxK := hsupp hx
      have hxS := hKS hxK
      rw [iteratedDeriv_mul (n := j) (hf.1.contDiffAt.of_le (by exact_mod_cast le_top))
        ((hψ.contDiffAt (hS.mem_nhds hxS)).of_le (by exact_mod_cast le_top))]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_le_sum fun i hi => ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have h1 := hf.2 i x
      have h2 := hψb (j - i) x hxK
      have e : V ^ j = V ^ i * V ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij]
      have hVi : 0 < V ^ i := pow_pos hV _
      have hVj : 0 < V ^ (j - i) := pow_pos hV _
      calc (j.choose i : ℝ) * ‖iteratedDeriv i f x‖ * ‖iteratedDeriv (j - i) ψ x‖
          ≤ (j.choose i : ℝ) * (Cf i * U / V ^ i) * (Cψ (j - i) * W / V ^ (j - i)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
            exact mul_nonneg (Nat.cast_nonneg _) (le_trans (norm_nonneg _) h1)
        _ = (j.choose i : ℝ) * Cf i * Cψ (j - i) * (U * W) / V ^ j := by
            rw [e]; field_simp
    · rw [(hzero x hx).iteratedDeriv_eq j]
      show ‖iteratedDeriv j (fun _ : ℝ => (0 : ℂ)) x‖ ≤ _
      rw [iteratedDeriv_const]
      split_ifs <;> simpa using hnn

/-- One integration by parts: `∫_a^b f e^{iθ} = i ∫_a^b (f ψ)' e^{iθ}` when `ψ θ' = 1` on
`K ⊇ tsupport f` and `a, b ∉ K`. -/
theorem ibp_once {a b : ℝ} (hab : a ≤ b) {θ θ' : ℝ → ℝ}
    (hθ : ∀ x ∈ uIcc a b, HasDerivAt θ (θ' x) x) (hθc : ContinuousOn θ' (uIcc a b))
    {f ψ : ℝ → ℂ} {K : Set ℝ} (hfK : tsupport f ⊆ K) (ha : a ∉ K) (hb : b ∉ K)
    (hψθ : ∀ x ∈ K, ψ x * θ' x = 1) (hu : ContDiff ℝ 1 (f * ψ)) :
    ∫ x in a..b, f x * exp (θ x * I) = I * ∫ x in a..b, deriv (f * ψ) x * exp (θ x * I) := by
  have hf0 : ∀ x, x ∉ K → f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hfK h))
  set u := f * ψ with hudef
  set v : ℝ → ℂ := fun x => exp (θ x * I) with hvdef
  set v' : ℝ → ℂ := fun x => (θ' x : ℂ) * I * exp (θ x * I) with hv'def
  have hv : ∀ x ∈ uIcc a b, HasDerivAt v (v' x) x := by
    intro x hx
    have h1 := ((hθ x hx).ofReal_comp.mul_const I).cexp
    simp only [hv'def]
    convert h1 using 1; ring
  have hθcont : ContinuousOn θ (uIcc a b) := fun x hx => (hθ x hx).continuousAt.continuousWithinAt
  have hv'c : ContinuousOn v' (uIcc a b) := by
    simp only [hv'def]
    refine ((continuous_ofReal.comp_continuousOn hθc).mul continuousOn_const).mul ?_
    exact (continuous_exp.comp_continuousOn
      ((continuous_ofReal.comp_continuousOn hθcont).mul continuousOn_const))
  have huD : ∀ x ∈ uIcc a b, HasDerivAt u (deriv u x) x := fun x _ =>
    ((hu.differentiable one_ne_zero) x).hasDerivAt
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul huD hv
    ((hu.continuous_deriv le_rfl).intervalIntegrable a b) (hv'c.intervalIntegrable)
  have hua : u a = 0 := by simp [hudef, hf0 a ha]
  have hub : u b = 0 := by simp [hudef, hf0 b hb]
  rw [hua, hub, zero_mul, zero_mul, sub_zero, zero_sub] at hparts
  have hpt : (fun x => f x * exp (θ x * I)) = fun x => (-I) * (u x * v' x) := by
    funext x
    by_cases hx : x ∈ K
    · have := hψθ x hx
      simp only [hudef, hv'def, Pi.mul_apply]
      have e : f x * ψ x * ((θ' x : ℂ) * I * exp (θ x * I)) =
          f x * (ψ x * θ' x) * I * exp (θ x * I) := by ring
      rw [e, this]
      ring_nf; rw [I_sq]; ring
    · simp [hudef, hf0 x hx]
  rw [hpt, intervalIntegral.integral_const_mul, hparts]
  simp only [hvdef]
  ring

/-- The constant sequence after one integration-by-parts step. -/
noncomputable def nxt (Cψ : ℕ → ℝ) (C : ℕ → ℝ) : ℕ → ℝ := fun j =>
  ∑ i ∈ Finset.range (j + 1 + 1), ((j + 1).choose i : ℝ) * C i * Cψ (j + 1 - i)

theorem nxt_nonneg {Cψ C : ℕ → ℝ} (hCψ : ∀ j, 0 ≤ Cψ j) (hC : ∀ j, 0 ≤ C j) (j : ℕ) :
    0 ≤ nxt Cψ C j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i)) (hCψ _)

theorem iter_nxt_nonneg {Cψ : ℕ → ℝ} (hCψ : ∀ j, 0 ≤ Cψ j) (k : ℕ) :
    ∀ C : ℕ → ℝ, (∀ j, 0 ≤ C j) → ∀ j, 0 ≤ (nxt Cψ)^[k] C j := by
  induction k with
  | zero => intro C hC j; exact hC j
  | succ k ih =>
    intro C hC j
    rw [Function.iterate_succ_apply]
    exact ih _ (nxt_nonneg hCψ hC) j

/-- **Non-stationary phase, `k`-fold integration by parts (OURS).** Let `θ` be a real phase on
`[a, b]` with derivative `θ'`, `K` a set with `a, b ∉ K`, `ψ` smooth on an open `S ⊇ K` with
`ψ θ' = 1` on `K` and `ψ^{(j)} ≤ Cψ_j W V^{-j}` on `K`. If `f` is smooth with
`f^{(j)} ≤ C_j U V^{-j}` and `tsupport f ⊆ K`, then
`|∫_a^b f e^{iθ}| ≤ (b − a) C^{(k)}_0 U (W/V)^k`, with `C^{(k)} = nxt^k C` depending only on
`C`, `Cψ`, `k`. -/
theorem nonstat {a b : ℝ} (hab : a ≤ b) {θ θ' : ℝ → ℝ}
    (hθ : ∀ x ∈ uIcc a b, HasDerivAt θ (θ' x) x) (hθc : ContinuousOn θ' (uIcc a b))
    {K S : Set ℝ} (ha : a ∉ K) (hb : b ∉ K) (hS : IsOpen S) (hKS : K ⊆ S)
    {ψ : ℝ → ℂ} {Cψ : ℕ → ℝ} {W V : ℝ} (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ S)
    (hψb : ∀ j, ∀ x ∈ K, ‖iteratedDeriv j ψ x‖ ≤ Cψ j * W / V ^ j)
    (hψθ : ∀ x ∈ K, ψ x * θ' x = 1) (hCψ : ∀ j, 0 ≤ Cψ j) (hW : 0 ≤ W) (hV : 0 < V) (k : ℕ) :
    ∀ (C : ℕ → ℝ) (U : ℝ) (f : ℝ → ℂ), SymB C U V f → tsupport f ⊆ K → (∀ j, 0 ≤ C j) →
      0 ≤ U → ‖∫ x in a..b, f x * exp (θ x * I)‖ ≤ (b - a) * ((nxt Cψ)^[k] C 0) * U * (W / V) ^ k := by
  induction k with
  | zero =>
    intro C U f hf _ _ _
    have hb' : ∀ x ∈ Set.uIoc a b, ‖f x * exp (θ x * I)‖ ≤ C 0 * U := by
      intro x _
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
      have := hf.2 0 x
      simpa using this
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb'
    rw [abs_of_nonneg (by linarith)] at this
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
    linarith
  | succ k ih =>
    intro C U f hf hfK hC hU
    have hprod := hf.mul_on hfK hS hKS hψ hψb hC hCψ hU hW hV
    have hD := hprod.deriv
    rw [ibp_once hab hθ hθc hfK ha hb hψθ (hprod.1.of_le (by exact_mod_cast le_top)), norm_mul,
      norm_I, one_mul]
    have hsupp : tsupport (deriv (f * ψ)) ⊆ K :=
      (tsupport_deriv_subset (𝕜 := ℝ)).trans ((tsupport_mul_subset_left).trans hfK)
    have := ih (nxt Cψ C) (U * W / V) (deriv (f * ψ)) hD hsupp (nxt_nonneg hCψ hC)
      (by positivity)
    rw [Function.iterate_succ_apply]
    calc _ ≤ (b - a) * ((nxt Cψ)^[k] (nxt Cψ C) 0) * (U * W / V) * (W / V) ^ k := this
      _ = _ := by rw [pow_succ]; ring


/-! ### Part B: the cutoff, `x^{-1/2}`, the pole term -/

theorem norm_iteratedDeriv_ofReal_le {g : ℝ → ℝ} {x : ℝ} (j : ℕ)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) :
    ‖iteratedDeriv j (fun y => (g y : ℂ)) x‖ ≤ |iteratedDeriv j g x| := by
  have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) ofRealCLM hg
    (n := j) (by exact_mod_cast le_top)
  rw [ofRealCLM_norm, one_mul] at h
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← Real.norm_eq_abs,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact h

/-- The derivative constants of the cutoff (`cutoffW_deriv_bound`). -/
noncomputable def Cw : ℕ → ℝ := fun j =>
  Classical.choose (DigitSums.H4P.HL.C.cutoffW_deriv_bound j)

theorem Cw_nonneg (j : ℕ) : 0 ≤ Cw j :=
  (Classical.choose_spec (DigitSums.H4P.HL.C.cutoffW_deriv_bound j)).1

theorem wc_symB (A X : ℝ) (h1 : 0 < X1 A X) : SymB Cw 1 (X1 A X) (fun x => (wc A X x : ℂ)) := by
  refine ⟨ofRealCLM.contDiff.comp (DigitSums.H4P.HL.C.cutoffW_contDiff X (X1 A X)), fun j x => ?_⟩
  refine (norm_iteratedDeriv_ofReal_le j
    (DigitSums.H4P.HL.C.cutoffW_contDiff X (X1 A X)).contDiffAt).trans ?_
  have := (Classical.choose_spec (DigitSums.H4P.HL.C.cutoffW_deriv_bound j)).2 X (X1 A X) h1 x
  refine this.trans (le_of_eq ?_)
  simp only [Cw, wc, inv_pow]; ring

theorem wc_tsupport (A X : ℝ) (h1 : 0 < X1 A X) :
    tsupport (fun x => (wc A X x : ℂ)) ⊆ Icc X (2 * X) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra h
  apply hx
  have : x ≤ X ∨ 2 * X ≤ x := by
    rcases not_and_or.mp h with h | h <;> [left; right] <;> linarith [not_le.mp h]
  simp [wc, DigitSums.H4P.HL.C.cutoffW_eq_zero X (X1 A X) x h1 this]

/-- `∫_0^∞ F = ∫_{X/2}^{3X} F` when `F` vanishes off `[X, 2X]`. -/
theorem integral_Ioi_eq (F : ℝ → ℂ) {X : ℝ} (hX : 0 < X)
    (hF : ∀ x, x ∉ Icc X (2 * X) → F x = 0) :
    ∫ x in Ioi (0 : ℝ), F x = ∫ x in (X / 2)..(3 * X), F x := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun x hx => mem_Ioi.mpr (by linarith [hx.1])) (fun x hx => hF x ?_)
  rintro ⟨h1, h2⟩
  exact hx.2 ⟨by linarith, by linarith⟩

/-- The constants of a constant `ψ`. -/
noncomputable def Cconst : ℕ → ℝ := fun j => if j = 0 then 1 else 0

/-- **The pole term (l.222): `k`-fold integration by parts** gives
`|𝓜_{w,ξ}(1)| ≤ C_k X (2π|ξ| X₁)^{-k}`. -/
theorem pole_bound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A X ξ : ℝ, 0 < X → 0 < X1 A X → ξ ≠ 0 →
    ‖Mw A X ξ 1‖ ≤ C * X * (1 / (2 * π * |ξ| * X1 A X)) ^ k := by
  have hCc : ∀ j, 0 ≤ Cconst j := fun j => by unfold Cconst; split_ifs <;> norm_num
  refine ⟨5 / 2 * ((nxt Cconst)^[k] Cw 0),
    mul_nonneg (by norm_num) (iter_nxt_nonneg hCc k Cw Cw_nonneg 0), ?_⟩
  intro A X ξ hX h1 hξ
  have hc : (2 * π * ξ) ≠ 0 := by positivity
  have hcabs : 0 < 2 * π * |ξ| := by positivity
  have hint : Mw A X ξ 1 = ∫ x in Ioi (0 : ℝ),
      (wc A X x : ℂ) * exp (((2 * π * ξ * x : ℝ) : ℂ) * I) := by
    unfold Mw
    congr 1; funext x
    rw [sub_self, cpow_zero, mul_one]
    unfold e; congr 2; push_cast; ring
  rw [hint, integral_Ioi_eq _ hX (fun x hx => by
    have : (fun y => (wc A X y : ℂ)) x = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun y => (wc A X y : ℂ)) (fun h => hx (wc_tsupport A X h1 h))
    simp only at this
    rw [this, zero_mul])]
  have hψb : ∀ j, ∀ x ∈ Icc X (2 * X),
      ‖iteratedDeriv j (fun _ : ℝ => ((1 / (2 * π * ξ) : ℝ) : ℂ)) x‖ ≤
        Cconst j * (1 / (2 * π * |ξ|)) / (X1 A X) ^ j := by
    intro j x _
    rw [iteratedDeriv_const]
    unfold Cconst
    split_ifs with hj
    · subst hj
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
      simp
    · simp
  have key := nonstat (a := X / 2) (b := 3 * X) (by linarith)
    (θ := fun x => 2 * π * ξ * x) (θ' := fun _ => 2 * π * ξ)
    (fun x _ => by simpa using (hasDerivAt_id x).const_mul (2 * π * ξ)) continuousOn_const
    (K := Icc X (2 * X)) (S := univ) (fun h => by linarith [h.1]) (fun h => by linarith [h.2])
    isOpen_univ (subset_univ _) (ψ := fun _ => ((1 / (2 * π * ξ) : ℝ) : ℂ)) contDiffOn_const
    hψb (fun x _ => by
      have : (ξ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hξ
      push_cast; field_simp) hCc (by positivity) h1 k Cw 1 _
    (wc_symB A X h1) (wc_tsupport A X h1) Cw_nonneg zero_le_one
  refine key.trans (le_of_eq ?_)
  field_simp
  ring


/-! ### Part C: one zero off the stationary set -/

/-- The constants of `x^{-1/2}`. -/
noncomputable def Cr : ℕ → ℝ := fun j => |(descPochhammer ℝ j).eval (-1 / 2 : ℝ)|

theorem rpow_deriv_bound {X x : ℝ} (hX : 0 < X) (hx : x ∈ Icc X (2 * X)) (j : ℕ) :
    |iteratedDeriv j (fun y : ℝ => y ^ (-1 / 2 : ℝ)) x| ≤ Cr j * X ^ (-1 / 2 : ℝ) / X ^ j := by
  have hx0 : 0 < x := lt_of_lt_of_le hX hx.1
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hx0 _), Real.rpow_sub hx0, Real.rpow_natCast]
  unfold Cr
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact div_le_div₀ (Real.rpow_nonneg hX.le _) (Real.rpow_le_rpow_of_nonpos hX hx.1 (by norm_num))
    (pow_pos hX _) (pow_le_pow_left₀ hX.le hx.1 _)

/-- `f₀ = w x^{-1/2}` as a symbol: `f₀^{(j)} ≪ X^{-1/2} X₁^{-j}`. -/
noncomputable def PwPow : ℕ → ℝ := fun j =>
  ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cw i * Cr (j - i)

theorem PwPow_nonneg (j : ℕ) : 0 ≤ PwPow j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Cw_nonneg i))
    (abs_nonneg _)

theorem f0_symB (A X : ℝ) (hX : 0 < X) (h1 : 0 < X1 A X) (h1X : X1 A X ≤ X) :
    SymB PwPow (1 * X ^ (-1 / 2 : ℝ)) (X1 A X)
      ((fun x => (wc A X x : ℂ)) * (fun x => ((x ^ (-1 / 2 : ℝ) : ℝ) : ℂ))) := by
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ => x ^ (-1 / 2 : ℝ)) (Ioi 0) :=
    fun x hx => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt
  refine SymB.mul_on (wc_symB A X h1) (wc_tsupport A X h1) isOpen_Ioi
    (fun x hx => mem_Ioi.mpr (lt_of_lt_of_le hX hx.1))
    (ofRealCLM.contDiff.comp_contDiffOn hc) (fun j x hx => ?_) Cw_nonneg (fun j => abs_nonneg _)
    zero_le_one (Real.rpow_nonneg hX.le _) h1
  have hx0 : 0 < x := lt_of_lt_of_le hX hx.1
  refine (norm_iteratedDeriv_ofReal_le j (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx0))).trans
    ((rpow_deriv_bound hX hx j).trans ?_)
  have hCr : 0 ≤ Cr j := abs_nonneg _
  exact div_le_div_of_nonneg_left (mul_nonneg hCr (Real.rpow_nonneg hX.le _)) (pow_pos h1 _)
    (pow_le_pow_left₀ h1.le h1X _)

/-- `ψ = 1/θ'` for `θ(x) = c x + γ log x`, written as `1/c − (γ/c)(c x + γ)^{-1}`. -/
noncomputable def psiF (c γ : ℝ) : ℝ → ℝ := fun x => 1 / c + (-(γ / c)) * (c * x + γ)⁻¹

theorem iter_deriv_const_mul_aux (b : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    deriv^[n] (fun x => b * g x) = fun x => b * deriv^[n] g x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, deriv_const_mul_field',
      Function.iterate_succ_apply']

theorem psiF_iter (c γ : ℝ) (j : ℕ) (x : ℝ) :
    iteratedDeriv (j + 1) (psiF c γ) x =
      -(γ / c) * ((-1) ^ (j + 1) * ((j + 1).factorial : ℝ) * c ^ (j + 1) *
        (c * x + γ) ^ (-1 - ((j + 1 : ℕ) : ℤ))) := by
  rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply]
  have h1 : deriv (psiF c γ) = deriv (fun x => (-(γ / c)) * (c * x + γ)⁻¹) := by
    unfold psiF; exact deriv_const_add' _
  rw [h1, ← Function.iterate_succ_apply, iter_deriv_const_mul_aux, iter_deriv_inv_linear]

/-- The constants of `ψ`. -/
noncomputable def Cpsi : ℕ → ℝ
  | 0 => 16
  | j + 1 => ((j + 1).factorial : ℝ) * (4 * π) ^ j * 4 ^ (j + 2)

theorem Cpsi_nonneg (j : ℕ) : 0 ≤ Cpsi j := by
  cases j <;> simp only [Cpsi] <;> positivity

theorem psiF_bound {c γ X N x : ℝ} (hX : 0 < X) (hN : 0 < N) (hc : c ≠ 0) (hγ : |γ| ≤ N)
    (hcN : |c| ≤ 4 * π * N / X) (hx : x ∈ Icc X (2 * X)) (hD : N / 4 ≤ |c * x + γ|) (j : ℕ) :
    |iteratedDeriv j (psiF c γ) x| ≤ Cpsi j * (X / N) / X ^ j := by
  have hx0 : 0 < x := lt_of_lt_of_le hX hx.1
  have hD0 : 0 < |c * x + γ| := lt_of_lt_of_le (by positivity) hD
  have hne : c * x + γ ≠ 0 := abs_pos.mp hD0
  rcases j with _ | j
  · rw [iteratedDeriv_zero]
    have e : psiF c γ x = x / (c * x + γ) := by unfold psiF; field_simp; ring
    rw [e, abs_div, abs_of_pos hx0, div_le_iff₀ hD0]
    simp only [Cpsi, pow_zero, div_one]
    have : 16 * (X / N) * (N / 4) = 4 * X := by field_simp; ring
    nlinarith [hx.2, mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 16 * (X / N))]
  · rw [psiF_iter]
    have ez : (c * x + γ) ^ (-1 - ((j + 1 : ℕ) : ℤ)) = ((c * x + γ) ^ (j + 2))⁻¹ := by
      rw [show (-1 - ((j + 1 : ℕ) : ℤ)) = -((j + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
        zpow_natCast]
    rw [ez]
    have eabs : |-(γ / c) * ((-1) ^ (j + 1) * ((j + 1).factorial : ℝ) * c ^ (j + 1) *
        ((c * x + γ) ^ (j + 2))⁻¹)| =
        ((j + 1).factorial : ℝ) * (|γ| * |c| ^ j / |c * x + γ| ^ (j + 2)) := by
      rw [abs_mul, abs_neg, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_pow, abs_inv, abs_pow, Nat.abs_cast]
      have hc0 : 0 < |c| := abs_pos.mpr hc
      field_simp
      ring
    rw [eabs]
    simp only [Cpsi]
    have h1 : |c| ^ j ≤ (4 * π * N / X) ^ j := pow_le_pow_left₀ (abs_nonneg _) hcN _
    have h2 : (N / 4) ^ (j + 2) ≤ |c * x + γ| ^ (j + 2) := pow_le_pow_left₀ (by positivity) hD _
    have key : |γ| * |c| ^ j / |c * x + γ| ^ (j + 2) ≤
        (4 * π) ^ j * (4 ^ (j + 2) * (X / N) / X ^ (j + 1)) := by
      calc |γ| * |c| ^ j / |c * x + γ| ^ (j + 2) ≤ N * (4 * π * N / X) ^ j / (N / 4) ^ (j + 2) := by
            apply div_le_div₀ (by positivity) (mul_le_mul hγ h1 (by positivity) hN.le)
              (by positivity) h2
        _ = (4 * π) ^ j * (4 ^ (j + 2) * (X / N) / X ^ (j + 1)) := by
            rw [div_pow, div_pow, mul_pow, pow_succ X j, show j + 2 = j + 1 + 1 by ring,
              pow_succ N (j + 1), pow_succ N j]
            field_simp
    calc ((j + 1).factorial : ℝ) * (|γ| * |c| ^ j / |c * x + γ| ^ (j + 2))
        ≤ ((j + 1).factorial : ℝ) * ((4 * π) ^ j * (4 ^ (j + 2) * (X / N) / X ^ (j + 1))) :=
          mul_le_mul_of_nonneg_left key (Nat.cast_nonneg _)
      _ = _ := by ring


/-- `x^{s-1}` at `s = 1/2 + iγ`, `x > 0`. -/
theorem cpow_half_line {x : ℝ} (hx : 0 < x) (γ : ℝ) :
    (x : ℂ) ^ ((1 / 2 + γ * I : ℂ) - 1) =
      ((x ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * exp (((γ * Real.log x : ℝ) : ℂ) * I) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le, Real.rpow_def_of_pos hx,
    ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **One zero off the stationary set (l.226): `k`-fold integration by parts.** If
`|c x + γ| ≥ N/4` on `[X, 2X]` (`c = 2πξ`), `|γ| ≤ N` and `|c| ≤ 4πN/X`, then
`|𝓜_{w,ξ}(1/2 + iγ)| ≤ C_k X^{1/2} (X/(N X₁))^k`. -/
theorem zero_bound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A X ξ γ N : ℝ, 0 < X → 0 < X1 A X →
    X1 A X ≤ X → ξ ≠ 0 → 0 < N → |γ| ≤ N → |2 * π * ξ| ≤ 4 * π * N / X →
    (∀ x ∈ Icc X (2 * X), N / 4 ≤ |2 * π * ξ * x + γ|) →
    ‖Mw A X ξ (1 / 2 + γ * I)‖ ≤ C * X * X ^ (-1 / 2 : ℝ) * (X / (N * X1 A X)) ^ k := by
  refine ⟨5 / 2 * ((nxt Cpsi)^[k] PwPow 0),
    mul_nonneg (by norm_num) (iter_nxt_nonneg Cpsi_nonneg k PwPow PwPow_nonneg 0), ?_⟩
  intro A X ξ γ N hX h1 h1X hξ hN hγ hc hD
  set c := 2 * π * ξ with hcdef
  have hc0 : c ≠ 0 := by rw [hcdef]; positivity
  set f0 : ℝ → ℂ := (fun x => (wc A X x : ℂ)) * (fun x => ((x ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) with hf0
  set θ : ℝ → ℝ := fun x => c * x + γ * Real.log x with hθdef
  have hint : Mw A X ξ (1 / 2 + γ * I) = ∫ x in Ioi (0 : ℝ), f0 x * exp ((θ x : ℂ) * I) := by
    unfold Mw
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := hx
    simp only [hf0, hθdef, Pi.mul_apply]
    rw [cpow_half_line hx0]
    unfold e
    have : ((c * x + γ * Real.log x : ℝ) : ℂ) * I =
        2 * π * I * (ξ * x : ℝ) + ((γ * Real.log x : ℝ) : ℂ) * I := by
      rw [hcdef]; push_cast; ring
    rw [this, Complex.exp_add]; ring
  have hsupp0 : tsupport f0 ⊆ Icc X (2 * X) :=
    (tsupport_mul_subset_left).trans (wc_tsupport A X h1)
  rw [hint, integral_Ioi_eq _ hX (fun x hx => by
    have : f0 x = 0 := image_eq_zero_of_notMem_tsupport (f := f0) (fun h => hx (hsupp0 h))
    rw [this, zero_mul])]
  have hab : X / 2 ≤ 3 * X := by linarith
  have hθ : ∀ x ∈ uIcc (X / 2) (3 * X), HasDerivAt θ (c + γ * x⁻¹) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have := ((hasDerivAt_id x).const_mul c).fun_add ((Real.hasDerivAt_log hx0).const_mul γ)
    simp only [id, mul_one] at this
    exact this
  have hθc : ContinuousOn (fun x => c + γ * x⁻¹) (uIcc (X / 2) (3 * X)) := by
    rw [uIcc_of_le hab]
    exact continuousOn_const.add (continuousOn_const.mul (continuousOn_inv₀.mono
      (fun x hx => by simp only [mem_compl_iff, mem_singleton_iff]; linarith [hx.1])))
  set S : Set ℝ := {x | c * x + γ ≠ 0} with hSdef
  have hSo : IsOpen S := isOpen_ne_fun (by fun_prop) continuous_const
  have hKS : Icc X (2 * X) ⊆ S := fun x hx => by
    have := hD x hx
    have : 0 < |c * x + γ| := lt_of_lt_of_le (by positivity) this
    exact abs_pos.mp this
  have hpsiC : ContDiffOn ℝ (⊤ : ℕ∞) (psiF c γ) S := by
    unfold psiF
    exact contDiffOn_const.add (contDiffOn_const.mul
      ((contDiff_const.mul contDiff_id |>.add contDiff_const).contDiffOn.inv (fun x hx => hx)))
  have hψb : ∀ j, ∀ x ∈ Icc X (2 * X),
      ‖iteratedDeriv j (fun y => (psiF c γ y : ℂ)) x‖ ≤ Cpsi j * (X / N) / (X1 A X) ^ j := by
    intro j x hx
    refine (norm_iteratedDeriv_ofReal_le j (hpsiC.contDiffAt (hSo.mem_nhds (hKS hx)))).trans
      ((psiF_bound hX hN hc0 hγ hc hx (hD x hx) j).trans ?_)
    exact div_le_div_of_nonneg_left (mul_nonneg (Cpsi_nonneg j) (by positivity)) (pow_pos h1 _)
      (pow_le_pow_left₀ h1.le h1X _)
  have hψθ : ∀ x ∈ Icc X (2 * X), (fun y => (psiF c γ y : ℂ)) x * ((c + γ * x⁻¹ : ℝ) : ℂ) = 1 := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hne : c * x + γ ≠ 0 := hKS hx
    simp only
    rw [← ofReal_mul, ofReal_eq_one]
    unfold psiF
    field_simp
    ring
  have key := nonstat hab hθ hθc (K := Icc X (2 * X)) (fun h => by linarith [h.1])
    (fun h => by linarith [h.2]) hSo hKS
    ((ofRealCLM.contDiff.comp_contDiffOn hpsiC)) hψb hψθ Cpsi_nonneg (by positivity) h1 k PwPow _ f0
    (f0_symB A X hX h1 h1X) hsupp0 PwPow_nonneg (by positivity)
  refine key.trans (le_of_eq ?_)
  field_simp
  ring

end H4P.HL.D.Case1

#print axioms H4P.HL.D.Case1.nonstat
#print axioms H4P.HL.D.Case1.pole_bound
#print axioms H4P.HL.D.Case1.zero_bound
