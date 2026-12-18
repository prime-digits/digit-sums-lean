import DigitSums.H4P.SpecHL

/-!
# Node T7b (Duet C): decay of the Fejér-type kernel `K_{N'}`

Blueprint node **T7b** (paper v3, line 349; `BLUEPRINT.md` §1c), inside the proof of
`lem:parseval-collapse`: for a smooth bump `ψ ∈ C_c^∞(ℝ)` supported on `[-2, 2]`,
`K_{N'}(ξ) = |(N')^{-1} ∑_{m∈ℤ} ψ(m/N') e(mξ)|² ≪_{ψ,J} (1 + N'‖ξ‖)^{-J}` for every `J ≥ 1`.

Formalized here (`‖ξ‖ = SpecHL.distZ ξ`, `e = SpecHL.e`):
* `abs_fwdDiff_iter_le`: `|Δ_h^J f(x)| ≤ h^J sup|f^{(J)}|` for smooth `f`, `h ≥ 0`;
* `kerSum`: the sum `∑_{m} ψ(m/N') e(mξ)`, taken over the window `|m| ≤ R`; `kerSum_window`
  shows that any window `R ≥ 2N'` gives the same value (so it is the sum over `ℤ`);
* `sum_by_parts_iter`: `(e(-ξ) - 1)^J ∑_m a(m) e(mξ) = ∑_m (Δ^J a)(m) e(mξ)` for `a`
  vanishing near the ends of the window;
* `norm_e_sub_one_ge`: `|e(x) - 1| ≥ 4‖x‖`;
* `kernel_decay`: **T7b**. For `ψ` smooth with `ψ = 0` off `[-2, 2]` and every `J : ℕ` there is
  `C` with `K_{N'}(ξ) ≤ C (1 + N'‖ξ‖)^{-J}` for all real `N' ≥ 1` and all `ξ`.
  (`ψ ≥ 0`, `∫ψ = 1` are not needed.)
-/

open Finset

namespace DigitSums.H4P.HL.C

open H4P.SpecHL

/-! ### Iterated forward differences of smooth functions -/

lemma hasDerivAt_fwdDiff_iter (h : ℝ) (f : ℝ → ℝ) (hf : Differentiable ℝ f) (J : ℕ) (x : ℝ) :
    HasDerivAt ((fwdDiff h)^[J] f) ((fwdDiff h)^[J] (deriv f) x) x := by
  have e1 : (fwdDiff h)^[J] f = fun y => ∑ k ∈ range (J + 1),
      (((-1 : ℤ) ^ (J - k) * (J.choose k : ℤ) : ℤ) : ℝ) * f (y + k • h) := by
    funext y; rw [fwdDiff_iter_eq_sum_shift]; simp only [zsmul_eq_mul]
  rw [e1, fwdDiff_iter_eq_sum_shift]
  simp only [zsmul_eq_mul]
  apply HasDerivAt.fun_sum
  intro k _
  have := ((hf (x + k • h)).hasDerivAt).comp_add_const x (k • h)
  exact this.const_mul _

/-- `|Δ_h^J f(x)| ≤ h^J B` when `f` is smooth, `h ≥ 0` and `|f^{(J)}| ≤ B`. -/
theorem abs_fwdDiff_iter_le (J : ℕ) : ∀ (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → ∀ (B : ℝ),
    (∀ x, |deriv^[J] f x| ≤ B) → ∀ (h : ℝ), 0 ≤ h → ∀ x, |(fwdDiff h)^[J] f x| ≤ h ^ J * B := by
  induction J with
  | zero => intro f _ B hB h _ x; simpa using hB x
  | succ J ih =>
    intro f hf B hB h hh x
    have hdf : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
      simpa using hf.iterate_deriv 1
    have hB' : ∀ x, |deriv^[J] (deriv f) x| ≤ B := by
      intro x; have := hB x; rwa [Function.iterate_succ_apply] at this
    have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
    rw [Function.iterate_succ_apply', fwdDiff]
    have key := Convex.norm_image_sub_le_of_norm_deriv_le (f := (fwdDiff h)^[J] f)
      (s := Set.univ) (x := x) (y := x + h) (C := h ^ J * B)
      (fun y _ => (hasDerivAt_fwdDiff_iter h f hdiff J y).differentiableAt)
      (fun y _ => by
        rw [(hasDerivAt_fwdDiff_iter h f hdiff J y).deriv, Real.norm_eq_abs]
        exact ih (deriv f) hdf B hB' h hh y)
      convex_univ (Set.mem_univ _) (Set.mem_univ _)
    simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] at key
    calc |(fwdDiff h)^[J] f (x + h) - (fwdDiff h)^[J] f x| ≤ h ^ J * B * h := key
      _ = h ^ (J + 1) * B := by ring

/-! ### `|e(x) - 1| ≥ 4‖x‖` -/

lemma e_sub_round (x : ℝ) : e x = e (x - round x) := by
  simp only [e]
  have : (2 * Real.pi * Complex.I * ((x : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I * (((x - round x : ℝ)) : ℂ) +
        ((round x : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem norm_e_sub_one_ge (x : ℝ) : 4 * distZ x ≤ ‖e x - 1‖ := by
  set y := x - round x with hy
  have hy2 : |y| ≤ 1 / 2 := abs_sub_round x
  have h1 : ‖e x - 1‖ = ‖2 * Real.sin (2 * Real.pi * y / 2)‖ := by
    rw [e_sub_round, ← Complex.norm_exp_I_mul_ofReal_sub_one]
    simp only [e, hy]; congr 2; push_cast; ring
  rw [h1, distZ, ← hy, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  have h2 : 2 * Real.pi * y / 2 = Real.pi * y := by ring
  rw [h2]
  -- Jordan: `|sin(π y)| ≥ 2|y|` for `|y| ≤ 1/2`
  have hpi := Real.pi_pos
  have hJ : 2 * |y| ≤ |Real.sin (Real.pi * y)| := by
    rcases le_total 0 y with h | h
    · have := Real.mul_le_sin (x := Real.pi * y) (by positivity)
        (by rw [abs_of_nonneg h] at hy2; nlinarith)
      rw [abs_of_nonneg h, abs_of_nonneg (le_trans (by positivity) this)]
      calc 2 * y = 2 / Real.pi * (Real.pi * y) := by field_simp
        _ ≤ _ := this
    · have hz := Real.mul_le_sin (x := Real.pi * (-y)) (by nlinarith)
        (by rw [abs_of_nonpos h] at hy2; nlinarith)
      have h3 : 2 * (-y) ≤ Real.sin (Real.pi * (-y)) := by
        calc 2 * (-y) = 2 / Real.pi * (Real.pi * (-y)) := by field_simp
          _ ≤ _ := hz
      rw [show Real.pi * -y = -(Real.pi * y) by ring, Real.sin_neg] at h3
      rw [abs_of_nonpos h, abs_of_nonpos (by linarith : Real.sin (Real.pi * y) ≤ 0)]
      linarith
  linarith

/-! ### Summation by parts on a window -/

/-- One step: `(e(-ξ) - 1) ∑_{|m|≤R} a(m) e(mξ) = ∑_{|m|≤R} (a(m+1) - a(m)) e(mξ)` when
`a(-R) = 0 = a(R+1)`. -/
lemma sum_by_parts_one (a : ℤ → ℂ) (R : ℕ) (ξ : ℝ) (h1 : a (-R) = 0) (h2 : a (R + 1) = 0) :
    (e (-ξ) - 1) * ∑ m ∈ Icc (-(R : ℤ)) R, a m * e (m * ξ) =
      ∑ m ∈ Icc (-(R : ℤ)) R, (a (m + 1) - a m) * e (m * ξ) := by
  have hshift : ∑ m ∈ Icc (-(R : ℤ)) R, a (m + 1) * e (m * ξ) =
      e (-ξ) * ∑ m ∈ Icc (-(R : ℤ)) R, a m * e (m * ξ) := by
    -- both sides equal `∑_{m ∈ [-R, R+1]} a(m) e((m-1)ξ)`
    have hL : ∑ m ∈ Icc (-(R : ℤ)) R, a (m + 1) * e (m * ξ) =
        ∑ m ∈ Icc (-(R : ℤ) + 1) (R + 1), a m * e ((m - 1 : ℤ) * ξ) := by
      apply sum_nbij' (fun m => m + 1) (fun m => m - 1)
      · intro m hm; simp only [mem_Icc] at hm ⊢; omega
      · intro m hm; simp only [mem_Icc] at hm ⊢; omega
      · intro m _; simp
      · intro m _; simp
      · intro m _; simp
    have hR : e (-ξ) * ∑ m ∈ Icc (-(R : ℤ)) R, a m * e (m * ξ) =
        ∑ m ∈ Icc (-(R : ℤ)) R, a m * e ((m - 1 : ℤ) * ξ) := by
      rw [mul_sum]; apply sum_congr rfl; intro m _
      have : e ((m - 1 : ℤ) * ξ) = e (-ξ) * e (m * ξ) := by
        simp only [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; ring
    rw [hL, hR]
    have hsub1 : Icc (-(R : ℤ) + 1) (R + 1) ⊆ Icc (-(R : ℤ)) (R + 1) := by
      intro m; simp only [mem_Icc]; omega
    have hsub2 : Icc (-(R : ℤ)) R ⊆ Icc (-(R : ℤ)) (R + 1) := by
      intro m; simp only [mem_Icc]; omega
    rw [sum_subset hsub1, sum_subset hsub2]
    · intro m hm hm'
      simp only [mem_Icc] at hm hm'
      have : m = R + 1 := by omega
      rw [this, h2, zero_mul]
    · intro m hm hm'
      simp only [mem_Icc] at hm hm'
      have : m = -R := by omega
      rw [this, h1, zero_mul]
  rw [sub_mul, one_mul, ← hshift, ← sum_sub_distrib]
  apply sum_congr rfl; intro m _; ring

/-- Iterated: `(e(-ξ) - 1)^J ∑_{|m|≤R} a(m) e(mξ) = ∑_{|m|≤R} (Δ^J a)(m) e(mξ)` when every
`Δ^i a`, `i < J`, vanishes at `-R` and at `R + 1`. -/
lemma sum_by_parts_iter (a : ℤ → ℂ) (R : ℕ) (ξ : ℝ) (J : ℕ)
    (hv : ∀ i < J, (fwdDiff 1)^[i] a (-R) = 0 ∧ (fwdDiff 1)^[i] a (R + 1) = 0) :
    (e (-ξ) - 1) ^ J * ∑ m ∈ Icc (-(R : ℤ)) R, a m * e (m * ξ) =
      ∑ m ∈ Icc (-(R : ℤ)) R, (fwdDiff 1)^[J] a m * e (m * ξ) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [pow_succ', mul_assoc, ih (fun i hi => hv i (by omega))]
    rw [sum_by_parts_one _ R ξ (hv J (by omega)).1 (hv J (by omega)).2]
    apply sum_congr rfl; intro m _
    rw [Function.iterate_succ_apply', fwdDiff]

/-! ### The kernel -/

/-- `∑_{|m| ≤ R} ψ(m/N') e(mξ)` with the window `R = ⌈2N'⌉₊`. -/
noncomputable def kerSumW (ψ : ℝ → ℝ) (N' ξ : ℝ) (R : ℕ) : ℂ :=
  ∑ m ∈ Icc (-(R : ℤ)) R, ((ψ (m / N') : ℝ) : ℂ) * e (m * ξ)

/-- `∑_{m ∈ ℤ} ψ(m/N') e(mξ)` (all nonzero terms have `|m| ≤ 2N'`, see `kerSum_window`). -/
noncomputable def kerSum (ψ : ℝ → ℝ) (N' ξ : ℝ) : ℂ := kerSumW ψ N' ξ ⌈2 * N'⌉₊

/-- `K_{N'}(ξ) = |(N')^{-1} ∑_m ψ(m/N') e(mξ)|²`. -/
noncomputable def kernel (ψ : ℝ → ℝ) (N' ξ : ℝ) : ℝ := ‖(1 / N') * kerSum ψ N' ξ‖ ^ 2

/-- Any window `R ≥ 2N'` gives the same sum (so `kerSum` is the sum over all of `ℤ`). -/
theorem kerSum_window (ψ : ℝ → ℝ) (hsupp : ∀ x, 2 < |x| → ψ x = 0) (N' ξ : ℝ) (hN : 0 < N')
    (R : ℕ) (hR : 2 * N' ≤ R) : kerSumW ψ N' ξ R = kerSum ψ N' ξ := by
  have hR' : ⌈2 * N'⌉₊ ≤ R := Nat.ceil_le.mpr hR
  unfold kerSum kerSumW
  symm
  apply sum_subset
  · intro m; simp only [mem_Icc]; omega
  · intro m _ hm
    simp only [mem_Icc, not_and_or, not_le] at hm
    rw [hsupp, Complex.ofReal_zero, zero_mul]
    rw [abs_div, abs_of_pos hN, lt_div_iff₀ hN]
    have h1 : 2 * N' ≤ ⌈2 * N'⌉₊ := Nat.le_ceil _
    rcases hm with hm | hm
    · have : (⌈2 * N'⌉₊ : ℝ) + 1 ≤ -(m : ℝ) := by
        have : (⌈2 * N'⌉₊ : ℤ) + 1 ≤ -m := by omega
        exact_mod_cast this
      rw [abs_of_neg (by linarith)]; linarith
    · have : (⌈2 * N'⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by
        have : (⌈2 * N'⌉₊ : ℤ) + 1 ≤ m := by omega
        exact_mod_cast this
      rw [abs_of_pos (by linarith)]; linarith

/-! ### Auxiliary facts -/

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  simp only [e]
  rw [show (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma distZ_neg (x : ℝ) : distZ (-x) = distZ x := by
  unfold distZ
  apply le_antisymm
  · calc |-x - round (-x)| ≤ |-x - ((-round x : ℤ) : ℝ)| := round_le _ _
      _ = |x - round x| := by rw [← abs_neg]; push_cast; ring_nf
  · calc |x - round x| ≤ |x - ((-round (-x) : ℤ) : ℝ)| := round_le _ _
      _ = |-x - round (-x)| := by rw [← abs_neg]; push_cast; ring_nf

lemma decay_combine (s t D : ℝ) (J : ℕ) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (h1 : s ≤ D)
    (h2 : s * t ^ J ≤ D) : s * (1 + t) ^ J ≤ 2 ^ J * D := by
  rcases le_total t 1 with ht | ht
  · have : (1 + t) ^ J ≤ 2 ^ J := pow_le_pow_left₀ (by linarith) (by linarith) J
    have hD : 0 ≤ D := hs0.trans h1
    calc s * (1 + t) ^ J ≤ D * 2 ^ J := mul_le_mul h1 this (by positivity) hD
      _ = 2 ^ J * D := by ring
  · have : (1 + t) ^ J ≤ 2 ^ J * t ^ J := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) J
    calc s * (1 + t) ^ J ≤ s * (2 ^ J * t ^ J) := mul_le_mul_of_nonneg_left this hs0
      _ = 2 ^ J * (s * t ^ J) := by ring
      _ ≤ 2 ^ J * D := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma iterate_deriv_hasCompactSupport (ψ : ℝ → ℝ) (h : HasCompactSupport ψ) (J : ℕ) :
    HasCompactSupport (deriv^[J] ψ) := by
  induction J with
  | zero => simpa using h
  | succ J ih => rw [Function.iterate_succ_apply']; exact ih.deriv

lemma fwdDiff_iter_seq (ψ : ℝ → ℝ) (N' : ℝ) (i : ℕ) (m : ℤ) :
    (fwdDiff (1 : ℤ))^[i] (fun m : ℤ => ((ψ (m / N') : ℝ) : ℂ)) m =
      (((fwdDiff (1 / N'))^[i] ψ (m / N') : ℝ) : ℂ) := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  push_cast
  apply sum_congr rfl; intro k _
  simp only [zsmul_eq_mul, nsmul_eq_mul, smul_eq_mul]
  push_cast
  congr 3
  field_simp

/-- **T7b, kernel decay.** Let `ψ : ℝ → ℝ` be smooth with `ψ(x) = 0` for `|x| > 2`. For every
`J : ℕ` there is `C` such that for all real `N' ≥ 1` and all `ξ`,
`K_{N'}(ξ) = |(N')^{-1} ∑_m ψ(m/N') e(mξ)|² ≤ C (1 + N'‖ξ‖)^{-J}`. -/
theorem kernel_decay (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsupp : ∀ x, 2 < |x| → ψ x = 0) (J : ℕ) :
    ∃ C : ℝ, ∀ N' : ℝ, 1 ≤ N' → ∀ ξ : ℝ,
      kernel ψ N' ξ ≤ C * ((1 + N' * distZ ξ) ^ J)⁻¹ := by
  -- sup bounds for `ψ` and `ψ^{(J)}`
  have hcs : HasCompactSupport ψ := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
    intro x hx
    apply hsupp
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨B₀, hB₀⟩ := hψ.continuous.bounded_above_of_compact_support hcs
  obtain ⟨BJ, hBJ⟩ := ((hψ.iterate_deriv J).continuous).bounded_above_of_compact_support
    (iterate_deriv_hasCompactSupport ψ hcs J)
  set B := max (max B₀ BJ) 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  have hψB : ∀ x, |ψ x| ≤ B := fun x =>
    ((Real.norm_eq_abs _).symm ▸ hB₀ x).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hψJB : ∀ x, |deriv^[J] ψ x| ≤ B := fun x =>
    ((Real.norm_eq_abs _).symm ▸ hBJ x).trans ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨(2 * J + 9) ^ 2 * B ^ 2 * 2 ^ J, ?_⟩
  intro N' hN ξ
  have hN0 : 0 < N' := by linarith
  set R : ℕ := ⌈2 * N'⌉₊ + J + 1 with hR
  have hRr : (R : ℝ) ≤ 2 * N' + J + 2 := by
    rw [hR]; push_cast; linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * N' by linarith)]
  have hRge : 2 * N' ≤ R := by
    rw [hR]; push_cast; linarith [Nat.le_ceil (2 * N'), (Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  set a : ℤ → ℂ := fun m => ((ψ (m / N') : ℝ) : ℂ) with ha
  set S := kerSum ψ N' ξ with hS
  have hSW : S = ∑ m ∈ Icc (-(R : ℤ)) R, a m * e (m * ξ) := by
    rw [hS, ← kerSum_window ψ hsupp N' ξ hN0 R hRge]; rfl
  have hcardW : ((Icc (-(R : ℤ)) R).card : ℝ) = 2 * R + 1 := by
    rw [Int.card_Icc]
    have : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
    rw [this]; push_cast; ring
  -- `ψ` vanishes at the scaled window ends
  have hzero : ∀ x : ℤ, ⌈2 * N'⌉₊ < |x| → ψ (x / N') = 0 := by
    intro x hx
    apply hsupp
    rw [abs_div, abs_of_pos hN0, lt_div_iff₀ hN0]
    have h1 : (⌈2 * N'⌉₊ : ℝ) + 1 ≤ |(x : ℝ)| := by
      have : ((⌈2 * N'⌉₊ : ℕ) : ℤ) + 1 ≤ |x| := by omega
      exact_mod_cast this
    linarith [Nat.le_ceil (2 * N')]
  have hv : ∀ i < J, (fwdDiff 1)^[i] a (-R) = 0 ∧ (fwdDiff 1)^[i] a (R + 1) = 0 := by
    intro i hi
    have key : ∀ x : ℤ, (∀ k ≤ i, (⌈2 * N'⌉₊ : ℤ) < |x + k|) → (fwdDiff 1)^[i] a x = 0 := by
      intro x hx
      rw [fwdDiff_iter_eq_sum_shift]
      apply sum_eq_zero
      intro k hk
      have hk' : k ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have : a (x + k • (1 : ℤ)) = 0 := by
        simp only [ha, nsmul_eq_mul, mul_one]
        rw [hzero _ (hx k hk'), Complex.ofReal_zero]
      rw [this, smul_zero]
    constructor
    · apply key; intro k hk; rw [abs_of_neg (by omega)]; omega
    · apply key; intro k hk; rw [abs_of_pos (by omega)]; omega
  -- summation by parts
  have hparts := sum_by_parts_iter a R ξ J hv
  rw [← hSW] at hparts
  -- bound on the differenced sum
  have hdiffB : ∀ m : ℤ, ‖(fwdDiff 1)^[J] a m‖ ≤ (1 / N') ^ J * B := by
    intro m
    rw [ha, fwdDiff_iter_seq, Complex.norm_real, Real.norm_eq_abs]
    exact abs_fwdDiff_iter_le J ψ hψ B hψJB (1 / N') (by positivity) _
  have hsum1 : ‖(e (-ξ) - 1) ^ J * S‖ ≤ (2 * R + 1) * ((1 / N') ^ J * B) := by
    rw [hparts]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Icc (-(R : ℤ)) R, ‖(fwdDiff 1)^[J] a m * e (m * ξ)‖
        ≤ ∑ m ∈ Icc (-(R : ℤ)) R, (1 / N') ^ J * B := by
          apply sum_le_sum; intro m _
          rw [norm_mul, norm_e, mul_one]; exact hdiffB m
      _ = (2 * R + 1) * ((1 / N') ^ J * B) := by rw [sum_const, nsmul_eq_mul, hcardW]
  have hsum0 : ‖S‖ ≤ (2 * R + 1) * B := by
    rw [hSW]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Icc (-(R : ℤ)) R, ‖a m * e (m * ξ)‖ ≤ ∑ m ∈ Icc (-(R : ℤ)) R, B := by
          apply sum_le_sum; intro m _
          rw [norm_mul, norm_e, mul_one, ha, Complex.norm_real, Real.norm_eq_abs]; exact hψB _
      _ = (2 * R + 1) * B := by rw [sum_const, nsmul_eq_mul, hcardW]
  -- normalise
  set s := ‖S‖ / N' with hs
  set t := N' * distZ ξ with ht
  have hdist0 : 0 ≤ distZ ξ := abs_nonneg _
  have ht0 : 0 ≤ t := by positivity
  have hs0 : 0 ≤ s := by positivity
  have hA : (2 * R + 1) / N' ≤ 2 * J + 9 := by
    rw [div_le_iff₀ hN0]
    have : (1 : ℝ) * (2 * J + 5) ≤ N' * (2 * J + 5) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    nlinarith
  set D := (2 * J + 9) * B with hD
  have hs1 : s ≤ D := by
    rw [hs, div_le_iff₀ hN0]
    calc ‖S‖ ≤ (2 * R + 1) * B := hsum0
      _ = (2 * R + 1) / N' * B * N' := by field_simp
      _ ≤ (2 * J + 9) * B * N' := by gcongr
  have hs2 : s * t ^ J ≤ D := by
    have he : 4 * distZ ξ ≤ ‖e (-ξ) - 1‖ := by
      have := norm_e_sub_one_ge (-ξ); rwa [distZ_neg] at this
    have h4 : (4 * distZ ξ) ^ J * ‖S‖ ≤ (2 * R + 1) * ((1 / N') ^ J * B) := by
      calc (4 * distZ ξ) ^ J * ‖S‖ ≤ ‖e (-ξ) - 1‖ ^ J * ‖S‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he J) (norm_nonneg _)
        _ = ‖(e (-ξ) - 1) ^ J * S‖ := by rw [norm_mul, norm_pow]
        _ ≤ _ := hsum1
    have h5 : s * t ^ J * 4 ^ J ≤ (2 * R + 1) / N' * B := by
      have : s * t ^ J * 4 ^ J = (4 * distZ ξ) ^ J * ‖S‖ * N' ^ J / N' := by
        rw [hs, ht, mul_pow, mul_pow]; field_simp
      rw [this, div_le_iff₀ hN0]
      have hNJ : 0 < N' ^ J := by positivity
      calc (4 * distZ ξ) ^ J * ‖S‖ * N' ^ J
          ≤ (2 * R + 1) * ((1 / N') ^ J * B) * N' ^ J :=
            mul_le_mul_of_nonneg_right h4 hNJ.le
        _ = (2 * R + 1) / N' * B * N' := by
            rw [div_pow, one_pow]; field_simp
    have h6 : (2 * R + 1) / N' * B ≤ D := by rw [hD]; gcongr
    have h7 : (1 : ℝ) ≤ 4 ^ J := one_le_pow₀ (by norm_num)
    nlinarith [mul_nonneg hs0 (pow_nonneg ht0 J)]
  have hcomb := decay_combine s t D J hs0 ht0 hs1 hs2
  have hD0 : 0 ≤ D := by positivity
  have hpos : 0 < (1 + t) ^ J := by positivity
  have hK : kernel ψ N' ξ = s ^ 2 := by
    rw [kernel, norm_mul, ← hS, hs]
    rw [show ‖(1 / (N' : ℂ))‖ = 1 / N' by
      rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN0]]
    ring
  rw [hK, le_mul_inv_iff₀ hpos]
  calc s ^ 2 * (1 + t) ^ J = s * (s * (1 + t) ^ J) := by ring
    _ ≤ D * (2 ^ J * D) := mul_le_mul hs1 hcomb (by positivity) hD0
    _ = (2 * J + 9) ^ 2 * B ^ 2 * 2 ^ J := by rw [hD]; ring

end DigitSums.H4P.HL.C

#print axioms DigitSums.H4P.HL.C.abs_fwdDiff_iter_le
#print axioms DigitSums.H4P.HL.C.norm_e_sub_one_ge
#print axioms DigitSums.H4P.HL.C.sum_by_parts_iter
#print axioms DigitSums.H4P.HL.C.kerSum_window
#print axioms DigitSums.H4P.HL.C.kernel_decay
