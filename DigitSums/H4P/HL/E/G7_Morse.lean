import DigitSums.H4P.HL.E.G7_Defs

/-!
# Node G7.1 (Duet E seat g7): the Morse map of `ψ(t) = t − log(1+t)` — PROVED

`morseMap : MorseMap` (OURS, no Input; pure real analysis from Mathlib).

Construction. Substitute `t = e^s − 1` (a smooth bijection `ℝ → (−1, ∞)`), so that
`ψ(e^s − 1) = φ(s) := e^s − 1 − s = s² q(s)`, `q(s) = ∫₀¹ (1 − r) e^{rs} dr > 0`
(`q` is smooth by differentiation under the integral sign, Mathlib
`ContDiff.parametric_intervalIntegral`). Put `v(s) = s (2q(s))^{1/2}`: smooth, `v² = 2φ`,
`v v' = φ' = e^s − 1` (so `v' > 0` off `0`), `v'(0) = (2q(0))^{1/2} = 1`; hence `v` is a smooth
strictly increasing surjection `ℝ → ℝ` (`v(s) ≥ s` for `s ≥ 0`, `v(s)² ≥ 2(−1 − s)` for `s ≤ 0`)
with nowhere-vanishing derivative. Its inverse `σ` is smooth (Mathlib
`Homeomorph.contDiff_symm_deriv`), and `τ(w) = e^{σ(w)} − 1` is the Morse map:
`ψ(τ(w)) = φ(σ(w)) = v(σ(w))²/2 = w²/2`, `τ' = e^σ / v'(σ) > 0`, `τ'(0) = 1`,
`range τ = (−1, ∞) ⊇ [−9/10, 9]`.
-/

open MeasureTheory Set Filter
open scoped Real Topology

namespace H4P.HL.E.G7

open H4P.HL.D.Case1

/-- `qm s = ∫₀¹ (1 − r) e^{rs} dr`, so that `s² qm s = e^s − 1 − s`. -/
noncomputable def qm (s : ℝ) : ℝ := ∫ r in (0 : ℝ)..1, (1 - r) * Real.exp (r * s)

theorem qm_contDiff : ContDiff ℝ (⊤ : ℕ∞) qm := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (1 - p.2) * Real.exp (p.2 * p.1)) := by
    fun_prop
  exact h.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1)

theorem sq_mul_qm (s : ℝ) : s ^ 2 * qm s = Real.exp s - 1 - s := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r => s * (1 - r) * Real.exp (r * s) + Real.exp (r * s))
        (s ^ 2 * ((1 - r) * Real.exp (r * s))) r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ => Real.exp (r * s)) (Real.exp (r * s) * s) r := by
      have := ((hasDerivAt_id r).mul_const s).exp
      simpa using this
    have h2 : HasDerivAt (fun r : ℝ => s * (1 - r)) (s * (-1)) r :=
      ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).const_mul s |>.congr_deriv
        (by simp)
    convert (h2.mul h1).add h1 using 1
    ring
  have hc : Continuous fun r : ℝ => s ^ 2 * ((1 - r) * Real.exp (r * s)) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  unfold qm
  rw [← intervalIntegral.integral_const_mul, h]
  simp only [one_mul, zero_mul, Real.exp_zero, sub_self, mul_zero, zero_add, sub_zero, mul_one]
  ring

theorem qm_zero : qm 0 = 1 / 2 := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => r - r ^ 2 / 2) (1 - r) r := by
    intro r _
    have := (hasDerivAt_id' r).sub ((hasDerivAt_pow 2 r).div_const 2)
    convert this using 1
    norm_num
  have hc : Continuous fun r : ℝ => 1 - r := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  unfold qm
  simp only [mul_zero, Real.exp_zero, mul_one]
  rw [h]
  norm_num

theorem qm_pos (s : ℝ) : 0 < qm s := by
  by_cases hs : s = 0
  · rw [hs, qm_zero]; norm_num
  · have h1 : s + 1 < Real.exp s := Real.add_one_lt_exp hs
    have h2 : 0 < s ^ 2 := by positivity
    have h3 : 0 < s ^ 2 * qm s := by rw [sq_mul_qm]; linarith
    exact pos_of_mul_pos_right h3 h2.le

/-- `v(s) = s (2 qm(s))^{1/2}`. -/
noncomputable def vm (s : ℝ) : ℝ := s * Real.sqrt (2 * qm s)

theorem vm_contDiff : ContDiff ℝ (⊤ : ℕ∞) vm := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun s => Real.sqrt (2 * qm s)) :=
    (contDiff_const.mul qm_contDiff).sqrt fun s => by
      have := qm_pos s
      positivity
  exact contDiff_id.mul h

theorem vm_sq (s : ℝ) : vm s ^ 2 = 2 * (Real.exp s - 1 - s) := by
  have h0 : 0 ≤ 2 * qm s := by have := qm_pos s; positivity
  rw [vm, mul_pow, Real.sq_sqrt h0, ← sq_mul_qm]
  ring

theorem vm_zero : vm 0 = 0 := by simp [vm]

theorem vm_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ vm s :=
  mul_nonneg hs (Real.sqrt_nonneg _)

theorem vm_nonpos {s : ℝ} (hs : s ≤ 0) : vm s ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg hs (Real.sqrt_nonneg _)

theorem vm_pos {s : ℝ} (hs : 0 < s) : 0 < vm s :=
  mul_pos hs (Real.sqrt_pos.mpr (by have := qm_pos s; positivity))

theorem vm_neg {s : ℝ} (hs : s < 0) : vm s < 0 :=
  mul_neg_of_neg_of_pos hs (Real.sqrt_pos.mpr (by have := qm_pos s; positivity))

theorem vm_hasDerivAt (s : ℝ) : HasDerivAt vm (deriv vm s) s :=
  ((vm_contDiff.differentiable (by simp)) s).hasDerivAt

theorem vm_mul_deriv (s : ℝ) : vm s * deriv vm s = Real.exp s - 1 := by
  have h1 : HasDerivAt (fun s => vm s ^ 2) (2 * vm s * deriv vm s) s := by
    have := (vm_hasDerivAt s).pow 2
    convert this using 1
    simp
  have h2 : HasDerivAt (fun s => 2 * (Real.exp s - 1 - s)) (2 * (Real.exp s - 1)) s := by
    have := (((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id s)).const_mul 2
    convert this using 1
    simp
  have he : (fun s => vm s ^ 2) = fun s => 2 * (Real.exp s - 1 - s) := funext vm_sq
  rw [he] at h1
  have := h1.unique h2
  linarith

theorem deriv_vm_zero : deriv vm 0 = 1 := by
  have hq : HasDerivAt (fun s => Real.sqrt (2 * qm s))
      (deriv (fun s => Real.sqrt (2 * qm s)) 0) 0 := by
    have h : ContDiff ℝ (⊤ : ℕ∞) (fun s => Real.sqrt (2 * qm s)) :=
      (contDiff_const.mul qm_contDiff).sqrt fun s => by
        have := qm_pos s
        positivity
    exact ((h.differentiable (by simp)) 0).hasDerivAt
  have h := (hasDerivAt_id (0 : ℝ)).mul hq
  have e : (id * fun s => Real.sqrt (2 * qm s)) = vm := rfl
  rw [e] at h
  rw [h.deriv, qm_zero]
  simp

theorem deriv_vm_pos (s : ℝ) : 0 < deriv vm s := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have h1 : Real.exp s - 1 < 0 := by
      have := Real.exp_lt_one_iff.mpr hs
      linarith
    have h2 := vm_neg hs
    have h3 := vm_mul_deriv s
    by_contra hc
    have : 0 ≤ vm s * deriv vm s := mul_nonneg_of_nonpos_of_nonpos h2.le (not_lt.mp hc)
    linarith
  · rw [hs, deriv_vm_zero]; norm_num
  · have h1 : 0 < Real.exp s - 1 := by
      have := Real.one_lt_exp_iff.mpr hs
      linarith
    have h2 := vm_pos hs
    have h3 := vm_mul_deriv s
    by_contra hc
    have : vm s * deriv vm s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2.le (not_lt.mp hc)
    linarith

theorem vm_strictMono : StrictMono vm := strictMono_of_deriv_pos deriv_vm_pos

theorem vm_ge_self {s : ℝ} (hs : 0 ≤ s) : s ≤ vm s := by
  have h1 := Real.quadratic_le_exp_of_nonneg hs
  have h2 := vm_sq s
  have h3 := vm_nonneg hs
  nlinarith

theorem vm_surjective : Function.Surjective vm := by
  intro w
  set s₁ : ℝ := -(w ^ 2 + 1) with hs₁
  set s₂ : ℝ := |w| with hs₂
  have h12 : s₁ ≤ s₂ := by
    have : 0 ≤ |w| := abs_nonneg w
    nlinarith [sq_nonneg w]
  have hlo : vm s₁ ≤ w := by
    have hneg : s₁ ≤ 0 := by nlinarith [sq_nonneg w]
    have hv0 := vm_nonpos hneg
    have hsq := vm_sq s₁
    have he := Real.exp_pos s₁
    have hsq' : w ^ 2 ≤ vm s₁ ^ 2 := by nlinarith
    nlinarith
  have hhi : w ≤ vm s₂ := (le_abs_self w).trans (vm_ge_self (abs_nonneg w))
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc h12 vm_contDiff.continuous.continuousOn ⟨hlo, hhi⟩
  exact ⟨s, hs⟩

/-- `v` as an order isomorphism of `ℝ`. -/
noncomputable def vmIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective vm vm_strictMono vm_surjective

/-- `σ = v⁻¹`. -/
noncomputable def sigm (w : ℝ) : ℝ := vmIso.symm w

theorem vm_sigm (w : ℝ) : vm (sigm w) = w :=
  StrictMono.orderIsoOfSurjective_self_symm_apply vm vm_strictMono vm_surjective w

theorem sigm_vm (s : ℝ) : sigm (vm s) = s :=
  StrictMono.orderIsoOfSurjective_symm_apply_self vm vm_strictMono vm_surjective s

theorem sigm_contDiff : ContDiff ℝ (⊤ : ℕ∞) sigm := by
  have h := Homeomorph.contDiff_symm_deriv (vmIso.toHomeomorph) (f' := deriv vm)
    (fun x => (deriv_vm_pos x).ne') (fun x => vm_hasDerivAt x) vm_contDiff
  exact h

theorem sigm_strictMono : StrictMono sigm := vmIso.symm.strictMono

theorem sigm_hasDerivAt (w : ℝ) : HasDerivAt sigm (deriv vm (sigm w))⁻¹ w :=
  HasDerivAt.of_local_left_inverse sigm_contDiff.continuous.continuousAt
    (vm_hasDerivAt (sigm w)) (deriv_vm_pos _).ne' (Eventually.of_forall vm_sigm)

theorem sigm_zero : sigm 0 = 0 := by
  have := sigm_vm 0
  rwa [vm_zero] at this

/-- The Morse map `τ(w) = e^{σ(w)} − 1`. -/
noncomputable def taum (w : ℝ) : ℝ := Real.exp (sigm w) - 1

theorem taum_hasDerivAt (w : ℝ) :
    HasDerivAt taum (Real.exp (sigm w) * (deriv vm (sigm w))⁻¹) w :=
  ((Real.hasDerivAt_exp (sigm w)).comp w (sigm_hasDerivAt w)).sub_const 1

/-- **Node G7.1 (OURS, PROVED): the Morse map exists.** -/
theorem morseMap : MorseMap := by
  refine ⟨taum, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Real.contDiff_exp.comp sigm_contDiff).sub contDiff_const
  · intro a b hab
    have := Real.exp_strictMono (sigm_strictMono hab)
    simp only [taum]
    linarith
  · simp [taum, sigm_zero]
  · rw [(taum_hasDerivAt 0).deriv, sigm_zero, deriv_vm_zero]
    simp
  · intro w
    rw [(taum_hasDerivAt w).deriv]
    exact mul_pos (Real.exp_pos _) (inv_pos.mpr (deriv_vm_pos _))
  · intro w
    have h1 : 1 + taum w = Real.exp (sigm w) := by simp [taum]
    rw [psiSP, h1, Real.log_exp]
    have h2 := vm_sq (sigm w)
    rw [vm_sigm] at h2
    simp only [taum]
    linarith
  · intro t ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    refine ⟨vm (Real.log (1 + t)), ?_⟩
    simp only [taum, sigm_vm, Real.exp_log h1]
    ring

end H4P.HL.E.G7

#print axioms H4P.HL.E.G7.morseMap
