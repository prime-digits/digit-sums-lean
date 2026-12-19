import DigitSums.H1.SH.CoreMu
/-!
# `coreBound_moebius`

The core estimate of `prop:small-height` (Paper 1 v4.3) for `f = μ`, assembled from
`core_split_mu`, `sigma1a_le`, `sigma1b_le`, `sigma2_le`, `sigma3_le` and `final_mu_combine`.
-/

open Finset MeasureTheory Complex
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace DigitSums.H1.SH

open CoreLam CoreMu in
-- The proof instantiates all the constants and checks the numeric side conditions in one
-- declaration; the default heartbeat budget is not enough.
set_option maxHeartbeats 4000000 in
/-- **The core estimate of `prop:small-height` for `f = μ`** (Paper 1 v4.3, eq.
`small-height-core`, Steps 2–6 for `μ`), from the literature inputs (C1), (C2), (C4), (C6). -/
theorem coreBound_moebius (I : Inputs) : CoreBound DigitSums.H1.Spec.moebiusC := by
  intro η ε hη hη1 hε
  have hϱ := isStepC_smoothTransition
  obtain ⟨Mρ, hMρ0, hMρ⟩ := hϱ.exists_bound 1
  have hM : ∀ y, |deriv Real.smoothTransition y| ≤ Mρ := by
    intro y; have := hMρ y; rwa [iteratedDeriv_one] at this
  obtain ⟨Cpv, hCpv, hT1⟩ := DigitSums.H1.SH.T1 I.c4
  obtain ⟨CLS, hCLS, hLS⟩ := lsHyp_of_inputs I.c1 I.c2
  set ε1 := ε / 16 with hε1d
  have hε1 : 0 < ε1 := by positivity
  obtain ⟨CK2, hK2⟩ := K2 ε1 hε1
  have hCK2 : 0 ≤ CK2 := by
    have h := hK2 1 le_rfl 1 le_rfl
    simp at h
    linarith
  obtain ⟨Cinv, hCinv, hinv⟩ := sum_inv_totient_le ε1 hε1
  obtain ⟨Cτ, hCτ, hτ⟩ := H4.tau_bound ε1 hε1
  obtain ⟨C3, hC3⟩ := K3 ε1 hε1
  have hC30 : 0 ≤ C3 := by
    have h := (Nat.cast_nonneg _).trans (hC3 1 le_rfl 1 le_rfl)
    simpa using h
  obtain ⟨CR, hCR, hRad⟩ := sum_inv_totient_rad_le ε1 hε1
  obtain ⟨C, hC0, hCA⟩ := mellin_sd_of_isStepC I.c6a I.c6b _ hϱ (η / 16) (by positivity)
    (by linarith)
  obtain ⟨CA, hCA0, hmel⟩ := hCA 6 (by norm_num)
  set Ktot := Cinv * C3 * Cτ ^ 2 * (8 * Cτ * (2 + 4 * Mρ) + 2)
      + 9 * Cτ ^ 3 * (CK2 * CLS / (2 * Real.pi) * C * KII + CA * I2)
      + Cτ * C3 * (4 * Cτ * Cpv * (2 + 4 * Mρ + 4 * Real.pi) + 4)
      + 9 * Cτ ^ 3 * (CK2 * CR * CLS / (2 * Real.pi) * C * KII + CA * I2) with hKtot
  refine ⟨Ktot * (8 / ε) ^ 4 * 4 ^ ε, ((2 : ℝ) ^ 16) ^ (1 / η), ?_⟩
  intro N hN0 hN β h' s hs hh' Q' hQ' hQ Qs hQs a ha L U hLU
  -- basic sizes
  have hNpos : 0 < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  obtain ⟨hA2, hA9, hP2, hNmη, hN2δ⟩ := A_facts_mu η N hη hη1 hN0 hN
  set A := N ^ (η / 16) with hAd
  have hA1' : 1 < A := by linarith
  have hA1 : 1 ≤ A := hA1'.le
  rw [hNmη] at hQ
  set T := 1 + N * |β| with hTd
  have hβN : 0 ≤ N * |β| := by positivity
  have hT : 1 ≤ T := by linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨h2Q, hs4, -⟩ := t3_sizes N A Q' T s hA1 hN hs hQ' hT hQ
  have hQs4 : 2 * Q' * s ≤ 4 * N := by
    have h1 : 2 * Q' ≤ 4 * Q' ^ 2 := by nlinarith
    have h2 : Q' ^ 2 * s ≤ Q' ^ 2 * s * T := le_mul_of_one_le_right (by positivity) hT
    have h3 : Q' ^ 2 * s * T ≤ N := hQ.trans (div_le_self hNpos.le (one_le_pow₀ hA1))
    nlinarith
  -- powers of `A`
  have hA4 : (16 : ℝ) ≤ A ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hA2 4; norm_num at this; linarith
  have hA8 : (256 : ℝ) ≤ A ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) hA2 8; norm_num at this; linarith
  -- the Vaughan cutoff
  obtain ⟨hu0le, hu0ge, hu01, hu0N, hu0sq, hu8⟩ := u0_facts A N hA1' (by linarith) hA9
  set u0 := ⌊A ^ 4⌋₊ with hu0d
  -- `s`, `β` against `A`
  have hsT : (s : ℝ) * T ≤ 4 * (N / A ^ 16) := by
    have h14 : (1 / 4 : ℝ) ≤ Q' ^ 2 := by nlinarith
    have : (1 / 4) * ((s : ℝ) * T) ≤ Q' ^ 2 * s * T := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h14 (by positivity)
    linarith
  have hA16 : A ^ 16 = A ^ 8 * A ^ 8 := by ring
  have hsA : (s : ℝ) * A ^ 8 < N := by
    have h1 : (s : ℝ) ≤ 4 * (N / A ^ 16) := le_trans (le_mul_of_one_le_right (by positivity) hT) hsT
    have h2 : (s : ℝ) * A ^ 8 ≤ 4 * (N / A ^ 8) := by
      calc (s : ℝ) * A ^ 8 ≤ 4 * (N / A ^ 16) * A ^ 8 := by gcongr
        _ = 4 * (N / A ^ 8) := by rw [hA16]; field_simp
    have h3 : 4 * (N / A ^ 8) < N := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hsA4 : (s : ℝ) * A ^ 4 ≤ N := by
    have : (s : ℝ) * A ^ 4 ≤ s * A ^ 8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by norm_num)) (by positivity)
    linarith
  have hβs : |β| * s * A ^ 12 ≤ 1 / 2 := by
    have h1 : N * (|β| * s) ≤ s * T := by rw [hTd]; nlinarith
    have h2 : |β| * s ≤ 4 / A ^ 16 := by
      have h3 : N * (|β| * s) ≤ N * (4 / A ^ 16) := by
        have : 4 * (N / A ^ 16) = N * (4 / A ^ 16) := by ring
        linarith
      exact le_of_mul_le_mul_left h3 hNpos
    calc |β| * s * A ^ 12 ≤ 4 / A ^ 16 * A ^ 12 := by gcongr
      _ = 4 / A ^ 4 := by
          rw [show A ^ 16 = A ^ 4 * A ^ 12 by ring]; field_simp
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- the divisor bound
  set Z := (4 * N) ^ ε1 with hZd
  have hZ1 : 1 ≤ Z := Real.one_le_rpow (by linarith) hε1.le
  have hτZ : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 4 * N → (m.divisors.card : ℝ) ≤ Cτ * Z := by
    intro m hm1 hm4
    refine (hτ m hm1).trans (mul_le_mul_of_nonneg_left ?_ hCτ.le)
    exact Real.rpow_le_rpow (by positivity) hm4 hε1.le
  have hD : ∀ ℓ ∈ Icc 1 (u0 ^ 2), ‖(mmI u0 ℓ : ℂ)‖ ≤ Cτ * Z := by
    intro ℓ hℓ
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hℓ1 := (Finset.mem_Icc.1 hℓ).1
    have hℓ2 : (ℓ : ℝ) ≤ 4 * N :=
      (by exact_mod_cast (Finset.mem_Icc.1 hℓ).2 : (ℓ : ℝ) ≤ ((u0 ^ 2 : ℕ) : ℝ)).trans hu0sq
    exact (abs_mmI_le u0 ℓ).trans (hτZ ℓ hℓ1 hℓ2)
  have hBa : 0 < Cτ * Z := by positivity
  have hBa' : ∀ m : ℕ, (m : ℝ) ≤ 4 * N → ‖(aII u0 m : ℂ)‖ ≤ Cτ * Z := by
    intro m hm
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, aII_eq_zero_of_le u0 0 (Nat.zero_le _), abs_zero]; exact hBa.le
    · exact (abs_aII_le u0 m).trans (hτZ m h0 hm)
  -- Mellin data
  have hΔ : 0 < N ^ (1 - η / 16) := Real.rpow_pos_of_pos hNpos _
  set C1 := C * T ^ (-(1 / 2 : ℝ)) with hC1d
  set C2 := CA * N ^ (-(6 : ℝ)) with hC2d
  set T1v := A ^ 2 * (1 + 8 * Real.pi * N * |β|) with hT1vd
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  have hT1v : 1 ≤ T1v := by
    have : 1 ≤ A ^ 2 := one_le_pow₀ hA1
    have : 1 ≤ 1 + 8 * Real.pi * N * |β| := by
      have : 0 ≤ 8 * Real.pi * N * |β| := by positivity
      linarith
    nlinarith
  have hT1T : T1v ≤ 8 * Real.pi * A ^ 2 * T := by
    have h8 : (1 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
    have : 1 + 8 * Real.pi * N * |β| ≤ 8 * Real.pi * (1 + N * |β|) := by nlinarith
    calc A ^ 2 * (1 + 8 * Real.pi * N * |β|) ≤ A ^ 2 * (8 * Real.pi * (1 + N * |β|)) := by gcongr
      _ = _ := by ring
  have hmd : ∀ q ∈ Qs,
      (∀ x : ℝ, 0 < x → Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β x
        = (1 / (2 * Real.pi)) * ∫ t : ℝ,
          mellinT (Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β) t *
            (x : ℂ) ^ (-((t : ℂ) * Complex.I))) ∧
      (∀ t, ‖mellinT (Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β) t‖ ≤ C1) ∧
      (∀ t, T1v ≤ |t| → ‖mellinT (Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β) t‖
        ≤ C2 * (1 + |t|) ^ (-(2 : ℝ))) := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := hLU q hq
    have hm := hmel N (L q) (U q) β hN1 h1 h2 h3
    dsimp only at hm
    obtain ⟨hi, hb, ht⟩ := hm
    refine ⟨hi, hb, fun t htT => ?_⟩
    rw [hN2δ] at ht
    exact ht t htT
  have hMD : MellinData Qs (fun q x => Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β x)
      (fun q t => mellinT (Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β) t)
      C1 C2 T1v := by
    have hcont : ∀ q ∈ Qs, Continuous
        (fun t => mellinT (Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β) t) :=
      fun q hq => continuous_mellinT_Fw hϱ hΔ (by linarith [(hLU q hq).1])
        (by linarith [(hLU q hq).2.1, hΔ]) β
    refine ⟨fun q hq => ?_, hcont, fun q hq => (hmd q hq).1, fun q hq => (hmd q hq).2.1,
      fun q hq => (hmd q hq).2.2⟩
    exact integrable_of_bounds _ (hcont q hq) C1 C2 T1v hC1 hC2 (by linarith)
      (hmd q hq).2.1 (hmd q hq).2.2
  -- counting
  have hQsub : Qs ⊆ Icc 1 ⌊2 * Q'⌋₊ := fun q hq => by
    obtain ⟨h1, h2, -⟩ := hQs q hq
    exact Finset.mem_Icc.2 ⟨h1, Nat.le_floor h2⟩
  have hcard : (Qs.card : ℝ) ≤ 2 * Q' := by
    have := Finset.card_le_card hQsub
    rw [Nat.card_Icc] at this
    have h' : (Qs.card : ℝ) ≤ (⌊2 * Q'⌋₊ : ℝ) := by exact_mod_cast (this.trans (by omega))
    exact h'.trans (Nat.floor_le (by linarith))
  have h2Q1 : 1 ≤ 2 * Q' := by linarith
  have hZQ : (2 * Q') ^ ε1 ≤ Z := Real.rpow_le_rpow (by linarith) h2Q hε1.le
  have hSinv : ∑ q ∈ Qs, 1 / (q.totient : ℝ) ≤ Cinv * Z :=
    ((Finset.sum_le_sum_of_subset_of_nonneg hQsub fun q _ _ => by positivity).trans
      (hinv (2 * Q') h2Q1)).trans (mul_le_mul_of_nonneg_left hZQ hCinv.le)
  have hcnt : ∀ q ∈ Qs, cnt N q s ≤ C3 * Z ^ 2 := fun q hq =>
    cnt_le ε1 C3 hC3 hε1.le N Q' q s hN1 (hQs q hq).1 hs (hQs q hq).2.1 hQs4
  set Wt0 := CK2 * (2 * Q') ^ ε1 with hWt0d
  have hWt00 : 0 ≤ Wt0 := by have := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ 2 * Q') ε1; positivity
  have hWt0Z : Wt0 ≤ CK2 * Z := mul_le_mul_of_nonneg_left hZQ hCK2
  have hK2' : ∀ m : ℕ, 1 ≤ m →
      ∑ q ∈ Qs.filter (m ∣ ·), 1 / (Nat.totient q : ℝ) ≤ Wt0 / Nat.totient m := by
    intro m hm
    refine le_trans ?_ ((hK2 (2 * Q') h2Q1 m hm).trans (le_of_eq (by rw [hWt0d])))
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => by positivity
    intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    exact ⟨hQsub hq.1, hq.2⟩
  set Rsum := CR * N ^ (3 * ε1) with hRsumd
  have hR : ∑ d ∈ Icc 1 ⌊N⌋₊, 1 / (Nat.totient (rad d) : ℝ) ≤ Rsum := hRad N hN1
  have hR0 : 0 ≤ Rsum := by positivity
  have hRZ : Rsum ≤ CR * Z ^ 3 := by
    rw [hRsumd]
    refine mul_le_mul_of_nonneg_left ?_ hCR.le
    rw [hZd, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    rw [show ε1 * ((3 : ℕ) : ℝ) = 3 * ε1 by push_cast; ring]
    exact Real.rpow_le_rpow hNpos.le (by linarith) (by positivity)
  -- the structural split and the four bounds
  have hsplit := core_split_mu Cpv hCpv hT1 hM N η β h' s Qs a L U Q' A hN1 hs hh' hQs4 hQs ha
    hLU hA1' hsA hβs u0 hu01 hu0le (Cτ * Z) hD
  have t1a := sigma1a_le Mρ N β A (Cτ * Z) (C3 * Z ^ 2) (Cinv * Z) s u0 Qs hcnt (by positivity)
    hBa.le hMρ0 hSinv hA1 hA9 hN hs hu01 hu0le
  have t1b := sigma1b_le CLS hCLS hLS N η β L U Q' A s u0 Qs hN hQ' hs hQs hLU hcard Wt0 hWt00
    hK2' (fun q t => mellinT (Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β) t) C CA
    T1v hC0.le hCA0.le hT1v hT1T hMD hu01 hu0ge (Cτ * Z) hBa hBa' hA1 hA9 hQ hsA4
  have t2 := sigma2_le Cpv Mρ N β Q' A (Cτ * Z) (C3 * Z ^ 2) s u0 Qs hcnt (by positivity) hBa.le
    hCpv.le hMρ0 hA1 hA9 hN hs hQ' hQ hcard hu0le
  have t3 := sigma3_le CLS hCLS hLS N η β L U Q' A s u0 Qs hN hQ' hs hQs hLU hcard Wt0 hWt00
    hK2' Rsum hR (fun q t => mellinT (Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β) t)
    C CA T1v hC0.le hCA0.le hT1v hT1T hMD hu01 hu0ge (Cτ * Z) hBa hBa' hA1 hA9 hQ
  -- combine
  have hLg := Lg_ge_one hN1
  have hτ0 : (0 : ℝ) ≤ (s.divisors.card : ℝ) := by positivity
  have hτs : (s.divisors.card : ℝ) ≤ Cτ * Z := hτZ s hs hs4
  have hsT0 : 0 < (s : ℝ) * T := by positivity
  have hP1 : 0 ≤ N / Real.sqrt (s * T) := by positivity
  have hP2' : 0 ≤ N / A := by positivity
  have hfc := final_mu_combine (Real.log (4 * N)) Z (N / Real.sqrt (s * T)) (N / A)
    (s.divisors.card : ℝ) (Cinv * Z) Wt0 Rsum Cinv C3 Cτ CK2 CR Cpv Mρ CLS C CA _ _ _ _ hLg hZ1
    hP1 hP2' hτ0 hτs (by positivity) le_rfl hWt00 hWt0Z hR0 hRZ hCinv.le hC30 hCτ.le hCK2 hCR.le
    hCpv.le hMρ0 hCLS.le hC0.le hCA0.le t1a t1b t2 t3
  have hlp : Real.log (4 * N) ^ 4 * Z ^ 8 ≤ (8 / ε) ^ 4 * 4 ^ ε * N ^ ε :=
    log_pow_bound_mu ε N hε hN1
  have hK0 : 0 ≤ Ktot := by
    have := I2_nonneg; have := KII_nonneg; have := Real.pi_pos
    positivity
  refine hsplit.trans (hfc.trans ?_)
  rw [rpow_neg_half_eq hsT0, hP2, ← div_eq_mul_inv]
  calc Ktot * (Real.log (4 * N) ^ 4 * Z ^ 8) * (N / Real.sqrt (s * T) + N / A)
      ≤ Ktot * ((8 / ε) ^ 4 * 4 ^ ε * N ^ ε) * (N / Real.sqrt (s * T) + N / A) := by gcongr
    _ = Ktot * (8 / ε) ^ 4 * 4 ^ ε * N ^ ε * (N / Real.sqrt (s * T) + N / A) := by ring

end DigitSums.H1.SH

#print axioms DigitSums.H1.SH.coreBound_moebius
