import DigitSums.H4P.SpecD5.S3_Arc3b

/-!
# Q13168: eq:arc-iii for `Mvec` (final assembly): `step3RestIII`.
-/

open Finset
open H4P.SpecHL H4P.SpecD5 H4P.SpecD5.LMS

namespace H4P.SpecD5.LMS.S3

lemma setupM (X : ℝ) (U Q : ℕ) (θ : ℝ) (hU : 16 ≤ U) (hUX : (U : ℝ) ≤ X) (hX : 1 ≤ X) :
    ∃ (T : Finset ℕ) (PP : ℕ → ℕ × ℤ), T ⊆ range Q ∧
      (∀ h ∈ T, MajP U (θ + (h : ℝ) / Q) (PP h)) ∧
      (∀ h ∈ T, ‖Mvec X U (θ + (h : ℝ) / Q)‖ ≤ Real.sqrt (6 * X) *
          (1 / (Nat.totient (PP h).1 : ℝ)) * Bf U (θ + (h : ℝ) / Q - ((PP h).2 : ℝ) / (PP h).1)) ∧
      (∀ h ∈ range Q, h ∉ T → Mvec X U (θ + (h : ℝ) / Q) = 0) := by
  classical
  set T : Finset ℕ := (range Q).filter (fun h => ∃ p : ℕ × ℤ, MajP U (θ + (h : ℝ) / Q) p) with hT
  set PP : ℕ → ℕ × ℤ := fun h =>
    if hh : ∃ p : ℕ × ℤ, MajP U (θ + (h : ℝ) / Q) p then Classical.choose hh else (0, 0) with hPP
  have hPPeq : ∀ h ∈ T, ∃ hex : ∃ p : ℕ × ℤ, MajP U (θ + (h : ℝ) / Q) p,
      PP h = Classical.choose hex := by
    intro h hh
    have hex := (mem_filter.mp hh).2
    exact ⟨hex, by simp only [hPP, dif_pos hex]⟩
  refine ⟨T, PP, filter_subset _ _, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨hex, he⟩ := hPPeq h hh
    rw [he]; exact Classical.choose_spec hex
  · intro h hh
    obtain ⟨hex, he⟩ := hPPeq h hh
    rw [he]; exact Mvec_norm_le X U _ hU hUX hX hex
  · intro h hh hn
    apply Mvec_eq_zero
    intro hex
    exact hn (mem_filter.mpr ⟨hh, hex⟩)

lemma final_arith (b : ℕ) (hb : 2 ≤ b) (κ C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C) (X : ℝ) (hX : 2 ≤ X)
    (U Q : ℕ) (hUX : (U : ℝ) ≤ X) (hUQ : U ≤ Q) (hQ : (Q : ℝ) ≤ 2 * b * U * X) (hU : 1 ≤ U) :
    C * Real.sqrt (6 * X) * ((2 * U + Q * (1 + Real.log (Q + 1))) * (Q : ℝ) ^ (-(κ / 2))) *
        ((Nat.log 2 U : ℝ) + 1) ^ 2 ≤
      27 * C * (b + 5) * X ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (1 - κ / 2) * Real.log (2 * X) ^ 3 := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hUr : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hUQr : (U : ℝ) ≤ Q := by exact_mod_cast hUQ
  set L := Real.log (2 * X) with hLdef
  have hL1 : 1 ≤ L := by
    have h4 : Real.log 4 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have h42 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  -- (a)
  have ha : Real.sqrt (6 * X) ≤ 3 * X ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  -- (b)
  have hlogQ : Real.log ((Q : ℝ) + 1) ≤ (b + 2) * L := by
    have h1 : (Q : ℝ) + 1 ≤ b * (2 * X) ^ 2 := by
      have : (Q : ℝ) ≤ 2 * b * X * X := by nlinarith [hQ, mul_le_mul_of_nonneg_left hUX (by positivity : (0:ℝ) ≤ 2 * b * X)]
      nlinarith
    have h2 : Real.log ((Q : ℝ) + 1) ≤ Real.log (b * (2 * X) ^ 2) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    have h3 : Real.log (b : ℝ) ≤ b := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < b); linarith
    push_cast at h2
    nlinarith
  have hS : 2 * (U : ℝ) + Q * (1 + Real.log (Q + 1)) ≤ (b + 5) * Q * L := by
    have hl0 : 0 ≤ Real.log ((Q : ℝ) + 1) := Real.log_nonneg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hlogQ hQ0.le]
  -- (c)
  have hI : ((Nat.log 2 U : ℝ) + 1) ≤ 3 * L := by
    have h1 : 2 ^ Nat.log 2 U ≤ U := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 : ℝ) ^ Nat.log 2 U) ≤ X := le_trans (by exact_mod_cast h1) hUX
    have h3 : (Nat.log 2 U : ℝ) * Real.log 2 ≤ Real.log X := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
    have hlogX : Real.log X ≤ L := Real.log_le_log (by linarith) (by linarith)
    have hl2 := Real.log_two_gt_d9
    have : (Nat.log 2 U : ℝ) ≤ 2 * L := by nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 U)]
    linarith
  have hI2 : ((Nat.log 2 U : ℝ) + 1) ^ 2 ≤ 9 * L ^ 2 := by
    have : 0 ≤ (Nat.log 2 U : ℝ) + 1 := by positivity
    nlinarith
  -- (d)
  have hd : (Q : ℝ) ^ (1 - κ / 2) = Q * (Q : ℝ) ^ (-(κ / 2)) := by
    rw [sub_eq_add_neg, Real.rpow_add hQ0, Real.rpow_one]
  have hnn : 0 ≤ (Q : ℝ) ^ (-(κ / 2)) := by positivity
  have hsX : 0 ≤ X ^ (1 / 2 : ℝ) := by positivity
  have hS0 : 0 ≤ 2 * (U : ℝ) + Q * (1 + Real.log (Q + 1)) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ Q + 1 by linarith); positivity
  have hP0 : 0 ≤ (2 * (U : ℝ) + Q * (1 + Real.log (Q + 1))) * (Q : ℝ) ^ (-(κ / 2)) := mul_nonneg hS0 hnn
  calc C * Real.sqrt (6 * X) * ((2 * U + Q * (1 + Real.log (Q + 1))) * (Q : ℝ) ^ (-(κ / 2))) *
        ((Nat.log 2 U : ℝ) + 1) ^ 2
      ≤ C * (3 * X ^ (1 / 2 : ℝ)) * (((b + 5) * Q * L) * (Q : ℝ) ^ (-(κ / 2))) * (9 * L ^ 2) := by
        gcongr
    _ = 27 * C * (b + 5) * X ^ (1 / 2 : ℝ) * (Q * (Q : ℝ) ^ (-(κ / 2))) * L ^ 3 := by ring
    _ = _ := by rw [hd]

/-- **eq:arc-iii** for the explicit model `Mvec`. -/
theorem step3RestIII : Step3RestIII := by
  classical
  intro b γ p ω CH κ Cκ hb hp1 hp2 hω0 hω1 hH hκ hCκ hsup
  obtain ⟨C, hC0, hC⟩ := range_term b hb γ p ω CH κ Cκ hp1 hp2 hω0 hω1 hH hκ hsup hCκ
  refine ⟨27 * C * (b + 5) + 4096 * 3 * Cκ * 1, by positivity, ?_⟩
  intro X U L θ hX hU hUX hUQ hQ hL
  have hQc : ((b : ℝ) ^ L) = (((b ^ L : ℕ)) : ℝ) := by push_cast; rfl
  rw [hQc]
  set Q : ℕ := b ^ L with hQdef
  have hU16 : 16 ≤ U := by nlinarith [sq_nonneg b, hb]
  have hQ0 : 0 < Q := by omega
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ0
  have hLg : 1 ≤ Real.log (2 * X) := by
    have h4 : Real.log 4 ≤ Real.log (2 * X) := Real.log_le_log (by norm_num) (by linarith)
    have h42 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  obtain ⟨T, PP, hTs, hPPM, hMb, hMz⟩ := setupM X U Q θ hU16 hUX (by linarith)
  have hzero : ∑ h ∈ range Q, ‖chat b γ L ((h : ℝ) / Q)‖ * ‖Mvec X U (θ + (h : ℝ) / Q)‖ =
      ∑ h ∈ T, ‖chat b γ L ((h : ℝ) / Q)‖ * ‖Mvec X U (θ + (h : ℝ) / Q)‖ := by
    symm
    apply Finset.sum_subset hTs
    intro h hh hn
    rw [hMz h hh hn]; simp
  rw [hzero]
  have hUQ' : U ≤ Q := hUQ
  have hQ' : (Q : ℝ) ≤ 2 * b * U * X := by rw [← hQc]; exact hQ
  by_cases hbig : 4096 ≤ U
  · -- large U: dyadic ranges
    set I := Nat.log 2 U with hI
    have hqU : ∀ h ∈ T, (PP h).1 ≤ U := by
      intro h hh
      have hm := hPPM h hh
      have h4 : (PP h).1 ^ 4 ≤ U := by exact_mod_cast hm.2.1
      exact le_trans (Nat.le_self_pow (by norm_num) _) h4
    have hmaps : ∀ h ∈ T, Nat.log 2 (PP h).1 ∈ range (I + 1) := by
      intro h hh
      rw [mem_range, Nat.lt_succ_iff]
      exact Nat.log_mono_right (hqU h hh)
    have hdec := Finset.sum_fiberwise_of_maps_to (s := T) (t := range (I + 1))
      (g := fun h => Nat.log 2 (PP h).1)
      (f := fun h => ‖chat b γ L ((h : ℝ) / Q)‖ * ‖Mvec X U (θ + (h : ℝ) / Q)‖) hmaps
    rw [← hdec]
    set S : ℝ := 2 * U + Q * (1 + Real.log (Q + 1)) with hS
    have hrange : ∀ i ∈ range (I + 1),
        ∑ h ∈ T.filter (fun h => Nat.log 2 (PP h).1 = i),
          ‖chat b γ L ((h : ℝ) / Q)‖ * ‖Mvec X U (θ + (h : ℝ) / Q)‖ ≤
          C * Real.sqrt (6 * X) * (S * (Q : ℝ) ^ (-(κ / 2))) * ((i : ℝ) + 1) := by
      intro i _
      have := hC X U L Q θ i (T.filter (fun h => Nat.log 2 (PP h).1 = i)) PP hQdef hX hbig hU hUX hUQ'
        (fun h hh => ⟨mem_range.mp (hTs (mem_filter.mp hh).1), hPPM h (mem_filter.mp hh).1⟩)
        (fun h hh => by
          have hm := hPPM h (mem_filter.mp hh).1
          have hlog := (mem_filter.mp hh).2
          have hq1 := hm.1
          exact ⟨hlog ▸ Nat.pow_log_le_self 2 (by omega), hlog ▸ Nat.lt_pow_succ_log_self (by norm_num) _⟩)
        (fun h hh => hMb h (mem_filter.mp hh).1)
      refine this.trans (le_of_eq ?_)
      ring
    have hsum := sum_le_sum hrange
    rw [← mul_sum] at hsum
    have hcnt : ∑ i ∈ range (I + 1), ((i : ℝ) + 1) ≤ ((I : ℝ) + 1) ^ 2 := by
      have : ∑ i ∈ range (I + 1), ((i : ℝ) + 1) ≤ ∑ _i ∈ range (I + 1), ((I : ℝ) + 1) :=
        sum_le_sum (fun i hi => by
          have : i ≤ I := Nat.lt_succ_iff.mp (mem_range.mp hi)
          have : (i : ℝ) ≤ I := by exact_mod_cast this
          linarith)
      simp only [sum_const, card_range, nsmul_eq_mul] at this
      push_cast at this
      nlinarith [this]
    have hpos : 0 ≤ C * Real.sqrt (6 * X) * (S * (Q : ℝ) ^ (-(κ / 2))) := by
      have hl := Real.log_nonneg (show (1 : ℝ) ≤ Q + 1 by linarith)
      have : 0 ≤ S := by rw [hS]; positivity
      positivity
    have hfa := final_arith b hb κ C hκ hC0 X hX U Q hUX hUQ' hQ' (by omega)
    calc _ ≤ _ := hsum
      _ ≤ C * Real.sqrt (6 * X) * (S * (Q : ℝ) ^ (-(κ / 2))) * ((I : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hcnt hpos
      _ ≤ 27 * C * (b + 5) * X ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (1 - κ / 2) * Real.log (2 * X) ^ 3 := hfa
      _ ≤ _ := by
          have h1 : 0 ≤ X ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (1 - κ / 2) * Real.log (2 * X) ^ 3 := by positivity
          have h2 : 0 ≤ 4096 * 3 * Cκ * 1 := by positivity
          nlinarith
  · -- small U
    have hU4096 : (U : ℝ) ≤ 4096 := by exact_mod_cast (by omega : U ≤ 4096)
    have hterm : ∀ h ∈ T, ‖chat b γ L ((h : ℝ) / Q)‖ * ‖Mvec X U (θ + (h : ℝ) / Q)‖ ≤
        (Cκ * (1 / (Q : ℝ)) ^ κ) * (Real.sqrt (6 * X) * 4096) := by
      intro h hh
      have hsp := chat_split_le b γ κ Cκ hsup 0 L (Nat.zero_le _) ((h : ℝ) / Q)
      have hQc' : (Q : ℝ) = (b : ℝ) ^ L := by rw [hQdef]; push_cast; rfl
      rw [bpow_ratio b hb κ 0 L (Nat.zero_le _), ← hQc'] at hsp
      have hc0 : ‖chat b γ 0 ((h : ℝ) / Q)‖ = 1 := by simp [chat]
      rw [hc0] at hsp
      simp only [pow_zero, one_mul] at hsp
      have hMn := hMb h hh
      have hφ : (1 : ℝ) ≤ Nat.totient (PP h).1 := by
        exact_mod_cast Nat.totient_pos.2 (by have := (hPPM h hh).1; omega)
      have hBn := Bf_nonneg U (θ + (h : ℝ) / Q - ((PP h).2 : ℝ) / (PP h).1)
      have hBU := Bf_le_U U (θ + (h : ℝ) / Q - ((PP h).2 : ℝ) / (PP h).1)
      have hinv : 1 / (Nat.totient (PP h).1 : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hφ
      have hM1 : ‖Mvec X U (θ + (h : ℝ) / Q)‖ ≤ Real.sqrt (6 * X) * 4096 := by
        refine hMn.trans ?_
        have h1 : (1 / (Nat.totient (PP h).1 : ℝ)) * Bf U _ ≤ 1 * 4096 :=
          mul_le_mul hinv (hBU.trans hU4096) hBn (by norm_num)
        calc _ ≤ Real.sqrt (6 * X) * (1 * 4096) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
          _ = _ := by ring
      exact mul_le_mul hsp hM1 (norm_nonneg _) (by positivity)
    have hsum := sum_le_sum hterm
    simp only [sum_const, nsmul_eq_mul] at hsum
    have hcard : (T.card : ℝ) ≤ Q := by
      exact_mod_cast (card_le_card hTs).trans (by simp)
    have hQ0' : (0 : ℝ) < Q := by linarith
    have hpow : (Q : ℝ) * (1 / (Q : ℝ)) ^ κ ≤ (Q : ℝ) ^ (1 - κ / 2) := by
      rw [one_div, Real.inv_rpow hQ0'.le, ← Real.rpow_neg hQ0'.le]
      have : (Q : ℝ) = (Q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      calc (Q : ℝ) * (Q : ℝ) ^ (-κ) = (Q : ℝ) ^ (1 - κ) := by
            rw [sub_eq_add_neg, Real.rpow_add hQ0', Real.rpow_one]
        _ ≤ (Q : ℝ) ^ (1 - κ / 2) := Real.rpow_le_rpow_of_exponent_le hQr (by linarith)
    have hsX : Real.sqrt (6 * X) ≤ 3 * X ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hL3 : 1 ≤ Real.log (2 * X) ^ 3 := one_le_pow₀ hLg
    have hX12 : 0 ≤ X ^ (1 / 2 : ℝ) := by positivity
    have hQp : 0 ≤ (Q : ℝ) ^ (1 - κ / 2) := by positivity
    have hk : 0 ≤ Cκ * (1 / (Q : ℝ)) ^ κ * (Real.sqrt (6 * X) * 4096) := by positivity
    calc _ ≤ _ := hsum
      _ ≤ (Q : ℝ) * (Cκ * (1 / (Q : ℝ)) ^ κ * (Real.sqrt (6 * X) * 4096)) :=
          mul_le_mul_of_nonneg_right hcard hk
      _ = Cκ * (Real.sqrt (6 * X) * 4096) * ((Q : ℝ) * (1 / (Q : ℝ)) ^ κ) := by ring
      _ ≤ Cκ * (3 * X ^ (1 / 2 : ℝ) * 4096) * (Q : ℝ) ^ (1 - κ / 2) := by
          apply mul_le_mul _ hpow (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_left _ hCκ.le
          linarith
      _ = (4096 * 3 * Cκ * 1) * (X ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (1 - κ / 2)) := by ring
      _ ≤ (4096 * 3 * Cκ * 1) * (X ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (1 - κ / 2) * Real.log (2 * X) ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := mul_le_mul_of_nonneg_left hL3 (mul_nonneg hX12 hQp)
          linarith
      _ ≤ _ := by
          have h1 : 0 ≤ X ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (1 - κ / 2) * Real.log (2 * X) ^ 3 := by positivity
          have h2 : 0 ≤ 27 * C * (b + 5) := by positivity
          nlinarith

end H4P.SpecD5.LMS.S3

#print axioms H4P.SpecD5.LMS.S3.step3RestIII
