import DigitSums.H1.SH.CoreMuSigma
/-!
# Core estimate of `prop:small-height` for `f = μ`: the Type II terms

* `sigma3_le`: nonprincipal Type II, summed over `g ∣ s`, `d ≤ N/(gA⁸)` (`d ∣ q^∞`, weight
  `1/φ(rad d)` from the restricted moduli `rad(d) ∣ q`), `q`, `χ`, `ψ mod s`;
* `sigma1b_le`: principal Type II, summed over `g ∣ s`, `d ≤ A⁴`, `q`.

Both are `≪ τ(s)² N^{O(ε)} log³ N (N/√(sT) + N/A)`.
-/

open Finset MeasureTheory Complex

noncomputable section

namespace DigitSums.H1.SH

namespace CoreMu

open Classical CoreLam

/-- The numerical constant of the Type II bounds. -/
def KII : ℝ := 8 + 96 * Real.sqrt (8 * Real.pi) + 128 * Real.sqrt 2 * Real.pi

lemma KII_nonneg : 0 ≤ KII := by unfold KII; positivity

/-- The tiny Mellin tail: `n · 2Q' s · C_A N⁻⁶ I₂ 2N/(2π) ≤ C_A I₂ N/A`. -/
lemma tiny_tail (CA N A Q' x : ℝ) (s : ℕ) (hCA : 0 ≤ CA) (hN : 2 ≤ N) (hA : 1 ≤ A) (hAN : A ≤ N)
    (hx0 : 0 ≤ x) (hx : x ≤ N) (hQs : 2 * Q' * s ≤ 4 * N) (hQ0 : 0 ≤ Q') :
    x * (2 * Q' * s * (CA * N ^ (-(6 : ℝ)) * I2 * (2 * N) / (2 * Real.pi)))
      ≤ CA * I2 * (N / A) := by
  have hI2 := I2_nonneg
  have hN0 : 0 < N := by linarith
  have hpi := Real.pi_pos
  have hN6 : N ^ (-(6 : ℝ)) = 1 / N ^ 6 := by
    rw [Real.rpow_neg hN0.le, one_div]; norm_cast
  rw [hN6]
  have hNA : 1 ≤ N / A := by rw [le_div_iff₀ (by linarith)]; linarith
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h1 : x * (2 * Q' * s) * (2 * N) ≤ N * (4 * N) * (2 * N) := by gcongr
  have h2 : N * (4 * N) * (2 * N) ≤ 2 * Real.pi * N ^ 6 := by
    have hN3 : (2 : ℝ) ^ 3 ≤ N ^ 3 := pow_le_pow_left₀ (by norm_num) hN 3
    have e1 : N * (4 * N) * (2 * N) = 8 * N ^ 3 := by ring
    have e2 : N ^ 6 = N ^ 3 * N ^ 3 := by ring
    have h3 : 0 ≤ N ^ 3 := by positivity
    have h4 : 2 * N ^ 6 ≤ 2 * Real.pi * N ^ 6 := by
      have : 0 ≤ N ^ 6 := by positivity
      nlinarith
    have h5 : 8 * N ^ 3 ≤ 2 * N ^ 6 := by rw [e2]; nlinarith
    linarith
  have hc : 0 ≤ CA * I2 := by positivity
  calc x * (2 * Q' * s * (CA * (1 / N ^ 6) * I2 * (2 * N) / (2 * Real.pi)))
      = (CA * I2) * ((x * (2 * Q' * s) * (2 * N)) / (2 * Real.pi * N ^ 6)) := by
        field_simp
    _ ≤ (CA * I2) * 1 := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ ≤ CA * I2 * (N / A) := by gcongr

lemma harmonic_le_two_log (A N : ℝ) (hA : 1 ≤ A) (hA4 : A ^ 4 ≤ N) (hN : 1 ≤ N) :
    ∑ d ∈ Icc 1 ⌊A ^ 4⌋₊, (1 / (d : ℝ)) ≤ 2 * Real.log (4 * N) := by
  have h := harmonic_le_one_add_log ⌊A ^ 4⌋₊
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have h1 : Real.log (⌊A ^ 4⌋₊ : ℝ) ≤ Real.log (4 * N) := by
    rcases Nat.eq_zero_or_pos ⌊A ^ 4⌋₊ with h0 | h0
    · rw [h0]; simp; exact Real.log_nonneg (by linarith)
    · exact Real.log_le_log (by exact_mod_cast h0)
        ((Nat.floor_le (by positivity)).trans (by linarith))
  have h2 := Lg_ge_one hN
  simp only [one_div]
  linarith

lemma MellinData.mono {Qs Qs' : Finset ℕ} {Fq Ftq : ℕ → ℝ → ℂ} {C1 C2 T1 : ℝ}
    (h : MellinData Qs Fq Ftq C1 C2 T1) (hsub : Qs' ⊆ Qs) : MellinData Qs' Fq Ftq C1 C2 T1 :=
  ⟨fun q hq => h.integrable q (hsub hq), fun q hq => h.cont q (hsub hq),
    fun q hq => h.inv q (hsub hq), fun q hq => h.bound1 q (hsub hq),
    fun q hq => h.bound2 q (hsub hq)⟩

/-- `√T₁ C₁ ≤ √(8π) A C` for `C₁ = C T^{-1/2}`, `T₁ ≤ 8π A² T`. -/
lemma C1_sqrtT1 (C A T T1 : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hT : 0 < T) (hT1 : 0 ≤ T1)
    (hT1T : T1 ≤ 8 * Real.pi * A ^ 2 * T) :
    C * T ^ (-(1 / 2 : ℝ)) * Real.sqrt T1 ≤ Real.sqrt (8 * Real.pi) * A * C := by
  rw [rpow_neg_half_eq hT]
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have h1 : Real.sqrt T1 ≤ Real.sqrt (8 * Real.pi) * A * Real.sqrt T := by
    calc Real.sqrt T1 ≤ Real.sqrt (8 * Real.pi * A ^ 2 * T) := Real.sqrt_le_sqrt hT1T
      _ = Real.sqrt (8 * Real.pi) * A * Real.sqrt T := by
          rw [Real.sqrt_mul (show (0:ℝ) ≤ 8 * Real.pi * A ^ 2 by positivity),
            Real.sqrt_mul (show (0:ℝ) ≤ 8 * Real.pi by positivity) (A ^ 2), Real.sqrt_sq hA]
  calc C * (Real.sqrt T)⁻¹ * Real.sqrt T1
      ≤ C * (Real.sqrt T)⁻¹ * (Real.sqrt (8 * Real.pi) * A * Real.sqrt T) := by gcongr
    _ = Real.sqrt (8 * Real.pi) * A * C := by field_simp

/-- `C₁ T₁ ≤ 8π A² √T C`. -/
lemma C1_T1 (C A T T1 : ℝ) (hC : 0 ≤ C) (hT : 0 < T) (hT1T : T1 ≤ 8 * Real.pi * A ^ 2 * T) :
    C * T ^ (-(1 / 2 : ℝ)) * T1 ≤ 8 * Real.pi * A ^ 2 * Real.sqrt T * C := by
  rw [rpow_neg_half_eq hT]
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hTT : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT.le
  calc C * (Real.sqrt T)⁻¹ * T1 ≤ C * (Real.sqrt T)⁻¹ * (8 * Real.pi * A ^ 2 * T) := by gcongr
    _ = C * (Real.sqrt T)⁻¹ * (8 * Real.pi * A ^ 2 * (Real.sqrt T * Real.sqrt T)) := by rw [hTT]
    _ = 8 * Real.pi * A ^ 2 * Real.sqrt T * C := by field_simp

set_option maxHeartbeats 1000000 in
/-- **Nonprincipal Type II.** -/
theorem sigma3_le (CLS : ℝ) (hCLS : 0 < CLS) (hLS : LSHyp CLS)
    (N η β : ℝ) (L U : ℕ → ℝ) (Q' A : ℝ) (s u0 : ℕ) (Qs : Finset ℕ)
    (hN : 2 ≤ N) (hQ' : 1 / 2 ≤ Q') (hs : 1 ≤ s)
    (hQs : ∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ 2 * Q' ∧ Nat.Coprime q s)
    (hLU : ∀ q ∈ Qs, N ≤ L q ∧ L q + 2 * N ^ (1 - η / 16) ≤ U q ∧ U q ≤ 2 * N)
    (hcard : (Qs.card : ℝ) ≤ 2 * Q')
    (Wt0 : ℝ) (hWt00 : 0 ≤ Wt0)
    (hK2 : ∀ m : ℕ, 1 ≤ m →
      ∑ q ∈ Qs.filter (m ∣ ·), 1 / (Nat.totient q : ℝ) ≤ Wt0 / Nat.totient m)
    (Rsum : ℝ) (hR : ∑ d ∈ Icc 1 ⌊N⌋₊, 1 / (Nat.totient (rad d) : ℝ) ≤ Rsum)
    (Ftq : ℕ → ℝ → ℂ) (C CA T1 : ℝ) (hC : 0 ≤ C) (hCA : 0 ≤ CA) (hT1 : 1 ≤ T1)
    (hT1T : T1 ≤ 8 * Real.pi * A ^ 2 * (1 + N * |β|))
    (hMD : MellinData Qs (fun q x => Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β x)
      Ftq (C * (1 + N * |β|) ^ (-(1 / 2 : ℝ))) (CA * N ^ (-(6 : ℝ))) T1)
    (hu0 : 1 ≤ u0) (hu0ge : A ^ 4 / 2 ≤ u0) (Ba : ℝ) (hBa : 0 < Ba)
    (hBa' : ∀ m : ℕ, (m : ℝ) ≤ 4 * N → ‖(aII u0 m : ℂ)‖ ≤ Ba)
    (hA : 1 ≤ A) (hA9 : A ^ 9 ≤ N) (hQ : Q' ^ 2 * s * (1 + N * |β|) ≤ N / A ^ 16) :
    ∑ q ∈ Qs, ∑ g ∈ s.divisors, (1 / (q.totient : ℝ)) * W2 s g *
        ∑ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊, (if Sm q d then ∑ χ : DirichletCharacter ℂ q,
          ∑ ψ : DirichletCharacter ℂ s, (if Nat.Coprime χ.conductor d then
            ‖TII u0 ⌊2 * N⌋₊ g d (Fq N η β L U q) (lamPair χ ψ)‖ else 0) else 0)
      ≤ 9 * Real.log (4 * N) ^ 2 * Ba * (s.divisors.card : ℝ) ^ 2 *
          (Wt0 * Rsum * CLS / (2 * Real.pi) * C * KII * Real.log (4 * N) + CA * I2) *
          (N / Real.sqrt (s * (1 + N * |β|)) + N / A) := by
  set T := 1 + N * |β| with hTd
  have hβN : 0 ≤ N * |β| := by positivity
  have hT : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  set Lg := Real.log (4 * N) with hLgd
  have hLg := Lg_ge_one (by linarith : (1 : ℝ) ≤ N)
  set τ := (s.divisors.card : ℝ) with hτd
  have hτ0 : 0 ≤ τ := by positivity
  have hN0 : 0 < N := by linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hpi := Real.pi_pos
  have hI2 := I2_nonneg
  set C1 := C * T ^ (-(1 / 2 : ℝ)) with hC1d
  set C2 := CA * N ^ (-(6 : ℝ)) with hC2d
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have hR0 : 0 ≤ Rsum := le_trans (Finset.sum_nonneg fun d _ => by positivity) hR
  have hA8N : A ^ 8 ≤ N := (pow_le_pow_right₀ hA (by norm_num)).trans hA9
  have hAN : A ≤ N := (le_self_pow₀ hA (by norm_num : (9 : ℕ) ≠ 0)).trans hA9
  obtain ⟨h2Q, hs4, hQsq⟩ := t3_sizes N A Q' T s hA hN hs hQ' hT hQ
  have hQ0 : 0 ≤ Q' := by linarith
  -- the inner quantity
  set X : ℕ → ℕ → ℕ → ℝ := fun q g d => ∑ χ : DirichletCharacter ℂ q,
    ∑ ψ : DirichletCharacter ℂ s, (if Nat.Coprime χ.conductor d then
      ‖TII u0 ⌊2 * N⌋₊ g d (Fq N η β L U q) (lamPair χ ψ)‖ else 0) with hXd
  have hX0 : ∀ q g d, 0 ≤ X q g d := fun q g d =>
    Finset.sum_nonneg fun χ _ => Finset.sum_nonneg fun ψ _ => by split_ifs <;> positivity
  -- Step A: reorganise
  have hA1 : ∑ q ∈ Qs, ∑ g ∈ s.divisors, (1 / (q.totient : ℝ)) * W2 s g *
        ∑ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊, (if Sm q d then X q g d else 0)
      = ∑ g ∈ s.divisors, W2 s g * ∑ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊,
          ∑ q ∈ Qs.filter (fun q => Sm q d), (1 / (q.totient : ℝ)) * X q g d := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  -- the per-`(g, d)` bound
  set Gg : ℕ → ℝ := fun g => 9 * Lg ^ 2 * (Ba * (C1 / (2 * Real.pi) * CLS *
      ((4 + 48 * Lg * Real.sqrt (s * T1) / A ^ 2) * (N / g)
        + 16 * Q' * (s * T1) * Real.sqrt (2 * (N / g)))) ) with hGg
  set Hc : ℝ := 9 * Lg ^ 2 * (Ba * (2 * Q' * s * (C2 * I2 * (2 * N) / (2 * Real.pi)))) with hHc
  have hGg0 : ∀ g, 0 ≤ Gg g := fun g => by
    simp only [hGg]; positivity
  have hHc0 : 0 ≤ Hc := by rw [hHc]; positivity
  have hB : ∀ g ∈ s.divisors, ∀ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊,
      ∑ q ∈ Qs.filter (fun q => Sm q d), (1 / (q.totient : ℝ)) * X q g d
        ≤ Wt0 * (1 / (Nat.totient (rad d) : ℝ)) * Gg g + Hc := by
    intro g hg d hd
    have hgs := Nat.dvd_of_mem_divisors hg
    have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgs (by omega)
    have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
    have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
    have hdN : (d : ℝ) ≤ N / (g * A ^ 8) :=
      (by exact_mod_cast (Finset.mem_Icc.1 hd).2 : (d : ℝ) ≤ ⌊N / (g * A ^ 8)⌋₊).trans
        (Nat.floor_le (by positivity))
    have hgdN : ((g * d : ℕ) : ℝ) ≤ N := by
      push_cast
      have h1 : (g : ℝ) * d ≤ g * (N / (g * A ^ 8)) := mul_le_mul_of_nonneg_left hdN hg0.le
      have h2 : (g : ℝ) * (N / (g * A ^ 8)) = N / A ^ 8 := by field_simp
      have h3 : N / A ^ 8 ≤ N := div_le_self hN0.le (one_le_pow₀ hA)
      linarith
    set Qd := Qs.filter (fun q => Sm q d) with hQd
    have hQdp : ∀ q ∈ Qd, 1 ≤ q ∧ (q : ℝ) ≤ 2 * Q' ∧ Nat.Coprime q s := fun q hq =>
      hQs q (Finset.mem_filter.1 hq).1
    have hLUd : ∀ q ∈ Qd, N ≤ L q ∧ L q + 2 * N ^ (1 - η / 16) ≤ U q ∧ U q ≤ 2 * N :=
      fun q hq => hLU q (Finset.mem_filter.1 hq).1
    have hrad1 : 1 ≤ rad d := rad_pos d
    have hφrad : (0 : ℝ) < Nat.totient (rad d) := by exact_mod_cast Nat.totient_pos.2 hrad1
    have hWt : ∀ r, 1 ≤ r → Nat.Coprime r d →
        ∑ q ∈ Qd.filter (r ∣ ·), 1 / (Nat.totient q : ℝ)
          ≤ (Wt0 * (1 / (Nat.totient (rad d) : ℝ))) / Nat.totient r := by
      intro r hr hrd
      have hcr : Nat.Coprime r (rad d) := Nat.Coprime.coprime_dvd_right (rad_dvd d) hrd
      have hsub : Qd.filter (r ∣ ·) ⊆ Qs.filter ((r * rad d) ∣ ·) := by
        intro q hq
        simp only [hQd, Finset.mem_filter] at hq ⊢
        have hq0 : q ≠ 0 := by have := (hQs q hq.1.1).1; omega
        exact ⟨hq.1.1, Nat.Coprime.mul_dvd_of_dvd_of_dvd hcr hq.2 (rad_dvd_of_Sm hq0 hq.1.2)⟩
      calc ∑ q ∈ Qd.filter (r ∣ ·), 1 / (Nat.totient q : ℝ)
          ≤ ∑ q ∈ Qs.filter ((r * rad d) ∣ ·), 1 / (Nat.totient q : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => by positivity
        _ ≤ Wt0 / Nat.totient (r * rad d) := hK2 _ (Nat.mul_le_mul hr hrad1)
        _ = (Wt0 * (1 / (Nat.totient (rad d) : ℝ))) / Nat.totient r := by
            rw [Nat.totient_mul hcr]; push_cast; field_simp
    have h1 := tII_apply CLS hCLS hLS N η β L U Q' (by linarith) hQ' s hs Qd hQdp hLUd
      (fun q => 1 / (Nat.totient q : ℝ)) (fun q => by positivity) d
      (Wt0 * (1 / (Nat.totient (rad d) : ℝ))) (by positivity) hWt Ftq C1 C2 T1 hT1 hC10 hC20
      (CoreMu.MellinData.mono hMD (Finset.filter_subset _ _)) u0 hu0 Ba hBa hBa' g d hg1 hd1 hgdN
    set N' := N / ((g * d : ℕ) : ℝ) with hN'd
    have hgd1 : (1 : ℝ) ≤ ((g * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hg1 hd1
    have hN'1 : 1 ≤ N' := by rw [hN'd, le_div_iff₀ (by linarith)]; linarith
    have hN'N : N' ≤ N := div_le_self hN0.le hgd1
    have hN'g : N' ≤ N / g := by
      rw [hN'd]
      apply div_le_div_of_nonneg_left hN0.le hg0
      push_cast
      exact le_mul_of_one_le_right hg0.le (by exact_mod_cast hd1)
    set Wsum := ∑ q ∈ Qd, (1 / (Nat.totient q : ℝ)) * Nat.totient q with hWsum
    have hWsum0 : 0 ≤ Wsum := Finset.sum_nonneg fun q _ => by positivity
    have hWsumle : Wsum ≤ 2 * Q' := by
      have : Wsum ≤ Qd.card := by
        rw [hWsum]
        calc ∑ q ∈ Qd, (1 / (Nat.totient q : ℝ)) * Nat.totient q ≤ ∑ q ∈ Qd, (1 : ℝ) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hq1 := (hQdp q hq).1
              have : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq1
              rw [one_div_mul_cancel this.ne']
          _ = Qd.card := by simp
      have h2 : (Qd.card : ℝ) ≤ Qs.card := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      linarith
    have h2 := tII_simp Ba C1 (Wt0 * (1 / (Nat.totient (rad d) : ℝ))) CLS T1 Q' N N' A Wsum C2 s u0
      hBa.le hC10 (by positivity) hCLS.le (by linarith) hWsum0 hC20 hN hN'1 hN'N hQ' h2Q hA hu0ge
    have hle := h1.trans h2
    have e0 : ∑ q ∈ Qd, (1 / (q.totient : ℝ)) * X q g d
        = ∑ q ∈ Qd, (fun q => 1 / (Nat.totient q : ℝ)) q * ∑ χ : DirichletCharacter ℂ q,
            ∑ ψ : DirichletCharacter ℂ s, (if Nat.Coprime χ.conductor d then
              ‖TII u0 ⌊2 * N⌋₊ g d (Fq N η β L U q) (lamPair χ ψ)‖ else 0) := rfl
    rw [e0]
    refine hle.trans ?_
    -- monotonicity in `N'` and `Wsum`
    have hsT1 : 0 ≤ Real.sqrt (s * T1) := Real.sqrt_nonneg _
    have hfirst : 4 * N' + 48 * Lg * Real.sqrt (s * T1) * (N' / A ^ 2)
        + 16 * Q' * (s * T1) * Real.sqrt (2 * N')
        ≤ (4 + 48 * Lg * Real.sqrt (s * T1) / A ^ 2) * (N / g)
          + 16 * Q' * (s * T1) * Real.sqrt (2 * (N / g)) := by
      have e : 4 * N' + 48 * Lg * Real.sqrt (s * T1) * (N' / A ^ 2)
          = (4 + 48 * Lg * Real.sqrt (s * T1) / A ^ 2) * N' := by ring
      rw [e]
      have hc : 0 ≤ 4 + 48 * Lg * Real.sqrt (s * T1) / A ^ 2 := by positivity
      have h3 : Real.sqrt (2 * N') ≤ Real.sqrt (2 * (N / g)) := Real.sqrt_le_sqrt (by linarith)
      have h4 : 0 ≤ 16 * Q' * (s * T1) := by positivity
      gcongr
    have hsec : Wsum * (s.totient : ℝ) * (C2 * I2 * (2 * N) / (2 * Real.pi))
        ≤ 2 * Q' * s * (C2 * I2 * (2 * N) / (2 * Real.pi)) := by
      have : (s.totient : ℝ) ≤ s := by exact_mod_cast Nat.totient_le s
      have h0 : 0 ≤ C2 * I2 * (2 * N) / (2 * Real.pi) := by positivity
      gcongr
    have hWd0 : 0 ≤ Wt0 * (1 / (Nat.totient (rad d) : ℝ)) := by positivity
    calc 9 * Real.log (4 * N) ^ 2 * (Ba * (C1 / (2 * Real.pi) *
            (Wt0 * (1 / (Nat.totient (rad d) : ℝ))) * CLS *
            (4 * N' + 48 * Real.log (4 * N) * Real.sqrt (s * T1) * (N' / A ^ 2)
              + 16 * Q' * (s * T1) * Real.sqrt (2 * N'))
          + Wsum * (s.totient : ℝ) * (C2 * I2 * (2 * N) / (2 * Real.pi))))
        ≤ 9 * Lg ^ 2 * (Ba * (C1 / (2 * Real.pi) * (Wt0 * (1 / (Nat.totient (rad d) : ℝ))) * CLS *
            ((4 + 48 * Lg * Real.sqrt (s * T1) / A ^ 2) * (N / g)
              + 16 * Q' * (s * T1) * Real.sqrt (2 * (N / g)))
          + 2 * Q' * s * (C2 * I2 * (2 * N) / (2 * Real.pi)))) := by
          rw [← hLgd]
          gcongr
      _ = Wt0 * (1 / (Nat.totient (rad d) : ℝ)) * Gg g + Hc := by
          simp only [hGg, hHc]; ring
  -- Step C: sum over `d`
  have hCd : ∀ g ∈ s.divisors, ∑ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊,
      ∑ q ∈ Qs.filter (fun q => Sm q d), (1 / (q.totient : ℝ)) * X q g d
        ≤ Wt0 * Rsum * Gg g + N * Hc := by
    intro g hg
    have hgs := Nat.dvd_of_mem_divisors hg
    have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgs (by omega)
    have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
    have hgA : (1 : ℝ) ≤ g * A ^ 8 :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg1) (one_le_pow₀ hA)
    have hNg : N / (g * A ^ 8) ≤ N := div_le_self hN0.le hgA
    have hsubN : Icc 1 ⌊N / (g * A ^ 8)⌋₊ ⊆ Icc 1 ⌊N⌋₊ :=
      Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hNg)
    refine (Finset.sum_le_sum (hB g hg)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
      ← Finset.mul_sum]
    have hRd : ∑ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊, 1 / (Nat.totient (rad d) : ℝ) ≤ Rsum :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubN fun d _ _ => by positivity) hR
    have hcard : ((Icc 1 ⌊N / (g * A ^ 8)⌋₊).card : ℝ) ≤ N := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact (Nat.floor_le (by positivity)).trans hNg
    have h0 := hGg0 g
    gcongr
  -- Step D: sum over `g`
  rw [hA1]
  have hD : ∑ g ∈ s.divisors, W2 s g * ∑ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊,
      ∑ q ∈ Qs.filter (fun q => Sm q d), (1 / (q.totient : ℝ)) * X q g d
      ≤ ∑ g ∈ s.divisors, W2 s g * (Wt0 * Rsum * Gg g + N * Hc) :=
    Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hCd g hg) (W2_nonneg s g)
  refine hD.trans ?_
  -- Step E: the sums over `g`
  set K0 := Wt0 * Rsum * (9 * Lg ^ 2 * (Ba * (C1 / (2 * Real.pi) * CLS))) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  have hpt : ∀ g ∈ s.divisors, W2 s g * (Wt0 * Rsum * Gg g + N * Hc)
      = K0 * (4 * N * (W2 s g * (1 / (g : ℝ)))
          + 48 * Lg * Real.sqrt T1 * (N / A ^ 2) * (W2 s g * (Real.sqrt s / (g : ℝ)))
          + 16 * Q' * T1 * Real.sqrt (2 * N) * (W2 s g * ((s : ℝ) / Real.sqrt g)))
        + N * Hc * W2 s g := by
    intro g hg
    have hgs := Nat.dvd_of_mem_divisors hg
    have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgs (by omega)
    have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
    have hsg : 0 < Real.sqrt g := Real.sqrt_pos.2 hg0
    have e1 : Real.sqrt (s * T1) = Real.sqrt s * Real.sqrt T1 := Real.sqrt_mul hs0.le _
    have e2 : Real.sqrt (2 * (N / g)) = Real.sqrt (2 * N) / Real.sqrt g := by
      rw [mul_div_assoc', Real.sqrt_div' _ hg0.le]
    simp only [hGg, hK0]
    rw [e1, e2]
    have hA0 : 0 < A := by linarith
    field_simp
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have S1 := sum_W2_div_le s hs
  have S2 := sum_W2_sqrt_div_le s hs
  have S3 := sum_W2_s_sqrt_le s hs
  have S4 := sum_W2_le s hs
  have hsq0 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hsT1 : 0 ≤ Real.sqrt T1 := Real.sqrt_nonneg _
  have hstep : K0 * (4 * N * ∑ g ∈ s.divisors, W2 s g * (1 / (g : ℝ))
          + 48 * Lg * Real.sqrt T1 * (N / A ^ 2) * ∑ g ∈ s.divisors, W2 s g * (Real.sqrt s / (g : ℝ))
          + 16 * Q' * T1 * Real.sqrt (2 * N) * ∑ g ∈ s.divisors, W2 s g * ((s : ℝ) / Real.sqrt g))
        + N * Hc * ∑ g ∈ s.divisors, W2 s g
      ≤ K0 * (4 * N * (τ ^ 2 / Real.sqrt s) + 48 * Lg * Real.sqrt T1 * (N / A ^ 2) * τ ^ 2
          + 16 * Q' * T1 * Real.sqrt (2 * N) * (τ ^ 2 * Real.sqrt s)) + N * Hc * τ ^ 2 := by
    have h1 : 0 ≤ 4 * N := by positivity
    have h2 : 0 ≤ 48 * Lg * Real.sqrt T1 * (N / A ^ 2) := by positivity
    have h3 : 0 ≤ 16 * Q' * T1 * Real.sqrt (2 * N) := by positivity
    have h4 : 0 ≤ N * Hc := by positivity
    gcongr
  refine hstep.trans ?_
  -- Step F: substitute `C₁`, `T₁`, `C₂`
  have hC1sq : C1 * Real.sqrt T1 ≤ Real.sqrt (8 * Real.pi) * A * C :=
    C1_sqrtT1 C A T T1 hC (by linarith) hT0 (by linarith) hT1T
  have hC1T1 : C1 * T1 ≤ 8 * Real.pi * A ^ 2 * Real.sqrt T * C := C1_T1 C A T T1 hC hT0 hT1T
  have hC1s : C1 * (N / Real.sqrt s) = C * (N / Real.sqrt (s * T)) := by
    rw [hC1d, rpow_neg_half_eq hT0, Real.sqrt_mul hs0.le]
    field_simp
  set P1 := N / Real.sqrt (s * T) with hP1
  set P2 := N / A with hP2
  have hP10 : 0 ≤ P1 := by positivity
  have hP20 : 0 ≤ P2 := by positivity
  have hA0 : 0 < A := by linarith
  -- the three main pieces
  have p1 : C1 * (4 * N * (τ ^ 2 / Real.sqrt s)) = 4 * C * τ ^ 2 * P1 := by
    have : C1 * (4 * N * (τ ^ 2 / Real.sqrt s)) = 4 * τ ^ 2 * (C1 * (N / Real.sqrt s)) := by ring
    rw [this, hC1s]; ring
  have p2 : C1 * (48 * Lg * Real.sqrt T1 * (N / A ^ 2) * τ ^ 2)
      ≤ 48 * Real.sqrt (8 * Real.pi) * C * Lg * τ ^ 2 * P2 := by
    have : C1 * (48 * Lg * Real.sqrt T1 * (N / A ^ 2) * τ ^ 2)
        = 48 * Lg * τ ^ 2 * (N / A ^ 2) * (C1 * Real.sqrt T1) := by ring
    rw [this]
    calc 48 * Lg * τ ^ 2 * (N / A ^ 2) * (C1 * Real.sqrt T1)
        ≤ 48 * Lg * τ ^ 2 * (N / A ^ 2) * (Real.sqrt (8 * Real.pi) * A * C) := by gcongr
      _ = 48 * Real.sqrt (8 * Real.pi) * C * Lg * τ ^ 2 * P2 := by
          rw [hP2]; field_simp
  have p3 : C1 * (16 * Q' * T1 * Real.sqrt (2 * N) * (τ ^ 2 * Real.sqrt s))
      ≤ 128 * Real.sqrt 2 * Real.pi * C * τ ^ 2 * P2 := by
    have : C1 * (16 * Q' * T1 * Real.sqrt (2 * N) * (τ ^ 2 * Real.sqrt s))
        = 16 * Q' * τ ^ 2 * Real.sqrt s * Real.sqrt (2 * N) * (C1 * T1) := by ring
    rw [this]
    have hsN : Real.sqrt (2 * N) = Real.sqrt 2 * Real.sqrt N := Real.sqrt_mul (by norm_num) _
    have hNN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
    calc 16 * Q' * τ ^ 2 * Real.sqrt s * Real.sqrt (2 * N) * (C1 * T1)
        ≤ 16 * Q' * τ ^ 2 * Real.sqrt s * Real.sqrt (2 * N) *
            (8 * Real.pi * A ^ 2 * Real.sqrt T * C) := by gcongr
      _ = 128 * Real.sqrt 2 * Real.pi * C * τ ^ 2 * A ^ 2 * (Q' * Real.sqrt s * Real.sqrt T) *
            Real.sqrt N := by rw [hsN]; ring
      _ ≤ 128 * Real.sqrt 2 * Real.pi * C * τ ^ 2 * A ^ 2 * (Real.sqrt N / A ^ 8) *
            Real.sqrt N := by gcongr
      _ = 128 * Real.sqrt 2 * Real.pi * C * τ ^ 2 * (N / A ^ 6) := by
          rw [show 128 * Real.sqrt 2 * Real.pi * C * τ ^ 2 * A ^ 2 * (Real.sqrt N / A ^ 8) *
            Real.sqrt N = 128 * Real.sqrt 2 * Real.pi * C * τ ^ 2 * (A ^ 2 *
              (Real.sqrt N * Real.sqrt N) / A ^ 8) by ring, hNN]
          have e8 : A ^ 8 = A ^ 2 * A ^ 6 := by ring
          rw [e8, mul_div_mul_left _ _ (by positivity)]
      _ ≤ 128 * Real.sqrt 2 * Real.pi * C * τ ^ 2 * P2 := by
          rw [hP2]; gcongr; exact le_self_pow₀ hA (by norm_num)
  have p4 : N * Hc * τ ^ 2 ≤ 9 * Lg ^ 2 * Ba * τ ^ 2 * (CA * I2 * P2) := by
    have hQs4 : 2 * Q' * s ≤ 4 * N := by
      have h1 : 2 * Q' ≤ 4 * Q' ^ 2 := by nlinarith
      have h2 : Q' ^ 2 * s ≤ Q' ^ 2 * s * T := le_mul_of_one_le_right (by positivity) hT
      have h3 : Q' ^ 2 * s * T ≤ N := hQ.trans (div_le_self hN0.le (one_le_pow₀ hA))
      nlinarith
    have ht := tiny_tail CA N A Q' N s hCA hN hA hAN hN0.le le_rfl hQs4 hQ0
    rw [hHc]
    have e : N * (9 * Lg ^ 2 * (Ba * (2 * Q' * s * (C2 * I2 * (2 * N) / (2 * Real.pi))))) * τ ^ 2
        = 9 * Lg ^ 2 * Ba * τ ^ 2 * (N * (2 * Q' * s * (CA * N ^ (-(6 : ℝ)) * I2 * (2 * N) /
          (2 * Real.pi)))) := by rw [hC2d]; ring
    rw [e]
    gcongr
  have hKII : 4 + 48 * Real.sqrt (8 * Real.pi) * Lg + 128 * Real.sqrt 2 * Real.pi ≤ KII * Lg := by
    unfold KII
    have h8 : 0 ≤ Real.sqrt (8 * Real.pi) * Lg := by positivity
    have h2 : 0 ≤ Real.sqrt 2 * Real.pi := by positivity
    have hy : Real.sqrt 2 * Real.pi * 1 ≤ Real.sqrt 2 * Real.pi * Lg :=
      mul_le_mul_of_nonneg_left hLg h2
    linear_combination 8 * hLg + 48 * h8 + 128 * hy
  have hbig : 0 ≤ Wt0 * Rsum * (9 * Lg ^ 2 * (Ba * (CLS / (2 * Real.pi)))) := by positivity
  calc K0 * (4 * N * (τ ^ 2 / Real.sqrt s) + 48 * Lg * Real.sqrt T1 * (N / A ^ 2) * τ ^ 2
          + 16 * Q' * T1 * Real.sqrt (2 * N) * (τ ^ 2 * Real.sqrt s)) + N * Hc * τ ^ 2
      = Wt0 * Rsum * (9 * Lg ^ 2 * (Ba * (CLS / (2 * Real.pi)))) *
          (C1 * (4 * N * (τ ^ 2 / Real.sqrt s)) + C1 * (48 * Lg * Real.sqrt T1 * (N / A ^ 2) * τ ^ 2)
            + C1 * (16 * Q' * T1 * Real.sqrt (2 * N) * (τ ^ 2 * Real.sqrt s)))
        + N * Hc * τ ^ 2 := by rw [hK0]; ring
    _ ≤ Wt0 * Rsum * (9 * Lg ^ 2 * (Ba * (CLS / (2 * Real.pi)))) *
          (4 * C * τ ^ 2 * P1 + 48 * Real.sqrt (8 * Real.pi) * C * Lg * τ ^ 2 * P2
            + 128 * Real.sqrt 2 * Real.pi * C * τ ^ 2 * P2)
        + 9 * Lg ^ 2 * Ba * τ ^ 2 * (CA * I2 * P2) := by
          rw [p1]; gcongr
    _ ≤ 9 * Lg ^ 2 * Ba * τ ^ 2 *
          (Wt0 * Rsum * CLS / (2 * Real.pi) * C * KII * Lg + CA * I2) * (P1 + P2) := by
          have hc0 : 0 ≤ Wt0 * Rsum * (9 * Lg ^ 2 * (Ba * (CLS / (2 * Real.pi)))) * (C * τ ^ 2) :=
            by positivity
          have h1 : 4 * P1 + (48 * Real.sqrt (8 * Real.pi) * Lg + 128 * Real.sqrt 2 * Real.pi) * P2
              ≤ KII * Lg * (P1 + P2) := by
            have hLL : 4 ≤ KII * Lg := by
              have : 0 ≤ 48 * Real.sqrt (8 * Real.pi) * Lg + 128 * Real.sqrt 2 * Real.pi := by
                positivity
              linarith
            have : 48 * Real.sqrt (8 * Real.pi) * Lg + 128 * Real.sqrt 2 * Real.pi ≤ KII * Lg := by
              linarith
            linear_combination mul_le_mul_of_nonneg_right hLL hP10 +
              mul_le_mul_of_nonneg_right this hP20
          have h2 := mul_le_mul_of_nonneg_left h1 hc0
          have hCAP : 0 ≤ 9 * Lg ^ 2 * Ba * τ ^ 2 * (CA * I2) * P1 := by positivity
          linear_combination h2 + hCAP

lemma lamPair_one_one_mod1 (q : ℕ) [NeZero q] :
    lamPair (1 : DirichletCharacter ℂ q) (1 : DirichletCharacter ℂ 1) = fun _ => 1 := by
  funext n
  unfold lamPair
  rw [primitiveCharacter_one_apply, apply_eq_one_of_level_eq_one rfl, mul_one]

set_option maxHeartbeats 1000000 in
/-- **Principal Type II.** -/
theorem sigma1b_le (CLS : ℝ) (hCLS : 0 < CLS) (hLS : LSHyp CLS)
    (N η β : ℝ) (L U : ℕ → ℝ) (Q' A : ℝ) (s u0 : ℕ) (Qs : Finset ℕ)
    (hN : 2 ≤ N) (hQ' : 1 / 2 ≤ Q') (hs : 1 ≤ s)
    (hQs : ∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ 2 * Q' ∧ Nat.Coprime q s)
    (hLU : ∀ q ∈ Qs, N ≤ L q ∧ L q + 2 * N ^ (1 - η / 16) ≤ U q ∧ U q ≤ 2 * N)
    (hcard : (Qs.card : ℝ) ≤ 2 * Q')
    (Wt0 : ℝ) (hWt00 : 0 ≤ Wt0)
    (hK2 : ∀ m : ℕ, 1 ≤ m →
      ∑ q ∈ Qs.filter (m ∣ ·), 1 / (Nat.totient q : ℝ) ≤ Wt0 / Nat.totient m)
    (Ftq : ℕ → ℝ → ℂ) (C CA T1 : ℝ) (hC : 0 ≤ C) (hCA : 0 ≤ CA) (hT1 : 1 ≤ T1)
    (hT1T : T1 ≤ 8 * Real.pi * A ^ 2 * (1 + N * |β|))
    (hMD : MellinData Qs (fun q x => Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β x)
      Ftq (C * (1 + N * |β|) ^ (-(1 / 2 : ℝ))) (CA * N ^ (-(6 : ℝ))) T1)
    (hu0 : 1 ≤ u0) (hu0ge : A ^ 4 / 2 ≤ u0) (Ba : ℝ) (hBa : 0 < Ba)
    (hBa' : ∀ m : ℕ, (m : ℝ) ≤ 4 * N → ‖(aII u0 m : ℂ)‖ ≤ Ba)
    (hA : 1 ≤ A) (hA9 : A ^ 9 ≤ N) (hQ : Q' ^ 2 * s * (1 + N * |β|) ≤ N / A ^ 16)
    (hsA4 : (s : ℝ) * A ^ 4 ≤ N) :
    ∑ q ∈ Qs, ∑ g ∈ s.divisors, (1 / (q.totient : ℝ)) * W2 s g *
        ∑ d ∈ Icc 1 ⌊A ^ 4⌋₊, ‖TII u0 ⌊2 * N⌋₊ g d (Fq N η β L U q) (fun _ => 1)‖
      ≤ 9 * Real.log (4 * N) ^ 2 * Ba * (s.divisors.card : ℝ) ^ 2 *
          (Wt0 * CLS / (2 * Real.pi) * C * KII * Real.log (4 * N) ^ 2 + CA * I2) *
          (N / Real.sqrt (s * (1 + N * |β|)) + N / A) := by
  set T := 1 + N * |β| with hTd
  have hβN : 0 ≤ N * |β| := by positivity
  have hT : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  set Lg := Real.log (4 * N) with hLgd
  have hLg := Lg_ge_one (by linarith : (1 : ℝ) ≤ N)
  set τ := (s.divisors.card : ℝ) with hτd
  have hτ0 : 0 ≤ τ := by positivity
  have hN0 : 0 < N := by linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hpi := Real.pi_pos
  have hI2 := I2_nonneg
  set C1 := C * T ^ (-(1 / 2 : ℝ)) with hC1d
  set C2 := CA * N ^ (-(6 : ℝ)) with hC2d
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have hA8N : A ^ 8 ≤ N := (pow_le_pow_right₀ hA (by norm_num)).trans hA9
  have hA4N : A ^ 4 ≤ N := (pow_le_pow_right₀ hA (by norm_num)).trans hA8N
  have hAN : A ≤ N := (le_self_pow₀ hA (by norm_num : (9 : ℕ) ≠ 0)).trans hA9
  obtain ⟨h2Q, hs4, hQsq⟩ := t3_sizes N A Q' T s hA hN hs hQ' hT hQ
  have hQ0 : 0 ≤ Q' := by linarith
  have hQs1 : ∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ 2 * Q' ∧ Nat.Coprime q 1 := fun q hq =>
    ⟨(hQs q hq).1, (hQs q hq).2.1, Nat.coprime_one_right q⟩
  -- Step A
  have hA1 : ∑ q ∈ Qs, ∑ g ∈ s.divisors, (1 / (q.totient : ℝ)) * W2 s g *
        ∑ d ∈ Icc 1 ⌊A ^ 4⌋₊, ‖TII u0 ⌊2 * N⌋₊ g d (Fq N η β L U q) (fun _ => 1)‖
      = ∑ g ∈ s.divisors, W2 s g * ∑ d ∈ Icc 1 ⌊A ^ 4⌋₊,
          ∑ q ∈ Qs, (1 / (q.totient : ℝ)) * ‖TII u0 ⌊2 * N⌋₊ g d (Fq N η β L U q) (fun _ => 1)‖ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hA1]
  set Hp : ℝ := 9 * Lg ^ 2 * (Ba * (2 * Q' * (1 : ℕ) * (C2 * I2 * (2 * N) / (2 * Real.pi))))
    with hHp
  set K1 : ℝ := 9 * Lg ^ 2 * (Ba * (C1 / (2 * Real.pi) * Wt0 * CLS)) with hK1
  have hK10 : 0 ≤ K1 := by positivity
  have hHp0 : 0 ≤ Hp := by positivity
  -- Step B
  have hB : ∀ g ∈ s.divisors, ∀ d ∈ Icc 1 ⌊A ^ 4⌋₊,
      ∑ q ∈ Qs, (1 / (q.totient : ℝ)) * ‖TII u0 ⌊2 * N⌋₊ g d (Fq N η β L U q) (fun _ => 1)‖
        ≤ K1 * ((4 + 48 * Lg * Real.sqrt T1 / A ^ 2) * (N / g) * (1 / (d : ℝ))
            + 16 * Q' * T1 * Real.sqrt (2 * N)) + Hp := by
    intro g hg d hd
    have hgs := Nat.dvd_of_mem_divisors hg
    have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgs (by omega)
    have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
    have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hdA : (d : ℝ) ≤ A ^ 4 :=
      (by exact_mod_cast (Finset.mem_Icc.1 hd).2 : (d : ℝ) ≤ ⌊A ^ 4⌋₊).trans
        (Nat.floor_le (by positivity))
    have hgdN : ((g * d : ℕ) : ℝ) ≤ N := by
      push_cast
      have hgs' : (g : ℝ) ≤ s := by exact_mod_cast Nat.le_of_dvd (by omega) hgs
      calc (g : ℝ) * d ≤ s * A ^ 4 := mul_le_mul hgs' hdA hd0.le hs0.le
        _ ≤ N := hsA4
    -- single term ≤ full sum
    have hsingle : ∀ q ∈ Qs, (1 / (q.totient : ℝ)) *
        ‖TII u0 ⌊2 * N⌋₊ g d (Fq N η β L U q) (fun _ => 1)‖
        ≤ (fun q => 1 / (Nat.totient q : ℝ)) q * ∑ χ : DirichletCharacter ℂ q,
          ∑ ψ : DirichletCharacter ℂ 1, (if Nat.Coprime χ.conductor 1 then
            ‖TII u0 ⌊2 * N⌋₊ g d (Fq N η β L U q) (lamPair χ ψ)‖ else 0) := by
      intro q hq
      have hq' : NeZero q := ⟨by have := (hQs q hq).1; omega⟩
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hf : ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ 1), 0 ≤
          (if Nat.Coprime χ.conductor 1 then
            ‖TII u0 ⌊2 * N⌋₊ g d (Fq N η β L U q) (lamPair χ ψ)‖ else 0) := fun χ ψ => by
        split_ifs <;> positivity
      refine le_trans ?_ (Finset.single_le_sum (fun χ _ => Finset.sum_nonneg fun ψ _ => hf χ ψ)
        (Finset.mem_univ (1 : DirichletCharacter ℂ q)))
      refine le_trans ?_ (Finset.single_le_sum (fun ψ _ => hf 1 ψ)
        (Finset.mem_univ (1 : DirichletCharacter ℂ 1)))
      rw [if_pos (Nat.coprime_one_right _), lamPair_one_one_mod1]
    refine (Finset.sum_le_sum hsingle).trans ?_
    have h1 := tII_apply CLS hCLS hLS N η β L U Q' (by linarith) hQ' 1 le_rfl Qs hQs1 hLU
      (fun q => 1 / (Nat.totient q : ℝ)) (fun q => by positivity) 1 Wt0 hWt00
      (fun r hr _ => hK2 r hr) Ftq C1 C2 T1 hT1 hC10 hC20 hMD u0 hu0 Ba hBa hBa' g d hg1 hd1 hgdN
    set N' := N / ((g * d : ℕ) : ℝ) with hN'd
    have hgd1 : (1 : ℝ) ≤ ((g * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hg1 hd1
    have hN'1 : 1 ≤ N' := by rw [hN'd, le_div_iff₀ (by linarith)]; linarith
    have hN'N : N' ≤ N := div_le_self hN0.le hgd1
    have hN'e : N' = (N / g) * (1 / (d : ℝ)) := by rw [hN'd]; push_cast; field_simp
    set Wsum := ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * Nat.totient q with hWsum
    have hWsum0 : 0 ≤ Wsum := Finset.sum_nonneg fun q _ => by positivity
    have hWsumle : Wsum ≤ 2 * Q' := by
      have : Wsum ≤ Qs.card := by
        rw [hWsum]
        calc ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * Nat.totient q ≤ ∑ q ∈ Qs, (1 : ℝ) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hq1 := (hQs q hq).1
              have : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq1
              rw [one_div_mul_cancel this.ne']
          _ = Qs.card := by simp
      linarith
    have h2 := tII_simp Ba C1 Wt0 CLS T1 Q' N N' A Wsum C2 1 u0 hBa.le hC10 hWt00 hCLS.le
      (by linarith) hWsum0 hC20 hN hN'1 hN'N hQ' h2Q hA hu0ge
    refine (h1.trans h2).trans ?_
    have hsT1 : Real.sqrt (((1 : ℕ) : ℝ) * T1) = Real.sqrt T1 := by simp
    rw [hsT1, ← hLgd]
    have h3 : Real.sqrt (2 * N') ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt (by linarith)
    have hfirst : 4 * N' + 48 * Lg * Real.sqrt T1 * (N' / A ^ 2)
          + 16 * Q' * (((1 : ℕ) : ℝ) * T1) * Real.sqrt (2 * N')
        ≤ (4 + 48 * Lg * Real.sqrt T1 / A ^ 2) * (N / g) * (1 / (d : ℝ))
          + 16 * Q' * T1 * Real.sqrt (2 * N) := by
      rw [hN'e]
      have e : 4 * (N / g * (1 / (d : ℝ))) + 48 * Lg * Real.sqrt T1 * (N / g * (1 / (d : ℝ)) / A ^ 2)
          = (4 + 48 * Lg * Real.sqrt T1 / A ^ 2) * (N / g) * (1 / (d : ℝ)) := by ring
      rw [e, Nat.cast_one, one_mul]
      rw [← hN'e]
      have h4 : 0 ≤ 16 * Q' * T1 := by positivity
      gcongr
    have hsec : Wsum * ((1 : ℕ).totient : ℝ) * (C2 * I2 * (2 * N) / (2 * Real.pi))
        ≤ 2 * Q' * (1 : ℕ) * (C2 * I2 * (2 * N) / (2 * Real.pi)) := by
      simp only [Nat.totient_one, Nat.cast_one, mul_one]
      have h0 : 0 ≤ C2 * I2 * (2 * N) / (2 * Real.pi) := by positivity
      gcongr
    calc 9 * Lg ^ 2 * (Ba * (C1 / (2 * Real.pi) * Wt0 * CLS *
            (4 * N' + 48 * Lg * Real.sqrt T1 * (N' / A ^ 2)
              + 16 * Q' * (((1 : ℕ) : ℝ) * T1) * Real.sqrt (2 * N'))
          + Wsum * ((1 : ℕ).totient : ℝ) * (C2 * I2 * (2 * N) / (2 * Real.pi))))
        ≤ 9 * Lg ^ 2 * (Ba * (C1 / (2 * Real.pi) * Wt0 * CLS *
            ((4 + 48 * Lg * Real.sqrt T1 / A ^ 2) * (N / g) * (1 / (d : ℝ))
              + 16 * Q' * T1 * Real.sqrt (2 * N))
          + 2 * Q' * (1 : ℕ) * (C2 * I2 * (2 * N) / (2 * Real.pi)))) := by gcongr
      _ = K1 * ((4 + 48 * Lg * Real.sqrt T1 / A ^ 2) * (N / g) * (1 / (d : ℝ))
            + 16 * Q' * T1 * Real.sqrt (2 * N)) + Hp := by
          rw [hK1, hHp]; ring
  -- Step C
  have hharm := harmonic_le_two_log A N hA hA4N (by linarith)
  have hcntA : ((Icc 1 ⌊A ^ 4⌋₊).card : ℝ) ≤ A ^ 4 := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
  have hCd : ∀ g ∈ s.divisors, ∑ d ∈ Icc 1 ⌊A ^ 4⌋₊,
      ∑ q ∈ Qs, (1 / (q.totient : ℝ)) * ‖TII u0 ⌊2 * N⌋₊ g d (Fq N η β L U q) (fun _ => 1)‖
        ≤ K1 * ((4 + 48 * Lg * Real.sqrt T1 / A ^ 2) * (N / g) * (2 * Lg)
            + A ^ 4 * (16 * Q' * T1 * Real.sqrt (2 * N))) + A ^ 4 * Hp := by
    intro g hg
    refine (Finset.sum_le_sum (hB g hg)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hc : 0 ≤ (4 + 48 * Lg * Real.sqrt T1 / A ^ 2) * (N / g) := by positivity
    have h5 : 0 ≤ 16 * Q' * T1 * Real.sqrt (2 * N) := by positivity
    gcongr
  -- Step D
  have hD : ∑ g ∈ s.divisors, W2 s g * ∑ d ∈ Icc 1 ⌊A ^ 4⌋₊,
      ∑ q ∈ Qs, (1 / (q.totient : ℝ)) * ‖TII u0 ⌊2 * N⌋₊ g d (Fq N η β L U q) (fun _ => 1)‖
      ≤ ∑ g ∈ s.divisors, W2 s g * (K1 * ((4 + 48 * Lg * Real.sqrt T1 / A ^ 2) * (N / g) * (2 * Lg)
            + A ^ 4 * (16 * Q' * T1 * Real.sqrt (2 * N))) + A ^ 4 * Hp) :=
    Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hCd g hg) (W2_nonneg s g)
  refine hD.trans ?_
  have hpt : ∀ g ∈ s.divisors, W2 s g * (K1 * ((4 + 48 * Lg * Real.sqrt T1 / A ^ 2) * (N / g)
        * (2 * Lg) + A ^ 4 * (16 * Q' * T1 * Real.sqrt (2 * N))) + A ^ 4 * Hp)
      = K1 * ((4 + 48 * Lg * Real.sqrt T1 / A ^ 2) * N * (2 * Lg) * (W2 s g * (1 / (g : ℝ)))
          + A ^ 4 * (16 * Q' * T1 * Real.sqrt (2 * N)) * W2 s g) + A ^ 4 * Hp * W2 s g := by
    intro g _; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have S1 := sum_W2_div_le s hs
  have S4 := sum_W2_le s hs
  have hsq0 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hstep : K1 * ((4 + 48 * Lg * Real.sqrt T1 / A ^ 2) * N * (2 * Lg) *
          ∑ g ∈ s.divisors, W2 s g * (1 / (g : ℝ))
        + A ^ 4 * (16 * Q' * T1 * Real.sqrt (2 * N)) * ∑ g ∈ s.divisors, W2 s g)
        + A ^ 4 * Hp * ∑ g ∈ s.divisors, W2 s g
      ≤ K1 * ((4 + 48 * Lg * Real.sqrt T1 / A ^ 2) * N * (2 * Lg) * (τ ^ 2 / Real.sqrt s)
        + A ^ 4 * (16 * Q' * T1 * Real.sqrt (2 * N)) * τ ^ 2) + A ^ 4 * Hp * τ ^ 2 := by
    have h1 : 0 ≤ (4 + 48 * Lg * Real.sqrt T1 / A ^ 2) * N * (2 * Lg) := by positivity
    have h2 : 0 ≤ A ^ 4 * (16 * Q' * T1 * Real.sqrt (2 * N)) := by positivity
    have h3 : 0 ≤ A ^ 4 * Hp := by positivity
    gcongr
  refine hstep.trans ?_
  -- Step E
  have hC1sq : C1 * Real.sqrt T1 ≤ Real.sqrt (8 * Real.pi) * A * C :=
    C1_sqrtT1 C A T T1 hC (by linarith) hT0 (by linarith) hT1T
  have hC1T1 : C1 * T1 ≤ 8 * Real.pi * A ^ 2 * Real.sqrt T * C := C1_T1 C A T T1 hC hT0 hT1T
  have hC1s : C1 * (N / Real.sqrt s) = C * (N / Real.sqrt (s * T)) := by
    rw [hC1d, rpow_neg_half_eq hT0, Real.sqrt_mul hs0.le]
    field_simp
  set P1 := N / Real.sqrt (s * T) with hP1
  set P2 := N / A with hP2
  have hP10 : 0 ≤ P1 := by positivity
  have hP20 : 0 ≤ P2 := by positivity
  have hA0 : 0 < A := by linarith
  have hsqs1 : 1 ≤ Real.sqrt s := by rw [Real.one_le_sqrt]; exact hs1
  have p1 : C1 * (4 * N * (2 * Lg) * (τ ^ 2 / Real.sqrt s)) = 8 * Lg * C * τ ^ 2 * P1 := by
    have : C1 * (4 * N * (2 * Lg) * (τ ^ 2 / Real.sqrt s))
        = 8 * Lg * τ ^ 2 * (C1 * (N / Real.sqrt s)) := by ring
    rw [this, hC1s]; ring
  have p2 : C1 * (48 * Lg * Real.sqrt T1 / A ^ 2 * N * (2 * Lg) * (τ ^ 2 / Real.sqrt s))
      ≤ 96 * Real.sqrt (8 * Real.pi) * C * Lg ^ 2 * τ ^ 2 * P2 := by
    have : C1 * (48 * Lg * Real.sqrt T1 / A ^ 2 * N * (2 * Lg) * (τ ^ 2 / Real.sqrt s))
        = 96 * Lg ^ 2 * τ ^ 2 * (N / A ^ 2) * (1 / Real.sqrt s) * (C1 * Real.sqrt T1) := by ring
    rw [this]
    have h1s : 1 / Real.sqrt s ≤ 1 := by rw [div_le_one hsq0]; exact hsqs1
    calc 96 * Lg ^ 2 * τ ^ 2 * (N / A ^ 2) * (1 / Real.sqrt s) * (C1 * Real.sqrt T1)
        ≤ 96 * Lg ^ 2 * τ ^ 2 * (N / A ^ 2) * 1 * (Real.sqrt (8 * Real.pi) * A * C) := by
          gcongr
      _ = 96 * Real.sqrt (8 * Real.pi) * C * Lg ^ 2 * τ ^ 2 * P2 := by
          rw [hP2]; field_simp
  have p3 : C1 * (A ^ 4 * (16 * Q' * T1 * Real.sqrt (2 * N)) * τ ^ 2)
      ≤ 128 * Real.sqrt 2 * Real.pi * C * τ ^ 2 * P2 := by
    have : C1 * (A ^ 4 * (16 * Q' * T1 * Real.sqrt (2 * N)) * τ ^ 2)
        = 16 * A ^ 4 * Q' * τ ^ 2 * Real.sqrt (2 * N) * (C1 * T1) := by ring
    rw [this]
    have hsN : Real.sqrt (2 * N) = Real.sqrt 2 * Real.sqrt N := Real.sqrt_mul (by norm_num) _
    have hNN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
    have hQT : Q' * Real.sqrt T ≤ Real.sqrt N / A ^ 8 := by
      refine le_trans ?_ hQsq
      have : Q' * Real.sqrt T ≤ Q' * Real.sqrt s * Real.sqrt T := by
        have : 0 ≤ Q' * Real.sqrt T := by positivity
        nlinarith
      exact this
    calc 16 * A ^ 4 * Q' * τ ^ 2 * Real.sqrt (2 * N) * (C1 * T1)
        ≤ 16 * A ^ 4 * Q' * τ ^ 2 * Real.sqrt (2 * N) * (8 * Real.pi * A ^ 2 * Real.sqrt T * C) := by
          gcongr
      _ = 128 * Real.sqrt 2 * Real.pi * C * τ ^ 2 * A ^ 6 * (Q' * Real.sqrt T) * Real.sqrt N := by
          rw [hsN]; ring
      _ ≤ 128 * Real.sqrt 2 * Real.pi * C * τ ^ 2 * A ^ 6 * (Real.sqrt N / A ^ 8) *
            Real.sqrt N := by gcongr
      _ = 128 * Real.sqrt 2 * Real.pi * C * τ ^ 2 * (N / A ^ 2) := by
          rw [show 128 * Real.sqrt 2 * Real.pi * C * τ ^ 2 * A ^ 6 * (Real.sqrt N / A ^ 8) *
            Real.sqrt N = 128 * Real.sqrt 2 * Real.pi * C * τ ^ 2 * (A ^ 6 *
              (Real.sqrt N * Real.sqrt N) / A ^ 8) by ring, hNN]
          have e8 : A ^ 8 = A ^ 6 * A ^ 2 := by ring
          rw [e8, mul_div_mul_left _ _ (by positivity)]
      _ ≤ 128 * Real.sqrt 2 * Real.pi * C * τ ^ 2 * P2 := by
          rw [hP2]; gcongr; exact le_self_pow₀ hA (by norm_num)
  have p4 : A ^ 4 * Hp * τ ^ 2 ≤ 9 * Lg ^ 2 * Ba * τ ^ 2 * (CA * I2 * P2) := by
    have hQs4 : 2 * Q' * ((1 : ℕ) : ℝ) ≤ 4 * N := by rw [Nat.cast_one, mul_one]; exact h2Q
    have ht := tiny_tail CA N A Q' (A ^ 4) 1 hCA hN hA hAN (by positivity) hA4N hQs4 hQ0
    rw [hHp]
    have e : A ^ 4 * (9 * Lg ^ 2 * (Ba * (2 * Q' * ((1 : ℕ) : ℝ) * (C2 * I2 * (2 * N) /
        (2 * Real.pi))))) * τ ^ 2 = 9 * Lg ^ 2 * Ba * τ ^ 2 * (A ^ 4 * (2 * Q' * ((1 : ℕ) : ℝ) *
          (CA * N ^ (-(6 : ℝ)) * I2 * (2 * N) / (2 * Real.pi)))) := by rw [hC2d]; ring
    rw [e]
    gcongr
  have hbig : 0 ≤ 9 * Lg ^ 2 * (Ba * (Wt0 * CLS / (2 * Real.pi))) := by positivity
  calc K1 * ((4 + 48 * Lg * Real.sqrt T1 / A ^ 2) * N * (2 * Lg) * (τ ^ 2 / Real.sqrt s)
        + A ^ 4 * (16 * Q' * T1 * Real.sqrt (2 * N)) * τ ^ 2) + A ^ 4 * Hp * τ ^ 2
      = 9 * Lg ^ 2 * (Ba * (Wt0 * CLS / (2 * Real.pi))) *
          (C1 * (4 * N * (2 * Lg) * (τ ^ 2 / Real.sqrt s))
            + C1 * (48 * Lg * Real.sqrt T1 / A ^ 2 * N * (2 * Lg) * (τ ^ 2 / Real.sqrt s))
            + C1 * (A ^ 4 * (16 * Q' * T1 * Real.sqrt (2 * N)) * τ ^ 2))
        + A ^ 4 * Hp * τ ^ 2 := by rw [hK1]; ring
    _ ≤ 9 * Lg ^ 2 * (Ba * (Wt0 * CLS / (2 * Real.pi))) *
          (8 * Lg * C * τ ^ 2 * P1 + 96 * Real.sqrt (8 * Real.pi) * C * Lg ^ 2 * τ ^ 2 * P2
            + 128 * Real.sqrt 2 * Real.pi * C * τ ^ 2 * P2)
        + 9 * Lg ^ 2 * Ba * τ ^ 2 * (CA * I2 * P2) := by
          rw [p1]; gcongr
    _ ≤ 9 * Lg ^ 2 * Ba * τ ^ 2 *
          (Wt0 * CLS / (2 * Real.pi) * C * KII * Lg ^ 2 + CA * I2) * (P1 + P2) := by
          have hc0 : 0 ≤ 9 * Lg ^ 2 * (Ba * (Wt0 * CLS / (2 * Real.pi))) * (C * τ ^ 2) := by
            positivity
          have hLL : Lg ≤ Lg ^ 2 := le_self_pow₀ hLg (by norm_num)
          have hK : 8 * Lg ≤ KII * Lg ^ 2 := by
            unfold KII
            have h8 : 0 ≤ Real.sqrt (8 * Real.pi) * Lg ^ 2 := by positivity
            have h2 : 0 ≤ Real.sqrt 2 * Real.pi * Lg ^ 2 := by positivity
            linear_combination 8 * hLL + 96 * h8 + 128 * h2
          have hK' : 96 * Real.sqrt (8 * Real.pi) * Lg ^ 2 + 128 * Real.sqrt 2 * Real.pi
              ≤ KII * Lg ^ 2 := by
            unfold KII
            have hL2 : 1 ≤ Lg ^ 2 := one_le_pow₀ hLg
            have h2 : 0 ≤ Real.sqrt 2 * Real.pi := by positivity
            have hy : Real.sqrt 2 * Real.pi * 1 ≤ Real.sqrt 2 * Real.pi * Lg ^ 2 :=
              mul_le_mul_of_nonneg_left hL2 h2
            linear_combination 8 * hL2 + 128 * hy
          have h1 : 8 * Lg * P1 + (96 * Real.sqrt (8 * Real.pi) * Lg ^ 2
              + 128 * Real.sqrt 2 * Real.pi) * P2 ≤ KII * Lg ^ 2 * (P1 + P2) := by
            linear_combination mul_le_mul_of_nonneg_right hK hP10 +
              mul_le_mul_of_nonneg_right hK' hP20
          have h2 := mul_le_mul_of_nonneg_left h1 hc0
          have hCAP : 0 ≤ 9 * Lg ^ 2 * Ba * τ ^ 2 * (CA * I2) * P1 := by positivity
          linear_combination h2 + hCAP

end CoreMu

end DigitSums.H1.SH
