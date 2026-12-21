import DigitSums.H4P.SpecD5.S3_Arc3

/-!
# Q13168: eq:arc-iii helpers: norm bound of `Mvec`, smallness of `η`, fibre spacing.
-/

open Finset
open H4P.SpecHL H4P.SpecD5 H4P.SpecD5.LMS

namespace H4P.SpecD5.LMS.S3

lemma Mvec_norm_le (X : ℝ) (U : ℕ) (ϑ : ℝ) (hU : 16 ≤ U) (hUX : (U : ℝ) ≤ X) (hX : 1 ≤ X)
    (hex : ∃ p : ℕ × ℤ, MajP U ϑ p) :
    ‖Mvec X U ϑ‖ ≤ Real.sqrt (6 * X) * (1 / (Nat.totient (Classical.choose hex).1 : ℝ)) *
      Bf U (ϑ - ((Classical.choose hex).2 : ℝ) / (Classical.choose hex).1) := by
  have h := Mvec_sq_le X U ϑ hU hUX hX hex
  have hnn : 0 ≤ Real.sqrt (6 * X) * (1 / (Nat.totient (Classical.choose hex).1 : ℝ)) *
      Bf U (ϑ - ((Classical.choose hex).2 : ℝ) / (Classical.choose hex).1) := by
    have := Bf_nonneg U (ϑ - ((Classical.choose hex).2 : ℝ) / (Classical.choose hex).1)
    positivity
  have e : (Real.sqrt (6 * X) * (1 / (Nat.totient (Classical.choose hex).1 : ℝ)) *
      Bf U (ϑ - ((Classical.choose hex).2 : ℝ) / (Classical.choose hex).1)) ^ 2 =
      6 * X * (1 / (Nat.totient (Classical.choose hex).1 : ℝ)) ^ 2 *
      Bf U (ϑ - ((Classical.choose hex).2 : ℝ) / (Classical.choose hex).1) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
  rw [← e] at h
  exact le_of_sq_le_sq h hnn |>.trans_eq rfl

/-- `|η| ≤ 1/(2 M²)` with `M = 2^{i+1}` when `2^i ≤ q`, `q⁴ ≤ U`, `U ≥ 4096`. -/
lemma eta_small (U : ℕ) (hU : 4096 ≤ U) (ϑ : ℝ) (p : ℕ × ℤ) (hp : MajP U ϑ p) (i : ℕ)
    (hi : 2 ^ i ≤ p.1) :
    |ϑ - (p.2 : ℝ) / p.1| ≤ 1 / (2 * ((2 : ℝ) ^ (i + 1)) ^ 2) := by
  obtain ⟨hq1, hq4, _, hη⟩ := hp
  set η := |ϑ - (p.2 : ℝ) / p.1| with hη0
  have hη0' : 0 ≤ η := abs_nonneg _
  have hU' : (4096 : ℝ) ≤ U := by exact_mod_cast hU
  have hi' : ((2 : ℝ) ^ i) ≤ p.1 := by exact_mod_cast hi
  set M : ℝ := (2 : ℝ) ^ (i + 1) with hM
  have hM2 : M ^ 2 = 4 * ((2 : ℝ) ^ i) ^ 2 := by rw [hM, pow_succ]; ring
  have hM2q : M ^ 2 ≤ 4 * (p.1 : ℝ) ^ 2 := by
    rw [hM2]; have := pow_le_pow_left₀ (by positivity) hi' 2; linarith
  have hq8 : ((p.1 : ℝ) ^ 2) ^ 4 ≤ (U : ℝ) ^ 2 := by
    have : ((p.1 : ℝ) ^ 2) ^ 4 = ((p.1 : ℝ) ^ 4) ^ 2 := by ring
    rw [this]; exact pow_le_pow_left₀ (by positivity) hq4 2
  have hMpos : 0 < M := by positivity
  by_contra hcon
  push_neg at hcon
  have h1 : 1 < 2 * M ^ 2 * η := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * M ^ 2)).mp hcon
    linarith
  have h2 : 1 < (2 * M ^ 2 * η) ^ 4 := by
    have := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
    simpa using this
  have h3 : (2 * M ^ 2 * η) ^ 4 = 16 * (M ^ 2) ^ 4 * η ^ 4 := by ring
  have h4 : (M ^ 2) ^ 4 ≤ (4 * (p.1 : ℝ) ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) hM2q 4
  have h5 : (4 * (p.1 : ℝ) ^ 2) ^ 4 = 256 * ((p.1 : ℝ) ^ 2) ^ 4 := by ring
  have hη4 : 0 ≤ η ^ 4 := by positivity
  have h6 : 16 * (M ^ 2) ^ 4 * η ^ 4 ≤ 16 * 256 * (U : ℝ) ^ 2 * η ^ 4 := by
    have : (M ^ 2) ^ 4 ≤ 256 * (U : ℝ) ^ 2 := by rw [h5] at h4; nlinarith
    nlinarith
  have h7 : 16 * 256 * (U : ℝ) ^ 2 * η ^ 4 ≤ (U : ℝ) ^ 3 * η ^ 4 := by
    have : 16 * 256 * (U : ℝ) ^ 2 ≤ (U : ℝ) ^ 3 := by nlinarith [sq_nonneg (U : ℝ)]
    exact mul_le_mul_of_nonneg_right this hη4
  nlinarith

lemma fibre_spacing (Q U : ℕ) (θ : ℝ) (hQ : 0 < Q) (hU : 16 ≤ U) (H : Finset ℕ) (P : ℕ → ℕ × ℤ)
    (hMaj : ∀ h ∈ H, h < Q ∧ MajP U (θ + (h : ℝ) / Q) (P h)) (h0 : ℕ) :
    ∑ h' ∈ H.filter (fun h' => ((P h').1, (P h').2 % ((P h').1 : ℤ)) =
        ((P h0).1, (P h0).2 % ((P h0).1 : ℤ))),
      Bf U (θ + (h' : ℝ) / Q - ((P h').2 : ℝ) / (P h').1) ≤ 2 * U + Q * (1 + Real.log (Q + 1)) := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  refine spacing_sum1 _ (fun h' : ℕ => θ + (h' : ℝ) / Q - ((P h').2 : ℝ) / (P h').1)
    (fun h' : ℕ => Bf U (θ + (h' : ℝ) / Q - ((P h').2 : ℝ) / (P h').1)) Q hQ (U : ℝ)
    (Nat.cast_nonneg _) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    have := (majP_bounds U hU _ _ (hMaj h (mem_filter.mp hh).1).2).2
    linarith
  · intro h _; exact Bf_nonneg _ _
  · intro h _; exact Bf_le_U _ _
  · intro h _ hpos; exact Bf_le_inv _ _ hpos
  · intro h hh h' hh' hne
    obtain ⟨hh1, hk⟩ := mem_filter.mp hh
    obtain ⟨hh1', hk'⟩ := mem_filter.mp hh'
    have hk2 := hk.trans hk'.symm
    have hqq : (P h).1 = (P h').1 := (Prod.mk.inj hk2).1
    have hmod : (P h).2 % ((P h).1 : ℤ) = (P h').2 % ((P h').1 : ℤ) := (Prod.mk.inj hk2).2
    have hq1 := (hMaj h hh1).2.1
    have hqz : ((P h).1 : ℤ) ≠ 0 := by exact_mod_cast (by omega : (P h).1 ≠ 0)
    rw [← hqq] at hmod
    have hdvd : ((P h).1 : ℤ) ∣ (P h).2 - (P h').2 :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
    obtain ⟨m, hm⟩ := hdvd
    have hlt := (hMaj h hh1).1
    have hlt' := (hMaj h' hh1').1
    have hnum : (((h : ℤ) - h') - m * Q : ℤ) ≠ 0 := by
      intro h0
      have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ
      have : (h : ℤ) - h' = m * Q := by linarith
      by_cases hm0 : m = 0
      · apply hne; subst hm0; omega
      · rcases lt_or_gt_of_ne hm0 with hneg | hpos
        · nlinarith
        · nlinarith
    have e : θ + (h : ℝ) / Q - ((P h).2 : ℝ) / (P h).1 -
        (θ + (h' : ℝ) / Q - ((P h').2 : ℝ) / (P h').1) = ((((h : ℤ) - h') - m * Q : ℤ) : ℝ) / Q := by
      have hq0 : ((P h).1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : (P h).1 ≠ 0)
      have hmR : ((P h).2 : ℝ) - (P h').2 = ((P h).1 : ℝ) * m := by exact_mod_cast hm
      rw [← hqq] 
      push_cast
      field_simp
      linear_combination (-(Q : ℝ)) * hmR
    rw [e, abs_div, abs_of_pos hQr]
    apply div_le_div_of_nonneg_right _ hQr.le
    have h1 := Int.one_le_abs hnum
    have : (1 : ℝ) ≤ |((((h : ℤ) - h') - m * Q : ℤ) : ℝ)| := by exact_mod_cast h1
    exact this

lemma bpow_ratio (b : ℕ) (hb : 2 ≤ b) (κ : ℝ) (L1 L : ℕ) (h : L1 ≤ L) :
    (b : ℝ) ^ (-(κ * ((L - L1 : ℕ) : ℝ))) = (((b : ℝ) ^ L1) / ((b : ℝ) ^ L)) ^ κ := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have e : ((b : ℝ) ^ L1) / ((b : ℝ) ^ L) = (b : ℝ) ^ (-((L - L1 : ℕ) : ℝ)) := by
    rw [Real.rpow_neg hb0.le, Real.rpow_natCast, show L = L1 + (L - L1) by omega, pow_add]
    simp
    field_simp
  rw [e, ← Real.rpow_mul hb0.le]
  congr 1; ring

lemma inv_totient_le_dyadic (q i : ℕ) (hq : 1 ≤ q) (h1 : 2 ^ i ≤ q) (h2 : q < 2 ^ (i + 1)) :
    1 / (Nat.totient q : ℝ) ≤ ((i : ℝ) + 1) / (2 : ℝ) ^ i := by
  have hlog : Nat.log 2 q = i := Nat.log_eq_of_pow_le_of_lt_pow h1 h2
  have h := totient_mul_log_ge q hq
  rw [hlog] at h
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hq' : ((2 : ℝ) ^ i) ≤ q := by exact_mod_cast h1
  rw [div_le_div_iff₀ hφ (by positivity)]
  nlinarith

lemma range_term (b : ℕ) (hb : 2 ≤ b) (γ p ω CH κ Cκ : ℝ) (hp1 : 1 < p) (hp2 : p < 2)
    (hω0 : 0 ≤ ω) (hω1 : ω < (2 - p) / 4)
    (hF : ∀ k : ℕ, 1 ≤ k → ∀ y : ℝ, Fk b γ p k y ≤ CH * (b : ℝ) ^ (ω * k)) (hκ : 0 < κ)
    (hsup : ∀ (i₀ k : ℕ) (x : ℝ), ‖∏ i ∈ Finset.Ico i₀ (i₀ + k), phiB b (γ - (b : ℝ) ^ i * x)‖ ≤
        Cκ * (b : ℝ) ^ (-(κ * k))) (hCκ : 0 < Cκ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : ℝ) (U L Q : ℕ) (θ : ℝ) (i : ℕ) (H : Finset ℕ) (P : ℕ → ℕ × ℤ),
      Q = b ^ L → 2 ≤ X → 4096 ≤ U → 16 * b ^ 2 ≤ U → (U : ℝ) ≤ X → U ≤ Q →
      (∀ h ∈ H, h < Q ∧ MajP U (θ + (h : ℝ) / Q) (P h)) →
      (∀ h ∈ H, 2 ^ i ≤ (P h).1 ∧ (P h).1 < 2 ^ (i + 1)) →
      (∀ h ∈ H, ‖Mvec X U (θ + (h : ℝ) / Q)‖ ≤ Real.sqrt (6 * X) *
          (1 / (Nat.totient (P h).1 : ℝ)) * Bf U (θ + (h : ℝ) / Q - ((P h).2 : ℝ) / (P h).1)) →
      ∑ h ∈ H, ‖chat b γ L ((h : ℝ) / Q)‖ * ‖Mvec X U (θ + (h : ℝ) / Q)‖ ≤
        C * Real.sqrt (6 * X) * ((i : ℝ) + 1) * (2 * U + Q * (1 + Real.log (Q + 1))) *
          (Q : ℝ) ^ (-(κ / 2)) := by
  classical
  have hω2 : ω ≤ 1 := by linarith
  obtain ⟨A, hA0, hA⟩ := range_sum b hb γ p ω CH (by linarith) hω2 hF
  refine ⟨Cκ * (2 * (4 * (b : ℝ)) ^ κ * A ^ (1 / p)), by positivity, ?_⟩
  intro X U L Q θ i H P hQL hX hU hUb hUX hUQ hMaj hi hMb
  set S : ℝ := 2 * U + Q * (1 + Real.log (Q + 1)) with hS
  have hQ0 : 0 < Q := by omega
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ0
  have hSnn : 0 ≤ S := by
    have : 0 ≤ Real.log ((Q : ℝ) + 1) := Real.log_nonneg (by linarith)
    rw [hS]; positivity
  rcases H.eq_empty_or_nonempty with hH | ⟨h0, hh0⟩
  · subst hH; simp; positivity
  -- parameters
  set M : ℕ := 2 ^ (i + 1) with hM
  have hM2 : 2 ≤ M := by
    rw [hM]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hb1 : 1 < b := by omega
  have hN2 : 2 ≤ M ^ 2 := by nlinarith
  set L1 : ℕ := Nat.clog b (M ^ 2) with hL1
  have hL1pos : 1 ≤ L1 := Nat.clog_pos hb1 hN2
  have hNle : M ^ 2 ≤ b ^ L1 := Nat.le_pow_clog hb1 _
  have hlt : b ^ (L1 - 1) < M ^ 2 := by simpa using Nat.pow_pred_clog_lt_self b (by omega)
  have hbN : b ^ L1 ≤ b * M ^ 2 := by
    have : b ^ L1 = b * b ^ (L1 - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; exact Nat.mul_le_mul_left _ hlt.le
  -- data at h0
  obtain ⟨hh0Q, hh0Maj⟩ := hMaj h0 hh0
  obtain ⟨hi1, hi2⟩ := hi h0 hh0
  have hq4 : ((P h0).1 : ℝ) ^ 4 ≤ U := hh0Maj.2.1
  have hq4n : (P h0).1 ^ 4 ≤ U := by exact_mod_cast hq4
  have hMq : M ^ 2 ≤ 4 * (P h0).1 ^ 2 := by
    have e : M ^ 2 = 4 * (2 ^ i) ^ 2 := by rw [hM, pow_succ]; ring
    have : (2 ^ i) ^ 2 ≤ (P h0).1 ^ 2 := Nat.pow_le_pow_left hi1 2
    omega
  have hbMU : b * M ^ 2 ≤ U := by
    have h1 : (b * M ^ 2) ^ 2 ≤ U ^ 2 := by
      calc (b * M ^ 2) ^ 2 ≤ (b * (4 * (P h0).1 ^ 2)) ^ 2 :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hMq) 2
        _ = 16 * b ^ 2 * (P h0).1 ^ 4 := by ring
        _ ≤ U * U := by
            calc 16 * b ^ 2 * (P h0).1 ^ 4 ≤ U * (P h0).1 ^ 4 := Nat.mul_le_mul_right _ hUb
              _ ≤ U * U := Nat.mul_le_mul_left _ hq4n
        _ = U ^ 2 := by ring
    exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h1
  have hL1L : L1 ≤ L := by
    have : b ^ L1 ≤ b ^ L := by rw [← hQL]; exact hbN.trans (hbMU.trans hUQ)
    exact (Nat.pow_le_pow_iff_right hb1).1 this
  have hM4 : ((M : ℝ)) ^ 4 ≤ 16 * (Q : ℝ) := by
    have : M ^ 4 ≤ 16 * Q := by
      have h1 : M ^ 4 = (M ^ 2) ^ 2 := by ring
      rw [h1]
      calc (M ^ 2) ^ 2 ≤ (4 * (P h0).1 ^ 2) ^ 2 := Nat.pow_le_pow_left hMq 2
        _ = 16 * (P h0).1 ^ 4 := by ring
        _ ≤ 16 * Q := Nat.mul_le_mul_left _ (hq4n.trans hUQ)
    exact_mod_cast this
  -- sampling bound
  have hsamp := hA Q θ H P (fun h => Bf U (θ + (h : ℝ) / Q - ((P h).2 : ℝ) / (P h).1)) M L1 S
    (by omega) hL1pos (by exact_mod_cast hNle) (by exact_mod_cast hbN)
    (fun h hh => ⟨(hMaj h hh).2.1, by exact_mod_cast (hi h hh).2, (hMaj h hh).2.2.2.1⟩)
    (fun h hh => by
      have hη := eta_small U hU _ _ (hMaj h hh).2 i (hi h hh).1
      have e : (h : ℝ) / Q - (((P h).2 : ℝ) / (P h).1 - θ) =
          θ + (h : ℝ) / Q - ((P h).2 : ℝ) / (P h).1 := by ring
      rw [e]
      have : nd (θ + (h : ℝ) / Q - ((P h).2 : ℝ) / (P h).1) ≤
          |θ + (h : ℝ) / Q - ((P h).2 : ℝ) / (P h).1 - ((0 : ℤ) : ℝ)| := nd_le_abs_sub _ 0
      simp only [Int.cast_zero, sub_zero] at this
      have h2 : ((2 : ℝ) ^ (i + 1)) = (M : ℝ) := by rw [hM]; push_cast; rfl
      rw [h2] at hη
      exact this.trans hη)
    (fun h _ => Bf_nonneg _ _)
    (fun h hh => fibre_spacing Q U θ hQ0 (by omega) H P hMaj h)
    hSnn
  -- termwise
  have hterm : ∀ h ∈ H, ‖chat b γ L ((h : ℝ) / Q)‖ * ‖Mvec X U (θ + (h : ℝ) / Q)‖ ≤
      (Cκ * (((b : ℝ) ^ L1 / (Q : ℝ)) ^ κ) * Real.sqrt (6 * X) * (((i : ℝ) + 1) / (2 : ℝ) ^ i)) *
        (‖chat b γ L1 ((h : ℝ) / Q)‖ * Bf U (θ + (h : ℝ) / Q - ((P h).2 : ℝ) / (P h).1)) := by
    intro h hh
    have hsp := chat_split_le b γ κ Cκ hsup L1 L hL1L ((h : ℝ) / Q)
    have hQc : (Q : ℝ) = (b : ℝ) ^ L := by rw [hQL]; push_cast; rfl
    rw [bpow_ratio b hb κ L1 L hL1L, ← hQc] at hsp
    have hT := inv_totient_le_dyadic (P h).1 i (hMaj h hh).2.1 (hi h hh).1 (hi h hh).2
    have hBn := Bf_nonneg U (θ + (h : ℝ) / Q - ((P h).2 : ℝ) / (P h).1)
    have hcn := norm_nonneg (chat b γ L1 ((h : ℝ) / Q))
    have hrat : 0 ≤ ((b : ℝ) ^ L1 / (Q : ℝ)) ^ κ := by positivity
    have hMn := hMb h hh
    calc ‖chat b γ L ((h : ℝ) / Q)‖ * ‖Mvec X U (θ + (h : ℝ) / Q)‖
        ≤ (‖chat b γ L1 ((h : ℝ) / Q)‖ * (Cκ * (((b : ℝ) ^ L1 / (Q : ℝ)) ^ κ))) *
          (Real.sqrt (6 * X) * (((i : ℝ) + 1) / (2 : ℝ) ^ i) *
            Bf U (θ + (h : ℝ) / Q - ((P h).2 : ℝ) / (P h).1)) := by
          apply mul_le_mul hsp _ (norm_nonneg _) (by positivity)
          refine hMn.trans ?_
          have := mul_le_mul_of_nonneg_left hT (Real.sqrt_nonneg (6 * X))
          exact mul_le_mul_of_nonneg_right this hBn
      _ = _ := by ring
  have hsum := sum_le_sum hterm
  rw [← mul_sum] at hsum
  have hfin := mul_le_mul_of_nonneg_left hsamp
    (by positivity : 0 ≤ Cκ * (((b : ℝ) ^ L1 / (Q : ℝ)) ^ κ) * Real.sqrt (6 * X) * (((i : ℝ) + 1) / (2 : ℝ) ^ i))
  refine hsum.trans (hfin.trans ?_)
  -- exponent bookkeeping
  have hY : ((b : ℝ) ^ L1 / (Q : ℝ)) ^ κ ≤ ((b : ℝ) * (M : ℝ) ^ 2 / (Q : ℝ)) ^ κ := by
    apply Real.rpow_le_rpow (by positivity) _ hκ.le
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hbN
  have h2i : ((i : ℝ) + 1) / (2 : ℝ) ^ i = ((i : ℝ) + 1) * ((2 : ℝ) / M) := by
    rw [hM]; push_cast; rw [pow_succ]; field_simp
  have hEB := expo_bound (b : ℝ) κ p ω A (M : ℝ) (Q : ℝ) (by exact_mod_cast hb) hκ hp1 hp2 hω0
    (by linarith) hA0 (by linarith) hM4 hQr
  have hpos1 : 0 ≤ ((i : ℝ) + 1) := by positivity
  calc Cκ * ((b : ℝ) ^ L1 / (Q : ℝ)) ^ κ * Real.sqrt (6 * X) * (((i : ℝ) + 1) / (2 : ℝ) ^ i) *
        (S * (A * ((M : ℝ) ^ 2) ^ (p - 1 + ω)) ^ (1 / p))
      ≤ Cκ * ((b : ℝ) * (M : ℝ) ^ 2 / (Q : ℝ)) ^ κ * Real.sqrt (6 * X) * (((i : ℝ) + 1) * ((2 : ℝ) / M)) *
        (S * (A * ((M : ℝ) ^ 2) ^ (p - 1 + ω)) ^ (1 / p)) := by
        rw [h2i]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left hY hCκ.le
    _ = Cκ * Real.sqrt (6 * X) * ((i : ℝ) + 1) * S *
        ((b * (M : ℝ) ^ 2 / Q) ^ κ * (2 / M) * (A * ((M : ℝ) ^ 2) ^ (p - 1 + ω)) ^ (1 / p)) := by ring
    _ ≤ Cκ * Real.sqrt (6 * X) * ((i : ℝ) + 1) * S *
        (2 * (4 * (b : ℝ)) ^ κ * A ^ (1 / p) * (Q : ℝ) ^ (-(κ / 2))) :=
        mul_le_mul_of_nonneg_left hEB (by positivity)
    _ = _ := by ring

end H4P.SpecD5.LMS.S3
