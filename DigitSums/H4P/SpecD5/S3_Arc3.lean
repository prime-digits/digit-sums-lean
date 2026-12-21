import DigitSums.H4P.SpecD5.S3_RestII
import DigitSums.H4P.SpecD5.S3_RestIII

/-!
# Q13168: eq:arc-iii for `Mvec` (assembly)

`range_sum`: one dyadic range of denominators: sampling at the maxima of `ĉ_{L₁}` over the fibres of
`h ↦ (q_h, a_h mod q_h)`, Farey separation, Hölder.
-/

open Finset
open H4P.SpecHL H4P.SpecD5 H4P.SpecD5.LMS

namespace H4P.SpecD5.LMS.S3

lemma range_sum (b : ℕ) (hb : 2 ≤ b) (γ p ω CH : ℝ) (hp : 1 ≤ p) (hω : ω ≤ 1)
    (hF : ∀ k : ℕ, 1 ≤ k → ∀ y : ℝ, Fk b γ p k y ≤ CH * (b : ℝ) ^ (ω * k)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (Q : ℕ) (θ : ℝ) (H : Finset ℕ) (P : ℕ → ℕ × ℤ) (v : ℕ → ℝ)
      (M : ℕ) (L1 : ℕ) (S : ℝ), 1 ≤ M → 1 ≤ L1 →
      ((M : ℝ) ^ 2 ≤ (b : ℝ) ^ L1) → ((b : ℝ) ^ L1 ≤ b * (M : ℝ) ^ 2) →
      (∀ h ∈ H, 1 ≤ (P h).1 ∧ (P h).1 < M ∧ IsCoprime (P h).2 ((P h).1 : ℤ)) →
      (∀ h ∈ H, nd ((h : ℝ) / Q - (((P h).2 : ℝ) / (P h).1 - θ)) ≤ 1 / (2 * (M : ℝ) ^ 2)) →
      (∀ h ∈ H, 0 ≤ v h) →
      (∀ h ∈ H, ∑ h' ∈ H.filter (fun h' => ((P h').1, (P h').2 % ((P h').1 : ℤ)) =
          ((P h).1, (P h).2 % ((P h).1 : ℤ))), v h' ≤ S) → 0 ≤ S →
      ∑ h ∈ H, ‖chat b γ L1 ((h : ℝ) / Q)‖ * v h ≤
        S * (A * ((M : ℝ) ^ 2) ^ (p - 1 + ω)) ^ (1 / p) := by
  classical
  obtain ⟨A, hA0, hA⟩ := sum_chat_le (ι := ℕ × ℤ) b hb γ p ω CH hp hω hF
  refine ⟨A, hA0, ?_⟩
  intro Q θ H P v M L1 S hM hL1 hN1 hN2 hP hnd hv hS hS0
  set key : ℕ → ℕ × ℤ := fun h => ((P h).1, (P h).2 % ((P h).1 : ℤ)) with hkey
  set K : Finset (ℕ × ℤ) := H.image key with hK
  have hex : ∀ k ∈ K, ∃ h ∈ H.filter (fun h => key h = k),
      ∀ h' ∈ H.filter (fun h => key h = k), ‖chat b γ L1 ((h' : ℝ) / Q)‖ ≤ ‖chat b γ L1 ((h : ℝ) / Q)‖ := by
    intro k hk
    obtain ⟨h0, hh0, rfl⟩ := mem_image.mp hk
    have hne : (H.filter (fun h => key h = key h0)).Nonempty := ⟨h0, mem_filter.mpr ⟨hh0, rfl⟩⟩
    exact Finset.exists_max_image (H.filter (fun h => key h = key h0)) (fun h => ‖chat b γ L1 ((h : ℝ) / Q)‖) hne
  choose! hs hs_mem hs_max using hex
  -- bound by the maxima
  have h1 : ∑ h ∈ H, ‖chat b γ L1 ((h : ℝ) / Q)‖ * v h ≤
      ∑ k ∈ K, ‖chat b γ L1 ((hs k : ℝ) / Q)‖ * ∑ h ∈ H.filter (fun h => key h = k), v h :=
    sum_fiber_le H key (fun h => ‖chat b γ L1 ((h : ℝ) / Q)‖) v
      (fun k => ‖chat b γ L1 ((hs k : ℝ) / Q)‖) hv
      (fun h hh => hs_max (key h) (mem_image_of_mem _ hh) h (mem_filter.mpr ⟨hh, rfl⟩))
  have h2 : ∑ k ∈ K, ‖chat b γ L1 ((hs k : ℝ) / Q)‖ * ∑ h ∈ H.filter (fun h => key h = k), v h ≤
      ∑ k ∈ K, ‖chat b γ L1 ((hs k : ℝ) / Q)‖ * S := by
    refine sum_le_sum (fun k hk => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    obtain ⟨h0, hh0, rfl⟩ := mem_image.mp hk
    exact hS h0 hh0
  rw [← sum_mul] at h2
  -- sampling
  set N : ℝ := (M : ℝ) ^ 2 with hN
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1' : 1 ≤ N := by rw [hN]; nlinarith
  have hcard : (K.card : ℝ) ≤ N := by
    have hsub : K ⊆ (Ico 1 M) ×ˢ (Ico (0 : ℤ) M) := by
      intro k hk
      obtain ⟨h0, hh0, rfl⟩ := mem_image.mp hk
      obtain ⟨c1, c2, c3⟩ := hP h0 hh0
      simp only [hkey, mem_product, mem_Ico]
      have hqz : (0 : ℤ) < (P h0).1 := by exact_mod_cast c1
      have e1 : 0 ≤ (P h0).2 % ((P h0).1 : ℤ) := Int.emod_nonneg _ hqz.ne'
      have e2 : (P h0).2 % ((P h0).1 : ℤ) < (P h0).1 := Int.emod_lt_of_pos _ hqz
      have e3 : ((P h0).1 : ℤ) < M := by exact_mod_cast c2
      exact ⟨⟨c1, c2⟩, by omega, by omega⟩
    have := card_le_card hsub
    rw [card_product, Int.card_Ico] at this
    simp only [Nat.card_Ico] at this
    have h3 : K.card ≤ M * M := by
      refine this.trans ?_
      have e : ((M : ℤ) - 0).toNat = M := by omega
      rw [e]; exact Nat.mul_le_mul (by omega) le_rfl
    rw [hN]
    have : (K.card : ℝ) ≤ M * M := by exact_mod_cast h3
    nlinarith
  have hkh : ∀ k ∈ K, hs k ∈ H ∧ key (hs k) = k := fun k hk => by
    have := mem_filter.mp (hs_mem k hk)
    exact this
  have hfin := hA K (fun k => ((P (hs k)).2 : ℝ) / (P (hs k)).1 - θ) (fun k => (hs k : ℝ) / Q)
    N hN1' L1 hL1 hN1 hN2 hcard
    (by
      intro k hk k' hk' hne
      obtain ⟨hk1, hk2⟩ := hkh k hk
      obtain ⟨hk1', hk2'⟩ := hkh k' hk'
      obtain ⟨c1, c2, c3⟩ := hP _ hk1
      obtain ⟨c1', c2', c3'⟩ := hP _ hk1'
      have e : ((P (hs k)).2 : ℝ) / (P (hs k)).1 - θ - (((P (hs k')).2 : ℝ) / (P (hs k')).1 - θ) =
          ((P (hs k)).2 : ℝ) / (P (hs k)).1 - ((P (hs k')).2 : ℝ) / (P (hs k')).1 := by ring
      rw [e]
      have hf := farey_nd (P (hs k)).1 (P (hs k')).1 (P (hs k)).2 (P (hs k')).2 c1 c1' c3 c3' (by
        rintro ⟨hqq, hdvd⟩
        apply hne
        rw [← hk2, ← hk2']
        simp only [hkey]
        have h1 : (P (hs k)).2 % ((P (hs k)).1 : ℤ) = (P (hs k')).2 % ((P (hs k')).1 : ℤ) := by
          rw [← hqq]; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
        rw [h1, hqq])
      refine le_trans ?_ hf
      have q1 : ((P (hs k)).1 : ℝ) ≤ M := by exact_mod_cast c2.le
      have q2 : ((P (hs k')).1 : ℝ) ≤ M := by exact_mod_cast c2'.le
      have q1' : (1 : ℝ) ≤ (P (hs k)).1 := by exact_mod_cast c1
      have q2' : (1 : ℝ) ≤ (P (hs k')).1 := by exact_mod_cast c1'
      rw [hN]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith)
    (by
      intro k hk
      obtain ⟨hk1, _⟩ := hkh k hk
      have := hnd _ hk1
      have e : (hs k : ℝ) / Q - (((P (hs k)).2 : ℝ) / (P (hs k)).1 - θ) =
          (hs k : ℝ) / Q - (((P (hs k)).2 : ℝ) / (P (hs k)).1 - θ) := rfl
      exact this)
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ (A * N ^ (p - 1 + ω)) ^ (1 / p) * S := mul_le_mul_of_nonneg_right hfin hS0
    _ = _ := by rw [mul_comm]


lemma expo_bound (b κ p ω A M Q : ℝ) (hb : 2 ≤ b) (hκ : 0 < κ) (hp1 : 1 < p) (hp2 : p < 2)
    (hω0 : 0 ≤ ω) (hω : ω ≤ (2 - p) / 2) (hA : 0 ≤ A) (hM : 1 ≤ M) (hMQ : M ^ 4 ≤ 16 * Q)
    (hQ : 1 ≤ Q) :
    (b * M ^ 2 / Q) ^ κ * (2 / M) * (A * (M ^ 2) ^ (p - 1 + ω)) ^ (1 / p) ≤
      2 * (4 * b) ^ κ * A ^ (1 / p) * Q ^ (-(κ / 2)) := by
  have hp0 : 0 < p := by linarith
  have hM0 : 0 < M := by linarith
  have hQ0 : 0 < Q := by linarith
  -- third factor
  have h3 : (A * (M ^ 2) ^ (p - 1 + ω)) ^ (1 / p) = A ^ (1 / p) * M ^ (2 * (p - 1 + ω) / p) := by
    rw [Real.mul_rpow hA (by positivity), ← Real.rpow_natCast M 2, ← Real.rpow_mul hM0.le,
      ← Real.rpow_mul (by positivity)]
    congr 2; push_cast; field_simp
  -- exponent
  have he : 2 * (p - 1 + ω) / p - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hp0]; nlinarith
  have h4 : M ^ (2 * (p - 1 + ω) / p) * (2 / M) ≤ 2 := by
    have : M ^ (2 * (p - 1 + ω) / p) * (2 / M) = 2 * M ^ (2 * (p - 1 + ω) / p - 1) := by
      rw [Real.rpow_sub hM0, Real.rpow_one]; field_simp
    rw [this]
    have : M ^ (2 * (p - 1 + ω) / p - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM he
    linarith
  -- first factor
  have h5 : (b * M ^ 2 / Q) ^ κ ≤ (4 * b) ^ κ * Q ^ (-(κ / 2)) := by
    have h6 : M ^ 2 ≤ 4 * Q ^ ((1 : ℝ) / 2) := by
      have : (M ^ 2) ^ 2 ≤ (4 * Q ^ ((1 : ℝ) / 2)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (Q ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hQ0.le]
        norm_num
        nlinarith
      exact le_of_sq_le_sq this (by positivity) |>.trans_eq rfl
    calc (b * M ^ 2 / Q) ^ κ ≤ (b * (4 * Q ^ ((1 : ℝ) / 2)) / Q) ^ κ := by
          apply Real.rpow_le_rpow (by positivity) _ hκ.le
          apply div_le_div_of_nonneg_right _ hQ0.le
          exact mul_le_mul_of_nonneg_left h6 (by linarith)
      _ = (4 * b) ^ κ * Q ^ (-(κ / 2)) := by
          have : b * (4 * Q ^ ((1 : ℝ) / 2)) / Q = (4 * b) * Q ^ (-((1 : ℝ) / 2)) := by
            rw [Real.rpow_neg hQ0.le]
            have hq : Q ^ ((1 : ℝ) / 2) * Q ^ ((1 : ℝ) / 2) = Q := by
              rw [← Real.rpow_add hQ0]; norm_num
            have hq0 : 0 < Q ^ ((1 : ℝ) / 2) := by positivity
            have key : ∀ s : ℝ, 0 < s → s * s = Q → b * (4 * s) / Q = 4 * b * s⁻¹ := by
              intro s hs h; rw [← h]; field_simp
            exact key _ hq0 hq
          rw [this, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hQ0.le]
          congr 2; ring
  rw [h3]
  have hA' : 0 ≤ A ^ (1 / p) := by positivity
  calc (b * M ^ 2 / Q) ^ κ * (2 / M) * (A ^ (1 / p) * M ^ (2 * (p - 1 + ω) / p))
      = (b * M ^ 2 / Q) ^ κ * A ^ (1 / p) * (M ^ (2 * (p - 1 + ω) / p) * (2 / M)) := by ring
    _ ≤ ((4 * b) ^ κ * Q ^ (-(κ / 2))) * A ^ (1 / p) * 2 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h5 hA') h4 (by positivity) (by positivity)
    _ = _ := by ring

end H4P.SpecD5.LMS.S3
