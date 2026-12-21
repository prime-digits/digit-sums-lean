import DigitSums.H4P.SpecD5.SublatFactor

/-!
# Q12909: `lem:sublattice-l1` (1): `sublatSum ≤ sublatMajor` and the `q₁^(2η₁+ε)` bound.
-/

open Finset
open scoped BigOperators

namespace H4P.SpecD5
open H4P.SpecHL

theorem norm_gfun (b : ℕ) (γ : ℝ) (r : ℕ) : ‖gfun b γ r‖ = 1 := norm_e _

theorem dft_gfun_parseval (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (k : ℕ) :
    ∑ t ∈ range (b ^ k), ‖dft (b ^ k) (gfun b γ) (t : ℤ)‖ ^ 2 = 1 := by
  have hN : 0 < b ^ k := by positivity
  have h := dft_parseval (b ^ k) hN (gfun b γ)
  simp only [norm_gfun, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  have hN' : (0 : ℝ) < ((b ^ k : ℕ) : ℝ) := by exact_mod_cast hN
  have : ((b ^ k : ℕ) : ℝ) * (∑ t ∈ range (b ^ k), ‖dft (b ^ k) (gfun b γ) (t : ℤ)‖ ^ 2 - 1) = 0 := by
    linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hN'.ne'
  · linarith

theorem Dm_nonneg (M k : ℕ) (hk : k < M) : 0 ≤ Dm M k := by
  unfold Dm
  split_ifs with h
  · exact zero_le_one
  · have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (not_le.mp h)
    have h3 : (k : ℝ) + 1 ≤ M := by exact_mod_cast hk
    have : 0 ≤ 1 / (2 * ((k : ℝ) - 1)) := by apply div_nonneg <;> linarith
    have : 0 ≤ 1 / (2 * ((M : ℝ) - k)) := by apply div_nonneg <;> linarith
    linarith


/-- explicit majorant `Gb(v) = ∑_w |ĝ_{W₁}(w)| Dm(M, κ(w,v))`. -/
noncomputable def Gb (b : ℕ) (γ : ℝ) (W1 v : ℕ) : ℝ :=
  ∑ w ∈ range (b ^ W1), ‖dft (b ^ W1) (gfun b γ) (w : ℤ)‖ * Dm (b ^ W1) (kap (b ^ W1) w v)

theorem Gb_nonneg (b : ℕ) (γ : ℝ) (W1 v : ℕ) : 0 ≤ Gb b γ W1 v := by
  unfold Gb
  refine Finset.sum_nonneg (fun w hw => mul_nonneg (norm_nonneg _) (Dm_nonneg _ _ ?_))
  have := mem_range.mp hw
  simp only [kap]; split_ifs <;> omega

theorem kd_term (M : ℕ) (hM : 0 < M) (w v : ℕ) (hw : w < M) (hv : v < M) (θ : ℝ)
    (h0 : 0 ≤ θ) (h1 : θ < 1) :
    Kd M (((w : ℝ) - ((v : ℝ) + θ)) / M) ≤ Dm M (kap M w v) := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hk : kap M w v < M := by simp only [kap]; split_ifs <;> omega
  by_cases hvw : v ≤ w
  · have hkap : kap M w v = w - v := by simp [kap, hvw]
    have := Kd_le_Dm M hM (kap M w v) hk θ h0 h1 0
    rw [hkap] at this ⊢
    have e : ((w : ℝ) - ((v : ℝ) + θ)) / M = (((w - v : ℕ) : ℝ) - θ) / M + (((0 : ℤ)) : ℝ) := by
      rw [Nat.cast_sub hvw]; push_cast; ring
    rw [e]; exact this
  · have hkap : kap M w v = w + M - v := by simp [kap, hvw]
    have := Kd_le_Dm M hM (kap M w v) hk θ h0 h1 (-1)
    rw [hkap] at this ⊢
    have e : ((w : ℝ) - ((v : ℝ) + θ)) / M = (((w + M - v : ℕ) : ℝ) - θ) / M + (((-1 : ℤ)) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
    rw [e]; exact this

theorem block_bound (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W0 W1 u v : ℕ) (hu : u < b ^ W0) (hv : v < b ^ W1) :
    ‖ghat b γ (W0 + W1) ((u + v * b ^ W0 : ℕ) : ℤ)‖ ≤
      ‖dft (b ^ W0) (gfun b γ) (u : ℤ)‖ * Gb b γ W1 v := by
  rw [ghat_factor b hb γ W0 W1 u v, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hM : 0 < b ^ W1 := by positivity
  refine (Fb_le (b ^ W1) hM (gfun b γ) _).trans ?_
  unfold Gb
  refine Finset.sum_le_sum (fun w hw => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hB : (0 : ℝ) < ((b ^ W0 : ℕ) : ℝ) := by positivity
  exact kd_term (b ^ W1) hM w v (mem_range.mp hw) hv _ (by positivity)
    ((div_lt_one hB).mpr (by exact_mod_cast hu))


theorem fibre_bound (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W0 W1 v : ℕ) (hv : v < b ^ W1) :
    ∑ t ∈ (range (b ^ W0 * b ^ W1)).filter (fun t => t / b ^ W0 = v),
        ‖ghat b γ (W0 + W1) (t : ℤ)‖ ^ 2 ≤ Gb b γ W1 v ^ 2 := by
  have hB : 0 < b ^ W0 := by positivity
  have hsub : (range (b ^ W0 * b ^ W1)).filter (fun t => t / b ^ W0 = v) ⊆
      (range (b ^ W0)).image (fun u => u + v * b ^ W0) := by
    intro t ht
    obtain ⟨_, htv⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_image.mpr ⟨t % b ^ W0, mem_range.mpr (Nat.mod_lt _ hB), ?_⟩
    have := Nat.mod_add_div t (b ^ W0)
    rw [htv] at this
    linarith [mul_comm (b ^ W0) v]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
  calc ∑ u ∈ range (b ^ W0), ‖ghat b γ (W0 + W1) ((u + v * b ^ W0 : ℕ) : ℤ)‖ ^ 2
      ≤ ∑ u ∈ range (b ^ W0), (‖dft (b ^ W0) (gfun b γ) (u : ℤ)‖ * Gb b γ W1 v) ^ 2 :=
        Finset.sum_le_sum (fun u hu => pow_le_pow_left₀ (norm_nonneg _)
          (block_bound b hb γ W0 W1 u v (mem_range.mp hu) hv) 2)
    _ = Gb b γ W1 v ^ 2 * ∑ u ∈ range (b ^ W0), ‖dft (b ^ W0) (gfun b γ) (u : ℤ)‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun u _ => by ring)
    _ = Gb b γ W1 v ^ 2 := by rw [dft_gfun_parseval b hb γ W0, mul_one]

theorem sum_Gb_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W1 : ℕ) :
    ∑ v ∈ range (b ^ W1), Gb b γ W1 v ≤ (4 + (W1 : ℝ) * Real.log b) * ghatL1 b γ W1 := by
  have hM : 0 < b ^ W1 := by positivity
  unfold Gb
  rw [Finset.sum_comm]
  have h1 : ∀ w ∈ range (b ^ W1), ∑ v ∈ range (b ^ W1),
      ‖dft (b ^ W1) (gfun b γ) (w : ℤ)‖ * Dm (b ^ W1) (kap (b ^ W1) w v) ≤
      ‖dft (b ^ W1) (gfun b γ) (w : ℤ)‖ * (4 + (W1 : ℝ) * Real.log b) := by
    intro w hw
    rw [← Finset.mul_sum, sum_kap (b ^ W1) w (mem_range.mp hw) (fun k => Dm (b ^ W1) k)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := Dm_sum (b ^ W1) hM
    have hl : Real.log ((b ^ W1 : ℕ) : ℝ) = (W1 : ℝ) * Real.log b := by
      rw [Nat.cast_pow, Real.log_pow]
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  have h2 : ghatL1 b γ W1 = ∑ t ∈ range (b ^ W1), ‖dft (b ^ W1) (gfun b γ) (t : ℤ)‖ := by
    unfold ghatL1
    exact Finset.sum_congr rfl (fun t _ => by rw [ghat_eq_dft])
  rw [h2, ← Finset.sum_mul, mul_comm]


theorem sublat_first (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W q : ℕ) (hq : q ∣ b ^ W) :
    sublatSum b γ W q (fun _ _ => 1) ≤ sublatMajor b γ q := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb
  have hWpos : 0 < b ^ W := by positivity
  have hqpos : 0 < q := Nat.pos_of_dvd_of_pos hq hWpos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  obtain ⟨f1, f2, f3⟩ := W1of_facts b hb q hqpos
  have hqle : q ≤ b ^ W := Nat.le_of_dvd hWpos hq
  have hW1le : W1of b q ≤ W := by
    unfold W1of
    apply Nat.ceil_le.mpr
    rw [Real.logb_le_iff_le_rpow hbR hqR, Real.rpow_natCast]
    exact_mod_cast hqle
  set W1 := W1of b q with hW1
  obtain ⟨W0, rfl⟩ : ∃ W0, W = W0 + W1 := ⟨W - W1, by omega⟩
  set B := b ^ W0 with hBdef
  set M := b ^ W1 with hMdef
  have hB : 0 < B := by positivity
  have hM : 0 < M := by positivity
  have hpow : b ^ (W0 + W1) = B * M := pow_add _ _ _
  set N1 := b ^ (W0 + W1) / q with hN1def
  have hqN1 : q * N1 = b ^ (W0 + W1) := Nat.mul_div_cancel' hq
  have hqM : q ≤ M := by exact_mod_cast f1
  have hN1pos : 0 < N1 := by
    rcases Nat.eq_zero_or_pos N1 with h | h
    · rw [h] at hqN1; omega
    · exact h
  have hBN1 : B ≤ N1 := by
    have : q * B ≤ q * N1 := by
      calc q * B ≤ M * B := Nat.mul_le_mul_right _ hqM
        _ = q * N1 := by rw [hqN1, hpow]; ring
    exact Nat.le_of_mul_le_mul_left this hqpos
  have hMB : q * N1 = M * B := by rw [hqN1, hpow]; ring
  have key := sublat_wrap q N1 B M hN1pos hB hBN1 hMB (fun t => ‖ghat b γ (W0 + W1) (t : ℤ)‖)
    (fun t => norm_nonneg _) (Gb b γ W1) (fun v => Gb_nonneg b γ W1 v)
    (fun v hv => by
      rw [hqN1, hpow]
      exact fibre_bound b hb γ W0 W1 v hv)
  have hsum := sum_Gb_le b hb γ W1
  have hG0 : 0 ≤ ∑ v ∈ range M, Gb b γ W1 v := Finset.sum_nonneg (fun v _ => Gb_nonneg b γ W1 v)
  have hL : 0 ≤ (4 + (W1 : ℝ) * Real.log b) * ghatL1 b γ W1 :=
    mul_nonneg (by have := Real.log_pos hbR; positivity) (zero_le_one.trans (one_le_ghatL1 b hb γ W1))
  have hL2 : 4 * (∑ v ∈ range M, Gb b γ W1 v) ^ 2 ≤ sublatMajor b γ q := by
    unfold sublatMajor
    rw [← hW1]
    calc 4 * (∑ v ∈ range M, Gb b γ W1 v) ^ 2
        ≤ 4 * ((4 + (W1 : ℝ) * Real.log b) * ghatL1 b γ W1) ^ 2 := by
          gcongr
      _ = _ := by ring
  refine le_trans ?_ hL2
  unfold sublatSum
  rw [← hqN1] at *
  refine le_trans (le_of_eq ?_) key
  refine Finset.sum_congr rfl (fun t1 _ => Finset.sum_congr rfl (fun t2 _ => ?_))
  rw [Nat.mul_div_cancel_left N1 hqpos]
  simp only [mul_one]


/-- **`lem:sublattice-l1`, part (1)** (statement shape of `Spec_lem_sublattice_l1`, first conjunct,
with the `NonRes` hypothesis not needed). -/
theorem sublattice_l1_part1 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) :
    (∀ W q₁ : ℕ, 1 ≤ W → q₁ ∣ b ^ W →
        sublatSum b γ W q₁ (fun _ _ => 1) ≤ sublatMajor b γ q₁) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ W q₁ : ℕ, 1 ≤ W → q₁ ∣ b ^ W →
        sublatMajor b γ q₁ ≤ C * (q₁ : ℝ) ^ (2 * eta1 b γ + ε) :=
  ⟨fun W q _ hq => sublat_first b hb γ W q hq, fun _ hε => sublatMajor_le b hb γ hε⟩

end H4P.SpecD5

#print axioms H4P.SpecD5.sublattice_l1_part1
