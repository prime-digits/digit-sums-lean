import DigitSums.H4P.HL.E.T1P34Point

/-!
# T1P34 (sizes): the lengths `L_TZ`, `L_3`, `L_min` and the clearing error at one point

Deterministic inequalities, at one point, between `A = W^{1/κ} ≥ 2`, `Y = 2 H_*'`,
`M = ⌊A^{-1} Y⌋`, `L_TZ = ⌊A_TZ^{-2m} M^k⌋` (`A_TZ = A^{c_1}`), `L_3 = ⌊A^{-(4m+k)} Y^k⌋`:
`L_TZ, L_3 ≥ A^{-g} Y - 1` (`g = 2c_1 m + 4m + 2d`), `L_3 ≤ Y^d / A`; and, when
`A^{2E} C ≤ Y`, the clearing error `2 m Q_b T / L_min ≤ t`. Plus the eventual facts
`(log X)^e ≤ Y` and `A → ∞`.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R9

namespace H4P.HL.E.T1Dens

theorem rpow_neg_eq_inv {A : ℝ} (hA : 0 < A) (a : ℝ) : A ^ (-a) = (A ^ a)⁻¹ :=
  Real.rpow_neg hA.le a

/-- `x - 1 ≤ ⌊x⌋₊`. -/
theorem sub_one_le_floor (x : ℝ) : x - 1 ≤ (⌊x⌋₊ : ℝ) := by
  have := Nat.lt_floor_add_one x; linarith

theorem M_ge {A Y : ℝ} (hA : 2 ≤ A) (hY : 2 * A ^ 2 ≤ Y) : Y / A ^ 2 ≤ (⌊A⁻¹ * Y⌋₊ : ℝ) := by
  have hA0 : 0 < A := by linarith
  refine le_trans ?_ (sub_one_le_floor _)
  rw [div_le_iff₀ (by positivity)]
  have : (A⁻¹ * Y - 1) * A ^ 2 = A * Y - A ^ 2 := by field_simp
  rw [this]
  nlinarith

/-- `L_TZ ≥ A^{-g} Y - 1`. -/
theorem Ltz_ge {A Y c1 : ℝ} (hA : 2 ≤ A) (hY1 : 1 ≤ Y) (hY : 2 * A ^ 2 ≤ Y) (hc1 : 1 ≤ c1)
    (m k d : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) :
    A ^ (-(2 * c1 * m + 4 * m + 2 * d : ℝ)) * Y - 1 ≤
      (⌊(A ^ c1) ^ (-(2 * (m : ℝ))) * ((⌊A⁻¹ * Y⌋₊ : ℕ) : ℝ) ^ k⌋₊ : ℝ) := by
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  refine le_trans ?_ (sub_one_le_floor _)
  refine sub_le_sub_right ?_ 1
  have hM := M_ge hA hY
  rw [← Real.rpow_mul hA0.le]
  have h1 : (Y / A ^ 2) ^ k ≤ ((⌊A⁻¹ * Y⌋₊ : ℕ) : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) hM k
  have h2 : Y / A ^ (2 * d) ≤ (Y / A ^ 2) ^ k := by
    rw [div_pow, ← pow_mul]
    have hYk : Y ≤ Y ^ k := le_self_pow₀ hY1 (by omega)
    have hAk : A ^ (2 * k) ≤ A ^ (2 * d) := pow_le_pow_right₀ hA1 (by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hA0 (2 * k), pow_pos hA0 (2 * d)]
  have h3 : A ^ (-(2 * c1 * m + 4 * m + 2 * d : ℝ)) * Y ≤ A ^ (c1 * -(2 * (m : ℝ))) * (Y / A ^ (2 * d)) := by
    have e : A ^ (c1 * -(2 * (m : ℝ))) * (Y / A ^ (2 * d)) =
        A ^ (-(2 * c1 * m + 2 * d : ℝ)) * Y := by
      rw [show (-(2 * c1 * m + 2 * d : ℝ)) = c1 * -(2 * (m : ℝ)) + (-(2 * (d : ℝ))) by ring,
        Real.rpow_add hA0, Real.rpow_neg hA0.le, show (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    refine Real.rpow_le_rpow_of_exponent_le hA1 ?_
    have : (0 : ℝ) ≤ m := by positivity
    linarith
  calc A ^ (-(2 * c1 * m + 4 * m + 2 * d : ℝ)) * Y ≤ A ^ (c1 * -(2 * (m : ℝ))) * (Y / A ^ (2 * d)) := h3
    _ ≤ A ^ (c1 * -(2 * (m : ℝ))) * ((⌊A⁻¹ * Y⌋₊ : ℕ) : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)

theorem W_pow_eq {W κ : ℝ} (hW : 0 < W) (hκ : 0 < κ) (a : ℝ) :
    W ^ (-(a / κ)) = (W ^ (1 / κ)) ^ (-a) := by
  rw [← Real.rpow_mul hW.le]; congr 1; field_simp

/-- `L_3 ≥ A^{-g} Y - 1` and `L_3 ≤ Y^d / A`. -/
theorem L3_bounds {W κ Y c1 : ℝ} (hW : 1 ≤ W) (hκ : 0 < κ) (hA : 2 ≤ W ^ (1 / κ)) (hY1 : 1 ≤ Y)
    (hc1 : 1 ≤ c1) (m k d : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) :
    (W ^ (1 / κ)) ^ (-(2 * c1 * m + 4 * m + 2 * d : ℝ)) * Y - 1 ≤
      (⌊W ^ (-((2 * (2 : ℕ) * m + k : ℝ) / κ)) * Y ^ k⌋₊ : ℝ) ∧
    (⌊W ^ (-((2 * (2 : ℕ) * m + k : ℝ) / κ)) * Y ^ k⌋₊ : ℝ) ≤ Y ^ d / W ^ (1 / κ) := by
  set A := W ^ (1 / κ)
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hW0 : 0 < W := by linarith
  rw [W_pow_eq hW0 hκ]
  have hYk : Y ≤ Y ^ k := le_self_pow₀ hY1 (by omega)
  have hYd : Y ^ k ≤ Y ^ d := pow_le_pow_right₀ hY1 hkd
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · refine le_trans ?_ (sub_one_le_floor _)
    refine sub_le_sub_right ?_ 1
    refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hA1 ?_) hYk (by linarith) (by positivity)
    have : (0 : ℝ) ≤ m := by positivity
    have : (k : ℝ) ≤ d := by exact_mod_cast hkd
    push_cast; nlinarith
  · refine (Nat.floor_le (by positivity)).trans ?_
    rw [le_div_iff₀ hA0]
    have h1 : A ^ (-(2 * ((2 : ℕ) : ℝ) * m + k : ℝ)) * A ≤ 1 := by
      rw [← Real.rpow_add_one hA0.ne']
      refine Real.rpow_le_one_of_one_le_of_nonpos hA1 ?_
      have : (0 : ℝ) ≤ m := by positivity
      push_cast; linarith
    calc A ^ (-(2 * ((2 : ℕ) : ℝ) * m + k : ℝ)) * Y ^ k * A
        = (A ^ (-(2 * ((2 : ℕ) : ℝ) * m + k : ℝ)) * A) * Y ^ k := by ring
      _ ≤ 1 * Y ^ d := mul_le_mul h1 hYd (by positivity) zero_le_one
      _ = Y ^ d := one_mul _

/-- **The clearing error.** If `A^{2E} C ≤ Y` with `E = e_Q + g`, `C = (8m/t + 4)^2 + 2`,
`Q_b ≤ A^{e_Q}`, `T ≤ 2 √Y`, `L ≥ A^{-g} Y - 1`, then `L ≥ 2√Y`, `L ≥ 1` and `2 m Q_b T / L ≤ t`. -/
theorem clearing_small {A Y eQ g t Qb T L : ℝ} (hA : 2 ≤ A) (hY1 : 1 ≤ Y) (heQ : 0 ≤ eQ)
    (hg : 0 ≤ g) (ht : 0 < t) (m : ℕ)
    (hY : A ^ (2 * (eQ + g)) * ((8 * m / t + 4) ^ 2 + 2) ≤ Y)
    (hQb0 : 0 ≤ Qb) (hQb : Qb ≤ A ^ eQ) (hT0 : 0 ≤ T) (hT : T ≤ 2 * Real.sqrt Y)
    (hL : A ^ (-g) * Y - 1 ≤ L) :
    2 * Real.sqrt Y ≤ L ∧ 1 ≤ L ∧ 2 * m * Qb * T / L ≤ t := by
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  set c := 8 * (m : ℝ) / t + 4
  have hc4 : 4 ≤ c := by
    have : 0 ≤ 8 * (m : ℝ) / t := by positivity
    simp only [c]; linarith
  set s := Real.sqrt Y
  have hs1 : 1 ≤ s := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hY1
  have hss : s * s = Y := Real.mul_self_sqrt (by linarith)
  have hAE : A ^ (eQ + g) * c ≤ s := by
    rw [Real.le_sqrt (by positivity) (by linarith)]
    have : (A ^ (eQ + g) * c) ^ 2 = A ^ (2 * (eQ + g)) * c ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hA0.le]; push_cast; ring_nf
    rw [this]
    refine le_trans ?_ hY
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hAg : A ^ (-g) * Y = A ^ (-g) * s * s := by rw [mul_assoc, hss]
  have hkey : A ^ eQ * c * s ≤ A ^ (-g) * Y := by
    rw [hAg]
    have : A ^ eQ * c = A ^ (-g) * (A ^ (eQ + g) * c) := by
      rw [← mul_assoc, ← Real.rpow_add hA0]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAE (by positivity)) (by positivity)
  have hAeQ1 : 1 ≤ A ^ eQ := Real.one_le_rpow hA1 heQ
  have h4s : 4 * s ≤ A ^ (-g) * Y := by
    refine le_trans ?_ hkey
    have : 4 * s ≤ c * s := mul_le_mul_of_nonneg_right hc4 (by linarith)
    nlinarith
  have hLs : A ^ (-g) * Y / 2 ≤ L := by linarith
  refine ⟨by linarith, by linarith, ?_⟩
  have hL0 : 0 < L := by linarith
  rw [div_le_iff₀ hL0]
  calc 2 * m * Qb * T ≤ 2 * m * A ^ eQ * (2 * s) := by
        have : (0 : ℝ) ≤ 2 * m := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hQb this) hT hT0 (by positivity)
    _ = t * (A ^ eQ * (8 * m / t) * s) / 2 := by field_simp; ring
    _ ≤ t * (A ^ eQ * c * s) / 2 := by
        have : A ^ eQ * (8 * m / t) * s ≤ A ^ eQ * c * s := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (by linarith)
        have := mul_le_mul_of_nonneg_left this ht.le
        linarith
    _ ≤ t * (A ^ (-g) * Y) / 2 := by
        have := mul_le_mul_of_nonneg_left hkey ht.le
        linarith
    _ ≤ t * L := by nlinarith

/-! ## Eventual facts -/

/-- `(log X)^e ≤ 2 H_*'` for all large `X`, uniformly. -/
theorem ev_Y_ge (d : ℕ) (hd : 1 ≤ d) (η : ℝ) (hη : 0 < η) (w : ℝ → ℕ)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) (e : ℝ) (he : 0 ≤ e) :
    EvU d η w fun X H _b _r => Real.log X ^ e ≤ 2 * (Hp (w X) H : ℝ) := by
  unfold EvU
  filter_upwards [hWlog, ev_logs η hη e] with X hWX hlogs
  intro H b r hv
  obtain ⟨hlog, h2, h3⟩ := hlogs
  obtain ⟨hH1, -, -⟩ := hv
  set W : ℝ := (primorial (w X) : ℝ)
  have hW1 : 1 ≤ W := by
    have := HL2a.primorial_pos (w X)
    simp only [W]; exact_mod_cast this
  have hL0 : 0 < Real.log X := by linarith
  have hfl2 : (H : ℝ) / W ≤ 2 * (Hp (w X) H : ℝ) := by
    have := Nat.lt_floor_add_one ((H : ℝ) / W)
    have h3' : (3 : ℝ) ≤ Hp (w X) H := by
      have hHW : 4 * Real.log X ^ e ≤ (H : ℝ) / W := by
        rw [le_div_iff₀ (by linarith)]
        calc 4 * Real.log X ^ e * W ≤ 4 * Real.log X ^ e * Real.log X :=
              mul_le_mul_of_nonneg_left hWX (by positivity)
          _ = 4 * Real.log X ^ (e + 1) := by rw [Real.rpow_add_one hL0.ne']; ring
          _ ≤ X ^ η := h3
          _ ≤ H := hH1
      have : (1 : ℝ) ≤ Real.log X ^ e := Real.one_le_rpow hlog he
      unfold Hp; exact_mod_cast Nat.le_floor (by push_cast; linarith)
    unfold Hp at this h3' ⊢; linarith
  have hHW : 4 * Real.log X ^ e ≤ (H : ℝ) / W := by
    rw [le_div_iff₀ (by linarith)]
    calc 4 * Real.log X ^ e * W ≤ 4 * Real.log X ^ e * Real.log X :=
          mul_le_mul_of_nonneg_left hWX (by positivity)
      _ = 4 * Real.log X ^ (e + 1) := by rw [Real.rpow_add_one hL0.ne']; ring
      _ ≤ X ^ η := h3
      _ ≤ H := hH1
  have : 0 ≤ Real.log X ^ e := by positivity
  linarith

theorem prime_le_primorial {p w : ℕ} (hp : p.Prime) (hpw : p ≤ w) : p ≤ primorial w := by
  have hmem : p ∈ primesUpTo w := by
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hp⟩
  rw [HL2a.primorial_eq]
  exact Nat.le_of_dvd (HL2a.primorial_pos w) (Finset.dvd_prod_of_mem _ hmem)

/-- `A = W^{1/κ} → ∞`. -/
theorem ev_Apar_ge (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (w : ℝ → ℕ)
    (hw : Tendsto w atTop atTop) (V : ℝ) : ∀ᶠ X : ℝ in atTop, V ≤ Apar κ (w X) := by
  obtain ⟨p, hpV, hp⟩ := Nat.exists_infinite_primes ⌈V⌉₊
  filter_upwards [hw.eventually_ge_atTop p] with X hX
  have hW : (p : ℝ) ≤ primorial (w X) := by exact_mod_cast prime_le_primorial hp hX
  have hW1 : (1 : ℝ) ≤ primorial (w X) := by exact_mod_cast HL2a.primorial_pos (w X)
  have h1 : (primorial (w X) : ℝ) ≤ Apar κ (w X) := by
    unfold Apar
    calc (primorial (w X) : ℝ) = (primorial (w X) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (primorial (w X) : ℝ) ^ (1 / κ) :=
          Real.rpow_le_rpow_of_exponent_le hW1 (by rw [le_div_iff₀ hκ]; linarith)
  have : V ≤ p := (Nat.le_ceil V).trans (by exact_mod_cast hpV)
  linarith

/-- `A ≤ (log X)^{1/κ}`. -/
theorem Apar_le_log {κ : ℝ} (hκ : 0 < κ) {w : ℕ} {X : ℝ}
    (hWX : (primorial w : ℝ) ≤ Real.log X) : Apar κ w ≤ Real.log X ^ (1 / κ) := by
  unfold Apar
  exact Real.rpow_le_rpow (by positivity) hWX (by positivity)

end H4P.HL.E.T1Dens
