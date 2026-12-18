import Mathlib

/-! # Q10117 / mixed_harm, step 5d: the real-number bookkeeping of the final bound. -/

namespace H4L.PQMH

lemma num_T1a (X e A0 Cm Cn Hh mF : ℝ) (hX : 0 < X)
    (hCn0 : 0 ≤ Cn) (hCn : Cn ≤ A0 * X ^ (e / 64)) (hH1 : X ^ (e / 4) ≤ Hh + 1)
    (hmF0 : 0 ≤ mF) (hmF : mF ≤ 1 + Cm) :
    Cn * (4 * mF / (Hh + 1)) ≤ 4 * A0 * (1 + Cm) * X ^ (e / 64 - e / 4) := by
  have hq : 0 < X ^ (e / 4) := Real.rpow_pos_of_pos hX _
  have hp : 0 < X ^ (e / 64) := Real.rpow_pos_of_pos hX _
  have hA0 : 0 ≤ A0 * X ^ (e / 64) := le_trans hCn0 hCn
  have h1 : 4 * mF / (Hh + 1) ≤ 4 * (1 + Cm) / X ^ (e / 4) := by
    gcongr
    · linarith
  have h2 : 0 ≤ 4 * mF / (Hh + 1) := by
    apply div_nonneg (by linarith); linarith
  calc Cn * (4 * mF / (Hh + 1)) ≤ (A0 * X ^ (e / 64)) * (4 * (1 + Cm) / X ^ (e / 4)) :=
        mul_le_mul hCn h1 h2 hA0
    _ = 4 * A0 * (1 + Cm) * X ^ (e / 64 - e / 4) := by
        rw [Real.rpow_sub hX]; field_simp

lemma num_T1b (X e c1 A0 C5 Cn : ℝ) (hX : 0 < X) (hC5 : 0 ≤ C5)
    (hCn0 : 0 ≤ Cn) (hCn : Cn ≤ A0 * X ^ (e / 64)) :
    Cn * (4 * (C5 * X ^ (-c1))) ≤ 4 * A0 * C5 * X ^ (e / 64 - c1) := by
  have h2 : 0 ≤ 4 * (C5 * X ^ (-c1)) := by positivity
  calc Cn * (4 * (C5 * X ^ (-c1))) ≤ (A0 * X ^ (e / 64)) * (4 * (C5 * X ^ (-c1))) :=
        mul_le_mul_of_nonneg_right hCn h2
    _ = 4 * A0 * C5 * X ^ (e / 64 - c1) := by
        rw [sub_eq_add_neg, Real.rpow_add hX]; ring

lemma num_T2a (X e A0 Cn Hh G : ℝ) (hX : 0 < X)
    (hCn0 : 0 ≤ Cn) (hCn : Cn ≤ A0 * X ^ (e / 64))
    (hH1 : X ^ (e / 4) ≤ Hh + 1) (hH2 : Hh + 1 ≤ 2 * X ^ (e / 4))
    (hG : X ^ (e / 2) / 2 ≤ G) :
    Cn * (1 / (2 * G * (1 / (8 * (Hh + 1))))) ≤ 16 * A0 * X ^ (e / 64 + e / 4 - e / 2) := by
  have hq : 0 < X ^ (e / 4) := Real.rpow_pos_of_pos hX _
  have hr : 0 < X ^ (e / 2) := Real.rpow_pos_of_pos hX _
  have hA0 : 0 ≤ A0 * X ^ (e / 64) := le_trans hCn0 hCn
  have hHp : 0 < Hh + 1 := lt_of_lt_of_le hq hH1
  have hGp : 0 < G := lt_of_lt_of_le (by positivity) hG
  have he : 1 / (2 * G * (1 / (8 * (Hh + 1)))) = 4 * (Hh + 1) / G := by
    field_simp; ring
  have h1 : 4 * (Hh + 1) / G ≤ 4 * (2 * X ^ (e / 4)) / (X ^ (e / 2) / 2) := by
    gcongr
  have h2 : 0 ≤ 4 * (Hh + 1) / G := by positivity
  rw [he]
  calc Cn * (4 * (Hh + 1) / G) ≤ (A0 * X ^ (e / 64)) * (4 * (2 * X ^ (e / 4)) / (X ^ (e / 2) / 2)) :=
        mul_le_mul hCn h1 h2 hA0
    _ = 16 * A0 * X ^ (e / 64 + e / 4 - e / 2) := by
        rw [Real.rpow_sub hX, Real.rpow_add hX]; field_simp; ring

lemma num_T2b (X e A0 Kc Cn S N0 : ℝ) (hX : 0 < X) (hKc : 0 ≤ Kc)
    (hCn0 : 0 ≤ Cn) (hCn : Cn ≤ A0 * X ^ (e / 64))
    (hS0 : 0 ≤ S) (hS : S ≤ Kc * X ^ (e / 64) / N0) (hN0 : X ^ (1 / 1000 : ℝ) / 2 ≤ N0) :
    Cn * S ≤ 2 * A0 * Kc * X ^ (e / 64 + e / 64 - 1 / 1000) := by
  have hp : 0 < X ^ (e / 64) := Real.rpow_pos_of_pos hX _
  have hr : 0 < X ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos hX _
  have hA0 : 0 ≤ A0 * X ^ (e / 64) := le_trans hCn0 hCn
  have hN : 0 < N0 := lt_of_lt_of_le (by positivity) hN0
  have h1 : S ≤ Kc * X ^ (e / 64) / (X ^ (1 / 1000 : ℝ) / 2) := by
    refine le_trans hS ?_
    gcongr
  calc Cn * S ≤ (A0 * X ^ (e / 64)) * (Kc * X ^ (e / 64) / (X ^ (1 / 1000 : ℝ) / 2)) :=
        mul_le_mul hCn h1 hS0 hA0
    _ = 2 * A0 * Kc * X ^ (e / 64 + e / 64 - 1 / 1000) := by
        rw [Real.rpow_sub hX, Real.rpow_add hX]; field_simp

theorem num_final (X e θY c1 Cm C5 Cc A0 Kc : ℝ) (hX : 1 < X) (hθY : 0 < θY) (he : θY ≤ e)
    (hec : e ≤ c1) (he1 : e ≤ 1 / 1000) (hCm : 0 ≤ Cm) (hC5 : 0 ≤ C5) (hCc : 0 ≤ Cc)
    (hA0 : 0 ≤ A0) (hKc : 0 ≤ Kc)
    (Cn Hh G N0 mF mR S cost : ℝ)
    (hCn0 : 0 ≤ Cn) (hCn : Cn ≤ A0 * X ^ (e / 64))
    (hH1 : X ^ (e / 4) ≤ Hh + 1) (hH2 : Hh + 1 ≤ 2 * X ^ (e / 4))
    (hG : X ^ (e / 2) / 2 ≤ G)
    (hmF0 : 0 ≤ mF) (hmF : mF ≤ 1 + Cm) (hmR0 : 0 ≤ mR) (hmR : mR ≤ 1 + Cm)
    (hS0 : 0 ≤ S) (hS : S ≤ Kc * X ^ (e / 64) / N0) (hN0 : X ^ (1 / 1000 : ℝ) / 2 ≤ N0)
    (hcost0 : 0 ≤ cost) (hcost : cost ≤ Cc * X ^ (-(θY / 2))) :
    Cn * (4 * mF / (Hh + 1) + 4 * (C5 * X ^ (-c1))) +
      mR * (Cn * (1 / (2 * G * (1 / (8 * (Hh + 1)))) + S) + cost) ≤
    (A0 * (4 * (1 + Cm) + 4 * C5) + (1 + Cm) * (A0 * (16 + 2 * Kc)) + (1 + Cm) * Cc) *
      X ^ (-(min (min (θY / 8) (c1 / 2)) (1 / 2000))) := by
  set θ := min (min (θY / 8) (c1 / 2)) (1 / 2000) with hθ
  have hXp : 0 < X := by linarith
  have hX1 : 1 ≤ X := hX.le
  have hθ1 : θ ≤ θY / 8 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hθ2 : θ ≤ c1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hθ3 : θ ≤ 1 / 2000 := min_le_right _ _
  set B := X ^ (-θ) with hB
  have pw : ∀ t : ℝ, t ≤ -θ → X ^ t ≤ B := fun t ht =>
    Real.rpow_le_rpow_of_exponent_le hX1 ht
  have hB0 : 0 ≤ B := (Real.rpow_pos_of_pos hXp _).le
  have e1 := pw (e / 64 - e / 4) (by linarith)
  have e2 := pw (e / 64 - c1) (by linarith)
  have e3 := pw (e / 64 + e / 4 - e / 2) (by linarith)
  have e4 := pw (e / 64 + e / 64 - 1 / 1000) (by linarith)
  have e5 := pw (-(θY / 2)) (by linarith)
  have t1 := num_T1a X e A0 Cm Cn Hh mF hXp hCn0 hCn hH1 hmF0 hmF
  have t2 := num_T1b X e c1 A0 C5 Cn hXp hC5 hCn0 hCn
  have t3 := num_T2a X e A0 Cn Hh G hXp hCn0 hCn hH1 hH2 hG
  have t4 := num_T2b X e A0 Kc Cn S N0 hXp hKc hCn0 hCn hS0 hS hN0
  have u1 : Cn * (4 * mF / (Hh + 1)) ≤ 4 * A0 * (1 + Cm) * B :=
    le_trans t1 (mul_le_mul_of_nonneg_left e1 (by positivity))
  have u2 : Cn * (4 * (C5 * X ^ (-c1))) ≤ 4 * A0 * C5 * B :=
    le_trans t2 (mul_le_mul_of_nonneg_left e2 (by positivity))
  have u3 : Cn * (1 / (2 * G * (1 / (8 * (Hh + 1))))) ≤ 16 * A0 * B :=
    le_trans t3 (mul_le_mul_of_nonneg_left e3 (by positivity))
  have u4 : Cn * S ≤ 2 * A0 * Kc * B :=
    le_trans t4 (mul_le_mul_of_nonneg_left e4 (by positivity))
  have u5 : cost ≤ Cc * B := le_trans hcost (mul_le_mul_of_nonneg_left e5 hCc)
  have hin : Cn * (1 / (2 * G * (1 / (8 * (Hh + 1)))) + S) + cost ≤
      16 * A0 * B + 2 * A0 * Kc * B + Cc * B := by
    rw [mul_add]; linarith
  have hHp : 0 < Hh + 1 := lt_of_lt_of_le (Real.rpow_pos_of_pos hXp _) hH1
  have hGp : 0 < G := lt_of_lt_of_le (by positivity) hG
  have hN : 0 < N0 := lt_of_lt_of_le (by positivity) hN0
  have hl0 : 0 ≤ Cn * (1 / (2 * G * (1 / (8 * (Hh + 1)))) + S) + cost := by positivity
  have hm : mR * (Cn * (1 / (2 * G * (1 / (8 * (Hh + 1)))) + S) + cost) ≤
      (1 + Cm) * (16 * A0 * B + 2 * A0 * Kc * B + Cc * B) :=
    mul_le_mul hmR hin hl0 (by linarith)
  have hs : Cn * (4 * mF / (Hh + 1) + 4 * (C5 * X ^ (-c1))) ≤ 4 * A0 * (1 + Cm) * B + 4 * A0 * C5 * B := by
    rw [mul_add]; linarith
  calc _ ≤ (4 * A0 * (1 + Cm) * B + 4 * A0 * C5 * B) +
        (1 + Cm) * (16 * A0 * B + 2 * A0 * Kc * B + Cc * B) := add_le_add hs hm
    _ = _ := by ring
