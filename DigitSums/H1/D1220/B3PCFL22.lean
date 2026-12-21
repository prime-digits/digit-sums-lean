import DigitSums.H1.D1220.B3PCFL21

/-!
# D1220 / (b3): Q13198, the real-variable inequality turning `pcjump_bound` into the target shape
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

theorem aux_fin (a J θ g : ℝ) (ha1 : 1 ≤ a) (hJ0 : 0 < J) (hθ : 0 ≤ θ) (hg : 0 ≤ g)
    (hμγ : 1 ≤ J * g ^ 2) :
    24 * a * (2 * J * θ ^ 2 + 1) ≤ 25 * J * (a * a) * (2 * θ + g) ^ 2 := by
  have haa : a ≤ a * a := by nlinarith
  have h1 : 0 ≤ J * θ ^ 2 := by positivity
  have k1 : 48 * a * (J * θ ^ 2) ≤ 100 * (a * a) * (J * θ ^ 2) := by
    have := mul_le_mul_of_nonneg_right haa h1
    nlinarith
  have k2 : 24 * a ≤ 25 * (a * a) * (J * g ^ 2) := by
    have h0 : 0 ≤ 25 * (a * a) := by positivity
    have h2 : 25 * (a * a) ≤ 25 * (a * a) * (J * g ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hμγ h0]
    nlinarith
  have k3 : 0 ≤ 100 * (a * a) * (J * θ * g) := by positivity
  nlinarith [k1, k2, k3]

theorem alg_KA (J Mz X D q0 u0 Lu Lq T Λ μ γ lj : ℝ) (C0 : ℕ)
    (hJ : 1 ≤ J) (hMz : 0 ≤ Mz) (hX : 0 ≤ X) (hDM : D ≤ Mz)
    (hqu : q0 * u0 = X) (hΛ : 1 ≤ Λ) (hLu : Lu ≤ Λ) (hLq : Lq ≤ Λ) (hT : T ≤ Λ)
    (hlj : 1 + lj ≤ Λ) (hlj0 : 0 ≤ lj) (hLu1 : 1 ≤ Lu) (hLq1 : 1 ≤ Lq) (hT0 : 0 ≤ T) (hD0 : 0 ≤ D)
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hJ1 : 1 / J ≤ γ * μ) :
    2 * (Real.pi ^ 2 / (4 * J)) *
      (q0 * (u0 * Lu ^ C0) + (Mz + D * (1 + lj)) * Lq * (T * Lu) ^ C0) ≤
      Real.pi ^ 2 * γ * μ * (X + Mz) * Λ ^ (2 * C0 + 2) := by
  have hπ : 0 ≤ Real.pi ^ 2 := sq_nonneg _
  have hΛ0 : 0 < Λ := by linarith
  have hJ0 : 0 < J := by linarith
  have hLuC : Lu ^ C0 ≤ Λ ^ C0 := pow_le_pow_left₀ (by linarith) hLu _
  have hTLu : (T * Lu) ^ C0 ≤ Λ ^ (2 * C0) := by
    calc (T * Lu) ^ C0 ≤ (Λ * Λ) ^ C0 :=
          pow_le_pow_left₀ (mul_nonneg hT0 (by linarith)) (mul_le_mul hT hLu (by linarith) hΛ0.le) _
      _ = Λ ^ (2 * C0) := by rw [← pow_two, ← pow_mul]
  have hS1 : q0 * (u0 * Lu ^ C0) + (Mz + D * (1 + lj)) * Lq * (T * Lu) ^ C0 ≤
      2 * (X + Mz) * Λ ^ (2 * C0 + 2) := by
    have e1 : q0 * (u0 * Lu ^ C0) = X * Lu ^ C0 := by rw [← hqu]; ring
    have h1 : X * Lu ^ C0 ≤ X * Λ ^ (2 * C0 + 2) :=
      mul_le_mul_of_nonneg_left (hLuC.trans (pow_le_pow_right₀ hΛ (by omega))) hX
    have hE : Mz + D * (1 + lj) ≤ 2 * Mz * Λ := by
      have : D * (1 + lj) ≤ Mz * Λ := mul_le_mul hDM hlj (by linarith) hMz
      nlinarith
    have hpw : 0 ≤ (T * Lu) ^ C0 := pow_nonneg (mul_nonneg hT0 (by linarith)) _
    have h2 : (Mz + D * (1 + lj)) * Lq * (T * Lu) ^ C0 ≤ 2 * Mz * Λ * Λ * Λ ^ (2 * C0) := by
      refine mul_le_mul (mul_le_mul hE hLq (by linarith) (by positivity)) hTLu hpw (by positivity)
    have e2 : 2 * Mz * Λ * Λ * Λ ^ (2 * C0) = 2 * Mz * Λ ^ (2 * C0 + 2) := by ring
    nlinarith [h1, h2, e1, e2, mul_nonneg hX (pow_nonneg hΛ0.le (2 * C0 + 2))]
  have hc1 : 2 * (Real.pi ^ 2 / (4 * J)) = Real.pi ^ 2 / 2 * (1 / J) := by field_simp; ring
  have hS2 : 2 * (Real.pi ^ 2 / (4 * J)) *
      (q0 * (u0 * Lu ^ C0) + (Mz + D * (1 + lj)) * Lq * (T * Lu) ^ C0) ≤
      Real.pi ^ 2 * γ * μ * (X + Mz) * Λ ^ (2 * C0 + 2) := by
    rw [hc1]
    have hpos : 0 ≤ Real.pi ^ 2 / 2 * (1 / J) := by positivity
    calc _ ≤ Real.pi ^ 2 / 2 * (1 / J) * (2 * (X + Mz) * Λ ^ (2 * C0 + 2)) :=
          mul_le_mul_of_nonneg_left hS1 hpos
      _ ≤ Real.pi ^ 2 / 2 * (γ * μ) * (2 * (X + Mz) * Λ ^ (2 * C0 + 2)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ1 (by positivity)) (by positivity)
      _ = _ := by ring
  exact hS2

theorem alg_Z (J Mz X D L2 A Λ μ θ γ : ℝ) (C0 k m : ℕ) (hm : m = 2 * C0 + k)
    (hJ : 1 ≤ J) (hMz : 0 ≤ Mz) (hX : 0 ≤ X) (hD0 : 0 ≤ D) (hDM : D ≤ Mz) (hXM : X ≤ Mz)
    (hΛ : 1 ≤ Λ) (hL2 : L2 ≤ Λ) (hA : A ≤ Λ ^ C0) (hL21 : 1 ≤ L2) (hA0 : 0 ≤ A)
    (hμ : 0 ≤ μ) (hθ : 0 ≤ θ) (hγ : 0 ≤ γ) (hXθ : X ≤ Mz * θ ^ 2)
    (hJ2 : 1 / J ≤ (γ * μ) ^ 2) :
    Real.sqrt (6 * A ^ 2 * L2 ^ k * (2 * J * (Mz + X)) * (2 * J * X + D)) ≤
      J * (5 * Λ ^ m * (Mz * (2 * θ + γ * μ))) := by
  have hπ : 0 ≤ Real.pi ^ 2 := sq_nonneg _
  have hΛ0 : 0 < Λ := by linarith
  have hJ0 : 0 < J := by linarith
  have hZ : 6 * A ^ 2 * L2 ^ k * (2 * J * (Mz + X)) * (2 * J * X + D) ≤
      (J * (5 * Λ ^ m * (Mz * (2 * θ + γ * μ)))) ^ 2 := by
    have hA2 : A ^ 2 ≤ Λ ^ (2 * C0) := by
      calc A ^ 2 ≤ (Λ ^ C0) ^ 2 := pow_le_pow_left₀ hA0 hA 2
        _ = Λ ^ (2 * C0) := by rw [← pow_mul]; ring_nf
    have hLk' : L2 ^ k ≤ Λ ^ k := pow_le_pow_left₀ (by linarith) hL2 k
    have h6 : 6 * A ^ 2 * L2 ^ k ≤ 6 * Λ ^ m := by
      rw [hm, pow_add]
      have := mul_le_mul hA2 hLk' (pow_nonneg (by linarith) _) (pow_nonneg hΛ0.le _)
      nlinarith
    have hMX : 2 * J * (Mz + X) ≤ 4 * J * Mz := by nlinarith
    have hD2 : 2 * J * X + D ≤ Mz * (2 * J * θ ^ 2 + 1) := by nlinarith
    have hΛm : Λ ^ m ≤ Λ ^ (2 * m) := pow_le_pow_right₀ hΛ (by omega)
    have hΛm0 : 0 ≤ Λ ^ m := pow_nonneg hΛ0.le _
    have hμγ : 1 ≤ J * (γ * μ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hJ2 hJ0.le
      rw [mul_one_div_cancel hJ0.ne'] at this
      exact this
    have hfin : 24 * Λ ^ m * (2 * J * θ ^ 2 + 1) ≤ 25 * J * Λ ^ (2 * m) * (2 * θ + γ * μ) ^ 2 := by
      have e : Λ ^ (2 * m) = Λ ^ m * Λ ^ m := by rw [← pow_add]; ring_nf
      rw [e]
      exact aux_fin (Λ ^ m) J θ (γ * μ) (one_le_pow₀ hΛ) hJ0 hθ (mul_nonneg hγ hμ) hμγ
    calc 6 * A ^ 2 * L2 ^ k * (2 * J * (Mz + X)) * (2 * J * X + D)
        ≤ 6 * Λ ^ m * (4 * J * Mz) * (Mz * (2 * J * θ ^ 2 + 1)) := by
          refine mul_le_mul (mul_le_mul h6 hMX (by nlinarith) (by positivity)) hD2 (by nlinarith)
            (by positivity)
      _ = Mz ^ 2 * J * (24 * Λ ^ m * (2 * J * θ ^ 2 + 1)) := by ring
      _ ≤ Mz ^ 2 * J * (25 * J * Λ ^ (2 * m) * (2 * θ + γ * μ) ^ 2) :=
          mul_le_mul_of_nonneg_left hfin (by positivity)
      _ = (J * (5 * Λ ^ m * (Mz * (2 * θ + γ * μ)))) ^ 2 := by
          rw [show 2 * m = m + m by ring, pow_add]; ring
  have hsq : Real.sqrt (6 * A ^ 2 * L2 ^ k * (2 * J * (Mz + X)) * (2 * J * X + D)) ≤
      J * (5 * Λ ^ m * (Mz * (2 * θ + γ * μ))) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hZ⟩

  exact hsq

theorem final_alg (J Mz X D q0 u0 Lu Lq L2 Lk T A Λ μ θ γ lj : ℝ) (C0 k : ℕ)
    (hJ : 1 ≤ J) (hMz : 0 ≤ Mz) (hX : 0 ≤ X) (hD0 : 0 ≤ D) (hDM : D ≤ Mz) (hXM : X ≤ Mz)
    (hqu : q0 * u0 = X)
    (hΛ : 1 ≤ Λ) (hLu : Lu ≤ Λ) (hLq : Lq ≤ Λ) (hL2 : L2 ≤ Λ) (hLk : Lk ≤ Λ) (hT : T ≤ Λ)
    (hA : A ≤ Λ ^ C0) (hlj : 1 + lj ≤ Λ) (hlj0 : 0 ≤ lj)
    (hLu1 : 1 ≤ Lu) (hLq1 : 1 ≤ Lq) (hL21 : 1 ≤ L2) (hLk0 : 0 ≤ Lk) (hT0 : 0 ≤ T) (hA0 : 0 ≤ A)
    (hμ : 0 ≤ μ) (hθ : 0 ≤ θ) (hγ : 0 ≤ γ) (hXθ : X ≤ Mz * θ ^ 2)
    (hJ1 : 1 / J ≤ γ * μ) (hJ2 : 1 / J ≤ (γ * μ) ^ 2) :
    2 * (Real.pi ^ 2 / (4 * J)) *
      ((q0 * (u0 * Lu ^ C0) + (Mz + D * (1 + lj)) * Lq * (T * Lu) ^ C0) +
        2 * (Lk * Real.sqrt (6 * A ^ 2 * L2 ^ k * (2 * J * (Mz + X)) * (2 * J * X + D)))) ≤
    20 * Real.pi ^ 2 * (1 + γ) * Λ ^ (4 * C0 + 2 * k + 6) * ((Mz + X) * μ + Mz * θ) := by
  have hπ : 0 ≤ Real.pi ^ 2 := sq_nonneg _
  have hΛ0 : 0 < Λ := by linarith
  have hJ0 : 0 < J := by linarith
  have hKA := alg_KA J Mz X D q0 u0 Lu Lq T Λ μ γ lj C0 hJ hMz hX hDM hqu hΛ hLu hLq hT hlj hlj0
    hLu1 hLq1 hT0 hD0 hμ hγ hJ1
  have hsq := alg_Z J Mz X D L2 A Λ μ θ γ C0 k (2 * C0 + k) rfl hJ hMz hX hD0 hDM hXM hΛ hL2 hA
    hL21 hA0 hμ hθ hγ hXθ hJ2
  set m := 2 * C0 + k with hm
  set P : ℝ := Λ ^ (4 * C0 + 2 * k + 6) with hP
  have hP1 : ∀ e : ℕ, e ≤ 4 * C0 + 2 * k + 6 → Λ ^ e ≤ P := fun e he => pow_le_pow_right₀ hΛ he
  have hc : 2 * (Real.pi ^ 2 / (4 * J)) = Real.pi ^ 2 / 2 * (1 / J) := by field_simp; ring
  have hKB : 2 * (Real.pi ^ 2 / (4 * J)) * (2 * (Lk * Real.sqrt (6 * A ^ 2 * L2 ^ k *
      (2 * J * (Mz + X)) * (2 * J * X + D)))) ≤
      5 * Real.pi ^ 2 * Λ ^ (m + 1) * (Mz * (2 * θ + γ * μ)) := by
    have h1 : Lk * Real.sqrt (6 * A ^ 2 * L2 ^ k * (2 * J * (Mz + X)) * (2 * J * X + D)) ≤
        Λ * (J * (5 * Λ ^ m * (Mz * (2 * θ + γ * μ)))) :=
      mul_le_mul hLk hsq (Real.sqrt_nonneg _) hΛ0.le
    have e : 2 * (Real.pi ^ 2 / (4 * J)) * (2 * (Λ * (J * (5 * Λ ^ m * (Mz * (2 * θ + γ * μ)))))) =
        5 * Real.pi ^ 2 * Λ ^ (m + 1) * (Mz * (2 * θ + γ * μ)) := by
      rw [pow_succ]; field_simp; ring
    calc _ = 2 * (Real.pi ^ 2 / (4 * J)) * 2 * (Lk * Real.sqrt (6 * A ^ 2 * L2 ^ k *
          (2 * J * (Mz + X)) * (2 * J * X + D))) := by ring
      _ ≤ 2 * (Real.pi ^ 2 / (4 * J)) * 2 * (Λ * (J * (5 * Λ ^ m * (Mz * (2 * θ + γ * μ))))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by rw [← e]; ring
  rw [mul_add]
  refine (add_le_add hKA hKB).trans ?_
  have hE1 : Λ ^ (2 * C0 + 2) ≤ P := hP1 _ (by omega)
  have hE2 : Λ ^ (m + 1) ≤ P := hP1 _ (by omega)
  have hP0 : 0 ≤ P := by positivity
  have hMX : 0 ≤ Mz + X := by linarith
  have t1 : Real.pi ^ 2 * γ * μ * (X + Mz) * Λ ^ (2 * C0 + 2) ≤
      Real.pi ^ 2 * γ * μ * (X + Mz) * P :=
    mul_le_mul_of_nonneg_left hE1 (by positivity)
  have t2 : 5 * Real.pi ^ 2 * Λ ^ (m + 1) * (Mz * (2 * θ + γ * μ)) ≤
      5 * Real.pi ^ 2 * P * (Mz * (2 * θ + γ * μ)) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE2 (by positivity)) (by positivity)
  have hgm : 0 ≤ γ * μ := mul_nonneg hγ hμ
  have hMzθ : 0 ≤ Mz * θ := mul_nonneg hMz hθ
  have hMzμ : 0 ≤ Mz * μ := mul_nonneg hMz hμ
  have hXμ : 0 ≤ X * μ := mul_nonneg hX hμ
  nlinarith [t1, t2, mul_nonneg (mul_nonneg hπ hP0) hMzθ, mul_nonneg (mul_nonneg hπ hP0) (mul_nonneg hγ hMzμ),
    mul_nonneg (mul_nonneg hπ hP0) (mul_nonneg hγ hXμ), mul_nonneg (mul_nonneg hπ hP0) hMzμ,
    mul_nonneg (mul_nonneg hπ hP0) hXμ]

end D1220.B3
