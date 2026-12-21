import DigitSums.H1.D1220.B3PCFL27

/-!
# D1220 / (b3): Q13198, parameter lemma for the Fejér order `J`
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

theorem jparams (M : ℝ) (r0 b D R0 : ℕ) (hb2 : 2 ≤ b) (hr0 : 1 ≤ r0) (hrR : r0 ≤ R0)
    (hM : 4 * ((R0 : ℝ) * b) ≤ M ^ ((1 : ℝ) / 2)) (hfl : ⌊M ^ ((1 : ℝ) / 2)⌋₊ < r0 * (b * D)) :
    ∃ J : ℕ, 1 ≤ J ∧ J ≤ D ∧ (r0 : ℝ) * b * M ^ (-(1 : ℝ) / 2) ≤ 1 / (2 * (J : ℝ)) ∧
      (J : ℝ) ≤ M ∧ 1 / (J : ℝ) ≤ (4 * (R0 : ℝ) * b) * M ^ (-(1 : ℝ) / 16) ∧
      1 / (J : ℝ) ≤ ((4 * (R0 : ℝ) * b) * M ^ (-(1 : ℝ) / 16)) ^ 2 := by
  set s := M ^ ((1 : ℝ) / 2) with hs
  have hρ : (2 : ℝ) ≤ (r0 : ℝ) * b := by
    have : (1 : ℝ) ≤ r0 := by exact_mod_cast hr0
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    nlinarith
  have hρR : (r0 : ℝ) * b ≤ (R0 : ℝ) * b := by
    have : (r0 : ℝ) ≤ R0 := by exact_mod_cast hrR
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    nlinarith
  have hs4 : 4 * ((r0 : ℝ) * b) ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hM1 : 1 ≤ M := by
    by_contra h
    push_neg at h
    have hM0 : 0 < M := by
      by_contra h0
      push_neg at h0
      have : s = 0 := by
        rw [hs]
        rcases h0.eq_or_lt with h' | h'
        · rw [h']; norm_num
        · rw [Real.rpow_def_of_neg h']
          have : (1 / 2 : ℝ) * Real.pi = Real.pi / 2 := by ring
          rw [show (1 : ℝ) / 2 = 1 / 2 from rfl, this, Real.cos_pi_div_two, mul_zero]
      linarith
    have : s < 1 := by
      rw [hs]
      exact Real.rpow_lt_one hM0.le h (by norm_num)
    linarith
  obtain ⟨hJ1, hJs, hJinv⟩ := J_facts s ((r0 : ℝ) * b) hρ hs4
  set J := ⌊s / (2 * ((r0 : ℝ) * b))⌋₊ with hJdef
  have hJD := J_le_D s hs0.le r0 b D (by nlinarith [hρ]) hfl
  have hδ : M ^ (-(1 : ℝ) / 2) = s⁻¹ := by
    rw [hs, ← Real.rpow_neg (by linarith)]; ring_nf
  have hη := eta_le s hs0 ((r0 : ℝ) * b) (by linarith) J hJ1 hJs
  have hMs : s ≤ M := by
    rw [hs]
    calc M ^ ((1 : ℝ) / 2) ≤ M ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      _ = M := Real.rpow_one M
  have hJM : (J : ℝ) ≤ M := by
    calc (J : ℝ) ≤ s / (2 * ((r0 : ℝ) * b)) := hJs
      _ ≤ s := by rw [div_le_iff₀ (by linarith)]; nlinarith
      _ ≤ M := hMs
  set μ := M ^ (-(1 : ℝ) / 16) with hμ
  have hμ0 : 0 < μ := Real.rpow_pos_of_pos (by linarith) _
  have hμ1 : μ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
  have hμ2 : M ^ (-(1 : ℝ) / 2) ≤ μ ^ 2 := by
    have : μ ^ 2 = M ^ (-(1 : ℝ) / 8) := by
      rw [hμ, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hJ4 : 1 / (J : ℝ) ≤ 4 * ((r0 : ℝ) * b) * M ^ (-(1 : ℝ) / 2) := by
    refine hJinv.trans (le_of_eq ?_)
    rw [hδ]; field_simp
  have hγ1 : (1 : ℝ) ≤ 4 * (R0 : ℝ) * b := by
    have : (1 : ℝ) ≤ R0 := by exact_mod_cast hr0.trans hrR
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    nlinarith
  have hγρ : 4 * ((r0 : ℝ) * b) ≤ 4 * (R0 : ℝ) * b := by nlinarith
  have hA : 1 / (J : ℝ) ≤ (4 * (R0 : ℝ) * b) * μ ^ 2 := by
    refine hJ4.trans ?_
    have h0 : 0 ≤ M ^ (-(1 : ℝ) / 2) := by positivity
    calc 4 * ((r0 : ℝ) * b) * M ^ (-(1 : ℝ) / 2) ≤ 4 * (R0 : ℝ) * b * M ^ (-(1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hγρ h0
      _ ≤ _ := mul_le_mul_of_nonneg_left hμ2 (by linarith)
  refine ⟨J, hJ1, hJD, ?_, hJM, ?_, ?_⟩
  · rw [hδ]; exact hη
  · refine hA.trans ?_
    have : μ ^ 2 ≤ μ := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by linarith)
  · refine hA.trans ?_
    have : (4 * (R0 : ℝ) * b) * μ ^ 2 ≤ ((4 * (R0 : ℝ) * b) * μ) ^ 2 := by
      rw [mul_pow]
      have h2 : 0 ≤ μ ^ 2 := sq_nonneg _
      have hg2 : 4 * (R0 : ℝ) * b ≤ (4 * (R0 : ℝ) * b) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hg2 h2
    exact this

end D1220.B3
