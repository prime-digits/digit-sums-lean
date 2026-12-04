/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L030 (Paper D14 / P17 `sarnak_numeration_and_cantor_divisors.tex`, §2):
- `lem_twomult_u2_general`: Carry-automaton block-transfer `U^2(ℤ/g^{M₀}ℤ)` uniformity bound
  for arbitrary position-weighted two-multiplier phase sums via `lem_unit_step_pair`.
- `lem_twomult_u2_a` (`lem:twomult_u2`(a)): Unweighted two-multiplier cyclic `U^2(ℤ/g^{M₀}ℤ)`
  uniformity and Fourier `L^∞` bound `(1 - 4 Δ₁^2 / g^{3 B₀})^{J/2}`.
- `lem_twomult_u2_b` (`lem:twomult_u2`(b)): Position-weighted two-multiplier cyclic `U^2(ℤ/g^{M₀}ℤ)`
  uniformity and Fourier `L^∞` bound `exp(-(2 / g^{3 B₀}) ∑_{b < J} ‖γ₁ Q_blk(b)‖_{ℝ/ℤ}^2)`.
-/
import Mathlib
import DigitSums.D14BlockCore

set_option autoImplicit false

namespace DigitSums.D14TwoMultU2

open Finset Complex Real
open DigitSums.D14BlockCore

/-! ## 1. Complex Exponential `e(x)`, Torus Distance `‖x‖_{ℝ/ℤ}`, and Pair Cancellation -/

/-- Additive character `e(x) = exp(2π i x)`. -/
noncomputable def ePhase (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

/-- Distance to the nearest integer `‖x‖_{ℝ/ℤ} = |x - round x| ∈ [0, 1/2]`. -/
noncomputable def distInt (x : ℝ) : ℝ :=
  |x - round x|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma abs_sub_round_le_int (x : ℝ) (k : ℤ) : |x - round x| ≤ |x - (k : ℝ)| := by
  rcases eq_or_ne k (round x) with rfl | hne
  · exact le_rfl
  · have hge1 : (1 : ℝ) ≤ |(k : ℝ) - (round x : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |k - round x| := Int.one_le_abs (sub_ne_zero.mpr hne)
      exact_mod_cast h1
    have htri : |(k : ℝ) - (round x : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      have heq : (k : ℝ) - (round x : ℝ) = (x - (round x : ℝ)) - (x - (k : ℝ)) := by ring
      rw [heq]; exact abs_sub _ _
    have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    linarith

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  unfold distInt
  have hle1 : |(-x) - round (-x)| ≤ |x - round x| := by
    have h := abs_sub_round_le_int (-x) (-round x)
    push_cast at h
    rw [show -x - -(round x : ℝ) = -(x - (round x : ℝ)) by ring, abs_neg] at h
    exact h
  have hle2 : |x - round x| ≤ |(-x) - round (-x)| := by
    have h := abs_sub_round_le_int x (-round (-x))
    push_cast at h
    rw [show x - -(round (-x) : ℝ) = -((-x) - (round (-x) : ℝ)) by ring, abs_neg] at h
    exact h
  exact le_antisymm hle1 hle2

lemma ePhase_norm (x : ℝ) : ‖ePhase x‖ = 1 := by
  unfold ePhase
  rw [show (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  unfold ePhase; push_cast; rw [mul_add, Complex.exp_add]

lemma ePhase_sub (x y : ℝ) : ePhase (x - y) = ePhase x * starRingEnd ℂ (ePhase y) := by
  unfold ePhase
  have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((-y : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1; simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [hconj, ← Complex.exp_add]; congr 1; push_cast; ring

lemma ePhase_conj (x : ℝ) : starRingEnd ℂ (ePhase x) = ePhase (-x) := by
  have h := ePhase_sub 0 x
  have h0 : ePhase 0 = 1 := by unfold ePhase; simp
  rw [h0, one_mul, zero_sub] at h; exact h.symm

lemma ePhase_int (k : ℤ) : ePhase (k : ℝ) = 1 := by
  unfold ePhase
  rw [show (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- Elementary pair cancellation: `‖e(a) + e(b)‖ ≤ 2 - 4 ‖a - b‖_{ℝ/ℤ}^2`. -/
lemma norm_ePhase_add_le (a b : ℝ) :
    ‖ePhase a + ePhase b‖ ≤ 2 - 4 * (distInt (a - b)) ^ 2 := by
  set θ := a - b
  have hfac : ePhase a + ePhase b = ePhase b * (ePhase θ + 1) := by
    rw [mul_add, mul_one, ← ePhase_add]; congr 1; dsimp [θ]; ring
  rw [hfac, norm_mul, ePhase_norm, one_mul]
  -- Shift θ by -round θ so δ = θ - round θ ∈ [-1/2, 1/2] and |δ| = distInt θ
  set k : ℤ := round θ
  set δ : ℝ := θ - k
  have heq : ePhase θ = ePhase δ := by
    rw [show θ = δ + k by dsimp [δ]; ring, ePhase_add, ePhase_int, mul_one]
  rw [heq]
  -- ‖e(δ) + 1‖ = ‖e(δ/2) * (e(δ/2) + e(-δ/2))‖ = |2 cos(π δ)| = 2 cos(π |δ|)
  have hmid : ePhase δ + 1 = ePhase (δ / 2) * (ePhase (δ / 2) + ePhase (-(δ / 2))) := by
    rw [mul_add, ← ePhase_add, ← ePhase_add]
    have h1 : δ / 2 + δ / 2 = δ := by ring
    have h2 : δ / 2 + -(δ / 2) = 0 := by ring
    rw [h1, h2]; unfold ePhase; simp
  rw [hmid, norm_mul, ePhase_norm, one_mul]
  have hcos : ePhase (δ / 2) + ePhase (-(δ / 2)) = ((2 * Real.cos (Real.pi * δ) : ℝ) : ℂ) := by
    unfold ePhase
    rw [show (2 * Real.pi * Complex.I * ((δ / 2 : ℝ) : ℂ)) = ((Real.pi * δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show (2 * Real.pi * Complex.I * ((-(δ / 2) : ℝ) : ℂ)) = ((-(Real.pi * δ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I]
    rw [show ((-(Real.pi * δ) : ℝ) : ℂ) = -((Real.pi * δ : ℝ) : ℂ) by push_cast; ring,
        Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  rw [hcos, Complex.norm_real, Real.norm_eq_abs]
  have hδ_le : |δ| ≤ 1 / 2 := abs_sub_round θ
  have hpiδ_le : Real.pi * |δ| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi * δ) := by
    rw [← Real.cos_abs, abs_mul, abs_of_pos Real.pi_pos]
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, abs_nonneg δ], hpiδ_le⟩
  rw [abs_of_nonneg (by linarith), ← Real.cos_abs, abs_mul, abs_of_pos Real.pi_pos]
  -- cos(π |δ|) = 1 - 2 sin^2(π |δ| / 2), and sin(x) ≥ (2/π) x on [0, π/2]
  have hdouble : Real.cos (Real.pi * |δ|) = 1 - 2 * (Real.sin (Real.pi * |δ| / 2)) ^ 2 := by
    have h := Real.cos_two_mul (Real.pi * |δ| / 2)
    rw [show 2 * (Real.pi * |δ| / 2) = Real.pi * |δ| by ring] at h
    have hs := Real.sin_sq_add_cos_sq (Real.pi * |δ| / 2)
    linarith
  have hsin_lb : |δ| ≤ Real.sin (Real.pi * |δ| / 2) := by
    have h1 := Real.mul_le_sin (x := Real.pi * |δ| / 2) (by positivity) (by linarith [hpiδ_le, Real.pi_pos])
    have h2 : (2 / Real.pi) * (Real.pi * |δ| / 2) = |δ| := by
      field_simp [Real.pi_ne_zero]
    linarith
  have hsq : |δ| ^ 2 ≤ (Real.sin (Real.pi * |δ| / 2)) ^ 2 := by
    nlinarith [abs_nonneg δ]
  have hdist : distInt (a - b) = |δ| := rfl
  rw [hdist, hdouble]; linarith

/-! ## 2. Cyclic Fourier Transform and Parseval / `U^2(ℤ/Lℤ)` Identity -/

/-- Normalized cyclic Fourier coefficient `F̂(r) = (1/L) ∑_{z < L} F(z) e(-r z / L)`. -/
noncomputable def fourierCoeff (L : ℕ) (F : ℕ → ℂ) (r : ℕ) : ℂ :=
  (1 / (L : ℂ)) * ∑ z ∈ range L, F z * ePhase (-((r * z : ℕ) : ℝ) / (L : ℝ))

/-- Cyclic `U^2(ℤ/Lℤ)` fourth power `‖F‖_{U^2}^4`. -/
noncomputable def u2Norm4 (L : ℕ) (F : ℕ → ℂ) : ℂ :=
  (1 / (L : ℂ) ^ 3) *
    ∑ x ∈ range L, ∑ h₁ ∈ range L, ∑ h₂ ∈ range L,
      F x * starRingEnd ℂ (F ((x + h₁) % L)) *
      starRingEnd ℂ (F ((x + h₂) % L)) * F ((x + h₁ + h₂) % L)

/-- Orthogonality of characters on `ℤ/Lℤ`. -/
lemma sum_ePhase_div_eq (L : ℕ) (hL : 0 < L) (m : ℤ) :
    ∑ r ∈ range L, ePhase ((m : ℝ) * (r : ℝ) / (L : ℝ)) =
      if (L : ℤ) ∣ m then (L : ℂ) else 0 := by
  by_cases hdvd : (L : ℤ) ∣ m
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨q, rfl⟩
    have hterm : ∀ r ∈ range L, ePhase (((L : ℤ) * q : ℤ) * (r : ℝ) / (L : ℝ)) = 1 := by
      intro r _
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      have heq : (((L : ℤ) * q : ℤ) : ℝ) * (r : ℝ) / (L : ℝ) = ((q * (r : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp [hLne]
      rw [heq, ePhase_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [hdvd, ↓reduceIte]
    set ζ : ℂ := ePhase ((m : ℝ) / (L : ℝ))
    have hpow : ∀ r : ℕ, ePhase ((m : ℝ) * (r : ℝ) / (L : ℝ)) = ζ ^ r := by
      intro r; induction r with
      | zero => unfold ePhase; simp
      | succ r ih =>
        rw [pow_succ, ← ih, ← ePhase_add]; congr 1; push_cast; ring
    simp_rw [hpow]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      unfold ζ ePhase at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((m : ℝ) / (L : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc (2 * Real.pi * Complex.I : ℂ) * ((m : ℝ) / (L : ℝ) : ℂ)
            = (k : ℂ) * (2 * Real.pi * Complex.I) := by simpa [mul_comm, mul_left_comm] using hk
          _ = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := mul_comm _ _
      have hm_eq : (m : ℂ) = (L : ℂ) * (k : ℂ) := by
        have h1 : (m : ℂ) / (L : ℂ) = (k : ℂ) := by simpa using hdiv
        rw [mul_comm]; exact (div_eq_iff hLne).mp h1
      have hm_int : m = (L : ℤ) * k := by exact_mod_cast hm_eq
      exact hdvd ⟨k, hm_int⟩
    have hgeom := geom_sum_mul ζ L
    have hζL : ζ ^ L = 1 := by
      rw [← hpow L]
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      rw [show (m : ℝ) * (L : ℝ) / (L : ℝ) = (m : ℝ) by field_simp [hLne], ePhase_int]
    rw [hζL, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma fourier_quad_expand {L : ℕ} (F : ℕ → ℂ) (r : ℕ) :
    ((‖fourierCoeff L F r‖ ^ 4 : ℝ) : ℂ) =
      (1 / (L : ℂ) ^ 4) *
        ∑ z₁ ∈ range L, ∑ z₂ ∈ range L, ∑ z₃ ∈ range L, ∑ z₄ ∈ range L,
          (F z₁ * starRingEnd ℂ (F z₂) * starRingEnd ℂ (F z₃) * F z₄) *
            ePhase (((((z₂ : ℤ) + z₃ - z₁ - z₄ : ℤ) : ℝ) * (r : ℝ)) / (L : ℝ)) := by
  have hterm : ((‖fourierCoeff L F r‖ ^ 4 : ℝ) : ℂ) =
      fourierCoeff L F r * starRingEnd ℂ (fourierCoeff L F r) *
      starRingEnd ℂ (fourierCoeff L F r) * fourierCoeff L F r := by
    have hsq : ((‖fourierCoeff L F r‖ ^ 2 : ℝ) : ℂ) =
        fourierCoeff L F r * starRingEnd ℂ (fourierCoeff L F r) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc ((‖fourierCoeff L F r‖ ^ 4 : ℝ) : ℂ)
        = ((‖fourierCoeff L F r‖ ^ 2 : ℝ) : ℂ) * ((‖fourierCoeff L F r‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
      _ = (fourierCoeff L F r * starRingEnd ℂ (fourierCoeff L F r)) *
          (fourierCoeff L F r * starRingEnd ℂ (fourierCoeff L F r)) := by rw [hsq]
      _ = _ := by ring
  rw [hterm]
  unfold fourierCoeff
  have hconj_L : starRingEnd ℂ (1 / (L : ℂ)) = 1 / (L : ℂ) := by simp
  have hconj_term : ∀ z, starRingEnd ℂ (F z * ePhase (-((r * z : ℕ) : ℝ) / (L : ℝ))) =
      starRingEnd ℂ (F z) * ePhase (((r * z : ℕ) : ℝ) / (L : ℝ)) := by
    intro z; rw [map_mul, ePhase_conj]; congr 2; ring
  simp only [map_mul, map_sum, hconj_L, hconj_term]
  have hfactor : ∀ A B C D : ℂ,
      (1 / (L : ℂ) * A) * (1 / (L : ℂ) * B) * (1 / (L : ℂ) * C) * (1 / (L : ℂ) * D) =
      (1 / (L : ℂ) ^ 4) * (A * B * C * D) := fun A B C D => by ring
  rw [hfactor]
  congr 1
  have hmul2 : ∀ (A B : ℕ → ℂ),
      (∑ x ∈ range L, A x) * (∑ y ∈ range L, B y) = ∑ x ∈ range L, ∑ y ∈ range L, A x * B y := by
    intro A B; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  have hmul4 : ∀ (A B C D : ℕ → ℂ),
      (∑ z₁ ∈ range L, A z₁) * (∑ z₂ ∈ range L, B z₂) * (∑ z₃ ∈ range L, C z₃) * (∑ z₄ ∈ range L, D z₄) =
      ∑ z₁ ∈ range L, ∑ z₂ ∈ range L, ∑ z₃ ∈ range L, ∑ z₄ ∈ range L, A z₁ * B z₂ * C z₃ * D z₄ := by
    intro A B C D
    calc ((∑ z₁ ∈ range L, A z₁) * (∑ z₂ ∈ range L, B z₂)) * (∑ z₃ ∈ range L, C z₃) * (∑ z₄ ∈ range L, D z₄)
        = (∑ z₁ ∈ range L, ∑ z₂ ∈ range L, A z₁ * B z₂) * (∑ z₃ ∈ range L, C z₃) * (∑ z₄ ∈ range L, D z₄) := by rw [hmul2]
      _ = (∑ z₁ ∈ range L, (∑ z₂ ∈ range L, A z₁ * B z₂) * (∑ z₃ ∈ range L, C z₃)) * (∑ z₄ ∈ range L, D z₄) := by rw [Finset.sum_mul]
      _ = ∑ z₁ ∈ range L, (∑ z₂ ∈ range L, A z₁ * B z₂) * (∑ z₃ ∈ range L, C z₃) * (∑ z₄ ∈ range L, D z₄) := by rw [Finset.sum_mul]
      _ = ∑ z₁ ∈ range L, ∑ z₂ ∈ range L, ∑ z₃ ∈ range L, ∑ z₄ ∈ range L, A z₁ * B z₂ * C z₃ * D z₄ := by
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z₂ _ => ?_
          rw [mul_assoc (A z₁ * B z₂), hmul2 C D, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z₃ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z₄ _ => by ring
  rw [hmul4]
  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
    Finset.sum_congr rfl fun z₃ _ => Finset.sum_congr rfl fun z₄ _ => ?_
  have hph : ePhase (-((r * z₁ : ℕ) : ℝ) / (L : ℝ)) *
      ePhase (((r * z₂ : ℕ) : ℝ) / (L : ℝ)) *
      ePhase (((r * z₃ : ℕ) : ℝ) / (L : ℝ)) *
      ePhase (-((r * z₄ : ℕ) : ℝ) / (L : ℝ)) =
      ePhase (((((z₂ : ℤ) + z₃ - z₁ - z₄ : ℤ) : ℝ) * (r : ℝ)) / (L : ℝ)) := by
    rw [← ePhase_add, ← ePhase_add, ← ePhase_add]; congr 1; push_cast; ring
  calc F z₁ * ePhase (-((r * z₁ : ℕ) : ℝ) / (L : ℝ)) *
        (starRingEnd ℂ (F z₂) * ePhase (((r * z₂ : ℕ) : ℝ) / (L : ℝ))) *
        (starRingEnd ℂ (F z₃) * ePhase (((r * z₃ : ℕ) : ℝ) / (L : ℝ))) *
        (F z₄ * ePhase (-((r * z₄ : ℕ) : ℝ) / (L : ℝ)))
      = (F z₁ * starRingEnd ℂ (F z₂) * starRingEnd ℂ (F z₃) * F z₄) *
        (ePhase (-((r * z₁ : ℕ) : ℝ) / (L : ℝ)) *
         ePhase (((r * z₂ : ℕ) : ℝ) / (L : ℝ)) *
         ePhase (((r * z₃ : ℕ) : ℝ) / (L : ℝ)) *
         ePhase (-((r * z₄ : ℕ) : ℝ) / (L : ℝ))) := by ring
    _ = _ := by rw [hph]

private lemma fourier_quad_collapse {L : ℕ} (hL : 0 < L) (F : ℕ → ℂ) :
    (1 / (L : ℂ) ^ 4) *
      ∑ z₁ ∈ range L, ∑ z₂ ∈ range L, ∑ z₃ ∈ range L, ∑ z₄ ∈ range L,
        (F z₁ * starRingEnd ℂ (F z₂) * starRingEnd ℂ (F z₃) * F z₄) *
          (if (L : ℤ) ∣ ((z₂ : ℤ) + z₃ - z₁ - z₄) then (L : ℂ) else 0) =
      u2Norm4 L F := by
  have hcollapse : ∀ z₁ ∈ range L, ∀ z₂ ∈ range L, ∀ z₃ ∈ range L,
      ∑ z₄ ∈ range L, (F z₁ * starRingEnd ℂ (F z₂) * starRingEnd ℂ (F z₃) * F z₄) *
        (if (L : ℤ) ∣ ((z₂ : ℤ) + z₃ - z₁ - z₄) then (L : ℂ) else 0) =
      (L : ℂ) * (F z₁ * starRingEnd ℂ (F z₂) * starRingEnd ℂ (F z₃) *
        F ((z₂ + z₃ + (L - z₁)) % L)) := by
    intro z₁ hz₁ z₂ _ z₃ _
    rw [mem_range] at hz₁
    set z₄₀ := (z₂ + z₃ + (L - z₁)) % L
    have hz₄₀_mem : z₄₀ ∈ range L := mem_range.mpr (Nat.mod_lt _ hL)
    rw [Finset.sum_eq_single z₄₀]
    · have hdvd : (L : ℤ) ∣ ((z₂ : ℤ) + z₃ - z₁ - z₄₀) := by
        have hdm := Nat.div_add_mod (z₂ + z₃ + (L - z₁)) L
        have hz4 : (z₄₀ : ℤ) = (z₂ : ℤ) + z₃ + (L : ℤ) - z₁ - (L : ℤ) * ((z₂ + z₃ + (L - z₁)) / L) := by
          dsimp [z₄₀]; zify [hz₁.le] at hdm ⊢; linarith
        refine ⟨((z₂ + z₃ + (L - z₁)) / L : ℤ) - 1, ?_⟩; linarith
      simp only [hdvd, ↓reduceIte]; ring
    · intro z₄ hz₄ hne
      rw [mem_range] at hz₄
      have hndvd : ¬((L : ℤ) ∣ ((z₂ : ℤ) + z₃ - z₁ - z₄)) := by
        intro ⟨q, hq⟩
        apply hne
        have hdm := Nat.div_add_mod (z₂ + z₃ + (L - z₁)) L
        have hz4 : (z₄ : ℤ) - (z₄₀ : ℤ) = (L : ℤ) * (((z₂ + z₃ + (L - z₁)) / L : ℤ) - 1 - q) := by
          dsimp [z₄₀]; zify [hz₁.le] at hdm ⊢; linarith
        have hlt1 : -((L : ℤ)) < (z₄ : ℤ) - (z₄₀ : ℤ) := by
          have := Nat.mod_lt (z₂ + z₃ + (L - z₁)) hL; omega
        have hlt2 : (z₄ : ℤ) - (z₄₀ : ℤ) < (L : ℤ) := by omega
        have hq0 : ((z₂ + z₃ + (L - z₁)) / L : ℤ) - 1 - q = 0 := by nlinarith
        rw [hq0, mul_zero] at hz4; omega
      simp [hndvd]
    · intro hnot; exact absurd hz₄₀_mem hnot
  have hsum3 : ∑ z₁ ∈ range L, ∑ z₂ ∈ range L, ∑ z₃ ∈ range L, ∑ z₄ ∈ range L,
        (F z₁ * starRingEnd ℂ (F z₂) * starRingEnd ℂ (F z₃) * F z₄) *
          (if (L : ℤ) ∣ ((z₂ : ℤ) + z₃ - z₁ - z₄) then (L : ℂ) else 0) =
      (L : ℂ) * ∑ z₁ ∈ range L, ∑ z₂ ∈ range L, ∑ z₃ ∈ range L,
        F z₁ * starRingEnd ℂ (F z₂) * starRingEnd ℂ (F z₃) * F ((z₂ + z₃ + (L - z₁)) % L) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₁ hz₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₂ hz₂ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₃ hz₃ => hcollapse z₁ hz₁ z₂ hz₂ z₃ hz₃
  rw [hsum3]
  unfold u2Norm4
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hcoef : (1 / (L : ℂ) ^ 4) * (L : ℂ) = 1 / (L : ℂ) ^ 3 := by field_simp [hLne]
  rw [← mul_assoc, hcoef]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [mem_range] at hx
  have hbij_shift : ∀ (G : ℕ → ℂ), ∑ z ∈ range L, G z = ∑ h ∈ range L, G ((x + h) % L) := by
    intro G
    symm
    refine Finset.sum_bij (fun h _ => (x + h) % L) ?_ ?_ ?_ ?_
    · intro h _; exact mem_range.mpr (Nat.mod_lt _ hL)
    · intro h₁ hh₁ h₂ hh₂ heq
      rw [mem_range] at hh₁ hh₂
      have : NeZero L := ⟨hL.ne'⟩
      have hZ : ((x + h₁ : ℕ) : ZMod L) = ((x + h₂ : ℕ) : ZMod L) := by
        rw [ZMod.natCast_eq_natCast_iff']; exact heq
      push_cast at hZ
      have hhZ : (h₁ : ZMod L) = (h₂ : ZMod L) := add_left_cancel hZ
      have hval := congrArg ZMod.val hhZ
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hh₁, Nat.mod_eq_of_lt hh₂] at hval
      exact hval
    · intro z hz; rw [mem_range] at hz
      refine ⟨(z + (L - x)) % L, mem_range.mpr (Nat.mod_lt _ hL), ?_⟩
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have heq : x + (z + (L - x)) = z + L := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
    · intro _ _; rfl
  rw [hbij_shift]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [hbij_shift]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  congr 1
  have hmod_eq : ((x + h₁) % L + (x + h₂) % L + (L - x)) % L = (x + h₁ + h₂) % L := by
    have : NeZero L := ⟨hL.ne'⟩
    have hZ : (((x + h₁) % L + (x + h₂) % L + (L - x) : ℕ) : ZMod L) = ((x + h₁ + h₂ : ℕ) : ZMod L) := by
      push_cast
      have h1 : (((x + h₁) % L : ℕ) : ZMod L) = ((x + h₁ : ℕ) : ZMod L) := by
        rw [ZMod.natCast_eq_natCast_iff']; exact Nat.mod_mod _ _
      have h2 : (((x + h₂) % L : ℕ) : ZMod L) = ((x + h₂ : ℕ) : ZMod L) := by
        rw [ZMod.natCast_eq_natCast_iff']; exact Nat.mod_mod _ _
      have h3 : ((L - x : ℕ) : ZMod L) = -(x : ZMod L) := by
        rw [Nat.cast_sub hx.le, ZMod.natCast_self, zero_sub]
      rw [h1, h2, h3]; push_cast; ring
    have hval := congrArg ZMod.val hZ
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval; exact hval
  rw [hmod_eq]

private lemma sum_comm_four {L : ℕ} (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    ∑ r ∈ range L, ∑ z₁ ∈ range L, ∑ z₂ ∈ range L, ∑ z₃ ∈ range L, ∑ z₄ ∈ range L, G r z₁ z₂ z₃ z₄ =
    ∑ z₁ ∈ range L, ∑ z₂ ∈ range L, ∑ z₃ ∈ range L, ∑ z₄ ∈ range L, ∑ r ∈ range L, G r z₁ z₂ z₃ z₄ := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₃ _ => Finset.sum_comm

private lemma fourier_quad_swap_eval {L : ℕ} (hL : 0 < L) (F : ℕ → ℂ) :
    ∑ r ∈ range L, ∑ z₁ ∈ range L, ∑ z₂ ∈ range L, ∑ z₃ ∈ range L, ∑ z₄ ∈ range L,
        (F z₁ * starRingEnd ℂ (F z₂) * starRingEnd ℂ (F z₃) * F z₄) *
          ePhase (((((z₂ : ℤ) + z₃ - z₁ - z₄ : ℤ) : ℝ) * (r : ℝ)) / (L : ℝ)) =
      ∑ z₁ ∈ range L, ∑ z₂ ∈ range L, ∑ z₃ ∈ range L, ∑ z₄ ∈ range L,
        (F z₁ * starRingEnd ℂ (F z₂) * starRingEnd ℂ (F z₃) * F z₄) *
          (if (L : ℤ) ∣ ((z₂ : ℤ) + z₃ - z₁ - z₄) then (L : ℂ) else 0) := by
  rw [sum_comm_four]
  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
    Finset.sum_congr rfl fun z₃ _ => Finset.sum_congr rfl fun z₄ _ => ?_
  rw [← Finset.mul_sum, sum_ePhase_div_eq L hL]

/-- **Parseval / `U^2` Identity**: For any `L ≥ 1` and `F : ℕ → ℂ`,
`∑ r ∈ range L, ‖fourierCoeff L F r‖^4 = (u2Norm4 L F).re`, and hence for every `r < L`,
`‖fourierCoeff L F r‖^4 ≤ ‖u2Norm4 L F‖`. -/
theorem fourier_pow_four_le_u2Norm4 {L : ℕ} (hL : 0 < L) (F : ℕ → ℂ) :
    (∑ r ∈ range L, (‖fourierCoeff L F r‖ ^ 4 : ℝ)) = (u2Norm4 L F).re ∧
    ∀ r < L, ‖fourierCoeff L F r‖ ^ 4 ≤ ‖u2Norm4 L F‖ := by
  have hC : ∑ r ∈ range L, ((‖fourierCoeff L F r‖ ^ 4 : ℝ) : ℂ) = u2Norm4 L F := by
    have h1 : ∑ r ∈ range L, ((‖fourierCoeff L F r‖ ^ 4 : ℝ) : ℂ) =
        (1 / (L : ℂ) ^ 4) *
          ∑ r ∈ range L, ∑ z₁ ∈ range L, ∑ z₂ ∈ range L, ∑ z₃ ∈ range L, ∑ z₄ ∈ range L,
            (F z₁ * starRingEnd ℂ (F z₂) * starRingEnd ℂ (F z₃) * F z₄) *
              ePhase (((((z₂ : ℤ) + z₃ - z₁ - z₄ : ℤ) : ℝ) * (r : ℝ)) / (L : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => fourier_quad_expand F r
    exact h1.trans ((congrArg ((1 / (L : ℂ) ^ 4) * ·) (fourier_quad_swap_eval hL F)).trans
      (fourier_quad_collapse hL F))
  have hre : (∑ r ∈ range L, (‖fourierCoeff L F r‖ ^ 4 : ℝ)) = (u2Norm4 L F).re := by
    have h := congrArg Complex.re hC
    rw [Complex.re_sum] at h
    simpa only [Complex.ofReal_re] using h
  refine ⟨hre, fun r hr => ?_⟩
  calc ‖fourierCoeff L F r‖ ^ 4
      ≤ ∑ r' ∈ range L, ‖fourierCoeff L F r'‖ ^ 4 :=
        Finset.single_le_sum (fun _ _ => pow_nonneg (norm_nonneg _) 4) (mem_range.mpr hr)
    _ = (u2Norm4 L F).re := hre
    _ ≤ ‖u2Norm4 L F‖ := Complex.re_le_norm _

/-! ## 3. Carry-Conditioned Block Transfer Bound for `U^2(ℤ/g^{M₀}ℤ)` -/

/-- Truncated position-weighted base-`g` digit sum `W_{Q, M}(n) = ∑_{i < M} Q(i) ε_i^{(g)}(n)`. -/
def WTrunc (g M : ℕ) (Q : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range M, Q i * (gDigit g n i : ℤ)

lemma WTrunc_mod (g M : ℕ) (hg : 2 ≤ g) (Q : ℕ → ℤ) (n : ℕ) :
    WTrunc g M Q (n % g ^ M) = WTrunc g M Q n := by
  unfold WTrunc
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hdm := Nat.div_add_mod n (g ^ M)
  have hrew : n = n % g ^ M + (n / g ^ M) * g ^ M := by linarith
  conv_rhs => rw [hrew]
  rw [(gDigit_add_mul_pow hg (Nat.mod_lt n (pow_pos (by omega : 0 < g) M))).1 i hi]

lemma WTrunc_add_block (g B M : ℕ) (_hg : 2 ≤ g) (Q : ℕ → ℤ) (n : ℕ) :
    WTrunc g (B + M) Q n =
      WTrunc g B Q n + WTrunc g M (fun i => Q (B + i)) (n / g ^ B) := by
  unfold WTrunc
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; unfold gDigit; rw [pow_add, ← Nat.div_div_eq_div_mul]

/-- Carry-conditioned `U^2` sum on `M` base-`g` digits starting at position `j₀` with incoming
carry state `c : Fin 2 → Bool → Bool → ℕ`. -/
noncomputable def u2CarrySum (g p₁ p₂ : ℕ) (Q : ℕ → ℤ) (γ : ℝ) (j₀ M : ℕ)
    (c : Fin 2 → Bool → Bool → ℕ) : ℂ :=
  (1 / ((g ^ M : ℕ) : ℂ) ^ 3) *
    ∑ x ∈ range (g ^ M), ∑ h₁ ∈ range (g ^ M), ∑ h₂ ∈ range (g ^ M),
      let f (ℓ : Fin 2) (ω₁ ω₂ : Bool) : ℕ :=
        let p := if ℓ = 0 then p₁ else p₂
        c ℓ ω₁ ω₂ + p * (x + (if ω₁ then h₁ else 0) + (if ω₂ then h₂ else 0))
      let phase (ω₁ ω₂ : Bool) : ℤ :=
        WTrunc g M (fun i => Q (j₀ + i)) (f 0 ω₁ ω₂) -
        WTrunc g M (fun i => Q (j₀ + i)) (f 1 ω₁ ω₂)
      ePhase (γ * ((phase false false - phase true false - phase false true + phase true true : ℤ) : ℝ))

/-- At zero incoming carries and `j₀ = 0`, `u2CarrySum` equals `u2Norm4 (g ^ M) F^{(W)}`. -/
lemma u2CarrySum_zero_eq_u2Norm4 {g p₁ p₂ M : ℕ} (hg : 2 ≤ g) (Q : ℕ → ℤ) (γ : ℝ) :
    u2CarrySum g p₁ p₂ Q γ 0 M (fun _ _ _ => 0) =
      u2Norm4 (g ^ M) (fun z => ePhase (γ * ((WTrunc g M Q (p₁ * z) - WTrunc g M Q (p₂ * z) : ℤ) : ℝ))) := by
  unfold u2CarrySum u2Norm4
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₁ _ =>
    Finset.sum_congr rfl fun h₂ _ => ?_
  have hmod_W : ∀ (p u : ℕ), WTrunc g M Q (p * (u % g ^ M)) = WTrunc g M Q (p * u) := by
    intro p u
    rw [← WTrunc_mod g M hg Q (p * (u % g ^ M)), ← WTrunc_mod g M hg Q (p * u)]
    congr 1; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  simp only [zero_add, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, hmod_W]
  rw [ePhase_conj, ePhase_conj, ← ePhase_add, ← ePhase_add, ← ePhase_add]
  congr 1; push_cast; ring

/-- Trivial `L^∞` bound `‖u2CarrySum‖ ≤ 1`. -/
lemma norm_u2CarrySum_le_one {g p₁ p₂ j₀ M : ℕ} (hg : 2 ≤ g) (Q : ℕ → ℤ) (γ : ℝ)
    (c : Fin 2 → Bool → Bool → ℕ) :
    ‖u2CarrySum g p₁ p₂ Q γ j₀ M c‖ ≤ 1 := by
  unfold u2CarrySum
  have hgM_pos : (0 : ℝ) < (g ^ M : ℕ) := Nat.cast_pos.mpr (pow_pos (by omega : 0 < g) M)
  rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
  have hsum : ‖∑ x ∈ range (g ^ M), ∑ h₁ ∈ range (g ^ M), ∑ h₂ ∈ range (g ^ M),
      ePhase (γ * (((WTrunc g M (fun i => Q (j₀ + i)) (c 0 false false + p₁ * (x + 0 + 0)) -
                     WTrunc g M (fun i => Q (j₀ + i)) (c 1 false false + p₂ * (x + 0 + 0))) -
                    (WTrunc g M (fun i => Q (j₀ + i)) (c 0 true false + p₁ * (x + h₁ + 0)) -
                     WTrunc g M (fun i => Q (j₀ + i)) (c 1 true false + p₂ * (x + h₁ + 0))) -
                    (WTrunc g M (fun i => Q (j₀ + i)) (c 0 false true + p₁ * (x + 0 + h₂)) -
                     WTrunc g M (fun i => Q (j₀ + i)) (c 1 false true + p₂ * (x + 0 + h₂))) +
                    (WTrunc g M (fun i => Q (j₀ + i)) (c 0 true true + p₁ * (x + h₁ + h₂)) -
                     WTrunc g M (fun i => Q (j₀ + i)) (c 1 true true + p₂ * (x + h₁ + h₂))) : ℤ) : ℝ))‖ ≤
      ((g ^ M : ℕ) : ℝ) ^ 3 := by
    calc _ ≤ ∑ x ∈ range (g ^ M), ∑ h₁ ∈ range (g ^ M), ∑ h₂ ∈ range (g ^ M), (1 : ℝ) := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => ?_)
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => ?_)
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => ?_)
            exact (ePhase_norm _).le
      _ = ((g ^ M : ℕ) : ℝ) ^ 3 := by simp [pow_three]
  have hrew : ‖∑ x ∈ range (g ^ M), ∑ h₁ ∈ range (g ^ M), ∑ h₂ ∈ range (g ^ M),
      ePhase (γ * (((WTrunc g M (fun i => Q (j₀ + i)) (c 0 false false + (if (0 : Fin 2) = 0 then p₁ else p₂) * (x + (if false then h₁ else 0) + (if false then h₂ else 0))) -
                     WTrunc g M (fun i => Q (j₀ + i)) (c 1 false false + (if (1 : Fin 2) = 0 then p₁ else p₂) * (x + (if false then h₁ else 0) + (if false then h₂ else 0)))) -
                    (WTrunc g M (fun i => Q (j₀ + i)) (c 0 true false + (if (0 : Fin 2) = 0 then p₁ else p₂) * (x + (if true then h₁ else 0) + (if false then h₂ else 0))) -
                     WTrunc g M (fun i => Q (j₀ + i)) (c 1 true false + (if (1 : Fin 2) = 0 then p₁ else p₂) * (x + (if true then h₁ else 0) + (if false then h₂ else 0)))) -
                    (WTrunc g M (fun i => Q (j₀ + i)) (c 0 false true + (if (0 : Fin 2) = 0 then p₁ else p₂) * (x + (if false then h₁ else 0) + (if true then h₂ else 0))) -
                     WTrunc g M (fun i => Q (j₀ + i)) (c 1 false true + (if (1 : Fin 2) = 0 then p₁ else p₂) * (x + (if false then h₁ else 0) + (if true then h₂ else 0)))) +
                    (WTrunc g M (fun i => Q (j₀ + i)) (c 0 true true + (if (0 : Fin 2) = 0 then p₁ else p₂) * (x + (if true then h₁ else 0) + (if true then h₂ else 0))) -
                     WTrunc g M (fun i => Q (j₀ + i)) (c 1 true true + (if (1 : Fin 2) = 0 then p₁ else p₂) * (x + (if true then h₁ else 0) + (if true then h₂ else 0)))) : ℤ) : ℝ))‖ ≤
      ((g ^ M : ℕ) : ℝ) ^ 3 := by simpa using hsum
  have hpow_pos : (0 : ℝ) < ((g ^ M : ℕ) : ℝ) ^ 3 := by positivity
  rw [one_div, inv_mul_le_iff₀ hpow_pos, mul_one]; exact hrew

set_option maxHeartbeats 800000 in
/-- **Single-Block Contraction Lemma**: Splitting off a block of width `B₀ = m₀ + B₁`
contracts the sup-norm of `u2CarrySum` over all incoming carry states `c ≤ 3 * p₂` by at least
`1 - 4 * ‖γ * Q_blk‖_{ℝ/ℤ}^2 / g^{3 B₀}`. -/
lemma norm_u2CarrySum_block_step {g p₁ p₂ m₀ m j₀ M' : ℕ}
    (hg : 2 ≤ g) (hp₁ : 1 ≤ p₁) (hp12 : p₁ < p₂) (hcop : Nat.Coprime (p₁ * p₂) g)
    (hm₀ : 3 * p₂ < g ^ m₀) (hm : p₂ + 1 ≤ g ^ m)
    (Q : ℕ → ℤ) (γ : ℝ) {U : ℝ} (_hU_nonneg : 0 ≤ U)
    (hU : ∀ c' : Fin 2 → Bool → Bool → ℕ, (∀ ℓ ω₁ ω₂, c' ℓ ω₁ ω₂ ≤ 3 * p₂) →
      ‖u2CarrySum g p₁ p₂ Q γ (j₀ + (m₀ + (m + 3))) M' c'‖ ≤ U) :
    let B₁ := m + 3
    let B₀ := m₀ + B₁
    let Q_blk : ℤ := (g : ℤ) * Q (j₀ + m₀ + m) - Q (j₀ + m₀ + m + 1)
    ∀ c : Fin 2 → Bool → Bool → ℕ, (∀ ℓ ω₁ ω₂, c ℓ ω₁ ω₂ ≤ 3 * p₂) →
      ‖u2CarrySum g p₁ p₂ Q γ j₀ (B₀ + M') c‖ ≤
        (1 - 4 * (distInt (γ * (Q_blk : ℝ))) ^ 2 / (g : ℝ) ^ (3 * B₀)) * U := by
  intro B₁ B₀ Q_blk c hc_le
  -- Obtain y_A, y_B from lem_unit_step_pair, and orient so y₀ < y₁!
  obtain ⟨y_A, y_B, hyA_lt, hyB_lt, hyAB_ne, _, _,
    hp1_A, hp2_A, hp1_B, hp2_B, _, hpart_c⟩ :=
    lem_unit_step_pair hg hp₁ hp12 hcop hm
  -- Orient (y₀, y₁) so y₀ < y₁, with sign σ ∈ {1, -1}
  have hy_orient : ∃ y₀ y₁ : ℕ, y₀ < y₁ ∧ y₁ + 1 < g ^ B₁ ∧
      (p₁ * (y₀ + 1) / g ^ B₁ = p₁ * y₀ / g ^ B₁) ∧
      (p₂ * (y₀ + 1) / g ^ B₁ = p₂ * y₀ / g ^ B₁) ∧
      (p₁ * (y₁ + 1) / g ^ B₁ = p₁ * y₁ / g ^ B₁) ∧
      (p₂ * (y₁ + 1) / g ^ B₁ = p₂ * y₁ / g ^ B₁) ∧
      ((psiWeighted g B₁ p₁ p₂ (j₀ + m₀) Q (y₁ + 1) - psiWeighted g B₁ p₁ p₂ (j₀ + m₀) Q y₁) -
       (psiWeighted g B₁ p₁ p₂ (j₀ + m₀) Q (y₀ + 1) - psiWeighted g B₁ p₁ p₂ (j₀ + m₀) Q y₀) = Q_blk ∨
       (psiWeighted g B₁ p₁ p₂ (j₀ + m₀) Q (y₁ + 1) - psiWeighted g B₁ p₁ p₂ (j₀ + m₀) Q y₁) -
       (psiWeighted g B₁ p₁ p₂ (j₀ + m₀) Q (y₀ + 1) - psiWeighted g B₁ p₁ p₂ (j₀ + m₀) Q y₀) = -Q_blk) := by
    have hc_eq := hpart_c Q (j₀ + m₀)
    rcases lt_or_gt_of_ne hyAB_ne with hlt | hgt
    · exact ⟨y_A, y_B, hlt, hyB_lt, hp1_A, hp2_A, hp1_B, hp2_B, Or.inl hc_eq⟩
    · exact ⟨y_B, y_A, hgt, hyA_lt, hp1_B, hp2_B, hp1_A, hp2_A, Or.inr (by linarith)⟩
  rcases hy_orient with ⟨y₀, y₁, hy01, hy1_lt, hp1_0, hp2_0, hp1_1, hp2_1, hQ_pm⟩
  -- Rewrite u2CarrySum on B₀ + M' as average over (x_lo, h₁_lo, h₂_lo) ∈ (range (g^B₀))^3!
  set G := g ^ B₀
  set G' := g ^ M'
  have hG_pos : 0 < G := pow_pos (by omega : 0 < g) B₀
  have hG'_pos : 0 < G' := pow_pos (by omega : 0 < g) M'
  -- Local phase and outgoing carry for a triple (xl, h1l, h2l) ∈ (range G)^3
  let outCarry (xl h1l h2l : ℕ) : Fin 2 → Bool → Bool → ℕ := fun ℓ ω₁ ω₂ =>
    let p := if ℓ = 0 then p₁ else p₂
    (c ℓ ω₁ ω₂ + p * (xl + (if ω₁ then h1l else 0) + (if ω₂ then h2l else 0))) / G
  let locPhase (xl h1l h2l : ℕ) : ℤ :=
    let f (ℓ : Fin 2) (ω₁ ω₂ : Bool) : ℕ :=
      let p := if ℓ = 0 then p₁ else p₂
      c ℓ ω₁ ω₂ + p * (xl + (if ω₁ then h1l else 0) + (if ω₂ then h2l else 0))
    let ph (ω₁ ω₂ : Bool) : ℤ :=
      WTrunc g B₀ (fun i => Q (j₀ + i)) (f 0 ω₁ ω₂) -
      WTrunc g B₀ (fun i => Q (j₀ + i)) (f 1 ω₁ ω₂)
    ph false false - ph true false - ph false true + ph true true
  -- Outgoing carry bound: outCarry ≤ 3 * p₂
  have hout_le : ∀ xl < G, ∀ h1l < G, ∀ h2l < G, ∀ ℓ ω₁ ω₂, outCarry xl h1l h2l ℓ ω₁ ω₂ ≤ 3 * p₂ := by
    intro xl hxl h1l hh1l h2l hh2l ℓ ω₁ ω₂
    dsimp [outCarry]
    have hp_le : (if ℓ = 0 then p₁ else p₂) ≤ p₂ := by split_ifs <;> omega
    have hc1 := hc_le ℓ ω₁ ω₂
    have hsum_le : xl + (if ω₁ then h1l else 0) + (if ω₂ then h2l else 0) ≤ 3 * (G - 1) := by
      split_ifs <;> omega
    have hnum_lt : c ℓ ω₁ ω₂ + (if ℓ = 0 then p₁ else p₂) * (xl + (if ω₁ then h1l else 0) + (if ω₂ then h2l else 0)) <
        (3 * p₂ + 1) * G := by
      have h1 : (if ℓ = 0 then p₁ else p₂) * (xl + (if ω₁ then h1l else 0) + (if ω₂ then h2l else 0)) ≤
          p₂ * (3 * (G - 1)) := Nat.mul_le_mul hp_le hsum_le
      have h2 : 3 * p₂ + p₂ * (3 * (G - 1)) = 3 * p₂ * G := by zify [hG_pos]; ring
      have h3 : (3 * p₂ + 1) * G = 3 * p₂ * G + G := by ring
      omega
    have hlt := Nat.div_lt_of_lt_mul (by linarith : c ℓ ω₁ ω₂ + (if ℓ = 0 then p₁ else p₂) *
      (xl + (if ω₁ then h1l else 0) + (if ω₂ then h2l else 0)) < G * (3 * p₂ + 1))
    omega
  -- Block decomposition identity:
  have hdecomp : u2CarrySum g p₁ p₂ Q γ j₀ (B₀ + M') c =
      (1 / (G : ℂ) ^ 3) *
        ∑ xl ∈ range G, ∑ h1l ∈ range G, ∑ h2l ∈ range G,
          ePhase (γ * (locPhase xl h1l h2l : ℝ)) *
            u2CarrySum g p₁ p₂ Q γ (j₀ + B₀) M' (outCarry xl h1l h2l) := by
    have hsplit_sum : ∀ (F : ℕ → ℂ),
        ∑ u ∈ range (g ^ (B₀ + M')), F u = ∑ ul ∈ range G, ∑ uh ∈ range G', F (ul + uh * G) := by
      intro F
      rw [pow_add, mul_comm G G', Finset.sum_comm]
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun u _ => (u / G, u % G)) ?_ ?_ ?_ ?_
      · intro u hu; rw [mem_range] at hu; rw [mem_product, mem_range, mem_range]
        exact ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hu), Nat.mod_lt _ hG_pos⟩
      · intro u₁ _ u₂ _ heq
        have h1 : u₁ / G = u₂ / G := congrArg Prod.fst heq
        have h2 : u₁ % G = u₂ % G := congrArg Prod.snd heq
        have hd1 := Nat.div_add_mod u₁ G; have hd2 := Nat.div_add_mod u₂ G; rw [h1, h2] at hd1; linarith
      · intro ⟨uh, ul⟩ hmem; rw [mem_product, mem_range, mem_range] at hmem
        refine ⟨ul + uh * G, mem_range.mpr ?_, ?_⟩
        · have : (uh + 1) * G ≤ G' * G := Nat.mul_le_mul_right G hmem.1
          nlinarith
        · ext
          · simp [Nat.add_mul_div_right _ _ hG_pos, Nat.div_eq_of_lt hmem.2]
          · simp [Nat.mod_eq_of_lt hmem.2]
      · intro u _; congr 1
        have hd := Nat.div_add_mod u G; rw [mul_comm (u / G) G]; linarith
    unfold u2CarrySum
    rw [hsplit_sum]
    simp_rw [hsplit_sum]
    have hpow_C : ((g ^ (B₀ + M') : ℕ) : ℂ) ^ 3 = (G : ℂ) ^ 3 * (G' : ℂ) ^ 3 := by
      dsimp [G, G']; rw [pow_add]; push_cast; ring
    rw [hpow_C]
    have hcoef : (1 / ((G : ℂ) ^ 3 * (G' : ℂ) ^ 3)) = (1 / (G : ℂ) ^ 3) * (1 / (G' : ℂ) ^ 3) := by
      ring
    rw [hcoef, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xl _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h1l _ => ?_
    have hswap : ∀ (F : ℕ → ℕ → ℕ → ℕ → ℂ),
        (1 / (G' : ℂ) ^ 3) * ∑ xh ∈ range G', ∑ h1h ∈ range G', ∑ h2l ∈ range G, ∑ h2h ∈ range G', F xh h1h h2l h2h =
        ∑ h2l ∈ range G, (1 / (G' : ℂ) ^ 3) * ∑ xh ∈ range G', ∑ h1h ∈ range G', ∑ h2h ∈ range G', F xh h1h h2l h2h := by
      intro F
      have h1 : ∑ xh ∈ range G', ∑ h1h ∈ range G', ∑ h2l ∈ range G, ∑ h2h ∈ range G', F xh h1h h2l h2h =
          ∑ h2l ∈ range G, ∑ xh ∈ range G', ∑ h1h ∈ range G', ∑ h2h ∈ range G', F xh h1h h2l h2h := by
        have ha : ∀ xh, ∑ h1h ∈ range G', ∑ h2l ∈ range G, ∑ h2h ∈ range G', F xh h1h h2l h2h =
            ∑ h2l ∈ range G, ∑ h1h ∈ range G', ∑ h2h ∈ range G', F xh h1h h2l h2h := fun xh => Finset.sum_comm
        simp_rw [ha]; exact Finset.sum_comm
      rw [h1, Finset.mul_sum]
    rw [hswap]
    refine Finset.sum_congr rfl fun h2l _ => ?_
    have hfactor_in : ∀ (xh h1h h2h : ℕ),
        let f (ℓ : Fin 2) (ω₁ ω₂ : Bool) : ℕ :=
          let p := if ℓ = 0 then p₁ else p₂
          c ℓ ω₁ ω₂ + p * ((xl + xh * G) + (if ω₁ then h1l + h1h * G else 0) + (if ω₂ then h2l + h2h * G else 0))
        let ph (ω₁ ω₂ : Bool) : ℤ :=
          WTrunc g (B₀ + M') (fun i => Q (j₀ + i)) (f 0 ω₁ ω₂) -
          WTrunc g (B₀ + M') (fun i => Q (j₀ + i)) (f 1 ω₁ ω₂)
        let f' (ℓ : Fin 2) (ω₁ ω₂ : Bool) : ℕ :=
          let p := if ℓ = 0 then p₁ else p₂
          outCarry xl h1l h2l ℓ ω₁ ω₂ + p * (xh + (if ω₁ then h1h else 0) + (if ω₂ then h2h else 0))
        let ph' (ω₁ ω₂ : Bool) : ℤ :=
          WTrunc g M' (fun i => Q (j₀ + B₀ + i)) (f' 0 ω₁ ω₂) -
          WTrunc g M' (fun i => Q (j₀ + B₀ + i)) (f' 1 ω₁ ω₂)
        ePhase (γ * ((ph false false - ph true false - ph false true + ph true true : ℤ) : ℝ)) =
        ePhase (γ * (locPhase xl h1l h2l : ℝ)) *
          ePhase (γ * ((ph' false false - ph' true false - ph' false true + ph' true true : ℤ) : ℝ)) := by
      intro xh h1h h2h f ph f' ph'
      have hf_split : ∀ ℓ ω₁ ω₂,
          WTrunc g (B₀ + M') (fun i => Q (j₀ + i)) (f ℓ ω₁ ω₂) =
            WTrunc g B₀ (fun i => Q (j₀ + i))
              (c ℓ ω₁ ω₂ + (if ℓ = 0 then p₁ else p₂) * (xl + (if ω₁ then h1l else 0) + (if ω₂ then h2l else 0))) +
            WTrunc g M' (fun i => Q (j₀ + B₀ + i)) (f' ℓ ω₁ ω₂) := by
        intro ℓ ω₁ ω₂
        rw [WTrunc_add_block g B₀ M' hg]
        set p := if ℓ = 0 then p₁ else p₂
        have hf_eq : f ℓ ω₁ ω₂ =
            (c ℓ ω₁ ω₂ + p * (xl + (if ω₁ then h1l else 0) + (if ω₂ then h2l else 0))) +
            (p * (xh + (if ω₁ then h1h else 0) + (if ω₂ then h2h else 0))) * G := by
          dsimp [f, p]; split_ifs <;> ring
        congr 1
        · rw [← WTrunc_mod g B₀ hg, ← WTrunc_mod g B₀ hg _ (c ℓ ω₁ ω₂ + p * _)]
          congr 1; rw [hf_eq]; exact Nat.add_mul_mod_self_right _ _ G
        · have hdiv : f ℓ ω₁ ω₂ / G = f' ℓ ω₁ ω₂ := by
            rw [hf_eq, Nat.add_mul_div_right _ _ hG_pos]
          rw [hdiv]
          have hQ_eq : (fun i => Q (j₀ + (B₀ + i))) = (fun i => Q (j₀ + B₀ + i)) := by
            ext i; congr 1; omega
          rw [hQ_eq]
      rw [← ePhase_add]; congr 1
      dsimp only [ph, ph', locPhase]
      simp only [hf_split]
      push_cast; ring
    rw [mul_left_comm (ePhase (γ * (locPhase xl h1l h2l : ℝ)))]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xh _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h1h _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h2h _ => hfactor_in xh h1h h2h
  rw [hdecomp]
  -- Now pair the two special triples T₀ = (g^m₀ * y₀, 0, g^m₀ * (y₁ - y₀)) and T₁ = (g^m₀ * y₀, g^m₀, g^m₀ * (y₁ - y₀))!
  set T₀ : ℕ × ℕ × ℕ := (g ^ m₀ * y₀, 0, g ^ m₀ * (y₁ - y₀))
  set T₁ : ℕ × ℕ × ℕ := (g ^ m₀ * y₀, g ^ m₀, g ^ m₀ * (y₁ - y₀))
  have hT₀_mem : T₀ ∈ (range G) ×ˢ ((range G) ×ˢ (range G)) := by
    rw [mem_product, mem_product, mem_range, mem_range, mem_range]
    have hpow : G = g ^ m₀ * g ^ B₁ := by dsimp [G, B₀]; rw [pow_add]
    refine ⟨?_, hG_pos, ?_⟩
    · rw [hpow]; exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega : 0 < g) _)
    · rw [hpow]; exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega : 0 < g) _)
  have hT₁_mem : T₁ ∈ (range G) ×ˢ ((range G) ×ˢ (range G)) := by
    rw [mem_product, mem_product, mem_range, mem_range, mem_range]
    have hpow : G = g ^ m₀ * g ^ B₁ := by dsimp [G, B₀]; rw [pow_add]
    refine ⟨?_, ?_, ?_⟩
    · rw [hpow]; exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega : 0 < g) _)
    · rw [hpow]; exact lt_mul_of_one_lt_right (pow_pos (by omega : 0 < g) _) (one_lt_pow₀ (by omega) (by dsimp [B₁]; omega))
    · rw [hpow]; exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega : 0 < g) _)
  have hT_ne : T₀ ≠ T₁ := by
    intro h; have := congrArg (fun p => p.2.1) h
    have hpos : 0 < g ^ m₀ := pow_pos (by omega : 0 < g) m₀
    dsimp [T₀, T₁] at this; omega
  -- Key property 1: outCarry T₀ = outCarry T₁!
  have hout_eq : outCarry T₀.1 T₀.2.1 T₀.2.2 = outCarry T₁.1 T₁.2.1 T₁.2.2 := by
    ext ℓ ω₁ ω₂
    dsimp [outCarry, T₀, T₁]
    have hpow : G = g ^ m₀ * g ^ B₁ := by dsimp [G, B₀]; rw [pow_add]
    have hc_lt : ∀ ℓ' ω₁' ω₂', c ℓ' ω₁' ω₂' < g ^ m₀ := fun ℓ' ω₁' ω₂' => lt_of_le_of_lt (hc_le ℓ' ω₁' ω₂') hm₀
    have hdiv_gm0 : ∀ (c0 u : ℕ), c0 < g ^ m₀ → (c0 + u * g ^ m₀) / G = u / g ^ B₁ := fun c0 u hc0 => by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (pow_pos (by omega : 0 < g) m₀),
        Nat.div_eq_of_lt hc0, zero_add]
    cases ω₁ <;> cases ω₂ <;> fin_cases ℓ <;> simp only [add_zero, Fin.isValue, ↓reduceIte, Bool.false_eq_true]
    · change (c 0 true false + p₁ * (g ^ m₀ * y₀)) / G = (c 0 true false + p₁ * (g ^ m₀ * y₀ + g ^ m₀)) / G
      rw [show p₁ * (g ^ m₀ * y₀ + g ^ m₀) = (p₁ * (y₀ + 1)) * g ^ m₀ by ring,
          show p₁ * (g ^ m₀ * y₀) = (p₁ * y₀) * g ^ m₀ by ring,
          hdiv_gm0 _ _ (hc_lt 0 true false), hdiv_gm0 _ _ (hc_lt 0 true false), hp1_0]
    · change (c 1 true false + p₂ * (g ^ m₀ * y₀)) / G = (c 1 true false + p₂ * (g ^ m₀ * y₀ + g ^ m₀)) / G
      rw [show p₂ * (g ^ m₀ * y₀ + g ^ m₀) = (p₂ * (y₀ + 1)) * g ^ m₀ by ring,
          show p₂ * (g ^ m₀ * y₀) = (p₂ * y₀) * g ^ m₀ by ring,
          hdiv_gm0 _ _ (hc_lt 1 true false), hdiv_gm0 _ _ (hc_lt 1 true false), hp2_0]
    · change (c 0 true true + p₁ * (g ^ m₀ * y₀ + g ^ m₀ * (y₁ - y₀))) / G =
          (c 0 true true + p₁ * (g ^ m₀ * y₀ + g ^ m₀ + g ^ m₀ * (y₁ - y₀))) / G
      rw [show p₁ * (g ^ m₀ * y₀ + g ^ m₀ + g ^ m₀ * (y₁ - y₀)) = (p₁ * (y₁ + 1)) * g ^ m₀ by
            zify [hy01.le]; ring,
          show p₁ * (g ^ m₀ * y₀ + g ^ m₀ * (y₁ - y₀)) = (p₁ * y₁) * g ^ m₀ by
            zify [hy01.le]; ring,
          hdiv_gm0 _ _ (hc_lt 0 true true), hdiv_gm0 _ _ (hc_lt 0 true true), hp1_1]
    · change (c 1 true true + p₂ * (g ^ m₀ * y₀ + g ^ m₀ * (y₁ - y₀))) / G =
          (c 1 true true + p₂ * (g ^ m₀ * y₀ + g ^ m₀ + g ^ m₀ * (y₁ - y₀))) / G
      rw [show p₂ * (g ^ m₀ * y₀ + g ^ m₀ + g ^ m₀ * (y₁ - y₀)) = (p₂ * (y₁ + 1)) * g ^ m₀ by
            zify [hy01.le]; ring,
          show p₂ * (g ^ m₀ * y₀ + g ^ m₀ * (y₁ - y₀)) = (p₂ * y₁) * g ^ m₀ by
            zify [hy01.le]; ring,
          hdiv_gm0 _ _ (hc_lt 1 true true), hdiv_gm0 _ _ (hc_lt 1 true true), hp2_1]
  -- Key property 2: locPhase T₁ - locPhase T₀ = ± Q_blk!
  have hphase_diff : locPhase T₁.1 T₁.2.1 T₁.2.2 - locPhase T₀.1 T₀.2.1 T₀.2.2 = Q_blk ∨
      locPhase T₁.1 T₁.2.1 T₁.2.2 - locPhase T₀.1 T₀.2.1 T₀.2.2 = -Q_blk := by
    have hW_split : ∀ (c0 u : ℕ), c0 < g ^ m₀ →
        WTrunc g B₀ (fun i => Q (j₀ + i)) (c0 + u * g ^ m₀) =
          WTrunc g m₀ (fun i => Q (j₀ + i)) c0 +
          WTrunc g B₁ (fun i => Q (j₀ + m₀ + i)) u := by
      intro c0 u hc0
      dsimp [B₀]
      rw [WTrunc_add_block g m₀ B₁ hg]
      congr 1
      · rw [← WTrunc_mod g m₀ hg, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc0]
      · rw [Nat.add_mul_div_right _ _ (pow_pos (by omega : 0 < g) m₀), Nat.div_eq_of_lt hc0, zero_add]
        have hQ_eq : (fun i => Q (j₀ + (m₀ + i))) = (fun i => Q (j₀ + m₀ + i)) := by ext i; congr 1; omega
        rw [hQ_eq]
    have hpsi_eq : ∀ y, WTrunc g B₁ (fun i => Q (j₀ + m₀ + i)) (p₁ * y) -
        WTrunc g B₁ (fun i => Q (j₀ + m₀ + i)) (p₂ * y) = psiWeighted g B₁ p₁ p₂ (j₀ + m₀) Q y := by
      intro y; unfold WTrunc psiWeighted
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hc_lt : ∀ ℓ ω₁ ω₂, c ℓ ω₁ ω₂ < g ^ m₀ := fun ℓ ω₁ ω₂ => lt_of_le_of_lt (hc_le ℓ ω₁ ω₂) hm₀
    have hT0_eq : ∀ (ℓ : Fin 2) (ω₁ ω₂ : Bool),
        let p := if ℓ = 0 then p₁ else p₂
        p * (g ^ m₀ * y₀ + (if ω₁ then 0 else 0) + (if ω₂ then g ^ m₀ * (y₁ - y₀) else 0)) =
        (p * (if ω₂ then y₁ else y₀)) * g ^ m₀ := by
      intro ℓ ω₁ ω₂ p; cases ω₁ <;> cases ω₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      · ring
      · zify [hy01.le]; ring
      · ring
      · zify [hy01.le]; ring
    have hT1_eq : ∀ (ℓ : Fin 2) (ω₁ ω₂ : Bool),
        let p := if ℓ = 0 then p₁ else p₂
        p * (g ^ m₀ * y₀ + (if ω₁ then g ^ m₀ else 0) + (if ω₂ then g ^ m₀ * (y₁ - y₀) else 0)) =
        (p * ((if ω₂ then y₁ else y₀) + (if ω₁ then 1 else 0))) * g ^ m₀ := by
      intro ℓ ω₁ ω₂ p; cases ω₁ <;> cases ω₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      · ring
      · zify [hy01.le]; ring
      · ring
      · zify [hy01.le]; ring
    have hdiff_exact : locPhase T₁.1 T₁.2.1 T₁.2.2 - locPhase T₀.1 T₀.2.1 T₀.2.2 =
        (psiWeighted g B₁ p₁ p₂ (j₀ + m₀) Q (y₁ + 1) - psiWeighted g B₁ p₁ p₂ (j₀ + m₀) Q y₁) -
        (psiWeighted g B₁ p₁ p₂ (j₀ + m₀) Q (y₀ + 1) - psiWeighted g B₁ p₁ p₂ (j₀ + m₀) Q y₀) := by
      dsimp only [locPhase, T₀, T₁]
      rw [hT1_eq 0 false false, hT1_eq 1 false false, hT1_eq 0 true false, hT1_eq 1 true false,
          hT1_eq 0 false true, hT1_eq 1 false true, hT1_eq 0 true true, hT1_eq 1 true true,
          hT0_eq 0 false false, hT0_eq 1 false false, hT0_eq 0 true false, hT0_eq 1 true false,
          hT0_eq 0 false true, hT0_eq 1 false true, hT0_eq 0 true true, hT0_eq 1 true true]
      have h21 : (2 : ℕ) ≠ 1 := by decide
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Fin.isValue, Fin.one_eq_zero_iff, h21]
      rw [hW_split _ _ (hc_lt 0 false false), hW_split _ _ (hc_lt 1 false false),
          hW_split _ _ (hc_lt 0 true false), hW_split _ _ (hc_lt 1 true false),
          hW_split _ _ (hc_lt 0 false true), hW_split _ _ (hc_lt 1 false true),
          hW_split _ _ (hc_lt 0 true true), hW_split _ _ (hc_lt 1 true true),
          hW_split _ _ (hc_lt 0 true false), hW_split _ _ (hc_lt 1 true false),
          hW_split _ _ (hc_lt 0 true true), hW_split _ _ (hc_lt 1 true true)]
      have h1 := hpsi_eq y₀; have h2 := hpsi_eq (y₀ + 1)
      have h3 := hpsi_eq y₁; have h4 := hpsi_eq (y₁ + 1)
      linarith
    rw [hdiff_exact]; exact hQ_pm
  -- Combine triple sum over S = range G ×ˢ (range G ×ˢ range G), isolate {T₀, T₁}, apply norm_ePhase_add_le!
  set S := (range G) ×ˢ ((range G) ×ˢ (range G))
  let term : ℕ × ℕ × ℕ → ℂ := fun p =>
    ePhase (γ * (locPhase p.1 p.2.1 p.2.2 : ℝ)) *
      u2CarrySum g p₁ p₂ Q γ (j₀ + B₀) M' (outCarry p.1 p.2.1 p.2.2)
  have hsum_eq : ∑ xl ∈ range G, ∑ h1l ∈ range G, ∑ h2l ∈ range G,
      ePhase (γ * (locPhase xl h1l h2l : ℝ)) *
        u2CarrySum g p₁ p₂ Q γ (j₀ + B₀) M' (outCarry xl h1l h2l) =
      ∑ p ∈ S, term p := by
    symm; dsimp [S, term]; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun xl _ => by rw [Finset.sum_product]
  rw [hsum_eq, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
  have hS_split : ∑ p ∈ S, term p = (term T₀ + term T₁) + ∑ p ∈ S.erase T₀ |>.erase T₁, term p := by
    have h1 := Finset.add_sum_erase S term hT₀_mem
    have hT₁_er : T₁ ∈ S.erase T₀ := mem_erase.mpr ⟨hT_ne.symm, hT₁_mem⟩
    have h2 := Finset.add_sum_erase (S.erase T₀) term hT₁_er
    rw [← h1, ← h2]; ring
  have hpair_norm : ‖term T₀ + term T₁‖ ≤ (2 - 4 * (distInt (γ * (Q_blk : ℝ))) ^ 2) * U := by
    dsimp [term]
    rw [← hout_eq, ← add_mul, norm_mul]
    have hU0 : ‖u2CarrySum g p₁ p₂ Q γ (j₀ + B₀) M' (outCarry T₀.1 T₀.2.1 T₀.2.2)‖ ≤ U := by
      apply hU; intro ℓ ω₁ ω₂
      rw [mem_product, mem_product, mem_range, mem_range, mem_range] at hT₀_mem
      exact hout_le _ hT₀_mem.1 _ hT₀_mem.2.1 _ hT₀_mem.2.2 ℓ ω₁ ω₂
    have hdist_eq : distInt (γ * (locPhase T₀.1 T₀.2.1 T₀.2.2 : ℝ) - γ * (locPhase T₁.1 T₁.2.1 T₁.2.2 : ℝ)) =
        distInt (γ * (Q_blk : ℝ)) := by
      have hsub : γ * (locPhase T₀.1 T₀.2.1 T₀.2.2 : ℝ) - γ * (locPhase T₁.1 T₁.2.1 T₁.2.2 : ℝ) =
          -(γ * ((locPhase T₁.1 T₁.2.1 T₁.2.2 - locPhase T₀.1 T₀.2.1 T₀.2.2 : ℤ) : ℝ)) := by push_cast; ring
      rw [hsub, distInt_neg]
      rcases hphase_diff with h | h
      · rw [h]
      · rw [h]; push_cast; rw [mul_neg, distInt_neg]
    have hph_bd := norm_ePhase_add_le (γ * (locPhase T₀.1 T₀.2.1 T₀.2.2 : ℝ)) (γ * (locPhase T₁.1 T₁.2.1 T₁.2.2 : ℝ))
    rw [hdist_eq] at hph_bd
    exact mul_le_mul hph_bd hU0 (norm_nonneg _) (by
      have := distInt_le_half (γ * (Q_blk : ℝ)); nlinarith [distInt_nonneg (γ * (Q_blk : ℝ))])
  have hrest_norm : ‖∑ p ∈ (S.erase T₀).erase T₁, term p‖ ≤ ((G : ℝ) ^ 3 - 2) * U := by
    have hcard : ((S.erase T₀).erase T₁).card = G ^ 3 - 2 := by
      have hT₁_er : T₁ ∈ S.erase T₀ := mem_erase.mpr ⟨hT_ne.symm, hT₁_mem⟩
      rw [Finset.card_erase_of_mem hT₁_er, Finset.card_erase_of_mem hT₀_mem]
      have hScard : S.card = G ^ 3 := by dsimp [S]; simp [pow_three]
      rw [hScard]; omega
    have hG3_ge2 : 2 ≤ G ^ 3 := by
      have h1 : 2 ≤ G := le_trans (by rw [pow_one]; exact hg : 2 ≤ g ^ 1) (Nat.pow_le_pow_right (by omega) (by dsimp [B₀, B₁]; omega))
      nlinarith [pow_pos (by omega : 0 < G) 2, show G ^ 3 = G * G * G by ring]
    calc ‖∑ p ∈ (S.erase T₀).erase T₁, term p‖
        ≤ ∑ p ∈ (S.erase T₀).erase T₁, ‖term p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ (S.erase T₀).erase T₁, U := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpS : p ∈ S := mem_of_mem_erase (mem_of_mem_erase hp)
          rw [mem_product, mem_product, mem_range, mem_range, mem_range] at hpS
          dsimp [term]; rw [norm_mul, ePhase_norm, one_mul]
          exact hU _ (hout_le _ hpS.1 _ hpS.2.1 _ hpS.2.2)
      _ = (((S.erase T₀).erase T₁).card : ℝ) * U := by simp
      _ = ((G : ℝ) ^ 3 - 2) * U := by rw [hcard]; push_cast [hG3_ge2]; ring
  have htot : ‖∑ p ∈ S, term p‖ ≤ ((G : ℝ) ^ 3 - 4 * (distInt (γ * (Q_blk : ℝ))) ^ 2) * U := by
    rw [hS_split]
    calc ‖(term T₀ + term T₁) + ∑ p ∈ (S.erase T₀).erase T₁, term p‖
        ≤ ‖term T₀ + term T₁‖ + ‖∑ p ∈ (S.erase T₀).erase T₁, term p‖ := norm_add_le _ _
      _ ≤ (2 - 4 * (distInt (γ * (Q_blk : ℝ))) ^ 2) * U + ((G : ℝ) ^ 3 - 2) * U := add_le_add hpair_norm hrest_norm
      _ = ((G : ℝ) ^ 3 - 4 * (distInt (γ * (Q_blk : ℝ))) ^ 2) * U := by ring
  have hG3_pos : (0 : ℝ) < (G : ℝ) ^ 3 := by positivity
  have hG3_eq : (G : ℝ) ^ 3 = (g : ℝ) ^ (3 * B₀) := by
    dsimp [G]; push_cast; rw [← pow_mul, mul_comm B₀ 3]
  calc 1 / (G : ℝ) ^ 3 * ‖∑ p ∈ S, term p‖
      ≤ 1 / (G : ℝ) ^ 3 * (((G : ℝ) ^ 3 - 4 * (distInt (γ * (Q_blk : ℝ))) ^ 2) * U) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = (1 - 4 * (distInt (γ * (Q_blk : ℝ))) ^ 2 / (g : ℝ) ^ (3 * B₀)) * U := by
        rw [hG3_eq]; field_simp [show (g : ℝ) ^ (3 * B₀) ≠ 0 by positivity]

/-- **Inductive Multi-Block Transfer Bound**: Over `J` blocks of width `B₀`,
`‖u2CarrySum ... j₀ (J * B₀ + rem) c‖ ≤ ∏ b ∈ range J, (1 - 4 * ‖γ * Q_blk(b)‖^2 / g^{3 B₀})`. -/
theorem norm_u2CarrySum_blocks {g p₁ p₂ m₀ m : ℕ}
    (hg : 2 ≤ g) (hp₁ : 1 ≤ p₁) (hp12 : p₁ < p₂) (hcop : Nat.Coprime (p₁ * p₂) g)
    (hm₀ : 3 * p₂ < g ^ m₀) (hm : p₂ + 1 ≤ g ^ m)
    (Q : ℕ → ℤ) (γ : ℝ) (J rem : ℕ) :
    let B₀ := m₀ + (m + 3)
    ∀ (j₀ : ℕ) (c : Fin 2 → Bool → Bool → ℕ), (∀ ℓ ω₁ ω₂, c ℓ ω₁ ω₂ ≤ 3 * p₂) →
      ‖u2CarrySum g p₁ p₂ Q γ j₀ (J * B₀ + rem) c‖ ≤
        ∏ b ∈ range J,
          (1 - 4 * (distInt (γ * (((g : ℤ) * Q (j₀ + b * B₀ + m₀ + m) - Q (j₀ + b * B₀ + m₀ + m + 1) : ℤ) : ℝ))) ^ 2 /
            (g : ℝ) ^ (3 * B₀)) := by
  intro B₀
  induction J with
  | zero =>
    intro j₀ c _; simp [norm_u2CarrySum_le_one hg]
  | succ J ih =>
    intro j₀ c hc_le
    have hsplit : (J + 1) * B₀ + rem = B₀ + (J * B₀ + rem) := by ring
    rw [hsplit, Finset.prod_range_succ']
    have hprod_nonneg : 0 ≤ ∏ b ∈ range J,
        (1 - 4 * (distInt (γ * (((g : ℤ) * Q (j₀ + (b + 1) * B₀ + m₀ + m) -
          Q (j₀ + (b + 1) * B₀ + m₀ + m + 1) : ℤ) : ℝ))) ^ 2 / (g : ℝ) ^ (3 * B₀)) := by
      refine Finset.prod_nonneg fun b _ => ?_
      have hd := distInt_le_half (γ * (((g : ℤ) * Q (j₀ + (b + 1) * B₀ + m₀ + m) -
          Q (j₀ + (b + 1) * B₀ + m₀ + m + 1) : ℤ) : ℝ))
      have hd0 := distInt_nonneg (γ * (((g : ℤ) * Q (j₀ + (b + 1) * B₀ + m₀ + m) -
          Q (j₀ + (b + 1) * B₀ + m₀ + m + 1) : ℤ) : ℝ))
      have hg1 : (1 : ℝ) ≤ (g : ℝ) ^ (3 * B₀) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ g))
      have hsq : 4 * (distInt (γ * (((g : ℤ) * Q (j₀ + (b + 1) * B₀ + m₀ + m) -
          Q (j₀ + (b + 1) * B₀ + m₀ + m + 1) : ℤ) : ℝ))) ^ 2 ≤ 1 := by nlinarith
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    have hstep := norm_u2CarrySum_block_step (M' := J * B₀ + rem) hg hp₁ hp12 hcop hm₀ hm Q γ hprod_nonneg
      (fun c' hc' => by
        have h := ih (j₀ + B₀) c' hc'
        have heq : ∀ b, j₀ + B₀ + b * B₀ + m₀ + m = j₀ + (b + 1) * B₀ + m₀ + m := fun b => by ring
        have heq2 : ∀ b, j₀ + B₀ + b * B₀ + m₀ + m + 1 = j₀ + (b + 1) * B₀ + m₀ + m + 1 := fun b => by ring
        simpa only [heq, heq2] using h) c hc_le
    have hres : ‖u2CarrySum g p₁ p₂ Q γ j₀ (B₀ + (J * B₀ + rem)) c‖ ≤
        (1 - 4 * (distInt (γ * (((g : ℤ) * Q (j₀ + 0 * B₀ + m₀ + m) - Q (j₀ + 0 * B₀ + m₀ + m + 1) : ℤ) : ℝ))) ^ 2 /
          (g : ℝ) ^ (3 * B₀)) *
        ∏ b ∈ range J,
          (1 - 4 * (distInt (γ * (((g : ℤ) * Q (j₀ + (b + 1) * B₀ + m₀ + m) - Q (j₀ + (b + 1) * B₀ + m₀ + m + 1) : ℤ) : ℝ))) ^ 2 /
            (g : ℝ) ^ (3 * B₀)) := by
      simpa only [zero_mul, add_zero] using hstep
    exact hres.trans_eq (mul_comm _ _)

/-! ## 4. Lemma `lem:twomult_u2`: Parts (a) and (b) -/

/-- **Paper: D14 §2, Lemma `lem:twomult_u2` (Part (a): Unweighted Cyclic `U^2` Uniformity)**:
For `g ≥ 2`, `1 ≤ p₁ < p₂` with `Nat.Coprime (p₁ * p₂) g`, `3 * p₂ < g ^ m₀`, `p₂ + 1 ≤ g ^ m`,
`B₀ = m₀ + (m + 3)`, `M₀ ≥ B₀`, `L = g ^ M₀`, `J = M₀ / B₀`, and `γ : ℝ`:
for `F(z) = e(γ (s_{g, M₀}(p₁ z) - s_{g, M₀}(p₂ z)))`,
1. `‖u2Norm4 L F‖ ≤ (1 - 4 * distInt ((g - 1) * γ)^2 / g^{3 B₀}) ^ J`,
2. for every `r < L`, `‖fourierCoeff L F r‖^2 ≤ Real.sqrt ‖u2Norm4 L F‖ ≤ (1 - 4 * distInt ((g - 1) * γ)^2 / g^{3 B₀}) ^ ((J : ℝ) / 2)`. -/
theorem lem_twomult_u2_a {g p₁ p₂ m₀ m M₀ : ℕ}
    (hg : 2 ≤ g) (hp₁ : 1 ≤ p₁) (hp12 : p₁ < p₂) (hcop : Nat.Coprime (p₁ * p₂) g)
    (hm₀ : 3 * p₂ < g ^ m₀) (hm : p₂ + 1 ≤ g ^ m) (γ : ℝ) :
    let B₀ := m₀ + (m + 3)
    let L := g ^ M₀
    let J := M₀ / B₀
    let Δ₁ := distInt (((g : ℝ) - 1) * γ)
    let F : ℕ → ℂ := fun z => ePhase (γ * ((gSumTrunc g M₀ (p₁ * z) : ℤ) - (gSumTrunc g M₀ (p₂ * z) : ℤ)))
    ‖u2Norm4 L F‖ ≤ (1 - 4 * Δ₁ ^ 2 / (g : ℝ) ^ (3 * B₀)) ^ J ∧
    ∀ r < L, ‖fourierCoeff L F r‖ ^ 2 ≤ (1 - 4 * Δ₁ ^ 2 / (g : ℝ) ^ (3 * B₀)) ^ ((J : ℝ) / 2) := by
  intro B₀ L J Δ₁ F
  have hB₀_pos : 0 < B₀ := by dsimp [B₀]; omega
  have hM₀_eq : M₀ = J * B₀ + M₀ % B₀ := by
    have := Nat.div_add_mod M₀ B₀; dsimp [J]; linarith
  have hW_eq : ∀ n, WTrunc g M₀ (fun _ => 1) n = (gSumTrunc g M₀ n : ℤ) := fun n => by
    unfold WTrunc gSumTrunc; simp
  have hF_eq : F = fun z => ePhase (γ * ((WTrunc g M₀ (fun _ => 1) (p₁ * z) - WTrunc g M₀ (fun _ => 1) (p₂ * z) : ℤ) : ℝ)) := by
    ext z; dsimp [F]; simp only [hW_eq]; push_cast; rfl
  have hu2_bd : ‖u2Norm4 L F‖ ≤ (1 - 4 * Δ₁ ^ 2 / (g : ℝ) ^ (3 * B₀)) ^ J := by
    rw [hF_eq, ← u2CarrySum_zero_eq_u2Norm4 hg (fun _ => 1) γ]
    have h := norm_u2CarrySum_blocks hg hp₁ hp12 hcop hm₀ hm (fun _ => 1) γ J (M₀ % B₀) 0
      (fun _ _ _ => 0) (fun _ _ _ => Nat.zero_le _)
    rw [← hM₀_eq] at h
    have hconst : ∀ b ∈ range J,
        1 - 4 * (distInt (γ * (((g : ℤ) * 1 - 1 : ℤ) : ℝ))) ^ 2 / (g : ℝ) ^ (3 * B₀) =
        1 - 4 * Δ₁ ^ 2 / (g : ℝ) ^ (3 * B₀) := by
      intro b _; congr 2; dsimp [Δ₁]; congr 1; push_cast; ring
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_range] at h
    exact h
  refine ⟨hu2_bd, fun r hr => ?_⟩
  have hL_pos : 0 < L := pow_pos (by omega : 0 < g) M₀
  have hfour := (fourier_pow_four_le_u2Norm4 hL_pos F).2 r hr
  have hbase_nonneg : 0 ≤ 1 - 4 * Δ₁ ^ 2 / (g : ℝ) ^ (3 * B₀) := by
    have hd := distInt_le_half (((g : ℝ) - 1) * γ)
    have hd0 := distInt_nonneg (((g : ℝ) - 1) * γ)
    have hg1 : (1 : ℝ) ≤ (g : ℝ) ^ (3 * B₀) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ g))
    rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  have hsq : ‖fourierCoeff L F r‖ ^ 2 ≤ Real.sqrt ((1 - 4 * Δ₁ ^ 2 / (g : ℝ) ^ (3 * B₀)) ^ J) := by
    calc ‖fourierCoeff L F r‖ ^ 2
        = Real.sqrt ((‖fourierCoeff L F r‖ ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ = Real.sqrt (‖fourierCoeff L F r‖ ^ 4) := by congr 1; ring
      _ ≤ Real.sqrt ‖u2Norm4 L F‖ := Real.sqrt_le_sqrt hfour
      _ ≤ Real.sqrt ((1 - 4 * Δ₁ ^ 2 / (g : ℝ) ^ (3 * B₀)) ^ J) := Real.sqrt_le_sqrt hu2_bd
  have hsqrt_eq : Real.sqrt ((1 - 4 * Δ₁ ^ 2 / (g : ℝ) ^ (3 * B₀)) ^ J) =
      (1 - 4 * Δ₁ ^ 2 / (g : ℝ) ^ (3 * B₀)) ^ ((J : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hbase_nonneg]; congr 1; ring
  rw [← hsqrt_eq]; exact hsq

/-- **Paper: D14 §2, Lemma `lem:twomult_u2` (Part (b): Position-Weighted Cyclic `U^2` Uniformity)**:
For `g ≥ 2`, `1 ≤ p₁ < p₂` with `Nat.Coprime (p₁ * p₂) g`, `3 * p₂ < g ^ m₀`, `p₂ + 1 ≤ g ^ m`,
`B₀ = m₀ + (m + 3)`, `M₀ : ℕ`, `L = g ^ M₀`, `J = M₀ / B₀`, any `Q₁ : ℕ → ℤ`, and any `γ₁ : ℝ`:
setting `Q_blk(b) := g * Q₁(b * B₀ + m₀ + m) - Q₁(b * B₀ + m₀ + m + 1)` and
`F^{(W)}(z) = e(γ₁ (W_{Q₁, M₀}(p₁ z) - W_{Q₁, M₀}(p₂ z)))`,
1. `‖u2Norm4 L F^{(W)}‖ ≤ Real.exp (-(4 / g^{3 B₀}) * ∑ b ∈ range J, distInt (γ₁ * Q_blk b)^2)`,
2. for every `r < L`, `‖fourierCoeff L F^{(W)} r‖^2 ≤ Real.exp (-(2 / g^{3 B₀}) * ∑ b ∈ range J, distInt (γ₁ * Q_blk b)^2)`. -/
theorem lem_twomult_u2_b {g p₁ p₂ m₀ m M₀ : ℕ}
    (hg : 2 ≤ g) (hp₁ : 1 ≤ p₁) (hp12 : p₁ < p₂) (hcop : Nat.Coprime (p₁ * p₂) g)
    (hm₀ : 3 * p₂ < g ^ m₀) (hm : p₂ + 1 ≤ g ^ m)
    (Q₁ : ℕ → ℤ) (γ₁ : ℝ) :
    let B₀ := m₀ + (m + 3)
    let L := g ^ M₀
    let J := M₀ / B₀
    let Q_blk : ℕ → ℤ := fun b => (g : ℤ) * Q₁ (b * B₀ + m₀ + m) - Q₁ (b * B₀ + m₀ + m + 1)
    let F_W : ℕ → ℂ := fun z =>
      ePhase (γ₁ * ((WTrunc g M₀ Q₁ (p₁ * z) - WTrunc g M₀ Q₁ (p₂ * z) : ℤ) : ℝ))
    ‖u2Norm4 L F_W‖ ≤
      Real.exp (-(4 / (g : ℝ) ^ (3 * B₀)) * ∑ b ∈ range J, (distInt (γ₁ * (Q_blk b : ℝ))) ^ 2) ∧
    ∀ r < L, ‖fourierCoeff L F_W r‖ ^ 2 ≤
      Real.exp (-(2 / (g : ℝ) ^ (3 * B₀)) * ∑ b ∈ range J, (distInt (γ₁ * (Q_blk b : ℝ))) ^ 2) := by
  intro B₀ L J Q_blk F_W
  have hB₀_pos : 0 < B₀ := by dsimp [B₀]; omega
  have hM₀_eq : M₀ = J * B₀ + M₀ % B₀ := by
    have := Nat.div_add_mod M₀ B₀; dsimp [J]; linarith
  have hu2_bd : ‖u2Norm4 L F_W‖ ≤
      Real.exp (-(4 / (g : ℝ) ^ (3 * B₀)) * ∑ b ∈ range J, (distInt (γ₁ * (Q_blk b : ℝ))) ^ 2) := by
    rw [← u2CarrySum_zero_eq_u2Norm4 hg Q₁ γ₁]
    have h := norm_u2CarrySum_blocks hg hp₁ hp12 hcop hm₀ hm Q₁ γ₁ J (M₀ % B₀) 0
      (fun _ _ _ => 0) (fun _ _ _ => Nat.zero_le _)
    rw [← hM₀_eq] at h
    simp only [zero_add] at h
    have hprod_le : ∀ (N : ℕ), ∏ b ∈ range N, (1 - 4 * (distInt (γ₁ * (Q_blk b : ℝ))) ^ 2 / (g : ℝ) ^ (3 * B₀)) ≤
        ∏ b ∈ range N, Real.exp (-(4 * (distInt (γ₁ * (Q_blk b : ℝ))) ^ 2 / (g : ℝ) ^ (3 * B₀))) := by
      intro N; induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        refine mul_le_mul ih ?_ ?_ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        · have h1 := Real.add_one_le_exp (-(4 * (distInt (γ₁ * (Q_blk N : ℝ))) ^ 2 / (g : ℝ) ^ (3 * B₀)))
          linarith
        · have hd := distInt_le_half (γ₁ * (Q_blk N : ℝ))
          have hd0 := distInt_nonneg (γ₁ * (Q_blk N : ℝ))
          have hg1 : (1 : ℝ) ≤ (g : ℝ) ^ (3 * B₀) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ g))
          rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
    calc ‖u2CarrySum g p₁ p₂ Q₁ γ₁ 0 M₀ (fun _ _ _ => 0)‖
        ≤ ∏ b ∈ range J, (1 - 4 * (distInt (γ₁ * (Q_blk b : ℝ))) ^ 2 / (g : ℝ) ^ (3 * B₀)) := h
      _ ≤ ∏ b ∈ range J, Real.exp (-(4 * (distInt (γ₁ * (Q_blk b : ℝ))) ^ 2 / (g : ℝ) ^ (3 * B₀))) := hprod_le J
      _ = Real.exp (∑ b ∈ range J, -(4 * (distInt (γ₁ * (Q_blk b : ℝ))) ^ 2 / (g : ℝ) ^ (3 * B₀))) := by
          rw [Real.exp_sum]
      _ = Real.exp (-(4 / (g : ℝ) ^ (3 * B₀)) * ∑ b ∈ range J, (distInt (γ₁ * (Q_blk b : ℝ))) ^ 2) := by
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
  refine ⟨hu2_bd, fun r hr => ?_⟩
  have hL_pos : 0 < L := pow_pos (by omega : 0 < g) M₀
  have hfour := (fourier_pow_four_le_u2Norm4 hL_pos F_W).2 r hr
  calc ‖fourierCoeff L F_W r‖ ^ 2
      = Real.sqrt ((‖fourierCoeff L F_W r‖ ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ = Real.sqrt (‖fourierCoeff L F_W r‖ ^ 4) := by congr 1; ring
    _ ≤ Real.sqrt ‖u2Norm4 L F_W‖ := Real.sqrt_le_sqrt hfour
    _ ≤ Real.sqrt (Real.exp (-(4 / (g : ℝ) ^ (3 * B₀)) * ∑ b ∈ range J, (distInt (γ₁ * (Q_blk b : ℝ))) ^ 2)) :=
        Real.sqrt_le_sqrt hu2_bd
    _ = Real.exp (-(2 / (g : ℝ) ^ (3 * B₀)) * ∑ b ∈ range J, (distInt (γ₁ * (Q_blk b : ℝ))) ^ 2) := by
        rw [← Real.exp_half]; congr 1; ring

#print axioms fourier_pow_four_le_u2Norm4
#print axioms lem_twomult_u2_a
#print axioms lem_twomult_u2_b

end DigitSums.D14TwoMultU2
