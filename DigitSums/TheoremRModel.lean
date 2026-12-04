import DigitSums.FewRunsMoments
import DigitSums.ClassificationBound

/-!
# Paper III, Section 9 (Theorem R): the model integral, in discrete form

Paper: `papers/paper-III-every-n/prime_plus_integer_every_n.tex`, proof of Theorem R, "The model
integral".

The paper integrates `e(ακ) cos(2πα)^{ℓ'}` over `|α| ≤ 1/4`; here the integral is replaced by the
average over the `M` points `α_k = k/(2M)`, which the proof uses in place of the integral (an
average of `e(α D)` over these points detects `D = 0` for even `|D| < 2M`).

* `model_fold`: for `ℓ < M` and `j ≤ ℓ`, `M⁻¹ Σ_{k<M} e(k(ℓ - 2j)/(2M)) cos(πk/M)^ℓ = 2^{-ℓ} C(ℓ, j)`.
* `central_lower`: `2^{-ℓ} C(ℓ, ⌈ℓ/2⌉) ≥ 1/√(2ℓ + 2)` (from `16^t ≤ 4t C(2t, t)²`).
* `choose_near_center`, `model_lower`: `2^{-ℓ} C(ℓ, j) ≥ (1 - 2s(s+1)/ℓ)/√(2ℓ + 2)` for
  `|2j - ℓ| ≤ 2s` (the paper: `1 - m²/ℓ` with `m = |κ|`; the same up to the constant).
* `cos_tail`: `|cos 2πα|^ℓ ≤ exp(-π²η²ℓ)` for `η ≤ α ≤ 1/2 - η`, `2πη ≤ 1` (the paper:
  `|cos 2πα| ≤ exp(-2π²α²)`; the constant `π²` instead of `2π²` is enough).
-/

namespace DigitSums

open Finset Real

theorem cos_eq_ee (a : ℝ) : (Real.cos (2 * Real.pi * a) : ℂ) = (ee a + ee (-a)) / 2 := by
  rw [Complex.ofReal_cos, ee, ee, eq_div_iff two_ne_zero, mul_comm (Complex.cos _) 2,
    Complex.two_cos]
  push_cast
  congr 1 <;> congr 1 <;> ring

/-- **The model value, discretely**: `M⁻¹ Σ_{k<M} e(k(ℓ-2j)/(2M)) cos(πk/M)^ℓ = 2^{-ℓ} C(ℓ, j)` for
`j ≤ ℓ < M`. -/
theorem model_fold {M ℓ j : ℕ} (hM : ℓ < M) (hj : j ≤ ℓ) :
    (1 / M : ℂ) * ∑ k ∈ range M, ee ((k : ℝ) * ((ℓ : ℝ) - 2 * j) / (2 * M)) *
      (Real.cos (2 * Real.pi * ((k : ℝ) / (2 * M))) : ℂ) ^ ℓ = (ℓ.choose j : ℂ) / 2 ^ ℓ := by
  have hM0 : 0 < M := by omega
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  -- expand each term
  have hterm : ∀ k : ℕ, ee ((k : ℝ) * ((ℓ : ℝ) - 2 * j) / (2 * M)) *
      (Real.cos (2 * Real.pi * ((k : ℝ) / (2 * M))) : ℂ) ^ ℓ =
      ∑ i ∈ range (ℓ + 1), ((ℓ.choose i : ℂ) / 2 ^ ℓ) *
        ee ((k : ℝ) * (((i : ℤ) - j : ℤ) : ℝ) / M) := by
    intro k
    rw [cos_eq_ee, div_pow, add_pow, sum_div, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [← ee_mul_nat, ← ee_mul_nat]
    have e1 : ee ((k : ℝ) * ((ℓ : ℝ) - 2 * j) / (2 * M)) * ee (i * ((k : ℝ) / (2 * M))) *
        ee (((ℓ - i : ℕ) : ℝ) * (-((k : ℝ) / (2 * M)))) =
        ee ((k : ℝ) * (((i : ℤ) - j : ℤ) : ℝ) / M) := by
      rw [← ee_add, ← ee_add]
      congr 1
      rw [Nat.cast_sub (by omega : i ≤ ℓ)]
      push_cast
      field_simp
      ring
    rw [← e1]
    ring
  simp_rw [hterm]
  rw [sum_comm, mul_sum]
  rw [sum_eq_single j]
  · rw [← mul_sum, sum_ee_div hM0, if_pos (by simp)]
    field_simp
  · intro i hi hij
    rw [← mul_sum, sum_ee_div hM0, if_neg, mul_zero, mul_zero]
    rintro ⟨c, hc⟩
    rw [mem_range] at hi
    have h1 : |(i : ℤ) - j| < M := by
      rw [abs_lt]; constructor <;> omega
    rw [hc, abs_mul, abs_of_pos (by exact_mod_cast hM0 : (0 : ℤ) < M)] at h1
    have hc0 : c = 0 := by
      have : |c| < 1 := by
        by_contra hcon
        push Not at hcon
        nlinarith [abs_nonneg c]
      exact Int.abs_lt_one_iff.1 this
    rw [hc0, mul_zero, sub_eq_zero] at hc
    exact hij (by exact_mod_cast hc)
  · intro hj'
    exact absurd (mem_range.2 (by omega)) hj'

/-- `2^{-ℓ} C(ℓ, ⌈ℓ/2⌉) ≥ 1/√(2ℓ + 2)` for `ℓ ≥ 1`. -/
theorem central_lower {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    1 / Real.sqrt (2 * ℓ + 2) ≤ (ℓ.choose ((ℓ + 1) / 2) : ℝ) / 2 ^ ℓ := by
  have key : ∀ t : ℕ, 1 ≤ t → (4 : ℝ) ^ t ≤ 2 * Real.sqrt t * t.centralBinom := by
    intro t ht
    have h := sixteen_pow_le_centralBinom_sq t ht
    have h' : ((4 : ℝ) ^ t) ^ 2 ≤ (2 * Real.sqrt t * t.centralBinom) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg t), ← pow_mul]
      have : ((16 ^ t : ℕ) : ℝ) ≤ ((4 * t * t.centralBinom ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this
      rw [show (4 : ℝ) ^ (t * 2) = 16 ^ t by rw [pow_mul']; norm_num]
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h'
  obtain ⟨t, rfl | rfl⟩ : ∃ t, ℓ = 2 * t ∨ ℓ = 2 * t + 1 := ⟨ℓ / 2, by omega⟩
  · have ht : 1 ≤ t := by omega
    rw [show (2 * t + 1) / 2 = t by omega, ← Nat.centralBinom_eq_two_mul_choose]
    have h := key t ht
    have hs : Real.sqrt (2 * ((2 * t : ℕ) : ℝ) + 2) ≥ 2 * Real.sqrt t := by
      rw [show 2 * Real.sqrt t = Real.sqrt (4 * t) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      apply Real.sqrt_le_sqrt; push_cast; linarith
    have hpos : 0 < 2 * Real.sqrt t := by
      have : (0 : ℝ) < t := by exact_mod_cast ht
      positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      show (2 : ℝ) ^ (2 * t) = 4 ^ t by rw [pow_mul]; norm_num]
    calc (4 : ℝ) ^ t ≤ 2 * Real.sqrt t * t.centralBinom := h
      _ ≤ _ := by rw [mul_comm (t.centralBinom : ℝ)]; gcongr
  · rw [show (2 * t + 1 + 1) / 2 = t + 1 by omega]
    have h := key (t + 1) (by omega)
    have hC : ((t + 1).centralBinom : ℝ) = 2 * ((2 * t + 1).choose (t + 1) : ℝ) := by
      have h1 : (2 * t + 1 + 1).choose (t + 1) = (2 * t + 1).choose t + (2 * t + 1).choose (t + 1) :=
        Nat.choose_succ_succ' _ _
      have h2 : (2 * t + 1).choose t = (2 * t + 1).choose (t + 1) := by
        rw [← Nat.choose_symm (by omega : t ≤ 2 * t + 1)]; congr 1; omega
      rw [Nat.centralBinom, show 2 * (t + 1) = 2 * t + 1 + 1 by ring, h1, h2]
      push_cast; ring
    have hs : Real.sqrt (2 * ((2 * t + 1 : ℕ) : ℝ) + 2) = 2 * Real.sqrt ((t + 1 : ℕ) : ℝ) := by
      rw [show 2 * Real.sqrt ((t + 1 : ℕ) : ℝ) = Real.sqrt (4 * ((t + 1 : ℕ) : ℝ)) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      congr 1; push_cast; ring
    have hpos : 0 < Real.sqrt ((t + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    rw [hs, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      show (2 : ℝ) ^ (2 * t + 1) = 4 ^ (t + 1) / 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (t + 1) = (2 * t + 1) + 1 by ring,
          pow_succ]; ring]
    rw [hC] at h
    have : (4 : ℝ) ^ (t + 1) / 2 ≤ Real.sqrt ((t + 1 : ℕ) : ℝ) * (2 * t + 1).choose (t + 1) * 2 := by
      linarith
    calc (4 : ℝ) ^ (t + 1) / 2 ≤ _ := this
      _ = ((2 * t + 1).choose (t + 1) : ℝ) * (2 * Real.sqrt ((t + 1 : ℕ) : ℝ)) := by ring

/-- Away from the middle: `C(ℓ, j₀ + s) ≥ C(ℓ, j₀) (1 - 2s(s+1)/ℓ)`, `j₀ = ⌈ℓ/2⌉`. -/
theorem choose_near_center {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∀ s : ℕ, (ℓ + 1) / 2 + s ≤ ℓ →
      (ℓ.choose ((ℓ + 1) / 2) : ℝ) * (1 - 2 * s * (s + 1) / ℓ) ≤ ℓ.choose ((ℓ + 1) / 2 + s) := by
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  set j₀ := (ℓ + 1) / 2 with hj₀
  have hC0 : (0 : ℝ) ≤ ℓ.choose j₀ := Nat.cast_nonneg _
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    have ih' := ih (by omega)
    -- `C(ℓ, k+1) (k+1) = C(ℓ, k) (ℓ - k)` with `k = j₀ + s`
    have hrec := Nat.choose_succ_right_eq ℓ (j₀ + s)
    have hrecR : (ℓ.choose (j₀ + s + 1) : ℝ) * ((j₀ + s : ℕ) + 1 : ℝ) =
        (ℓ.choose (j₀ + s) : ℝ) * ((ℓ - (j₀ + s) : ℕ) : ℝ) := by exact_mod_cast hrec
    have hk1 : (0 : ℝ) < ((j₀ + s : ℕ) : ℝ) + 1 := by positivity
    have hfac : 1 - (4 * s + 4) / (ℓ : ℝ) ≤ ((ℓ - (j₀ + s) : ℕ) : ℝ) / (((j₀ + s : ℕ) : ℝ) + 1) := by
      rw [Nat.cast_sub (by omega), le_div_iff₀ hk1]
      have h2j : (ℓ : ℝ) ≤ 2 * j₀ := by
        have : ℓ ≤ 2 * j₀ := by omega
        exact_mod_cast this
      have h2j' : 2 * (j₀ : ℝ) ≤ ℓ + 1 := by
        have : 2 * j₀ ≤ ℓ + 1 := by omega
        exact_mod_cast this
      push_cast
      rw [sub_mul, div_mul_eq_mul_div, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hℓR]
      nlinarith
    have hcs : (ℓ.choose (j₀ + s + 1) : ℝ) = (ℓ.choose (j₀ + s) : ℝ) *
        (((ℓ - (j₀ + s) : ℕ) : ℝ) / (((j₀ + s : ℕ) : ℝ) + 1)) := by
      rw [mul_div_assoc', eq_div_iff hk1.ne', hrecR]
    rw [show j₀ + (s + 1) = j₀ + s + 1 by ring, hcs]
    have hratio0 : 0 ≤ ((ℓ - (j₀ + s) : ℕ) : ℝ) / (((j₀ + s : ℕ) : ℝ) + 1) := by positivity
    push_cast at hfac hratio0 ⊢
    have hdiv : (4 * (s : ℝ) + 4) / ℓ ≤ 2 * ((s : ℝ) + 1) * ((s : ℝ) + 1 + 1) / ℓ :=
      div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) s]) hℓR.le
    have hdiv' : 2 * (s : ℝ) * (s + 1) / ℓ ≤ 2 * ((s : ℝ) + 1) * ((s : ℝ) + 1 + 1) / ℓ :=
      div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) s]) hℓR.le
    rcases le_or_gt (1 - 2 * ((s : ℝ) + 1) * ((s : ℝ) + 1 + 1) / ℓ) 0 with hneg | hpos
    · exact (mul_nonpos_of_nonneg_of_nonpos hC0 hneg).trans
        (mul_nonneg (Nat.cast_nonneg _) hratio0)
    · have hb : 0 ≤ 1 - (4 * (s : ℝ) + 4) / ℓ := by linarith
      have ha : 0 ≤ 1 - 2 * (s : ℝ) * (s + 1) / ℓ := by linarith
      calc (ℓ.choose j₀ : ℝ) * (1 - 2 * ((s : ℝ) + 1) * ((s : ℝ) + 1 + 1) / ℓ)
          ≤ (ℓ.choose j₀ : ℝ) * ((1 - 2 * s * (s + 1) / ℓ) * (1 - (4 * s + 4) / ℓ)) := by
            apply mul_le_mul_of_nonneg_left _ hC0
            have : (1 - 2 * (s : ℝ) * (s + 1) / ℓ) * (1 - (4 * s + 4) / ℓ) =
                1 - 2 * ((s : ℝ) + 1) * ((s : ℝ) + 1 + 1) / ℓ +
                  (2 * s * (s + 1) / ℓ) * ((4 * s + 4) / ℓ) := by
              field_simp; ring
            rw [this]
            have : 0 ≤ (2 * (s : ℝ) * (s + 1) / ℓ) * ((4 * s + 4) / ℓ) := by positivity
            linarith
        _ = ((ℓ.choose j₀ : ℝ) * (1 - 2 * s * (s + 1) / ℓ)) * (1 - (4 * s + 4) / ℓ) := by ring
        _ ≤ (ℓ.choose (j₀ + s) : ℝ) * (1 - (4 * s + 4) / ℓ) := mul_le_mul_of_nonneg_right ih' hb
        _ ≤ (ℓ.choose (j₀ + s) : ℝ) * (((ℓ - (j₀ + s) : ℕ) : ℝ) / ((j₀ : ℝ) + s + 1)) :=
            mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)

/-- **The main term of one pattern**: for `j ≤ ℓ` with `|2j - ℓ| ≤ 2s`,
`2^{-ℓ} C(ℓ, j) ≥ (1 - 2s(s+1)/ℓ)/√(2ℓ + 2)`. -/
theorem model_lower {ℓ j s : ℕ} (hℓ : 1 ≤ ℓ) (hj : j ≤ ℓ) (h1 : 2 * j ≤ ℓ + 2 * s)
    (h2 : ℓ ≤ 2 * j + 2 * s) :
    (1 - 2 * (s : ℝ) * (s + 1) / ℓ) / Real.sqrt (2 * ℓ + 2) ≤ (ℓ.choose j : ℝ) / 2 ^ ℓ := by
  have hsq : 0 < Real.sqrt (2 * (ℓ : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
  have hc := central_lower hℓ
  -- reduce to `j ≥ j₀` by symmetry
  obtain ⟨j', hj'1, hj'2, hj'3, hj'eq⟩ : ∃ j', (ℓ + 1) / 2 ≤ j' ∧ j' ≤ (ℓ + 1) / 2 + s ∧
      j' ≤ ℓ ∧ ℓ.choose j = ℓ.choose j' := by
    rcases le_or_gt ((ℓ + 1) / 2) j with hj0 | hj0
    · exact ⟨j, hj0, by omega, hj, rfl⟩
    · exact ⟨ℓ - j, by omega, by omega, by omega, (Nat.choose_symm hj).symm⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t, t ≤ s ∧ j' = (ℓ + 1) / 2 + t := ⟨j' - (ℓ + 1) / 2, by omega, by omega⟩
  have hnear := choose_near_center hℓ t hj'3
  rw [hj'eq]
  have hts : 2 * (t : ℝ) * (t + 1) / ℓ ≤ 2 * (s : ℝ) * (s + 1) / ℓ := by
    have : (t : ℝ) ≤ s := by exact_mod_cast ht
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg ℓ)
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have h2l : (0 : ℝ) < 2 ^ ℓ := by positivity
  rcases le_or_gt 0 (1 - 2 * (s : ℝ) * (s + 1) / ℓ) with hpos | hneg
  · calc (1 - 2 * (s : ℝ) * (s + 1) / ℓ) / Real.sqrt (2 * ℓ + 2)
        = (1 - 2 * (s : ℝ) * (s + 1) / ℓ) * (1 / Real.sqrt (2 * ℓ + 2)) := by ring
      _ ≤ (1 - 2 * (s : ℝ) * (s + 1) / ℓ) * ((ℓ.choose ((ℓ + 1) / 2) : ℝ) / 2 ^ ℓ) :=
          mul_le_mul_of_nonneg_left hc hpos
      _ ≤ (1 - 2 * (t : ℝ) * (t + 1) / ℓ) * ((ℓ.choose ((ℓ + 1) / 2) : ℝ) / 2 ^ ℓ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((ℓ.choose ((ℓ + 1) / 2) : ℝ) * (1 - 2 * t * (t + 1) / ℓ)) / 2 ^ ℓ := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hnear h2l.le
  · have : (1 - 2 * (s : ℝ) * (s + 1) / ℓ) / Real.sqrt (2 * ℓ + 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hneg.le hsq.le
    exact this.trans (by positivity)

/-- `cos x ≤ 1 - x²/4` for `|x| ≤ 1`. -/
theorem cos_le_one_sub_quarter {x : ℝ} (hx : |x| ≤ 1) : Real.cos x ≤ 1 - x ^ 2 / 4 := by
  have h := Real.cos_bound hx
  have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hx4 : |x| ^ 4 ≤ x ^ 2 := by
    rw [show |x| ^ 4 = (x ^ 2) ^ 2 by rw [← sq_abs x]; ring]
    nlinarith [sq_nonneg x]
  have := (abs_le.1 h).2
  nlinarith

/-- **The tail of the model integral**: for `η ≤ α ≤ 1/2 - η` and `2πη ≤ 1`,
`|cos 2πα|^ℓ ≤ exp(-π²η²ℓ)`. -/
theorem cos_tail {η α : ℝ} (hη : 0 ≤ η) (hη1 : 2 * Real.pi * η ≤ 1) (h1 : η ≤ α)
    (h2 : α ≤ 1 / 2 - η) (ℓ : ℕ) :
    |Real.cos (2 * Real.pi * α)| ^ ℓ ≤ Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)) := by
  have hpi := Real.pi_pos
  -- `|cos 2πα| ≤ cos 2πη`
  have hmain : |Real.cos (2 * Real.pi * α)| ≤ Real.cos (2 * Real.pi * η) := by
    rcases le_or_gt α (1 / 4) with ha | ha
    · have hc0 : 0 ≤ Real.cos (2 * Real.pi * α) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
      rw [abs_of_nonneg hc0]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    · have heq : Real.cos (2 * Real.pi * α) = -Real.cos (2 * Real.pi * (1 / 2 - α)) := by
        rw [show 2 * Real.pi * (1 / 2 - α) = Real.pi - 2 * Real.pi * α by ring, Real.cos_pi_sub]
        ring
      have hc0 : 0 ≤ Real.cos (2 * Real.pi * (1 / 2 - α)) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
      rw [heq, abs_neg, abs_of_nonneg hc0]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  have hcq : Real.cos (2 * Real.pi * η) ≤ 1 - Real.pi ^ 2 * η ^ 2 := by
    have := cos_le_one_sub_quarter (x := 2 * Real.pi * η) (by
      rw [abs_of_nonneg (by positivity)]; exact hη1)
    nlinarith
  have hb0 : 0 ≤ 1 - Real.pi ^ 2 * η ^ 2 := by
    have h0 : 0 ≤ Real.pi * η := by positivity
    have h' : Real.pi * η ≤ 1 / 2 := by linarith
    have : (Real.pi * η) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  calc |Real.cos (2 * Real.pi * α)| ^ ℓ ≤ (1 - Real.pi ^ 2 * η ^ 2) ^ ℓ :=
        pow_le_pow_left₀ (abs_nonneg _) (hmain.trans hcq) ℓ
    _ ≤ (Real.exp (-(Real.pi ^ 2 * η ^ 2))) ^ ℓ := by
        apply pow_le_pow_left₀ hb0
        have := Real.add_one_le_exp (-(Real.pi ^ 2 * η ^ 2))
        linarith
    _ = Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)) := by
        rw [← Real.exp_nat_mul]; ring_nf

/-- For the asymptotics of Theorem R: `A (log L)² + y ≤ c (log L)³` for all large `L` (`c > 0`):
the savings `2^{-μ/4}`, `μ ≥ (log L)³` (natural log), beat the losses `Z^{2K} = exp(O(log² L))`. -/
theorem eventually_cubic (A y c : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℕ in Filter.atTop, A * Real.log L ^ 2 + y ≤ c * Real.log L ^ 3 := by
  have ht : Filter.Tendsto (fun L : ℕ => Real.log L) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (max 1 ((|A| + |y|) / c))] with L hL
  set x := Real.log L
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hL
  have hx2 : (|A| + |y|) / c ≤ x := le_trans (le_max_right _ _) hL
  have hx3 : |A| + |y| ≤ c * x := by rwa [div_le_iff₀ hc, mul_comm] at hx2
  have hxx : x ≤ x ^ 2 := by nlinarith
  have h1 : A * x ^ 2 + y ≤ (|A| + |y|) * x ^ 2 := by
    nlinarith [le_abs_self A, le_abs_self y, abs_nonneg A, abs_nonneg y, sq_nonneg x]
  have h2 : (|A| + |y|) * x ^ 2 ≤ c * x * x ^ 2 := by
    exact mul_le_mul_of_nonneg_right hx3 (sq_nonneg x)
  nlinarith

end DigitSums

#print axioms DigitSums.model_fold
#print axioms DigitSums.model_lower
#print axioms DigitSums.cos_tail
#print axioms DigitSums.eventually_cubic
