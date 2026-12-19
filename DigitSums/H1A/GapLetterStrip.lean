import Mathlib
import DigitSums.H1A.GapLetterZeros
/-!
# Strip summation of `x^{β−1}` over zeros with Montgomery's all-conductor density

`strip_bound`: for all characters `χ` modulo `Q = 2^k`, `T ≥ 2`, `x ≥ e`, if every zero in the
box has `1 − β ≥ η` and `(Q²T)^3 ≤ x^{1/2}`, then
`Σ_χ Σ_{ρ ∈ zbox χ* T, β ≥ 1/2} m_ρ x^{β−1} ≤ e B (log QT)^C (log x / 2 + 1) x^{−η/2}`.
(v4.3 l. 998: "Summing width-(1/log N) strips saves e^{−cZ_*} after polynomial factors".)
-/

namespace GapLetter

open Complex
open scoped Classical

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

theorem sigma_changeLevel {q d₁ d₂ : ℕ} (p₁ : DirichletCharacter ℂ d₁) (p₂ : DirichletCharacter ℂ d₂)
    (h₁ : d₁ ∣ q) (h₂ : d₂ ∣ q)
    (h : (⟨d₁, p₁⟩ : Σ d, DirichletCharacter ℂ d) = ⟨d₂, p₂⟩) :
    DirichletCharacter.changeLevel h₁ p₁ = DirichletCharacter.changeLevel h₂ p₂ := by
  cases h; rfl

theorem prim_injOn (q : ℕ) :
    Set.InjOn (fun χ : DirichletCharacter ℂ q =>
      (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ d, DirichletCharacter ℂ d)) Set.univ := by
  intro χ₁ _ χ₂ _ h
  have := sigma_changeLevel _ _ χ₁.conductor_dvd_level χ₂.conductor_dvd_level h
  rwa [DirichletCharacter.changeLevel_primitiveCharacter,
    DirichletCharacter.changeLevel_primitiveCharacter] at this

/-- Strip point `σ_j = 1/2 + j/ℓ`. -/
def sig (ℓ : ℝ) (j : ℕ) : ℝ := 1 / 2 + j / ℓ

/-- One zero: `x^{β−1} ≤ e Σ_{j<J, σ_j ≤ β} x^{σ_j−1}`. -/
theorem one_zero_strip {x β : ℝ} (hx : Real.exp 1 ≤ x) (hβ : 1 / 2 ≤ β) (hβ1 : β < 1) :
    x ^ (β - 1) ≤ Real.exp 1 * ∑ j ∈ Finset.range (⌊Real.log x / 2⌋₊ + 1),
      if sig (Real.log x) j ≤ β then x ^ (sig (Real.log x) j - 1) else 0 := by
  set ℓ := Real.log x with hℓ
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ, Real.le_log_iff_exp_le hxpos]; exact hx
  have hℓ0 : 0 < ℓ := by linarith
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hx
  set j := ⌊(β - 1 / 2) * ℓ⌋₊ with hj
  have h0 : 0 ≤ (β - 1 / 2) * ℓ := mul_nonneg (by linarith) hℓ0.le
  have hj1 : (j : ℝ) ≤ (β - 1 / 2) * ℓ := Nat.floor_le h0
  have hj2 : (β - 1 / 2) * ℓ < j + 1 := Nat.lt_floor_add_one _
  have hjJ : j ∈ Finset.range (⌊ℓ / 2⌋₊ + 1) := by
    apply Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor _))
    nlinarith
  have hsj : sig ℓ j ≤ β := by
    unfold sig
    have : (j : ℝ) / ℓ ≤ β - 1 / 2 := by rw [div_le_iff₀ hℓ0]; linarith
    linarith
  have hsj2 : β - 1 ≤ sig ℓ j - 1 + 1 / ℓ := by
    unfold sig
    have : β - 1 / 2 ≤ (j + 1) / ℓ := by rw [le_div_iff₀ hℓ0]; linarith
    rw [add_div] at this
    linarith
  have hexp : x ^ (1 / ℓ) = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hxpos, ← hℓ, mul_one_div, div_self hℓ0.ne']
  calc x ^ (β - 1) ≤ x ^ (sig ℓ j - 1 + 1 / ℓ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hsj2
    _ = Real.exp 1 * x ^ (sig ℓ j - 1) := by
        rw [Real.rpow_add hxpos, hexp, mul_comm]
    _ = Real.exp 1 * (if sig ℓ j ≤ β then x ^ (sig ℓ j - 1) else 0) := by rw [if_pos hsj]
    _ ≤ Real.exp 1 * ∑ j ∈ Finset.range (⌊ℓ / 2⌋₊ + 1),
          (if sig ℓ j ≤ β then x ^ (sig ℓ j - 1) else 0) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
        exact Finset.single_le_sum (f := fun j => if sig ℓ j ≤ β then x ^ (sig ℓ j - 1) else 0)
          (fun i _ => by split_ifs <;> positivity) hjJ

/-- **Strip bound** over all characters modulo `2^k`. -/
theorem strip_bound (hMont : Montgomery69_Thm1) :
    ∃ B C : ℝ, 0 < B ∧ ∀ (k : ℕ) (T x η : ℝ), 2 ≤ T → Real.exp 1 ≤ x → 0 < η →
      (((2 : ℝ) ^ k) ^ 2 * T) ^ (3 : ℝ) ≤ x ^ (1 / 2 : ℝ) →
      ∀ (hfin : ∀ χ : DirichletCharacter ℂ (2 ^ k), (zbox χ.primitiveCharacter T).Finite),
      (∀ χ : DirichletCharacter ℂ (2 ^ k), ∀ ρ ∈ zbox χ.primitiveCharacter T, η ≤ 1 - ρ.re) →
      ∑ χ : DirichletCharacter ℂ (2 ^ k), ∑ ρ ∈ (hfin χ).toFinset.filter (fun ρ => 1 / 2 ≤ ρ.re),
          (zmult χ.primitiveCharacter ρ : ℝ) * x ^ (ρ.re - 1) ≤
        Real.exp 1 * (B * Real.log ((2 : ℝ) ^ k * T) ^ C) * (Real.log x / 2 + 1) *
          x ^ (-(η / 2)) := by
  obtain ⟨B, C, hB, hM⟩ := hMont
  refine ⟨B, C, hB, ?_⟩
  intro k T x η hT hx hη hQT hfin hzf
  set ℓ := Real.log x with hℓ
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hx
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ, Real.le_log_iff_exp_le hxpos]; exact hx
  set J := ⌊ℓ / 2⌋₊ + 1 with hJ
  set Q : ℕ := 2 ^ k with hQ
  have hQr : ((Q : ℕ) : ℝ) = (2 : ℝ) ^ k := by rw [hQ]; push_cast; ring
  have hQ1 : 1 ≤ Q := Nat.one_le_two_pow
  -- count of zeros with `β ≥ σ` over all characters (Montgomery)
  have hcount : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
      ∑ χ : DirichletCharacter ℂ (2 ^ k), ∑ ρ ∈ (hfin χ).toFinset.filter (fun ρ => σ ≤ ρ.re),
        (zmult χ.primitiveCharacter ρ : ℝ) ≤
      B * (((Q : ℝ)) ^ 2 * T) ^ (3 * (1 - σ) / (2 - σ)) * Real.log ((Q : ℝ) * T) ^ C := by
    intro σ hσ hσ1
    have := hM Q T σ hQ1 hT hσ hσ1 (DirichletCharacter ℂ (2 ^ k)) Finset.univ
      (fun χ => χ.conductor) (fun χ => χ.primitiveCharacter)
      (fun χ => (hfin χ).toFinset.filter (fun ρ => σ ≤ ρ.re))
      (by simpa using prim_injOn (2 ^ k))
      (fun χ _ => ⟨Nat.one_le_iff_ne_zero.mpr (DirichletCharacter.conductor_ne_zero χ),
        Nat.le_of_dvd (by positivity) χ.conductor_dvd_level, χ.primitiveCharacter_isPrimitive⟩)
      (fun χ _ ρ hρ => by
        rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
        exact ⟨hρ.2, hρ.1.2.1, hρ.1.2.2.1⟩)
    exact this
  -- per-strip bound
  have hQT1 : 1 ≤ ((Q : ℝ)) ^ 2 * T := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
    nlinarith
  have hstrip : ∀ j ∈ Finset.range J, sig ℓ j ≤ 1 - η →
      x ^ (sig ℓ j - 1) * (B * (((Q : ℝ)) ^ 2 * T) ^ (3 * (1 - sig ℓ j) / (2 - sig ℓ j)) *
        Real.log ((Q : ℝ) * T) ^ C) ≤ B * Real.log ((Q : ℝ) * T) ^ C * x ^ (-(η / 2)) := by
    intro j _ hj
    set σ := sig ℓ j
    have hσ0 : 1 / 2 ≤ σ := by
      show 1 / 2 ≤ 1 / 2 + (j : ℝ) / ℓ
      have : 0 ≤ (j : ℝ) / ℓ := div_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith
    have hσ1 : σ < 1 := by linarith
    have he1 : 3 * (1 - σ) / (2 - σ) ≤ 3 * (1 - σ) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hp1 : (((Q : ℝ)) ^ 2 * T) ^ (3 * (1 - σ) / (2 - σ)) ≤ (((Q : ℝ)) ^ 2 * T) ^ (3 * (1 - σ)) :=
      Real.rpow_le_rpow_of_exponent_le hQT1 he1
    have hp2 : (((Q : ℝ)) ^ 2 * T) ^ (3 * (1 - σ)) ≤ x ^ ((1 - σ) / 2) := by
      rw [show 3 * (1 - σ) = (3 : ℝ) * (1 - σ) from rfl, Real.rpow_mul (by linarith),
        show (1 - σ) / 2 = (1 / 2 : ℝ) * (1 - σ) by ring, Real.rpow_mul hxpos.le]
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      rw [hQr]; exact hQT
    have hp3 : x ^ (σ - 1) * x ^ ((1 - σ) / 2) ≤ x ^ (-(η / 2)) := by
      rw [← Real.rpow_add hxpos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hL0 : 0 ≤ B * Real.log ((Q : ℝ) * T) ^ C := by
      apply mul_nonneg hB.le
      apply Real.rpow_nonneg
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
      nlinarith
    calc x ^ (σ - 1) * (B * (((Q : ℝ)) ^ 2 * T) ^ (3 * (1 - σ) / (2 - σ)) *
          Real.log ((Q : ℝ) * T) ^ C)
        = (B * Real.log ((Q : ℝ) * T) ^ C) * (x ^ (σ - 1) *
            (((Q : ℝ)) ^ 2 * T) ^ (3 * (1 - σ) / (2 - σ))) := by ring
      _ ≤ (B * Real.log ((Q : ℝ) * T) ^ C) * (x ^ (σ - 1) * x ^ ((1 - σ) / 2)) := by
          apply mul_le_mul_of_nonneg_left _ hL0
          exact mul_le_mul_of_nonneg_left (le_trans hp1 hp2) (by positivity)
      _ ≤ (B * Real.log ((Q : ℝ) * T) ^ C) * x ^ (-(η / 2)) :=
          mul_le_mul_of_nonneg_left hp3 hL0
  -- assemble
  have hstep : ∀ χ : DirichletCharacter ℂ (2 ^ k),
      ∑ ρ ∈ (hfin χ).toFinset.filter (fun ρ => 1 / 2 ≤ ρ.re),
          (zmult χ.primitiveCharacter ρ : ℝ) * x ^ (ρ.re - 1) ≤
        Real.exp 1 * ∑ j ∈ Finset.range J, (if sig ℓ j ≤ 1 - η then x ^ (sig ℓ j - 1) *
          ∑ ρ ∈ (hfin χ).toFinset.filter (fun ρ => sig ℓ j ≤ ρ.re),
            (zmult χ.primitiveCharacter ρ : ℝ) else 0) := by
    intro χ
    calc ∑ ρ ∈ (hfin χ).toFinset.filter (fun ρ => 1 / 2 ≤ ρ.re),
          (zmult χ.primitiveCharacter ρ : ℝ) * x ^ (ρ.re - 1)
        ≤ ∑ ρ ∈ (hfin χ).toFinset.filter (fun ρ => 1 / 2 ≤ ρ.re),
          (zmult χ.primitiveCharacter ρ : ℝ) * (Real.exp 1 * ∑ j ∈ Finset.range J,
            (if sig ℓ j ≤ 1 - η then (if sig ℓ j ≤ ρ.re then x ^ (sig ℓ j - 1) else 0)
              else 0)) := by
          refine Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
          have hzf' := hzf χ ρ hρ.1
          have hos := one_zero_strip hx hρ.2 hρ.1.2.1
          rw [← hℓ] at hos
          refine le_trans hos ?_
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases h1 : sig ℓ j ≤ ρ.re
          · have h2 : sig ℓ j ≤ 1 - η := by linarith
            simp [h1, h2]
          · rw [if_neg h1]; split_ifs <;> simp
      _ = Real.exp 1 * ∑ j ∈ Finset.range J, (if sig ℓ j ≤ 1 - η then x ^ (sig ℓ j - 1) *
          ∑ ρ ∈ (hfin χ).toFinset.filter (fun ρ => sig ℓ j ≤ ρ.re),
            (zmult χ.primitiveCharacter ρ : ℝ) else 0) := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hj
          · rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun ρ _ => ?_
            by_cases h2 : sig ℓ j ≤ ρ.re
            · have h3 : 1 / 2 ≤ ρ.re := by
                have : 0 ≤ (j : ℝ) / ℓ := div_nonneg (Nat.cast_nonneg _) (by linarith)
                unfold sig at h2; linarith
              simp only [h2, h3, hj, if_true]; ring
            · simp [h2]
          · simp
  calc ∑ χ : DirichletCharacter ℂ (2 ^ k), ∑ ρ ∈ (hfin χ).toFinset.filter (fun ρ => 1 / 2 ≤ ρ.re),
          (zmult χ.primitiveCharacter ρ : ℝ) * x ^ (ρ.re - 1)
      ≤ ∑ χ : DirichletCharacter ℂ (2 ^ k), Real.exp 1 * ∑ j ∈ Finset.range J,
          (if sig ℓ j ≤ 1 - η then x ^ (sig ℓ j - 1) *
          ∑ ρ ∈ (hfin χ).toFinset.filter (fun ρ => sig ℓ j ≤ ρ.re),
            (zmult χ.primitiveCharacter ρ : ℝ) else 0) := Finset.sum_le_sum fun χ _ => hstep χ
    _ = Real.exp 1 * ∑ j ∈ Finset.range J, (if sig ℓ j ≤ 1 - η then x ^ (sig ℓ j - 1) *
          ∑ χ : DirichletCharacter ℂ (2 ^ k),
            ∑ ρ ∈ (hfin χ).toFinset.filter (fun ρ => sig ℓ j ≤ ρ.re),
              (zmult χ.primitiveCharacter ρ : ℝ) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · rw [Finset.mul_sum]
        · simp
    _ ≤ Real.exp 1 * ∑ j ∈ Finset.range J, B * Real.log ((Q : ℝ) * T) ^ C * x ^ (-(η / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
        refine Finset.sum_le_sum fun j hj => ?_
        split_ifs with h
        · have hσ0 : 1 / 2 ≤ sig ℓ j := by
            show 1 / 2 ≤ 1 / 2 + (j : ℝ) / ℓ
            have : 0 ≤ (j : ℝ) / ℓ := div_nonneg (Nat.cast_nonneg _) (by linarith)
            linarith
          refine le_trans (mul_le_mul_of_nonneg_left (hcount _ hσ0 (by linarith)) (by positivity))
            (hstrip j hj h)
        · apply mul_nonneg (mul_nonneg hB.le (Real.rpow_nonneg (Real.log_nonneg ?_) _))
            (by positivity)
          have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
          nlinarith
    _ = Real.exp 1 * (B * Real.log ((2 : ℝ) ^ k * T) ^ C) * (J : ℝ) * x ^ (-(η / 2)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hQr]; ring
    _ ≤ Real.exp 1 * (B * Real.log ((2 : ℝ) ^ k * T) ^ C) * (ℓ / 2 + 1) * x ^ (-(η / 2)) := by
        have hJr : (J : ℝ) ≤ ℓ / 2 + 1 := by
          rw [hJ]; push_cast
          linarith [Nat.floor_le (show 0 ≤ ℓ / 2 by linarith)]
        have hL0 : 0 ≤ Real.log ((2 : ℝ) ^ k * T) := by
          apply Real.log_nonneg
          have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          nlinarith
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left hJr
        exact mul_nonneg (Real.exp_pos 1).le (mul_nonneg hB.le (Real.rpow_nonneg hL0 _))

end

end GapLetter
