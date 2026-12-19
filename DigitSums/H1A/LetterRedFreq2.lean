import Mathlib
import DigitSums.H1A.LetterRedFreq
import DigitSums.H1A.LetterRedNum
/-!
# The per-frequency dichotomy on a top cell
-/

namespace LetterRed

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators

noncomputable section

/-- **Major case**: `θ = a/2^e + β` with `2^e ≤ 2^{2G+κ}` and `|β| 2^{n−2l−κ−2} ≤ 1`. -/
theorem major_top (hbox : GapLetter.BoxMajorBound) :
    ∃ c₀ > (0 : ℝ), ∃ (K : ℝ) (D : ℕ), ∀ (n l κ G A B : ℕ) (h : ℕ → ℂ) (a : ℤ) (e : ℕ) (β : ℝ),
      1 ≤ G → (κ : ℝ) ≤ gapY n → 1000 * (3 * G + 2 * l + κ + 2) ≤ n →
      2 ^ (n - 1) ≤ A → A ≤ B → B ≤ 2 ^ n → B - A ≤ 2 ^ (n - l) → (∀ x, ‖h x‖ ≤ 1) →
      e ≤ 2 * G + κ → |β| * (2 : ℝ) ^ (n - 2 * l - κ - 2) ≤ 1 →
      ‖∑ m ∈ Ico A B, ((weightDn m : ℝ) : ℂ) * h (m % 2 ^ G) *
          eC (((a : ℝ) / 2 ^ e + β) * m)‖ ≤
        K * ((n : ℝ) + 1) ^ D * (2 : ℝ) ^ (n - l) * Real.exp (-(c₀ * κ)) := by
  obtain ⟨c, hc, C, D, hmaj⟩ := major_interval hbox
  refine ⟨min (Real.log 2) (c / 2), lt_min (Real.log_pos (by norm_num)) (by linarith),
    2 * |C| + 2, D + 1, ?_⟩
  intro n l κ G A B h a e β hG hκ hn hA hAB hBn hBA hh he hβ
  have hn8 : 2002 ≤ n := by omega
  set c₀ := min (Real.log 2) (c / 2)
  set J := e + G
  set Y₀ := 2 ^ (n - 2 * l - κ - 2)
  set h0 : ℕ → ℂ := fun m => h (m % 2 ^ G) * eC ((a : ℝ) * m / 2 ^ e)
  set σ : ℝ := |C| * (n : ℝ) ^ D * (Real.exp (-(Real.log 2 * κ)) + Real.exp (-(c / 2 * κ)))
  have hJ : 1 ≤ J := by omega
  have hper : ∀ m, h0 (m + 2 ^ J) = h0 m := by
    intro m
    simp only [h0]
    have h1 : (m + 2 ^ J) % 2 ^ G = m % 2 ^ G := by
      rw [show 2 ^ J = 2 ^ G * 2 ^ e by simp only [J]; rw [← pow_add, add_comm], Nat.add_mul_mod_self_left]
    rw [h1]
    congr 1
    have : (a : ℝ) * ((m + 2 ^ J : ℕ) : ℝ) / 2 ^ e = (a : ℝ) * m / 2 ^ e + ((a * 2 ^ G : ℤ) : ℝ) := by
      push_cast
      rw [show (2 : ℝ) ^ J = 2 ^ e * 2 ^ G by simp only [J]; rw [← pow_add]]
      field_simp
    rw [this, eC_add, eC_int, mul_one]
  have hh0 : ∀ m, ‖h0 m‖ ≤ 1 := by
    intro m; simp only [h0]; rw [norm_mul, eC_norm, mul_one]; exact hh _
  have hY₀ : 1 ≤ Y₀ := Nat.one_le_two_pow
  have hσ : 0 ≤ σ := by positivity
  have hβ' : |β| * (Y₀ : ℝ) ≤ 1 := by simp only [Y₀]; push_cast; exact hβ
  have hA1 : 1 ≤ A := le_trans Nat.one_le_two_pow hA
  have hnlog : ∀ X : ℕ, X ≤ 2 ^ n → 1 ≤ X → 0 ≤ Real.log X ∧ Real.log X ≤ n := fun X h1 h2 =>
    ⟨Real.log_nonneg (by exact_mod_cast h2), log_le_of_le_two_pow h1⟩
  have hbound := hmaj n A B Y₀ J h0 β σ hA1 hAB hJ hBn hY₀ hσ hper hh0 hβ' (by
    intro X hX1 hX2
    have hXlo : 2 ^ (n - 2) ≤ X := by
      have : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
        rw [← pow_succ']; congr 1; omega
      have : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
      omega
    have hXhi : X ≤ 2 ^ n := by omega
    refine ⟨exp_le_of_two_pow hXlo (by omega), two_pow_le_rpow hXlo (by omega), ?_, ?_, ?_⟩
    · simp only [Y₀]; push_cast
      exact rpow_le_two_pow hXhi (by omega)
    · exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hXlo
    · obtain ⟨hl0, hln⟩ := hnlog X hXhi (le_trans Nat.one_le_two_pow hXlo)
      have hlD : Real.log X ^ D ≤ (n : ℝ) ^ D := pow_le_pow_left₀ hl0 hln D
      have h1 := rpow_neg_le hXlo (κ := κ) (by omega)
      have h2 := ratio_ge_gapY (by omega) hXlo hXhi
      have h3 : Real.exp (-(c * Real.log X / GapLetter.Xz (Real.log X))) ≤
          Real.exp (-(c / 2 * κ)) := by
        rw [Real.exp_le_exp, neg_le_neg_iff, mul_div_assoc]
        calc c / 2 * κ ≤ c / 2 * gapY n := mul_le_mul_of_nonneg_left hκ (by linarith)
          _ = c * (gapY n / 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 hc.le
      have hpos : 0 ≤ (X : ℝ) ^ (-(1 / 1000) : ℝ) +
          Real.exp (-(c * Real.log X / GapLetter.Xz (Real.log X))) := by positivity
      calc C * Real.log X ^ D * ((X : ℝ) ^ (-(1 / 1000) : ℝ) +
            Real.exp (-(c * Real.log X / GapLetter.Xz (Real.log X))))
          ≤ |C| * Real.log X ^ D * ((X : ℝ) ^ (-(1 / 1000) : ℝ) +
            Real.exp (-(c * Real.log X / GapLetter.Xz (Real.log X)))) := by
            apply mul_le_mul_of_nonneg_right _ hpos
            exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ σ := by
            simp only [σ]
            apply mul_le_mul (mul_le_mul_of_nonneg_left hlD (abs_nonneg C)) (add_le_add h1 h3)
              hpos (by positivity))
  have hsum : ∑ m ∈ Ico A B, ((weightDn m : ℝ) : ℂ) * h (m % 2 ^ G) *
      eC (((a : ℝ) / 2 ^ e + β) * m) =
      ∑ m ∈ Ico A B, ((weightDn m : ℝ) : ℂ) * h0 m * eC (β * m) := by
    refine sum_congr rfl fun m _ => ?_
    simp only [h0]
    rw [add_mul, eC_add]
    rw [show (a : ℝ) / 2 ^ e * m = (a : ℝ) * m / 2 ^ e by ring]
    ring
  rw [hsum]
  refine le_trans hbound ?_
  -- final arithmetic
  have hE1 : Real.exp (-(Real.log 2 * κ)) ≤ Real.exp (-(c₀ * κ)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  have hE2 : Real.exp (-(c / 2 * κ)) ≤ Real.exp (-(c₀ * κ)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
  have hBA' : ((B - A : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n - l) := by exact_mod_cast hBA
  have hY₀' : (Y₀ : ℝ) ≤ (2 : ℝ) ^ (n - l) * Real.exp (-(Real.log 2 * κ)) := by
    have : Real.exp (-(Real.log 2 * κ)) = ((2 : ℝ) ^ κ)⁻¹ := by
      rw [Real.exp_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    rw [this, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    simp only [Y₀]; push_cast
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hn1 : (n : ℝ) ^ D ≤ ((n : ℝ) + 1) ^ (D + 1) := by
    calc (n : ℝ) ^ D ≤ ((n : ℝ) + 1) ^ D := pow_le_pow_left₀ (by positivity) (by linarith) D
      _ ≤ ((n : ℝ) + 1) ^ (D + 1) := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)
  have hn2 : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) ^ (D + 1) := by
    have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ (D + 1) := by
      calc (n : ℝ) + 1 = ((n : ℝ) + 1) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)
    linarith
  set E := Real.exp (-(c₀ * κ))
  have hEpos : 0 < E := Real.exp_pos _
  have h2pos : (0 : ℝ) < 2 ^ (n - l) := by positivity
  calc ((B - A : ℕ) : ℝ) * σ + (Y₀ : ℝ) * ((n : ℝ) + 2)
      ≤ (2 : ℝ) ^ (n - l) * (|C| * (n : ℝ) ^ D * (E + E)) +
          ((2 : ℝ) ^ (n - l) * E) * ((n : ℝ) + 2) := by
        apply add_le_add
        · apply mul_le_mul hBA' _ hσ (by positivity)
          exact mul_le_mul_of_nonneg_left (add_le_add hE1 hE2) (by positivity)
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact le_trans hY₀' (mul_le_mul_of_nonneg_left hE1 h2pos.le)
    _ = (2 : ℝ) ^ (n - l) * E * (2 * |C| * (n : ℝ) ^ D + ((n : ℝ) + 2)) := by ring
    _ ≤ (2 : ℝ) ^ (n - l) * E * ((2 * |C| + 2) * ((n : ℝ) + 1) ^ (D + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [abs_nonneg C]
    _ = _ := by ring

lemma exp_log2_mul (κ : ℕ) : Real.exp (-(Real.log 2 * κ)) = ((2 : ℝ) ^ κ)⁻¹ := by
  rw [Real.exp_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]

lemma exp_half_sq (κ : ℕ) : Real.exp (-(Real.log 2 / 2 * κ)) ^ 2 = ((2 : ℝ) ^ κ)⁻¹ := by
  rw [← Real.exp_natCast_mul, ← exp_log2_mul]; congr 1; push_cast; ring

/-- `2^G √(N v₂) ≤ 2^{n−l} 2^{−κ/2}` for `v₂ ≤ 2^{n−2l−2G−κ}`. -/
lemma sqrt_term_le {n l G κ v₂ : ℕ} (hv : v₂ ≤ 2 ^ (n - 2 * l - 2 * G - κ))
    (h : 2 * l + 2 * G + κ ≤ n) :
    (2 : ℝ) ^ G * Real.sqrt (((2 ^ n : ℕ) : ℝ) * v₂) ≤
      (2 : ℝ) ^ (n - l) * Real.exp (-(Real.log 2 / 2 * κ)) := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero), mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), exp_half_sq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hv' : (v₂ : ℝ) ≤ (2 : ℝ) ^ (n - 2 * l - 2 * G - κ) := by exact_mod_cast hv
  push_cast
  calc ((2 : ℝ) ^ G) ^ 2 * ((2 : ℝ) ^ n * v₂) * 2 ^ κ
      ≤ ((2 : ℝ) ^ G) ^ 2 * ((2 : ℝ) ^ n * 2 ^ (n - 2 * l - 2 * G - κ)) * 2 ^ κ := by gcongr
    _ = ((2 : ℝ) ^ (n - l)) ^ 2 := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega

/-- `(B − A)/√v₂ ≤ 2^{n−l} 2^{−κ/2}` for `v₂ ≥ 2^κ`, `B − A ≤ 2^{n−l}`. -/
lemma inv_sqrt_term_le {n l κ v₂ Y : ℕ} (hv : 2 ^ κ ≤ v₂) (hY : Y ≤ 2 ^ (n - l)) :
    (Y : ℝ) / Real.sqrt v₂ ≤ (2 : ℝ) ^ (n - l) * Real.exp (-(Real.log 2 / 2 * κ)) := by
  have hv0 : (0 : ℝ) < v₂ := by
    have : 0 < v₂ := lt_of_lt_of_le (by positivity) hv
    exact_mod_cast this
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero), div_pow, mul_pow,
    Real.sq_sqrt hv0.le, exp_half_sq, ← div_eq_mul_inv, div_le_div_iff₀ hv0 (by positivity)]
  have h1 : (Y : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (n - l)) ^ 2 := by
    have : (Y : ℝ) ≤ (2 : ℝ) ^ (n - l) := by exact_mod_cast hY
    gcongr
  have h2 : ((2 : ℝ) ^ κ) ≤ v₂ := by exact_mod_cast hv
  nlinarith [sq_nonneg (Y : ℝ)]

lemma ninetenths_le {n l G κ : ℕ} (h : 10 * (G + l + κ) ≤ n) :
    (2 : ℝ) ^ G * ((2 ^ n : ℕ) : ℝ) ^ (9 / 10 : ℝ) ≤
      (2 : ℝ) ^ (n - l) * Real.exp (-(Real.log 2 * κ)) := by
  rw [exp_log2_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  push_cast
  rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num)]
  rw [show (2 : ℝ) ^ G * (2 : ℝ) ^ ((n : ℝ) * (9 / 10)) * 2 ^ κ =
      (2 : ℝ) ^ ((G : ℝ) + (n : ℝ) * (9 / 10) + κ) by
    rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast,
      Real.rpow_natCast]]
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : ((n - l : ℕ) : ℝ) = n - l := by rw [Nat.cast_sub (by omega)]
  rw [this]
  have : (10 * (G + l + κ) : ℕ) ≤ n := h
  have : (10 : ℝ) * (G + l + κ) ≤ n := by exact_mod_cast this
  linarith

/-- **Per-frequency estimate on a top cell.** -/
theorem freq_top (hmin : MinorAPBound) (hbox : GapLetter.BoxMajorBound) :
    ∃ c₁ > (0 : ℝ), ∃ (K : ℝ) (D : ℕ), ∀ (n l κ G A B : ℕ) (h : ℕ → ℂ) (θ : ℝ),
      1 ≤ G → (κ : ℝ) ≤ gapY n → 1000 * (3 * G + 2 * l + κ + 2) ≤ n →
      2 ^ (n - 1) ≤ A → A ≤ B → B ≤ 2 ^ n → B - A ≤ 2 ^ (n - l) → (∀ x, ‖h x‖ ≤ 1) →
      (∀ (a : ℤ) (v : ℕ), 0 < v → v ≤ 2 ^ κ → IsCoprime a (v : ℤ) →
        |(2 : ℝ) ^ G * θ - a / v| ≤ 1 / ((v : ℝ) * ((2 ^ (n - l - G - κ) : ℕ) : ℝ)) →
        ∃ e, v = 2 ^ e) →
      (∀ (a : ℤ) (v : ℕ), 0 < v → v ≤ 2 ^ κ → IsCoprime a (v : ℤ) →
        |(2 : ℝ) ^ (2 * G) * θ - a / v| ≤ 1 / ((v : ℝ) * ((2 ^ (n - 2 * l - 2 * G - κ) : ℕ) : ℝ)) →
        ∃ e, v = 2 ^ e) →
      ‖∑ m ∈ Ico A B, ((weightDn m : ℝ) : ℂ) * h (m % 2 ^ G) * eC (θ * m)‖ ≤
        K * ((n : ℝ) + 1) ^ D * (2 : ℝ) ^ (n - l) * Real.exp (-(c₁ * κ)) := by
  obtain ⟨c₀, hc₀, Kj, Dj, hmaj⟩ := major_top hbox
  obtain ⟨Cm, Dm, hCm, hminor⟩ := minor_top hmin
  refine ⟨min c₀ (Real.log 2 / 2), lt_min hc₀ (by have := Real.log_pos (show (1:ℝ) < 2 by norm_num); linarith),
    |Kj| + 5 * Cm + 4, Dj + Dm, ?_⟩
  intro n l κ G A B h θ hG hκ hn hA hAB hBn hBA hh hdy₁ hdy₂
  set c₁ := min c₀ (Real.log 2 / 2)
  set X₁ := 2 ^ (n - l - G - κ) with hX₁
  set X₂ := 2 ^ (n - 2 * l - 2 * G - κ) with hX₂
  have hX₁2 : 2 ≤ X₁ := by
    rw [hX₁]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hX₂2 : 2 ≤ X₂ := by
    rw [hX₂]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨a₁, v₁, hv₁1, hv₁X, hc₁, happ₁⟩ := dirichlet_reduced ((2 : ℝ) ^ G * θ) X₁ (by omega)
  obtain ⟨a₂, v₂, hv₂1, hv₂X, hc₂, happ₂⟩ := dirichlet_reduced ((2 : ℝ) ^ (2 * G) * θ) X₂ (by omega)
  have hE : ∀ c' : ℝ, c₁ ≤ c' → Real.exp (-(c' * κ)) ≤ Real.exp (-(c₁ * κ)) := by
    intro c' hc'
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg _)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpowJ : ((n : ℝ) + 1) ^ Dj ≤ ((n : ℝ) + 1) ^ (Dj + Dm) := pow_le_pow_right₀ hn1 (by omega)
  have hpowM : ((n : ℝ) + 1) ^ Dm ≤ ((n : ℝ) + 1) ^ (Dj + Dm) := pow_le_pow_right₀ hn1 (by omega)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - l) := by positivity
  -- the major-case closing step
  have hmajor_close : ∀ (a : ℤ) (e : ℕ) (β : ℝ), e ≤ 2 * G + κ →
      |β| * (2 : ℝ) ^ (n - 2 * l - κ - 2) ≤ 1 → θ = (a : ℝ) / 2 ^ e + β →
      ‖∑ m ∈ Ico A B, ((weightDn m : ℝ) : ℂ) * h (m % 2 ^ G) * eC (θ * m)‖ ≤
        (|Kj| + 5 * Cm + 4) * ((n : ℝ) + 1) ^ (Dj + Dm) * (2 : ℝ) ^ (n - l) *
          Real.exp (-(c₁ * κ)) := by
    intro a e β he hβ hθ
    rw [hθ]
    refine le_trans (hmaj n l κ G A B h a e β hG hκ hn hA hAB hBn hBA hh he hβ) ?_
    have := hE c₀ (min_le_left _ _)
    have hK : Kj ≤ |Kj| + 5 * Cm + 4 := by linarith [le_abs_self Kj]
    calc Kj * ((n : ℝ) + 1) ^ Dj * (2 : ℝ) ^ (n - l) * Real.exp (-(c₀ * κ))
        ≤ |Kj| * ((n : ℝ) + 1) ^ Dj * (2 : ℝ) ^ (n - l) * Real.exp (-(c₀ * κ)) := by
          gcongr; exact le_abs_self Kj
      _ ≤ (|Kj| + 5 * Cm + 4) * ((n : ℝ) + 1) ^ (Dj + Dm) * (2 : ℝ) ^ (n - l) *
          Real.exp (-(c₁ * κ)) := by
          gcongr; linarith
  by_cases hsm₁ : v₁ ≤ 2 ^ κ
  · obtain ⟨e₁, rfl⟩ := hdy₁ a₁ v₁ (by omega) hsm₁ hc₁ (by push_cast at happ₁ ⊢; exact happ₁)
    have he₁ : e₁ ≤ κ := (Nat.pow_le_pow_iff_right (by norm_num)).1 hsm₁
    refine hmajor_close a₁ (G + e₁) (θ - (a₁ : ℝ) / 2 ^ (G + e₁)) (by omega) ?_ (by ring)
    have e1 : θ - (a₁ : ℝ) / 2 ^ (G + e₁) = ((2 : ℝ) ^ G * θ - a₁ / ((2 ^ e₁ : ℕ) : ℝ)) / 2 ^ G := by
      push_cast; rw [pow_add]; field_simp
    rw [e1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ G)]
    have hv1R : (1 : ℝ) ≤ ((2 ^ e₁ : ℕ) : ℝ) := by exact_mod_cast hv₁1
    have hb : |(2 : ℝ) ^ G * θ - a₁ / ((2 ^ e₁ : ℕ) : ℝ)| ≤ 1 / (X₁ : ℝ) := by
      refine le_trans happ₁ ?_
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [(by positivity : (0 : ℝ) < X₁)]
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    calc |(2 : ℝ) ^ G * θ - a₁ / ((2 ^ e₁ : ℕ) : ℝ)| * 2 ^ (n - 2 * l - κ - 2)
        ≤ 1 / (X₁ : ℝ) * 2 ^ (n - 2 * l - κ - 2) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ ≤ 2 ^ G := by
          rw [hX₁, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
          push_cast; rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  by_cases hsm₂ : v₂ ≤ 2 ^ κ
  · obtain ⟨e₂, rfl⟩ := hdy₂ a₂ v₂ (by omega) hsm₂ hc₂ (by push_cast at happ₂ ⊢; exact happ₂)
    have he₂ : e₂ ≤ κ := (Nat.pow_le_pow_iff_right (by norm_num)).1 hsm₂
    refine hmajor_close a₂ (2 * G + e₂) (θ - (a₂ : ℝ) / 2 ^ (2 * G + e₂)) (by omega) ?_ (by ring)
    have e1 : θ - (a₂ : ℝ) / 2 ^ (2 * G + e₂) =
        ((2 : ℝ) ^ (2 * G) * θ - a₂ / ((2 ^ e₂ : ℕ) : ℝ)) / 2 ^ (2 * G) := by
      push_cast; rw [pow_add]; field_simp
    rw [e1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (2 * G))]
    have hv1R : (1 : ℝ) ≤ ((2 ^ e₂ : ℕ) : ℝ) := by exact_mod_cast hv₂1
    have hb : |(2 : ℝ) ^ (2 * G) * θ - a₂ / ((2 ^ e₂ : ℕ) : ℝ)| ≤ 1 / (X₂ : ℝ) := by
      refine le_trans happ₂ ?_
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [(by positivity : (0 : ℝ) < X₂)]
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    calc |(2 : ℝ) ^ (2 * G) * θ - a₂ / ((2 ^ e₂ : ℕ) : ℝ)| * 2 ^ (n - 2 * l - κ - 2)
        ≤ 1 / (X₂ : ℝ) * 2 ^ (n - 2 * l - κ - 2) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ ≤ 2 ^ (2 * G) := by
          rw [hX₂, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
          push_cast; rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  -- minor case
  push Not at hsm₁ hsm₂
  have hv₁2 : 2 ≤ v₁ := lt_of_le_of_lt Nat.one_le_two_pow hsm₁
  have hv₂2 : 2 ≤ v₂ := lt_of_le_of_lt Nat.one_le_two_pow hsm₂
  have h2v : |((2 : ℝ) ^ G) ^ 2 * θ - a₂ / v₂| ≤ 1 / (v₂ : ℝ) ^ 2 := by
    rw [← pow_mul, mul_comm G 2]
    refine le_trans happ₂ ?_
    apply one_div_le_one_div_of_le (by positivity)
    have : (v₂ : ℝ) ≤ X₂ := by exact_mod_cast hv₂X
    nlinarith [(by positivity : (0 : ℝ) < v₂)]
  have hNA : 2 ^ n ≤ 4 * A := by
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hmin' := hminor (2 ^ n) A B G h θ a₁ a₂ v₁ v₂ X₁ (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)) hNA hAB hBn hG hh hv₁2 hX₁2 hc₁
    hv₁X happ₁ hv₂2 hc₂ h2v
  refine le_trans hmin' ?_
  -- bound the five terms
  set E := Real.exp (-(c₁ * κ))
  have hEpos : 0 < E := Real.exp_pos _
  have hE1 : Real.exp (-(Real.log 2 * κ)) ≤ E := hE _ (le_trans (min_le_right _ _) (by
    have := Real.log_pos (show (1:ℝ) < 2 by norm_num); linarith))
  have hE2 : Real.exp (-(Real.log 2 / 2 * κ)) ≤ E := hE _ (min_le_right _ _)
  have hlogN : Real.log ((2 ^ n : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have := log_le_of_le_two_pow (X := 2 ^ n) (n := n) le_rfl; linarith
  have hlogN0 : 0 ≤ Real.log ((2 ^ n : ℕ) : ℝ) + 1 := by
    have : 0 ≤ Real.log ((2 ^ n : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)
    linarith
  have hBAR : ((B - A : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n - l) := by exact_mod_cast hBA
  have hv₁R : (2 : ℝ) ^ κ < v₁ := by exact_mod_cast hsm₁
  have hv₁X' : (v₁ : ℝ) ≤ X₁ := by exact_mod_cast hv₁X
  have t1 : (2 : ℝ) ^ G * (((B - A : ℕ) : ℝ) / (2 ^ G * v₁)) ≤ (2 : ℝ) ^ (n - l) * E := by
    rw [mul_div_assoc', mul_div_mul_left _ _ (by positivity)]
    rw [div_le_iff₀ (by linarith [(by positivity : (0:ℝ) < 2 ^ κ)])]
    calc ((B - A : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n - l) := hBAR
      _ = (2 : ℝ) ^ (n - l) * ((2 : ℝ) ^ κ)⁻¹ * 2 ^ κ := by field_simp
      _ ≤ (2 : ℝ) ^ (n - l) * E * v₁ := by
          rw [← exp_log2_mul]
          apply mul_le_mul (mul_le_mul_of_nonneg_left hE1 h2pos.le) hv₁R.le (by positivity) (by positivity)
  have t2 : (2 : ℝ) ^ G * (((B - A : ℕ) : ℝ) / (2 ^ G * Real.sqrt v₂)) ≤ (2 : ℝ) ^ (n - l) * E := by
    rw [mul_div_assoc', mul_div_mul_left _ _ (by positivity)]
    exact le_trans (inv_sqrt_term_le (Y := B - A) hsm₂.le hBA) (mul_le_mul_of_nonneg_left hE2 h2pos.le)
  have t3 : (2 : ℝ) ^ G * (v₁ : ℝ) ≤ (2 : ℝ) ^ (n - l) * E := by
    calc (2 : ℝ) ^ G * (v₁ : ℝ) ≤ (2 : ℝ) ^ G * (X₁ : ℝ) := mul_le_mul_of_nonneg_left hv₁X' (by positivity)
      _ = (2 : ℝ) ^ (n - l) * ((2 : ℝ) ^ κ)⁻¹ := by
          rw [hX₁, ← div_eq_mul_inv, eq_div_iff (by positivity)]; push_cast
          rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ (2 : ℝ) ^ (n - l) * E := by rw [← exp_log2_mul]; exact mul_le_mul_of_nonneg_left hE1 h2pos.le
  have t4 : (2 : ℝ) ^ G * Real.sqrt (((2 ^ n : ℕ) : ℝ) * v₂) ≤ (2 : ℝ) ^ (n - l) * E :=
    le_trans (sqrt_term_le hv₂X (by omega)) (mul_le_mul_of_nonneg_left hE2 h2pos.le)
  have t5 : (2 : ℝ) ^ G * ((2 ^ n : ℕ) : ℝ) ^ (9 / 10 : ℝ) ≤ (2 : ℝ) ^ (n - l) * E :=
    le_trans (ninetenths_le (by omega)) (mul_le_mul_of_nonneg_left hE1 h2pos.le)
  have hsumT : (2 : ℝ) ^ G * (((B - A : ℕ) : ℝ) / (2 ^ G * v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) +
      v₁ + Real.sqrt (((2 ^ n : ℕ) : ℝ) * v₂) + ((2 ^ n : ℕ) : ℝ) ^ (9 / 10 : ℝ)) ≤
      5 * ((2 : ℝ) ^ (n - l) * E) := by
    rw [mul_add, mul_add, mul_add, mul_add]; linarith
  have hT0 : 0 ≤ ((B - A : ℕ) : ℝ) / (2 ^ G * v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) +
      v₁ + Real.sqrt (((2 ^ n : ℕ) : ℝ) * v₂) + ((2 ^ n : ℕ) : ℝ) ^ (9 / 10 : ℝ) := by positivity
  have hlogD : (Real.log ((2 ^ n : ℕ) : ℝ) + 1) ^ Dm ≤ ((n : ℝ) + 1) ^ Dm := pow_le_pow_left₀ hlogN0 hlogN Dm
  calc (2 : ℝ) ^ G * (Cm * (Real.log ((2 ^ n : ℕ) : ℝ) + 1) ^ Dm *
        (((B - A : ℕ) : ℝ) / (2 ^ G * v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) + v₁ +
          Real.sqrt (((2 ^ n : ℕ) : ℝ) * v₂) + ((2 ^ n : ℕ) : ℝ) ^ (9 / 10 : ℝ)) + 4 * v₁)
      = Cm * (Real.log ((2 ^ n : ℕ) : ℝ) + 1) ^ Dm * ((2 : ℝ) ^ G *
        (((B - A : ℕ) : ℝ) / (2 ^ G * v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) + v₁ +
          Real.sqrt (((2 ^ n : ℕ) : ℝ) * v₂) + ((2 ^ n : ℕ) : ℝ) ^ (9 / 10 : ℝ))) +
        4 * ((2 : ℝ) ^ G * v₁) := by ring
    _ ≤ Cm * ((n : ℝ) + 1) ^ Dm * (5 * ((2 : ℝ) ^ (n - l) * E)) + 4 * ((2 : ℝ) ^ (n - l) * E) := by
        gcongr
    _ ≤ (|Kj| + 5 * Cm + 4) * ((n : ℝ) + 1) ^ (Dj + Dm) * (2 : ℝ) ^ (n - l) * E := by
        have hp1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (Dj + Dm) := one_le_pow₀ hn1
        have hX : 0 ≤ (2 : ℝ) ^ (n - l) * E := by positivity
        have k1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowM hCm) hX
        have k2 := mul_le_mul_of_nonneg_right hp1 hX
        have k3 : 0 ≤ |Kj| * ((n : ℝ) + 1) ^ (Dj + Dm) * ((2 : ℝ) ^ (n - l) * E) := by positivity
        have e1 : (|Kj| + 5 * Cm + 4) * ((n : ℝ) + 1) ^ (Dj + Dm) * (2 : ℝ) ^ (n - l) * E =
            |Kj| * ((n : ℝ) + 1) ^ (Dj + Dm) * ((2 : ℝ) ^ (n - l) * E) +
            5 * (Cm * ((n : ℝ) + 1) ^ (Dj + Dm) * ((2 : ℝ) ^ (n - l) * E)) +
            4 * (((n : ℝ) + 1) ^ (Dj + Dm) * ((2 : ℝ) ^ (n - l) * E)) := by ring
        rw [e1]
        nlinarith

end

end LetterRed

#print axioms LetterRed.major_top
#print axioms LetterRed.freq_top
