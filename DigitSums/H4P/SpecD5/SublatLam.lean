import DigitSums.H4P.SpecD5.SublatCarryDef

/-! Q13048 (fork A2): facts on `λ̄₃`, `κ_auto`, averaged contraction of digit products. -/

open Finset
open scoped BigOperators

namespace H4P.SpecD5
open H4P.SpecHL

theorem e_zero' : e 0 = 1 := by simp [e]

theorem norm1_nonneg (M : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ norm1 M :=
  le_max_of_le_left (add_nonneg (norm_nonneg _) (norm_nonneg _))

theorem norm1_mul_le (A B : Matrix (Fin 2) (Fin 2) ℂ) : norm1 (A * B) ≤ norm1 A * norm1 B := by
  have hA0 : ‖A 0 0‖ + ‖A 1 0‖ ≤ norm1 A := le_max_left _ _
  have hA1 : ‖A 0 1‖ + ‖A 1 1‖ ≤ norm1 A := le_max_right _ _
  have hB0 : ‖B 0 0‖ + ‖B 1 0‖ ≤ norm1 B := le_max_left _ _
  have hB1 : ‖B 0 1‖ + ‖B 1 1‖ ≤ norm1 B := le_max_right _ _
  have hAn := norm1_nonneg A
  have col : ∀ j : Fin 2, ‖(A * B) 0 j‖ + ‖(A * B) 1 j‖ ≤
      norm1 A * (‖B 0 j‖ + ‖B 1 j‖) := by
    intro j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h1 := norm_add_le (A 0 0 * B 0 j) (A 0 1 * B 1 j)
    have h2 := norm_add_le (A 1 0 * B 0 j) (A 1 1 * B 1 j)
    simp only [norm_mul] at h1 h2
    have := norm_nonneg (B 0 j); have := norm_nonneg (B 1 j)
    nlinarith [mul_le_mul_of_nonneg_right hA0 (norm_nonneg (B 0 j)),
      mul_le_mul_of_nonneg_right hA1 (norm_nonneg (B 1 j))]
  refine max_le ?_ ?_
  · refine (col 0).trans ?_
    exact mul_le_mul_of_nonneg_left hB0 hAn
  · refine (col 1).trans ?_
    exact mul_le_mul_of_nonneg_left hB1 hAn

theorem norm1_one : norm1 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  simp [norm1]

theorem carryM_entry_norm (b : ℕ) (hb : 0 < b) (γ : ℝ) (d : ℕ) (c' c : Fin 2) :
    ‖carryM b γ d c' c‖ =
      (1 / (b : ℝ)) * ∑ x ∈ range b, if (x + d + (c : ℕ)) / b = (c' : ℕ) then (1 : ℝ) else 0 := by
  unfold carryM
  have hconst : ∑ x ∈ range b,
      (if (x + d + (c : ℕ)) / b = (c' : ℕ) then
        e (γ * ((d : ℝ) + ((c : ℕ) : ℝ) - (b : ℝ) * ((c' : ℕ) : ℝ))) else (0 : ℂ))
      = ((∑ x ∈ range b, if (x + d + (c : ℕ)) / b = (c' : ℕ) then (1 : ℝ) else 0 : ℝ) : ℂ) *
        e (γ * ((d : ℝ) + ((c : ℕ) : ℝ) - (b : ℝ) * ((c' : ℕ) : ℝ))) := by
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs <;> simp
  rw [hconst, norm_mul, norm_mul, norm_e, mul_one]
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [norm_div, norm_one, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg (fun x _ => by split_ifs <;> norm_num))]

theorem carryM_col_sum (b : ℕ) (hb : 0 < b) (γ : ℝ) (d : ℕ) (hd : d < b) (c : Fin 2) :
    ‖carryM b γ d 0 c‖ + ‖carryM b γ d 1 c‖ = 1 := by
  rw [carryM_entry_norm b hb, carryM_entry_norm b hb]
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [← mul_add, ← Finset.sum_add_distrib]
  have : ∀ x ∈ range b,
      ((if (x + d + (c : ℕ)) / b = ((0 : Fin 2) : ℕ) then (1 : ℝ) else 0) +
       (if (x + d + (c : ℕ)) / b = ((1 : Fin 2) : ℕ) then (1 : ℝ) else 0)) = 1 := by
    intro x hx
    have hx' := mem_range.mp hx
    have hc : (c : ℕ) ≤ 1 := Nat.lt_succ_iff.mp c.isLt
    have hlt : (x + d + (c : ℕ)) / b < 2 := by
      rw [Nat.div_lt_iff_lt_mul hb]; omega
    have : (x + d + (c : ℕ)) / b = 0 ∨ (x + d + (c : ℕ)) / b = 1 := by
      generalize (x + d + (c : ℕ)) / b = q at hlt ⊢; omega
    rcases this with h | h <;> simp [h]
  rw [Finset.sum_congr rfl this]
  simp
  field_simp

theorem carryM_norm1_le (b : ℕ) (hb : 0 < b) (γ : ℝ) (d : ℕ) (hd : d < b) :
    norm1 (carryM b γ d) ≤ 1 := by
  refine max_le ?_ ?_
  · exact (carryM_col_sum b hb γ d hd 0).le
  · exact (carryM_col_sum b hb γ d hd 1).le

theorem prodFrom_norm1_le (b : ℕ) (hb : 0 < b) (γ : ℝ) (h m L : ℕ) :
    norm1 (prodFrom b γ h m L) ≤ 1 := by
  induction L with
  | zero => simp [prodFrom, norm1_one]
  | succ L ih =>
    simp only [prodFrom]
    refine (norm1_mul_le _ _).trans ?_
    have h1 := carryM_norm1_le b hb γ ((h / b ^ (m + L)) % b) (Nat.mod_lt _ hb)
    have := norm1_nonneg (prodFrom b γ h m L)
    nlinarith [norm1_nonneg (carryM b γ ((h / b ^ (m + L)) % b))]


theorem norm1_three_le (b : ℕ) (hb : 0 < b) (γ : ℝ) (d₂ d₁ d₀ : ℕ) (h2 : d₂ < b) (h1 : d₁ < b)
    (h0 : d₀ < b) :
    norm1 (carryM b γ d₂ * carryM b γ d₁ * carryM b γ d₀) ≤ 1 := by
  refine (norm1_mul_le _ _).trans ?_
  refine (mul_le_mul (((norm1_mul_le _ _).trans ?_)) (carryM_norm1_le b hb γ d₀ h0)
    (norm1_nonneg _) zero_le_one).trans (by norm_num)
  have a := carryM_norm1_le b hb γ d₂ h2
  have c := carryM_norm1_le b hb γ d₁ h1
  nlinarith [norm1_nonneg (carryM b γ d₂), norm1_nonneg (carryM b γ d₁)]

theorem lambda3bar_le_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : lambda3bar b γ ≤ 1 := by
  have hb0 : 0 < b := by omega
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb0
  unfold lambda3bar
  have : ∑ d₂ ∈ range b, ∑ d₁ ∈ range b, ∑ d₀ ∈ range b,
      norm1 (carryM b γ d₂ * carryM b γ d₁ * carryM b γ d₀) ≤ (b : ℝ) ^ 3 := by
    calc _ ≤ ∑ d₂ ∈ range b, ∑ d₁ ∈ range b, ∑ d₀ ∈ range b, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun d₂ h2 => Finset.sum_le_sum (fun d₁ h1 =>
            Finset.sum_le_sum (fun d₀ h0 => ?_)))
          exact norm1_three_le b hb0 γ _ _ _ (mem_range.mp h2) (mem_range.mp h1) (mem_range.mp h0)
      _ = (b : ℝ) ^ 3 := by simp; ring
  calc 1 / (b : ℝ) ^ 3 * _ ≤ 1 / (b : ℝ) ^ 3 * (b : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 1 := by field_simp

theorem carryM_zero_col (b : ℕ) (hb : 0 < b) (γ : ℝ) :
    carryM b γ 0 0 0 = 1 ∧ carryM b γ 0 1 0 = 0 := by
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  constructor
  · unfold carryM
    have : ∀ x ∈ range b, (if (x + 0 + (((0 : Fin 2)) : ℕ)) / b = (((0 : Fin 2)) : ℕ) then
        e (γ * (((0 : ℕ) : ℝ) + ((((0 : Fin 2)) : ℕ) : ℝ) - (b : ℝ) * ((((0 : Fin 2)) : ℕ) : ℝ)))
        else (0 : ℂ)) = 1 := by
      intro x hx
      have := mem_range.mp hx
      simp [Nat.div_eq_of_lt this, e_zero']
    rw [Finset.sum_congr rfl this]
    simp
    field_simp
  · unfold carryM
    have : ∀ x ∈ range b, (if (x + 0 + (((0 : Fin 2)) : ℕ)) / b = (((1 : Fin 2)) : ℕ) then
        e (γ * (((0 : ℕ) : ℝ) + ((((0 : Fin 2)) : ℕ) : ℝ) - (b : ℝ) * ((((1 : Fin 2)) : ℕ) : ℝ)))
        else (0 : ℂ)) = 0 := by
      intro x hx
      have := mem_range.mp hx
      simp [Nat.div_eq_of_lt this]
    rw [Finset.sum_congr rfl this]
    simp

theorem carryM_top_col (b : ℕ) (hb : 0 < b) (γ : ℝ) :
    carryM b γ (b - 1) 0 1 = 0 ∧ carryM b γ (b - 1) 1 1 = 1 := by
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hdiv : ∀ x, x < b → (x + (b - 1) + 1) / b = 1 := by
    intro x hx
    have : x + (b - 1) + 1 = x + b := by omega
    rw [this, Nat.add_div_right x hb, Nat.div_eq_of_lt hx]
  have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    rw [Nat.cast_sub hb]; simp
  constructor
  · unfold carryM
    have : ∀ x ∈ range b, (if (x + (b - 1) + (((1 : Fin 2)) : ℕ)) / b = (((0 : Fin 2)) : ℕ) then
        e (γ * (((b - 1 : ℕ) : ℝ) + ((((1 : Fin 2)) : ℕ) : ℝ) - (b : ℝ) * ((((0 : Fin 2)) : ℕ) : ℝ)))
        else (0 : ℂ)) = 0 := by
      intro x hx
      have := hdiv x (mem_range.mp hx)
      simp [this]
    rw [Finset.sum_congr rfl this]
    simp
  · unfold carryM
    have : ∀ x ∈ range b, (if (x + (b - 1) + (((1 : Fin 2)) : ℕ)) / b = (((1 : Fin 2)) : ℕ) then
        e (γ * (((b - 1 : ℕ) : ℝ) + ((((1 : Fin 2)) : ℕ) : ℝ) - (b : ℝ) * ((((1 : Fin 2)) : ℕ) : ℝ)))
        else (0 : ℂ)) = 1 := by
      intro x hx
      have := hdiv x (mem_range.mp hx)
      simp [this, hcast, e_zero']
    rw [Finset.sum_congr rfl this]
    simp
    field_simp


theorem norm1_ge_col0 (A : Matrix (Fin 2) (Fin 2) ℂ) (h0 : A 0 0 = 1) (h1 : A 1 0 = 0) :
    1 ≤ norm1 A := by
  have : ‖A 0 0‖ + ‖A 1 0‖ ≤ norm1 A := le_max_left _ _
  simpa [h0, h1] using this

theorem norm1_ge_col1 (A : Matrix (Fin 2) (Fin 2) ℂ) (h0 : A 0 1 = 0) (h1 : A 1 1 = 1) :
    1 ≤ norm1 A := by
  have : ‖A 0 1‖ + ‖A 1 1‖ ≤ norm1 A := le_max_right _ _
  simpa [h0, h1] using this

theorem lambda3bar_gt (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : 1 / (b : ℝ) ^ 3 < lambda3bar b γ := by
  have hb0 : 0 < b := by omega
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb0
  obtain ⟨a00, a10⟩ := carryM_zero_col b hb0 γ
  obtain ⟨t01, t11⟩ := carryM_top_col b hb0 γ
  set F : ℕ → ℝ := fun d₂ => ∑ d₁ ∈ range b, ∑ d₀ ∈ range b,
      norm1 (carryM b γ d₂ * carryM b γ d₁ * carryM b γ d₀) with hF
  have hnn : ∀ d₂, 0 ≤ F d₂ := fun d₂ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
    (fun _ _ => norm1_nonneg _))
  have hF0 : 1 ≤ F 0 := by
    have hm : 0 < b := hb0
    calc (1 : ℝ) ≤ norm1 (carryM b γ 0 * carryM b γ 0 * carryM b γ 0) := by
          apply norm1_ge_col0
          · simp [Matrix.mul_apply, Fin.sum_univ_two, a00, a10]
          · simp [Matrix.mul_apply, Fin.sum_univ_two, a00, a10]
      _ ≤ ∑ d₀ ∈ range b, norm1 (carryM b γ 0 * carryM b γ 0 * carryM b γ d₀) :=
          Finset.single_le_sum (f := fun d₀ => norm1 (carryM b γ 0 * carryM b γ 0 * carryM b γ d₀))
            (fun _ _ => norm1_nonneg _) (mem_range.mpr hm)
      _ ≤ F 0 := by
          refine le_trans ?_ (Finset.single_le_sum (f := fun d₁ => ∑ d₀ ∈ range b,
            norm1 (carryM b γ 0 * carryM b γ d₁ * carryM b γ d₀))
            (fun _ _ => Finset.sum_nonneg (fun _ _ => norm1_nonneg _)) (mem_range.mpr hm))
          exact le_rfl
  have hF1 : 1 ≤ F (b - 1) := by
    have hm : b - 1 < b := by omega
    calc (1 : ℝ) ≤ norm1 (carryM b γ (b-1) * carryM b γ (b-1) * carryM b γ (b-1)) := by
          apply norm1_ge_col1
          · simp [Matrix.mul_apply, Fin.sum_univ_two, t01, t11]
          · simp [Matrix.mul_apply, Fin.sum_univ_two, t01, t11]
      _ ≤ ∑ d₀ ∈ range b, norm1 (carryM b γ (b-1) * carryM b γ (b-1) * carryM b γ d₀) :=
          Finset.single_le_sum (f := fun d₀ => norm1 (carryM b γ (b-1) * carryM b γ (b-1) * carryM b γ d₀))
            (fun _ _ => norm1_nonneg _) (mem_range.mpr hm)
      _ ≤ F (b-1) := by
          refine le_trans ?_ (Finset.single_le_sum (f := fun d₁ => ∑ d₀ ∈ range b,
            norm1 (carryM b γ (b-1) * carryM b γ d₁ * carryM b γ d₀))
            (fun _ _ => Finset.sum_nonneg (fun _ _ => norm1_nonneg _)) (mem_range.mpr hm))
          exact le_rfl
  have h2 : F 0 + F (b - 1) ≤ ∑ d₂ ∈ range b, F d₂ :=
    Finset.add_le_sum (fun d _ => hnn d) (mem_range.mpr hb0) (mem_range.mpr (by omega)) (by omega)
  unfold lambda3bar
  have : (2 : ℝ) ≤ ∑ d₂ ∈ range b, ∑ d₁ ∈ range b, ∑ d₀ ∈ range b,
      norm1 (carryM b γ d₂ * carryM b γ d₁ * carryM b γ d₀) := by linarith
  have hp : 0 < 1 / (b : ℝ) ^ 3 := by positivity
  nlinarith


theorem prodFrom_split (b : ℕ) (γ : ℝ) (h m L' L : ℕ) :
    prodFrom b γ h m (L' + L) = prodFrom b γ h (m + L') L * prodFrom b γ h m L' := by
  induction L with
  | zero => simp [prodFrom]
  | succ L ih =>
    have e1 : prodFrom b γ h m (L' + (L + 1)) =
        carryM b γ ((h / b ^ (m + (L' + L))) % b) * prodFrom b γ h m (L' + L) := rfl
    have e2 : prodFrom b γ h (m + L') (L + 1) =
        carryM b γ ((h / b ^ (m + L' + L)) % b) * prodFrom b γ h (m + L') L := rfl
    rw [e1, e2, ih, Matrix.mul_assoc, add_assoc]

theorem prodFrom_shift (b : ℕ) (γ : ℝ) (h k n : ℕ) :
    prodFrom b γ h k n = prodFrom b γ (h / b ^ k) 0 n := by
  induction n with
  | zero => simp [prodFrom]
  | succ n ih =>
    simp only [prodFrom]
    rw [ih, zero_add, Nat.div_div_eq_div_mul, ← pow_add]

theorem sum_range_mul' (a c : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ range (a * c), f r = ∑ i ∈ range c, ∑ j ∈ range a, f (a * i + j) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem sum_range_pow_three (b n : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ range (b ^ (n + 3)), f r =
      ∑ q ∈ range (b ^ n), ∑ d₂ ∈ range b, ∑ d₁ ∈ range b, ∑ d₀ ∈ range b,
        f (b * (b * (b * q + d₂) + d₁) + d₀) := by
  rw [show b ^ (n + 3) = b * (b * (b * b ^ n)) by ring]
  rw [sum_range_mul' b (b * (b * b ^ n)) f]
  rw [sum_range_mul' b (b * b ^ n) (fun i => ∑ j ∈ range b, f (b * i + j))]
  rw [sum_range_mul' b (b ^ n) (fun i => ∑ d₁ ∈ range b, ∑ j ∈ range b, f (b * (b * i + d₁) + j))]

theorem digits_three (b : ℕ) (hb : 0 < b) (q d₂ d₁ d₀ : ℕ) (h2 : d₂ < b) (h1 : d₁ < b)
    (h0 : d₀ < b) :
    (b * (b * (b * q + d₂) + d₁) + d₀) / b ^ 3 = q ∧
    (b * (b * (b * q + d₂) + d₁) + d₀) % b = d₀ ∧
    ((b * (b * (b * q + d₂) + d₁) + d₀) / b ^ 1) % b = d₁ ∧
    ((b * (b * (b * q + d₂) + d₁) + d₀) / b ^ 2) % b = d₂ := by
  have e1 : (b * (b * (b * q + d₂) + d₁) + d₀) / b = b * (b * q + d₂) + d₁ := by
    rw [Nat.mul_add_div hb, Nat.div_eq_of_lt h0, add_zero]
  have e2 : (b * (b * q + d₂) + d₁) / b = b * q + d₂ := by
    rw [Nat.mul_add_div hb, Nat.div_eq_of_lt h1, add_zero]
  have e3 : (b * q + d₂) / b = q := by
    rw [Nat.mul_add_div hb, Nat.div_eq_of_lt h2, add_zero]
  have p2 : b ^ 2 = b * b := by ring
  have p3 : b ^ 3 = b * b * b := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [p3, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, e1, e2, e3]
  · simp [Nat.mul_add_mod, h0, Nat.mod_eq_of_lt]
  · rw [pow_one, e1]; simp [Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
  · rw [p2, ← Nat.div_div_eq_div_mul, e1, e2]; simp [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]


theorem key_pointwise (b : ℕ) (hb : 0 < b) (γ : ℝ) (n q d₂ d₁ d₀ : ℕ) (h2 : d₂ < b) (h1 : d₁ < b)
    (h0 : d₀ < b) :
    norm1 (prodFrom b γ (b * (b * (b * q + d₂) + d₁) + d₀) 0 (n + 3)) ≤
      norm1 (prodFrom b γ q 0 n) * norm1 (carryM b γ d₂ * carryM b γ d₁ * carryM b γ d₀) := by
  obtain ⟨e3, e0, e1, e2⟩ := digits_three b hb q d₂ d₁ d₀ h2 h1 h0
  set r := b * (b * (b * q + d₂) + d₁) + d₀ with hr
  have hs : prodFrom b γ r 0 (n + 3) = prodFrom b γ r (0 + 3) n * prodFrom b γ r 0 3 := by
    rw [show n + 3 = 3 + n from by ring]
    exact prodFrom_split b γ r 0 3 n
  have hsh : prodFrom b γ r (0 + 3) n = prodFrom b γ q 0 n := by
    rw [zero_add, prodFrom_shift, e3]
  have h3 : prodFrom b γ r 0 3 = carryM b γ d₂ * carryM b γ d₁ * carryM b γ d₀ := by
    simp only [prodFrom, zero_add, pow_zero, Nat.div_one, Matrix.mul_one]
    rw [e0, e1, e2, Matrix.mul_assoc]
  rw [hs, hsh, h3]
  exact norm1_mul_le _ _

theorem sum_norm1_prodFrom_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L : ℕ) :
    ∑ r ∈ range (b ^ L), norm1 (prodFrom b γ r 0 L) ≤ (b : ℝ) ^ L * lambda3bar b γ ^ (L / 3) := by
  have hb0 : 0 < b := by omega
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    rcases lt_or_ge L 3 with hL | hL
    · have : L / 3 = 0 := Nat.div_eq_of_lt hL
      rw [this, pow_zero, mul_one]
      calc _ ≤ ∑ r ∈ range (b ^ L), (1 : ℝ) :=
            Finset.sum_le_sum (fun r _ => prodFrom_norm1_le b hb0 γ r 0 L)
        _ = _ := by simp
    · obtain ⟨n, rfl⟩ : ∃ n, L = n + 3 := ⟨L - 3, by omega⟩
      have ihn := ih n (by omega)
      rw [sum_range_pow_three]
      set H : ℕ → ℕ → ℕ → ℝ := fun d₂ d₁ d₀ =>
        norm1 (carryM b γ d₂ * carryM b γ d₁ * carryM b γ d₀) with hH
      have hHs : ∑ d₂ ∈ range b, ∑ d₁ ∈ range b, ∑ d₀ ∈ range b, H d₂ d₁ d₀ =
          (b : ℝ) ^ 3 * lambda3bar b γ := by
        unfold lambda3bar
        have : (b : ℝ) ^ 3 ≠ 0 := by positivity
        field_simp
        rfl
      have hHnn : 0 ≤ ∑ d₂ ∈ range b, ∑ d₁ ∈ range b, ∑ d₀ ∈ range b, H d₂ d₁ d₀ :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
          (fun _ _ => norm1_nonneg _)))
      calc _ ≤ ∑ q ∈ range (b ^ n), ∑ d₂ ∈ range b, ∑ d₁ ∈ range b, ∑ d₀ ∈ range b,
              norm1 (prodFrom b γ q 0 n) * H d₂ d₁ d₀ := by
            refine Finset.sum_le_sum (fun q _ => Finset.sum_le_sum (fun d₂ h2 =>
              Finset.sum_le_sum (fun d₁ h1 => Finset.sum_le_sum (fun d₀ h0 => ?_))))
            exact key_pointwise b hb0 γ n q d₂ d₁ d₀ (mem_range.mp h2) (mem_range.mp h1)
              (mem_range.mp h0)
        _ = (∑ q ∈ range (b ^ n), norm1 (prodFrom b γ q 0 n)) *
              ∑ d₂ ∈ range b, ∑ d₁ ∈ range b, ∑ d₀ ∈ range b, H d₂ d₁ d₀ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun q _ => ?_)
            simp only [Finset.mul_sum]
        _ ≤ ((b : ℝ) ^ n * lambda3bar b γ ^ (n / 3)) * ((b : ℝ) ^ 3 * lambda3bar b γ) := by
            rw [← hHs]
            exact mul_le_mul_of_nonneg_right ihn hHnn
        _ = (b : ℝ) ^ (n + 3) * lambda3bar b γ ^ ((n + 3) / 3) := by
            rw [show (n + 3) / 3 = n / 3 + 1 from by omega, pow_succ, pow_add]
            ring


theorem kappaAuto_nonneg (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : 0 ≤ kappaAuto b γ := by
  unfold kappaAuto
  have hl : 0 < lambda3bar b γ := lt_trans (by positivity) (lambda3bar_gt b hb γ)
  have hlog : Real.log (lambda3bar b γ) ≤ 0 := Real.log_nonpos hl.le (lambda3bar_le_one b hb γ)
  have hb' : (0 : ℝ) < Real.log b := Real.log_pos (by exact_mod_cast hb)
  exact div_nonneg (by linarith) (by positivity)

theorem kappaAuto_lt_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : kappaAuto b γ < 1 := by
  unfold kappaAuto
  have hbr : (0 : ℝ) < b := by positivity
  have hb' : (0 : ℝ) < Real.log b := Real.log_pos (by exact_mod_cast hb)
  have hgt := lambda3bar_gt b hb γ
  have hl : 0 < lambda3bar b γ := lt_trans (by positivity) hgt
  have h1 : Real.log (1 / (b : ℝ) ^ 3) < Real.log (lambda3bar b γ) :=
    Real.log_lt_log (by positivity) hgt
  have h2 : Real.log (1 / (b : ℝ) ^ 3) = -(3 * Real.log b) := by
    rw [one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [div_lt_one (by positivity)]
  linarith

theorem lambda3_decay (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (S : ℕ) (hS : 1 ≤ S) :
    lambda3bar b γ ^ (Nat.log b S / 3) ≤ (lambda3bar b γ)⁻¹ * (S : ℝ) ^ (-kappaAuto b γ) := by
  have hbr : (1 : ℝ) < b := by exact_mod_cast hb
  have hb' : (0 : ℝ) < Real.log b := Real.log_pos hbr
  have hl : 0 < lambda3bar b γ := lt_trans (by positivity) (lambda3bar_gt b hb γ)
  have hl1 := lambda3bar_le_one b hb γ
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  set lam := lambda3bar b γ with hlam
  set x : ℝ := Real.log S / (3 * Real.log b) with hx
  have hSk : (S : ℝ) ^ (-kappaAuto b γ) = lam ^ x := by
    rw [Real.rpow_def_of_pos hSr, Real.rpow_def_of_pos hl]
    unfold kappaAuto
    rw [hx]; congr 1; field_simp; rw [hlam]
  rw [hSk, ← Real.rpow_neg_one, ← Real.rpow_add hl, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_ge hl hl1
  -- need  -1 + x ≤ ((L/3 : ℕ) : ℝ)
  set L := Nat.log b S with hL
  have hlt : S < b ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) S
  have hlt' : (S : ℝ) < (b : ℝ) ^ (L + 1) := by exact_mod_cast hlt
  have hlog : Real.log S < ((L : ℝ) + 1) * Real.log b := by
    have := Real.log_lt_log hSr hlt'
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at this
  have hxle : x ≤ ((L : ℝ) + 1) / 3 := by
    rw [hx, div_le_iff₀ (by positivity)]
    nlinarith
  have hnat : L ≤ 3 * (L / 3) + 2 := by omega
  have hnat' : (L : ℝ) ≤ 3 * ((L / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hnat
  linarith

end H4P.SpecD5

#print axioms H4P.SpecD5.sum_norm1_prodFrom_le
#print axioms H4P.SpecD5.lambda3bar_le_one
#print axioms H4P.SpecD5.lambda3bar_gt
#print axioms H4P.SpecD5.kappaAuto_nonneg
#print axioms H4P.SpecD5.kappaAuto_lt_one
#print axioms H4P.SpecD5.lambda3_decay
