import Mathlib
import DigitSums.D2Gem3aCore
import DigitSums.D2Gem3aTools
import DigitSums.D2Gem3aPairing
import DigitSums.D2Gem3aLayer
import DigitSums.D2Gem3aLargeTools
import DigitSums.D2Gem3aLargeCase1

/-!
# Paper D2, Section `sec:gem3a-level` — Iterative vdC + Truncation Machinery for Case 2 (L014)

Provides the clean algebraic and analytic iteration steps for Case 2 of **Proposition `prop:gem3a2-large`**:
1. `shiftProd`: the `2^{m₀}`-fold conjugated exponential product
   `∏_{ε : Fin m₀ → Bool} conjPow (boolWeight ε) (ee (β * s ((y + subsetShift h ε) % 2^lam)))`.
2. `shiftProd_step_eq`: relating `shiftProd h lam (y + w) * conj (shiftProd h lam y)` to
   `conj (shiftProd (Fin.snoc h w) lam y)`.
3. `shiftProd_trunc_eq`: finite-scale truncation of `shiftProd` from `lam'` down to `lam`
   using `ee_trunc_diff_fin`.
4. `T_level`: the level-`j` dyadic average `T_j`.
5. `step0_vdc_trunc`: base step `T_{-1}² ≤ 4 T_0 + 8 * b(lam_0) + R / M`.
6. `step_succ_vdc_trunc`: inductive step `T_j² ≤ 4 T_{j+1} + 3 * e_{j+1} + R * Q / M + 2^(j+4) * b(lam_{j+1})`.
7. `terminal_Tk_bound`: terminal pairing + expectation bound
   `T_k ≤ exp(-2^{-(k+1)(2r+2) - 2r} * distInt(β)² * (ρ / (2r+2))) + 2^{lam_k} / M`.

All theorems are proved unconditionally with standard Mathlib axioms only.
-/

namespace DigitSums.D2Gem3aLargeIter

open scoped BigOperators
open Complex Real Finset
open DigitSums.D2Gem3aCore DigitSums.D2Gem3aTools DigitSums.D2Gem3aPairing
open DigitSums.D2Gem3aLayer DigitSums.D2Gem3aLargeTools DigitSums.D2Gem3aLargeCase1

/-! ## Section 1: The `2^{m₀}`-fold shifted exponential product `shiftProd` -/

/-- The `2^{m₀}`-fold product `∏_{ε : Fin m₀ → Bool} C^{|ε|} e(β s((y + ∑_{ε_i=1} h_i) mod 2^lam))`. -/
noncomputable def shiftProd {m₀ : ℕ} (h : Fin m₀ → ℕ) (lam : ℕ) (β : ℝ) (y : ℕ) : ℂ :=
  ∏ ε : Fin m₀ → Bool,
    conjPow (boolWeight ε) (ee (β * (s ((y + subsetShift h ε) % 2 ^ lam) : ℝ)))

lemma norm_conjPow (k : ℕ) (z : ℂ) : ‖conjPow k z‖ = ‖z‖ := by
  unfold conjPow
  split_ifs <;> simp

lemma conj_conjPow (k : ℕ) (z : ℂ) : starRingEnd ℂ (conjPow k z) = conjPow (k + 1) z := by
  unfold conjPow
  by_cases hk : k % 2 = 0
  · have h1 : ¬ (k + 1) % 2 = 0 := by omega
    simp [hk, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [hk, h1]

lemma conjPow_mul (k : ℕ) (z w : ℂ) : conjPow k (z * w) = conjPow k z * conjPow k w := by
  unfold conjPow; split_ifs <;> simp

lemma shiftProd_norm_eq {m₀ : ℕ} (h : Fin m₀ → ℕ) (lam : ℕ) (β : ℝ) (y : ℕ) :
    ‖shiftProd h lam β y‖ = 1 := by
  unfold shiftProd
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro ε _
  rw [norm_conjPow, norm_ee]

lemma shiftProd_periodic {m₀ : ℕ} (h : Fin m₀ → ℕ) (lam : ℕ) (β : ℝ) (y : ℕ) :
    shiftProd h lam β (y % 2 ^ lam) = shiftProd h lam β y := by
  unfold shiftProd
  apply Finset.prod_congr rfl
  intro ε _
  rw [Nat.mod_add_mod]

/-- Splitting `Fin (m₀ + 1) → Bool` into `ε' (last) = false` and `ε' (last) = true`. -/
lemma prod_fin_succ_bool {m₀ : ℕ} {α : Type*} [CommMonoid α] (f : (Fin (m₀ + 1) → Bool) → α) :
    (∏ ε' : Fin (m₀ + 1) → Bool, f ε') =
    (∏ ε : Fin m₀ → Bool, f (Fin.snoc ε false)) *
    (∏ ε : Fin m₀ → Bool, f (Fin.snoc ε true)) := by
  let e : (Fin (m₀ + 1) → Bool) ≃ ((Fin m₀ → Bool) × Bool) :=
    { toFun := fun ε' => (Fin.init ε', ε' (Fin.last m₀))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun ε' => Fin.snoc_init_self ε'
      right_inv := fun p => by
        ext i
        · simp [Fin.init, Fin.snoc_castSucc]
        · simp [Fin.snoc_last] }
  rw [Fintype.prod_equiv e f (fun p => f (Fin.snoc p.1 p.2)) (fun ε' => by simp [e])]
  rw [Fintype.prod_prod_type]
  rw [Finset.prod_comm]
  rw [Fintype.prod_bool, mul_comm]

lemma boolWeight_snoc {m₀ : ℕ} (ε : Fin m₀ → Bool) (b : Bool) :
    boolWeight (Fin.snoc ε b) = boolWeight ε + (if b then 1 else 0) := by
  unfold boolWeight
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma subsetShift_snoc {m₀ : ℕ} (h : Fin m₀ → ℕ) (w : ℕ) (ε : Fin m₀ → Bool) (b : Bool) :
    subsetShift (Fin.snoc h w) (Fin.snoc ε b) = subsetShift h ε + (if b then w else 0) := by
  unfold subsetShift
  simp only [Finset.sum_filter]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Key algebraic identity for the vdC step:
`shiftProd h lam β (y + w) * conj (shiftProd h lam β y) = conj (shiftProd (Fin.snoc h w) lam β y)`. -/
lemma shiftProd_step_eq {m₀ : ℕ} (h : Fin m₀ → ℕ) (w lam : ℕ) (β : ℝ) (y : ℕ) :
    shiftProd h lam β (y + w) * starRingEnd ℂ (shiftProd h lam β y) =
    starRingEnd ℂ (shiftProd (Fin.snoc h w) lam β y) := by
  unfold shiftProd
  rw [prod_fin_succ_bool, map_mul, map_prod, map_prod, map_prod, mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro ε _
    have hbw : boolWeight (Fin.snoc ε false) = boolWeight ε := by simp [boolWeight_snoc]
    have hss : subsetShift (Fin.snoc h w) (Fin.snoc ε false) = subsetShift h ε := by simp [subsetShift_snoc]
    rw [hbw, hss]
  · apply Finset.prod_congr rfl
    intro ε _
    have hbw : boolWeight (Fin.snoc ε true) = boolWeight ε + 1 := by simp [boolWeight_snoc]
    have hss : subsetShift (Fin.snoc h w) (Fin.snoc ε true) = subsetShift h ε + w := by simp [subsetShift_snoc]
    rw [hbw, hss, conj_conjPow, show y + (subsetShift h ε + w) = y + w + subsetShift h ε by omega]
    have h2 : conjPow (boolWeight ε + 1 + 1)
        (ee (β * (s ((y + w + subsetShift h ε) % 2 ^ lam) : ℝ))) =
        conjPow (boolWeight ε)
        (ee (β * (s ((y + w + subsetShift h ε) % 2 ^ lam) : ℝ))) := by
      unfold conjPow
      have hmod : (boolWeight ε + 1 + 1) % 2 = boolWeight ε % 2 := by omega
      simp [hmod]
    exact h2.symm

/-- Finite-scale truncation of a vdC-differenced `shiftProd`:
if `W ≡ w (mod 2^{lam'})`, `|w| < 2^{lam - τ}`, and every shifted point `y + subsetShift h ε`
lies outside the `2^{-τ}`-layer of `2^lam`, then `lam'` can be replaced by `lam`. -/
lemma shiftProd_trunc_eq {m₀ : ℕ} (h : Fin m₀ → ℕ) {W lam lam' τ : ℕ} {w : ℤ} (β : ℝ) (y : ℕ)
    (hτ : 1 ≤ τ) (hτlam : τ < lam) (hll' : lam < lam')
    (hWmod : (W : ℤ) ≡ w [ZMOD ((2 ^ lam' : ℕ) : ℤ)])
    (hw : |w| < ((2 ^ (lam - τ) : ℕ) : ℤ))
    (hdist : ∀ ε : Fin m₀ → Bool,
      (2 : ℝ) ^ (-(τ : ℤ)) < distInt (((y + subsetShift h ε : ℕ) : ℝ) / (2 : ℝ) ^ lam)) :
    shiftProd h lam' β (y + W) * starRingEnd ℂ (shiftProd h lam' β y) =
    shiftProd h lam β (y + W) * starRingEnd ℂ (shiftProd h lam β y) := by
  unfold shiftProd
  rw [map_prod, map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro ε _
  have hcomm : ∀ (k : ℕ) (z : ℂ), starRingEnd ℂ (conjPow k z) = conjPow k (starRingEnd ℂ z) := by
    intro k z; unfold conjPow; split_ifs <;> simp
  rw [hcomm, hcomm, ← conjPow_mul, ← conjPow_mul]
  apply congrArg (conjPow (boolWeight ε))
  have harg : y + W + subsetShift h ε = (y + subsetShift h ε) + W := by omega
  rw [harg]
  exact ee_trunc_diff_fin β hτ hτlam hll' hWmod hw (hdist ε)

/-! ## Section 2: Level-`j` dyadic average `T_level` and helper bounds -/

/-- The level-`m₀` dyadic average over `d ∈ G` and `rvec : Fin m₀ → Fin R` with
multipliers `K d : Fin m₀ → ℕ` (so shift `i` is `(rvec i).val * K d i * d`). -/
noncomputable def T_level (L κ R : ℕ) {m₀ : ℕ} (G : Finset ℕ) (K : ℕ → Fin m₀ → ℕ)
    (lam : ℕ) (β : ℝ) (a : ℕ → ℕ) : ℝ :=
  ((2 : ℝ) ^ L * ((R : ℝ) ^ m₀))⁻¹ *
    ∑ d ∈ G, ∑ rvec : Fin m₀ → Fin R,
      ‖∑ m ∈ Finset.range (apLen L d (a d)),
        shiftProd (fun i => (rvec i).val * K d i * d) lam β (m * d + a d % d)‖

lemma T_level_nonneg (L κ R : ℕ) {m₀ : ℕ} (G : Finset ℕ) (K : ℕ → Fin m₀ → ℕ)
    (lam : ℕ) (β : ℝ) (a : ℕ → ℕ) :
    0 ≤ T_level L κ R G K lam β a := by
  unfold T_level
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)

lemma T_level_le_one {L κ R : ℕ} {m₀ : ℕ} {G : Finset ℕ} (K : ℕ → Fin m₀ → ℕ)
    (lam : ℕ) (β : ℝ) (a : ℕ → ℕ)
    (hκ : 1 ≤ κ) (hκL : κ - 1 ≤ L) (hR : 1 ≤ R)
    (hG : G ⊆ (Finset.Ico (2 ^ (κ - 1) : ℕ) (2 * 2 ^ (κ - 1))).filter Odd) :
    T_level L κ R G K lam β a ≤ 1 := by
  set D : ℕ := 2 ^ (κ - 1)
  set M : ℕ := 2 ^ (L - (κ - 1))
  have hDM : (D : ℝ) * (M : ℝ) = (2 : ℝ) ^ L := by
    simp only [D, M, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, Nat.add_sub_cancel' hκL]
  have hGcard : (G.card : ℝ) ≤ (D : ℝ) := by
    have h1 : G.card ≤ (Finset.Ico D (2 * D)).card :=
      (Finset.card_le_card hG).trans (Finset.card_filter_le _ _)
    rw [Nat.card_Ico, show 2 * D - D = D by omega] at h1
    exact_mod_cast h1
  unfold T_level
  rw [← hDM]
  have hinner : ∀ d ∈ G, ∀ rvec : Fin m₀ → Fin R,
      ‖∑ m ∈ Finset.range (apLen L d (a d)),
        shiftProd (fun i => (rvec i).val * K d i * d) lam β (m * d + a d % d)‖ ≤ (M : ℝ) := by
    intro d hd rvec
    have hd_ge : D ≤ d := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hG hd)).1).1
    have hMd : apLen L d (a d) ≤ M := apLen_le_div hκ hκL hd_ge
    calc ‖∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd (fun i => (rvec i).val * K d i * d) lam β (m * d + a d % d)‖
        ≤ ∑ m ∈ Finset.range (apLen L d (a d)),
            ‖shiftProd (fun i => (rvec i).val * K d i * d) lam β (m * d + a d % d)‖ :=
          norm_sum_le _ _
      _ = (apLen L d (a d) : ℝ) := by
          simp [shiftProd_norm_eq]
      _ ≤ (M : ℝ) := by exact_mod_cast hMd
  have hsum : (∑ d ∈ G, ∑ rvec : Fin m₀ → Fin R,
      ‖∑ m ∈ Finset.range (apLen L d (a d)),
        shiftProd (fun i => (rvec i).val * K d i * d) lam β (m * d + a d % d)‖) ≤
      (D : ℝ) * (M : ℝ) * ((R : ℝ) ^ m₀) := by
    calc (∑ d ∈ G, ∑ rvec : Fin m₀ → Fin R,
            ‖∑ m ∈ Finset.range (apLen L d (a d)),
              shiftProd (fun i => (rvec i).val * K d i * d) lam β (m * d + a d % d)‖)
        ≤ ∑ _d ∈ G, ∑ _rvec : Fin m₀ → Fin R, (M : ℝ) :=
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun rvec _ => hinner d hd rvec
      _ = (G.card : ℝ) * (((R : ℝ) ^ m₀) * (M : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_pi, Fintype.card_fin]
      _ ≤ (D : ℝ) * (((R : ℝ) ^ m₀) * (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hGcard (by positivity)
      _ = (D : ℝ) * (M : ℝ) * ((R : ℝ) ^ m₀) := by ring
  have hpos : (0 : ℝ) < (D : ℝ) * (M : ℝ) * ((R : ℝ) ^ m₀) := by
    have : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    positivity
  calc ((D : ℝ) * (M : ℝ) * ((R : ℝ) ^ m₀))⁻¹ *
        (∑ d ∈ G, ∑ rvec : Fin m₀ → Fin R,
          ‖∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd (fun i => (rvec i).val * K d i * d) lam β (m * d + a d % d)‖)
      ≤ ((D : ℝ) * (M : ℝ) * ((R : ℝ) ^ m₀))⁻¹ * ((D : ℝ) * (M : ℝ) * ((R : ℝ) ^ m₀)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- Helper: if `0 ≤ x ≤ 1`, `0 ≤ y`, `0 ≤ e`, and `x ≤ y + e`, then `x² ≤ y² + 3 e`. -/
lemma sq_le_sq_add_three_mul {x y e : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (he0 : 0 ≤ e) (hxy : x ≤ y + e) :
    x ^ 2 ≤ y ^ 2 + 3 * e := by
  by_cases he1 : e ≤ 1
  · by_cases hy1 : y ≤ 1
    · calc x ^ 2 ≤ (y + e) ^ 2 := pow_le_pow_left₀ hx0 hxy 2
        _ = y ^ 2 + 2 * y * e + e * e := by ring
        _ ≤ y ^ 2 + 2 * 1 * e + 1 * e := by
            have h1 : 2 * y * e ≤ 2 * 1 * e := by nlinarith
            have h2 : e * e ≤ 1 * e := by nlinarith
            linarith
        _ = y ^ 2 + 3 * e := by ring
    · push_neg at hy1
      have h1 : x ^ 2 ≤ 1 := by nlinarith
      have h2 : 1 ≤ y ^ 2 := by nlinarith
      linarith
  · push_neg at he1
    have h1 : x ^ 2 ≤ 1 := by nlinarith
    have h2 : 0 ≤ y ^ 2 := sq_nonneg y
    linarith

/-- Helper: extracting an integer `w` with `(r * K * d : ℤ) ≡ w [ZMOD 2^lam']` and
`|w| < 2^(lam - τ)` from `distInt (K * d / 2^lam') < 2^σ / 2^κQ`. -/
lemma exists_small_mod_shift {lam' lam κQ σ ρ τ r K d : ℕ}
    (hκQ_ge : ρ + σ + τ ≤ κQ)
    (hlam_eq : lam = lam' - (κQ - ρ - σ - τ))
    (hlam_le : κQ - ρ - σ - τ ≤ lam')
    (hτ_le : τ ≤ lam)
    (hr : r < 2 ^ ρ)
    (hdist : distInt ((K : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam') < (2 : ℝ) ^ σ / (2 : ℝ) ^ κQ) :
    ∃ w : ℤ, ((r * K * d : ℕ) : ℤ) ≡ w [ZMOD ((2 ^ lam' : ℕ) : ℤ)] ∧
      |w| < ((2 ^ (lam - τ) : ℕ) : ℤ) := by
  have h2lam'_pos : (0 : ℝ) < (2 : ℝ) ^ lam' := by positivity
  set x : ℝ := (K : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam'
  set q : ℤ := round x
  have hdist_eq : distInt x = |x - (q : ℝ)| := rfl
  rw [hdist_eq] at hdist
  set u : ℤ := ((K * d : ℕ) : ℤ) - q * ((2 ^ lam' : ℕ) : ℤ)
  have hu_real : (u : ℝ) = (2 : ℝ) ^ lam' * (x - (q : ℝ)) := by
    simp only [u, x]
    push_cast
    field_simp [h2lam'_pos.ne']
  have hu_abs : |(u : ℝ)| < (2 : ℝ) ^ lam' * ((2 : ℝ) ^ σ / (2 : ℝ) ^ κQ) := by
    rw [hu_real, abs_mul, abs_of_pos h2lam'_pos]
    exact mul_lt_mul_of_pos_left hdist h2lam'_pos
  refine ⟨(r : ℤ) * u, ?_, ?_⟩
  · -- (r * K * d : ℤ) ≡ r * u [ZMOD 2^lam']
    rw [Int.modEq_iff_dvd]
    refine ⟨-(r : ℤ) * q, ?_⟩
    simp only [u, Nat.cast_mul]
    ring
  · -- |(r : ℤ) * u| < 2^(lam - τ)
    have hreal : |(((r : ℤ) * u : ℤ) : ℝ)| < ((2 ^ (lam - τ) : ℕ) : ℝ) := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg r)]
      have hpow_eq : (2 : ℝ) ^ ρ * ((2 : ℝ) ^ lam' * ((2 : ℝ) ^ σ / (2 : ℝ) ^ κQ)) =
          ((2 ^ (lam - τ) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        field_simp [(by positivity : (2 : ℝ) ^ κQ ≠ 0)]
        rw [← pow_add, ← pow_add, ← pow_add, show ρ + lam' + σ = κQ + (lam - τ) by omega]
      have hr_R : (r : ℝ) < (2 : ℝ) ^ ρ := by exact_mod_cast hr
      by_cases hr0 : r = 0
      · subst hr0; simp only [Nat.cast_zero, zero_mul]; positivity
      · have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
        calc (r : ℝ) * |(u : ℝ)|
            < (r : ℝ) * ((2 : ℝ) ^ lam' * ((2 : ℝ) ^ σ / (2 : ℝ) ^ κQ)) :=
              mul_lt_mul_of_pos_left hu_abs hrpos
          _ ≤ (2 : ℝ) ^ ρ * ((2 : ℝ) ^ lam' * ((2 : ℝ) ^ σ / (2 : ℝ) ^ κQ)) :=
              mul_le_mul_of_nonneg_right hr_R.le (by positivity)
          _ = ((2 ^ (lam - τ) : ℕ) : ℝ) := hpow_eq
    exact_mod_cast hreal

/-! ## Section 3: Base Step (`j = -1 → 0`) -/

set_option maxHeartbeats 800000 in
/-- **Base step (`j = 0`)**:
`T_{-1}² ≤ 4 * T_0 + 8 * B_layer(lam₀) + R / M`,
where `G₀ = [D, 2D) ∩ Odd`, `K₀ d _ = 1`, `lam₀ = κ + ρ + τ`, `R = 2^ρ`. -/
theorem step0_vdc_trunc {L κ ρ τ : ℕ} (hκ : 1 ≤ κ) (hκL : κ - 1 ≤ L)
    (hτ : 4 ≤ τ) (hρ : 1 ≤ ρ) (hlam0_gt : τ + 4 < κ + ρ + τ)
    (hRM : 2 ^ ρ ≤ 2 ^ (L - (κ - 1))) (β : ℝ) (a : ℕ → ℕ) :
    let D : ℕ := 2 ^ (κ - 1)
    let M : ℕ := 2 ^ (L - (κ - 1))
    let R : ℕ := 2 ^ ρ
    let lam₀ : ℕ := κ + ρ + τ
    let G₀ := (Finset.Ico D (2 * D)).filter Odd
    (dyadicBlockAvg L κ β a) ^ 2 ≤
      4 * T_level L κ R (m₀ := 1) G₀ (fun _ _ => 1) lam₀ β a +
      8 * (5 / (2 : ℝ) ^ τ + 5 * (τ : ℝ) / (2 : ℝ) ^ lam₀ + 5 / (2 : ℝ) ^ (κ - 1) +
           10 * (lam₀ : ℝ) / (M : ℝ) + 10 * (lam₀ : ℝ) * (2 : ℝ) ^ lam₀ / (2 : ℝ) ^ L) +
      (R : ℝ) / (M : ℝ) := by
  intro D M R lam₀ G₀
  have hDM : (D : ℝ) * (M : ℝ) = (2 : ℝ) ^ L := by
    simp only [D, M, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, Nat.add_sub_cancel' hκL]
  have hDM_nat : 2 ^ (κ - 1) * M ≥ 2 ^ L := by
    simp only [M]; rw [← pow_add, Nat.add_sub_cancel' hκL]
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
  have hG₀_card : (G₀.card : ℝ) ≤ (D : ℝ) := by
    have h1 : G₀.card ≤ (Finset.Ico D (2 * D)).card := Finset.card_filter_le _ _
    rw [Nat.card_Ico, show 2 * D - D = D by omega] at h1
    exact_mod_cast h1
  -- Step 1: Cauchy-Schwarz + vdC (K = 1, R = 2^ρ)
  have hT_sq_vdc :
      (dyadicBlockAvg L κ β a) ^ 2 ≤
        4 / ((D : ℝ) * (M : ℝ) * (R : ℝ)) *
          ∑ d ∈ G₀, ∑ r ∈ Finset.range R,
            ‖∑ m ∈ Finset.range (apLen L d (a d)),
              ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
              starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖ +
        (2 / 3 : ℝ) * (R : ℝ) / (M : ℝ) := by
    have hT_eq : dyadicBlockAvg L κ β a = ((D : ℝ) * (M : ℝ))⁻¹ * ∑ d ∈ G₀,
        ‖∑ m ∈ Finset.range (apLen L d (a d)), ee (β * (s (m * d + a d % d) : ℝ))‖ := by
      simp only [dyadicBlockAvg, hDM, G₀, D]
    have hcs : (dyadicBlockAvg L κ β a) ^ 2 ≤ ((D : ℝ) * (M : ℝ) ^ 2)⁻¹ * ∑ d ∈ G₀,
        ‖∑ m ∈ Finset.range (apLen L d (a d)), ee (β * (s (m * d + a d % d) : ℝ))‖ ^ 2 := by
      rw [hT_eq, mul_pow]
      have h1 := sq_sum_le_card_mul_sum_sq G₀
        (fun d => ‖∑ m ∈ Finset.range (apLen L d (a d)), ee (β * (s (m * d + a d % d) : ℝ))‖)
      calc (((D : ℝ) * (M : ℝ))⁻¹) ^ 2 *
            (∑ d ∈ G₀, ‖∑ m ∈ Finset.range (apLen L d (a d)), ee (β * (s (m * d + a d % d) : ℝ))‖) ^ 2
          ≤ (((D : ℝ) * (M : ℝ))⁻¹) ^ 2 * ((G₀.card : ℝ) *
              ∑ d ∈ G₀, ‖∑ m ∈ Finset.range (apLen L d (a d)), ee (β * (s (m * d + a d % d) : ℝ))‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (((D : ℝ) * (M : ℝ))⁻¹) ^ 2 * ((D : ℝ) *
              ∑ d ∈ G₀, ‖∑ m ∈ Finset.range (apLen L d (a d)), ee (β * (s (m * d + a d % d) : ℝ))‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hG₀_card (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = ((D : ℝ) * (M : ℝ) ^ 2)⁻¹ *
              ∑ d ∈ G₀, ‖∑ m ∈ Finset.range (apLen L d (a d)), ee (β * (s (m * d + a d % d) : ℝ))‖ ^ 2 := by
            field_simp [hDpos.ne', hMpos.ne']
    have hvdc_each : ∀ d ∈ G₀,
        ‖∑ m ∈ Finset.range (apLen L d (a d)), ee (β * (s (m * d + a d % d) : ℝ))‖ ^ 2 ≤
        (4 * (M : ℝ) / (R : ℝ)) *
          ∑ r ∈ Finset.range R,
            ‖∑ m ∈ Finset.range (apLen L d (a d)),
              ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
              starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖ +
        (2 / 3 : ℝ) * (M : ℝ) * (R : ℝ) := by
      intro d hd
      have hd_ge : 2 ^ (κ - 1) ≤ d := (Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1).1
      have hNM : apLen L d (a d) ≤ M := apLen_le_div hκ hκL hd_ge
      have hv := vdc_ineq (N₁ := apLen L d (a d)) (M₁ := M) (K := 1) (R := R)
        hNM le_rfl Nat.one_le_two_pow (by simpa using hRM)
        (fun m => ee (β * (s (m.toNat * d + a d % d) : ℝ)))
        (fun m _ => by simp [norm_ee])
      simp only [Int.toNat_natCast, Nat.cast_one, mul_one] at hv
      exact hv
    have hsum_vdc := Finset.sum_le_sum hvdc_each
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_vdc
    calc (dyadicBlockAvg L κ β a) ^ 2
        ≤ ((D : ℝ) * (M : ℝ) ^ 2)⁻¹ *
            ((4 * (M : ℝ) / (R : ℝ)) *
              ∑ d ∈ G₀, ∑ r ∈ Finset.range R,
                ‖∑ m ∈ Finset.range (apLen L d (a d)),
                  ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
                  starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖ +
            (G₀.card : ℝ) * ((2 / 3 : ℝ) * (M : ℝ) * (R : ℝ))) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsum_vdc (by positivity))
      _ ≤ ((D : ℝ) * (M : ℝ) ^ 2)⁻¹ *
            ((4 * (M : ℝ) / (R : ℝ)) *
              ∑ d ∈ G₀, ∑ r ∈ Finset.range R,
                ‖∑ m ∈ Finset.range (apLen L d (a d)),
                  ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
                  starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖ +
            (D : ℝ) * ((2 / 3 : ℝ) * (M : ℝ) * (R : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hG₀_card (by positivity))
      _ = 4 / ((D : ℝ) * (M : ℝ) * (R : ℝ)) *
            ∑ d ∈ G₀, ∑ r ∈ Finset.range R,
              ‖∑ m ∈ Finset.range (apLen L d (a d)),
                ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
                starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖ +
          (2 / 3 : ℝ) * (R : ℝ) / (M : ℝ) := by
          field_simp [hDpos.ne', hMpos.ne', hRpos.ne']
  -- Step 2: Truncate each (d, r) inner sum to lam₀ = κ + ρ + τ
  let badM : ℕ → Finset ℕ := fun d =>
    (Finset.range M).filter (fun m : ℕ =>
      distInt (((m : ℝ) * (d : ℝ) + ((a d % d : ℕ) : ℝ)) / (2 : ℝ) ^ lam₀) ≤ (2 : ℝ) ^ (-(τ : ℤ)))
  have htrunc_each : ∀ d ∈ G₀, ∀ r ∈ Finset.range R,
      ‖∑ m ∈ Finset.range (apLen L d (a d)),
        ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
        starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖ ≤
      ‖∑ m ∈ Finset.range (apLen L d (a d)),
        shiftProd (fun _ : Fin 1 => r * 1 * d) lam₀ β (m * d + a d % d)‖ +
      2 * ((badM d).card : ℝ) := by
    intro d hd r hr
    have hdI := Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1
    have hrlt : r < R := Finset.mem_range.mp hr
    have hMd : apLen L d (a d) ≤ M := apLen_le_div hκ hκL hdI.1
    have hW_lt : r * d < 2 ^ (lam₀ - τ) := by
      have hd_lt : d < 2 ^ κ := by
        have h1 : 2 * 2 ^ (κ - 1) = 2 ^ κ := by rw [← pow_succ', Nat.sub_add_cancel hκ]
        omega
      calc r * d < R * 2 ^ κ := Nat.mul_lt_mul'' hrlt hd_lt
        _ = 2 ^ (lam₀ - τ) := by
            simp only [R, lam₀]; rw [← pow_add]; congr 1; omega
    let F : ℕ → ℂ := fun y =>
      ee (β * (s ((y + r * d) % 2 ^ lam₀) : ℝ)) * starRingEnd ℂ (ee (β * (s (y % 2 ^ lam₀) : ℝ)))
    have hF_norm_eq :
        ‖∑ m ∈ Finset.range (apLen L d (a d)), F (m * d + a d % d)‖ =
        ‖∑ m ∈ Finset.range (apLen L d (a d)),
          shiftProd (fun _ : Fin 1 => r * 1 * d) lam₀ β (m * d + a d % d)‖ := by
      have hsum_conj : starRingEnd ℂ (∑ m ∈ Finset.range (apLen L d (a d)), F (m * d + a d % d)) =
          ∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd (fun _ : Fin 1 => r * 1 * d) lam₀ β (m * d + a d % d) := by
        rw [map_sum]; apply Finset.sum_congr rfl; intro m _
        have hp : shiftProd (fun _ : Fin 1 => r * 1 * d) lam₀ β (m * d + a d % d) =
            ee (β * (s ((m * d + a d % d) % 2 ^ lam₀) : ℝ)) *
            starRingEnd ℂ (ee (β * (s ((m * d + a d % d + r * d) % 2 ^ lam₀) : ℝ))) := by
          unfold shiftProd; simp_rw [mul_one]; exact pairing_m0_one_eq lam₀ (r * d) (m * d + a d % d) β
        rw [hp]; simp only [F, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      rw [← Complex.norm_conj, hsum_conj]
    have hdiff :
        ‖(∑ m ∈ Finset.range (apLen L d (a d)),
            ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
            starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))) -
          ∑ m ∈ Finset.range (apLen L d (a d)), F (m * d + a d % d)‖ ≤
        2 * ((badM d).card : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      set bad := (Finset.range (apLen L d (a d))).filter (fun m : ℕ =>
        distInt (((m : ℝ) * (d : ℝ) + ((a d % d : ℕ) : ℝ)) / (2 : ℝ) ^ lam₀) ≤ (2 : ℝ) ^ (-(τ : ℤ)))
      have hbad_sub : bad ⊆ badM d :=
        Finset.filter_subset_filter _ (Finset.range_mono hMd)
      have hzero : ∀ m ∈ Finset.range (apLen L d (a d)), m ∉ bad →
          ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
            starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ))) - F (m * d + a d % d) = 0 := by
        intro m hm hnot
        have hgt : (2 : ℝ) ^ (-(τ : ℤ)) <
            distInt (((m * d + a d % d : ℕ) : ℝ) / (2 : ℝ) ^ lam₀) := by
          simp only [bad, Finset.mem_filter, hm, true_and, not_le] at hnot
          simpa [Nat.cast_add, Nat.cast_mul] using hnot
        have harg : (m + r) * d + a d % d = (m * d + a d % d) + r * d := by ring
        rw [harg]
        have heq := ee_trunc_diff_inf β (by omega : 1 ≤ τ) (by omega) hW_lt hgt
        simp only [F]; rw [heq, sub_self]
      have hsum_bad :
          (∑ m ∈ Finset.range (apLen L d (a d)),
            (ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
              starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ))) - F (m * d + a d % d))) =
          ∑ m ∈ bad,
            (ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
              starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ))) - F (m * d + a d % d)) := by
        symm; exact Finset.sum_subset (Finset.filter_subset _ _) hzero
      rw [hsum_bad]
      calc ‖∑ m ∈ bad, (ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
              starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ))) - F (m * d + a d % d))‖
          ≤ ∑ m ∈ bad, ‖ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
              starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ))) - F (m * d + a d % d)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _m ∈ bad, (2 : ℝ) := by
            apply Finset.sum_le_sum; intro m _
            calc ‖ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
                    starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ))) - F (m * d + a d % d)‖
                ≤ ‖ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
                    starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖ + ‖F (m * d + a d % d)‖ :=
                  norm_sub_le _ _
              _ = 1 + 1 := by
                  simp only [F, norm_mul, norm_ee, Complex.norm_conj, mul_one]
              _ = 2 := by norm_num
        _ = 2 * (bad.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * ((badM d).card : ℝ) := by
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hbad_sub) (by norm_num)
    have htri := norm_add_le (∑ m ∈ Finset.range (apLen L d (a d)), F (m * d + a d % d))
      ((∑ m ∈ Finset.range (apLen L d (a d)),
          ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
          starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))) -
        ∑ m ∈ Finset.range (apLen L d (a d)), F (m * d + a d % d))
    rw [add_sub_cancel, hF_norm_eq] at htri
    exact htri.trans (add_le_add le_rfl hdiff)
  -- Step 3: Sum over d ∈ G₀ and r < R, convert Finset.range R to Fin 1 → Fin R, apply layer_count_bound
  have hsum_bd :
      (∑ d ∈ G₀, ∑ r ∈ Finset.range R,
        ‖∑ m ∈ Finset.range (apLen L d (a d)),
          ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
          starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖) ≤
      (∑ d ∈ G₀, ∑ rvec : Fin 1 → Fin R,
        ‖∑ m ∈ Finset.range (apLen L d (a d)),
          shiftProd (fun i => (rvec i).val * 1 * d) lam₀ β (m * d + a d % d)‖) +
      2 * (R : ℝ) * ∑ d ∈ Finset.Ico D (2 * D), ((badM d).card : ℝ) := by
    have h1 := Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun r hr => htrunc_each d hd r hr
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hfin1 : ∀ d ∈ G₀,
        (∑ r ∈ Finset.range R,
          ‖∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd (fun _ : Fin 1 => r * 1 * d) lam₀ β (m * d + a d % d)‖) =
        ∑ rvec : Fin 1 → Fin R,
          ‖∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd (fun i => (rvec i).val * 1 * d) lam₀ β (m * d + a d % d)‖ := by
      intro d _
      let e : Fin R ≃ (Fin 1 → Fin R) :=
        { toFun := fun x _ => x
          invFun := fun f => f 0
          left_inv := fun _ => rfl
          right_inv := fun f => by funext i; fin_cases i; rfl }
      rw [← Fin.sum_univ_eq_sum_range]
      exact Fintype.sum_equiv e _ _ (fun x => rfl)
    have hG₀_sub : G₀ ⊆ Finset.Ico D (2 * D) := Finset.filter_subset _ _
    have hbad_le : (∑ d ∈ G₀, (R : ℝ) * (2 * ((badM d).card : ℝ))) ≤
        2 * (R : ℝ) * ∑ d ∈ Finset.Ico D (2 * D), ((badM d).card : ℝ) := by
      rw [show (∑ d ∈ G₀, (R : ℝ) * (2 * ((badM d).card : ℝ))) =
          2 * (R : ℝ) * ∑ d ∈ G₀, ((badM d).card : ℝ) by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hG₀_sub fun _ _ _ => Nat.cast_nonneg _)
        (by positivity)
    rw [Finset.sum_congr rfl hfin1] at h1
    linarith
  have hlayer := layer_count_bound (m := κ - 1) (M₁ := M) (L := L) (lam := lam₀) (τ := τ)
    Nat.one_le_two_pow hDM_nat hτ hlam0_gt (fun d => ((a d % d : ℕ) : ℤ))
  have hlayer_bad : ((D : ℝ) * (M : ℝ))⁻¹ * ∑ d ∈ Finset.Ico D (2 * D), ((badM d).card : ℝ) ≤
      5 / (2 : ℝ) ^ τ + 5 * (τ : ℝ) / (2 : ℝ) ^ lam₀ + 5 / (2 : ℝ) ^ (κ - 1) +
      10 * (lam₀ : ℝ) / (M : ℝ) + 10 * (lam₀ : ℝ) * (2 : ℝ) ^ lam₀ / (2 : ℝ) ^ L := by
    simpa only [D, badM, Nat.cast_pow, Nat.cast_ofNat, Int.cast_natCast] using hlayer
  have hmain :
      4 / ((D : ℝ) * (M : ℝ) * (R : ℝ)) *
        ((∑ d ∈ G₀, ∑ rvec : Fin 1 → Fin R,
          ‖∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd (fun i => (rvec i).val * 1 * d) lam₀ β (m * d + a d % d)‖) +
         2 * (R : ℝ) * ∑ d ∈ Finset.Ico D (2 * D), ((badM d).card : ℝ)) =
      4 * T_level L κ R (m₀ := 1) G₀ (fun _ _ => 1) lam₀ β a +
        8 * (((D : ℝ) * (M : ℝ))⁻¹ * ∑ d ∈ Finset.Ico D (2 * D), ((badM d).card : ℝ)) := by
    unfold T_level; rw [← hDM, pow_one]
    field_simp [hDpos.ne', hMpos.ne', hRpos.ne']; ring
  have hstep := hT_sq_vdc.trans (add_le_add (mul_le_mul_of_nonneg_left hsum_bd (by positivity)) le_rfl)
  rw [hmain] at hstep
  have h23 : (2 / 3 : ℝ) * (R : ℝ) / (M : ℝ) ≤ (R : ℝ) / (M : ℝ) := by
    have h0 : (0 : ℝ) ≤ (R : ℝ) / (M : ℝ) := by positivity
    rw [show (2 / 3 : ℝ) * (R : ℝ) / (M : ℝ) = (2 / 3 : ℝ) * ((R : ℝ) / (M : ℝ)) by ring]
    linarith
  linarith

/-! ## Section 4: Inductive Step (`j → j + 1`) -/

set_option maxHeartbeats 1200000 in
/-- **Inductive step (`j → j + 1`)**:
Given `G_next ⊆ G_cur ⊆ [D, 2D) ∩ Odd` and `K_next d ∈ [1, 2^{κ_Q}]` for `d ∈ G_next`
with `distInt (K_next d * d / 2^{lam_cur}) < 2^σ / 2^{κ_Q}`,
`T_cur² ≤ 4 * T_next + 3 * ((G_cur \ G_next).card / D) + (R * Q) / M + 2^{m₀ + 3} * B_layer(lam_next)`. -/
theorem step_succ_vdc_trunc {L κ ρ σ τ κQ m₀ lam_cur lam_next : ℕ}
    (hκ : 1 ≤ κ) (hκL : κ - 1 ≤ L) (hρ : 1 ≤ ρ) (hτ : 4 ≤ τ)
    (hκQ_ge : ρ + σ + τ ≤ κQ)
    (hlam_le : κQ - ρ - σ - τ ≤ lam_cur)
    (hlam_eq : lam_next = lam_cur - (κQ - ρ - σ - τ))
    (hlam_lt : lam_next < lam_cur)
    (hlam_next_gt : τ + 4 < lam_next)
    (hRQM : 2 ^ ρ * 2 ^ κQ ≤ 2 ^ (L - (κ - 1)))
    (G_cur G_next : Finset ℕ)
    (hG_cur : G_cur ⊆ (Finset.Ico (2 ^ (κ - 1) : ℕ) (2 * 2 ^ (κ - 1))).filter Odd)
    (hG_sub : G_next ⊆ G_cur)
    (K_cur : ℕ → Fin m₀ → ℕ) (K_next : ℕ → ℕ)
    (hK_ge : ∀ d ∈ G_next, 1 ≤ K_next d)
    (hK_le : ∀ d ∈ G_next, K_next d ≤ 2 ^ κQ)
    (hK_dist : ∀ d ∈ G_next,
      distInt ((K_next d : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam_cur) < (2 : ℝ) ^ σ / (2 : ℝ) ^ κQ)
    (β : ℝ) (a : ℕ → ℕ) :
    let D : ℕ := 2 ^ (κ - 1)
    let M : ℕ := 2 ^ (L - (κ - 1))
    let R : ℕ := 2 ^ ρ
    let Q : ℕ := 2 ^ κQ
    (T_level L κ R G_cur K_cur lam_cur β a) ^ 2 ≤
      4 * T_level L κ R G_next (fun d => (Fin.snoc (K_cur d) (K_next d) : Fin (m₀ + 1) → ℕ)) lam_next β a +
      3 * (((G_cur \ G_next).card : ℝ) / (D : ℝ)) +
      (R : ℝ) * (Q : ℝ) / (M : ℝ) +
      (2 : ℝ) ^ (m₀ + 3) *
        (5 / (2 : ℝ) ^ τ + 5 * (τ : ℝ) / (2 : ℝ) ^ lam_next + 5 / (2 : ℝ) ^ (κ - 1) +
         10 * (lam_next : ℝ) / (M : ℝ) + 10 * (lam_next : ℝ) * (2 : ℝ) ^ lam_next / (2 : ℝ) ^ L) := by
  intro D M R Q
  have hDM : (D : ℝ) * (M : ℝ) = (2 : ℝ) ^ L := by
    simp only [D, M, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, Nat.add_sub_cancel' hκL]
  have hDM_nat : 2 ^ (κ - 1) * M ≥ 2 ^ L := by
    simp only [M]; rw [← pow_add, Nat.add_sub_cancel' hκL]
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
  have hRm0_pos : (0 : ℝ) < (R : ℝ) ^ m₀ := by positivity
  have hG_next_sub : G_next ⊆ (Finset.Ico D (2 * D)).filter Odd := hG_sub.trans hG_cur
  have hG_next_card : (G_next.card : ℝ) ≤ (D : ℝ) := by
    have h1 : G_next.card ≤ (Finset.Ico D (2 * D)).card :=
      (Finset.card_le_card hG_next_sub).trans (Finset.card_filter_le _ _)
    rw [Nat.card_Ico, show 2 * D - D = D by omega] at h1
    exact_mod_cast h1
  -- Step 1: Split G_cur = G_next ∪ (G_cur \ G_next) and pass to T_good := T_level on G_next
  set T_cur := T_level L κ R G_cur K_cur lam_cur β a
  set T_good := T_level L κ R G_next K_cur lam_cur β a
  have hT_cur_le_1 : T_cur ≤ 1 := T_level_le_one K_cur lam_cur β a hκ hκL Nat.one_le_two_pow hG_cur
  have hT_split : T_cur ≤ T_good + ((G_cur \ G_next).card : ℝ) / (D : ℝ) := by
    unfold T_cur T_good T_level
    rw [← hDM, ← Finset.sum_sdiff hG_sub, mul_add]
    have hrem : ((D : ℝ) * (M : ℝ) * (R : ℝ) ^ m₀)⁻¹ *
        ∑ d ∈ G_cur \ G_next, ∑ rvec : Fin m₀ → Fin R,
          ‖∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β (m * d + a d % d)‖ ≤
        ((G_cur \ G_next).card : ℝ) / (D : ℝ) := by
      have hsum_le : (∑ d ∈ G_cur \ G_next, ∑ rvec : Fin m₀ → Fin R,
          ‖∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β (m * d + a d % d)‖) ≤
          ((G_cur \ G_next).card : ℝ) * ((R : ℝ) ^ m₀ * (M : ℝ)) := by
        calc (∑ d ∈ G_cur \ G_next, ∑ rvec : Fin m₀ → Fin R,
                ‖∑ m ∈ Finset.range (apLen L d (a d)),
                  shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β (m * d + a d % d)‖)
            ≤ ∑ _d ∈ G_cur \ G_next, ∑ _rvec : Fin m₀ → Fin R, (M : ℝ) := by
              apply Finset.sum_le_sum; intro d hd
              have hd_ge : D ≤ d := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hG_cur (Finset.mem_sdiff.mp hd).1)).1).1
              have hMd : apLen L d (a d) ≤ M := apLen_le_div hκ hκL hd_ge
              apply Finset.sum_le_sum; intro rvec _
              calc ‖∑ m ∈ Finset.range (apLen L d (a d)),
                      shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β (m * d + a d % d)‖
                  ≤ ∑ m ∈ Finset.range (apLen L d (a d)),
                      ‖shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β (m * d + a d % d)‖ :=
                    norm_sum_le _ _
                _ = (apLen L d (a d) : ℝ) := by simp [shiftProd_norm_eq]
                _ ≤ (M : ℝ) := by exact_mod_cast hMd
          _ = ((G_cur \ G_next).card : ℝ) * ((R : ℝ) ^ m₀ * (M : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_pi, Fintype.card_fin]
      calc ((D : ℝ) * (M : ℝ) * (R : ℝ) ^ m₀)⁻¹ *
            (∑ d ∈ G_cur \ G_next, ∑ rvec : Fin m₀ → Fin R,
              ‖∑ m ∈ Finset.range (apLen L d (a d)),
                shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β (m * d + a d % d)‖)
          ≤ ((D : ℝ) * (M : ℝ) * (R : ℝ) ^ m₀)⁻¹ *
              (((G_cur \ G_next).card : ℝ) * ((R : ℝ) ^ m₀ * (M : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((G_cur \ G_next).card : ℝ) / (D : ℝ) := by
            field_simp [hDpos.ne', hMpos.ne', hRm0_pos.ne']
    linarith
  have hsq_split : T_cur ^ 2 ≤ T_good ^ 2 + 3 * (((G_cur \ G_next).card : ℝ) / (D : ℝ)) :=
    sq_le_sq_add_three_mul (T_level_nonneg _ _ _ _ _ _ _ _) hT_cur_le_1
      (T_level_nonneg _ _ _ _ _ _ _ _) (by positivity) hT_split
  -- Step 2: Cauchy-Schwarz on T_good² over (d, rvec) ∈ G_next × (Fin m₀ → Fin R)
  have hT_good_sq :
      T_good ^ 2 ≤
        4 / ((D : ℝ) * (M : ℝ) * (R : ℝ) ^ (m₀ + 1)) *
          ∑ d ∈ G_next, ∑ rvec : Fin m₀ → Fin R, ∑ r ∈ Finset.range R,
            ‖∑ m ∈ Finset.range (apLen L d (a d)),
              shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β
                ((m + r * K_next d) * d + a d % d) *
              starRingEnd ℂ (shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β
                (m * d + a d % d))‖ +
        (2 / 3 : ℝ) * (R : ℝ) * (Q : ℝ) / (M : ℝ) := by
    have hcs : T_good ^ 2 ≤ ((D : ℝ) * (M : ℝ) ^ 2 * (R : ℝ) ^ m₀)⁻¹ *
        ∑ d ∈ G_next, ∑ rvec : Fin m₀ → Fin R,
          ‖∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β (m * d + a d % d)‖ ^ 2 := by
      unfold T_good T_level
      rw [← hDM, mul_pow]
      set S_prod := G_next ×ˢ (Finset.univ : Finset (Fin m₀ → Fin R))
      have hcard_prod : (S_prod.card : ℝ) ≤ (D : ℝ) * (R : ℝ) ^ m₀ := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_pi]
        simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right hG_next_card (by positivity)
      have hcs0 := sq_sum_le_card_mul_sum_sq S_prod
        (fun p => ‖∑ m ∈ Finset.range (apLen L p.1 (a p.1)),
          shiftProd (fun i => (p.2 i).val * K_cur p.1 i * p.1) lam_cur β (m * p.1 + a p.1 % p.1)‖)
      rw [Finset.sum_product, Finset.sum_product] at hcs0
      calc (((D : ℝ) * (M : ℝ) * (R : ℝ) ^ m₀)⁻¹) ^ 2 *
            (∑ d ∈ G_next, ∑ rvec : Fin m₀ → Fin R,
              ‖∑ m ∈ Finset.range (apLen L d (a d)),
                shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β (m * d + a d % d)‖) ^ 2
          ≤ (((D : ℝ) * (M : ℝ) * (R : ℝ) ^ m₀)⁻¹) ^ 2 *
              ((S_prod.card : ℝ) * ∑ d ∈ G_next, ∑ rvec : Fin m₀ → Fin R,
                ‖∑ m ∈ Finset.range (apLen L d (a d)),
                  shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β (m * d + a d % d)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs0 (by positivity)
        _ ≤ (((D : ℝ) * (M : ℝ) * (R : ℝ) ^ m₀)⁻¹) ^ 2 *
              (((D : ℝ) * (R : ℝ) ^ m₀) * ∑ d ∈ G_next, ∑ rvec : Fin m₀ → Fin R,
                ‖∑ m ∈ Finset.range (apLen L d (a d)),
                  shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β (m * d + a d % d)‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hcard_prod
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = ((D : ℝ) * (M : ℝ) ^ 2 * (R : ℝ) ^ m₀)⁻¹ *
              ∑ d ∈ G_next, ∑ rvec : Fin m₀ → Fin R,
                ‖∑ m ∈ Finset.range (apLen L d (a d)),
                  shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β (m * d + a d % d)‖ ^ 2 := by
            field_simp [hDpos.ne', hMpos.ne', hRm0_pos.ne']
    -- Apply vdc_ineq with K = K_next d, R = 2^ρ
    have hvdc_each : ∀ d ∈ G_next, ∀ rvec : Fin m₀ → Fin R,
        ‖∑ m ∈ Finset.range (apLen L d (a d)),
          shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β (m * d + a d % d)‖ ^ 2 ≤
        (4 * (M : ℝ) / (R : ℝ)) *
          ∑ r ∈ Finset.range R,
            ‖∑ m ∈ Finset.range (apLen L d (a d)),
              shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β
                ((m + r * K_next d) * d + a d % d) *
              starRingEnd ℂ (shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β
                (m * d + a d % d))‖ +
        (2 / 3 : ℝ) * (M : ℝ) * (R : ℝ) * (Q : ℝ) := by
      intro d hd rvec
      have hd_ge : D ≤ d := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hG_next_sub hd)).1).1
      have hNM : apLen L d (a d) ≤ M := apLen_le_div hκ hκL hd_ge
      have hRKM : R * K_next d ≤ M := (Nat.mul_le_mul_left R (hK_le d hd)).trans hRQM
      have hv := vdc_ineq (N₁ := apLen L d (a d)) (M₁ := M) (K := K_next d) (R := R)
        hNM (hK_ge d hd) Nat.one_le_two_pow hRKM
        (fun m => shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β (m.toNat * d + a d % d))
        (fun m _ => by rw [shiftProd_norm_eq])
      have hconv : ∀ m r : ℕ, ((m : ℤ) + (r : ℤ) * (K_next d : ℤ)).toNat = m + r * K_next d := by
        intro m r; omega
      simp only [hconv, Int.toNat_natCast] at hv
      have hKQ : (2 / 3 : ℝ) * (M : ℝ) * (R : ℝ) * (K_next d : ℝ) ≤
          (2 / 3 : ℝ) * (M : ℝ) * (R : ℝ) * (Q : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hK_le d hd) (by positivity)
      linarith
    have hsum_vdc :
        (∑ d ∈ G_next, ∑ rvec : Fin m₀ → Fin R,
          ‖∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β (m * d + a d % d)‖ ^ 2) ≤
        (4 * (M : ℝ) / (R : ℝ)) *
          (∑ d ∈ G_next, ∑ rvec : Fin m₀ → Fin R, ∑ r ∈ Finset.range R,
            ‖∑ m ∈ Finset.range (apLen L d (a d)),
              shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β
                ((m + r * K_next d) * d + a d % d) *
              starRingEnd ℂ (shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β
                (m * d + a d % d))‖) +
        (D : ℝ) * (R : ℝ) ^ m₀ * ((2 / 3 : ℝ) * (M : ℝ) * (R : ℝ) * (Q : ℝ)) := by
      have h1 := Finset.sum_le_sum (s := G_next) fun d hd =>
        Finset.sum_le_sum (s := Finset.univ) fun rvec _ => hvdc_each d hd rvec
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_pow] at h1
      have h2 : (G_next.card : ℝ) * ((R : ℝ) ^ m₀ * ((2 / 3 : ℝ) * (M : ℝ) * (R : ℝ) * (Q : ℝ))) ≤
          (D : ℝ) * (R : ℝ) ^ m₀ * ((2 / 3 : ℝ) * (M : ℝ) * (R : ℝ) * (Q : ℝ)) := by
        rw [mul_assoc (D : ℝ)]; exact mul_le_mul_of_nonneg_right hG_next_card (by positivity)
      have h1_rw : (2 / 3 : ℝ) * (M : ℝ) * (R : ℝ) * ((G_next.card : ℝ) * ((R : ℝ) ^ m₀ * (Q : ℝ))) =
          (G_next.card : ℝ) * ((R : ℝ) ^ m₀ * ((2 / 3 : ℝ) * (M : ℝ) * (R : ℝ) * (Q : ℝ))) := by ring
      linarith
    calc T_good ^ 2
        ≤ ((D : ℝ) * (M : ℝ) ^ 2 * (R : ℝ) ^ m₀)⁻¹ *
            ((4 * (M : ℝ) / (R : ℝ)) *
              (∑ d ∈ G_next, ∑ rvec : Fin m₀ → Fin R, ∑ r ∈ Finset.range R,
                ‖∑ m ∈ Finset.range (apLen L d (a d)),
                  shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β
                    ((m + r * K_next d) * d + a d % d) *
                  starRingEnd ℂ (shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β
                    (m * d + a d % d))‖) +
            (D : ℝ) * (R : ℝ) ^ m₀ * ((2 / 3 : ℝ) * (M : ℝ) * (R : ℝ) * (Q : ℝ))) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsum_vdc (by positivity))
      _ = 4 / ((D : ℝ) * (M : ℝ) * (R : ℝ) ^ (m₀ + 1)) *
            (∑ d ∈ G_next, ∑ rvec : Fin m₀ → Fin R, ∑ r ∈ Finset.range R,
              ‖∑ m ∈ Finset.range (apLen L d (a d)),
                shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β
                  ((m + r * K_next d) * d + a d % d) *
                starRingEnd ℂ (shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β
                  (m * d + a d % d))‖) +
          (2 / 3 : ℝ) * (R : ℝ) * (Q : ℝ) / (M : ℝ) := by
          rw [pow_succ]; field_simp [hDpos.ne', hMpos.ne', hRpos.ne', hRm0_pos.ne']; ring
  -- Step 3: Truncate each inner sum from lam_cur down to lam_next
  let badM : (Fin m₀ → Fin R) → (Fin m₀ → Bool) → ℕ → Finset ℕ := fun rvec ε d =>
    (Finset.range M).filter (fun m : ℕ =>
      distInt (((m : ℝ) * (d : ℝ) +
        (((a d % d + subsetShift (fun i => (rvec i).val * K_cur d i * d) ε : ℕ) : ℤ) : ℝ)) /
        (2 : ℝ) ^ lam_next) ≤ (2 : ℝ) ^ (-(τ : ℤ)))
  have htrunc_each : ∀ d ∈ G_next, ∀ rvec : Fin m₀ → Fin R, ∀ r ∈ Finset.range R,
      ‖∑ m ∈ Finset.range (apLen L d (a d)),
        shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β
          ((m + r * K_next d) * d + a d % d) *
        starRingEnd ℂ (shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β
          (m * d + a d % d))‖ ≤
      ‖∑ m ∈ Finset.range (apLen L d (a d)),
        shiftProd (Fin.snoc (fun i => (rvec i).val * K_cur d i * d) (r * K_next d * d))
          lam_next β (m * d + a d % d)‖ +
      2 * ∑ ε : Fin m₀ → Bool, ((badM rvec ε d).card : ℝ) := by
    intro d hd rvec r hr
    have hd_ge : D ≤ d := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hG_next_sub hd)).1).1
    have hMd : apLen L d (a d) ≤ M := apLen_le_div hκ hκL hd_ge
    have hrlt : r < R := Finset.mem_range.mp hr
    obtain ⟨w, hWmod, hw⟩ := exists_small_mod_shift hκQ_ge hlam_eq hlam_le (by omega) hrlt (hK_dist d hd)
    set hvec : Fin m₀ → ℕ := fun i => (rvec i).val * K_cur d i * d
    set W : ℕ := r * K_next d * d
    have hnorm_next :
        ‖∑ m ∈ Finset.range (apLen L d (a d)),
          shiftProd hvec lam_next β (m * d + a d % d + W) *
          starRingEnd ℂ (shiftProd hvec lam_next β (m * d + a d % d))‖ =
        ‖∑ m ∈ Finset.range (apLen L d (a d)),
          shiftProd (Fin.snoc hvec W) lam_next β (m * d + a d % d)‖ := by
      rw [← Complex.norm_conj]; congr 1; rw [map_sum]
      apply Finset.sum_congr rfl; intro m _
      rw [shiftProd_step_eq hvec W lam_next β (m * d + a d % d)]
      simp
    have harg_eq : ∀ m, (m + r * K_next d) * d + a d % d = m * d + a d % d + W := fun m => by
      simp only [W]; ring
    simp_rw [harg_eq]
    -- Bound the difference by 2 * ∑_ε (badM rvec ε d).card
    set badUnion : Finset ℕ := (Finset.range (apLen L d (a d))).filter (fun m : ℕ =>
      ∃ ε : Fin m₀ → Bool, m ∈ badM rvec ε d)
    have hbad_card : (badUnion.card : ℝ) ≤ ∑ ε : Fin m₀ → Bool, ((badM rvec ε d).card : ℝ) := by
      have hsub : badUnion ⊆ Finset.univ.biUnion (fun ε => badM rvec ε d) := by
        intro m hm
        rcases (Finset.mem_filter.mp hm).2 with ⟨ε, hε⟩
        exact Finset.mem_biUnion.mpr ⟨ε, Finset.mem_univ ε, hε⟩
      have h1 : badUnion.card ≤ ∑ ε : Fin m₀ → Bool, (badM rvec ε d).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast h1
    have hdiff :
        ‖(∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd hvec lam_cur β (m * d + a d % d + W) *
            starRingEnd ℂ (shiftProd hvec lam_cur β (m * d + a d % d))) -
          (∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd hvec lam_next β (m * d + a d % d + W) *
            starRingEnd ℂ (shiftProd hvec lam_next β (m * d + a d % d)))‖ ≤
        2 * ∑ ε : Fin m₀ → Bool, ((badM rvec ε d).card : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      have hzero : ∀ m ∈ Finset.range (apLen L d (a d)), m ∉ badUnion →
          shiftProd hvec lam_cur β (m * d + a d % d + W) *
            starRingEnd ℂ (shiftProd hvec lam_cur β (m * d + a d % d)) -
          shiftProd hvec lam_next β (m * d + a d % d + W) *
            starRingEnd ℂ (shiftProd hvec lam_next β (m * d + a d % d)) = 0 := by
        intro m hm hnot
        have hgt : ∀ ε : Fin m₀ → Bool,
            (2 : ℝ) ^ (-(τ : ℤ)) <
              distInt (((m * d + a d % d + subsetShift hvec ε : ℕ) : ℝ) / (2 : ℝ) ^ lam_next) := by
          intro ε
          have hmM : m ∈ Finset.range M := Finset.range_mono hMd hm
          have hne : m ∉ badM rvec ε d := fun hmem =>
            hnot (Finset.mem_filter.mpr ⟨hm, ⟨ε, hmem⟩⟩)
          simp only [badM, Finset.mem_filter, hmM, true_and, not_le] at hne
          have hcast : (((m * d + a d % d + subsetShift hvec ε : ℕ) : ℝ)) =
              (m : ℝ) * (d : ℝ) + (((a d % d + subsetShift hvec ε : ℕ) : ℤ) : ℝ) := by
            rw [Int.cast_natCast]; push_cast; ring
          rw [hcast]; simpa only [hvec] using hne
        have heq := shiftProd_trunc_eq hvec β (m * d + a d % d) (by omega : 1 ≤ τ)
          (by omega : τ < lam_next) hlam_lt hWmod hw hgt
        rw [heq, sub_self]
      have hsum_bad :
          (∑ m ∈ Finset.range (apLen L d (a d)),
            (shiftProd hvec lam_cur β (m * d + a d % d + W) *
              starRingEnd ℂ (shiftProd hvec lam_cur β (m * d + a d % d)) -
             shiftProd hvec lam_next β (m * d + a d % d + W) *
              starRingEnd ℂ (shiftProd hvec lam_next β (m * d + a d % d)))) =
          ∑ m ∈ badUnion,
            (shiftProd hvec lam_cur β (m * d + a d % d + W) *
              starRingEnd ℂ (shiftProd hvec lam_cur β (m * d + a d % d)) -
             shiftProd hvec lam_next β (m * d + a d % d + W) *
              starRingEnd ℂ (shiftProd hvec lam_next β (m * d + a d % d))) := by
        symm; exact Finset.sum_subset (Finset.filter_subset _ _) hzero
      rw [hsum_bad]
      calc ‖∑ m ∈ badUnion,
              (shiftProd hvec lam_cur β (m * d + a d % d + W) *
                starRingEnd ℂ (shiftProd hvec lam_cur β (m * d + a d % d)) -
               shiftProd hvec lam_next β (m * d + a d % d + W) *
                starRingEnd ℂ (shiftProd hvec lam_next β (m * d + a d % d)))‖
          ≤ ∑ m ∈ badUnion,
              ‖shiftProd hvec lam_cur β (m * d + a d % d + W) *
                starRingEnd ℂ (shiftProd hvec lam_cur β (m * d + a d % d)) -
               shiftProd hvec lam_next β (m * d + a d % d + W) *
                starRingEnd ℂ (shiftProd hvec lam_next β (m * d + a d % d))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _m ∈ badUnion, (2 : ℝ) := by
            apply Finset.sum_le_sum; intro m _
            calc ‖shiftProd hvec lam_cur β (m * d + a d % d + W) *
                    starRingEnd ℂ (shiftProd hvec lam_cur β (m * d + a d % d)) -
                   shiftProd hvec lam_next β (m * d + a d % d + W) *
                    starRingEnd ℂ (shiftProd hvec lam_next β (m * d + a d % d))‖
                ≤ ‖shiftProd hvec lam_cur β (m * d + a d % d + W) *
                    starRingEnd ℂ (shiftProd hvec lam_cur β (m * d + a d % d))‖ +
                  ‖shiftProd hvec lam_next β (m * d + a d % d + W) *
                    starRingEnd ℂ (shiftProd hvec lam_next β (m * d + a d % d))‖ :=
                  norm_sub_le _ _
              _ = 1 + 1 := by simp [norm_mul, shiftProd_norm_eq]
              _ = 2 := by norm_num
        _ = 2 * (badUnion.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * ∑ ε : Fin m₀ → Bool, ((badM rvec ε d).card : ℝ) := by linarith
    have htri := norm_add_le
      (∑ m ∈ Finset.range (apLen L d (a d)),
        shiftProd hvec lam_next β (m * d + a d % d + W) *
        starRingEnd ℂ (shiftProd hvec lam_next β (m * d + a d % d)))
      ((∑ m ∈ Finset.range (apLen L d (a d)),
        shiftProd hvec lam_cur β (m * d + a d % d + W) *
        starRingEnd ℂ (shiftProd hvec lam_cur β (m * d + a d % d))) -
       (∑ m ∈ Finset.range (apLen L d (a d)),
        shiftProd hvec lam_next β (m * d + a d % d + W) *
        starRingEnd ℂ (shiftProd hvec lam_next β (m * d + a d % d))))
    rw [add_sub_cancel, hnorm_next] at htri
    linarith
  -- Step 4: Sum over d ∈ G_next, rvec, r < R and apply layer_count_bound for each (rvec, ε)
  have hsum_all :
      (∑ d ∈ G_next, ∑ rvec : Fin m₀ → Fin R, ∑ r ∈ Finset.range R,
        ‖∑ m ∈ Finset.range (apLen L d (a d)),
          shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β
            ((m + r * K_next d) * d + a d % d) *
          starRingEnd ℂ (shiftProd (fun i => (rvec i).val * K_cur d i * d) lam_cur β
            (m * d + a d % d))‖) ≤
      (∑ d ∈ G_next, ∑ rvec' : Fin (m₀ + 1) → Fin R,
        ‖∑ m ∈ Finset.range (apLen L d (a d)),
          shiftProd (fun i => (rvec' i).val * (Fin.snoc (K_cur d) (K_next d) : Fin (m₀ + 1) → ℕ) i * d)
            lam_next β (m * d + a d % d)‖) +
      2 * (R : ℝ) * ∑ rvec : Fin m₀ → Fin R, ∑ ε : Fin m₀ → Bool,
        ∑ d ∈ Finset.Ico D (2 * D), ((badM rvec ε d).card : ℝ) := by
    have h1 := Finset.sum_le_sum (s := G_next) fun d hd =>
      Finset.sum_le_sum (s := Finset.univ) fun rvec _ =>
        Finset.sum_le_sum (s := Finset.range R) fun r hr => htrunc_each d hd rvec r hr
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    -- Re-index (rvec, r) ↔ rvec' : Fin (m₀ + 1) → Fin R
    have hreindex : ∀ d ∈ G_next,
        (∑ rvec : Fin m₀ → Fin R, ∑ r ∈ Finset.range R,
          ‖∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd (Fin.snoc (fun i => (rvec i).val * K_cur d i * d) (r * K_next d * d))
              lam_next β (m * d + a d % d)‖) =
        ∑ rvec' : Fin (m₀ + 1) → Fin R,
          ‖∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd (fun i => (rvec' i).val * (Fin.snoc (K_cur d) (K_next d) : Fin (m₀ + 1) → ℕ) i * d)
              lam_next β (m * d + a d % d)‖ := by
      intro d _
      let e : ((Fin m₀ → Fin R) × Fin R) ≃ (Fin (m₀ + 1) → Fin R) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun f => (Fin.init f, f (Fin.last m₀))
          left_inv := fun p => by
            ext i
            · simp [Fin.init, Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun f => Fin.snoc_init_self f }
      simp_rw [← Fin.sum_univ_eq_sum_range]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ (fun p => ?_)
      apply congrArg (‖·‖)
      apply Finset.sum_congr rfl; intro m _
      refine congrArg (fun h => shiftProd h lam_next β (m * d + a d % d)) ?_
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [e, Fin.snoc_last]
      · intro j; simp [e, Fin.snoc_castSucc]
    rw [Finset.sum_congr rfl hreindex] at h1
    -- Swap sums on the error term and enlarge G_next ⊆ Ico D (2 * D)
    have herr :
        (∑ d ∈ G_next, ∑ rvec : Fin m₀ → Fin R,
          (R : ℝ) * (2 * ∑ ε : Fin m₀ → Bool, ((badM rvec ε d).card : ℝ))) ≤
        2 * (R : ℝ) * ∑ rvec : Fin m₀ → Fin R, ∑ ε : Fin m₀ → Bool,
          ∑ d ∈ Finset.Ico D (2 * D), ((badM rvec ε d).card : ℝ) := by
      have hswap : (∑ d ∈ G_next, ∑ rvec : Fin m₀ → Fin R,
            (R : ℝ) * (2 * ∑ ε : Fin m₀ → Bool, ((badM rvec ε d).card : ℝ))) =
          2 * (R : ℝ) * ∑ rvec : Fin m₀ → Fin R, ∑ ε : Fin m₀ → Bool,
            ∑ d ∈ G_next, ((badM rvec ε d).card : ℝ) := by
        rw [Finset.sum_comm]
        simp_rw [← mul_assoc, show (R : ℝ) * 2 = 2 * (R : ℝ) by ring, ← Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro rvec _
        exact Finset.sum_comm
      rw [hswap]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum; intro rvec _
      apply Finset.sum_le_sum; intro ε _
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (hG_next_sub.trans (Finset.filter_subset _ _)) (fun _ _ _ => Nat.cast_nonneg _)
    linarith
  -- Bound each (rvec, ε) layer sum via layer_count_bound
  set B_lay : ℝ := 5 / (2 : ℝ) ^ τ + 5 * (τ : ℝ) / (2 : ℝ) ^ lam_next + 5 / (2 : ℝ) ^ (κ - 1) +
    10 * (lam_next : ℝ) / (M : ℝ) + 10 * (lam_next : ℝ) * (2 : ℝ) ^ lam_next / (2 : ℝ) ^ L
  have hlayer_each : ∀ (rvec : Fin m₀ → Fin R) (ε : Fin m₀ → Bool),
      ∑ d ∈ Finset.Ico D (2 * D), ((badM rvec ε d).card : ℝ) ≤ (D : ℝ) * (M : ℝ) * B_lay := by
    intro rvec ε
    have hl := layer_count_bound (m := κ - 1) (M₁ := M) (L := L) (lam := lam_next) (τ := τ)
      Nat.one_le_two_pow hDM_nat hτ hlam_next_gt
      (fun d => ((a d % d + subsetShift (fun i => (rvec i).val * K_cur d i * d) ε : ℕ) : ℤ))
    have hl' : ((D : ℝ) * (M : ℝ))⁻¹ * ∑ d ∈ Finset.Ico D (2 * D), ((badM rvec ε d).card : ℝ) ≤ B_lay := by
      simpa [D, badM, B_lay, Nat.cast_pow, Nat.cast_ofNat] using hl
    have hmul := mul_le_mul_of_nonneg_left hl' (by positivity : (0 : ℝ) ≤ (D : ℝ) * (M : ℝ))
    rwa [mul_inv_cancel_left₀ (by positivity)] at hmul
  have hlayer_sum :
      (∑ rvec : Fin m₀ → Fin R, ∑ ε : Fin m₀ → Bool,
        ∑ d ∈ Finset.Ico D (2 * D), ((badM rvec ε d).card : ℝ)) ≤
      (R : ℝ) ^ m₀ * (2 : ℝ) ^ m₀ * ((D : ℝ) * (M : ℝ) * B_lay) := by
    calc (∑ rvec : Fin m₀ → Fin R, ∑ ε : Fin m₀ → Bool,
            ∑ d ∈ Finset.Ico D (2 * D), ((badM rvec ε d).card : ℝ))
        ≤ ∑ _rvec : Fin m₀ → Fin R, ∑ _ε : Fin m₀ → Bool, ((D : ℝ) * (M : ℝ) * B_lay) :=
          Finset.sum_le_sum fun rvec _ => Finset.sum_le_sum fun ε _ => hlayer_each rvec ε
      _ = (R : ℝ) ^ m₀ * (2 : ℝ) ^ m₀ * ((D : ℝ) * (M : ℝ) * B_lay) := by
          simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_pi, Fintype.card_fin]
          ring
  have hmain_comb :
      4 / ((D : ℝ) * (M : ℝ) * (R : ℝ) ^ (m₀ + 1)) *
        ((∑ d ∈ G_next, ∑ rvec' : Fin (m₀ + 1) → Fin R,
          ‖∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd (fun i => (rvec' i).val * (Fin.snoc (K_cur d) (K_next d) : Fin (m₀ + 1) → ℕ) i * d)
              lam_next β (m * d + a d % d)‖) +
         2 * (R : ℝ) * ((R : ℝ) ^ m₀ * (2 : ℝ) ^ m₀ * ((D : ℝ) * (M : ℝ) * B_lay))) =
      4 * T_level L κ R G_next (fun d => (Fin.snoc (K_cur d) (K_next d) : Fin (m₀ + 1) → ℕ)) lam_next β a +
        (2 : ℝ) ^ (m₀ + 3) * B_lay := by
    unfold T_level; rw [← hDM]
    have hpow2 : (2 : ℝ) ^ (m₀ + 3) = 8 * (2 : ℝ) ^ m₀ := by rw [pow_add]; norm_num; ring
    rw [hpow2, pow_succ]
    field_simp [hDpos.ne', hMpos.ne', hRpos.ne', hRm0_pos.ne']
    ring
  have hstep1 := hT_good_sq.trans
    (add_le_add (mul_le_mul_of_nonneg_left
      (hsum_all.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlayer_sum (by positivity))))
      (by positivity)) le_rfl)
  rw [hmain_comb] at hstep1
  have h23 : (2 / 3 : ℝ) * (R : ℝ) * (Q : ℝ) / (M : ℝ) ≤ (R : ℝ) * (Q : ℝ) / (M : ℝ) := by
    have h0 : (0 : ℝ) ≤ (R : ℝ) * (Q : ℝ) / (M : ℝ) := by positivity
    rw [show (2 / 3 : ℝ) * (R : ℝ) * (Q : ℝ) / (M : ℝ) = (2 / 3 : ℝ) * ((R : ℝ) * (Q : ℝ) / (M : ℝ)) by ring]
    linarith
  have hfin : T_cur ^ 2 ≤
      4 * T_level L κ R G_next (fun d => (Fin.snoc (K_cur d) (K_next d) : Fin (m₀ + 1) → ℕ)) lam_next β a +
      3 * (((G_cur \ G_next).card : ℝ) / (D : ℝ)) +
      (R : ℝ) * (Q : ℝ) / (M : ℝ) + (2 : ℝ) ^ (m₀ + 3) * B_lay := by linarith
  exact hfin

/-! ## Section 5: Terminal Step (`T_k` via `periodic_ap_sum_le` + `binary_carry_isolation_pairing` + `avg_pow_pairingK`) -/

/-- **Terminal step**:
If every `d ∈ G_k` is odd, every `K_k d i` is odd, `1 ≤ m₀ < 2^r`, and `2*r + 2 ≤ ρ ≤ lam_k`, then
`T_k ≤ exp(-2^{-(m₀ * (2*r+2) + 2*r)} * distInt(β)² * (ρ / (2*r+2))) + 2^{lam_k} / M`. -/
theorem terminal_Tk_bound {L κ ρ r m₀ lam_k : ℕ}
    (hκ : 1 ≤ κ) (hκL : κ - 1 ≤ L)
    (hm₀ : 1 ≤ m₀) (hr : m₀ < 2 ^ r) (hBρ : 2 * r + 2 ≤ ρ) (hρlam : ρ ≤ lam_k)
    (G_k : Finset ℕ) (hG_k : G_k ⊆ (Finset.Ico (2 ^ (κ - 1) : ℕ) (2 * 2 ^ (κ - 1))).filter Odd)
    (K_k : ℕ → Fin m₀ → ℕ) (hK_odd : ∀ d ∈ G_k, ∀ i : Fin m₀, Odd (K_k d i))
    (β : ℝ) (a : ℕ → ℕ) :
    let M : ℕ := 2 ^ (L - (κ - 1))
    let B : ℕ := 2 * r + 2
    T_level L κ (2 ^ ρ) G_k K_k lam_k β a ≤
      Real.exp (-((2 : ℝ) ^ (-((m₀ * B + 2 * r : ℕ) : ℤ))) * (distInt β) ^ 2 * ((ρ / B : ℕ) : ℝ)) +
      (2 : ℝ) ^ lam_k / (M : ℝ) := by
  intro M B
  set D : ℕ := 2 ^ (κ - 1)
  set R : ℕ := 2 ^ ρ
  have hDM : (D : ℝ) * (M : ℝ) = (2 : ℝ) ^ L := by
    simp only [D, M, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, Nat.add_sub_cancel' hκL]
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hRm0_pos : (0 : ℝ) < (R : ℝ) ^ m₀ := by positivity
  have hG_card : (G_k.card : ℝ) ≤ (D : ℝ) := by
    have h1 : G_k.card ≤ (Finset.Ico D (2 * D)).card :=
      (Finset.card_le_card hG_k).trans (Finset.card_filter_le _ _)
    rw [Nat.card_Ico, show 2 * D - D = D by omega] at h1
    exact_mod_cast h1
  set α : ℝ := (2 : ℝ) ^ (-(2 * (r : ℤ))) * (distInt β) ^ 2
  have hα_bd : ∀ d ∈ G_k, ∀ rvec : Fin m₀ → Fin R,
      ‖∑ m ∈ Finset.range (apLen L d (a d)),
        shiftProd (fun i => (rvec i).val * K_k d i * d) lam_k β (m * d + a d % d)‖ ≤
      (M : ℝ) * (1 - α) ^ (pairingK m₀ r ρ (fun i => (rvec i).val * (K_k d i * d))) +
      (2 : ℝ) ^ lam_k := by
    intro d hd rvec
    have hd_ge : D ≤ d := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hG_k hd)).1).1
    have hdodd : Odd d := (Finset.mem_filter.mp (hG_k hd)).2
    have hMd : apLen L d (a d) ≤ M := apLen_le_div hκ hκL hd_ge
    let F : ℕ → ℂ := shiftProd (fun i => (rvec i).val * K_k d i * d) lam_k β
    have hper := periodic_ap_sum_le (lam := lam_k) hdodd hMd (a d % d) F
      (shiftProd_periodic _ _ _) (fun y => le_of_eq (shiftProd_norm_eq _ _ _ _))
    have hpair := binary_carry_isolation_pairing (m₀ := m₀) (r := r) (ρ := ρ) (Λ := lam_k)
      hm₀ hr hBρ hρlam (fun i => (rvec i).val * (K_k d i * d)) β
    have hF_eq : ∀ y, F y = ∏ ε : Fin m₀ → Bool,
        conjPow (boolWeight ε)
          (ee (β * (s ((y + subsetShift (fun i => (rvec i).val * (K_k d i * d)) ε) % 2 ^ lam_k) : ℝ))) := by
      intro y; simp only [F, shiftProd, mul_assoc]
    simp_rw [← hF_eq] at hpair
    exact hper.trans (add_le_add (mul_le_mul_of_nonneg_left hpair hMpos.le) le_rfl)
  -- Average over rvec for each d ∈ G_k using avg_pow_pairingK
  have havg_d : ∀ d ∈ G_k,
      ((R : ℝ) ^ m₀)⁻¹ * ∑ rvec : Fin m₀ → Fin R,
        ‖∑ m ∈ Finset.range (apLen L d (a d)),
          shiftProd (fun i => (rvec i).val * K_k d i * d) lam_k β (m * d + a d % d)‖ ≤
      (M : ℝ) * Real.exp (-((2 : ℝ) ^ (-((m₀ * B + 2 * r : ℕ) : ℤ))) * (distInt β) ^ 2 * ((ρ / B : ℕ) : ℝ)) +
      (2 : ℝ) ^ lam_k := by
    intro d hd
    have hdodd : Odd d := (Finset.mem_filter.mp (hG_k hd)).2
    have hc_odd : ∀ i : Fin m₀, Odd (K_k d i * d) := fun i => (hK_odd d hd i).mul hdodd
    have havg := avg_pow_pairingK (m₀ := m₀) (r := r) (ρ := ρ)
      (fun i => K_k d i * d) hc_odd α
    have hcoeff : (2 : ℝ) ^ (-((m₀ * B : ℕ) : ℤ)) * α =
        (2 : ℝ) ^ (-((m₀ * B + 2 * r : ℕ) : ℤ)) * (distInt β) ^ 2 := by
      simp only [α, ← mul_assoc]
      congr 1
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; push_cast; ring
    have hexp : (1 - (2 : ℝ) ^ (-((m₀ * B : ℕ) : ℤ)) * α) ^ (ρ / B) ≤
        Real.exp (-((2 : ℝ) ^ (-((m₀ * B + 2 * r : ℕ) : ℤ))) * (distInt β) ^ 2 * ((ρ / B : ℕ) : ℝ)) := by
      rw [hcoeff]
      have h1m : 0 ≤ 1 - (2 : ℝ) ^ (-((m₀ * B + 2 * r : ℕ) : ℤ)) * (distInt β) ^ 2 := by
        have h2le : (2 : ℝ) ^ (-((m₀ * B + 2 * r : ℕ) : ℤ)) ≤ 1 := by
          rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        have hdb := distInt_le_half β
        have hdb0 := distInt_nonneg β
        nlinarith
      have h1e : 1 - (2 : ℝ) ^ (-((m₀ * B + 2 * r : ℕ) : ℤ)) * (distInt β) ^ 2 ≤
          Real.exp (-((2 : ℝ) ^ (-((m₀ * B + 2 * r : ℕ) : ℤ)) * (distInt β) ^ 2)) := by
        linarith [Real.add_one_le_exp (-((2 : ℝ) ^ (-((m₀ * B + 2 * r : ℕ) : ℤ)) * (distInt β) ^ 2))]
      calc (1 - (2 : ℝ) ^ (-((m₀ * B + 2 * r : ℕ) : ℤ)) * (distInt β) ^ 2) ^ (ρ / B)
          ≤ (Real.exp (-((2 : ℝ) ^ (-((m₀ * B + 2 * r : ℕ) : ℤ)) * (distInt β) ^ 2))) ^ (ρ / B) :=
            pow_le_pow_left₀ h1m h1e _
        _ = Real.exp (((ρ / B : ℕ) : ℝ) * (-((2 : ℝ) ^ (-((m₀ * B + 2 * r : ℕ) : ℤ)) * (distInt β) ^ 2))) :=
            (Real.exp_natCast_mul _ _).symm
        _ = Real.exp (-((2 : ℝ) ^ (-((m₀ * B + 2 * r : ℕ) : ℤ))) * (distInt β) ^ 2 * ((ρ / B : ℕ) : ℝ)) := by
            ring_nf
    have hsum_r :
        ((R : ℝ) ^ m₀)⁻¹ * ∑ rvec : Fin m₀ → Fin R,
          ‖∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd (fun i => (rvec i).val * K_k d i * d) lam_k β (m * d + a d % d)‖ ≤
        (M : ℝ) * (1 - (2 : ℝ) ^ (-((m₀ * B : ℕ) : ℤ)) * α) ^ (ρ / B) + (2 : ℝ) ^ lam_k := by
      calc ((R : ℝ) ^ m₀)⁻¹ * ∑ rvec : Fin m₀ → Fin R,
              ‖∑ m ∈ Finset.range (apLen L d (a d)),
                shiftProd (fun i => (rvec i).val * K_k d i * d) lam_k β (m * d + a d % d)‖
          ≤ ((R : ℝ) ^ m₀)⁻¹ * ∑ rvec : Fin m₀ → Fin R,
              ((M : ℝ) * (1 - α) ^ (pairingK m₀ r ρ (fun i => (rvec i).val * (K_k d i * d))) +
               (2 : ℝ) ^ lam_k) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun rvec _ => hα_bd d hd rvec) (by positivity)
        _ = (M : ℝ) * ((((2 : ℝ) ^ ρ) ^ m₀)⁻¹ * ∑ rvec : Fin m₀ → Fin (2 ^ ρ),
              (1 - α) ^ (pairingK m₀ r ρ (fun i => (rvec i).val * (K_k d i * d)))) +
            (2 : ℝ) ^ lam_k := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp only [R, Nat.cast_pow, Nat.cast_ofNat, Fintype.card_fin]
            have hne : ((2 : ℝ) ^ ρ) ^ m₀ ≠ 0 := by positivity
            field_simp [hne]
        _ = (M : ℝ) * (1 - (2 : ℝ) ^ (-((m₀ * B : ℕ) : ℤ)) * α) ^ (ρ / B) + (2 : ℝ) ^ lam_k := by
            rw [havg]
    exact hsum_r.trans (add_le_add (mul_le_mul_of_nonneg_left hexp hMpos.le) le_rfl)
  -- Sum over d ∈ G_k
  unfold T_level
  rw [← hDM]
  set E_exp := Real.exp (-((2 : ℝ) ^ (-((m₀ * B + 2 * r : ℕ) : ℤ))) * (distInt β) ^ 2 * ((ρ / B : ℕ) : ℝ))
  have hsum_d :
      ((D : ℝ) * (M : ℝ) * (R : ℝ) ^ m₀)⁻¹ *
        ∑ d ∈ G_k, ∑ rvec : Fin m₀ → Fin R,
          ‖∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd (fun i => (rvec i).val * K_k d i * d) lam_k β (m * d + a d % d)‖ ≤
      ((D : ℝ) * (M : ℝ))⁻¹ * ∑ d ∈ G_k, ((M : ℝ) * E_exp + (2 : ℝ) ^ lam_k) := by
    have hrw : ((D : ℝ) * (M : ℝ) * (R : ℝ) ^ m₀)⁻¹ *
        (∑ d ∈ G_k, ∑ rvec : Fin m₀ → Fin R,
          ‖∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd (fun i => (rvec i).val * K_k d i * d) lam_k β (m * d + a d % d)‖) =
        ((D : ℝ) * (M : ℝ))⁻¹ * ∑ d ∈ G_k, (((R : ℝ) ^ m₀)⁻¹ *
          ∑ rvec : Fin m₀ → Fin R,
            ‖∑ m ∈ Finset.range (apLen L d (a d)),
              shiftProd (fun i => (rvec i).val * K_k d i * d) lam_k β (m * d + a d % d)‖) := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_inv]
    rw [hrw]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => havg_d d hd) (by positivity)
  calc ((D : ℝ) * (M : ℝ) * (R : ℝ) ^ m₀)⁻¹ *
        ∑ d ∈ G_k, ∑ rvec : Fin m₀ → Fin R,
          ‖∑ m ∈ Finset.range (apLen L d (a d)),
            shiftProd (fun i => (rvec i).val * K_k d i * d) lam_k β (m * d + a d % d)‖
      ≤ ((D : ℝ) * (M : ℝ))⁻¹ * ∑ _d ∈ G_k, ((M : ℝ) * E_exp + (2 : ℝ) ^ lam_k) := hsum_d
    _ = ((D : ℝ) * (M : ℝ))⁻¹ * ((G_k.card : ℝ) * ((M : ℝ) * E_exp + (2 : ℝ) ^ lam_k)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((D : ℝ) * (M : ℝ))⁻¹ * ((D : ℝ) * ((M : ℝ) * E_exp + (2 : ℝ) ^ lam_k)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hG_card (by positivity)
    _ = E_exp + (2 : ℝ) ^ lam_k / (M : ℝ) := by
        field_simp [hDpos.ne', hMpos.ne']

/-! ## Axiom audit -/

#print axioms step0_vdc_trunc
#print axioms step_succ_vdc_trunc
#print axioms terminal_Tk_bound

end DigitSums.D2Gem3aLargeIter
