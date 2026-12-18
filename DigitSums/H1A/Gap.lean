import Mathlib
import DigitSums.H1A.Spec
import DigitSums.H1A.InternalSpecs
import DigitSums.H1A.GapInputs

/-!
# Harmonic Gap Estimate (`D40dGap`)

This module proves the elementary Appendix C transforms unconditionally and
assembles `DigitSums.H1A.InternalSpecs.prop_gap` from `InputsD40dGap.AllInputs` (zero `sorry`,
zero `axiom`):

1. **Section 1**: `weightDn` pointwise bounds, `gap_trivial_bound`, `gapY`
   positivity and upper bounds, and `small_n_gap_absorption` for `1 ≤ n < n₀`.
2. **Section 2**: Exact bit-factorization of `walshChar` and `label` across the
   unused middle word `[k, u)` (`walshChar_bit_factorization`,
   `lowMask_walshChar_depends_on_mod`, `highMask_walshChar_depends_on_div`,
   `label_eq_of_ends`).
3. **Section 3**: Unconditional pigeonhole Dirichlet approximation
   (`dirichlet_approx_nat`, `dirichlet_approx_coprime`).
4. **Section 4**: Unconditional binary Walsh-exponential product identity
   (`walsh_exp_bit_product`, `walsh_exp_norm_eq_prod`).
5. **Section 5**: `prop_gap_of_inputs : InputsD40dGap.AllInputs → DigitSums.H1A.InternalSpecs.prop_gap`.
-/

namespace D40dGap

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs   
open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: `weightDn`, `walshChar`, `eC`, and `gapY` Elementary Bounds -/

/-- `log 2 ≤ 1`, proved from `log x ≤ x - 1`. -/
lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-- For `1 ≤ n` and `m < 2^n`, `Λ(m) ≤ n`. -/
lemma vonMangoldt_le_nat_of_lt_two_pow {n m : ℕ} (hm : m < 2 ^ n) :
    ArithmeticFunction.vonMangoldt m ≤ (n : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have h1 : ArithmeticFunction.vonMangoldt m ≤ Real.log (m : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast le_of_lt hm
    have h3 : Real.log (m : ℝ) ≤ Real.log ((2 : ℝ) ^ n) :=
      Real.log_le_log hm_pos h2
    have h4 : Real.log ((2 : ℝ) ^ n) = (n : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    have h5 : (n : ℝ) * Real.log 2 ≤ (n : ℝ) * 1 := by
      exact mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg n)
    linarith

/-- For `m < 2^n`, `|weightDn m| ≤ n + 2`. -/
lemma abs_weightDn_le {n m : ℕ} (hm : m < 2 ^ n) :
    |weightDn m| ≤ (n : ℝ) + 2 := by
  unfold weightDn
  have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt m :=
    ArithmeticFunction.vonMangoldt_nonneg
  have hΛn : ArithmeticFunction.vonMangoldt m ≤ (n : ℝ) :=
    vonMangoldt_le_nat_of_lt_two_pow hm
  split_ifs
  · rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  · rw [sub_zero, abs_of_nonneg hΛ0]
    linarith

/-- Every binary Walsh character has complex norm `1`. -/
lemma walshChar_norm {n : ℕ} (S x : Word n) : ‖walshChar S x‖ = 1 := by
  unfold walshChar
  split_ifs <;> simp

/-- Every additive exponential `eC x = exp(2π i x)` has complex norm `1`. -/
lemma eC_norm (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

/-- Trivial triangle-inequality upper bound on the normalized `prop_gap` sum. -/
theorem gap_trivial_bound (n l L U : ℕ) (j : ℤ) (H : ℝ)
    (sc : Label → ℂ) (mask : Label → Word n)
    (hsc : ∀ z ∈ cells n l, ‖sc z‖ ≤ 1) :
    ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
        ((weightDn m : ℝ) : ℂ) *
          (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
          eC (((j : ℝ) * (m : ℝ)) / H)) / (2 : ℂ) ^ n‖ ≤
      (n : ℝ) + 2 := by
  rw [norm_div, norm_pow, Complex.norm_ofNat]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ h2pos]
  calc
    ‖∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
        ((weightDn m : ℝ) : ℂ) *
          (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
          eC (((j : ℝ) * (m : ℝ)) / H)‖
      ≤ ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
          ‖((weightDn m : ℝ) : ℂ) *
            (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
            eC (((j : ℝ) * (m : ℝ)) / H)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U), ((n : ℝ) + 2) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm_range : m ∈ range (2 ^ n) := (Finset.mem_filter.mp hm).1
        have hm_lt : m < 2 ^ n := Finset.mem_range.mp hm_range
        have hmem_cell : label n l m ∈ cells n l :=
          Finset.mem_image_of_mem (label n l) hm_range
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            walshChar_norm, eC_norm, mul_one, mul_one]
        have h1 : |weightDn m| ≤ (n : ℝ) + 2 := abs_weightDn_le hm_lt
        have h2 : ‖sc (label n l m)‖ ≤ 1 := hsc _ hmem_cell
        have h3 : 0 ≤ |weightDn m| := abs_nonneg _
        calc
          |weightDn m| * ‖sc (label n l m)‖ ≤ |weightDn m| * 1 :=
            mul_le_mul_of_nonneg_left h2 h3
          _ = |weightDn m| := mul_one _
          _ ≤ (n : ℝ) + 2 := h1
    _ = (((range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U)).card : ℝ) * ((n : ℝ) + 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ n) * ((n : ℝ) + 2) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hcard : ((range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U)).card ≤ 2 ^ n := by
          calc
            ((range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U)).card
              ≤ (range (2 ^ n)).card := Finset.card_filter_le _ _
            _ = 2 ^ n := Finset.card_range _
        exact_mod_cast hcard
    _ = ((n : ℝ) + 2) * (2 : ℝ) ^ n := mul_comm _ _

/-- For `1 ≤ n`, `gapY n > 0`. -/
lemma gapY_pos {n : ℕ} (hn : 1 ≤ n) : 0 < gapY n := by
  unfold gapY
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n : (1 : ℝ) < 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_pos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos h2n
  exact div_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hlog_pos _)

/-- For `1 ≤ n ≤ n₀`, `gapY n ≤ n₀ / (log 2)^(3/4)`. -/
lemma gapY_le_of_le {n n₀ : ℕ} (hn : 1 ≤ n) (hle : n ≤ n₀) :
    gapY n ≤ (n₀ : ℝ) / (Real.log 2) ^ (3 / 4 : ℝ) := by
  unfold gapY
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (2 * (n : ℝ)) := by
    apply Real.log_le_log (by norm_num)
    linarith
  have hden_le : (Real.log 2) ^ (3 / 4 : ℝ) ≤ (Real.log (2 * (n : ℝ))) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (le_of_lt hlog2_pos) hlog_ge (by norm_num)
  have hnum_le : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n₀ : ℝ) := by
    calc
      (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
      _ ≤ (n₀ : ℝ) := by exact_mod_cast hle
  have hden1_pos : 0 < (Real.log 2) ^ (3 / 4 : ℝ) :=
    Real.rpow_pos_of_pos hlog2_pos _
  have hden2_pos : 0 < (Real.log (2 * (n : ℝ))) ^ (3 / 4 : ℝ) :=
    lt_of_lt_of_le hden1_pos hden_le
  rw [div_le_div_iff₀ hden2_pos hden1_pos]
  calc
    (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log 2) ^ (3 / 4 : ℝ)
      ≤ (n₀ : ℝ) * (Real.log 2) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hnum_le (le_of_lt hden1_pos)
    _ ≤ (n₀ : ℝ) * (Real.log (2 * (n : ℝ))) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg n₀)

/-- Small-`n` absorption for `prop_gap`: any finite initial segment `1 ≤ n ≤ n₀`
is absorbed by enlarging the leading constant `C`. -/
theorem small_n_gap_absorption {n n₀ : ℕ} {c C : ℝ}
    (hn : 1 ≤ n) (hle : n ≤ n₀) (hc : 0 < c)
    (hC : ((n₀ : ℝ) + 2) * Real.exp (c * ((n₀ : ℝ) / (Real.log 2) ^ (3 / 4 : ℝ))) ≤ C) :
    (n : ℝ) + 2 ≤ C * Real.exp (-c * gapY n) := by
  have hY : gapY n ≤ (n₀ : ℝ) / (Real.log 2) ^ (3 / 4 : ℝ) := gapY_le_of_le hn hle
  have hexp_ge :
      Real.exp (-(c * ((n₀ : ℝ) / (Real.log 2) ^ (3 / 4 : ℝ)))) ≤
        Real.exp (-c * gapY n) := by
    apply Real.exp_le_exp.mpr
    have : c * gapY n ≤ c * ((n₀ : ℝ) / (Real.log 2) ^ (3 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hY (le_of_lt hc)
    linarith
  have hn_le : (n : ℝ) + 2 ≤ (n₀ : ℝ) + 2 := by
    have : (n : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hle
    linarith
  have hC_pos : 0 ≤ C := by
    have h1 : (0 : ℝ) ≤ ((n₀ : ℝ) + 2) * Real.exp (c * ((n₀ : ℝ) / (Real.log 2) ^ (3 / 4 : ℝ))) :=
      by positivity
    linarith
  calc
    (n : ℝ) + 2
      ≤ (n₀ : ℝ) + 2 := hn_le
    _ = ((n₀ : ℝ) + 2) *
          (Real.exp (c * ((n₀ : ℝ) / (Real.log 2) ^ (3 / 4 : ℝ))) *
            Real.exp (-(c * ((n₀ : ℝ) / (Real.log 2) ^ (3 / 4 : ℝ))))) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = (((n₀ : ℝ) + 2) * Real.exp (c * ((n₀ : ℝ) / (Real.log 2) ^ (3 / 4 : ℝ)))) *
          Real.exp (-(c * ((n₀ : ℝ) / (Real.log 2) ^ (3 / 4 : ℝ)))) := by
        ring
    _ ≤ C * Real.exp (-(c * ((n₀ : ℝ) / (Real.log 2) ^ (3 / 4 : ℝ)))) :=
        mul_le_mul_of_nonneg_right hC (le_of_lt (Real.exp_pos _))
    _ ≤ C * Real.exp (-c * gapY n) :=
        mul_le_mul_of_nonneg_left hexp_ge hC_pos

/-! ## Section 2: Bit-Factorization Across the Middle Gap `[k, u)` -/

/-- Restrict a binary word mask `S : Word n` to bit positions `< k`. -/
def lowMask {n : ℕ} (k : ℕ) (S : Word n) : Word n :=
  fun i => if i.val < k then S i else 0

/-- Restrict a binary word mask `S : Word n` to bit positions `≥ u`. -/
def highMask {n : ℕ} (u : ℕ) (S : Word n) : Word n :=
  fun i => if u ≤ i.val then S i else 0

/-- `dotF2` is additive in the mask argument. -/
lemma dotF2_add_left {n : ℕ} (S₁ S₂ x : Word n) :
    dotF2 (S₁ + S₂) x = dotF2 S₁ x + dotF2 S₂ x := by
  unfold dotF2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [add_mul]

/-- Multiplicativity of `walshChar` in the mask argument. -/
lemma walshChar_add_left {n : ℕ} (S₁ S₂ x : Word n) :
    walshChar (S₁ + S₂) x = walshChar S₁ x * walshChar S₂ x := by
  unfold walshChar
  rw [dotF2_add_left]
  generalize dotF2 S₁ x = a
  generalize dotF2 S₂ x = b
  have h01 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
  · rw [h01 a ha, h01 b hb]; simp [show (1 : ZMod 2) + 1 = 0 by decide]

/-- Any mask vanishing on `[k, u)` splits as `lowMask k S + highMask u S`,
so its Walsh character factors into a low-`k`-bit sign and a high-`(n-u)`-bit sign. -/
theorem walshChar_bit_factorization {n k u : ℕ} (hku : k ≤ u)
    (S : Word n) (hmid : ∀ i : Fin n, k ≤ i.val → i.val < u → S i = 0)
    (x : Word n) :
    walshChar S x = walshChar (lowMask k S) x * walshChar (highMask u S) x := by
  have hS : S = lowMask k S + highMask u S := by
    funext i
    simp only [Pi.add_apply, lowMask, highMask]
    by_cases h1 : i.val < k
    · have h2 : ¬ u ≤ i.val := by omega
      simp [h1, h2]
    · by_cases h2 : u ≤ i.val
      · simp [h1, h2]
      · have hzero : S i = 0 := hmid i (by omega) (by omega)
        simp [h1, h2, hzero]
  conv_lhs => rw [hS]
  exact walshChar_add_left (lowMask k S) (highMask u S) x

/-- `walshChar (lowMask k S) (bits n m)` depends only on `m % 2^k`. -/
lemma lowMask_walshChar_depends_on_mod {n k m₁ m₂ : ℕ} (S : Word n)
    (hmod : m₁ % 2 ^ k = m₂ % 2 ^ k) :
    walshChar (lowMask k S) (bits n m₁) = walshChar (lowMask k S) (bits n m₂) := by
  unfold walshChar
  congr 2
  unfold dotF2 lowMask bits
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < k
  · simp only [hi, ↓reduceIte]
    have ht1 : (m₁ % 2 ^ k).testBit i.val = m₁.testBit i.val := by
      rw [Nat.testBit_mod_two_pow]
      simp [hi]
    have ht2 : (m₂ % 2 ^ k).testBit i.val = m₂.testBit i.val := by
      rw [Nat.testBit_mod_two_pow]
      simp [hi]
    have ht : m₁.testBit i.val = m₂.testBit i.val := by
      rw [← ht1, ← ht2, hmod]
    rw [ht]
  · simp [hi]

/-- `walshChar (highMask u S) (bits n m)` depends only on `m / 2^u`. -/
lemma highMask_walshChar_depends_on_div {n u m₁ m₂ : ℕ} (S : Word n)
    (hdiv : m₁ / 2 ^ u = m₂ / 2 ^ u) :
    walshChar (highMask u S) (bits n m₁) = walshChar (highMask u S) (bits n m₂) := by
  unfold walshChar
  congr 2
  unfold dotF2 highMask bits
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : u ≤ i.val
  · simp only [hi, ↓reduceIte]
    have hsub : i.val - u + u = i.val := by omega
    have ht1 : (m₁ / 2 ^ u).testBit (i.val - u) = m₁.testBit i.val := by
      rw [Nat.testBit_div_two_pow, hsub]
    have ht2 : (m₂ / 2 ^ u).testBit (i.val - u) = m₂.testBit i.val := by
      rw [Nat.testBit_div_two_pow, hsub]
    have ht : m₁.testBit i.val = m₂.testBit i.val := by
      rw [← ht1, ← ht2, hdiv]
    rw [ht]
  · simp [hi]

/-- When `l ≤ k` and `u ≤ n - l`, the exterior label `label n l m` is determined
by `(m % 2^k, m / 2^u)`. -/
lemma label_eq_of_ends {n l k u m₁ m₂ : ℕ}
    (hlk : l ≤ k) (hunl : u ≤ n - l)
    (hmod : m₁ % 2 ^ k = m₂ % 2 ^ k)
    (hdiv : m₁ / 2 ^ u = m₂ / 2 ^ u) :
    label n l m₁ = label n l m₂ := by
  unfold label
  ext
  · have hdvd : 2 ^ l ∣ 2 ^ k := Nat.pow_dvd_pow 2 hlk
    rw [← Nat.mod_mod_of_dvd m₁ hdvd, ← Nat.mod_mod_of_dvd m₂ hdvd, hmod]
  · have hpow : 2 ^ (n - l) = 2 ^ u * 2 ^ (n - l - u) := by
      rw [← pow_add, Nat.add_sub_of_le hunl]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]

/-! ## Section 3: Unconditional Pigeonhole Dirichlet Approximation -/

/-- Pigeonhole Dirichlet approximation: for any real `α` and `Q ≥ 1`, there exist
`a : ℤ` and `1 ≤ q ≤ Q` with `|α - a / q| ≤ 1 / (q * Q)`. -/
theorem dirichlet_approx_nat (α : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  let f : ℕ → ℕ := fun r => Nat.floor (Int.fract ((r : ℝ) * α) * (Q : ℝ))
  have hmaps : Set.MapsTo f (range (Q + 1) : Set ℕ) (range Q : Set ℕ) := by
    intro r _
    simp only [Finset.mem_coe, Finset.mem_range, f]
    have hlt : Int.fract ((r : ℝ) * α) * (Q : ℝ) < (Q : ℝ) := by
      have h1 : Int.fract ((r : ℝ) * α) < 1 := Int.fract_lt_one _
      nlinarith
    exact (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (le_of_lt hQ_pos))).mpr hlt
  have hcard : (range Q).card < (range (Q + 1)).card := by
    simp
  obtain ⟨r₁, hr₁, r₂, hr₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hordered : ∃ s₁ s₂ : ℕ, s₁ < s₂ ∧ s₂ ≤ Q ∧ f s₁ = f s₂ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨r₁, r₂, hlt, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂), heq⟩
    · exact ⟨r₂, r₁, hgt, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁), heq.symm⟩
  obtain ⟨s₁, s₂, hs_lt, hs₂_le, hfs⟩ := hordered
  refine ⟨⌊(s₂ : ℝ) * α⌋ - ⌊(s₁ : ℝ) * α⌋, s₂ - s₁, by omega, by omega, ?_⟩
  have hq_pos : (0 : ℝ) < ((s₂ - s₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_cast : ((s₂ - s₁ : ℕ) : ℝ) = (s₂ : ℝ) - (s₁ : ℝ) := Nat.cast_sub (le_of_lt hs_lt)
  have h1_lo : (f s₁ : ℝ) ≤ Int.fract ((s₁ : ℝ) * α) * (Q : ℝ) :=
    Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (le_of_lt hQ_pos))
  have h1_hi : Int.fract ((s₁ : ℝ) * α) * (Q : ℝ) < (f s₁ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h2_lo : (f s₁ : ℝ) ≤ Int.fract ((s₂ : ℝ) * α) * (Q : ℝ) := by
    rw [hfs]
    exact Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (le_of_lt hQ_pos))
  have h2_hi : Int.fract ((s₂ : ℝ) * α) * (Q : ℝ) < (f s₁ : ℝ) + 1 := by
    rw [hfs]
    exact Nat.lt_floor_add_one _
  have hdiff_Q :
      |(Int.fract ((s₂ : ℝ) * α) - Int.fract ((s₁ : ℝ) * α)) * (Q : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hdiff_abs :
      |Int.fract ((s₂ : ℝ) * α) - Int.fract ((s₁ : ℝ) * α)| ≤ 1 / (Q : ℝ) := by
    rw [le_div_iff₀ hQ_pos]
    simpa [abs_mul, abs_of_pos hQ_pos] using hdiff_Q
  have hident :
      α - ((⌊(s₂ : ℝ) * α⌋ - ⌊(s₁ : ℝ) * α⌋ : ℤ) : ℝ) / ((s₂ - s₁ : ℕ) : ℝ) =
        (Int.fract ((s₂ : ℝ) * α) - Int.fract ((s₁ : ℝ) * α)) / ((s₂ - s₁ : ℕ) : ℝ) := by
    have hq_ne : ((s₂ - s₁ : ℕ) : ℝ) ≠ 0 := ne_of_gt hq_pos
    rw [eq_div_iff hq_ne]
    rw [sub_mul, div_mul_cancel₀ _ hq_ne, hsub_cast]
    push_cast
    simp only [Int.fract]
    ring
  rw [hident, abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos]
  calc
    |Int.fract ((s₂ : ℝ) * α) - Int.fract ((s₁ : ℝ) * α)|
      ≤ 1 / (Q : ℝ) := hdiff_abs
    _ = (1 / (((s₂ - s₁ : ℕ) : ℝ) * (Q : ℝ))) * ((s₂ - s₁ : ℕ) : ℝ) := by
        field_simp [ne_of_gt hq_pos, ne_of_gt hQ_pos]

/-- Reduced (coprime) Dirichlet approximation obtained by dividing `(a, q)` by
`gcd(|a|, q)`. -/
theorem dirichlet_approx_coprime (α : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime a.natAbs q ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
  obtain ⟨a, q, hq1, hqQ, happrox⟩ := dirichlet_approx_nat α Q hQ
  set g := Nat.gcd a.natAbs q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a.natAbs (by omega)
  have hg_dvd_a : (g : ℤ) ∣ a := by
    have h1 : g ∣ a.natAbs := Nat.gcd_dvd_left a.natAbs q
    exact Int.ofNat_dvd_left.mpr h1
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right a.natAbs q
  set a' : ℤ := a / (g : ℤ)
  set q' : ℕ := q / g
  have ha_eq : a = (g : ℤ) * a' := (Int.mul_ediv_cancel' hg_dvd_a).symm
  have hq_eq : q = g * q' := (Nat.mul_div_cancel' hg_dvd_q).symm
  have hq'_pos : 1 ≤ q' := by
    by_contra h0
    have hq'0 : q' = 0 := by push_neg at h0; exact Nat.lt_one_iff.mp h0
    rw [hq'0, mul_zero] at hq_eq
    omega
  have hq'_le_q : q' ≤ q := Nat.div_le_self q g
  have hcop : Nat.Coprime a'.natAbs q' := by
    have ha'_nat : a'.natAbs = a.natAbs / g := by
      have := congrArg Int.natAbs ha_eq
      rw [Int.natAbs_mul, Int.natAbs_natCast] at this
      exact Nat.eq_div_of_mul_eq_right (ne_of_gt hg_pos) this.symm
    rw [ha'_nat]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hfrac : (a : ℝ) / (q : ℝ) = (a' : ℝ) / (q' : ℝ) := by
    rw [ha_eq, hq_eq]
    push_cast
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg_pos)
    field_simp [hg_ne]
  refine ⟨a', q', hq'_pos, le_trans hq'_le_q hqQ, hcop, ?_⟩
  rw [← hfrac]
  have hq'_posR : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    |α - (a : ℝ) / (q : ℝ)|
      ≤ 1 / ((q : ℝ) * (Q : ℝ)) := happrox
    _ ≤ 1 / ((q' : ℝ) * (Q : ℝ)) := by
        apply one_div_le_one_div_of_le (mul_pos hq'_posR hQ_posR)
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hQ_posR)
        exact_mod_cast hq'_le_q

/-! ## Section 4: Binary Walsh-Exponential Product Identity -/

/-- `eC (x + y) = eC x * eC y`. -/
lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `eC 0 = 1`. -/
lemma eC_zero : eC 0 = 1 := by
  unfold eC
  simp

/-- For `x < 2^r`, testing bit `i` of `x + 2^r` gives `true` if `i = r` and
`x.testBit i` otherwise. -/
lemma testBit_add_two_pow_of_lt {r x i : ℕ} (hx : x < 2 ^ r) :
    (x + 2 ^ r).testBit i = if i = r then true else x.testBit i := by
  by_cases hir : i = r
  · subst hir
    simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    rw [show x + 2 ^ i = x + 1 * 2 ^ i by ring,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hx]
    rfl
  · rw [if_neg hir]
    rcases lt_or_gt_of_ne hir with hlt | hgt
    · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
      have hpow : 2 ^ r = 2 ^ (r - i) * 2 ^ i := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]
      obtain ⟨c, hc⟩ := dvd_pow_self 2 (show r - i ≠ 0 by omega)
      rw [hc, Nat.add_mul_mod_self_left]
    · have hsum_lt : x + 2 ^ r < 2 ^ i := by
        have h1 : x + 2 ^ r < 2 ^ (r + 1) := by rw [pow_succ]; omega
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hx_lt_i : x < 2 ^ i :=
        lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow hsum_lt, Nat.testBit_lt_two_pow hx_lt_i]

/-- Exact bit-factorization of a Walsh-weighted exponential sum on `[0, 2^r)`. -/
theorem walsh_exp_bit_product (r : ℕ) (S : Finset ℕ) (α : ℝ) :
    ∑ x ∈ range (2 ^ r),
        ((-1 : ℂ) ^ (S.filter (fun i => x.testBit i)).card) * eC ((x : ℝ) * α) =
      ∏ i ∈ range r,
        (1 + (if i ∈ S then (-1 : ℂ) else 1) * eC ((2 : ℝ) ^ i * α)) := by
  induction r with
  | zero =>
    simp [eC_zero]
  | succ r ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add, Finset.prod_range_succ]
    have hshift :
        ∑ x ∈ range (2 ^ r),
            ((-1 : ℂ) ^ (S.filter (fun i => (2 ^ r + x).testBit i)).card) *
              eC (((2 ^ r + x : ℕ) : ℝ) * α) =
          ((if r ∈ S then (-1 : ℂ) else 1) * eC ((2 : ℝ) ^ r * α)) *
            ∑ x ∈ range (2 ^ r),
              ((-1 : ℂ) ^ (S.filter (fun i => x.testBit i)).card) * eC ((x : ℝ) * α) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      have hx_lt : x < 2 ^ r := Finset.mem_range.mp hx
      have hcomm : 2 ^ r + x = x + 2 ^ r := add_comm _ _
      have heC : eC (((2 ^ r + x : ℕ) : ℝ) * α) =
          eC ((2 : ℝ) ^ r * α) * eC ((x : ℝ) * α) := by
        have harg : ((2 ^ r + x : ℕ) : ℝ) * α = (2 : ℝ) ^ r * α + (x : ℝ) * α := by
          push_cast
          ring
        rw [harg, eC_add]
      have hfilt :
          S.filter (fun i => (2 ^ r + x).testBit i) =
            if r ∈ S then insert r (S.filter (fun i => x.testBit i))
            else S.filter (fun i => x.testBit i) := by
        ext i
        first
          | rw [hcomm, testBit_add_two_pow_of_lt hx_lt]
          | (simp only [Finset.mem_filter]; rw [testBit_add_two_pow_of_lt hx_lt])
          | (simp only [Finset.mem_filter]; rw [hcomm, testBit_add_two_pow_of_lt hx_lt])
        by_cases hrS : r ∈ S
        · simp only [hrS, ↓reduceIte, Finset.mem_filter, Finset.mem_insert]
          by_cases hir : i = r
          · subst hir; simp [hrS]
          · simp [hir]
        · simp only [hrS, ↓reduceIte, Finset.mem_filter]
          by_cases hir : i = r
          · subst hir; simp [hrS]
          · simp [hir]
      have hr_not_mem : r ∉ S.filter (fun i => x.testBit i) := by
        simp [Nat.testBit_lt_two_pow hx_lt]
      rw [hfilt, heC]
      by_cases hrS : r ∈ S
      · simp only [hrS, ↓reduceIte, Finset.card_insert_eq_ite, hr_not_mem, pow_succ]
        ring
      · simp only [hrS, ↓reduceIte]
        ring
    rw [hshift, ← ih]
    ring

/-- Normalized modulus of a Walsh-weighted exponential sum on `[0, 2^r)` equals
the product of single-bit factor moduli. -/
theorem walsh_exp_norm_eq_prod (r : ℕ) (S : Finset ℕ) (α : ℝ) :
    ‖(∑ x ∈ range (2 ^ r),
        ((-1 : ℂ) ^ (S.filter (fun i => x.testBit i)).card) * eC ((x : ℝ) * α)) /
        (2 : ℂ) ^ r‖ =
      ∏ i ∈ range r,
        ‖(1 + (if i ∈ S then (-1 : ℂ) else 1) * eC ((2 : ℝ) ^ i * α)) / 2‖ := by
  rw [walsh_exp_bit_product, norm_div, norm_prod, norm_pow, Complex.norm_ofNat]
  have h2pow : (2 : ℝ) ^ r = ∏ _i ∈ range r, (2 : ℝ) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [h2pow, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [norm_div, Complex.norm_ofNat]

/-! ## Section 5: `prop_gap` from `InputsD40dGap.AllInputs` -/

/-- `DigitSums.H1A.InternalSpecs.prop_gap` derived from `InputsD40dGap.AllInputs`, combining the
large-`n` (`n ≥ 100`) smoothed explicit formula + zero-density assembly with
the unconditional small-`n` (`1 ≤ n < 100`) absorption bound. -/
theorem prop_gap_of_inputs (hIn : InputsD40dGap.AllInputs) :
    DigitSums.H1A.InternalSpecs.prop_gap := by
  obtain ⟨N_zero, δ_zf, hHux, hMont, hZfr, hAsm⟩ := hIn
  obtain ⟨c₀, C₀, hc₀, hC₀, hLarge⟩ := hAsm hHux hMont hZfr
  let C_small : ℝ :=
    ((100 : ℝ) + 2) * Real.exp (c₀ * ((100 : ℝ) / (Real.log 2) ^ (3 / 4 : ℝ)))
  let C : ℝ := max C₀ C_small
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨(1 / 200 : ℝ), c₀, C, by norm_num, hc₀, hC_pos, ?_⟩
  intro n hn
  by_cases h100 : 100 ≤ n
  · intro k u H l hl h2l sc mask hsc hmask L U j hL hLU hU
    have hmain := hLarge n h100 l hl h2l sc mask hsc hmask L U j hL hLU hU
    calc
      ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
          ((weightDn m : ℝ) : ℂ) *
            (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
            eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ (17 * n / 25))) / (2 : ℂ) ^ n‖
        ≤ C₀ * Real.exp (-c₀ * gapY n) := hmain
      _ ≤ C * Real.exp (-c₀ * gapY n) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt (Real.exp_pos _))
  · intro k u H l _hl _h2l sc mask hsc _hmask L U j _hL _hLU _hU
    have hle100 : n ≤ 100 := by omega
    calc
      ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
          ((weightDn m : ℝ) : ℂ) *
            (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
            eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ (17 * n / 25))) / (2 : ℂ) ^ n‖
        ≤ (n : ℝ) + 2 :=
          gap_trivial_bound n l L U j ((2 : ℝ) ^ (17 * n / 25)) sc mask hsc
      _ ≤ C * Real.exp (-c₀ * gapY n) :=
          small_n_gap_absorption hn hle100 hc₀ (le_max_right _ _)

end

end D40dGap
