import Mathlib

/-!
# D12 (`block_functions.tex`) — Elementary Gowers & Difference-Jump Formalization (L019)

Formalizes the open elementary, algebraic, and combinatorial theorems explicitly listed as
unformalized in the Formal-verification paragraph of `block_functions.tex`:

1. **Lemma `lem:c5-carry`** (`carry_isolation_pairing`):
   Carry-isolation pairing for every base `g ≥ 2`, order `k ≥ 1`, `q ≥ 1` with `g^q ≥ k + 1`,
   block width `B = 2q + 2`, `M₁ ≥ B`, and real phase `α`.
2. **Theorem `thm:c5-gowers`** (`cyclic_gowers_sum_of_digits` & `cyclic_gowers_sum_of_digits_root`):
   Full cyclic Gowers `U^k(ℤ/g^{M₁}ℤ)` bound for `f_{α, M₁}(x) = e(α s_g(x mod g^{M₁}))`,
   including both the binomial product bound `(1 - 4 g^{-(k+1)B} ‖(g-1)α‖²)^⌊M₁/B⌋` and the
   exponential bound `2 exp(-c_Gow(g, k) ‖(g-1)α‖² M₁)` as well as its `2^k`-th root.
3. **Lemma `lem:poly_jump` (ii)** (`poly_jump_kth_diff`):
   For any `g`-shift-invariant `F : ℕ → ℤ` (`g ≥ 2`) with `F 0 = 0` and `F u₀ ≠ 0` (`u₀ ≥ 1`),
   for every `k ≥ 1`, there exist `0 ≤ a₁ < a₂ ≤ g^k u₀ - k` with `(Δ₁^k F)(a₂) ≠ (Δ₁^k F)(a₁)`.
4. **Lemma `lem:zeck_jump` (ii, `k ∈ {1, 2, 3, 4}`)** (`zeck_unique`, `zeck_alternating_jump_small`):
   Uniqueness of Zeckendorf representations and exact alternating jump
   `∑_{λ=0}^k (-1)^λ C(k, λ) (s_Z(F_{r+1} + λ F_r) - s_Z(λ F_r)) = 1` for all `r ≥ 4` and
   `k ∈ {1, 2, 3, 4}`.
-/

namespace DigitSums.D12GowersElem

open scoped BigOperators
open Complex Real Finset

/-! ## Common helpers: distance to nearest integer & additive character -/

/-- Distance from a real number to the nearest integer: `‖x‖ = |x - round x|`. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- Additive character `e(t) = exp(2π i t)`. -/
noncomputable def ee (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  have h1 : ∀ y : ℝ, distInt y ≤ |y - (-(round (-y)) : ℤ)| := by
    intro y
    unfold distInt
    by_cases h : round y = -(round (-y))
    · rw [h]
    · have hne : round y - -(round (-y)) ≠ 0 := sub_ne_zero.mpr h
      have hge1 : (1 : ℝ) ≤ |(round y : ℝ) - ((-(round (-y)) : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hne
      have htri : |(round y : ℝ) - ((-(round (-y)) : ℤ) : ℝ)| ≤
          |y - (round y : ℝ)| + |y - ((-(round (-y)) : ℤ) : ℝ)| := by
        have heq : (round y : ℝ) - ((-(round (-y)) : ℤ) : ℝ) =
            (y - ((-(round (-y)) : ℤ) : ℝ)) - (y - (round y : ℝ)) := by ring
        rw [heq]; linarith [abs_sub (y - ((-(round (-y)) : ℤ) : ℝ)) (y - (round y : ℝ))]
      linarith [abs_sub_round y]
  apply le_antisymm
  · have h := h1 (-x)
    rw [neg_neg, Int.cast_neg] at h
    have heq : -x - -(round x : ℝ) = -(x - (round x : ℝ)) := by ring
    rw [heq, abs_neg] at h
    exact h
  · have h := h1 x
    rw [Int.cast_neg] at h
    have heq : x - -(round (-x) : ℝ) = -(-x - (round (-x) : ℝ)) := by ring
    rw [heq, abs_neg] at h
    exact h

lemma norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  have heq : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

lemma ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  unfold ee
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

lemma norm_one_add_ee (t : ℝ) : ‖(1 : ℂ) + ee t‖ = 2 * |Real.cos (Real.pi * t)| := by
  unfold ee
  have hfactor : (1 : ℂ) + Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) =
      Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
        (Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) +
         Complex.exp (Real.pi * Complex.I * (t : ℂ))) := by
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : Real.pi * Complex.I * (t : ℂ) + -(Real.pi * Complex.I * (t : ℂ)) = 0 := by ring
    have h2 : Real.pi * Complex.I * (t : ℂ) + Real.pi * Complex.I * (t : ℂ) =
        2 * Real.pi * Complex.I * (t : ℂ) := by ring
    rw [h0, Complex.exp_zero, h2]
  rw [hfactor, norm_mul]
  have hunit : ‖Complex.exp (Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
    have heq : Real.pi * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hcos : Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) +
      Complex.exp (Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.cos (Real.pi * t) : ℝ) : ℂ) := by
    have h1 : Real.pi * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I, show -(((Real.pi * t : ℝ) : ℂ) * Complex.I) =
      ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hunit, one_mul, hcos, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma abs_cos_pi_eq_cos_pi_distInt (t : ℝ) :
    |Real.cos (Real.pi * t)| = Real.cos (Real.pi * distInt t) := by
  unfold distInt
  have h1 : Real.pi * t = Real.pi * (t - round t) + (round t : ℤ) * Real.pi := by ring
  rw [h1, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hle : |t - round t| ≤ 1 / 2 := abs_sub_round t
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi * |t - round t|) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos, abs_nonneg (t - round t)],
       by nlinarith [Real.pi_pos, hle]⟩
  cases abs_cases (t - (round t : ℝ)) with
  | inl hpos =>
    rw [← hpos.1, abs_of_nonneg hcos_nonneg, abs_abs]
  | inr hneg =>
    have h3 : Real.pi * (t - round t) = -(Real.pi * |t - round t|) := by
      rw [hneg.1]; ring
    rw [h3, Real.cos_neg, abs_of_nonneg hcos_nonneg]

lemma norm_one_add_ee_le (t : ℝ) :
    ‖(1 : ℂ) + ee t‖ ≤ 2 * (1 - 2 * (distInt t) ^ 2) := by
  rw [norm_one_add_ee, abs_cos_pi_eq_cos_pi_distInt]
  set s := distInt t
  have hs0 : 0 ≤ s := distInt_nonneg t
  have hs_half : s ≤ 1 / 2 := distInt_le_half t
  have hsin : s ≤ Real.sin (Real.pi * s / 2) := by
    have harg0 : 0 ≤ Real.pi * s / 2 := by nlinarith [Real.pi_pos]
    have harg_le : Real.pi * s / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hjordan := Real.mul_le_sin harg0 harg_le
    have hsimp : 2 / Real.pi * (Real.pi * s / 2) = s := by field_simp [Real.pi_pos.ne']
    rwa [hsimp] at hjordan
  have hdouble : 1 - Real.cos (Real.pi * s) = 2 * Real.sin (Real.pi * s / 2) ^ 2 := by
    have h := Real.cos_two_mul (Real.pi * s / 2)
    have h2 : 2 * (Real.pi * s / 2) = Real.pi * s := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * s / 2)
    linarith
  have hcos_le : Real.cos (Real.pi * s) ≤ 1 - 2 * s ^ 2 := by
    nlinarith [sq_le_sq' (by linarith) hsin]
  linarith

/-! ## Section 1: `lem:c5-carry` & `thm:c5-gowers` — Base-`g` digit sum & Gowers `U^k` bound -/

/-- Sum of the lowest `M` base-`g` digits of `n` (equals `s_g(n mod g^M)`). -/
def digitSumM (g M n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range M, (n / g ^ i) % g

lemma digitSumM_add_split (g a b n : ℕ) :
    digitSumM g (a + b) n = digitSumM g a n + digitSumM g b (n / g ^ a) := by
  unfold digitSumM
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add, Nat.div_div_eq_div_mul]

lemma digitSumM_low_add_mul (g a n m : ℕ) (hg : 0 < g) :
    digitSumM g a (n + m * g ^ a) = digitSumM g a n := by
  unfold digitSumM
  apply Finset.sum_congr rfl
  intro i hi
  have hia : i < a := Finset.mem_range.mp hi
  have hpow : g ^ a = g ^ i * (g * g ^ (a - i - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hrew : n + m * g ^ a = n + g ^ i * (m * (g * g ^ (a - i - 1))) := by
    rw [hpow]; ring
  rw [hrew, Nat.add_mul_div_left _ _ (by positivity : 0 < g ^ i)]
  have : (n / g ^ i + m * (g * g ^ (a - i - 1))) % g =
      (n / g ^ i + g * (m * g ^ (a - i - 1))) % g := by ring_nf
  rw [this, Nat.add_mul_mod_self_left]

lemma digitSumM_of_lt_pow (g a n : ℕ) (hn : n < g ^ a) (b : ℕ) :
    digitSumM g (a + b) n = digitSumM g a n := by
  rw [digitSumM_add_split, Nat.div_eq_of_lt hn]
  simp [digitSumM]

lemma digitSumM_pow (g M k : ℕ) (hg : 2 ≤ g) (hk : k < M) :
    digitSumM g M (g ^ k) = 1 := by
  unfold digitSumM
  rw [Finset.sum_eq_single k]
  · rw [Nat.div_self (by positivity), Nat.mod_eq_of_lt (by omega)]
  · intro i hi hik
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · have hpow : g ^ k = g ^ i * (g * g ^ (k - i - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow, Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_right]
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) hgt), Nat.zero_mod]
  · intro hnot; exact (hnot (Finset.mem_range.mpr hk)).elim

/-- Alternating `k`-cube digit-sum difference `Δ_h(x)` on `ℤ/g^{M₁}ℤ`. -/
def deltaH (g M₁ k : ℕ) (h : Fin k → ℕ) (x : ℕ) : ℤ :=
  ∑ ω : Fin k → Bool,
    (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin k => ω i = true)).card *
      (digitSumM g M₁ (x + ∑ i : Fin k, if ω i then h i else 0) : ℤ)

/-- Block `v` (positions `[v*B, (v+1)*B)`) is isolated for `h` if every `h_i` has digit `1`
at position `v*B + q` and digit `0` at all other `B - 1` positions of the block. -/
def IsIsolatedBlock (g q B k : ℕ) (h : Fin k → ℕ) (v : ℕ) : Prop :=
  ∀ i : Fin k, (h i / g ^ (v * B)) % g ^ B = g ^ q

instance (g q B k : ℕ) (h : Fin k → ℕ) (v : ℕ) : Decidable (IsIsolatedBlock g q B k h v) :=
  inferInstanceAs (Decidable (∀ i : Fin k, (h i / g ^ (v * B)) % g ^ B = g ^ q))

/-- Number of isolated blocks `K(h)` among `0 ≤ v < J`. -/
def numIsolatedBlocks (g q B J k : ℕ) (h : Fin k → ℕ) : ℕ :=
  (Finset.range J).filter (fun v => IsIsolatedBlock g q B k h v) |>.card

lemma sum_neg_one_pow_card_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    (∑ ω : Fin k → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin k => ω i = true)).card) = 0 := by
  have hterm : ∀ ω : Fin k → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin k => ω i = true)).card =
        ∏ i : Fin k, (if ω i then (-1 : ℤ) else 1) := by
    intro ω
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => if b then (-1 : ℤ) else 1)]
  have hprod0 : (∏ _i : Fin k, ∑ b : Bool, if b then (-1 : ℤ) else 1) = ∏ _i : Fin k, (0 : ℤ) :=
    Finset.prod_congr rfl (fun _ _ => by decide)
  rw [hprod0, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact zero_pow (by omega)

/-- Core single-block carry-isolation identity of `lem:c5-carry`. -/
lemma isolated_block_delta_diff {g k q M₁ v : ℕ}
    (hg : 2 ≤ g) (hk : 1 ≤ k) (hq : 1 ≤ q) (hgq : k + 1 ≤ g ^ q)
    (h : Fin k → ℕ)
    (hvb : (v + 1) * (2 * q + 2) ≤ M₁)
    (hiso : IsIsolatedBlock g q (2 * q + 2) k h v)
    {x_lo x_hi : ℕ} (hxlo : x_lo < g ^ (v * (2 * q + 2))) :
    let B := 2 * q + 2
    let j := v * B
    let y₁ := (g ^ q - k) * g ^ q
    let y₂ := (g ^ (q + 1) - k) * g ^ q
    deltaH g M₁ k h (x_lo + y₂ * g ^ j + x_hi * g ^ (j + B)) -
      deltaH g M₁ k h (x_lo + y₁ * g ^ j + x_hi * g ^ (j + B)) =
    (-1 : ℤ) ^ (k + 1) * ((g : ℤ) - 1) := by
  intro B j y₁ y₂
  have hB : B = 2 * q + 2 := rfl
  have hj_def : j = v * B := rfl
  have hxlo_j : x_lo < g ^ j := hxlo
  have hjB : j + B ≤ M₁ := by
    have : (v + 1) * (2 * q + 2) = v * (2 * q + 2) + (2 * q + 2) := by ring
    change v * (2 * q + 2) + (2 * q + 2) ≤ M₁
    omega
  have hgpos : 0 < g := by omega
  have hgj_pos : 0 < g ^ j := by positivity
  have hgB_pos : 0 < g ^ B := by positivity
  have hgq_pos : 0 < g ^ q := by positivity
  have hterm : ∀ ω : Fin k → Bool,
      let lam := (Finset.univ.filter (fun i : Fin k => ω i = true)).card
      (digitSumM g M₁ (x_lo + y₂ * g ^ j + x_hi * g ^ (j + B) +
          ∑ i : Fin k, if ω i then h i else 0) : ℤ) -
      (digitSumM g M₁ (x_lo + y₁ * g ^ j + x_hi * g ^ (j + B) +
          ∑ i : Fin k, if ω i then h i else 0) : ℤ) =
      if lam = k then 0 else ((g : ℤ) - 1) := by
    intro ω lam
    set S_lo : ℕ := ∑ i : Fin k, if ω i then h i % g ^ j else 0
    set S_hi : ℕ := ∑ i : Fin k, if ω i then h i / g ^ (j + B) else 0
    have hS_decomp : (∑ i : Fin k, if ω i then h i else 0) =
        S_lo + lam * g ^ q * g ^ j + S_hi * g ^ (j + B) := by
      have hi_decomp : ∀ i : Fin k,
          h i = h i % g ^ j + g ^ q * g ^ j + (h i / g ^ (j + B)) * g ^ (j + B) := by
        intro i
        have h1 : h i = h i % g ^ j + (h i / g ^ j) * g ^ j := (Nat.mod_add_div' (h i) (g ^ j)).symm
        have h2 : h i / g ^ j = g ^ q + (h i / g ^ (j + B)) * g ^ B := by
          have h2' := (Nat.mod_add_div' (h i / g ^ j) (g ^ B)).symm
          rw [hiso i, Nat.div_div_eq_div_mul, ← pow_add] at h2'
          exact h2'
        have hpow : g ^ (j + B) = g ^ B * g ^ j := by rw [pow_add, mul_comm]
        calc h i = h i % g ^ j + (h i / g ^ j) * g ^ j := h1
          _ = h i % g ^ j + (g ^ q + (h i / g ^ (j + B)) * g ^ B) * g ^ j := by rw [h2]
          _ = h i % g ^ j + g ^ q * g ^ j + (h i / g ^ (j + B)) * (g ^ B * g ^ j) := by ring
          _ = h i % g ^ j + g ^ q * g ^ j + (h i / g ^ (j + B)) * g ^ (j + B) := by rw [hpow]
      have hite : ∀ i : Fin k, (if ω i then h i else 0) =
          (if ω i then h i % g ^ j else 0) +
          (if ω i then g ^ q * g ^ j else 0) +
          (if ω i then (h i / g ^ (j + B)) * g ^ (j + B) else 0) := by
        intro i; cases ω i
        · simp
        · simp only [ite_true]; exact hi_decomp i
      simp_rw [hite, Finset.sum_add_distrib]
      have hmid : (∑ i : Fin k, if ω i then g ^ q * g ^ j else 0) = lam * g ^ q * g ^ j := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_assoc]
      have htop : (∑ i : Fin k, if ω i then (h i / g ^ (j + B)) * g ^ (j + B) else 0) =
          S_hi * g ^ (j + B) := by
        simp only [S_hi, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _; cases ω i <;> simp
      rw [hmid, htop]
    set c_in : ℕ := (x_lo + S_lo) / g ^ j
    set r_lo : ℕ := (x_lo + S_lo) % g ^ j
    have hlam_le : lam ≤ k := by
      calc lam ≤ Finset.univ.card := Finset.card_filter_le _ _
        _ = k := by simp
    have hcin_lt : c_in < g ^ q := by
      have hSlo_lt : S_lo ≤ lam * g ^ j := by
        calc S_lo ≤ ∑ i : Fin k, if ω i then g ^ j else 0 := by
              apply Finset.sum_le_sum; intro i _
              cases ω i
              · simp
              · simp; exact le_of_lt (Nat.mod_lt _ hgj_pos)
          _ = lam * g ^ j := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      have hsum_lt : x_lo + S_lo < (k + 1) * g ^ j := by
        calc x_lo + S_lo < g ^ j + lam * g ^ j := by omega
          _ = (lam + 1) * g ^ j := by ring
          _ ≤ (k + 1) * g ^ j := Nat.mul_le_mul_right _ (by omega)
      have hcin_le : c_in < k + 1 := (Nat.div_lt_iff_lt_mul hgj_pos).mpr hsum_lt
      omega
    have hval_eval : ∀ a : ℕ, a + lam ≤ g ^ (q + 1) →
        digitSumM g M₁ (x_lo + (a * g ^ q) * g ^ j + x_hi * g ^ (j + B) +
          ∑ i : Fin k, if ω i then h i else 0) =
        digitSumM g j r_lo + digitSumM g q c_in + digitSumM g (q + 2) (a + lam) +
          digitSumM g (M₁ - (j + B)) (x_hi + S_hi) := by
      intro a ha
      rw [hS_decomp]
      have hrearr :
          x_lo + a * g ^ q * g ^ j + x_hi * g ^ (j + B) +
            (S_lo + lam * g ^ q * g ^ j + S_hi * g ^ (j + B)) =
          r_lo + (c_in + (a + lam) * g ^ q) * g ^ j + (x_hi + S_hi) * g ^ (j + B) := by
        have hrem : x_lo + S_lo = r_lo + c_in * g ^ j := (Nat.mod_add_div' (x_lo + S_lo) (g ^ j)).symm
        have h1 : x_lo + a * g ^ q * g ^ j + x_hi * g ^ (j + B) +
            (S_lo + lam * g ^ q * g ^ j + S_hi * g ^ (j + B)) =
            (x_lo + S_lo) + (a + lam) * g ^ q * g ^ j + (x_hi + S_hi) * g ^ (j + B) := by ring
        rw [h1, hrem]; ring
      rw [hrearr]
      have hM_split : M₁ = j + (B + (M₁ - (j + B))) := by omega
      conv_lhs => rw [hM_split]
      rw [digitSumM_add_split, digitSumM_add_split]
      have hlow_eq : digitSumM g j (r_lo + (c_in + (a + lam) * g ^ q) * g ^ j +
          (x_hi + S_hi) * g ^ (j + B)) = digitSumM g j r_lo := by
        have hpow : g ^ (j + B) = g ^ B * g ^ j := by rw [pow_add, mul_comm]
        have hrewrite : r_lo + (c_in + (a + lam) * g ^ q) * g ^ j + (x_hi + S_hi) * g ^ (j + B) =
            r_lo + ((c_in + (a + lam) * g ^ q) + (x_hi + S_hi) * g ^ B) * g ^ j := by
          rw [hpow]; ring
        rw [hrewrite, digitSumM_low_add_mul g j _ _ hgpos]
      have hdiv_j : (r_lo + (c_in + (a + lam) * g ^ q) * g ^ j + (x_hi + S_hi) * g ^ (j + B)) / g ^ j =
          (c_in + (a + lam) * g ^ q) + (x_hi + S_hi) * g ^ B := by
        have hpow : g ^ (j + B) = g ^ B * g ^ j := by rw [pow_add, mul_comm]
        have hrewrite : r_lo + (c_in + (a + lam) * g ^ q) * g ^ j + (x_hi + S_hi) * g ^ (j + B) =
            r_lo + ((c_in + (a + lam) * g ^ q) + (x_hi + S_hi) * g ^ B) * g ^ j := by
          rw [hpow]; ring
        rw [hrewrite, Nat.add_mul_div_right _ _ hgj_pos, Nat.div_eq_of_lt (Nat.mod_lt _ hgj_pos), zero_add]
      have hmid_lt : c_in + (a + lam) * g ^ q < g ^ B := by
        have h1 : (a + lam) * g ^ q ≤ g ^ (q + 1) * g ^ q := Nat.mul_le_mul_right _ ha
        have h2 : g ^ (q + 1) * g ^ q = g ^ (2 * q + 1) := by rw [← pow_add]; congr 1; omega
        have h3 : g ^ q ≤ g ^ (2 * q + 1) := Nat.pow_le_pow_right hgpos (by omega)
        have h4 : g ^ B = g * g ^ (2 * q + 1) := by
          rw [hB, show 2 * q + 2 = (2 * q + 1) + 1 by omega, pow_succ']
        have h5 : 2 * g ^ (2 * q + 1) ≤ g * g ^ (2 * q + 1) := Nat.mul_le_mul_right _ hg
        omega
      have hmid_eq : digitSumM g B ((c_in + (a + lam) * g ^ q) + (x_hi + S_hi) * g ^ B) =
          digitSumM g q c_in + digitSumM g (q + 2) (a + lam) := by
        rw [digitSumM_low_add_mul g B _ _ hgpos, show B = q + (q + 2) by omega, digitSumM_add_split,
          digitSumM_low_add_mul g q _ _ hgpos, Nat.add_mul_div_right _ _ hgq_pos,
          Nat.div_eq_of_lt hcin_lt, zero_add]
      have htop_div : ((c_in + (a + lam) * g ^ q) + (x_hi + S_hi) * g ^ B) / g ^ B = x_hi + S_hi := by
        rw [Nat.add_mul_div_right _ _ hgB_pos, Nat.div_eq_of_lt hmid_lt, zero_add]
      rw [hlow_eq, hdiv_j, hmid_eq, htop_div]
      ring
    have ha1 : (g ^ q - k) + lam ≤ g ^ (q + 1) := by
      have : g ^ q ≤ g ^ (q + 1) := Nat.pow_le_pow_right hgpos (by omega)
      omega
    have ha2 : (g ^ (q + 1) - k) + lam ≤ g ^ (q + 1) := by omega
    rw [hval_eval (g ^ q - k) ha1, hval_eval (g ^ (q + 1) - k) ha2]
    push_cast
    have hcancel :
        ((digitSumM g j r_lo : ℤ) + (digitSumM g q c_in : ℤ) +
          (digitSumM g (q + 2) (g ^ (q + 1) - k + lam) : ℤ) +
          (digitSumM g (M₁ - (j + B)) (x_hi + S_hi) : ℤ)) -
        ((digitSumM g j r_lo : ℤ) + (digitSumM g q c_in : ℤ) +
          (digitSumM g (q + 2) (g ^ q - k + lam) : ℤ) +
          (digitSumM g (M₁ - (j + B)) (x_hi + S_hi) : ℤ)) =
        (digitSumM g (q + 2) (g ^ (q + 1) - k + lam) : ℤ) -
          (digitSumM g (q + 2) (g ^ q - k + lam) : ℤ) := by ring
    rw [hcancel]
    split_ifs with hlam_eq
    · have heq1 : g ^ q - k + lam = g ^ q := by omega
      have heq2 : g ^ (q + 1) - k + lam = g ^ (q + 1) := by
        have : k ≤ g ^ (q + 1) := le_trans (by omega) (Nat.pow_le_pow_right hgpos (by omega : q ≤ q + 1))
        omega
      rw [heq1, heq2, digitSumM_pow g (q + 2) q hg (by omega),
        digitSumM_pow g (q + 2) (q + 1) hg (by omega)]
      ring
    · have hlt : g ^ q - k + lam < g ^ q := by omega
      have hshift : g ^ (q + 1) - k + lam = (g ^ q - k + lam) + (g - 1) * g ^ q := by
        have hgq1 : g ^ (q + 1) = g * g ^ q := by rw [pow_succ']
        have hmul : (g - 1) * g ^ q + g ^ q = g * g ^ q := by
          have : (g - 1) + 1 = g := by omega
          calc (g - 1) * g ^ q + g ^ q = ((g - 1) + 1) * g ^ q := by ring
            _ = g * g ^ q := by rw [this]
        omega
      have hd1 : digitSumM g (q + 2) (g ^ q - k + lam) = digitSumM g q (g ^ q - k + lam) :=
        digitSumM_of_lt_pow g q _ hlt 2
      have hd2 : digitSumM g (q + 2) (g ^ (q + 1) - k + lam) =
          digitSumM g q (g ^ q - k + lam) + (g - 1) := by
        rw [hshift, digitSumM_add_split, digitSumM_low_add_mul g q _ _ hgpos,
          Nat.add_mul_div_right _ _ hgq_pos, Nat.div_eq_of_lt hlt, zero_add]
        have hg_lt : g - 1 < g ^ 1 := by simp; omega
        rw [show (2 : ℕ) = 1 + 1 by rfl, digitSumM_of_lt_pow g 1 (g - 1) hg_lt 1]
        simp [digitSumM, Nat.mod_eq_of_lt (by omega : g - 1 < g)]
      rw [hd1, hd2]
      have : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
      push_cast; linarith
  unfold deltaH
  rw [← Finset.sum_sub_distrib]
  have hsum_term : ∀ ω : Fin k → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin k => ω i = true)).card *
        (digitSumM g M₁ (x_lo + y₂ * g ^ j + x_hi * g ^ (j + B) +
          ∑ i : Fin k, if ω i then h i else 0) : ℤ) -
      (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin k => ω i = true)).card *
        (digitSumM g M₁ (x_lo + y₁ * g ^ j + x_hi * g ^ (j + B) +
          ∑ i : Fin k, if ω i then h i else 0) : ℤ) =
      (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin k => ω i = true)).card *
        (if (Finset.univ.filter (fun i : Fin k => ω i = true)).card = k then 0 else ((g : ℤ) - 1)) := by
    intro ω
    rw [← mul_sub, hterm ω]
  simp_rw [hsum_term]
  have hsplit_all :
      (∑ ω : Fin k → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin k => ω i = true)).card *
          (if (Finset.univ.filter (fun i : Fin k => ω i = true)).card = k then 0 else ((g : ℤ) - 1))) =
      (∑ ω : Fin k → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin k => ω i = true)).card * ((g : ℤ) - 1)) -
      (-1 : ℤ) ^ k * ((g : ℤ) - 1) := by
    have huniq : ∀ ω : Fin k → Bool,
        ((Finset.univ.filter (fun i : Fin k => ω i = true)).card = k) ↔ (ω = fun _ => true) := by
      intro ω
      constructor
      · intro hcard
        have hall : Finset.univ.filter (fun i : Fin k => ω i = true) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [hcard])
        ext i
        have hi : i ∈ Finset.univ.filter (fun i : Fin k => ω i = true) := by
          rw [hall]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
      · intro hω; subst hω; simp
    have hrew : ∀ ω : Fin k → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin k => ω i = true)).card *
          (if (Finset.univ.filter (fun i : Fin k => ω i = true)).card = k then 0 else ((g : ℤ) - 1)) =
        (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin k => ω i = true)).card * ((g : ℤ) - 1) -
        (if ω = fun _ => true then (-1 : ℤ) ^ k * ((g : ℤ) - 1) else 0) := by
      intro ω
      by_cases hω : ω = fun _ => true
      · rw [if_pos ((huniq ω).mpr hω), if_pos hω]; subst hω; simp
      · rw [if_neg (mt (huniq ω).mp hω), if_neg hω, sub_zero]
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsplit_all, ← Finset.sum_mul, sum_neg_one_pow_card_eq_zero hk, zero_mul, zero_sub]
  rw [pow_succ]; ring

/-- Descending induction step for `lem:c5-carry`. -/
lemma carry_isolation_aux {g k q M₁ : ℕ}
    (hg : 2 ≤ g) (hk : 1 ≤ k) (hq : 1 ≤ q) (hgq : k + 1 ≤ g ^ q)
    (h : Fin k → ℕ) (α : ℝ) :
    let B := 2 * q + 2
    let J := M₁ / B
    let ϱ := 1 - 4 * ((g : ℝ) ^ B)⁻¹ * (distInt (((g : ℝ) - 1) * α)) ^ 2
    ∀ d ≤ J, ∀ x_lo < g ^ ((J - d) * B),
      ‖((g : ℂ) ^ (M₁ - (J - d) * B))⁻¹ *
        ∑ x_hi ∈ Finset.range (g ^ (M₁ - (J - d) * B)),
          ee (α * (deltaH g M₁ k h (x_lo + x_hi * g ^ ((J - d) * B)) : ℝ))‖ ≤
      ϱ ^ ((Finset.Ico (J - d) J).filter (fun v => IsIsolatedBlock g q B k h v)).card := by
  intro B J ϱ d
  have hB : B = 2 * q + 2 := rfl
  have hgpos : 0 < g := by omega
  have hgB_pos : (0 : ℝ) < (g : ℝ) ^ B := by positivity
  induction d with
  | zero =>
    intro _ x_lo _
    simp only [Nat.sub_zero, Finset.Ico_self, Finset.filter_empty, Finset.card_empty, pow_zero]
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    calc ((g : ℝ) ^ (M₁ - J * B))⁻¹ *
            ‖∑ x_hi ∈ Finset.range (g ^ (M₁ - J * B)),
              ee (α * (deltaH g M₁ k h (x_lo + x_hi * g ^ (J * B)) : ℝ))‖
        ≤ ((g : ℝ) ^ (M₁ - J * B))⁻¹ *
            ∑ x_hi ∈ Finset.range (g ^ (M₁ - J * B)),
              ‖ee (α * (deltaH g M₁ k h (x_lo + x_hi * g ^ (J * B)) : ℝ))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ((g : ℝ) ^ (M₁ - J * B))⁻¹ * ((g : ℝ) ^ (M₁ - J * B)) := by
          simp_rw [norm_ee]; simp
      _ = 1 := inv_mul_cancel₀ (by positivity)
  | succ m ih =>
    intro hm1 x_lo hxlo
    set v := J - (m + 1)
    have hv_lt : v < J := by omega
    have hv1 : v + 1 = J - m := by omega
    have hjB_le : (v + 1) * B ≤ M₁ := by
      have : J * B ≤ M₁ := Nat.div_mul_le_self M₁ B
      have : (v + 1) * B ≤ J * B := Nat.mul_le_mul_right B (by omega)
      omega
    have hM_sub : M₁ - v * B = B + (M₁ - (v + 1) * B) := by
      have : (v + 1) * B = v * B + B := by ring
      omega
    let E' : ℕ → ℂ := fun ν =>
      ((g : ℂ) ^ (M₁ - (v + 1) * B))⁻¹ *
        ∑ x_hi' ∈ Finset.range (g ^ (M₁ - (v + 1) * B)),
          ee (α * (deltaH g M₁ k h (x_lo + ν * g ^ (v * B) + x_hi' * g ^ ((v + 1) * B)) : ℝ))
    have hsplit_avg :
        ((g : ℂ) ^ (M₁ - v * B))⁻¹ *
          ∑ x_hi ∈ Finset.range (g ^ (M₁ - v * B)),
            ee (α * (deltaH g M₁ k h (x_lo + x_hi * g ^ (v * B)) : ℝ)) =
        ((g : ℂ) ^ B)⁻¹ * ∑ ν ∈ Finset.range (g ^ B), E' ν := by
      have hcard_eq : g ^ (M₁ - v * B) = g ^ B * g ^ (M₁ - (v + 1) * B) := by
        rw [hM_sub, pow_add]
      have hsum_split :
          (∑ x_hi ∈ Finset.range (g ^ B * g ^ (M₁ - (v + 1) * B)),
            ee (α * (deltaH g M₁ k h (x_lo + x_hi * g ^ (v * B)) : ℝ))) =
          ∑ ν ∈ Finset.range (g ^ B),
            ∑ x_hi' ∈ Finset.range (g ^ (M₁ - (v + 1) * B)),
              ee (α * (deltaH g M₁ k h (x_lo + ν * g ^ (v * B) + x_hi' * g ^ ((v + 1) * B)) : ℝ)) := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun x _ => (x % g ^ B, x / g ^ B)) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_range] at hx
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨Nat.mod_lt _ (by positivity),
            (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm]; exact hx)⟩
        · intro a _ b _ hab
          have h1 : a % g ^ B = b % g ^ B := congrArg Prod.fst hab
          have h2 : a / g ^ B = b / g ^ B := congrArg Prod.snd hab
          calc a = a % g ^ B + a / g ^ B * g ^ B := (Nat.mod_add_div' a (g ^ B)).symm
            _ = b % g ^ B + b / g ^ B * g ^ B := by rw [h1, h2]
            _ = b := Nat.mod_add_div' b (g ^ B)
        · intro ⟨ν, x'⟩ hmem
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem
          refine ⟨ν + x' * g ^ B, ?_, ?_⟩
          · rw [Finset.mem_range]
            have h1 : ν + x' * g ^ B < g ^ B + x' * g ^ B := by omega
            have h2 : g ^ B + x' * g ^ B = (x' + 1) * g ^ B := by ring
            have h3 : (x' + 1) * g ^ B ≤ g ^ (M₁ - (v + 1) * B) * g ^ B :=
              Nat.mul_le_mul_right _ (by omega)
            calc ν + x' * g ^ B < (x' + 1) * g ^ B := by rw [← h2]; exact h1
              _ ≤ g ^ (M₁ - (v + 1) * B) * g ^ B := h3
              _ = g ^ B * g ^ (M₁ - (v + 1) * B) := mul_comm _ _
          · ext
            · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmem.1]
            · simp [Nat.add_mul_div_right _ _ (by positivity : 0 < g ^ B), Nat.div_eq_of_lt hmem.1]
        · intro x _
          congr 2
          have hrem : x = x % g ^ B + (x / g ^ B) * g ^ B := (Nat.mod_add_div' x (g ^ B)).symm
          have hpow : g ^ ((v + 1) * B) = g ^ B * g ^ (v * B) := by
            rw [show (v + 1) * B = B + v * B by ring, pow_add]
          conv_lhs => rw [hrem]
          rw [hpow]; ring
      rw [hcard_eq, hsum_split]
      simp only [E', ← Finset.mul_sum, ← mul_assoc]
      congr 1
      rw [hM_sub, pow_add, mul_inv]
    set cnt_next := ((Finset.Ico (v + 1) J).filter (fun u => IsIsolatedBlock g q B k h u)).card
    have hE_bound : ∀ ν ∈ Finset.range (g ^ B), ‖E' ν‖ ≤ ϱ ^ cnt_next := by
      intro ν hν
      have hνlt : ν < g ^ B := Finset.mem_range.mp hν
      have hxlo' : x_lo + ν * g ^ (v * B) < g ^ ((J - m) * B) := by
        rw [← hv1]
        have hpow : g ^ ((v + 1) * B) = g ^ B * g ^ (v * B) := by
          rw [show (v + 1) * B = B + v * B by ring, pow_add]
        rw [hpow]
        have h1 : x_lo + ν * g ^ (v * B) < g ^ (v * B) + ν * g ^ (v * B) := by omega
        have h2 : g ^ (v * B) + ν * g ^ (v * B) = (ν + 1) * g ^ (v * B) := by ring
        have h3 : (ν + 1) * g ^ (v * B) ≤ g ^ B * g ^ (v * B) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hih := ih (by omega) (x_lo + ν * g ^ (v * B)) hxlo'
      rw [← hv1] at hih
      exact hih
    have hIco_split : Finset.Ico v J = insert v (Finset.Ico (v + 1) J) := by
      ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hv_not_mem : v ∉ Finset.Ico (v + 1) J := by simp
    rw [hsplit_avg]
    by_cases hiso : IsIsolatedBlock g q B k h v
    · have hcnt : ((Finset.Ico v J).filter (fun u => IsIsolatedBlock g q B k h u)).card =
          cnt_next + 1 := by
        rw [hIco_split, Finset.filter_insert, if_pos hiso,
          Finset.card_insert_of_notMem (fun hm => hv_not_mem (Finset.mem_filter.mp hm).1)]
      rw [hcnt, pow_succ ϱ cnt_next]
      set y₁ := (g ^ q - k) * g ^ q
      set y₂ := (g ^ (q + 1) - k) * g ^ q
      have hy₁_lt : y₁ < g ^ B := by
        have h1 : g ^ q - k < g ^ q := by omega
        have h2 : y₁ < g ^ q * g ^ q := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
        have h3 : g ^ q * g ^ q ≤ g ^ B := by
          rw [← pow_add]; exact Nat.pow_le_pow_right hgpos (by omega)
        omega
      have hy₂_lt : y₂ < g ^ B := by
        have h1 : g ^ (q + 1) - k < g ^ (q + 1) := by
          have : k < g ^ q := by omega
          have : g ^ q ≤ g ^ (q + 1) := Nat.pow_le_pow_right hgpos (by omega)
          omega
        have h2 : y₂ < g ^ (q + 1) * g ^ q := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
        have h3 : g ^ (q + 1) * g ^ q ≤ g ^ B := by
          rw [← pow_add]; exact Nat.pow_le_pow_right hgpos (by omega)
        omega
      have hy_ne : y₁ ≠ y₂ := by
        intro heq
        have h1 : g ^ q - k = g ^ (q + 1) - k := Nat.eq_of_mul_eq_mul_right (by positivity) heq
        have h2 : g ^ q < g ^ (q + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      have hpair_eq : E' y₂ = ee (((-1 : ℝ) ^ (k + 1)) * ((g : ℝ) - 1) * α) * E' y₁ := by
        simp only [E']
        rw [mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x_hi' _
        have hdiff := isolated_block_delta_diff hg hk hq hgq h hjB_le hiso hxlo (x_hi := x_hi')
        have hdiffR : (deltaH g M₁ k h (x_lo + y₂ * g ^ (v * B) + x_hi' * g ^ ((v + 1) * B)) : ℝ) =
            (deltaH g M₁ k h (x_lo + y₁ * g ^ (v * B) + x_hi' * g ^ ((v + 1) * B)) : ℝ) +
            (-1 : ℝ) ^ (k + 1) * ((g : ℝ) - 1) := by
          have hcast := congrArg (Int.cast (R := ℝ)) hdiff
          push_cast at hcast
          have hv1B : (v + 1) * B = v * B + B := by ring
          rw [hv1B]
          linarith
        rw [hdiffR, mul_add, ee_add, mul_comm (ee _)]
        congr 2; ring
      set rest := (Finset.range (g ^ B)).erase y₁ |>.erase y₂
      have hy₁_mem : y₁ ∈ Finset.range (g ^ B) := Finset.mem_range.mpr hy₁_lt
      have hy₂_mem : y₂ ∈ (Finset.range (g ^ B)).erase y₁ :=
        Finset.mem_erase.mpr ⟨hy_ne.symm, Finset.mem_range.mpr hy₂_lt⟩
      have hsum_decomp :
          ∑ ν ∈ Finset.range (g ^ B), E' ν =
            (E' y₁ + E' y₂) + ∑ ν ∈ rest, E' ν := by
        rw [← Finset.add_sum_erase _ _ hy₁_mem, ← Finset.add_sum_erase _ _ hy₂_mem]
        ring
      have hrest_card : rest.card = g ^ B - 2 := by
        rw [Finset.card_erase_of_mem hy₂_mem, Finset.card_erase_of_mem hy₁_mem, Finset.card_range]
        omega
      have hpair_norm :
          ‖E' y₁ + E' y₂‖ ≤ 2 * (1 - 2 * (distInt (((g : ℝ) - 1) * α)) ^ 2) * ϱ ^ cnt_next := by
        rw [hpair_eq, show E' y₁ + ee ((-1 : ℝ) ^ (k + 1) * ((g : ℝ) - 1) * α) * E' y₁ =
            (1 + ee ((-1 : ℝ) ^ (k + 1) * ((g : ℝ) - 1) * α)) * E' y₁ by ring, norm_mul]
        have hdist_eq : distInt ((-1 : ℝ) ^ (k + 1) * ((g : ℝ) - 1) * α) =
            distInt (((g : ℝ) - 1) * α) := by
          rcases Nat.even_or_odd (k + 1) with hev | hodd
          · rw [hev.neg_one_pow, one_mul]
          · rw [hodd.neg_one_pow, show (-1 : ℝ) * ((g : ℝ) - 1) * α = -(((g : ℝ) - 1) * α) by ring,
              distInt_neg]
        have h1 := norm_one_add_ee_le ((-1 : ℝ) ^ (k + 1) * ((g : ℝ) - 1) * α)
        rw [hdist_eq] at h1
        have h2 := hE_bound y₁ hy₁_mem
        have h1_nn : 0 ≤ 2 * (1 - 2 * (distInt (((g : ℝ) - 1) * α)) ^ 2) := by
          have := distInt_le_half (((g : ℝ) - 1) * α)
          have := distInt_nonneg (((g : ℝ) - 1) * α)
          nlinarith
        exact mul_le_mul h1 h2 (norm_nonneg _) h1_nn
      have hrest_norm : ‖∑ ν ∈ rest, E' ν‖ ≤ ((g : ℝ) ^ B - 2) * ϱ ^ cnt_next := by
        calc ‖∑ ν ∈ rest, E' ν‖ ≤ ∑ ν ∈ rest, ‖E' ν‖ := norm_sum_le _ _
          _ ≤ ∑ _ν ∈ rest, ϱ ^ cnt_next :=
              Finset.sum_le_sum (fun ν hν => hE_bound ν
                (Finset.erase_subset _ _ (Finset.erase_subset _ _ hν)))
          _ = (rest.card : ℝ) * ϱ ^ cnt_next := by simp
          _ = ((g : ℝ) ^ B - 2) * ϱ ^ cnt_next := by
              have hge2 : 2 ≤ g ^ B := by
                have : 2 ^ 4 ≤ g ^ B := by
                  calc 2 ^ 4 ≤ g ^ 4 := Nat.pow_le_pow_left hg 4
                    _ ≤ g ^ B := Nat.pow_le_pow_right hgpos (by omega)
                omega
              rw [hrest_card, Nat.cast_sub hge2]; push_cast; rfl
      have hnorm_gB : ‖((g : ℂ) ^ B)⁻¹‖ = ((g : ℝ) ^ B)⁻¹ := by
        rw [norm_inv, norm_pow, Complex.norm_natCast]
      rw [hsum_decomp, norm_mul, hnorm_gB]
      calc ((g : ℝ) ^ B)⁻¹ * ‖(E' y₁ + E' y₂) + ∑ ν ∈ rest, E' ν‖
          ≤ ((g : ℝ) ^ B)⁻¹ * (‖E' y₁ + E' y₂‖ + ‖∑ ν ∈ rest, E' ν‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        _ ≤ ((g : ℝ) ^ B)⁻¹ *
              (2 * (1 - 2 * (distInt (((g : ℝ) - 1) * α)) ^ 2) * ϱ ^ cnt_next +
               ((g : ℝ) ^ B - 2) * ϱ ^ cnt_next) :=
            mul_le_mul_of_nonneg_left (add_le_add hpair_norm hrest_norm) (by positivity)
        _ = ϱ ^ cnt_next * ϱ := by
            simp only [ϱ]
            field_simp [hgB_pos.ne']
            ring
    · have hcnt : ((Finset.Ico v J).filter (fun u => IsIsolatedBlock g q B k h u)).card = cnt_next := by
        rw [hIco_split, Finset.filter_insert, if_neg hiso]
      rw [hcnt, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      calc ((g : ℝ) ^ B)⁻¹ * ‖∑ ν ∈ Finset.range (g ^ B), E' ν‖
          ≤ ((g : ℝ) ^ B)⁻¹ * ∑ ν ∈ Finset.range (g ^ B), ‖E' ν‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ ((g : ℝ) ^ B)⁻¹ * ∑ _ν ∈ Finset.range (g ^ B), ϱ ^ cnt_next :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hE_bound) (by positivity)
        _ = ((g : ℝ) ^ B)⁻¹ * ((g : ℝ) ^ B * ϱ ^ cnt_next) := by simp
        _ = ϱ ^ cnt_next := by rw [← mul_assoc, inv_mul_cancel₀ hgB_pos.ne', one_mul]

/-- **D12 Lemma `lem:c5-carry` (Carry-isolation pairing)**:
For every base `g ≥ 2`, order `k ≥ 1`, `q ≥ 1` with `g^q ≥ k + 1`, `B = 2q + 2`, `M₁ ≥ B`,
`h : Fin k → ℕ`, and `α ∈ ℝ`, the inner `x`-average of the `k`-cube of `f_{α, M₁}` has modulus
at most `(1 - 4 g^{-B} ‖(g - 1) α‖²)^{K(h)}`. -/
theorem carry_isolation_pairing {g k q M₁ : ℕ}
    (hg : 2 ≤ g) (hk : 1 ≤ k) (hq : 1 ≤ q) (hgq : k + 1 ≤ g ^ q)
    (h : Fin k → ℕ) (α : ℝ) :
    let B := 2 * q + 2
    let J := M₁ / B
    ‖((g : ℂ) ^ M₁)⁻¹ *
      ∑ x ∈ Finset.range (g ^ M₁), ee (α * (deltaH g M₁ k h x : ℝ))‖ ≤
    (1 - 4 * ((g : ℝ) ^ B)⁻¹ * (distInt (((g : ℝ) - 1) * α)) ^ 2) ^
      numIsolatedBlocks g q B J k h := by
  intro B J
  have h0 : 0 < g ^ ((J - J) * B) := by
    rw [Nat.sub_self, zero_mul, pow_zero]; norm_num
  have haux := carry_isolation_aux hg hk hq hgq h α J le_rfl 0 h0
  have hLHS :
      ((g : ℂ) ^ (M₁ - (J - J) * B))⁻¹ *
        ∑ x_hi ∈ Finset.range (g ^ (M₁ - (J - J) * B)),
          ee (α * (deltaH g M₁ k h (0 + x_hi * g ^ ((J - J) * B)) : ℝ)) =
      ((g : ℂ) ^ M₁)⁻¹ *
        ∑ x ∈ Finset.range (g ^ M₁), ee (α * (deltaH g M₁ k h x : ℝ)) := by
    simp only [Nat.sub_self, zero_mul, Nat.sub_zero, pow_zero, mul_one, zero_add]
  have hRHS :
      ((Finset.Ico (J - J) J).filter (fun v => IsIsolatedBlock g q B k h v)).card =
      numIsolatedBlocks g q B J k h := by
    unfold numIsolatedBlocks
    rw [Nat.sub_self]
    congr 1
    ext v; simp
  rw [hLHS, hRHS] at haux
  exact haux

/-- Block decomposition equivalence `Fin (g ^ M) ≃ (Fin m → Fin (g ^ B)) × Fin (g ^ (M - m * B))`. -/
private lemma block_decomp_equiv {g B M : ℕ} (hg : 2 ≤ g) (m : ℕ) (hm : m * B ≤ M) :
    ∃ e : Fin (g ^ M) ≃ (Fin m → Fin (g ^ B)) × Fin (g ^ (M - m * B)),
      (∀ x : Fin (g ^ M), ∀ v : Fin m,
        ((e x).1 v).val = (x.val / g ^ (v.val * B)) % g ^ B) ∧
      (∀ x : Fin (g ^ M), (e x).2.val = x.val / g ^ (m * B)) := by
  have hgpos : 0 < g := by omega
  induction m with
  | zero =>
    refine ⟨{
      toFun := fun x => (Fin.elim0, ⟨x.val, by simpa using x.isLt⟩)
      invFun := fun p => ⟨p.2.val, by simpa using p.2.isLt⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun p => by
        ext v
        · exact Fin.elim0 v
        · rfl
    }, fun _ v => Fin.elim0 v, fun x => by simp⟩
  | succ m ih =>
    have hm_prev : m * B ≤ M := by
      have : m * B ≤ (m + 1) * B := Nat.mul_le_mul_right B (by omega)
      omega
    obtain ⟨e_prev, hprev_blk, hprev_top⟩ := ih hm_prev
    have hsub : M - m * B = B + (M - (m + 1) * B) := by
      have : (m + 1) * B = m * B + B := by ring
      omega
    let e_top : Fin (g ^ (M - m * B)) ≃ Fin (g ^ B) × Fin (g ^ (M - (m + 1) * B)) := {
      toFun := fun y =>
        (⟨y.val % g ^ B, Nat.mod_lt _ (by positivity)⟩,
         ⟨y.val / g ^ B, by
           rw [Nat.div_lt_iff_lt_mul (by positivity)]
           have hpow : g ^ (M - m * B) = g ^ (M - (m + 1) * B) * g ^ B := by
             rw [hsub, pow_add, mul_comm]
           exact lt_of_lt_of_eq y.isLt hpow⟩)
      invFun := fun p =>
        ⟨p.1.val + p.2.val * g ^ B, by
          rw [hsub, pow_add]
          have h1 : p.1.val + p.2.val * g ^ B < g ^ B + p.2.val * g ^ B := by omega
          have h2 : g ^ B + p.2.val * g ^ B = (p.2.val + 1) * g ^ B := by ring
          have h3 : (p.2.val + 1) * g ^ B ≤ g ^ (M - (m + 1) * B) * g ^ B :=
            Nat.mul_le_mul_right _ (by omega)
          calc p.1.val + p.2.val * g ^ B < (p.2.val + 1) * g ^ B := by rw [← h2]; exact h1
            _ ≤ g ^ (M - (m + 1) * B) * g ^ B := h3
            _ = g ^ B * g ^ (M - (m + 1) * B) := mul_comm _ _⟩
      left_inv := fun y => by ext; exact Nat.mod_add_div' y.val (g ^ B)
      right_inv := fun p => by
        ext
        · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
        · simp [Nat.add_mul_div_right _ _ (by positivity : 0 < g ^ B), Nat.div_eq_of_lt p.1.isLt]
    }
    let e : Fin (g ^ M) ≃ (Fin (m + 1) → Fin (g ^ B)) × Fin (g ^ (M - (m + 1) * B)) := {
      toFun := fun x => (Fin.snoc (e_prev x).1 (e_top (e_prev x).2).1, (e_top (e_prev x).2).2)
      invFun := fun p => e_prev.symm (Fin.init p.1, e_top.symm (p.1 (Fin.last m), p.2))
      left_inv := fun x => by
        have hinit : Fin.init (Fin.snoc (α := fun _ => Fin (g ^ B)) (e_prev x).1 (e_top (e_prev x).2).1) = (e_prev x).1 := by
          ext i; simp [Fin.init, Fin.snoc_castSucc]
        have hlast : Fin.snoc (α := fun _ => Fin (g ^ B)) (e_prev x).1 (e_top (e_prev x).2).1 (Fin.last m) = (e_top (e_prev x).2).1 := by
          simp [Fin.snoc_last]
        simp only [hinit, hlast, Prod.mk.eta, Equiv.symm_apply_apply]
      right_inv := fun p => by
        have h1 : e_prev (e_prev.symm (Fin.init p.1, e_top.symm (p.1 (Fin.last m), p.2))) =
            (Fin.init p.1, e_top.symm (p.1 (Fin.last m), p.2)) := Equiv.apply_symm_apply _ _
        simp only [h1, Equiv.apply_symm_apply]
        ext i
        · refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc_last]
          · intro j; simp [Fin.init, Fin.snoc_castSucc]
        · rfl
    }
    refine ⟨e, ?_, ?_⟩
    · intro x v
      refine Fin.lastCases ?_ ?_ v
      · change (Fin.snoc (α := fun _ => Fin (g ^ B)) (e_prev x).1 (e_top (e_prev x).2).1 (Fin.last m)).val = _
        rw [Fin.snoc_last]
        change (e_prev x).2.val % g ^ B = (x.val / g ^ (m * B)) % g ^ B
        rw [hprev_top x]
      · intro j
        change (Fin.snoc (α := fun _ => Fin (g ^ B)) (e_prev x).1 (e_top (e_prev x).2).1 j.castSucc).val = _
        rw [Fin.snoc_castSucc]
        exact hprev_blk x j
    · intro x
      change (e_prev x).2.val / g ^ B = x.val / g ^ ((m + 1) * B)
      rw [hprev_top x, Nat.div_div_eq_div_mul, ← pow_add, show m * B + B = (m + 1) * B by ring]

/-- **D12 Theorem `thm:c5-gowers` (Cyclic Gowers bound for the sum of digits)**:
For every base `g ≥ 2`, order `k ≥ 1`, `q ≥ 1` with `g^q ≥ k + 1`, `B = 2q + 2`, `M₁ ≥ 1`, and `α ∈ ℝ`,
the cyclic Gowers `U^k(ℤ/g^{M₁}ℤ)` norm satisfies both the binomial product bound
`(1 - 4 g^{-(k+1)B} ‖(g - 1) α‖²)^⌊M₁/B⌋` and the exponential bound
`2 exp(-c_Gow(g, k) ‖(g - 1) α‖² M₁)` where `c_Gow(g, k) = 4 / (B g^{(k+1)B})`. -/
theorem cyclic_gowers_sum_of_digits {g k q M₁ : ℕ}
    (hg : 2 ≤ g) (hk : 1 ≤ k) (hq : 1 ≤ q) (hgq : k + 1 ≤ g ^ q)
    (α : ℝ) :
    let B := 2 * q + 2
    let J := M₁ / B
    let cGow : ℝ := 4 / ((B : ℝ) * (g : ℝ) ^ ((k + 1) * B))
    ‖((g : ℂ) ^ (k * M₁))⁻¹ *
      ∑ h : Fin k → Fin (g ^ M₁),
        ((g : ℂ) ^ M₁)⁻¹ *
          ∑ x ∈ Finset.range (g ^ M₁), ee (α * (deltaH g M₁ k (fun i => (h i).val) x : ℝ))‖ ≤
    (1 - 4 * ((g : ℝ) ^ ((k + 1) * B))⁻¹ * (distInt (((g : ℝ) - 1) * α)) ^ 2) ^ J ∧
    (1 - 4 * ((g : ℝ) ^ ((k + 1) * B))⁻¹ * (distInt (((g : ℝ) - 1) * α)) ^ 2) ^ J ≤
    2 * Real.exp (-cGow * (distInt (((g : ℝ) - 1) * α)) ^ 2 * (M₁ : ℝ)) := by
  intro B J cGow
  set ϱ : ℝ := 1 - 4 * ((g : ℝ) ^ B)⁻¹ * (distInt (((g : ℝ) - 1) * α)) ^ 2
  have hgpos : 0 < g := by omega
  have hB : B = 2 * q + 2 := rfl
  have hBpos : 0 < B := by omega
  have hJB_le : J * B ≤ M₁ := Nat.div_mul_le_self M₁ B
  have hstep1 :
      ‖((g : ℂ) ^ (k * M₁))⁻¹ *
        ∑ h : Fin k → Fin (g ^ M₁),
          ((g : ℂ) ^ M₁)⁻¹ *
            ∑ x ∈ Finset.range (g ^ M₁), ee (α * (deltaH g M₁ k (fun i => (h i).val) x : ℝ))‖ ≤
      ((g : ℝ) ^ (k * M₁))⁻¹ *
        ∑ h : Fin k → Fin (g ^ M₁), ϱ ^ numIsolatedBlocks g q B J k (fun i => (h i).val) := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ‖∑ h : Fin k → Fin (g ^ M₁),
            ((g : ℂ) ^ M₁)⁻¹ *
              ∑ x ∈ Finset.range (g ^ M₁), ee (α * (deltaH g M₁ k (fun i => (h i).val) x : ℝ))‖
        ≤ ∑ h : Fin k → Fin (g ^ M₁),
            ‖((g : ℂ) ^ M₁)⁻¹ *
              ∑ x ∈ Finset.range (g ^ M₁), ee (α * (deltaH g M₁ k (fun i => (h i).val) x : ℝ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ h : Fin k → Fin (g ^ M₁), ϱ ^ numIsolatedBlocks g q B J k (fun i => (h i).val) :=
          Finset.sum_le_sum (fun h _ => carry_isolation_pairing hg hk hq hgq (fun i => (h i).val) α)
  have hbinom :
      ((g : ℝ) ^ (k * M₁))⁻¹ *
        ∑ h : Fin k → Fin (g ^ M₁), ϱ ^ numIsolatedBlocks g q B J k (fun i => (h i).val) =
      (1 - 4 * ((g : ℝ) ^ ((k + 1) * B))⁻¹ * (distInt (((g : ℝ) - 1) * α)) ^ 2) ^ J := by
    obtain ⟨e, he_blk, _⟩ := block_decomp_equiv hg J hJB_le
    let E_all : (Fin k → Fin (g ^ M₁)) ≃
        (Fin J → Fin k → Fin (g ^ B)) × (Fin k → Fin (g ^ (M₁ - J * B))) :=
      (Equiv.piCongrRight (fun _ : Fin k => e)).trans <|
        (Equiv.arrowProdEquivProdArrow _ _ _).trans <|
          Equiv.prodCongr (Equiv.piComm _) (Equiv.refl _)
    have hpow_eq : ∀ h : Fin k → Fin (g ^ M₁),
        ϱ ^ numIsolatedBlocks g q B J k (fun i => (h i).val) =
        ∏ v : Fin J, (if ∀ i : Fin k, ((E_all h).1 v i).val = g ^ q then ϱ else 1) := by
      intro h
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1
      unfold numIsolatedBlocks IsIsolatedBlock
      refine Finset.card_bij (fun (v : ℕ) hv => ⟨v, (Finset.mem_range.mp (Finset.mem_filter.mp hv).1)⟩)
        ?_ ?_ ?_
      · intro v hv
        have hfv := Finset.mem_filter.mp hv
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i => ?_⟩
        change ((e (h i)).1 ⟨v, _⟩).val = g ^ q
        rw [he_blk]
        exact hfv.2 i
      · intro v₁ _ v₂ _ heq
        exact congrArg Fin.val heq
      · intro v hv
        have hfv := Finset.mem_filter.mp hv
        refine ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr v.isLt, fun i => ?_⟩, by ext; rfl⟩
        have hi := hfv.2 i
        change ((e (h i)).1 v).val = g ^ q at hi
        rwa [he_blk] at hi
    have hsum_eq :
        (∑ h : Fin k → Fin (g ^ M₁), ϱ ^ numIsolatedBlocks g q B J k (fun i => (h i).val)) =
        ∑ p : (Fin J → Fin k → Fin (g ^ B)) × (Fin k → Fin (g ^ (M₁ - J * B))),
          ∏ v : Fin J, (if ∀ i : Fin k, (p.1 v i).val = g ^ q then ϱ else 1) := by
      simp_rw [hpow_eq]
      exact Fintype.sum_equiv E_all _ _ (fun _ => rfl)
    rw [hsum_eq, Fintype.sum_prod_type]
    have hconst : ∀ x : Fin J → Fin k → Fin (g ^ B),
        (∑ _y : Fin k → Fin (g ^ (M₁ - J * B)),
          ∏ v : Fin J, (if ∀ i : Fin k, (x v i).val = g ^ q then ϱ else 1)) =
        (((g ^ (M₁ - J * B)) ^ k : ℕ) : ℝ) *
          ∏ v : Fin J, (if ∀ i : Fin k, (x v i).val = g ^ q then ϱ else 1) := by
      intro x
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hconst]
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Fin J) (blk : Fin k → Fin (g ^ B)) =>
      if ∀ i : Fin k, (blk i).val = g ^ q then ϱ else 1)]
    have hgq_lt_gB : g ^ q < g ^ B := Nat.pow_lt_pow_right (by omega) (by omega)
    let blk₀ : Fin k → Fin (g ^ B) := fun _ => ⟨g ^ q, hgq_lt_gB⟩
    have hinner :
        (∑ blk : Fin k → Fin (g ^ B), if ∀ i : Fin k, (blk i).val = g ^ q then ϱ else 1) =
        ((g : ℝ) ^ (k * B) - 1) + ϱ := by
      have hiff : ∀ blk : Fin k → Fin (g ^ B), (∀ i : Fin k, (blk i).val = g ^ q) ↔ blk = blk₀ := by
        intro blk
        constructor
        · intro hall; ext i; exact hall i
        · intro heq; subst heq; intro _; rfl
      have hrew : ∀ blk : Fin k → Fin (g ^ B),
          (if ∀ i : Fin k, (blk i).val = g ^ q then ϱ else 1) =
          1 + (if blk = blk₀ then ϱ - 1 else 0) := by
        intro blk
        by_cases hb : blk = blk₀
        · rw [if_pos ((hiff blk).mpr hb), if_pos hb]; ring
        · rw [if_neg (mt (hiff blk).mp hb), if_neg hb, add_zero]
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hcardR : (((g ^ B) ^ k : ℕ) : ℝ) = (g : ℝ) ^ (k * B) := by
        rw [← pow_mul, mul_comm]; push_cast; rfl
      rw [hcardR]; ring
    simp_rw [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hM_eq : k * M₁ = k * (M₁ - J * B) + J * (k * B) := by
      have h1 : M₁ = (M₁ - J * B) + J * B := by omega
      calc k * M₁ = k * ((M₁ - J * B) + J * B) := by rw [← h1]
        _ = k * (M₁ - J * B) + J * (k * B) := by ring
    have htop_card : (((g ^ (M₁ - J * B)) ^ k : ℕ) : ℝ) = (g : ℝ) ^ (k * (M₁ - J * B)) := by
      rw [← pow_mul, mul_comm]; push_cast; rfl
    rw [htop_card, hM_eq, pow_add, mul_inv, mul_comm ((g : ℝ) ^ (k * (M₁ - J * B)))⁻¹ _,
      mul_assoc, ← mul_assoc ((g : ℝ) ^ (k * (M₁ - J * B)))⁻¹ _,
      inv_mul_cancel₀ (by positivity), one_mul]
    rw [pow_mul', ← inv_pow, ← mul_pow]
    congr 1
    simp only [ϱ]
    have hgB_ne : (g : ℝ) ^ B ≠ 0 := by positivity
    have hgkB_ne : (g : ℝ) ^ (k * B) ≠ 0 := by positivity
    have hpow_comb : (g : ℝ) ^ ((k + 1) * B) = (g : ℝ) ^ (k * B) * (g : ℝ) ^ B := by
      rw [← pow_add]; congr 1; ring
    rw [hpow_comb]
    field_simp [hgB_ne, hgkB_ne]
    ring
  have hexp :
      (1 - 4 * ((g : ℝ) ^ ((k + 1) * B))⁻¹ * (distInt (((g : ℝ) - 1) * α)) ^ 2) ^ J ≤
      2 * Real.exp (-cGow * (distInt (((g : ℝ) - 1) * α)) ^ 2 * (M₁ : ℝ)) := by
    set u : ℝ := 4 * ((g : ℝ) ^ ((k + 1) * B))⁻¹ * (distInt (((g : ℝ) - 1) * α)) ^ 2
    have hu0 : 0 ≤ u := by positivity
    have hdist_le : (distInt (((g : ℝ) - 1) * α)) ^ 2 ≤ 1 / 4 := by
      have h1 := distInt_le_half (((g : ℝ) - 1) * α)
      have h2 := distInt_nonneg (((g : ℝ) - 1) * α)
      nlinarith
    have hgpow_ge : (2 : ℝ) ≤ (g : ℝ) ^ ((k + 1) * B) := by
      have h1 : 2 ≤ g ^ ((k + 1) * B) := by
        calc 2 ≤ g := hg
          _ = g ^ 1 := (pow_one g).symm
          _ ≤ g ^ ((k + 1) * B) := Nat.pow_le_pow_right hgpos (by nlinarith)
      exact_mod_cast h1
    have hu_le_half : u ≤ 1 / 2 := by
      have hinv : ((g : ℝ) ^ ((k + 1) * B))⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      simp only [u]; nlinarith
    have h1mu_le : (1 - u) ^ J ≤ Real.exp (-(J : ℝ) * u) := by
      have hbase : 1 - u ≤ Real.exp (-u) := by
        have := Real.add_one_le_exp (-u); linarith
      calc (1 - u) ^ J ≤ (Real.exp (-u)) ^ J := pow_le_pow_left₀ (by linarith) hbase J
        _ = Real.exp ((J : ℝ) * (-u)) := by rw [Real.exp_natCast_mul]
        _ = Real.exp (-(J : ℝ) * u) := by congr 1; ring
    have hJM : (M₁ : ℝ) < ((J : ℝ) + 1) * (B : ℝ) := by
      have hnat : M₁ < (J + 1) * B := by
        have hrem : B * J + M₁ % B = M₁ := Nat.div_add_mod M₁ B
        have hlt : M₁ % B < B := Nat.mod_lt M₁ hBpos
        have hmul : (J + 1) * B = B * J + B := by ring
        omega
      exact_mod_cast hnat
    have hBposR : (0 : ℝ) < B := by exact_mod_cast hBpos
    have hJ_lb : (M₁ : ℝ) / (B : ℝ) - 1 ≤ (J : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hBposR]; linarith
    have hexp_u_le : Real.exp u ≤ 2 := by
      have hneg : 1 - u ≤ Real.exp (-u) := by
        have := Real.add_one_le_exp (-u); linarith
      have hmul : (1 - u) * Real.exp u ≤ 1 := by
        calc (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
              mul_le_mul_of_nonneg_right hneg (Real.exp_pos u).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith
    have hprod_arg : -(J : ℝ) * u ≤ u + (-cGow * (distInt (((g : ℝ) - 1) * α)) ^ 2 * (M₁ : ℝ)) := by
      have hc : u * ((M₁ : ℝ) / (B : ℝ)) = cGow * (distInt (((g : ℝ) - 1) * α)) ^ 2 * (M₁ : ℝ) := by
        simp only [u, cGow]
        field_simp [hBposR.ne', (by positivity : (g : ℝ) ^ ((k + 1) * B) ≠ 0)]
      nlinarith
    calc (1 - u) ^ J ≤ Real.exp (-(J : ℝ) * u) := h1mu_le
      _ ≤ Real.exp (u + (-cGow * (distInt (((g : ℝ) - 1) * α)) ^ 2 * (M₁ : ℝ))) :=
          Real.exp_le_exp.mpr hprod_arg
      _ = Real.exp u * Real.exp (-cGow * (distInt (((g : ℝ) - 1) * α)) ^ 2 * (M₁ : ℝ)) :=
          Real.exp_add _ _
      _ ≤ 2 * Real.exp (-cGow * (distInt (((g : ℝ) - 1) * α)) ^ 2 * (M₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right hexp_u_le (Real.exp_pos _).le
  exact ⟨hstep1.trans hbinom.le, hexp⟩

/-- **D12 Theorem `thm:c5-gowers` (`2^k`-th root form)**:
Taking `2^k`-th roots gives `‖f_{α, M₁}‖_{U^k} ≤ 2^{2^{-k}} exp(-(c_Gow(g, k)/2^k) ‖(g-1)α‖² M₁)`. -/
theorem cyclic_gowers_sum_of_digits_root {g k q M₁ : ℕ}
    (hg : 2 ≤ g) (hk : 1 ≤ k) (hq : 1 ≤ q) (hgq : k + 1 ≤ g ^ q)
    (α : ℝ) :
    let B := 2 * q + 2
    let cGow : ℝ := 4 / ((B : ℝ) * (g : ℝ) ^ ((k + 1) * B))
    let val : ℝ := ‖((g : ℂ) ^ (k * M₁))⁻¹ *
      ∑ h : Fin k → Fin (g ^ M₁),
        ((g : ℂ) ^ M₁)⁻¹ *
          ∑ x ∈ Finset.range (g ^ M₁), ee (α * (deltaH g M₁ k (fun i => (h i).val) x : ℝ))‖
    val ^ ((1 : ℝ) / (2 : ℝ) ^ k) ≤
      (2 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ k) *
        Real.exp (-(cGow / (2 : ℝ) ^ k) * (distInt (((g : ℝ) - 1) * α)) ^ 2 * (M₁ : ℝ)) := by
  intro B cGow val
  have hmain := cyclic_gowers_sum_of_digits (M₁ := M₁) hg hk hq hgq α
  have hle : val ≤ 2 * Real.exp (-cGow * (distInt (((g : ℝ) - 1) * α)) ^ 2 * (M₁ : ℝ)) :=
    hmain.1.trans hmain.2
  have hexp_pos : 0 < (1 : ℝ) / (2 : ℝ) ^ k := by positivity
  calc val ^ ((1 : ℝ) / (2 : ℝ) ^ k)
      ≤ (2 * Real.exp (-cGow * (distInt (((g : ℝ) - 1) * α)) ^ 2 * (M₁ : ℝ))) ^
          ((1 : ℝ) / (2 : ℝ) ^ k) :=
        Real.rpow_le_rpow (norm_nonneg _) hle hexp_pos.le
    _ = (2 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ k) *
          (Real.exp (-cGow * (distInt (((g : ℝ) - 1) * α)) ^ 2 * (M₁ : ℝ))) ^
            ((1 : ℝ) / (2 : ℝ) ^ k) :=
        Real.mul_rpow (by norm_num) (Real.exp_pos _).le
    _ = (2 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ k) *
          Real.exp (-(cGow / (2 : ℝ) ^ k) * (distInt (((g : ℝ) - 1) * α)) ^ 2 * (M₁ : ℝ)) := by
        rw [← Real.exp_mul]
        congr 2; ring

/-! ## Section 2: `lem:poly_jump` (ii) — Non-vanishing `k`-th forward difference jump -/

/-- `k`-th forward difference `(Δ₁^k F)(a)`. -/
def fwdDiff : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | 0, F, a => F a
  | k + 1, F, a => fwdDiff k F (a + 1) - fwdDiff k F a

/-- Newton binomial expansion of `F(n)` in terms of forward differences at `0`. -/
lemma newton_fwdDiff_expansion (F : ℕ → ℤ) (n : ℕ) :
    F n = ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ) * fwdDiff j F 0 := by
  induction n generalizing F with
  | zero => simp [fwdDiff]
  | succ m ih =>
    have hF1 : F (m + 1) = F m + fwdDiff 1 F m := by simp [fwdDiff]
    have ih1 := ih F
    have ih2 := ih (fwdDiff 1 F)
    have hshift : ∀ j : ℕ, fwdDiff j (fwdDiff 1 F) 0 = fwdDiff (j + 1) F 0 := by
      intro j
      have hcomm : ∀ G : ℕ → ℤ, ∀ r a : ℕ, fwdDiff r (fwdDiff 1 G) a = fwdDiff (r + 1) G a := by
        intro G r
        induction r with
        | zero => intro a; rfl
        | succ s ihs =>
          intro a
          change fwdDiff s (fwdDiff 1 G) (a + 1) - fwdDiff s (fwdDiff 1 G) a =
            fwdDiff (s + 1) G (a + 1) - fwdDiff (s + 1) G a
          rw [ihs (a + 1), ihs a]
      exact hcomm F j 0
    rw [hF1, ih1, ih2]
    simp_rw [hshift]
    have hLHS :
        (∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℤ) * fwdDiff j F 0) +
        (∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℤ) * fwdDiff (j + 1) F 0) =
        (Nat.choose m 0 : ℤ) * fwdDiff 0 F 0 +
        (∑ j ∈ Finset.range m, (Nat.choose m (j + 1) : ℤ) * fwdDiff (j + 1) F 0) +
        ((∑ j ∈ Finset.range m, (Nat.choose m j : ℤ) * fwdDiff (j + 1) F 0) +
          (Nat.choose m m : ℤ) * fwdDiff (m + 1) F 0) := by
      conv_lhs =>
        arg 1
        rw [Finset.sum_range_succ']
      conv_lhs =>
        arg 2
        rw [Finset.sum_range_succ]
      ring
    have hRHS :
        ∑ j ∈ Finset.range (m + 2), (Nat.choose (m + 1) j : ℤ) * fwdDiff j F 0 =
        (Nat.choose (m + 1) 0 : ℤ) * fwdDiff 0 F 0 +
        (∑ j ∈ Finset.range m, (Nat.choose (m + 1) (j + 1) : ℤ) * fwdDiff (j + 1) F 0) +
        (Nat.choose (m + 1) (m + 1) : ℤ) * fwdDiff (m + 1) F 0 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      ring
    rw [hLHS, hRHS]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
    have hcomb :
        (∑ j ∈ Finset.range m, (Nat.choose m (j + 1) : ℤ) * fwdDiff (j + 1) F 0) +
        (∑ j ∈ Finset.range m, (Nat.choose m j : ℤ) * fwdDiff (j + 1) F 0) =
        ∑ j ∈ Finset.range m, (Nat.choose (m + 1) (j + 1) : ℤ) * fwdDiff (j + 1) F 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    linarith

lemma fwdDiff_eq_zero_of_higher {F : ℕ → ℤ} {N r : ℕ}
    (h0 : ∀ a, a + r ≤ N → fwdDiff r F a = 0) :
    ∀ m, r ≤ m → ∀ a, a + m ≤ N → fwdDiff m F a = 0 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h0
  | succ s hs ih =>
    intro a ha
    simp only [fwdDiff]
    rw [ih (a + 1) (by omega), ih a (by omega), sub_self]

/-- Falling-factorial binomial polynomial `C(X, j) ∈ ℚ[X]`. -/
noncomputable def binomPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | j + 1 => Polynomial.C (((j + 1 : ℕ) : ℚ)⁻¹) * binomPoly j * (Polynomial.X - Polynomial.C (j : ℚ))

lemma binomPoly_natDegree_le (j : ℕ) : (binomPoly j).natDegree ≤ j := by
  induction j with
  | zero => simp [binomPoly]
  | succ m ih =>
    simp only [binomPoly]
    calc (Polynomial.C (((m + 1 : ℕ) : ℚ)⁻¹) * binomPoly m * (Polynomial.X - Polynomial.C (m : ℚ))).natDegree
        ≤ (Polynomial.C (((m + 1 : ℕ) : ℚ)⁻¹) * binomPoly m).natDegree +
          (Polynomial.X - Polynomial.C (m : ℚ)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (Polynomial.C (((m + 1 : ℕ) : ℚ)⁻¹)).natDegree + (binomPoly m).natDegree + 1 := by
          have h1 : (Polynomial.C (((m + 1 : ℕ) : ℚ)⁻¹) * binomPoly m).natDegree ≤
              (Polynomial.C (((m + 1 : ℕ) : ℚ)⁻¹)).natDegree + (binomPoly m).natDegree :=
            Polynomial.natDegree_mul_le
          have h2 : (Polynomial.X - Polynomial.C (m : ℚ)).natDegree ≤ 1 := by
            rw [Polynomial.natDegree_X_sub_C]
          omega
      _ ≤ m + 1 := by simp only [Polynomial.natDegree_C, zero_add]; omega

lemma binomPoly_eval_nat (j n : ℕ) : (binomPoly j).eval (n : ℚ) = (Nat.choose n j : ℚ) := by
  induction j with
  | zero => simp [binomPoly]
  | succ m ih =>
    simp only [binomPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, ih]
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    by_cases hnm : n < m
    · rw [Nat.choose_eq_zero_of_lt hnm, Nat.choose_eq_zero_of_lt (by omega : n < m + 1)]
      simp
    · have hrec := Nat.choose_succ_right_eq n m
      have hrecQ : ((Nat.choose n (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ)) =
          (Nat.choose n m : ℚ) * ((n - m : ℕ) : ℚ) := by
        exact_mod_cast hrec
      have hsub : ((n - m : ℕ) : ℚ) = (n : ℚ) - (m : ℚ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hsub] at hrecQ
      field_simp [hm1]
      linarith

/-- **D12 Lemma `lem:poly_jump` (ii) (Non-vanishing `k`-th difference jump)**:
For any `g ≥ 2`, `F : ℕ → ℤ` with `F 0 = 0`, `g`-shift invariance `∀ n, F (g * n) = F n`,
and `u₀ ≥ 1` with `F u₀ ≠ 0`, for every `k ≥ 1`, there exist `0 ≤ a₁ < a₂ ≤ g^k * u₀ - k`
such that `(Δ₁^k F)(a₂) ≠ (Δ₁^k F)(a₁)`. -/
theorem poly_jump_kth_diff {g u₀ k : ℕ} {F : ℕ → ℤ}
    (hg : 2 ≤ g) (hu₀ : 1 ≤ u₀) (_hk : 1 ≤ k)
    (hF0 : F 0 = 0) (hFu₀ : F u₀ ≠ 0) (hshift : ∀ n : ℕ, F (g * n) = F n) :
    ∃ a₁ a₂ : ℕ, a₁ < a₂ ∧ a₂ + k ≤ g ^ k * u₀ ∧ fwdDiff k F a₂ ≠ fwdDiff k F a₁ := by
  by_contra hcon
  push Not at hcon
  have hvanish : ∀ a, a + (k + 1) ≤ g ^ k * u₀ → fwdDiff (k + 1) F a = 0 := by
    intro a ha
    simp only [fwdDiff]
    have hconst := hcon a (a + 1) (by omega) (by omega)
    omega
  have hvanish_hi := fwdDiff_eq_zero_of_higher hvanish
  let P : Polynomial ℚ :=
    ∑ j ∈ Finset.range (k + 1), Polynomial.C (fwdDiff j F 0 : ℚ) * binomPoly j
  have hP_deg : P.natDegree ≤ k := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le k, fun j hj => ?_⟩
    have hjk : j ≤ k := by rw [Finset.mem_range] at hj; omega
    calc (Polynomial.C (fwdDiff j F 0 : ℚ) * binomPoly j).natDegree
        ≤ (Polynomial.C (fwdDiff j F 0 : ℚ)).natDegree + (binomPoly j).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + j := by simp [binomPoly_natDegree_le j]
      _ ≤ k := by omega
  have hP_eval : ∀ n ≤ g ^ k * u₀, P.eval (n : ℚ) = (F n : ℚ) := by
    intro n hn
    have hnewt : (F n : ℚ) = ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * (fwdDiff j F 0 : ℚ) := by
      have h := congrArg (Int.cast (R := ℚ)) (newton_fwdDiff_expansion F n)
      push_cast at h
      exact h
    have hPeval_sum : P.eval (n : ℚ) =
        ∑ j ∈ Finset.range (k + 1), (fwdDiff j F 0 : ℚ) * (Nat.choose n j : ℚ) := by
      change Polynomial.evalRingHom (n : ℚ) P = _
      simp only [P, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
        Polynomial.eval_C, binomPoly_eval_nat]
    rw [hnewt, hPeval_sum]
    by_cases hnk : n ≤ k
    · symm
      rw [Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ k + 1))]
      · apply Finset.sum_congr rfl; intro j _; ring
      · intro j hj hjn
        rw [Finset.mem_range] at hj hjn
        rw [Nat.choose_eq_zero_of_lt (by omega : n < j), Nat.cast_zero, zero_mul]
    · rw [Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))]
      · apply Finset.sum_congr rfl; intro j _; ring
      · intro j hj hjk
        rw [Finset.mem_range] at hj hjk
        have hzero := hvanish_hi j (by omega) 0 (by omega)
        simp [hzero]
  let Q : Polynomial ℚ := P - Polynomial.C (F u₀ : ℚ)
  have hQ_deg : Q.natDegree ≤ k := by
    calc Q.natDegree ≤ max P.natDegree (Polynomial.C (F u₀ : ℚ)).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ k := by simp [hP_deg]
  have hFpow : ∀ s : ℕ, F (g ^ s * u₀) = F u₀ := by
    intro s
    induction s with
    | zero => simp
    | succ r ihr =>
      rw [pow_succ', mul_assoc, hshift, ihr]
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have h0 := congrArg (fun p : Polynomial ℚ => p.eval 0) hQ0
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero] at h0
    have hP0 := hP_eval 0 (by positivity)
    simp only [Nat.cast_zero, hF0, Int.cast_zero] at hP0
    rw [hP0, zero_sub, neg_eq_zero] at h0
    exact hFu₀ (by exact_mod_cast h0)
  let pts : Finset ℚ := (Finset.range (k + 1)).image (fun s : ℕ => ((g ^ s * u₀ : ℕ) : ℚ))
  have hpts_card : pts.card = k + 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro s₁ s₂ heq
      dsimp only at heq
      have hnat : g ^ s₁ * u₀ = g ^ s₂ * u₀ := by exact_mod_cast heq
      have hpow : g ^ s₁ = g ^ s₂ := Nat.eq_of_mul_eq_mul_right (by omega) hnat
      exact Nat.pow_right_injective hg hpow
  have hpts_sub : pts.val ⊆ Q.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    rw [Finset.mem_range] at hs
    rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_C]
    have hle : g ^ s * u₀ ≤ g ^ k * u₀ :=
      Nat.mul_le_mul_right u₀ (Nat.pow_le_pow_right (by omega) (by omega))
    rw [hP_eval (g ^ s * u₀) hle, hFpow s, sub_self]
  have hcard_le : pts.card ≤ Q.roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset pts.nodup).mpr hpts_sub)
  have hroots_le : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
  omega

/-! ## Section 3: `lem:zeck_jump` (ii, `k ∈ {1, 2, 3, 4}`) — Zeckendorf uniqueness & alternating jump -/

/-- Shifted Fibonacci numbers `F_1 = 1, F_2 = 2, F_3 = 3, F_4 = 5, ...` (`fibZ i = Nat.fib (i + 1)`). -/
def fibZ (i : ℕ) : ℕ := Nat.fib (i + 1)

lemma fibZ_rec (i : ℕ) : fibZ (i + 2) = fibZ (i + 1) + fibZ i := by
  simp only [fibZ]
  rw [Nat.fib_add_two, add_comm]

lemma fibZ_mono {i j : ℕ} (h : i ≤ j) : fibZ i ≤ fibZ j :=
  Nat.fib_mono (by omega)

/-- A finite set `S : Finset ℕ` is a valid Zeckendorf support (indices `≥ 1`, no consecutive indices). -/
def IsZeckSupport (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, 1 ≤ i) ∧ (∀ i ∈ S, i + 1 ∉ S)

/-- Key Fibonacci bound: any valid Zeckendorf support with all elements `≤ m` has sum `< fibZ (m + 1)`. -/
lemma zeck_sum_lt_fibZ_succ : ∀ m : ℕ, ∀ S : Finset ℕ,
    IsZeckSupport S → (∀ i ∈ S, i ≤ m) → ∑ i ∈ S, fibZ i < fibZ (m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hS hle
    by_cases hm : m ∈ S
    · have hm1 : 1 ≤ m := hS.1 m hm
      have hm_sub1 : m - 1 ∉ S := by
        intro hmem
        have := hS.2 (m - 1) hmem
        rw [show m - 1 + 1 = m by omega] at this
        exact this hm
      set S' := S.erase m
      have hS' : IsZeckSupport S' :=
        ⟨fun i hi => hS.1 i (Finset.mem_of_mem_erase hi),
         fun i hi h1 => hS.2 i (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase h1)⟩
      by_cases hm2 : m = 1
      · subst hm2
        have hS'_empty : S' = ∅ := by
          ext i
          simp only [S', Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
          intro hne hi
          have := hS.1 i hi
          have := hle i hi
          omega
        rw [← Finset.add_sum_erase _ _ hm]
        change fibZ 1 + ∑ x ∈ S', fibZ x < fibZ (1 + 1)
        rw [hS'_empty, Finset.sum_empty, add_zero]
        decide
      · have hS'_le : ∀ i ∈ S', i ≤ m - 2 := by
          intro i hi
          have hiS := Finset.mem_of_mem_erase hi
          have hne := (Finset.mem_erase.mp hi).1
          have hi_le := hle i hiS
          have hne1 : i ≠ m - 1 := fun heq => hm_sub1 (heq ▸ hiS)
          omega
        have hlt := ih (m - 2) (by omega) S' hS' hS'_le
        rw [show m - 2 + 1 = m - 1 by omega] at hlt
        have hrec : fibZ (m + 1) = fibZ m + fibZ (m - 1) := by
          have h1 := fibZ_rec (m - 1)
          rw [show (m - 1) + 2 = m + 1 by omega, show (m - 1) + 1 = m by omega] at h1
          exact h1
        rw [← Finset.add_sum_erase _ _ hm]
        change fibZ m + ∑ x ∈ S', fibZ x < fibZ (m + 1)
        rw [hrec]
        omega
    · by_cases hm0 : m = 0
      · subst hm0
        have hS_empty : S = ∅ := by
          ext i
          simp only [Finset.notMem_empty, iff_false]
          intro hi
          have := hS.1 i hi
          have := hle i hi
          omega
        rw [hS_empty, Finset.sum_empty]
        decide
      · have hle' : ∀ i ∈ S, i ≤ m - 1 := by
          intro i hi
          have := hle i hi
          have hne : i ≠ m := fun heq => hm (heq ▸ hi)
          omega
        have hlt := ih (m - 1) (by omega) S hS hle'
        rw [show m - 1 + 1 = m by omega] at hlt
        exact lt_of_lt_of_le hlt (fibZ_mono (by omega))

/-- Uniqueness of Zeckendorf representations: two valid Zeckendorf supports with the same sum are equal. -/
theorem zeck_unique {S₁ S₂ : Finset ℕ}
    (h₁ : IsZeckSupport S₁) (h₂ : IsZeckSupport S₂)
    (heq : ∑ i ∈ S₁, fibZ i = ∑ i ∈ S₂, fibZ i) : S₁ = S₂ := by
  generalize hn : ∑ i ∈ S₁, fibZ i = n
  rw [hn] at heq
  induction n using Nat.strong_induction_on generalizing S₁ S₂ with
  | ind n ih =>
    by_cases h1e : S₁ = ∅
    · subst h1e
      simp only [Finset.sum_empty] at hn
      subst hn
      by_contra h2ne
      obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp (Ne.symm h2ne)
      have hxpos : 0 < fibZ x := Nat.fib_pos.mpr (by omega)
      have hge : fibZ x ≤ ∑ i ∈ S₂, fibZ i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
      omega
    · have h1ne : S₁.Nonempty := Finset.ne_empty_iff_nonempty.mp h1e
      have h2ne : S₂.Nonempty := by
        by_contra h2e
        rw [Finset.not_nonempty_iff_eq_empty] at h2e
        subst h2e
        simp only [Finset.sum_empty] at heq
        obtain ⟨x, hx⟩ := h1ne
        have hxpos : 0 < fibZ x := Nat.fib_pos.mpr (by omega)
        have hge : fibZ x ≤ ∑ i ∈ S₁, fibZ i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
        omega
      set m₁ := S₁.max' h1ne
      set m₂ := S₂.max' h2ne
      have hm_eq : m₁ = m₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1lt : ∑ i ∈ S₁, fibZ i < fibZ (m₁ + 1) :=
            zeck_sum_lt_fibZ_succ m₁ S₁ h₁ (fun i hi => Finset.le_max' S₁ i hi)
          have h2ge : fibZ m₂ ≤ ∑ i ∈ S₂, fibZ i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.max'_mem S₂ h2ne)
          have hmono : fibZ (m₁ + 1) ≤ fibZ m₂ := fibZ_mono (by omega)
          omega
        · have h2lt : ∑ i ∈ S₂, fibZ i < fibZ (m₂ + 1) :=
            zeck_sum_lt_fibZ_succ m₂ S₂ h₂ (fun i hi => Finset.le_max' S₂ i hi)
          have h1ge : fibZ m₁ ≤ ∑ i ∈ S₁, fibZ i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.max'_mem S₁ h1ne)
          have hmono : fibZ (m₂ + 1) ≤ fibZ m₁ := fibZ_mono (by omega)
          omega
      have hm₁_mem : m₁ ∈ S₁ := Finset.max'_mem S₁ h1ne
      have hm₂_mem : m₁ ∈ S₂ := hm_eq ▸ Finset.max'_mem S₂ h2ne
      have hS₁' : IsZeckSupport (S₁.erase m₁) :=
        ⟨fun i hi => h₁.1 i (Finset.mem_of_mem_erase hi),
         fun i hi h1 => h₁.2 i (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase h1)⟩
      have hS₂' : IsZeckSupport (S₂.erase m₁) :=
        ⟨fun i hi => h₂.1 i (Finset.mem_of_mem_erase hi),
         fun i hi h1 => h₂.2 i (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase h1)⟩
      have hsum1 : fibZ m₁ + ∑ i ∈ S₁.erase m₁, fibZ i = n := by
        rw [Finset.add_sum_erase _ _ hm₁_mem, hn]
      have hsum2 : fibZ m₁ + ∑ i ∈ S₂.erase m₁, fibZ i = n := by
        rw [Finset.add_sum_erase _ _ hm₂_mem, heq]
      have hmpos : 0 < fibZ m₁ := Nat.fib_pos.mpr (by omega)
      have heq' : S₁.erase m₁ = S₂.erase m₁ :=
        ih (n - fibZ m₁) (by omega) hS₁' hS₂' (by omega) (by omega)
      rw [← Finset.insert_erase hm₁_mem, ← Finset.insert_erase hm₂_mem, heq']

/-- Existence of a valid Zeckendorf representation for every `n : ℕ`. -/
lemma zeck_exists : ∀ n : ℕ, ∃ S : Finset ℕ, IsZeckSupport S ∧ ∑ i ∈ S, fibZ i = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨∅, ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩
    · have hex : ∃ m : ℕ, n < fibZ m := by
        refine ⟨n + 1, ?_⟩
        have hgrow : ∀ t : ℕ, t < fibZ (t + 1) := by
          intro t
          induction t with
          | zero => decide
          | succ k ihk =>
            rw [fibZ_rec]
            have : 1 ≤ fibZ k := Nat.fib_pos.mpr (by omega)
            omega
        exact hgrow n
      let m_hi := Nat.find hex
      have hm_hi_spec : n < fibZ m_hi := Nat.find_spec hex
      have hm_hi_ge2 : 2 ≤ m_hi := by
        by_contra hlt
        interval_cases m_hi
        · simp [fibZ] at hm_hi_spec; omega
        · simp [fibZ] at hm_hi_spec; omega
      set m := m_hi - 1
      have hm1 : 1 ≤ m := by omega
      have hfm_le : fibZ m ≤ n := by
        have hnot := Nat.find_min hex (show m < m_hi by omega)
        omega
      have hfm_pos : 0 < fibZ m := Nat.fib_pos.mpr (by omega)
      obtain ⟨S', hS', hS'_sum⟩ := ih (n - fibZ m) (by omega)
      have hnot_m : m ∉ S' := by
        intro hmem
        have hge : fibZ m ≤ ∑ i ∈ S', fibZ i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        have hlt_fib : n - fibZ m < fibZ m := by
          have hrec : fibZ m_hi = fibZ m + fibZ (m - 1) := by
            have h1 := fibZ_rec (m - 1)
            rw [show (m - 1) + 2 = m_hi by omega, show (m - 1) + 1 = m by omega] at h1
            exact h1
          have hmono : fibZ (m - 1) ≤ fibZ m := fibZ_mono (by omega)
          omega
        omega
      have hnot_m1 : m + 1 ∉ S' := by
        intro hmem
        have hge : fibZ (m + 1) ≤ ∑ i ∈ S', fibZ i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        rw [show m + 1 = m_hi by omega] at hge
        omega
      have hnot_m_sub1 : m - 1 ∉ S' := by
        intro hmem
        by_cases hm_eq1 : m = 1
        · have h0 : 0 ∈ S' := by rw [show 0 = m - 1 by omega]; exact hmem
          have := hS'.1 0 h0; omega
        · have hge : fibZ (m - 1) ≤ ∑ i ∈ S', fibZ i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
          have hrec : fibZ m_hi = fibZ m + fibZ (m - 1) := by
            have h1 := fibZ_rec (m - 1)
            rw [show (m - 1) + 2 = m_hi by omega, show (m - 1) + 1 = m by omega] at h1
            exact h1
          omega
      refine ⟨insert m S', ⟨?_, ?_⟩, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hm1
        · exact hS'.1 i hi'
      · intro i hi hi1
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · rcases Finset.mem_insert.mp hi1 with h1 | h1
          · omega
          · exact hnot_m1 h1
        · rcases Finset.mem_insert.mp hi1 with h1 | h1
          · have : i = m - 1 := by omega
            exact hnot_m_sub1 (this ▸ hi')
          · exact hS'.2 i hi' h1
      · rw [Finset.sum_insert hnot_m, hS'_sum]
        omega

/-- Zeckendorf sum of digits `s_Z(n)`: cardinality of the unique valid Zeckendorf representation of `n`. -/
noncomputable def sZ (n : ℕ) : ℕ := (zeck_exists n).choose.card

lemma sZ_eq_card_of_valid {n : ℕ} {S : Finset ℕ}
    (hS : IsZeckSupport S) (hsum : ∑ i ∈ S, fibZ i = n) : sZ n = S.card := by
  unfold sZ
  have hspec := (zeck_exists n).choose_spec
  rw [zeck_unique hspec.1 hS (hspec.2.trans hsum.symm)]

/-- **D12 Lemma `lem:zeck_jump` (ii, explicit `k ∈ {1, 2, 3, 4}`)**:
For every `r ≥ 4` and `k ∈ {1, 2, 3, 4}`, comparing `y₁ = 0` against `y₂ = F_{r+1}` gives
the exact alternating jump `∑_{λ=0}^k (-1)^λ C(k, λ) (s_Z(F_{r+1} + λ F_r) - s_Z(λ F_r)) = 1`. -/
theorem zeck_alternating_jump_small {r k : ℕ} (hr : 4 ≤ r) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    ∑ lam ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ lam * (Nat.choose k lam : ℤ) *
        ((sZ (fibZ (r + 1) + lam * fibZ r) : ℤ) - (sZ (lam * fibZ r) : ℤ)) = 1 := by
  have h2F : 2 * fibZ r = fibZ (r + 1) + fibZ (r - 2) := by
    have hr1 : fibZ (r + 1) = fibZ r + fibZ (r - 1) := by
      have h1 : fibZ ((r - 1) + 2) = fibZ ((r - 1) + 1) + fibZ (r - 1) := fibZ_rec (r - 1)
      rw [show (r - 1) + 2 = r + 1 by omega, show (r - 1) + 1 = r by omega] at h1
      exact h1
    have hr0 : fibZ r = fibZ (r - 1) + fibZ (r - 2) := by
      have h0 : fibZ ((r - 2) + 2) = fibZ ((r - 2) + 1) + fibZ (r - 2) := fibZ_rec (r - 2)
      rw [show (r - 2) + 2 = r by omega, show (r - 2) + 1 = r - 1 by omega] at h0
      exact h0
    omega
  have hFr2 : fibZ (r + 2) = fibZ (r + 1) + fibZ r := fibZ_rec r
  have hFr3 : fibZ (r + 3) = fibZ (r + 2) + fibZ (r + 1) := fibZ_rec (r + 1)
  have hd0 : (sZ (fibZ (r + 1)) : ℤ) - (sZ 0 : ℤ) = 1 := by
    have h1 : sZ (fibZ (r + 1)) = ({r + 1} : Finset ℕ).card :=
      sZ_eq_card_of_valid ⟨by simp, by simp⟩ (by simp)
    have h0 : sZ 0 = (∅ : Finset ℕ).card :=
      sZ_eq_card_of_valid ⟨by simp, by simp⟩ (by simp)
    rw [h1, h0]; simp
  have hd1 : (sZ (fibZ (r + 1) + fibZ r) : ℤ) - (sZ (fibZ r) : ℤ) = 0 := by
    have h1 : sZ (fibZ (r + 1) + fibZ r) = ({r + 2} : Finset ℕ).card :=
      sZ_eq_card_of_valid ⟨by simp, by simp⟩ (by simp [hFr2])
    have h0 : sZ (fibZ r) = ({r} : Finset ℕ).card :=
      sZ_eq_card_of_valid ⟨by simp; omega, by simp⟩ (by simp)
    rw [h1, h0]; simp
  have hd2 : (sZ (fibZ (r + 1) + 2 * fibZ r) : ℤ) - (sZ (2 * fibZ r) : ℤ) = 0 := by
    have h1 : sZ (fibZ (r + 1) + 2 * fibZ r) = ({r + 2, r} : Finset ℕ).card := by
      refine sZ_eq_card_of_valid ⟨?_, ?_⟩ ?_
      · intro i hi; simp at hi; omega
      · intro i hi; simp at hi ⊢; omega
      · rw [Finset.sum_pair (by omega : r + 2 ≠ r)]; omega
    have h0 : sZ (2 * fibZ r) = ({r + 1, r - 2} : Finset ℕ).card := by
      refine sZ_eq_card_of_valid ⟨?_, ?_⟩ ?_
      · intro i hi; simp at hi; omega
      · intro i hi; simp at hi ⊢; omega
      · rw [Finset.sum_pair (by omega : r + 1 ≠ r - 2)]; omega
    rw [h1, h0, Finset.card_pair (by omega), Finset.card_pair (by omega)]; simp
  have hd3 : (sZ (fibZ (r + 1) + 3 * fibZ r) : ℤ) - (sZ (3 * fibZ r) : ℤ) = 0 := by
    have h1 : sZ (fibZ (r + 1) + 3 * fibZ r) = ({r + 3, r - 2} : Finset ℕ).card := by
      refine sZ_eq_card_of_valid ⟨?_, ?_⟩ ?_
      · intro i hi; simp at hi; omega
      · intro i hi; simp at hi ⊢; omega
      · rw [Finset.sum_pair (by omega : r + 3 ≠ r - 2)]; omega
    have h0 : sZ (3 * fibZ r) = ({r + 2, r - 2} : Finset ℕ).card := by
      refine sZ_eq_card_of_valid ⟨?_, ?_⟩ ?_
      · intro i hi; simp at hi; omega
      · intro i hi; simp at hi ⊢; omega
      · rw [Finset.sum_pair (by omega : r + 2 ≠ r - 2)]; omega
    rw [h1, h0, Finset.card_pair (by omega), Finset.card_pair (by omega)]; simp
  have hd4 : (sZ (fibZ (r + 1) + 4 * fibZ r) : ℤ) - (sZ (4 * fibZ r) : ℤ) = 0 := by
    have h1 : sZ (fibZ (r + 1) + 4 * fibZ r) = ({r + 3, r, r - 2} : Finset ℕ).card := by
      refine sZ_eq_card_of_valid ⟨?_, ?_⟩ ?_
      · intro i hi; simp at hi; omega
      · intro i hi; simp at hi ⊢; omega
      · rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : r ≠ r - 2)]; omega
    have h0 : sZ (4 * fibZ r) = ({r + 2, r, r - 2} : Finset ℕ).card := by
      refine sZ_eq_card_of_valid ⟨?_, ?_⟩ ?_
      · intro i hi; simp at hi; omega
      · intro i hi; simp at hi ⊢; omega
      · rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : r ≠ r - 2)]; omega
    have hc1 : ({r + 3, r, r - 2} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
    have hc0 : ({r + 2, r, r - 2} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
    rw [h1, h0, hc1, hc0]; simp
  interval_cases k
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, add_zero, one_mul,
      hd0, hd1]; norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, add_zero, one_mul,
      hd0, hd1, hd2]; norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, add_zero, one_mul,
      hd0, hd1, hd2, hd3]; norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, add_zero, one_mul,
      hd0, hd1, hd2, hd3, hd4]; norm_num

/-! ## Axiom audit -/

#print axioms carry_isolation_pairing
#print axioms cyclic_gowers_sum_of_digits
#print axioms cyclic_gowers_sum_of_digits_root
#print axioms poly_jump_kth_diff
#print axioms zeck_unique
#print axioms zeck_alternating_jump_small

end DigitSums.D12GowersElem
