import Mathlib
import DigitSums.Obstructions

/-!
# Paper I, Theorem `thm:floor`: an obstruction in base 10

Paper: `papers/paper-I-three-summands/digit_sums_three_primes.tex`, Theorem `thm:floor`
(Section `sec:floor`).

Let `ϱ = 10^{1/4.5}` and `θ₀ = ϱ^{-1} + ϱ^{-2} + ϱ^{-8}`, and let `𝓜` be the set of primes `p`
with `s₁₀(p) = ⌊4.5 log₁₀ p⌋`. For `K ≡ 1 (mod 3)`, no integer `n ≡ 7 (mod 9)` with
`θ₀ ϱ^K ≤ n ≤ ϱ^K + 85` is a sum of three primes of `𝓜` (`theorem_floor`). Also: the least
element of `𝓜` is `43` (`InM10_ge`, `InM10_43`), and `3 ∤ s₁₀(p)` for `p ∈ 𝓜`. The second sentence
of the theorem, that the odd `n` that are not such sums have positive lower density, is
`theorem_floor_density`: at least `c X` of them lie in `[1, X]` for all large `X`, with
`c = (1 - θ₀)/(36 ϱ³)` (the paper's constant is twice this; only positivity is claimed).

The proof is the paper's: `k = ⌊4.5 log₁₀ p⌋` means `ϱ^k ≤ p < ϱ^{k+1}`, i.e. (raising to the
ninth power, `ϱ⁹ = 100`) `10^{2k} ≤ p⁹ < 10^{2k+2}`; `s₁₀(p) ≡ p (mod 9)`; and an inequality
for `x = ϱ^{-1}` (`sum_pow_le_theta`), which uses only `0 < x` and `x³ + x ≤ 1`.
-/

namespace DigitSums

open Real

/-- The decimal digit sum. -/
def s10 (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-- `ϱ = 10^{1/4.5}`. -/
noncomputable def rho10 : ℝ := (10 : ℝ) ^ ((1 : ℝ) / 4.5)

/-- `θ₀ = ϱ^{-1} + ϱ^{-2} + ϱ^{-8}`. -/
noncomputable def theta10 : ℝ := rho10⁻¹ + rho10⁻¹ ^ 2 + rho10⁻¹ ^ 8

/-- `p ∈ 𝓜`: `p` is prime and `s₁₀(p) = ⌊4.5 log₁₀ p⌋`. -/
def InM10 (p : ℕ) : Prop := p.Prime ∧ s10 p = ⌊(4.5 : ℝ) * Real.logb 10 p⌋₊

theorem rho10_pos : 0 < rho10 := Real.rpow_pos_of_pos (by norm_num) _

theorem one_lt_rho10 : 1 < rho10 := Real.one_lt_rpow (by norm_num) (by norm_num)

theorem rho10_pow (k : ℕ) : rho10 ^ k = (10 : ℝ) ^ ((k : ℝ) / 4.5) := by
  unfold rho10
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

theorem rho10_pow_nine : rho10 ^ 9 = 100 := by
  rw [rho10_pow, show ((9 : ℕ) : ℝ) / 4.5 = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num

/-- `k = ⌊4.5 log₁₀ p⌋` gives `ϱ^k ≤ p < ϱ^{k+1}`. -/
theorem floor_bounds {p : ℕ} (hp : 1 ≤ p) :
    rho10 ^ (⌊(4.5 : ℝ) * Real.logb 10 p⌋₊) ≤ p ∧
      (p : ℝ) < rho10 ^ (⌊(4.5 : ℝ) * Real.logb 10 p⌋₊ + 1) := by
  set x := (4.5 : ℝ) * Real.logb 10 p
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hx0 : 0 ≤ x := by
    have := Real.logb_nonneg (b := 10) (by norm_num) hpR
    positivity
  set k := ⌊x⌋₊
  have h1 : (k : ℝ) ≤ x := Nat.floor_le hx0
  have h2 : x < k + 1 := Nat.lt_floor_add_one x
  rw [rho10_pow, rho10_pow]
  constructor
  · rw [← Real.le_logb_iff_rpow_le (by norm_num) (by linarith), div_le_iff₀ (by norm_num)]
    simp only [x] at h1; linarith
  · rw [← Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)]
    push_cast
    rw [lt_div_iff₀ (by norm_num)]
    simp only [x] at h2; linarith

/-- The same in integers: `10^{2k} ≤ p⁹ < 10^{2k+2}`. -/
theorem floor_pow_bounds {p : ℕ} (hp : 1 ≤ p) :
    10 ^ (2 * ⌊(4.5 : ℝ) * Real.logb 10 p⌋₊) ≤ p ^ 9 ∧
      p ^ 9 < 10 ^ (2 * ⌊(4.5 : ℝ) * Real.logb 10 p⌋₊ + 2) := by
  set k := ⌊(4.5 : ℝ) * Real.logb 10 p⌋₊
  obtain ⟨h1, h2⟩ := floor_bounds hp
  have hr0 := rho10_pos
  have e1 : (rho10 ^ k) ^ 9 = (10 : ℝ) ^ (2 * k) := by
    rw [← pow_mul, mul_comm, pow_mul, rho10_pow_nine]; norm_num [pow_mul]
  have e2 : (rho10 ^ (k + 1)) ^ 9 = (10 : ℝ) ^ (2 * k + 2) := by
    rw [← pow_mul, mul_comm, pow_mul, rho10_pow_nine]
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]; norm_num
  constructor
  · have : (rho10 ^ k) ^ 9 ≤ (p : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) h1 9
    rw [e1] at this; exact_mod_cast this
  · have : (p : ℝ) ^ 9 < (rho10 ^ (k + 1)) ^ 9 :=
      pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
    rw [e2] at this; exact_mod_cast this

theorem small_primes_not_in_M :
    ∀ p < 43, p.Prime → ¬ (10 ^ (2 * s10 p) ≤ p ^ 9 ∧ p ^ 9 < 10 ^ (2 * s10 p + 2)) := by
  intro p hp
  unfold s10
  interval_cases p <;> norm_num

/-- The least element of `𝓜` is at least `43`. -/
theorem InM10_ge {p : ℕ} (h : InM10 p) : 43 ≤ p := by
  by_contra hlt
  push Not at hlt
  have hb := floor_pow_bounds (p := p) h.1.one_lt.le
  rw [← h.2] at hb
  exact small_primes_not_in_M p hlt h.1 hb

/-- `43 ∈ 𝓜`. -/
theorem InM10_43 : InM10 43 := by
  refine ⟨by norm_num, ?_⟩
  have hb := floor_bounds (p := 43) (by norm_num)
  set k := ⌊(4.5 : ℝ) * Real.logb 10 (43 : ℕ)⌋₊ with hk
  have hpb := floor_pow_bounds (p := 43) (by norm_num)
  rw [← hk] at hpb
  have hk7 : k = 7 := by
    obtain ⟨h1, h2⟩ := hpb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : 10 ^ (2 * k + 2) ≤ 10 ^ (2 * 7) := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h2 this; omega
    · have : 10 ^ (2 * 8) ≤ 10 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h1 this; omega
  rw [hk7]; unfold s10; norm_num

/-- `3 ∤ s₁₀(p)` for `p ∈ 𝓜`. -/
theorem three_not_dvd_s10 {p : ℕ} (h : InM10 p) : ¬ 3 ∣ s10 p := by
  intro h3
  have hmod := Nat.modEq_three_digits_sum p
  have : 3 ∣ p := (Nat.modEq_zero_iff_dvd.1 (hmod.trans (Nat.modEq_zero_iff_dvd.2 h3)))
  have hp3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h.1).1 this
  have := InM10_ge h
  omega

/-- `sum_pow_le_theta` when `h₁ ≡ 2` and `h₂ ≡ h₃ ≡ 0 (mod 3)`. -/
theorem sum_pow_le_theta_ordered {x : ℝ} (hx0 : 0 < x) (hx3 : x ^ 3 + x ≤ 1) {h₁ h₂ h₃ : ℕ}
    (h1 : h₁ % 3 = 2) (h2 : h₂ % 3 = 0) (h3 : h₃ % 3 = 0) (h20 : 1 ≤ h₂) (h30 : 1 ≤ h₃)
    (hs : (h₁ + h₂ + h₃) % 9 = 5) :
    x ^ (h₁ - 1) + x ^ (h₂ - 1) + x ^ (h₃ - 1) ≤ x + x ^ 2 + x ^ 8 := by
  have hx1 : x ≤ 1 := by have : 0 < x ^ 3 := by positivity
                         linarith
  have hpow : ∀ m n : ℕ, m ≤ n → x ^ n ≤ x ^ m := fun m n h => pow_le_pow_of_le_one hx0.le hx1 h
  have hx8 : 0 ≤ x ^ 8 := by positivity
  have hamgm : 2 * x ^ 5 ≤ x ^ 2 + x ^ 8 := by nlinarith [sq_nonneg (x - x ^ 4)]
  rcases (by omega : h₁ = 2 ∨ 5 ≤ h₁) with rfl | h15
  · have hb2 := hpow 2 (h₂ - 1) (by omega)
    have hb3 := hpow 2 (h₃ - 1) (by omega)
    rcases (by omega : h₂ = 3 ∨ h₃ = 3 ∨ (6 ≤ h₂ ∧ 6 ≤ h₃)) with e | e | ⟨e2, e3⟩
    · subst e
      have := hpow 8 (h₃ - 1) (by omega)
      norm_num; linarith
    · subst e
      have := hpow 8 (h₂ - 1) (by omega)
      norm_num; linarith
    · have := hpow 5 (h₂ - 1) (by omega)
      have := hpow 5 (h₃ - 1) (by omega)
      norm_num; linarith
  · have hb1 := hpow 4 (h₁ - 1) (by omega)
    have hb2 := hpow 2 (h₂ - 1) (by omega)
    have hb3 := hpow 2 (h₃ - 1) (by omega)
    have : x ^ 4 + x ^ 2 ≤ x := by nlinarith
    linarith

/-- The inequality behind the proof: for `0 < x` with `x³ + x ≤ 1` and integers `h_i ≥ 1` with
`h_i ≢ 1 (mod 3)` and `h₁ + h₂ + h₃ ≡ 5 (mod 9)`, `∑ x^{h_i - 1} ≤ x + x² + x⁸`. -/
theorem sum_pow_le_theta {x : ℝ} (hx0 : 0 < x) (hx3 : x ^ 3 + x ≤ 1) {h₁ h₂ h₃ : ℕ}
    (h10 : 1 ≤ h₁) (h20 : 1 ≤ h₂) (h30 : 1 ≤ h₃) (hm1 : h₁ % 3 ≠ 1) (hm2 : h₂ % 3 ≠ 1)
    (hm3 : h₃ % 3 ≠ 1) (hs : (h₁ + h₂ + h₃) % 9 = 5) :
    x ^ (h₁ - 1) + x ^ (h₂ - 1) + x ^ (h₃ - 1) ≤ x + x ^ 2 + x ^ 8 := by
  rcases (by omega : (h₁ % 3 = 2 ∧ h₂ % 3 = 0 ∧ h₃ % 3 = 0) ∨
      (h₂ % 3 = 2 ∧ h₁ % 3 = 0 ∧ h₃ % 3 = 0) ∨ (h₃ % 3 = 2 ∧ h₁ % 3 = 0 ∧ h₂ % 3 = 0))
    with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact sum_pow_le_theta_ordered hx0 hx3 a b c h20 h30 hs
  · have := sum_pow_le_theta_ordered hx0 hx3 a b c h10 h30 (by omega)
    linarith
  · have := sum_pow_le_theta_ordered hx0 hx3 a b c h10 h20 (by omega)
    linarith

theorem inv_rho10_bounds : 0 < rho10⁻¹ ∧ rho10⁻¹ ^ 3 + rho10⁻¹ ≤ 1 := by
  set x := rho10⁻¹
  have hx0 : 0 < x := inv_pos.2 rho10_pos
  have hx9 : x ^ 9 = 1 / 100 := by simp only [x]; rw [inv_pow, rho10_pow_nine]; norm_num
  have hx68 : x < 0.68 := by
    by_contra h
    push Not at h
    have : (0.68 : ℝ) ^ 9 ≤ x ^ 9 := pow_le_pow_left₀ (by norm_num) h 9
    rw [hx9] at this; norm_num at this
  refine ⟨hx0, ?_⟩
  have : x ^ 3 ≤ 0.68 ^ 3 := pow_le_pow_left₀ hx0.le hx68.le 3
  norm_num at this ⊢; linarith

/-- **Theorem `thm:floor`** (Paper I), first sentence: let `K ≡ 1 (mod 3)`. No integer
`n ≡ 7 (mod 9)` with `θ₀ ϱ^K ≤ n ≤ ϱ^K + 85` is a sum of three primes `p` with
`s₁₀(p) = ⌊4.5 log₁₀ p⌋`. -/
theorem theorem_floor {K n : ℕ} (hK : K % 3 = 1) (hn : n % 9 = 7)
    (hlow : theta10 * rho10 ^ K ≤ n) (hupp : (n : ℝ) ≤ rho10 ^ K + 85) :
    ¬ ∃ p₁ p₂ p₃, InM10 p₁ ∧ InM10 p₂ ∧ InM10 p₃ ∧ n = p₁ + p₂ + p₃ := by
  rintro ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, rfl⟩
  have g1 := InM10_ge hp₁
  have g2 := InM10_ge hp₂
  have g3 := InM10_ge hp₃
  have hr1 := one_lt_rho10
  have hr0 := rho10_pos
  -- every `p_i < ϱ^K`
  have hsmall : ∀ p q r : ℕ, 43 ≤ q → 43 ≤ r → ((p + q + r : ℕ) : ℝ) ≤ rho10 ^ K + 85 →
      (p : ℝ) < rho10 ^ K := by
    intro p q r hq hr h
    by_contra hge
    push Not at hge
    push_cast at h
    have : (86 : ℝ) ≤ q + r := by
      have : (86 : ℕ) ≤ q + r := by omega
      exact_mod_cast this
    linarith
  have hlt1 := hsmall p₁ p₂ p₃ g2 g3 hupp
  have hlt2 := hsmall p₂ p₁ p₃ g1 g3 (by push_cast at hupp ⊢; linarith)
  have hlt3 := hsmall p₃ p₁ p₂ g1 g2 (by push_cast at hupp ⊢; linarith)
  -- the digit sums `k_i < K`, and `p_i < ϱ^K x^{h_i - 1}`
  have hk : ∀ p : ℕ, InM10 p → (p : ℝ) < rho10 ^ K →
      s10 p < K ∧ (p : ℝ) < rho10 ^ K * rho10⁻¹ ^ (K - s10 p - 1) := by
    intro p hp hpK
    obtain ⟨b1, b2⟩ := floor_bounds (p := p) hp.1.one_lt.le
    rw [← hp.2] at b1 b2
    have hkK : s10 p < K := by
      by_contra h
      push Not at h
      have : rho10 ^ K ≤ rho10 ^ s10 p := pow_le_pow_right₀ hr1.le h
      linarith
    refine ⟨hkK, ?_⟩
    have e : rho10 ^ K * rho10⁻¹ ^ (K - s10 p - 1) = rho10 ^ (s10 p + 1) := by
      set m := K - s10 p - 1
      rw [show rho10 ^ K = rho10 ^ (s10 p + 1) * rho10 ^ m by rw [← pow_add]; congr 1; omega,
        mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0.ne', one_pow, mul_one]
    rw [e]; exact b2
  obtain ⟨k1, q1⟩ := hk p₁ hp₁ hlt1
  obtain ⟨k2, q2⟩ := hk p₂ hp₂ hlt2
  obtain ⟨k3, q3⟩ := hk p₃ hp₃ hlt3
  -- the congruences
  have m1 := three_not_dvd_s10 hp₁
  have m2 := three_not_dvd_s10 hp₂
  have m3 := three_not_dvd_s10 hp₃
  have hsum : (s10 p₁ + s10 p₂ + s10 p₃) % 9 = 7 := by
    have h1 := Nat.modEq_nine_digits_sum p₁
    have h2 := Nat.modEq_nine_digits_sum p₂
    have h3 := Nat.modEq_nine_digits_sum p₃
    have := ((h1.add h2).add h3).symm
    unfold Nat.ModEq at this
    unfold s10
    omega
  obtain ⟨hx0, hx3⟩ := inv_rho10_bounds
  have hineq := sum_pow_le_theta (x := rho10⁻¹) hx0 hx3 (h₁ := K - s10 p₁) (h₂ := K - s10 p₂)
    (h₃ := K - s10 p₃) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have hθ : theta10 = rho10⁻¹ + rho10⁻¹ ^ 2 + rho10⁻¹ ^ 8 := rfl
  have hK0 : 0 < rho10 ^ K := pow_pos hr0 K
  have : ((p₁ + p₂ + p₃ : ℕ) : ℝ) < theta10 * rho10 ^ K := by
    push_cast
    calc (p₁ : ℝ) + p₂ + p₃ < rho10 ^ K * rho10⁻¹ ^ (K - s10 p₁ - 1) +
          rho10 ^ K * rho10⁻¹ ^ (K - s10 p₂ - 1) + rho10 ^ K * rho10⁻¹ ^ (K - s10 p₃ - 1) := by
          linarith
      _ = rho10 ^ K * (rho10⁻¹ ^ (K - s10 p₁ - 1) + rho10⁻¹ ^ (K - s10 p₂ - 1) +
          rho10⁻¹ ^ (K - s10 p₃ - 1)) := by ring
      _ ≤ rho10 ^ K * theta10 := by rw [hθ]; exact mul_le_mul_of_nonneg_left hineq hK0.le
      _ = theta10 * rho10 ^ K := by ring
  linarith

/-! ### The density of the exceptions -/

theorem inv_rho10_lt : rho10⁻¹ < 0.6 := by
  set x := rho10⁻¹
  have hx0 : 0 < x := inv_pos.2 rho10_pos
  have hx9 : x ^ 9 = 1 / 100 := by simp only [x]; rw [inv_pow, rho10_pow_nine]; norm_num
  by_contra h
  push Not at h
  have : (0.6 : ℝ) ^ 9 ≤ x ^ 9 := pow_le_pow_left₀ (by norm_num) h 9
  rw [hx9] at this; norm_num at this

theorem theta10_lt_one : theta10 < 1 := by
  have hx0 : 0 < rho10⁻¹ := inv_pos.2 rho10_pos
  have hx := inv_rho10_lt
  have h2 : rho10⁻¹ ^ 2 ≤ 0.6 ^ 2 := pow_le_pow_left₀ hx0.le hx.le 2
  have h8 : rho10⁻¹ ^ 8 ≤ 0.6 ^ 8 := pow_le_pow_left₀ hx0.le hx.le 8
  unfold theta10
  norm_num at h2 h8 ⊢
  linarith

theorem rho10_cube_ge : 4 ≤ rho10 ^ 3 := by
  have h : (4 : ℝ) ^ 3 ≤ (rho10 ^ 3) ^ 3 := by
    rw [← pow_mul, show 3 * 3 = 9 by norm_num, rho10_pow_nine]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by have := rho10_pos; positivity) h

/-- At least `⌊(B - A)/18⌋` integers `n ≡ 7 (mod 18)` lie in `[A, B]` (for `A ≥ 7`). -/
theorem count_seven_mod_eighteen {A B : ℝ} (hA : 7 ≤ A) (hAB : A ≤ B) :
    ∃ S : Finset ℕ, (⌊(B - A) / 18⌋₊ : ℝ) ≤ S.card ∧
      ∀ n ∈ S, n % 18 = 7 ∧ A ≤ n ∧ (n : ℝ) ≤ B := by
  set j₀ := ⌈(A - 7) / 18⌉₊
  set m := ⌊(B - A) / 18⌋₊
  refine ⟨(Finset.range m).image (fun i => 18 * (j₀ + i) + 7), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => by omega),
      Finset.card_range]
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hn
    rw [Finset.mem_range] at hi
    have hj1 : (A - 7) / 18 ≤ j₀ := Nat.le_ceil _
    have hj2 : (j₀ : ℝ) < (A - 7) / 18 + 1 := Nat.ceil_lt_add_one (by linarith)
    have hm : (m : ℝ) ≤ (B - A) / 18 := Nat.floor_le (by linarith)
    have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
    refine ⟨by omega, ?_, ?_⟩
    · push_cast; have : (0 : ℝ) ≤ i := by positivity
      linarith
    · push_cast; linarith

open Classical in
/-- **Theorem `thm:floor`** (Paper I), second sentence: the set of odd `n` that are not sums of
three primes `p` with `s₁₀(p) = ⌊4.5 log₁₀ p⌋` has positive lower density: there are `c > 0` and
`X₀` with at least `c X` such `n` in `[1, X]` for every `X ≥ X₀`. -/
theorem theorem_floor_density : ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * X ≤ ((Finset.Icc 1 X).filter (fun n => Odd n ∧
      ¬ ∃ p₁ p₂ p₃, InM10 p₁ ∧ InM10 p₂ ∧ InM10 p₃ ∧ n = p₁ + p₂ + p₃)).card := by
  have hr0 := rho10_pos
  have hr1 := one_lt_rho10
  have hθ := theta10_lt_one
  have hθ0 : 0 < theta10 := by
    unfold theta10; have : 0 < rho10⁻¹ := inv_pos.2 hr0; positivity
  have h3 := rho10_cube_ge
  set c := (1 - theta10) / (36 * rho10 ^ 3) with hc
  have hc0 : 0 < c := by rw [hc]; apply div_pos (by linarith); positivity
  refine ⟨c, hc0, ⌈2 / c⌉₊ + ⌈rho10⌉₊ + 7, fun X hX => ?_⟩
  have hXc : 2 / c ≤ X := by
    have := Nat.le_ceil (2 / c)
    have : ((⌈2 / c⌉₊ + ⌈rho10⌉₊ + 7 : ℕ) : ℝ) ≤ X := by exact_mod_cast hX
    push_cast at this
    have : (0 : ℝ) ≤ ⌈rho10⌉₊ := by positivity
    linarith
  have hXr : rho10 ^ 1 ≤ X := by
    have := Nat.le_ceil rho10
    have : ((⌈2 / c⌉₊ + ⌈rho10⌉₊ + 7 : ℕ) : ℝ) ≤ X := by exact_mod_cast hX
    push_cast at this
    have : (0 : ℝ) ≤ ⌈2 / c⌉₊ := by positivity
    rw [pow_one]; linarith
  -- the largest `j ≤ X` with `ϱ^{3j+1} ≤ X`
  set j := Nat.findGreatest (fun j => rho10 ^ (3 * j + 1) ≤ X) X with hjdef
  have hj : rho10 ^ (3 * j + 1) ≤ X :=
    Nat.findGreatest_spec (P := fun j => rho10 ^ (3 * j + 1) ≤ X) (Nat.zero_le X)
      (by simpa using hXr)
  have hjX : j ≤ X := Nat.findGreatest_le X
  have hnext : (X : ℝ) < rho10 ^ (3 * (j + 1) + 1) := by
    by_cases hj1 : j + 1 ≤ X
    · have := Nat.findGreatest_is_greatest (P := fun j => rho10 ^ (3 * j + 1) ≤ X)
        (Nat.lt_succ_self j) hj1
      push Not at this; exact this
    · have hjX' : j = X := by omega
      have h4 : (4 : ℝ) ^ (X + 1) ≤ rho10 ^ (3 * (j + 1) + 1) := by
        calc (4 : ℝ) ^ (X + 1) ≤ (rho10 ^ 3) ^ (X + 1) := pow_le_pow_left₀ (by norm_num) h3 _
          _ = rho10 ^ (3 * (X + 1)) := by rw [← pow_mul]
          _ ≤ rho10 ^ (3 * (j + 1) + 1) := pow_le_pow_right₀ hr1.le (by omega)
      have : (X : ℝ) < 4 ^ (X + 1) := by
        have : X < 4 ^ (X + 1) := by
          calc X < X + 1 := Nat.lt_succ_self X
            _ < 4 ^ (X + 1) := Nat.lt_pow_self (by norm_num)
        exact_mod_cast this
      linarith
  set K := 3 * j + 1
  have hKX : (X : ℝ) < rho10 ^ K * rho10 ^ 3 := by
    rw [← pow_add]; convert hnext using 2
  have hK0 : 0 < rho10 ^ K := pow_pos hr0 K
  -- the integers `n ≡ 7 (mod 18)` in `[θ₀ ϱ^K, ϱ^K]`
  have hA7 : 7 ≤ theta10 * rho10 ^ K ∨ theta10 * rho10 ^ K < 7 := le_or_gt _ _
  set A := max 7 (theta10 * rho10 ^ K)
  have hAB : A ≤ rho10 ^ K ∨ rho10 ^ K < A := le_or_gt _ _
  rcases hAB with hAB | hAB
  · obtain ⟨S, hS, hSmem⟩ := count_seven_mod_eighteen (le_max_left _ _) hAB
    have hsub : S ⊆ (Finset.Icc 1 X).filter (fun n => Odd n ∧
        ¬ ∃ p₁ p₂ p₃, InM10 p₁ ∧ InM10 p₂ ∧ InM10 p₃ ∧ n = p₁ + p₂ + p₃) := by
      intro n hn
      obtain ⟨h7, hA, hB⟩ := hSmem n hn
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hnX : (n : ℝ) ≤ X := hB.trans hj
      refine ⟨⟨by omega, by exact_mod_cast hnX⟩, ⟨n / 2, by omega⟩, ?_⟩
      exact theorem_floor (K := K) (by omega) (by omega)
        ((le_max_right _ _).trans hA) (by linarith)
    have hcard : (S.card : ℝ) ≤ ((Finset.Icc 1 X).filter (fun n => Odd n ∧
        ¬ ∃ p₁ p₂ p₃, InM10 p₁ ∧ InM10 p₂ ∧ InM10 p₃ ∧ n = p₁ + p₂ + p₃)).card := by
      exact_mod_cast Finset.card_le_card hsub
    refine le_trans ?_ (hS.trans hcard)
    -- `⌊(ϱ^K - A)/18⌋ ≥ c X`
    have hfl : (rho10 ^ K - A) / 18 - 1 < ⌊(rho10 ^ K - A) / 18⌋₊ := by
      have := Nat.lt_floor_add_one ((rho10 ^ K - A) / 18); linarith
    have hAle : A ≤ theta10 * rho10 ^ K + 7 := by
      simp only [A]; rcases le_total 7 (theta10 * rho10 ^ K) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; nlinarith
    have hcX : c * X ≤ (1 - theta10) * rho10 ^ K / 36 := by
      rw [hc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 - theta10) * (X : ℝ) ≤ (1 - theta10) * (rho10 ^ K * rho10 ^ 3) :=
        mul_le_mul_of_nonneg_left hKX.le (by linarith)
      nlinarith
    have hcX1 : 2 ≤ c * X := by
      have := (div_le_iff₀ hc0).1 hXc; linarith
    change (c * X : ℝ) ≤ (⌊(rho10 ^ K - A) / 18⌋₊ : ℝ)
    linarith
  · -- impossible for large `X`: either `ϱ^K < 7` or `ϱ^K < θ₀ ϱ^K`
    exfalso
    have hA' : rho10 ^ K < 7 ∨ rho10 ^ K < theta10 * rho10 ^ K := by
      simp only [A] at hAB
      rcases le_total 7 (theta10 * rho10 ^ K) with h | h
      · rw [max_eq_right h] at hAB; exact Or.inr hAB
      · rw [max_eq_left h] at hAB; exact Or.inl hAB
    rcases hA' with h | h
    · -- `X < 7 ϱ³`, but `X ≥ 2/c = 72 ϱ³/(1 - θ₀) ≥ 72 ϱ³`
      have h1c : 72 * rho10 ^ 3 ≤ 2 / c := by
        rw [hc, div_div_eq_mul_div, le_div_iff₀ (by linarith)]
        have : 0 < 36 * rho10 ^ 3 := by positivity
        nlinarith
      have : (X : ℝ) < 7 * rho10 ^ 3 := by
        have : rho10 ^ K * rho10 ^ 3 < 7 * rho10 ^ 3 :=
          mul_lt_mul_of_pos_right h (by positivity)
        linarith
      have : (0 : ℝ) < rho10 ^ 3 := by positivity
      linarith
    · nlinarith

end DigitSums

#print axioms DigitSums.theorem_floor_density
