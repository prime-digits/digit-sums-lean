import DigitSums.UstarDefs
import DigitSums.ClassicalIneq
import DigitSums.FewRunsFourier

/-!
# Theorem U* (MU26), packages W2, W3, W5, W6: the tools of Part P1

Source: `notes/goldbach-inventions-2026-11-24/paper3-uniform/note/sections/P1.tex`
(Lemmas `P1:LE`, `P1:L3`, `P1:L6`, `P1:L-parseval`, `P1:L-gamma`, `P1:L7`, inequality
`P1:geom`) and `P4a.tex` (the counting facts (Cnt1), (Cnt2)). Only `q = 2`.

* W2 (elementary): `harmonic_Ioc_le_log` (telescoping), `E1_harmonic_dyadic`, `E2_harmonic`,
  `E4_periodic_sum`, `E5_*`, `E6_gcd_sum`, `tau_two_pow`, `geom_sum_le` ((20)),
  `Cnt1_card_dyad`, `Cnt2_periodic_sum`.
* W3 (orthogonality): `orth_range`, `sum_norm_dft_sq`, `parseval` ((25)), `parseval_unimodular`,
  `gamma_le_half` ((26)) and `gamma_le_real` (its real-argument form).
* W5: `L7_general`, `L7_dyadic` (b), `L7_MR15` (a); `vdc_note` (Lemma `P1:L3`, integer
  support), `vdc_real_support` (real interval of length `L`, factor `(L + kR)/R`) and
  `vdc_real_support_abs` (`|Σ|` in place of `Re Σ`), all from `DigitSums.ClassicalIneq.vdc_step`
  via `fejerCorr_re_eq`.
* Also: `vaaler2D_step`, the algebraic content of Lemma `P1:L2` (given the 1-D inequality).
* W6: `large_sieve_LS`, the form (LS) of Part P3, but with the constant `U - 1 + 2Q²` (the
  project's `large_sieve_farey`) in place of the note's `U + Q²`.

Not here: (E3) and Lemmas `P1:L4`, `P1:L5` (package W4); Vaaler (`P1:L1`, `P1:L2`).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.UstarTools

open Finset Real DigitSums DigitSums.UstarDefs ComplexConjugate

/-! ## W2. Elementary facts -/

/-! ### Harmonic sums -/

theorem Icc_one_eq_Ioc_zero (n : ℕ) : Icc 1 n = Ioc 0 n := by ext x; simp only [mem_Icc, mem_Ioc]; omega

theorem Ico_int_single (b : ℤ) : Ico b (b + 1) = {b} := by
  ext x; simp only [mem_Ico, mem_singleton]; omega

theorem sum_Ico_consec_int {M : Type*} [AddCommMonoid M] (f : ℤ → M) {a b c : ℤ} (hab : a ≤ b)
    (hbc : b ≤ c) : ∑ i ∈ Ico a b, f i + ∑ i ∈ Ico b c, f i = ∑ i ∈ Ico a c, f i := by
  rw [← sum_union (Ico_disjoint_Ico_consecutive a b c), Ico_union_Ico_eq_Ico hab hbc]

/-- `1/(b+1) ≤ log(b+1) - log b` for `b ≥ 1`. -/
theorem inv_succ_le_log_sub {b : ℕ} (hb : 1 ≤ b) :
    1 / ((b + 1 : ℕ) : ℝ) ≤ Real.log ((b + 1 : ℕ) : ℝ) - Real.log b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hb1 : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hb' hb1)
  rw [Real.log_div hb'.ne' hb1.ne'] at h
  have : (b : ℝ) / ((b + 1 : ℕ) : ℝ) - 1 = -(1 / ((b + 1 : ℕ) : ℝ)) := by
    field_simp; push_cast; ring
  linarith

/-- Telescoping: `Σ_{a < m ≤ b} 1/m ≤ log b - log a` for `1 ≤ a ≤ b`. -/
theorem harmonic_Ioc_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ Ioc a b, 1 / (m : ℝ) ≤ Real.log b - Real.log a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ioc_succ_top hab]
    have := inv_succ_le_log_sub (le_trans ha hab)
    push_cast at this ⊢
    linarith

/-- The integers `m` with `X/2 < m ≤ X`. -/
noncomputable def dyad (X : ℝ) : Finset ℕ := Ioc ⌊X / 2⌋₊ ⌊X⌋₊

theorem mem_dyad {X : ℝ} (hX : 0 ≤ X) (m : ℕ) : m ∈ dyad X ↔ X / 2 < m ∧ (m : ℝ) ≤ X := by
  unfold dyad
  rw [mem_Ioc, Nat.floor_lt (by linarith), Nat.le_floor_iff hX]

/-- **(E1)** For real `X > 0`, `Σ_{X/2 < m ≤ X} 1/m ≤ 1 + log 2`.
Paper: MU26 Part P1, Lemma `P1:LE` (E1), `q = 2`. Fully covered. -/
theorem E1_harmonic_dyadic {X : ℝ} (hX : 0 < X) :
    ∑ m ∈ dyad X, 1 / (m : ℝ) ≤ 1 + Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold dyad
  set a := ⌊X / 2⌋₊
  set n := ⌊X⌋₊
  by_cases hna : n ≤ a
  · rw [Ioc_eq_empty (by omega), sum_empty]; linarith
  push Not at hna
  rw [← sum_Ioc_consecutive _ (Nat.le_succ a) hna, Nat.Ioc_succ_singleton, sum_singleton]
  have ha1 : (X / 2) < ((a + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hnX : (n : ℝ) ≤ X := Nat.floor_le hX.le
  have hpos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
  have h1 := harmonic_Ioc_le_log (Nat.le_add_left 1 a) hna
  have h2 : Real.log n - Real.log ((a + 1 : ℕ) : ℝ) ≤ Real.log 2 := by
    have hn0 : (0 : ℝ) < n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      linarith
    rw [← Real.log_div hn0.ne' hpos.ne']
    apply Real.log_le_log (div_pos hn0 hpos)
    rw [div_le_iff₀ hpos]; linarith
  have h3 : 1 / ((a + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hpos]; exact_mod_cast (Nat.le_add_left 1 a)
  linarith

/-- **(E2)** For real `X ≥ 1`, `Σ_{1 ≤ d ≤ X} 1/d ≤ 1 + log X`.
Paper: MU26 Part P1, Lemma `P1:LE` (E2). Fully covered. -/
theorem E2_harmonic {X : ℝ} (hX : 1 ≤ X) :
    ∑ d ∈ Icc 1 ⌊X⌋₊, 1 / (d : ℝ) ≤ 1 + Real.log X := by
  have hn : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  rw [Icc_one_eq_Ioc_zero, ← sum_Ioc_consecutive _ (Nat.zero_le 1) hn,
    Nat.Ioc_succ_singleton, sum_singleton]
  have h1 := harmonic_Ioc_le_log le_rfl hn
  have h2 : Real.log ⌊X⌋₊ ≤ Real.log X :=
    Real.log_le_log (by exact_mod_cast hn) (Nat.floor_le (by linarith))
  rw [Nat.cast_one, div_one]
  simp only [Nat.cast_one, Real.log_one, sub_zero] at h1
  linarith

/-! ### Periodic sums: (E4), (Cnt1), (Cnt2) -/

/-- The sum of an `m`-periodic function over `m` consecutive integers is a full period. -/
theorem sum_Ico_block_int {F : ℤ → ℝ} {m : ℕ} (hper : ∀ n, F (n + m) = F n) (b : ℤ) :
    ∑ n ∈ Ico b (b + m), F n = ∑ n ∈ range m, F n := by
  have step : ∀ b : ℤ, ∑ n ∈ Ico (b + 1) (b + 1 + m), F n = ∑ n ∈ Ico b (b + m), F n := by
    intro b
    have e1 : ∑ n ∈ Ico b (b + 1 + m), F n = F b + ∑ n ∈ Ico (b + 1) (b + 1 + m), F n := by
      rw [← sum_Ico_consec_int _ (show b ≤ b + 1 by omega) (show b + 1 ≤ b + 1 + m by omega),
        Ico_int_single, sum_singleton]
    have e2 : ∑ n ∈ Ico b (b + 1 + m), F n = ∑ n ∈ Ico b (b + m), F n + F (b + m) := by
      rw [← sum_Ico_consec_int _ (show b ≤ b + m by omega) (show b + m ≤ b + 1 + m by omega),
        show b + 1 + (m : ℤ) = b + m + 1 by ring, Ico_int_single, sum_singleton]
    have := hper b
    linarith
  have h0 : ∑ n ∈ Ico (0 : ℤ) (0 + m), F n = ∑ n ∈ range m, F n := by
    rw [zero_add]
    have : Ico (0 : ℤ) m = (range m).map ⟨fun k : ℕ => (k : ℤ), Nat.cast_injective⟩ := by
      ext x; simp only [mem_Ico, mem_map, mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro hx; exact ⟨x.toNat, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [this, sum_map]; rfl
  induction b using Int.induction_on with
  | zero => exact h0
  | succ k ih => rw [← ih]; exact_mod_cast step k
  | pred k ih =>
    rw [← ih]
    have := step (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at this
    exact this.symm

theorem sum_Ico_blocks_int {F : ℤ → ℝ} {m : ℕ} (hper : ∀ n, F (n + m) = F n) (b : ℤ) (c : ℕ) :
    ∑ n ∈ Ico b (b + (m * c : ℕ)), F n = c * ∑ n ∈ range m, F n := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← sum_Ico_consec_int _ (show b ≤ b + (m * c : ℕ) by omega)
      (show b + ((m * c : ℕ) : ℤ) ≤ b + (m * (c + 1) : ℕ) by push_cast; nlinarith),
      ih, show b + ((m * (c + 1) : ℕ) : ℤ) = (b + (m * c : ℕ)) + m by push_cast; ring,
      sum_Ico_block_int hper]
    push_cast; ring

/-- **(E4)** Let `F ≥ 0` be `m`-periodic on `ℤ`. For `K` consecutive integers,
`Σ F(n) ≤ ⌈K/m⌉ Σ_{0 ≤ n < m} F(n) ≤ (K/m + 1) Σ_{0 ≤ n < m} F(n)`.
Paper: MU26 Part P1, Lemma `P1:LE` (E4). Fully covered. -/
theorem E4_periodic_sum {F : ℤ → ℝ} {m : ℕ} (hm : 1 ≤ m) (hF : ∀ n, 0 ≤ F n)
    (hper : ∀ n, F (n + m) = F n) (a : ℤ) (K : ℕ) :
    ∑ n ∈ Ico a (a + K), F n ≤ (⌈(K : ℝ) / m⌉₊ : ℝ) * ∑ n ∈ range m, F n ∧
      (⌈(K : ℝ) / m⌉₊ : ℝ) * ∑ n ∈ range m, F n ≤ ((K : ℝ) / m + 1) * ∑ n ∈ range m, F n := by
  set c := ⌈(K : ℝ) / m⌉₊
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hKc : K ≤ m * c := by
    have h := Nat.le_ceil ((K : ℝ) / m)
    rw [div_le_iff₀ hmR] at h
    exact_mod_cast (show (K : ℝ) ≤ m * c by linarith)
  have hS : 0 ≤ ∑ n ∈ range m, F n := sum_nonneg (fun n _ => hF n)
  constructor
  · rw [← sum_Ico_blocks_int hper a c]
    apply sum_le_sum_of_subset_of_nonneg
    · intro x; simp only [mem_Ico]; intro h; constructor <;> push_cast <;> omega
    · intro n _ _; exact hF n
  · apply mul_le_mul_of_nonneg_right _ hS
    exact (Nat.ceil_lt_add_one (by positivity)).le

/-- The sum of an `p`-periodic function on `ℕ` over `p` consecutive naturals. -/
theorem sum_Ico_block_nat {F : ℕ → ℝ} {p : ℕ} (hper : ∀ n, F (n + p) = F n) (b : ℕ) :
    ∑ n ∈ Ico b (b + p), F n = ∑ n ∈ range p, F n := by
  induction b with
  | zero => rw [zero_add, range_eq_Ico]
  | succ b ih =>
    rw [← ih]
    have e1 : ∑ n ∈ Ico b (b + 1 + p), F n = F b + ∑ n ∈ Ico (b + 1) (b + 1 + p), F n := by
      rw [← sum_Ico_consecutive _ (show b ≤ b + 1 by omega) (show b + 1 ≤ b + 1 + p by omega),
        Nat.Ico_succ_singleton, sum_singleton]
    have e2 : ∑ n ∈ Ico b (b + 1 + p), F n = ∑ n ∈ Ico b (b + p), F n + F (b + p) := by
      rw [show b + 1 + p = b + p + 1 by ring, sum_Ico_succ_top (by omega)]
    have := hper b
    linarith

theorem sum_Ico_blocks_nat {F : ℕ → ℝ} {p : ℕ} (hper : ∀ n, F (n + p) = F n) (b c : ℕ) :
    ∑ n ∈ Ico b (b + p * c), F n = c * ∑ n ∈ range p, F n := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← sum_Ico_consecutive _ (show b ≤ b + p * c by omega)
      (show b + p * c ≤ b + p * (c + 1) by nlinarith), ih,
      show b + p * (c + 1) = (b + p * c) + p by ring, sum_Ico_block_nat hper]
    push_cast; ring

/-- **(Cnt1)** For real `X ≥ 1` and `ξ` with `2^{ξ-1} ≤ X < 2^ξ`, the integers of `(X/2, X]`
number less than `X/2 + 1`, and at most `min(X, 2^{ξ-1})`.
Paper: MU26 Part P4a, (Cnt1). Fully covered (the integers are consecutive by definition of
`dyad` as an interval). -/
theorem Cnt1_card_dyad {X : ℝ} (hX : 1 ≤ X) :
    ((dyad X).card : ℝ) < X / 2 + 1 ∧ ((dyad X).card : ℝ) ≤ X ∧
      (dyad X).card ≤ 2 ^ (Mexp X - 1) := by
  unfold dyad
  rw [Nat.card_Ioc]
  have hmono : ⌊X / 2⌋₊ ≤ ⌊X⌋₊ := Nat.floor_le_floor (by linarith)
  have hcast : ((⌊X⌋₊ - ⌊X / 2⌋₊ : ℕ) : ℝ) = (⌊X⌋₊ : ℝ) - ⌊X / 2⌋₊ := by
    rw [Nat.cast_sub hmono]
  have h1 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have h2 : X / 2 < (⌊X / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h3 : (0 : ℝ) ≤ ⌊X / 2⌋₊ := Nat.cast_nonneg _
  have hlt : ((⌊X⌋₊ - ⌊X / 2⌋₊ : ℕ) : ℝ) < X / 2 + 1 := by rw [hcast]; linarith
  refine ⟨hlt, by rw [hcast]; linarith, ?_⟩
  obtain ⟨-, hX2⟩ := Mexp_spec hX
  have hξ := one_le_Mexp X
  have hpow : (2 : ℝ) ^ Mexp X = 2 * 2 ^ (Mexp X - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hξ]
  have : ((⌊X⌋₊ - ⌊X / 2⌋₊ : ℕ) : ℝ) < ((2 ^ (Mexp X - 1) : ℕ) : ℝ) + 1 := by
    push_cast; linarith
  have : ⌊X⌋₊ - ⌊X / 2⌋₊ < 2 ^ (Mexp X - 1) + 1 := by exact_mod_cast this
  omega

/-- **(Cnt2)** For `0 ≤ η ≤ ξ - 1` and `F ≥ 0` periodic modulo `2^η`,
`Σ_{X/2 < m ≤ X} F(m) ≤ 2^{ξ-1-η} Σ_{0 ≤ m' < 2^η} F(m')`.
Paper: MU26 Part P4a, (Cnt2). Fully covered. -/
theorem Cnt2_periodic_sum {X : ℝ} (hX : 1 ≤ X) {η : ℕ} (hη : η ≤ Mexp X - 1) {F : ℕ → ℝ}
    (hF : ∀ n, 0 ≤ F n) (hper : ∀ n, F (n + 2 ^ η) = F n) :
    ∑ m ∈ dyad X, F m ≤ 2 ^ (Mexp X - 1 - η) * ∑ m ∈ range (2 ^ η), F m := by
  obtain ⟨-, -, hc⟩ := Cnt1_card_dyad hX
  have hpow : 2 ^ η * 2 ^ (Mexp X - 1 - η) = 2 ^ (Mexp X - 1) := by
    rw [← pow_add]; congr 1; omega
  have key := sum_Ico_blocks_nat hper (⌊X / 2⌋₊ + 1) (2 ^ (Mexp X - 1 - η))
  rw [hpow] at key
  push_cast at key
  rw [← key]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    unfold dyad at hx hc
    rw [Nat.card_Ioc] at hc
    rw [mem_Ioc] at hx
    rw [mem_Ico]; omega
  · intro n _ _; exact hF n

/-! ### (E5) -/

/-- **(E5)**, second part: `sin y ≥ 2y/π` on `[0, π/2]` (Jordan). -/
theorem E5_jordan {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π / 2) : 2 * y / π ≤ Real.sin y := by
  have := Real.mul_le_sin h0 h1
  calc 2 * y / π = 2 / π * y := by ring
    _ ≤ _ := this

/-- **(E5)**, first part: `|sin πx| ≥ 2‖x‖`, with `‖x‖ = |x - round x|`. -/
theorem E5_sin_ge_dist (x : ℝ) : 2 * |x - round x| ≤ |Real.sin (π * x)| := by
  set y := x - round x
  have hy : |y| ≤ 1 / 2 := abs_sub_round x
  have hx : π * x = π * y + (round x : ℤ) * π := by simp only [y]; ring
  have hm1 : |((-1 : ℝ)) ^ (round x)| = 1 := by rw [abs_zpow]; simp
  rw [hx, Real.sin_add_int_mul_pi, abs_mul, hm1, one_mul]
  have hpi := Real.pi_pos
  have hsin : |Real.sin (π * y)| = Real.sin (π * |y|) := by
    have e : |Real.sin (π * y)| = |Real.sin (π * |y|)| := by
      rcases le_total 0 y with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, Real.sin_neg, abs_neg]
    rw [e, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [abs_nonneg y]))]
  rw [hsin]
  have h0 : 0 ≤ π * |y| := by positivity
  have h1 : π * |y| ≤ π / 2 := by nlinarith
  have := E5_jordan h0 h1
  calc 2 * |y| = 2 * (π * |y|) / π := by field_simp
    _ ≤ _ := this

/-- **(E5)**, fourth part: `cot y ≤ 1/y` on `(0, π/2)`. -/
theorem E5_cot_le_inv {y : ℝ} (h0 : 0 < y) (h1 : y < π / 2) : Real.cot y ≤ 1 / y := by
  have hc : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have ht := Real.le_tan h0.le h1
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
  rw [Real.cot_eq_cos_div_sin, div_le_div_iff₀ hs h0]
  linarith

/-- **(E5)**, third part: `y cot y ≤ 1` on `(0, π)`. -/
theorem E5_mul_cot_le_one {y : ℝ} (h0 : 0 < y) (h1 : y < π) : y * Real.cot y ≤ 1 := by
  rcases lt_or_ge y (π / 2) with h | h
  · have := E5_cot_le_inv h0 h
    calc y * Real.cot y ≤ y * (1 / y) := mul_le_mul_of_nonneg_left this h0.le
      _ = 1 := by field_simp
  · have hc : Real.cos y ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    have hs : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi h0 h1
    rw [Real.cot_eq_cos_div_sin]
    have : Real.cos y / Real.sin y ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hs.le
    nlinarith

/-! ### (E6) and `τ(2^λ)` -/

/-- `τ(m)`, the number of divisors. -/
def tau (m : ℕ) : ℕ := (Nat.divisors m).card

/-- **(E6)** `Σ_{1 ≤ a ≤ A} gcd(a, m) ≤ A τ(m)` for real `A ≥ 0` and `m ≥ 1`
(in the form `Σ_{d | m, d ≤ A} d ⌊A/d⌋ ≤ A τ(m)` of [MR15, p. 2602]).
Paper: MU26 Part P1, Lemma `P1:LE` (E6) and (`P1:gcd-sum`). Fully covered (the note
assumes `A ≥ 1`; `A ≥ 0` suffices). -/
theorem E6_gcd_sum {A : ℝ} (hA : 0 ≤ A) {m : ℕ} (hm : 1 ≤ m) :
    (∑ a ∈ Icc 1 ⌊A⌋₊, (Nat.gcd a m : ℝ)) ≤ A * tau m := by
  set n := ⌊A⌋₊
  have step1 : ∀ a ∈ Icc 1 n, Nat.gcd a m ≤ ∑ d ∈ Nat.divisors m, if d ∣ a then d else 0 := by
    intro a _
    rw [← sum_filter]
    apply single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_right a m, by omega⟩, Nat.gcd_dvd_left a m⟩
  have step2 : ∑ a ∈ Icc 1 n, Nat.gcd a m ≤ ∑ d ∈ Nat.divisors m, n := by
    calc ∑ a ∈ Icc 1 n, Nat.gcd a m
        ≤ ∑ a ∈ Icc 1 n, ∑ d ∈ Nat.divisors m, if d ∣ a then d else 0 := sum_le_sum step1
      _ = ∑ d ∈ Nat.divisors m, ∑ a ∈ Icc 1 n, if d ∣ a then d else 0 := sum_comm
      _ = ∑ d ∈ Nat.divisors m, d * (n / d) := by
          refine sum_congr rfl (fun d _ => ?_)
          rw [← sum_filter, sum_const, smul_eq_mul, Icc_one_eq_Ioc_zero,
            Nat.Ioc_filter_dvd_card_eq_div, mul_comm]
      _ ≤ ∑ d ∈ Nat.divisors m, n := sum_le_sum (fun d _ => Nat.mul_div_le n d)
  rw [sum_const, smul_eq_mul] at step2
  have h : ((∑ a ∈ Icc 1 n, Nat.gcd a m : ℕ) : ℝ) ≤ ((tau m * n : ℕ) : ℝ) := by
    exact_mod_cast step2
  push_cast at h
  calc (∑ a ∈ Icc 1 n, (Nat.gcd a m : ℝ)) ≤ (tau m : ℝ) * n := h
    _ ≤ (tau m : ℝ) * A := mul_le_mul_of_nonneg_left (Nat.floor_le hA) (Nat.cast_nonneg _)
    _ = A * tau m := mul_comm _ _

/-- **(E6)** `τ(2^λ) = λ + 1`. -/
theorem tau_two_pow (lam : ℕ) : tau (2 ^ lam) = lam + 1 := by
  unfold tau
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow
    Nat.prime_two]

/-! ### The geometric sum (20) -/

/-- `min(U, |sin πξ|⁻¹)` with the convention `|sin πξ|⁻¹ = +∞` for `ξ ∈ ℤ`. -/
noncomputable def minSin (U ξ : ℝ) : ℝ :=
  if Real.sin (π * ξ) = 0 then U else min U |Real.sin (π * ξ)|⁻¹

theorem minSin_le (U ξ : ℝ) : minSin U ξ ≤ U := by
  unfold minSin; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem minSin_nonneg {U : ℝ} (hU : 0 ≤ U) (ξ : ℝ) : 0 ≤ minSin U ξ := by
  unfold minSin; split_ifs
  · exact hU
  · exact le_min hU (by positivity)

theorem ee_natMul' (n : ℕ) (x : ℝ) : ee (n * x) = ee x ^ n := ClassicalIneq.eC_natMul n x

/-- **(20)** For every finite interval `I` of integers (here `[a, a + K)`),
`|Σ_{u ∈ I} e(uξ)| ≤ min(card I, |sin πξ|⁻¹)`, with `|sin πξ|⁻¹ = ∞` for `ξ ∈ ℤ`.
Paper: MU26 Part P1, (`P1:geom`) = [MR15, (20)], and (G) of Part P3. Fully covered. -/
theorem geom_sum_le (a : ℤ) (K : ℕ) (ξ : ℝ) :
    ‖∑ u ∈ Ico a (a + K), ee (u * ξ)‖ ≤ minSin K ξ := by
  have hsum : ∑ u ∈ Ico a (a + K), ee (u * ξ) = ee (a * ξ) * ∑ w ∈ range K, ee ξ ^ w := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [← sum_Ico_consec_int _ (show a ≤ a + K by omega) (show a + K ≤ a + (K + 1 : ℕ) by omega),
        ih, sum_range_succ, mul_add, show a + ((K + 1 : ℕ) : ℤ) = (a + K) + 1 by push_cast; ring,
        Ico_int_single, sum_singleton, ← ee_natMul', ← ee_add]
      congr 2; push_cast; ring
  rw [hsum, norm_mul, norm_ee, one_mul]
  have htriv : ‖∑ w ∈ range K, ee ξ ^ w‖ ≤ K := by
    calc ‖∑ w ∈ range K, ee ξ ^ w‖ ≤ ∑ w ∈ range K, ‖ee ξ ^ w‖ := norm_sum_le _ _
      _ = K := by simp [norm_pow, norm_ee]
  unfold minSin
  split_ifs with hs
  · exact htriv
  · refine le_min htriv ?_
    have hne : ee ξ ≠ 1 := by
      intro h
      have := norm_ee_sub_one ξ
      rw [h, sub_self, norm_zero] at this
      exact hs (abs_eq_zero.1 (by linarith))
    have := norm_geom_le (norm_ee ξ) hne K
    rw [norm_ee_sub_one] at this
    calc ‖∑ w ∈ range K, ee ξ ^ w‖ ≤ 2 / (2 * |Real.sin (π * ξ)|) := this
      _ = |Real.sin (π * ξ)|⁻¹ := by field_simp

/-- **(20)** in the printed form `|Σ_{L₁ < ℓ ≤ L₂} e(ℓξ)| ≤ min(L₂ - L₁, |sin πξ|⁻¹)`. -/
theorem geom_sum_le_Ioc {L₁ L₂ : ℤ} (h : L₁ ≤ L₂) (ξ : ℝ) :
    ‖∑ ℓ ∈ Ioc L₁ L₂, ee (ℓ * ξ)‖ ≤ minSin ((L₂ - L₁ : ℤ) : ℝ) ξ := by
  have hI : Ioc L₁ L₂ = Ico (L₁ + 1) (L₁ + 1 + ((L₂ - L₁).toNat : ℕ)) := by
    ext x; simp only [mem_Ioc, mem_Ico]; omega
  rw [hI]
  have := geom_sum_le (L₁ + 1) (L₂ - L₁).toNat ξ
  have e : (((L₂ - L₁).toNat : ℕ) : ℝ) = ((L₂ - L₁ : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  rwa [e] at this

/-! ## W3. Orthogonality, Parseval and (26) -/

/-- Orthogonality over a full period: for `0 ≤ u, u' < N`,
`Σ_{h<N} e(h (u' - u)/N) = N · 1_{u = u'}`. -/
theorem orth_range {N : ℕ} (hN : 0 < N) {u u' : ℕ} (hu : u < N) (hu' : u' < N) :
    ∑ h ∈ range N, ee ((h : ℝ) * (((u' : ℤ) - u : ℤ) : ℝ) / N) = if u = u' then (N : ℂ) else 0 := by
  rw [sum_ee_div hN]
  congr 1
  apply propext
  constructor
  · rintro ⟨c, hc⟩
    have : c = 0 := by
      by_contra hc0
      have : (N : ℤ) ≤ |(N : ℤ) * c| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hc0)
      rw [← hc] at this
      have : |((u' : ℤ) - u)| < N := by rw [abs_lt]; constructor <;> omega
      omega
    subst this; omega
  · rintro rfl; simp

theorem conj_ee (x : ℝ) : conj (ee x) = ee (-x) := ClassicalIneq.conj_eC x

/-- The discrete Parseval identity:
`Σ_{h<N} |Σ_{u<N} b(u) e(-uh/N)|² = N Σ_{u<N} |b(u)|²`. -/
theorem sum_norm_dft_sq {N : ℕ} (hN : 0 < N) (b : ℕ → ℂ) :
    ∑ h ∈ range N, ‖∑ u ∈ range N, b u * ee (-((u : ℝ) * h / N))‖ ^ 2 =
      N * ∑ u ∈ range N, ‖b u‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hsq : ∀ z : ℂ, ((‖z‖ : ℂ)) ^ 2 = z * conj z := fun z => (Complex.mul_conj' z).symm
  simp only [hsq, map_sum, map_mul, conj_ee, neg_neg]
  simp only [sum_mul_sum]
  rw [sum_comm]
  have inner : ∀ u ∈ range N, ∑ h ∈ range N, ∑ u' ∈ range N,
      b u * ee (-((u : ℝ) * h / N)) * (conj (b u') * ee ((u' : ℝ) * h / N)) =
      b u * conj (b u) * N := by
    intro u hu
    rw [sum_comm]
    have : ∀ u' ∈ range N, ∑ h ∈ range N,
        b u * ee (-((u : ℝ) * h / N)) * (conj (b u') * ee ((u' : ℝ) * h / N)) =
        b u * conj (b u') * (if u = u' then (N : ℂ) else 0) := by
      intro u' hu'
      rw [← orth_range hN (mem_range.1 hu) (mem_range.1 hu'), mul_sum]
      refine sum_congr rfl (fun h _ => ?_)
      have : ee (-((u : ℝ) * h / N)) * ee ((u' : ℝ) * h / N) =
          ee ((h : ℝ) * (((u' : ℤ) - u : ℤ) : ℝ) / N) := by
        rw [← ee_add]; congr 1; push_cast; ring
      rw [← this]; ring
    rw [sum_congr rfl this]
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq (range N) u, ite_eq_left_iff.2 (fun h => absurd hu h)]
  rw [sum_congr rfl inner, mul_sum]
  refine sum_congr rfl (fun u _ => by ring)

/-- **Parseval** ([MR15, (25)] for any `g`):
`Σ_{0 ≤ h < 2^λ} |ĝ_λ(h + t)|² = 2^{-λ} Σ_{0 ≤ u < 2^λ} |g(u)|²`.
Paper: MU26 Part P1, Lemma `P1:L-parseval`, (`P1:parseval-g`), `q = 2`. Fully covered. -/
theorem parseval (lam : ℕ) (g : ℕ → ℂ) (t : ℝ) :
    ∑ h ∈ range (2 ^ lam), ‖ghat lam g ((h : ℝ) + t)‖ ^ 2 =
      ((2 : ℝ) ^ lam)⁻¹ * ∑ u ∈ range (2 ^ lam), ‖g u‖ ^ 2 := by
  have hN : 0 < 2 ^ lam := by positivity
  have hNR : ((2 ^ lam : ℕ) : ℝ) = (2 : ℝ) ^ lam := by push_cast; ring
  let b : ℕ → ℂ := fun u => g u * ee (-((u : ℝ) * t / 2 ^ lam))
  have hb : ∀ u, ‖b u‖ = ‖g u‖ := by intro u; simp only [b, norm_mul, norm_ee, mul_one]
  have hg : ∀ h : ℕ, ghat lam g ((h : ℝ) + t) = ((2 : ℂ) ^ lam)⁻¹ *
      ∑ u ∈ range (2 ^ lam), b u * ee (-((u : ℝ) * h / ((2 ^ lam : ℕ) : ℝ))) := by
    intro h
    unfold ghat
    refine congrArg (HMul.hMul _) (sum_congr rfl (fun u _ => ?_))
    simp only [b]; rw [mul_assoc, ← ee_add, hNR]
    exact congrArg (fun z => g u * ee z) (by ring)
  have h2 : ∀ h : ℕ, ‖ghat lam g ((h : ℝ) + t)‖ ^ 2 = (((2 : ℝ) ^ lam)⁻¹) ^ 2 *
      ‖∑ u ∈ range (2 ^ lam), b u * ee (-((u : ℝ) * h / ((2 ^ lam : ℕ) : ℝ)))‖ ^ 2 := by
    intro h; rw [hg, norm_two_pow_inv_mul, mul_pow]
  rw [sum_congr rfl (fun h _ => h2 h), ← mul_sum, sum_norm_dft_sq hN, hNR]
  simp only [hb]
  have : (0 : ℝ) < 2 ^ lam := by positivity
  field_simp

/-- (`P1:parseval`): for unimodular `g`, `Σ_{h < 2^λ} |ĝ_λ(h + t)|² = 1`. -/
theorem parseval_unimodular (lam : ℕ) {g : ℕ → ℂ} (hg : ∀ u < 2 ^ lam, ‖g u‖ = 1) (t : ℝ) :
    ∑ h ∈ range (2 ^ lam), ‖ghat lam g ((h : ℝ) + t)‖ ^ 2 = 1 := by
  rw [parseval, sum_congr rfl (fun u hu => by rw [hg u (mem_range.1 hu)])]
  simp

/-- **(26)** If `𝓕` is non-empty (here: some unimodular `f` with (7) for `κ ≤ cλ`, `c ≥ 0`), then
`γ(λ) ≤ λ/2` for every `λ ∈ ℕ`. It uses (7) only at `κ = 0`.
Paper: MU26 Part P1, Lemma `P1:L-gamma`, (`P1:gamma-half`). Fully covered. -/
theorem gamma_le_half {γ : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1)
    (hF : InF γ c f) (lam : ℕ) : γ lam ≤ lam / 2 := by
  have hF' := (inFnorm_iff γ c f).2 hF
  have hP := parseval_unimodular lam (g := f) (fun u _ => hf u) 0
  have hbound : ∀ h ∈ range (2 ^ lam), ‖ghat lam f ((h : ℝ) + 0)‖ ^ 2 ≤ (2 : ℝ) ^ (-(2 * γ lam)) := by
    intro h _
    have e := ghat_eq_InF_sum lam 0 f ((h : ℝ) + 0)
    simp only [pow_zero, mul_one] at e
    have hb := hF' 0 lam (by simp only [CharP.cast_eq_zero]; positivity) (((h : ℝ) + 0) / 2 ^ lam)
    simp only [pow_zero, mul_one] at hb
    rw [← e] at hb
    calc ‖ghat lam f ((h : ℝ) + 0)‖ ^ 2 ≤ ((2 : ℝ) ^ (-γ lam)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = (2 : ℝ) ^ (-(2 * γ lam)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((lam : ℝ) - 2 * γ lam) := by
    calc (1 : ℝ) = ∑ h ∈ range (2 ^ lam), ‖ghat lam f ((h : ℝ) + 0)‖ ^ 2 := hP.symm
      _ ≤ ∑ h ∈ range (2 ^ lam), (2 : ℝ) ^ (-(2 * γ lam)) := sum_le_sum hbound
      _ = (2 : ℝ) ^ ((lam : ℝ) - 2 * γ lam) := by
          rw [sum_const, card_range, nsmul_eq_mul, sub_eq_add_neg, Real.rpow_add (by norm_num),
            Real.rpow_natCast]; push_cast; ring
  have h2 : (0 : ℝ) ≤ (lam : ℝ) - 2 * γ lam := by
    by_contra hneg
    push Not at hneg
    have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hneg
    linarith
  linarith

/-- **(26) at real arguments** (`P1:gamma-real`): for non-decreasing `γ` with `γ(λ) ≤ λ/2` on `ℕ`,
`γ(y) ≤ ½ max(0, ⌈y⌉) ≤ ½ max(0, y + 1)` for every real `y`, strictly when `y > -1`.
Paper: MU26 Part P1, Lemma `P1:L-gamma`, (`P1:gamma-real`). Fully covered. -/
theorem gamma_le_real {γ : ℝ → ℝ} (hmono : Monotone γ) (hhalf : ∀ lam : ℕ, γ lam ≤ lam / 2)
    (y : ℝ) :
    γ y ≤ max 0 (⌈y⌉ : ℝ) / 2 ∧ max 0 (⌈y⌉ : ℝ) / 2 ≤ max 0 (y + 1) / 2 ∧
      (-1 < y → γ y < max 0 (y + 1) / 2) := by
  have hceil : ((⌈y⌉₊ : ℕ) : ℝ) = max 0 (⌈y⌉ : ℝ) := by
    rw [← Int.ceil_toNat, ← Int.cast_natCast, Int.toNat_eq_max]; push_cast; rw [max_comm]
  have hγ : γ y ≤ (⌈y⌉₊ : ℝ) / 2 := (hmono (Nat.le_ceil y)).trans (hhalf _)
  have hle : (⌈y⌉₊ : ℝ) ≤ max 0 (y + 1) := by
    rcases le_or_gt y 0 with h | h
    · rw [Nat.ceil_eq_zero.2 h]; simp
    · exact (Nat.ceil_lt_add_one h.le).le.trans (le_max_right _ _)
  refine ⟨hceil ▸ hγ, by rw [← hceil]; linarith, fun hy => ?_⟩
  have hlt : (⌈y⌉₊ : ℝ) < max 0 (y + 1) := by
    rcases le_or_gt y 0 with h | h
    · rw [Nat.ceil_eq_zero.2 h]; simp; linarith
    · exact (Nat.ceil_lt_add_one h.le).trans_le (le_max_right _ _)
  linarith


/-! ## W5. The counting lemma L7 -/

/-- For fixed `m ≥ 1` and `b`, the `n` with `⌊mn/P⌋ = b` number at most `1 + P/m`. -/
theorem card_fiber_le {m P : ℕ} (hm : 1 ≤ m) (hP : 1 ≤ P) (b : ℕ) (Ns : Finset ℕ) :
    ((Ns.filter (fun n => m * n / P = b)).card : ℝ) ≤ 1 + (P : ℝ) / m := by
  set S := Ns.filter (fun n => m * n / P = b)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hPm : (0 : ℝ) ≤ (P : ℝ) / m := by positivity
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty, Nat.cast_zero]; linarith
  set lo := S.min' hne
  set hi := S.max' hne
  have hlo : lo ∈ S := S.min'_mem hne
  have hhi : hi ∈ S := S.max'_mem hne
  have hle : lo ≤ hi := S.min'_le hi hhi
  have hsub : S ⊆ Icc lo hi := fun x hx => mem_Icc.2 ⟨S.min'_le x hx, S.le_max' x hx⟩
  have hcard : S.card ≤ hi + 1 - lo := by
    have := card_le_card hsub; rwa [Nat.card_Icc] at this
  have hlo' : m * lo / P = b := (mem_filter.1 hlo).2
  have hhi' : m * hi / P = b := (mem_filter.1 hhi).2
  have h1 : b * P ≤ m * lo := (Nat.le_div_iff_mul_le hP).1 hlo'.ge
  have h2 : m * hi < (b + 1) * P := (Nat.div_lt_iff_lt_mul hP).1 (by omega)
  have h1R : (b : ℝ) * P ≤ m * lo := by exact_mod_cast h1
  have h2R : (m : ℝ) * hi < (b + 1) * P := by exact_mod_cast h2
  have hdiff : ((hi : ℝ) - lo) < (P : ℝ) / m := by
    rw [lt_div_iff₀ hmR]; nlinarith
  have hc : (S.card : ℝ) ≤ (hi : ℝ) + 1 - lo := by
    have : ((hi + 1 - lo : ℕ) : ℝ) = (hi : ℝ) + 1 - lo := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast hcard
  linarith

/-- **Lemma L7** ([MR15, Lemma 7], generalised): for `μ' ∈ ℕ`, finite `𝓑 ⊆ ℕ` and a finite set
`J` of positive integers, the pairs `(m, n) ∈ J × ℕ` with `⌊mn/2^{μ'}⌋ ∈ 𝓑` number at most
`(card J + 2^{μ'} Σ_{m ∈ J} 1/m) card 𝓑`. Here `n` ranges over an arbitrary finite set `Ns`,
which covers all of `ℕ` (only finitely many `n` qualify).
Paper: MU26 Part P1, Lemma `P1:L7`, (`P1:L7-general`), `q = 2`. Fully covered. -/
theorem L7_general (μ' : ℕ) (B J Ns : Finset ℕ) (hJ : ∀ m ∈ J, 1 ≤ m) :
    (((J ×ˢ Ns).filter (fun p => p.1 * p.2 / 2 ^ μ' ∈ B)).card : ℝ) ≤
      (J.card + 2 ^ μ' * ∑ m ∈ J, 1 / (m : ℝ)) * B.card := by
  have hP : 1 ≤ 2 ^ μ' := Nat.one_le_two_pow
  have h1 : ((J ×ˢ Ns).filter (fun p => p.1 * p.2 / 2 ^ μ' ∈ B)).card =
      ∑ m ∈ J, (Ns.filter (fun n => m * n / 2 ^ μ' ∈ B)).card := by
    rw [card_filter, sum_product]
    refine sum_congr rfl (fun m _ => ?_)
    rw [card_filter]
  have h2 : ∀ m ∈ J, ((Ns.filter (fun n => m * n / 2 ^ μ' ∈ B)).card : ℝ) ≤
      B.card * (1 + (2 : ℝ) ^ μ' / m) := by
    intro m hm
    have hsub : Ns.filter (fun n => m * n / 2 ^ μ' ∈ B) ⊆
        B.biUnion (fun b => Ns.filter (fun n => m * n / 2 ^ μ' = b)) := by
      intro n hn
      rw [mem_filter] at hn
      exact mem_biUnion.2 ⟨_, hn.2, mem_filter.2 ⟨hn.1, rfl⟩⟩
    calc ((Ns.filter (fun n => m * n / 2 ^ μ' ∈ B)).card : ℝ)
        ≤ ((B.biUnion (fun b => Ns.filter (fun n => m * n / 2 ^ μ' = b))).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ∑ b ∈ B, ((Ns.filter (fun n => m * n / 2 ^ μ' = b)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ b ∈ B, (1 + (2 : ℝ) ^ μ' / m) := by
          refine sum_le_sum (fun b _ => ?_)
          have := card_fiber_le (hJ m hm) hP b Ns
          push_cast at this; exact this
      _ = B.card * (1 + (2 : ℝ) ^ μ' / m) := by rw [sum_const, nsmul_eq_mul]
  rw [h1]; push_cast
  calc ∑ m ∈ J, ((Ns.filter (fun n => m * n / 2 ^ μ' ∈ B)).card : ℝ)
      ≤ ∑ m ∈ J, B.card * (1 + (2 : ℝ) ^ μ' / m) := sum_le_sum h2
    _ = (J.card + 2 ^ μ' * ∑ m ∈ J, 1 / (m : ℝ)) * B.card := by
        rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
        simp only [mul_one_div]
        ring

/-- **Lemma L7 (b)**: for real `X ≥ 1` and `J = ℤ ∩ (X/2, X]`, the count is at most
`(X/2 + 1 + (1 + log 2) 2^{μ'}) card 𝓑`.
Paper: MU26 Part P1, Lemma `P1:L7` (b), (`P1:L7-dyadic`), `q = 2`. Fully covered. -/
theorem L7_dyadic (μ' : ℕ) (B Ns : Finset ℕ) {X : ℝ} (hX : 1 ≤ X) :
    ((((dyad X) ×ˢ Ns).filter (fun p => p.1 * p.2 / 2 ^ μ' ∈ B)).card : ℝ) ≤
      (X / 2 + 1 + (1 + Real.log 2) * 2 ^ μ') * B.card := by
  have hJ : ∀ m ∈ dyad X, 1 ≤ m := by
    intro m hm
    rw [mem_dyad (by linarith)] at hm
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  refine (L7_general μ' B (dyad X) Ns hJ).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  obtain ⟨hc, -, -⟩ := Cnt1_card_dyad hX
  have hE := E1_harmonic_dyadic (show 0 < X by linarith)
  have : (2 : ℝ) ^ μ' * ∑ m ∈ dyad X, 1 / (m : ℝ) ≤ 2 ^ μ' * (1 + Real.log 2) :=
    mul_le_mul_of_nonneg_left hE (by positivity)
  nlinarith

/-- **Lemma L7 (a)** = [MR15, Lemma 7]: for `μ ≥ 1` and `J = {2^{μ-1}, …, 2^μ - 1}`, the count
is at most `(2^{μ'} log 2 + 2^μ - 2^{μ-1} + 2^{μ'-μ+1}) card 𝓑`.
Paper: MU26 Part P1, Lemma `P1:L7` (a), (`P1:L7-MR15`), `q = 2`. Fully covered. -/
theorem L7_MR15 (μ' : ℕ) (B Ns : Finset ℕ) {μ : ℕ} (hμ : 1 ≤ μ) :
    ((((Ico (2 ^ (μ - 1)) (2 ^ μ)) ×ˢ Ns).filter (fun p => p.1 * p.2 / 2 ^ μ' ∈ B)).card : ℝ) ≤
      ((2 : ℝ) ^ μ' * Real.log 2 + 2 ^ μ - 2 ^ (μ - 1) + (2 : ℝ) ^ ((μ' : ℤ) - μ + 1)) * B.card := by
  set a := 2 ^ (μ - 1) with ha
  have ha1 : 1 ≤ a := Nat.one_le_two_pow
  have hc : 2 ^ μ = 2 * a := by rw [ha, ← pow_succ']; congr 1; omega
  have hJ : ∀ m ∈ Ico a (2 ^ μ), 1 ≤ m := fun m hm => le_trans ha1 (mem_Ico.1 hm).1
  refine (L7_general μ' B _ Ns hJ).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have haR : (0 : ℝ) < a := by exact_mod_cast ha1
  -- the harmonic sum over `[a, 2a)`
  have hsum : ∑ m ∈ Ico a (2 ^ μ), 1 / (m : ℝ) ≤ 1 / (a : ℝ) + Real.log 2 := by
    rw [sum_eq_sum_Ico_succ_bot (by omega)]
    have hsub : Ico (a + 1) (2 ^ μ) ⊆ Ioc a (2 ^ μ) := by
      intro x hx; rw [mem_Ico] at hx; rw [mem_Ioc]; omega
    have h1 : ∑ m ∈ Ico (a + 1) (2 ^ μ), 1 / (m : ℝ) ≤ ∑ m ∈ Ioc a (2 ^ μ), 1 / (m : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 := harmonic_Ioc_le_log ha1 (show a ≤ 2 ^ μ by omega)
    have h3 : Real.log ((2 ^ μ : ℕ) : ℝ) - Real.log a = Real.log 2 := by
      rw [hc, Nat.cast_mul, Real.log_mul (by norm_num) haR.ne']; push_cast; ring
    linarith
  have hcard : ((Ico a (2 ^ μ)).card : ℝ) = 2 ^ μ - 2 ^ (μ - 1) := by
    rw [Nat.card_Ico, Nat.cast_sub (by omega), ha]; push_cast; ring
  have hz : (2 : ℝ) ^ ((μ' : ℤ) - μ + 1) = 2 ^ μ' * (1 / (a : ℝ)) := by
    rw [ha, show ((μ' : ℤ) - μ + 1) = (μ' : ℤ) - ((μ - 1 : ℕ) : ℤ) by push_cast [Nat.cast_sub hμ]; ring,
      zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    push_cast; ring
  rw [hcard, hz]
  have : (2 : ℝ) ^ μ' * ∑ m ∈ Ico a (2 ^ μ), 1 / (m : ℝ) ≤ 2 ^ μ' * (1 / (a : ℝ) + Real.log 2) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  nlinarith

/-! ## W5. Van der Corput's inequality in the note's form -/

open DigitSums.ClassicalIneq in
/-- Under the support hypothesis, `corr(-h) = conj corr(h)`. -/
theorem corr_neg (w : ℤ → ℂ) (I : Finset ℤ) (hw : ∀ j, j ∉ I → w j = 0) (h : ℤ) :
    corr w I (-h) = conj (corr w I h) := by
  unfold corr
  set I' := I.filter (fun j => j + h ∈ I)
  have hf : ∀ j, j ∉ I' → w j * conj (w (j + h)) = 0 := by
    intro j hj
    rw [mem_filter, not_and_or] at hj
    rcases hj with hj | hj
    · rw [hw j hj, zero_mul]
    · rw [hw _ hj, map_zero, mul_zero]
  have hs := sum_shift_of_support (f := fun j => w j * conj (w (j + h))) (U := I) (-h) hf
    (by intro j hj; rw [mem_filter] at hj; simpa using hj.2)
  have hs2 : ∑ j ∈ I', w j * conj (w (j + h)) = ∑ j ∈ I, w j * conj (w (j + h)) := by
    apply sum_subset (filter_subset _ _)
    intro j _ hj; exact hf j hj
  simp only [neg_add_cancel_right] at hs
  rw [hs, hs2, map_sum]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [map_mul, Complex.conj_conj]
  ring

/-- Sum of an even function over `(-S, S)`. -/
theorem sum_Ioo_even (φ : ℤ → ℝ) (heven : ∀ s, φ (-s) = φ s) {S : ℕ} (hS : 1 ≤ S) :
    ∑ s ∈ Ioo (-(S : ℤ)) S, φ s = φ 0 + 2 * ∑ r ∈ Ico 1 S, φ r := by
  induction S, hS using Nat.le_induction with
  | base =>
    have : Ioo (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {0} := by ext x; simp only [mem_Ioo, mem_singleton]; push_cast; omega
    rw [this]; simp
  | succ S hS ih =>
    have e : Ioo (-((S + 1 : ℕ) : ℤ)) ((S + 1 : ℕ) : ℤ) = Ico (-(S : ℤ)) (S + 1) := by
      ext x; simp only [mem_Ioo, mem_Ico]; push_cast; omega
    have e2 : Ioo (-(S : ℤ)) S = Ico (-(S : ℤ) + 1) S := by
      ext x; simp only [mem_Ioo, mem_Ico]; omega
    rw [e, ← sum_Ico_consec_int _ (show -(S : ℤ) ≤ -(S : ℤ) + 1 by omega)
      (show -(S : ℤ) + 1 ≤ S + 1 by omega), Ico_int_single, sum_singleton,
      ← sum_Ico_consec_int _ (show -(S : ℤ) + 1 ≤ S by omega) (show (S : ℤ) ≤ S + 1 by omega),
      Ico_int_single, sum_singleton, ← e2, ih, sum_Ico_succ_top hS, heven]
    ring

open DigitSums.ClassicalIneq in
/-- The Fejér correlation of `vdc_step`, written as in (`P1:vdc`):
`Re fejerCorr = Σ |z_n|² + 2 Σ_{1 ≤ r < R} (1 - r/R) Re Σ_n z_{n+kr} conj z_n`. -/
theorem fejerCorr_re_eq (w : ℤ → ℂ) (I : Finset ℤ) (hw : ∀ j, j ∉ I → w j = 0) (k R : ℕ)
    (hR : 1 ≤ R) :
    (fejerCorr w I k R).re = ∑ n ∈ I, ‖w n‖ ^ 2 +
      2 * ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) * (∑ n ∈ I, w (n + k * r) * conj (w n)).re := by
  unfold fejerCorr
  rw [Complex.re_sum]
  set φ : ℤ → ℝ := fun s => (1 - |(s : ℝ)| / R) * (corr w I (k * s)).re
  have hφ : ∀ s : ℤ, (((1 - |(s : ℝ)| / R : ℝ) : ℂ) * corr w I (k * s)).re = φ s := by
    intro s; simp only [φ, Complex.re_ofReal_mul]
  simp only [hφ]
  have heven : ∀ s : ℤ, φ (-s) = φ s := by
    intro s; simp only [φ]
    rw [show (k : ℤ) * -s = -(k * s) by ring, corr_neg w I hw, Complex.conj_re]
    push_cast; rw [abs_neg]
  rw [sum_Ioo_even φ heven hR]
  have h0 : φ 0 = ∑ n ∈ I, ‖w n‖ ^ 2 := by
    simp only [φ, Int.cast_zero, abs_zero, zero_div, sub_zero, one_mul, mul_zero, corr, add_zero]
    rw [Complex.re_sum]
    refine sum_congr rfl (fun n _ => ?_)
    rw [Complex.mul_conj']; norm_cast
  rw [h0]
  congr 2
  refine sum_congr rfl (fun r hr => ?_)
  simp only [φ, corr]
  rw [abs_of_nonneg (by positivity)]
  push_cast; rfl

/-- **Lemma L3** (van der Corput, [MR15, Lemma 3]; integer support): if `z` vanishes outside
the `N` consecutive integers `[a, a + N)`, then for integers `k ≥ 0`, `R ≥ 1`,
`|Σ z_n|² ≤ ((N + kR - k)/R) (Σ |z_n|² + 2 Σ_{1≤r<R} (1 - r/R) Re Σ_n z_{n+kr} conj z_n)`.
Paper: MU26 Part P1, Lemma `P1:L3`, (`P1:vdc`). Fully covered (also `k = 0`).
Derived from `DigitSums.ClassicalIneq.vdc_step`. -/
theorem vdc_note (z : ℤ → ℂ) (a : ℤ) (N k R : ℕ) (hR : 1 ≤ R)
    (hz : ∀ n, n ∉ Ico a (a + N) → z n = 0) :
    ‖∑ n ∈ Ico a (a + N), z n‖ ^ 2 ≤ ((N : ℝ) + k * R - k) / R *
      (∑ n ∈ Ico a (a + N), ‖z n‖ ^ 2 + 2 * ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
        (∑ n ∈ Ico a (a + N), z (n + k * r) * conj (z n)).re) := by
  have h := ClassicalIneq.vdc_step z a N k R hR hz
  rw [fejerCorr_re_eq z _ hz k R hR] at h
  have e : (((N + k * (R - 1) : ℕ) : ℝ)) = (N : ℝ) + k * R - k := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hR]; push_cast; ring
  rwa [e] at h

/-- The bracket of `vdc_note` is non-negative. -/
theorem vdc_bracket_nonneg (z : ℤ → ℂ) (a : ℤ) (N k R : ℕ) (hR : 1 ≤ R)
    (hz : ∀ n, n ∉ Ico a (a + N) → z n = 0) :
    0 ≤ ∑ n ∈ Ico a (a + N), ‖z n‖ ^ 2 + 2 * ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
        (∑ n ∈ Ico a (a + N), z (n + k * r) * conj (z n)).re := by
  rw [← fejerCorr_re_eq z _ hz k R hR]
  exact (ClassicalIneq.vdc_step_nonneg z a N k R hR hz).2

/-- **Lemma L3, real support** (the form used at (52) and (54), see `P1:interface` (I6)):
if `z` vanishes outside a real interval `[x₀, x₀ + L]`, `L ≥ 0`, then with `k ≥ 1`, `R ≥ 1` the
factor `(N + kR - k)/R` may be replaced by `(L + kR)/R`. The sums run over the integers of
`[x₀, x₀ + L]`, outside which every summand vanishes.
Paper: MU26 Part P1, Lemma `P1:L3`, second sentence. Fully covered. -/
theorem vdc_real_support (z : ℤ → ℂ) (x₀ L : ℝ) (hL : 0 ≤ L) (k R : ℕ) (hk : 1 ≤ k)
    (hR : 1 ≤ R) (hz : ∀ n : ℤ, ((n : ℝ) < x₀ ∨ x₀ + L < n) → z n = 0) :
    ‖∑ n ∈ Icc ⌈x₀⌉ ⌊x₀ + L⌋, z n‖ ^ 2 ≤ (L + k * R) / R *
      (∑ n ∈ Icc ⌈x₀⌉ ⌊x₀ + L⌋, ‖z n‖ ^ 2 + 2 * ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
        (∑ n ∈ Icc ⌈x₀⌉ ⌊x₀ + L⌋, z (n + k * r) * conj (z n)).re) := by
  set a := ⌈x₀⌉
  set b := ⌊x₀ + L⌋
  set J := (b + 1 - a).toNat
  have hT : Icc a b = Ico a (a + J) := by ext x; simp only [mem_Icc, mem_Ico]; omega
  have hz' : ∀ n, n ∉ Ico a (a + J) → z n = 0 := by
    intro n hn
    rw [← hT, mem_Icc, not_and_or, not_le, not_le] at hn
    apply hz
    rcases hn with hn | hn
    · left; exact Int.lt_ceil.1 hn
    · right; exact Int.floor_lt.1 hn
  rw [hT]
  have hmain := vdc_note z a J k R hR hz'
  have hbr := vdc_bracket_nonneg z a J k R hR hz'
  have hJ : (J : ℝ) ≤ L + 1 := by
    have h1 : (b : ℝ) ≤ x₀ + L := Int.floor_le _
    have h2 : x₀ ≤ (a : ℝ) := Int.le_ceil _
    have hJ' : (J : ℤ) = max (b + 1 - a) 0 := Int.toNat_eq_max _
    have : (J : ℝ) = max ((b : ℝ) + 1 - a) 0 := by
      have := congrArg (fun t : ℤ => (t : ℝ)) hJ'
      push_cast at this; exact this
    rw [this]; exact max_le (by linarith) (by linarith)
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hfac : ((J : ℝ) + k * R - k) / R ≤ (L + k * R) / R := by
    apply div_le_div_of_nonneg_right _ hRR.le; linarith
  exact hmain.trans (mul_le_mul_of_nonneg_right hfac hbr)


/-- "`Re Σ_n` may be replaced by `|Σ_n|`" (Lemma `P1:L3`, last sentence): the bracket only grows. -/
theorem vdc_bracket_le_abs (T : Finset ℤ) (z : ℤ → ℂ) (k R : ℕ) :
    ∑ n ∈ T, ‖z n‖ ^ 2 + 2 * ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
        (∑ n ∈ T, z (n + k * r) * conj (z n)).re ≤
      ∑ n ∈ T, ‖z n‖ ^ 2 + 2 * ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
        ‖∑ n ∈ T, z (n + k * r) * conj (z n)‖ := by
  have : ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) * (∑ n ∈ T, z (n + k * r) * conj (z n)).re ≤
      ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) * ‖∑ n ∈ T, z (n + k * r) * conj (z n)‖ := by
    refine sum_le_sum (fun r hr => ?_)
    have hr' := mem_Ico.1 hr
    have hRpos : (0 : ℝ) < R := by have : 1 ≤ R := by omega
                                   exact_mod_cast this
    have hc : 0 ≤ 1 - (r : ℝ) / R := by
      rw [sub_nonneg, div_le_one hRpos]; exact_mod_cast hr'.2.le
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hc
  linarith

/-- `vdc_real_support` with `|Σ_n|` in place of `Re Σ_n`. -/
theorem vdc_real_support_abs (z : ℤ → ℂ) (x₀ L : ℝ) (hL : 0 ≤ L) (k R : ℕ) (hk : 1 ≤ k)
    (hR : 1 ≤ R) (hz : ∀ n : ℤ, ((n : ℝ) < x₀ ∨ x₀ + L < n) → z n = 0) :
    ‖∑ n ∈ Icc ⌈x₀⌉ ⌊x₀ + L⌋, z n‖ ^ 2 ≤ (L + k * R) / R *
      (∑ n ∈ Icc ⌈x₀⌉ ⌊x₀ + L⌋, ‖z n‖ ^ 2 + 2 * ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
        ‖∑ n ∈ Icc ⌈x₀⌉ ⌊x₀ + L⌋, z (n + k * r) * conj (z n)‖) := by
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  refine (vdc_real_support z x₀ L hL k R hk hR hz).trans
    (mul_le_mul_of_nonneg_left (vdc_bracket_le_abs _ z k R) ?_)
  apply div_nonneg _ hRR.le
  have : (0 : ℝ) ≤ k * R := by positivity
  linarith

/-! ## Lemma `P1:L2` (2-D Vaaler) from the 1-D inequality -/

/-- **Lemma `P1:L2`** ([MR15, Lemma 2]) as the algebraic step it is: if `χᵢ ≥ 0` and
`|χᵢ - Aᵢ| ≤ Bᵢ` (`i = 1, 2`), then `|χ₁χ₂ - A₁A₂| ≤ χ₁B₂ + B₁χ₂ + B₁B₂`.
Paper: MU26 Part P1, Lemma `P1:L2`. Fully covered, given the 1-D inequality (`P1:vaaler`) at
the two points (Vaaler's inequality itself is not proved here). -/
theorem vaaler2D_step {χ₁ χ₂ A₁ A₂ B₁ B₂ : ℝ} (h₁ : 0 ≤ χ₁) (h₂ : 0 ≤ χ₂)
    (hv₁ : |χ₁ - A₁| ≤ B₁) (hv₂ : |χ₂ - A₂| ≤ B₂) :
    |χ₁ * χ₂ - A₁ * A₂| ≤ χ₁ * B₂ + B₁ * χ₂ + B₁ * B₂ := by
  have e : χ₁ * χ₂ - A₁ * A₂ = χ₁ * (χ₂ - A₂) + (χ₁ - A₁) * χ₂ - (χ₁ - A₁) * (χ₂ - A₂) := by ring
  rw [e]
  calc |χ₁ * (χ₂ - A₂) + (χ₁ - A₁) * χ₂ - (χ₁ - A₁) * (χ₂ - A₂)|
      ≤ |χ₁ * (χ₂ - A₂)| + |(χ₁ - A₁) * χ₂| + |(χ₁ - A₁) * (χ₂ - A₂)| := by
        refine (abs_sub _ _).trans ?_
        gcongr; exact abs_add_le _ _
    _ = χ₁ * |χ₂ - A₂| + |χ₁ - A₁| * χ₂ + |χ₁ - A₁| * |χ₂ - A₂| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₂]
    _ ≤ χ₁ * B₂ + B₁ * χ₂ + B₁ * B₂ := by
        gcongr
        exact (abs_nonneg _).trans hv₁

/-! ## W6. The large sieve in the form (LS) of Part P3 -/

/-- **The large sieve (LS)** of Part P3 (from [MR15, Lemma 6], `P1:L6` and the remarks after it),
with the constant proved in the project: for `U ≥ 0`, complex `z_u` (`0 ≤ u < U`), real `Q ≥ 1`
and any set `𝓜` of integers in `[1, Q]`,
`Σ_{m' ∈ 𝓜} Σ_{0 ≤ k' < m', (k', m') = 1} |Σ_{u<U} z_u e(uk'/m')|² ≤ (U - 1 + 2Q²) Σ |z_u|²`.
**Weaker than the note**: the note (LS) has `U + Q²` (Montgomery's `N - 1 + Q²`), this has
`U - 1 + 2Q²`, from `DigitSums.ClassicalIneq.large_sieve_farey`.
Paper: MU26 Part P3, (LS); Part P1, Lemma `P1:L6`. -/
theorem large_sieve_LS (U : ℕ) (z : ℕ → ℂ) {Q : ℝ} (hQ : 1 ≤ Q) (Ms : Finset ℕ)
    (hMs : ∀ m ∈ Ms, 1 ≤ m ∧ (m : ℝ) ≤ Q) :
    ∑ m ∈ Ms, ∑ k ∈ (range m).filter (fun k => Nat.Coprime k m),
        ‖∑ u ∈ range U, z u * ee ((k : ℝ) * u / m)‖ ^ 2 ≤
      ((U : ℝ) - 1 + 2 * Q ^ 2) * ∑ u ∈ range U, ‖z u‖ ^ 2 := by
  have hQn : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by exact_mod_cast hQ)
  have hsub : Ms ⊆ Icc 1 ⌊Q⌋₊ := by
    intro m hm
    obtain ⟨h1, h2⟩ := hMs m hm
    exact mem_Icc.2 ⟨h1, Nat.le_floor h2⟩
  have hLS := ClassicalIneq.large_sieve_farey U ⌊Q⌋₊ hQn z
  have hfl : ((⌊Q⌋₊ : ℕ) : ℝ) ^ 2 ≤ Q ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) 2
  have hS : 0 ≤ ∑ u ∈ range U, ‖z u‖ ^ 2 := sum_nonneg (fun _ _ => by positivity)
  calc ∑ m ∈ Ms, ∑ k ∈ (range m).filter (fun k => Nat.Coprime k m),
        ‖∑ u ∈ range U, z u * ee ((k : ℝ) * u / m)‖ ^ 2
      ≤ ∑ m ∈ Icc 1 ⌊Q⌋₊, ∑ k ∈ (range m).filter (fun k => Nat.Coprime k m),
        ‖∑ u ∈ range U, z u * ee ((k : ℝ) * u / m)‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sum_nonneg (fun _ _ => by positivity))
    _ ≤ ((U : ℝ) - 1 + 2 * (⌊Q⌋₊ : ℝ) ^ 2) * ∑ u ∈ range U, ‖z u‖ ^ 2 := hLS
    _ ≤ ((U : ℝ) - 1 + 2 * Q ^ 2) * ∑ u ∈ range U, ‖z u‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ hS; linarith

/-- (LS) for the twisted vector `z_u e(-uθ)` (remark 3 after `P1:L6`): the right side is unchanged. -/
theorem large_sieve_LS_twisted (U : ℕ) (c : ℕ → ℂ) (θ : ℝ) {Q : ℝ} (hQ : 1 ≤ Q) (Ms : Finset ℕ)
    (hMs : ∀ m ∈ Ms, 1 ≤ m ∧ (m : ℝ) ≤ Q) :
    ∑ m ∈ Ms, ∑ k ∈ (range m).filter (fun k => Nat.Coprime k m),
        ‖∑ u ∈ range U, c u * ee (-((u : ℝ) * θ)) * ee ((k : ℝ) * u / m)‖ ^ 2 ≤
      ((U : ℝ) - 1 + 2 * Q ^ 2) * ∑ u ∈ range U, ‖c u‖ ^ 2 := by
  have h := large_sieve_LS U (fun u => c u * ee (-((u : ℝ) * θ))) hQ Ms hMs
  simp only [norm_mul, norm_ee, mul_one] at h
  exact h

end DigitSums.UstarTools

#print axioms DigitSums.UstarTools.harmonic_Ioc_le_log
#print axioms DigitSums.UstarTools.E1_harmonic_dyadic
#print axioms DigitSums.UstarTools.E2_harmonic
#print axioms DigitSums.UstarTools.E4_periodic_sum
#print axioms DigitSums.UstarTools.Cnt1_card_dyad
#print axioms DigitSums.UstarTools.Cnt2_periodic_sum
#print axioms DigitSums.UstarTools.E5_jordan
#print axioms DigitSums.UstarTools.E5_sin_ge_dist
#print axioms DigitSums.UstarTools.E5_cot_le_inv
#print axioms DigitSums.UstarTools.E5_mul_cot_le_one
#print axioms DigitSums.UstarTools.E6_gcd_sum
#print axioms DigitSums.UstarTools.tau_two_pow
#print axioms DigitSums.UstarTools.geom_sum_le
#print axioms DigitSums.UstarTools.geom_sum_le_Ioc
#print axioms DigitSums.UstarTools.orth_range
#print axioms DigitSums.UstarTools.sum_norm_dft_sq
#print axioms DigitSums.UstarTools.parseval
#print axioms DigitSums.UstarTools.parseval_unimodular
#print axioms DigitSums.UstarTools.gamma_le_half
#print axioms DigitSums.UstarTools.gamma_le_real
#print axioms DigitSums.UstarTools.L7_general
#print axioms DigitSums.UstarTools.L7_dyadic
#print axioms DigitSums.UstarTools.L7_MR15
#print axioms DigitSums.UstarTools.corr_neg
#print axioms DigitSums.UstarTools.fejerCorr_re_eq
#print axioms DigitSums.UstarTools.vdc_note
#print axioms DigitSums.UstarTools.vdc_bracket_nonneg
#print axioms DigitSums.UstarTools.vdc_real_support
#print axioms DigitSums.UstarTools.large_sieve_LS
#print axioms DigitSums.UstarTools.large_sieve_LS_twisted
#print axioms DigitSums.UstarTools.vdc_bracket_le_abs
#print axioms DigitSums.UstarTools.vdc_real_support_abs
#print axioms DigitSums.UstarTools.vaaler2D_step
