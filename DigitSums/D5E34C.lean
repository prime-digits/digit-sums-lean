/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Paper D5 §14, Theorem `thm:e34-C` (A long run at the bottom),
from `D5E34L2.thm_e34_L`, `D5FromUstarProof.parity_count`, and Huxley's 1972
short-interval prime number theorem (`Huxley1972`, stated as a named `Prop`
quoting [Hux72]).
-/
import DigitSums.D5E34L2
import Mathlib.NumberTheory.Chebyshev

open Finset Real BigOperators

namespace DigitSums.D5E34C

open DigitSums
open DigitSums.D5E34
open DigitSums.D5E34L2
open DigitSums.D5FromUstarProof

/-! ## 1. Named published input: Huxley's theorem (1972) -/

/-- Huxley's theorem on primes in short intervals (M. N. Huxley,
*On the difference between consecutive primes*, Invent. Math. 15 (1972), 164–170),
as quoted in Paper D5 §14 (`sec:e34-proofC`):
`ψ(x + y) - ψ(x) ∼ y` for `x^(7/12 + ε) ≤ y ≤ x`. -/
def Huxley1972 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ X₀ : ℝ, 0 < X₀ ∧
    ∀ x y : ℝ, X₀ ≤ x → x ^ ((7 : ℝ) / 12 + ε) ≤ y → y ≤ x →
      |Chebyshev.psi (x + y) - Chebyshev.psi x - y| ≤ δ * y

/-! ## 2. Definitions for `thm:e34-C` -/

/-- Number of odd `u < n` with `s(u) = s(n - u)`. -/
def Nodd (n : ℕ) : ℕ :=
  ((range n).filter (fun u => Odd u ∧ s u = s (n - u))).card

/-- Weighted prime count `∑_{p < n prime, s(p) = s(n - p)} log p`. -/
noncomputable def primeSum (n : ℕ) : ℝ :=
  ∑ p ∈ (range n).filter (fun p => p.Prime ∧ s p = s (n - p)),
    Real.log (p : ℝ)

/-- Excluded family 1: `n = 2^k - 1` with `k` odd. -/
def IsOddMersenne (n : ℕ) : Prop :=
  ∃ k : ℕ, Odd k ∧ n = 2 ^ k - 1

/-- Excluded family 2: `n = 4^j` (a power of 4). -/
def IsPow4 (n : ℕ) : Prop :=
  ∃ j : ℕ, n = 4 ^ j

/-- Parity-admissible top blocks `T` for `m' = m - 1 + b`. -/
def goodT (m' ℓ b : ℕ) : Finset ℕ :=
  (range (m' + 1)).filter (fun t =>
    Even ((s t : ℤ) - (s (m' - t) : ℤ) - ((ℓ + 1 - b : ℕ) : ℤ)))

/-- Target bottom digit sum `k_t = (ℓ + 1 - b - D_{m'}(t)) / 2`. -/
def kt (m' ℓ b t : ℕ) : ℤ :=
  (((ℓ + 1 - b : ℕ) : ℤ) - ((s t : ℤ) - (s (m' - t) : ℤ))) / 2

/-! ## 3. Digit-sum identities and exact `Nodd` / `primeSum` decompositions -/

lemma s_zero_local : s 0 = 0 := rfl

lemma s_pos_local {n : ℕ} (hn : 0 < n) : 1 ≤ s n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hkpos : 0 < k := by omega
      have hlt : k < n := by omega
      have : n = 2 * k := by omega
      rw [this, s_two_mul]; exact ih k hlt hkpos
    · rw [hk, s_two_mul_add_one]; omega

lemma s_two_pow_sub_one_sub {ℓ v : ℕ} (hv : v < 2 ^ ℓ) :
    s (2 ^ ℓ - 1 - v) + s v = ℓ := by
  induction ℓ generalizing v with
  | zero =>
    have hv0 : v = 0 := by omega
    subst hv0; simp [s_zero_local]
  | succ ℓ ih =>
    have hpow : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by ring
    have hv' : v / 2 < 2 ^ ℓ := by omega
    have hsub : 2 ^ (ℓ + 1) - 1 - v = 2 * (2 ^ ℓ - 1 - v / 2) + (1 - v % 2) := by omega
    have hs1 : s (2 ^ (ℓ + 1) - 1 - v) = s (2 ^ ℓ - 1 - v / 2) + (1 - v % 2) := by
      rw [hsub]
      rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
      · simp [h0, s_two_mul_add_one]
      · simp [h1, s_two_mul]
    have hs2 : s v = s (v / 2) + v % 2 := by
      have hv_eq : v = 2 * (v / 2) + v % 2 := (Nat.div_add_mod v 2).symm
      conv_lhs => rw [hv_eq]
      rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
      · simp [h0, s_two_mul]
      · simp [h1, s_two_mul_add_one]
    have hih := ih hv'
    omega

lemma s_two_pow_sub_odd {ℓ v : ℕ} (hℓ : 1 ≤ ℓ) (hv : v < 2 ^ ℓ) (hodd : Odd v) :
    s (2 ^ ℓ - v) + s v = ℓ + 1 := by
  obtain ⟨w, hw⟩ := hodd
  have hpow : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hℓ]
  have hw_lt : w < 2 ^ (ℓ - 1) := by omega
  have hsub : 2 ^ ℓ - v = 2 * (2 ^ (ℓ - 1) - 1 - w) + 1 := by omega
  rw [hsub, hw, s_two_mul_add_one, s_two_mul_add_one]
  have := s_two_pow_sub_one_sub hw_lt
  omega

lemma card_range_two_pow_s (m j : ℕ) :
    ((range (2 ^ m)).filter (fun w => s w = j)).card = m.choose j := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero =>
      have : (range 1).filter (fun w => s w = 0) = {0} := by
        ext w; simp only [mem_filter, mem_range, mem_singleton]; constructor
        · rintro ⟨hw, _⟩; omega
        · rintro rfl; exact ⟨by omega, s_zero_local⟩
      simpa using congrArg Finset.card this
    | succ j =>
      have : (range 1).filter (fun w => s w = j + 1) = ∅ := by
        rw [filter_eq_empty_iff]; intro w hw
        have hw0 : w = 0 := by simp [mem_range] at hw; omega
        subst hw0; simp [s_zero_local]
      simpa using congrArg Finset.card this
  | succ m ih =>
    cases j with
    | zero =>
      have hset : (range (2 ^ (m + 1))).filter (fun w => s w = 0) = {0} := by
        ext w; simp only [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨_, hsw⟩
          by_contra hne
          have := s_pos_local (Nat.pos_of_ne_zero hne)
          omega
        · rintro rfl
          exact ⟨by positivity, s_zero_local⟩
      rw [hset, card_singleton, Nat.choose_zero_right]
    | succ j =>
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have hsplit : (range (2 ^ (m + 1))).filter (fun w => s w = j + 1) =
          ((range (2 ^ m)).filter (fun w => s w = j + 1)).image (fun w => 2 * w) ∪
          ((range (2 ^ m)).filter (fun w => s w = j)).image (fun w => 2 * w + 1) := by
        ext x
        simp only [mem_filter, mem_range, mem_union, mem_image]
        constructor
        · rintro ⟨hx, hsx⟩
          rcases Nat.even_or_odd x with ⟨w, hw⟩ | ⟨w, hw⟩
          · left
            have hx2 : x = 2 * w := by omega
            refine ⟨w, ⟨by omega, ?_⟩, by omega⟩
            rw [hx2, s_two_mul] at hsx; exact hsx
          · right
            refine ⟨w, ⟨by omega, ?_⟩, by omega⟩
            rw [hw, s_two_mul_add_one] at hsx; omega
        · rintro (⟨w, ⟨hw, hsw⟩, rfl⟩ | ⟨w, ⟨hw, hsw⟩, rfl⟩)
          · exact ⟨by omega, by rw [s_two_mul]; exact hsw⟩
          · exact ⟨by omega, by rw [s_two_mul_add_one]; omega⟩
      rw [hsplit, card_union_of_disjoint]
      · rw [card_image_of_injective _ (fun a b h => by omega),
            card_image_of_injective _ (fun a b h => by omega),
            ih (j + 1), ih j, Nat.choose_succ_succ]
        ring
      · rw [disjoint_left]
        intro x hx1 hx2
        simp only [mem_image] at hx1 hx2
        rcases hx1 with ⟨a, _, rfl⟩
        rcases hx2 with ⟨b, _, hb⟩
        omega

lemma card_odd_mod_s {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℤ) :
    (((range (2 ^ ℓ)).filter (fun v => Odd v ∧ (s v : ℤ) = k)).card : ℝ) =
      (2 : ℝ) ^ (ℓ - 1) * b_ell ℓ k := by
  have hpow : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hℓ]
  by_cases hk : 1 ≤ k ∧ k ≤ (ℓ : ℤ)
  · have hbij : ((range (2 ^ ℓ)).filter (fun v => Odd v ∧ (s v : ℤ) = k)).card =
        ((range (2 ^ (ℓ - 1))).filter (fun w => s w = (k - 1).toNat)).card := by
      refine card_bij (fun v _ => v / 2) ?_ ?_ ?_
      · intro v hv
        simp only [mem_filter, mem_range] at hv ⊢
        rcases hv with ⟨hvlt, ⟨w, rfl⟩, hsk⟩
        have hsw : s (2 * w + 1) = s w + 1 := s_two_mul_add_one w
        have hdiv : (2 * w + 1) / 2 = w := by omega
        rw [hdiv]
        exact ⟨by omega, by omega⟩
      · intro v₁ hv₁ v₂ hv₂ hdiv
        simp only [mem_filter, mem_range] at hv₁ hv₂
        rcases hv₁.2.1 with ⟨w₁, rfl⟩
        rcases hv₂.2.1 with ⟨w₂, rfl⟩
        omega
      · intro w hw
        simp only [mem_filter, mem_range] at hw
        refine ⟨2 * w + 1, ?_, by omega⟩
        simp only [mem_filter, mem_range]
        refine ⟨by omega, ⟨w, rfl⟩, ?_⟩
        rw [s_two_mul_add_one]; omega
    rw [hbij, card_range_two_pow_s]
    unfold b_ell
    rw [ite_eq_left_iff.mpr (fun h => absurd hk h)]
    have hpos : (2 : ℝ) ^ (ℓ - 1) ≠ 0 := by positivity
    field_simp [hpos]
  · unfold b_ell
    rw [ite_eq_right_iff.mpr (fun h => absurd h hk), mul_zero]
    have hempty : (range (2 ^ ℓ)).filter (fun v => Odd v ∧ (s v : ℤ) = k) = ∅ := by
      rw [filter_eq_empty_iff]
      intro v hv
      simp only [mem_range] at hv
      rintro ⟨⟨w, rfl⟩, hsk⟩
      have hs1 : 1 ≤ s (2 * w + 1) := by rw [s_two_mul_add_one]; omega
      have hs2 : s (2 * w + 1) ≤ ℓ := by
        have := s_two_pow_sub_one_sub hv
        omega
      exact hk ⟨by omega, by omega⟩
    simp [hempty]

lemma s_eq_iff_block {ℓ m b u : ℕ} (hℓ : 1 ≤ ℓ) (hb : b ≤ 1) (hm : 1 ≤ m)
    (hu_lt : u < m * 2 ^ ℓ + b * (2 ^ ℓ - 1)) (hodd : Odd u) :
    let m' := m - 1 + b
    let t := u / 2 ^ ℓ
    let v := u % 2 ^ ℓ
    t ≤ m' ∧
    (s u = s (m * 2 ^ ℓ + b * (2 ^ ℓ - 1) - u) ↔
      t ∈ goodT m' ℓ b ∧ (s v : ℤ) = kt m' ℓ b t) := by
  intro m' t v
  have h2ℓ : 2 ≤ 2 ^ ℓ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
  have hv_lt : v < 2 ^ ℓ := Nat.mod_lt u (by omega)
  have hu_eq : u = t * 2 ^ ℓ + v := by
    have := Nat.div_add_mod u (2 ^ ℓ)
    dsimp only [t, v]; linarith
  have hv_odd : Odd v := by
    have hmod : v % 2 = u % 2 := Nat.mod_mod_of_dvd u (dvd_pow_self 2 (by omega))
    rcases hodd with ⟨w, hw⟩
    exact ⟨v / 2, by omega⟩
  have hn_le_m' : m * 2 ^ ℓ + b * (2 ^ ℓ - 1) ≤ (m' + 1) * 2 ^ ℓ := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
    · have : m' + 1 = m := by dsimp [m']; omega
      rw [this]; simp
    · have : m' = m := by dsimp [m']; omega
      rw [this, add_mul, one_mul, one_mul]; omega
  have ht_le : t ≤ m' := by
    have : t * 2 ^ ℓ < (m' + 1) * 2 ^ ℓ := by omega
    exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_right (by omega : 0 < 2 ^ ℓ)).mp this)
  refine ⟨ht_le, ?_⟩
  have hsu : s u = s t + s v := by
    rw [D5FromUstarProof.s_mod_div u ℓ, add_comm]
  have hs_diff : s (m * 2 ^ ℓ + b * (2 ^ ℓ - 1) - u) =
      s (m' - t) + (ℓ + 1 - b - s v) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
    · have hm'_eq : m = m' + 1 := by dsimp [m']; omega
      have hv_pos : 1 ≤ v := by rcases hv_odd with ⟨w, hw⟩; omega
      have hrem : m * 2 ^ ℓ + 0 * (2 ^ ℓ - 1) - u = (m' - t) * 2 ^ ℓ + (2 ^ ℓ - v) := by
        rw [hm'_eq, hu_eq]; simp only [zero_mul, add_zero]
        have : (m' + 1) * 2 ^ ℓ = (m' - t) * 2 ^ ℓ + t * 2 ^ ℓ + 2 ^ ℓ := by
          have : m' + 1 = (m' - t) + t + 1 := by omega
          rw [this]; ring
        omega
      rw [hrem, D5FromUstarProof.s_mod_div _ ℓ]
      have hlt' : 2 ^ ℓ - v < 2 ^ ℓ := by omega
      have hmod' : ((m' - t) * 2 ^ ℓ + (2 ^ ℓ - v)) % 2 ^ ℓ = 2 ^ ℓ - v := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt']
      have hdiv' : ((m' - t) * 2 ^ ℓ + (2 ^ ℓ - v)) / 2 ^ ℓ = m' - t := by
        rw [mul_comm (m' - t), Nat.mul_add_div (by omega : 0 < 2 ^ ℓ), Nat.div_eq_of_lt hlt', add_zero]
      rw [hmod', hdiv', add_comm]
      have hsv := s_two_pow_sub_odd hℓ hv_lt hv_odd
      omega
    · have hm'_eq : m' = m := by dsimp [m']; omega
      have hrem : m * 2 ^ ℓ + 1 * (2 ^ ℓ - 1) - u = (m' - t) * 2 ^ ℓ + (2 ^ ℓ - 1 - v) := by
        rw [hm'_eq, hu_eq]; simp only [one_mul]
        have : m * 2 ^ ℓ = (m - t) * 2 ^ ℓ + t * 2 ^ ℓ := by
          rw [← add_mul, Nat.sub_add_cancel (by omega)]
        omega
      rw [hrem, D5FromUstarProof.s_mod_div _ ℓ]
      have hlt' : 2 ^ ℓ - 1 - v < 2 ^ ℓ := by omega
      have hmod' : ((m' - t) * 2 ^ ℓ + (2 ^ ℓ - 1 - v)) % 2 ^ ℓ = 2 ^ ℓ - 1 - v := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt']
      have hdiv' : ((m' - t) * 2 ^ ℓ + (2 ^ ℓ - 1 - v)) / 2 ^ ℓ = m' - t := by
        rw [mul_comm (m' - t), Nat.mul_add_div (by omega : 0 < 2 ^ ℓ), Nat.div_eq_of_lt hlt', add_zero]
      rw [hmod', hdiv', add_comm]
      have hsv := s_two_pow_sub_one_sub hv_lt
      omega
  have hsv_le : s v ≤ ℓ + 1 - b := by
    have := s_two_pow_sub_one_sub hv_lt
    omega
  rw [hsu, hs_diff]
  simp only [goodT, kt, mem_filter, mem_range]
  constructor
  · intro heq
    have hint : (s t : ℤ) - (s (m' - t) : ℤ) - ((ℓ + 1 - b : ℕ) : ℤ) =
        -2 * (s v : ℤ) := by omega
    refine ⟨⟨by omega, ⟨-(s v : ℤ), by omega⟩⟩, ?_⟩
    omega
  · rintro ⟨⟨_, ⟨r, hr⟩⟩, hkv⟩
    omega

lemma two_mul_Nodd_eq {ℓ m b : ℕ} (hℓ : 1 ≤ ℓ) (hb : b ≤ 1) (hm : 1 ≤ m) :
    let n := m * 2 ^ ℓ + b * (2 ^ ℓ - 1)
    let m' := m - 1 + b
    2 * (Nodd n : ℝ) = ∑ t ∈ goodT m' ℓ b, (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t) := by
  intro n m'
  have h2ℓ : 2 ≤ 2 ^ ℓ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
  have hcard : Nodd n = ∑ t ∈ goodT m' ℓ b,
      ((range (2 ^ ℓ)).filter (fun v => Odd v ∧ (s v : ℤ) = kt m' ℓ b t)).card := by
    have hcard_img : ∑ t ∈ goodT m' ℓ b,
        ((range (2 ^ ℓ)).filter (fun v => Odd v ∧ (s v : ℤ) = kt m' ℓ b t)).card =
        ∑ t ∈ goodT m' ℓ b,
        (((range (2 ^ ℓ)).filter (fun v => Odd v ∧ (s v : ℤ) = kt m' ℓ b t)).image (fun v => (t, v))).card := by
      refine Finset.sum_congr rfl fun t _ => ?_
      exact (card_image_of_injective _ (fun a b h => congrArg Prod.snd h)).symm
    rw [hcard_img]
    unfold Nodd
    rw [← card_biUnion]
    · refine card_bij (fun u _ => (u / 2 ^ ℓ, u % 2 ^ ℓ)) ?_ ?_ ?_
      · intro u hu
        simp only [mem_filter, mem_range] at hu
        rcases hu with ⟨hult, hodd, hseq⟩
        have hblk := s_eq_iff_block hℓ hb hm hult hodd
        simp only [mem_biUnion]
        refine ⟨u / 2 ^ ℓ, (hblk.2.mp hseq).1, ?_⟩
        simp only [mem_image, mem_filter, mem_range]
        refine ⟨u % 2 ^ ℓ, ⟨Nat.mod_lt u (by omega), ?_, (hblk.2.mp hseq).2⟩, rfl⟩
        have hmod : (u % 2 ^ ℓ) % 2 = u % 2 := Nat.mod_mod_of_dvd u (dvd_pow_self 2 (by omega))
        rcases hodd with ⟨w, hw⟩
        exact ⟨(u % 2 ^ ℓ) / 2, by omega⟩
      · intro u₁ _ u₂ _ hpair
        have h1 : u₁ / 2 ^ ℓ = u₂ / 2 ^ ℓ := congrArg Prod.fst hpair
        have h2 : u₁ % 2 ^ ℓ = u₂ % 2 ^ ℓ := congrArg Prod.snd hpair
        have := Nat.div_add_mod u₁ (2 ^ ℓ)
        have := Nat.div_add_mod u₂ (2 ^ ℓ)
        nlinarith
      · intro p hp
        simp only [mem_biUnion, mem_image, mem_filter, mem_range] at hp
        rcases hp with ⟨t, ht, v, ⟨hvlt, hvodd, hvk⟩, rfl⟩
        refine ⟨t * 2 ^ ℓ + v, ?_, ?_⟩
        · simp only [mem_filter, mem_range]
          have ht_le : t ≤ m' := by
            simp only [goodT, mem_filter, mem_range] at ht; omega
          have hu_odd : Odd (t * 2 ^ ℓ + v) := by
            rcases hvodd with ⟨w, hw⟩
            have h2 : 2 ∣ 2 ^ ℓ := dvd_pow_self 2 (by omega)
            obtain ⟨q, hq⟩ := h2
            exact ⟨t * q + w, by nlinarith⟩
          have hu_lt : t * 2 ^ ℓ + v < n := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
            · have hm'_eq : m' + 1 = m := by dsimp [m']; omega
              dsimp [n]
              have : t + 1 ≤ m := by omega
              nlinarith
            · have hm'_eq : m' = m := by dsimp [m']; omega
              by_contra hge
              dsimp [n] at hge ⊢
              have ht_eq : t = m := by nlinarith
              have hv_eq : v = 2 ^ ℓ - 1 := by
                rw [ht_eq] at hge; omega
              have hsv : s v = ℓ := by
                have := s_two_pow_sub_one_sub (by omega : 0 < 2 ^ ℓ)
                rw [s_zero_local, add_zero] at this
                rwa [hv_eq]
              have hsm : 1 ≤ s m := s_pos_local (by omega)
              have hkt_lt : kt m' ℓ 1 t < (ℓ : ℤ) := by
                simp only [kt, hm'_eq, ht_eq, Nat.sub_self, s_zero_local]
                omega
              omega
          refine ⟨hu_lt, hu_odd, ?_⟩
          have hblk := s_eq_iff_block hℓ hb hm hu_lt hu_odd
          have hdiv : (t * 2 ^ ℓ + v) / 2 ^ ℓ = t := by
            rw [mul_comm t, Nat.mul_add_div (by omega : 0 < 2 ^ ℓ), Nat.div_eq_of_lt hvlt, add_zero]
          have hmod : (t * 2 ^ ℓ + v) % 2 ^ ℓ = v := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hvlt]
          rw [hblk.2, hdiv, hmod]
          exact ⟨ht, hvk⟩
        · ext
          · change (t * 2 ^ ℓ + v) / 2 ^ ℓ = t
            rw [mul_comm t, Nat.mul_add_div (by omega : 0 < 2 ^ ℓ), Nat.div_eq_of_lt hvlt, add_zero]
          · change (t * 2 ^ ℓ + v) % 2 ^ ℓ = v
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hvlt]
    · intro t₁ _ t₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro p hp1 hp2
      simp only [mem_image] at hp1 hp2
      rcases hp1 with ⟨v₁, _, rfl⟩
      rcases hp2 with ⟨v₂, _, h2⟩
      exact hne (congrArg Prod.fst h2).symm
  rw [hcard, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [card_odd_mod_s hℓ (kt m' ℓ b t)]
  have hpow : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hℓ]
  rw [hpow]; ring

lemma primeSum_sub_sum_Ht {ℓ m b : ℕ} (hℓ : 2 ≤ ℓ) (hb : b ≤ 1) (hm : 1 ≤ m) :
    let n := m * 2 ^ ℓ + b * (2 ^ ℓ - 1)
    let m' := m - 1 + b
    |primeSum n - ∑ t ∈ goodT m' ℓ b, Ht ℓ t (kt m' ℓ b t)| ≤ Real.log 2 := by
  intro n m'
  have hℓ1 : 1 ≤ ℓ := by omega
  have h2ℓ : 4 ≤ 2 ^ ℓ := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
  let P := (range n).filter (fun p => p.Prime ∧ s p = s (n - p))
  let Podd := P.filter (fun p => p ≠ 2)
  let Q := (goodT m' ℓ b).biUnion (fun t =>
    (Ico (t * 2 ^ ℓ) ((t + 1) * 2 ^ ℓ)).filter
      (fun p => p.Prime ∧ (s (p % 2 ^ ℓ) : ℤ) = kt m' ℓ b t))
  have hsum_Ht : ∑ t ∈ goodT m' ℓ b, Ht ℓ t (kt m' ℓ b t) =
      ∑ p ∈ Q, Real.log (p : ℝ) := by
    dsimp [Q]
    rw [Finset.sum_biUnion]
    · rfl
    · intro t₁ _ t₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro p hp1 hp2
      simp only [mem_filter, mem_Ico] at hp1 hp2
      have h1 : p / 2 ^ ℓ = t₁ := Nat.div_eq_of_lt_le hp1.1.1 hp1.1.2
      have h2 : p / 2 ^ ℓ = t₂ := Nat.div_eq_of_lt_le hp2.1.1 hp2.1.2
      omega
  let Qodd := Q.filter (fun p => p ≠ 2)
  have hPQ : Podd = Qodd := by
    ext p
    simp only [Podd, Qodd, P, Q, mem_filter, mem_range, mem_biUnion, mem_Ico]
    constructor
    · rintro ⟨⟨hplt, hprime, hseq⟩, hne2⟩
      have hodd : Odd p := hprime.odd_of_ne_two hne2
      have hblk := s_eq_iff_block hℓ1 hb hm hplt hodd
      refine ⟨⟨p / 2 ^ ℓ, (hblk.2.mp hseq).1, ⟨?_, ?_⟩, hprime, (hblk.2.mp hseq).2⟩, hne2⟩
      · exact Nat.div_mul_le_self p (2 ^ ℓ)
      · have := Nat.div_add_mod p (2 ^ ℓ)
        have := Nat.mod_lt p (by omega : 0 < 2 ^ ℓ)
        nlinarith
    · rintro ⟨⟨t, ht, ⟨hlo, hhi⟩, hprime, hsk⟩, hne2⟩
      have hodd : Odd p := hprime.odd_of_ne_two hne2
      have hdiv : p / 2 ^ ℓ = t := Nat.div_eq_of_lt_le hlo hhi
      have ht_le : t ≤ m' := by simp only [goodT, mem_filter, mem_range] at ht; omega
      have hplt : p < n := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
        · have hm'_eq : m' + 1 = m := by dsimp [m']; omega
          dsimp [n]; simp only [zero_mul, add_zero]
          exact lt_of_lt_of_le hhi (Nat.mul_le_mul_right _ (by omega))
        · have hm'_eq : m' = m := by dsimp [m']; omega
          by_contra hge
          dsimp [n] at hge ⊢
          have ht_eq : t = m := by nlinarith
          have hp_eq : p = m * 2 ^ ℓ + (2 ^ ℓ - 1) := by
            have h1 : p < m * 2 ^ ℓ + 2 ^ ℓ := by rw [ht_eq, add_mul, one_mul] at hhi; exact hhi
            omega
          have hv_eq : p % 2 ^ ℓ = 2 ^ ℓ - 1 := by
            have := Nat.div_add_mod p (2 ^ ℓ)
            nlinarith
          have hsv : s (p % 2 ^ ℓ) = ℓ := by
            have := s_two_pow_sub_one_sub (by omega : 0 < 2 ^ ℓ)
            rw [s_zero_local, add_zero] at this
            rwa [hv_eq]
          have hsm : 1 ≤ s m := s_pos_local (by omega)
          have hkt_lt : kt m' ℓ 1 t < (ℓ : ℤ) := by
            simp only [kt, hm'_eq, ht_eq, Nat.sub_self, s_zero_local]; omega
          omega
      have hblk := s_eq_iff_block hℓ1 hb hm hplt hodd
      refine ⟨⟨hplt, hprime, ?_⟩, hne2⟩
      rw [hblk.2, hdiv]
      exact ⟨ht, hsk⟩
  have hP_split : primeSum n = (∑ p ∈ Podd, Real.log (p : ℝ)) +
      (if 2 ∈ P then Real.log 2 else 0) := by
    unfold primeSum
    change ∑ p ∈ P, Real.log (p : ℝ) = _
    by_cases h2 : 2 ∈ P
    · rw [if_pos h2, ← Finset.sum_erase_add P _ h2]
      have : Podd = P.erase 2 := by ext x; simp [Podd, and_comm]
      rw [this]; norm_num
    · rw [if_neg h2, add_zero]
      have : Podd = P := by
        ext x; simp only [Podd, mem_filter, and_iff_left_iff_imp]
        intro hx h2x; exact h2 (h2x ▸ hx)
      rw [this]
  have hQ_split : ∑ t ∈ goodT m' ℓ b, Ht ℓ t (kt m' ℓ b t) =
      (∑ p ∈ Qodd, Real.log (p : ℝ)) + (if 2 ∈ Q then Real.log 2 else 0) := by
    rw [hsum_Ht]
    by_cases h2 : 2 ∈ Q
    · rw [if_pos h2, ← Finset.sum_erase_add Q _ h2]
      have : Qodd = Q.erase 2 := by ext x; simp [Qodd, and_comm]
      rw [this]; norm_num
    · rw [if_neg h2, add_zero]
      have : Qodd = Q := by
        ext x; simp only [Qodd, mem_filter, and_iff_left_iff_imp]
        intro hx h2x; exact h2 (h2x ▸ hx)
      rw [this]
  rw [hP_split, hQ_split, hPQ]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  split_ifs <;> simp [abs_of_nonneg hlog2, hlog2]

/-! ## 4. Elementary binomial lower bound for `b_ell ℓ k` -/

lemma choose_central_sq_ge (n : ℕ) :
    16 ^ n ≤ (4 * n + 1) * ((2 * n).choose n) ^ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hrec : (n + 1) * (2 * (n + 1)).choose (n + 1) =
        2 * (2 * n + 1) * (2 * n).choose n := by
      have h2n : 2 * (n + 1) = 2 * n + 2 := by ring
      rw [h2n]
      have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
        have := Nat.choose_symm (by omega : n ≤ 2 * n + 1)
        have hsub : 2 * n + 1 - n = n + 1 := by omega
        rwa [hsub] at this
      have htop : (2 * n + 2).choose (n + 1) = 2 * (2 * n + 1).choose n := by
        rw [Nat.choose_succ_succ, hsym]; ring
      rw [htop]
      have hmid : (n + 1) * (2 * n + 1).choose n = (2 * n + 1) * (2 * n).choose n := by
        cases n with
        | zero => norm_num
        | succ k =>
          have h1 : (2 * (k + 1) + 1).choose (k + 1) =
              (2 * (k + 1)).choose k + (2 * (k + 1)).choose (k + 1) :=
            Nat.choose_succ_succ (2 * (k + 1)) k
          have h2 : (2 * (k + 1)).choose (k + 1) * (k + 1) =
              (2 * (k + 1)).choose k * (k + 2) := by
            have := Nat.choose_succ_right_eq (2 * (k + 1)) k
            have hsub : 2 * (k + 1) - k = k + 2 := by omega
            rwa [hsub] at this
          rw [h1]; nlinarith
      linarith
    have hsq : (n + 1) ^ 2 * ((2 * (n + 1)).choose (n + 1)) ^ 2 =
        4 * (2 * n + 1) ^ 2 * ((2 * n).choose n) ^ 2 := by
      calc (n + 1) ^ 2 * ((2 * (n + 1)).choose (n + 1)) ^ 2
          = ((n + 1) * (2 * (n + 1)).choose (n + 1)) ^ 2 := by ring
        _ = (2 * (2 * n + 1) * (2 * n).choose n) ^ 2 := by rw [hrec]
        _ = 4 * (2 * n + 1) ^ 2 * ((2 * n).choose n) ^ 2 := by ring
    have hpoly : 4 * (n + 1) ^ 2 * (4 * n + 1) ≤ (4 * (n + 1) + 1) * (2 * n + 1) ^ 2 := by
      nlinarith
    have hstep : (n + 1) ^ 2 * 16 ^ (n + 1) ≤
        (n + 1) ^ 2 * ((4 * (n + 1) + 1) * ((2 * (n + 1)).choose (n + 1)) ^ 2) := by
      calc (n + 1) ^ 2 * 16 ^ (n + 1)
          = 16 * (n + 1) ^ 2 * 16 ^ n := by rw [pow_succ]; ring
        _ ≤ 16 * (n + 1) ^ 2 * ((4 * n + 1) * ((2 * n).choose n) ^ 2) :=
            Nat.mul_le_mul_left _ ih
        _ = 4 * (4 * (n + 1) ^ 2 * (4 * n + 1)) * ((2 * n).choose n) ^ 2 := by ring
        _ ≤ 4 * ((4 * (n + 1) + 1) * (2 * n + 1) ^ 2) * ((2 * n).choose n) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hpoly)
        _ = (4 * (n + 1) + 1) * (4 * (2 * n + 1) ^ 2 * ((2 * n).choose n) ^ 2) := by ring
        _ = (4 * (n + 1) + 1) * ((n + 1) ^ 2 * ((2 * (n + 1)).choose (n + 1)) ^ 2) := by rw [hsq]
        _ = (n + 1) ^ 2 * ((4 * (n + 1) + 1) * ((2 * (n + 1)).choose (n + 1)) ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hstep (by positivity)

lemma choose_middle_lower (m : ℕ) :
    (1 : ℝ) / (2 * Real.sqrt (2 * (m : ℝ) + 1)) ≤ (m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m := by
  have hsqrt_pos : 0 < Real.sqrt (2 * (m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rcases Nat.even_or_odd m with ⟨n, hn⟩ | ⟨n, hn⟩
  · have hm : m = 2 * n := by omega
    subst hm
    have hdiv : 2 * n / 2 = n := by omega
    rw [hdiv]
    have hnat : (16 : ℝ) ^ n ≤ (4 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) ^ 2 := by
      exact_mod_cast choose_central_sq_ge n
    have h16 : (16 : ℝ) ^ n = ((2 : ℝ) ^ (2 * n)) ^ 2 := by
      rw [← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]; congr 1; ring
    rw [h16] at hnat
    have hle : (2 : ℝ) ^ (2 * n) ≤
        Real.sqrt (2 * ((2 * n : ℕ) : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
      have hsq : ((2 : ℝ) ^ (2 * n)) ^ 2 ≤
          (Real.sqrt (2 * ((2 * n : ℕ) : ℝ) + 1) * ((2 * n).choose n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; linarith
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · subst hn
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [hdiv]
    have hge : (2 * n).choose n ≤ (2 * n + 1).choose n :=
      Nat.choose_le_choose n (by omega)
    have hnat : (16 : ℝ) ^ n ≤ (4 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) ^ 2 := by
      exact_mod_cast choose_central_sq_ge n
    have h16 : (16 : ℝ) ^ n = ((2 : ℝ) ^ (2 * n)) ^ 2 := by
      rw [← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]; congr 1; ring
    rw [h16] at hnat
    have hle1 : (2 : ℝ) ^ (2 * n) ≤
        Real.sqrt (4 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
      have hsq : ((2 : ℝ) ^ (2 * n)) ^ 2 ≤
          (Real.sqrt (4 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hnat
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at this
    have hsq_mono : Real.sqrt (4 * (n : ℝ) + 1) ≤ Real.sqrt (2 * ((2 * n + 1 : ℕ) : ℝ) + 1) := by
      apply Real.sqrt_le_sqrt; push_cast; linarith
    have hge_r : ((2 * n).choose n : ℝ) ≤ ((2 * n + 1).choose n : ℝ) := by exact_mod_cast hge
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    nlinarith

lemma one_sub_ge_exp_neg_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h3 : 1 ≤ (1 - x) * Real.exp (2 * x) := by nlinarith
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)

lemma choose_ratio_lower {m d : ℕ} (hd : 4 * d + 4 ≤ m / 2) :
    Real.exp (-2 * ((d : ℝ) * (d + 1)) / ((m / 2 : ℕ) : ℝ)) * (m.choose (m / 2) : ℝ) ≤
      (m.choose (m / 2 - d) : ℝ) := by
  set h := m / 2
  have hh_pos : 0 < (h : ℝ) := by
    have : 4 ≤ h := by omega
    exact_mod_cast (by omega : 0 < h)
  induction d with
  | zero => simp
  | succ d ih =>
    have hd' : 4 * d + 4 ≤ h := by omega
    have hih := ih hd'
    have hstep_nat : (m - (h - d) + 1) * m.choose (h - (d + 1)) =
        (h - d) * m.choose (h - d) := by
      have h1 := Nat.choose_succ_right_eq m (h - (d + 1))
      have h2 : h - (d + 1) + 1 = h - d := by omega
      have h3 : m - (h - (d + 1)) = m - (h - d) + 1 := by omega
      rw [h2, h3] at h1
      linarith
    have hstep_r : ((m - (h - d) + 1 : ℕ) : ℝ) * (m.choose (h - (d + 1)) : ℝ) =
        ((h - d : ℕ) : ℝ) * (m.choose (h - d) : ℝ) := by exact_mod_cast hstep_nat
    have hden_le : ((m - (h - d) + 1 : ℕ) : ℝ) ≤ (h : ℝ) + (d : ℝ) + 2 := by
      have : m - (h - d) + 1 ≤ h + d + 2 := by omega
      exact_mod_cast this
    have hnum_eq : ((h - d : ℕ) : ℝ) = (h : ℝ) - (d : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    have hfrac : 1 - (2 * (d : ℝ) + 2) / (h : ℝ) ≤
        ((h - d : ℕ) : ℝ) / ((m - (h - d) + 1 : ℕ) : ℝ) := by
      have hden_pos : 0 < ((m - (h - d) + 1 : ℕ) : ℝ) := by positivity
      rw [show 1 - (2 * (d : ℝ) + 2) / (h : ℝ) = ((h : ℝ) - (2 * (d : ℝ) + 2)) / (h : ℝ) by
        field_simp [ne_of_gt hh_pos]]
      rw [div_le_div_iff₀ hh_pos hden_pos, hnum_eq]
      have hsub_pos : 0 ≤ (h : ℝ) - (2 * (d : ℝ) + 2) := by
        have : 2 * d + 2 ≤ h := by omega
        have : (2 * d + 2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    have hx_le : (2 * (d : ℝ) + 2) / (h : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hh_pos]
      have : 4 * d + 4 ≤ h := by omega
      have : (4 * d + 4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast this
      linarith
    have hexp_step : Real.exp (-2 * ((2 * (d : ℝ) + 2) / (h : ℝ))) ≤
        ((h - d : ℕ) : ℝ) / ((m - (h - d) + 1 : ℕ) : ℝ) :=
      le_trans (one_sub_ge_exp_neg_two (by positivity) hx_le) hfrac
    have hchoose_step : Real.exp (-2 * ((2 * (d : ℝ) + 2) / (h : ℝ))) *
        (m.choose (h - d) : ℝ) ≤ (m.choose (h - (d + 1)) : ℝ) := by
      have hden_pos : 0 < ((m - (h - d) + 1 : ℕ) : ℝ) := by positivity
      have : ((h - d : ℕ) : ℝ) / ((m - (h - d) + 1 : ℕ) : ℝ) * (m.choose (h - d) : ℝ) =
          (m.choose (h - (d + 1)) : ℝ) := by
        rw [div_mul_eq_mul_div, ← hstep_r, mul_div_cancel_left₀ _ (ne_of_gt hden_pos)]
      rw [← this]
      exact mul_le_mul_of_nonneg_right hexp_step (Nat.cast_nonneg _)
    have hexp_eq : Real.exp (-2 * (((d + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) + 1)) / (h : ℝ)) =
        Real.exp (-2 * ((2 * (d : ℝ) + 2) / (h : ℝ))) *
        Real.exp (-2 * ((d : ℝ) * (d + 1)) / (h : ℝ)) := by
      rw [← Real.exp_add]
      congr 1; push_cast; ring
    rw [hexp_eq, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hih (Real.exp_nonneg _)) hchoose_step

lemma b_ell_lower {ℓ : ℕ} {k : ℤ} (hℓ : 1000 ≤ ℓ)
    (hk : |(k : ℝ) - ((ℓ : ℝ) + 1) / 2| ≤ 3 * Real.sqrt (ℓ : ℝ)) :
    Real.exp (-50) / (4 * Real.sqrt (ℓ : ℝ)) ≤ b_ell ℓ k := by
  set m := ℓ - 1
  have hm : 999 ≤ m := by omega
  have hm_r : (m : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hsqrt_le : Real.sqrt (ℓ : ℝ) ≤ (ℓ : ℝ) / 30 := by
    have : (ℓ : ℝ) ≤ ((ℓ : ℝ) / 30) ^ 2 := by
      have hℓr : (1000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      nlinarith
    have := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_sq (by positivity)] at this
  have hk_bounds : 1 ≤ k ∧ k ≤ (ℓ : ℤ) := by
    have hℓr : (1000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have h1 : -3 * Real.sqrt (ℓ : ℝ) ≤ (k : ℝ) - ((ℓ : ℝ) + 1) / 2 := by
      linarith [(abs_le.mp hk).1]
    have h2 : (k : ℝ) - ((ℓ : ℝ) + 1) / 2 ≤ 3 * Real.sqrt (ℓ : ℝ) := (abs_le.mp hk).2
    constructor
    · have : (1 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast this
    · have : (k : ℝ) ≤ (ℓ : ℝ) := by linarith
      exact_mod_cast this
  unfold b_ell
  rw [ite_eq_left_iff.mpr (fun h => absurd hk_bounds h)]
  set j := (k - 1).toNat
  have hj_le : j ≤ m := by omega
  have hj_r : (j : ℝ) = (k : ℝ) - 1 := by
    have : k = (j : ℤ) + 1 := by omega
    have : (k : ℝ) = ((j : ℤ) : ℝ) + 1 := by exact_mod_cast this
    push_cast at this; linarith
  set j' := if j ≤ m / 2 then j else m - j
  have hch_eq : m.choose j = m.choose j' := by
    dsimp [j']
    split_ifs with h
    · rfl
    · exact (Nat.choose_symm hj_le).symm
  rw [hch_eq]
  have hj'_le : j' ≤ m / 2 := by dsimp [j']; split_ifs <;> omega
  set d := m / 2 - j'
  have hj'_eq : j' = m / 2 - d := by omega
  rw [hj'_eq]
  have hd_r : (d : ℝ) ≤ 3 * Real.sqrt (ℓ : ℝ) + 1 := by
    have hhm : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
      have : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
      have : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    have hhm2 : (m : ℝ) / 2 - 1 ≤ ((m / 2 : ℕ) : ℝ) := by
      have : m ≤ 2 * (m / 2) + 1 := by omega
      have : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have habs : |(j : ℝ) - (m : ℝ) / 2| ≤ 3 * Real.sqrt (ℓ : ℝ) := by
      have : (j : ℝ) - (m : ℝ) / 2 = (k : ℝ) - ((ℓ : ℝ) + 1) / 2 := by linarith
      rwa [this]
    have hd_eq : (d : ℝ) = ((m / 2 : ℕ) : ℝ) - (j' : ℝ) := by rw [Nat.cast_sub hj'_le]
    dsimp [j'] at hd_eq
    split_ifs at hd_eq with h
    · linarith [(abs_le.mp habs).1]
    · rw [Nat.cast_sub hj_le] at hd_eq
      linarith [(abs_le.mp habs).2]
  have hd_cond : 4 * d + 4 ≤ m / 2 := by
    have hℓr : (1000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hhm2 : (m : ℝ) / 2 - 1 ≤ ((m / 2 : ℕ) : ℝ) := by
      have : m ≤ 2 * (m / 2) + 1 := by omega
      have : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have : (4 * (d : ℝ) + 4) ≤ ((m / 2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hrat := choose_ratio_lower hd_cond
  have hmid := choose_middle_lower m
  have hexp_le : -50 ≤ -2 * ((d : ℝ) * (d + 1)) / ((m / 2 : ℕ) : ℝ) := by
    have hℓr : (1000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hh_pos : 0 < ((m / 2 : ℕ) : ℝ) := by
      have : 4 ≤ m / 2 := by omega
      exact_mod_cast (by omega : 0 < m / 2)
    have hhm2 : (ℓ : ℝ) / 2 - 2 ≤ ((m / 2 : ℕ) : ℝ) := by
      have : ℓ - 1 ≤ 2 * (m / 2) + 1 := by omega
      have : ((ℓ - 1 : ℕ) : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at this; norm_num at this; linarith
    have hsq_ell : (Real.sqrt (ℓ : ℝ)) ^ 2 = (ℓ : ℝ) := Real.sq_sqrt (by positivity)
    have h1 : 1 ≤ Real.sqrt (ℓ : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    have hd_sq : (d : ℝ) * ((d : ℝ) + 1) ≤ 20 * (ℓ : ℝ) := by
      have : (d : ℝ) ≤ 4 * Real.sqrt (ℓ : ℝ) := by linarith
      have : (d : ℝ) + 1 ≤ 5 * Real.sqrt (ℓ : ℝ) := by linarith
      nlinarith [Real.sqrt_nonneg (ℓ : ℝ)]
    rw [le_div_iff₀ hh_pos]
    nlinarith
  have hexp50 : Real.exp (-50) ≤ Real.exp (-2 * ((d : ℝ) * (d + 1)) / ((m / 2 : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr hexp_le
  have hsqrt_cmp : 2 * Real.sqrt (2 * (m : ℝ) + 1) ≤ 4 * Real.sqrt (ℓ : ℝ) := by
    have : 2 * (m : ℝ) + 1 ≤ 4 * (ℓ : ℝ) := by linarith
    have h1 : Real.sqrt (2 * (m : ℝ) + 1) ≤ Real.sqrt (4 * (ℓ : ℝ)) := Real.sqrt_le_sqrt this
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    linarith
  have hmid2 : (1 : ℝ) / (4 * Real.sqrt (ℓ : ℝ)) ≤ (m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m := by
    refine le_trans ?_ hmid
    exact one_div_le_one_div_of_le (by positivity) hsqrt_cmp
  calc Real.exp (-50) / (4 * Real.sqrt (ℓ : ℝ))
      = Real.exp (-50) * (1 / (4 * Real.sqrt (ℓ : ℝ))) := by ring
    _ ≤ Real.exp (-2 * ((d : ℝ) * (d + 1)) / ((m / 2 : ℕ) : ℝ)) *
          ((m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m) :=
        mul_le_mul hexp50 hmid2 (by positivity) (Real.exp_nonneg _)
    _ = (Real.exp (-2 * ((d : ℝ) * (d + 1)) / ((m / 2 : ℕ) : ℝ)) * (m.choose (m / 2) : ℝ)) /
          (2 : ℝ) ^ m := by ring
    _ ≤ (m.choose (m / 2 - d) : ℝ) / (2 : ℝ) ^ m :=
        div_le_div_of_nonneg_right hrat (by positivity)

/-! ## 5. Variance / Chebyshev bound on `D_{m'}(t)` and lower bound on `2 Nodd n` -/

lemma sum_s_var_two_pow (a : ℕ) :
    ∑ t ∈ range (2 ^ a), ((s t : ℝ) - (a : ℝ) / 2) ^ 2 =
      (a : ℝ) / 4 * (2 : ℝ) ^ a := by
  induction a with
  | zero => simp [s_zero_local]
  | succ a ih =>
    have hsplit : ∑ t ∈ range (2 ^ (a + 1)), ((s t : ℝ) - ((a + 1 : ℕ) : ℝ) / 2) ^ 2 =
        ∑ t ∈ range (2 ^ a),
          (((s (2 * t) : ℝ) - ((a + 1 : ℕ) : ℝ) / 2) ^ 2 +
           ((s (2 * t + 1) : ℝ) - ((a + 1 : ℕ) : ℝ) / 2) ^ 2) := by
      rw [pow_succ', D5FromUstarProof.sum_range_two_mul]
    rw [hsplit]
    have hsimp : ∀ t, ((s (2 * t) : ℝ) - ((a + 1 : ℕ) : ℝ) / 2) ^ 2 +
        ((s (2 * t + 1) : ℝ) - ((a + 1 : ℕ) : ℝ) / 2) ^ 2 =
        2 * ((s t : ℝ) - (a : ℝ) / 2) ^ 2 + 1 / 2 := by
      intro t
      rw [s_two_mul, s_two_mul_add_one]
      push_cast; ring
    simp_rw [hsimp, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast; rw [pow_succ]; ring

lemma sum_D_sq_le {m' A : ℕ} (hm' : m' < 2 ^ A) :
    ∑ t ∈ range (m' + 1), ((s t : ℝ) - (s (m' - t) : ℝ)) ^ 2 ≤
      2 * (A : ℝ) * ((m' : ℝ) + 1) := by
  by_cases hm0 : m' = 0
  · subst hm0; simp
  · set a := Nat.log 2 m' + 1
    have ha_le : a ≤ A := by
      have : Nat.log 2 m' < A := (Nat.log_lt_iff_lt_pow (by norm_num) hm0).mpr hm'
      omega
    have hm'_lt : m' < 2 ^ a := Nat.lt_pow_succ_log_self (by norm_num) m'
    have h2a_le : 2 ^ a ≤ 2 * (m' + 1) := by
      have h1 : 2 ^ (Nat.log 2 m') ≤ m' := Nat.pow_log_le_self 2 hm0
      dsimp [a]; rw [pow_succ]; omega
    have hsum1 : ∑ t ∈ range (m' + 1), ((s t : ℝ) - (a : ℝ) / 2) ^ 2 ≤
        (a : ℝ) / 2 * ((m' : ℝ) + 1) := by
      calc ∑ t ∈ range (m' + 1), ((s t : ℝ) - (a : ℝ) / 2) ^ 2
          ≤ ∑ t ∈ range (2 ^ a), ((s t : ℝ) - (a : ℝ) / 2) ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
            intro t ht; simp only [mem_range] at ht ⊢; omega
        _ = (a : ℝ) / 4 * (2 : ℝ) ^ a := sum_s_var_two_pow a
        _ ≤ (a : ℝ) / 4 * (2 * ((m' : ℝ) + 1)) := by
            have h2r : (2 : ℝ) ^ a ≤ 2 * ((m' : ℝ) + 1) := by exact_mod_cast h2a_le
            exact mul_le_mul_of_nonneg_left h2r (by positivity)
        _ = (a : ℝ) / 2 * ((m' : ℝ) + 1) := by ring
    have hsum2 : ∑ t ∈ range (m' + 1), ((s (m' - t) : ℝ) - (a : ℝ) / 2) ^ 2 =
        ∑ t ∈ range (m' + 1), ((s t : ℝ) - (a : ℝ) / 2) ^ 2 := by
      refine Finset.sum_bij (fun t _ => m' - t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [mem_range] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ h; simp only [mem_range] at ht₁ ht₂; omega
      · intro u hu; simp only [mem_range] at hu; exact ⟨m' - u, mem_range.mpr (by omega), by omega⟩
      · intro t _; rfl
    calc ∑ t ∈ range (m' + 1), ((s t : ℝ) - (s (m' - t) : ℝ)) ^ 2
        ≤ ∑ t ∈ range (m' + 1),
            (2 * ((s t : ℝ) - (a : ℝ) / 2) ^ 2 +
             2 * ((s (m' - t) : ℝ) - (a : ℝ) / 2) ^ 2) := by
          refine Finset.sum_le_sum fun t _ => ?_
          nlinarith [sq_nonneg (((s t : ℝ) - (a : ℝ) / 2) +
            ((s (m' - t) : ℝ) - (a : ℝ) / 2))]
      _ = 2 * ∑ t ∈ range (m' + 1), ((s t : ℝ) - (a : ℝ) / 2) ^ 2 +
          2 * ∑ t ∈ range (m' + 1), ((s (m' - t) : ℝ) - (a : ℝ) / 2) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * ((a : ℝ) / 2 * ((m' : ℝ) + 1)) + 2 * ((a : ℝ) / 2 * ((m' : ℝ) + 1)) := by
          rw [hsum2]; linarith
      _ = 2 * (a : ℝ) * ((m' : ℝ) + 1) := by ring
      _ ≤ 2 * (A : ℝ) * ((m' : ℝ) + 1) := by
          have har : (a : ℝ) ≤ (A : ℝ) := by exact_mod_cast ha_le
          nlinarith

lemma goodT_card_lower {L ℓ m b : ℕ} (hℓ : 1 ≤ ℓ) (hb : b ≤ 1) (hm : 1 ≤ m)
    (hnotM : ¬ IsOddMersenne (m * 2 ^ ℓ + b * (2 ^ ℓ - 1)))
    (hnot4 : ¬ IsPow4 (m * 2 ^ ℓ + b * (2 ^ ℓ - 1))) :
    let m' := m - 1 + b
    m' + 1 ≤ 5 * (goodT m' ℓ b).card := by
  intro m'
  by_cases hM : D5FromUstarProof.IsMersenne m'
  · obtain ⟨a, ha⟩ := hM
    have h2a : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
    have hall_parity : ∀ t ∈ range (m' + 1),
        Even ((s t : ℤ) - (s (m' - t) : ℤ) - (a : ℤ)) := by
      intro t ht
      simp only [mem_range] at ht
      have hlt : t < 2 ^ a := by omega
      have hsum := s_two_pow_sub_one_sub hlt
      have : m' - t = 2 ^ a - 1 - t := by omega
      rw [this]
      refine ⟨(s t : ℤ) - (a : ℤ), ?_⟩
      omega
    have heven_a : Even ((a : ℤ) - ((ℓ + 1 - b : ℕ) : ℤ)) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
      · have hm_eq : m = 2 ^ a := by dsimp [m'] at ha; omega
        have hn_eq : m * 2 ^ ℓ + 0 * (2 ^ ℓ - 1) = 2 ^ (a + ℓ) := by
          rw [hm_eq, pow_add]; ring
        rw [hn_eq] at hnot4
        by_contra hodd_diff
        have heven_sum : Even (a + ℓ) := by
          rcases Nat.even_or_odd (a + ℓ) with he | ho
          · exact he
          · exfalso; apply hodd_diff
            rcases ho with ⟨k, hk⟩
            exact ⟨(a : ℤ) - (k : ℤ) - 1, by omega⟩
        rcases heven_sum with ⟨j, hj⟩
        apply hnot4
        refine ⟨j, ?_⟩
        rw [show a + ℓ = 2 * j by omega, pow_mul]; norm_num
      · have hm_eq : m = 2 ^ a - 1 := by dsimp [m'] at ha; omega
        have h2a : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
        have hn_eq : m * 2 ^ ℓ + 1 * (2 ^ ℓ - 1) = 2 ^ (a + ℓ) - 1 := by
          have : (2 ^ a - 1) * 2 ^ ℓ + (2 ^ ℓ - 1) = 2 ^ a * 2 ^ ℓ - 1 := by
            have h1 : (2 ^ a - 1) * 2 ^ ℓ + 2 ^ ℓ = 2 ^ a * 2 ^ ℓ := by
              rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
              exact Nat.le_mul_of_pos_left _ (by positivity)
            have h2 : 1 ≤ 2 ^ ℓ := Nat.one_le_pow ℓ 2 (by norm_num)
            omega
          rw [hm_eq, one_mul, this, pow_add]
        rw [hn_eq] at hnotM
        by_contra hodd_diff
        have hodd_sum : Odd (a + ℓ) := by
          rcases Nat.even_or_odd (a + ℓ) with he | ho
          · exfalso; apply hodd_diff
            rcases he with ⟨k, hk⟩
            exact ⟨(a : ℤ) - (k : ℤ), by omega⟩
          · exact ho
        exact hnotM ⟨a + ℓ, hodd_sum, rfl⟩
    have hcard : (goodT m' ℓ b).card = m' + 1 := by
      have : goodT m' ℓ b = range (m' + 1) := by
        ext t
        simp only [goodT, mem_filter, mem_range, and_iff_left_iff_imp]
        intro ht
        have h1 := hall_parity t (mem_range.mpr ht)
        rcases h1 with ⟨r₁, hr₁⟩
        rcases heven_a with ⟨r₂, hr₂⟩
        exact ⟨r₁ + r₂, by omega⟩
      rw [this, card_range]
    omega
  · have hpc := D5FromUstarProof.parity_count hM
    rcases Nat.even_or_odd (ℓ + 1 - b) with he | ho
    · have hsub : (range (m' + 1)).filter (fun t => Even (s t + s (m' - t))) ⊆
          goodT m' ℓ b := by
        intro t ht
        simp only [mem_filter, mem_range, goodT] at ht ⊢
        refine ⟨ht.1, ?_⟩
        have hD := (D5FromUstarProof.even_D_iff m' t).mpr ht.2
        rcases hD with ⟨r₁, hr₁⟩
        rcases he with ⟨r₂, hr₂⟩
        exact ⟨r₁ - (r₂ : ℤ), by omega⟩
      have hle := card_le_card hsub
      omega
    · have hsub : (range (m' + 1)).filter (fun t => ¬ Even (s t + s (m' - t))) ⊆
          goodT m' ℓ b := by
        intro t ht
        simp only [mem_filter, mem_range, goodT] at ht ⊢
        refine ⟨ht.1, ?_⟩
        have hD : ¬ Even ((s t : ℤ) - (s (m' - t) : ℤ)) :=
          fun h => ht.2 ((D5FromUstarProof.even_D_iff m' t).mp h)
        rcases Int.even_or_odd ((s t : ℤ) - (s (m' - t) : ℤ)) with heD | ⟨r₁, hr₁⟩
        · exact absurd heD hD
        · rcases ho with ⟨r₂, hr₂⟩
          exact ⟨r₁ - (r₂ : ℤ), by omega⟩
      have hle := card_le_card hsub
      omega

lemma two_mul_Nodd_lower {L ℓ m b : ℕ} (hL : 2000 ≤ L)
    (hℓ_lo : (64 : ℝ) / 100 * (L : ℝ) ≤ (ℓ : ℝ)) (hℓ_hi : ℓ < L)
    (hb : b ≤ 1) (hm : 1 ≤ m)
    (hn_hi : m * 2 ^ ℓ + b * (2 ^ ℓ - 1) < 2 ^ L)
    (hnotM : ¬ IsOddMersenne (m * 2 ^ ℓ + b * (2 ^ ℓ - 1)))
    (hnot4 : ¬ IsPow4 (m * 2 ^ ℓ + b * (2 ^ ℓ - 1))) :
    let n := m * 2 ^ ℓ + b * (2 ^ ℓ - 1)
    (3 / 80 * Real.exp (-50)) * (n : ℝ) / Real.sqrt (L : ℝ) ≤ 2 * (Nodd n : ℝ) := by
  intro n
  set m' := m - 1 + b
  set A := L - ℓ
  have hℓ_1000 : 1000 ≤ ℓ := by
    have hLr : (2000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have : (1000 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast this
  have hℓ1 : 1 ≤ ℓ := by omega
  have hA_pos : 1 ≤ A := by omega
  have hm'_lt : m' < 2 ^ A := by
    have h1 : m' * 2 ^ ℓ < 2 ^ L := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
      · have : m' ≤ m - 1 := by dsimp [m']; omega
        have : m' * 2 ^ ℓ ≤ m * 2 ^ ℓ := Nat.mul_le_mul_right _ (by omega)
        omega
      · have : m' = m := by dsimp [m']; omega
        rw [this]; omega
    have h2 : 2 ^ L = 2 ^ A * 2 ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [h2] at h1
    exact (Nat.mul_lt_mul_right (by positivity : 0 < 2 ^ ℓ)).mp h1
  have hn_le : n ≤ (m' + 1) * 2 ^ ℓ := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
    · have : m' + 1 = m := by dsimp [m']; omega
      dsimp [n]; rw [this]; simp
    · have hm'_eq : m' = m := by dsimp [m']; omega
      dsimp only [n]; rw [hm'_eq, add_mul, one_mul, one_mul]; exact Nat.add_le_add_left (Nat.sub_le _ _) _
  have hT_card := goodT_card_lower (L := L) hℓ1 hb hm hnotM hnot4
  let Bad := (range (m' + 1)).filter (fun t =>
    40 * (A : ℝ) < ((s t : ℝ) - (s (m' - t) : ℝ)) ^ 2)
  have hBad_card : (Bad.card : ℝ) ≤ ((m' : ℝ) + 1) / 20 := by
    have hsum := sum_D_sq_le hm'_lt
    have hlo : (Bad.card : ℝ) * (40 * (A : ℝ)) ≤
        ∑ t ∈ Bad, ((s t : ℝ) - (s (m' - t) : ℝ)) ^ 2 := by
      calc (Bad.card : ℝ) * (40 * (A : ℝ))
          = ∑ _t ∈ Bad, (40 * (A : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Bad, ((s t : ℝ) - (s (m' - t) : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun t ht => le_of_lt (mem_filter.mp ht).2
    have hsub : ∑ t ∈ Bad, ((s t : ℝ) - (s (m' - t) : ℝ)) ^ 2 ≤
        ∑ t ∈ range (m' + 1), ((s t : ℝ) - (s (m' - t) : ℝ)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hA_r : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
    nlinarith
  let Good := (goodT m' ℓ b) \ Bad
  have hGood_card : 3 / 20 * ((m' : ℝ) + 1) ≤ (Good.card : ℝ) := by
    have hcard_sdiff : (goodT m' ℓ b).card ≤ Good.card + Bad.card := by
      have : goodT m' ℓ b ⊆ Good ∪ Bad := fun t ht => by
        by_cases h : t ∈ Bad
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨ht, h⟩)
      exact le_trans (card_le_card this) (card_union_le _ _)
    have h1 : ((goodT m' ℓ b).card : ℝ) ≤ (Good.card : ℝ) + (Bad.card : ℝ) := by
      exact_mod_cast hcard_sdiff
    have h2 : ((m' : ℝ) + 1) ≤ 5 * ((goodT m' ℓ b).card : ℝ) := by exact_mod_cast hT_card
    linarith
  have hGood_bell : ∀ t ∈ Good,
      Real.exp (-50) / (4 * Real.sqrt (ℓ : ℝ)) ≤ b_ell ℓ (kt m' ℓ b t) := by
    intro t ht
    have hnotBad : t ∉ Bad := (mem_sdiff.mp ht).2
    have htT : t ∈ goodT m' ℓ b := (mem_sdiff.mp ht).1
    have ht_lt : t ∈ range (m' + 1) := (mem_filter.mp htT).1
    have hsq_le : ((s t : ℝ) - (s (m' - t) : ℝ)) ^ 2 ≤ 40 * (A : ℝ) := by
      by_contra hgt; push_neg at hgt
      exact hnotBad (mem_filter.mpr ⟨ht_lt, hgt⟩)
    have hA_le_ell : (A : ℝ) ≤ 9 / 16 * (ℓ : ℝ) := by
      have hAr : (A : ℝ) = (L : ℝ) - (ℓ : ℝ) := by rw [Nat.cast_sub (by omega)]
      linarith
    have hD_le : |(s t : ℝ) - (s (m' - t) : ℝ)| ≤ 5 * Real.sqrt (ℓ : ℝ) := by
      have h1 : ((s t : ℝ) - (s (m' - t) : ℝ)) ^ 2 ≤ (5 * Real.sqrt (ℓ : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at this
    have h2kt : 2 * (kt m' ℓ b t : ℝ) =
        ((ℓ : ℝ) + 1 - (b : ℝ)) - ((s t : ℝ) - (s (m' - t) : ℝ)) := by
      have hev := (mem_filter.mp htT).2
      rcases hev with ⟨r, hr⟩
      have hkt_int : 2 * kt m' ℓ b t =
          ((ℓ + 1 - b : ℕ) : ℤ) - ((s t : ℤ) - (s (m' - t) : ℤ)) := by
        unfold kt; omega
      have hkt_r : 2 * (kt m' ℓ b t : ℝ) =
          ((ℓ + 1 - b : ℕ) : ℝ) - ((s t : ℝ) - (s (m' - t) : ℝ)) := by
        exact_mod_cast hkt_int
      rw [hkt_r, Nat.cast_sub (by omega), Nat.cast_add]; norm_num
    have hk_abs : |(kt m' ℓ b t : ℝ) - ((ℓ : ℝ) + 1) / 2| ≤ 3 * Real.sqrt (ℓ : ℝ) := by
      have hdiff : (kt m' ℓ b t : ℝ) - ((ℓ : ℝ) + 1) / 2 =
          (-(b : ℝ) - ((s t : ℝ) - (s (m' - t) : ℝ))) / 2 := by linarith
      rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hb_r : (b : ℝ) ≤ 1 := by exact_mod_cast hb
      have hsqrt1 : 1 ≤ Real.sqrt (ℓ : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : (1000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_1000
        linarith
      have htri : |-(b : ℝ) - ((s t : ℝ) - (s (m' - t) : ℝ))| ≤
          (b : ℝ) + |(s t : ℝ) - (s (m' - t) : ℝ)| := by
        rw [sub_eq_add_neg]
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_neg, abs_neg, abs_of_nonneg (Nat.cast_nonneg b)]
      linarith
    exact b_ell_lower hℓ_1000 hk_abs
  rw [two_mul_Nodd_eq hℓ1 hb hm]
  have hsub_sum : ∑ t ∈ Good, (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t) ≤
      ∑ t ∈ goodT m' ℓ b, (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset fun t _ _ => ?_
    refine mul_nonneg (by positivity) ?_
    unfold b_ell; split_ifs <;> positivity
  have hgood_sum : (Good.card : ℝ) * ((2 : ℝ) ^ ℓ * (Real.exp (-50) / (4 * Real.sqrt (ℓ : ℝ)))) ≤
      ∑ t ∈ Good, (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t) := by
    calc (Good.card : ℝ) * ((2 : ℝ) ^ ℓ * (Real.exp (-50) / (4 * Real.sqrt (ℓ : ℝ))))
        = ∑ _t ∈ Good, (2 : ℝ) ^ ℓ * (Real.exp (-50) / (4 * Real.sqrt (ℓ : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Good, (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t) :=
          Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hGood_bell t ht) (by positivity)
  have hsqrt_le : Real.sqrt (ℓ : ℝ) ≤ Real.sqrt (L : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast le_of_lt hℓ_hi)
  have hn_le_r : (n : ℝ) ≤ ((m' : ℝ) + 1) * (2 : ℝ) ^ ℓ := by exact_mod_cast hn_le
  have hstep : (3 / 80 * Real.exp (-50)) * (n : ℝ) / Real.sqrt (L : ℝ) ≤
      (Good.card : ℝ) * ((2 : ℝ) ^ ℓ * (Real.exp (-50) / (4 * Real.sqrt (ℓ : ℝ)))) := by
    have h1 : (3 / 80 * Real.exp (-50)) * (n : ℝ) / Real.sqrt (L : ℝ) ≤
        (3 / 80 * Real.exp (-50)) * (((m' : ℝ) + 1) * (2 : ℝ) ^ ℓ) / Real.sqrt (ℓ : ℝ) := by
      have hnum : (3 / 80 * Real.exp (-50)) * (n : ℝ) ≤
          (3 / 80 * Real.exp (-50)) * (((m' : ℝ) + 1) * (2 : ℝ) ^ ℓ) :=
        mul_le_mul_of_nonneg_left hn_le_r (by positivity)
      calc (3 / 80 * Real.exp (-50)) * (n : ℝ) / Real.sqrt (L : ℝ)
          ≤ (3 / 80 * Real.exp (-50)) * (((m' : ℝ) + 1) * (2 : ℝ) ^ ℓ) / Real.sqrt (L : ℝ) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (3 / 80 * Real.exp (-50)) * (((m' : ℝ) + 1) * (2 : ℝ) ^ ℓ) / Real.sqrt (ℓ : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
    refine le_trans h1 ?_
    have h2 : (3 / 80 * Real.exp (-50)) * (((m' : ℝ) + 1) * (2 : ℝ) ^ ℓ) / Real.sqrt (ℓ : ℝ) =
        (3 / 20 * ((m' : ℝ) + 1)) * ((2 : ℝ) ^ ℓ * (Real.exp (-50) / (4 * Real.sqrt (ℓ : ℝ)))) := by
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right hGood_card (by positivity)
  exact le_trans hstep (le_trans hgood_sum hsub_sum)

/-! ## 6. Short-interval `thetaI` from `Huxley1972` and dyadic sum of `thm_e34_L` -/

lemma thetaI_eq_theta_sub {ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (ht : 1 ≤ t) :
    thetaI ℓ t = Chebyshev.theta (((t + 1) * 2 ^ ℓ : ℕ) : ℝ) -
      Chebyshev.theta ((t * 2 ^ ℓ : ℕ) : ℝ) := by
  have h2ℓ : 4 ≤ 2 ^ ℓ := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
  have hnotp1 : ¬ Nat.Prime (t * 2 ^ ℓ) := by
    intro hp
    have hdvd : 2 ∣ t * 2 ^ ℓ := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) t
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd
    nlinarith
  have hnotp2 : ¬ Nat.Prime ((t + 1) * 2 ^ ℓ) := by
    intro hp
    have hdvd : 2 ∣ (t + 1) * 2 ^ ℓ := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) (t + 1)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd
    nlinarith
  unfold thetaI Chebyshev.theta
  simp only [Nat.floor_natCast]
  have hset : (Ioc 0 ((t + 1) * 2 ^ ℓ)).filter Nat.Prime =
      (Ioc 0 (t * 2 ^ ℓ)).filter Nat.Prime ∪
      (Ico (t * 2 ^ ℓ) ((t + 1) * 2 ^ ℓ)).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_Ioc, mem_union, mem_Ico]
    constructor
    · rintro ⟨⟨hp0, hple⟩, hpr⟩
      by_cases hlt : p ≤ t * 2 ^ ℓ
      · exact Or.inl ⟨⟨hp0, hlt⟩, hpr⟩
      · right
        have hne : p ≠ (t + 1) * 2 ^ ℓ := fun h => hnotp2 (h ▸ hpr)
        exact ⟨⟨by omega, by omega⟩, hpr⟩
    · rintro (⟨⟨hp0, hple⟩, hpr⟩ | ⟨⟨hplo, hphi⟩, hpr⟩)
      · exact ⟨⟨hp0, by nlinarith⟩, hpr⟩
      · exact ⟨⟨by nlinarith, by omega⟩, hpr⟩
  rw [hset, Finset.sum_union]
  · ring
  · rw [disjoint_left]
    intro p hp1 hp2
    simp only [mem_filter, mem_Ioc, mem_Ico] at hp1 hp2
    have hne : p ≠ t * 2 ^ ℓ := fun h => hnotp1 (h ▸ hp1.2)
    omega

lemma thetaI_approx_of_huxley (hHux : Huxley1972) :
    ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ, ∀ L ℓ t : ℕ, L₀ ≤ L →
      (64 : ℝ) / 100 * (L : ℝ) ≤ (ℓ : ℝ) → ℓ < L →
      1 ≤ t → (t + 1) * 2 ^ ℓ ≤ 2 ^ L →
      |thetaI ℓ t - (2 : ℝ) ^ ℓ| ≤ δ * (2 : ℝ) ^ ℓ := by
  intro δ hδ
  obtain ⟨X₀, hX₀, hH⟩ := hHux (1 / 100) (by norm_num) (δ / 2) (by linarith)
  have h1 : Filter.Tendsto (fun L : ℕ => (2 : ℝ) ^ ((64 : ℝ) / 100 * (L : ℝ)))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 64 / 100) tendsto_natCast_atTop_atTop)
  have h2 : Filter.Tendsto (fun L : ℕ => (2 * (L : ℝ) + 4) / (2 : ℝ) ^ ((14 : ℝ) / 100 * (L : ℝ)))
      Filter.atTop (nhds 0) := by
    have hbase : (1 : ℝ) < (2 : ℝ) ^ ((14 : ℝ) / 100) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    have hpow := tendsto_pow_const_div_const_pow_of_one_lt 1 hbase
    have hpow0 : Filter.Tendsto (fun L : ℕ => (1 : ℝ) / ((2 : ℝ) ^ ((14 : ℝ) / 100)) ^ L)
        Filter.atTop (nhds 0) := by
      have hlt : ((2 : ℝ) ^ ((14 : ℝ) / 100))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hbase
      simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt
    have hsum : Filter.Tendsto (fun L : ℕ =>
        2 * ((L : ℝ) ^ 1 / ((2 : ℝ) ^ ((14 : ℝ) / 100)) ^ L) +
        4 * ((1 : ℝ) / ((2 : ℝ) ^ ((14 : ℝ) / 100)) ^ L))
        Filter.atTop (nhds 0) := by
      simpa using (hpow.const_mul 2).add (hpow0.const_mul 4)
    refine hsum.congr fun L => ?_
    rw [pow_one, ← Real.rpow_natCast ((2 : ℝ) ^ ((14 : ℝ) / 100)),
      ← Real.rpow_mul (by norm_num)]
    ring
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp (h1.eventually_ge_atTop X₀)
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.mp
    (h2.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ / 2)))
  refine ⟨max (max L₁ L₂) 100, fun L ℓ t hL hℓ_lo _ ht htle => ?_⟩
  have hL100 : 100 ≤ L := le_trans (le_max_right _ _) hL
  have hℓ2 : 2 ≤ ℓ := by
    have hLr : (100 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL100
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast this
  rw [thetaI_eq_theta_sub hℓ2 ht]
  set x : ℝ := ((t * 2 ^ ℓ : ℕ) : ℝ)
  set y : ℝ := (2 : ℝ) ^ ℓ
  have hxy : (((t + 1) * 2 ^ ℓ : ℕ) : ℝ) = x + y := by dsimp [x, y]; push_cast; ring
  rw [hxy]
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hx_ge_y : y ≤ x := by
    have : 2 ^ ℓ ≤ t * 2 ^ ℓ := Nat.le_mul_of_pos_left _ (by omega)
    dsimp [x, y]; exact_mod_cast this
  have hy_ge : (2 : ℝ) ^ ((64 : ℝ) / 100 * (L : ℝ)) ≤ y := by
    dsimp [y]; rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hℓ_lo
  have hx_ge_X0 : X₀ ≤ x := le_trans (hL₁ L (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL))
    (le_trans hy_ge hx_ge_y)
  have hx_le_2L : x ≤ (2 : ℝ) ^ L := by
    have : t * 2 ^ ℓ ≤ 2 ^ L := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ t)) htle
    dsimp [x]; exact_mod_cast this
  have hxy_le_2L : x + y ≤ (2 : ℝ) ^ L := by
    rw [← hxy]; exact_mod_cast htle
  have hx_rpow_le : x ^ ((7 : ℝ) / 12 + 1 / 100) ≤ y := by
    have h1 : x ^ ((7 : ℝ) / 12 + 1 / 100) ≤ ((2 : ℝ) ^ L) ^ ((7 : ℝ) / 12 + 1 / 100) :=
      Real.rpow_le_rpow (by positivity) hx_le_2L (by norm_num)
    rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num)] at h1
    have h2 : (2 : ℝ) ^ ((L : ℝ) * ((7 : ℝ) / 12 + 1 / 100)) ≤
        (2 : ℝ) ^ ((64 : ℝ) / 100 * (L : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact le_trans h1 (le_trans h2 hy_ge)
  have hH_app := hH x y hx_ge_X0 hx_rpow_le hx_ge_y
  have hfl : ⌊x⌋₊ ≤ ⌊x + y⌋₊ := Nat.floor_mono (by linarith)
  have hmono_diff : 0 ≤ (Chebyshev.psi (x + y) - Chebyshev.psi x) -
      (Chebyshev.theta (x + y) - Chebyshev.theta x) := by
    have hps : Chebyshev.psi (x + y) - Chebyshev.psi x =
        ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊, ArithmeticFunction.vonMangoldt n := by
      unfold Chebyshev.psi
      have hset : Ioc 0 ⌊x + y⌋₊ = Ioc 0 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ ⌊x + y⌋₊ := by
        ext n; simp only [mem_Ioc, mem_union]; omega
      rw [hset, Finset.sum_union]
      · ring
      · rw [disjoint_left]; intro n h1 h2; simp only [mem_Ioc] at h1 h2; omega
    have hth : Chebyshev.theta (x + y) - Chebyshev.theta x =
        ∑ p ∈ (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
      unfold Chebyshev.theta
      have hset : (Ioc 0 ⌊x + y⌋₊).filter Nat.Prime =
          (Ioc 0 ⌊x⌋₊).filter Nat.Prime ∪ (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime := by
        ext p; simp only [mem_filter, mem_Ioc, mem_union]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          by_cases hp : p ≤ ⌊x⌋₊
          · exact Or.inl ⟨⟨h1, hp⟩, h3⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
        · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
          · exact ⟨⟨h1, le_trans h2 hfl⟩, h3⟩
          · exact ⟨⟨by omega, h2⟩, h3⟩
      rw [hset, Finset.sum_union]
      · ring
      · rw [disjoint_left]; intro p h1 h2; simp only [mem_filter, mem_Ioc] at h1 h2; omega
    rw [hps, hth]
    have hle : ∑ p ∈ (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime, Real.log (p : ℝ) ≤
        ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊, ArithmeticFunction.vonMangoldt n := by
      calc ∑ p ∈ (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime, Real.log (p : ℝ)
          = ∑ p ∈ (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt p :=
            Finset.sum_congr rfl fun p hp =>
              (ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
        _ ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊, ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    linarith
  have hxy_ge1 : 1 ≤ x + y := by
    have : (1 : ℝ) ≤ y := by dsimp [y]; exact_mod_cast Nat.one_le_pow ℓ 2 (by norm_num)
    linarith
  have hpp_le : (Chebyshev.psi (x + y) - Chebyshev.psi x) -
      (Chebyshev.theta (x + y) - Chebyshev.theta x) ≤
      (2 * (L : ℝ) + 4) * Real.sqrt ((2 : ℝ) ^ L) := by
    have hnonneg : 0 ≤ Chebyshev.psi x - Chebyshev.theta x :=
      sub_nonneg.mpr (Chebyshev.theta_le_psi x)
    have hle1 : (Chebyshev.psi (x + y) - Chebyshev.psi x) -
        (Chebyshev.theta (x + y) - Chebyshev.theta x) ≤
        Chebyshev.psi (x + y) - Chebyshev.theta (x + y) := by linarith
    have hbound := Chebyshev.psi_sub_theta_le hxy_ge1
    have hlog_le : Real.log (x + y) ≤ (L : ℝ) := by
      calc Real.log (x + y) ≤ Real.log ((2 : ℝ) ^ L) :=
            Real.log_le_log (by linarith) hxy_le_2L
        _ = (L : ℝ) * Real.log 2 := by rw [Real.log_pow]
        _ ≤ (L : ℝ) * 1 := by
            have := Real.log_two_lt_d9
            exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg L)
        _ = (L : ℝ) := mul_one _
    have hsqrt_le : Real.sqrt (x + y) ≤ Real.sqrt ((2 : ℝ) ^ L) := Real.sqrt_le_sqrt hxy_le_2L
    have hlog_nn : 0 ≤ Real.log (x + y) := Real.log_nonneg hxy_ge1
    have h1 : 2 * Real.sqrt (x + y) * Real.log (x + y) ≤
        (2 * (L : ℝ) + 4) * Real.sqrt ((2 : ℝ) ^ L) := by
      nlinarith [Real.sqrt_nonneg (x + y), Real.sqrt_nonneg ((2 : ℝ) ^ L)]
    linarith
  have hpp_small : (2 * (L : ℝ) + 4) * Real.sqrt ((2 : ℝ) ^ L) ≤ (δ / 2) * y := by
    have hball := hL₂ L (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hball
    have hsqrt_2L : Real.sqrt ((2 : ℝ) ^ L) = (2 : ℝ) ^ ((50 : ℝ) / 100 * (L : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hsqrt_2L]
    have hprod : (2 : ℝ) ^ ((14 : ℝ) / 100 * (L : ℝ)) * (2 : ℝ) ^ ((50 : ℝ) / 100 * (L : ℝ)) =
        (2 : ℝ) ^ ((64 : ℝ) / 100 * (L : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hstep1 : (2 * (L : ℝ) + 4) ≤ (δ / 2) * (2 : ℝ) ^ ((14 : ℝ) / 100 * (L : ℝ)) :=
      (div_le_iff₀ (by positivity)).mp (le_of_lt hball)
    calc (2 * (L : ℝ) + 4) * (2 : ℝ) ^ ((50 : ℝ) / 100 * (L : ℝ))
        ≤ ((δ / 2) * (2 : ℝ) ^ ((14 : ℝ) / 100 * (L : ℝ))) *
            (2 : ℝ) ^ ((50 : ℝ) / 100 * (L : ℝ)) :=
          mul_le_mul_of_nonneg_right hstep1 (by positivity)
      _ = (δ / 2) * (2 : ℝ) ^ ((64 : ℝ) / 100 * (L : ℝ)) := by rw [mul_assoc, hprod]
      _ ≤ (δ / 2) * y := mul_le_mul_of_nonneg_left hy_ge (by positivity)
  have hdiff_abs : |(Chebyshev.theta (x + y) - Chebyshev.theta x) -
      (Chebyshev.psi (x + y) - Chebyshev.psi x)| ≤ (δ / 2) * y := by
    rw [abs_sub_comm, abs_of_nonneg hmono_diff]
    exact le_trans hpp_le hpp_small
  have htri := abs_add_le
    ((Chebyshev.theta (x + y) - Chebyshev.theta x) - (Chebyshev.psi (x + y) - Chebyshev.psi x))
    (Chebyshev.psi (x + y) - Chebyshev.psi x - y)
  have hsum_eq : (Chebyshev.theta (x + y) - Chebyshev.theta x) -
      (Chebyshev.psi (x + y) - Chebyshev.psi x) +
      (Chebyshev.psi (x + y) - Chebyshev.psi x - y) =
      Chebyshev.theta (x + y) - Chebyshev.theta x - y := by ring
  rw [hsum_eq] at htri
  linarith

lemma EL_antitone_ratio {L L' : ℕ} (hL : 10 ^ 11 ≤ L)
    (hL'_lo : (64 : ℝ) / 100 * (L : ℝ) ≤ (L' : ℝ)) (hL'_hi : L' ≤ L) :
    EL L' ≤ EL L / (64 / 100) := by
  unfold EL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := by
    have : (10 ^ 11 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hlog_le : Real.logb 2 (L' : ℝ) ≤ Real.logb 2 (L : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hL'_pos (by exact_mod_cast hL'_hi)
  have hlog_nn : 0 ≤ Real.logb 2 (L' : ℝ) := by
    apply Real.logb_nonneg (by norm_num)
    have : (10 ^ 11 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hcube : (Real.logb 2 (L' : ℝ)) ^ 3 ≤ (Real.logb 2 (L : ℝ)) ^ 3 :=
    pow_le_pow_left₀ hlog_nn hlog_le 3
  have hlogL_nn : 0 ≤ Real.logb 2 (L : ℝ) := le_trans hlog_nn hlog_le
  calc 3e11 * (Real.logb 2 (L' : ℝ)) ^ 3 / (L' : ℝ)
      ≤ 3e11 * (Real.logb 2 (L : ℝ)) ^ 3 / (L' : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcube (by norm_num)) (le_of_lt hL'_pos)
    _ ≤ 3e11 * (Real.logb 2 (L : ℝ)) ^ 3 / ((64 : ℝ) / 100 * (L : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hL'_lo
    _ = (3e11 * (Real.logb 2 (L : ℝ)) ^ 3 / (L : ℝ)) / (64 / 100) := by ring

lemma sum_Ht_sub_bell_thetaI {L ℓ m b : ℕ} (hL : 10 ^ 12 ≤ L)
    (hℓ_lo : (64 : ℝ) / 100 * (L : ℝ) ≤ (ℓ : ℝ))
    (hℓ_hi : (ℓ : ℝ) ≤ (L : ℝ) - 2 * Real.logb 2 (L : ℝ) - 9)
    (hb : b ≤ 1) (hm : 1 ≤ m)
    (hn_lo : 2 ^ (L - 1) ≤ m * 2 ^ ℓ + b * (2 ^ ℓ - 1))
    (hn_hi : m * 2 ^ ℓ + b * (2 ^ ℓ - 1) < 2 ^ L) :
    let n := m * 2 ^ ℓ + b * (2 ^ ℓ - 1)
    let m' := m - 1 + b
    let A := L - ℓ
    let A₁ := A - Nat.ceil (2 * Real.logb 2 (L : ℝ))
    |primeSum n - ∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t| ≤ 6.5 * EL L * (n : ℝ) := by
  intro n m' A A₁
  have hLr : (10 ^ 12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hlog_nn : 0 ≤ Real.logb 2 (L : ℝ) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hℓ_lt_L : ℓ < L := by
    have : (ℓ : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast this
  have hℓ2 : 2 ≤ ℓ := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast this
  have hA1_ge : 8 ≤ A₁ := by
    have hA_r : (A : ℝ) = (L : ℝ) - (ℓ : ℝ) := by rw [Nat.cast_sub (by omega)]
    have hceil : (Nat.ceil (2 * Real.logb 2 (L : ℝ)) : ℝ) < 2 * Real.logb 2 (L : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hle : Nat.ceil (2 * Real.logb 2 (L : ℝ)) + 8 ≤ A := by
      have : ((Nat.ceil (2 * Real.logb 2 (L : ℝ)) + 8 : ℕ) : ℝ) < (A : ℝ) := by
        push_cast; linarith
      exact le_of_lt (by exact_mod_cast this)
    omega
  have hm'_lt : m' < 2 ^ A := by
    have h1 : m' * 2 ^ ℓ < 2 ^ L := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
      · have : m' ≤ m - 1 := by dsimp [m']; omega
        have : m' * 2 ^ ℓ ≤ m * 2 ^ ℓ := Nat.mul_le_mul_right _ (by omega)
        omega
      · have : m' = m := by dsimp [m']; omega
        rw [this]; omega
    have h2 : 2 ^ L = 2 ^ A * 2 ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [h2] at h1
    exact (Nat.mul_lt_mul_right (by positivity : 0 < 2 ^ ℓ)).mp h1
  have hsplit : ∑ t ∈ goodT m' ℓ b, Ht ℓ t (kt m' ℓ b t) =
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), Ht ℓ t (kt m' ℓ b t)) +
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t), Ht ℓ t (kt m' ℓ b t)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (goodT m' ℓ b) (fun t => t < 2 ^ A₁)]
    congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t; simp [not_lt]
  have htail_le : |∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), Ht ℓ t (kt m' ℓ b t)| ≤
      Real.log 4 * (2 : ℝ) ^ (ℓ + A₁) := by
    have hnn : 0 ≤ ∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), Ht ℓ t (kt m' ℓ b t) := by
      refine Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun p hp => ?_
      exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le)
    rw [abs_of_nonneg hnn]
    calc ∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), Ht ℓ t (kt m' ℓ b t)
        ≤ ∑ t ∈ range (2 ^ A₁), thetaI ℓ t := by
          calc ∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), Ht ℓ t (kt m' ℓ b t)
              ≤ ∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), thetaI ℓ t := by
                refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
                · intro p hp; simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
                · intro p hp _; exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
            _ ≤ ∑ t ∈ range (2 ^ A₁), thetaI ℓ t := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ =>
                  Finset.sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le))
                intro t ht; simp only [mem_filter, mem_range] at ht ⊢; exact ht.2
      _ ≤ Chebyshev.theta ((2 ^ (ℓ + A₁) : ℕ) : ℝ) := by
          unfold thetaI Chebyshev.theta
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
              Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le))
            intro p hp
            simp only [mem_biUnion, mem_range, mem_filter, mem_Ico, mem_Ioc, Nat.floor_natCast] at hp ⊢
            rcases hp with ⟨t, ht, ⟨_, hhi⟩, hpr⟩
            have hpow : 2 ^ (ℓ + A₁) = 2 ^ A₁ * 2 ^ ℓ := by rw [pow_add, mul_comm]
            exact ⟨⟨hpr.pos, by rw [hpow]; nlinarith⟩, hpr⟩
          · intro t₁ _ t₂ _ hne
            change Disjoint _ _
            rw [disjoint_left]; intro p hp1 hp2
            simp only [mem_filter, mem_Ico] at hp1 hp2
            have h1 : p / 2 ^ ℓ = t₁ := Nat.div_eq_of_lt_le hp1.1.1 hp1.1.2
            have h2 : p / 2 ^ ℓ = t₂ := Nat.div_eq_of_lt_le hp2.1.1 hp2.1.2
            omega
      _ ≤ Real.log 4 * ((2 ^ (ℓ + A₁) : ℕ) : ℝ) :=
          Chebyshev.theta_le_log4_mul_x (by positivity)
      _ = Real.log 4 * (2 : ℝ) ^ (ℓ + A₁) := by push_cast; rfl
  have hdyad_eq : ∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        (Ht ℓ t (kt m' ℓ b t) - b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t) =
      ∑ A' ∈ Ioc A₁ A,
        ∑ t ∈ Ico (2 ^ (A' - 1)) (2 ^ A'),
          (if t ∈ goodT m' ℓ b then (1 : ℝ) else 0) *
          (Ht ℓ t (kt m' ℓ b t) - b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t) := by
    have hdisj : ∀ A₁' ∈ Ioc A₁ A, ∀ A₂' ∈ Ioc A₁ A, A₁' ≠ A₂' →
        Disjoint (Ico (2 ^ (A₁' - 1)) (2 ^ A₁')) (Ico (2 ^ (A₂' - 1)) (2 ^ A₂')) := by
      intro x _ y _ hne
      rw [disjoint_left]; intro t ht1 ht2
      simp only [mem_Ico] at ht1 ht2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ x ≤ 2 ^ (y - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 2 ^ y ≤ 2 ^ (x - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    rw [← Finset.sum_biUnion hdisj]
    have hcov : (Ioc A₁ A).biUnion (fun A' => Ico (2 ^ (A' - 1)) (2 ^ A')) =
        Ico (2 ^ A₁) (2 ^ A) := by
      ext t
      simp only [mem_biUnion, mem_Ioc, mem_Ico]
      constructor
      · rintro ⟨A', ⟨h1, h2⟩, hlo, hhi⟩
        exact ⟨le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hlo,
               lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by norm_num) h2)⟩
      · rintro ⟨hlo, hhi⟩
        have ht0 : t ≠ 0 := by
          have : 1 ≤ 2 ^ A₁ := Nat.one_le_pow A₁ 2 (by norm_num); omega
        refine ⟨Nat.log 2 t + 1, ⟨?_, ?_⟩, ?_, ?_⟩
        · have : A₁ ≤ Nat.log 2 t := (Nat.le_log_iff_pow_le (by norm_num) ht0).mpr hlo
          omega
        · have : Nat.log 2 t < A := (Nat.log_lt_iff_lt_pow (by norm_num) ht0).mpr hhi
          omega
        · simp only [Nat.add_sub_cancel]
          exact Nat.pow_log_le_self 2 ht0
        · exact Nat.lt_pow_succ_log_self (by norm_num) t
    rw [hcov]
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨htT, htge⟩
      have ht_lt : t < 2 ^ A := by
        have : t ≤ m' := by simp only [goodT, mem_filter, mem_range] at htT; omega
        omega
      exact ⟨⟨htge, ht_lt⟩, htT⟩
    · rintro ⟨⟨htge, _⟩, htT⟩
      exact ⟨htT, htge⟩
  have hdyad_le : |∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        (Ht ℓ t (kt m' ℓ b t) - b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t)| ≤
      ∑ A' ∈ Ioc A₁ A, EL (ℓ + A') * (2 : ℝ) ^ (ℓ + A') := by
    rw [hdyad_eq]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun A' hA' => ?_)
    simp only [mem_Ioc] at hA'
    set L' := ℓ + A'
    have hL'_le_L : L' ≤ L := by omega
    have hL'_ge : 10 ^ 11 ≤ L' := by
      have : (10 ^ 11 : ℝ) ≤ (L' : ℝ) := by
        have : (ℓ : ℝ) ≤ (L' : ℝ) := by exact_mod_cast Nat.le_add_right ℓ A'
        linarith
      exact_mod_cast this
    have hℓ_lo' : (19 : ℝ) / 30 * (L' : ℝ) + 5 ≤ (ℓ : ℝ) := by
      have hL'r : (L' : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL'_le_L
      linarith
    have hℓ_hi' : ℓ + 7 ≤ L' := by omega
    let c : ℕ → ℂ := fun t => if t ∈ goodT m' ℓ b then 1 else 0
    have hc : ∀ t, ‖c t‖ ≤ 1 := by intro t; dsimp [c]; split_ifs <;> simp
    have hmain := thm_e34_L hL'_ge hℓ_lo' hℓ_hi' hc (kt m' ℓ b)
    dsimp only at hmain
    have hA'_eq : L' - ℓ = A' := by omega
    rw [hA'_eq] at hmain
    have heq_cast : (∑ t ∈ Ico (2 ^ (A' - 1)) (2 ^ A'),
        c t * (((Ht ℓ t (kt m' ℓ b t) : ℝ) : ℂ) - ((b_ell ℓ (kt m' ℓ b t) : ℝ) : ℂ) * ((thetaI ℓ t : ℝ) : ℂ))) =
        (((∑ t ∈ Ico (2 ^ (A' - 1)) (2 ^ A'),
          (if t ∈ goodT m' ℓ b then (1 : ℝ) else 0) *
          (Ht ℓ t (kt m' ℓ b t) - b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t)) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp [c]; split_ifs <;> simp
    rw [heq_cast, Complex.norm_real, Real.norm_eq_abs] at hmain
    exact hmain
  have h2L_le : (2 : ℝ) ^ L ≤ 2 * (n : ℝ) := by
    have h1 : 2 ^ L = 2 * 2 ^ (L - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have : 2 ^ L ≤ 2 * n := by omega
    exact_mod_cast this
  have hEL_sum : ∑ A' ∈ Ioc A₁ A, EL (ℓ + A') * (2 : ℝ) ^ (ℓ + A') ≤
      6.25 * EL L * (n : ℝ) := by
    have h1 : ∑ A' ∈ Ioc A₁ A, EL (ℓ + A') * (2 : ℝ) ^ (ℓ + A') ≤
        ∑ A' ∈ Ioc A₁ A, (EL L / (64 / 100)) * (2 : ℝ) ^ (ℓ + A') := by
      refine Finset.sum_le_sum fun A' hA' => ?_
      simp only [mem_Ioc] at hA'
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      apply EL_antitone_ratio (by omega)
      · have : (ℓ : ℝ) ≤ ((ℓ + A' : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right ℓ A'
        linarith
      · omega
    rw [← Finset.mul_sum] at h1
    have hgeom : ∑ A' ∈ Ioc A₁ A, (2 : ℝ) ^ (ℓ + A') ≤ 2 * (2 : ℝ) ^ L := by
      have hsub : ∑ A' ∈ Ioc A₁ A, (2 : ℝ) ^ (ℓ + A') ≤ ∑ k ∈ range (L + 1), (2 : ℝ) ^ k := by
        have hinj : ∑ A' ∈ Ioc A₁ A, (2 : ℝ) ^ (ℓ + A') =
            ∑ k ∈ (Ioc A₁ A).image (fun A' => ℓ + A'), (2 : ℝ) ^ k := by
          rw [Finset.sum_image (fun a _ b _ h => by omega)]
        rw [hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro k hk
        simp only [mem_image, mem_Ioc, mem_range] at hk ⊢
        rcases hk with ⟨A', ⟨_, h2⟩, rfl⟩; omega
      have hsum_pow : ∑ k ∈ range (L + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (L + 1) - 1 := by
        have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (L + 1)
        linarith
      rw [hsum_pow, pow_succ] at hsub; linarith
    have hEL_nn : 0 ≤ EL L := by unfold EL; positivity
    calc ∑ A' ∈ Ioc A₁ A, EL (ℓ + A') * (2 : ℝ) ^ (ℓ + A')
        ≤ (EL L / (64 / 100)) * (2 * (2 : ℝ) ^ L) :=
          le_trans h1 (mul_le_mul_of_nonneg_left hgeom (by positivity))
      _ ≤ (EL L / (64 / 100)) * (2 * (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 6.25 * EL L * (n : ℝ) := by ring
  have hsmall : Real.log 2 + Real.log 4 * (2 : ℝ) ^ (ℓ + A₁) ≤ 0.25 * EL L * (n : ℝ) := by
    have h2A1 : (2 : ℝ) ^ (ℓ + A₁) ≤ 2 * (n : ℝ) / (L : ℝ) ^ 2 := by
      have hLsq : (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ (Nat.ceil (2 * Real.logb 2 (L : ℝ))) := by
        have h1 : (L : ℝ) ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 (L : ℝ)) := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by linarith : (0 : ℝ) < (L : ℝ)),
            Real.rpow_two]
        rw [h1, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      have hadd : (ℓ + A₁) + Nat.ceil (2 * Real.logb 2 (L : ℝ)) = L := by omega
      have hmul : (2 : ℝ) ^ (ℓ + A₁) * (2 : ℝ) ^ (Nat.ceil (2 * Real.logb 2 (L : ℝ))) = (2 : ℝ) ^ L := by
        rw [← pow_add, hadd]
      rw [le_div_iff₀ (by positivity)]
      calc (2 : ℝ) ^ (ℓ + A₁) * (L : ℝ) ^ 2
          ≤ (2 : ℝ) ^ (ℓ + A₁) * (2 : ℝ) ^ (Nat.ceil (2 * Real.logb 2 (L : ℝ))) :=
            mul_le_mul_of_nonneg_left hLsq (by positivity)
        _ = (2 : ℝ) ^ L := hmul
        _ ≤ 2 * (n : ℝ) := h2L_le
    have hlog4 : Real.log 4 ≤ 2 := by
      have := Real.log_two_lt_d9
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hEL_big : 10 / (L : ℝ) ≤ 0.25 * EL L := by
      unfold EL
      have hlog1 : 1 ≤ Real.logb 2 (L : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; linarith
      have hcube : 1 ≤ (Real.logb 2 (L : ℝ)) ^ 3 := one_le_pow₀ hlog1
      have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
      rw [div_le_iff₀ hLpos]
      have : 0.25 * (3e11 * (Real.logb 2 (L : ℝ)) ^ 3 / (L : ℝ)) * (L : ℝ) =
          0.25 * 3e11 * (Real.logb 2 (L : ℝ)) ^ 3 := by
        field_simp [ne_of_gt hLpos]
      linarith
    have hn_ge_L : (L : ℝ) ≤ (n : ℝ) := by
      have : L ≤ 2 ^ (L - 1) := by
        have h1 : L - 1 < 2 ^ (L - 1) := Nat.lt_two_pow_self
        omega
      have : L ≤ n := le_trans this hn_lo
      exact_mod_cast this
    have h1 : Real.log 2 ≤ (n : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < (L : ℝ))]; nlinarith
    have h2 : Real.log 4 * (2 : ℝ) ^ (ℓ + A₁) ≤ 4 * (n : ℝ) / (L : ℝ) ^ 2 := by
      have hmul := mul_le_mul hlog4 h2A1 (by positivity) (by norm_num)
      have heq : 2 * (2 * (n : ℝ) / (L : ℝ) ^ 2) = 4 * (n : ℝ) / (L : ℝ) ^ 2 := by ring
      linarith
    have h3 : 4 * (n : ℝ) / (L : ℝ) ^ 2 ≤ 4 * (n : ℝ) / (L : ℝ) := by
      refine div_le_div_of_nonneg_left (by positivity) (by linarith) ?_
      nlinarith
    have h4 : 10 * (n : ℝ) / (L : ℝ) ≤ 0.25 * EL L * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hEL_big (Nat.cast_nonneg n)
      have heq : 10 / (L : ℝ) * (n : ℝ) = 10 * (n : ℝ) / (L : ℝ) := by ring
      linarith
    have hnn_nL : 0 ≤ (n : ℝ) / (L : ℝ) := by positivity
    have h5 : (n : ℝ) / (L : ℝ) + 4 * (n : ℝ) / (L : ℝ) ≤ 10 * (n : ℝ) / (L : ℝ) := by
      have : (n : ℝ) / (L : ℝ) + 4 * (n : ℝ) / (L : ℝ) = 5 * ((n : ℝ) / (L : ℝ)) := by ring
      have : 10 * (n : ℝ) / (L : ℝ) = 10 * ((n : ℝ) / (L : ℝ)) := by ring
      linarith
    linarith
  have h1 := primeSum_sub_sum_Ht hℓ2 hb hm
  have heq : primeSum n - ∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t =
      (primeSum n - ∑ t ∈ goodT m' ℓ b, Ht ℓ t (kt m' ℓ b t)) +
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), Ht ℓ t (kt m' ℓ b t)) +
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        (Ht ℓ t (kt m' ℓ b t) - b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t)) := by
    rw [hsplit, Finset.sum_sub_distrib]; ring
  rw [heq]
  have htri1 := abs_add_le
    ((primeSum n - ∑ t ∈ goodT m' ℓ b, Ht ℓ t (kt m' ℓ b t)) +
     (∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), Ht ℓ t (kt m' ℓ b t)))
    (∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
      (Ht ℓ t (kt m' ℓ b t) - b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t))
  have htri2 := abs_add_le
    (primeSum n - ∑ t ∈ goodT m' ℓ b, Ht ℓ t (kt m' ℓ b t))
    (∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), Ht ℓ t (kt m' ℓ b t))
  linarith

/-! ## 7. Main Theorem: Paper D5 §14, Theorem `thm:e34-C` -/

/-- **Paper D5 §14, Theorem `thm:e34-C` (asymptotic form).**
Assuming `Huxley1972` ([Hux72]), for every `δ > 0` there is `L₀` such that for all `L ≥ L₀`
and every `L`-bit integer `n = m * 2^ℓ + b * (2^ℓ - 1)` with `b ∈ {0, 1}`, `m ≥ 1`, and
`0.64 L ≤ ℓ ≤ L - 2 log₂ L - 9`,
`|primeSum n - 2 * Nodd n| ≤ δ * (2 * Nodd n) + 7 * EL L * n`. -/
theorem thm_e34_C_asymp (hHux : Huxley1972) :
    ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ, ∀ L ℓ m b : ℕ, L₀ ≤ L →
      (64 : ℝ) / 100 * (L : ℝ) ≤ (ℓ : ℝ) →
      (ℓ : ℝ) ≤ (L : ℝ) - 2 * Real.logb 2 (L : ℝ) - 9 →
      b ≤ 1 → 1 ≤ m →
      2 ^ (L - 1) ≤ m * 2 ^ ℓ + b * (2 ^ ℓ - 1) →
      m * 2 ^ ℓ + b * (2 ^ ℓ - 1) < 2 ^ L →
      let n := m * 2 ^ ℓ + b * (2 ^ ℓ - 1)
      |primeSum n - 2 * (Nodd n : ℝ)| ≤ δ * (2 * (Nodd n : ℝ)) + 7 * EL L * (n : ℝ) := by
  intro δ hδ
  obtain ⟨Lh, hLh⟩ := thetaI_approx_of_huxley hHux δ hδ
  refine ⟨max Lh (10 ^ 12), fun L ℓ m b hL hℓ_lo hℓ_hi hb hm hn_lo hn_hi => ?_⟩
  intro n
  set m' := m - 1 + b
  set A := L - ℓ
  set A₁ := A - Nat.ceil (2 * Real.logb 2 (L : ℝ))
  have hL12 : 10 ^ 12 ≤ L := le_trans (le_max_right _ _) hL
  have hL_Lh : Lh ≤ L := le_trans (le_max_left _ _) hL
  have hLr : (10 ^ 12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL12
  have hlog_nn : 0 ≤ Real.logb 2 (L : ℝ) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hℓ_lt_L : ℓ < L := by
    have : (ℓ : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast this
  have hℓ1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast this
  have hA1_ge : 8 ≤ A₁ := by
    have hA_r : (A : ℝ) = (L : ℝ) - (ℓ : ℝ) := by rw [Nat.cast_sub (by omega)]
    have hceil : (Nat.ceil (2 * Real.logb 2 (L : ℝ)) : ℝ) < 2 * Real.logb 2 (L : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hle : Nat.ceil (2 * Real.logb 2 (L : ℝ)) + 8 ≤ A := by
      have : ((Nat.ceil (2 * Real.logb 2 (L : ℝ)) + 8 : ℕ) : ℝ) < (A : ℝ) := by
        push_cast; linarith
      exact le_of_lt (by exact_mod_cast this)
    omega
  have hm'_lt : m' < 2 ^ A := by
    have h1 : m' * 2 ^ ℓ < 2 ^ L := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
      · have : m' ≤ m - 1 := by dsimp [m']; omega
        have : m' * 2 ^ ℓ ≤ m * 2 ^ ℓ := Nat.mul_le_mul_right _ (by omega)
        omega
      · have : m' = m := by dsimp [m']; omega
        rw [this]; omega
    have h2 : 2 ^ L = 2 ^ A * 2 ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [h2] at h1
    exact (Nat.mul_lt_mul_right (by positivity : 0 < 2 ^ ℓ)).mp h1
  have hstep1 := sum_Ht_sub_bell_thetaI hL12 hℓ_lo hℓ_hi hb hm hn_lo hn_hi
  have hstep2 : |∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        b_ell ℓ (kt m' ℓ b t) * (thetaI ℓ t - (2 : ℝ) ^ ℓ)| ≤
      δ * (2 * (Nodd n : ℝ)) := by
    rw [two_mul_Nodd_eq hℓ1 hb hm]
    calc |∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
            b_ell ℓ (kt m' ℓ b t) * (thetaI ℓ t - (2 : ℝ) ^ ℓ)|
        ≤ ∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
            |b_ell ℓ (kt m' ℓ b t) * (thetaI ℓ t - (2 : ℝ) ^ ℓ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
            b_ell ℓ (kt m' ℓ b t) * (δ * (2 : ℝ) ^ ℓ) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hb_nn : 0 ≤ b_ell ℓ (kt m' ℓ b t) := by unfold b_ell; split_ifs <;> positivity
          rw [abs_mul, abs_of_nonneg hb_nn]
          refine mul_le_mul_of_nonneg_left ?_ hb_nn
          have ht1 : 1 ≤ t := by
            have hge := (mem_filter.mp ht).2
            have : 1 ≤ 2 ^ A₁ := Nat.one_le_pow A₁ 2 (by norm_num); omega
          have htle : (t + 1) * 2 ^ ℓ ≤ 2 ^ L := by
            have htT := (mem_filter.mp ht).1
            have : t ≤ m' := by simp only [goodT, mem_filter, mem_range] at htT; omega
            have h2 : 2 ^ L = 2 ^ A * 2 ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
            rw [h2]; exact Nat.mul_le_mul_right _ (by omega)
          exact hLh L ℓ t hL_Lh hℓ_lo hℓ_lt_L ht1 htle
      _ = δ * ∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
            (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ δ * ∑ t ∈ goodT m' ℓ b, (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hδ)
          refine Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => ?_
          refine mul_nonneg (by positivity) ?_
          unfold b_ell; split_ifs <;> positivity
  have hstep3 : |∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁),
        (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t)| ≤ 0.5 * EL L * (n : ℝ) := by
    have hnn : 0 ≤ ∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁),
        (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t) := by
      refine Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) ?_
      unfold b_ell; split_ifs <;> positivity
    rw [abs_of_nonneg hnn]
    have hb_le1 : ∀ t, b_ell ℓ (kt m' ℓ b t) ≤ 1 := by
      intro t; unfold b_ell; split_ifs with hk
      · rw [div_le_one (by positivity)]
        have : (ℓ - 1).choose ((kt m' ℓ b t - 1).toNat) ≤ 2 ^ (ℓ - 1) := by
          calc (ℓ - 1).choose ((kt m' ℓ b t - 1).toNat)
              ≤ ∑ i ∈ range (ℓ - 1 + 1), (ℓ - 1).choose i := by
                refine Finset.single_le_sum (fun _ _ => Nat.zero_le _) ?_
                simp only [mem_range]; omega
            _ = 2 ^ (ℓ - 1) := Nat.sum_range_choose (ℓ - 1)
        exact_mod_cast this
      · norm_num
    have hle_2 : ∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁),
        (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t) ≤ (2 : ℝ) ^ (ℓ + A₁) := by
      calc ∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁),
              (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t)
          ≤ ∑ _t ∈ range (2 ^ A₁), (2 : ℝ) ^ ℓ := by
            calc ∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁),
                    (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t)
                ≤ ∑ _t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), (2 : ℝ) ^ ℓ :=
                  Finset.sum_le_sum fun t _ => by
                    nlinarith [hb_le1 t, pow_pos (by norm_num : (0 : ℝ) < 2) ℓ]
              _ ≤ ∑ _t ∈ range (2 ^ A₁), (2 : ℝ) ^ ℓ := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                  intro t ht; simp only [mem_filter, mem_range] at ht ⊢; exact ht.2
        _ = (2 : ℝ) ^ (ℓ + A₁) := by
            rw [Finset.sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
              pow_add]; ring
    have h2A1 : (2 : ℝ) ^ (ℓ + A₁) ≤ 2 * (n : ℝ) / (L : ℝ) ^ 2 := by
      have h2L_le : (2 : ℝ) ^ L ≤ 2 * (n : ℝ) := by
        have h1 : 2 ^ L = 2 * 2 ^ (L - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have : 2 ^ L ≤ 2 * n := by omega
        exact_mod_cast this
      have hLsq : (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ (Nat.ceil (2 * Real.logb 2 (L : ℝ))) := by
        have h1 : (L : ℝ) ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 (L : ℝ)) := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by linarith : (0 : ℝ) < (L : ℝ)),
            Real.rpow_two]
        rw [h1, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      have hadd : (ℓ + A₁) + Nat.ceil (2 * Real.logb 2 (L : ℝ)) = L := by omega
      have hmul : (2 : ℝ) ^ (ℓ + A₁) * (2 : ℝ) ^ (Nat.ceil (2 * Real.logb 2 (L : ℝ))) = (2 : ℝ) ^ L := by
        rw [← pow_add, hadd]
      rw [le_div_iff₀ (by positivity)]
      calc (2 : ℝ) ^ (ℓ + A₁) * (L : ℝ) ^ 2
          ≤ (2 : ℝ) ^ (ℓ + A₁) * (2 : ℝ) ^ (Nat.ceil (2 * Real.logb 2 (L : ℝ))) :=
            mul_le_mul_of_nonneg_left hLsq (by positivity)
        _ = (2 : ℝ) ^ L := hmul
        _ ≤ 2 * (n : ℝ) := h2L_le
    have hEL_big : 2 / (L : ℝ) ^ 2 ≤ 0.5 * EL L := by
      unfold EL
      have hlog1 : 1 ≤ Real.logb 2 (L : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; linarith
      have hcube : 1 ≤ (Real.logb 2 (L : ℝ)) ^ 3 := one_le_pow₀ hlog1
      have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
      rw [div_le_iff₀ (by positivity)]
      have : 0.5 * (3e11 * (Real.logb 2 (L : ℝ)) ^ 3 / (L : ℝ)) * (L : ℝ) ^ 2 =
          0.5 * 3e11 * (Real.logb 2 (L : ℝ)) ^ 3 * (L : ℝ) := by
        field_simp [ne_of_gt hLpos]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hEL_big (Nat.cast_nonneg n)
    have heq : 2 / (L : ℝ) ^ 2 * (n : ℝ) = 2 * (n : ℝ) / (L : ℝ) ^ 2 := by ring
    linarith
  have hNodd_split : 2 * (Nodd n : ℝ) =
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t)) +
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t), (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t)) := by
    rw [two_mul_Nodd_eq hℓ1 hb hm, ← Finset.sum_filter_add_sum_filter_not (goodT m' ℓ b) (fun t => t < 2 ^ A₁)]
    congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext t; simp [not_lt]
  have hdiff_eq : primeSum n - 2 * (Nodd n : ℝ) =
      (primeSum n - ∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t) +
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        b_ell ℓ (kt m' ℓ b t) * (thetaI ℓ t - (2 : ℝ) ^ ℓ)) -
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁),
        (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t)) := by
    rw [hNodd_split]
    have hmul_sub : ∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        b_ell ℓ (kt m' ℓ b t) * (thetaI ℓ t - (2 : ℝ) ^ ℓ) =
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t) -
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [hmul_sub]; ring
  rw [hdiff_eq]
  have htri1 := abs_sub
    ((primeSum n - ∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
      b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t) +
     (∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
      b_ell ℓ (kt m' ℓ b t) * (thetaI ℓ t - (2 : ℝ) ^ ℓ)))
    (∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁),
      (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t))
  have htri2 := abs_add_le
    (primeSum n - ∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
      b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t)
    (∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
      b_ell ℓ (kt m' ℓ b t) * (thetaI ℓ t - (2 : ℝ) ^ ℓ))
  linarith

/-- **Paper D5 §14, Theorem `thm:e34-C` (lower bound and representation).**
Assuming `Huxley1972` ([Hux72]), there exist absolute constants `L₆` and `c₆ > 0` such that
for every `L ≥ L₆` and every `L`-bit integer `n = m * 2^ℓ + b * (2^ℓ - 1)` with `b ∈ {0, 1}`,
`m ≥ 1`, `0.64 L ≤ ℓ ≤ L - 2 log₂ L - 9`, not in `{2^k - 1 : k odd}` and not a power of `4`,
`c₆ * n / √L ≤ primeSum n`, and in particular `n = p + (n - p)` for a prime `p < n` with
`s(p) = s(n - p)`. -/
theorem thm_e34_C (hHux : Huxley1972) :
    ∃ (L₆ : ℕ) (c₆ : ℝ), 0 < c₆ ∧
      ∀ L ℓ m b : ℕ, L₆ ≤ L →
        (64 : ℝ) / 100 * (L : ℝ) ≤ (ℓ : ℝ) →
        (ℓ : ℝ) ≤ (L : ℝ) - 2 * Real.logb 2 (L : ℝ) - 9 →
        b ≤ 1 → 1 ≤ m →
        2 ^ (L - 1) ≤ m * 2 ^ ℓ + b * (2 ^ ℓ - 1) →
        m * 2 ^ ℓ + b * (2 ^ ℓ - 1) < 2 ^ L →
        let n := m * 2 ^ ℓ + b * (2 ^ ℓ - 1)
        ¬ IsOddMersenne n → ¬ IsPow4 n →
        c₆ * (n : ℝ) / Real.sqrt (L : ℝ) ≤ primeSum n ∧
        ∃ p : ℕ, p.Prime ∧ p < n ∧ 0 < n - p ∧ s p = s (n - p) := by
  set c_low : ℝ := 3 / 80 * Real.exp (-50)
  have hc_low : 0 < c_low := by positivity
  obtain ⟨L₁, hL₁⟩ := thm_e34_C_asymp hHux (1 / 2) (by norm_num)
  have hEL_tend : Filter.Tendsto (fun L : ℕ => 7 * EL L * Real.sqrt (L : ℝ))
      Filter.atTop (nhds 0) := by
    have hlog : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x ^ ((1 : ℝ) / 2))
        Filter.atTop (nhds 0) := by
      have h2 := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)
      have h3 : Filter.Tendsto (fun x : ℝ => (Real.log x / x ^ ((1 : ℝ) / 6)) ^ 3)
          Filter.atTop (nhds 0) := by
        simpa using h2.tendsto_div_nhds_zero.pow 3
      refine h3.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 6)) 3, ← Real.rpow_mul (le_of_lt hx)]
      congr 2; norm_num
    have hnat := hlog.comp tendsto_natCast_atTop_atTop
    have hscaled : Filter.Tendsto
        (fun L : ℕ => (7 * 3e11 / (Real.log 2) ^ 3) *
          ((Real.log (L : ℝ)) ^ 3 / (L : ℝ) ^ ((1 : ℝ) / 2)))
        Filter.atTop (nhds 0) := by
      simpa using hnat.const_mul (7 * 3e11 / (Real.log 2) ^ 3)
    refine hscaled.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    unfold EL Real.logb
    rw [Real.sqrt_eq_rpow]
    have hdiv : (L : ℝ) ^ ((1 : ℝ) / 2) / (L : ℝ) = 1 / (L : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [div_eq_div_iff (ne_of_gt hLpos) (by positivity), one_mul,
        ← Real.rpow_add hLpos]; norm_num
    have : 7 * (3e11 * (Real.log (L : ℝ) / Real.log 2) ^ 3 / (L : ℝ)) * (L : ℝ) ^ ((1 : ℝ) / 2) =
        (7 * 3e11 / (Real.log 2) ^ 3) * ((Real.log (L : ℝ)) ^ 3 * ((L : ℝ) ^ ((1 : ℝ) / 2) / (L : ℝ))) := by
      ring
    rw [this, hdiv]; ring
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.mp
    (hEL_tend.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < c_low / 4)))
  refine ⟨max (max L₁ L₂) 2000, c_low / 4, by positivity,
    fun L ℓ m b hL hℓ_lo hℓ_hi hb hm hn_lo hn_hi hnotM hnot4 => ?_⟩
  set n := m * 2 ^ ℓ + b * (2 ^ ℓ - 1)
  have hL2000 : 2000 ≤ L := le_trans (le_max_right _ _) hL
  have hL_L1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_L2 : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hℓ_lt_L : ℓ < L := by
    have hLr : (2000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2000
    have hlog_nn := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith : (1 : ℝ) ≤ (L : ℝ))
    have : (ℓ : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast this
  have hasymp := hL₁ L ℓ m b hL_L1 hℓ_lo hℓ_hi hb hm hn_lo hn_hi
  have hNodd_lo := two_mul_Nodd_lower hL2000 hℓ_lo hℓ_lt_L hb hm hn_hi hnotM hnot4
  have hEL_small : 7 * EL L * Real.sqrt (L : ℝ) ≤ c_low / 4 := by
    have hball := hL₂ L hL_L2
    rw [Real.dist_eq, sub_zero] at hball
    have hEL_nn : 0 ≤ 7 * EL L * Real.sqrt (L : ℝ) := by
      unfold EL
      have hLr : (2000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2000
      have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith : (1 : ℝ) ≤ (L : ℝ))
      positivity
    rw [abs_of_nonneg hEL_nn] at hball
    exact le_of_lt hball
  have h7EL : 7 * EL L * (n : ℝ) ≤ (c_low / 4) * (n : ℝ) / Real.sqrt (L : ℝ) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have := mul_le_mul_of_nonneg_right hEL_small (Nat.cast_nonneg n)
    linarith
  have hprime_lo : (c_low / 4) * (n : ℝ) / Real.sqrt (L : ℝ) ≤ primeSum n := by
    have h1 : (1 / 2 : ℝ) * (2 * (Nodd n : ℝ)) - 7 * EL L * (n : ℝ) ≤ primeSum n := by
      linarith [(abs_le.mp hasymp).1]
    have h2 : (c_low / 2) * (n : ℝ) / Real.sqrt (L : ℝ) ≤ (1 / 2 : ℝ) * (2 * (Nodd n : ℝ)) := by
      have heq : (c_low / 2) * (n : ℝ) / Real.sqrt (L : ℝ) =
          (1 / 2 : ℝ) * (c_low * (n : ℝ) / Real.sqrt (L : ℝ)) := by ring
      rw [heq]; linarith
    have hsub : (c_low / 2) * (n : ℝ) / Real.sqrt (L : ℝ) -
        (c_low / 4) * (n : ℝ) / Real.sqrt (L : ℝ) =
        (c_low / 4) * (n : ℝ) / Real.sqrt (L : ℝ) := by ring
    linarith
  refine ⟨hprime_lo, ?_⟩
  have hn_pos : 0 < n := by
    have : 1 ≤ 2 ^ (L - 1) := Nat.one_le_pow (L - 1) 2 (by norm_num)
    omega
  have hpos : 0 < primeSum n := lt_of_lt_of_le (by positivity) hprime_lo
  have hne : ((range n).filter (fun p => p.Prime ∧ s p = s (n - p))).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    unfold primeSum at hpos
    rw [hemp, Finset.sum_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨p, hp⟩ := hne
  simp only [mem_filter, mem_range] at hp
  exact ⟨p, hp.2.1, hp.1, by omega, hp.2.2⟩

#print axioms thm_e34_C_asymp
#print axioms thm_e34_C

end DigitSums.D5E34C
