import Mathlib
import DigitSums.D2Gem3aCore

/-!
# Paper D2, Section `sec:gem3a-level` — Binary Carry-Isolation Pairing Lemma (L014 Follow-Up)

Formalizes **Lemma `lem:gem3a2-pairing`** (`binary_carry_isolation_pairing`) of
`two_summands_elementary.tex` §`sec:gem3a-level`:
For `m₀ ≥ 1`, `2^r > m₀`, `B = 2r + 2`, `B ≤ ρ ≤ Λ`, `h : Fin m₀ → ℕ`, and `β ∈ ℝ`,
`‖2^{-Λ} ∑_{y < 2^Λ} ∏_{ε ∈ {0,1}^{m₀}} C^{|ε|} e_{β,Λ}(y + ∑_i ε_i h_i)‖ ≤ (1 - 2^{-2r} ‖β‖²)^{K(h)}`.

All theorems are proved unconditionally with standard Mathlib axioms only.
-/

namespace DigitSums.D2Gem3aPairing

open scoped BigOperators
open Complex Real Finset DigitSums.D2Gem3aCore

/-! ## Binary digit sum additivity on disjoint bit ranges -/



lemma s_two_mul (n : ℕ) : s (2 * n) = s n := by
  unfold s
  by_cases hn : n = 0
  · subst hn; simp
  · rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * n)]
    simp [Nat.mul_mod_right, Nat.mul_div_cancel_left n (by norm_num : 0 < 2)]

lemma s_two_mul_add_one (n : ℕ) : s (2 * n + 1) = s n + 1 := by
  unfold s
  rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * n + 1)]
  rw [show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]
  simp [add_comm]

lemma s_add_mul_two_pow (k : ℕ) : ∀ u v : ℕ, u < 2 ^ k → s (u + v * 2 ^ k) = s u + s v := by
  induction k with
  | zero =>
    intro u v hu
    have hu0 : u = 0 := by omega
    subst hu0; simp [s]
  | succ k ih =>
    intro u v hu
    rcases Nat.even_or_odd' u with ⟨u', rfl | rfl⟩
    · have h1 : 2 * u' + v * 2 ^ (k + 1) = 2 * (u' + v * 2 ^ k) := by rw [pow_succ']; ring
      rw [h1, s_two_mul, s_two_mul, ih u' v (by rw [pow_succ'] at hu; omega)]
    · have h1 : 2 * u' + 1 + v * 2 ^ (k + 1) = 2 * (u' + v * 2 ^ k) + 1 := by rw [pow_succ']; ring
      rw [h1, s_two_mul_add_one, s_two_mul_add_one, ih u' v (by rw [pow_succ'] at hu; omega)]
      ring

lemma s_two_pow (k : ℕ) : s (2 ^ k) = 1 := by
  have h := s_add_mul_two_pow k 0 1 (by positivity)
  simpa [s] using h

lemma s_add_two_pow {k u : ℕ} (hu : u < 2 ^ k) : s (u + 2 ^ k) = s u + 1 := by
  have h := s_add_mul_two_pow k u 1 hu
  simpa [s] using h

/-! ## Alternating sum over the Boolean cube -/

/-- Hamming weight of `ε : Fin m₀ → Bool`. -/
def boolWeight {m₀ : ℕ} (ε : Fin m₀ → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin m₀ => ε i = true)).card

/-- Alternating sum `∑_{ε : Fin m₀ → Bool} (-1)^{|ε|} = 0` for `m₀ ≥ 1`. -/
lemma sum_bool_alt {m₀ : ℕ} (hm₀ : 1 ≤ m₀) :
    ∑ ε : Fin m₀ → Bool, ((-1 : ℤ) ^ boolWeight ε) = 0 := by
  let i₀ : Fin m₀ := ⟨0, by omega⟩
  let flip : (Fin m₀ → Bool) → (Fin m₀ → Bool) := fun ε => Function.update ε i₀ (!ε i₀)
  have hflip_inv : ∀ ε, flip (flip ε) = ε := by
    intro ε; ext j
    by_cases hj : j = i₀
    · subst hj; simp [flip]
    · simp [flip, hj]
  have hflip_wt : ∀ ε, ((-1 : ℤ) ^ boolWeight (flip ε)) = -((-1 : ℤ) ^ boolWeight ε) := by
    intro ε
    by_cases h0 : ε i₀ = true
    · have hset : Finset.univ.filter (fun i : Fin m₀ => ε i = true) =
          insert i₀ (Finset.univ.filter (fun i : Fin m₀ => flip ε i = true)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flip]
        by_cases hj : j = i₀
        · subst hj; simp [h0]
        · simp [hj]
      have hnotmem : i₀ ∉ Finset.univ.filter (fun i : Fin m₀ => flip ε i = true) := by
        simp [flip, h0]
      have hcard : boolWeight ε = boolWeight (flip ε) + 1 := by
        unfold boolWeight; rw [hset, Finset.card_insert_of_notMem hnotmem]
      rw [hcard, pow_succ]; ring
    · have h0f : ε i₀ = false := Bool.eq_false_iff.mpr h0
      have hset : Finset.univ.filter (fun i : Fin m₀ => flip ε i = true) =
          insert i₀ (Finset.univ.filter (fun i : Fin m₀ => ε i = true)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flip]
        by_cases hj : j = i₀
        · subst hj; simp [h0f]
        · simp [hj]
      have hnotmem : i₀ ∉ Finset.univ.filter (fun i : Fin m₀ => ε i = true) := by
        simp [h0f]
      have hcard : boolWeight (flip ε) = boolWeight ε + 1 := by
        unfold boolWeight; rw [hset, Finset.card_insert_of_notMem hnotmem]
      rw [hcard, pow_succ]; ring
  have hS : (∑ ε : Fin m₀ → Bool, ((-1 : ℤ) ^ boolWeight ε)) =
      -(∑ ε : Fin m₀ → Bool, ((-1 : ℤ) ^ boolWeight ε)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun ε _ => flip ε) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ε₁ _ ε₂ _ heq
      have := congrArg flip heq
      rwa [hflip_inv, hflip_inv] at this
    · intro ε _; exact ⟨flip ε, Finset.mem_univ _, hflip_inv ε⟩
    · intro ε _; have := hflip_wt ε; omega
  omega

/-! ## Definitions for `lem:gem3a2-pairing` -/

/-- Good blocks `T(h) ⊆ {0, ..., ⌊ρ/B⌋ - 1}` where every `h i` has block digits `2^r`. -/
def goodBlocks (m₀ r ρ : ℕ) (h : Fin m₀ → ℕ) : Finset ℕ :=
  let B := 2 * r + 2
  (Finset.range (ρ / B)).filter (fun t => ∀ i : Fin m₀, (h i / 2 ^ (t * B)) % 2 ^ B = 2 ^ r)

/-- Number of good blocks `K(h)`. -/
def pairingK (m₀ r ρ : ℕ) (h : Fin m₀ → ℕ) : ℕ :=
  (goodBlocks m₀ r ρ h).card

/-- Subset sum `h_ε = ∑_{i : ε i = true} h i`. -/
def subsetShift {m₀ : ℕ} (h : Fin m₀ → ℕ) (ε : Fin m₀ → Bool) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m₀ => ε i = true), h i

/-- Truncated alternating digit-sum difference
`Δ(y) = ∑_{ε ∈ {0,1}^{m₀}} (-1)^{|ε|} s((y + h_ε) mod 2^Λ)`. -/
def deltaTrunc {m₀ : ℕ} (Λ : ℕ) (h : Fin m₀ → ℕ) (y : ℕ) : ℤ :=
  ∑ ε : Fin m₀ → Bool, ((-1 : ℤ) ^ boolWeight ε) * (s ((y + subsetShift h ε) % 2 ^ Λ) : ℤ)

/-- Conjugation operator `C^0 z = z`, `C^1 z = conj z` extended by parity of `k`. -/
def conjPow (k : ℕ) (z : ℂ) : ℂ :=
  if k % 2 = 0 then z else starRingEnd ℂ z

lemma prod_conjPow_ee_eq_ee_deltaTrunc {m₀ : ℕ} (Λ : ℕ) (h : Fin m₀ → ℕ) (β : ℝ) (y : ℕ) :
    (∏ ε : Fin m₀ → Bool,
      conjPow (boolWeight ε) (ee (β * (s ((y + subsetShift h ε) % 2 ^ Λ) : ℝ)))) =
    ee (β * (deltaTrunc Λ h y : ℝ)) := by
  have hterm : ∀ ε : Fin m₀ → Bool,
      conjPow (boolWeight ε) (ee (β * (s ((y + subsetShift h ε) % 2 ^ Λ) : ℝ))) =
      ee (β * (((-1 : ℤ) ^ boolWeight ε * (s ((y + subsetShift h ε) % 2 ^ Λ) : ℤ) : ℤ) : ℝ)) := by
    intro ε
    unfold conjPow
    by_cases hev : boolWeight ε % 2 = 0
    · rw [if_pos hev]
      have h1 : (-1 : ℤ) ^ boolWeight ε = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
      rw [h1, one_mul, Int.cast_natCast]
    · rw [if_neg hev]
      have h1 : (-1 : ℤ) ^ boolWeight ε = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
      rw [h1, neg_one_mul, Int.cast_neg, Int.cast_natCast]
      unfold ee
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
  simp_rw [hterm]
  unfold deltaTrunc
  rw [Int.cast_sum, Finset.mul_sum]
  -- Product of ee = ee of sum
  have hprod_ee : ∀ (S : Finset (Fin m₀ → Bool)) (f : (Fin m₀ → Bool) → ℝ),
      ∏ ε ∈ S, ee (f ε) = ee (∑ ε ∈ S, f ε) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp [ee_zero]
    | @insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, ee_add]
  exact hprod_ee Finset.univ _

/-! ## Carry-isolation shift identity on a single good block -/

/-- Core carry-isolation step: shifting `y` by `2^{tB + 2r}` on a good block `t` where `y` has
block digit `(2^r - m₀) 2^r` changes `Δ(y)` by `(-1)^{m₀ + 1}`. -/
lemma deltaTrunc_shift_good_block {m₀ r ρ Λ : ℕ} (hm₀ : 1 ≤ m₀) (hr : m₀ < 2 ^ r)
    (hρΛ : ρ ≤ Λ) (h : Fin m₀ → ℕ) {t : ℕ} (ht : t ∈ goodBlocks m₀ r ρ h)
    {y : ℕ} (hy : y < 2 ^ Λ)
    (hy_blk : (y / 2 ^ (t * (2 * r + 2))) % 2 ^ (2 * r + 2) = (2 ^ r - m₀) * 2 ^ r) :
    y + 2 ^ (t * (2 * r + 2) + 2 * r) < 2 ^ Λ ∧
    deltaTrunc Λ h (y + 2 ^ (t * (2 * r + 2) + 2 * r)) - deltaTrunc Λ h y = (-1 : ℤ) ^ (m₀ + 1) := by
  set B : ℕ := 2 * r + 2
  set j : ℕ := t * B
  set a₁ : ℕ := 2 ^ r - m₀
  set a₂ : ℕ := 2 ^ (r + 1) - m₀
  have ht_mem := Finset.mem_filter.mp ht
  have ht_lt : t < ρ / B := Finset.mem_range.mp ht_mem.1
  have hblk_h : ∀ i : Fin m₀, (h i / 2 ^ j) % 2 ^ B = 2 ^ r := ht_mem.2
  have hjB_le_ρ : j + B ≤ ρ := by
    have : (t + 1) * B ≤ (ρ / B) * B := Nat.mul_le_mul_right B (by omega)
    have hdiv : (ρ / B) * B ≤ ρ := Nat.div_mul_le_self ρ B
    have : j + B = (t + 1) * B := by ring
    omega
  have hjB_le_Λ : j + B ≤ Λ := hjB_le_ρ.trans hρΛ
  -- Decompose y into lo (< 2^j), mid (= a₁ * 2^r < 2^B), hi (< 2^(Λ - (j + B)))
  set y_lo : ℕ := y % 2 ^ j
  set y_hi : ℕ := y / 2 ^ (j + B)
  have hy_lo_lt : y_lo < 2 ^ j := Nat.mod_lt y (by positivity)
  have hy_decomp : y = y_lo + (a₁ * 2 ^ r) * 2 ^ j + y_hi * 2 ^ (j + B) := by
    have h1 : y = y % 2 ^ j + (y / 2 ^ j) * 2 ^ j := (Nat.mod_add_div' y (2 ^ j)).symm
    have h2 : y / 2 ^ j = (y / 2 ^ j) % 2 ^ B + ((y / 2 ^ j) / 2 ^ B) * 2 ^ B :=
      (Nat.mod_add_div' (y / 2 ^ j) (2 ^ B)).symm
    have h3 : (y / 2 ^ j) / 2 ^ B = y_hi := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    rw [hy_blk, h3] at h2
    calc y = y_lo + (y / 2 ^ j) * 2 ^ j := h1
      _ = y_lo + (a₁ * 2 ^ r + y_hi * 2 ^ B) * 2 ^ j := by rw [h2]
      _ = y_lo + (a₁ * 2 ^ r) * 2 ^ j + y_hi * (2 ^ B * 2 ^ j) := by ring
      _ = y_lo + (a₁ * 2 ^ r) * 2 ^ j + y_hi * 2 ^ (j + B) := by rw [← pow_add, add_comm B j]
  have ha2_eq : a₂ = a₁ + 2 ^ r := by
    simp only [a₁, a₂, pow_succ']; omega
  have ha2_shift : (a₂ * 2 ^ r) * 2 ^ j = (a₁ * 2 ^ r) * 2 ^ j + 2 ^ (j + 2 * r) := by
    rw [ha2_eq]
    have hpow : 2 ^ r * 2 ^ r * 2 ^ j = 2 ^ (j + 2 * r) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc ((a₁ + 2 ^ r) * 2 ^ r) * 2 ^ j = (a₁ * 2 ^ r) * 2 ^ j + 2 ^ r * 2 ^ r * 2 ^ j := by ring
      _ = (a₁ * 2 ^ r) * 2 ^ j + 2 ^ (j + 2 * r) := by rw [hpow]
  have hy'_decomp : y + 2 ^ (j + 2 * r) = y_lo + (a₂ * 2 ^ r) * 2 ^ j + y_hi * 2 ^ (j + B) := by
    calc y + 2 ^ (j + 2 * r)
        = y_lo + ((a₁ * 2 ^ r) * 2 ^ j + 2 ^ (j + 2 * r)) + y_hi * 2 ^ (j + B) := by
          rw [hy_decomp]; ring
      _ = y_lo + (a₂ * 2 ^ r) * 2 ^ j + y_hi * 2 ^ (j + B) := by rw [← ha2_shift]
  have hy_hi_lt : y_hi < 2 ^ (Λ - (j + B)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (j + B)), ← pow_add,
      show Λ - (j + B) + (j + B) = Λ by omega]
    exact hy
  have ha2_lt_B : a₂ * 2 ^ r < 2 ^ B := by
    have h1 : a₂ < 2 ^ (r + 1) := by simp only [a₂]; omega
    calc a₂ * 2 ^ r < 2 ^ (r + 1) * 2 ^ r := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 2 ^ (2 * r + 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by simp only [B]; omega)
  have hy'_lt : y + 2 ^ (j + 2 * r) < 2 ^ Λ := by
    rw [hy'_decomp]
    have hlo_mid : y_lo + (a₂ * 2 ^ r) * 2 ^ j < 2 ^ (j + B) := by
      have h1 : a₂ * 2 ^ r + 1 ≤ 2 ^ B := by omega
      calc y_lo + (a₂ * 2 ^ r) * 2 ^ j
          < 2 ^ j + (a₂ * 2 ^ r) * 2 ^ j := by omega
        _ = (a₂ * 2 ^ r + 1) * 2 ^ j := by ring
        _ ≤ 2 ^ B * 2 ^ j := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (j + B) := by rw [← pow_add, add_comm]
    have hhi_le : y_hi + 1 ≤ 2 ^ (Λ - (j + B)) := by omega
    calc y_lo + (a₂ * 2 ^ r) * 2 ^ j + y_hi * 2 ^ (j + B)
        < 2 ^ (j + B) + y_hi * 2 ^ (j + B) := by omega
      _ = (y_hi + 1) * 2 ^ (j + B) := by ring
      _ ≤ 2 ^ (Λ - (j + B)) * 2 ^ (j + B) := Nat.mul_le_mul_right _ hhi_le
      _ = 2 ^ Λ := by rw [← pow_add, show Λ - (j + B) + (j + B) = Λ by omega]
  refine ⟨hy'_lt, ?_⟩
  -- Compute per-ε difference: s((y' + h_ε) % 2^Λ) - s((y + h_ε) % 2^Λ) = s(a₂ + |ε|) - s(a₁ + |ε|)
  have hdiff_ε : ∀ ε : Fin m₀ → Bool,
      (s ((y + 2 ^ (j + 2 * r) + subsetShift h ε) % 2 ^ Λ) : ℤ) -
      (s ((y + subsetShift h ε) % 2 ^ Λ) : ℤ) =
      if boolWeight ε < m₀ then 1 else 0 := by
    intro ε
    set S : Finset (Fin m₀) := Finset.univ.filter (fun i => ε i = true)
    set ℓ : ℕ := boolWeight ε
    have hℓ_le : ℓ ≤ m₀ := by
      calc ℓ = S.card := rfl
        _ ≤ (Finset.univ : Finset (Fin m₀)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = m₀ := Fintype.card_fin m₀
    -- Decompose each h i on block j..j+B
    have hh_decomp : ∀ i : Fin m₀,
        h i = h i % 2 ^ j + 2 ^ r * 2 ^ j + (h i / 2 ^ (j + B)) * 2 ^ (j + B) := by
      intro i
      have h1 : h i = h i % 2 ^ j + (h i / 2 ^ j) * 2 ^ j := (Nat.mod_add_div' (h i) (2 ^ j)).symm
      have h2 : h i / 2 ^ j = (h i / 2 ^ j) % 2 ^ B + ((h i / 2 ^ j) / 2 ^ B) * 2 ^ B :=
        (Nat.mod_add_div' (h i / 2 ^ j) (2 ^ B)).symm
      have h3 : (h i / 2 ^ j) / 2 ^ B = h i / 2 ^ (j + B) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]
      rw [hblk_h i, h3] at h2
      calc h i = h i % 2 ^ j + (h i / 2 ^ j) * 2 ^ j := h1
        _ = h i % 2 ^ j + (2 ^ r + (h i / 2 ^ (j + B)) * 2 ^ B) * 2 ^ j := by rw [h2]
        _ = h i % 2 ^ j + 2 ^ r * 2 ^ j + (h i / 2 ^ (j + B)) * (2 ^ B * 2 ^ j) := by ring
        _ = h i % 2 ^ j + 2 ^ r * 2 ^ j + (h i / 2 ^ (j + B)) * 2 ^ (j + B) := by
            rw [show 2 ^ B * 2 ^ j = 2 ^ (j + B) by rw [← pow_add, add_comm]]
    set h_lo : ℕ := ∑ i ∈ S, h i % 2 ^ j
    set h_hi : ℕ := ∑ i ∈ S, h i / 2 ^ (j + B)
    have hshift_decomp : subsetShift h ε = h_lo + (ℓ * 2 ^ r) * 2 ^ j + h_hi * 2 ^ (j + B) := by
      unfold subsetShift
      calc ∑ i ∈ S, h i
          = ∑ i ∈ S, (h i % 2 ^ j + 2 ^ r * 2 ^ j + (h i / 2 ^ (j + B)) * 2 ^ (j + B)) :=
            Finset.sum_congr rfl (fun i _ => hh_decomp i)
        _ = (∑ i ∈ S, h i % 2 ^ j) + (∑ _i ∈ S, 2 ^ r * 2 ^ j) +
            ∑ i ∈ S, (h i / 2 ^ (j + B)) * 2 ^ (j + B) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = h_lo + (ℓ * 2 ^ r) * 2 ^ j + h_hi * 2 ^ (j + B) := by
            rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_mul]
            simp only [h_lo, h_hi, ℓ, boolWeight, S]; ring
    set rem : ℕ := (y_lo + h_lo) % 2 ^ j
    set c : ℕ := (y_lo + h_lo) / 2 ^ j
    have hrem_lt : rem < 2 ^ j := Nat.mod_lt _ (by positivity)
    have hc_lt : c < 2 ^ r := by
      rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ j)]
      have hh_lo_lt : h_lo ≤ ℓ * (2 ^ j - 1) := by
        calc h_lo = ∑ i ∈ S, h i % 2 ^ j := rfl
          _ ≤ ∑ _i ∈ S, (2 ^ j - 1) := Finset.sum_le_sum (fun i _ => by
              have := Nat.mod_lt (h i) (by positivity : 0 < 2 ^ j); omega)
          _ = ℓ * (2 ^ j - 1) := by rw [Finset.sum_const, smul_eq_mul]; rfl
      have h1 : y_lo + h_lo < (ℓ + 1) * 2 ^ j := by
        have h2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have : ℓ * (2 ^ j - 1) ≤ ℓ * 2 ^ j := Nat.mul_le_mul_left ℓ (Nat.sub_le _ _)
        nlinarith
      have h2 : (ℓ + 1) * 2 ^ j ≤ 2 ^ r * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
      omega
    have hsum_lo : y_lo + h_lo = rem + c * 2 ^ j := (Nat.mod_add_div' (y_lo + h_lo) (2 ^ j)).symm
    -- Helper: s((rem + M * 2^j + H * 2^(j+B)) % 2^Λ) = s(rem) + s(M) + s(H % 2^(Λ - (j+B))) when M < 2^B
    have hs_mod : ∀ M H : ℕ, M < 2 ^ B →
        s ((rem + M * 2 ^ j + H * 2 ^ (j + B)) % 2 ^ Λ) =
          s rem + s M + s (H % 2 ^ (Λ - (j + B))) := by
      intro M H hM
      have hremM_lt : rem + M * 2 ^ j < 2 ^ (j + B) := by
        calc rem + M * 2 ^ j < 2 ^ j + M * 2 ^ j := by omega
          _ = (M + 1) * 2 ^ j := by ring
          _ ≤ 2 ^ B * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (j + B) := by rw [← pow_add, add_comm]
      have hmod_eq : (rem + M * 2 ^ j + H * 2 ^ (j + B)) % 2 ^ Λ =
          rem + M * 2 ^ j + (H % 2 ^ (Λ - (j + B))) * 2 ^ (j + B) := by
        set K := 2 ^ (Λ - (j + B))
        have hΛpow : 2 ^ Λ = K * 2 ^ (j + B) := by
          simp only [K, ← pow_add, show Λ - (j + B) + (j + B) = Λ by omega]
        have hH : H = H % K + (H / K) * K := (Nat.mod_add_div' H K).symm
        have hrew : rem + M * 2 ^ j + H * 2 ^ (j + B) =
            (rem + M * 2 ^ j + (H % K) * 2 ^ (j + B)) + (H / K) * 2 ^ Λ := by
          conv_lhs => rw [hH]
          rw [hΛpow]; ring
        rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
        have hHK : H % K + 1 ≤ K := by have := Nat.mod_lt H (by positivity : 0 < K); omega
        calc rem + M * 2 ^ j + (H % K) * 2 ^ (j + B)
            < 2 ^ (j + B) + (H % K) * 2 ^ (j + B) := by omega
          _ = (H % K + 1) * 2 ^ (j + B) := by ring
          _ ≤ K * 2 ^ (j + B) := Nat.mul_le_mul_right _ hHK
          _ = 2 ^ Λ := hΛpow.symm
      rw [hmod_eq, s_add_mul_two_pow (j + B) (rem + M * 2 ^ j) _ hremM_lt,
        s_add_mul_two_pow j rem M hrem_lt]
    have hM1_lt : (a₁ + ℓ) * 2 ^ r + c < 2 ^ B := by
      have ha1ℓ : a₁ + ℓ ≤ 2 ^ r := by simp only [a₁]; omega
      have hpow : 2 ^ r * 2 ^ r + 2 ^ r ≤ 2 ^ B := by
        have h1 : 2 ^ r * 2 ^ r = 2 ^ (2 * r) := by rw [← pow_add]; congr 1; omega
        have h2 : 2 ^ r ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : 2 * 2 ^ (2 * r) ≤ 2 ^ B := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by simp only [B]; omega)
        omega
      nlinarith
    have hM2_lt : (a₂ + ℓ) * 2 ^ r + c < 2 ^ B := by
      have ha2ℓ : a₂ + ℓ ≤ 2 ^ (r + 1) := by simp only [a₂]; omega
      have hpow : 2 ^ (r + 1) * 2 ^ r + 2 ^ r ≤ 2 ^ B := by
        have h1 : 2 ^ (r + 1) * 2 ^ r = 2 ^ (2 * r + 1) := by rw [← pow_add]; congr 1; omega
        have h2 : 2 ^ r ≤ 2 ^ (2 * r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : 2 * 2 ^ (2 * r + 1) = 2 ^ B := by
          rw [← pow_succ']
        omega
      nlinarith
    have hy1_eq : y + subsetShift h ε =
        rem + ((a₁ + ℓ) * 2 ^ r + c) * 2 ^ j + (y_hi + h_hi) * 2 ^ (j + B) := by
      rw [hy_decomp, hshift_decomp]
      calc y_lo + a₁ * 2 ^ r * 2 ^ j + y_hi * 2 ^ (j + B) +
              (h_lo + ℓ * 2 ^ r * 2 ^ j + h_hi * 2 ^ (j + B))
          = (y_lo + h_lo) + (a₁ + ℓ) * 2 ^ r * 2 ^ j + (y_hi + h_hi) * 2 ^ (j + B) := by ring
        _ = rem + ((a₁ + ℓ) * 2 ^ r + c) * 2 ^ j + (y_hi + h_hi) * 2 ^ (j + B) := by
            rw [hsum_lo]; ring
    have hy2_eq : y + 2 ^ (j + 2 * r) + subsetShift h ε =
        rem + ((a₂ + ℓ) * 2 ^ r + c) * 2 ^ j + (y_hi + h_hi) * 2 ^ (j + B) := by
      rw [hy'_decomp, hshift_decomp]
      calc y_lo + a₂ * 2 ^ r * 2 ^ j + y_hi * 2 ^ (j + B) +
              (h_lo + ℓ * 2 ^ r * 2 ^ j + h_hi * 2 ^ (j + B))
          = (y_lo + h_lo) + (a₂ + ℓ) * 2 ^ r * 2 ^ j + (y_hi + h_hi) * 2 ^ (j + B) := by ring
        _ = rem + ((a₂ + ℓ) * 2 ^ r + c) * 2 ^ j + (y_hi + h_hi) * 2 ^ (j + B) := by
            rw [hsum_lo]; ring
    rw [hy1_eq, hy2_eq, hs_mod _ _ hM1_lt, hs_mod _ _ hM2_lt]
    have hs1 : s ((a₁ + ℓ) * 2 ^ r + c) = s c + s (a₁ + ℓ) := by
      rw [add_comm, s_add_mul_two_pow r c (a₁ + ℓ) hc_lt]
    have hs2 : s ((a₂ + ℓ) * 2 ^ r + c) = s c + s (a₂ + ℓ) := by
      rw [add_comm, s_add_mul_two_pow r c (a₂ + ℓ) hc_lt]
    rw [hs1, hs2]
    by_cases hlt : ℓ < m₀
    · rw [if_pos hlt]
      have ha1_lt : a₁ + ℓ < 2 ^ r := by simp only [a₁]; omega
      have ha2_add : a₂ + ℓ = (a₁ + ℓ) + 2 ^ r := by rw [ha2_eq]; omega
      rw [ha2_add, s_add_two_pow ha1_lt]
      push_cast; ring
    · rw [if_neg hlt]
      have hℓ_eq : ℓ = m₀ := by omega
      have ha1_eq : a₁ + ℓ = 2 ^ r := by simp only [a₁]; omega
      have ha2_eq' : a₂ + ℓ = 2 ^ (r + 1) := by simp only [a₂]; omega
      rw [ha1_eq, ha2_eq', s_two_pow r, s_two_pow (r + 1)]
      push_cast; ring
  -- Sum over all ε : Fin m₀ → Bool
  unfold deltaTrunc
  rw [← Finset.sum_sub_distrib]
  have hsum_eq :
      ∑ ε : Fin m₀ → Bool,
        (((-1 : ℤ) ^ boolWeight ε) * (s ((y + 2 ^ (j + 2 * r) + subsetShift h ε) % 2 ^ Λ) : ℤ) -
         ((-1 : ℤ) ^ boolWeight ε) * (s ((y + subsetShift h ε) % 2 ^ Λ) : ℤ)) =
      ∑ ε : Fin m₀ → Bool,
        if boolWeight ε < m₀ then ((-1 : ℤ) ^ boolWeight ε) else 0 := by
    apply Finset.sum_congr rfl; intro ε _
    rw [← mul_sub, hdiff_ε ε]
    split_ifs <;> ring
  rw [hsum_eq]
  let εAll : Fin m₀ → Bool := fun _ => true
  have hεAll_wt : boolWeight εAll = m₀ := by
    unfold boolWeight; simp [εAll]
  have hlt_iff : ∀ ε : Fin m₀ → Bool, boolWeight ε < m₀ ↔ ε ≠ εAll := by
    intro ε
    constructor
    · intro hlt heq; subst heq; omega
    · intro hne
      have hex : ∃ i : Fin m₀, ε i = false := by
        by_contra hall; push Not at hall
        apply hne; ext i
        cases h : ε i with
        | true => rfl
        | false => exact absurd h (hall i)
      obtain ⟨i, hi⟩ := hex
      have hss : Finset.univ.filter (fun j : Fin m₀ => ε j = true) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro heq
        have hmem : i ∈ Finset.univ.filter (fun j : Fin m₀ => ε j = true) := by
          rw [heq]; exact Finset.mem_univ i
        rw [Finset.mem_filter] at hmem
        simp [hi] at hmem
      have hcard := Finset.card_lt_card hss
      simpa [boolWeight] using hcard
  have hsum_all := sum_bool_alt hm₀
  have hsplit := Finset.add_sum_erase Finset.univ (fun ε : Fin m₀ → Bool => (-1 : ℤ) ^ boolWeight ε)
    (Finset.mem_univ εAll)
  have herase : ∑ ε : Fin m₀ → Bool, (if boolWeight ε < m₀ then (-1 : ℤ) ^ boolWeight ε else 0) =
      ∑ ε ∈ Finset.univ.erase εAll, (-1 : ℤ) ^ boolWeight ε := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ε; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hlt_iff, and_true]
  rw [herase]
  have hpow_succ : (-1 : ℤ) ^ (m₀ + 1) = -((-1 : ℤ) ^ m₀) := by rw [pow_succ]; ring
  rw [hεAll_wt] at hsplit
  linarith

/-! ## Main Theorem: `lem:gem3a2-pairing` -/

/-- **D2 Lemma `lem:gem3a2-pairing` (Binary carry-isolation pairing)**:
For `m₀ ≥ 1`, `m₀ < 2^r`, `B = 2r + 2`, `B ≤ ρ ≤ Λ`, `h : Fin m₀ → ℕ`, and `β ∈ ℝ`,
`‖2^{-Λ} ∑_{y < 2^Λ} ∏_{ε ∈ {0,1}^{m₀}} C^{|ε|} e_{β,Λ}(y + ∑_i ε_i h_i)‖ ≤ (1 - 2^{-2r} ‖β‖²)^{K(h)}`. -/
theorem binary_carry_isolation_pairing {m₀ r ρ Λ : ℕ} (hm₀ : 1 ≤ m₀) (hr : m₀ < 2 ^ r)
    (_hBρ : 2 * r + 2 ≤ ρ) (hρΛ : ρ ≤ Λ) (h : Fin m₀ → ℕ) (β : ℝ) :
    ‖((2 : ℂ) ^ Λ)⁻¹ * ∑ y ∈ Finset.range (2 ^ Λ),
        ∏ ε : Fin m₀ → Bool,
          conjPow (boolWeight ε) (ee (β * (s ((y + subsetShift h ε) % 2 ^ Λ) : ℝ)))‖ ≤
      (1 - (2 : ℝ) ^ (-(2 * r : ℤ)) * (distInt β) ^ 2) ^ (pairingK m₀ r ρ h) := by
  simp_rw [prod_conjPow_ee_eq_ee_deltaTrunc]
  set B : ℕ := 2 * r + 2
  set T : Finset ℕ := goodBlocks m₀ r ρ h
  set γ : ℝ := (2 : ℝ) ^ (1 - (B : ℤ)) * (1 - |Real.cos (Real.pi * β)|)
  have hγ_nn : 0 ≤ γ := by
    have hcos : |Real.cos (Real.pi * β)| ≤ 1 := abs_cos_le_one _
    exact mul_nonneg (by positivity) (by linarith)
  have hγ_le1 : γ ≤ 1 := by
    have hcos_nn : 0 ≤ |Real.cos (Real.pi * β)| := abs_nonneg _
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - (B : ℤ)) := by positivity
    have hpow : (2 : ℝ) ^ (1 - (B : ℤ)) ≤ 1 := by
      have : (1 - (B : ℤ)) ≤ 0 := by simp only [B]; omega
      exact zpow_le_one_of_nonpos₀ (by norm_num) this
    nlinarith
  -- Induction on the number of free blocks in T \ U, where U ⊆ range (ρ / B) is the set of fixed blocks
  -- and fixVal : ℕ → ℕ specifies the fixed block digit (< 2^B) on each block t ∈ U.
  let slice (U : Finset ℕ) (fv : ℕ → ℕ) : Finset ℕ :=
    (Finset.range (2 ^ Λ)).filter (fun y => ∀ t ∈ U, (y / 2 ^ (t * B)) % 2 ^ B = fv t)
  have hind : ∀ k : ℕ, ∀ U : Finset ℕ, U ⊆ Finset.range (ρ / B) →
      (T \ U).card = k →
      ∀ fv : ℕ → ℕ, (∀ t ∈ U, fv t < 2 ^ B) →
      ‖∑ y ∈ slice U fv, ee (β * (deltaTrunc Λ h y : ℝ))‖ ≤
        ((slice U fv).card : ℝ) * (1 - γ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro U _ _ fv _
      rw [pow_zero, mul_one]
      calc ‖∑ y ∈ slice U fv, ee (β * (deltaTrunc Λ h y : ℝ))‖
          ≤ ∑ y ∈ slice U fv, ‖ee (β * (deltaTrunc Λ h y : ℝ))‖ := norm_sum_le _ _
        _ = ∑ _y ∈ slice U fv, (1 : ℝ) := Finset.sum_congr rfl (fun _ _ => norm_ee _)
        _ = ((slice U fv).card : ℝ) := by simp
    | succ k ih =>
      intro U hU hcard fv hfv
      have hne : (T \ U).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨t, ht⟩ := hne
      have htT : t ∈ T := (Finset.mem_sdiff.mp ht).1
      have htU : t ∉ U := (Finset.mem_sdiff.mp ht).2
      have ht_rng : t ∈ Finset.range (ρ / B) := (Finset.mem_filter.mp htT).1
      have hU'sub : insert t U ⊆ Finset.range (ρ / B) := Finset.insert_subset ht_rng hU
      have hcard' : (T \ insert t U).card = k := by
        have : T \ insert t U = (T \ U).erase t := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [this, Finset.card_erase_of_mem ht]; omega
      -- Partition slice U fv by the block digit d = (y / 2^(t*B)) % 2^B ∈ range (2^B)
      let fvD : ℕ → ℕ → ℕ := fun d s => if s = t then d else fv s
      have hslice_part :
          ∑ y ∈ slice U fv, ee (β * (deltaTrunc Λ h y : ℝ)) =
          ∑ d ∈ Finset.range (2 ^ B), ∑ y ∈ slice (insert t U) (fvD d),
            ee (β * (deltaTrunc Λ h y : ℝ)) := by
        have hmaps : ∀ y ∈ slice U fv, (y / 2 ^ (t * B)) % 2 ^ B ∈ Finset.range (2 ^ B) :=
          fun y _ => Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        apply Finset.sum_congr rfl; intro d _
        apply Finset.sum_congr ?_ (fun _ _ => rfl)
        ext y
        simp only [slice, Finset.mem_filter, Finset.mem_insert, fvD]
        constructor
        · rintro ⟨⟨hy1, hy2⟩, hd⟩
          refine ⟨hy1, ?_⟩
          intro s hs
          rcases hs with rfl | hsU
          · simpa using hd
          · have hst : s ≠ t := fun h => htU (h ▸ hsU)
            simpa [hst] using hy2 s hsU
        · rintro ⟨hy1, hy2⟩
          refine ⟨⟨hy1, fun s hsU => ?_⟩, by simpa using hy2 t (Or.inl rfl)⟩
          have hst : s ≠ t := fun h => htU (h ▸ hsU)
          simpa [hst] using hy2 s (Or.inr hsU)
      -- All 2^B sub-slices have the same cardinality (via setting block t to d)
      set j : ℕ := t * B
      have hjB_le_Λ : j + B ≤ Λ := by
        have htlt : t < ρ / B := Finset.mem_range.mp ht_rng
        have : (t + 1) * B ≤ (ρ / B) * B := Nat.mul_le_mul_right B (by omega)
        have hdiv : (ρ / B) * B ≤ ρ := Nat.div_mul_le_self ρ B
        have : j + B = (t + 1) * B := by ring
        omega
      -- Helper: replacing block t of y with d' preserves all other blocks in range (ρ / B)
      have hreplace_blk : ∀ (y d' : ℕ), y < 2 ^ Λ → d' < 2 ^ B →
          let y' := y % 2 ^ j + d' * 2 ^ j + (y / 2 ^ (j + B)) * 2 ^ (j + B)
          y' < 2 ^ Λ ∧
          (y' / 2 ^ j) % 2 ^ B = d' ∧
          ∀ s ∈ Finset.range (ρ / B), s ≠ t →
            (y' / 2 ^ (s * B)) % 2 ^ B = (y / 2 ^ (s * B)) % 2 ^ B := by
        intro y d' hy hd' y'
        have hy_decomp : y = y % 2 ^ j + ((y / 2 ^ j) % 2 ^ B) * 2 ^ j +
            (y / 2 ^ (j + B)) * 2 ^ (j + B) := by
          have h1 := (Nat.mod_add_div' y (2 ^ j)).symm
          have h2 := (Nat.mod_add_div' (y / 2 ^ j) (2 ^ B)).symm
          have h3 : (y / 2 ^ j) / 2 ^ B = y / 2 ^ (j + B) := by
            rw [Nat.div_div_eq_div_mul, ← pow_add]
          rw [h3] at h2
          calc y = y % 2 ^ j + (y / 2 ^ j) * 2 ^ j := h1
            _ = y % 2 ^ j + ((y / 2 ^ j) % 2 ^ B + (y / 2 ^ (j + B)) * 2 ^ B) * 2 ^ j := by conv_lhs => rw [h2]
            _ = y % 2 ^ j + ((y / 2 ^ j) % 2 ^ B) * 2 ^ j + (y / 2 ^ (j + B)) * (2 ^ B * 2 ^ j) := by ring
            _ = y % 2 ^ j + ((y / 2 ^ j) % 2 ^ B) * 2 ^ j + (y / 2 ^ (j + B)) * 2 ^ (j + B) := by
                rw [← pow_add, add_comm B j]
        have hlo_mid_lt : y % 2 ^ j + d' * 2 ^ j < 2 ^ (j + B) := by
          have hlo := Nat.mod_lt y (by positivity : 0 < 2 ^ j)
          calc y % 2 ^ j + d' * 2 ^ j < 2 ^ j + d' * 2 ^ j := by omega
            _ = (d' + 1) * 2 ^ j := by ring
            _ ≤ 2 ^ B * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
            _ = 2 ^ (j + B) := by rw [← pow_add, add_comm]
        have hy'_lt : y' < 2 ^ Λ := by
          have hhi_lt : y / 2 ^ (j + B) < 2 ^ (Λ - (j + B)) := by
            rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (j + B)), ← pow_add,
              show Λ - (j + B) + (j + B) = Λ by omega]
            exact hy
          calc y' < 2 ^ (j + B) + (y / 2 ^ (j + B)) * 2 ^ (j + B) := by simp only [y']; omega
            _ = (y / 2 ^ (j + B) + 1) * 2 ^ (j + B) := by ring
            _ ≤ 2 ^ (Λ - (j + B)) * 2 ^ (j + B) := Nat.mul_le_mul_right _ (by omega)
            _ = 2 ^ Λ := by rw [← pow_add, show Λ - (j + B) + (j + B) = Λ by omega]
        have hy'_mid : (y' / 2 ^ j) % 2 ^ B = d' := by
          have hdiv : y' / 2 ^ j = d' + (y / 2 ^ (j + B)) * 2 ^ B := by
            have hrew : y' = y % 2 ^ j + (d' + (y / 2 ^ (j + B)) * 2 ^ B) * 2 ^ j := by
              simp only [y']; rw [pow_add]; ring
            rw [hrew, Nat.add_mul_div_right _ _ (by positivity),
              Nat.div_eq_of_lt (Nat.mod_lt y (by positivity)), zero_add]
          rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd']
        refine ⟨hy'_lt, hy'_mid, ?_⟩
        intro s _ hst
        rcases lt_or_gt_of_ne hst with hlt | hgt
        · -- s < t, so (s + 1) * B ≤ j
          have hsB_le : s * B + B ≤ j := by
            have : (s + 1) * B ≤ t * B := Nat.mul_le_mul_right B (by omega)
            simp only [j]; linarith
          have hmod_eq : y' % 2 ^ j = y % 2 ^ j := by
            have hrew : y' = y % 2 ^ j + (d' + (y / 2 ^ (j + B)) * 2 ^ B) * 2 ^ j := by
              simp only [y']; rw [pow_add]; ring
            rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_mod]
          have hmod_s : ∀ z : ℕ, (z / 2 ^ (s * B)) % 2 ^ B =
              ((z % 2 ^ j) / 2 ^ (s * B)) % 2 ^ B := by
            intro z
            have hpow : 2 ^ j = 2 ^ (s * B) * (2 ^ B * 2 ^ (j - (s * B + B))) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            have hz : z = z % 2 ^ j + (z / 2 ^ j) * 2 ^ j := (Nat.mod_add_div' z (2 ^ j)).symm
            have hz' : z = z % 2 ^ j + (z / 2 ^ j * (2 ^ B * 2 ^ (j - (s * B + B)))) * 2 ^ (s * B) := by
              calc z = z % 2 ^ j + (z / 2 ^ j) * 2 ^ j := hz
                _ = z % 2 ^ j + (z / 2 ^ j) * (2 ^ (s * B) * (2 ^ B * 2 ^ (j - (s * B + B)))) := by rw [hpow]
                _ = z % 2 ^ j + (z / 2 ^ j * (2 ^ B * 2 ^ (j - (s * B + B)))) * 2 ^ (s * B) := by ring
            conv_lhs => rw [hz']
            rw [Nat.add_mul_div_right _ _ (by positivity),
              show z / 2 ^ j * (2 ^ B * 2 ^ (j - (s * B + B))) =
                (z / 2 ^ j * 2 ^ (j - (s * B + B))) * 2 ^ B by ring,
              Nat.add_mul_mod_self_right]
          rw [hmod_s y', hmod_s y, hmod_eq]
        · -- t < s, so j + B ≤ s * B
          have hjB_le : j + B ≤ s * B := by
            have : (t + 1) * B ≤ s * B := Nat.mul_le_mul_right B (by omega)
            simp only [j]; linarith
          have hdiv_eq : y' / 2 ^ (j + B) = y / 2 ^ (j + B) := by
            simp only [y']
            rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo_mid_lt, zero_add]
          have hdiv_s : ∀ z : ℕ, z / 2 ^ (s * B) = (z / 2 ^ (j + B)) / 2 ^ (s * B - (j + B)) := by
            intro z
            rw [Nat.div_div_eq_div_mul, ← pow_add, show j + B + (s * B - (j + B)) = s * B by omega]
          rw [hdiv_s y', hdiv_s y, hdiv_eq]
      have hcard_sub : ∀ d ∈ Finset.range (2 ^ B),
          (slice (insert t U) (fvD d)).card * 2 ^ B = (slice U fv).card := by
        -- First show all slices have equal card to d = 0
        have heq_card : ∀ d ∈ Finset.range (2 ^ B),
            (slice (insert t U) (fvD d)).card = (slice (insert t U) (fvD 0)).card := by
          intro d hd
          have hdlt : d < 2 ^ B := Finset.mem_range.mp hd
          refine Finset.card_bij
            (fun y _ => y % 2 ^ j + 0 * 2 ^ j + (y / 2 ^ (j + B)) * 2 ^ (j + B)) ?_ ?_ ?_
          · intro y hy
            have hy' := Finset.mem_filter.mp hy
            have hylt : y < 2 ^ Λ := Finset.mem_range.mp hy'.1
            obtain ⟨h1, h2, h3⟩ := hreplace_blk y 0 hylt (by positivity)
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, ?_⟩
            intro s hs
            rcases Finset.mem_insert.mp hs with rfl | hsU
            · simpa [fvD] using h2
            · have hst : s ≠ t := fun h => htU (h ▸ hsU)
              simpa [fvD, hst] using (h3 s (hU hsU) hst).trans (hy'.2 s (Finset.mem_insert_of_mem hsU))
          · intro y₁ hy₁ y₂ hy₂ heq
            have h1 := Finset.mem_filter.mp hy₁
            have h2 := Finset.mem_filter.mp hy₂
            have hmid1 : (y₁ / 2 ^ j) % 2 ^ B = d := by simpa [fvD] using h1.2 t (Finset.mem_insert_self t U)
            have hmid2 : (y₂ / 2 ^ j) % 2 ^ B = d := by simpa [fvD] using h2.2 t (Finset.mem_insert_self t U)
            have hlo1 : y₁ % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
            have hlo2 : y₂ % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
            have hlo_eq : y₁ % 2 ^ j = y₂ % 2 ^ j := by
              have h1' : y₁ % 2 ^ j + 0 * 2 ^ j + y₁ / 2 ^ (j + B) * 2 ^ (j + B) =
                  y₁ % 2 ^ j + (y₁ / 2 ^ (j + B) * 2 ^ B) * 2 ^ j := by rw [pow_add]; ring
              have h2' : y₂ % 2 ^ j + 0 * 2 ^ j + y₂ / 2 ^ (j + B) * 2 ^ (j + B) =
                  y₂ % 2 ^ j + (y₂ / 2 ^ (j + B) * 2 ^ B) * 2 ^ j := by rw [pow_add]; ring
              rw [h1', h2'] at heq
              have h := congrArg (· % 2 ^ j) heq
              rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt hlo1, Nat.mod_eq_of_lt hlo2] at h
              exact h
            have hhi_eq : y₁ / 2 ^ (j + B) = y₂ / 2 ^ (j + B) := by
              have h := congrArg (· / 2 ^ (j + B)) heq
              simp only [zero_mul, add_zero] at h
              have hlt1 : y₁ % 2 ^ j < 2 ^ (j + B) :=
                lt_of_lt_of_le hlo1 (Nat.pow_le_pow_right (by norm_num) (by omega))
              have hlt2 : y₂ % 2 ^ j < 2 ^ (j + B) :=
                lt_of_lt_of_le hlo2 (Nat.pow_le_pow_right (by norm_num) (by omega))
              rw [Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_div_right _ _ (by positivity),
                Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2, zero_add, zero_add] at h
              exact h
            have hdec : ∀ y : ℕ, y = y % 2 ^ j + ((y / 2 ^ j) % 2 ^ B) * 2 ^ j +
                (y / 2 ^ (j + B)) * 2 ^ (j + B) := by
              intro y
              have a := (Nat.mod_add_div' y (2 ^ j)).symm
              have b := (Nat.mod_add_div' (y / 2 ^ j) (2 ^ B)).symm
              have c : (y / 2 ^ j) / 2 ^ B = y / 2 ^ (j + B) := by
                rw [Nat.div_div_eq_div_mul, ← pow_add]
              rw [c] at b
              calc y = y % 2 ^ j + (y / 2 ^ j) * 2 ^ j := a
                _ = y % 2 ^ j + ((y / 2 ^ j) % 2 ^ B + (y / 2 ^ (j + B)) * 2 ^ B) * 2 ^ j := by conv_lhs => rw [b]
                _ = y % 2 ^ j + ((y / 2 ^ j) % 2 ^ B) * 2 ^ j + (y / 2 ^ (j + B)) * (2 ^ B * 2 ^ j) := by ring
                _ = y % 2 ^ j + ((y / 2 ^ j) % 2 ^ B) * 2 ^ j + (y / 2 ^ (j + B)) * 2 ^ (j + B) := by
                    rw [← pow_add, add_comm B j]
            rw [hdec y₁, hdec y₂, hlo_eq, hmid1, hmid2, hhi_eq]
          · intro y hy
            have hy' := Finset.mem_filter.mp hy
            have hylt : y < 2 ^ Λ := Finset.mem_range.mp hy'.1
            obtain ⟨h1, h2, h3⟩ := hreplace_blk y d hylt hdlt
            let y' := y % 2 ^ j + d * 2 ^ j + (y / 2 ^ (j + B)) * 2 ^ (j + B)
            refine ⟨y', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, ?_⟩, ?_⟩
            · intro s hs
              rcases Finset.mem_insert.mp hs with rfl | hsU
              · simpa [fvD] using h2
              · have hst : s ≠ t := fun h => htU (h ▸ hsU)
                simpa [fvD, hst] using (h3 s (hU hsU) hst).trans (hy'.2 s (Finset.mem_insert_of_mem hsU))
            · have hmid0 : (y / 2 ^ j) % 2 ^ B = 0 := by simpa [fvD] using hy'.2 t (Finset.mem_insert_self t U)
              have hlo_eq : y' % 2 ^ j = y % 2 ^ j := by
                have hrew : y' = y % 2 ^ j + (d + (y / 2 ^ (j + B)) * 2 ^ B) * 2 ^ j := by
                  simp only [y']; rw [pow_add]; ring
                rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_mod]
              have hhi_eq : y' / 2 ^ (j + B) = y / 2 ^ (j + B) := by
                have hlo_mid : y % 2 ^ j + d * 2 ^ j < 2 ^ (j + B) := by
                  have hlo := Nat.mod_lt y (by positivity : 0 < 2 ^ j)
                  calc y % 2 ^ j + d * 2 ^ j < 2 ^ j + d * 2 ^ j := by omega
                    _ = (d + 1) * 2 ^ j := by ring
                    _ ≤ 2 ^ B * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
                    _ = 2 ^ (j + B) := by rw [← pow_add, add_comm]
                simp only [y']
                rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo_mid, zero_add]
              rw [hlo_eq, hhi_eq]
              have a := (Nat.mod_add_div' y (2 ^ j)).symm
              have b := (Nat.mod_add_div' (y / 2 ^ j) (2 ^ B)).symm
              have c : (y / 2 ^ j) / 2 ^ B = y / 2 ^ (j + B) := by
                rw [Nat.div_div_eq_div_mul, ← pow_add]
              rw [hmid0, c, zero_add] at b
              calc y % 2 ^ j + 0 * 2 ^ j + (y / 2 ^ (j + B)) * 2 ^ (j + B)
                  = y % 2 ^ j + (y / 2 ^ (j + B) * 2 ^ B) * 2 ^ j := by rw [pow_add]; ring
                _ = y % 2 ^ j + (y / 2 ^ j) * 2 ^ j := by rw [← b]
                _ = y := a.symm
        have hsum_card : (slice U fv).card = ∑ d ∈ Finset.range (2 ^ B), (slice (insert t U) (fvD d)).card := by
          have hmaps : ∀ y ∈ slice U fv, (y / 2 ^ (t * B)) % 2 ^ B ∈ Finset.range (2 ^ B) :=
            fun y _ => Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
          rw [Finset.card_eq_sum_card_fiberwise hmaps]
          apply Finset.sum_congr rfl; intro d _
          congr 1; ext y
          simp only [slice, Finset.mem_filter, Finset.mem_insert, fvD]
          constructor
          · rintro ⟨⟨hy1, hy2⟩, hd⟩
            refine ⟨hy1, ?_⟩
            intro s hs
            rcases hs with rfl | hsU
            · simpa using hd
            · have hst : s ≠ t := fun h => htU (h ▸ hsU)
              simpa [hst] using hy2 s hsU
          · rintro ⟨hy1, hy2⟩
            refine ⟨⟨hy1, fun s hsU => ?_⟩, by simpa using hy2 t (Or.inl rfl)⟩
            have hst : s ≠ t := fun h => htU (h ▸ hsU)
            simpa [hst] using hy2 s (Or.inr hsU)
        intro d hd
        rw [hsum_card, Finset.sum_congr rfl heq_card, Finset.sum_const, Finset.card_range, smul_eq_mul,
          heq_card d hd, mul_comm]
      -- Pair d₁ = (2^r - m₀) * 2^r and d₂ = (2^(r+1) - m₀) * 2^r
      set d₁ : ℕ := (2 ^ r - m₀) * 2 ^ r
      set d₂ : ℕ := (2 ^ (r + 1) - m₀) * 2 ^ r
      have hd₁_lt : d₁ < 2 ^ B := by
        have h1 : 2 ^ r - m₀ < 2 ^ r := by omega
        calc d₁ < 2 ^ r * 2 ^ r := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
          _ = 2 ^ (2 * r) := by rw [← pow_add]; congr 1; omega
          _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by simp only [B]; omega)
      have hd₂_lt : d₂ < 2 ^ B := by
        have h1 : 2 ^ (r + 1) - m₀ < 2 ^ (r + 1) := by omega
        calc d₂ < 2 ^ (r + 1) * 2 ^ r := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
          _ = 2 ^ (2 * r + 1) := by rw [← pow_add]; congr 1; omega
          _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by simp only [B]; omega)
      have hd₁_ne_d₂ : d₁ ≠ d₂ := by
        have h1 : 2 ^ r - m₀ < 2 ^ (r + 1) - m₀ := by rw [pow_succ']; omega
        have := Nat.mul_lt_mul_of_pos_right h1 (by positivity : 0 < 2 ^ r)
        omega
      -- Bijection between slice d₁ and slice d₂ via y ↦ y + 2^(j + 2r) multiplies ee(β Δ(y)) by ee(β (-1)^(m₀+1))
      have hpair_sum :
          (∑ y ∈ slice (insert t U) (fvD d₂), ee (β * (deltaTrunc Λ h y : ℝ))) =
          ee (β * (((-1 : ℤ) ^ (m₀ + 1) : ℤ) : ℝ)) *
            ∑ y ∈ slice (insert t U) (fvD d₁), ee (β * (deltaTrunc Λ h y : ℝ)) := by
        symm
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun y _ => y + 2 ^ (j + 2 * r)) ?_ ?_ ?_ ?_
        · intro y hy
          have hy' := Finset.mem_filter.mp hy
          have hylt : y < 2 ^ Λ := Finset.mem_range.mp hy'.1
          have hmid1 : (y / 2 ^ j) % 2 ^ B = d₁ := by simpa [fvD] using hy'.2 t (Finset.mem_insert_self t U)
          have hshift_eq : y + 2 ^ (j + 2 * r) =
              y % 2 ^ j + d₂ * 2 ^ j + (y / 2 ^ (j + B)) * 2 ^ (j + B) := by
            have hy_dec : y = y % 2 ^ j + d₁ * 2 ^ j + (y / 2 ^ (j + B)) * 2 ^ (j + B) := by
              have a := (Nat.mod_add_div' y (2 ^ j)).symm
              have b := (Nat.mod_add_div' (y / 2 ^ j) (2 ^ B)).symm
              have c : (y / 2 ^ j) / 2 ^ B = y / 2 ^ (j + B) := by
                rw [Nat.div_div_eq_div_mul, ← pow_add]
              rw [hmid1, c] at b
              calc y = y % 2 ^ j + (y / 2 ^ j) * 2 ^ j := a
                _ = y % 2 ^ j + (d₁ + (y / 2 ^ (j + B)) * 2 ^ B) * 2 ^ j := by rw [b]
                _ = y % 2 ^ j + d₁ * 2 ^ j + (y / 2 ^ (j + B)) * (2 ^ B * 2 ^ j) := by ring
                _ = y % 2 ^ j + d₁ * 2 ^ j + (y / 2 ^ (j + B)) * 2 ^ (j + B) := by
                    rw [← pow_add, add_comm B j]
            have hd2_eq : d₂ = d₁ + 2 ^ (2 * r) := by
              simp only [d₁, d₂]
              have hsub : 2 ^ (r + 1) - m₀ = (2 ^ r - m₀) + 2 ^ r := by rw [pow_succ']; omega
              rw [hsub, add_mul, ← pow_add, show r + r = 2 * r by omega]
            conv_lhs => rw [hy_dec]
            rw [hd2_eq, add_mul, ← pow_add, add_comm (2 * r) j]; ring
          obtain ⟨h1, h2, h3⟩ := hreplace_blk y d₂ hylt hd₂_lt
          rw [← hshift_eq] at h1 h2 h3
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, ?_⟩
          intro s hs
          rcases Finset.mem_insert.mp hs with rfl | hsU
          · simpa [fvD] using h2
          · have hst : s ≠ t := fun h => htU (h ▸ hsU)
            simpa [fvD, hst] using (h3 s (hU hsU) hst).trans (hy'.2 s (Finset.mem_insert_of_mem hsU))
        · intro y₁ _ y₂ _ heq; omega
        · intro y' hy'
          have hy'm := Finset.mem_filter.mp hy'
          have hy'lt : y' < 2 ^ Λ := Finset.mem_range.mp hy'm.1
          have hmid2 : (y' / 2 ^ j) % 2 ^ B = d₂ := by simpa [fvD] using hy'm.2 t (Finset.mem_insert_self t U)
          obtain ⟨h1, h2, h3⟩ := hreplace_blk y' d₁ hy'lt hd₁_lt
          let y := y' % 2 ^ j + d₁ * 2 ^ j + (y' / 2 ^ (j + B)) * 2 ^ (j + B)
          have hadd : y + 2 ^ (j + 2 * r) = y' := by
            have hy'_dec : y' = y' % 2 ^ j + d₂ * 2 ^ j + (y' / 2 ^ (j + B)) * 2 ^ (j + B) := by
              have a := (Nat.mod_add_div' y' (2 ^ j)).symm
              have b := (Nat.mod_add_div' (y' / 2 ^ j) (2 ^ B)).symm
              have c : (y' / 2 ^ j) / 2 ^ B = y' / 2 ^ (j + B) := by
                rw [Nat.div_div_eq_div_mul, ← pow_add]
              rw [hmid2, c] at b
              calc y' = y' % 2 ^ j + (y' / 2 ^ j) * 2 ^ j := a
                _ = y' % 2 ^ j + (d₂ + (y' / 2 ^ (j + B)) * 2 ^ B) * 2 ^ j := by rw [b]
                _ = y' % 2 ^ j + d₂ * 2 ^ j + (y' / 2 ^ (j + B)) * (2 ^ B * 2 ^ j) := by ring
                _ = y' % 2 ^ j + d₂ * 2 ^ j + (y' / 2 ^ (j + B)) * 2 ^ (j + B) := by
                    rw [← pow_add, add_comm B j]
            have hd2_eq : d₂ = d₁ + 2 ^ (2 * r) := by
              simp only [d₁, d₂]
              have hsub : 2 ^ (r + 1) - m₀ = (2 ^ r - m₀) + 2 ^ r := by rw [pow_succ']; omega
              rw [hsub, add_mul, ← pow_add, show r + r = 2 * r by omega]
            rw [hy'_dec, hd2_eq, add_mul, ← pow_add, add_comm (2 * r) j]; simp only [y]; ring
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, ?_⟩, hadd⟩
          intro s hs
          rcases Finset.mem_insert.mp hs with rfl | hsU
          · simpa [fvD] using h2
          · have hst : s ≠ t := fun h => htU (h ▸ hsU)
            simpa [fvD, hst] using (h3 s (hU hsU) hst).trans (hy'm.2 s (Finset.mem_insert_of_mem hsU))
        · intro y hy
          have hy' := Finset.mem_filter.mp hy
          have hylt : y < 2 ^ Λ := Finset.mem_range.mp hy'.1
          have hmid1 : (y / 2 ^ j) % 2 ^ B = d₁ := by simpa [fvD] using hy'.2 t (Finset.mem_insert_self t U)
          have hδ := (deltaTrunc_shift_good_block hm₀ hr hρΛ h htT hylt hmid1).2
          have hδ_eq : (deltaTrunc Λ h (y + 2 ^ (j + 2 * r)) : ℝ) =
              (deltaTrunc Λ h y : ℝ) + (((-1 : ℤ) ^ (m₀ + 1) : ℤ) : ℝ) := by
            have h := congrArg (Int.cast (R := ℝ)) hδ
            push_cast at h ⊢; linarith
          rw [hδ_eq, mul_add, ee_add, mul_comm]
      -- Combine the paired terms d₁, d₂ and the remaining 2^B - 2 terms
      have hpair_norm :
          ‖(∑ y ∈ slice (insert t U) (fvD d₁), ee (β * (deltaTrunc Λ h y : ℝ))) +
           (∑ y ∈ slice (insert t U) (fvD d₂), ee (β * (deltaTrunc Λ h y : ℝ)))‖ ≤
          2 * |Real.cos (Real.pi * β)| *
            ((slice (insert t U) (fvD d₁)).card : ℝ) * (1 - γ) ^ k := by
        rw [hpair_sum, show (∑ y ∈ slice (insert t U) (fvD d₁), ee (β * (deltaTrunc Λ h y : ℝ))) +
            ee (β * (((-1 : ℤ) ^ (m₀ + 1) : ℤ) : ℝ)) *
              ∑ y ∈ slice (insert t U) (fvD d₁), ee (β * (deltaTrunc Λ h y : ℝ)) =
            (1 + ee (β * (((-1 : ℤ) ^ (m₀ + 1) : ℤ) : ℝ))) *
              ∑ y ∈ slice (insert t U) (fvD d₁), ee (β * (deltaTrunc Λ h y : ℝ)) by ring,
          norm_mul]
        erw [norm_one_add_ee (β * (((-1 : ℤ) ^ (m₀ + 1) : ℤ) : ℝ))]
        have hcos_eq : |Real.cos (Real.pi * (β * (((-1 : ℤ) ^ (m₀ + 1) : ℤ) : ℝ)))| =
            |Real.cos (Real.pi * β)| := by
          rcases neg_one_pow_eq_or ℤ (m₀ + 1) with h1 | hm1
          · rw [h1]; simp
          · rw [hm1]; simp [Real.cos_neg]
        rw [hcos_eq]
        have hih1 : ‖∑ y ∈ slice (insert t U) (fvD d₁), ee (β * (deltaTrunc Λ h y : ℝ))‖ ≤
            ((slice (insert t U) (fvD d₁)).card : ℝ) * (1 - γ) ^ k := by
          apply ih (insert t U) hU'sub hcard' (fvD d₁)
          intro s hs; rcases Finset.mem_insert.mp hs with rfl | hsU
          · simpa [fvD] using hd₁_lt
          · have hst : s ≠ t := fun h => htU (h ▸ hsU); simpa [fvD, hst] using hfv s hsU
        have hmul := mul_le_mul_of_nonneg_left hih1 (by positivity : 0 ≤ 2 * |Real.cos (Real.pi * β)|)
        linarith
      -- Split range (2^B) into {d₁, d₂} and rest = (range (2^B)).erase d₁ |>.erase d₂
      let rest : Finset ℕ := ((Finset.range (2 ^ B)).erase d₁).erase d₂
      have hd₁_mem : d₁ ∈ Finset.range (2 ^ B) := Finset.mem_range.mpr hd₁_lt
      have hd₂_mem : d₂ ∈ (Finset.range (2 ^ B)).erase d₁ :=
        Finset.mem_erase.mpr ⟨hd₁_ne_d₂.symm, Finset.mem_range.mpr hd₂_lt⟩
      have hsplit_d :
          (∑ d ∈ Finset.range (2 ^ B), ∑ y ∈ slice (insert t U) (fvD d),
            ee (β * (deltaTrunc Λ h y : ℝ))) =
          ((∑ y ∈ slice (insert t U) (fvD d₁), ee (β * (deltaTrunc Λ h y : ℝ))) +
           (∑ y ∈ slice (insert t U) (fvD d₂), ee (β * (deltaTrunc Λ h y : ℝ)))) +
          ∑ d ∈ rest, ∑ y ∈ slice (insert t U) (fvD d), ee (β * (deltaTrunc Λ h y : ℝ)) := by
        rw [← Finset.add_sum_erase _ _ hd₁_mem, ← Finset.add_sum_erase _ _ hd₂_mem]; ring
      have hrest_norm :
          ‖∑ d ∈ rest, ∑ y ∈ slice (insert t U) (fvD d), ee (β * (deltaTrunc Λ h y : ℝ))‖ ≤
          ((2 ^ B - 2 : ℕ) : ℝ) * ((slice (insert t U) (fvD d₁)).card : ℝ) * (1 - γ) ^ k := by
        calc ‖∑ d ∈ rest, ∑ y ∈ slice (insert t U) (fvD d), ee (β * (deltaTrunc Λ h y : ℝ))‖
            ≤ ∑ d ∈ rest, ‖∑ y ∈ slice (insert t U) (fvD d), ee (β * (deltaTrunc Λ h y : ℝ))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ d ∈ rest, ((slice (insert t U) (fvD d)).card : ℝ) * (1 - γ) ^ k := by
              apply Finset.sum_le_sum; intro d hd
              have hd_rng : d ∈ Finset.range (2 ^ B) :=
                Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)
              apply ih (insert t U) hU'sub hcard' (fvD d)
              intro s hs; rcases Finset.mem_insert.mp hs with rfl | hsU
              · simpa [fvD] using Finset.mem_range.mp hd_rng
              · have hst : s ≠ t := fun h => htU (h ▸ hsU); simpa [fvD, hst] using hfv s hsU
          _ = ∑ _d ∈ rest, ((slice (insert t U) (fvD d₁)).card : ℝ) * (1 - γ) ^ k := by
              apply Finset.sum_congr rfl; intro d hd
              have hd_rng : d ∈ Finset.range (2 ^ B) :=
                Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)
              have hc1 := hcard_sub d hd_rng
              have hc2 := hcard_sub d₁ hd₁_mem
              have hceq : (slice (insert t U) (fvD d)).card = (slice (insert t U) (fvD d₁)).card :=
                Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ B) (hc1.trans hc2.symm)
              rw [hceq]
          _ = (rest.card : ℝ) * (((slice (insert t U) (fvD d₁)).card : ℝ) * (1 - γ) ^ k) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((2 ^ B - 2 : ℕ) : ℝ) * ((slice (insert t U) (fvD d₁)).card : ℝ) * (1 - γ) ^ k := by
              have hrc : rest.card = 2 ^ B - 2 := by
                simp only [rest, Finset.card_erase_of_mem hd₂_mem, Finset.card_erase_of_mem hd₁_mem,
                  Finset.card_range]; omega
              rw [hrc]; ring
      rw [hslice_part, hsplit_d]
      have h2B_ge2 : 2 ≤ 2 ^ B := by
        have : 1 ≤ B := by simp only [B]; omega
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) this
      have hcard_eqR : ((slice (insert t U) (fvD d₁)).card : ℝ) * (2 : ℝ) ^ B =
          ((slice U fv).card : ℝ) := by
        exact_mod_cast hcard_sub d₁ hd₁_mem
      have hfactor : (((2 ^ B - 2 : ℕ) : ℝ) + 2 * |Real.cos (Real.pi * β)|) =
          (2 : ℝ) ^ B * (1 - γ) := by
        rw [Nat.cast_sub h2B_ge2, Nat.cast_pow, Nat.cast_ofNat]
        simp only [γ, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
        field_simp [(by positivity : (2 : ℝ) ^ B ≠ 0)]
        ring
      calc ‖((∑ y ∈ slice (insert t U) (fvD d₁), ee (β * (deltaTrunc Λ h y : ℝ))) +
             (∑ y ∈ slice (insert t U) (fvD d₂), ee (β * (deltaTrunc Λ h y : ℝ)))) +
            ∑ d ∈ rest, ∑ y ∈ slice (insert t U) (fvD d), ee (β * (deltaTrunc Λ h y : ℝ))‖
          ≤ ‖(∑ y ∈ slice (insert t U) (fvD d₁), ee (β * (deltaTrunc Λ h y : ℝ))) +
             (∑ y ∈ slice (insert t U) (fvD d₂), ee (β * (deltaTrunc Λ h y : ℝ)))‖ +
            ‖∑ d ∈ rest, ∑ y ∈ slice (insert t U) (fvD d), ee (β * (deltaTrunc Λ h y : ℝ))‖ :=
            norm_add_le _ _
        _ ≤ 2 * |Real.cos (Real.pi * β)| * ((slice (insert t U) (fvD d₁)).card : ℝ) * (1 - γ) ^ k +
            ((2 ^ B - 2 : ℕ) : ℝ) * ((slice (insert t U) (fvD d₁)).card : ℝ) * (1 - γ) ^ k :=
            add_le_add hpair_norm hrest_norm
        _ = (((2 ^ B - 2 : ℕ) : ℝ) + 2 * |Real.cos (Real.pi * β)|) *
            ((slice (insert t U) (fvD d₁)).card : ℝ) * (1 - γ) ^ k := by ring
        _ = ((2 : ℝ) ^ B * (1 - γ)) * ((slice (insert t U) (fvD d₁)).card : ℝ) * (1 - γ) ^ k := by
            rw [hfactor]
        _ = (((slice (insert t U) (fvD d₁)).card : ℝ) * (2 : ℝ) ^ B) * (1 - γ) ^ (k + 1) := by
            rw [pow_succ]; ring
        _ = ((slice U fv).card : ℝ) * (1 - γ) ^ (k + 1) := by rw [hcard_eqR]
  -- Apply hind with U = ∅
  have hmain := hind (pairingK m₀ r ρ h) ∅ (Finset.empty_subset _) (by simp [pairingK, T])
    (fun _ => 0) (fun _ h => absurd h (Finset.notMem_empty _))
  have hslice_empty : slice ∅ (fun _ => 0) = Finset.range (2 ^ Λ) := by
    ext y; simp [slice]
  rw [hslice_empty, Finset.card_range] at hmain
  -- Compare 1 - γ with 1 - 2^{-2r} ‖β‖²
  have hγ_ge : (2 : ℝ) ^ (-(2 * r : ℤ)) * (distInt β) ^ 2 ≤ γ := by
    have hcos_le : |Real.cos (Real.pi * β)| ≤ 1 - 2 * (distInt β) ^ 2 := by
      have h1 := norm_one_add_ee_le β
      rw [norm_one_add_ee] at h1
      linarith
    have hpow_eq : (2 : ℝ) ^ (1 - (B : ℤ)) * 2 = (2 : ℝ) ^ (-(2 * r : ℤ)) := by
      have h1 : (2 : ℝ) ^ (1 - (B : ℤ)) * (2 : ℝ) ^ (1 : ℤ) = (2 : ℝ) ^ (1 - (B : ℤ) + 1) :=
        (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _).symm
      rw [zpow_one] at h1
      rw [h1]; congr 1; simp only [B]; omega
    simp only [γ]
    calc (2 : ℝ) ^ (-(2 * r : ℤ)) * (distInt β) ^ 2
        = (2 : ℝ) ^ (1 - (B : ℤ)) * (2 * (distInt β) ^ 2) := by rw [← hpow_eq]; ring
      _ ≤ (2 : ℝ) ^ (1 - (B : ℤ)) * (1 - |Real.cos (Real.pi * β)|) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
  have h2Λpos : (0 : ℝ) < (2 : ℝ) ^ Λ := by positivity
  calc ((2 : ℝ) ^ Λ)⁻¹ * ‖∑ y ∈ Finset.range (2 ^ Λ), ee (β * (deltaTrunc Λ h y : ℝ))‖
      ≤ ((2 : ℝ) ^ Λ)⁻¹ * (((2 ^ Λ : ℕ) : ℝ) * (1 - γ) ^ (pairingK m₀ r ρ h)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (1 - γ) ^ (pairingK m₀ r ρ h) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, inv_mul_cancel₀ h2Λpos.ne', one_mul]
    _ ≤ (1 - (2 : ℝ) ^ (-(2 * r : ℤ)) * (distInt β) ^ 2) ^ (pairingK m₀ r ρ h) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _

/-! ## Axiom audit -/

#print axioms binary_carry_isolation_pairing

end DigitSums.D2Gem3aPairing
