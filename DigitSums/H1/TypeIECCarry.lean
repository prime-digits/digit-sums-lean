import Mathlib

/-!
# Binary digits of sums: carries across tiles (proof of `lem:EC`)

Final text `/tmp/final/P1.tex`, ll. 2620–2623 (proof of `lem:EC`): "Tile each surviving fragment
… in lengths `B` … Every marked run starts after a reset or prepended tile, killing incoming
carries `≤ H`; each marked lane displays `kv` at a vertex taking `k` second endpoints, fitting
even for `k = H`, and no carry leaves a marked run."

This file contains the arithmetic of digits of a sum of natural numbers `∑_{i ∈ s} n_i` (the
values of the summands of one fragment at one cube vertex) cut into tiles
`[tlo k, tlo (k+1))` with `tlo 0 = 0`, `tlo k = σ + (k-1) B` for `k ≥ 1`. A set `M` of tiles is
*marked*: on a marked tile the local sum of the summands has no carry out, and the tile below an
unmarked-predecessor marked tile carries only zero digits (reset). Then

* `dig_marked`: the digits of the sum on a marked tile are those of the local sum of the summands
  on that tile;
* `dig_unmarked`: the digits of the sum off the marked tiles depend only on the digits of the
  summands off the marked tiles.

All results proved (standard axioms).
-/

open Finset
open scoped BigOperators

namespace DigitSums.H1.TypeI

/-- The binary digit `⌊N / 2^t⌋ mod 2`. -/
def dig (N t : ℕ) : ℕ := N / 2 ^ t % 2

lemma dig_eq_mod (N t : ℕ) : dig N t = N % 2 ^ (t + 1) / 2 ^ t := by
  unfold dig
  rw [Nat.mod_pow_succ, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add]

lemma dig_lt_two (N t : ℕ) : dig N t < 2 := Nat.mod_lt _ (by norm_num)

lemma dig_mod (N L t : ℕ) (ht : t < L) : dig (N % 2 ^ L) t = dig N t := by
  rw [dig_eq_mod, dig_eq_mod, Nat.mod_mod_of_dvd]
  exact pow_dvd_pow 2 (by omega)

lemma dig_sum_mod {κ : Type*} (s : Finset κ) (m : κ → ℕ) {t L : ℕ} (ht : t < L) :
    dig (∑ i ∈ s, m i) t = dig (∑ i ∈ s, m i % 2 ^ L) t := by
  rw [← dig_mod _ L t ht, ← dig_mod (∑ i ∈ s, m i % 2 ^ L) L t ht, Finset.sum_nat_mod]

lemma dig_div (N p u : ℕ) : dig (N / 2 ^ p) u = dig N (p + u) := by
  unfold dig; rw [Nat.div_div_eq_div_mul, ← pow_add]

lemma sum_eq_low_add (s : Finset κ) (n : κ → ℕ) (p : ℕ) :
    ∑ i ∈ s, n i = ∑ i ∈ s, n i % 2 ^ p + 2 ^ p * ∑ i ∈ s, n i / 2 ^ p := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (Nat.mod_add_div _ _).symm

/-- A carry-free cut at `p`: the digits above `p` are those of the sum of the high parts. -/
lemma dig_cut {κ : Type*} (s : Finset κ) (n : κ → ℕ) {p t : ℕ}
    (hp : ∑ i ∈ s, n i % 2 ^ p < 2 ^ p) (ht : p ≤ t) :
    dig (∑ i ∈ s, n i) t = dig (∑ i ∈ s, n i / 2 ^ p) (t - p) := by
  rw [sum_eq_low_add s n p]
  set a := ∑ i ∈ s, n i % 2 ^ p
  set b := ∑ i ∈ s, n i / 2 ^ p
  have h1 : (a + 2 ^ p * b) / 2 ^ p = b := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hp, zero_add]
  have h2 : (a + 2 ^ p * b) / 2 ^ t = b / 2 ^ (t - p) := by
    calc (a + 2 ^ p * b) / 2 ^ t = (a + 2 ^ p * b) / 2 ^ p / 2 ^ (t - p) := by
          rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' ht]
      _ = b / 2 ^ (t - p) := by rw [h1]
  unfold dig
  rw [h2]

lemma lowsum_succ {κ : Type*} (s : Finset κ) (n : κ → ℕ) {p w : ℕ}
    (hp : ∑ i ∈ s, n i % 2 ^ p < 2 ^ p) (hw : ∑ i ∈ s, n i / 2 ^ p % 2 ^ w < 2 ^ w) :
    ∑ i ∈ s, n i % 2 ^ (p + w) < 2 ^ (p + w) := by
  have e : ∀ i, n i % 2 ^ (p + w) = n i % 2 ^ p + 2 ^ p * (n i / 2 ^ p % 2 ^ w) := by
    intro i; rw [pow_add, Nat.mod_mul]
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, pow_add]
  have h1 : ∑ i ∈ s, n i / 2 ^ p % 2 ^ w + 1 ≤ 2 ^ w := hw
  have h2 : 2 ^ p * (∑ i ∈ s, n i / 2 ^ p % 2 ^ w + 1) ≤ 2 ^ p * 2 ^ w :=
    Nat.mul_le_mul_left _ h1
  rw [mul_add, mul_one] at h2
  omega

lemma lowsum_reset {κ : Type*} (s : Finset κ) (n : κ → ℕ) {p w : ℕ}
    (hz : ∀ i ∈ s, n i / 2 ^ p % 2 ^ w = 0) :
    ∑ i ∈ s, n i % 2 ^ (p + w) = ∑ i ∈ s, n i % 2 ^ p := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [pow_add, Nat.mod_mul, hz i hi, mul_zero, add_zero]

lemma lowsum_lt {κ : Type*} (s : Finset κ) (n : κ → ℕ) (p : ℕ) (hs : s.Nonempty) :
    ∑ i ∈ s, n i % 2 ^ p < s.card * 2 ^ p := by
  have := Finset.sum_lt_sum_of_nonempty hs (f := fun i => n i % 2 ^ p) (g := fun _ => 2 ^ p)
    fun i _ => Nat.mod_lt _ (by positivity)
  simpa using this

lemma mod_eq_of_dig {a b L : ℕ} (h : ∀ u < L, dig a u = dig b u) : a % 2 ^ L = b % 2 ^ L := by
  induction L with
  | zero => simp [Nat.mod_one]
  | succ L ih =>
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih fun u hu => h u (by omega)]
    have := h L (by omega)
    unfold dig at this
    rw [this]

/-! ## Tiles -/

section Tiles

variable (B σ : ℕ)

/-- Lower end of tile `k`: `0` for `k = 0` and `σ + (k-1) B` for `k ≥ 1`. -/
def tlo (k : ℕ) : ℕ := if k = 0 then 0 else σ + (k - 1) * B

/-- Width of tile `k`. -/
def twid (k : ℕ) : ℕ := tlo B σ (k + 1) - tlo B σ k

/-- The tile of position `t`. -/
def tileOf (t : ℕ) : ℕ := (t + B - σ) / B

variable {B σ}

lemma tlo_mono (hσ : σ ≤ B) {k l : ℕ} (h : k ≤ l) : tlo B σ k ≤ tlo B σ l := by
  unfold tlo
  split_ifs with h1 h2 <;> try omega
  have := Nat.mul_le_mul_right B (show k - 1 ≤ l - 1 by omega); omega

lemma tlo_succ_eq (hσ : σ ≤ B) (k : ℕ) : tlo B σ (k + 1) = tlo B σ k + twid B σ k := by
  unfold twid
  have := tlo_mono (B := B) (σ := σ) hσ (show k ≤ k + 1 by omega)
  omega

lemma twid_pos_eq (k : ℕ) (hk : 1 ≤ k) : twid B σ k = B := by
  unfold twid tlo
  rw [if_neg (by omega), if_neg (by omega)]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [add_tsub_cancel_right]
  rw [Nat.add_mul, one_mul]; omega

lemma tlo_tileOf_le (hB : 0 < B) (hσ : σ < B) (t : ℕ) : tlo B σ (tileOf B σ t) ≤ t := by
  have aux : ∀ q : ℕ, q * B ≤ t + B - σ → q ≠ 0 → σ + (q - 1) * B ≤ t := by
    intro q h1 hq
    have h2 : (q - 1) * B = q * B - B := by rw [Nat.sub_mul, one_mul]
    have h3 : B ≤ q * B := Nat.le_mul_of_pos_left B (by omega)
    omega
  unfold tlo tileOf
  split_ifs with h
  · omega
  · exact aux _ (Nat.div_mul_le_self (t + B - σ) B) h

lemma lt_tlo_tileOf_succ (hB : 0 < B) (hσ : σ < B) (t : ℕ) :
    t < tlo B σ (tileOf B σ t + 1) := by
  unfold tlo tileOf
  rw [if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
  have := Nat.lt_div_mul_add (a := t + B - σ) hB
  omega

lemma tileOf_mono {t u : ℕ} (h : t ≤ u) : tileOf B σ t ≤ tileOf B σ u :=
  Nat.div_le_div_right (by omega)

lemma le_tileOf_of_tlo_le (hB : 0 < B) (hσ : σ < B) {k t : ℕ} (h : tlo B σ k ≤ t) :
    k ≤ tileOf B σ t := by
  by_contra h'
  push Not at h'
  have h1 := lt_tlo_tileOf_succ hB hσ t
  have h2 := tlo_mono (B := B) (σ := σ) hσ.le (show tileOf B σ t + 1 ≤ k by omega)
  omega

variable {κ : Type*} (s : Finset κ)

/-- Hypotheses on the summands `n` for the marked tiles `M`: no carry out of the local sum on a
marked tile, and reset (zero) digits on the tile below a marked tile whose predecessor is not
marked. -/
structure TileHyp (M : Finset ℕ) (n : κ → ℕ) : Prop where
  loc : ∀ k ∈ M, ∑ i ∈ s, n i / 2 ^ tlo B σ k % 2 ^ twid B σ k < 2 ^ twid B σ k
  pred : ∀ k ∈ M, 1 ≤ k → k - 1 ∉ M → ∀ i ∈ s, n i / 2 ^ tlo B σ (k - 1) % 2 ^ twid B σ (k - 1) = 0

/-- Every marked tile has a carry-free lower cut (by induction along marked runs). -/
lemma cut_marked (hσ : σ ≤ B) (hcard : s.card ≤ 2 ^ B) {M : Finset ℕ} {n : κ → ℕ}
    (hM : TileHyp (B := B) (σ := σ) s M n) :
    ∀ k ∈ M, ∑ i ∈ s, n i % 2 ^ tlo B σ k < 2 ^ tlo B σ k := by
  intro k
  induction k with
  | zero => intro _; simp [tlo, Nat.mod_one]
  | succ k ih =>
    intro hk
    rw [tlo_succ_eq hσ k]
    by_cases hkM : k ∈ M
    · exact lowsum_succ s n (ih hkM) (hM.loc k hkM)
    · have hz := hM.pred (k + 1) hk (by omega) (by simpa using hkM)
      simp only [Nat.add_sub_cancel] at hz
      rw [lowsum_reset s n hz]
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp [tlo, Nat.mod_one]
      · rcases s.eq_empty_or_nonempty with hs | hs
        · simp [hs]
        · refine (lowsum_lt s n _ hs).trans_le ?_
          rw [twid_pos_eq k h0, pow_add, mul_comm (2 ^ tlo B σ k)]
          exact Nat.mul_le_mul_right _ hcard

/-- **Digits on a marked tile** are the digits of the local sum. -/
lemma dig_marked (hB : 0 < B) (hσ : σ < B) (hcard : s.card ≤ 2 ^ B) {M : Finset ℕ} {n : κ → ℕ}
    (hM : TileHyp (B := B) (σ := σ) s M n) {t : ℕ} (ht : tileOf B σ t ∈ M) :
    dig (∑ i ∈ s, n i) t = dig (∑ i ∈ s, n i / 2 ^ tlo B σ (tileOf B σ t) %
      2 ^ twid B σ (tileOf B σ t)) (t - tlo B σ (tileOf B σ t)) := by
  set k := tileOf B σ t
  rw [dig_cut s n (cut_marked s hσ.le hcard hM k ht) (tlo_tileOf_le hB hσ t)]
  apply dig_sum_mod
  have h1 : t < tlo B σ k + twid B σ k := by
    rw [← tlo_succ_eq hσ.le]; exact lt_tlo_tileOf_succ hB hσ t
  have h2 : tlo B σ k ≤ t := tlo_tileOf_le hB hσ t
  omega

/-- **Digits off the marked tiles** depend only on the digits of the summands off the marked
tiles. -/
lemma dig_unmarked (hB : 0 < B) (hσ : σ < B) (hcard : s.card ≤ 2 ^ B) {M : Finset ℕ}
    {n n' : κ → ℕ} (hM : TileHyp (B := B) (σ := σ) s M n)
    (hM' : TileHyp (B := B) (σ := σ) s M n')
    (hagree : ∀ i ∈ s, ∀ u, tileOf B σ u ∉ M → dig (n i) u = dig (n' i) u)
    {t : ℕ} (ht : tileOf B σ t ∉ M) :
    dig (∑ i ∈ s, n i) t = dig (∑ i ∈ s, n' i) t := by
  classical
  set K := (Finset.range (tileOf B σ t)).filter (· ∈ M)
  -- the cut position
  obtain ⟨p, hpn, hpn', hpt, hpK⟩ : ∃ p, ∑ i ∈ s, n i % 2 ^ p < 2 ^ p ∧
      ∑ i ∈ s, n' i % 2 ^ p < 2 ^ p ∧ p ≤ t ∧
      ∀ u, p ≤ u → u ≤ t → tileOf B σ u ∉ M := by
    rcases K.eq_empty_or_nonempty with hK | hK
    · refine ⟨0, by simp [Nat.mod_one], by simp [Nat.mod_one], Nat.zero_le _, fun u _ hu hum => ?_⟩
      have h1 := tileOf_mono (B := B) (σ := σ) hu
      rcases h1.lt_or_eq with h1 | h1
      · have : tileOf B σ u ∈ K := Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, hum⟩
        rw [hK] at this; simp at this
      · exact ht (h1 ▸ hum)
    · set k₀ := K.max' hK
      have hk₀ : k₀ ∈ K := K.max'_mem hK
      have hk₀M : k₀ ∈ M := (Finset.mem_filter.1 hk₀).2
      have hk₀t : k₀ < tileOf B σ t := Finset.mem_range.1 (Finset.mem_filter.1 hk₀).1
      refine ⟨tlo B σ (k₀ + 1), ?_, ?_, ?_, ?_⟩
      · rw [tlo_succ_eq hσ.le]
        exact lowsum_succ s n (cut_marked s hσ.le hcard hM k₀ hk₀M) (hM.loc k₀ hk₀M)
      · rw [tlo_succ_eq hσ.le]
        exact lowsum_succ s n' (cut_marked s hσ.le hcard hM' k₀ hk₀M) (hM'.loc k₀ hk₀M)
      · exact (tlo_mono hσ.le (show k₀ + 1 ≤ tileOf B σ t by omega)).trans
          (tlo_tileOf_le hB hσ t)
      · intro u hu1 hu2 hum
        have h1 := le_tileOf_of_tlo_le hB hσ hu1
        have h2 := tileOf_mono (B := B) (σ := σ) hu2
        rcases h2.lt_or_eq with h2 | h2
        · have : tileOf B σ u ∈ K := Finset.mem_filter.2 ⟨Finset.mem_range.2 h2, hum⟩
          have := K.le_max' _ this
          omega
        · exact ht (h2 ▸ hum)
  rw [dig_cut s n hpn hpt, dig_cut s n' hpn' hpt,
    dig_sum_mod s _ (show t - p < t - p + 1 by omega),
    dig_sum_mod s (fun i => n' i / 2 ^ p) (show t - p < t - p + 1 by omega)]
  congr 1
  refine Finset.sum_congr rfl fun i hi => mod_eq_of_dig fun u hu => ?_
  rw [dig_div, dig_div]
  exact hagree i hi _ (hpK _ (by omega) (by omega))

end Tiles

end DigitSums.H1.TypeI
