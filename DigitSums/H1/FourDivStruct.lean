import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.FibreQ5
import DigitSums.H1.FourDivZero

/-!
# FourDivStruct: the stripped denominators `b_j` and the divisibility (Q4)

Rigor: [Formal].

Paper 1 v2.5, proof of (Q2), "The four-divisor count". For denominators `a_1, …, a_4 ≥ 1` put
`m_j = lcm_{k ≠ j} a_k`, `c_j = (a_j, m_j)`, `b_j = a_j / c_j`, `L = lcm a`, `D = ∏ a`,
`g = D / L`. Then

* `a_j = b_j c_j` and `L = b_j m_j`, so `b_j ∣ L / a_k` for `k ≠ j`;
* `c_j ∣ g` (since `g = c_j · (∏_{k≠j} a_k) / m_j`);
* (Q4): if `Σ x_k / a_k ≡ u / L` and `Σ p_k x_k / a_k ≡ v / L (mod 1)`, then `b_j ∣ v - p_j u`;
* for fixed `g` and fixed nonzero `n_j`, the tuples `a ∈ [1, M]^4` with `g_a = g` and
  `b_j ∣ n_j` for all `j` number at most `∏_j τ(|n_j|) τ(g)`.

The paper says "all remaining factors divide g"; here `c_j ∣ g` is proved directly from the
product formula, without prime-by-prime valuations.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

open FibreQ5Aux FourDivZeroAux

/-- `m_j = lcm_{k ≠ j} a_k`. -/
def mOf (a : Fin 4 → ℕ) (j : Fin 4) : ℕ := (univ.erase j).lcm a
/-- `c_j = gcd(a_j, m_j)`. -/
def cOf (a : Fin 4 → ℕ) (j : Fin 4) : ℕ := Nat.gcd (a j) (mOf a j)
/-- `b_j = a_j / c_j`. -/
def bOf (a : Fin 4 → ℕ) (j : Fin 4) : ℕ := a j / cOf a j
/-- `g = ∏ a / lcm a`. -/
def gOf (a : Fin 4 → ℕ) : ℕ := (∏ j, a j) / Lc a

namespace FourDivStructAux

lemma b_mul_c (a : Fin 4 → ℕ) (j : Fin 4) : bOf a j * cOf a j = a j :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

lemma cOf_pos (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) (j : Fin 4) : 0 < cOf a j :=
  Nat.gcd_pos_of_pos_left _ (ha j)

lemma Lc_eq_lcm (a : Fin 4 → ℕ) (j : Fin 4) : Lc a = Nat.lcm (a j) (mOf a j) := by
  unfold Lc mOf
  conv_lhs => rw [← Finset.insert_erase (mem_univ j)]
  rw [Finset.lcm_insert, lcm_eq_nat_lcm]

lemma Lc_eq_b_mul_m (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) (j : Fin 4) :
    Lc a = bOf a j * mOf a j := by
  have h := Nat.gcd_mul_lcm (a j) (mOf a j)
  rw [← Lc_eq_lcm] at h
  have hc := cOf_pos a ha j
  have hb := b_mul_c a j
  unfold cOf at hc hb
  apply Nat.eq_of_mul_eq_mul_left hc
  calc Nat.gcd (a j) (mOf a j) * Lc a = a j * mOf a j := h
    _ = Nat.gcd (a j) (mOf a j) * (bOf a j * mOf a j) := by
        conv_lhs => rw [← hb]
        ring

lemma a_dvd_m (a : Fin 4 → ℕ) (j k : Fin 4) (hkj : k ≠ j) : a k ∣ mOf a j :=
  Finset.dvd_lcm (mem_erase.2 ⟨hkj, mem_univ k⟩)

lemma b_dvd_L_div (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) (j k : Fin 4) (hkj : k ≠ j) :
    bOf a j ∣ Lc a / a k := by
  obtain ⟨t, ht⟩ := a_dvd_m a j k hkj
  rw [Lc_eq_b_mul_m a ha j, ht]
  have hk : 0 < a k := ha k
  rw [show bOf a j * (a k * t) = (bOf a j * t) * a k by ring, Nat.mul_div_cancel _ hk]
  exact dvd_mul_right _ _

lemma b_dvd_L (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) (j : Fin 4) : bOf a j ∣ Lc a := by
  rw [Lc_eq_b_mul_m a ha j]; exact dvd_mul_right _ _

lemma c_dvd_g (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) (j : Fin 4) : cOf a j ∣ gOf a := by
  have hm : mOf a j ∣ ∏ k ∈ univ.erase j, a k := Finset.lcm_dvd_prod _ _
  obtain ⟨t, ht⟩ := hm
  have hD : ∏ k, a k = a j * ∏ k ∈ univ.erase j, a k := (Finset.mul_prod_erase _ _ (mem_univ j)).symm
  have hm0 : 0 < mOf a j := by
    unfold mOf
    apply Nat.pos_of_ne_zero
    simp only [ne_eq, Finset.lcm_eq_zero_iff, not_exists, not_and]
    intro k _; have := ha k; omega
  have hb0 : 0 < bOf a j := by
    apply Nat.pos_of_ne_zero
    intro h
    have h1 := b_mul_c a j
    rw [h, zero_mul] at h1
    have := ha j; omega
  unfold gOf
  rw [hD, ht, Lc_eq_b_mul_m a ha j, ← b_mul_c a j]
  rw [show bOf a j * cOf a j * (mOf a j * t) = (bOf a j * mOf a j) * (cOf a j * t) by ring,
    Nat.mul_div_cancel_left _ (Nat.mul_pos hb0 hm0)]
  exact dvd_mul_right _ _

lemma g_mul_L (a : Fin 4 → ℕ) : gOf a * Lc a = ∏ j, a j :=
  Nat.div_mul_cancel (Finset.lcm_dvd_prod _ _)

lemma Lc_le (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) : Lc a ≤ ∏ j, a j := by
  have hprod : 0 < ∏ j, a j := Finset.prod_pos fun j _ => ha j
  exact Nat.le_of_dvd hprod (Finset.lcm_dvd_prod _ _)

lemma gOf_pos (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) : 0 < gOf a := by
  have h := g_mul_L a
  have hprod : 0 < ∏ j, a j := Finset.prod_pos fun j _ => ha j
  rcases Nat.eq_zero_or_pos (gOf a) with h0 | h0
  · rw [h0, zero_mul] at h; omega
  · exact h0

end FourDivStructAux

open FourDivStructAux in
/-- **(Q4).** Rigor: [Formal]. If `Σ x_k / a_k = u / L + z` and `Σ p_k x_k / a_k = v / L + w`,
then `b_j ∣ v - p_j u` for every `j`. -/
theorem q4_dvd (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) (p : Fin 4 → ℤ) (x : Fin 4 → ℕ)
    (u v z w : ℤ)
    (h1 : ∑ j, ((1 : ℤ) : ℚ) * x j / a j = u / Lc a + z)
    (h2 : ∑ j, (p j : ℚ) * x j / a j = v / Lc a + w) (j : Fin 4) :
    (bOf a j : ℤ) ∣ v - p j * u := by
  have e1 := clear_denoms a ha (fun _ => 1) x u z h1
  have e2 := clear_denoms a ha p x v w h2
  have hrel : v - p j * u = ∑ k, (p k - p j) * (x k : ℤ) * ((Lc a / a k : ℕ) : ℤ)
      - (Lc a : ℤ) * (w - p j * z) := by
    have : ∑ k, (p k - p j) * (x k : ℤ) * ((Lc a / a k : ℕ) : ℤ)
        = ∑ k, p k * (x k : ℤ) * ((Lc a / a k : ℕ) : ℤ)
          - p j * ∑ k, (1 : ℤ) * (x k : ℤ) * ((Lc a / a k : ℕ) : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [this, e1, e2]; ring
  rw [hrel]
  refine dvd_sub (Finset.dvd_sum fun k _ => ?_) (Dvd.dvd.mul_right ?_ _)
  · by_cases hkj : k = j
    · subst hkj; simp
    · exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 (b_dvd_L_div a ha j k hkj)) _
  · exact Int.natCast_dvd_natCast.2 (b_dvd_L a ha j)

open Classical FourDivStructAux in
/-- **Counting the denominators.** Rigor: [Formal]. For `g ≥ 1` and nonzero integers `n_j`, the
tuples `a ∈ [1, M]^4` with `g_a = g` and `b_j(a) ∣ n_j` for every `j` number at most
`∏_j τ(|n_j|) τ(g)`. -/
theorem denom_count (M g : ℕ) (hg : 1 ≤ g) (n : Fin 4 → ℤ) (hn : ∀ j, n j ≠ 0) :
    ((Fintype.piFinset (fun _ : Fin 4 => Icc 1 M)).filter (fun a =>
        gOf a = g ∧ ∀ j, (bOf a j : ℤ) ∣ n j)).card
      ≤ ∏ j, ((n j).natAbs.divisors.card * g.divisors.card) := by
  set S := (Fintype.piFinset (fun _ : Fin 4 => Icc 1 M)).filter (fun a =>
        gOf a = g ∧ ∀ j, (bOf a j : ℤ) ∣ n j) with hS
  have := card_le_card_of_injOn (s := S)
    (t := Fintype.piFinset (fun j => (n j).natAbs.divisors ×ˢ g.divisors))
    (fun a j => (bOf a j, cOf a j)) ?_ ?_
  · rw [Fintype.card_piFinset] at this
    simpa [card_product] using this
  · intro a ha
    rw [mem_coe, hS, mem_filter, Fintype.mem_piFinset] at ha
    rw [mem_coe, Fintype.mem_piFinset]
    intro j
    have haj : ∀ j, 1 ≤ a j := fun j => (mem_Icc.1 (ha.1 j)).1
    rw [mem_product, Nat.mem_divisors, Nat.mem_divisors]
    refine ⟨⟨?_, Int.natAbs_ne_zero.2 (hn j)⟩, ⟨?_, by omega⟩⟩
    · exact Int.natCast_dvd.1 (ha.2.2 j)
    · rw [← ha.2.1]; exact c_dvd_g a haj j
  · intro a _ a' _ h
    funext j
    have h1 := congrFun h j
    simp only [Prod.mk.injEq] at h1
    rw [← b_mul_c a j, ← b_mul_c a' j, h1.1, h1.2]

end DigitSums.H1
