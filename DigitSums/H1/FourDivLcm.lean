import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.P2Subpower

/-!
# FourDivLcm: the reciprocal-lcm sum over boxes is subpower

Rigor: [Formal].

For a fixed number `n` of coordinates,
`Σ_{a ∈ [1,M]^n} 1 / lcm(a) ≪_{n,ε} M^ε`.

This is the counting input used in the four-divisor count of the (Q2) proof
(Paper 1 v2.5, proof of (Q2), the cases where one lifted coordinate
vanishes): after the coordinates that are pinned by a divisibility relation
are summed, the remaining mass is a reciprocal-lcm sum.

Proof: group the tuples by `L = lcm(a) ∈ [1, M^n]`; the number of tuples with
lcm `L` is at most `τ(L)^n`, and `Σ_{L ≤ X} τ(L)^n / L ≪ X^ε` by the divisor
bound `tau_bound` and the harmonic bound `harm_le`.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace FourDivLcmAux

/-- Grouping by the lcm: `Σ_{a ∈ [1,M]^n} 1/lcm a ≤ Σ_{L ≤ M^n} τ(L)^n / L`. -/
lemma sum_inv_lcm_le_tau (n M : ℕ) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin n => Icc 1 M), (1 : ℝ) / ((univ.lcm a : ℕ) : ℝ)
      ≤ ∑ L ∈ Icc 1 (M ^ n), ((L.divisors.card : ℕ) : ℝ) ^ n / (L : ℝ) := by
  set S := Fintype.piFinset (fun _ : Fin n => Icc 1 M) with hS
  have hmem : ∀ a ∈ S, univ.lcm a ∈ Icc 1 (M ^ n) := by
    intro a ha
    rw [hS, Fintype.mem_piFinset] at ha
    have hpos : ∀ j, 1 ≤ a j := fun j => (mem_Icc.1 (ha j)).1
    have hne : univ.lcm a ≠ 0 := by
      rw [Ne, Finset.lcm_eq_zero_iff]
      rintro ⟨j, -, hj⟩
      have := hpos j; omega
    have hprod : (univ.prod a) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _; have := hpos j; omega
    have h1 : univ.lcm a ≤ univ.prod a :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hprod) (Finset.lcm_dvd_prod _ _)
    have h2 : univ.prod a ≤ M ^ n := by
      have := Finset.prod_le_pow_card (s := (univ : Finset (Fin n))) (f := a) (n := M)
        (fun j _ => (mem_Icc.1 (ha j)).2)
      simpa [Finset.card_univ, Fintype.card_fin] using this
    exact mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hne, h1.trans h2⟩
  calc ∑ a ∈ S, (1 : ℝ) / ((univ.lcm a : ℕ) : ℝ)
      = ∑ a ∈ S, ∑ L ∈ Icc 1 (M ^ n),
          (if univ.lcm a = L then (1 : ℝ) / (L : ℝ) else 0) := by
        refine sum_congr rfl fun a ha => ?_
        simp only [Finset.sum_ite_eq, hmem a ha, ↓reduceIte]
    _ = ∑ L ∈ Icc 1 (M ^ n), ∑ a ∈ S,
          (if univ.lcm a = L then (1 : ℝ) / (L : ℝ) else 0) := Finset.sum_comm
    _ ≤ ∑ L ∈ Icc 1 (M ^ n), ((L.divisors.card : ℕ) : ℝ) ^ n / (L : ℝ) := by
        refine sum_le_sum fun L hL => ?_
        have hL0 : L ≠ 0 := by have := (mem_Icc.1 hL).1; omega
        rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
        have hcard : (S.filter (fun a => univ.lcm a = L)).card ≤ L.divisors.card ^ n := by
          have hsub : S.filter (fun a => univ.lcm a = L)
              ⊆ Fintype.piFinset (fun _ : Fin n => L.divisors) := by
            intro a ha
            rw [mem_filter] at ha
            rw [Fintype.mem_piFinset]
            intro j
            rw [Nat.mem_divisors]
            refine ⟨?_, hL0⟩
            rw [← ha.2]
            exact Finset.dvd_lcm (mem_univ j)
          have := card_le_card hsub
          simpa [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin] using this
        have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL0
        rw [div_eq_mul_one_div ((((L.divisors.card : ℕ) : ℝ)) ^ n)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hcard

/-- `Σ_{L ≤ X} τ(L)^n / L ≪_{n,ε} X^ε`. -/
lemma tau_pow_sum (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
      ∑ L ∈ Icc 1 X, ((L.divisors.card : ℕ) : ℝ) ^ n / (L : ℝ) ≤ C * (X : ℝ) ^ ε := by
  set η : ℝ := ε / (2 * ((n : ℝ) + 1)) with hη
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hηpos : 0 < η := by positivity
  have hηn : η * (n : ℝ) ≤ ε / 2 := by
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hε.le]
  obtain ⟨C1, hC1, hτ⟩ := P2SubpowerAux.tau_bound η hηpos
  refine ⟨C1 ^ n * (1 + 2 / ε), by positivity, fun X => ?_⟩
  rcases Nat.eq_zero_or_pos X with hX0 | hXpos
  · subst hX0
    simp only [Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty]
    positivity
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hXpos
  have hX0' : (0 : ℝ) < X := by linarith
  have hterm : ∀ L ∈ Icc 1 X, ((L.divisors.card : ℕ) : ℝ) ^ n / (L : ℝ)
      ≤ (C1 ^ n * (X : ℝ) ^ (ε / 2)) * ((1 : ℝ) / (L : ℝ)) := by
    intro L hL
    have hL1 : 1 ≤ L := (mem_Icc.1 hL).1
    have hLX : L ≤ X := (mem_Icc.1 hL).2
    have hLr : (0 : ℝ) ≤ L := by positivity
    have hτL := hτ L hL1
    have h1 : ((L.divisors.card : ℕ) : ℝ) ^ n ≤ (C1 * (L : ℝ) ^ η) ^ n :=
      pow_le_pow_left₀ (by positivity) hτL n
    have h2 : (C1 * (L : ℝ) ^ η) ^ n = C1 ^ n * (L : ℝ) ^ (η * n) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hLr]
    have h3 : (L : ℝ) ^ (η * n) ≤ (X : ℝ) ^ (η * n) :=
      Real.rpow_le_rpow hLr (by exact_mod_cast hLX) (by positivity)
    have h4 : (X : ℝ) ^ (η * n) ≤ (X : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hX1 hηn
    have hfin : ((L.divisors.card : ℕ) : ℝ) ^ n ≤ C1 ^ n * (X : ℝ) ^ (ε / 2) := by
      calc _ ≤ _ := h1
        _ = _ := h2
        _ ≤ C1 ^ n * (X : ℝ) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right hfin (by positivity)
  have hlog : Real.log X ≤ (X : ℝ) ^ (ε / 2) / (ε / 2) :=
    Real.log_le_rpow_div hX0'.le (by positivity)
  have hsq : (X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (ε / 2) = (X : ℝ) ^ ε := by
    rw [← Real.rpow_add hX0']; ring_nf
  have hhalf : (X : ℝ) ^ (ε / 2) ≤ (X : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  calc ∑ L ∈ Icc 1 X, ((L.divisors.card : ℕ) : ℝ) ^ n / (L : ℝ)
      ≤ ∑ L ∈ Icc 1 X, (C1 ^ n * (X : ℝ) ^ (ε / 2)) * ((1 : ℝ) / (L : ℝ)) :=
        sum_le_sum hterm
    _ = (C1 ^ n * (X : ℝ) ^ (ε / 2)) * ∑ L ∈ Icc 1 X, (1 : ℝ) / (L : ℝ) := by
        rw [mul_sum]
    _ ≤ (C1 ^ n * (X : ℝ) ^ (ε / 2)) * (1 + (X : ℝ) ^ (ε / 2) / (ε / 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (P2SubpowerAux.harm_le X).trans (by linarith)
    _ = C1 ^ n * ((X : ℝ) ^ (ε / 2) + (2 / ε) * ((X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (ε / 2))) := by
        field_simp
    _ ≤ C1 ^ n * ((X : ℝ) ^ ε + (2 / ε) * (X : ℝ) ^ ε) := by
        rw [hsq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = C1 ^ n * (1 + 2 / ε) * (X : ℝ) ^ ε := by ring

end FourDivLcmAux

open FourDivLcmAux in
/-- **Reciprocal-lcm sum is subpower.** Rigor: [Formal].
For fixed `n` and `ε > 0` there is `C` with
`Σ_{a ∈ [1,M]^n} 1 / lcm(a) ≤ C · M^ε` for every `M ≥ 1`. -/
theorem lcm_sum_subpower (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      ∑ a ∈ Fintype.piFinset (fun _ : Fin n => Icc 1 M), (1 : ℝ) / ((univ.lcm a : ℕ) : ℝ)
        ≤ C * (M : ℝ) ^ ε := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨C, hC, hsum⟩ := tau_pow_sum n (ε / ((n : ℝ) + 1)) (by positivity)
  refine ⟨C, hC, fun M hM => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine (sum_inv_lcm_le_tau n M).trans ((hsum (M ^ n)).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have hcast : ((M ^ n : ℕ) : ℝ) = (M : ℝ) ^ ((n : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; push_cast; ring
  rw [hcast, ← Real.rpow_mul (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hM1
  rw [mul_div_assoc', div_le_iff₀ hn1]
  nlinarith [hε.le]


namespace FourDivLcmAux

/-- Multiplicity of the stripping map `a ↦ a / gcd(a, |c|)` on `[1, M]`. -/
def stripMult (M : ℕ) (c : ℤ) : ℕ := if c = 0 then M else c.natAbs.divisors.card

lemma strip_fibre_card (M : ℕ) (c : ℤ) (e : ℕ) :
    ((Icc 1 M).filter (fun a => a / Nat.gcd a c.natAbs = e)).card ≤ stripMult M c := by
  unfold stripMult
  split_ifs with hc
  · exact (card_filter_le _ _).trans (by simp)
  · have hc' : c.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hc
    refine card_le_card_of_injOn (fun a => Nat.gcd a c.natAbs) ?_ ?_
    · intro a _
      simp only [mem_coe, Nat.mem_divisors]
      exact ⟨Nat.gcd_dvd_right _ _, hc'⟩
    · intro a ha a' ha' h
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ha ha'
      simp only at h
      have h1 : a = a / Nat.gcd a c.natAbs * Nat.gcd a c.natAbs :=
        (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
      have h2 : a' = a' / Nat.gcd a' c.natAbs * Nat.gcd a' c.natAbs :=
        (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
      rw [h1, h2, ha.2, ha'.2, h]

/-- Stripping each coordinate by a fixed integer: the reciprocal-lcm sum of the stripped
tuples is at most `∏ stripMult` times the plain reciprocal-lcm sum. -/
lemma lcm_strip_sum_le (n M : ℕ) (c : Fin n → ℤ) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin n => Icc 1 M),
        (1 : ℝ) / ((univ.lcm (fun k => a k / Nat.gcd (a k) (c k).natAbs) : ℕ) : ℝ)
      ≤ ((∏ k, stripMult M (c k) : ℕ) : ℝ) *
        ∑ e ∈ Fintype.piFinset (fun _ : Fin n => Icc 1 M), (1 : ℝ) / ((univ.lcm e : ℕ) : ℝ) := by
  set S := Fintype.piFinset (fun _ : Fin n => Icc 1 M) with hS
  set E : (Fin n → ℕ) → (Fin n → ℕ) := fun a k => a k / Nat.gcd (a k) (c k).natAbs with hE
  have hmaps : ∀ a ∈ S, E a ∈ S := by
    intro a ha
    rw [hS, Fintype.mem_piFinset] at ha ⊢
    intro k
    have hk := mem_Icc.1 (ha k)
    have hg : 0 < Nat.gcd (a k) (c k).natAbs := Nat.gcd_pos_of_pos_left _ (by omega)
    have hgle : Nat.gcd (a k) (c k).natAbs ≤ a k := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    refine mem_Icc.2 ⟨?_, (Nat.div_le_self _ _).trans hk.2⟩
    exact (Nat.one_le_div_iff hg).2 hgle
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, mul_sum]
  refine sum_le_sum fun e he => ?_
  have hconst : ∀ a ∈ S.filter (fun a => E a = e),
      (1 : ℝ) / ((univ.lcm (fun k => a k / Nat.gcd (a k) (c k).natAbs) : ℕ) : ℝ)
        = (1 : ℝ) / ((univ.lcm e : ℕ) : ℝ) := by
    intro a ha
    rw [mem_filter] at ha
    have : (fun k => a k / Nat.gcd (a k) (c k).natAbs) = e := ha.2
    rw [this]
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hsub : S.filter (fun a => E a = e) ⊆ Fintype.piFinset
      (fun k => (Icc 1 M).filter (fun a => a / Nat.gcd a (c k).natAbs = e k)) := by
    intro a ha
    rw [mem_filter, hS, Fintype.mem_piFinset] at ha
    rw [Fintype.mem_piFinset]
    intro k
    rw [mem_filter]
    exact ⟨ha.1 k, congrFun ha.2 k⟩
  have h1 := card_le_card hsub
  rw [Fintype.card_piFinset] at h1
  have h2 : ∏ k, ((Icc 1 M).filter (fun a => a / Nat.gcd a (c k).natAbs = e k)).card
      ≤ ∏ k, stripMult M (c k) :=
    Finset.prod_le_prod fun k _ => strip_fibre_card M (c k) (e k)
  exact_mod_cast h1.trans h2

end FourDivLcmAux

open FourDivLcmAux in
/-- **Stripped reciprocal-lcm sum.** Rigor: [Formal].
`Σ_{a ∈ [1,M]^n} 1 / lcm_k (a_k / (a_k, c_k)) ≤ (∏_k N_k) · C · M^ε`, where
`N_k = M` if `c_k = 0` and `N_k = τ(|c_k|)` otherwise. -/
theorem lcm_strip_subpower (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ c : Fin n → ℤ,
      ∑ a ∈ Fintype.piFinset (fun _ : Fin n => Icc 1 M),
          (1 : ℝ) / ((univ.lcm (fun k => a k / Nat.gcd (a k) (c k).natAbs) : ℕ) : ℝ)
        ≤ ((∏ k, stripMult M (c k) : ℕ) : ℝ) * (C * (M : ℝ) ^ ε) := by
  obtain ⟨C, hC, h⟩ := lcm_sum_subpower n ε hε
  exact ⟨C, hC, fun M hM c => (lcm_strip_sum_le n M c).trans
    (mul_le_mul_of_nonneg_left (h M hM) (by positivity))⟩

end DigitSums.H1
