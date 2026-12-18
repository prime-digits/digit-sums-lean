import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.FibreQ5
import DigitSums.H1.P2Subpower
import DigitSums.H1.FourDivLcm
import DigitSums.H1.FourDivZero
import DigitSums.H1.FourDivStruct
import DigitSums.H1.FourDivNoZero

/-!
# FourDivisor: the four-divisor count of the proof of (Q2)

Rigor: [Formal].

Paper 1 v2.5, proof of (Q2), "The four-divisor count". For denominators `a ∈ [1, M]^4`,
`D = ∏ a_j`, `L = lcm a`, slopes `p`, and residue tuples `x ∈ ∏ [0, a_j)`, `fourSet` collects
the tuples with
`Σ x_j/a_j ≡ u/L`, `u ≠ 0`, `|u| ≤ L δ₁`, and `Σ p_j x_j/a_j ≡ v/L`, `|v| ≤ L δ₂` (mod 1).
For `δ₁ < 1/2` this contains the paper's set `0 < ‖Σ x/a‖ ≤ δ₁, ‖Σ p x/a‖ ≤ δ₂`
(take `u, v` the centered lifts). `sigma4 = Σ_a #fourSet / D`.

* If `v = p_j u` for some `j`, then `Σ (p_k - p_j) x_k/a_k ∈ ℤ`: this is the zero case
  (`zero_case_card`), with mass `≤ 2 δ₁ / lcm(a_k / (a_k, |p_k - p_j|))`, summed by
  `lcm_strip_subpower`.
* Otherwise the no-zero case (`nz_total`).

`four_divisor_split` gives the general bound. `four_divisor_count` specializes to the paper's
slopes `p = (i, i + h, 0, h)`, `h ≠ 0`:
`sigma4 ≤ C (M R)^ε (M⁴ δ₁ δ₂ + M' δ₁)`, `R = 1 + |i| + |h|`, with `M' = M` when the slopes are
distinct and `M' = M²` when `i ∈ {0, h, -h}`. With `δ₁ = 4X/W`, `δ₂ = X⁴/Q`, `M ≍ A` these are
the paper's three cases: `X⁵A⁴/(WQ)`, `XA/W`, and, for repeated slopes, `A² X/W ≤ X` (the paper
uses `A² ≪ W` at this point). The paper argues the one-zero cases through (Q5), `B₂` and
spacing; here one zero-case lemma covers distinct and repeated slopes alike.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

open FibreQ5Aux FourDivZeroAux FourDivStructAux FourDivLcmAux FourDivNoZeroAux

/-- The residue tuples counted by the four-divisor count. -/
def fourSet (a : Fin 4 → ℕ) (p : Fin 4 → ℤ) (δ₁ δ₂ : ℝ) : Finset (Fin 4 → ℕ) := by
  classical
  exact (Fintype.piFinset (fun j => Finset.range (a j))).filter (fun x =>
    ∃ u v z w : ℤ, u ≠ 0 ∧ |(u : ℝ)| ≤ (Lc a : ℝ) * δ₁ ∧ |(v : ℝ)| ≤ (Lc a : ℝ) * δ₂ ∧
      ∑ j, ((1 : ℤ) : ℚ) * x j / a j = u / Lc a + z ∧
      ∑ j, (p j : ℚ) * x j / a j = v / Lc a + w)

/-- The four-divisor sum `Σ_{a ∈ [1,M]^4} #fourSet(a) / ∏ a`. -/
def sigma4 (M : ℕ) (p : Fin 4 → ℤ) (δ₁ δ₂ : ℝ) : ℝ :=
  ∑ a ∈ Fintype.piFinset (fun _ : Fin 4 => Icc 1 M),
    ((fourSet a p δ₁ δ₂).card : ℝ) / ((∏ j, a j : ℕ) : ℝ)

namespace FourDivisorAux

/-- The zero-case set for the index `j`. -/
def zeroSet (a : Fin 4 → ℕ) (p : Fin 4 → ℤ) (δ₁ : ℝ) (j : Fin 4) : Finset (Fin 4 → ℕ) := by
  classical
  exact (Fintype.piFinset (fun j => Finset.range (a j))).filter (fun x : Fin 4 → ℕ =>
    (∃ u z : ℤ, u ≠ 0 ∧ |(u : ℝ)| ≤ (Lc a : ℝ) * δ₁ ∧
      ∑ j, ((1 : ℤ) : ℚ) * x j / a j = u / Lc a + z) ∧
    (∃ w : ℤ, ∑ k, ((p k - p j : ℤ) : ℚ) * x k / a k = 0 + w))

/-- The lcm attached to the zero case for `j`. -/
def zeroLcm (a : Fin 4 → ℕ) (p : Fin 4 → ℤ) (j : Fin 4) : ℕ :=
  univ.lcm (fun k => a k / Nat.gcd (a k) (p k - p j).natAbs)

lemma fourSet_subset (a : Fin 4 → ℕ) (p : Fin 4 → ℤ) (δ₁ δ₂ : ℝ) :
    fourSet a p δ₁ δ₂ ⊆ nzSet a p δ₁ δ₂ ∪ univ.biUnion (zeroSet a p δ₁) := by
  classical
  intro x hx
  simp only [fourSet, mem_filter] at hx
  obtain ⟨hxA, u, v, z, w, hu0, hu, hv, h1, h2⟩ := hx
  by_cases hall : ∀ j, v ≠ p j * u
  · refine mem_union_left _ ?_
    simp only [nzSet, mem_filter]
    exact ⟨hxA, u, v, z, w, hu0, hu, hv, hall, h1, h2⟩
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    refine mem_union_right _ (mem_biUnion.2 ⟨j, mem_univ _, ?_⟩)
    simp only [zeroSet, mem_filter]
    refine ⟨hxA, ⟨u, z, hu0, hu, h1⟩, w - p j * z, ?_⟩
    have key : ∑ k, ((p k - p j : ℤ) : ℚ) * x k / a k
        = (∑ k, (p k : ℚ) * x k / a k) - (p j : ℚ) * ∑ k, ((1 : ℤ) : ℚ) * x k / a k := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [key, h1, h2, hj]
    push_cast; ring

lemma zeroLcm_pos (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) (p : Fin 4 → ℤ) (j : Fin 4) :
    0 < zeroLcm a p j := by
  apply Nat.pos_of_ne_zero
  rw [zeroLcm, Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨k, -, hk⟩
  have h1 : 0 < a k := ha k
  have hg : 0 < Nat.gcd (a k) (p k - p j).natAbs := Nat.gcd_pos_of_pos_left _ h1
  have := Nat.div_pos (Nat.gcd_le_left _ h1) hg
  omega

lemma zero_mass (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) (p : Fin 4 → ℤ) (δ₁ : ℝ) (hδ : 0 ≤ δ₁)
    (j : Fin 4) :
    ((zeroSet a p δ₁ j).card : ℝ) / ((∏ k, a k : ℕ) : ℝ) ≤ 2 * δ₁ / (zeroLcm a p j : ℝ) := by
  have hD : (0 : ℝ) < ((∏ k, a k : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun k _ => ha k
  have hL : (0 : ℝ) < (zeroLcm a p j : ℝ) := by exact_mod_cast zeroLcm_pos a ha p j
  have h := zero_case_card a ha (fun k => p k - p j) δ₁ hδ
  rw [div_le_div_iff₀ hD hL]
  exact h

lemma four_mass (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) (p : Fin 4 → ℤ) (δ₁ δ₂ : ℝ)
    (hδ : 0 ≤ δ₁) :
    ((fourSet a p δ₁ δ₂).card : ℝ) / ((∏ k, a k : ℕ) : ℝ)
      ≤ ((nzSet a p δ₁ δ₂).card : ℝ) / ((∏ k, a k : ℕ) : ℝ)
        + ∑ j, 2 * δ₁ / (zeroLcm a p j : ℝ) := by
  classical
  have hD : (0 : ℝ) < ((∏ k, a k : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun k _ => ha k
  have hc : (fourSet a p δ₁ δ₂).card ≤ (nzSet a p δ₁ δ₂).card + ∑ j, (zeroSet a p δ₁ j).card :=
    (card_le_card (fourSet_subset a p δ₁ δ₂)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  calc ((fourSet a p δ₁ δ₂).card : ℝ) / ((∏ k, a k : ℕ) : ℝ)
      ≤ (((nzSet a p δ₁ δ₂).card + ∑ j, (zeroSet a p δ₁ j).card : ℕ) : ℝ)
          / ((∏ k, a k : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hc) hD.le
    _ = ((nzSet a p δ₁ δ₂).card : ℝ) / ((∏ k, a k : ℕ) : ℝ)
          + ∑ j, ((zeroSet a p δ₁ j).card : ℝ) / ((∏ k, a k : ℕ) : ℝ) := by
        push_cast; rw [add_div, sum_div]
    _ ≤ _ := add_le_add_right (sum_le_sum fun j _ => zero_mass a ha p δ₁ hδ j) _

end FourDivisorAux

open FourDivisorAux in
/-- **The four-divisor count, general form.** Rigor: [Formal].
For `ε > 0` there is `C > 0` such that, for `M ≥ 1`, slopes `p` with one zero, `0 ≤ δ₁, δ₂ ≤ 1`,
and `T ≥ 0` bounding the divisor products of the no-zero case,
`sigma4 ≤ M⁴ δ₁ δ₂ T (2 (1 + log M⁴))² + Σ_j 2 δ₁ (∏_k stripMult M (p_k - p_j)) C M^ε`. -/
theorem four_divisor_split (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ p : Fin 4 → ℤ, (∃ j, p j = 0) →
      ∀ δ₁ δ₂ : ℝ, 0 ≤ δ₁ → 0 ≤ δ₂ → δ₁ ≤ 1 → δ₂ ≤ 1 → ∀ T : ℝ, 0 ≤ T →
      (∀ u v : ℤ, |u| ≤ ((M ^ 4 : ℕ) : ℤ) → |v| ≤ ((M ^ 4 : ℕ) : ℤ) →
        (∀ j, v ≠ p j * u) → ∀ g : ℕ, 1 ≤ g → g ≤ M ^ 4 →
        ((∏ j, ((v - p j * u).natAbs.divisors.card * g.divisors.card) : ℕ) : ℝ) ≤ T) →
      sigma4 M p δ₁ δ₂ ≤ (M : ℝ) ^ 4 * δ₁ * δ₂ * T * (2 * (1 + Real.log ((M ^ 4 : ℕ) : ℝ))) ^ 2
        + ∑ j, 2 * δ₁ * (((∏ k, stripMult M (p k - p j) : ℕ) : ℝ) * (C * (M : ℝ) ^ ε)) := by
  obtain ⟨C, hC, hlcm⟩ := lcm_strip_subpower 4 ε hε
  refine ⟨C, hC, fun M hM p hp0 δ₁ δ₂ hδ₁ hδ₂ h₁ h₂ T hT0 hT => ?_⟩
  set A := Fintype.piFinset (fun _ : Fin 4 => Icc 1 M)
  have haA : ∀ a ∈ A, ∀ j, 1 ≤ a j := fun a ha j => (mem_Icc.1 (Fintype.mem_piFinset.1 ha j)).1
  calc sigma4 M p δ₁ δ₂
      ≤ ∑ a ∈ A, (((nzSet a p δ₁ δ₂).card : ℝ) / ((∏ k, a k : ℕ) : ℝ)
          + ∑ j, 2 * δ₁ / (zeroLcm a p j : ℝ)) :=
        sum_le_sum fun a ha => four_mass a (haA a ha) p δ₁ δ₂ hδ₁
    _ = ∑ a ∈ A, ((nzSet a p δ₁ δ₂).card : ℝ) / ((∏ k, a k : ℕ) : ℝ)
          + ∑ j, 2 * δ₁ * ∑ a ∈ A, (1 : ℝ) / (zeroLcm a p j : ℝ) := by
        rw [sum_add_distrib, sum_comm]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        ring
    _ ≤ _ := by
        gcongr with j
        · exact nz_total M p hp0 δ₁ δ₂ hδ₁ hδ₂ h₁ h₂ T hT0 hT
        · exact hlcm M hM (fun k => p k - p j)

namespace FourDivisorAux

/-- A product of `stripMult` factors: each zero coefficient costs `M`, each other costs `≤ E`. -/
lemma prod_strip_le (M : ℕ) (hM : 1 ≤ M) (c : Fin 4 → ℤ) (E : ℝ) (hE1 : 1 ≤ E)
    (hE : ∀ k, c k ≠ 0 → ((c k).natAbs.divisors.card : ℝ) ≤ E) :
    ((∏ k, stripMult M (c k) : ℕ) : ℝ) ≤ E ^ 4 * (M : ℝ) ^ (univ.filter fun k => c k = 0).card := by
  classical
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  calc ((∏ k, stripMult M (c k) : ℕ) : ℝ) = ∏ k, ((stripMult M (c k) : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∏ k, (if c k = 0 then (M : ℝ) else E) := by
        refine prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
        unfold stripMult
        split_ifs with h
        · exact le_rfl
        · exact hE k h
    _ = (M : ℝ) ^ (univ.filter fun k => c k = 0).card
          * E ^ (univ.filter fun k => ¬ c k = 0).card := by
        rw [prod_ite, prod_const, prod_const]
    _ ≤ (M : ℝ) ^ (univ.filter fun k => c k = 0).card * E ^ 4 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine pow_le_pow_right₀ hE1 ?_
        exact (card_filter_le _ _).trans (by simp)
    _ = _ := by ring

/-- The paper's slopes `(i, i + h, 0, h)`. -/
def slopes (i h : ℤ) : Fin 4 → ℤ := ![i, i + h, 0, h]

/-- No value occurs three times among the slopes. -/
lemma slopes_zero_card_le_two (i h : ℤ) (hh : h ≠ 0) (j : Fin 4) :
    (univ.filter fun k => slopes i h k - slopes i h j = 0).card ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := Finset.two_lt_card.1 hc
  simp only [mem_filter, mem_univ, true_and] at ha hb hc'
  have e1 : slopes i h a = slopes i h b := by linarith
  have e2 : slopes i h a = slopes i h c := by linarith
  clear ha hb hc' hc
  revert e1 e2 hab hac hbc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [slopes] <;> omega

/-- When `i ∉ {0, h, -h}` the slopes are distinct. -/
lemma slopes_zero_card_le_one (i h : ℤ) (hh : h ≠ 0) (hi : ¬ (i = 0 ∨ i = h ∨ i = -h))
    (j : Fin 4) : (univ.filter fun k => slopes i h k - slopes i h j = 0).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  have e : slopes i h a = slopes i h b := by linarith
  clear ha hb
  push Not at hi
  obtain ⟨h1, h2, h3⟩ := hi
  revert e
  fin_cases a <;> fin_cases b <;> simp [slopes] <;> omega

lemma slopes_abs_le (i h : ℤ) (j : Fin 4) : |(slopes i h j : ℝ)| ≤ |(i : ℝ)| + |(h : ℝ)| := by
  fin_cases j <;> simp [slopes]
  · exact abs_add_le _ _
  · positivity

end FourDivisorAux

open FourDivisorAux in
/-- **The four-divisor count.** Rigor: [Formal].
For every `ε > 0` there is `C > 0` such that for `M ≥ 1`, integers `i, h` with `h ≠ 0`, and
`0 ≤ δ₁, δ₂ ≤ 1`, the slopes `p = (i, i + h, 0, h)` give
`sigma4 ≤ C (M (1 + |i| + |h|))^ε (M⁴ δ₁ δ₂ + M' δ₁)`,
with `M' = M²` if `i ∈ {0, h, -h}` (a repeated slope) and `M' = M` otherwise.
Paper 1 v2.5, proof of (Q2), "The four-divisor count", has the same bound with `A ≍ M`. -/
theorem four_divisor_count (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ i h : ℤ, h ≠ 0 →
      ∀ δ₁ δ₂ : ℝ, 0 ≤ δ₁ → 0 ≤ δ₂ → δ₁ ≤ 1 → δ₂ ≤ 1 →
      sigma4 M ![i, i + h, 0, h] δ₁ δ₂
        ≤ C * ((M : ℝ) * (1 + |(i : ℝ)| + |(h : ℝ)|)) ^ ε *
          ((M : ℝ) ^ 4 * δ₁ * δ₂ + (if i = 0 ∨ i = h ∨ i = -h then (M : ℝ) ^ 2 else M) * δ₁) := by
  obtain ⟨C1, hC1, hsplit⟩ := four_divisor_split (ε / 2) (by positivity)
  set η : ℝ := ε / 64 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨C0, hC0, hτ⟩ := P2SubpowerAux.tau_bound η hη
  set K1 : ℝ := C0 ^ 8 * (2 * (1 + 4 / η)) ^ 2
  set K2 : ℝ := 8 * ((1 + C0) * 2 ^ η) ^ 4 * C1
  refine ⟨K1 + K2, by positivity, ?_⟩
  intro M hM i h hh δ₁ δ₂ hδ₁ hδ₂ h₁ h₂
  have hpeq : (![i, i + h, 0, h] : Fin 4 → ℤ) = slopes i h := rfl
  rw [hpeq]
  set p := slopes i h
  set R : ℝ := 1 + |(i : ℝ)| + |(h : ℝ)| with hR
  set X : ℝ := (M : ℝ) * R with hX
  set Z : ℝ := X ^ η with hZ
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hR1 : 1 ≤ R := by have := abs_nonneg (i : ℝ); have := abs_nonneg (h : ℝ); linarith
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hM1 hR1
  have hX0 : 0 ≤ X := by linarith
  have hZ1 : 1 ≤ Z := Real.one_le_rpow hX1 hη.le
  have hMX : (M : ℝ) ≤ X := le_mul_of_one_le_right (by linarith) hR1
  have hRX : R ≤ X := le_mul_of_one_le_left (by linarith) hM1
  have hX4 : (X ^ 4) ^ η = Z ^ 4 := by
    rw [← Real.rpow_natCast_mul hX0, hZ, ← Real.rpow_mul_natCast hX0]
    congr 1; push_cast; ring
  have hZpow : ∀ k : ℕ, (k : ℝ) * η ≤ ε → Z ^ k ≤ X ^ ε := by
    intro k hk
    rw [hZ, ← Real.rpow_mul_natCast hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  -- the divisor bound `T`
  set T : ℝ := (C0 ^ 2 * Z ^ 8) ^ 4
  have hτX : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X ^ 4 → ((n.divisors.card : ℕ) : ℝ) ≤ C0 * Z ^ 4 := by
    intro n hn hnX
    refine (hτ n hn).trans ?_
    rw [← hX4]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hnX hη.le) hC0.le
  have hT : ∀ u v : ℤ, |u| ≤ ((M ^ 4 : ℕ) : ℤ) → |v| ≤ ((M ^ 4 : ℕ) : ℤ) →
      (∀ j, v ≠ p j * u) → ∀ g : ℕ, 1 ≤ g → g ≤ M ^ 4 →
      ((∏ j, ((v - p j * u).natAbs.divisors.card * g.divisors.card) : ℕ) : ℝ) ≤ T := by
    intro u v hu hv hnz g hg1 hgM
    have hM4X : ((M : ℝ) ^ 4) ≤ X ^ 4 := pow_le_pow_left₀ (by positivity) hMX 4
    have hu' : |(u : ℝ)| ≤ (M : ℝ) ^ 4 := by exact_mod_cast hu
    have hv' : |(v : ℝ)| ≤ (M : ℝ) ^ 4 := by exact_mod_cast hv
    have hfac : ∀ j, (((v - p j * u).natAbs.divisors.card * g.divisors.card : ℕ) : ℝ)
        ≤ C0 ^ 2 * Z ^ 8 := by
      intro j
      have hn1 : 1 ≤ (v - p j * u).natAbs :=
        Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (sub_ne_zero.2 (hnz j)))
      have hnX : (((v - p j * u).natAbs : ℕ) : ℝ) ≤ X ^ 4 := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        push_cast
        have hpj := slopes_abs_le i h j
        calc |(v : ℝ) - (p j : ℝ) * u| ≤ |(v : ℝ)| + |(p j : ℝ)| * |(u : ℝ)| := by
              rw [← abs_mul]; exact abs_sub _ _
          _ ≤ (M : ℝ) ^ 4 + (|(i : ℝ)| + |(h : ℝ)|) * (M : ℝ) ^ 4 := by
              gcongr
          _ = (M : ℝ) ^ 4 * R := by rw [hR]; ring
          _ ≤ (M : ℝ) ^ 4 * R ^ 4 := by
              gcongr
              calc R = R ^ 1 := (pow_one R).symm
                _ ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
          _ = X ^ 4 := by rw [hX]; ring
      have hgX : ((g : ℕ) : ℝ) ≤ X ^ 4 := le_trans (by exact_mod_cast hgM) hM4X
      push_cast
      calc ((v - p j * u).natAbs.divisors.card : ℝ) * (g.divisors.card : ℝ)
          ≤ (C0 * Z ^ 4) * (C0 * Z ^ 4) :=
            mul_le_mul (hτX _ hn1 hnX) (hτX g hg1 hgX) (by positivity) (by positivity)
        _ = C0 ^ 2 * Z ^ 8 := by ring
    calc ((∏ j, ((v - p j * u).natAbs.divisors.card * g.divisors.card) : ℕ) : ℝ)
        = ∏ j, (((v - p j * u).natAbs.divisors.card * g.divisors.card : ℕ) : ℝ) := by
          rw [Nat.cast_prod]
      _ ≤ ∏ _j : Fin 4, C0 ^ 2 * Z ^ 8 := prod_le_prod₀ (fun j _ => by positivity) fun j _ => hfac j
      _ = T := by rw [prod_const, card_univ, Fintype.card_fin]
  have hT0 : 0 ≤ T := by positivity
  have hp0 : ∃ j, p j = 0 := ⟨2, rfl⟩
  have hmain := hsplit M hM p hp0 δ₁ δ₂ hδ₁ hδ₂ h₁ h₂ T hT0 hT
  -- the log factor
  have hlog : (2 * (1 + Real.log ((M ^ 4 : ℕ) : ℝ))) ^ 2 ≤ (2 * (1 + 4 / η)) ^ 2 * Z ^ 2 := by
    have hl0 : 0 ≤ Real.log M := Real.log_nonneg hM1
    have hlM : Real.log M ≤ Z / η := by
      refine (Real.log_le_rpow_div (by positivity) hη).trans ?_
      rw [hZ]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hMX hη.le) hη.le
    have h1 : 0 ≤ 2 * (1 + Real.log ((M ^ 4 : ℕ) : ℝ)) := by
      push_cast; rw [Real.log_pow]; positivity
    have h2 : 2 * (1 + Real.log ((M ^ 4 : ℕ) : ℝ)) ≤ 2 * (1 + 4 / η) * Z := by
      push_cast
      rw [Real.log_pow]
      have : (1 : ℝ) + 4 / η * Z ≤ (1 + 4 / η) * Z := by nlinarith
      have h4 : ((4 : ℕ) : ℝ) * Real.log M ≤ 4 / η * Z := by
        rw [div_mul_eq_mul_div, Nat.cast_ofNat]
        rw [le_div_iff₀ hη]
        have := mul_le_mul_of_nonneg_left hlM (by norm_num : (0 : ℝ) ≤ 4)
        rw [mul_div_assoc', le_div_iff₀ hη] at this
        linarith
      nlinarith
    calc (2 * (1 + Real.log ((M ^ 4 : ℕ) : ℝ))) ^ 2 ≤ (2 * (1 + 4 / η) * Z) ^ 2 :=
          pow_le_pow_left₀ h1 h2 2
      _ = _ := by ring
  -- the zero-case products
  set M' : ℝ := if i = 0 ∨ i = h ∨ i = -h then (M : ℝ) ^ 2 else M
  set E : ℝ := (1 + C0) * 2 ^ η * Z
  have h2η : (1 : ℝ) ≤ 2 ^ η := Real.one_le_rpow (by norm_num) hη.le
  have hE1 : 1 ≤ E := by
    have : (1 : ℝ) ≤ (1 + C0) * 2 ^ η := by nlinarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 + C0) * 2 ^ η * Z := mul_le_mul this hZ1 (by norm_num) (by linarith)
  have hstrip : ∀ j, ((∏ k, stripMult M (p k - p j) : ℕ) : ℝ) ≤ E ^ 4 * M' := by
    intro j
    have hE : ∀ k, p k - p j ≠ 0 → (((p k - p j).natAbs.divisors.card : ℕ) : ℝ) ≤ E := by
      intro k hk
      have hn1 : 1 ≤ (p k - p j).natAbs := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 hk)
      refine (hτ _ hn1).trans ?_
      have hc : (((p k - p j).natAbs : ℕ) : ℝ) ≤ 2 * X := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        push_cast
        have := slopes_abs_le i h k
        have := slopes_abs_le i h j
        calc |(p k : ℝ) - (p j : ℝ)| ≤ |(p k : ℝ)| + |(p j : ℝ)| := abs_sub _ _
          _ ≤ 2 * R := by rw [hR]; linarith
          _ ≤ 2 * X := by linarith
      calc C0 * (((p k - p j).natAbs : ℕ) : ℝ) ^ η ≤ C0 * (2 * X) ^ η :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hc hη.le) hC0.le
        _ = C0 * (2 ^ η * Z) := by rw [Real.mul_rpow (by norm_num) hX0]
        _ ≤ (1 + C0) * 2 ^ η * Z := by
            have : 0 ≤ 2 ^ η * Z := by positivity
            nlinarith
    refine (prod_strip_le M hM (fun k => p k - p j) E hE1 hE).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hi : i = 0 ∨ i = h ∨ i = -h
    · have hz := slopes_zero_card_le_two i h hh j
      simp only [M', hi, ↓reduceIte]
      exact pow_le_pow_right₀ hM1 hz
    · have hz := slopes_zero_card_le_one i h hh hi j
      simp only [M', hi, ↓reduceIte]
      calc (M : ℝ) ^ _ ≤ (M : ℝ) ^ 1 := pow_le_pow_right₀ hM1 hz
        _ = M := pow_one _
  have hM'0 : 0 ≤ M' := by simp only [M']; split_ifs <;> positivity
  have hZ4 : Z ^ 4 * (M : ℝ) ^ (ε / 2) ≤ X ^ ε := by
    have a1 : Z ^ 4 ≤ X ^ (ε / 2) := by
      rw [hZ, ← Real.rpow_mul_natCast hX0]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by rw [hηdef]; push_cast; linarith)
    have a2 : (M : ℝ) ^ (ε / 2) ≤ X ^ (ε / 2) := Real.rpow_le_rpow (by positivity) hMX (by positivity)
    calc Z ^ 4 * (M : ℝ) ^ (ε / 2) ≤ X ^ (ε / 2) * X ^ (ε / 2) :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = X ^ ε := by rw [← Real.rpow_add (by linarith)]; ring_nf
  have hZ34 : Z ^ 34 ≤ X ^ ε := hZpow 34 (by rw [hηdef]; push_cast; linarith)
  have hzero : ∑ j, 2 * δ₁ * (((∏ k, stripMult M (p k - p j) : ℕ) : ℝ) * (C1 * (M : ℝ) ^ (ε / 2)))
      ≤ K2 * X ^ ε * (M' * δ₁) := by
    calc ∑ j, 2 * δ₁ * (((∏ k, stripMult M (p k - p j) : ℕ) : ℝ) * (C1 * (M : ℝ) ^ (ε / 2)))
        ≤ ∑ _j : Fin 4, 2 * δ₁ * ((E ^ 4 * M') * (C1 * (M : ℝ) ^ (ε / 2))) := by
          refine sum_le_sum fun j _ => ?_
          gcongr
          exact hstrip j
      _ = 8 * ((1 + C0) * 2 ^ η) ^ 4 * C1 * (Z ^ 4 * (M : ℝ) ^ (ε / 2)) * (M' * δ₁) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ K2 * X ^ ε * (M' * δ₁) := by
          gcongr
  have hnz : (M : ℝ) ^ 4 * δ₁ * δ₂ * T * (2 * (1 + Real.log ((M ^ 4 : ℕ) : ℝ))) ^ 2
      ≤ K1 * X ^ ε * ((M : ℝ) ^ 4 * δ₁ * δ₂) := by
    calc (M : ℝ) ^ 4 * δ₁ * δ₂ * T * (2 * (1 + Real.log ((M ^ 4 : ℕ) : ℝ))) ^ 2
        ≤ (M : ℝ) ^ 4 * δ₁ * δ₂ * T * ((2 * (1 + 4 / η)) ^ 2 * Z ^ 2) := by gcongr
      _ = K1 * Z ^ 34 * ((M : ℝ) ^ 4 * δ₁ * δ₂) := by ring
      _ ≤ K1 * X ^ ε * ((M : ℝ) ^ 4 * δ₁ * δ₂) := by gcongr
  calc sigma4 M p δ₁ δ₂ ≤ _ := hmain
    _ ≤ K1 * X ^ ε * ((M : ℝ) ^ 4 * δ₁ * δ₂) + K2 * X ^ ε * (M' * δ₁) := add_le_add hnz hzero
    _ ≤ (K1 + K2) * X ^ ε * ((M : ℝ) ^ 4 * δ₁ * δ₂ + M' * δ₁) := by
        have hXe : 0 ≤ X ^ ε := by positivity
        have hA : 0 ≤ (M : ℝ) ^ 4 * δ₁ * δ₂ := by positivity
        have hB : 0 ≤ M' * δ₁ := mul_nonneg hM'0 hδ₁
        have hK1 : 0 ≤ K1 := by positivity
        have hK2 : 0 ≤ K2 := by positivity
        have e : (K1 + K2) * X ^ ε * ((M : ℝ) ^ 4 * δ₁ * δ₂ + M' * δ₁)
            = K1 * X ^ ε * ((M : ℝ) ^ 4 * δ₁ * δ₂) + K2 * X ^ ε * (M' * δ₁)
              + (K1 * X ^ ε * (M' * δ₁) + K2 * X ^ ε * ((M : ℝ) ^ 4 * δ₁ * δ₂)) := by ring
        rw [e]
        have : 0 ≤ K1 * X ^ ε * (M' * δ₁) + K2 * X ^ ε * ((M : ℝ) ^ 4 * δ₁ * δ₂) :=
          add_nonneg (mul_nonneg (mul_nonneg hK1 hXe) hB) (mul_nonneg (mul_nonneg hK2 hXe) hA)
        linarith

end DigitSums.H1
