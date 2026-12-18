import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.FibreQ5
import DigitSums.H1.LinearFormFibre
import DigitSums.H1.P2Subpower
import DigitSums.H1.FourDivZero
import DigitSums.H1.FourDivStruct

/-!
# FourDivNoZero: the four-divisor count when (Q4) has no zero

Rigor: [Formal].

Paper 1 v2.5, proof of (Q2), "The four-divisor count", case "No zero in (Q4)": here
`v ≠ p_j u` for every `j`. One slope is zero, so `v ≠ 0`.

* For fixed denominators, each `(u, v)` has at most `g = D / L` residue tuples (the first form is
  onto `ℤ/L`), and `(u, v)` can occur only if `b_j ∣ v - p_j u` for all `j` (Q4). So the
  weighted count `#/D` is at most `#{good (u, v)} / L`.
* For fixed `(u, v)`: `1/L ≤ δ₁/|u|`, and `g ≤ M⁴/L ≤ M⁴ δ₂/|v|`; for each such `g` the
  denominators number at most `∏ τ(|v - p_j u|) τ(g)` (`denom_count`).
* Summing `1/(|u| |v|)` over the box gives two harmonic sums.

The total is `≤ M⁴ δ₁ δ₂ · T · (2 (1 + log M⁴))²`, where `T` bounds the divisor products.
The paper localizes `D, g` dyadically; here the harmonic sums do that job.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

open FibreQ5Aux FourDivZeroAux FourDivStructAux

/-- The residue tuples of the no-zero case. -/
def nzSet (a : Fin 4 → ℕ) (p : Fin 4 → ℤ) (δ₁ δ₂ : ℝ) : Finset (Fin 4 → ℕ) := by
  classical
  exact (Fintype.piFinset (fun j => Finset.range (a j))).filter (fun x =>
    ∃ u v z w : ℤ, u ≠ 0 ∧ |(u : ℝ)| ≤ (Lc a : ℝ) * δ₁ ∧ |(v : ℝ)| ≤ (Lc a : ℝ) * δ₂ ∧
      (∀ j, v ≠ p j * u) ∧
      ∑ j, ((1 : ℤ) : ℚ) * x j / a j = u / Lc a + z ∧
      ∑ j, (p j : ℚ) * x j / a j = v / Lc a + w)

/-- The admissible pairs `(u, v)` for fixed denominators. -/
def nzGood (a : Fin 4 → ℕ) (p : Fin 4 → ℤ) (δ₁ δ₂ : ℝ) (uv : ℤ × ℤ) : Prop :=
  uv.1 ≠ 0 ∧ |(uv.1 : ℝ)| ≤ (Lc a : ℝ) * δ₁ ∧ |(uv.2 : ℝ)| ≤ (Lc a : ℝ) * δ₂ ∧
    (∀ j, uv.2 ≠ p j * uv.1) ∧ ∀ j, (bOf a j : ℤ) ∣ uv.2 - p j * uv.1

namespace FourDivNoZeroAux

lemma prod_le_pow (a : Fin 4 → ℕ) (M : ℕ) (ha : ∀ j, a j ≤ M) : ∏ j, a j ≤ M ^ 4 := by
  have := Finset.prod_le_pow_card (s := (univ : Finset (Fin 4))) (f := a) (n := M)
    (fun j _ => ha j)
  simpa using this

open Classical in
/-- First-form fibre: at most `D / L` residue tuples for each `u`. -/
lemma fib_card (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) (u : ℤ) :
    ((Fintype.piFinset (fun j => Finset.range (a j))).filter (fun x : Fin 4 → ℕ =>
        ∃ z : ℤ, ∑ j, ((1 : ℤ) : ℚ) * x j / a j = ((u : ℚ) / Lc a) + z)).card * Lc a
      ≤ ∏ j, a j := by
  have h := linear_form_fibre 4 a ha (fun _ => 1) ((u : ℚ) / Lc a)
  have hl : (fun j => a j / Nat.gcd (a j) ((fun _ : Fin 4 => (1 : ℤ)) j).natAbs) = a := by
    funext j; simp
  rw [hl] at h
  exact h

open Classical in
/-- Weighted count for fixed denominators. -/
lemma nz_fixed (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) (M : ℕ) (haM : ∀ j, a j ≤ M)
    (p : Fin 4 → ℤ) (δ₁ δ₂ : ℝ) (h₁ : δ₁ ≤ 1) (h₂ : δ₂ ≤ 1) :
    ((nzSet a p δ₁ δ₂).card : ℝ) / ((∏ j, a j : ℕ) : ℝ)
      ≤ (((Icc (-(M ^ 4 : ℕ) : ℤ) (M ^ 4 : ℕ) ×ˢ Icc (-(M ^ 4 : ℕ) : ℤ) (M ^ 4 : ℕ)).filter
          (nzGood a p δ₁ δ₂)).card : ℝ) / (Lc a : ℝ) := by
  set B : ℕ := M ^ 4
  set box := (Icc (-(B : ℕ) : ℤ) (B : ℕ) ×ˢ Icc (-(B : ℕ) : ℤ) (B : ℕ)).filter (nzGood a p δ₁ δ₂)
  set fib : ℤ → Finset (Fin 4 → ℕ) := fun u =>
    (Fintype.piFinset (fun j => Finset.range (a j))).filter (fun x : Fin 4 → ℕ =>
        ∃ z : ℤ, ∑ j, ((1 : ℤ) : ℚ) * x j / a j = ((u : ℚ) / Lc a) + z)
  have hL0 : Lc a ≠ 0 := Lc_ne_zero a ha
  have hLpos : (0 : ℝ) < Lc a := by exact_mod_cast Nat.pos_of_ne_zero hL0
  have hLB : (Lc a : ℝ) ≤ B := by
    exact_mod_cast (Lc_le a ha).trans (prod_le_pow a M haM)
  have hsub : nzSet a p δ₁ δ₂ ⊆ box.biUnion (fun uv => fib uv.1) := by
    intro x hx
    simp only [nzSet, mem_filter] at hx
    obtain ⟨hxbox, u, v, z, w, hu0, hu, hv, hnz, e1, e2⟩ := hx
    rw [mem_biUnion]
    refine ⟨(u, v), ?_, ?_⟩
    · simp only [box, mem_filter, mem_product, mem_Icc]
      have hu' : |(u : ℝ)| ≤ B := by
        refine hu.trans ?_
        have : (Lc a : ℝ) * δ₁ ≤ (Lc a : ℝ) * 1 := mul_le_mul_of_nonneg_left h₁ hLpos.le
        linarith
      have hv' : |(v : ℝ)| ≤ B := by
        refine hv.trans ?_
        have : (Lc a : ℝ) * δ₂ ≤ (Lc a : ℝ) * 1 := mul_le_mul_of_nonneg_left h₂ hLpos.le
        linarith
      have hu'' : |u| ≤ (B : ℤ) := by exact_mod_cast hu'
      have hv'' : |v| ≤ (B : ℤ) := by exact_mod_cast hv'
      refine ⟨⟨⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩,
        ⟨by linarith [neg_abs_le v], by linarith [le_abs_self v]⟩⟩, hu0, hu, hv, hnz, ?_⟩
      intro j
      exact q4_dvd a ha p x u v z w e1 e2 j
    · simp only [fib, mem_filter]
      exact ⟨hxbox, z, e1⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hfib : ∀ uv ∈ box, (fib uv.1).card ≤ (∏ j, a j) / Lc a := by
    intro uv _
    rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hL0)]
    exact fib_card a ha uv.1
  have hsum : ∑ uv ∈ box, (fib uv.1).card ≤ box.card * gOf a := by
    calc _ ≤ ∑ uv ∈ box, gOf a := sum_le_sum hfib
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hgL : (gOf a : ℝ) * Lc a = ((∏ j, a j : ℕ) : ℝ) := by exact_mod_cast g_mul_L a
  have hg : (0 : ℝ) < gOf a := by exact_mod_cast gOf_pos a ha
  rw [div_le_div_iff₀ (by rw [← hgL]; positivity) hLpos, ← hgL]
  have : ((nzSet a p δ₁ δ₂).card : ℝ) ≤ (box.card : ℝ) * gOf a := by
    exact_mod_cast hcard.trans hsum
  nlinarith

open Classical in
/-- Weighted count for a fixed pair `(u, v)`, summed over the denominators. -/
lemma nz_pair (M : ℕ) (p : Fin 4 → ℤ) (hp0 : ∃ j, p j = 0) (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁)
    (hδ₂ : 0 ≤ δ₂) (h₂ : δ₂ ≤ 1) (u v : ℤ) (T : ℝ) (hT0 : 0 ≤ T)
    (hT : (∀ j, v ≠ p j * u) → ∀ g : ℕ, 1 ≤ g → g ≤ M ^ 4 →
      ((∏ j, ((v - p j * u).natAbs.divisors.card * g.divisors.card) : ℕ) : ℝ) ≤ T) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin 4 => Icc 1 M),
        (if nzGood a p δ₁ δ₂ (u, v) then (1 : ℝ) / (Lc a : ℝ) else 0)
      ≤ δ₁ / |(u : ℝ)| * ((M : ℝ) ^ 4 * δ₂ / |(v : ℝ)|) * T := by
  set A := Fintype.piFinset (fun _ : Fin 4 => Icc 1 M)
  by_cases hgood : u ≠ 0 ∧ ∀ j, v ≠ p j * u
  swap
  · rw [sum_eq_zero]
    · positivity
    · intro a _
      split_ifs with h
      · exact absurd ⟨h.1, h.2.2.2.1⟩ hgood
      · rfl
  obtain ⟨hu0, hnz⟩ := hgood
  have hv0 : v ≠ 0 := by
    obtain ⟨j0, hj0⟩ := hp0
    have := hnz j0; rwa [hj0, zero_mul] at this
  have hu : (0 : ℝ) < |(u : ℝ)| := abs_pos.2 (by exact_mod_cast hu0)
  have hv : (0 : ℝ) < |(v : ℝ)| := abs_pos.2 (by exact_mod_cast hv0)
  have hv1 : (1 : ℝ) ≤ |(v : ℝ)| := by
    have : (1 : ℤ) ≤ |v| := Int.one_le_abs hv0
    exact_mod_cast this
  -- each term is at most `δ₁/|u|`
  have hterm : ∀ a ∈ A, (if nzGood a p δ₁ δ₂ (u, v) then (1 : ℝ) / (Lc a : ℝ) else 0)
      ≤ (if nzGood a p δ₁ δ₂ (u, v) then δ₁ / |(u : ℝ)| else 0) := by
    intro a ha
    split_ifs with h
    · have haj : ∀ j, 1 ≤ a j := fun j => (mem_Icc.1 (Fintype.mem_piFinset.1 ha j)).1
      have hL : (0 : ℝ) < Lc a := by exact_mod_cast Nat.pos_of_ne_zero (Lc_ne_zero a haj)
      rw [div_le_div_iff₀ hL hu]
      have := h.2.1
      simpa [mul_comm] using this
    · exact le_rfl
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  set G : ℕ := ⌊(M : ℝ) ^ 4 * δ₂ / |(v : ℝ)|⌋₊ with hG
  have hGle : (G : ℝ) ≤ (M : ℝ) ^ 4 * δ₂ / |(v : ℝ)| := Nat.floor_le (by positivity)
  have hGM : G ≤ M ^ 4 := by
    have : (G : ℝ) ≤ (M : ℝ) ^ 4 := by
      refine hGle.trans ?_
      rw [div_le_iff₀ hv]
      calc (M : ℝ) ^ 4 * δ₂ ≤ (M : ℝ) ^ 4 * 1 := mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ ≤ (M : ℝ) ^ 4 * |(v : ℝ)| := mul_le_mul_of_nonneg_left hv1 (by positivity)
    exact_mod_cast this
  have hsub : A.filter (fun a => nzGood a p δ₁ δ₂ (u, v)) ⊆ (Icc 1 G).biUnion (fun g =>
      A.filter (fun a => gOf a = g ∧ ∀ j, (bOf a j : ℤ) ∣ v - p j * u)) := by
    intro a ha
    rw [mem_filter] at ha
    obtain ⟨haA, hgd⟩ := ha
    have haj : ∀ j, 1 ≤ a j := fun j => (mem_Icc.1 (Fintype.mem_piFinset.1 haA j)).1
    have hajM : ∀ j, a j ≤ M := fun j => (mem_Icc.1 (Fintype.mem_piFinset.1 haA j)).2
    rw [mem_biUnion]
    refine ⟨gOf a, mem_Icc.2 ⟨gOf_pos a haj, ?_⟩, mem_filter.2 ⟨haA, rfl, hgd.2.2.2.2⟩⟩
    apply Nat.le_floor
    rw [le_div_iff₀ hv]
    have hgL : (gOf a : ℝ) * Lc a = ((∏ j, a j : ℕ) : ℝ) := by exact_mod_cast g_mul_L a
    have hD : ((∏ j, a j : ℕ) : ℝ) ≤ (M : ℝ) ^ 4 := by
      exact_mod_cast prod_le_pow a M hajM
    have hvL := hgd.2.2.1
    simp only at hvL
    have hg0 : (0 : ℝ) ≤ gOf a := by positivity
    calc (gOf a : ℝ) * |(v : ℝ)| ≤ (gOf a : ℝ) * ((Lc a : ℝ) * δ₂) :=
          mul_le_mul_of_nonneg_left hvL hg0
      _ = ((∏ j, a j : ℕ) : ℝ) * δ₂ := by rw [← hgL]; ring
      _ ≤ (M : ℝ) ^ 4 * δ₂ := mul_le_mul_of_nonneg_right hD hδ₂
  have hcnt : ((A.filter (fun a => nzGood a p δ₁ δ₂ (u, v))).card : ℝ) ≤ G * T := by
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∀ g ∈ Icc 1 G, ((A.filter (fun a => gOf a = g ∧ ∀ j, (bOf a j : ℤ) ∣ v - p j * u)).card : ℝ)
        ≤ T := by
      intro g hg
      have hg1 := (mem_Icc.1 hg).1
      have hn : ∀ j, v - p j * u ≠ 0 := fun j => sub_ne_zero.2 (hnz j)
      have := denom_count M g hg1 (fun j => v - p j * u) hn
      refine le_trans ?_ (hT hnz g hg1 ((mem_Icc.1 hg).2.trans hGM))
      exact_mod_cast this
    calc ((A.filter (fun a => nzGood a p δ₁ δ₂ (u, v))).card : ℝ)
        ≤ ((∑ g ∈ Icc 1 G, (A.filter (fun a => gOf a = g ∧ ∀ j, (bOf a j : ℤ) ∣ v - p j * u)).card : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ = ∑ g ∈ Icc 1 G, ((A.filter (fun a => gOf a = g ∧ ∀ j, (bOf a j : ℤ) ∣ v - p j * u)).card : ℝ) := by
          push_cast; rfl
      _ ≤ ∑ g ∈ Icc 1 G, T := sum_le_sum h2
      _ = G * T := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  calc ((A.filter (fun a => nzGood a p δ₁ δ₂ (u, v))).card : ℝ) * (δ₁ / |(u : ℝ)|)
      ≤ (G * T) * (δ₁ / |(u : ℝ)|) := mul_le_mul_of_nonneg_right hcnt (by positivity)
    _ ≤ ((M : ℝ) ^ 4 * δ₂ / |(v : ℝ)| * T) * (δ₁ / |(u : ℝ)|) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right hGle hT0
    _ = δ₁ / |(u : ℝ)| * ((M : ℝ) ^ 4 * δ₂ / |(v : ℝ)|) * T := by ring

/-- `Σ_{|u| ≤ B} 1/|u| ≤ 2 (1 + log B)` (with `1/0 = 0`). -/
lemma harm_abs (B : ℕ) :
    ∑ u ∈ Icc (-(B : ℤ)) B, (1 : ℝ) / |(u : ℝ)| ≤ 2 * (1 + Real.log B) := by
  have hmaps : ∀ u ∈ Icc (-(B : ℤ)) B, u.natAbs ∈ range (B + 1) := by
    intro u hu
    rw [mem_Icc] at hu
    rw [mem_range]; omega
  have habs : ∀ u : ℤ, |(u : ℝ)| = ((u.natAbs : ℕ) : ℝ) := by
    intro u; rw [Nat.cast_natAbs, Int.cast_abs]
  calc ∑ u ∈ Icc (-(B : ℤ)) B, (1 : ℝ) / |(u : ℝ)|
      = ∑ u ∈ Icc (-(B : ℤ)) B, (1 : ℝ) / ((u.natAbs : ℕ) : ℝ) := by
        refine sum_congr rfl fun u _ => by rw [habs]
    _ = ∑ t ∈ range (B + 1), ∑ u ∈ (Icc (-(B : ℤ)) B).filter (fun u => u.natAbs = t),
          (1 : ℝ) / ((u.natAbs : ℕ) : ℝ) := (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ t ∈ range (B + 1), 2 * ((1 : ℝ) / (t : ℝ)) := by
        refine sum_le_sum fun t _ => ?_
        have hc : ((Icc (-(B : ℤ)) B).filter (fun u => u.natAbs = t)).card ≤ 2 := by
          have hs : (Icc (-(B : ℤ)) B).filter (fun u => u.natAbs = t) ⊆ {(t : ℤ), -(t : ℤ)} := by
            intro u hu
            rw [mem_filter] at hu
            rw [mem_insert, mem_singleton]
            rcases Int.natAbs_eq u with h | h <;> [left; right] <;> rw [h, hu.2]
          exact (card_le_card hs).trans (card_le_two)
        have hconst : ∀ u ∈ (Icc (-(B : ℤ)) B).filter (fun u => u.natAbs = t),
            (1 : ℝ) / ((u.natAbs : ℕ) : ℝ) = (1 : ℝ) / (t : ℝ) := by
          intro u hu; rw [(mem_filter.1 hu).2]
        rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = 2 * ∑ t ∈ Icc 1 B, (1 : ℝ) / (t : ℝ) := by
        rw [← mul_sum, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
        simp only [Nat.cast_zero, div_zero, zero_add]
        rfl
    _ ≤ 2 * (1 + Real.log B) := by
        have := P2SubpowerAux.harm_le B
        linarith

end FourDivNoZeroAux

open Classical FourDivNoZeroAux in
/-- **No zero in (Q4).** Rigor: [Formal].
Let one slope vanish, `0 ≤ δ₁, δ₂ ≤ 1`, and let `T` bound `∏_j τ(|v - p_j u|) τ(g)` for all
`|u|, |v| ≤ M⁴` with `v ≠ p_j u` for every `j` and all `1 ≤ g ≤ M⁴`. Then
`Σ_{a ∈ [1,M]^4} #(no-zero residue tuples) / ∏ a ≤ M⁴ δ₁ δ₂ T (2 (1 + log M⁴))²`. -/
theorem nz_total (M : ℕ) (p : Fin 4 → ℤ) (hp0 : ∃ j, p j = 0) (δ₁ δ₂ : ℝ)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (h₁ : δ₁ ≤ 1) (h₂ : δ₂ ≤ 1) (T : ℝ) (hT0 : 0 ≤ T)
    (hT : ∀ u v : ℤ, |u| ≤ ((M ^ 4 : ℕ) : ℤ) → |v| ≤ ((M ^ 4 : ℕ) : ℤ) →
      (∀ j, v ≠ p j * u) → ∀ g : ℕ, 1 ≤ g → g ≤ M ^ 4 →
      ((∏ j, ((v - p j * u).natAbs.divisors.card * g.divisors.card) : ℕ) : ℝ) ≤ T) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin 4 => Icc 1 M),
        ((nzSet a p δ₁ δ₂).card : ℝ) / ((∏ j, a j : ℕ) : ℝ)
      ≤ (M : ℝ) ^ 4 * δ₁ * δ₂ * T * (2 * (1 + Real.log ((M ^ 4 : ℕ) : ℝ))) ^ 2 := by
  set A := Fintype.piFinset (fun _ : Fin 4 => Icc 1 M)
  set B : ℕ := M ^ 4
  set I := Icc (-(B : ℤ)) B
  have step1 : ∀ a ∈ A, ((nzSet a p δ₁ δ₂).card : ℝ) / ((∏ j, a j : ℕ) : ℝ)
      ≤ ∑ uv ∈ I ×ˢ I, (if nzGood a p δ₁ δ₂ uv then (1 : ℝ) / (Lc a : ℝ) else 0) := by
    intro a ha
    have haj : ∀ j, 1 ≤ a j := fun j => (mem_Icc.1 (Fintype.mem_piFinset.1 ha j)).1
    have hajM : ∀ j, a j ≤ M := fun j => (mem_Icc.1 (Fintype.mem_piFinset.1 ha j)).2
    refine (nz_fixed a haj M hajM p δ₁ δ₂ h₁ h₂).trans (le_of_eq ?_)
    rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_one_div]
  calc ∑ a ∈ A, ((nzSet a p δ₁ δ₂).card : ℝ) / ((∏ j, a j : ℕ) : ℝ)
      ≤ ∑ a ∈ A, ∑ uv ∈ I ×ˢ I, (if nzGood a p δ₁ δ₂ uv then (1 : ℝ) / (Lc a : ℝ) else 0) :=
        sum_le_sum step1
    _ = ∑ uv ∈ I ×ˢ I, ∑ a ∈ A, (if nzGood a p δ₁ δ₂ uv then (1 : ℝ) / (Lc a : ℝ) else 0) :=
        sum_comm
    _ ≤ ∑ uv ∈ I ×ˢ I, δ₁ / |(uv.1 : ℝ)| * ((M : ℝ) ^ 4 * δ₂ / |(uv.2 : ℝ)|) * T := by
        refine sum_le_sum fun uv huv => ?_
        obtain ⟨hu, hv⟩ := mem_product.1 huv
        exact nz_pair M p hp0 δ₁ δ₂ hδ₁ hδ₂ h₂ uv.1 uv.2 T hT0
          (hT uv.1 uv.2 (abs_le.2 (mem_Icc.1 hu)) (abs_le.2 (mem_Icc.1 hv)))
    _ = (M : ℝ) ^ 4 * δ₁ * δ₂ * T *
          ((∑ u ∈ I, (1 : ℝ) / |(u : ℝ)|) * (∑ v ∈ I, (1 : ℝ) / |(v : ℝ)|)) := by
        rw [sum_mul_sum, ← sum_product', mul_sum]
        refine sum_congr rfl fun uv _ => ?_
        ring
    _ ≤ (M : ℝ) ^ 4 * δ₁ * δ₂ * T * ((2 * (1 + Real.log B)) * (2 * (1 + Real.log B))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h := harm_abs B
        have h0 : 0 ≤ ∑ u ∈ I, (1 : ℝ) / |(u : ℝ)| := sum_nonneg fun _ _ => by positivity
        exact mul_le_mul h h h0 (h0.trans h)
    _ = (M : ℝ) ^ 4 * δ₁ * δ₂ * T * (2 * (1 + Real.log ((M ^ 4 : ℕ) : ℝ))) ^ 2 := by ring

end DigitSums.H1
