import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.FibreQ5
import DigitSums.H1.LinearFormFibre
import DigitSums.H1.FourDivLcm

/-!
# FourDivZero: the four-divisor count when (Q4) has a zero

Rigor: [Formal].

Paper 1 v2.5, proof of (Q2), "The four-divisor count", the cases "One zero, distinct slopes"
and "Repeated slopes". There `v = p_j u` for some `j`, so subtracting `p_j` times the first
form gives an exact relation `Σ_k (p_k - p_j) x_k / a_k ≡ 0 (mod 1)`.

This file proves the bound for these cases in one step, by a route that differs from the
paper's (the paper uses the joint fibre bound (Q5) in the distinct-slope case and a spacing
argument in the repeated-slope case):

* the residue tuples obeying the relation form a subgroup `K` of `∏ ℤ/a_k`, of size
  `∏ a_k / lcm_k (a_k / (a_k, p_k - p_j))` (`linear_form_fibre`);
* on `K` the first form `F₁` is a homomorphism into `ℤ/L`; its fibres all have the same size,
  and every value it takes is a multiple of `L / #range`, so at most `2 δ₁ · #range` nonzero
  values `u` with `|u| ≤ L δ₁` occur;
* hence the number of tuples is at most `2 δ₁ · #K`.

After division by `D = ∏ a_k`, the weighted count is at most
`2 δ₁ / lcm_k (a_k / (a_k, p_k - p_j))`, and `lcm_strip_subpower` sums this over the denominators.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

open FibreQ5Aux

namespace FourDivZeroAux

open Classical in
/-- A homomorphism into `ℤ/L` takes at most `2R · #range / L` nonzero values with a lift in
`[-R, R]`, each `#ker` times; so the number of points with such a value is `≤ (2R/L) · #K`. -/
lemma count_small_values {K : Type*} [AddCommGroup K] [Fintype K] (L : ℕ) [NeZero L]
    (f : K →+ ZMod L) (R : ℝ) (hR : 0 ≤ R) :
    ((univ.filter (fun g : K => ∃ u : ℤ, u ≠ 0 ∧ |(u : ℝ)| ≤ R ∧ f g = (u : ZMod L))).card : ℝ)
      ≤ 2 * R / L * Fintype.card K := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  set r := Nat.card f.range with hr_def
  have hrL : r ∣ L := by
    have := AddSubgroup.card_addSubgroup_dvd_card f.range
    rwa [Nat.card_zmod] at this
  have hrpos : 0 < r := Nat.card_pos
  set d := L / r with hd_def
  have hdr : d * r = L := Nat.div_mul_cancel hrL
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, zero_mul] at hdr; exact absurd hdr.symm (NeZero.ne L)
    · exact h
  have hd : (0 : ℝ) < d := by exact_mod_cast hdpos
  -- values in the range are multiples of `d`
  have hkey : ∀ u : ℤ, (u : ZMod L) ∈ Set.range f → (d : ℤ) ∣ u := by
    intro u hu
    have hmem : (u : ZMod L) ∈ f.range := by
      obtain ⟨g, hg⟩ := hu; exact ⟨g, hg⟩
    have h0 : (Nat.card f.range) • (⟨(u : ZMod L), hmem⟩ : f.range) = 0 := card_nsmul_eq_zero'
    have h1 : (r : ZMod L) * (u : ZMod L) = 0 := by
      have := congrArg Subtype.val h0
      simpa [nsmul_eq_mul, hr_def] using this
    have h2 : (((r : ℤ) * u : ℤ) : ZMod L) = 0 := by push_cast; exact h1
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    have h3 : ((d : ℤ) * r) ∣ (r : ℤ) * u := by
      have : ((L : ℕ) : ℤ) = (d : ℤ) * r := by rw [← hdr]; push_cast; ring
      rwa [this] at h2
    rw [mul_comm (r : ℤ) u] at h3
    exact (mul_dvd_mul_iff_right (by exact_mod_cast hrpos.ne')).1 h3
  -- each fibre has at most `#ker` points
  have hfib : ∀ u : ℤ, (univ.filter (fun g : K => f g = (u : ZMod L))).card ≤ Nat.card f.ker := by
    intro u
    by_cases h : (u : ZMod L) ∈ Set.range f
    · rw [AddMonoidHom.card_fiber_eq_of_mem_range f h ⟨0, map_zero f⟩]
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp [AddMonoidHom.mem_ker]
    · have : univ.filter (fun g : K => f g = (u : ZMod L)) = ∅ := by
        rw [filter_eq_empty_iff]
        intro g _ hg
        exact h ⟨g, hg⟩
      rw [this, card_empty]; exact Nat.zero_le _
  -- the admissible values
  set N : ℤ := ⌊R / d⌋ with hN
  have hN0 : 0 ≤ N := Int.floor_nonneg.2 (div_nonneg hR hd.le)
  set U : Finset ℤ := ((Icc (-N) N).erase 0).image (fun t => t * (d : ℤ)) with hU
  have hsub : univ.filter (fun g : K => ∃ u : ℤ, u ≠ 0 ∧ |(u : ℝ)| ≤ R ∧ f g = (u : ZMod L))
      ⊆ U.biUnion (fun u => univ.filter (fun g : K => f g = (u : ZMod L))) := by
    intro g hg
    rw [mem_filter] at hg
    obtain ⟨u, hu0, huR, hgu⟩ := hg.2
    obtain ⟨t, rfl⟩ := hkey u ⟨g, hgu⟩
    rw [mem_biUnion]
    refine ⟨t * d, ?_, ?_⟩
    · rw [hU, mem_image]
      refine ⟨t, ?_, rfl⟩
      have ht0 : t ≠ 0 := by rintro rfl; simp at hu0
      have htR : |(t : ℝ)| ≤ R / d := by
        rw [le_div_iff₀ hd]
        have : |(((d : ℤ) * t : ℤ) : ℝ)| = |(t : ℝ)| * d := by
          push_cast; rw [abs_mul, abs_of_pos hd]; ring
        rw [← this]; exact huR
      rw [mem_erase, mem_Icc]
      refine ⟨ht0, ?_, ?_⟩
      · have : -(R / d) ≤ (t : ℝ) := by linarith [neg_abs_le (t : ℝ)]
        have h2 : -N ≤ t := by
          rw [hN, neg_le]
          rw [Int.le_floor]; push_cast; linarith
        exact h2
      · exact Int.le_floor.2 (le_trans (le_abs_self _) htR)
    · rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
      rw [hgu]; push_cast; ring
  have hcard := card_le_card hsub
  have hbu := card_biUnion_le (s := U) (t := fun u => univ.filter (fun g : K => f g = (u : ZMod L)))
  have hsum : ∑ u ∈ U, (univ.filter (fun g : K => f g = (u : ZMod L))).card ≤ U.card * Nat.card f.ker := by
    calc _ ≤ ∑ u ∈ U, Nat.card f.ker := sum_le_sum fun u _ => hfib u
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hUcard : (U.card : ℝ) ≤ 2 * (R / d) := by
    have h1 : U.card ≤ ((Icc (-N) N).erase 0).card := card_image_le
    have h2 : ((Icc (-N) N).erase 0).card = 2 * N.toNat := by
      rw [card_erase_of_mem (by rw [mem_Icc]; omega), Int.card_Icc]
      omega
    have h3 : ((N.toNat : ℕ) : ℝ) ≤ R / d := by
      have : ((N.toNat : ℕ) : ℝ) = (N : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hN0]
      rw [this, hN]; exact Int.floor_le _
    have : (U.card : ℝ) ≤ ((2 * N.toNat : ℕ) : ℝ) := by exact_mod_cast h1.trans h2.le
    push_cast at this; linarith
  have hK : (Nat.card f.ker : ℝ) * r = Fintype.card K := by
    have := AddSubgroup.card_ker_mul_card_range f
    rw [Nat.card_eq_fintype_card (α := K)] at this
    exact_mod_cast this
  have hLdr : (L : ℝ) = d * r := by exact_mod_cast hdr.symm
  calc ((univ.filter (fun g : K => ∃ u : ℤ, u ≠ 0 ∧ |(u : ℝ)| ≤ R ∧ f g = (u : ZMod L))).card : ℝ)
      ≤ (U.card * Nat.card f.ker : ℕ) := by exact_mod_cast (hcard.trans hbu).trans hsum
    _ = (U.card : ℝ) * Nat.card f.ker := by push_cast; ring
    _ ≤ 2 * (R / d) * Nat.card f.ker := mul_le_mul_of_nonneg_right hUcard (by positivity)
    _ = 2 * R / L * Fintype.card K := by
        rw [← hK, hLdr]
        have hr0 : (0 : ℝ) < r := by exact_mod_cast hrpos
        field_simp

/-- `L · Σ c_j x_j / a_j = Σ c_j x_j (L / a_j)`. -/
lemma sum_rat_eq (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) (c : Fin 4 → ℤ) (x : Fin 4 → ℕ) :
    ((∑ j, c j * (x j : ℤ) * ((Lc a / a j : ℕ) : ℤ) : ℤ) : ℚ)
      = (Lc a : ℚ) * ∑ j, (c j : ℚ) * x j / a j := by
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have haj : (a j : ℚ) ≠ 0 := by have := ha j; positivity
  rw [Nat.cast_div (dvd_Lc a j) haj]
  field_simp

lemma Lc_ne_zero (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) : Lc a ≠ 0 := by
  simp only [Lc, ne_eq, Finset.lcm_eq_zero_iff, Finset.mem_univ, true_and, not_exists]
  intro j; have := ha j; omega

/-- Clearing denominators: a rational congruence `Σ c_j x_j / a_j = V / L + z` becomes the
integer identity `Σ c_j x_j (L / a_j) = V + L z`. -/
lemma clear_denoms (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) (c : Fin 4 → ℤ) (x : Fin 4 → ℕ)
    (V z : ℤ) (h : ∑ j, (c j : ℚ) * x j / a j = V / Lc a + z) :
    ∑ j, c j * (x j : ℤ) * ((Lc a / a j : ℕ) : ℤ) = V + (Lc a : ℤ) * z := by
  have hL0 : (Lc a : ℚ) ≠ 0 := by exact_mod_cast Lc_ne_zero a ha
  have key := sum_rat_eq a ha c x
  rw [h] at key
  have : ((∑ j, c j * (x j : ℤ) * ((Lc a / a j : ℕ) : ℤ) : ℤ) : ℚ) = ((V + (Lc a : ℤ) * z : ℤ) : ℚ) := by
    rw [key]; push_cast; field_simp
  exact_mod_cast this

lemma F2_natCast (a : Fin 4 → ℕ) (c : Fin 4 → ℤ) (x : Fin 4 → ℕ) :
    F2 a c (fun j => (x j : ZMod (a j)))
      = ((∑ j, c j * (x j : ℤ) * ((Lc a / a j : ℕ) : ℤ) : ℤ) : ZMod (Lc a)) := by
  rw [F2_apply]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro j _
  rw [phi_natCast, zsmul_eq_mul]; ring

lemma F1_natCast (a : Fin 4 → ℕ) (x : Fin 4 → ℕ) :
    F1 a (fun j => (x j : ZMod (a j)))
      = ((∑ j, (1 : ℤ) * (x j : ℤ) * ((Lc a / a j : ℕ) : ℤ) : ℤ) : ZMod (Lc a)) := by
  rw [F1_apply]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, one_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [phi_natCast]

end FourDivZeroAux

open Classical FourDivZeroAux in
/-- **Zero case, one denominator tuple.** Rigor: [Formal].
Let `a_1, …, a_4 ≥ 1`, `L = lcm a`, and let `k` be an integer vector. The residue tuples
`x ∈ ∏ [0, a_j)` with `Σ x_j / a_j ≡ u / L (mod 1)` for some integer `u ≠ 0`, `|u| ≤ L δ`,
and `Σ k_j x_j / a_j ≡ 0 (mod 1)`, number at most `2 δ ∏ a_j / lcm_j (a_j / (a_j, k_j))`. -/
theorem zero_case_card (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) (k : Fin 4 → ℤ) (δ : ℝ) (hδ : 0 ≤ δ) :
    (((Fintype.piFinset (fun j => Finset.range (a j))).filter (fun x : Fin 4 → ℕ =>
        (∃ u z : ℤ, u ≠ 0 ∧ |(u : ℝ)| ≤ (Lc a : ℝ) * δ ∧
          ∑ j, ((1 : ℤ) : ℚ) * x j / a j = u / Lc a + z) ∧
        (∃ w : ℤ, ∑ j, (k j : ℚ) * x j / a j = 0 + w))).card : ℝ)
      * ((univ.lcm (fun j => a j / Nat.gcd (a j) (k j).natAbs) : ℕ) : ℝ)
      ≤ 2 * δ * ((∏ j, a j : ℕ) : ℝ) := by
  have hNZ : ∀ j, NeZero (a j) := fun j => ⟨by have := ha j; omega⟩
  have hL0 : Lc a ≠ 0 := Lc_ne_zero a ha
  have hNZL : NeZero (Lc a) := ⟨hL0⟩
  have hLpos : (0 : ℝ) < Lc a := by exact_mod_cast Nat.pos_of_ne_zero hL0
  set X := (Fintype.piFinset (fun j => Finset.range (a j))).filter (fun x : Fin 4 → ℕ =>
        (∃ u z : ℤ, u ≠ 0 ∧ |(u : ℝ)| ≤ (Lc a : ℝ) * δ ∧
          ∑ j, ((1 : ℤ) : ℚ) * x j / a j = u / Lc a + z) ∧
        (∃ w : ℤ, ∑ j, (k j : ℚ) * x j / a j = 0 + w)) with hX
  set X0 := (Fintype.piFinset (fun j => Finset.range (a j))).filter (fun x : Fin 4 → ℕ =>
        ∃ z : ℤ, ∑ j, (k j : ℚ) * x j / a j = 0 + z) with hX0
  set K := (F2 a k).ker with hK
  let f : K →+ ZMod (Lc a) := (F1 a).comp K.subtype
  -- residue tuples in the box embed into `∏ ℤ/a_j`
  have hinj : ∀ x ∈ Fintype.piFinset (fun j => Finset.range (a j)),
      ∀ y ∈ Fintype.piFinset (fun j => Finset.range (a j)),
      (fun j => (x j : ZMod (a j))) = (fun j => (y j : ZMod (a j))) → x = y := by
    intro x hx y hy hxy
    rw [Fintype.mem_piFinset] at hx hy
    funext j
    have h := congrFun hxy j
    have hxj := mem_range.1 (hx j)
    have hyj := mem_range.1 (hy j)
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hxj, Nat.mod_eq_of_lt hyj] at this
  -- Step 1: `#X ≤ 2 δ #K`
  have hmemK : ∀ x ∈ X, (fun j => (x j : ZMod (a j))) ∈ K := by
    intro x hx
    rw [hX, mem_filter] at hx
    obtain ⟨w, hw⟩ := hx.2.2
    rw [hK, AddMonoidHom.mem_ker, F2_natCast]
    have h := clear_denoms a ha k x 0 w (by rw [hw]; push_cast; ring)
    rw [h, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨w, by ring⟩
  have h1 : (X.card : ℝ) ≤ 2 * δ * Fintype.card K := by
    have hcnt := count_small_values (Lc a) f ((Lc a : ℝ) * δ) (by positivity)
    have hle : X.card ≤ (univ.filter (fun g : K => ∃ u : ℤ, u ≠ 0 ∧ |(u : ℝ)| ≤ (Lc a : ℝ) * δ ∧
        f g = (u : ZMod (Lc a)))).card := by
      refine card_le_card_of_injOn
        (fun x => if h : x ∈ X then (⟨fun j => (x j : ZMod (a j)), hmemK x h⟩ : K) else 0) ?_ ?_
      · intro x hx
        have hxX : x ∈ X := mem_coe.1 hx
        simp only [hxX, ↓reduceDIte]
        rw [mem_coe, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        have hx' := mem_filter.1 hxX
        obtain ⟨u, z, hu0, huR, huz⟩ := hx'.2.1
        refine ⟨u, hu0, huR, ?_⟩
        show F1 a (fun j => (x j : ZMod (a j))) = (u : ZMod (Lc a))
        rw [F1_natCast, clear_denoms a ha (fun _ => 1) x u z huz]
        push_cast; simp
      · intro x hx y hy hxy
        simp only [mem_coe.1 hx, mem_coe.1 hy, ↓reduceDIte] at hxy
        have := congrArg Subtype.val hxy
        exact hinj x (mem_filter.1 (mem_coe.1 hx)).1 y (mem_filter.1 (mem_coe.1 hy)).1 this
    calc (X.card : ℝ) ≤ _ := by exact_mod_cast hle
      _ ≤ _ := hcnt
      _ = 2 * δ * Fintype.card K := by field_simp
  -- Step 2: `#K ≤ #X0`
  have h2 : Fintype.card K ≤ X0.card := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun g j => ((g : ∀ j, ZMod (a j)) j).val) ?_ ?_
    · intro g _
      rw [mem_coe, hX0, mem_filter, Fintype.mem_piFinset]
      refine ⟨fun j => mem_range.2 (ZMod.val_lt _), ?_⟩
      have hg : F2 a k (g : ∀ j, ZMod (a j)) = 0 := g.2
      have hcast : (fun j => (((g : ∀ j, ZMod (a j)) j).val : ZMod (a j))) = (g : ∀ j, ZMod (a j)) := by
        funext j; exact ZMod.natCast_zmod_val _
      rw [← hcast, F2_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hg
      obtain ⟨w, hw⟩ := hg
      refine ⟨w, ?_⟩
      have key := sum_rat_eq a ha k (fun j => ((g : ∀ j, ZMod (a j)) j).val)
      rw [hw] at key
      have hLq : (Lc a : ℚ) ≠ 0 := by exact_mod_cast hL0
      have : ∑ j, (k j : ℚ) * (((g : ∀ j, ZMod (a j)) j).val : ℕ) / a j = w := by
        have k2 : (Lc a : ℚ) * ∑ j, (k j : ℚ) * (((g : ∀ j, ZMod (a j)) j).val : ℕ) / a j
            = (Lc a : ℚ) * w := by rw [← key]; push_cast; ring
        exact mul_left_cancel₀ hLq k2
      rw [this]; ring
    · intro g _ g' _ hgg
      apply Subtype.ext
      funext j
      exact ZMod.val_injective _ (congrFun hgg j)
  -- Step 3: `linear_form_fibre`
  have h3 : X0.card * (univ.lcm (fun j => a j / Nat.gcd (a j) (k j).natAbs)) ≤ ∏ j, a j :=
    linear_form_fibre 4 a ha k 0
  have h3' : ((X0.card : ℕ) : ℝ) * ((univ.lcm (fun j => a j / Nat.gcd (a j) (k j).natAbs) : ℕ) : ℝ)
      ≤ ((∏ j, a j : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]; exact Nat.cast_le.2 h3
  have hlcm : (0 : ℝ) ≤ ((univ.lcm (fun j => a j / Nat.gcd (a j) (k j).natAbs) : ℕ) : ℝ) := by positivity
  calc (X.card : ℝ) * ((univ.lcm (fun j => a j / Nat.gcd (a j) (k j).natAbs) : ℕ) : ℝ)
      ≤ (2 * δ * Fintype.card K) * ((univ.lcm (fun j => a j / Nat.gcd (a j) (k j).natAbs) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hlcm
    _ ≤ (2 * δ * X0.card) * ((univ.lcm (fun j => a j / Nat.gcd (a j) (k j).natAbs) : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hlcm
        refine mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (by positivity)
    _ = 2 * δ * (((X0.card : ℕ) : ℝ) * ((univ.lcm (fun j => a j / Nat.gcd (a j) (k j).natAbs) : ℕ) : ℝ)) := by ring
    _ ≤ 2 * δ * ((∏ j, a j : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h3' (by positivity)

end DigitSums.H1
