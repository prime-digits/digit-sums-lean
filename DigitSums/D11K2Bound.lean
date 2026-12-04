/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L010 (Paper D11 `level_half.tex`, Proposition `prop:k2_universal`,
equation `eq:k2_bound`, bullets 2 and 3).

Contents:
1. Distance to the nearest integer `distInt x = |x - round x|` and its basic properties.
2. Bullet 2 & Bullet 3(i) (`monotone_step_count`, `monotone_step_count_simple`,
   `eq_k2_bound_bullet2`):
   For a strictly monotone progression `α₀ + t * θ` (`1 ≤ t ≤ L`, `0 < θ ≤ γ < 1/4`),
   the count of `t ∈ [1, L]` with `‖α₀ + t * θ‖ ≤ γ` satisfies
   `≤ (L * θ + 3/2) * (2 * γ / θ + 1) ≤ (9/2) * L * γ * (1 + (L * θ)⁻¹)`.
   Applied to `θ = m' q d₁ g₀ / M₁` with `L θ ≥ (1/4) m' g^{-0.25 ρ}` gives `eq:k2_bound`
   with explicit constants (`≤ (45/2) L γ` for `m' ≥ g^{0.25 ρ}`, `≤ (45/2) L γ g^{0.25 ρ}` for `m' ≥ 1`).
3. Bullet 3(ii) (`coprime_residue_sweep_count`, `eq_k2_bound_quadD_coprime`):
   For `gcd(c, M) = 1` (`M ≥ 1`), `t ↦ (c * t + a₀) mod M` visits every residue class
   once per block of `M` consecutive integers, and at most `2 γ M + 1` residue classes
   satisfy `‖r / M‖ ≤ γ`, giving the exact paper bound
   `≤ (L / M + 1) * (2 * γ * M + 1) = 2 L γ (1 + M / L) (1 + 1 / (2 γ M))`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import Mathlib

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D11K2Bound

open Finset BigOperators

/-! ## 1. Distance to the nearest integer -/

/-- Distance from `x : ℝ` to the nearest integer: `‖x‖ = |x - round x|`. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma distInt_add_int (x : ℝ) (k : ℤ) : distInt (x + k) = distInt x := by
  unfold distInt
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma distInt_mod_eq (a : ℤ) (M : ℕ) (hM : 1 ≤ M) :
    distInt ((a : ℝ) / (M : ℝ)) = distInt (((a % (M : ℤ) : ℤ) : ℝ) / (M : ℝ)) := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hdiv : (a : ℝ) / (M : ℝ) = ((a % (M : ℤ) : ℤ) : ℝ) / (M : ℝ) + ((a / (M : ℤ) : ℤ) : ℝ) := by
    have h := Int.mul_ediv_add_emod a (M : ℤ)
    have hcast : (a : ℝ) = (M : ℝ) * ((a / (M : ℤ) : ℤ) : ℝ) + ((a % (M : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast h.symm
    rw [hcast]
    field_simp
    ring
  rw [hdiv, distInt_add_int]

/-! ## 2. Monotone-step crossing bound (D11 `eq:k2_bound`, Bullet 2 & Bullet 3(i)) -/

/-- Fibre bound: for fixed `k : ℤ`, the set of `t ∈ Icc 1 L` with `|α₀ + t * θ - k| ≤ γ`
has cardinality at most `2 * γ / θ + 1`. -/
lemma monotone_fibre_card {L : ℕ} {α₀ θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 ≤ γ) (k : ℤ) :
    (((Icc 1 L).filter (fun t : ℕ => |α₀ + (t : ℝ) * θ - (k : ℝ)| ≤ γ)).card : ℝ) ≤
      2 * γ / θ + 1 := by
  set F : Finset ℕ := (Icc 1 L).filter (fun t : ℕ => |α₀ + (t : ℝ) * θ - (k : ℝ)| ≤ γ)
  by_cases hne : F.Nonempty
  · set tmin : ℕ := F.min' hne
    set tmax : ℕ := F.max' hne
    have hmin_mem : tmin ∈ F := Finset.min'_mem F hne
    have hmax_mem : tmax ∈ F := Finset.max'_mem F hne
    have hmin_le : |α₀ + (tmin : ℝ) * θ - (k : ℝ)| ≤ γ := (Finset.mem_filter.1 hmin_mem).2
    have hmax_le : |α₀ + (tmax : ℝ) * θ - (k : ℝ)| ≤ γ := (Finset.mem_filter.1 hmax_mem).2
    have hsub : F ⊆ Icc tmin tmax := fun t ht =>
      Finset.mem_Icc.2 ⟨Finset.min'_le F t ht, Finset.le_max' F t ht⟩
    have hcard_le : F.card ≤ tmax - tmin + 1 := by
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      omega
    have hle_mm : tmin ≤ tmax := Finset.min'_le F tmax hmax_mem
    have hdiff_real : ((tmax - tmin : ℕ) : ℝ) * θ ≤ 2 * γ := by
      rw [Nat.cast_sub hle_mm]
      have h1 : α₀ + (tmax : ℝ) * θ - (k : ℝ) ≤ γ := (abs_le.1 hmax_le).2
      have h2 : -γ ≤ α₀ + (tmin : ℝ) * θ - (k : ℝ) := (abs_le.1 hmin_le).1
      linarith
    have hdiff_div : ((tmax - tmin : ℕ) : ℝ) ≤ 2 * γ / θ := by
      rw [le_div_iff₀ hθ]; exact hdiff_real
    have hcast : (F.card : ℝ) ≤ ((tmax - tmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- **Monotone-step arc-crossing count** (core of D11 `eq:k2_bound` Bullet 2 & Bullet 3(i)):
for `1 ≤ L`, `0 < θ ≤ γ < 1/4`, and arbitrary `α₀ : ℝ`,
`#{1 ≤ t ≤ L : ‖α₀ + t * θ‖ ≤ γ} ≤ (L * θ + 3/2) * (2 * γ / θ + 1)`. -/
theorem monotone_step_count {L : ℕ} {α₀ θ γ : ℝ}
    (hL : 1 ≤ L) (hθ : 0 < θ) (hθγ : θ ≤ γ) (hγ : γ < 1 / 4) :
    (((Icc 1 L).filter (fun t : ℕ => distInt (α₀ + (t : ℝ) * θ) ≤ γ)).card : ℝ) ≤
      ((L : ℝ) * θ + 3 / 2) * (2 * γ / θ + 1) := by
  set S : Finset ℕ := (Icc 1 L).filter (fun t : ℕ => distInt (α₀ + (t : ℝ) * θ) ≤ γ)
  have hγ0 : 0 ≤ γ := by linarith
  by_cases hne : S.Nonempty
  · set K : Finset ℤ := S.image (fun t : ℕ => round (α₀ + (t : ℝ) * θ))
    have hKne : K.Nonempty := hne.image _
    set kmin : ℤ := K.min' hKne
    set kmax : ℤ := K.max' hKne
    obtain ⟨t₁, ht₁S, hk₁⟩ := Finset.mem_image.1 (Finset.min'_mem K hKne)
    obtain ⟨t₂, ht₂S, hk₂⟩ := Finset.mem_image.1 (Finset.max'_mem K hKne)
    have ht₁I : t₁ ∈ Icc 1 L := (Finset.mem_filter.1 ht₁S).1
    have ht₂I : t₂ ∈ Icc 1 L := (Finset.mem_filter.1 ht₂S).1
    have ht₁d : |α₀ + (t₁ : ℝ) * θ - (kmin : ℝ)| ≤ γ := by
      change |α₀ + (t₁ : ℝ) * θ - ((K.min' hKne : ℤ) : ℝ)| ≤ γ
      rw [← hk₁]; exact (Finset.mem_filter.1 ht₁S).2
    have ht₂d : |α₀ + (t₂ : ℝ) * θ - (kmax : ℝ)| ≤ γ := by
      change |α₀ + (t₂ : ℝ) * θ - ((K.max' hKne : ℤ) : ℝ)| ≤ γ
      rw [← hk₂]; exact (Finset.mem_filter.1 ht₂S).2
    have ht₁_ge : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 ht₁I).1
    have ht₂_le : (t₂ : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 ht₂I).2
    have hk_diff : ((kmax - kmin : ℤ) : ℝ) ≤ (L : ℝ) * θ + 1 / 2 := by
      have h1 : (kmax : ℝ) ≤ α₀ + (t₂ : ℝ) * θ + γ := by linarith [(abs_le.1 ht₂d).1]
      have h2 : α₀ + (t₁ : ℝ) * θ - γ ≤ (kmin : ℝ) := by linarith [(abs_le.1 ht₁d).2]
      push_cast
      nlinarith
    have hk_sub : K ⊆ Icc kmin kmax := fun k hk =>
      Finset.mem_Icc.2 ⟨Finset.min'_le K k hk, Finset.le_max' K k hk⟩
    have hKcard_le : (K.card : ℝ) ≤ (L : ℝ) * θ + 3 / 2 := by
      have h1 : K.card ≤ (Icc kmin kmax).card := Finset.card_le_card hk_sub
      have h2 : (Icc kmin kmax).card = (kmax + 1 - kmin).toNat := Int.card_Icc kmin kmax
      have hle_k : kmin ≤ kmax := Finset.min'_le K kmax (Finset.max'_mem K hKne)
      have h3 : ((Icc kmin kmax).card : ℝ) = ((kmax - kmin : ℤ) : ℝ) + 1 := by
        rw [h2]
        have hpos : 0 ≤ kmax + 1 - kmin := by omega
        have hcast : ((kmax + 1 - kmin).toNat : ℤ) = kmax + 1 - kmin := Int.toNat_of_nonneg hpos
        have hcastR : (((kmax + 1 - kmin).toNat : ℕ) : ℝ) = ((kmax + 1 - kmin : ℤ) : ℝ) := by
          exact_mod_cast hcast
        rw [hcastR]; push_cast; ring
      have h1R : (K.card : ℝ) ≤ ((Icc kmin kmax).card : ℝ) := by exact_mod_cast h1
      linarith
    have hS_sub : S ⊆ K.biUnion (fun k => (Icc 1 L).filter (fun t : ℕ => |α₀ + (t : ℝ) * θ - (k : ℝ)| ≤ γ)) := by
      intro t ht
      rw [Finset.mem_biUnion]
      refine ⟨round (α₀ + (t : ℝ) * θ), Finset.mem_image_of_mem _ ht, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨(Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩
    have hScard : (S.card : ℝ) ≤ ∑ k ∈ K,
        (((Icc 1 L).filter (fun t : ℕ => |α₀ + (t : ℝ) * θ - (k : ℝ)| ≤ γ)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hS_sub).trans Finset.card_biUnion_le
    calc (S.card : ℝ)
        ≤ ∑ k ∈ K, (2 * γ / θ + 1) := hScard.trans (Finset.sum_le_sum fun k _ => monotone_fibre_card hθ hγ0 k)
      _ = (K.card : ℝ) * (2 * γ / θ + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((L : ℝ) * θ + 3 / 2) * (2 * γ / θ + 1) :=
          mul_le_mul_of_nonneg_right hKcard_le (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Simplified form of `monotone_step_count`:
`#{1 ≤ t ≤ L : ‖α₀ + t * θ‖ ≤ γ} ≤ (9/2) * L * γ * (1 + (L * θ)⁻¹)`. -/
theorem monotone_step_count_simple {L : ℕ} {α₀ θ γ : ℝ}
    (hL : 1 ≤ L) (hθ : 0 < θ) (hθγ : θ ≤ γ) (hγ : γ < 1 / 4) :
    (((Icc 1 L).filter (fun t : ℕ => distInt (α₀ + (t : ℝ) * θ) ≤ γ)).card : ℝ) ≤
      (9 / 2) * (L : ℝ) * γ * (1 + ((L : ℝ) * θ)⁻¹) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hstep := monotone_step_count (α₀ := α₀) hL hθ hθγ hγ
  have h1 : 2 * γ / θ + 1 ≤ 3 * γ / θ := by
    have : 1 ≤ γ / θ := (one_le_div hθ).2 hθγ
    rw [mul_div_assoc, mul_div_assoc]
    linarith
  have h2 : ((L : ℝ) * θ + 3 / 2) * (3 * γ / θ) ≤ (9 / 2) * (L : ℝ) * γ * (1 + ((L : ℝ) * θ)⁻¹) := by
    have hLθ : 0 < (L : ℝ) * θ := by positivity
    have hrew : ((L : ℝ) * θ + 3 / 2) * (3 * γ / θ) =
        3 * (L : ℝ) * γ + (9 / 2) * (γ / θ) := by field_simp; ring
    have hrew2 : (9 / 2) * (L : ℝ) * γ * (1 + ((L : ℝ) * θ)⁻¹) =
        (9 / 2) * (L : ℝ) * γ + (9 / 2) * (γ / θ) := by field_simp
    rw [hrew, hrew2]
    have hγ0 : 0 ≤ γ := by linarith
    nlinarith
  exact hstep.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2)

/-- **D11 Proposition `prop:k2_universal`, `eq:k2_bound` Bullet 2** (Quadrants A, B, C with
`M₁ > g^{3W} (q d₁ g₀)`, and Quadrant D monotone regime):
if `L * θ ≥ (1/4) * m' / R` (where `R = g^{0.25 ρ} ≥ 1`, `m' ≥ 1`), then
- for `m' ≥ R`: `#{1 ≤ t ≤ L : ‖α₀ + t * θ‖ ≤ γ} ≤ (45/2) * L * γ`;
- for `1 ≤ m' < R`: `#{1 ≤ t ≤ L : ‖α₀ + t * θ‖ ≤ γ} ≤ (45/2) * L * γ * R`. -/
theorem eq_k2_bound_bullet2 {L : ℕ} {α₀ θ γ m' R : ℝ}
    (hL : 1 ≤ L) (hθ : 0 < θ) (hθγ : θ ≤ γ) (hγ : γ < 1 / 4)
    (hm' : 1 ≤ m') (hR : 1 ≤ R) (harc : (1 / 4) * m' / R ≤ (L : ℝ) * θ) :
    (((Icc 1 L).filter (fun t : ℕ => distInt (α₀ + (t : ℝ) * θ) ≤ γ)).card : ℝ) ≤
      (45 / 2) * (L : ℝ) * γ * (if R ≤ m' then 1 else R) := by
  have hmain := monotone_step_count_simple (α₀ := α₀) hL hθ hθγ hγ
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hγ0 : 0 ≤ γ := by linarith
  have harc_pos : 0 < (1 / 4) * m' / R := by positivity
  have hinv : ((L : ℝ) * θ)⁻¹ ≤ 4 * R / m' := by
    have h1 := inv_anti₀ harc_pos harc
    have h2 : ((1 / 4) * m' / R)⁻¹ = 4 * R / m' := by field_simp
    linarith
  split_ifs with hcase
  · have hRm : 4 * R / m' ≤ 4 := by
      rw [mul_div_assoc]
      have : R / m' ≤ 1 := (div_le_one (by positivity)).2 hcase
      linarith
    have hfac : 1 + ((L : ℝ) * θ)⁻¹ ≤ 5 := by linarith
    calc (((Icc 1 L).filter (fun t : ℕ => distInt (α₀ + (t : ℝ) * θ) ≤ γ)).card : ℝ)
        ≤ (9 / 2) * (L : ℝ) * γ * (1 + ((L : ℝ) * θ)⁻¹) := hmain
      _ ≤ (9 / 2) * (L : ℝ) * γ * 5 := mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = (45 / 2) * (L : ℝ) * γ * 1 := by ring
  · have hRm : 4 * R / m' ≤ 4 * R := by
      rw [mul_div_assoc]
      have : R / m' ≤ R := div_le_self (by positivity) hm'
      linarith
    have hfac : 1 + ((L : ℝ) * θ)⁻¹ ≤ 5 * R := by linarith
    calc (((Icc 1 L).filter (fun t : ℕ => distInt (α₀ + (t : ℝ) * θ) ≤ γ)).card : ℝ)
        ≤ (9 / 2) * (L : ℝ) * γ * (1 + ((L : ℝ) * θ)⁻¹) := hmain
      _ ≤ (9 / 2) * (L : ℝ) * γ * (5 * R) := mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = (45 / 2) * (L : ℝ) * γ * R := by ring

/-! ## 3. Coprime residue-sweep bound (D11 `eq:k2_bound`, Bullet 3(ii), Quadrant D) -/

/-- Number of residue classes `r ∈ {0, ..., M - 1}` with `‖r / M‖ ≤ γ` is at most `2 * γ * M + 1`
for `M ≥ 1` and `0 ≤ γ < 1/2`. -/
lemma residue_arc_card {M : ℕ} {γ : ℝ} (hM : 1 ≤ M) (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) :
    (((range M).filter (fun r : ℕ => distInt ((r : ℝ) / (M : ℝ)) ≤ γ)).card : ℝ) ≤
      2 * γ * (M : ℝ) + 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set K : ℕ := ⌊γ * (M : ℝ)⌋₊
  have hK_le : (K : ℝ) ≤ γ * (M : ℝ) := Nat.floor_le (by positivity)
  set S : Finset ℕ := (range M).filter (fun r : ℕ => distInt ((r : ℝ) / (M : ℝ)) ≤ γ)
  have hsub : S ⊆ range (K + 1) ∪ Ico (M - K) M := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨hrM, hdist⟩ := hr
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    have hr0 : 0 ≤ (r : ℝ) / (M : ℝ) := by positivity
    have hr1 : (r : ℝ) / (M : ℝ) < 1 := (div_lt_one hMpos).2 (by exact_mod_cast hrM)
    set k : ℤ := round ((r : ℝ) / (M : ℝ))
    have hk_abs : |(r : ℝ) / (M : ℝ) - (k : ℝ)| ≤ γ := hdist
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith [(abs_le.1 hk_abs).2]
    have hk_lt : (k : ℝ) < (2 : ℝ) := by linarith [(abs_le.1 hk_abs).1]
    have hk_int : k = 0 ∨ k = 1 := by
      have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have h2 : k < (2 : ℤ) := by exact_mod_cast hk_lt
      omega
    rcases hk_int with hk0 | hk1
    · left
      rw [hk0, Int.cast_zero, sub_zero, abs_of_nonneg hr0, div_le_iff₀ hMpos] at hk_abs
      have : r ≤ K := Nat.le_floor hk_abs
      omega
    · right
      rw [hk1, Int.cast_one, abs_of_nonpos (by linarith)] at hk_abs
      have h1 : 1 - (r : ℝ) / (M : ℝ) ≤ γ := by linarith
      have h2 : ((M - r : ℕ) : ℝ) ≤ γ * (M : ℝ) := by
        rw [Nat.cast_sub hrM.le]
        have := mul_le_mul_of_nonneg_right h1 hMpos.le
        field_simp at this
        linarith
      have h3 : M - r ≤ K := Nat.le_floor h2
      omega
  have hcard : S.card ≤ (K + 1) + K := by
    calc S.card ≤ (range (K + 1) ∪ Ico (M - K) M).card := Finset.card_le_card hsub
      _ ≤ (range (K + 1)).card + (Ico (M - K) M).card := Finset.card_union_le _ _
      _ = (K + 1) + (M - (M - K)) := by rw [Finset.card_range, Nat.card_Ico]
      _ ≤ (K + 1) + K := by omega
  have hcardR : (S.card : ℝ) ≤ (((K + 1) + K : ℕ) : ℝ) := by exact_mod_cast hcard
  push_cast at hcardR
  linarith

/-- On any block of `M` consecutive integers `Icc (a + 1) (a + M)`, if `Int.gcd c M = 1`,
then `t ↦ ((c * t + a₀) % M).toNat` is injective into `range M`. -/
lemma coprime_block_injOn {M : ℕ} (hM : 1 ≤ M) (c a₀ : ℤ) (hcop : Int.gcd c (M : ℤ) = 1) (a : ℕ) :
    Set.InjOn (fun t : ℕ => ((c * (t : ℤ) + a₀) % (M : ℤ)).toNat) (Icc (a + 1) (a + M) : Set ℕ) := by
  intro t₁ ht₁ t₂ ht₂ heq
  rw [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
  dsimp only at heq
  have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hmod1 : 0 ≤ (c * (t₁ : ℤ) + a₀) % (M : ℤ) := Int.emod_nonneg _ hMpos.ne'
  have hmod2 : 0 ≤ (c * (t₂ : ℤ) + a₀) % (M : ℤ) := Int.emod_nonneg _ hMpos.ne'
  have heqZ : (c * (t₁ : ℤ) + a₀) % (M : ℤ) = (c * (t₂ : ℤ) + a₀) % (M : ℤ) := by
    have h1 : (((c * (t₁ : ℤ) + a₀) % (M : ℤ)).toNat : ℤ) = (c * (t₁ : ℤ) + a₀) % (M : ℤ) :=
      Int.toNat_of_nonneg hmod1
    have h2 : (((c * (t₂ : ℤ) + a₀) % (M : ℤ)).toNat : ℤ) = (c * (t₂ : ℤ) + a₀) % (M : ℤ) :=
      Int.toNat_of_nonneg hmod2
    rw [← h1, ← h2, heq]
  have hdvd : (M : ℤ) ∣ c * ((t₁ : ℤ) - (t₂ : ℤ)) := by
    have hme : Int.ModEq (M : ℤ) (c * (t₂ : ℤ) + a₀) (c * (t₁ : ℤ) + a₀) := heqZ.symm
    have hsub := Int.modEq_iff_dvd.1 hme
    have : c * (t₁ : ℤ) + a₀ - (c * (t₂ : ℤ) + a₀) = c * ((t₁ : ℤ) - (t₂ : ℤ)) := by ring
    rwa [this] at hsub
  have hdvd_diff : (M : ℤ) ∣ (t₁ : ℤ) - (t₂ : ℤ) := by
    have hcop' : IsCoprime (M : ℤ) c := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hcop
    exact hcop'.dvd_of_dvd_mul_left hdvd
  obtain ⟨q, hq⟩ := hdvd_diff
  have hlt1 : -((M : ℤ)) < (t₁ : ℤ) - (t₂ : ℤ) := by omega
  have hlt2 : (t₁ : ℤ) - (t₂ : ℤ) < (M : ℤ) := by omega
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  omega

/-- **D11 Proposition `prop:k2_universal`, `eq:k2_bound` Bullet 3(ii) (Quadrant D, coprime
residue-sweep regime)**:
if `gcd(c, M) = 1`, `M ≥ 1`, `L ≥ 1`, `0 ≤ γ < 1/2`, then
`#{1 ≤ t ≤ L : ‖(c * t + a₀) / M‖ ≤ γ} ≤ (L / M + 1) * (2 * γ * M + 1)`. -/
theorem coprime_residue_sweep_count {L M : ℕ} {c a₀ : ℤ} {γ : ℝ}
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hcop : Int.gcd c (M : ℤ) = 1) (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) :
    (((Icc 1 L).filter (fun t : ℕ => distInt (((c * (t : ℤ) + a₀ : ℤ) : ℝ) / (M : ℝ)) ≤ γ)).card : ℝ) ≤
      ((L : ℝ) / (M : ℝ) + 1) * (2 * γ * (M : ℝ) + 1) := by
  have hMposZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set S : Finset ℕ := (Icc 1 L).filter (fun t : ℕ => distInt (((c * (t : ℤ) + a₀ : ℤ) : ℝ) / (M : ℝ)) ≤ γ)
  set Q : ℕ := L / M + 1
  have hcover : S ⊆ (range Q).biUnion (fun q =>
      (Icc (q * M + 1) (q * M + M)).filter (fun t : ℕ =>
        distInt (((c * (t : ℤ) + a₀ : ℤ) : ℝ) / (M : ℝ)) ≤ γ)) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    rw [Finset.mem_biUnion]
    refine ⟨(t - 1) / M, ?_, ?_⟩
    · rw [Finset.mem_range]
      have : (t - 1) / M ≤ L / M := Nat.div_le_div_right (by omega)
      omega
    · rw [Finset.mem_filter, Finset.mem_Icc]
      have hdiv : ((t - 1) / M) * M + (t - 1) % M = t - 1 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (t - 1) M
      have hmod := Nat.mod_lt (t - 1) hM
      refine ⟨⟨by omega, by omega⟩, ht.2⟩
  set Rarc : Finset ℕ := (range M).filter (fun r : ℕ => distInt ((r : ℝ) / (M : ℝ)) ≤ γ)
  have hblk : ∀ q : ℕ,
      ((Icc (q * M + 1) (q * M + M)).filter (fun t : ℕ =>
        distInt (((c * (t : ℤ) + a₀ : ℤ) : ℝ) / (M : ℝ)) ≤ γ)).card ≤ Rarc.card := by
    intro q
    refine Finset.card_le_card_of_injOn (fun t : ℕ => ((c * (t : ℤ) + a₀) % (M : ℤ)).toNat) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht ⊢
      dsimp only
      rw [Finset.mem_range]
      have hnn : 0 ≤ (c * (t : ℤ) + a₀) % (M : ℤ) := Int.emod_nonneg _ hMposZ.ne'
      have hlt : (c * (t : ℤ) + a₀) % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ hMposZ
      have hcastZ : (((c * (t : ℤ) + a₀) % (M : ℤ)).toNat : ℤ) = (c * (t : ℤ) + a₀) % (M : ℤ) :=
        Int.toNat_of_nonneg hnn
      have hcastR : ((((c * (t : ℤ) + a₀) % (M : ℤ)).toNat : ℕ) : ℝ) =
          (((c * (t : ℤ) + a₀) % (M : ℤ) : ℤ) : ℝ) := by exact_mod_cast hcastZ
      refine ⟨by omega, ?_⟩
      rw [hcastR, ← distInt_mod_eq (c * (t : ℤ) + a₀) M hM]
      exact ht.2
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
      exact coprime_block_injOn hM c a₀ hcop (q * M) (Finset.mem_coe.2 ht₁.1) (Finset.mem_coe.2 ht₂.1) heq
  have hScard : S.card ≤ Q * Rarc.card := by
    calc S.card
        ≤ ∑ q ∈ range Q, ((Icc (q * M + 1) (q * M + M)).filter (fun t : ℕ =>
            distInt (((c * (t : ℤ) + a₀ : ℤ) : ℝ) / (M : ℝ)) ≤ γ)).card :=
          (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ range Q, Rarc.card := Finset.sum_le_sum fun q _ => hblk q
      _ = Q * Rarc.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hQR : (Q : ℝ) ≤ (L : ℝ) / (M : ℝ) + 1 := by
    have hdiv : ((L / M : ℕ) : ℝ) ≤ (L : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hMposR]
      exact_mod_cast Nat.div_mul_le_self L M
    have : (Q : ℝ) = ((L / M : ℕ) : ℝ) + 1 := by simp only [Q]; push_cast; rfl
    linarith
  have hScardR : (S.card : ℝ) ≤ (Q : ℝ) * (Rarc.card : ℝ) := by exact_mod_cast hScard
  calc (S.card : ℝ)
      ≤ (Q : ℝ) * (Rarc.card : ℝ) := hScardR
    _ ≤ ((L : ℝ) / (M : ℝ) + 1) * (2 * γ * (M : ℝ) + 1) :=
        mul_le_mul hQR (residue_arc_card hM hγ0 hγ) (by positivity) (by positivity)

/-- **D11 `eq:k2_bound` Bullet 3(ii), factored form**:
under the paper's Quadrant D hypotheses `L / M ≥ 1` and `γ * M ≥ 1`,
`#{1 ≤ t ≤ L : ‖(c * t + a₀) / M‖ ≤ γ} ≤ 2 * L * γ * (1 + M / L) * (1 + 1 / (2 * γ * M)) ≤ 6 * L * γ`. -/
theorem eq_k2_bound_quadD_coprime {L M : ℕ} {c a₀ : ℤ} {γ : ℝ}
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hcop : Int.gcd c (M : ℤ) = 1)
    (hγ0 : 0 < γ) (hγ : γ < 1 / 2) (hLM : (M : ℝ) ≤ (L : ℝ)) (hγM : 1 ≤ γ * (M : ℝ)) :
    (((Icc 1 L).filter (fun t : ℕ => distInt (((c * (t : ℤ) + a₀ : ℤ) : ℝ) / (M : ℝ)) ≤ γ)).card : ℝ) ≤
      6 * (L : ℝ) * γ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hmain := coprime_residue_sweep_count (a₀ := a₀) hL hM hcop hγ0.le hγ
  have hfac : ((L : ℝ) / (M : ℝ) + 1) * (2 * γ * (M : ℝ) + 1) =
      2 * (L : ℝ) * γ * (1 + (M : ℝ) / (L : ℝ)) * (1 + 1 / (2 * γ * (M : ℝ))) := by
    field_simp
  have h1 : 1 + (M : ℝ) / (L : ℝ) ≤ 2 := by
    have : (M : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hLpos).2 hLM
    linarith
  have h2 : 1 + 1 / (2 * γ * (M : ℝ)) ≤ 3 / 2 := by
    have : 1 / (2 * γ * (M : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  rw [hfac] at hmain
  calc (((Icc 1 L).filter (fun t : ℕ => distInt (((c * (t : ℤ) + a₀ : ℤ) : ℝ) / (M : ℝ)) ≤ γ)).card : ℝ)
      ≤ 2 * (L : ℝ) * γ * (1 + (M : ℝ) / (L : ℝ)) * (1 + 1 / (2 * γ * (M : ℝ))) := hmain
    _ ≤ 2 * (L : ℝ) * γ * 2 * (3 / 2) := by
        have ha : 2 * (L : ℝ) * γ * (1 + (M : ℝ) / (L : ℝ)) ≤ 2 * (L : ℝ) * γ * 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        exact mul_le_mul ha h2 (by positivity) (by positivity)
    _ = 6 * (L : ℝ) * γ := by ring

end DigitSums.D11K2Bound

#print axioms DigitSums.D11K2Bound.monotone_step_count
#print axioms DigitSums.D11K2Bound.monotone_step_count_simple
#print axioms DigitSums.D11K2Bound.eq_k2_bound_bullet2
#print axioms DigitSums.D11K2Bound.coprime_residue_sweep_count
#print axioms DigitSums.D11K2Bound.eq_k2_bound_quadD_coprime
