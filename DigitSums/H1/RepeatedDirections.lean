import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.P2Subpower

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace RepeatedDirectionsAux

lemma bdd_of_supp (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ)
    (h : ∀ y, (y < a ∨ b < y) → f y = 0) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |f y| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
  by_cases hy : y ∈ Set.Icc a b
  · have := hC y hy
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have h' : y < a ∨ b < y := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
      exact hy
    rw [h y h']
    simp

lemma tsum_norm_le_sum {α : Type*} (f : α → ℂ) (s : Finset α) (hs : ∀ x ∉ s, f x = 0)
    (g : α → ℝ) (hg : ∀ x ∈ s, ‖f x‖ ≤ g x) : ‖∑' x, f x‖ ≤ ∑ x ∈ s, g x := by
  rw [tsum_eq_sum hs]
  exact (norm_sum_le _ _).trans (sum_le_sum hg)

lemma tsum_norm_le_card {α : Type*} (f : α → ℂ) (s : Finset α) (hs : ∀ x ∉ s, f x = 0)
    (K : ℝ) (hK : ∀ x ∈ s, ‖f x‖ ≤ K) : ‖∑' x, f x‖ ≤ (s.card : ℝ) * K := by
  have := tsum_norm_le_sum f s hs (fun _ => K) hK
  simpa [sum_const, nsmul_eq_mul] using this

lemma toNat_floor_le (x : ℝ) : ((⌊x⌋.toNat : ℕ) : ℝ) ≤ |x| := by
  by_cases h : 0 ≤ ⌊x⌋
  · have h1 : ((⌊x⌋.toNat : ℕ) : ℝ) = ((⌊x⌋ : ℤ) : ℝ) := by
      have : ((⌊x⌋.toNat : ℕ) : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg h
      exact_mod_cast this
    rw [h1]
    exact (Int.floor_le x).trans (le_abs_self x)
  · have : ⌊x⌋.toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    rw [this]
    simp

lemma supp_of_ne (ψ : ℝ → ℝ) (a b : ℝ) (ha : 0 < a)
    (hsupp : ∀ y, (y < a ∨ b < y) → ψ y = 0) (A W Kp N ω : ℝ) (hW : 0 < W) (l w : ℤ)
    (hne : Spec.Ll ψ A W Kp N ω l w ≠ 0) :
    1 ≤ w ∧ (w : ℝ) ≤ b * W ∧ 1 ≤ w + l ∧ ((w + l : ℤ) : ℝ) ≤ b * W := by
  unfold Spec.Ll at hne
  have h1 : ψ (((w + l : ℤ) : ℝ) / W) ≠ 0 := fun h => hne (by rw [h]; simp)
  have h2 : ψ (((w : ℤ) : ℝ) / W) ≠ 0 := fun h => hne (by rw [h]; simp)
  have k1 : ¬ ((((w + l : ℤ) : ℝ) / W) < a ∨ b < ((w + l : ℤ) : ℝ) / W) :=
    fun hc => h1 (hsupp _ hc)
  have k2 : ¬ ((((w : ℤ) : ℝ) / W) < a ∨ b < ((w : ℤ) : ℝ) / W) :=
    fun hc => h2 (hsupp _ hc)
  push_neg at k1 k2
  rw [le_div_iff₀ hW, div_le_iff₀ hW] at k1 k2
  have p1 : (0 : ℝ) < ((w : ℤ) : ℝ) := lt_of_lt_of_le (by positivity) k2.1
  have p2 : (0 : ℝ) < ((w + l : ℤ) : ℝ) := lt_of_lt_of_le (by positivity) k1.1
  have q1 : (0 : ℤ) < w := by exact_mod_cast p1
  have q2 : (0 : ℤ) < w + l := by exact_mod_cast p2
  exact ⟨by omega, k2.2, by omega, k1.2⟩

lemma abs_l_le (b W : ℝ) (l w : ℤ) (h : 1 ≤ w ∧ (w : ℝ) ≤ b * W ∧ 1 ≤ w + l ∧
    ((w + l : ℤ) : ℝ) ≤ b * W) : |(l : ℝ)| ≤ b * W := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have r1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast h1
  have r3 : (1 : ℝ) ≤ ((w + l : ℤ) : ℝ) := by exact_mod_cast h3
  push_cast at h4 r3
  rw [abs_le]
  constructor <;> linarith

lemma L_norm_le (ψ : ℝ → ℝ) (a b : ℝ) (ha : 0 < a)
    (hsupp : ∀ y, (y < a ∨ b < y) → ψ y = 0) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ y, |ψ y| ≤ M)
    (ε1 C : ℝ)
    (hC : ∀ (X A Kp N ω : ℝ), 2 ≤ X → 0 < A → A ≤ X → ∀ l w : ℤ, l ≠ 0 → 1 ≤ w → 1 ≤ w + l →
      (|l| : ℝ) ≤ X → (w : ℝ) ≤ X → ‖Spec.Pl A Kp N ω l w‖ ≤ C * X ^ ε1)
    (X A W Kp N ω : ℝ) (hX : 2 ≤ X) (hA : 0 < A) (hAX : A ≤ X) (hW : 1 ≤ W)
    (hbW : b * W ≤ X) (l w : ℤ) (hl : l ≠ 0) :
    ‖Spec.Ll ψ A W Kp N ω l w‖ ≤ M * M * (|C| * X ^ ε1) := by
  have hX0 : 0 < X := by linarith
  by_cases hne : Spec.Ll ψ A W Kp N ω l w = 0
  · rw [hne, norm_zero]; positivity
  have hs := supp_of_ne ψ a b ha hsupp A W Kp N ω (by linarith) l w hne
  have habs := abs_l_le b W l w hs
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hP := hC X A Kp N ω hX hA hAX l w hl h1 h3 (by
    have : |(l : ℝ)| = ((|l| : ℤ) : ℝ) := by push_cast; rfl
    linarith) (by linarith)
  have hP' : ‖Spec.Pl A Kp N ω l w‖ ≤ |C| * X ^ ε1 :=
    hP.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  unfold Spec.Ll
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have e1 := hM (((w + l : ℤ) : ℝ) / W)
  have e2 := hM (((w : ℤ) : ℝ) / W)
  have : 0 ≤ ‖Spec.Pl A Kp N ω l w‖ := norm_nonneg _
  calc |ψ (((w + l : ℤ) : ℝ) / W)| * |ψ (((w : ℤ) : ℝ) / W)| * ‖Spec.Pl A Kp N ω l w‖
      ≤ M * M * ‖Spec.Pl A Kp N ω l w‖ := by gcongr
    _ ≤ M * M * (|C| * X ^ ε1) := by gcongr

lemma wsum_bound (ψ : ℝ → ℝ) (a b : ℝ) (ha : 0 < a)
    (hsupp : ∀ y, (y < a ∨ b < y) → ψ y = 0) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ y, |ψ y| ≤ M)
    (ε1 C : ℝ)
    (hC : ∀ (X A Kp N ω : ℝ), 2 ≤ X → 0 < A → A ≤ X → ∀ l w : ℤ, l ≠ 0 → 1 ≤ w → 1 ≤ w + l →
      (|l| : ℝ) ≤ X → (w : ℝ) ≤ X → ‖Spec.Pl A Kp N ω l w‖ ≤ C * X ^ ε1)
    (X A W Kp N ω : ℝ) (hX : 2 ≤ X) (hA : 0 < A) (hAX : A ≤ X) (hW : 1 ≤ W)
    (hbW : b * W ≤ X) (l j : ℤ) (hl : l ≠ 0) :
    ‖∑' w : ℤ, Spec.Ll ψ A W Kp N ω l w *
        (starRingEnd ℂ) (Spec.Ll ψ A W Kp N ω l (w + j))‖
      ≤ |b| * W * ((M * M * (|C| * X ^ ε1)) * (M * M * (|C| * X ^ ε1))) := by
  have hX0 : 0 < X := by linarith
  set K := M * M * (|C| * X ^ ε1) with hK
  have hK0 : 0 ≤ K := by positivity
  have key := tsum_norm_le_card (fun w : ℤ => Spec.Ll ψ A W Kp N ω l w *
        (starRingEnd ℂ) (Spec.Ll ψ A W Kp N ω l (w + j))) (Finset.Icc 1 ⌊b * W⌋) (by
      intro w hw
      have : Spec.Ll ψ A W Kp N ω l w = 0 := by
        by_contra hne
        obtain ⟨h1, h2, -, -⟩ := supp_of_ne ψ a b ha hsupp A W Kp N ω (by linarith) l w hne
        exact hw (Finset.mem_Icc.mpr ⟨h1, Int.le_floor.mpr h2⟩)
      simp [this]) (K * K) (by
      intro w _
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (L_norm_le ψ a b ha hsupp M hM0 hM ε1 C hC X A W Kp N ω hX hA hAX hW
          hbW l w hl)
        (L_norm_le ψ a b ha hsupp M hM0 hM ε1 C hC X A W Kp N ω hX hA hAX hW hbW l (w + j) hl)
        (norm_nonneg _) hK0)
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [Int.card_Icc, add_sub_cancel_right]
  have := toNat_floor_le (b * W)
  rwa [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < W)] at this

end RepeatedDirectionsAux

open RepeatedDirectionsAux in
theorem fixed_direction_bound (ψ Φ : ℝ → ℝ) (hψ : Spec.AdmPsi ψ) (hΦ : Spec.AdmPhi Φ)
    (a b : ℝ) (ha : 0 < a) (hsupp : ∀ y, (y < a ∨ b < y) → ψ y = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (X A W Kp N ω Q : ℝ) (h i : ℤ), 2 ≤ X → 0 < A → A ≤ X → 1 ≤ W → b * W ≤ X →
      1 ≤ Q → h ≠ 0 →
      ‖∑' q : ℕ, if 1 ≤ q then (Φ (q / Q) : ℂ) *
          ∑' w : ℤ, Spec.Ll ψ A W Kp N ω (q * h) w *
            (starRingEnd ℂ) (Spec.Ll ψ A W Kp N ω (q * h) (w + i * q)) else 0‖
        ≤ C * X ^ ε * Q * W := by
  obtain ⟨Mψ, hMψ0, hMψ⟩ := bdd_of_supp ψ ((hψ.1 0).continuous) a b hsupp
  obtain ⟨MΦ, hMΦ0, hMΦ⟩ := bdd_of_supp Φ ((hΦ.1 0).continuous) (1 / 2) 3 hΦ.2.2.1
  obtain ⟨C, hC⟩ := Pl_subpower (ε / 2) (by positivity)
  refine ⟨3 * MΦ * |b| * (Mψ * Mψ * |C|) ^ 2, ?_⟩
  intro X A W Kp N ω Q h i hX hA hAX hW hbW hQ hh
  have hX0 : 0 < X := by linarith
  have hQ0 : 0 < Q := by linarith
  set K := Mψ * Mψ * (|C| * X ^ (ε / 2)) with hK
  have hKK : K * K = (Mψ * Mψ * |C|) ^ 2 * X ^ ε := by
    rw [hK, show X ^ ε = X ^ (ε / 2) * X ^ (ε / 2) by rw [← Real.rpow_add hX0, add_halves]]
    ring
  have key := tsum_norm_le_card (fun q : ℕ => if 1 ≤ q then (Φ (q / Q) : ℂ) *
          ∑' w : ℤ, Spec.Ll ψ A W Kp N ω (q * h) w *
            (starRingEnd ℂ) (Spec.Ll ψ A W Kp N ω (q * h) (w + i * q)) else 0)
    (Finset.Icc 1 ⌊3 * Q⌋₊) (by
      intro q hq
      by_cases h1 : 1 ≤ q
      · rw [if_pos h1]
        have hq3 : ⌊3 * Q⌋₊ < q := by
          by_contra hc
          exact hq (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
        have : 3 * Q < (q : ℝ) := (Nat.floor_lt (by positivity)).mp hq3
        have : 3 < (q : ℝ) / Q := by rw [lt_div_iff₀ hQ0]; linarith
        rw [hΦ.2.2.1 _ (Or.inr this)]
        simp
      · rw [if_neg h1]) (MΦ * (|b| * W * (K * K))) (by
      intro q hq
      have h1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      simp only [if_pos h1]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hl : ((q : ℤ) * h) ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : q ≠ 0)) hh
      have := wsum_bound ψ a b ha hsupp Mψ hMψ0 hMψ (ε / 2) C hC X A W Kp N ω hX hA hAX hW hbW
        ((q : ℤ) * h) (i * q) hl
      exact mul_le_mul (hMΦ _) this (norm_nonneg _) hMΦ0)
  refine key.trans ?_
  have hcard : ((Finset.Icc 1 ⌊3 * Q⌋₊).card : ℝ) ≤ 3 * Q := by
    rw [Nat.card_Icc, add_tsub_cancel_right]
    exact Nat.floor_le (by positivity)
  have hT : 0 ≤ MΦ * (|b| * W * (K * K)) := by positivity
  calc ((Finset.Icc 1 ⌊3 * Q⌋₊).card : ℝ) * (MΦ * (|b| * W * (K * K)))
      ≤ 3 * Q * (MΦ * (|b| * W * (K * K))) := mul_le_mul_of_nonneg_right hcard hT
    _ = 3 * MΦ * |b| * (Mψ * Mψ * |C|) ^ 2 * X ^ ε * Q * W := by rw [hKK]; ring

open RepeatedDirectionsAux in
theorem repeated_directions_bound (ψ Φ : ℝ → ℝ) (hψ : Spec.AdmPsi ψ) (hΦ : Spec.AdmPhi Φ)
    (a b : ℝ) (ha : 0 < a) (hsupp : ∀ y, (y < a ∨ b < y) → ψ y = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (X A W Kp N ω Q : ℝ), 2 ≤ X → 0 < A → A ≤ X → 1 ≤ W → b * W ≤ X →
      1 ≤ Q → Q ≤ X →
      ‖∑' q : ℕ, if 1 ≤ q then (Φ (q / Q) : ℂ) *
          ∑' h : ℤ, if h ≠ 0 then
            ∑ i ∈ ({0, h, -h} : Finset ℤ),
              ∑' w : ℤ, Spec.Ll ψ A W Kp N ω (q * h) w *
                (starRingEnd ℂ) (Spec.Ll ψ A W Kp N ω (q * h) (w + i * q))
          else 0
        else 0‖
        ≤ C * X ^ ε * W ^ 2 := by
  obtain ⟨Mψ, hMψ0, hMψ⟩ := bdd_of_supp ψ ((hψ.1 0).continuous) a b hsupp
  obtain ⟨MΦ, hMΦ0, hMΦ⟩ := bdd_of_supp Φ ((hΦ.1 0).continuous) (1 / 2) 3 hΦ.2.2.1
  set δ : ℝ := ε / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C, hC⟩ := Pl_subpower δ hδ0
  refine ⟨6 * MΦ * |b| ^ 2 * (Mψ * Mψ * |C|) ^ 2 * (1 + 3 ^ δ / δ), ?_⟩
  intro X A W Kp N ω Q hX hA hAX hW hbW hQ hQX
  have hX0 : 0 < X := by linarith
  have hQ0 : 0 < Q := by linarith
  have hW0 : 0 < W := by linarith
  set K := Mψ * Mψ * (|C| * X ^ δ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hXε : X ^ ε = X ^ δ * X ^ δ * X ^ δ := by
    rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]
    congr 1
    rw [hδ]; ring
  -- bound for each (q, h)
  have hterm : ∀ q : ℕ, 1 ≤ q → ∀ h : ℤ,
      ‖(if h ≠ 0 then
            ∑ i ∈ ({0, h, -h} : Finset ℤ),
              ∑' w : ℤ, Spec.Ll ψ A W Kp N ω (q * h) w *
                (starRingEnd ℂ) (Spec.Ll ψ A W Kp N ω (q * h) (w + i * q))
          else 0)‖ ≤ 3 * (|b| * W * (K * K)) := by
    intro q hq h
    by_cases hh : h ≠ 0
    · rw [if_pos hh]
      have hl : ((q : ℤ) * h) ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : q ≠ 0)) hh
      refine (norm_sum_le _ _).trans ?_
      have hc : (({0, h, -h} : Finset ℤ).card : ℝ) ≤ 3 := by
        have : ({0, h, -h} : Finset ℤ).card ≤ 3 := by
          refine (card_insert_le _ _).trans ?_
          have := card_insert_le h ({-h} : Finset ℤ)
          simp only [card_singleton] at this
          omega
        exact_mod_cast this
      calc ∑ i ∈ ({0, h, -h} : Finset ℤ), ‖∑' w : ℤ, Spec.Ll ψ A W Kp N ω (q * h) w *
                (starRingEnd ℂ) (Spec.Ll ψ A W Kp N ω (q * h) (w + i * q))‖
          ≤ ∑ i ∈ ({0, h, -h} : Finset ℤ), |b| * W * (K * K) := by
            apply sum_le_sum
            intro i _
            exact wsum_bound ψ a b ha hsupp Mψ hMψ0 hMψ δ C hC X A W Kp N ω hX hA hAX hW hbW
              ((q : ℤ) * h) (i * q) hl
        _ = (({0, h, -h} : Finset ℤ).card : ℝ) * (|b| * W * (K * K)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ 3 * (|b| * W * (K * K)) := mul_le_mul_of_nonneg_right hc (by positivity)
    · rw [if_neg hh, norm_zero]; positivity
  -- support in h
  have hsuppH : ∀ q : ℕ, 1 ≤ q → ∀ h : ℤ,
      h ∉ (Finset.Icc 1 ⌊b * W / q⌋ ∪ (Finset.Icc 1 ⌊b * W / q⌋).image (fun t : ℤ => -t)) →
      (if h ≠ 0 then
            ∑ i ∈ ({0, h, -h} : Finset ℤ),
              ∑' w : ℤ, Spec.Ll ψ A W Kp N ω (q * h) w *
                (starRingEnd ℂ) (Spec.Ll ψ A W Kp N ω (q * h) (w + i * q))
          else (0 : ℂ)) = 0 := by
    intro q hq h hmem
    by_cases hh : h ≠ 0
    · rw [if_pos hh]
      have hz : ∀ w : ℤ, Spec.Ll ψ A W Kp N ω (q * h) w = 0 := by
        intro w
        by_contra hne
        have hs := supp_of_ne ψ a b ha hsupp A W Kp N ω hW0 _ w hne
        have habs := abs_l_le b W _ w hs
        have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
        have e1 : |(((q : ℤ) * h : ℤ) : ℝ)| = (q : ℝ) * |(h : ℝ)| := by
          push_cast; rw [abs_mul, Nat.abs_cast]
        rw [e1] at habs
        have hle : |(h : ℝ)| ≤ b * W / q := by
          rw [le_div_iff₀ hq0]; linarith
        have h1 : h ≤ ⌊b * W / q⌋ := Int.le_floor.mpr ((le_abs_self _).trans hle)
        have h2 : -h ≤ ⌊b * W / q⌋ := Int.le_floor.mpr (by push_cast; exact (neg_le_abs _).trans hle)
        apply hmem
        rcases lt_or_gt_of_ne hh with hneg | hpos
        · apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨-h, Finset.mem_Icc.mpr ⟨by omega, h2⟩, by simp⟩
        · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, h1⟩)
      simp [hz]
    · rw [if_neg hh]
  have hcardH : ∀ q : ℕ, 1 ≤ q →
      (((Finset.Icc 1 ⌊b * W / q⌋ ∪ (Finset.Icc 1 ⌊b * W / q⌋).image (fun t : ℤ => -t)).card
        : ℕ) : ℝ) ≤ 2 * (|b| * W / q) := by
    intro q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have c1 := card_union_le (Finset.Icc 1 ⌊b * W / q⌋)
      ((Finset.Icc 1 ⌊b * W / q⌋).image (fun t : ℤ => -t))
    have c2 := card_image_le (s := Finset.Icc 1 ⌊b * W / q⌋) (f := fun t : ℤ => -t)
    have c3 : (((Finset.Icc 1 ⌊b * W / q⌋).card : ℕ) : ℝ) ≤ |b| * W / q := by
      rw [Int.card_Icc, add_sub_cancel_right]
      have := toNat_floor_le (b * W / q)
      rwa [abs_div, abs_mul, abs_of_pos hW0, abs_of_pos hq0] at this
    have : ((Finset.Icc 1 ⌊b * W / q⌋ ∪ (Finset.Icc 1 ⌊b * W / q⌋).image
        (fun t : ℤ => -t)).card : ℝ) ≤ 2 * ((Finset.Icc 1 ⌊b * W / q⌋).card : ℝ) := by
      have : (Finset.Icc 1 ⌊b * W / q⌋ ∪ (Finset.Icc 1 ⌊b * W / q⌋).image
        (fun t : ℤ => -t)).card ≤ 2 * (Finset.Icc 1 ⌊b * W / q⌋).card := by omega
      exact_mod_cast this
    linarith
  set D := MΦ * (2 * |b| * W) * (3 * (|b| * W * (K * K))) with hD
  have hD0 : 0 ≤ D := by positivity
  have key := tsum_norm_le_sum (fun q : ℕ => if 1 ≤ q then (Φ (q / Q) : ℂ) *
          ∑' h : ℤ, if h ≠ 0 then
            ∑ i ∈ ({0, h, -h} : Finset ℤ),
              ∑' w : ℤ, Spec.Ll ψ A W Kp N ω (q * h) w *
                (starRingEnd ℂ) (Spec.Ll ψ A W Kp N ω (q * h) (w + i * q))
          else 0
        else 0)
    (Finset.Icc 1 ⌊3 * Q⌋₊) (by
      intro q hq
      by_cases h1 : 1 ≤ q
      · rw [if_pos h1]
        have hq3 : ⌊3 * Q⌋₊ < q := by
          by_contra hc
          exact hq (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
        have : 3 * Q < (q : ℝ) := (Nat.floor_lt (by positivity)).mp hq3
        have : 3 < (q : ℝ) / Q := by rw [lt_div_iff₀ hQ0]; linarith
        rw [hΦ.2.2.1 _ (Or.inr this)]
        simp
      · rw [if_neg h1]) (fun q : ℕ => D * (1 / (q : ℝ))) (by
      intro q hq
      have h1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      simp only [if_pos h1]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hin := tsum_norm_le_card _ _ (hsuppH q h1) _ (fun h _ => hterm q h1 h)
      have hin2 : ‖∑' h : ℤ, (if h ≠ 0 then
            ∑ i ∈ ({0, h, -h} : Finset ℤ),
              ∑' w : ℤ, Spec.Ll ψ A W Kp N ω (q * h) w *
                (starRingEnd ℂ) (Spec.Ll ψ A W Kp N ω (q * h) (w + i * q))
          else 0)‖ ≤ 2 * (|b| * W / q) * (3 * (|b| * W * (K * K))) :=
        hin.trans (mul_le_mul_of_nonneg_right (hcardH q h1) (by positivity))
      calc |Φ (q / Q)| * _ ≤ MΦ * (2 * (|b| * W / q) * (3 * (|b| * W * (K * K)))) :=
            mul_le_mul (hMΦ _) hin2 (norm_nonneg _) hMΦ0
        _ = D * (1 / (q : ℝ)) := by rw [hD]; field_simp)
  refine key.trans ?_
  rw [← mul_sum]
  have hharm := P2SubpowerAux.harm_le ⌊3 * Q⌋₊
  have hn0 : (0 : ℝ) ≤ (⌊3 * Q⌋₊ : ℝ) := by positivity
  have hn : (⌊3 * Q⌋₊ : ℝ) ≤ 3 * X := (Nat.floor_le (by positivity)).trans (by linarith)
  have hlog : Real.log (⌊3 * Q⌋₊ : ℝ) ≤ 3 ^ δ / δ * X ^ δ := by
    refine (Real.log_le_rpow_div hn0 hδ0).trans ?_
    have := Real.rpow_le_rpow hn0 hn hδ0.le
    rw [Real.mul_rpow (by norm_num) hX0.le] at this
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right this hδ0.le
  have hone : 1 ≤ X ^ δ := Real.one_le_rpow (by linarith) hδ0.le
  have htot : ∑ v ∈ Finset.Icc 1 ⌊3 * Q⌋₊, (1 : ℝ) / (v : ℝ) ≤ (1 + 3 ^ δ / δ) * X ^ δ := by
    nlinarith
  calc D * ∑ v ∈ Finset.Icc 1 ⌊3 * Q⌋₊, (1 : ℝ) / (v : ℝ) ≤ D * ((1 + 3 ^ δ / δ) * X ^ δ) :=
        mul_le_mul_of_nonneg_left htot hD0
    _ = 6 * MΦ * |b| ^ 2 * (Mψ * Mψ * |C|) ^ 2 * (1 + 3 ^ δ / δ) * X ^ ε * W ^ 2 := by
        rw [hXε, hD, hK]; ring

end DigitSums.H1
