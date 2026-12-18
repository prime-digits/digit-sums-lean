import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.RepeatedDirections
import DigitSums.H1.P2Subpower

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace MsumTrivialAux

open RepeatedDirectionsAux

/-- the symmetric window `{1..⌊x⌋} ∪ {-⌊x⌋..-1}` -/
def S (x : ℝ) : Finset ℤ := Finset.Icc 1 ⌊x⌋ ∪ (Finset.Icc 1 ⌊x⌋).image (fun t : ℤ => -t)

lemma mem_S (x : ℝ) (i : ℤ) (hi : i ≠ 0) (h : |(i : ℝ)| ≤ x) : i ∈ S x := by
  have h1 : i ≤ ⌊x⌋ := Int.le_floor.mpr ((le_abs_self _).trans h)
  have h2 : -i ≤ ⌊x⌋ := Int.le_floor.mpr (by push_cast; exact (neg_le_abs _).trans h)
  unfold S
  rcases lt_or_gt_of_ne hi with hneg | hpos
  · apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨-i, Finset.mem_Icc.mpr ⟨by omega, h2⟩, by simp⟩
  · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, h1⟩)

lemma card_S (x : ℝ) : (((S x).card : ℕ) : ℝ) ≤ 2 * |x| := by
  unfold S
  have c1 := card_union_le (Finset.Icc 1 ⌊x⌋) ((Finset.Icc 1 ⌊x⌋).image (fun t : ℤ => -t))
  have c2 := card_image_le (s := Finset.Icc 1 ⌊x⌋) (f := fun t : ℤ => -t)
  have c3 : (((Finset.Icc 1 ⌊x⌋).card : ℕ) : ℝ) ≤ |x| := by
    rw [Int.card_Icc, add_sub_cancel_right]
    exact toNat_floor_le x
  have : ((Finset.Icc 1 ⌊x⌋ ∪ (Finset.Icc 1 ⌊x⌋).image (fun t : ℤ => -t)).card : ℝ)
      ≤ 2 * ((Finset.Icc 1 ⌊x⌋).card : ℝ) := by
    have : (Finset.Icc 1 ⌊x⌋ ∪ (Finset.Icc 1 ⌊x⌋).image (fun t : ℤ => -t)).card
        ≤ 2 * (Finset.Icc 1 ⌊x⌋).card := by omega
    exact_mod_cast this
  linarith

end MsumTrivialAux

open RepeatedDirectionsAux MsumTrivialAux in
theorem msum_trivial (ψ Φ : ℝ → ℝ) (hψ : Spec.AdmPsi ψ) (hΦ : Spec.AdmPhi Φ)
    (a b : ℝ) (ha : 0 < a) (hsupp : ∀ y, (y < a ∨ b < y) → ψ y = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (X A W Kp N ω Q : ℝ), 2 ≤ X → 0 < A → A ≤ X → 1 ≤ W → b * W ≤ X →
      1 ≤ Q → Q ≤ X →
      ‖Spec.Msum ψ Φ A W Kp N ω Q‖ ≤ C * X ^ ε * W ^ 3 / Q := by
  obtain ⟨Mψ, hMψ0, hMψ⟩ := bdd_of_supp ψ ((hψ.1 0).continuous) a b hsupp
  obtain ⟨MΦ, hMΦ0, hMΦ⟩ := bdd_of_supp Φ ((hΦ.1 0).continuous) (1 / 2) 3 hΦ.2.2.1
  obtain ⟨C, hC⟩ := Pl_subpower (ε / 2) (by positivity)
  refine ⟨48 * MΦ * |b| ^ 3 * (Mψ * Mψ * |C|) ^ 2, ?_⟩
  intro X A W Kp N ω Q hX hA hAX hW hbW hQ hQX
  have hX0 : 0 < X := by linarith
  have hQ0 : 0 < Q := by linarith
  have hW0 : 0 < W := by linarith
  set K := Mψ * Mψ * (|C| * X ^ (ε / 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hKK : K * K = (Mψ * Mψ * |C|) ^ 2 * X ^ ε := by
    rw [hK, show X ^ ε = X ^ (ε / 2) * X ^ (ε / 2) by rw [← Real.rpow_add hX0, add_halves]]
    ring
  set T := |b| * W * (K * K) with hT
  have hT0 : 0 ≤ T := by positivity
  -- i-sum bound for fixed q ≥ 1, h ≠ 0
  have hisum : ∀ q : ℕ, 1 ≤ q → ∀ h : ℤ, h ≠ 0 →
      ‖∑' i : ℤ, if i ≠ 0 ∧ i ≠ h ∧ i ≠ -h then
        ∑' w : ℤ, Spec.Ll ψ A W Kp N ω (q * h) w *
          (starRingEnd ℂ) (Spec.Ll ψ A W Kp N ω (q * h) (w + i * q))
      else 0‖ ≤ (2 * (|b| * W / q)) * T := by
    intro q hq h hh
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hl : ((q : ℤ) * h) ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : q ≠ 0)) hh
    have key := tsum_norm_le_card (fun i : ℤ => if i ≠ 0 ∧ i ≠ h ∧ i ≠ -h then
        ∑' w : ℤ, Spec.Ll ψ A W Kp N ω (q * h) w *
          (starRingEnd ℂ) (Spec.Ll ψ A W Kp N ω (q * h) (w + i * q))
      else 0) (S (b * W / q)) (by
        intro i hi
        by_cases hc : i ≠ 0 ∧ i ≠ h ∧ i ≠ -h
        · simp only [if_pos hc]
          have hz : ∀ w : ℤ, Spec.Ll ψ A W Kp N ω (q * h) w *
              (starRingEnd ℂ) (Spec.Ll ψ A W Kp N ω (q * h) (w + i * q)) = 0 := by
            intro w
            by_contra hne
            have hne1 : Spec.Ll ψ A W Kp N ω (q * h) w ≠ 0 := fun h0 => hne (by rw [h0]; simp)
            have hne2 : Spec.Ll ψ A W Kp N ω (q * h) (w + i * q) ≠ 0 :=
              fun h0 => hne (by rw [h0]; simp)
            obtain ⟨s1, s2, -, -⟩ := supp_of_ne ψ a b ha hsupp A W Kp N ω hW0 _ w hne1
            obtain ⟨s3, s4, -, -⟩ := supp_of_ne ψ a b ha hsupp A W Kp N ω hW0 _ _ hne2
            have habs := abs_l_le b W (i * q) w ⟨s1, s2, s3, s4⟩
            have e1 : |(((i * q : ℤ)) : ℝ)| = |(i : ℝ)| * (q : ℝ) := by
              push_cast; rw [abs_mul, Nat.abs_cast]
            rw [e1] at habs
            exact hi (mem_S _ i hc.1 (by rw [le_div_iff₀ hq0]; linarith))
          simp [hz]
        · simp only [if_neg hc]) T (by
        intro i _
        by_cases hc : i ≠ 0 ∧ i ≠ h ∧ i ≠ -h
        · simp only [if_pos hc]
          exact wsum_bound ψ a b ha hsupp Mψ hMψ0 hMψ (ε / 2) C hC X A W Kp N ω hX hA hAX hW
            hbW ((q : ℤ) * h) (i * q) hl
        · simp only [if_neg hc, norm_zero]; exact hT0)
    refine key.trans (mul_le_mul_of_nonneg_right ?_ hT0)
    have := card_S (b * W / q)
    rwa [abs_div, abs_mul, abs_of_pos hW0, abs_of_pos hq0] at this
  -- h-sum bound for fixed q ≥ 1
  have hhsum : ∀ q : ℕ, 1 ≤ q →
      ‖∑' h : ℤ, if h ≠ 0 then
        ∑' i : ℤ, if i ≠ 0 ∧ i ≠ h ∧ i ≠ -h then
          ∑' w : ℤ, Spec.Ll ψ A W Kp N ω (q * h) w *
            (starRingEnd ℂ) (Spec.Ll ψ A W Kp N ω (q * h) (w + i * q))
        else 0
      else 0‖ ≤ (2 * (|b| * W / q)) * ((2 * (|b| * W / q)) * T) := by
    intro q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have key := tsum_norm_le_card (fun h : ℤ => if h ≠ 0 then
        ∑' i : ℤ, if i ≠ 0 ∧ i ≠ h ∧ i ≠ -h then
          ∑' w : ℤ, Spec.Ll ψ A W Kp N ω (q * h) w *
            (starRingEnd ℂ) (Spec.Ll ψ A W Kp N ω (q * h) (w + i * q))
        else 0
      else 0) (S (b * W / q)) (by
        intro h hmem
        by_cases hh : h ≠ 0
        · simp only [if_pos hh]
          have hz : ∀ w : ℤ, Spec.Ll ψ A W Kp N ω (q * h) w = 0 := by
            intro w
            by_contra hne
            have hs := supp_of_ne ψ a b ha hsupp A W Kp N ω hW0 _ w hne
            have habs := abs_l_le b W _ w hs
            have e1 : |(((q : ℤ) * h : ℤ) : ℝ)| = (q : ℝ) * |(h : ℝ)| := by
              push_cast; rw [abs_mul, Nat.abs_cast]
            rw [e1] at habs
            exact hmem (mem_S _ h hh (by rw [le_div_iff₀ hq0]; linarith))
          simp [hz]
        · simp only [if_neg hh]) ((2 * (|b| * W / q)) * T) (by
        intro h _
        by_cases hh : h ≠ 0
        · simp only [if_pos hh]
          exact hisum q hq h hh
        · simp only [if_neg hh, norm_zero]; positivity)
    refine key.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have := card_S (b * W / q)
    rwa [abs_div, abs_mul, abs_of_pos hW0, abs_of_pos hq0] at this
  set E := MΦ * (16 * |b| ^ 2 * W ^ 2 / Q ^ 2) * T with hE
  have hE0 : 0 ≤ E := by positivity
  unfold Spec.Msum
  have key := tsum_norm_le_card (fun q : ℕ => if 1 ≤ q then (Φ (q / Q) : ℂ) *
      ∑' h : ℤ, if h ≠ 0 then
        ∑' i : ℤ, if i ≠ 0 ∧ i ≠ h ∧ i ≠ -h then
          ∑' w : ℤ, Spec.Ll ψ A W Kp N ω (q * h) w *
            (starRingEnd ℂ) (Spec.Ll ψ A W Kp N ω (q * h) (w + i * q))
        else 0
      else 0
    else 0) (Finset.Icc 1 ⌊3 * Q⌋₊) (by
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
      · rw [if_neg h1]) E (by
      intro q hq
      have h1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      simp only [if_pos h1]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hsmall : (q : ℝ) / Q < 1 / 2
      · rw [hΦ.2.2.1 _ (Or.inl hsmall)]
        simp only [abs_zero, zero_mul]
        exact hE0
      · push_neg at hsmall
        have hqQ : Q ≤ 2 * q := by
          rw [le_div_iff₀ hQ0] at hsmall; linarith
        have hsq : (2 * (|b| * W / q)) * (2 * (|b| * W / q)) ≤ 16 * |b| ^ 2 * W ^ 2 / Q ^ 2 := by
          have : (2 * (|b| * W / q)) * (2 * (|b| * W / q)) = 4 * |b| ^ 2 * W ^ 2 / (q : ℝ) ^ 2 := by
            field_simp; ring
          rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
          have : Q ^ 2 ≤ 4 * (q : ℝ) ^ 2 := by nlinarith
          have h0 : 0 ≤ |b| ^ 2 * W ^ 2 := by positivity
          nlinarith
        have hin := hhsum q h1
        have hin2 : ‖∑' h : ℤ, (if h ≠ 0 then
            ∑' i : ℤ, if i ≠ 0 ∧ i ≠ h ∧ i ≠ -h then
              ∑' w : ℤ, Spec.Ll ψ A W Kp N ω (q * h) w *
                (starRingEnd ℂ) (Spec.Ll ψ A W Kp N ω (q * h) (w + i * q))
            else 0
          else 0)‖ ≤ (16 * |b| ^ 2 * W ^ 2 / Q ^ 2) * T := by
          refine hin.trans ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hsq hT0
        calc |Φ (q / Q)| * _ ≤ MΦ * ((16 * |b| ^ 2 * W ^ 2 / Q ^ 2) * T) :=
              mul_le_mul (hMΦ _) hin2 (norm_nonneg _) hMΦ0
          _ = E := by rw [hE]; ring)
  refine key.trans ?_
  have hcard : ((Finset.Icc 1 ⌊3 * Q⌋₊).card : ℝ) ≤ 3 * Q := by
    rw [Nat.card_Icc, add_tsub_cancel_right]
    exact Nat.floor_le (by positivity)
  calc ((Finset.Icc 1 ⌊3 * Q⌋₊).card : ℝ) * E ≤ 3 * Q * E := mul_le_mul_of_nonneg_right hcard hE0
    _ = 48 * MΦ * |b| ^ 3 * (Mψ * Mψ * |C|) ^ 2 * X ^ ε * W ^ 3 / Q := by
        rw [hE, hT, hKK]
        have : |b| ^ 3 = |b| ^ 2 * |b| := by ring
        field_simp
        ring

end DigitSums.H1
