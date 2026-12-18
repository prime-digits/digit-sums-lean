import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace Sawtooth4Aux

lemma key (k : ℝ) (hk : 1 ≤ k) :
    1 / k ^ 4 ≤ (1 / 3) * (1 / (k - 1 / 2) ^ 3 - 1 / (k + 1 / 2) ^ 3) := by
  have h1 : 0 < k - 1 / 2 := by linarith
  have h2 : 0 < k + 1 / 2 := by linarith
  have h0 : 0 < k := by linarith
  have ha : 0 < (k - 1 / 2) ^ 3 := by positivity
  have hb : 0 < (k + 1 / 2) ^ 3 := by positivity
  have gen : ∀ a b : ℝ, 0 < a → 0 < b →
      (1 / 3 : ℝ) * (1 / a - 1 / b) = (b - a) / (3 * (a * b)) := by
    intro a b ha hb; field_simp
  rw [gen _ _ ha hb]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hk2 : 1 ≤ k ^ 2 := by nlinarith
  nlinarith [sq_nonneg (k ^ 2), sq_nonneg k, mul_nonneg (sub_nonneg.2 hk2) (sq_nonneg k)]

lemma tail (K : ℕ) (hK : 1 ≤ K) (n : ℕ) :
    ∑ k ∈ Ico K (K + n), (1 : ℝ) / (k : ℝ) ^ 4
      ≤ (1 / 3) * (1 / ((K : ℝ) - 1 / 2) ^ 3 - 1 / (((K + n : ℕ) : ℝ) - 1 / 2) ^ 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    have h := key ((K + n : ℕ) : ℝ) (by exact_mod_cast (by omega : 1 ≤ K + n))
    have e : (((K + n + 1 : ℕ) : ℝ)) - 1 / 2 = ((K + n : ℕ) : ℝ) + 1 / 2 := by
      push_cast; ring
    rw [e]
    linarith

lemma sumG (A c : ℝ) (hA : 0 < A) (hc : 0 < c) (N : ℕ) :
    ∑ k ∈ Ico 1 N, (min A (c / (k : ℝ))) ^ 4 ≤ 4 * A ^ 3 * c := by
  set x : ℝ := c / A with hx
  have hx0 : 0 ≤ x := by positivity
  set K : ℕ := ⌊x⌋₊ + 1 with hKdef
  have hK1 : 1 ≤ K := by omega
  have hxK : x < (K : ℝ) := by
    have := Nat.lt_floor_add_one x
    simpa [hKdef] using this
  have hKx : (K : ℝ) - 1 ≤ x := by
    have := Nat.floor_le hx0
    simp only [hKdef]; push_cast; linarith
  have hnn : ∀ k : ℕ, 0 ≤ (min A (c / (k : ℝ))) ^ 4 := fun k => by positivity
  have hcA : c = x * A := by rw [hx]; field_simp
  calc ∑ k ∈ Ico 1 N, (min A (c / (k : ℝ))) ^ 4
      ≤ ∑ k ∈ Ico 1 (K + N), (min A (c / (k : ℝ))) ^ 4 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
          (fun i _ _ => hnn i)
    _ = ∑ k ∈ Ico 1 K, (min A (c / (k : ℝ))) ^ 4
          + ∑ k ∈ Ico K (K + N), (min A (c / (k : ℝ))) ^ 4 :=
        (Finset.sum_Ico_consecutive _ hK1 (by omega)).symm
    _ ≤ A ^ 3 * c + (8 / 3) * A ^ 3 * c := by
      apply add_le_add
      · calc ∑ k ∈ Ico 1 K, (min A (c / (k : ℝ))) ^ 4
            ≤ ∑ k ∈ Ico 1 K, A ^ 4 := by
              apply Finset.sum_le_sum
              intro k _
              exact pow_le_pow_left₀ (by positivity) (min_le_left _ _) 4
          _ = ((K : ℝ) - 1) * A ^ 4 := by
              simp [Nat.cast_sub hK1]
          _ ≤ x * A ^ 4 := by
              apply mul_le_mul_of_nonneg_right hKx (by positivity)
          _ = A ^ 3 * c := by rw [hcA]; ring
      · have hp : ∀ k ∈ Ico K (K + N), (min A (c / (k : ℝ))) ^ 4 ≤ c ^ 4 * (1 / (k : ℝ) ^ 4) := by
          intro k _
          calc (min A (c / (k : ℝ))) ^ 4 ≤ (c / (k : ℝ)) ^ 4 :=
                pow_le_pow_left₀ (by positivity) (min_le_right _ _) 4
            _ = c ^ 4 * (1 / (k : ℝ) ^ 4) := by rw [div_pow]; ring
        have hq := tail K hK1 N
        have ha : (0 : ℝ) < (K : ℝ) - 1 / 2 := by
          have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
          linarith
        have hb : 0 ≤ 1 / (((K + N : ℕ) : ℝ) - 1 / 2) ^ 3 := by
          have : (1 : ℝ) ≤ ((K + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + N)
          have : 0 < ((K + N : ℕ) : ℝ) - 1 / 2 := by linarith
          positivity
        have hc3 : c ^ 3 ≤ 8 * A ^ 3 * ((K : ℝ) - 1 / 2) ^ 3 := by
          have h1 : c ≤ 2 * A * ((K : ℝ) - 1 / 2) := by
            have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
            rw [hcA]
            nlinarith [mul_pos hA hA]
          calc c ^ 3 ≤ (2 * A * ((K : ℝ) - 1 / 2)) ^ 3 :=
                pow_le_pow_left₀ hc.le h1 3
            _ = 8 * A ^ 3 * ((K : ℝ) - 1 / 2) ^ 3 := by ring
        calc ∑ k ∈ Ico K (K + N), (min A (c / (k : ℝ))) ^ 4
            ≤ ∑ k ∈ Ico K (K + N), c ^ 4 * (1 / (k : ℝ) ^ 4) := Finset.sum_le_sum hp
          _ = c ^ 4 * ∑ k ∈ Ico K (K + N), (1 : ℝ) / (k : ℝ) ^ 4 := by rw [Finset.mul_sum]
          _ ≤ c ^ 4 * ((1 / 3) * (1 / ((K : ℝ) - 1 / 2) ^ 3)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              linarith
          _ = c * c ^ 3 / (3 * ((K : ℝ) - 1 / 2) ^ 3) := by field_simp
          _ ≤ (8 / 3) * A ^ 3 * c := by
              rw [div_le_iff₀ (by positivity)]
              nlinarith [mul_le_mul_of_nonneg_left hc3 hc.le]
    _ ≤ 4 * A ^ 3 * c := by
      have : 0 < A ^ 3 * c := by positivity
      nlinarith

lemma inj_sum_le (S T : Finset ℕ) (φ : ℕ → ℕ) (hinj : Set.InjOn φ (S : Set ℕ))
    (hmap : ∀ r ∈ S, φ r ∈ T) (F : ℕ → ℝ) (hF : ∀ i, 0 ≤ F i) :
    ∑ r ∈ S, F (φ r) ≤ ∑ t ∈ T, F t := by
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
    (fun i _ _ => hF i)

lemma dn_lb (s0 : ℕ) (hs : 0 < s0) (z m k : ℤ) (hm0 : 0 ≤ m) (hm : m < s0)
    (hz : z % (s0 : ℤ) = m) (hk1 : k ≤ m) (hk2 : k ≤ (s0 : ℤ) - m) :
    (k : ℝ) / s0 ≤ Spec.dnint ((z : ℝ) / s0) := by
  have hsR : (0 : ℝ) < s0 := by exact_mod_cast hs
  have hz1 : m + (s0 : ℤ) * (z / (s0 : ℤ)) = z := by
    have := Int.mul_ediv_add_emod z (s0 : ℤ)
    rw [hz] at this; linarith
  set q : ℤ := z / (s0 : ℤ) with hq
  have hz' : (z : ℝ) = s0 * q + m := by
    have := congrArg (fun t : ℤ => (t : ℝ)) hz1
    push_cast at this; linarith
  have hy : (z : ℝ) / s0 = q + m / s0 := by
    rw [hz']; field_simp
  unfold Spec.dnint
  set n : ℤ := round ((z : ℝ) / s0) with hn
  have hk1R : (k : ℝ) ≤ m := by exact_mod_cast hk1
  have hk2R : (k : ℝ) ≤ (s0 : ℝ) - m := by exact_mod_cast hk2
  rcases le_or_gt (n - q) 0 with h | h
  · have h' : (n : ℝ) ≤ q := by
      have : n ≤ q := by omega
      exact_mod_cast this
    have : (m : ℝ) / s0 ≤ (z : ℝ) / s0 - n := by rw [hy]; linarith
    calc (k : ℝ) / s0 ≤ m / s0 := div_le_div_of_nonneg_right hk1R hsR.le
      _ ≤ _ := this.trans (le_abs_self _)
  · have h' : (q : ℝ) + 1 ≤ n := by
      have : q + 1 ≤ n := by omega
      exact_mod_cast this
    have e : ((s0 : ℝ) - m) / s0 = 1 - m / s0 := by field_simp
    have : ((s0 : ℝ) - m) / s0 ≤ (n : ℝ) - (z : ℝ) / s0 := by rw [e, hy]; linarith
    calc (k : ℝ) / s0 ≤ ((s0 : ℝ) - m) / s0 := div_le_div_of_nonneg_right hk2R hsR.le
      _ ≤ (n : ℝ) - (z : ℝ) / s0 := this
      _ ≤ |(z : ℝ) / s0 - n| := by rw [abs_sub_comm]; exact le_abs_self _

end Sawtooth4Aux

open Sawtooth4Aux in
theorem sawtooth_fourth (s0 : ℕ) (hs : 2 ≤ s0) (h0 : ℤ) (hcop : IsCoprime h0 (s0 : ℤ))
    (A : ℝ) (hA : 1 ≤ A) :
    ∑ r ∈ Finset.Ico 1 s0, (min A (1 / (2 * Spec.dnint ((r : ℝ) * h0 / s0)))) ^ 4
      ≤ 4 * A ^ 3 * s0 := by
  have hA0 : 0 < A := by linarith
  have hs0 : 0 < s0 := by omega
  have hsR : (0 : ℝ) < s0 := by exact_mod_cast hs0
  have hsZ : (s0 : ℤ) ≠ 0 := by exact_mod_cast hs0.ne'
  set c : ℝ := (s0 : ℝ) / 2 with hcdef
  have hc : 0 < c := by positivity
  set G : ℕ → ℝ := fun k => (min A (c / (k : ℝ))) ^ 4 with hG
  have hGnn : ∀ k, 0 ≤ G k := fun k => by simp only [hG]; positivity
  set m : ℕ → ℕ := fun r => (((r : ℤ) * h0) % (s0 : ℤ)).toNat with hm
  have hmZ : ∀ r, ((m r : ℕ) : ℤ) = ((r : ℤ) * h0) % (s0 : ℤ) := fun r => by
    simp only [hm]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hsZ)
  have hmlt : ∀ r, m r < s0 := fun r => by
    have h1 := Int.emod_lt_of_pos ((r : ℤ) * h0) (by exact_mod_cast hs0 : (0 : ℤ) < s0)
    have := hmZ r
    omega
  have hcop' : IsCoprime (s0 : ℤ) h0 := hcop.symm
  have hmpos : ∀ r ∈ Finset.Ico 1 s0, 1 ≤ m r := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    by_contra hcon
    have h0m : m r = 0 := by omega
    have h1 : ((r : ℤ) * h0) % (s0 : ℤ) = 0 := by rw [← hmZ r, h0m]; simp
    have h2 : (s0 : ℤ) ∣ (r : ℤ) * h0 := Int.dvd_of_emod_eq_zero h1
    have h3 : (s0 : ℤ) ∣ (r : ℤ) := hcop'.dvd_of_dvd_mul_right h2
    have h4 := Int.le_of_dvd (by exact_mod_cast (by omega : 0 < r)) h3
    have : s0 ≤ r := by exact_mod_cast h4
    omega
  have hminj : Set.InjOn m (Finset.Ico 1 s0 : Set ℕ) := by
    intro r hr r' hr' hrr
    simp only [Finset.coe_Ico, Set.mem_Ico] at hr hr'
    have h1 : ((r : ℤ) * h0) % (s0 : ℤ) = ((r' : ℤ) * h0) % (s0 : ℤ) := by
      rw [← hmZ r, ← hmZ r', hrr]
    have h2 : (s0 : ℤ) ∣ (r' : ℤ) * h0 - (r : ℤ) * h0 := (Int.ModEq.dvd h1)
    have h3 : (s0 : ℤ) ∣ ((r' : ℤ) - r) := by
      apply hcop'.dvd_of_dvd_mul_right
      have : ((r' : ℤ) - r) * h0 = (r' : ℤ) * h0 - (r : ℤ) * h0 := by ring
      rw [this]; exact h2
    have h4 : (r' : ℤ) - r = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h3
      rw [abs_lt]; constructor <;> omega
    omega
  -- pointwise bound
  have hpt : ∀ r ∈ Finset.Ico 1 s0,
      (min A (1 / (2 * Spec.dnint ((r : ℝ) * h0 / s0)))) ^ 4
        ≤ G (m r) + G (s0 - m r) := by
    intro r hr
    have hm1 := hmpos r hr
    have hm2 := hmlt r
    have hmz := hmZ r
    set k : ℕ := min (m r) (s0 - m r) with hk
    have hk1 : 1 ≤ k := by omega
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
    have hlb := dn_lb s0 hs0 ((r : ℤ) * h0) (m r : ℤ) (k : ℤ) (by positivity)
      (by exact_mod_cast hm2) hmz.symm (by omega) (by omega)
    have hcast : (((r : ℤ) * h0 : ℤ) : ℝ) / s0 = (r : ℝ) * h0 / s0 := by push_cast; ring
    rw [hcast] at hlb
    push_cast at hlb
    have hd : 0 < (k : ℝ) / s0 := by positivity
    have hstep : 1 / (2 * Spec.dnint ((r : ℝ) * h0 / s0)) ≤ c / k := by
      have h2 : 2 * ((k : ℝ) / s0) ≤ 2 * Spec.dnint ((r : ℝ) * h0 / s0) := by linarith
      calc 1 / (2 * Spec.dnint ((r : ℝ) * h0 / s0)) ≤ 1 / (2 * ((k : ℝ) / s0)) :=
            one_div_le_one_div_of_le (by positivity) h2
        _ = c / k := by rw [hcdef]; field_simp
    have h5 : min A (1 / (2 * Spec.dnint ((r : ℝ) * h0 / s0))) ≤ min A (c / k) :=
      min_le_min_left _ hstep
    have hnn : 0 ≤ min A (1 / (2 * Spec.dnint ((r : ℝ) * h0 / s0))) := by
      apply le_min hA0.le
      have : 0 < Spec.dnint ((r : ℝ) * h0 / s0) := lt_of_lt_of_le hd hlb
      positivity
    have h6 := pow_le_pow_left₀ hnn h5 4
    have h7 : (min A (c / (k : ℝ))) ^ 4 ≤ G (m r) + G (s0 - m r) := by
      have : k = m r ∨ k = s0 - m r := by omega
      rcases this with e | e
      · rw [e]; have := hGnn (s0 - m r); simp only [hG] at this ⊢; linarith
      · rw [e]; have := hGnn (m r); simp only [hG] at this ⊢; linarith
    exact h6.trans h7
  have hsum1 : ∑ r ∈ Finset.Ico 1 s0, G (m r) ≤ ∑ t ∈ Finset.Ico 1 s0, G t :=
    inj_sum_le _ _ m hminj (fun r hr => by
      rw [Finset.mem_Ico]; exact ⟨hmpos r hr, hmlt r⟩) G hGnn
  have hsum2 : ∑ r ∈ Finset.Ico 1 s0, G (s0 - m r) ≤ ∑ t ∈ Finset.Ico 1 s0, G t :=
    inj_sum_le _ _ (fun r => s0 - m r) (by
      intro r hr r' hr' h
      apply hminj hr hr'
      have := hmlt r; have := hmlt r'
      simp only at h
      omega) (fun r hr => by
      have := hmpos r hr; have := hmlt r
      rw [Finset.mem_Ico]; omega) G hGnn
  have hG4 : ∑ t ∈ Finset.Ico 1 s0, G t ≤ 4 * A ^ 3 * c := sumG A c hA0 hc s0
  calc ∑ r ∈ Finset.Ico 1 s0, (min A (1 / (2 * Spec.dnint ((r : ℝ) * h0 / s0)))) ^ 4
      ≤ ∑ r ∈ Finset.Ico 1 s0, (G (m r) + G (s0 - m r)) := Finset.sum_le_sum hpt
    _ = ∑ r ∈ Finset.Ico 1 s0, G (m r) + ∑ r ∈ Finset.Ico 1 s0, G (s0 - m r) :=
        Finset.sum_add_distrib
    _ ≤ 4 * A ^ 3 * s0 := by
        rw [hcdef] at hG4
        nlinarith

end DigitSums.H1
