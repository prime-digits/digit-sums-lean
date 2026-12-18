import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace HighGcdPairsAux

lemma sum_inv_sq (m : ℕ) (hm : 1 ≤ m) :
    ∀ n : ℕ, m ≤ n → ∑ d ∈ Icc m n, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 / m - 1 / n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Icc_self, sum_singleton]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : (0 : ℝ) < m := by linarith
    rw [show (2 : ℝ) / m - 1 / m = 1 / m by ring]
    rw [div_le_div_iff₀ (by positivity) this]
    nlinarith
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans hm hn)
    have h1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / n - 1 / ((n + 1 : ℕ) : ℝ) := by
      push_cast
      have : (0 : ℝ) < n := by linarith
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma card_T (n d : ℕ) :
    (((Icc (-((n / d : ℕ) : ℤ)) ((n / d : ℕ) : ℤ)).erase 0 ×ˢ
        (Icc (-((n / d : ℕ) : ℤ)) ((n / d : ℕ) : ℤ)).erase 0).image
        (fun p : ℤ × ℤ => ((d : ℤ) * p.1, (d : ℤ) * p.2))).card ≤ (2 * (n / d)) ^ 2 := by
  refine (Finset.card_image_le).trans ?_
  rw [Finset.card_product]
  have : ((Icc (-((n / d : ℕ) : ℤ)) ((n / d : ℕ) : ℤ)).erase 0).card = 2 * (n / d) := by
    generalize n / d = k
    rw [Finset.card_erase_of_mem (by simp), Int.card_Icc]
    omega
  rw [this]; exact le_of_eq (by ring)

end HighGcdPairsAux

open HighGcdPairsAux in
theorem high_gcd_pairs (K G : ℝ) (hK : 1 ≤ K) (hG : 1 ≤ G) :
    (((Finset.Icc (-⌊K⌋) ⌊K⌋ ×ˢ Finset.Icc (-⌊K⌋) ⌊K⌋).filter
        (fun ih : ℤ × ℤ => ih.1 ≠ 0 ∧ ih.2 ≠ 0 ∧ G ≤ (Int.gcd ih.1 ih.2 : ℝ))).card : ℝ)
      ≤ 8 * K ^ 2 / G := by
  set n : ℕ := ⌊K⌋.toNat with hn
  have hKn : (⌊K⌋ : ℤ) = (n : ℤ) := by
    rw [hn]; have : 0 ≤ ⌊K⌋ := Int.floor_nonneg.mpr (by linarith)
    omega
  have hnK : (n : ℝ) ≤ K := by
    have := Int.floor_le K
    rw [hKn] at this; exact_mod_cast this
  have hn1 : 1 ≤ n := by
    have : (1 : ℤ) ≤ ⌊K⌋ := Int.le_floor.mpr (by simpa using hK)
    omega
  set m : ℕ := ⌈G⌉₊ with hm
  have hGm : G ≤ (m : ℝ) := Nat.le_ceil G
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    have : 0 < ⌈G⌉₊ := Nat.ceil_pos.mpr (by linarith)
    omega)
  rw [hKn]
  set S := ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
        (fun ih : ℤ × ℤ => ih.1 ≠ 0 ∧ ih.2 ≠ 0 ∧ G ≤ (Int.gcd ih.1 ih.2 : ℝ))) with hS
  let T : ℕ → Finset (ℤ × ℤ) := fun d =>
    ((Icc (-((n / d : ℕ) : ℤ)) ((n / d : ℕ) : ℤ)).erase 0 ×ˢ
        (Icc (-((n / d : ℕ) : ℤ)) ((n / d : ℕ) : ℤ)).erase 0).image
        (fun p : ℤ × ℤ => ((d : ℤ) * p.1, (d : ℤ) * p.2))
  have hsub : S ⊆ (Icc m n).biUnion T := by
    intro ⟨i, h⟩ hmem
    rw [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hmem
    obtain ⟨⟨⟨hi1, hi2⟩, hh1, hh2⟩, hi0, hh0, hg⟩ := hmem
    simp only at hi1 hi2 hh1 hh2 hi0 hh0 hg
    set d := Int.gcd i h with hd
    have hdi : (d : ℤ) ∣ i := Int.gcd_dvd_left i h
    have hdh : (d : ℤ) ∣ h := Int.gcd_dvd_right i h
    obtain ⟨a, ha⟩ := hdi
    obtain ⟨b, hb⟩ := hdh
    have hdpos : 0 < d := Int.gcd_pos_of_ne_zero_left _ hi0
    have hdpos' : (0 : ℤ) < d := by exact_mod_cast hdpos
    have hmd : m ≤ d := by
      rw [hm]; apply Nat.ceil_le.mpr hg
    have hdn : d ≤ n := by
      have h1 : (d : ℤ) ∣ |i| := (dvd_abs _ _).mpr ⟨a, ha⟩
      have h2 := Int.le_of_dvd (abs_pos.mpr hi0) h1
      have h3 : |i| ≤ n := abs_le.mpr ⟨hi1, hi2⟩
      omega
    have hbound : ∀ x y : ℤ, x ≠ 0 → -(n : ℤ) ≤ d * x → d * x ≤ n →
        (-(((n / d : ℕ)) : ℤ) ≤ x ∧ x ≤ ((n / d : ℕ) : ℤ)) := by
      intro x y hx l u
      have key : ∀ z : ℤ, 0 ≤ z → (d : ℤ) * z ≤ n → z ≤ ((n / d : ℕ) : ℤ) := by
        intro z hz hle
        have : z.toNat * d ≤ n := by
          have : ((z.toNat : ℤ)) = z := Int.toNat_of_nonneg hz
          have h2 : ((z.toNat * d : ℕ) : ℤ) ≤ n := by push_cast; rw [this]; linarith
          exact_mod_cast h2
        have := (Nat.le_div_iff_mul_le hdpos).mpr this
        omega
      have hk0 : (0 : ℤ) ≤ ((n / d : ℕ) : ℤ) := by positivity
      constructor
      · by_cases hx0 : 0 ≤ x
        · linarith
        · have := key (-x) (by linarith) (by linarith)
          linarith
      · by_cases hx0 : 0 ≤ x
        · exact key x hx0 u
        · linarith
    have hbi := hbound a b (by rintro rfl; simp at ha; exact hi0 ha) (by rw [← ha]; exact hi1) (by rw [← ha]; exact hi2)
    have hbh := hbound b a (by rintro rfl; simp at hb; exact hh0 hb) (by rw [← hb]; exact hh1) (by rw [← hb]; exact hh2)
    rw [Finset.mem_biUnion]
    refine ⟨d, Finset.mem_Icc.mpr ⟨hmd, hdn⟩, ?_⟩
    simp only [T, Finset.mem_image, Finset.mem_product, Finset.mem_erase, Finset.mem_Icc]
    refine ⟨(a, b), ⟨⟨?_, hbi⟩, ?_, hbh⟩, ?_⟩
    · rintro rfl; simp at ha; exact hi0 ha
    · rintro rfl; simp at hb; exact hh0 hb
    · simp [ha.symm, hb.symm]
  have hcard : S.card ≤ ∑ d ∈ Icc m n, (2 * (n / d)) ^ 2 := by
    refine (Finset.card_le_card hsub).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    exact Finset.sum_le_sum (fun d _ => card_T n d)
  have hreal : (S.card : ℝ) ≤ ∑ d ∈ Icc m n, 4 * (n : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by
    have h1 : (S.card : ℝ) ≤ ∑ d ∈ Icc m n, (((2 * (n / d)) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    refine h1.trans (Finset.sum_le_sum (fun d hd => ?_))
    have hd1 : 1 ≤ d := le_trans hm1 (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hdiv : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
    push_cast
    have h0 : (0 : ℝ) ≤ ((n / d : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (2 * ((n / d : ℕ) : ℝ)) ^ 2 ≤ (2 * ((n : ℝ) / d)) ^ 2 := by gcongr
      _ = 4 * (n : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by field_simp; ring
  have hsum : ∑ d ∈ Icc m n, 4 * (n : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) ≤ 8 * (n : ℝ) ^ 2 / m := by
    rw [← Finset.mul_sum]
    by_cases hmn : m ≤ n
    · have := sum_inv_sq m hm1 n hmn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      have : (1 : ℝ) / n ≥ 0 := by positivity
      have hh : 4 * (n : ℝ) ^ 2 * (2 / m - 1 / n) ≤ 4 * (n : ℝ) ^ 2 * (2 / m) := by
        gcongr; linarith
      calc _ ≤ 4 * (n : ℝ) ^ 2 * (2 / m - 1 / n) := by gcongr
        _ ≤ 4 * (n : ℝ) ^ 2 * (2 / m) := hh
        _ = 8 * (n : ℝ) ^ 2 / m := by ring
    · rw [Finset.Icc_eq_empty (by omega)]
      simp only [Finset.sum_empty, mul_zero]
      positivity
  have hfin : 8 * (n : ℝ) ^ 2 / m ≤ 8 * K ^ 2 / G := by
    have hG0 : (0 : ℝ) < G := by linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    calc 8 * (n : ℝ) ^ 2 / m ≤ 8 * (n : ℝ) ^ 2 / G := by
          apply div_le_div_of_nonneg_left (by positivity) hG0 hGm
      _ ≤ 8 * K ^ 2 / G := by gcongr
  linarith

end DigitSums.H1
