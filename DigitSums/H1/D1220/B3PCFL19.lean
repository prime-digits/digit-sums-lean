import DigitSums.H1.D1220.B3PCFL18

/-!
# D1220 / (b3): Q13198, assembly of the class bound: `typeIAbs ≤ Σ_q 2 Σ_u w(u) Bd(u,q)`
-/

namespace D1220.B3

open SpecB1B5 D1220.B3Div
open scoped BigOperators Classical
open Finset

theorem pcjump_core (b r n l top rz r0 j C0 U0 Q0 J : ℕ) (δ S : ℝ) (L R : ℕ)
    (hb2 : 2 ≤ b) (hr : 1 ≤ r) (hl : 2 * l ≤ n) (hj : l + 1 ≤ j) (hS : S ≤ 2 ^ l) (hJ : 1 ≤ J)
    (hη : (r0 : ℝ) * b * δ ≤ 1 / (2 * (J : ℝ))) (hJD : J ≤ b ^ (j - 1 - l)) :
    typeIAbs (radNat (b * r))
      (fun m => if (m / b ^ (n - l) = top ∧ m % b ^ l = rz) ∧ ¬ FarJ b r0 j δ m then 1 else 0)
      (Finset.Ico L R) U0 Q0
      (fun u => if (sPart b u : ℝ) ≤ S then (tauK C0 u : ℝ) else 0)
    ≤ ∑ q ∈ (Finset.Icc 1 Q0).filter (fun q => Nat.Coprime q (radNat (b * r))),
        2 * ∑ u ∈ Finset.Icc 1 U0,
          (if (sPart b u : ℝ) ≤ S then (tauK C0 u : ℝ) else 0) * Bd b n l j J U0 u q := by
  have hbr : b * r ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hwt : ∀ u, 0 ≤ (if (sPart b u : ℝ) ≤ S then (tauK C0 u : ℝ) else 0) := fun u => by
    split_ifs <;> simp
  refine (typeIAbs_le_classSum _ _ _ U0 Q0 _ (fun m => by split_ifs <;> norm_num) hwt
    (fun q => ∑ u ∈ Finset.Icc 1 U0, (if (sPart b u : ℝ) ≤ S then (tauK C0 u : ℝ) else 0) *
        Bd b n l j J U0 u q) (fun q => sum_nonneg fun u _ => mul_nonneg (hwt u) (Bd_nonneg _ _ _ _ _ _ _ _ hJ))
    ?_).trans (le_of_eq ?_)
  · intro q hq a _ _
    rw [mem_filter, mem_Icc] at hq
    have hq0 : 0 < q := hq.1.1
    have hqb : Nat.Coprime q b := by
      have := coprime_of_coprime_radNat hbr hq.2
      exact Nat.Coprime.coprime_dvd_right (dvd_mul_right b r) this
    rw [classSum_eq (fun m => (m / b ^ (n - l) = top ∧ m % b ^ l = rz) ∧ ¬ FarJ b r0 j δ m)]
    refine le_trans (sum_le_sum fun u hu => ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ =>
        mul_nonneg (hwt u) (Bd_nonneg _ _ _ _ _ _ _ _ hJ))
    rw [mem_filter, mem_Icc] at hu
    have hu0 : 0 < u := hu.1.1
    by_cases hs : (sPart b u : ℝ) ≤ S
    · rw [if_pos hs]
      have hg : sPart b u ∣ b ^ l := by
        refine dvd_pow_of_le_two_pow b u l _ hb2 (Nat.gcd_dvd_right _ _) ?_
        exact_mod_cast hs.trans hS
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have := cnt_le_Bd b n l top rz r0 j u q a J U0 δ hb2 hl hj hq0 hu0 hg hqb hu.2 hJ hη hJD L R
      refine le_trans (le_of_eq ?_) this
      congr 2
      ext m
      simp only [mem_filter, and_assoc]
    · rw [if_neg hs]; simp
  · rfl

end D1220.B3
