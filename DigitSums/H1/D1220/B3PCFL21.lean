import DigitSums.H1.D1220.B3PCFL20

/-!
# D1220 / (b3): Q13198, the closed bound for `typeIAbs` of the near-jump set
-/

namespace D1220.B3

open SpecB1B5 D1220.B3Div
open scoped BigOperators Classical
open Finset

theorem pcjump_bound (b r n l top rz r0 j C0 U0 Q0 J : ℕ) (δ S : ℝ) (L R : ℕ)
    (hb2 : 2 ≤ b) (hr : 1 ≤ r) (hl : 2 * l ≤ n) (hj : l + 1 ≤ j) (hS : S ≤ 2 ^ l) (hJ : 1 ≤ J)
    (hη : (r0 : ℝ) * b * δ ≤ 1 / (2 * (J : ℝ))) (hJD : J ≤ b ^ (j - 1 - l))
    (hU : 1 ≤ U0) (hQ : 1 ≤ Q0) :
    typeIAbs (radNat (b * r))
      (fun m => if (m / b ^ (n - l) = top ∧ m % b ^ l = rz) ∧ ¬ FarJ b r0 j δ m then 1 else 0)
      (Finset.Ico L R) U0 Q0
      (fun u => if (sPart b u : ℝ) ≤ S then (tauK C0 u : ℝ) else 0)
    ≤ 2 * (Real.pi ^ 2 / (4 * (J : ℝ))) *
      (((Q0 : ℝ) * ((U0 : ℝ) * Lg U0 ^ C0) +
        (((b ^ (n - 2 * l) : ℕ) : ℝ) + ((b ^ (j - 1 - l) : ℕ) : ℝ) * (1 + Real.log J)) * Lg Q0 *
          (((b ^ l).divisors.card : ℝ) * Lg U0) ^ C0) +
       2 * (((Nat.log 2 (U0 * Q0) : ℕ) + 1 : ℝ) *
        Real.sqrt (6 * (∑ g ∈ (b ^ l).divisors, (tauK C0 g : ℝ)) ^ 2 *
          Lg (2 * J * (U0 * Q0)) ^ ((C0 + 2) * (C0 + 2)) *
          (2 * (J : ℝ) * (((b ^ (n - 2 * l) : ℕ) : ℝ) + (U0 * Q0 : ℕ))) *
          (2 * (J : ℝ) * ((U0 * Q0 : ℕ) : ℝ) + ((b ^ (j - 1 - l) : ℕ) : ℝ))))) := by
  have hb : 0 < b := by omega
  have hD : 1 ≤ b ^ (j - 1 - l) := Nat.one_le_pow _ _ hb
  have h0 := pcjump_core b r n l top rz r0 j C0 U0 Q0 J δ S L R hb2 hr hl hj hS hJ hη hJD
  have hwt : ∀ u, 0 ≤ (if (sPart b u : ℝ) ≤ S then (tauK C0 u : ℝ) else 0) := fun u => by
    split_ifs <;> simp
  refine h0.trans ?_
  have h1 : ∑ q ∈ (Finset.Icc 1 Q0).filter (fun q => Nat.Coprime q (radNat (b * r))),
        2 * ∑ u ∈ Finset.Icc 1 U0,
          (if (sPart b u : ℝ) ≤ S then (tauK C0 u : ℝ) else 0) * Bd b n l j J U0 u q ≤
      ∑ q ∈ Finset.Icc 1 Q0, 2 * ∑ u ∈ Finset.Icc 1 U0,
          (if (sPart b u : ℝ) ≤ S then (tauK C0 u : ℝ) else 0) * Bd b n l j J U0 u q :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ =>
      mul_nonneg (by norm_num) (sum_nonneg fun u _ => mul_nonneg (hwt u) (Bd_nonneg _ _ _ _ _ _ _ _ hJ))
  refine h1.trans ?_
  set c : ℝ := Real.pi ^ 2 / (4 * (J : ℝ)) with hc
  have hpt : ∀ q u, (if (sPart b u : ℝ) ≤ S then (tauK C0 u : ℝ) else 0) * Bd b n l j J U0 u q =
      c * ((if (sPart b u : ℝ) ≤ S then (tauK C0 u : ℝ) else 0) *
        (((b ^ (n - 2 * l) / ((u / sPart b u) * q) + 1 : ℕ) : ℝ) +
          ((b ^ (j - 1 - l) : ℕ) : ℝ) * (1 + Real.log J) / (((u / sPart b u) * q : ℕ) : ℝ))) +
      2 * c * ((if (sPart b u : ℝ) ≤ S then (tauK C0 u : ℝ) else 0) *
        ∑ h ∈ Ico 1 J, tailG 1 (b ^ (j - 1 - l)) (b ^ (n - 2 * l) / ((u / sPart b u) * q) + 1)
          (h * ((u / sPart b u) * q))) := by
    intro q u; unfold Bd; ring
  simp only [hpt, sum_add_distrib, ← mul_sum]
  have hA := partA_sum b n l j C0 J U0 Q0 S hb2 hS hJ
  have hB := partB_sum b n l j C0 J U0 Q0 S hb2 hS
  have hL := large_sum_le b l C0 U0 Q0 J (b ^ (j - 1 - l)) (b ^ (n - 2 * l)) hb hJ hD hU hQ
  have hc0 : 0 ≤ c := by positivity
  have hAB := hB.trans hL
  nlinarith [mul_le_mul_of_nonneg_left hA hc0, mul_le_mul_of_nonneg_left hAB hc0]

end D1220.B3
