import DigitSums.H1.D1220.B3PCFL23

/-!
# D1220 / (b3): Q13198, `pcjump_poly`: the near-jump `typeIAbs` bound in polylog / saving form
-/

namespace D1220.B3

open SpecB1B5 D1220.B3Div
open scoped BigOperators Classical
open Finset

theorem pcjump_poly (b r n l top rz r0 j C0 U0 Q0 J : ℕ) (δ S Λ μ θ γ : ℝ) (L R : ℕ)
    (hb2 : 2 ≤ b) (hr : 1 ≤ r) (hC0 : 1 ≤ C0) (hl : 2 * l ≤ n) (hj : l + 1 ≤ j) (hjn : j + l ≤ n)
    (hS : S ≤ 2 ^ l) (hJ : 1 ≤ J)
    (hη : (r0 : ℝ) * b * δ ≤ 1 / (2 * (J : ℝ))) (hJD : J ≤ b ^ (j - 1 - l))
    (hU : 1 ≤ U0) (hQ : 1 ≤ Q0)
    (hΛ : 1 ≤ Λ) (hLu : Lg U0 ≤ Λ) (hLq : Lg Q0 ≤ Λ) (hL2 : Lg (2 * J * (U0 * Q0)) ≤ Λ)
    (hLk : ((Nat.log 2 (U0 * Q0) : ℕ) + 1 : ℝ) ≤ Λ) (hT : (((b ^ l).divisors.card : ℕ) : ℝ) ≤ Λ)
    (hlj : 1 + Real.log J ≤ Λ)
    (hμ : 0 ≤ μ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hγ : 0 ≤ γ)
    (hXθ : ((U0 * Q0 : ℕ) : ℝ) ≤ ((b ^ (n - 2 * l) : ℕ) : ℝ) * θ ^ 2)
    (hJ1 : 1 / (J : ℝ) ≤ γ * μ) (hJ2 : 1 / (J : ℝ) ≤ (γ * μ) ^ 2) :
    typeIAbs (radNat (b * r))
      (fun m => if (m / b ^ (n - l) = top ∧ m % b ^ l = rz) ∧ ¬ FarJ b r0 j δ m then 1 else 0)
      (Finset.Ico L R) U0 Q0
      (fun u => if (sPart b u : ℝ) ≤ S then (tauK C0 u : ℝ) else 0)
    ≤ 20 * Real.pi ^ 2 * (1 + γ) * Λ ^ (4 * C0 + 2 * ((C0 + 2) * (C0 + 2)) + 6) *
      (((((b ^ (n - 2 * l) : ℕ) : ℝ) + ((U0 * Q0 : ℕ) : ℝ)) * μ) + ((b ^ (n - 2 * l) : ℕ) : ℝ) * θ) := by
  have hb : 0 < b := by omega
  have h0 := pcjump_bound b r n l top rz r0 j C0 U0 Q0 J δ S L R hb2 hr hl hj hS hJ hη hJD hU hQ
  refine h0.trans ?_
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hDM : ((b ^ (j - 1 - l) : ℕ) : ℝ) ≤ ((b ^ (n - 2 * l) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right hb (by omega)
  have hMz : (0 : ℝ) ≤ ((b ^ (n - 2 * l) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ ((U0 * Q0 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hXM : ((U0 * Q0 : ℕ) : ℝ) ≤ ((b ^ (n - 2 * l) : ℕ) : ℝ) := by
    have : θ ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hMz]
  have hA : (∑ g ∈ (b ^ l).divisors, (tauK C0 g : ℝ)) ≤ Λ ^ C0 :=
    (A_le b l C0 hb hC0).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hT C0)
  have hA0 : 0 ≤ ∑ g ∈ (b ^ l).divisors, (tauK C0 g : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ (((b ^ l).divisors.card : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlj0 : 0 ≤ Real.log J := Real.log_nonneg hJR
  refine final_alg (J : ℝ) _ _ _ (Q0 : ℝ) (U0 : ℝ) (Lg U0) (Lg Q0) (Lg (2 * J * (U0 * Q0)))
    (((Nat.log 2 (U0 * Q0) : ℕ) + 1 : ℝ)) (((b ^ l).divisors.card : ℕ) : ℝ)
    (∑ g ∈ (b ^ l).divisors, (tauK C0 g : ℝ)) Λ μ θ γ (Real.log J) C0 ((C0 + 2) * (C0 + 2))
    hJR hMz hX (Nat.cast_nonneg _) hDM hXM (by push_cast; ring) hΛ hLu hLq hL2 hLk hT hA hlj hlj0
    (one_le_Lg _) (one_le_Lg _) (one_le_Lg _) (by positivity) hT0 hA0 hμ hθ hγ hXθ hJ1 hJ2

end D1220.B3
