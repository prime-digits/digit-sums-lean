import DigitSums.H1.D1220.B3PCFL17

/-!
# D1220 / (b3): Q13198, class sum as a weighted count; per-pair bound `Bd(u,q)`
-/

namespace D1220.B3

open SpecB1B5 D1220.B3Div
open scoped BigOperators Classical
open Finset

theorem classSum_eq (P : ℕ → Prop) [DecidablePred P] (I : Finset ℕ) (U0 : ℕ) (wt : ℕ → ℝ) (q a : ℕ) :
    classSum (fun m => if P m then 1 else 0) I U0 wt q a =
      ∑ u ∈ (Finset.Icc 1 U0).filter (fun u => Nat.Coprime u q),
        wt u * ((I.filter (fun m => P m ∧ u ∣ m ∧ m % q = a % q)).card : ℝ) := by
  unfold classSum
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [card_filter, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  by_cases h1 : P m <;> by_cases h2 : u ∣ m ∧ m % q = a % q <;> simp [h1, h2]

/-- The per-pair bound. -/
noncomputable def Bd (b n l j J U0 : ℕ) (u q : ℕ) : ℝ :=
  Real.pi ^ 2 / (4 * (J : ℝ)) *
    (((b ^ (n - 2 * l) / ((u / sPart b u) * q) + 1 : ℕ) : ℝ) +
      ((b ^ (j - 1 - l) : ℕ) : ℝ) * (1 + Real.log J) / (((u / sPart b u) * q : ℕ) : ℝ) +
      2 * ∑ h ∈ Ico 1 J, tailG 1 (b ^ (j - 1 - l)) (b ^ (n - 2 * l) / ((u / sPart b u) * q) + 1)
        (h * ((u / sPart b u) * q)))

theorem Bd_nonneg (b n l j J U0 u q : ℕ) (hJ : 1 ≤ J) : 0 ≤ Bd b n l j J U0 u q := by
  unfold Bd
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hlog : 0 ≤ Real.log J := Real.log_nonneg hJR
  have : 0 ≤ ∑ h ∈ Ico 1 J, tailG 1 (b ^ (j - 1 - l)) (b ^ (n - 2 * l) / ((u / sPart b u) * q) + 1)
        (h * ((u / sPart b u) * q)) := sum_nonneg fun _ _ => tailG_nonneg _ _ _ _
  positivity

theorem cnt_le_Bd (b n l top rz r0 j u q a J U0 : ℕ) (δ : ℝ) (hb2 : 2 ≤ b) (hl : 2 * l ≤ n)
    (hj : l + 1 ≤ j) (hq : 0 < q) (hu0 : 0 < u) (hg : sPart b u ∣ b ^ l)
    (hqb : Nat.Coprime q b) (huq : Nat.Coprime u q) (hJ : 1 ≤ J)
    (hη : (r0 : ℝ) * b * δ ≤ 1 / (2 * (J : ℝ))) (hJD : J ≤ b ^ (j - 1 - l)) (L R : ℕ) :
    ((((Finset.Ico L R).filter (fun m : ℕ =>
        (m / b ^ (n - l) = top ∧ m % b ^ l = rz) ∧ ¬ FarJ b r0 j δ m ∧ u ∣ m ∧
          m % q = a % q)).card : ℕ) : ℝ) ≤ Bd b n l j J U0 u q := by
  have hb : 0 < b := by omega
  have hg0 : 0 < sPart b u := Nat.gcd_pos_of_pos_left _ hu0
  have hgu : sPart b u ∣ u := Nat.gcd_dvd_left _ _
  have hu : u = sPart b u * (u / sPart b u) := (Nat.mul_div_cancel' hgu).symm
  have hu'b : Nat.Coprime (u / sPart b u) b := cofactor_coprime b u hb2 hu0
  have hlog : 0 ≤ Real.log J := Real.log_nonneg (by exact_mod_cast hJ)
  have hT : 0 ≤ ∑ h ∈ Ico 1 J, tailG 1 (b ^ (j - 1 - l)) (b ^ (n - 2 * l) / ((u / sPart b u) * q) + 1)
        (h * ((u / sPart b u) * q)) := sum_nonneg fun _ _ => tailG_nonneg _ _ _ _
  have hD0 : (0 : ℝ) ≤ ((b ^ (j - 1 - l) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hP : 0 < (u / sPart b u) * q := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hu0 hgu) hg0) hq
  have hPR : (0 : ℝ) < (((u / sPart b u) * q : ℕ) : ℝ) := by exact_mod_cast hP
  have hpi : 0 ≤ Real.pi ^ 2 / (4 * (J : ℝ)) := by positivity
  have hsmall0 : 0 ≤ ((b ^ (j - 1 - l) : ℕ) : ℝ) * (1 + Real.log J) / (((u / sPart b u) * q : ℕ) : ℝ) := by
    positivity
  by_cases hsm : 2 * J * ((u / sPart b u) * q) ≤ b ^ (j - 1 - l)
  · have h := near_m_small b n l top rz r0 j u q a (sPart b u) (u / sPart b u) J δ hb hl hj hq hu0 hu hg hg0
      hu'b huq hqb hJ hη L R hsm
    refine h.trans ?_
    unfold Bd
    refine mul_le_mul_of_nonneg_left ?_ hpi
    linarith
  · have h := near_m_large b n l top rz r0 j u q a (sPart b u) (u / sPart b u) J δ hb hl hj hq hu0 hu hg hg0
      hu'b huq hqb hJ hη L R hJD
    refine h.trans ?_
    unfold Bd
    refine mul_le_mul_of_nonneg_left ?_ hpi
    linarith

end D1220.B3
