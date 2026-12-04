import DigitSums.D8RowB2k

/-!
# D8 Row 3 (`L002`): Swapped Type II Steps 4–6 (`pviv-lem:typeII`)

Proves:
* `typeII_step4`: Step 4 of Lemma `pviv-lem:typeII` (Jackson smoothing + boundary layer via
  `D8RowB2e.Lemma17m`, `D8RowB2j.conv_KJ_approx`, and `D8RowB2k.Fw_const_near`).
* `typeII_step5_inner`: Step 5 Fourier split of the smoothed sum into off-diagonal (`H ≠ 0`,
  bounded via `lemma_OD_first`, `lemma_OD_second`, and `Fmax`) and diagonal (`H = 0`,
  unsmoothed to `DII (1/2)` and summed via `D8RowB2h.sum_EII_half_le`).
* `lemma_typeII`: Full statement of Lemma `pviv-lem:typeII` (Steps 1–6 assembled).
-/

namespace DigitSums.D8RowB2l

open Finset BigOperators ClassicalIneq
open DigitSums.D8Analytic
open DigitSums.D8Analytic5
open DigitSums.D8RowB2b
open DigitSums.D8RowB2e
open DigitSums.D8RowB2h
open DigitSums.D8RowB2i
open DigitSums.D8RowB2j
open DigitSums.D8RowB2k
open DigitSums.D8Windows2
open DigitSums.D8Windows3

private abbrev conj (z : ℂ) : ℂ := starRingEnd ℂ z

/-! ## Helper: `Fw` norm and periodicity -/

theorem Fw_norm_le_one (n ν1 μ2 : ℕ) (c : ℤ) (y : ℕ) : ‖Fw n ν1 μ2 c y‖ ≤ 1 := by
  unfold Fw Vl
  rw [norm_mul, norm_neg_one_pow, norm_neg_one_pow, mul_one]

theorem Fw_periodic (n ν1 μ2 : ℕ) (c : ℤ) (y : ℕ) :
    Fw n ν1 μ2 c (y % 2 ^ μ2) = Fw n ν1 μ2 c y := by
  unfold Fw
  have h1 : (((y % 2 ^ μ2 : ℕ) : ℤ) + 2 ^ ν1 * c) % (2 ^ μ2 : ℤ) =
      ((y : ℤ) + 2 ^ ν1 * c) % (2 ^ μ2 : ℤ) := by
    rw [Int.add_emod, show (((y % 2 ^ μ2 : ℕ) : ℤ) % (2 ^ μ2 : ℤ)) = (y : ℤ) % (2 ^ μ2 : ℤ) by
      exact_mod_cast Nat.mod_mod y (2 ^ μ2), ← Int.add_emod]
  have h2 : Vl n μ2 (y % 2 ^ μ2) = Vl n μ2 y := by
    unfold Vl; congr 1; apply sum_congr rfl; intro j hj
    have hjμ : j ≤ μ2 := by simp only [mem_Ico] at hj; omega
    exact bor_eq_of_mod_eq n j (y % 2 ^ μ2) y (Nat.mod_mod_of_dvd y (pow_dvd_pow 2 hjμ))
  rw [h1, h2]

/-! ## Part 1: Step 4 (Jackson smoothing & boundary layer via `Lemma17m`) -/

set_option maxHeartbeats 800000 in
/-- **Step 4 of Lemma `pviv-lem:typeII`**: replacing `F_ω` by `conv_KJ N0 J F_ω` alters
`∑_{B < b ≤ 2B - qs} |∑_{a ∈ I'(b,r,s)} F_1(ab + bdr) F_0(ab)|` by at most `80 * A * B * L * 2^{-ρ}`. -/
theorem typeII_step4 (h17m : Lemma17m) (L n τ ρ σ2 μ ν x r s : ℕ)
    (hL : 200 ≤ L) (hρ : 24 ≤ ρ) (hτ : 4 ≤ τ) (h2τ : 2 * τ + 2 ≤ ρ)
    (hμν : μ ≤ ν) (hνσ : ν ≤ σ2) (hμ38 : 38 * ρ ≤ μ)
    (hμν_lo : L - τ - 2 ≤ μ + ν) (hμν_hi : μ + ν ≤ L + 1)
    (hE' : σ2 + ρ + 40 * ρ ≤ L) (hr : r ∈ Ico 1 (2 ^ ρ)) (hs : s ∈ Ico 1 (2 ^ (ρ / 2))) :
    let A := 2 ^ (μ - 1)
    let B := 2 ^ (ν - 1)
    let d := 2 ^ (σ2 - ν)
    let ν1 := ν - 2 * ρ
    let q := 2 ^ ν1
    let μ2 := σ2 + 2 * ρ + 2
    let N0 := 2 ^ μ2
    let Q0 := 2 ^ (μ2 - ν1)
    let J := Q0 * 2 ^ (2 * ρ - 1)
    ∑ b ∈ Ioc B (2 * B - q * s),
        |‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
            Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ))) (a * b + b * d * r) *
            Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ)) (a * b)‖ -
         ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
            conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ)))) (a * b + b * d * r) *
            conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ))) (a * b)‖| ≤
      80 * (A : ℝ) * (B : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
  intro A B d ν1 q μ2 N0 Q0 J
  set T := 2 ^ (ν1 - ρ)
  set j := L - (μ + ν)
  have hj_le : j ≤ τ + 2 := by omega
  have hν1_ge : 36 * ρ ≤ ν1 := by omega
  have hN0_8 : 8 ≤ N0 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ μ2 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hJ1 : 1 ≤ J := Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow
  have h4J : 4 * J < N0 := by
    have h1 : 4 * J = 2 ^ (μ2 - ν1 + 2 * ρ + 1) := by
      simp only [J, Q0]
      rw [show 4 = 2 ^ 2 by norm_num, mul_comm (2 ^ 2), mul_assoc, ← pow_add, ← pow_add]
      congr 1; omega
    rw [h1]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hT2 : 2 ≤ T := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (ν1 - ρ) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2TN : 2 * T ≤ N0 := by
    have h1 : 2 * T = 2 ^ (ν1 - ρ + 1) := by simp only [T]; rw [← pow_succ']
    rw [h1]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  -- `N0 / (J * T) = 2^{1 - ρ}`, so `(1 / 3) * (N0 / (J * T))^3 ≤ 4 * 2^{-3ρ}`
  have hNJT : (N0 : ℝ) / ((J : ℝ) * (T : ℝ)) = (2 : ℝ) ^ (1 - (ρ : ℝ)) := by
    have hJT : N0 * 2 ^ (ρ - 1) = J * T := by
      simp only [J, Q0, T, N0]
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have hJTR : (N0 : ℝ) * (2 : ℝ) ^ (ρ - 1) = (J : ℝ) * (T : ℝ) := by exact_mod_cast hJT
    have hpow : (2 : ℝ) ^ (1 - (ρ : ℝ)) = ((2 : ℝ) ^ (ρ - 1))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      congr 1; rw [Nat.cast_sub (by omega : 1 ≤ ρ)]; push_cast; ring
    rw [hpow, ← one_div, div_eq_div_iff (by positivity) (by positivity), one_mul]
    linarith
  have htail_le : 1 / 3 * ((N0 : ℝ) / ((J : ℝ) * (T : ℝ))) ^ 3 ≤ 4 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := by
    rw [hNJT, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h3 : (2 : ℝ) ^ ((1 - (ρ : ℝ)) * (3 : ℕ)) = 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := by
      push_cast
      rw [show (1 - (ρ : ℝ)) * 3 = 3 + -(3 * (ρ : ℝ)) by ring, Real.rpow_add (by norm_num)]
      norm_num
    rw [h3]
    have : 0 ≤ (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := by positivity
    linarith
  -- Boundary layer predicate
  set Lbad : ℕ → Prop := fun y =>
    dn ((y : ℝ) / 2 ^ ν1) ≤ (2 : ℝ)⁻¹ ^ ρ ∨ dn (((y : ℤ) - n : ℝ) / 2 ^ ν1) ≤ (2 : ℝ)⁻¹ ^ ρ
  classical
  -- Pointwise smoothing error
  have hpt_err : ∀ (c : ℤ) (y : ℕ), ¬ Lbad y →
      ‖conv_KJ N0 J (Fw n ν1 μ2 c) y - Fw n ν1 μ2 c y‖ ≤ 4 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := by
    intro c y hnb
    have h1 : (2 : ℝ)⁻¹ ^ ρ < dn ((y : ℝ) / 2 ^ ν1) := by
      by_contra hle; push Not at hle; exact hnb (Or.inl hle)
    have h2 : (2 : ℝ)⁻¹ ^ ρ < dn (((y : ℤ) - n : ℝ) / 2 ^ ν1) := by
      by_contra hle; push Not at hle; exact hnb (Or.inr hle)
    rw [← Fw_periodic n ν1 μ2 c y]
    refine (conv_KJ_approx N0 J T hN0_8 hJ1 h4J hT2 h2TN (Fw n ν1 μ2 c)
      (fun x _ => Fw_norm_le_one n ν1 μ2 c x) y (fun t ht htT =>
        Fw_const_near n ν1 μ2 ρ (by omega) (by omega) (by omega) c y h1 h2 t (mem_range.1 ht) htT)).trans htail_le
  -- Bound the sum of absolute differences by `8 * 2^{-3ρ} * A * B + 2 * (#bad y0 + #bad y1)`
  have hdiff_tot : ∑ b ∈ Ioc B (2 * B - q * s),
        |‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
            Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ))) (a * b + b * d * r) *
            Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ)) (a * b)‖ -
         ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
            conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ)))) (a * b + b * d * r) *
            conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ))) (a * b)‖| ≤
      8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) * (A : ℝ) * (B : ℝ) +
      2 * (∑ b ∈ Ico B (2 * B), ∑ a ∈ Ioc A (2 * A), (if Lbad (a * b) then (1 : ℝ) else 0) +
           ∑ b ∈ Ico B (2 * B), ∑ a ∈ Ioc A (2 * A), (if Lbad (a * b + b * d * r) then (1 : ℝ) else 0)) := by
    have hsub_b : Ioc B (2 * B - q * s) ⊆ Ico B (2 * B) := by
      intro b hb; simp only [mem_Ioc, mem_Ico] at hb ⊢
      have hqs1 : 1 ≤ q * s := Nat.mul_pos Nat.one_le_two_pow (mem_Ico.1 hs).1
      omega
    calc _ ≤ ∑ b ∈ Ioc B (2 * B - q * s), ∑ a ∈ Ioc A (2 * A),
            (8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) +
              (if Lbad (a * b) then (2 : ℝ) else 0) +
              (if Lbad (a * b + b * d * r) then (2 : ℝ) else 0)) := by
          apply sum_le_sum; intro b hb
          refine (abs_norm_sub_norm_le _ _).trans ?_
          rw [← sum_sub_distrib]
          refine (norm_sum_le _ _).trans ?_
          refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)).trans ?_
          apply sum_le_sum; intro a ha
          set F1 := Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ)))
          set F0 := Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ))
          set G1 := conv_KJ N0 J F1
          set G0 := conv_KJ N0 J F0
          have hF1 : ‖F1 (a * b + b * d * r)‖ ≤ 1 := Fw_norm_le_one _ _ _ _ _
          have hF0 : ‖F0 (a * b)‖ ≤ 1 := Fw_norm_le_one _ _ _ _ _
          have hG1 : ‖G1 (a * b + b * d * r)‖ ≤ 1 := conv_KJ_norm_le_one N0 J hN0_8 hJ1 h4J F1 (fun u _ => Fw_norm_le_one _ _ _ _ _) _
          have hG0 : ‖G0 (a * b)‖ ≤ 1 := conv_KJ_norm_le_one N0 J hN0_8 hJ1 h4J F0 (fun u _ => Fw_norm_le_one _ _ _ _ _) _
          by_cases hbad0 : Lbad (a * b)
          · rw [if_pos hbad0]
            have h2 : ‖F1 (a * b + b * d * r) * F0 (a * b) - G1 (a * b + b * d * r) * G0 (a * b)‖ ≤ 2 := by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_mul, norm_mul]
              have : ‖F1 (a * b + b * d * r)‖ * ‖F0 (a * b)‖ ≤ 1 := by
                calc _ ≤ 1 * 1 := mul_le_mul hF1 hF0 (norm_nonneg _) (by norm_num)
                  _ = 1 := one_mul 1
              have : ‖G1 (a * b + b * d * r)‖ * ‖G0 (a * b)‖ ≤ 1 := by
                calc _ ≤ 1 * 1 := mul_le_mul hG1 hG0 (norm_nonneg _) (by norm_num)
                  _ = 1 := one_mul 1
              linarith
            have h3 : 0 ≤ (if Lbad (a * b + b * d * r) then (2 : ℝ) else 0) := by split_ifs <;> norm_num
            have h4 : 0 ≤ 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := by positivity
            linarith
          · by_cases hbad1 : Lbad (a * b + b * d * r)
            · rw [if_neg hbad0, if_pos hbad1]
              have h2 : ‖F1 (a * b + b * d * r) * F0 (a * b) - G1 (a * b + b * d * r) * G0 (a * b)‖ ≤ 2 := by
                refine (norm_sub_le _ _).trans ?_
                rw [norm_mul, norm_mul]
                have : ‖F1 (a * b + b * d * r)‖ * ‖F0 (a * b)‖ ≤ 1 :=
                  (mul_le_mul hF1 hF0 (norm_nonneg _) (by norm_num)).trans (by norm_num)
                have : ‖G1 (a * b + b * d * r)‖ * ‖G0 (a * b)‖ ≤ 1 :=
                  (mul_le_mul hG1 hG0 (norm_nonneg _) (by norm_num)).trans (by norm_num)
                linarith
              have h4 : 0 ≤ 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := by positivity
              linarith
            · rw [if_neg hbad0, if_neg hbad1, add_zero, add_zero]
              have he1 := hpt_err ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ))) (a * b + b * d * r) hbad1
              have he0 := hpt_err ((s : ℤ) * (a % Q0 : ℕ)) (a * b) hbad0
              rw [show F1 (a * b + b * d * r) * F0 (a * b) - G1 (a * b + b * d * r) * G0 (a * b) =
                (F1 (a * b + b * d * r) - G1 (a * b + b * d * r)) * F0 (a * b) +
                G1 (a * b + b * d * r) * (F0 (a * b) - G0 (a * b)) by ring]
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul, norm_sub_rev (F1 _), norm_sub_rev (F0 _)]
              have h1' : ‖G1 (a * b + b * d * r) - F1 (a * b + b * d * r)‖ * ‖F0 (a * b)‖ ≤
                  4 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) :=
                (mul_le_of_le_one_right (norm_nonneg _) hF0).trans he1
              have h0' : ‖G1 (a * b + b * d * r)‖ * ‖G0 (a * b) - F0 (a * b)‖ ≤
                  4 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) :=
                (mul_le_of_le_one_left (norm_nonneg _) hG1).trans he0
              linarith
      _ ≤ ∑ b ∈ Ico B (2 * B), ∑ a ∈ Ioc A (2 * A),
            (8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) +
              (if Lbad (a * b) then (2 : ℝ) else 0) +
              (if Lbad (a * b + b * d * r) then (2 : ℝ) else 0)) :=
          sum_le_sum_of_subset_of_nonneg hsub_b (fun b _ _ => sum_nonneg (fun a _ => by
            have h0 : 0 ≤ 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := by positivity
            have h1 : 0 ≤ (if Lbad (a * b) then (2 : ℝ) else 0) := by split_ifs <;> norm_num
            have h2 : 0 ≤ (if Lbad (a * b + b * d * r) then (2 : ℝ) else 0) := by split_ifs <;> norm_num
            linarith))
      _ = 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) * (A : ℝ) * (B : ℝ) +
          2 * (∑ b ∈ Ico B (2 * B), ∑ a ∈ Ioc A (2 * A), (if Lbad (a * b) then (1 : ℝ) else 0) +
               ∑ b ∈ Ico B (2 * B), ∑ a ∈ Ioc A (2 * A), (if Lbad (a * b + b * d * r) then (1 : ℝ) else 0)) := by
          simp_rw [sum_add_distrib]
          have hc : ∑ _b ∈ Ico B (2 * B), ∑ _a ∈ Ioc A (2 * A), (8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ)))) =
              8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) * (A : ℝ) * (B : ℝ) := by
            simp [Nat.card_Ico, Nat.card_Ioc, show 2 * B - B = B by omega, show 2 * A - A = A by omega]; ring
          have h2a : ∀ P : ℕ → ℕ → Prop, [∀ b a, Decidable (P b a)] →
              ∑ b ∈ Ico B (2 * B), ∑ a ∈ Ioc A (2 * A), (if P b a then (2 : ℝ) else 0) =
              2 * ∑ b ∈ Ico B (2 * B), ∑ a ∈ Ioc A (2 * A), (if P b a then (1 : ℝ) else 0) := by
            intro P _; rw [mul_sum]; apply sum_congr rfl; intro b _
            rw [mul_sum]; apply sum_congr rfl; intro a _; split_ifs <;> ring
          rw [hc, h2a (fun b a => Lbad (a * b)), h2a (fun b a => Lbad (a * b + b * d * r))]; ring
  -- Apply `h17m : Lemma17m` for each of the 4 conditions `(ω, ε)`
  have h17_one : ∀ (ashift : ℕ → ℤ),
      ∑ b ∈ Ico B (2 * B), ∑ a ∈ Ioc A (2 * A),
          (if dn ((((a - (A + 1) : ℕ) : ℝ) * (b : ℝ) + (ashift b : ℝ)) / 2 ^ ν1) ≤ (2 : ℝ)⁻¹ ^ ρ then (1 : ℝ) else 0) ≤
        9 * (A : ℝ) * (B : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    intro ashift
    set Lstar := L - j - 4
    have hA1 : 1 ≤ A := Nat.one_le_two_pow
    have hLstar : 2 ^ Lstar ≤ 2 ^ (ν - 1) * A := by
      have h1 : 2 ^ (ν - 1) * A = 2 ^ (μ + ν - 2) := by
        simp only [A]; rw [← pow_add]; congr 1; omega
      rw [h1]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h17 := h17m (ν - 1) A Lstar ν1 ρ hA1 hLstar (by omega) (by omega) ashift
    have hBA_pos : (0 : ℝ) < (2 ^ (ν - 1) : ℝ) * A := by positivity
    have h17' : ∑ b ∈ Ico B (2 * B),
          (((range A).filter (fun m : ℕ => dn (((m : ℝ) * (b : ℝ) + (ashift b : ℝ)) / 2 ^ ν1) ≤ (2 : ℝ)⁻¹ ^ ρ)).card : ℝ) ≤
        ((B : ℝ) * (A : ℝ)) *
          (5 / 2 ^ ρ + 5 * ρ / 2 ^ ν1 + 5 / B + 10 * ν1 / A + 10 * ν1 * 2 ^ ν1 / 2 ^ Lstar) := by
      have hB_eq : (B : ℝ) = (2 : ℝ) ^ (ν - 1) := by simp [B]
      rw [one_div, inv_mul_le_iff₀ hBA_pos] at h17
      change ∑ b ∈ Ico (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1)), _ ≤ _
      simpa [hB_eq, mul_comm] using h17
    -- Reindex `a ∈ Ioc A (2A)` to `m = a - (A + 1) ∈ range A`
    have hreidx : ∑ b ∈ Ico B (2 * B), ∑ a ∈ Ioc A (2 * A),
          (if dn ((((a - (A + 1) : ℕ) : ℝ) * (b : ℝ) + (ashift b : ℝ)) / 2 ^ ν1) ≤ (2 : ℝ)⁻¹ ^ ρ then (1 : ℝ) else 0) =
        ∑ b ∈ Ico B (2 * B),
          (((range A).filter (fun m : ℕ => dn (((m : ℝ) * (b : ℝ) + (ashift b : ℝ)) / 2 ^ ν1) ≤ (2 : ℝ)⁻¹ ^ ρ)).card : ℝ) := by
      apply sum_congr rfl; intro b _
      rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
      apply Finset.sum_bij (fun a _ => a - (A + 1))
      · intro a ha; simp only [mem_Ioc, mem_range] at ha ⊢; omega
      · intro a1 ha1 a2 ha2 h; simp only [mem_Ioc] at ha1 ha2; omega
      · intro m hm; simp only [mem_range] at hm
        refine ⟨A + 1 + m, by simp only [mem_Ioc]; omega, by omega⟩
      · intro a _; simp
    rw [hreidx]
    refine h17'.trans ?_
    -- Bound each of the 5 terms in the bracket by `c * L * 2^{-ρ}` (total `≤ 9 * L * 2^{-ρ}`)
    have hinv : (1 : ℝ) / (2 : ℝ) ^ ρ = (2 : ℝ) ^ (-(ρ : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    have h2ρ_pos : (0 : ℝ) < (2 : ℝ) ^ ρ := by positivity
    have hterm1 : (5 : ℝ) / 2 ^ ρ ≤ 5 * (2 : ℝ) ^ (-(ρ : ℝ)) := by rw [div_eq_mul_one_div, hinv]
    have hterm2 : 5 * (ρ : ℝ) / 2 ^ ν1 ≤ (2 : ℝ) ^ (-(ρ : ℝ)) := by
      rw [← hinv, div_le_div_iff₀ (by positivity) h2ρ_pos, one_mul]
      have h1 : 5 * ρ * 2 ^ ρ ≤ 2 ^ ν1 := by
        have h5 : 5 * ρ ≤ 2 ^ (35 * ρ) := by
          have : 5 * ρ ≤ 35 * ρ := by omega
          exact this.trans (Nat.lt_two_pow_self).le
        calc 5 * ρ * 2 ^ ρ ≤ 2 ^ (35 * ρ) * 2 ^ ρ := Nat.mul_le_mul_right _ h5
          _ = 2 ^ (36 * ρ) := by rw [← pow_add]; congr 1; omega
          _ ≤ 2 ^ ν1 := Nat.pow_le_pow_right (by norm_num) hν1_ge
      exact_mod_cast h1
    have hterm3 : (5 : ℝ) / B ≤ (2 : ℝ) ^ (-(ρ : ℝ)) := by
      rw [← hinv, div_le_div_iff₀ (by positivity) h2ρ_pos, one_mul]
      have h1 : 5 * 2 ^ ρ ≤ B := by
        calc 5 * 2 ^ ρ ≤ 2 ^ 3 * 2 ^ ρ := Nat.mul_le_mul_right _ (by norm_num)
          _ = 2 ^ (ρ + 3) := by rw [← pow_add]; congr 1; omega
          _ ≤ 2 ^ (ν - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast h1
    have hterm4 : 10 * (ν1 : ℝ) / A ≤ (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
      rw [← hinv, mul_one_div, div_le_div_iff₀ (by positivity) h2ρ_pos]
      have h1 : 10 * ν1 * 2 ^ ρ ≤ L * A := by
        have hνL : ν1 ≤ L := by omega
        have h10 : 10 * 2 ^ ρ ≤ A := by
          calc 10 * 2 ^ ρ ≤ 2 ^ 4 * 2 ^ ρ := Nat.mul_le_mul_right _ (by norm_num)
            _ = 2 ^ (ρ + 4) := by rw [← pow_add]; congr 1; omega
            _ ≤ 2 ^ (μ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 10 * ν1 * 2 ^ ρ = ν1 * (10 * 2 ^ ρ) := by ring
          _ ≤ L * A := Nat.mul_le_mul hνL h10
      exact_mod_cast h1
    have hterm5 : 10 * (ν1 : ℝ) * 2 ^ ν1 / 2 ^ Lstar ≤ (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
      rw [← hinv, mul_one_div, div_le_div_iff₀ (by positivity) h2ρ_pos]
      have h1 : 10 * ν1 * 2 ^ ν1 * 2 ^ ρ ≤ L * 2 ^ Lstar := by
        have hνL : ν1 ≤ L := by omega
        have h10 : 10 * 2 ^ ν1 * 2 ^ ρ ≤ 2 ^ Lstar := by
          calc 10 * 2 ^ ν1 * 2 ^ ρ ≤ 2 ^ 4 * 2 ^ ν1 * 2 ^ ρ :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
            _ = 2 ^ (ν1 + ρ + 4) := by rw [← pow_add, ← pow_add]; congr 1; omega
            _ ≤ 2 ^ Lstar := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 10 * ν1 * 2 ^ ν1 * 2 ^ ρ = ν1 * (10 * 2 ^ ν1 * 2 ^ ρ) := by ring
          _ ≤ L * 2 ^ Lstar := Nat.mul_le_mul hνL h10
      exact_mod_cast h1
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    have h2ρ_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(ρ : ℝ)) := by positivity
    have hbr : 5 / 2 ^ ρ + 5 * (ρ : ℝ) / 2 ^ ν1 + 5 / B + 10 * (ν1 : ℝ) / A +
        10 * (ν1 : ℝ) * 2 ^ ν1 / 2 ^ Lstar ≤ 9 * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
      nlinarith
    calc ((B : ℝ) * (A : ℝ)) * _
        ≤ ((B : ℝ) * (A : ℝ)) * (9 * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = _ := by ring
  -- Bound the two `Lbad` sums via 4 applications of `h17_one`
  have hbad0 : ∑ b ∈ Ico B (2 * B), ∑ a ∈ Ioc A (2 * A), (if Lbad (a * b) then (1 : ℝ) else 0) ≤
      18 * (A : ℝ) * (B : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    let ash1 : ℕ → ℤ := fun b => (((A + 1) * b : ℕ) : ℤ)
    let ash2 : ℕ → ℤ := fun b => (((A + 1) * b : ℕ) : ℤ) - n
    have hle : ∑ b ∈ Ico B (2 * B), ∑ a ∈ Ioc A (2 * A), (if Lbad (a * b) then (1 : ℝ) else 0) ≤
        ∑ b ∈ Ico B (2 * B), ∑ a ∈ Ioc A (2 * A),
          (if dn ((((a - (A + 1) : ℕ) : ℝ) * (b : ℝ) + (ash1 b : ℝ)) / 2 ^ ν1) ≤ (2 : ℝ)⁻¹ ^ ρ then (1 : ℝ) else 0) +
        ∑ b ∈ Ico B (2 * B), ∑ a ∈ Ioc A (2 * A),
          (if dn ((((a - (A + 1) : ℕ) : ℝ) * (b : ℝ) + (ash2 b : ℝ)) / 2 ^ ν1) ≤ (2 : ℝ)⁻¹ ^ ρ then (1 : ℝ) else 0) := by
      rw [← sum_add_distrib]
      apply sum_le_sum; intro b _
      rw [← sum_add_distrib]
      apply sum_le_sum; intro a ha
      have ha1 : A + 1 ≤ a := by simp only [mem_Ioc] at ha; omega
      have haeq1 : (((a - (A + 1) : ℕ) : ℝ) * (b : ℝ) + (ash1 b : ℝ)) = ((a * b : ℕ) : ℝ) := by
        simp only [ash1]; push_cast [Nat.cast_sub ha1]; ring
      have haeq2 : (((a - (A + 1) : ℕ) : ℝ) * (b : ℝ) + (ash2 b : ℝ)) = (((a * b : ℕ) : ℤ) - n : ℝ) := by
        simp only [ash2]; push_cast [Nat.cast_sub ha1]; ring
      rw [haeq1, haeq2]
      simp only [Lbad]
      split_ifs with h1 h2 h3 <;> try norm_num
      rcases h1 with h | h <;> contradiction
    linarith [h17_one ash1, h17_one ash2]
  have hbad1 : ∑ b ∈ Ico B (2 * B), ∑ a ∈ Ioc A (2 * A), (if Lbad (a * b + b * d * r) then (1 : ℝ) else 0) ≤
      18 * (A : ℝ) * (B : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    let ash1 : ℕ → ℤ := fun b => (((A + 1) * b + b * d * r : ℕ) : ℤ)
    let ash2 : ℕ → ℤ := fun b => (((A + 1) * b + b * d * r : ℕ) : ℤ) - n
    have hle : ∑ b ∈ Ico B (2 * B), ∑ a ∈ Ioc A (2 * A), (if Lbad (a * b + b * d * r) then (1 : ℝ) else 0) ≤
        ∑ b ∈ Ico B (2 * B), ∑ a ∈ Ioc A (2 * A),
          (if dn ((((a - (A + 1) : ℕ) : ℝ) * (b : ℝ) + (ash1 b : ℝ)) / 2 ^ ν1) ≤ (2 : ℝ)⁻¹ ^ ρ then (1 : ℝ) else 0) +
        ∑ b ∈ Ico B (2 * B), ∑ a ∈ Ioc A (2 * A),
          (if dn ((((a - (A + 1) : ℕ) : ℝ) * (b : ℝ) + (ash2 b : ℝ)) / 2 ^ ν1) ≤ (2 : ℝ)⁻¹ ^ ρ then (1 : ℝ) else 0) := by
      rw [← sum_add_distrib]
      apply sum_le_sum; intro b _
      rw [← sum_add_distrib]
      apply sum_le_sum; intro a ha
      have ha1 : A + 1 ≤ a := by simp only [mem_Ioc] at ha; omega
      have haeq1 : (((a - (A + 1) : ℕ) : ℝ) * (b : ℝ) + (ash1 b : ℝ)) = ((a * b + b * d * r : ℕ) : ℝ) := by
        simp only [ash1]; push_cast [Nat.cast_sub ha1]; ring
      have haeq2 : (((a - (A + 1) : ℕ) : ℝ) * (b : ℝ) + (ash2 b : ℝ)) = (((a * b + b * d * r : ℕ) : ℤ) - n : ℝ) := by
        simp only [ash2]; push_cast [Nat.cast_sub ha1]; ring
      rw [haeq1, haeq2]
      simp only [Lbad]
      split_ifs with h1 h2 h3 <;> try norm_num
      rcases h1 with h | h <;> contradiction
    linarith [h17_one ash1, h17_one ash2]
  have h3ρ : (2 : ℝ) ^ (-(3 * (ρ : ℝ))) ≤ (2 : ℝ) ^ (-(ρ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : (0 : ℝ) ≤ ρ := by positivity
      linarith)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have h8 : 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) * (A : ℝ) * (B : ℝ) ≤
      8 * (A : ℝ) * (B : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    have hAB0 : 0 ≤ (A : ℝ) * (B : ℝ) := by positivity
    have h2ρ0 : 0 ≤ (2 : ℝ) ^ (-(ρ : ℝ)) := by positivity
    have h1 : 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) ≤ 8 * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hAB0
    linarith
  linarith

end DigitSums.D8RowB2l

#print axioms DigitSums.D8RowB2l.Fw_norm_le_one
#print axioms DigitSums.D8RowB2l.Fw_periodic
#print axioms DigitSums.D8RowB2l.typeII_step4
