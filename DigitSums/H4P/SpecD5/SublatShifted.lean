import DigitSums.H4P.SpecD5.SublatLam
import DigitSums.H4P.SpecD5.SublatDyad
import DigitSums.H4P.SpecD5.SublatFourStep
import DigitSums.H4P.SpecD5.SublatFiber

/-!
# Q13048: `cor:shifted-sublattice-contraction` (Paper 4 App. M), proved.

`ShiftedSublatAt b γ` holds for every `b ≥ 2` and every real `γ` (no non-resonance hypothesis is
needed: only `b⁻³ < λ̄₃ ≤ 1`, i.e. `0 ≤ κ_auto < 1`, enters the constants).
-/

open Finset
open scoped BigOperators

namespace H4P.SpecD5
open H4P.SpecHL

theorem shifted_sublat_at (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : ShiftedSublatAt b γ := by
  intro W r1 K S hr1 hK hS hKr1 hKS φ
  obtain ⟨W0, rfl⟩ : ∃ W0, W = W0 + r1 := ⟨W - r1, by omega⟩
  have hW0 : 1 ≤ W0 := by omega
  simp only [Nat.add_sub_cancel]
  set lam := lambda3bar b γ with hlam
  set κ := kappaAuto b γ with hκ
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) < b := by linarith
  have hlpos : 0 < lam := lt_trans (by positivity) (lambda3bar_gt b hb γ)
  have hκ0 : 0 ≤ κ := kappaAuto_nonneg b hb γ
  have hκ1 : κ < 1 := kappaAuto_lt_one b hb γ
  set c : ℝ := 4 + (W0 : ℝ) * Real.log b with hc
  have hlogb : 0 ≤ Real.log b := Real.log_nonneg hb1.le
  have hcpos : 0 < c := by positivity
  set q : ℝ := (2 : ℝ) ^ κ with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow (by norm_num) hκ0
  have hq2 : q < 2 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hκ1
    simpa [hq] using this
  have hρ : (2 : ℝ) ^ (-(1 - κ)) = q / 2 := by
    rw [hq, Real.rpow_neg (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_one]
    field_simp
  have hρ1 : q / 2 < 1 := by linarith
  have hρ0 : 0 < q / 2 := by linarith
  have hCauto : Cauto b γ = 8 * Real.pi ^ 2 * (b : ℝ) ^ 2 * lam⁻¹ / (1 - q / 2) := by
    unfold Cauto; rw [← hlam, ← hκ, hρ]
  -- Step 1: dyadic majorization, termwise in `u`
  set J := Nat.log 2 S with hJ
  have step1 : ∑ u ∈ range (b ^ W0), ‖ghat b γ W0 (u : ℤ)‖ ^ 2 *
        DS S ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ (W0 + r1) - φ)
      ≤ Real.pi ^ 2 * ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * ∑ u ∈ range (b ^ W0),
          ‖ghat b γ W0 (u : ℤ)‖ ^ 2 * KS (S / 2 ^ j) ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ (W0 + r1) - φ) := by
    calc ∑ u ∈ range (b ^ W0), ‖ghat b γ W0 (u : ℤ)‖ ^ 2 *
            DS S ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ (W0 + r1) - φ)
        ≤ ∑ u ∈ range (b ^ W0), ‖ghat b γ W0 (u : ℤ)‖ ^ 2 *
            (Real.pi ^ 2 * ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j *
              KS (S / 2 ^ j) ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ (W0 + r1) - φ)) := by
          refine Finset.sum_le_sum (fun u _ => ?_)
          exact mul_le_mul_of_nonneg_left (DS_le_dyadic S hS _) (by positivity)
      _ = Real.pi ^ 2 * ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * ∑ u ∈ range (b ^ W0),
          ‖ghat b γ W0 (u : ℤ)‖ ^ 2 * KS (S / 2 ^ j) ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ (W0 + r1) - φ) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun u _ => ?_))
          ring
  -- Step 2: each dyadic term
  have step2 : ∀ j ∈ range (J + 1), ∑ u ∈ range (b ^ W0), ‖ghat b γ W0 (u : ℤ)‖ ^ 2 *
        KS (S / 2 ^ j) ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ (W0 + r1) - φ)
      ≤ 4 * (b : ℝ) ^ 2 * lam⁻¹ * c * (S : ℝ) ^ (-κ) * q ^ (j + 1) := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have h2j : 2 ^ j ≤ S := le_trans (Nat.pow_le_pow_right (by norm_num) hjJ)
      (Nat.pow_log_le_self 2 (by omega))
    set Sj := S / 2 ^ j with hSj
    have hSj1 : 1 ≤ Sj := (Nat.one_le_div_iff (by positivity)).mpr h2j
    have hKSj : K * Sj ≤ b ^ (W0 + r1) :=
      le_trans (Nat.mul_le_mul_left K (Nat.div_le_self S _)) hKS
    have hB := avg_autoA_le b hb γ W0 r1 K Sj
    have hsum := KS_sum_le b hb γ W0 r1 K Sj hW0 hSj1 φ (2 * (b : ℝ) ^ 2 * lam ^ (Nat.log b Sj / 3))
      (fun jj _ => hB jj hSj1 hKr1 hKSj)
    refine hsum.trans ?_
    have hdec := lambda3_decay b hb γ Sj hSj1
    have hSjreal : (S : ℝ) / 2 ^ (j + 1) ≤ (Sj : ℝ) := by
      have hx : (1 : ℝ) ≤ (S : ℝ) / 2 ^ j := by
        rw [le_div_iff₀ (by positivity)]; simpa using (by exact_mod_cast h2j : ((2 ^ j : ℕ) : ℝ) ≤ S)
      have hfl : ((S / 2 ^ j : ℕ) : ℝ) = ⌊(S : ℝ) / 2 ^ j⌋₊ := by
        have := Nat.floor_div_eq_div (K := ℝ) S (2 ^ j)
        push_cast at this
        rw [this]
      have h1 : (1 : ℝ) ≤ (Sj : ℝ) := by exact_mod_cast hSj1
      have h2 : (S : ℝ) / 2 ^ j - 1 < (Sj : ℝ) := by
        rw [hfl]; exact Nat.sub_one_lt_floor _
      rw [pow_succ, ← div_div]
      linarith
    have hpow : (Sj : ℝ) ^ (-κ) ≤ (S : ℝ) ^ (-κ) * q ^ (j + 1) := by
      have h0 : (0 : ℝ) < (S : ℝ) / 2 ^ (j + 1) := by positivity
      have := Real.rpow_le_rpow_of_nonpos h0 hSjreal (by linarith : -κ ≤ 0)
      refine this.trans (le_of_eq ?_)
      rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity) κ,
        Real.rpow_neg (by positivity) κ]
      rw [show ((2 : ℝ) ^ (j + 1)) ^ κ = q ^ (j + 1) by
        rw [hq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]]
      field_simp
    have hq' : 0 ≤ lam ^ (Nat.log b Sj / 3) := by positivity
    calc 2 * (2 * (b : ℝ) ^ 2 * lam ^ (Nat.log b Sj / 3)) * (3 + (W0 : ℝ) * Real.log b)
        ≤ 2 * (2 * (b : ℝ) ^ 2 * (lam⁻¹ * (Sj : ℝ) ^ (-κ))) * c := by
          have h3 : (3 : ℝ) + (W0 : ℝ) * Real.log b ≤ c := by rw [hc]; linarith
          gcongr
      _ ≤ 2 * (2 * (b : ℝ) ^ 2 * (lam⁻¹ * ((S : ℝ) ^ (-κ) * q ^ (j + 1)))) * c := by
          gcongr
      _ = 4 * (b : ℝ) ^ 2 * lam⁻¹ * c * (S : ℝ) ^ (-κ) * q ^ (j + 1) := by ring
  -- Step 3: geometric sum
  have hgeom : ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * q ^ (j + 1) ≤ 2 / (1 - q / 2) := by
    have : ∀ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * q ^ (j + 1) = q * (q / 2) ^ j := by
      intro j _; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    have hg : ∑ j ∈ range (J + 1), (q / 2) ^ j ≤ 1 / (1 - q / 2) := by
      rw [geom_sum_eq (ne_of_lt hρ1), ← neg_div_neg_eq]
      have h0 : 0 ≤ (q / 2) ^ (J + 1) := by positivity
      have e1 : -((q / 2) ^ (J + 1) - 1) = 1 - (q / 2) ^ (J + 1) := by ring
      have e2 : -(q / 2 - 1) = 1 - q / 2 := by ring
      rw [e1, e2]
      have : 0 < 1 - q / 2 := by linarith
      rw [div_le_div_iff_of_pos_right this]
      linarith
    calc q * ∑ j ∈ range (J + 1), (q / 2) ^ j ≤ 2 * (1 / (1 - q / 2)) := by
          have h1 := mul_le_mul hq2.le hg (Finset.sum_nonneg (fun _ _ => by positivity)) (by norm_num)
          exact h1
      _ = 2 / (1 - q / 2) := by ring
  refine step1.trans ?_
  have h3 : ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * ∑ u ∈ range (b ^ W0),
        ‖ghat b γ W0 (u : ℤ)‖ ^ 2 * KS (S / 2 ^ j) ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ (W0 + r1) - φ)
      ≤ ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * (4 * (b : ℝ) ^ 2 * lam⁻¹ * c * (S : ℝ) ^ (-κ) * q ^ (j + 1)) :=
    Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (step2 j hj) (by positivity))
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
  have h4 : ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * (4 * (b : ℝ) ^ 2 * lam⁻¹ * c * (S : ℝ) ^ (-κ) * q ^ (j + 1))
      = (4 * (b : ℝ) ^ 2 * lam⁻¹ * c * (S : ℝ) ^ (-κ)) * ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * q ^ (j + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_); ring
  rw [h4, hCauto]
  have hA : 0 ≤ 4 * (b : ℝ) ^ 2 * lam⁻¹ * c * (S : ℝ) ^ (-κ) := by positivity
  calc Real.pi ^ 2 * ((4 * (b : ℝ) ^ 2 * lam⁻¹ * c * (S : ℝ) ^ (-κ)) *
          ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * q ^ (j + 1))
      ≤ Real.pi ^ 2 * ((4 * (b : ℝ) ^ 2 * lam⁻¹ * c * (S : ℝ) ^ (-κ)) * (2 / (1 - q / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom hA) (by positivity)
    _ = 8 * Real.pi ^ 2 * (b : ℝ) ^ 2 * lam⁻¹ / (1 - q / 2) * c * (S : ℝ) ^ (-κ) := by
        field_simp; ring

end H4P.SpecD5

#print axioms H4P.SpecD5.shifted_sublat_at
