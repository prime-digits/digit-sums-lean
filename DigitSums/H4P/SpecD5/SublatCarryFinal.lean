import DigitSums.H4P.SpecD5.SublatCarryContr

/-!
# Q13145: `Spec_thm_carry_contraction` (Paper 4 App. M, `thm:carry-contraction`), proved.

Clause (ii) is `KS_sum_clause_ii` (SublatCarryContr). Clause (i), second inequality and clause (iii)
follow from the dyadic majorization `D_S ≤ π² ∑ 2^{-j} K_{S/2^j}` applied to clause (ii), and for
`KS > b^W` from the paper's reduction (`K > b^W`: Parseval; `K ≤ b^W < KS`: `S' = ⌊b^W/K⌋`).
-/

open Finset
open scoped BigOperators

namespace H4P.SpecD5
open H4P.SpecHL

/-- `DS`-sum in the range `KS ≤ b^W`, with the half constant `Cauto/2`. -/
theorem DS_sum_half (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W K S : ℕ) (hS : 1 ≤ S) (hK : 1 ≤ K)
    (hKS : K * S ≤ b ^ W) (φ : ℝ) :
    ∑ u ∈ range (b ^ W), ‖ghat b γ W (u : ℤ)‖ ^ 2 *
        DS S ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ W - φ)
      ≤ Cauto b γ / 2 * (S : ℝ) ^ (-kappaAuto b γ) := by
  set lam := lambda3bar b γ with hlam
  set κ := kappaAuto b γ with hκ
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hlpos : 0 < lam := lt_trans (by positivity) (lambda3bar_gt b hb γ)
  have hκ0 : 0 ≤ κ := kappaAuto_nonneg b hb γ
  have hκ1 : κ < 1 := kappaAuto_lt_one b hb γ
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
  set J := Nat.log 2 S with hJ
  have step1 : ∑ u ∈ range (b ^ W), ‖ghat b γ W (u : ℤ)‖ ^ 2 *
        DS S ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ W - φ)
      ≤ Real.pi ^ 2 * ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * ∑ u ∈ range (b ^ W),
          ‖ghat b γ W (u : ℤ)‖ ^ 2 * KS (S / 2 ^ j) ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ W - φ) := by
    calc ∑ u ∈ range (b ^ W), ‖ghat b γ W (u : ℤ)‖ ^ 2 *
            DS S ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ W - φ)
        ≤ ∑ u ∈ range (b ^ W), ‖ghat b γ W (u : ℤ)‖ ^ 2 *
            (Real.pi ^ 2 * ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j *
              KS (S / 2 ^ j) ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ W - φ)) := by
          refine Finset.sum_le_sum (fun u _ => ?_)
          exact mul_le_mul_of_nonneg_left (DS_le_dyadic S hS _) (by positivity)
      _ = Real.pi ^ 2 * ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * ∑ u ∈ range (b ^ W),
          ‖ghat b γ W (u : ℤ)‖ ^ 2 * KS (S / 2 ^ j) ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ W - φ) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun u _ => ?_))
          ring
  have step2 : ∀ j ∈ range (J + 1), ∑ u ∈ range (b ^ W), ‖ghat b γ W (u : ℤ)‖ ^ 2 *
        KS (S / 2 ^ j) ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ W - φ)
      ≤ 2 * (b : ℝ) ^ 2 * lam⁻¹ * (S : ℝ) ^ (-κ) * q ^ (j + 1) := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have h2j : 2 ^ j ≤ S := le_trans (Nat.pow_le_pow_right (by norm_num) hjJ)
      (Nat.pow_log_le_self 2 (by omega))
    set Sj := S / 2 ^ j with hSj
    have hSj1 : 1 ≤ Sj := (Nat.one_le_div_iff (by positivity)).mpr h2j
    have hKSj : K * Sj ≤ b ^ W :=
      le_trans (Nat.mul_le_mul_left K (Nat.div_le_self S _)) hKS
    have hsum := KS_sum_clause_ii b hb γ W K Sj hSj1 hK hKSj φ
    refine hsum.trans ?_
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
    calc 2 * (b : ℝ) ^ 2 * lam⁻¹ * (Sj : ℝ) ^ (-κ)
        ≤ 2 * (b : ℝ) ^ 2 * lam⁻¹ * ((S : ℝ) ^ (-κ) * q ^ (j + 1)) := by gcongr
      _ = _ := by ring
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
  have h3 : ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * ∑ u ∈ range (b ^ W),
        ‖ghat b γ W (u : ℤ)‖ ^ 2 * KS (S / 2 ^ j) ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ W - φ)
      ≤ ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * (2 * (b : ℝ) ^ 2 * lam⁻¹ * (S : ℝ) ^ (-κ) * q ^ (j + 1)) :=
    Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (step2 j hj) (by positivity))
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
  have h4 : ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * (2 * (b : ℝ) ^ 2 * lam⁻¹ * (S : ℝ) ^ (-κ) * q ^ (j + 1))
      = (2 * (b : ℝ) ^ 2 * lam⁻¹ * (S : ℝ) ^ (-κ)) * ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * q ^ (j + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_); ring
  rw [h4, hCauto]
  have hA : 0 ≤ 2 * (b : ℝ) ^ 2 * lam⁻¹ * (S : ℝ) ^ (-κ) := by positivity
  calc Real.pi ^ 2 * ((2 * (b : ℝ) ^ 2 * lam⁻¹ * (S : ℝ) ^ (-κ)) *
          ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * q ^ (j + 1))
      ≤ Real.pi ^ 2 * ((2 * (b : ℝ) ^ 2 * lam⁻¹ * (S : ℝ) ^ (-κ)) * (2 / (1 - q / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom hA) (by positivity)
    _ = 8 * Real.pi ^ 2 * (b : ℝ) ^ 2 * lam⁻¹ / (1 - q / 2) / 2 * (S : ℝ) ^ (-κ) := by
        field_simp; ring

theorem DS_antitone (S S' : ℕ) (hS' : 1 ≤ S') (hle : S' ≤ S) (θ : ℝ) : DS S θ ≤ DS S' θ := by
  unfold DS
  split_ifs with h
  · exact le_refl _
  · have hd : 0 < distZ θ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
    have h1 : (0 : ℝ) < S' := by exact_mod_cast hS'
    have h2 : (S' : ℝ) ≤ S := by exact_mod_cast hle
    refine min_le_min (le_refl _) ?_
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right h2 hd.le)

theorem Cauto_ge_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : 1 ≤ Cauto b γ := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hlpos : 0 < lambda3bar b γ := lt_trans (by positivity) (lambda3bar_gt b hb γ)
  have hl1 := lambda3bar_le_one b hb γ
  have hκ0 : 0 ≤ kappaAuto b γ := kappaAuto_nonneg b hb γ
  have hκ1 : kappaAuto b γ < 1 := kappaAuto_lt_one b hb γ
  unfold Cauto
  have hden : 0 < 1 - (2 : ℝ) ^ (-(1 - kappaAuto b γ)) := by
    have : (2 : ℝ) ^ (-(1 - kappaAuto b γ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  have hden1 : 1 - (2 : ℝ) ^ (-(1 - kappaAuto b γ)) ≤ 1 := by
    have : 0 ≤ (2 : ℝ) ^ (-(1 - kappaAuto b γ)) := by positivity
    linarith
  have hinv : 1 ≤ (lambda3bar b γ)⁻¹ := by
    rw [one_le_inv₀ hlpos]; exact hl1
  have hb2 : (4 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  rw [le_div_iff₀ hden]
  have h1 : (1 : ℝ) * (1 - (2 : ℝ) ^ (-(1 - kappaAuto b γ))) ≤ 1 := by linarith
  refine h1.trans ?_
  have : (1 : ℝ) ≤ 8 * Real.pi ^ 2 * (b : ℝ) ^ 2 * (lambda3bar b γ)⁻¹ := by
    have h9 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    have : (1 : ℝ) ≤ 8 * 9 * 4 * 1 := by norm_num
    calc (1 : ℝ) ≤ 8 * 9 * 4 * 1 := this
      _ ≤ 8 * Real.pi ^ 2 * (b : ℝ) ^ 2 * (lambda3bar b γ)⁻¹ := by gcongr
  exact this

theorem spec_thm_carry_contraction : Spec_thm_carry_contraction := by
  intro b γ hb _hnr
  have hCa := Cauto_ge_one b hb γ
  have hlpos : 0 < lambda3bar b γ := lt_trans (by positivity) (lambda3bar_gt b hb γ)
  have hκ0 : 0 ≤ kappaAuto b γ := kappaAuto_nonneg b hb γ
  have hκ1 : kappaAuto b γ < 1 := kappaAuto_lt_one b hb γ
  have hKSDS : ∀ W K S : ℕ, 1 ≤ S → ∀ φ : ℝ,
      kernSum (KS S) b γ W K φ ≤ kernSum (DS S) b γ W K φ := by
    intro W K S hS φ
    unfold kernSum
    refine sum_le_sum (fun t _ => ?_)
    exact mul_le_mul_of_nonneg_left (KS_le_DS S hS _) (by positivity)
  have hDSle : ∀ W K S : ℕ, 1 ≤ K → 1 ≤ S → K * S ≤ b ^ W → ∀ φ : ℝ,
      kernSum (DS S) b γ W K φ ≤ Cauto b γ / 2 * (S : ℝ) ^ (-kappaAuto b γ) := by
    intro W K S hK hS hKS φ
    exact DS_sum_half b hb γ W K S hS hK hKS φ
  refine ⟨?_, ?_, ?_⟩
  · intro W K S hW hK hS φ
    refine ⟨hKSDS W K S hS φ, ?_⟩
    have hSR : (0 : ℝ) < S := by exact_mod_cast hS
    have hSk : (0 : ℝ) < (S : ℝ) ^ (-kappaAuto b γ) := by positivity
    have hN : 0 < b ^ W := pow_pos (by omega) W
    have hNR : (0 : ℝ) < ((b : ℝ) ^ W) := by positivity
    by_cases hcase : K * S ≤ b ^ W
    · have hceil : (1 : ℝ) ≤ (⌈((K * S : ℕ) : ℝ) / (b : ℝ) ^ W⌉₊ : ℝ) := by
        have : 1 ≤ ⌈((K * S : ℕ) : ℝ) / (b : ℝ) ^ W⌉₊ := by
          rw [Nat.one_le_ceil_iff]
          positivity
        exact_mod_cast this
      have := hDSle W K S hK hS hcase φ
      calc _ ≤ Cauto b γ / 2 * (S : ℝ) ^ (-kappaAuto b γ) := this
        _ ≤ Cauto b γ * 1 * (S : ℝ) ^ (-kappaAuto b γ) := by
            have : 0 ≤ Cauto b γ * (S : ℝ) ^ (-kappaAuto b γ) := by positivity
            nlinarith
        _ ≤ _ := by gcongr
    · push_neg at hcase
      have hceilS : (((K * S : ℕ) : ℝ) / (b : ℝ) ^ W) ≤ (⌈((K * S : ℕ) : ℝ) / (b : ℝ) ^ W⌉₊ : ℝ) :=
        Nat.le_ceil _
      by_cases hKN : b ^ W < K
      · -- trivial case
        have hceil2 : (S : ℝ) ≤ (⌈((K * S : ℕ) : ℝ) / (b : ℝ) ^ W⌉₊ : ℝ) := by
          refine le_trans ?_ hceilS
          rw [le_div_iff₀ hNR]
          push_cast
          have : ((b : ℝ) ^ W) ≤ K := by exact_mod_cast hKN.le
          nlinarith
        have hpar := ghat_parseval b hb γ W
        have hDS1 : kernSum (DS S) b γ W K φ ≤ 1 := by
          unfold kernSum
          calc _ ≤ ∑ t ∈ range (b ^ W), ‖ghat b γ W t‖ ^ 2 * 1 := by
                refine sum_le_sum (fun t _ => ?_)
                exact mul_le_mul_of_nonneg_left (DS_le_one' S _) (by positivity)
            _ = 1 := by simpa using hpar
        refine hDS1.trans ?_
        have hSS : (1 : ℝ) ≤ (S : ℝ) * (S : ℝ) ^ (-kappaAuto b γ) := by
          have h1 : (S : ℝ) ^ (-kappaAuto b γ) * (S : ℝ) ^ (kappaAuto b γ) = 1 := by
            rw [← Real.rpow_add hSR]; simp
          have h2 : (S : ℝ) ^ (kappaAuto b γ) ≤ (S : ℝ) := by
            have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
            calc (S : ℝ) ^ (kappaAuto b γ) ≤ (S : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hS1 hκ1.le
              _ = S := Real.rpow_one _
          nlinarith
        calc (1 : ℝ) ≤ (S : ℝ) * (S : ℝ) ^ (-kappaAuto b γ) := hSS
          _ ≤ 1 * ((⌈((K * S : ℕ) : ℝ) / (b : ℝ) ^ W⌉₊ : ℝ)) * (S : ℝ) ^ (-kappaAuto b γ) := by
              rw [one_mul]; gcongr
          _ ≤ Cauto b γ * (⌈((K * S : ℕ) : ℝ) / (b : ℝ) ^ W⌉₊ : ℝ) * (S : ℝ) ^ (-kappaAuto b γ) := by
              have : (0 : ℝ) ≤ (⌈((K * S : ℕ) : ℝ) / (b : ℝ) ^ W⌉₊ : ℝ) := by positivity
              gcongr
      · push_neg at hKN
        set S' := b ^ W / K with hS'
        have hS'1 : 1 ≤ S' := (Nat.one_le_div_iff (by omega)).mpr hKN
        have hKS' : K * S' ≤ b ^ W := Nat.mul_div_le _ _
        have hS'S : S' ≤ S := by
          by_contra hh
          push_neg at hh
          have : b ^ W < K * S := hcase
          have h3 : b ^ W / K < S := by
            rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm]; exact this
          omega
        have hmono : kernSum (DS S) b γ W K φ ≤ kernSum (DS S') b γ W K φ := by
          unfold kernSum
          refine sum_le_sum (fun t _ => ?_)
          exact mul_le_mul_of_nonneg_left (DS_antitone S S' hS'1 hS'S _) (by positivity)
        have hb' := hDSle W K S' hK hS'1 hKS' φ
        -- S/S' ≤ 2 * ceil
        have hratio : (S : ℝ) / S' ≤ 2 * (⌈((K * S : ℕ) : ℝ) / (b : ℝ) ^ W⌉₊ : ℝ) := by
          have hS'R : (0 : ℝ) < S' := by exact_mod_cast hS'1
          have hx : (b : ℝ) ^ W / K ≤ 2 * (S' : ℝ) := by
            have h1 : (b ^ W : ℕ) < (S' + 1) * K := by
              have h := Nat.div_add_mod (b ^ W) K
              have h2 := Nat.mod_lt (b ^ W) (by omega : 0 < K)
              rw [Nat.add_mul, one_mul]
              nlinarith
            have h2 : ((b ^ W : ℕ) : ℝ) < ((S' : ℝ) + 1) * K := by exact_mod_cast h1
            have hKR : (0 : ℝ) < K := by exact_mod_cast hK
            have hS'1R : (1 : ℝ) ≤ S' := by exact_mod_cast hS'1
            rw [div_le_iff₀ hKR]
            push_cast at h2
            nlinarith
          rw [div_le_iff₀ hS'R]
          have hKR : (0 : ℝ) < K := by exact_mod_cast hK
          have h5 : (S : ℝ) * ((b : ℝ) ^ W / K) ≤ 2 * (S : ℝ) * S' := by
            have := mul_le_mul_of_nonneg_left hx hSR.le
            nlinarith
          have h6 : (S : ℝ) ≤ 2 * ((K : ℝ) * S / (b : ℝ) ^ W) * S' := by
            have e1 : (S : ℝ) = (K : ℝ) * S / (b : ℝ) ^ W * ((b : ℝ) ^ W / K) := by
              field_simp
            calc (S : ℝ) = (K : ℝ) * S / (b : ℝ) ^ W * ((b : ℝ) ^ W / K) := e1
              _ ≤ (K : ℝ) * S / (b : ℝ) ^ W * (2 * S') := by
                  apply mul_le_mul_of_nonneg_left hx (by positivity)
              _ = _ := by ring
          have hceilS' : (K : ℝ) * S / (b : ℝ) ^ W ≤ (⌈((K * S : ℕ) : ℝ) / (b : ℝ) ^ W⌉₊ : ℝ) := by
            calc (K : ℝ) * S / (b : ℝ) ^ W = ((K * S : ℕ) : ℝ) / (b : ℝ) ^ W := by push_cast; ring
              _ ≤ _ := hceilS
          calc (S : ℝ) ≤ 2 * ((K : ℝ) * S / (b : ℝ) ^ W) * S' := h6
            _ ≤ 2 * (⌈((K * S : ℕ) : ℝ) / (b : ℝ) ^ W⌉₊ : ℝ) * S' := by
                gcongr
        have hrpow : ((S : ℝ) / S') ^ kappaAuto b γ ≤ (S : ℝ) / S' := by
          have h1 : (1 : ℝ) ≤ (S : ℝ) / S' := by
            rw [le_div_iff₀ (by exact_mod_cast hS'1)]; simp; exact_mod_cast hS'S
          calc ((S : ℝ) / S') ^ kappaAuto b γ ≤ ((S : ℝ) / S') ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1 hκ1.le
            _ = _ := Real.rpow_one _
        have hSS' : (S' : ℝ) ^ (-kappaAuto b γ) = (S : ℝ) ^ (-kappaAuto b γ) * ((S : ℝ) / S') ^ kappaAuto b γ := by
          have hS'R : (0 : ℝ) < S' := by exact_mod_cast hS'1
          rw [Real.div_rpow hSR.le hS'R.le, Real.rpow_neg hSR.le, Real.rpow_neg hS'R.le]
          field_simp
        have hCpos : (0 : ℝ) ≤ Cauto b γ := by linarith
        calc kernSum (DS S) b γ W K φ ≤ kernSum (DS S') b γ W K φ := hmono
          _ ≤ Cauto b γ / 2 * (S' : ℝ) ^ (-kappaAuto b γ) := hb'
          _ = Cauto b γ / 2 * ((S : ℝ) ^ (-kappaAuto b γ) * ((S : ℝ) / S') ^ kappaAuto b γ) := by rw [hSS']
          _ ≤ Cauto b γ / 2 * ((S : ℝ) ^ (-kappaAuto b γ) * (2 * (⌈((K * S : ℕ) : ℝ) / (b : ℝ) ^ W⌉₊ : ℝ))) := by
              gcongr
              exact hrpow.trans hratio
          _ = _ := by ring
  · intro W K S hW hK hS hKS φ
    have h1 := KS_sum_clause_ii b hb γ W K S hS hK hKS φ
    unfold kernSum
    simpa [Nat.cast_pow] using h1
  · refine ⟨Cauto b γ, ?_⟩
    intro W K S hW hK hS hKS φ
    have hS0 : (0 : ℝ) ≤ (S : ℝ) ^ (-kappaAuto b γ) := by positivity
    have hd := hDSle W K S hK hS hKS φ
    have hCpos : (0 : ℝ) ≤ Cauto b γ := by linarith
    have hkd : kernSum (KS S) b γ W K φ ≤ kernSum (DS S) b γ W K φ := by
      unfold kernSum
      refine sum_le_sum (fun t _ => ?_)
      exact mul_le_mul_of_nonneg_left (KS_le_DS S hS _) (by positivity)
    have hhalf : Cauto b γ / 2 * (S : ℝ) ^ (-kappaAuto b γ) ≤ Cauto b γ * (S : ℝ) ^ (-kappaAuto b γ) := by
      nlinarith [mul_nonneg hCpos hS0]
    exact ⟨(hkd.trans hd).trans hhalf, hd.trans hhalf⟩

end H4P.SpecD5

#print axioms H4P.SpecD5.spec_thm_carry_contraction
