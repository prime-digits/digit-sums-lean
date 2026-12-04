import Mathlib
import DigitSums.D2Gem3aCore
import DigitSums.D2Gem3aPairing
import DigitSums.D2Gem3aLargeTools

/-!
# Paper D2, Section `sec:gem3a-level` — Case 1 of `prop:gem3a2-large` (L014 Follow-Up)

Provides:
1. `apLen` and `ap_sum_eq_range`: bijection between `{x < 2^L : x ≡ a (mod d)}` and `m < apLen L d a`.
2. `gem3a2_case1`: Case 1 (`κ - 1 ≤ 0.49 L`) of **Proposition `prop:gem3a2-large`**, bounding
   the dyadic block average `T_{-1}` via 1-step van der Corput (`vdc_ineq`), Truncation `(T)`
   (`ee_trunc_diff_inf`), exact single-`d` layer count (`single_odd_layer_count`),
   binary carry isolation pairing (`binary_carry_isolation_pairing` with `m₀ = 1, r = 1, B = 4`),
   and exact expectation (`avg_pow_pairingK`).

All theorems are proved unconditionally with standard Mathlib axioms only.
-/

namespace DigitSums.D2Gem3aLargeCase1

open scoped BigOperators
open Complex Real Finset DigitSums.D2Gem3aCore DigitSums.D2Gem3aPairing DigitSums.D2Gem3aLargeTools

/-! ## Section 1: Arithmetic progression indexing `apLen` -/

/-- Number of integers `x < 2^L` with `x % d = a % d`. -/
def apLen (L d a : ℕ) : ℕ :=
  if a % d < 2 ^ L then (2 ^ L - 1 - a % d) / d + 1 else 0

lemma apLen_le_div {L d a κ : ℕ} (_hκ : 1 ≤ κ) (hκL : κ - 1 ≤ L) (hd : 2 ^ (κ - 1) ≤ d) :
    apLen L d a ≤ 2 ^ (L - (κ - 1)) := by
  unfold apLen
  split_ifs with hlt
  · set q := (2 ^ L - 1 - a % d) / d
    have hq_mul : q * d ≤ 2 ^ L - 1 - a % d := Nat.div_mul_le_self _ d
    have h1 : q * 2 ^ (κ - 1) < 2 ^ (L - (κ - 1)) * 2 ^ (κ - 1) := by
      have hpow : 2 ^ (L - (κ - 1)) * 2 ^ (κ - 1) = 2 ^ L := by
        rw [← pow_add, Nat.sub_add_cancel hκL]
      rw [hpow]
      calc q * 2 ^ (κ - 1) ≤ q * d := Nat.mul_le_mul_left q hd
        _ ≤ 2 ^ L - 1 - a % d := hq_mul
        _ < 2 ^ L := by have : 1 ≤ 2 ^ L := Nat.one_le_two_pow; omega
    have hq_lt : q < 2 ^ (L - (κ - 1)) := Nat.lt_of_mul_lt_mul_right h1
    omega
  · exact Nat.zero_le _

lemma ap_sum_eq_range {L d a : ℕ} (hd : 1 ≤ d) (f : ℕ → ℂ) :
    (∑ x ∈ (Finset.range (2 ^ L)).filter (fun x => x % d = a % d), f x) =
    ∑ m ∈ Finset.range (apLen L d a), f (m * d + a % d) := by
  have hdpos : 0 < d := by omega
  have hmod_lt : a % d < d := Nat.mod_lt a hdpos
  unfold apLen
  split_ifs with hlt
  · refine (Finset.sum_bij (fun m _ => m * d + a % d) ?_ ?_ ?_ ?_).symm
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have hm_le : m ≤ (2 ^ L - 1 - a % d) / d := by omega
        have hmul : m * d ≤ 2 ^ L - 1 - a % d :=
          (Nat.mul_le_mul_right d hm_le).trans (Nat.div_mul_le_self _ d)
        omega
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmod_lt]
    · intro m₁ _ m₂ _ heq
      have h1 : m₁ * d = m₂ * d := by omega
      exact Nat.eq_of_mul_eq_mul_right hdpos h1
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      refine ⟨x / d, Finset.mem_range.mpr ?_, ?_⟩
      · have hdiv : x / d ≤ (2 ^ L - 1 - a % d) / d := by
          rw [Nat.le_div_iff_mul_le hdpos]
          have hdm := Nat.div_add_mod x d
          rw [hx.2, mul_comm] at hdm; omega
        omega
      · have hdm := Nat.div_add_mod x d
        rw [hx.2, mul_comm] at hdm; exact hdm
    · intro _ _; rfl
  · have hempty : (Finset.range (2 ^ L)).filter (fun x => x % d = a % d) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hmod
      rw [Finset.mem_range] at hx
      have : a % d ≤ x := by rw [← hmod]; exact Nat.mod_le x d
      omega
    rw [hempty, Finset.sum_empty, Finset.range_zero, Finset.sum_empty]

/-! ## Section 2: Dyadic block average `T_{-1}` and Case 1 bound -/

/-- Dyadic block average `T_{-1}` over odd `d ∈ [2^(κ-1), 2^κ)`. -/
noncomputable def dyadicBlockAvg (L κ : ℕ) (β : ℝ) (a : ℕ → ℕ) : ℝ :=
  ((2 : ℝ) ^ L)⁻¹ *
    ∑ d ∈ (Finset.Ico (2 ^ (κ - 1) : ℕ) (2 * 2 ^ (κ - 1))).filter Odd,
      ‖∑ m ∈ Finset.range (apLen L d (a d)), ee (β * (s (m * d + a d % d) : ℝ))‖

lemma dyadicBlockAvg_nonneg (L κ : ℕ) (β : ℝ) (a : ℕ → ℕ) :
    0 ≤ dyadicBlockAvg L κ β a := by
  unfold dyadicBlockAvg
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- Cauchy–Schwarz on a `Finset`: `(∑_{x ∈ S} f x)² ≤ S.card * ∑_{x ∈ S} (f x)²`. -/
lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
  simpa [Finset.sum_const, nsmul_eq_mul] using h

/-- For `m₀ = 1`, the `Bool` product in `binary_carry_isolation_pairing` equals
`ee (β * s ((y + h) % 2^Λ)) * conj (ee (β * s (y % 2^Λ)))` (up to conjugation). -/
lemma pairing_m0_one_eq (Λ h y : ℕ) (β : ℝ) :
    (∏ ε : Fin 1 → Bool,
      conjPow (boolWeight ε) (ee (β * (s ((y + subsetShift (fun _ : Fin 1 => h) ε) % 2 ^ Λ) : ℝ)))) =
    ee (β * (s (y % 2 ^ Λ) : ℝ)) * starRingEnd ℂ (ee (β * (s ((y + h) % 2 ^ Λ) : ℝ))) := by
  let ε0 : Fin 1 → Bool := fun _ => false
  let ε1 : Fin 1 → Bool := fun _ => true
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {ε0, ε1} := by
    ext ε
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h0 : ε 0
    · left; funext i; fin_cases i; exact h0
    · right; funext i; fin_cases i; exact h0
  have hne : ε0 ≠ ε1 := fun h => by
    have := congrFun h 0; simp [ε0, ε1] at this
  rw [huniv, Finset.prod_pair hne]
  have hw0 : boolWeight ε0 = 0 := by
    simp [boolWeight, ε0]
  have hw1 : boolWeight ε1 = 1 := by
    simp [boolWeight, ε1]
  have hs0 : subsetShift (fun _ : Fin 1 => h) ε0 = 0 := by
    simp [subsetShift, ε0]
  have hs1 : subsetShift (fun _ : Fin 1 => h) ε1 = h := by
    simp [subsetShift, ε1]
  rw [hw0, hw1, hs0, hs1, add_zero]
  simp [conjPow]

set_option maxHeartbeats 800000 in
/-- **Case 1 of Proposition `prop:gem3a2-large`**:
If `L ≥ 2000`, `1 ≤ κ`, `κ - 1 ≤ ⌊0.49 * L⌋₊`, and `0 < c ≤ 1 / 256000`, then
`dyadicBlockAvg L κ β a ≤ 3 * exp(-c * distInt(β)² * L) + 7 * 2^(-c * L)`. -/
theorem gem3a2_case1 {L κ : ℕ} (hL : 2000 ≤ L) (hκ : 1 ≤ κ)
    (hκ_le : κ - 1 ≤ ⌊(49 / 100 : ℝ) * (L : ℝ)⌋₊)
    {c : ℝ} (_hc0 : 0 < c) (hc_le : c ≤ 1 / 256000) (β : ℝ) (a : ℕ → ℕ) :
    dyadicBlockAvg L κ β a ≤
      3 * Real.exp (-c * (distInt β) ^ 2 * (L : ℝ)) + 7 * (2 : ℝ) ^ (-c * (L : ℝ)) := by
  set D : ℕ := 2 ^ (κ - 1)
  have hκL : κ - 1 ≤ L := by
    have h1 : ((κ - 1 : ℕ) : ℝ) ≤ (49 / 100 : ℝ) * (L : ℝ) :=
      (by exact_mod_cast hκ_le : ((κ - 1 : ℕ) : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have h2 : ((κ - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast h2
  set M : ℕ := 2 ^ (L - (κ - 1))
  have hDM : (D : ℝ) * (M : ℝ) = (2 : ℝ) ^ L := by
    simp only [D, M, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, Nat.add_sub_cancel' hκL]
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  set ρ₀ : ℕ := ⌊(4 / 1000 : ℝ) * (L : ℝ)⌋₊
  set R₀ : ℕ := 2 ^ ρ₀
  set lam₀ : ℕ := κ + 2 * ρ₀
  have hρ₀_ge7 : 7 ≤ ρ₀ := by
    have h1 : (7 : ℝ) ≤ (4 / 1000 : ℝ) * (L : ℝ) := by
      have : (2000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    exact Nat.le_floor (by simpa using h1)
  have hρ₀_le : (ρ₀ : ℝ) ≤ (4 / 1000 : ℝ) * (L : ℝ) := Nat.floor_le (by positivity)
  have hρ₀_gt : (4 / 1000 : ℝ) * (L : ℝ) - 1 < (ρ₀ : ℝ) := by
    change (4 / 1000 : ℝ) * (L : ℝ) - 1 < (⌊(4 / 1000 : ℝ) * (L : ℝ)⌋₊ : ℝ)
    linarith [Nat.lt_floor_add_one ((4 / 1000 : ℝ) * (L : ℝ))]
  have hκ_le_R : ((κ - 1 : ℕ) : ℝ) ≤ (49 / 100 : ℝ) * (L : ℝ) :=
    (by exact_mod_cast hκ_le : ((κ - 1 : ℕ) : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
  -- Arithmetic bounds: R₀ ≤ M and lam₀ < L - (κ - 1)
  have hlam₀_le_Mexp : lam₀ + ρ₀ ≤ L - (κ - 1) := by
    have hR : (lam₀ : ℝ) + (ρ₀ : ℝ) + ((κ - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
      have hL2000 : (2000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hκ_eq : (κ : ℝ) = ((κ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hκ).symm
      have hlam_eq : (lam₀ : ℝ) = (κ : ℝ) + 2 * (ρ₀ : ℝ) := by simp only [lam₀]; push_cast; ring
      linarith
    have hN : lam₀ + ρ₀ + (κ - 1) ≤ L := by exact_mod_cast hR
    omega
  have hR₀_le_M : R₀ ≤ M := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2lam_div_M : (2 : ℝ) ^ lam₀ / (M : ℝ) ≤ (2 : ℝ) ^ (-(ρ₀ : ℤ)) := by
    have hle : 2 ^ lam₀ * 2 ^ ρ₀ ≤ M := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) hlam₀_le_Mexp
    rw [zpow_neg, zpow_natCast, div_le_iff₀ hMpos]
    calc (2 : ℝ) ^ lam₀ = (2 : ℝ) ^ lam₀ * ((2 : ℝ) ^ ρ₀ * ((2 : ℝ) ^ ρ₀)⁻¹) := by
          rw [mul_inv_cancel₀ (by positivity), mul_one]
      _ = ((2 : ℝ) ^ lam₀ * (2 : ℝ) ^ ρ₀) * ((2 : ℝ) ^ ρ₀)⁻¹ := by ring
      _ ≤ (M : ℝ) * ((2 : ℝ) ^ ρ₀)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
      _ = ((2 : ℝ) ^ ρ₀)⁻¹ * (M : ℝ) := by ring
  -- Step 1: Cauchy-Schwarz + vdC on T_{-1}²
  set S_d := (Finset.Ico (D : ℕ) (2 * D)).filter Odd
  have hSd_card : (S_d.card : ℝ) ≤ (D : ℝ) := by
    have h1 : S_d.card ≤ (Finset.Ico D (2 * D)).card := Finset.card_filter_le _ _
    rw [Nat.card_Ico, show 2 * D - D = D by omega] at h1
    exact_mod_cast h1
  set T := dyadicBlockAvg L κ β a
  have hT_sq_vdc :
      T ^ 2 ≤
        4 / ((D : ℝ) * (M : ℝ) * (R₀ : ℝ)) *
          ∑ d ∈ S_d, ∑ r ∈ Finset.range R₀,
            ‖∑ m ∈ Finset.range (apLen L d (a d)),
              ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
              starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖ +
        (2 / 3 : ℝ) * (R₀ : ℝ) / (M : ℝ) := by
    have hT_eq : T = ((D : ℝ) * (M : ℝ))⁻¹ * ∑ d ∈ S_d,
        ‖∑ m ∈ Finset.range (apLen L d (a d)), ee (β * (s (m * d + a d % d) : ℝ))‖ := by
      simp only [T, dyadicBlockAvg, hDM, S_d, D]
    have hcs : T ^ 2 ≤ ((D : ℝ) * (M : ℝ) ^ 2)⁻¹ * ∑ d ∈ S_d,
        ‖∑ m ∈ Finset.range (apLen L d (a d)), ee (β * (s (m * d + a d % d) : ℝ))‖ ^ 2 := by
      rw [hT_eq, mul_pow]
      have h1 := sq_sum_le_card_mul_sum_sq S_d
        (fun d => ‖∑ m ∈ Finset.range (apLen L d (a d)), ee (β * (s (m * d + a d % d) : ℝ))‖)
      calc (((D : ℝ) * (M : ℝ))⁻¹) ^ 2 *
            (∑ d ∈ S_d, ‖∑ m ∈ Finset.range (apLen L d (a d)), ee (β * (s (m * d + a d % d) : ℝ))‖) ^ 2
          ≤ (((D : ℝ) * (M : ℝ))⁻¹) ^ 2 * ((S_d.card : ℝ) *
              ∑ d ∈ S_d, ‖∑ m ∈ Finset.range (apLen L d (a d)), ee (β * (s (m * d + a d % d) : ℝ))‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (((D : ℝ) * (M : ℝ))⁻¹) ^ 2 * ((D : ℝ) *
              ∑ d ∈ S_d, ‖∑ m ∈ Finset.range (apLen L d (a d)), ee (β * (s (m * d + a d % d) : ℝ))‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hSd_card (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = ((D : ℝ) * (M : ℝ) ^ 2)⁻¹ *
              ∑ d ∈ S_d, ‖∑ m ∈ Finset.range (apLen L d (a d)), ee (β * (s (m * d + a d % d) : ℝ))‖ ^ 2 := by
            field_simp [hDpos.ne', hMpos.ne']
    have hvdc_each : ∀ d ∈ S_d,
        ‖∑ m ∈ Finset.range (apLen L d (a d)), ee (β * (s (m * d + a d % d) : ℝ))‖ ^ 2 ≤
        (4 * (M : ℝ) / (R₀ : ℝ)) *
          ∑ r ∈ Finset.range R₀,
            ‖∑ m ∈ Finset.range (apLen L d (a d)),
              ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
              starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖ +
        (2 / 3 : ℝ) * (M : ℝ) * (R₀ : ℝ) := by
      intro d hd
      have hd_ge : 2 ^ (κ - 1) ≤ d := (Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1).1
      have hNM : apLen L d (a d) ≤ M := apLen_le_div hκ hκL hd_ge
      have hv := vdc_ineq (N₁ := apLen L d (a d)) (M₁ := M) (K := 1) (R := R₀)
        hNM le_rfl Nat.one_le_two_pow (by simpa using hR₀_le_M)
        (fun m => ee (β * (s (m.toNat * d + a d % d) : ℝ)))
        (fun m _ => by simp [norm_ee])
      simp only [Int.toNat_natCast, Nat.cast_one, mul_one] at hv
      exact hv
    have hsum_vdc := Finset.sum_le_sum hvdc_each
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_vdc
    calc T ^ 2 ≤ ((D : ℝ) * (M : ℝ) ^ 2)⁻¹ *
            ((4 * (M : ℝ) / (R₀ : ℝ)) *
              ∑ d ∈ S_d, ∑ r ∈ Finset.range R₀,
                ‖∑ m ∈ Finset.range (apLen L d (a d)),
                  ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
                  starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖ +
            (S_d.card : ℝ) * ((2 / 3 : ℝ) * (M : ℝ) * (R₀ : ℝ))) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsum_vdc (by positivity))
      _ ≤ ((D : ℝ) * (M : ℝ) ^ 2)⁻¹ *
            ((4 * (M : ℝ) / (R₀ : ℝ)) *
              ∑ d ∈ S_d, ∑ r ∈ Finset.range R₀,
                ‖∑ m ∈ Finset.range (apLen L d (a d)),
                  ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
                  starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖ +
            (D : ℝ) * ((2 / 3 : ℝ) * (M : ℝ) * (R₀ : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hSd_card (by positivity))
      _ = 4 / ((D : ℝ) * (M : ℝ) * (R₀ : ℝ)) *
            ∑ d ∈ S_d, ∑ r ∈ Finset.range R₀,
              ‖∑ m ∈ Finset.range (apLen L d (a d)),
                ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
                starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖ +
          (2 / 3 : ℝ) * (R₀ : ℝ) / (M : ℝ) := by
          field_simp [hDpos.ne', hMpos.ne', (by positivity : (R₀ : ℝ) ≠ 0)]
  -- Step 2: For each d ∈ S_d and r < R₀, truncate to mod 2^lam₀ + apply periodic AP + pairing
  have hinner_bd : ∀ d ∈ S_d, ∀ r ∈ Finset.range R₀,
      ‖∑ m ∈ Finset.range (apLen L d (a d)),
        ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
        starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖ ≤
      (M : ℝ) * (1 - (1 / 4 : ℝ) * (distInt β) ^ 2) ^ (pairingK 1 1 ρ₀ (fun _ => r * d)) +
        (2 : ℝ) ^ lam₀ + 10 * (M : ℝ) * (2 : ℝ) ^ (-(ρ₀ : ℤ)) := by
    intro d hd r hr
    have hdI := Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1
    have hdodd : Odd d := (Finset.mem_filter.mp hd).2
    have hrlt : r < R₀ := Finset.mem_range.mp hr
    have hMd : apLen L d (a d) ≤ M := apLen_le_div hκ hκL hdI.1
    have hW_lt : r * d < 2 ^ (lam₀ - ρ₀) := by
      have hd_lt : d < 2 ^ κ := by
        have h1 : 2 * 2 ^ (κ - 1) = 2 ^ κ := by rw [← pow_succ', Nat.sub_add_cancel hκ]
        omega
      calc r * d < R₀ * 2 ^ κ := Nat.mul_lt_mul'' hrlt hd_lt
        _ = 2 ^ (lam₀ - ρ₀) := by
            simp only [R₀, lam₀]; rw [← pow_add]; congr 1; omega
    -- Compare original sum with truncated sum F(m*d + a₀)
    let F : ℕ → ℂ := fun y =>
      ee (β * (s ((y + r * d) % 2 ^ lam₀) : ℝ)) * starRingEnd ℂ (ee (β * (s (y % 2 ^ lam₀) : ℝ)))
    have hF_per : ∀ y, F (y % 2 ^ lam₀) = F y := by
      intro y; simp only [F, Nat.mod_mod, Nat.mod_add_mod]
    have hF_bd : ∀ y, ‖F y‖ ≤ 1 := by
      intro y; simp only [F, norm_mul, norm_ee, Complex.norm_conj, mul_one, le_refl]
    -- Difference between original sum and truncated sum is ≤ 2 * (layer count)
    have hdiff_le :
        ‖(∑ m ∈ Finset.range (apLen L d (a d)),
            ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
            starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))) -
          ∑ m ∈ Finset.range (apLen L d (a d)), F (m * d + a d % d)‖ ≤
        10 * (M : ℝ) * (2 : ℝ) ^ (-(ρ₀ : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      set bad := (Finset.range (apLen L d (a d))).filter (fun m : ℕ =>
        distInt (((m * d + a d % d : ℕ) : ℝ) / (2 : ℝ) ^ lam₀) ≤ (2 : ℝ) ^ (-(ρ₀ : ℤ)))
      have hzero : ∀ m ∈ Finset.range (apLen L d (a d)), m ∉ bad →
          ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
            starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ))) - F (m * d + a d % d) = 0 := by
        intro m hm hnot
        have hgt : (2 : ℝ) ^ (-(ρ₀ : ℤ)) < distInt (((m * d + a d % d : ℕ) : ℝ) / (2 : ℝ) ^ lam₀) := by
          simp only [bad, Finset.mem_filter, hm, true_and, not_le] at hnot; exact hnot
        have harg : (m + r) * d + a d % d = (m * d + a d % d) + r * d := by ring
        rw [harg]
        have heq := ee_trunc_diff_inf β (by omega : 1 ≤ ρ₀) (by simp only [lam₀]; omega) hW_lt hgt
        simp only [F]; rw [heq, sub_self]
      have hsum_bad :
          (∑ m ∈ Finset.range (apLen L d (a d)),
            (ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
              starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ))) - F (m * d + a d % d))) =
          ∑ m ∈ bad,
            (ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
              starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ))) - F (m * d + a d % d)) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        exact hzero
      rw [hsum_bad]
      have hterm2 : ∀ m ∈ bad,
          ‖ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
            starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ))) - F (m * d + a d % d)‖ ≤ 2 := by
        intro m _
        calc ‖ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
                starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ))) - F (m * d + a d % d)‖
            ≤ ‖ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
                starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖ + ‖F (m * d + a d % d)‖ :=
              norm_sub_le _ _
          _ ≤ 1 + 1 := by
              have h1 : ‖ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
                  starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖ = 1 := by
                rw [norm_mul, norm_ee, Complex.norm_conj, norm_ee, mul_one]
              linarith [hF_bd (m * d + a d % d)]
          _ = 2 := by norm_num
      have hcard := single_odd_layer_count (lam := lam₀) hdodd hMd (by omega : 1 ≤ ρ₀)
        (by omega) (a d % d)
      have hcard_R : (bad.card : ℝ) ≤ 5 * (M : ℝ) * (2 : ℝ) ^ (-(ρ₀ : ℤ)) := by
        have hcard_bad : bad.card ≤ (M / 2 ^ lam₀ + 1) * (2 * 2 ^ (lam₀ - ρ₀) + 1) := by
          simpa [bad, Nat.cast_pow, Nat.cast_ofNat] using hcard
        have h1 : (bad.card : ℝ) ≤ ((M / 2 ^ lam₀ : ℕ) + 1 : ℝ) * (2 * (2 : ℝ) ^ (lam₀ - ρ₀) + 1) := by
          exact_mod_cast hcard_bad
        have hdiv_le : ((M / 2 ^ lam₀ : ℕ) : ℝ) ≤ (M : ℝ) / (2 : ℝ) ^ lam₀ := by
          simpa using (Nat.cast_div_le (α := ℝ) (m := M) (n := 2 ^ lam₀))
        have h1_le : (1 : ℝ) ≤ (M : ℝ) / (2 : ℝ) ^ lam₀ := by
          rw [one_le_div (by positivity)]
          exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ lam₀ ≤ M)
        have hfac1 : ((M / 2 ^ lam₀ : ℕ) + 1 : ℝ) ≤ 2 * ((M : ℝ) / (2 : ℝ) ^ lam₀) := by linarith
        have hfac2 : 2 * (2 : ℝ) ^ (lam₀ - ρ₀) + 1 ≤ (5 / 2 : ℝ) * (2 : ℝ) ^ (lam₀ - ρ₀) := by
          have h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (lam₀ - ρ₀) := by
            have : 1 ≤ lam₀ - ρ₀ := by simp only [lam₀]; omega
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
              _ ≤ (2 : ℝ) ^ (lam₀ - ρ₀) := pow_le_pow_right₀ (by norm_num) this
          linarith
        have hpow_div : (2 : ℝ) ^ (lam₀ - ρ₀) / (2 : ℝ) ^ lam₀ = (2 : ℝ) ^ (-(ρ₀ : ℤ)) := by
          rw [zpow_neg, zpow_natCast, div_eq_iff (by positivity)]
          rw [← inv_mul_eq_iff_eq_mul₀ (by positivity), inv_inv]
          rw [← pow_add, Nat.add_sub_cancel' (by simp only [lam₀]; omega)]
        calc (bad.card : ℝ)
            ≤ (2 * ((M : ℝ) / (2 : ℝ) ^ lam₀)) * ((5 / 2 : ℝ) * (2 : ℝ) ^ (lam₀ - ρ₀)) :=
              h1.trans (mul_le_mul hfac1 hfac2 (by positivity) (by positivity))
          _ = 5 * (M : ℝ) * ((2 : ℝ) ^ (lam₀ - ρ₀) / (2 : ℝ) ^ lam₀) := by ring
          _ = 5 * (M : ℝ) * (2 : ℝ) ^ (-(ρ₀ : ℤ)) := by rw [hpow_div]
      calc ‖∑ m ∈ bad, (ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
              starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ))) - F (m * d + a d % d))‖
          ≤ ∑ m ∈ bad, ‖ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
              starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ))) - F (m * d + a d % d)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _m ∈ bad, (2 : ℝ) := Finset.sum_le_sum hterm2
        _ = (bad.card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (5 * (M : ℝ) * (2 : ℝ) ^ (-(ρ₀ : ℤ))) * 2 := mul_le_mul_of_nonneg_right hcard_R (by norm_num)
        _ = 10 * (M : ℝ) * (2 : ℝ) ^ (-(ρ₀ : ℤ)) := by ring
    -- Bound truncated sum via periodic_ap_sum_le + binary_carry_isolation_pairing
    have hper_bd := periodic_ap_sum_le hdodd hMd (a d % d) F hF_per hF_bd
    have hpair_bd : ‖((2 : ℂ) ^ lam₀)⁻¹ * ∑ y ∈ Finset.range (2 ^ lam₀), F y‖ ≤
        (1 - (1 / 4 : ℝ) * (distInt β) ^ 2) ^ (pairingK 1 1 ρ₀ (fun _ => r * d)) := by
      have hconj_eq : ‖((2 : ℂ) ^ lam₀)⁻¹ * ∑ y ∈ Finset.range (2 ^ lam₀), F y‖ =
          ‖((2 : ℂ) ^ lam₀)⁻¹ * ∑ y ∈ Finset.range (2 ^ lam₀),
            ∏ ε : Fin 1 → Bool,
              conjPow (boolWeight ε)
                (ee (β * (s ((y + subsetShift (fun _ : Fin 1 => r * d) ε) % 2 ^ lam₀) : ℝ)))‖ := by
        rw [← Complex.norm_conj]
        congr 1
        rw [map_mul, map_inv₀, map_pow, Complex.conj_ofNat, map_sum]
        congr 1; apply Finset.sum_congr rfl; intro y _
        rw [pairing_m0_one_eq lam₀ (r * d) y β]
        simp only [F, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      rw [hconj_eq]
      have hp := binary_carry_isolation_pairing (m₀ := 1) (r := 1) (ρ := ρ₀) (Λ := lam₀)
        le_rfl (by norm_num) (by omega) (by simp only [lam₀]; omega) (fun _ => r * d) β
      have h2m2 : (2 : ℝ) ^ (-(2 * ((1 : ℕ) : ℤ))) = 1 / 4 := by norm_num
      rwa [h2m2] at hp
    have htri : ‖∑ m ∈ Finset.range (apLen L d (a d)),
          ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
          starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖ ≤
        ‖∑ m ∈ Finset.range (apLen L d (a d)), F (m * d + a d % d)‖ +
        ‖(∑ m ∈ Finset.range (apLen L d (a d)),
            ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
            starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))) -
          ∑ m ∈ Finset.range (apLen L d (a d)), F (m * d + a d % d)‖ := by
      have h := norm_add_le (∑ m ∈ Finset.range (apLen L d (a d)), F (m * d + a d % d))
        ((∑ m ∈ Finset.range (apLen L d (a d)),
            ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
            starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))) -
          ∑ m ∈ Finset.range (apLen L d (a d)), F (m * d + a d % d))
      simpa [add_sub_cancel] using h
    have hper_pair : ‖∑ m ∈ Finset.range (apLen L d (a d)), F (m * d + a d % d)‖ ≤
        (M : ℝ) * (1 - (1 / 4 : ℝ) * (distInt β) ^ 2) ^ (pairingK 1 1 ρ₀ (fun _ => r * d)) +
          (2 : ℝ) ^ lam₀ :=
      hper_bd.trans (add_le_add (mul_le_mul_of_nonneg_left hpair_bd hMpos.le) le_rfl)
    linarith
  -- Step 3: Average over r < R₀ using avg_pow_pairingK
  have havg_r : ∀ d ∈ S_d,
      ((R₀ : ℝ))⁻¹ * ∑ r ∈ Finset.range R₀,
        (1 - (1 / 4 : ℝ) * (distInt β) ^ 2) ^ (pairingK 1 1 ρ₀ (fun _ => r * d)) =
      (1 - (1 / 64 : ℝ) * (distInt β) ^ 2) ^ (ρ₀ / 4) := by
    intro d hd
    have hdodd : Odd d := (Finset.mem_filter.mp hd).2
    have hfin : (∑ r ∈ Finset.range R₀,
        (1 - (1 / 4 : ℝ) * (distInt β) ^ 2) ^ (pairingK 1 1 ρ₀ (fun _ => r * d))) =
      ∑ rvec : Fin 1 → Fin (2 ^ ρ₀),
        (1 - (1 / 4 : ℝ) * (distInt β) ^ 2) ^ (pairingK 1 1 ρ₀ (fun i => (rvec i).val * d)) := by
      let e : Fin (2 ^ ρ₀) ≃ (Fin 1 → Fin (2 ^ ρ₀)) :=
        { toFun := fun x _ => x
          invFun := fun f => f 0
          left_inv := fun _ => rfl
          right_inv := fun f => by funext i; fin_cases i; rfl }
      rw [← Fin.sum_univ_eq_sum_range]
      exact Fintype.sum_equiv e _ _ (fun x => rfl)
    rw [hfin]
    have havg := avg_pow_pairingK (m₀ := 1) (r := 1) (ρ := ρ₀) (fun _ => d) (fun _ => hdodd)
      ((1 / 4 : ℝ) * (distInt β) ^ 2)
    simp only [pow_one, one_mul] at havg
    have hcoeff : (2 : ℝ) ^ (-((2 * 1 + 2 : ℕ) : ℤ)) * ((1 / 4 : ℝ) * (distInt β) ^ 2) =
        (1 / 64 : ℝ) * (distInt β) ^ 2 := by norm_num; ring
    rw [hcoeff] at havg
    simpa [R₀] using havg
  -- Step 4: Combine everything into T² ≤ 4 * exp(...) + 45 * 2^(-ρ₀)
  have hT_sq_final :
      T ^ 2 ≤ 4 * Real.exp (-(1 / 64 : ℝ) * (distInt β) ^ 2 * ((ρ₀ / 4 : ℕ) : ℝ)) +
        45 * (2 : ℝ) ^ (-(ρ₀ : ℤ)) := by
    have hsum_d :
        (∑ d ∈ S_d, ∑ r ∈ Finset.range R₀,
          ‖∑ m ∈ Finset.range (apLen L d (a d)),
            ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
            starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖) ≤
        (D : ℝ) * (R₀ : ℝ) *
          ((M : ℝ) * (1 - (1 / 64 : ℝ) * (distInt β) ^ 2) ^ (ρ₀ / 4) +
            (2 : ℝ) ^ lam₀ + 10 * (M : ℝ) * (2 : ℝ) ^ (-(ρ₀ : ℤ))) := by
      have heach_d : ∀ d ∈ S_d,
          (∑ r ∈ Finset.range R₀,
            ‖∑ m ∈ Finset.range (apLen L d (a d)),
              ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
              starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖) ≤
          (R₀ : ℝ) * ((M : ℝ) * (1 - (1 / 64 : ℝ) * (distInt β) ^ 2) ^ (ρ₀ / 4) +
            (2 : ℝ) ^ lam₀ + 10 * (M : ℝ) * (2 : ℝ) ^ (-(ρ₀ : ℤ))) := by
        intro d hd
        calc (∑ r ∈ Finset.range R₀,
                ‖∑ m ∈ Finset.range (apLen L d (a d)),
                  ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
                  starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖)
            ≤ ∑ r ∈ Finset.range R₀,
                ((M : ℝ) * (1 - (1 / 4 : ℝ) * (distInt β) ^ 2) ^ (pairingK 1 1 ρ₀ (fun _ => r * d)) +
                  (2 : ℝ) ^ lam₀ + 10 * (M : ℝ) * (2 : ℝ) ^ (-(ρ₀ : ℤ))) :=
              Finset.sum_le_sum (fun r hr => hinner_bd d hd r hr)
          _ = (M : ℝ) * ∑ r ∈ Finset.range R₀,
                (1 - (1 / 4 : ℝ) * (distInt β) ^ 2) ^ (pairingK 1 1 ρ₀ (fun _ => r * d)) +
              (R₀ : ℝ) * ((2 : ℝ) ^ lam₀ + 10 * (M : ℝ) * (2 : ℝ) ^ (-(ρ₀ : ℤ))) := by
              simp_rw [add_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_range, nsmul_eq_mul]; ring
          _ = (R₀ : ℝ) * ((M : ℝ) * (1 - (1 / 64 : ℝ) * (distInt β) ^ 2) ^ (ρ₀ / 4) +
                (2 : ℝ) ^ lam₀ + 10 * (M : ℝ) * (2 : ℝ) ^ (-(ρ₀ : ℤ))) := by
              have hr0 := havg_r d hd
              have hne : (R₀ : ℝ) ≠ 0 := by positivity
              have hsum_eq : (∑ r ∈ Finset.range R₀,
                  (1 - (1 / 4 : ℝ) * (distInt β) ^ 2) ^ (pairingK 1 1 ρ₀ (fun _ => r * d))) =
                  (R₀ : ℝ) * (1 - (1 / 64 : ℝ) * (distInt β) ^ 2) ^ (ρ₀ / 4) := by
                rw [← hr0, mul_inv_cancel_left₀ hne]
              rw [hsum_eq]; ring
      have h1 := Finset.sum_le_sum heach_d
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hnn : 0 ≤ (R₀ : ℝ) * ((M : ℝ) * (1 - (1 / 64 : ℝ) * (distInt β) ^ 2) ^ (ρ₀ / 4) +
          (2 : ℝ) ^ lam₀ + 10 * (M : ℝ) * (2 : ℝ) ^ (-(ρ₀ : ℤ))) := by
        have h1m : 0 ≤ 1 - (1 / 64 : ℝ) * (distInt β) ^ 2 := by
          have := distInt_le_half β; have := distInt_nonneg β; nlinarith
        positivity
      calc (∑ d ∈ S_d, ∑ r ∈ Finset.range R₀,
              ‖∑ m ∈ Finset.range (apLen L d (a d)),
                ee (β * (s ((m + r) * d + a d % d) : ℝ)) *
                starRingEnd ℂ (ee (β * (s (m * d + a d % d) : ℝ)))‖)
          ≤ (S_d.card : ℝ) * ((R₀ : ℝ) * ((M : ℝ) * (1 - (1 / 64 : ℝ) * (distInt β) ^ 2) ^ (ρ₀ / 4) +
              (2 : ℝ) ^ lam₀ + 10 * (M : ℝ) * (2 : ℝ) ^ (-(ρ₀ : ℤ)))) := h1
        _ ≤ (D : ℝ) * ((R₀ : ℝ) * ((M : ℝ) * (1 - (1 / 64 : ℝ) * (distInt β) ^ 2) ^ (ρ₀ / 4) +
              (2 : ℝ) ^ lam₀ + 10 * (M : ℝ) * (2 : ℝ) ^ (-(ρ₀ : ℤ)))) :=
            mul_le_mul_of_nonneg_right hSd_card hnn
        _ = (D : ℝ) * (R₀ : ℝ) * ((M : ℝ) * (1 - (1 / 64 : ℝ) * (distInt β) ^ 2) ^ (ρ₀ / 4) +
              (2 : ℝ) ^ lam₀ + 10 * (M : ℝ) * (2 : ℝ) ^ (-(ρ₀ : ℤ))) := by ring
    have hexp_bd : (1 - (1 / 64 : ℝ) * (distInt β) ^ 2) ^ (ρ₀ / 4) ≤
        Real.exp (-(1 / 64 : ℝ) * (distInt β) ^ 2 * ((ρ₀ / 4 : ℕ) : ℝ)) := by
      have h1m : 0 ≤ 1 - (1 / 64 : ℝ) * (distInt β) ^ 2 := by
        have := distInt_le_half β; have := distInt_nonneg β; nlinarith
      have h1e : 1 - (1 / 64 : ℝ) * (distInt β) ^ 2 ≤ Real.exp (-(1 / 64 : ℝ) * (distInt β) ^ 2) := by
        linarith [Real.add_one_le_exp (-(1 / 64 : ℝ) * (distInt β) ^ 2)]
      calc (1 - (1 / 64 : ℝ) * (distInt β) ^ 2) ^ (ρ₀ / 4)
          ≤ (Real.exp (-(1 / 64 : ℝ) * (distInt β) ^ 2)) ^ (ρ₀ / 4) :=
            pow_le_pow_left₀ h1m h1e _
        _ = Real.exp (((ρ₀ / 4 : ℕ) : ℝ) * (-(1 / 64 : ℝ) * (distInt β) ^ 2)) :=
            (Real.exp_natCast_mul _ _).symm
        _ = Real.exp (-(1 / 64 : ℝ) * (distInt β) ^ 2 * ((ρ₀ / 4 : ℕ) : ℝ)) := by ring_nf
    have hR₀_div_M : (R₀ : ℝ) / (M : ℝ) ≤ (2 : ℝ) ^ (-(ρ₀ : ℤ)) := by
      have hle : R₀ * 2 ^ ρ₀ ≤ M := by
        simp only [R₀]; rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by simp only [lam₀] at hlam₀_le_Mexp; omega)
      rw [zpow_neg, zpow_natCast, div_le_iff₀ hMpos]
      calc (R₀ : ℝ) = (R₀ : ℝ) * ((2 : ℝ) ^ ρ₀ * ((2 : ℝ) ^ ρ₀)⁻¹) := by
            rw [mul_inv_cancel₀ (by positivity), mul_one]
        _ = ((R₀ : ℝ) * (2 : ℝ) ^ ρ₀) * ((2 : ℝ) ^ ρ₀)⁻¹ := by ring
        _ ≤ (M : ℝ) * ((2 : ℝ) ^ ρ₀)⁻¹ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
        _ = ((2 : ℝ) ^ ρ₀)⁻¹ * (M : ℝ) := by ring
    have hmain_comb :
        4 / ((D : ℝ) * (M : ℝ) * (R₀ : ℝ)) *
          ((D : ℝ) * (R₀ : ℝ) * ((M : ℝ) * (1 - (1 / 64 : ℝ) * (distInt β) ^ 2) ^ (ρ₀ / 4) +
            (2 : ℝ) ^ lam₀ + 10 * (M : ℝ) * (2 : ℝ) ^ (-(ρ₀ : ℤ)))) =
        4 * (1 - (1 / 64 : ℝ) * (distInt β) ^ 2) ^ (ρ₀ / 4) +
          4 * ((2 : ℝ) ^ lam₀ / (M : ℝ)) + 40 * (2 : ℝ) ^ (-(ρ₀ : ℤ)) := by
      field_simp [hDpos.ne', hMpos.ne', (by positivity : (R₀ : ℝ) ≠ 0)]
      ring
    have hstep := hT_sq_vdc.trans (add_le_add (mul_le_mul_of_nonneg_left hsum_d (by positivity)) le_rfl)
    rw [hmain_comb] at hstep
    have h23 : (2 / 3 : ℝ) * (R₀ : ℝ) / (M : ℝ) ≤ (2 : ℝ) ^ (-(ρ₀ : ℤ)) := by
      have h1 : (2 / 3 : ℝ) * (R₀ : ℝ) / (M : ℝ) = (2 / 3 : ℝ) * ((R₀ : ℝ) / (M : ℝ)) := by ring
      rw [h1]
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(ρ₀ : ℤ)) := by positivity
      linarith [mul_le_mul_of_nonneg_left hR₀_div_M (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    linarith
  -- Step 5: Take square root and compare exponents with c * L
  have hrt := sqrt_step (dyadicBlockAvg_nonneg L κ β a) (by positivity) (by positivity) hT_sq_final
  have hexp1 : 2 * (Real.exp (-(1 / 64 : ℝ) * (distInt β) ^ 2 * ((ρ₀ / 4 : ℕ) : ℝ))) ^ (1 / 2 : ℝ) ≤
      3 * Real.exp (-c * (distInt β) ^ 2 * (L : ℝ)) := by
    rw [← Real.exp_mul]
    have hρ4 : (L : ℝ) / 2000 ≤ ((ρ₀ / 4 : ℕ) : ℝ) := by
      have h1 : 4 * (ρ₀ / 4) + 3 ≥ ρ₀ := by omega
      have h1R : (ρ₀ : ℝ) - 3 ≤ 4 * ((ρ₀ / 4 : ℕ) : ℝ) := by
        have : (ρ₀ : ℝ) ≤ 4 * ((ρ₀ / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast h1
        linarith
      have hL2000 : (2000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have hexp_le : -(1 / 64 : ℝ) * (distInt β) ^ 2 * ((ρ₀ / 4 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤
        -c * (distInt β) ^ 2 * (L : ℝ) := by
      have hsq_nn : 0 ≤ (distInt β) ^ 2 := sq_nonneg _
      have h1 : c * (L : ℝ) ≤ (1 / 128 : ℝ) * ((ρ₀ / 4 : ℕ) : ℝ) := by
        calc c * (L : ℝ) ≤ (1 / 256000 : ℝ) * (L : ℝ) :=
              mul_le_mul_of_nonneg_right hc_le (by positivity)
          _ = (1 / 128 : ℝ) * ((L : ℝ) / 2000) := by ring
          _ ≤ (1 / 128 : ℝ) * ((ρ₀ / 4 : ℕ) : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hsq_nn
      linarith
    calc 2 * Real.exp (-(1 / 64 : ℝ) * (distInt β) ^ 2 * ((ρ₀ / 4 : ℕ) : ℝ) * (1 / 2 : ℝ))
        ≤ 2 * Real.exp (-c * (distInt β) ^ 2 * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
      _ ≤ 3 * Real.exp (-c * (distInt β) ^ 2 * (L : ℝ)) := by linarith [Real.exp_pos (-c * (distInt β) ^ 2 * (L : ℝ))]
  have hexp2 : (45 * (2 : ℝ) ^ (-(ρ₀ : ℤ))) ^ (1 / 2 : ℝ) ≤ 7 * (2 : ℝ) ^ (-c * (L : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have h45 : (45 : ℝ) ^ (1 / 2 : ℝ) ≤ 7 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
    have h2pow : ((2 : ℝ) ^ (-(ρ₀ : ℤ))) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-c * (L : ℝ)) := by
      rw [← Real.rpow_intCast (2 : ℝ) (-(ρ₀ : ℤ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have hL2000 : (2000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hcL : c * (L : ℝ) ≤ (1 / 256000 : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_right hc_le (by positivity)
      linarith
    exact mul_le_mul h45 h2pow (by positivity) (by norm_num)
  linarith

/-! ## Axiom audit -/

#print axioms ap_sum_eq_range
#print axioms gem3a2_case1

end DigitSums.D2Gem3aLargeCase1
