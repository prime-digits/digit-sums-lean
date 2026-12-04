/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Paper D2 §4.1 (Task L023):
- Corrected `lem:e42-margins` (`m(ℓ, P) > 0` for `ℓ ≥ 685`, `ρ(ℓ, P) ≥ 0.0906` for `ℓ ≥ 703`),
- `lem:e42-orbit` (a) second claim (`K_w(h, ℓ) ≥ ⌊ℓ/B⌋`) and monotonicity of `K_w` / `Δ_q`,
- `thm:e42-threshold` (a), (b) shape-to-threshold bounds and constant `n / (250 √L)`,
- `lem:e46-margins` certified hand-off from `48 ≤ ℓ ≤ 1500` to `ℓ ≥ 1500`.
-/
import DigitSums.D2Margins

open Finset Real BigOperators

namespace DigitSums.D2E42Margins

open DigitSums
open DigitSums.D2Explicit
open DigitSums.D2Explicit2
open DigitSums.D2Margins

/-! ## 1. Exact margin quantities, window constants, and `gammaE` helpers -/

/-- `ρ(ℓ, P) = 8 m(ℓ, P) / γ(ℓ)` as printed in Paper D2 §4.1 (`lem:e42-shape`, `lem:e42-margins`). -/
noncomputable def rhoE42 (ℓ P : ℕ) (Δ : ℕ → ℝ) : ℝ :=
  8 * mE42 ℓ P Δ / gammaE ℓ

/-- Real-valued window constants `V_w` from `lem:window` (`V_4 = 0.9675, ..., V_12 = 0.7981`). -/
noncomputable def VwReal (w : ℕ) : ℝ := (VwQ w : ℝ)

lemma VwReal_nonneg {w : ℕ} (hw : w ∈ ({4, 6, 8, 10, 12} : Finset ℕ)) : 0 ≤ VwReal w := by
  fin_cases hw <;> norm_num [VwReal, VwQ]

lemma VwReal_le_one {w : ℕ} (hw : w ∈ ({4, 6, 8, 10, 12} : Finset ℕ)) : VwReal w ≤ 1 := by
  fin_cases hw <;> norm_num [VwReal, VwQ]

lemma gammaE_ge_local {ℓ : ℕ} (hℓ : 15 ≤ ℓ) :
    1 / Real.sqrt (2 * ((ℓ : ℝ) + 1)) ≤ gammaE ℓ := by
  have h1 := D2Margins.gamma_sq_lower ℓ hℓ
  have hFc : (31 : ℝ) / 100 ≤ ((FcQ : ℚ) : ℝ) := by unfold FcQ; push_cast; norm_num
  have hkb : (((ℓ + 1) / 2 : ℕ) : ℝ) + 1 / 4 ≤ (31 : ℝ) / 50 * ((ℓ : ℝ) + 1) := by
    have : 2 * ((ℓ + 1) / 2) ≤ ℓ + 1 := Nat.mul_div_le (ℓ + 1) 2
    have h2 : (2 : ℝ) * (((ℓ + 1) / 2 : ℕ) : ℝ) ≤ (ℓ : ℝ) + 1 := by exact_mod_cast this
    have hℓr : (15 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hγ_nn : 0 ≤ gammaE ℓ := D2Margins.gammaE_nonneg ℓ
  have hsq : (1 / Real.sqrt (2 * ((ℓ : ℝ) + 1))) ^ 2 ≤ gammaE ℓ ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (gammaE ℓ)]
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hγ_nn] at this

lemma gammaE_antitone_local : Antitone gammaE := by
  have hgC_anti : Antitone gC := by
    refine antitone_nat_of_succ_le fun k => ?_
    rw [D2Margins.gC_succ]
    have hnn : 0 ≤ gC k := by unfold gC; positivity
    have hfrac : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith
  refine antitone_nat_of_succ_le fun n => ?_
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    subst hn
    rw [D2Margins.gammaE_even, D2Margins.gammaE_odd]
    exact hgC_anti (Nat.le_succ k)
  · subst hk
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, D2Margins.gammaE_odd, D2Margins.gammaE_even]

/-! ## 2. `lem:e42-orbit` (a) second claim: `K_w(h, ℓ) ≥ ⌊ℓ / B⌋` and monotonicity -/

private def distMod (q : ℕ) (h : ℤ) (j : ℕ) : ℕ :=
  let u := ((2 ^ j * h) % (q : ℤ)).toNat
  min u (q - u)

private lemma distMod_pos {q : ℕ} (hq3 : 3 ≤ q) (hqodd : Odd q)
    {h : ℤ} (hndvd : ¬ (q : ℤ) ∣ h) (j : ℕ) :
    1 ≤ distMod q h j ∧ 2 * distMod q h j ≤ q := by
  unfold distMod
  set r : ℤ := (2 ^ j * h) % (q : ℤ)
  have hqpos : (0 : ℤ) < (q : ℤ) := by omega
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hqpos)
  have hrlt : r < (q : ℤ) := Int.emod_lt_of_pos _ hqpos
  have hne0 : r ≠ 0 := by
    intro h0
    have hdvd : (q : ℤ) ∣ 2 ^ j * h := Int.dvd_of_emod_eq_zero h0
    have hcop : IsCoprime (q : ℤ) ((2 : ℤ) ^ j) := by
      have h2 : Nat.Coprime q (2 ^ j) := by
        refine Nat.Coprime.pow_right j ?_
        rcases hqodd with ⟨k, rfl⟩
        exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
      exact_mod_cast h2.isCoprime
    exact hndvd (hcop.dvd_of_dvd_mul_left hdvd)
  have hu1 : 1 ≤ r.toNat := by omega
  have hult : r.toNat < q := by omega
  constructor
  · exact le_min hu1 (by omega)
  · by_cases hle : r.toNat ≤ q - r.toNat
    · rw [min_eq_left hle]; omega
    · rw [min_eq_right (by omega)]; omega

private lemma distMod_succ {q : ℕ} (hqpos : 0 < q) (h : ℤ) (j : ℕ) :
    (2 * distMod q h j ≤ q / 2 → distMod q h (j + 1) = 2 * distMod q h j) ∧
    (q / 2 < 2 * distMod q h j → distMod q h (j + 1) = q - 2 * distMod q h j) := by
  unfold distMod
  set r : ℤ := (2 ^ j * h) % (q : ℤ)
  set r' : ℤ := (2 ^ (j + 1) * h) % (q : ℤ)
  have hqp : (0 : ℤ) < (q : ℤ) := by omega
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hqp)
  have hrlt : r < (q : ℤ) := Int.emod_lt_of_pos _ hqp
  have hr'_eq : r' = (2 * r) % (q : ℤ) := by
    dsimp only [r', r]
    rw [pow_succ', mul_assoc, Int.mul_emod, Int.mul_emod 2 _ (q : ℤ), Int.emod_emod]
  have hcase : (2 * r < (q : ℤ) ∧ r' = 2 * r) ∨ ((q : ℤ) ≤ 2 * r ∧ r' = 2 * r - q) := by
    by_cases hlt : 2 * r < (q : ℤ)
    · left; refine ⟨hlt, ?_⟩
      rw [hr'_eq, Int.emod_eq_of_lt (by omega) hlt]
    · right; refine ⟨by omega, ?_⟩
      rw [hr'_eq]
      have hsub : 2 * r = (2 * r - q) + q := by omega
      conv_lhs => rw [hsub]
      rw [Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
  set u := r.toNat
  set u' := r'.toNat
  have hu_eq : (u : ℤ) = r := Int.toNat_of_nonneg hr0
  have hr'0 : 0 ≤ r' := Int.emod_nonneg _ (ne_of_gt hqp)
  have hu'_eq : (u' : ℤ) = r' := Int.toNat_of_nonneg hr'0
  have hcase_nat : (2 * u < q ∧ u' = 2 * u) ∨ (q ≤ 2 * u ∧ u' = 2 * u - q) := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; omega
    · right; omega
  have hu_lt : u < q := by omega
  constructor
  · intro hcond
    rcases hcase_nat with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · -- u < q/2 so min u (q - u) = u, u' = 2u ≤ q/2 so min u' (q - u') = 2u
      have hmin1 : min u (q - u) = u := min_eq_left (by omega)
      rw [hmin1] at hcond ⊢
      rw [h2, min_eq_left (by omega)]
    · -- u ≥ q/2 so min u (q - u) = q - u, u' = 2u - q = q - 2(q - u) ≥ q/2 so min u' (q - u') = 2(q - u)
      have hmin1 : min u (q - u) = q - u := min_eq_right (by omega)
      rw [hmin1] at hcond ⊢
      rw [h2, min_eq_right (by omega)]
      omega
  · intro hcond
    rcases hcase_nat with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hmin1 : min u (q - u) = u := min_eq_left (by omega)
      rw [hmin1] at hcond ⊢
      rw [h2, min_eq_right (by omega)]
    · have hmin1 : min u (q - u) = q - u := min_eq_right (by omega)
      rw [hmin1] at hcond ⊢
      rw [h2, min_eq_left (by omega)]
      omega

private lemma scanTest_iff_distMod (q : ℕ) (h : ℤ) (j : ℕ) :
    scanTest q h j ↔ q ≤ 6 * distMod q h j ∧ 3 * distMod q h j ≤ q := Iff.rfl

private lemma orbit_double_reach {q : ℕ} (hq3 : 3 ≤ q) (hqodd : Odd q)
    {h : ℤ} (hndvd : ¬ (q : ℤ) ∣ h) :
    ∀ k j, distMod q h j < q / 6 + 1 → q ≤ 6 * 2 ^ k * distMod q h j →
      ∃ t ≤ k, scanTest q h (j + t) := by
  intro k
  induction k with
  | zero =>
    intro j hlt hge
    have hd := distMod_pos hq3 hqodd hndvd j
    refine ⟨0, le_refl 0, ?_⟩
    rw [add_zero, scanTest_iff_distMod]
    simp only [pow_zero, mul_one] at hge
    omega
  | succ k ih =>
    intro j hlt hge
    by_cases hnow : q ≤ 6 * distMod q h j
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [add_zero, scanTest_iff_distMod]
      omega
    · have h2le : 2 * distMod q h j ≤ q / 2 := by omega
      have hnext := (distMod_succ (by omega : 0 < q) h j).1 h2le
      by_cases hhit : q ≤ 6 * distMod q h (j + 1)
      · refine ⟨1, by omega, ?_⟩
        rw [scanTest_iff_distMod]
        omega
      · have hlt' : distMod q h (j + 1) < q / 6 + 1 := by omega
        have hge' : q ≤ 6 * 2 ^ k * distMod q h (j + 1) := by
          rw [hnext]; rw [pow_succ] at hge; linarith
        obtain ⟨t, ht, hst⟩ := ih (j + 1) hlt' hge'
        refine ⟨t + 1, by omega, ?_⟩
        rwa [show j + (t + 1) = j + 1 + t by omega]

/-- First paragraph of `lem:window` / `lem:e42-orbit` (a): from any `i₀`, a window
`1/6 ≤ ‖2^j h / q‖ ≤ 1/3` starts at some `j` with `i₀ ≤ j ≤ i₀ + ⌈log₂ q⌉ - 1`. -/
theorem orbit_lands {q : ℕ} (hq3 : 3 ≤ q) (hqodd : Odd q)
    {h : ℤ} (hndvd : ¬ (q : ℤ) ∣ h) (i₀ : ℕ) :
    ∃ j, i₀ ≤ j ∧ j ≤ i₀ + Nat.clog 2 q - 1 ∧ scanTest q h j := by
  have hclog_ge2 : 2 ≤ Nat.clog 2 q := by
    have h1 : 1 < Nat.clog 2 q := by
      rw [Nat.lt_clog_iff_pow_lt (by norm_num)]
      omega
    omega
  have hq_le_pow : q ≤ 2 ^ Nat.clog 2 q := Nat.le_pow_clog (by norm_num) q
  have hd0 := distMod_pos hq3 hqodd hndvd i₀
  by_cases hok0 : scanTest q h i₀
  · exact ⟨i₀, le_refl _, by omega, hok0⟩
  · rw [scanTest_iff_distMod] at hok0
    by_cases hhi : q < 3 * distMod q h i₀
    · have hgt : q / 2 < 2 * distMod q h i₀ := by omega
      have hnext := (distMod_succ (by omega : 0 < q) h i₀).2 hgt
      have hd1 := distMod_pos hq3 hqodd hndvd (i₀ + 1)
      by_cases hok1 : scanTest q h (i₀ + 1)
      · exact ⟨i₀ + 1, by omega, by omega, hok1⟩
      · rw [scanTest_iff_distMod] at hok1
        have hlt1 : distMod q h (i₀ + 1) < q / 6 + 1 := by omega
        have hk_ge : q ≤ 6 * 2 ^ (Nat.clog 2 q - 2) * distMod q h (i₀ + 1) := by
          have hpow : 4 * 2 ^ (Nat.clog 2 q - 2) = 2 ^ Nat.clog 2 q := by
            have : 2 ^ 2 * 2 ^ (Nat.clog 2 q - 2) = 2 ^ (2 + (Nat.clog 2 q - 2)) :=
              (pow_add 2 2 _).symm
            rw [Nat.add_sub_of_le hclog_ge2] at this
            simpa using this
          nlinarith
        obtain ⟨t, ht, hst⟩ := orbit_double_reach hq3 hqodd hndvd (Nat.clog 2 q - 2) (i₀ + 1) hlt1 hk_ge
        exact ⟨i₀ + 1 + t, by omega, by omega, hst⟩
    · have hlt0 : distMod q h i₀ < q / 6 + 1 := by omega
      have hk_ge : q ≤ 6 * 2 ^ (Nat.clog 2 q - 1) * distMod q h i₀ := by
        have hpow : 2 * 2 ^ (Nat.clog 2 q - 1) = 2 ^ Nat.clog 2 q := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        nlinarith
      obtain ⟨t, ht, hst⟩ := orbit_double_reach hq3 hqodd hndvd (Nat.clog 2 q - 1) i₀ hlt0 hk_ge
      exact ⟨i₀ + t, by omega, by omega, hst⟩

private lemma scanAux_mono_fuel (q w ℓ : ℕ) (h : ℤ) :
    ∀ fuel₁ fuel₂ j, fuel₁ ≤ fuel₂ → scanAux q w ℓ h fuel₁ j ≤ scanAux q w ℓ h fuel₂ j := by
  intro fuel₁
  induction fuel₁ with
  | zero => intro _ _ _; simp [scanAux]
  | succ f₁ ih =>
    intro f₂ j hle
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      simp only [scanAux]
      split_ifs
      · exact Nat.add_le_add_right (ih f₂ _ (by omega)) 1
      · exact ih f₂ _ (by omega)

private lemma scanAux_ge_div {q w ℓ : ℕ} (hq3 : 3 ≤ q) (hqodd : Odd q) (hw : 1 ≤ w)
    {h : ℤ} (hndvd : ¬ (q : ℤ) ∣ h) :
    let B := Nat.clog 2 q + w - 1
    ∀ k fuel j, k * B ≤ ℓ - j → ℓ - j + 1 ≤ fuel → k ≤ scanAux q w ℓ h fuel j := by
  intro B k
  induction k with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ k ih =>
    intro fuel j hlen hfuel
    have hclog_pos : 1 ≤ Nat.clog 2 q := by
      have : 0 < Nat.clog 2 q := by rw [Nat.lt_clog_iff_pow_lt (by norm_num)]; omega
      omega
    have hB_pos : 1 ≤ B := by dsimp [B]; omega
    obtain ⟨j₀, hj₀_ge, hj₀_le, htest⟩ := orbit_lands hq3 hqodd hndvd j
    have hwalk : ∀ d fuel' i, i + d = j₀ → j ≤ i → j + (k + 1) * B ≤ ℓ →
        ℓ - i + 1 ≤ fuel' → k + 1 ≤ scanAux q w ℓ h fuel' i := by
      intro d
      induction d with
      | zero =>
        intro fuel' i hi hji hlen' hfuel'
        have hi_eq : i = j₀ := by omega
        rw [hi_eq] at hji hfuel' ⊢
        cases fuel' with
        | zero => omega
        | succ f' =>
          have hiw : j₀ + w ≤ ℓ := by
            have : j₀ - j + w ≤ B := by dsimp [B]; omega
            have : B ≤ (k + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos k)
            omega
          simp only [scanAux, hiw, htest, and_self, ↓reduceIte]
          have hrem : k * B ≤ ℓ - (j₀ + w) := by
            have : j₀ - j + w ≤ B := by dsimp [B]; omega
            have : (k + 1) * B = k * B + B := by ring
            omega
          exact Nat.add_le_add_right (ih f' (j₀ + w) hrem (by omega)) 1
      | succ d ihd =>
        intro fuel' i hi hji hlen' hfuel'
        cases fuel' with
        | zero => omega
        | succ f' =>
          simp only [scanAux]
          split_ifs with htake
          · have hrem : k * B ≤ ℓ - (i + w) := by
              have : i - j + w ≤ B := by dsimp [B]; omega
              have : (k + 1) * B = k * B + B := by ring
              omega
            have hf_rem : ℓ - (i + w) + 1 ≤ f' := by have := htake.1; omega
            exact Nat.add_le_add_right (ih f' (i + w) hrem hf_rem) 1
          · have hi_lt : i < ℓ := by
              have : B ≤ (k + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos k)
              dsimp [B] at *; omega
            exact ihd f' (i + 1) (by omega) (by omega) hlen' (by omega)
    have hlen_j : j + (k + 1) * B ≤ ℓ := by
      have : 1 ≤ (k + 1) * B := Nat.mul_pos (Nat.succ_pos k) hB_pos
      omega
    exact hwalk (j₀ - j) fuel j (by omega) (le_refl j) hlen_j hfuel

/-- **Second claim of `lem:e42-orbit` (a):** `K_w(h, ℓ) ≥ ⌊ℓ / B⌋` where `B = ⌈log₂ q⌉ + w - 1`. -/
theorem Kw_ge_div {q w ℓ : ℕ} (hq3 : 3 ≤ q) (hqodd : Odd q) (hw : 1 ≤ w)
    {h : ℤ} (hndvd : ¬ (q : ℤ) ∣ h) :
    ℓ / (Nat.clog 2 q + w - 1) ≤ Kw q w ℓ h := by
  unfold Kw
  apply scanAux_ge_div hq3 hqodd hw hndvd _ (ℓ + 1) 0
  · simp only [Nat.sub_zero]
    rw [mul_comm]
    exact Nat.mul_div_le ℓ (Nat.clog 2 q + w - 1)
  · omega

private lemma scanAux_mono_ell (q w : ℕ) (h : ℤ) (hw : 1 ≤ w) :
    ∀ fuel j ℓ₁ ℓ₂, ℓ₁ ≤ ℓ₂ → ℓ₁ - j + 1 ≤ fuel →
      scanAux q w ℓ₁ h fuel j ≤ scanAux q w ℓ₂ h (ℓ₂ - j + 1) j := by
  intro fuel
  induction fuel with
  | zero => intro j ℓ₁ ℓ₂ _ h1; omega
  | succ f ih =>
    intro j ℓ₁ ℓ₂ hℓ hf
    conv_rhs => rw [show ℓ₂ - j + 1 = (ℓ₂ - j) + 1 by omega]
    simp only [scanAux]
    split_ifs with h1 h2 h2
    · exact Nat.add_le_add_right
        (le_trans (ih (j + w) ℓ₁ ℓ₂ hℓ (by omega))
          (scanAux_mono_fuel q w ℓ₂ h _ _ _ (by omega))) 1
    · exfalso; exact h2 ⟨by omega, h1.2⟩
    · have hzero : scanAux q w ℓ₁ h f (j + 1) = 0 := by
        have hlt : ℓ₁ < j + w := by
          by_contra hge; exact h1 ⟨by omega, h2.2⟩
        have aux : ∀ g i, ℓ₁ < i + w → scanAux q w ℓ₁ h g i = 0 := by
          intro g; induction g with
          | zero => intro _ _; rfl
          | succ g ihg =>
            intro i hi
            simp only [scanAux]
            rw [ite_eq_right_iff.mpr (fun h => by omega)]
            exact ihg (i + 1) (by omega)
        exact aux f (j + 1) (by omega)
      omega
    · by_cases hlt1 : ℓ₁ < j + 1
      · have hzero : scanAux q w ℓ₁ h f (j + 1) = 0 := by
          have aux : ∀ g i, ℓ₁ < i + w → scanAux q w ℓ₁ h g i = 0 := by
            intro g; induction g with
            | zero => intro _ _; rfl
            | succ g ihg =>
              intro i hi
              simp only [scanAux]
              rw [ite_eq_right_iff.mpr (fun h => by omega)]
              exact ihg (i + 1) (by omega)
          exact aux f (j + 1) (by omega)
        omega
      · exact le_trans (ih (j + 1) ℓ₁ ℓ₂ hℓ (by omega))
          (scanAux_mono_fuel q w ℓ₂ h _ _ _ (by omega))

/-- Monotonicity of `K_w(h, ℓ)` in `ℓ`. -/
theorem Kw_mono_ell (q w : ℕ) (hw : 1 ≤ w) (h : ℤ) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    Kw q w ℓ₁ h ≤ Kw q w ℓ₂ h := by
  unfold Kw
  simpa using scanAux_mono_ell q w h hw (ℓ₁ + 1) 0 ℓ₁ ℓ₂ hℓ (by omega)

/-- Upper bound `Δ_q(ℓ) ≤ V_w^{⌊ℓ / B⌋}` from `Kw_ge_div`. -/
theorem DeltaQ_le_pow {q ℓ w : ℕ} (hq3 : 3 ≤ q) (hqodd : Odd q)
    (hw : w ∈ ({4, 6, 8, 10, 12} : Finset ℕ)) :
    DeltaQ q ℓ VwReal ≤ VwReal w ^ (ℓ / (Nat.clog 2 q + w - 1)) := by
  unfold DeltaQ
  refine le_trans (Finset.inf'_le _ hw) ?_
  have hw1 : 1 ≤ w := by fin_cases hw <;> omega
  have hV0 : 0 ≤ VwReal w := VwReal_nonneg hw
  have hV1 : VwReal w ≤ 1 := VwReal_le_one hw
  have hsum : ∑ j ∈ Ico 1 q, VwReal w ^ Kw q w ℓ (j : ℤ) ≤
      ∑ _j ∈ Ico 1 q, VwReal w ^ (ℓ / (Nat.clog 2 q + w - 1)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    simp only [mem_Ico] at hj
    have hndvd : ¬ (q : ℤ) ∣ (j : ℤ) := by
      intro hd; have := Int.le_of_dvd (by omega) hd; omega
    exact pow_le_pow_of_le_one hV0 hV1 (Kw_ge_div hq3 hqodd hw1 hndvd)
  calc 1 / (q : ℝ) * ∑ j ∈ Ico 1 q, VwReal w ^ Kw q w ℓ (j : ℤ)
      ≤ 1 / (q : ℝ) * ∑ _j ∈ Ico 1 q, VwReal w ^ (ℓ / (Nat.clog 2 q + w - 1)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((q - 1 : ℕ) : ℝ) / (q : ℝ) * VwReal w ^ (ℓ / (Nat.clog 2 q + w - 1)) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    _ ≤ 1 * VwReal w ^ (ℓ / (Nat.clog 2 q + w - 1)) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hV0 _)
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.sub_le q 1
    _ = VwReal w ^ (ℓ / (Nat.clog 2 q + w - 1)) := one_mul _

/-- Antitonicity of `Δ_q(ℓ)` in `ℓ`. -/
theorem DeltaQ_antitone {q ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    DeltaQ q ℓ₂ VwReal ≤ DeltaQ q ℓ₁ VwReal := by
  unfold DeltaQ
  apply Finset.le_inf'
  intro w hw
  have hw1 : 1 ≤ w := by fin_cases hw <;> omega
  refine le_trans (Finset.inf'_le _ hw) ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun j _ => ?_
  exact pow_le_pow_of_le_one (VwReal_nonneg hw) (VwReal_le_one hw) (Kw_mono_ell q w hw1 j hℓ)

lemma DeltaQ_nonneg (q ℓ : ℕ) : 0 ≤ DeltaQ q ℓ VwReal := by
  unfold DeltaQ
  apply Finset.le_inf'
  intro w hw
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => pow_nonneg (VwReal_nonneg hw) _)

/-! ## 3. `sigmaLe` and `sigmaGt` identities and analytic bounds -/

lemma sigmaLe_add_sigmaGt (P : ℕ) (hP : 2 ≤ P) :
    sigmaLe P + sigmaGt P = sigmaGt 2 := by
  unfold sigmaLe sigmaGt
  have hsumm : Summable (fun p : ℕ => if p.Prime ∧ 2 < p then 1 / (p : ℝ) ^ 2 else 0) := by
    refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity)
      (fun p => ?_) (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    split_ifs <;> [exact le_refl _; positivity]
  rw [← Summable.sum_add_tsum_nat_add (P + 1) hsumm]
  have h1 : ∑ p ∈ oddPrimesLe P, 1 / (p : ℝ) ^ 2 =
      ∑ p ∈ range (P + 1), if p.Prime ∧ 2 < p then 1 / (p : ℝ) ^ 2 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p; simp only [oddPrimesLe, mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h3, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h2⟩
  have h2 : ∑' p : ℕ, (if p.Prime ∧ P < p then 1 / (p : ℝ) ^ 2 else 0) =
      ∑' p : ℕ, (if (p + (P + 1)).Prime ∧ 2 < p + (P + 1) then 1 / ((p + (P + 1) : ℕ) : ℝ) ^ 2 else 0) := by
    have hsummP : Summable (fun p : ℕ => if p.Prime ∧ P < p then 1 / (p : ℝ) ^ 2 else 0) := by
      refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity)
        (fun p => ?_) (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
      split_ifs <;> [exact le_refl _; positivity]
    rw [← Summable.sum_add_tsum_nat_add (P + 1) hsummP]
    have hzero : ∑ p ∈ range (P + 1), (if p.Prime ∧ P < p then 1 / (p : ℝ) ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [mem_range] at hp; rw [ite_eq_right_iff.mpr (fun h => by omega)]
    rw [hzero, zero_add]
    refine tsum_congr fun p => ?_
    have hgt : P < p + (P + 1) ∧ 2 < p + (P + 1) := by omega
    simp [hgt.1, hgt.2]
  rw [h1, h2]

lemma sigma_two_le_coarse : sigmaGt 2 ≤ 20294 / 10 ^ 5 := by
  have h1 := sigmaLe_add_sigmaGt 157 (by norm_num)
  have h2 := D2Explicit2.sigmaLe157
  have h3 := D2Explicit2.sigmaGt157
  linarith

lemma sigmaGt_le_inv_sub_one {P : ℕ} (hP : 2 ≤ P) :
    sigmaGt P ≤ 1 / ((P : ℝ) - 1) := by
  have h := D2Explicit2.sigmaGt_le P (P / 2) (by omega) (fun _ => True) (fun _ _ _ _ => trivial)
  have hemp : (Ioc P (2 * (P / 2))).filter (fun _ => True) = ∅ := by
    rw [filter_eq_empty_iff]; intro n hn; simp only [mem_Ioc] at hn; omega
  rw [hemp, Finset.sum_empty, zero_add] at h
  refine le_trans h ?_
  have hPr : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  apply one_div_le_one_div_of_le (by linarith)
  have : P - 1 ≤ 2 * (P / 2) := by omega
  have h1 : ((P - 1 : ℕ) : ℝ) ≤ ((2 * (P / 2) : ℕ) : ℝ) := by exact_mod_cast this
  rw [Nat.cast_sub (by omega)] at h1; push_cast at h1; linarith

/-! ## 4. Analytic tail (`ℓ ≥ 9000`): unconditional proof of `lem:e42-margins` -/

lemma poly_le_two_pow_sub_one : ∀ c : ℕ, 14 ≤ c →
    16 * c ^ 2 + 176 * c + 484 ≤ 2 ^ (c - 1) := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
      have : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow]
    nlinarith

lemma sq_le_two_pow_sub26 : ∀ n : ℕ, 50 ≤ n → n ^ 2 ≤ 2 ^ (n - 26) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsub : k + 1 - 26 = (k - 26) + 1 := by omega
    rw [hsub, pow_succ' 2 (k - 26)]
    have hk2 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by clear ih; nlinarith
    linarith

lemma sq_8000_le_two_pow (n : ℕ) (hn : 4096 ≤ n) : (8000 * n) ^ 2 ≤ 2 ^ n := by
  have h1 : 8000 ^ 2 ≤ 2 ^ 26 := by decide
  have h2 : n ^ 2 ≤ 2 ^ (n - 26) := sq_le_two_pow_sub26 n (by omega)
  have hmul : 8000 ^ 2 * n ^ 2 ≤ 2 ^ 26 * 2 ^ (n - 26) := Nat.mul_le_mul h1 h2
  rw [← mul_pow, ← pow_add, show 26 + (n - 26) = n by omega] at hmul
  exact hmul

set_option maxRecDepth 20000 in
lemma V12_pow_le_inv_sq {ℓ : ℕ} (hℓ : 4096 ≤ ℓ) :
    VwReal 12 ^ (ℓ / (2 * Nat.clog 2 ℓ + 11)) ≤ 1 / (100 * (ℓ : ℝ) ^ 2) := by
  by_cases h8192 : 8193 ≤ ℓ
  · set c := Nat.clog 2 ℓ
    have hc14 : 14 ≤ c := by
      have : 13 < c := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by norm_num; omega)
      omega
    have hℓ_le : ℓ ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) ℓ
    have hℓ_gt : 2 ^ (c - 1) < ℓ :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega : c - 1 < c)
    have hpoly := poly_le_two_pow_sub_one c hc14
    set k := ℓ / (2 * c + 11)
    have hk_ge : 4 * (2 * c + 10) ≤ k := by
      dsimp [k]
      rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    have hV4 : VwReal 12 ^ 4 ≤ 1 / 2 := by unfold VwReal VwQ; norm_num
    have hV_le : VwReal 12 ^ k ≤ (1 / 2 : ℝ) ^ (2 * c + 10) := by
      calc VwReal 12 ^ k
          ≤ VwReal 12 ^ (4 * (2 * c + 10)) :=
            pow_le_pow_of_le_one (VwReal_nonneg (by simp)) (VwReal_le_one (by simp)) hk_ge
        _ = (VwReal 12 ^ 4) ^ (2 * c + 10) := by rw [pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ (2 * c + 10) :=
            pow_le_pow_left₀ (by positivity) hV4 _
    refine le_trans hV_le ?_
    rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
    have h1 : (100 : ℝ) * (ℓ : ℝ) ^ 2 ≤ (2 : ℝ) ^ 10 * ((2 : ℝ) ^ c) ^ 2 := by
      have hℓr : (ℓ : ℝ) ≤ (2 : ℝ) ^ c := by exact_mod_cast hℓ_le
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) c]
    have h2 : (2 : ℝ) ^ 10 * ((2 : ℝ) ^ c) ^ 2 = (2 : ℝ) ^ (2 * c + 10) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    linarith
  · -- 4096 ≤ ℓ < 8192: clog 2 ℓ ≤ 13, so ℓ / (2*clog + 11) ≥ 4096 / 37 = 110
    have hclog : Nat.clog 2 ℓ ≤ 13 := by
      rw [Nat.clog_le_iff_le_pow (by norm_num)]; omega
    have hk110 : 110 ≤ ℓ / (2 * Nat.clog 2 ℓ + 11) := by
      rw [Nat.le_div_iff_mul_le (by omega)]; omega
    have hV110 : VwReal 12 ^ 110 ≤ 1 / (100 * (8192 : ℝ) ^ 2) := by
      have hV4 : VwReal 12 ^ 4 ≤ 41 / 100 := by unfold VwReal VwQ; norm_num
      have hV12 : VwReal 12 ^ 12 ≤ 7 / 100 := by
        calc VwReal 12 ^ 12 = (VwReal 12 ^ 4) ^ 3 := by rw [← pow_mul]
          _ ≤ (41 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hV4 3
          _ ≤ 7 / 100 := by norm_num
      have hV108 : VwReal 12 ^ 108 ≤ 1 / (100 * (8192 : ℝ) ^ 2) := by
        have h9 : (7 / 100 : ℝ) ^ 3 ≤ 35 / 100000 := by norm_num
        have h27 : (35 / 100000 : ℝ) ^ 3 ≤ 1 / (100 * (8192 : ℝ) ^ 2) := by
          have h1 : (35 / 100000 : ℝ) ≤ 4 / 10000 := by norm_num
          calc (35 / 100000 : ℝ) ^ 3 ≤ (4 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
            _ = 64 / 1000000000000 := by norm_num
            _ ≤ 1 / (100 * (8192 : ℝ) ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num
        calc VwReal 12 ^ 108 = ((VwReal 12 ^ 12) ^ 3) ^ 3 := by rw [← pow_mul, ← pow_mul]
          _ ≤ ((7 / 100 : ℝ) ^ 3) ^ 3 :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hV12 3) 3
          _ ≤ (35 / 100000 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h9 3
          _ ≤ 1 / (100 * (8192 : ℝ) ^ 2) := h27
      exact le_trans (pow_le_pow_of_le_one (VwReal_nonneg (by simp)) (VwReal_le_one (by simp)) (by norm_num : 108 ≤ 110)) hV108
    refine le_trans (pow_le_pow_of_le_one (VwReal_nonneg (by simp)) (VwReal_le_one (by simp)) hk110) ?_
    refine le_trans hV110 ?_
    apply one_div_le_one_div_of_le (by positivity)
    have hℓr : (ℓ : ℝ) ≤ 8192 := by exact_mod_cast (by omega : ℓ ≤ 8192)
    nlinarith

/-- Sharp odd-integer tail bound `σ_>(P) ≤ 1 / (2 * (P - 2))` for `P ≥ 4`. -/
lemma sigmaGt_le_half_inv {P : ℕ} (hP : 4 ≤ P) :
    sigmaGt P ≤ 1 / (2 * ((P : ℝ) - 2)) := by
  unfold sigmaGt
  -- Every prime p > P is odd (since P ≥ 4 > 2), so p = 2m + 1 with 2m ≥ P.
  -- Sum over all odd integers ≥ 2*(P/2) + 1: 1/(2m+1)^2 ≤ (1/(2m) - 1/(2m+2))/2.
  set m0 := P / 2
  have hm0 : 2 ≤ m0 := by omega
  have hsum_odd : ∀ N : ℕ,
      ∑ k ∈ range N, (1 : ℝ) / ((2 * (m0 + k) + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / (4 * (m0 : ℝ)) := by
    intro N
    have htele : ∀ k, (1 : ℝ) / ((2 * (m0 + k) + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / (4 * ((m0 + k : ℕ) : ℝ)) - 1 / (4 * ((m0 + k + 1 : ℕ) : ℝ)) := by
      intro k
      have hpos1 : (0 : ℝ) < ((m0 + k : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((m0 + k + 1 : ℕ) : ℝ) := by positivity
      have hpos3 : (0 : ℝ) < ((2 * (m0 + k) + 1 : ℕ) : ℝ) := by positivity
      rw [div_sub_div _ _ (by positivity) (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith
    calc ∑ k ∈ range N, (1 : ℝ) / ((2 * (m0 + k) + 1 : ℕ) : ℝ) ^ 2
        ≤ ∑ k ∈ range N, (1 / (4 * ((m0 + k : ℕ) : ℝ)) - 1 / (4 * ((m0 + k + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun k _ => htele k
      _ = 1 / (4 * ((m0 + 0 : ℕ) : ℝ)) - 1 / (4 * ((m0 + N : ℕ) : ℝ)) := by
          have := Finset.sum_range_sub' (fun k => 1 / (4 * ((m0 + k : ℕ) : ℝ))) N
          simpa [add_assoc] using this
      _ ≤ 1 / (4 * (m0 : ℝ)) := by simp; positivity
  have htsum : sigmaGt P ≤ 1 / (4 * (m0 : ℝ)) := by
    unfold sigmaGt
    apply Real.tsum_le_of_sum_le (fun p => by dsimp only; split_ifs <;> positivity)
    intro s
    -- Map every prime p ∈ s with p > P to k = (p - 1)/2 - m0
    set N := s.sup id + 1
    have hsub : ∑ p ∈ s, (if p.Prime ∧ P < p then 1 / (p : ℝ) ^ 2 else 0) ≤
        ∑ k ∈ range N, (1 : ℝ) / ((2 * (m0 + k) + 1 : ℕ) : ℝ) ^ 2 := by
      rw [← Finset.sum_filter]
      let f : ℕ → ℕ := fun p => (p - 1) / 2 - m0
      have hinj : Set.InjOn f ↑(s.filter (fun p => p.Prime ∧ P < p)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        simp only [mem_coe, mem_filter] at hp₁ hp₂
        have ho1 : Odd p₁ := hp₁.2.1.odd_of_ne_two (by omega)
        have ho2 : Odd p₂ := hp₂.2.1.odd_of_ne_two (by omega)
        rcases ho1 with ⟨a₁, ha₁⟩; rcases ho2 with ⟨a₂, ha₂⟩
        dsimp [f] at heq; omega
      have hrew : ∑ p ∈ s.filter (fun p => p.Prime ∧ P < p), (1 : ℝ) / (p : ℝ) ^ 2 =
          ∑ k ∈ (s.filter (fun p => p.Prime ∧ P < p)).image f,
            (1 : ℝ) / ((2 * (m0 + k) + 1 : ℕ) : ℝ) ^ 2 := by
        rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [mem_filter] at hp
        have ho : Odd p := hp.2.1.odd_of_ne_two (by omega)
        rcases ho with ⟨a, ha⟩
        have heq : 2 * (m0 + f p) + 1 = p := by dsimp [f]; omega
        rw [heq]
      rw [hrew]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro k hk
      simp only [mem_image, mem_filter, mem_range] at hk ⊢
      rcases hk with ⟨p, ⟨hps, hp1, hp2⟩, rfl⟩
      have hle : p ≤ s.sup id := Finset.le_sup (f := id) hps
      dsimp [f]; omega
    exact le_trans hsub (hsum_odd N)
  refine le_trans htsum ?_
  have hPr : (4 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  apply one_div_le_one_div_of_le (by linarith)
  have : P - 2 ≤ 2 * m0 := by omega
  have h1 : ((P - 2 : ℕ) : ℝ) ≤ (2 * m0 : ℕ) := by exact_mod_cast this
  rw [Nat.cast_sub (by omega)] at h1; push_cast at h1; linarith

/-- **Analytic tail of `lem:e42-margins` (unconditional for all `ℓ ≥ 4096`).**
Taking `P = ℓ` and `w = 12` gives `m(ℓ, ℓ) > 0` and `ρ(ℓ, ℓ) ≥ 0.0906` for every `ℓ ≥ 4096`,
using only `DeltaQ_le_pow`, `sigma_two_le_coarse`, `sigmaGt_le_half_inv`, and `gammaE_ge_local`. -/
theorem lem_e42_margins_tail {ℓ : ℕ} (hℓ : 4096 ≤ ℓ) :
    0 < mE42 ℓ ℓ (fun p => DeltaQ (p ^ 2) ℓ VwReal) ∧
    (906 : ℝ) / 10000 ≤ rhoE42 ℓ ℓ (fun p => DeltaQ (p ^ 2) ℓ VwReal) := by
  have hγ_pos : 0 < gammaE ℓ :=
    lt_of_lt_of_le (by positivity) (gammaE_ge_local (by omega))
  have hσ_le : sigmaLe ℓ ≤ 20294 / 10 ^ 5 := by
    have h1 := sigmaLe_add_sigmaGt ℓ (by omega)
    have h2 := sigmaGt_nonneg ℓ
    have h3 := sigma_two_le_coarse
    linarith
  have hσg_le : sigmaGt ℓ ≤ 1 / (2 * ((ℓ : ℝ) - 2)) := sigmaGt_le_half_inv (by omega)
  have hsum_Δ : ∑ p ∈ oddPrimesLe ℓ, DeltaQ (p ^ 2) ℓ VwReal ≤ 1 / (100 * (ℓ : ℝ)) := by
    have hterm : ∀ p ∈ oddPrimesLe ℓ, DeltaQ (p ^ 2) ℓ VwReal ≤ 1 / (100 * (ℓ : ℝ) ^ 2) := by
      intro p hp
      simp only [oddPrimesLe, mem_filter, mem_Icc] at hp
      have hp3 : 3 ≤ p := hp.1.1
      have hp_odd : Odd p := hp.2.odd_of_ne_two (by omega)
      have hq3 : 3 ≤ p ^ 2 := by nlinarith
      have hqodd : Odd (p ^ 2) := hp_odd.pow
      have hclog : Nat.clog 2 (p ^ 2) ≤ 2 * Nat.clog 2 ℓ := by
        rw [Nat.clog_le_iff_le_pow (by norm_num)]
        have h1 : p ≤ 2 ^ Nat.clog 2 ℓ := le_trans hp.1.2 (Nat.le_pow_clog (by norm_num) ℓ)
        calc p ^ 2 ≤ (2 ^ Nat.clog 2 ℓ) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 2 ^ (2 * Nat.clog 2 ℓ) := by rw [← pow_mul, mul_comm]
      have hdiv : ℓ / (2 * Nat.clog 2 ℓ + 11) ≤ ℓ / (Nat.clog 2 (p ^ 2) + 11) :=
        Nat.div_le_div_left (by omega) (by omega)
      refine le_trans (DeltaQ_le_pow hq3 hqodd (by simp : (12 : ℕ) ∈ ({4, 6, 8, 10, 12} : Finset ℕ))) ?_
      refine le_trans (pow_le_pow_of_le_one (VwReal_nonneg (by simp)) (VwReal_le_one (by simp)) hdiv) ?_
      exact V12_pow_le_inv_sq hℓ
    have hcard : (oddPrimesLe ℓ).card ≤ ℓ := by
      calc (oddPrimesLe ℓ).card ≤ (Icc 3 ℓ).card := card_le_card (filter_subset _ _)
        _ ≤ ℓ := by rw [Nat.card_Icc]; omega
    calc ∑ p ∈ oddPrimesLe ℓ, DeltaQ (p ^ 2) ℓ VwReal
        ≤ ∑ _p ∈ oddPrimesLe ℓ, (1 / (100 * (ℓ : ℝ) ^ 2)) := Finset.sum_le_sum hterm
      _ = ((oddPrimesLe ℓ).card : ℝ) * (1 / (100 * (ℓ : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ℓ : ℝ) * (1 / (100 * (ℓ : ℝ) ^ 2)) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 1 / (100 * (ℓ : ℝ)) := by
          have hℓne : (ℓ : ℝ) ≠ 0 := by positivity
          field_simp [hℓne]
  have hsqrt_err : 8 / Real.sqrt ((2 : ℝ) ^ ℓ) ≤ 1 / (1000 * (ℓ : ℝ)) := by
    have h2 : (8000 * (ℓ : ℝ)) ^ 2 ≤ (2 : ℝ) ^ ℓ := by
      exact_mod_cast sq_8000_le_two_pow ℓ hℓ
    have h3 : 8000 * (ℓ : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ ℓ) := by
      have := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq (by positivity)] at this
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by positivity)]
    linarith
  have hℓr : (4096 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓ2_pos : (0 : ℝ) < (ℓ : ℝ) - 2 := by linarith
  have hE_le : 2 * sigmaGt ℓ + 2 * ∑ p ∈ oddPrimesLe ℓ, DeltaQ (p ^ 2) ℓ VwReal +
      8 / Real.sqrt ((2 : ℝ) ^ ℓ) ≤ 1.03 / ((ℓ : ℝ) - 2) := by
    have h1 : 1 / (100 * (ℓ : ℝ)) ≤ 1 / (100 * ((ℓ : ℝ) - 2)) :=
      one_div_le_one_div_of_le (by linarith : (0 : ℝ) < 100 * ((ℓ : ℝ) - 2)) (by linarith)
    have h2 : 1 / (1000 * (ℓ : ℝ)) ≤ 1 / (1000 * ((ℓ : ℝ) - 2)) :=
      one_div_le_one_div_of_le (by linarith : (0 : ℝ) < 1000 * ((ℓ : ℝ) - 2)) (by linarith)
    have ha : 2 * (1 / (2 * ((ℓ : ℝ) - 2))) = 1 / ((ℓ : ℝ) - 2) := by
      field_simp [ne_of_gt hℓ2_pos]
    have hb : 2 * (1 / (100 * ((ℓ : ℝ) - 2))) + 1 / (1000 * ((ℓ : ℝ) - 2)) =
        0.021 * (1 / ((ℓ : ℝ) - 2)) := by
      field_simp [ne_of_gt hℓ2_pos]; norm_num
    have hc : 1.03 / ((ℓ : ℝ) - 2) = 1.03 * (1 / ((ℓ : ℝ) - 2)) := by ring
    have hnn : 0 ≤ 1 / ((ℓ : ℝ) - 2) := by positivity
    linarith
  have h8E_div_γ : 8 * (2 * sigmaGt ℓ + 2 * ∑ p ∈ oddPrimesLe ℓ, DeltaQ (p ^ 2) ℓ VwReal +
      8 / Real.sqrt ((2 : ℝ) ^ ℓ)) / gammaE ℓ ≤ 0.3 := by
    have hγ := gammaE_ge_local (by omega : 15 ≤ ℓ)
    have h1 : 8 * (1.03 / ((ℓ : ℝ) - 2)) / (1 / Real.sqrt (2 * ((ℓ : ℝ) + 1))) ≤ 0.3 := by
      rw [div_eq_mul_inv, one_div, inv_inv]
      have hsq : 2 * ((ℓ : ℝ) + 1) ≤ (0.3 / 8.24 * ((ℓ : ℝ) - 2)) ^ 2 := by nlinarith
      have hrt : Real.sqrt (2 * ((ℓ : ℝ) + 1)) ≤ 0.3 / 8.24 * ((ℓ : ℝ) - 2) := by
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by linarith)] at this
      have : 8 * (1.03 / ((ℓ : ℝ) - 2)) * Real.sqrt (2 * ((ℓ : ℝ) + 1)) =
          8.24 * Real.sqrt (2 * ((ℓ : ℝ) + 1)) / ((ℓ : ℝ) - 2) := by ring
      rw [this, div_le_iff₀ hℓ2_pos]
      linarith
    have hE_nn : 0 ≤ 2 * sigmaGt ℓ + 2 * ∑ p ∈ oddPrimesLe ℓ, DeltaQ (p ^ 2) ℓ VwReal +
        8 / Real.sqrt ((2 : ℝ) ^ ℓ) := by
      have h1 := sigmaGt_nonneg ℓ
      have h2 := Finset.sum_nonneg (s := oddPrimesLe ℓ) (fun p _ => DeltaQ_nonneg (p ^ 2) ℓ)
      positivity
    refine le_trans ?_ h1
    refine div_le_div₀ (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1.03) (le_of_lt hℓ2_pos)]) (mul_le_mul_of_nonneg_left hE_le (by norm_num))
      (by positivity) hγ
  have hrho : (906 : ℝ) / 10000 ≤ rhoE42 ℓ ℓ (fun p => DeltaQ (p ^ 2) ℓ VwReal) := by
    unfold rhoE42 mE42
    have hne : gammaE ℓ ≠ 0 := ne_of_gt hγ_pos
    have hrew : 8 * (gammaE ℓ / 8 * (1 - 2 * sigmaLe ℓ) - 2 * sigmaGt ℓ -
        2 * ∑ p ∈ oddPrimesLe ℓ, DeltaQ (p ^ 2) ℓ VwReal - 8 / Real.sqrt (2 ^ ℓ)) / gammaE ℓ =
        (1 - 2 * sigmaLe ℓ) -
        8 * (2 * sigmaGt ℓ + 2 * ∑ p ∈ oddPrimesLe ℓ, DeltaQ (p ^ 2) ℓ VwReal +
          8 / Real.sqrt (2 ^ ℓ)) / gammaE ℓ := by
      field_simp [hne]; ring
    rw [hrew]; linarith
  refine ⟨?_, hrho⟩
  unfold rhoE42 at hrho
  have h1 : (906 : ℝ) / 10000 * gammaE ℓ ≤ 8 * mE42 ℓ ℓ (fun p => DeltaQ (p ^ 2) ℓ VwReal) :=
    (le_div_iff₀ hγ_pos).mp hrho
  linarith

/-! ## 5. Fast fixed-point `10^9` exact rational block checker for `685 ≤ ℓ ≤ 8999` -/

def primesA : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199]

def primesB : List ℕ :=
  [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397]

def primesC : List ℕ :=
  [401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
   521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]

def primesD : List ℕ :=
  [601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]

def primes719 : List ℕ := primesA ++ primesB ++ primesC ++ primesD

set_option maxRecDepth 20000 in
private lemma oddA : (Icc 3 200).filter Nat.Prime = primesA.toFinset := by decide
set_option maxRecDepth 20000 in
private lemma oddB : (Icc 201 400).filter Nat.Prime = primesB.toFinset := by decide
set_option maxRecDepth 20000 in
private lemma oddC : (Icc 401 600).filter Nat.Prime = primesC.toFinset := by decide
set_option maxRecDepth 20000 in
private lemma oddD : (Icc 601 719).filter Nat.Prime = primesD.toFinset := by decide

theorem oddPrimesLe719 : oddPrimesLe 719 = primes719.toFinset := by
  have hcov : Icc 3 719 = Icc 3 200 ∪ Icc 201 400 ∪ Icc 401 600 ∪ Icc 601 719 := by
    ext x; simp only [mem_Icc, mem_union]; omega
  unfold oddPrimesLe primes719
  rw [hcov, filter_union, filter_union, filter_union, oddA, oddB, oddC, oddD]
  simp only [List.toFinset_append]

set_option maxRecDepth 20000 in
theorem primes719_nodup : primes719.Nodup := by
  have h : primes719.Pairwise (· < ·) := by decide
  exact h.imp (fun {a b} hab => ne_of_lt hab)

def ps719 (P : ℕ) : List ℕ := primes719.filter (fun p => decide (p ≤ P))

lemma oddPrimesLe_eq_ps719 {P : ℕ} (hP : P ≤ 719) :
    oddPrimesLe P = (ps719 P).toFinset := by
  ext p
  simp only [ps719, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  have hmem : p ∈ primes719 ↔ p ∈ oddPrimesLe 719 := by
    rw [oddPrimesLe719, List.mem_toFinset]
  rw [hmem]
  simp only [oddPrimesLe, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, le_trans h2 hP⟩, h3⟩, h2⟩
  · rintro ⟨⟨⟨h1, _⟩, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩

lemma sum_oddPrimesLe719 {P : ℕ} (hP : P ≤ 719) (f : ℕ → ℝ) :
    ∑ p ∈ oddPrimesLe P, f p = ((ps719 P).map f).sum := by
  have hnd : (ps719 P).Nodup := primes719_nodup.filter _
  rw [oddPrimesLe_eq_ps719 hP, List.sum_toFinset _ hnd]

/-- Fixed-point `10^9` lower and upper bounds on `σ(P) = ∑_{3 ≤ p ≤ P} p^{-2}` for `P ≤ 719`. -/
def sigLoN (P : ℕ) : ℕ := ((ps719 P).map (fun p => 10 ^ 9 / (p ^ 2))).sum
def sigHiN (P : ℕ) : ℕ := ((ps719 P).map (fun p => (10 ^ 9 + p ^ 2 - 1) / (p ^ 2))).sum

lemma sigLoN_le_sigmaLe {P : ℕ} (hP : P ≤ 719) :
    (sigLoN P : ℝ) / 10 ^ 9 ≤ sigmaLe P := by
  unfold sigmaLe sigLoN
  rw [sum_oddPrimesLe719 hP]
  have haux : ∀ L : List ℕ, (∀ p ∈ L, 1 ≤ p) →
      (((L.map (fun p => 10 ^ 9 / p ^ 2)).sum : ℕ) : ℝ) / 10 ^ 9 ≤
      (L.map (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2)).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons p tl ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
      refine add_le_add ?_ (ih fun q hq => hL q (List.mem_cons_of_mem p hq))
      have hp : 1 ≤ p := hL p (List.mem_cons_self ..)
      have hdiv : ((10 ^ 9 / p ^ 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 ≤ (10 ^ 9 : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (10 ^ 9) (p ^ 2)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
  refine haux (ps719 P) fun p hp => ?_
  have : p ∈ oddPrimesLe P := by rw [oddPrimesLe_eq_ps719 hP, List.mem_toFinset]; exact hp
  simp only [oddPrimesLe, mem_filter, mem_Icc] at this; omega

lemma sigmaLe_le_sigHiN {P : ℕ} (hP : P ≤ 719) :
    sigmaLe P ≤ (sigHiN P : ℝ) / 10 ^ 9 := by
  unfold sigmaLe sigHiN
  rw [sum_oddPrimesLe719 hP]
  have haux : ∀ L : List ℕ, (∀ p ∈ L, 1 ≤ p) →
      (L.map (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2)).sum ≤
      (((L.map (fun p => (10 ^ 9 + p ^ 2 - 1) / p ^ 2)).sum : ℕ) : ℝ) / 10 ^ 9 := by
    intro L hL
    induction L with
    | nil => simp
    | cons p tl ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
      refine add_le_add ?_ (ih fun q hq => hL q (List.mem_cons_of_mem p hq))
      have hp : 1 ≤ p := hL p (List.mem_cons_self ..)
      have hp2 : 0 < p ^ 2 := by positivity
      have hnat : 10 ^ 9 ≤ ((10 ^ 9 + p ^ 2 - 1) / p ^ 2) * p ^ 2 := by
        have h1 := Nat.div_add_mod (10 ^ 9 + p ^ 2 - 1) (p ^ 2)
        have h2 := Nat.mod_lt (10 ^ 9 + p ^ 2 - 1) hp2
        have h3 : (10 ^ 9 + p ^ 2 - 1) / p ^ 2 * p ^ 2 = p ^ 2 * ((10 ^ 9 + p ^ 2 - 1) / p ^ 2) := mul_comm _ _
        omega
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hr : (10 ^ 9 : ℝ) ≤ (((10 ^ 9 + p ^ 2 - 1) / p ^ 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
        exact_mod_cast hnat
      linarith
  refine haux (ps719 P) fun p hp => ?_
  have : p ∈ oddPrimesLe P := by rw [oddPrimesLe_eq_ps719 hP, List.mem_toFinset]; exact hp
  simp only [oddPrimesLe, mem_filter, mem_Icc] at this; omega

/-- Named certificate for the prime zeta tail `∑_{p > 2} p^{-2} ≤ 0.202247`,
as stated in `lem:e42-margins` (from a sieve up to `2 · 10^5` plus `1 / (3 (2 · 10^5 - 6))`;
exact value `0.20224662...`). -/
def PrimeZeta2Cert : Prop :=
  sigmaGt 2 ≤ (202247 : ℝ) / 10 ^ 6

/-- Pure-`ℕ` exact integer block check (scaled by `10^9`; zero `ℚ` division):
checks `sigLoN P ≤ 202247000`, `2 * sigHiN P + rNum * 10^5 < 10^9`, and
`16 * 2^34 * EN^2 * kb4 < 33 * 12870^2 * lhsN^2`. -/
def checkMarginN (b P sdN rNum : ℕ) : Bool :=
  let sLo := sigLoN P
  let sHi := sigHiN P
  let sgtN := 202247000 - sLo
  let EN := 2 * sgtN + 2 * sdN + 8
  let lhsN := 10 ^ 9 - (2 * sHi + rNum * 10 ^ 5)
  let kb4 := 4 * ((b + 1) / 2) + 1
  decide (sLo ≤ 202247000 ∧ 2 * sHi + rNum * 10 ^ 5 < 10 ^ 9 ∧
    16 * 2 ^ 34 * EN * EN * kb4 < 33 * 12870 ^ 2 * lhsN * lhsN)

/-- Soundness of `checkMarginN`. -/
lemma checkMarginN_sound {a b P ℓ sdN rNum : ℕ}
    (ha60 : 60 ≤ a) (hℓa : a ≤ ℓ) (hℓb : ℓ ≤ b) (hP : P ≤ 719) (hP2 : 2 ≤ P)
    (hZ : PrimeZeta2Cert)
    {Δ : ℕ → ℝ} (hΔ : ∑ p ∈ oddPrimesLe P, Δ p ≤ (sdN : ℝ) / 10 ^ 9)
    (hΔ_nn : 0 ≤ ∑ p ∈ oddPrimesLe P, Δ p)
    (hchk : checkMarginN b P sdN rNum = true) :
    0 < mE42 ℓ P Δ ∧ ((rNum : ℝ) / 10000) ≤ rhoE42 ℓ P Δ := by
  unfold checkMarginN at hchk
  simp only [decide_eq_true_eq] at hchk
  obtain ⟨hsLo_le, hlhs_lt, hineq_nat⟩ := hchk
  set sLo := sigLoN P
  set sHi := sigHiN P
  set sgtN := 202247000 - sLo
  set EN := 2 * sgtN + 2 * sdN + 8
  set lhsN := 10 ^ 9 - (2 * sHi + rNum * 10 ^ 5)
  set kb4 := 4 * ((b + 1) / 2) + 1
  set rR : ℝ := (rNum : ℝ) / 10000
  have hσ_lo : (sLo : ℝ) / 10 ^ 9 ≤ sigmaLe P := sigLoN_le_sigmaLe hP
  have hσ_hi : sigmaLe P ≤ (sHi : ℝ) / 10 ^ 9 := sigmaLe_le_sigHiN hP
  have hsgtN_r : (sgtN : ℝ) = 202247000 - (sLo : ℝ) := by
    dsimp [sgtN]; rw [Nat.cast_sub hsLo_le]; norm_num
  have hσg_le : sigmaGt P ≤ (sgtN : ℝ) / 10 ^ 9 := by
    have h1 := sigmaLe_add_sigmaGt P hP2
    unfold PrimeZeta2Cert at hZ
    rw [hsgtN_r]; linarith
  have hsqrt_le : 8 / Real.sqrt ((2 : ℝ) ^ ℓ) ≤ 8 / (10 : ℝ) ^ 9 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [Real.le_sqrt (by positivity) (by positivity)]
    calc ((10 : ℝ) ^ 9) ^ 2 ≤ (2 : ℝ) ^ 60 := by norm_num
      _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) (by omega)
  set E_real := 2 * sigmaGt P + 2 * ∑ p ∈ oddPrimesLe P, Δ p + 8 / Real.sqrt ((2 : ℝ) ^ ℓ)
  have hE_nn : 0 ≤ E_real := by have := sigmaGt_nonneg P; positivity
  have hE_le : E_real ≤ (EN : ℝ) / 10 ^ 9 := by
    have hEN_r : (EN : ℝ) = 2 * (sgtN : ℝ) + 2 * (sdN : ℝ) + 8 := by dsimp [EN]; push_cast; ring
    dsimp [E_real]; rw [hEN_r]; linarith
  have hlhs_r : (lhsN : ℝ) / 10 ^ 9 ≤ 1 - 2 * sigmaLe P - rR := by
    have hlhs_eq : (lhsN : ℝ) = 10 ^ 9 - (2 * (sHi : ℝ) + (rNum : ℝ) * 10 ^ 5) := by
      have hsub : ((10 ^ 9 - (2 * sHi + rNum * 10 ^ 5) : ℕ) : ℝ) =
          ((10 ^ 9 : ℕ) : ℝ) - ((2 * sHi + rNum * 10 ^ 5 : ℕ) : ℝ) :=
        Nat.cast_sub (le_of_lt hlhs_lt)
      change ((10 ^ 9 - (2 * sHi + rNum * 10 ^ 5) : ℕ) : ℝ) = _
      rw [hsub]; push_cast; ring
    rw [hlhs_eq]; dsimp [rR]; linarith
  have hlhs_pos : (0 : ℝ) < (lhsN : ℝ) / 10 ^ 9 := by
    have : 0 < lhsN := by omega
    positivity
  have hineq_r : (16 : ℝ) * 2 ^ 34 * (EN : ℝ) ^ 2 * (kb4 : ℝ) <
      33 * 12870 ^ 2 * (lhsN : ℝ) ^ 2 := by
    have h1 : ((16 * 2 ^ 34 * EN * EN * kb4 : ℕ) : ℝ) < ((33 * 12870 ^ 2 * lhsN * lhsN : ℕ) : ℝ) := by
      exact_mod_cast hineq_nat
    push_cast at h1; linarith
  have hFc_eq : ((FcQ : ℚ) : ℝ) = 33 * 12870 ^ 2 / (2 : ℝ) ^ 34 := by
    unfold FcQ; push_cast; ring
  have hkb_eq : ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) = (kb4 : ℝ) / 4 := by
    dsimp [kb4]; push_cast; ring
  have hsq_r : (8 * ((EN : ℝ) / 10 ^ 9)) ^ 2 * ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) <
      ((lhsN : ℝ) / 10 ^ 9) ^ 2 * ((FcQ : ℚ) : ℝ) := by
    rw [hFc_eq, hkb_eq]
    have hmul : (8 * ((EN : ℝ) / 10 ^ 9)) ^ 2 * ((kb4 : ℝ) / 4) * ((10 : ℝ) ^ 18 * 2 ^ 34) =
        16 * 2 ^ 34 * (EN : ℝ) ^ 2 * (kb4 : ℝ) := by ring
    have hmul2 : ((lhsN : ℝ) / 10 ^ 9) ^ 2 * (33 * 12870 ^ 2 / (2 : ℝ) ^ 34) * ((10 : ℝ) ^ 18 * 2 ^ 34) =
        33 * 12870 ^ 2 * (lhsN : ℝ) ^ 2 := by ring
    have hpos : (0 : ℝ) < (10 : ℝ) ^ 18 * 2 ^ 34 := by positivity
    exact lt_of_mul_lt_mul_right (by rw [hmul, hmul2]; exact hineq_r) (le_of_lt hpos)
  have hγ_b : ((FcQ : ℚ) : ℝ) ≤ ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) * gammaE b ^ 2 :=
    D2Margins.gamma_sq_lower b (by omega)
  have hγ_mono : gammaE b ≤ gammaE ℓ := gammaE_antitone_local hℓb
  have hγ_b_nn : 0 ≤ gammaE b := D2Margins.gammaE_nonneg b
  have hγ_ℓ_pos : 0 < gammaE ℓ := lt_of_lt_of_le (by positivity) (gammaE_ge_local (by omega))
  have hkb_pos : (0 : ℝ) < (((b + 1) / 2 : ℕ) : ℝ) + 1 / 4 := by positivity
  have hprod : (8 * E_real) ^ 2 < (1 - 2 * sigmaLe P - rR) ^ 2 * gammaE ℓ ^ 2 := by
    have h1 : (8 * E_real) ^ 2 * ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) ≤
        (8 * ((EN : ℝ) / 10 ^ 9)) ^ 2 * ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) := by
      have hsqE : (8 * E_real) ^ 2 ≤ (8 * ((EN : ℝ) / 10 ^ 9)) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hsqE (le_of_lt hkb_pos)
    have h2 : ((lhsN : ℝ) / 10 ^ 9) ^ 2 * ((FcQ : ℚ) : ℝ) ≤
        (1 - 2 * sigmaLe P - rR) ^ 2 * ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) * gammaE ℓ ^ 2 := by
      have hγsq : gammaE b ^ 2 ≤ gammaE ℓ ^ 2 := by nlinarith
      have hFc_le : ((FcQ : ℚ) : ℝ) ≤ ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) * gammaE ℓ ^ 2 :=
        le_trans hγ_b (mul_le_mul_of_nonneg_left hγsq (le_of_lt hkb_pos))
      have hlsq : ((lhsN : ℝ) / 10 ^ 9) ^ 2 ≤ (1 - 2 * sigmaLe P - rR) ^ 2 := by nlinarith
      have hFc_nn : (0 : ℝ) ≤ ((FcQ : ℚ) : ℝ) := by rw [hFc_eq]; positivity
      calc ((lhsN : ℝ) / 10 ^ 9) ^ 2 * ((FcQ : ℚ) : ℝ)
          ≤ (1 - 2 * sigmaLe P - rR) ^ 2 * ((FcQ : ℚ) : ℝ) :=
            mul_le_mul_of_nonneg_right hlsq hFc_nn
        _ ≤ (1 - 2 * sigmaLe P - rR) ^ 2 * (((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) * gammaE ℓ ^ 2) :=
            mul_le_mul_of_nonneg_left hFc_le (sq_nonneg _)
        _ = (1 - 2 * sigmaLe P - rR) ^ 2 * ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) * gammaE ℓ ^ 2 := by ring
    have hlt_all : (8 * E_real) ^ 2 * ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) <
        ((1 - 2 * sigmaLe P - rR) ^ 2 * gammaE ℓ ^ 2) * ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) := by
      have hcomm : (1 - 2 * sigmaLe P - rR) ^ 2 * ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) * gammaE ℓ ^ 2 =
          ((1 - 2 * sigmaLe P - rR) ^ 2 * gammaE ℓ ^ 2) * ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) := by ring
      linarith
    exact lt_of_mul_lt_mul_right hlt_all (le_of_lt hkb_pos)
  have hlin : 8 * E_real < (1 - 2 * sigmaLe P - rR) * gammaE ℓ := by
    have h1 : (8 * E_real) ^ 2 < ((1 - 2 * sigmaLe P - rR) * gammaE ℓ) ^ 2 := by
      rw [mul_pow (1 - 2 * sigmaLe P - rR)]; exact hprod
    have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
    rw [Real.sqrt_sq (by positivity),
        Real.sqrt_sq (mul_nonneg (by linarith) (le_of_lt hγ_ℓ_pos))] at h2
    exact h2
  have hm_eq : 8 * mE42 ℓ P Δ = (1 - 2 * sigmaLe P) * gammaE ℓ - 8 * E_real := by
    unfold mE42; dsimp [E_real]; ring
  have hrho_gt : rR < rhoE42 ℓ P Δ := by
    unfold rhoE42
    rw [lt_div_iff₀ hγ_ℓ_pos, hm_eq]
    linarith
  refine ⟨?_, le_of_lt hrho_gt⟩
  have hm_pos : 0 < rhoE42 ℓ P Δ := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ rR) hrho_gt
  unfold rhoE42 at hm_pos
  have := (lt_div_iff₀ hγ_ℓ_pos).mp hm_pos
  linarith

/-! ### 5a. Intermediate range `1500 ≤ ℓ ≤ 8999`: zero scan hypotheses, pure `DeltaQ_le_pow` + `decide` -/

/-- Outward-rounded fixed-point `10^9` upper bound on `V_12^k = (7981 / 10000)^k`. -/
def v12PowUp : ℕ → ℕ
  | 0 => 10 ^ 9
  | k + 1 => (v12PowUp k * 7981 + 9999) / 10000

lemma V12_pow_le_v12PowUp (k : ℕ) :
    VwReal 12 ^ k ≤ (v12PowUp k : ℝ) / 10 ^ 9 := by
  induction k with
  | zero => simp [v12PowUp]; norm_num
  | succ k ih =>
    have h12 : VwReal 12 = 7981 / 10000 := by unfold VwReal VwQ; norm_num
    rw [pow_succ]
    have h1 : VwReal 12 ^ k * VwReal 12 ≤ ((v12PowUp k : ℝ) / 10 ^ 9) * (7981 / 10000) := by
      calc VwReal 12 ^ k * VwReal 12
          ≤ ((v12PowUp k : ℝ) / 10 ^ 9) * VwReal 12 :=
            mul_le_mul_of_nonneg_right ih (VwReal_nonneg (by simp))
        _ = ((v12PowUp k : ℝ) / 10 ^ 9) * (7981 / 10000) := by rw [h12]
    refine le_trans h1 ?_
    have hnat : v12PowUp k * 7981 ≤ 10000 * ((v12PowUp k * 7981 + 9999) / 10000) := by omega
    have hr : (v12PowUp k : ℝ) * 7981 ≤ 10000 * (((v12PowUp k * 7981 + 9999) / 10000 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    dsimp [v12PowUp]
    rw [show ((v12PowUp k : ℝ) / 10 ^ 9) * (7981 / 10000) =
        ((v12PowUp k : ℝ) * 7981) / (10000 * 10 ^ 9) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

def orbitSumN (a P : ℕ) : ℕ :=
  ((ps719 P).map (fun p => v12PowUp (min (a / (Nat.clog 2 (p ^ 2) + 11)) 60))).sum

lemma sum_DeltaQ_le_orbitSumN {a ℓ P : ℕ} (hℓa : a ≤ ℓ) (hP : P ≤ 719) :
    ∑ p ∈ oddPrimesLe P, DeltaQ (p ^ 2) ℓ VwReal ≤ (orbitSumN a P : ℝ) / 10 ^ 9 := by
  rw [sum_oddPrimesLe719 hP]
  unfold orbitSumN
  have hmem : ∀ p ∈ ps719 P, p ∈ oddPrimesLe P := by
    intro p hp; rw [oddPrimesLe_eq_ps719 hP, List.mem_toFinset]; exact hp
  have haux : ∀ L : List ℕ, (∀ p ∈ L, p ∈ oddPrimesLe P) →
      (L.map (fun p => DeltaQ (p ^ 2) ℓ VwReal)).sum ≤
      ((L.map (fun p => v12PowUp (min (a / (Nat.clog 2 (p ^ 2) + 11)) 60))).sum : ℝ) / 10 ^ 9 := by
    intro L hL
    induction L with
    | nil => simp
    | cons p tl ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
      refine add_le_add ?_ (ih fun q hq => hL q (List.mem_cons_of_mem p hq))
      have hp := hL p (List.mem_cons_self ..)
      simp only [oddPrimesLe, mem_filter, mem_Icc] at hp
      have hp3 : 3 ≤ p := hp.1.1
      have hp_odd : Odd p := hp.2.odd_of_ne_two (by omega)
      have hq3 : 3 ≤ p ^ 2 := by nlinarith
      have hqodd : Odd (p ^ 2) := hp_odd.pow
      have hw12 : (12 : ℕ) ∈ ({4, 6, 8, 10, 12} : Finset ℕ) := by simp
      have hle1 : DeltaQ (p ^ 2) ℓ VwReal ≤ VwReal 12 ^ (ℓ / (Nat.clog 2 (p ^ 2) + 11)) :=
        DeltaQ_le_pow hq3 hqodd hw12
      have hdiv : min (a / (Nat.clog 2 (p ^ 2) + 11)) 60 ≤ ℓ / (Nat.clog 2 (p ^ 2) + 11) :=
        le_trans (min_le_left _ _) (Nat.div_le_div_right hℓa)
      have hle2 := pow_le_pow_of_le_one (VwReal_nonneg hw12) (VwReal_le_one hw12) hdiv
      exact le_trans hle1 (le_trans hle2 (V12_pow_le_v12PowUp _))
  exact haux (ps719 P) hmem

def midBlocks : List (ℕ × ℕ × ℕ) :=
  [(1500, 1576, 359), (1577, 1814, 439), (1815, 2088, 719), (2089, 4095, 719)]

set_option maxRecDepth 20000 in
theorem midBlocks_ok :
    midBlocks.all (fun blk => checkMarginN blk.2.1 blk.2.2 (orbitSumN blk.1 blk.2.2) 906) = true := by
  decide

/-- **Intermediate range of `lem:e42-margins` (`1500 ≤ ℓ ≤ 8999`), kernel-checked by `decide`
from `PrimeZeta2Cert` alone (zero scan hypotheses).** -/
theorem lem_e42_margins_mid (hZ : PrimeZeta2Cert) {ℓ : ℕ} (h1 : 1500 ≤ ℓ) (h2 : ℓ ≤ 4095) :
    ∃ P, 3 ≤ P ∧ 0 < mE42 ℓ P (fun p => DeltaQ (p ^ 2) ℓ VwReal) ∧
      (906 : ℝ) / 10000 ≤ rhoE42 ℓ P (fun p => DeltaQ (p ^ 2) ℓ VwReal) := by
  have hall := List.all_eq_true.mp midBlocks_ok
  have hstep : ∀ a b P : ℕ, (a, b, P) ∈ midBlocks → a ≤ ℓ → ℓ ≤ b → 60 ≤ a → 3 ≤ P → P ≤ 719 →
      ∃ P', 3 ≤ P' ∧ 0 < mE42 ℓ P' (fun p => DeltaQ (p ^ 2) ℓ VwReal) ∧
        (906 : ℝ) / 10000 ≤ rhoE42 ℓ P' (fun p => DeltaQ (p ^ 2) ℓ VwReal) := by
    intro a b P hmem ha hb ha60 hP3 hP719
    refine ⟨P, hP3, ?_⟩
    have hchk := hall (a, b, P) hmem
    have hres := checkMarginN_sound ha60 ha hb hP719 (by omega) hZ
      (sum_DeltaQ_le_orbitSumN ha hP719) (Finset.sum_nonneg fun p _ => DeltaQ_nonneg _ _) hchk
    simpa using hres
  by_cases c1 : ℓ ≤ 1576
  · exact hstep 1500 1576 359 (by simp [midBlocks]) h1 c1 (by norm_num) (by norm_num) (by norm_num)
  · by_cases c2 : ℓ ≤ 1814
    · exact hstep 1577 1814 439 (by simp [midBlocks]) (by omega) c2 (by norm_num) (by norm_num) (by norm_num)
    · by_cases c3 : ℓ ≤ 2088
      · exact hstep 1815 2088 719 (by simp [midBlocks]) (by omega) c3 (by norm_num) (by norm_num) (by norm_num)
      · exact hstep 2089 4095 719 (by simp [midBlocks]) (by omega) h2 (by norm_num) (by norm_num) (by norm_num)

/-- **`lem:e42-margins` for ALL `ℓ ≥ 1500` (zero scan hypotheses; uses only `PrimeZeta2Cert`
for `1500 ≤ ℓ ≤ 8999` and is completely unconditional for `ℓ ≥ 9000`).** -/
theorem lem_e42_margins_ge1500 (hZ : PrimeZeta2Cert) {ℓ : ℕ} (hℓ : 1500 ≤ ℓ) :
    ∃ P, 3 ≤ P ∧ 0 < mE42 ℓ P (fun p => DeltaQ (p ^ 2) ℓ VwReal) ∧
      (906 : ℝ) / 10000 ≤ rhoE42 ℓ P (fun p => DeltaQ (p ^ 2) ℓ VwReal) := by
  by_cases h : ℓ ≤ 4095
  · exact lem_e42_margins_mid hZ hℓ h
  · exact ⟨ℓ, by omega, lem_e42_margins_tail (by omega)⟩

/-! ### 5b. Scan range `685 ≤ ℓ ≤ 1499`: exact `ℚ` checker from the 15-checkpoint orbit scan -/

/-- The 15 blocks `(a, b, P, S_num, r_num)` covering `685 ≤ ℓ ≤ 1499`, where `S_num / 10^9`
is an upper bound on `∑_{3 ≤ p ≤ P} Δ_{p^2}(a)` (using `w = 12` exact integer scan)
and `r_num / 10000` is the target lower bound on `ρ` (`0` for `685..702`, `906` for `703..1499`). -/
def scanBlocks : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(685, 689, 307, 645600, 0),
   (690, 694, 317, 621800, 0),
   (695, 699, 331, 581800, 0),
   (700, 702, 347, 549800, 0),
   (703, 709, 353, 538400, 906),
   (710, 719, 373, 499700, 906),
   (720, 739, 373, 421900, 906),
   (740, 769, 373, 301300, 906),
   (770, 809, 373, 181500, 906),
   (810, 859, 373, 92700, 906),
   (860, 919, 373, 40000, 906),
   (920, 999, 373, 14600, 906),
   (1000, 1099, 373, 3900, 906),
   (1100, 1249, 373, 800, 906),
   (1250, 1499, 373, 200, 906)]

/-- Named hypothesis quoting the exact integer-arithmetic orbit scan `∑_{3 ≤ p ≤ P} Δ_{p^2}(a)`
at the 15 checkpoints `a ∈ [685, 1250]` of `lem:e42-margins` (`w = 12`, `V_12 = 0.7981`). -/
def ScanSumCert : Prop :=
  ∀ blk ∈ scanBlocks,
    ∑ p ∈ oddPrimesLe blk.2.2.1, DeltaQ (p ^ 2) blk.1 VwReal ≤
      (blk.2.2.2.1 : ℝ) / 10 ^ 9

set_option maxRecDepth 20000 in
theorem scanBlocks_ok :
    scanBlocks.all (fun blk => checkMarginN blk.2.1 blk.2.2.1 blk.2.2.2.1 blk.2.2.2.2) = true := by
  decide

/-- **Full corrected `lem:e42-margins` over its ENTIRE range (`ℓ ≥ 685` for `m > 0`,
`ℓ ≥ 703` for `ρ ≥ 0.0906`).** -/
theorem lem_e42_margins (hZ : PrimeZeta2Cert) (hScan : ScanSumCert) :
    (∀ ℓ : ℕ, 685 ≤ ℓ → ∃ P, 3 ≤ P ∧ 0 < mE42 ℓ P (fun p => DeltaQ (p ^ 2) ℓ VwReal)) ∧
    (∀ ℓ : ℕ, 703 ≤ ℓ → ∃ P, 3 ≤ P ∧ (906 : ℝ) / 10000 ≤ rhoE42 ℓ P (fun p => DeltaQ (p ^ 2) ℓ VwReal)) := by
  have hall := List.all_eq_true.mp scanBlocks_ok
  have hcover : ∀ ℓ, 685 ≤ ℓ → ℓ ≤ 1499 →
      ∃ blk ∈ scanBlocks, blk.1 ≤ ℓ ∧ ℓ ≤ blk.2.1 ∧ 60 ≤ blk.1 ∧ 3 ≤ blk.2.2.1 ∧ blk.2.2.1 ≤ 719 ∧
        (703 ≤ ℓ → blk.2.2.2.2 = 906) := by
    intro ℓ h1 h2
    by_cases c1 : ℓ ≤ 689
    · exact ⟨(685, 689, 307, 645600, 0), by simp [scanBlocks], h1, c1, by norm_num, by norm_num, by norm_num, by omega⟩
    · by_cases c2 : ℓ ≤ 694
      · exact ⟨(690, 694, 317, 621800, 0), by simp [scanBlocks], by omega, c2, by norm_num, by norm_num, by norm_num, by omega⟩
      · by_cases c3 : ℓ ≤ 699
        · exact ⟨(695, 699, 331, 581800, 0), by simp [scanBlocks], by omega, c3, by norm_num, by norm_num, by norm_num, by omega⟩
        · by_cases c4 : ℓ ≤ 702
          · exact ⟨(700, 702, 347, 549800, 0), by simp [scanBlocks], by omega, c4, by norm_num, by norm_num, by norm_num, by omega⟩
          · by_cases c5 : ℓ ≤ 709
            · exact ⟨(703, 709, 353, 538400, 906), by simp [scanBlocks], by omega, c5, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
            · by_cases c6 : ℓ ≤ 719
              · exact ⟨(710, 719, 373, 499700, 906), by simp [scanBlocks], by omega, c6, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
              · by_cases c7 : ℓ ≤ 739
                · exact ⟨(720, 739, 373, 421900, 906), by simp [scanBlocks], by omega, c7, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
                · by_cases c8 : ℓ ≤ 769
                  · exact ⟨(740, 769, 373, 301300, 906), by simp [scanBlocks], by omega, c8, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
                  · by_cases c9 : ℓ ≤ 809
                    · exact ⟨(770, 809, 373, 181500, 906), by simp [scanBlocks], by omega, c9, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
                    · by_cases c10 : ℓ ≤ 859
                      · exact ⟨(810, 859, 373, 92700, 906), by simp [scanBlocks], by omega, c10, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
                      · by_cases c11 : ℓ ≤ 919
                        · exact ⟨(860, 919, 373, 40000, 906), by simp [scanBlocks], by omega, c11, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
                        · by_cases c12 : ℓ ≤ 999
                          · exact ⟨(920, 999, 373, 14600, 906), by simp [scanBlocks], by omega, c12, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
                          · by_cases c13 : ℓ ≤ 1099
                            · exact ⟨(1000, 1099, 373, 3900, 906), by simp [scanBlocks], by omega, c13, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
                            · by_cases c14 : ℓ ≤ 1249
                              · exact ⟨(1100, 1249, 373, 800, 906), by simp [scanBlocks], by omega, c14, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
                              · exact ⟨(1250, 1499, 373, 200, 906), by simp [scanBlocks], by omega, h2, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
  constructor
  · intro ℓ hℓ
    by_cases h1500 : 1500 ≤ ℓ
    · obtain ⟨P, hP, hm, _⟩ := lem_e42_margins_ge1500 hZ h1500
      exact ⟨P, hP, hm⟩
    · obtain ⟨blk, hmem, ha, hb, ha60, hP3, hP719, _⟩ := hcover ℓ hℓ (by omega)
      refine ⟨blk.2.2.1, hP3, ?_⟩
      have hΔ_le : ∑ p ∈ oddPrimesLe blk.2.2.1, DeltaQ (p ^ 2) ℓ VwReal ≤
          (blk.2.2.2.1 : ℝ) / 10 ^ 9 :=
        le_trans (Finset.sum_le_sum fun p _ => DeltaQ_antitone ha) (hScan blk hmem)
      have hchk := hall blk hmem
      exact (checkMarginN_sound ha60 ha hb hP719 (by omega) hZ
        hΔ_le (Finset.sum_nonneg fun p _ => DeltaQ_nonneg _ _) hchk).1
  · intro ℓ hℓ
    by_cases h1500 : 1500 ≤ ℓ
    · obtain ⟨P, hP, _, hrho⟩ := lem_e42_margins_ge1500 hZ h1500
      exact ⟨P, hP, hrho⟩
    · obtain ⟨blk, hmem, ha, hb, ha60, hP3, hP719, hr906⟩ := hcover ℓ (by omega) (by omega)
      refine ⟨blk.2.2.1, hP3, ?_⟩
      have hΔ_le : ∑ p ∈ oddPrimesLe blk.2.2.1, DeltaQ (p ^ 2) ℓ VwReal ≤
          (blk.2.2.2.1 : ℝ) / 10 ^ 9 :=
        le_trans (Finset.sum_le_sum fun p _ => DeltaQ_antitone ha) (hScan blk hmem)
      have hchk := hall blk hmem
      have hres := checkMarginN_sound ha60 ha hb hP719 (by omega) hZ
        hΔ_le (Finset.sum_nonneg fun p _ => DeltaQ_nonneg _ _) hchk
      have hr := hr906 hℓ
      rw [hr] at hres
      simpa using hres.2

/-! ## 6. `thm:e42-threshold` (a), (b) shape bounds & constant, and `lem:e46-margins` hand-off -/

/-- Shape-level conclusion of `thm:e42-threshold` (a): any active shape with `ℓ = M.size ≥ 685`
contains at least one squarefree pair, given `OrbitA` for `p ≤ P`. -/
theorem thm_e42_threshold_shape_a (hZ : PrimeZeta2Cert) (hScan : ScanSumCert)
    {ρ₁ ρ₂ e M : ℕ} {d : ℤ} (hr₁ : ShapeRho e ρ₁) (hr₂ : ShapeRho e ρ₂)
    (hd : -1 ≤ d ∧ d ≤ 1) (hM : 1 ≤ M) (hN : 0 < Nd d M) (hℓ : 685 ≤ M.size)
    (hOrb : ∀ p, p.Prime → 3 ≤ p → OrbitA (p ^ 2) M.size VwReal) :
    0 < sqfCount ρ₁ ρ₂ e d M := by
  obtain ⟨P, _, hm⟩ := (lem_e42_margins hZ hScan).1 M.size hℓ
  have hsh := (lem_e42_shape hr₁ hr₂ hd hM hN P (fun p => DeltaQ (p ^ 2) M.size VwReal)
    (fun p hp => by
      simp only [oddPrimesLe, mem_filter, mem_Icc] at hp
      exact classAdmissible_DeltaQ (by omega) VwReal (hOrb p hp.2 hp.1.1))).1
  have hpos : (0 : ℝ) < (2 : ℝ) ^ M.size * mE42 M.size P (fun p => DeltaQ (p ^ 2) M.size VwReal) :=
    mul_pos (by positivity) hm
  have hreal : (0 : ℝ) < (sqfCount ρ₁ ρ₂ e d M : ℝ) := lt_of_lt_of_le hpos hsh
  exact_mod_cast hreal

/-- Shape-level conclusion of `thm:e42-threshold` (b): any active shape with `ℓ = M.size ≥ 703`
has at least `2^ℓ (γ(ℓ)/8) · 0.0906` squarefree pairs, and if `M = 2^k - 1`, at least
twice that (for the `n = 4^j` case in `thm:e42-threshold` (b)). -/
theorem thm_e42_threshold_shape_b (hZ : PrimeZeta2Cert) (hScan : ScanSumCert)
    {ρ₁ ρ₂ e M : ℕ} {d : ℤ} (hr₁ : ShapeRho e ρ₁) (hr₂ : ShapeRho e ρ₂)
    (hd : -1 ≤ d ∧ d ≤ 1) (hM : 1 ≤ M) (hN : 0 < Nd d M) (hℓ : 703 ≤ M.size)
    (hOrb : ∀ p, p.Prime → 3 ≤ p → OrbitA (p ^ 2) M.size VwReal) :
    (2 : ℝ) ^ M.size * (gammaE M.size / 8) * ((906 : ℝ) / 10000) ≤ sqfCount ρ₁ ρ₂ e d M ∧
    (IsMersenne M →
      2 * ((2 : ℝ) ^ M.size * (gammaE M.size / 8) * ((906 : ℝ) / 10000)) ≤ sqfCount ρ₁ ρ₂ e d M) := by
  obtain ⟨P, hP3, hrho⟩ := (lem_e42_margins hZ hScan).2 M.size hℓ
  have hsh := lem_e42_shape hr₁ hr₂ hd hM hN P (fun p => DeltaQ (p ^ 2) M.size VwReal)
    (fun p hp => by
      simp only [oddPrimesLe, mem_filter, mem_Icc] at hp
      exact classAdmissible_DeltaQ (by omega) VwReal (hOrb p hp.2 hp.1.1))
  have hγ_pos : 0 < gammaE M.size := lt_of_lt_of_le (by positivity) (gammaE_ge_local (by omega))
  have hm_ge : (gammaE M.size / 8) * ((906 : ℝ) / 10000) ≤
      mE42 M.size P (fun p => DeltaQ (p ^ 2) M.size VwReal) := by
    unfold rhoE42 at hrho
    have := (le_div_iff₀ hγ_pos).mp hrho
    linarith
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hm_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ M.size)
    exact le_trans (by linarith) hsh.1
  · intro hMers
    have hσ : sigmaLe P ≤ 20294 / 10 ^ 5 := by
      have h1 := sigmaLe_add_sigmaGt P (by omega)
      have h2 := sigmaGt_nonneg P
      have h3 := sigma_two_le_coarse
      linarith
    have hboost : 2 * ((gammaE M.size / 8) * ((906 : ℝ) / 10000)) ≤
        mE42 M.size P (fun p => DeltaQ (p ^ 2) M.size VwReal) +
          7 / 8 * gammaE M.size * (1 - 2 * sigmaLe P) := by
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left hboost (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ M.size)
    exact le_trans (by linarith) (le_trans h1 (hsh.2 hMers))

/-- Numerical constant step at the end of `thm:e42-threshold` (b):
`0.0906 * (n - 1) / (16 √2 √L) ≥ n / (250 √L)` for all `n ≥ 1007` and `L ≥ 1`. -/
theorem thm_e42_threshold_const {n L : ℕ} (hn : 1007 ≤ n) (hL : 1 ≤ L) :
    (n : ℝ) / (250 * Real.sqrt (L : ℝ)) ≤
      ((906 : ℝ) / 10000) * ((n : ℝ) - 1) / (16 * Real.sqrt 2 * Real.sqrt (L : ℝ)) := by
  have hsqrtL : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt2 : Real.sqrt 2 ≤ 1414214 / 1000000 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hnr : (1007 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (n : ℝ) * (16 * Real.sqrt 2) ≤ (906 / 10000) * ((n : ℝ) - 1) * 250 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hsqrtL)
  have hL : (n : ℝ) * (16 * Real.sqrt 2 * Real.sqrt (L : ℝ)) =
      (n : ℝ) * (16 * Real.sqrt 2) * Real.sqrt (L : ℝ) := by ring
  have hR : 906 / 10000 * ((n : ℝ) - 1) * (250 * Real.sqrt (L : ℝ)) =
      906 / 10000 * ((n : ℝ) - 1) * 250 * Real.sqrt (L : ℝ) := by ring
  linarith

/-- **Named hypothesis quoting the certified output of `lem:e46-margins` for `48 ≤ ℓ ≤ 1500`:**
integer ball arithmetic at scale `2^{-44}` with outward rounding (`b = 8`, `1024` cells for `p ≤ 79`,
`256` cells for `83 ≤ p ≤ 157`) produces admissible one-class bounds `e_p(ℓ)` (twice the one-class
bound) for every odd prime `p ≤ 157` such that for every `48 ≤ ℓ ≤ 1500` some prime `P ≤ 157`
satisfies `m'(ℓ, P) > 0` (least relative margin `2.5%` at `ℓ = 48, P = 67`). -/
def CertifiedE46Margins (ep : ℕ → ℕ → ℝ) : Prop :=
  (∀ ℓ, 48 ≤ ℓ → ℓ ≤ 1500 → ∀ p ∈ oddPrimesLe 157, PairAdmissible p ℓ (ep ℓ p)) ∧
  (∀ ℓ, 48 ≤ ℓ → ℓ ≤ 1500 → ∃ P ≤ 157, 3 ≤ P ∧ 0 < mPrime ℓ P (ep ℓ))

/-- **Hand-off from `lem:e46-margins` (`48 ≤ ℓ ≤ 1500`) to `lem:e42-margins` (`ℓ ≥ 1500`):**
combining `CertifiedE46Margins` on `48 ≤ ℓ ≤ 1500` with `lem_e42_margins_ge1500` on `ℓ ≥ 1500`
(which uses ZERO orbit-scan hypotheses, only `PrimeZeta2Cert` on `[1500, 8999]` and is
unconditional on `ℓ ≥ 9000`) proves `sqfCount > 0` for every active shape with `ℓ = M.size ≥ 48`. -/
theorem e46_handoff (hZ : PrimeZeta2Cert) {ep : ℕ → ℕ → ℝ} (hCert : CertifiedE46Margins ep)
    {ρ₁ ρ₂ e M : ℕ} {d : ℤ} (hr₁ : ShapeRho e ρ₁) (hr₂ : ShapeRho e ρ₂)
    (hd : -1 ≤ d ∧ d ≤ 1) (hM : 1 ≤ M) (hN : 0 < Nd d M) (hℓ : 48 ≤ M.size)
    (hOrb : 1500 ≤ M.size → ∀ p, p.Prime → 3 ≤ p → OrbitA (p ^ 2) M.size VwReal) :
    0 < sqfCount ρ₁ ρ₂ e d M := by
  by_cases h1500 : M.size ≤ 1500
  · obtain ⟨P, hP157, _, hm'⟩ := hCert.2 M.size hℓ h1500
    have hadm : ∀ p ∈ oddPrimesLe P, PairAdmissible p M.size (ep M.size p) := by
      intro p hp
      apply hCert.1 M.size hℓ h1500 p
      simp only [oddPrimesLe, mem_filter, mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, le_trans hp.1.2 hP157⟩, hp.2⟩
    have hsh := prop_e46_condition hr₁ hr₂ hd hM hN P (ep M.size) hadm
    have hpos : (0 : ℝ) < (2 : ℝ) ^ M.size * mPrime M.size P (ep M.size) :=
      mul_pos (by positivity) hm'
    have hreal : (0 : ℝ) < (sqfCount ρ₁ ρ₂ e d M : ℝ) := lt_of_lt_of_le hpos hsh
    exact_mod_cast hreal
  · have hge : 1500 ≤ M.size := by omega
    obtain ⟨P, _, hm, _⟩ := lem_e42_margins_ge1500 hZ hge
    have hsh := (lem_e42_shape hr₁ hr₂ hd hM hN P (fun p => DeltaQ (p ^ 2) M.size VwReal)
      (fun p hp => by
        simp only [oddPrimesLe, mem_filter, mem_Icc] at hp
        exact classAdmissible_DeltaQ (by omega) VwReal (hOrb hge p hp.2 hp.1.1))).1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ M.size * mE42 M.size P (fun p => DeltaQ (p ^ 2) M.size VwReal) :=
      mul_pos (by positivity) hm
    have hreal : (0 : ℝ) < (sqfCount ρ₁ ρ₂ e d M : ℝ) := lt_of_lt_of_le hpos hsh
    exact_mod_cast hreal

#print axioms orbit_lands
#print axioms Kw_ge_div
#print axioms DeltaQ_le_pow
#print axioms lem_e42_margins_tail
#print axioms lem_e42_margins_ge1500
#print axioms lem_e42_margins
#print axioms thm_e42_threshold_shape_a
#print axioms thm_e42_threshold_shape_b
#print axioms thm_e42_threshold_const
#print axioms e46_handoff

end DigitSums.D2E42Margins
