import Mathlib
import DigitSums.D2Gem3aCore
import DigitSums.D2Gem3aPairing

/-!
# Paper D2, Section `sec:gem3a-level` — Core Tools for `prop:gem3a2-large` (L014 Follow-Up)

Provides the five self-contained building blocks used in the proof of **Proposition `prop:gem3a2-large`**:
1. `trunc_diff_inf` & `trunc_diff_fin`: Truncation Lemma `(T)` for binary digit-sum differences.
2. `periodic_ap_sum_le`: Bounding `‖∑_{m < M_d} F(m d + a)‖` for odd `d` and `2^lam`-periodic `F`.
3. `single_odd_layer_count`: Exact layer count for a single odd `d` (used in Case 1).
4. `avg_pow_pairingK`: Exact expectation of `(1 - α)^{K(h)}` over uniform `r ∈ [0, 2^ρ)^{m₀}` with odd multipliers.
5. `iter_T_bound_four`: Unrolling `T_{j-1}² ≤ 4 T_j + E_j` into `T_{-1} ≤ 4 T_k^{2^{-k-1}} + 4 ∑_{j ≤ k} E_j^{2^{-j-1}}`.

All theorems are proved unconditionally with standard Mathlib axioms only.
-/

namespace DigitSums.D2Gem3aLargeTools

open scoped BigOperators
open Complex Real Finset DigitSums.D2Gem3aCore DigitSums.D2Gem3aPairing

/-! ## Section 1: Binary digit-sum splitting and Truncation Lemma `(T)` -/

/-- Binary digit sum splits across `2^lam`: `s(Y₁ * 2^lam + Y₀) = s(Y₁) + s(Y₀)` for `Y₀ < 2^lam`. -/
lemma s_add_mul_two_pow {lam Y₁ Y₀ : ℕ} (hY₀ : Y₀ < 2 ^ lam) :
    s (Y₁ * 2 ^ lam + Y₀) = s Y₁ + s Y₀ := by
  induction lam generalizing Y₀ with
  | zero =>
    have h0 : Y₀ = 0 := by omega
    subst h0; simp [s, Nat.digits]
  | succ k ih =>
    have hdiv : (Y₁ * 2 ^ (k + 1) + Y₀) / 2 = Y₁ * 2 ^ k + Y₀ / 2 := by
      have hpow : Y₁ * 2 ^ (k + 1) = 2 * (Y₁ * 2 ^ k) := by rw [pow_succ]; ring
      have hY0 : 2 * (Y₀ / 2) + Y₀ % 2 = Y₀ := Nat.div_add_mod Y₀ 2
      have h1 : Y₁ * 2 ^ (k + 1) + Y₀ = 2 * (Y₁ * 2 ^ k + Y₀ / 2) + Y₀ % 2 := by omega
      rw [h1, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt (Nat.mod_lt Y₀ (by norm_num)), add_zero]
    have hmod : (Y₁ * 2 ^ (k + 1) + Y₀) % 2 = Y₀ % 2 := by
      rw [pow_succ, show Y₁ * (2 ^ k * 2) + Y₀ = Y₀ + 2 * (Y₁ * 2 ^ k) by ring,
        Nat.add_mul_mod_self_left]
    have hY₀_div : Y₀ / 2 < 2 ^ k := by rw [pow_succ] at hY₀; omega
    have hs_rec : ∀ n : ℕ, s n = n % 2 + s (n / 2) := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [s]
      · unfold s; rw [Nat.digits_def' (by norm_num) (by omega), List.sum_cons]
    rw [hs_rec (Y₁ * 2 ^ (k + 1) + Y₀), hmod, hdiv, ih hY₀_div, hs_rec Y₀]
    ring

/-- Distance-to-integer lower bound implies `2^(lam - τ) < X % 2^lam < 2^lam - 2^(lam - τ)`. -/
lemma mod_bounds_of_distInt_gt {X lam τ : ℕ} (hτ : 1 ≤ τ) (hτlam : τ < lam)
    (hdist : (2 : ℝ) ^ (-(τ : ℤ)) < distInt ((X : ℝ) / (2 : ℝ) ^ lam)) :
    2 ^ (lam - τ) < X % 2 ^ lam ∧ X % 2 ^ lam < 2 ^ lam - 2 ^ (lam - τ) := by
  set M : ℕ := 2 ^ lam
  set q : ℕ := X / M
  set r : ℕ := X % M
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hXnat : X = q * M + r := by
    have h := Nat.div_add_mod X M
    rw [mul_comm] at h; exact h.symm
  have hX : (X : ℝ) = (q : ℝ) * (M : ℝ) + (r : ℝ) := by exact_mod_cast hXnat
  have hdiv : (X : ℝ) / (M : ℝ) = (r : ℝ) / (M : ℝ) + ((q : ℤ) : ℝ) := by
    rw [hX, add_div, mul_div_cancel_right₀ _ hMpos.ne', Int.cast_natCast, add_comm]
  have hdist_r : (2 : ℝ) ^ (-(τ : ℤ)) < distInt ((r : ℝ) / (M : ℝ)) := by
    rw [show (2 : ℝ) ^ lam = (M : ℝ) by simp [M], hdiv, distInt_add_int] at hdist
    exact hdist
  have h1 : distInt ((r : ℝ) / (M : ℝ)) ≤ (r : ℝ) / (M : ℝ) := by
    have := distInt_le_abs_sub_int ((r : ℝ) / (M : ℝ)) 0
    simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ) / (M : ℝ))] using this
  have h2 : distInt ((r : ℝ) / (M : ℝ)) ≤ 1 - (r : ℝ) / (M : ℝ) := by
    have hrlt : r < M := Nat.mod_lt X (by positivity)
    have hle1 : (r : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hMpos]; exact_mod_cast hrlt.le
    have := distInt_le_abs_sub_int ((r : ℝ) / (M : ℝ)) 1
    simpa [abs_of_nonpos (by linarith : (r : ℝ) / (M : ℝ) - 1 ≤ 0)] using this
  have hpow_eq : (2 : ℝ) ^ (-(τ : ℤ)) * (M : ℝ) = (2 : ℝ) ^ (lam - τ) := by
    simp only [M, Nat.cast_pow, Nat.cast_ofNat]
    rw [← zpow_natCast (2 : ℝ) lam, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show -(τ : ℤ) + (lam : ℤ) = ((lam - τ : ℕ) : ℤ) by omega, zpow_natCast]
  have hloR : (2 : ℝ) ^ (lam - τ) < (r : ℝ) := by
    have hlt : (2 : ℝ) ^ (-(τ : ℤ)) < (r : ℝ) / (M : ℝ) := lt_of_lt_of_le hdist_r h1
    rw [lt_div_iff₀ hMpos] at hlt
    rwa [hpow_eq] at hlt
  have hhiR : (r : ℝ) + (2 : ℝ) ^ (lam - τ) < (M : ℝ) := by
    have hlt : (2 : ℝ) ^ (-(τ : ℤ)) < 1 - (r : ℝ) / (M : ℝ) := lt_of_lt_of_le hdist_r h2
    have hlt' : (2 : ℝ) ^ (-(τ : ℤ)) * (M : ℝ) < (1 - (r : ℝ) / (M : ℝ)) * (M : ℝ) :=
      mul_lt_mul_of_pos_right hlt hMpos
    rw [hpow_eq, sub_mul, one_mul, div_mul_cancel₀ _ hMpos.ne'] at hlt'
    linarith
  have hloN : 2 ^ (lam - τ) < r := by exact_mod_cast hloR
  have hhiN : r + 2 ^ (lam - τ) < M := by exact_mod_cast hhiR
  exact ⟨hloN, by omega⟩

/-- **Truncation Lemma `(T)`, infinite case (`λ' = ∞`)**:
If `1 ≤ τ < lam`, `W < 2^(lam - τ)`, and `distInt (X / 2^lam) > 2^(-τ)`, then
`s(X + W) - s(X) = s((X + W) % 2^lam) - s(X % 2^lam)`. -/
lemma trunc_diff_inf {X W lam τ : ℕ} (hτ : 1 ≤ τ) (hτlam : τ < lam)
    (hW : W < 2 ^ (lam - τ))
    (hdist : (2 : ℝ) ^ (-(τ : ℤ)) < distInt ((X : ℝ) / (2 : ℝ) ^ lam)) :
    (s (X + W) : ℤ) - (s X : ℤ) = (s ((X + W) % 2 ^ lam) : ℤ) - (s (X % 2 ^ lam) : ℤ) := by
  have ⟨hlo, hhi⟩ := mod_bounds_of_distInt_gt hτ hτlam hdist
  set Y₁ : ℕ := X / 2 ^ lam
  set Y₀ : ℕ := X % 2 ^ lam
  have hX_eq : X = Y₁ * 2 ^ lam + Y₀ := by
    have h := Nat.div_add_mod X (2 ^ lam); rw [mul_comm] at h; exact h.symm
  have hY₀_lt : Y₀ < 2 ^ lam := Nat.mod_lt X (by positivity)
  have hY₀W_lt : Y₀ + W < 2 ^ lam := by omega
  have hXW_eq : X + W = Y₁ * 2 ^ lam + (Y₀ + W) := by omega
  have hXW_mod : (X + W) % 2 ^ lam = Y₀ + W := by
    rw [hXW_eq, show Y₁ * 2 ^ lam + (Y₀ + W) = (Y₀ + W) + 2 ^ lam * Y₁ by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hY₀W_lt]
  rw [hXW_mod, hXW_eq, s_add_mul_two_pow hY₀W_lt]
  conv_lhs => rw [hX_eq]
  rw [s_add_mul_two_pow hY₀_lt]
  push_cast; ring

/-- **Truncation Lemma `(T)`, finite case (`λ < λ'`)**:
If `1 ≤ τ < lam < lam'`, `W ≡ w [ZMOD 2^lam']` with `|w| < 2^(lam - τ)`, and `distInt (X / 2^lam) > 2^(-τ)`,
then `s((X + W) % 2^lam') - s(X % 2^lam') = s((X + W) % 2^lam) - s(X % 2^lam)`. -/
lemma trunc_diff_fin {X W lam lam' τ : ℕ} {w : ℤ} (hτ : 1 ≤ τ) (hτlam : τ < lam) (hll' : lam < lam')
    (hWmod : (W : ℤ) ≡ w [ZMOD ((2 ^ lam' : ℕ) : ℤ)])
    (hw : |w| < ((2 ^ (lam - τ) : ℕ) : ℤ))
    (hdist : (2 : ℝ) ^ (-(τ : ℤ)) < distInt ((X : ℝ) / (2 : ℝ) ^ lam)) :
    (s ((X + W) % 2 ^ lam') : ℤ) - (s (X % 2 ^ lam') : ℤ) =
    (s ((X + W) % 2 ^ lam) : ℤ) - (s (X % 2 ^ lam) : ℤ) := by
  have ⟨hlo, hhi⟩ := mod_bounds_of_distInt_gt hτ hτlam hdist
  set X' : ℕ := X % 2 ^ lam'
  set Y₁ : ℕ := X' / 2 ^ lam
  set Y₀ : ℕ := X' % 2 ^ lam
  have hdvd : 2 ^ lam ∣ 2 ^ lam' := Nat.pow_dvd_pow 2 hll'.le
  have hY₀_eq : Y₀ = X % 2 ^ lam := Nat.mod_mod_of_dvd X hdvd
  have hX'_eq : X' = Y₁ * 2 ^ lam + Y₀ := by
    have h := Nat.div_add_mod X' (2 ^ lam); rw [mul_comm] at h; exact h.symm
  have hY₀_lt : Y₀ < 2 ^ lam := Nat.mod_lt X' (by positivity)
  have hw_abs : -((2 ^ (lam - τ) : ℕ) : ℤ) < w ∧ w < ((2 ^ (lam - τ) : ℕ) : ℤ) := abs_lt.mp hw
  have hY₀w_pos : 0 ≤ (Y₀ : ℤ) + w := by omega
  set Z₀ : ℕ := ((Y₀ : ℤ) + w).toNat
  have hZ₀_cast : (Z₀ : ℤ) = (Y₀ : ℤ) + w := Int.toNat_of_nonneg hY₀w_pos
  have hZ₀_lt : Z₀ < 2 ^ lam := by omega
  have hY₁_lt : Y₁ * 2 ^ lam + Z₀ < 2 ^ lam' := by
    have hX'_lt : X' < 2 ^ lam' := Nat.mod_lt X (by positivity)
    have hdiv_le : Y₁ + 1 ≤ 2 ^ (lam' - lam) := by
      have h1 : Y₁ < 2 ^ (lam' - lam) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ lam), ← pow_add,
          Nat.sub_add_cancel hll'.le]
        exact hX'_lt
      omega
    calc Y₁ * 2 ^ lam + Z₀ < Y₁ * 2 ^ lam + 2 ^ lam := by omega
      _ = (Y₁ + 1) * 2 ^ lam := by ring
      _ ≤ 2 ^ (lam' - lam) * 2 ^ lam := Nat.mul_le_mul_right _ hdiv_le
      _ = 2 ^ lam' := by rw [← pow_add, Nat.sub_add_cancel hll'.le]
  have hmod_lam' : (X + W) % 2 ^ lam' = Y₁ * 2 ^ lam + Z₀ := by
    have hcongr : (((X + W : ℕ) : ℤ)) ≡ (((Y₁ * 2 ^ lam + Z₀ : ℕ) : ℤ)) [ZMOD ((2 ^ lam' : ℕ) : ℤ)] := by
      have hX_mod : (X : ℤ) ≡ (X' : ℤ) [ZMOD ((2 ^ lam' : ℕ) : ℤ)] := by
        change (X : ℤ) % ((2 ^ lam' : ℕ) : ℤ) = ((X % 2 ^ lam' : ℕ) : ℤ) % ((2 ^ lam' : ℕ) : ℤ)
        rw [← Int.natCast_mod, ← Int.natCast_mod, Nat.mod_mod]
      have hsum := hX_mod.add hWmod
      have hrhs : (X' : ℤ) + w = ((Y₁ * 2 ^ lam + Z₀ : ℕ) : ℤ) := by
        have h1 : (X' : ℤ) = (Y₁ : ℤ) * ((2 ^ lam : ℕ) : ℤ) + (Y₀ : ℤ) := by exact_mod_cast hX'_eq
        push_cast; linarith [h1, hZ₀_cast]
      simpa [hrhs] using hsum
    have hZeq : (((X + W) % 2 ^ lam' : ℕ) : ℤ) = ((Y₁ * 2 ^ lam + Z₀ : ℕ) : ℤ) := by
      have h1 : ((X + W : ℕ) : ℤ) % ((2 ^ lam' : ℕ) : ℤ) =
          ((Y₁ * 2 ^ lam + Z₀ : ℕ) : ℤ) % ((2 ^ lam' : ℕ) : ℤ) := hcongr
      rw [← Int.natCast_mod, ← Int.natCast_mod, Nat.mod_eq_of_lt hY₁_lt] at h1
      exact h1
    exact_mod_cast hZeq
  have hmod_lam : (X + W) % 2 ^ lam = Z₀ := by
    rw [← Nat.mod_mod_of_dvd (X + W) hdvd, hmod_lam',
      show Y₁ * 2 ^ lam + Z₀ = Z₀ + 2 ^ lam * Y₁ by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hZ₀_lt]
  rw [hmod_lam', hmod_lam, ← hY₀_eq]
  change (s (Y₁ * 2 ^ lam + Z₀) : ℤ) - (s X' : ℤ) = (s Z₀ : ℤ) - (s Y₀ : ℤ)
  rw [s_add_mul_two_pow hZ₀_lt]
  conv_lhs => rw [hX'_eq]
  rw [s_add_mul_two_pow hY₀_lt]
  push_cast; ring

/-- Complex exponential version of `trunc_diff_inf`. -/
lemma ee_trunc_diff_inf (β : ℝ) {X W lam τ : ℕ} (hτ : 1 ≤ τ) (hτlam : τ < lam)
    (hW : W < 2 ^ (lam - τ))
    (hdist : (2 : ℝ) ^ (-(τ : ℤ)) < distInt ((X : ℝ) / (2 : ℝ) ^ lam)) :
    ee (β * (s (X + W) : ℝ)) * starRingEnd ℂ (ee (β * (s X : ℝ))) =
    ee (β * (s ((X + W) % 2 ^ lam) : ℝ)) * starRingEnd ℂ (ee (β * (s (X % 2 ^ lam) : ℝ))) := by
  have hconj : ∀ t : ℝ, starRingEnd ℂ (ee t) = ee (-t) := by
    intro t; unfold ee; rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [hconj, hconj, ← ee_add, ← ee_add]
  congr 1
  have hdiff : ((s (X + W) : ℝ) - (s X : ℝ)) =
      ((s ((X + W) % 2 ^ lam) : ℝ) - (s (X % 2 ^ lam) : ℝ)) := by
    exact_mod_cast trunc_diff_inf hτ hτlam hW hdist
  calc β * (s (X + W) : ℝ) + -(β * (s X : ℝ))
      = β * ((s (X + W) : ℝ) - (s X : ℝ)) := by ring
    _ = β * ((s ((X + W) % 2 ^ lam) : ℝ) - (s (X % 2 ^ lam) : ℝ)) := by rw [hdiff]
    _ = β * (s ((X + W) % 2 ^ lam) : ℝ) + -(β * (s (X % 2 ^ lam) : ℝ)) := by ring

/-- Complex exponential version of `trunc_diff_fin`. -/
lemma ee_trunc_diff_fin (β : ℝ) {X W lam lam' τ : ℕ} {w : ℤ}
    (hτ : 1 ≤ τ) (hτlam : τ < lam) (hll' : lam < lam')
    (hWmod : (W : ℤ) ≡ w [ZMOD ((2 ^ lam' : ℕ) : ℤ)])
    (hw : |w| < ((2 ^ (lam - τ) : ℕ) : ℤ))
    (hdist : (2 : ℝ) ^ (-(τ : ℤ)) < distInt ((X : ℝ) / (2 : ℝ) ^ lam)) :
    ee (β * (s ((X + W) % 2 ^ lam') : ℝ)) * starRingEnd ℂ (ee (β * (s (X % 2 ^ lam') : ℝ))) =
    ee (β * (s ((X + W) % 2 ^ lam) : ℝ)) * starRingEnd ℂ (ee (β * (s (X % 2 ^ lam) : ℝ))) := by
  have hconj : ∀ t : ℝ, starRingEnd ℂ (ee t) = ee (-t) := by
    intro t; unfold ee; rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [hconj, hconj, ← ee_add, ← ee_add]
  congr 1
  have hdiff : ((s ((X + W) % 2 ^ lam') : ℝ) - (s (X % 2 ^ lam') : ℝ)) =
      ((s ((X + W) % 2 ^ lam) : ℝ) - (s (X % 2 ^ lam) : ℝ)) := by
    exact_mod_cast trunc_diff_fin hτ hτlam hll' hWmod hw hdist
  calc β * (s ((X + W) % 2 ^ lam') : ℝ) + -(β * (s (X % 2 ^ lam') : ℝ))
      = β * ((s ((X + W) % 2 ^ lam') : ℝ) - (s (X % 2 ^ lam') : ℝ)) := by ring
    _ = β * ((s ((X + W) % 2 ^ lam) : ℝ) - (s (X % 2 ^ lam) : ℝ)) := by rw [hdiff]
    _ = β * (s ((X + W) % 2 ^ lam) : ℝ) + -(β * (s (X % 2 ^ lam) : ℝ)) := by ring

/-! ## Section 2: Periodic AP sum and single-odd-`d` layer count -/

/-- For odd `d`, `m ↦ (m * d + a) % 2^lam` is a bijection on `range (2^lam)`. -/
lemma affine_odd_mod_bij {d lam : ℕ} (hd : Odd d) (a : ℕ) :
    ((Finset.range (2 ^ lam)).image (fun m => (m * d + a) % 2 ^ lam)) = Finset.range (2 ^ lam) ∧
    Set.InjOn (fun m => (m * d + a) % 2 ^ lam) (Finset.range (2 ^ lam)) := by
  set M := 2 ^ lam
  have hMpos : 0 < M := by positivity
  have hcop : Nat.Coprime d M := (Nat.coprime_two_right.mpr hd).pow_right lam
  have hinj : Set.InjOn (fun m => (m * d + a) % M) (Finset.range M) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 : m₁ < M := Finset.mem_range.mp hm₁
    have h2 : m₂ < M := Finset.mem_range.mp hm₂
    have hmod : m₁ * d + a ≡ m₂ * d + a [MOD M] := heq
    have hmod' : m₁ * d ≡ m₂ * d [MOD M] := Nat.ModEq.add_right_cancel' a hmod
    have hmod'' : m₁ ≡ m₂ [MOD M] := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod'
    rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod''
    exact hmod''
  have hsub : (Finset.range M).image (fun m => (m * d + a) % M) ⊆ Finset.range M := by
    intro y hy; rw [Finset.mem_image] at hy; obtain ⟨m, _, rfl⟩ := hy
    exact Finset.mem_range.mpr (Nat.mod_lt _ hMpos)
  have heq_set : (Finset.range M).image (fun m => (m * d + a) % M) = Finset.range M :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])
  exact ⟨heq_set, hinj⟩

/-- Bounding a `2^lam`-periodic function summed over an AP `m * d + a` (`m < M_d ≤ M`) for odd `d`. -/
lemma periodic_ap_sum_le {d M_d M lam : ℕ} (hd : Odd d) (hMd : M_d ≤ M) (a : ℕ)
    (F : ℕ → ℂ) (hF_per : ∀ y, F (y % 2 ^ lam) = F y) (hF_bd : ∀ y, ‖F y‖ ≤ 1) :
    ‖∑ m ∈ Finset.range M_d, F (m * d + a)‖ ≤
      (M : ℝ) * ‖((2 : ℂ) ^ lam)⁻¹ * ∑ y ∈ Finset.range (2 ^ lam), F y‖ + (2 : ℝ) ^ lam := by
  set P := 2 ^ lam
  have hPpos : 0 < P := by positivity
  set q := M_d / P
  set r := M_d % P
  have hMd_eq : M_d = q * P + r := by
    have h := Nat.div_add_mod M_d P; rw [mul_comm] at h; exact h.symm
  have hper_block : ∀ k : ℕ,
      (∑ m ∈ Finset.Ico (k * P) ((k + 1) * P), F (m * d + a)) = ∑ y ∈ Finset.range P, F y := by
    intro k
    have hkp : (k + 1) * P = k * P + P := by ring
    have hshift : (∑ m ∈ Finset.Ico (k * P) ((k + 1) * P), F (m * d + a)) =
        ∑ j ∈ Finset.range P, F (j * d + (k * P * d + a)) := by
      refine Finset.sum_bij (fun m _ => m - k * P) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Ico] at hm₁ hm₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨k * P + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm; rw [Finset.mem_Ico] at hm
        have hm_eq : m = k * P + (m - k * P) := by omega
        congr 1; conv_lhs => rw [hm_eq]
        ring
    rw [hshift]
    have ⟨himg, hinj⟩ := affine_odd_mod_bij (lam := lam) hd (k * P * d + a)
    have hval : ∀ j ∈ Finset.range P,
        F (j * d + (k * P * d + a)) = F ((j * d + (k * P * d + a)) % P) := fun j _ => (hF_per _).symm
    rw [Finset.sum_congr rfl hval, ← Finset.sum_image (f := F) hinj, himg]
  have hq_blocks : ∀ n : ℕ,
      (∑ m ∈ Finset.range (n * P), F (m * d + a)) = (n : ℂ) * ∑ y ∈ Finset.range P, F y := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.range ((k + 1) * P) = Finset.range (k * P) ∪ Finset.Ico (k * P) ((k + 1) * P) := by
        ext m; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        have : k * P ≤ (k + 1) * P := Nat.mul_le_mul_right P (Nat.le_succ k)
        omega
      have hdisj : Disjoint (Finset.range (k * P)) (Finset.Ico (k * P) ((k + 1) * P)) := by
        rw [Finset.disjoint_left]; intro m h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hsplit, Finset.sum_union hdisj, ih, hper_block k]; push_cast; ring
  have hsplit_all : Finset.range M_d = Finset.range (q * P) ∪ Finset.Ico (q * P) M_d := by
    ext m; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj_all : Disjoint (Finset.range (q * P)) (Finset.Ico (q * P) M_d) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  rw [hsplit_all, Finset.sum_union hdisj_all, hq_blocks q]
  have hrem_bd : ‖∑ m ∈ Finset.Ico (q * P) M_d, F (m * d + a)‖ ≤ (P : ℝ) := by
    calc ‖∑ m ∈ Finset.Ico (q * P) M_d, F (m * d + a)‖
        ≤ ∑ m ∈ Finset.Ico (q * P) M_d, ‖F (m * d + a)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Ico (q * P) M_d, (1 : ℝ) := Finset.sum_le_sum (fun m _ => hF_bd _)
      _ = ((M_d - q * P : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      _ ≤ (P : ℝ) := by exact_mod_cast (by have := Nat.mod_lt M_d hPpos; omega : M_d - q * P ≤ P)
  have hmain_bd : ‖(q : ℂ) * ∑ y ∈ Finset.range P, F y‖ ≤
      (M : ℝ) * ‖((2 : ℂ) ^ lam)⁻¹ * ∑ y ∈ Finset.range P, F y‖ := by
    have hPne : ((2 : ℂ) ^ lam) ≠ 0 := pow_ne_zero lam (by norm_num)
    have heq : (q : ℂ) * ∑ y ∈ Finset.range P, F y =
        ((q * P : ℕ) : ℂ) * (((2 : ℂ) ^ lam)⁻¹ * ∑ y ∈ Finset.range P, F y) := by
      simp only [P, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_assoc, ← mul_assoc ((2 : ℂ) ^ lam), mul_inv_cancel₀ hPne, one_mul]
    rw [heq, norm_mul, Complex.norm_natCast]
    have hqP_le : ((q * P : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : q * P ≤ M)
    exact mul_le_mul_of_nonneg_right hqP_le (norm_nonneg _)
  calc ‖(q : ℂ) * ∑ y ∈ Finset.range P, F y + ∑ m ∈ Finset.Ico (q * P) M_d, F (m * d + a)‖
      ≤ ‖(q : ℂ) * ∑ y ∈ Finset.range P, F y‖ + ‖∑ m ∈ Finset.Ico (q * P) M_d, F (m * d + a)‖ :=
        norm_add_le _ _
    _ ≤ (M : ℝ) * ‖((2 : ℂ) ^ lam)⁻¹ * ∑ y ∈ Finset.range P, F y‖ + (P : ℝ) :=
        add_le_add hmain_bd hrem_bd
    _ = (M : ℝ) * ‖((2 : ℂ) ^ lam)⁻¹ * ∑ y ∈ Finset.range P, F y‖ + (2 : ℝ) ^ lam := by simp [P]

/-- Exact layer count for a single odd `d` and `m < M_d ≤ M`:
at most `(M / 2^lam + 1) * (2 * 2^(lam - τ) + 1)`. -/
lemma single_odd_layer_count {d M_d M lam τ : ℕ} (hd : Odd d) (hMd : M_d ≤ M)
    (hτ : 1 ≤ τ) (hτlam : τ < lam) (a : ℕ) :
    ((Finset.range M_d).filter (fun m : ℕ =>
      distInt (((m * d + a : ℕ) : ℝ) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ)))).card ≤
    (M / 2 ^ lam + 1) * (2 * 2 ^ (lam - τ) + 1) := by
  set P := 2 ^ lam
  have hPpos : 0 < P := by positivity
  set Q := M / P + 1
  have hMd_le_QP : M_d ≤ Q * P := by
    have h1 : M < Q * P := by
      simp only [Q]; rw [add_mul, one_mul]
      have hdm := Nat.div_add_mod M P
      have hml := Nat.mod_lt M hPpos
      rw [mul_comm] at hdm; omega
    omega
  have hblock_card : ∀ k : ℕ,
      ((Finset.Ico (k * P) ((k + 1) * P)).filter (fun m : ℕ =>
        distInt (((m * d + a : ℕ) : ℝ) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ)))).card ≤
      2 * 2 ^ (lam - τ) + 1 := by
    intro k
    have hkp : (k + 1) * P = k * P + P := by ring
    have hinj : Set.InjOn (fun m => (m * d + a) % P) (Finset.Ico (k * P) ((k + 1) * P)) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h1 := Finset.mem_Ico.mp hm₁; have h2 := Finset.mem_Ico.mp hm₂
      have hcop : Nat.Coprime d P := (Nat.coprime_two_right.mpr hd).pow_right lam
      have hmod : m₁ * d + a ≡ m₂ * d + a [MOD P] := heq
      have hmod' : m₁ * d ≡ m₂ * d [MOD P] := Nat.ModEq.add_right_cancel' a hmod
      have hmod'' : m₁ ≡ m₂ [MOD P] := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod'
      have hs1 : m₁ - k * P < P := by omega
      have hs2 : m₂ - k * P < P := by omega
      have hsub : m₁ - k * P ≡ m₂ - k * P [MOD P] := by
        have h1' : m₁ = (m₁ - k * P) + k * P := by omega
        have h2' : m₂ = (m₂ - k * P) + k * P := by omega
        rw [h1', h2'] at hmod''
        exact Nat.ModEq.add_right_cancel' (k * P) hmod''
      rw [Nat.ModEq, Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] at hsub
      omega
    set bad := Finset.Icc (0 : ℕ) (2 ^ (lam - τ)) ∪ Finset.Ico (P - 2 ^ (lam - τ)) P
    have hmaps : (((Finset.Ico (k * P) ((k + 1) * P)).filter (fun m : ℕ =>
        distInt (((m * d + a : ℕ) : ℝ) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ)))).image
        (fun m => (m * d + a) % P)) ⊆ bad := by
      intro y hy
      rw [Finset.mem_image] at hy; obtain ⟨m, hm, rfl⟩ := hy
      have hdist := (Finset.mem_filter.mp hm).2
      have hltP : (m * d + a) % P < P := Nat.mod_lt _ hPpos
      by_contra hnot
      have hgt : 2 ^ (lam - τ) < (m * d + a) % P ∧ (m * d + a) % P < P - 2 ^ (lam - τ) := by
        simp only [bad, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico] at hnot
        omega
      set r := (m * d + a) % P
      set q' := (m * d + a) / P
      have hPposR : (0 : ℝ) < (P : ℝ) := by positivity
      have hdiv : (((m * d + a : ℕ) : ℝ) / (P : ℝ)) = (r : ℝ) / (P : ℝ) + ((q' : ℤ) : ℝ) := by
        have hnat0 : m * d + a = q' * P + r := by
          have h := Nat.div_add_mod (m * d + a) P; rw [mul_comm] at h; exact h.symm
        have hnat : ((m * d + a : ℕ) : ℝ) = (q' : ℝ) * (P : ℝ) + (r : ℝ) := by exact_mod_cast hnat0
        rw [hnat, add_div, mul_div_cancel_right₀ _ hPposR.ne', Int.cast_natCast, add_comm]
      rw [show (2 : ℝ) ^ lam = (P : ℝ) by simp [P], hdiv, distInt_add_int] at hdist
      have hpow_eq : (2 : ℝ) ^ (-(τ : ℤ)) * (P : ℝ) = (2 : ℝ) ^ (lam - τ) := by
        simp only [P, Nat.cast_pow, Nat.cast_ofNat]
        rw [← zpow_natCast (2 : ℝ) lam, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          show -(τ : ℤ) + (lam : ℤ) = ((lam - τ : ℕ) : ℤ) by omega, zpow_natCast]
      have hr0 : (0 : ℝ) ≤ (r : ℝ) / (P : ℝ) := by positivity
      have hr1 : (r : ℝ) / (P : ℝ) < 1 := by rw [div_lt_one hPposR]; exact_mod_cast hltP
      have hdist_gt : (2 : ℝ) ^ (-(τ : ℤ)) < distInt ((r : ℝ) / (P : ℝ)) := by
        by_cases hhalf : (r : ℝ) / (P : ℝ) < 1 / 2
        · have hround : round ((r : ℝ) / (P : ℝ)) = 0 := by
            rw [round_eq, Int.floor_eq_zero_iff]; constructor <;> linarith
          unfold distInt; rw [hround]; simp only [Int.cast_zero, sub_zero, abs_of_nonneg hr0]
          rw [lt_div_iff₀ hPposR, hpow_eq]; exact_mod_cast hgt.1
        · have hround : round ((r : ℝ) / (P : ℝ)) = 1 := by
            rw [round_eq, Int.floor_eq_iff]; norm_num; constructor <;> linarith
          unfold distInt; rw [hround]; push_cast; rw [abs_of_nonpos (by linarith)]
          have h1 : (2 : ℝ) ^ (lam - τ) + (r : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 2 ^ (lam - τ) + r < P)
          have h2 : (2 : ℝ) ^ (-(τ : ℤ)) * (P : ℝ) < (1 - (r : ℝ) / (P : ℝ)) * (P : ℝ) := by
            rw [hpow_eq, sub_mul, one_mul, div_mul_cancel₀ _ hPposR.ne']; linarith
          have h3 := lt_of_mul_lt_mul_right h2 hPposR.le
          linarith
      linarith
    have hcard_bad : bad.card ≤ 2 * 2 ^ (lam - τ) + 1 := by
      calc bad.card
          ≤ (Finset.Icc (0 : ℕ) (2 ^ (lam - τ))).card + (Finset.Ico (P - 2 ^ (lam - τ)) P).card :=
            Finset.card_union_le _ _
        _ = (2 ^ (lam - τ) + 1) + (P - (P - 2 ^ (lam - τ))) := by rw [Nat.card_Icc, Nat.card_Ico]; simp
        _ ≤ 2 * 2 ^ (lam - τ) + 1 := by omega
    have hinj' : Set.InjOn (fun m => (m * d + a) % P)
        ((Finset.Ico (k * P) ((k + 1) * P)).filter (fun m : ℕ =>
          distInt (((m * d + a : ℕ) : ℝ) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ)))) :=
      hinj.mono (by intro m hm; exact (Finset.mem_filter.mp hm).1)
    rw [← Finset.card_image_of_injOn hinj']
    exact (Finset.card_le_card hmaps).trans hcard_bad
  have hsub : (Finset.range M_d).filter (fun m : ℕ =>
      distInt (((m * d + a : ℕ) : ℝ) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ))) ⊆
      (Finset.range Q).biUnion (fun k =>
        (Finset.Ico (k * P) ((k + 1) * P)).filter (fun m : ℕ =>
          distInt (((m * d + a : ℕ) : ℝ) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ)))) := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hmlt : m < M_d := Finset.mem_range.mp hm'.1
    rw [Finset.mem_biUnion]
    refine ⟨m / P, Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ?_, hm'.2⟩⟩
    · rw [Nat.div_lt_iff_lt_mul hPpos]; omega
    · have h1 := Nat.div_mul_le_self m P
      have h2 : m < (m / P + 1) * P := by
        rw [add_mul, one_mul]; have hdm := Nat.div_add_mod m P; have hml := Nat.mod_lt m hPpos
        rw [mul_comm] at hdm; omega
      omega
  calc ((Finset.range M_d).filter (fun m : ℕ =>
          distInt (((m * d + a : ℕ) : ℝ) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ)))).card
      ≤ ((Finset.range Q).biUnion (fun k =>
          (Finset.Ico (k * P) ((k + 1) * P)).filter (fun m : ℕ =>
            distInt (((m * d + a : ℕ) : ℝ) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ))))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range Q,
          ((Finset.Ico (k * P) ((k + 1) * P)).filter (fun m : ℕ =>
            distInt (((m * d + a : ℕ) : ℝ) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ)))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range Q, (2 * 2 ^ (lam - τ) + 1) := Finset.sum_le_sum (fun k _ => hblock_card k)
    _ = Q * (2 * 2 ^ (lam - τ) + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ## Section 3: Exact expectation of `p^{K(h)}` over uniform shifts -/

/-- Auxiliary `q`-block good set (identical to `goodBlocks m₀ r ρ h` when `q = ρ / (2 * r + 2)`). -/
def goodBlocksQ (m₀ r q : ℕ) (h : Fin m₀ → ℕ) : Finset ℕ :=
  let B := 2 * r + 2
  (Finset.range q).filter (fun t => ∀ i : Fin m₀, (h i / 2 ^ (t * B)) % 2 ^ B = 2 ^ r)

lemma goodBlocks_eq_goodBlocksQ (m₀ r ρ : ℕ) (h : Fin m₀ → ℕ) :
    goodBlocks m₀ r ρ h = goodBlocksQ m₀ r (ρ / (2 * r + 2)) h := rfl

lemma goodBlocksQ_mod_eq {m₀ r q rem : ℕ} (h : Fin m₀ → ℕ) :
    goodBlocksQ m₀ r q (fun i => h i % 2 ^ (q * (2 * r + 2) + rem)) = goodBlocksQ m₀ r q h := by
  set B := 2 * r + 2
  ext t
  simp only [goodBlocksQ, Finset.mem_filter, Finset.mem_range]
  apply and_congr_right; intro ht
  apply forall_congr'; intro i
  have hle : (t + 1) * B ≤ q * B + rem := by
    have : t + 1 ≤ q := ht
    calc (t + 1) * B ≤ q * B := Nat.mul_le_mul_right B this
      _ ≤ q * B + rem := Nat.le_add_right _ _
  have h1 : (h i % 2 ^ (q * B + rem)) / 2 ^ (t * B) % 2 ^ B = (h i / 2 ^ (t * B)) % 2 ^ B := by
    set R := q * B + rem - (t + 1) * B
    have ht1 : (t + 1) * B = t * B + B := by ring
    have hexp : q * B + rem = t * B + (B + R) := by omega
    rw [hexp, pow_add, pow_add]
    have hdiv_mod : (h i % (2 ^ (t * B) * (2 ^ B * 2 ^ R))) / 2 ^ (t * B) =
        (h i / 2 ^ (t * B)) % (2 ^ B * 2 ^ R) := by
      rw [Nat.mod_mul_right_div_self]
    rw [hdiv_mod, Nat.mod_mul_right_mod]
  rw [h1]

lemma nat_div_pow_add_mul (n B u : ℕ) : n / 2 ^ ((u + 1) * B) = (n / 2 ^ B) / 2 ^ (u * B) := by
  rw [show (u + 1) * B = B + u * B by ring, pow_add, Nat.div_div_eq_div_mul]

/-- Exact sum of `p ^ (goodBlocksQ m₀ r q h).card` over `h : Fin m₀ → Fin (2^(q * B + rem))`. -/
lemma sum_pow_goodBlocksQ (m₀ r : ℕ) (p : ℝ) :
    ∀ (q rem : ℕ),
      (∑ h : Fin m₀ → Fin (2 ^ (q * (2 * r + 2) + rem)),
        p ^ (goodBlocksQ m₀ r q (fun i => (h i).val)).card) =
      ((2 ^ rem : ℝ)) ^ m₀ * (((2 : ℝ) ^ (2 * r + 2)) ^ m₀ - 1 + p) ^ q := by
  set B := 2 * r + 2
  intro q
  induction q with
  | zero =>
    intro rem
    have hcard : ∀ h : Fin m₀ → Fin (2 ^ (0 * B + rem)),
        (goodBlocksQ m₀ r 0 (fun i => (h i).val)).card = 0 := fun h => by
      simp [goodBlocksQ]
    simp_rw [hcard, pow_zero]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    simp [nsmul_eq_mul]
  | succ q ih =>
    intro rem
    let split : (Fin m₀ → Fin (2 ^ ((q + 1) * B + rem))) →
        (Fin m₀ → Fin (2 ^ B)) × (Fin m₀ → Fin (2 ^ (q * B + rem))) :=
      fun h => (fun i => ⟨(h i).val % 2 ^ B, Nat.mod_lt _ (by positivity)⟩,
                fun i => ⟨(h i).val / 2 ^ B, by
                  rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ B), ← pow_add,
                    show q * B + rem + B = (q + 1) * B + rem by ring]
                  exact (h i).isLt⟩)
    let unsplit : (Fin m₀ → Fin (2 ^ B)) × (Fin m₀ → Fin (2 ^ (q * B + rem))) →
        (Fin m₀ → Fin (2 ^ ((q + 1) * B + rem))) :=
      fun ⟨lo, hi⟩ i => ⟨(hi i).val * 2 ^ B + (lo i).val, by
        have h1 : (hi i).val + 1 ≤ 2 ^ (q * B + rem) := (hi i).isLt
        have h2 : (lo i).val < 2 ^ B := (lo i).isLt
        calc (hi i).val * 2 ^ B + (lo i).val < (hi i).val * 2 ^ B + 2 ^ B := by omega
          _ = ((hi i).val + 1) * 2 ^ B := by ring
          _ ≤ 2 ^ (q * B + rem) * 2 ^ B := Nat.mul_le_mul_right _ h1
          _ = 2 ^ ((q + 1) * B + rem) := by rw [← pow_add, show q * B + rem + B = (q + 1) * B + rem by ring]⟩
    have hsplit_inv : ∀ h, unsplit (split h) = h := by
      intro h; funext i; apply Fin.ext; dsimp only [split, unsplit]
      have hdm := Nat.div_add_mod (h i).val (2 ^ B); rw [mul_comm] at hdm; exact hdm
    have hunsplit_inv : ∀ p', split (unsplit p') = p' := by
      rintro ⟨lo, hi⟩; ext i
      · dsimp only [split, unsplit]
        rw [show (hi i).val * 2 ^ B + (lo i).val = (lo i).val + 2 ^ B * (hi i).val by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lo i).isLt]
      · dsimp only [split, unsplit]
        rw [show (hi i).val * 2 ^ B + (lo i).val = (lo i).val + 2 ^ B * (hi i).val by ring,
          Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ B), Nat.div_eq_of_lt (lo i).isLt, zero_add]
    have hcard_split : ∀ (lo : Fin m₀ → Fin (2 ^ B)) (hi : Fin m₀ → Fin (2 ^ (q * B + rem))),
        p ^ (goodBlocksQ m₀ r (q + 1) (fun i => (unsplit (lo, hi) i).val)).card =
        (if ∀ i : Fin m₀, (lo i).val = 2 ^ r then p else 1) *
        p ^ (goodBlocksQ m₀ r q (fun i => (hi i).val)).card := by
      intro lo hi
      have hlo_eq : ∀ i, (unsplit (lo, hi) i).val % 2 ^ B = (lo i).val := by
        intro i; dsimp only [unsplit]
        rw [show (hi i).val * 2 ^ B + (lo i).val = (lo i).val + 2 ^ B * (hi i).val by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lo i).isLt]
      have hhi_eq : ∀ i, (unsplit (lo, hi) i).val / 2 ^ B = (hi i).val := by
        intro i; dsimp only [unsplit]
        rw [show (hi i).val * 2 ^ B + (lo i).val = (lo i).val + 2 ^ B * (hi i).val by ring,
          Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ B), Nat.div_eq_of_lt (lo i).isLt, zero_add]
      set S_all := goodBlocksQ m₀ r (q + 1) (fun i => (unsplit (lo, hi) i).val)
      set S_hi := goodBlocksQ m₀ r q (fun i => (hi i).val)
      have hhi_shift : S_all.erase 0 = S_hi.image (· + 1) := by
        ext t
        simp only [S_all, S_hi, goodBlocksQ, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨ht0, htlt, hall⟩
          refine ⟨t - 1, ⟨by omega, ?_⟩, by omega⟩
          intro i
          have hi' := hall i
          have ht_eq : t = (t - 1) + 1 := by omega
          rw [ht_eq, nat_div_pow_add_mul _ B (t - 1), hhi_eq i] at hi'
          exact hi'
        · rintro ⟨u, ⟨hult, hall⟩, rfl⟩
          refine ⟨by omega, by omega, ?_⟩
          intro i
          rw [nat_div_pow_add_mul _ B u, hhi_eq i]
          exact hall i
      have h0_mem : 0 ∈ S_all ↔ ∀ i : Fin m₀, (lo i).val = 2 ^ r := by
        simp only [S_all, goodBlocksQ, Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and]
        apply forall_congr'; intro i
        simp only [zero_mul, pow_zero, Nat.div_one]
        exact Iff.of_eq (congrArg (· = 2 ^ r) (hlo_eq i))
      have hcard_hi : (S_all.erase 0).card = S_hi.card := by
        rw [hhi_shift, Finset.card_image_of_injective _ (fun a b h => by omega)]
      by_cases h0 : ∀ i : Fin m₀, (lo i).val = 2 ^ r
      · rw [if_pos h0]
        have hmem0 : 0 ∈ S_all := h0_mem.mpr h0
        have hcard_eq : S_all.card = S_hi.card + 1 := by
          rw [← hcard_hi, Finset.card_erase_of_mem hmem0]
          have : 1 ≤ S_all.card := Finset.card_pos.mpr ⟨0, hmem0⟩
          omega
        rw [hcard_eq, pow_succ']
      · rw [if_neg h0, one_mul]
        have hnot0 : 0 ∉ S_all := fun hm => h0 (h0_mem.mp hm)
        have hcard_eq : S_all.card = S_hi.card := by
          rw [← hcard_hi, Finset.erase_eq_of_notMem hnot0]
        rw [hcard_eq]
    have hsum_eq :
        (∑ h : Fin m₀ → Fin (2 ^ ((q + 1) * B + rem)),
          p ^ (goodBlocksQ m₀ r (q + 1) (fun i => (h i).val)).card) =
        ∑ x : (Fin m₀ → Fin (2 ^ B)) × (Fin m₀ → Fin (2 ^ (q * B + rem))),
          p ^ (goodBlocksQ m₀ r (q + 1) (fun i => (unsplit x i).val)).card := by
      refine Fintype.sum_equiv ⟨split, unsplit, hsplit_inv, hunsplit_inv⟩ _ _ (fun h => ?_)
      simp [hsplit_inv]
    rw [hsum_eq, Fintype.sum_prod_type]
    simp_rw [hcard_split, ← Finset.mul_sum, ← Finset.sum_mul, ih rem]
    have hlo_sum : (∑ lo : Fin m₀ → Fin (2 ^ B),
        if ∀ i : Fin m₀, (lo i).val = 2 ^ r then p else 1) =
        ((2 : ℝ) ^ B) ^ m₀ - 1 + p := by
      have h2r_lt : 2 ^ r < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) (by simp only [B]; omega)
      let lo₀ : Fin m₀ → Fin (2 ^ B) := fun _ => ⟨2 ^ r, h2r_lt⟩
      have hcond : ∀ lo : Fin m₀ → Fin (2 ^ B),
          (∀ i : Fin m₀, (lo i).val = 2 ^ r) ↔ lo = lo₀ := by
        intro lo; constructor
        · intro h; funext i; exact Fin.ext (h i)
        · rintro rfl i; rfl
      simp_rw [hcond]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
      have hcard1 : (Finset.univ.filter (fun lo : Fin m₀ → Fin (2 ^ B) => lo = lo₀)).card = 1 := by
        rw [Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.card_singleton]
      have hcard2 : (Finset.univ.filter (fun lo : Fin m₀ → Fin (2 ^ B) => ¬ lo = lo₀)).card =
          (2 ^ B) ^ m₀ - 1 := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m₀ → Fin (2 ^ B))))
          (p := fun lo => lo = lo₀)
        have huniv : (Finset.univ : Finset (Fin m₀ → Fin (2 ^ B))).card = (2 ^ B) ^ m₀ := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        omega
      rw [hcard1, hcard2, one_smul, nsmul_eq_mul, mul_one]
      have hge1 : 1 ≤ (2 ^ B) ^ m₀ := Nat.one_le_pow _ _ (by positivity)
      rw [Nat.cast_sub hge1]; push_cast; ring
    rw [hlo_sum, pow_succ]
    ring

lemma sum_pow_goodBlocksQ_eq {m₀ r q rem ρ : ℕ} (hρ : q * (2 * r + 2) + rem = ρ) (p : ℝ) :
    (∑ h : Fin m₀ → Fin (2 ^ ρ), p ^ (goodBlocksQ m₀ r q (fun i => (h i).val)).card) =
    ((2 ^ rem : ℝ)) ^ m₀ * (((2 : ℝ) ^ (2 * r + 2)) ^ m₀ - 1 + p) ^ q := by
  subst hρ
  exact sum_pow_goodBlocksQ m₀ r p q rem

/-- **Expectation of `(1 - α)^{K(h)}` over uniform shifts with odd multipliers**:
For `m₀ ≥ 1`, `r : ℕ`, `B = 2 r + 2`, `ρ : ℕ`, `α : ℝ`, and odd `c : Fin m₀ → ℕ`:
`((2 ^ ρ : ℝ) ^ m₀)⁻¹ * ∑ rvec : Fin m₀ → Fin (2 ^ ρ), (1 - α)^{K(rvec * c)} = (1 - 2^{-m₀ B} α)^{ρ / B}`. -/
theorem avg_pow_pairingK {m₀ r ρ : ℕ} (c : Fin m₀ → ℕ) (hc : ∀ i, Odd (c i)) (α : ℝ) :
    (((2 : ℝ) ^ ρ) ^ m₀)⁻¹ *
      ∑ rvec : Fin m₀ → Fin (2 ^ ρ),
        (1 - α) ^ (pairingK m₀ r ρ (fun i => (rvec i).val * c i)) =
    (1 - (2 : ℝ) ^ (-((m₀ * (2 * r + 2) : ℕ) : ℤ)) * α) ^ (ρ / (2 * r + 2)) := by
  set B := 2 * r + 2
  set q := ρ / B
  set rem := ρ % B
  have hρ_eq : q * B + rem = ρ := by
    have h := Nat.div_add_mod ρ B; rw [mul_comm] at h; exact h
  have hmod_inv : ∀ rvec : Fin m₀ → Fin (2 ^ ρ),
      pairingK m₀ r ρ (fun i => (rvec i).val * c i) =
      (goodBlocksQ m₀ r q (fun i => ((rvec i).val * c i) % 2 ^ ρ)).card := by
    intro rvec
    rw [pairingK, goodBlocks_eq_goodBlocksQ]
    have h1 := goodBlocksQ_mod_eq (m₀ := m₀) (r := r) (q := q) (rem := rem)
      (fun i => (rvec i).val * c i)
    rw [hρ_eq] at h1
    rw [h1]
  simp_rw [hmod_inv]
  let mulC : (Fin m₀ → Fin (2 ^ ρ)) → (Fin m₀ → Fin (2 ^ ρ)) :=
    fun rvec i => ⟨((rvec i).val * c i) % 2 ^ ρ, Nat.mod_lt _ (by positivity)⟩
  have hmulC_inj : Function.Injective mulC := by
    intro r₁ r₂ heq
    funext i
    have hi : ((r₁ i).val * c i) % 2 ^ ρ = ((r₂ i).val * c i) % 2 ^ ρ :=
      congrArg Fin.val (congrFun heq i)
    have hcop : Nat.Coprime (c i) (2 ^ ρ) := (Nat.coprime_two_right.mpr (hc i)).pow_right ρ
    have hmod : (r₁ i).val ≡ (r₂ i).val [MOD 2 ^ ρ] :=
      Nat.ModEq.cancel_right_of_coprime hcop.symm hi
    rw [Nat.ModEq, Nat.mod_eq_of_lt (r₁ i).isLt, Nat.mod_eq_of_lt (r₂ i).isLt] at hmod
    exact Fin.ext hmod
  have hmulC_bij : Function.Bijective mulC :=
    ⟨hmulC_inj, Finite.injective_iff_surjective.mp hmulC_inj⟩
  have hsum_bij :
      (∑ rvec : Fin m₀ → Fin (2 ^ ρ),
        (1 - α) ^ (goodBlocksQ m₀ r q (fun i => ((rvec i).val * c i) % 2 ^ ρ)).card) =
      ∑ h : Fin m₀ → Fin (2 ^ ρ),
        (1 - α) ^ (goodBlocksQ m₀ r q (fun i => (h i).val)).card :=
    Fintype.sum_bijective mulC hmulC_bij _ _ (fun _ => rfl)
  rw [hsum_bij, sum_pow_goodBlocksQ_eq hρ_eq (1 - α)]
  have hden : ((2 : ℝ) ^ ρ) ^ m₀ = ((2 ^ rem : ℝ)) ^ m₀ * (((2 : ℝ) ^ B) ^ m₀) ^ q := by
    rw [← hρ_eq, pow_add, mul_pow, mul_comm (((2 : ℝ) ^ (q * B)) ^ m₀)]
    congr 1
    rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  rw [hden, mul_inv]
  have h1 : (((2 ^ rem : ℝ)) ^ m₀)⁻¹ * ((((2 : ℝ) ^ B) ^ m₀) ^ q)⁻¹ *
      (((2 ^ rem : ℝ)) ^ m₀ * (((2 : ℝ) ^ (2 * r + 2)) ^ m₀ - 1 + (1 - α)) ^ q) =
      ((((2 : ℝ) ^ B) ^ m₀)⁻¹ * (((2 : ℝ) ^ B) ^ m₀ - α)) ^ q := by
    rw [mul_pow, inv_pow]
    have hrem : (((2 ^ rem : ℝ)) ^ m₀) ≠ 0 := by positivity
    have hB_eq : (2 * r + 2 : ℕ) = B := rfl
    rw [hB_eq]
    field_simp [hrem]
    ring
  rw [h1]
  congr 1
  have h2mB : ((2 : ℝ) ^ B) ^ m₀ = (2 : ℝ) ^ (m₀ * B) := by rw [← pow_mul, mul_comm]
  rw [h2mB, zpow_neg, zpow_natCast]
  have hne : (2 : ℝ) ^ (m₀ * B) ≠ 0 := by positivity
  field_simp [hne]

/-! ## Section 4: Unrolling the quadratic iteration `T_{j-1}² ≤ 4 T_j + E_j` -/

/-- One-step square-root inequality: if `0 ≤ a, b, c` and `a² ≤ 4 b + c`, then `a ≤ 2 b^{1/2} + c^{1/2}`. -/
lemma sqrt_step {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ^ 2 ≤ 4 * b + c) :
    a ≤ 2 * b ^ ((1 / 2 : ℝ)) + c ^ ((1 / 2 : ℝ)) := by
  have hb_eq : b ^ (1 / 2 : ℝ) = Real.sqrt b := (Real.sqrt_eq_rpow b).symm
  have hc_eq : c ^ (1 / 2 : ℝ) = Real.sqrt c := (Real.sqrt_eq_rpow c).symm
  rw [hb_eq, hc_eq]
  have hsq : a ^ 2 ≤ (2 * Real.sqrt b + Real.sqrt c) ^ 2 := by
    have h1 : (2 * Real.sqrt b + Real.sqrt c) ^ 2 =
        4 * (Real.sqrt b) ^ 2 + (Real.sqrt c) ^ 2 + 4 * Real.sqrt b * Real.sqrt c := by ring
    rw [h1, Real.sq_sqrt hb, Real.sq_sqrt hc]
    have hnn : 0 ≤ 4 * Real.sqrt b * Real.sqrt c := by positivity
    linarith
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq ha, Real.sqrt_sq (by positivity)] at hrt

/-- Subadditivity of `x ↦ x^(1/2)` on nonnegative reals: `(x + y)^(1/2) ≤ x^(1/2) + y^(1/2)`. -/
lemma rpow_half_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hsq : x + y ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    have h1 : (Real.sqrt x + Real.sqrt y) ^ 2 = (Real.sqrt x) ^ 2 + (Real.sqrt y) ^ 2 + 2 * Real.sqrt x * Real.sqrt y := by ring
    rw [h1, Real.sq_sqrt hx, Real.sq_sqrt hy]
    have hnn : 0 ≤ 2 * Real.sqrt x * Real.sqrt y := by positivity
    linarith
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity)] at hrt

/-- Unrolling the quadratic iteration `T_{j-1}² ≤ 4 T_j + E_j` for `j = 0, …, k`. -/
theorem iter_T_bound :
    ∀ (k : ℕ) (T_init : ℝ) (T E : ℕ → ℝ),
      0 ≤ T_init → (∀ j ≤ k, 0 ≤ T j) → (∀ j ≤ k, 0 ≤ E j) →
      T_init ^ 2 ≤ 4 * T 0 + E 0 →
      (∀ j < k, (T j) ^ 2 ≤ 4 * T (j + 1) + E (j + 1)) →
      T_init ≤ (2 : ℝ) ^ (2 - (2 : ℝ) ^ (-(k : ℤ))) * (T k) ^ ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) +
        ∑ j ∈ Finset.range (k + 1),
          (2 : ℝ) ^ (2 - (2 : ℝ) ^ (1 - (j : ℤ))) * (E j) ^ ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) := by
  intro k
  induction k with
  | zero =>
    intro T_init T E hTi hT hE h0 _
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Int.ofNat_zero, neg_zero,
      zpow_zero, sub_zero, zpow_one, sub_self, Real.rpow_zero, one_mul]
    have hstep := sqrt_step hTi (hT 0 le_rfl) (hE 0 le_rfl) h0
    have h2 : (2 : ℝ) ^ (2 - (1 : ℝ)) = 2 := by norm_num
    have hhalf : (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) = 1 / 2 := by norm_num
    rw [h2, hhalf]
    exact hstep
  | succ m ih =>
    intro T_init T E hTi hT hE h0 hrec
    have hih := ih (T 0) (fun j => T (j + 1)) (fun j => E (j + 1))
      (hT 0 (Nat.zero_le _))
      (fun j hj => hT (j + 1) (by omega))
      (fun j hj => hE (j + 1) (by omega))
      (hrec 0 (by omega))
      (fun j hj => hrec (j + 1) (by omega))
    have hstep0 := sqrt_step hTi (hT 0 (Nat.zero_le _)) (hE 0 (Nat.zero_le _)) h0
    have hrpow_sum : ∀ (S : Finset ℕ) (f : ℕ → ℝ), (∀ i ∈ S, 0 ≤ f i) →
        (∑ i ∈ S, f i) ^ (1 / 2 : ℝ) ≤ ∑ i ∈ S, (f i) ^ (1 / 2 : ℝ) := by
      intro S f
      classical
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ihs =>
        intro hf
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
        have hfs : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        exact (rpow_half_add_le hfa hfs).trans
          (add_le_add le_rfl (ihs (fun i hi => hf i (Finset.mem_insert_of_mem hi))))
    have hT0_half : (T 0) ^ (1 / 2 : ℝ) ≤
        ((2 : ℝ) ^ (2 - (2 : ℝ) ^ (-(m : ℤ))) * (T (m + 1)) ^ ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)))) ^ (1 / 2 : ℝ) +
        ∑ j ∈ Finset.range (m + 1),
          ((2 : ℝ) ^ (2 - (2 : ℝ) ^ (1 - (j : ℤ))) * (E (j + 1)) ^ ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)))) ^ (1 / 2 : ℝ) := by
      have h1 : (T 0) ^ (1 / 2 : ℝ) ≤
          ((2 : ℝ) ^ (2 - (2 : ℝ) ^ (-(m : ℤ))) * (T (m + 1)) ^ ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) +
            ∑ j ∈ Finset.range (m + 1),
              (2 : ℝ) ^ (2 - (2 : ℝ) ^ (1 - (j : ℤ))) * (E (j + 1)) ^ ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)))) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (hT 0 (Nat.zero_le _)) hih (by norm_num)
      have hnnA : 0 ≤ (2 : ℝ) ^ (2 - (2 : ℝ) ^ (-(m : ℤ))) * (T (m + 1)) ^ ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (hT (m + 1) le_rfl) _)
      have hnnB : ∀ j ∈ Finset.range (m + 1),
          0 ≤ (2 : ℝ) ^ (2 - (2 : ℝ) ^ (1 - (j : ℤ))) * (E (j + 1)) ^ ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) := by
        intro j hj
        have hj' : j + 1 ≤ m + 1 := by have := Finset.mem_range.mp hj; omega
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (hE (j + 1) hj') _)
      refine h1.trans ((rpow_half_add_le hnnA (Finset.sum_nonneg hnnB)).trans ?_)
      exact add_le_add le_rfl (hrpow_sum _ _ hnnB)
    have hsimp_term : ∀ (e : ℤ) (n : ℕ) (x : ℝ), 0 ≤ x →
        2 * ((2 : ℝ) ^ (2 - (2 : ℝ) ^ e) * x ^ ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))) ^ (1 / 2 : ℝ) =
        (2 : ℝ) ^ (2 - (2 : ℝ) ^ (e - 1)) * x ^ ((2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))) := by
      intro e n x hx
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx _),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hx, ← mul_assoc]
      congr 1
      · have hpow : (2 : ℝ) ^ (e - 1) = (2 : ℝ) ^ e * (1 / 2 : ℝ) := by
          rw [show e - 1 = e + (-1 : ℤ) by omega,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, one_div]
        calc (2 : ℝ) * (2 : ℝ) ^ ((2 - (2 : ℝ) ^ e) * (1 / 2 : ℝ))
            = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((2 - (2 : ℝ) ^ e) * (1 / 2 : ℝ)) := by norm_num
          _ = (2 : ℝ) ^ (1 + (2 - (2 : ℝ) ^ e) * (1 / 2 : ℝ)) :=
              (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
          _ = (2 : ℝ) ^ (2 - (2 : ℝ) ^ (e - 1)) := by rw [hpow]; ring_nf
      · congr 1
        rw [show -((n + 2 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) + (-1 : ℤ) by omega,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, one_div]
    have hsum_shift :
        (∑ j ∈ Finset.range (m + 2),
          (2 : ℝ) ^ (2 - (2 : ℝ) ^ (1 - (j : ℤ))) * (E j) ^ ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)))) =
        (E 0) ^ (1 / 2 : ℝ) +
          ∑ j ∈ Finset.range (m + 1),
            (2 : ℝ) ^ (2 - (2 : ℝ) ^ (1 - ((j + 1 : ℕ) : ℤ))) * (E (j + 1)) ^ ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ))) := by
      rw [Finset.sum_range_succ']
      have h0term : (2 : ℝ) ^ (2 - (2 : ℝ) ^ (1 - ((0 : ℕ) : ℤ))) * (E 0) ^ ((2 : ℝ) ^ (-((0 + 1 : ℕ) : ℤ))) =
          (E 0) ^ (1 / 2 : ℝ) := by norm_num
      rw [h0term]; ring
    rw [hsum_shift]
    have h2T0 : 2 * (T 0) ^ (1 / 2 : ℝ) ≤
        (2 : ℝ) ^ (2 - (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) * (T (m + 1)) ^ ((2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ))) +
        ∑ j ∈ Finset.range (m + 1),
          (2 : ℝ) ^ (2 - (2 : ℝ) ^ (1 - ((j + 1 : ℕ) : ℤ))) * (E (j + 1)) ^ ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ))) := by
      have hmul := mul_le_mul_of_nonneg_left hT0_half (by norm_num : (0 : ℝ) ≤ 2)
      rw [mul_add, Finset.mul_sum] at hmul
      have hTterm := hsimp_term (-(m : ℤ)) m (T (m + 1)) (hT (m + 1) le_rfl)
      rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by omega] at hTterm
      rw [hTterm] at hmul
      refine hmul.trans (add_le_add le_rfl ?_)
      apply Finset.sum_le_sum; intro j hj
      have hj' : j ≤ m := by have := Finset.mem_range.mp hj; omega
      have hEterm := hsimp_term (1 - (j : ℤ)) j (E (j + 1)) (hE (j + 1) (by omega))
      rw [show (1 - (j : ℤ)) - 1 = 1 - ((j + 1 : ℕ) : ℤ) by omega] at hEterm
      rw [hEterm]
    linarith

/-- Simplified corollary: the prefactors `2^{2 - 2^{-k}}` and `2^{2 - 2^{1-j}}` are always `≤ 4`. -/
lemma iter_T_bound_four {k : ℕ} {T_init : ℝ} {T E : ℕ → ℝ}
    (hTi : 0 ≤ T_init) (hT : ∀ j ≤ k, 0 ≤ T j) (hE : ∀ j ≤ k, 0 ≤ E j)
    (h0 : T_init ^ 2 ≤ 4 * T 0 + E 0)
    (hrec : ∀ j < k, (T j) ^ 2 ≤ 4 * T (j + 1) + E (j + 1)) :
    T_init ≤ 4 * (T k) ^ ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) +
      4 * ∑ j ∈ Finset.range (k + 1), (E j) ^ ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) := by
  have h := iter_T_bound k T_init T E hTi hT hE h0 hrec
  have hle4 : ∀ e : ℤ, (2 : ℝ) ^ (2 - (2 : ℝ) ^ e) ≤ 4 := by
    intro e
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ e := by positivity
    calc (2 : ℝ) ^ (2 - (2 : ℝ) ^ e)
        ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := by norm_num
  refine h.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (hle4 _) (Real.rpow_nonneg (hT k le_rfl) _)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hj' : j ≤ k := by have := Finset.mem_range.mp hj; omega
    exact mul_le_mul_of_nonneg_right (hle4 _) (Real.rpow_nonneg (hE j hj') _)

/-! ## Axiom audit -/

#print axioms trunc_diff_inf
#print axioms trunc_diff_fin
#print axioms periodic_ap_sum_le
#print axioms single_odd_layer_count
#print axioms avg_pow_pairingK
#print axioms iter_T_bound_four

end DigitSums.D2Gem3aLargeTools
