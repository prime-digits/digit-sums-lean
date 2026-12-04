import Mathlib
import DigitSums.D2Gem3aCore

/-!
# Paper D2, Section `sec:gem3a-level` — Shifted `L¹` Norm Bounds (L014 Follow-Up)

Formalizes **Lemma `lem:gem3a-anorm` (b)–(d)** (`anorm_one_le`, `anorm_bit_le`,
`anorm_digitSum_le`, `anorm_exp_digitSum_le`) of `two_summands_elementary.tex` §`sec:gem3a-level`:
For `B₀ ≥ 2` and `ψ ∈ [0, 1)`,
- `‖1‖_ψ ≤ B₀ + 2`,
- `‖n_i‖_0 ≤ B₀ + 2` for `i < B₀`, hence `‖s‖_0 ≤ B₀ (B₀ + 2) ≤ 2 B₀²`,
- `‖e(β s(·))‖_ψ ≤ (B₀ + 2) exp(4 π |β| B₀²)`.

All theorems are proved unconditionally with standard Mathlib axioms only.
-/

namespace DigitSums.D2Gem3aAnorm

open scoped BigOperators
open Complex Real Finset DigitSums.D2Gem3aCore

/-- Dyadic-block bound for harmonic numbers: `∑_{k = 1}^{2^m - 1} (1 / k) ≤ m`. -/
private lemma ee_nat_real (n : ℕ) : ee (n : ℝ) = 1 := by
  unfold ee
  have h : 2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_nat_mul_two_pi_mul_I]

lemma harmonic_two_pow_le (m : ℕ) :
    (∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ m), ((k : ℝ))⁻¹) ≤ (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Ico (1 : ℕ) (2 ^ (m + 1)) =
        Finset.Ico (1 : ℕ) (2 ^ m) ∪ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hdisj : Disjoint (Finset.Ico (1 : ℕ) (2 ^ m)) (Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      rw [Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : (∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), ((k : ℝ))⁻¹) ≤ 1 := by
      calc (∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), ((k : ℝ))⁻¹)
          ≤ ∑ _k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (((2 ^ m : ℕ) : ℝ))⁻¹ := by
            apply Finset.sum_le_sum; intro k hk
            have hge : 2 ^ m ≤ k := (Finset.mem_Ico.mp hk).1
            exact inv_anti₀ (by positivity) (by exact_mod_cast hge)
        _ = ((2 ^ (m + 1) - 2 ^ m : ℕ) : ℝ) * (((2 ^ m : ℕ) : ℝ))⁻¹ := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ = 1 := by
            have hsub : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by rw [pow_succ']; omega
            rw [hsub, mul_inv_cancel₀ (by positivity)]
    push_cast; linarith

/-- Jordan's inequality on `(0, 1)`: `sin(π t) ≥ 2 min(t, 1 - t)`. -/
lemma sin_pi_ge_two_min {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2 * min t (1 - t) ≤ Real.sin (Real.pi * t) := by
  by_cases hhalf : t ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    have hj := Real.mul_le_sin (x := Real.pi * t) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hsimp : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp [Real.pi_pos.ne']
    rwa [hsimp] at hj
  · rw [min_eq_right (by linarith)]
    have h1 : Real.sin (Real.pi * t) = Real.sin (Real.pi * (1 - t)) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [h1]
    have hj := Real.mul_le_sin (x := Real.pi * (1 - t)) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hsimp : 2 / Real.pi * (Real.pi * (1 - t)) = 2 * (1 - t) := by field_simp [Real.pi_pos.ne']
    rwa [hsimp] at hj

/-- Norm of geometric sum `∑_{x < N} e(x t)` is at most `1 / sin(π t)` for `0 < t < 1`. -/
lemma norm_geom_sum_ee_le (N : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ‖∑ x ∈ Finset.range N, ee ((x : ℝ) * t)‖ ≤ (Real.sin (Real.pi * t))⁻¹ := by
  have hsin_pos : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hpow : ∀ x : ℕ, ee ((x : ℝ) * t) = (ee t) ^ x := by
    intro x; unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hpow]
  have hne1 : ee t ≠ 1 := by
    intro h1
    unfold ee at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hcast : (t : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ hpi
      calc 2 * Real.pi * Complex.I * (t : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = 2 * Real.pi * Complex.I * (k : ℂ) := mul_comm _ _
    have hR : t = (k : ℝ) := by exact_mod_cast hcast
    have h1' : (0 : ℤ) < k := by exact_mod_cast (hR ▸ ht0)
    have h2' : k < 1 := by exact_mod_cast (hR ▸ ht1)
    omega
  rw [geom_sum_eq hne1, norm_div]
  have hnum : ‖ee t ^ N - 1‖ ≤ 2 := by
    calc ‖ee t ^ N - 1‖ ≤ ‖ee t ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_ee, one_pow, norm_one]; norm_num
  have hden : ‖ee t - 1‖ = 2 * Real.sin (Real.pi * t) := by
    have hfac : ee t - 1 = Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
        (2 * Complex.I * (Real.sin (Real.pi * t) : ℂ)) := by
      unfold ee
      have h1 : Real.pi * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : 2 * Real.pi * Complex.I * (t : ℂ) =
          Real.pi * Complex.I * (t : ℂ) + Real.pi * Complex.I * (t : ℂ) := by ring
      have h3 : (1 : ℂ) = Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
          Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      conv_lhs => rw [h2, Complex.exp_add, h3]
      rw [← mul_sub, h1, Complex.exp_mul_I,
        show -(((Real.pi * t : ℝ) : ℂ) * Complex.I) = ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I]
      push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
    rw [hfac, norm_mul, norm_mul, norm_mul]
    have hunit : ‖Complex.exp (Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
      rw [show Real.pi * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hsin_pos]
  rw [hden, div_le_iff₀ (by positivity)]
  calc ‖ee t ^ N - 1‖ ≤ 2 := hnum
    _ = (Real.sin (Real.pi * t))⁻¹ * (2 * Real.sin (Real.pi * t)) := by field_simp [hsin_pos.ne']

/-- **D2 Lemma `lem:gem3a-anorm` (b)**: For `B₀ ≥ 2` and `ψ ∈ [0, 1)`, `‖1‖_ψ ≤ B₀ + 2`. -/
theorem anorm_one_le {B₀ : ℕ} (hB₀ : 2 ≤ B₀) {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < 1) :
    anorm B₀ ψ (fun _ => 1) ≤ (B₀ : ℝ) + 2 := by
  unfold anorm
  set N₀ : ℕ := 2 ^ B₀
  have hN₀_ge4 : 4 ≤ N₀ := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ B₀ := Nat.pow_le_pow_right (by norm_num) hB₀
  have hN₀_pos : (0 : ℝ) < N₀ := by positivity
  have htriv : ∀ c : ℕ,
      ‖((2 : ℂ) ^ B₀)⁻¹ * ∑ x ∈ Finset.range N₀, (1 : ℂ) *
        ee ((x : ℝ) * ((c : ℝ) + ψ) / (2 : ℝ) ^ B₀)‖ ≤ 1 := by
    intro c
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
    calc ((2 : ℝ) ^ B₀)⁻¹ * ‖∑ x ∈ Finset.range N₀, (1 : ℂ) *
            ee ((x : ℝ) * ((c : ℝ) + ψ) / (2 : ℝ) ^ B₀)‖
        ≤ ((2 : ℝ) ^ B₀)⁻¹ * ∑ x ∈ Finset.range N₀,
            ‖(1 : ℂ) * ee ((x : ℝ) * ((c : ℝ) + ψ) / (2 : ℝ) ^ B₀)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ((2 : ℝ) ^ B₀)⁻¹ * (2 : ℝ) ^ B₀ := by
          simp_rw [one_mul, norm_ee]; simp [N₀]
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hsplit : Finset.range N₀ = insert 0 (insert (N₀ - 1) (Finset.Ico 1 (N₀ - 1))) := by
    ext c; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hnot0 : (0 : ℕ) ∉ insert (N₀ - 1) (Finset.Ico 1 (N₀ - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  have hnotN : (N₀ - 1 : ℕ) ∉ Finset.Ico 1 (N₀ - 1) := by
    simp only [Finset.mem_Ico]; omega
  have houter : ∀ g : ℕ → ℝ, (∑ c ∈ Finset.range N₀, g c) = g 0 + (g (N₀ - 1) + ∑ c ∈ Finset.Ico 1 (N₀ - 1), g c) := by
    intro g; rw [hsplit, Finset.sum_insert hnot0, Finset.sum_insert hnotN]
  dsimp only
  rw [show Finset.range (2 ^ B₀) = Finset.range N₀ from rfl]
  rw [houter]
  have hmid :
      (∑ c ∈ Finset.Ico 1 (N₀ - 1),
        ‖((2 : ℂ) ^ B₀)⁻¹ * ∑ x ∈ Finset.range N₀, (1 : ℂ) *
          ee ((x : ℝ) * ((c : ℝ) + ψ) / (2 : ℝ) ^ B₀)‖) ≤ ((B₀ - 1 : ℕ) : ℝ) := by
    have hterm : ∀ c ∈ Finset.Ico 1 (N₀ - 1),
        ‖((2 : ℂ) ^ B₀)⁻¹ * ∑ x ∈ Finset.range N₀, (1 : ℂ) *
          ee ((x : ℝ) * ((c : ℝ) + ψ) / (2 : ℝ) ^ B₀)‖ ≤
        ((2 * (min c (N₀ - 1 - c) : ℕ) : ℝ))⁻¹ := by
      intro c hc
      have hcI := Finset.mem_Ico.mp hc
      set m : ℕ := min c (N₀ - 1 - c)
      set t : ℝ := ((c : ℝ) + ψ) / (N₀ : ℝ)
      have ht0 : 0 < t := by
        simp only [t]; apply div_pos _ hN₀_pos
        have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcI.1
        linarith
      have ht1 : t < 1 := by
        simp only [t]; rw [div_lt_one hN₀_pos]
        have : (c : ℝ) + 1 ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : c + 1 ≤ N₀)
        linarith
      have hgeom := norm_geom_sum_ee_le N₀ ht0 ht1
      have harg : ∀ x : ℕ, (x : ℝ) * ((c : ℝ) + ψ) / (2 : ℝ) ^ B₀ = (x : ℝ) * t := by
        intro x; simp only [t, N₀, Nat.cast_pow, Nat.cast_ofNat]; ring
      simp_rw [one_mul, harg]
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
      have hN₀eq : (2 : ℝ) ^ B₀ = (N₀ : ℝ) := by simp [N₀]
      rw [hN₀eq]
      have hsin_lb : (2 * (m : ℝ)) / (N₀ : ℝ) ≤ Real.sin (Real.pi * t) := by
        have hj := sin_pi_ge_two_min ht0.le ht1.le
        have hmin : (m : ℝ) / (N₀ : ℝ) ≤ min t (1 - t) := by
          apply le_min
          · simp only [t]; apply div_le_div_of_nonneg_right _ hN₀_pos.le
            have hm_le : m ≤ c := min_le_left c (N₀ - 1 - c)
            have : (m : ℝ) ≤ (c : ℝ) := by exact_mod_cast hm_le
            linarith
          · simp only [t]; rw [le_sub_iff_add_le, ← add_div, div_le_one hN₀_pos]
            have hm_le : m ≤ N₀ - 1 - c := min_le_right c (N₀ - 1 - c)
            have hle : (m : ℝ) ≤ ((N₀ - 1 - c : ℕ) : ℝ) := by exact_mod_cast hm_le
            have hcast : ((N₀ - 1 - c : ℕ) : ℝ) = (N₀ : ℝ) - 1 - (c : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
            linarith
        calc (2 * (m : ℝ)) / (N₀ : ℝ)
            = 2 * ((m : ℝ) / (N₀ : ℝ)) := by ring
          _ ≤ 2 * min t (1 - t) := mul_le_mul_of_nonneg_left hmin (by norm_num)
          _ ≤ Real.sin (Real.pi * t) := hj
      have hmpos : (0 : ℝ) < 2 * (m : ℝ) := by
        have hm1 : 1 ≤ m := by omega
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith
      calc (N₀ : ℝ)⁻¹ * ‖∑ x ∈ Finset.range N₀, ee ((x : ℝ) * t)‖
          ≤ (N₀ : ℝ)⁻¹ * (Real.sin (Real.pi * t))⁻¹ :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ ≤ (N₀ : ℝ)⁻¹ * ((2 * (m : ℝ)) / (N₀ : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsin_lb) (by positivity)
        _ = (2 * (m : ℝ))⁻¹ := by
            field_simp [hN₀_pos.ne', hmpos.ne']
    set H : ℕ := 2 ^ (B₀ - 1)
    have h2H : 2 * H = N₀ := by simp only [H, N₀, ← pow_succ']; congr 1; omega
    have hpart : Finset.Ico 1 (N₀ - 1) = Finset.Ico 1 H ∪ Finset.Ico H (N₀ - 1) := by
      ext c; simp only [Finset.mem_Ico, Finset.mem_union]
      have hH2 : 2 ≤ H := by
        have : 1 ≤ B₀ - 1 := by omega
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (B₀ - 1) := Nat.pow_le_pow_right (by norm_num) this
      omega
    have hdisj : Disjoint (Finset.Ico 1 H) (Finset.Ico H (N₀ - 1)) := by
      rw [Finset.disjoint_left]; intro c h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
    calc (∑ c ∈ Finset.Ico 1 (N₀ - 1),
            ‖((2 : ℂ) ^ B₀)⁻¹ * ∑ x ∈ Finset.range N₀, (1 : ℂ) *
              ee ((x : ℝ) * ((c : ℝ) + ψ) / (2 : ℝ) ^ B₀)‖)
        ≤ ∑ c ∈ Finset.Ico 1 (N₀ - 1), ((2 * (min c (N₀ - 1 - c) : ℕ) : ℝ))⁻¹ :=
          Finset.sum_le_sum hterm
      _ = (∑ c ∈ Finset.Ico 1 H, ((2 * (min c (N₀ - 1 - c) : ℕ) : ℝ))⁻¹) +
          (∑ c ∈ Finset.Ico H (N₀ - 1), ((2 * (min c (N₀ - 1 - c) : ℕ) : ℝ))⁻¹) := by
          rw [hpart, Finset.sum_union hdisj]
      _ ≤ (1 / 2 : ℝ) * (∑ k ∈ Finset.Ico 1 H, ((k : ℝ))⁻¹) +
          (1 / 2 : ℝ) * (∑ k ∈ Finset.Ico 1 H, ((k : ℝ))⁻¹) := by
          apply add_le_add
          · rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro c hc
            have hcI := Finset.mem_Ico.mp hc
            have hmin_eq : min c (N₀ - 1 - c) = c := min_eq_left (by omega)
            rw [hmin_eq, mul_inv]; ring_nf; rfl
          · rw [Finset.mul_sum]
            have hbij :
                (∑ c ∈ Finset.Ico H (N₀ - 1), ((2 * (min c (N₀ - 1 - c) : ℕ) : ℝ))⁻¹) =
                ∑ k ∈ Finset.Ico 1 H, (1 / 2 : ℝ) * ((k : ℝ))⁻¹ := by
              refine Finset.sum_bij (fun c _ => N₀ - 1 - c) ?_ ?_ ?_ ?_
              · intro c hc; rw [Finset.mem_Ico] at hc ⊢; omega
              · intro c₁ hc₁ c₂ hc₂ heq; rw [Finset.mem_Ico] at hc₁ hc₂; omega
              · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨N₀ - 1 - k, Finset.mem_Ico.mpr (by omega), by omega⟩
              · intro c hc
                have hcI := Finset.mem_Ico.mp hc
                have hmin_eq : min c (N₀ - 1 - c) = N₀ - 1 - c := min_eq_right (by omega)
                rw [hmin_eq, mul_inv]; ring
            exact hbij.le
      _ = ∑ k ∈ Finset.Ico 1 H, ((k : ℝ))⁻¹ := by ring
      _ ≤ ((B₀ - 1 : ℕ) : ℝ) := harmonic_two_pow_le (B₀ - 1)
  have hB₀_sub : ((B₀ - 1 : ℕ) : ℝ) = (B₀ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have h0 := htriv 0
  have hN := htriv (N₀ - 1)
  have htot := add_le_add h0 (add_le_add hN hmid)
  exact htot.trans (by linarith)

/-- Binary digit `n_i(x) = (x / 2^i) % 2`. -/
def bitAt (i x : ℕ) : ℕ := (x / 2 ^ i) % 2

set_option maxHeartbeats 400000 in
/-- **D2 Lemma `lem:gem3a-anorm` (c) (single bit)**:
For `B₀ ≥ 2` and `i < B₀`, `‖n_i‖_0 ≤ B₀ + 2`. -/
theorem anorm_bit_le {B₀ i : ℕ} (hB₀ : 2 ≤ B₀) (hi : i < B₀) :
    anorm B₀ 0 (fun x => (bitAt i x : ℂ)) ≤ (B₀ : ℝ) + 2 := by
  set N₀ : ℕ := 2 ^ B₀
  have hN₀_pos : 0 < N₀ := by positivity
  let χ : ℕ → ℂ := fun x => if bitAt i x = 0 then 1 else -1
  have hbit_eq : ∀ x : ℕ, (bitAt i x : ℂ) = (1 / 2 : ℂ) - (1 / 2 : ℂ) * χ x := by
    intro x; unfold χ bitAt
    have hlt : (x / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    interval_cases (x / 2 ^ i) % 2 <;> norm_num
  have hχ_prod : ∀ (L : ℕ) (i₀ : ℕ) (t : ℝ),
      (∑ x ∈ Finset.range (2 ^ L),
        (if bitAt i₀ x = 0 then (1 : ℂ) else -1) * ee ((x : ℝ) * t)) =
      ∏ l ∈ Finset.range L, (1 + (if l = i₀ then (-1 : ℂ) else 1) * ee ((2 : ℝ) ^ l * t)) := by
    intro L
    induction L with
    | zero => intro i₀ t; simp [bitAt, ee_zero]
    | succ m ih =>
      intro i₀ t
      rw [pow_succ', Finset.prod_range_succ']
      have hsplit :
          (∑ x ∈ Finset.range (2 * 2 ^ m),
            (if bitAt i₀ x = 0 then (1 : ℂ) else -1) * ee ((x : ℝ) * t)) =
          (∑ y ∈ Finset.range (2 ^ m),
            (if bitAt i₀ (2 * y) = 0 then (1 : ℂ) else -1) * ee (((2 * y : ℕ) : ℝ) * t)) +
          (∑ y ∈ Finset.range (2 ^ m),
            (if bitAt i₀ (2 * y + 1) = 0 then (1 : ℂ) else -1) * ee (((2 * y + 1 : ℕ) : ℝ) * t)) := by
        have hbi :
            (∑ x ∈ Finset.range (2 * 2 ^ m),
              (if bitAt i₀ x = 0 then (1 : ℂ) else -1) * ee ((x : ℝ) * t)) =
            ∑ p ∈ Finset.range (2 ^ m) ×ˢ Finset.range 2,
              (if bitAt i₀ (2 * p.1 + p.2) = 0 then (1 : ℂ) else -1) *
                ee (((2 * p.1 + p.2 : ℕ) : ℝ) * t) := by
          refine Finset.sum_bij (fun x _ => (x / 2, x % 2)) ?_ ?_ ?_ ?_
          · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
          · intro a _ b _ hab; have := congrArg Prod.fst hab; have := congrArg Prod.snd hab; omega
          · intro ⟨y, r⟩ hm; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hm
            refine ⟨2 * y + r, Finset.mem_range.mpr (by omega), ?_⟩; ext <;> dsimp only <;> omega
          · intro x _; rw [Nat.div_add_mod x 2]
        rw [hbi, Finset.sum_product, Finset.sum_comm, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        simp only [add_zero]
      rw [hsplit]
      cases i₀ with
      | zero =>
        have h0e : ∀ y : ℕ, bitAt 0 (2 * y) = 0 := by intro y; unfold bitAt; simp
        have h0o : ∀ y : ℕ, bitAt 0 (2 * y + 1) = 1 := by intro y; unfold bitAt; simp
        simp_rw [h0e, h0o]
        simp only [ite_true, one_ne_zero, ite_false, one_mul, neg_one_mul]
        have hodd_fac :
            (∑ y ∈ Finset.range (2 ^ m), -ee (((2 * y + 1 : ℕ) : ℝ) * t)) =
            -(ee t * ∑ y ∈ Finset.range (2 ^ m), ee (((2 * y : ℕ) : ℝ) * t)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro y _
          rw [← ee_add]; congr 2; push_cast; ring
        rw [hodd_fac]
        have hev_prod :
            (∑ y ∈ Finset.range (2 ^ m), ee (((2 * y : ℕ) : ℝ) * t)) =
            ∏ l ∈ Finset.range m, (1 + ee ((2 : ℝ) ^ (l + 1) * t)) := by
          have h := ih m (2 * t)
          have hbit_big : ∀ y ∈ Finset.range (2 ^ m), bitAt m y = 0 := by
            intro y hy; unfold bitAt
            rw [Nat.div_eq_of_lt (Finset.mem_range.mp hy)]
          have hL : (∑ y ∈ Finset.range (2 ^ m),
              (if bitAt m y = 0 then (1 : ℂ) else -1) * ee ((y : ℝ) * (2 * t))) =
              ∑ y ∈ Finset.range (2 ^ m), ee (((2 * y : ℕ) : ℝ) * t) := by
            apply Finset.sum_congr rfl; intro y hy
            rw [hbit_big y hy]; simp only [ite_true, one_mul]; congr 1; push_cast; ring
          have hR : (∏ l ∈ Finset.range m, (1 + (if l = m then (-1 : ℂ) else 1) * ee ((2 : ℝ) ^ l * (2 * t)))) =
              ∏ l ∈ Finset.range m, (1 + ee ((2 : ℝ) ^ (l + 1) * t)) := by
            apply Finset.prod_congr rfl; intro l hl
            have hne : l ≠ m := (Finset.mem_range.mp hl).ne
            rw [if_neg hne, one_mul]; congr 2; rw [pow_succ']; ring
          rw [← hL, h, hR]
        have hR' : (∏ l ∈ Finset.range m, (1 + (if l + 1 = 0 then (-1 : ℂ) else 1) * ee ((2 : ℝ) ^ (l + 1) * t))) =
            ∏ l ∈ Finset.range m, (1 + ee ((2 : ℝ) ^ (l + 1) * t)) := by
          apply Finset.prod_congr rfl; intro l _; simp
        rw [hR', ← hev_prod]; simp [sub_eq_add_neg]; ring
      | succ i' =>
        have hse : ∀ y : ℕ, bitAt (i' + 1) (2 * y) = bitAt i' y := by
          intro y; unfold bitAt
          rw [pow_succ', Nat.mul_div_mul_left _ _ (by norm_num)]
        have hso : ∀ y : ℕ, bitAt (i' + 1) (2 * y + 1) = bitAt i' y := by
          intro y; unfold bitAt
          have hdiv : (2 * y + 1) / 2 ^ (i' + 1) = y / 2 ^ i' := by
            rw [pow_succ', ← Nat.div_div_eq_div_mul, show (2 * y + 1) / 2 = y by omega]
          rw [hdiv]
        simp_rw [hse, hso]
        have hodd_fac :
            (∑ y ∈ Finset.range (2 ^ m),
              (if bitAt i' y = 0 then (1 : ℂ) else -1) * ee (((2 * y + 1 : ℕ) : ℝ) * t)) =
            ee t * ∑ y ∈ Finset.range (2 ^ m),
              (if bitAt i' y = 0 then (1 : ℂ) else -1) * ee (((2 * y : ℕ) : ℝ) * t) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _
          rw [mul_left_comm, ← ee_add]; congr 2; push_cast; ring
        rw [hodd_fac]
        have hev_eq :
            (∑ y ∈ Finset.range (2 ^ m),
              (if bitAt i' y = 0 then (1 : ℂ) else -1) * ee (((2 * y : ℕ) : ℝ) * t)) =
            ∑ y ∈ Finset.range (2 ^ m),
              (if bitAt i' y = 0 then (1 : ℂ) else -1) * ee ((y : ℝ) * (2 * t)) := by
          apply Finset.sum_congr rfl; intro y _; congr 2; push_cast; ring
        set S : ℂ := ∑ y ∈ Finset.range (2 ^ m),
          (if bitAt i' y = 0 then (1 : ℂ) else -1) * ee (((2 * y : ℕ) : ℝ) * t)
        have hS_prod : S = ∏ l ∈ Finset.range m,
            (1 + (if l + 1 = i' + 1 then (-1 : ℂ) else 1) * ee ((2 : ℝ) ^ (l + 1) * t)) := by
          rw [show S = ∑ y ∈ Finset.range (2 ^ m),
            (if bitAt i' y = 0 then (1 : ℂ) else -1) * ee ((y : ℝ) * (2 * t)) from hev_eq,
            ih i' (2 * t)]
          apply Finset.prod_congr rfl; intro l _
          have hne : (l + 1 = i' + 1) ↔ (l = i') := Nat.succ_inj
          simp only [hne, pow_succ']
          congr 2; ring
        have hzero_fac : (1 + (if (0 : ℕ) = i' + 1 then (-1 : ℂ) else 1) * ee ((2 : ℝ) ^ 0 * t)) = 1 + ee t := by
          simp
        rw [hzero_fac, ← hS_prod]; ring
  set P : ℕ := 2 ^ (i + 1)
  set step : ℕ := 2 ^ (B₀ - 1 - i)
  have hPstep : P * step = N₀ := by
    simp only [P, step, N₀, ← pow_add]; congr 1; omega
  have hvanish : ∀ c ∈ Finset.range N₀, c ≠ 0 →
      (¬ ∃ γ : ℕ, γ < P ∧ Odd γ ∧ c = γ * step) →
      (∑ x ∈ Finset.range N₀, χ x * ee ((x : ℝ) * (c : ℝ) / (N₀ : ℝ))) = 0 := by
    intro c hc hc0 hnot
    have hclt : c < N₀ := Finset.mem_range.mp hc
    have harg : ∀ x : ℕ, (x : ℝ) * (c : ℝ) / (N₀ : ℝ) = (x : ℝ) * ((c : ℝ) / (N₀ : ℝ)) := by
      intro x; ring
    simp_rw [harg]
    rw [show (∑ x ∈ Finset.range N₀, χ x * ee ((x : ℝ) * ((c : ℝ) / (N₀ : ℝ)))) =
        ∏ l ∈ Finset.range B₀, (1 + (if l = i then (-1 : ℂ) else 1) *
          ee ((2 : ℝ) ^ l * ((c : ℝ) / (N₀ : ℝ)))) from hχ_prod B₀ i ((c : ℝ) / (N₀ : ℝ))]
    by_cases hdvd : step ∣ c
    · obtain ⟨γ, rfl⟩ := hdvd
      have hγlt : γ < P := by
        have hstep_pos : 0 < step := by positivity
        rw [← hPstep] at hclt; nlinarith
      have hγeven : Even γ := by
        by_contra hne
        have hodd : Odd γ := Nat.not_even_iff_odd.mp hne
        exact hnot ⟨γ, hγlt, hodd, mul_comm step γ⟩
      obtain ⟨u, rfl⟩ := hγeven
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hi)
      rw [if_pos rfl]
      have hpow_eq : (2 : ℝ) ^ i * (((step * (u + u) : ℕ) : ℝ) / (N₀ : ℝ)) = (u : ℝ) := by
        have hN₀R : (N₀ : ℝ) = (2 : ℝ) ^ i * 2 * (step : ℝ) := by
          simp only [N₀, step, Nat.cast_pow, Nat.cast_ofNat]
          rw [← pow_succ, ← pow_add]; congr 1; omega
        rw [hN₀R]; push_cast
        have h1 : (2 : ℝ) ^ i ≠ 0 := by positivity
        have h2 : (step : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2]; ring
      rw [hpow_eq, ee_nat_real u]; ring
    · set v : ℕ := c.factorization 2
      have hv_lt : v < B₀ - 1 - i := by
        by_contra hge
        push Not at hge
        have h1 : step ∣ 2 ^ v := Nat.pow_dvd_pow 2 hge
        exact hdvd (h1.trans (Nat.ordProj_dvd c 2))
      set l : ℕ := B₀ - 1 - v
      have hl_lt : l < B₀ := by omega
      have hl_ne : l ≠ i := by omega
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hl_lt)
      rw [if_neg hl_ne, one_mul]
      set c' : ℕ := c / 2 ^ v
      have hc_eq : c = 2 ^ v * c' := (Nat.mul_div_cancel' (Nat.ordProj_dvd c 2)).symm
      have hc'_odd : Odd c' := by
        rw [← Nat.coprime_two_right]
        exact (Nat.coprime_ordCompl Nat.prime_two hc0).symm
      obtain ⟨m, hm⟩ := hc'_odd
      have harg_half : (2 : ℝ) ^ l * ((c : ℝ) / (N₀ : ℝ)) = (m : ℝ) + (1 / 2 : ℝ) := by
        have hN₀R : (N₀ : ℝ) = 2 * (2 : ℝ) ^ l * (2 : ℝ) ^ v := by
          simp only [N₀, Nat.cast_pow, Nat.cast_ofNat]
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have hcR : (c : ℝ) = (2 : ℝ) ^ v * (2 * (m : ℝ) + 1) := by
          have : c = 2 ^ v * (2 * m + 1) := by rw [hc_eq, hm]
          exact_mod_cast this
        rw [hN₀R, hcR]; push_cast
        have h1 : (2 : ℝ) ^ l ≠ 0 := by positivity
        have h2 : (2 : ℝ) ^ v ≠ 0 := by positivity
        field_simp [h1, h2]
      rw [harg_half, ee_add, ee_nat_real m, one_mul]
      unfold ee
      have hpi : 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
        push_cast; ring
      rw [hpi, Complex.exp_pi_mul_I]; ring
  have hodd_bound : ∀ γ : ℕ, γ < P → Odd γ →
      ‖((2 : ℂ) ^ B₀)⁻¹ * ∑ x ∈ Finset.range N₀, (bitAt i x : ℂ) *
        ee ((x : ℝ) * (((γ * step : ℕ) : ℝ) + 0) / (2 : ℝ) ^ B₀)‖ ≤
      ((P : ℝ) * Real.sin (Real.pi * (γ : ℝ) / (P : ℝ)))⁻¹ := by
    intro γ hγlt hγodd
    have hγne0 : γ ≠ 0 := by rcases hγodd with ⟨u, rfl⟩; omega
    have hc_ne0 : γ * step ≠ 0 := mul_ne_zero hγne0 (by positivity)
    have hclt : γ * step < N₀ := by
      rw [← hPstep]; exact Nat.mul_lt_mul_of_pos_right hγlt (by positivity)
    have hsum1_zero : ∑ x ∈ Finset.range N₀, ee ((x : ℝ) * ((γ * step : ℕ) : ℝ) / (N₀ : ℝ)) = 0 := by
      have h := char_orthogonality_mod N₀ hN₀_pos (γ * step) 0
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hclt, if_neg hc_ne0] at h
      have h0 : ∑ x ∈ Finset.range N₀, ee ((x : ℝ) * (((γ * step : ℕ) : ℝ) - (0 : ℝ)) / (N₀ : ℝ)) = 0 := by
        have hN₀C : ((N₀ : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hN₀_pos.ne')
        exact (mul_eq_zero.mp h).resolve_left hN₀C
      simpa using h0
    have hsum_bit :
        (∑ x ∈ Finset.range N₀, (bitAt i x : ℂ) * ee ((x : ℝ) * (((γ * step : ℕ) : ℝ) + 0) / (2 : ℝ) ^ B₀)) =
        -(1 / 2 : ℂ) * ∑ x ∈ Finset.range N₀, χ x * ee ((x : ℝ) * ((γ : ℝ) / (P : ℝ))) := by
      have harg : ∀ x : ℕ, (x : ℝ) * (((γ * step : ℕ) : ℝ) + 0) / (2 : ℝ) ^ B₀ =
          (x : ℝ) * ((γ : ℝ) / (P : ℝ)) := by
        intro x
        have hN₀R : (2 : ℝ) ^ B₀ = (P : ℝ) * (step : ℝ) := by
          have : 2 ^ B₀ = P * step := hPstep.symm
          exact_mod_cast this
        rw [add_zero, hN₀R]; push_cast
        have hstepR : (step : ℝ) ≠ 0 := by positivity
        field_simp [hstepR]
      have harg2 : ∀ x : ℕ, (x : ℝ) * ((γ * step : ℕ) : ℝ) / (N₀ : ℝ) =
          (x : ℝ) * ((γ : ℝ) / (P : ℝ)) := by
        intro x
        have hN₀R : (N₀ : ℝ) = (P : ℝ) * (step : ℝ) := by exact_mod_cast hPstep.symm
        rw [hN₀R]; push_cast
        have hstepR : (step : ℝ) ≠ 0 := by positivity
        field_simp [hstepR]
      simp_rw [harg2] at hsum1_zero
      simp_rw [harg, hbit_eq, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hsum1_zero]; ring
    rw [hsum_bit]
    have hprod_eval :
        (∑ x ∈ Finset.range N₀, χ x * ee ((x : ℝ) * ((γ : ℝ) / (P : ℝ)))) =
        (2 : ℂ) * (step : ℂ) * ∑ y ∈ Finset.range (2 ^ i), ee ((y : ℝ) * ((γ : ℝ) / (P : ℝ))) := by
      rw [show (∑ x ∈ Finset.range N₀, χ x * ee ((x : ℝ) * ((γ : ℝ) / (P : ℝ)))) =
          ∏ l ∈ Finset.range B₀, (1 + (if l = i then (-1 : ℂ) else 1) *
            ee ((2 : ℝ) ^ l * ((γ : ℝ) / (P : ℝ)))) from hχ_prod B₀ i ((γ : ℝ) / (P : ℝ))]
      have hsplit1 : Finset.range B₀ = Finset.range i ∪ insert i (Finset.Ico (i + 1) B₀) := by
        ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]; omega
      have hdisj1 : Disjoint (Finset.range i) (insert i (Finset.Ico (i + 1) B₀)) := by
        rw [Finset.disjoint_left]; intro l h1 h2
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit1, Finset.prod_union hdisj1, Finset.prod_insert (by simp)]
      have hhi : (∏ l ∈ Finset.Ico (i + 1) B₀,
          (1 + (if l = i then (-1 : ℂ) else 1) * ee ((2 : ℝ) ^ l * ((γ : ℝ) / (P : ℝ))))) =
          (step : ℂ) := by
        have hterm : ∀ l ∈ Finset.Ico (i + 1) B₀,
            (1 + (if l = i then (-1 : ℂ) else 1) * ee ((2 : ℝ) ^ l * ((γ : ℝ) / (P : ℝ)))) = 2 := by
          intro l hl
          have hlI := Finset.mem_Ico.mp hl
          rw [if_neg (by omega), one_mul]
          have hint : (2 : ℝ) ^ l * ((γ : ℝ) / (P : ℝ)) = ((2 ^ (l - (i + 1)) * γ : ℕ) : ℝ) := by
            have hpow : (2 : ℝ) ^ l = (2 : ℝ) ^ (l - (i + 1)) * (P : ℝ) := by
              simp only [P, Nat.cast_pow, Nat.cast_ofNat]; rw [← pow_add]; congr 1; omega
            rw [hpow]; push_cast
            have hPR : (P : ℝ) ≠ 0 := by positivity
            field_simp [hPR]
          rw [hint, ee_nat_real]; norm_num
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Ico,
          show B₀ - (i + 1) = B₀ - 1 - i by omega]
        simp only [step, Nat.cast_pow, Nat.cast_ofNat]
      have hmid_fac : (1 + (if i = i then (-1 : ℂ) else 1) *
          ee ((2 : ℝ) ^ i * ((γ : ℝ) / (P : ℝ)))) = 2 := by
        rw [if_pos rfl]
        obtain ⟨u, rfl⟩ := hγodd
        have hhalf : (2 : ℝ) ^ i * (((2 * u + 1 : ℕ) : ℝ) / (P : ℝ)) = (u : ℝ) + (1 / 2 : ℝ) := by
          have hPR : (P : ℝ) = 2 * (2 : ℝ) ^ i := by
            simp only [P, pow_succ', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [hPR]; push_cast
          have h1 : (2 : ℝ) ^ i ≠ 0 := by positivity
          field_simp [h1]
        rw [hhalf, ee_add, ee_nat_real u, one_mul]
        unfold ee
        rw [show 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by push_cast; ring,
          Complex.exp_pi_mul_I]; ring
      have hlo : (∏ l ∈ Finset.range i,
          (1 + (if l = i then (-1 : ℂ) else 1) * ee ((2 : ℝ) ^ l * ((γ : ℝ) / (P : ℝ))))) =
          ∑ y ∈ Finset.range (2 ^ i), ee ((y : ℝ) * ((γ : ℝ) / (P : ℝ))) := by
        have hSL := SL_eq_prod i 0 ((γ : ℝ) / (P : ℝ))
        unfold SL at hSL
        simp only [zero_mul, zero_add] at hSL
        simp_rw [mul_comm ((γ : ℝ) / (P : ℝ))] at hSL
        refine (Finset.prod_congr rfl fun l hl => ?_).trans hSL.symm
        rw [if_neg (Finset.mem_range.mp hl).ne, one_mul]; push_cast; rfl
      rw [hlo, hmid_fac, hhi]; ring
    rw [hprod_eval]
    simp only [norm_mul, norm_inv, norm_pow, norm_neg, norm_div, norm_one,
      Complex.norm_ofNat, Complex.norm_natCast]
    have hgeom := norm_geom_sum_ee_le (2 ^ i)
      (by positivity : (0 : ℝ) < (γ : ℝ) / (P : ℝ))
      ((div_lt_one (by positivity)).mpr (by exact_mod_cast hγlt))
    have hN₀R : (2 : ℝ) ^ B₀ = (P : ℝ) * (step : ℝ) := by
      have : 2 ^ B₀ = P * step := hPstep.symm
      exact_mod_cast this
    rw [show Real.pi * ((γ : ℝ) / (P : ℝ)) = Real.pi * (γ : ℝ) / (P : ℝ) by ring] at hgeom
    rw [hN₀R]
    have hPpos : (0 : ℝ) < P := by positivity
    have hsteppos : (0 : ℝ) < step := by positivity
    have hcoeff : ((P : ℝ) * (step : ℝ))⁻¹ * (1 / 2 * (2 * (step : ℝ))) = (P : ℝ)⁻¹ := by
      field_simp [hPpos.ne', hsteppos.ne']
    calc ((P : ℝ) * (step : ℝ))⁻¹ * (1 / 2 * (2 * (step : ℝ) *
            ‖∑ y ∈ Finset.range (2 ^ i), ee ((y : ℝ) * ((γ : ℝ) / (P : ℝ)))‖))
        = ((P : ℝ) * (step : ℝ))⁻¹ * (1 / 2 * (2 * (step : ℝ))) *
            ‖∑ y ∈ Finset.range (2 ^ i), ee ((y : ℝ) * ((γ : ℝ) / (P : ℝ)))‖ := by ring
      _ = (P : ℝ)⁻¹ * ‖∑ y ∈ Finset.range (2 ^ i), ee ((y : ℝ) * ((γ : ℝ) / (P : ℝ)))‖ := by
            rw [hcoeff]
      _ ≤ (P : ℝ)⁻¹ * (Real.sin (Real.pi * (γ : ℝ) / (P : ℝ)))⁻¹ :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = ((P : ℝ) * Real.sin (Real.pi * (γ : ℝ) / (P : ℝ)))⁻¹ := by rw [mul_inv]
  unfold anorm
  have houter0 : ∀ g : ℕ → ℝ, (∑ c ∈ Finset.range N₀, g c) = g 0 + ∑ c ∈ (Finset.range N₀).erase 0, g c := by
    intro g; exact (Finset.add_sum_erase (Finset.range N₀) g (Finset.mem_range.mpr hN₀_pos)).symm
  change (∑ c ∈ Finset.range N₀, ‖((2 : ℂ) ^ B₀)⁻¹ * ∑ x ∈ Finset.range N₀, (bitAt i x : ℂ) *
    ee ((x : ℝ) * ((c : ℝ) + 0) / (2 : ℝ) ^ B₀)‖) ≤ (B₀ : ℝ) + 2
  rw [houter0]
  have hc0_le :
      ‖((2 : ℂ) ^ B₀)⁻¹ * ∑ x ∈ Finset.range N₀, (bitAt i x : ℂ) *
        ee ((x : ℝ) * ((0 : ℕ) + 0) / (2 : ℝ) ^ B₀)‖ ≤ 1 := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
    calc ((2 : ℝ) ^ B₀)⁻¹ * ‖∑ x ∈ Finset.range N₀, (bitAt i x : ℂ) *
            ee ((x : ℝ) * ((0 : ℕ) + 0) / (2 : ℝ) ^ B₀)‖
        ≤ ((2 : ℝ) ^ B₀)⁻¹ * ∑ x ∈ Finset.range N₀,
            ‖(bitAt i x : ℂ) * ee ((x : ℝ) * ((0 : ℕ) + 0) / (2 : ℝ) ^ B₀)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ((2 : ℝ) ^ B₀)⁻¹ * ∑ _x ∈ Finset.range N₀, (1 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro x _
          rw [norm_mul, norm_ee, mul_one, Complex.norm_natCast]
          have : bitAt i x ≤ 1 := by unfold bitAt; omega
          exact_mod_cast this
      _ = 1 := by simp [N₀, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ B₀ ≠ 0)]
  let oddSet : Finset ℕ := (Finset.range P).filter Odd
  have hsum_er :
      (∑ c ∈ (Finset.range N₀).erase 0,
        ‖((2 : ℂ) ^ B₀)⁻¹ * ∑ x ∈ Finset.range N₀, (bitAt i x : ℂ) *
          ee ((x : ℝ) * ((c : ℝ) + 0) / (2 : ℝ) ^ B₀)‖) =
      ∑ γ ∈ oddSet,
        ‖((2 : ℂ) ^ B₀)⁻¹ * ∑ x ∈ Finset.range N₀, (bitAt i x : ℂ) *
          ee ((x : ℝ) * (((γ * step : ℕ) : ℝ) + 0) / (2 : ℝ) ^ B₀)‖ := by
    have hsub : oddSet.image (· * step) ⊆ (Finset.range N₀).erase 0 := by
      intro c hc
      rw [Finset.mem_image] at hc
      obtain ⟨γ, hγ, rfl⟩ := hc
      have hγ' := Finset.mem_filter.mp hγ
      have hγlt : γ < P := Finset.mem_range.mp hγ'.1
      have hγne : γ ≠ 0 := by rcases hγ'.2 with ⟨u, rfl⟩; omega
      rw [Finset.mem_erase, Finset.mem_range]
      exact ⟨mul_ne_zero hγne (by positivity),
        by rw [← hPstep]; exact Nat.mul_lt_mul_of_pos_right hγlt (by positivity)⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ heq => Nat.eq_of_mul_eq_mul_right (by positivity : 0 < step) heq)]
    · intro c hc hnot_img
      have hcm := Finset.mem_erase.mp hc
      have hnot : ¬ ∃ γ : ℕ, γ < P ∧ Odd γ ∧ c = γ * step := by
        rintro ⟨γ, h1, h2, rfl⟩
        exact hnot_img (Finset.mem_image.mpr ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, h2⟩, rfl⟩)
      have hsum1_zero : ∑ x ∈ Finset.range N₀, ee ((x : ℝ) * (c : ℝ) / (N₀ : ℝ)) = 0 := by
        have h := char_orthogonality_mod N₀ hN₀_pos c 0
        rw [Nat.zero_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hcm.2), if_neg hcm.1] at h
        have h0 : ∑ x ∈ Finset.range N₀, ee ((x : ℝ) * ((c : ℝ) - (0 : ℝ)) / (N₀ : ℝ)) = 0 := by
          have hN₀C : ((N₀ : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hN₀_pos.ne')
          exact (mul_eq_zero.mp h).resolve_left hN₀C
        simpa using h0
      have hzero :
          (∑ x ∈ Finset.range N₀, (bitAt i x : ℂ) * ee ((x : ℝ) * ((c : ℝ) + 0) / (2 : ℝ) ^ B₀)) = 0 := by
        have harg : ∀ x : ℕ, (x : ℝ) * ((c : ℝ) + 0) / (2 : ℝ) ^ B₀ = (x : ℝ) * (c : ℝ) / (N₀ : ℝ) := by
          intro x; simp [N₀]
        simp_rw [harg, hbit_eq, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hsum1_zero, hvanish c hcm.2 hcm.1 hnot]; ring
      rw [hzero, mul_zero, norm_zero]
  have hodd_sum :
      (∑ γ ∈ oddSet, ((P : ℝ) * Real.sin (Real.pi * (γ : ℝ) / (P : ℝ)))⁻¹) ≤ (B₀ : ℝ) + 1 := by
    have hterm_le : ∀ γ ∈ oddSet,
        ((P : ℝ) * Real.sin (Real.pi * (γ : ℝ) / (P : ℝ)))⁻¹ ≤
        (2 * (min γ (P - γ) : ℕ) : ℝ)⁻¹ := by
      intro γ hγ
      have hγ' := Finset.mem_filter.mp hγ
      have hγlt : γ < P := Finset.mem_range.mp hγ'.1
      have hγ1 : 1 ≤ γ := by rcases hγ'.2 with ⟨u, rfl⟩; omega
      set m : ℕ := min γ (P - γ)
      have ht0 : 0 ≤ (γ : ℝ) / (P : ℝ) := by positivity
      have ht1 : (γ : ℝ) / (P : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hγlt.le)
      have hj := sin_pi_ge_two_min ht0 ht1
      rw [show Real.pi * ((γ : ℝ) / (P : ℝ)) = Real.pi * (γ : ℝ) / (P : ℝ) by ring] at hj
      have hmin_eq : min ((γ : ℝ) / (P : ℝ)) (1 - (γ : ℝ) / (P : ℝ)) =
          (m : ℝ) / (P : ℝ) := by
        have h1 : 1 - (γ : ℝ) / (P : ℝ) = ((P - γ : ℕ) : ℝ) / (P : ℝ) := by
          rw [Nat.cast_sub hγlt.le]; field_simp [(by positivity : (P : ℝ) ≠ 0)]
        rw [h1, min_div_div_right (by positivity : (0 : ℝ) ≤ P)]
        congr 1; simp only [m, Nat.cast_min]
      rw [hmin_eq] at hj
      have hprod_ge : 2 * (m : ℝ) ≤ (P : ℝ) * Real.sin (Real.pi * (γ : ℝ) / (P : ℝ)) := by
        have h := mul_le_mul_of_nonneg_left hj (by positivity : (0 : ℝ) ≤ P)
        have hsimp : (P : ℝ) * (2 * ((m : ℝ) / (P : ℝ))) = 2 * (m : ℝ) := by
          field_simp [(by positivity : (P : ℝ) ≠ 0)]
        linarith
      have hmpos : (0 : ℝ) < 2 * (m : ℝ) := by
        have hm1 : 1 ≤ m := by omega
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith
      exact inv_anti₀ hmpos hprod_ge
    by_cases hi0 : i = 0
    · subst hi0
      have hset : oddSet = {1} := by
        ext γ; simp only [oddSet, P, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, ⟨u, rfl⟩⟩; omega
        · rintro rfl; exact ⟨by norm_num, ⟨0, rfl⟩⟩
      rw [hset, Finset.sum_singleton]
      have h1 := hterm_le 1 (by rw [hset]; simp)
      have h2 : (2 * (min 1 (P - 1) : ℕ) : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by
        simp [P]
      linarith [h1, h2, show (2 : ℝ) ≤ (B₀ : ℝ) by exact_mod_cast hB₀]
    · set H : ℕ := 2 ^ i
      have hHpos : 1 ≤ H := Nat.one_le_two_pow
      have hP2H : P = 2 * H := by simp only [P, H, pow_succ']
      have hpart : oddSet = (oddSet.filter (· < H)) ∪ (oddSet.filter (H < ·)) := by
        ext γ; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hγ
          have hodd := (Finset.mem_filter.mp hγ).2
          have hneH : γ ≠ H := by
            intro heq; subst heq
            have hev : Even (2 ^ i) := Even.pow_of_ne_zero even_two hi0
            exact Nat.not_even_iff_odd.mpr hodd hev
          rcases lt_or_gt_of_ne hneH with hlt | hgt
          · exact Or.inl ⟨hγ, hlt⟩
          · exact Or.inr ⟨hγ, hgt⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj : Disjoint (oddSet.filter (· < H)) (oddSet.filter (H < ·)) := by
        rw [Finset.disjoint_left]; intro γ h1 h2
        rw [Finset.mem_filter] at h1 h2; omega
      calc (∑ γ ∈ oddSet, ((P : ℝ) * Real.sin (Real.pi * (γ : ℝ) / (P : ℝ)))⁻¹)
          ≤ ∑ γ ∈ oddSet, (2 * (min γ (P - γ) : ℕ) : ℝ)⁻¹ := Finset.sum_le_sum hterm_le
        _ = (∑ γ ∈ oddSet.filter (· < H), (2 * (min γ (P - γ) : ℕ) : ℝ)⁻¹) +
            (∑ γ ∈ oddSet.filter (H < ·), (2 * (min γ (P - γ) : ℕ) : ℝ)⁻¹) := by
            conv_lhs => rw [hpart]
            rw [Finset.sum_union hdisj]
        _ = 2 * ∑ γ ∈ oddSet.filter (· < H), (2 * (γ : ℝ))⁻¹ := by
            have h1 : (∑ γ ∈ oddSet.filter (· < H), (2 * (min γ (P - γ) : ℕ) : ℝ)⁻¹) =
                ∑ γ ∈ oddSet.filter (· < H), (2 * (γ : ℝ))⁻¹ := by
              apply Finset.sum_congr rfl; intro γ hγ
              have hlt := (Finset.mem_filter.mp hγ).2
              rw [min_eq_left (by omega)]
            have h2 : (∑ γ ∈ oddSet.filter (H < ·), (2 * (min γ (P - γ) : ℕ) : ℝ)⁻¹) =
                ∑ γ ∈ oddSet.filter (· < H), (2 * (γ : ℝ))⁻¹ := by
              refine Finset.sum_bij (fun γ _ => P - γ) ?_ ?_ ?_ ?_
              · intro γ hγ
                have h1' := Finset.mem_filter.mp hγ
                have h2' := Finset.mem_filter.mp h1'.1
                have hlt := Finset.mem_range.mp h2'.1
                have hPev : Even P := Even.pow_of_ne_zero even_two (by omega)
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
                rcases hPev with ⟨a, ha⟩; rcases h2'.2 with ⟨b, rfl⟩
                exact ⟨a - b - 1, by omega⟩
              · intro γ₁ hγ₁ γ₂ hγ₂ heq
                have h1' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ₁).1).1
                have h2' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ₂).1).1
                omega
              · intro γ hγ
                have h1' := Finset.mem_filter.mp hγ
                have h2' := Finset.mem_filter.mp h1'.1
                have hγlt := Finset.mem_range.mp h2'.1
                have hγodd := h2'.2
                have hγ1 : 1 ≤ γ := by rcases hγodd with ⟨b, rfl⟩; omega
                have hPev : Even P := Even.pow_of_ne_zero even_two (by omega)
                refine ⟨P - γ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩, by omega⟩
                rcases hPev with ⟨a, ha⟩; rcases hγodd with ⟨b, rfl⟩
                exact ⟨a - b - 1, by omega⟩
              · intro γ hγ
                have hgt := (Finset.mem_filter.mp hγ).2
                rw [min_eq_right (by omega)]
            rw [h1, h2]; ring
        _ = ∑ γ ∈ oddSet.filter (· < H), ((γ : ℝ))⁻¹ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro γ _; rw [mul_inv]; ring
        _ ≤ ∑ k ∈ Finset.Ico 1 H, ((k : ℝ))⁻¹ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro γ hγ
              have h1' := Finset.mem_filter.mp hγ
              have hodd := (Finset.mem_filter.mp h1'.1).2
              rcases hodd with ⟨u, rfl⟩
              exact Finset.mem_Ico.mpr ⟨by omega, h1'.2⟩
            · intro _ _ _; positivity
        _ ≤ (i : ℝ) := harmonic_two_pow_le i
        _ ≤ (B₀ : ℝ) + 1 := by
            have : (i : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hi.le
            linarith
  calc ‖((2 : ℂ) ^ B₀)⁻¹ * ∑ x ∈ Finset.range N₀, (bitAt i x : ℂ) *
          ee ((x : ℝ) * ((0 : ℕ) + 0) / (2 : ℝ) ^ B₀)‖ +
        ∑ c ∈ (Finset.range N₀).erase 0,
          ‖((2 : ℂ) ^ B₀)⁻¹ * ∑ x ∈ Finset.range N₀, (bitAt i x : ℂ) *
            ee ((x : ℝ) * ((c : ℝ) + 0) / (2 : ℝ) ^ B₀)‖
      = ‖((2 : ℂ) ^ B₀)⁻¹ * ∑ x ∈ Finset.range N₀, (bitAt i x : ℂ) *
          ee ((x : ℝ) * ((0 : ℕ) + 0) / (2 : ℝ) ^ B₀)‖ +
        ∑ γ ∈ oddSet,
          ‖((2 : ℂ) ^ B₀)⁻¹ * ∑ x ∈ Finset.range N₀, (bitAt i x : ℂ) *
            ee ((x : ℝ) * (((γ * step : ℕ) : ℝ) + 0) / (2 : ℝ) ^ B₀)‖ := by rw [hsum_er]
    _ ≤ 1 + ∑ γ ∈ oddSet, ((P : ℝ) * Real.sin (Real.pi * (γ : ℝ) / (P : ℝ)))⁻¹ := by
        apply add_le_add hc0_le
        apply Finset.sum_le_sum; intro γ hγ
        have hγ' := Finset.mem_filter.mp hγ
        exact hodd_bound γ (Finset.mem_range.mp hγ'.1) hγ'.2
    _ ≤ 1 + ((B₀ : ℝ) + 1) := by linarith [hodd_sum]
    _ = (B₀ : ℝ) + 2 := by ring

lemma anorm_add_le (B₀ : ℕ) (ψ : ℝ) (g₁ g₂ : ℕ → ℂ) :
    anorm B₀ ψ (fun x => g₁ x + g₂ x) ≤ anorm B₀ ψ g₁ + anorm B₀ ψ g₂ := by
  unfold anorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro c _
  simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
  exact norm_add_le _ _

lemma anorm_smul (B₀ : ℕ) (ψ : ℝ) (a : ℂ) (g : ℕ → ℂ) :
    anorm B₀ ψ (fun x => a * g x) = ‖a‖ * anorm B₀ ψ g := by
  unfold anorm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _
  rw [← norm_mul]
  congr 1
  simp_rw [mul_assoc, ← Finset.mul_sum]; ring

lemma anorm_finset_sum_le {ι : Type*} (S : Finset ι) (B₀ : ℕ) (ψ : ℝ) (f : ι → ℕ → ℂ) :
    anorm B₀ ψ (fun x => ∑ i ∈ S, f i x) ≤ ∑ i ∈ S, anorm B₀ ψ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [anorm]
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    have hstep := anorm_add_le B₀ ψ (f a) (fun x => ∑ i ∈ s, f i x)
    linarith

lemma s_eq_sum_bitAt {B₀ x : ℕ} (hx : x < 2 ^ B₀) :
    s x = ∑ i ∈ Finset.range B₀, bitAt i x := by
  induction B₀ generalizing x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simp [s]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hdiv_lt : x / 2 < 2 ^ m := by rw [pow_succ'] at hx; omega
    have hbit0 : bitAt 0 x = x % 2 := by unfold bitAt; simp
    have hbit_succ : ∀ i : ℕ, bitAt (i + 1) x = bitAt i (x / 2) := by
      intro i; unfold bitAt; rw [pow_succ', ← Nat.div_div_eq_div_mul]
    simp_rw [hbit_succ, hbit0]
    rw [← ih hdiv_lt]
    by_cases hx0 : x = 0
    · subst hx0; simp [s]
    · unfold s; rw [Nat.digits_def' (by norm_num) (by omega : 0 < x)]; simp [add_comm]

/-- **D2 Lemma `lem:gem3a-anorm` (c)**: For `B₀ ≥ 2`, `‖s‖_0 ≤ B₀ (B₀ + 2) ≤ 2 B₀²`. -/
theorem anorm_digitSum_le {B₀ : ℕ} (hB₀ : 2 ≤ B₀) :
    anorm B₀ 0 (fun x => (s x : ℂ)) ≤ 2 * (B₀ : ℝ) ^ 2 := by
  have heq : anorm B₀ 0 (fun x => (s x : ℂ)) =
      anorm B₀ 0 (fun x => ∑ i ∈ Finset.range B₀, (bitAt i x : ℂ)) := by
    unfold anorm
    apply Finset.sum_congr rfl; intro c _
    congr 2
    apply Finset.sum_congr rfl; intro x hx
    dsimp only
    rw [s_eq_sum_bitAt (Finset.mem_range.mp hx), Nat.cast_sum]
  rw [heq]
  calc anorm B₀ 0 (fun x => ∑ i ∈ Finset.range B₀, (bitAt i x : ℂ))
      ≤ ∑ i ∈ Finset.range B₀, anorm B₀ 0 (fun x => (bitAt i x : ℂ)) :=
        anorm_finset_sum_le _ B₀ 0 _
    _ ≤ ∑ _i ∈ Finset.range B₀, ((B₀ : ℝ) + 2) :=
        Finset.sum_le_sum (fun i hi => anorm_bit_le hB₀ (Finset.mem_range.mp hi))
    _ = (B₀ : ℝ) * ((B₀ : ℝ) + 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 2 * (B₀ : ℝ) ^ 2 := by
        have hB₀R : (2 : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hB₀
        nlinarith

private lemma tendsto_finset_sum' {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] {S : Finset ι} {f : ι → ℕ → α} {a : ι → α}
    (hf : ∀ i ∈ S, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n => ∑ i ∈ S, f i n) Filter.atTop (nhds (∑ i ∈ S, a i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- **D2 Lemma `lem:gem3a-anorm` (d)**:
For `B₀ ≥ 2`, `ψ ∈ [0, 1)`, and `β ∈ ℝ`,
`‖e(β s(·))‖_ψ ≤ (B₀ + 2) * exp(4 π |β| B₀²)`. -/
theorem anorm_exp_digitSum_le {B₀ : ℕ} (hB₀ : 2 ≤ B₀) {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < 1)
    (β : ℝ) :
    anorm B₀ ψ (fun x => ee (β * (s x : ℝ))) ≤
      ((B₀ : ℝ) + 2) * Real.exp (4 * Real.pi * |β| * (B₀ : ℝ) ^ 2) := by
  let gPow : ℕ → ℕ → ℂ := fun m x => ((s x : ℂ)) ^ m
  have hpow_le : ∀ m : ℕ, anorm B₀ ψ (gPow m) ≤
      (anorm B₀ 0 (fun x => (s x : ℂ))) ^ m * anorm B₀ ψ (fun _ => 1) := by
    intro m
    induction m with
    | zero => simp [gPow]
    | succ m ih =>
      have hmul : gPow (m + 1) = fun x => (s x : ℂ) * gPow m x := by
        ext x; simp [gPow, pow_succ']
      rw [hmul]
      calc anorm B₀ ψ (fun x => (s x : ℂ) * gPow m x)
          ≤ anorm B₀ 0 (fun x => (s x : ℂ)) * anorm B₀ ψ (gPow m) := anorm_mul_le B₀ ψ _ _
        _ ≤ anorm B₀ 0 (fun x => (s x : ℂ)) *
              ((anorm B₀ 0 (fun x => (s x : ℂ))) ^ m * anorm B₀ ψ (fun _ => 1)) :=
            mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
        _ = (anorm B₀ 0 (fun x => (s x : ℂ))) ^ (m + 1) * anorm B₀ ψ (fun _ => 1) := by
            rw [pow_succ']; ring
  let partialG : ℕ → ℕ → ℂ := fun M x =>
    ∑ m ∈ Finset.range M, ((2 * Real.pi * Complex.I * (β : ℂ)) ^ m / (m.factorial : ℂ)) * gPow m x
  have hpartial_le : ∀ M : ℕ,
      anorm B₀ ψ (partialG M) ≤
        ((B₀ : ℝ) + 2) * Real.exp (4 * Real.pi * |β| * (B₀ : ℝ) ^ 2) := by
    intro M
    calc anorm B₀ ψ (partialG M)
        ≤ ∑ m ∈ Finset.range M,
            anorm B₀ ψ (fun x => ((2 * Real.pi * Complex.I * (β : ℂ)) ^ m / (m.factorial : ℂ)) * gPow m x) :=
          anorm_finset_sum_le _ B₀ ψ _
      _ = ∑ m ∈ Finset.range M,
            ((2 * Real.pi * |β|) ^ m / (m.factorial : ℝ)) * anorm B₀ ψ (gPow m) := by
          apply Finset.sum_congr rfl; intro m _
          rw [anorm_smul, norm_div, norm_pow, norm_mul, norm_mul, norm_mul,
            Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
            Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      _ ≤ ∑ m ∈ Finset.range M,
            ((2 * Real.pi * |β|) ^ m / (m.factorial : ℝ)) *
              ((2 * (B₀ : ℝ) ^ 2) ^ m * ((B₀ : ℝ) + 2)) := by
          apply Finset.sum_le_sum; intro m _
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h1 := hpow_le m
          have h2 : (anorm B₀ 0 (fun x => (s x : ℂ))) ^ m ≤ (2 * (B₀ : ℝ) ^ 2) ^ m :=
            pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (anorm_digitSum_le hB₀) m
          have h3 := anorm_one_le hB₀ hψ0 hψ1
          exact h1.trans (mul_le_mul h2 h3 (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity))
      _ = ((B₀ : ℝ) + 2) * ∑ m ∈ Finset.range M,
            ((4 * Real.pi * |β| * (B₀ : ℝ) ^ 2) ^ m / (m.factorial : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _
          have h4 : (2 * Real.pi * |β|) ^ m * (2 * (B₀ : ℝ) ^ 2) ^ m =
              (4 * Real.pi * |β| * (B₀ : ℝ) ^ 2) ^ m := by
            rw [← mul_pow]; congr 1; ring
          calc (2 * Real.pi * |β|) ^ m / (m.factorial : ℝ) * ((2 * (B₀ : ℝ) ^ 2) ^ m * ((B₀ : ℝ) + 2))
              = ((B₀ : ℝ) + 2) * (((2 * Real.pi * |β|) ^ m * (2 * (B₀ : ℝ) ^ 2) ^ m) / (m.factorial : ℝ)) := by ring
            _ = ((B₀ : ℝ) + 2) * ((4 * Real.pi * |β| * (B₀ : ℝ) ^ 2) ^ m / (m.factorial : ℝ)) := by rw [h4]
      _ ≤ ((B₀ : ℝ) + 2) * Real.exp (4 * Real.pi * |β| * (B₀ : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.sum_le_exp_of_nonneg (by positivity) M
  have htend_pt : ∀ x : ℕ,
      Filter.Tendsto (fun M => partialG M x) Filter.atTop (nhds (ee (β * (s x : ℝ)))) := by
    intro x
    have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (2 * Real.pi * Complex.I * (β : ℂ) * (s x : ℂ))
    have hsum := hexp.tendsto_sum_nat
    convert hsum using 1
    · ext M
      apply Finset.sum_congr rfl; intro m _
      simp only [gPow, mul_pow]
      ring
    · unfold ee; rw [Complex.exp_eq_exp_ℂ]; congr 1; push_cast; ring
  have htend_anorm :
      Filter.Tendsto (fun M => anorm B₀ ψ (partialG M)) Filter.atTop
        (nhds (anorm B₀ ψ (fun x => ee (β * (s x : ℝ))))) := by
    unfold anorm
    apply tendsto_finset_sum'; intro c _
    apply Filter.Tendsto.norm
    apply Filter.Tendsto.const_mul
    apply tendsto_finset_sum'; intro x _
    exact (htend_pt x).mul_const _
  exact le_of_tendsto' htend_anorm hpartial_le

/-! ## Axiom audit -/

#print axioms anorm_one_le
#print axioms anorm_bit_le
#print axioms anorm_digitSum_le
#print axioms anorm_exp_digitSum_le

end DigitSums.D2Gem3aAnorm
