import Mathlib
import DigitSums.D2Gem3aCore
import DigitSums.D2Gem3aResonantCore

/-!
# Paper D2, Section `sec:gem3a-level` — Proposition `prop:gem3a-resonant` (L014 Follow-Up)

Formalizes **Proposition `prop:gem3a-resonant`** of `two_summands_elementary.tex`:
For any `0 < θ < 1`, `K > 0`, `A > 0`, there exists `L₅ ≥ 2` such that for all `L ≥ L₅`,
all `|β| ≤ K √(log L / L)`, and all residue choices `a : ℕ → ℕ`,
```
∑_{q ≤ 2^{⌊θ L⌋}, q odd} ‖E_β(q, a q)‖ ≤ 2^L * L^(-A).
```

The proof combines `Ebeta_sum_le_dyadic`, `S_dyadic_small_bound`, `S_dyadic_large_bound`,
and `I_L_iter_bound` from `D2Gem3aResonantCore`, splitting dyadic blocks at `κ₀ = L / m`
with `m = ⌊L^{1/16}⌋` (iterated `Nat.sqrt`) and block size `B₀ = m³`.

All theorems are proved unconditionally with standard Mathlib axioms only.
-/

namespace DigitSums.D2Gem3aResonant

open scoped BigOperators
open Complex Real Finset DigitSums.D2Gem3aCore DigitSums.D2Gem3aResonantCore

/-! ## Section 1: Elementary arithmetic helpers for `m = ⌊L^{1/16}⌋` -/

/-- Fourth iterated integer square root: `m^16 ≤ L < (m + 1)^16`. -/
def root16 (L : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt L)))

lemma root16_pow_le (L : ℕ) : (root16 L) ^ 16 ≤ L := by
  unfold root16
  set a := Nat.sqrt L
  set b := Nat.sqrt a
  set c := Nat.sqrt b
  set m := Nat.sqrt c
  have h1 : m ^ 2 ≤ c := by rw [sq]; exact Nat.sqrt_le c
  have h2 : c ^ 2 ≤ b := by rw [sq]; exact Nat.sqrt_le b
  have h3 : b ^ 2 ≤ a := by rw [sq]; exact Nat.sqrt_le a
  have h4 : a ^ 2 ≤ L := by rw [sq]; exact Nat.sqrt_le L
  have hm4 : m ^ 4 ≤ b := by
    calc m ^ 4 = (m ^ 2) ^ 2 := by ring
      _ ≤ c ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ b := h2
  have hm8 : m ^ 8 ≤ a := by
    calc m ^ 8 = (m ^ 4) ^ 2 := by ring
      _ ≤ b ^ 2 := Nat.pow_le_pow_left hm4 2
      _ ≤ a := h3
  calc m ^ 16 = (m ^ 8) ^ 2 := by ring
    _ ≤ a ^ 2 := Nat.pow_le_pow_left hm8 2
    _ ≤ L := h4

lemma lt_root16_succ_pow (L : ℕ) : L < (root16 L + 1) ^ 16 := by
  unfold root16
  set a := Nat.sqrt L
  set b := Nat.sqrt a
  set c := Nat.sqrt b
  set m := Nat.sqrt c
  have h1 : c < (m + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt c
  have h2 : b < (c + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt b
  have h3 : a < (b + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt a
  have h4 : L < (a + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt L
  have hb : b < (m + 1) ^ 4 := by
    calc b < (c + 1) ^ 2 := h2
      _ ≤ ((m + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = (m + 1) ^ 4 := by ring
  have ha : a < (m + 1) ^ 8 := by
    calc a < (b + 1) ^ 2 := h3
      _ ≤ ((m + 1) ^ 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = (m + 1) ^ 8 := by ring
  calc L < (a + 1) ^ 2 := h4
    _ ≤ ((m + 1) ^ 8) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = (m + 1) ^ 16 := by ring

lemma root16_ge_of_pow_le {M L : ℕ} (h : M ^ 16 ≤ L) : M ≤ root16 L := by
  by_contra hlt
  have hle : root16 L + 1 ≤ M := by omega
  have h1 : (root16 L + 1) ^ 16 ≤ M ^ 16 := Nat.pow_le_pow_left hle 16
  have h2 := lt_root16_succ_pow L
  omega

/-- For `m ≥ 16`, `6 * m^3 ≤ 2^m`. -/
lemma six_mul_cube_le_two_pow : ∀ m : ℕ, 16 ≤ m → 6 * m ^ 3 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 6 * (k + 1) ^ 3 ≤ 2 * (6 * k ^ 3) := by
      have hk1 : 16 ≤ k := hk
      nlinarith [sq_nonneg k]
    calc 6 * (k + 1) ^ 3 ≤ 2 * (6 * k ^ 3) := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- For any `0 < r < 1`, `C > 0`, and `d : ℕ`, eventually `C * (m + 1)^d * r^(m / 4) ≤ 1`. -/
lemma exists_geom_beats_poly {r C : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hC : 0 < C) (d : ℕ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → C * ((m + 1 : ℝ)) ^ d * r ^ (m / 4) ≤ 1 := by
  -- Use (1/r) = 1 + ε with ε > 0 and binomial lower bound (1 + ε)^n ≥ (n choose (d+1)) ε^(d+1)
  -- or simpler: Filter.Tendsto (fun n : ℕ => (n : ℝ)^d * r^n) atTop (nhds 0)
  have hlim : Filter.Tendsto (fun n : ℕ => ((n : ℝ)) ^ d * r ^ n) Filter.atTop (nhds 0) := by
    have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one d (r := r) (by rwa [abs_of_pos hr0])
    exact h
  have hlim4 : Filter.Tendsto (fun m : ℕ => (((m / 4 : ℕ) : ℝ)) ^ d * r ^ (m / 4))
      Filter.atTop (nhds 0) := by
    refine hlim.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨4 * b, fun m hm => by omega⟩
  have hpos : (0 : ℝ) < (C * (8 : ℝ) ^ d)⁻¹ := by positivity
  have hev := (Metric.tendsto_atTop.mp hlim4) ((C * (8 : ℝ) ^ d)⁻¹) hpos
  obtain ⟨M₀, hM₀⟩ := hev
  refine ⟨max M₀ 8, fun m hm => ?_⟩
  have hmM₀ : M₀ ≤ m := le_trans (le_max_left _ _) hm
  have hm8 : 8 ≤ m := le_trans (le_max_right _ _) hm
  have hdist := hM₀ m hmM₀
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hle8 : (m + 1 : ℝ) ≤ 8 * ((m / 4 : ℕ) : ℝ) := by
    have hnat : m + 1 ≤ 8 * (m / 4) := by omega
    exact_mod_cast hnat
  have hpow_le : ((m + 1 : ℝ)) ^ d ≤ (8 : ℝ) ^ d * (((m / 4 : ℕ) : ℝ)) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hle8 d
  calc C * ((m + 1 : ℝ)) ^ d * r ^ (m / 4)
      ≤ C * ((8 : ℝ) ^ d * (((m / 4 : ℕ) : ℝ)) ^ d) * r ^ (m / 4) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC.le) (by positivity)
    _ = (C * (8 : ℝ) ^ d) * ((((m / 4 : ℕ) : ℝ)) ^ d * r ^ (m / 4)) := by ring
    _ ≤ (C * (8 : ℝ) ^ d) * (C * (8 : ℝ) ^ d)⁻¹ :=
        mul_le_mul_of_nonneg_left hdist.le (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

/-! ## Section 2: Main theorem (`prop:gem3a-resonant`) -/

/-- **Proposition `prop:gem3a-resonant`** of Paper D2:
For `0 < θ < 1`, `K > 0`, `A > 0`, there exists `L₅ ≥ 2` such that for all `L ≥ L₅`,
all `|β| ≤ K √(log L / L)`, and all `a : ℕ → ℕ`,
`∑_{q ≤ 2^{⌊θ L⌋}, q odd} ‖E_β(q, a q)‖ ≤ 2^L * L^(-A)`. -/
theorem gem3a_resonant {θ K A : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hK : 0 < K) (hA : 0 < A) :
    ∃ L₅ : ℕ, 2 ≤ L₅ ∧ ∀ L : ℕ, L₅ ≤ L → ∀ β : ℝ,
      |β| ≤ K * Real.sqrt (Real.log (L : ℝ) / (L : ℝ)) →
      ∀ a : ℕ → ℕ,
        ∑ q ∈ (Finset.Icc (1 : ℕ) (2 ^ ⌊θ * (L : ℝ)⌋₊)).filter Odd, ‖Ebeta L β q (a q)‖ ≤
          (2 : ℝ) ^ L * (L : ℝ) ^ (-A) := by
  set d : ℕ := 16 * (Nat.ceil A + 4)
  obtain ⟨M_tail, hM_tail⟩ := exists_geom_beats_poly (r := (9 / 10 : ℝ)) (C := 40)
    (by norm_num) (by norm_num) (by norm_num) d
  set M_K : ℕ := Nat.ceil (320000 * K ^ 2) + 2
  set M_θ : ℕ := Nat.ceil (2 / (1 - θ)) + Nat.ceil (2 / θ) + 2
  set M₀ : ℕ := max (max 100 M_tail) (max M_K M_θ)
  refine ⟨M₀ ^ 16, ?_, ?_⟩
  · have hM100 : 100 ≤ M₀ := le_trans (le_max_left 100 M_tail) (le_max_left _ _)
    calc 2 ≤ 100 := by norm_num
      _ ≤ M₀ := hM100
      _ = M₀ ^ 1 := (pow_one M₀).symm
      _ ≤ M₀ ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
  · intro L hL β hβ a
    set m : ℕ := root16 L
    have hm_ge : M₀ ≤ m := root16_ge_of_pow_le hL
    have hm100 : 100 ≤ m := le_trans (le_trans (le_max_left 100 M_tail) (le_max_left _ _)) hm_ge
    have hm_tail : M_tail ≤ m := le_trans (le_trans (le_max_right 100 M_tail) (le_max_left _ _)) hm_ge
    have hm_K : M_K ≤ m := le_trans (le_trans (le_max_left M_K M_θ) (le_max_right _ _)) hm_ge
    have hm_θ : M_θ ≤ m := le_trans (le_trans (le_max_right M_K M_θ) (le_max_right _ _)) hm_ge
    have hm16_le : m ^ 16 ≤ L := root16_pow_le L
    have hL_lt : L < (m + 1) ^ 16 := lt_root16_succ_pow L
    have hL_ge2 : 2 ≤ L := by
      have : 100 ^ 16 ≤ m ^ 16 := Nat.pow_le_pow_left hm100 16
      omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
    set M : ℕ := ⌊θ * (L : ℝ)⌋₊
    have hM_ge1 : 1 ≤ M := by
      have hm_ge_inv : 2 / θ ≤ (m : ℝ) := by
        have h1 : Nat.ceil (2 / θ) ≤ m := le_trans (by omega : Nat.ceil (2 / θ) ≤ M_θ) hm_θ
        exact (Nat.le_ceil (2 / θ)).trans (by exact_mod_cast h1)
      have hθL : 1 ≤ θ * (L : ℝ) := by
        have hmL : (m : ℝ) ≤ (L : ℝ) := by
          have : m ≤ m ^ 16 := by
            calc m = m ^ 1 := (pow_one m).symm
              _ ≤ m ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
          exact_mod_cast this.trans hm16_le
        have h2 : 2 ≤ θ * (m : ℝ) := by
          have := mul_le_mul_of_nonneg_left hm_ge_inv hθ0.le
          rwa [mul_div_cancel₀ _ hθ0.ne'] at this
        have h3 : θ * (m : ℝ) ≤ θ * (L : ℝ) := mul_le_mul_of_nonneg_left hmL hθ0.le
        linarith
      exact Nat.le_floor (by simpa using hθL)
    have hM_le_L : M ≤ L := by
      have h1 : θ * (L : ℝ) ≤ (L : ℝ) := by
        calc θ * (L : ℝ) ≤ 1 * (L : ℝ) := mul_le_mul_of_nonneg_right hθ1.le hL_pos.le
          _ = (L : ℝ) := one_mul _
      exact Nat.floor_le_of_le h1
    -- Bound η = K √(log L / L)
    set η : ℝ := K * Real.sqrt (Real.log (L : ℝ) / (L : ℝ))
    have hη_sq_le : η ^ 2 ≤ 32 * K ^ 2 / (m : ℝ) ^ 15 := by
      have hlog_nonneg : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
      have hdiv_nn : 0 ≤ Real.log (L : ℝ) / (L : ℝ) := div_nonneg hlog_nonneg hL_pos.le
      have hsq : η ^ 2 = K ^ 2 * (Real.log (L : ℝ) / (L : ℝ)) := by
        simp only [η, mul_pow, Real.sq_sqrt hdiv_nn]
      rw [hsq]
      have hlog_le : Real.log (L : ℝ) ≤ 32 * (m : ℝ) := by
        have h1 : Real.log (L : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) ^ 16) :=
          Real.log_le_log hL_pos (by exact_mod_cast hL_lt.le)
        rw [Real.log_pow] at h1
        have h2 : Real.log ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        push_cast at h1 h2 ⊢
        linarith
      have hL_ge_m16 : ((m : ℝ) ^ 16) ≤ (L : ℝ) := by exact_mod_cast hm16_le
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      calc K ^ 2 * (Real.log (L : ℝ) / (L : ℝ))
          ≤ K ^ 2 * (32 * (m : ℝ) / (m : ℝ) ^ 16) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            calc Real.log (L : ℝ) / (L : ℝ)
                ≤ (32 * (m : ℝ)) / (L : ℝ) := div_le_div_of_nonneg_right hlog_le hL_pos.le
              _ ≤ (32 * (m : ℝ)) / (m : ℝ) ^ 16 :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hL_ge_m16
        _ = 32 * K ^ 2 / (m : ℝ) ^ 15 := by
            field_simp [hm_pos.ne']
    have hm_ge_K : 320000 * K ^ 2 ≤ (m : ℝ) := by
      have h1 : Nat.ceil (320000 * K ^ 2) ≤ m := le_trans (by omega : Nat.ceil (320000 * K ^ 2) ≤ M_K) hm_K
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hη_le_100 : η ≤ 1 / 100 := by
      have hη_nn : 0 ≤ η := by positivity
      have hsq : η ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        have hm15 : (m : ℝ) ≤ (m : ℝ) ^ 15 := by
          calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (m : ℝ) ^ 15 := pow_le_pow_right₀ hm1 (by norm_num)
        calc η ^ 2 ≤ 32 * K ^ 2 / (m : ℝ) ^ 15 := hη_sq_le
          _ ≤ 32 * K ^ 2 / (m : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hm15
          _ ≤ 32 * K ^ 2 / (320000 * K ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hm_ge_K
          _ = (1 / 100 : ℝ) ^ 2 := by field_simp [hK.ne']; norm_num
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hη_nn, Real.sqrt_sq (by norm_num)] at hrt
    have hβ_le_100 : |β| ≤ 1 / 100 := hβ.trans hη_le_100
    -- Block size B₀ = m^3 satisfies 16 * η * B₀^2 ≤ 1
    set B₀ : ℕ := m ^ 3
    have hB₀_ge2 : 2 ≤ B₀ := by
      have : 100 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hm100 3
      omega
    have h16ηB₀ : 16 * η * (B₀ : ℝ) ^ 2 ≤ 1 := by
      have hnn : 0 ≤ 16 * η * (B₀ : ℝ) ^ 2 := by positivity
      have hsq : (16 * η * (B₀ : ℝ) ^ 2) ^ 2 ≤ 1 := by
        have hB₀_eq : (B₀ : ℝ) ^ 4 = (m : ℝ) ^ 12 := by
          simp only [B₀, Nat.cast_pow]; ring
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        have hm3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
          calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (m : ℝ) ^ 3 := pow_le_pow_right₀ hm1 (by norm_num)
        calc (16 * η * (B₀ : ℝ) ^ 2) ^ 2
            = 256 * η ^ 2 * (B₀ : ℝ) ^ 4 := by ring
          _ ≤ 256 * (32 * K ^ 2 / (m : ℝ) ^ 15) * (m : ℝ) ^ 12 := by
              rw [hB₀_eq]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_sq_le (by norm_num)) (by positivity)
          _ = 8192 * K ^ 2 / (m : ℝ) ^ 3 := by field_simp [(by positivity : (m : ℝ) ≠ 0)]; ring
          _ ≤ 8192 * K ^ 2 / (m : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hm3
          _ ≤ 8192 * K ^ 2 / (320000 * K ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hm_ge_K
          _ ≤ 1 := by field_simp [hK.ne']; norm_num
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hnn, Real.sqrt_one] at hrt
    -- Uniform bound on S_dyadic L β κ for all κ ∈ Icc 1 M
    have hS_each : ∀ κ ∈ Finset.Icc (1 : ℕ) M,
        S_dyadic L β κ ≤ 20 * (L : ℝ) ^ 2 * (9 / 10 : ℝ) ^ (m / 4) := by
      intro κ hκM
      have hκ1 : 1 ≤ κ := (Finset.mem_Icc.mp hκM).1
      have hκleM : κ ≤ M := (Finset.mem_Icc.mp hκM).2
      by_cases hsmall : κ ≤ L / m
      · -- Small-κ regime
        set W : ℕ := 2 * κ + 3
        set t : ℕ := L / (2 * W)
        have hLm_ge : m ^ 15 ≤ L / m := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < m)]
          calc m ^ 15 * m = m ^ 16 := by rw [← pow_succ]
            _ ≤ L := hm16_le
        have hLm_ge3 : 3 ≤ L / m := by
          have : 100 ^ 15 ≤ m ^ 15 := Nat.pow_le_pow_left hm100 15
          omega
        have hW_le : W ≤ 3 * (L / m) := by omega
        have ht_ge : m / 6 ≤ t := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * W)]
          calc (m / 6) * (2 * W) ≤ (m / 6) * (6 * (L / m)) :=
                Nat.mul_le_mul_left _ (by omega)
            _ = (m / 6 * 6) * (L / m) := by ring
            _ ≤ m * (L / m) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self m 6)
            _ ≤ L := Nat.mul_div_le L m
        have ht_ge2 : 2 ≤ t := by omega
        have h2t2_ge : m / 4 ≤ 2 * t - 2 := by omega
        have hsb := S_dyadic_small_bound hκ1 hβ_le_100 ht_ge2
        have h2t_le : (2 * (t : ℝ)) ≤ (L : ℝ) := by
          have : 2 * t ≤ L := by
            calc 2 * t = t * 2 := by ring
              _ ≤ t * (2 * W) := Nat.mul_le_mul_left t (by omega)
              _ ≤ L := Nat.div_mul_le_self L (2 * W)
          exact_mod_cast this
        have h4pi_le : 4 + 4 * Real.pi * (t : ℝ) ≤ 20 * (L : ℝ) := by
          have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
          have htL : (t : ℝ) ≤ (L : ℝ) := by linarith
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
          have h1 : 4 * Real.pi * (t : ℝ) ≤ 16 * (L : ℝ) := by
            calc 4 * Real.pi * (t : ℝ) ≤ 4 * 4 * (L : ℝ) :=
                  mul_le_mul (by linarith) htL (by positivity) (by norm_num)
              _ = 16 * (L : ℝ) := by ring
          linarith
        have hpow_le : (9 / 10 : ℝ) ^ (2 * t - 2) ≤ (9 / 10 : ℝ) ^ (m / 4) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h2t2_ge
        calc S_dyadic L β κ
            ≤ (2 * (t : ℝ)) * (4 + 4 * Real.pi * (t : ℝ)) * (9 / 10 : ℝ) ^ (2 * t - 2) := hsb
          _ ≤ (L : ℝ) * (20 * (L : ℝ)) * (9 / 10 : ℝ) ^ (m / 4) := by
              apply mul_le_mul _ hpow_le (by positivity) (by positivity)
              exact mul_le_mul h2t_le h4pi_le (by positivity) (by positivity)
          _ = 20 * (L : ℝ) ^ 2 * (9 / 10 : ℝ) ^ (m / 4) := by ring
      · -- Large-κ regime: L / m < κ ≤ M ≤ θ L
        have hκ_ge : L / m ≤ κ := by omega
        have hLsubκ_ge : L / m ≤ L - κ := by
          have hm_inv : 2 / (1 - θ) ≤ (m : ℝ) := by
            have h1 : Nat.ceil (2 / (1 - θ)) ≤ m :=
              le_trans (by omega : Nat.ceil (2 / (1 - θ)) ≤ M_θ) hm_θ
            exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
          have h1mθ : 1 / (m : ℝ) ≤ 1 - θ := by
            have h1 := mul_le_mul_of_nonneg_left hm_inv (by linarith : 0 ≤ 1 - θ)
            rw [mul_div_cancel₀ _ (by linarith : (1 - θ) ≠ 0)] at h1
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < m)]; linarith
          have hκR : (κ : ℝ) ≤ θ * (L : ℝ) :=
            (by exact_mod_cast hκleM : (κ : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le (by positivity))
          have hLmR : ((L / m : ℕ) : ℝ) ≤ (L : ℝ) / (m : ℝ) := Nat.cast_div_le
          have hsubR : ((L / m : ℕ) : ℝ) ≤ (L : ℝ) - (κ : ℝ) := by
            calc ((L / m : ℕ) : ℝ) ≤ (L : ℝ) / (m : ℝ) := hLmR
              _ = (L : ℝ) * (1 / (m : ℝ)) := by ring
              _ ≤ (L : ℝ) * (1 - θ) := mul_le_mul_of_nonneg_left h1mθ hL_pos.le
              _ = (L : ℝ) - θ * (L : ℝ) := by ring
              _ ≤ (L : ℝ) - (κ : ℝ) := by linarith
          have hκ_le_L : κ ≤ L := hκleM.trans hM_le_L
          have : ((L / m : ℕ) : ℝ) ≤ ((L - κ : ℕ) : ℝ) := by
            rwa [Nat.cast_sub hκ_le_L]
          exact_mod_cast this
        have hlb := S_dyadic_large_bound (L := L) hκ1 β
        have hIL := I_L_iter_bound hB₀_ge2 hβ h16ηB₀ L
        -- Bound I_L L β ≤ 2^(2 * (L / m^2))
        have hIL_pow : I_L L β ≤ (2 : ℝ) ^ (2 * (L / m ^ 2)) := by
          have h6B₀ : (6 * (B₀ : ℝ)) ≤ (2 : ℝ) ^ m := by
            have hnat : 6 * m ^ 3 ≤ 2 ^ m := six_mul_cube_le_two_pow m (by omega)
            exact_mod_cast hnat
          have hpow1 : (6 * (B₀ : ℝ)) ^ (L / B₀) ≤ (2 : ℝ) ^ (m * (L / B₀)) := by
            rw [pow_mul]
            exact pow_le_pow_left₀ (by positivity) h6B₀ (L / B₀)
          have hmul_le : m * (L / B₀) ≤ L / m ^ 2 := by
            rw [Nat.le_div_iff_mul_le (by positivity : 0 < m ^ 2)]
            calc m * (L / B₀) * m ^ 2 = (L / m ^ 3) * m ^ 3 := by simp only [B₀]; ring
              _ ≤ L := Nat.div_mul_le_self L (m ^ 3)
          have hB₀_le : B₀ ≤ L / m ^ 2 := by
            rw [Nat.le_div_iff_mul_le (by positivity : 0 < m ^ 2)]
            calc B₀ * m ^ 2 = m ^ 5 := by simp only [B₀]; ring
              _ ≤ m ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
              _ ≤ L := hm16_le
          calc I_L L β ≤ (2 : ℝ) ^ B₀ * (6 * (B₀ : ℝ)) ^ (L / B₀) := hIL
            _ ≤ (2 : ℝ) ^ B₀ * (2 : ℝ) ^ (m * (L / B₀)) :=
                mul_le_mul_of_nonneg_left hpow1 (by positivity)
            _ = (2 : ℝ) ^ (B₀ + m * (L / B₀)) := (pow_add 2 _ _).symm
            _ ≤ (2 : ℝ) ^ (2 * (L / m ^ 2)) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
        -- Bound 4 * 2^κ / 2^L + π / 2^κ ≤ 8 / 2^(L / m)
        have hpref : 4 * (2 : ℝ) ^ κ / (2 : ℝ) ^ L + Real.pi / (2 : ℝ) ^ κ ≤
            8 / (2 : ℝ) ^ (L / m) := by
          have hκ_le_L : κ ≤ L := hκleM.trans hM_le_L
          have h1 : (2 : ℝ) ^ κ / (2 : ℝ) ^ L ≤ 1 / (2 : ℝ) ^ (L / m) := by
            have heq : (2 : ℝ) ^ L = (2 : ℝ) ^ κ * (2 : ℝ) ^ (L - κ) := by
              rw [← pow_add, Nat.add_sub_cancel' hκ_le_L]
            rw [heq, div_mul_eq_div_div, div_self (by positivity : (2 : ℝ) ^ κ ≠ 0)]
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (pow_le_pow_right₀ (by norm_num) hLsubκ_ge)
          have h2 : Real.pi / (2 : ℝ) ^ κ ≤ 4 / (2 : ℝ) ^ (L / m) := by
            calc Real.pi / (2 : ℝ) ^ κ ≤ 4 / (2 : ℝ) ^ κ :=
                  div_le_div_of_nonneg_right Real.pi_lt_four.le (by positivity)
              _ ≤ 4 / (2 : ℝ) ^ (L / m) :=
                  div_le_div_of_nonneg_left (by norm_num) (by positivity)
                    (pow_le_pow_right₀ (by norm_num) hκ_ge)
          calc 4 * (2 : ℝ) ^ κ / (2 : ℝ) ^ L + Real.pi / (2 : ℝ) ^ κ
              = 4 * ((2 : ℝ) ^ κ / (2 : ℝ) ^ L) + Real.pi / (2 : ℝ) ^ κ := by ring
            _ ≤ 4 * (1 / (2 : ℝ) ^ (L / m)) + 4 / (2 : ℝ) ^ (L / m) :=
                add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
            _ = 8 / (2 : ℝ) ^ (L / m) := by ring
        -- Compare exponents: 2 * (L / m^2) + m ≤ L / m
        have hexp_gap : 2 * (L / m ^ 2) + m ≤ L / m := by
          have hm_le_Lm2 : m ≤ L / m ^ 2 := by
            rw [Nat.le_div_iff_mul_le (by positivity : 0 < m ^ 2)]
            calc m * m ^ 2 = m ^ 3 := by ring
              _ ≤ m ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
              _ ≤ L := hm16_le
          have h3_le : 3 * (L / m ^ 2) ≤ L / m := by
            rw [Nat.le_div_iff_mul_le (by omega : 0 < m)]
            calc 3 * (L / m ^ 2) * m ≤ m * (L / m ^ 2) * m :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
              _ = (L / m ^ 2) * m ^ 2 := by ring
              _ ≤ L := Nat.div_mul_le_self L (m ^ 2)
          omega
        have hratio : (2 : ℝ) ^ (2 * (L / m ^ 2)) / (2 : ℝ) ^ (L / m) ≤ (1 / 2 : ℝ) ^ m := by
          have hle : (2 : ℝ) ^ (2 * (L / m ^ 2)) * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (L / m) := by
            rw [← pow_add]
            exact pow_le_pow_right₀ (by norm_num) hexp_gap
          rw [one_div, inv_pow, div_le_iff₀ (by positivity)]
          calc (2 : ℝ) ^ (2 * (L / m ^ 2))
              = (2 : ℝ) ^ (2 * (L / m ^ 2)) * ((2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹) := by
                rw [mul_inv_cancel₀ (by positivity), mul_one]
            _ = ((2 : ℝ) ^ (2 * (L / m ^ 2)) * (2 : ℝ) ^ m) * ((2 : ℝ) ^ m)⁻¹ := by ring
            _ ≤ (2 : ℝ) ^ (L / m) * ((2 : ℝ) ^ m)⁻¹ :=
                mul_le_mul_of_nonneg_right hle (by positivity)
            _ = ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ (L / m) := by ring
        have hhalf_le : (1 / 2 : ℝ) ^ m ≤ (9 / 10 : ℝ) ^ (m / 4) := by
          have h4 : 4 * (m / 4) ≤ m := Nat.mul_div_le m 4
          calc (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (4 * (m / 4)) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) h4
            _ = ((1 / 2 : ℝ) ^ 4) ^ (m / 4) := pow_mul _ _ _
            _ ≤ (9 / 10 : ℝ) ^ (m / 4) := pow_le_pow_left₀ (by positivity) (by norm_num) _
        have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
        calc S_dyadic L β κ
            ≤ (4 * (2 : ℝ) ^ κ / (2 : ℝ) ^ L + Real.pi / (2 : ℝ) ^ κ) * I_L L β := hlb
          _ ≤ (8 / (2 : ℝ) ^ (L / m)) * (2 : ℝ) ^ (2 * (L / m ^ 2)) :=
              mul_le_mul hpref hIL_pow (I_L_nonneg L β) (by positivity)
          _ = 8 * ((2 : ℝ) ^ (2 * (L / m ^ 2)) / (2 : ℝ) ^ (L / m)) := by ring
          _ ≤ 8 * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hratio (by norm_num)
          _ ≤ 8 * (9 / 10 : ℝ) ^ (m / 4) := mul_le_mul_of_nonneg_left hhalf_le (by norm_num)
          _ ≤ 20 * (L : ℝ) ^ 2 * (9 / 10 : ℝ) ^ (m / 4) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by
                calc (1 : ℝ) = 1 ^ 2 := by norm_num
                  _ ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hL_ge1 2
              linarith
    -- Sum over κ ∈ Icc 1 M and apply Ebeta_sum_le_dyadic
    have hsum_dyad : (∑ κ ∈ Finset.Icc (1 : ℕ) M, S_dyadic L β κ) ≤
        (L : ℝ) * (20 * (L : ℝ) ^ 2 * (9 / 10 : ℝ) ^ (m / 4)) := by
      calc (∑ κ ∈ Finset.Icc (1 : ℕ) M, S_dyadic L β κ)
          ≤ ∑ _κ ∈ Finset.Icc (1 : ℕ) M, (20 * (L : ℝ) ^ 2 * (9 / 10 : ℝ) ^ (m / 4)) :=
            Finset.sum_le_sum hS_each
        _ = (M : ℝ) * (20 * (L : ℝ) ^ 2 * (9 / 10 : ℝ) ^ (m / 4)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ (L : ℝ) * (20 * (L : ℝ) ^ 2 * (9 / 10 : ℝ) ^ (m / 4)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hM_le_L) (by positivity)
    have hM2_le : ((M : ℝ) + 2) ≤ 2 * (L : ℝ) := by
      have h1 : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hM_le_L
      have h2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge2
      linarith
    -- Final tail bound: 40 * L^4 * (9/10)^(m/4) ≤ L^(-A)
    have htail : 40 * (L : ℝ) ^ 4 * (9 / 10 : ℝ) ^ (m / 4) ≤ (L : ℝ) ^ (-A) := by
      have hA_le : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
      have hLA : (L : ℝ) ^ (-((Nat.ceil A : ℕ) : ℝ)) ≤ (L : ℝ) ^ (-A) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ L)) (by linarith)
      rw [Real.rpow_neg hL_pos.le, Real.rpow_natCast] at hLA
      have hL_le_m : (L : ℝ) ≤ ((m + 1 : ℝ)) ^ 16 := by exact_mod_cast hL_lt.le
      have hpow_L : (L : ℝ) ^ (Nat.ceil A + 4) ≤ ((m + 1 : ℝ)) ^ d := by
        calc (L : ℝ) ^ (Nat.ceil A + 4)
            ≤ (((m + 1 : ℝ)) ^ 16) ^ (Nat.ceil A + 4) :=
              pow_le_pow_left₀ hL_pos.le hL_le_m _
          _ = ((m + 1 : ℝ)) ^ d := by rw [← pow_mul]
      have h1 : 40 * (L : ℝ) ^ (Nat.ceil A + 4) * (9 / 10 : ℝ) ^ (m / 4) ≤ 1 := by
        calc 40 * (L : ℝ) ^ (Nat.ceil A + 4) * (9 / 10 : ℝ) ^ (m / 4)
            ≤ 40 * ((m + 1 : ℝ)) ^ d * (9 / 10 : ℝ) ^ (m / 4) := by
              apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_L (by norm_num)) (by positivity)
          _ ≤ 1 := hM_tail m hm_tail
      have h2 : 40 * (L : ℝ) ^ 4 * (9 / 10 : ℝ) ^ (m / 4) ≤ ((L : ℝ) ^ Nat.ceil A)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity)]
        calc (40 * (L : ℝ) ^ 4 * (9 / 10 : ℝ) ^ (m / 4)) * (L : ℝ) ^ Nat.ceil A
            = 40 * ((L : ℝ) ^ Nat.ceil A * (L : ℝ) ^ 4) * (9 / 10 : ℝ) ^ (m / 4) := by ring
          _ = 40 * (L : ℝ) ^ (Nat.ceil A + 4) * (9 / 10 : ℝ) ^ (m / 4) := by rw [← pow_add]
          _ ≤ 1 := h1
      exact h2.trans hLA
    calc (∑ q ∈ (Finset.Icc (1 : ℕ) (2 ^ M)).filter Odd, ‖Ebeta L β q (a q)‖)
        ≤ (2 : ℝ) ^ L * ((M : ℝ) + 2) * ∑ κ ∈ Finset.Icc (1 : ℕ) M, S_dyadic L β κ :=
          Ebeta_sum_le_dyadic hM_ge1 β a
      _ ≤ (2 : ℝ) ^ L * (2 * (L : ℝ)) * ((L : ℝ) * (20 * (L : ℝ) ^ 2 * (9 / 10 : ℝ) ^ (m / 4))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hM2_le (by positivity)) hsum_dyad
            (Finset.sum_nonneg (fun κ _ => S_dyadic_nonneg L β κ)) (by positivity)
      _ = (2 : ℝ) ^ L * (40 * (L : ℝ) ^ 4 * (9 / 10 : ℝ) ^ (m / 4)) := by ring
      _ ≤ (2 : ℝ) ^ L * (L : ℝ) ^ (-A) := mul_le_mul_of_nonneg_left htail (by positivity)

/-! ## Axiom audit -/

#print axioms gem3a_resonant

end DigitSums.D2Gem3aResonant
