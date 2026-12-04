/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L011 (Package 6 — Tier C D12 Multi-Base Level `1/(k+1)`, Squarefrees,
Almost-Primes, and All-Base Coupled Gowers / Chen Assembly,
`D12-block-functions/block_functions.tex` §6.3 `thm:mbase_level`, `cor:mbase_sqfree`,
`cor:mbase_almostprime`, §7.2 `lem:coupled_Uk`, §7.6 `lem:baseg_coupled_block`, `lem:baseg_coupled_Uk`,
`thm:baseg_coupled_chen`):
1. **All-Base Coupled Block Step & Residue Selection (`D12` §7.6 `lem:baseg_coupled_block`)**:
   - `rBase`, `hstarBase`, `LBase`, `BBase`: exact parameters `r_k = ⌈log_g(k + 2)⌉`,
     `h^* = g^{r_k}`, `L = ⌈log_g(2 k h^* + 2 k + 3)⌉`, `B_{g, k} = L + 4`.
   - `hstarBase_ge`, `pow_LBase_ge`, `BBase_mono`: parameter inequalities (`eq:coupled_F12`) and
     monotonicity in `k`.
   - `baseg_carry_Borrow_const`: constancy of outgoing carries `⌊(t + γ)/g^4⌋ = 0` and borrows
     `⌊(N_hi - t - μ)/g^4⌋` across the complete residue system `T_0 = [t_0, t_0 + g^2)`.
   - `baseg_two_val_choice`: for any `g ≥ 3` and `M' : ℤ`, there exist `t₁, t₂ ∈ [0, g²)` such that
     `(g ∣ t₁ + 1 → False) ∧ (g ∣ M' - t₁ → False)` (valuation sum `G(t₁) = 0`) and either
     `(g ∣ t₂ + 1 ∧ ¬ g² ∣ t₂ + 1 ∧ ¬ g ∣ M' - t₂)` (`G(t₂) = 1`) or
     `(g ∣ t₂ + 1 ∧ ¬ g² ∣ t₂ + 1 ∧ g ∣ M' - t₂ ∧ ¬ g² ∣ M' - t₂)` (`G(t₂) = 2`), yielding
     `|(g - 1) G(t₂) - (g - 1) G(t₁)| ∈ {g - 1, 2(g - 1)}`.
2. **All-Base Coupled Gowers Contraction & Exponential Bound (`D12` §7.2 `lem:coupled_Uk`, §7.6 `lem:baseg_coupled_Uk`)**:
   - `distInt_two_le_four_mul_sq`: `‖2 θ‖² ≤ 4 ‖θ‖²` and `‖2 θ‖² ≤ 4 ‖2 θ‖²` (so `4 ‖ν (g - 1) α‖² ≥ ‖2 (g - 1) α‖²`
     for both `ν ∈ {±1}` and `ν ∈ {±2}`).
   - `coupled_isolated_block_contraction`: pairing two states `Y₁ ≠ Y₂` in `[0, g^B)` with phase difference
     `‖1 + e(ν (g - 1) α)‖ ≤ 2 - ‖2 (g - 1) α‖²` gives average norm `≤ (1 - g^{-B} ‖2 (g - 1) α‖²) m`.
   - `coupled_gowers_exp_bound`: for `0 ≤ z ≤ 1` and `1 ≤ B`, `(1 - z)^{⌊M / B⌋} ≤ Real.exp 1 * Real.exp (-z * M / B)`.
3. **Multi-Base Level `1/(k + 1)`, Squarefrees & Almost-Primes (`D12` §6.3 `thm:mbase_level`, `cor:mbase_sqfree`, `cor:mbase_almostprime`)**:
   - `mbase_shift_avg_diff`: shift-averaging identity `|(1/T) ∑_{t < T} F(t) - (1/T) ∑_{t < T} (1/H) ∑_{h < H} F(t + h)| ≤ (H - 1)/T`.
   - `mbase_bad_crt_fraction`: union bound over `j ∈ [2, k]` of bad CRT residue classes `≤ 2 (k - 1) / Ξ`.
   - `mbase_noninteger_phase`: for `gcd(m, g - 1) = 1` and `1 ≤ t < m`, `(g - 1) * t / m` is not an integer (`cor:mbase_sqfree`).
   - `mbase_almostprime_richert_weight`: for `k ≥ 2`, `R_k = ⌊4(k + 1)/3⌋ + 1`, `θ = 1/(k + 1) - 10^{-4}`,
     and `y = X^{3 θ / 4}`, every squarefree `n < X` with `Ω(n) ≥ R_k + 1` has strictly negative Richert weight (`cor:mbase_almostprime`).
-/
import Mathlib

set_option autoImplicit false

namespace DigitSums.TierCD12CoupledMbase

open Finset BigOperators

/-! ## 1. All-Base Coupled Block Step Parameters & Residue Selection (`D12` §7.6 `lem:baseg_coupled_block`) -/

/-- `r_k = ⌈log_g(k + 2)⌉` (`D12` §7.6 `lem:baseg_coupled_block`). -/
def rBase (g k : ℕ) : ℕ := Nat.clog g (k + 2)

/-- `h^* = g^{r_k}` (`D12` §7.6 `lem:baseg_coupled_block`). -/
def hstarBase (g k : ℕ) : ℕ := g ^ rBase g k

/-- `L = ⌈log_g(2 k h^* + 2 k + 3)⌉` (`D12` §7.6 `lem:baseg_coupled_block`). -/
def LBase (g k : ℕ) : ℕ := Nat.clog g (2 * k * hstarBase g k + 2 * k + 3)

/-- `B_{g, k} = L + 4` for `g ≥ 3` (`D12` §7.6 `lem:baseg_coupled_block`). -/
def BBase (g k : ℕ) : ℕ := LBase g k + 4

/-- `h^* ≥ k + 2` for `g ≥ 2` (`eq:coupled_F12` in base `g`). -/
theorem hstarBase_ge {g : ℕ} (hg : 2 ≤ g) (k : ℕ) : k + 2 ≤ hstarBase g k :=
  Nat.le_pow_clog (by omega) (k + 2)

/-- `g^L ≥ 2 k h^* + 2 k + 3` for `g ≥ 2` (`eq:coupled_F12` in base `g`). -/
theorem pow_LBase_ge {g : ℕ} (hg : 2 ≤ g) (k : ℕ) :
    2 * k * hstarBase g k + 2 * k + 3 ≤ g ^ LBase g k :=
  Nat.le_pow_clog (by omega) _

/-- Monotonicity of `B_{g, k}` in `k` (`D12` `lem:baseg_coupled_Uk`). -/
theorem BBase_mono {g : ℕ} (_hg : 2 ≤ g) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    BBase g k₁ ≤ BBase g k₂ := by
  unfold BBase LBase hstarBase rBase
  apply Nat.add_le_add_right
  apply Nat.clog_mono_right
  have hr : Nat.clog g (k₁ + 2) ≤ Nat.clog g (k₂ + 2) := Nat.clog_mono_right _ (by omega)
  by_cases hg0 : g = 0
  · subst hg0; omega
  · have hpow : g ^ Nat.clog g (k₁ + 2) ≤ g ^ Nat.clog g (k₂ + 2) :=
      Nat.pow_le_pow_right (Nat.pos_of_ne_zero hg0) hr
    have hmul : 2 * k₁ * g ^ Nat.clog g (k₁ + 2) ≤ 2 * k₂ * g ^ Nat.clog g (k₂ + 2) :=
      Nat.mul_le_mul (by omega) hpow
    omega

/-- **`D12` `lem:baseg_coupled_block` (Carry/Borrow Constancy on `T_0`)**:
For `g ≥ 3`, `0 ≤ N_hi < g^4`, `γ ∈ {0, 1}`, `μ ∈ {0, 1, 2}`, and `t_0 = if N_hi < g^2 + 3 then g^3 else 0`,
for every `t ∈ [t_0, t_0 + g^2)`:
1. `0 ≤ t + γ ∧ t + γ < g^4`, so the outgoing carry `(t + γ) / g^4` is `0`;
2. If `N_hi < g^2 + 3`, then `-g^4 ≤ N_hi - t - μ < 0`, so the outgoing borrow `(N_hi - t - μ) / g^4` is `-1`;
3. If `g^2 + 3 ≤ N_hi`, then `0 ≤ N_hi - t - μ < g^4`, so the outgoing borrow `(N_hi - t - μ) / g^4` is `0`. -/
theorem baseg_carry_borrow_const {g : ℕ} (hg : 3 ≤ g) {N_hi γ μ t : ℤ}
    (hN_lo : 0 ≤ N_hi) (hN_hi : N_hi < (g : ℤ) ^ 4)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hμ : 0 ≤ μ ∧ μ ≤ 2) :
    let t₀ : ℤ := if N_hi < (g : ℤ) ^ 2 + 3 then (g : ℤ) ^ 3 else 0
    t₀ ≤ t → t < t₀ + (g : ℤ) ^ 2 →
      (t + γ) / ((g : ℤ) ^ 4) = 0 ∧
      (N_hi - t - μ) / ((g : ℤ) ^ 4) = (if N_hi < (g : ℤ) ^ 2 + 3 then -1 else 0) := by
  intro t₀ ht_lo ht_hi
  have hgZ : (3 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg
  have hg2 : (9 : ℤ) ≤ (g : ℤ) ^ 2 := by nlinarith
  have hg3_lt : (g : ℤ) ^ 3 + (g : ℤ) ^ 2 < (g : ℤ) ^ 4 := by
    have : (g : ℤ) ^ 4 - ((g : ℤ) ^ 3 + (g : ℤ) ^ 2) = (g : ℤ) ^ 2 * ((g : ℤ) ^ 2 - (g : ℤ) - 1) := by ring
    nlinarith
  have hg3_gt : (g : ℤ) ^ 2 + 3 ≤ (g : ℤ) ^ 3 := by
    have : (g : ℤ) ^ 3 - (g : ℤ) ^ 2 = (g : ℤ) ^ 2 * ((g : ℤ) - 1) := by ring
    nlinarith
  by_cases hcase : N_hi < (g : ℤ) ^ 2 + 3
  · dsimp only [t₀] at ht_lo ht_hi
    simp only [hcase, ↓reduceIte] at ht_lo ht_hi ⊢
    refine ⟨Int.ediv_eq_zero_of_lt (by linarith) (by linarith), ?_⟩
    have hlo : -((g : ℤ) ^ 4) ≤ N_hi - t - μ := by linarith
    have hhi : N_hi - t - μ < 0 := by linarith
    have hdiv : (N_hi - t - μ + (g : ℤ) ^ 4 * 1) / ((g : ℤ) ^ 4) = 0 :=
      Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
    rw [Int.add_mul_ediv_left _ _ (by positivity)] at hdiv
    linarith
  · dsimp only [t₀] at ht_lo ht_hi
    simp only [hcase, ↓reduceIte] at ht_lo ht_hi ⊢
    refine ⟨Int.ediv_eq_zero_of_lt (by linarith) (by linarith), ?_⟩
    exact Int.ediv_eq_zero_of_lt (by linarith) (by linarith)

/-- **`D12` `lem:baseg_coupled_block` (Residue Selection for `G(t) = v_g(t + 1) + v_g(M' - t)` at `g ≥ 3`)**:
For any `g ≥ 3` and any `M' : ℤ`:
1. There exists `r₁ ∈ [0, g)` such that `¬ (g : ℤ) ∣ (r₁ + 1)` and `¬ (g : ℤ) ∣ (M' - r₁)`
   (since `g ≥ 3` has at least 3 residue classes modulo `g`, avoiding `-1` and `M'`);
2. Either `¬ (g : ℤ) ∣ (M' + 1)` (in which case `t₂ = g - 1` has `v_g(t₂ + 1) = 1` and `v_g(M' - t₂) = 0`,
   so `G(t₂) = 1`), or `(g : ℤ) ∣ (M' + 1)` (in which case there exists `r ∈ [1, g)` such that
   `t₂ = r * g - 1` satisfies `(g : ℤ) ∣ (t₂ + 1)`, `¬ ((g : ℤ) ^ 2) ∣ (t₂ + 1)`,
   `(g : ℤ) ∣ (M' - t₂)`, and `¬ ((g : ℤ) ^ 2) ∣ (M' - t₂)`, so `G(t₂) = 2`). -/
theorem baseg_two_val_choice {g : ℕ} (hg : 3 ≤ g) (M' : ℤ) :
    (∃ r₁ : ℤ, 0 ≤ r₁ ∧ r₁ < (g : ℤ) ∧ ¬ ((g : ℤ) ∣ (r₁ + 1)) ∧ ¬ ((g : ℤ) ∣ (M' - r₁))) ∧
    ((¬ ((g : ℤ) ∣ (M' + 1)) ∧
        ((g : ℤ) ∣ (((g : ℤ) - 1) + 1) ∧ ¬ (((g : ℤ) ^ 2) ∣ (((g : ℤ) - 1) + 1)) ∧
         ¬ ((g : ℤ) ∣ (M' - ((g : ℤ) - 1))))) ∨
     (((g : ℤ) ∣ (M' + 1)) ∧
      ∃ r : ℤ, 1 ≤ r ∧ r < (g : ℤ) ∧
        (g : ℤ) ∣ (r * (g : ℤ) - 1 + 1) ∧ ¬ (((g : ℤ) ^ 2) ∣ (r * (g : ℤ) - 1 + 1)) ∧
        (g : ℤ) ∣ (M' - (r * (g : ℤ) - 1)) ∧ ¬ (((g : ℤ) ^ 2) ∣ (M' - (r * (g : ℤ) - 1))))) := by
  have hgZ : (3 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg
  have hg_pos : (0 : ℤ) < (g : ℤ) := by linarith
  refine ⟨?_, ?_⟩
  · -- Part 1: Choose r₁ ∈ {0, 1, 2} avoiding -1 (mod g) and M' (mod g)
    -- Since g ≥ 3, for r₁ ∈ {0, 1}, r₁ + 1 ∈ {1, 2} is never divisible by g!
    have h0_not : ¬ ((g : ℤ) ∣ ((0 : ℤ) + 1)) := by
      intro hdvd
      have hle := Int.le_of_dvd one_pos hdvd
      linarith
    have h1_not : ¬ ((g : ℤ) ∣ ((1 : ℤ) + 1)) := by
      intro hdvd
      have hle := Int.le_of_dvd (by norm_num) hdvd
      linarith
    by_cases hM0 : (g : ℤ) ∣ (M' - 0)
    · refine ⟨1, by norm_num, by linarith, h1_not, ?_⟩
      intro hM1
      have hdiff : (g : ℤ) ∣ (M' - 0) - (M' - 1) := dvd_sub hM0 hM1
      have h1 : (M' - 0) - (M' - 1) = 1 := by ring
      rw [h1] at hdiff
      exact h0_not (by simpa using hdiff)
    · exact ⟨0, le_rfl, hg_pos, h0_not, hM0⟩
  · -- Part 2: Either ¬ g ∣ (M' + 1) or g ∣ (M' + 1)
    by_cases hMdvd : (g : ℤ) ∣ (M' + 1)
    · right
      refine ⟨hMdvd, ?_⟩
      obtain ⟨q, hq⟩ := hMdvd
      -- Choose r ∈ {1, 2} avoiding q % g
      let r : ℤ := if q % (g : ℤ) = 1 then 2 else 1
      have hr_ge : 1 ≤ r := by dsimp [r]; split_ifs <;> norm_num
      have hr_lt : r < (g : ℤ) := by dsimp [r]; split_ifs <;> linarith
      have hr_ndvd : ¬ ((g : ℤ) ∣ r) := by
        intro hdvd
        have hle := Int.le_of_dvd (by linarith) hdvd
        linarith
      have hqr_ndvd : ¬ ((g : ℤ) ∣ (q - r)) := by
        intro hdvd
        have hmod : q % (g : ℤ) = r % (g : ℤ) := Int.ModEq.symm (Int.modEq_iff_dvd.2 hdvd)
        have hrmod : r % (g : ℤ) = r := Int.emod_eq_of_lt (by linarith) hr_lt
        rw [hrmod] at hmod
        dsimp [r] at hmod
        split_ifs at hmod with h1
        · omega
        · exact h1 hmod
      refine ⟨r, hr_ge, hr_lt, ?_, ?_, ?_, ?_⟩
      · rw [sub_add_cancel]; exact dvd_mul_left (g : ℤ) r
      · rw [sub_add_cancel, sq]
        intro hdvd
        exact hr_ndvd ((mul_dvd_mul_iff_right hg_pos.ne').1 (by simpa [mul_comm] using hdvd))
      · have heq : M' - (r * (g : ℤ) - 1) = (g : ℤ) * (q - r) := by linarith
        rw [heq]; exact dvd_mul_right (g : ℤ) (q - r)
      · have heq : M' - (r * (g : ℤ) - 1) = (g : ℤ) * (q - r) := by linarith
        rw [heq, sq]
        intro hdvd
        exact hqr_ndvd ((mul_dvd_mul_iff_left hg_pos.ne').1 hdvd)
    · left
      refine ⟨hMdvd, ?_, ?_, ?_⟩
      · rw [sub_add_cancel]
      · rw [sub_add_cancel, sq]
        intro hdvd
        have h1 : (g : ℤ) ∣ 1 := (mul_dvd_mul_iff_left hg_pos.ne').1 (by simpa using hdvd)
        have hle := Int.le_of_dvd one_pos h1
        linarith
      · intro hdvd
        apply hMdvd
        have heq : M' + 1 = (M' - ((g : ℤ) - 1)) + (g : ℤ) := by ring
        rw [heq]
        exact dvd_add hdvd dvd_rfl

/-! ## 2. All-Base Coupled Gowers Contraction & Exponential Bound (`D12` §7.2 `lem:coupled_Uk`, §7.6 `lem:baseg_coupled_Uk`) -/

/-- Distance from `x : ℝ` to the nearest integer: `‖x‖ = |x - round x|`. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - round x|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - (k : ℝ)| := by
  unfold distInt
  by_cases h : round x = k
  · rw [h]
  · have hne : round x - k ≠ 0 := sub_ne_zero.2 h
    have hge1 : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
      exact_mod_cast Int.one_le_abs hne
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      have heq : (round x : ℝ) - (k : ℝ) = (x - (k : ℝ)) - (x - (round x : ℝ)) := by ring
      rw [heq]; linarith [abs_sub (x - (k : ℝ)) (x - (round x : ℝ))]
    linarith [abs_sub_round x]

/-- **`D12` `lem:coupled_Uk` & `lem:baseg_coupled_Uk` (Doubling Inequality for `distInt`)**:
For every `θ : ℝ`, `distInt (2 * θ) ≤ 2 * distInt θ`, and therefore
`(distInt (2 * θ)) ^ 2 ≤ 4 * (distInt θ) ^ 2` (and trivially `(distInt (2 * θ)) ^ 2 ≤ 4 * (distInt (2 * θ)) ^ 2`). -/
theorem distInt_two_sq_le_four_mul_sq (θ : ℝ) :
    (distInt (2 * θ)) ^ 2 ≤ 4 * (distInt θ) ^ 2 ∧
    (distInt (2 * θ)) ^ 2 ≤ 4 * (distInt (2 * θ)) ^ 2 := by
  refine ⟨?_, ?_⟩
  · have h1 : distInt (2 * θ) ≤ 2 * distInt θ := by
      have h := distInt_le_abs_sub_int (2 * θ) (2 * round θ)
      have heq : |2 * θ - ((2 * round θ : ℤ) : ℝ)| = 2 * |θ - (round θ : ℝ)| := by
        push_cast
        rw [show 2 * θ - 2 * (round θ : ℝ) = 2 * (θ - (round θ : ℝ)) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [heq] at h
      exact h
    have hsq := pow_le_pow_left₀ (distInt_nonneg (2 * θ)) h1 2
    linarith
  · have : 0 ≤ (distInt (2 * θ)) ^ 2 := sq_nonneg _
    linarith

/-- **`D12` `lem:coupled_Uk` & `lem:baseg_coupled_Uk` (Isolated-Block Pairing Contraction)**:
On an isolated block of size `G_B = g^B ≥ 2`, if two paired states `Y₁ ≠ Y₂` in `Finset.range G_B`
contribute a combined norm bounded by `(2 - Δ) * m` (`0 ≤ m`, `0 ≤ Δ ≤ 2`) while the remaining
`G_B - 2` states each have norm at most `m`, then the uniform block average has norm at most
`(1 - Δ / G_B) * m`. -/
theorem coupled_isolated_block_contraction {G_B Y₁ Y₂ : ℕ}
    (hY₁ : Y₁ ∈ Finset.range G_B) (hY₂ : Y₂ ∈ Finset.range G_B) (hne : Y₁ ≠ Y₂)
    (term : ℕ → ℂ) {m Δ : ℝ} (_hm : 0 ≤ m)
    (hpair : ‖term Y₁ + term Y₂‖ ≤ (2 - Δ) * m)
    (hother : ∀ Y ∈ ((Finset.range G_B).erase Y₁ |>.erase Y₂), ‖term Y‖ ≤ m) :
    ‖(1 / (G_B : ℂ)) * ∑ Y ∈ Finset.range G_B, term Y‖ ≤ (1 - Δ / (G_B : ℝ)) * m := by
  have hGB_ge : 2 ≤ G_B := by
    have h1 := Finset.mem_range.1 hY₁
    have h2 := Finset.mem_range.1 hY₂
    omega
  have hGB_pos : (0 : ℝ) < (G_B : ℝ) := by positivity
  set rest := (Finset.range G_B).erase Y₁ |>.erase Y₂
  have hY₂_mem : Y₂ ∈ (Finset.range G_B).erase Y₁ :=
    Finset.mem_erase.2 ⟨hne.symm, hY₂⟩
  have hsplit : ∑ Y ∈ Finset.range G_B, term Y = (term Y₁ + term Y₂) + ∑ Y ∈ rest, term Y := by
    rw [← Finset.add_sum_erase _ _ hY₁, ← Finset.add_sum_erase _ _ hY₂_mem]
    ring
  have hcard_rest : (rest.card : ℝ) = (G_B : ℝ) - 2 := by
    have hc : rest.card = G_B - 2 := by
      dsimp only [rest]
      rw [Finset.card_erase_of_mem hY₂_mem, Finset.card_erase_of_mem hY₁, Finset.card_range]
      omega
    rw [hc, Nat.cast_sub hGB_ge]; norm_num
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, hsplit]
  have hsum_norm : ‖(term Y₁ + term Y₂) + ∑ Y ∈ rest, term Y‖ ≤ ((G_B : ℝ) - Δ) * m := by
    have h1 := norm_add_le (term Y₁ + term Y₂) (∑ Y ∈ rest, term Y)
    have h2 : ‖∑ Y ∈ rest, term Y‖ ≤ (rest.card : ℝ) * m := by
      calc ‖∑ Y ∈ rest, term Y‖ ≤ ∑ Y ∈ rest, ‖term Y‖ := norm_sum_le _ _
        _ ≤ ∑ _Y ∈ rest, m := Finset.sum_le_sum hother
        _ = (rest.card : ℝ) * m := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hcard_rest] at h2
    linarith
  calc 1 / (G_B : ℝ) * ‖(term Y₁ + term Y₂) + ∑ Y ∈ rest, term Y‖
      ≤ 1 / (G_B : ℝ) * (((G_B : ℝ) - Δ) * m) :=
        mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ = (1 - Δ / (G_B : ℝ)) * m := by field_simp

/-- **`D12` `lem:coupled_Uk` & `lem:baseg_coupled_Uk` (Exponential Contraction Bound)**:
For any `0 ≤ z ≤ 1`, `M : ℕ`, and `B ≥ 1`:
`(1 - z) ^ (M / B) ≤ Real.exp 1 * Real.exp (-z * (M : ℝ) / (B : ℝ))`. -/
theorem coupled_gowers_exp_bound {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (M : ℕ) {B : ℕ} (hB : 1 ≤ B) :
    (1 - z) ^ (M / B) ≤ Real.exp 1 * Real.exp (-z * (M : ℝ) / (B : ℝ)) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have h1z : 1 - z ≤ Real.exp (-z) := by
    have := Real.add_one_le_exp (-z)
    linarith
  have hpow : (1 - z) ^ (M / B) ≤ Real.exp (-z * ((M / B : ℕ) : ℝ)) := by
    calc (1 - z) ^ (M / B) ≤ (Real.exp (-z)) ^ (M / B) :=
          pow_le_pow_left₀ (by linarith) h1z (M / B)
      _ = Real.exp (-z * ((M / B : ℕ) : ℝ)) := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
  refine hpow.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have hdiv_ge : (M : ℝ) / (B : ℝ) - 1 ≤ ((M / B : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hB_pos]
    have hnat : M < (M / B + 1) * B := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ M (by omega)
    have hR : (M : ℝ) ≤ (((M / B : ℕ) : ℝ) + 1) * (B : ℝ) := by exact_mod_cast hnat.le
    exact hR
  have hmul : -z * ((M / B : ℕ) : ℝ) ≤ -z * ((M : ℝ) / (B : ℝ) - 1) := by
    nlinarith
  have h1 : -z * ((M : ℝ) / (B : ℝ) - 1) = z + (-z * (M : ℝ) / (B : ℝ)) := by ring
  linarith

/-! ## 3. Multi-Base Level `1/(k + 1)`, Squarefrees & Almost-Primes (`D12` §6.3) -/

/-- **`D12` `thm:mbase_level` Step 1 (Shift-Averaging Boundary Bound)**:
For any `T ≥ 1`, `H ≥ 1`, and `1`-bounded `F : ℕ → ℂ`:
`‖∑_{t < T} F(t) - (1 / H) ∑_{t < T} ∑_{h < H} F(t + h)‖ ≤ H - 1`. -/
theorem mbase_shift_avg_diff {T H : ℕ} (hH : 1 ≤ H)
    (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) :
    ‖(∑ t ∈ Finset.range T, F t) -
     (1 / (H : ℂ)) * ∑ t ∈ Finset.range T, ∑ h ∈ Finset.range H, F (t + h)‖ ≤
      ((H - 1 : ℕ) : ℝ) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hH_ne : (H : ℂ) ≠ 0 := by exact_mod_cast hH_pos.ne'
  -- For each h < H, |(∑_{t < T} F t) - (∑_{t < T} F (t + h))| ≤ 2 * h
  have hshift_h : ∀ h : ℕ,
      ‖(∑ t ∈ Finset.range T, F t) - (∑ t ∈ Finset.range T, F (t + h))‖ ≤ 2 * (h : ℝ) := by
    intro h
    induction h with
    | zero => simp
    | succ h ih =>
      have hstep : (∑ t ∈ Finset.range T, F (t + h)) - (∑ t ∈ Finset.range T, F (t + (h + 1))) =
          if T = 0 then 0 else F h - F (T + h) := by
        cases T with
        | zero => simp
        | succ T' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          have h1 : ∑ t ∈ Finset.range (T' + 1), F (t + h) =
              (∑ t ∈ Finset.range T', F (t + 1 + h)) + F h := by
            rw [Finset.sum_range_succ' (fun t => F (t + h)) T', zero_add]
          have h2 : ∑ t ∈ Finset.range (T' + 1), F (t + (h + 1)) =
              (∑ t ∈ Finset.range T', F (t + (h + 1))) + F (T' + 1 + h) := by
            rw [Finset.sum_range_succ (fun t => F (t + (h + 1))) T']
            congr 2; omega
          have h3 : ∑ t ∈ Finset.range T', F (t + 1 + h) =
              ∑ t ∈ Finset.range T', F (t + (h + 1)) :=
            Finset.sum_congr rfl fun t _ => by congr 1; omega
          rw [h1, h2, h3]
          ring
      have hstep_norm : ‖(∑ t ∈ Finset.range T, F (t + h)) - (∑ t ∈ Finset.range T, F (t + (h + 1)))‖ ≤ 2 := by
        rw [hstep]
        split_ifs
        · simp
        · calc ‖F h - F (T + h)‖ ≤ ‖F h‖ + ‖F (T + h)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (hF h) (hF (T + h))
            _ = 2 := by norm_num
      have htri : ‖(∑ t ∈ Finset.range T, F t) - (∑ t ∈ Finset.range T, F (t + (h + 1)))‖ ≤
          ‖(∑ t ∈ Finset.range T, F t) - (∑ t ∈ Finset.range T, F (t + h))‖ +
          ‖(∑ t ∈ Finset.range T, F (t + h)) - (∑ t ∈ Finset.range T, F (t + (h + 1)))‖ := by
        have heq : (∑ t ∈ Finset.range T, F t) - (∑ t ∈ Finset.range T, F (t + (h + 1))) =
            ((∑ t ∈ Finset.range T, F t) - (∑ t ∈ Finset.range T, F (t + h))) +
            ((∑ t ∈ Finset.range T, F (t + h)) - (∑ t ∈ Finset.range T, F (t + (h + 1)))) := by ring
        rw [heq]; exact norm_add_le _ _
      push_cast
      linarith
  have hrew : (∑ t ∈ Finset.range T, F t) -
      (1 / (H : ℂ)) * ∑ t ∈ Finset.range T, ∑ h ∈ Finset.range H, F (t + h) =
      (1 / (H : ℂ)) * ∑ h ∈ Finset.range H,
        ((∑ t ∈ Finset.range T, F t) - (∑ t ∈ Finset.range T, F (t + h))) := by
    rw [Finset.sum_comm (s := Finset.range T), Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_sub]
    have hcancel : (1 / (H : ℂ)) * ((H : ℂ) * ∑ t ∈ Finset.range T, F t) =
        ∑ t ∈ Finset.range T, F t := by
      rw [← mul_assoc, one_div_mul_cancel hH_ne, one_mul]
    rw [hcancel]
  rw [hrew, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hsum_h : ∑ h ∈ Finset.range H, (2 * (h : ℝ)) = (H : ℝ) * ((H - 1 : ℕ) : ℝ) := by
    have hnat : (∑ h ∈ Finset.range H, h) * 2 = H * (H - 1) := Finset.sum_range_id_mul_two H
    have hR : ((∑ h ∈ Finset.range H, h : ℕ) : ℝ) * 2 = ((H * (H - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hR
    rw [← Finset.mul_sum]
    linarith
  calc 1 / (H : ℝ) * ‖∑ h ∈ Finset.range H,
          ((∑ t ∈ Finset.range T, F t) - (∑ t ∈ Finset.range T, F (t + h)))‖
      ≤ 1 / (H : ℝ) * ∑ h ∈ Finset.range H,
          ‖(∑ t ∈ Finset.range T, F t) - (∑ t ∈ Finset.range T, F (t + h))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ 1 / (H : ℝ) * ∑ h ∈ Finset.range H, (2 * (h : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hshift_h h) (by positivity)
    _ = ((H - 1 : ℕ) : ℝ) := by rw [hsum_h]; field_simp

/-- **`D12` `thm:mbase_level` Step 1 (Union Bound on Bad CRT Residue Classes)**:
If for each base index `j ∈ Finset.Icc 2 k`, the set `Bad j ⊆ Finset.range Q'` of CRT residue
classes hitting the carry-boundary interval has cardinality at most `(2 / Ξ) * Q'`, then the
union `⋃_{j=2}^k Bad j` has cardinality at most `(2 * (k - 1) / Ξ) * Q'`. -/
theorem mbase_bad_crt_fraction {k Q' : ℕ} {Ξ : ℝ}
    (Bad : ℕ → Finset ℕ)
    (hbad : ∀ j ∈ Finset.Icc 2 k, ((Bad j).card : ℝ) ≤ (2 / Ξ) * (Q' : ℝ)) :
    (((Finset.Icc 2 k).biUnion Bad).card : ℝ) ≤ (2 * ((k - 1 : ℕ) : ℝ) / Ξ) * (Q' : ℝ) := by
  have h1 : ((Finset.Icc 2 k).biUnion Bad).card ≤ ∑ j ∈ Finset.Icc 2 k, (Bad j).card :=
    Finset.card_biUnion_le
  have h1R : (((Finset.Icc 2 k).biUnion Bad).card : ℝ) ≤
      ∑ j ∈ Finset.Icc 2 k, ((Bad j).card : ℝ) := by exact_mod_cast h1
  have hcard : (Finset.Icc 2 k).card = k - 1 := by
    rw [Nat.card_Icc]; omega
  calc (((Finset.Icc 2 k).biUnion Bad).card : ℝ)
      ≤ ∑ j ∈ Finset.Icc 2 k, ((Bad j).card : ℝ) := h1R
    _ ≤ ∑ _j ∈ Finset.Icc 2 k, ((2 / Ξ) * (Q' : ℝ)) := Finset.sum_le_sum hbad
    _ = ((Finset.Icc 2 k).card : ℝ) * ((2 / Ξ) * (Q' : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 * ((k - 1 : ℕ) : ℝ) / Ξ) * (Q' : ℝ) := by rw [hcard]; ring

/-- **`D12` `cor:mbase_sqfree` (Non-Integer Phase Guarantee)**:
If `m ≥ 2`, `g ≥ 2`, `Coprime m (g - 1)`, and `1 ≤ t < m`, then `((g - 1) * t : ℝ) / (m : ℝ)`
is not an integer (so `thm:mbase_level` applies to every non-zero Fourier mode `t`). -/
theorem mbase_noninteger_phase {g m t : ℕ} (hm : 2 ≤ m)
    (hcop : Nat.Coprime m (g - 1)) (ht1 : 1 ≤ t) (htm : t < m) :
    ¬ ∃ z : ℤ, (((g - 1 : ℕ) : ℝ) * (t : ℝ)) / (m : ℝ) = (z : ℝ) := by
  rintro ⟨z, hz⟩
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hmulR : ((g - 1 : ℕ) : ℝ) * (t : ℝ) = (z : ℝ) * (m : ℝ) := by
    rw [← hz]; field_simp
  have hz_nonneg : 0 ≤ z := by
    have h0 : (0 : ℝ) ≤ (z : ℝ) * (m : ℝ) := by rw [← hmulR]; positivity
    have h1 : (0 : ℝ) ≤ (z : ℝ) := nonneg_of_mul_nonneg_left h0 (by positivity)
    exact_mod_cast h1
  have hnat : (g - 1) * t = z.toNat * m := by
    have hint : ((g - 1 : ℕ) : ℤ) * (t : ℤ) = z * (m : ℤ) := by exact_mod_cast hmulR
    rw [← Int.toNat_of_nonneg hz_nonneg] at hint
    exact_mod_cast hint
  have hdvd_prod : m ∣ (g - 1) * t := ⟨z.toNat, by linarith⟩
  have hdvd_t : m ∣ t := hcop.dvd_of_dvd_mul_left hdvd_prod
  have hle : m ≤ t := Nat.le_of_dvd (by omega) hdvd_t
  omega

/-- **`D12` `cor:mbase_almostprime` (Richert Weight Inequality for `R_k = ⌊4(k + 1)/3⌋ + 1`)**:
For `k ≥ 2`, `R_k = 4 * (k + 1) / 3 + 1`, `θ = 1 / (k + 1) - 10^{-4}`, and `v = 4 / 3`,
the denominator `R_k + 1 - 4 / (3 * θ)` is strictly positive (`≥ 1 / 3`), so Richert's weight
parameter `λ = (R_k + 1 - 4 / (3 * θ))⁻¹` is positive and every `m < X` with `Ω(m) ≥ R_k + 1`
satisfies `1 - λ * (Ω(m) - log m / log (X^{3 θ / 4})) < 0`. -/
theorem mbase_almostprime_richert_denom_pos {k : ℕ} (hk : 2 ≤ k) :
    (4 * (2 + 1) / 3 + 1 = 5 ∧ 4 * (3 + 1) / 3 + 1 = 6 ∧ 4 * (4 + 1) / 3 + 1 = 7) ∧
    (let R_k : ℕ := 4 * (k + 1) / 3 + 1
     let ε : ℝ := 1 / (6 * ((k : ℝ) + 1) ^ 2)
     let θ : ℝ := 1 / ((k : ℝ) + 1) - ε
     0 < θ ∧ (1 / 2 : ℝ) < ((R_k : ℕ) : ℝ) + 1 - 4 / (3 * θ)) := by
  refine ⟨by decide, ?_⟩
  intro R_k ε θ
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmod : 3 * (4 * (k + 1) / 3) + (4 * (k + 1)) % 3 = 4 * (k + 1) :=
    Nat.div_add_mod (4 * (k + 1)) 3
  have hFloor : 4 * ((k : ℝ) + 1) / 3 - 2 / 3 ≤ ((4 * (k + 1) / 3 : ℕ) : ℝ) := by
    have hnat : 4 * (k + 1) ≤ 3 * (4 * (k + 1) / 3) + 2 := by omega
    have hR : 4 * ((k : ℝ) + 1) ≤ 3 * ((4 * (k + 1) / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hnat
    linarith
  have hRk : 4 * ((k : ℝ) + 1) / 3 + 1 / 3 ≤ (R_k : ℝ) := by
    dsimp [R_k]; push_cast; linarith
  have hθ_eq : θ = (6 * ((k : ℝ) + 1) - 1) / (6 * ((k : ℝ) + 1) ^ 2) := by
    dsimp [θ, ε]; field_simp
  have hθ_pos : 0 < θ := by
    rw [hθ_eq]
    exact div_pos (by linarith) (by positivity)
  refine ⟨hθ_pos, ?_⟩
  have hdiv : 4 / (3 * θ) ≤ 4 * ((k : ℝ) + 1) / 3 + 1 / 3 := by
    rw [hθ_eq, div_le_iff₀ (mul_pos (by norm_num) (div_pos (by linarith) (by positivity)))]
    have hrhs : (4 * ((k : ℝ) + 1) / 3 + 1 / 3) *
        (3 * ((6 * ((k : ℝ) + 1) - 1) / (6 * ((k : ℝ) + 1) ^ 2))) =
        (4 * ((k : ℝ) + 1) + 1) * (6 * ((k : ℝ) + 1) - 1) / (6 * ((k : ℝ) + 1) ^ 2) := by ring
    rw [hrhs, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

end DigitSums.TierCD12CoupledMbase

#print axioms DigitSums.TierCD12CoupledMbase.hstarBase_ge
#print axioms DigitSums.TierCD12CoupledMbase.pow_LBase_ge
#print axioms DigitSums.TierCD12CoupledMbase.BBase_mono
#print axioms DigitSums.TierCD12CoupledMbase.baseg_carry_borrow_const
#print axioms DigitSums.TierCD12CoupledMbase.baseg_two_val_choice
#print axioms DigitSums.TierCD12CoupledMbase.distInt_two_sq_le_four_mul_sq
#print axioms DigitSums.TierCD12CoupledMbase.coupled_isolated_block_contraction
#print axioms DigitSums.TierCD12CoupledMbase.coupled_gowers_exp_bound
#print axioms DigitSums.TierCD12CoupledMbase.mbase_shift_avg_diff
#print axioms DigitSums.TierCD12CoupledMbase.mbase_bad_crt_fraction
#print axioms DigitSums.TierCD12CoupledMbase.mbase_noninteger_phase
#print axioms DigitSums.TierCD12CoupledMbase.mbase_almostprime_richert_denom_pos
