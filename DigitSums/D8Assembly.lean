import Mathlib
import DigitSums.D8Interfaces
import DigitSums.D8TheoremNI
import DigitSums.BothParities

/-!
# D8: the assembly through Theorems N and Z (work package D8-A)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
proof of Theorem `pvcc-thm:conjC-all-n` (b), Rows 3 and 4 (line ~1918), and Remark
`rem:wg15-band` (line ~750).

* `assembly_ineq`: for one `n`, orthogonality over `[-η, 1-η)`, Corollary Z's peak at `0`, a bound
  `M` at the peak `1/2`, Theorem N (`x = n-1`, `Q = L`, `ϑ = 0`) on `‖2α‖ ≥ 2η`, and the proper
  prime powers (Mathlib's `ψ - θ ≤ 2√x log x`).
* `assemblyNZpos_of : ThmN → CorZ → AssemblyNZpos`, `assemblyNZpos_of_corZ` (Theorem N discharged
  by `D8TheoremNI.thmN`).
* `not_assemblyNZ : ¬ D8Coverage.AssemblyNZ`: the shared statement quantifies over `K < 0` too,
  where `NearHalf` is vacuous; it then fails at `n = 4^k`. `AssemblyNZpos` adds `0 < K`.
* `corWSBand_of : ThmN → CorZ → WSNearHalf 1 → CorWSBand` (Remark `rem:wg15-band`), with
  `WSNearHalf A` the named statement of Theorems W5/W14 through Corollary WS.
* `conjC_every_large_n'`: Theorem 6.31 (b) from `ThmRpoly`, `WSNearHalf 1`, `CorB2`, `MidBand`,
  `Residual`, `CorZ` (Theorem N is no longer a hypothesis).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8Assembly

open Finset Real ArithmeticFunction DigitSums DigitSums.D8Coverage DigitSums.D8Interfaces Chebyshev
open Filter Topology

/-! ## Part 1: `S_n` as the sum of Theorem N -/

theorem floor_sub_one (n : ℕ) : ⌊(n : ℝ) - 1⌋₊ = n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one],
      Nat.floor_natCast]

/-- `s_L(n - u) = s(n - u)` for `u ≤ n < 2^L`. -/
theorem sQ_eq {L n u : ℕ} (hn : n < 2 ^ L) (hu : u ≤ n) :
    sQ L ((n : ℤ) - u) = s (n - u) := by
  unfold sQ
  have hc : ((n : ℤ) - u) = ((n - u : ℕ) : ℤ) := by push_cast [hu]; ring
  rw [hc, Int.emod_eq_of_lt (by positivity) (by
    have : n - u < 2 ^ L := lt_of_le_of_lt (Nat.sub_le n u) hn
    exact_mod_cast this)]
  simp

/-- With `x = n - 1`, `Q = L`, `ϑ = 0`, the sum of Theorem N is `S_n(α)`. -/
theorem sumN_eq_Sn {L n : ℕ} (hn : n < 2 ^ L) (α : ℝ) :
    sumN ((n : ℝ) - 1) α 0 n L = D8Coverage.Sn n α := by
  unfold sumN D8Coverage.Sn
  rw [floor_sub_one, show Icc 1 (n - 1) = Ico 1 n by ext u; simp only [mem_Icc, mem_Ico]; omega]
  refine sum_congr rfl fun u hu => ?_
  have hu' := mem_Ico.1 hu
  unfold fNQ e
  rw [sQ_eq hn hu'.2.le]
  simp

/-! ## Part 2: Theorem N off the two peaks -/

/-- If `m + a ≤ t ≤ m + 1 - a` for an integer `m` and `a ≥ 0`, then `‖t‖ ≥ a`. -/
theorem le_distInt {t a : ℝ} (m : ℤ) (h1 : (m : ℝ) + a ≤ t) (h2 : t ≤ (m : ℝ) + 1 - a) :
    a ≤ distInt t := by
  unfold distInt
  rcases le_or_gt (round t) m with hz | hz
  · have : (round t : ℝ) ≤ m := by exact_mod_cast hz
    rw [le_abs]; left; linarith
  · have : (m : ℝ) + 1 ≤ round t := by exact_mod_cast (show m + 1 ≤ round t by omega)
    rw [le_abs]; right; linarith

/-- The bound of Theorem N on `‖2α‖ ≥ 2η`, as a function of `L`:
`L^{10} exp(-11 (ln L / L)(L - 2))` (the paper's `L^{10 - 2^{-34} K^2}` up to the factor
`L^{22/L}`, which comes from `log₂(n-1) ≥ L - 2`). -/
noncomputable def BN (L : ℕ) : ℝ :=
  (L : ℝ) ^ 10 * Real.exp (-(11 * (Real.log L / L) * ((L : ℝ) - 2)))

theorem BN_nonneg (L : ℕ) : 0 ≤ BN L := by unfold BN; positivity

/-- `η = K √(ln L / L)`. -/
noncomputable def eta (K : ℝ) (L : ℕ) : ℝ := K * Real.sqrt (Real.log L / L)

theorem eta_nonneg {K : ℝ} (hK : 0 ≤ K) (L : ℕ) : 0 ≤ eta K L := by unfold eta; positivity

/-- **Theorem N applied with `x = n - 1`, `Q = L`, `ϑ = 0`** (proof of Theorem
`pvcc-thm:conjC-all-n` (b), Rows 3 and 4): for `K² ≥ 2^34 · 11`, `n ∈ [2^{L-1}, 2^L)`, `L ≥ 3`
and `‖2α‖ ≥ 2η`, `|S_n(α)| ≤ max(C_N, 0) · n · L^{10} exp(-11 (ln L/L)(L-2))`. -/
theorem norm_Sn_band {CN K : ℝ} (hN : ThmNWith CN) (hK : 2 ^ 34 * 11 ≤ K ^ 2) {L n : ℕ}
    (hL : 3 ≤ L) (hn : InRange n L) {α : ℝ} (hα : 2 * eta K L ≤ distInt (2 * α))
    (hK0 : 0 ≤ K) : ‖D8Coverage.Sn n α‖ ≤ max CN 0 * n * BN L := by
  have hpow : (2 : ℝ) ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    rw [show L - 1 = (L - 2) + 1 by omega, pow_succ]; ring
  have hn1 : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hn.1
  have hn2 : (n : ℝ) < 2 ^ L := by exact_mod_cast hn.2
  have h1 : (2 : ℝ) ≤ 2 ^ (L - 2) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (L - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  set x : ℝ := (n : ℝ) - 1 with hxdef
  have hx2 : 2 ≤ x := by rw [hxdef]; linarith
  have hx0 : 0 < x := by linarith
  have hB := hN x hx2 α 0 L n (by omega) hn.2
  rw [sumN_eq_Sn hn.2] at hB
  set ℓ := Real.logb 2 x with hℓ
  have hLr : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hℓL : ℓ ≤ L := by
    rw [hℓ, Real.logb_le_iff_le_rpow one_lt_two hx0, Real.rpow_natCast]; linarith
  have hℓ2 : (L : ℝ) - 2 ≤ ℓ := by
    rw [hℓ, Real.le_logb_iff_rpow_le one_lt_two hx0,
      show (L : ℝ) - 2 = ((L - 2 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; norm_num,
      Real.rpow_natCast]
    linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  set q := Real.log L / L with hq
  have hq0 : 0 ≤ q := by rw [hq]; exact div_nonneg (Real.log_natCast_nonneg L) (by positivity)
  set d := distInt (2 * α)
  have hη0 : 0 ≤ eta K L := eta_nonneg hK0 L
  have hd2 : 4 * K ^ 2 * q ≤ d ^ 2 := by
    have : (2 * eta K L) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hα 2
    have he : (2 * eta K L) ^ 2 = 4 * K ^ 2 * q := by
      unfold eta; rw [mul_pow, mul_pow, Real.sq_sqrt hq0]; ring
    linarith
  have hexp : -((2 : ℝ)⁻¹ ^ 36 * d ^ 2 * ℓ) ≤ -(11 * q * ((L : ℝ) - 2)) := by
    have e1 : 11 * q ≤ (2 : ℝ)⁻¹ ^ 36 * d ^ 2 := by
      have : (2 : ℝ)⁻¹ ^ 36 * (4 * K ^ 2 * q) ≤ (2 : ℝ)⁻¹ ^ 36 * d ^ 2 :=
        mul_le_mul_of_nonneg_left hd2 (by positivity)
      have : 11 * q ≤ (2 : ℝ)⁻¹ ^ 36 * (4 * K ^ 2 * q) := by
        have : (2 : ℝ)⁻¹ ^ 36 * (4 * K ^ 2 * q) = ((2 : ℝ)⁻¹ ^ 36 * 4 * K ^ 2) * q := by ring
        rw [this]
        apply mul_le_mul_of_nonneg_right _ hq0
        have : (2 : ℝ)⁻¹ ^ 36 * 4 * (2 ^ 34 * 11) = 11 := by norm_num
        nlinarith
      linarith
    have : 11 * q * ((L : ℝ) - 2) ≤ (2 : ℝ)⁻¹ ^ 36 * d ^ 2 * ℓ :=
      mul_le_mul e1 hℓ2 (by linarith) (le_trans (by positivity) e1)
    linarith
  calc ‖D8Coverage.Sn n α‖ ≤ CN * x * ℓ ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * d ^ 2 * ℓ) := hB
    _ ≤ max CN 0 * (x * ℓ ^ 10 * Real.exp (-(2 : ℝ)⁻¹ ^ 36 * d ^ 2 * ℓ)) := by
        rw [← mul_assoc, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le
    _ ≤ max CN 0 * (n * (L : ℝ) ^ 10 * Real.exp (-(11 * q * ((L : ℝ) - 2)))) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
        have hA : -(2 : ℝ)⁻¹ ^ 36 * d ^ 2 * ℓ = -((2 : ℝ)⁻¹ ^ 36 * d ^ 2 * ℓ) := by ring
        rw [hA]
        gcongr
        linarith
    _ = max CN 0 * n * BN L := by unfold BN; ring

/-! ## Part 3: orthogonality and the prime powers -/

theorem continuous_Sn (n : ℕ) : Continuous fun α => D8Coverage.Sn n α := by
  unfold D8Coverage.Sn; fun_prop

/-- `D(u) = s(u) - s(n - u)` as an integer. -/
def Dz (n u : ℕ) : ℤ := (s u : ℤ) - s (n - u)

theorem Sn_re (n : ℕ) (α : ℝ) :
    (D8Coverage.Sn n α).re = ∑ u ∈ Ico 1 n, Λ u * Real.cos (2 * π * (Dz n u : ℤ) * α) := by
  unfold D8Coverage.Sn
  rw [Complex.re_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Complex.re_ofReal_mul]
  congr 1
  convert Complex.exp_ofReal_mul_I_re (2 * π * (Dz n u : ℤ) * α) using 3
  unfold Dz; push_cast; ring

/-- `∫_a^{a+1} cos(2π k α) dα = 1[k = 0]` for `k ∈ ℤ`. -/
theorem integral_cos_int (k : ℤ) (a : ℝ) :
    ∫ α in a..a + 1, Real.cos (2 * π * k * α) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * π * k : ℝ) ≠ 0 := by
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have := Real.pi_pos
      positivity
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos]
    have h1 : 2 * π * k * (a + 1) = 2 * π * k * a + (k : ℝ) * (2 * π) := by ring
    rw [h1, Real.sin_add_int_mul_two_pi]
    simp

/-- `Σ_{1 ≤ u < n} Λ(u) 1[s(u) = s(n-u)]`. -/
noncomputable def Jsum (n : ℕ) : ℝ := ∑ u ∈ Ico 1 n, Λ u * (if s u = s (n - u) then 1 else 0)

/-- **Orthogonality:** `∫_a^{a+1} Re S_n(α) dα = Σ_{1 ≤ u < n, s(u) = s(n-u)} Λ(u)`. -/
theorem Jsum_eq_integral (n : ℕ) (a : ℝ) :
    ∫ α in a..a + 1, (D8Coverage.Sn n α).re = Jsum n := by
  simp_rw [Sn_re]
  rw [intervalIntegral.integral_finsetSum (fun u _ =>
    (by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine sum_congr rfl fun u _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_cos_int]
  congr 1
  unfold Dz
  by_cases h : s u = s (n - u)
  · simp [h]
  · have : (s u : ℤ) - s (n - u) ≠ 0 := by omega
    simp [h, this]

theorem psi_eq_Ico (n : ℕ) : ψ ((n : ℝ) - 1) = ∑ u ∈ Ico 1 n, Λ u := by
  rw [Chebyshev.psi, floor_sub_one]
  congr 1

theorem theta_eq_Ico (n : ℕ) :
    θ ((n : ℝ) - 1) = ∑ u ∈ Ico 1 n with u.Prime, Real.log u := by
  rw [Chebyshev.theta, floor_sub_one]
  congr 1

theorem primeSum_eq_Ico (n : ℕ) :
    D8Coverage.primeSum n = ∑ u ∈ Ico 1 n with u.Prime ∧ s u = s (n - u), Real.log u := by
  unfold D8Coverage.primeSum
  apply sum_congr _ (fun _ _ => rfl)
  ext u
  simp only [mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2.one_lt.le, h1⟩, h2, h3⟩
  · rintro ⟨⟨_, h1⟩, h2, h3⟩; exact ⟨h1, h2, h3⟩

/-- **Removal of the proper prime powers:** `Jsum n ≤ D8Coverage.primeSum n + ψ(n-1) - θ(n-1)`. -/
theorem Jsum_le (n : ℕ) : Jsum n ≤ D8Coverage.primeSum n + (ψ ((n : ℝ) - 1) - θ ((n : ℝ) - 1)) := by
  have hpt : ∀ u ∈ Ico 1 n, Λ u * (if s u = s (n - u) then 1 else 0) ≤
      (if u.Prime ∧ s u = s (n - u) then Real.log u else 0) +
        (Λ u - if u.Prime then Real.log u else 0) := by
    intro u _
    have hΛ : 0 ≤ Λ u := vonMangoldt_nonneg
    by_cases hp : u.Prime
    · rw [vonMangoldt_apply_prime hp] at hΛ ⊢
      by_cases hd : s u = s (n - u) <;> simp [hp, hd]
    · by_cases hd : s u = s (n - u) <;> simp [hp, hd, hΛ]
  calc Jsum n ≤ ∑ u ∈ Ico 1 n, ((if u.Prime ∧ s u = s (n - u) then Real.log u else 0) +
        (Λ u - if u.Prime then Real.log u else 0)) := sum_le_sum hpt
    _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← sum_filter, ← sum_filter, psi_eq_Ico,
          theta_eq_Ico, primeSum_eq_Ico]

/-- The proper prime powers below `n < 2^L`: `ψ(n-1) - θ(n-1) ≤ 2 √n L`. -/
theorem psi_sub_theta_le_L {n L : ℕ} (hn2 : 2 ≤ n) (hn : n < 2 ^ L) :
    ψ ((n : ℝ) - 1) - θ ((n : ℝ) - 1) ≤ 2 * Real.sqrt n * L := by
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnL : (n : ℝ) < 2 ^ L := by exact_mod_cast hn
  have h := Chebyshev.psi_sub_theta_le (x := (n : ℝ) - 1) (by linarith)
  have hs : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  have hl0 : 0 ≤ Real.log ((n : ℝ) - 1) := Real.log_nonneg (by linarith)
  have hl : Real.log ((n : ℝ) - 1) ≤ L := by
    calc Real.log ((n : ℝ) - 1) ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log (by linarith) (by linarith)
      _ = L * Real.log 2 := by rw [Real.log_pow]
      _ ≤ L * 1 := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg L)
          have := Real.log_two_lt_d9; linarith
      _ = L := mul_one _
  calc _ ≤ 2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) := h
    _ ≤ 2 * Real.sqrt n * L := by gcongr

/-- A lower bound for an interval integral from a bound on the absolute value. -/
theorem neg_le_integral {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, |f x| ≤ C) : -(C * (b - a)) ≤ ∫ x in a..b, f x := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := a) (b := b) (C := C)
    (fun x hx => by
      rw [Set.uIoc_of_le hab] at hx
      exact h x (Set.Ioc_subset_Icc_self hx))
  rw [abs_of_nonneg (by linarith : 0 ≤ b - a), Real.norm_eq_abs] at this
  linarith [neg_abs_le (∫ x in a..b, f x)]

/-! ## Part 4: the circle-method inequality for one `n` -/

/-- **The assembly inequality** (proof of Theorem `pvcc-thm:conjC-all-n` (b), Rows 3 and 4, and
Remark `rem:wg15-band`). For `K > 0` with `K² ≥ 2^34 · 11`, `L ≥ 3`, `η = K √(ln L/L) ≤ 1/8`,
`n ∈ [2^{L-1}, 2^L)`, Theorem N with constant `C_N`, the peak-0 bound
`Re ∫_{-η}^{η} S_n ≥ Z`, and `|S_n(1/2 + β)| ≤ M` for `|β| ≤ η`:
`Σ_{p<n, s(p)=s(n-p)} log p ≥ Z - max(C_N,0) n L^{10} e^{-11 (ln L/L)(L-2)} - 2ηM - 2√n L`. -/
theorem assembly_ineq {CN K Z M : ℝ} (hN : ThmNWith CN) (hK : 2 ^ 34 * 11 ≤ K ^ 2) (hK0 : 0 < K)
    {L n : ℕ} (hL : 3 ≤ L) (hn : InRange n L) (hη : eta K L ≤ 1 / 8)
    (hZ : Z ≤ (∫ α in (-(eta K L))..(eta K L), D8Coverage.Sn n α).re)
    (hM : ∀ β : ℝ, |β| ≤ eta K L → ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ M) :
    Z - max CN 0 * n * BN L - 2 * eta K L * M - 2 * Real.sqrt n * L ≤ D8Coverage.primeSum n := by
  set η := eta K L with hηdef
  have hη0 : 0 ≤ η := eta_nonneg hK0.le L
  have hn4 : 2 ≤ n := by
    have : 2 ^ 1 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hn.1; omega
  set B := max CN 0 * n * BN L with hB
  have hB0 : 0 ≤ B := by have := BN_nonneg L; positivity
  have hc := continuous_Sn n
  have hcr : Continuous fun α => (D8Coverage.Sn n α).re := Complex.continuous_re.comp hc
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun α => (D8Coverage.Sn n α).re) MeasureTheory.volume a b :=
    fun a b => hcr.intervalIntegrable a b
  -- orthogonality, split into five pieces
  have hJ := Jsum_eq_integral n (-η)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ η) (hi η _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi η (1 / 2 - η)) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (1 / 2 - η) (1 / 2 + η)) (hi _ _)] at hJ
  -- peak 0
  have h0 : (∫ α in (-η)..η, (D8Coverage.Sn n α).re) = (∫ α in (-η)..η, D8Coverage.Sn n α).re :=
    Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)
  -- band (Theorem N)
  have hband : ∀ α : ℝ, 2 * η ≤ distInt (2 * α) → |(D8Coverage.Sn n α).re| ≤ B := fun α hα =>
    (Complex.abs_re_le_norm _).trans (norm_Sn_band hN hK hL hn hα hK0.le)
  have m1 := neg_le_integral (f := fun α => (D8Coverage.Sn n α).re) (C := B) (by linarith : η ≤ 1 / 2 - η)
    (fun α hα => hband α (le_distInt 0 (by push_cast; linarith [hα.1])
      (by push_cast; linarith [hα.2])))
  have m2 := neg_le_integral (f := fun α => (D8Coverage.Sn n α).re) (C := B)
    (by linarith : 1 / 2 + η ≤ -η + 1)
    (fun α hα => hband α (le_distInt 1 (by push_cast; linarith [hα.1])
      (by push_cast; linarith [hα.2])))
  -- peak 1/2
  have mh := neg_le_integral (f := fun α => (D8Coverage.Sn n α).re) (C := M)
    (by linarith : 1 / 2 - η ≤ 1 / 2 + η)
    (fun α hα => by
      have := hM (α - 1 / 2) (by rw [abs_le]; constructor <;> linarith [hα.1, hα.2])
      rw [show 1 / 2 + (α - 1 / 2) = α by ring] at this
      exact (Complex.abs_re_le_norm _).trans this)
  -- prime powers
  have hpp := psi_sub_theta_le_L hn4 hn.2
  have hJle := Jsum_le n
  have hBsum : B * (1 / 2 - η - η) + B * (-η + 1 - (1 / 2 + η)) ≤ B := by nlinarith
  have hMsum : M * (1 / 2 + η - (1 / 2 - η)) = 2 * η * M := by ring
  linarith

/-! ## Part 5: the error terms are small for large `L` -/

theorem tendsto_eta (K : ℝ) : Tendsto (fun L : ℕ => eta K L) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ => K * Real.sqrt (Real.log x / x)) atTop (𝓝 0) := by
    simpa using (h1.sqrt).const_mul K
  exact h2.comp tendsto_natCast_atTop_atTop

theorem tendsto_exp_log_quarter (c : ℝ) :
    Tendsto (fun L : ℕ => c * Real.exp (-(Real.log L / 4))) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.exp (-(Real.log x / 4))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num)))
  simpa using (h.comp tendsto_natCast_atTop_atTop).const_mul c

/-- `L^{10} e^{-11 (ln L/L)(L-2)} √L ≤ L^{-1/4}` for `L ≥ 88`. -/
theorem BN_mul_sqrt_le {L : ℕ} (hL : 88 ≤ L) :
    BN L * Real.sqrt L ≤ Real.exp (-(Real.log L / 4)) := by
  have hLr : (88 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  set l := Real.log L with hl
  have hl0 : 0 ≤ l := Real.log_natCast_nonneg L
  have e1 : (L : ℝ) ^ 10 = Real.exp (10 * l) := by
    rw [hl, show (10 : ℝ) * Real.log L = ((10 : ℕ) : ℝ) * Real.log L by norm_num,
      ← Real.log_pow, Real.exp_log (by positivity)]
  have e2 : Real.sqrt L = Real.exp (l / 2) := by
    rw [hl, ← Real.log_sqrt hL0.le, Real.exp_log (Real.sqrt_pos.2 hL0)]
  unfold BN
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have e3 : 11 * (l / L) * ((L : ℝ) - 2) = 11 * l - 22 * (l / L) := by field_simp; ring
  have e4 : l / L ≤ l / 88 := div_le_div_of_nonneg_left hl0 (by norm_num) hLr
  rw [e3]
  linarith

theorem eventually_pow_le : ∀ᶠ L : ℕ in atTop, (2 * 10 ^ 6 : ℝ) * (L : ℝ) ^ 3 ≤ 2 ^ L := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)
  filter_upwards [(tendsto_order.1 h).2 (1 / (2 * 10 ^ 6)) (by norm_num)] with L hL
  have h2 : (0 : ℝ) < 2 ^ L := by positivity
  rw [div_lt_iff₀ h2] at hL
  nlinarith

/-- The proper prime powers are small: `2 √n L ≤ 0.003 n/√L` when `2·10^6 L³ ≤ 2^L`. -/
theorem pp_small {n L : ℕ} (hL : 1 ≤ L) (hn : InRange n L)
    (h : (2 * 10 ^ 6 : ℝ) * (L : ℝ) ^ 3 ≤ 2 ^ L) :
    2 * Real.sqrt n * L ≤ 0.003 * n / Real.sqrt L := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hn1 : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hn.1
  have hpow : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hnL : (10 ^ 6 : ℝ) * (L : ℝ) ^ 3 ≤ n := by linarith
  set r := Real.sqrt L with hr
  set t := Real.sqrt n with ht
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = L := Real.sq_sqrt (by linarith)
  have ht2 : t ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have key : 2 * r ^ 3 ≤ 0.003 * t := by
    have hsq : (2 * r ^ 3) ^ 2 ≤ (0.003 * t) ^ 2 := by
      have : (2 * r ^ 3) ^ 2 = 4 * (r ^ 2) ^ 3 := by ring
      rw [this, mul_pow, ht2, hr2]
      have : (0 : ℝ) ≤ (L : ℝ) ^ 3 := by positivity
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hsq
  rw [le_div_iff₀ hr0, ← hr2, ← ht2]
  nlinarith

/-- The errors from Theorem N, the peak at `1/2` and the prime powers are at most
`0.009 n/√L` for large `L`, when `|S_n(1/2+β)| ≤ M` with `2ηM ≤ 0.003 n/√L`. -/
theorem final_bound {CN K Z M : ℝ} (hN : ThmNWith CN) (hK : 2 ^ 34 * 11 ≤ K ^ 2) (hK0 : 0 < K)
    {L n : ℕ} (hL : 88 ≤ L) (hn : InRange n L) (hη : eta K L ≤ 1 / 8)
    (hZ : Z ≤ (∫ α in (-(eta K L))..(eta K L), D8Coverage.Sn n α).re)
    (hM : ∀ β : ℝ, |β| ≤ eta K L → ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ M)
    (hMs : 2 * eta K L * M ≤ 0.003 * n / Real.sqrt L)
    (hCN : max CN 0 * Real.exp (-(Real.log L / 4)) ≤ 0.003)
    (hpow : (2 * 10 ^ 6 : ℝ) * (L : ℝ) ^ 3 ≤ 2 ^ L) :
    Z - 0.009 * n / Real.sqrt L ≤ D8Coverage.primeSum n := by
  have h := assembly_ineq hN hK hK0 (by omega) hn hη hZ hM
  have hpp := pp_small (by omega) hn hpow
  have hr0 : 0 < Real.sqrt L := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < L))
  have hB : max CN 0 * n * BN L ≤ 0.003 * n / Real.sqrt L := by
    rw [le_div_iff₀ hr0]
    have h1 := BN_mul_sqrt_le hL
    have h2 : max CN 0 * (BN L * Real.sqrt L) ≤ 0.003 :=
      (mul_le_mul_of_nonneg_left h1 (le_max_right _ _)).trans hCN
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc max CN 0 * n * BN L * Real.sqrt L = n * (max CN 0 * (BN L * Real.sqrt L)) := by ring
      _ ≤ n * 0.003 := mul_le_mul_of_nonneg_left h2 hn0
      _ = 0.003 * n := by ring
  have : (0.009 : ℝ) * n / Real.sqrt L =
      0.003 * n / Real.sqrt L + 0.003 * n / Real.sqrt L + 0.003 * n / Real.sqrt L := by ring
  linarith

/-! ## Part 6: Target 1 — the assembly through Theorems N and Z -/

theorem sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x :=
  Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

/-- **`AssemblyNZ` with `K > 0`.** `D8Coverage.AssemblyNZ` quantifies over every real `K` with
`K² ≥ 2^34 · 11`, including `K < 0`, for which `NearHalf n L K C` is vacuous; in that form it is
false (`not_assemblyNZ`). The paper uses only `K = 2^17 · 11^{1/2}` and `K = 5 · 10^5`. -/
def AssemblyNZpos : Prop :=
  ∀ K C : ℝ, 0 < K → 2 ^ 34 * 11 ≤ K ^ 2 → 0 ≤ C →
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NearHalf n L K C → ConjCBound n L

/-- The quantitative form used in both targets: for `K > 0` with `K² ≥ 2^34·11` and any bound `M`
at the peak `1/2` with `2ηM ≤ 0.003 n/√L`, Theorem N and Corollary Z give
`Σ log p ≥ 0.101 n/√L` for large `L`. -/
theorem assembly_eventually {CN K : ℝ} (hN : ThmNWith CN) (hZ : CorZ)
    (hK0 : 0 < K) (hK : 2 ^ 34 * 11 ≤ K ^ 2) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, eta K L ≤ 0.04 ∧ ∀ n : ℕ, InRange n L → ∀ M : ℝ,
      (∀ β : ℝ, |β| ≤ eta K L → ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ M) →
      2 * eta K L * M ≤ 0.003 * n / Real.sqrt L →
      0.101 * (n : ℝ) / Real.sqrt L ≤ D8Coverage.primeSum n := by
  obtain ⟨LZ, hLZ⟩ := hZ K hK0
  have ev1 := (tendsto_order.1 (tendsto_eta K)).2 0.04 (by norm_num)
  have ev2 := (tendsto_order.1 (tendsto_exp_log_quarter (max CN 0))).2 0.003 (by norm_num)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ((((eventually_ge_atTop 88).and
    (eventually_ge_atTop LZ)).and (ev1.and ev2)).and eventually_pow_le)
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨⟨⟨h88, hLZL⟩, hη, hCN⟩, hpow⟩ := hL₀ L hL
  refine ⟨hη.le, fun n hn M hM hMs => ?_⟩
  have hZn := hLZ L hLZL n hn
  have h := final_bound hN hK hK0 h88 hn (by linarith) hZn hM hMs hCN.le hpow
  have : (0.101 : ℝ) * n / Real.sqrt L = 0.11 * n / Real.sqrt L - 0.009 * n / Real.sqrt L := by
    ring
  linarith

/-- **Paper: D8 Section 6.4, proof of Theorem `pvcc-thm:conjC-all-n` (b), Rows 3 and 4, last
step** ("In both cases `K² ≥ 2^34·11`, so on `‖2α‖ ≥ 2η` Theorem N gives `|S_n(α)| ≤ C_N n L^{-1}`;
with Corollary Z, integration over `α ∈ [0,1)` and removal of the proper prime powers give
`Σ log p ≥ 0.11 n/√L - O(C_N n/L + n^{1/2} L) ≥ 0.05 n/√L`"). From Theorem N (any constant) and
Corollary Z, for every `K > 0`. Covered: orthogonality, the split of `[-η, 1-η)` into the two
peaks and the two bands, Theorem N with `x = n-1`, `Q = L`, `ϑ = 0`, the prime powers (Mathlib's
`ψ - θ ≤ 2√x log x`) and all asymptotics. -/
theorem assemblyNZpos_of (hN : ThmN) (hZ : CorZ) : AssemblyNZpos := by
  intro K C hK0 hK hC
  obtain ⟨CN, hNW, -⟩ := hN
  obtain ⟨L₀, hL₀⟩ := assembly_eventually hNW hZ hK0 hK
  have ev := (tendsto_order.1 (((tendsto_eta K).const_mul 2).mul_const C)).2 0.003
    (by norm_num)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 ev
  refine ⟨max (max L₀ L₁) 1, fun L hL n hn hhalf => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨hL0, hL1⟩, hL1'⟩ := hL
  have hsmall : 2 * eta K L * C < 0.003 := by simpa [mul_assoc] using hL₁ L hL1
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1'
  have hr0 : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hMs : 2 * eta K L * (C * n / (L : ℝ) ^ 2) ≤ 0.003 * n / Real.sqrt L := by
    have hsq : Real.sqrt L ≤ (L : ℝ) ^ 2 :=
      (sqrt_le_self_of_one_le hLr).trans (by nlinarith)
    have h1 : (n : ℝ) / (L : ℝ) ^ 2 ≤ n / Real.sqrt L := div_le_div_of_nonneg_left hn0 hr0 hsq
    have h2 : 0 ≤ 2 * eta K L * C := by have := eta_nonneg hK0.le L; positivity
    calc 2 * eta K L * (C * n / (L : ℝ) ^ 2) = (2 * eta K L * C) * (n / (L : ℝ) ^ 2) := by ring
      _ ≤ 0.003 * (n / Real.sqrt L) := mul_le_mul hsmall.le h1 (by positivity) (by norm_num)
      _ = 0.003 * n / Real.sqrt L := by ring
  have h := (hL₀ L hL0).2 n hn _ hhalf hMs
  unfold ConjCBound
  have : (0.05 : ℝ) * n / Real.sqrt L ≤ 0.101 * n / Real.sqrt L :=
    div_le_div_of_nonneg_right (by nlinarith) hr0.le
  linarith

/-- Target 1 with Theorem N discharged (`D8TheoremNI.thmN`): Corollary Z alone gives the
assembly. -/
theorem assemblyNZpos_of_corZ (hZ : CorZ) : AssemblyNZpos :=
  assemblyNZpos_of D8TheoremNI.thmN hZ

/-! ## Part 7: `D8Coverage.AssemblyNZ` as stated is false -/

/-- For odd `p ≤ 2^m`: `s(p) + s(2^m - p) = m + 1`. -/
theorem s_add_s_two_pow_sub_odd {m p : ℕ} (hp : Odd p) (hpm : p ≤ 2 ^ m) :
    s p + s (2 ^ m - p) = m + 1 := by
  have h1 := s_pred_of_odd hp
  have hp1 : 1 ≤ p := hp.pos
  have h2 := s_complement (m := m) (c := p - 1) (by omega)
  rw [show 2 ^ m - 1 - (p - 1) = 2 ^ m - p by omega] at h2
  omega

/-- For `k ≥ 2` no prime `p < 4^k` has `s(p) = s(4^k - p)`. -/
theorem primeSum_four_pow {k : ℕ} (hk : 2 ≤ k) : D8Coverage.primeSum (2 ^ (2 * k)) = 0 := by
  unfold D8Coverage.primeSum
  apply sum_eq_zero
  intro p hp
  simp only [mem_filter, mem_range] at hp
  obtain ⟨hpn, hpp, hps⟩ := hp
  exfalso
  rcases hpp.eq_two_or_odd' with h2 | hodd
  · subst h2
    have := s_two_pow_sub_two (z := 2 * k) (by omega)
    have hs2 : s 2 = 1 := by decide
    omega
  · have := s_add_s_two_pow_sub_odd (m := 2 * k) hodd hpn.le
    omega

/-- **`D8Coverage.AssemblyNZ` is false as stated.** With `K = -2^19` (so `K² = 2^38 ≥ 2^34·11`)
the hypothesis `NearHalf n L K 0` is vacuous for `L ≥ 2`, so `AssemblyNZ` would give
`Σ log p ≥ 0.05 n/√L` for every large `n`, which fails at `n = 4^k` (the excluded family:
`primeSum (4^k) = 0`). The intended statement is `AssemblyNZpos` (`K > 0`). -/
theorem not_assemblyNZ : ¬ AssemblyNZ := by
  intro hA
  obtain ⟨L₀, hL₀⟩ := hA (-(2 ^ 19)) 0 (by norm_num) le_rfl
  set k := L₀ + 2
  have hL := hL₀ (2 * k + 1) (by omega) (2 ^ (2 * k))
    ⟨by simp, Nat.pow_lt_pow_right (by norm_num) (by omega)⟩
    (by
      intro β hβ
      exfalso
      have hL2 : (2 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        have : 2 ≤ 2 * k + 1 := by omega
        exact_mod_cast this
      have hlog : 0 < Real.log ((2 * k + 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
      have hsq : 0 < Real.sqrt (Real.log ((2 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) :=
        Real.sqrt_pos.2 (div_pos hlog (by linarith))
      have := abs_nonneg β
      nlinarith)
  unfold ConjCBound at hL
  rw [primeSum_four_pow (by omega)] at hL
  have hn : (0 : ℝ) < ((2 ^ (2 * k) : ℕ) : ℝ) := by positivity
  have hr : 0 < Real.sqrt ((2 * k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have : 0 < 0.05 * ((2 ^ (2 * k) : ℕ) : ℝ) / Real.sqrt ((2 * k + 1 : ℕ) : ℝ) := by positivity
  linarith

/-! ## Part 8: Target 2 — Remark `rem:wg15-band` -/

/-- **Theorems W5 and W14 through Corollary WS (`thm:wg15-W5`, `thm:wg15-W14`, `cor:wg15-WS`),
for one `A ∈ ℕ`, `A ≥ 1`, combined.** Corollary WS: "If `[L/2, 0.74L)` contains at least
`2^39 (A+13)(ln L)^2` transitions of `n` and `L ≥ L₀(A)`, the hypothesis of Theorem W5 or of
Theorem W14 holds"; the conclusion of both theorems is "`|S(n; 1/2+δ)| ≤ n L^{-A}` for all
`|δ| ≤ 0.04`". Here `S(n; α) = Σ_{u ≤ n-1} Λ(u) e(α D(u))` is `D8Coverage.Sn`, and transitions are
counted as in Section 5 (`Tp`, positions `p ∈ [0, L-2]`). Main text D8 §5, proved modulo cited
inputs; work package D8-W. -/
def WSNearHalf (A : ℕ) : Prop :=
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L →
    2 ^ 39 * ((A : ℝ) + 13) * Real.log L ^ 2 ≤ (Tp n L ((L : ℝ) / 2) (0.74 * L) : ℝ) →
    ∀ δ : ℝ, |δ| ≤ 0.04 → ‖D8Coverage.Sn n (1 / 2 + δ)‖ ≤ n / (L : ℝ) ^ A

/-- **Paper: D8 Remark `rem:wg15-band`** (label `rem:wg15-band`): "With the band and peak-0
estimates of Section 3 (Theorem N …; Theorem Z with Corollary Z …), Theorems W5, W14 with `A = 1`
give `Σ_{p<n, s(p)=s(n-p)} log p ≥ 0.1 n/√L`". From Theorems W5/W14 + Corollary WS at `A = 1`
(`WSNearHalf 1`), Theorem N and Corollary Z, the hypothesis `CorWSBand` of
`D8Coverage.conjC_every_large_n` follows. The peak-0 window is `η = 2^19 √(ln L/L)`. -/
theorem corWSBand_of (hN : ThmN) (hZ : CorZ) (hW : WSNearHalf 1) : CorWSBand := by
  obtain ⟨CN, hNW, -⟩ := hN
  have hK : (2 : ℝ) ^ 34 * 11 ≤ (2 ^ 19) ^ 2 := by norm_num
  obtain ⟨L₀, hL₀⟩ := assembly_eventually hNW hZ (by norm_num : (0 : ℝ) < 2 ^ 19) hK
  obtain ⟨L₁, hL₁⟩ := hW
  have ev := (tendsto_order.1 ((tendsto_eta (2 ^ 19)).const_mul 2)).2 0.003 (by norm_num)
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1 ev
  refine ⟨max (max L₀ L₁) (max L₂ 1), fun L hL n hn hT => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨hL0, hL1⟩, hL2, hL1'⟩ := hL
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1'
  have hr0 : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨hη, h⟩ := hL₀ L hL0
  have hT' : 2 ^ 39 * (((1 : ℕ) : ℝ) + 13) * Real.log L ^ 2 ≤ (Tp n L ((L : ℝ) / 2) (0.74 * L) : ℝ) := by
    unfold cWS at hT; norm_num at hT ⊢; linarith
  have hM : ∀ β : ℝ, |β| ≤ eta (2 ^ 19) L → ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ n / (L : ℝ) :=
    fun β hβ => by simpa using hL₁ L hL1 n hn hT' β (hβ.trans hη)
  have hsmall : 2 * eta (2 ^ 19) L < 0.003 := hL₂ L hL2
  have hMs : 2 * eta (2 ^ 19) L * (n / (L : ℝ)) ≤ 0.003 * n / Real.sqrt L := by
    have h1 : (n : ℝ) / L ≤ n / Real.sqrt L :=
      div_le_div_of_nonneg_left hn0 hr0 (sqrt_le_self_of_one_le hLr)
    have h2 : 0 ≤ 2 * eta (2 ^ 19) L := by have := eta_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 19) L; positivity
    calc 2 * eta (2 ^ 19) L * (n / (L : ℝ)) ≤ 0.003 * (n / Real.sqrt L) :=
          mul_le_mul hsmall.le h1 (by positivity) (by norm_num)
      _ = 0.003 * n / Real.sqrt L := by ring
  have h' := h n hn _ hM hMs
  have : (0.1 : ℝ) * n / Real.sqrt L ≤ 0.101 * n / Real.sqrt L :=
    div_le_div_of_nonneg_right (by nlinarith) hr0.le
  linarith

/-! ## Part 9: Theorem `pvcc-thm:conjC-all-n` (b) with the corrected assembly -/

/-- **Paper: D8 Section 6.4, Theorem `pvcc-thm:conjC-all-n` (b)**, as
`D8Coverage.conjC_every_large_n` but with `AssemblyNZpos` (proved here from Corollary Z and the
Lean-checked Theorem N) in place of the false `AssemblyNZ`, and with Row 2 from Theorems W5/W14
(`WSNearHalf 1`) in place of `CorWSBand`. Remaining hypotheses: `ThmRpoly`, `WSNearHalf 1`,
`CorB2`, `MidBand`, `Residual`, `CorZ`. -/
theorem conjC_every_large_n' (κ C_IV C₄ : ℝ) (T₂ : ℕ → ℝ)
    (hT₂ : ∃ L₁ : ℕ, ∀ L ≥ L₁, T₂ L ≤ C_IV * Real.log L ^ 4)
    (h1 : ThmRpoly κ) (hW : WSNearHalf 1) (h3 : CorB2 T₂) (h4 : MidBand (C_IV + 1) C₄)
    (h5 : Residual κ (C_IV + 1) C₄) (hZ : CorZ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n → ConjCBound n L := by
  have hA := assemblyNZpos_of_corZ hZ
  obtain ⟨Lc, hc⟩ := coverage κ C_IV C₄ T₂ hT₂
  obtain ⟨L1, h1⟩ := h1
  obtain ⟨L2, h2⟩ := corWSBand_of D8TheoremNI.thmN hZ hW
  obtain ⟨L3, h3⟩ := h3
  obtain ⟨C, hC, L4, h4⟩ := h4
  obtain ⟨L5, h5⟩ := h5
  have hK3 : (2 : ℝ) ^ 34 * 11 ≤ (2 ^ 17 * Real.sqrt 11) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hK4 : (2 : ℝ) ^ 34 * 11 ≤ (5 * 10 ^ 5) ^ 2 := by norm_num
  obtain ⟨LA3, hA3⟩ := hA _ 4 (by positivity) hK3 (by norm_num)
  obtain ⟨LA4, hA4⟩ := hA _ C (by norm_num) hK4 hC
  refine ⟨max (max (max Lc L1) (max L2 L3)) (max (max L4 L5) (max (max LA3 LA4) 1)), ?_⟩
  intro L hL n hn hne
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨⟨hLc, hL1⟩, hL2, hL3⟩, ⟨hL4, hL5⟩, ⟨hLA3, hLA4⟩, hL1'⟩ := hL
  rcases hc L hLc n with r | r | r | r | r
  · exact row1_bound hL1' hn.2 (h1 L hL1 n hn hne r)
  · exact row2_bound hL1' (h2 L hL2 n hn (row2_imp_WS r))
  · have r' := row3_imp_Tp r
    exact hA3 L hLA3 n hn (h3 L hL3 n hn r'.1 r'.2)
  · exact hA4 L hLA4 n hn (h4 L hL4 n hn r.1 r.2)
  · exact h5 L hL5 n hn r

#print axioms assemblyNZpos_of
#print axioms assemblyNZpos_of_corZ
#print axioms not_assemblyNZ
#print axioms corWSBand_of
#print axioms conjC_every_large_n'

end DigitSums.D8Assembly
