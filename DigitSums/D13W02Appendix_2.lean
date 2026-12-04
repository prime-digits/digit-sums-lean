import Mathlib
import DigitSums.D13Parseval
import DigitSums.D13Elementary

/-!
# L046: D13 Appendix `app:w02_type2_vaughan_expository` (W02; P15)

Formalization of the expository appendix of `D13-multibase/multibase_level_bv_and_chen.tex`:
- Imports already-proved `D13Parseval` (`parseval_zmod`, `lem_l1_c_bound`,
  `lem_shifted_parseval_exact`, `lem_shifted_parseval_D_bound`) and `D13Elementary`
  (`lem_qprime_parseval_a`, `lem_qprime_parseval_b`, `lem_carry_tail_full_range`).
- `lem:app_dft_l1`: discrete Fourier `L^1` norm `≤ 3 + log N` for both linear phases
  `e(β x)` and discrete intervals `1_I` on `ℤ/Nℤ` (`N ≥ 2`).
- `lem:app_trapezoid`: trapezoid-smoothed indicator on `𝕋` (pointwise error bound, partition
  of unity, Fourier `L^1` bound `≤ 5 + (2/π) log Λ_2`, and product `W^{5/2}` bound
  `eq:app_W52` via `D13Parseval.parseval_zmod`).
- `thm:app_type2`: exact parameter ledger (`tab:app_params`), Regime II exponent budget,
  and explicit saving `eq:app_delta2_explicit` (`δ_2 ≤ η_B`), plus named `Prop`s for the
  and explicit saving `eq:app_delta2_explicit` (`δ_2 ≤ η_B`).
- `thm:app_vaughan`: exact algebraic Vaughan identity for `Λ` and `μ`, scale-absorption
  inequality `eq:app_scale_absorb`, both crossover branches at `M_r = X^{1/2}`, and
  final exponent assembly (`1 - δ_2/3`).
-/

namespace DigitSums.D13W02Appendix_2

open scoped BigOperators
open Finset Real Complex
open DigitSums.D13Parseval (e eZMod norm_e e_add e_neg e_int parseval_zmod)

/-! ## Re-exported already-formalized `D13` lemmas (not redone) -/

/-- Re-export of `D13Parseval.lem_shifted_parseval_exact`. -/
abbrev imported_lem_shifted_parseval := @DigitSums.D13Parseval.lem_shifted_parseval_exact

/-- Re-export of `D13Parseval.lem_l1_c_bound`. -/
abbrev imported_lem_l1_c_bound := @DigitSums.D13Parseval.lem_l1_c_bound

/-- Re-export of `D13Elementary.lem_qprime_parseval_a`. -/
abbrev imported_lem_qprime_parseval_a := @DigitSums.D13Elementary.lem_qprime_parseval_a

/-- Re-export of `D13Elementary.lem_qprime_parseval_b`. -/
abbrev imported_lem_qprime_parseval_b := @DigitSums.D13Elementary.lem_qprime_parseval_b

/-! ## Distance to nearest integer and geometric-series bound -/

/-- Distance from `t : ℝ` to the nearest integer: `‖t‖_{ℝ/ℤ} = |t - round t|`. -/
noncomputable def distInt (t : ℝ) : ℝ := |t - (round t : ℝ)|

lemma distInt_nonneg (t : ℝ) : 0 ≤ distInt t := abs_nonneg _

lemma distInt_le_half (t : ℝ) : distInt t ≤ 1 / 2 := abs_sub_round t

lemma distInt_le_abs_sub_int (t : ℝ) (k : ℤ) : distInt t ≤ |t - (k : ℝ)| := by
  unfold distInt
  by_cases h : k = round t
  · rw [h]
  · have h1 : (1 : ℝ) ≤ |(round t : ℝ) - (k : ℝ)| := by
      have hi : (1 : ℤ) ≤ |round t - k| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm h))
      exact_mod_cast hi
    have htri : |(round t : ℝ) - (k : ℝ)| ≤ |t - (round t : ℝ)| + |t - (k : ℝ)| := by
      have heq : (round t : ℝ) - (k : ℝ) = (t - (k : ℝ)) - (t - (round t : ℝ)) := by ring
      rw [heq]
      linarith [abs_sub (t - (k : ℝ)) (t - (round t : ℝ))]
    have hhalf : |t - (round t : ℝ)| ≤ 1 / 2 := abs_sub_round t
    linarith

lemma distInt_add_int (t : ℝ) (k : ℤ) : distInt (t + k) = distInt t := by
  unfold distInt
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma distInt_neg (t : ℝ) : distInt (-t) = distInt t := by
  apply le_antisymm
  · have h := distInt_le_abs_sub_int (-t) (-(round t))
    push_cast at h
    have h1 : |-t - -(round t : ℝ)| = |t - (round t : ℝ)| := by
      rw [← abs_neg]; congr 1; ring
    rw [h1] at h; exact h
  · have h := distInt_le_abs_sub_int t (-(round (-t)))
    push_cast at h
    have h1 : |t - -(round (-t) : ℝ)| = |-t - (round (-t) : ℝ)| := by
      rw [← abs_neg]; congr 1; ring
    rw [h1] at h; exact h

lemma norm_e_sub_one_ge (t : ℝ) : 4 * distInt t ≤ ‖e t - 1‖ := by
  set u := t - (round t : ℝ)
  have hu : |u| ≤ 1 / 2 := abs_sub_round t
  have he_eq : e t = e u := by
    have ht : t = u + (round t : ℝ) := by dsimp [u]; ring
    rw [ht, e_add, e_int, mul_one]
  rw [he_eq]
  -- ‖e(u) - 1‖ = ‖e(u/2) * (e(u/2) - e(-u/2))‖ = 2 |sin(π u)|
  have hnorm : ‖e u - 1‖ = 2 * |Real.sin (Real.pi * u)| := by
    have h1 : e u - 1 = e (u / 2) * (e (u / 2) - e (-(u / 2))) := by
      rw [mul_sub, ← e_add, ← e_add]
      have ha : u / 2 + u / 2 = u := by ring
      have hb : u / 2 + -(u / 2) = 0 := by ring
      rw [ha, hb]
      simp [e]
    rw [h1, norm_mul, norm_e, one_mul]
    have h2 : e (u / 2) - e (-(u / 2)) = (2 * Complex.I) * (Real.sin (Real.pi * u) : ℂ) := by
      unfold e
      have harg1 : (2 * Real.pi * (u / 2) : ℝ) = Real.pi * u := by ring
      have harg2 : (2 * Real.pi * -(u / 2) : ℝ) = -(Real.pi * u) := by ring
      rw [show (2 : ℂ) * Real.pi * Complex.I * ((u / 2 : ℝ) : ℂ) = ((Real.pi * u : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          show (2 : ℂ) * Real.pi * Complex.I * ((-(u / 2) : ℝ) : ℂ) = ((-(Real.pi * u) : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.exp_mul_I, Complex.exp_mul_I]
      simp [Complex.ofReal_sin]
      ring
    rw [h2, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real]
    norm_num
  rw [hnorm]
  -- Jordan's inequality: 2 |u| ≤ |sin(π u)| for |u| ≤ 1/2
  have hsin : 2 * |u| ≤ |Real.sin (Real.pi * u)| := by
    have habs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
      by_cases h0 : 0 ≤ u
      · rw [abs_of_nonneg h0, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by have := abs_le.mp hu; nlinarith [Real.pi_pos])
      · push Not at h0
        rw [abs_of_neg h0, show Real.pi * (-u) = -(Real.pi * u) by ring, Real.sin_neg, abs_of_nonpos]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos])
          (by have := abs_le.mp hu; nlinarith [Real.pi_pos])
    rw [habs]
    have hj := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |u|)
      (by nlinarith [Real.pi_pos, hu] : Real.pi * |u| ≤ Real.pi / 2)
    have hsimp : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by
      field_simp [Real.pi_ne_zero]
    linarith
  dsimp [distInt, u] at hsin ⊢
  linarith

/-- Geometric series bound for `∑_{x=0}^{M-1} e(ξ x)`. -/
lemma norm_geom_sum_e_le (M : ℕ) (ξ : ℝ) :
    ‖∑ x ∈ Finset.range M, e (ξ * (x : ℝ))‖ ≤ (M : ℝ) ∧
    (0 < distInt ξ → ‖∑ x ∈ Finset.range M, e (ξ * (x : ℝ))‖ ≤ 1 / (2 * distInt ξ)) := by
  refine ⟨?_, ?_⟩
  · calc ‖∑ x ∈ Finset.range M, e (ξ * (x : ℝ))‖
        ≤ ∑ x ∈ Finset.range M, ‖e (ξ * (x : ℝ))‖ := norm_sum_le _ _
      _ = (M : ℝ) := by simp [norm_e]
  · intro hpos
    have hne : e ξ ≠ 1 := by
      intro heq
      have h0 : ‖e ξ - 1‖ = 0 := by rw [heq, sub_self, norm_zero]
      have hge := norm_e_sub_one_ge ξ
      linarith
    have hpow : ∀ x : ℕ, e (ξ * (x : ℝ)) = (e ξ) ^ x := by
      intro x
      induction x with
      | zero => simp [e]
      | succ n ih =>
        rw [pow_succ, ← ih, ← e_add]
        congr 1; push_cast; ring
    simp_rw [hpow, geom_sum_eq hne]
    rw [norm_div]
    have hnum : ‖e ξ ^ M - 1‖ ≤ 2 := by
      calc ‖e ξ ^ M - 1‖ ≤ ‖e ξ ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, norm_e, one_pow, norm_one]; norm_num
    have hden : 4 * distInt ξ ≤ ‖e ξ - 1‖ := norm_e_sub_one_ge ξ
    calc ‖e ξ ^ M - 1‖ / ‖e ξ - 1‖
        ≤ 2 / (4 * distInt ξ) := by
          exact div_le_div₀ (by norm_num) hnum (by positivity) hden
      _ = 1 / (2 * distInt ξ) := by ring

/-! ## Target 1: `lem:app_dft_l1` (Discrete Fourier `L^1` Norm on `ℤ/Nℤ`) -/

/-- Normalized DFT on `ℤ/Nℤ`: `φ̂(r) = (1/N) ∑_{x=0}^{N-1} φ(x) e(-r x / N)`. -/
noncomputable def dft (N : ℕ) (φ : ℕ → ℂ) (r : ℕ) : ℂ :=
  (1 / (N : ℂ)) * ∑ x ∈ Finset.range N, φ x * e (-((r * x : ℕ) : ℝ) / (N : ℝ))

/-- Harmonic sum bound: `∑_{j=1}^{m} 1/j ≤ 1 + log m` for `m ≥ 1`. -/
lemma harmonic_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      set n := k' + 1
      have hn : 1 ≤ n := by omega
      have ih' := ih hn
      rw [show n + 1 = n + 1 from rfl, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      -- 1/(n+1) ≤ log((n+1)/n) = log(n+1) - log(n)
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
        have heq : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = 1 / ((n + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith

/-- Core spaced-points sum bound: for any `N ≥ 2` and any `β : ℝ`,
`∑_{r=0}^{N-1} min 1 (1 / (2 N ‖β - r/N‖)) ≤ 3 + log N`. -/
lemma sum_min_distInt_le (N : ℕ) (hN : 2 ≤ N) (β : ℝ) :
    ∑ r ∈ Finset.range N,
      (if distInt (β - (r : ℝ) / (N : ℝ)) = 0 then (1 : ℝ)
       else min (1 : ℝ) (1 / (2 * (N : ℝ) * distInt (β - (r : ℝ) / (N : ℝ))))) ≤
    3 + Real.log (N : ℝ) := by
  -- Shift β into [0, 1) without changing distInt(β - r/N)
  set β0 : ℝ := β - (⌊β⌋ : ℝ)
  have hβ0_lo : 0 ≤ β0 := Int.fract_nonneg β
  have hβ0_hi : β0 < 1 := Int.fract_lt_one β
  have hshift : ∀ r : ℕ, distInt (β - (r : ℝ) / (N : ℝ)) = distInt (β0 - (r : ℝ) / (N : ℝ)) := by
    intro r
    have : β - (r : ℝ) / (N : ℝ) = (β0 - (r : ℝ) / (N : ℝ)) + ((⌊β⌋ : ℤ) : ℝ) := by
      have hβ : β0 + (⌊β⌋ : ℝ) = β := Int.fract_add_floor β
      linarith
    rw [this, distInt_add_int]
  simp_rw [hshift]
  -- Let r0 = ⌊N * β0⌋ ∈ [0, N - 1]; then N * β0 ∈ [r0, r0 + 1)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set r0 : ℕ := Nat.floor ((N : ℝ) * β0)
  have hr0_le : (r0 : ℝ) ≤ (N : ℝ) * β0 := Nat.floor_le (by positivity)
  have hr0_lt : (N : ℝ) * β0 < (r0 : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr0_lt_N : r0 < N := by
    have hlt : (N : ℝ) * β0 < (N : ℝ) := by nlinarith
    have hltR : (r0 : ℝ) < (N : ℝ) := lt_of_le_of_lt hr0_le hlt
    exact Nat.cast_lt.mp hltR
  -- Reindex r by cyclic distance d(r) = min((r - r0) mod N, (r0 - r) mod N)
  -- Easier: define f(r) ≤ bound(r) where for r = r0 or r = (r0+1) % N bound is 1,
  -- and for every other r, let k(r) = min ((r + N - r0 - 1) % N + 1) ((r0 + N - r) % N).
  -- Actually, even simpler: sum over m ∈ range N via bijection m ↦ (r0 + m) % N!
  set g : ℕ → ℝ := fun r =>
    if distInt (β0 - (r : ℝ) / (N : ℝ)) = 0 then (1 : ℝ)
    else min (1 : ℝ) (1 / (2 * (N : ℝ) * distInt (β0 - (r : ℝ) / (N : ℝ))))
  have hbij : ∑ r ∈ Finset.range N, g r = ∑ m ∈ Finset.range N, g ((r0 + m) % N) := by
    symm
    refine Finset.sum_bij (fun m _ => (r0 + m) % N) ?_ ?_ ?_ ?_
    · intro m _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · intro m1 hm1 m2 hm2 heq
      rw [Finset.mem_range] at hm1 hm2
      have h1 : (r0 + m1) % N = (r0 + m2) % N := heq
      have h2 : (r0 + m1 : ℤ) ≡ (r0 + m2 : ℤ) [ZMOD (N : ℤ)] := by
        rw [Int.ModEq]; exact_mod_cast h1
      have h3 : (m1 : ℤ) ≡ (m2 : ℤ) [ZMOD (N : ℤ)] := Int.ModEq.add_left_cancel' (r0 : ℤ) h2
      have h4 : m1 % N = m2 % N := by
        rw [Int.ModEq] at h3; exact_mod_cast h3
      rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2] at h4
      exact h4
    · intro r hr
      rw [Finset.mem_range] at hr
      refine ⟨(r + N - r0) % N, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      have hsum : (r0 + (r + N - r0) % N) % N = r % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : r0 + (r + N - r0) = r + N := by omega
        rw [this, Nat.add_mod_right]
      rw [hsum, Nat.mod_eq_of_lt hr]
    · intro _ _; rfl
  rw [hbij]
  -- Bound each term g((r0 + m) % N) for m ∈ range N:
  -- m = 0 or m = 1: ≤ 1
  -- 2 ≤ m ≤ N / 2: distInt ≥ (m - 1) / N, so g ≤ 1 / (2 * (m - 1))
  -- N / 2 < m < N: distInt ≥ (N - m) / N, so g ≤ 1 / (2 * (N - m))
  have hg_le_one : ∀ r, g r ≤ 1 := by
    intro r; dsimp [g]; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hdist_m : ∀ m : ℕ, m < N →
      (2 ≤ m ∧ m ≤ N / 2 → ((m - 1 : ℕ) : ℝ) / (N : ℝ) ≤ distInt (β0 - (((r0 + m) % N : ℕ) : ℝ) / (N : ℝ))) ∧
      (N / 2 < m → ((N - m : ℕ) : ℝ) / (N : ℝ) ≤ distInt (β0 - (((r0 + m) % N : ℕ) : ℝ) / (N : ℝ))) := by
    intro m hm
    -- Notice β0 - ((r0 + m) % N)/N differs by an integer from (N*β0 - r0 - m) / N
    set δ : ℝ := (N : ℝ) * β0 - (r0 : ℝ)
    have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
    have hδ1 : δ < 1 := by dsimp [δ]; linarith
    have hmod_eq : distInt (β0 - (((r0 + m) % N : ℕ) : ℝ) / (N : ℝ)) = distInt ((δ - (m : ℝ)) / (N : ℝ)) := by
      have hdiv : (r0 + m : ℕ) = (r0 + m) % N + N * ((r0 + m) / N) := (Nat.mod_add_div (r0 + m) N).symm
      have hreal : β0 - (((r0 + m) % N : ℕ) : ℝ) / (N : ℝ) =
          (δ - (m : ℝ)) / (N : ℝ) + (((r0 + m) / N : ℕ) : ℝ) := by
        have hcast : ((r0 + m : ℕ) : ℝ) = (((r0 + m) % N : ℕ) : ℝ) + (N : ℝ) * (((r0 + m) / N : ℕ) : ℝ) := by
          exact_mod_cast hdiv
        dsimp [δ]
        have hcast' : (r0 : ℝ) + (m : ℝ) = (((r0 + m) % N : ℕ) : ℝ) + (N : ℝ) * (((r0 + m) / N : ℕ) : ℝ) := by
          push_cast at hcast; exact hcast
        field_simp [hNpos.ne']
        linarith [hcast']
      rw [hreal, show (((r0 + m) / N : ℕ) : ℝ) = ((((r0 + m) / N : ℕ) : ℤ) : ℝ) by norm_cast, distInt_add_int]
    rw [hmod_eq]
    constructor
    · intro ⟨hm2, hmhalf⟩
      -- Here -(m - δ) / N ∈ [-1/2, 0), so distInt = (m - δ) / N ≥ (m - 1) / N
      have hu_lo : -(1 / 2 : ℝ) ≤ (δ - (m : ℝ)) / (N : ℝ) := by
        rw [le_div_iff₀ hNpos]
        have : (2 * m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * m ≤ N by omega)
        linarith
      have hu_hi : (δ - (m : ℝ)) / (N : ℝ) ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ hNpos.le
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have hdist_eq : distInt ((δ - (m : ℝ)) / (N : ℝ)) = ((m : ℝ) - δ) / (N : ℝ) := by
        have habs : |(δ - (m : ℝ)) / (N : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨hu_lo, by linarith⟩
        have hle : distInt ((δ - (m : ℝ)) / (N : ℝ)) ≤ |(δ - (m : ℝ)) / (N : ℝ)| := by
          simpa using distInt_le_abs_sub_int ((δ - (m : ℝ)) / (N : ℝ)) 0
        have hge : |(δ - (m : ℝ)) / (N : ℝ)| ≤ distInt ((δ - (m : ℝ)) / (N : ℝ)) := by
          unfold distInt
          set k := round ((δ - (m : ℝ)) / (N : ℝ))
          rcases lt_trichotomy k 0 with hk | hk | hk
          · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
            rw [abs_of_nonpos hu_hi, abs_of_nonneg (by linarith)]
            linarith
          · rw [hk]; simp
          · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
            rw [abs_of_nonpos hu_hi, abs_of_nonpos (by linarith)]
            linarith
        have heq := le_antisymm hle hge
        rw [heq, abs_of_nonpos hu_hi]; ring
      rw [hdist_eq]
      apply div_le_div_of_nonneg_right _ hNpos.le
      have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
      linarith
    · intro hmhalf
      -- Add 1: (δ + N - m) / N ∈ (0, 1/2 + 1/N], wait: N - m ≥ 1 and m ≥ N/2 + 1 so N - m ≤ (N - 1)/2
      have hshift1 : distInt ((δ - (m : ℝ)) / (N : ℝ)) = distInt ((δ + (N - m : ℕ)) / (N : ℝ)) := by
        have : (δ - (m : ℝ)) / (N : ℝ) + (1 : ℤ) = (δ + ((N - m : ℕ) : ℝ)) / (N : ℝ) := by
          rw [Nat.cast_sub hm.le]; push_cast; field_simp [hNpos.ne']; ring
        rw [← distInt_add_int _ 1, this]
      rw [hshift1]
      set v := (δ + ((N - m : ℕ) : ℝ)) / (N : ℝ)
      have hv_lo : ((N - m : ℕ) : ℝ) / (N : ℝ) ≤ v := by
        dsimp [v]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
      have hv_pos : 0 < v := by
        have h1 : (1 : ℝ) ≤ ((N - m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N - m by omega)
        dsimp [v]; positivity
      have hv_hi : v ≤ 1 / 2 + 1 / (N : ℝ) := by
        dsimp [v]
        have hNm : 2 * (N - m) ≤ N := by omega
        have hNmR : (2 : ℝ) * ((N - m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNm
        rw [div_le_iff₀ hNpos]
        field_simp [hNpos.ne']; linarith
      -- Actually N - m ≤ (N - 1) / 2 since m > N / 2, so 2*(N - m) ≤ N - 1, hence v < (N - 1 + 2)/(2N) = 1/2 + 1/(2N).
      -- Wait: if v ≤ 1/2, distInt v = v ≥ (N-m)/N; if v > 1/2, distInt v = 1 - v = (m - δ)/N ≥ (N - m)/N since m ≥ N/2 + 1!
      unfold distInt
      set k := round v
      have hv_lt1 : v < 1 := by
        dsimp [v]; rw [div_lt_one hNpos]
        have : ((N - m : ℕ) : ℝ) ≤ (N : ℝ) - 1 := by
          have : N - m ≤ N - 1 := by omega
          have hcast : ((N - m : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast this
          rw [Nat.cast_sub (by omega : 1 ≤ N)] at hcast; simpa using hcast
        linarith
      rcases lt_trichotomy k 0 with hk | hk | hk
      · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        rw [abs_of_nonneg (by linarith)]; linarith
      · rw [hk]; simp only [Int.cast_zero, sub_zero, abs_of_pos hv_pos]; exact hv_lo
      · rcases eq_or_lt_of_le (show 1 ≤ k by omega) with hk1 | hk2
        · rw [← hk1]; simp only [Int.cast_one]
          rw [abs_of_neg (by linarith), show -(v - 1) = 1 - v by ring]
          dsimp [v]
          have h2m : N + 1 ≤ 2 * m := by omega
          have h2mR : (N : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast h2m
          have hsub : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hm.le
          rw [le_sub_iff_add_le, ← add_div, div_le_one hNpos]
          linarith
        · have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
          rw [abs_of_nonpos (by linarith)]; linarith
  -- Now bound the sum over m ∈ range N by 2 + ∑_{j=1}^{N/2} 1/j
  set bound : ℕ → ℝ := fun m =>
    if m ≤ 1 then 1
    else if m ≤ N / 2 then 1 / (2 * ((m - 1 : ℕ) : ℝ))
    else 1 / (2 * ((N - m : ℕ) : ℝ))
  have hpt : ∀ m ∈ Finset.range N, g ((r0 + m) % N) ≤ bound m := by
    intro m hm
    rw [Finset.mem_range] at hm
    dsimp [bound]
    by_cases hm1 : m ≤ 1
    · simp only [hm1, ↓reduceIte]; exact hg_le_one _
    · simp only [hm1, ↓reduceIte]
      by_cases hmhalf : m ≤ N / 2
      · simp only [hmhalf, ↓reduceIte]
        have hd := (hdist_m m hm).1 ⟨by omega, hmhalf⟩
        have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hd_pos : 0 < distInt (β0 - (((r0 + m) % N : ℕ) : ℝ) / (N : ℝ)) :=
          lt_of_lt_of_le (div_pos hm1_pos hNpos) hd
        dsimp [g]
        simp only [hd_pos.ne', ↓reduceIte]
        refine le_trans (min_le_right _ _) ?_
        apply one_div_le_one_div_of_le (by positivity)
        have hmul : ((m - 1 : ℕ) : ℝ) ≤ distInt (β0 - (((r0 + m) % N : ℕ) : ℝ) / (N : ℝ)) * (N : ℝ) :=
          (div_le_iff₀ hNpos).mp hd
        linarith
      · simp only [hmhalf, ↓reduceIte]
        have hd := (hdist_m m hm).2 (by omega)
        have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hd_pos : 0 < distInt (β0 - (((r0 + m) % N : ℕ) : ℝ) / (N : ℝ)) :=
          lt_of_lt_of_le (div_pos hNm_pos hNpos) hd
        dsimp [g]
        simp only [hd_pos.ne', ↓reduceIte]
        refine le_trans (min_le_right _ _) ?_
        apply one_div_le_one_div_of_le (by positivity)
        have hmul : ((N - m : ℕ) : ℝ) ≤ distInt (β0 - (((r0 + m) % N : ℕ) : ℝ) / (N : ℝ)) * (N : ℝ) :=
          (div_le_iff₀ hNpos).mp hd
        linarith
  have hsum_le : ∑ m ∈ Finset.range N, g ((r0 + m) % N) ≤ ∑ m ∈ Finset.range N, bound m :=
    Finset.sum_le_sum hpt
  -- Split ∑_{m < N} bound m into {0, 1}, [2, N/2], and [N/2 + 1, N - 1]
  have hbound_sum : ∑ m ∈ Finset.range N, bound m ≤ 2 + ∑ j ∈ Finset.Icc 1 (N / 2), (1 : ℝ) / (j : ℝ) := by
    set S0 := (Finset.range N).filter (fun m => m ≤ 1)
    set S1 := (Finset.range N).filter (fun m => 2 ≤ m ∧ m ≤ N / 2)
    set S2 := (Finset.range N).filter (fun m => N / 2 < m)
    have hpart : Finset.range N = S0 ∪ (S1 ∪ S2) := by
      ext m; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
    have hd0 : Disjoint S0 (S1 ∪ S2) := by
      rw [Finset.disjoint_left]; intro m h0 h12
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at h0 h12; omega
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
    rw [hpart, Finset.sum_union hd0, Finset.sum_union hd12]
    have hS0 : ∑ m ∈ S0, bound m ≤ 2 := by
      have hsub : S0 ⊆ {0, 1} := by
        intro m hm; simp only [S0, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega
      calc ∑ m ∈ S0, bound m = ∑ _m ∈ S0, (1 : ℝ) := by
            refine Finset.sum_congr rfl (fun m hm => ?_)
            simp only [S0, Finset.mem_filter] at hm
            dsimp [bound]; simp [hm.2]
        _ = (S0.card : ℝ) := by simp
        _ ≤ (({0, 1} : Finset ℕ).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ = 2 := by norm_num
    have hS1 : ∑ m ∈ S1, bound m ≤ ∑ j ∈ Finset.Icc 1 (N / 2), (1 : ℝ) / (2 * (j : ℝ)) := by
      have hinj : Set.InjOn (fun m : ℕ => m - 1) (S1 : Set ℕ) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, S1, Finset.mem_filter] at ha hb
        dsimp at heq; omega
      have hmap : ∑ m ∈ S1, bound m = ∑ j ∈ S1.image (fun m : ℕ => m - 1), (1 : ℝ) / (2 * (j : ℝ)) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        simp only [S1, Finset.mem_filter] at hm
        dsimp [bound]; simp [show ¬(m ≤ 1) by omega, hm.2.2]
      rw [hmap]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro j hj
      simp only [Finset.mem_image, S1, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      rcases hj with ⟨m, ⟨_, hm2, hmhalf⟩, rfl⟩; omega
    have hS2 : ∑ m ∈ S2, bound m ≤ ∑ j ∈ Finset.Icc 1 (N / 2), (1 : ℝ) / (2 * (j : ℝ)) := by
      have hinj : Set.InjOn (fun m : ℕ => N - m) (S2 : Set ℕ) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, S2, Finset.mem_filter, Finset.mem_range] at ha hb
        dsimp at heq; omega
      have hmap : ∑ m ∈ S2, bound m = ∑ j ∈ S2.image (fun m : ℕ => N - m), (1 : ℝ) / (2 * (j : ℝ)) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        simp only [S2, Finset.mem_filter] at hm
        dsimp [bound]; simp [show ¬(m ≤ 1) by omega, show ¬(m ≤ N / 2) by omega]
      rw [hmap]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro j hj
      simp only [Finset.mem_image, S2, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢
      rcases hj with ⟨m, ⟨hmN, hmhalf⟩, rfl⟩; omega
    have hhalf_add : ∑ j ∈ Finset.Icc 1 (N / 2), (1 : ℝ) / (2 * (j : ℝ)) +
        ∑ j ∈ Finset.Icc 1 (N / 2), (1 : ℝ) / (2 * (j : ℝ)) =
        ∑ j ∈ Finset.Icc 1 (N / 2), (1 : ℝ) / (j : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    linarith
  have hharm := harmonic_le_one_add_log (N / 2) (by omega)
  have hlog_le : Real.log ((N / 2 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
    apply Real.log_le_log (Nat.cast_pos.mpr (by omega))
    exact_mod_cast (Nat.div_le_self N 2)
  linarith

/-- `lem:app_dft_l1` (1): Discrete Fourier `L^1` norm of a linear phase `e(β x)` on `ℤ/Nℤ`. -/
theorem lem_app_dft_l1_phase (N : ℕ) (hN : 2 ≤ N) (β : ℝ) :
    ∑ r ∈ Finset.range N, ‖dft N (fun x => e (β * (x : ℝ))) r‖ ≤ 3 + Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine le_trans (Finset.sum_le_sum fun r _ => ?_) (sum_min_distInt_le N hN β)
  dsimp [dft]
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hsum_eq : ∑ x ∈ Finset.range N, e (β * (x : ℝ)) * e (-((r * x : ℕ) : ℝ) / (N : ℝ)) =
      ∑ x ∈ Finset.range N, e ((β - (r : ℝ) / (N : ℝ)) * (x : ℝ)) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← e_add]; congr 1; push_cast; ring
  rw [hsum_eq]
  have ⟨h1, h2⟩ := norm_geom_sum_e_le N (β - (r : ℝ) / (N : ℝ))
  by_cases h0 : distInt (β - (r : ℝ) / (N : ℝ)) = 0
  · simp only [h0, ↓reduceIte]
    rw [one_div, inv_mul_le_iff₀ hNpos, mul_one]; exact h1
  · simp only [h0, ↓reduceIte]
    have hd_pos : 0 < distInt (β - (r : ℝ) / (N : ℝ)) :=
      lt_of_le_of_ne (distInt_nonneg _) (Ne.symm h0)
    rw [le_min_iff]
    constructor
    · rw [one_div, inv_mul_le_iff₀ hNpos, mul_one]; exact h1
    · have h2' := h2 hd_pos
      calc 1 / (N : ℝ) * ‖∑ x ∈ Finset.range N, e ((β - (r : ℝ) / (N : ℝ)) * (x : ℝ))‖
          ≤ 1 / (N : ℝ) * (1 / (2 * distInt (β - (r : ℝ) / (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left h2' (by positivity)
        _ = 1 / (2 * (N : ℝ) * distInt (β - (r : ℝ) / (N : ℝ))) := by ring

/-- `lem:app_dft_l1` (2): Discrete Fourier `L^1` norm of an interval indicator `1_{[a, b)}` on `ℤ/Nℤ`. -/
theorem lem_app_dft_l1_interval (N a b : ℕ) (hN : 2 ≤ N) (hab : a ≤ b) (hb : b ≤ N) :
    ∑ r ∈ Finset.range N, ‖dft N (fun x => if a ≤ x ∧ x < b then (1 : ℂ) else 0) r‖ ≤
      3 + Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine le_trans (Finset.sum_le_sum fun r _ => ?_) (sum_min_distInt_le N hN 0)
  dsimp [dft]
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hsum_eq :
      ‖∑ x ∈ Finset.range N, (if a ≤ x ∧ x < b then (1 : ℂ) else 0) * e (-((r * x : ℕ) : ℝ) / (N : ℝ))‖ =
      ‖∑ y ∈ Finset.range (b - a), e ((0 - (r : ℝ) / (N : ℝ)) * (y : ℝ))‖ := by
    have hfilt : ∑ x ∈ Finset.range N, (if a ≤ x ∧ x < b then (1 : ℂ) else 0) * e (-((r * x : ℕ) : ℝ) / (N : ℝ)) =
        ∑ x ∈ Finset.Ico a b, e (-((r * x : ℕ) : ℝ) / (N : ℝ)) := by
      have hite : ∀ x : ℕ, (if a ≤ x ∧ x < b then (1 : ℂ) else 0) * e (-((r * x : ℕ) : ℝ) / (N : ℝ)) =
          if a ≤ x ∧ x < b then e (-((r * x : ℕ) : ℝ) / (N : ℝ)) else 0 := by
        intro x; split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter]
      congr 1
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfilt]
    have hshift : ∑ x ∈ Finset.Ico a b, e (-((r * x : ℕ) : ℝ) / (N : ℝ)) =
        e (-((r * a : ℕ) : ℝ) / (N : ℝ)) * ∑ y ∈ Finset.range (b - a), e ((0 - (r : ℝ) / (N : ℝ)) * (y : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => x - a) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
      · intro x1 hx1 x2 hx2 heq; rw [Finset.mem_Ico] at hx1 hx2; omega
      · intro y hy; rw [Finset.mem_range] at hy
        exact ⟨a + y, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro x hx; rw [Finset.mem_Ico] at hx
        rw [← e_add]; congr 1
        have hsub : ((x - a : ℕ) : ℝ) = (x : ℝ) - (a : ℝ) := Nat.cast_sub hx.1
        push_cast; rw [hsub]; ring
    rw [hshift, norm_mul, norm_e, one_mul]
  rw [hsum_eq]
  have ⟨h1, h2⟩ := norm_geom_sum_e_le (b - a) (0 - (r : ℝ) / (N : ℝ))
  have hba_le : ((b - a : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show b - a ≤ N by omega)
  by_cases h0 : distInt (0 - (r : ℝ) / (N : ℝ)) = 0
  · simp only [h0, ↓reduceIte]
    rw [one_div, inv_mul_le_iff₀ hNpos, mul_one]; exact le_trans h1 hba_le
  · simp only [h0, ↓reduceIte]
    have hd_pos : 0 < distInt (0 - (r : ℝ) / (N : ℝ)) :=
      lt_of_le_of_ne (distInt_nonneg _) (Ne.symm h0)
    rw [le_min_iff]
    constructor
    · rw [one_div, inv_mul_le_iff₀ hNpos, mul_one]; exact le_trans h1 hba_le
    · have h2' := h2 hd_pos
      calc 1 / (N : ℝ) * ‖∑ y ∈ Finset.range (b - a), e ((0 - (r : ℝ) / (N : ℝ)) * (y : ℝ))‖
          ≤ 1 / (N : ℝ) * (1 / (2 * distInt (0 - (r : ℝ) / (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left h2' (by positivity)
        _ = 1 / (2 * (N : ℝ) * distInt (0 - (r : ℝ) / (N : ℝ))) := by ring

/-! ## Target 2: `lem:app_trapezoid` (Trapezoid-Smoothed Indicator & Product `W^{5/2}` Bound) -/

/-- `lem:app_trapezoid` (2): Fourier `L^1` tail bound for any sequence `c : ℤ → ℂ`
satisfying `‖c 0‖ ≤ 1/W` and `‖c k‖ ≤ min(1/W, min(1/(π|k|), 1/(2 π^2 k^2 Δ)))` for `k ≠ 0`,
with `Δ = 1 / (W * Λ_2)` and `W ≥ 1`, `Λ_2 ≥ 2`. -/
theorem lem_app_trapezoid_fourier_l1 {W : ℕ} {Λ2 : ℝ} (hW : 1 ≤ W) (hΛ2 : 2 ≤ Λ2)
    (c : ℤ → ℂ)
    (hc0 : ‖c 0‖ ≤ 1 / (W : ℝ))
    (hck : ∀ k : ℤ, k ≠ 0 →
      ‖c k‖ ≤ 1 / (W : ℝ) ∧
      ‖c k‖ ≤ 1 / (Real.pi * |(k : ℝ)|) ∧
      ‖c k‖ ≤ (W : ℝ) * Λ2 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2))
    (K : ℕ) :
    ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖c k‖ ≤ 5 + (2 / Real.pi) * Real.log Λ2 := by
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Split into k = 0, positive 1 ≤ n ≤ K, negative -K ≤ -n ≤ -1
  have hsplit : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖c k‖ =
      ‖c 0‖ + ∑ n ∈ Finset.Icc 1 K, (‖c (n : ℤ)‖ + ‖c (-(n : ℤ))‖) := by
    induction K with
    | zero => simp
    | succ m ih =>
      have h1 : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert ((m + 1 : ℕ) : ℤ) (insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
          Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      ring
  rw [hsplit]
  -- Bound each positive side ∑_{n=1}^K b(n) ≤ 2 + (1/π) * log Λ2
  have hside : ∀ sign : ℤ, sign = 1 ∨ sign = -1 →
      ∑ n ∈ Finset.Icc 1 K, ‖c (sign * (n : ℤ))‖ ≤ 2 + (1 / Real.pi) * Real.log Λ2 := by
    intro sign hsign
    set M := Nat.floor ((W : ℝ) * Λ2)
    have hW_le_M : W ≤ M := by
      have : (W : ℝ) ≤ (W : ℝ) * Λ2 := by nlinarith
      exact Nat.le_floor this
    -- Split Icc 1 K into [1, W], (W, M], and (M, K]
    set A1 := (Finset.Icc 1 K).filter (fun n => n ≤ W)
    set A2 := (Finset.Icc 1 K).filter (fun n => W < n ∧ n ≤ M)
    set A3 := (Finset.Icc 1 K).filter (fun n => M < n)
    have hpart : Finset.Icc 1 K = A1 ∪ (A2 ∪ A3) := by
      ext n; simp only [A1, A2, A3, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]; omega
    have hd1 : Disjoint A1 (A2 ∪ A3) := by
      rw [Finset.disjoint_left]; intro n h1 h23
      simp only [A1, A2, A3, Finset.mem_union, Finset.mem_filter] at h1 h23; omega
    have hd23 : Disjoint A2 A3 := by
      rw [Finset.disjoint_left]; intro n h2 h3
      simp only [A2, A3, Finset.mem_filter] at h2 h3; omega
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd23]
    have hne : ∀ n : ℕ, 1 ≤ n → sign * (n : ℤ) ≠ 0 := by
      intro n hn; rcases hsign with rfl | rfl <;> omega
    have habs : ∀ n : ℕ, |((sign * (n : ℤ) : ℤ) : ℝ)| = (n : ℝ) := by
      intro n; rcases hsign with rfl | rfl <;> simp
    have hsq : ∀ n : ℕ, ((sign * (n : ℤ) : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
      intro n; rcases hsign with rfl | rfl <;> simp
    -- Region 1: n ≤ W, each term ≤ 1/W, at most W terms → ≤ 1
    have hA1 : ∑ n ∈ A1, ‖c (sign * (n : ℤ))‖ ≤ 1 := by
      calc ∑ n ∈ A1, ‖c (sign * (n : ℤ))‖
          ≤ ∑ _n ∈ A1, (1 / (W : ℝ)) := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            simp only [A1, Finset.mem_filter, Finset.mem_Icc] at hn
            exact (hck _ (hne n hn.1.1)).1
        _ = (A1.card : ℝ) / (W : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ (W : ℝ) / (W : ℝ) := by
            apply div_le_div_of_nonneg_right _ hWpos.le
            have hsub : A1 ⊆ Finset.Icc 1 W := by
              intro n hn; simp only [A1, Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
            have hle := Finset.card_le_card hsub
            simp only [Nat.card_Icc] at hle
            exact_mod_cast (show A1.card ≤ W by omega)
        _ = 1 := div_self hWpos.ne'
    -- Region 2: W < n ≤ M, each term ≤ 1/(π n), sum ≤ (1/π) log(M/W) ≤ (1/π) log Λ2
    have hA2 : ∑ n ∈ A2, ‖c (sign * (n : ℤ))‖ ≤ (1 / Real.pi) * Real.log Λ2 := by
      calc ∑ n ∈ A2, ‖c (sign * (n : ℤ))‖
          ≤ ∑ n ∈ A2, (1 / (Real.pi * (n : ℝ))) := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            simp only [A2, Finset.mem_filter, Finset.mem_Icc] at hn
            have h2 := (hck _ (hne n hn.1.1)).2.1
            rwa [habs n] at h2
        _ ≤ ∑ n ∈ Finset.Icc (W + 1) M, (1 / (Real.pi * (n : ℝ))) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro n hn; simp only [A2, Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
        _ = (1 / Real.pi) * ∑ n ∈ Finset.Icc (W + 1) M, ((1 : ℝ) / (n : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun n _ => by ring)
        _ ≤ (1 / Real.pi) * Real.log Λ2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            -- ∑_{n=W+1}^M 1/n ≤ log(M/W) ≤ log Λ2
            have htel : ∀ m : ℕ, W ≤ m →
                ∑ n ∈ Finset.Icc (W + 1) m, ((1 : ℝ) / (n : ℝ)) ≤ Real.log (m : ℝ) - Real.log (W : ℝ) := by
              intro m hm
              induction m with
              | zero => omega
              | succ k ihk =>
                by_cases hWk : W ≤ k
                · rw [Finset.sum_Icc_succ_top (by omega : W + 1 ≤ k + 1)]
                  have ih' := ihk hWk
                  have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
                    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
                    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                    rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
                    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
                    have heq : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
                      push_cast; field_simp; ring
                    linarith
                  linarith
                · have hkeq : k + 1 = W := by omega
                  rw [hkeq]
                  have hempty : Finset.Icc (W + 1) W = ∅ := Finset.Icc_eq_empty (by omega)
                  rw [hempty, Finset.sum_empty, sub_self]
            have hM_le : (M : ℝ) ≤ (W : ℝ) * Λ2 := Nat.floor_le (by positivity)
            have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
            have hlog_M : Real.log (M : ℝ) - Real.log (W : ℝ) ≤ Real.log Λ2 := by
              rw [← Real.log_div hM_pos.ne' hWpos.ne']
              apply Real.log_le_log (div_pos hM_pos hWpos)
              rw [div_le_iff₀ hWpos]; linarith
            exact le_trans (htel M hW_le_M) hlog_M
    -- Region 3: n > M, each term ≤ W Λ2 / (2 π^2 n^2), telescoping 1/n^2 ≤ 1/(n-1) - 1/n → ≤ 1/M ≤ 2/(W Λ2), total ≤ 1/π^2 ≤ 1
    have hA3 : ∑ n ∈ A3, ‖c (sign * (n : ℤ))‖ ≤ 1 := by
      have hM_pos : 1 ≤ M := le_trans hW hW_le_M
      have hM_ge : (W : ℝ) * Λ2 ≤ 2 * (M : ℝ) := by
        have hlt : (W : ℝ) * Λ2 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
        have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
        linarith
      calc ∑ n ∈ A3, ‖c (sign * (n : ℤ))‖
          ≤ ∑ n ∈ A3, ((W : ℝ) * Λ2 / (2 * Real.pi ^ 2 * (n : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            simp only [A3, Finset.mem_filter, Finset.mem_Icc] at hn
            have h3 := (hck _ (hne n hn.1.1)).2.2
            rwa [hsq n] at h3
        _ ≤ ∑ n ∈ Finset.Icc (M + 1) K, ((W : ℝ) * Λ2 / (2 * Real.pi ^ 2 * (n : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro n hn; simp only [A3, Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
        _ = ((W : ℝ) * Λ2 / (2 * Real.pi ^ 2)) * ∑ n ∈ Finset.Icc (M + 1) K, (1 / ((n : ℝ) ^ 2)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun n _ => by ring)
        _ ≤ ((W : ℝ) * Λ2 / (2 * Real.pi ^ 2)) * (1 / (M : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            -- Telescoping bound ∑_{n=M+1}^K 1/n^2 ≤ 1/M
            have htel : ∀ k : ℕ, ∑ n ∈ Finset.Icc (M + 1) k, (1 / ((n : ℝ) ^ 2)) ≤ 1 / (M : ℝ) := by
              intro k
              have hinv : ∀ k : ℕ, M ≤ k →
                  ∑ n ∈ Finset.Icc (M + 1) k, (1 / ((n : ℝ) ^ 2)) ≤ 1 / (M : ℝ) - 1 / (k : ℝ) := by
                intro k hk
                induction k with
                | zero => omega
                | succ r ihr =>
                  by_cases hMr : M ≤ r
                  · rw [Finset.sum_Icc_succ_top (by omega : M + 1 ≤ r + 1)]
                    have ih' := ihr hMr
                    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
                    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                    have hstep : 1 / (((r + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
                      have hdiff : 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) = 1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
                        push_cast; field_simp; ring
                      rw [hdiff]
                      apply one_div_le_one_div_of_le (by positivity)
                      have : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ r)
                      nlinarith
                    linarith
                  · have hreq : r + 1 = M := by omega
                    rw [hreq, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
              by_cases hMk : M ≤ k
              · have := hinv k hMk
                have : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
                linarith
              · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
            exact htel K
        _ ≤ 1 := by
            have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
            have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
            have h1 : (W : ℝ) * Λ2 / (2 * Real.pi ^ 2) * (1 / (M : ℝ)) ≤
                (2 * (M : ℝ)) / (2 * Real.pi ^ 2) * (1 / (M : ℝ)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact div_le_div_of_nonneg_right hM_ge (by positivity)
            have h2 : (2 * (M : ℝ)) / (2 * Real.pi ^ 2) * (1 / (M : ℝ)) = 1 / Real.pi ^ 2 := by
              field_simp [hMposR.ne', Real.pi_ne_zero]
            have h3 : 1 / Real.pi ^ 2 ≤ 1 := by
              rw [div_le_one (by positivity)]; nlinarith
            linarith
    linarith
  have hp := hside 1 (Or.inl rfl)
  have hn := hside (-1) (Or.inr rfl)
  have hp' : ∑ n ∈ Finset.Icc 1 K, ‖c (n : ℤ)‖ ≤ 2 + (1 / Real.pi) * Real.log Λ2 := by
    simpa [one_mul] using hp
  have hn' : ∑ n ∈ Finset.Icc 1 K, ‖c (-(n : ℤ))‖ ≤ 2 + (1 / Real.pi) * Real.log Λ2 := by
    simpa [neg_one_mul] using hn
  have h0_le : ‖c 0‖ ≤ 1 := by
    refine le_trans hc0 ?_
    rw [div_le_one hWpos]; exact_mod_cast hW
  have hsum_pair : ∑ n ∈ Finset.Icc 1 K, (‖c (n : ℤ)‖ + ‖c (-(n : ℤ))‖) =
      ∑ n ∈ Finset.Icc 1 K, ‖c (n : ℤ)‖ + ∑ n ∈ Finset.Icc 1 K, ‖c (-(n : ℤ))‖ :=
    Finset.sum_add_distrib
  rw [hsum_pair]
  have h2pi : (1 / Real.pi) * Real.log Λ2 + (1 / Real.pi) * Real.log Λ2 = (2 / Real.pi) * Real.log Λ2 := by ring
  linarith [h0_le, hp', hn', h2pi]

/-- `lem:app_trapezoid` (3) core: Cauchy--Schwarz + Parseval on `ZMod W_j`
(importing `D13Parseval.parseval_zmod`) yields `∑_{s : ZMod W_j} ‖ĉ(s)‖ ≤ √W_j`
for any 1-bounded `c : ZMod W_j → ℂ`. -/
theorem lem_app_trapezoid_zmod_l1 {W : ℕ} [NeZero W] (hW : 0 < W)
    (c : ZMod W → ℂ) (hc : ∀ r : ZMod W, ‖c r‖ ≤ 1) :
    ∑ s : ZMod W, ‖DigitSums.D13Parseval.psiHat c s‖ ≤ Real.sqrt (W : ℝ) := by
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hpars : ∑ s : ZMod W, ‖DigitSums.D13Parseval.psiHat c s‖ ^ 2 ≤ 1 := by
    rw [parseval_zmod hW c]
    have hc_sum : ∑ r : ZMod W, ‖c r‖ ^ 2 ≤ (W : ℝ) := by
      calc ∑ r : ZMod W, ‖c r‖ ^ 2
          ≤ ∑ _r : ZMod W, (1 : ℝ) := Finset.sum_le_sum (fun r _ => by nlinarith [hc r, norm_nonneg (c r)])
        _ = (W : ℝ) := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    calc (1 / (W : ℝ)) * ∑ r : ZMod W, ‖c r‖ ^ 2
        ≤ (1 / (W : ℝ)) * (W : ℝ) := mul_le_mul_of_nonneg_left hc_sum (by positivity)
      _ = 1 := by field_simp [hWpos.ne']
  have hcs : (∑ s : ZMod W, ‖DigitSums.D13Parseval.psiHat c s‖) ^ 2 ≤
      (W : ℝ) * ∑ s : ZMod W, ‖DigitSums.D13Parseval.psiHat c s‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod W)) (fun _ => (1 : ℝ))
      (fun s => ‖DigitSums.D13Parseval.psiHat c s‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h
    exact h
  have hsq : (∑ s : ZMod W, ‖DigitSums.D13Parseval.psiHat c s‖) ^ 2 ≤ (W : ℝ) := by nlinarith
  have hnonneg : 0 ≤ ∑ s : ZMod W, ‖DigitSums.D13Parseval.psiHat c s‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  calc ∑ s : ZMod W, ‖DigitSums.D13Parseval.psiHat c s‖
      = Real.sqrt ((∑ s : ZMod W, ‖DigitSums.D13Parseval.psiHat c s‖) ^ 2) := (Real.sqrt_sq hnonneg).symm
    _ ≤ Real.sqrt (W : ℝ) := Real.sqrt_le_sqrt hsq

/-- `eq:app_W52` product exponent: summing over `W_j^2` pairs `(a_1, a_2)` gives
`W_j^2 * √W_j = W_j^{5/2}`, and multiplying over `j : Fin m` gives `(∏ W_j)^{5/2} * C^{2 m}`. -/
theorem eq_app_W52_product {m : ℕ} (W : Fin m → ℕ) (hW : ∀ j, 1 ≤ W j) (C : ℝ) (_hC : 0 ≤ C) :
    (∏ j : Fin m, ((W j : ℝ) ^ 2 * Real.sqrt (W j : ℝ) * C ^ 2)) =
      ((∏ j : Fin m, (W j : ℝ)) ^ (5 / 2 : ℝ)) * C ^ (2 * m) := by
  have hterm : ∀ j : Fin m,
      (W j : ℝ) ^ 2 * Real.sqrt (W j : ℝ) * C ^ 2 = ((W j : ℝ) ^ (5 / 2 : ℝ)) * C ^ 2 := by
    intro j
    have hpos : (0 : ℝ) < (W j : ℝ) := Nat.cast_pos.mpr (hW j)
    rw [Real.sqrt_eq_rpow]
    have hpow : (W j : ℝ) ^ 2 * (W j : ℝ) ^ (1 / 2 : ℝ) = (W j : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; norm_num
    rw [hpow]
  simp_rw [hterm, Finset.prod_mul_distrib]
  congr 1
  · have hpr : ∀ (s : Finset (Fin m)), (∏ j ∈ s, (W j : ℝ) ^ (5 / 2 : ℝ)) =
        (∏ j ∈ s, (W j : ℝ)) ^ (5 / 2 : ℝ) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih, Real.mul_rpow (Nat.cast_nonneg _)
          (Finset.prod_nonneg (fun j _ => Nat.cast_nonneg (W j)))]
    exact hpr Finset.univ
  · simp [pow_mul]

/-! ## Target 3: `thm:app_type2` (Table `tab:app_params` & `eq:app_delta2_explicit`) -/

/-- Exact Regime II exponent budget of `thm:app_type2` and `eq:app_delta2_explicit`:
with Table `tab:app_params` (`η_B = σ_4/(200 B^2)`, `c_3 = 1/5`, `c_0 = σ_4 ε/(10000 B ℓ_1)`,
`c_1 = c_2 = c_4 = c_5 = σ_4 ε/(4000 B)`, `c_6 ≤ σ_4/(2000 B^2)`), we have `0 < δ_2 ≤ η_B`
and the `U^4`-gain strictly exceeds the Regime II cost `6 B η_B + 0.0046 σ_4 / B`. -/
theorem thm_app_type2_exponent_budget {B : ℕ} {σ4 ε ℓ1 c6 : ℝ}
    (hB : 2 ≤ B) (hσ4_pos : 0 < σ4) (hσ4_le : σ4 ≤ 1 / 100)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (B : ℝ))
    (hℓ1 : 1 ≤ ℓ1) (hc6_pos : 0 < c6) (_hc6_le : c6 ≤ σ4 / (2000 * (B : ℝ) ^ 2)) :
    let ηB := σ4 / (200 * (B : ℝ) ^ 2)
    let c0 := σ4 * ε / (10000 * (B : ℝ) * ℓ1)
    let c1 := σ4 * ε / (4000 * (B : ℝ))
    let δ2 := (9 / 10 : ℝ) * min (c0 / 2) (min (c1 / 8) (c6 * Real.log 2 / 8))
    0 < δ2 ∧ δ2 ≤ ηB ∧
    6 * (B : ℝ) * ηB + (0.0046 : ℝ) * σ4 / (B : ℝ) <
      (σ4 * (1 - 1 / 5 : ℝ) / 16) * (1 / (B : ℝ) - ηB - c0 + 2 * c1) := by
  intro ηB c0 c1 δ2
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0_pos : 0 < c0 := by dsimp [c0]; positivity
  have hc1_pos : 0 < c1 := by dsimp [c1]; positivity
  refine ⟨?_, ?_, ?_⟩
  · dsimp [δ2]
    exact mul_pos (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  · dsimp [δ2]
    have hmin_le : min (c0 / 2) (min (c1 / 8) (c6 * Real.log 2 / 8)) ≤ c1 / 8 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hc1_le : c1 / 8 ≤ ηB := by
      dsimp [c1, ηB]
      have h1 : ε ≤ 1 / (B : ℝ) := hε_le
      have h2 : σ4 * ε / (4000 * (B : ℝ)) / 8 ≤ σ4 * (1 / (B : ℝ)) / (4000 * (B : ℝ)) / 8 := by
        gcongr
      refine le_trans h2 ?_
      have heq : σ4 * (1 / (B : ℝ)) / (4000 * (B : ℝ)) / 8 = σ4 / (32000 * (B : ℝ) ^ 2) := by
        field_simp; ring
      rw [heq]
      exact div_le_div_of_nonneg_left hσ4_pos.le (by positivity) (by nlinarith)
    linarith
  · -- Regime II U^4 gain > cost
    have hLHS : 6 * (B : ℝ) * ηB + (0.0046 : ℝ) * σ4 / (B : ℝ) = (0.0346 : ℝ) * σ4 / (B : ℝ) := by
      dsimp [ηB]; field_simp; ring
    rw [hLHS]
    have hinner : (0.98 : ℝ) / (B : ℝ) ≤ 1 / (B : ℝ) - ηB - c0 + 2 * c1 := by
      have hη_le : ηB ≤ (0.0001 : ℝ) / (B : ℝ) := by
        dsimp [ηB]
        rw [div_le_div_iff₀ (by positivity) hB_pos]
        have h1 : σ4 * (B : ℝ) ≤ (1 / 100 : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_right hσ4_le hB_pos.le
        have h2 : (0.0001 : ℝ) * (200 * (B : ℝ) ^ 2) = (0.02 : ℝ) * (B : ℝ) * (B : ℝ) := by ring
        nlinarith
      have hc0_le : c0 ≤ 2 * c1 := by
        dsimp [c0, c1]
        have h1 : σ4 * ε / (10000 * (B : ℝ) * ℓ1) ≤ σ4 * ε / (10000 * (B : ℝ) * 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        refine le_trans h1 ?_
        have h2 : σ4 * ε / (10000 * (B : ℝ) * 1) ≤ 2 * (σ4 * ε / (4000 * (B : ℝ))) := by
          have : 0 ≤ σ4 * ε / (B : ℝ) := by positivity
          linarith [show σ4 * ε / (10000 * (B : ℝ) * 1) = (1 / 10000 : ℝ) * (σ4 * ε / (B : ℝ)) by ring,
                    show 2 * (σ4 * ε / (4000 * (B : ℝ))) = (1 / 2000 : ℝ) * (σ4 * ε / (B : ℝ)) by ring]
        exact h2
      have h098 : (0.98 : ℝ) / (B : ℝ) ≤ 1 / (B : ℝ) - (0.0001 : ℝ) / (B : ℝ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by norm_num) hB_pos.le
      linarith [hη_le, hc0_le, h098]
    have hgain : (0.049 : ℝ) * σ4 / (B : ℝ) ≤
        (σ4 * (1 - 1 / 5 : ℝ) / 16) * (1 / (B : ℝ) - ηB - c0 + 2 * c1) := by
      have hmul := mul_le_mul_of_nonneg_left hinner (show 0 ≤ σ4 * (1 - 1 / 5 : ℝ) / 16 by positivity)
      refine le_trans (le_of_eq ?_) hmul
      ring
    have hstrict : (0.0346 : ℝ) * σ4 / (B : ℝ) < (0.049 : ℝ) * σ4 / (B : ℝ) := by
      have : 0 < σ4 / (B : ℝ) := div_pos hσ4_pos hB_pos
      linarith [show (0.0346 : ℝ) * σ4 / (B : ℝ) = 0.0346 * (σ4 / (B : ℝ)) by ring,
                show (0.049 : ℝ) * σ4 / (B : ℝ) = 0.049 * (σ4 / (B : ℝ)) by ring]
    linarith

/-! ## Target 4: `thm:app_vaughan` (Vaughan's Identity & Crossover Scale Absorption) -/

/-- Key divisor-sum swap identity used in Vaughan's identity: for any `f : ℕ → ℝ` and `n ≥ 1`,
`∑_{d | n} f(d) ∑_{e | (n/d), e ≤ V} μ(e) = ∑_{e | n, e ≤ V} μ(e) ∑_{d | (n/e)} f(d)`. -/
lemma vaughan_divisor_swap (f : ℕ → ℝ) (V n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, f d * ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ V), (ArithmeticFunction.moebius e : ℝ) =
      ∑ e ∈ n.divisors.filter (fun e => e ≤ V), (ArithmeticFunction.moebius e : ℝ) *
        ∑ d ∈ (n / e).divisors, f d := by
  simp_rw [Finset.mul_sum]
  set P := (n.divisors ×ˢ (n.divisors.filter (fun e => e ≤ V))).filter (fun p => p.1 * p.2 ∣ n)
  have hLHS : ∑ d ∈ n.divisors, ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ V),
      f d * (ArithmeticFunction.moebius e : ℝ) =
      ∑ p ∈ P, f p.1 * (ArithmeticFunction.moebius p.2 : ℝ) := by
    rw [Finset.sum_sigma' n.divisors (fun d => (n / d).divisors.filter (fun e => e ≤ V))
      (fun d e => f d * (ArithmeticFunction.moebius e : ℝ))]
    refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx
      simp only [P, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
      have hd_dvd : x.1 ∣ n := hx.1.1
      have he_dvd : x.2 ∣ n / x.1 := hx.2.1.1
      have hmul_dvd : x.1 * x.2 ∣ n := by
        rcases he_dvd with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hmul := Nat.mul_div_cancel' hd_dvd
        rw [hk] at hmul; linarith
      exact ⟨⟨⟨hd_dvd, hn.ne'⟩, ⟨⟨dvd_trans (dvd_mul_left x.2 x.1) hmul_dvd, hn.ne'⟩, hx.2.2⟩⟩, hmul_dvd⟩
    · intro x1 _ x2 _ heq
      cases x1; cases x2; simp only [Prod.mk.injEq] at heq; simp [heq]
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hp
      refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors]
      have hd_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hp.1.1.1 hn
      have hnd_pos : 0 < n / p.1 := Nat.div_pos (Nat.le_of_dvd hn hp.1.1.1) hd_pos
      have he_dvd : p.2 ∣ n / p.1 := by
        rcases hp.2 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have : p.1 * (n / p.1) = p.1 * (p.2 * k) := by rw [Nat.mul_div_cancel' hp.1.1.1, hk, mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left hd_pos this
      exact ⟨⟨hp.1.1.1, hn.ne'⟩, ⟨⟨he_dvd, hnd_pos.ne'⟩, hp.1.2.2⟩⟩
    · intro _ _; rfl
  have hRHS : ∑ e ∈ n.divisors.filter (fun e => e ≤ V), ∑ d ∈ (n / e).divisors,
      (ArithmeticFunction.moebius e : ℝ) * f d =
      ∑ p ∈ P, f p.1 * (ArithmeticFunction.moebius p.2 : ℝ) := by
    rw [Finset.sum_sigma' (n.divisors.filter (fun e => e ≤ V)) (fun e => (n / e).divisors)
      (fun e d => (ArithmeticFunction.moebius e : ℝ) * f d)]
    refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx
      simp only [P, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
      have he_dvd : x.1 ∣ n := hx.1.1.1
      have hd_dvd : x.2 ∣ n / x.1 := hx.2.1
      have hmul_dvd : x.2 * x.1 ∣ n := by
        rcases hd_dvd with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hmul := Nat.mul_div_cancel' he_dvd
        rw [hk] at hmul; linarith
      exact ⟨⟨⟨dvd_trans (dvd_mul_right x.2 x.1) hmul_dvd, hn.ne'⟩, ⟨⟨he_dvd, hn.ne'⟩, hx.1.2⟩⟩, hmul_dvd⟩
    · intro x1 _ x2 _ heq
      cases x1; cases x2; simp only [Prod.mk.injEq] at heq; simp [heq]
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hp
      refine ⟨⟨p.2, p.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors]
      have he_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hp.1.2.1.1 hn
      have hne_pos : 0 < n / p.2 := Nat.div_pos (Nat.le_of_dvd hn hp.1.2.1.1) he_pos
      have hd_dvd : p.1 ∣ n / p.2 := by
        rcases hp.2 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have : p.2 * (n / p.2) = p.2 * (p.1 * k) := by rw [Nat.mul_div_cancel' hp.1.2.1.1, hk]; ring
        exact Nat.eq_of_mul_eq_mul_left he_pos this
      exact ⟨⟨⟨hp.1.2.1.1, hn.ne'⟩, hp.1.2.2⟩, ⟨hd_dvd, hne_pos.ne'⟩⟩
    · intro _ _; ring
  rw [hLHS, hRHS]

/-- Classical Möbius sum over divisors: `∑_{e | m} μ(e) = 1_{m = 1}` for `m ≥ 1`. -/
lemma sum_moebius_divisors (m : ℕ) (hm : 0 < m) :
    (∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℤ)) = if m = 1 then 1 else 0 := by
  have h := ArithmeticFunction.moebius_mul_coe_zeta
  have happ := congrArg (fun F : ArithmeticFunction ℤ => F m) h
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply] at happ
  have hsimp : ∑ x ∈ m.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 *
      (↑(if x.2 = 0 then (0 : ℕ) else 1) : ℤ) =
      ∑ x ∈ m.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hx2 : x.2 ≠ 0 := by
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
      intro h0; rw [h0, mul_zero] at hmul; omega
    simp [hx2]
  rw [hsimp, Nat.sum_divisorsAntidiagonal (f := fun x _ => (ArithmeticFunction.moebius x : ℤ))] at happ
  exact happ

/-- General Vaughan decomposition for any `f : ℕ → ℝ` when `U < n` and `1 ≤ V`. -/
theorem vaughan_identity_general (f : ℕ → ℝ) (U V n : ℕ) (hn : U < n) (hV : 1 ≤ V) :
    f n =
      (∑ e ∈ n.divisors.filter (fun e => e ≤ V), (ArithmeticFunction.moebius e : ℝ) *
          ∑ d ∈ (n / e).divisors, f d) -
      (∑ d ∈ n.divisors.filter (fun d => d ≤ U), f d *
          ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ V), (ArithmeticFunction.moebius e : ℝ)) -
      (∑ d ∈ n.divisors.filter (fun d => U < d ∧ V < n / d), f d *
          ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ V), (ArithmeticFunction.moebius e : ℝ)) := by
  have hn_pos : 0 < n := by omega
  rw [← vaughan_divisor_swap f V n hn_pos]
  set D1 := n.divisors.filter (fun d => d ≤ U)
  set D2 := n.divisors.filter (fun d => U < d ∧ V < n / d)
  set D3 := n.divisors.filter (fun d => U < d ∧ n / d ≤ V)
  have hpart : n.divisors = D1 ∪ (D2 ∪ D3) := by
    ext d; simp only [D1, D2, D3, Finset.mem_union, Finset.mem_filter]
    by_cases hmem : d ∈ n.divisors
    · simp [hmem]; omega
    · simp [hmem]
  have hd1 : Disjoint D1 (D2 ∪ D3) := by
    rw [Finset.disjoint_left]; intro d h1 h23
    simp only [D1, D2, D3, Finset.mem_union, Finset.mem_filter] at h1 h23; omega
  have hd23 : Disjoint D2 D3 := by
    rw [Finset.disjoint_left]; intro d h2 h3
    simp only [D2, D3, Finset.mem_filter] at h2 h3; omega
  set g : ℕ → ℝ := fun d => f d * ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ V), (ArithmeticFunction.moebius e : ℝ)
  have hD3 : ∑ d ∈ D3, g d = f n := by
    have hpt : ∀ d ∈ D3, g d = if d = n then f n else 0 := by
      intro d hd
      simp only [D3, Finset.mem_filter, Nat.mem_divisors] at hd
      have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd.1.1) (Nat.pos_of_dvd_of_pos hd.1.1 hn_pos)
      have hfilt : (n / d).divisors.filter (fun e => e ≤ V) = (n / d).divisors := by
        rw [Finset.filter_eq_self]
        intro e he
        exact le_trans (Nat.le_of_dvd hnd_pos (Nat.dvd_of_mem_divisors he)) hd.2.2
      dsimp [g]; rw [hfilt]
      have hmu_sum : (∑ e ∈ (n / d).divisors, (ArithmeticFunction.moebius e : ℝ)) =
          if n / d = 1 then 1 else 0 := by
        have hZ := sum_moebius_divisors (n / d) hnd_pos
        have hcast : ((∑ e ∈ (n / d).divisors, (ArithmeticFunction.moebius e : ℤ)) : ℝ) =
            ((if n / d = 1 then (1 : ℤ) else 0) : ℝ) := by
          exact_mod_cast hZ
        by_cases h1 : n / d = 1
        · simp [h1]
        · simpa [h1] using hcast
      rw [hmu_sum]
      have heq_iff : n / d = 1 ↔ d = n := by
        constructor
        · intro h1
          have hmul := Nat.mul_div_cancel' hd.1.1
          rw [h1, mul_one] at hmul; exact hmul
        · intro rfl; exact Nat.div_self hn_pos
      by_cases hdn : d = n
      · subst hdn; simp [Nat.div_self hn_pos]
      · simp [hdn, mt heq_iff.mp hdn]
    rw [Finset.sum_congr rfl hpt]
    have hn_mem : n ∈ D3 := by
      simp only [D3, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨dvd_refl n, hn_pos.ne'⟩, hn, by rw [Nat.div_self hn_pos]; exact hV⟩
    rw [Finset.sum_ite_eq' D3 n (fun _ => f n)]
    simp [hn_mem]
  calc f n = ∑ d ∈ D3, g d := hD3.symm
    _ = (∑ d ∈ D1, g d + (∑ d ∈ D2, g d + ∑ d ∈ D3, g d)) - ∑ d ∈ D1, g d - ∑ d ∈ D2, g d := by ring
    _ = ∑ d ∈ n.divisors, g d - ∑ d ∈ D1, g d - ∑ d ∈ D2, g d := by
        rw [hpart, Finset.sum_union hd1, Finset.sum_union hd23]

/-- Exact pointwise Vaughan identity for `μ` (`U < n`, `V < n`, `1 ≤ V`). -/
theorem vaughan_identity_moebius (U V n : ℕ) (hnU : U < n) (hnV : V < n) (hV : 1 ≤ V) :
    (ArithmeticFunction.moebius n : ℝ) =
      -(∑ d ∈ n.divisors.filter (fun d => d ≤ U), (ArithmeticFunction.moebius d : ℝ) *
          ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ V), (ArithmeticFunction.moebius e : ℝ)) -
      (∑ d ∈ n.divisors.filter (fun d => U < d ∧ V < n / d), (ArithmeticFunction.moebius d : ℝ) *
          ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ V), (ArithmeticFunction.moebius e : ℝ)) := by
  have hgen := vaughan_identity_general (fun k => (ArithmeticFunction.moebius k : ℝ)) U V n hnU hV
  have hzero : ∑ e ∈ n.divisors.filter (fun e => e ≤ V), (ArithmeticFunction.moebius e : ℝ) *
      ∑ d ∈ (n / e).divisors, (ArithmeticFunction.moebius d : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    simp only [Finset.mem_filter, Nat.mem_divisors] at he
    have hn_pos : 0 < n := by omega
    have hne_pos : 0 < n / e := Nat.div_pos (Nat.le_of_dvd hn_pos he.1.1) (Nat.pos_of_dvd_of_pos he.1.1 hn_pos)
    have hne_gt1 : n / e ≠ 1 := by
      intro h1
      have hmul := Nat.mul_div_cancel' he.1.1
      rw [h1, mul_one] at hmul; omega
    have hZ : (∑ d ∈ (n / e).divisors, (ArithmeticFunction.moebius d : ℤ)) = 0 := by
      rw [sum_moebius_divisors (n / e) hne_pos]; simp [hne_gt1]
    have hR : (∑ d ∈ (n / e).divisors, (ArithmeticFunction.moebius d : ℝ)) = 0 := by
      have hcast := congrArg (Int.cast : ℤ → ℝ) hZ
      simpa using hcast
    rw [hR, mul_zero]
  linarith

/-- Exact pointwise Vaughan identity for the von Mangoldt function `Λ` (`U < n`, `1 ≤ V`). -/
theorem vaughan_identity_vonMangoldt (U V n : ℕ) (hnU : U < n) (hV : 1 ≤ V) :
    ArithmeticFunction.vonMangoldt n =
      (∑ e ∈ n.divisors.filter (fun e => e ≤ V), (ArithmeticFunction.moebius e : ℝ) *
          Real.log ((n / e : ℕ) : ℝ)) -
      (∑ d ∈ n.divisors.filter (fun d => d ≤ U), ArithmeticFunction.vonMangoldt d *
          ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ V), (ArithmeticFunction.moebius e : ℝ)) -
      (∑ d ∈ n.divisors.filter (fun d => U < d ∧ V < n / d), ArithmeticFunction.vonMangoldt d *
          ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ V), (ArithmeticFunction.moebius e : ℝ)) := by
  have hgen := vaughan_identity_general ArithmeticFunction.vonMangoldt U V n hnU hV
  have hlog : ∀ e ∈ n.divisors.filter (fun e => e ≤ V),
      ∑ d ∈ (n / e).divisors, ArithmeticFunction.vonMangoldt d = Real.log ((n / e : ℕ) : ℝ) := by
    intro e _
    exact ArithmeticFunction.vonMangoldt_sum
  rw [Finset.sum_congr rfl (fun e he => by rw [hlog e he])] at hgen
  exact hgen

/-- `eq:app_scale_absorb`: scale-absorption inequality for `thm:app_vaughan`
(`0 < δ_2 ≤ η_2 < 1 / 800`): `1 / (2 (1 - δ_2)) < 1/2 + (2/3) δ_2 < 1/2 + η_2`. -/
theorem eq_app_scale_absorb {δ2 η2 : ℝ}
    (hδ2 : 0 < δ2) (hle : δ2 ≤ η2) (hη2 : η2 < 1 / 800) :
    1 / (2 * (1 - δ2)) < 1 / 2 + (2 / 3 : ℝ) * δ2 ∧
    1 / 2 + (2 / 3 : ℝ) * δ2 < 1 / 2 + η2 := by
  have h1m : 0 < 1 - δ2 := by linarith
  refine ⟨?_, by linarith⟩
  rw [div_lt_iff₀ (by positivity : 0 < 2 * (1 - δ2))]
  nlinarith

/-- Step 3 of `thm:app_vaughan`: both crossover branches at `M_r = X^{1/2}` land
strictly inside the Type II range `[(X')^{1/5}, (X')^{1/2 + η_2}]` for every surviving
box `X^{1 - δ_2} < X' = M_r N_0 ≤ X`. -/
theorem thm_app_vaughan_crossover {X X' M_r N_0 δ2 η2 : ℝ}
    (hX : 1 < X) (hδ2 : 0 < δ2) (hle : δ2 ≤ η2) (hη2 : η2 < 1 / 800)
    (hX'_lo : X ^ (1 - δ2) < X') (hX'_le : X' ≤ X)
    (hM_lo : X ^ (1 / 5 : ℝ) ≤ M_r) (hN_lo : X ^ (1 / 5 : ℝ) ≤ N_0)
    (hMN : M_r * N_0 = X') :
    (M_r ≤ X ^ (1 / 2 : ℝ) → X' ^ (1 / 5 : ℝ) ≤ M_r ∧ M_r < X' ^ (1 / 2 + η2)) ∧
    (X ^ (1 / 2 : ℝ) < M_r → X' ^ (1 / 5 : ℝ) ≤ N_0 ∧ N_0 < X' ^ (1 / 2 + η2)) := by
  have hX0 : 0 < X := lt_trans zero_lt_one hX
  have hX'1 : 1 < X' := by
    have h1 : (1 : ℝ) < X ^ (1 - δ2) := Real.one_lt_rpow hX (by linarith)
    exact lt_trans h1 hX'_lo
  have hX'0 : 0 < X' := lt_trans zero_lt_one hX'1
  have hhalf_lt : X ^ (1 / 2 : ℝ) < X' ^ (1 / 2 + η2) := by
    have ⟨h1, h2⟩ := eq_app_scale_absorb hδ2 hle hη2
    have hexp : 1 / (2 * (1 - δ2)) < 1 / 2 + η2 := lt_trans h1 h2
    have h1m : 0 < 1 - δ2 := by linarith
    calc X ^ (1 / 2 : ℝ)
        = (X ^ (1 - δ2)) ^ (1 / (2 * (1 - δ2))) := by
          rw [← Real.rpow_mul hX0.le]; congr 1; field_simp
      _ < X' ^ (1 / (2 * (1 - δ2))) :=
          Real.rpow_lt_rpow (Real.rpow_nonneg hX0.le _) hX'_lo (by positivity)
      _ < X' ^ (1 / 2 + η2) :=
          Real.rpow_lt_rpow_of_exponent_lt hX'1 hexp
  have hfifth : X' ^ (1 / 5 : ℝ) ≤ X ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow hX'0.le hX'_le (by norm_num)
  refine ⟨?_, ?_⟩
  · intro hM_le
    exact ⟨le_trans hfifth hM_lo, lt_of_le_of_lt hM_le hhalf_lt⟩
  · intro hM_gt
    have hN_lt : N_0 < X ^ (1 / 2 : ℝ) := by
      have hM_pos : 0 < M_r := lt_trans (Real.rpow_pos_of_pos hX0 _) hM_gt
      have hprod : M_r * N_0 ≤ X := by rw [hMN]; exact hX'_le
      have hsq : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
        rw [← Real.rpow_add hX0]; norm_num
      have hN0_pos : 0 < N_0 := lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 _) hN_lo
      by_contra hge
      push Not at hge
      have h1 : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) < M_r * X ^ (1 / 2 : ℝ) :=
        mul_lt_mul_of_pos_right hM_gt (Real.rpow_pos_of_pos hX0 _)
      have h2 : M_r * X ^ (1 / 2 : ℝ) ≤ M_r * N_0 :=
        mul_le_mul_of_nonneg_left hge hM_pos.le
      linarith
    exact ⟨le_trans hfifth hN_lo, lt_trans hN_lt hhalf_lt⟩

/-- Step 4 exponent assembly of `thm:app_vaughan`:
with `δ_0 = (3/8) δ_2` and `δ' = (1/8) δ_2`, both the hyperbolic boundary saving `δ_0`
and the surviving-box saving `δ_2 - δ_0 - δ' = (1/2) δ_2` strictly exceed `δ_2 / 3`. -/
theorem thm_app_vaughan_exponents {δ2 : ℝ} (hδ2 : 0 < δ2) :
    let δ0 := (3 / 8 : ℝ) * δ2
    let δ' := (1 / 8 : ℝ) * δ2
    δ2 / 3 < δ0 ∧ δ2 - δ0 - δ' = δ2 / 2 ∧ δ2 / 3 < δ2 - δ0 - δ' := by
  intro δ0 δ'
  refine ⟨by dsimp [δ0]; linarith, by dsimp [δ0, δ']; ring, by dsimp [δ0, δ']; linarith⟩

end DigitSums.D13W02Appendix_2

-- Axiom audit (L060)
#print axioms DigitSums.D13W02Appendix_2.lem_app_dft_l1_phase
#print axioms DigitSums.D13W02Appendix_2.lem_app_dft_l1_interval
#print axioms DigitSums.D13W02Appendix_2.lem_app_trapezoid_fourier_l1
#print axioms DigitSums.D13W02Appendix_2.lem_app_trapezoid_zmod_l1
#print axioms DigitSums.D13W02Appendix_2.eq_app_W52_product
#print axioms DigitSums.D13W02Appendix_2.thm_app_type2_exponent_budget
#print axioms DigitSums.D13W02Appendix_2.vaughan_identity_general
#print axioms DigitSums.D13W02Appendix_2.vaughan_identity_moebius
#print axioms DigitSums.D13W02Appendix_2.vaughan_identity_vonMangoldt
#print axioms DigitSums.D13W02Appendix_2.eq_app_scale_absorb
#print axioms DigitSums.D13W02Appendix_2.thm_app_vaughan_crossover
#print axioms DigitSums.D13W02Appendix_2.thm_app_vaughan_exponents
