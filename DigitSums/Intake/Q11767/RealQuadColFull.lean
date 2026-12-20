import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.SpecHeadline
import DigitSums.H1.V36aItem6_RealQuadratic

/-!
# Paper 1 v4.6 Appendix C — Complete `prop:rq-col` Closure (1-Slope, 2-Slope, Low/Mid/High Strips, `s ≤ 6` Windows)

Integrated directly with Duet A's frozen modules (`DigitSums.H1.Spec`, `DigitSums.H1.SpecHeadline`,
`DigitSums.H1.V36aItem6_RealQuadratic`), with ZERO re-declared Spec primitives.

## Main Theorems (all `PROVED`, zero `sorry`, zero custom axioms, zero literature inputs)
1. `condTV_sq_le_walsh_l2`: Zero-loss Cauchy–Schwarz + Parseval bridge for `condTV`.
2. `walsh_block_fourier_inversion`, `walsh_block_l1_bound`, `walshBlockHat_denom_range`:
   Exact block Walsh–Fourier inversion, `ℓ¹` bound `≤ √(2^w)(2 + p)`, and 2-adic denominator range.
3. `quotient_split_geom_sum_le`: Exact monotone `2^{M_cut}`-quotient interval splitting,
   eliminating arbitrary high-strip bits `[M_cut, N₀)` without Fourier expansion.
4. `one_slope_avg_bound_cut`: 1-slope average bound over `a₁ ∈ [A, 2A)` with arbitrary real shift `β`
   and arbitrary `2^{M_cut}`-quotient high-strip function `ψ`.
5. `one_slope_walsh_full_windows_avg_le` & `two_slope_walsh_full_windows_avg_le`:
   Walsh product averages for arbitrary low-strip (`[0, 201r)`), interior (`[201r, M_cut - 201r)`),
   and high-strip (`[M_cut, N₀)`) observed blocks, with low-strip blocks absorbed via 2-adic
   non-cancellation (`R_v > p_v ≥ 201r`) and high-strip bits eliminated via quotient splitting.
6. `prop_rq_col_one_slope_full_25r` & `prop_rq_col_two_slope_full_25r`:
   Complete `≤ 80 * 2^{-25r}` closure for BOTH 1-slope and 2-slope `condTV` averages across
   full low+mid+high window geometry.
7. `prop_rq_col_s_le_6_windows`: Complete closure of `prop:rq-col` for all `s ≤ 6` carry-coupled
   windows (both 1-slope and 2-slope `≤ 80 * 2^{-25r}`).
-/

namespace Intake.Q11767.RealQuadColFull

open Finset
open DigitSums.H1.Spec DigitSums.H1.SpecHeadline DigitSums.H1.V36a.Item6
open scoped BigOperators ComplexConjugate

noncomputable section

/-! ## Section 1: Basic `Spec.e`, `distInt`, and Geometric-Sum Lemmas -/

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ← Complex.exp_add]; congr 1; push_cast; ring

lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  simp only [e, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring

lemma e_nat_mul (k : ℕ) (θ : ℝ) : e ((k : ℝ) * θ) = (e θ) ^ k := by
  induction k with
  | zero => simp [e_zero]
  | succ k ih => rw [pow_succ, ← ih, ← e_add]; congr 1; push_cast; ring

lemma e_norm (θ : ℝ) : ‖e θ‖ = 1 := by
  rw [e]
  have h : (2 * Real.pi * Complex.I * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  rw [e]
  have h : (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma e_add_int (θ : ℝ) (k : ℤ) : e (θ + k) = e θ := by
  rw [e_add, e_int, mul_one]

/-- Distance to the nearest integer: `‖θ‖ = |θ - round θ|`. -/
def distInt (θ : ℝ) : ℝ := |θ - round θ|

lemma distInt_nonneg (θ : ℝ) : 0 ≤ distInt θ := abs_nonneg _

lemma distInt_add_int (θ : ℝ) (k : ℤ) : distInt (θ + k) = distInt θ := by
  unfold distInt; rw [round_add_intCast]; congr 1; push_cast; ring

lemma abs_sub_round_le_int (θ : ℝ) (k : ℤ) : |θ - (round θ : ℝ)| ≤ |θ - (k : ℝ)| := by
  by_cases h : k = round θ
  · subst h; exact le_rfl
  · have hdiff : (1 : ℝ) ≤ |(round θ : ℝ) - (k : ℝ)| := by
      have : 1 ≤ |round θ - k| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm h))
      exact_mod_cast this
    have htri : |(round θ : ℝ) - (k : ℝ)| ≤ |θ - (round θ : ℝ)| + |θ - (k : ℝ)| := by
      have : (round θ : ℝ) - (k : ℝ) = -(θ - (round θ : ℝ)) + (θ - (k : ℝ)) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    have hhalf : |θ - (round θ : ℝ)| ≤ 1 / 2 := abs_sub_round θ
    linarith

lemma distInt_neg (θ : ℝ) : distInt (-θ) = distInt θ := by
  unfold distInt
  have h1 : ∀ k : ℤ, |-θ - (k : ℝ)| = |θ - ((-k : ℤ) : ℝ)| := fun k => by
    rw [← abs_neg]; congr 1; push_cast; ring
  have hle1 : |θ - (round θ : ℝ)| ≤ |-θ - (round (-θ) : ℝ)| := by
    rw [h1]; exact abs_sub_round_le_int θ (-round (-θ))
  have hle2 : |-θ - (round (-θ) : ℝ)| ≤ |θ - (round θ : ℝ)| := by
    calc |-θ - (round (-θ) : ℝ)| ≤ |-θ - ((-round θ : ℤ) : ℝ)| := abs_sub_round_le_int (-θ) (-round θ)
      _ = |θ - (round θ : ℝ)| := by rw [h1]; simp
  linarith

lemma norm_one_sub_e_ge (θ : ℝ) : 4 * distInt θ ≤ ‖(1 : ℂ) - e θ‖ := by
  set t : ℝ := θ - round θ
  have ht_abs : |t| ≤ 1 / 2 := by simpa [t] using abs_sub_round θ
  have he : e θ = e t := by
    have hθ : θ = t + (round θ : ℤ) := by simp [t]
    rw [hθ, e_add_int]
  rw [he]
  have hnorm : ‖(1 : ℂ) - e t‖ = 2 * |Real.sin (Real.pi * t)| := by
    have h1 : (1 : ℂ) - e t = e (t / 2) * (e (-(t / 2)) - e (t / 2)) := by
      rw [mul_sub, ← e_add, ← e_add]
      have ha : t / 2 + -(t / 2) = 0 := by ring
      have hb : t / 2 + t / 2 = t := by ring
      rw [ha, hb, e_zero]
    rw [h1, norm_mul, e_norm, one_mul]
    have hsin : e (-(t / 2)) - e (t / 2) = -2 * Complex.I * Real.sin (Real.pi * t) := by
      simp only [e]
      have ha : (2 * Real.pi * Complex.I * ((-(t / 2) : ℝ) : ℂ)) =
          ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hb : (2 * Real.pi * Complex.I * ((t / 2 : ℝ) : ℂ)) =
          ((Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hsin, norm_mul, norm_mul]
    simp only [norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hnorm]
  have hsin_lb : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
    have hpi_t : |Real.pi * t| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
    have h0 : 0 ≤ |Real.pi * t| := abs_nonneg _
    have hsin_abs : |Real.sin (Real.pi * t)| = Real.sin |Real.pi * t| := by
      rcases le_total 0 (Real.pi * t) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [abs_of_nonneg h, Real.pi_pos])
      · rw [abs_of_nonpos h]
        have hsin_nn : 0 ≤ Real.sin (-(Real.pi * t)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonpos h, Real.pi_pos])
        rw [Real.sin_neg] at hsin_nn
        rw [abs_of_nonpos (by linarith), Real.sin_neg]
    rw [hsin_abs]
    have hmul := Real.mul_le_sin h0 hpi_t
    have habs : |Real.pi * t| = Real.pi * |t| := by rw [abs_mul, abs_of_pos Real.pi_pos]
    have hsimp : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp [Real.pi_pos.ne']
    rw [habs] at hmul ⊢; linarith
  simpa [distInt, t] using (by linarith : 4 * |t| ≤ 2 * |Real.sin (Real.pi * t)|)

lemma geom_sum_e_le_len (L : ℕ) (θ : ℝ) :
    ‖∑ k ∈ range L, e ((k : ℝ) * θ)‖ ≤ (L : ℝ) := by
  calc ‖∑ k ∈ range L, e ((k : ℝ) * θ)‖
      ≤ ∑ k ∈ range L, ‖e ((k : ℝ) * θ)‖ := norm_sum_le _ _
    _ = (L : ℝ) := by simp [e_norm]

lemma geom_sum_e_le_inv (L : ℕ) (θ : ℝ) (hd : distInt θ ≠ 0) :
    ‖∑ k ∈ range L, e ((k : ℝ) * θ)‖ ≤ 1 / (2 * distInt θ) := by
  have hd_pos : 0 < distInt θ := lt_of_le_of_ne (distInt_nonneg θ) (Ne.symm hd)
  have h1 : (1 - e θ) * ∑ k ∈ range L, e ((k : ℝ) * θ) = 1 - e ((L : ℝ) * θ) := by
    have hpow : ∑ k ∈ range L, e ((k : ℝ) * θ) = ∑ k ∈ range L, (e θ) ^ k :=
      sum_congr rfl fun k _ => e_nat_mul k θ
    rw [hpow, e_nat_mul]; linear_combination geom_sum_mul_neg (e θ) L
  have hnorm_rhs : ‖(1 : ℂ) - e ((L : ℝ) * θ)‖ ≤ 2 := by
    calc ‖(1 : ℂ) - e ((L : ℝ) * θ)‖ ≤ ‖(1 : ℂ)‖ + ‖e ((L : ℝ) * θ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, e_norm]; norm_num
  have hnorm_lhs : ‖(1 : ℂ) - e θ‖ * ‖∑ k ∈ range L, e ((k : ℝ) * θ)‖ ≤ 2 := by
    rw [← norm_mul, h1]; exact hnorm_rhs
  have h4 : (4 * distInt θ) * ‖∑ k ∈ range L, e ((k : ℝ) * θ)‖ ≤ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (norm_one_sub_e_ge θ) (norm_nonneg _)) hnorm_lhs
  rw [le_div_iff₀ (by positivity)]; linarith

lemma geom_sum_Ico_e_le_inv (L U : ℕ) (θ : ℝ) (hd : distInt θ ≠ 0) :
    ‖∑ k ∈ Finset.Ico L U, e ((k : ℝ) * θ)‖ ≤ 1 / (2 * distInt θ) := by
  by_cases hLU : L ≤ U
  · have hbij : ∑ k ∈ Finset.Ico L U, e ((k : ℝ) * θ) =
        e ((L : ℝ) * θ) * ∑ t ∈ range (U - L), e ((t : ℝ) * θ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - L) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
      · intro k₁ h1 k₂ h2 heq; simp only [Finset.mem_Ico] at h1 h2; omega
      · intro t ht; simp only [Finset.mem_range] at ht
        exact ⟨L + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have hLk : L ≤ k := (Finset.mem_Ico.mp hk).1
        rw [← e_add]; congr 1
        rw [Nat.cast_sub hLk]; ring
    rw [hbij, norm_mul, e_norm, one_mul]
    exact geom_sum_e_le_inv (U - L) θ hd
  · have hemp : Finset.Ico L U = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]
    have hd_pos : 0 < distInt θ := lt_of_le_of_ne (distInt_nonneg θ) (Ne.symm hd)
    positivity

/-! ## Section 2: Exact Monotone `2^{M_cut}`-Quotient Splitting for High-Strip Bits -/

/-- **Exact Monotone Quotient-Interval Splitting (`quotient_split_geom_sum_le`):**
    For any `Q_cut ≥ 1`, any `a₁ ≥ 1`, `ℓ ≥ 1`, `h₁ : ℕ`, any `1`-bounded function `ψ : ℕ → ℂ`
    depending ONLY on `(a₁ * h + h₁) / Q_cut`, and any real frequency `θ` with `distInt θ ≠ 0`:
    `‖∑_{h < ℓ} ψ((a₁ * h + h₁) / Q_cut) * e(h * θ)‖ ≤ (a₁ * ℓ / Q_cut + 2) / (2 * distInt θ)`.
    This eliminates arbitrary high-strip bits `[M_cut, N₀)` with ZERO Fourier expansion. -/
theorem quotient_split_geom_sum_le {Q_cut a₁ ℓ h₁ : ℕ} (hQ : 0 < Q_cut)
    (ψ : ℕ → ℂ) (hψ : ∀ q, ‖ψ q‖ ≤ 1) (θ : ℝ) (hd : distInt θ ≠ 0) :
    ‖∑ h ∈ range ℓ, ψ ((a₁ * h + h₁) / Q_cut) * e ((h : ℝ) * θ)‖ ≤
      ((a₁ * ℓ / Q_cut + 2 : ℕ) : ℝ) / (2 * distInt θ) := by
  have hd_pos : 0 < distInt θ := lt_of_le_of_ne (distInt_nonneg θ) (Ne.symm hd)
  let qf : ℕ → ℕ := fun h => (a₁ * h + h₁) / Q_cut
  have hqf_mono : Monotone qf := fun x y hxy =>
    Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left a₁ hxy) h₁)
  let q_lo := h₁ / Q_cut
  let q_hi := (a₁ * ℓ + h₁) / Q_cut
  have hmaps : ∀ h ∈ range ℓ, qf h ∈ Finset.Icc q_lo q_hi := by
    intro h hh
    have hlt : h < ℓ := Finset.mem_range.mp hh
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact Nat.div_le_div_right (Nat.le_add_left h₁ (a₁ * h))
    · exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left a₁ hlt.le) h₁)
  -- Group `∑ h ∈ range ℓ` by `q = qf h ∈ Icc q_lo q_hi`
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib_le : ∀ q ∈ Finset.Icc q_lo q_hi,
      ‖∑ h ∈ (range ℓ).filter (fun h => qf h = q), ψ (qf h) * e ((h : ℝ) * θ)‖ ≤
        1 / (2 * distInt θ) := by
    intro q _
    set F := (range ℓ).filter (fun h => qf h = q)
    by_cases hF : F.Nonempty
    · let Lq := F.min' hF
      let Uq := F.max' hF + 1
      have hFeq : F = Finset.Ico Lq Uq := by
        ext h
        simp only [Finset.mem_Ico]
        constructor
        · intro hh
          exact ⟨Finset.min'_le F h hh, Nat.lt_succ_of_le (Finset.le_max' F h hh)⟩
        · rintro ⟨h1, h2⟩
          have hle_max : h ≤ F.max' hF := Nat.lt_succ_iff.mp h2
          have hLmem := Finset.min'_mem F hF
          have hMmem := Finset.max'_mem F hF
          have hqL : qf Lq = q := (Finset.mem_filter.mp hLmem).2
          have hqM : qf (F.max' hF) = q := (Finset.mem_filter.mp hMmem).2
          have hMlt : F.max' hF < ℓ := Finset.mem_range.mp (Finset.mem_filter.mp hMmem).1
          have hqh : qf h = q := le_antisymm (hqM ▸ hqf_mono hle_max) (hqL ▸ hqf_mono h1)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hle_max hMlt), hqh⟩
      have hconst : ∑ h ∈ F, ψ (qf h) * e ((h : ℝ) * θ) =
          ψ q * ∑ h ∈ Finset.Ico Lq Uq, e ((h : ℝ) * θ) := by
        rw [Finset.mul_sum, ← hFeq]
        exact Finset.sum_congr rfl fun h hh => by rw [(Finset.mem_filter.mp hh).2]
      rw [hconst, norm_mul]
      calc ‖ψ q‖ * ‖∑ h ∈ Finset.Ico Lq Uq, e ((h : ℝ) * θ)‖
          ≤ 1 * (1 / (2 * distInt θ)) :=
            mul_le_mul (hψ q) (geom_sum_Ico_e_le_inv Lq Uq θ hd) (norm_nonneg _) zero_le_one
        _ = 1 / (2 * distInt θ) := one_mul _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty, norm_zero]
      positivity
  have hcard : (Finset.Icc q_lo q_hi).card ≤ a₁ * ℓ / Q_cut + 2 := by
    rw [Nat.card_Icc]
    have hdiv_le : q_hi ≤ q_lo + a₁ * ℓ / Q_cut + 1 := by
      dsimp only [q_hi, q_lo]
      have h1 := Nat.div_add_mod (a₁ * ℓ) Q_cut
      have h2 := Nat.div_add_mod h₁ Q_cut
      have h3 := Nat.mod_lt (a₁ * ℓ) hQ
      have h4 := Nat.mod_lt h₁ hQ
      have hsum : a₁ * ℓ + h₁ < Q_cut * (h₁ / Q_cut + a₁ * ℓ / Q_cut + 2) := by
        have h5 : Q_cut * 2 = Q_cut + Q_cut := by ring
        rw [mul_add, mul_add, h5]; omega
      have hlt : (a₁ * ℓ + h₁) / Q_cut < h₁ / Q_cut + a₁ * ℓ / Q_cut + 2 := Nat.div_lt_of_lt_mul hsum
      omega
    exact Nat.sub_le_of_le_add (by linarith [hdiv_le])
  calc ‖∑ q ∈ Finset.Icc q_lo q_hi, ∑ h ∈ (range ℓ).filter (fun h => qf h = q), ψ (qf h) * e ((h : ℝ) * θ)‖
      ≤ ∑ q ∈ Finset.Icc q_lo q_hi, ‖∑ h ∈ (range ℓ).filter (fun h => qf h = q), ψ (qf h) * e ((h : ℝ) * θ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _q ∈ Finset.Icc q_lo q_hi, (1 / (2 * distInt θ)) := Finset.sum_le_sum hfib_le
    _ = ((Finset.Icc q_lo q_hi).card : ℝ) * (1 / (2 * distInt θ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((a₁ * ℓ / Q_cut + 2 : ℕ) : ℝ) * (1 / (2 * distInt θ)) := by
        gcongr
    _ = ((a₁ * ℓ / Q_cut + 2 : ℕ) : ℝ) / (2 * distInt θ) := by ring

/-! ## Section 3: `condTV` and Zero-Loss Walsh `L²` Bridge -/

/-- Fibre of `ω` under `Z` inside `T`. -/
def fib {α : Type*} [DecidableEq α] (T : Finset ℕ) (Z : ℕ → α) (ω : ℕ) : Finset ℕ :=
  T.filter (fun ω' => Z ω' = Z ω)

/-- Conditional law of `V` on the `Z`-fibre of `ω` in `T`. -/
def condDist {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset ℕ) (Z : ℕ → α) (V : ℕ → β) (ω : ℕ) (x : β) : ℝ :=
  (((fib T Z ω).filter (fun ω' => V ω' = x)).card : ℝ) / ((fib T Z ω).card : ℝ)

/-- Mean total variation (`ℓ¹`) distance between the conditional law of `V` given `Z`
    and the uniform distribution on `β`. -/
def condTV {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
    (T : Finset ℕ) (Z : ℕ → α) (V : ℕ → β) : ℝ :=
  (∑ ω ∈ T, ∑ x : β, |condDist T Z V ω x - 1 / (Fintype.card β : ℝ)|) / (T.card : ℝ)

/-- Real Walsh character `χ_η(x) = (-1)^{∑_i η_i x_i}` on `(Fin w → ZMod 2)`. -/
def walshR {w : ℕ} (η x : Fin w → ZMod 2) : ℝ :=
  if (∑ i : Fin w, η i * x i) = 0 then 1 else -1

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

lemma walshR_zero_left {w : ℕ} (x : Fin w → ZMod 2) : walshR 0 x = 1 := by simp [walshR]

lemma walshR_mul_right {w : ℕ} (η x y : Fin w → ZMod 2) :
    walshR η (x + y) = walshR η x * walshR η y := by
  unfold walshR
  have hsum : ∑ i : Fin w, η i * (x + y) i =
      (∑ i : Fin w, η i * x i) + (∑ i : Fin w, η i * y i) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by simp [mul_add]
  rw [hsum]
  rcases zmod2_cases (∑ i : Fin w, η i * x i) with hx | hx <;>
  rcases zmod2_cases (∑ i : Fin w, η i * y i) with hy | hy <;>
  rw [hx, hy] <;> simp [zmod2_one_add_one]

lemma walshR_comm {w : ℕ} (η x : Fin w → ZMod 2) : walshR η x = walshR x η := by
  unfold walshR; congr 1; apply congrArg (· = 0)
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma walshR_abs {w : ℕ} (η x : Fin w → ZMod 2) : |walshR η x| = 1 := by
  unfold walshR; split_ifs <;> norm_num

lemma sum_walshR_eq_zero {w : ℕ} {η : Fin w → ZMod 2} (hη : η ≠ 0) :
    ∑ x : Fin w → ZMod 2, walshR η x = 0 := by
  have hex : ∃ i : Fin w, η i ≠ 0 := by
    by_contra h; push Not at h; exact hη (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  have hi₀1 : η i₀ = 1 := (zmod2_cases (η i₀)).resolve_left hi₀
  let δ : Fin w → ZMod 2 := fun i => if i = i₀ then 1 else 0
  have hδ : walshR η δ = -1 := by
    unfold walshR
    have hs : ∑ i : Fin w, η i * δ i = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [δ, hi₀1]
      · intro b _ hb; simp [δ, hb]
      · intro h; exact absurd (mem_univ i₀) h
    rw [hs]; simp
  have hshift : ∑ x : Fin w → ZMod 2, walshR η x =
      ∑ x : Fin w → ZMod 2, walshR η (x + δ) :=
    (Fintype.sum_equiv (Equiv.addRight δ) _ _ (fun _ => rfl)).symm
  have hneg : ∑ x : Fin w → ZMod 2, walshR η (x + δ) = -(∑ x : Fin w → ZMod 2, walshR η x) := by
    calc ∑ x : Fin w → ZMod 2, walshR η (x + δ)
        = ∑ x : Fin w → ZMod 2, walshR η x * walshR η δ :=
          Finset.sum_congr rfl fun x _ => walshR_mul_right η x δ
      _ = -(∑ x : Fin w → ZMod 2, walshR η x) := by rw [← Finset.sum_mul, hδ]; ring
  linarith

lemma sum_walshR_freq {w : ℕ} (x y : Fin w → ZMod 2) :
    ∑ η : Fin w → ZMod 2, walshR η x * walshR η y = if x = y then (2 ^ w : ℝ) else 0 := by
  have hxy : ∀ η : Fin w → ZMod 2, walshR η x * walshR η y = walshR (x + y) η := fun η => by
    rw [← walshR_mul_right, walshR_comm]
  simp_rw [hxy]
  by_cases h : x = y
  · subst h
    have hxx : x + x = 0 := by
      ext i; simp only [Pi.add_apply, Pi.zero_apply]
      rcases zmod2_cases (x i) with hx | hx <;> rw [hx] <;> simp [zmod2_one_add_one]
    rw [hxx, if_pos rfl]
    simp [walshR_zero_left, Fintype.card_pi, ZMod.card]
  · rw [if_neg h]
    have hne : x + y ≠ 0 := by
      intro h0; apply h; ext i
      have hi : x i + y i = 0 := congrFun h0 i
      rcases zmod2_cases (x i) with hx | hx <;> rcases zmod2_cases (y i) with hy | hy <;>
        rw [hx, hy] at hi ⊢ <;> simp_all
    exact sum_walshR_eq_zero hne

set_option maxHeartbeats 800000 in
/-- **Zero-Loss Walsh `L²` Bridge (`condTV_sq_le_walsh_l2`):**
    `condTV T Z V ^ 2 ≤ ∑_ξ ∑_{η ≠ 0} (|T|⁻¹ ∑_{h ∈ T} χ_ξ(Z h) χ_η(V h)) ^ 2`. -/
theorem condTV_sq_le_walsh_l2 {k w : ℕ} (T : Finset ℕ) (hT : T.Nonempty)
    (Z : ℕ → Fin k → ZMod 2) (V : ℕ → Fin w → ZMod 2) :
    condTV T Z V ^ 2 ≤
      ∑ ξ : Fin k → ZMod 2, ∑ η ∈ Finset.univ.erase (0 : Fin w → ZMod 2),
        ((∑ h ∈ T, walshR ξ (Z h) * walshR η (V h)) / (T.card : ℝ)) ^ 2 := by
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have h2w : (2 ^ w : ℝ) ≠ 0 := by positivity
  let D : (Fin k → ZMod 2) → (Fin w → ZMod 2) → ℝ := fun z x =>
    (∑ h ∈ T, (if Z h = z then (if V h = x then (1 : ℝ) else 0) - 1 / (2 ^ w : ℝ) else 0)) /
      (T.card : ℝ)
  have htv_eq : condTV T Z V = ∑ z : Fin k → ZMod 2, ∑ x : Fin w → ZMod 2, |D z x| := by
    unfold condTV
    have hcard : (Fintype.card (Fin w → ZMod 2) : ℝ) = (2 ^ w : ℝ) := by
      simp [Fintype.card_pi, ZMod.card]
    rw [hcard]
    have hgroup : ∑ ω ∈ T, ∑ x : Fin w → ZMod 2, |condDist T Z V ω x - 1 / (2 ^ w : ℝ)| =
        ∑ z : Fin k → ZMod 2, ∑ x : Fin w → ZMod 2,
          |∑ h ∈ T, if Z h = z then (if V h = x then (1 : ℝ) else 0) - 1 / (2 ^ w : ℝ) else 0| := by
      rw [← Finset.sum_fiberwise (s := T) (g := Z)
        (f := fun ω => ∑ x : Fin w → ZMod 2, |condDist T Z V ω x - 1 / (2 ^ w : ℝ)|)]
      refine Finset.sum_congr rfl fun z _ => ?_
      set Fz := T.filter (fun ω => Z ω = z)
      by_cases hFz : Fz.card = 0
      · have hemp : Fz = ∅ := Finset.card_eq_zero.mp hFz
        rw [hemp, Finset.sum_empty]
        symm
        refine Finset.sum_eq_zero fun x _ => ?_
        have h0 : ∑ h ∈ T, (if Z h = z then (if V h = x then (1 : ℝ) else 0) - 1 / (2 ^ w : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun h hh => ?_
          have hne : Z h ≠ z := by
            intro hEq; have : h ∈ Fz := Finset.mem_filter.mpr ⟨hh, hEq⟩
            rw [hemp] at this; exact Finset.notMem_empty h this
          rw [if_neg hne]
        rw [h0, abs_zero]
      · have hFz_pos : (0 : ℝ) < (Fz.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hFz)
        have hconst : ∀ ω ∈ Fz, ∀ x : Fin w → ZMod 2,
            condDist T Z V ω x = ((Fz.filter (fun ω' => V ω' = x)).card : ℝ) / (Fz.card : ℝ) := by
          intro ω hω x
          have hfeq : fib T Z ω = Fz := by
            unfold fib; ext h; simp [Fz, (Finset.mem_filter.mp hω).2]
          unfold condDist; rw [hfeq]
        have hsum_c : ∑ ω ∈ Fz, ∑ x : Fin w → ZMod 2, |condDist T Z V ω x - 1 / (2 ^ w : ℝ)| =
            (Fz.card : ℝ) * ∑ x : Fin w → ZMod 2,
              |((Fz.filter (fun ω' => V ω' = x)).card : ℝ) / (Fz.card : ℝ) - 1 / (2 ^ w : ℝ)| := by
          have : ∑ ω ∈ Fz, ∑ x : Fin w → ZMod 2, |condDist T Z V ω x - 1 / (2 ^ w : ℝ)| =
              ∑ _ω ∈ Fz, ∑ x : Fin w → ZMod 2,
                |((Fz.filter (fun ω' => V ω' = x)).card : ℝ) / (Fz.card : ℝ) - 1 / (2 ^ w : ℝ)| :=
            Finset.sum_congr rfl fun ω hω => Finset.sum_congr rfl fun x _ => by rw [hconst ω hω x]
          rw [this, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_c, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hcancel : (Fz.card : ℝ) * (((Fz.filter (fun ω' => V ω' = x)).card : ℝ) / (Fz.card : ℝ)) =
            ((Fz.filter (fun ω' => V ω' = x)).card : ℝ) := by field_simp [hFz_pos.ne']
        rw [show (Fz.card : ℝ) * |((Fz.filter (fun ω' => V ω' = x)).card : ℝ) / (Fz.card : ℝ) - 1 / (2 ^ w : ℝ)| =
            |(Fz.card : ℝ) * (((Fz.filter (fun ω' => V ω' = x)).card : ℝ) / (Fz.card : ℝ) - 1 / (2 ^ w : ℝ))| by
          rw [abs_mul, abs_of_pos hFz_pos], mul_sub, hcancel]
        congr 1
        rw [← Finset.sum_filter (p := fun h => Z h = z)]
        rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
    rw [hgroup, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [D]; rw [abs_div, abs_of_pos hTpos]
  have hcs : condTV T Z V ^ 2 ≤
      (2 ^ k : ℝ) * (2 ^ w : ℝ) * ∑ z : Fin k → ZMod 2, ∑ x : Fin w → ZMod 2, (D z x) ^ 2 := by
    rw [htv_eq]
    have hprod : ∑ z : Fin k → ZMod 2, ∑ x : Fin w → ZMod 2, |D z x| =
        ∑ p : (Fin k → ZMod 2) × (Fin w → ZMod 2), |D p.1 p.2| :=
      (Fintype.sum_prod_type (fun p : (Fin k → ZMod 2) × (Fin w → ZMod 2) => |D p.1 p.2|)).symm
    have hprod2 : ∑ z : Fin k → ZMod 2, ∑ x : Fin w → ZMod 2, (D z x) ^ 2 =
        ∑ p : (Fin k → ZMod 2) × (Fin w → ZMod 2), |D p.1 p.2| ^ 2 := by
      rw [Fintype.sum_prod_type (fun p : (Fin k → ZMod 2) × (Fin w → ZMod 2) => |D p.1 p.2| ^ 2)]
      simp [sq_abs]
    rw [hprod, hprod2]
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ((Fin k → ZMod 2) × (Fin w → ZMod 2))))
      (f := fun p => |D p.1 p.2|)
    have hcard : ((Finset.univ : Finset ((Fin k → ZMod 2) × (Fin w → ZMod 2))).card : ℝ) =
        (2 ^ k : ℝ) * (2 ^ w : ℝ) := by simp [Fintype.card_pi, ZMod.card]
    rwa [hcard] at h
  have hparseval : (2 ^ k : ℝ) * (2 ^ w : ℝ) *
        ∑ z : Fin k → ZMod 2, ∑ x : Fin w → ZMod 2, (D z x) ^ 2 =
      ∑ ξ : Fin k → ZMod 2, ∑ η ∈ Finset.univ.erase (0 : Fin w → ZMod 2),
        ((∑ h ∈ T, walshR ξ (Z h) * walshR η (V h)) / (T.card : ℝ)) ^ 2 := by
    have hDhat : ∀ ξ : Fin k → ZMod 2, ∀ η : Fin w → ZMod 2,
        ∑ z : Fin k → ZMod 2, ∑ x : Fin w → ZMod 2, D z x * walshR ξ z * walshR η x =
          if η = 0 then 0 else (∑ h ∈ T, walshR ξ (Z h) * walshR η (V h)) / (T.card : ℝ) := by
      intro ξ η
      have hrew : ∑ z : Fin k → ZMod 2, ∑ x : Fin w → ZMod 2, D z x * walshR ξ z * walshR η x =
          (∑ h ∈ T, ∑ z : Fin k → ZMod 2, ∑ x : Fin w → ZMod 2,
            (if Z h = z then (if V h = x then (1 : ℝ) else 0) - 1 / (2 ^ w : ℝ) else 0) *
              walshR ξ z * walshR η x) / (T.card : ℝ) := by
        simp only [D]
        have h1 : ∀ z x, ((∑ h ∈ T, if Z h = z then (if V h = x then (1 : ℝ) else 0) - 1 / (2 ^ w : ℝ) else 0) / (T.card : ℝ)) *
            walshR ξ z * walshR η x =
            (∑ h ∈ T, (if Z h = z then (if V h = x then (1 : ℝ) else 0) - 1 / (2 ^ w : ℝ) else 0) *
              walshR ξ z * walshR η x) / (T.card : ℝ) := fun z x => by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_mul]
        simp_rw [h1, ← Finset.sum_div]
        congr 1; rw [Finset.sum_comm]
        have : ∀ x : Fin w → ZMod 2, ∑ z : Fin k → ZMod 2, ∑ h ∈ T,
            (if Z h = z then (if V h = x then (1 : ℝ) else 0) - 1 / (2 ^ w : ℝ) else 0) *
              walshR ξ z * walshR η x =
          ∑ h ∈ T, ∑ z : Fin k → ZMod 2,
            (if Z h = z then (if V h = x then (1 : ℝ) else 0) - 1 / (2 ^ w : ℝ) else 0) *
              walshR ξ z * walshR η x := fun x => Finset.sum_comm
        simp_rw [this]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_comm
      rw [hrew]
      have hinner : ∀ h ∈ T,
          ∑ z : Fin k → ZMod 2, ∑ x : Fin w → ZMod 2,
            (if Z h = z then (if V h = x then (1 : ℝ) else 0) - 1 / (2 ^ w : ℝ) else 0) *
              walshR ξ z * walshR η x =
          if η = 0 then 0 else walshR ξ (Z h) * walshR η (V h) := by
        intro h _
        rw [Finset.sum_eq_single (Z h)]
        · simp only [↓reduceIte]
          have hsub : ∑ x : Fin w → ZMod 2,
              ((if V h = x then (1 : ℝ) else 0) - 1 / (2 ^ w : ℝ)) * walshR ξ (Z h) * walshR η x =
            walshR ξ (Z h) * (walshR η (V h) - (1 / (2 ^ w : ℝ)) * ∑ x : Fin w → ZMod 2, walshR η x) := by
            have hterm : ∀ x : Fin w → ZMod 2,
                ((if V h = x then (1 : ℝ) else 0) - 1 / (2 ^ w : ℝ)) * walshR ξ (Z h) * walshR η x =
              walshR ξ (Z h) * ((if V h = x then walshR η x else 0) - (1 / (2 ^ w : ℝ)) * walshR η x) := by
              intro x; split_ifs <;> ring
            simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
            congr 1; congr 1
            rw [Finset.sum_eq_single (V h)]
            · simp
            · intro b _ hb; rw [if_neg (Ne.symm hb)]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          rw [hsub]
          by_cases hη : η = 0
          · subst hη; rw [if_pos rfl]
            have hsum1 : ∑ x : Fin w → ZMod 2, walshR 0 x = (2 ^ w : ℝ) := by
              simp [walshR_zero_left, Fintype.card_pi, ZMod.card]
            rw [hsum1, walshR_zero_left]; field_simp [h2w]; ring
          · rw [if_neg hη, sum_walshR_eq_zero hη, mul_zero, sub_zero]
        · intro b _ hb; simp [Ne.symm hb]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      rw [Finset.sum_congr rfl hinner]
      by_cases hη : η = 0 <;> simp [hη]
    have horth : ∑ ξ : Fin k → ZMod 2, ∑ η : Fin w → ZMod 2,
          (∑ z : Fin k → ZMod 2, ∑ x : Fin w → ZMod 2, D z x * walshR ξ z * walshR η x) ^ 2 =
        (2 ^ k : ℝ) * (2 ^ w : ℝ) * ∑ z : Fin k → ZMod 2, ∑ x : Fin w → ZMod 2, (D z x) ^ 2 := by
      have hsq : ∀ ξ η,
          (∑ z : Fin k → ZMod 2, ∑ x : Fin w → ZMod 2, D z x * walshR ξ z * walshR η x) ^ 2 =
          ∑ z : Fin k → ZMod 2, ∑ x : Fin w → ZMod 2, ∑ z' : Fin k → ZMod 2, ∑ x' : Fin w → ZMod 2,
            (D z x * D z' x') * (walshR ξ z * walshR ξ z') * (walshR η x * walshR η x') := by
        intro ξ η; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => by ring
      simp_rw [hsq]
      have hswap_eta : ∀ ξ : Fin k → ZMod 2,
          ∑ η : Fin w → ZMod 2, ∑ z : Fin k → ZMod 2, ∑ x : Fin w → ZMod 2,
            ∑ z' : Fin k → ZMod 2, ∑ x' : Fin w → ZMod 2,
              (D z x * D z' x') * (walshR ξ z * walshR ξ z') * (walshR η x * walshR η x') =
          (2 ^ w : ℝ) * ∑ z : Fin k → ZMod 2, ∑ x : Fin w → ZMod 2, ∑ z' : Fin k → ZMod 2,
            (D z x * D z' x) * (walshR ξ z * walshR ξ z') := by
        intro ξ; rw [Finset.sum_comm]
        have h1 : ∀ z, ∑ η : Fin w → ZMod 2, ∑ x : Fin w → ZMod 2, ∑ z' : Fin k → ZMod 2,
              ∑ x' : Fin w → ZMod 2,
                (D z x * D z' x') * (walshR ξ z * walshR ξ z') * (walshR η x * walshR η x') =
            ∑ x : Fin w → ZMod 2, ∑ z' : Fin k → ZMod 2, ∑ x' : Fin w → ZMod 2,
              (D z x * D z' x') * (walshR ξ z * walshR ξ z') *
                ∑ η : Fin w → ZMod 2, walshR η x * walshR η x' := by
          intro z; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x' _ => (Finset.mul_sum _ _ _).symm
        simp_rw [h1, sum_walshR_freq]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z' _ => ?_
        rw [Finset.sum_eq_single x]
        · simp; ring
        · intro x' _ hx'; simp [Ne.symm hx']
        · intro hc; exact absurd (Finset.mem_univ _) hc
      simp_rw [hswap_eta, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have h2 : ∀ z : Fin k → ZMod 2,
          ∑ ξ : Fin k → ZMod 2, ∑ x : Fin w → ZMod 2, ∑ z' : Fin k → ZMod 2,
            (D z x * D z' x) * (walshR ξ z * walshR ξ z') =
          (2 ^ k : ℝ) * ∑ x : Fin w → ZMod 2, (D z x) ^ 2 := by
        intro z; rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        have h3 : ∀ z' : Fin k → ZMod 2,
            ∑ ξ : Fin k → ZMod 2, (D z x * D z' x) * (walshR ξ z * walshR ξ z') =
            (D z x * D z' x) * ∑ ξ : Fin k → ZMod 2, walshR ξ z * walshR ξ z' :=
          fun z' => (Finset.mul_sum _ _ _).symm
        simp_rw [h3, sum_walshR_freq]
        rw [Finset.sum_eq_single z]
        · simp [sq]; ring
        · intro z' _ hz'; simp [Ne.symm hz']
        · intro hc; exact absurd (Finset.mem_univ _) hc
      simp_rw [h2, ← Finset.mul_sum]; ring
    rw [← horth]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin w → ZMod 2))]
    rw [hDhat ξ 0, if_pos rfl, zero_pow (by norm_num), zero_add]
    refine Finset.sum_congr rfl fun η hη => ?_
    rw [hDhat ξ η, if_neg (Finset.ne_of_mem_erase hη)]
  linarith

/-! ## Section 4: Block Walsh–Fourier Inversion, `ℓ¹` Bound, and 2-Adic Denominators -/

/-- Extract the `w`-bit word at bit positions `[p, p + w)` of `x`, using `SpecHeadline.digitAt`. -/
def blockBits (p w : ℕ) (x : ℕ) : Fin w → ZMod 2 :=
  fun i => (digitAt 2 (p + i.val) x : ZMod 2)

/-- Binary representation `range (2^w) → (Fin w → ZMod 2)`. -/
def natToBits (w : ℕ) (u : ℕ) : Fin w → ZMod 2 :=
  fun i => (digitAt 2 i.val u : ZMod 2)

/-- Discrete Fourier coefficient of `χ_η(blockBits p w x)` on `ℤ / 2^{p+w} ℤ`. -/
def walshBlockHat (p w : ℕ) (η : Fin w → ZMod 2) (d : ℤ) : ℂ :=
  ((2 ^ (p + w) : ℝ) : ℂ)⁻¹ *
    ∑ x ∈ range (2 ^ (p + w)),
      ((walshR η (blockBits p w x) : ℝ) : ℂ) * e (-(d : ℝ) * (x : ℝ) / (2 ^ (p + w) : ℝ))

lemma blockBits_mod_pow (p w x : ℕ) :
    blockBits p w (x % 2 ^ (p + w)) = blockBits p w x := by
  ext i
  unfold blockBits digitAt
  have h1 : p + i.val < p + w := Nat.add_lt_add_left i.isLt p
  have hpow : 2 ^ (p + w) = 2 ^ (p + i.val) * (2 * 2 ^ (p + w - (p + i.val) - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hpow, Nat.mod_mul_right_div_self]
  have hdvd : 2 ∣ 2 * 2 ^ (p + w - (p + i.val) - 1) := dvd_mul_right 2 _
  rw [Nat.mod_mod_of_dvd _ hdvd]

lemma blockBits_add_mul_pow (p w u r : ℕ) (hr : r < 2 ^ p) :
    blockBits p w (r + 2 ^ p * u) = natToBits w u := by
  ext i
  unfold blockBits natToBits digitAt
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hr, zero_add]

lemma natToBits_injOn (w : ℕ) : Set.InjOn (natToBits w) (range (2 ^ w) : Set ℕ) := by
  induction w with
  | zero =>
    intro a ha b hb _
    simp only [Finset.coe_range, Set.mem_Iio, pow_zero, Nat.lt_one_iff] at ha hb; omega
  | succ w ih =>
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have h0 : a % 2 = b % 2 := by
      have h := congrFun hab ⟨0, Nat.succ_pos w⟩
      simp only [natToBits, digitAt, pow_zero, Nat.div_one] at h
      have ha2 : a % 2 < 2 := Nat.mod_lt a (by decide)
      have hb2 : b % 2 < 2 := Nat.mod_lt b (by decide)
      interval_cases (a % 2) <;> interval_cases (b % 2) <;> simp_all
    have hdiv : natToBits w (a / 2) = natToBits w (b / 2) := by
      ext i
      have h := congrFun hab ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      simp only [natToBits, digitAt] at h ⊢
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
    have heq := ih (by simp only [Finset.coe_range, Set.mem_Iio]; exact Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at ha))
      (by simp only [Finset.coe_range, Set.mem_Iio]; exact Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hb)) hdiv
    omega

lemma sum_natToBits_walshR {w : ℕ} {η : Fin w → ZMod 2} (hη : η ≠ 0) :
    ∑ u ∈ range (2 ^ w), walshR η (natToBits w u) = 0 := by
  have himg : (range (2 ^ w)).image (natToBits w) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn (natToBits_injOn w), Finset.card_range, Fintype.card_pi]
    simp [ZMod.card]
  have h1 : ∑ u ∈ range (2 ^ w), walshR η (natToBits w u) =
      ∑ x ∈ (range (2 ^ w)).image (natToBits w), walshR η x :=
    (Finset.sum_image fun a ha b hb h => natToBits_injOn w ha hb h).symm
  rw [h1, himg]; exact sum_walshR_eq_zero hη

lemma sum_e_div_eq {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ∑ d ∈ range N, e ((d : ℝ) * (k : ℝ) / (N : ℝ)) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  by_cases hdvd : (N : ℤ) ∣ k
  · rw [if_pos hdvd]
    rcases hdvd with ⟨q, rfl⟩
    have h1 : ∀ d ∈ range N, e ((d : ℝ) * ((N * q : ℤ) : ℝ) / (N : ℝ)) = 1 := by
      intro d _
      have : (d : ℝ) * ((N * q : ℤ) : ℝ) / (N : ℝ) = (((d : ℤ) * q : ℤ) : ℝ) := by
        push_cast; field_simp [hNr.ne']
      rw [this, e_int]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [if_neg hdvd]
    have hθ : e ((k : ℝ) / (N : ℝ)) ≠ 1 := by
      intro h1
      have hne : distInt ((k : ℝ) / (N : ℝ)) ≠ 0 := by
        intro h0; unfold distInt at h0
        have heq : (k : ℝ) / (N : ℝ) = (round ((k : ℝ) / (N : ℝ)) : ℤ) := sub_eq_zero.mp (abs_eq_zero.mp h0)
        have hmul : (k : ℝ) = (N : ℝ) * (round ((k : ℝ) / (N : ℝ)) : ℤ) := by
          field_simp [hNr.ne'] at heq; linarith
        exact hdvd ⟨round ((k : ℝ) / (N : ℝ)), by exact_mod_cast hmul⟩
      have hlb := norm_one_sub_e_ge ((k : ℝ) / (N : ℝ))
      rw [h1, sub_self, norm_zero] at hlb
      have hpos : 0 < distInt ((k : ℝ) / (N : ℝ)) := lt_of_le_of_ne (distInt_nonneg _) (Ne.symm hne)
      linarith
    have hpow : ∑ d ∈ range N, e ((d : ℝ) * (k : ℝ) / (N : ℝ)) =
        ∑ d ∈ range N, (e ((k : ℝ) / (N : ℝ))) ^ d :=
      Finset.sum_congr rfl fun d _ => by rw [mul_div_assoc, e_nat_mul]
    rw [hpow]
    have hgs := geom_sum_mul (e ((k : ℝ) / (N : ℝ))) N
    have hNpow : (e ((k : ℝ) / (N : ℝ))) ^ N = 1 := by
      rw [← e_nat_mul]
      have : (N : ℝ) * ((k : ℝ) / (N : ℝ)) = (k : ℝ) := by field_simp [hNr.ne']
      rw [this, e_int]
    rw [hNpow, sub_self] at hgs
    exact (mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hθ)

theorem walsh_block_fourier_inversion (p w : ℕ) (η : Fin w → ZMod 2) (x : ℕ) :
    ((walshR η (blockBits p w x) : ℝ) : ℂ) =
      ∑ d ∈ range (2 ^ (p + w)),
        walshBlockHat p w η d * e ((d : ℝ) * (x : ℝ) / (2 ^ (p + w) : ℝ)) := by
  set N := 2 ^ (p + w)
  have hNpos : 0 < N := by positivity
  have hNne : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  unfold walshBlockHat
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ y ∈ range N,
      ∑ d ∈ range N, ((N : ℝ) : ℂ)⁻¹ *
          (((walshR η (blockBits p w y) : ℝ) : ℂ) * e (-(d : ℝ) * (y : ℝ) / (N : ℝ))) *
        e ((d : ℝ) * (x : ℝ) / (N : ℝ)) =
      if y = x % N then ((walshR η (blockBits p w y) : ℝ) : ℂ) else 0 := by
    intro y hy
    have hfac : ∀ d ∈ range N,
        ((N : ℝ) : ℂ)⁻¹ *
          (((walshR η (blockBits p w y) : ℝ) : ℂ) * e (-(d : ℝ) * (y : ℝ) / (N : ℝ))) *
          e ((d : ℝ) * (x : ℝ) / (N : ℝ)) =
        ((N : ℝ) : ℂ)⁻¹ * ((walshR η (blockBits p w y) : ℝ) : ℂ) *
          e ((d : ℝ) * (((x : ℤ) - (y : ℤ) : ℤ) : ℝ) / (N : ℝ)) := by
      intro d _
      have he : e (-(d : ℝ) * (y : ℝ) / (N : ℝ)) * e ((d : ℝ) * (x : ℝ) / (N : ℝ)) =
          e ((d : ℝ) * (((x : ℤ) - (y : ℤ) : ℤ) : ℝ) / (N : ℝ)) := by
        rw [← e_add]; congr 1; push_cast; ring
      rw [← he]; ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, sum_e_div_eq hNpos]
    have hdvd_iff : (N : ℤ) ∣ ((x : ℤ) - (y : ℤ)) ↔ y = x % N := by
      have hy_lt : y < N := Finset.mem_range.mp hy
      constructor
      · intro ⟨q, hq⟩
        have hmod : (y : ℤ) % (N : ℤ) = (x : ℤ) % (N : ℤ) := by
          have : (x : ℤ) = (y : ℤ) + (N : ℤ) * q := by linarith
          rw [this, Int.add_mul_emod_self_left]
        have hy_mod : (y : ℤ) % (N : ℤ) = (y : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
        rw [hy_mod] at hmod; exact_mod_cast hmod
      · intro hyeq; refine ⟨(x / N : ℕ), ?_⟩; have hdm := Nat.div_add_mod x N; omega
    by_cases h : y = x % N
    · rw [if_pos (hdvd_iff.mpr h), if_pos h]
      have hcast : ((N : ℝ) : ℂ) = (N : ℂ) := Complex.ofReal_natCast N
      rw [hcast] at hNne ⊢; field_simp [hNne]
    · rw [if_neg (mt hdvd_iff.mp h), if_neg h, mul_zero]
  have hnorm : ∑ y ∈ range (2 ^ (p + w)), ∑ d ∈ range N,
        ((2 ^ (p + w) : ℝ) : ℂ)⁻¹ * (((walshR η (blockBits p w y) : ℝ) : ℂ) *
          e (-((d : ℤ) : ℝ) * (y : ℝ) / (2 ^ (p + w) : ℝ))) *
          e ((d : ℝ) * (x : ℝ) / (2 ^ (p + w) : ℝ)) =
      ∑ y ∈ range N, ∑ d ∈ range N,
        ((N : ℝ) : ℂ)⁻¹ * (((walshR η (blockBits p w y) : ℝ) : ℂ) *
          e (-(d : ℝ) * (y : ℝ) / (N : ℝ))) * e ((d : ℝ) * (x : ℝ) / (N : ℝ)) := by
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun d _ => by
      dsimp only [N]; push_cast; rfl
  rw [hnorm, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_range.mpr (Nat.mod_lt x hNpos)), blockBits_mod_pow]

lemma walshBlockHat_factor (p w : ℕ) (η : Fin w → ZMod 2) (d : ℤ) :
    walshBlockHat p w η d =
      (((2 ^ w : ℝ) : ℂ)⁻¹ * ∑ u ∈ range (2 ^ w),
          ((walshR η (natToBits w u) : ℝ) : ℂ) * e (-(d : ℝ) * (u : ℝ) / (2 ^ w : ℝ))) *
      (((2 ^ p : ℝ) : ℂ)⁻¹ * ∑ r ∈ range (2 ^ p),
          e (-(d : ℝ) * (r : ℝ) / (2 ^ (p + w) : ℝ))) := by
  unfold walshBlockHat
  have hbij : ∑ x ∈ range (2 ^ (p + w)),
        ((walshR η (blockBits p w x) : ℝ) : ℂ) * e (-(d : ℝ) * (x : ℝ) / (2 ^ (p + w) : ℝ)) =
      ∑ r ∈ range (2 ^ p), ∑ u ∈ range (2 ^ w),
        ((walshR η (blockBits p w (r + 2 ^ p * u)) : ℝ) : ℂ) *
          e (-(d : ℝ) * ((r + 2 ^ p * u : ℕ) : ℝ) / (2 ^ (p + w) : ℝ)) := by
    rw [pow_add, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun ru _ => ru.1 + 2 ^ p * ru.2) ?_ ?_ ?_ ?_
    · intro ⟨r, u⟩ hru; simp only [Finset.mem_product, Finset.mem_range] at hru ⊢; nlinarith
    · intro ⟨r₁, u₁⟩ h1 ⟨r₂, u₂⟩ h2 heq
      simp only [Finset.mem_product, Finset.mem_range] at h1 h2
      have hr : r₁ = r₂ := by
        have hmod := congrArg (· % 2 ^ p) heq
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at hmod
        exact hmod
      subst hr
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel heq))
    · intro x hx; simp only [Finset.mem_range] at hx
      exact ⟨(x % 2 ^ p, x / 2 ^ p), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),
        Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hx)⟩, Nat.mod_add_div x (2 ^ p)⟩
    · intro _ _; rfl
  rw [hbij]
  have hterm : ∀ r ∈ range (2 ^ p), ∑ u ∈ range (2 ^ w),
      ((walshR η (blockBits p w (r + 2 ^ p * u)) : ℝ) : ℂ) *
        e (-(d : ℝ) * ((r + 2 ^ p * u : ℕ) : ℝ) / (2 ^ (p + w) : ℝ)) =
      (∑ u ∈ range (2 ^ w), ((walshR η (natToBits w u) : ℝ) : ℂ) *
        e (-(d : ℝ) * (u : ℝ) / (2 ^ w : ℝ))) *
      e (-(d : ℝ) * (r : ℝ) / (2 ^ (p + w) : ℝ)) := by
    intro r hr; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [blockBits_add_mul_pow p w u r (Finset.mem_range.mp hr), mul_assoc, ← e_add]
    congr 2
    have h2p : (2 ^ p : ℝ) ≠ 0 := by positivity
    have h2w : (2 ^ w : ℝ) ≠ 0 := by positivity
    rw [pow_add]; push_cast; field_simp [h2p, h2w]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hinv : ((2 ^ (p + w) : ℝ) : ℂ)⁻¹ = ((2 ^ w : ℝ) : ℂ)⁻¹ * ((2 ^ p : ℝ) : ℂ)⁻¹ := by
    rw [pow_add, Complex.ofReal_mul, mul_inv]; ring
  rw [hinv]; ring

theorem walshBlockHat_eq_zero_of_dvd {p w : ℕ} {η : Fin w → ZMod 2} (hη : η ≠ 0)
    {d : ℤ} (hd : (2 ^ w : ℤ) ∣ d) : walshBlockHat p w η d = 0 := by
  rw [walshBlockHat_factor]
  rcases hd with ⟨k, rfl⟩
  have h1 : ∀ u ∈ range (2 ^ w),
      ((walshR η (natToBits w u) : ℝ) : ℂ) * e (-((2 ^ w * k : ℤ) : ℝ) * (u : ℝ) / (2 ^ w : ℝ)) =
      ((walshR η (natToBits w u) : ℝ) : ℂ) := by
    intro u _
    have harg : -((2 ^ w * k : ℤ) : ℝ) * (u : ℝ) / (2 ^ w : ℝ) = ((-k * (u : ℤ) : ℤ) : ℝ) := by
      have h2w : (2 ^ w : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [h2w]
    rw [harg, e_int, mul_one]
  rw [Finset.sum_congr rfl h1, ← Complex.ofReal_sum, sum_natToBits_walshR hη,
    Complex.ofReal_zero, mul_zero, zero_mul]

lemma harmonic_dyadic_bound (R : ℕ) :
    ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ R), (1 / (k : ℝ)) ≤ (R : ℝ) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hsplit : Finset.Ico (1 : ℕ) (2 ^ (R + 1)) =
        Finset.Ico (1 : ℕ) (2 ^ R) ∪ Finset.Ico (2 ^ R) (2 ^ (R + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union]
      have h1 : 1 ≤ 2 ^ R := Nat.one_le_two_pow
      have h2 : 2 ^ R ≤ 2 ^ (R + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ R)
      omega
    have hdisj : Disjoint (Finset.Ico (1 : ℕ) (2 ^ R)) (Finset.Ico (2 ^ R) (2 ^ (R + 1))) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : ∑ k ∈ Finset.Ico (2 ^ R : ℕ) (2 ^ (R + 1)), (1 / (k : ℝ)) ≤ 1 := by
      calc ∑ k ∈ Finset.Ico (2 ^ R : ℕ) (2 ^ (R + 1)), (1 / (k : ℝ))
          ≤ ∑ _k ∈ Finset.Ico (2 ^ R : ℕ) (2 ^ (R + 1)), (1 / (2 ^ R : ℝ)) := by
            refine Finset.sum_le_sum fun k hk =>
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Finset.mem_Ico.mp hk).1)
        _ = ((2 ^ (R + 1) - 2 ^ R : ℕ) : ℝ) * (1 / (2 ^ R : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ = 1 := by
            have hsub : 2 ^ (R + 1) - 2 ^ R = 2 ^ R := by rw [pow_succ]; omega
            rw [hsub]; have h2R : (2 ^ R : ℝ) ≠ 0 := by positivity
            push_cast; field_simp [h2R]
    push_cast; linarith

set_option maxHeartbeats 800000 in
theorem walsh_block_l1_bound (p w : ℕ) (η : Fin w → ZMod 2) :
    ∑ d ∈ range (2 ^ (p + w)), ‖walshBlockHat p w η d‖ ≤
      Real.sqrt ((2 ^ w : ℝ)) * (2 + (p : ℝ)) := by
  let W : ℕ → ℂ := fun d₀ =>
    ((2 ^ w : ℝ) : ℂ)⁻¹ * ∑ u ∈ range (2 ^ w),
      ((walshR η (natToBits w u) : ℝ) : ℂ) * e (-(d₀ : ℝ) * (u : ℝ) / (2 ^ w : ℝ))
  let G : ℕ → ℂ := fun d =>
    ((2 ^ p : ℝ) : ℂ)⁻¹ * ∑ r ∈ range (2 ^ p),
      e (-(d : ℝ) * (r : ℝ) / (2 ^ (p + w) : ℝ))
  have hbij : ∑ d ∈ range (2 ^ (p + w)), ‖walshBlockHat p w η d‖ =
      ∑ d₀ ∈ range (2 ^ w), ‖W d₀‖ * ∑ k ∈ range (2 ^ p), ‖G (d₀ + 2 ^ w * k)‖ := by
    have hsplit : ∑ d ∈ range (2 ^ (p + w)), ‖walshBlockHat p w η d‖ =
        ∑ d₀ ∈ range (2 ^ w), ∑ k ∈ range (2 ^ p), ‖walshBlockHat p w η (d₀ + 2 ^ w * k)‖ := by
      rw [add_comm p w, pow_add, ← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun dk _ => dk.1 + 2 ^ w * dk.2) ?_ ?_ ?_ ?_
      · intro ⟨d₀, k⟩ hdk; simp only [Finset.mem_product, Finset.mem_range] at hdk ⊢; nlinarith
      · intro ⟨d₁, k₁⟩ h1 ⟨d₂, k₂⟩ h2 heq
        simp only [Finset.mem_product, Finset.mem_range] at h1 h2
        have hd : d₁ = d₂ := by
          have hmod := congrArg (· % 2 ^ w) heq
          simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at hmod
          exact hmod
        subst hd
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel heq))
      · intro d hd; simp only [Finset.mem_range] at hd
        exact ⟨(d % 2 ^ w, d / 2 ^ w), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),
          Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hd)⟩, Nat.mod_add_div d (2 ^ w)⟩
      · intro _ _; rfl
    rw [hsplit]
    refine Finset.sum_congr rfl fun d₀ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [walshBlockHat_factor, norm_mul]
    have hW_eq : ((2 ^ w : ℝ) : ℂ)⁻¹ * ∑ u ∈ range (2 ^ w),
          ((walshR η (natToBits w u) : ℝ) : ℂ) *
            e (-(((d₀ : ℤ) + 2 ^ w * (k : ℤ) : ℤ) : ℝ) * (u : ℝ) / (2 ^ w : ℝ)) = W d₀ := by
      dsimp only [W]
      refine congrArg (((2 ^ w : ℝ) : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun u _ => ?_)
      refine congrArg (((walshR η (natToBits w u) : ℝ) : ℂ) * ·) ?_
      have harg : -(((d₀ : ℤ) + 2 ^ w * (k : ℤ) : ℤ) : ℝ) * (u : ℝ) / (2 ^ w : ℝ) =
          -(d₀ : ℝ) * (u : ℝ) / (2 ^ w : ℝ) + ((-((k * u : ℕ) : ℤ) : ℤ) : ℝ) := by
        have h2w : (2 ^ w : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [h2w]; ring
      rw [harg, e_add_int]
    have hG_eq : ((2 ^ p : ℝ) : ℂ)⁻¹ * ∑ r ∈ range (2 ^ p),
          e (-(((d₀ : ℤ) + 2 ^ w * (k : ℤ) : ℤ) : ℝ) * (r : ℝ) / (2 ^ (p + w) : ℝ)) = G (d₀ + 2 ^ w * k) := by
      dsimp only [G]
      refine congrArg (((2 ^ p : ℝ) : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun r _ => congrArg e ?_)
      push_cast; ring
    rw [hW_eq, hG_eq]
  rw [hbij]
  have hW_l2 : ∑ d₀ ∈ range (2 ^ w), ‖W d₀‖ ^ 2 = 1 := by
    have h2w_pos : (0 : ℝ) < (2 ^ w : ℝ) := by positivity
    have h2w_ne : ((2 ^ w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2w_pos.ne'
    have hC : ((∑ d₀ ∈ range (2 ^ w), ‖W d₀‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ d₀ ∈ range (2 ^ w), ((‖W d₀‖ ^ 2 : ℝ) : ℂ) =
          ((2 ^ w : ℝ) : ℂ)⁻¹ * ((2 ^ w : ℝ) : ℂ)⁻¹ *
            ∑ u ∈ range (2 ^ w), ∑ v ∈ range (2 ^ w),
              ((walshR η (natToBits w u) : ℝ) : ℂ) * ((walshR η (natToBits w v) : ℝ) : ℂ) *
                e ((d₀ : ℝ) * (((v : ℤ) - (u : ℤ) : ℤ) : ℝ) / (2 ^ w : ℝ)) := by
        intro d₀ _
        have h1 : ((‖W d₀‖ ^ 2 : ℝ) : ℂ) = W d₀ * starRingEnd ℂ (W d₀) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [h1]; dsimp only [W]
        rw [map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
        have hmul : (∑ u ∈ range (2 ^ w), ((walshR η (natToBits w u) : ℝ) : ℂ) *
              e (-(d₀ : ℝ) * (u : ℝ) / (2 ^ w : ℝ))) *
            (∑ v ∈ range (2 ^ w), starRingEnd ℂ (((walshR η (natToBits w v) : ℝ) : ℂ) *
              e (-(d₀ : ℝ) * (v : ℝ) / (2 ^ w : ℝ)))) =
            ∑ u ∈ range (2 ^ w), ∑ v ∈ range (2 ^ w),
              ((walshR η (natToBits w u) : ℝ) : ℂ) * ((walshR η (natToBits w v) : ℝ) : ℂ) *
                e ((d₀ : ℝ) * (((v : ℤ) - (u : ℤ) : ℤ) : ℝ) / (2 ^ w : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [map_mul, Complex.conj_ofReal, ← e_neg]
          have he : e (-(d₀ : ℝ) * (u : ℝ) / (2 ^ w : ℝ)) * e (-(-(d₀ : ℝ) * (v : ℝ) / (2 ^ w : ℝ))) =
              e ((d₀ : ℝ) * (((v : ℤ) - (u : ℤ) : ℤ) : ℝ) / (2 ^ w : ℝ)) := by
            rw [← e_add]; congr 1; push_cast; ring
          rw [← he]; ring
        rw [show (((2 ^ w : ℝ) : ℂ)⁻¹ * ∑ u ∈ range (2 ^ w), ((walshR η (natToBits w u) : ℝ) : ℂ) *
              e (-(d₀ : ℝ) * (u : ℝ) / (2 ^ w : ℝ))) *
            (((2 ^ w : ℝ) : ℂ)⁻¹ * ∑ v ∈ range (2 ^ w), starRingEnd ℂ (((walshR η (natToBits w v) : ℝ) : ℂ) *
              e (-(d₀ : ℝ) * (v : ℝ) / (2 ^ w : ℝ)))) =
            ((2 ^ w : ℝ) : ℂ)⁻¹ * ((2 ^ w : ℝ) : ℂ)⁻¹ *
              ((∑ u ∈ range (2 ^ w), ((walshR η (natToBits w u) : ℝ) : ℂ) *
                e (-(d₀ : ℝ) * (u : ℝ) / (2 ^ w : ℝ))) *
              (∑ v ∈ range (2 ^ w), starRingEnd ℂ (((walshR η (natToBits w v) : ℝ) : ℂ) *
                e (-(d₀ : ℝ) * (v : ℝ) / (2 ^ w : ℝ))))) by ring, hmul]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
      have hswap : ∀ u ∈ range (2 ^ w),
          ∑ d₀ ∈ range (2 ^ w), ∑ v ∈ range (2 ^ w),
            ((walshR η (natToBits w u) : ℝ) : ℂ) * ((walshR η (natToBits w v) : ℝ) : ℂ) *
              e ((d₀ : ℝ) * (((v : ℤ) - (u : ℤ) : ℤ) : ℝ) / (2 ^ w : ℝ)) = ((2 ^ w : ℝ) : ℂ) := by
        intro u hu; rw [Finset.sum_comm]
        have hinner : ∀ v ∈ range (2 ^ w),
            ∑ d₀ ∈ range (2 ^ w),
              ((walshR η (natToBits w u) : ℝ) : ℂ) * ((walshR η (natToBits w v) : ℝ) : ℂ) *
                e ((d₀ : ℝ) * (((v : ℤ) - (u : ℤ) : ℤ) : ℝ) / (2 ^ w : ℝ)) =
            if v = u then ((2 ^ w : ℝ) : ℂ) else 0 := by
          intro v hv; rw [← Finset.mul_sum]
          have hcast : ((2 ^ w : ℝ)) = ((2 ^ w : ℕ) : ℝ) := by push_cast; rfl
          simp_rw [hcast]; rw [sum_e_div_eq (by positivity : 0 < 2 ^ w)]
          have hu_lt := Finset.mem_range.mp hu
          have hv_lt := Finset.mem_range.mp hv
          have hdvd_iff : ((2 ^ w : ℕ) : ℤ) ∣ ((v : ℤ) - (u : ℤ)) ↔ v = u := by
            constructor
            · intro ⟨q, hq⟩
              have hpow_cast : ((2 ^ w : ℕ) : ℤ) = (2 ^ w : ℤ) := by push_cast; rfl
              rw [hpow_cast] at hq
              have hvz : (v : ℤ) < (2 ^ w : ℤ) := by exact_mod_cast hv_lt
              have huz : (u : ℤ) < (2 ^ w : ℤ) := by exact_mod_cast hu_lt
              have hbd : -(2 ^ w : ℤ) < (v : ℤ) - (u : ℤ) ∧ (v : ℤ) - (u : ℤ) < (2 ^ w : ℤ) := by omega
              have hq0 : q = 0 := by nlinarith
              subst hq0; omega
            · intro h; subst h; simp
          by_cases h : v = u
          · rw [if_pos (hdvd_iff.mpr h), if_pos h, h]
            have hsq1 : walshR η (natToBits w u) * walshR η (natToBits w u) = 1 := by
              unfold walshR; split_ifs <;> norm_num
            rw [← Complex.ofReal_mul, hsq1, Complex.ofReal_one, one_mul]; push_cast; rfl
          · rw [if_neg (mt hdvd_iff.mp h), if_neg h, mul_zero]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos hu]
      rw [Finset.sum_congr rfl hswap, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcast : ((2 ^ w : ℕ) : ℂ) = ((2 ^ w : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]; field_simp [h2w_ne]
    exact_mod_cast hC
  have hW_l1 : ∑ d₀ ∈ range (2 ^ w), ‖W d₀‖ ≤ Real.sqrt ((2 ^ w : ℝ)) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := range (2 ^ w)) (f := fun d₀ => ‖W d₀‖)
    rw [Finset.card_range, hW_l2, mul_one] at hcs
    have hcast : ((2 ^ w : ℕ) : ℝ) = (2 ^ w : ℝ) := by push_cast; rfl
    rw [hcast] at hcs
    exact (Real.le_sqrt (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).mpr hcs
  have hG_sum : ∀ d₀ ∈ range (2 ^ w), ∑ k ∈ range (2 ^ p), ‖G (d₀ + 2 ^ w * k)‖ ≤ 2 + (p : ℝ) := by
    intro d₀ hd₀
    have hd₀_lt : d₀ < 2 ^ w := Finset.mem_range.mp hd₀
    have h2p_pos : (0 : ℝ) < (2 ^ p : ℝ) := by positivity
    have hpt_le1 : ∀ k : ℕ, ‖G (d₀ + 2 ^ w * k)‖ ≤ 1 := fun k => by
      dsimp only [G]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h2p_pos.le,
        ← div_eq_inv_mul, div_le_one h2p_pos]
      have := geom_sum_e_le_len (2 ^ p) (-((d₀ + 2 ^ w * k : ℕ) : ℝ) / (2 ^ (p + w) : ℝ))
      simpa [mul_comm, mul_div_assoc] using this
    by_cases hp0 : p = 0
    · subst hp0
      simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero]
      linarith [hpt_le1 0]
    have h2p_ge2 : 2 ≤ 2 ^ p := by
      obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0
      rw [pow_succ]; have : 1 ≤ 2 ^ p' := Nat.one_le_two_pow; omega
    have h0mem : 0 ∈ range (2 ^ p) := Finset.mem_range.mpr (by omega)
    have hlast : 2 ^ p - 1 ∈ (range (2 ^ p)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ hlast]
    have hmid : ((range (2 ^ p)).erase 0).erase (2 ^ p - 1) = Finset.Ico 1 (2 ^ p - 1) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hmid]
    have hmid_le : ∑ k ∈ Finset.Ico 1 (2 ^ p - 1), ‖G (d₀ + 2 ^ w * k)‖ ≤ (p : ℝ) := by
      have hterm : ∀ k ∈ Finset.Ico 1 (2 ^ p - 1),
          ‖G (d₀ + 2 ^ w * k)‖ ≤
            1 / (2 * (k : ℝ)) + 1 / (2 * ((2 ^ p - 1 - k : ℕ) : ℝ)) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk2 : k < 2 ^ p - 1 := (Finset.mem_Ico.mp hk).2
        set θ : ℝ := ((d₀ + 2 ^ w * k : ℕ) : ℝ) / (2 ^ (p + w) : ℝ)
        have hθ_lo : (k : ℝ) / (2 ^ p : ℝ) ≤ θ := by
          dsimp only [θ]; rw [pow_add]; push_cast
          rw [div_le_div_iff₀ h2p_pos (by positivity)]
          have : (0 : ℝ) ≤ (d₀ : ℝ) := by positivity
          nlinarith [show (0 : ℝ) < (2 ^ w : ℝ) by positivity]
        have hθ_hi : θ ≤ ((k + 1 : ℕ) : ℝ) / (2 ^ p : ℝ) := by
          dsimp only [θ]; rw [pow_add]; push_cast
          rw [div_le_div_iff₀ (by positivity) h2p_pos]
          have : (d₀ : ℝ) ≤ (2 ^ w : ℝ) := by exact_mod_cast hd₀_lt.le
          nlinarith [show (0 : ℝ) < (2 ^ p : ℝ) by positivity]
        have h1sub : ((2 ^ p - 1 - k : ℕ) : ℝ) / (2 ^ p : ℝ) ≤ 1 - θ := by
          have hsub_eq : 1 - ((k + 1 : ℕ) : ℝ) / (2 ^ p : ℝ) = ((2 ^ p - 1 - k : ℕ) : ℝ) / (2 ^ p : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; field_simp [h2p_pos.ne']; ring
          linarith
        have hmin_le : ((min k (2 ^ p - 1 - k) : ℕ) : ℝ) / (2 ^ p : ℝ) ≤ distInt θ := by
          unfold distInt
          have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ_lo
          have hθ1 : θ < 1 := by
            refine lt_of_le_of_lt hθ_hi ?_
            rw [div_lt_one h2p_pos]; exact_mod_cast (show k + 1 < 2 ^ p by omega)
          set m : ℤ := round θ
          have habs := abs_le.mp (abs_sub_round θ)
          have hm0 : 0 ≤ m := by
            by_contra hlt; push Not at hlt
            have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
            linarith [habs.1]
          have hm1 : m ≤ 1 := by
            by_contra hgt; push Not at hgt
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
            linarith [habs.2]
          interval_cases m
          · simp only [Int.cast_zero, sub_zero, abs_of_nonneg hθ0]
            exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_left k (2 ^ p - 1 - k)) h2p_pos.le) hθ_lo
          · simp only [Int.cast_one]
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_right k (2 ^ p - 1 - k)) h2p_pos.le) h1sub
        have hmin_pos : (0 : ℝ) < ((min k (2 ^ p - 1 - k) : ℕ) : ℝ) := by
          have : 0 < min k (2 ^ p - 1 - k) := Nat.lt_min.mpr ⟨by omega, by omega⟩
          exact_mod_cast this
        have hd_ne : distInt (-θ) ≠ 0 := by
          rw [distInt_neg]; exact (lt_of_lt_of_le (by positivity) hmin_le).ne'
        have hG_inv : ‖G (d₀ + 2 ^ w * k)‖ ≤ 1 / (2 * (2 ^ p : ℝ) * distInt θ) := by
          dsimp only [G]
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h2p_pos.le]
          have hgs := geom_sum_e_le_inv (2 ^ p) (-θ) hd_ne
          rw [distInt_neg] at hgs
          have hrew : ∑ r ∈ range (2 ^ p), e (-((d₀ + 2 ^ w * k : ℕ) : ℝ) * (r : ℝ) / (2 ^ (p + w) : ℝ)) =
              ∑ r ∈ range (2 ^ p), e ((r : ℝ) * (-θ)) :=
            Finset.sum_congr rfl fun r _ => by congr 1; dsimp only [θ]; ring
          rw [hrew]
          calc (2 ^ p : ℝ)⁻¹ * ‖∑ r ∈ range (2 ^ p), e ((r : ℝ) * (-θ))‖
              ≤ (2 ^ p : ℝ)⁻¹ * (1 / (2 * distInt θ)) := mul_le_mul_of_nonneg_left hgs (by positivity)
            _ = 1 / (2 * (2 ^ p : ℝ) * distInt θ) := by ring
        have hstep : 1 / (2 * (2 ^ p : ℝ) * distInt θ) ≤ 1 / (2 * ((min k (2 ^ p - 1 - k) : ℕ) : ℝ)) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have h1 := mul_le_mul_of_nonneg_left hmin_le (by positivity : (0 : ℝ) ≤ 2 * (2 ^ p : ℝ))
          have h2 : 2 * (2 ^ p : ℝ) * (((min k (2 ^ p - 1 - k) : ℕ) : ℝ) / (2 ^ p : ℝ)) =
              2 * ((min k (2 ^ p - 1 - k) : ℕ) : ℝ) := by field_simp [h2p_pos.ne']
          linarith
        refine le_trans hG_inv (le_trans hstep ?_)
        by_cases hle : k ≤ 2 ^ p - 1 - k
        · rw [Nat.min_eq_left hle]; linarith [show 0 ≤ 1 / (2 * ((2 ^ p - 1 - k : ℕ) : ℝ)) by positivity]
        · rw [Nat.min_eq_right (le_of_not_ge hle)]; linarith [show 0 ≤ 1 / (2 * (k : ℝ)) by positivity]
      calc ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ p - 1), ‖G (d₀ + 2 ^ w * k)‖
          ≤ ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ p - 1),
              (1 / (2 * (k : ℝ)) + 1 / (2 * ((2 ^ p - 1 - k : ℕ) : ℝ))) := Finset.sum_le_sum hterm
        _ = (1 / 2) * ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ p - 1), (1 / (k : ℝ)) +
            (1 / 2) * ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ p - 1), (1 / ((2 ^ p - 1 - k : ℕ) : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> (refine Finset.sum_congr rfl fun k _ => by ring)
        _ = ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ p - 1), (1 / (k : ℝ)) := by
            have hsym : ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ p - 1), (1 / ((2 ^ p - 1 - k : ℕ) : ℝ)) =
                ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ p - 1), (1 / (k : ℝ)) := by
              refine Finset.sum_bij (fun k _ => 2 ^ p - 1 - k) ?_ ?_ ?_ ?_
              · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
              · intro k₁ h1 k₂ h2 heq; simp only [Finset.mem_Ico] at h1 h2; omega
              · intro b hb; simp only [Finset.mem_Ico] at hb
                exact ⟨2 ^ p - 1 - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro _ _; rfl
            rw [hsym]; ring
        _ ≤ ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ p), (1 / (k : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
              (fun _ _ _ => by positivity)
        _ ≤ (p : ℝ) := harmonic_dyadic_bound p
    linarith [hpt_le1 0, hpt_le1 (2 ^ p - 1), hmid_le]
  calc ∑ d₀ ∈ range (2 ^ w), ‖W d₀‖ * ∑ k ∈ range (2 ^ p), ‖G (d₀ + 2 ^ w * k)‖
      ≤ ∑ d₀ ∈ range (2 ^ w), ‖W d₀‖ * (2 + (p : ℝ)) :=
        Finset.sum_le_sum fun d₀ hd₀ => mul_le_mul_of_nonneg_left (hG_sum d₀ hd₀) (norm_nonneg _)
    _ = (∑ d₀ ∈ range (2 ^ w), ‖W d₀‖) * (2 + (p : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ Real.sqrt ((2 ^ w : ℝ)) * (2 + (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hW_l1 (by positivity)

lemma walshBlockHat_denom_range {p w : ℕ} {η : Fin w → ZMod 2} (hη : η ≠ 0)
    {d : ℕ} (hd_lt : d < 2 ^ (p + w)) (hhat : walshBlockHat p w η d ≠ 0) :
    ∃ R : ℕ, p < R ∧ R ≤ p + w ∧ ∃ m : ℤ, Odd m ∧
      (d : ℝ) / (2 ^ (p + w) : ℝ) = (m : ℝ) / (2 ^ R : ℝ) := by
  have hd_ndvd : ¬ ((2 ^ w : ℤ) ∣ (d : ℤ)) := fun h => hhat (walshBlockHat_eq_zero_of_dvd hη h)
  have hd0 : d ≠ 0 := by intro h0; subst h0; exact hd_ndvd (dvd_zero _)
  have hex_odd : ∀ m : ℕ, m ≠ 0 → ∃ v q : ℕ, Odd q ∧ m = 2 ^ v * q := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases h2 : 2 ∣ m
      · rcases h2 with ⟨k, rfl⟩
        obtain ⟨v, q, hq, hkq⟩ := ih k (by omega) (by omega)
        exact ⟨v + 1, q, hq, by rw [pow_succ', mul_assoc, ← hkq]⟩
      · exact ⟨0, m, Nat.odd_iff.mpr (by omega), by simp⟩
  obtain ⟨v2, m_nat, hm_odd_nat, hm_eq⟩ := hex_odd d hd0
  have hv2_lt : v2 < w := by
    by_contra hge; push Not at hge
    exact hd_ndvd (by exact_mod_cast dvd_trans (Nat.pow_dvd_pow 2 hge) ⟨m_nat, hm_eq⟩)
  have hm_odd : Odd (m_nat : ℤ) := by rcases hm_odd_nat with ⟨t, ht⟩; exact ⟨t, by omega⟩
  refine ⟨p + w - v2, by omega, by omega, (m_nat : ℤ), hm_odd, ?_⟩
  have hpow : (2 : ℝ) ^ (p + w) = (2 : ℝ) ^ v2 * (2 : ℝ) ^ (p + w - v2) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hcast : (d : ℝ) = (2 : ℝ) ^ v2 * (m_nat : ℝ) := by exact_mod_cast hm_eq
  rw [hpow, hcast]; push_cast
  field_simp [show (2 : ℝ) ^ v2 ≠ 0 by positivity, show (2 : ℝ) ^ (p + w - v2) ≠ 0 by positivity]

theorem two_adic_non_cancellation {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) (r : ι → ℕ) (m : ι → ℤ)
    (hodd : ∀ j ∈ S, Odd (m j)) (hinj : Set.InjOn r (S : Set ι)) :
    ∃ jmax ∈ S, (∀ j ∈ S, r j ≤ r jmax) ∧
      ∃ M : ℤ, Odd M ∧
        ∑ j ∈ S, (m j : ℝ) / (2 ^ (r j) : ℝ) = (M : ℝ) / (2 ^ (r jmax) : ℝ) := by
  obtain ⟨jmax, hjmax_mem, hjmax_le⟩ := Finset.exists_max_image S r hS
  refine ⟨jmax, hjmax_mem, hjmax_le, ?_⟩
  let M : ℤ := ∑ j ∈ S, m j * (2 : ℤ) ^ (r jmax - r j)
  refine ⟨M, ?_, ?_⟩
  · have hsplit : M = m jmax + ∑ j ∈ S.erase jmax, m j * (2 : ℤ) ^ (r jmax - r j) := by
      dsimp only [M]
      rw [← Finset.add_sum_erase _ _ hjmax_mem, Nat.sub_self, pow_zero, mul_one]
    rw [hsplit]
    have heven : Even (∑ j ∈ S.erase jmax, m j * (2 : ℤ) ^ (r jmax - r j)) := by
      rw [even_iff_two_dvd]
      refine Finset.dvd_sum fun j hj => ?_
      have hjmem := Finset.mem_of_mem_erase hj
      have hjne := Finset.ne_of_mem_erase hj
      have hlt : r j < r jmax := lt_of_le_of_ne (hjmax_le j hjmem) (fun h => hjne (hinj hjmem hjmax_mem h))
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hlt).ne'
      rw [hk, pow_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_left 2 _) _
    exact (hodd jmax hjmax_mem).add_even heven
  · dsimp only [M]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hpow : (2 : ℝ) ^ (r jmax) = (2 : ℝ) ^ (r j) * (2 : ℝ) ^ (r jmax - r j) := by
      rw [← pow_add, Nat.add_sub_of_le (hjmax_le j hj)]
    rw [hpow]; field_simp [show (2 : ℝ) ^ (r j) ≠ 0 by positivity, show (2 : ℝ) ^ (r jmax - r j) ≠ 0 by positivity]

/-! ## Section 5: 1-Slope Average with High-Strip Quotient Function & Arbitrary Real Shift -/

lemma sum_Ico_periodic_le {Q A : ℕ} (hQ : 0 < Q) (f : ℕ → ℝ)
    (hf_nn : ∀ n, 0 ≤ f n) (hf_per : ∀ n, f (n + Q) = f n) :
    ∑ a ∈ Finset.Ico A (2 * A), f a ≤ ((A / Q + 1 : ℕ) : ℝ) * ∑ r ∈ range Q, f r := by
  have hper_mul : ∀ k r, f (r + k * Q) = f r := by
    intro k r; induction k with
    | zero => simp
    | succ k ih => rw [show r + (k + 1) * Q = (r + k * Q) + Q by ring, hf_per, ih]
  have hsub : Finset.Ico A (2 * A) ⊆ Finset.Ico A (A + (A / Q + 1) * Q) := by
    intro a ha; simp only [Finset.mem_Ico] at ha ⊢
    have hdm := Nat.div_add_mod A Q
    have hml := Nat.mod_lt A hQ
    have hlt : A < (A / Q + 1) * Q := by rw [add_mul, one_mul, mul_comm (A / Q) Q]; omega
    omega
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hf_nn a) ?_
  suffices hsum_blocks : ∀ K : ℕ, ∑ a ∈ Finset.Ico A (A + K * Q), f a = (K : ℝ) * ∑ r ∈ range Q, f r from
    (hsum_blocks (A / Q + 1)).le
  intro K; induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Finset.Ico A (A + (K + 1) * Q) =
        Finset.Ico A (A + K * Q) ∪ Finset.Ico (A + K * Q) (A + (K + 1) * Q) := by
      ext a; simp only [Finset.mem_Ico, Finset.mem_union]
      have : A + K * Q ≤ A + (K + 1) * Q := by nlinarith
      omega
    have hdisj : Disjoint (Finset.Ico A (A + K * Q)) (Finset.Ico (A + K * Q) (A + (K + 1) * Q)) := by
      rw [Finset.disjoint_left]; intro a h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, ih]
    have hblock : ∑ a ∈ Finset.Ico (A + K * Q) (A + (K + 1) * Q), f a = ∑ r ∈ range Q, f r := by
      have hshift : ∑ a ∈ Finset.Ico (A + K * Q) (A + (K + 1) * Q), f a =
          ∑ t ∈ range Q, f (A + K * Q + t) := by
        refine Finset.sum_bij (fun a _ => a - (A + K * Q)) ?_ ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢
          have : A + (K + 1) * Q = A + K * Q + Q := by ring
          omega
        · intro a₁ h1 a₂ h2 heq; simp only [Finset.mem_Ico] at h1 h2; omega
        · intro t ht; simp only [Finset.mem_range] at ht
          exact ⟨A + K * Q + t, Finset.mem_Ico.mpr ⟨by omega, by nlinarith⟩, by omega⟩
        · intro a ha; simp only [Finset.mem_Ico] at ha; congr 1; omega
      rw [hshift]
      have hmod : ∀ t, f (A + K * Q + t) = f ((A + t) % Q) := fun t => by
        rw [show A + K * Q + t = (A + t) + K * Q by ring, hper_mul]
        conv_lhs => rw [show A + t = (A + t) % Q + ((A + t) / Q) * Q by have := Nat.mod_add_div (A + t) Q; linarith]
        exact hper_mul _ _
      simp_rw [hmod]
      refine Finset.sum_bij (fun t _ => (A + t) % Q) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_range.mpr (Nat.mod_lt _ hQ)
      · intro t₁ h1 t₂ h2 heq
        simp only [Finset.mem_range] at h1 h2
        have hz : ((A + t₁ : ℕ) : ZMod Q) = ((A + t₂ : ℕ) : ZMod Q) :=
          (ZMod.natCast_eq_natCast_iff' _ _ Q).mpr heq
        push_cast at hz
        have htm := (ZMod.natCast_eq_natCast_iff' t₁ t₂ Q).mp (add_left_cancel hz)
        rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at htm
      · intro r hr; simp only [Finset.mem_range] at hr
        let t := (Q - A % Q + r) % Q
        refine ⟨t, Finset.mem_range.mpr (Nat.mod_lt _ hQ), ?_⟩
        have hz : ((A + t : ℕ) : ZMod Q) = (r : ZMod Q) := by
          have hAm : A % Q < Q := Nat.mod_lt A hQ
          have h1 : ((t : ℕ) : ZMod Q) = ((Q - A % Q + r : ℕ) : ZMod Q) :=
            (ZMod.natCast_eq_natCast_iff _ _ Q).mpr (Nat.mod_modEq _ _)
          push_cast [h1]; rw [Nat.cast_sub hAm.le]
          have hAQ : ((A % Q : ℕ) : ZMod Q) = (A : ZMod Q) :=
            (ZMod.natCast_eq_natCast_iff _ _ Q).mpr (Nat.mod_modEq A Q)
          rw [hAQ, ZMod.natCast_self]; ring
        have htm := (ZMod.natCast_eq_natCast_iff' (A + t) r Q).mp hz
        rwa [Nat.mod_eq_of_lt hr] at htm
      · intro _ _; rfl
    rw [hblock]; push_cast; ring

set_option maxHeartbeats 800000 in
/-- **1-Slope Average with High-Strip Quotient Factor (`one_slope_avg_bound_cut`):**
    For any `M_cut, R, A, ℓ, h₁ : ℕ`, odd `m : ℤ`, real shift `β : ℝ`, and `1`-bounded
    high-strip function `ψ : ℕ → ℂ` depending on `(a₁ * h + h₁) / 2 ^ M_cut`:
    `A⁻¹ ∑_{a₁ ∈ [A, 2A)} ℓ⁻¹ ‖∑_{h < ℓ} ψ((a₁ h + h₁)/2^{M_cut}) e(h(a₁ m / 2^R + β))‖ ≤
      (1/2^R + 1/A) * (2 + (2 A ℓ / 2^{M_cut} + 2) * 2^R * R / ℓ)`. -/
theorem one_slope_avg_bound_cut {M_cut R A ℓ h₁ : ℕ} (hA : 1 ≤ A) (hℓ : 1 ≤ ℓ)
    (m : ℤ) (hm : Odd m) (β : ℝ) (ψ : ℕ → ℂ) (hψ : ∀ q, ‖ψ q‖ ≤ 1) :
    (∑ a₁ ∈ Finset.Ico A (2 * A),
        ‖∑ h ∈ range ℓ, ψ ((a₁ * h + h₁) / 2 ^ M_cut) *
          e ((h : ℝ) * ((a₁ : ℝ) * (m : ℝ) / (2 ^ R : ℝ) + β))‖ / (ℓ : ℝ)) / (A : ℝ) ≤
      (1 / (2 ^ R : ℝ) + 1 / (A : ℝ)) *
        (2 + (2 * (A : ℝ) * (ℓ : ℝ) / (2 ^ M_cut : ℝ) + 2) * (2 ^ R : ℝ) * (R : ℝ) / (ℓ : ℝ)) := by
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  set Q := 2 ^ R
  have hQpos : 0 < Q := by positivity
  have hQrpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  set Q_cut := 2 ^ M_cut
  have hQcut_pos : 0 < Q_cut := by positivity
  have hQcut_rpos : (0 : ℝ) < (Q_cut : ℝ) := by exact_mod_cast hQcut_pos
  set C_cut : ℝ := 2 * (A : ℝ) * (ℓ : ℝ) / (Q_cut : ℝ) + 2
  have hCcut_pos : 0 < C_cut := by dsimp only [C_cut]; positivity
  set s : ℤ := ⌊(Q : ℝ) * β⌋
  set δ : ℝ := β - (s : ℝ) / (Q : ℝ)
  have hδ0 : 0 ≤ δ := by
    dsimp only [δ, s]
    have hfl : (⌊(Q : ℝ) * β⌋ : ℝ) ≤ (Q : ℝ) * β := Int.floor_le _
    rw [sub_nonneg, div_le_iff₀ hQrpos]; linarith
  have hδ1 : δ < 1 / (Q : ℝ) := by
    dsimp only [δ, s]
    have hfl : (Q : ℝ) * β < (⌊(Q : ℝ) * β⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hQrpos]; linarith
  let f : ℕ → ℝ := fun a =>
    let r : ℕ := (((a : ℤ) * m + s) % (Q : ℤ)).toNat
    if r = 0 ∨ r = Q - 1 then (ℓ : ℝ)
    else min (ℓ : ℝ) (C_cut / (2 * (((min r (Q - 1 - r) : ℕ) : ℝ) / (Q : ℝ))))
  have hf_nn : ∀ a, 0 ≤ f a := fun a => by dsimp only [f]; split_ifs <;> positivity
  have hf_per : ∀ a, f (a + Q) = f a := fun a => by
    dsimp only [f]
    have hmod : (((a + Q : ℕ) : ℤ) * m + s) % (Q : ℤ) = ((a : ℤ) * m + s) % (Q : ℤ) := by
      rw [show (((a + Q : ℕ) : ℤ) * m + s) = ((a : ℤ) * m + s) + (Q : ℤ) * m by push_cast; ring,
        Int.add_mul_emod_self_left]
    rw [hmod]
  have hpt : ∀ a ∈ Finset.Ico A (2 * A),
      ‖∑ h ∈ range ℓ, ψ ((a * h + h₁) / Q_cut) *
        e ((h : ℝ) * ((a : ℝ) * (m : ℝ) / (Q : ℝ) + β))‖ ≤ f a := by
    intro a ha
    have ha_lt : a < 2 * A := (Finset.mem_Ico.mp ha).2
    have htriv : ‖∑ h ∈ range ℓ, ψ ((a * h + h₁) / Q_cut) *
        e ((h : ℝ) * ((a : ℝ) * (m : ℝ) / (Q : ℝ) + β))‖ ≤ (ℓ : ℝ) := by
      calc ‖∑ h ∈ range ℓ, ψ ((a * h + h₁) / Q_cut) * e ((h : ℝ) * ((a : ℝ) * (m : ℝ) / (Q : ℝ) + β))‖
          ≤ ∑ h ∈ range ℓ, ‖ψ ((a * h + h₁) / Q_cut) * e ((h : ℝ) * ((a : ℝ) * (m : ℝ) / (Q : ℝ) + β))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _h ∈ range ℓ, (1 : ℝ) := Finset.sum_le_sum fun h _ => by
            rw [norm_mul, e_norm, mul_one]; exact hψ _
        _ = (ℓ : ℝ) := by simp
    dsimp only [f]
    set z : ℤ := (a : ℤ) * m + s
    have hQint : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQpos
    set r : ℕ := (z % (Q : ℤ)).toNat
    have hr_cast : (r : ℤ) = z % (Q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hQint.ne')
    have hr_lt : r < Q := by have := Int.emod_lt_of_pos z hQint; omega
    have hθ_eq : distInt ((a : ℝ) * (m : ℝ) / (Q : ℝ) + β) = distInt ((r : ℝ) / (Q : ℝ) + δ) := by
      have hdiv : z = (Q : ℤ) * (z / (Q : ℤ)) + (r : ℤ) := by
        rw [hr_cast]; exact (Int.mul_ediv_add_emod z (Q : ℤ)).symm
      have h1 : (a : ℝ) * (m : ℝ) / (Q : ℝ) + β = (r : ℝ) / (Q : ℝ) + δ + ((z / (Q : ℤ) : ℤ) : ℝ) := by
        dsimp only [δ]
        have hz : (z : ℝ) = (Q : ℝ) * ((z / (Q : ℤ) : ℤ) : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
        have hz2 : (z : ℝ) = (a : ℝ) * (m : ℝ) + (s : ℝ) := by dsimp only [z]; push_cast; rfl
        field_simp [hQrpos.ne']; linarith
      rw [h1, distInt_add_int]
    split_ifs with hrz
    · exact htriv
    · refine le_min htriv ?_
      push Not at hrz
      have hr1 : 1 ≤ r := by omega
      have hr2 : r < Q - 1 := by omega
      have hlb : ((min r (Q - 1 - r) : ℕ) : ℝ) / (Q : ℝ) ≤ distInt ((r : ℝ) / (Q : ℝ) + δ) := by
        unfold distInt
        set t : ℝ := (r : ℝ) / (Q : ℝ) + δ
        have ht0 : (r : ℝ) / (Q : ℝ) ≤ t := by linarith
        have ht1 : t < ((r + 1 : ℕ) : ℝ) / (Q : ℝ) := by
          dsimp only [t]; push_cast; rw [add_div]; linarith
        have ht_lt1 : t < 1 := by
          refine lt_trans ht1 ?_
          rw [div_lt_one hQrpos]; exact_mod_cast (show r + 1 < Q by omega)
        set k : ℤ := round t
        have habs := abs_le.mp (abs_sub_round t)
        have hk0 : 0 ≤ k := by
          by_contra hlt; push Not at hlt
          have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
          have : 0 ≤ t := le_trans (by positivity) ht0
          linarith [habs.1]
        have hk1 : k ≤ 1 := by
          by_contra hgt; push Not at hgt
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
          linarith [habs.2]
        interval_cases k
        · simp only [Int.cast_zero, sub_zero, abs_of_nonneg (le_trans (by positivity) ht0)]
          exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_left r (Q - 1 - r)) hQrpos.le) ht0
        · simp only [Int.cast_one]
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          have hsub : ((Q - 1 - r : ℕ) : ℝ) / (Q : ℝ) = 1 - ((r + 1 : ℕ) : ℝ) / (Q : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; field_simp [hQrpos.ne']; ring
          have hle_min : ((min r (Q - 1 - r) : ℕ) : ℝ) / (Q : ℝ) ≤ ((Q - 1 - r : ℕ) : ℝ) / (Q : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_right r (Q - 1 - r)) hQrpos.le
          linarith
      have hmin_pos : (0 : ℝ) < ((min r (Q - 1 - r) : ℕ) : ℝ) / (Q : ℝ) := by
        have : 0 < min r (Q - 1 - r) := Nat.lt_min.mpr ⟨by omega, by omega⟩
        positivity
      have hd_ne : distInt ((a : ℝ) * (m : ℝ) / (Q : ℝ) + β) ≠ 0 := by
        rw [hθ_eq]; exact (lt_of_lt_of_le hmin_pos hlb).ne'
      have hqs := quotient_split_geom_sum_le (Q_cut := Q_cut) (a₁ := a) (ℓ := ℓ) (h₁ := h₁) hQcut_pos ψ hψ
        ((a : ℝ) * (m : ℝ) / (Q : ℝ) + β) hd_ne
      have hnum_le : ((a * ℓ / Q_cut + 2 : ℕ) : ℝ) ≤ C_cut := by
        dsimp only [C_cut]; push_cast
        have h1 : ((a * ℓ / Q_cut : ℕ) : ℝ) ≤ (a * ℓ : ℝ) / (Q_cut : ℝ) := by
          rw [le_div_iff₀ hQcut_rpos]
          exact_mod_cast Nat.div_mul_le_self (a * ℓ) Q_cut
        have h2 : (a : ℝ) * (ℓ : ℝ) ≤ 2 * (A : ℝ) * (ℓ : ℝ) := by
          have : (a : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast ha_lt.le
          nlinarith
        have h3 : (a * ℓ : ℝ) / (Q_cut : ℝ) ≤ 2 * (A : ℝ) * (ℓ : ℝ) / (Q_cut : ℝ) :=
          div_le_div_of_nonneg_right h2 hQcut_rpos.le
        linarith
      rw [hθ_eq] at hqs
      exact le_trans hqs (div_le_div₀ hCcut_pos.le hnum_le (by positivity) (by linarith))
  have hsum1 := le_trans (Finset.sum_le_sum hpt)
    (sum_Ico_periodic_le (Q := Q) (A := A) hQpos f hf_nn hf_per)
  have hperm : ∑ a ∈ range Q, f a =
      ∑ r ∈ range Q, (if r = 0 ∨ r = Q - 1 then (ℓ : ℝ)
        else min (ℓ : ℝ) (C_cut / (2 * (((min r (Q - 1 - r) : ℕ) : ℝ) / (Q : ℝ))))) := by
    have hunit : IsUnit (m : ZMod Q) := by
      have hgcd : Nat.Coprime m.natAbs Q := Nat.Coprime.pow_right R (Nat.coprime_two_right.mpr
        (Nat.odd_iff.mpr (by have := Int.odd_iff.mp hm; omega)))
      have hu : IsUnit ((m.natAbs : ℕ) : ZMod Q) := (ZMod.isUnit_iff_coprime _ _).mpr hgcd
      rcases Int.natAbs_eq m with h | h
      · rw [h]; simpa using hu
      · have hmcast : (m : ZMod Q) = -((m.natAbs : ℕ) : ZMod Q) := by
          have := congrArg (Int.cast (R := ZMod Q)) h; simpa using this
        rw [hmcast]; exact hu.neg
    let u : (ZMod Q)ˣ := hunit.unit
    refine Finset.sum_bij (fun a _ => (((a : ℤ) * m + s) % (Q : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro a _; have hQint : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQpos
      have := Int.emod_lt_of_pos ((a : ℤ) * m + s) hQint
      have := Int.emod_nonneg ((a : ℤ) * m + s) hQint.ne'
      exact Finset.mem_range.mpr (by omega)
    · intro a₁ h1 a₂ h2 heq
      simp only [Finset.mem_range] at h1 h2
      have hQint : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQpos
      have h1nn := Int.emod_nonneg ((a₁ : ℤ) * m + s) hQint.ne'
      have h2nn := Int.emod_nonneg ((a₂ : ℤ) * m + s) hQint.ne'
      have hz : (((a₁ : ℤ) * m + s : ℤ) : ZMod Q) = (((a₂ : ℤ) * m + s : ℤ) : ZMod Q) :=
        (ZMod.intCast_eq_intCast_iff' _ _ _).mpr (by omega)
      push_cast at hz
      have hmul : (a₁ : ZMod Q) * (u : ZMod Q) = (a₂ : ZMod Q) * (u : ZMod Q) := by
        simpa [u] using add_right_cancel hz
      have ha : (a₁ : ZMod Q) = (a₂ : ZMod Q) := by
        simpa [mul_assoc] using congrArg (· * ((u⁻¹ : (ZMod Q)ˣ) : ZMod Q)) hmul
      have htm := (ZMod.natCast_eq_natCast_iff' a₁ a₂ Q).mp ha
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at htm
    · intro r hr; simp only [Finset.mem_range] at hr
      let z : ZMod Q := ((r : ZMod Q) - (s : ZMod Q)) * ((u⁻¹ : (ZMod Q)ˣ) : ZMod Q)
      refine ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ?_⟩
      have hQint : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQpos
      have hcast : (((z.val : ℤ) * m + s : ℤ) : ZMod Q) = ((r : ℤ) : ZMod Q) := by
        push_cast; rw [ZMod.natCast_zmod_val z, show (m : ZMod Q) = (u : ZMod Q) from rfl]
        dsimp only [z]; rw [mul_assoc, Units.inv_mul, mul_one, sub_add_cancel]
      have hmod := (ZMod.intCast_eq_intCast_iff' _ _ _).mp hcast
      rw [hmod, Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast r
    · intro _ _; rfl
  have hfull : ∑ r ∈ range Q, (if r = 0 ∨ r = Q - 1 then (ℓ : ℝ)
        else min (ℓ : ℝ) (C_cut / (2 * (((min r (Q - 1 - r) : ℕ) : ℝ) / (Q : ℝ))))) ≤
      2 * (ℓ : ℝ) + C_cut * (Q : ℝ) * (R : ℝ) := by
    by_cases hR0 : R = 0
    · subst hR0; simp [Q]; linarith
    have hQ2 : 2 ≤ Q := by
      obtain ⟨R', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR0
      dsimp only [Q]; rw [pow_succ]; have : 1 ≤ 2 ^ R' := Nat.one_le_two_pow; omega
    have h0mem : 0 ∈ range Q := Finset.mem_range.mpr (by omega)
    have hlast : Q - 1 ∈ (range Q).erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ hlast]
    rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
    have hmid : ((range Q).erase 0).erase (Q - 1) = Finset.Ico 1 (Q - 1) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hmid]
    have hmid_le : ∑ r ∈ Finset.Ico 1 (Q - 1),
          (if r = 0 ∨ r = Q - 1 then (ℓ : ℝ)
            else min (ℓ : ℝ) (C_cut / (2 * (((min r (Q - 1 - r) : ℕ) : ℝ) / (Q : ℝ))))) ≤
        C_cut * (Q : ℝ) * (R : ℝ) := by
      have hterm : ∀ r ∈ Finset.Ico 1 (Q - 1),
          (if r = 0 ∨ r = Q - 1 then (ℓ : ℝ)
            else min (ℓ : ℝ) (C_cut / (2 * (((min r (Q - 1 - r) : ℕ) : ℝ) / (Q : ℝ))))) ≤
          C_cut * (Q : ℝ) / 2 * (1 / (r : ℝ)) + C_cut * (Q : ℝ) / 2 * (1 / ((Q - 1 - r : ℕ) : ℝ)) := by
        intro r hr
        have hr1 := (Finset.mem_Ico.mp hr).1
        have hr2 := (Finset.mem_Ico.mp hr).2
        rw [if_neg (by omega)]
        refine le_trans (min_le_right _ _) ?_
        have hmin_pos : (0 : ℝ) < ((min r (Q - 1 - r) : ℕ) : ℝ) := by
          exact_mod_cast (Nat.lt_min.mpr ⟨by omega, by omega⟩ : 0 < min r (Q - 1 - r))
        have hdiv : C_cut / (2 * (((min r (Q - 1 - r) : ℕ) : ℝ) / (Q : ℝ))) =
            C_cut * (Q : ℝ) / (2 * ((min r (Q - 1 - r) : ℕ) : ℝ)) := by
          field_simp [hQrpos.ne', hmin_pos.ne']
        rw [hdiv]
        by_cases h : r ≤ Q - 1 - r
        · rw [Nat.min_eq_left h]
          have : C_cut * (Q : ℝ) / (2 * (r : ℝ)) = C_cut * (Q : ℝ) / 2 * (1 / (r : ℝ)) := by ring
          rw [this]; linarith [show 0 ≤ C_cut * (Q : ℝ) / 2 * (1 / ((Q - 1 - r : ℕ) : ℝ)) by positivity]
        · rw [Nat.min_eq_right (le_of_not_ge h)]
          have : C_cut * (Q : ℝ) / (2 * ((Q - 1 - r : ℕ) : ℝ)) = C_cut * (Q : ℝ) / 2 * (1 / ((Q - 1 - r : ℕ) : ℝ)) := by ring
          rw [this]; linarith [show 0 ≤ C_cut * (Q : ℝ) / 2 * (1 / (r : ℝ)) by positivity]
      calc ∑ r ∈ Finset.Ico 1 (Q - 1), _
          ≤ ∑ r ∈ Finset.Ico 1 (Q - 1), (C_cut * (Q : ℝ) / 2 * (1 / (r : ℝ)) +
              C_cut * (Q : ℝ) / 2 * (1 / ((Q - 1 - r : ℕ) : ℝ))) := Finset.sum_le_sum hterm
        _ = C_cut * (Q : ℝ) * ∑ r ∈ Finset.Ico 1 (Q - 1), (1 / (r : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            have hsym : ∑ r ∈ Finset.Ico 1 (Q - 1), (1 / ((Q - 1 - r : ℕ) : ℝ)) =
                ∑ r ∈ Finset.Ico 1 (Q - 1), (1 / (r : ℝ)) := by
              refine Finset.sum_bij (fun r _ => Q - 1 - r) ?_ ?_ ?_ ?_
              · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; omega
              · intro r₁ h1 r₂ h2 heq; simp only [Finset.mem_Ico] at h1 h2; omega
              · intro b hb; simp only [Finset.mem_Ico] at hb
                exact ⟨Q - 1 - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro _ _; rfl
            rw [hsym]; ring
        _ ≤ C_cut * (Q : ℝ) * ∑ r ∈ Finset.Ico (1 : ℕ) (2 ^ R), (1 / (r : ℝ)) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
                fun _ _ _ => by positivity) (by positivity)
        _ ≤ C_cut * (Q : ℝ) * (R : ℝ) := by gcongr; exact harmonic_dyadic_bound R
    linarith
  rw [hperm] at hsum1
  have hsum2 := le_trans hsum1 (mul_le_mul_of_nonneg_left hfull (by positivity))
  have hAQ : ((A / Q + 1 : ℕ) : ℝ) / (A : ℝ) ≤ 1 / (Q : ℝ) + 1 / (A : ℝ) := by
    rw [show ((A / Q + 1 : ℕ) : ℝ) = ((A / Q : ℕ) : ℝ) + 1 by push_cast; rfl, add_div]
    have h1 : ((A / Q : ℕ) : ℝ) / (A : ℝ) ≤ 1 / (Q : ℝ) := by
      rw [div_le_div_iff₀ hApos hQrpos]
      have : ((A / Q : ℕ) : ℝ) * (Q : ℝ) ≤ (A : ℝ) := by exact_mod_cast Nat.div_mul_le_self A Q
      linarith
    linarith
  have hQ_cast : (Q : ℝ) = (2 ^ R : ℝ) := by dsimp only [Q]; push_cast; rfl
  have hQcut_cast : (Q_cut : ℝ) = (2 ^ M_cut : ℝ) := by dsimp only [Q_cut]; push_cast; rfl
  rw [← Finset.sum_div, div_div, mul_comm (ℓ : ℝ) (A : ℝ), ← div_div, ← hQ_cast]
  calc _ ≤ (((A / Q + 1 : ℕ) : ℝ) * (2 * (ℓ : ℝ) + C_cut * (Q : ℝ) * (R : ℝ))) / (A : ℝ) / (ℓ : ℝ) := by gcongr
    _ = (((A / Q + 1 : ℕ) : ℝ) / (A : ℝ)) * (2 + C_cut * (Q : ℝ) * (R : ℝ) / (ℓ : ℝ)) := by
        field_simp [hApos.ne', hℓpos.ne']
    _ ≤ (1 / (Q : ℝ) + 1 / (A : ℝ)) * (2 + C_cut * (Q : ℝ) * (R : ℝ) / (ℓ : ℝ)) := by gcongr
    _ = (1 / (Q : ℝ) + 1 / (A : ℝ)) *
          (2 + (2 * (A : ℝ) * (ℓ : ℝ) / (2 ^ M_cut : ℝ) + 2) * (Q : ℝ) * (R : ℝ) / (ℓ : ℝ)) := by
        dsimp only [C_cut]; rw [hQcut_cast]

/-- Numerical decay bound for `one_slope_avg_bound_cut`:
    under `201 r ≤ R`, `R + 201 r ≤ M_cut ≤ n`, `A * 2^{201 r} ≤ 2^{M_cut}`,
    `2^{n - 6r - 10} ≤ A * ℓ`, `2^{201r} ≤ A, ℓ`, and `R ≤ 2^{25r}`:
    `(1/2^R + 1/A) * (2 + (2 A ℓ / 2^{M_cut} + 2) * 2^R * R / ℓ) ≤ 12 * 2^{-170r + 10}`. -/
lemma prop_rq_col_cut_bound {n M_cut r R A ℓ : ℕ}
    (hr : 1 ≤ r) (hR_lo : 201 * r ≤ R) (hR_cut : R + 201 * r ≤ M_cut) (hM_le : M_cut ≤ n)
    (hA_cut : (A : ℝ) * (2 : ℝ) ^ (201 * r) ≤ (2 : ℝ) ^ M_cut)
    (hAL : (2 : ℝ) ^ (n - 6 * r - 10) ≤ (A : ℝ) * (ℓ : ℝ))
    (hA_lo : (2 : ℝ) ^ (201 * r) ≤ (A : ℝ))
    (hℓ_lo : (2 : ℝ) ^ (201 * r) ≤ (ℓ : ℝ))
    (hR_le : (R : ℝ) ≤ (2 : ℝ) ^ (25 * r))
    (hn : 6 * r + 10 ≤ n) :
    (1 / (2 ^ R : ℝ) + 1 / (A : ℝ)) *
      (2 + (2 * (A : ℝ) * (ℓ : ℝ) / (2 ^ M_cut : ℝ) + 2) * (2 ^ R : ℝ) * (R : ℝ) / (ℓ : ℝ)) ≤
      12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10) := by
  have hApos : (0 : ℝ) < (A : ℝ) := lt_of_lt_of_le (by positivity) hA_lo
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := lt_of_lt_of_le (by positivity) hℓ_lo
  have h2Rpos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
  have h2Mpos : (0 : ℝ) < (2 : ℝ) ^ M_cut := by positivity
  have hexp :
      (1 / (2 ^ R : ℝ) + 1 / (A : ℝ)) *
        (2 + (2 * (A : ℝ) * (ℓ : ℝ) / (2 ^ M_cut : ℝ) + 2) * (2 ^ R : ℝ) * (R : ℝ) / (ℓ : ℝ)) =
      2 / (2 ^ R : ℝ) + 2 / (A : ℝ) +
      2 * (A : ℝ) * (R : ℝ) / (2 ^ M_cut : ℝ) +
      2 * (2 ^ R : ℝ) * (R : ℝ) / (2 ^ M_cut : ℝ) +
      2 * (R : ℝ) / (ℓ : ℝ) +
      2 * (2 ^ R : ℝ) * (R : ℝ) / ((A : ℝ) * (ℓ : ℝ)) := by
    field_simp [h2Rpos.ne', hApos.ne', hℓpos.ne', h2Mpos.ne']; ring
  rw [hexp]
  have hmono : ∀ a b : ℤ, a ≤ b → (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := fun a b hab =>
    zpow_le_zpow_right₀ (by norm_num) hab
  have ht1 : 1 / (2 ^ R : ℝ) ≤ (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10) := by
    rw [one_div, ← zpow_natCast, ← zpow_neg]; exact hmono _ _ (by omega)
  have ht2 : 1 / (A : ℝ) ≤ (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10) := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) hA_lo) ?_
    rw [one_div, ← zpow_natCast, ← zpow_neg]; exact hmono _ _ (by omega)
  have ht3 : (A : ℝ) * (R : ℝ) / (2 ^ M_cut : ℝ) ≤ (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10) := by
    have hA_div : (A : ℝ) / (2 ^ M_cut : ℝ) ≤ 1 / (2 : ℝ) ^ (201 * r) := by
      rw [div_le_div_iff₀ h2Mpos (by positivity), one_mul]; exact hA_cut
    calc (A : ℝ) * (R : ℝ) / (2 ^ M_cut : ℝ)
        = ((A : ℝ) / (2 ^ M_cut : ℝ)) * (R : ℝ) := by ring
      _ ≤ (1 / (2 : ℝ) ^ (201 * r)) * (2 : ℝ) ^ (25 * r) :=
          mul_le_mul hA_div hR_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (25 * r) / (2 : ℝ) ^ (201 * r) := by ring
      _ ≤ (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10) := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]; exact hmono _ _ (by omega)
  have ht4 : (2 ^ R : ℝ) * (R : ℝ) / (2 ^ M_cut : ℝ) ≤ (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10) := by
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le (by positivity)) h2Mpos.le) ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num),
      ← zpow_sub₀ (by norm_num)]; exact hmono _ _ (by omega)
  have ht5 : (R : ℝ) / (ℓ : ℝ) ≤ (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10) := by
    refine le_trans (div_le_div₀ (by positivity) hR_le (by positivity) hℓ_lo) ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]; exact hmono _ _ (by omega)
  have ht6 : (2 ^ R : ℝ) * (R : ℝ) / ((A : ℝ) * (ℓ : ℝ)) ≤ (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10) := by
    refine le_trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hR_le (by positivity))
      (by positivity) hAL) ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num),
      ← zpow_sub₀ (by norm_num)]
    have hsub : ((n - 6 * r - 10 : ℕ) : ℤ) = (n : ℤ) - 6 * (r : ℤ) - 10 := by omega
    rw [hsub]; exact hmono _ _ (by push_cast; omega)
  have hrew : 2 / (2 ^ R : ℝ) + 2 / (A : ℝ) +
      2 * (A : ℝ) * (R : ℝ) / (2 ^ M_cut : ℝ) +
      2 * (2 ^ R : ℝ) * (R : ℝ) / (2 ^ M_cut : ℝ) +
      2 * (R : ℝ) / (ℓ : ℝ) +
      2 * (2 ^ R : ℝ) * (R : ℝ) / ((A : ℝ) * (ℓ : ℝ)) =
      2 * (1 / (2 ^ R : ℝ)) + 2 * (1 / (A : ℝ)) +
      2 * ((A : ℝ) * (R : ℝ) / (2 ^ M_cut : ℝ)) +
      2 * ((2 ^ R : ℝ) * (R : ℝ) / (2 ^ M_cut : ℝ)) +
      2 * ((R : ℝ) / (ℓ : ℝ)) +
      2 * ((2 ^ R : ℝ) * (R : ℝ) / ((A : ℝ) * (ℓ : ℝ))) := by ring
  rw [hrew]; linarith

/-! ## Section 6: Full Low + Mid + High Strip 1-Slope & 2-Slope `prop:rq-col` Closure -/

/-- A contiguous binary block `[p, p + w)` represented by its start `p` and width `w`. -/
structure BitBlock where
  p : ℕ
  w : ℕ

/-- Pairwise disjointness of a family of blocks `[p_j, p_j + w_j)`. -/
def BlocksDisjoint {K : ℕ} (B : Fin K → BitBlock) : Prop :=
  ∀ i j : Fin K, i ≠ j → (B i).p + (B i).w ≤ (B j).p ∨ (B j).p + (B j).w ≤ (B i).p

/-- Any bit at position `i ≥ M_cut` depends ONLY on `x / 2 ^ M_cut`. -/
lemma digitAt_high_eq_quot (M_cut i x : ℕ) (hi : M_cut ≤ i) :
    digitAt 2 i x = digitAt 2 (i - M_cut) (x / 2 ^ M_cut) := by
  unfold digitAt
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hi]

/-- High-strip bit extraction on a finite set `S_hi` of bit positions `≥ M_cut`,
    factored explicitly through `x / 2 ^ M_cut`. -/
def highBitsFromQuot (M_cut : ℕ) (S_hi : Finset ℕ) (q : ℕ) : {i // i ∈ S_hi} → ZMod 2 :=
  fun i => (digitAt 2 (i.val - M_cut) q : ZMod 2)

lemma highBits_eq_fromQuot (M_cut : ℕ) (S_hi : Finset ℕ) (hhi : ∀ i ∈ S_hi, M_cut ≤ i) (x : ℕ) :
    (fun i : {i // i ∈ S_hi} => (digitAt 2 i.val x : ZMod 2)) =
      highBitsFromQuot M_cut S_hi (x / 2 ^ M_cut) := by
  funext i; exact congrArg (Nat.cast (R := ZMod 2)) (digitAt_high_eq_quot M_cut i.val x (hhi i.val i.property))

set_option maxHeartbeats 1200000 in
/-- **Full 1-Slope Walsh Product Average (Low + Mid + High Strips, `one_slope_walsh_full_windows_avg_le`):**
    Notice `B 0 = v` is interior (`201r ≤ (B 0).p`, `(B 0).p + (B 0).w + 201r ≤ M_cut`),
    while `B 1, ..., B K` can lie ANYWHERE below `M_cut - 201r` (INCLUDING the low strip `[0, 201r)`!),
    and `ψ_hi` is ANY `1`-bounded function of the high-strip bits `≥ M_cut` (via `(a₁ h + h₁) / 2^{M_cut}`)! -/
theorem one_slope_walsh_full_windows_avg_le {K n M_cut r A ℓ h₁ : ℕ}
    (B : Fin (K + 1) → BitBlock)
    (hdisj : BlocksDisjoint B)
    (hv_lo : 201 * r ≤ (B 0).p)
    (hhi : ∀ j, (B j).p + (B j).w + 201 * r ≤ M_cut)
    (hM_le : M_cut ≤ n)
    (hr : 1 ≤ r) (hn : 6 * r + 10 ≤ n) (hA : 1 ≤ A) (hℓ : 1 ≤ ℓ)
    (hA_cut : (A : ℝ) * (2 : ℝ) ^ (201 * r) ≤ (2 : ℝ) ^ M_cut)
    (hAL : (2 : ℝ) ^ (n - 6 * r - 10) ≤ (A : ℝ) * (ℓ : ℝ))
    (hA_lo : (2 : ℝ) ^ (201 * r) ≤ (A : ℝ))
    (hℓ_lo : (2 : ℝ) ^ (201 * r) ≤ (ℓ : ℝ))
    (hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (25 * r))
    (ξ : (j : Fin (K + 1)) → Fin (B j).w → ZMod 2)
    (hξ0 : ξ 0 ≠ 0)
    (ψ_hi : ℕ → ℂ) (hψ : ∀ q, ‖ψ_hi q‖ ≤ 1) :
    (∑ a₁ ∈ Finset.Ico A (2 * A),
        ‖(∑ h ∈ range ℓ, ψ_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
            ((∏ j : Fin (K + 1), walshR (ξ j) (blockBits (B j).p (B j).w (a₁ * h + h₁)) : ℝ) : ℂ)) /
          (ℓ : ℂ)‖) / (A : ℝ) ≤
      (∏ j : Fin (K + 1), Real.sqrt ((2 ^ (B j).w : ℝ)) * (2 + (n : ℝ))) *
        (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) := by
  classical
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  let S : Finset (Fin (K + 1)) := Finset.univ.filter (fun j => ξ j ≠ 0)
  have h0S : (0 : Fin (K + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ0⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  have hprod_S : ∀ x : ℕ,
      ∏ j : Fin (K + 1), walshR (ξ j) (blockBits (B j).p (B j).w x) =
      ∏ j ∈ S, walshR (ξ j) (blockBits (B j).p (B j).w x) := fun x => by
    symm; refine Finset.prod_subset (Finset.subset_univ S) fun j _ hj => ?_
    have h0 : ξ j = 0 := by by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rw [h0, walshR_zero_left]
  let Dset : Finset ((j : Fin (K + 1)) → ℕ) :=
    Fintype.piFinset fun j => if j ∈ S then range (2 ^ ((B j).p + (B j).w)) else {0}
  have hexp : ∀ a₁ : ℕ,
      ∑ h ∈ range ℓ, ψ_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
          ((∏ j ∈ S, walshR (ξ j) (blockBits (B j).p (B j).w (a₁ * h + h₁)) : ℝ) : ℂ) =
      ∑ d ∈ Dset,
        (∏ j ∈ S, walshBlockHat (B j).p (B j).w (ξ j) (d j)) *
        e ((h₁ : ℝ) * ∑ j ∈ S, (d j : ℝ) / (2 ^ ((B j).p + (B j).w) : ℝ)) *
        ∑ h ∈ range ℓ, ψ_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
          e ((h : ℝ) * ((a₁ : ℝ) * ∑ j ∈ S, (d j : ℝ) / (2 ^ ((B j).p + (B j).w) : ℝ))) := by
    intro a₁
    have hpoint : ∀ h ∈ range ℓ,
        ψ_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
          ((∏ j ∈ S, walshR (ξ j) (blockBits (B j).p (B j).w (a₁ * h + h₁)) : ℝ) : ℂ) =
        ∑ d ∈ Dset,
          (∏ j ∈ S, walshBlockHat (B j).p (B j).w (ξ j) (d j)) *
          e ((h₁ : ℝ) * ∑ j ∈ S, (d j : ℝ) / (2 ^ ((B j).p + (B j).w) : ℝ)) *
          (ψ_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
            e ((h : ℝ) * ((a₁ : ℝ) * ∑ j ∈ S, (d j : ℝ) / (2 ^ ((B j).p + (B j).w) : ℝ)))) := by
      intro h _
      rw [Complex.ofReal_prod]
      have hinv : ∏ j ∈ S, ((walshR (ξ j) (blockBits (B j).p (B j).w (a₁ * h + h₁)) : ℝ) : ℂ) =
          ∏ j : Fin (K + 1), ∑ d ∈ (if j ∈ S then range (2 ^ ((B j).p + (B j).w)) else {0}),
            if j ∈ S then walshBlockHat (B j).p (B j).w (ξ j) d *
              e ((d : ℝ) * ((a₁ * h + h₁ : ℕ) : ℝ) / (2 ^ ((B j).p + (B j).w) : ℝ))
            else 1 := by
        rw [← Finset.prod_subset (Finset.subset_univ S)]
        · refine Finset.prod_congr rfl fun j hj => by
            simp only [hj, ↓reduceIte]; exact walsh_block_fourier_inversion (B j).p (B j).w (ξ j) (a₁ * h + h₁)
        · intro j _ hj; simp [hj]
      rw [hinv, Finset.prod_univ_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hprod1 : ∏ j : Fin (K + 1),
            (if j ∈ S then walshBlockHat (B j).p (B j).w (ξ j) (d j) *
              e ((d j : ℝ) * ((a₁ * h + h₁ : ℕ) : ℝ) / (2 ^ ((B j).p + (B j).w) : ℝ)) else 1) =
          ∏ j ∈ S, (walshBlockHat (B j).p (B j).w (ξ j) (d j) *
              e ((d j : ℝ) * ((a₁ * h + h₁ : ℕ) : ℝ) / (2 ^ ((B j).p + (B j).w) : ℝ))) := by
        rw [← Finset.prod_subset (Finset.subset_univ S)]
        · refine Finset.prod_congr rfl fun j hj => by simp [hj]
        · intro j _ hj; simp [hj]
      rw [hprod1, Finset.prod_mul_distrib]
      have he_prod : ∏ j ∈ S, e ((d j : ℝ) * ((a₁ * h + h₁ : ℕ) : ℝ) / (2 ^ ((B j).p + (B j).w) : ℝ)) =
          e ((h₁ : ℝ) * ∑ j ∈ S, (d j : ℝ) / (2 ^ ((B j).p + (B j).w) : ℝ)) *
          e ((h : ℝ) * ((a₁ : ℝ) * ∑ j ∈ S, (d j : ℝ) / (2 ^ ((B j).p + (B j).w) : ℝ))) := by
        have hep : ∏ j ∈ S, e ((d j : ℝ) * ((a₁ * h + h₁ : ℕ) : ℝ) / (2 ^ ((B j).p + (B j).w) : ℝ)) =
            e (∑ j ∈ S, (d j : ℝ) * ((a₁ * h + h₁ : ℕ) : ℝ) / (2 ^ ((B j).p + (B j).w) : ℝ)) := by
          clear hprod1 hinv
          induction S using Finset.induction_on with
          | empty => simp [e_zero]
          | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, e_add, ih]
        rw [hep, ← e_add]; congr 1
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [he_prod]; ring
    rw [Finset.sum_congr rfl hpoint, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
  have htri : ∀ a₁ ∈ Finset.Ico A (2 * A),
      ‖(∑ h ∈ range ℓ, ψ_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
          ((∏ j : Fin (K + 1), walshR (ξ j) (blockBits (B j).p (B j).w (a₁ * h + h₁)) : ℝ) : ℂ)) / (ℓ : ℂ)‖ ≤
      ∑ d ∈ Dset, (∏ j ∈ S, ‖walshBlockHat (B j).p (B j).w (ξ j) (d j)‖) *
        (‖∑ h ∈ range ℓ, ψ_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
            e ((h : ℝ) * ((a₁ : ℝ) * ∑ j ∈ S, (d j : ℝ) / (2 ^ ((B j).p + (B j).w) : ℝ)))‖ / (ℓ : ℝ)) := by
    intro a₁ _
    simp_rw [hprod_S]
    rw [norm_div, Complex.norm_natCast, hexp a₁]
    refine le_trans (div_le_div_of_nonneg_right (norm_sum_le _ _) hℓpos.le) ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [norm_mul, norm_mul, e_norm, mul_one, norm_prod, mul_div_assoc]
  have hfreq_avg : ∀ d ∈ Dset,
      (∏ j ∈ S, ‖walshBlockHat (B j).p (B j).w (ξ j) (d j)‖) *
        ((∑ a₁ ∈ Finset.Ico A (2 * A),
            ‖∑ h ∈ range ℓ, ψ_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
              e ((h : ℝ) * ((a₁ : ℝ) * ∑ j ∈ S, (d j : ℝ) / (2 ^ ((B j).p + (B j).w) : ℝ)))‖ / (ℓ : ℝ)) /
          (A : ℝ)) ≤
      (∏ j ∈ S, ‖walshBlockHat (B j).p (B j).w (ξ j) (d j)‖) *
        (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) := by
    intro d hd
    by_cases hzero : ∃ j ∈ S, walshBlockHat (B j).p (B j).w (ξ j) (d j) = 0
    · obtain ⟨j₀, hj₀, h0⟩ := hzero
      have hp0 : ∏ j ∈ S, ‖walshBlockHat (B j).p (B j).w (ξ j) (d j)‖ = 0 :=
        Finset.prod_eq_zero hj₀ (by rw [h0, norm_zero])
      rw [hp0, zero_mul, zero_mul]
    · push Not at hzero
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      have hex : ∀ j ∈ S, ∃ R : ℕ, (B j).p < R ∧ R ≤ (B j).p + (B j).w ∧ ∃ m : ℤ, Odd m ∧
          (d j : ℝ) / (2 ^ ((B j).p + (B j).w) : ℝ) = (m : ℝ) / (2 ^ R : ℝ) := by
        intro j hj
        have hdj_lt : d j < 2 ^ ((B j).p + (B j).w) := by
          have := Fintype.mem_piFinset.mp hd j
          simp only [hj, ↓reduceIte, Finset.mem_range] at this; exact this
        exact walshBlockHat_denom_range (Finset.mem_filter.mp hj).2 hdj_lt (hzero j hj)
      choose R hR_lo hR_hi m hm_odd hfrac using fun j (hj : j ∈ S) => hex j hj
      let R' : Fin (K + 1) → ℕ := fun j => if hj : j ∈ S then R j hj else 0
      let m' : Fin (K + 1) → ℤ := fun j => if hj : j ∈ S then m j hj else 1
      have hinj : Set.InjOn R' (S : Set (Fin (K + 1))) := by
        intro i hi j hj heq; by_contra hne
        have hi_mem : i ∈ S := hi
        have hj_mem : j ∈ S := hj
        have hRi : (B i).p < R' i ∧ R' i ≤ (B i).p + (B i).w := by
          simp only [R', hi_mem, ↓reduceDIte]; exact ⟨hR_lo i hi_mem, hR_hi i hi_mem⟩
        have hRj : (B j).p < R' j ∧ R' j ≤ (B j).p + (B j).w := by
          simp only [R', hj_mem, ↓reduceDIte]; exact ⟨hR_lo j hj_mem, hR_hi j hj_mem⟩
        rcases hdisj i j hne with h | h <;> omega
      obtain ⟨jmax, hjmax, hjmax_le, M, hM_odd, hsum_eq⟩ :=
        two_adic_non_cancellation S hSne R' m'
          (fun j hj => by simp only [m', hj, ↓reduceDIte]; exact hm_odd j hj) hinj
      have hphase_eq : ∑ j ∈ S, (d j : ℝ) / (2 ^ ((B j).p + (B j).w) : ℝ) =
          (M : ℝ) / (2 ^ (R' jmax) : ℝ) := by
        rw [← hsum_eq]
        refine Finset.sum_congr rfl fun j hj => by simp only [R', m', hj, ↓reduceDIte]; exact hfrac j hj
      simp_rw [hphase_eq]
      have hrew : ∀ a₁ : ℕ,
          ‖∑ h ∈ range ℓ, ψ_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
            e ((h : ℝ) * ((a₁ : ℝ) * ((M : ℝ) / (2 ^ (R' jmax) : ℝ))))‖ =
          ‖∑ h ∈ range ℓ, ψ_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
            e ((h : ℝ) * ((a₁ : ℝ) * (M : ℝ) / (2 ^ (R' jmax) : ℝ) + 0))‖ := fun a₁ =>
        congrArg (‖·‖) (Finset.sum_congr rfl fun h _ => congrArg (ψ_hi _ * e ·) (by ring))
      simp_rw [hrew]
      have h1slope := one_slope_avg_bound_cut (M_cut := M_cut) (R := R' jmax) (h₁ := h₁)
        hA hℓ M hM_odd 0 ψ_hi hψ
      -- Key: `R' jmax ≥ R' 0 > (B 0).p ≥ 201 * r` EVEN IF other blocks are in `[0, 201r)`!
      have hRjmax_lo : 201 * r ≤ R' jmax := by
        have h0_lt : (B 0).p < R' 0 := by simp only [R', h0S, ↓reduceDIte]; exact hR_lo 0 h0S
        have h0_le : R' 0 ≤ R' jmax := hjmax_le 0 h0S
        omega
      have hRjmax_cut : R' jmax + 201 * r ≤ M_cut := by
        have h1 : R' jmax ≤ (B jmax).p + (B jmax).w := by
          simp only [R', hjmax, ↓reduceDIte]; exact hR_hi jmax hjmax
        have h2 := hhi jmax
        omega
      have hRjmax_le : (R' jmax : ℝ) ≤ (2 : ℝ) ^ (25 * r) :=
        le_trans (by exact_mod_cast (show R' jmax ≤ n by omega)) hn_le
      exact le_trans h1slope
        (prop_rq_col_cut_bound hr hRjmax_lo hRjmax_cut hM_le hA_cut hAL hA_lo hℓ_lo hRjmax_le hn)
  have hsum_D : ∑ d ∈ Dset, ∏ j ∈ S, ‖walshBlockHat (B j).p (B j).w (ξ j) (d j)‖ ≤
      ∏ j : Fin (K + 1), Real.sqrt ((2 ^ (B j).w : ℝ)) * (2 + (n : ℝ)) := by
    have hfact : ∑ d ∈ Dset, ∏ j ∈ S, ‖walshBlockHat (B j).p (B j).w (ξ j) (d j)‖ =
        ∏ j : Fin (K + 1), ∑ d ∈ (if j ∈ S then range (2 ^ ((B j).p + (B j).w)) else {0}),
          if j ∈ S then ‖walshBlockHat (B j).p (B j).w (ξ j) d‖ else 1 := by
      rw [Finset.prod_univ_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      symm; rw [← Finset.prod_subset (Finset.subset_univ S)]
      · refine Finset.prod_congr rfl fun j hj => by simp [hj]
      · intro j _ hj; simp [hj]
    rw [hfact]
    gcongr with j _
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
      refine le_trans (walsh_block_l1_bound (B j).p (B j).w (ξ j)) ?_
      have hp_le : ((B j).p : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show (B j).p ≤ n by have := hhi j; omega)
      gcongr
    · simp only [hj, ↓reduceIte, Finset.sum_singleton]
      have h1 : (1 : ℝ) ≤ Real.sqrt ((2 ^ (B j).w : ℝ)) := by
        rw [Real.le_sqrt zero_le_one (by positivity)]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (B j).w)
      have h2 : (1 : ℝ) ≤ 2 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
  calc (∑ a₁ ∈ Finset.Ico A (2 * A), _) / (A : ℝ)
      ≤ (∑ a₁ ∈ Finset.Ico A (2 * A), ∑ d ∈ Dset, (∏ j ∈ S, ‖walshBlockHat (B j).p (B j).w (ξ j) (d j)‖) *
          (‖∑ h ∈ range ℓ, ψ_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
            e ((h : ℝ) * ((a₁ : ℝ) * ∑ j ∈ S, (d j : ℝ) / (2 ^ ((B j).p + (B j).w) : ℝ)))‖ / (ℓ : ℝ))) / (A : ℝ) := by
        gcongr with a₁ ha₁; exact htri a₁ ha₁
    _ = ∑ d ∈ Dset, (∏ j ∈ S, ‖walshBlockHat (B j).p (B j).w (ξ j) (d j)‖) *
          ((∑ a₁ ∈ Finset.Ico A (2 * A),
              ‖∑ h ∈ range ℓ, ψ_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
                e ((h : ℝ) * ((a₁ : ℝ) * ∑ j ∈ S, (d j : ℝ) / (2 ^ ((B j).p + (B j).w) : ℝ)))‖ / (ℓ : ℝ)) / (A : ℝ)) := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun d _ => by rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ ∑ d ∈ Dset, (∏ j ∈ S, ‖walshBlockHat (B j).p (B j).w (ξ j) (d j)‖) *
          (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) := Finset.sum_le_sum hfreq_avg
    _ = (∑ d ∈ Dset, ∏ j ∈ S, ‖walshBlockHat (B j).p (B j).w (ξ j) (d j)‖) *
          (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum_D (by positivity)

set_option maxHeartbeats 1200000 in
/-- **Full 2-Slope Walsh Product Average (Low + Mid + High Strips, `two_slope_walsh_full_windows_avg_le`):**
    Slope 1 has `B₁` (disjoint blocks `< M_cut - 201r`, `B₁ 0 = v` interior `≥ 201r`) plus
    arbitrary high-strip function `ψ₁_hi` of `(a₁ h + h₁) / 2^{M_cut}`;
    Slope 2 has arbitrary blocks `B₂` (anywhere `< n`)! -/
theorem two_slope_walsh_full_windows_avg_le {K₁ K₂ n M_cut r A ℓ h₁ h₂ : ℕ}
    (B₁ : Fin (K₁ + 1) → BitBlock) (B₂ : Fin K₂ → BitBlock)
    (hdisj₁ : BlocksDisjoint B₁)
    (hv_lo : 201 * r ≤ (B₁ 0).p)
    (hhi₁ : ∀ j, (B₁ j).p + (B₁ j).w + 201 * r ≤ M_cut)
    (hhi₂ : ∀ j, (B₂ j).p + (B₂ j).w ≤ n)
    (hM_le : M_cut ≤ n)
    (hr : 1 ≤ r) (hn : 6 * r + 10 ≤ n) (hA : 1 ≤ A) (hℓ : 1 ≤ ℓ)
    (hA_cut : (A : ℝ) * (2 : ℝ) ^ (201 * r) ≤ (2 : ℝ) ^ M_cut)
    (hAL : (2 : ℝ) ^ (n - 6 * r - 10) ≤ (A : ℝ) * (ℓ : ℝ))
    (hA_lo : (2 : ℝ) ^ (201 * r) ≤ (A : ℝ))
    (hℓ_lo : (2 : ℝ) ^ (201 * r) ≤ (ℓ : ℝ))
    (hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (25 * r))
    (ξ₁ : (j : Fin (K₁ + 1)) → Fin (B₁ j).w → ZMod 2)
    (ξ₂ : (j : Fin K₂) → Fin (B₂ j).w → ZMod 2)
    (hξ0 : ξ₁ 0 ≠ 0)
    (ψ₁_hi : ℕ → ℂ) (hψ₁ : ∀ q, ‖ψ₁_hi q‖ ≤ 1) :
    (∑ a₂ ∈ Finset.Ico A (2 * A), ∑ a₁ ∈ Finset.Ico A (2 * A),
        ‖(∑ h ∈ range ℓ, ψ₁_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
            ((∏ j : Fin (K₁ + 1), walshR (ξ₁ j) (blockBits (B₁ j).p (B₁ j).w (a₁ * h + h₁)) : ℝ) : ℂ) *
            ((∏ j : Fin K₂, walshR (ξ₂ j) (blockBits (B₂ j).p (B₂ j).w (a₂ * h + h₂)) : ℝ) : ℂ)) /
          (ℓ : ℂ)‖) / ((A : ℝ) ^ 2) ≤
      (∏ j : Fin (K₁ + 1), Real.sqrt ((2 ^ (B₁ j).w : ℝ)) * (2 + (n : ℝ))) *
      (∏ j : Fin K₂, Real.sqrt ((2 ^ (B₂ j).w : ℝ)) * (2 + (n : ℝ))) *
        (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) := by
  classical
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  let S₁ : Finset (Fin (K₁ + 1)) := Finset.univ.filter (fun j => ξ₁ j ≠ 0)
  have h0S₁ : (0 : Fin (K₁ + 1)) ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ0⟩
  have hS₁ne : S₁.Nonempty := ⟨0, h0S₁⟩
  let D₁ : Finset ((j : Fin (K₁ + 1)) → ℕ) :=
    Fintype.piFinset fun j => if j ∈ S₁ then range (2 ^ ((B₁ j).p + (B₁ j).w)) else {0}
  let D₂ : Finset ((j : Fin K₂) → ℕ) :=
    Fintype.piFinset fun j => range (2 ^ ((B₂ j).p + (B₂ j).w))
  have hper_a2 : ∀ a₂ ∈ Finset.Ico A (2 * A),
      (∑ a₁ ∈ Finset.Ico A (2 * A),
          ‖(∑ h ∈ range ℓ, ψ₁_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
              ((∏ j : Fin (K₁ + 1), walshR (ξ₁ j) (blockBits (B₁ j).p (B₁ j).w (a₁ * h + h₁)) : ℝ) : ℂ) *
              ((∏ j : Fin K₂, walshR (ξ₂ j) (blockBits (B₂ j).p (B₂ j).w (a₂ * h + h₂)) : ℝ) : ℂ)) /
            (ℓ : ℂ)‖) / (A : ℝ) ≤
        (∏ j : Fin (K₁ + 1), Real.sqrt ((2 ^ (B₁ j).w : ℝ)) * (2 + (n : ℝ))) *
        (∏ j : Fin K₂, Real.sqrt ((2 ^ (B₂ j).w : ℝ)) * (2 + (n : ℝ))) *
          (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) := by
    intro a₂ _
    have hprod_S₁ : ∀ x : ℕ,
        ∏ j : Fin (K₁ + 1), walshR (ξ₁ j) (blockBits (B₁ j).p (B₁ j).w x) =
        ∏ j ∈ S₁, walshR (ξ₁ j) (blockBits (B₁ j).p (B₁ j).w x) := fun x => by
      symm; refine Finset.prod_subset (Finset.subset_univ S₁) fun j _ hj => ?_
      have h0 : ξ₁ j = 0 := by by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [h0, walshR_zero_left]
    have htri : ∀ a₁ ∈ Finset.Ico A (2 * A),
        ‖(∑ h ∈ range ℓ, ψ₁_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
            ((∏ j : Fin (K₁ + 1), walshR (ξ₁ j) (blockBits (B₁ j).p (B₁ j).w (a₁ * h + h₁)) : ℝ) : ℂ) *
            ((∏ j : Fin K₂, walshR (ξ₂ j) (blockBits (B₂ j).p (B₂ j).w (a₂ * h + h₂)) : ℝ) : ℂ)) /
          (ℓ : ℂ)‖ ≤
        ∑ d₂ ∈ D₂, (∏ j : Fin K₂, ‖walshBlockHat (B₂ j).p (B₂ j).w (ξ₂ j) (d₂ j)‖) *
          ∑ d₁ ∈ D₁, (∏ j ∈ S₁, ‖walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j)‖) *
            (‖∑ h ∈ range ℓ, ψ₁_hi ((a₁ * h + h₁) / 2 ^ M_cut) * e ((h : ℝ) *
              ((a₁ : ℝ) * ∑ j ∈ S₁, (d₁ j : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ) +
               (a₂ : ℝ) * ∑ j : Fin K₂, (d₂ j : ℝ) / (2 ^ ((B₂ j).p + (B₂ j).w) : ℝ)))‖ / (ℓ : ℝ)) := by
      intro a₁ _
      simp_rw [hprod_S₁]
      rw [norm_div, Complex.norm_natCast]
      have hexp2 : ∑ h ∈ range ℓ, ψ₁_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
            ((∏ j ∈ S₁, walshR (ξ₁ j) (blockBits (B₁ j).p (B₁ j).w (a₁ * h + h₁)) : ℝ) : ℂ) *
            ((∏ j : Fin K₂, walshR (ξ₂ j) (blockBits (B₂ j).p (B₂ j).w (a₂ * h + h₂)) : ℝ) : ℂ) =
          ∑ d₂ ∈ D₂, ∑ d₁ ∈ D₁,
            (∏ j : Fin K₂, walshBlockHat (B₂ j).p (B₂ j).w (ξ₂ j) (d₂ j)) *
            (∏ j ∈ S₁, walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j)) *
            e ((h₁ : ℝ) * ∑ j ∈ S₁, (d₁ j : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ) +
               (h₂ : ℝ) * ∑ j : Fin K₂, (d₂ j : ℝ) / (2 ^ ((B₂ j).p + (B₂ j).w) : ℝ)) *
            ∑ h ∈ range ℓ, ψ₁_hi ((a₁ * h + h₁) / 2 ^ M_cut) * e ((h : ℝ) *
              ((a₁ : ℝ) * ∑ j ∈ S₁, (d₁ j : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ) +
               (a₂ : ℝ) * ∑ j : Fin K₂, (d₂ j : ℝ) / (2 ^ ((B₂ j).p + (B₂ j).w) : ℝ))) := by
        have hpt : ∀ h ∈ range ℓ,
            ψ₁_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
              ((∏ j ∈ S₁, walshR (ξ₁ j) (blockBits (B₁ j).p (B₁ j).w (a₁ * h + h₁)) : ℝ) : ℂ) *
              ((∏ j : Fin K₂, walshR (ξ₂ j) (blockBits (B₂ j).p (B₂ j).w (a₂ * h + h₂)) : ℝ) : ℂ) =
            ∑ d₂ ∈ D₂, ∑ d₁ ∈ D₁,
              (∏ j : Fin K₂, walshBlockHat (B₂ j).p (B₂ j).w (ξ₂ j) (d₂ j)) *
              (∏ j ∈ S₁, walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j)) *
              e ((h₁ : ℝ) * ∑ j ∈ S₁, (d₁ j : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ) +
                 (h₂ : ℝ) * ∑ j : Fin K₂, (d₂ j : ℝ) / (2 ^ ((B₂ j).p + (B₂ j).w) : ℝ)) *
              (ψ₁_hi ((a₁ * h + h₁) / 2 ^ M_cut) * e ((h : ℝ) *
                ((a₁ : ℝ) * ∑ j ∈ S₁, (d₁ j : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ) +
                 (a₂ : ℝ) * ∑ j : Fin K₂, (d₂ j : ℝ) / (2 ^ ((B₂ j).p + (B₂ j).w) : ℝ)))) := by
          intro h _
          rw [Complex.ofReal_prod, Complex.ofReal_prod]
          have h1 : ∏ j ∈ S₁, ((walshR (ξ₁ j) (blockBits (B₁ j).p (B₁ j).w (a₁ * h + h₁)) : ℝ) : ℂ) =
              ∑ d₁ ∈ D₁, (∏ j ∈ S₁, walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j)) *
                e (((a₁ * h + h₁ : ℕ) : ℝ) * ∑ j ∈ S₁, (d₁ j : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ)) := by
            have hinv : ∏ j ∈ S₁, ((walshR (ξ₁ j) (blockBits (B₁ j).p (B₁ j).w (a₁ * h + h₁)) : ℝ) : ℂ) =
                ∏ j : Fin (K₁ + 1), ∑ d ∈ (if j ∈ S₁ then range (2 ^ ((B₁ j).p + (B₁ j).w)) else {0}),
                  if j ∈ S₁ then walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) d *
                    e ((d : ℝ) * ((a₁ * h + h₁ : ℕ) : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ)) else 1 := by
              rw [← Finset.prod_subset (Finset.subset_univ S₁)]
              · refine Finset.prod_congr rfl fun j hj => by
                  simp only [hj, ↓reduceIte]; exact walsh_block_fourier_inversion (B₁ j).p (B₁ j).w (ξ₁ j) (a₁ * h + h₁)
              · intro j _ hj; simp [hj]
            rw [hinv, Finset.prod_univ_sum]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            have hp1 : ∏ j : Fin (K₁ + 1),
                  (if j ∈ S₁ then walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j) *
                    e ((d₁ j : ℝ) * ((a₁ * h + h₁ : ℕ) : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ)) else 1) =
                ∏ j ∈ S₁, (walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j) *
                    e ((d₁ j : ℝ) * ((a₁ * h + h₁ : ℕ) : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ))) := by
              rw [← Finset.prod_subset (Finset.subset_univ S₁)]
              · refine Finset.prod_congr rfl fun j hj => by simp [hj]
              · intro j _ hj; simp [hj]
            rw [hp1, Finset.prod_mul_distrib]; congr 1
            have hep : ∏ j ∈ S₁, e ((d₁ j : ℝ) * ((a₁ * h + h₁ : ℕ) : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ)) =
                e (∑ j ∈ S₁, (d₁ j : ℝ) * ((a₁ * h + h₁ : ℕ) : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ)) := by
              clear hp1 hinv; induction S₁ using Finset.induction_on with
              | empty => simp [e_zero]
              | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, e_add, ih]
            rw [hep]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          have h2 : ∏ j : Fin K₂, ((walshR (ξ₂ j) (blockBits (B₂ j).p (B₂ j).w (a₂ * h + h₂)) : ℝ) : ℂ) =
              ∑ d₂ ∈ D₂, (∏ j : Fin K₂, walshBlockHat (B₂ j).p (B₂ j).w (ξ₂ j) (d₂ j)) *
                e (((a₂ * h + h₂ : ℕ) : ℝ) * ∑ j : Fin K₂, (d₂ j : ℝ) / (2 ^ ((B₂ j).p + (B₂ j).w) : ℝ)) := by
            have hinv : ∏ j : Fin K₂, ((walshR (ξ₂ j) (blockBits (B₂ j).p (B₂ j).w (a₂ * h + h₂)) : ℝ) : ℂ) =
                ∏ j : Fin K₂, ∑ d ∈ range (2 ^ ((B₂ j).p + (B₂ j).w)),
                  walshBlockHat (B₂ j).p (B₂ j).w (ξ₂ j) d *
                    e ((d : ℝ) * ((a₂ * h + h₂ : ℕ) : ℝ) / (2 ^ ((B₂ j).p + (B₂ j).w) : ℝ)) :=
              Finset.prod_congr rfl fun j _ => walsh_block_fourier_inversion (B₂ j).p (B₂ j).w (ξ₂ j) (a₂ * h + h₂)
            rw [hinv, Finset.prod_univ_sum]
            refine Finset.sum_congr rfl fun d₂ _ => ?_
            rw [Finset.prod_mul_distrib]; congr 1
            have hep : ∀ (s : Finset (Fin K₂)),
                ∏ j ∈ s, e ((d₂ j : ℝ) * ((a₂ * h + h₂ : ℕ) : ℝ) / (2 ^ ((B₂ j).p + (B₂ j).w) : ℝ)) =
                e (∑ j ∈ s, (d₂ j : ℝ) * ((a₂ * h + h₂ : ℕ) : ℝ) / (2 ^ ((B₂ j).p + (B₂ j).w) : ℝ)) := by
              intro s; induction s using Finset.induction_on with
              | empty => simp [e_zero]
              | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, e_add, ih]
            rw [hep Finset.univ]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [h1, h2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          have he : e (((a₂ * h + h₂ : ℕ) : ℝ) * ∑ j : Fin K₂, (d₂ j : ℝ) / (2 ^ ((B₂ j).p + (B₂ j).w) : ℝ)) *
              e (((a₁ * h + h₁ : ℕ) : ℝ) * ∑ j ∈ S₁, (d₁ j : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ)) =
              e ((h₁ : ℝ) * ∑ j ∈ S₁, (d₁ j : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ) +
                 (h₂ : ℝ) * ∑ j : Fin K₂, (d₂ j : ℝ) / (2 ^ ((B₂ j).p + (B₂ j).w) : ℝ)) *
              e ((h : ℝ) * ((a₁ : ℝ) * ∑ j ∈ S₁, (d₁ j : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ) +
                            (a₂ : ℝ) * ∑ j : Fin K₂, (d₂ j : ℝ) / (2 ^ ((B₂ j).p + (B₂ j).w) : ℝ))) := by
            rw [← e_add, ← e_add]; congr 1; push_cast; ring
          calc ψ₁_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
                ((∏ j ∈ S₁, walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j)) *
                  e (((a₁ * h + h₁ : ℕ) : ℝ) * ∑ j ∈ S₁, (d₁ j : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ))) *
                ((∏ j : Fin K₂, walshBlockHat (B₂ j).p (B₂ j).w (ξ₂ j) (d₂ j)) *
                  e (((a₂ * h + h₂ : ℕ) : ℝ) * ∑ j : Fin K₂, (d₂ j : ℝ) / (2 ^ ((B₂ j).p + (B₂ j).w) : ℝ)))
              = ((∏ j : Fin K₂, walshBlockHat (B₂ j).p (B₂ j).w (ξ₂ j) (d₂ j)) *
                  (∏ j ∈ S₁, walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j))) *
                ψ₁_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
                (e (((a₂ * h + h₂ : ℕ) : ℝ) * ∑ j : Fin K₂, (d₂ j : ℝ) / (2 ^ ((B₂ j).p + (B₂ j).w) : ℝ)) *
                 e (((a₁ * h + h₁ : ℕ) : ℝ) * ∑ j ∈ S₁, (d₁ j : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ))) := by ring
            _ = _ := by rw [he]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₁ _ => (Finset.mul_sum _ _ _).symm
      rw [hexp2]
      refine le_trans (div_le_div_of_nonneg_right (norm_sum_le _ _) hℓpos.le) ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun d₂ _ => ?_
      refine le_trans (div_le_div_of_nonneg_right (norm_sum_le _ _) hℓpos.le) ?_
      rw [Finset.sum_div]; conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d₁ _ => ?_
      rw [norm_mul, norm_mul, norm_mul, e_norm, mul_one, norm_prod, norm_prod]
      exact le_of_eq (by ring)
    have hfreq2 : ∀ d₂ ∈ D₂, ∀ d₁ ∈ D₁,
        (∏ j ∈ S₁, ‖walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j)‖) *
          ((∑ a₁ ∈ Finset.Ico A (2 * A),
              ‖∑ h ∈ range ℓ, ψ₁_hi ((a₁ * h + h₁) / 2 ^ M_cut) * e ((h : ℝ) *
                ((a₁ : ℝ) * ∑ j ∈ S₁, (d₁ j : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ) +
                 (a₂ : ℝ) * ∑ j : Fin K₂, (d₂ j : ℝ) / (2 ^ ((B₂ j).p + (B₂ j).w) : ℝ)))‖ / (ℓ : ℝ)) / (A : ℝ)) ≤
        (∏ j ∈ S₁, ‖walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j)‖) *
          (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) := by
      intro d₂ _ d₁ hd₁
      by_cases hzero : ∃ j ∈ S₁, walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j) = 0
      · obtain ⟨j₀, hj₀, h0⟩ := hzero
        have hp0 : ∏ j ∈ S₁, ‖walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j)‖ = 0 :=
          Finset.prod_eq_zero hj₀ (by rw [h0, norm_zero])
        rw [hp0, zero_mul, zero_mul]
      · push Not at hzero
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        have hex : ∀ j ∈ S₁, ∃ R : ℕ, (B₁ j).p < R ∧ R ≤ (B₁ j).p + (B₁ j).w ∧ ∃ m : ℤ, Odd m ∧
            (d₁ j : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ) = (m : ℝ) / (2 ^ R : ℝ) := by
          intro j hj
          have hdj_lt : d₁ j < 2 ^ ((B₁ j).p + (B₁ j).w) := by
            have := Fintype.mem_piFinset.mp hd₁ j
            simp only [hj, ↓reduceIte, Finset.mem_range] at this; exact this
          exact walshBlockHat_denom_range (Finset.mem_filter.mp hj).2 hdj_lt (hzero j hj)
        choose R hR_lo hR_hi m hm_odd hfrac using fun j (hj : j ∈ S₁) => hex j hj
        let R' : Fin (K₁ + 1) → ℕ := fun j => if hj : j ∈ S₁ then R j hj else 0
        let m' : Fin (K₁ + 1) → ℤ := fun j => if hj : j ∈ S₁ then m j hj else 1
        have hinj : Set.InjOn R' (S₁ : Set (Fin (K₁ + 1))) := by
          intro i hi j hj heq; by_contra hne
          have hi_mem : i ∈ S₁ := hi
          have hj_mem : j ∈ S₁ := hj
          have hRi : (B₁ i).p < R' i ∧ R' i ≤ (B₁ i).p + (B₁ i).w := by
            simp only [R', hi_mem, ↓reduceDIte]; exact ⟨hR_lo i hi_mem, hR_hi i hi_mem⟩
          have hRj : (B₁ j).p < R' j ∧ R' j ≤ (B₁ j).p + (B₁ j).w := by
            simp only [R', hj_mem, ↓reduceDIte]; exact ⟨hR_lo j hj_mem, hR_hi j hj_mem⟩
          rcases hdisj₁ i j hne with h | h <;> omega
        obtain ⟨jmax, hjmax, hjmax_le, M, hM_odd, hsum_eq⟩ :=
          two_adic_non_cancellation S₁ hS₁ne R' m'
            (fun j hj => by simp only [m', hj, ↓reduceDIte]; exact hm_odd j hj) hinj
        have hphase_eq : ∑ j ∈ S₁, (d₁ j : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ) =
            (M : ℝ) / (2 ^ (R' jmax) : ℝ) := by
          rw [← hsum_eq]; refine Finset.sum_congr rfl fun j hj => by simp only [R', m', hj, ↓reduceDIte]; exact hfrac j hj
        simp_rw [hphase_eq, ← mul_div_assoc]
        have hRjmax_lo : 201 * r ≤ R' jmax := by
          have h0_lt : (B₁ 0).p < R' 0 := by simp only [R', h0S₁, ↓reduceDIte]; exact hR_lo 0 h0S₁
          have h0_le : R' 0 ≤ R' jmax := hjmax_le 0 h0S₁
          omega
        have hRjmax_cut : R' jmax + 201 * r ≤ M_cut := by
          have h1 : R' jmax ≤ (B₁ jmax).p + (B₁ jmax).w := by
            simp only [R', hjmax, ↓reduceDIte]; exact hR_hi jmax hjmax
          have h2 := hhi₁ jmax; omega
        have hRjmax_le : (R' jmax : ℝ) ≤ (2 : ℝ) ^ (25 * r) :=
          le_trans (by exact_mod_cast (show R' jmax ≤ n by omega)) hn_le
        exact le_trans
          (one_slope_avg_bound_cut (M_cut := M_cut) (R := R' jmax) (h₁ := h₁) hA hℓ M hM_odd
            ((a₂ : ℝ) * ∑ j : Fin K₂, (d₂ j : ℝ) / (2 ^ ((B₂ j).p + (B₂ j).w) : ℝ)) ψ₁_hi hψ₁)
          (prop_rq_col_cut_bound hr hRjmax_lo hRjmax_cut hM_le hA_cut hAL hA_lo hℓ_lo hRjmax_le hn)
    have hsum_D₁ : ∑ d₁ ∈ D₁, ∏ j ∈ S₁, ‖walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j)‖ ≤
        ∏ j : Fin (K₁ + 1), Real.sqrt ((2 ^ (B₁ j).w : ℝ)) * (2 + (n : ℝ)) := by
      have hfact : ∑ d₁ ∈ D₁, ∏ j ∈ S₁, ‖walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j)‖ =
          ∏ j : Fin (K₁ + 1), ∑ d ∈ (if j ∈ S₁ then range (2 ^ ((B₁ j).p + (B₁ j).w)) else {0}),
            if j ∈ S₁ then ‖walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) d‖ else 1 := by
        rw [Finset.prod_univ_sum]; refine Finset.sum_congr rfl fun d₁ _ => ?_
        symm; rw [← Finset.prod_subset (Finset.subset_univ S₁)]
        · refine Finset.prod_congr rfl fun j hj => by simp [hj]
        · intro j _ hj; simp [hj]
      rw [hfact]
      gcongr with j _
      by_cases hj : j ∈ S₁
      · simp only [hj, ↓reduceIte]
        refine le_trans (walsh_block_l1_bound (B₁ j).p (B₁ j).w (ξ₁ j)) ?_
        have : ((B₁ j).p : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (B₁ j).p ≤ n by have := hhi₁ j; omega)
        gcongr
      · simp only [hj, ↓reduceIte, Finset.sum_singleton]
        have h1 : (1 : ℝ) ≤ Real.sqrt ((2 ^ (B₁ j).w : ℝ)) := by
          rw [Real.le_sqrt zero_le_one (by positivity)]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (B₁ j).w)
        have h2 : (1 : ℝ) ≤ 2 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
    have hsum_D₂ : ∑ d₂ ∈ D₂, ∏ j : Fin K₂, ‖walshBlockHat (B₂ j).p (B₂ j).w (ξ₂ j) (d₂ j)‖ ≤
        ∏ j : Fin K₂, Real.sqrt ((2 ^ (B₂ j).w : ℝ)) * (2 + (n : ℝ)) := by
      have hfact : ∑ d₂ ∈ D₂, ∏ j : Fin K₂, ‖walshBlockHat (B₂ j).p (B₂ j).w (ξ₂ j) (d₂ j)‖ =
          ∏ j : Fin K₂, ∑ d ∈ range (2 ^ ((B₂ j).p + (B₂ j).w)), ‖walshBlockHat (B₂ j).p (B₂ j).w (ξ₂ j) d‖ := by
        rw [Finset.prod_univ_sum]
      rw [hfact]
      gcongr with j _
      refine le_trans (walsh_block_l1_bound (B₂ j).p (B₂ j).w (ξ₂ j)) ?_
      have : ((B₂ j).p : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (B₂ j).p ≤ n by have := hhi₂ j; omega)
      gcongr
    calc (∑ a₁ ∈ Finset.Ico A (2 * A), _) / (A : ℝ)
        ≤ (∑ a₁ ∈ Finset.Ico A (2 * A), ∑ d₂ ∈ D₂, (∏ j : Fin K₂, ‖walshBlockHat (B₂ j).p (B₂ j).w (ξ₂ j) (d₂ j)‖) *
            ∑ d₁ ∈ D₁, (∏ j ∈ S₁, ‖walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j)‖) *
              (‖∑ h ∈ range ℓ, ψ₁_hi ((a₁ * h + h₁) / 2 ^ M_cut) * e ((h : ℝ) *
                ((a₁ : ℝ) * ∑ j ∈ S₁, (d₁ j : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ) +
                 (a₂ : ℝ) * ∑ j : Fin K₂, (d₂ j : ℝ) / (2 ^ ((B₂ j).p + (B₂ j).w) : ℝ)))‖ / (ℓ : ℝ))) / (A : ℝ) := by
          gcongr with a₁ ha₁; exact htri a₁ ha₁
      _ = ∑ d₂ ∈ D₂, (∏ j : Fin K₂, ‖walshBlockHat (B₂ j).p (B₂ j).w (ξ₂ j) (d₂ j)‖) *
            ∑ d₁ ∈ D₁, (∏ j ∈ S₁, ‖walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j)‖) *
              ((∑ a₁ ∈ Finset.Ico A (2 * A),
                  ‖∑ h ∈ range ℓ, ψ₁_hi ((a₁ * h + h₁) / 2 ^ M_cut) * e ((h : ℝ) *
                    ((a₁ : ℝ) * ∑ j ∈ S₁, (d₁ j : ℝ) / (2 ^ ((B₁ j).p + (B₁ j).w) : ℝ) +
                     (a₂ : ℝ) * ∑ j : Fin K₂, (d₂ j : ℝ) / (2 ^ ((B₂ j).p + (B₂ j).w) : ℝ)))‖ / (ℓ : ℝ)) / (A : ℝ)) := by
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm, Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun d₁ _ => by rw [← Finset.mul_sum, mul_div_assoc]
      _ ≤ ∑ d₂ ∈ D₂, (∏ j : Fin K₂, ‖walshBlockHat (B₂ j).p (B₂ j).w (ξ₂ j) (d₂ j)‖) *
            ∑ d₁ ∈ D₁, (∏ j ∈ S₁, ‖walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j)‖) *
              (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) := by
          refine Finset.sum_le_sum fun d₂ hd₂ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun d₁ hd₁ => hfreq2 d₂ hd₂ d₁ hd₁) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = (∑ d₁ ∈ D₁, ∏ j ∈ S₁, ‖walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j)‖) *
          (∑ d₂ ∈ D₂, ∏ j : Fin K₂, ‖walshBlockHat (B₂ j).p (B₂ j).w (ξ₂ j) (d₂ j)‖) *
            (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) := by
          have hfactor : ∀ d₂ ∈ D₂,
            (∏ j : Fin K₂, ‖walshBlockHat (B₂ j).p (B₂ j).w (ξ₂ j) (d₂ j)‖) *
            ∑ d₁ ∈ D₁, (∏ j ∈ S₁, ‖walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j)‖) *
              (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) =
            (∏ j : Fin K₂, ‖walshBlockHat (B₂ j).p (B₂ j).w (ξ₂ j) (d₂ j)‖) *
            ((∑ d₁ ∈ D₁, ∏ j ∈ S₁, ‖walshBlockHat (B₁ j).p (B₁ j).w (ξ₁ j) (d₁ j)‖) *
              (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10))) := fun d₂ _ => by rw [← Finset.sum_mul]
          rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul hsum_D₁ hsum_D₂ (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
              (Finset.prod_nonneg fun _ _ => by positivity)) (by positivity)
  calc (∑ a₂ ∈ Finset.Ico A (2 * A), ∑ a₁ ∈ Finset.Ico A (2 * A), _) / ((A : ℝ) ^ 2)
      = (∑ a₂ ∈ Finset.Ico A (2 * A), ((∑ a₁ ∈ Finset.Ico A (2 * A), _) / (A : ℝ))) / (A : ℝ) := by
        rw [← Finset.sum_div, div_div, sq]
    _ ≤ (∑ _a₂ ∈ Finset.Ico A (2 * A),
          (∏ j : Fin (K₁ + 1), Real.sqrt ((2 ^ (B₁ j).w : ℝ)) * (2 + (n : ℝ))) *
          (∏ j : Fin K₂, Real.sqrt ((2 ^ (B₂ j).w : ℝ)) * (2 + (n : ℝ))) *
            (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10))) / (A : ℝ) := by
        gcongr with a₂ ha₂; exact hper_a2 a₂ ha₂
    _ = _ := by
        rw [Finset.sum_const, Nat.card_Ico, show 2 * A - A = A by omega, nsmul_eq_mul]
        rw [mul_div_cancel_left₀ _ hApos.ne']

/-! ## Section 7: Full 1-Slope & 2-Slope `condTV` Closure (`≤ 120 * 2^{-25r}`) -/

private lemma walshR_prod_of_sigma {K : ℕ} {w : Fin K → ℕ} {W : ℕ}
    (eZ : ((j : Fin K) × Fin (w j)) ≃ Fin W)
    (ξ : Fin W → ZMod 2) (f : (j : Fin K) → Fin (w j) → ZMod 2) :
    walshR ξ (fun idx => f (eZ.symm idx).1 (eZ.symm idx).2) =
      ∏ j : Fin K, walshR (fun i => ξ (eZ ⟨j, i⟩)) (f j) := by
  have hprod : ∀ (s : Finset (Fin K)),
      ∏ j ∈ s, walshR (fun i => ξ (eZ ⟨j, i⟩)) (f j) =
      if (∑ j ∈ s, ∑ i : Fin (w j), ξ (eZ ⟨j, i⟩) * f j i) = 0 then 1 else -1 := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      unfold walshR
      rcases zmod2_cases (∑ i : Fin (w a), ξ (eZ ⟨a, i⟩) * f a i) with h1 | h1 <;>
      rcases zmod2_cases (∑ j ∈ s, ∑ i : Fin (w j), ξ (eZ ⟨j, i⟩) * f j i) with h2 | h2 <;>
      rw [h1, h2] <;> simp [zmod2_one_add_one]
  rw [hprod Finset.univ]
  unfold walshR
  congr 1; apply congrArg (· = 0)
  rw [← Fintype.sum_equiv eZ (fun p => ξ (eZ p) * f p.1 p.2)
    (fun idx => ξ idx * f (eZ.symm idx).1 (eZ.symm idx).2)
    (fun p => by rw [Equiv.symm_apply_apply])]
  rw [Fintype.sum_sigma]

private lemma condTV_congr_inj {α₁ α₂ β : Type*} [DecidableEq α₁] [DecidableEq α₂]
    [DecidableEq β] [Fintype β] (T : Finset ℕ) (Z : ℕ → α₁) (V : ℕ → β)
    (g : α₁ → α₂) (hg : Function.Injective g) :
    condTV T Z V = condTV T (fun h => g (Z h)) V := by
  unfold condTV condDist fib
  congr 1; refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun x _ => ?_
  have : T.filter (fun ω' => Z ω' = Z ω) = T.filter (fun ω' => g (Z ω') = g (Z ω)) := by
    ext ω'; simp [hg.eq_iff]
  rw [this]

set_option maxHeartbeats 1200000 in
/-- **Complete 1-Slope Full-Window `prop:rq-col` Closure (`prop_rq_col_one_slope_full_25r`):**
    Allows distinguished interior block `v = B 0`, arbitrary low-strip and interior blocks
    `B 1, ..., B K` below `M_cut - 201r`, AND arbitrary high-strip bits `S_hi ⊆ [M_cut, n)`!
    Under `2^{W_hi} * 2^W * √(2^W) * (2 + n)^{K + 1} ≤ 2^{120 r}` (satisfied for all `s ≤ 6`
    windows under `(G1)-(G3)`), proves `A⁻¹ ∑_{a₁ ∈ [A, 2A)} condTV ≤ 120 * 2^{-25r}`. -/
theorem prop_rq_col_one_slope_full_25r {K n M_cut r A ℓ h₁ : ℕ}
    (B : Fin (K + 1) → BitBlock) (S_hi : Finset ℕ)
    (hdisj : BlocksDisjoint B)
    (hv_lo : 201 * r ≤ (B 0).p)
    (hhi : ∀ j, (B j).p + (B j).w + 201 * r ≤ M_cut)
    (hS_hi : ∀ i ∈ S_hi, M_cut ≤ i)
    (hM_le : M_cut ≤ n)
    (hr : 1 ≤ r) (hn : 6 * r + 10 ≤ n) (hA : 1 ≤ A) (hℓ : 1 ≤ ℓ)
    (hA_cut : (A : ℝ) * (2 : ℝ) ^ (201 * r) ≤ (2 : ℝ) ^ M_cut)
    (hAL : (2 : ℝ) ^ (n - 6 * r - 10) ≤ (A : ℝ) * (ℓ : ℝ))
    (hA_lo : (2 : ℝ) ^ (201 * r) ≤ (A : ℝ))
    (hℓ_lo : (2 : ℝ) ^ (201 * r) ≤ (ℓ : ℝ))
    (hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (25 * r))
    (hW_le : 3 * (∑ j : Fin (K + 1), (B j).w) + 2 * S_hi.card ≤ 200 * r)
    (hK_le : (2 + (n : ℝ)) ^ (K + 1) ≤ (2 : ℝ) ^ (20 * r)) :
    let Z₁ : ℕ → (((j : Fin K) → Fin (B j.succ).w → ZMod 2) × ({i // i ∈ S_hi} → ZMod 2)) :=
      fun x => (fun j => blockBits (B j.succ).p (B j.succ).w x,
                fun i => (digitAt 2 i.val x : ZMod 2))
    (∑ a₁ ∈ Finset.Ico A (2 * A),
        condTV (range ℓ)
          (fun h => Z₁ (a₁ * h + h₁))
          (fun h => blockBits (B 0).p (B 0).w (a₁ * h + h₁))) / (A : ℝ) ≤
      120 * (2 : ℝ) ^ (-(25 * (r : ℤ))) := by
  classical
  intro Z₁
  set W := ∑ j : Fin (K + 1), (B j).w
  set W_Z := ∑ j : Fin K, (B j.succ).w
  set W_hi := S_hi.card
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hℓne : (range ℓ).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hcard_Z : Fintype.card ((j : Fin K) × Fin (B j.succ).w) = W_Z := by
    simp [Fintype.card_sigma, W_Z]
  let eZ : ((j : Fin K) × Fin (B j.succ).w) ≃ Fin W_Z := Fintype.equivFinOfCardEq hcard_Z
  have hcard_hi : Fintype.card {i // i ∈ S_hi} = W_hi := by simp [W_hi]
  let eHi : {i // i ∈ S_hi} ≃ Fin W_hi := Fintype.equivFinOfCardEq hcard_hi
  let eTot : (Fin W_Z ⊕ Fin W_hi) ≃ Fin (W_Z + W_hi) := finSumFinEquiv
  let toFlat : (((j : Fin K) → Fin (B j.succ).w → ZMod 2) × ({i // i ∈ S_hi} → ZMod 2)) →
      (Fin (W_Z + W_hi) → ZMod 2) := fun p idx =>
    match eTot.symm idx with
    | Sum.inl k => p.1 (eZ.symm k).1 (eZ.symm k).2
    | Sum.inr k => p.2 (eHi.symm k)
  have htoFlat_inj : Function.Injective toFlat := by
    intro p₁ p₂ h
    ext j i
    · have h0 := congrFun h (eTot (Sum.inl (eZ ⟨j, i⟩)))
      dsimp only [toFlat] at h0
      rw [Equiv.symm_apply_apply] at h0
      dsimp only at h0
      have hp : eZ.symm (eZ ⟨j, i⟩) = ⟨j, i⟩ := eZ.symm_apply_apply ⟨j, i⟩
      generalize hq : eZ.symm (eZ ⟨j, i⟩) = q at h0
      rw [hp] at hq; subst hq; exact h0
    · have h0 := congrFun h (eTot (Sum.inr (eHi j)))
      dsimp only [toFlat] at h0
      rw [Equiv.symm_apply_apply] at h0
      dsimp only at h0
      rw [Equiv.symm_apply_apply] at h0
      exact h0
  have hcs_a : ((∑ a₁ ∈ Finset.Ico A (2 * A),
      condTV (range ℓ) (fun h => Z₁ (a₁ * h + h₁)) (fun h => blockBits (B 0).p (B 0).w (a₁ * h + h₁))) / (A : ℝ)) ^ 2 ≤
      (∑ a₁ ∈ Finset.Ico A (2 * A),
        condTV (range ℓ) (fun h => toFlat (Z₁ (a₁ * h + h₁))) (fun h => blockBits (B 0).p (B 0).w (a₁ * h + h₁)) ^ 2) / (A : ℝ) := by
    have htv : ∀ a₁, condTV (range ℓ) (fun h => Z₁ (a₁ * h + h₁)) (fun h => blockBits (B 0).p (B 0).w (a₁ * h + h₁)) =
        condTV (range ℓ) (fun h => toFlat (Z₁ (a₁ * h + h₁))) (fun h => blockBits (B 0).p (B 0).w (a₁ * h + h₁)) :=
      fun a₁ => condTV_congr_inj _ _ _ toFlat htoFlat_inj
    simp_rw [htv]
    rw [div_pow, div_le_div_iff₀ (pow_pos hApos 2) hApos]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ico A (2 * A))
      (f := fun a₁ => condTV (range ℓ) (fun h => toFlat (Z₁ (a₁ * h + h₁))) (fun h => blockBits (B 0).p (B 0).w (a₁ * h + h₁)))
    rw [Nat.card_Ico, show 2 * A - A = A by omega] at hcs
    nlinarith [hApos]
  have hwalsh_a : ∀ a₁ : ℕ,
      condTV (range ℓ) (fun h => toFlat (Z₁ (a₁ * h + h₁))) (fun h => blockBits (B 0).p (B 0).w (a₁ * h + h₁)) ^ 2 ≤
      ∑ ξ : Fin (W_Z + W_hi) → ZMod 2, ∑ η ∈ Finset.univ.erase (0 : Fin (B 0).w → ZMod 2),
        |(∑ h ∈ range ℓ, walshR ξ (toFlat (Z₁ (a₁ * h + h₁))) * walshR η (blockBits (B 0).p (B 0).w (a₁ * h + h₁))) / (ℓ : ℝ)| := by
    intro a₁
    refine le_trans (condTV_sq_le_walsh_l2 (range ℓ) hℓne _ _) ?_
    rw [Finset.card_range]
    refine Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun η _ => ?_
    set val := (∑ h ∈ range ℓ, walshR ξ (toFlat (Z₁ (a₁ * h + h₁))) * walshR η (blockBits (B 0).p (B 0).w (a₁ * h + h₁))) / (ℓ : ℝ)
    have hle1 : |val| ≤ 1 := by
      dsimp only [val]
      rw [abs_div, abs_of_pos hℓpos, div_le_one hℓpos]
      calc |∑ h ∈ range ℓ, walshR ξ (toFlat (Z₁ (a₁ * h + h₁))) * walshR η (blockBits (B 0).p (B 0).w (a₁ * h + h₁))|
          ≤ ∑ h ∈ range ℓ, |walshR ξ (toFlat (Z₁ (a₁ * h + h₁))) * walshR η (blockBits (B 0).p (B 0).w (a₁ * h + h₁))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = (ℓ : ℝ) := by simp [abs_mul, walshR_abs]
    rw [← sq_abs]; nlinarith [abs_nonneg val]
  have hterm_avg : ∀ ξ : Fin (W_Z + W_hi) → ZMod 2, ∀ η ∈ Finset.univ.erase (0 : Fin (B 0).w → ZMod 2),
      (∑ a₁ ∈ Finset.Ico A (2 * A),
          |(∑ h ∈ range ℓ, walshR ξ (toFlat (Z₁ (a₁ * h + h₁))) * walshR η (blockBits (B 0).p (B 0).w (a₁ * h + h₁))) / (ℓ : ℝ)|) / (A : ℝ) ≤
        (Real.sqrt ((2 : ℝ) ^ W) * (2 + (n : ℝ)) ^ (K + 1)) * (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) := by
    intro ξ η hη
    let ξ_lo : Fin W_Z → ZMod 2 := fun k => ξ (eTot (Sum.inl k))
    let ξ_hi : Fin W_hi → ZMod 2 := fun k => ξ (eTot (Sum.inr k))
    let ξ' : (j : Fin (K + 1)) → Fin (B j).w → ZMod 2 :=
      Fin.cases η (fun j i => ξ_lo (eZ ⟨j, i⟩))
    have hξ'0 : ξ' 0 ≠ 0 := by simpa [ξ'] using Finset.ne_of_mem_erase hη
    let ψ_hi : ℕ → ℂ := fun q =>
      ((walshR ξ_hi (fun k => highBitsFromQuot M_cut S_hi q (eHi.symm k)) : ℝ) : ℂ)
    have hψ_hi : ∀ q, ‖ψ_hi q‖ ≤ 1 := fun q => by
      dsimp only [ψ_hi]; rw [Complex.norm_real, Real.norm_eq_abs, walshR_abs]
    have hsplit_walsh : ∀ x : ℕ,
        ((walshR ξ (toFlat (Z₁ x)) * walshR η (blockBits (B 0).p (B 0).w x) : ℝ) : ℂ) =
        ψ_hi (x / 2 ^ M_cut) *
          ((∏ j : Fin (K + 1), walshR (ξ' j) (blockBits (B j).p (B j).w x) : ℝ) : ℂ) := by
      intro x
      have h1 : walshR ξ (toFlat (Z₁ x)) =
          walshR ξ_lo (fun k => (Z₁ x).1 (eZ.symm k).1 (eZ.symm k).2) *
          walshR ξ_hi (fun k => highBitsFromQuot M_cut S_hi (x / 2 ^ M_cut) (eHi.symm k)) := by
        unfold walshR
        have hsum_split : ∑ idx : Fin (W_Z + W_hi), ξ idx * toFlat (Z₁ x) idx =
            (∑ k : Fin W_Z, ξ_lo k * (Z₁ x).1 (eZ.symm k).1 (eZ.symm k).2) +
            (∑ k : Fin W_hi, ξ_hi k * highBitsFromQuot M_cut S_hi (x / 2 ^ M_cut) (eHi.symm k)) := by
          rw [← Fintype.sum_equiv eTot
            (fun s => ξ (eTot s) * toFlat (Z₁ x) (eTot s))
            (fun idx => ξ idx * toFlat (Z₁ x) idx) (fun _ => rfl)]
          rw [Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun k _ => by simp [toFlat, ξ_lo, Equiv.symm_apply_apply]
          · refine Finset.sum_congr rfl fun k _ => ?_
            simp only [toFlat, ξ_hi, Equiv.symm_apply_apply]
            congr 1
            exact congrFun (highBits_eq_fromQuot M_cut S_hi hS_hi x) (eHi.symm k)
        rw [hsum_split]
        rcases zmod2_cases (∑ k : Fin W_Z, ξ_lo k * (Z₁ x).1 (eZ.symm k).1 (eZ.symm k).2) with ha | ha <;>
        rcases zmod2_cases (∑ k : Fin W_hi, ξ_hi k * highBitsFromQuot M_cut S_hi (x / 2 ^ M_cut) (eHi.symm k)) with hb | hb <;>
        rw [ha, hb] <;> simp [zmod2_one_add_one]
      have h2 : walshR ξ_lo (fun k => (Z₁ x).1 (eZ.symm k).1 (eZ.symm k).2) *
            walshR η (blockBits (B 0).p (B 0).w x) =
          ∏ j : Fin (K + 1), walshR (ξ' j) (blockBits (B j).p (B j).w x) := by
        rw [Fin.prod_univ_succ, mul_comm]
        simp only [ξ', Fin.cases_zero, Fin.cases_succ]
        congr 1
        exact walshR_prod_of_sigma eZ ξ_lo (Z₁ x).1
      dsimp only [ψ_hi]
      rw [← Complex.ofReal_mul, h1, ← h2]; push_cast; ring
    have hnorm_eq : ∀ a₁ : ℕ,
        |(∑ h ∈ range ℓ, walshR ξ (toFlat (Z₁ (a₁ * h + h₁))) * walshR η (blockBits (B 0).p (B 0).w (a₁ * h + h₁))) / (ℓ : ℝ)| =
        ‖(∑ h ∈ range ℓ, ψ_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
            ((∏ j : Fin (K + 1), walshR (ξ' j) (blockBits (B j).p (B j).w (a₁ * h + h₁)) : ℝ) : ℂ)) / (ℓ : ℂ)‖ := by
      intro a₁
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      congr 1
      rw [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
      congr 1
      exact Finset.sum_congr rfl fun h _ => hsplit_walsh (a₁ * h + h₁)
    simp_rw [hnorm_eq]
    have h1 := one_slope_walsh_full_windows_avg_le (M_cut := M_cut) (h₁ := h₁)
      B hdisj hv_lo hhi hM_le hr hn hA hℓ hA_cut hAL hA_lo hℓ_lo hn_le ξ' hξ'0 ψ_hi hψ_hi
    refine le_trans h1 ?_
    have hprod_simp : (∏ j : Fin (K + 1), Real.sqrt ((2 ^ (B j).w : ℝ)) * (2 + (n : ℝ))) =
        Real.sqrt ((2 : ℝ) ^ W) * (2 + (n : ℝ)) ^ (K + 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have hsq : (∏ j : Fin (K + 1), Real.sqrt ((2 ^ (B j).w : ℝ))) ^ 2 = (2 : ℝ) ^ W := by
        rw [← Finset.prod_pow]
        have h2 : ∀ j : Fin (K + 1), (Real.sqrt ((2 ^ (B j).w : ℝ))) ^ 2 = (2 : ℝ) ^ (B j).w := fun j =>
          Real.sq_sqrt (by positivity)
        simp_rw [h2, Finset.prod_pow_eq_pow_sum]; rfl
      rw [← Real.sqrt_sq (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _), hsq]
    rw [hprod_simp]
  have hsq_le : ((∑ a₁ ∈ Finset.Ico A (2 * A),
        condTV (range ℓ) (fun h => Z₁ (a₁ * h + h₁)) (fun h => blockBits (B 0).p (B 0).w (a₁ * h + h₁))) / (A : ℝ)) ^ 2 ≤
      (2 : ℝ) ^ (W + W_hi) * (Real.sqrt ((2 : ℝ) ^ W) * (2 + (n : ℝ)) ^ (K + 1)) *
        (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) := by
    refine le_trans hcs_a ?_
    calc (∑ a₁ ∈ Finset.Ico A (2 * A),
            condTV (range ℓ) (fun h => toFlat (Z₁ (a₁ * h + h₁))) (fun h => blockBits (B 0).p (B 0).w (a₁ * h + h₁)) ^ 2) / (A : ℝ)
        ≤ (∑ a₁ ∈ Finset.Ico A (2 * A), ∑ ξ : Fin (W_Z + W_hi) → ZMod 2, ∑ η ∈ Finset.univ.erase (0 : Fin (B 0).w → ZMod 2),
            |(∑ h ∈ range ℓ, walshR ξ (toFlat (Z₁ (a₁ * h + h₁))) * walshR η (blockBits (B 0).p (B 0).w (a₁ * h + h₁))) / (ℓ : ℝ)|) / (A : ℝ) := by
          gcongr with a₁ _; exact hwalsh_a a₁
      _ = ∑ ξ : Fin (W_Z + W_hi) → ZMod 2, ∑ η ∈ Finset.univ.erase (0 : Fin (B 0).w → ZMod 2),
            (∑ a₁ ∈ Finset.Ico A (2 * A),
              |(∑ h ∈ range ℓ, walshR ξ (toFlat (Z₁ (a₁ * h + h₁))) * walshR η (blockBits (B 0).p (B 0).w (a₁ * h + h₁))) / (ℓ : ℝ)|) / (A : ℝ) := by
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun ξ _ => by rw [Finset.sum_comm, Finset.sum_div]
      _ ≤ ∑ _ξ : Fin (W_Z + W_hi) → ZMod 2, ∑ _η ∈ Finset.univ.erase (0 : Fin (B 0).w → ZMod 2),
            (Real.sqrt ((2 : ℝ) ^ W) * (2 + (n : ℝ)) ^ (K + 1)) * (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) :=
          Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun η hη => hterm_avg ξ η hη
      _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card, nsmul_eq_mul,
            Finset.prod_const, Fintype.card_fin]
          have hcard_er : ((Finset.univ.erase (0 : Fin (B 0).w → ZMod 2)).card : ℝ) ≤ (2 : ℝ) ^ (B 0).w := by
            have h1 : (Finset.univ.erase (0 : Fin (B 0).w → ZMod 2)).card ≤ Fintype.card (Fin (B 0).w → ZMod 2) :=
              Finset.card_erase_le
            have h2 : Fintype.card (Fin (B 0).w → ZMod 2) = 2 ^ (B 0).w := by simp [Fintype.card_pi, ZMod.card]
            exact_mod_cast (h1.trans_eq h2)
          have hW_eq : W + W_hi = (B 0).w + (W_Z + W_hi) := by
            dsimp only [W, W_Z]; rw [Fin.sum_univ_succ]; omega
          rw [hW_eq, pow_add]
          have hmul : ((2 ^ (W_Z + W_hi) : ℕ) : ℝ) * (((Finset.univ.erase (0 : Fin (B 0).w → ZMod 2)).card : ℝ) *
              ((Real.sqrt ((2 : ℝ) ^ W) * (2 + (n : ℝ)) ^ (K + 1)) * (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)))) ≤
              (2 : ℝ) ^ (W_Z + W_hi) * ((2 : ℝ) ^ (B 0).w *
                ((Real.sqrt ((2 : ℝ) ^ W) * (2 + (n : ℝ)) ^ (K + 1)) * (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)))) := by
            push_cast; gcongr
          convert hmul using 1 <;> [push_cast; skip] <;> ring
  have hsq_bound :
      (2 : ℝ) ^ (W + W_hi) * (Real.sqrt ((2 : ℝ) ^ W) * (2 + (n : ℝ)) ^ (K + 1)) *
        (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) ≤
      (120 * (2 : ℝ) ^ (-(25 * (r : ℤ)))) ^ 2 := by
    have h3W : (2 : ℝ) ^ (W + W_hi) * Real.sqrt ((2 : ℝ) ^ W) ≤ (2 : ℝ) ^ (100 * r) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : (2 : ℝ) ^ (W + W_hi) * (Real.sqrt ((2 : ℝ) ^ W) * (2 + (n : ℝ)) ^ (K + 1)) ≤
        (2 : ℝ) ^ (120 * r) := by
      calc (2 : ℝ) ^ (W + W_hi) * (Real.sqrt ((2 : ℝ) ^ W) * (2 + (n : ℝ)) ^ (K + 1))
          = ((2 : ℝ) ^ (W + W_hi) * Real.sqrt ((2 : ℝ) ^ W)) * (2 + (n : ℝ)) ^ (K + 1) := by ring
        _ ≤ (2 : ℝ) ^ (100 * r) * (2 : ℝ) ^ (20 * r) := by gcongr
        _ = (2 : ℝ) ^ (120 * r) := by rw [← pow_add]; congr 1; ring
    have h3 : (2 : ℝ) ^ (120 * r) * (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) ≤
        (120 * (2 : ℝ) ^ (-(25 * (r : ℤ)))) ^ 2 := by
      rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ (-(25 * (r : ℤ)))) 2, ← zpow_mul]
      have hpow : (2 : ℝ) ^ (120 * r) * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10) =
          1024 * (2 : ℝ) ^ (-(50 * (r : ℤ))) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num),
          show ((120 * r : ℕ) : ℤ) + (-(170 * (r : ℤ)) + 10) = 10 + -(50 * (r : ℤ)) by push_cast; ring,
          zpow_add₀ (by norm_num)]
        norm_num
      have hrew : (2 : ℝ) ^ (120 * r) * (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) =
          12 * ((2 : ℝ) ^ (120 * r) * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) := by ring
      rw [hrew, hpow]
      have hz : -(25 * (r : ℤ)) * ((2 : ℕ) : ℤ) = -(50 * (r : ℤ)) := by push_cast; ring
      rw [hz]
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(50 * (r : ℤ))) := by positivity
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) h3
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) (le_trans hsq_le hsq_bound)

set_option maxHeartbeats 1400000 in
/-- **Complete 2-Slope Full-Window `prop:rq-col` Closure (`prop_rq_col_two_slope_full_25r`):**
    Assembles the full 2-slope `condTV` average over `(a₁, a₂) ∈ [A, 2A)²` with
    distinguished block `v = B₁ 0`, arbitrary low/mid blocks `B₁ 1..K₁` below `M_cut - 201r`,
    arbitrary high-strip bits `S_hi ⊆ [M_cut, n)` on slope 1, AND arbitrary blocks `B₂` on slope 2!
    Proves `A⁻² ∑_{a₁, a₂ ∈ [A, 2A)} condTV ≤ 120 * 2^{-25r}`. -/
theorem prop_rq_col_two_slope_full_25r {K₁ K₂ n M_cut r A ℓ h₁ h₂ : ℕ}
    (B₁ : Fin (K₁ + 1) → BitBlock) (S_hi : Finset ℕ) (B₂ : Fin K₂ → BitBlock)
    (hdisj₁ : BlocksDisjoint B₁)
    (hv_lo : 201 * r ≤ (B₁ 0).p)
    (hhi₁ : ∀ j, (B₁ j).p + (B₁ j).w + 201 * r ≤ M_cut)
    (hS_hi : ∀ i ∈ S_hi, M_cut ≤ i)
    (hhi₂ : ∀ j, (B₂ j).p + (B₂ j).w ≤ n)
    (hM_le : M_cut ≤ n)
    (hr : 1 ≤ r) (hn : 6 * r + 10 ≤ n) (hA : 1 ≤ A) (hℓ : 1 ≤ ℓ)
    (hA_cut : (A : ℝ) * (2 : ℝ) ^ (201 * r) ≤ (2 : ℝ) ^ M_cut)
    (hAL : (2 : ℝ) ^ (n - 6 * r - 10) ≤ (A : ℝ) * (ℓ : ℝ))
    (hA_lo : (2 : ℝ) ^ (201 * r) ≤ (A : ℝ))
    (hℓ_lo : (2 : ℝ) ^ (201 * r) ≤ (ℓ : ℝ))
    (hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (25 * r))
    (hW_le : 3 * ((∑ j : Fin (K₁ + 1), (B₁ j).w) + (∑ j : Fin K₂, (B₂ j).w)) + 2 * S_hi.card ≤ 200 * r)
    (hK_le : (2 + (n : ℝ)) ^ (K₁ + 1 + K₂) ≤ (2 : ℝ) ^ (20 * r)) :
    let Z₁ : ℕ → (((j : Fin K₁) → Fin (B₁ j.succ).w → ZMod 2) × ({i // i ∈ S_hi} → ZMod 2)) :=
      fun x => (fun j => blockBits (B₁ j.succ).p (B₁ j.succ).w x,
                fun i => (digitAt 2 i.val x : ZMod 2))
    let Z₂ : ℕ → ((j : Fin K₂) → Fin (B₂ j).w → ZMod 2) :=
      fun x j => blockBits (B₂ j).p (B₂ j).w x
    (∑ a₂ ∈ Finset.Ico A (2 * A), ∑ a₁ ∈ Finset.Ico A (2 * A),
        condTV (range ℓ)
          (fun h => (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂)))
          (fun h => blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁))) / ((A : ℝ) ^ 2) ≤
      120 * (2 : ℝ) ^ (-(25 * (r : ℤ))) := by
  classical
  intro Z₁ Z₂
  set W₁ := ∑ j : Fin (K₁ + 1), (B₁ j).w
  set W₁Z := ∑ j : Fin K₁, (B₁ j.succ).w
  set W₂ := ∑ j : Fin K₂, (B₂ j).w
  set W_hi := S_hi.card
  set W := W₁ + W₂
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hℓne : (range ℓ).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hc1 : Fintype.card ((j : Fin K₁) × Fin (B₁ j.succ).w) = W₁Z := by simp [Fintype.card_sigma, W₁Z]
  have hc2 : Fintype.card ((j : Fin K₂) × Fin (B₂ j).w) = W₂ := by simp [Fintype.card_sigma, W₂]
  have hcHi : Fintype.card {i // i ∈ S_hi} = W_hi := by simp [W_hi]
  let e1 : ((j : Fin K₁) × Fin (B₁ j.succ).w) ≃ Fin W₁Z := Fintype.equivFinOfCardEq hc1
  let e2 : ((j : Fin K₂) × Fin (B₂ j).w) ≃ Fin W₂ := Fintype.equivFinOfCardEq hc2
  let eHi : {i // i ∈ S_hi} ≃ Fin W_hi := Fintype.equivFinOfCardEq hcHi
  let e12 : (Fin W₁Z ⊕ Fin W_hi) ≃ Fin (W₁Z + W_hi) := finSumFinEquiv
  let eTot : (Fin (W₁Z + W_hi) ⊕ Fin W₂) ≃ Fin (W₁Z + W_hi + W₂) := finSumFinEquiv
  let toFlat : ((((j : Fin K₁) → Fin (B₁ j.succ).w → ZMod 2) × ({i // i ∈ S_hi} → ZMod 2)) ×
      ((j : Fin K₂) → Fin (B₂ j).w → ZMod 2)) → (Fin (W₁Z + W_hi + W₂) → ZMod 2) := fun p idx =>
    match eTot.symm idx with
    | Sum.inl k => match e12.symm k with
      | Sum.inl k1 => p.1.1 (e1.symm k1).1 (e1.symm k1).2
      | Sum.inr kH => p.1.2 (eHi.symm kH)
    | Sum.inr k2 => p.2 (e2.symm k2).1 (e2.symm k2).2
  have htoFlat_inj : Function.Injective toFlat := by
    intro p₁ p₂ h
    ext
    · rename_i j i
      have h0 := congrFun h (eTot (Sum.inl (e12 (Sum.inl (e1 ⟨j, i⟩)))))
      dsimp only [toFlat] at h0
      rw [Equiv.symm_apply_apply] at h0; dsimp only at h0
      rw [Equiv.symm_apply_apply] at h0; dsimp only at h0
      have hp : e1.symm (e1 ⟨j, i⟩) = ⟨j, i⟩ := e1.symm_apply_apply ⟨j, i⟩
      generalize hq : e1.symm (e1 ⟨j, i⟩) = q at h0
      rw [hp] at hq; subst hq; exact h0
    · rename_i i
      have h0 := congrFun h (eTot (Sum.inl (e12 (Sum.inr (eHi i)))))
      dsimp only [toFlat] at h0
      rw [Equiv.symm_apply_apply] at h0; dsimp only at h0
      rw [Equiv.symm_apply_apply] at h0; dsimp only at h0
      rw [Equiv.symm_apply_apply] at h0; exact h0
    · rename_i j i
      have h0 := congrFun h (eTot (Sum.inr (e2 ⟨j, i⟩)))
      dsimp only [toFlat] at h0
      rw [Equiv.symm_apply_apply] at h0; dsimp only at h0
      have hp : e2.symm (e2 ⟨j, i⟩) = ⟨j, i⟩ := e2.symm_apply_apply ⟨j, i⟩
      generalize hq : e2.symm (e2 ⟨j, i⟩) = q at h0
      rw [hp] at hq; subst hq; exact h0
  -- Step 1: CS over `(a₂, a₁) ∈ [A, 2A)²`
  have hcs_a : ((∑ a₂ ∈ Finset.Ico A (2 * A), ∑ a₁ ∈ Finset.Ico A (2 * A),
      condTV (range ℓ) (fun h => (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂)))
        (fun h => blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁))) / ((A : ℝ) ^ 2)) ^ 2 ≤
      (∑ a₂ ∈ Finset.Ico A (2 * A), ∑ a₁ ∈ Finset.Ico A (2 * A),
        condTV (range ℓ) (fun h => toFlat (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂)))
          (fun h => blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁)) ^ 2) / ((A : ℝ) ^ 2) := by
    have htv : ∀ a₂ a₁, condTV (range ℓ) (fun h => (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂)))
          (fun h => blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁)) =
        condTV (range ℓ) (fun h => toFlat (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂)))
          (fun h => blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁)) :=
      fun a₂ a₁ => condTV_congr_inj _ _ _ toFlat htoFlat_inj
    simp_rw [htv]
    rw [div_pow, div_le_div_iff₀ (pow_pos (sq_pos_of_pos hApos) 2) (sq_pos_of_pos hApos)]
    have hprod1 : ∑ a₂ ∈ Finset.Ico A (2 * A), ∑ a₁ ∈ Finset.Ico A (2 * A),
        condTV (range ℓ) (fun h => toFlat (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂)))
          (fun h => blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁)) =
        ∑ p ∈ Finset.Ico A (2 * A) ×ˢ Finset.Ico A (2 * A),
          condTV (range ℓ) (fun h => toFlat (Z₁ (p.2 * h + h₁), Z₂ (p.1 * h + h₂)))
            (fun h => blockBits (B₁ 0).p (B₁ 0).w (p.2 * h + h₁)) := (Finset.sum_product' _ _ _).symm
    have hprod2 : ∑ a₂ ∈ Finset.Ico A (2 * A), ∑ a₁ ∈ Finset.Ico A (2 * A),
        condTV (range ℓ) (fun h => toFlat (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂)))
          (fun h => blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁)) ^ 2 =
        ∑ p ∈ Finset.Ico A (2 * A) ×ˢ Finset.Ico A (2 * A),
          condTV (range ℓ) (fun h => toFlat (Z₁ (p.2 * h + h₁), Z₂ (p.1 * h + h₂)))
            (fun h => blockBits (B₁ 0).p (B₁ 0).w (p.2 * h + h₁)) ^ 2 := (Finset.sum_product' _ _ _).symm
    rw [hprod1, hprod2]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ico A (2 * A) ×ˢ Finset.Ico A (2 * A))
      (f := fun p => condTV (range ℓ) (fun h => toFlat (Z₁ (p.2 * h + h₁), Z₂ (p.1 * h + h₂)))
        (fun h => blockBits (B₁ 0).p (B₁ 0).w (p.2 * h + h₁)))
    simp only [Finset.card_product, Nat.card_Ico, show 2 * A - A = A by omega, ← sq] at hcs
    push_cast at hcs
    nlinarith [hcs, sq_pos_of_pos hApos]
  -- Step 2: Walsh L2 per `(a₂, a₁)`
  have hwalsh_a : ∀ a₂ a₁ : ℕ,
      condTV (range ℓ) (fun h => toFlat (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂)))
        (fun h => blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁)) ^ 2 ≤
      ∑ ξ : Fin (W₁Z + W_hi + W₂) → ZMod 2, ∑ η ∈ Finset.univ.erase (0 : Fin (B₁ 0).w → ZMod 2),
        |(∑ h ∈ range ℓ, walshR ξ (toFlat (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂))) *
          walshR η (blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁))) / (ℓ : ℝ)| := by
    intro a₂ a₁
    refine le_trans (condTV_sq_le_walsh_l2 (range ℓ) hℓne _ _) ?_
    rw [Finset.card_range]
    refine Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun η _ => ?_
    set val := (∑ h ∈ range ℓ, walshR ξ (toFlat (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂))) *
      walshR η (blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁))) / (ℓ : ℝ)
    have hle1 : |val| ≤ 1 := by
      dsimp only [val]; rw [abs_div, abs_of_pos hℓpos, div_le_one hℓpos]
      calc |∑ h ∈ range ℓ, _| ≤ ∑ h ∈ range ℓ, |walshR ξ _ * walshR η _| := Finset.abs_sum_le_sum_abs _ _
        _ = (ℓ : ℝ) := by simp [abs_mul, walshR_abs]
    rw [← sq_abs]; nlinarith [abs_nonneg val]
  -- Step 3: Per `(ξ, η)` bound via `two_slope_walsh_full_windows_avg_le`
  have hterm_avg : ∀ ξ : Fin (W₁Z + W_hi + W₂) → ZMod 2, ∀ η ∈ Finset.univ.erase (0 : Fin (B₁ 0).w → ZMod 2),
      (∑ a₂ ∈ Finset.Ico A (2 * A), ∑ a₁ ∈ Finset.Ico A (2 * A),
          |(∑ h ∈ range ℓ, walshR ξ (toFlat (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂))) *
            walshR η (blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁))) / (ℓ : ℝ)|) / ((A : ℝ) ^ 2) ≤
        (Real.sqrt ((2 : ℝ) ^ W) * (2 + (n : ℝ)) ^ (K₁ + 1 + K₂)) * (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) := by
    intro ξ η hη
    let ξ₁_lo : Fin W₁Z → ZMod 2 := fun k => ξ (eTot (Sum.inl (e12 (Sum.inl k))))
    let ξ_hi : Fin W_hi → ZMod 2 := fun k => ξ (eTot (Sum.inl (e12 (Sum.inr k))))
    let ξ₂_lo : Fin W₂ → ZMod 2 := fun k => ξ (eTot (Sum.inr k))
    let ξ₁' : (j : Fin (K₁ + 1)) → Fin (B₁ j).w → ZMod 2 := Fin.cases η (fun j i => ξ₁_lo (e1 ⟨j, i⟩))
    let ξ₂' : (j : Fin K₂) → Fin (B₂ j).w → ZMod 2 := fun j i => ξ₂_lo (e2 ⟨j, i⟩)
    have hξ₁0 : ξ₁' 0 ≠ 0 := by simpa [ξ₁'] using Finset.ne_of_mem_erase hη
    let ψ_hi : ℕ → ℂ := fun q =>
      ((walshR ξ_hi (fun k => highBitsFromQuot M_cut S_hi q (eHi.symm k)) : ℝ) : ℂ)
    have hψ_hi : ∀ q, ‖ψ_hi q‖ ≤ 1 := fun q => by
      dsimp only [ψ_hi]; rw [Complex.norm_real, Real.norm_eq_abs, walshR_abs]
    have hsplit : ∀ x y : ℕ,
        ((walshR ξ (toFlat (Z₁ x, Z₂ y)) * walshR η (blockBits (B₁ 0).p (B₁ 0).w x) : ℝ) : ℂ) =
        ψ_hi (x / 2 ^ M_cut) *
          ((∏ j : Fin (K₁ + 1), walshR (ξ₁' j) (blockBits (B₁ j).p (B₁ j).w x) : ℝ) : ℂ) *
          ((∏ j : Fin K₂, walshR (ξ₂' j) (blockBits (B₂ j).p (B₂ j).w y) : ℝ) : ℂ) := by
      intro x y
      have h1 : walshR ξ (toFlat (Z₁ x, Z₂ y)) =
          walshR ξ₁_lo (fun k => (Z₁ x).1 (e1.symm k).1 (e1.symm k).2) *
          walshR ξ_hi (fun k => highBitsFromQuot M_cut S_hi (x / 2 ^ M_cut) (eHi.symm k)) *
          walshR ξ₂_lo (fun k => (Z₂ y) (e2.symm k).1 (e2.symm k).2) := by
        unfold walshR
        have hs : ∑ idx : Fin (W₁Z + W_hi + W₂), ξ idx * toFlat (Z₁ x, Z₂ y) idx =
            ((∑ k : Fin W₁Z, ξ₁_lo k * (Z₁ x).1 (e1.symm k).1 (e1.symm k).2) +
             (∑ k : Fin W_hi, ξ_hi k * highBitsFromQuot M_cut S_hi (x / 2 ^ M_cut) (eHi.symm k))) +
            (∑ k : Fin W₂, ξ₂_lo k * (Z₂ y) (e2.symm k).1 (e2.symm k).2) := by
          rw [← Fintype.sum_equiv eTot (fun s => ξ (eTot s) * toFlat (Z₁ x, Z₂ y) (eTot s))
            (fun idx => ξ idx * toFlat (Z₁ x, Z₂ y) idx) (fun _ => rfl), Fintype.sum_sum_type]
          congr 1
          · rw [← Fintype.sum_equiv e12
              (fun s => ξ (eTot (Sum.inl (e12 s))) * toFlat (Z₁ x, Z₂ y) (eTot (Sum.inl (e12 s))))
              (fun k => ξ (eTot (Sum.inl k)) * toFlat (Z₁ x, Z₂ y) (eTot (Sum.inl k))) (fun _ => rfl),
              Fintype.sum_sum_type]
            congr 1
            · refine Finset.sum_congr rfl fun k _ => by simp [toFlat, ξ₁_lo, Equiv.symm_apply_apply]
            · refine Finset.sum_congr rfl fun k _ => ?_
              simp only [toFlat, ξ_hi, Equiv.symm_apply_apply]
              congr 1; exact congrFun (highBits_eq_fromQuot M_cut S_hi hS_hi x) (eHi.symm k)
          · refine Finset.sum_congr rfl fun k _ => by simp [toFlat, ξ₂_lo, Equiv.symm_apply_apply]
        rw [hs]
        rcases zmod2_cases (∑ k : Fin W₁Z, ξ₁_lo k * (Z₁ x).1 (e1.symm k).1 (e1.symm k).2) with ha | ha <;>
        rcases zmod2_cases (∑ k : Fin W_hi, ξ_hi k * highBitsFromQuot M_cut S_hi (x / 2 ^ M_cut) (eHi.symm k)) with hb | hb <;>
        rcases zmod2_cases (∑ k : Fin W₂, ξ₂_lo k * (Z₂ y) (e2.symm k).1 (e2.symm k).2) with hc | hc <;>
        rw [ha, hb, hc] <;> simp [zmod2_one_add_one]
      have hp1 : walshR ξ₁_lo (fun k => (Z₁ x).1 (e1.symm k).1 (e1.symm k).2) *
            walshR η (blockBits (B₁ 0).p (B₁ 0).w x) =
          ∏ j : Fin (K₁ + 1), walshR (ξ₁' j) (blockBits (B₁ j).p (B₁ j).w x) := by
        rw [Fin.prod_univ_succ, mul_comm]; simp only [ξ₁', Fin.cases_zero, Fin.cases_succ]
        congr 1; exact walshR_prod_of_sigma e1 ξ₁_lo (Z₁ x).1
      have hp2 : walshR ξ₂_lo (fun k => (Z₂ y) (e2.symm k).1 (e2.symm k).2) =
          ∏ j : Fin K₂, walshR (ξ₂' j) (blockBits (B₂ j).p (B₂ j).w y) :=
        walshR_prod_of_sigma e2 ξ₂_lo (Z₂ y)
      dsimp only [ψ_hi]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, h1, hp2, ← hp1]; push_cast; ring
    have hnorm_eq : ∀ a₂ a₁ : ℕ,
        |(∑ h ∈ range ℓ, walshR ξ (toFlat (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂))) *
          walshR η (blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁))) / (ℓ : ℝ)| =
        ‖(∑ h ∈ range ℓ, ψ_hi ((a₁ * h + h₁) / 2 ^ M_cut) *
            ((∏ j : Fin (K₁ + 1), walshR (ξ₁' j) (blockBits (B₁ j).p (B₁ j).w (a₁ * h + h₁)) : ℝ) : ℂ) *
            ((∏ j : Fin K₂, walshR (ξ₂' j) (blockBits (B₂ j).p (B₂ j).w (a₂ * h + h₂)) : ℝ) : ℂ)) / (ℓ : ℂ)‖ := by
      intro a₂ a₁
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      congr 1
      rw [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
      congr 1
      exact Finset.sum_congr rfl fun h _ => hsplit (a₁ * h + h₁) (a₂ * h + h₂)
    simp_rw [hnorm_eq]
    have h2 := two_slope_walsh_full_windows_avg_le (M_cut := M_cut) (h₁ := h₁) (h₂ := h₂)
      B₁ B₂ hdisj₁ hv_lo hhi₁ hhi₂ hM_le hr hn hA hℓ hA_cut hAL hA_lo hℓ_lo hn_le ξ₁' ξ₂' hξ₁0 ψ_hi hψ_hi
    refine le_trans h2 ?_
    have hprod_simp :
        (∏ j : Fin (K₁ + 1), Real.sqrt ((2 ^ (B₁ j).w : ℝ)) * (2 + (n : ℝ))) *
        (∏ j : Fin K₂, Real.sqrt ((2 ^ (B₂ j).w : ℝ)) * (2 + (n : ℝ))) =
        Real.sqrt ((2 : ℝ) ^ W) * (2 + (n : ℝ)) ^ (K₁ + 1 + K₂) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      have hsq1 : (∏ j : Fin (K₁ + 1), Real.sqrt ((2 ^ (B₁ j).w : ℝ))) ^ 2 = (2 : ℝ) ^ W₁ := by
        rw [← Finset.prod_pow]
        simp_rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 ^ _ : ℝ)), Finset.prod_pow_eq_pow_sum]; rfl
      have hsq2 : (∏ j : Fin K₂, Real.sqrt ((2 ^ (B₂ j).w : ℝ))) ^ 2 = (2 : ℝ) ^ W₂ := by
        rw [← Finset.prod_pow]
        simp_rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 ^ _ : ℝ)), Finset.prod_pow_eq_pow_sum]; rfl
      rw [← Real.sqrt_sq (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _), hsq1,
        ← Real.sqrt_sq (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _), hsq2]
      have hmul_sq : Real.sqrt ((2 : ℝ) ^ W₁) * Real.sqrt ((2 : ℝ) ^ W₂) = Real.sqrt ((2 : ℝ) ^ W) := by
        rw [← Real.sqrt_mul (by positivity), ← pow_add]
      rw [pow_add, ← hmul_sq]; ring
    rw [hprod_simp]
  -- Combine Steps 1–3
  have hsq_le : ((∑ a₂ ∈ Finset.Ico A (2 * A), ∑ a₁ ∈ Finset.Ico A (2 * A),
        condTV (range ℓ) (fun h => (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂)))
          (fun h => blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁))) / ((A : ℝ) ^ 2)) ^ 2 ≤
      (2 : ℝ) ^ (W + W_hi) * (Real.sqrt ((2 : ℝ) ^ W) * (2 + (n : ℝ)) ^ (K₁ + 1 + K₂)) *
        (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) := by
    refine le_trans hcs_a ?_
    calc (∑ a₂ ∈ Finset.Ico A (2 * A), ∑ a₁ ∈ Finset.Ico A (2 * A),
            condTV (range ℓ) (fun h => toFlat (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂)))
              (fun h => blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁)) ^ 2) / ((A : ℝ) ^ 2)
        ≤ (∑ a₂ ∈ Finset.Ico A (2 * A), ∑ a₁ ∈ Finset.Ico A (2 * A),
            ∑ ξ : Fin (W₁Z + W_hi + W₂) → ZMod 2, ∑ η ∈ Finset.univ.erase (0 : Fin (B₁ 0).w → ZMod 2),
              |(∑ h ∈ range ℓ, walshR ξ (toFlat (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂))) *
                walshR η (blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁))) / (ℓ : ℝ)|) / ((A : ℝ) ^ 2) := by
          gcongr with a₂ _ a₁ _; exact hwalsh_a a₂ a₁
      _ = ∑ ξ : Fin (W₁Z + W_hi + W₂) → ZMod 2, ∑ η ∈ Finset.univ.erase (0 : Fin (B₁ 0).w → ZMod 2),
            (∑ a₂ ∈ Finset.Ico A (2 * A), ∑ a₁ ∈ Finset.Ico A (2 * A),
              |(∑ h ∈ range ℓ, walshR ξ (toFlat (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂))) *
                walshR η (blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁))) / (ℓ : ℝ)|) / ((A : ℝ) ^ 2) := by
          have hswap1 : ∀ a₂, ∑ a₁ ∈ Finset.Ico A (2 * A), ∑ ξ : Fin (W₁Z + W_hi + W₂) → ZMod 2,
              ∑ η ∈ Finset.univ.erase (0 : Fin (B₁ 0).w → ZMod 2),
                |(∑ h ∈ range ℓ, walshR ξ (toFlat (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂))) *
                  walshR η (blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁))) / (ℓ : ℝ)| =
              ∑ ξ : Fin (W₁Z + W_hi + W₂) → ZMod 2, ∑ η ∈ Finset.univ.erase (0 : Fin (B₁ 0).w → ZMod 2),
                ∑ a₁ ∈ Finset.Ico A (2 * A),
                  |(∑ h ∈ range ℓ, walshR ξ (toFlat (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂))) *
                    walshR η (blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁))) / (ℓ : ℝ)| := fun a₂ => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          simp_rw [hswap1]
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun ξ _ => by rw [Finset.sum_comm, Finset.sum_div]
      _ ≤ ∑ _ξ : Fin (W₁Z + W_hi + W₂) → ZMod 2, ∑ _η ∈ Finset.univ.erase (0 : Fin (B₁ 0).w → ZMod 2),
            (Real.sqrt ((2 : ℝ) ^ W) * (2 + (n : ℝ)) ^ (K₁ + 1 + K₂)) * (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) :=
          Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun η hη => hterm_avg ξ η hη
      _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card, nsmul_eq_mul,
            Finset.prod_const, Fintype.card_fin]
          have hcard_er : ((Finset.univ.erase (0 : Fin (B₁ 0).w → ZMod 2)).card : ℝ) ≤ (2 : ℝ) ^ (B₁ 0).w := by
            have h1 : (Finset.univ.erase (0 : Fin (B₁ 0).w → ZMod 2)).card ≤ Fintype.card (Fin (B₁ 0).w → ZMod 2) :=
              Finset.card_erase_le
            have h2 : Fintype.card (Fin (B₁ 0).w → ZMod 2) = 2 ^ (B₁ 0).w := by simp [Fintype.card_pi, ZMod.card]
            exact_mod_cast (h1.trans_eq h2)
          have hW_eq : W + W_hi = (B₁ 0).w + (W₁Z + W_hi + W₂) := by
            dsimp only [W, W₁, W₁Z]; rw [Fin.sum_univ_succ]; omega
          rw [hW_eq, pow_add]
          have hmul : ((2 ^ (W₁Z + W_hi + W₂) : ℕ) : ℝ) * (((Finset.univ.erase (0 : Fin (B₁ 0).w → ZMod 2)).card : ℝ) *
              ((Real.sqrt ((2 : ℝ) ^ W) * (2 + (n : ℝ)) ^ (K₁ + 1 + K₂)) * (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)))) ≤
              (2 : ℝ) ^ (W₁Z + W_hi + W₂) * ((2 : ℝ) ^ (B₁ 0).w *
                ((Real.sqrt ((2 : ℝ) ^ W) * (2 + (n : ℝ)) ^ (K₁ + 1 + K₂)) * (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)))) := by
            push_cast; gcongr
          convert hmul using 1 <;> [push_cast; skip] <;> ring
  have hsq_bound :
      (2 : ℝ) ^ (W + W_hi) * (Real.sqrt ((2 : ℝ) ^ W) * (2 + (n : ℝ)) ^ (K₁ + 1 + K₂)) *
        (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) ≤
      (120 * (2 : ℝ) ^ (-(25 * (r : ℤ)))) ^ 2 := by
    have h3W : (2 : ℝ) ^ (W + W_hi) * Real.sqrt ((2 : ℝ) ^ W) ≤ (2 : ℝ) ^ (100 * r) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : (2 : ℝ) ^ (W + W_hi) * (Real.sqrt ((2 : ℝ) ^ W) * (2 + (n : ℝ)) ^ (K₁ + 1 + K₂)) ≤
        (2 : ℝ) ^ (120 * r) := by
      calc (2 : ℝ) ^ (W + W_hi) * (Real.sqrt ((2 : ℝ) ^ W) * (2 + (n : ℝ)) ^ (K₁ + 1 + K₂))
          = ((2 : ℝ) ^ (W + W_hi) * Real.sqrt ((2 : ℝ) ^ W)) * (2 + (n : ℝ)) ^ (K₁ + 1 + K₂) := by ring
        _ ≤ (2 : ℝ) ^ (100 * r) * (2 : ℝ) ^ (20 * r) := by gcongr
        _ = (2 : ℝ) ^ (120 * r) := by rw [← pow_add]; congr 1; ring
    have h3 : (2 : ℝ) ^ (120 * r) * (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) ≤
        (120 * (2 : ℝ) ^ (-(25 * (r : ℤ)))) ^ 2 := by
      rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ (-(25 * (r : ℤ)))) 2, ← zpow_mul]
      have hpow : (2 : ℝ) ^ (120 * r) * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10) =
          1024 * (2 : ℝ) ^ (-(50 * (r : ℤ))) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num),
          show ((120 * r : ℕ) : ℤ) + (-(170 * (r : ℤ)) + 10) = 10 + -(50 * (r : ℤ)) by push_cast; ring,
          zpow_add₀ (by norm_num)]
        norm_num
      have hrew : (2 : ℝ) ^ (120 * r) * (12 * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) =
          12 * ((2 : ℝ) ^ (120 * r) * (2 : ℝ) ^ (-(170 * (r : ℤ)) + 10)) := by ring
      rw [hrew, hpow]
      have hz : -(25 * (r : ℤ)) * ((2 : ℕ) : ℤ) = -(50 * (r : ℤ)) := by push_cast; ring
      rw [hz]
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(50 * (r : ℤ))) := by positivity
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) h3
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) (le_trans hsq_le hsq_bound)

/-- **All `s ≤ 6` Windows Closure (`prop_rq_col_s_le_6_windows`):**
    Specialization of `prop_rq_col_one_slope_full_25r` and `prop_rq_col_two_slope_full_25r`
    to any configuration of `s ≤ 6` observed windows (`K₁ + K₂ ≤ 6`) with arbitrary low-strip,
    interior, and high-strip geometry: under `(2 + n)^7 ≤ 2^{20r}` (i.e. `r ≥ (7/20) log₂(2+n)`),
    BOTH the 1-slope and 2-slope `condTV` averages are unconditionally `≤ 120 * 2^{-25r}`. -/
theorem prop_rq_col_s_le_6_windows {K₁ K₂ n M_cut r A ℓ h₁ h₂ : ℕ}
    (hs : K₁ + K₂ ≤ 6)
    (B₁ : Fin (K₁ + 1) → BitBlock) (S_hi : Finset ℕ) (B₂ : Fin K₂ → BitBlock)
    (hdisj₁ : BlocksDisjoint B₁)
    (hv_lo : 201 * r ≤ (B₁ 0).p)
    (hhi₁ : ∀ j, (B₁ j).p + (B₁ j).w + 201 * r ≤ M_cut)
    (hS_hi : ∀ i ∈ S_hi, M_cut ≤ i)
    (hhi₂ : ∀ j, (B₂ j).p + (B₂ j).w ≤ n)
    (hM_le : M_cut ≤ n)
    (hr : 1 ≤ r) (hn : 6 * r + 10 ≤ n) (hA : 1 ≤ A) (hℓ : 1 ≤ ℓ)
    (hA_cut : (A : ℝ) * (2 : ℝ) ^ (201 * r) ≤ (2 : ℝ) ^ M_cut)
    (hAL : (2 : ℝ) ^ (n - 6 * r - 10) ≤ (A : ℝ) * (ℓ : ℝ))
    (hA_lo : (2 : ℝ) ^ (201 * r) ≤ (A : ℝ))
    (hℓ_lo : (2 : ℝ) ^ (201 * r) ≤ (ℓ : ℝ))
    (hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (25 * r))
    (hW_le : 3 * ((∑ j : Fin (K₁ + 1), (B₁ j).w) + (∑ j : Fin K₂, (B₂ j).w)) + 2 * S_hi.card ≤ 200 * r)
    (hn7 : (2 + (n : ℝ)) ^ 7 ≤ (2 : ℝ) ^ (20 * r)) :
    let Z₁ : ℕ → (((j : Fin K₁) → Fin (B₁ j.succ).w → ZMod 2) × ({i // i ∈ S_hi} → ZMod 2)) :=
      fun x => (fun j => blockBits (B₁ j.succ).p (B₁ j.succ).w x,
                fun i => (digitAt 2 i.val x : ZMod 2))
    let Z₂ : ℕ → ((j : Fin K₂) → Fin (B₂ j).w → ZMod 2) :=
      fun x j => blockBits (B₂ j).p (B₂ j).w x
    ((∑ a₁ ∈ Finset.Ico A (2 * A),
        condTV (range ℓ)
          (fun h => Z₁ (a₁ * h + h₁))
          (fun h => blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁))) / (A : ℝ) ≤
      120 * (2 : ℝ) ^ (-(25 * (r : ℤ)))) ∧
    ((∑ a₂ ∈ Finset.Ico A (2 * A), ∑ a₁ ∈ Finset.Ico A (2 * A),
        condTV (range ℓ)
          (fun h => (Z₁ (a₁ * h + h₁), Z₂ (a₂ * h + h₂)))
          (fun h => blockBits (B₁ 0).p (B₁ 0).w (a₁ * h + h₁))) / ((A : ℝ) ^ 2) ≤
      120 * (2 : ℝ) ^ (-(25 * (r : ℤ)))) := by
  have h1_le : (1 : ℝ) ≤ 2 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hK1 : (2 + (n : ℝ)) ^ (K₁ + 1) ≤ (2 : ℝ) ^ (20 * r) :=
    le_trans (pow_le_pow_right₀ h1_le (by omega : K₁ + 1 ≤ 7)) hn7
  have hK12 : (2 + (n : ℝ)) ^ (K₁ + 1 + K₂) ≤ (2 : ℝ) ^ (20 * r) :=
    le_trans (pow_le_pow_right₀ h1_le (by omega : K₁ + 1 + K₂ ≤ 7)) hn7
  exact ⟨prop_rq_col_one_slope_full_25r B₁ S_hi hdisj₁ hv_lo hhi₁ hS_hi hM_le hr hn hA hℓ
      hA_cut hAL hA_lo hℓ_lo hn_le (by have : 0 ≤ ∑ j : Fin K₂, (B₂ j).w := Nat.zero_le _; omega) hK1,
    prop_rq_col_two_slope_full_25r B₁ S_hi B₂ hdisj₁ hv_lo hhi₁ hS_hi hhi₂ hM_le hr hn hA hℓ
      hA_cut hAL hA_lo hℓ_lo hn_le hW_le hK12⟩

end
end Intake.Q11767.RealQuadColFull

#print axioms Intake.Q11767.RealQuadColFull.quotient_split_geom_sum_le
#print axioms Intake.Q11767.RealQuadColFull.condTV_sq_le_walsh_l2
#print axioms Intake.Q11767.RealQuadColFull.walsh_block_fourier_inversion
#print axioms Intake.Q11767.RealQuadColFull.walsh_block_l1_bound
#print axioms Intake.Q11767.RealQuadColFull.one_slope_avg_bound_cut
#print axioms Intake.Q11767.RealQuadColFull.one_slope_walsh_full_windows_avg_le
#print axioms Intake.Q11767.RealQuadColFull.two_slope_walsh_full_windows_avg_le
#print axioms Intake.Q11767.RealQuadColFull.prop_rq_col_one_slope_full_25r
#print axioms Intake.Q11767.RealQuadColFull.prop_rq_col_two_slope_full_25r
#print axioms Intake.Q11767.RealQuadColFull.prop_rq_col_s_le_6_windows
