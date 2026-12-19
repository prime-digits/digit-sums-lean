import Mathlib
import DigitSums.H1A.Sampler

/-!
# Fourier mass of intervals and separation of carry indicators (`ColumnFourier`)

Paper 1 v4.3 `prop:sampler`, `P1v43.tex` l. 415: "Splitting the wrap quotient and, at each fixed
block start `p`, the carry quotient by `2^p` turns each indicator into a cyclic interval on a
group of size `J`, whose normalized Fourier mass is `O(1 + log J)` and separates over the
operands."

* `interval_dft_mass`: `∑_{h<Q} |\hat 1_{[a,b)}(h)| ≤ 2 + log Q` for `[a,b) ⊆ [0,Q)`.
* `interval_indicator_separates`: if `x = c + ∑_i y_i < Q` then
  `1_{[a,b)}(x) = ∑_{h<Q} \hat 1_{[a,b)}(h) e(hc/Q) ∏_i e(h y_i/Q)` — one-operand phases.
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators ComplexConjugate

noncomputable section

/-- Indicator of `[a, b)` on `ℕ`. -/
def ind (a b : ℕ) : ℕ → ℂ := fun x => if a ≤ x ∧ x < b then 1 else 0

lemma distInt_eq_min {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : distInt θ = min θ (1 - θ) := by
  unfold distInt
  rw [round_eq]
  rcases lt_or_ge θ (1 / 2) with hθ | hθ
  · have hf : ⌊θ + 1 / 2⌋ = 0 := by
      rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
    rw [hf]; push_cast
    rw [sub_zero, abs_of_nonneg h0, min_eq_left (by linarith)]
  · rcases eq_or_lt_of_le h1 with h1' | h1'
    · subst h1'
      have hf : ⌊(1 : ℝ) + 1 / 2⌋ = 1 := by
        rw [Int.floor_eq_iff]; constructor <;> norm_num
      rw [hf]; norm_num
    · have hf : ⌊θ + 1 / 2⌋ = 1 := by
        rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
      rw [hf]; push_cast
      rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]
      ring

/-- Fourier coefficient of an interval indicator at a nonzero frequency. -/
lemma dft_ind_bound {Q a b h : ℕ} (hQ : 0 < Q) (hab : a ≤ b) (hh0 : 0 < h) (hhQ : h < Q) :
    ‖dftNat Q (ind a b) h‖ ≤ 1 / (2 * (h : ℝ)) + 1 / (2 * ((Q : ℝ) - h)) := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  set θ : ℝ := (h : ℝ) / Q
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [div_lt_one hQr]; exact_mod_cast hhQ
  -- the sum over [a,b) ∩ [0,Q) is a geometric sum
  unfold dftNat
  rw [norm_div, Complex.norm_natCast]
  have hsum : ‖∑ x ∈ range Q, ind a b x * eC (-((x : ℝ) * (h : ℝ)) / (Q : ℝ))‖ ≤
      1 / (2 * distInt θ) := by
    set b' := min b Q
    have hfilt : ∑ x ∈ range Q, ind a b x * eC (-((x : ℝ) * (h : ℝ)) / (Q : ℝ)) =
        ∑ k ∈ range (b' - a), eC (-((a : ℝ) * θ)) * eC ((k : ℝ) * (-θ)) := by
      rw [show ∑ x ∈ range Q, ind a b x * eC (-((x : ℝ) * (h : ℝ)) / (Q : ℝ)) =
          ∑ x ∈ (range Q).filter (fun x => a ≤ x ∧ x < b), eC (-((x : ℝ) * (h : ℝ)) / (Q : ℝ)) by
        rw [sum_filter]; refine sum_congr rfl fun x _ => ?_; unfold ind; split_ifs <;> simp]
      have hb1 : b' ≤ b := min_le_left _ _
      have hb2 : b' ≤ Q := min_le_right _ _
      have hb3 : ∀ x, x < b → x < Q → x < b' := fun x h1 h2 => lt_min h1 h2
      have hset : (range Q).filter (fun x => a ≤ x ∧ x < b) =
          (range (b' - a)).image (fun k => a + k) := by
        ext x; simp only [mem_filter, mem_range, mem_image]
        constructor
        · rintro ⟨hxQ, hax, hxb⟩; have := hb3 x hxb hxQ; exact ⟨x - a, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      rw [hset, sum_image (fun _ _ _ _ h => by omega)]
      refine sum_congr rfl fun k _ => ?_
      rw [← eC_add]; congr 1; simp only [θ]; push_cast; field_simp; ring
    rw [hfilt, ← mul_sum, norm_mul, eC_norm, one_mul]
    have hconj : ∑ k ∈ range (b' - a), eC ((k : ℝ) * (-θ)) =
        conj (∑ k ∈ range (b' - a), eC ((k : ℝ) * θ)) := by
      rw [map_sum]; refine sum_congr rfl fun k _ => ?_
      rw [← eC_neg]; congr 1; ring
    rw [hconj, Complex.norm_conj]
    have hd : distInt θ ≠ 0 := by
      rw [distInt_eq_min hθ0.le hθ1.le]
      exact (lt_min hθ0 (by linarith)).ne'
    exact (geom_sum_eC_bound (b' - a) θ).2 hd
  rw [div_le_iff₀ hQr]
  refine le_trans hsum (le_of_eq_of_le rfl ?_)
  rw [distInt_eq_min hθ0.le hθ1.le]
  have hQh : (0 : ℝ) < (Q : ℝ) - h := by
    have : (h : ℝ) < Q := by exact_mod_cast hhQ
    linarith
  have hh : (0 : ℝ) < h := by exact_mod_cast hh0
  rcases le_total θ (1 - θ) with hm | hm
  · rw [min_eq_left hm]
    have : 1 / (2 * θ) = 1 / (2 * (h : ℝ)) * Q := by simp only [θ]; field_simp
    rw [this]
    have : 0 ≤ 1 / (2 * ((Q : ℝ) - h)) * Q := by positivity
    nlinarith
  · rw [min_eq_right hm]
    have : 1 / (2 * (1 - θ)) = 1 / (2 * ((Q : ℝ) - h)) * Q := by
      simp only [θ]; field_simp
    rw [this]
    have : 0 ≤ 1 / (2 * (h : ℝ)) * Q := by positivity
    nlinarith

lemma dft_ind_zero {Q a b : ℕ} (hQ : 0 < Q) : ‖dftNat Q (ind a b) 0‖ ≤ 1 := by
  unfold dftNat
  rw [norm_div, Complex.norm_natCast, div_le_one (by exact_mod_cast hQ)]
  refine le_trans (norm_sum_le _ _) ?_
  calc _ ≤ ∑ _x ∈ range Q, (1 : ℝ) := sum_le_sum fun x _ => by
        rw [norm_mul, eC_norm, mul_one]; unfold ind; split_ifs <;> simp
    _ = Q := by simp

/-- **Fourier mass of an interval**: `∑_{h<Q} |\hat 1_{[a,b)}(h)| ≤ 2 + log Q`. -/
theorem interval_dft_mass {Q a b : ℕ} (hQ : 0 < Q) (hab : a ≤ b) :
    ∑ h ∈ range Q, ‖dftNat Q (ind a b) h‖ ≤ 2 + Real.log Q := by
  obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
  rw [sum_range_succ']
  have hterm : ∀ j ∈ range Q', ‖dftNat (Q' + 1) (ind a b) (j + 1)‖ ≤
      1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * (((Q' - 1 - j : ℕ) : ℝ) + 1)) := by
    intro j hj
    have hj' := mem_range.1 hj
    have := dft_ind_bound (Q := Q' + 1) (a := a) (b := b) (h := j + 1) hQ hab (by omega) (by omega)
    have e : ((Q' + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) = ((Q' - 1 - j : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [e] at this; push_cast at this; exact this
  have hrefl : ∑ j ∈ range Q', 1 / (2 * (((Q' - 1 - j : ℕ) : ℝ) + 1)) =
      ∑ j ∈ range Q', 1 / (2 * ((j : ℝ) + 1)) :=
    sum_range_reflect (fun j : ℕ => 1 / (2 * ((j : ℝ) + 1))) Q'
  have hharm := harmonic_sum_le Q'
  have hhalf : ∑ j ∈ range Q', 1 / (2 * ((j : ℝ) + 1)) =
      (1 / 2) * ∑ j ∈ range Q', 1 / ((j : ℝ) + 1) := by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; field_simp
  have h0 := dft_ind_zero (a := a) (b := b) hQ
  calc ∑ j ∈ range Q', ‖dftNat (Q' + 1) (ind a b) (j + 1)‖ + ‖dftNat (Q' + 1) (ind a b) 0‖
      ≤ (∑ j ∈ range Q', (1 / (2 * ((j : ℝ) + 1)) +
          1 / (2 * (((Q' - 1 - j : ℕ) : ℝ) + 1)))) + 1 := add_le_add (sum_le_sum hterm) h0
    _ = ∑ j ∈ range Q', 1 / ((j : ℝ) + 1) + 1 := by
        rw [sum_add_distrib, hrefl, hhalf]; ring
    _ ≤ 2 + Real.log ((Q' + 1 : ℕ) : ℝ) := by push_cast; linarith

lemma eC_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    eC (∑ i ∈ s, f i) = ∏ i ∈ s, eC (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eC_zero]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, eC_add, ih]

/-- **Separation of an interval indicator over operands.** -/
theorem interval_indicator_separates {Q a b : ℕ} (hQ : 0 < Q) {ι : Type*} (s : Finset ι)
    (c : ℕ) (y : ι → ℕ) (hx : c + ∑ i ∈ s, y i < Q) :
    ind a b (c + ∑ i ∈ s, y i) =
      ∑ h ∈ range Q, dftNat Q (ind a b) h * eC ((c : ℝ) * h / Q) *
        ∏ i ∈ s, eC ((y i : ℝ) * h / Q) := by
  rw [← dftNat_inversion hQ (ind a b) hx]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_assoc, ← eC_sum, ← eC_add]
  congr 2
  push_cast
  rw [add_mul, add_div, sum_mul, sum_div]

/-! ## The Erdős–Turán–Koksma inequality (stated, not used yet)

`ETK_DT` is Theorem 1.21 of M. Drmota and R. Tichy, *Sequences, Discrepancies and Applications*,
LNM 1651 (the reference `[HKr]` of Paper 1): for points `x_0, …, x_{N-1}` in `ℝ^m` and `H ≥ 1`,
the extreme discrepancy of the points mod 1 is at most
`(3/2)^m (2/(H+1) + ∑_{0<‖h‖_∞≤H} r(h)⁻¹ |N⁻¹ ∑_n e(⟨h, x_n⟩)|)`, `r(h) = ∏_j max(1, |h_j|)`.
It is recorded here as an explicit hypothesis for the equidistribution step of the column bound
(the next step to be formalized); nothing in this file depends on it. -/
def ETK_DT : Prop :=
  ∀ (m N H : ℕ), 1 ≤ N → 1 ≤ H → ∀ (x : Fin N → Fin m → ℝ) (a b : Fin m → ℝ),
    (∀ j, 0 ≤ a j ∧ a j ≤ b j ∧ b j ≤ 1) →
    |((univ.filter (fun n : Fin N => ∀ j, a j ≤ Int.fract (x n j) ∧ Int.fract (x n j) < b j)).card
        : ℝ) / N - ∏ j, (b j - a j)| ≤
      (3 / 2 : ℝ) ^ m * (2 / ((H : ℝ) + 1) +
        ∑ h ∈ Fintype.piFinset (fun _ : Fin m => Icc (-(H : ℤ)) H) \ {0},
          (∏ j, (1 / max 1 |(h j : ℝ)|)) *
            ‖(∑ n, eC (∑ j, (h j : ℝ) * x n j)) / (N : ℂ)‖)

end

end ColumnCS
