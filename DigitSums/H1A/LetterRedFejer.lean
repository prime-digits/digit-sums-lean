import Mathlib
import DigitSums.H1A.ColumnETK
/-!
# Fejér smoothing of binary square waves (v4.3 ll. 905–920, `b = 2`)

`sqw i m = (-1)^{bit_i(m)}` is a square wave of period `P = 2^{i+1}`.  Its Fejér mean of order
`H` on `ℤ/P` (`sm H i m`) is bounded by `1`, is a trigonometric polynomial with frequencies
`c/2^{i+1}`, `|c| < H`, and Fourier mass `≤ fmass H = 2 + 2 log(H+1)`
(`sm_sum_le`), and is close to `sqw` away from the jumps (`sqw_sub_sm_far`), so that the total
error over an interval is small (`sum_sqw_sub_sm_le`).  Products over a mask are expanded by
induction (`prod_sm_sum_le`).
-/

namespace LetterRed

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ColumnCS
open scoped BigOperators

noncomputable section

/-- `(-1)^{bit_i(m)}`. -/
def sqw (i m : ℕ) : ℂ := if (m / 2 ^ i) % 2 = 1 then -1 else 1

lemma sqw_norm (i m : ℕ) : ‖sqw i m‖ = 1 := by
  unfold sqw; split_ifs <;> simp

lemma sqw_add_period (i m t : ℕ) : sqw i (m + 2 ^ (i + 1) * t) = sqw i m := by
  unfold sqw
  have : (m + 2 ^ (i + 1) * t) / 2 ^ i = m / 2 ^ i + 2 * t := by
    rw [pow_succ, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
  rw [this, Nat.add_mul_mod_self_left]

lemma sqw_mod (i m : ℕ) : sqw i (m % 2 ^ (i + 1)) = sqw i m := by
  conv_rhs => rw [← Nat.mod_add_div m (2 ^ (i + 1))]
  rw [sqw_add_period]

/-- Fejér mean of order `H` of `sqw i` on `ℤ/2^{i+1}`. -/
def sm (H i m : ℕ) : ℂ :=
  ∑ k ∈ range (2 ^ (i + 1)), (fejer H (2 ^ (i + 1)) k : ℂ) * sqw i (m + k)

lemma sm_norm_le {H i : ℕ} (hH : 0 < H) (hHP : H ≤ 2 ^ (i + 1)) (m : ℕ) : ‖sm H i m‖ ≤ 1 := by
  unfold sm
  calc _ ≤ ∑ k ∈ range (2 ^ (i + 1)), ‖(fejer H (2 ^ (i + 1)) k : ℂ) * sqw i (m + k)‖ :=
        norm_sum_le _ _
    _ = ∑ k ∈ range (2 ^ (i + 1)), fejer H (2 ^ (i + 1)) k := by
        refine sum_congr rfl fun k _ => ?_
        rw [norm_mul, sqw_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (fejer_nonneg _ _ _)]
    _ = 1 := sum_fejer hH hHP

/-- `ŝ(d) = Σ_{x < P} e(dx/P) sqw(x)`. -/
def shat (i : ℕ) (d : ℤ) : ℂ :=
  ∑ x ∈ range (2 ^ (i + 1)), eC ((d : ℝ) * x / 2 ^ (i + 1)) * sqw i x

lemma shift_sum_sqw (i m : ℕ) (d : ℤ) :
    ∑ k ∈ range (2 ^ (i + 1)), eC ((d : ℝ) * k / 2 ^ (i + 1)) * sqw i (m + k) =
      eC (-((d : ℝ) * m / 2 ^ (i + 1))) * shat i d := by
  have hP0 : 0 < 2 ^ (i + 1) := by positivity
  unfold shat
  rw [mul_sum]
  have hsh := sum_range_add_mod (2 ^ (i + 1)) m (fun z => eC (-((d : ℝ) * m / 2 ^ (i + 1))) *
    (eC ((d : ℝ) * z / 2 ^ (i + 1)) * sqw i z))
  rw [← hsh]
  refine sum_congr rfl fun k _ => ?_
  have hdiv := Nat.div_add_mod (k + m) (2 ^ (i + 1))
  generalize (k + m) / 2 ^ (i + 1) = qq at hdiv
  generalize hrr : (k + m) % 2 ^ (i + 1) = rr at hdiv ⊢
  have hs : sqw i (m + k) = sqw i rr := by
    rw [← hrr, sqw_mod, add_comm]
  rw [hs]
  have e : ((d : ℝ) * k / 2 ^ (i + 1)) = (-((d : ℝ) * m / 2 ^ (i + 1)) + (d : ℝ) * (rr : ℝ) / 2 ^ (i + 1)) +
      ((d * qq : ℤ) : ℝ) := by
    have h1 : ((k : ℝ) + m) = 2 ^ (i + 1) * qq + rr := by exact_mod_cast hdiv.symm
    have hPr : ((2 : ℝ) ^ (i + 1)) ≠ 0 := by positivity
    push_cast
    field_simp
    linear_combination (d : ℝ) * h1
  rw [e, eC_add, eC_int, mul_one, eC_add]
  ring

/-- Fourier form of the Fejér mean. -/
lemma sm_eq (H i m : ℕ) :
    sm H i m = ∑ r ∈ range H, ∑ r' ∈ range H,
      (shat i ((r : ℤ) - r') / ((H : ℂ) * (2 ^ (i + 1) : ℕ))) *
        eC ((((r' : ℤ) - r : ℤ) : ℝ) / 2 ^ (i + 1) * m) := by
  unfold sm
  simp_rw [fejer_C, div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  rw [sum_div]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun r' _ => ?_
  have := shift_sum_sqw i m ((r : ℤ) - r')
  push_cast at this ⊢
  rw [this, mul_comm (eC _)]
  congr 2; ring_nf

lemma shat_zero (i : ℕ) : shat i 0 = 0 := by
  unfold shat
  simp only [Int.cast_zero, zero_mul, zero_div, eC_zero, one_mul]
  rw [pow_succ, mul_two, sum_range_add]
  have h1 : ∀ x ∈ range (2 ^ i), sqw i x = 1 := by
    intro x hx; unfold sqw
    rw [Nat.div_eq_of_lt (mem_range.1 hx)]; simp
  have h2 : ∀ x ∈ range (2 ^ i), sqw i (2 ^ i + x) = -1 := by
    intro x hx; unfold sqw
    rw [show 2 ^ i + x = x + 2 ^ i * 1 by ring, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (mem_range.1 hx)]; simp
  rw [sum_congr rfl h1, sum_congr rfl h2]; simp

lemma shat_norm_le (i : ℕ) (d : ℤ) (hd0 : d ≠ 0) (hd : |d| < 2 ^ i) :
    ‖shat i d‖ ≤ (2 : ℝ) ^ (i + 1) / |(d : ℝ)| := by
  have hsplit : shat i d = (1 - eC ((d : ℝ) / 2)) *
      ∑ y ∈ range (2 ^ i), eC ((y : ℝ) * ((d : ℝ) / 2 ^ (i + 1))) := by
    unfold shat
    rw [pow_succ, mul_two, sum_range_add, sub_mul, one_mul, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun x hx => ?_
      have : sqw i x = 1 := by
        unfold sqw; rw [Nat.div_eq_of_lt (mem_range.1 hx)]; simp
      rw [this, mul_one]; congr 1; ring
    · refine sum_congr rfl fun x hx => ?_
      have : sqw i (2 ^ i + x) = -1 := by
        unfold sqw
        rw [show 2 ^ i + x = x + 2 ^ i * 1 by ring, Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt (mem_range.1 hx)]; simp
      rw [this, mul_neg_one, ← eC_add]
      congr 2
      have h2 : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by ring
      push_cast; rw [h2]; field_simp
  have hpos : (0 : ℝ) < 2 ^ i := by positivity
  have hdR : 0 < |(d : ℝ)| := by rw [abs_pos]; exact_mod_cast hd0
  have hdlt : |(d : ℝ)| < 2 ^ i := by exact_mod_cast hd
  -- distance of `d / 2^{i+1}` to ℤ
  have hdist : distInt ((d : ℝ) / 2 ^ (i + 1)) = |(d : ℝ)| / 2 ^ (i + 1) := by
    have hx : |(d : ℝ) / 2 ^ (i + 1)| < 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (i + 1)), div_lt_iff₀ (by positivity)]
      rw [pow_succ]; linarith
    unfold distInt
    have hr : round ((d : ℝ) / 2 ^ (i + 1)) = 0 := by
      rw [round_eq_zero_iff]; rw [abs_lt] at hx; constructor <;> linarith
    rw [hr]; simp [abs_div]
  have hdist_pos : distInt ((d : ℝ) / 2 ^ (i + 1)) ≠ 0 := by
    rw [hdist]; positivity
  have hg := (geom_sum_eC_bound (2 ^ i) ((d : ℝ) / 2 ^ (i + 1))).2 hdist_pos
  rw [hsplit, norm_mul]
  have h1 : ‖(1 : ℂ) - eC ((d : ℝ) / 2)‖ ≤ 2 := by
    calc _ ≤ ‖(1 : ℂ)‖ + ‖eC ((d : ℝ) / 2)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, eC_norm]; norm_num
  calc _ ≤ 2 * (1 / (2 * distInt ((d : ℝ) / 2 ^ (i + 1)))) :=
        mul_le_mul h1 hg (norm_nonneg _) (by norm_num)
    _ = (2 : ℝ) ^ (i + 1) / |(d : ℝ)| := by rw [hdist]; field_simp

/-- The Fourier mass bound `fmass H = 2 + 2 log(H+1)`. -/
def fmass (H : ℕ) : ℝ := 2 + 2 * Real.log ((H : ℝ) + 1)

lemma fmass_nonneg (H : ℕ) : 0 ≤ fmass H := by
  unfold fmass
  have : 0 ≤ Real.log ((H : ℝ) + 1) := Real.log_nonneg (by have := (Nat.cast_nonneg H : (0:ℝ) ≤ H); linarith)
  linarith

lemma harm_le (m : ℕ) : ∑ k ∈ range m, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log ((m : ℝ) + 1) :=
  harmonic_sum_le m

/-- Row sum `Σ_{r' < H, r' ≠ r} 1/|r - r'| ≤ 2 (1 + log(H+1))`. -/
lemma row_inv_sum_le (H r : ℕ) (hr : r < H) (F : ℕ → ℝ) (hF0 : F r = 0)
    (hF : ∀ r' ∈ range H, r' ≠ r → F r' ≤ 1 / |(r : ℝ) - r'|) :
    ∑ r' ∈ range H, F r' ≤ 2 * (1 + Real.log ((H : ℝ) + 1)) := by
  have hsplit : ∑ r' ∈ range H, F r' = ∑ r' ∈ range r, F r' + F r + ∑ r' ∈ Ico (r + 1) H, F r' := by
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le r) hr.le,
      sum_eq_sum_Ico_succ_bot hr, ← range_eq_Ico]
    ring
  rw [hsplit, hF0, add_zero]
  have hlog : ∀ m ≤ H, 1 + Real.log ((m : ℝ) + 1) ≤ 1 + Real.log ((H : ℝ) + 1) := by
    intro m hm
    have : ((m : ℝ) + 1) ≤ (H : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
    linarith [Real.log_le_log (by positivity) this]
  have hA : ∑ r' ∈ range r, F r' ≤ 1 + Real.log ((H : ℝ) + 1) := by
    calc ∑ r' ∈ range r, F r' ≤ ∑ r' ∈ range r, (1 : ℝ) / (((r - 1 - r' : ℕ) : ℝ) + 1) := by
          refine sum_le_sum fun r' hr' => ?_
          have h1 := mem_range.1 hr'
          refine le_trans (hF r' (mem_range.2 (by omega)) (by omega)) (le_of_eq ?_)
          have hrr : (r' : ℝ) < r := by exact_mod_cast h1
          rw [abs_of_pos (by linarith), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; ring_nf
      _ = ∑ k ∈ range r, (1 : ℝ) / ((k : ℝ) + 1) :=
          sum_range_reflect (fun k => (1 : ℝ) / ((k : ℝ) + 1)) r
      _ ≤ _ := le_trans (harm_le r) (hlog r hr.le)
  have hB : ∑ r' ∈ Ico (r + 1) H, F r' ≤ 1 + Real.log ((H : ℝ) + 1) := by
    rw [sum_Ico_eq_sum_range]
    calc ∑ k ∈ range (H - (r + 1)), F (r + 1 + k)
        ≤ ∑ k ∈ range (H - (r + 1)), (1 : ℝ) / ((k : ℝ) + 1) := by
          refine sum_le_sum fun k hk => ?_
          have h1 := mem_range.1 hk
          refine le_trans (hF (r + 1 + k) (mem_range.2 (by omega)) (by omega)) (le_of_eq ?_)
          congr 1
          push_cast
          rw [abs_of_neg (by linarith)]; ring
      _ ≤ _ := le_trans (harm_le _) (hlog _ (by omega))
  linarith

/-- Fourier mass of the Fejér mean. -/
lemma sm_mass_le {H i : ℕ} (hH : 0 < H) (hHi : H ≤ 2 ^ i) :
    ∑ r ∈ range H, ∑ r' ∈ range H, ‖shat i ((r : ℤ) - r') / ((H : ℂ) * (2 ^ (i + 1) : ℕ))‖ ≤
      fmass H := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hrow : ∀ r ∈ range H, ∑ r' ∈ range H,
      ‖shat i ((r : ℤ) - r') / ((H : ℂ) * (2 ^ (i + 1) : ℕ))‖ ≤
        (1 / (H : ℝ)) * (2 * (1 + Real.log ((H : ℝ) + 1))) := by
    intro r hr
    have := row_inv_sum_le H r (mem_range.1 hr)
      (fun r' => (H : ℝ) * ‖shat i ((r : ℤ) - r') / ((H : ℂ) * (2 ^ (i + 1) : ℕ))‖)
      (by simp [shat_zero]) (by
        intro r' hr' hne
        have hd0 : ((r : ℤ) - r') ≠ 0 := by omega
        have hdlt : |((r : ℤ) - r')| < 2 ^ i := by
          have h1 := mem_range.1 hr; have h2 := mem_range.1 hr'
          have hHi' : (H : ℤ) ≤ 2 ^ i := by exact_mod_cast hHi
          rw [abs_lt]; constructor <;> omega
        have hs := shat_norm_le i _ hd0 hdlt
        rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        have hP : ((2 ^ (i + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (i + 1) := by push_cast; rfl
        rw [hP]
        have hP0 : (0 : ℝ) < 2 ^ (i + 1) := by positivity
        have e : (((r : ℤ) - r' : ℤ) : ℝ) = (r : ℝ) - r' := by push_cast; ring
        rw [e] at hs
        calc (H : ℝ) * (‖shat i ((r : ℤ) - r')‖ / ((H : ℝ) * 2 ^ (i + 1)))
            = ‖shat i ((r : ℤ) - r')‖ / 2 ^ (i + 1) := by field_simp
          _ ≤ ((2 : ℝ) ^ (i + 1) / |(r : ℝ) - r'|) / 2 ^ (i + 1) :=
              div_le_div_of_nonneg_right hs hP0.le
          _ = 1 / |(r : ℝ) - r'| := by field_simp)
    rw [← mul_sum] at this
    rw [one_div_mul_eq_div, le_div_iff₀ hHr, mul_comm]; exact this
  calc _ ≤ ∑ _r ∈ range H, (1 / (H : ℝ)) * (2 * (1 + Real.log ((H : ℝ) + 1))) := sum_le_sum hrow
    _ = fmass H := by
      rw [sum_const, card_range, nsmul_eq_mul]; unfold fmass; field_simp

/-! ## Approximation away from the jumps -/

lemma sqw_shift_far {i m ρ : ℕ} (hρ1 : ρ ≤ m % 2 ^ i) (hρ2 : m % 2 ^ i + ρ < 2 ^ i) (k : ℕ)
    (hk : k ≤ ρ ∨ (2 ^ (i + 1) ≤ k + ρ ∧ k < 2 ^ (i + 1))) : sqw i (m + k) = sqw i m := by
  unfold sqw
  have hm := Nat.div_add_mod m (2 ^ i)
  set y := m % 2 ^ i
  set Qm := m / 2 ^ i
  have hpi : 0 < 2 ^ i := by positivity
  rcases hk with hk | ⟨hk1, hk2⟩
  · have : (m + k) / 2 ^ i = Qm := by
      rw [show m + k = (y + k) + 2 ^ i * Qm by omega, Nat.add_mul_div_left _ _ hpi,
        Nat.div_eq_of_lt (by omega), zero_add]
    rw [this]
  · have h2 : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    have : (m + k) / 2 ^ i = Qm + 2 := by
      have e1 : 2 ^ i * (Qm + 2) = 2 ^ i * Qm + 2 * 2 ^ i := by ring
      have e2 : m + k = (y + k - 2 ^ (i + 1)) + 2 ^ i * (Qm + 2) := by
        rw [e1, h2]; rw [h2] at hk1 hk2; rw [← hm]
        generalize 2 ^ i * Qm = t at *
        generalize 2 ^ i = p at *
        omega
      rw [e2, Nat.add_mul_div_left _ _ hpi, Nat.div_eq_of_lt (by omega), zero_add]
    rw [this, Nat.add_mod_right]

lemma sqw_sub_sm_far {H i m ρ : ℕ} (hH : 0 < H) (hHP : H < 2 ^ (i + 1)) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ m % 2 ^ i) (hρ2 : m % 2 ^ i + ρ < 2 ^ i) :
    ‖sqw i m - sm H i m‖ ≤ ((2 : ℝ) ^ (i + 1)) ^ 2 / (4 * H * (ρ : ℝ) ^ 2) := by
  set P := 2 ^ (i + 1) with hP
  have hsum := sum_fejer hH hHP.le
  have e : sqw i m - sm H i m =
      ∑ k ∈ range P, (fejer H P k : ℂ) * (sqw i m - sqw i (m + k)) := by
    unfold sm
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [show (∑ k ∈ range P, (fejer H P k : ℂ)) = 1 by exact_mod_cast hsum, one_mul]
  rw [e]
  have hpt : ∀ k ∈ range P, ‖(fejer H P k : ℂ) * (sqw i m - sqw i (m + k))‖ ≤
      if ρ < k ∧ k + ρ < P then 2 * fejer H P k else 0 := by
    intro k hk
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejer_nonneg _ _ _)]
    split_ifs with hfar
    · have : ‖sqw i m - sqw i (m + k)‖ ≤ 2 := by
        calc _ ≤ ‖sqw i m‖ + ‖sqw i (m + k)‖ := norm_sub_le _ _
          _ = 2 := by rw [sqw_norm, sqw_norm]; norm_num
      nlinarith [fejer_nonneg H P k]
    · have hk' : k ≤ ρ ∨ (P ≤ k + ρ ∧ k < P) := by
        have := mem_range.1 hk; push Not at hfar
        by_cases h : ρ < k
        · exact Or.inr ⟨hfar h, this⟩
        · exact Or.inl (by omega)
      rw [sqw_shift_far hρ1 hρ2 k hk', sub_self, norm_zero, mul_zero]
  calc _ ≤ ∑ k ∈ range P, ‖(fejer H P k : ℂ) * (sqw i m - sqw i (m + k))‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range P, (if ρ < k ∧ k + ρ < P then 2 * fejer H P k else 0) := sum_le_sum hpt
    _ = 2 * ∑ k ∈ (range P).filter (fun k => ρ < k ∧ k + ρ < P), fejer H P k := by
        rw [sum_filter, mul_sum]; refine sum_congr rfl fun k _ => ?_; split_ifs <;> simp
    _ ≤ 2 * ((P : ℝ) ^ 2 / (8 * H * (ρ : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (fejer_tail hH hHP hρ) (by norm_num)
    _ = ((2 : ℝ) ^ (i + 1)) ^ 2 / (4 * H * (ρ : ℝ) ^ 2) := by
        rw [hP]; push_cast; field_simp; ring

/-- Counting integers in `[A, B)` with residue mod `M` in a set `S`. -/
lemma card_filter_mod_le (A B M : ℕ) (hM : 0 < M) (S : Finset ℕ) :
    ((Ico A B).filter (fun m => m % M ∈ S)).card ≤ ((B - A) / M + 2) * S.card := by
  have hmaps : ∀ m ∈ (Ico A B).filter (fun m => m % M ∈ S),
      (m / M - A / M, m % M) ∈ range ((B - A) / M + 2) ×ˢ S := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
    obtain ⟨hA, hB⟩ := mem_Ico.1 hm1
    refine mem_product.2 ⟨mem_range.2 ?_, hm2⟩
    have hδ : m = A + (m - A) := by omega
    have h1 : m / M < A / M + (m - A) / M + 2 := by
      rw [Nat.div_lt_iff_lt_mul hM]
      have := Nat.lt_div_mul_add (a := A) hM
      have := Nat.lt_div_mul_add (a := m - A) hM
      nlinarith
    have h2 : (m - A) / M ≤ (B - A) / M := Nat.div_le_div_right (by omega)
    have h3 : A / M ≤ m / M := Nat.div_le_div_right hA
    omega
  have hinj : Set.InjOn (fun m => (m / M - A / M, m % M))
      ((Ico A B).filter (fun m => m % M ∈ S) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    have hx' := mem_Ico.1 (mem_filter.1 hx).1
    have hy' := mem_Ico.1 (mem_filter.1 hy).1
    have h3 : A / M ≤ x / M := Nat.div_le_div_right hx'.1
    have h4 : A / M ≤ y / M := Nat.div_le_div_right hy'.1
    have hq : x / M = y / M := by omega
    rw [← Nat.div_add_mod x M, ← Nat.div_add_mod y M, hq, hxy.2]
  calc _ ≤ (range ((B - A) / M + 2) ×ˢ S).card := card_le_card_of_injOn _ hmaps hinj
    _ = _ := by rw [card_product, card_range]

/-- The near-jump residues. -/
def nearSet (i ρ : ℕ) : Finset ℕ := (range (2 ^ i)).filter (fun y => y < ρ ∨ 2 ^ i ≤ y + ρ)

lemma nearSet_card (i ρ : ℕ) : (nearSet i ρ).card ≤ 2 * ρ := by
  have hsub : nearSet i ρ ⊆ range ρ ∪ Ico (2 ^ i - ρ) (2 ^ i) := by
    intro y hy
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    have := mem_range.1 h1
    rcases h2 with h | h
    · exact mem_union_left _ (mem_range.2 h)
    · exact mem_union_right _ (mem_Ico.2 ⟨by omega, this⟩)
  calc _ ≤ (range ρ ∪ Ico (2 ^ i - ρ) (2 ^ i)).card := card_le_card hsub
    _ ≤ (range ρ).card + (Ico (2 ^ i - ρ) (2 ^ i)).card := card_union_le _ _
    _ ≤ 2 * ρ := by rw [card_range, Nat.card_Ico]; omega

/-- Total smoothing error of one square wave over `[A, B)`. -/
theorem sum_sqw_sub_sm_le {H i ρ : ℕ} (hH : 0 < H) (hHP : H < 2 ^ (i + 1)) (hρ : 0 < ρ)
    (A B : ℕ) :
    ∑ m ∈ Ico A B, ‖sqw i m - sm H i m‖ ≤
      ((B - A : ℕ) : ℝ) * (((2 : ℝ) ^ (i + 1)) ^ 2 / (4 * H * (ρ : ℝ) ^ 2)) +
        2 * ((((B - A) / 2 ^ i + 2) * (2 * ρ) : ℕ) : ℝ) := by
  have hHle : H ≤ 2 ^ (i + 1) := hHP.le
  set E : ℝ := ((2 : ℝ) ^ (i + 1)) ^ 2 / (4 * H * (ρ : ℝ) ^ 2)
  have hE : 0 ≤ E := by positivity
  rw [← sum_filter_add_sum_filter_not (Ico A B) (fun m => m % 2 ^ i ∈ nearSet i ρ)]
  have hnear : ∑ m ∈ (Ico A B).filter (fun m => m % 2 ^ i ∈ nearSet i ρ),
      ‖sqw i m - sm H i m‖ ≤ 2 * ((((B - A) / 2 ^ i + 2) * (2 * ρ) : ℕ) : ℝ) := by
    calc _ ≤ ∑ m ∈ (Ico A B).filter (fun m => m % 2 ^ i ∈ nearSet i ρ), (2 : ℝ) := by
          refine sum_le_sum fun m _ => ?_
          calc _ ≤ ‖sqw i m‖ + ‖sm H i m‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (le_of_eq (sqw_norm _ _)) (sm_norm_le hH hHle m)
            _ = 2 := by norm_num
      _ = 2 * (((Ico A B).filter (fun m => m % 2 ^ i ∈ nearSet i ρ)).card : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have h1 := card_filter_mod_le A B (2 ^ i) (by positivity) (nearSet i ρ)
          have h2 := nearSet_card i ρ
          exact_mod_cast le_trans h1 (Nat.mul_le_mul_left _ h2)
  have hfar : ∑ m ∈ (Ico A B).filter (fun m => ¬ m % 2 ^ i ∈ nearSet i ρ),
      ‖sqw i m - sm H i m‖ ≤ ((B - A : ℕ) : ℝ) * E := by
    calc _ ≤ ∑ m ∈ (Ico A B).filter (fun m => ¬ m % 2 ^ i ∈ nearSet i ρ), E := by
          refine sum_le_sum fun m hm => ?_
          have hm' := (mem_filter.1 hm).2
          unfold nearSet at hm'
          simp only [mem_filter, mem_range, not_and, not_or, not_lt, not_le] at hm'
          have h := hm' (Nat.mod_lt _ (by positivity))
          exact sqw_sub_sm_far hH hHP hρ h.1 h.2
      _ ≤ ∑ m ∈ Ico A B, E := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hE)
      _ = _ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  linarith

/-! ## Products -/

lemma norm_prod_sub_prod_le (T : Finset ℕ) (a b : ℕ → ℂ) (ha : ∀ i ∈ T, ‖a i‖ ≤ 1)
    (hb : ∀ i ∈ T, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ T, a i - ∏ i ∈ T, b i‖ ≤ ∑ i ∈ T, ‖a i - b i‖ := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i₀ T hi₀ ih =>
    rw [prod_insert hi₀, prod_insert hi₀, sum_insert hi₀]
    have ha' : ∀ i ∈ T, ‖a i‖ ≤ 1 := fun i hi => ha i (mem_insert_of_mem hi)
    have hb' : ∀ i ∈ T, ‖b i‖ ≤ 1 := fun i hi => hb i (mem_insert_of_mem hi)
    have hpb : ‖∏ i ∈ T, b i‖ ≤ 1 := by
      rw [norm_prod]; exact prod_le_one₀ (fun _ _ => norm_nonneg _) hb'
    have e : a i₀ * ∏ i ∈ T, a i - b i₀ * ∏ i ∈ T, b i =
        a i₀ * (∏ i ∈ T, a i - ∏ i ∈ T, b i) + (a i₀ - b i₀) * ∏ i ∈ T, b i := by ring
    rw [e]
    calc _ ≤ ‖a i₀ * (∏ i ∈ T, a i - ∏ i ∈ T, b i)‖ + ‖(a i₀ - b i₀) * ∏ i ∈ T, b i‖ :=
          norm_add_le _ _
      _ ≤ 1 * ∑ i ∈ T, ‖a i - b i‖ + ‖a i₀ - b i₀‖ * 1 := by
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul (ha i₀ (mem_insert_self _ _)) (ih ha' hb') (norm_nonneg _)
            (by norm_num)) (mul_le_mul_of_nonneg_left hpb (norm_nonneg _))
      _ = _ := by ring

/-- One Fejér factor: its Fourier expansion costs `fmass H`. -/
theorem sm_sum_le {H i : ℕ} (hH : 0 < H) (hHi : H ≤ 2 ^ i) (G : ℕ → ℂ) (I : Finset ℕ)
    (ψ₀ B : ℝ)
    (h : ∀ c : ℤ, |c| < H →
      ‖∑ m ∈ I, G m * eC ((ψ₀ + (c : ℝ) / 2 ^ (i + 1)) * m)‖ ≤ B) :
    ‖∑ m ∈ I, G m * sm H i m * eC (ψ₀ * m)‖ ≤ fmass H * B := by
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (h 0 (by simpa using hH))
  have e : ∑ m ∈ I, G m * sm H i m * eC (ψ₀ * m) =
      ∑ r ∈ range H, ∑ r' ∈ range H,
        (shat i ((r : ℤ) - r') / ((H : ℂ) * (2 ^ (i + 1) : ℕ))) *
          ∑ m ∈ I, G m * eC ((ψ₀ + (((r' : ℤ) - r : ℤ) : ℝ) / 2 ^ (i + 1)) * m) := by
    simp_rw [sm_eq, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun r' _ => ?_
    refine sum_congr rfl fun m _ => ?_
    rw [add_mul, eC_add]; ring_nf
  rw [e]
  calc _ ≤ ∑ r ∈ range H, ∑ r' ∈ range H,
        ‖shat i ((r : ℤ) - r') / ((H : ℂ) * (2 ^ (i + 1) : ℕ))‖ * B := by
        refine le_trans (norm_sum_le _ _) (sum_le_sum fun r hr => ?_)
        refine le_trans (norm_sum_le _ _) (sum_le_sum fun r' hr' => ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left (h _ ?_) (norm_nonneg _)
        have h1 := mem_range.1 hr; have h2 := mem_range.1 hr'
        rw [abs_lt]; constructor <;> omega
    _ = (∑ r ∈ range H, ∑ r' ∈ range H,
        ‖shat i ((r : ℤ) - r') / ((H : ℂ) * (2 ^ (i + 1) : ℕ))‖) * B := by
        rw [sum_mul]; exact sum_congr rfl fun r _ => by rw [sum_mul]
    _ ≤ fmass H * B := mul_le_mul_of_nonneg_right (sm_mass_le hH hHi) hB

/-- **Product expansion.** A product of Fejér factors over a mask `T` costs `fmass H ^ |T|`,
against frequencies `ψ₀ + Σ_{i∈T} c_i / 2^{i+1}`, `|c_i| < H`. -/
theorem prod_sm_sum_le {H : ℕ} (hH : 0 < H) (G : ℕ → ℂ) (I : Finset ℕ) (B : ℝ) (T : Finset ℕ)
    (hT : ∀ i ∈ T, H ≤ 2 ^ i) (ψ₀ : ℝ)
    (h : ∀ c : ℕ → ℤ, (∀ i ∈ T, |c i| < H) →
      ‖∑ m ∈ I, G m * eC ((ψ₀ + ∑ i ∈ T, (c i : ℝ) / 2 ^ (i + 1)) * m)‖ ≤ B) :
    ‖∑ m ∈ I, G m * (∏ i ∈ T, sm H i m) * eC (ψ₀ * m)‖ ≤ fmass H ^ T.card * B := by
  induction T using Finset.induction_on generalizing ψ₀ with
  | empty =>
    simpa using h (fun _ => 0) (by simp)
  | insert i₀ T hi₀ ih =>
    rw [card_insert_of_notMem hi₀, pow_succ]
    have hT' : ∀ i ∈ T, H ≤ 2 ^ i := fun i hi => hT i (mem_insert_of_mem hi)
    have e : ∑ m ∈ I, G m * (∏ i ∈ insert i₀ T, sm H i m) * eC (ψ₀ * m) =
        ∑ m ∈ I, (G m * ∏ i ∈ T, sm H i m) * sm H i₀ m * eC (ψ₀ * m) := by
      refine sum_congr rfl fun m _ => ?_; rw [prod_insert hi₀]; ring
    rw [e]
    refine le_trans (sm_sum_le hH (hT i₀ (mem_insert_self _ _)) _ I ψ₀ (fmass H ^ T.card * B) ?_)
      (le_of_eq (by ring))
    intro c hc
    have := ih hT' (ψ₀ + (c : ℝ) / 2 ^ (i₀ + 1)) (by
      intro c' hc'
      have hu := h (Function.update c' i₀ c) (by
        intro i hi
        rcases mem_insert.1 hi with rfl | hi'
        · simpa using hc
        · rw [Function.update_of_ne (by rintro rfl; exact hi₀ hi')]; exact hc' i hi')
      rw [sum_insert hi₀, Function.update_self] at hu
      have hs : ∑ i ∈ T, ((Function.update c' i₀ c i : ℤ) : ℝ) / 2 ^ (i + 1) =
          ∑ i ∈ T, (c' i : ℝ) / 2 ^ (i + 1) := by
        refine sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (by rintro rfl; exact hi₀ hi)]
      rw [hs] at hu
      convert hu using 4; ring_nf)
    convert this using 3

end

end LetterRed
