import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.LandauPhi
import DigitSums.H1.D1220.EBWire

/-!
# D1220.EB — `LandauSum` from a dyadic Landau bound

`landauSum_of_dyadic`: if `Σ_{q ∈ (⌊Q⌋, ⌊2Q⌋]} φ(q)⁻¹ ≤ C` for all real `Q ≥ 1`
(the repo's `DigitSums.H1.landau_dyadic`, `LandauPhi.lean`), then
`Σ_{k ≤ D} φ(k)⁻¹ ≤ (1 + C/log 2 + C) (1 + log D)`.  Proof: cover `[1, D]` by `{1}` and the
dyadic blocks `(2^j, 2^{j+1}]`, `j ≤ log₂ D`.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace D1220.EB

lemma floor_two_pow (j : ℕ) : ⌊(2 : ℝ) ^ j⌋₊ = 2 ^ j := by
  have : (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) := by push_cast; ring
  rw [this, Nat.floor_natCast]

lemma floor_two_pow_succ (j : ℕ) : ⌊2 * (2 : ℝ) ^ j⌋₊ = 2 ^ (j + 1) := by
  have : 2 * (2 : ℝ) ^ j = ((2 ^ (j + 1) : ℕ) : ℝ) := by push_cast; ring
  rw [this, Nat.floor_natCast]

/-- Dyadic partial sums: `Σ_{k ∈ (0, 2^J]} φ(k)⁻¹ ≤ 1 + C J`. -/
lemma sum_two_pow_le (C : ℝ)
    (h : ∀ Q : ℝ, 1 ≤ Q → (∑ q ∈ DigitSums.H1.Spec.dyadic Q, 1 / (Nat.totient q : ℝ)) ≤ C)
    (J : ℕ) : ∑ k ∈ Ioc 0 (2 ^ J), ((k.totient : ℝ))⁻¹ ≤ 1 + C * J := by
  induction J with
  | zero => simp [show Ioc 0 1 = ({1} : Finset ℕ) by rfl]
  | succ J ih =>
    have hle : 2 ^ J ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le (2 ^ J)) hle]
    have hd := h ((2 : ℝ) ^ J) (one_le_pow₀ (by norm_num))
    unfold DigitSums.H1.Spec.dyadic at hd
    rw [floor_two_pow, floor_two_pow_succ] at hd
    simp only [one_div] at hd
    push_cast
    linarith

theorem landauSum_of_dyadic (C : ℝ)
    (h : ∀ Q : ℝ, 1 ≤ Q → (∑ q ∈ DigitSums.H1.Spec.dyadic Q, 1 / (Nat.totient q : ℝ)) ≤ C) :
    LandauSum := by
  have hC : 0 ≤ C := by
    have := h 1 le_rfl
    refine le_trans ?_ this
    exact sum_nonneg fun q _ => by positivity
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + C / Real.log 2 + C, by positivity, fun D => ?_⟩
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD; simp; positivity
  set L := Nat.log 2 D with hL
  have hDlt : D < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
  have hsub : Icc 1 D ⊆ Ioc 0 (2 ^ (L + 1)) := by
    intro k hk; simp only [mem_Icc] at hk; simp only [mem_Ioc]; omega
  have h1 : ∑ k ∈ Icc 1 D, ((k.totient : ℝ))⁻¹ ≤ ∑ k ∈ Ioc 0 (2 ^ (L + 1)), ((k.totient : ℝ))⁻¹ :=
    sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity
  have h2 := sum_two_pow_le C h (L + 1)
  -- `L log 2 ≤ log D`
  have hpow : ((2 ^ L : ℕ) : ℝ) ≤ D := by exact_mod_cast Nat.pow_log_le_self 2 hD.ne'
  have hlogL : (L : ℝ) * Real.log 2 ≤ Real.log D := by
    have := Real.log_le_log (by positivity) hpow
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at this
  have hLle : (L : ℝ) ≤ Real.log D / Real.log 2 := by rw [le_div_iff₀ hl2]; exact hlogL
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast hD)
  have key : 1 + C * ((L + 1 : ℕ) : ℝ) ≤ (1 + C / Real.log 2 + C) * (1 + Real.log D) := by
    push_cast
    have e1 : C * (L : ℝ) ≤ C * (Real.log D / Real.log 2) := mul_le_mul_of_nonneg_left hLle hC
    have e2 : C * (Real.log D / Real.log 2) = C / Real.log 2 * Real.log D := by ring
    have e3 : 0 ≤ C / Real.log 2 := by positivity
    nlinarith
  linarith

/-- `LandauSum` holds (from the repo's `DigitSums.H1.landau_dyadic`). -/
theorem landauSum : LandauSum := by
  obtain ⟨C, hC⟩ := DigitSums.H1.landau_dyadic
  exact landauSum_of_dyadic C hC

/-- **Row 4.2 reduced to row 4.3**: prop:base-endblock follows from prop:base-endblock-char. -/
theorem base_endblock_of_char' (hchar : Spec_BaseEndblockChar) : Spec_BaseEndblock :=
  base_endblock_of_char landauSum hchar

end D1220.EB
