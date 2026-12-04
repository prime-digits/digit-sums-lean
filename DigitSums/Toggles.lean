import DigitSums.Coalesce
import DigitSums.BothParities

/-!
# Paper IV, Lemma `lem:T`: toggles

Paper: `papers/paper-IV-progressions/long_progressions.tex`, Section `sec:F`, Lemma `lem:T`.

For one form, with `a = W c_j · Y ≠ 0`, `e = W c_j · Z`, a block of `R'` levels whose content is
`X_M = 2^M Y + Z` has the value `2^M a + e`; entered with the carry `c*` (`0` if `a > 0`, `-1` if
`a < 0`) its (relabeled) leaving carry is `⌊(2^M a + e + c*)/2^{R'}⌋` and its outputs are the
binary digits of `(2^M a + e + c*) mod 2^{R'}`. `toggle_form`: if `|e| < 2^M` (the paper has
`|e| < 2^{M-2}`) and
`|a| 2^{M+1} + |e| + 1 < 2^{R'}`, the leaving carry is `c*` for `M` and for `M + 1`, and the
digit sum of the outputs changes by `δ = +1` if `a > 0 > e`, `-1` if `a < 0 < e`, `0` otherwise,
when `M` is replaced by `M + 1`. The proof is the paper's (the four digit-sum formulas).
`lemma_toggles` states it in the paper's setting (`X_M = 2^M Y + Z`, `2^M > 4 W |c_j · Z|`,
`2^{R'} ≥ 2^{M+5} W C₀ t (m + 1)`), for one form `j`; the paper's relabeling for blocks on which
the digits of `β_j` are `1` gives the same formula for the relabeled carries, as in
`ForcingBlocks.lean`; both are proved on real digits in `PaperIVDigits.lean` (`toggles_real`). In place of the paper's `1 ≤ Y_e` and
`max_e |Z_e| < 2^M` it assumes only that the entries of `X_M` are non-negative (those of
`X_{M+1}` then are too); it does not assume `X_M, X_{M+1} ∈ [0, 2^{R'})^t`, which the paper's
setting gives and which a use that links `blockCarry` and `sOut` to the level-by-level carries of
a block of `R'` levels must supply.
-/

namespace DigitSums

open Finset

/-- The binary digit sum of `(x mod 2^R)` for an integer `x`. -/
noncomputable def sOut (R : ℕ) (x : ℤ) : ℕ := s (x % 2 ^ R).toNat

/-- The change `δ(a, e)`. -/
def deltaT (a e : ℤ) : ℤ := if 0 < a ∧ e < 0 then 1 else if a < 0 ∧ 0 < e then -1 else 0

theorem s_pow_mul_add' {M A E : ℕ} (hE : E < 2 ^ M) : s (2 ^ M * A + E) = s A + s E := by
  rw [add_comm, s_add_two_pow_mul hE, add_comm]

/-- `s(2^M A - E) + s(E - 1) = s(A - 1) + M` for `A ≥ 1`, `1 ≤ E ≤ 2^M`. -/
theorem s_pow_mul_sub {M A E : ℕ} (hA : 1 ≤ A) (hE1 : 1 ≤ E) (hE : E ≤ 2 ^ M) :
    s (2 ^ M * A - E) + s (E - 1) = s (A - 1) + M := by
  have e : 2 ^ M * A - E = (2 ^ M - 1 - (E - 1)) + 2 ^ M * (A - 1) := by
    have : 2 ^ M * A = 2 ^ M * (A - 1) + 2 ^ M := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  rw [e, s_add_two_pow_mul (by omega)]
  have := s_complement (m := M) (c := E - 1) (by omega)
  omega

theorem sOut_nat {R n : ℕ} (hn : n < 2 ^ R) : sOut R (n : ℤ) = s n := by
  unfold sOut
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hn), Int.toNat_natCast]

/-- `(-N - 1) mod 2^R = 2^R - 1 - N`, so its digit sum is `R - s(N)`. -/
theorem sOut_neg {R N : ℕ} (hN : N < 2 ^ R) : sOut R (-(N : ℤ) - 1) + s N = R := by
  unfold sOut
  have e : -(N : ℤ) - 1 = ((2 ^ R - 1 - N : ℕ) : ℤ) + 2 ^ R * (-1) := by
    have : 1 ≤ 2 ^ R := Nat.one_le_two_pow
    push_cast [show N ≤ 2 ^ R - 1 by omega, this]; ring
  rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity)
    (by have : 2 ^ R - 1 - N < 2 ^ R := by omega
        exact_mod_cast this), Int.toNat_natCast]
  have := s_complement hN
  omega

theorem neg_sub_one_ediv_two_pow {R N : ℕ} (hN : N < 2 ^ R) : (-(N : ℤ) - 1) / 2 ^ R = -1 := by
  have hR : (0 : ℤ) < 2 ^ R := by positivity
  have hNR : (N : ℤ) < 2 ^ R := by exact_mod_cast hN
  have e := Int.add_mul_ediv_right (-(N : ℤ) - 1) 1 hR.ne'
  have h0 : (-(N : ℤ) - 1 + 1 * 2 ^ R) / 2 ^ R = 0 := Int.ediv_eq_zero_of_lt (by linarith)
    (by linarith)
  linarith

/-- **Lemma `lem:T`, for one form** (with the weaker hypothesis `|e| < 2^M` in place of the paper's
`|e| < 2^{M-2}`): if `a ≠ 0` and `|a| 2^{M+1} + |e| + 1 < 2^{R'}`, a block with value `2^M a + e`
or `2^{M+1} a + e` entered with the carry `c*` leaves `c*`, and the digit sum of its outputs
changes by `δ(a, e)` from `M` to `M + 1`. -/
theorem toggle_form {a e : ℤ} {M R : ℕ} (ha : a ≠ 0) (he : |e| < 2 ^ M)
    (hR : |a| * 2 ^ (M + 1) + |e| + 1 < 2 ^ R) :
    (2 ^ M * a + e + (if 0 < a then 0 else -1)) / 2 ^ R = (if 0 < a then 0 else -1) ∧
    (2 ^ (M + 1) * a + e + (if 0 < a then 0 else -1)) / 2 ^ R = (if 0 < a then 0 else -1) ∧
    (sOut R (2 ^ (M + 1) * a + e + (if 0 < a then 0 else -1)) : ℤ) -
      sOut R (2 ^ M * a + e + (if 0 < a then 0 else -1)) = deltaT a e := by
  have hRpos : (0 : ℤ) < 2 ^ R := by positivity
  have hM1 : (2 : ℤ) ^ (M + 1) = 2 * 2 ^ M := by rw [pow_succ]; ring
  set A := a.natAbs with hAdef
  set E := e.natAbs with hEdef
  have hA1 : 1 ≤ A := Int.natAbs_pos.2 ha
  have hAZ : |a| = (A : ℤ) := Int.abs_eq_natAbs a
  have hEZ : |e| = (E : ℤ) := Int.abs_eq_natAbs e
  have hEM : E < 2 ^ M := by rw [hEZ] at he; exact_mod_cast he
  have hRn : A * 2 ^ (M + 1) + E + 1 < 2 ^ R := by
    rw [hAZ, hEZ] at hR; exact_mod_cast hR
  have hpowM : 2 ^ M ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA2 : 2 ^ M * A ≤ A * 2 ^ (M + 1) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hpowM
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · -- `a < 0`: `c* = -1`
    rw [ite_eq_right (by omega)]
    have haA : a = -(A : ℤ) := by rw [hAdef]; omega
    have hδ : deltaT a e = if 0 < e then -1 else 0 := by
      unfold deltaT; split_ifs <;> omega
    rcases le_or_gt e 0 with hle | hgt
    · -- `e ≤ 0`
      have heE : e = -(E : ℤ) := by rw [hEdef]; omega
      have hv : ∀ k : ℕ, k ≤ M + 1 → 2 ^ k * a + e + -1 = -((2 ^ k * A + E : ℕ) : ℤ) - 1 := by
        intro k _; rw [haA, heE]; push_cast; ring
      have hb : ∀ k : ℕ, k ≤ M + 1 → 2 ^ k * A + E < 2 ^ R := by
        intro k hk
        have : 2 ^ k ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) hk
        have : 2 ^ k * A ≤ A * 2 ^ (M + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ this
        omega
      rw [hv M (by omega), hv (M + 1) le_rfl, neg_sub_one_ediv_two_pow (hb M (by omega)),
        neg_sub_one_ediv_two_pow (hb (M + 1) le_rfl), hδ, ite_eq_right (by omega)]
      refine ⟨rfl, rfl, ?_⟩
      have h1 := sOut_neg (hb M (by omega))
      have h2 := sOut_neg (hb (M + 1) le_rfl)
      rw [s_pow_mul_add' hEM] at h1
      rw [s_pow_mul_add' (lt_of_lt_of_le hEM hpowM)] at h2
      omega
    · -- `e > 0`
      have heE : e = (E : ℤ) := by rw [hEdef]; omega
      have hE1 : 1 ≤ E := by omega
      have hge : ∀ k : ℕ, M ≤ k → E ≤ 2 ^ k * A := by
        intro k hk
        have : 2 ^ M ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        have : 2 ^ k ≤ 2 ^ k * A := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hv : ∀ k : ℕ, M ≤ k → 2 ^ k * a + e + -1 = -((2 ^ k * A - E : ℕ) : ℤ) - 1 := by
        intro k hk
        rw [haA, heE]; push_cast [hge k hk]; ring
      have hb : ∀ k : ℕ, k ≤ M + 1 → 2 ^ k * A - E < 2 ^ R := by
        intro k hk
        have : 2 ^ k ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) hk
        have : 2 ^ k * A ≤ A * 2 ^ (M + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ this
        omega
      rw [hv M le_rfl, hv (M + 1) (by omega), neg_sub_one_ediv_two_pow (hb M (by omega)),
        neg_sub_one_ediv_two_pow (hb (M + 1) le_rfl), hδ, ite_eq_left hgt]
      refine ⟨rfl, rfl, ?_⟩
      have h1 := sOut_neg (hb M (by omega))
      have h2 := sOut_neg (hb (M + 1) le_rfl)
      have h3 := s_pow_mul_sub (M := M) hA1 hE1 (by omega)
      have h4 := s_pow_mul_sub (M := M + 1) hA1 hE1 (by omega)
      omega
  · -- `a > 0`: `c* = 0`
    rw [ite_eq_left hpos]
    have haA : a = (A : ℤ) := by rw [hAdef]; omega
    have hδ : deltaT a e = if e < 0 then 1 else 0 := by
      unfold deltaT; split_ifs <;> omega
    rcases le_or_gt 0 e with hle | hlt
    · -- `e ≥ 0`
      have heE : e = (E : ℤ) := by rw [hEdef]; omega
      have hv : ∀ k : ℕ, 2 ^ k * a + e + 0 = ((2 ^ k * A + E : ℕ) : ℤ) := by
        intro k; rw [haA, heE]; push_cast; ring
      have hb : ∀ k : ℕ, k ≤ M + 1 → 2 ^ k * A + E < 2 ^ R := by
        intro k hk
        have : 2 ^ k ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) hk
        have : 2 ^ k * A ≤ A * 2 ^ (M + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ this
        omega
      rw [hv M, hv (M + 1), hδ, ite_eq_right (by omega),
        Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hb M (by omega)),
        Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hb (M + 1) le_rfl),
        sOut_nat (hb M (by omega)), sOut_nat (hb (M + 1) le_rfl),
        s_pow_mul_add' hEM, s_pow_mul_add' (lt_of_lt_of_le hEM hpowM)]
      exact ⟨rfl, rfl, by ring⟩
    · -- `e < 0`
      have heE : e = -(E : ℤ) := by rw [hEdef]; omega
      have hE1 : 1 ≤ E := by omega
      have hge : ∀ k : ℕ, M ≤ k → E ≤ 2 ^ k * A := by
        intro k hk
        have : 2 ^ M ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        have : 2 ^ k ≤ 2 ^ k * A := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hv : ∀ k : ℕ, M ≤ k → 2 ^ k * a + e + 0 = ((2 ^ k * A - E : ℕ) : ℤ) := by
        intro k hk
        rw [haA, heE]; push_cast [hge k hk]; ring
      have hb : ∀ k : ℕ, k ≤ M + 1 → 2 ^ k * A - E < 2 ^ R := by
        intro k hk
        have : 2 ^ k ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) hk
        have : 2 ^ k * A ≤ A * 2 ^ (M + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ this
        omega
      rw [hv M le_rfl, hv (M + 1) (by omega), hδ, ite_eq_left hlt,
        Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hb M (by omega)),
        Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hb (M + 1) le_rfl),
        sOut_nat (hb M (by omega)), sOut_nat (hb (M + 1) le_rfl)]
      refine ⟨rfl, rfl, ?_⟩
      have h3 := s_pow_mul_sub (M := M) hA1 hE1 (by omega)
      have h4 := s_pow_mul_sub (M := M + 1) hA1 hE1 (by omega)
      omega

/-- The dot product of an integer vector with an integer vector. -/
def dotZZ {t : ℕ} (c : Fin t → ℤ) (Z : Fin t → ℤ) : ℤ := ∑ e, c e * Z e

/-- **Lemma `lem:T`** (Paper IV), for one form `j`, in the paper's setting: `Y ∈ {1, …, m + 1}^t`
(entries at most `m + 1` suffice) with `c · Y ≠ 0`, `Z ∈ ℤ^t` with `2^M > 4 W |c · Z|` and
`X_M = 2^M Y + Z`, `X_{M+1} = 2^{M+1} Y + Z`, the entries of `X_M` nonnegative, and
`2^{R'} ≥ 2^{M+5} W C₀ t (m + 1)` (the paper's `R' ≥ M + 5 + log₂(W C₀ t (m + 1))`). Then a block
with content `X_M` or `X_{M+1}` entered with `c*` leaves `c*`, and replacing `X_M` by `X_{M+1}`
changes the digit sum of the outputs by `δ(Y, Z)`: `+1` if `c · Y > 0 > c · Z`, `-1` if
`c · Y < 0 < c · Z`, `0` otherwise. -/
theorem lemma_toggles {t C₀ W m M R : ℕ} (hW : 1 ≤ W) (c : Fin t → ℤ) (hC : ∀ e, |c e| ≤ C₀)
    (Y : Fin t → ℕ) (hY : ∀ e, Y e ≤ m + 1) (hcY : dotZ c Y ≠ 0) (Z : Fin t → ℤ)
    (hZ : 4 * W * |dotZZ c Z| < 2 ^ M)
    (hX0 : ∀ e, 0 ≤ 2 ^ M * (Y e : ℤ) + Z e)
    (hR : 2 ^ (M + 5) * (W * C₀ * t * (m + 1)) ≤ 2 ^ R) :
    let X : ℕ → Fin t → ℕ := fun k e => (2 ^ k * (Y e : ℤ) + Z e).toNat
    let cs : ℤ := if 0 < dotZ c Y then 0 else -1
    blockCarry W R c (X M) cs = cs ∧ blockCarry W R c (X (M + 1)) cs = cs ∧
    (sOut R ((W : ℤ) * dotZ c (X (M + 1)) + cs) : ℤ) - sOut R ((W : ℤ) * dotZ c (X M) + cs) =
      deltaT (dotZ c Y) (dotZZ c Z) := by
  have hX1 : ∀ e, 0 ≤ 2 ^ (M + 1) * (Y e : ℤ) + Z e := by
    intro e
    have h0 := hX0 e
    have h1 : (0 : ℤ) ≤ 2 ^ M * (Y e : ℤ) := by positivity
    rw [pow_succ]; nlinarith
  intro X cs
  set a : ℤ := (W : ℤ) * dotZ c Y
  set e : ℤ := (W : ℤ) * dotZZ c Z
  have hWpos : (0 : ℤ) < W := by exact_mod_cast hW
  have hdotX : ∀ k : ℕ, (∀ e', 0 ≤ 2 ^ k * (Y e' : ℤ) + Z e') →
      (W : ℤ) * dotZ c (X k) = 2 ^ k * a + e := by
    intro k hk
    simp only [X, dotZ, a, e, dotZZ, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro e' _
    rw [Int.toNat_of_nonneg (hk e')]; ring
  have hsign : (0 < a ↔ 0 < dotZ c Y) := by
    simp only [a]; constructor
    · intro h; exact pos_of_mul_pos_right h hWpos.le
    · intro h; exact mul_pos hWpos h
  have hcs : cs = if 0 < a then 0 else -1 := by simp only [cs, hsign]
  have ha : a ≠ 0 := mul_ne_zero (by omega) hcY
  have he : |e| < 2 ^ M := by
    simp only [e]; rw [abs_mul, Nat.abs_cast]
    have : (W : ℤ) * |dotZZ c Z| ≤ 4 * W * |dotZZ c Z| := by
      have := abs_nonneg (dotZZ c Z); nlinarith
    exact_mod_cast (show ((W : ℤ) * |dotZZ c Z| < 2 ^ M) by
      have h := hZ; linarith)
  have haK : |a| ≤ ((W * C₀ * t * (m + 1) : ℕ) : ℤ) := by
    simp only [a]; rw [abs_mul, Nat.abs_cast]
    have := abs_dotZ_le (m' := m + 1) hC hY
    push_cast at this ⊢
    calc (W : ℤ) * |dotZ c Y| ≤ W * ((C₀ : ℤ) * t * (m + 1)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (W : ℤ) * C₀ * t * (m + 1) := by ring
  have hRbound : |a| * 2 ^ (M + 1) + |e| + 1 < 2 ^ R := by
    have hK1 : (1 : ℤ) ≤ ((W * C₀ * t * (m + 1) : ℕ) : ℤ) := by
      have : (1 : ℤ) ≤ |a| := Int.one_le_abs ha
      linarith
    have hRZ : (2 : ℤ) ^ (M + 5) * ((W * C₀ * t * (m + 1) : ℕ) : ℤ) ≤ 2 ^ R := by
      exact_mod_cast hR
    have h2 : (2 : ℤ) ^ (M + 5) = 16 * 2 ^ (M + 1) := by ring
    have h3 : (2 : ℤ) ^ (M + 1) = 2 * 2 ^ M := by rw [pow_succ]; ring
    have hM0 : (1 : ℤ) ≤ 2 ^ M := one_le_pow₀ (by norm_num)
    have : |a| * 2 ^ (M + 1) ≤ ((W * C₀ * t * (m + 1) : ℕ) : ℤ) * 2 ^ (M + 1) :=
      mul_le_mul_of_nonneg_right haK (by positivity)
    nlinarith
  obtain ⟨h1, h2, h3⟩ := toggle_form (M := M) (R := R) ha he hRbound
  rw [← hcs] at h1 h2 h3
  have hδ : deltaT a e = deltaT (dotZ c Y) (dotZZ c Z) := by
    have hs2 : (0 < e ↔ 0 < dotZZ c Z) := by
      simp only [e]; constructor
      · intro h; exact pos_of_mul_pos_right h hWpos.le
      · intro h; exact mul_pos hWpos h
    have hs3 : (e < 0 ↔ dotZZ c Z < 0) := by
      simp only [e]; constructor
      · intro h; by_contra h'; push Not at h'; have := mul_nonneg hWpos.le h'; linarith
      · intro h; exact mul_neg_of_pos_of_neg hWpos h
    have hs4 : (a < 0 ↔ dotZ c Y < 0) := by
      simp only [a]; constructor
      · intro h; by_contra h'; push Not at h'; have := mul_nonneg hWpos.le h'; linarith
      · intro h; exact mul_neg_of_pos_of_neg hWpos h
    simp only [deltaT, hsign, hs2, hs3, hs4]
  refine ⟨?_, ?_, ?_⟩
  · unfold blockCarry; rw [hdotX M hX0]; exact h1
  · unfold blockCarry; rw [hdotX (M + 1) hX1]; exact h2
  · rw [hdotX M hX0, hdotX (M + 1) hX1, h3, hδ]

end DigitSums

#print axioms DigitSums.lemma_toggles
#print axioms DigitSums.toggle_form
