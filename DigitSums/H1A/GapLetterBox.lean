import Mathlib
import DigitSums.H1A.GapLetterMajor
import DigitSums.H1A.Spec
import DigitSums.H1A.InternalSpecs
/-!
# The "one denominator small" box estimate (v4.3 ll. 958–1004, `W = 2`)

`box_major`: for a box `(X, X+Y]` with `X ≥ e^{200}`, `X^{999/1000} ≤ Y ≤ X`, a weight `h₀`
periodic modulo `2^j ≤ X^{1/100}` with `|h₀| ≤ 1`, and a slow twist `e(βm)` with `|β| Y ≤ 1`,
`|Σ_{X < m ≤ X+Y} (Λ(m) − 2·1_{m odd}) h₀(m) e(βm)| ≤ C Y (log X)^D (X^{−1/1000} + e^{−c log X/X(log X)})`.

Steps (as in v4.3): expand `h₀` on odd `m` in characters modulo `2^j` (coefficients `≤ 1`),
the principal character matches the periodic model `2·1_{odd} h₀` up to `O(2^j)`, even `m`
contribute only powers of `2`, the remaining character sums are `GapLetter.major_arc`, and the
twist is removed by partial summation (prefixes shorter than `X^{99/100}` bounded trivially).
-/

namespace GapLetter

open Complex H4P.HL.D.Inputs.MV07 Finset
open scoped Classical

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

/-! ## Periodic sums -/

theorem periodic_shift {f : ℕ → ℂ} {M : ℕ} (hf : ∀ m, f (m + M) = f m) (r t : ℕ) :
    f (r + M * t) = f r := by
  induction t with
  | zero => simp
  | succ t ih => rw [mul_add, mul_one, ← add_assoc, hf, ih]

theorem periodic_mod {f : ℕ → ℂ} {M : ℕ} (hf : ∀ m, f (m + M) = f m) (m : ℕ) :
    f m = f (m % M) := by
  conv_lhs => rw [← Nat.mod_add_div m M]
  exact periodic_shift hf _ _

theorem periodic_block {f : ℕ → ℂ} {M : ℕ} (hf : ∀ m, f (m + M) = f m) (c : ℕ) :
    ∑ m ∈ Ico c (c + M), f m = ∑ m ∈ range M, f m := by
  induction c with
  | zero => rw [zero_add, range_eq_Ico]
  | succ c ih =>
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; simp
    have h1 : ∑ m ∈ Ico c (c + M + 1), f m = f c + ∑ m ∈ Ico (c + 1) (c + M + 1), f m :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega) f
    have h2 : ∑ m ∈ Ico c (c + M + 1), f m = ∑ m ∈ Ico c (c + M), f m + f (c + M) :=
      Finset.sum_Ico_succ_top (by omega) f
    rw [show c + M = c + M from rfl, hf] at h2
    rw [show c + 1 + M = c + M + 1 by ring, ← ih]
    linear_combination h2 - h1

/-- Sums over `t` full periods plus a remainder. -/
theorem periodic_interval {f : ℕ → ℂ} {M : ℕ} (hM : 0 < M) (hf : ∀ m, f (m + M) = f m)
    {B : ℝ} (hB : ∀ m, ‖f m‖ ≤ B) (c i : ℕ) :
    ‖∑ m ∈ Ico c (c + i), f m - ((i : ℝ) / M : ℝ) * ∑ m ∈ range M, f m‖ ≤ 2 * M * B := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < M ∧ i = M * t + r :=
    ⟨i / M, i % M, Nat.mod_lt _ hM, (Nat.div_add_mod i M).symm⟩
  have hfull : ∀ t, ∑ m ∈ Ico c (c + M * t), f m = (t : ℂ) * ∑ m ∈ range M, f m := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show c + M * (t + 1) = c + M * t + M by ring,
        ← Finset.sum_Ico_consecutive _ (by omega : c ≤ c + M * t) (by omega), ih,
        periodic_block hf]
      push_cast; ring
  rw [← Finset.sum_Ico_consecutive _ (by omega : c ≤ c + M * t) (by omega : c + M * t ≤ c + (M * t + r)),
    hfull]
  have hMr : (M : ℝ) ≠ 0 := by positivity
  have e : ((M * t + r : ℕ) : ℝ) / M = t + (r : ℝ) / M := by push_cast; field_simp
  rw [e]
  have hrest : ‖∑ m ∈ Ico (c + M * t) (c + (M * t + r)), f m‖ ≤ r * B := by
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun m _ => hB m) ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; push_cast
    rw [show c + (M * t + r) - (c + M * t) = r by omega]
  have hper : ‖∑ m ∈ range M, f m‖ ≤ M * B := by
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun m _ => hB m) ?_
    simp
  have e2 : (t : ℂ) * ∑ m ∈ range M, f m + ∑ m ∈ Ico (c + M * t) (c + (M * t + r)), f m -
      (((t + (r : ℝ) / M : ℝ)) : ℂ) * ∑ m ∈ range M, f m =
      ∑ m ∈ Ico (c + M * t) (c + (M * t + r)), f m - (((r : ℝ) / M : ℝ) : ℂ) *
        ∑ m ∈ range M, f m := by push_cast; ring
  push_cast at e2 ⊢
  rw [e2]
  refine le_trans (norm_sub_le _ _) ?_
  rw [norm_mul]
  have hrM : ‖((r : ℂ) / (M : ℂ))‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one (by positivity)]
    exact_mod_cast hr.le
  have hrB : (r : ℝ) * B ≤ M * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) hB0
  nlinarith [norm_nonneg ((r : ℂ) / (M : ℂ)), norm_nonneg (∑ m ∈ range M, f m)]

/-! ## Character expansion modulo `2^j` -/

/-- Coefficient of `χ` in the expansion of `h₀` on units modulo `2^j`. -/
def hhat (j : ℕ) (h0 : ℕ → ℂ) (χ : DirichletCharacter ℂ (2 ^ j)) : ℂ :=
  (1 / ((2 ^ j : ℕ).totient : ℂ)) *
    ∑ u : (ZMod (2 ^ j))ˣ, h0 (u : ZMod (2 ^ j)).val * χ ((u⁻¹ : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j))

theorem hhat_norm_le (j : ℕ) (h0 : ℕ → ℂ) (hb : ∀ m, ‖h0 m‖ ≤ 1)
    (χ : DirichletCharacter ℂ (2 ^ j)) : ‖hhat j h0 χ‖ ≤ 1 := by
  haveI : NeZero (2 ^ j) := ⟨by positivity⟩
  unfold hhat
  have hφ : (0 : ℝ) < ((2 ^ j : ℕ).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by positivity)
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hs : ‖∑ u : (ZMod (2 ^ j))ˣ, h0 (u : ZMod (2 ^ j)).val *
      χ ((u⁻¹ : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j))‖ ≤ ((2 ^ j : ℕ).totient : ℝ) := by
    refine le_trans (norm_sum_le _ _) ?_
    have : ∀ u : (ZMod (2 ^ j))ˣ, ‖h0 (u : ZMod (2 ^ j)).val *
        χ ((u⁻¹ : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j))‖ ≤ 1 := by
      intro u
      rw [norm_mul]
      have h1 := hb (u : ZMod (2 ^ j)).val
      have h2 : ‖χ ((u⁻¹ : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j))‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
      nlinarith [norm_nonneg (h0 (u : ZMod (2 ^ j)).val)]
    refine le_trans (Finset.sum_le_sum fun u _ => this u) ?_
    simp [ZMod.card_units_eq_totient]
  rw [one_div_mul_eq_div, div_le_one hφ]; exact hs

theorem odd_iff_isUnit {j : ℕ} (hj : 1 ≤ j) (m : ℕ) :
    IsUnit ((m : ZMod (2 ^ j))) ↔ m % 2 = 1 := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm,
    Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  omega

theorem char_expansion {j : ℕ} (hj : 1 ≤ j) (h0 : ℕ → ℂ) (hper : ∀ m, h0 (m + 2 ^ j) = h0 m)
    (m : ℕ) :
    (if m % 2 = 1 then h0 m else 0) =
      ∑ χ : DirichletCharacter ℂ (2 ^ j), hhat j h0 χ * χ (m : ZMod (2 ^ j)) := by
  haveI : NeZero (2 ^ j) := ⟨by positivity⟩
  have hφ : ((2 ^ j : ℕ).totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by positivity)).ne'
  split_ifs with hm
  · have hu : IsUnit ((m : ZMod (2 ^ j))) := (odd_iff_isUnit hj m).mpr hm
    have horth : ∀ u : (ZMod (2 ^ j))ˣ, ∑ χ : DirichletCharacter ℂ (2 ^ j),
        χ ((u⁻¹ : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j)) * χ (m : ZMod (2 ^ j)) =
        if (u : ZMod (2 ^ j)) = m then ((2 ^ j : ℕ).totient : ℂ) else 0 := by
      intro u
      have := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (u.isUnit) (m : ZMod (2 ^ j))
      simpa [Units.val_inv_eq_inv_val] using this
    have hre : ∑ χ : DirichletCharacter ℂ (2 ^ j), hhat j h0 χ * χ (m : ZMod (2 ^ j)) =
        (1 / ((2 ^ j : ℕ).totient : ℂ)) * ∑ u : (ZMod (2 ^ j))ˣ, h0 (u : ZMod (2 ^ j)).val *
          ∑ χ : DirichletCharacter ℂ (2 ^ j),
            χ ((u⁻¹ : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j)) * χ (m : ZMod (2 ^ j)) := by
      unfold hhat
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun χ _ => by ring
    rw [hre]
    simp_rw [horth]
    rw [Fintype.sum_eq_single hu.unit]
    · rw [if_pos (by simp)]
      have hval : ((hu.unit : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j)).val = m % 2 ^ j := by
        simp [ZMod.val_natCast]
      rw [hval, ← periodic_mod hper]
      field_simp
    · intro u hne
      rw [if_neg]; · simp
      intro h; apply hne; ext; simpa using h
  · have hnu : ¬ IsUnit ((m : ZMod (2 ^ j))) := fun h => hm ((odd_iff_isUnit hj m).mp h)
    simp [MulChar.map_nonunit _ hnu]

/-! ## Sums over a full period of a character -/

theorem sum_range_zmod {M : ℕ} [NeZero M] (g : ZMod M → ℂ) :
    ∑ a ∈ range M, g (a : ZMod M) = ∑ a : ZMod M, g a := by
  rw [Finset.sum_range]
  apply Fintype.sum_bijective (fun i : Fin M => ((i : ℕ) : ZMod M))
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => ?_, by simp [ZMod.card]⟩
    have h' := congrArg ZMod.val h
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h'
    exact Fin.ext h'
  · intro i; rfl

theorem char_period_sum {j : ℕ} (χ : DirichletCharacter ℂ (2 ^ j)) :
    ∑ a ∈ range (2 ^ j), χ (a : ZMod (2 ^ j)) =
      if χ = 1 then ((2 ^ j : ℕ).totient : ℂ) else 0 := by
  haveI : NeZero (2 ^ j) := ⟨by positivity⟩
  rw [sum_range_zmod (fun a => χ a)]
  split_ifs with h
  · subst h
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · exact MulChar.sum_eq_zero_of_ne_one h

theorem totient_two_pow' {j : ℕ} (hj : 1 ≤ j) : (((2 ^ j : ℕ).totient : ℕ) : ℝ) = 2 ^ j / 2 := by
  rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
  push_cast
  rw [show (2 : ℝ) ^ j = 2 ^ (j - 1) * 2 by rw [← pow_succ]; congr 1; omega]
  ring

/-- `‖e(a) − e(b)‖ ≤ 2π|a − b|`. -/
theorem eC_lip (a b : ℝ) : ‖DigitSums.H1A.Spec.eC a - DigitSums.H1A.Spec.eC b‖ ≤
    2 * Real.pi * |a - b| := by
  unfold DigitSums.H1A.Spec.eC
  have e : Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) -
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ)) *
        (Complex.exp (Complex.I * ((2 * Real.pi * (a - b) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; push_cast; ring_nf
  rw [e, norm_mul]
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (b : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [h1, one_mul]
  refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]

/-- **Partial summation** against a slow twist. -/
theorem abel_twist (a : ℕ → ℂ) (c Y : ℕ) (β P : ℝ)
    (hP : ∀ i ≤ Y, ‖∑ m ∈ Ico c (c + i), a m‖ ≤ P) :
    ‖∑ m ∈ Ico c (c + Y), a m * DigitSums.H1A.Spec.eC (β * m)‖ ≤
      P * (1 + 2 * Real.pi * |β| * Y) := by
  have hP0 : 0 ≤ P := le_trans (norm_nonneg _) (hP 0 (Nat.zero_le _))
  set f : ℕ → ℂ := fun k => DigitSums.H1A.Spec.eC (β * ((c + k : ℕ) : ℝ))
  set g : ℕ → ℂ := fun k => a (c + k)
  have hG : ∀ k, ∑ i ∈ range k, g i = ∑ m ∈ Ico c (c + k), a m := by
    intro k; rw [Finset.sum_Ico_eq_sum_range]; simp [g]
  have e : ∑ m ∈ Ico c (c + Y), a m * DigitSums.H1A.Spec.eC (β * m) =
      ∑ k ∈ range Y, f k • g k := by
    rw [Finset.sum_Ico_eq_sum_range]; simp only [show c + Y - c = Y by omega]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [f, g, smul_eq_mul, mul_comm]
  rw [e, Finset.sum_range_by_parts]
  have hf1 : ∀ k, ‖f k‖ ≤ 1 := by
    intro k; simp only [f]; rw [DigitSums.H1A.Spec.eC, Complex.norm_exp]; simp
  have hfd : ∀ k, ‖f (k + 1) - f k‖ ≤ 2 * Real.pi * |β| := by
    intro k
    refine le_trans (eC_lip _ _) (le_of_eq ?_)
    push_cast; rw [show β * (c + (k + 1)) - β * (c + k) = β by ring]
  refine le_trans (norm_sub_le _ _) ?_
  have t1 : ‖f (Y - 1) • ∑ i ∈ range Y, g i‖ ≤ P := by
    rw [norm_smul, hG]
    calc ‖f (Y - 1)‖ * ‖∑ m ∈ Ico c (c + Y), a m‖ ≤ 1 * P :=
          mul_le_mul (hf1 _) (hP Y le_rfl) (norm_nonneg _) zero_le_one
      _ = P := one_mul P
  have t2 : ‖∑ i ∈ range (Y - 1), (f (i + 1) - f i) • ∑ k ∈ range (i + 1), g k‖ ≤
      (Y : ℝ) * (2 * Real.pi * |β| * P) := by
    refine le_trans (norm_sum_le _ _) ?_
    have : ∀ i ∈ range (Y - 1), ‖(f (i + 1) - f i) • ∑ k ∈ range (i + 1), g k‖ ≤
        2 * Real.pi * |β| * P := by
      intro i hi
      rw [norm_smul, hG]
      exact mul_le_mul (hfd i) (hP (i + 1) (by have := Finset.mem_range.mp hi; omega))
        (norm_nonneg _) (by positivity)
    refine le_trans (Finset.sum_le_sum this) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.sub_le Y 1
  nlinarith

/-! ## Even integers and the character sums of `Λ` -/

theorem even_primePow {m : ℕ} (hm : m % 2 = 0) (hp : IsPrimePow m) : ∃ k, 1 ≤ k ∧ m = 2 ^ k := by
  obtain ⟨p, k, hp, hk, rfl⟩ := hp
  have hp' := hp.nat_prime
  have h2 : 2 ∣ p ^ k := Nat.dvd_of_mod_eq_zero hm
  have : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp').mp
    (Nat.prime_two.dvd_of_dvd_pow h2)).symm
  exact ⟨k, hk, by rw [this]⟩

/-- Even `m < N` carry `Σ Λ(m) ≤ log N`. -/
theorem even_vonMangoldt_le (S : Finset ℕ) (N : ℕ) (hN : 1 ≤ N) (hS : ∀ m ∈ S, m < N) :
    ∑ m ∈ S.filter (fun m => m % 2 = 0), ArithmeticFunction.vonMangoldt m ≤ Real.log N := by
  set T := (S.filter (fun m => m % 2 = 0)).filter (fun m => ArithmeticFunction.vonMangoldt m ≠ 0)
  have hsplit : ∑ m ∈ S.filter (fun m => m % 2 = 0), ArithmeticFunction.vonMangoldt m =
      ∑ m ∈ T, ArithmeticFunction.vonMangoldt m := by
    rw [Finset.sum_filter_ne_zero]
  rw [hsplit]
  have hT : ∀ m ∈ T, ∃ k, 1 ≤ k ∧ m = 2 ^ k ∧ k ≤ Nat.log 2 N := by
    intro m hm
    simp only [T, Finset.mem_filter] at hm
    obtain ⟨k, hk, rfl⟩ := even_primePow hm.1.2 (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hm.2)
    refine ⟨k, hk, rfl, ?_⟩
    exact Nat.le_log_of_pow_le (by norm_num) (le_of_lt (hS _ hm.1.1))
  have hval : ∀ m ∈ T, ArithmeticFunction.vonMangoldt m = Real.log 2 := by
    intro m hm
    obtain ⟨k, hk, rfl, -⟩ := hT m hm
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  have hcard : T.card ≤ Nat.log 2 N := by
    have : T.card ≤ (Finset.Icc 1 (Nat.log 2 N)).card := by
      apply Finset.card_le_card_of_injOn (fun m => Nat.log 2 m)
      · intro m hm
        obtain ⟨k, hk, rfl, hkN⟩ := hT m hm
        simp [Nat.log_pow, hk, hkN]
      · intro m hm m' hm' h
        obtain ⟨k, -, rfl, -⟩ := hT m hm
        obtain ⟨k', -, rfl, -⟩ := hT m' hm'
        simp only [Nat.log_pow (by norm_num : 1 < 2)] at h
        rw [h]
    simpa using this
  have hlog : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  calc (T.card : ℝ) * Real.log 2 ≤ (Nat.log 2 N : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by norm_num))
    _ ≤ Real.log N := hlog

theorem psi_diff_nat {q : ℕ} (χ : DirichletCharacter ℂ q) (X i : ℕ) :
    psiChi χ ((X : ℝ) + i) - psiChi χ X =
      ∑ m ∈ Ico (X + 1) (X + 1 + i), χ (m : ZMod q) *
        ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) := by
  unfold psiChi
  rw [show ((X : ℝ) + i) = ((X + i : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast,
    Nat.floor_natCast]
  rw [show Icc 1 (X + i) = Ico 1 (X + 1 + i) by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    show Icc 1 X = Ico 1 (X + 1) by ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ X + 1) (by omega : X + 1 ≤ X + 1 + i)]
  ring

/-- The un-twisted box sum, reduced to the character sums of `major_arc`. -/
theorem box_untwisted {j : ℕ} (hj : 1 ≤ j) (h0 : ℕ → ℂ) (hper : ∀ m, h0 (m + 2 ^ j) = h0 m)
    (hb : ∀ m, ‖h0 m‖ ≤ 1) (X i : ℕ) (hX : 1 ≤ X) :
    ‖∑ m ∈ Ico (X + 1) (X + 1 + i), ((DigitSums.H1A.InternalSpecs.weightDn m : ℝ) : ℂ) * h0 m‖ ≤
      ∑ χ : DirichletCharacter ℂ (2 ^ j),
        ‖psiChi χ ((X : ℝ) + i) - psiChi χ X - E0 χ * ((i : ℝ) : ℂ)‖ +
      4 * (2 : ℝ) ^ j * 2 ^ j + Real.log (X + 1 + i : ℕ) := by
  haveI : NeZero (2 ^ j) := ⟨by positivity⟩
  set M := 2 ^ j with hM
  have hMpos : 0 < M := by positivity
  -- pointwise decomposition
  have hpt : ∀ m, ((DigitSums.H1A.InternalSpecs.weightDn m : ℝ) : ℂ) * h0 m =
      ∑ χ : DirichletCharacter ℂ M, hhat j h0 χ *
        (χ (m : ZMod M) * ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) - 2 * χ (m : ZMod M)) +
      (if m % 2 = 1 then 0 else ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * h0 m) := by
    intro m
    have hce := char_expansion hj h0 hper m
    have e1 : ∑ χ : DirichletCharacter ℂ M, hhat j h0 χ *
        (χ (m : ZMod M) * ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) - 2 * χ (m : ZMod M)) =
        (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) - 2) *
          ∑ χ : DirichletCharacter ℂ M, hhat j h0 χ * χ (m : ZMod M) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun χ _ => by ring
    rw [e1, ← hce]
    unfold DigitSums.H1A.InternalSpecs.weightDn
    split_ifs with h <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun m _ => hpt m, Finset.sum_add_distrib, Finset.sum_comm]
  -- per character
  have hchar : ∀ χ : DirichletCharacter ℂ M,
      ∑ m ∈ Ico (X + 1) (X + 1 + i), hhat j h0 χ *
        (χ (m : ZMod M) * ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) - 2 * χ (m : ZMod M)) =
      hhat j h0 χ * (psiChi χ ((X : ℝ) + i) - psiChi χ X - E0 χ * ((i : ℝ) : ℂ)) +
        hhat j h0 χ * (E0 χ * ((i : ℝ) : ℂ) - 2 * ∑ m ∈ Ico (X + 1) (X + 1 + i), χ (m : ZMod M)) := by
    intro χ
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← psi_diff_nat, ← Finset.mul_sum]
    ring
  have hMc : ((M : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hmodel : ∀ χ : DirichletCharacter ℂ M,
      ‖E0 χ * ((i : ℝ) : ℂ) - 2 * ∑ m ∈ Ico (X + 1) (X + 1 + i), χ (m : ZMod M)‖ ≤ 4 * M := by
    intro χ
    have hpi := periodic_interval (f := fun m => χ (m : ZMod M)) hMpos
      (fun m => by push_cast; simp) (B := 1) (fun m => DirichletCharacter.norm_le_one _ _)
      (X + 1) i
    rw [char_period_sum] at hpi
    have htot : (((M : ℕ).totient : ℕ) : ℝ) = M / 2 := by rw [hM]; push_cast; exact totient_two_pow' hj
    have e : E0 χ * ((i : ℝ) : ℂ) - 2 * ∑ m ∈ Ico (X + 1) (X + 1 + i), χ (m : ZMod M) =
        -2 * (∑ m ∈ Ico (X + 1) (X + 1 + i), χ (m : ZMod M) -
          (((i : ℝ) / M : ℝ) : ℂ) * (if χ = 1 then ((M.totient : ℕ) : ℂ) else 0)) := by
      unfold E0
      split_ifs with h
      · have : ((M.totient : ℕ) : ℂ) = ((M : ℝ) / 2 : ℝ) := by
          rw [← htot]; push_cast; rfl
        rw [this]; push_cast; field_simp; ring
      · ring
    rw [e, norm_mul]
    have : ‖(-2 : ℂ)‖ = 2 := by simp
    rw [this]
    have := hpi
    nlinarith [norm_nonneg (∑ m ∈ Ico (X + 1) (X + 1 + i), χ (m : ZMod M) -
          (((i : ℝ) / M : ℝ) : ℂ) * (if χ = 1 then ((M.totient : ℕ) : ℂ) else 0))]
  rw [Finset.sum_congr rfl fun χ _ => hchar χ, Finset.sum_add_distrib]
  have hev : ‖∑ m ∈ Ico (X + 1) (X + 1 + i),
      (if m % 2 = 1 then 0 else ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * h0 m)‖ ≤
      Real.log (X + 1 + i : ℕ) := by
    refine le_trans (norm_sum_le _ _) ?_
    have h1 : ∀ m ∈ Ico (X + 1) (X + 1 + i), ‖(if m % 2 = 1 then 0 else
        ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * h0 m)‖ ≤
        if m % 2 = 0 then ArithmeticFunction.vonMangoldt m else 0 := by
      intro m _
      split_ifs with h1 h2 h2
      · omega
      · simp
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        nlinarith [hb m, ArithmeticFunction.vonMangoldt_nonneg (n := m)]
      · omega
    refine le_trans (Finset.sum_le_sum h1) ?_
    rw [← Finset.sum_filter]
    exact even_vonMangoldt_le _ _ (by omega) (fun m hm => (Finset.mem_Ico.mp hm).2)
  have hcardM : (Fintype.card (DirichletCharacter ℂ M) : ℝ) ≤ (2 : ℝ) ^ j := card_dc_le j
  have hsum2 : ‖∑ χ : DirichletCharacter ℂ M, hhat j h0 χ *
      (E0 χ * ((i : ℝ) : ℂ) - 2 * ∑ m ∈ Ico (X + 1) (X + 1 + i), χ (m : ZMod M))‖ ≤
      4 * (2 : ℝ) ^ j * 2 ^ j := by
    refine le_trans (norm_sum_le _ _) ?_
    have : ∀ χ : DirichletCharacter ℂ M, ‖hhat j h0 χ *
        (E0 χ * ((i : ℝ) : ℂ) - 2 * ∑ m ∈ Ico (X + 1) (X + 1 + i), χ (m : ZMod M))‖ ≤ 4 * M := by
      intro χ
      rw [norm_mul]
      have := hhat_norm_le j h0 hb χ
      nlinarith [hmodel χ, norm_nonneg (hhat j h0 χ), norm_nonneg (E0 χ * ((i : ℝ) : ℂ) -
        2 * ∑ m ∈ Ico (X + 1) (X + 1 + i), χ (m : ZMod M))]
    refine le_trans (Finset.sum_le_sum fun χ _ => this χ) ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have hMr : ((M : ℕ) : ℝ) = (2 : ℝ) ^ j := by rw [hM]; push_cast; ring
    rw [hMr]
    nlinarith [hcardM]
  have hsum1 : ‖∑ χ : DirichletCharacter ℂ M, hhat j h0 χ *
      (psiChi χ ((X : ℝ) + i) - psiChi χ X - E0 χ * ((i : ℝ) : ℂ))‖ ≤
      ∑ χ : DirichletCharacter ℂ M,
        ‖psiChi χ ((X : ℝ) + i) - psiChi χ X - E0 χ * ((i : ℝ) : ℂ)‖ := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun χ _ => ?_)
    rw [norm_mul]
    have := hhat_norm_le j h0 hb χ
    nlinarith [norm_nonneg (psiChi χ ((X : ℝ) + i) - psiChi χ X - E0 χ * ((i : ℝ) : ℂ)),
      norm_nonneg (hhat j h0 χ)]
  calc _ ≤ ‖∑ χ : DirichletCharacter ℂ M, hhat j h0 χ *
          (psiChi χ ((X : ℝ) + i) - psiChi χ X - E0 χ * ((i : ℝ) : ℂ)) +
        ∑ χ : DirichletCharacter ℂ M, hhat j h0 χ *
          (E0 χ * ((i : ℝ) : ℂ) - 2 * ∑ m ∈ Ico (X + 1) (X + 1 + i), χ (m : ZMod M))‖ +
        ‖∑ m ∈ Ico (X + 1) (X + 1 + i),
          (if m % 2 = 1 then 0 else ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * h0 m)‖ :=
        norm_add_le _ _
    _ ≤ _ := by
        have := norm_add_le (∑ χ : DirichletCharacter ℂ M, hhat j h0 χ *
          (psiChi χ ((X : ℝ) + i) - psiChi χ X - E0 χ * ((i : ℝ) : ℂ)))
          (∑ χ : DirichletCharacter ℂ M, hhat j h0 χ *
          (E0 χ * ((i : ℝ) : ℂ) - 2 * ∑ m ∈ Ico (X + 1) (X + 1 + i), χ (m : ZMod M)))
        linarith

set_option maxHeartbeats 2000000 in
/-- **Box estimate** ("one denominator small", v4.3 ll. 958–1004, `W = 2`). -/
theorem box_major (hin : Inputs) :
    ∃ c > (0 : ℝ), ∃ (C : ℝ) (D : ℕ), ∀ (j X Y : ℕ) (h0 : ℕ → ℂ) (β : ℝ), 1 ≤ j →
      Real.exp 200 ≤ X → (2 : ℝ) ^ j ≤ (X : ℝ) ^ (1 / 100 : ℝ) →
      (X : ℝ) ^ (999 / 1000 : ℝ) ≤ Y → Y ≤ X →
      (∀ m, h0 (m + 2 ^ j) = h0 m) → (∀ m, ‖h0 m‖ ≤ 1) → |β| * Y ≤ 1 →
      ‖∑ m ∈ Ico (X + 1) (X + 1 + Y), ((DigitSums.H1A.InternalSpecs.weightDn m : ℝ) : ℂ) * h0 m *
          DigitSums.H1A.Spec.eC (β * m)‖ ≤
        C * Y * Real.log X ^ D *
          ((X : ℝ) ^ (-(1 / 1000) : ℝ) + Real.exp (-(c * Real.log X / Xz (Real.log X)))) := by
  obtain ⟨c, hc, Cm, Dm, hmaj⟩ := major_arc hin
  refine ⟨c, hc, (1 + 2 * Real.pi) * (|Cm| + 10), Dm + 1, ?_⟩
  intro j X Y h0 β hj hX hq hY hYX hper hb hβ
  set L := Real.log (X : ℝ) with hL
  have hx0 : 0 < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 200) hX
  have hL200 : 200 ≤ L := by rw [hL, Real.le_log_iff_exp_le hx0]; exact hX
  have hx3 : 3 ≤ (X : ℝ) := by
    have := one_add_le_rpow (a := 1) hx0; rw [Real.rpow_one, ← hL] at this; linarith
  have hX1 : 1 ≤ X := by exact_mod_cast (show (1 : ℝ) ≤ X by linarith)
  have hx1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hpowx : ∀ a b : ℝ, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hx1 h
  have hmulx : ∀ a b : ℝ, (X : ℝ) ^ a * (X : ℝ) ^ b = (X : ℝ) ^ (a + b) := fun a b => (Real.rpow_add hx0 a b).symm
  set w := (X : ℝ) ^ (-(1 / 1000) : ℝ) with hw
  set E := Real.exp (-(c * L / Xz L)) with hE
  have hw0 : 0 ≤ w := Real.rpow_nonneg hx0.le _
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hYr : (Y : ℝ) ≤ (X : ℝ) := by exact_mod_cast hYX
  have hYw : (X : ℝ) ^ (999 / 1000 : ℝ) * w ≤ Y * w := mul_le_mul_of_nonneg_right hY hw0
  have hYw1 : 1 ≤ (Y : ℝ) * w := by
    refine le_trans ?_ hYw
    rw [hw, hmulx]; exact Real.one_le_rpow hx1 (by norm_num)
  have hlog2x : Real.log (2 * (X : ℝ) + 1) ≤ 2 * L := by
    rw [hL, ← Real.log_rpow hx0]
    apply Real.log_le_log (by positivity)
    rw [Real.rpow_two]; nlinarith
  -- prefix bound
  set P := |Cm| * Y * L ^ Dm * ((X : ℝ) ^ (-(1 / 50) : ℝ) + E) + 4 * (X : ℝ) ^ (1 / 50 : ℝ) +
    Real.log (2 * (X : ℝ) + 1) + (X : ℝ) ^ (99 / 100 : ℝ) * (Real.log (2 * (X : ℝ) + 1) + 2) with hP
  have hLDm : 0 ≤ L ^ Dm := by positivity
  have hprefix : ∀ i ≤ Y, ‖∑ m ∈ Ico (X + 1) (X + 1 + i),
      ((DigitSums.H1A.InternalSpecs.weightDn m : ℝ) : ℂ) * h0 m‖ ≤ P := by
    intro i hi
    have hir : (i : ℝ) ≤ Y := by exact_mod_cast hi
    have hlogN : Real.log ((X + 1 + i : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ) + 1) := by
      apply Real.log_le_log (by positivity)
      push_cast; linarith
    by_cases hbig : (X : ℝ) ^ (99 / 100 : ℝ) ≤ i
    · have hu := box_untwisted hj h0 hper hb X i hX1
      have hm := hmaj j (X : ℝ) i hX hq hbig (by linarith)
      have h4 : 4 * (2 : ℝ) ^ j * 2 ^ j ≤ 4 * (X : ℝ) ^ (1 / 50 : ℝ) := by
        have : (2 : ℝ) ^ j * 2 ^ j ≤ (X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) :=
          mul_le_mul hq hq (by positivity) (by positivity)
        rw [hmulx] at this; norm_num at this; nlinarith
      have hCm : Cm * i * L ^ Dm * ((X : ℝ) ^ (-(1 / 50) : ℝ) + E) ≤
          |Cm| * Y * L ^ Dm * ((X : ℝ) ^ (-(1 / 50) : ℝ) + E) := by
        have h0' : 0 ≤ L ^ Dm * ((X : ℝ) ^ (-(1 / 50) : ℝ) + E) := by positivity
        have : Cm * i ≤ |Cm| * Y :=
          le_trans (mul_le_mul_of_nonneg_right (le_abs_self Cm) (Nat.cast_nonneg i))
            (mul_le_mul_of_nonneg_left hir (abs_nonneg Cm))
        nlinarith
      have hxp : (0 : ℝ) ≤ (X : ℝ) ^ (99 / 100 : ℝ) * (Real.log (2 * (X : ℝ) + 1) + 2) := by
        have : 0 ≤ Real.log (2 * (X : ℝ) + 1) := Real.log_nonneg (by linarith)
        positivity
      simp only [hP]
      linarith
    · push Not at hbig
      refine le_trans (norm_sum_le _ _) ?_
      have hterm : ∀ m ∈ Ico (X + 1) (X + 1 + i),
          ‖((DigitSums.H1A.InternalSpecs.weightDn m : ℝ) : ℂ) * h0 m‖ ≤
            Real.log (2 * (X : ℝ) + 1) + 2 := by
        intro m hm
        have hmI := Finset.mem_Ico.mp hm
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hD : |DigitSums.H1A.InternalSpecs.weightDn m| ≤ Real.log (2 * (X : ℝ) + 1) + 2 := by
          unfold DigitSums.H1A.InternalSpecs.weightDn
          have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := m)
          have hΛ0 := ArithmeticFunction.vonMangoldt_nonneg (n := m)
          have hlm : Real.log m ≤ Real.log (2 * (X : ℝ) + 1) := by
            have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
            apply Real.log_le_log (by linarith)
            have : (m : ℝ) ≤ X + 1 + i := by exact_mod_cast hmI.2.le
            linarith
          rw [abs_le]; constructor <;> split_ifs <;> linarith
        have := hb m
        have h0' : 0 ≤ Real.log (2 * (X : ℝ) + 1) + 2 := by
          have : 0 ≤ Real.log (2 * (X : ℝ) + 1) := Real.log_nonneg (by linarith)
          linarith
        nlinarith [abs_nonneg (DigitSums.H1A.InternalSpecs.weightDn m), norm_nonneg (h0 m)]
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hc : ((X + 1 + i - (X + 1) : ℕ) : ℝ) = i := by
        rw [show X + 1 + i - (X + 1) = i by omega]
      rw [hc]
      have h1 : (i : ℝ) * (Real.log (2 * (X : ℝ) + 1) + 2) ≤
          (X : ℝ) ^ (99 / 100 : ℝ) * (Real.log (2 * (X : ℝ) + 1) + 2) := by
        have : 0 ≤ Real.log (2 * (X : ℝ) + 1) := Real.log_nonneg (by linarith)
        exact mul_le_mul_of_nonneg_right hbig.le (by linarith)
      have h2 : 0 ≤ |Cm| * Y * L ^ Dm * ((X : ℝ) ^ (-(1 / 50) : ℝ) + E) := by positivity
      have h3 : 0 ≤ Real.log (2 * (X : ℝ) + 1) := Real.log_nonneg (by linarith)
      simp only [hP]
      nlinarith [Real.rpow_nonneg hx0.le (1 / 50 : ℝ)]
  have habel := abel_twist (fun m => ((DigitSums.H1A.InternalSpecs.weightDn m : ℝ) : ℂ) * h0 m)
    (X + 1) Y β P hprefix
  have hβY : 1 + 2 * Real.pi * |β| * Y ≤ 1 + 2 * Real.pi := by
    have := Real.pi_pos; nlinarith
  -- P in final form
  have hPfin : P ≤ (|Cm| + 10) * Y * L ^ (Dm + 1) * (w + E) := by
    have hu50 : (X : ℝ) ^ (-(1 / 50) : ℝ) ≤ w := hpowx _ _ (by norm_num)
    have hL1 : 1 ≤ L := by linarith
    have hLpow : L ^ Dm ≤ L ^ (Dm + 1) := pow_le_pow_right₀ hL1 (by omega)
    have hLpow1 : L ≤ L ^ (Dm + 1) := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ (Dm + 1) := pow_le_pow_right₀ hL1 (by omega)
    have t1 : |Cm| * Y * L ^ Dm * ((X : ℝ) ^ (-(1 / 50) : ℝ) + E) ≤
        |Cm| * Y * L ^ (Dm + 1) * (w + E) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hLpow (by positivity)) (by linarith)
        (by positivity) (by positivity)
    have t2 : 4 * (X : ℝ) ^ (1 / 50 : ℝ) ≤ 4 * (Y * w) := by
      have : (X : ℝ) ^ (1 / 50 : ℝ) ≤ (X : ℝ) ^ (999 / 1000 : ℝ) * w := by
        rw [hw, hmulx]; exact hpowx _ _ (by norm_num)
      linarith
    have t3 : Real.log (2 * (X : ℝ) + 1) + (X : ℝ) ^ (99 / 100 : ℝ) * (Real.log (2 * (X : ℝ) + 1) + 2) ≤
        6 * L * (Y * w) := by
      have h99 : (X : ℝ) ^ (99 / 100 : ℝ) ≤ Y * w := by
        have : (X : ℝ) ^ (99 / 100 : ℝ) ≤ (X : ℝ) ^ (999 / 1000 : ℝ) * w := by
          rw [hw, hmulx]; exact hpowx _ _ (by norm_num)
        linarith
      have hl0 : 0 ≤ Real.log (2 * (X : ℝ) + 1) := Real.log_nonneg (by linarith)
      nlinarith
    have hYLw : Y * w ≤ Y * L ^ (Dm + 1) * w := by
      have : (Y : ℝ) * w * 1 ≤ Y * w * L ^ (Dm + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have hYLw' : L * (Y * w) ≤ Y * L ^ (Dm + 1) * w := by
      have : L * (Y * w) ≤ L ^ (Dm + 1) * (Y * w) :=
        mul_le_mul_of_nonneg_right hLpow1 (by positivity)
      nlinarith
    have hYLE : 0 ≤ Y * L ^ (Dm + 1) * E := by positivity
    simp only [hP]
    nlinarith
  calc _ ≤ P * (1 + 2 * Real.pi * |β| * Y) := habel
    _ ≤ P * (1 + 2 * Real.pi) := by
        apply mul_le_mul_of_nonneg_left hβY
        exact le_trans (norm_nonneg _) (hprefix 0 (Nat.zero_le _))
    _ ≤ ((|Cm| + 10) * Y * L ^ (Dm + 1) * (w + E)) * (1 + 2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hPfin (by positivity)
    _ = _ := by ring

end

end GapLetter

#print axioms GapLetter.box_major
