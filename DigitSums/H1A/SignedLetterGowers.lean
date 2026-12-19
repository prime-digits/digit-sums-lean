import Mathlib
import DigitSums.H1A.Spec
import DigitSums.H1A.PrefixBridge
/-!
# `thm:signed` Gowers clause from the interval clause and [TZ] (`SignedLetterGowers`)

Paper 1 v4.3 `thm:main`(iii) (= `Spec.thm_signed`) has two clauses.  The second,
`‖ν‖_{U^{d+1}(V_n)} = o_d(1)` for `ν ∈ {μ, λ}`, is deduced in v4.3 (proof of Cor. `thm:signed`,
ll. 1326–1332) from the first (interval) clause and the inverse theorem for the Gowers norms over
`F₂ⁿ` [TZ, Conjecture 1.10 and Theorem 1.11].  This file states that inverse theorem as an explicit
published input (`TaoZiegler12_ICG_F2`) and proves the deduction:

* `gowers_of_interval : TaoZiegler12_ICG_F2 → thm_signed_part_interval → thm_signed_part_gowers`;
* `thm_signed_of_interval : TaoZiegler12_ICG_F2 → thm_signed_part_interval → thm_signed`.
-/

namespace SignedLetter

open Finset DigitSums.H1A.Spec
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- **[TZ] T. Tao, T. Ziegler, *The inverse conjecture for the Gowers norm over finite fields in low
characteristic*, Ann. Comb. 16 (2012) 121–188, Conjecture 1.10 (= `ICG(F,k)`), proved in
Theorem 1.11 for every finite field `F` and every `k`, specialised to `F = F₂`.**

For every `k ≥ 1` and `δ > 0` there is `ε = ε(k, δ) > 0` such that for every `n ≥ 1` and every
`f : F₂ⁿ → ℂ` with `‖f‖_∞ ≤ 1` and `‖f‖_{U^{k+1}(F₂ⁿ)} ≥ δ` there is a non-classical polynomial
`P : F₂ⁿ → ℝ/ℤ` of degree `≤ k` (all `(k+1)`-fold differences vanish: `degreeLE k P`) with
`|E_x f(x) e(-P(x))| ≥ ε`.  The norm is `Spec.wordGowersNorm` (the standard `U^{k+1}` norm:
`2^{k+1}`-th root of the alternating cube average, conjugating on odd `|ω|`).  `ε` depends only on
`k, δ` (and `F = F₂`), exactly as in [TZ]; `n ≥ 1` only weakens the statement. -/
def TaoZiegler12_ICG_F2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
    ∀ n : ℕ, 1 ≤ n → ∀ f : Word n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      δ ≤ wordGowersNorm n (k + 1) f →
      ∃ P : Phase n, degreeLE k P ∧
        ε ≤ ‖(∑ x : Word n, f x * conj (phaseVal P x)) / (2 : ℂ) ^ n‖

/-! ## Binary words and integers -/

lemma wordNat_bits (n m : ℕ) : wordNat (bits n m) = m % 2 ^ n := by
  induction n with
  | zero => simp [wordNat, Nat.mod_one]
  | succ n ih =>
    unfold wordNat at ih ⊢
    rw [Fin.sum_univ_castSucc]
    have h1 : ∀ i : Fin n, ZMod.val (bits (n + 1) m (Fin.castSucc i)) * 2 ^ (Fin.castSucc i).val =
        ZMod.val (bits n m i) * 2 ^ i.val := by
      intro i; simp [bits]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), ih, Nat.mod_pow_succ]
    congr 1
    simp only [bits, Fin.val_last, Nat.testBit_eq_decide_div_mod_eq]
    have := Nat.mod_two_eq_zero_or_one (m / 2 ^ n)
    rcases this with h | h <;> simp [h, mul_comm] <;> rfl

lemma bits_injOn (n : ℕ) : Set.InjOn (bits n) (range (2 ^ n) : Set ℕ) := by
  intro m hm m' hm' h
  have h1 := wordNat_bits n m
  have h2 := wordNat_bits n m'
  rw [h] at h1
  rw [Finset.coe_range, Set.mem_Iio] at hm hm'
  rw [Nat.mod_eq_of_lt hm] at h1
  rw [Nat.mod_eq_of_lt hm'] at h2
  omega

lemma image_bits (n : ℕ) : (range (2 ^ n)).image (bits n) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injOn (bits_injOn n), Finset.card_range]
  simp [Fintype.card_fun, ZMod.card]

/-- Reindexing a sum over `F₂ⁿ` by the integers `m < 2^n`. -/
lemma sum_word (n : ℕ) (G : Word n → ℂ) : ∑ x : Word n, G x = ∑ m ∈ range (2 ^ n), G (bits n m) := by
  rw [← image_bits n, Finset.sum_image (bits_injOn n)]

lemma conj_phaseVal {n : ℕ} (P : Phase n) (x : Word n) :
    conj (phaseVal P x) = phaseVal (fun y => -P y) x := by
  unfold phaseVal
  rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

lemma degreeLE_neg' {n : ℕ} {m : ℕ} {P : Phase n} (hP : degreeLE m P) :
    degreeLE m (fun x => -P x) := by
  induction m generalizing P with
  | zero =>
    intro x y
    show -P x = -P y
    rw [hP x y]
  | succ m ih =>
    intro h
    have heq : (fun x => -P (x + h) - -P x) = (fun x => -(P (x + h) - P x)) := by
      funext x; abel
    rw [heq]
    exact ih (hP h)

lemma nu_zero {ν : ℕ → ℝ} (hν : ν ∈ ({weightMob, weightLiouville} : Set (ℕ → ℝ))) : ν 0 = 0 := by
  rcases hν with rfl | rfl
  · simp [weightMob]
  · simp [weightLiouville]

lemma nu_abs_le {ν : ℕ → ℝ} (hν : ν ∈ ({weightMob, weightLiouville} : Set (ℕ → ℝ))) (m : ℕ) :
    |ν m| ≤ 1 := by
  rcases hν with rfl | rfl
  · unfold weightMob
    have : |(ArithmeticFunction.moebius m : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
    exact_mod_cast this
  · unfold weightLiouville
    split_ifs
    · simp
    · rw [abs_pow, abs_neg, abs_one, one_pow]

/-! ## The deduction -/

/-- `envZ K n → 0`, quantitatively. -/
lemma envZ_small (K : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n → envZ K n < ε := by
  obtain ⟨Kb, hKb, hb⟩ := D40Bridge.scale_lower (β := 1 / 8) (by norm_num)
  set A : ℝ := (K : ℝ) + 1 with hA
  have hA0 : 0 < A := by positivity
  set T : ℝ := Kb * A * (|Real.log (A / ε)| + 1) with hT
  have hT0 : 0 ≤ T := by positivity
  refine ⟨⌈T ^ 8⌉₊ + 1, fun n hn hn1 => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hTn : T ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have h8 : T ^ 8 ≤ n := by
      have := Nat.le_ceil (T ^ 8)
      have : (⌈T ^ 8⌉₊ : ℝ) ≤ n := by exact_mod_cast (show ⌈T ^ 8⌉₊ ≤ n by omega)
      linarith
    have e : T = (T ^ 8) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0]; norm_num
    rw [e]
    exact Real.rpow_le_rpow (by positivity) h8 (by norm_num)
  have hZ : |Real.log (A / ε)| + 1 ≤ Z n / A := by
    have := hb n hn1
    rw [le_div_iff₀ hA0]
    have h1 : T ≤ Kb * Z n := le_trans hTn this
    rw [hT] at h1
    have : Kb * (A * (|Real.log (A / ε)| + 1)) ≤ Kb * Z n := by linarith
    have := le_of_mul_le_mul_left this hKb
    linarith
  unfold envZ
  rw [← hA]
  have hlog : Real.log (A / ε) < Z n / A := by
    have := le_abs_self (Real.log (A / ε)); linarith
  have hexp : Real.exp (-(Z n / A)) < ε / A := by
    have h1 : Real.exp (-(Z n / A)) < Real.exp (-Real.log (A / ε)) := Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_neg (Real.log _), Real.exp_log (by positivity), inv_div] at h1
  calc A * Real.exp (-(Z n / A)) < A * (ε / A) := mul_lt_mul_of_pos_left hexp hA0
    _ = ε := by field_simp

/-- **The Gowers clause of `thm:signed` from the interval clause and [TZ].** -/
theorem gowers_of_interval (htz : TaoZiegler12_ICG_F2) (hint : thm_signed_part_interval) :
    thm_signed_part_gowers := by
  obtain ⟨k, _, hk⟩ := hint
  intro ν hν d hd δ hδ
  obtain ⟨ε, hε, htzd⟩ := htz d hd δ hδ
  obtain ⟨n₀, hn₀⟩ := envZ_small (k d) ε hε
  refine ⟨n₀ + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  by_contra hcon
  push Not at hcon
  have hf : ∀ x : Word n, ‖((ν (wordNat x) : ℝ) : ℂ)‖ ≤ 1 := by
    intro x; rw [Complex.norm_real, Real.norm_eq_abs]; exact nu_abs_le hν _
  obtain ⟨P, hP, hcorr⟩ := htzd n hn1 _ hf hcon.le
  -- rewrite the correlation as an interval sum with the phase `-P`
  have hsum : ∑ x : Word n, ((ν (wordNat x) : ℝ) : ℂ) * conj (phaseVal P x) =
      ∑ m ∈ Ico 1 (2 ^ n), ((ν m : ℝ) : ℂ) * phaseAt (fun y => -P y) m := by
    rw [sum_word, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero (by positivity))]
    simp only [wordNat_bits, conj_phaseVal, phaseAt]
    rw [Nat.zero_mod, nu_zero hν]
    simp only [Complex.ofReal_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Nat.mod_eq_of_lt (Finset.mem_Ico.mp hm).2]
  have hb := hk ν hν d hd n hn1 (fun y => -P y) (degreeLE_neg' hP) 1 (2 ^ n) le_rfl le_rfl
  rw [hsum] at hcorr
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [norm_div, norm_pow, Complex.norm_ofNat] at hcorr
  have hlt := hn₀ n (by omega) hn1
  have : ‖∑ m ∈ Ico 1 (2 ^ n), ((ν m : ℝ) : ℂ) * phaseAt (fun y => -P y) m‖ / (2 : ℝ) ^ n =
      ((2 : ℝ) ^ n)⁻¹ * ‖∑ m ∈ Ico 1 (2 ^ n), ((ν m : ℝ) : ℂ) * phaseAt (fun y => -P y) m‖ := by
    rw [div_eq_inv_mul]
  linarith

/-- **`thm:signed` (= v4.3 `thm:main`(iii)) from its interval clause and [TZ].** -/
theorem thm_signed_of_interval (htz : TaoZiegler12_ICG_F2) (hint : thm_signed_part_interval) :
    thm_signed :=
  ⟨hint, gowers_of_interval htz hint⟩

/-! ## Non-vacuity of the [TZ] input: the hypothesis is met by `f = 1` in every dimension -/

lemma wordGowersNorm_one (n s : ℕ) : wordGowersNorm n s (fun _ => (1 : ℂ)) = 1 := by
  unfold wordGowersNorm
  simp only [conjBy, map_one, ite_self, Finset.prod_const_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have hc1 : (Fintype.card (Word n) : ℂ) = 2 ^ n := by
    simp [Fintype.card_fun, ZMod.card]
  have hc2 : (Fintype.card (Fin s → Word n) : ℂ) = 2 ^ (n * s) := by
    simp [Fintype.card_fun, ZMod.card, ← pow_mul, mul_comm]
  rw [hc1, hc2, ← pow_add, show n + n * s = n * (s + 1) by ring,
    div_self (pow_ne_zero _ (by norm_num))]
  simp

end

end SignedLetter

#print axioms SignedLetter.gowers_of_interval
#print axioms SignedLetter.thm_signed_of_interval
