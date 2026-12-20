import Mathlib
import DigitSums.H1A.SignedOneCore
import DigitSums.H1A.Spec
/-!
# The two signed families for `SignedOne.FamilyOK` (`SignedEFamily`)

Paper 1 v4.3 l. 1079–1081: "The Dirichlet series is `1/L(s,χ)` (for `μ`) or `L(2s,χ²)/L(s,χ)`
(for `λ`), with numerator and extra Euler factors bounded on the deformation."

* `familyOK_mob` : `f_χ(n) = χ(n) μ(n)`, numerator `N_χ = 1`;
* `familyOK_liou` : `f_χ(n) = χ(n) λ(n)`, numerator `N_χ(s) = Σ_{n = □} χ(n) n^{-s}` (`= L(2s, χ²)`),
  holomorphic on `Re s > 1/2` and `‖N_χ(s)‖ ≤ Σ_m m^{-3/2} ≤ 3` on `Re s ≥ 3/4`.

The Liouville identity is `λ ⋆ 1 = 1_□` (`liou_mul_zeta`, multiplicativity and prime powers),
twisted by the completely multiplicative `χ`.  Everything here is elementary (Mathlib only).
-/

namespace SignedE

open Complex SignedOne DigitSums.H1A.Spec Finset
open scoped Classical LSeries.notation

noncomputable section

/-! ## `λ ⋆ 1 = 1_□` -/

/-- Liouville `λ` as an integer arithmetic function. -/
def liouAF : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else (-1) ^ ArithmeticFunction.cardFactors n, by simp⟩

lemma liouAF_apply (n : ℕ) :
    liouAF n = if n = 0 then 0 else (-1) ^ ArithmeticFunction.cardFactors n := rfl

lemma liouAF_mult : liouAF.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [liouAF_apply], fun {m n} hm hn _ => ?_⟩
  simp [liouAF_apply, hm, hn, ArithmeticFunction.cardFactors_mul hm hn, pow_add]

/-- Indicator of the nonzero squares. -/
def sqAF : ArithmeticFunction ℤ := ⟨fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩

lemma alt_sum (k : ℕ) : ∑ x ∈ range (k + 1), ((-1 : ℤ) ^ x) = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd k with h | h
    · have h1 : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact fun h' => h' h
      rw [if_pos h, if_neg h1, pow_succ, h.neg_one_pow]; norm_num
    · have h0 : ¬ Even k := Nat.not_even_iff_odd.mpr h
      have h1 : Even (k + 1) := Nat.even_add_one.mpr h0
      rw [if_neg h0, if_pos h1, h1.neg_one_pow]; simp

lemma liou_zeta_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (liouAF * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) (p ^ e) =
      if Even e then 1 else 0 := by
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, ← alt_sum e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [liouAF_apply, if_neg (pow_ne_zero _ hp.ne_zero),
    ArithmeticFunction.cardFactors_apply_prime_pow hp]

theorem liou_mul_zeta :
    liouAF * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = sqAF := by
  ext n
  by_cases hn : n = 0
  · subst hn; simp
  have hm : (liouAF * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)).IsMultiplicative :=
    liouAF_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ hm hn]
  have hsq : sqAF n = if IsSquare n then 1 else 0 := by
    show (if n ≠ 0 ∧ IsSquare n then (1 : ℤ) else 0) = _
    simp [hn]
  rw [hsq]
  unfold Finsupp.prod
  by_cases hS : IsSquare n
  · rw [if_pos hS]
    have hall := Nat.isSquare_iff_even_factorization.mp hS
    refine Finset.prod_eq_one fun p hp => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
    dsimp only
    rw [liou_zeta_prime_pow hpp, if_pos (hall p hpp)]
  · rw [if_neg hS]
    have hall : ¬ ∀ p : ℕ, p.Prime → Even (n.factorization p) :=
      fun h => hS (Nat.isSquare_iff_even_factorization.mpr h)
    push Not at hall
    obtain ⟨p, hpp, hodd⟩ := hall
    have hodd' : ¬ Even (n.factorization p) := Nat.not_even_iff_odd.mpr hodd
    have hne : n.factorization p ≠ 0 := by intro h0; rw [h0] at hodd'; exact hodd' ⟨0, rfl⟩
    refine Finset.prod_eq_zero (i := p) (Finsupp.mem_support_iff.mpr hne) ?_
    dsimp only
    rw [liou_zeta_prime_pow hpp, if_neg hodd']

lemma weightLiouville_eq (n : ℕ) : weightLiouville n = ((liouAF n : ℤ) : ℝ) := by
  unfold weightLiouville
  rw [liouAF_apply, ArithmeticFunction.cardFactors_apply]
  split_ifs <;> push_cast <;> rfl

lemma abs_weightLiouville_le (n : ℕ) : |weightLiouville n| ≤ 1 := by
  unfold weightLiouville
  split_ifs
  · simp
  · rw [abs_pow, abs_neg, abs_one, one_pow]

/-! ## The square numerator -/

variable {N : ℕ}

/-- `χ` restricted to the nonzero squares; its L-series is `L(2s, χ²)`. -/
def sqχ (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ := if n ≠ 0 ∧ IsSquare n then χ n else 0

/-- `χλ` as a function. -/
def fLiou (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ := χ n * ((weightLiouville n : ℝ) : ℂ)

/-- `χ·μ` as a function. -/
def fMob (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ := χ n * ((weightMob n : ℝ) : ℂ)

theorem conv_liou (χ : DirichletCharacter ℂ N) :
    (fLiou χ ⍟ fun n => χ n) = sqχ χ := by
  rw [LSeries.convolution_def]
  funext n
  by_cases hn : n = 0
  · subst hn; simp [sqχ]
  have hterm : ∀ p ∈ n.divisorsAntidiagonal, fLiou χ p.1 * χ p.2 =
      χ n * ((liouAF p.1 : ℤ) : ℂ) := by
    intro p hp
    have hpn : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    rw [fLiou, weightLiouville_eq, ← hpn, Nat.cast_mul, map_mul]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hz : ∑ p ∈ n.divisorsAntidiagonal, ((liouAF p.1 : ℤ) : ℂ) =
      (((liouAF * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n : ℤ) : ℂ) := by
    rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisorsAntidiagonal
      (fun i _ => ((liouAF i : ℤ) : ℂ))]
    push_cast; rfl
  rw [hz, liou_mul_zeta]
  show χ n * (((if n ≠ 0 ∧ IsSquare n then (1 : ℤ) else 0) : ℤ) : ℂ) = sqχ χ n
  unfold sqχ
  split_ifs <;> simp

lemma sqχ_norm_le (χ : DirichletCharacter ℂ N) (n : ℕ) : ‖sqχ χ n‖ ≤ 1 := by
  unfold sqχ; split_ifs
  · exact DirichletCharacter.norm_le_one _ _
  · simp

lemma sqχ_off (χ : DirichletCharacter ℂ N) (n : ℕ) (h : n ∉ Set.range (fun m : ℕ => m ^ 2)) :
    sqχ χ n = 0 := by
  unfold sqχ
  rw [if_neg]
  rintro ⟨_, r, hr⟩
  exact h ⟨r, by rw [hr]; ring⟩

/-- `‖term(m²)‖ ≤ m^{-2σ}`. -/
lemma norm_term_sq_le (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) (m : ℕ) :
    ‖LSeries.term (sqχ χ) s (m ^ 2)‖ ≤ 1 / (m : ℝ) ^ (2 * s.re) := by
  rw [LSeries.norm_term_eq]
  split_ifs with h0
  · positivity
  · have hm : m ≠ 0 := by intro h; apply h0; simp [h]
    have hm1 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have e : (((m ^ 2 : ℕ) : ℝ)) ^ s.re = (m : ℝ) ^ (2 * s.re) := by
      rw [Real.rpow_mul hm1.le]; push_cast; rw [← Real.rpow_natCast]; norm_num
    rw [e]
    exact div_le_div_of_nonneg_right (sqχ_norm_le χ _) (by positivity)

lemma term_sq_off (χ : DirichletCharacter ℂ N) (s : ℂ) (n : ℕ)
    (h : n ∉ Set.range (fun m : ℕ => m ^ 2)) : LSeries.term (sqχ χ) s n = 0 := by
  rw [LSeries.term_def, sqχ_off χ n h]; simp

lemma summable_norm_term_sq (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (fun n => ‖LSeries.term (sqχ χ) s n‖) := by
  have hinj : Function.Injective (fun m : ℕ => m ^ 2) := Nat.pow_left_injective (by norm_num)
  rw [← hinj.summable_iff (fun n hn => by rw [term_sq_off χ s n hn, norm_zero])]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => norm_term_sq_le χ
    (by linarith) m) ?_
  exact Real.summable_one_div_nat_rpow.mpr (by linarith)

lemma summable_sq (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 / 2 < s.re) :
    LSeriesSummable (sqχ χ) s :=
  Summable.of_norm (summable_norm_term_sq χ hs)

lemma abscissa_sq_le (χ : DirichletCharacter ℂ N) :
    LSeries.abscissaOfAbsConv (sqχ χ) ≤ ((1 / 2 : ℝ) : EReal) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    summable_sq χ (by simpa using hy)

lemma sqχ_differentiableOn (χ : DirichletCharacter ℂ N) :
    DifferentiableOn ℂ (LSeries (sqχ χ)) {s : ℂ | 1 / 2 < s.re} :=
  (LSeries_differentiableOn _).mono fun s hs =>
    lt_of_le_of_lt (abscissa_sq_le χ) (EReal.coe_lt_coe_iff.mpr hs)

/-! ## `Σ m^{-3/2} ≤ 3` -/

lemma tele_step {m : ℝ} (hm : 1 ≤ m) :
    1 / (m + 1) ^ (3 / 2 : ℝ) ≤ 2 * (1 / Real.sqrt m - 1 / Real.sqrt (m + 1)) := by
  set a := Real.sqrt (m + 1) with ha
  set b := Real.sqrt m with hb
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = m + 1 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = m := Real.sq_sqrt (by linarith)
  have hba : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have ha0 : 0 < a := lt_of_lt_of_le hb0 hba
  have e : (m + 1) ^ (3 / 2 : ℝ) = a ^ 3 := by
    rw [ha, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  rw [e, show 2 * (1 / b - 1 / a) = 2 * (a - b) / (a * b) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (a - b) * (a + b) = 1 := by nlinarith
  have hab0 : 0 ≤ a - b := by linarith
  nlinarith [mul_nonneg hab0 (mul_nonneg ha0.le hb0.le), mul_nonneg hab0 (mul_nonneg ha0.le ha0.le),
    mul_nonneg (mul_nonneg hab0 hab0) (mul_nonneg ha0.le ha0.le),
    mul_nonneg hab0 (mul_nonneg (mul_nonneg ha0.le ha0.le) hab0)]

lemma partial_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ range (M + 1), 1 / (m : ℝ) ^ (3 / 2 : ℝ) ≤ 3 - 2 / Real.sqrt M := by
  induction M, hM using Nat.le_induction with
  | base => norm_num [Finset.sum_range_succ]
  | succ M hM ih =>
    rw [Finset.sum_range_succ]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have := tele_step hM1
    push_cast
    have e1 : 2 * (1 / Real.sqrt M - 1 / Real.sqrt (M + 1)) = 2 / Real.sqrt M - 2 / Real.sqrt (M + 1) := by
      ring
    linarith

lemma tsum_rpow_le : ∑' m : ℕ, 1 / (m : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
  refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun M => ?_
  rcases Nat.eq_zero_or_pos M with h | h
  · subst h; norm_num
  · have h1 := partial_le M h
    have h2 : ∑ m ∈ range M, 1 / (m : ℝ) ^ (3 / 2 : ℝ) ≤
        ∑ m ∈ range (M + 1), 1 / (m : ℝ) ^ (3 / 2 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun _ _ _ => by positivity)
    have : 0 ≤ 2 / Real.sqrt M := by positivity
    linarith

lemma sqχ_norm_bound (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    ‖LSeries (sqχ χ) s‖ ≤ 3 := by
  have hs2 : 1 / 2 < s.re := by linarith
  have hinj : Function.Injective (fun m : ℕ => m ^ 2) := Nat.pow_left_injective (by norm_num)
  have hsum := summable_norm_term_sq χ hs2
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  have hsupp : Function.support (fun n => ‖LSeries.term (sqχ χ) s n‖) ⊆
      Set.range (fun m : ℕ => m ^ 2) := by
    intro n hn
    by_contra h
    exact hn (by simp only; rw [term_sq_off χ s n h, norm_zero])
  rw [← hinj.tsum_eq hsupp]
  have hsum' : Summable (fun m : ℕ => ‖LSeries.term (sqχ χ) s (m ^ 2)‖) :=
    (hinj.summable_iff (fun n hn => by rw [term_sq_off χ s n hn, norm_zero])).mpr hsum
  have hb : Summable (fun m : ℕ => 1 / (m : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine le_trans (Summable.tsum_le_tsum (fun m => ?_) hsum' hb) tsum_rpow_le
  refine (norm_term_sq_le χ (by linarith) m).trans ?_
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    rw [Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h
    apply one_div_le_one_div_of_le (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)

/-! ## The two families -/

theorem LSeries_liou_eq {k : ℕ} (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (2 ^ k)) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fLiou χ) s = LSeries (sqχ χ) s * (Fχ χ s / gχ χ s) := by
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hfun : ((fun n : ℕ => χ n) * fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) =
      fun n : ℕ => χ (n : ZMod (2 ^ k)) * (ArithmeticFunction.moebius n : ℂ) := rfl
  rw [hfun] at hmul
  have hsL : LSeriesSummable (fLiou χ) s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
    unfold fLiou
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := abs_weightLiouville_le n
    have := DirichletCharacter.norm_le_one χ (n : ZMod (2 ^ k))
    nlinarith [norm_nonneg (χ (n : ZMod (2 ^ k))), abs_nonneg (weightLiouville n)]
  have hsχ : LSeriesSummable (fun n => χ n) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  rw [← SignedOne.LSeries_mu_eq hk χ hs, ← conv_liou χ, LSeries_convolution' hsL hsχ, mul_assoc,
    hmul, mul_one]

/-- **`μ` family.** -/
theorem familyOK_mob {k : ℕ} (hk : 1 ≤ k) :
    FamilyOK (k := k) (fun χ => fMob χ) (fun _ _ => 1) := by
  intro χ
  refine ⟨fun n => ?_, differentiableOn_const _, fun s _ => by simp, fun s hs => ?_⟩
  · unfold fMob weightMob
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have := DirichletCharacter.norm_le_one χ (n : ZMod (2 ^ k))
    nlinarith [norm_nonneg (χ (n : ZMod (2 ^ k))), abs_nonneg ((ArithmeticFunction.moebius n : ℤ) : ℝ)]
  · rw [one_mul, ← SignedOne.LSeries_mu_eq hk χ hs]
    congr 1

/-- **`λ` family.** -/
theorem familyOK_liou {k : ℕ} (hk : 1 ≤ k) :
    FamilyOK (k := k) (fun χ => fLiou χ) (fun χ => LSeries (sqχ χ)) := by
  intro χ
  refine ⟨fun n => ?_, sqχ_differentiableOn χ, fun s hs => sqχ_norm_bound χ hs,
    fun s hs => LSeries_liou_eq hk χ hs⟩
  unfold fLiou
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have := abs_weightLiouville_le n
  have := DirichletCharacter.norm_le_one χ (n : ZMod (2 ^ k))
  nlinarith [norm_nonneg (χ (n : ZMod (2 ^ k))), abs_nonneg (weightLiouville n)]

end

end SignedE

#print axioms SignedE.liou_mul_zeta
#print axioms SignedE.familyOK_mob
#print axioms SignedE.familyOK_liou
