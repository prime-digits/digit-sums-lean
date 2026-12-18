import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.TypeIIDefs
import DigitSums.H1.PerronKernel
import DigitSums.H1.PerronReduction
import DigitSums.H1.Step2Group
import DigitSums.H1.FejerCS
import DigitSums.H1.TauSixMean
import DigitSums.H1.Step4Square

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace TypeIIAssemblyAux

/-! ### Basic facts on `e`, Ramanujan sums, `fejerInner` -/

lemma e_norm (y : ℝ) : ‖Spec.e y‖ = 1 := by
  unfold Spec.e
  have : (2 * Real.pi * Complex.I * (y : ℂ)) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma e_neg (y : ℝ) : Spec.e (-y) = (starRingEnd ℂ) (Spec.e y) := by
  unfold Spec.e
  rw [← Complex.exp_conj]
  have : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (y : ℂ))
      = 2 * Real.pi * Complex.I * ((-y : ℝ) : ℂ) := by
    rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    have : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
    rw [this]; push_cast; ring
  rw [this]

lemma ramanujan_neg (q : ℕ) (k : ℤ) : ramanujan q (-k) = (starRingEnd ℂ) (ramanujan q k) := by
  unfold ramanujan
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have : ((j : ℝ) * ((-k : ℤ) : ℝ) / q) = -((j : ℝ) * (k : ℝ) / q) := by push_cast; ring
  rw [this, e_neg]

lemma fejerInner_neg (P Q' : ℝ) (h : ℤ) (s : ℕ) (k : ℤ) :
    fejerInner P Q' h s (-k) = (starRingEnd ℂ) (fejerInner P Q' h s k) := by
  unfold fejerInner
  rw [map_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have : (((-k : ℤ) : ℝ) * p * h / s) = -((k : ℝ) * p * h / s) := by push_cast; ring
  rw [map_mul, map_sum, this, e_neg]
  have h2 : ∀ q ∈ (Spec.dyadic Q').filter (fun q : ℕ => Nat.Coprime q p),
      ramanujan q (-k) = (starRingEnd ℂ) (ramanujan q k) := fun q _ => ramanujan_neg q k
  rw [Finset.sum_congr rfl h2]

lemma norm_fejerInner_neg (P Q' : ℝ) (h : ℤ) (s : ℕ) (k : ℤ) :
    ‖fejerInner P Q' h s (-k)‖ = ‖fejerInner P Q' h s k‖ := by
  rw [fejerInner_neg, Complex.norm_conj]

lemma norm_ramanujan_le (q : ℕ) (k : ℤ) : ‖ramanujan q k‖ ≤ q := by
  unfold ramanujan
  refine (norm_sum_le _ _).trans ?_
  simp only [e_norm, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

lemma mem_dyadic {Q : ℝ} (hQ : 0 ≤ Q) {q : ℕ} : q ∈ Spec.dyadic Q ↔ Q < q ∧ (q : ℝ) ≤ 2 * Q := by
  unfold Spec.dyadic
  rw [Finset.mem_Ioc, Nat.floor_lt hQ, Nat.le_floor_iff (by linarith)]

lemma card_dyadic_le {Q : ℝ} (hQ : 0 ≤ Q) : ((Spec.dyadic Q).card : ℝ) ≤ Q + 1 := by
  unfold Spec.dyadic
  rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith : Q ≤ 2 * Q))]
  have h1 := Nat.floor_le (show 0 ≤ 2 * Q by linarith)
  have h2 := Nat.lt_floor_add_one Q
  linarith

lemma norm_fejerInner_le {P Q' : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q') (h : ℤ) (s : ℕ) (k : ℤ) :
    ‖fejerInner P Q' h s k‖ ≤ (P + 1) * ((Q' + 1) * (2 * Q')) := by
  unfold fejerInner
  have hin : ∀ p ∈ Spec.dyadic P, ‖Spec.e ((k : ℝ) * p * h / s) *
      ∑ q ∈ (Spec.dyadic Q').filter (fun q : ℕ => Nat.Coprime q p), ramanujan q k‖
        ≤ (Q' + 1) * (2 * Q') := by
    intro p _
    rw [norm_mul, e_norm, one_mul]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ q ∈ (Spec.dyadic Q').filter (fun q : ℕ => Nat.Coprime q p), (2 * Q') := by
          apply Finset.sum_le_sum; intro q hq
          have := ((mem_dyadic hQ).1 (Finset.mem_filter.1 hq).1).2
          exact (norm_ramanujan_le q k).trans this
      _ = (((Spec.dyadic Q').filter (fun q : ℕ => Nat.Coprime q p)).card : ℝ) * (2 * Q') := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q' + 1) * (2 * Q') := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (card_dyadic_le hQ)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hin).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_dyadic_le hP) (by positivity)

/-! ### The symmetric Fejér sum -/

lemma sum_Ioo_symm (g : ℤ → ℝ) (hsym : ∀ k, g (-k) = g k) (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ioo (-(n : ℤ)) n, g k = g 0 + 2 * ∑ k ∈ Finset.Icc 1 (n - 1), g k := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : Finset.Ioo (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {0} := by
      ext k; simp only [Finset.mem_Ioo, Finset.mem_singleton]; push_cast; omega
    rw [this]; simp
  | succ n hn ih =>
    have hset : Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)
        = insert (-(n : ℤ)) (insert (n : ℤ) (Finset.Ioo (-(n : ℤ)) n)) := by
      ext k; simp only [Finset.mem_Ioo, Finset.mem_insert]; push_cast; omega
    rw [hset, Finset.sum_insert, Finset.sum_insert, ih]
    · have : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [this, Finset.sum_Icc_succ_top (by omega), show n - 1 + 1 = n by omega, hsym]
      ring
    · simp
    · simp only [Finset.mem_insert, Finset.mem_Ioo]; omega

lemma fejer_sum_le (g : ℤ → ℝ) (hg : ∀ k, 0 ≤ g k) (hsym : ∀ k, g (-k) = g k) (n : ℕ)
    (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ioo (-(n : ℤ)) n, (1 - |(k : ℝ)| / n) * g k
      ≤ g 0 + 2 * ∑ k ∈ Finset.Icc 1 (n - 1), g k := by
  rw [← sum_Ioo_symm g hsym n hn]
  apply Finset.sum_le_sum
  intro k _
  have : 0 ≤ |(k : ℝ)| / n * g k := mul_nonneg (by positivity) (hg k)
  nlinarith

/-! ### `Ld` -/

lemma Ld_nonneg (α β : ℕ → ℂ) (P M Q : ℝ) (d : ℕ) (h : ℤ) (s : ℕ) :
    0 ≤ Ld α β P M Q d h s := by
  unfold Ld
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))

lemma Ld_eq_zero (α β : ℕ → ℂ) (P M Q : ℝ) (hQ : 0 ≤ Q) (d : ℕ) (hd : Q < d) (h : ℤ) (s : ℕ) :
    Ld α β P M Q d h s = 0 := by
  unfold Ld
  apply Finset.sum_eq_zero
  intro q hq
  have hd0 : (0 : ℝ) < d := lt_of_le_of_lt hQ hd
  have hq' := (mem_dyadic (div_nonneg hQ hd0.le)).1 hq
  have h1 : Q / d < 1 := (div_lt_one hd0).2 hd
  have h2 : (q : ℝ) < 2 := by linarith [hq'.2]
  have hq1 : q ≤ 1 := by
    have : q < 2 := by exact_mod_cast h2
    omega
  have : Finset.Ico 1 q = ∅ := Finset.Ico_eq_empty_of_le hq1
  simp [this]

/-! ### Harmonic sums -/

lemma sum_inv_le_log (n : ℕ) : ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / d ≤ 1 + Real.log n := by
  have := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at this
  push_cast at this
  simpa [one_div] using this

lemma sum_inv_sq_le (n : ℕ) : ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 := by
  have := sum_Ioo_inv_sq_le (α := ℝ) 0 (n + 1)
  have e : Finset.Ioo 0 (n + 1) = Finset.Icc 1 n := by ext; simp; omega
  rw [e] at this
  simpa [one_div] using this

/-! ### `npow` -/

lemma norm_npow_le (n : ℕ) (t : ℝ) : ‖npow n t‖ ≤ 1 := by
  unfold npow
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases ht : (-((t : ℂ) * Complex.I)) = 0
    · rw [ht]; simp
    · simp [Complex.zero_cpow ht]
  · rw [Complex.norm_natCast_cpow_of_pos hn]; simp

/-! ### Logs and powers -/

lemma one_le_log (x : ℝ) (hx : 2 ≤ x) : 1 ≤ Real.log (2 * x) := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

lemma sq_rpow {y : ℝ} (hy : 0 ≤ y) (r : ℝ) : (y ^ r) ^ 2 = y ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy, mul_comm]; norm_num

lemma rpow_mono_exp {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {a b : ℝ} (hab : a ≤ b) : ℓ ^ a ≤ ℓ ^ b :=
  Real.rpow_le_rpow_of_exponent_le hℓ hab

lemma one_le_rpow' {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {a : ℝ} (ha : 0 ≤ a) : 1 ≤ ℓ ^ a :=
  Real.one_le_rpow hℓ ha

/-! ### Trivial bound for large moduli -/

lemma card_mod_le_two (L U q a : ℕ) (hU : U < 2 * q) :
    ((Finset.Icc L U).filter (fun n => n ≡ a [MOD q])).card ≤ 2 := by
  have hsub : (Finset.Icc L U).filter (fun n => n ≡ a [MOD q]) ⊆ {a % q, a % q + q} := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have h1 : n % q = a % q := hn.2
    have h2 := Nat.mod_add_div n q
    have h3 : n / q < 2 := Nat.div_lt_of_lt_mul (by linarith [hn.1.2])
    simp only [Finset.mem_insert, Finset.mem_singleton]
    generalize n / q = k at h2 h3
    generalize n % q = r at h1 h2
    generalize a % q = r' at h1 ⊢
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> simp at h2 <;> omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma norm_Delta_le_large (g : ℕ → ℂ) (G : ℝ) (hG : ∀ n, ‖g n‖ ≤ G) (L U q a : ℕ)
    (hL : 1 ≤ L) (hq : 0 < q) (hU : U < 2 * q) :
    ‖Spec.Delta g L U q a‖ ≤ 4 * G := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  unfold Spec.Delta
  have hA : ‖∑ n ∈ Finset.Icc L U, if n ≡ a [MOD q] then g n else 0‖ ≤ 2 * G := by
    rw [← Finset.sum_filter]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ n ∈ (Finset.Icc L U).filter (fun n => n ≡ a [MOD q]), G :=
          Finset.sum_le_sum (fun n _ => hG n)
      _ = (((Finset.Icc L U).filter (fun n => n ≡ a [MOD q])).card : ℝ) * G := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * G := mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_mod_le_two L U q a hU) hG0
  have hB : ‖(1 / (Nat.totient q : ℂ)) * ∑ n ∈ Finset.Icc L U,
      if Nat.Coprime n q then g n else 0‖ ≤ 2 * G := by
    rw [← Finset.sum_filter, norm_mul]
    have hcard : ((Finset.Icc L U).filter (fun n => Nat.Coprime n q)).card
        ≤ 2 * Nat.totient q := by
      have hsub : (Finset.Icc L U).filter (fun n => Nat.Coprime n q)
          ⊆ (Finset.Ico 1 (1 + U)).filter (fun n => q.Coprime n) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hn ⊢
        exact ⟨⟨by omega, by omega⟩, Nat.coprime_comm.1 hn.2⟩
      refine (Finset.card_le_card hsub).trans ((Nat.Ico_filter_coprime_le 1 U hq.ne').trans ?_)
      have h3 : U / q ≤ 1 := by
        have : U / q < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      calc Nat.totient q * (U / q + 1) ≤ Nat.totient q * 2 := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * Nat.totient q := mul_comm _ _
    have htot : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
    have hn1 : ‖(1 / (Nat.totient q : ℂ))‖ = 1 / (Nat.totient q : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [hn1]
    calc 1 / (Nat.totient q : ℝ) * ‖∑ n ∈ (Finset.Icc L U).filter (fun n => Nat.Coprime n q), g n‖
        ≤ 1 / (Nat.totient q : ℝ) *
            ((((Finset.Icc L U).filter (fun n => Nat.Coprime n q)).card : ℝ) * G) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (norm_sum_le _ _).trans ?_
          calc _ ≤ ∑ n ∈ (Finset.Icc L U).filter (fun n => Nat.Coprime n q), G :=
                Finset.sum_le_sum (fun n _ => hG n)
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 / (Nat.totient q : ℝ) * ((2 * (Nat.totient q : ℝ)) * G) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hG0
          exact_mod_cast hcard
      _ = 2 * G := by field_simp
  calc _ ≤ _ + _ := norm_sub_le _ _
    _ ≤ 2 * G + 2 * G := add_le_add hA hB
    _ = 4 * G := by ring

/-! ### Large moduli: the full trivial bound -/

lemma norm_conv_le (α β : ℕ → ℂ) {P : ℝ} (hP : 0 ≤ P) (Bm : ℝ) (hα1 : ∀ p, ‖α p‖ ≤ 1)
    (hα : ∀ p : ℕ, ¬ (P < p ∧ (p : ℝ) ≤ 2 * P) → α p = 0) (hB : ∀ m, ‖β m‖ ≤ Bm) (n : ℕ) :
    ‖Spec.conv α β n‖ ≤ (P + 1) * Bm := by
  unfold Spec.conv
  have hBm : 0 ≤ Bm := (norm_nonneg _).trans (hB 0)
  calc _ ≤ ∑ p ∈ n.divisors, ‖α p * β (n / p)‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ n.divisors, ‖α p‖ * Bm := by
        apply Finset.sum_le_sum; intro p _; rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    _ = ∑ p ∈ n.divisors.filter (fun p => p ∈ Spec.dyadic P), ‖α p‖ * Bm := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro p _
        split_ifs with hp
        · rfl
        · rw [hα p (fun h => hp ((mem_dyadic hP).2 h))]; simp
    _ ≤ ∑ p ∈ Spec.dyadic P, ‖α p‖ * Bm := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp; exact (Finset.mem_filter.1 hp).2
        · intros; positivity
    _ ≤ ∑ p ∈ Spec.dyadic P, Bm := Finset.sum_le_sum (fun p _ => by
        simpa using mul_le_mul_of_nonneg_right (hα1 p) hBm)
    _ = ((Spec.dyadic P).card : ℝ) * Bm := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P + 1) * Bm := mul_le_mul_of_nonneg_right (card_dyadic_le hP) hBm

lemma norm_beta_le (β : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hβ : ∀ m : ℕ, ¬ (M < m ∧ (m : ℝ) ≤ 2 * M) → β m = 0) (m : ℕ) :
    ‖β m‖ ≤ Real.sqrt (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖ ^ 2) := by
  by_cases hm : M < m ∧ (m : ℝ) ≤ 2 * M
  · refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    apply Finset.single_le_sum (f := fun m => ‖β m‖ ^ 2) (fun i _ => by positivity)
    rw [Finset.mem_range]
    have := Nat.le_floor hm.2
    omega
  · rw [hβ m hm, norm_zero]; exact Real.sqrt_nonneg _

lemma largeQ_bound (D x P M Q Cβ : ℝ) (hx : 2 ≤ x) (hP : 1 ≤ P) (hM : 1 ≤ M)
    (hPM : P * M ≤ x) (hCβ : 1 ≤ Cβ) (hxQ : x < Q) (s : ℕ) (h : ℤ) (α β : ℕ → ℂ)
    (hα1 : ∀ p, ‖α p‖ ≤ 1) (hα : ∀ p : ℕ, ¬ (P < p ∧ (p : ℝ) ≤ 2 * P) → α p = 0)
    (hβ : ∀ m : ℕ, ¬ (M < m ∧ (m : ℝ) ≤ 2 * M) → β m = 0)
    (hβ2 : (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖ ^ 2) ≤ Cβ * M * (Real.log (2 * x)) ^ D)
    (L U : ℕ) (hL : 1 ≤ L) (hU : (U : ℝ) ≤ 2 * x) (a : ℕ → ℕ) :
    ∑ q ∈ Spec.dyadic Q,
        ‖Spec.Delta (fun n => Spec.conv α β n * Spec.e (h * n / s)) L U q (a q)‖
      ≤ 16 * (Real.sqrt Cβ * (Real.log (2 * x)) ^ (D / 2)
          * (x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q)) := by
  have hℓ : 1 ≤ Real.log (2 * x) := one_le_log x hx
  have hQ0 : 0 ≤ Q := by linarith
  have hG : ∀ n, ‖Spec.conv α β n * Spec.e (h * n / s)‖
      ≤ (P + 1) * Real.sqrt (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖ ^ 2) := by
    intro n; rw [norm_mul, e_norm, mul_one]
    exact norm_conv_le α β (by linarith) _ hα1 hα (norm_beta_le β (by linarith) hβ) n
  have hterm : ∀ q ∈ Spec.dyadic Q,
      ‖Spec.Delta (fun n => Spec.conv α β n * Spec.e (h * n / s)) L U q (a q)‖
        ≤ 4 * ((P + 1) * Real.sqrt (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖ ^ 2)) := by
    intro q hq
    have hq' := (mem_dyadic hQ0).1 hq
    have hq0 : 0 < q := by
      have : (0 : ℝ) < q := by linarith [hq'.1]
      exact_mod_cast this
    have hUq : U < 2 * q := by
      have : (U : ℝ) < 2 * q := by linarith [hq'.1]
      exact_mod_cast this
    exact norm_Delta_le_large _ _ hG L U q (a q) hL hq0 hUq
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := card_dyadic_le hQ0
  have hℓD : 0 ≤ (Real.log (2 * x)) ^ (D / 2) := Real.rpow_nonneg (by linarith) _
  have hS : Real.sqrt (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖ ^ 2)
      ≤ Real.sqrt Cβ * Real.sqrt M * (Real.log (2 * x)) ^ (D / 2) := by
    calc _ ≤ Real.sqrt (Cβ * M * (Real.log (2 * x)) ^ D) := Real.sqrt_le_sqrt hβ2
      _ = Real.sqrt Cβ * Real.sqrt M * (Real.log (2 * x)) ^ (D / 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_eq_rpow ((Real.log (2 * x)) ^ D), ← Real.rpow_mul (by linarith),
          show D * (1 / 2) = D / 2 by ring]
  have hPM' : P * Real.sqrt M ≤ x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have : P * Real.sqrt M = Real.sqrt P * Real.sqrt (P * M) := by
      rw [Real.sqrt_mul (by linarith), ← mul_assoc, Real.mul_self_sqrt (by linarith)]
    rw [this, mul_comm (Real.sqrt x)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hPM) (Real.sqrt_nonneg _)
  have hsq0 : 0 ≤ Real.sqrt (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖ ^ 2) := Real.sqrt_nonneg _
  calc ((Spec.dyadic Q).card : ℝ) * (4 * ((P + 1) *
          Real.sqrt (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖ ^ 2)))
      ≤ (2 * Q) * (4 * ((2 * P) *
          (Real.sqrt Cβ * Real.sqrt M * (Real.log (2 * x)) ^ (D / 2)))) := by
        apply mul_le_mul (by linarith) _ (by positivity) (by linarith)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (by linarith) hS hsq0 (by linarith)
    _ = 16 * (Real.sqrt Cβ * (Real.log (2 * x)) ^ (D / 2) * ((P * Real.sqrt M) * Q)) := by ring
    _ ≤ 16 * (Real.sqrt Cβ * (Real.log (2 * x)) ^ (D / 2)
          * (x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg _) hℓD)
        exact mul_le_mul_of_nonneg_right hPM' hQ0

/-! ### The algebra of the four terms -/

lemma alg_C {Q' c C4 l xP A1 A2 A3 : ℝ} (hQ : 0 ≤ Q') (hC4 : 0 ≤ C4) (hl : 0 ≤ l)
    (hxP : 0 ≤ xP) (h1 : 0 ≤ A1) (h2 : 0 ≤ A2) (h3 : 0 ≤ A3) (hc1 : 128 ≤ c ^ 2)
    (hc2 : 20 * C4 ≤ c ^ 2) :
    128 * Q' ^ 4 * xP + 4 * C4 * Q' ^ 2 * l * (5 * A1 + 3 * A2 + 5 * A3)
      ≤ Q' ^ 2 * c ^ 2 * (Q' ^ 2 * xP + l * (A3 + A1 + A2)) := by
  have a0 : 0 ≤ Q' ^ 4 * xP := by positivity
  have a1 : 0 ≤ Q' ^ 2 * l * A1 := by positivity
  have a2 : 0 ≤ Q' ^ 2 * l * A2 := by positivity
  have a3 : 0 ≤ Q' ^ 2 * l * A3 := by positivity
  have b0 := mul_le_mul_of_nonneg_right hc1 a0
  have b1 := mul_le_mul_of_nonneg_right hc2 a1
  have b2 := mul_le_mul_of_nonneg_right (show 12 * C4 ≤ c ^ 2 by linarith) a2
  have b3 := mul_le_mul_of_nonneg_right hc2 a3
  have e1 : 128 * Q' ^ 4 * xP + 4 * C4 * Q' ^ 2 * l * (5 * A1 + 3 * A2 + 5 * A3)
      = 128 * (Q' ^ 4 * xP) + 20 * C4 * (Q' ^ 2 * l * A1) + 12 * C4 * (Q' ^ 2 * l * A2)
        + 20 * C4 * (Q' ^ 2 * l * A3) := by ring
  have e2 : Q' ^ 2 * c ^ 2 * (Q' ^ 2 * xP + l * (A3 + A1 + A2))
      = c ^ 2 * (Q' ^ 4 * xP) + c ^ 2 * (Q' ^ 2 * l * A1) + c ^ 2 * (Q' ^ 2 * l * A2)
        + c ^ 2 * (Q' ^ 2 * l * A3) := by ring
  rw [e1, e2]
  linarith

lemma alg_D {Q' c X L4 t1 t2 t3 : ℝ} (hQ : 0 ≤ Q') (hX : 0 ≤ X) (hL : 0 ≤ L4) (h1 : 0 ≤ t1)
    (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) :
    Q' ^ 2 * c ^ 2 * ((Q' * X) ^ 2 + L4 ^ 2 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2))
      ≤ (Q' * c * (Q' * X + L4 * (t1 + t2 + t3))) ^ 2 := by
  have hT : t1 ^ 2 + t2 ^ 2 + t3 ^ 2 ≤ (t1 + t2 + t3) ^ 2 := by
    nlinarith [mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h2 h3]
  have hY : (Q' * X) ^ 2 + L4 ^ 2 * (t1 + t2 + t3) ^ 2
      ≤ (Q' * X + L4 * (t1 + t2 + t3)) ^ 2 := by
    have : 0 ≤ (Q' * X) * (L4 * (t1 + t2 + t3)) := by positivity
    nlinarith
  have h1' : (Q' * X) ^ 2 + L4 ^ 2 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2)
      ≤ (Q' * X + L4 * (t1 + t2 + t3)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hT (sq_nonneg L4)
    linarith
  have h2' := mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ Q' ^ 2 * c ^ 2)
  refine h2'.trans (le_of_eq ?_)
  ring

lemma alg_k1 {x P M K' : ℝ} (hP : 1 ≤ P) (hM : 1 ≤ M) (hPM : P * M ≤ x) (hK : K' ≤ 5 * M) :
    M * K' * P ^ 2 ≤ 5 * x ^ 2 := by
  have hM0 : 0 ≤ M := by linarith
  have hMPx : M * P ≤ x := by linarith [mul_comm P M]
  have h1 : M * K' * P ^ 2 ≤ 5 * (M * P) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hK (mul_nonneg hM0 (sq_nonneg P))
    nlinarith
  have h2 : (M * P) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hMPx 2
  linarith

lemma alg_k3 {x P M K' : ℝ} (hP : 1 ≤ P) (hM : 1 ≤ M) (hPM : P * M ≤ x) (hK : K' ≤ 5 * M) :
    M * K' * P ^ (3 / 2 : ℝ) ≤ 5 * x ^ 2 * P ^ (-(1 / 2 : ℝ)) := by
  have hPpos : 0 < P := by linarith
  have hP32 : P ^ (3 / 2 : ℝ) = P ^ 2 * P ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_two, ← Real.rpow_add hPpos]; norm_num
  rw [hP32, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (alg_k1 hP hM hPM hK) (Real.rpow_nonneg hPpos.le _)

lemma alg_k2 {x P M K' : ℝ} (hP : 1 ≤ P) (hM : 1 ≤ M) (hPM : P * M ≤ x) (hK : K' ≤ 5 * M) :
    M * K' ^ (1 / 2 : ℝ) * P ^ (3 / 2 : ℝ) ≤ 3 * x ^ (3 / 2 : ℝ) := by
  have hP0 : 0 ≤ P := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hx0 : 0 ≤ x := by nlinarith
  have hMPx : M * P ≤ x := by linarith [mul_comm P M]
  have e1 : ∀ y : ℝ, 0 ≤ y → y ^ (3 / 2 : ℝ) = y * Real.sqrt y := by
    intro y hy
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add' hy (by norm_num), Real.rpow_one]
  rw [e1 P hP0, e1 x hx0, ← Real.sqrt_eq_rpow]
  have hk : Real.sqrt K' ≤ 3 * Real.sqrt M := by
    calc Real.sqrt K' ≤ Real.sqrt (9 * M) := Real.sqrt_le_sqrt (by linarith)
      _ = 3 * Real.sqrt M := by
        rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  have hsq : Real.sqrt M * Real.sqrt P ≤ Real.sqrt x := by
    rw [← Real.sqrt_mul hM0]; exact Real.sqrt_le_sqrt hMPx
  have hsK : 0 ≤ Real.sqrt K' := Real.sqrt_nonneg _
  have hsM : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have hsP : 0 ≤ Real.sqrt P := Real.sqrt_nonneg _
  calc M * Real.sqrt K' * (P * Real.sqrt P) ≤ M * (3 * Real.sqrt M) * (P * Real.sqrt P) := by
        gcongr
    _ = 3 * (M * P) * (Real.sqrt M * Real.sqrt P) := by ring
    _ ≤ 3 * x * Real.sqrt x := by gcongr
    _ = 3 * (x * Real.sqrt x) := by ring

lemma alg_B {x P M s K' Q' l C4 : ℝ} (hP : 1 ≤ P) (hM : 1 ≤ M) (hPM : P * M ≤ x)
    (hs : 0 ≤ s) (hK : K' ≤ 5 * M) (hl : 0 ≤ l) (hC4 : 0 < C4) :
    2 * M * ((8 * P * Q' ^ 2) ^ 2 + 2 * (C4 * Q' ^ 2 * l *
        (K' * P ^ 2 * s ^ (-(1 / 2 : ℝ)) + K' ^ (1 / 2 : ℝ) * P ^ (3 / 2 : ℝ) * s ^ (1 / 2 : ℝ)
          + K' * P ^ (3 / 2 : ℝ))))
      ≤ 128 * Q' ^ 4 * (x * P) + 4 * C4 * Q' ^ 2 * l *
      (5 * (x ^ 2 * s ^ (-(1 / 2 : ℝ))) + 3 * (x ^ (3 / 2 : ℝ) * s ^ (1 / 2 : ℝ))
        + 5 * (x ^ 2 * P ^ (-(1 / 2 : ℝ)))) := by
  have k0 : M * P ^ 2 ≤ x * P := by nlinarith
  have k1 := alg_k1 hP hM hPM hK
  have k2 := alg_k2 hP hM hPM hK
  have k3 := alg_k3 hP hM hPM hK
  have hsm : 0 ≤ s ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hs _
  have hsp : 0 ≤ s ^ (1 / 2 : ℝ) := Real.rpow_nonneg hs _
  have e1 : 2 * M * ((8 * P * Q' ^ 2) ^ 2 + 2 * (C4 * Q' ^ 2 * l *
        (K' * P ^ 2 * s ^ (-(1 / 2 : ℝ)) + K' ^ (1 / 2 : ℝ) * P ^ (3 / 2 : ℝ) * s ^ (1 / 2 : ℝ)
          + K' * P ^ (3 / 2 : ℝ))))
      = 128 * Q' ^ 4 * (M * P ^ 2) + 4 * C4 * Q' ^ 2 * l *
      ((M * K' * P ^ 2) * s ^ (-(1 / 2 : ℝ)) + (M * K' ^ (1 / 2 : ℝ) * P ^ (3 / 2 : ℝ))
        * s ^ (1 / 2 : ℝ) + M * K' * P ^ (3 / 2 : ℝ)) := by ring
  rw [e1]
  have hQ4 : 0 ≤ 128 * Q' ^ 4 := by positivity
  have hcoef : 0 ≤ 4 * C4 * Q' ^ 2 * l := by positivity
  have i1 := mul_le_mul_of_nonneg_left k0 hQ4
  have i2 : (M * K' * P ^ 2) * s ^ (-(1 / 2 : ℝ)) + (M * K' ^ (1 / 2 : ℝ) * P ^ (3 / 2 : ℝ))
      * s ^ (1 / 2 : ℝ) + M * K' * P ^ (3 / 2 : ℝ)
      ≤ 5 * (x ^ 2 * s ^ (-(1 / 2 : ℝ))) + 3 * (x ^ (3 / 2 : ℝ) * s ^ (1 / 2 : ℝ))
        + 5 * (x ^ 2 * P ^ (-(1 / 2 : ℝ))) := by
    have j1 := mul_le_mul_of_nonneg_right k1 hsm
    have j2 := mul_le_mul_of_nonneg_right k2 hsp
    have e2 : 5 * (x ^ 2 * s ^ (-(1 / 2 : ℝ))) = 5 * x ^ 2 * s ^ (-(1 / 2 : ℝ)) := by ring
    have e3 : 3 * (x ^ (3 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) = 3 * x ^ (3 / 2 : ℝ) * s ^ (1 / 2 : ℝ) := by
      ring
    have e4 : 5 * (x ^ 2 * P ^ (-(1 / 2 : ℝ))) = 5 * x ^ 2 * P ^ (-(1 / 2 : ℝ)) := by ring
    rw [e2, e3, e4]
    exact add_le_add (add_le_add j1 j2) k3
  exact add_le_add i1 (mul_le_mul_of_nonneg_left i2 hcoef)

lemma alg_main {x P M s K' Q' ℓ C4 F : ℝ} (hP : 1 ≤ P) (hM : 1 ≤ M) (hPM : P * M ≤ x)
    (hs : 1 ≤ s) (hK0 : 0 ≤ K') (hK : K' ≤ 5 * M) (hQ : 0 ≤ Q') (hℓ : 1 ≤ ℓ) (hC4 : 0 < C4)
    (hF : F ≤ (8 * P * Q' ^ 2) ^ 2 + 2 * (C4 * Q' ^ 2 * ℓ ^ (65 / 2 : ℝ) *
        (K' * P ^ 2 * s ^ (-(1 / 2 : ℝ)) + K' ^ (1 / 2 : ℝ) * P ^ (3 / 2 : ℝ) * s ^ (1 / 2 : ℝ)
          + K' * P ^ (3 / 2 : ℝ)))) :
    2 * M * F ≤ (Q' * (128 + 20 * C4) * (Q' * (x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ))
      + ℓ ^ (65 / 4 : ℝ) * (x * P ^ (-(1 / 4 : ℝ)) + x * s ^ (-(1 / 4 : ℝ))
        + x ^ (3 / 4 : ℝ) * s ^ (1 / 4 : ℝ)))) ^ 2 := by
  have hP0 : 0 ≤ P := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hx0 : 0 ≤ x := by nlinarith
  have hs0 : 0 ≤ s := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hX2 : (x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ)) ^ 2 = x * P := by
    rw [mul_pow, sq_rpow hx0, sq_rpow hP0]; norm_num
  have ht1 : (x * P ^ (-(1 / 4 : ℝ))) ^ 2 = x ^ 2 * P ^ (-(1 / 2 : ℝ)) := by
    rw [mul_pow, sq_rpow hP0]; norm_num
  have ht2 : (x * s ^ (-(1 / 4 : ℝ))) ^ 2 = x ^ 2 * s ^ (-(1 / 2 : ℝ)) := by
    rw [mul_pow, sq_rpow hs0]; norm_num
  have ht3 : (x ^ (3 / 4 : ℝ) * s ^ (1 / 4 : ℝ)) ^ 2 = x ^ (3 / 2 : ℝ) * s ^ (1 / 2 : ℝ) := by
    rw [mul_pow, sq_rpow hx0, sq_rpow hs0]; norm_num
  have hL4 : (ℓ ^ (65 / 4 : ℝ)) ^ 2 = ℓ ^ (65 / 2 : ℝ) := by rw [sq_rpow hℓ0]; norm_num
  have hc1 : 128 ≤ (128 + 20 * C4) ^ 2 := by nlinarith
  have hc2 : 20 * C4 ≤ (128 + 20 * C4) ^ 2 := by nlinarith
  have hA := mul_le_mul_of_nonneg_left hF (by positivity : (0 : ℝ) ≤ 2 * M)
  have hB := alg_B (s := s) (Q' := Q') (l := ℓ ^ (65 / 2 : ℝ)) hP hM hPM hs0 hK
    (Real.rpow_nonneg hℓ0 _) hC4
  have hC := alg_C (c := 128 + 20 * C4) hQ hC4.le (Real.rpow_nonneg hℓ0 (65 / 2 : ℝ))
    (mul_nonneg hx0 hP0) (mul_nonneg (sq_nonneg x) (Real.rpow_nonneg hs0 (-(1 / 2 : ℝ))))
    (mul_nonneg (Real.rpow_nonneg hx0 (3 / 2 : ℝ)) (Real.rpow_nonneg hs0 (1 / 2 : ℝ)))
    (mul_nonneg (sq_nonneg x) (Real.rpow_nonneg hP0 (-(1 / 2 : ℝ)))) hc1 hc2
  have hD := alg_D (c := 128 + 20 * C4) hQ
    (mul_nonneg (Real.rpow_nonneg hx0 (1 / 2 : ℝ)) (Real.rpow_nonneg hP0 (1 / 2 : ℝ)))
    (Real.rpow_nonneg hℓ0 (65 / 4 : ℝ))
    (mul_nonneg hx0 (Real.rpow_nonneg hP0 (-(1 / 4 : ℝ))))
    (mul_nonneg hx0 (Real.rpow_nonneg hs0 (-(1 / 4 : ℝ))))
    (mul_nonneg (Real.rpow_nonneg hx0 (3 / 4 : ℝ)) (Real.rpow_nonneg hs0 (1 / 4 : ℝ)))
  rw [mul_pow Q' (x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ)), hX2, hL4, ht1, ht2, ht3] at hD
  exact hA.trans (hB.trans (hC.trans hD))

/-! ### Per-`d` bound in the range `Q ≤ x` -/

lemma fejerK_sub_one (M : ℝ) : ((fejerK M - 1 : ℕ) : ℝ) = 2 * (⌈M⌉₊ : ℝ) + 1 := by
  have : fejerK M - 1 = 2 * ⌈M⌉₊ + 1 := by unfold fejerK; omega
  rw [this]; push_cast; ring

lemma per_d_bound (C4 : ℝ) (hC4 : 0 < C4)
    (H4 : ∀ (x P Q' K : ℝ) (s : ℕ) (h : ℤ), 2 ≤ x → 1 ≤ P →
      1 ≤ Q' → 1 ≤ K → P ≤ x → Q' ≤ x → K ≤ 8 * x → 1 ≤ s → IsCoprime h (s : ℤ) →
      (∑ k ∈ Finset.Icc 1 ⌊K⌋₊, ‖fejerInner P Q' h s k‖ ^ 2)
        ≤ C4 * Q' ^ 2 * (Real.log (2 * x)) ^ (65 / 2 : ℝ) *
          (K * P ^ 2 * (s : ℝ) ^ (-(1 / 2 : ℝ)) + K ^ (1 / 2 : ℝ) * P ^ (3 / 2 : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ)
            + K * P ^ (3 / 2 : ℝ)))
    (HF : ∀ (P M Q : ℝ), 1 ≤ P → 1 ≤ M → ∀ (d : ℕ), 1 ≤ d → ∀ (s : ℕ), 1 ≤ s →
      ∀ (h : ℤ) (α β : ℕ → ℂ), (∀ p, ‖α p‖ ≤ 1) →
      (Ld α β P M Q d h s) ^ 2 ≤ 2 * (∑ m ∈ Spec.dyadic M, ‖β m‖ ^ 2) *
        ∑ k ∈ Finset.Ioo (-(fejerK M : ℤ)) (fejerK M),
          (1 - |(k : ℝ)| / fejerK M) * ‖fejerInner P (Q / d) h s k‖ ^ 2)
    (D x P M Q Cβ : ℝ) (hx : 2 ≤ x) (hP : 1 ≤ P) (hM : 1 ≤ M) (hQ : 1 ≤ Q) (hQx : Q ≤ x)
    (hPM : P * M ≤ x) (hCβ : 1 ≤ Cβ) (s : ℕ) (hs : 1 ≤ s) (h : ℤ) (hcop : IsCoprime h (s : ℤ))
    (α β : ℕ → ℂ) (hα1 : ∀ p, ‖α p‖ ≤ 1)
    (hβ2 : (∑ m ∈ Spec.dyadic M, ‖β m‖ ^ 2) ≤ Cβ * M * (Real.log (2 * x)) ^ D)
    (d : ℕ) (hd : 1 ≤ d) :
    Ld α β P M Q d h s
      ≤ Q ^ 2 * (Real.sqrt Cβ * Real.log (2 * x) ^ (D / 2) * (128 + 20 * C4)
          * (x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ))) * (1 / (d : ℝ) ^ 2)
        + Q * (Real.sqrt Cβ * Real.log (2 * x) ^ (D / 2) * (128 + 20 * C4)
          * (Real.log (2 * x) ^ (65 / 4 : ℝ) * (x * P ^ (-(1 / 4 : ℝ)) + x * (s : ℝ) ^ (-(1 / 4 : ℝ))
            + x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ)))) * (1 / (d : ℝ)) := by
  have hℓ : 1 ≤ Real.log (2 * x) := one_le_log x hx
  have hℓ0 : 0 ≤ Real.log (2 * x) := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set c := (128 + 20 * C4) with hc
  have hc0 : 0 ≤ c := by linarith
  set X := x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) with hX
  set W3 := x * P ^ (-(1 / 4 : ℝ)) + x * (s : ℝ) ^ (-(1 / 4 : ℝ))
            + x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ) with hW3
  have hX0 : 0 ≤ X := mul_nonneg (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hP0 _)
  have hW30 : 0 ≤ W3 := add_nonneg (add_nonneg (mul_nonneg hx0 (Real.rpow_nonneg hP0 _))
    (mul_nonneg hx0 (Real.rpow_nonneg hs0 _)))
    (mul_nonneg (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hs0 _))
  have hL40 : 0 ≤ Real.log (2 * x) ^ (65 / 4 : ℝ) := Real.rpow_nonneg hℓ0 _
  have hLD0 : 0 ≤ Real.log (2 * x) ^ (D / 2) := Real.rpow_nonneg hℓ0 _
  have hS0 : 0 ≤ Real.sqrt Cβ * Real.log (2 * x) ^ (D / 2) * c :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hLD0) hc0
  by_cases hdQ : Q < d
  · rw [Ld_eq_zero α β P M Q (by linarith) d hdQ h s]
    have : 0 ≤ 1 / (d : ℝ) := by positivity
    have : 0 ≤ 1 / (d : ℝ) ^ 2 := by positivity
    have : 0 ≤ Q := by linarith
    positivity
  replace hdQ := not_lt.1 hdQ
  set Q' := Q / d with hQ'
  have hQ'1 : 1 ≤ Q' := by rw [hQ', le_div_iff₀ hd0]; linarith
  have hQ'x : Q' ≤ x := by
    rw [hQ', div_le_iff₀ hd0]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hQ'0 : 0 ≤ Q' := by linarith
  -- the Fejér sum
  set K := fejerK M with hKdef
  have hK1 : 1 ≤ K := by rw [hKdef]; unfold fejerK; omega
  set g : ℤ → ℝ := fun k => ‖fejerInner P Q' h s k‖ ^ 2 with hg
  have hgsym : ∀ k, g (-k) = g k := by
    intro k; simp only [hg]; rw [norm_fejerInner_neg]
  have hgn : ∀ k, 0 ≤ g k := fun k => sq_nonneg _
  have hfs := HF P M Q hP hM d hd s hs h α β hα1
  have hsplit := fejer_sum_le g hgn hgsym K hK1
  set F' := g 0 + 2 * ∑ k ∈ Finset.Icc 1 (K - 1), g k with hF'
  have hF'0 : 0 ≤ F' := add_nonneg (hgn 0)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun k _ => hgn k)))
  -- K' = K - 1
  set K' : ℝ := ((K - 1 : ℕ) : ℝ) with hK'
  have hK'e : K' = 2 * (⌈M⌉₊ : ℝ) + 1 := fejerK_sub_one M
  have hceil : (⌈M⌉₊ : ℝ) < M + 1 := Nat.ceil_lt_add_one (by linarith)
  have hK'1 : 1 ≤ K' := by
    rw [hK'e]; have := Nat.cast_nonneg (α := ℝ) ⌈M⌉₊; linarith
  have hK'5 : K' ≤ 5 * M := by rw [hK'e]; linarith
  have hMx : M ≤ x := by nlinarith
  have hPx : P ≤ x := by nlinarith
  have hK'8 : K' ≤ 8 * x := by linarith
  have h4 := H4 x P Q' K' s h hx hP hQ'1 hK'1 hPx hQ'x hK'8 hs hcop
  rw [hK', Nat.floor_natCast] at h4
  have h0 : g 0 ≤ (8 * P * Q' ^ 2) ^ 2 := by
    have hb := norm_fejerInner_le hP0 hQ'0 h s 0
    have : (P + 1) * ((Q' + 1) * (2 * Q')) ≤ 8 * P * Q' ^ 2 := by
      have h1 : P + 1 ≤ 2 * P := by linarith
      have h2 : Q' + 1 ≤ 2 * Q' := by linarith
      have h3 : (Q' + 1) * (2 * Q') ≤ (2 * Q') * (2 * Q') :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      calc (P + 1) * ((Q' + 1) * (2 * Q')) ≤ (2 * P) * ((2 * Q') * (2 * Q')) :=
            mul_le_mul h1 h3 (by positivity) (by linarith)
        _ = 8 * P * Q' ^ 2 := by ring
    exact pow_le_pow_left₀ (norm_nonneg _) (hb.trans this) 2
  have hFb : F' ≤ (8 * P * Q' ^ 2) ^ 2 + 2 * (C4 * Q' ^ 2 * (Real.log (2 * x)) ^ (65 / 2 : ℝ) *
        (K' * P ^ 2 * (s : ℝ) ^ (-(1 / 2 : ℝ)) + K' ^ (1 / 2 : ℝ) * P ^ (3 / 2 : ℝ)
          * (s : ℝ) ^ (1 / 2 : ℝ) + K' * P ^ (3 / 2 : ℝ))) := by
    rw [hF']
    have : ∑ k ∈ Finset.Icc 1 (K - 1), g k = ∑ k ∈ Finset.Icc 1 (K - 1),
        ‖fejerInner P Q' h s k‖ ^ 2 := rfl
    rw [this]
    linarith
  have halg := alg_main hP hM hPM hs1 (by linarith) hK'5 hQ'0 hℓ hC4 hFb
  -- combine
  have hSβ0 : 0 ≤ ∑ m ∈ Spec.dyadic M, ‖β m‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hLsq : (Ld α β P M Q d h s) ^ 2
      ≤ (Real.sqrt Cβ * Real.log (2 * x) ^ (D / 2) * (Q' * c * (Q' * X
          + Real.log (2 * x) ^ (65 / 4 : ℝ) * W3))) ^ 2 := by
    have e1 : (Real.sqrt Cβ * Real.log (2 * x) ^ (D / 2) * (Q' * c * (Q' * X
          + Real.log (2 * x) ^ (65 / 4 : ℝ) * W3))) ^ 2
        = (Cβ * Real.log (2 * x) ^ D) * (Q' * c * (Q' * X
          + Real.log (2 * x) ^ (65 / 4 : ℝ) * W3)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), sq_rpow hℓ0,
        show 2 * (D / 2) = D by ring]
    rw [e1]
    have hCl : 0 ≤ Cβ * Real.log (2 * x) ^ D := mul_nonneg (by linarith) (Real.rpow_nonneg hℓ0 _)
    calc (Ld α β P M Q d h s) ^ 2
        ≤ 2 * (∑ m ∈ Spec.dyadic M, ‖β m‖ ^ 2) * F' :=
          hfs.trans (mul_le_mul_of_nonneg_left hsplit (by positivity))
      _ ≤ 2 * (Cβ * M * Real.log (2 * x) ^ D) * F' := by gcongr
      _ = (Cβ * Real.log (2 * x) ^ D) * (2 * M * F') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left halg hCl
  have hR0 : 0 ≤ Real.sqrt Cβ * Real.log (2 * x) ^ (D / 2) * (Q' * c * (Q' * X
          + Real.log (2 * x) ^ (65 / 4 : ℝ) * W3)) := by positivity
  have hLd := (pow_le_pow_iff_left₀ (Ld_nonneg α β P M Q d h s) hR0 (by norm_num)).1 hLsq
  refine hLd.trans (le_of_eq ?_)
  rw [hQ']
  field_simp

/-! ### Summing over `d` -/

lemma chain_total (C4 : ℝ) (hC4 : 0 < C4)
    (H4 : (∀ (x P Q' K : ℝ) (s : ℕ) (h : ℤ), 2 ≤ x → 1 ≤ P →
      1 ≤ Q' → 1 ≤ K → P ≤ x → Q' ≤ x → K ≤ 8 * x → 1 ≤ s → IsCoprime h (s : ℤ) →
      (∑ k ∈ Finset.Icc 1 ⌊K⌋₊, ‖fejerInner P Q' h s k‖ ^ 2)
        ≤ C4 * Q' ^ 2 * (Real.log (2 * x)) ^ (65 / 2 : ℝ) *
          (K * P ^ 2 * (s : ℝ) ^ (-(1 / 2 : ℝ)) + K ^ (1 / 2 : ℝ) * P ^ (3 / 2 : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ)
            + K * P ^ (3 / 2 : ℝ))))
    (HF : (∀ (P M Q : ℝ), 1 ≤ P → 1 ≤ M → ∀ (d : ℕ), 1 ≤ d → ∀ (s : ℕ), 1 ≤ s →
      ∀ (h : ℤ) (α β : ℕ → ℂ), (∀ p, ‖α p‖ ≤ 1) →
      (Ld α β P M Q d h s) ^ 2 ≤ 2 * (∑ m ∈ Spec.dyadic M, ‖β m‖ ^ 2) *
        ∑ k ∈ Finset.Ioo (-(fejerK M : ℤ)) (fejerK M),
          (1 - |(k : ℝ)| / fejerK M) * ‖fejerInner P (Q / d) h s k‖ ^ 2))
    (H2 : (∀ (x P M Q : ℝ), 2 ≤ x → 1 ≤ P → 1 ≤ M → 1 ≤ Q → P * M ≤ x → ∀ (s : ℕ), 1 ≤ s →
      ∀ (h : ℤ) (α β : ℕ → ℂ),
      (∀ p : ℕ, ¬ (P < p ∧ (p : ℝ) ≤ 2 * P) → α p = 0) →
      (∀ m : ℕ, ¬ (M < m ∧ (m : ℝ) ≤ 2 * M) → β m = 0) →
      ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (twistG α β h s) 1 ⌊4 * x⌋₊ q (a q)‖
        ≤ 2 / Q * ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊, Ld α β P M Q d h s))
    (D x P M Q Cβ : ℝ) (hx : 2 ≤ x) (hP : 1 ≤ P) (hM : 1 ≤ M) (hQ : 1 ≤ Q) (hQx : Q ≤ x)
    (hPM : P * M ≤ x) (hCβ : 1 ≤ Cβ) (s : ℕ) (hs : 1 ≤ s) (h : ℤ) (hcop : IsCoprime h (s : ℤ))
    (α β : ℕ → ℂ) (hα1 : ∀ p, ‖α p‖ ≤ 1)
    (hα : ∀ p : ℕ, ¬ (P < p ∧ (p : ℝ) ≤ 2 * P) → α p = 0)
    (hβ : ∀ m : ℕ, ¬ (M < m ∧ (m : ℝ) ≤ 2 * M) → β m = 0)
    (hβ2 : (∑ m ∈ Spec.dyadic M, ‖β m‖ ^ 2) ≤ Cβ * M * (Real.log (2 * x)) ^ D)
    (a : ℕ → ℕ) (ha : ∀ q, Nat.Coprime (a q) q) :
    ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (twistG α β h s) 1 ⌊4 * x⌋₊ q (a q)‖
      ≤ 4 * (128 + 20 * C4) * Real.sqrt Cβ * Real.log (2 * x) ^ (18 + D / 2) *
        (x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q + (x * P ^ (-(1 / 4 : ℝ))
          + x * (s : ℝ) ^ (-(1 / 4 : ℝ)) + x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ))) := by
  have hℓ : 1 ≤ Real.log (2 * x) := one_le_log x hx
  have hℓ0 : 0 ≤ Real.log (2 * x) := by linarith
  have hℓpos : 0 < Real.log (2 * x) := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  set c := (128 + 20 * C4) with hc
  have hc0 : 0 ≤ c := by linarith
  set X := x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) with hX
  set W3 := x * P ^ (-(1 / 4 : ℝ)) + x * (s : ℝ) ^ (-(1 / 4 : ℝ))
            + x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ) with hW3
  set ℓ := Real.log (2 * x) with hℓdef
  have hX0 : 0 ≤ X := mul_nonneg (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hP0 _)
  have hW30 : 0 ≤ W3 := add_nonneg (add_nonneg (mul_nonneg hx0 (Real.rpow_nonneg hP0 _))
    (mul_nonneg hx0 (Real.rpow_nonneg hs0 _)))
    (mul_nonneg (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hs0 _))
  have hL40 : 0 ≤ ℓ ^ (65 / 4 : ℝ) := Real.rpow_nonneg hℓ0 _
  have hLD0 : 0 ≤ ℓ ^ (D / 2) := Real.rpow_nonneg hℓ0 _
  have hA0 : 0 ≤ Real.sqrt Cβ * c := mul_nonneg (Real.sqrt_nonneg _) hc0
  set SX := Real.sqrt Cβ * ℓ ^ (D / 2) * c * X with hSX
  set SZ := Real.sqrt Cβ * ℓ ^ (D / 2) * c * (ℓ ^ (65 / 4 : ℝ) * W3) with hSZ
  have hSX0 : 0 ≤ SX := by positivity
  have hSZ0 : 0 ≤ SZ := by positivity
  have hstep := H2 x P M Q hx hP hM hQ hPM s hs h α β hα hβ a ha
  have hd : ∀ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊, Ld α β P M Q d h s
      ≤ Q ^ 2 * SX * (1 / (d : ℝ) ^ 2) + Q * SZ * (1 / (d : ℝ)) := fun d hd =>
    per_d_bound C4 hC4 H4 HF D x P M Q Cβ hx hP hM hQ hQx hPM hCβ s hs h hcop α β hα1 hβ2 d
      (Finset.mem_Icc.1 hd).1
  have hsum : ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊, Ld α β P M Q d h s
      ≤ Q ^ 2 * SX * (∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (d : ℝ) ^ 2)
        + Q * SZ * (∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (d : ℝ)) := by
    refine (Finset.sum_le_sum hd).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := sum_inv_sq_le ⌊2 * Q⌋₊
  have h2 : ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (d : ℝ) ≤ 1 + ℓ := by
    refine (sum_inv_le_log _).trans ?_
    have hN : (0 : ℝ) < ⌊2 * Q⌋₊ := by
      have : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast this
    have : Real.log ⌊2 * Q⌋₊ ≤ ℓ :=
      Real.log_le_log hN ((Nat.floor_le (by linarith)).trans (by linarith))
    linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hmain : 2 / Q * ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊, Ld α β P M Q d h s
      ≤ 4 * Q * SX + 2 * SZ * (1 + ℓ) := by
    have hQ2 : 0 ≤ Q ^ 2 * SX := by positivity
    have hQ3 : 0 ≤ Q * SZ := by positivity
    have e : 2 / Q * (Q ^ 2 * SX * 2 + Q * SZ * (1 + ℓ)) = 4 * Q * SX + 2 * SZ * (1 + ℓ) := by
      field_simp; ring
    rw [← e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine hsum.trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hQ2) (mul_le_mul_of_nonneg_left h2 hQ3)
  refine hstep.trans (hmain.trans ?_)
  -- exponent bookkeeping
  have ea : ℓ ^ (D / 2) ≤ ℓ ^ (18 + D / 2) := rpow_mono_exp hℓ (by linarith)
  have eb : ℓ ^ (D / 2) * ℓ ^ (65 / 4 : ℝ) * (1 + ℓ) ≤ 2 * ℓ ^ (18 + D / 2) := by
    have e1 : ℓ ^ (D / 2) * ℓ ^ (65 / 4 : ℝ) * ℓ = ℓ ^ (D / 2 + 65 / 4 + 1) := by
      rw [Real.rpow_add hℓpos, Real.rpow_add hℓpos, Real.rpow_one]
    have e2 : ℓ ^ (D / 2 + 65 / 4 + 1) ≤ ℓ ^ (18 + D / 2) := rpow_mono_exp hℓ (by linarith)
    have e3 : ℓ ^ (D / 2) * ℓ ^ (65 / 4 : ℝ) * (1 + ℓ) ≤ ℓ ^ (D / 2) * ℓ ^ (65 / 4 : ℝ) * (2 * ℓ) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hLD0 hL40)
    have e4 : ℓ ^ (D / 2) * ℓ ^ (65 / 4 : ℝ) * (2 * ℓ) = 2 * (ℓ ^ (D / 2) * ℓ ^ (65 / 4 : ℝ) * ℓ) := by
      ring
    rw [e4, e1] at e3
    linarith
  have f1 : 4 * Q * SX ≤ 4 * (Real.sqrt Cβ * c) * (X * Q) * ℓ ^ (18 + D / 2) := by
    have := mul_le_mul_of_nonneg_left ea (by positivity : 0 ≤ 4 * (Real.sqrt Cβ * c) * (X * Q))
    calc 4 * Q * SX = 4 * (Real.sqrt Cβ * c) * (X * Q) * ℓ ^ (D / 2) := by rw [hSX]; ring
      _ ≤ _ := this
  have f2 : 2 * SZ * (1 + ℓ) ≤ 4 * (Real.sqrt Cβ * c) * W3 * ℓ ^ (18 + D / 2) := by
    have := mul_le_mul_of_nonneg_left eb (by positivity : 0 ≤ 2 * (Real.sqrt Cβ * c) * W3)
    calc 2 * SZ * (1 + ℓ) = 2 * (Real.sqrt Cβ * c) * W3 *
          (ℓ ^ (D / 2) * ℓ ^ (65 / 4 : ℝ) * (1 + ℓ)) := by rw [hSZ]; ring
      _ ≤ 2 * (Real.sqrt Cβ * c) * W3 * (2 * ℓ ^ (18 + D / 2)) := this
      _ = _ := by ring
  calc 4 * Q * SX + 2 * SZ * (1 + ℓ)
      ≤ 4 * (Real.sqrt Cβ * c) * (X * Q) * ℓ ^ (18 + D / 2)
        + 4 * (Real.sqrt Cβ * c) * W3 * ℓ ^ (18 + D / 2) := add_le_add f1 f2
    _ = _ := by ring

/-! ### The assembly, from the frozen dependency statements -/

theorem typeII_of (H4 : ∃ C4 : ℝ, 0 < C4 ∧ ∀ (x P Q' K : ℝ) (s : ℕ) (h : ℤ), 2 ≤ x → 1 ≤ P →
      1 ≤ Q' → 1 ≤ K → P ≤ x → Q' ≤ x → K ≤ 8 * x → 1 ≤ s → IsCoprime h (s : ℤ) →
      (∑ k ∈ Finset.Icc 1 ⌊K⌋₊, ‖fejerInner P Q' h s k‖ ^ 2)
        ≤ C4 * Q' ^ 2 * (Real.log (2 * x)) ^ (65 / 2 : ℝ) *
          (K * P ^ 2 * (s : ℝ) ^ (-(1 / 2 : ℝ)) + K ^ (1 / 2 : ℝ) * P ^ (3 / 2 : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ)
            + K * P ^ (3 / 2 : ℝ))) (HP : (∃ C : ℝ, 0 < C ∧ ∀ (x P M Q : ℝ), 2 ≤ x → 1 ≤ P → 1 ≤ M → 1 ≤ Q →
    P * M ≤ x → ∀ (s : ℕ) (h : ℤ) (α β : ℕ → ℂ),
    (∀ p : ℕ, ¬ (P < p ∧ (p : ℝ) ≤ 2 * P) → α p = 0) →
    (∀ m : ℕ, ¬ (M < m ∧ (m : ℝ) ≤ 2 * M) → β m = 0) →
    ∀ (a : ℕ → ℕ) (B : ℝ),
      (∀ t : ℝ, ∑ q ∈ Spec.dyadic Q,
          ‖Spec.Delta (twistG (fun p => α p * npow p t) (fun m => β m * npow m t) h s)
            1 ⌊4 * x⌋₊ q (a q)‖ ≤ B) →
    ∀ (L U : ℕ), 1 ≤ L → (U : ℝ) ≤ 2 * x →
      ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => Spec.conv α β n * Spec.e (h * n / s)) L U q (a q)‖
        ≤ C * Real.log (2 * x) * B
          + C * (Q / x) * (∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖)
                        * (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖))) (H2 : (∀ (x P M Q : ℝ), 2 ≤ x → 1 ≤ P → 1 ≤ M → 1 ≤ Q → P * M ≤ x → ∀ (s : ℕ), 1 ≤ s →
      ∀ (h : ℤ) (α β : ℕ → ℂ),
      (∀ p : ℕ, ¬ (P < p ∧ (p : ℝ) ≤ 2 * P) → α p = 0) →
      (∀ m : ℕ, ¬ (M < m ∧ (m : ℝ) ≤ 2 * M) → β m = 0) →
      ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (twistG α β h s) 1 ⌊4 * x⌋₊ q (a q)‖
        ≤ 2 / Q * ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊, Ld α β P M Q d h s)) (HF : (∀ (P M Q : ℝ), 1 ≤ P → 1 ≤ M → ∀ (d : ℕ), 1 ≤ d → ∀ (s : ℕ), 1 ≤ s →
      ∀ (h : ℤ) (α β : ℕ → ℂ), (∀ p, ‖α p‖ ≤ 1) →
      (Ld α β P M Q d h s) ^ 2 ≤ 2 * (∑ m ∈ Spec.dyadic M, ‖β m‖ ^ 2) *
        ∑ k ∈ Finset.Ioo (-(fejerK M : ℤ)) (fejerK M),
          (1 - |(k : ℝ)| / fejerK M) * ‖fejerInner P (Q / d) h s k‖ ^ 2)) :
    Spec.typeIIStatement := by
  intro D hD
  obtain ⟨C4, hC4, H4⟩ := H4
  obtain ⟨CP, hCP, HP⟩ := HP
  refine ⟨16 + CP * (4 * (128 + 20 * C4)) + CP, ?_⟩
  intro x P M Q Cβ hx hP hM hQ hPM hCβ s h hs hcop α β hα1 hα hβ hβ2 L U hL hU a ha
  have hℓ : 1 ≤ Real.log (2 * x) := one_le_log x hx
  have hℓ0 : 0 ≤ Real.log (2 * x) := by linarith
  have hℓpos : 0 < Real.log (2 * x) := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hX0 : 0 ≤ x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hP0 _)) (by linarith)
  have hW30 : 0 ≤ x * P ^ (-(1 / 4 : ℝ)) + x * (s : ℝ) ^ (-(1 / 4 : ℝ))
      + x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ) :=
    add_nonneg (add_nonneg (mul_nonneg hx0 (Real.rpow_nonneg hP0 _))
      (mul_nonneg hx0 (Real.rpow_nonneg hs0 _)))
      (mul_nonneg (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hs0 _))
  have hsC : 0 ≤ Real.sqrt Cβ := Real.sqrt_nonneg _
  have hL19 : 0 ≤ Real.log (2 * x) ^ (19 + D / 2) := Real.rpow_nonneg hℓ0 _
  have hTail : 0 ≤ Q / x * (∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖)
      * (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖) := by
    have : 0 ≤ Q / x := div_nonneg (by linarith) hx0
    have h1 : 0 ≤ ∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have h2 : 0 ≤ ∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    positivity
  have hMain0 : 0 ≤ Real.sqrt Cβ * Real.log (2 * x) ^ (19 + D / 2) *
      (x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q + x * P ^ (-(1 / 4 : ℝ))
        + x * (s : ℝ) ^ (-(1 / 4 : ℝ)) + x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ)) := by
    have : 0 ≤ x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q + x * P ^ (-(1 / 4 : ℝ))
        + x * (s : ℝ) ^ (-(1 / 4 : ℝ)) + x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ) := by
      linarith
    positivity
  have hc0 : 0 ≤ CP * (4 * (128 + 20 * C4)) := by positivity
  rcases le_or_gt Q x with hQx | hxQ
  · -- the chain, then Perron
    have hβ2d : ∀ t : ℝ, (∑ m ∈ Spec.dyadic M, ‖β m * npow m t‖ ^ 2)
        ≤ Cβ * M * (Real.log (2 * x)) ^ D := by
      intro t
      refine le_trans ?_ hβ2
      calc ∑ m ∈ Spec.dyadic M, ‖β m * npow m t‖ ^ 2 ≤ ∑ m ∈ Spec.dyadic M, ‖β m‖ ^ 2 := by
            apply Finset.sum_le_sum; intro m _
            apply pow_le_pow_left₀ (norm_nonneg _)
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) (norm_npow_le m t)
        _ ≤ ∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖ ^ 2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro m hm
              unfold Spec.dyadic at hm
              rw [Finset.mem_Ioc] at hm
              rw [Finset.mem_range]; omega
            · intros; positivity
    have hB : ∀ t : ℝ, ∑ q ∈ Spec.dyadic Q,
        ‖Spec.Delta (twistG (fun p => α p * npow p t) (fun m => β m * npow m t) h s)
          1 ⌊4 * x⌋₊ q (a q)‖
        ≤ 4 * (128 + 20 * C4) * Real.sqrt Cβ * Real.log (2 * x) ^ (18 + D / 2) *
        (x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q + (x * P ^ (-(1 / 4 : ℝ))
          + x * (s : ℝ) ^ (-(1 / 4 : ℝ)) + x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ))) := by
      intro t
      apply chain_total C4 hC4 H4 HF H2 D x P M Q Cβ hx hP hM hQ hQx hPM hCβ s hs h hcop
      · intro p; rw [norm_mul]
        exact mul_le_one₀ (hα1 p) (norm_nonneg _) (norm_npow_le p t)
      · intro p hp; simp [hα p hp]
      · intro m hm; simp [hβ m hm]
      · exact hβ2d t
      · exact ha
    have hPer := HP x P M Q hx hP hM hQ hPM s h α β hα hβ a _ hB L U hL hU
    refine hPer.trans ?_
    have e19 : Real.log (2 * x) * Real.log (2 * x) ^ (18 + D / 2)
        = Real.log (2 * x) ^ (19 + D / 2) := by
      rw [show (19 + D / 2) = 1 + (18 + D / 2) by ring, Real.rpow_add hℓpos 1 (18 + D / 2),
        Real.rpow_one]
    have e1 : CP * Real.log (2 * x) * (4 * (128 + 20 * C4) * Real.sqrt Cβ
        * Real.log (2 * x) ^ (18 + D / 2) *
        (x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q + (x * P ^ (-(1 / 4 : ℝ))
          + x * (s : ℝ) ^ (-(1 / 4 : ℝ)) + x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ))))
        = CP * (4 * (128 + 20 * C4)) * (Real.sqrt Cβ * (Real.log (2 * x) *
            Real.log (2 * x) ^ (18 + D / 2)) *
          (x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q + x * P ^ (-(1 / 4 : ℝ))
            + x * (s : ℝ) ^ (-(1 / 4 : ℝ)) + x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ))) := by ring
    rw [e1, e19]
    set Main := Real.sqrt Cβ * Real.log (2 * x) ^ (19 + D / 2) *
          (x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q + x * P ^ (-(1 / 4 : ℝ))
            + x * (s : ℝ) ^ (-(1 / 4 : ℝ)) + x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ))
    set Tail := Q / x * (∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖)
      * (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖)
    have e2 : CP * (Q / x) * (∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖)
        * (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖) = CP * Tail := by ring
    rw [e2]
    have hK0 : 0 ≤ 16 + CP * (4 * (128 + 20 * C4)) + CP := by positivity
    have := mul_nonneg hCP.le hMain0
    have := mul_nonneg hc0 hTail
    have := mul_nonneg hCP.le hTail
    have e3 : (16 + CP * (4 * (128 + 20 * C4)) + CP) * (Main + Tail)
        = CP * (4 * (128 + 20 * C4)) * Main + CP * Tail
          + (16 * Main + CP * Main + 16 * Tail + CP * (4 * (128 + 20 * C4)) * Tail) := by ring
    rw [e3]
    have : 0 ≤ 16 * Main + CP * Main + 16 * Tail + CP * (4 * (128 + 20 * C4)) * Tail := by
      positivity
    linarith
  · -- trivial bound
    have hlarge := largeQ_bound D x P M Q Cβ hx hP hM hPM hCβ hxQ s h α β hα1 hα hβ hβ2 L U hL hU a
    refine hlarge.trans ?_
    have ea : Real.log (2 * x) ^ (D / 2) ≤ Real.log (2 * x) ^ (19 + D / 2) :=
      rpow_mono_exp hℓ (by linarith)
    have h1 : Real.sqrt Cβ * Real.log (2 * x) ^ (D / 2) * (x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q)
        ≤ Real.sqrt Cβ * Real.log (2 * x) ^ (19 + D / 2) *
          (x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q + x * P ^ (-(1 / 4 : ℝ))
            + x * (s : ℝ) ^ (-(1 / 4 : ℝ)) + x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ)) := by
      have hW : x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q ≤ x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q
          + x * P ^ (-(1 / 4 : ℝ)) + x * (s : ℝ) ^ (-(1 / 4 : ℝ))
          + x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ) := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left ea hsC) hW hX0 (mul_nonneg hsC hL19)
    set Main := Real.sqrt Cβ * Real.log (2 * x) ^ (19 + D / 2) *
          (x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q + x * P ^ (-(1 / 4 : ℝ))
            + x * (s : ℝ) ^ (-(1 / 4 : ℝ)) + x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ))
    set Tail := Q / x * (∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖)
      * (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖)
    have e3 : (16 + CP * (4 * (128 + 20 * C4)) + CP) * (Main + Tail)
        = 16 * Main + ((CP * (4 * (128 + 20 * C4)) + CP) * Main
          + (16 + CP * (4 * (128 + 20 * C4)) + CP) * Tail) := by ring
    rw [e3]
    have : 0 ≤ (CP * (4 * (128 + 20 * C4)) + CP) * Main
          + (16 + CP * (4 * (128 + 20 * C4)) + CP) * Tail := by positivity
    linarith

end TypeIIAssemblyAux

theorem typeII_proved : Spec.typeIIStatement :=
  TypeIIAssemblyAux.typeII_of step4_square perron_reduction step2_group fejer_cs

end DigitSums.H1
