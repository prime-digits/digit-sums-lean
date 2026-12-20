import Mathlib
import DigitSums.H1.CoveringSpec
import DigitSums.H1.B1B5.SpecB1B5

/-!
# Paper 1 v4.3, `thm:covering` (P2): glue lemmas (seat D1220, `CovP2*`)

Encoding translations between the frozen (P2) spec (`DigitSums.H1.Spec.Delta`, `digitF`, ...)
and the frozen (b1)-(b3) spec (`SpecB1B5.deltaDisc`, `polyCellTest`, ...), Abel summation for the
discrepancy, and the prime-power error used to pass from `Λ` to `1_P` (paper l. 2088-2089,
"partial summation with weight `1/log m`").
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.CovP2

open DigitSums.H1.Spec

/-! ## 1. Discrepancy as a weighted range sum, linearity, Abel summation -/

/-- Coefficient of `g m` in `Delta g L y q a` (for `L ≤ m ≤ y`). -/
def kap (L q a m : ℕ) : ℂ :=
  (if L ≤ m then 1 else 0) *
    ((if m ≡ a [MOD q] then 1 else 0) - (1 / (Nat.totient q : ℂ)) *
      (if Nat.Coprime m q then 1 else 0))

lemma Icc_eq_filter_range (L y : ℕ) :
    Finset.Icc L y = (Finset.range (y + 1)).filter (fun m => L ≤ m) := by
  ext m; simp [and_comm]

lemma delta_eq_range (g : ℕ → ℂ) (L y q a : ℕ) :
    Delta g L y q a = ∑ m ∈ Finset.range (y + 1), kap L q a m * g m := by
  unfold Delta kap
  rw [Icc_eq_filter_range, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> ring

lemma delta_sub (g h : ℕ → ℂ) (L U q a : ℕ) :
    Delta (fun m => g m - h m) L U q a = Delta g L U q a - Delta h L U q a := by
  simp only [delta_eq_range, mul_sub, Finset.sum_sub_distrib]

lemma delta_congr {g h : ℕ → ℂ} (L U q a : ℕ) (hgh : ∀ m, L ≤ m → m ≤ U → g m = h m) :
    Delta g L U q a = Delta h L U q a := by
  unfold Delta
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm; rw [hgh m hm.1 hm.2]
  · congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm; rw [hgh m hm.1 hm.2]

/-- Abel summation on `range`. -/
lemma abel_range (h w : ℕ → ℂ) (U : ℕ) :
    ∑ m ∈ Finset.range (U + 1), h m * w m =
      w U * ∑ m ∈ Finset.range (U + 1), h m +
        ∑ y ∈ Finset.range U, (w y - w (y + 1)) * ∑ m ∈ Finset.range (y + 1), h m := by
  induction U with
  | zero => simp [mul_comm]
  | succ U ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun y => (w y - w (y + 1)) * _),
      Finset.sum_range_succ (fun m => h m) (U + 1)]
    ring

/-- Abel summation for the discrepancy. -/
lemma delta_abel (g w : ℕ → ℂ) (L U q a : ℕ) :
    Delta (fun m => g m * w m) L U q a =
      w U * Delta g L U q a + ∑ y ∈ Finset.range U, (w y - w (y + 1)) * Delta g L y q a := by
  simp only [delta_eq_range]
  have := abel_range (fun m => kap L q a m * g m) w U
  simp only [mul_assoc] at this ⊢
  exact this

/-- Telescoping for an antitone real weight. -/
lemma telescope (w : ℕ → ℝ) (U : ℕ) :
    w U + ∑ y ∈ Finset.range U, (w y - w (y + 1)) = w 0 := by
  induction U with
  | zero => simp
  | succ U ih => rw [Finset.sum_range_succ]; linarith

/-- Abel summation bound, summed-norm form: if every initial interval `[L, y]`, `y ≤ U`,
has `∑_q ‖Δ_q‖ ≤ B`, then the `w`-weighted discrepancy has `∑_q ‖Δ_q(g w)‖ ≤ w 0 * B`. -/
lemma abel_sum_norm_le (g : ℕ → ℂ) (w : ℕ → ℝ) (hw : Antitone w) (hw0 : ∀ m, 0 ≤ w m)
    (S : Finset ℕ) (a : ℕ → ℕ) (L U : ℕ) (B : ℝ)
    (hB : ∀ y ≤ U, ∑ q ∈ S, ‖Delta g L y q (a q)‖ ≤ B) :
    ∑ q ∈ S, ‖Delta (fun m => g m * (w m : ℂ)) L U q (a q)‖ ≤ w 0 * B := by
  have hd : ∀ y, 0 ≤ w y - w (y + 1) := fun y => sub_nonneg.2 (hw (Nat.le_succ y))
  calc ∑ q ∈ S, ‖Delta (fun m => g m * (w m : ℂ)) L U q (a q)‖
      ≤ ∑ q ∈ S, (w U * ‖Delta g L U q (a q)‖ +
          ∑ y ∈ Finset.range U, (w y - w (y + 1)) * ‖Delta g L y q (a q)‖) := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [delta_abel]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 U)]
        · refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (hd y)]
    _ = w U * ∑ q ∈ S, ‖Delta g L U q (a q)‖ +
          ∑ y ∈ Finset.range U, (w y - w (y + 1)) * ∑ q ∈ S, ‖Delta g L y q (a q)‖ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
    _ ≤ w U * B + ∑ y ∈ Finset.range U, (w y - w (y + 1)) * B := by
        refine add_le_add (mul_le_mul_of_nonneg_left (hB U le_rfl) (hw0 U))
          (Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
            (hB y (Finset.mem_range.1 hy).le) (hd y))
    _ = w 0 * B := by rw [← Finset.sum_mul, ← add_mul, telescope]

/-- Abel summation bound, weighted-sum form (well-factorable clause). -/
lemma abel_wsum_norm_le (g : ℕ → ℂ) (w : ℕ → ℝ) (hw : Antitone w) (hw0 : ∀ m, 0 ≤ w m)
    (S : Finset ℕ) (c : ℕ → ℂ) (a L U : ℕ) (B : ℝ)
    (hB : ∀ y ≤ U, ‖∑ q ∈ S, c q * Delta g L y q a‖ ≤ B) :
    ‖∑ q ∈ S, c q * Delta (fun m => g m * (w m : ℂ)) L U q a‖ ≤ w 0 * B := by
  have hd : ∀ y, 0 ≤ w y - w (y + 1) := fun y => sub_nonneg.2 (hw (Nat.le_succ y))
  have hsplit : ∑ q ∈ S, c q * Delta (fun m => g m * (w m : ℂ)) L U q a =
      (w U : ℂ) * ∑ q ∈ S, c q * Delta g L U q a +
        ∑ y ∈ Finset.range U, ((w y - w (y + 1) : ℝ) : ℂ) * ∑ q ∈ S, c q * Delta g L y q a := by
    simp only [delta_abel, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun q _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun q _ => ?_
      push_cast; ring
  rw [hsplit]
  calc _ ≤ w U * B + ∑ y ∈ Finset.range U, (w y - w (y + 1)) * B := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 U)]
          exact mul_le_mul_of_nonneg_left (hB U le_rfl) (hw0 U)
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd y)]
          exact mul_le_mul_of_nonneg_left (hB y (Finset.mem_range.1 hy).le) (hd y)
    _ = w 0 * B := by rw [← Finset.sum_mul, ← add_mul, telescope]

/-! ## 2. The weight `1/log m` and the prime/prime-power split -/

/-- `w(m) = 1 / log (max m 2)`. -/
def wlog (m : ℕ) : ℝ := 1 / Real.log (max (m : ℝ) 2)

lemma log_max_pos (m : ℕ) : 0 < Real.log (max (m : ℝ) 2) :=
  Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))

lemma wlog_nonneg (m : ℕ) : 0 ≤ wlog m := by
  unfold wlog; exact div_nonneg zero_le_one (log_max_pos m).le

lemma wlog_antitone : Antitone wlog := by
  intro m m' h
  unfold wlog
  apply one_div_le_one_div_of_le (log_max_pos m)
  apply Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  exact max_le_max (by exact_mod_cast h) le_rfl

lemma wlog_zero : wlog 0 = 1 / Real.log 2 := by
  simp [wlog]

/-- The prime-power remainder `E(m) = Λ(m)/log m` on non-primes. -/
def Epp (m : ℕ) : ℂ := if m.Prime then 0 else vonMangoldtC m * (wlog m : ℂ)

lemma primeInd_eq (m : ℕ) : primeInd m = vonMangoldtC m * (wlog m : ℂ) - Epp m := by
  unfold Epp primeInd
  by_cases hp : m.Prime
  · simp only [hp, if_true, sub_zero]
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hp.two_le
    have hmax : max (m : ℝ) 2 = m := max_eq_left h2
    have hlog : Real.log m ≠ 0 := (Real.log_pos (by linarith)).ne'
    unfold vonMangoldtC wlog
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp, hmax, ← Complex.ofReal_mul,
      mul_one_div_cancel hlog]
    simp
  · simp [hp]

lemma Epp_norm_le (m : ℕ) : ‖Epp m‖ ≤ 1 := by
  unfold Epp
  split_ifs
  · simp
  · unfold vonMangoldtC wlog
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (div_nonneg zero_le_one
        (log_max_pos m).le))]
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m <;> simp
    · have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      rw [max_eq_left h2, mul_one_div]
      have hpos : 0 < Real.log m := Real.log_pos (by linarith)
      rw [div_le_one hpos]
      exact ArithmeticFunction.vonMangoldt_le_log

/-- Proper prime powers `m = p^k`, `k ≥ 2`. -/
def IsPPP (m : ℕ) : Prop := IsPrimePow m ∧ ¬ m.Prime

lemma Epp_eq_zero_of_not (m : ℕ) (h : ¬ IsPPP m) : Epp m = 0 := by
  unfold Epp IsPPP at *
  by_cases hp : m.Prime
  · simp [hp]
  · have : ¬ IsPrimePow m := fun h' => h ⟨h', hp⟩
    simp [hp, vonMangoldtC, ArithmeticFunction.vonMangoldt_eq_zero_iff.2 this]

open Classical in
/-- Counting proper prime powers: `#{m ≤ X : m = p^k, k ≥ 2} ≤ (√X + 1)(log₂ X + 1)`. -/
lemma card_ppp_le (X : ℕ) :
    ((Finset.Icc 1 X).filter IsPPP).card ≤ (Nat.sqrt X + 1) * (Nat.log 2 X + 1) := by
  have hsub : (Finset.Icc 1 X).filter IsPPP ⊆
      ((Finset.range (Nat.sqrt X + 1)) ×ˢ (Finset.range (Nat.log 2 X + 1))).image
        (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm1, hmX⟩, hpp, hnp⟩ := hm
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have : k = 1 := by omega
      subst this; exact hnp (by simpa using hp)
    rw [Finset.mem_image]
    refine ⟨(p, k), Finset.mem_product.2 ⟨?_, ?_⟩, rfl⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_sqrt']
      calc p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ X := hmX
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.le_log_of_pow_le (by norm_num)
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        _ ≤ X := hmX
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = _ := by simp

/-- Trivial bound `‖Δ_h(I;q,a)‖ ≤ 2 ∑_{m ∈ I} ‖h m‖` for `q ≥ 1`. -/
lemma delta_norm_le_two (h : ℕ → ℂ) (L U q a : ℕ) (hq : 1 ≤ q) :
    ‖Delta h L U q a‖ ≤ 2 * ∑ m ∈ Finset.Icc L U, ‖h m‖ := by
  unfold Delta
  have hphi : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 hq
  have h1 : ‖∑ n ∈ Finset.Icc L U, if n ≡ a [MOD q] then h n else 0‖ ≤
      ∑ m ∈ Finset.Icc L U, ‖h m‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    split_ifs <;> simp
  have h2 : ‖∑ n ∈ Finset.Icc L U, if Nat.Coprime n q then h n else 0‖ ≤
      ∑ m ∈ Finset.Icc L U, ‖h m‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    split_ifs <;> simp
  have h3 : ‖(1 / (Nat.totient q : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_natCast]
    exact (div_le_one (by linarith)).2 hphi
  calc _ ≤ ‖∑ n ∈ Finset.Icc L U, if n ≡ a [MOD q] then h n else 0‖ +
        ‖(1 / (Nat.totient q : ℂ))‖ *
          ‖∑ n ∈ Finset.Icc L U, if Nat.Coprime n q then h n else 0‖ := by
        refine (norm_sub_le _ _).trans (le_of_eq ?_); rw [norm_mul]
    _ ≤ ∑ m ∈ Finset.Icc L U, ‖h m‖ + 1 * ∑ m ∈ Finset.Icc L U, ‖h m‖ :=
        add_le_add h1 (mul_le_mul h3 h2 (norm_nonneg _) zero_le_one)
    _ = _ := by ring

open Classical in
/-- The prime-power part: `‖Δ_{E·F}(I;q,a)‖ ≤ 2 (√U + 1)(log₂ U + 1)` for `1`-bounded `F`. -/
lemma delta_Epp_le (F : ℕ → ℂ) (hF : ∀ m, ‖F m‖ ≤ 1) (L U q a : ℕ) (hq : 1 ≤ q) (hL : 1 ≤ L) :
    ‖Delta (fun m => Epp m * F m) L U q a‖ ≤
      2 * (((Nat.sqrt U + 1) * (Nat.log 2 U + 1) : ℕ) : ℝ) := by
  refine (delta_norm_le_two _ L U q a hq).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc ∑ m ∈ Finset.Icc L U, ‖Epp m * F m‖
      ≤ ∑ m ∈ Finset.Icc 1 U, (if IsPPP m then (1 : ℝ) else 0) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hL le_rfl)
          (fun _ _ _ => norm_nonneg _)).trans (Finset.sum_le_sum fun m _ => ?_)
        by_cases h : IsPPP m
        · rw [if_pos h, norm_mul]
          exact (mul_le_mul (Epp_norm_le m) (hF m) (norm_nonneg _) zero_le_one).trans
            (by norm_num)
        · rw [if_neg h, Epp_eq_zero_of_not m h]; simp
    _ = (((Finset.Icc 1 U).filter IsPPP).card : ℝ) := by
        rw [← Finset.sum_filter]; simp
    _ ≤ _ := by exact_mod_cast card_ppp_le U

end DigitSums.H1.CovP2
