import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.P2Subpower

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace TauSixMeanAux

lemma log_floor_le (Y : ℝ) (hY : 1 ≤ Y) : Real.log (⌊Y⌋₊ : ℝ) ≤ Real.log Y := by
  have h1 : (1 : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by
    have : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast hY)
    exact_mod_cast this
  exact Real.log_le_log (by linarith) (Nat.floor_le (by linarith))

/-! ### Prime-power values of `ζ^m` -/

abbrev Z (m : ℕ) : ArithmeticFunction ℕ := (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ m

lemma Z_succ_apply (m n : ℕ) : Z (m + 1) n = ∑ d ∈ n.divisors, Z m d := by
  unfold Z
  rw [pow_succ', ArithmeticFunction.zeta_mul_apply]

lemma hockey (m a : ℕ) :
    ∑ i ∈ Finset.range (a + 1), (i + m).choose m = (a + m + 1).choose (m + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : a + m + 1 = a + 1 + m := by omega
    rw [h2, Nat.choose_succ_succ' (a + 1 + m) m]
    ring

lemma Z_prime_pow (p : ℕ) (hp : p.Prime) (m a : ℕ) :
    Z (m + 1) (p ^ a) = (a + m).choose m := by
  induction m generalizing a with
  | zero =>
    unfold Z
    rw [zero_add, pow_one, ArithmeticFunction.zeta_apply, if_neg (pow_ne_zero _ hp.ne_zero)]
    simp
  | succ m ih =>
    rw [Z_succ_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.sum_congr rfl (fun i _ => ih i), hockey]
    congr 1

lemma choose_ge (a : ℕ) : (a + 1) ^ 6 ≤ (a + 63).choose 63 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have key := Nat.choose_mul_succ_eq (a + 63) 63
    have e1 : a + 63 + 1 - 63 = a + 1 := by omega
    rw [e1] at key
    have e2 : a + 1 + 63 = a + 63 + 1 := by omega
    rw [e2]
    have hpoly : (a + 1) ^ 6 * (a + 64) = (a + 1 + 1) ^ 6 * (a + 1) +
        (129 * a + 534 * a ^ 2 + 895 * a ^ 3 + 760 * a ^ 4 + 327 * a ^ 5 + 57 * a ^ 6) := by ring
    have h3 : (a + 1 + 1) ^ 6 * (a + 1) ≤ (a + 63 + 1).choose 63 * (a + 1) := by
      calc (a + 1 + 1) ^ 6 * (a + 1) ≤ (a + 1) ^ 6 * (a + 64) := by rw [hpoly]; omega
        _ ≤ (a + 63).choose 63 * (a + 63 + 1) := Nat.mul_le_mul ih (by omega)
        _ = _ := key
    exact Nat.le_of_mul_le_mul_right h3 (by omega)

lemma tau6_le (k : ℕ) (hk : k ≠ 0) : (k.divisors.card) ^ 6 ≤ Z 64 k := by
  rw [← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ ArithmeticFunction.isMultiplicative_sigma hk,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization (Z 64)
      ArithmeticFunction.isMultiplicative_zeta.pow hk]
  unfold Finsupp.prod
  rw [← Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro p hp
  rw [Nat.support_factorization] at hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  dsimp only
  rw [ArithmeticFunction.sigma_zero_apply_prime_pow hpp, show (64 : ℕ) = 63 + 1 from rfl,
    Z_prime_pow p hpp]
  exact choose_ge _

/-! ### Summation lemmas -/

lemma sum_swap (N : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, F d n
      = ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if d ∣ n then F d n else 0) := by
  rw [← Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_Icc.1 hn
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hn'.2⟩, h⟩
  · rintro ⟨_, h⟩
    exact ⟨h, by omega⟩

lemma div_sum_le (N d : ℕ) (hd : 1 ≤ d) (g : ℕ → ℝ) (hg : ∀ u, 0 ≤ g u) :
    ∑ x ∈ Finset.Icc 1 N, (if d ∣ x then g (x / d) else 0) ≤ ∑ u ∈ Finset.Icc 1 (N / d), g u := by
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun x => x / d) ((Finset.Icc 1 N).filter (fun x => d ∣ x) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    exact (Nat.div_left_inj ha.2 hb.2).1 hab
  rw [← Finset.sum_image (f := g) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    rw [Finset.mem_filter] at hx
    have h1 := Finset.mem_Icc.1 hx.1
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hx.2) (by omega)
    · exact Nat.div_le_div_right h1.2
  · intro i _ _; exact hg i

lemma log_nat_nonneg (N : ℕ) : 0 ≤ Real.log (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · exact Real.log_nonneg (by exact_mod_cast h)

lemma step_H (a : ℕ → ℝ) (ha : ∀ d, 0 ≤ a d) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (∑ d ∈ n.divisors, a d) / n
      ≤ (∑ d ∈ Finset.Icc 1 N, a d / d) * (1 + Real.log N) := by
  simp_rw [Finset.sum_div]
  rw [sum_swap N (fun d n => a d / n), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  have hpt : ∀ n ∈ Finset.Icc 1 N, (if d ∣ n then a d / (n : ℝ) else 0)
      = a d / d * (if d ∣ n then (fun u : ℕ => (1 : ℝ) / (u : ℝ)) (n / d) else 0) := by
    intro n _
    split_ifs with h
    · obtain ⟨e, rfl⟩ := h
      rw [Nat.mul_div_cancel_left _ (by omega)]
      push_cast
      field_simp
    · simp
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (ha d) hdR.le)
  refine (div_sum_le N d hd1 (fun u : ℕ => (1 : ℝ) / (u : ℝ)) (fun u => by positivity)).trans ?_
  refine le_trans ?_ (P2SubpowerAux.harm_le N)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu
    rw [Finset.mem_Icc] at hu ⊢
    exact ⟨hu.1, hu.2.trans (Nat.div_le_self _ _)⟩
  · intro i _ _; positivity

lemma step_S (a : ℕ → ℝ) (ha : ∀ d, 0 ≤ a d) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, a d
      ≤ (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, a d / d := by
  rw [sum_swap N (fun d _ => a d), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  have hpt : ∀ n ∈ Finset.Icc 1 N, (if d ∣ n then a d else 0)
      = a d * (if d ∣ n then (fun _ : ℕ => (1 : ℝ)) (n / d) else 0) := by
    intro n _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
  have h1 := div_sum_le N d hd1 (fun _ : ℕ => (1 : ℝ)) (fun _ => by norm_num)
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at h1
  have h2 : ((N / d + 1 - 1 : ℕ) : ℝ) ≤ (N : ℝ) / d := by
    rw [Nat.add_sub_cancel]; exact Nat.cast_div_le
  calc a d * ∑ x ∈ Finset.Icc 1 N, (if d ∣ x then (fun _ : ℕ => (1 : ℝ)) (x / d) else 0)
      ≤ a d * ((N : ℝ) / d) := mul_le_mul_of_nonneg_left (h1.trans h2) (ha d)
    _ = (N : ℝ) * (a d / d) := by ring

lemma H_bound (N : ℕ) : ∀ m : ℕ,
    ∑ n ∈ Finset.Icc 1 N, ((Z m n : ℕ) : ℝ) / n ≤ (1 + Real.log N) ^ m := by
  intro m
  induction m with
  | zero =>
    have hpt : ∀ n ∈ Finset.Icc 1 N, ((Z 0 n : ℕ) : ℝ) / n = if n = 1 then 1 else 0 := by
      intro n _
      unfold Z
      rw [pow_zero, ArithmeticFunction.one_apply]
      split_ifs with h
      · subst h; simp
      · simp
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
    split_ifs <;> norm_num
  | succ m ih =>
    have hpt : ∀ n ∈ Finset.Icc 1 N, ((Z (m + 1) n : ℕ) : ℝ) / n
        = (∑ d ∈ n.divisors, ((Z m d : ℕ) : ℝ)) / n := by
      intro n _
      rw [Z_succ_apply]; push_cast; rfl
    rw [Finset.sum_congr rfl hpt]
    refine (step_H _ (fun d => by positivity) N).trans ?_
    rw [pow_succ]
    have hL : 0 ≤ 1 + Real.log N := by have := log_nat_nonneg N; linarith
    exact mul_le_mul_of_nonneg_right ih hL

end TauSixMeanAux

theorem tau6_mean : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
    (∑ k ∈ Finset.Icc 1 ⌊X⌋₊, ((k.divisors.card : ℝ)) ^ 6) ≤ C * X * (1 + Real.log X) ^ 63 := by
  refine ⟨1, one_pos, ?_⟩
  intro X hX
  set N := ⌊X⌋₊ with hN
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0
  have hlog : Real.log (N : ℝ) ≤ Real.log X := TauSixMeanAux.log_floor_le X hX
  have hL0 : 0 ≤ 1 + Real.log (N : ℝ) := by
    have := TauSixMeanAux.log_nat_nonneg N; linarith
  have h1 : ∀ k ∈ Finset.Icc 1 N, ((k.divisors.card : ℝ)) ^ 6
      ≤ ∑ d ∈ k.divisors, ((TauSixMeanAux.Z 63 d : ℕ) : ℝ) := by
    intro k hk
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
    have := TauSixMeanAux.tau6_le k hk0
    rw [show (64 : ℕ) = 63 + 1 from rfl, TauSixMeanAux.Z_succ_apply] at this
    exact_mod_cast this
  calc (∑ k ∈ Finset.Icc 1 N, ((k.divisors.card : ℝ)) ^ 6)
      ≤ ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, ((TauSixMeanAux.Z 63 d : ℕ) : ℝ) :=
        Finset.sum_le_sum h1
    _ ≤ (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, ((TauSixMeanAux.Z 63 d : ℕ) : ℝ) / d :=
        TauSixMeanAux.step_S _ (fun d => by positivity) N
    _ ≤ (N : ℝ) * (1 + Real.log N) ^ 63 :=
        mul_le_mul_of_nonneg_left (TauSixMeanAux.H_bound N 63) (Nat.cast_nonneg _)
    _ ≤ 1 * X * (1 + Real.log X) ^ 63 := by
        rw [one_mul]
        apply mul_le_mul hNX _ (by positivity) hX0
        exact pow_le_pow_left₀ hL0 (by linarith) 63

theorem gcd_harmonic (k : ℕ) (hk : 1 ≤ k) (Y : ℝ) (hY : 1 ≤ Y) :
    (∑ g ∈ Finset.Icc 1 ⌊Y⌋₊, (Nat.gcd g k : ℝ) / g) ≤ (k.divisors.card : ℝ) * (1 + Real.log Y) := by
  have hk0 : ((k : ℤ)) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h := P2SubpowerAux.gcd_sum_le (k : ℤ) hk0 ⌊Y⌋₊
  have heq : ∀ g ∈ Finset.Icc 1 ⌊Y⌋₊, P2SubpowerAux.f (k : ℤ) g = (Nat.gcd g k : ℝ) / g := by
    intro g _
    unfold P2SubpowerAux.f
    rw [Int.gcd_natCast_natCast, Nat.gcd_comm]
  rw [Finset.sum_congr rfl heq, Int.natAbs_natCast] at h
  refine h.trans ?_
  have hc : (0 : ℝ) ≤ (k.divisors.card : ℝ) := by positivity
  have := TauSixMeanAux.log_floor_le Y hY
  nlinarith

end DigitSums.H1
