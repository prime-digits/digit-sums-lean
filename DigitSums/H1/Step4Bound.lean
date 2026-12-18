import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.RamanujanGcd
import DigitSums.H1.GcdMul
import DigitSums.H1.GcdSum

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace Step4BoundAux

open ArithmeticFunction

/-- Scaling membership in a dyadic interval. -/
lemma mem_dyadic_mul (Y : ℝ) (hY : 0 ≤ Y) (g m : ℕ) (hg : 1 ≤ g) :
    g * m ∈ Spec.dyadic Y ↔ m ∈ Spec.dyadic (Y / g) := by
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg
  have hYg : 0 ≤ Y / g := div_nonneg hY hgpos.le
  simp only [Spec.dyadic, Finset.mem_Ioc]
  rw [Nat.floor_lt hY, Nat.floor_lt hYg, Nat.le_floor_iff (by linarith),
    Nat.le_floor_iff (by positivity)]
  push_cast
  rw [show 2 * (Y / g) = 2 * Y / g by ring, div_lt_iff₀ hgpos, le_div_iff₀ hgpos]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

lemma filter_dvd_eq_image (Y : ℝ) (hY : 0 ≤ Y) (g : ℕ) (hg : 1 ≤ g) :
    (Spec.dyadic Y).filter (fun q => g ∣ q) = (Spec.dyadic (Y / g)).image (fun m => g * m) := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hq, m, rfl⟩
    exact ⟨m, (mem_dyadic_mul Y hY g m hg).1 hq, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨(mem_dyadic_mul Y hY g m hg).2 hm, dvd_mul_right g m⟩

lemma sum_filter_dvd (Y : ℝ) (hY : 0 ≤ Y) (g : ℕ) (hg : 1 ≤ g) {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) :
    ∑ q ∈ (Spec.dyadic Y).filter (fun q => g ∣ q), f q =
      ∑ m ∈ Spec.dyadic (Y / g), f (g * m) := by
  rw [filter_dvd_eq_image Y hY g hg, Finset.sum_image]
  intro a _ b _ hab
  exact Nat.eq_of_mul_eq_mul_left (by omega) hab

lemma sum_moebius_divisors (n : ℕ) :
    (∑ g ∈ n.divisors, ((ArithmeticFunction.moebius g : ℤ) : ℂ)) = if n = 1 then 1 else 0 := by
  have h : (∑ g ∈ n.divisors, (ArithmeticFunction.moebius g : ℤ)) = if n = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  rw [← Int.cast_sum, h]
  split_ifs <;> simp

lemma coprime_ind (q p N : ℕ) (hq : 1 ≤ q) (hN : Nat.gcd q p ≤ N) :
    (if Nat.Coprime q p then (1 : ℂ) else 0) =
      ∑ g ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius g : ℤ) : ℂ) * ((if g ∣ q then 1 else 0) * (if g ∣ p then 1 else 0)) := by
  have hterm : ∀ g ∈ Finset.Icc 1 N,
      ((ArithmeticFunction.moebius g : ℤ) : ℂ) * ((if g ∣ q then 1 else 0) * (if g ∣ p then 1 else 0)) =
        if g ∣ Nat.gcd q p then ((ArithmeticFunction.moebius g : ℤ) : ℂ) else 0 := by
    intro g _
    by_cases h1 : g ∣ q <;> by_cases h2 : g ∣ p <;> simp [h1, h2, Nat.dvd_gcd_iff]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hgpos : 0 < Nat.gcd q p := Nat.gcd_pos_of_pos_left _ hq
  have hset : (Finset.Icc 1 N).filter (fun g => g ∣ Nat.gcd q p) = (Nat.gcd q p).divisors := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, _⟩
      have := Nat.le_of_dvd hgpos h
      have := Nat.pos_of_dvd_of_pos h hgpos
      exact ⟨⟨by omega, by omega⟩, h⟩
  rw [hset, sum_moebius_divisors]

lemma expand (DP DQ : Finset ℕ) (N : ℕ) (E : ℕ → ℂ) (C : ℕ → ℂ)
    (hgcd : ∀ p ∈ DP, ∀ q ∈ DQ, 1 ≤ q ∧ Nat.gcd q p ≤ N) :
    ∑ p ∈ DP, E p * ∑ q ∈ DQ.filter (fun q => Nat.Coprime q p), C q =
      ∑ g ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius g : ℤ) : ℂ) *
        ((∑ p ∈ DP.filter (fun p => g ∣ p), E p) * (∑ q ∈ DQ.filter (fun q => g ∣ q), C q)) := by
  calc ∑ p ∈ DP, E p * ∑ q ∈ DQ.filter (fun q => Nat.Coprime q p), C q
      = ∑ p ∈ DP, ∑ q ∈ DQ, ∑ g ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius g : ℤ) : ℂ) * ((if g ∣ q then 1 else 0) * (if g ∣ p then 1 else 0)) *
            (E p * C q) := by
        refine Finset.sum_congr rfl (fun p hp => ?_)
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun q hq => ?_)
        rw [← Finset.sum_mul, ← coprime_ind q p N (hgcd p hp q hq).1 (hgcd p hp q hq).2]
        split_ifs <;> ring
    _ = ∑ g ∈ Finset.Icc 1 N, ∑ p ∈ DP, ∑ q ∈ DQ,
          ((ArithmeticFunction.moebius g : ℤ) : ℂ) * ((if g ∣ q then 1 else 0) * (if g ∣ p then 1 else 0)) *
            (E p * C q) := by
        exact (Finset.sum_congr rfl (fun p _ => Finset.sum_comm)).trans Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        split_ifs <;> ring

lemma norm_e (y : ℝ) : ‖Spec.e y‖ = 1 := by
  unfold Spec.e
  rw [show (2 * Real.pi * Complex.I * (y : ℂ)) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma e_nat_mul (m : ℕ) (x : ℝ) : Spec.e (m * x) = Spec.e x ^ m := by
  unfold Spec.e
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- `|sin(πx)| ≥ 2‖x‖`. -/
lemma abs_sin_ge (x : ℝ) : 2 * Spec.dnint x ≤ |Real.sin (Real.pi * x)| := by
  unfold Spec.dnint
  set y := x - (round x : ℝ) with hy
  have hy2 : |y| ≤ 1 / 2 := abs_sub_round x
  have hx : Real.pi * x = Real.pi * y + ((round x : ℤ) : ℝ) * Real.pi := by rw [hy]; ring
  rw [hx, Real.sin_add_int_mul_pi]
  simp only [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have key : 2 * |y| ≤ Real.sin (Real.pi * |y|) := by
    have h0 : 0 ≤ Real.pi * |y| := by positivity
    have h1 : Real.pi * |y| ≤ Real.pi / 2 := by
      have := Real.pi_pos
      nlinarith
    have := Real.mul_le_sin h0 h1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc 2 * |y| = 2 / Real.pi * (Real.pi * |y|) := by field_simp
      _ ≤ _ := this
  rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h] at key ⊢
    exact le_trans key (le_abs_self _)
  · rw [h] at key ⊢
    rw [show Real.pi * y = -(Real.pi * -y) by ring, Real.sin_neg, abs_neg]
    exact le_trans key (le_abs_self _)

lemma norm_e_sub_one (x : ℝ) : 4 * Spec.dnint x ≤ ‖Spec.e x - 1‖ := by
  unfold Spec.e
  rw [show (2 * Real.pi * Complex.I * (x : ℂ)) = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  have := abs_sin_ge x
  norm_num
  linarith

lemma geom_card (a b : ℕ) (hab : a ≤ b) (x : ℝ) :
    ‖∑ m ∈ Finset.Ioc a b, Spec.e (m * x)‖ ≤ (b : ℝ) - a := by
  refine le_trans (norm_sum_le _ _) ?_
  simp only [norm_e, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hab]

lemma geom_dnint (a b : ℕ) (hab : a ≤ b) (x : ℝ) (hx : Spec.dnint x ≠ 0) :
    ‖∑ m ∈ Finset.Ioc a b, Spec.e (m * x)‖ ≤ 1 / (2 * Spec.dnint x) := by
  have hd : 0 < Spec.dnint x := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx)
  set z := Spec.e x with hz
  have hz1 : 4 * Spec.dnint x ≤ ‖z - 1‖ := norm_e_sub_one x
  have hzpos : 0 < ‖z - 1‖ := by linarith
  have hzne : z ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hzpos; exact lt_irrefl _ hzpos
  have hIoc : Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  have hsum : ∑ m ∈ Finset.Ioc a b, Spec.e (m * x) = ∑ m ∈ Finset.Ico (a + 1) (b + 1), z ^ m := by
    rw [hIoc]
    exact Finset.sum_congr rfl (fun m _ => e_nat_mul m x)
  rw [hsum, geom_sum_Ico hzne (by omega), norm_div]
  have hnz : ‖z‖ = 1 := norm_e x
  have hnum : ‖z ^ (b + 1) - z ^ (a + 1)‖ ≤ 2 := by
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_pow, norm_pow, hnz, one_pow, one_pow]; norm_num
  rw [div_le_div_iff₀ hzpos (by positivity)]
  nlinarith [norm_nonneg (z ^ (b + 1) - z ^ (a + 1))]

lemma geom_min (a b : ℕ) (hab : a ≤ b) (x L : ℝ) (hL : (b : ℝ) - a ≤ L) :
    ‖∑ m ∈ Finset.Ioc a b, Spec.e (m * x)‖ ≤
      (if Spec.dnint x = 0 then L else min L (1 / (2 * Spec.dnint x))) := by
  split_ifs with h
  · exact le_trans (geom_card a b hab x) hL
  · exact le_min (le_trans (geom_card a b hab x) hL) (geom_dnint a b hab x h)

end Step4BoundAux

/-- `min(L, 1/(2‖x‖))` with `1/0 = ∞`. -/
def geomMin (L x : ℝ) : ℝ := if Spec.dnint x = 0 then L else min L (1 / (2 * Spec.dnint x))

namespace Step4BoundAux

lemma A_bound (P : ℝ) (hP : 1 ≤ P) (k : ℕ) (h : ℤ) (s : ℕ) (g : ℕ) (hg : 1 ≤ g) :
    ‖∑ p ∈ (Spec.dyadic P).filter (fun p => g ∣ p), Spec.e ((k : ℝ) * p * h / s)‖
      ≤ geomMin (2 * P / g) ((k : ℝ) * g * h / s) := by
  rw [sum_filter_dvd P (by linarith) g hg]
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg
  have hcongr : ∀ m ∈ Spec.dyadic (P / g),
      Spec.e ((k : ℝ) * ((g * m : ℕ) : ℝ) * h / s) = Spec.e (m * ((k : ℝ) * g * h / s)) := by
    intro m _
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl hcongr]
  unfold geomMin Spec.dyadic
  have hPg : 0 ≤ P / g := by positivity
  have hab : ⌊P / g⌋₊ ≤ ⌊2 * (P / g)⌋₊ := Nat.floor_le_floor (by linarith)
  apply geom_min _ _ hab
  have h1 : (⌊2 * (P / g)⌋₊ : ℝ) ≤ 2 * (P / g) := Nat.floor_le (by positivity)
  have h2 : (0 : ℝ) ≤ ⌊P / g⌋₊ := Nat.cast_nonneg _
  rw [show 2 * P / g = 2 * (P / g) by ring]
  linarith

lemma B_bound (Q' : ℝ) (hQ : 1 ≤ Q') (k : ℕ) (hk : 1 ≤ k) (g : ℕ) (hg : 1 ≤ g) :
    ‖∑ q ∈ (Spec.dyadic Q').filter (fun q => g ∣ q), ramanujan q k‖
      ≤ (Nat.gcd g k : ℝ) * (4 * (Q' / g) * (k.divisors.card : ℝ)) := by
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg
  refine le_trans (norm_sum_le _ _) ?_
  rw [sum_filter_dvd Q' (by linarith) g hg]
  have hterm : ∀ m ∈ Spec.dyadic (Q' / g),
      ‖ramanujan (g * m) k‖ ≤ (Nat.gcd g k : ℝ) * (Nat.gcd m k : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := by
      simp only [Spec.dyadic, Finset.mem_Ioc] at hm; omega
    have h1 := ramanujan_norm_le_gcd (g * m) (Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (by omega))) (k : ℤ)
    rw [Int.gcd_natCast_natCast, Nat.gcd_comm] at h1
    refine le_trans h1 ?_
    exact_mod_cast gcd_mul_le g m k hk
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum]
  gcongr
  exact gcd_sum_dyadic (Q' / g) (by positivity) k hk

end Step4BoundAux

open Step4BoundAux in
theorem step4_bound (P Q' : ℝ) (hP : 1 ≤ P) (hQ : 1 ≤ Q') (k : ℕ) (hk : 1 ≤ k) (h : ℤ)
    (s : ℕ) (hs : 1 ≤ s) :
    ‖∑ p ∈ Spec.dyadic P, Spec.e ((k : ℝ) * p * h / s) *
        ∑ q ∈ (Spec.dyadic Q').filter (fun q : ℕ => Nat.Coprime q p), ramanujan q k‖
      ≤ 4 * Q' * (k.divisors.card : ℝ) *
        ∑ g ∈ Finset.Icc 1 ⌊min (2 * P) (2 * Q')⌋₊,
          (Nat.gcd g k : ℝ) / g * geomMin (2 * P / g) ((k : ℝ) * g * h / s) := by
  set N := ⌊min (2 * P) (2 * Q')⌋₊ with hN
  have hgcd : ∀ p ∈ Spec.dyadic P, ∀ q ∈ Spec.dyadic Q', 1 ≤ q ∧ Nat.gcd q p ≤ N := by
    intro p hp q hq
    simp only [Spec.dyadic, Finset.mem_Ioc] at hp hq
    have hq1 : 1 ≤ q := by omega
    refine ⟨hq1, ?_⟩
    have hqr : (q : ℝ) ≤ 2 * Q' := by
      have := Nat.floor_le (show (0 : ℝ) ≤ 2 * Q' by linarith)
      exact le_trans (by exact_mod_cast hq.2) this
    have hpr : (p : ℝ) ≤ 2 * P := by
      have := Nat.floor_le (show (0 : ℝ) ≤ 2 * P by linarith)
      exact le_trans (by exact_mod_cast hp.2) this
    have h1 : Nat.gcd q p ≤ q := Nat.gcd_le_left _ (by omega)
    have h2 : Nat.gcd q p ≤ p := Nat.gcd_le_right _ (by omega)
    apply Nat.le_floor
    apply le_min
    · exact le_trans (by exact_mod_cast h2) hpr
    · exact le_trans (by exact_mod_cast h1) hqr
  rw [expand _ _ N _ _ hgcd]
  refine le_trans (norm_sum_le _ _) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun g hg => ?_)
  have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg1
  have hA := A_bound P hP k h s g hg1
  have hB := B_bound Q' hQ k hk g hg1
  have hmu : ‖((ArithmeticFunction.moebius g : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  rw [norm_mul, norm_mul]
  set A := ‖∑ p ∈ (Spec.dyadic P).filter (fun p => g ∣ p), Spec.e ((k : ℝ) * p * h / s)‖
  set B := ‖∑ q ∈ (Spec.dyadic Q').filter (fun q => g ∣ q), ramanujan q k‖
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := norm_nonneg _
  calc ‖((ArithmeticFunction.moebius g : ℤ) : ℂ)‖ * (A * B) ≤ 1 * (A * B) := by
        gcongr
    _ ≤ geomMin (2 * P / g) ((k : ℝ) * g * h / s) *
          ((Nat.gcd g k : ℝ) * (4 * (Q' / g) * (k.divisors.card : ℝ))) := by
        rw [one_mul]
        exact mul_le_mul hA hB hB0 (le_trans hA0 hA)
    _ = 4 * Q' * (k.divisors.card : ℝ) *
          ((Nat.gcd g k : ℝ) / g * geomMin (2 * P / g) ((k : ℝ) * g * h / s)) := by
        field_simp

end DigitSums.H1
