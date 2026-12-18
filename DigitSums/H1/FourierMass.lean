import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.RamanujanSigma
import DigitSums.H1.TotientOverN
import DigitSums.H1.P2Subpower

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace FourierMassAux

lemma dy_eq (A : ℝ) (hA : 0 ≤ A) : Spec.dy A = Finset.Ioc ⌊A⌋₊ ⌊2 * A⌋₊ := by
  ext d
  unfold Spec.dy
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.floor_lt hA]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩

lemma inner_le (m : ℤ) (hm : m ≠ 0) (d : ℕ) (hd : 1 ≤ d) :
    (∑ k ∈ (Int.gcd m d).divisors, (k : ℝ)) / d ≤
      ∑ k ∈ m.natAbs.divisors, (if k ∣ d then (1 : ℝ) / ((d / k : ℕ) : ℝ) else 0) := by
  have hg_n : Int.gcd m (d : ℤ) ∣ m.natAbs :=
    Int.ofNat_dvd_left.1 (Int.gcd_dvd_left m (d : ℤ))
  have hg_d : Int.gcd m (d : ℤ) ∣ d :=
    Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right m (d : ℤ))
  have hg0 : Int.gcd m (d : ℤ) ≠ 0 := by
    intro h0; rw [h0] at hg_d; simp at hg_d; omega
  rw [Finset.sum_div]
  calc ∑ k ∈ (Int.gcd m d).divisors, (k : ℝ) / d
      = ∑ k ∈ (Int.gcd m d).divisors,
          (if k ∣ d then (1 : ℝ) / ((d / k : ℕ) : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkg : k ∣ Int.gcd m d := Nat.dvd_of_mem_divisors hk
        have hkd : k ∣ d := hkg.trans hg_d
        rw [if_pos hkd]
        have hk0 : k ≠ 0 := by
          intro h0; rw [h0] at hkd; simp at hkd; omega
        have hk0' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
        rw [Nat.cast_div hkd hk0', one_div_div]
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Nat.divisors_subset_of_dvd (Int.natAbs_ne_zero.2 hm) hg_n
        · intro i _ _; split_ifs <;> positivity

lemma sum_bound (m : ℤ) (hm : m ≠ 0) (A X : ℝ) (hA : 1 ≤ A) (hAX : A ≤ X) :
    ‖∑ d ∈ Spec.dy A, ramanujan d m / (d : ℂ)‖ ≤
      (m.natAbs.divisors.card : ℝ) * (1 + Real.log ⌊2 * X⌋₊) := by
  have hS := P2SubpowerAux.dy_sub A X (by linarith) hAX
  have hd1 : ∀ d ∈ Spec.dy A, 1 ≤ d := fun d hd => (Finset.mem_Icc.1 (hS hd)).1
  calc ‖∑ d ∈ Spec.dy A, ramanujan d m / (d : ℂ)‖
      ≤ ∑ d ∈ Spec.dy A, ‖ramanujan d m / (d : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Spec.dy A, ∑ k ∈ m.natAbs.divisors,
          (if k ∣ d then (1 : ℝ) / ((d / k : ℕ) : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro d hd
        rw [norm_div, Complex.norm_natCast]
        refine le_trans ?_ (inner_le m hm d (hd1 d hd))
        have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1 d hd
        exact div_le_div_of_nonneg_right (ramanujan_norm_le_sigma d (hd1 d hd) m) hdpos.le
    _ = ∑ k ∈ m.natAbs.divisors, ∑ d ∈ Spec.dy A,
          (if k ∣ d then (1 : ℝ) / ((d / k : ℕ) : ℝ) else 0) := Finset.sum_comm
    _ ≤ ∑ k ∈ m.natAbs.divisors, (1 + Real.log ⌊2 * X⌋₊) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk1 : 1 ≤ k := Nat.pos_of_mem_divisors hk
        exact (P2SubpowerAux.sum_div_le _ _ k hk1 hS (fun v => (1 : ℝ) / (v : ℝ))
          (fun v => by positivity)).trans (P2SubpowerAux.harm_le _)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

lemma count (a b k : ℕ) (hab : a ≤ b) :
    ((Finset.Ioc a b).filter (fun x => k ∣ x)).card = b / k - a / k := by
  have h1 := Nat.Ioc_filter_dvd_card_eq_div b k
  have h2 := Nat.Ioc_filter_dvd_card_eq_div a k
  rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab, Finset.filter_union,
    Finset.card_union_of_disjoint] at h1
  · omega
  · apply Finset.disjoint_left.2
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hx hx'
    omega

lemma count_real (A : ℝ) (hA : 0 ≤ A) (k : ℕ) (hk : 1 ≤ k) :
    |(((Finset.Ioc ⌊A⌋₊ ⌊2 * A⌋₊).filter (fun x => k ∣ x)).card : ℝ) - A / k| ≤ 1 := by
  have hab : ⌊A⌋₊ ≤ ⌊2 * A⌋₊ := Nat.floor_le_floor (by linarith)
  rw [count _ _ _ hab]
  have hle : ⌊A⌋₊ / k ≤ ⌊2 * A⌋₊ / k := Nat.div_le_div_right hab
  rw [Nat.cast_sub hle, ← Nat.floor_div_natCast A k, ← Nat.floor_div_natCast (2 * A) k]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hA' : 0 ≤ A / k := by positivity
  have h2A' : 0 ≤ 2 * A / k := by positivity
  have e1 := Nat.floor_le hA'
  have e2 := Nat.lt_floor_add_one (A / k)
  have e3 := Nat.floor_le h2A'
  have e4 := Nat.lt_floor_add_one (2 * A / k)
  have : 2 * A / k = 2 * (A / k) := by ring
  rw [abs_le]
  constructor <;> linarith

lemma moebius_sq_sum (b : ℕ) (hb : 1 ≤ b) :
    2 - Real.pi ^ 2 / 6 ≤
      ∑ k ∈ Finset.Icc 1 b, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 := by
  have h1 : ∑ k ∈ Finset.Icc 1 b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 :=
    sum_le_hasSum _ (fun i _ => by positivity) hasSum_zeta_two
  have h2 : (2 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 b,
      ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 + (1 : ℝ) / (k : ℝ) ^ 2) := by
    have hmem : 1 ∈ Finset.Icc 1 b := Finset.mem_Icc.2 ⟨le_rfl, hb⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun k : ℕ =>
      (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 + (1 : ℝ) / (k : ℝ) ^ 2) ?_ hmem)
    · simp; norm_num
    · intro k _
      have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have : 0 ≤ (ArithmeticFunction.moebius k : ℝ) + 1 := by
        linarith [(abs_le.1 hmu).1]
      rw [← add_div]
      positivity
  rw [Finset.sum_add_distrib] at h2
  linarith

lemma main_lower (A : ℝ) (hA : 1 ≤ A) :
    A * (2 - Real.pi ^ 2 / 6) - (1 + Real.log ⌊2 * A⌋₊) ≤
      ∑ d ∈ Spec.dy A, (Nat.totient d : ℝ) / d := by
  have hA0 : 0 ≤ A := by linarith
  rw [dy_eq A hA0]
  set a := ⌊A⌋₊ with ha
  set b := ⌊2 * A⌋₊ with hb
  have hb1 : 1 ≤ b := by
    rw [hb]; apply Nat.le_floor; push_cast; linarith
  set g : ℕ → ℝ := fun k => (ArithmeticFunction.moebius k : ℝ) / k with hg
  have step1 : ∑ d ∈ Finset.Ioc a b, (Nat.totient d : ℝ) / d
      = ∑ d ∈ Finset.Ioc a b, ∑ k ∈ Finset.Icc 1 b, (if k ∣ d then g k else 0) := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_Ioc] at hd
    have hd1 : 1 ≤ d := by omega
    rw [totient_div_eq d hd1, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k
    rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hk, _⟩
      have := Nat.le_of_dvd (by omega) hk
      have : 0 < k := Nat.pos_of_dvd_of_pos hk (by omega)
      exact ⟨⟨by omega, by omega⟩, hk⟩
    · rintro ⟨_, hk⟩; exact ⟨hk, by omega⟩
  have step2 : ∑ d ∈ Finset.Ioc a b, ∑ k ∈ Finset.Icc 1 b, (if k ∣ d then g k else 0)
      = ∑ k ∈ Finset.Icc 1 b,
          g k * (((Finset.Ioc a b).filter (fun x => k ∣ x)).card : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have step3 : ∀ k ∈ Finset.Icc 1 b,
      A * ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) - 1 / (k : ℝ) ≤
        g k * (((Finset.Ioc a b).filter (fun x => k ∣ x)).card : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hy := count_real A hA0 k hk1
    rw [← ha, ← hb] at hy
    set N : ℝ := (((Finset.Ioc a b).filter (fun x => k ∣ x)).card : ℝ)
    set μk : ℝ := (ArithmeticFunction.moebius k : ℝ) with hμk
    have hmu : |μk| ≤ 1 := by
      rw [hμk]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hm1 := abs_le.1 hmu
    have hy1 := abs_le.1 hy
    have hprod : -1 ≤ μk * (N - A / k) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + μk) (by linarith : (0 : ℝ) ≤ 1 + (N - A / k)),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - μk) (by linarith : (0 : ℝ) ≤ 1 - (N - A / k))]
    have hkey : g k * N - (A * (μk / (k : ℝ) ^ 2) - 1 / (k : ℝ))
        = (μk * (N - A / k) + 1) / k := by
      rw [hg]; field_simp; ring
    have : 0 ≤ (μk * (N - A / k) + 1) / k := by
      apply div_nonneg _ hk0.le; linarith
    linarith
  have step4 : ∑ k ∈ Finset.Icc 1 b,
      (A * ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) - 1 / (k : ℝ))
      = A * ∑ k ∈ Finset.Icc 1 b, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2
        - ∑ k ∈ Finset.Icc 1 b, (1 : ℝ) / (k : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hharm := P2SubpowerAux.harm_le b
  have hmu := moebius_sq_sum b hb1
  rw [step1, step2]
  refine le_trans ?_ (Finset.sum_le_sum step3)
  rw [step4]
  nlinarith

end FourierMassAux

theorem fourier_mass_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (X A : ℝ) (m : ℤ), 2 ≤ X → 1 ≤ A → A ≤ X → m ≠ 0 → (|m| : ℝ) ≤ X →
      ‖∑ d ∈ Spec.dy A, ramanujan d m / (d : ℂ)‖ ≤ C * X ^ ε := by
  obtain ⟨C1, hC1, hτ⟩ := P2SubpowerAux.tau_bound (ε / 2) (by linarith)
  refine ⟨C1 * (2 + 2 / ε), ?_⟩
  intro X A m hX hA hAX hm hmX
  have hX0 : (0 : ℝ) < X := by linarith
  have hb := FourierMassAux.sum_bound m hm A X hA hAX
  refine le_trans hb ?_
  -- divisor bound
  have hn1 : 1 ≤ m.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 hm)
  have ht := hτ m.natAbs hn1
  have habs : ((m.natAbs : ℕ) : ℝ) = (|m| : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have ht2 : ((m.natAbs.divisors.card : ℕ) : ℝ) ≤ C1 * X ^ (ε / 2) := by
    refine ht.trans ?_
    apply mul_le_mul_of_nonneg_left _ hC1.le
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    rw [habs]; exact hmX
  -- log bound
  have hU : (0 : ℝ) < (⌊2 * X⌋₊ : ℝ) := by
    have : 1 ≤ ⌊2 * X⌋₊ := by apply Nat.le_floor; push_cast; linarith
    exact_mod_cast this
  have hUle : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have hl1 : Real.log ⌊2 * X⌋₊ ≤ Real.log (2 * X) := Real.log_le_log hU hUle
  have hl2 : Real.log (2 * X) = Real.log 2 + Real.log X :=
    Real.log_mul (by norm_num) (by linarith)
  have hl3 : Real.log X ≤ X ^ (ε / 2) / (ε / 2) := Real.log_le_rpow_div hX0.le (by linarith)
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hXe : 1 ≤ X ^ (ε / 2) := Real.one_le_rpow (by linarith) (by linarith)
  have hdiv : X ^ (ε / 2) / (ε / 2) = (2 / ε) * X ^ (ε / 2) := by
    field_simp
  have hlog : 1 + Real.log ⌊2 * X⌋₊ ≤ (2 + 2 / ε) * X ^ (ε / 2) := by
    have : 0 < 2 / ε := by positivity
    nlinarith
  have hlog0 : 0 ≤ 1 + Real.log ⌊2 * X⌋₊ := by
    have : 0 ≤ Real.log ⌊2 * X⌋₊ := Real.log_nonneg (by
      have : 1 ≤ ⌊2 * X⌋₊ := by apply Nat.le_floor; push_cast; linarith
      exact_mod_cast this)
    linarith
  have hsplit : X ^ ε = X ^ (ε / 2) * X ^ (ε / 2) := by
    rw [← Real.rpow_add hX0]; ring_nf
  calc (m.natAbs.divisors.card : ℝ) * (1 + Real.log ⌊2 * X⌋₊)
      ≤ (C1 * X ^ (ε / 2)) * ((2 + 2 / ε) * X ^ (ε / 2)) :=
        mul_le_mul ht2 hlog hlog0 (by positivity)
    _ = C1 * (2 + 2 / ε) * X ^ ε := by rw [hsplit]; ring

theorem farey_mass_lower : ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 1 ≤ A →
    c * A ≤ ∑ d ∈ Spec.dy A, (Nat.totient d : ℝ) / d := by
  refine ⟨1 / 320000, by norm_num, ?_⟩
  intro A hA
  have hA0 : 0 ≤ A := by linarith
  have hnn : ∀ d ∈ Spec.dy A, 0 ≤ (Nat.totient d : ℝ) / d := fun d _ => by positivity
  by_cases hbig : 400 ≤ A
  · have hmain := FourierMassAux.main_lower A hA
    have hpi : Real.pi ^ 2 / 6 < 1.66 := by
      have h1 := Real.pi_lt_d2
      have h2 := Real.pi_pos
      nlinarith
    have hb0 : (0 : ℝ) < (⌊2 * A⌋₊ : ℝ) := by
      have : 1 ≤ ⌊2 * A⌋₊ := by apply Nat.le_floor; push_cast; linarith
      exact_mod_cast this
    have hl1 : Real.log ⌊2 * A⌋₊ ≤ Real.log (2 * A) :=
      Real.log_le_log hb0 (Nat.floor_le (by linarith))
    have hl2 : Real.log (2 * A) ≤ (2 * A) ^ (1 / 2 : ℝ) / (1 / 2) :=
      Real.log_le_rpow_div (by linarith) (by norm_num)
    set s := (2 * A) ^ (1 / 2 : ℝ) with hs
    have hs0 : 0 ≤ s := by positivity
    have hs2 : s ^ 2 = 2 * A := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have hs20 : 20 ≤ s := by nlinarith
    nlinarith
  · push_neg at hbig
    set d0 := ⌊A⌋₊ + 1 with hd0
    have hmem : d0 ∈ Spec.dy A := by
      rw [FourierMassAux.dy_eq A hA0, Finset.mem_Ioc]
      refine ⟨by omega, ?_⟩
      apply Nat.le_floor
      rw [hd0]; push_cast
      have := Nat.floor_le hA0
      linarith
    have h1 := Finset.single_le_sum hnn hmem
    have hd0pos : (0 : ℝ) < d0 := by positivity
    have hd0le : (d0 : ℝ) ≤ 401 := by
      rw [hd0]; push_cast
      have := Nat.floor_le hA0
      linarith
    have htot : (1 : ℝ) ≤ Nat.totient d0 := by
      have : 0 < Nat.totient d0 := Nat.totient_pos.2 (by omega)
      exact_mod_cast this
    have h2 : (1 : ℝ) / 401 ≤ (Nat.totient d0 : ℝ) / d0 := by
      rw [div_le_div_iff₀ (by norm_num) hd0pos]
      nlinarith
    nlinarith

end DigitSums.H1
