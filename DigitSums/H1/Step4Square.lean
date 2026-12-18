import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.TypeIIDefs
import DigitSums.H1.Step4Bound
import DigitSums.H1.TauSixMean
import DigitSums.H1.Sawtooth4
import DigitSums.H1.GSeries

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace Step4SquareAux

lemma dnint_add_int (x : ℝ) (n : ℤ) : Spec.dnint (x + n) = Spec.dnint x := by
  unfold Spec.dnint
  rw [round_add_intCast]
  push_cast
  congr 1
  ring

lemma dnint_intCast (n : ℤ) : Spec.dnint (n : ℝ) = 0 := by
  simp [Spec.dnint, round_intCast]

lemma geomMin_nonneg (L x : ℝ) (hL : 0 ≤ L) : 0 ≤ geomMin L x := by
  unfold geomMin
  split_ifs
  · exact hL
  · exact le_min hL (div_nonneg zero_le_one (mul_nonneg zero_le_two (abs_nonneg _)))

lemma geomMin_le (L x : ℝ) : geomMin L x ≤ L := by
  unfold geomMin
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma geomMin_congr (L x y : ℝ) (hxy : Spec.dnint x = Spec.dnint y) :
    geomMin L x = geomMin L y := by
  unfold geomMin; rw [hxy]

/-- the fourth-power summand -/
def fB (A : ℝ) (h0 : ℤ) (s0 : ℕ) (k : ℕ) : ℝ := geomMin A ((k : ℝ) * h0 / s0) ^ 4

/-- the summand restricted to non-multiples of `s0` -/
def GB (A : ℝ) (h0 : ℤ) (s0 : ℕ) (k : ℕ) : ℝ := if s0 ∣ k then 0 else fB A h0 s0 k

lemma fB_nonneg (A : ℝ) (h0 : ℤ) (s0 k : ℕ) : 0 ≤ fB A h0 s0 k := by
  unfold fB; positivity

lemma GB_nonneg (A : ℝ) (h0 : ℤ) (s0 k : ℕ) : 0 ≤ GB A h0 s0 k := by
  unfold GB; split_ifs
  · exact le_rfl
  · exact fB_nonneg _ _ _ _

lemma fB_periodic (A : ℝ) (h0 : ℤ) (s0 : ℕ) (hs0 : 1 ≤ s0) (m r : ℕ) :
    fB A h0 s0 (m * s0 + r) = fB A h0 s0 r := by
  unfold fB
  congr 1
  apply geomMin_congr
  have hs : (s0 : ℝ) ≠ 0 := by
    have : (0 : ℝ) < s0 := by exact_mod_cast hs0
    exact this.ne'
  have : ((m * s0 + r : ℕ) : ℝ) * h0 / s0 = (r : ℝ) * h0 / s0 + ((m * h0 : ℤ) : ℝ) := by
    push_cast; field_simp; ring
  rw [this, dnint_add_int]

lemma GB_periodic (A : ℝ) (h0 : ℤ) (s0 : ℕ) (hs0 : 1 ≤ s0) (m r : ℕ) :
    GB A h0 s0 (m * s0 + r) = GB A h0 s0 r := by
  unfold GB
  rw [fB_periodic A h0 s0 hs0 m r]
  have : s0 ∣ m * s0 + r ↔ s0 ∣ r := Nat.dvd_add_right (dvd_mul_left s0 m)
  simp only [this]

lemma sum_range_GB (A : ℝ) (h0 : ℤ) (s0 : ℕ) (hs0 : 1 ≤ s0) (m : ℕ) :
    ∑ k ∈ range (m * s0), GB A h0 s0 k = m * ∑ r ∈ range s0, GB A h0 s0 r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * s0 = m * s0 + s0 by ring, Finset.sum_range_add, ih]
    rw [Finset.sum_congr rfl (fun r _ => GB_periodic A h0 s0 hs0 m r)]
    push_cast; ring

lemma dnint_ne_zero (s0 : ℕ) (h0 : ℤ) (hcop : IsCoprime h0 (s0 : ℤ)) (r : ℕ) (hr1 : 1 ≤ r)
    (hr2 : r < s0) : Spec.dnint ((r : ℝ) * h0 / s0) ≠ 0 := by
  intro hz
  unfold Spec.dnint at hz
  have hs0 : (0:ℝ) < s0 := by
    have : 0 < s0 := by omega
    exact_mod_cast this
  set n := round ((r : ℝ) * h0 / s0)
  have h1 : (r : ℝ) * h0 / s0 = n := by
    have := abs_eq_zero.mp hz; linarith
  have h2 : ((r : ℤ) * h0 : ℤ) = n * s0 := by
    have : (r : ℝ) * h0 = n * s0 := by rw [div_eq_iff hs0.ne'] at h1; exact h1
    exact_mod_cast this
  have h3 : (s0 : ℤ) ∣ (r : ℤ) * h0 := ⟨n, by rw [h2]; ring⟩
  have h4 : (s0 : ℤ) ∣ (r : ℤ) := hcop.symm.dvd_of_dvd_mul_right h3
  have h5 : s0 ∣ r := Int.natCast_dvd_natCast.mp h4
  have := Nat.le_of_dvd (by omega) h5
  omega

lemma sum_range_GB_le (A : ℝ) (hA : 1 ≤ A) (h0 : ℤ) (s0 : ℕ) (hs0 : 1 ≤ s0)
    (hcop : IsCoprime h0 (s0 : ℤ)) :
    ∑ r ∈ range s0, GB A h0 s0 r ≤ 4 * A ^ 3 * s0 := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have hG0 : GB A h0 s0 0 = 0 := by simp [GB]
  rw [hG0, zero_add]
  rcases Nat.lt_or_ge s0 2 with hlt | hge
  · have : s0 = 1 := by omega
    subst this
    simp only [zero_add, Finset.Ico_self, Finset.sum_empty]
    positivity
  · calc ∑ r ∈ Ico (0+1) s0, GB A h0 s0 r
        = ∑ r ∈ Ico 1 s0, (min A (1 / (2 * Spec.dnint ((r : ℝ) * h0 / s0)))) ^ 4 := by
          refine Finset.sum_congr rfl (fun r hr => ?_)
          rw [Finset.mem_Ico] at hr
          have hnd : ¬ s0 ∣ r := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
          simp only [GB, hnd, if_false, fB, geomMin, dnint_ne_zero s0 h0 hcop r (by omega) hr.2]
      _ ≤ 4 * A ^ 3 * s0 := sawtooth_fourth s0 hge h0 hcop A hA

lemma geom4 (A : ℝ) (hA : 1 ≤ A) (h0 : ℤ) (s0 : ℕ) (hs0 : 1 ≤ s0)
    (hcop : IsCoprime h0 (s0 : ℤ)) (N : ℕ) :
    ∑ k ∈ Icc 1 N, fB A h0 s0 k ≤
      ((N / s0 : ℕ) : ℝ) * A ^ 4 + (((N / s0 : ℕ) : ℝ) + 1) * (4 * A ^ 3 * s0) := by
  have hsplit : ∀ k, fB A h0 s0 k = (if s0 ∣ k then fB A h0 s0 k else 0) + GB A h0 s0 k := by
    intro k; unfold GB; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib]
  gcongr ?_ + ?_
  · rw [← Finset.sum_filter]
    calc ∑ k ∈ (Icc 1 N).filter (fun k => s0 ∣ k), fB A h0 s0 k
        ≤ ∑ k ∈ (Icc 1 N).filter (fun k => s0 ∣ k), A ^ 4 := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          unfold fB
          have h1 := geomMin_nonneg A ((k : ℝ) * h0 / s0) (by linarith)
          have h2 := geomMin_le A ((k : ℝ) * h0 / s0)
          exact pow_le_pow_left₀ h1 h2 4
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : Icc 1 N = Ioc 0 N := by ext; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
          rw [this, Nat.Ioc_filter_dvd_card_eq_div]
  · calc ∑ k ∈ Icc 1 N, GB A h0 s0 k ≤ ∑ k ∈ range ((N / s0 + 1) * s0), GB A h0 s0 k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            simp only [Finset.mem_Icc] at hk
            simp only [Finset.mem_range]
            have h1 := Nat.div_add_mod N s0
            have h2 := Nat.mod_lt N (show s0 > 0 by omega)
            rw [add_mul, one_mul, mul_comm]
            generalize s0 * (N / s0) = q at h1 ⊢
            omega
          · intro i _ _; exact GB_nonneg _ _ _ _
      _ = ((N / s0 + 1 : ℕ) : ℝ) * ∑ r ∈ range s0, GB A h0 s0 r := sum_range_GB A h0 s0 hs0 _
      _ ≤ _ := by
          push_cast
          gcongr
          exact sum_range_GB_le A hA h0 s0 hs0 hcop

lemma tau_mul_le (m n : ℕ) :
    ((m * n).divisors.card : ℝ) ≤ (m.divisors.card : ℝ) * (n.divisors.card : ℝ) := by
  rw [Nat.divisors_mul]; exact_mod_cast Finset.card_mul_le

lemma decomp (g : ℕ) (hg : 1 ≤ g) (N : ℕ) (φ : ℕ → ℝ) (ψ : ℕ → ℕ → ℝ) (hψ : ∀ d k, 0 ≤ ψ d k)
    (hφ : ∀ k ∈ Icc 1 N, ∀ d, d = Nat.gcd g k → ∀ k', k = d * k' → φ k ≤ ψ d k') :
    ∑ k ∈ Icc 1 N, φ k ≤ ∑ d ∈ g.divisors, ∑ k' ∈ Icc 1 (N / d), ψ d k' := by
  calc ∑ k ∈ Icc 1 N, φ k ≤ ∑ k ∈ Icc 1 N, ψ (Nat.gcd g k) (k / Nat.gcd g k) :=
        Finset.sum_le_sum (fun k hk => hφ k hk _ rfl _
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right g k)).symm)
    _ = ∑ d ∈ g.divisors, ∑ k ∈ (Icc 1 N).filter (fun k => Nat.gcd g k = d),
          ψ (Nat.gcd g k) (k / Nat.gcd g k) := by
        refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
        intro k _
        rw [Nat.mem_divisors]; exact ⟨Nat.gcd_dvd_left g k, by omega⟩
    _ ≤ _ := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
        calc ∑ k ∈ (Icc 1 N).filter (fun k => Nat.gcd g k = d), ψ (Nat.gcd g k) (k / Nat.gcd g k)
            = ∑ k ∈ (Icc 1 N).filter (fun k => Nat.gcd g k = d), ψ d (k / d) := by
              refine Finset.sum_congr rfl (fun k hk => ?_)
              rw [(Finset.mem_filter.mp hk).2]
          _ ≤ ∑ k' ∈ Icc 1 (N / d), ψ d k' := by
              refine Sawtooth4Aux.inj_sum_le _ _ (fun k => k / d) ?_ ?_ (ψ d) (hψ d)
              · intro a ha b hb hab
                simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
                have hda : d ∣ a := ha.2 ▸ Nat.gcd_dvd_right g a
                have hdb : d ∣ b := hb.2 ▸ Nat.gcd_dvd_right g b
                simp only at hab
                rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hab]
              · intro k hk
                obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
                rw [Finset.mem_Icc] at hk1 ⊢
                have hdk : d ∣ k := hk2 ▸ Nat.gcd_dvd_right g k
                have := Nat.le_of_dvd (by omega) hdk
                exact ⟨(Nat.le_div_iff_mul_le hdpos).2 (by omega), Nat.div_le_div_right hk1.2⟩

/-- the geometric factor `min(2P/g, 1/(2‖kgh/s‖))` -/
def aF (P : ℝ) (h : ℤ) (s g k : ℕ) : ℝ := geomMin (2 * P / g) ((k : ℝ) * g * h / s)

/-- the right-hand bracket -/
def Bf (K P : ℝ) (s : ℕ) : ℝ :=
  K * P ^ 2 * (s : ℝ) ^ (-(1 / 2 : ℝ)) + K ^ (1 / 2 : ℝ) * P ^ (3 / 2 : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ)
    + K * P ^ (3 / 2 : ℝ)

lemma log_ge_one (x : ℝ) (hx : 2 ≤ x) : 1 ≤ Real.log (2 * x) := by
  have h4 : (4:ℝ) ≤ 2 * x := by linarith
  have h1 : Real.log 4 ≤ Real.log (2 * x) := Real.log_le_log (by norm_num) h4
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_gt_d9
  linarith

lemma rpow_sq (y r : ℝ) (hy : 0 ≤ y) : (y ^ r) ^ 2 = y ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
  congr 1; push_cast; ring

lemma B_nonneg (K P : ℝ) (s : ℕ) (hK : 0 ≤ K) (hP : 0 ≤ P) : 0 ≤ Bf K P s := by
  unfold Bf; positivity

lemma B_sq (K P : ℝ) (s : ℕ) (hK : 0 ≤ K) (hP : 0 ≤ P) (hs : 1 ≤ s) :
    K ^ 2 * P ^ 4 / s + K ^ 2 * P ^ 3 + K * P ^ 3 * s ≤ Bf K P s ^ 2 := by
  have hs0 : (0:ℝ) ≤ s := by positivity
  have e1 : ((s : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / s := by
    rw [rpow_sq _ _ hs0, show 2 * (-(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, one_div]
  have e2 : (K ^ (1 / 2 : ℝ)) ^ 2 = K := by
    rw [rpow_sq _ _ hK, show 2 * (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      pow_one]
  have e2' : ((s : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = s := by
    rw [rpow_sq _ _ hs0, show 2 * (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      pow_one]
  have e3 : (P ^ (3 / 2 : ℝ)) ^ 2 = P ^ 3 := by
    rw [rpow_sq _ _ hP, show 2 * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  unfold Bf
  set t1 := K * P ^ 2 * (s : ℝ) ^ (-(1 / 2 : ℝ))
  set t2 := K ^ (1 / 2 : ℝ) * P ^ (3 / 2 : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ)
  set t3 := K * P ^ (3 / 2 : ℝ)
  have h1 : t1 ^ 2 = K ^ 2 * P ^ 4 / s := by
    simp only [t1]; rw [mul_pow, mul_pow, e1]; ring
  have h2 : t2 ^ 2 = K * P ^ 3 * s := by
    simp only [t2]; rw [mul_pow, mul_pow, e2, e2', e3]
  have h3 : t3 ^ 2 = K ^ 2 * P ^ 3 := by
    simp only [t3]; rw [mul_pow, e3]
  have p1 : 0 ≤ t1 := by positivity
  have p2 : 0 ≤ t2 := by positivity
  have p3 : 0 ≤ t3 := by positivity
  nlinarith [mul_nonneg p1 p2, mul_nonneg p1 p3, mul_nonneg p2 p3]

lemma alg (K P d g s V : ℝ) (hK : 0 < K) (hP : 0 < P) (hd : 1 ≤ d) (hdg : d ≤ g) (hs : 0 < s)
    (hV : V ≤ (K / d) * (d * g / s) * (2 * P / g) ^ 4 + 4 * (K / d) * (2 * P / g) ^ 3
      + 4 * (2 * P / g) ^ 3 * s) :
    d ^ 2 * ((K / d) * V) ≤ 32 * (K ^ 2 * P ^ 4 / s + K ^ 2 * P ^ 3 + K * P ^ 3 * s) / g ^ 2 := by
  have hg : 1 ≤ g := le_trans hd hdg
  have hd0 : 0 < d := by linarith
  have hg0 : 0 < g := by linarith
  have e1 : d ^ 2 * ((K / d) * V) = d * K * V := by field_simp
  have e2 : d * K * ((K / d) * (d * g / s) * (2 * P / g) ^ 4 + 4 * (K / d) * (2 * P / g) ^ 3
      + 4 * (2 * P / g) ^ 3 * s)
      = (16 * (K ^ 2 * P ^ 4 / s) * (d / g) + 32 * (K ^ 2 * P ^ 3) / g
          + 32 * (K * P ^ 3 * s) * (d / g)) / g ^ 2 := by
    field_simp; ring
  rw [e1]
  calc d * K * V ≤ d * K * ((K / d) * (d * g / s) * (2 * P / g) ^ 4 + 4 * (K / d) * (2 * P / g) ^ 3
      + 4 * (2 * P / g) ^ 3 * s) := mul_le_mul_of_nonneg_left hV (by positivity)
    _ = _ := e2
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h1 : d / g ≤ 1 := (div_le_one hg0).2 hdg
      have h2 : 32 * (K ^ 2 * P ^ 3) / g ≤ 32 * (K ^ 2 * P ^ 3) := div_le_self (by positivity) hg
      have t1 : 0 ≤ K ^ 2 * P ^ 4 / s := by positivity
      have t3 : 0 ≤ K * P ^ 3 * s := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 t1, mul_le_mul_of_nonneg_left h1 t3]

lemma tau6_bound (C6 : ℝ) (hC6 : 0 < C6) (htau : ∀ X : ℝ, 1 ≤ X →
      (∑ k ∈ Finset.Icc 1 ⌊X⌋₊, ((k.divisors.card : ℝ)) ^ 6) ≤ C6 * X * (1 + Real.log X) ^ 63)
    (x K : ℝ) (hx : 2 ≤ x) (hK : 1 ≤ K) (hKx : K ≤ 8 * x) (d : ℕ) (hd : 1 ≤ d) :
    ∑ k ∈ Icc 1 (⌊K⌋₊ / d), ((k.divisors.card : ℝ)) ^ 6
      ≤ C6 * (K / d) * (3 * Real.log (2 * x)) ^ 63 := by
  set Nd := ⌊K⌋₊ / d
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hNdK : (Nd : ℝ) ≤ K / d := by
    calc (Nd : ℝ) ≤ (⌊K⌋₊ : ℝ) / d := Nat.cast_div_le
      _ ≤ K / d := by gcongr; exact Nat.floor_le (by linarith)
  have hL1 := log_ge_one x hx
  have hL0 : 0 ≤ 3 * Real.log (2 * x) := by linarith
  rcases Nat.eq_zero_or_pos Nd with h0 | hpos
  · rw [h0, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
    exact mul_nonneg (mul_nonneg hC6.le (div_nonneg (by linarith) (by linarith))) (pow_nonneg hL0 63)
  · have hX : (1:ℝ) ≤ Nd := by exact_mod_cast hpos
    have := htau Nd hX
    rw [Nat.floor_natCast] at this
    refine this.trans ?_
    have hlog : 1 + Real.log Nd ≤ 3 * Real.log (2 * x) := by
      have h1 : Real.log Nd ≤ Real.log (8 * x) := Real.log_le_log (by linarith) (by
          have : K / d ≤ K := div_le_self (by linarith) hdR
          linarith)
      have h2 : Real.log (8 * x) = Real.log 4 + Real.log (2 * x) := by
        rw [show 8 * x = 4 * (2 * x) by ring, Real.log_mul (by norm_num) (by linarith)]
      have h3 : Real.log 4 ≤ Real.log (2 * x) := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hlog0 : 0 ≤ 1 + Real.log Nd := by have := Real.log_nonneg hX; linarith
    gcongr

lemma key_gd (C6 : ℝ) (hC6 : 0 < C6) (htau : ∀ X : ℝ, 1 ≤ X →
      (∑ k ∈ Finset.Icc 1 ⌊X⌋₊, ((k.divisors.card : ℝ)) ^ 6) ≤ C6 * X * (1 + Real.log X) ^ 63)
    (x P K : ℝ) (s : ℕ) (h : ℤ) (hx : 2 ≤ x) (hP : 1 ≤ P)
    (hK : 1 ≤ K) (hKx : K ≤ 8 * x) (hs : 1 ≤ s) (hcop : IsCoprime h (s : ℤ)) (g : ℕ) (hg1 : 1 ≤ g)
    (hg2 : (g : ℝ) ≤ 2 * P) (d : ℕ) (hd : d ∈ g.divisors) :
    ((d : ℝ) * ∑ k' ∈ Icc 1 (⌊K⌋₊ / d), ((k'.divisors.card : ℝ)) ^ 3 * aF P h s g (d * k') ^ 2) ^ 2
      ≤ 32 * C6 * 3 ^ 63 * Real.log (2 * x) ^ 63 * Bf K P s ^ 2 / (g : ℝ) ^ 2 := by
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  have hdg : d ≤ g := Nat.divisor_le hd
  set L := Real.log (2 * x) with hL
  have hL1 : 1 ≤ L := log_ge_one x hx
  set Nd := ⌊K⌋₊ / d with hNd
  have hg0 : (0:ℝ) < g := by exact_mod_cast hg1
  have hd0 : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hdgR : (d : ℝ) ≤ g := by exact_mod_cast hdg
  have hA1 : 1 ≤ 2 * P / g := by rw [le_div_iff₀ hg0]; linarith
  -- reduction of `d g h / s`
  have hm0 : 0 < d * g := Nat.mul_pos hd1 hg1
  have hc0 : 0 < Nat.gcd s (d * g) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hcs : Nat.gcd s (d * g) ∣ s := Nat.gcd_dvd_left s (d * g)
  have hcm : Nat.gcd s (d * g) ∣ d * g := Nat.gcd_dvd_right s (d * g)
  have hs01 : 1 ≤ s / Nat.gcd s (d * g) := Nat.div_pos (Nat.le_of_dvd (by omega) hcs) hc0
  have hcop0 : IsCoprime (((d * g / Nat.gcd s (d * g) : ℕ) : ℤ) * h)
      ((s / Nat.gcd s (d * g) : ℕ) : ℤ) := by
    apply IsCoprime.mul_left
    · rw [Nat.isCoprime_iff_coprime]
      exact (Nat.coprime_div_gcd_div_gcd hc0).symm
    · exact hcop.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd hcs))
  set c := Nat.gcd s (d * g) with hc
  set s0 := s / c with hs0
  set h0 : ℤ := ((d * g / c : ℕ) : ℤ) * h with hh0
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hs0R : (s0 : ℝ) = s / c := by rw [hs0, Nat.cast_div hcs hcR]
  have hmcR : ((d * g / c : ℕ) : ℝ) = (d * g : ℕ) / c := Nat.cast_div hcm hcR
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hs0pos : (0:ℝ) < s0 := by exact_mod_cast hs01
  have harg : ∀ k' : ℕ, ((d * k' : ℕ) : ℝ) * g * h / s = (k' : ℝ) * h0 / s0 := by
    intro k'
    rw [hs0R, hh0, Int.cast_mul, Int.cast_natCast, hmcR]; push_cast
    first
      | (field_simp; done)
      | (field_simp; ring)
  have hU : ∑ k' ∈ Icc 1 Nd, ((k'.divisors.card : ℝ)) ^ 3 * aF P h s g (d * k') ^ 2 =
      ∑ k' ∈ Icc 1 Nd, ((k'.divisors.card : ℝ)) ^ 3 * geomMin (2 * P / g) ((k' : ℝ) * h0 / s0) ^ 2 := by
    refine sum_congr rfl (fun k' _ => ?_)
    simp only [aF]; rw [harg k']
  rw [hU]
  set V := ∑ k' ∈ Icc 1 Nd, fB (2 * P / g) h0 s0 k' with hVdef
  have hCS : (∑ k' ∈ Icc 1 Nd, ((k'.divisors.card : ℝ)) ^ 3 * geomMin (2 * P / g) ((k' : ℝ) * h0 / s0) ^ 2) ^ 2 ≤
      (∑ k' ∈ Icc 1 Nd, ((k'.divisors.card : ℝ)) ^ 6) * V := by
    calc _ ≤ (∑ k' ∈ Icc 1 Nd, (((k'.divisors.card : ℝ)) ^ 3) ^ 2) *
            ∑ k' ∈ Icc 1 Nd, (geomMin (2 * P / g) ((k' : ℝ) * h0 / s0) ^ 2) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = _ := by
          congr 1
          · exact sum_congr rfl (fun _ _ => by ring)
          · exact sum_congr rfl (fun _ _ => by unfold fB; ring)
  have hV0 : 0 ≤ V := sum_nonneg (fun _ _ => fB_nonneg _ _ _ _)
  have hVg := geom4 (2 * P / g) hA1 h0 s0 hs01 hcop0 Nd
  have hT6 := tau6_bound C6 hC6 htau x K hx hK hKx d hd1
  -- V in the form used by `alg`
  set q := Nd / s0 with hq
  have hqs0 : ((q : ℕ) : ℝ) * s0 ≤ K / d := by
    have h1 : q * s0 ≤ Nd := Nat.div_mul_le_self Nd s0
    have h2 : ((q * s0 : ℕ) : ℝ) ≤ Nd := by exact_mod_cast h1
    have h3 : (Nd : ℝ) ≤ (⌊K⌋₊ : ℝ) / d := Nat.cast_div_le
    have h4 : (⌊K⌋₊ : ℝ) / d ≤ K / d := by gcongr; exact Nat.floor_le (by linarith)
    push_cast at h2
    linarith
  have hss0 : (s : ℝ) ≤ s0 * (d * g) := by
    have h1 : s0 * c = s := Nat.div_mul_cancel hcs
    have h2 : c ≤ d * g := Nat.le_of_dvd hm0 hcm
    have h3 : s ≤ s0 * (d * g) := by
      calc s = s0 * c := h1.symm
        _ ≤ s0 * (d * g) := Nat.mul_le_mul_left _ h2
    exact_mod_cast h3
  have hs0s : (s0 : ℝ) ≤ s := by exact_mod_cast Nat.div_le_self s c
  have hq0 : (0:ℝ) ≤ q := by positivity
  have hqb : (q : ℝ) ≤ (K / d) * (d * g / s) := by
    have : (q : ℝ) * s ≤ (K / d) * (d * g) := by
      calc (q : ℝ) * s ≤ q * (s0 * (d * g)) := mul_le_mul_of_nonneg_left hss0 hq0
        _ = (q * s0) * (d * g) := by ring
        _ ≤ (K / d) * (d * g) := mul_le_mul_of_nonneg_right hqs0 (by positivity)
    rw [← mul_div_assoc, le_div_iff₀ hsR]; exact this
  have hVb : V ≤ (K / d) * (d * g / s) * (2 * P / g) ^ 4 + 4 * (K / d) * (2 * P / g) ^ 3
      + 4 * (2 * P / g) ^ 3 * s := by
    have hA0 : (0:ℝ) ≤ 2 * P / g := by linarith
    have e : (q : ℝ) * (2 * P / g) ^ 4 + ((q : ℝ) + 1) * (4 * (2 * P / g) ^ 3 * s0)
        = q * (2 * P / g) ^ 4 + 4 * (2 * P / g) ^ 3 * (q * s0) + 4 * (2 * P / g) ^ 3 * s0 := by ring
    have i1 : (q : ℝ) * (2 * P / g) ^ 4 ≤ (K / d) * (d * g / s) * (2 * P / g) ^ 4 :=
      mul_le_mul_of_nonneg_right hqb (by positivity)
    have i2 : 4 * (2 * P / g) ^ 3 * ((q : ℝ) * s0) ≤ 4 * (2 * P / g) ^ 3 * (K / d) :=
      mul_le_mul_of_nonneg_left hqs0 (by positivity)
    have i3 : 4 * (2 * P / g) ^ 3 * (s0 : ℝ) ≤ 4 * (2 * P / g) ^ 3 * s :=
      mul_le_mul_of_nonneg_left hs0s (by positivity)
    have := hVg
    rw [e] at this
    linarith
  have halg := alg K P d g s V (by linarith) (by linarith) hd0 hdgR hsR hVb
  have hW := B_sq K P s (by linarith) (by linarith) hs
  have hpos : 0 ≤ C6 * (3 * L) ^ 63 := mul_nonneg hC6.le (pow_nonneg (by linarith) 63)
  have hT60 : 0 ≤ ∑ k' ∈ Icc 1 Nd, ((k'.divisors.card : ℝ)) ^ 6 := sum_nonneg (fun _ _ => by positivity)
  rw [mul_pow]
  calc (d : ℝ) ^ 2 * (∑ k' ∈ Icc 1 Nd, ((k'.divisors.card : ℝ)) ^ 3 *
          geomMin (2 * P / g) ((k' : ℝ) * h0 / s0) ^ 2) ^ 2
      ≤ (d : ℝ) ^ 2 * ((∑ k' ∈ Icc 1 Nd, ((k'.divisors.card : ℝ)) ^ 6) * V) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
    _ ≤ (d : ℝ) ^ 2 * ((C6 * (K / d) * (3 * L) ^ 63) * V) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT6 hV0) (by positivity)
    _ = C6 * (3 * L) ^ 63 * ((d : ℝ) ^ 2 * ((K / d) * V)) := by ring
    _ ≤ C6 * (3 * L) ^ 63 * (32 * (K ^ 2 * P ^ 4 / s + K ^ 2 * P ^ 3 + K * P ^ 3 * s) / g ^ 2) :=
        mul_le_mul_of_nonneg_left halg hpos
    _ ≤ C6 * (3 * L) ^ 63 * (32 * Bf K P s ^ 2 / g ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hpos
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
    _ = _ := by rw [mul_pow]; ring

lemma perk (x P Q' : ℝ) (hx : 2 ≤ x) (hP : 1 ≤ P) (hQ : 1 ≤ Q') (hPx : P ≤ x) (s : ℕ) (hs : 1 ≤ s)
    (h : ℤ)
    (hgh : ∀ (k : ℕ), 1 ≤ k → ∀ (Y : ℝ), 1 ≤ Y →
      (∑ g ∈ Finset.Icc 1 ⌊Y⌋₊, (Nat.gcd g k : ℝ) / g) ≤ (k.divisors.card : ℝ) * (1 + Real.log Y))
    (k : ℕ) (hk : 1 ≤ k) :
    ‖fejerInner P Q' h s k‖ ^ 2 ≤ 32 * Q' ^ 2 * Real.log (2 * x) *
      ((k.divisors.card : ℝ) ^ 3 *
        ∑ g ∈ Icc 1 ⌊min (2 * P) (2 * Q')⌋₊, (Nat.gcd g k : ℝ) / g * aF P h s g k ^ 2) := by
  have hb := step4_bound P Q' hP hQ k hk h s hs
  have hF : fejerInner P Q' h s k = ∑ p ∈ Spec.dyadic P, Spec.e ((k : ℝ) * p * h / s) *
        ∑ q ∈ (Spec.dyadic Q').filter (fun q : ℕ => Nat.Coprime q p), ramanujan q k := by
    simp only [fejerInner, Int.cast_natCast]
  set Y := min (2 * P) (2 * Q') with hY
  have hY1 : 1 ≤ Y := by rw [hY]; exact le_min (by linarith) (by linarith)
  set t : ℝ := (k.divisors.card : ℝ) with ht
  have ht0 : 0 ≤ t := by positivity
  set S1 := ∑ g ∈ Icc 1 ⌊Y⌋₊, (Nat.gcd g k : ℝ) / g * aF P h s g k with hS1
  set S2 := ∑ g ∈ Icc 1 ⌊Y⌋₊, (Nat.gcd g k : ℝ) / g with hS2
  set S3 := ∑ g ∈ Icc 1 ⌊Y⌋₊, (Nat.gcd g k : ℝ) / g * aF P h s g k ^ 2 with hS3
  have hb' : ‖fejerInner P Q' h s k‖ ≤ 4 * Q' * t * S1 := by rw [hF]; exact hb
  have hw : ∀ g ∈ Icc 1 ⌊Y⌋₊, 0 ≤ (Nat.gcd g k : ℝ) / g := fun g _ => by positivity
  have ha : ∀ g, 0 ≤ aF P h s g k := fun g => geomMin_nonneg _ _ (by positivity)
  have hS10 : 0 ≤ S1 := sum_nonneg (fun g hg => mul_nonneg (hw g hg) (ha g))
  have hS30 : 0 ≤ S3 := sum_nonneg (fun g hg => mul_nonneg (hw g hg) (sq_nonneg _))
  have hCS : S1 ^ 2 ≤ S2 * S3 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ hw
      (fun g hg => mul_nonneg (hw g hg) (sq_nonneg _)) (fun g _ => le_of_eq (by ring))
  have hS2b : S2 ≤ t * (1 + Real.log Y) := hgh k hk Y hY1
  have hL1 := log_ge_one x hx
  have hlogY : 1 + Real.log Y ≤ 2 * Real.log (2 * x) := by
    have : Real.log Y ≤ Real.log (2 * x) :=
      Real.log_le_log (by linarith) (le_trans (min_le_left _ _) (by linarith))
    linarith
  have hS2' : S2 ≤ t * (2 * Real.log (2 * x)) :=
    hS2b.trans (mul_le_mul_of_nonneg_left hlogY ht0)
  have hn0 : 0 ≤ ‖fejerInner P Q' h s k‖ := norm_nonneg _
  calc ‖fejerInner P Q' h s k‖ ^ 2 ≤ (4 * Q' * t * S1) ^ 2 := pow_le_pow_left₀ hn0 hb' 2
    _ = 16 * Q' ^ 2 * t ^ 2 * S1 ^ 2 := by ring
    _ ≤ 16 * Q' ^ 2 * t ^ 2 * (S2 * S3) := mul_le_mul_of_nonneg_left hCS (by positivity)
    _ ≤ 16 * Q' ^ 2 * t ^ 2 * ((t * (2 * Real.log (2 * x))) * S3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS2' hS30) (by positivity)
    _ = _ := by ring

theorem main_aux (C6 : ℝ) (hC6 : 0 < C6) (htau : ∀ X : ℝ, 1 ≤ X →
      (∑ k ∈ Finset.Icc 1 ⌊X⌋₊, ((k.divisors.card : ℝ)) ^ 6) ≤ C6 * X * (1 + Real.log X) ^ 63)
    (hgh : ∀ (k : ℕ), 1 ≤ k → ∀ (Y : ℝ), 1 ≤ Y →
      (∑ g ∈ Finset.Icc 1 ⌊Y⌋₊, (Nat.gcd g k : ℝ) / g) ≤ (k.divisors.card : ℝ) * (1 + Real.log Y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x P Q' K : ℝ) (s : ℕ) (h : ℤ), 2 ≤ x → 1 ≤ P →
    1 ≤ Q' → 1 ≤ K → P ≤ x → Q' ≤ x → K ≤ 8 * x → 1 ≤ s → IsCoprime h (s : ℤ) →
    (∑ k ∈ Finset.Icc 1 ⌊K⌋₊, ‖fejerInner P Q' h s k‖ ^ 2)
      ≤ C * Q' ^ 2 * (Real.log (2 * x)) ^ (65 / 2 : ℝ) * Bf K P s := by
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ,
      S = ∑' g : ℕ, (∑ d ∈ g.divisors, ((d.divisors.card : ℝ)) ^ 3) / (g : ℝ) ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hSdef]
    exact tsum_nonneg (fun g => div_nonneg (sum_nonneg (fun d _ => pow_nonneg (Nat.cast_nonneg _) 3))
      (sq_nonneg _))
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = 32 * C6 * 3 ^ 63 := ⟨_, rfl⟩
  have hc0p : 0 < c0 := by rw [hc0]; positivity
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = c0 + 1 := ⟨_, rfl⟩
  have hc1p : 1 ≤ c1 := by linarith
  refine ⟨32 * c1 * (S + 1), mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith), ?_⟩
  intro x P Q' K s h hx hP hQ hK hPx hQx hKx hs hcop
  set L := Real.log (2 * x) with hL
  have hL1 : 1 ≤ L := log_ge_one x hx
  have hL0 : 0 < L := by linarith
  set N := ⌊K⌋₊ with hN
  set G := ⌊min (2 * P) (2 * Q')⌋₊ with hG
  set B := Bf K P s with hB
  have hB0 : 0 ≤ B := B_nonneg K P s (by linarith) (by linarith)
  have hLr0 : 0 ≤ L ^ (63 / 2 : ℝ) := Real.rpow_nonneg hL0.le _
  have hLsq : (L ^ (63 / 2 : ℝ)) ^ 2 = L ^ 63 := by
    rw [rpow_sq _ _ hL0.le, show 2 * (63 / 2 : ℝ) = ((63 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  -- per k
  have h1 : ∀ k ∈ Icc 1 N, ‖fejerInner P Q' h s k‖ ^ 2 ≤ 32 * Q' ^ 2 * L *
      ((k.divisors.card : ℝ) ^ 3 * ∑ g ∈ Icc 1 G, (Nat.gcd g k : ℝ) / g * aF P h s g k ^ 2) := by
    intro k hk
    exact perk x P Q' hx hP hQ hPx s hs h hgh k (Finset.mem_Icc.mp hk).1
  -- per g
  have h2 : ∀ g ∈ Icc 1 G, ∑ k ∈ Icc 1 N, (Nat.gcd g k : ℝ) * (k.divisors.card : ℝ) ^ 3 *
        aF P h s g k ^ 2
      ≤ c1 * L ^ (63 / 2 : ℝ) * B / g * ∑ d ∈ g.divisors, ((d.divisors.card : ℝ)) ^ 3 := by
    intro g hg
    have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
    have hg0 : (0:ℝ) < g := by exact_mod_cast hg1
    have hg2 : (g : ℝ) ≤ 2 * P := by
      have h1 : (g : ℝ) ≤ G := by exact_mod_cast (Finset.mem_Icc.mp hg).2
      have h2 : (G : ℝ) ≤ min (2 * P) (2 * Q') :=
        Nat.floor_le (le_min (by linarith) (by linarith))
      linarith [min_le_left (2 * P) (2 * Q')]
    calc ∑ k ∈ Icc 1 N, (Nat.gcd g k : ℝ) * (k.divisors.card : ℝ) ^ 3 * aF P h s g k ^ 2
        ≤ ∑ d ∈ g.divisors, ∑ k' ∈ Icc 1 (N / d), ((d.divisors.card : ℝ)) ^ 3 *
            ((d : ℝ) * ((k'.divisors.card : ℝ) ^ 3 * aF P h s g (d * k') ^ 2)) := by
          apply decomp g hg1 N _ _ (fun d k' => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (sq_nonneg _))))
          intro k _ d hd k' hk'
          subst hk'
          rw [← hd]
          have ht := tau_mul_le d k'
          have ht3 : ((d * k').divisors.card : ℝ) ^ 3 ≤
              ((d.divisors.card : ℝ) * (k'.divisors.card : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) ht 3
          have : 0 ≤ (d : ℝ) * aF P h s g (d * k') ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
          calc (d : ℝ) * ((d * k').divisors.card : ℝ) ^ 3 * aF P h s g (d * k') ^ 2
              = ((d * k').divisors.card : ℝ) ^ 3 * ((d : ℝ) * aF P h s g (d * k') ^ 2) := by ring
            _ ≤ ((d.divisors.card : ℝ) * (k'.divisors.card : ℝ)) ^ 3 *
                ((d : ℝ) * aF P h s g (d * k') ^ 2) := mul_le_mul_of_nonneg_right ht3 this
            _ = _ := by ring
      _ = ∑ d ∈ g.divisors, ((d.divisors.card : ℝ)) ^ 3 *
            ((d : ℝ) * ∑ k' ∈ Icc 1 (N / d), (k'.divisors.card : ℝ) ^ 3 * aF P h s g (d * k') ^ 2) := by
          refine sum_congr rfl (fun d _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ ∑ d ∈ g.divisors, ((d.divisors.card : ℝ)) ^ 3 * (c1 * L ^ (63 / 2 : ℝ) * B / g) := by
          refine sum_le_sum (fun d hd => ?_)
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) 3)
          have hk := key_gd C6 hC6 htau x P K s h hx hP hK hKx hs hcop g hg1 hg2 d hd
          rw [← hc0] at hk
          have hU0 : 0 ≤ (d : ℝ) * ∑ k' ∈ Icc 1 (N / d), (k'.divisors.card : ℝ) ^ 3 *
              aF P h s g (d * k') ^ 2 := by
            apply mul_nonneg (Nat.cast_nonneg _)
            exact sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (sq_nonneg _))
          have hR0 : 0 ≤ c1 * L ^ (63 / 2 : ℝ) * B / g := div_nonneg (mul_nonneg (mul_nonneg (by linarith) hLr0) hB0) (Nat.cast_nonneg _)
          rw [← pow_le_pow_iff_left₀ hU0 hR0 (two_ne_zero)]
          refine hk.trans ?_
          rw [div_pow, mul_pow, mul_pow, hLsq]
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          have hc : c0 ≤ c1 ^ 2 := by
            have := le_self_pow₀ hc1p (two_ne_zero)
            linarith
          have : 0 ≤ L ^ 63 * B ^ 2 := mul_nonneg (pow_nonneg hL0.le _) (sq_nonneg _)
          calc _ = c0 * (L ^ 63 * B ^ 2) := by ring
            _ ≤ c1 ^ 2 * (L ^ 63 * B ^ 2) := mul_le_mul_of_nonneg_right hc this
            _ = _ := by ring
      _ = c1 * L ^ (63 / 2 : ℝ) * B / g * ∑ d ∈ g.divisors, ((d.divisors.card : ℝ)) ^ 3 := by
          rw [Finset.mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  have h3 : ∑ g ∈ Icc 1 G, (∑ d ∈ g.divisors, ((d.divisors.card : ℝ)) ^ 3) / (g : ℝ) ^ 2 ≤ S :=
    hSdef ▸ Summable.sum_le_tsum _ (fun g _ => div_nonneg
      (sum_nonneg (fun d _ => pow_nonneg (Nat.cast_nonneg _) 3)) (sq_nonneg _)) gseries_summable
  have hfin : L ^ (65 / 2 : ℝ) = L * L ^ (63 / 2 : ℝ) := by
    rw [show (65 / 2 : ℝ) = 1 + 63 / 2 by norm_num, Real.rpow_add hL0, Real.rpow_one]
  calc ∑ k ∈ Icc 1 N, ‖fejerInner P Q' h s k‖ ^ 2
      ≤ ∑ k ∈ Icc 1 N, 32 * Q' ^ 2 * L * ((k.divisors.card : ℝ) ^ 3 *
          ∑ g ∈ Icc 1 G, (Nat.gcd g k : ℝ) / g * aF P h s g k ^ 2) := sum_le_sum h1
    _ = 32 * Q' ^ 2 * L * ∑ g ∈ Icc 1 G, (1 / (g : ℝ)) *
          ∑ k ∈ Icc 1 N, (Nat.gcd g k : ℝ) * (k.divisors.card : ℝ) ^ 3 * aF P h s g k ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl (fun g _ => sum_congr rfl (fun k _ => by ring))
    _ ≤ 32 * Q' ^ 2 * L * ∑ g ∈ Icc 1 G, (1 / (g : ℝ)) *
          (c1 * L ^ (63 / 2 : ℝ) * B / g * ∑ d ∈ g.divisors, ((d.divisors.card : ℝ)) ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hL0.le)
        exact sum_le_sum (fun g hg => mul_le_mul_of_nonneg_left (h2 g hg) (one_div_nonneg.mpr (Nat.cast_nonneg _)))
    _ = 32 * Q' ^ 2 * L * (c1 * L ^ (63 / 2 : ℝ) * B) *
          ∑ g ∈ Icc 1 G, (∑ d ∈ g.divisors, ((d.divisors.card : ℝ)) ^ 3) / (g : ℝ) ^ 2 := by
        rw [mul_assoc (32 * Q' ^ 2 * L)]
        congr 1
        rw [Finset.mul_sum (s := Icc 1 G)]
        exact sum_congr rfl (fun g _ => by ring)
    _ ≤ 32 * Q' ^ 2 * L * (c1 * L ^ (63 / 2 : ℝ) * B) * (S + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hL0.le) (mul_nonneg (mul_nonneg (by linarith) hLr0) hB0))
    _ = 32 * c1 * (S + 1) * Q' ^ 2 * L ^ (65 / 2 : ℝ) * B := by rw [hfin]; ring

end Step4SquareAux

theorem step4_square : ∃ C : ℝ, 0 < C ∧ ∀ (x P Q' K : ℝ) (s : ℕ) (h : ℤ), 2 ≤ x → 1 ≤ P →
    1 ≤ Q' → 1 ≤ K → P ≤ x → Q' ≤ x → K ≤ 8 * x → 1 ≤ s → IsCoprime h (s : ℤ) →
    (∑ k ∈ Finset.Icc 1 ⌊K⌋₊, ‖fejerInner P Q' h s k‖ ^ 2)
      ≤ C * Q' ^ 2 * (Real.log (2 * x)) ^ (65 / 2 : ℝ) *
          (K * P ^ 2 * (s : ℝ) ^ (-(1 / 2 : ℝ)) + K ^ (1 / 2 : ℝ) * P ^ (3 / 2 : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ)
            + K * P ^ (3 / 2 : ℝ)) := by
  obtain ⟨C6, hC6, htau⟩ := tau6_mean
  obtain ⟨C, hC, hmain⟩ := Step4SquareAux.main_aux C6 hC6 htau gcd_harmonic
  refine ⟨C, hC, ?_⟩
  intro x P Q' K s h hx hP hQ hK hPx hQx hKx hs hcop
  exact hmain x P Q' K s h hx hP hQ hK hPx hQx hKx hs hcop

end DigitSums.H1
