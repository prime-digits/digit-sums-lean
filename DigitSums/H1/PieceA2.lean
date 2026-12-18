import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.MuLambdaDefs
import DigitSums.H1.TypeIIAssembly

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace PieceA2Aux

open Classical

/-! ### The smooth part `s_Y(n)` -/

lemma sp_eq (Y : ℝ) (n : ℕ) :
    smoothPart Y n = (n.factorization.filter (fun p : ℕ => (p : ℝ) < Y)).prod (· ^ ·) := by
  unfold smoothPart
  rw [Finsupp.prod, Finsupp.support_filter, Nat.support_factorization]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Finset.mem_filter] at hp
  rw [Finsupp.filter_apply, if_pos hp.2]

lemma sp_fact (Y : ℝ) (n : ℕ) :
    (smoothPart Y n).factorization = n.factorization.filter (fun p : ℕ => (p : ℝ) < Y) := by
  rw [sp_eq]
  apply Nat.factorization_prod_pow_eq_self
  intro p hp
  rw [Finsupp.support_filter, Finset.mem_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors hp.1

lemma sp_ne_zero (Y : ℝ) (n : ℕ) : smoothPart Y n ≠ 0 := by
  unfold smoothPart
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  rw [Finset.mem_filter] at hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp.1).ne_zero

lemma sp_dvd (Y : ℝ) {n : ℕ} (hn : n ≠ 0) : smoothPart Y n ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (sp_ne_zero Y n) hn, sp_fact]
  intro p
  rw [Finsupp.filter_apply]
  split_ifs <;> simp

lemma sp_idem (Y : ℝ) (n : ℕ) : smoothPart Y (smoothPart Y n) = smoothPart Y n := by
  apply Nat.eq_of_factorization_eq (sp_ne_zero _ _) (sp_ne_zero _ _)
  intro p
  rw [sp_fact, sp_fact, Finsupp.filter_apply, Finsupp.filter_apply]
  split_ifs <;> rfl

lemma sp_prime_lt (Y : ℝ) {p ℓ : ℕ} (hsp : smoothPart Y p = p) (hp : p ≠ 0)
    (hℓ : ℓ.Prime) (hd : ℓ ∣ p) : (ℓ : ℝ) < Y := by
  have h1 := hℓ.factorization_pos_of_dvd hp hd
  rw [← hsp, sp_fact, Finsupp.filter_apply] at h1
  by_contra hc
  rw [if_neg hc] at h1
  exact lt_irrefl _ h1

lemma sp_coprime (Y : ℝ) {p m : ℕ} (hsp : smoothPart Y p = p) (hp : p ≠ 0)
    (hm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → Y ≤ ℓ) : Nat.Coprime p m := by
  apply Nat.coprime_of_dvd
  intro k hk hkp hkm
  have := sp_prime_lt Y hsp hp hk hkp
  have := hm k hk hkm
  linarith

lemma sp_unique (Y : ℝ) {p m : ℕ} (hsp : smoothPart Y p = p) (hp : p ≠ 0) (hm0 : m ≠ 0)
    (hm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → Y ≤ ℓ) : smoothPart Y (p * m) = p := by
  apply Nat.eq_of_factorization_eq (sp_ne_zero _ _) hp
  intro ℓ
  rw [sp_fact, Finsupp.filter_apply, Nat.factorization_mul hp hm0, Finsupp.add_apply]
  have hpf : p.factorization ℓ = if (ℓ : ℝ) < Y then p.factorization ℓ else 0 := by
    conv_lhs => rw [← hsp]
    rw [sp_fact, Finsupp.filter_apply]
  split_ifs with h
  · have : m.factorization ℓ = 0 := by
      by_cases hl : ℓ.Prime
      · by_cases hdm : ℓ ∣ m
        · have := hm ℓ hl hdm; linarith
        · exact Nat.factorization_eq_zero_of_not_dvd hdm
      · exact Nat.factorization_eq_zero_of_not_prime m hl
    omega
  · rw [if_neg h] at hpf
    omega

/-! ### The bilinear decomposition of `f · 1_{A2}` -/

def alphaJ (f : ArithmeticFunction ℂ) (Y0 Pmax : ℝ) (j p : ℕ) : ℂ :=
  if smoothPart Y0 p = p ∧ Y0 ≤ p ∧ (p : ℝ) ≤ Pmax ∧ Nat.log 2 (p - 1) = j then f p else 0

def betaM (f : ArithmeticFunction ℂ) (Pmax M : ℝ) (m : ℕ) : ℂ :=
  if roughGt Pmax m ∧ M < m ∧ (m : ℝ) ≤ 2 * M then f m else 0

def Mof (x : ℝ) (j i : ℕ) : ℝ := x * 2 ^ i / 2 ^ (j + 1)

def Aof (f : ArithmeticFunction ℂ) (Y0 Pmax : ℝ) (p : ℕ) : ℂ :=
  if smoothPart Y0 p = p ∧ Y0 ≤ p ∧ (p : ℝ) ≤ Pmax then f p else 0

def Bof (f : ArithmeticFunction ℂ) (Pmax : ℝ) (m : ℕ) : ℂ :=
  if roughGt Pmax m then f m else 0

lemma rough_ge {Y0 Pmax : ℝ} (h : Y0 ≤ Pmax) {m : ℕ} (hm : roughGt Pmax m) :
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → Y0 ≤ ℓ := fun ℓ hℓ hd => by
  have := hm ℓ hℓ hd; linarith

lemma log_bounds {p : ℕ} (hp : 2 ≤ p) :
    (2 : ℝ) ^ (Nat.log 2 (p - 1)) < p ∧ (p : ℝ) ≤ 2 ^ (Nat.log 2 (p - 1) + 1) := by
  have h1 := Nat.pow_log_le_self 2 (show p - 1 ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) (p - 1)
  constructor
  · exact_mod_cast (show 2 ^ (Nat.log 2 (p - 1)) < p by omega)
  · exact_mod_cast (show p ≤ 2 ^ (Nat.log 2 (p - 1) + 1) by
      rw [Nat.succ_eq_add_one] at h2; omega)

lemma step1 (f : ArithmeticFunction ℂ) (x Y0 Pmax : ℝ) (hY : 1 < Y0) (J : ℕ)
    (hJ : ∀ p : ℕ, (p : ℝ) ≤ Pmax → Nat.log 2 (p - 1) < J) (n p : ℕ) (hpn : p ∣ n)
    (hx1 : x < n) (hx2 : (n : ℝ) ≤ 2 * x) :
    ∑ j ∈ range J, ∑ i ∈ range 2, alphaJ f Y0 Pmax j p * betaM f Pmax (Mof x j i) (n / p)
      = Aof f Y0 Pmax p * Bof f Pmax (n / p) := by
  by_cases hc : smoothPart Y0 p = p ∧ Y0 ≤ p ∧ (p : ℝ) ≤ Pmax
  · have hp2 : 2 ≤ p := by
      have : (1 : ℝ) < p := lt_of_lt_of_le hY hc.2.1
      exact_mod_cast this
    set j0 := Nat.log 2 (p - 1) with hj0
    rw [Finset.sum_eq_single j0]
    · obtain ⟨hb1, hb2⟩ := log_bounds hp2
      rw [← hj0] at hb1 hb2
      have hA : alphaJ f Y0 Pmax j0 p = f p := by
        unfold alphaJ; rw [if_pos ⟨hc.1, hc.2.1, hc.2.2, hj0.symm⟩]
      have hAo : Aof f Y0 Pmax p = f p := by unfold Aof; rw [if_pos hc]
      rw [hA, hAo, ← Finset.mul_sum]
      congr 1
      set m := n / p with hm
      have hnm : (p : ℝ) * m = n := by
        have : p * m = n := Nat.mul_div_cancel' hpn
        exact_mod_cast this
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hpos : (0 : ℝ) < 2 ^ j0 := by positivity
      have hlow : x < m * 2 ^ (j0 + 1) := by
        have := mul_le_mul_of_nonneg_right hb2 hm0
        linarith
      have hup : (m : ℝ) * 2 ^ j0 ≤ 2 * x := by
        have := mul_le_mul_of_nonneg_left hb1.le hm0
        linarith
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have e0 : Mof x j0 0 = x / (2 * 2 ^ j0) := by unfold Mof; rw [pow_succ]; ring
      have e1 : Mof x j0 1 = x / 2 ^ j0 := by unfold Mof; rw [pow_succ]; field_simp; ring
      have heq : x / 2 ^ j0 = 2 * (x / (2 * 2 ^ j0)) := by field_simp
      have hl0 : x / (2 * 2 ^ j0) < m := by
        rw [div_lt_iff₀ (by positivity)]; rw [pow_succ] at hlow; linarith
      have hu1 : (m : ℝ) ≤ 2 * (x / 2 ^ j0) := by
        rw [mul_div_assoc', le_div_iff₀ hpos]; linarith
      rw [e0, e1]
      unfold betaM Bof
      by_cases hr : roughGt Pmax m
      · rw [if_pos hr]
        by_cases hh : (m : ℝ) ≤ 2 * (x / (2 * 2 ^ j0))
        · rw [if_pos ⟨hr, hl0, hh⟩, if_neg]
          · simp
          · intro h'
            linarith [h'.2.1]
        · rw [if_neg (fun h' => hh h'.2.2), if_pos ⟨hr, by linarith, hu1⟩]
          simp
      · rw [if_neg (fun h' => hr h'.1), if_neg (fun h' => hr h'.1), if_neg hr]; simp
    · intro j _ hj
      unfold alphaJ
      rw [if_neg (fun h' => hj h'.2.2.2.symm)]
      simp
    · intro hj; exact absurd (Finset.mem_range.mpr (hJ p hc.2.2)) hj
  · have hAo : Aof f Y0 Pmax p = 0 := by unfold Aof; rw [if_neg hc]
    rw [hAo, zero_mul]
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro i _
    unfold alphaJ
    rw [if_neg (fun h' => hc ⟨h'.1, h'.2.1, h'.2.2.1⟩)]
    simp

lemma step2 (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative) (x Y0 Pmax : ℝ) (n : ℕ)
    (hn : n ≠ 0) (hx1 : x < n) (hx2 : (n : ℝ) ≤ 2 * x) :
    ∑ p ∈ n.divisors, Aof f Y0 Pmax p * Bof f Pmax (n / p)
      = if inA2 x Y0 Pmax n then f n else 0 := by
  rw [Finset.sum_eq_single (smoothPart Y0 n)]
  · have hidem := sp_idem Y0 n
    have hd0 := sp_ne_zero Y0 n
    unfold Aof Bof inA2
    by_cases hc : Y0 ≤ smoothPart Y0 n ∧ (smoothPart Y0 n : ℝ) ≤ Pmax ∧
        roughGt Pmax (n / smoothPart Y0 n)
    · rw [if_pos ⟨hidem, hc.1, hc.2.1⟩, if_pos hc.2.2, if_pos ⟨hx1, hx2, hc⟩]
      have hcop := sp_coprime Y0 hidem hd0 (rough_ge (le_trans hc.1 hc.2.1) hc.2.2)
      rw [← hf.map_mul_of_coprime hcop, Nat.mul_div_cancel' (sp_dvd Y0 hn)]
    · rw [if_neg (show ¬ (x < n ∧ (n : ℝ) ≤ 2 * x ∧ Y0 ≤ smoothPart Y0 n ∧
          (smoothPart Y0 n : ℝ) ≤ Pmax ∧ roughGt Pmax (n / smoothPart Y0 n)) from
          fun h' => hc ⟨h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2⟩)]
      split_ifs with h1 h2
      · exact absurd ⟨h1.2.1, h1.2.2, h2⟩ hc
      all_goals simp
  · intro b hb hbd
    have hbn : b ∣ n := Nat.dvd_of_mem_divisors hb
    have hb0 : b ≠ 0 := by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd hbn)
    unfold Aof Bof
    split_ifs with h1 h2
    · exfalso
      apply hbd
      have hm0 : n / b ≠ 0 := by
        intro h0
        rcases Nat.div_eq_zero_iff.mp h0 with h | h
        · exact hb0 h
        · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hbn) (by omega)
      have := sp_unique Y0 h1.1 hb0 hm0 (rough_ge (le_trans h1.2.1 h1.2.2) h2)
      rw [Nat.mul_div_cancel' hbn] at this; exact this.symm
    · simp
    · simp
    · simp
  · intro h
    exact absurd (Nat.mem_divisors.mpr ⟨sp_dvd Y0 hn, hn⟩) h

lemma ident (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative) (x Y0 Pmax : ℝ) (hx : 0 ≤ x)
    (hY : 1 < Y0) (J : ℕ) (hJ : ∀ p : ℕ, (p : ℝ) ≤ Pmax → Nat.log 2 (p - 1) < J) (n : ℕ)
    (hx1 : x < n) (hx2 : (n : ℝ) ≤ 2 * x) :
    (if inA2 x Y0 Pmax n then f n else 0)
      = ∑ j ∈ range J, ∑ i ∈ range 2,
          Spec.conv (alphaJ f Y0 Pmax j) (betaM f Pmax (Mof x j i)) n := by
  have hn : n ≠ 0 := by
    rintro rfl; simp at hx1; linarith
  rw [← step2 f hf x Y0 Pmax n hn hx1 hx2]
  unfold Spec.conv
  have : ∀ j ∈ range J, ∑ i ∈ range 2, ∑ p ∈ n.divisors,
      alphaJ f Y0 Pmax j p * betaM f Pmax (Mof x j i) (n / p)
      = ∑ p ∈ n.divisors, ∑ i ∈ range 2,
      alphaJ f Y0 Pmax j p * betaM f Pmax (Mof x j i) (n / p) := fun j _ => Finset.sum_comm
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  exact (step1 f x Y0 Pmax hY J hJ n p (Nat.dvd_of_mem_divisors hp) hx1 hx2).symm

/-! ### Real estimates -/

lemma one_lt_log {x : ℝ} (hx : 10 ≤ x) : 1 < Real.log x := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma e1 {η x P Q : ℝ} (hx : 1 ≤ x) (hQ : 1 ≤ Q) (hP0 : 0 ≤ P)
    (hP : P ≤ x ^ (1 - 2 * η) / Q ^ 2) (hη : 0 < η) :
    x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q ≤ x ^ (1 - η / 2) := by
  have hx0 : 0 < x := by linarith
  have hQ0 : 0 < Q := by linarith
  have hP' : P ^ (1 / 2 : ℝ) ≤ x ^ ((1 - 2 * η) / 2) / Q := by
    calc P ^ (1 / 2 : ℝ) ≤ (x ^ (1 - 2 * η) / Q ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hP0 hP (by norm_num)
      _ = x ^ ((1 - 2 * η) / 2) / Q := by
          rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le]
          congr 1
          · ring_nf
          · rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]; norm_num
  calc x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q
      ≤ x ^ (1 / 2 : ℝ) * (x ^ ((1 - 2 * η) / 2) / Q) * Q := by gcongr
    _ = x ^ ((1 / 2 : ℝ) + (1 - 2 * η) / 2) := by
        rw [Real.rpow_add hx0]; field_simp
    _ ≤ x ^ (1 - η / 2) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)

lemma e2 {x P : ℝ} (hx : 10 ≤ x) (hP0 : 0 < P) (hY : Real.log x ^ (100 : ℕ) ≤ 2 * P) :
    x * P ^ (-(1 / 4 : ℝ)) ≤ 2 * (x / Real.log x ^ (25 : ℕ)) := by
  have ht := one_lt_log hx
  have ht0 : 0 < Real.log x := by linarith
  have h1 : Real.log x ^ (25 : ℕ) = (Real.log x ^ (100 : ℕ)) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast (Real.log x) 100, ← Real.rpow_mul ht0.le, ← Real.rpow_natCast]
    norm_num
  have h2 : Real.log x ^ (25 : ℕ) ≤ 2 * P ^ (1 / 4 : ℝ) := by
    rw [h1]
    calc (Real.log x ^ (100 : ℕ)) ^ (1 / 4 : ℝ) ≤ (2 * P) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hY (by norm_num)
      _ = 2 ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hP0.le
      _ ≤ 2 ^ (1 : ℝ) * P ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
            (Real.rpow_pos_of_pos hP0 _).le
      _ = 2 * P ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]
  have hP4 : 0 < P ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hP0 _
  rw [Real.rpow_neg hP0.le]
  calc x * (P ^ (1 / 4 : ℝ))⁻¹ = 2 * x / (2 * P ^ (1 / 4 : ℝ)) := by field_simp
    _ ≤ 2 * x / Real.log x ^ (25 : ℕ) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) h2
    _ = 2 * (x / Real.log x ^ (25 : ℕ)) := by ring

lemma e3 {η x : ℝ} {s : ℕ} (hx : 1 ≤ x) (hs : x ^ (2 * η) ≤ s) :
    x * (s : ℝ) ^ (-(1 / 4 : ℝ)) ≤ x ^ (1 - η / 2) := by
  have hx0 : 0 < x := by linarith
  have hxe : 0 < x ^ (2 * η) := Real.rpow_pos_of_pos hx0 _
  calc x * (s : ℝ) ^ (-(1 / 4 : ℝ)) ≤ x * (x ^ (2 * η)) ^ (-(1 / 4 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hxe hs (by norm_num)) hx0.le
    _ = x ^ (1 - η / 2) := by
        rw [← Real.rpow_mul hx0.le]
        conv_lhs => arg 1; rw [← Real.rpow_one x]
        rw [← Real.rpow_add hx0]
        congr 1; ring

lemma e4 {η x : ℝ} {s : ℕ} (hx : 1 ≤ x) (hs : (s : ℝ) ≤ x ^ (1 - 2 * η)) :
    x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ) ≤ x ^ (1 - η / 2) := by
  have hx0 : 0 < x := by linarith
  calc x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ)
      ≤ x ^ (3 / 4 : ℝ) * (x ^ (1 - 2 * η)) ^ (1 / 4 : ℝ) := by
        gcongr
    _ = x ^ (1 - η / 2) := by
        rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
        congr 1; ring

lemma e5 {η x P M Q Sa Sb : ℝ} (hx : 1 ≤ x) (hη : 0 < η) (hη' : η < 1 / 16) (hQ : 1 ≤ Q)
    (hQx : Q ≤ x ^ (1 / 2 - 2 * η)) (hP : 0 ≤ P) (hM : 0 ≤ M) (hPM : P * M ≤ x)
    (ha0 : 0 ≤ Sa) (hb0 : 0 ≤ Sb) (ha : Sa ≤ 3 * P) (hb : Sb ≤ 3 * M) :
    Q / x * Sa * Sb ≤ 9 * x ^ (1 - η / 2) := by
  have hx0 : 0 < x := by linarith
  have hQ' : Q ≤ x ^ (1 - η / 2) :=
    le_trans hQx (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
  calc Q / x * Sa * Sb ≤ Q / x * (3 * P) * (3 * M) := by gcongr
    _ = 9 * Q * (P * M) / x := by ring
    _ ≤ 9 * Q * x / x := by gcongr
    _ = 9 * Q := by field_simp
    _ ≤ 9 * x ^ (1 - η / 2) := by linarith

lemma e6 {η x : ℝ} (hx : 10 ≤ x) (hη : 0 < η) :
    x ^ (1 - η / 2) ≤ (50 / η) ^ (25 : ℕ) * (x / Real.log x ^ (25 : ℕ)) := by
  have hx0 : 0 < x := by linarith
  have ht := one_lt_log hx
  have ht0 : 0 < Real.log x := by linarith
  have hl := Real.log_le_rpow_div hx0.le (show 0 < η / 50 by positivity)
  have hl' : Real.log x ≤ (50 / η) * x ^ (η / 50) := by
    calc Real.log x ≤ x ^ (η / 50) / (η / 50) := hl
      _ = (50 / η) * x ^ (η / 50) := by field_simp
  have h25 : Real.log x ^ (25 : ℕ) ≤ (50 / η) ^ (25 : ℕ) * x ^ (η / 2) := by
    calc Real.log x ^ (25 : ℕ) ≤ ((50 / η) * x ^ (η / 50)) ^ (25 : ℕ) :=
          pow_le_pow_left₀ ht0.le hl' 25
      _ = (50 / η) ^ (25 : ℕ) * x ^ (η / 2) := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ (η / 50)), ← Real.rpow_mul hx0.le]
          congr 2; push_cast; ring
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  calc x ^ (1 - η / 2) * Real.log x ^ (25 : ℕ)
      ≤ x ^ (1 - η / 2) * ((50 / η) ^ (25 : ℕ) * x ^ (η / 2)) := by gcongr
    _ = (50 / η) ^ (25 : ℕ) * (x ^ (1 - η / 2) * x ^ (η / 2)) := by ring
    _ = (50 / η) ^ (25 : ℕ) * x := by
        rw [← Real.rpow_add hx0]; norm_num

lemma e7 {x : ℝ} (hx : 10 ≤ x) :
    Real.log (2 * x) ^ (19 + (0 : ℝ) / 2) ≤ 2 ^ (19 : ℕ) * Real.log x ^ (19 : ℕ) := by
  have ht := one_lt_log hx
  have h19 : (19 + (0 : ℝ) / 2) = ((19 : ℕ) : ℝ) := by norm_num
  rw [h19, Real.rpow_natCast, ← mul_pow]
  have hl2 : Real.log (2 * x) = Real.log 2 + Real.log x :=
    Real.log_mul (by norm_num) (by linarith)
  have := Real.log_two_lt_d9
  have h0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  exact pow_le_pow_left₀ h0 (by linarith) 19

lemma comb {r Lg S Last E w t Cη : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 2) (hLg0 : 0 ≤ Lg)
    (hLg : Lg ≤ 2 ^ (19 : ℕ) * t ^ (19 : ℕ)) (hS0 : 0 ≤ S) (hS : S ≤ 3 * E + 2 * w)
    (hLast : Last ≤ 9 * E) (hE : E ≤ Cη * w) (hw : 0 ≤ w) (hC : 0 ≤ Cη) (ht : 1 ≤ t) :
    r * Lg * S + Last ≤ (2 ^ (20 : ℕ) * (3 * Cη + 2) + 9 * Cη) * w * t ^ (19 : ℕ) := by
  have hS' : S ≤ (3 * Cη + 2) * w := by nlinarith
  have h1 : r * Lg * S ≤ 2 * (2 ^ (19 : ℕ) * t ^ (19 : ℕ)) * ((3 * Cη + 2) * w) := by
    apply mul_le_mul (mul_le_mul hr hLg hLg0 (by norm_num)) hS' hS0 (by positivity)
  have ht19 : 1 ≤ t ^ (19 : ℕ) := one_le_pow₀ ht
  have h2 : 9 * Cη * w ≤ 9 * Cη * w * t ^ (19 : ℕ) := by
    have : 0 ≤ 9 * Cη * w := by positivity
    nlinarith
  have h3 : (2 : ℝ) * 2 ^ (19 : ℕ) = 2 ^ (20 : ℕ) := by norm_num
  nlinarith

/-! ### `Δ` is linear and local -/

lemma delta_congr {g g' : ℕ → ℂ} {L U q a : ℕ} (hg : ∀ n ∈ Icc L U, g n = g' n) :
    Spec.Delta g L U q a = Spec.Delta g' L U q a := by
  unfold Spec.Delta
  congr 1
  · exact Finset.sum_congr rfl (fun n hn => by rw [hg n hn])
  · congr 1
    exact Finset.sum_congr rfl (fun n hn => by rw [hg n hn])

lemma delta_sum {ι : Type*} (S : Finset ι) (G : ι → ℕ → ℂ) (L U q a : ℕ) :
    Spec.Delta (fun n => ∑ k ∈ S, G k n) L U q a = ∑ k ∈ S, Spec.Delta (G k) L U q a := by
  unfold Spec.Delta
  have hA : ∀ n, (if n ≡ a [MOD q] then ∑ k ∈ S, G k n else 0)
      = ∑ k ∈ S, (if n ≡ a [MOD q] then G k n else 0) := fun n => by split_ifs <;> simp
  have hB : ∀ n, (if Nat.Coprime n q then ∑ k ∈ S, G k n else 0)
      = ∑ k ∈ S, (if Nat.Coprime n q then G k n else 0) := fun n => by split_ifs <;> simp
  simp only [hA, hB]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
  congr 2
  exact Finset.sum_comm

lemma delta_zero (L U q a : ℕ) : Spec.Delta (fun _ => 0) L U q a = 0 := by
  simp [Spec.Delta]

lemma delta_triv {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (L U q a : ℕ) :
    ‖Spec.Delta g L U q a‖ ≤ 2 * ((U : ℝ) + 1) := by
  unfold Spec.Delta
  have hc : ‖(1 / (Nat.totient q : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos (Nat.totient q) with h0 | h0
    · simp [h0]
    · rw [div_le_one (by exact_mod_cast h0)]; exact_mod_cast h0
  have hcard : ((Icc L U).card : ℝ) ≤ U + 1 := by
    rw [Nat.card_Icc]; norm_cast; omega
  have hs : ∀ P : ℕ → Prop, [DecidablePred P] →
      ‖∑ n ∈ Icc L U, (if P n then g n else 0)‖ ≤ (U : ℝ) + 1 := by
    intro P _
    calc ‖∑ n ∈ Icc L U, (if P n then g n else 0)‖
        ≤ ∑ n ∈ Icc L U, ‖(if P n then g n else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Icc L U, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro n _; split_ifs
          · exact hg n
          · simp
      _ = (Icc L U).card := by simp
      _ ≤ U + 1 := hcard
  calc ‖(∑ n ∈ Icc L U, if n ≡ a [MOD q] then g n else 0) -
        1 / (Nat.totient q : ℂ) * ∑ n ∈ Icc L U, if Nat.Coprime n q then g n else 0‖
      ≤ ‖∑ n ∈ Icc L U, if n ≡ a [MOD q] then g n else 0‖ +
        ‖1 / (Nat.totient q : ℂ)‖ * ‖∑ n ∈ Icc L U, if Nat.Coprime n q then g n else 0‖ := by
        refine le_trans (norm_sub_le _ _) ?_
        rw [norm_mul]
    _ ≤ (U + 1) + 1 * (U + 1) := by
        gcongr
        · exact hs _
        · exact hs _
    _ = 2 * ((U : ℝ) + 1) := by ring

lemma triv_sum {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {x Q : ℝ} (hx : 1 ≤ x) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ x) (L U : ℕ) (hU : (U : ℝ) ≤ 2 * x) (a : ℕ → ℕ) :
    ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta g L U q (a q)‖ ≤ 12 * x ^ 2 := by
  have hcard : ((Spec.dyadic Q).card : ℝ) ≤ 2 * x := by
    unfold Spec.dyadic
    rw [Nat.card_Ioc]
    have h1 : ((⌊2 * Q⌋₊ - ⌊Q⌋₊ : ℕ) : ℝ) ≤ ⌊2 * Q⌋₊ := by exact_mod_cast Nat.sub_le _ _
    have h2 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
    linarith
  calc ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta g L U q (a q)‖
      ≤ ∑ q ∈ Spec.dyadic Q, 2 * ((U : ℝ) + 1) :=
        Finset.sum_le_sum (fun q _ => delta_triv hg L U q (a q))
    _ = (Spec.dyadic Q).card * (2 * ((U : ℝ) + 1)) := by simp
    _ ≤ (2 * x) * (2 * (2 * x + 1)) := by
        gcongr
    _ ≤ 12 * x ^ 2 := by nlinarith

lemma l1_le {γ : ℕ → ℂ} (hγ : ∀ n, ‖γ n‖ ≤ 1) {P : ℝ} (hP : 1 ≤ P) :
    ∑ p ∈ range (⌊2 * P⌋₊ + 1), ‖γ p‖ ≤ 3 * P := by
  calc ∑ p ∈ range (⌊2 * P⌋₊ + 1), ‖γ p‖ ≤ ∑ p ∈ range (⌊2 * P⌋₊ + 1), (1 : ℝ) :=
        Finset.sum_le_sum (fun p _ => hγ p)
    _ = ((⌊2 * P⌋₊ : ℝ) + 1) := by simp
    _ ≤ 3 * P := by
        have : (⌊2 * P⌋₊ : ℝ) ≤ 2 * P := Nat.floor_le (by linarith)
        linarith

lemma l2_le {γ : ℕ → ℂ} (hγ : ∀ n, ‖γ n‖ ≤ 1) {P : ℝ} (hP : 1 ≤ P) :
    ∑ p ∈ range (⌊2 * P⌋₊ + 1), ‖γ p‖ ^ 2 ≤ 3 * P := by
  calc ∑ p ∈ range (⌊2 * P⌋₊ + 1), ‖γ p‖ ^ 2 ≤ ∑ p ∈ range (⌊2 * P⌋₊ + 1), (1 : ℝ) :=
        Finset.sum_le_sum (fun p _ => pow_le_one₀ (norm_nonneg _) (hγ p))
    _ = ((⌊2 * P⌋₊ : ℝ) + 1) := by simp
    _ ≤ 3 * P := by
        have : (⌊2 * P⌋₊ : ℝ) ≤ 2 * P := Nat.floor_le (by linarith)
        linarith

/-! ### One dyadic box -/

lemma alpha_norm (f : ArithmeticFunction ℂ) (hfb : ∀ n, ‖f n‖ ≤ 1) (Y0 Pmax : ℝ) (j : ℕ) :
    ∀ p, ‖alphaJ f Y0 Pmax j p‖ ≤ 1 := by
  intro p; unfold alphaJ; split_ifs
  · exact hfb p
  · simp

lemma beta_norm (f : ArithmeticFunction ℂ) (hfb : ∀ n, ‖f n‖ ≤ 1) (Pmax M : ℝ) :
    ∀ m, ‖betaM f Pmax M m‖ ≤ 1 := by
  intro m; unfold betaM; split_ifs
  · exact hfb m
  · simp

def C2of (η : ℝ) : ℝ := 2 ^ (20 : ℕ) * (3 * (50 / η) ^ (25 : ℕ) + 2) + 9 * (50 / η) ^ (25 : ℕ)

set_option maxRecDepth 20000 in
lemma box (K0 : ℝ)
    (hK0 : ∀ (x P M Q Cβ : ℝ), 2 ≤ x → 1 ≤ P → 1 ≤ M → 1 ≤ Q → P * M ≤ x →
      1 ≤ Cβ → ∀ (s : ℕ) (h : ℤ), 1 ≤ s → IsCoprime h (s : ℤ) →
      ∀ (α β : ℕ → ℂ),
        (∀ p, ‖α p‖ ≤ 1) → (∀ p : ℕ, ¬ (P < p ∧ (p : ℝ) ≤ 2 * P) → α p = 0) →
        (∀ m : ℕ, ¬ (M < m ∧ (m : ℝ) ≤ 2 * M) → β m = 0) →
        (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖ ^ 2) ≤ Cβ * M * (Real.log (2 * x)) ^ (0 : ℝ) →
      ∀ (L U : ℕ), 1 ≤ L → (U : ℝ) ≤ 2 * x →
      ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
        ∑ q ∈ Spec.dyadic Q,
            ‖Spec.Delta (fun n => Spec.conv α β n * Spec.e (h * n / s)) L U q (a q)‖
          ≤ K0 * (Real.sqrt Cβ * (Real.log (2 * x)) ^ (19 + (0 : ℝ) / 2) *
                  (x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q + x * P ^ (-(1 / 4 : ℝ))
                    + x * (s : ℝ) ^ (-(1 / 4 : ℝ)) + x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ))
                + Q / x * (∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖)
                        * (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖)))
    (f : ArithmeticFunction ℂ) (hfb : ∀ n, ‖f n‖ ≤ 1)
    (η x Q : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (hx : 10 ≤ x) (hbig : 2 ≤ x ^ (2 * η))
    (hQ : 1 ≤ Q) (hQx : Q ≤ x ^ (1 / 2 - 2 * η))
    (s : ℕ) (h : ℤ) (hs1 : x ^ (2 * η) ≤ s) (hs2 : (s : ℝ) ≤ x ^ (1 - 2 * η))
    (hcop : IsCoprime h (s : ℤ)) (L U : ℕ) (hL : x < L) (hU : (U : ℝ) ≤ 2 * x)
    (a : ℕ → ℕ) (ha : ∀ q, Nat.Coprime (a q) q) (j i : ℕ) (hi : i < 2) :
    ∑ q ∈ Spec.dyadic Q,
        ‖Spec.Delta (fun n => Spec.conv (alphaJ f (Y0of x) (Pmaxof x Q η) j)
            (betaM f (Pmaxof x Q η) (Mof x j i)) n * Spec.e (h * n / s)) L U q (a q)‖
      ≤ max K0 1 * (C2of η * (x / Real.log x ^ (25 : ℕ)) * Real.log x ^ (19 : ℕ)) := by
  have ht := one_lt_log hx
  have ht0 : 0 < Real.log x := by linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hC2 : 0 ≤ C2of η := by unfold C2of; positivity
  have hRHS : 0 ≤ max K0 1 * (C2of η * (x / Real.log x ^ (25 : ℕ)) * Real.log x ^ (19 : ℕ)) := by
    have : (0 : ℝ) ≤ max K0 1 := le_trans zero_le_one (le_max_right _ _)
    positivity
  by_cases hne : ∃ p, alphaJ f (Y0of x) (Pmaxof x Q η) j p ≠ 0
  · obtain ⟨p0, hp0⟩ := hne
    have hc : smoothPart (Y0of x) p0 = p0 ∧ Y0of x ≤ p0 ∧ (p0 : ℝ) ≤ Pmaxof x Q η ∧
        Nat.log 2 (p0 - 1) = j := by
      by_contra hc; apply hp0; unfold alphaJ; rw [if_neg hc]
    have hY1 : 1 < Y0of x := by unfold Y0of; exact one_lt_pow₀ ht (by norm_num)
    have hp2 : 2 ≤ p0 := by
      have : (1 : ℝ) < p0 := lt_of_lt_of_le hY1 hc.2.1
      exact_mod_cast this
    obtain ⟨hb1, hb2⟩ := log_bounds hp2
    rw [hc.2.2.2] at hb1 hb2
    set P : ℝ := 2 ^ j with hPdef
    have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
    have hP0 : 0 < P := by linarith
    have hPmx : Pmaxof x Q η ≤ x ^ (1 - 2 * η) := by
      unfold Pmaxof
      exact div_le_self (by positivity) (one_le_pow₀ hQ)
    have hxx : x ^ (1 - 2 * η) * 2 ≤ x := by
      calc x ^ (1 - 2 * η) * 2 ≤ x ^ (1 - 2 * η) * x ^ (2 * η) := by gcongr
        _ = x := by rw [← Real.rpow_add hx0]; norm_num
    have hPle : P ≤ Pmaxof x Q η := by linarith [hc.2.2.1]
    have h2j : (2 : ℝ) ^ (j + 1) = 2 * P := by rw [pow_succ]; ring
    have hYP : Real.log x ^ (100 : ℕ) ≤ 2 * P := by
      have := hc.2.1; unfold Y0of at this; rw [← h2j]; linarith
    set M := Mof x j i with hMdef
    have h2i1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have h2i2 : (2 : ℝ) ^ i ≤ 2 := by
      interval_cases i <;> norm_num
    have hMe : M * (2 * P) = x * 2 ^ i := by
      rw [hMdef]; unfold Mof; rw [h2j]; field_simp
    have h2P : 2 * P ≤ x := by linarith
    have hM1 : 1 ≤ M := by
      by_contra hlt; push_neg at hlt
      have : M * (2 * P) < 1 * (2 * P) := by
        apply mul_lt_mul_of_pos_right hlt; linarith
      nlinarith
    have hPM : P * M ≤ x := by nlinarith
    have hαs : ∀ p : ℕ, ¬ (P < p ∧ (p : ℝ) ≤ 2 * P) → alphaJ f (Y0of x) (Pmaxof x Q η) j p = 0 := by
      intro p hp
      unfold alphaJ
      rw [if_neg]
      intro hcp
      apply hp
      have hp2' : 2 ≤ p := by
        have : (1 : ℝ) < p := lt_of_lt_of_le hY1 hcp.2.1
        exact_mod_cast this
      obtain ⟨c1, c2⟩ := log_bounds hp2'
      rw [hcp.2.2.2] at c1 c2
      exact ⟨c1, by rw [← h2j]; exact c2⟩
    have hβs : ∀ m : ℕ, ¬ (M < m ∧ (m : ℝ) ≤ 2 * M) → betaM f (Pmaxof x Q η) M m = 0 := by
      intro m hm; unfold betaM; rw [if_neg (fun h' => hm h'.2)]
    have hβ2 : (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖betaM f (Pmaxof x Q η) M m‖ ^ 2)
        ≤ 3 * M * (Real.log (2 * x)) ^ (0 : ℝ) := by
      rw [Real.rpow_zero, mul_one]
      exact l2_le (beta_norm f hfb _ M) hM1
    have hs1' : 1 ≤ s := by
      have : (1 : ℝ) ≤ s := le_trans (Real.one_le_rpow hx1 (by linarith)) hs1
      exact_mod_cast this
    have hL1 : 1 ≤ L := by
      have : (1 : ℝ) ≤ L := by linarith
      exact_mod_cast this
    have H := hK0 x P M Q 3 (by linarith) hP1 hM1 hQ hPM (by norm_num) s h hs1' hcop
      (alphaJ f (Y0of x) (Pmaxof x Q η) j) (betaM f (Pmaxof x Q η) M)
      (alpha_norm f hfb _ _ j) hαs hβs hβ2 L U hL1 hU a ha
    refine le_trans H ?_
    -- the bracket
    set R := Real.sqrt 3 * (Real.log (2 * x)) ^ (19 + (0 : ℝ) / 2) *
                  (x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q + x * P ^ (-(1 / 4 : ℝ))
                    + x * (s : ℝ) ^ (-(1 / 4 : ℝ)) + x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ))
                + Q / x * (∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖alphaJ f (Y0of x) (Pmaxof x Q η) j p‖)
                        * (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖betaM f (Pmaxof x Q η) M m‖)
      with hR
    have hR0 : 0 ≤ R := by
      rw [hR]
      have : 0 ≤ Q / x := by positivity
      have h1 : 0 ≤ ∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖alphaJ f (Y0of x) (Pmaxof x Q η) j p‖ :=
        Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      have h2 : 0 ≤ ∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖betaM f (Pmaxof x Q η) M m‖ :=
        Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      have h3 : 0 ≤ (Real.log (2 * x)) ^ (19 + (0 : ℝ) / 2) :=
        Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
      have h4 : 0 ≤ x ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q + x * P ^ (-(1 / 4 : ℝ))
                    + x * (s : ℝ) ^ (-(1 / 4 : ℝ)) + x ^ (3 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ) := by
        positivity
      have h5 := Real.sqrt_nonneg 3
      exact add_nonneg (mul_nonneg (mul_nonneg h5 h3) h4) (mul_nonneg (mul_nonneg this h1) h2)
    have hRb : R ≤ C2of η * (x / Real.log x ^ (25 : ℕ)) * Real.log x ^ (19 : ℕ) := by
      rw [hR]
      unfold C2of
      have hE6 := e6 hx hη
      apply comb (E := x ^ (1 - η / 2)) (Real.sqrt_nonneg _)
      · rw [Real.sqrt_le_left (by norm_num)]; norm_num
      · exact Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
      · exact e7 hx
      · positivity
      · have a1 := e1 hx1 hQ hP0.le hPle hη
        have a2 := e2 hx hP0 hYP
        have a3 := e3 (s := s) hx1 hs1
        have a4 := e4 (s := s) hx1 hs2
        linarith
      · exact e5 hx1 hη hη' hQ hQx hP0.le (by linarith) hPM
          (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
          (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
          (l1_le (alpha_norm f hfb _ _ j) hP1) (l1_le (beta_norm f hfb _ M) hM1)
      · exact hE6
      · positivity
      · positivity
      · exact ht.le
    calc K0 * R ≤ max K0 1 * R := mul_le_mul_of_nonneg_right (le_max_left _ _) hR0
      _ ≤ _ := mul_le_mul_of_nonneg_left hRb (le_trans zero_le_one (le_max_right _ _))
  · push_neg at hne
    have hz : (fun n : ℕ => Spec.conv (alphaJ f (Y0of x) (Pmaxof x Q η) j)
            (betaM f (Pmaxof x Q η) (Mof x j i)) n * Spec.e (h * n / s)) = fun _ => 0 := by
      funext n
      simp [Spec.conv, hne]
    rw [hz]
    simp only [delta_zero, norm_zero, Finset.sum_const_zero]
    exact hRHS

end PieceA2Aux

set_option maxRecDepth 20000 in
open Classical PieceA2Aux in
theorem pieceA2 : PieceBound inA2 (fun x => x * (Real.log x) ^ (-(5 : ℝ))) := by
  intro η hη hη'
  obtain ⟨K0, hK0⟩ := typeII_proved 0 le_rfl
  set T0 : ℝ := Real.log 2 / (2 * η) with hT0
  refine ⟨12 * Real.exp T0 * T0 ^ (5 : ℕ) + 8 * (max K0 1 * C2of η), ?_⟩
  intro f hf hfb x Q hx hQ hQx s h hs1 hs2 hcop L U hL hU a ha
  have ht := one_lt_log hx
  have ht0 : 0 < Real.log x := by linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hT0pos : 0 < T0 := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    positivity
  have hK1 : (0 : ℝ) ≤ max K0 1 := le_trans zero_le_one (le_max_right _ _)
  have hC2 : 0 ≤ C2of η := by unfold C2of; positivity
  have hrp : Real.log x ^ (-(5 : ℝ)) = (Real.log x ^ (5 : ℕ))⁻¹ := by
    rw [Real.rpow_neg ht0.le]; norm_cast
  show _ ≤ _ * (x * Real.log x ^ (-(5 : ℝ)))
  rw [hrp]
  have hQle : Q ≤ x :=
    le_trans hQx (by
      calc x ^ (1 / 2 - 2 * η) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := Real.rpow_one x)
  have hW : 0 ≤ x * (Real.log x ^ (5 : ℕ))⁻¹ := by positivity
  by_cases hbig : 2 ≤ x ^ (2 * η)
  · set J := Nat.log 2 ⌊2 * x⌋₊ + 1 with hJdef
    have hY1 : 1 < Y0of x := by unfold Y0of; exact one_lt_pow₀ ht (by norm_num)
    have hPmx : Pmaxof x Q η ≤ x := by
      unfold Pmaxof
      calc x ^ (1 - 2 * η) / Q ^ 2 ≤ x ^ (1 - 2 * η) := div_le_self (by positivity) (one_le_pow₀ hQ)
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := Real.rpow_one x
    have hJ : ∀ p : ℕ, (p : ℝ) ≤ Pmaxof x Q η → Nat.log 2 (p - 1) < J := by
      intro p hp
      have h1 : p ≤ ⌊2 * x⌋₊ := Nat.le_floor (by linarith)
      have h2 : p - 1 ≤ ⌊2 * x⌋₊ := by omega
      have := Nat.log_mono_right (b := 2) h2
      omega
    have hJt : (J : ℝ) ≤ 4 * Real.log x := by
      have hN : ⌊2 * x⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by linarith)).ne'
      have h1 := Nat.pow_log_le_self 2 hN
      have h2 : (2 : ℝ) ^ (Nat.log 2 ⌊2 * x⌋₊) ≤ 2 * x := by
        have h3 : ((2 ^ Nat.log 2 ⌊2 * x⌋₊ : ℕ) : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast h1
        push_cast at h3
        linarith [Nat.floor_le (show 0 ≤ 2 * x by linarith)]
      have h3 : (Nat.log 2 ⌊2 * x⌋₊ : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log x := by
        have := Real.log_le_log (by positivity) h2
        rw [Real.log_pow, Real.log_mul (by norm_num) hx0.ne'] at this
        exact this
      have hl2 := Real.log_two_gt_d9
      have hl2' := Real.log_two_lt_d9
      have hk0 : (0 : ℝ) ≤ Nat.log 2 ⌊2 * x⌋₊ := Nat.cast_nonneg _
      have hk : (Nat.log 2 ⌊2 * x⌋₊ : ℝ) ≤ 1 + 2 * Real.log x := by nlinarith
      rw [hJdef]; push_cast; linarith
    have hId : ∀ q, Spec.Delta (fun n => (if inA2 x (Y0of x) (Pmaxof x Q η) n then f n else 0)
          * Spec.e (h * n / s)) L U q (a q)
        = ∑ j ∈ range J, ∑ i ∈ range 2, Spec.Delta (fun n => Spec.conv
            (alphaJ f (Y0of x) (Pmaxof x Q η) j) (betaM f (Pmaxof x Q η) (Mof x j i)) n
              * Spec.e (h * n / s)) L U q (a q) := by
      intro q
      rw [delta_congr (g' := fun n => ∑ j ∈ range J, ∑ i ∈ range 2, Spec.conv
            (alphaJ f (Y0of x) (Pmaxof x Q η) j) (betaM f (Pmaxof x Q η) (Mof x j i)) n
              * Spec.e (h * n / s))]
      · rw [delta_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [delta_sum]
      · intro n hn
        rw [Finset.mem_Icc] at hn
        have hn1 : x < n := lt_of_lt_of_le hL (by exact_mod_cast hn.1)
        have hn2 : (n : ℝ) ≤ 2 * x := le_trans (by exact_mod_cast hn.2) hU
        rw [ident f hf x _ _ hx0.le hY1 J hJ n hn1 hn2, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
    set B := max K0 1 * (C2of η * (x / Real.log x ^ (25 : ℕ)) * Real.log x ^ (19 : ℕ)) with hB
    have hB0 : 0 ≤ B := by positivity
    calc ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => (if inA2 x (Y0of x) (Pmaxof x Q η) n
            then f n else 0) * Spec.e (h * n / s)) L U q (a q)‖
        = ∑ q ∈ Spec.dyadic Q, ‖∑ j ∈ range J, ∑ i ∈ range 2, Spec.Delta (fun n => Spec.conv
            (alphaJ f (Y0of x) (Pmaxof x Q η) j) (betaM f (Pmaxof x Q η) (Mof x j i)) n
              * Spec.e (h * n / s)) L U q (a q)‖ :=
          Finset.sum_congr rfl (fun q _ => by rw [hId q])
      _ ≤ ∑ q ∈ Spec.dyadic Q, ∑ j ∈ range J, ∑ i ∈ range 2, ‖Spec.Delta (fun n => Spec.conv
            (alphaJ f (Y0of x) (Pmaxof x Q η) j) (betaM f (Pmaxof x Q η) (Mof x j i)) n
              * Spec.e (h * n / s)) L U q (a q)‖ :=
          Finset.sum_le_sum (fun q _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum (fun j _ => norm_sum_le _ _)))
      _ = ∑ j ∈ range J, ∑ i ∈ range 2, ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => Spec.conv
            (alphaJ f (Y0of x) (Pmaxof x Q η) j) (betaM f (Pmaxof x Q η) (Mof x j i)) n
              * Spec.e (h * n / s)) L U q (a q)‖ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
      _ ≤ ∑ j ∈ range J, ∑ i ∈ range 2, B :=
          Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i hi =>
            box K0 hK0 f hfb η x Q hη hη' hx hbig hQ hQx s h hs1 hs2 hcop L U hL hU a ha j i
              (Finset.mem_range.mp hi)))
      _ = (J : ℝ) * (2 * B) := by simp
      _ ≤ (4 * Real.log x) * (2 * B) := by gcongr
      _ = 8 * (max K0 1 * C2of η) * (x * (Real.log x ^ (5 : ℕ))⁻¹) := by
          rw [hB]; field_simp; ring
      _ ≤ (12 * Real.exp T0 * T0 ^ (5 : ℕ) + 8 * (max K0 1 * C2of η))
            * (x * (Real.log x ^ (5 : ℕ))⁻¹) := by
          rw [add_mul]
          have : 0 ≤ 12 * Real.exp T0 * T0 ^ (5 : ℕ) * (x * (Real.log x ^ (5 : ℕ))⁻¹) := by
            positivity
          linarith
  · push_neg at hbig
    have hlog : Real.log x < T0 := by
      have := Real.log_lt_log (Real.rpow_pos_of_pos hx0 _) hbig
      rw [Real.log_rpow hx0] at this
      rw [hT0, lt_div_iff₀ (by positivity)]
      linarith
    have hxlt : x < Real.exp T0 := by
      rw [← Real.exp_log hx0]; exact Real.exp_lt_exp.mpr hlog
    have hg : ∀ n, ‖(if inA2 x (Y0of x) (Pmaxof x Q η) n then f n else 0)
        * Spec.e (h * n / s)‖ ≤ 1 := by
      intro n
      rw [norm_mul, TypeIIAssemblyAux.e_norm, mul_one]
      split_ifs
      · exact hfb n
      · simp
    refine le_trans (triv_sum hg hx1 (by linarith) hQle L U hU a) ?_
    have h5 : Real.log x ^ (5 : ℕ) ≤ T0 ^ (5 : ℕ) := pow_le_pow_left₀ ht0.le hlog.le 5
    have h6 : 1 ≤ T0 ^ (5 : ℕ) * (Real.log x ^ (5 : ℕ))⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]; exact h5
    calc 12 * x ^ 2 = 12 * x * x := by ring
      _ ≤ 12 * x * Real.exp T0 := by gcongr
      _ ≤ 12 * x * Real.exp T0 * (T0 ^ (5 : ℕ) * (Real.log x ^ (5 : ℕ))⁻¹) := by
          have : 0 ≤ 12 * x * Real.exp T0 := by positivity
          nlinarith
      _ = 12 * Real.exp T0 * T0 ^ (5 : ℕ) * (x * (Real.log x ^ (5 : ℕ))⁻¹) := by ring
      _ ≤ (12 * Real.exp T0 * T0 ^ (5 : ℕ) + 8 * (max K0 1 * C2of η))
            * (x * (Real.log x ^ (5 : ℕ))⁻¹) := by
          rw [add_mul]
          have : 0 ≤ 8 * (max K0 1 * C2of η) * (x * (Real.log x ^ (5 : ℕ))⁻¹) := by positivity
          linarith

end DigitSums.H1
