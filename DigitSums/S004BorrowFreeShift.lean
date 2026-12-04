/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L063 (`notes/lean-exchange/tasks/L063-S004-borrow-free-shift-identity.md`):
Q054 (`s004_M3_v2.md`, md5 `142e5799`), §2.2 Lemma 2.1 (Universal Exact ±(g-1) Borrow-Free
Perturbation) and §1 Theorem 1.1 (Exact Borrow Formula for the -g^{r₀} Shift).

Completely unconditional (0 sorry, 0 axiom, 0 native_decide).
-/
import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace DigitSums.S004BorrowFreeShift

/-- Base-`g` digit sum on the lowest `B` positions `[0, B)`. -/
def digitSumBlock (g B n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range B, (n / g ^ i) % g

/-- Base-`g` valuation (number of trailing base-`g` zero digits) for `g ≥ 2`, `n ≥ 1`. -/
def gVal (g n : ℕ) : ℕ :=
  if h : 2 ≤ g ∧ 0 < n ∧ g ∣ n then
    1 + gVal g (n / g)
  else
    0
termination_by n
decreasing_by
  exact Nat.div_lt_self h.2.1 h.1

/-- Hamming weight of a Boolean tuple `e : Fin n → Bool`. -/
def boolWeight {n : ℕ} (e : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if e i then 1 else 0

/-! ### Basic properties of `digitSumBlock` and agreement with `Nat.digits` -/

lemma digitSumBlock_zero (g n : ℕ) : digitSumBlock g 0 n = 0 := by
  simp [digitSumBlock]

lemma digitSumBlock_succ (g B n : ℕ) :
    digitSumBlock g (B + 1) n = digitSumBlock g B n + (n / g ^ B) % g := by
  simp [digitSumBlock, Finset.sum_range_succ]

lemma digitSumBlock_succ_low (g B n : ℕ) :
    digitSumBlock g (B + 1) n = n % g + digitSumBlock g B (n / g) := by
  induction B generalizing n with
  | zero => simp [digitSumBlock]
  | succ B ih =>
    rw [digitSumBlock_succ, ih, digitSumBlock_succ, add_assoc]
    congr 2
    rw [Nat.div_div_eq_div_mul, ← pow_succ']

lemma digitSumBlock_mod (g B n : ℕ) (hg : 2 ≤ g) :
    digitSumBlock g B (n % g ^ B) = digitSumBlock g B n := by
  unfold digitSumBlock
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.mem_range] at hi
  have hdiv : g ^ i ∣ g ^ B := pow_dvd_pow g (le_of_lt hi)
  have hpos : 0 < g ^ i := pow_pos (by omega) i
  have h1 : (n % g ^ B) / g ^ i = (n / g ^ i) % g ^ (B - i) := by
    have hB : g ^ B = g ^ i * g ^ (B - i) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hi)]
    rw [hB, Nat.mod_mul_right_div_self]
  rw [h1]
  have hdvd : g ∣ g ^ (B - i) := dvd_pow_self g (by omega)
  exact Nat.mod_mod_of_dvd (n / g ^ i) hdvd

lemma digits_sum_eq_digitSumBlock (g B n : ℕ) (hg : 2 ≤ g) (hn : n < g ^ B) :
    (Nat.digits g n).sum = digitSumBlock g B n := by
  induction B generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    simp [digitSumBlock]
  | succ B ih =>
    rw [digitSumBlock_succ_low]
    by_cases h0 : n = 0
    · subst h0
      simp [digitSumBlock]
    · rw [Nat.digits_def' hg (Nat.pos_of_ne_zero h0), List.sum_cons]
      have hdiv_lt : n / g < g ^ B := by
        rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
        exact hn
      rw [ih (n / g) hdiv_lt]

/-- Agreement of `digitSumBlock g B n` with `(Nat.digits g (n % g ^ B)).sum`. -/
theorem digitSumBlock_eq_digits_sum_mod (g B n : ℕ) (hg : 2 ≤ g) :
    (Nat.digits g (n % g ^ B)).sum = digitSumBlock g B n := by
  rw [digits_sum_eq_digitSumBlock g B (n % g ^ B) hg (Nat.mod_lt n (pow_pos (by omega) B)),
      digitSumBlock_mod g B n hg]

lemma digitSumBlock_split (g K B n : ℕ) (hKB : K ≤ B) :
    digitSumBlock g B n = digitSumBlock g K n + digitSumBlock g (B - K) (n / g ^ K) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hKB
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp [digitSumBlock]
  | succ m ih =>
    rw [← add_assoc, digitSumBlock_succ, ih (by omega), digitSumBlock_succ, add_assoc]
    congr 2
    rw [Nat.div_div_eq_div_mul, ← pow_add]

/-! ### Alternating sum over Boolean cubes -/

lemma sum_alternating_bool {n : ℕ} (hn : 1 ≤ n) :
    ∑ e : Fin n → Bool, (-1 : ℤ) ^ (boolWeight e) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm]
  have hpair :
      ∑ e : Fin (m + 1) → Bool, (-1 : ℤ) ^ (boolWeight e) =
      ∑ f : Fin m → Bool,
        ((-1 : ℤ) ^ (boolWeight (Fin.cons false f)) +
         (-1 : ℤ) ^ (boolWeight (Fin.cons true f))) := by
    let e_equiv : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun e => (e 0, Fin.tail e)
        left_inv := fun ⟨b, f⟩ => by
          refine Prod.ext (by simp) (by funext i; simp [Fin.tail])
        right_inv := fun e => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp [Fin.tail] }
    rw [← Equiv.sum_comp e_equiv, Fintype.sum_prod_type]
    simp [e_equiv, add_comm, Finset.sum_add_distrib]
  rw [hpair]
  refine Finset.sum_eq_zero ?_
  intro f _
  have hw0 : boolWeight (Fin.cons false f) = boolWeight f := by
    unfold boolWeight
    rw [Fin.sum_univ_succ]
    simp
  have hw1 : boolWeight (Fin.cons true f) = boolWeight f + 1 := by
    unfold boolWeight
    rw [Fin.sum_univ_succ]
    simp [add_comm]
  rw [hw0, hw1, pow_succ]
  ring

/-! ### Single-number borrow identity (`gVal` and `Nat.digits`) -/

lemma gVal_of_not_dvd {g n : ℕ} (hnd : ¬ g ∣ n) : gVal g n = 0 := by
  unfold gVal
  simp [hnd]

lemma gVal_mul {g q : ℕ} (hg : 2 ≤ g) (hq : 0 < q) :
    gVal g (g * q) = 1 + gVal g q := by
  conv_lhs => unfold gVal
  have hcond : 2 ≤ g ∧ 0 < g * q ∧ g ∣ g * q :=
    ⟨hg, Nat.mul_pos (by omega) hq, dvd_mul_right g q⟩
  simp [hcond, Nat.mul_div_cancel_left q (by omega : 0 < g)]

lemma digits_sum_sub_one (g q : ℕ) (hg : 2 ≤ g) (hq : 1 ≤ q) :
    ((Nat.digits g q).sum : ℤ) - ((Nat.digits g (q - 1)).sum : ℤ) =
      1 - ((g : ℤ) - 1) * (gVal g q : ℤ) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hdvd : g ∣ q
    · obtain ⟨q', rfl⟩ := hdvd
      have hq' : 1 ≤ q' := by
        rcases eq_or_ne q' 0 with rfl | hne
        · simp at hq
        · omega
      have hlt : q' < g * q' := by nlinarith
      have h1 : (Nat.digits g (g * q')).sum = (Nat.digits g q').sum := by
        rw [Nat.digits_def' hg (by nlinarith), Nat.mul_mod_right,
            Nat.mul_div_cancel_left q' (by omega), List.sum_cons, zero_add]
      have hsub : g * q' - 1 = g * (q' - 1) + (g - 1) := by
        have : g * q' = g * (q' - 1) + g := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hq']
        omega
      have hpos_sub : 0 < g * q' - 1 := by
        have : 2 ≤ g * q' := by nlinarith
        omega
      have h2 : (Nat.digits g (g * q' - 1)).sum = (g - 1) + (Nat.digits g (q' - 1)).sum := by
        rw [Nat.digits_def' hg hpos_sub, hsub]
        have hmod : (g * (q' - 1) + (g - 1)) % g = g - 1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hdiv : (g * (q' - 1) + (g - 1)) / g = q' - 1 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        rw [hmod, hdiv, List.sum_cons]
      rw [h1, h2, gVal_mul hg (by omega)]
      have hih := ih q' hlt hq'
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ g)]
      linarith
    · rw [gVal_of_not_dvd hdvd]
      have hmod_pos : 1 ≤ q % g := by
        have hne : q % g ≠ 0 := fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hdiv_eq : (q - 1) / g = q / g := by
        have hq_eq : q = g * (q / g) + q % g := (Nat.div_add_mod q g).symm
        have hq1 : q - 1 = g * (q / g) + (q % g - 1) := by omega
        have hlt_g : q % g - 1 < g := by have := Nat.mod_lt q (by omega : 0 < g); omega
        rw [hq1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt_g, add_zero]
      have hmod_eq : (q - 1) % g = q % g - 1 := by
        have hq_eq : q = g * (q / g) + q % g := (Nat.div_add_mod q g).symm
        have hq1 : q - 1 = g * (q / g) + (q % g - 1) := by omega
        rw [hq1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt q (by omega : 0 < g); omega)]
      have h1 : (Nat.digits g q).sum = q % g + (Nat.digits g (q / g)).sum := by
        rw [Nat.digits_def' hg (by omega), List.sum_cons]
      have h2 : (Nat.digits g (q - 1)).sum = (q % g - 1) + (Nat.digits g (q / g)).sum := by
        by_cases hq1 : q - 1 = 0
        · have hq_is_1 : q = 1 := by omega
          subst hq_is_1
          simp [Nat.div_eq_of_lt (by omega : 1 < g), Nat.mod_eq_of_lt (by omega : 1 < g)]
        · rw [Nat.digits_def' hg (Nat.pos_of_ne_zero hq1), hmod_eq, hdiv_eq, List.sum_cons]
      rw [h1, h2]
      have hcast : ((q % g - 1 : ℕ) : ℤ) = (q % g : ℤ) - 1 := by omega
      push_cast
      linarith

/-- Single-number `-g^r` borrow identity on `[0, B)`. -/
theorem digitSumBlock_sub_pow_eq (g B r n : ℕ) (hg : 2 ≤ g) (hrB : r < B)
    (hge : g ^ r ≤ n % g ^ B) :
    (n - g ^ r) / g ^ B = n / g ^ B ∧
    ((digitSumBlock g B n : ℤ) - (digitSumBlock g B (n - g ^ r) : ℤ)) =
      1 - ((g : ℤ) - 1) * (gVal g ((n % g ^ B) / g ^ r) : ℤ) := by
  have hB_pos : 0 < g ^ B := pow_pos (by omega) B
  have hr_pos : 0 < g ^ r := pow_pos (by omega) r
  have hle_n : g ^ r ≤ n := le_trans hge (Nat.mod_le n (g ^ B))
  have hdiv_eq : (n - g ^ r) / g ^ B = n / g ^ B := by
    have hn_eq : n = g ^ B * (n / g ^ B) + n % g ^ B := (Nat.div_add_mod n (g ^ B)).symm
    have hsub : n - g ^ r = g ^ B * (n / g ^ B) + (n % g ^ B - g ^ r) := by omega
    have hlt_B : n % g ^ B - g ^ r < g ^ B := by have := Nat.mod_lt n hB_pos; omega
    rw [hsub, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hlt_B, add_zero]
  have hmod_eq : (n - g ^ r) % g ^ B = n % g ^ B - g ^ r := by
    have hn_eq : n = g ^ B * (n / g ^ B) + n % g ^ B := (Nat.div_add_mod n (g ^ B)).symm
    have hsub : n - g ^ r = g ^ B * (n / g ^ B) + (n % g ^ B - g ^ r) := by omega
    have hlt_B : n % g ^ B - g ^ r < g ^ B := by have := Nat.mod_lt n hB_pos; omega
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_B]
  refine ⟨hdiv_eq, ?_⟩
  rw [← digitSumBlock_mod g B n hg, ← digitSumBlock_mod g B (n - g ^ r) hg, hmod_eq]
  set N := n % g ^ B
  have hN_lt : N < g ^ B := Nat.mod_lt n hB_pos
  rw [digitSumBlock_split g r B N (le_of_lt hrB),
      digitSumBlock_split g r B (N - g ^ r) (le_of_lt hrB)]
  have hq_ge : 1 ≤ N / g ^ r := (Nat.le_div_iff_mul_le hr_pos).2 (by simpa using hge)
  have hsub_N : N - g ^ r = g ^ r * (N / g ^ r - 1) + N % g ^ r := by
    have hN_eq : N = g ^ r * (N / g ^ r) + N % g ^ r := (Nat.div_add_mod N (g ^ r)).symm
    have hmul : g ^ r * (N / g ^ r) = g ^ r * (N / g ^ r - 1) + g ^ r := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hq_ge]
    omega
  have hlo : digitSumBlock g r (N - g ^ r) = digitSumBlock g r N := by
    rw [← digitSumBlock_mod g r (N - g ^ r) hg, ← digitSumBlock_mod g r N hg, hsub_N,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt N hr_pos)]
  have hhi_div : (N - g ^ r) / g ^ r = N / g ^ r - 1 := by
    rw [hsub_N, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt (Nat.mod_lt N hr_pos), add_zero]
  rw [hlo, hhi_div]
  have hq_lt : N / g ^ r < g ^ (B - r) := by
    rw [Nat.div_lt_iff_lt_mul hr_pos, ← pow_add, Nat.sub_add_cancel (le_of_lt hrB)]
    exact hN_lt
  have hq1_lt : N / g ^ r - 1 < g ^ (B - r) := lt_of_le_of_lt (Nat.sub_le _ _) hq_lt
  rw [← digits_sum_eq_digitSumBlock g (B - r) (N / g ^ r) hg hq_lt,
      ← digits_sum_eq_digitSumBlock g (B - r) (N / g ^ r - 1) hg hq1_lt]
  have hds := digits_sum_sub_one g (N / g ^ r) hg hq_ge
  simp only [Nat.cast_add]
  linarith

/-! ### Target 1: Q054 Lemma 2.1 (Universal Exact ±(g-1) Borrow-Free Perturbation) -/

/-- Helper: adding `g ^ (T - 1)` when digit `T - 1` is strictly less than `g - 1` (no carry). -/
lemma add_pow_no_carry (g B T n : ℕ) (hg : 2 ≤ g) (hT : 1 ≤ T) (hTB : T ≤ B)
    (hlt : n % g ^ T < (g - 1) * g ^ (T - 1)) :
    (n + g ^ (T - 1)) / g ^ B = n / g ^ B ∧
    ((digitSumBlock g B (n + g ^ (T - 1)) : ℤ) - (digitSumBlock g B n : ℤ)) = 1 := by
  have hT_pos : 0 < g ^ T := pow_pos (by omega) T
  have hT1_pos : 0 < g ^ (T - 1) := pow_pos (by omega) (T - 1)
  have hB_pos : 0 < g ^ B := pow_pos (by omega) B
  have hpowT : g ^ T = g * g ^ (T - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hT, pow_succ']
  have hsum_lt_T : n % g ^ T + g ^ (T - 1) < g ^ T := by
    have : (g - 1) * g ^ (T - 1) + g ^ (T - 1) = g * g ^ (T - 1) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ g)]
    omega
  have hdivT : (n + g ^ (T - 1)) / g ^ T = n / g ^ T := by
    have hn_eq : n = g ^ T * (n / g ^ T) + n % g ^ T := (Nat.div_add_mod n (g ^ T)).symm
    have hadd : n + g ^ (T - 1) = g ^ T * (n / g ^ T) + (n % g ^ T + g ^ (T - 1)) := by omega
    rw [hadd, Nat.mul_add_div hT_pos, Nat.div_eq_of_lt hsum_lt_T, add_zero]
  have hdivB : (n + g ^ (T - 1)) / g ^ B = n / g ^ B := by
    have hB : g ^ B = g ^ T * g ^ (B - T) := by
      rw [← pow_add, Nat.add_sub_of_le hTB]
    rw [hB, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdivT]
  refine ⟨hdivB, ?_⟩
  rw [digitSumBlock_split g T B (n + g ^ (T - 1)) hTB,
      digitSumBlock_split g T B n hTB, hdivT]
  have hmodT : (n + g ^ (T - 1)) % g ^ T = n % g ^ T + g ^ (T - 1) := by
    have hn_eq : n = g ^ T * (n / g ^ T) + n % g ^ T := (Nat.div_add_mod n (g ^ T)).symm
    have hadd : n + g ^ (T - 1) = g ^ T * (n / g ^ T) + (n % g ^ T + g ^ (T - 1)) := by omega
    rw [hadd, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum_lt_T]
  rw [← digitSumBlock_mod g T (n + g ^ (T - 1)) hg, ← digitSumBlock_mod g T n hg, hmodT]
  rw [digitSumBlock_split g (T - 1) T (n % g ^ T + g ^ (T - 1)) (Nat.sub_le T 1),
      digitSumBlock_split g (T - 1) T (n % g ^ T) (Nat.sub_le T 1)]
  have hlo : digitSumBlock g (T - 1) (n % g ^ T + g ^ (T - 1)) = digitSumBlock g (T - 1) (n % g ^ T) := by
    rw [← digitSumBlock_mod g (T - 1) (n % g ^ T + g ^ (T - 1)) hg,
        ← digitSumBlock_mod g (T - 1) (n % g ^ T) hg, Nat.add_mod_right]
  have hTsub : T - (T - 1) = 1 := by omega
  rw [hlo, hTsub]
  simp only [digitSumBlock, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.div_one]
  have hdig_lt : (n % g ^ T) / g ^ (T - 1) < g - 1 := by
    rw [Nat.div_lt_iff_lt_mul hT1_pos]
    exact hlt
  have hdiv_add : (n % g ^ T + g ^ (T - 1)) / g ^ (T - 1) = (n % g ^ T) / g ^ (T - 1) + 1 := by
    rw [Nat.add_div_right _ hT1_pos]
  rw [hdiv_add, Nat.mod_eq_of_lt (by omega : (n % g ^ T) / g ^ (T - 1) + 1 < g),
      Nat.mod_eq_of_lt (by omega : (n % g ^ T) / g ^ (T - 1) < g)]
  push_cast
  ring

/-- Helper: adding `g ^ (T - 1)` when digit `T - 1` is `g - 1` and digit `T` is `0` (single carry). -/
lemma add_pow_single_carry (g B T n : ℕ) (hg : 2 ≤ g) (hT : 1 ≤ T) (hTB : T + 1 ≤ B)
    (hge : (g - 1) * g ^ (T - 1) ≤ n % g ^ T)
    (hdigT : (n / g ^ T) % g = 0) :
    (n + g ^ (T - 1)) / g ^ B = n / g ^ B ∧
    ((digitSumBlock g B (n + g ^ (T - 1)) : ℤ) - (digitSumBlock g B n : ℤ)) = 1 - ((g : ℤ) - 1) := by
  have hT_pos : 0 < g ^ T := pow_pos (by omega) T
  have hT1_pos : 0 < g ^ (T - 1) := pow_pos (by omega) (T - 1)
  have hTsucc_pos : 0 < g ^ (T + 1) := pow_pos (by omega) (T + 1)
  have hpowT : g ^ T = g * g ^ (T - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hT, pow_succ']
  have hrem_lt : n % g ^ T - (g - 1) * g ^ (T - 1) < g ^ (T - 1) := by
    have hlt := Nat.mod_lt n hT_pos
    have : (g - 1) * g ^ (T - 1) + g ^ (T - 1) = g * g ^ (T - 1) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ g)]
    omega
  have hdivT : (n + g ^ (T - 1)) / g ^ T = n / g ^ T + 1 := by
    have hn_eq : n = g ^ T * (n / g ^ T) + n % g ^ T := (Nat.div_add_mod n (g ^ T)).symm
    have hsum : n % g ^ T + g ^ (T - 1) = g ^ T + (n % g ^ T - (g - 1) * g ^ (T - 1)) := by
      have : (g - 1) * g ^ (T - 1) + g ^ (T - 1) = g * g ^ (T - 1) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ g)]
      omega
    have hadd : n + g ^ (T - 1) = g ^ T * (n / g ^ T + 1) + (n % g ^ T - (g - 1) * g ^ (T - 1)) := by
      nlinarith
    rw [hadd, Nat.mul_add_div hT_pos,
        Nat.div_eq_of_lt (lt_of_lt_of_le hrem_lt (Nat.le_trans (Nat.le_refl _) (by nlinarith))),
        add_zero]
  have hdivT1 : (n + g ^ (T - 1)) / g ^ (T + 1) = n / g ^ (T + 1) := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdivT]
    have hq_eq : n / g ^ T = g * ((n / g ^ T) / g) + 0 := by
      have := (Nat.div_add_mod (n / g ^ T) g).symm
      rw [hdigT] at this
      exact this
    have hadd1 : n / g ^ T + 1 = g * ((n / g ^ T) / g) + 1 := by omega
    rw [hadd1, Nat.mul_add_div (by omega : 0 < g), Nat.div_eq_of_lt (by omega : 1 < g), add_zero]
  have hdivB : (n + g ^ (T - 1)) / g ^ B = n / g ^ B := by
    have hB : g ^ B = g ^ (T + 1) * g ^ (B - (T + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hTB]
    rw [hB, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdivT1]
  refine ⟨hdivB, ?_⟩
  rw [digitSumBlock_split g (T + 1) B (n + g ^ (T - 1)) hTB,
      digitSumBlock_split g (T + 1) B n hTB, hdivT1]
  rw [digitSumBlock_succ g T (n + g ^ (T - 1)), digitSumBlock_succ g T n, hdivT]
  have hdigT' : (n / g ^ T + 1) % g = 1 := by
    rw [Nat.add_mod, hdigT, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hdigT, hdigT']
  rw [digitSumBlock_split g (T - 1) T (n + g ^ (T - 1)) (Nat.sub_le T 1),
      digitSumBlock_split g (T - 1) T n (Nat.sub_le T 1)]
  have hlo : digitSumBlock g (T - 1) (n + g ^ (T - 1)) = digitSumBlock g (T - 1) n := by
    rw [← digitSumBlock_mod g (T - 1) (n + g ^ (T - 1)) hg,
        ← digitSumBlock_mod g (T - 1) n hg, Nat.add_mod_right]
  have hTsub : T - (T - 1) = 1 := by omega
  rw [hlo, hTsub]
  simp only [digitSumBlock, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.div_one]
  have hdig_T1 : (n / g ^ (T - 1)) % g = g - 1 := by
    have h1 : (n / g ^ (T - 1)) % g = (n % g ^ T) / g ^ (T - 1) := by
      rw [hpowT, mul_comm, ← Nat.mod_mul_right_div_self]
    rw [h1]
    have hlt := Nat.mod_lt n hT_pos
    have hge' : g - 1 ≤ (n % g ^ T) / g ^ (T - 1) := (Nat.le_div_iff_mul_le hT1_pos).2 hge
    have hlt' : (n % g ^ T) / g ^ (T - 1) < g := by
      rw [Nat.div_lt_iff_lt_mul hT1_pos, ← hpowT]
      exact hlt
    omega
  have hdig_T1' : ((n + g ^ (T - 1)) / g ^ (T - 1)) % g = 0 := by
    rw [Nat.add_div_right _ hT1_pos, Nat.add_mod, hdig_T1,
        Nat.mod_eq_of_lt (by omega : 1 < g), Nat.sub_add_cancel (by omega : 1 ≤ g), Nat.mod_self]
  rw [hdig_T1, hdig_T1']
  push_cast [Nat.cast_sub (by omega : 1 ≤ g)]
  ring

/--
**Q054 Lemma 2.1 (Universal Exact `±(g - 1)` Borrow-Free Perturbation).**
Formalizes every claim (admissibility, identical outgoing carries, pointwise digit-sum change,
and exact alternating sum `(-1)^{k'+1}(g - 1)`) for all `g ≥ 2`, `k' ≥ 1`, and arbitrary
jointly active `(w, d)` and incoming carries `c_in`.
-/
theorem q054_lemma_2_1
    (g k' r₀ L₀ t₀ T B a_w a_d w_hi d_hi : ℕ)
    (hg : 2 ≤ g) (hk' : 1 ≤ k')
    (hr₀ : k' + 3 ≤ g ^ r₀) (hL₀ : k' + 1 ≤ g ^ L₀)
    (ht₀ : t₀ = r₀ + L₀) (hT : T = t₀ + 4) (hB : B = T + r₀ + 1)
    (haw_lo : g ^ t₀ ≤ a_w) (haw_hi : a_w < g ^ (t₀ + 1))
    (had_lo : g ^ t₀ ≤ a_d) (had_hi : a_d < g ^ (t₀ + 1))
    (hw_dvd : g ^ T ∣ w_hi) (hd_dvd : g ^ T ∣ d_hi)
    (hw_lt : w_hi + a_w < g ^ B) (hd_lt : d_hi + a_d < g ^ B)
    (c_in : (Fin (k' + 2) → Bool) → ℕ) (hc_in : ∀ e, c_in e ≤ k' + 2) :
    let w := w_hi + a_w
    let d := d_hi + a_d
    let w_T := (w / g ^ T) % g
    let d_T := (d / g ^ T) % g
    let x_T := (g - (w_T + d_T) % g) % g
    let x_lo := (g - 1) * g ^ (T - 1) - (a_w + a_d) - k' * g ^ r₀
    let x := x_T * g ^ T + x_lo
    let x' := x + g ^ (T - 1)
    let ep_wt : (Fin (k' + 2) → Bool) → ℕ :=
      fun e => ∑ i : Fin k', if e ⟨i.1, by omega⟩ then 1 else 0
    let S : (Fin (k' + 2) → Bool) → ℕ :=
      fun e =>
        x + ep_wt e * g ^ r₀
          + (if e ⟨k', by omega⟩ then w else 0)
          + (if e ⟨k' + 1, by omega⟩ then d else 0)
          + c_in e
    let S' : (Fin (k' + 2) → Bool) → ℕ := fun e => S e + g ^ (T - 1)
    -- (0) Admissibility
    (0 < x_lo ∧ x_lo < (g - 1) * g ^ (T - 1) ∧ x < g ^ B ∧ x' < g ^ B) ∧
    -- (i) Identical outgoing carries across B
    (∀ e, S e / g ^ B = S' e / g ^ B) ∧
    -- (ii) Pointwise digit-sum difference on [0, B)
    (∀ e, ((digitSumBlock g B (S' e) : ℤ) - (digitSumBlock g B (S e) : ℤ)) =
      1 - if e = (fun _ => true) then (g : ℤ) - 1 else 0) ∧
    -- (iii) Exact alternating sum
    (∑ e : Fin (k' + 2) → Bool,
      (-1 : ℤ) ^ (boolWeight e) *
        ((digitSumBlock g B (S' e) : ℤ) - (digitSumBlock g B (S e) : ℤ))) =
      (-1 : ℤ) ^ (k' + 1) * ((g : ℤ) - 1) := by
  intro w d w_T d_T x_T x_lo x x' ep_wt S S'
  -- Basic parameter inequalities
  have hr₀_pos : 1 ≤ r₀ := by
    by_contra h
    have hr0 : r₀ = 0 := by omega
    subst hr0
    simp at hr₀
  have hT_ge4 : 4 ≤ T := by omega
  have hT1_eq : T - 1 = t₀ + 3 := by omega
  have hTB_ge : T + 1 ≤ B := by omega
  have hpow_r0_lt_t0 : k' * g ^ r₀ < g ^ t₀ := by
    rw [ht₀, pow_add, mul_comm (g ^ r₀) (g ^ L₀)]
    exact Nat.mul_lt_mul_of_pos_right (by omega : k' < g ^ L₀) (pow_pos (by omega) r₀)
  have hsum_lt_T1 : a_w + a_d + k' * g ^ r₀ < (g - 1) * g ^ (T - 1) := by
    have hpow1 : g ^ (T - 1) = g ^ 2 * g ^ (t₀ + 1) := by
      rw [← pow_add, hT1_eq]; congr 1; omega
    have hpow2 : g ^ (t₀ + 1) = g * g ^ t₀ := by rw [pow_succ']
    have h1 : a_w + a_d + k' * g ^ r₀ < 2 * g ^ (t₀ + 1) + g ^ t₀ := by
      linarith [haw_hi, had_hi, hpow_r0_lt_t0]
    have h2 : 2 * g ^ (t₀ + 1) + g ^ t₀ ≤ (g - 1) * g ^ (T - 1) := by
      rw [hpow1, hpow2]
      have hg_sq : 2 * g + 1 ≤ (g - 1) * (g ^ 2 * g) := by
        rcases eq_or_lt_of_le hg with rfl | hg3
        · decide
        · have hge2 : 2 ≤ g - 1 := by omega
          have hgsq : 9 ≤ g ^ 2 := by nlinarith
          have h3 : 2 * (9 * g) ≤ (g - 1) * (g ^ 2 * g) := by
            exact Nat.mul_le_mul hge2 (Nat.mul_le_mul_right g hgsq)
          omega
      have hgt0 : 0 < g ^ t₀ := pow_pos (by omega) t₀
      calc 2 * (g * g ^ t₀) + g ^ t₀ = (2 * g + 1) * g ^ t₀ := by ring
        _ ≤ (g - 1) * (g ^ 2 * g) * g ^ t₀ := Nat.mul_le_mul_right _ hg_sq
        _ = (g - 1) * (g ^ 2 * (g * g ^ t₀)) := by ring
    omega
  have hxlo_pos : 0 < x_lo := by
    dsimp only [x_lo]
    omega
  have hxlo_lt : x_lo < (g - 1) * g ^ (T - 1) := by
    dsimp only [x_lo]
    have : 0 < a_w + a_d := by
      have : 0 < g ^ t₀ := pow_pos (by omega) t₀
      omega
    omega
  have hxT_lt : x_T < g := Nat.mod_lt _ (by omega)
  have hpowT : g ^ T = g * g ^ (T - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ T), pow_succ']
  have hxlo_plus_lt : x_lo + g ^ (T - 1) < g ^ T := by
    have : (g - 1) * g ^ (T - 1) + g ^ (T - 1) = g * g ^ (T - 1) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ g)]
    omega
  have hx'_lt_B : x' < g ^ B := by
    have h1 : x' < g * g ^ T := by
      dsimp only [x', x]
      have : x_T * g ^ T + x_lo + g ^ (T - 1) < (x_T + 1) * g ^ T := by
        rw [Nat.succ_mul]
        omega
      have : (x_T + 1) * g ^ T ≤ g * g ^ T := Nat.mul_le_mul_right _ hxT_lt
      omega
    have h2 : g * g ^ T ≤ g ^ B := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hx_lt_B : x < g ^ B := by
    dsimp only [x'] at hx'_lt_B
    omega
  -- Pointwise analysis for every vertex e
  have hpt : ∀ e : Fin (k' + 2) → Bool,
      S e / g ^ B = S' e / g ^ B ∧
      ((digitSumBlock g B (S' e) : ℤ) - (digitSumBlock g B (S e) : ℤ)) =
        1 - if e = (fun _ => true) then (g : ℤ) - 1 else 0 := by
    intro e
    -- Compute S e mod g ^ T
    have hw_mod : w % g ^ T = a_w := by
      dsimp only [w]
      obtain ⟨q_w, hqw⟩ := hw_dvd
      rw [hqw, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le haw_hi (Nat.pow_le_pow_right (by omega) (by omega)))]
    have hd_mod : d % g ^ T = a_d := by
      dsimp only [d]
      obtain ⟨q_d, hqd⟩ := hd_dvd
      rw [hqd, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le had_hi (Nat.pow_le_pow_right (by omega) (by omega)))]
    have hep_le : ep_wt e ≤ k' := by
      dsimp only [ep_wt]
      calc ∑ i : Fin k', (if e ⟨i.1, by omega⟩ then 1 else 0)
          ≤ ∑ _i : Fin k', 1 := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
        _ = k' := by simp
    have hlow_sum_lt :
        x_lo + ep_wt e * g ^ r₀ + (if e ⟨k', by omega⟩ then a_w else 0) +
          (if e ⟨k' + 1, by omega⟩ then a_d else 0) + c_in e < g ^ T := by
      have h1 : x_lo + ep_wt e * g ^ r₀ + (if e ⟨k', by omega⟩ then a_w else 0) +
          (if e ⟨k' + 1, by omega⟩ then a_d else 0) ≤ (g - 1) * g ^ (T - 1) := by
        dsimp only [x_lo]
        have h_ep : ep_wt e * g ^ r₀ ≤ k' * g ^ r₀ := Nat.mul_le_mul_right _ hep_le
        have h_w : (if e ⟨k', by omega⟩ then a_w else 0) ≤ a_w := by split_ifs <;> omega
        have h_d : (if e ⟨k' + 1, by omega⟩ then a_d else 0) ≤ a_d := by split_ifs <;> omega
        omega
      have hc : c_in e < g ^ (T - 1) := by
        have hc1 : c_in e < g ^ r₀ := lt_of_le_of_lt (hc_in e) (by omega)
        exact lt_of_lt_of_le hc1 (Nat.pow_le_pow_right (by omega) (by omega))
      have : (g - 1) * g ^ (T - 1) + g ^ (T - 1) = g * g ^ (T - 1) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ g)]
      omega
    have hS_decomp :
        S e = g ^ T * (x_T + (if e ⟨k', by omega⟩ then w_hi / g ^ T else 0) +
                (if e ⟨k' + 1, by omega⟩ then d_hi / g ^ T else 0)) +
              (x_lo + ep_wt e * g ^ r₀ + (if e ⟨k', by omega⟩ then a_w else 0) +
                (if e ⟨k' + 1, by omega⟩ then a_d else 0) + c_in e) := by
      dsimp only [S, x, w, d]
      obtain ⟨qw, hqw⟩ := hw_dvd
      obtain ⟨qd, hqd⟩ := hd_dvd
      have hqw' : w_hi / g ^ T = qw := by
        rw [hqw, Nat.mul_div_cancel_left _ (pow_pos (by omega) T)]
      have hqd' : d_hi / g ^ T = qd := by
        rw [hqd, Nat.mul_div_cancel_left _ (pow_pos (by omega) T)]
      rw [hqw', hqd', hqw, hqd]
      split_ifs <;> ring
    have hS_modT :
        S e % g ^ T =
          x_lo + ep_wt e * g ^ r₀ + (if e ⟨k', by omega⟩ then a_w else 0) +
            (if e ⟨k' + 1, by omega⟩ then a_d else 0) + c_in e := by
      rw [hS_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow_sum_lt]
    by_cases hall : e = (fun _ => true)
    · -- Case e = 1
      subst hall
      simp only [↓reduceIte]
      have hep_eq : ep_wt (fun _ => true) = k' := by simp [ep_wt]
      have hge : (g - 1) * g ^ (T - 1) ≤ S (fun _ => true) % g ^ T := by
        rw [hS_modT, hep_eq]
        simp only [↓reduceIte, x_lo]
        omega
      have hdigT : (S (fun _ => true) / g ^ T) % g = 0 := by
        rw [hS_decomp, Nat.mul_add_div (pow_pos (by omega) T),
            Nat.div_eq_of_lt hlow_sum_lt, add_zero]
        simp only [↓reduceIte]
        have hwT_eq : (w_hi / g ^ T) % g = w_T := by
          dsimp only [w_T, w]
          obtain ⟨qw, hqw⟩ := hw_dvd
          rw [hqw, Nat.mul_add_div (pow_pos (by omega) T),
              Nat.div_eq_of_lt (lt_of_lt_of_le haw_hi (Nat.pow_le_pow_right (by omega) (by omega))),
              add_zero, Nat.mul_div_cancel_left _ (pow_pos (by omega) T)]
        have hdT_eq : (d_hi / g ^ T) % g = d_T := by
          dsimp only [d_T, d]
          obtain ⟨qd, hqd⟩ := hd_dvd
          rw [hqd, Nat.mul_add_div (pow_pos (by omega) T),
              Nat.div_eq_of_lt (lt_of_lt_of_le had_hi (Nat.pow_le_pow_right (by omega) (by omega))),
              add_zero, Nat.mul_div_cancel_left _ (pow_pos (by omega) T)]
        have hmod_add : (x_T + w_hi / g ^ T + d_hi / g ^ T) % g =
            (x_T + (w_T + d_T) % g) % g := by
          rw [add_assoc, Nat.add_mod, Nat.add_mod (w_hi / g ^ T), hwT_eq, hdT_eq, ← Nat.add_mod]
          rw [Nat.add_mod x_T, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod_add]
        dsimp only [x_T]
        have hlt_g : (w_T + d_T) % g < g := Nat.mod_lt _ (by omega)
        by_cases h0 : (w_T + d_T) % g = 0
        · simp [h0]
        · rw [Nat.mod_eq_of_lt (by omega : g - (w_T + d_T) % g < g),
              Nat.sub_add_cancel (le_of_lt hlt_g), Nat.mod_self]
      have hres := add_pow_single_carry g B T (S (fun _ => true)) hg (by omega) hTB_ge hge hdigT
      exact ⟨hres.1.symm, hres.2⟩
    · -- Case e ≠ 1
      simp only [hall, ↓reduceIte, sub_zero]
      have hdrop :
          ep_wt e * g ^ r₀ + (if e ⟨k', by omega⟩ then a_w else 0) +
            (if e ⟨k' + 1, by omega⟩ then a_d else 0) + g ^ r₀ ≤
          k' * g ^ r₀ + a_w + a_d := by
        have hex : ∃ idx : Fin (k' + 2), e idx = false := by
          by_contra h
          push Not at h
          apply hall
          funext i
          cases hbi : e i
          · exact absurd hbi (h i)
          · rfl
        obtain ⟨idx, hidx⟩ := hex
        have hgr0_le_aw : g ^ r₀ ≤ a_w := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) haw_lo
        have hgr0_le_ad : g ^ r₀ ≤ a_d := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) had_lo
        by_cases h1 : idx.1 < k'
        · have hep_lt : ep_wt e + 1 ≤ k' := by
            dsimp only [ep_wt]
            let j : Fin k' := ⟨idx.1, h1⟩
            have hj : (if e ⟨j.1, by omega⟩ then 1 else 0) = 0 := by
              have : (⟨j.1, by omega⟩ : Fin (k' + 2)) = idx := Fin.ext rfl
              rw [this, hidx]; rfl
            have hsum_split :
                ∑ i : Fin k', (if e ⟨i.1, by omega⟩ then 1 else 0) =
                (if e ⟨j.1, by omega⟩ then 1 else 0) +
                ∑ i ∈ Finset.univ.erase j, (if e ⟨i.1, by omega⟩ then 1 else 0) :=
              (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
            rw [hsum_split, hj, zero_add]
            have hle : ∑ i ∈ Finset.univ.erase j, (if e ⟨i.1, by omega⟩ then 1 else 0) ≤ k' - 1 := by
              calc ∑ i ∈ Finset.univ.erase j, (if e ⟨i.1, by omega⟩ then 1 else 0)
                  ≤ ∑ _i ∈ Finset.univ.erase j, 1 := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
                _ = k' - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
            omega
          have hmul : (ep_wt e + 1) * g ^ r₀ ≤ k' * g ^ r₀ := Nat.mul_le_mul_right _ hep_lt
          have h_w : (if e ⟨k', by omega⟩ then a_w else 0) ≤ a_w := by split_ifs <;> omega
          have h_d : (if e ⟨k' + 1, by omega⟩ then a_d else 0) ≤ a_d := by split_ifs <;> omega
          rw [Nat.succ_mul] at hmul
          omega
        · by_cases h2 : idx.1 = k'
          · have hfalse : e ⟨k', by omega⟩ = false := by
              have : (⟨k', by omega⟩ : Fin (k' + 2)) = idx := Fin.ext h2.symm
              rw [this, hidx]
            rw [hfalse]
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            have h_ep : ep_wt e * g ^ r₀ ≤ k' * g ^ r₀ := Nat.mul_le_mul_right _ hep_le
            have h_d : (if e ⟨k' + 1, by omega⟩ then a_d else 0) ≤ a_d := by split_ifs <;> omega
            omega
          · have h3 : idx.1 = k' + 1 := by omega
            have hfalse : e ⟨k' + 1, by omega⟩ = false := by
              have : (⟨k' + 1, by omega⟩ : Fin (k' + 2)) = idx := Fin.ext h3.symm
              rw [this, hidx]
            rw [hfalse]
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            have h_ep : ep_wt e * g ^ r₀ ≤ k' * g ^ r₀ := Nat.mul_le_mul_right _ hep_le
            have h_w : (if e ⟨k', by omega⟩ then a_w else 0) ≤ a_w := by split_ifs <;> omega
            omega
      have hlt : S e % g ^ T < (g - 1) * g ^ (T - 1) := by
        rw [hS_modT]
        have hc : c_in e < g ^ r₀ := lt_of_le_of_lt (hc_in e) (by omega)
        dsimp only [x_lo]
        omega
      have hres := add_pow_no_carry g B T (S e) hg (by omega) (by omega) hlt
      exact ⟨hres.1.symm, hres.2⟩
  -- Assemble all four claims
  refine ⟨⟨hxlo_pos, hxlo_lt, hx_lt_B, hx'_lt_B⟩, fun e => (hpt e).1, fun e => (hpt e).2, ?_⟩
  have hsum :
      ∑ e : Fin (k' + 2) → Bool,
        (-1 : ℤ) ^ (boolWeight e) *
          ((digitSumBlock g B (S' e) : ℤ) - (digitSumBlock g B (S e) : ℤ)) =
      ∑ e : Fin (k' + 2) → Bool,
        ((-1 : ℤ) ^ (boolWeight e) -
          (if e = (fun _ => true) then (-1 : ℤ) ^ (boolWeight e) * ((g : ℤ) - 1) else 0)) := by
    refine Finset.sum_congr rfl ?_
    intro e _
    rw [(hpt e).2]
    split_ifs <;> ring
  rw [hsum, Finset.sum_sub_distrib, sum_alternating_bool (by omega : 1 ≤ k' + 2),
      zero_sub, Finset.sum_ite_eq' Finset.univ (fun _ => true)]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hw_all : boolWeight (fun _ : Fin (k' + 2) => true) = k' + 2 := by
    simp [boolWeight]
  rw [hw_all, pow_succ]
  ring

/-! ### Target 2: Q054 Theorem 1.1 (Exact Borrow Formula for the `-g^{r₀}` Shift) -/

/--
**Q054 Theorem 1.1 (Exact Borrow Formula for the `-g^{r₀}` Shift).**
For any `g ≥ 2`, `k' ≥ 1`, `r₀ < B`, and any family `S : (Fin (k' + 2) → Bool) → ℕ`
satisfying `g ^ r₀ ≤ S e % g ^ B` for all `e` (in particular, the `Q044` `-g^{r₀}` shift
family), the outgoing carries across `B` agree identically and the alternating digit-sum
difference equals `-(g - 1) * ∑ e, (-1)^{|e|} v_g(⌊(S(e) mod g^B) / g^{r₀}⌋)`.
-/
theorem q054_theorem_1_1
    (g k' r₀ B : ℕ) (hg : 2 ≤ g) (hrB : r₀ < B)
    (S : (Fin (k' + 2) → Bool) → ℕ)
    (hge : ∀ e, g ^ r₀ ≤ S e % g ^ B) :
    (∀ e, (S e - g ^ r₀) / g ^ B = S e / g ^ B) ∧
    (∑ e : Fin (k' + 2) → Bool,
      (-1 : ℤ) ^ (boolWeight e) *
        ((digitSumBlock g B (S e) : ℤ) - (digitSumBlock g B (S e - g ^ r₀) : ℤ))) =
      -((g : ℤ) - 1) *
        ∑ e : Fin (k' + 2) → Bool,
          (-1 : ℤ) ^ (boolWeight e) * (gVal g ((S e % g ^ B) / g ^ r₀) : ℤ) := by
  have hpt : ∀ e, (S e - g ^ r₀) / g ^ B = S e / g ^ B ∧
      ((digitSumBlock g B (S e) : ℤ) - (digitSumBlock g B (S e - g ^ r₀) : ℤ)) =
        1 - ((g : ℤ) - 1) * (gVal g ((S e % g ^ B) / g ^ r₀) : ℤ) :=
    fun e => digitSumBlock_sub_pow_eq g B r₀ (S e) hg hrB (hge e)
  refine ⟨fun e => (hpt e).1, ?_⟩
  have hsum :
      ∑ e : Fin (k' + 2) → Bool,
        (-1 : ℤ) ^ (boolWeight e) *
          ((digitSumBlock g B (S e) : ℤ) - (digitSumBlock g B (S e - g ^ r₀) : ℤ)) =
      ∑ e : Fin (k' + 2) → Bool,
        ((-1 : ℤ) ^ (boolWeight e) -
          ((g : ℤ) - 1) * ((-1 : ℤ) ^ (boolWeight e) * (gVal g ((S e % g ^ B) / g ^ r₀) : ℤ))) := by
    refine Finset.sum_congr rfl ?_
    intro e _
    rw [(hpt e).2]
    ring
  rw [hsum, Finset.sum_sub_distrib, sum_alternating_bool (by omega : 1 ≤ k' + 2),
      zero_sub, ← Finset.mul_sum]
  ring

end DigitSums.S004BorrowFreeShift

#print axioms DigitSums.S004BorrowFreeShift.digitSumBlock_eq_digits_sum_mod
#print axioms DigitSums.S004BorrowFreeShift.digitSumBlock_sub_pow_eq
#print axioms DigitSums.S004BorrowFreeShift.q054_lemma_2_1
#print axioms DigitSums.S004BorrowFreeShift.q054_theorem_1_1
