/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Paper D2 §4.1 (Task L023, defect fix for `PrimeZeta2Cert`):
- Unconditional proof inside Lean of the true prime-zeta bound
  `sigmaGt 2 = ∑_{p > 2} p^{-2} ≤ 2022475 / 10^7 = 0.2022475`
  via the exact Euler-product identity on `2 :: primes719` (`q ≤ 719`) and `hasSum_zeta_two`,
  with outward-rounded scale-`10^12` integer arithmetic checked by `decide` (zero hypotheses!).
- Re-verified `midBlocks` (`1500 ≤ ℓ ≤ 4095`) and `scanBlocks` (`685 ≤ ℓ ≤ 1499`) with the
  true constant `202247500 / 10^9`: every single block survives (`m > 0` for `ℓ ≥ 685`,
  `ρ ≥ 0.0906` for `ℓ ≥ 703`).
- Unconditional `lem_e42_margins_ge1500` (zero hypotheses), and `lem_e42_margins`,
  `thm_e42_threshold_shape_a`, `thm_e42_threshold_shape_b`, `e46_handoff` with `PrimeZeta2Cert`
  completely eliminated.
-/
import DigitSums.D2E42Margins

set_option autoImplicit false

namespace DigitSums.D2E42Margins2

open Finset Real BigOperators
open DigitSums DigitSums.D2Explicit DigitSums.D2Explicit2 DigitSums.D2Margins DigitSums.D2E42Margins

/-! ## 1. Unconditional Euler-product upper bound on `sigmaGt 2 = ∑_{p > 2} p^{-2}` -/

/-- Filtered zeta sum `∑'_{n ≥ 1, ∀ q ∈ L, ¬ q ∣ n} 1 / n²`. -/
noncomputable def zetaFiltered (L : List ℕ) : ℝ :=
  ∑' n : ℕ, if 1 ≤ n ∧ ∀ q ∈ L, ¬ q ∣ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0

private lemma summable_zetaFiltered (L : List ℕ) :
    Summable (fun n : ℕ => if 1 ≤ n ∧ ∀ q ∈ L, ¬ q ∣ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) := by
  refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
    (fun n => by split_ifs <;> [exact le_refl _; positivity])
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))

private lemma zetaFiltered_nil : zetaFiltered [] = Real.pi ^ 2 / 6 := by
  unfold zetaFiltered
  rw [← hasSum_zeta_two.tsum_eq]
  refine tsum_congr fun n => ?_
  rcases n with _ | n
  · simp
  · simp

private lemma zetaFiltered_cons {q : ℕ} {tl : List ℕ}
    (hq : q.Prime) (htl : ∀ r ∈ tl, r.Prime) (hnot : q ∉ tl) :
    zetaFiltered (q :: tl) = (1 - (1 : ℝ) / (q : ℝ) ^ 2) * zetaFiltered tl := by
  set f : ℕ → ℝ := fun n => if 1 ≤ n ∧ ∀ r ∈ tl, ¬ r ∣ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0
  set g : ℕ → ℝ := fun n => if 1 ≤ n ∧ ∀ r ∈ q :: tl, ¬ r ∣ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0
  set h : ℕ → ℝ := fun n => if 1 ≤ n ∧ q ∣ n ∧ ∀ r ∈ tl, ¬ r ∣ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0
  have hsg : Summable g := summable_zetaFiltered (q :: tl)
  have hsh : Summable h := by
    refine Summable.of_nonneg_of_le (fun n => by dsimp [h]; split_ifs <;> positivity)
      (fun n => by dsimp [h]; split_ifs <;> [exact le_refl _; positivity])
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  have hsplit : ∀ n, f n = g n + h n := fun n => by
    dsimp only [f, g, h]
    by_cases h1 : 1 ≤ n
    · by_cases h2 : ∀ r ∈ tl, ¬ r ∣ n
      · by_cases h3 : q ∣ n
        · simp [h1, h3]
        · simp [h1, h3, h2]
      · simp [h1, h2]
    · simp [h1]
  have hsum_add : zetaFiltered tl = zetaFiltered (q :: tl) + ∑' n, h n := by
    change ∑' n, f n = ∑' n, g n + ∑' n, h n
    rw [← hsg.tsum_add hsh]
    exact tsum_congr hsplit
  have hmul_sum : ∑' n, h n = (1 / (q : ℝ) ^ 2) * zetaFiltered tl := by
    have hinj : Function.Injective (fun m : ℕ => q * m) := fun m₁ m₂ hm =>
      Nat.eq_of_mul_eq_mul_left hq.pos hm
    have hsupp : Function.support h ⊆ Set.range (fun m : ℕ => q * m) := by
      intro n hn
      rw [Function.mem_support] at hn
      have hd : q ∣ n := by
        by_contra hnd; apply hn; dsimp [h]; simp [hnd]
      rcases hd with ⟨m, rfl⟩
      exact ⟨m, rfl⟩
    rw [← Function.Injective.tsum_eq hinj hsupp]
    have hterm : ∀ m : ℕ, h (q * m) = (1 / (q : ℝ) ^ 2) * f m := by
      intro m
      dsimp only [h, f]
      have hiff : (1 ≤ q * m ∧ q ∣ q * m ∧ ∀ r ∈ tl, ¬ r ∣ q * m) ↔ (1 ≤ m ∧ ∀ r ∈ tl, ¬ r ∣ m) := by
        constructor
        · rintro ⟨hm1, _, hall⟩
          refine ⟨?_, fun r hr hrm => hall r hr (dvd_mul_of_dvd_right hrm q)⟩
          rcases Nat.eq_zero_or_pos m with rfl | hmp
          · simp at hm1
          · exact hmp
        · rintro ⟨hm1, hall⟩
          refine ⟨Nat.mul_pos hq.pos hm1, dvd_mul_right q m, fun r hr hrm => ?_⟩
          have hrp : r.Prime := htl r hr
          rcases hrp.dvd_mul.1 hrm with hrq | hrm'
          · have heq : r = q := (Nat.prime_dvd_prime_iff_eq hrp hq).1 hrq
            subst heq; exact hnot hr
          · exact hall r hr hrm'
      by_cases hm : 1 ≤ m ∧ ∀ r ∈ tl, ¬ r ∣ m
      · rw [ite_eq_left_iff.2 (fun h' => absurd (hiff.2 hm) h'),
            ite_eq_left_iff.2 (fun h' => absurd hm h')]
        push_cast; ring
      · rw [ite_eq_right_iff.2 (fun h' => absurd (hiff.1 h') hm),
            ite_eq_right_iff.2 (fun h' => absurd h' hm), mul_zero]
    rw [tsum_congr hterm, tsum_mul_left]
    rfl
  rw [hmul_sum] at hsum_add
  linarith

private lemma zetaFiltered_eq_prod :
    ∀ L : List ℕ, L.Nodup → (∀ q ∈ L, q.Prime) →
      zetaFiltered L = (Real.pi ^ 2 / 6) * (L.map (fun q : ℕ => 1 - (1 : ℝ) / (q : ℝ) ^ 2)).prod
  | [], _, _ => by simp [zetaFiltered_nil]
  | q :: tl, hnd, hp => by
    rw [List.nodup_cons] at hnd
    have hq : q.Prime := hp q (List.mem_cons_self ..)
    have htl : ∀ r ∈ tl, r.Prime := fun r hr => hp r (List.mem_cons_of_mem q hr)
    rw [zetaFiltered_cons hq htl hnd.1, zetaFiltered_eq_prod tl hnd.2 htl]
    simp only [List.map_cons, List.prod_cons]
    ring

private lemma sigmaGt_le_zetaFiltered_sub_one (P : ℕ) (L : List ℕ)
    (hL_prime : ∀ q ∈ L, q.Prime) (hL_le : ∀ q ∈ L, q ≤ P) :
    sigmaGt P ≤ zetaFiltered L - 1 := by
  have h1_not_mem : 1 ∉ L := fun h => (hL_prime 1 h).ne_one rfl
  set tailF : ℕ → ℝ := fun n => if 2 ≤ n ∧ ∀ q ∈ L, ¬ q ∣ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0
  have hstail : Summable tailF := by
    refine Summable.of_nonneg_of_le (fun n => by dsimp [tailF]; split_ifs <;> positivity)
      (fun n => by dsimp [tailF]; split_ifs <;> [exact le_refl _; positivity])
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  have hsplit : zetaFiltered L = 1 + ∑' n, tailF n := by
    unfold zetaFiltered
    have h := (summable_zetaFiltered L).sum_add_tsum_nat_add 2
    rw [← h]
    have hsum2 : ∑ n ∈ range 2, (if 1 ≤ n ∧ ∀ q ∈ L, ¬ q ∣ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [h1_not_mem]
    rw [hsum2]
    congr 1
    have h2 := hstail.sum_add_tsum_nat_add 2
    rw [← h2]
    have hz : ∑ n ∈ range 2, tailF n = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [tailF]
    rw [hz, zero_add]
    refine tsum_congr fun n => ?_
    have hge2 : 2 ≤ n + 2 := by omega
    have hge1 : 1 ≤ n + 2 := by omega
    simp [tailF, hge2, hge1]
  rw [hsplit, add_sub_cancel_left]
  unfold sigmaGt
  have hssig : Summable (fun p : ℕ => if p.Prime ∧ P < p then (1 : ℝ) / (p : ℝ) ^ 2 else 0) := by
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> [exact le_refl _; positivity])
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  refine Summable.tsum_le_tsum (fun p => ?_) hssig hstail
  dsimp only [tailF]
  split_ifs with hp ht
  · exact le_refl _
  · exfalso; apply ht
    refine ⟨hp.1.two_le, fun q hq hqp => ?_⟩
    have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq (hL_prime q hq) hp.1).1 hqp
    have := hL_le q hq
    omega
  · positivity
  · exact le_refl 0

/-! ### Outward-rounded scale-`10^12` arithmetic for `2 :: primes719` -/

def sigHi12 (P : ℕ) : ℕ :=
  ((ps719 P).map (fun p => (10 ^ 12 + p ^ 2 - 1) / (p ^ 2))).sum

def eulerProdUp12 : List ℕ → ℕ → ℕ
  | [], acc => acc
  | q :: tl, acc => eulerProdUp12 tl ((acc * (q ^ 2 - 1) + q ^ 2 - 1) / (q ^ 2))

private lemma sigmaLe_le_sigHi12 {P : ℕ} (hP : P ≤ 719) :
    sigmaLe P ≤ (sigHi12 P : ℝ) / 10 ^ 12 := by
  unfold sigmaLe sigHi12
  rw [sum_oddPrimesLe719 hP]
  have haux : ∀ L : List ℕ, (∀ p ∈ L, 1 ≤ p) →
      (L.map (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2)).sum ≤
      (((L.map (fun p => (10 ^ 12 + p ^ 2 - 1) / p ^ 2)).sum : ℕ) : ℝ) / 10 ^ 12 := by
    intro L hL
    induction L with
    | nil => simp
    | cons p tl ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
      refine add_le_add ?_ (ih fun q hq => hL q (List.mem_cons_of_mem p hq))
      have hp : 1 ≤ p := hL p (List.mem_cons_self ..)
      have hp2 : 0 < p ^ 2 := by positivity
      have hnat : 10 ^ 12 ≤ ((10 ^ 12 + p ^ 2 - 1) / p ^ 2) * p ^ 2 := by
        have h1 := Nat.div_add_mod (10 ^ 12 + p ^ 2 - 1) (p ^ 2)
        have h2 := Nat.mod_lt (10 ^ 12 + p ^ 2 - 1) hp2
        have h3 : (10 ^ 12 + p ^ 2 - 1) / p ^ 2 * p ^ 2 = p ^ 2 * ((10 ^ 12 + p ^ 2 - 1) / p ^ 2) := mul_comm _ _
        omega
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hr : (10 ^ 12 : ℝ) ≤ (((10 ^ 12 + p ^ 2 - 1) / p ^ 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
        exact_mod_cast hnat
      linarith
  refine haux (ps719 P) fun p hp => ?_
  have : p ∈ oddPrimesLe P := by rw [oddPrimesLe_eq_ps719 hP, List.mem_toFinset]; exact hp
  simp only [oddPrimesLe, mem_filter, mem_Icc] at this; omega

private lemma eulerProdUp12_sound :
    ∀ (L : List ℕ) (acc : ℕ) (x : ℝ),
      0 ≤ x → x ≤ (acc : ℝ) / 10 ^ 12 → (∀ q ∈ L, 2 ≤ q) →
      x * (L.map (fun q : ℕ => 1 - (1 : ℝ) / (q : ℝ) ^ 2)).prod ≤
        (eulerProdUp12 L acc : ℝ) / 10 ^ 12
  | [], acc, x, _, hx, _ => by simpa [eulerProdUp12] using hx
  | q :: tl, acc, x, hx0, hx, hq2 => by
    simp only [List.map_cons, List.prod_cons, eulerProdUp12]
    have hq : 2 ≤ q := hq2 q (List.mem_cons_self ..)
    have hq2pos : 0 < q ^ 2 := by positivity
    have hfac_nn : 0 ≤ 1 - (1 : ℝ) / (q : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ q := by exact_mod_cast hq
        nlinarith
      rw [sub_nonneg, div_le_one (by positivity)]; exact this
    have hstep : x * (1 - (1 : ℝ) / (q : ℝ) ^ 2) ≤
        (((acc * (q ^ 2 - 1) + q ^ 2 - 1) / (q ^ 2) : ℕ) : ℝ) / 10 ^ 12 := by
      have h1 : x * (1 - (1 : ℝ) / (q : ℝ) ^ 2) ≤ ((acc : ℝ) / 10 ^ 12) * (1 - (1 : ℝ) / (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hx hfac_nn
      refine h1.trans ?_
      have hnat : acc * (q ^ 2 - 1) ≤ ((acc * (q ^ 2 - 1) + q ^ 2 - 1) / q ^ 2) * q ^ 2 := by
        have h1' := Nat.div_add_mod (acc * (q ^ 2 - 1) + q ^ 2 - 1) (q ^ 2)
        have h2' := Nat.mod_lt (acc * (q ^ 2 - 1) + q ^ 2 - 1) hq2pos
        have h3' : (acc * (q ^ 2 - 1) + q ^ 2 - 1) / q ^ 2 * q ^ 2 =
            q ^ 2 * ((acc * (q ^ 2 - 1) + q ^ 2 - 1) / q ^ 2) := mul_comm _ _
        omega
      have hr : (acc : ℝ) * ((q : ℝ) ^ 2 - 1) ≤
          (((acc * (q ^ 2 - 1) + q ^ 2 - 1) / q ^ 2 : ℕ) : ℝ) * (q : ℝ) ^ 2 := by
        have : ((acc * (q ^ 2 - 1) : ℕ) : ℝ) ≤
            (((acc * (q ^ 2 - 1) + q ^ 2 - 1) / q ^ 2 * q ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_sub (by nlinarith : 1 ≤ q ^ 2), Nat.cast_pow, Nat.cast_one] at this
        simpa [Nat.cast_mul, Nat.cast_pow] using this
      have hrew : ((acc : ℝ) / 10 ^ 12) * (1 - (1 : ℝ) / (q : ℝ) ^ 2) =
          (acc : ℝ) * ((q : ℝ) ^ 2 - 1) / (10 ^ 12 * (q : ℝ) ^ 2) := by
        field_simp
      rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hmul_assoc : x * ((1 - (1 : ℝ) / (q : ℝ) ^ 2) * (tl.map (fun r : ℕ => 1 - (1 : ℝ) / (r : ℝ) ^ 2)).prod) =
        (x * (1 - (1 : ℝ) / (q : ℝ) ^ 2)) * (tl.map (fun r : ℕ => 1 - (1 : ℝ) / (r : ℝ) ^ 2)).prod := by ring
    rw [hmul_assoc]
    exact eulerProdUp12_sound tl _ _ (mul_nonneg hx0 hfac_nn) hstep
      (fun r hr => hq2 r (List.mem_cons_of_mem q hr))

set_option maxRecDepth 20000 in
private lemma euler_check_719 :
    sigHi12 719 + eulerProdUp12 (2 :: primes719) 1644934066849 ≤ 10 ^ 12 + 202247500000 := by
  decide

/-- **Unconditional, kernel-verified upper bound on the odd prime zeta constant `∑_{p > 2} p^{-2}`**:
`sigmaGt 2 ≤ 2022475 / 10^7 = 0.2022475` (true value `0.2022474204...`).
Proved inside Lean with ZERO hypotheses via `hasSum_zeta_two`, `Real.pi_lt_d20`, and the
Euler-product identity on `2 :: primes719` (`q ≤ 719`). -/
theorem primeZeta2_le : sigmaGt 2 ≤ (2022475 : ℝ) / 10 ^ 7 := by
  have hL_prime : ∀ q ∈ (2 :: primes719), q.Prime := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq'
    · exact Nat.prime_two
    · have : q ∈ oddPrimesLe 719 := by rw [oddPrimesLe719, List.mem_toFinset]; exact hq'
      exact (mem_filter.1 this).2
  have hL_le : ∀ q ∈ (2 :: primes719), q ≤ 719 := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq'
    · omega
    · have : q ∈ oddPrimesLe 719 := by rw [oddPrimesLe719, List.mem_toFinset]; exact hq'
      exact (mem_Icc.1 (mem_filter.1 this).1).2
  have h2_not_mem : 2 ∉ primes719 := by
    intro h2
    have : 2 ∈ oddPrimesLe 719 := by rw [oddPrimesLe719, List.mem_toFinset]; exact h2
    have := (mem_Icc.1 (mem_filter.1 this).1).1
    omega
  have hL_nodup : (2 :: primes719).Nodup := List.nodup_cons.2 ⟨h2_not_mem, primes719_nodup⟩
  have hpi2 : Real.pi ^ 2 / 6 ≤ (1644934066849 : ℝ) / 10 ^ 12 := by
    have h1 : Real.pi < 3.14159265358979323847 := Real.pi_lt_d20
    have h0 : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hzeta_le : zetaFiltered (2 :: primes719) ≤
      (eulerProdUp12 (2 :: primes719) 1644934066849 : ℝ) / 10 ^ 12 := by
    rw [zetaFiltered_eq_prod (2 :: primes719) hL_nodup hL_prime]
    exact eulerProdUp12_sound (2 :: primes719) 1644934066849 (Real.pi ^ 2 / 6) (by positivity) hpi2
      (fun q hq => (hL_prime q hq).two_le)
  have hgt719 : sigmaGt 719 ≤ zetaFiltered (2 :: primes719) - 1 :=
    sigmaGt_le_zetaFiltered_sub_one 719 (2 :: primes719) hL_prime hL_le
  have hle719 : sigmaLe 719 ≤ (sigHi12 719 : ℝ) / 10 ^ 12 := sigmaLe_le_sigHi12 le_rfl
  have hadd : sigmaLe 719 + sigmaGt 719 = sigmaGt 2 := sigmaLe_add_sigmaGt 719 (by norm_num)
  have hchk : ((sigHi12 719 : ℝ) + (eulerProdUp12 (2 :: primes719) 1644934066849 : ℝ)) ≤
      10 ^ 12 + 202247500000 := by
    have : ((sigHi12 719 + eulerProdUp12 (2 :: primes719) 1644934066849 : ℕ) : ℝ) ≤
        ((10 ^ 12 + 202247500000 : ℕ) : ℝ) := by exact_mod_cast euler_check_719
    push_cast at this; linarith
  linarith

/-! ## 2. Corrected `checkMarginN2` (using true bound `202247500 / 10^9`) and `decide` checks -/

/-- Pure-`ℕ` exact integer block check with the PROVED true bound `sigmaGt 2 ≤ 202247500 / 10^9`. -/
def checkMarginN2 (b P sdN rNum : ℕ) : Bool :=
  let sLo := sigLoN P
  let sHi := sigHiN P
  let sgtN := 202247500 - sLo
  let EN := 2 * sgtN + 2 * sdN + 8
  let lhsN := 10 ^ 9 - (2 * sHi + rNum * 10 ^ 5)
  let kb4 := 4 * ((b + 1) / 2) + 1
  decide (sLo ≤ 202247500 ∧ 2 * sHi + rNum * 10 ^ 5 < 10 ^ 9 ∧
    16 * 2 ^ 34 * EN * EN * kb4 < 33 * 12870 ^ 2 * lhsN * lhsN)

/-- Soundness of `checkMarginN2` — ZERO `PrimeZeta2Cert` hypothesis (uses `primeZeta2_le`). -/
lemma checkMarginN2_sound {a b P ℓ sdN rNum : ℕ}
    (ha60 : 60 ≤ a) (hℓa : a ≤ ℓ) (hℓb : ℓ ≤ b) (hP : P ≤ 719) (hP2 : 2 ≤ P)
    {Δ : ℕ → ℝ} (hΔ : ∑ p ∈ oddPrimesLe P, Δ p ≤ (sdN : ℝ) / 10 ^ 9)
    (hΔ_nn : 0 ≤ ∑ p ∈ oddPrimesLe P, Δ p)
    (hchk : checkMarginN2 b P sdN rNum = true) :
    0 < mE42 ℓ P Δ ∧ ((rNum : ℝ) / 10000) ≤ rhoE42 ℓ P Δ := by
  unfold checkMarginN2 at hchk
  simp only [decide_eq_true_eq] at hchk
  obtain ⟨hsLo_le, hlhs_lt, hineq_nat⟩ := hchk
  set sLo := sigLoN P
  set sHi := sigHiN P
  set sgtN := 202247500 - sLo
  set EN := 2 * sgtN + 2 * sdN + 8
  set lhsN := 10 ^ 9 - (2 * sHi + rNum * 10 ^ 5)
  set kb4 := 4 * ((b + 1) / 2) + 1
  set rR : ℝ := (rNum : ℝ) / 10000
  have hσ_lo : (sLo : ℝ) / 10 ^ 9 ≤ sigmaLe P := sigLoN_le_sigmaLe hP
  have hσ_hi : sigmaLe P ≤ (sHi : ℝ) / 10 ^ 9 := sigmaLe_le_sigHiN hP
  have hsgtN_r : (sgtN : ℝ) = 202247500 - (sLo : ℝ) := by
    dsimp [sgtN]; rw [Nat.cast_sub hsLo_le]; norm_num
  have hσg_le : sigmaGt P ≤ (sgtN : ℝ) / 10 ^ 9 := by
    have h1 := sigmaLe_add_sigmaGt P hP2
    have hZ := primeZeta2_le
    rw [hsgtN_r]; linarith
  have hsqrt_le : 8 / Real.sqrt ((2 : ℝ) ^ ℓ) ≤ 8 / (10 : ℝ) ^ 9 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [Real.le_sqrt (by positivity) (by positivity)]
    calc ((10 : ℝ) ^ 9) ^ 2 ≤ (2 : ℝ) ^ 60 := by norm_num
      _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) (by omega)
  set E_real := 2 * sigmaGt P + 2 * ∑ p ∈ oddPrimesLe P, Δ p + 8 / Real.sqrt ((2 : ℝ) ^ ℓ)
  have hE_nn : 0 ≤ E_real := by have := sigmaGt_nonneg P; positivity
  have hE_le : E_real ≤ (EN : ℝ) / 10 ^ 9 := by
    have hEN_r : (EN : ℝ) = 2 * (sgtN : ℝ) + 2 * (sdN : ℝ) + 8 := by dsimp [EN]; push_cast; ring
    dsimp [E_real]; rw [hEN_r]; linarith
  have hlhs_r : (lhsN : ℝ) / 10 ^ 9 ≤ 1 - 2 * sigmaLe P - rR := by
    have hlhs_eq : (lhsN : ℝ) = 10 ^ 9 - (2 * (sHi : ℝ) + (rNum : ℝ) * 10 ^ 5) := by
      have hsub : ((10 ^ 9 - (2 * sHi + rNum * 10 ^ 5) : ℕ) : ℝ) =
          ((10 ^ 9 : ℕ) : ℝ) - ((2 * sHi + rNum * 10 ^ 5 : ℕ) : ℝ) :=
        Nat.cast_sub (le_of_lt hlhs_lt)
      change ((10 ^ 9 - (2 * sHi + rNum * 10 ^ 5) : ℕ) : ℝ) = _
      rw [hsub]; push_cast; ring
    rw [hlhs_eq]; dsimp [rR]; linarith
  have hlhs_pos : (0 : ℝ) < (lhsN : ℝ) / 10 ^ 9 := by
    have : 0 < lhsN := by omega
    positivity
  have hineq_r : (16 : ℝ) * 2 ^ 34 * (EN : ℝ) ^ 2 * (kb4 : ℝ) <
      33 * 12870 ^ 2 * (lhsN : ℝ) ^ 2 := by
    have h1 : ((16 * 2 ^ 34 * EN * EN * kb4 : ℕ) : ℝ) < ((33 * 12870 ^ 2 * lhsN * lhsN : ℕ) : ℝ) := by
      exact_mod_cast hineq_nat
    push_cast at h1; linarith
  have hFc_eq : ((FcQ : ℚ) : ℝ) = 33 * 12870 ^ 2 / (2 : ℝ) ^ 34 := by
    unfold FcQ; push_cast; ring
  have hkb_eq : ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) = (kb4 : ℝ) / 4 := by
    dsimp [kb4]; push_cast; ring
  have hsq_r : (8 * ((EN : ℝ) / 10 ^ 9)) ^ 2 * ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) <
      ((lhsN : ℝ) / 10 ^ 9) ^ 2 * ((FcQ : ℚ) : ℝ) := by
    rw [hFc_eq, hkb_eq]
    have hmul : (8 * ((EN : ℝ) / 10 ^ 9)) ^ 2 * ((kb4 : ℝ) / 4) * ((10 : ℝ) ^ 18 * 2 ^ 34) =
        16 * 2 ^ 34 * (EN : ℝ) ^ 2 * (kb4 : ℝ) := by ring
    have hmul2 : ((lhsN : ℝ) / 10 ^ 9) ^ 2 * (33 * 12870 ^ 2 / (2 : ℝ) ^ 34) * ((10 : ℝ) ^ 18 * 2 ^ 34) =
        33 * 12870 ^ 2 * (lhsN : ℝ) ^ 2 := by ring
    have hpos : (0 : ℝ) < (10 : ℝ) ^ 18 * 2 ^ 34 := by positivity
    exact lt_of_mul_lt_mul_right (by rw [hmul, hmul2]; exact hineq_r) (le_of_lt hpos)
  have hγ_b : ((FcQ : ℚ) : ℝ) ≤ ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) * gammaE b ^ 2 :=
    D2Margins.gamma_sq_lower b (by omega)
  have hγ_mono : gammaE b ≤ gammaE ℓ := gammaE_antitone_local hℓb
  have hγ_b_nn : 0 ≤ gammaE b := D2Margins.gammaE_nonneg b
  have hγ_ℓ_pos : 0 < gammaE ℓ := lt_of_lt_of_le (by positivity) (gammaE_ge_local (by omega))
  have hkb_pos : (0 : ℝ) < (((b + 1) / 2 : ℕ) : ℝ) + 1 / 4 := by positivity
  have hprod : (8 * E_real) ^ 2 < (1 - 2 * sigmaLe P - rR) ^ 2 * gammaE ℓ ^ 2 := by
    have h1 : (8 * E_real) ^ 2 * ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) ≤
        (8 * ((EN : ℝ) / 10 ^ 9)) ^ 2 * ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) := by
      have hsqE : (8 * E_real) ^ 2 ≤ (8 * ((EN : ℝ) / 10 ^ 9)) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hsqE (le_of_lt hkb_pos)
    have h2 : ((lhsN : ℝ) / 10 ^ 9) ^ 2 * ((FcQ : ℚ) : ℝ) ≤
        (1 - 2 * sigmaLe P - rR) ^ 2 * ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) * gammaE ℓ ^ 2 := by
      have hγsq : gammaE b ^ 2 ≤ gammaE ℓ ^ 2 := by nlinarith
      have hFc_le : ((FcQ : ℚ) : ℝ) ≤ ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) * gammaE ℓ ^ 2 :=
        le_trans hγ_b (mul_le_mul_of_nonneg_left hγsq (le_of_lt hkb_pos))
      have hlsq : ((lhsN : ℝ) / 10 ^ 9) ^ 2 ≤ (1 - 2 * sigmaLe P - rR) ^ 2 := by nlinarith
      have hFc_nn : (0 : ℝ) ≤ ((FcQ : ℚ) : ℝ) := by rw [hFc_eq]; positivity
      calc ((lhsN : ℝ) / 10 ^ 9) ^ 2 * ((FcQ : ℚ) : ℝ)
          ≤ (1 - 2 * sigmaLe P - rR) ^ 2 * ((FcQ : ℚ) : ℝ) :=
            mul_le_mul_of_nonneg_right hlsq hFc_nn
        _ ≤ (1 - 2 * sigmaLe P - rR) ^ 2 * (((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) * gammaE ℓ ^ 2) :=
            mul_le_mul_of_nonneg_left hFc_le (sq_nonneg _)
        _ = (1 - 2 * sigmaLe P - rR) ^ 2 * ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) * gammaE ℓ ^ 2 := by ring
    have hlt_all : (8 * E_real) ^ 2 * ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) <
        ((1 - 2 * sigmaLe P - rR) ^ 2 * gammaE ℓ ^ 2) * ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) := by
      have hcomm : (1 - 2 * sigmaLe P - rR) ^ 2 * ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) * gammaE ℓ ^ 2 =
          ((1 - 2 * sigmaLe P - rR) ^ 2 * gammaE ℓ ^ 2) * ((((b + 1) / 2 : ℕ) : ℝ) + 1 / 4) := by ring
      linarith
    exact lt_of_mul_lt_mul_right hlt_all (le_of_lt hkb_pos)
  have hlin : 8 * E_real < (1 - 2 * sigmaLe P - rR) * gammaE ℓ := by
    have h1 : (8 * E_real) ^ 2 < ((1 - 2 * sigmaLe P - rR) * gammaE ℓ) ^ 2 := by
      rw [mul_pow (1 - 2 * sigmaLe P - rR)]; exact hprod
    have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
    rw [Real.sqrt_sq (by positivity),
        Real.sqrt_sq (mul_nonneg (by linarith) (le_of_lt hγ_ℓ_pos))] at h2
    exact h2
  have hm_eq : 8 * mE42 ℓ P Δ = (1 - 2 * sigmaLe P) * gammaE ℓ - 8 * E_real := by
    unfold mE42; dsimp [E_real]; ring
  have hrho_gt : rR < rhoE42 ℓ P Δ := by
    unfold rhoE42
    rw [lt_div_iff₀ hγ_ℓ_pos, hm_eq]
    linarith
  refine ⟨?_, le_of_lt hrho_gt⟩
  have hm_pos : 0 < rhoE42 ℓ P Δ := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ rR) hrho_gt
  unfold rhoE42 at hm_pos
  have := (lt_div_iff₀ hγ_ℓ_pos).mp hm_pos
  linarith

set_option maxRecDepth 20000 in
theorem midBlocks_ok2 :
    midBlocks.all (fun blk => checkMarginN2 blk.2.1 blk.2.2 (orbitSumN blk.1 blk.2.2) 906) = true := by
  decide

set_option maxRecDepth 20000 in
theorem scanBlocks_ok2 :
    scanBlocks.all (fun blk => checkMarginN2 blk.2.1 blk.2.2.1 blk.2.2.2.1 blk.2.2.2.2) = true := by
  decide

/-! ## 3. Main theorems with `PrimeZeta2Cert` completely eliminated -/

/-- **Unconditional intermediate range `1500 ≤ ℓ ≤ 4095`** (ZERO hypotheses!). -/
theorem lem_e42_margins_mid {ℓ : ℕ} (h1 : 1500 ≤ ℓ) (h2 : ℓ ≤ 4095) :
    ∃ P, 3 ≤ P ∧ 0 < mE42 ℓ P (fun p => DeltaQ (p ^ 2) ℓ VwReal) ∧
      (906 : ℝ) / 10000 ≤ rhoE42 ℓ P (fun p => DeltaQ (p ^ 2) ℓ VwReal) := by
  have hall := List.all_eq_true.mp midBlocks_ok2
  have hstep : ∀ a b P : ℕ, (a, b, P) ∈ midBlocks → a ≤ ℓ → ℓ ≤ b → 60 ≤ a → 3 ≤ P → P ≤ 719 →
      ∃ P', 3 ≤ P' ∧ 0 < mE42 ℓ P' (fun p => DeltaQ (p ^ 2) ℓ VwReal) ∧
        (906 : ℝ) / 10000 ≤ rhoE42 ℓ P' (fun p => DeltaQ (p ^ 2) ℓ VwReal) := by
    intro a b P hmem ha hb ha60 hP3 hP719
    refine ⟨P, hP3, ?_⟩
    have hchk := hall (a, b, P) hmem
    have hres := checkMarginN2_sound ha60 ha hb hP719 (by omega)
      (sum_DeltaQ_le_orbitSumN ha hP719) (Finset.sum_nonneg fun p _ => DeltaQ_nonneg _ _) hchk
    simpa using hres
  by_cases c1 : ℓ ≤ 1576
  · exact hstep 1500 1576 359 (by simp [midBlocks]) h1 c1 (by norm_num) (by norm_num) (by norm_num)
  · by_cases c2 : ℓ ≤ 1814
    · exact hstep 1577 1814 439 (by simp [midBlocks]) (by omega) c2 (by norm_num) (by norm_num) (by norm_num)
    · by_cases c3 : ℓ ≤ 2088
      · exact hstep 1815 2088 719 (by simp [midBlocks]) (by omega) c3 (by norm_num) (by norm_num) (by norm_num)
      · exact hstep 2089 4095 719 (by simp [midBlocks]) (by omega) h2 (by norm_num) (by norm_num) (by norm_num)

/-- **100% UNCONDITIONAL `lem:e42-margins` for ALL `ℓ ≥ 1500`** (ZERO hypotheses!). -/
theorem lem_e42_margins_ge1500 {ℓ : ℕ} (hℓ : 1500 ≤ ℓ) :
    ∃ P, 3 ≤ P ∧ 0 < mE42 ℓ P (fun p => DeltaQ (p ^ 2) ℓ VwReal) ∧
      (906 : ℝ) / 10000 ≤ rhoE42 ℓ P (fun p => DeltaQ (p ^ 2) ℓ VwReal) := by
  by_cases h : ℓ ≤ 4095
  · exact lem_e42_margins_mid hℓ h
  · exact ⟨ℓ, by omega, lem_e42_margins_tail (by omega)⟩

/-- **Full corrected `lem:e42-margins` over its ENTIRE range (`ℓ ≥ 685` for `m > 0`,
`ℓ ≥ 703` for `ρ ≥ 0.0906`)** — ZERO `PrimeZeta2Cert` hypothesis (uses `primeZeta2_le`). -/
theorem lem_e42_margins (hScan : ScanSumCert) :
    (∀ ℓ : ℕ, 685 ≤ ℓ → ∃ P, 3 ≤ P ∧ 0 < mE42 ℓ P (fun p => DeltaQ (p ^ 2) ℓ VwReal)) ∧
    (∀ ℓ : ℕ, 703 ≤ ℓ → ∃ P, 3 ≤ P ∧ (906 : ℝ) / 10000 ≤ rhoE42 ℓ P (fun p => DeltaQ (p ^ 2) ℓ VwReal)) := by
  have hall := List.all_eq_true.mp scanBlocks_ok2
  have hcover : ∀ ℓ, 685 ≤ ℓ → ℓ ≤ 1499 →
      ∃ blk ∈ scanBlocks, blk.1 ≤ ℓ ∧ ℓ ≤ blk.2.1 ∧ 60 ≤ blk.1 ∧ 3 ≤ blk.2.2.1 ∧ blk.2.2.1 ≤ 719 ∧
        (703 ≤ ℓ → blk.2.2.2.2 = 906) := by
    intro ℓ h1 h2
    by_cases c1 : ℓ ≤ 689
    · exact ⟨(685, 689, 307, 645600, 0), by simp [scanBlocks], h1, c1, by norm_num, by norm_num, by norm_num, by omega⟩
    · by_cases c2 : ℓ ≤ 694
      · exact ⟨(690, 694, 317, 621800, 0), by simp [scanBlocks], by omega, c2, by norm_num, by norm_num, by norm_num, by omega⟩
      · by_cases c3 : ℓ ≤ 699
        · exact ⟨(695, 699, 331, 581800, 0), by simp [scanBlocks], by omega, c3, by norm_num, by norm_num, by norm_num, by omega⟩
        · by_cases c4 : ℓ ≤ 702
          · exact ⟨(700, 702, 347, 549800, 0), by simp [scanBlocks], by omega, c4, by norm_num, by norm_num, by norm_num, by omega⟩
          · by_cases c5 : ℓ ≤ 709
            · exact ⟨(703, 709, 353, 538400, 906), by simp [scanBlocks], by omega, c5, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
            · by_cases c6 : ℓ ≤ 719
              · exact ⟨(710, 719, 373, 499700, 906), by simp [scanBlocks], by omega, c6, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
              · by_cases c7 : ℓ ≤ 739
                · exact ⟨(720, 739, 373, 421900, 906), by simp [scanBlocks], by omega, c7, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
                · by_cases c8 : ℓ ≤ 769
                  · exact ⟨(740, 769, 373, 301300, 906), by simp [scanBlocks], by omega, c8, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
                  · by_cases c9 : ℓ ≤ 809
                    · exact ⟨(770, 809, 373, 181500, 906), by simp [scanBlocks], by omega, c9, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
                    · by_cases c10 : ℓ ≤ 859
                      · exact ⟨(810, 859, 373, 92700, 906), by simp [scanBlocks], by omega, c10, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
                      · by_cases c11 : ℓ ≤ 919
                        · exact ⟨(860, 919, 373, 40000, 906), by simp [scanBlocks], by omega, c11, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
                        · by_cases c12 : ℓ ≤ 999
                          · exact ⟨(920, 999, 373, 14600, 906), by simp [scanBlocks], by omega, c12, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
                          · by_cases c13 : ℓ ≤ 1099
                            · exact ⟨(1000, 1099, 373, 3900, 906), by simp [scanBlocks], by omega, c13, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
                            · by_cases c14 : ℓ ≤ 1249
                              · exact ⟨(1100, 1249, 373, 800, 906), by simp [scanBlocks], by omega, c14, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
                              · exact ⟨(1250, 1499, 373, 200, 906), by simp [scanBlocks], by omega, h2, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
  constructor
  · intro ℓ hℓ
    by_cases h1500 : 1500 ≤ ℓ
    · obtain ⟨P, hP, hm, _⟩ := lem_e42_margins_ge1500 h1500
      exact ⟨P, hP, hm⟩
    · obtain ⟨blk, hmem, ha, hb, ha60, hP3, hP719, _⟩ := hcover ℓ hℓ (by omega)
      refine ⟨blk.2.2.1, hP3, ?_⟩
      have hΔ_le : ∑ p ∈ oddPrimesLe blk.2.2.1, DeltaQ (p ^ 2) ℓ VwReal ≤
          (blk.2.2.2.1 : ℝ) / 10 ^ 9 :=
        le_trans (Finset.sum_le_sum fun p _ => DeltaQ_antitone ha) (hScan blk hmem)
      have hchk := hall blk hmem
      exact (checkMarginN2_sound ha60 ha hb hP719 (by omega)
        hΔ_le (Finset.sum_nonneg fun p _ => DeltaQ_nonneg _ _) hchk).1
  · intro ℓ hℓ
    by_cases h1500 : 1500 ≤ ℓ
    · obtain ⟨P, hP, _, hrho⟩ := lem_e42_margins_ge1500 h1500
      exact ⟨P, hP, hrho⟩
    · obtain ⟨blk, hmem, ha, hb, ha60, hP3, hP719, hr906⟩ := hcover ℓ (by omega) (by omega)
      refine ⟨blk.2.2.1, hP3, ?_⟩
      have hΔ_le : ∑ p ∈ oddPrimesLe blk.2.2.1, DeltaQ (p ^ 2) ℓ VwReal ≤
          (blk.2.2.2.1 : ℝ) / 10 ^ 9 :=
        le_trans (Finset.sum_le_sum fun p _ => DeltaQ_antitone ha) (hScan blk hmem)
      have hchk := hall blk hmem
      have hres := checkMarginN2_sound ha60 ha hb hP719 (by omega)
        hΔ_le (Finset.sum_nonneg fun p _ => DeltaQ_nonneg _ _) hchk
      have hr := hr906 hℓ
      rw [hr] at hres
      simpa using hres.2

/-- Shape-level conclusion of `thm:e42-threshold` (a), with `PrimeZeta2Cert` eliminated. -/
theorem thm_e42_threshold_shape_a (hScan : ScanSumCert)
    {ρ₁ ρ₂ e M : ℕ} {d : ℤ} (hr₁ : ShapeRho e ρ₁) (hr₂ : ShapeRho e ρ₂)
    (hd : -1 ≤ d ∧ d ≤ 1) (hM : 1 ≤ M) (hN : 0 < Nd d M) (hℓ : 685 ≤ M.size)
    (hOrb : ∀ p, p.Prime → 3 ≤ p → OrbitA (p ^ 2) M.size VwReal) :
    0 < sqfCount ρ₁ ρ₂ e d M := by
  obtain ⟨P, _, hm⟩ := (lem_e42_margins hScan).1 M.size hℓ
  have hsh := (lem_e42_shape hr₁ hr₂ hd hM hN P (fun p => DeltaQ (p ^ 2) M.size VwReal)
    (fun p hp => by
      simp only [oddPrimesLe, mem_filter, mem_Icc] at hp
      exact classAdmissible_DeltaQ (by omega) VwReal (hOrb p hp.2 hp.1.1))).1
  have hpos : (0 : ℝ) < (2 : ℝ) ^ M.size * mE42 M.size P (fun p => DeltaQ (p ^ 2) M.size VwReal) :=
    mul_pos (by positivity) hm
  have hreal : (0 : ℝ) < (sqfCount ρ₁ ρ₂ e d M : ℝ) := lt_of_lt_of_le hpos hsh
  exact_mod_cast hreal

/-- Shape-level conclusion of `thm:e42-threshold` (b), with `PrimeZeta2Cert` eliminated. -/
theorem thm_e42_threshold_shape_b (hScan : ScanSumCert)
    {ρ₁ ρ₂ e M : ℕ} {d : ℤ} (hr₁ : ShapeRho e ρ₁) (hr₂ : ShapeRho e ρ₂)
    (hd : -1 ≤ d ∧ d ≤ 1) (hM : 1 ≤ M) (hN : 0 < Nd d M) (hℓ : 703 ≤ M.size)
    (hOrb : ∀ p, p.Prime → 3 ≤ p → OrbitA (p ^ 2) M.size VwReal) :
    (2 : ℝ) ^ M.size * (gammaE M.size / 8) * ((906 : ℝ) / 10000) ≤ sqfCount ρ₁ ρ₂ e d M ∧
    (IsMersenne M →
      2 * ((2 : ℝ) ^ M.size * (gammaE M.size / 8) * ((906 : ℝ) / 10000)) ≤ sqfCount ρ₁ ρ₂ e d M) := by
  obtain ⟨P, hP3, hrho⟩ := (lem_e42_margins hScan).2 M.size hℓ
  have hsh := lem_e42_shape hr₁ hr₂ hd hM hN P (fun p => DeltaQ (p ^ 2) M.size VwReal)
    (fun p hp => by
      simp only [oddPrimesLe, mem_filter, mem_Icc] at hp
      exact classAdmissible_DeltaQ (by omega) VwReal (hOrb p hp.2 hp.1.1))
  have hγ_pos : 0 < gammaE M.size := lt_of_lt_of_le (by positivity) (gammaE_ge_local (by omega))
  have hm_ge : (gammaE M.size / 8) * ((906 : ℝ) / 10000) ≤
      mE42 M.size P (fun p => DeltaQ (p ^ 2) M.size VwReal) := by
    unfold rhoE42 at hrho
    have := (le_div_iff₀ hγ_pos).mp hrho
    linarith
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hm_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ M.size)
    exact le_trans (by linarith) hsh.1
  · intro hMers
    have hσ : sigmaLe P ≤ 20294 / 10 ^ 5 := by
      have h1 := sigmaLe_add_sigmaGt P (by omega)
      have h2 := sigmaGt_nonneg P
      have h3 := primeZeta2_le
      linarith
    have hboost : 2 * ((gammaE M.size / 8) * ((906 : ℝ) / 10000)) ≤
        mE42 M.size P (fun p => DeltaQ (p ^ 2) M.size VwReal) +
          7 / 8 * gammaE M.size * (1 - 2 * sigmaLe P) := by
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left hboost (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ M.size)
    exact le_trans (by linarith) (le_trans h1 (hsh.2 hMers))

/-- **Hand-off from `lem:e46-margins` (`48 ≤ ℓ ≤ 1500`) to `lem:e42-margins` (`ℓ ≥ 1500`)**
with `PrimeZeta2Cert` completely eliminated (uses unconditional `lem_e42_margins_ge1500`). -/
theorem e46_handoff {ep : ℕ → ℕ → ℝ} (hCert : CertifiedE46Margins ep)
    {ρ₁ ρ₂ e M : ℕ} {d : ℤ} (hr₁ : ShapeRho e ρ₁) (hr₂ : ShapeRho e ρ₂)
    (hd : -1 ≤ d ∧ d ≤ 1) (hM : 1 ≤ M) (hN : 0 < Nd d M) (hℓ : 48 ≤ M.size)
    (hOrb : 1500 ≤ M.size → ∀ p, p.Prime → 3 ≤ p → OrbitA (p ^ 2) M.size VwReal) :
    0 < sqfCount ρ₁ ρ₂ e d M := by
  by_cases h1500 : M.size ≤ 1500
  · obtain ⟨P, hP157, _, hm'⟩ := hCert.2 M.size hℓ h1500
    have hadm : ∀ p ∈ oddPrimesLe P, PairAdmissible p M.size (ep M.size p) := by
      intro p hp
      apply hCert.1 M.size hℓ h1500 p
      simp only [oddPrimesLe, mem_filter, mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, le_trans hp.1.2 hP157⟩, hp.2⟩
    have hsh := prop_e46_condition hr₁ hr₂ hd hM hN P (ep M.size) hadm
    have hpos : (0 : ℝ) < (2 : ℝ) ^ M.size * mPrime M.size P (ep M.size) :=
      mul_pos (by positivity) hm'
    have hreal : (0 : ℝ) < (sqfCount ρ₁ ρ₂ e d M : ℝ) := lt_of_lt_of_le hpos hsh
    exact_mod_cast hreal
  · have hge : 1500 ≤ M.size := by omega
    obtain ⟨P, _, hm, _⟩ := lem_e42_margins_ge1500 hge
    have hsh := (lem_e42_shape hr₁ hr₂ hd hM hN P (fun p => DeltaQ (p ^ 2) M.size VwReal)
      (fun p hp => by
        simp only [oddPrimesLe, mem_filter, mem_Icc] at hp
        exact classAdmissible_DeltaQ (by omega) VwReal (hOrb hge p hp.2 hp.1.1))).1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ M.size * mE42 M.size P (fun p => DeltaQ (p ^ 2) M.size VwReal) :=
      mul_pos (by positivity) hm
    have hreal : (0 : ℝ) < (sqfCount ρ₁ ρ₂ e d M : ℝ) := lt_of_lt_of_le hpos hsh
    exact_mod_cast hreal

end DigitSums.D2E42Margins2

#print axioms DigitSums.D2E42Margins2.primeZeta2_le
#print axioms DigitSums.D2E42Margins2.midBlocks_ok2
#print axioms DigitSums.D2E42Margins2.scanBlocks_ok2
#print axioms DigitSums.D2E42Margins2.lem_e42_margins_ge1500
#print axioms DigitSums.D2E42Margins2.lem_e42_margins
#print axioms DigitSums.D2E42Margins2.thm_e42_threshold_shape_a
#print axioms DigitSums.D2E42Margins2.thm_e42_threshold_shape_b
#print axioms DigitSums.D2E42Margins2.e46_handoff
