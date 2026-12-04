/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L009 (Paper D9 `carries_every_base.tex`, §4.18 squarefree
two-summand equal-digit-sum theory):
1. `lem_bgr_sq_carry_nat` & `lem_bgr_sq_carry`: Lemma `lem:bgr-sq-carry` — for every
   `g ≥ 2`, `k ≥ 3`, non-special `M ∈ [g^k, g^(k+1))`, and both parities `π ∈ {0, 1}`,
   `#{0 ≤ x < g^k : c_M(x) ≡ π (mod 2)} ≥ ((g - 1)^2 / g^4) * g^k`.
2. `prop_bgr_sq_cex`: Proposition `prop:bgr-sq-cex` — for every non-squarefree
   `g ≡ 3 (mod 4)`, `1 ≤ d ≤ g - 1` with `d ≡ 2 (mod 4)` and `q^2 ∤ d` for all
   primes `q` with `q^2 ∣ g - 1`, and odd `K ≥ 1`, setting `n = d * g^K`:
   (i) `Sol_{S₂}(n) ≠ ∅`, and (ii) `Z_g^{sq}(n) = 0` (no squarefree `a, b ≥ 1`
   with `a + b = n` and `s_g(a) = s_g(b)`).
3. `cex_27_54`: Concrete kernel-verified counterexample at the least non-squarefree
   base `g = 27`, `n = 54`, with `(14, 40) ∈ Sol_{S₂}(54)` and no squarefree pair.
4. `thm_bgr_sq_closed_i`: Theorem `thm:bgr-sq-closed` (i) — every residue modulo
   `g^2` is a sum of two elements of `S2X g`, and exact closed-form characterization
   of local admissibility for both `S₂` and `S̃₂(n)` across all bases `g ≥ 2`.
-/
import Mathlib

set_option autoImplicit false

namespace DigitSums.D9BgrSq2

open Finset BigOperators

/-- Base-`g` digit of `x` at position `j`. -/
def digit (g j x : ℕ) : ℕ := (x / g ^ j) % g

/-- Base-`g` sum of digits of `x` (via Mathlib `Nat.digits`). -/
def digitSum (g x : ℕ) : ℕ := (Nat.digits g x).sum

/-- Carry into position `j` of the addition `x + (M - x) = M`:
`c_j = 1` iff `x % g^j > M % g^j`. -/
def carryAt (g j M x : ℕ) : ℕ := if M % g ^ j < x % g ^ j then 1 else 0

/-- Total number of carries `c_M(x) = ∑_{j=1}^k c_j` for `M ∈ [g^k, g^(k+1))`, `0 ≤ x < g^k`. -/
def carryCount (g k M x : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 k, carryAt g j M x

/-- Squarefree-at-`g` residue set `X = {w ∈ [0, g^2) | ∀ p prime, p ∣ g → p^2 ∤ w}`. -/
def S2X (g : ℕ) : Finset ℕ :=
  (Finset.range (g ^ 2)).filter (fun w => ∀ p ∈ g.primeFactors, ¬ p ^ 2 ∣ w)

/-- Residue-class condition `R_{S₂}` modulo `g - 1`: `q^2 ∤ s` for every prime `q` with `q^2 ∣ g - 1`. -/
def inS2R (g s : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ^ 2 ∣ g - 1 → ¬ q ^ 2 ∣ s

/-- Residue-class condition `R_{S̃₂}(n)` modulo `g - 1`: adds `Odd s` when `g ≡ 3 (mod 4)` and `n ≡ 2 (mod 4)`. -/
def inS2TildeR (g n s : ℕ) : Prop :=
  inS2R g s ∧ (g % 4 = 3 → n % 4 = 2 → Odd s)

/-- Solution set `Sol_{S₂}(n)` of Definition `def:data` for the model `S₂`. -/
def SolS2 (g n : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 + p.2 = n ∧ digitSum g p.1 = digitSum g p.2 ∧
       p.1 % g ^ 2 ∈ S2X g ∧ p.2 % g ^ 2 ∈ S2X g ∧ inS2R g (digitSum g p.1)}

/-- Predicate for `a` counted in `Z_g^{sq}(n)`: `1 ≤ a < n`, `s_g(a) = s_g(n - a)`,
and neither `a` nor `n - a` is divisible by `p^2` for any prime `p ∣ g(g - 1)`. -/
def isZsqPair (g n a : ℕ) : Prop :=
  1 ≤ a ∧ a < n ∧ digitSum g a = digitSum g (n - a) ∧
  ∀ p : ℕ, p.Prime → p ∣ g * (g - 1) → ¬ p ^ 2 ∣ a ∧ ¬ p ^ 2 ∣ (n - a)

/-- Local admissibility for `r = 2`, `X = Y = S2X g`, and residue predicate `R` modulo `g - 1`. -/
def locallyAdmissible (g : ℕ) (R : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ a b : ℕ,
    (a + b) % (g ^ 2 * (g - 1)) = n % (g ^ 2 * (g - 1)) ∧
    a % g ^ 2 ∈ S2X g ∧ b % g ^ 2 ∈ S2X g ∧
    a % (g - 1) = b % (g - 1) ∧ R (a % (g - 1))

/-! ## 1. Base-`g` digit and carry helpers -/

private lemma mod_pow_succ_eq {g j x : ℕ} (_hg : 2 ≤ g) :
    x % g ^ (j + 1) = x % g ^ j + g ^ j * digit g j x := by
  have hdiv := Nat.div_add_mod (x % g ^ (j + 1)) (g ^ j)
  have hdvd : g ^ j ∣ g ^ (j + 1) := Nat.pow_dvd_pow g (Nat.le_succ j)
  rw [Nat.mod_mod_of_dvd x hdvd] at hdiv
  have hq : (x % g ^ (j + 1)) / g ^ j = digit g j x := by
    rw [pow_succ, Nat.mod_mul_right_div_self]; rfl
  rw [hq] at hdiv; omega

private lemma carryAt_zero (g M x : ℕ) : carryAt g 0 M x = 0 := by
  simp [carryAt, Nat.mod_one]

private lemma carryAt_succ {g j M x : ℕ} (hg : 2 ≤ g) :
    carryAt g (j + 1) M x = if digit g j M < digit g j x + carryAt g j M x then 1 else 0 := by
  unfold carryAt
  rw [mod_pow_succ_eq hg, mod_pow_succ_eq hg]
  have hltM : M % g ^ j < g ^ j := Nat.mod_lt M (by positivity)
  have hltx : x % g ^ j < g ^ j := Nat.mod_lt x (by positivity)
  set dM := digit g j M
  set dx := digit g j x
  by_cases hlt : M % g ^ j < x % g ^ j
  · simp only [hlt, ↓reduceIte]
    by_cases hd : dM < dx + 1
    · have hle : dM ≤ dx := Nat.le_of_lt_succ hd
      have hmul : g ^ j * dM ≤ g ^ j * dx := Nat.mul_le_mul_left (g ^ j) hle
      have h1 : M % g ^ j + g ^ j * dM < x % g ^ j + g ^ j * dx := by linarith
      simp [hd, h1]
    · have hge : dx + 1 ≤ dM := Nat.le_of_not_lt hd
      have hmul : g ^ j * dx + g ^ j ≤ g ^ j * dM := by
        have h := Nat.mul_le_mul_left (g ^ j) hge
        rwa [mul_add, mul_one] at h
      have h1 : ¬ (M % g ^ j + g ^ j * dM < x % g ^ j + g ^ j * dx) := by
        have := Nat.zero_le (M % g ^ j); linarith
      simp [hd, h1]
  · simp only [hlt, ↓reduceIte, add_zero]
    have hge_mod : x % g ^ j ≤ M % g ^ j := Nat.le_of_not_lt hlt
    by_cases hd : dM < dx
    · have hmul : g ^ j * dM + g ^ j ≤ g ^ j * dx := by
        have h := Nat.mul_le_mul_left (g ^ j) (Nat.succ_le_of_lt hd)
        rwa [Nat.mul_succ] at h
      have h1 : M % g ^ j + g ^ j * dM < x % g ^ j + g ^ j * dx := by
        have := Nat.zero_le (x % g ^ j); linarith
      simp [hd, h1]
    · have hle : dx ≤ dM := Nat.le_of_not_lt hd
      have hmul : g ^ j * dx ≤ g ^ j * dM := Nat.mul_le_mul_left (g ^ j) hle
      have h1 : ¬ (M % g ^ j + g ^ j * dM < x % g ^ j + g ^ j * dx) := by linarith
      simp [hd, h1]

private lemma digit_lt {g j x : ℕ} (hg : 2 ≤ g) : digit g j x < g :=
  Nat.mod_lt _ (by omega)

/-- Reconstruct a number in `[0, g^k)` from its `k` base-`g` digits. -/
private def ofDigits (g k : ℕ) (d : Fin k → Fin g) : ℕ :=
  ∑ i : Fin k, (d i : ℕ) * g ^ (i : ℕ)

private lemma ofDigits_lt {g k : ℕ} (hg : 2 ≤ g) (d : Fin k → Fin g) :
    ofDigits g k d < g ^ k := by
  induction k with
  | zero => simp [ofDigits]
  | succ k ih =>
    unfold ofDigits
    rw [Fin.sum_univ_castSucc]
    have hlo : ∑ i : Fin k, (d i.castSucc : ℕ) * g ^ (i : ℕ) < g ^ k := ih (fun i => d i.castSucc)
    have hhi : (d (Fin.last k) : ℕ) + 1 ≤ g := (d (Fin.last k)).isLt
    have hmul : ((d (Fin.last k) : ℕ) + 1) * g ^ k ≤ g * g ^ k := Nat.mul_le_mul_right (g ^ k) hhi
    rw [add_mul, one_mul, ← pow_succ'] at hmul
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

private lemma digit_ofDigits {g k : ℕ} (hg : 2 ≤ g) (d : Fin k → Fin g) (j : Fin k) :
    digit g j.1 (ofDigits g k d) = (d j).1 := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    unfold ofDigits
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set lo := ∑ i : Fin k, (d i.castSucc : ℕ) * g ^ (i : ℕ)
    have hlo_lt : lo < g ^ k := ofDigits_lt hg (fun i => d i.castSucc)
    cases j using Fin.lastCases with
    | last =>
      unfold digit
      simp only [Fin.val_last]
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, zero_add,
        Nat.mod_eq_of_lt (d (Fin.last k)).isLt]
    | cast i =>
      simp only [Fin.val_castSucc]
      have hpow : g ^ k = g ^ (i.1 + 1) * g ^ (k - (i.1 + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.succ_le_of_lt i.isLt)]
      unfold digit
      have hdiv_eq : (lo + (d (Fin.last k) : ℕ) * g ^ k) / g ^ i.1 =
          lo / g ^ i.1 + (d (Fin.last k) : ℕ) * g * g ^ (k - (i.1 + 1)) := by
        have hpow2 : g ^ k = g ^ i.1 * (g * g ^ (k - (i.1 + 1))) := by
          rw [hpow, pow_succ, mul_assoc]
        rw [hpow2, ← mul_assoc, mul_comm ((d (Fin.last k) : ℕ)) (g ^ i.1), mul_assoc,
          Nat.add_mul_div_left _ _ (by positivity)]
        ring
      rw [hdiv_eq, mul_assoc, Nat.mul_comm g _, ← mul_assoc, Nat.add_mul_mod_self_right]
      exact ih (fun t => d t.castSucc) i

private lemma ofDigits_inj {g k : ℕ} (hg : 2 ≤ g) :
    Function.Injective (ofDigits g k) := by
  intro d₁ d₂ heq
  funext j
  ext
  have := congrArg (digit g j.1) heq
  rwa [digit_ofDigits hg, digit_ofDigits hg] at this

private lemma carryAt_depends_below {g j M x₁ x₂ : ℕ} (hg : 2 ≤ g)
    (hdig : ∀ i < j, digit g i x₁ = digit g i x₂) :
    carryAt g j M x₁ = carryAt g j M x₂ := by
  induction j with
  | zero => simp [carryAt_zero]
  | succ j ih =>
    rw [carryAt_succ hg, carryAt_succ hg,
      ih (fun i hi => hdig i (Nat.lt_succ_of_lt hi)),
      hdig j (Nat.lt_succ_self j)]

private lemma carryAt_zero_prop {g M x j₁ j₂ : ℕ} (hg : 2 ≤ g) (_h12 : j₁ ≤ j₂)
    (hc : carryAt g j₁ M x = 0)
    (hm : ∀ j, j₁ ≤ j → j < j₂ → digit g j M = g - 1) :
    ∀ j, j₁ ≤ j → j ≤ j₂ → carryAt g j M x = 0 := by
  intro j hj1 hj2
  induction j with
  | zero => simp [carryAt_zero]
  | succ j ih =>
    by_cases heq : j + 1 = j₁
    · rwa [heq]
    · have hlt : j₁ ≤ j := by omega
      have hcj : carryAt g j M x = 0 := ih hlt (by omega)
      rw [carryAt_succ hg, hcj, add_zero, hm j hlt (by omega)]
      have hdx : digit g j x ≤ g - 1 := Nat.le_sub_one_of_lt (digit_lt hg)
      have : ¬ (g - 1 < digit g j x) := by omega
      simp [this]

private lemma carryAt_one_prop {g M x j₁ j₂ : ℕ} (hg : 2 ≤ g) (_h12 : j₁ ≤ j₂)
    (hc : carryAt g j₁ M x = 1)
    (hm : ∀ j, j₁ ≤ j → j < j₂ → digit g j M = 0) :
    ∀ j, j₁ ≤ j → j ≤ j₂ → carryAt g j M x = 1 := by
  intro j hj1 hj2
  induction j with
  | zero =>
    have h0 : j₁ = 0 := by omega
    subst h0; rw [carryAt_zero] at hc; omega
  | succ j ih =>
    by_cases heq : j + 1 = j₁
    · rwa [heq]
    · have hlt : j₁ ≤ j := by omega
      have hcj : carryAt g j M x = 1 := ih hlt (by omega)
      rw [carryAt_succ hg, hcj, hm j hlt (by omega)]
      simp

private lemma carryCount_split {g k c M x : ℕ} (hc : c ≤ k) :
    carryCount g k M x =
      (∑ j ∈ Finset.Icc 1 c, carryAt g j M x) +
      (∑ j ∈ Finset.Icc (c + 1) k, carryAt g j M x) := by
  unfold carryCount
  have hunion : Finset.Icc 1 k = Finset.Icc 1 c ∪ Finset.Icc (c + 1) k := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 c) (Finset.Icc (c + 1) k) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_Icc] at hj1 hj2; omega
  rw [hunion, Finset.sum_union hdisj]

/-- Double-counting fiber bound: if for every `d : Fin k → Fin g` there are at least `m`
tuples `d'` agreeing with `d` off `R` that have `carryCount g k M (ofDigits g k d') % 2 = π`,
then `#{x < g^k | carryCount g k M x % 2 = π} * g^R.card ≥ m * g^k`. -/
private lemma card_filter_ge_of_fiber {g k M π : ℕ} (hg : 2 ≤ g) (R : Finset (Fin k))
    (m : ℕ)
    (hfiber : ∀ d : Fin k → Fin g,
      ((Finset.univ.filter (fun d' : Fin k → Fin g =>
        (∀ i ∉ R, d' i = d i) ∧ carryCount g k M (ofDigits g k d') % 2 = π)).card) ≥ m) :
    ((Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)).card * g ^ R.card ≥
      m * g ^ k := by
  let Good : Finset (Fin k → Fin g) :=
    Finset.univ.filter (fun d => carryCount g k M (ofDigits g k d) % 2 = π)
  have hGood_le : Good.card ≤ ((Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)).card := by
    refine Finset.card_le_card_of_injOn (ofDigits g k) ?_ ?_
    · intro d hd
      simp only [Finset.mem_coe, Good, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨ofDigits_lt hg d, hd⟩
    · intro d₁ _ d₂ _ h; exact ofDigits_inj hg h
  let P : Finset ((Fin k → Fin g) × (Fin k → Fin g)) :=
    (Finset.univ ×ˢ Good).filter (fun p => ∀ i ∉ R, p.2 i = p.1 i)
  have hP_lo : P.card ≥ m * g ^ k := by
    have h1 : P.card = ∑ d : Fin k → Fin g,
        (Good.filter (fun d' => ∀ i ∉ R, d' i = d i)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.card_filter]
    rw [h1]
    have h2 : ∑ _d : Fin k → Fin g, m ≤ ∑ d : Fin k → Fin g,
        (Good.filter (fun d' => ∀ i ∉ R, d' i = d i)).card := by
      refine Finset.sum_le_sum fun d _ => ?_
      have heq : Good.filter (fun d' => ∀ i ∉ R, d' i = d i) =
          Finset.univ.filter (fun d' => (∀ i ∉ R, d' i = d i) ∧ carryCount g k M (ofDigits g k d') % 2 = π) := by
        ext d'; simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
      rw [heq]; exact hfiber d
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin] at h2
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    linarith
  have hP_hi : P.card ≤ Good.card * g ^ R.card := by
    have h1 : P.card = ∑ d' ∈ Good,
        (Finset.univ.filter (fun d : Fin k → Fin g => ∀ i ∉ R, d' i = d i)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun d' _ => ?_
      rw [Finset.card_filter]
    rw [h1]
    have hfib : ∀ d' : Fin k → Fin g,
        (Finset.univ.filter (fun d : Fin k → Fin g => ∀ i ∉ R, d' i = d i)).card ≤ g ^ R.card := by
      intro d'
      refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (R → Fin g))) (fun d => fun r : R => d r.1) ?_ ?_).trans ?_
      · intro _ _; exact Finset.mem_univ _
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
        funext i
        by_cases hi : i ∈ R
        · exact congrFun heq ⟨i, hi⟩
        · rw [← hd₁ i hi, hd₂ i hi]
      · simp [Fintype.card_pi, Fintype.card_fin]
    calc ∑ d' ∈ Good, (Finset.univ.filter (fun d : Fin k → Fin g => ∀ i ∉ R, d' i = d i)).card
        ≤ ∑ _d' ∈ Good, g ^ R.card := Finset.sum_le_sum fun d' _ => hfib d'
      _ = Good.card * g ^ R.card := by rw [Finset.sum_const, smul_eq_mul]
  have hmul : Good.card * g ^ R.card ≤
      ((Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)).card * g ^ R.card :=
    Nat.mul_le_mul_right _ hGood_le
  omega

/-- Helper for Case 3 of `lem:bgr-sq-carry`: for any `j₀ ≥ 1` with `digit g j₀ M = 0` and
`π < 2`, `#{x < g^(j₀ + 1) : carryCount g (j₀ + 1) M x ≡ π (mod 2)} * g^3 ≥ (g - 1) * g^(j₀ + 1)`. -/
private lemma lem_bgr_sq_carry_case3_lower {g j₀ M π : ℕ} (hg : 2 ≤ g) (hj₀ : 1 ≤ j₀)
    (hm0 : digit g j₀ M = 0) (hπ : π < 2) :
    (g - 1) * g ^ (j₀ + 1) ≤
      ((Finset.range (g ^ (j₀ + 1))).filter (fun x => carryCount g (j₀ + 1) M x % 2 = π)).card * g ^ 3 := by
  let L := j₀ + 1
  by_cases hex_pos : ∃ i ≤ j₀, 1 ≤ digit g i M
  · have hne_i : ((Finset.range L).filter (fun i => 1 ≤ digit g i M)).Nonempty := by
      obtain ⟨i, hi1, hi2⟩ := hex_pos
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hi2⟩⟩
    set i₀ := ((Finset.range L).filter (fun i => 1 ≤ digit g i M)).max' hne_i
    have hi₀_mem := Finset.max'_mem _ hne_i
    have hi₀_le : i₀ ≤ j₀ := by have := Finset.mem_range.1 (Finset.mem_filter.1 hi₀_mem).1; omega
    have hi₀_pos : 1 ≤ digit g i₀ M := (Finset.mem_filter.1 hi₀_mem).2
    have hi₀_lt : i₀ < j₀ := by
      by_contra hge
      have heq : i₀ = j₀ := by omega
      rw [heq, hm0] at hi₀_pos; omega
    have hi₀_hi : ∀ j, i₀ < j → j ≤ j₀ → digit g j M = 0 := by
      intro j hj1 hj2
      by_contra hne'
      have hmem : j ∈ (Finset.range L).filter (fun i => 1 ≤ digit g i M) :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩
      have hle := Finset.le_max' _ j hmem
      omega
    by_cases hi₀_adj : i₀ = j₀ - 1
    · -- Subcase 3b: i₀ = j₀ - 1. Constrain R = {i₀, j₀} (size 2, m = 1)
      let p0 : Fin L := ⟨i₀, by omega⟩
      let p1 : Fin L := ⟨j₀, by omega⟩
      have hp01 : p0 ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp only [p0, p1] at this; omega
      have h1 := card_filter_ge_of_fiber (g := g) (k := L) (M := M) (π := π) hg {p0, p1} 1 (by
        intro d
        let d0 : Fin L → Fin g := Function.update (Function.update d p0 ⟨0, by omega⟩) p1 ⟨0, by omega⟩
        let d1 : Fin L → Fin g := Function.update (Function.update d p0 ⟨0, by omega⟩) p1 ⟨1, by omega⟩
        have hlo0 : ∀ i < i₀, digit g i (ofDigits g L d0) = digit g i (ofDigits g L d) := by
          intro i hi; rw [digit_ofDigits hg d0 ⟨i, by omega⟩, digit_ofDigits hg d ⟨i, by omega⟩]
          have hn0 : (⟨i, by omega⟩ : Fin L) ≠ p0 := by intro h; have := congrArg Fin.val h; dsimp only [p0] at this; omega
          have hn1 : (⟨i, by omega⟩ : Fin L) ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp only [p1] at this; omega
          simp [d0, Function.update_of_ne hn1, Function.update_of_ne hn0]
        have hlo1 : ∀ i < i₀, digit g i (ofDigits g L d1) = digit g i (ofDigits g L d) := by
          intro i hi; rw [digit_ofDigits hg d1 ⟨i, by omega⟩, digit_ofDigits hg d ⟨i, by omega⟩]
          have hn0 : (⟨i, by omega⟩ : Fin L) ≠ p0 := by intro h; have := congrArg Fin.val h; dsimp only [p0] at this; omega
          have hn1 : (⟨i, by omega⟩ : Fin L) ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp only [p1] at this; omega
          simp [d1, Function.update_of_ne hn1, Function.update_of_ne hn0]
        have hpre0 : ∑ j ∈ Finset.Icc 1 i₀, carryAt g j M (ofDigits g L d0) =
            ∑ j ∈ Finset.Icc 1 i₀, carryAt g j M (ofDigits g L d) :=
          Finset.sum_congr rfl fun j hj => carryAt_depends_below hg fun i hi =>
            hlo0 i (lt_of_lt_of_le hi (Finset.mem_Icc.1 hj).2)
        have hpre1 : ∑ j ∈ Finset.Icc 1 i₀, carryAt g j M (ofDigits g L d1) =
            ∑ j ∈ Finset.Icc 1 i₀, carryAt g j M (ofDigits g L d) :=
          Finset.sum_congr rfl fun j hj => carryAt_depends_below hg fun i hi =>
            hlo1 i (lt_of_lt_of_le hi (Finset.mem_Icc.1 hj).2)
        have hc0_j0 : carryAt g j₀ M (ofDigits g L d0) = 0 := by
          have hj_eq : j₀ = i₀ + 1 := by omega
          have hcs := carryAt_succ (g := g) (j := i₀) (M := M) (x := ofDigits g L d0) hg
          rw [← hj_eq] at hcs
          have hdig : digit g i₀ (ofDigits g L d0) = 0 := by
            rw [digit_ofDigits hg d0 p0]; simp [d0, Function.update_of_ne hp01]
          have hci : carryAt g i₀ M (ofDigits g L d0) ≤ 1 := by unfold carryAt; split_ifs <;> omega
          rw [hcs, hdig, zero_add]
          have : ¬ (digit g i₀ M < carryAt g i₀ M (ofDigits g L d0)) := by omega
          simp [this]
        have hc0_j1 : carryAt g L M (ofDigits g L d0) = 0 := by
          have hcs := carryAt_succ (g := g) (j := j₀) (M := M) (x := ofDigits g L d0) hg
          have hdig : digit g j₀ (ofDigits g L d0) = 0 := by
            rw [digit_ofDigits hg d0 p1]; simp [d0]
          rw [hcs, hc0_j0, hm0, hdig]; simp
        have hc1_j0 : carryAt g j₀ M (ofDigits g L d1) = 0 := by
          have hj_eq : j₀ = i₀ + 1 := by omega
          have hcs := carryAt_succ (g := g) (j := i₀) (M := M) (x := ofDigits g L d1) hg
          rw [← hj_eq] at hcs
          have hdig : digit g i₀ (ofDigits g L d1) = 0 := by
            rw [digit_ofDigits hg d1 p0]; simp [d1, Function.update_of_ne hp01]
          have hci : carryAt g i₀ M (ofDigits g L d1) ≤ 1 := by unfold carryAt; split_ifs <;> omega
          rw [hcs, hdig, zero_add]
          have : ¬ (digit g i₀ M < carryAt g i₀ M (ofDigits g L d1)) := by omega
          simp [this]
        have hc1_j1 : carryAt g L M (ofDigits g L d1) = 1 := by
          have hcs := carryAt_succ (g := g) (j := j₀) (M := M) (x := ofDigits g L d1) hg
          have hdig : digit g j₀ (ofDigits g L d1) = 1 := by
            rw [digit_ofDigits hg d1 p1]; simp [d1]
          rw [hcs, hc1_j0, hm0, hdig]; simp
        have hIcc : Finset.Icc (i₀ + 1) L = {j₀, L} := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
        have hjL : j₀ ≠ L := by omega
        have hcc0 : carryCount g L M (ofDigits g L d0) =
            ∑ j ∈ Finset.Icc 1 i₀, carryAt g j M (ofDigits g L d) := by
          rw [carryCount_split (by omega : i₀ ≤ L), hpre0, hIcc, Finset.sum_pair hjL, hc0_j0, hc0_j1]
          simp
        have hcc1 : carryCount g L M (ofDigits g L d1) =
            (∑ j ∈ Finset.Icc 1 i₀, carryAt g j M (ofDigits g L d)) + 1 := by
          rw [carryCount_split (by omega : i₀ ≤ L), hpre1, hIcc, Finset.sum_pair hjL, hc1_j0, hc1_j1, zero_add]
        have hpar : carryCount g L M (ofDigits g L d0) % 2 = π ∨ carryCount g L M (ofDigits g L d1) % 2 = π := by
          omega
        rcases hpar with h0 | h1'
        · exact Finset.one_le_card.2 ⟨d0, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            ⟨fun i hi => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              simp [d0, Function.update_of_ne hi.2, Function.update_of_ne hi.1], h0⟩⟩⟩
        · exact Finset.one_le_card.2 ⟨d1, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            ⟨fun i hi => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              simp [d1, Function.update_of_ne hi.2, Function.update_of_ne hi.1], h1'⟩⟩⟩)
      rw [Finset.card_pair hp01, one_mul] at h1
      have hstep : ((Finset.range (g ^ L)).filter (fun x => carryCount g L M x % 2 = π)).card * g ^ 3 =
          (((Finset.range (g ^ L)).filter (fun x => carryCount g L M x % 2 = π)).card * g ^ 2) * g := by ring
      rw [hstep]
      calc (g - 1) * g ^ L ≤ g * g ^ L := Nat.mul_le_mul_right _ (by omega)
        _ = g ^ L * g := by ring
        _ ≤ (((Finset.range (g ^ L)).filter (fun x => carryCount g L M x % 2 = π)).card * g ^ 2) * g :=
            Nat.mul_le_mul_right _ h1
    · -- Subcase 3c: 0 ≤ i₀ < j₀ - 1. Constrain R = {i₀, i₀ + 1, i₀ + 2} (size 3, m = g - 1)
      let p0 : Fin L := ⟨i₀, by omega⟩
      let p1 : Fin L := ⟨i₀ + 1, by omega⟩
      let p2 : Fin L := ⟨i₀ + 2, by omega⟩
      have hp01 : p0 ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp only [p0, p1] at this; omega
      have hp02 : p0 ≠ p2 := by intro h; have := congrArg Fin.val h; dsimp only [p0, p2] at this; omega
      have hp12 : p1 ≠ p2 := by intro h; have := congrArg Fin.val h; dsimp only [p1, p2] at this; omega
      have hRcard : ({p0, p1, p2} : Finset (Fin L)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hp01, hp02]), Finset.card_pair hp12]
      have h1 := card_filter_ge_of_fiber (g := g) (k := L) (M := M) (π := π) hg {p0, p1, p2} (g - 1) (by
        intro d
        let mkA : Fin (g - 1) → (Fin L → Fin g) := fun r =>
          Function.update (Function.update (Function.update d p0 ⟨0, by omega⟩) p1 ⟨r.1 + 1, by omega⟩) p2 ⟨0, by omega⟩
        let mkB : Fin (g - 1) → (Fin L → Fin g) := fun r =>
          Function.update (Function.update (Function.update d p0 ⟨0, by omega⟩) p1 ⟨0, by omega⟩) p2 ⟨r.1 + 1, by omega⟩
        have hccA : ∀ r : Fin (g - 1), carryCount g L M (ofDigits g L (mkA r)) =
            (∑ j ∈ Finset.Icc 1 i₀, carryAt g j M (ofDigits g L d)) + (j₀ - i₀) := by
          intro r
          have hlo : ∀ i < i₀, digit g i (ofDigits g L (mkA r)) = digit g i (ofDigits g L d) := by
            intro i hi; rw [digit_ofDigits hg (mkA r) ⟨i, by omega⟩, digit_ofDigits hg d ⟨i, by omega⟩]
            have hn0 : (⟨i, by omega⟩ : Fin L) ≠ p0 := by intro h; have := congrArg Fin.val h; dsimp only [p0] at this; omega
            have hn1 : (⟨i, by omega⟩ : Fin L) ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp only [p1] at this; omega
            have hn2 : (⟨i, by omega⟩ : Fin L) ≠ p2 := by intro h; have := congrArg Fin.val h; dsimp only [p2] at this; omega
            simp [mkA, Function.update_of_ne hn2, Function.update_of_ne hn1, Function.update_of_ne hn0]
          have hpre : ∑ j ∈ Finset.Icc 1 i₀, carryAt g j M (ofDigits g L (mkA r)) =
              ∑ j ∈ Finset.Icc 1 i₀, carryAt g j M (ofDigits g L d) :=
            Finset.sum_congr rfl fun j hj => carryAt_depends_below hg fun i hi =>
              hlo i (lt_of_lt_of_le hi (Finset.mem_Icc.1 hj).2)
          have hc1 : carryAt g (i₀ + 1) M (ofDigits g L (mkA r)) = 0 := by
            have hdig : digit g i₀ (ofDigits g L (mkA r)) = 0 := by
              rw [digit_ofDigits hg (mkA r) p0]; simp [mkA, Function.update_of_ne hp02, Function.update_of_ne hp01]
            have hci : carryAt g i₀ M (ofDigits g L (mkA r)) ≤ 1 := by unfold carryAt; split_ifs <;> omega
            rw [carryAt_succ hg, hdig, zero_add]
            have : ¬ (digit g i₀ M < carryAt g i₀ M (ofDigits g L (mkA r))) := by omega
            simp [this]
          have hc2 : carryAt g (i₀ + 2) M (ofDigits g L (mkA r)) = 1 := by
            rw [carryAt_succ hg, hc1, hi₀_hi (i₀ + 1) (by omega) (by omega), digit_ofDigits hg (mkA r) p1]
            simp [mkA, Function.update_of_ne hp12]
          have hhi : ∀ j ∈ Finset.Icc (i₀ + 2) L, carryAt g j M (ofDigits g L (mkA r)) = 1 := fun j hj =>
            carryAt_one_prop hg (by omega) hc2 (fun i hi1 hi2 => hi₀_hi i (by omega) (by omega))
              j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
          rw [carryCount_split (by omega : i₀ ≤ L), hpre]
          have hun : Finset.Icc (i₀ + 1) L = insert (i₀ + 1) (Finset.Icc (i₀ + 2) L) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hun, Finset.sum_insert (by simp), hc1, zero_add, Finset.sum_congr rfl hhi,
            Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
          congr 1; omega
        have hccB : ∀ r : Fin (g - 1), carryCount g L M (ofDigits g L (mkB r)) =
            (∑ j ∈ Finset.Icc 1 i₀, carryAt g j M (ofDigits g L d)) + (j₀ - i₀ - 1) := by
          intro r
          have hlo : ∀ i < i₀, digit g i (ofDigits g L (mkB r)) = digit g i (ofDigits g L d) := by
            intro i hi; rw [digit_ofDigits hg (mkB r) ⟨i, by omega⟩, digit_ofDigits hg d ⟨i, by omega⟩]
            have hn0 : (⟨i, by omega⟩ : Fin L) ≠ p0 := by intro h; have := congrArg Fin.val h; dsimp only [p0] at this; omega
            have hn1 : (⟨i, by omega⟩ : Fin L) ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp only [p1] at this; omega
            have hn2 : (⟨i, by omega⟩ : Fin L) ≠ p2 := by intro h; have := congrArg Fin.val h; dsimp only [p2] at this; omega
            simp [mkB, Function.update_of_ne hn2, Function.update_of_ne hn1, Function.update_of_ne hn0]
          have hpre : ∑ j ∈ Finset.Icc 1 i₀, carryAt g j M (ofDigits g L (mkB r)) =
              ∑ j ∈ Finset.Icc 1 i₀, carryAt g j M (ofDigits g L d) :=
            Finset.sum_congr rfl fun j hj => carryAt_depends_below hg fun i hi =>
              hlo i (lt_of_lt_of_le hi (Finset.mem_Icc.1 hj).2)
          have hc1 : carryAt g (i₀ + 1) M (ofDigits g L (mkB r)) = 0 := by
            have hdig : digit g i₀ (ofDigits g L (mkB r)) = 0 := by
              rw [digit_ofDigits hg (mkB r) p0]; simp [mkB, Function.update_of_ne hp02, Function.update_of_ne hp01]
            have hci : carryAt g i₀ M (ofDigits g L (mkB r)) ≤ 1 := by unfold carryAt; split_ifs <;> omega
            rw [carryAt_succ hg, hdig, zero_add]
            have : ¬ (digit g i₀ M < carryAt g i₀ M (ofDigits g L (mkB r))) := by omega
            simp [this]
          have hc2 : carryAt g (i₀ + 2) M (ofDigits g L (mkB r)) = 0 := by
            rw [carryAt_succ hg, hc1, hi₀_hi (i₀ + 1) (by omega) (by omega), digit_ofDigits hg (mkB r) p1]
            simp [mkB, Function.update_of_ne hp12]
          have hc3 : carryAt g (i₀ + 3) M (ofDigits g L (mkB r)) = 1 := by
            rw [carryAt_succ hg, hc2, hi₀_hi (i₀ + 2) (by omega) (by omega), digit_ofDigits hg (mkB r) p2]
            simp [mkB]
          have hhi : ∀ j ∈ Finset.Icc (i₀ + 3) L, carryAt g j M (ofDigits g L (mkB r)) = 1 := fun j hj =>
            carryAt_one_prop hg (by omega) hc3 (fun i hi1 hi2 => hi₀_hi i (by omega) (by omega))
              j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
          rw [carryCount_split (by omega : i₀ ≤ L), hpre]
          have hun : Finset.Icc (i₀ + 1) L = insert (i₀ + 1) (insert (i₀ + 2) (Finset.Icc (i₀ + 3) L)) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hun, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hc1, hc2, zero_add, zero_add,
            Finset.sum_congr rfl hhi, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
          congr 1; omega
        set pre := ∑ j ∈ Finset.Icc 1 i₀, carryAt g j M (ofDigits g L d)
        by_cases hpar : (pre + (j₀ - i₀)) % 2 = π
        · rw [show g - 1 = (Finset.univ : Finset (Fin (g - 1))).card by simp]
          refine Finset.card_le_card_of_injOn mkA ?_ ?_
          · intro r _
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun i hi => ?_, by rw [hccA r]; exact hpar⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [mkA, Function.update_of_ne hi.2.2, Function.update_of_ne hi.2.1, Function.update_of_ne hi.1]
          · intro r₁ _ r₂ _ heq
            have h := congrFun heq p1
            simp [mkA, Function.update_of_ne hp12] at h
            ext; omega
        · have hparB : (pre + (j₀ - i₀ - 1)) % 2 = π := by omega
          rw [show g - 1 = (Finset.univ : Finset (Fin (g - 1))).card by simp]
          refine Finset.card_le_card_of_injOn mkB ?_ ?_
          · intro r _
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun i hi => ?_, by rw [hccB r]; exact hparB⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [mkB, Function.update_of_ne hi.2.2, Function.update_of_ne hi.2.1, Function.update_of_ne hi.1]
          · intro r₁ _ r₂ _ heq
            have h := congrFun heq p2
            simp [mkB] at h
            ext; omega)
      rw [hRcard] at h1
      exact h1
  · -- Subcase 3a: ∀ i ≤ j₀, digit g i M = 0. Constrain R = {0, 1} (size 2, m = 1)
    have hall0 : ∀ i ≤ j₀, digit g i M = 0 := by
      intro i hi
      by_contra hne
      exact hex_pos ⟨i, hi, by omega⟩
    let p0 : Fin L := ⟨0, by omega⟩
    let p1 : Fin L := ⟨1, by omega⟩
    have hp01 : p0 ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp only [p0, p1] at this; omega
    have h1 := card_filter_ge_of_fiber (g := g) (k := L) (M := M) (π := π) hg {p0, p1} 1 (by
      intro d
      let d0 : Fin L → Fin g := Function.update (Function.update d p0 ⟨1, by omega⟩) p1 ⟨0, by omega⟩
      let d1 : Fin L → Fin g := Function.update (Function.update d p0 ⟨0, by omega⟩) p1 ⟨1, by omega⟩
      have hc0_1 : carryAt g 1 M (ofDigits g L d0) = 1 := by
        rw [carryAt_succ hg, carryAt_zero, hall0 0 (by omega), digit_ofDigits hg d0 p0]
        simp [d0, Function.update_of_ne hp01]
      have hc0_all : ∀ j ∈ Finset.Icc 1 L, carryAt g j M (ofDigits g L d0) = 1 := fun j hj =>
        carryAt_one_prop hg (by omega) hc0_1 (fun i _ hi2 => hall0 i (by omega))
          j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
      have hcc0 : carryCount g L M (ofDigits g L d0) = L := by
        unfold carryCount
        rw [Finset.sum_congr rfl hc0_all, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
        omega
      have hc1_1 : carryAt g 1 M (ofDigits g L d1) = 0 := by
        rw [carryAt_succ hg, carryAt_zero, hall0 0 (by omega), digit_ofDigits hg d1 p0]
        simp [d1, Function.update_of_ne hp01]
      have hc1_2 : carryAt g 2 M (ofDigits g L d1) = 1 := by
        rw [carryAt_succ hg, hc1_1, hall0 1 (by omega), digit_ofDigits hg d1 p1]
        simp [d1]
      have hc1_hi : ∀ j ∈ Finset.Icc 2 L, carryAt g j M (ofDigits g L d1) = 1 := fun j hj =>
        carryAt_one_prop hg (by omega) hc1_2 (fun i _ hi2 => hall0 i (by omega))
          j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
      have hcc1 : carryCount g L M (ofDigits g L d1) = L - 1 := by
        unfold carryCount
        have hun : Finset.Icc 1 L = insert 1 (Finset.Icc 2 L) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hun, Finset.sum_insert (by simp), hc1_1, zero_add, Finset.sum_congr rfl hc1_hi,
          Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
        omega
      have hpar : carryCount g L M (ofDigits g L d0) % 2 = π ∨ carryCount g L M (ofDigits g L d1) % 2 = π := by
        rw [hcc0, hcc1]; omega
      rcases hpar with h0 | h1'
      · exact Finset.one_le_card.2 ⟨d0, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          ⟨fun i hi => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [d0, Function.update_of_ne hi.2, Function.update_of_ne hi.1], h0⟩⟩⟩
      · exact Finset.one_le_card.2 ⟨d1, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          ⟨fun i hi => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [d1, Function.update_of_ne hi.2, Function.update_of_ne hi.1], h1'⟩⟩⟩)
    rw [Finset.card_pair hp01, one_mul] at h1
    have hstep : ((Finset.range (g ^ L)).filter (fun x => carryCount g L M x % 2 = π)).card * g ^ 3 =
        (((Finset.range (g ^ L)).filter (fun x => carryCount g L M x % 2 = π)).card * g ^ 2) * g := by ring
    rw [hstep]
    calc (g - 1) * g ^ L ≤ g * g ^ L := Nat.mul_le_mul_right _ (by omega)
      _ = g ^ L * g := by ring
      _ ≤ (((Finset.range (g ^ L)).filter (fun x => carryCount g L M x % 2 = π)).card * g ^ 2) * g :=
          Nat.mul_le_mul_right _ h1

/-! ## 2. Lemma `lem:bgr-sq-carry` (Paper D9 §4.18) -/

/-- **Paper D9 §4.18 Lemma `lem:bgr-sq-carry`** (natural-number form):
For every `g ≥ 2`, `k ≥ 3`, non-special `M ∈ [g^k, g^(k+1))`, and both `π ∈ {0, 1}`:
`(g - 1)^2 * g^k ≤ #{0 ≤ x < g^k : c_M(x) ≡ π (mod 2)} * g^4`. -/
theorem lem_bgr_sq_carry_nat {g k M π : ℕ} (hg : 2 ≤ g) (hk : 3 ≤ k)
    (_hM_lo : g ^ k ≤ M) (_hM_hi : M < g ^ (k + 1))
    (hnonspec : ∃ j < k, digit g j M ≠ g - 1) (hπ : π < 2) :
    (g - 1) ^ 2 * g ^ k ≤
      ((Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)).card * g ^ 4 := by
  have hne : ((Finset.range k).filter (fun j => digit g j M ≠ g - 1)).Nonempty := by
    obtain ⟨j, hj, hne'⟩ := hnonspec
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hne'⟩⟩
  set j₀ := ((Finset.range k).filter (fun j => digit g j M ≠ g - 1)).max' hne
  have hj₀_mem := Finset.max'_mem _ hne
  have hj₀_lt : j₀ < k := Finset.mem_range.1 (Finset.mem_filter.1 hj₀_mem).1
  have hj₀_ne : digit g j₀ M ≠ g - 1 := (Finset.mem_filter.1 hj₀_mem).2
  have hj₀_hi : ∀ j, j₀ < j → j < k → digit g j M = g - 1 := by
    intro j hj1 hj2
    by_contra hne'
    have hmem : j ∈ (Finset.range k).filter (fun j => digit g j M ≠ g - 1) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hj2, hne'⟩
    have hle := Finset.le_max' _ j hmem
    omega
  have hdg1 : (g - 1) ^ 2 ≤ g ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hdg2 : (g - 1) ^ 2 ≤ (g - 1) * g := by
    rw [sq]; exact Nat.mul_le_mul_left (g - 1) (by omega)
  by_cases hm0 : 1 ≤ digit g j₀ M
  · -- Case 1: 1 ≤ m_{j₀} ≤ g - 2
    have hm_lt : digit g j₀ M < g - 1 := by
      have := digit_lt (x := M) (j := j₀) hg; omega
    by_cases hj₀_top : j₀ = k - 1
    · let p0 : Fin k := ⟨j₀, hj₀_lt⟩
      have h1 := card_filter_ge_of_fiber (g := g) (k := k) (M := M) (π := π) hg {p0} 1 (by
        intro d
        let d0 : Fin k → Fin g := Function.update d p0 ⟨0, by omega⟩
        let d1 : Fin k → Fin g := Function.update d p0 ⟨g - 1, by omega⟩
        have hlo0 : ∀ i < j₀, digit g i (ofDigits g k d0) = digit g i (ofDigits g k d) := by
          intro i hi; rw [digit_ofDigits hg d0 ⟨i, by omega⟩, digit_ofDigits hg d ⟨i, by omega⟩]
          have hne' : (⟨i, by omega⟩ : Fin k) ≠ p0 := by intro h; have := congrArg Fin.val h; dsimp only [p0] at this; omega
          simp [d0, Function.update_of_ne hne']
        have hlo1 : ∀ i < j₀, digit g i (ofDigits g k d1) = digit g i (ofDigits g k d) := by
          intro i hi; rw [digit_ofDigits hg d1 ⟨i, by omega⟩, digit_ofDigits hg d ⟨i, by omega⟩]
          have hne' : (⟨i, by omega⟩ : Fin k) ≠ p0 := by intro h; have := congrArg Fin.val h; dsimp only [p0] at this; omega
          simp [d1, Function.update_of_ne hne']
        have hpre0 : ∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k d0) =
            ∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k d) :=
          Finset.sum_congr rfl fun j hj => carryAt_depends_below hg fun i hi =>
            hlo0 i (lt_of_lt_of_le hi (Finset.mem_Icc.1 hj).2)
        have hpre1 : ∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k d1) =
            ∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k d) :=
          Finset.sum_congr rfl fun j hj => carryAt_depends_below hg fun i hi =>
            hlo1 i (lt_of_lt_of_le hi (Finset.mem_Icc.1 hj).2)
        have hck0 : carryAt g k M (ofDigits g k d0) = 0 := by
          have hk_eq : k = j₀ + 1 := by omega
          have hcs := carryAt_succ (g := g) (j := j₀) (M := M) (x := ofDigits g k d0) hg
          rw [← hk_eq] at hcs
          have hdig : digit g j₀ (ofDigits g k d0) = 0 := by
            rw [digit_ofDigits hg d0 p0]; simp [d0]
          have hcj : carryAt g j₀ M (ofDigits g k d0) ≤ 1 := by unfold carryAt; split_ifs <;> omega
          rw [hcs, hdig, zero_add]
          have : ¬ (digit g j₀ M < carryAt g j₀ M (ofDigits g k d0)) := by omega
          simp [this]
        have hck1 : carryAt g k M (ofDigits g k d1) = 1 := by
          have hk_eq : k = j₀ + 1 := by omega
          have hcs := carryAt_succ (g := g) (j := j₀) (M := M) (x := ofDigits g k d1) hg
          rw [← hk_eq] at hcs
          have hdig : digit g j₀ (ofDigits g k d1) = g - 1 := by
            rw [digit_ofDigits hg d1 p0]; simp [d1]
          rw [hcs, hdig]
          have : digit g j₀ M < g - 1 + carryAt g j₀ M (ofDigits g k d1) := by omega
          simp [this]
        have hcc0 : carryCount g k M (ofDigits g k d0) =
            ∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k d) := by
          rw [carryCount_split (by omega : j₀ ≤ k), hpre0, show Finset.Icc (j₀ + 1) k = {k} by
            ext j; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega, Finset.sum_singleton, hck0, add_zero]
        have hcc1 : carryCount g k M (ofDigits g k d1) =
            (∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k d)) + 1 := by
          rw [carryCount_split (by omega : j₀ ≤ k), hpre1, show Finset.Icc (j₀ + 1) k = {k} by
            ext j; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega, Finset.sum_singleton, hck1]
        have hpar : carryCount g k M (ofDigits g k d0) % 2 = π ∨ carryCount g k M (ofDigits g k d1) % 2 = π := by
          omega
        rcases hpar with hp0 | hp1
        · exact Finset.one_le_card.2 ⟨d0, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            ⟨fun i hi => by
              have hne' : i ≠ p0 := by simpa using hi
              simp [d0, Function.update_of_ne hne'], hp0⟩⟩⟩
        · exact Finset.one_le_card.2 ⟨d1, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            ⟨fun i hi => by
              have hne' : i ≠ p0 := by simpa using hi
              simp [d1, Function.update_of_ne hne'], hp1⟩⟩⟩)
      simp only [Finset.card_singleton, pow_one, one_mul] at h1
      have hstep : ((Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)).card * g ^ 4 =
          (((Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)).card * g) * g ^ 3 := by ring
      rw [hstep]
      calc (g - 1) ^ 2 * g ^ k ≤ g ^ 3 * g ^ k := Nat.mul_le_mul_right _ (by nlinarith)
        _ = g ^ k * g ^ 3 := by ring
        _ ≤ (((Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)).card * g) * g ^ 3 :=
            Nat.mul_le_mul_right _ h1
    · let p0 : Fin k := ⟨j₀, hj₀_lt⟩
      let p1 : Fin k := ⟨j₀ + 1, by omega⟩
      have hp01 : p0 ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp only [p0, p1] at this; omega
      have h1 := card_filter_ge_of_fiber (g := g) (k := k) (M := M) (π := π) hg {p0, p1} 1 (by
        intro d
        let d0 : Fin k → Fin g := Function.update (Function.update d p0 ⟨0, by omega⟩) p1 ⟨0, by omega⟩
        let d1 : Fin k → Fin g := Function.update (Function.update d p0 ⟨g - 1, by omega⟩) p1 ⟨0, by omega⟩
        have hlo0 : ∀ i < j₀, digit g i (ofDigits g k d0) = digit g i (ofDigits g k d) := by
          intro i hi; rw [digit_ofDigits hg d0 ⟨i, by omega⟩, digit_ofDigits hg d ⟨i, by omega⟩]
          have hn0 : (⟨i, by omega⟩ : Fin k) ≠ p0 := by intro h; have := congrArg Fin.val h; dsimp only [p0] at this; omega
          have hn1 : (⟨i, by omega⟩ : Fin k) ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp only [p1] at this; omega
          simp [d0, Function.update_of_ne hn1, Function.update_of_ne hn0]
        have hlo1 : ∀ i < j₀, digit g i (ofDigits g k d1) = digit g i (ofDigits g k d) := by
          intro i hi; rw [digit_ofDigits hg d1 ⟨i, by omega⟩, digit_ofDigits hg d ⟨i, by omega⟩]
          have hn0 : (⟨i, by omega⟩ : Fin k) ≠ p0 := by intro h; have := congrArg Fin.val h; dsimp only [p0] at this; omega
          have hn1 : (⟨i, by omega⟩ : Fin k) ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp only [p1] at this; omega
          simp [d1, Function.update_of_ne hn1, Function.update_of_ne hn0]
        have hpre0 : ∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k d0) =
            ∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k d) :=
          Finset.sum_congr rfl fun j hj => carryAt_depends_below hg fun i hi =>
            hlo0 i (lt_of_lt_of_le hi (Finset.mem_Icc.1 hj).2)
        have hpre1 : ∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k d1) =
            ∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k d) :=
          Finset.sum_congr rfl fun j hj => carryAt_depends_below hg fun i hi =>
            hlo1 i (lt_of_lt_of_le hi (Finset.mem_Icc.1 hj).2)
        have hc0_j01 : carryAt g (j₀ + 1) M (ofDigits g k d0) = 0 := by
          have hdig : digit g j₀ (ofDigits g k d0) = 0 := by
            rw [digit_ofDigits hg d0 p0]; simp [d0, Function.update_of_ne hp01]
          have hcj : carryAt g j₀ M (ofDigits g k d0) ≤ 1 := by unfold carryAt; split_ifs <;> omega
          rw [carryAt_succ hg, hdig, zero_add]
          have : ¬ (digit g j₀ M < carryAt g j₀ M (ofDigits g k d0)) := by omega
          simp [this]
        have hc0_hi : ∀ j ∈ Finset.Icc (j₀ + 1) k, carryAt g j M (ofDigits g k d0) = 0 := fun j hj =>
          carryAt_zero_prop hg (by omega) hc0_j01 (fun i hi1 hi2 => hj₀_hi i (by omega) hi2)
            j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
        have hc1_j01 : carryAt g (j₀ + 1) M (ofDigits g k d1) = 1 := by
          have hdig : digit g j₀ (ofDigits g k d1) = g - 1 := by
            rw [digit_ofDigits hg d1 p0]; simp [d1, Function.update_of_ne hp01]
          rw [carryAt_succ hg, hdig]
          have : digit g j₀ M < g - 1 + carryAt g j₀ M (ofDigits g k d1) := by omega
          simp [this]
        have hc1_j02 : carryAt g (j₀ + 2) M (ofDigits g k d1) = 0 := by
          have hdig : digit g (j₀ + 1) (ofDigits g k d1) = 0 := by
            rw [digit_ofDigits hg d1 p1]; simp [d1]
          rw [carryAt_succ hg, hc1_j01, hdig, hj₀_hi (j₀ + 1) (by omega) (by omega)]
          have : ¬ (g - 1 < 0 + 1) := by omega
          simp [this]
        have hc1_hi : ∀ j ∈ Finset.Icc (j₀ + 2) k, carryAt g j M (ofDigits g k d1) = 0 := fun j hj =>
          carryAt_zero_prop hg (by omega) hc1_j02 (fun i hi1 hi2 => hj₀_hi i (by omega) hi2)
            j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
        have hcc0 : carryCount g k M (ofDigits g k d0) =
            ∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k d) := by
          rw [carryCount_split (by omega : j₀ ≤ k), hpre0, Finset.sum_eq_zero hc0_hi, add_zero]
        have hcc1 : carryCount g k M (ofDigits g k d1) =
            (∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k d)) + 1 := by
          rw [carryCount_split (by omega : j₀ ≤ k), hpre1]
          have hun : Finset.Icc (j₀ + 1) k = insert (j₀ + 1) (Finset.Icc (j₀ + 2) k) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hun, Finset.sum_insert (by simp), hc1_j01, Finset.sum_eq_zero hc1_hi, add_zero]
        have hpar : carryCount g k M (ofDigits g k d0) % 2 = π ∨ carryCount g k M (ofDigits g k d1) % 2 = π := by
          omega
        rcases hpar with hp0 | hp1
        · exact Finset.one_le_card.2 ⟨d0, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            ⟨fun i hi => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              simp [d0, Function.update_of_ne hi.2, Function.update_of_ne hi.1], hp0⟩⟩⟩
        · exact Finset.one_le_card.2 ⟨d1, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            ⟨fun i hi => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              simp [d1, Function.update_of_ne hi.2, Function.update_of_ne hi.1], hp1⟩⟩⟩)
      rw [Finset.card_pair hp01, one_mul] at h1
      have hstep : ((Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)).card * g ^ 4 =
          (((Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)).card * g ^ 2) * g ^ 2 := by ring
      rw [hstep]
      calc (g - 1) ^ 2 * g ^ k ≤ g ^ 2 * g ^ k := Nat.mul_le_mul_right _ hdg1
        _ = g ^ k * g ^ 2 := by ring
        _ ≤ (((Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)).card * g ^ 2) * g ^ 2 :=
            Nat.mul_le_mul_right _ h1
  · have hm_eq0 : digit g j₀ M = 0 := by omega
    by_cases hj₀_le : j₀ ≤ k - 3
    · -- Case 2: m_{j₀} = 0 and j₀ ≤ k - 3
      let p0 : Fin k := ⟨j₀, hj₀_lt⟩
      let p1 : Fin k := ⟨j₀ + 1, by omega⟩
      let p2 : Fin k := ⟨j₀ + 2, by omega⟩
      have hp01 : p0 ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp only [p0, p1] at this; omega
      have hp02 : p0 ≠ p2 := by intro h; have := congrArg Fin.val h; dsimp only [p0, p2] at this; omega
      have hp12 : p1 ≠ p2 := by intro h; have := congrArg Fin.val h; dsimp only [p1, p2] at this; omega
      have hRcard : ({p0, p1, p2} : Finset (Fin k)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hp01, hp02]), Finset.card_pair hp12]
      have h1 := card_filter_ge_of_fiber (g := g) (k := k) (M := M) (π := π) hg {p0, p1, p2} (g - 1) (by
        intro d
        let mkA : Fin (g - 1) → (Fin k → Fin g) := fun r =>
          Function.update (Function.update (Function.update d p0 ⟨r.1 + 1, by omega⟩) p1 ⟨0, by omega⟩) p2 ⟨0, by omega⟩
        let mkB : Fin (g - 1) → (Fin k → Fin g) := fun r =>
          Function.update (Function.update (Function.update d p0 ⟨r.1 + 1, by omega⟩) p1 ⟨g - 1, by omega⟩) p2 ⟨0, by omega⟩
        have hccA : ∀ r : Fin (g - 1), carryCount g k M (ofDigits g k (mkA r)) =
            (∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k d)) + 1 := by
          intro r
          have hlo : ∀ i < j₀, digit g i (ofDigits g k (mkA r)) = digit g i (ofDigits g k d) := by
            intro i hi; rw [digit_ofDigits hg (mkA r) ⟨i, by omega⟩, digit_ofDigits hg d ⟨i, by omega⟩]
            have hn0 : (⟨i, by omega⟩ : Fin k) ≠ p0 := by intro h; have := congrArg Fin.val h; dsimp only [p0] at this; omega
            have hn1 : (⟨i, by omega⟩ : Fin k) ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp only [p1] at this; omega
            have hn2 : (⟨i, by omega⟩ : Fin k) ≠ p2 := by intro h; have := congrArg Fin.val h; dsimp only [p2] at this; omega
            simp [mkA, Function.update_of_ne hn2, Function.update_of_ne hn1, Function.update_of_ne hn0]
          have hpre : ∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k (mkA r)) =
              ∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k d) :=
            Finset.sum_congr rfl fun j hj => carryAt_depends_below hg fun i hi =>
              hlo i (lt_of_lt_of_le hi (Finset.mem_Icc.1 hj).2)
          have hc1 : carryAt g (j₀ + 1) M (ofDigits g k (mkA r)) = 1 := by
            have hdig : digit g j₀ (ofDigits g k (mkA r)) = r.1 + 1 := by
              rw [digit_ofDigits hg (mkA r) p0]; simp [mkA, Function.update_of_ne hp02, Function.update_of_ne hp01]
            rw [carryAt_succ hg, hm_eq0, hdig]; simp
          have hc2 : carryAt g (j₀ + 2) M (ofDigits g k (mkA r)) = 0 := by
            have hdig : digit g (j₀ + 1) (ofDigits g k (mkA r)) = 0 := by
              rw [digit_ofDigits hg (mkA r) p1]; simp [mkA, Function.update_of_ne hp12]
            rw [carryAt_succ hg, hc1, hdig, hj₀_hi (j₀ + 1) (by omega) (by omega)]
            have : ¬ (g - 1 < 0 + 1) := by omega
            simp [this]
          have hhi : ∀ j ∈ Finset.Icc (j₀ + 2) k, carryAt g j M (ofDigits g k (mkA r)) = 0 := fun j hj =>
            carryAt_zero_prop hg (by omega) hc2 (fun i hi1 hi2 => hj₀_hi i (by omega) hi2)
              j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
          rw [carryCount_split (by omega : j₀ ≤ k), hpre]
          have hun : Finset.Icc (j₀ + 1) k = insert (j₀ + 1) (Finset.Icc (j₀ + 2) k) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hun, Finset.sum_insert (by simp), hc1, Finset.sum_eq_zero hhi, add_zero]
        have hccB : ∀ r : Fin (g - 1), carryCount g k M (ofDigits g k (mkB r)) =
            (∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k d)) + 2 := by
          intro r
          have hlo : ∀ i < j₀, digit g i (ofDigits g k (mkB r)) = digit g i (ofDigits g k d) := by
            intro i hi; rw [digit_ofDigits hg (mkB r) ⟨i, by omega⟩, digit_ofDigits hg d ⟨i, by omega⟩]
            have hn0 : (⟨i, by omega⟩ : Fin k) ≠ p0 := by intro h; have := congrArg Fin.val h; dsimp only [p0] at this; omega
            have hn1 : (⟨i, by omega⟩ : Fin k) ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp only [p1] at this; omega
            have hn2 : (⟨i, by omega⟩ : Fin k) ≠ p2 := by intro h; have := congrArg Fin.val h; dsimp only [p2] at this; omega
            simp [mkB, Function.update_of_ne hn2, Function.update_of_ne hn1, Function.update_of_ne hn0]
          have hpre : ∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k (mkB r)) =
              ∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k d) :=
            Finset.sum_congr rfl fun j hj => carryAt_depends_below hg fun i hi =>
              hlo i (lt_of_lt_of_le hi (Finset.mem_Icc.1 hj).2)
          have hc1 : carryAt g (j₀ + 1) M (ofDigits g k (mkB r)) = 1 := by
            have hdig : digit g j₀ (ofDigits g k (mkB r)) = r.1 + 1 := by
              rw [digit_ofDigits hg (mkB r) p0]; simp [mkB, Function.update_of_ne hp02, Function.update_of_ne hp01]
            rw [carryAt_succ hg, hm_eq0, hdig]; simp
          have hc2 : carryAt g (j₀ + 2) M (ofDigits g k (mkB r)) = 1 := by
            have hdig : digit g (j₀ + 1) (ofDigits g k (mkB r)) = g - 1 := by
              rw [digit_ofDigits hg (mkB r) p1]; simp [mkB, Function.update_of_ne hp12]
            rw [carryAt_succ hg, hc1, hdig, hj₀_hi (j₀ + 1) (by omega) (by omega)]
            have : g - 1 < g - 1 + 1 := by omega
            simp [this]
          have hc3 : carryAt g (j₀ + 3) M (ofDigits g k (mkB r)) = 0 := by
            have hdig : digit g (j₀ + 2) (ofDigits g k (mkB r)) = 0 := by
              rw [digit_ofDigits hg (mkB r) p2]; simp [mkB]
            rw [carryAt_succ hg, hc2, hdig, hj₀_hi (j₀ + 2) (by omega) (by omega)]
            have : ¬ (g - 1 < 0 + 1) := by omega
            simp [this]
          have hhi : ∀ j ∈ Finset.Icc (j₀ + 3) k, carryAt g j M (ofDigits g k (mkB r)) = 0 := fun j hj =>
            carryAt_zero_prop hg (by omega) hc3 (fun i hi1 hi2 => hj₀_hi i (by omega) hi2)
              j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
          rw [carryCount_split (by omega : j₀ ≤ k), hpre]
          have hun : Finset.Icc (j₀ + 1) k = insert (j₀ + 1) (insert (j₀ + 2) (Finset.Icc (j₀ + 3) k)) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hun, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hc1, hc2,
            Finset.sum_eq_zero hhi, add_zero, ← add_assoc]
        set pre := ∑ j ∈ Finset.Icc 1 j₀, carryAt g j M (ofDigits g k d)
        by_cases hpar : (pre + 1) % 2 = π
        · rw [show g - 1 = (Finset.univ : Finset (Fin (g - 1))).card by simp]
          refine Finset.card_le_card_of_injOn mkA ?_ ?_
          · intro r _
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun i hi => ?_, by rw [hccA r]; exact hpar⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [mkA, Function.update_of_ne hi.2.2, Function.update_of_ne hi.2.1, Function.update_of_ne hi.1]
          · intro r₁ _ r₂ _ heq
            have h := congrFun heq p0
            simp [mkA, Function.update_of_ne hp02, Function.update_of_ne hp01] at h
            ext; omega
        · have hparB : (pre + 2) % 2 = π := by omega
          rw [show g - 1 = (Finset.univ : Finset (Fin (g - 1))).card by simp]
          refine Finset.card_le_card_of_injOn mkB ?_ ?_
          · intro r _
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun i hi => ?_, by rw [hccB r]; exact hparB⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [mkB, Function.update_of_ne hi.2.2, Function.update_of_ne hi.2.1, Function.update_of_ne hi.1]
          · intro r₁ _ r₂ _ heq
            have h := congrFun heq p0
            simp [mkB, Function.update_of_ne hp02, Function.update_of_ne hp01] at h
            ext; omega)
      rw [hRcard] at h1
      have hstep : ((Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)).card * g ^ 4 =
          (((Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)).card * g ^ 3) * g := by ring
      rw [hstep]
      calc (g - 1) ^ 2 * g ^ k ≤ ((g - 1) * g) * g ^ k := Nat.mul_le_mul_right _ hdg2
        _ = ((g - 1) * g ^ k) * g := by ring
        _ ≤ (((Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)).card * g ^ 3) * g :=
            Nat.mul_le_mul_right _ h1
    · -- Case 3: m_{j₀} = 0 and j₀ ∈ {k - 2, k - 1}
      have hlo := lem_bgr_sq_carry_case3_lower hg (by omega : 1 ≤ j₀) hm_eq0 hπ
      by_cases hj₀_top : j₀ = k - 1
      · have hkeq : j₀ + 1 = k := by omega
        rw [hkeq] at hlo
        have hstep : ((Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)).card * g ^ 4 =
            (((Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)).card * g ^ 3) * g := by ring
        rw [hstep]
        calc (g - 1) ^ 2 * g ^ k ≤ ((g - 1) * g) * g ^ k := Nat.mul_le_mul_right _ hdg2
          _ = ((g - 1) * g ^ k) * g := by ring
          _ ≤ (((Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)).card * g ^ 3) * g :=
              Nat.mul_le_mul_right _ hlo
      · have hj₀_eq : j₀ + 1 = k - 1 := by omega
        rw [hj₀_eq] at hlo
        let Slo := (Finset.range (g ^ (k - 1))).filter (fun x => carryCount g (k - 1) M x % 2 = π)
        let Shi := (Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)
        have hprod_le : (Slo ×ˢ Finset.range (g - 1)).card ≤ Shi.card := by
          refine Finset.card_le_card_of_injOn (fun p => p.1 + g ^ (k - 1) * p.2) ?_ ?_
          · intro ⟨xlo, xhi⟩ hp
            simp only [Finset.mem_coe, Finset.mem_product, Slo, Finset.mem_filter, Finset.mem_range] at hp
            simp only [Finset.mem_coe, Shi, Finset.mem_filter, Finset.mem_range]
            have hpow : g ^ k = g ^ (k - 1) * g := by
              have : k = (k - 1) + 1 := by omega
              conv_lhs => rw [this, pow_succ]
            have hlt : xlo + g ^ (k - 1) * xhi < g ^ k := by
              rw [hpow]
              have h1 : g ^ (k - 1) * (xhi + 1) ≤ g ^ (k - 1) * g := Nat.mul_le_mul_left _ (by omega)
              rw [mul_add, mul_one] at h1; omega
            have hdig_lo : ∀ j < k - 1, digit g j (xlo + g ^ (k - 1) * xhi) = digit g j xlo := by
              intro j hj
              unfold digit
              have hpowj : g ^ (k - 1) = g ^ j * (g * g ^ (k - 1 - (j + 1))) := by
                rw [← pow_succ', ← pow_add]; congr 1; omega
              rw [hpowj, mul_assoc, Nat.add_mul_div_left _ _ (by positivity),
                mul_assoc, Nat.add_mul_mod_self_left]
            have hdig_top : digit g (k - 1) (xlo + g ^ (k - 1) * xhi) = xhi := by
              unfold digit
              rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hp.1.1, zero_add,
                Nat.mod_eq_of_lt (by omega : xhi < g)]
            have hpre : carryCount g (k - 1) M (xlo + g ^ (k - 1) * xhi) = carryCount g (k - 1) M xlo :=
              Finset.sum_congr rfl fun j hj => carryAt_depends_below hg fun i hi =>
                hdig_lo i (lt_of_lt_of_le hi (Finset.mem_Icc.1 hj).2)
            have hck : carryAt g k M (xlo + g ^ (k - 1) * xhi) = 0 := by
              have hk_eq : k = (k - 1) + 1 := by omega
              have hcs := carryAt_succ (g := g) (j := k - 1) (M := M) (x := xlo + g ^ (k - 1) * xhi) hg
              rw [← hk_eq] at hcs
              rw [hcs, hdig_top, hj₀_hi (k - 1) (by omega) (by omega)]
              have hcj : carryAt g (k - 1) M (xlo + g ^ (k - 1) * xhi) ≤ 1 := by
                unfold carryAt; split_ifs <;> omega
              have : ¬ (g - 1 < xhi + carryAt g (k - 1) M (xlo + g ^ (k - 1) * xhi)) := by omega
              simp [this]
            have hcc : carryCount g k M (xlo + g ^ (k - 1) * xhi) = carryCount g (k - 1) M xlo := by
              unfold carryCount
              have hun : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
                ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hun, Finset.sum_insert (by simp; omega), hck, zero_add]
              exact hpre
            exact ⟨hlt, by rw [hcc]; exact hp.1.2⟩
          · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
            simp only [Finset.mem_coe, Finset.mem_product, Slo, Finset.mem_filter, Finset.mem_range] at h1 h2
            have hmod := congrArg (· % g ^ (k - 1)) heq
            rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt h1.1.1, Nat.mod_eq_of_lt h2.1.1] at hmod
            have hdiv := congrArg (· / g ^ (k - 1)) heq
            rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
              Nat.div_eq_of_lt h1.1.1, Nat.div_eq_of_lt h2.1.1, zero_add, zero_add] at hdiv
            exact Prod.ext hmod hdiv
        rw [Finset.card_product, Finset.card_range] at hprod_le
        have hpow : g ^ k = g ^ (k - 1) * g := by
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
        calc (g - 1) ^ 2 * g ^ k
            = (g - 1) * ((g - 1) * g ^ (k - 1)) * g := by rw [hpow]; ring
          _ ≤ (g - 1) * (Slo.card * g ^ 3) * g := by
              exact Nat.mul_le_mul_right g (Nat.mul_le_mul_left (g - 1) hlo)
          _ = (Slo.card * (g - 1)) * g ^ 4 := by ring
          _ ≤ Shi.card * g ^ 4 := Nat.mul_le_mul_right (g ^ 4) hprod_le

/-- **Paper D9 §4.18 Lemma `lem:bgr-sq-carry`** (real-number form):
`#{0 ≤ x < g^k : c_M(x) ≡ π (mod 2)} ≥ ((g - 1)^2 / g^4) * g^k`. -/
theorem lem_bgr_sq_carry {g k M π : ℕ} (hg : 2 ≤ g) (hk : 3 ≤ k)
    (hM_lo : g ^ k ≤ M) (hM_hi : M < g ^ (k + 1))
    (hnonspec : ∃ j < k, digit g j M ≠ g - 1) (hπ : π < 2) :
    (((g - 1 : ℝ) ^ 2) / (g : ℝ) ^ 4) * (g : ℝ) ^ k ≤
      (((Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)).card : ℝ) := by
  have hnat := lem_bgr_sq_carry_nat hg hk hM_lo hM_hi hnonspec hπ
  have hreal : (((g - 1 : ℕ) : ℝ) ^ 2) * (g : ℝ) ^ k ≤
      (((Finset.range (g ^ k)).filter (fun x => carryCount g k M x % 2 = π)).card : ℝ) * (g : ℝ) ^ 4 := by
    exact_mod_cast hnat
  have hsub : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := Nat.cast_sub (by omega)
  rw [hsub] at hreal
  have hg4 : (0 : ℝ) < (g : ℝ) ^ 4 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hg4]
  exact hreal

/-! ## 3. Proposition `prop:bgr-sq-cex` and concrete counterexample `g = 27, n = 54` -/

private lemma digitSum_zero (g : ℕ) : digitSum g 0 = 0 := by simp [digitSum]

private lemma digitSum_add_mul_base {g r q : ℕ} (hg : 2 ≤ g) (hr : r < g) :
    digitSum g (r + g * q) = r + digitSum g q := by
  unfold digitSum
  by_cases hq : q = 0
  · subst hq
    simp only [mul_zero, add_zero, Nat.digits_zero, List.sum_nil]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [Nat.digits_of_lt g r hr0 hr]; simp
  · have hpos : 0 < r + g * q := by
      have : 1 ≤ q := Nat.pos_of_ne_zero hq; nlinarith
    rw [Nat.digits_def' hg hpos, List.sum_cons,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]

private lemma digitSum_add_mul_pow {g k r q : ℕ} (hg : 2 ≤ g) (hr : r < g ^ k) :
    digitSum g (r + g ^ k * q) = digitSum g r + digitSum g q := by
  induction k generalizing r with
  | zero =>
    have hr0 : r = 0 := by simp at hr; exact hr
    subst hr0; simp [digitSum]
  | succ k ih =>
    have hr_dec : r = r % g + g * (r / g) := (Nat.mod_add_div r g).symm
    have hlt_div : r / g < g ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm, ← pow_succ']; exact hr
    have h1 : r + g ^ (k + 1) * q = r % g + g * (r / g + g ^ k * q) := by
      conv_lhs => rw [hr_dec, pow_succ']
      ring
    rw [h1, digitSum_add_mul_base hg (Nat.mod_lt r (by omega)), ih hlt_div,
      ← add_assoc, ← digitSum_add_mul_base hg (Nat.mod_lt r (by omega)), ← hr_dec]

private lemma digitSum_const_rep {g m d : ℕ} (hg : 2 ≤ g) (hd : d < g) :
    digitSum g (d * ∑ j ∈ Finset.range m, g ^ j) = d * m := by
  induction m with
  | zero => simp [digitSum]
  | succ m ih =>
    have hsum : ∑ j ∈ Finset.range (m + 1), g ^ j = 1 + g * ∑ j ∈ Finset.range m, g ^ j := by
      rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_; rw [pow_succ']
    rw [hsum, mul_add, mul_one, ← mul_assoc, mul_comm d g, mul_assoc,
      digitSum_add_mul_base hg hd, ih]
    ring

private lemma digitSum_modEq_pred {g x : ℕ} (hg : 2 ≤ g) :
    digitSum g x ≡ x [MOD g - 1] := by
  induction x using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp [digitSum, Nat.ModEq]
    · have hlt : n / g < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
      have hdec : n = n % g + g * (n / g) := (Nat.mod_add_div n g).symm
      conv_lhs => rw [hdec, digitSum_add_mul_base hg (Nat.mod_lt n (by omega))]
      conv_rhs => rw [hdec]
      have h1 : g ≡ 1 [MOD g - 1] := by
        have : g = (g - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [Nat.ModEq, Nat.add_mod_left]
      have h2 : g * (n / g) ≡ 1 * (n / g) [MOD g - 1] := h1.mul_right (n / g)
      rw [one_mul] at h2
      exact (Nat.ModEq.refl (n % g)).add ((ih (n / g) hlt).trans h2.symm)

/-- Carry-sum identity for `a + b = n` with `n = d * g^K` (`1 ≤ d < g`), `1 ≤ a < n`, `a % g ≠ 0`:
`digitSum g a + digitSum g b = d + (g - 1) * K`. -/
private lemma digitSum_add_eq_pow_mul {g d K a b : ℕ} (hg : 2 ≤ g) (hd1 : 1 ≤ d) (hd2 : d < g)
    (hK : 1 ≤ K) (hab : a + b = d * g ^ K) (ha0 : a % g ≠ 0) :
    digitSum g a + digitSum g b = d + (g - 1) * K := by
  induction K generalizing a b with
  | zero => omega
  | succ K ih =>
    have ha_mod_lt : a % g < g := Nat.mod_lt a (by omega)
    have hb_mod_lt : b % g < g := Nat.mod_lt b (by omega)
    have hab_mod : (a + b) % g = 0 := by
      rw [hab, pow_succ, ← mul_assoc, Nat.mul_mod_left]
    have hsum_rem : a % g + b % g = g := by
      have h1 : (a % g + b % g) % g = 0 := by rwa [← Nat.add_mod]
      have h2 : 0 < a % g + b % g := by omega
      have h3 : a % g + b % g < 2 * g := by omega
      by_cases hlt : a % g + b % g < g
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have : (a % g + b % g) % g = a % g + b % g - g := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [this] at h1; omega
    have hdiv_sum : a / g + b / g + 1 = d * g ^ K := by
      have ha_d := Nat.div_add_mod a g
      have hb_d := Nat.div_add_mod b g
      have hpow : d * g ^ (K + 1) = g * (d * g ^ K) := by rw [pow_succ']; ring
      have : g * (a / g + b / g + 1) = g * (d * g ^ K) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) this
    have ha_s : digitSum g a = a % g + digitSum g (a / g) := by
      conv_lhs => rw [← Nat.mod_add_div a g, digitSum_add_mul_base hg ha_mod_lt]
    have hb_s : digitSum g b = b % g + digitSum g (b / g) := by
      conv_lhs => rw [← Nat.mod_add_div b g, digitSum_add_mul_base hg hb_mod_lt]
    rw [ha_s, hb_s]
    by_cases hK0 : K = 0
    · subst hK0
      simp only [pow_zero, mul_one] at hdiv_sum
      have ha_lt : a / g < g := by have := Nat.zero_le (b / g); linarith
      have hb_lt : b / g < g := by have := Nat.zero_le (a / g); linarith
      have hda : digitSum g (a / g) = a / g := by
        have := digitSum_add_mul_base hg ha_lt (q := 0)
        simpa [digitSum] using this
      have hdb : digitSum g (b / g) = b / g := by
        have := digitSum_add_mul_base hg hb_lt (q := 0)
        simpa [digitSum] using this
      rw [hda, hdb]; omega
    · -- K ≥ 1: apply carry-sum identity for `a/g + (b/g + 1) = d * g^K` or directly note `a/g + b/g = d*g^K - 1`
      -- Even simpler! `a/g + b/g = d * g^K - 1 = (d - 1) * g^K + ∑_{j<K} (g - 1) * g^j`, which has NO carries!
      have hno_carry : ∀ (m c x y : ℕ), c < g → x + y = c * g ^ m + (g ^ m - 1) →
          digitSum g x + digitSum g y = c + (g - 1) * m := by
        intro m
        induction m with
        | zero =>
          intro c x y hc hxy
          simp only [pow_zero, mul_one, tsub_self, add_zero] at hxy
          have hx : digitSum g x = x := by
            have := digitSum_add_mul_base hg (by omega : x < g) (q := 0)
            simpa [digitSum] using this
          have hy : digitSum g y = y := by
            have := digitSum_add_mul_base hg (by omega : y < g) (q := 0)
            simpa [digitSum] using this
          rw [hx, hy]; omega
        | succ m ihm =>
          intro c x y hc hxy
          have hpow_ge : 1 ≤ g ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
          have hpow_m : 1 ≤ g ^ m := Nat.one_le_pow _ _ (by omega)
          have hr_eq : (c * g ^ (m + 1) + (g ^ (m + 1) - 1)) % g = g - 1 := by
            have hrew : c * g ^ (m + 1) + (g ^ (m + 1) - 1) = (g - 1) + g * (c * g ^ m + (g ^ m - 1)) := by
              have h1 : g * (g ^ m - 1) + g = g ^ (m + 1) := by
                rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
                exact Nat.sub_add_cancel (by
                  have : g * 1 ≤ g * g ^ m := Nat.mul_le_mul_left g hpow_m
                  rwa [mul_one, ← pow_succ'] at this)
              have h2 : g * (c * g ^ m + (g ^ m - 1)) = c * g ^ (m + 1) + g * (g ^ m - 1) := by
                rw [mul_add, pow_succ']; ring
              omega
            rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hx_lt : x % g < g := Nat.mod_lt x (by omega)
          have hy_lt : y % g < g := Nat.mod_lt y (by omega)
          have hrem_sum : x % g + y % g = g - 1 := by
            have h1 : (x % g + y % g) % g = g - 1 := by rw [← Nat.add_mod, hxy, hr_eq]
            by_cases hlt : x % g + y % g < g
            · rw [Nat.mod_eq_of_lt hlt] at h1; exact h1
            · have : (x % g + y % g) % g = x % g + y % g - g := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [this] at h1; omega
          have hq_sum : x / g + y / g = c * g ^ m + (g ^ m - 1) := by
            have hrew : c * g ^ (m + 1) + (g ^ (m + 1) - 1) = (g - 1) + g * (c * g ^ m + (g ^ m - 1)) := by
              have h1 : g * (g ^ m - 1) + g = g ^ (m + 1) := by
                rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
                exact Nat.sub_add_cancel (by
                  have : g * 1 ≤ g * g ^ m := Nat.mul_le_mul_left g hpow_m
                  rwa [mul_one, ← pow_succ'] at this)
              have h2 : g * (c * g ^ m + (g ^ m - 1)) = c * g ^ (m + 1) + g * (g ^ m - 1) := by
                rw [mul_add, pow_succ']; ring
              omega
            have hx_d := Nat.div_add_mod x g
            have hy_d := Nat.div_add_mod y g
            have : g * (x / g + y / g) = g * (c * g ^ m + (g ^ m - 1)) := by linarith
            exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) this
          have hxs : digitSum g x = x % g + digitSum g (x / g) := by
            conv_lhs => rw [← Nat.mod_add_div x g, digitSum_add_mul_base hg hx_lt]
          have hys : digitSum g y = y % g + digitSum g (y / g) := by
            conv_lhs => rw [← Nat.mod_add_div y g, digitSum_add_mul_base hg hy_lt]
          rw [hxs, hys]
          have hrec := ihm c (x / g) (y / g) hc hq_sum
          linarith
      have hsub : a / g + b / g = (d - 1) * g ^ K + (g ^ K - 1) := by
        have h1 : (d - 1) * g ^ K + g ^ K = d * g ^ K := by
          have : d = (d - 1) + 1 := by omega
          conv_rhs => rw [this, add_mul, one_mul]
        have h2 : 1 ≤ g ^ K := Nat.one_le_pow _ _ (by omega)
        omega
      have hnc := hno_carry K (d - 1) (a / g) (b / g) (by omega) hsub
      have hmul : (g - 1) * (K + 1) = (g - 1) * K + (g - 1) := by ring
      omega

/-- **Paper D9 §4.18 Proposition `prop:bgr-sq-cex`**:
Let `g ≥ 2` with `g ≡ 3 (mod 4)` not squarefree (i.e. `∃ p₀, p₀.Prime ∧ p₀^2 ∣ g`),
let `1 ≤ d ≤ g - 1` with `d ≡ 2 (mod 4)` and `q^2 ∤ d` for every prime `q` with `q^2 ∣ g - 1`,
and let `K ≥ 1` be odd. Setting `n = d * g^K`:
1. `(SolS2 g n).Nonempty` (the model `S₂` has a solution);
2. `¬ ∃ a, isZsqPair g n a` (`Z_g^{sq}(n) = 0`), and in particular there are no squarefree
   integers `a, b ≥ 1` with `a + b = n` and `s_g(a) = s_g(b)`. -/
theorem prop_bgr_sq_cex {g d K : ℕ} (hg : 2 ≤ g) (hg4 : g % 4 = 3)
    (hnsq : ∃ p₀ : ℕ, p₀.Prime ∧ p₀ ^ 2 ∣ g)
    (hd1 : 1 ≤ d) (hd2 : d ≤ g - 1) (hd4 : d % 4 = 2)
    (hdR : ∀ q : ℕ, q.Prime → q ^ 2 ∣ g - 1 → ¬ q ^ 2 ∣ d)
    (hK_odd : Odd K) :
    let n := d * g ^ K
    (SolS2 g n).Nonempty ∧
    (¬ ∃ a : ℕ, isZsqPair g n a) ∧
    (¬ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Squarefree a ∧ Squarefree b ∧ a + b = n ∧ digitSum g a = digitSum g b) := by
  intro n
  have hK1 : 1 ≤ K := by obtain ⟨m, rfl⟩ := hK_odd; omega
  have hS_inR : inS2R g (d / 2 + (g - 1) / 2 * K) := by
    intro q hq hqdvd hqs
    have hq_odd : q ≠ 2 := by
      intro h2; subst h2
      have : 4 ∣ g - 1 := by simpa using hqdvd
      omega
    have hq2_half : q ^ 2 ∣ (g - 1) / 2 := by
      have hcop : Nat.Coprime (q ^ 2) 2 := (hq.coprime_iff_not_dvd.2 (by
        intro h; have := Nat.le_of_dvd (by norm_num) h; have := hq.two_le; omega)).pow_left 2
      have hmul : q ^ 2 ∣ 2 * ((g - 1) / 2) := by
        have : 2 * ((g - 1) / 2) = g - 1 := by omega
        rwa [this]
      exact hcop.dvd_of_dvd_mul_left hmul
    have hq2_d2 : q ^ 2 ∣ d / 2 :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_left hq2_half K)).1 hqs
    have hq2_d : q ^ 2 ∣ d := by
      have : d = 2 * (d / 2) := by omega
      rw [this]; exact dvd_mul_of_dvd_right hq2_d2 2
    exact hdR q hq hqdvd hq2_d
  have hcop_half_plus : ∀ p : ℕ, p.Prime → p ∣ g → ¬ p ^ 2 ∣ ((g + 1) / 2) := by
    intro p hp hpg hp2
    have hpdvd : p ∣ (g + 1) / 2 := dvd_trans (dvd_pow_self p (by norm_num)) hp2
    have hmul : p ∣ 2 * ((g + 1) / 2) := dvd_mul_of_dvd_right hpdvd 2
    have heq : 2 * ((g + 1) / 2) = g + 1 := by omega
    rw [heq] at hmul
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hpg).1 hmul
    exact hp.not_dvd_one hp1
  have hcop_half_minus : ∀ p : ℕ, p.Prime → p ∣ g → ¬ p ^ 2 ∣ ((g - 1) / 2) := by
    intro p hp hpg hp2
    have hpdvd : p ∣ (g - 1) / 2 := dvd_trans (dvd_pow_self p (by norm_num)) hp2
    have hmul : p ∣ 2 * ((g - 1) / 2) := dvd_mul_of_dvd_right hpdvd 2
    have heq : 2 * ((g - 1) / 2) = g - 1 := by omega
    rw [heq] at hmul
    have hp1 : p ∣ 1 := by
      have : g = (g - 1) + 1 := by omega
      rw [this] at hpg
      exact (Nat.dvd_add_right hmul).1 hpg
    exact hp.not_dvd_one hp1
  have hSol : (SolS2 g n).Nonempty := by
    by_cases hK_eq1 : K = 1
    · -- K = 1: a = (d - 2)/2 * g + (g + 1)/2, b = d/2 * g + (g - 1)/2
      let a := (g + 1) / 2 + g * ((d - 2) / 2)
      let b := (g - 1) / 2 + g * (d / 2)
      refine ⟨(a, b), ?_, ?_, ?_, ?_, ?_⟩
      · dsimp [a, b, n]; rw [hK_eq1, pow_one]
        have h1 : (g + 1) / 2 + (g - 1) / 2 = g := by omega
        have h2 : (d - 2) / 2 + d / 2 = d - 1 := by omega
        have h3 : g + g * (d - 1) = d * g := by
          have : d = (d - 1) + 1 := by omega
          conv_rhs => rw [this, add_mul, one_mul]
          ring
        calc (g + 1) / 2 + g * ((d - 2) / 2) + ((g - 1) / 2 + g * (d / 2))
            = ((g + 1) / 2 + (g - 1) / 2) + g * ((d - 2) / 2 + d / 2) := by ring
          _ = g + g * (d - 1) := by rw [h1, h2]
          _ = d * g := h3
      · have hsa : digitSum g a = (g + 1) / 2 + (d - 2) / 2 := by
          dsimp [a]
          rw [digitSum_add_mul_base hg (by omega : (g + 1) / 2 < g)]
          congr 1
          have := digitSum_add_mul_base hg (by omega : (d - 2) / 2 < g) (q := 0)
          simpa [digitSum] using this
        have hsb : digitSum g b = (g - 1) / 2 + d / 2 := by
          dsimp [b]
          rw [digitSum_add_mul_base hg (by omega : (g - 1) / 2 < g)]
          congr 1
          have := digitSum_add_mul_base hg (by omega : d / 2 < g) (q := 0)
          simpa [digitSum] using this
        rw [hsa, hsb]; omega
      · have ha_lt : a < g ^ 2 := by
          dsimp [a]
          have h1 : g * ((d - 2) / 2) + g ≤ g * g := by
            have := Nat.mul_le_mul_left g (by omega : (d - 2) / 2 + 1 ≤ g)
            rwa [mul_add, mul_one] at this
          rw [sq]; omega
        simp only [S2X, Finset.mem_filter, Finset.mem_range, Nat.mod_eq_of_lt ha_lt]
        refine ⟨ha_lt, fun p hp_mem hp2 => ?_⟩
        have ⟨hp, hpg, _⟩ := Nat.mem_primeFactors.1 hp_mem
        have hpdvd : p ∣ a := dvd_trans (dvd_pow_self p (by norm_num)) hp2
        have hpm : p ∣ g * ((d - 2) / 2) := dvd_mul_of_dvd_left hpg _
        have hpr : p ∣ (g + 1) / 2 := (Nat.dvd_add_left hpm).1 hpdvd
        have hmul : p ∣ g + 1 := by
          have : g + 1 = 2 * ((g + 1) / 2) := by omega
          rw [this]; exact dvd_mul_of_dvd_right hpr 2
        exact hp.not_dvd_one ((Nat.dvd_add_right hpg).1 hmul)
      · have hb_lt : b < g ^ 2 := by
          dsimp [b]
          have h1 : g * (d / 2) + g ≤ g * g := by
            have := Nat.mul_le_mul_left g (by omega : d / 2 + 1 ≤ g)
            rwa [mul_add, mul_one] at this
          rw [sq]; omega
        simp only [S2X, Finset.mem_filter, Finset.mem_range, Nat.mod_eq_of_lt hb_lt]
        refine ⟨hb_lt, fun p hp_mem hp2 => ?_⟩
        have ⟨hp, hpg, _⟩ := Nat.mem_primeFactors.1 hp_mem
        have hpdvd : p ∣ b := dvd_trans (dvd_pow_self p (by norm_num)) hp2
        have hpm : p ∣ g * (d / 2) := dvd_mul_of_dvd_left hpg _
        have hpr : p ∣ (g - 1) / 2 := (Nat.dvd_add_left hpm).1 hpdvd
        have hmul : p ∣ g - 1 := by
          have : g - 1 = 2 * ((g - 1) / 2) := by omega
          rw [this]; exact dvd_mul_of_dvd_right hpr 2
        have hp1 : p ∣ 1 := by
          have : g = (g - 1) + 1 := by omega
          rw [this] at hpg; exact (Nat.dvd_add_right hmul).1 hpg
        exact hp.not_dvd_one hp1
      · have hsa : digitSum g a = d / 2 + (g - 1) / 2 * K := by
          dsimp [a]
          rw [digitSum_add_mul_base hg (by omega : (g + 1) / 2 < g)]
          have := digitSum_add_mul_base hg (by omega : (d - 2) / 2 < g) (q := 0)
          simp only [mul_zero, add_zero, digitSum_zero] at this
          rw [this, hK_eq1, mul_one]; omega
        rw [hsa]; exact hS_inR
    · -- K ≥ 3: explicit closed-form witness!
      have hK3 : 3 ≤ K := by obtain ⟨m, rfl⟩ := hK_odd; omega
      let u := (g + 1) / 2 + g * ((g - 1) / 2)
      let v := (g - 1) / 2 + g * ((g - 1) / 2)
      let geom := ∑ j ∈ Finset.range (K - 2), g ^ j
      let x' := ((g - 1) / 2) * geom + g ^ (K - 2) * ((d - 2) / 2)
      let y' := ((g - 1) / 2) * geom + g ^ (K - 2) * (d / 2)
      let a := u + g ^ 2 * x'
      let b := v + g ^ 2 * y'
      have hu_lt : u < g ^ 2 := by
        dsimp [u]
        have h1 : g * ((g - 1) / 2) + g ≤ g * g := by
          have := Nat.mul_le_mul_left g (by omega : (g - 1) / 2 + 1 ≤ g)
          rwa [mul_add, mul_one] at this
        rw [sq]; omega
      have hv_lt : v < g ^ 2 := by
        dsimp [v]
        have h1 : g * ((g - 1) / 2) + g ≤ g * g := by
          have := Nat.mul_le_mul_left g (by omega : (g - 1) / 2 + 1 ≤ g)
          rwa [mul_add, mul_one] at this
        rw [sq]; omega
      have huv : u + v = g ^ 2 := by
        dsimp [u, v]
        have h1 : (g + 1) / 2 + (g - 1) / 2 = g := by omega
        have h2 : (g - 1) / 2 + (g - 1) / 2 = g - 1 := by omega
        have h3 : g + g * (g - 1) = g ^ 2 := by
          calc g + g * (g - 1) = g * (1 + (g - 1)) := by ring
            _ = g * g := by rw [show 1 + (g - 1) = g by omega]
            _ = g ^ 2 := (sq g).symm
        calc (g + 1) / 2 + g * ((g - 1) / 2) + ((g - 1) / 2 + g * ((g - 1) / 2))
            = ((g + 1) / 2 + (g - 1) / 2) + g * ((g - 1) / 2 + (g - 1) / 2) := by ring
          _ = g + g * (g - 1) := by rw [h1, h2]
          _ = g ^ 2 := h3
      have hgeom : (g - 1) * geom + 1 = g ^ (K - 2) := by
        dsimp [geom]
        have hgen : ∀ m : ℕ, (g - 1) * (∑ j ∈ Finset.range m, g ^ j) + 1 = g ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, mul_add]
            have h1 : (g - 1) * (∑ j ∈ Finset.range m, g ^ j) + (g - 1) * g ^ m + 1 =
                ((g - 1) * (∑ j ∈ Finset.range m, g ^ j) + 1) + (g - 1) * g ^ m := by ring
            rw [h1, ihm]
            have h2 : g ^ m + (g - 1) * g ^ m = g * g ^ m := by
              calc g ^ m + (g - 1) * g ^ m = (1 + (g - 1)) * g ^ m := by ring
                _ = g * g ^ m := by rw [show 1 + (g - 1) = g by omega]
            rw [h2, ← pow_succ']
        exact hgen (K - 2)
      have hxy : x' + y' + 1 = d * g ^ (K - 2) := by
        dsimp [x', y']
        have h1 : ((g - 1) / 2) * geom + ((g - 1) / 2) * geom = (g - 1) * geom := by
          have : (g - 1) / 2 + (g - 1) / 2 = g - 1 := by omega
          rw [← add_mul, this]
        have h2 : (d - 2) / 2 + d / 2 = d - 1 := by omega
        have h3 : g ^ (K - 2) * ((d - 2) / 2) + g ^ (K - 2) * (d / 2) = g ^ (K - 2) * (d - 1) := by
          rw [← mul_add, h2]
        have h4 : g ^ (K - 2) + g ^ (K - 2) * (d - 1) = d * g ^ (K - 2) := by
          have : d = (d - 1) + 1 := by omega
          conv_rhs => rw [this, add_mul, one_mul]
          ring
        linarith
      have hab : a + b = n := by
        dsimp [a, b, n]
        have hpow : g ^ K = g ^ 2 * g ^ (K - 2) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow]
        calc u + g ^ 2 * x' + (v + g ^ 2 * y')
            = (u + v) + g ^ 2 * (x' + y') := by ring
          _ = g ^ 2 * (x' + y' + 1) := by rw [huv]; ring
          _ = d * (g ^ 2 * g ^ (K - 2)) := by rw [hxy]; ring
      have hgeom_lt : ((g - 1) / 2) * geom < g ^ (K - 2) := by
        have h1 : ((g - 1) / 2) * geom ≤ (g - 1) * geom := Nat.mul_le_mul_right geom (by omega)
        omega
      have hsu : digitSum g u = g := by
        dsimp [u]
        rw [digitSum_add_mul_base hg (by omega : (g + 1) / 2 < g)]
        have := digitSum_add_mul_base hg (by omega : (g - 1) / 2 < g) (q := 0)
        simp only [mul_zero, add_zero, digitSum_zero] at this
        rw [this]; omega
      have hsv : digitSum g v = g - 1 := by
        dsimp [v]
        rw [digitSum_add_mul_base hg (by omega : (g - 1) / 2 < g)]
        have := digitSum_add_mul_base hg (by omega : (g - 1) / 2 < g) (q := 0)
        simp only [mul_zero, add_zero, digitSum_zero] at this
        rw [this]; omega
      have hsx' : digitSum g x' = (g - 1) / 2 * (K - 2) + (d - 2) / 2 := by
        dsimp [x']
        rw [digitSum_add_mul_pow hg hgeom_lt, digitSum_const_rep hg (by omega : (g - 1) / 2 < g)]
        congr 1
        have := digitSum_add_mul_base hg (by omega : (d - 2) / 2 < g) (q := 0)
        simpa [digitSum] using this
      have hsy' : digitSum g y' = (g - 1) / 2 * (K - 2) + d / 2 := by
        dsimp [y']
        rw [digitSum_add_mul_pow hg hgeom_lt, digitSum_const_rep hg (by omega : (g - 1) / 2 < g)]
        congr 1
        have := digitSum_add_mul_base hg (by omega : d / 2 < g) (q := 0)
        simpa [digitSum] using this
      have hsa : digitSum g a = d / 2 + (g - 1) / 2 * K := by
        dsimp [a]
        rw [digitSum_add_mul_pow hg hu_lt, hsu, hsx']
        have hKeq : K = (K - 2) + 2 := by omega
        have h2 : (g - 1) / 2 * 2 = g - 1 := by omega
        conv_rhs => rw [hKeq, mul_add, h2]
        omega
      have hsb : digitSum g b = d / 2 + (g - 1) / 2 * K := by
        dsimp [b]
        rw [digitSum_add_mul_pow hg hv_lt, hsv, hsy']
        have hKeq : K = (K - 2) + 2 := by omega
        have h2 : (g - 1) / 2 * 2 = g - 1 := by omega
        conv_rhs => rw [hKeq, mul_add, h2]
        omega
      refine ⟨(a, b), hab, by rw [hsa, hsb], ?_, ?_, by rw [hsa]; exact hS_inR⟩
      · have hmod : a % g ^ 2 = u := by
          dsimp [a]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu_lt]
        rw [hmod]
        simp only [S2X, Finset.mem_filter, Finset.mem_range]
        refine ⟨hu_lt, fun p hp_mem hp2 => ?_⟩
        have ⟨hp, hpg, _⟩ := Nat.mem_primeFactors.1 hp_mem
        have hpdvd : p ∣ u := dvd_trans (dvd_pow_self p (by norm_num)) hp2
        have hpm : p ∣ g * ((g - 1) / 2) := dvd_mul_of_dvd_left hpg _
        have hpr : p ∣ (g + 1) / 2 := (Nat.dvd_add_left hpm).1 hpdvd
        have hmul : p ∣ g + 1 := by
          have : g + 1 = 2 * ((g + 1) / 2) := by omega
          rw [this]; exact dvd_mul_of_dvd_right hpr 2
        exact hp.not_dvd_one ((Nat.dvd_add_right hpg).1 hmul)
      · have hmod : b % g ^ 2 = v := by
          dsimp [b]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv_lt]
        rw [hmod]
        simp only [S2X, Finset.mem_filter, Finset.mem_range]
        refine ⟨hv_lt, fun p hp_mem hp2 => ?_⟩
        have ⟨hp, hpg, _⟩ := Nat.mem_primeFactors.1 hp_mem
        have hpdvd : p ∣ v := dvd_trans (dvd_pow_self p (by norm_num)) hp2
        have hpm : p ∣ g * ((g - 1) / 2) := dvd_mul_of_dvd_left hpg _
        have hpr : p ∣ (g - 1) / 2 := (Nat.dvd_add_left hpm).1 hpdvd
        have hmul : p ∣ g - 1 := by
          have : g - 1 = 2 * ((g - 1) / 2) := by omega
          rw [this]; exact dvd_mul_of_dvd_right hpr 2
        have hp1 : p ∣ 1 := by
          have : g = (g - 1) + 1 := by omega
          rw [this] at hpg; exact (Nat.dvd_add_right hmul).1 hpg
        exact hp.not_dvd_one hp1
  have hNoZsq : ¬ ∃ a : ℕ, isZsqPair g n a := by
    rintro ⟨a, ha1, han, hds, hsq⟩
    obtain ⟨p₀, hp₀, hp₀2⟩ := hnsq
    have ha_mod : a % g ≠ 0 := by
      intro h0
      have hga : g ∣ a := Nat.dvd_of_mod_eq_zero h0
      have hp₀a : p₀ ^ 2 ∣ a := dvd_trans hp₀2 hga
      have hp₀G : p₀ ∣ g * (g - 1) := dvd_mul_of_dvd_left (dvd_trans (dvd_pow_self p₀ (by norm_num)) hp₀2) (g - 1)
      exact (hsq p₀ hp₀ hp₀G).1 hp₀a
    have hsum := digitSum_add_eq_pow_mul hg hd1 (by omega) hK1 (Nat.add_sub_cancel' han.le) ha_mod
    rw [← hds, ← two_mul] at hsum
    have hsa_even : Even (digitSum g a) := by
      obtain ⟨m, hm⟩ := hK_odd
      have h2eq : 2 * digitSum g a = d + (g - 1) * (2 * m + 1) := by rw [← hm]; exact hsum
      have hpar : digitSum g a % 2 = 0 := by
        have hm4 : (g - 1) * (2 * m + 1) % 4 = 2 := by
          rw [Nat.mul_mod, show (g - 1) % 4 = 2 by omega]
          have hcase : (2 * m + 1) % 4 = 1 ∨ (2 * m + 1) % 4 = 3 := by omega
          rcases hcase with h | h <;> simp [h]
        have h4 : (d + (g - 1) * (2 * m + 1)) % 4 = 0 := by
          rw [Nat.add_mod, hd4, hm4]
        omega
      exact Nat.even_iff.2 hpar
    have ha_even : Even a := by
      have hmod := digitSum_modEq_pred hg (x := a)
      have h2g : 2 ∣ g - 1 := by omega
      have h2 : digitSum g a ≡ a [MOD 2] := hmod.of_dvd h2g
      rw [Nat.ModEq] at h2
      rw [Nat.even_iff] at hsa_even ⊢
      omega
    have hn_mod4 : n % 4 = 2 := by
      dsimp [n]
      have hgpow : g ^ K % 4 = 3 := by
        obtain ⟨m, hm⟩ := hK_odd
        rw [hm]; clear hm
        induction m with
        | zero => simpa using hg4
        | succ m ihm =>
          have : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
          rw [this, pow_add, Nat.mul_mod, ihm, sq, Nat.mul_mod g g 4, hg4]
      rw [Nat.mul_mod, hd4, hgpow]
    have h2G : 2 ∣ g * (g - 1) := dvd_mul_of_dvd_right (by omega : 2 ∣ g - 1) g
    have ⟨h4a, h4b⟩ := hsq 2 Nat.prime_two h2G
    have ha4 : a % 4 ≠ 0 := fun h => h4a (Nat.dvd_of_mod_eq_zero (by simpa using h))
    have hb4 : (n - a) % 4 ≠ 0 := fun h => h4b (Nat.dvd_of_mod_eq_zero (by simpa using h))
    have ha2 : a % 2 = 0 := Nat.even_iff.1 ha_even
    omega
  refine ⟨hSol, hNoZsq, ?_⟩
  rintro ⟨a, b, ha1, hb1, hasq, hbsq, hab, hds⟩
  apply hNoZsq
  refine ⟨a, ha1, by omega, by rwa [show n - a = b by omega], fun p hp _ => ?_⟩
  rw [show n - a = b by omega]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hasq p (by simpa [sq] using h)
    exact hp.not_isUnit this
  · have := hbsq p (by simpa [sq] using h)
    exact hp.not_isUnit this

/-- Concrete kernel-verified counterexample at the least non-squarefree base `g ≡ 3 (mod 4)`:
`g = 27, n = 54`, with explicit witness `(14, 40) ∈ Sol_{S₂}(54)` and no squarefree split. -/
theorem cex_27_54 :
    (14, 40) ∈ SolS2 27 54 ∧
    (¬ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Squarefree a ∧ Squarefree b ∧ a + b = 54 ∧ digitSum 27 a = digitSum 27 b) := by
  constructor
  · have hmem27 : ∀ w : ℕ, w < 729 → ¬ 9 ∣ w → w % 27 ^ 2 ∈ S2X 27 := by
      intro w hw h9
      simp only [S2X, Finset.mem_filter, Finset.mem_range, Nat.mod_eq_of_lt (by omega : w < 27 ^ 2)]
      refine ⟨by omega, fun p hp => ?_⟩
      have ⟨hp_pr, hp27, _⟩ := Nat.mem_primeFactors.1 hp
      have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp_pr (by decide : Nat.Prime 3)).1
        (hp_pr.dvd_of_dvd_pow (by simpa using hp27 : p ∣ 3 ^ 3))
      subst hp3; simpa using h9
    refine ⟨by norm_num, by decide, hmem27 14 (by norm_num) (by norm_num), hmem27 40 (by norm_num) (by norm_num), ?_⟩
    intro q hq hqdvd
    have hle : q ^ 2 ≤ 26 := Nat.le_of_dvd (by norm_num) hqdvd
    have hq5 : q ≤ 5 := by nlinarith
    have hq2le := hq.two_le
    interval_cases q <;> norm_num at hqdvd
  · have h := (prop_bgr_sq_cex (g := 27) (d := 2) (K := 1)
      (by norm_num) (by norm_num) ⟨3, by decide, by norm_num⟩
      (by norm_num) (by norm_num) (by norm_num)
      (fun q hq hqdvd => by
        have hle : q ^ 2 ≤ 26 := Nat.le_of_dvd (by norm_num) hqdvd
        have hq5 : q ≤ 5 := by nlinarith
        have hq2le := hq.two_le
        interval_cases q <;> norm_num at hqdvd)
      ⟨0, by norm_num⟩).2.2
    simpa using h

/-! ## 4. Theorem `thm:bgr-sq-closed` (i): Sums of two elements of `X` and local admissibility -/

/-- Every residue modulo `g^2` is a sum of two elements of `S2X g` (elementary CRT proof,
covering all `g ≥ 2`, prime and composite). -/
theorem every_residue_sum_two_S2X {g : ℕ} (hg : 2 ≤ g) (n : ℕ) :
    ∃ u v : ℕ, u ∈ S2X g ∧ v ∈ S2X g ∧ (u + v) % g ^ 2 = n % g ^ 2 := by
  have hgen : ∀ m : ℕ, 1 ≤ m →
      ∃ u v : ℕ, u < m ^ 2 ∧ v < m ^ 2 ∧
        (∀ p : ℕ, p.Prime → p ∣ m → ¬ p ^ 2 ∣ u ∧ ¬ p ^ 2 ∣ v) ∧
        (u + v) % m ^ 2 = n % m ^ 2 := by
    intro m hm
    induction m using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one =>
      refine ⟨0, 0, by norm_num, by norm_num, fun p hp h => absurd h hp.not_dvd_one, by simp [Nat.mod_one]⟩
    | prime_pow p e hp he =>
      have hp2 : 2 ≤ p := hp.two_le
      have hp2_ge4 : 4 ≤ p ^ 2 := by nlinarith
      have hpe2 : p ^ 2 ∣ (p ^ e) ^ 2 := by
        rw [← pow_mul]; exact Nat.pow_dvd_pow p (by omega)
      have hpe_ge4 : 4 ≤ (p ^ e) ^ 2 := le_trans hp2_ge4 (Nat.le_of_dvd (by positivity) hpe2)
      let M := (p ^ e) ^ 2
      have hM_pos : 0 < M := by positivity
      by_cases h1 : p ^ 2 ∣ (n % M + M - 1)
      · -- n ≡ 1 (mod p^2), so take u = 2, v = (n % M + M - 2) % M
        let u := 2
        let v := (n % M + M - 2) % M
        refine ⟨u, v, by omega, Nat.mod_lt _ hM_pos, fun q hq hqdvd => ?_, ?_⟩
        · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hqdvd)
          rw [hqp]
          refine ⟨fun h => by have := Nat.le_of_dvd (by norm_num) h; omega, fun h => ?_⟩
          have hv_dvd : p ^ 2 ∣ n % M + M - 2 := by
            have hmod := Nat.dvd_iff_mod_eq_zero.1 h
            have hmod2 : (n % M + M - 2) % M % p ^ 2 = (n % M + M - 2) % p ^ 2 :=
              Nat.mod_mod_of_dvd _ hpe2
            exact Nat.dvd_iff_mod_eq_zero.2 (by rw [← hmod2]; exact hmod)
          have hsub : (n % M + M - 2) + 1 = n % M + M - 1 := by omega
          have hp1 : p ^ 2 ∣ 1 := by
            rw [← hsub] at h1; exact (Nat.dvd_add_right hv_dvd).1 h1
          have := Nat.le_of_dvd (by norm_num) hp1; omega
        · dsimp [u, v]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : 2 + (n % M + M - 2) = n % M + M := by omega
          rw [this, Nat.add_mod_right, Nat.mod_mod]
      · -- p^2 ∤ (n % M + M - 1), so take u = 1, v = (n % M + M - 1) % M
        let u := 1
        let v := (n % M + M - 1) % M
        refine ⟨u, v, by omega, Nat.mod_lt _ hM_pos, fun q hq hqdvd => ?_, ?_⟩
        · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hqdvd)
          rw [hqp]
          refine ⟨fun h => by have := Nat.le_of_dvd (by norm_num) h; omega, fun h => ?_⟩
          have hv_dvd : p ^ 2 ∣ n % M + M - 1 := by
            have hmod := Nat.dvd_iff_mod_eq_zero.1 h
            have hmod2 : (n % M + M - 1) % M % p ^ 2 = (n % M + M - 1) % p ^ 2 :=
              Nat.mod_mod_of_dvd _ hpe2
            exact Nat.dvd_iff_mod_eq_zero.2 (by rw [← hmod2]; exact hmod)
          exact h1 hv_dvd
        · dsimp [u, v]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : 1 + (n % M + M - 1) = n % M + M := by omega
          rw [this, Nat.add_mod_right, Nat.mod_mod]
    | coprime a b ha hb hcop iha ihb =>
      obtain ⟨ua, va, hua, hva, hpa, hmoda⟩ := iha (by omega)
      obtain ⟨ub, vb, hub, hvb, hpb, hmodb⟩ := ihb (by omega)
      have hcop2 : Nat.Coprime (a ^ 2) (b ^ 2) := (hcop.pow_left 2).pow_right 2
      have : NeZero (a ^ 2) := ⟨by positivity⟩
      have : NeZero (b ^ 2) := ⟨by positivity⟩
      have : NeZero (a ^ 2 * b ^ 2) := ⟨by positivity⟩
      let e := ZMod.chineseRemainder hcop2
      let zu : ZMod (a ^ 2 * b ^ 2) := e.symm ((ua : ZMod (a ^ 2)), (ub : ZMod (b ^ 2)))
      let zv : ZMod (a ^ 2 * b ^ 2) := e.symm ((va : ZMod (a ^ 2)), (vb : ZMod (b ^ 2)))
      have hzu_a : zu.val % a ^ 2 = ua := by
        have h1 : (ZMod.cast zu : ZMod (a ^ 2)) = (ua : ZMod (a ^ 2)) := by
          have := congrArg Prod.fst (e.apply_symm_apply ((ua : ZMod (a ^ 2)), (ub : ZMod (b ^ 2))))
          simpa [e, ZMod.chineseRemainder, zu] using this
        have h2 : (zu.val : ZMod (a ^ 2)) = (ua : ZMod (a ^ 2)) := by
          rw [← ZMod.cast_natCast (dvd_mul_right (a ^ 2) (b ^ 2)), ZMod.natCast_zmod_val]; exact h1
        have h3 := congrArg ZMod.val h2
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hua] at h3
      have hzu_b : zu.val % b ^ 2 = ub := by
        have h1 : (ZMod.cast zu : ZMod (b ^ 2)) = (ub : ZMod (b ^ 2)) := by
          have := congrArg Prod.snd (e.apply_symm_apply ((ua : ZMod (a ^ 2)), (ub : ZMod (b ^ 2))))
          simpa [e, ZMod.chineseRemainder, zu] using this
        have h2 : (zu.val : ZMod (b ^ 2)) = (ub : ZMod (b ^ 2)) := by
          rw [← ZMod.cast_natCast (dvd_mul_left (b ^ 2) (a ^ 2)), ZMod.natCast_zmod_val]; exact h1
        have h3 := congrArg ZMod.val h2
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hub] at h3
      have hzv_a : zv.val % a ^ 2 = va := by
        have h1 : (ZMod.cast zv : ZMod (a ^ 2)) = (va : ZMod (a ^ 2)) := by
          have := congrArg Prod.fst (e.apply_symm_apply ((va : ZMod (a ^ 2)), (vb : ZMod (b ^ 2))))
          simpa [e, ZMod.chineseRemainder, zv] using this
        have h2 : (zv.val : ZMod (a ^ 2)) = (va : ZMod (a ^ 2)) := by
          rw [← ZMod.cast_natCast (dvd_mul_right (a ^ 2) (b ^ 2)), ZMod.natCast_zmod_val]; exact h1
        have h3 := congrArg ZMod.val h2
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hva] at h3
      have hzv_b : zv.val % b ^ 2 = vb := by
        have h1 : (ZMod.cast zv : ZMod (b ^ 2)) = (vb : ZMod (b ^ 2)) := by
          have := congrArg Prod.snd (e.apply_symm_apply ((va : ZMod (a ^ 2)), (vb : ZMod (b ^ 2))))
          simpa [e, ZMod.chineseRemainder, zv] using this
        have h2 : (zv.val : ZMod (b ^ 2)) = (vb : ZMod (b ^ 2)) := by
          rw [← ZMod.cast_natCast (dvd_mul_left (b ^ 2) (a ^ 2)), ZMod.natCast_zmod_val]; exact h1
        have h3 := congrArg ZMod.val h2
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hvb] at h3
      have hmul_sq : (a * b) ^ 2 = a ^ 2 * b ^ 2 := mul_pow a b 2
      refine ⟨zu.val, zv.val, by rw [hmul_sq]; exact ZMod.val_lt zu, by rw [hmul_sq]; exact ZMod.val_lt zv, ?_, ?_⟩
      · intro p hp hpab
        rcases hp.dvd_mul.1 hpab with hpa' | hpb'
        · have hp2a : p ^ 2 ∣ a ^ 2 := pow_dvd_pow_of_dvd hpa' 2
          refine ⟨fun h => (hpa p hp hpa').1 ?_, fun h => (hpa p hp hpa').2 ?_⟩
          · rw [← hzu_a]; exact (Nat.dvd_mod_iff hp2a).2 h
          · rw [← hzv_a]; exact (Nat.dvd_mod_iff hp2a).2 h
        · have hp2b : p ^ 2 ∣ b ^ 2 := pow_dvd_pow_of_dvd hpb' 2
          refine ⟨fun h => (hpb p hp hpb').1 ?_, fun h => (hpb p hp hpb').2 ?_⟩
          · rw [← hzu_b]; exact (Nat.dvd_mod_iff hp2b).2 h
          · rw [← hzv_b]; exact (Nat.dvd_mod_iff hp2b).2 h
      · rw [hmul_sq]
        have hma : zu.val + zv.val ≡ n [MOD a ^ 2] := by
          rw [Nat.ModEq, Nat.add_mod, hzu_a, hzv_a]; exact hmoda
        have hmb : zu.val + zv.val ≡ n [MOD b ^ 2] := by
          rw [Nat.ModEq, Nat.add_mod, hzu_b, hzv_b]; exact hmodb
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop2).1 ⟨hma, hmb⟩
  obtain ⟨u, v, hu, hv, hp, hmod⟩ := hgen g (by omega)
  exact ⟨u, v, Finset.mem_filter.2 ⟨Finset.mem_range.2 hu, fun p hpm => (hp p (Nat.mem_primeFactors.1 hpm).1 (Nat.mem_primeFactors.1 hpm).2.1).1⟩,
    Finset.mem_filter.2 ⟨Finset.mem_range.2 hv, fun p hpm => (hp p (Nat.mem_primeFactors.1 hpm).1 (Nat.mem_primeFactors.1 hpm).2.1).2⟩, hmod⟩

/-- **Paper D9 §4.18 Theorem `thm:bgr-sq-closed` (i)**:
For every `g ≥ 2` and `n : ℕ`, let `R` be either `inS2R g` or `inS2TildeR g n`. Then:
1. If `g = 2`, `n` is always locally admissible.
2. If `g ≥ 4` is even, `locallyAdmissible g R n ↔ ∀ q, q.Prime → q^2 ∣ g - 1 → ¬ q^2 ∣ n`.
3. If `g ≥ 3` is odd, `locallyAdmissible g R n ↔ Even n ∧ (∀ q, q.Prime → q ≠ 2 → q^2 ∣ g - 1 → ¬ q^2 ∣ (n / 2)) ∧ (8 ∣ g - 1 → ¬ 4 ∣ (n / 2))`. -/
theorem thm_bgr_sq_closed_i {g : ℕ} (hg : 2 ≤ g) (n : ℕ) :
    (g = 2 → locallyAdmissible g (inS2R g) n ∧ locallyAdmissible g (inS2TildeR g n) n) ∧
    (4 ≤ g → Even g →
      (locallyAdmissible g (inS2R g) n ↔ ∀ q : ℕ, q.Prime → q ^ 2 ∣ g - 1 → ¬ q ^ 2 ∣ n) ∧
      (locallyAdmissible g (inS2TildeR g n) n ↔ ∀ q : ℕ, q.Prime → q ^ 2 ∣ g - 1 → ¬ q ^ 2 ∣ n)) ∧
    (3 ≤ g → Odd g →
      (locallyAdmissible g (inS2R g) n ↔
        Even n ∧ (∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ g - 1 → ¬ q ^ 2 ∣ (n / 2)) ∧ (8 ∣ g - 1 → ¬ 4 ∣ (n / 2))) ∧
      (locallyAdmissible g (inS2TildeR g n) n ↔
        Even n ∧ (∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ g - 1 → ¬ q ^ 2 ∣ (n / 2)) ∧ (8 ∣ g - 1 → ¬ 4 ∣ (n / 2)))) := by
  have hcop : Nat.Coprime (g ^ 2) (g - 1) := by
    have h1 : Nat.Coprime g (g - 1) := by
      have : g = (g - 1) + 1 := by omega
      rw [this]; exact Nat.coprime_self_add_left.2 (Nat.coprime_one_left _)
    exact h1.pow_left 2
  have hcrt : ∀ (R : ℕ → Prop),
      locallyAdmissible g R n ↔ ∃ t : ℕ, (2 * t) % (g - 1) = n % (g - 1) ∧ R (t % (g - 1)) := by
    intro R
    constructor
    · rintro ⟨a, b, hsum, _, _, hab, hRa⟩
      refine ⟨a, ?_, hRa⟩
      have h1 : (a + b) % (g - 1) = n % (g - 1) := by
        have hdvd : g - 1 ∣ g ^ 2 * (g - 1) := dvd_mul_left _ _
        rw [← Nat.mod_mod_of_dvd (a + b) hdvd, hsum, Nat.mod_mod_of_dvd n hdvd]
      rw [Nat.add_mod, ← hab, ← Nat.add_mod, ← two_mul] at h1
      exact h1
    · rintro ⟨t, ht, hRt⟩
      obtain ⟨u, v, hu, hv, huv⟩ := every_residue_sum_two_S2X hg n
      have hu_lt : u < g ^ 2 := Finset.mem_range.1 (Finset.mem_filter.1 hu).1
      have hv_lt : v < g ^ 2 := Finset.mem_range.1 (Finset.mem_filter.1 hv).1
      have : NeZero (g ^ 2) := ⟨by positivity⟩
      have : NeZero (g - 1) := ⟨by omega⟩
      have : NeZero (g ^ 2 * (g - 1)) := ⟨Nat.mul_ne_zero (by positivity) (by omega)⟩
      let e := ZMod.chineseRemainder hcop
      let za : ZMod (g ^ 2 * (g - 1)) := e.symm ((u : ZMod (g ^ 2)), (t : ZMod (g - 1)))
      let zb : ZMod (g ^ 2 * (g - 1)) := e.symm ((v : ZMod (g ^ 2)), (t : ZMod (g - 1)))
      have hza1 : za.val % g ^ 2 = u := by
        have h1 : (ZMod.cast za : ZMod (g ^ 2)) = (u : ZMod (g ^ 2)) := by
          have := congrArg Prod.fst (e.apply_symm_apply ((u : ZMod (g ^ 2)), (t : ZMod (g - 1))))
          simpa [e, ZMod.chineseRemainder, za] using this
        have h2 : (za.val : ZMod (g ^ 2)) = (u : ZMod (g ^ 2)) := by
          rw [← ZMod.cast_natCast (dvd_mul_right (g ^ 2) (g - 1)), ZMod.natCast_zmod_val]; exact h1
        have h3 := congrArg ZMod.val h2
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hu_lt] at h3
      have hzb1 : zb.val % g ^ 2 = v := by
        have h1 : (ZMod.cast zb : ZMod (g ^ 2)) = (v : ZMod (g ^ 2)) := by
          have := congrArg Prod.fst (e.apply_symm_apply ((v : ZMod (g ^ 2)), (t : ZMod (g - 1))))
          simpa [e, ZMod.chineseRemainder, zb] using this
        have h2 : (zb.val : ZMod (g ^ 2)) = (v : ZMod (g ^ 2)) := by
          rw [← ZMod.cast_natCast (dvd_mul_right (g ^ 2) (g - 1)), ZMod.natCast_zmod_val]; exact h1
        have h3 := congrArg ZMod.val h2
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hv_lt] at h3
      have hza2 : za.val % (g - 1) = t % (g - 1) := by
        have h1 : (ZMod.cast za : ZMod (g - 1)) = (t : ZMod (g - 1)) := by
          have := congrArg Prod.snd (e.apply_symm_apply ((u : ZMod (g ^ 2)), (t : ZMod (g - 1))))
          simpa [e, ZMod.chineseRemainder, za] using this
        have h2 : (za.val : ZMod (g - 1)) = (t : ZMod (g - 1)) := by
          rw [← ZMod.cast_natCast (dvd_mul_left (g - 1) (g ^ 2)), ZMod.natCast_zmod_val]; exact h1
        have h3 := congrArg ZMod.val h2
        rwa [ZMod.val_natCast, ZMod.val_natCast] at h3
      have hzb2 : zb.val % (g - 1) = t % (g - 1) := by
        have h1 : (ZMod.cast zb : ZMod (g - 1)) = (t : ZMod (g - 1)) := by
          have := congrArg Prod.snd (e.apply_symm_apply ((v : ZMod (g ^ 2)), (t : ZMod (g - 1))))
          simpa [e, ZMod.chineseRemainder, zb] using this
        have h2 : (zb.val : ZMod (g - 1)) = (t : ZMod (g - 1)) := by
          rw [← ZMod.cast_natCast (dvd_mul_left (g - 1) (g ^ 2)), ZMod.natCast_zmod_val]; exact h1
        have h3 := congrArg ZMod.val h2
        rwa [ZMod.val_natCast, ZMod.val_natCast] at h3
      refine ⟨za.val, zb.val, ?_, by rw [hza1]; exact hu, by rw [hzb1]; exact hv,
        by rw [hza2, hzb2], by rw [hza2]; exact hRt⟩
      have hm1 : za.val + zb.val ≡ n [MOD g ^ 2] := by
        rw [Nat.ModEq, Nat.add_mod, hza1, hzb1]; exact huv
      have hm2 : za.val + zb.val ≡ n [MOD g - 1] := by
        rw [Nat.ModEq, Nat.add_mod, hza2, hzb2, ← Nat.add_mod, ← two_mul, ht]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨hm1, hm2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hg2; subst hg2
    rw [hcrt, hcrt]
    refine ⟨⟨0, by simp [Nat.mod_one], fun q hq h => absurd (Nat.le_of_dvd (by norm_num) h) (by have := hq.two_le; nlinarith)⟩,
      ⟨0, by simp [Nat.mod_one], ⟨fun q hq h => absurd (Nat.le_of_dvd (by norm_num) h) (by have := hq.two_le; nlinarith),
        fun h => by norm_num at h⟩⟩⟩
  · intro hg4 hge
    have hnot3 : g % 4 ≠ 3 := by
      have := Nat.even_iff.1 hge; omega
    have hR_eq : ∀ s, inS2TildeR g n s ↔ inS2R g s := fun s =>
      ⟨fun h => h.1, fun h => ⟨h, fun h3 => absurd h3 hnot3⟩⟩
    have heven_iff : locallyAdmissible g (inS2R g) n ↔ ∀ q : ℕ, q.Prime → q ^ 2 ∣ g - 1 → ¬ q ^ 2 ∣ n := by
      rw [hcrt]
      constructor
      · rintro ⟨t, ht, hRt⟩ q hq hqdvd hqn
        have h2t : q ^ 2 ∣ 2 * t := by
          have h1 : (2 * t) % q ^ 2 = n % q ^ 2 := by
            rw [← Nat.mod_mod_of_dvd (2 * t) hqdvd, ht, Nat.mod_mod_of_dvd n hqdvd]
          exact Nat.dvd_iff_mod_eq_zero.2 (h1.trans (Nat.dvd_iff_mod_eq_zero.1 hqn))
        have hq_odd : q ≠ 2 := by
          intro h2; subst h2
          have : 2 ∣ g - 1 := dvd_trans (by norm_num : 2 ∣ 2 ^ 2) hqdvd
          have := Nat.even_iff.1 hge; omega
        have hcop2 : Nat.Coprime (q ^ 2) 2 := (hq.coprime_iff_not_dvd.2 (by
          intro h; have := Nat.le_of_dvd (by norm_num) h; have := hq.two_le; omega)).pow_left 2
        have hqt : q ^ 2 ∣ t := hcop2.dvd_of_dvd_mul_left h2t
        exact hRt q hq hqdvd ((Nat.dvd_mod_iff hqdvd).2 hqt)
      · intro hcond
        -- Since g - 1 is odd, 2 * ((g) / 2) ≡ 1 (mod g - 1), so t = n * (g / 2) satisfies 2 * t ≡ n (mod g - 1)
        let inv2 := g / 2
        have h2inv : 2 * inv2 = g := by have := Nat.even_iff.1 hge; omega
        refine ⟨n * inv2, ?_, fun q hq hqdvd hqt => ?_⟩
        · have h1 : 2 * (n * inv2) = n * g := by
            calc 2 * (n * inv2) = n * (2 * inv2) := by ring
              _ = n * g := by rw [h2inv]
          have hgmod : g % (g - 1) = 1 % (g - 1) := by
            conv_lhs => rw [show g = (g - 1) + 1 by omega]
            exact Nat.add_mod_left (g - 1) 1
          rw [h1, Nat.mul_mod, hgmod, ← Nat.mul_mod, mul_one]
        · have hqt' : q ^ 2 ∣ n * inv2 := (Nat.dvd_mod_iff hqdvd).1 hqt
          have h2qt : q ^ 2 ∣ n * g := by
            have : n * g = 2 * (n * inv2) := by
              calc n * g = n * (2 * inv2) := by rw [h2inv]
                _ = 2 * (n * inv2) := by ring
            rw [this]; exact dvd_mul_of_dvd_right hqt' 2
          have hq_cop_g : Nat.Coprime (q ^ 2) g := by
            have h1 : Nat.Coprime g (g - 1) := by
              have : g = (g - 1) + 1 := by omega
              rw [this]; exact Nat.coprime_self_add_left.2 (Nat.coprime_one_left _)
            exact (Nat.Coprime.coprime_dvd_right hqdvd h1).symm
          exact hcond q hq hqdvd (hq_cop_g.dvd_of_dvd_mul_right h2qt)
    refine ⟨heven_iff, ?_⟩
    rw [hcrt, ← heven_iff, hcrt]
    simp_rw [hR_eq]
  · intro hg3 hgo
    have h2g : 2 ∣ g - 1 := by obtain ⟨k, rfl⟩ := hgo; exact ⟨k, by omega⟩
    let H := (g - 1) / 2
    have h2H : 2 * H = g - 1 := by obtain ⟨k, rfl⟩ := hgo; dsimp [H]; omega
    have hH_pos : 0 < H := by omega
    -- Common helper: classify `∃ t, 2 * t ≡ n (mod g - 1) ∧ R (t % (g - 1))`
    have hsols : ∀ t : ℕ, (2 * t) % (g - 1) = n % (g - 1) →
        Even n ∧ (t % (g - 1) = (n / 2) % (g - 1) ∨ t % (g - 1) = (n / 2 + H) % (g - 1)) := by
      intro t ht
      have hn_even : Even n := by
        have h1 : (2 * t) % 2 = n % 2 := by
          rw [← Nat.mod_mod_of_dvd (2 * t) h2g, ht, Nat.mod_mod_of_dvd n h2g]
        rw [Nat.mul_mod_right] at h1
        exact Nat.even_iff.2 h1.symm
      have hn2 : 2 * (n / 2) = n := by have := Nat.even_iff.1 hn_even; omega
      have hH_eq : t % H = (n / 2) % H := by
        have h1 : (2 * t) % (2 * H) = (2 * (n / 2)) % (2 * H) := by rwa [h2H, hn2]
        rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) h1
      have hdiv_mod : ∀ x : ℕ, x % (2 * H) = x % H ∨ x % (2 * H) = x % H + H := by
        intro x
        have hd := Nat.div_add_mod (x % (2 * H)) H
        have hq : (x % (2 * H)) / H < 2 := by
          rw [Nat.div_lt_iff_lt_mul hH_pos, mul_comm]; exact Nat.mod_lt x (Nat.mul_pos hH_pos (by norm_num))
        have hm : x % (2 * H) % H = x % H := Nat.mod_mod_of_dvd x (dvd_mul_left H 2)
        rw [hm] at hd
        have hq_le : (x % (2 * H)) / H ≤ 1 := Nat.lt_succ_iff.1 hq
        rcases Nat.eq_zero_or_pos ((x % (2 * H)) / H) with h0 | hpos
        · left; rw [h0, mul_zero, zero_add] at hd; exact hd.symm
        · right
          have h1 : (x % (2 * H)) / H = 1 := le_antisymm hq_le hpos
          rw [h1, mul_one] at hd; omega
      refine ⟨hn_even, ?_⟩
      rw [← h2H]
      rcases hdiv_mod t with ht0 | ht1 <;> rcases hdiv_mod (n / 2) with hn0 | hn1
      · left; omega
      · right
        have h1 : (n / 2 + H) % (2 * H) = (n / 2) % H := by
          rw [Nat.add_mod, hn1, Nat.mod_eq_of_lt (by omega : H < 2 * H)]
          have : (n / 2) % H + H + H = (n / 2) % H + 2 * H := by ring
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ hH_pos) (by omega))]
        omega
      · right
        have h1 : (n / 2 + H) % (2 * H) = (n / 2) % H + H := by
          rw [Nat.add_mod, hn0, Nat.mod_eq_of_lt (by omega : H < 2 * H),
            Nat.mod_eq_of_lt (by have := Nat.mod_lt (n / 2) hH_pos; omega)]
        omega
      · left; omega
    have hboth_solve : Even n →
        (2 * (n / 2)) % (g - 1) = n % (g - 1) ∧ (2 * (n / 2 + H)) % (g - 1) = n % (g - 1) := by
      intro hn_even
      have hn2 : 2 * (n / 2) = n := by have := Nat.even_iff.1 hn_even; omega
      refine ⟨by rw [hn2], ?_⟩
      rw [mul_add, hn2, h2H, Nat.add_mod_right]
    have hq_odd_dvd_H : ∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ g - 1 → q ^ 2 ∣ H := by
      intro q hq hq2 hqdvd
      have hcop2 : Nat.Coprime (q ^ 2) 2 := (hq.coprime_iff_not_dvd.2 (by
        intro h; have := Nat.le_of_dvd (by norm_num) h; have := hq.two_le; omega)).pow_left 2
      rw [← h2H] at hqdvd
      exact hcop2.dvd_of_dvd_mul_left hqdvd
    have hcond_both : ∀ (R : ℕ → Prop),
        (R = inS2R g ∨ R = inS2TildeR g n) →
        (locallyAdmissible g R n ↔
          Even n ∧ (∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ g - 1 → ¬ q ^ 2 ∣ (n / 2)) ∧ (8 ∣ g - 1 → ¬ 4 ∣ (n / 2))) := by
      intro R hR_choice
      rw [hcrt]
      constructor
      · rintro ⟨t, ht, hRt⟩
        obtain ⟨hn_even, hcases⟩ := hsols t ht
        have hS2 : inS2R g (t % (g - 1)) := by
          rcases hR_choice with rfl | rfl
          · exact hRt
          · exact hRt.1
        refine ⟨hn_even, fun q hq hq2 hqdvd hqn2 => ?_, fun h8 h4 => ?_⟩
        · have hqH : q ^ 2 ∣ H := hq_odd_dvd_H q hq hq2 hqdvd
          have hqt : q ^ 2 ∣ t % (g - 1) := by
            rcases hcases with heq | heq
            · rw [heq]; exact (Nat.dvd_mod_iff hqdvd).2 hqn2
            · rw [heq]; exact (Nat.dvd_mod_iff hqdvd).2 (dvd_add hqn2 hqH)
          exact hS2 q hq hqdvd hqt
        · have h4g : 2 ^ 2 ∣ g - 1 := dvd_trans (by norm_num : 2 ^ 2 ∣ 8) h8
          have h4H : 4 ∣ H := by obtain ⟨m, hm⟩ := h8; refine ⟨m, by omega⟩
          have h4t : 2 ^ 2 ∣ t % (g - 1) := by
            rcases hcases with heq | heq
            · rw [heq]; exact (Nat.dvd_mod_iff h4g).2 (by simpa using h4)
            · rw [heq]; exact (Nat.dvd_mod_iff h4g).2 (by simpa using dvd_add h4 h4H)
          exact hS2 2 Nat.prime_two h4g h4t
      · rintro ⟨hn_even, hodd_q, h8_4⟩
        obtain ⟨hs1, hs2⟩ := hboth_solve hn_even
        have hodd_ok : ∀ (s : ℕ), (s = n / 2 ∨ s = n / 2 + H) →
            ∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ g - 1 → ¬ q ^ 2 ∣ s % (g - 1) := by
          intro s hs q hq hq2 hqdvd hqs
          have hqs' : q ^ 2 ∣ s := (Nat.dvd_mod_iff hqdvd).1 hqs
          have hqH : q ^ 2 ∣ H := hq_odd_dvd_H q hq hq2 hqdvd
          rcases hs with rfl | rfl
          · exact hodd_q q hq hq2 hqdvd hqs'
          · exact hodd_q q hq hq2 hqdvd ((Nat.dvd_add_left hqH).1 hqs')
        -- Split on g % 8: 1 (8 ∣ g-1), 5 (4 ∣ g-1, 8 ∤ g-1, H ≡ 2 mod 4), 3 or 7 (g % 4 = 3, H odd)
        by_cases h4g : 4 ∣ g - 1
        · -- g ≡ 1 (mod 4), so g % 4 ≠ 3 and inS2TildeR = inS2R
          have hnot3 : g % 4 ≠ 3 := by omega
          by_cases h8g : 8 ∣ g - 1
          · refine ⟨n / 2, hs1, ?_⟩
            have hS2 : inS2R g ((n / 2) % (g - 1)) := by
              intro q hq hqdvd hqs
              by_cases hq2 : q = 2
              · subst hq2
                have h4n : 4 ∣ n / 2 := by simpa using (Nat.dvd_mod_iff hqdvd).1 hqs
                exact h8_4 h8g h4n
              · exact hodd_ok (n / 2) (Or.inl rfl) q hq hq2 hqdvd hqs
            rcases hR_choice with rfl | rfl
            · exact hS2
            · exact ⟨hS2, fun h3 => absurd h3 hnot3⟩
          · -- H % 4 = 2, so one of n/2 and n/2 + H is not divisible by 4
            have hH_mod4 : H % 4 = 2 := by omega
            by_cases h4n : 4 ∣ n / 2
            · refine ⟨n / 2 + H, hs2, ?_⟩
              have hS2 : inS2R g ((n / 2 + H) % (g - 1)) := by
                intro q hq hqdvd hqs
                by_cases hq2 : q = 2
                · subst hq2
                  have h4s : 4 ∣ n / 2 + H := by simpa using (Nat.dvd_mod_iff hqdvd).1 hqs
                  have h4H : 4 ∣ H := (Nat.dvd_add_right h4n).1 h4s
                  omega
                · exact hodd_ok (n / 2 + H) (Or.inr rfl) q hq hq2 hqdvd hqs
              rcases hR_choice with rfl | rfl
              · exact hS2
              · exact ⟨hS2, fun h3 => absurd h3 hnot3⟩
            · refine ⟨n / 2, hs1, ?_⟩
              have hS2 : inS2R g ((n / 2) % (g - 1)) := by
                intro q hq hqdvd hqs
                by_cases hq2 : q = 2
                · subst hq2
                  exact h4n (by simpa using (Nat.dvd_mod_iff hqdvd).1 hqs)
                · exact hodd_ok (n / 2) (Or.inl rfl) q hq hq2 hqdvd hqs
              rcases hR_choice with rfl | rfl
              · exact hS2
              · exact ⟨hS2, fun h3 => absurd h3 hnot3⟩
        · -- g % 4 = 3, so H is odd and 4 ∤ g - 1; pick whichever of n/2 and n/2 + H is odd
          have hH_odd : H % 2 = 1 := by omega
          by_cases hodd_n2 : (n / 2) % 2 = 1
          · refine ⟨n / 2, hs1, ?_⟩
            have hS2 : inS2R g ((n / 2) % (g - 1)) := by
              intro q hq hqdvd hqs
              by_cases hq2 : q = 2
              · subst hq2; exact h4g (by simpa using hqdvd)
              · exact hodd_ok (n / 2) (Or.inl rfl) q hq hq2 hqdvd hqs
            have hodd_mod : Odd ((n / 2) % (g - 1)) := by
              rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd (n / 2) h2g] at *
              exact hodd_n2
            rcases hR_choice with rfl | rfl
            · exact hS2
            · exact ⟨hS2, fun _ _ => hodd_mod⟩
          · refine ⟨n / 2 + H, hs2, ?_⟩
            have hS2 : inS2R g ((n / 2 + H) % (g - 1)) := by
              intro q hq hqdvd hqs
              by_cases hq2 : q = 2
              · subst hq2; exact h4g (by simpa using hqdvd)
              · exact hodd_ok (n / 2 + H) (Or.inr rfl) q hq hq2 hqdvd hqs
            have hodd_mod : Odd ((n / 2 + H) % (g - 1)) := by
              rw [Nat.odd_iff]
              have h1 : (n / 2 + H) % (g - 1) % 2 = (n / 2 + H) % 2 := Nat.mod_mod_of_dvd _ h2g
              omega
            rcases hR_choice with rfl | rfl
            · exact hS2
            · exact ⟨hS2, fun _ _ => hodd_mod⟩
    exact ⟨hcond_both (inS2R g) (Or.inl rfl), hcond_both (inS2TildeR g n) (Or.inr rfl)⟩

end DigitSums.D9BgrSq2

#print axioms DigitSums.D9BgrSq2.lem_bgr_sq_carry_nat
#print axioms DigitSums.D9BgrSq2.lem_bgr_sq_carry
#print axioms DigitSums.D9BgrSq2.prop_bgr_sq_cex
#print axioms DigitSums.D9BgrSq2.cex_27_54
#print axioms DigitSums.D9BgrSq2.every_residue_sum_two_S2X
#print axioms DigitSums.D9BgrSq2.thm_bgr_sq_closed_i
