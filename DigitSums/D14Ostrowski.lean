/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L030 (Paper D14 / P17 `sarnak_numeration_and_cantor_divisors.tex`, §4):
- `eq_galois_id`: Galois-conjugate identity `q_i * β - q_{i+1} = -(-β)^{-(i + σ_a)}`.
- `lem_ostrowski_spans`: Galois-conjugate carry bound (a), exact monotone spans `U_a(m)`, `L_a(m)` (b),
  Zeckendorf bottom-run breaking `ℓ_bot(b m q_r) = 0` (c), and `a ≥ 2` bottom-digit forcing (d).
- `lem_ostrowski_kcube_iso`: Greedy threshold `k`-cube carry isolation for `s_{α_a}`.
- `lem_ostrowski_pair_iso`: Ostrowski pair isolation with `|w₁| ≠ |w₂|`.
-/
import Mathlib
import DigitSums.D14MixedRadix

set_option autoImplicit false

namespace DigitSums.D14Ostrowski

open Finset Real
open DigitSums.D14MixedRadix

/-! ## 1. Metallic Ratio `β_a`, Ostrowski Denominators `q_i`, Galois Identity, and Binet Formula -/

/-- The `a`-th metallic ratio `β_a = (a + √(a² + 4)) / 2`. -/
noncomputable def beta (a : ℕ) : ℝ :=
  ((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 4)) / 2

/-- Index shift `σ_a = 2` if `a = 1`, else `1`. -/
def sigma (a : ℕ) : ℕ :=
  if a = 1 then 2 else 1

/-- Metallic-ratio Ostrowski denominators: `q₀ = 1`, `q₁ = 2` (`a = 1`) or `a` (`a ≥ 2`),
`q_{i+2} = a q_{i+1} + q_i`. -/
def ostQ (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => if a = 1 then 2 else a
  | n + 2 => a * ostQ a (n + 1) + ostQ a n

lemma beta_gt_a {a : ℕ} (ha : 1 ≤ a) : (a : ℝ) < beta a := by
  unfold beta
  have h1 : (a : ℝ) < Real.sqrt ((a : ℝ) ^ 2 + 4) := by
    rw [Real.lt_sqrt (by positivity)]
    nlinarith
  linarith

lemma beta_gt_one {a : ℕ} (ha : 1 ≤ a) : 1 < beta a := by
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  linarith [beta_gt_a ha]

lemma beta_pos {a : ℕ} (ha : 1 ≤ a) : 0 < beta a := by linarith [beta_gt_one ha]

lemma beta_ne_zero {a : ℕ} (ha : 1 ≤ a) : beta a ≠ 0 := (beta_pos ha).ne'

lemma beta_sq {a : ℕ} : (beta a) ^ 2 = (a : ℝ) * beta a + 1 := by
  unfold beta
  have hsq : Real.sqrt ((a : ℝ) ^ 2 + 4) ^ 2 = (a : ℝ) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  nlinarith

lemma beta_sub_a {a : ℕ} (ha : 1 ≤ a) : beta a - (a : ℝ) = (beta a)⁻¹ := by
  have hne : beta a ≠ 0 := beta_ne_zero ha
  field_simp [hne]
  linarith [beta_sq (a := a)]

lemma beta_sub_inv {a : ℕ} (ha : 1 ≤ a) : beta a - (beta a)⁻¹ = (a : ℝ) := by
  linarith [beta_sub_a ha]

lemma one_sub_beta_inv_sq {a : ℕ} (ha : 1 ≤ a) :
    1 - (beta a)⁻¹ ^ 2 = (a : ℝ) * (beta a)⁻¹ := by
  have hne : beta a ≠ 0 := beta_ne_zero ha
  have h := beta_sq (a := a)
  field_simp [hne]
  linarith

lemma beta_gt_two_of_ge_two {a : ℕ} (ha : 2 ≤ a) : 2 < beta a := by
  have h2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  linarith [beta_gt_a (by omega : 1 ≤ a)]

lemma beta_inv_lt_half_of_ge_two {a : ℕ} (ha : 2 ≤ a) : (beta a)⁻¹ < 1 / 2 := by
  have h2 := beta_gt_two_of_ge_two ha
  rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
  linarith

lemma ostQ_pos {a : ℕ} (ha : 1 ≤ a) : ∀ i, 0 < ostQ a i
  | 0 => by simp [ostQ]
  | 1 => by unfold ostQ; split_ifs <;> omega
  | n + 2 => by
      unfold ostQ
      have := ostQ_pos ha (n + 1)
      have := ostQ_pos ha n
      nlinarith

lemma ostQ_succ_succ (a n : ℕ) : ostQ a (n + 2) = a * ostQ a (n + 1) + ostQ a n := rfl

lemma ostQ_strictMono {a : ℕ} (ha : 1 ≤ a) : StrictMono (ostQ a) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  match n with
  | 0 =>
    unfold ostQ
    by_cases h1 : a = 1
    · simp [h1]
    · simp [h1]; omega
  | k + 1 =>
    rw [ostQ_succ_succ]
    have hpos := ostQ_pos ha k
    have hpos1 := ostQ_pos ha (k + 1)
    nlinarith

lemma ostQ_le_of_le {a : ℕ} (ha : 1 ≤ a) {i j : ℕ} (h : i ≤ j) : ostQ a i ≤ ostQ a j :=
  (ostQ_strictMono ha).monotone h

/-- **Paper: D14 §4, Equation `eq:galois_id`**:
`q_i * β - q_{i+1} = -(-β)^{-(i + σ_a)}` for all `a ≥ 1` and `i ≥ 0`. -/
theorem eq_galois_id {a : ℕ} (ha : 1 ≤ a) (i : ℕ) :
    (ostQ a i : ℝ) * beta a - (ostQ a (i + 1) : ℝ) =
      - ((-(beta a)) ^ (-( (i + sigma a : ℕ) : ℤ ))) := by
  have hne : -(beta a) ≠ 0 := neg_ne_zero.mpr (beta_ne_zero ha)
  induction i with
  | zero =>
    unfold ostQ sigma
    by_cases h1 : a = 1
    · subst h1
      simp only [↓reduceIte, zero_add, Nat.cast_one, one_mul, Nat.cast_ofNat]
      have hsq : (beta 1) ^ 2 = beta 1 + 1 := by simpa using beta_sq (a := 1)
      have hne1 : beta 1 ≠ 0 := beta_ne_zero (by omega)
      rw [zpow_neg, zpow_ofNat, neg_sq]
      field_simp [hne1]
      nlinarith
    · simp only [h1, ↓reduceIte, zero_add, Nat.cast_one, one_mul]
      rw [zpow_neg, zpow_one, inv_neg, neg_neg]
      exact beta_sub_a ha
  | succ i ih =>
    have hrec : (ostQ a (i + 2) : ℝ) = (a : ℝ) * (ostQ a (i + 1) : ℝ) + (ostQ a i : ℝ) := by
      rw [ostQ_succ_succ]; push_cast; ring
    have hstep : (ostQ a (i + 1) : ℝ) * beta a - (ostQ a (i + 2) : ℝ) =
        (-(beta a))⁻¹ * ((ostQ a i : ℝ) * beta a - (ostQ a (i + 1) : ℝ)) := by
      rw [hrec]
      have hba := beta_sub_a ha
      have hbne : beta a ≠ 0 := beta_ne_zero ha
      rw [inv_neg]
      calc (ostQ a (i + 1) : ℝ) * beta a - ((a : ℝ) * (ostQ a (i + 1) : ℝ) + (ostQ a i : ℝ))
          = (ostQ a (i + 1) : ℝ) * (beta a - (a : ℝ)) - (ostQ a i : ℝ) := by ring
        _ = (ostQ a (i + 1) : ℝ) * (beta a)⁻¹ - (ostQ a i : ℝ) := by rw [hba]
        _ = -(beta a)⁻¹ * ((ostQ a i : ℝ) * beta a - (ostQ a (i + 1) : ℝ)) := by
            field_simp [hbne]; ring
    rw [hstep, ih]
    have hexp : -( (i + 1 + sigma a : ℕ) : ℤ ) = -1 + -( (i + sigma a : ℕ) : ℤ ) := by omega
    rw [hexp, zpow_add₀ hne, zpow_neg_one]
    ring

/-- **Binet formula** (uniform for all `a ≥ 1`):
`q_i * (β + β⁻¹) = β^{i + σ_a} - (-β)^{-(i + σ_a)}`. -/
theorem ostQ_binet {a : ℕ} (ha : 1 ≤ a) (i : ℕ) :
    (ostQ a i : ℝ) * (beta a + (beta a)⁻¹) =
      (beta a) ^ (i + sigma a) - (-(beta a)) ^ (-( (i + sigma a : ℕ) : ℤ )) := by
  have hbne : beta a ≠ 0 := beta_ne_zero ha
  have hne : -(beta a) ≠ 0 := neg_ne_zero.mpr hbne
  induction i using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      unfold ostQ sigma
      by_cases h1 : a = 1
      · subst h1
        simp only [↓reduceIte, zero_add, Nat.cast_one, one_mul]
        rw [zpow_neg, show ((2 : ℕ) : ℤ) = 2 from rfl, zpow_ofNat, neg_sq]
        have hsq : (beta 1) ^ 2 = beta 1 + 1 := by simpa using beta_sq (a := 1)
        field_simp [hbne]; nlinarith
      · simp only [h1, ↓reduceIte, zero_add, Nat.cast_one, one_mul, pow_one]
        rw [zpow_neg, zpow_one, inv_neg, sub_neg_eq_add]
    | 1 =>
      unfold ostQ sigma
      by_cases h1 : a = 1
      · subst h1
        simp only [↓reduceIte, Nat.cast_ofNat]
        rw [show (1 + 2 : ℕ) = 3 from rfl, zpow_neg, zpow_natCast]
        have hsq : (beta 1) ^ 2 = beta 1 + 1 := by simpa using beta_sq (a := 1)
        field_simp [hbne]
        have h3 : (beta 1) ^ 3 = 2 * beta 1 + 1 := by nlinarith
        have h6 : (beta 1) ^ 6 = ((beta 1) ^ 3) ^ 2 := by ring
        nlinarith
      · simp only [h1, ↓reduceIte]
        rw [show (1 + 1 : ℕ) = 2 from rfl, zpow_neg, zpow_natCast, neg_sq]
        have hsq := beta_sq (a := a)
        field_simp [hbne]; nlinarith
    | k + 2 =>
      have hrec : (ostQ a (k + 2) : ℝ) = (a : ℝ) * (ostQ a (k + 1) : ℝ) + (ostQ a k : ℝ) := by
        rw [ostQ_succ_succ]; push_cast; ring
      rw [hrec, add_mul, mul_assoc, ih (k + 1) (by omega), ih k (by omega)]
      have hpos_rec : (a : ℝ) * (beta a) ^ (k + 1 + sigma a) + (beta a) ^ (k + sigma a) =
          (beta a) ^ (k + 2 + sigma a) := by
        rw [show k + 2 + sigma a = (k + sigma a) + 2 by omega,
            show k + 1 + sigma a = (k + sigma a) + 1 by omega,
            pow_add (beta a) (k + sigma a) 2, pow_add (beta a) (k + sigma a) 1, pow_one,
            beta_sq (a := a)]
        ring
      have hneg_rec : (a : ℝ) * (-(beta a)) ^ (-( (k + 1 + sigma a : ℕ) : ℤ )) +
          (-(beta a)) ^ (-( (k + sigma a : ℕ) : ℤ )) =
          (-(beta a)) ^ (-( (k + 2 + sigma a : ℕ) : ℤ )) := by
        have he1 : -( (k + 1 + sigma a : ℕ) : ℤ ) = -( (k + 2 + sigma a : ℕ) : ℤ ) + 1 := by omega
        have he0 : -( (k + sigma a : ℕ) : ℤ ) = -( (k + 2 + sigma a : ℕ) : ℤ ) + 2 := by omega
        rw [he1, he0, zpow_add₀ hne, zpow_add₀ hne, zpow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
            neg_sq, beta_sq (a := a)]
        ring
      linarith

/-! ## 2. Ostrowski Admissibility, Greedy Expansion, Uniqueness, and Single Merge -/

/-- Markov admissibility of an Ostrowski digit sequence `d : ℕ → ℕ` for parameter `a ≥ 1`. -/
def IsOstrowskiAdmissible (a : ℕ) (d : ℕ → ℕ) : Prop :=
  (∃ N, ∀ i ≥ N, d i = 0) ∧
  if a = 1 then
    (∀ i, d i ≤ 1) ∧ (∀ i, d i = 1 → d (i + 1) = 0)
  else
    d 0 < a ∧ (∀ i, d i ≤ a) ∧ (∀ i, d (i + 1) = a → d i = 0)

/-- Fundamental prefix-sum bound: any admissible digit sequence truncated below `N` evaluates to
strictly less than `q_N`. -/
lemma ostQ_sum_lt {a : ℕ} (ha : 1 ≤ a) {d : ℕ → ℕ} (hd : IsOstrowskiAdmissible a d) (N : ℕ) :
    ∑ i ∈ range N, d i * ostQ a i < ostQ a N := by
  induction N using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [ostQ]
    | 1 =>
      simp only [range_one, sum_singleton, ostQ, mul_one]
      rcases hd with ⟨_, hcond⟩
      by_cases h1 : a = 1
      · simp only [h1, ↓reduceIte] at hcond ⊢
        have := hcond.1 0; omega
      · simp only [h1, ↓reduceIte] at hcond ⊢
        exact hcond.1
    | k + 2 =>
      rw [Finset.sum_range_succ]
      rcases hd with ⟨_, hcond⟩
      by_cases h1 : a = 1
      · subst h1
        simp only [↓reduceIte] at hcond
        have hdle := hcond.1 (k + 1)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdle with hz | ho
        · rw [hz, zero_mul, add_zero]
          exact lt_trans (ih (k + 1) (by omega)) (ostQ_strictMono ha (by omega : k + 1 < k + 2))
        · have hprev : d k = 0 := by
            by_contra hne
            have hdk1 : d k = 1 := by have := hcond.1 k; omega
            have := hcond.2 k hdk1; omega
          rw [Finset.sum_range_succ, hprev, zero_mul, add_zero, ho, one_mul]
          have hlt := ih k (by omega)
          rw [ostQ_succ_succ]; omega
      · simp only [h1, ↓reduceIte] at hcond
        have hdle := hcond.2.1 (k + 1)
        by_cases htop : d (k + 1) = a
        · have hprev : d k = 0 := hcond.2.2 k htop
          rw [Finset.sum_range_succ, hprev, zero_mul, add_zero, htop]
          have hlt := ih k (by omega)
          rw [ostQ_succ_succ]; omega
        · have hlt_a : d (k + 1) ≤ a - 1 := by omega
          have hlt_prev := ih (k + 1) (by omega)
          have hpos_k := ostQ_pos ha k
          have hmul : d (k + 1) * ostQ a (k + 1) ≤ (a - 1) * ostQ a (k + 1) :=
            Nat.mul_le_mul_right _ hlt_a
          rw [ostQ_succ_succ]
          have heq : (a - 1) * ostQ a (k + 1) + ostQ a (k + 1) = a * ostQ a (k + 1) := by
            cases a with
            | zero => omega
            | succ a' => simp [Nat.succ_mul]
          omega

/-- **Uniqueness of Ostrowski representations**: two admissible digit sequences with the same
value are identically equal. -/
theorem ostDigit_unique {a : ℕ} (ha : 1 ≤ a) {d₁ d₂ : ℕ → ℕ}
    (h₁ : IsOstrowskiAdmissible a d₁) (h₂ : IsOstrowskiAdmissible a d₂)
    {N : ℕ} (hN₁ : ∀ i ≥ N, d₁ i = 0) (hN₂ : ∀ i ≥ N, d₂ i = 0)
    (heq : ∑ i ∈ range N, d₁ i * ostQ a i = ∑ i ∈ range N, d₂ i * ostQ a i) :
    d₁ = d₂ := by
  funext i
  by_contra hne
  -- Let M be the largest index < N where d₁ M ≠ d₂ M
  have hex : ∃ j ∈ range N, d₁ j ≠ d₂ j := by
    by_cases hi : i < N
    · exact ⟨i, mem_range.mpr hi, hne⟩
    · exfalso; exact hne (by rw [hN₁ i (by omega), hN₂ i (by omega)])
  set S := (range N).filter (fun j => d₁ j ≠ d₂ j)
  have hSne : S.Nonempty := by
    rcases hex with ⟨j, hj, hne'⟩
    exact ⟨j, mem_filter.mpr ⟨hj, hne'⟩⟩
  set M := S.max' hSne
  have hM_mem : M ∈ S := max'_mem S hSne
  have hM_lt : M < N := mem_range.mp (mem_filter.mp hM_mem).1
  have hM_ne : d₁ M ≠ d₂ M := (mem_filter.mp hM_mem).2
  have h_above : ∀ j, M < j → j < N → d₁ j = d₂ j := by
    intro j hMj hjN
    by_contra hne'
    have hjS : j ∈ S := mem_filter.mpr ⟨mem_range.mpr hjN, hne'⟩
    have hle := le_max' S j hjS
    omega
  -- Split both sums at M + 1; the tails above M cancel
  have hsplit : ∀ d : ℕ → ℕ,
      ∑ j ∈ range N, d j * ostQ a j =
        (∑ j ∈ range (M + 1), d j * ostQ a j) + ∑ j ∈ Ico (M + 1) N, d j * ostQ a j := by
    intro d
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : M + 1 ≤ N)]
  have htail : ∑ j ∈ Ico (M + 1) N, d₁ j * ostQ a j = ∑ j ∈ Ico (M + 1) N, d₂ j * ostQ a j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mem_Ico] at hj
    rw [h_above j (by omega) hj.2]
  rw [hsplit d₁, hsplit d₂, htail] at heq
  have hlow : ∑ j ∈ range (M + 1), d₁ j * ostQ a j = ∑ j ∈ range (M + 1), d₂ j * ostQ a j :=
    add_right_cancel heq
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hlow
  have hlt1 := ostQ_sum_lt ha h₁ M
  have hlt2 := ostQ_sum_lt ha h₂ M
  rcases lt_or_gt_of_ne hM_ne with hlt | hgt
  · have : (d₁ M + 1) * ostQ a M ≤ d₂ M * ostQ a M := Nat.mul_le_mul_right _ hlt
    rw [add_mul, one_mul] at this
    omega
  · have : (d₂ M + 1) * ostQ a M ≤ d₁ M * ostQ a M := Nat.mul_le_mul_right _ hgt
    rw [add_mul, one_mul] at this
    omega

/-- Existence of a unique admissible Ostrowski representation for every `n : ℕ`. -/
theorem ostrowski_exists {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    ∃ d : ℕ → ℕ, IsOstrowskiAdmissible a d ∧ ∃ N, (∀ i ≥ N, d i = 0) ∧ ∑ i ∈ range N, d i * ostQ a i = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨fun _ => 0, ⟨⟨0, fun _ _ => rfl⟩, ?_⟩, 0, fun _ _ => rfl, by simp⟩
      by_cases h1 : a = 1
      · simp [h1]
      · simp [h1]; omega
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      -- Find largest k such that ostQ a k ≤ n
      have hex_gt : ∃ m, n < ostQ a m := by
        refine ⟨n + 1, ?_⟩
        have hmono : ∀ m, m < ostQ a m := by
          intro m; induction m with
          | zero => simp [ostQ]
          | succ m ihm =>
            have hlt := ostQ_strictMono ha (show m < m + 1 by omega)
            omega
        exact lt_trans (Nat.lt_succ_self n) (hmono (n + 1))
      set m_top := Nat.find hex_gt
      have hm_gt : n < ostQ a m_top := Nat.find_spec hex_gt
      have hm_pos : 0 < m_top := by
        by_contra h0
        have hm0 : m_top = 0 := by omega
        rw [hm0, ostQ] at hm_gt; omega
      set k := m_top - 1
      have hk_le : ostQ a k ≤ n := by
        have := Nat.find_min hex_gt (show k < m_top by omega)
        omega
      have hk1_gt : n < ostQ a (k + 1) := by
        rwa [show k + 1 = m_top by omega]
      set qk := ostQ a k
      have hqk_pos : 0 < qk := ostQ_pos ha k
      set c := n / qk
      set r := n % qk
      have hc_pos : 1 ≤ c := Nat.div_pos hk_le hqk_pos
      have hr_lt_qk : r < qk := Nat.mod_lt n hqk_pos
      have hr_lt_n : r < n := lt_of_lt_of_le hr_lt_qk hk_le
      have hdm : c * qk + r = n := by dsimp [c, r]; have := Nat.div_add_mod n qk; linarith
      obtain ⟨dr, hdr_adm, Nr, hNr_zero, hNr_sum⟩ := ih r hr_lt_n
      have hdr_ge_k : ∀ j ≥ k, dr j = 0 := by
        intro j hj
        by_contra hne
        have hj_lt : j < Nr := by by_contra hge; exact hne (hNr_zero j (by omega))
        have hle : ostQ a j ≤ ∑ i ∈ range Nr, dr i * ostQ a i := by
          have h1 : ostQ a j ≤ dr j * ostQ a j := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
          exact le_trans h1 (Finset.single_le_sum (f := fun i => dr i * ostQ a i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj_lt))
        rw [hNr_sum] at hle
        have hqj_ge : qk ≤ ostQ a j := ostQ_le_of_le ha hj
        omega
      let d : ℕ → ℕ := fun j => if j = k then c else dr j
      have hd_zero : ∀ j ≥ k + 1, d j = 0 := by
        intro j hj; dsimp [d]; rw [if_neg (by omega)]; exact hdr_ge_k j (by omega)
      have hd_sum : ∑ i ∈ range (k + 1), d i * ostQ a i = n := by
        rw [Finset.sum_range_succ]
        have hlow : ∑ i ∈ range k, d i * ostQ a i = r := by
          have h1 : ∑ i ∈ range k, d i * ostQ a i = ∑ i ∈ range k, dr i * ostQ a i :=
            Finset.sum_congr rfl fun i hi => by dsimp [d]; rw [if_neg (by rw [mem_range] at hi; omega)]
          rw [h1, ← hNr_sum]
          rcases le_or_gt k Nr with hle | hgt
          · rw [← Finset.sum_range_add_sum_Ico _ hle]
            have h0 : ∑ i ∈ Ico k Nr, dr i * ostQ a i = 0 :=
              Finset.sum_eq_zero fun i hi => by rw [hdr_ge_k i (mem_Ico.mp hi).1, zero_mul]
            rw [h0, add_zero]
          · rw [← Finset.sum_range_add_sum_Ico _ hgt.le]
            have h0 : ∑ i ∈ Ico Nr k, dr i * ostQ a i = 0 :=
              Finset.sum_eq_zero fun i hi => by rw [hNr_zero i (mem_Ico.mp hi).1, zero_mul]
            rw [h0, add_zero]
        rw [hlow]; dsimp [d]; rw [if_pos rfl]; linarith
      refine ⟨d, ⟨⟨k + 1, hd_zero⟩, ?_⟩, k + 1, hd_zero, hd_sum⟩
      rcases hdr_adm with ⟨_, hdr_cond⟩
      by_cases h1 : a = 1
      · subst h1
        simp only [↓reduceIte] at hdr_cond ⊢
        have hc1 : c = 1 := by
          have hlt2 : ostQ 1 (k + 1) ≤ 2 * ostQ 1 k := by
            cases hk_c : k with
            | zero => simp [ostQ]
            | succ k' =>
              rw [ostQ_succ_succ]
              have := ostQ_le_of_le (a := 1) (by omega) (by omega : k' ≤ k' + 1)
              omega
          have : c < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
        refine ⟨fun i => ?_, fun i hi => ?_⟩
        · dsimp [d]; split_ifs
          · omega
          · exact hdr_cond.1 i
        · dsimp [d] at hi ⊢
          by_cases hik : i = k
          · rw [hik, if_neg (by omega)]; exact hdr_ge_k (k + 1) (by omega)
          · rw [if_neg hik] at hi
            by_cases hi1k : i + 1 = k
            · exfalso
              have hi_lt : i < Nr := by by_contra hge; have := hNr_zero i (by omega); omega
              have hle_r : ostQ 1 i ≤ r := by
                rw [← hNr_sum]
                have h1' : ostQ 1 i ≤ dr i * ostQ 1 i := by rw [hi, one_mul]
                exact le_trans h1' (Finset.single_le_sum (f := fun j => dr j * ostQ 1 j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi_lt))
              have hq_rec : ostQ 1 (k + 1) = ostQ 1 k + ostQ 1 i := by
                have hk_eq : k = i + 1 := hi1k.symm
                rw [hk_eq, ostQ_succ_succ]; omega
              rw [hc1, one_mul] at hdm; dsimp [qk] at hdm; omega
            · rw [if_neg hi1k]; exact hdr_cond.2 i hi
      · simp only [h1, ↓reduceIte] at hdr_cond ⊢
        have hc_le : c ≤ a := by
          have hlt_a1 : ostQ a (k + 1) ≤ (a + 1) * ostQ a k := by
            cases hk_c : k with
            | zero => unfold ostQ; simp [h1]
            | succ k' =>
              rw [ostQ_succ_succ]
              have := ostQ_le_of_le ha (by omega : k' ≤ k' + 1)
              nlinarith
          have : c < a + 1 := Nat.div_lt_of_lt_mul (by nlinarith)
          omega
        have hc0 : k = 0 → c < a := by
          intro hk0
          have hq1 : ostQ a 1 = a := by unfold ostQ; simp [h1]
          have hq0 : qk = 1 := by dsimp [qk]; rw [hk0]; rfl
          rw [hk0, zero_add, hq1] at hk1_gt
          dsimp [c]; rw [hq0, Nat.div_one]; exact hk1_gt
        refine ⟨?_, fun i => ?_, fun i hi => ?_⟩
        · dsimp [d]; split_ifs with h0k
          · exact hc0 h0k.symm
          · exact hdr_cond.1
        · dsimp [d]; split_ifs
          · exact hc_le
          · exact hdr_cond.2.1 i
        · dsimp [d] at hi ⊢
          by_cases hik : i = k
          · rw [hik, if_neg (by omega)] at hi
            have := hdr_ge_k (k + 1) (by omega); omega
          · rw [if_neg hik]
            by_cases hi1k : i + 1 = k
            · rw [if_pos hi1k] at hi
              have hr_lt_qi : r < ostQ a i := by
                have hk_eq : k = i + 1 := hi1k.symm
                have hq_rec : ostQ a (k + 1) = a * ostQ a k + ostQ a i := by
                  rw [hk_eq, ostQ_succ_succ]
                dsimp [qk] at hdm; rw [hi] at hdm; omega
              by_contra hne
              have hi_lt : i < Nr := by by_contra hge; exact hne (hNr_zero i (by omega))
              have hle_r : ostQ a i ≤ r := by
                rw [← hNr_sum]
                have h1' : ostQ a i ≤ dr i * ostQ a i := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
                exact le_trans h1' (Finset.single_le_sum (f := fun j => dr j * ostQ a j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi_lt))
              omega
            · rw [if_neg hi1k] at hi
              exact hdr_cond.2.2 i hi

/-- The canonical Ostrowski digit function `ε_i^{(α_a)}(n)`. -/
noncomputable def ostDigit (a n : ℕ) : ℕ → ℕ :=
  if ha : 1 ≤ a then Classical.choose (ostrowski_exists ha n) else fun _ => 0

lemma ostDigit_spec {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    IsOstrowskiAdmissible a (ostDigit a n) ∧
    ∃ N, (∀ i ≥ N, ostDigit a n i = 0) ∧ ∑ i ∈ range N, ostDigit a n i * ostQ a i = n := by
  unfold ostDigit; rw [dif_pos ha]; exact Classical.choose_spec (ostrowski_exists ha n)

lemma ostDigit_admissible {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    IsOstrowskiAdmissible a (ostDigit a n) := (ostDigit_spec ha n).1

/-- Any admissible sequence evaluating to `n` equals `ostDigit a n`. -/
lemma ostDigit_eq_of_admissible {a : ℕ} (ha : 1 ≤ a) {n N : ℕ} {d : ℕ → ℕ}
    (hd : IsOstrowskiAdmissible a d) (hN : ∀ i ≥ N, d i = 0)
    (hsum : ∑ i ∈ range N, d i * ostQ a i = n) :
    ostDigit a n = d := by
  obtain ⟨h_adm, N', hN', hsum'⟩ := ostDigit_spec ha n
  set M := max N N'
  have h1 : ∑ i ∈ range M, ostDigit a n i * ostQ a i = n := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_right N N'), hsum']
    have h0 : ∑ i ∈ Ico N' M, ostDigit a n i * ostQ a i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hN' i (mem_Ico.mp hi).1, zero_mul]
    rw [h0, add_zero]
  have h2 : ∑ i ∈ range M, d i * ostQ a i = n := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_left N N'), hsum]
    have h0 : ∑ i ∈ Ico N M, d i * ostQ a i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hN i (mem_Ico.mp hi).1, zero_mul]
    rw [h0, add_zero]
  exact ostDigit_unique ha h_adm hd
    (fun i hi => hN' i (le_trans (le_max_right N N') hi))
    (fun i hi => hN i (le_trans (le_max_left N N') hi))
    (h1.trans h2.symm)

lemma ostDigit_zero {a : ℕ} (ha : 1 ≤ a) : ostDigit a 0 = fun _ => 0 := by
  refine ostDigit_eq_of_admissible ha (N := 0) ⟨⟨0, fun _ _ => rfl⟩, ?_⟩ (fun _ _ => rfl) (by simp)
  by_cases h1 : a = 1
  · simp [h1]
  · simp [h1]; omega

lemma ostDigit_ostQ {a : ℕ} (ha : 1 ≤ a) (r : ℕ) :
    ostDigit a (ostQ a r) = fun i => if i = r then 1 else 0 := by
  refine ostDigit_eq_of_admissible ha (N := r + 1) ⟨⟨r + 1, fun i hi => if_neg (by omega)⟩, ?_⟩
    (fun i hi => if_neg (by omega)) ?_
  · by_cases h1 : a = 1
    · simp only [h1, ↓reduceIte]
      refine ⟨fun i => by split_ifs <;> omega, fun i hi => ?_⟩
      split_ifs at hi with hir
      · rw [if_neg (by omega)]
    · simp only [h1, ↓reduceIte]
      refine ⟨by split_ifs <;> omega, fun i => by split_ifs <;> omega, fun i hi => ?_⟩
      split_ifs at hi <;> omega
  · rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hne; simp [hne]
    · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_self r)) hnot

/-- Finite support of `ostDigit a n`. -/
noncomputable def ostSupp (a n : ℕ) : Finset ℕ :=
  if ha : 1 ≤ a then
    (range (Classical.choose (ostDigit_spec ha n).2)).filter (fun i => ostDigit a n i ≠ 0)
  else ∅

lemma mem_ostSupp_iff {a : ℕ} (ha : 1 ≤ a) {n i : ℕ} :
    i ∈ ostSupp a n ↔ ostDigit a n i ≠ 0 := by
  unfold ostSupp; rw [dif_pos ha, mem_filter, mem_range]
  have hspec := Classical.choose_spec (ostDigit_spec ha n).2
  constructor
  · exact fun h => h.2
  · intro hne
    refine ⟨?_, hne⟩
    by_contra hge
    exact hne (hspec.1 i (by omega))

lemma ostSupp_nonempty {a : ℕ} (ha : 1 ≤ a) {n : ℕ} (hn : 0 < n) : (ostSupp a n).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h0 : ∀ i, ostDigit a n i = 0 := by
    intro i; by_contra hne
    have hmem : i ∈ ostSupp a n := (mem_ostSupp_iff ha).mpr hne
    rw [hemp] at hmem; exact Finset.notMem_empty i hmem
  obtain ⟨N, _, hsum⟩ := (ostDigit_spec ha n).2
  have : ∑ i ∈ range N, ostDigit a n i * ostQ a i = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [h0 i, zero_mul]
  omega

lemma ostSum_eval {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    ∑ i ∈ ostSupp a n, ostDigit a n i * ostQ a i = n := by
  obtain ⟨N, hN_zero, hN_sum⟩ := (ostDigit_spec ha n).2
  calc ∑ i ∈ ostSupp a n, ostDigit a n i * ostQ a i
      = ∑ i ∈ range N, ostDigit a n i * ostQ a i := by
        refine Finset.sum_subset ?_ ?_
        · intro i hi
          rw [mem_ostSupp_iff ha] at hi; rw [mem_range]
          by_contra hge; exact hi (hN_zero i (by omega))
        · intro i _ hnot
          rw [mem_ostSupp_iff ha, not_not] at hnot; rw [hnot, zero_mul]
    _ = n := hN_sum

/-- Ostrowski digit sum `s_{α_a}(n) = ∑_{i ≥ 0} ε_i^{(α_a)}(n)`. -/
noncomputable def ostSum (a n : ℕ) : ℕ :=
  ∑ i ∈ ostSupp a n, ostDigit a n i

lemma ostSum_eq_sum_range {a : ℕ} (ha : 1 ≤ a) {n N : ℕ} (hN : ∀ i ≥ N, ostDigit a n i = 0) :
    ostSum a n = ∑ i ∈ range N, ostDigit a n i := by
  unfold ostSum
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    rw [mem_ostSupp_iff ha] at hi; rw [mem_range]
    by_contra hge; exact hi (hN i (by omega))
  · intro i _ hnot
    rw [mem_ostSupp_iff ha, not_not] at hnot; exact hnot

/-- Minimum support index `min supp_a(n)` for `n > 0`. -/
noncomputable def ostMinSupp (a n : ℕ) (ha : 1 ≤ a) (hn : 0 < n) : ℕ :=
  (ostSupp a n).min' (ostSupp_nonempty ha hn)

/-- Maximum support index `max supp_a(n)` for `n > 0`. -/
noncomputable def ostMaxSupp (a n : ℕ) (ha : 1 ≤ a) (hn : 0 < n) : ℕ :=
  (ostSupp a n).max' (ostSupp_nonempty ha hn)

lemma ostDigit_lt_minSupp {a : ℕ} (ha : 1 ≤ a) {n : ℕ} (hn : 0 < n) {i : ℕ}
    (hi : i < ostMinSupp a n ha hn) : ostDigit a n i = 0 := by
  by_contra hne
  have hmem : i ∈ ostSupp a n := (mem_ostSupp_iff ha).mpr hne
  have hle := Finset.min'_le _ _ hmem
  unfold ostMinSupp at hi; omega

lemma ostDigit_gt_maxSupp {a : ℕ} (ha : 1 ≤ a) {n : ℕ} (hn : 0 < n) {i : ℕ}
    (hi : ostMaxSupp a n ha hn < i) : ostDigit a n i = 0 := by
  by_contra hne
  have hmem : i ∈ ostSupp a n := (mem_ostSupp_iff ha).mpr hne
  have hle := Finset.le_max' _ _ hmem
  unfold ostMaxSupp at hi; omega

lemma ostDigit_minSupp_pos {a : ℕ} (ha : 1 ≤ a) {n : ℕ} (hn : 0 < n) :
    0 < ostDigit a n (ostMinSupp a n ha hn) := by
  have hmem := Finset.min'_mem (ostSupp a n) (ostSupp_nonempty ha hn)
  exact Nat.pos_of_ne_zero ((mem_ostSupp_iff ha).mp hmem)

lemma ostDigit_maxSupp_pos {a : ℕ} (ha : 1 ≤ a) {n : ℕ} (hn : 0 < n) :
    0 < ostDigit a n (ostMaxSupp a n ha hn) := by
  have hmem := Finset.max'_mem (ostSupp a n) (ostSupp_nonempty ha hn)
  exact Nat.pos_of_ne_zero ((mem_ostSupp_iff ha).mp hmem)

lemma ostQ_maxSupp_le {a : ℕ} (ha : 1 ≤ a) {n : ℕ} (hn : 0 < n) :
    ostQ a (ostMaxSupp a n ha hn) ≤ n := by
  have hmem := Finset.max'_mem (ostSupp a n) (ostSupp_nonempty ha hn)
  have hpos := ostDigit_maxSupp_pos ha hn
  calc ostQ a (ostMaxSupp a n ha hn)
      ≤ ostDigit a n (ostMaxSupp a n ha hn) * ostQ a (ostMaxSupp a n ha hn) :=
        Nat.le_mul_of_pos_left _ hpos
    _ ≤ ∑ i ∈ ostSupp a n, ostDigit a n i * ostQ a i :=
        Finset.single_le_sum (f := fun i => ostDigit a n i * ostQ a i) (fun _ _ => Nat.zero_le _) hmem
    _ = n := ostSum_eval ha n

lemma lt_ostQ_maxSupp_succ {a : ℕ} (ha : 1 ≤ a) {n : ℕ} (hn : 0 < n) :
    n < ostQ a (ostMaxSupp a n ha hn + 1) := by
  have hsum : ∑ i ∈ ostSupp a n, ostDigit a n i * ostQ a i =
      ∑ i ∈ range (ostMaxSupp a n ha hn + 1), ostDigit a n i * ostQ a i := by
    refine Finset.sum_subset ?_ ?_
    · intro i hi
      rw [mem_range]
      have hle := Finset.le_max' (ostSupp a n) i hi
      unfold ostMaxSupp; omega
    · intro i _ hnot
      rw [mem_ostSupp_iff ha, not_not] at hnot; rw [hnot, zero_mul]
  calc n = ∑ i ∈ ostSupp a n, ostDigit a n i * ostQ a i := (ostSum_eval ha n).symm
    _ = ∑ i ∈ range (ostMaxSupp a n ha hn + 1), ostDigit a n i * ostQ a i := hsum
    _ < ostQ a (ostMaxSupp a n ha hn + 1) :=
        ostQ_sum_lt ha (ostDigit_admissible ha n) (ostMaxSupp a n ha hn + 1)

/-- **Disjoint-support additivity**: If `n₁` is supported below `M` and `n₂` is supported on `[M + 1, ∞)`
(so there is at least one zero gap at index `M`), then `ostDigit a (n₁ + n₂) = ostDigit a n₁ + ostDigit a n₂`
and `ostSum a (n₁ + n₂) = ostSum a n₁ + ostSum a n₂`. -/
theorem ostDigit_add_disjoint {a : ℕ} (ha : 1 ≤ a) {n₁ n₂ M : ℕ}
    (h₁ : ∀ i ≥ M, ostDigit a n₁ i = 0)
    (h₂ : ∀ i ≤ M, ostDigit a n₂ i = 0) :
    ostDigit a (n₁ + n₂) = (fun i => ostDigit a n₁ i + ostDigit a n₂ i) ∧
    ostSum a (n₁ + n₂) = ostSum a n₁ + ostSum a n₂ := by
  obtain ⟨N₂, hN₂_zero, hN₂_sum⟩ := (ostDigit_spec ha n₂).2
  set N := max (M + 1) N₂
  have hN₁_zero : ∀ i ≥ N, ostDigit a n₁ i = 0 := fun i hi => h₁ i (by omega)
  have hN₂_zero' : ∀ i ≥ N, ostDigit a n₂ i = 0 := fun i hi => hN₂_zero i (le_trans (le_max_right _ _) hi)
  have hd_adm : IsOstrowskiAdmissible a (fun i => ostDigit a n₁ i + ostDigit a n₂ i) := by
    refine ⟨⟨N, fun i hi => by dsimp only; rw [hN₁_zero i hi, hN₂_zero' i hi]⟩, ?_⟩
    have ha1 := (ostDigit_admissible ha n₁).2
    have ha2 := (ostDigit_admissible ha n₂).2
    by_cases h1a : a = 1
    · subst h1a; simp only [↓reduceIte] at ha1 ha2 ⊢
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · by_cases him : i < M
        · rw [h₂ i (by omega), add_zero]; exact ha1.1 i
        · rw [h₁ i (by omega), zero_add]; exact ha2.1 i
      · by_cases him : i < M
        · rw [h₂ i (by omega), add_zero] at hi
          by_cases hi1 : i + 1 < M
          · rw [h₂ (i + 1) (by omega), add_zero]; exact ha1.2 i hi
          · rw [h₁ (i + 1) (by omega), h₂ (i + 1) (by omega)]
        · rw [h₁ i (by omega), zero_add] at hi
          rw [h₁ (i + 1) (by omega), zero_add]; exact ha2.2 i hi
    · simp only [h1a, ↓reduceIte] at ha1 ha2 ⊢
      refine ⟨?_, fun i => ?_, fun i hi => ?_⟩
      · rw [h₂ 0 (Nat.zero_le M), add_zero]; exact ha1.1
      · by_cases him : i < M
        · rw [h₂ i (by omega), add_zero]; exact ha1.2.1 i
        · rw [h₁ i (by omega), zero_add]; exact ha2.2.1 i
      · by_cases hi1 : i + 1 < M
        · rw [h₂ (i + 1) (by omega), add_zero] at hi
          rw [h₂ i (by omega), add_zero]; exact ha1.2.2 i hi
        · by_cases hi1M : i + 1 = M
          · rw [h₁ (i + 1) (by omega), h₂ (i + 1) (by omega)] at hi; omega
          · rw [h₁ (i + 1) (by omega), zero_add] at hi
            rw [h₁ i (by omega), zero_add]; exact ha2.2.2 i hi
  have hsum_eq : ∑ i ∈ range N, (ostDigit a n₁ i + ostDigit a n₂ i) * ostQ a i = n₁ + n₂ := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    have hs1 : ∑ i ∈ range N, ostDigit a n₁ i * ostQ a i = n₁ := by
      calc ∑ i ∈ range N, ostDigit a n₁ i * ostQ a i
          = ∑ i ∈ ostSupp a n₁, ostDigit a n₁ i * ostQ a i := by
            symm; refine Finset.sum_subset ?_ ?_
            · intro i hi; rw [mem_ostSupp_iff ha] at hi; rw [mem_range]
              by_contra hge; exact hi (hN₁_zero i (by omega))
            · intro i _ hnot; rw [mem_ostSupp_iff ha, not_not] at hnot; rw [hnot, zero_mul]
        _ = n₁ := ostSum_eval ha n₁
    have hs2 : ∑ i ∈ range N, ostDigit a n₂ i * ostQ a i = n₂ := by
      rw [← Finset.sum_range_add_sum_Ico _ (le_max_right (M + 1) N₂), hN₂_sum]
      have h0 : ∑ i ∈ Ico N₂ N, ostDigit a n₂ i * ostQ a i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hN₂_zero i (mem_Ico.mp hi).1, zero_mul]
      rw [h0, add_zero]
    omega
  have hdig := ostDigit_eq_of_admissible ha hd_adm (fun i hi => by rw [hN₁_zero i hi, hN₂_zero' i hi]) hsum_eq
  refine ⟨hdig, ?_⟩
  rw [ostSum_eq_sum_range ha (N := N) (fun i hi => by rw [hdig]; dsimp only; rw [hN₁_zero i hi, hN₂_zero' i hi]),
      ostSum_eq_sum_range ha hN₁_zero, ostSum_eq_sum_range ha hN₂_zero']
  simp_rw [hdig, Finset.sum_add_distrib]

/-- **Terminating Single-Merge Lemma**: Suppose `n_lo` is supported on `[0, M - 1]` with
`ε_{M-1}(n_lo) = 1`, `ε_{M-2}(n_lo) = 0` (when `M ≥ 2`), and `n_hi` is supported on `[M, ∞)`
with `ε_M(n_hi) = a`, `ε_{M+1}(n_hi) ≤ a - 1`, and `ε_{M+2}(n_hi) ≤ a - 1` (and for `a = 1`,
`ε_{M+1}(n_hi) = 0` and `ε_{M+2}(n_hi) = 0`).
Then adding `n_lo` and `n_hi` triggers the single terminating merge `q_{M-1} + a q_M = q_{M+1}`,
so `ostSum a (n_lo + n_hi) = ostSum a n_lo + ostSum a n_hi - a`. -/
theorem ostSum_single_merge {a : ℕ} (ha : 1 ≤ a) {n_lo n_hi M : ℕ} (hM : 1 ≤ M)
    (hlo_hi : ∀ i ≥ M, ostDigit a n_lo i = 0)
    (hlo_top : ostDigit a n_lo (M - 1) = 1)
    (hhi_lo : ∀ i < M, ostDigit a n_hi i = 0)
    (hhi_M : ostDigit a n_hi M = a)
    (hhi_M2 : ostDigit a n_hi (M + 2) ≤ a - 1) :
    ostSum a (n_lo + n_hi) = ostSum a n_lo + ostSum a n_hi - a := by
  obtain ⟨N_hi, hNhi_zero, _⟩ := (ostDigit_spec ha n_hi).2
  set N := max (M + 3) N_hi
  have hlo_N : ∀ i ≥ N, ostDigit a n_lo i = 0 := fun i hi => hlo_hi i (by omega)
  have hhi_N : ∀ i ≥ N, ostDigit a n_hi i = 0 := fun i hi => hNhi_zero i (le_trans (le_max_right _ _) hi)
  -- Key consequence of admissibility: ε_{M+1}(n_hi) ≤ a - 1 (and = 0 if a = 1)!
  have hhi_M1 : ostDigit a n_hi (M + 1) ≤ a - 1 := by
    have hadm := (ostDigit_admissible ha n_hi).2
    by_cases h1 : a = 1
    · subst h1; simp only [↓reduceIte] at hadm
      have := hadm.2 M (by simpa using hhi_M); omega
    · simp only [h1, ↓reduceIte] at hadm
      have hle := hadm.2.1 (M + 1)
      by_contra hgt
      have heq : ostDigit a n_hi (M + 1) = a := by omega
      have := hadm.2.2 M heq; omega
  -- Construct the exact merged digit sequence d'
  let d' : ℕ → ℕ := fun i =>
    if i = M - 1 then 0
    else if i = M then 0
    else if i = M + 1 then ostDigit a n_hi (M + 1) + 1
    else ostDigit a n_lo i + ostDigit a n_hi i
  have hd'_N : ∀ i ≥ N, d' i = 0 := by
    intro i hi; dsimp [d']
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hlo_N i hi, hhi_N i hi]
  have hd'_adm : IsOstrowskiAdmissible a d' := by
    refine ⟨⟨N, hd'_N⟩, ?_⟩
    have ha1 := (ostDigit_admissible ha n_lo).2
    have ha2 := (ostDigit_admissible ha n_hi).2
    by_cases h1 : a = 1
    · subst h1; simp only [↓reduceIte] at ha1 ha2 ⊢
      have hM1_0 : ostDigit 1 n_hi (M + 1) = 0 := by omega
      have hM2_0 : ostDigit 1 n_hi (M + 2) = 0 := by omega
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · dsimp [d']; split_ifs
        · omega
        · omega
        · omega
        · by_cases him : i < M
          · rw [hhi_lo i him, add_zero]; exact ha1.1 i
          · rw [hlo_hi i (by omega), zero_add]; exact ha2.1 i
      · dsimp [d'] at hi ⊢
        by_cases h1' : i = M - 1
        · rw [if_pos h1'] at hi; omega
        · by_cases h2' : i = M
          · rw [if_neg h1', if_pos h2'] at hi; omega
          · by_cases h3' : i = M + 1
            · subst h3'
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  hlo_hi (M + 2) (by omega), hM2_0]
            · rw [if_neg h1', if_neg h2', if_neg h3'] at hi
              by_cases him : i < M - 1
              · rw [hhi_lo i (by omega), add_zero] at hi
                by_cases hi1 : i + 1 = M - 1
                · rw [if_pos hi1]
                · rw [if_neg hi1, if_neg (by omega), if_neg (by omega),
                      hhi_lo (i + 1) (by omega), add_zero]
                  exact ha1.2 i hi
              · have higt : M + 1 < i := by omega
                rw [hlo_hi i (by omega), zero_add] at hi
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                    hlo_hi (i + 1) (by omega), zero_add]
                exact ha2.2 i hi
    · simp only [h1, ↓reduceIte] at ha1 ha2 ⊢
      refine ⟨?_, fun i => ?_, fun i hi => ?_⟩
      · dsimp [d']; split_ifs with h0 h0'
        · omega
        · omega
        · rw [hhi_lo 0 (by omega), add_zero]; exact ha1.1
      · dsimp [d']; split_ifs
        · omega
        · omega
        · omega
        · by_cases him : i < M
          · rw [hhi_lo i him, add_zero]; exact ha1.2.1 i
          · rw [hlo_hi i (by omega), zero_add]; exact ha2.2.1 i
      · dsimp [d'] at hi ⊢
        by_cases hi1_1 : i + 1 = M - 1
        · rw [if_pos hi1_1] at hi; omega
        · by_cases hi1_2 : i + 1 = M
          · rw [if_neg hi1_1, if_pos hi1_2] at hi; omega
          · by_cases hi1_3 : i + 1 = M + 1
            · have hiM : i = M := by omega
              rw [if_neg (by omega), if_pos hiM]
            · rw [if_neg hi1_1, if_neg hi1_2, if_neg hi1_3] at hi
              by_cases him : i + 1 < M - 1
              · rw [hhi_lo (i + 1) (by omega), add_zero] at hi
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                    hhi_lo i (by omega), add_zero]
                exact ha1.2.2 i hi
              · have higt : M + 1 < i + 1 := by omega
                by_cases hi2 : i + 1 = M + 2
                · rw [hi2, hlo_hi (M + 2) (by omega), zero_add] at hi; omega
                · rw [hlo_hi (i + 1) (by omega), zero_add] at hi
                  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      hlo_hi i (by omega), zero_add]
                  exact ha2.2.2 i hi
  -- Show ∑_{i < N} d' i * q_i = n_lo + n_hi using q_{M-1} + a q_M = q_{M+1}!
  have hsum_d' : ∑ i ∈ range N, d' i * ostQ a i = n_lo + n_hi := by
    have hsum_lo : ∑ i ∈ range N, ostDigit a n_lo i * ostQ a i = n_lo := by
      calc ∑ i ∈ range N, ostDigit a n_lo i * ostQ a i
          = ∑ i ∈ ostSupp a n_lo, ostDigit a n_lo i * ostQ a i := by
            symm; refine Finset.sum_subset ?_ ?_
            · intro i hi; rw [mem_ostSupp_iff ha] at hi; rw [mem_range]
              by_contra hge; exact hi (hlo_N i (by omega))
            · intro i _ hnot; rw [mem_ostSupp_iff ha, not_not] at hnot; rw [hnot, zero_mul]
        _ = n_lo := ostSum_eval ha n_lo
    have hsum_hi : ∑ i ∈ range N, ostDigit a n_hi i * ostQ a i = n_hi := by
      calc ∑ i ∈ range N, ostDigit a n_hi i * ostQ a i
          = ∑ i ∈ ostSupp a n_hi, ostDigit a n_hi i * ostQ a i := by
            symm; refine Finset.sum_subset ?_ ?_
            · intro i hi; rw [mem_ostSupp_iff ha] at hi; rw [mem_range]
              by_contra hge; exact hi (hhi_N i (by omega))
            · intro i _ hnot; rw [mem_ostSupp_iff ha, not_not] at hnot; rw [hnot, zero_mul]
        _ = n_hi := ostSum_eval ha n_hi
    have hmerge_q : ostQ a (M - 1) + a * ostQ a M = ostQ a (M + 1) := by
      have hM_eq : M = (M - 1) + 1 := by omega
      have hM1_eq : M + 1 = (M - 1) + 2 := by omega
      rw [hM1_eq, ostQ_succ_succ, ← hM_eq]; ring
    have hdiff : ((∑ i ∈ range N, d' i * ostQ a i : ℕ) : ℤ) -
        ((∑ i ∈ range N, (ostDigit a n_lo i + ostDigit a n_hi i) * ostQ a i : ℕ) : ℤ) = 0 := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      have hterms : ∀ i ∈ range N,
          ((d' i : ℤ) * (ostQ a i : ℤ) - ((ostDigit a n_lo i : ℤ) + (ostDigit a n_hi i : ℤ)) * (ostQ a i : ℤ)) =
          if i = M - 1 then -(ostQ a (M - 1) : ℤ)
          else if i = M then -(a : ℤ) * (ostQ a M : ℤ)
          else if i = M + 1 then (ostQ a (M + 1) : ℤ)
          else 0 := by
        intro i _
        dsimp [d']
        split_ifs with h1' h2' h3'
        · rw [h1', hlo_top, hhi_lo (M - 1) (by omega)]; push_cast; ring
        · rw [h2', hlo_hi M (by omega), hhi_M]; push_cast; ring
        · rw [h3', hlo_hi (M + 1) (by omega)]; push_cast; ring
        · push_cast; ring
      rw [Finset.sum_congr rfl hterms]
      have hsplit3 : ∀ (f : ℕ → ℤ),
          (∀ i, i ≠ M - 1 → i ≠ M → i ≠ M + 1 → f i = 0) →
          ∑ i ∈ range N, f i = f (M - 1) + f M + f (M + 1) := by
        intro f hf
        have h1m : M - 1 ∈ range N := mem_range.mpr (by omega)
        have h2m : M ∈ (range N).erase (M - 1) := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
        have h3m : M + 1 ∈ ((range N).erase (M - 1)).erase M :=
          mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩⟩
        rw [← Finset.add_sum_erase _ _ h1m, ← Finset.add_sum_erase _ _ h2m,
            ← Finset.add_sum_erase _ _ h3m]
        have h0 : ∑ i ∈ (((range N).erase (M - 1)).erase M).erase (M + 1), f i = 0 :=
          Finset.sum_eq_zero fun i hi => by
            simp only [mem_erase] at hi
            exact hf i hi.2.2.1 hi.2.1 hi.1
        rw [h0]; ring
      rw [hsplit3]
      · simp only [↓reduceIte, show ¬(M = M - 1) by omega, show ¬(M + 1 = M - 1) by omega,
          show ¬(M + 1 = M) by omega]
        have hmqZ : (ostQ a (M - 1) : ℤ) + (a : ℤ) * (ostQ a M : ℤ) = (ostQ a (M + 1) : ℤ) := by
          exact_mod_cast hmerge_q
        linarith
      · intro i h1' h2' h3'; simp [h1', h2', h3']
    have htot : ∑ i ∈ range N, (ostDigit a n_lo i + ostDigit a n_hi i) * ostQ a i = n_lo + n_hi := by
      simp_rw [add_mul, Finset.sum_add_distrib, hsum_lo, hsum_hi]
    rw [htot] at hdiff; omega
  have hdig := ostDigit_eq_of_admissible ha hd'_adm hd'_N hsum_d'
  rw [ostSum_eq_sum_range ha (N := N) (fun i hi => by rw [hdig]; exact hd'_N i hi),
      ostSum_eq_sum_range ha hlo_N, ostSum_eq_sum_range ha hhi_N]
  simp_rw [hdig]
  -- Now compare ∑ d' i vs ∑ ostDigit n_lo i + ∑ ostDigit n_hi i:
  have hdiff_s : ((∑ i ∈ range N, d' i : ℕ) : ℤ) -
      (((∑ i ∈ range N, ostDigit a n_lo i : ℕ) : ℤ) + ((∑ i ∈ range N, ostDigit a n_hi i : ℕ) : ℤ)) = -(a : ℤ) := by
    push_cast
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have hterms : ∀ i ∈ range N,
        ((d' i : ℤ) - ((ostDigit a n_lo i : ℤ) + (ostDigit a n_hi i : ℤ))) =
        if i = M - 1 then -1
        else if i = M then -(a : ℤ)
        else if i = M + 1 then 1
        else 0 := by
      intro i _; dsimp [d']
      split_ifs with h1' h2' h3'
      · rw [h1', hlo_top, hhi_lo (M - 1) (by omega)]; ring
      · rw [h2', hlo_hi M (by omega), hhi_M]; ring
      · rw [h3', hlo_hi (M + 1) (by omega)]; push_cast; ring
      · push_cast; ring
    rw [Finset.sum_congr rfl hterms]
    have h1m : M - 1 ∈ range N := mem_range.mpr (by omega)
    have h2m : M ∈ (range N).erase (M - 1) := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
    have h3m : M + 1 ∈ ((range N).erase (M - 1)).erase M :=
      mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩⟩
    rw [← Finset.add_sum_erase _ _ h1m, ← Finset.add_sum_erase _ _ h2m,
        ← Finset.add_sum_erase _ _ h3m]
    have h0 : ∑ i ∈ (((range N).erase (M - 1)).erase M).erase (M + 1),
        (if i = M - 1 then (-1 : ℤ) else if i = M then -(a : ℤ) else if i = M + 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp only [mem_erase] at hi
        simp [hi.2.2.1, hi.2.1, hi.1]
    rw [h0]
    simp only [↓reduceIte, show ¬(M = M - 1) by omega, show ¬(M + 1 = M - 1) by omega,
      show ¬(M + 1 = M) by omega]
    ring
  omega

/-! ## 3. Galois-Conjugate Carry Bound, Exact Monotone Spans, and Bottom-Digit Forcing (`lem:ostrowski_spans`) -/

/-- Galois-conjugate evaluation `G_a(n) := ∑_{i ∈ supp(n)} ε_i(n) (-β)^{-(i + σ_a)}`. -/
noncomputable def ostGalois (a n : ℕ) : ℝ :=
  ∑ i ∈ ostSupp a n, (ostDigit a n i : ℝ) * (-(beta a)) ^ (-( (i + sigma a : ℕ) : ℤ ))

/-- `n * β + G_a(n)` is an integer (namely `∑ ε_i q_{i+1}`). -/
lemma ostGalois_int_shift {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    ∃ K : ℤ, (n : ℝ) * beta a + ostGalois a n = (K : ℝ) := by
  refine ⟨∑ i ∈ ostSupp a n, (ostDigit a n i : ℤ) * (ostQ a (i + 1) : ℤ), ?_⟩
  unfold ostGalois
  have hn : (n : ℝ) = ∑ i ∈ ostSupp a n, (ostDigit a n i : ℝ) * (ostQ a i : ℝ) := by
    have := ostSum_eval ha n; exact_mod_cast this.symm
  rw [hn, Finset.sum_mul, ← Finset.sum_add_distrib, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hgid := eq_galois_id ha i
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]; nlinarith

lemma beta_inv_sq_lt_half {a : ℕ} (ha : 1 ≤ a) : (beta a) ^ (-2 : ℤ) < 1 / 2 := by
  have hbpos : 0 < beta a := beta_pos ha
  have hb1 : 1 < beta a := beta_gt_one ha
  rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, inv_lt_iff_one_lt_mul₀ (pow_pos hbpos 2)]
  have hsq := beta_sq (a := a)
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hmul : (1 : ℝ) < (a : ℝ) * beta a := by nlinarith
  linarith

lemma neg_zpow_two_mul (x : ℝ) (k : ℤ) : (-x) ^ (2 * k) = x ^ (2 * k) := by
  rw [zpow_mul, zpow_mul, show (-x) ^ (2 : ℤ) = x ^ (2 : ℤ) by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast, neg_sq]]

lemma neg_zpow_two_mul_add_one {x : ℝ} (hx : x ≠ 0) (k : ℤ) : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
  rw [zpow_add₀ (neg_ne_zero.mpr hx), zpow_add₀ hx, zpow_one, zpow_one, neg_zpow_two_mul]; ring

/-- Geometric series upper bound for a single parity of Ostrowski digits:
`∑_{t < T} a * β^{-(k + 2t)} < β^{-(k - 1)}`. -/
lemma ost_geom_parity_lt {a : ℕ} (ha : 1 ≤ a) (k : ℤ) (T : ℕ) :
    ∑ t ∈ range T, (a : ℝ) * (beta a) ^ (-(k + 2 * (t : ℤ))) < (beta a) ^ (-(k - 1)) := by
  have hbpos : 0 < beta a := beta_pos ha
  have hbne : beta a ≠ 0 := hbpos.ne'
  have hr_pos : 0 < (beta a)⁻¹ ^ 2 := by positivity
  have hr_lt1 : (beta a)⁻¹ ^ 2 < 1 := by
    have h1 : (beta a)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (beta_gt_one ha)
    nlinarith [inv_pos.mpr hbpos]
  have hterm : ∀ t : ℕ, (a : ℝ) * (beta a) ^ (-(k + 2 * (t : ℤ))) =
      ((a : ℝ) * (beta a) ^ (-k)) * ((beta a)⁻¹ ^ 2) ^ t := by
    intro t
    rw [show -(k + 2 * (t : ℤ)) = -k + -((2 * t : ℕ) : ℤ) by push_cast; omega, zpow_add₀ hbne,
        zpow_neg (beta a) ((2 * t : ℕ) : ℤ), zpow_natCast, ← inv_pow, ← pow_mul, mul_comm 2 t, pow_mul]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, geom_sum_eq (ne_of_lt hr_lt1), ← neg_div_neg_eq, neg_sub, neg_sub]
  have hlt : (1 - ((beta a)⁻¹ ^ 2) ^ T) / (1 - (beta a)⁻¹ ^ 2) < 1 / (1 - (beta a)⁻¹ ^ 2) := by
    apply div_lt_div_of_pos_right _ (by linarith)
    have : 0 < ((beta a)⁻¹ ^ 2) ^ T := pow_pos hr_pos T
    linarith
  have hcoef : (a : ℝ) * (beta a) ^ (-k) * (1 / (1 - (beta a)⁻¹ ^ 2)) = (beta a) ^ (-(k - 1)) := by
    rw [one_sub_beta_inv_sq ha]
    have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    have hexp : -(k - 1) = -k + 1 := by omega
    rw [hexp, zpow_add₀ hbne, zpow_one]
    field_simp [ha_ne, hbne]
  rw [← hcoef]
  have hpos_c : 0 < (a : ℝ) * (beta a) ^ (-k) := mul_pos (by exact_mod_cast (by omega : 0 < a)) (zpow_pos hbpos _)
  exact mul_lt_mul_of_pos_left hlt hpos_c

/-- Upper bound on the magnitude of a tail of `ostGalois`: if `n` is supported on `[M, ∞)`, then
`|ostGalois a n| < β^{-(M + σ_a - 1)}`. -/
lemma abs_ostGalois_lt {a : ℕ} (ha : 1 ≤ a) {n M : ℕ} (hM : ∀ i < M, ostDigit a n i = 0) :
    |ostGalois a n| < (beta a) ^ (-((M + sigma a : ℕ) : ℤ) + 1) := by
  have hbpos : 0 < beta a := beta_pos ha
  have hbne : beta a ≠ 0 := hbpos.ne'
  obtain ⟨N, hN_zero, _⟩ := (ostDigit_spec ha n).2
  set T := N + 1
  -- Split ostGalois into even and odd offsets from M!
  have hrewrite : ostGalois a n =
      ((-1 : ℝ) ^ (M + sigma a)) *
        ((∑ t ∈ range T, (ostDigit a n (M + 2 * t) : ℝ) * (beta a) ^ (-(((M + sigma a : ℕ) : ℤ) + 2 * (t : ℤ)))) -
         (∑ t ∈ range T, (ostDigit a n (M + 2 * t + 1) : ℝ) * (beta a) ^ (-(((M + sigma a + 1 : ℕ) : ℤ) + 2 * (t : ℤ))))) := by
    unfold ostGalois
    have hsub : ostSupp a n ⊆ Ico M (M + 2 * T) := by
      intro i hi; rw [mem_ostSupp_iff ha] at hi; rw [mem_Ico]
      refine ⟨by by_contra hlt; exact hi (hM i (by omega)), ?_⟩
      by_contra hge; exact hi (hN_zero i (by omega))
    have hsum_Ico : ∑ i ∈ ostSupp a n, (ostDigit a n i : ℝ) * (-(beta a)) ^ (-((i + sigma a : ℕ) : ℤ)) =
        ∑ i ∈ Ico M (M + 2 * T), (ostDigit a n i : ℝ) * (-(beta a)) ^ (-((i + sigma a : ℕ) : ℤ)) := by
      refine Finset.sum_subset hsub fun i _ hnot => ?_
      rw [mem_ostSupp_iff ha, not_not] at hnot; rw [hnot]; simp
    rw [hsum_Ico]
    -- Reindex Ico M (M + 2*T) as j ∈ range (2*T) with i = M + j, then split into even/odd j
    have hshift : ∑ i ∈ Ico M (M + 2 * T), (ostDigit a n i : ℝ) * (-(beta a)) ^ (-((i + sigma a : ℕ) : ℤ)) =
        ∑ j ∈ range (2 * T), (ostDigit a n (M + j) : ℝ) * (-(beta a)) ^ (-((M + j + sigma a : ℕ) : ℤ)) := by
      rw [Finset.sum_Ico_eq_sum_range]; simp [add_tsub_cancel_left]
    rw [hshift]
    have hpair : ∀ (f : ℕ → ℝ) (K : ℕ), ∑ j ∈ range (2 * K), f j =
        (∑ t ∈ range K, f (2 * t)) + (∑ t ∈ range K, f (2 * t + 1)) := by
      intro f K; induction K with
      | zero => simp
      | succ K ih =>
        rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            ih, Finset.sum_range_succ, Finset.sum_range_succ]; ring
    rw [hpair]
    have hsign : ∀ k : ℕ, (-(beta a)) ^ (-(k : ℤ)) = (-1 : ℝ) ^ k * (beta a) ^ (-(k : ℤ)) := by
      intro k
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, neg_eq_neg_one_mul, mul_pow, mul_inv]
      have h1 : ((-1 : ℝ) ^ k)⁻¹ = (-1 : ℝ) ^ k := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [← two_mul, pow_mul]; norm_num
        · rw [pow_add, pow_mul]; norm_num
      rw [h1]
    have heven : ∑ t ∈ range T, (ostDigit a n (M + 2 * t) : ℝ) * (-(beta a)) ^ (-((M + 2 * t + sigma a : ℕ) : ℤ)) =
        (-1 : ℝ) ^ (M + sigma a) *
          ∑ t ∈ range T, (ostDigit a n (M + 2 * t) : ℝ) * (beta a) ^ (-(((M + sigma a : ℕ) : ℤ) + 2 * (t : ℤ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hsign]
      have hp : (-1 : ℝ) ^ (M + 2 * t + sigma a) = (-1 : ℝ) ^ (M + sigma a) := by
        rw [show M + 2 * t + sigma a = (M + sigma a) + 2 * t by omega, pow_add, pow_mul]; norm_num
      rw [hp]
      have he : -((M + 2 * t + sigma a : ℕ) : ℤ) = -(((M + sigma a : ℕ) : ℤ) + 2 * (t : ℤ)) := by push_cast; omega
      rw [he]; ring
    have hodd : ∑ t ∈ range T, (ostDigit a n (M + (2 * t + 1)) : ℝ) * (-(beta a)) ^ (-((M + (2 * t + 1) + sigma a : ℕ) : ℤ)) =
        -((-1 : ℝ) ^ (M + sigma a) *
          ∑ t ∈ range T, (ostDigit a n (M + 2 * t + 1) : ℝ) * (beta a) ^ (-(((M + sigma a + 1 : ℕ) : ℤ) + 2 * (t : ℤ)))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hsign]
      have hp : (-1 : ℝ) ^ (M + (2 * t + 1) + sigma a) = -((-1 : ℝ) ^ (M + sigma a)) := by
        rw [show M + (2 * t + 1) + sigma a = (M + sigma a) + 2 * t + 1 by omega, pow_add, pow_add, pow_mul]; norm_num
      rw [hp]
      have he : -((M + (2 * t + 1) + sigma a : ℕ) : ℤ) = -(((M + sigma a + 1 : ℕ) : ℤ) + 2 * (t : ℤ)) := by push_cast; omega
      rw [he, show M + (2 * t + 1) = M + 2 * t + 1 by omega]; ring
    rw [heven, hodd]; ring
  rw [hrewrite, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  set E := ∑ t ∈ range T, (ostDigit a n (M + 2 * t) : ℝ) * (beta a) ^ (-(((M + sigma a : ℕ) : ℤ) + 2 * (t : ℤ)))
  set O := ∑ t ∈ range T, (ostDigit a n (M + 2 * t + 1) : ℝ) * (beta a) ^ (-(((M + sigma a + 1 : ℕ) : ℤ) + 2 * (t : ℤ)))
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hbpos.le _)
  have hO_nn : 0 ≤ O := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hbpos.le _)
  have hdig_le : ∀ i, ostDigit a n i ≤ a := fun i => by
    have hadm := (ostDigit_admissible ha n).2
    by_cases h1 : a = 1
    · subst h1; simp only [↓reduceIte] at hadm; exact hadm.1 i
    · simp only [h1, ↓reduceIte] at hadm; exact hadm.2.1 i
  have hE_lt : E < (beta a) ^ (-((M + sigma a : ℕ) : ℤ) + 1) := by
    calc E ≤ ∑ t ∈ range T, (a : ℝ) * (beta a) ^ (-(((M + sigma a : ℕ) : ℤ) + 2 * (t : ℤ))) :=
            Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hdig_le _) (zpow_nonneg hbpos.le _)
      _ < (beta a) ^ (-(((M + sigma a : ℕ) : ℤ) - 1)) := ost_geom_parity_lt ha ((M + sigma a : ℕ) : ℤ) T
      _ = (beta a) ^ (-((M + sigma a : ℕ) : ℤ) + 1) := by congr 1; omega
  have hO_lt : O < (beta a) ^ (-((M + sigma a : ℕ) : ℤ) + 1) := by
    calc O ≤ ∑ t ∈ range T, (a : ℝ) * (beta a) ^ (-(((M + sigma a + 1 : ℕ) : ℤ) + 2 * (t : ℤ))) :=
            Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hdig_le _) (zpow_nonneg hbpos.le _)
      _ < (beta a) ^ (-(((M + sigma a + 1 : ℕ) : ℤ) - 1)) := ost_geom_parity_lt ha ((M + sigma a + 1 : ℕ) : ℤ) T
      _ ≤ (beta a) ^ (-((M + sigma a : ℕ) : ℤ) + 1) := by
            exact zpow_le_zpow_right₀ (beta_gt_one ha).le (by omega)
  rw [abs_lt]; constructor <;> linarith

/-- Lower bound on `|ostGalois a n|` and distance to nearest integer `|ostGalois a n - k|` for `n > 0`:
setting `m₀ = ostMinSupp a n`, we have `β^{-(m₀ + σ_a + 1)} < |ostGalois a n| < 1 - β^{-(m₀ + σ_a + 1)}`,
so `|n * β - round (n * β)| > β^{-(m₀ + σ_a + 1)}`. -/
lemma ostGalois_dist_bounds {a : ℕ} (ha : 1 ≤ a) {n : ℕ} (hn : 0 < n) :
    let m₀ := ostMinSupp a n ha hn
    (beta a) ^ (-((m₀ + sigma a + 1 : ℕ) : ℤ)) < |ostGalois a n| ∧
    |ostGalois a n| < 1 - (beta a) ^ (-((m₀ + sigma a + 1 : ℕ) : ℤ)) := by
  intro m₀
  have hbpos : 0 < beta a := beta_pos ha
  have hbne : beta a ≠ 0 := hbpos.ne'
  have hb1 : 1 < beta a := beta_gt_one ha
  obtain ⟨N, hN_zero, _⟩ := (ostDigit_spec ha n).2
  set T := N + 1
  -- Same parity split starting at m₀
  have hM : ∀ i < m₀, ostDigit a n i = 0 := fun i hi => ostDigit_lt_minSupp ha hn hi
  have hrewrite : ostGalois a n =
      ((-1 : ℝ) ^ (m₀ + sigma a)) *
        ((∑ t ∈ range T, (ostDigit a n (m₀ + 2 * t) : ℝ) * (beta a) ^ (-(((m₀ + sigma a : ℕ) : ℤ) + 2 * (t : ℤ)))) -
         (∑ t ∈ range T, (ostDigit a n (m₀ + 2 * t + 1) : ℝ) * (beta a) ^ (-(((m₀ + sigma a + 1 : ℕ) : ℤ) + 2 * (t : ℤ))))) := by
    unfold ostGalois
    have hsub : ostSupp a n ⊆ Ico m₀ (m₀ + 2 * T) := by
      intro i hi; rw [mem_ostSupp_iff ha] at hi; rw [mem_Ico]
      refine ⟨by by_contra hlt; exact hi (hM i (by omega)), ?_⟩
      by_contra hge; exact hi (hN_zero i (by omega))
    have hsum_Ico : ∑ i ∈ ostSupp a n, (ostDigit a n i : ℝ) * (-(beta a)) ^ (-((i + sigma a : ℕ) : ℤ)) =
        ∑ i ∈ Ico m₀ (m₀ + 2 * T), (ostDigit a n i : ℝ) * (-(beta a)) ^ (-((i + sigma a : ℕ) : ℤ)) := by
      refine Finset.sum_subset hsub fun i _ hnot => ?_
      rw [mem_ostSupp_iff ha, not_not] at hnot; rw [hnot]; simp
    rw [hsum_Ico]
    have hshift : ∑ i ∈ Ico m₀ (m₀ + 2 * T), (ostDigit a n i : ℝ) * (-(beta a)) ^ (-((i + sigma a : ℕ) : ℤ)) =
        ∑ j ∈ range (2 * T), (ostDigit a n (m₀ + j) : ℝ) * (-(beta a)) ^ (-((m₀ + j + sigma a : ℕ) : ℤ)) := by
      rw [Finset.sum_Ico_eq_sum_range]; simp [add_tsub_cancel_left]
    rw [hshift]
    have hpair : ∀ (f : ℕ → ℝ) (K : ℕ), ∑ j ∈ range (2 * K), f j =
        (∑ t ∈ range K, f (2 * t)) + (∑ t ∈ range K, f (2 * t + 1)) := by
      intro f K; induction K with
      | zero => simp
      | succ K ih =>
        rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            ih, Finset.sum_range_succ, Finset.sum_range_succ]; ring
    rw [hpair]
    have hsign : ∀ k : ℕ, (-(beta a)) ^ (-(k : ℤ)) = (-1 : ℝ) ^ k * (beta a) ^ (-(k : ℤ)) := by
      intro k
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, neg_eq_neg_one_mul, mul_pow, mul_inv]
      have h1 : ((-1 : ℝ) ^ k)⁻¹ = (-1 : ℝ) ^ k := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [← two_mul, pow_mul]; norm_num
        · rw [pow_add, pow_mul]; norm_num
      rw [h1]
    have heven : ∑ t ∈ range T, (ostDigit a n (m₀ + 2 * t) : ℝ) * (-(beta a)) ^ (-((m₀ + 2 * t + sigma a : ℕ) : ℤ)) =
        (-1 : ℝ) ^ (m₀ + sigma a) *
          ∑ t ∈ range T, (ostDigit a n (m₀ + 2 * t) : ℝ) * (beta a) ^ (-(((m₀ + sigma a : ℕ) : ℤ) + 2 * (t : ℤ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hsign]
      have hp : (-1 : ℝ) ^ (m₀ + 2 * t + sigma a) = (-1 : ℝ) ^ (m₀ + sigma a) := by
        rw [show m₀ + 2 * t + sigma a = (m₀ + sigma a) + 2 * t by omega, pow_add, pow_mul]; norm_num
      rw [hp]
      have he : -((m₀ + 2 * t + sigma a : ℕ) : ℤ) = -(((m₀ + sigma a : ℕ) : ℤ) + 2 * (t : ℤ)) := by push_cast; omega
      rw [he]; ring
    have hodd : ∑ t ∈ range T, (ostDigit a n (m₀ + (2 * t + 1)) : ℝ) * (-(beta a)) ^ (-((m₀ + (2 * t + 1) + sigma a : ℕ) : ℤ)) =
        -((-1 : ℝ) ^ (m₀ + sigma a) *
          ∑ t ∈ range T, (ostDigit a n (m₀ + 2 * t + 1) : ℝ) * (beta a) ^ (-(((m₀ + sigma a + 1 : ℕ) : ℤ) + 2 * (t : ℤ)))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hsign]
      have hp : (-1 : ℝ) ^ (m₀ + (2 * t + 1) + sigma a) = -((-1 : ℝ) ^ (m₀ + sigma a)) := by
        rw [show m₀ + (2 * t + 1) + sigma a = (m₀ + sigma a) + 2 * t + 1 by omega, pow_add, pow_add, pow_mul]; norm_num
      rw [hp]
      have he : -((m₀ + (2 * t + 1) + sigma a : ℕ) : ℤ) = -(((m₀ + sigma a + 1 : ℕ) : ℤ) + 2 * (t : ℤ)) := by push_cast; omega
      rw [he, show m₀ + (2 * t + 1) = m₀ + 2 * t + 1 by omega]; ring
    rw [heven, hodd]; ring
  rw [hrewrite, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  set E := ∑ t ∈ range T, (ostDigit a n (m₀ + 2 * t) : ℝ) * (beta a) ^ (-(((m₀ + sigma a : ℕ) : ℤ) + 2 * (t : ℤ)))
  set O := ∑ t ∈ range T, (ostDigit a n (m₀ + 2 * t + 1) : ℝ) * (beta a) ^ (-(((m₀ + sigma a + 1 : ℕ) : ℤ) + 2 * (t : ℤ)))
  have hT_pos : 0 < T := Nat.succ_pos N
  have hd0_pos : 1 ≤ ostDigit a n m₀ := ostDigit_minSupp_pos ha hn
  have hdig_le : ∀ i, ostDigit a n i ≤ a := fun i => by
    have hadm := (ostDigit_admissible ha n).2
    by_cases h1 : a = 1
    · subst h1; simp only [↓reduceIte] at hadm; exact hadm.1 i
    · simp only [h1, ↓reduceIte] at hadm; exact hadm.2.1 i
  -- Key: ε_{m₀ + 1}(n) ≤ a - 1 because ε_{m₀}(n) ≥ 1!
  have hd1_le : ostDigit a n (m₀ + 1) ≤ a - 1 := by
    have hadm := (ostDigit_admissible ha n).2
    by_cases h1 : a = 1
    · subst h1; simp only [↓reduceIte] at hadm
      have hd0_1 : ostDigit 1 n m₀ = 1 := by have := hadm.1 m₀; omega
      have := hadm.2 m₀ hd0_1; omega
    · simp only [h1, ↓reduceIte] at hadm
      have hle := hadm.2.1 (m₀ + 1)
      by_contra hgt
      have heq : ostDigit a n (m₀ + 1) = a := by omega
      have := hadm.2.2 m₀ heq; omega
  have hE_ge : (beta a) ^ (-((m₀ + sigma a : ℕ) : ℤ)) ≤ E := by
    have h0 : (ostDigit a n m₀ : ℝ) * (beta a) ^ (-((m₀ + sigma a : ℕ) : ℤ)) ≤ E := by
      have h := Finset.single_le_sum (f := fun t => (ostDigit a n (m₀ + 2 * t) : ℝ) *
        (beta a) ^ (-(((m₀ + sigma a : ℕ) : ℤ) + 2 * (t : ℤ))))
        (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hbpos.le _)) (mem_range.mpr hT_pos)
      simpa [E] using h
    calc (beta a) ^ (-((m₀ + sigma a : ℕ) : ℤ))
        = 1 * (beta a) ^ (-((m₀ + sigma a : ℕ) : ℤ)) := (one_mul _).symm
      _ ≤ (ostDigit a n m₀ : ℝ) * (beta a) ^ (-((m₀ + sigma a : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hd0_pos) (zpow_nonneg hbpos.le _)
      _ ≤ E := h0
  have hO_lt : O < (beta a) ^ (-((m₀ + sigma a : ℕ) : ℤ)) - (beta a) ^ (-((m₀ + sigma a + 1 : ℕ) : ℤ)) := by
    have hO_split : O = (ostDigit a n (m₀ + 1) : ℝ) * (beta a) ^ (-((m₀ + sigma a + 1 : ℕ) : ℤ)) +
        ∑ t ∈ range (T - 1), (ostDigit a n (m₀ + 2 * (t + 1) + 1) : ℝ) *
          (beta a) ^ (-(((m₀ + sigma a + 3 : ℕ) : ℤ) + 2 * (t : ℤ))) := by
      have hT_eq : T = (T - 1) + 1 := by omega
      conv_lhs => dsimp [O]; rw [hT_eq, Finset.sum_range_succ']
      simp only [mul_zero, add_zero, Nat.cast_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 2; push_cast; omega
    have htail_lt : ∑ t ∈ range (T - 1), (ostDigit a n (m₀ + 2 * (t + 1) + 1) : ℝ) *
          (beta a) ^ (-(((m₀ + sigma a + 3 : ℕ) : ℤ) + 2 * (t : ℤ))) <
        (beta a) ^ (-((m₀ + sigma a + 2 : ℕ) : ℤ)) := by
      calc _ ≤ ∑ t ∈ range (T - 1), (a : ℝ) * (beta a) ^ (-(((m₀ + sigma a + 3 : ℕ) : ℤ) + 2 * (t : ℤ))) :=
              Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hdig_le _) (zpow_nonneg hbpos.le _)
        _ < (beta a) ^ (-(((m₀ + sigma a + 3 : ℕ) : ℤ) - 1)) := ost_geom_parity_lt ha ((m₀ + sigma a + 3 : ℕ) : ℤ) (T - 1)
        _ = (beta a) ^ (-((m₀ + sigma a + 2 : ℕ) : ℤ)) := by congr 1; omega
    have hfirst_le : (ostDigit a n (m₀ + 1) : ℝ) * (beta a) ^ (-((m₀ + sigma a + 1 : ℕ) : ℤ)) ≤
        ((a : ℝ) - 1) * (beta a) ^ (-((m₀ + sigma a + 1 : ℕ) : ℤ)) := by
      have hle : (ostDigit a n (m₀ + 1) : ℝ) ≤ (a : ℝ) - 1 := by
        have h1 : (ostDigit a n (m₀ + 1) : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast hd1_le
        rwa [Nat.cast_sub ha, Nat.cast_one] at h1
      exact mul_le_mul_of_nonneg_right hle (zpow_nonneg hbpos.le _)
    have halg : ((a : ℝ) - 1) * (beta a) ^ (-((m₀ + sigma a + 1 : ℕ) : ℤ)) +
        (beta a) ^ (-((m₀ + sigma a + 2 : ℕ) : ℤ)) =
        (beta a) ^ (-((m₀ + sigma a : ℕ) : ℤ)) - (beta a) ^ (-((m₀ + sigma a + 1 : ℕ) : ℤ)) := by
      have he1 : -((m₀ + sigma a + 1 : ℕ) : ℤ) = -((m₀ + sigma a + 2 : ℕ) : ℤ) + 1 := by omega
      have he0 : -((m₀ + sigma a : ℕ) : ℤ) = -((m₀ + sigma a + 2 : ℕ) : ℤ) + 2 := by omega
      rw [he1, he0, zpow_add₀ hbne, zpow_add₀ hbne, zpow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
          beta_sq (a := a)]
      ring
    linarith
  have hEO_pos : (beta a) ^ (-((m₀ + sigma a + 1 : ℕ) : ℤ)) < E - O := by linarith
  have hEO_nn : 0 ≤ E - O := le_trans (zpow_nonneg hbpos.le _) hEO_pos.le
  rw [abs_of_nonneg hEO_nn]
  refine ⟨hEO_pos, ?_⟩
  have hO_nn : 0 ≤ O := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hbpos.le _)
  have hE_upper : E < 1 - (beta a) ^ (-((m₀ + sigma a + 1 : ℕ) : ℤ)) := by
    by_cases hm0 : m₀ = 0
    · rw [hm0]
      by_cases h1 : a = 1
      · subst h1
        have hE_lt : E < (beta 1) ^ (-1 : ℤ) := by
          calc E ≤ ∑ t ∈ range T, (1 : ℝ) * (beta 1) ^ (-(((0 + sigma 1 : ℕ) : ℤ) + 2 * (t : ℤ))) :=
                  Finset.sum_le_sum fun t _ => by rw [hm0]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdig_le _) (zpow_nonneg hbpos.le _)
            _ < (beta 1) ^ (-(((0 + sigma 1 : ℕ) : ℤ) - 1)) := ost_geom_parity_lt (by omega) ((0 + sigma 1 : ℕ) : ℤ) T
            _ = (beta 1) ^ (-1 : ℤ) := by unfold sigma; simp
        have hsum_le1 : (beta 1) ^ (-1 : ℤ) + (beta 1) ^ (-((0 + sigma 1 + 1 : ℕ) : ℤ)) ≤ 1 := by
          unfold sigma; simp only [↓reduceIte, zero_add]
          rw [zpow_neg, zpow_one, zpow_neg, show ((3 : ℕ) : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
          have hsq : (beta 1) ^ 2 = beta 1 + 1 := by simpa using beta_sq (a := 1)
          have h3 : (beta 1) ^ 3 > 0 := pow_pos hbpos 3
          rw [← sub_nonneg]; field_simp [hbne]; nlinarith [beta_gt_one (a := 1) (by omega)]
        linarith
      · have hd0_le : ostDigit a n 0 ≤ a - 1 := by
          have hadm := (ostDigit_admissible ha n).2
          simp only [h1, ↓reduceIte] at hadm; omega
        have hE_split : E = (ostDigit a n 0 : ℝ) * (beta a) ^ (-1 : ℤ) +
            ∑ t ∈ range (T - 1), (ostDigit a n (2 * (t + 1)) : ℝ) *
              (beta a) ^ (-((3 : ℤ) + 2 * (t : ℤ))) := by
          have hT_eq : T = (T - 1) + 1 := by omega
          conv_lhs => dsimp [E]; rw [hm0, hT_eq, Finset.sum_range_succ']
          unfold sigma; simp only [h1, ↓reduceIte, zero_add, mul_zero, add_zero, Nat.cast_zero]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 2; push_cast; omega
        have htail_lt : ∑ t ∈ range (T - 1), (ostDigit a n (2 * (t + 1)) : ℝ) *
              (beta a) ^ (-((3 : ℤ) + 2 * (t : ℤ))) < (beta a) ^ (-2 : ℤ) := by
          calc _ ≤ ∑ t ∈ range (T - 1), (a : ℝ) * (beta a) ^ (-((3 : ℤ) + 2 * (t : ℤ))) :=
                  Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hdig_le _) (zpow_nonneg hbpos.le _)
            _ < (beta a) ^ (-((3 : ℤ) - 1)) := ost_geom_parity_lt ha 3 (T - 1)
            _ = (beta a) ^ (-2 : ℤ) := by congr 1
        have hfirst_le : (ostDigit a n 0 : ℝ) * (beta a) ^ (-1 : ℤ) ≤ ((a : ℝ) - 1) * (beta a) ^ (-1 : ℤ) := by
          have hle : (ostDigit a n 0 : ℝ) ≤ (a : ℝ) - 1 := by
            have h1' : (ostDigit a n 0 : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast hd0_le
            rwa [Nat.cast_sub ha, Nat.cast_one] at h1'
          exact mul_le_mul_of_nonneg_right hle (zpow_nonneg hbpos.le _)
        have halg : ((a : ℝ) - 1) * (beta a) ^ (-1 : ℤ) + (beta a) ^ (-2 : ℤ) = 1 - (beta a) ^ (-1 : ℤ) := by
          rw [zpow_neg, zpow_one, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
          have hsq := beta_sq (a := a)
          field_simp [hbne]; linarith
        have hmono : (beta a) ^ (-((0 + sigma a + 1 : ℕ) : ℤ)) ≤ (beta a) ^ (-1 : ℤ) :=
          zpow_le_zpow_right₀ hb1.le (by unfold sigma; simp [h1])
        linarith
    · have hE_lt : E < (beta a) ^ (-((m₀ + sigma a : ℕ) : ℤ) + 1) := by
        calc E ≤ ∑ t ∈ range T, (a : ℝ) * (beta a) ^ (-(((m₀ + sigma a : ℕ) : ℤ) + 2 * (t : ℤ))) :=
                Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hdig_le _) (zpow_nonneg hbpos.le _)
          _ < (beta a) ^ (-(((m₀ + sigma a : ℕ) : ℤ) - 1)) := ost_geom_parity_lt ha ((m₀ + sigma a : ℕ) : ℤ) T
          _ = (beta a) ^ (-((m₀ + sigma a : ℕ) : ℤ) + 1) := by congr 1; omega
      have h1_le : (beta a) ^ (-((m₀ + sigma a : ℕ) : ℤ) + 1) ≤ (beta a) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ hb1.le (by unfold sigma; split_ifs <;> omega)
      have h3_le : (beta a) ^ (-((m₀ + sigma a + 1 : ℕ) : ℤ)) ≤ (beta a) ^ (-3 : ℤ) :=
        zpow_le_zpow_right₀ hb1.le (by unfold sigma; split_ifs <;> omega)
      have hsum_le1 : (beta a) ^ (-1 : ℤ) + (beta a) ^ (-3 : ℤ) ≤ 1 := by
        rw [zpow_neg, zpow_one, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
        have hsq := beta_sq (a := a)
        have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
        rw [← sub_nonneg]; field_simp [hbne]; nlinarith
      linarith
  linarith

/-- **Paper: D14 §4, Lemma `lem:ostrowski_spans` (Part (a): Galois-Conjugate Carry Bound)**:
Any sum `S = ∑_{s < K} n_s > 0` of `K ≥ 1` integers each supported on `[M, ∞)` satisfies
`M - min supp_a(S) ≤ ⌊log_β K⌋ + 3` (in fact `β^{M - m₀ - 2} < K`, hence `M - m₀ ≤ ⌊log_β K⌋ + 2 ≤ ⌊log_β K⌋ + 3`). -/
theorem lem_ostrowski_spans_a {a K M : ℕ} (ha : 1 ≤ a) (hK : 1 ≤ K) (ns : ℕ → ℕ)
    (hsupp : ∀ s < K, ∀ i < M, ostDigit a (ns s) i = 0)
    (hS : 0 < ∑ s ∈ range K, ns s) :
    let S := ∑ s ∈ range K, ns s
    let m₀ := ostMinSupp a S ha hS
    ((M : ℤ) - (m₀ : ℤ)) ≤ ⌊Real.log (K : ℝ) / Real.log (beta a)⌋ + 3 := by
  intro S m₀
  have hb1 : 1 < beta a := beta_gt_one ha
  have hbpos : 0 < beta a := by linarith
  have hlogb : 0 < Real.log (beta a) := Real.log_pos hb1
  -- Write S * β + ostGalois a S = K_S ∈ ℤ and ns s * β + ostGalois a (ns s) = K_s ∈ ℤ
  obtain ⟨KS, hKS⟩ := ostGalois_int_shift ha S
  have hKs : ∃ Ks : ℕ → ℤ, ∀ s, (ns s : ℝ) * beta a + ostGalois a (ns s) = (Ks s : ℝ) :=
    ⟨fun s => Classical.choose (ostGalois_int_shift ha (ns s)),
     fun s => Classical.choose_spec (ostGalois_int_shift ha (ns s))⟩
  obtain ⟨Ks, hKs⟩ := hKs
  -- Therefore ostGalois a S - ∑_{s < K} ostGalois a (ns s) = KS - ∑_{s < K} Ks s ∈ ℤ!
  set D_int : ℤ := KS - ∑ s ∈ range K, Ks s
  have hdiff_int : ostGalois a S - ∑ s ∈ range K, ostGalois a (ns s) = (D_int : ℝ) := by
    have hS_real : (S : ℝ) * beta a = ∑ s ∈ range K, (ns s : ℝ) * beta a := by
      dsimp [S]; push_cast; rw [Finset.sum_mul]
    have hsum_Ks : ∑ s ∈ range K, ((ns s : ℝ) * beta a + ostGalois a (ns s)) = ∑ s ∈ range K, (Ks s : ℝ) :=
      Finset.sum_congr rfl fun s _ => hKs s
    rw [Finset.sum_add_distrib] at hsum_Ks
    dsimp [D_int]; push_cast; linarith
  -- Distance from ostGalois a S to any integer is > β^{-(m₀ + σ + 1)}!
  obtain ⟨hlb, hub⟩ := ostGalois_dist_bounds ha hS
  have hdist_ge : (beta a) ^ (-((m₀ + sigma a + 1 : ℕ) : ℤ)) < |ostGalois a S - (D_int : ℝ)| := by
    rcases eq_or_ne D_int 0 with h0 | hne
    · rw [h0, Int.cast_zero, sub_zero]; exact hlb
    · have hge1 : (1 : ℝ) ≤ |(D_int : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have htri : |(D_int : ℝ)| - |ostGalois a S| ≤ |ostGalois a S - (D_int : ℝ)| := by
        have := abs_sub_abs_le_abs_sub (D_int : ℝ) (ostGalois a S)
        rw [abs_sub_comm] at this; exact this
      linarith
  have hdist_lt : |ostGalois a S - (D_int : ℝ)| < (K : ℝ) * (beta a) ^ (-((M + sigma a : ℕ) : ℤ) + 1) := by
    rw [show ostGalois a S - (D_int : ℝ) = ∑ s ∈ range K, ostGalois a (ns s) by linarith]
    calc |∑ s ∈ range K, ostGalois a (ns s)|
        ≤ ∑ s ∈ range K, |ostGalois a (ns s)| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _s ∈ range K, (beta a) ^ (-((M + sigma a : ℕ) : ℤ) + 1) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
            (fun s hs => abs_ostGalois_lt ha (hsupp s (mem_range.mp hs)))
      _ = (K : ℝ) * (beta a) ^ (-((M + sigma a : ℕ) : ℤ) + 1) := by simp
  have hpow_lt : (beta a) ^ ((M : ℤ) - (m₀ : ℤ) - 2) < (K : ℝ) := by
    have h1 := lt_trans hdist_ge hdist_lt
    have hdiv : (beta a) ^ (-((m₀ + sigma a + 1 : ℕ) : ℤ)) / (beta a) ^ (-((M + sigma a : ℕ) : ℤ) + 1) =
        (beta a) ^ ((M : ℤ) - (m₀ : ℤ) - 2) := by
      rw [← zpow_sub₀ hbpos.ne']; congr 1; push_cast; omega
    rw [← hdiv, div_lt_iff₀ (zpow_pos hbpos _)]
    exact h1
  have hlog_lt : ((M : ℤ) - (m₀ : ℤ) - 2 : ℝ) < Real.log (K : ℝ) / Real.log (beta a) := by
    rw [lt_div_iff₀ hlogb]
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hlog := Real.log_lt_log (zpow_pos hbpos _) hpow_lt
    rw [Real.log_zpow] at hlog
    exact_mod_cast hlog
  have hfloor : ((M : ℤ) - (m₀ : ℤ) - 2 : ℤ) ≤ ⌊Real.log (K : ℝ) / Real.log (beta a)⌋ := by
    exact Int.le_floor.mpr (by exact_mod_cast hlog_lt.le)
  omega

/-- Exact real lift identity for `m * q_r`: when `r > log_β m + 5`,
`(m : ℝ) = ∑ i ∈ ostSupp a (m * ostQ a r), (ostDigit a (m * ostQ a r) i : ℝ) * (-(beta a)) ^ ((r : ℤ) - (i : ℤ))`. -/
lemma ostGalois_mul_ostQ_lift {a m r : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m)
    (hr : Real.log (m : ℝ) / Real.log (beta a) + 5 < (r : ℝ)) :
    (m : ℝ) = ∑ i ∈ ostSupp a (m * ostQ a r),
      (ostDigit a (m * ostQ a r) i : ℝ) * (-(beta a)) ^ ((r : ℤ) - (i : ℤ)) := by
  have hb1 : 1 < beta a := beta_gt_one ha
  have hbpos : 0 < beta a := by linarith
  have hlogb : 0 < Real.log (beta a) := Real.log_pos hb1
  have hmr_pos : 0 < m * ostQ a r := Nat.mul_pos hm (ostQ_pos ha r)
  have hmin_ge2 : 2 ≤ ostMinSupp a (m * ostQ a r) ha hmr_pos := by
    have hsum_eq : ∑ _s ∈ range m, ostQ a r = m * ostQ a r := by simp
    have hS_pos : 0 < ∑ _s ∈ range m, ostQ a r := by rwa [hsum_eq]
    have hsp := lem_ostrowski_spans_a (M := r) ha hm (fun _ => ostQ a r)
      (fun _ _ i hi => by rw [ostDigit_ostQ ha r]; exact if_neg (by omega)) hS_pos
    have hm_eq : ostMinSupp a (∑ _s ∈ range m, ostQ a r) ha hS_pos = ostMinSupp a (m * ostQ a r) ha hmr_pos := by
      congr 1
    dsimp only at hsp; rw [hm_eq] at hsp
    have hfl : (⌊Real.log (m : ℝ) / Real.log (beta a)⌋ : ℝ) ≤ Real.log (m : ℝ) / Real.log (beta a) :=
      Int.floor_le _
    have hr_int : (⌊Real.log (m : ℝ) / Real.log (beta a)⌋ : ℝ) + 5 < (r : ℝ) := by linarith
    have hr_z : ⌊Real.log (m : ℝ) / Real.log (beta a)⌋ + 5 ≤ (r : ℤ) := by
      have : (⌊Real.log (m : ℝ) / Real.log (beta a)⌋ + 5 : ℤ) < (r : ℤ) := by exact_mod_cast hr_int
      omega
    omega
  obtain ⟨K1, hK1⟩ := ostGalois_int_shift ha (m * ostQ a r)
  have hK2 : (m * ostQ a r : ℝ) * beta a + (m : ℝ) * (-(beta a)) ^ (-((r + sigma a : ℕ) : ℤ)) =
      ((m * ostQ a (r + 1) : ℕ) : ℝ) := by
    have hg := eq_galois_id ha r
    rw [Nat.cast_mul]; nlinarith
  have hdiff_int : ostGalois a (m * ostQ a r) - (m : ℝ) * (-(beta a)) ^ (-((r + sigma a : ℕ) : ℤ)) =
      ((K1 - (m * ostQ a (r + 1) : ℤ) : ℤ) : ℝ) := by
    rw [Nat.cast_mul] at hK1 hK2
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]; linarith
  have hG_lt : |ostGalois a (m * ostQ a r)| < 1 / 2 := by
    have h1 := abs_ostGalois_lt ha (M := 2) (fun i hi => ostDigit_lt_minSupp ha hmr_pos (by omega))
    have h2 : (beta a) ^ (-((2 + sigma a : ℕ) : ℤ) + 1) ≤ (beta a) ^ (-2 : ℤ) :=
      zpow_le_zpow_right₀ hb1.le (by unfold sigma; split_ifs <;> omega)
    linarith [beta_inv_sq_lt_half ha]
  have hM_lt : |(m : ℝ) * (-(beta a)) ^ (-((r + sigma a : ℕ) : ℤ))| < 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_zpow, abs_neg, abs_of_pos hbpos]
    have hm_lt_br : (m : ℝ) < (beta a) ^ ((r : ℤ) - 5) := by
      have hlog : Real.log (m : ℝ) < ((r : ℤ) - 5 : ℝ) * Real.log (beta a) := by
        have := (div_lt_iff₀ hlogb).mp (by linarith : Real.log (m : ℝ) / Real.log (beta a) < (r : ℝ) - 5)
        push_cast; linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      rw [← Real.exp_log hm_pos, ← Real.exp_log (zpow_pos hbpos _), Real.log_zpow]
      exact Real.exp_lt_exp.mpr (by exact_mod_cast hlog)
    calc (m : ℝ) * (beta a) ^ (-((r + sigma a : ℕ) : ℤ))
        < (beta a) ^ ((r : ℤ) - 5) * (beta a) ^ (-((r + sigma a : ℕ) : ℤ)) :=
          mul_lt_mul_of_pos_right hm_lt_br (zpow_pos hbpos _)
      _ = (beta a) ^ (-((sigma a + 5 : ℕ) : ℤ)) := by
          rw [← zpow_add₀ hbpos.ne']; congr 1; push_cast; omega
      _ ≤ (beta a) ^ (-2 : ℤ) := zpow_le_zpow_right₀ hb1.le (by unfold sigma; split_ifs <;> omega)
      _ < 1 / 2 := beta_inv_sq_lt_half ha
  have hK_zero : K1 - (m * ostQ a (r + 1) : ℤ) = 0 := by
    have habs : |((K1 - (m * ostQ a (r + 1) : ℤ) : ℤ) : ℝ)| < 1 := by
      rw [← hdiff_int]
      calc |ostGalois a (m * ostQ a r) - (m : ℝ) * (-(beta a)) ^ (-((r + sigma a : ℕ) : ℤ))|
          ≤ |ostGalois a (m * ostQ a r)| + |(m : ℝ) * (-(beta a)) ^ (-((r + sigma a : ℕ) : ℤ))| := abs_sub _ _
        _ < 1 := by linarith
    have habs_z : |K1 - (m * ostQ a (r + 1) : ℤ)| < 1 := by exact_mod_cast habs
    have h2 := abs_lt.mp habs_z; omega
  have heq_G : ostGalois a (m * ostQ a r) = (m : ℝ) * (-(beta a)) ^ (-((r + sigma a : ℕ) : ℤ)) := by
    rw [hK_zero, Int.cast_zero] at hdiff_int; linarith
  -- Multiply both sides by (-β)^{r + σ}
  have hne : -(beta a) ≠ 0 := neg_ne_zero.mpr hbpos.ne'
  calc (m : ℝ) = (m : ℝ) * (-(beta a)) ^ (-((r + sigma a : ℕ) : ℤ)) * (-(beta a)) ^ ((r + sigma a : ℕ) : ℤ) := by
          rw [mul_assoc, ← zpow_add₀ hne, neg_add_cancel, zpow_zero, mul_one]
    _ = ostGalois a (m * ostQ a r) * (-(beta a)) ^ ((r + sigma a : ℕ) : ℤ) := by rw [heq_G]
    _ = ∑ i ∈ ostSupp a (m * ostQ a r),
          (ostDigit a (m * ostQ a r) i : ℝ) * (-(beta a)) ^ ((r : ℤ) - (i : ℤ)) := by
          unfold ostGalois; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_assoc, ← zpow_add₀ hne]; congr 2; push_cast; omega

/-- **Paper: D14 §4, Lemma `lem:ostrowski_spans` (Part (b): Exact Monotone Spans `U_a(m)` and `L_a(m)`)**:
For every `a ≥ 1`, `m ≥ 1`, and `r > log_β m + 5`:
1. `ostMaxSupp a (m * q_r) - r = ⌊log_β m⌋`,
2. `r - ostMinSupp a (m * q_r) = 0` if `m = 1`, and `2 * ⌈(log_β m - 1) / 2⌉` if `m ≥ 2`. -/
theorem lem_ostrowski_spans_b {a m r : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m)
    (hr : Real.log (m : ℝ) / Real.log (beta a) + 5 < (r : ℝ)) :
    let hpos : 0 < m * ostQ a r := Nat.mul_pos hm (ostQ_pos ha r)
    ((ostMaxSupp a (m * ostQ a r) ha hpos : ℤ) - (r : ℤ) = ⌊Real.log (m : ℝ) / Real.log (beta a)⌋) ∧
    ((r : ℤ) - (ostMinSupp a (m * ostQ a r) ha hpos : ℤ) =
      if m = 1 then 0 else 2 * ⌈(Real.log (m : ℝ) / Real.log (beta a) - 1) / 2⌉) := by
  intro hpos
  have hb1 : 1 < beta a := beta_gt_one ha
  have hbpos : 0 < beta a := by linarith
  have hlogb : 0 < Real.log (beta a) := Real.log_pos hb1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  -- Part 1: U_a(m) = ⌊log_β m⌋ via Binet's formula!
  have hU : (ostMaxSupp a (m * ostQ a r) ha hpos : ℤ) - (r : ℤ) = ⌊Real.log (m : ℝ) / Real.log (beta a)⌋ := by
    set u : ℕ := Int.toNat ⌊Real.log (m : ℝ) / Real.log (beta a)⌋
    have hlog_nn : 0 ≤ Real.log (m : ℝ) / Real.log (beta a) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) hlogb.le
    have hu_eq : (u : ℤ) = ⌊Real.log (m : ℝ) / Real.log (beta a)⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hlog_nn)
    -- Show q_{r + u} ≤ m * q_r < q_{r + u + 1} using Binet's formula!
    have hbu_le : (beta a) ^ u ≤ (m : ℝ) := by
      have h1 : (u : ℝ) ≤ Real.log (m : ℝ) / Real.log (beta a) := by
        rw [← Int.cast_natCast u, hu_eq]; exact Int.floor_le _
      have h2 := (le_div_iff₀ hlogb).mp h1
      rw [← Real.exp_log hm_pos, ← Real.exp_log (pow_pos hbpos u), Real.log_pow]
      exact Real.exp_le_exp.mpr h2
    have hm_lt_bu1 : (m : ℝ) < (beta a) ^ (u + 1) := by
      have h1 : Real.log (m : ℝ) / Real.log (beta a) < (u : ℝ) + 1 := by
        rw [← Int.cast_natCast u, hu_eq]; exact Int.lt_floor_add_one _
      have h2 := (div_lt_iff₀ hlogb).mp h1
      rw [← Real.exp_log hm_pos, ← Real.exp_log (pow_pos hbpos (u + 1)), Real.log_pow]
      push_cast; exact Real.exp_lt_exp.mpr h2
    -- Since β is quadratic irrational, β^k ≠ m for k ≥ 1 (actually for m = 1, u = 0, q_r ≤ q_r < q_{r+1}!).
    have hqr_bounds : ostQ a (r + u) ≤ m * ostQ a r ∧ m * ostQ a r < ostQ a (r + u + 1) := by
      by_cases hm1 : m = 1
      · subst hm1
        have hu0 : u = 0 := by
          dsimp [u]; simp
        rw [hu0, one_mul, add_zero]
        exact ⟨le_rfl, ostQ_strictMono ha (Nat.lt_succ_self r)⟩
      · have hbin_r := ostQ_binet ha r
        have hbin_ru := ostQ_binet ha (r + u)
        have hbin_ru1 := ostQ_binet ha (r + u + 1)
        have hcpos : 0 < beta a + (beta a)⁻¹ := by positivity
        have hm_br_lt : (m : ℝ) * (beta a) ^ (-((r + sigma a : ℕ) : ℤ)) < 1 / 2 := by
          have hlog : Real.log (m : ℝ) < ((r : ℤ) - 5 : ℝ) * Real.log (beta a) := by
            have := (div_lt_iff₀ hlogb).mp (by linarith : Real.log (m : ℝ) / Real.log (beta a) < (r : ℝ) - 5)
            push_cast; linarith
          have hm_lt : (m : ℝ) < (beta a) ^ ((r : ℤ) - 5) := by
            rw [← Real.exp_log hm_pos, ← Real.exp_log (zpow_pos hbpos _), Real.log_zpow]
            exact Real.exp_lt_exp.mpr (by exact_mod_cast hlog)
          calc (m : ℝ) * (beta a) ^ (-((r + sigma a : ℕ) : ℤ))
              < (beta a) ^ ((r : ℤ) - 5) * (beta a) ^ (-((r + sigma a : ℕ) : ℤ)) :=
                mul_lt_mul_of_pos_right hm_lt (zpow_pos hbpos _)
            _ = (beta a) ^ (-((sigma a + 5 : ℕ) : ℤ)) := by
                rw [← zpow_add₀ hbpos.ne']; congr 1; push_cast; omega
            _ ≤ (beta a) ^ (-2 : ℤ) := zpow_le_zpow_right₀ hb1.le (by unfold sigma; split_ifs <;> omega)
            _ < 1 / 2 := beta_inv_sq_lt_half ha
        have hlo_real : ((ostQ a (r + u) : ℝ) - (m * ostQ a r : ℝ)) < 1 := by
          have hmul : ((ostQ a (r + u) : ℝ) - (m * ostQ a r : ℝ)) * (beta a + (beta a)⁻¹) < beta a + (beta a)⁻¹ := by
            rw [sub_mul, hbin_ru, mul_assoc (m : ℝ), hbin_r]
            have h1 : (beta a) ^ (r + u + sigma a) ≤ (m : ℝ) * (beta a) ^ (r + sigma a) := by
              rw [show r + u + sigma a = u + (r + sigma a) by omega, pow_add]
              exact mul_le_mul_of_nonneg_right hbu_le (pow_nonneg hbpos.le _)
            have h2 : |(-(beta a)) ^ (-((r + u + sigma a : ℕ) : ℤ))| ≤ 1 / 2 := by
              rw [abs_zpow, abs_neg, abs_of_pos hbpos]
              have hle : (beta a) ^ (-((r + u + sigma a : ℕ) : ℤ)) ≤ (beta a) ^ (-2 : ℤ) :=
                zpow_le_zpow_right₀ hb1.le (by
                  have h5 : 5 < r := by
                    have hlnn : 0 ≤ Real.log (m : ℝ) / Real.log (beta a) :=
                      div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) hlogb.le
                    have : (5 : ℝ) < (r : ℝ) := by linarith
                    exact_mod_cast this
                  unfold sigma; split_ifs <;> omega)
              linarith [beta_inv_sq_lt_half ha]
            have h3 : |(m : ℝ) * (-(beta a)) ^ (-((r + sigma a : ℕ) : ℤ))| < 1 / 2 := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_zpow, abs_neg, abs_of_pos hbpos]
              exact hm_br_lt
            have h4 : 1 < beta a + (beta a)⁻¹ := by linarith [inv_pos.mpr hbpos]
            have := neg_le_of_abs_le h2
            have := le_of_abs_le h3.le
            linarith
          nlinarith
        have hhi_real : ((m * ostQ a r : ℝ) - (ostQ a (r + u + 1) : ℝ)) < 1 := by
          have hmul : ((m * ostQ a r : ℝ) - (ostQ a (r + u + 1) : ℝ)) * (beta a + (beta a)⁻¹) < beta a + (beta a)⁻¹ := by
            rw [sub_mul, hbin_ru1, mul_assoc (m : ℝ), hbin_r]
            have h1 : (m : ℝ) * (beta a) ^ (r + sigma a) < (beta a) ^ (r + u + 1 + sigma a) := by
              rw [show r + u + 1 + sigma a = (u + 1) + (r + sigma a) by omega,
                  pow_add (beta a) (u + 1) (r + sigma a)]
              exact mul_lt_mul_of_pos_right hm_lt_bu1 (pow_pos hbpos _)
            have h2 : |(-(beta a)) ^ (-((r + u + 1 + sigma a : ℕ) : ℤ))| ≤ 1 / 2 := by
              rw [abs_zpow, abs_neg, abs_of_pos hbpos]
              have hle : (beta a) ^ (-((r + u + 1 + sigma a : ℕ) : ℤ)) ≤ (beta a) ^ (-2 : ℤ) :=
                zpow_le_zpow_right₀ hb1.le (by
                  have h5 : 5 < r := by
                    have hlnn : 0 ≤ Real.log (m : ℝ) / Real.log (beta a) :=
                      div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) hlogb.le
                    have : (5 : ℝ) < (r : ℝ) := by linarith
                    exact_mod_cast this
                  unfold sigma; split_ifs <;> omega)
              linarith [beta_inv_sq_lt_half ha]
            have h3 : |(m : ℝ) * (-(beta a)) ^ (-((r + sigma a : ℕ) : ℤ))| < 1 / 2 := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_zpow, abs_neg, abs_of_pos hbpos]
              exact hm_br_lt
            have h4 : 1 < beta a + (beta a)⁻¹ := by linarith [inv_pos.mpr hbpos]
            have := le_of_abs_le h2
            have := neg_le_of_abs_le h3.le
            linarith
          nlinarith
        have hle1 : ostQ a (r + u) ≤ m * ostQ a r := by
          have : (ostQ a (r + u) : ℤ) - (m * ostQ a r : ℤ) < 1 := by exact_mod_cast hlo_real
          omega
        have hle2 : m * ostQ a r ≤ ostQ a (r + u + 1) := by
          have : (m * ostQ a r : ℤ) - (ostQ a (r + u + 1) : ℤ) < 1 := by exact_mod_cast hhi_real
          omega
        refine ⟨hle1, lt_of_le_of_ne hle2 ?_⟩
        intro heq
        have hlift := ostGalois_mul_ostQ_lift ha hm hr
        rw [heq] at hlift
        have hsupp_eq : ostSupp a (ostQ a (r + u + 1)) = {r + u + 1} := by
          ext i; rw [mem_ostSupp_iff ha, ostDigit_ostQ ha, mem_singleton]; dsimp only; split_ifs <;> simp_all
        rw [hsupp_eq, Finset.sum_singleton, ostDigit_ostQ ha] at hlift
        simp only [↓reduceIte] at hlift
        have habs : (m : ℝ) = (beta a) ^ (-((u + 1 : ℕ) : ℤ)) := by
          have := congrArg abs hlift
          rw [abs_of_nonneg (Nat.cast_nonneg m), Nat.cast_one, one_mul, abs_zpow, abs_neg, abs_of_pos hbpos] at this
          rw [this]; congr 1; push_cast; omega
        have hlt1 : (beta a) ^ (-((u + 1 : ℕ) : ℤ)) < 1 := by
          rw [zpow_neg, zpow_natCast, inv_lt_one_iff₀]; right; exact one_lt_pow₀ hb1 (by omega)
        have hge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
    -- From q_{r+u} ≤ m * q_r < q_{r+u+1}, deduce ostMaxSupp = r + u!
    have hmax_ge : r + u ≤ ostMaxSupp a (m * ostQ a r) ha hpos := by
      by_contra hlt
      have h1 := lt_ostQ_maxSupp_succ ha hpos
      have h2 := ostQ_le_of_le ha (show ostMaxSupp a (m * ostQ a r) ha hpos + 1 ≤ r + u by omega)
      omega
    have hmax_le : ostMaxSupp a (m * ostQ a r) ha hpos ≤ r + u := by
      by_contra hgt
      have h1 := ostQ_maxSupp_le ha hpos
      have h2 := ostQ_le_of_le ha (show r + u + 1 ≤ ostMaxSupp a (m * ostQ a r) ha hpos by omega)
      omega
    have hmax_eq : ostMaxSupp a (m * ostQ a r) ha hpos = r + u := by omega
    rw [hmax_eq]; push_cast; linarith
  -- Part 2: L_a(m) via exact real lift!
  refine ⟨hU, ?_⟩
  by_cases hm1 : m = 1
  · subst hm1; simp only [↓reduceIte]
    have hsupp_eq : ostSupp a (1 * ostQ a r) = {r} := by
      rw [one_mul]; ext i; rw [mem_ostSupp_iff ha, ostDigit_ostQ ha, mem_singleton]; dsimp only; split_ifs <;> simp_all
    have hmin_eq : ostMinSupp a (1 * ostQ a r) ha hpos = r := by
      unfold ostMinSupp; rw [Finset.min'_eq_iff, hsupp_eq]
      exact ⟨Finset.mem_singleton_self r, fun y hy => (Finset.mem_singleton.mp hy).symm.le⟩
    rw [hmin_eq]; ring
  · simp only [hm1, ↓reduceIte]
    have hm2 : 2 ≤ m := by omega
    set m₀ := ostMinSupp a (m * ostQ a r) ha hpos
    have hlift := ostGalois_mul_ostQ_lift ha hm hr
    have hsign_m : (m : ℝ) = ((-1 : ℝ) ^ (r + sigma a)) * (beta a) ^ (r + sigma a) * ostGalois a (m * ostQ a r) := by
      rw [hlift]; unfold ostGalois; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hne : -(beta a) ≠ 0 := neg_ne_zero.mpr hbpos.ne'
      have h1 : ((-1 : ℝ) ^ (r + sigma a)) * (beta a) ^ (r + sigma a) = (-(beta a)) ^ ((r + sigma a : ℕ) : ℤ) := by
        rw [zpow_natCast, ← mul_pow]; congr 1; ring
      rw [h1, mul_left_comm, ← zpow_add₀ hne]; congr 2; push_cast; omega
    -- Also from ostGalois_dist_bounds, ostGalois a (m * q_r) has sign (-1)^{m₀ + σ} and
    -- β^{-(m₀ + σ + 1)} < |ostGalois a (m * q_r)| < β^{-(m₀ + σ - 1)}!
    have hG_lb := (ostGalois_dist_bounds ha hpos).1
    have hG_ub := abs_ostGalois_lt ha (n := m * ostQ a r) (M := m₀) (fun i hi => ostDigit_lt_minSupp ha hpos hi)
    -- Therefore β^{r - m₀ - 1} < m < β^{r - m₀ + 1}!
    have hm_lb : (beta a) ^ ((r : ℤ) - (m₀ : ℤ) - 1) < (m : ℝ) := by
      have habs := congrArg abs hsign_m
      rw [abs_of_nonneg (Nat.cast_nonneg m), abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul, abs_of_pos (pow_pos hbpos _)] at habs
      rw [habs]
      calc (beta a) ^ ((r : ℤ) - (m₀ : ℤ) - 1)
          = (beta a) ^ (r + sigma a) * (beta a) ^ (-((m₀ + sigma a + 1 : ℕ) : ℤ)) := by
            rw [← zpow_natCast, ← zpow_add₀ hbpos.ne']; congr 1; push_cast; omega
        _ < (beta a) ^ (r + sigma a) * |ostGalois a (m * ostQ a r)| :=
            mul_lt_mul_of_pos_left hG_lb (pow_pos hbpos _)
    have hm_ub : (m : ℝ) < (beta a) ^ ((r : ℤ) - (m₀ : ℤ) + 1) := by
      have habs := congrArg abs hsign_m
      rw [abs_of_nonneg (Nat.cast_nonneg m), abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul, abs_of_pos (pow_pos hbpos _)] at habs
      rw [habs]
      calc (beta a) ^ (r + sigma a) * |ostGalois a (m * ostQ a r)|
          < (beta a) ^ (r + sigma a) * (beta a) ^ (-((m₀ + sigma a : ℕ) : ℤ) + 1) :=
            mul_lt_mul_of_pos_left hG_ub (pow_pos hbpos _)
        _ = (beta a) ^ ((r : ℤ) - (m₀ : ℤ) + 1) := by
            rw [← zpow_natCast, ← zpow_add₀ hbpos.ne']; congr 1; push_cast; omega
    -- Also r - m₀ MUST be even! Because (-1)^{r + σ} * (-1)^{m₀ + σ} must be +1 (since m > 0)!
    have heven : Even ((r : ℤ) - (m₀ : ℤ)) := by
      -- We know ostGalois a (m * q_r) has the SAME sign as (-1)^{m₀ + σ}
      -- Let's check: ostGalois a (m * q_r) = (-1)^{m₀ + σ} * (E - O) with E - O > 0!
      have hG_sign : 0 < (-1 : ℝ) ^ (m₀ + sigma a) * ostGalois a (m * ostQ a r) := by
        -- Prove directly: lead term at m₀ has sign (-1)^{m₀ + σ} and dominates the tail
        have hsplit : ostGalois a (m * ostQ a r) =
            (ostDigit a (m * ostQ a r) m₀ : ℝ) * (-(beta a)) ^ (-((m₀ + sigma a : ℕ) : ℤ)) +
            ∑ i ∈ (ostSupp a (m * ostQ a r)).erase m₀,
              (ostDigit a (m * ostQ a r) i : ℝ) * (-(beta a)) ^ (-((i + sigma a : ℕ) : ℤ)) := by
          unfold ostGalois
          exact (Finset.add_sum_erase _ _ (Finset.min'_mem _ (ostSupp_nonempty ha hpos))).symm
        -- Better: we already proved |ostGalois| > 0; if (-1)^{r - m₀} were -1, Wait:
        -- Let's show (-1)^{m₀ + σ} * ostGalois > 0 by bounding the remainder!
        -- Actually in ostGalois_dist_bounds we proved E - O > 0, let's check sign directly via
        -- `n' := m * q_r - ε_{m₀} * q_{m₀}` supported on `[m₀ + 1, ∞)`!
        set c₀ := ostDigit a (m * ostQ a r) m₀
        have hc0_pos : 1 ≤ c₀ := ostDigit_minSupp_pos ha hpos
        set n' := m * ostQ a r - c₀ * ostQ a m₀
        have hd_n' : ostDigit a n' = fun i => if i = m₀ then 0 else ostDigit a (m * ostQ a r) i := by
          obtain ⟨N, hN_zero, hN_sum⟩ := (ostDigit_spec ha (m * ostQ a r)).2
          have hm₀_lt : m₀ < N := by
            by_contra hge; have := hN_zero m₀ (by omega); omega
          refine ostDigit_eq_of_admissible ha (N := N) ⟨⟨N, fun i hi => by
            dsimp only; split_ifs <;> [rfl; exact hN_zero i hi]⟩, ?_⟩ (fun i hi => by
            split_ifs <;> [rfl; exact hN_zero i hi]) ?_
          · have hadm := (ostDigit_admissible ha (m * ostQ a r)).2
            by_cases h1 : a = 1
            · subst h1; simp only [↓reduceIte] at hadm ⊢
              refine ⟨fun i => by split_ifs <;> [omega; exact hadm.1 i], fun i hi => ?_⟩
              by_cases him : i = m₀
              · rw [if_pos him] at hi; omega
              · rw [if_neg him] at hi; split_ifs <;> [rfl; exact hadm.2 i hi]
            · simp only [h1, ↓reduceIte] at hadm ⊢
              refine ⟨by split_ifs <;> [omega; exact hadm.1], fun i => by split_ifs <;> [omega; exact hadm.2.1 i],
                fun i hi => ?_⟩
              by_cases him : i + 1 = m₀
              · rw [if_pos him] at hi; omega
              · rw [if_neg him] at hi; split_ifs <;> [rfl; exact hadm.2.2 i hi]
          · have hsum_split := Finset.add_sum_erase (range N)
              (fun i => ostDigit a (m * ostQ a r) i * ostQ a i) (mem_range.mpr hm₀_lt)
            have hsum_d : ∑ i ∈ range N, (if i = m₀ then 0 else ostDigit a (m * ostQ a r) i) * ostQ a i =
                ∑ i ∈ (range N).erase m₀, ostDigit a (m * ostQ a r) i * ostQ a i := by
              rw [← Finset.add_sum_erase (range N) _ (mem_range.mpr hm₀_lt), if_pos rfl, zero_mul, zero_add]
              exact Finset.sum_congr rfl fun i hi => by rw [if_neg (mem_erase.mp hi).1]
            rw [hsum_d]; dsimp [n', c₀]; omega
        have hG_n' : ostGalois a (m * ostQ a r) =
            (c₀ : ℝ) * (-(beta a)) ^ (-((m₀ + sigma a : ℕ) : ℤ)) + ostGalois a n' := by
          rw [hsplit]; congr 1
          unfold ostGalois
          have hsupp_n' : ostSupp a n' = (ostSupp a (m * ostQ a r)).erase m₀ := by
            ext i; rw [mem_ostSupp_iff ha, hd_n', mem_erase, mem_ostSupp_iff ha]
            dsimp only; split_ifs with h <;> simp [h]
          rw [hsupp_n']
          exact Finset.sum_congr rfl fun i hi => by rw [hd_n']; dsimp only; rw [if_neg (mem_erase.mp hi).1]
        have hn'_supp : ∀ i < m₀ + 1, ostDigit a n' i = 0 := fun i hi => by
          rw [hd_n']; dsimp only; split_ifs with h
          · rfl
          · exact ostDigit_lt_minSupp ha hpos (by omega)
        have hn'_lt : |ostGalois a n'| < (beta a) ^ (-((m₀ + sigma a : ℕ) : ℤ)) := by
          have h1 := abs_ostGalois_lt ha hn'_supp
          have he : -((m₀ + 1 + sigma a : ℕ) : ℤ) + 1 = -((m₀ + sigma a : ℕ) : ℤ) := by omega
          rwa [he] at h1
        rw [hG_n', mul_add]
        have hlead : (-1 : ℝ) ^ (m₀ + sigma a) * ((c₀ : ℝ) * (-(beta a)) ^ (-((m₀ + sigma a : ℕ) : ℤ))) =
            (c₀ : ℝ) * (beta a) ^ (-((m₀ + sigma a : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_natCast, show -(beta a) = (-1 : ℝ) * beta a by ring, mul_pow, mul_inv]
          have h1 : ((-1 : ℝ) ^ (m₀ + sigma a))⁻¹ = (-1 : ℝ) ^ (m₀ + sigma a) := by
            rcases Nat.even_or_odd (m₀ + sigma a) with ⟨t, ht⟩ | ⟨t, ht⟩
            · rw [ht, ← two_mul, pow_mul]; norm_num
            · rw [ht, pow_add, pow_mul]; norm_num
          have hsq1 : (-1 : ℝ) ^ (m₀ + sigma a) * (-1 : ℝ) ^ (m₀ + sigma a) = 1 := by
            rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h1, show (-1 : ℝ) ^ (m₀ + sigma a) * ((c₀ : ℝ) * ((-1 : ℝ) ^ (m₀ + sigma a) * ((beta a) ^ (m₀ + sigma a))⁻¹)) =
            (c₀ : ℝ) * ((-1 : ℝ) ^ (m₀ + sigma a) * (-1 : ℝ) ^ (m₀ + sigma a)) * ((beta a) ^ (m₀ + sigma a))⁻¹ by ring,
            hsq1, mul_one, zpow_neg, zpow_natCast]
        rw [hlead]
        have hrem_lt : |(-1 : ℝ) ^ (m₀ + sigma a) * ostGalois a n'| < (c₀ : ℝ) * (beta a) ^ (-((m₀ + sigma a : ℕ) : ℤ)) := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          calc |ostGalois a n'| < (beta a) ^ (-((m₀ + sigma a : ℕ) : ℤ)) := hn'_lt
            _ = 1 * (beta a) ^ (-((m₀ + sigma a : ℕ) : ℤ)) := (one_mul _).symm
            _ ≤ (c₀ : ℝ) * (beta a) ^ (-((m₀ + sigma a : ℕ) : ℤ)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hc0_pos) (zpow_nonneg hbpos.le _)
        have := neg_lt_of_abs_lt hrem_lt
        linarith
      -- Now from m > 0 and m = (-1)^{r + σ} * β^{r + σ} * ostGalois, (-1)^{r + σ} * (-1)^{m₀ + σ} > 0!
      have hprod_pos : 0 < (-1 : ℝ) ^ (r + sigma a) * (-1 : ℝ) ^ (m₀ + sigma a) := by
        have h1 : (m : ℝ) * ((-1 : ℝ) ^ (m₀ + sigma a) * ostGalois a (m * ostQ a r)) =
            ((-1 : ℝ) ^ (r + sigma a) * (-1 : ℝ) ^ (m₀ + sigma a)) *
            ((beta a) ^ (r + sigma a) * (ostGalois a (m * ostQ a r)) ^ 2) := by
          rw [hsign_m]; ring
        have hlhs : 0 < (m : ℝ) * ((-1 : ℝ) ^ (m₀ + sigma a) * ostGalois a (m * ostQ a r)) :=
          mul_pos hm_pos hG_sign
        have hrhs2 : 0 < (beta a) ^ (r + sigma a) * (ostGalois a (m * ostQ a r)) ^ 2 := by
          have hG_ne : ostGalois a (m * ostQ a r) ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hG_sign; exact lt_irrefl 0 hG_sign
          exact mul_pos (pow_pos hbpos _) (sq_pos_of_ne_zero hG_ne)
        rw [h1] at hlhs
        exact pos_of_mul_pos_left hlhs hrhs2.le
      rw [← pow_add] at hprod_pos
      have hev_sum : Even ((r + sigma a) + (m₀ + sigma a)) := by
        rcases Nat.even_or_odd ((r + sigma a) + (m₀ + sigma a)) with he | ⟨k, hk⟩
        · exact he
        · rw [hk, pow_add, pow_mul] at hprod_pos; norm_num at hprod_pos
      rcases hev_sum with ⟨t, ht⟩
      refine ⟨(t : ℤ) - (m₀ : ℤ) - (sigma a : ℤ), ?_⟩
      omega
    -- Now write (r : ℤ) - m₀ = 2 * s; from β^{2s - 1} < m < β^{2s + 1}, get 2s = 2 ⌈(log_β m - 1)/2⌉!
    rcases heven with ⟨s, hs⟩
    have h2s : (r : ℤ) - (m₀ : ℤ) = 2 * s := by omega
    rw [h2s] at hm_lb hm_ub ⊢
    have hlog_lb : (2 * (s : ℝ) - 1) < Real.log (m : ℝ) / Real.log (beta a) := by
      rw [lt_div_iff₀ hlogb]
      have h := Real.log_lt_log (zpow_pos hbpos _) hm_lb
      rw [Real.log_zpow] at h
      exact_mod_cast h
    have hlog_ub : Real.log (m : ℝ) / Real.log (beta a) < (2 * (s : ℝ) + 1) := by
      rw [div_lt_iff₀ hlogb]
      have h := Real.log_lt_log hm_pos hm_ub
      rw [Real.log_zpow] at h
      exact_mod_cast h
    have hs_eq : s = ⌈(Real.log (m : ℝ) / Real.log (beta a) - 1) / 2⌉ := by
      symm
      rw [Int.ceil_eq_iff]
      constructor <;> linarith
    rw [hs_eq]

/-- Bottom run length `ℓ_bot(n)` for Zeckendorf (`a = 1`): whether `m₀ + 2 ∈ supp_1(n)`.
In `lem:ostrowski_spans`(c), `ℓ_bot(n) = 0 ↔ m₀ + 2 ∉ supp_1(n)`. -/
def zecBotRunZero (n : ℕ) (hn : 0 < n) : Prop :=
  ostDigit 1 n (ostMinSupp 1 n (by omega) hn + 2) = 0

/-- **Paper: D14 §4, Lemma `lem:ostrowski_spans` (Part (c): Zeckendorf Bottom-Run Breaking)**:
For `a = 1`, `m ≥ 1`, and `r > log_φ(2m) + 5`, at least one of `b ∈ {1, 2}` satisfies
`ℓ_bot(b m q_r) = 0` (i.e., `ε_{m₀ + 2}(b m q_r) = 0`). -/
theorem lem_ostrowski_spans_c {m r : ℕ} (hm : 1 ≤ m)
    (hr : Real.log ((2 * m : ℕ) : ℝ) / Real.log (beta 1) + 5 < (r : ℝ)) :
    zecBotRunZero (m * ostQ 1 r) (Nat.mul_pos hm (ostQ_pos (by omega) r)) ∨
    zecBotRunZero ((2 * m) * ostQ 1 r) (Nat.mul_pos (by omega) (ostQ_pos (by omega) r)) := by
  have ha : 1 ≤ (1 : ℕ) := le_rfl
  have hb1 : 1 < beta 1 := beta_gt_one ha
  have hbpos : 0 < beta 1 := by linarith
  have hbne : beta 1 ≠ 0 := hbpos.ne'
  have hlogb : 0 < Real.log (beta 1) := Real.log_pos hb1
  have hsq : (beta 1) ^ 2 = beta 1 + 1 := by simpa using beta_sq (a := 1)
  have hr_m : Real.log (m : ℝ) / Real.log (beta 1) + 5 < (r : ℝ) := by
    have h1 : Real.log (m : ℝ) ≤ Real.log ((2 * m : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast (by omega : m ≤ 2 * m))
    have h2 : Real.log (m : ℝ) / Real.log (beta 1) ≤ Real.log ((2 * m : ℕ) : ℝ) / Real.log (beta 1) :=
      div_le_div_of_nonneg_right h1 hlogb.le
    linarith
  -- Helper: if ε_{m₀ + 2}(k * q_r) ≠ 0 (so = 1) with L_1(k) = 2s, then k > 2 * φ^{2s - 1}!
  have hrun_lb : ∀ (k : ℕ) (hk : 1 ≤ k) (hrk : Real.log (k : ℝ) / Real.log (beta 1) + 5 < (r : ℝ)),
      let hpk : 0 < k * ostQ 1 r := Nat.mul_pos hk (ostQ_pos ha r)
      ¬ zecBotRunZero (k * ostQ 1 r) hpk →
      2 * (beta 1) ^ ((r : ℤ) - (ostMinSupp 1 (k * ostQ 1 r) ha hpk : ℤ) - 1) < (k : ℝ) := by
    intro k hk hrk hpk hnot
    unfold zecBotRunZero at hnot
    set m₀ := ostMinSupp 1 (k * ostQ 1 r) ha hpk
    have hadm := (ostDigit_admissible ha (k * ostQ 1 r)).2
    simp only [↓reduceIte] at hadm
    have hd0 : ostDigit 1 (k * ostQ 1 r) m₀ = 1 := by
      have hpos0 := ostDigit_minSupp_pos ha hpk; have := hadm.1 m₀; dsimp [m₀] at *; omega
    have hd1 : ostDigit 1 (k * ostQ 1 r) (m₀ + 1) = 0 := hadm.2 m₀ hd0
    have hd2 : ostDigit 1 (k * ostQ 1 r) (m₀ + 2) = 1 := by
      have := hadm.1 (m₀ + 2); omega
    have hd3 : ostDigit 1 (k * ostQ 1 r) (m₀ + 3) = 0 := hadm.2 (m₀ + 2) hd2
    have hlift := ostGalois_mul_ostQ_lift ha hk hrk
    have hev : Even ((r : ℤ) - (m₀ : ℤ)) := by
      have hsp := (lem_ostrowski_spans_b ha hk hrk).2
      split_ifs at hsp with hk1
      · rw [hsp]; exact ⟨0, rfl⟩
      · rw [hsp]; exact even_two_mul _
    rcases hev with ⟨s, hs⟩
    have h2s : (r : ℤ) - (m₀ : ℤ) = 2 * s := by omega
    -- Compute the tail sum for i ≥ m₀ + 4 (its negative terms start at m₀ + 5, bounded by φ^{2s - 4})
    obtain ⟨N, hN_zero, _⟩ := (ostDigit_spec ha (k * ostQ 1 r)).2
    set T := N + 1
    have hsum_ge : (beta 1) ^ (2 * s) + (beta 1) ^ (2 * s - 2) - (beta 1) ^ (2 * s - 4) < (k : ℝ) := by
      -- Split ostSupp into {m₀}, {m₀ + 2}, and the rest (all ≥ m₀ + 4)
      have hm₀_mem : m₀ ∈ ostSupp 1 (k * ostQ 1 r) := (mem_ostSupp_iff ha).mpr (by omega)
      have hm₂_mem : m₀ + 2 ∈ (ostSupp 1 (k * ostQ 1 r)).erase m₀ :=
        mem_erase.mpr ⟨by omega, (mem_ostSupp_iff ha).mpr (by omega)⟩
      set R := ((ostSupp 1 (k * ostQ 1 r)).erase m₀).erase (m₀ + 2)
      rw [← Finset.add_sum_erase _ _ hm₀_mem, ← Finset.add_sum_erase _ _ hm₂_mem] at hlift
      have hterm0 : (ostDigit 1 (k * ostQ 1 r) m₀ : ℝ) * (-(beta 1)) ^ ((r : ℤ) - (m₀ : ℤ)) = (beta 1) ^ (2 * s) := by
        rw [hd0, Nat.cast_one, one_mul, h2s, neg_zpow_two_mul]
      have hterm2 : (ostDigit 1 (k * ostQ 1 r) (m₀ + 2) : ℝ) * (-(beta 1)) ^ ((r : ℤ) - ((m₀ + 2 : ℕ) : ℤ)) = (beta 1) ^ (2 * s - 2) := by
        have he : (r : ℤ) - ((m₀ + 2 : ℕ) : ℤ) = 2 * (s - 1) := by push_cast; omega
        rw [hd2, Nat.cast_one, one_mul, he, neg_zpow_two_mul]; congr 1; ring
      have hR_lb : -((beta 1) ^ (2 * s - 4)) < ∑ i ∈ R, (ostDigit 1 (k * ostQ 1 r) i : ℝ) * (-(beta 1)) ^ ((r : ℤ) - (i : ℤ)) := by
        set R_odd := R.filter (fun i => Odd (i - m₀))
        have hR_ge : ∑ i ∈ R_odd, (ostDigit 1 (k * ostQ 1 r) i : ℝ) * (-(beta 1)) ^ ((r : ℤ) - (i : ℤ)) ≤
            ∑ i ∈ R, (ostDigit 1 (k * ostQ 1 r) i : ℝ) * (-(beta 1)) ^ ((r : ℤ) - (i : ℤ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi hnot => ?_
          rw [mem_filter] at hnot
          have hge_m₀ : m₀ ≤ i := by
            have hiS : i ∈ ostSupp 1 (k * ostQ 1 r) := mem_of_mem_erase (mem_of_mem_erase hi)
            exact Finset.min'_le _ _ hiS
          have hev_i : Even (i - m₀) := Nat.not_odd_iff_even.mp (fun ho => hnot ⟨hi, ho⟩)
          rcases hev_i with ⟨t, ht⟩
          have he : (r : ℤ) - (i : ℤ) = 2 * (s - (t : ℤ)) := by omega
          rw [he, neg_zpow_two_mul]
          exact mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hbpos.le _)
        have hR_odd_sub : R_odd ⊆ (range T).image (fun t => m₀ + 5 + 2 * t) := by
          intro i hi
          rw [mem_filter] at hi
          have hiS : i ∈ ostSupp 1 (k * ostQ 1 r) := mem_of_mem_erase (mem_of_mem_erase hi.1)
          have hge_m₀ : m₀ ≤ i := Finset.min'_le _ _ hiS
          have hi_lt_N : i < N := by
            by_contra hge; exact ((mem_ostSupp_iff ha).mp hiS) (hN_zero i (by omega))
          have hi_ne1 : i ≠ m₀ + 1 := fun h => by rw [h] at hiS; exact ((mem_ostSupp_iff ha).mp hiS) hd1
          have hi_ne3 : i ≠ m₀ + 3 := fun h => by rw [h] at hiS; exact ((mem_ostSupp_iff ha).mp hiS) hd3
          rcases hi.2 with ⟨t, ht⟩
          have ht_ge2 : 2 ≤ t := by omega
          rw [mem_image]
          exact ⟨t - 2, mem_range.mpr (by omega), by omega⟩
        have hneg_ub : ∑ i ∈ R_odd, (-((ostDigit 1 (k * ostQ 1 r) i : ℝ) * (-(beta 1)) ^ ((r : ℤ) - (i : ℤ)))) <
            (beta 1) ^ (2 * s - 4) := by
          have h1 : ∑ i ∈ R_odd, (-((ostDigit 1 (k * ostQ 1 r) i : ℝ) * (-(beta 1)) ^ ((r : ℤ) - (i : ℤ)))) ≤
              ∑ i ∈ (range T).image (fun t => m₀ + 5 + 2 * t),
                ((1 : ℝ) * (beta 1) ^ ((r : ℤ) - (i : ℤ))) := by
            calc _ ≤ ∑ i ∈ R_odd, ((1 : ℝ) * (beta 1) ^ ((r : ℤ) - (i : ℤ))) := by
                    refine Finset.sum_le_sum fun i hi => ?_
                    rw [mem_filter] at hi
                    have hiS : i ∈ ostSupp 1 (k * ostQ 1 r) := mem_of_mem_erase (mem_of_mem_erase hi.1)
                    have hge_m₀ : m₀ ≤ i := Finset.min'_le _ _ hiS
                    rcases hi.2 with ⟨t, ht⟩
                    have he : (r : ℤ) - (i : ℤ) = 2 * (s - (t : ℤ) - 1) + 1 := by omega
                    rw [he, neg_zpow_two_mul_add_one hbne, mul_neg, neg_neg]
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hadm.1 i) (zpow_nonneg hbpos.le _)
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hR_odd_sub (fun _ _ _ => by positivity)
          have h2 : ∑ i ∈ (range T).image (fun t => m₀ + 5 + 2 * t), ((1 : ℝ) * (beta 1) ^ ((r : ℤ) - (i : ℤ))) =
              ∑ t ∈ range T, (1 : ℝ) * (beta 1) ^ (-((5 - 2 * s) + 2 * (t : ℤ))) := by
            rw [Finset.sum_image (fun x _ y _ h => by omega)]
            refine Finset.sum_congr rfl fun t _ => ?_
            congr 2; push_cast; omega
          have h3 := ost_geom_parity_lt (a := 1) ha (5 - 2 * s) T
          have h4 : (beta 1) ^ (-((5 - 2 * s) - 1)) = (beta 1) ^ (2 * s - 4) := by congr 1; omega
          rw [h4] at h3
          simp only [Nat.cast_one] at h3
          linarith
        rw [Finset.sum_neg_distrib] at hneg_ub
        linarith
      rw [hterm0, hterm2] at hlift
      linarith
    have halg : (beta 1) ^ (2 * s) + (beta 1) ^ (2 * s - 2) - (beta 1) ^ (2 * s - 4) =
        2 * (beta 1) ^ (2 * s - 1) := by
      have he0 : 2 * s = (2 * s - 4) + 4 := by omega
      have he1 : 2 * s - 1 = (2 * s - 4) + 3 := by omega
      have he2 : 2 * s - 2 = (2 * s - 4) + 2 := by omega
      rw [he1, he2, he0, zpow_add₀ hbne, zpow_add₀ hbne, zpow_add₀ hbne,
          show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
          show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast, zpow_natCast]
      have h3 : (beta 1) ^ 3 = 2 * beta 1 + 1 := by nlinarith
      have h4 : (beta 1) ^ 4 = 3 * beta 1 + 2 := by nlinarith
      rw [h4, h3, hsq]; ring
    rw [h2s, ← halg]; exact hsum_ge
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hnot1, hnot2⟩
  set hpm := Nat.mul_pos hm (ostQ_pos ha r)
  set hp2m := Nat.mul_pos (by omega : 0 < 2 * m) (ostQ_pos ha r)
  have hlb1 := hrun_lb m hm hr_m hnot1
  have hlb2 := hrun_lb (2 * m) (by omega) hr hnot2
  have hsp1 := (lem_ostrowski_spans_b ha hm hr_m).2
  have hsp2 := (lem_ostrowski_spans_b ha (by omega : 1 ≤ 2 * m) hr).2
  by_cases hm1 : m = 1
  · subst hm1
    simp only [↓reduceIte] at hsp1
    rw [hsp1] at hlb1
    have hphi_lt2 : beta 1 < 2 := by nlinarith
    rw [zero_sub, zpow_neg_one, Nat.cast_one] at hlb1
    have := (div_lt_iff₀ hbpos).mp (by simpa [div_eq_mul_inv] using hlb1 : 2 / beta 1 < 1)
    linarith
  · simp only [hm1, ↓reduceIte] at hsp1
    simp only [show ¬(2 * m = 1) by omega, ↓reduceIte] at hsp2
    set s := ⌈(Real.log (m : ℝ) / Real.log (beta 1) - 1) / 2⌉
    have hm_ub : (m : ℝ) ≤ (beta 1) ^ (2 * s + 1) := by
      have h1 : (Real.log (m : ℝ) / Real.log (beta 1) - 1) / 2 ≤ (s : ℝ) := Int.le_ceil _
      have h2 : Real.log (m : ℝ) / Real.log (beta 1) ≤ 2 * (s : ℝ) + 1 := by linarith
      have h3 := (div_le_iff₀ hlogb).mp h2
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      rw [← Real.exp_log hm_pos, ← Real.exp_log (zpow_pos hbpos _), Real.log_zpow]
      exact Real.exp_le_exp.mpr (by push_cast; linarith)
    rw [hsp1] at hlb1
    have h4_gt_phi2 : (beta 1) ^ (2 : ℤ) < 4 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; nlinarith
    have h2m_gt : (beta 1) ^ (2 * s + 1) < ((2 * m : ℕ) : ℝ) := by
      have h1 : (beta 1) ^ (2 * s + 1) = (beta 1) ^ (2 : ℤ) * (beta 1) ^ (2 * s - 1) := by
        rw [← zpow_add₀ hbne]; congr 1; ring
      have h2 : (beta 1) ^ (2 : ℤ) * (beta 1) ^ (2 * s - 1) < 4 * (beta 1) ^ (2 * s - 1) :=
        mul_lt_mul_of_pos_right h4_gt_phi2 (zpow_pos hbpos _)
      push_cast; linarith
    set s' := ⌈(Real.log ((2 * m : ℕ) : ℝ) / Real.log (beta 1) - 1) / 2⌉
    have hs'_ge : s + 1 ≤ s' := by
      have hlog_gt : (2 * (s : ℝ) + 1) < Real.log ((2 * m : ℕ) : ℝ) / Real.log (beta 1) := by
        rw [lt_div_iff₀ hlogb]
        have h := Real.log_lt_log (zpow_pos hbpos _) h2m_gt
        rw [Real.log_zpow] at h; exact_mod_cast h
      have hgt_s : (s : ℝ) < (Real.log ((2 * m : ℕ) : ℝ) / Real.log (beta 1) - 1) / 2 := by linarith
      have hlt_s' : (s : ℝ) < (s' : ℝ) := lt_of_lt_of_le hgt_s (Int.le_ceil _)
      have : s < s' := by exact_mod_cast hlt_s'
      omega
    rw [hsp2] at hlb2
    have hpow_ge : (beta 1) ^ (2 * s + 1) ≤ (beta 1) ^ (2 * s' - 1) :=
      zpow_le_zpow_right₀ hb1.le (by omega)
    have h2m_le : ((2 * m : ℕ) : ℝ) ≤ 2 * (beta 1) ^ (2 * s + 1) := by push_cast; linarith
    linarith

/-- **Paper: D14 §4, Lemma `lem:ostrowski_spans` (Part (d): `a ≥ 2` Bottom-Digit Forcing)**:
For `a ≥ 2`, `s ≥ 1`, `m ∈ (β^{2s+1} - (3/4) β^{2s}, β^{2s+1} - (1/2) β^{2s})`, and `r > log_β m + 5`:
1. `r - ostMinSupp a (m * q_r) = 2 * s`,
2. `ostDigit a (m * q_r) (r - 2 * s) = a`,
3. `ostDigit a (m * q_r) (r - 2 * s + 2) ≤ a - 1`. -/
theorem lem_ostrowski_spans_d {a s m r : ℕ} (ha : 2 ≤ a) (hs : 1 ≤ s)
    (hm_lo : (beta a) ^ (2 * s + 1) - (3 / 4 : ℝ) * (beta a) ^ (2 * s) < (m : ℝ))
    (hm_hi : (m : ℝ) < (beta a) ^ (2 * s + 1) - (1 / 2 : ℝ) * (beta a) ^ (2 * s))
    (hr : Real.log (m : ℝ) / Real.log (beta a) + 5 < (r : ℝ)) :
    have ha1 : 1 ≤ a := by omega
    have hm1 : 1 ≤ m := by
      have hb2 := beta_gt_two_of_ge_two ha
      have hpow : (1 : ℝ) ≤ (beta a) ^ (2 * s) := one_le_pow₀ (by linarith)
      have h1 : (1 : ℝ) < (beta a) ^ (2 * s + 1) - (3 / 4 : ℝ) * (beta a) ^ (2 * s) := by
        rw [pow_succ]; nlinarith
      have : (1 : ℝ) < (m : ℝ) := lt_trans h1 hm_lo
      exact_mod_cast this.le
    let hpos : 0 < m * ostQ a r := Nat.mul_pos hm1 (ostQ_pos ha1 r)
    ((r : ℤ) - (ostMinSupp a (m * ostQ a r) ha1 hpos : ℤ) = 2 * (s : ℤ)) ∧
    ostDigit a (m * ostQ a r) (r - 2 * s) = a ∧
    ostDigit a (m * ostQ a r) (r - 2 * s + 2) ≤ a - 1 := by
  intro ha1 hm1 hpos
  have hb2 : 2 < beta a := beta_gt_two_of_ge_two ha
  have hb1 : 1 < beta a := by linarith
  have hbpos : 0 < beta a := by linarith
  have hbne : beta a ≠ 0 := hbpos.ne'
  have hlogb : 0 < Real.log (beta a) := Real.log_pos hb1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm2 : 2 ≤ m := by
    have hpow : (4 : ℝ) ≤ (beta a) ^ (2 * s) := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (beta a) ^ 2 := by nlinarith
        _ ≤ (beta a) ^ (2 * s) := pow_le_pow_right₀ hb1.le (by omega)
    have h1 : (2 : ℝ) < (beta a) ^ (2 * s + 1) - (3 / 4 : ℝ) * (beta a) ^ (2 * s) := by
      rw [pow_succ]; nlinarith
    have : (2 : ℝ) < (m : ℝ) := lt_trans h1 hm_lo
    have : 2 < m := by exact_mod_cast this
    omega
  have hL_eq : (r : ℤ) - (ostMinSupp a (m * ostQ a r) ha1 hpos : ℤ) = 2 * (s : ℤ) := by
    have hsp := (lem_ostrowski_spans_b ha1 hm1 hr).2
    simp only [show ¬(m = 1) by omega, ↓reduceIte] at hsp
    rw [hsp]
    have hm_gt_prev : (beta a) ^ (2 * s - 1) < (m : ℝ) := by
      have h1 : (beta a) ^ (2 * s - 1) < (beta a) ^ (2 * s + 1) - (3 / 4 : ℝ) * (beta a) ^ (2 * s) := by
        have he1 : (beta a) ^ (2 * s) = (beta a) ^ (2 * s - 1) * beta a := by
          rw [← pow_succ, show 2 * s - 1 + 1 = 2 * s by omega]
        have he2 : (beta a) ^ (2 * s + 1) = (beta a) ^ (2 * s - 1) * (beta a) ^ 2 := by
          rw [← pow_add, show 2 * s - 1 + 2 = 2 * s + 1 by omega]
        rw [he2, he1]
        have hpos' : 0 < (beta a) ^ (2 * s - 1) := pow_pos hbpos _
        nlinarith
      linarith
    have hm_lt_next : (m : ℝ) < (beta a) ^ (2 * s + 1) := by
      have hpos' : 0 < (beta a) ^ (2 * s) := pow_pos hbpos _
      linarith
    have hlog_lb : (2 * (s : ℝ) - 1) < Real.log (m : ℝ) / Real.log (beta a) := by
      rw [lt_div_iff₀ hlogb]
      have h := Real.log_lt_log (pow_pos hbpos _) hm_gt_prev
      rw [Real.log_pow] at h
      have hcast : ((2 * s - 1 : ℕ) : ℝ) = 2 * (s : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * s)]; push_cast; ring
      rw [hcast] at h; linarith
    have hlog_ub : Real.log (m : ℝ) / Real.log (beta a) < 2 * (s : ℝ) + 1 := by
      rw [div_lt_iff₀ hlogb]
      have h := Real.log_lt_log hm_pos hm_lt_next
      rw [Real.log_pow] at h
      push_cast at h; linarith
    have hceil : ⌈(Real.log (m : ℝ) / Real.log (beta a) - 1) / 2⌉ = (s : ℤ) := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    rw [hceil]
  set m₀ := ostMinSupp a (m * ostQ a r) ha1 hpos
  have hm₀_eq : m₀ = r - 2 * s := by omega
  have hr_ge : 2 * s ≤ r := by omega
  have hlift := ostGalois_mul_ostQ_lift ha1 hm1 hr
  have hadm := (ostDigit_admissible ha1 (m * ostQ a r)).2
  simp only [show ¬(a = 1) by omega, ↓reduceIte] at hadm
  obtain ⟨N, hN_zero, _⟩ := (ostDigit_spec ha1 (m * ostQ a r)).2
  set T := N + 1
  have hd_m₀ : ostDigit a (m * ostQ a r) m₀ = a := by
    by_contra hne
    have hle : ostDigit a (m * ostQ a r) m₀ ≤ a - 1 := by have := hadm.2.1 m₀; omega
    have hm_le_even : (m : ℝ) ≤ ∑ i ∈ (ostSupp a (m * ostQ a r)).filter (fun i => Even (i - m₀)),
        (ostDigit a (m * ostQ a r) i : ℝ) * (beta a) ^ ((r : ℤ) - (i : ℤ)) := by
      rw [hlift]
      have hsplit : ∑ i ∈ ostSupp a (m * ostQ a r),
            (ostDigit a (m * ostQ a r) i : ℝ) * (-(beta a)) ^ ((r : ℤ) - (i : ℤ)) =
          (∑ i ∈ (ostSupp a (m * ostQ a r)).filter (fun i => Even (i - m₀)),
            (ostDigit a (m * ostQ a r) i : ℝ) * (-(beta a)) ^ ((r : ℤ) - (i : ℤ))) +
          (∑ i ∈ (ostSupp a (m * ostQ a r)).filter (fun i => ¬Even (i - m₀)),
            (ostDigit a (m * ostQ a r) i : ℝ) * (-(beta a)) ^ ((r : ℤ) - (i : ℤ))) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit]
      have hodd_le0 : ∑ i ∈ (ostSupp a (m * ostQ a r)).filter (fun i => ¬Even (i - m₀)),
            (ostDigit a (m * ostQ a r) i : ℝ) * (-(beta a)) ^ ((r : ℤ) - (i : ℤ)) ≤ 0 := by
        refine Finset.sum_nonpos fun i hi => ?_
        rw [mem_filter] at hi
        have hge_m₀ : m₀ ≤ i := Finset.min'_le _ _ hi.1
        have hodd_i : Odd (i - m₀) := Nat.not_even_iff_odd.mp hi.2
        rcases hodd_i with ⟨t, ht⟩
        have he : (r : ℤ) - (i : ℤ) = 2 * ((s : ℤ) - (t : ℤ) - 1) + 1 := by omega
        rw [he, neg_zpow_two_mul_add_one hbne, mul_neg]
        exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hbpos.le _))
      have heven_eq : ∑ i ∈ (ostSupp a (m * ostQ a r)).filter (fun i => Even (i - m₀)),
            (ostDigit a (m * ostQ a r) i : ℝ) * (-(beta a)) ^ ((r : ℤ) - (i : ℤ)) =
          ∑ i ∈ (ostSupp a (m * ostQ a r)).filter (fun i => Even (i - m₀)),
            (ostDigit a (m * ostQ a r) i : ℝ) * (beta a) ^ ((r : ℤ) - (i : ℤ)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [mem_filter] at hi
        have hge_m₀ : m₀ ≤ i := Finset.min'_le _ _ hi.1
        rcases hi.2 with ⟨t, ht⟩
        have he : (r : ℤ) - (i : ℤ) = 2 * ((s : ℤ) - (t : ℤ)) := by omega
        rw [he, neg_zpow_two_mul]
      linarith
    set Ev := (ostSupp a (m * ostQ a r)).filter (fun i => Even (i - m₀))
    have hm₀_Ev : m₀ ∈ Ev := mem_filter.mpr ⟨Finset.min'_mem _ (ostSupp_nonempty ha1 hpos), by simp⟩
    rw [← Finset.add_sum_erase _ _ hm₀_Ev] at hm_le_even
    have htail_sub : Ev.erase m₀ ⊆ (range T).image (fun t => m₀ + 2 + 2 * t) := by
      intro i hi
      rw [mem_erase, mem_filter] at hi
      have hge_m₀ : m₀ ≤ i := Finset.min'_le _ _ hi.2.1
      have hi_lt_N : i < N := by
        by_contra hge; exact ((mem_ostSupp_iff ha1).mp hi.2.1) (hN_zero i (by omega))
      rcases hi.2.2 with ⟨t, ht⟩
      have ht_ge1 : 1 ≤ t := by omega
      rw [mem_image]; exact ⟨t - 1, mem_range.mpr (by omega), by omega⟩
    have htail_lt : ∑ i ∈ Ev.erase m₀, (ostDigit a (m * ostQ a r) i : ℝ) * (beta a) ^ ((r : ℤ) - (i : ℤ)) <
        (beta a) ^ (2 * (s : ℤ) - 1) := by
      calc _ ≤ ∑ i ∈ Ev.erase m₀, (a : ℝ) * (beta a) ^ ((r : ℤ) - (i : ℤ)) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hadm.2.1 i) (zpow_nonneg hbpos.le _)
        _ ≤ ∑ i ∈ (range T).image (fun t => m₀ + 2 + 2 * t), (a : ℝ) * (beta a) ^ ((r : ℤ) - (i : ℤ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg htail_sub (fun _ _ _ => by positivity)
        _ = ∑ t ∈ range T, (a : ℝ) * (beta a) ^ (-((2 - 2 * (s : ℤ)) + 2 * (t : ℤ))) := by
              rw [Finset.sum_image (fun x _ y _ h => by omega)]
              refine Finset.sum_congr rfl fun t _ => ?_
              congr 2; push_cast; omega
        _ < (beta a) ^ (-((2 - 2 * (s : ℤ)) - 1)) := ost_geom_parity_lt ha1 (2 - 2 * (s : ℤ)) T
        _ = (beta a) ^ (2 * (s : ℤ) - 1) := by congr 1; omega
    have hfirst_le : (ostDigit a (m * ostQ a r) m₀ : ℝ) * (beta a) ^ ((r : ℤ) - (m₀ : ℤ)) ≤
        ((a : ℝ) - 1) * (beta a) ^ (2 * (s : ℤ)) := by
      have hcast : (ostDigit a (m * ostQ a r) m₀ : ℝ) ≤ (a : ℝ) - 1 := by
        have h1 : (ostDigit a (m * ostQ a r) m₀ : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast hle
        rwa [Nat.cast_sub ha1, Nat.cast_one] at h1
      rw [hL_eq]
      exact mul_le_mul_of_nonneg_right hcast (zpow_nonneg hbpos.le _)
    have halg : ((a : ℝ) - 1) * (beta a) ^ (2 * (s : ℤ)) + (beta a) ^ (2 * (s : ℤ) - 1) =
        (beta a) ^ (2 * s + 1) - (beta a) ^ (2 * s) := by
      have h1 : (beta a) ^ (2 * (s : ℤ)) = (beta a) ^ (2 * s) := by
        rw [show 2 * (s : ℤ) = ((2 * s : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      have h2 : (beta a) ^ (2 * (s : ℤ) - 1) = (beta a)⁻¹ * (beta a) ^ (2 * s) := by
        rw [show 2 * (s : ℤ) - 1 = -1 + ((2 * s : ℕ) : ℤ) by push_cast; omega, zpow_add₀ hbne, zpow_neg_one, zpow_natCast]
      rw [h1, h2, pow_succ]
      have hbi := beta_sub_inv ha1
      nlinarith
    have hpos_b2s : 0 < (beta a) ^ (2 * s) := pow_pos hbpos _
    linarith
  have hd_m2 : ostDigit a (m * ostQ a r) (m₀ + 2) ≤ a - 1 := by
    by_contra hgt
    have h2eq : ostDigit a (m * ostQ a r) (m₀ + 2) = a := by have := hadm.2.1 (m₀ + 2); omega
    have h1eq : ostDigit a (m * ostQ a r) (m₀ + 1) = 0 := hadm.2.2 (m₀ + 1) h2eq
    have hm₀_mem : m₀ ∈ ostSupp a (m * ostQ a r) := (mem_ostSupp_iff ha1).mpr (by omega)
    have hm₂_mem : m₀ + 2 ∈ (ostSupp a (m * ostQ a r)).erase m₀ :=
      mem_erase.mpr ⟨by omega, (mem_ostSupp_iff ha1).mpr (by omega)⟩
    set R := ((ostSupp a (m * ostQ a r)).erase m₀).erase (m₀ + 2)
    rw [← Finset.add_sum_erase _ _ hm₀_mem, ← Finset.add_sum_erase _ _ hm₂_mem] at hlift
    have hterm0 : (ostDigit a (m * ostQ a r) m₀ : ℝ) * (-(beta a)) ^ ((r : ℤ) - (m₀ : ℤ)) =
        (a : ℝ) * (beta a) ^ (2 * s) := by
      rw [hd_m₀, hL_eq, neg_zpow_two_mul, show 2 * (s : ℤ) = ((2 * s : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have hterm2 : (ostDigit a (m * ostQ a r) (m₀ + 2) : ℝ) * (-(beta a)) ^ ((r : ℤ) - ((m₀ + 2 : ℕ) : ℤ)) =
        (a : ℝ) * (beta a) ^ (2 * (s : ℤ) - 2) := by
      have he : (r : ℤ) - ((m₀ + 2 : ℕ) : ℤ) = 2 * ((s : ℤ) - 1) := by push_cast; omega
      rw [h2eq, he, neg_zpow_two_mul]; congr 2; ring
    have hR_lb : -((beta a) ^ (2 * (s : ℤ) - 2)) <
        ∑ i ∈ R, (ostDigit a (m * ostQ a r) i : ℝ) * (-(beta a)) ^ ((r : ℤ) - (i : ℤ)) := by
      set R_odd := R.filter (fun i => Odd (i - m₀))
      have hR_ge : ∑ i ∈ R_odd, (ostDigit a (m * ostQ a r) i : ℝ) * (-(beta a)) ^ ((r : ℤ) - (i : ℤ)) ≤
          ∑ i ∈ R, (ostDigit a (m * ostQ a r) i : ℝ) * (-(beta a)) ^ ((r : ℤ) - (i : ℤ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi hnot => ?_
        rw [mem_filter] at hnot
        have hiS : i ∈ ostSupp a (m * ostQ a r) := mem_of_mem_erase (mem_of_mem_erase hi)
        have hge_m₀ : m₀ ≤ i := Finset.min'_le _ _ hiS
        have hev_i : Even (i - m₀) := Nat.not_odd_iff_even.mp (fun ho => hnot ⟨hi, ho⟩)
        rcases hev_i with ⟨t, ht⟩
        have he : (r : ℤ) - (i : ℤ) = 2 * ((s : ℤ) - (t : ℤ)) := by omega
        rw [he, neg_zpow_two_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hbpos.le _)
      have hR_odd_sub : R_odd ⊆ (range T).image (fun t => m₀ + 3 + 2 * t) := by
        intro i hi
        rw [mem_filter] at hi
        have hiS : i ∈ ostSupp a (m * ostQ a r) := mem_of_mem_erase (mem_of_mem_erase hi.1)
        have hge_m₀ : m₀ ≤ i := Finset.min'_le _ _ hiS
        have hi_lt_N : i < N := by
          by_contra hge; exact ((mem_ostSupp_iff ha1).mp hiS) (hN_zero i (by omega))
        have hi_ne1 : i ≠ m₀ + 1 := fun h => by rw [h] at hiS; exact ((mem_ostSupp_iff ha1).mp hiS) h1eq
        rcases hi.2 with ⟨t, ht⟩
        have ht_ge1 : 1 ≤ t := by omega
        rw [mem_image]; exact ⟨t - 1, mem_range.mpr (by omega), by omega⟩
      have hneg_ub : ∑ i ∈ R_odd, (-((ostDigit a (m * ostQ a r) i : ℝ) * (-(beta a)) ^ ((r : ℤ) - (i : ℤ)))) <
          (beta a) ^ (2 * (s : ℤ) - 2) := by
        calc _ ≤ ∑ i ∈ R_odd, (a : ℝ) * (beta a) ^ ((r : ℤ) - (i : ℤ)) := by
                refine Finset.sum_le_sum fun i hi => ?_
                rw [mem_filter] at hi
                have hiS : i ∈ ostSupp a (m * ostQ a r) := mem_of_mem_erase (mem_of_mem_erase hi.1)
                have hge_m₀ : m₀ ≤ i := Finset.min'_le _ _ hiS
                rcases hi.2 with ⟨t, ht⟩
                have he : (r : ℤ) - (i : ℤ) = 2 * ((s : ℤ) - (t : ℤ) - 1) + 1 := by omega
                rw [he, neg_zpow_two_mul_add_one hbne, mul_neg, neg_neg]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hadm.2.1 i) (zpow_nonneg hbpos.le _)
          _ ≤ ∑ i ∈ (range T).image (fun t => m₀ + 3 + 2 * t), (a : ℝ) * (beta a) ^ ((r : ℤ) - (i : ℤ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hR_odd_sub (fun _ _ _ => by positivity)
          _ = ∑ t ∈ range T, (a : ℝ) * (beta a) ^ (-((3 - 2 * (s : ℤ)) + 2 * (t : ℤ))) := by
                rw [Finset.sum_image (fun x _ y _ h => by omega)]
                refine Finset.sum_congr rfl fun t _ => ?_
                congr 2; push_cast; omega
          _ < (beta a) ^ (-((3 - 2 * (s : ℤ)) - 1)) := ost_geom_parity_lt ha1 (3 - 2 * (s : ℤ)) T
          _ = (beta a) ^ (2 * (s : ℤ) - 2) := by congr 1; omega
      rw [Finset.sum_neg_distrib] at hneg_ub; linarith
    have hgt : (beta a) ^ (2 * s + 1) - (1 / 2 : ℝ) * (beta a) ^ (2 * s) < (m : ℝ) := by
      have ha_eq : (a : ℝ) = beta a - (beta a)⁻¹ := (beta_sub_inv ha1).symm
      have hbi : (beta a)⁻¹ < 1 / 2 := beta_inv_lt_half_of_ge_two ha
      have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      have hpos2 : 0 ≤ ((a : ℝ) - 1) * (beta a) ^ (2 * (s : ℤ) - 2) :=
        mul_nonneg (by linarith) (zpow_nonneg hbpos.le _)
      have hpos_b2s : 0 < (beta a) ^ (2 * s) := pow_pos hbpos _
      rw [hterm0, hterm2] at hlift
      rw [pow_succ]
      nlinarith
    linarith
  rw [← hm₀_eq]; exact ⟨hL_eq, hd_m₀, hd_m2⟩

/-! ## 4. Greedy Threshold `k`-Cube Isolation (`lem:ostrowski_kcube_iso`) and Pair Isolation (`lem:ostrowski_pair_iso`) -/

/-- Helper: existence of a good multiplier `b_mult` for any `a ≥ 1`, `p₂ ≥ 2` such that for all
sufficiently large `r'`, `b_mult * p₂ * q_{r'}` has `ε_{m₀} = a` and `ε_{m₀ + 2} ≤ a - 1`
(with `L_bot := r' - m₀` constant in `r'`). -/
lemma exists_ostrowski_bmult {a p₂ : ℕ} (ha : 1 ≤ a) (hp₂ : 2 ≤ p₂) :
    ∃ b_mult L_bot R₀ : ℕ, ∃ hb : 1 ≤ b_mult,
      ∀ r' ≥ R₀,
        have hpos : 0 < (b_mult * p₂) * ostQ a r' := Nat.mul_pos (Nat.mul_pos hb (by omega)) (ostQ_pos ha r')
        ((r' : ℤ) - (ostMinSupp a ((b_mult * p₂) * ostQ a r') ha hpos : ℤ) = (L_bot : ℤ)) ∧
        ostDigit a ((b_mult * p₂) * ostQ a r') (r' - L_bot) = a ∧
        ostDigit a ((b_mult * p₂) * ostQ a r') (r' - L_bot + 2) ≤ a - 1 ∧
        ∀ p₁ : ℕ, 1 ≤ p₁ → p₁ < p₂ →
          ∀ i < r' - L_bot, ostDigit a ((b_mult * p₁) * ostQ a r') i = 0 := by
  have hb1 : 1 < beta a := beta_gt_one ha
  have hbpos : 0 < beta a := by linarith
  have hlogb : 0 < Real.log (beta a) := Real.log_pos hb1
  by_cases h1 : a = 1
  · subst h1
    set R₀ := Int.toNat ⌈Real.log ((2 * p₂ : ℕ) : ℝ) / Real.log (beta 1) + 6⌉ + 2
    have hR₀_gt : Real.log ((2 * p₂ : ℕ) : ℝ) / Real.log (beta 1) + 5 < (R₀ : ℝ) := by
      have h1 : Real.log ((2 * p₂ : ℕ) : ℝ) / Real.log (beta 1) + 6 ≤
          (⌈Real.log ((2 * p₂ : ℕ) : ℝ) / Real.log (beta 1) + 6⌉ : ℝ) := Int.le_ceil _
      have h2 : (⌈Real.log ((2 * p₂ : ℕ) : ℝ) / Real.log (beta 1) + 6⌉ : ℝ) ≤ (R₀ : ℝ) := by
        have h3 : ⌈Real.log ((2 * p₂ : ℕ) : ℝ) / Real.log (beta 1) + 6⌉ ≤ (R₀ : ℤ) := by
          dsimp [R₀]; omega
        exact_mod_cast h3
      linarith
    have hshift_eq : ∀ (m r₁ r₂ : ℕ) (hm : 1 ≤ m),
        Real.log (m : ℝ) / Real.log (beta 1) + 5 < (r₁ : ℝ) → r₁ ≤ r₂ →
        ∀ t : ℕ, ostDigit 1 (m * ostQ 1 r₂) (r₂ - r₁ + t) = ostDigit 1 (m * ostQ 1 r₁) t := by
      intro m r₁ r₂ hm hr₁ hr12
      set Δ := r₂ - r₁
      let d' : ℕ → ℕ := fun j => if j < Δ then 0 else ostDigit 1 (m * ostQ 1 r₁) (j - Δ)
      obtain ⟨N₁, hN₁_zero, hN₁_sum⟩ := (ostDigit_spec ha (m * ostQ 1 r₁)).2
      have hd'_zero : ∀ j ≥ N₁ + Δ, d' j = 0 := fun j hj => by
        dsimp [d']; split_ifs with h
        · rfl
        · exact hN₁_zero (j - Δ) (by omega)
      have hd'_adm : IsOstrowskiAdmissible 1 d' := by
        refine ⟨⟨N₁ + Δ, hd'_zero⟩, ?_⟩
        have hadm := (ostDigit_admissible ha (m * ostQ 1 r₁)).2
        simp only [↓reduceIte] at hadm ⊢
        refine ⟨fun i => by dsimp [d']; split_ifs <;> [omega; exact hadm.1 _], fun i hi => ?_⟩
        dsimp [d'] at hi ⊢
        by_cases hlt : i < Δ
        · rw [if_pos hlt] at hi; omega
        · rw [if_neg hlt] at hi
          rw [if_neg (by omega), show i + 1 - Δ = (i - Δ) + 1 by omega]
          exact hadm.2 (i - Δ) hi
      have hsum_d' : ∑ j ∈ range (N₁ + Δ), d' j * ostQ 1 j = m * ostQ 1 r₂ := by
        have hlift1 := ostGalois_mul_ostQ_lift ha hm hr₁
        have hsum_shift : ∑ j ∈ range (N₁ + Δ), d' j * ostQ 1 j =
            ∑ i ∈ range N₁, ostDigit 1 (m * ostQ 1 r₁) i * ostQ 1 (i + Δ) := by
          rw [add_comm N₁ Δ, Finset.sum_range_add]
          have h0 : ∑ j ∈ range Δ, d' j * ostQ 1 j = 0 :=
            Finset.sum_eq_zero fun j hj => by dsimp [d']; rw [if_pos (mem_range.mp hj), zero_mul]
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [d']; rw [if_neg (by omega), show Δ + i - Δ = i by omega, add_comm Δ i]
        rw [hsum_shift]
        have hneg_eq : ∑ i ∈ range N₁, (ostDigit 1 (m * ostQ 1 r₁) i : ℝ) * (-(beta 1)) ^ (-((i + sigma 1 : ℕ) : ℤ)) =
            (m : ℝ) * (-(beta 1)) ^ (-((r₁ + sigma 1 : ℕ) : ℤ)) := by
          have h1 : ∑ i ∈ range N₁, (ostDigit 1 (m * ostQ 1 r₁) i : ℝ) * (-(beta 1)) ^ (-((i + sigma 1 : ℕ) : ℤ)) =
              ostGalois 1 (m * ostQ 1 r₁) := by
            unfold ostGalois; symm
            refine Finset.sum_subset ?_ fun i _ hnot => ?_
            · intro i hi; rw [mem_ostSupp_iff ha] at hi; rw [mem_range]
              by_contra hge; exact hi (hN₁_zero i (by omega))
            · rw [mem_ostSupp_iff ha, not_not] at hnot; rw [hnot]; simp
          rw [h1]
          have hne1 : -(beta 1) ≠ 0 := neg_ne_zero.mpr hbpos.ne'
          calc ostGalois 1 (m * ostQ 1 r₁)
              = (∑ i ∈ ostSupp 1 (m * ostQ 1 r₁), (ostDigit 1 (m * ostQ 1 r₁) i : ℝ) * (-(beta 1)) ^ ((r₁ : ℤ) - (i : ℤ))) *
                (-(beta 1)) ^ (-((r₁ + sigma 1 : ℕ) : ℤ)) := by
                  unfold ostGalois; rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [mul_assoc, ← zpow_add₀ hne1]; congr 2; push_cast; omega
            _ = (m : ℝ) * (-(beta 1)) ^ (-((r₁ + sigma 1 : ℕ) : ℤ)) := by rw [← hlift1]
        have hpos_eq : ∑ i ∈ range N₁, (ostDigit 1 (m * ostQ 1 r₁) i : ℝ) * (beta 1) ^ (i + sigma 1) =
            (m : ℝ) * (beta 1) ^ (r₁ + sigma 1) := by
          have hbin_sum : (∑ i ∈ range N₁, (ostDigit 1 (m * ostQ 1 r₁) i : ℝ) * (ostQ 1 i : ℝ)) * (beta 1 + (beta 1)⁻¹) =
              (∑ i ∈ range N₁, (ostDigit 1 (m * ostQ 1 r₁) i : ℝ) * (beta 1) ^ (i + sigma 1)) -
              (∑ i ∈ range N₁, (ostDigit 1 (m * ostQ 1 r₁) i : ℝ) * (-(beta 1)) ^ (-((i + sigma 1 : ℕ) : ℤ))) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_assoc, ostQ_binet ha i]; ring
          have hlhs : (∑ i ∈ range N₁, (ostDigit 1 (m * ostQ 1 r₁) i : ℝ) * (ostQ 1 i : ℝ)) = (m : ℝ) * (ostQ 1 r₁ : ℝ) := by
            exact_mod_cast hN₁_sum
          rw [hlhs, mul_assoc, ostQ_binet ha r₁, hneg_eq] at hbin_sum
          linarith
        have hreal : ((∑ i ∈ range N₁, ostDigit 1 (m * ostQ 1 r₁) i * ostQ 1 (i + Δ) : ℕ) : ℝ) * (beta 1 + (beta 1)⁻¹) =
            ((m * ostQ 1 r₂ : ℕ) : ℝ) * (beta 1 + (beta 1)⁻¹) := by
          push_cast
          rw [Finset.sum_mul, mul_assoc (m : ℝ), ostQ_binet ha r₂]
          have hr2 : r₁ + Δ = r₂ := by omega
          have hne1 : -(beta 1) ≠ 0 := neg_ne_zero.mpr hbpos.ne'
          calc ∑ i ∈ range N₁, (ostDigit 1 (m * ostQ 1 r₁) i : ℝ) * (ostQ 1 (i + Δ) : ℝ) * (beta 1 + (beta 1)⁻¹)
              = ∑ i ∈ range N₁, ((ostDigit 1 (m * ostQ 1 r₁) i : ℝ) * (beta 1) ^ (i + sigma 1) * (beta 1) ^ Δ -
                  (ostDigit 1 (m * ostQ 1 r₁) i : ℝ) * (-(beta 1)) ^ (-((i + sigma 1 : ℕ) : ℤ)) * (-(beta 1)) ^ (-(Δ : ℤ))) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [mul_assoc, ostQ_binet ha (i + Δ), mul_sub]
                congr 1
                · rw [show i + Δ + sigma 1 = (i + sigma 1) + Δ by omega, pow_add]; ring
                · rw [show -((i + Δ + sigma 1 : ℕ) : ℤ) = -((i + sigma 1 : ℕ) : ℤ) + -(Δ : ℤ) by push_cast; omega,
                      zpow_add₀ hne1]; ring
            _ = (∑ i ∈ range N₁, (ostDigit 1 (m * ostQ 1 r₁) i : ℝ) * (beta 1) ^ (i + sigma 1)) * (beta 1) ^ Δ -
                (∑ i ∈ range N₁, (ostDigit 1 (m * ostQ 1 r₁) i : ℝ) * (-(beta 1)) ^ (-((i + sigma 1 : ℕ) : ℤ))) * (-(beta 1)) ^ (-(Δ : ℤ)) := by
                rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
            _ = (m : ℝ) * (beta 1) ^ (r₁ + sigma 1) * (beta 1) ^ Δ -
                (m : ℝ) * (-(beta 1)) ^ (-((r₁ + sigma 1 : ℕ) : ℤ)) * (-(beta 1)) ^ (-(Δ : ℤ)) := by
                rw [hpos_eq, hneg_eq]
            _ = (m : ℝ) * ((beta 1) ^ (r₂ + sigma 1) - (-(beta 1)) ^ (-((r₂ + sigma 1 : ℕ) : ℤ))) := by
                rw [mul_assoc (m : ℝ), ← pow_add, show r₁ + sigma 1 + Δ = r₂ + sigma 1 by omega,
                    mul_assoc (m : ℝ), ← zpow_add₀ hne1,
                    show -((r₁ + sigma 1 : ℕ) : ℤ) + -(Δ : ℤ) = -((r₂ + sigma 1 : ℕ) : ℤ) by push_cast; omega]; ring
        have hcpos : 0 < beta 1 + (beta 1)⁻¹ := by positivity
        have heq_r : ((∑ i ∈ range N₁, ostDigit 1 (m * ostQ 1 r₁) i * ostQ 1 (i + Δ) : ℕ) : ℝ) = ((m * ostQ 1 r₂ : ℕ) : ℝ) :=
          mul_right_cancel₀ hcpos.ne' hreal
        exact_mod_cast heq_r
      have hdig := ostDigit_eq_of_admissible ha hd'_adm hd'_zero hsum_d'
      intro t
      rw [hdig]; dsimp [d']; rw [if_neg (by omega), show Δ + t - Δ = t by omega]
    rcases lem_ostrowski_spans_c (m := p₂) (r := R₀) (by omega) hR₀_gt with h1ok | h2ok
    · have hrp2 : Real.log (p₂ : ℝ) / Real.log (beta 1) + 5 < (R₀ : ℝ) := by
        have h1 : Real.log (p₂ : ℝ) ≤ Real.log ((2 * p₂ : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < p₂)) (by exact_mod_cast (by omega : p₂ ≤ 2 * p₂))
        have h2 := div_le_div_of_nonneg_right h1 hlogb.le
        linarith
      set L_bot := Int.toNat (2 * ⌈(Real.log (p₂ : ℝ) / Real.log (beta 1) - 1) / 2⌉)
      have hL_nonneg : 0 ≤ 2 * ⌈(Real.log (p₂ : ℝ) / Real.log (beta 1) - 1) / 2⌉ := by
        have hlog_ge : 0 ≤ (Real.log (p₂ : ℝ) / Real.log (beta 1) - 1) / 2 := by
          have h2gt : beta 1 < (p₂ : ℝ) := by
            have hsq : (beta 1) ^ 2 = beta 1 + 1 := by simpa using beta_sq (a := 1)
            have : (2 : ℝ) ≤ p₂ := by exact_mod_cast hp₂
            nlinarith
          have : 1 < Real.log (p₂ : ℝ) / Real.log (beta 1) := by
            rw [one_lt_div hlogb]; exact Real.log_lt_log hbpos h2gt
          linarith
        have : 0 ≤ ⌈(Real.log (p₂ : ℝ) / Real.log (beta 1) - 1) / 2⌉ := Int.ceil_nonneg hlog_ge
        omega
      refine ⟨1, L_bot, R₀, le_rfl, fun r' hr' => ?_⟩
      intro hpos
      have hr'_p2 : Real.log ((1 * p₂ : ℕ) : ℝ) / Real.log (beta 1) + 5 < (r' : ℝ) := by
        have hR' : (R₀ : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'
        rw [one_mul]; linarith
      have hsp := (lem_ostrowski_spans_b ha (by omega : 1 ≤ 1 * p₂) hr'_p2).2
      simp only [show ¬(1 * p₂ = 1) by omega, ↓reduceIte] at hsp
      have hL_eq : (r' : ℤ) - (ostMinSupp 1 ((1 * p₂) * ostQ 1 r') ha hpos : ℤ) = (L_bot : ℤ) := by
        rw [hsp]; simp only [one_mul]; exact (Int.toNat_of_nonneg hL_nonneg).symm
      have hm₀_eq : ostMinSupp 1 ((1 * p₂) * ostQ 1 r') ha hpos = r' - L_bot := by omega
      have hmin_R0 := (lem_ostrowski_spans_b ha (by omega : 1 ≤ p₂) hrp2).2
      simp only [show ¬(p₂ = 1) by omega, ↓reduceIte] at hmin_R0
      have hm₀_R0 : ostMinSupp 1 (p₂ * ostQ 1 R₀) ha (Nat.mul_pos (by omega) (ostQ_pos ha R₀)) = R₀ - L_bot := by
        have : (L_bot : ℤ) = 2 * ⌈(Real.log (p₂ : ℝ) / Real.log (beta 1) - 1) / 2⌉ := Int.toNat_of_nonneg hL_nonneg
        omega
      refine ⟨hL_eq, ?_, ?_, ?_⟩
      · have hpos_d := ostDigit_minSupp_pos ha hpos
        have hadm := (ostDigit_admissible ha ((1 * p₂) * ostQ 1 r')).2
        simp only [↓reduceIte] at hadm
        have := hadm.1 (ostMinSupp 1 ((1 * p₂) * ostQ 1 r') ha hpos)
        rw [← hm₀_eq]; omega
      · simp only [Nat.sub_self, Nat.le_zero, one_mul]
        have hsh := hshift_eq p₂ R₀ r' (by omega) hrp2 hr' (R₀ - L_bot + 2)
        have heq_idx : r' - R₀ + (R₀ - L_bot + 2) = r' - L_bot + 2 := by omega
        rw [heq_idx] at hsh; rw [hsh, ← hm₀_R0]; exact h1ok
      · intro p₁ hp₁ hp12 i hi
        have hr'_p1 : Real.log ((1 * p₁ : ℕ) : ℝ) / Real.log (beta 1) + 5 < (r' : ℝ) := by
          have h1 : Real.log ((1 * p₁ : ℕ) : ℝ) ≤ Real.log ((1 * p₂ : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < 1 * p₁)) (by exact_mod_cast (by omega : 1 * p₁ ≤ 1 * p₂))
          linarith [div_le_div_of_nonneg_right h1 hlogb.le]
        have hpos1 : 0 < (1 * p₁) * ostQ 1 r' := Nat.mul_pos (by omega) (ostQ_pos ha r')
        have hsp1 := (lem_ostrowski_spans_b ha (by omega : 1 ≤ 1 * p₁) hr'_p1).2
        have hL1_le : (r' : ℤ) - (ostMinSupp 1 ((1 * p₁) * ostQ 1 r') ha hpos1 : ℤ) ≤ (L_bot : ℤ) := by
          rw [hsp1]
          split_ifs with hp1_1
          · omega
          · have h1 : Real.log ((1 * p₁ : ℕ) : ℝ) ≤ Real.log (p₂ : ℝ) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < 1 * p₁)) (by exact_mod_cast (by omega : 1 * p₁ ≤ p₂))
            have h2 := div_le_div_of_nonneg_right h1 hlogb.le
            have h3 : ⌈(Real.log ((1 * p₁ : ℕ) : ℝ) / Real.log (beta 1) - 1) / 2⌉ ≤
                ⌈(Real.log (p₂ : ℝ) / Real.log (beta 1) - 1) / 2⌉ := Int.ceil_mono (by linarith)
            have h4 : (L_bot : ℤ) = 2 * ⌈(Real.log (p₂ : ℝ) / Real.log (beta 1) - 1) / 2⌉ := Int.toNat_of_nonneg hL_nonneg
            omega
        exact ostDigit_lt_minSupp ha hpos1 (by omega)
    · set L_bot := Int.toNat (2 * ⌈(Real.log ((2 * p₂ : ℕ) : ℝ) / Real.log (beta 1) - 1) / 2⌉)
      have hL_nonneg : 0 ≤ 2 * ⌈(Real.log ((2 * p₂ : ℕ) : ℝ) / Real.log (beta 1) - 1) / 2⌉ := by
        have hlog_ge : 0 ≤ (Real.log ((2 * p₂ : ℕ) : ℝ) / Real.log (beta 1) - 1) / 2 := by
          have h2gt : beta 1 < ((2 * p₂ : ℕ) : ℝ) := by
            have hsq : (beta 1) ^ 2 = beta 1 + 1 := by simpa using beta_sq (a := 1)
            have : (4 : ℝ) ≤ (2 * p₂ : ℕ) := by exact_mod_cast (by omega : 4 ≤ 2 * p₂)
            nlinarith
          have : 1 < Real.log ((2 * p₂ : ℕ) : ℝ) / Real.log (beta 1) := by
            rw [one_lt_div hlogb]; exact Real.log_lt_log hbpos h2gt
          linarith
        have : 0 ≤ ⌈(Real.log ((2 * p₂ : ℕ) : ℝ) / Real.log (beta 1) - 1) / 2⌉ := Int.ceil_nonneg hlog_ge
        omega
      refine ⟨2, L_bot, R₀, by omega, fun r' hr' => ?_⟩
      intro hpos
      have hr'_p2 : Real.log ((2 * p₂ : ℕ) : ℝ) / Real.log (beta 1) + 5 < (r' : ℝ) := by
        have hR' : (R₀ : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'
        linarith
      have hsp := (lem_ostrowski_spans_b ha (by omega : 1 ≤ 2 * p₂) hr'_p2).2
      simp only [show ¬(2 * p₂ = 1) by omega, ↓reduceIte] at hsp
      have hL_eq : (r' : ℤ) - (ostMinSupp 1 ((2 * p₂) * ostQ 1 r') ha hpos : ℤ) = (L_bot : ℤ) := by
        rw [hsp]; exact (Int.toNat_of_nonneg hL_nonneg).symm
      have hm₀_eq : ostMinSupp 1 ((2 * p₂) * ostQ 1 r') ha hpos = r' - L_bot := by omega
      have hmin_R0 := (lem_ostrowski_spans_b ha (by omega : 1 ≤ 2 * p₂) hR₀_gt).2
      simp only [show ¬(2 * p₂ = 1) by omega, ↓reduceIte] at hmin_R0
      have hm₀_R0 : ostMinSupp 1 ((2 * p₂) * ostQ 1 R₀) ha (Nat.mul_pos (by omega) (ostQ_pos ha R₀)) = R₀ - L_bot := by
        have : (L_bot : ℤ) = 2 * ⌈(Real.log ((2 * p₂ : ℕ) : ℝ) / Real.log (beta 1) - 1) / 2⌉ := Int.toNat_of_nonneg hL_nonneg
        omega
      refine ⟨hL_eq, ?_, ?_, ?_⟩
      · have hpos_d := ostDigit_minSupp_pos ha hpos
        have hadm := (ostDigit_admissible ha ((2 * p₂) * ostQ 1 r')).2
        simp only [↓reduceIte] at hadm
        have := hadm.1 (ostMinSupp 1 ((2 * p₂) * ostQ 1 r') ha hpos)
        rw [← hm₀_eq]; omega
      · simp only [Nat.sub_self, Nat.le_zero]
        have hsh := hshift_eq (2 * p₂) R₀ r' (by omega) hR₀_gt hr' (R₀ - L_bot + 2)
        have heq_idx : r' - R₀ + (R₀ - L_bot + 2) = r' - L_bot + 2 := by omega
        rw [heq_idx] at hsh; rw [hsh, ← hm₀_R0]; exact h2ok
      · intro p₁ hp₁ hp12 i hi
        have hr'_p1 : Real.log ((2 * p₁ : ℕ) : ℝ) / Real.log (beta 1) + 5 < (r' : ℝ) := by
          have h1 : Real.log ((2 * p₁ : ℕ) : ℝ) ≤ Real.log ((2 * p₂ : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * p₁)) (by exact_mod_cast (by omega : 2 * p₁ ≤ 2 * p₂))
          linarith [div_le_div_of_nonneg_right h1 hlogb.le]
        have hpos1 : 0 < (2 * p₁) * ostQ 1 r' := Nat.mul_pos (by omega) (ostQ_pos ha r')
        have hsp1 := (lem_ostrowski_spans_b ha (by omega : 1 ≤ 2 * p₁) hr'_p1).2
        have hL1_le : (r' : ℤ) - (ostMinSupp 1 ((2 * p₁) * ostQ 1 r') ha hpos1 : ℤ) ≤ (L_bot : ℤ) := by
          rw [hsp1]
          split_ifs with hp1_1
          · omega
          · have h1 : Real.log ((2 * p₁ : ℕ) : ℝ) ≤ Real.log ((2 * p₂ : ℕ) : ℝ) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * p₁)) (by exact_mod_cast (by omega : 2 * p₁ ≤ 2 * p₂))
            have h2 := div_le_div_of_nonneg_right h1 hlogb.le
            have h3 : ⌈(Real.log ((2 * p₁ : ℕ) : ℝ) / Real.log (beta 1) - 1) / 2⌉ ≤
                ⌈(Real.log ((2 * p₂ : ℕ) : ℝ) / Real.log (beta 1) - 1) / 2⌉ := Int.ceil_mono (by linarith)
            have h4 : (L_bot : ℤ) = 2 * ⌈(Real.log ((2 * p₂ : ℕ) : ℝ) / Real.log (beta 1) - 1) / 2⌉ := Int.toNat_of_nonneg hL_nonneg
            omega
        exact ostDigit_lt_minSupp ha hpos1 (by omega)
  · have ha2 : 2 ≤ a := by omega
    have hb2 : 2 < beta a := beta_gt_two_of_ge_two ha2
    set s : ℕ := Int.toNat ⌈Real.log ((4 * p₂ + 1 : ℕ) : ℝ) / (2 * Real.log (beta a))⌉ + 1
    have hs1 : 1 ≤ s := by dsimp [s]; omega
    have hb2s_gt : ((4 * p₂ : ℕ) : ℝ) < (beta a) ^ (2 * s) := by
      have h1 : Real.log ((4 * p₂ + 1 : ℕ) : ℝ) / (2 * Real.log (beta a)) ≤ (s : ℝ) := by
        have hc := Int.le_ceil (Real.log ((4 * p₂ + 1 : ℕ) : ℝ) / (2 * Real.log (beta a)))
        have hs_ge : (⌈Real.log ((4 * p₂ + 1 : ℕ) : ℝ) / (2 * Real.log (beta a))⌉ : ℝ) ≤ (s : ℝ) := by
          have : ⌈Real.log ((4 * p₂ + 1 : ℕ) : ℝ) / (2 * Real.log (beta a))⌉ ≤ (s : ℤ) := by dsimp [s]; omega
          exact_mod_cast this
        linarith
      have h2 := (div_le_iff₀ (by positivity : 0 < 2 * Real.log (beta a))).mp h1
      have h3 : ((4 * p₂ + 1 : ℕ) : ℝ) ≤ (beta a) ^ (2 * s) := by
        have hpos_c : (0 : ℝ) < ((4 * p₂ + 1 : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < 4 * p₂ + 1)
        rw [← Real.exp_log hpos_c, ← Real.exp_log (pow_pos hbpos (2 * s)), Real.log_pow]
        exact Real.exp_le_exp.mpr (by have h2s : ((2 * s : ℕ) : ℝ) = 2 * (s : ℝ) := by push_cast; ring
                                      rw [h2s]; linarith)
      push_cast at h3 ⊢; linarith
    set target : ℝ := (beta a) ^ (2 * s + 1) - (1 / 2 : ℝ) * (beta a) ^ (2 * s)
    set b_mult : ℕ := Int.toNat (⌈target / (p₂ : ℝ)⌉ - 1)
    have htarget_gt : (p₂ : ℝ) < target := by
      dsimp [target]; rw [pow_succ]; push_cast at hb2s_gt; nlinarith [pow_pos hbpos (2 * s)]
    have hb_ge1 : 1 ≤ b_mult := by
      have h1 : (1 : ℝ) < target / (p₂ : ℝ) := (one_lt_div (by exact_mod_cast (by omega : 0 < p₂))).mpr htarget_gt
      have h2 : (1 : ℤ) < ⌈target / (p₂ : ℝ)⌉ := Int.lt_ceil.mpr (by exact_mod_cast h1)
      dsimp [b_mult]; omega
    have hb_ceil : (b_mult : ℤ) = ⌈target / (p₂ : ℝ)⌉ - 1 := by
      have h1 : (1 : ℝ) < target / (p₂ : ℝ) := (one_lt_div (by exact_mod_cast (by omega : 0 < p₂))).mpr htarget_gt
      have h2 : (1 : ℤ) < ⌈target / (p₂ : ℝ)⌉ := Int.lt_ceil.mpr (by exact_mod_cast h1)
      exact Int.toNat_of_nonneg (by omega)
    have hbp2_hi : ((b_mult * p₂ : ℕ) : ℝ) < (beta a) ^ (2 * s + 1) - (1 / 2 : ℝ) * (beta a) ^ (2 * s) := by
      have h1 : (b_mult : ℝ) < target / (p₂ : ℝ) := by
        have hlt := Int.ceil_lt_add_one (target / (p₂ : ℝ))
        have hcast : (b_mult : ℝ) = (⌈target / (p₂ : ℝ)⌉ : ℝ) - 1 := by exact_mod_cast hb_ceil
        linarith
      have h2 := (lt_div_iff₀ (by exact_mod_cast (by omega : 0 < p₂))).mp h1
      push_cast; exact h2
    have hbp2_lo : (beta a) ^ (2 * s + 1) - (3 / 4 : ℝ) * (beta a) ^ (2 * s) < ((b_mult * p₂ : ℕ) : ℝ) := by
      have h1 : target / (p₂ : ℝ) - 1 ≤ (b_mult : ℝ) := by
        have hle := Int.le_ceil (target / (p₂ : ℝ))
        have hcast : (b_mult : ℝ) = (⌈target / (p₂ : ℝ)⌉ : ℝ) - 1 := by exact_mod_cast hb_ceil
        linarith
      have h2 : target - (p₂ : ℝ) ≤ (b_mult : ℝ) * (p₂ : ℝ) := by
        have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast (by omega : 0 < p₂)
        have hmul := mul_le_mul_of_nonneg_right h1 hp2_pos.le
        rw [sub_mul, div_mul_cancel₀ _ hp2_pos.ne', one_mul] at hmul; exact hmul
      push_cast at hb2s_gt ⊢
      dsimp [target] at h2; linarith
    set R₀ := Int.toNat ⌈Real.log ((b_mult * p₂ : ℕ) : ℝ) / Real.log (beta a) + 6⌉ + 2 * s + 2
    refine ⟨b_mult, 2 * s, R₀, hb_ge1, fun r' hr' => ?_⟩
    intro hpos
    have hr'_gt : Real.log ((b_mult * p₂ : ℕ) : ℝ) / Real.log (beta a) + 5 < (r' : ℝ) := by
      have hc := Int.le_ceil (Real.log ((b_mult * p₂ : ℕ) : ℝ) / Real.log (beta a) + 6)
      have hr'_ge : (⌈Real.log ((b_mult * p₂ : ℕ) : ℝ) / Real.log (beta a) + 6⌉ : ℝ) ≤ (r' : ℝ) := by
        have : ⌈Real.log ((b_mult * p₂ : ℕ) : ℝ) / Real.log (beta a) + 6⌉ ≤ (r' : ℤ) := by dsimp [R₀] at hr'; omega
        exact_mod_cast this
      linarith
    obtain ⟨hL_eq, hd_a, hd_2⟩ := lem_ostrowski_spans_d ha2 hs1 hbp2_lo hbp2_hi hr'_gt
    refine ⟨by exact_mod_cast hL_eq, hd_a, hd_2, ?_⟩
    intro p₁ hp₁ hp12 i hi
    have hr'_p1 : Real.log ((b_mult * p₁ : ℕ) : ℝ) / Real.log (beta a) + 5 < (r' : ℝ) := by
      have h1 : Real.log ((b_mult * p₁ : ℕ) : ℝ) ≤ Real.log ((b_mult * p₂ : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by positivity : 0 < b_mult * p₁))
          (by exact_mod_cast (Nat.mul_le_mul_left b_mult hp12.le))
      linarith [div_le_div_of_nonneg_right h1 hlogb.le]
    have hpos1 : 0 < (b_mult * p₁) * ostQ a r' := Nat.mul_pos (Nat.mul_pos hb_ge1 hp₁) (ostQ_pos ha r')
    have hsp1 := (lem_ostrowski_spans_b ha (Nat.mul_pos hb_ge1 hp₁) hr'_p1).2
    have hsp2 := (lem_ostrowski_spans_b ha (Nat.mul_pos hb_ge1 (by omega : 0 < p₂)) hr'_gt).2
    have hL1_le : (r' : ℤ) - (ostMinSupp a ((b_mult * p₁) * ostQ a r') ha hpos1 : ℤ) ≤ ((2 * s : ℕ) : ℤ) := by
      rw [hsp1]
      split_ifs with hp1_1
      · omega
      · have h1 : Real.log ((b_mult * p₁ : ℕ) : ℝ) ≤ Real.log ((b_mult * p₂ : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by positivity : 0 < b_mult * p₁))
            (by exact_mod_cast (Nat.mul_le_mul_left b_mult hp12.le))
        have h2 := div_le_div_of_nonneg_right h1 hlogb.le
        have h3 : ⌈(Real.log ((b_mult * p₁ : ℕ) : ℝ) / Real.log (beta a) - 1) / 2⌉ ≤
            ⌈(Real.log ((b_mult * p₂ : ℕ) : ℝ) / Real.log (beta a) - 1) / 2⌉ := Int.ceil_mono (by linarith)
        have hbp2_ne1 : b_mult * p₂ ≠ 1 := by nlinarith
        simp only [hbp2_ne1, ↓reduceIte] at hsp2
        have : 2 * ⌈(Real.log ((b_mult * p₂ : ℕ) : ℝ) / Real.log (beta a) - 1) / 2⌉ = 2 * (s : ℤ) := by
          linarith
        omega
    exact ostDigit_lt_minSupp ha hpos1 (by omega)

lemma ostDigit_eq_zero_of_lt_ostQ {a n M : ℕ} (ha : 1 ≤ a) (h : n < ostQ a M) :
    ∀ j ≥ M, ostDigit a n j = 0 := by
  intro j hj; by_contra hne
  have hmem : j ∈ ostSupp a n := (mem_ostSupp_iff ha).mpr hne
  have hle : ostQ a j ≤ n := by
    conv_rhs => rw [← ostSum_eval ha n]
    exact le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne))
      (Finset.single_le_sum (f := fun i => ostDigit a n i * ostQ a i) (fun _ _ => Nat.zero_le _) hmem)
  have hqj := ostQ_le_of_le ha hj; omega

set_option maxHeartbeats 800000 in
/-- Core theorem combining `lem:ostrowski_kcube_iso` with explicit 3-way carry-isolation splitting
and local support bounds on `y_A, y_B` (reused directly by `lem:ostrowski_pair_iso`). -/
theorem lem_ostrowski_kcube_iso_with_split {a k p₁ p₂ : ℕ}
    (ha : 1 ≤ a) (hk : 1 ≤ k) (hp₁ : 1 ≤ p₁) (hp12 : p₁ < p₂) :
    ∃ b_mult L_bot u_star t_shift d_lo u_hi R_min : ℕ,
      1 ≤ b_mult ∧ 3 ≤ u_star ∧ t_shift = u_star + L_bot + 1 ∧ d_lo ≤ R_min ∧
      ∀ r ≥ R_min,
        let c_base := (ostQ a (r + u_star) - 1) / (p₂ * ostQ a r)
        let y_A := c_base * ostQ a r
        let y_B := c_base * ostQ a r + b_mult * ostQ a (r + t_shift)
        -- Local configurations y_A, y_B, y_A + q_r, y_B + q_r are supported inside [r - d_lo, r + t_shift + u_hi + 2)
        (∀ y_star, (y_star = y_A ∨ y_star = y_B) → ∀ i_cnt ≤ k,
          (∀ j < r - d_lo, ostDigit a (y_star + i_cnt * ostQ a r) j = 0) ∧
          (∀ j ≥ r + t_shift + u_hi + 2, ostDigit a (y_star + i_cnt * ostQ a r) j = 0)) ∧
        ∀ (n_lo n_hi : ℕ) (h_lo h_hi : Fin k → ℕ),
          (∀ i ≥ r - d_lo, ostDigit a n_lo i = 0) →
          (∀ i < r + t_shift + u_hi + 2, ostDigit a n_hi i = 0) →
          (∀ j i, i ≥ r - d_lo → ostDigit a (h_lo j) i = 0) →
          (∀ j i, i < r + t_shift + u_hi + 2 → ostDigit a (h_hi j) i = 0) →
          let n_ext := n_lo + n_hi
          let h : Fin k → ℕ := fun j => h_lo j + ostQ a r + h_hi j
          (∀ (p : ℕ), 1 ≤ p → p ≤ p₂ → ∀ (ω : Fin k → Bool) (y_star : ℕ),
            (y_star = y_A ∨ y_star = y_B) →
            let L_ext := n_lo + ∑ j : Fin k, if ω j then h_lo j else 0
            let H_ext := n_hi + ∑ j : Fin k, if ω j then h_hi j else 0
            let i_cnt := ∑ j : Fin k, if ω j then (1 : ℕ) else 0
            ostSum a (p * (n_ext + y_star + ∑ j : Fin k, if ω j then h j else 0)) =
              ostSum a (p * L_ext) + ostSum a (p * (y_star + i_cnt * ostQ a r)) + ostSum a (p * H_ext)) ∧
          (kCubeDiff k (fun x => (ostSum a (p₁ * x) : ℤ)) h (n_ext + y_B) -
           kCubeDiff k (fun x => (ostSum a (p₁ * x) : ℤ)) h (n_ext + y_A) = 0) ∧
          (kCubeDiff k (fun x => (ostSum a (p₂ * x) : ℤ)) h (n_ext + y_B) -
           kCubeDiff k (fun x => (ostSum a (p₂ * x) : ℤ)) h (n_ext + y_A) = (a : ℤ)) := by
  have hp₂ : 2 ≤ p₂ := by omega
  have hb1 : 1 < beta a := beta_gt_one ha
  have hbpos : 0 < beta a := by linarith
  have hlogb : 0 < Real.log (beta a) := Real.log_pos hb1
  obtain ⟨b_mult, L_bot, R₀, hb_ge1, hb_spec⟩ := exists_ostrowski_bmult ha hp₂
  set u_star : ℕ := Int.toNat ⌈Real.log ((2 * (k + 2) * p₂ ^ 2 + 1 : ℕ) : ℝ) / Real.log (beta a)⌉ + 5
  have hu3 : 3 ≤ u_star := by dsimp [u_star]; omega
  set t_shift : ℕ := u_star + L_bot + 1
  set C_lo : ℕ := Int.toNat ⌈Real.log (((k + 2) * p₂ + 1 : ℕ) : ℝ) / Real.log (beta a)⌉ + 5
  set L_c : ℕ := Int.toNat ⌈Real.log ((2 * (k + 2) * p₂ + 1 : ℕ) : ℝ) / Real.log (beta a)⌉ + u_star + 6
  set d_lo : ℕ := C_lo + L_c + 4
  set U_b : ℕ := Int.toNat ⌈Real.log ((2 * b_mult * p₂ + 2 : ℕ) : ℝ) / Real.log (beta a)⌉ + 4
  set u_hi : ℕ := U_b + C_lo + 4
  set R_min : ℕ := max R₀ (d_lo + 10)
  refine ⟨b_mult, L_bot, u_star, t_shift, d_lo, u_hi, R_min, hb_ge1, hu3, rfl, le_trans (by omega) (le_max_right _ _), ?_⟩
  intro r hr c_base y_A y_B
  have hq_ratio : ∀ (r0 m₀ M : ℕ),
      ((2 * M : ℕ) : ℝ) < (beta a) ^ m₀ → 2 ≤ r0 → M * ostQ a r0 < ostQ a (r0 + m₀) := by
    intro r0 m₀ M hM hr2
    have hcpos : 0 < beta a + (beta a)⁻¹ := by positivity
    have hbin_r := ostQ_binet ha r0
    have hbin_rm := ostQ_binet ha (r0 + m₀)
    have h1 : ((M * ostQ a r0 : ℕ) : ℝ) * (beta a + (beta a)⁻¹) < (ostQ a (r0 + m₀) : ℝ) * (beta a + (beta a)⁻¹) := by
      push_cast; rw [mul_assoc (M : ℝ), hbin_r, hbin_rm]
      have hbr_ge2 : (2 : ℝ) ≤ (beta a) ^ (r0 + sigma a) := by
        have hsq := beta_sq (a := a); have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
        exact le_of_lt (calc (2 : ℝ) < (beta a) ^ 2 := by nlinarith
          _ ≤ (beta a) ^ (r0 + sigma a) := pow_le_pow_right₀ hb1.le (by unfold sigma; split_ifs <;> omega))
      have hrem_r : |(-(beta a)) ^ (-((r0 + sigma a : ℕ) : ℤ))| < 1 / 2 := by
        rw [abs_zpow, abs_neg, abs_of_pos hbpos]
        exact lt_of_le_of_lt (zpow_le_zpow_right₀ hb1.le (by unfold sigma; split_ifs <;> omega)) (beta_inv_sq_lt_half ha)
      have hrem_rm : |(-(beta a)) ^ (-((r0 + m₀ + sigma a : ℕ) : ℤ))| < 1 / 2 := by
        rw [abs_zpow, abs_neg, abs_of_pos hbpos]
        exact lt_of_le_of_lt (zpow_le_zpow_right₀ hb1.le (by unfold sigma; split_ifs <;> omega)) (beta_inv_sq_lt_half ha)
      have hmul_lt : ((M : ℝ) * (beta a) ^ (r0 + sigma a)) * 2 < (beta a) ^ (r0 + m₀ + sigma a) := by
        rw [show r0 + m₀ + sigma a = m₀ + (r0 + sigma a) by omega, pow_add (beta a) m₀ (r0 + sigma a)]
        have hM' : 2 * (M : ℝ) < (beta a) ^ m₀ := by push_cast at hM; exact hM
        have hmul0 := mul_lt_mul_of_pos_right hM' (pow_pos hbpos (r0 + sigma a))
        calc ((M : ℝ) * (beta a) ^ (r0 + sigma a)) * 2
            = (2 * (M : ℝ)) * (beta a) ^ (r0 + sigma a) := by ring
          _ < (beta a) ^ m₀ * (beta a) ^ (r0 + sigma a) := hmul0
      have h1' := neg_lt_of_abs_lt hrem_r
      have h2' := lt_of_abs_lt hrem_rm
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hbm_ge2 : (2 : ℝ) ≤ (beta a) ^ (r0 + m₀ + sigma a) :=
        le_trans hbr_ge2 (pow_le_pow_right₀ hb1.le (by omega))
      nlinarith
    have h2 : ((M * ostQ a r0 : ℕ) : ℝ) < (ostQ a (r0 + m₀) : ℝ) := lt_of_mul_lt_mul_right h1 hcpos.le
    exact_mod_cast h2
  have hu_gap : (k + 2) * p₂ ^ 2 * ostQ a r < ostQ a (r + (u_star - 2)) := by
    apply hq_ratio r (u_star - 2) ((k + 2) * p₂ ^ 2) _ (by omega)
    have h1 : Real.log ((2 * (k + 2) * p₂ ^ 2 + 1 : ℕ) : ℝ) / Real.log (beta a) ≤ ((u_star - 2 : ℕ) : ℝ) := by
      have hc := Int.le_ceil (Real.log ((2 * (k + 2) * p₂ ^ 2 + 1 : ℕ) : ℝ) / Real.log (beta a))
      have hge : (⌈Real.log ((2 * (k + 2) * p₂ ^ 2 + 1 : ℕ) : ℝ) / Real.log (beta a)⌉ : ℝ) ≤ ((u_star - 2 : ℕ) : ℝ) := by
        have : ⌈Real.log ((2 * (k + 2) * p₂ ^ 2 + 1 : ℕ) : ℝ) / Real.log (beta a)⌉ ≤ ((u_star - 2 : ℕ) : ℤ) := by
          dsimp [u_star]; omega
        exact_mod_cast this
      linarith
    have h2 := (div_le_iff₀ hlogb).mp h1
    have h3 : ((2 * (k + 2) * p₂ ^ 2 + 1 : ℕ) : ℝ) ≤ (beta a) ^ (u_star - 2) := by
      have hpos_c : (0 : ℝ) < ((2 * (k + 2) * p₂ ^ 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < 2 * (k + 2) * p₂ ^ 2 + 1)
      rw [← Real.exp_log hpos_c, ← Real.exp_log (pow_pos hbpos (u_star - 2)), Real.log_pow]
      exact Real.exp_le_exp.mpr h2
    push_cast at h3 ⊢; linarith
  have hq_u_gt : (k + 2) * p₂ ^ 2 * ostQ a r < ostQ a (r + u_star) :=
    lt_trans hu_gap (ostQ_strictMono ha (by omega))
  have hc_base_pos : 1 ≤ c_base := by
    dsimp [c_base]
    apply Nat.div_pos _ (Nat.mul_pos (by omega) (ostQ_pos ha r))
    have hle1 : 2 * p₂ ≤ (k + 2) * p₂ ^ 2 := by
      have : p₂ ≤ p₂ ^ 2 := by nlinarith
      nlinarith
    have hle2 : 2 * p₂ * ostQ a r ≤ (k + 2) * p₂ ^ 2 * ostQ a r := Nat.mul_le_mul_right _ hle1
    have hpos_q : 1 ≤ ostQ a r := ostQ_pos ha r
    have hle3 : p₂ * ostQ a r + 1 ≤ 2 * p₂ * ostQ a r := by nlinarith
    omega
  -- Helper: lower support bound for p * (y_star + i_cnt * q_r) for ANY 1 ≤ p ≤ p₂!
  have hmid_lo_gen : ∀ (p : ℕ), 1 ≤ p → p ≤ p₂ →
      ∀ (y_star : ℕ), (y_star = y_A ∨ y_star = y_B) → ∀ i_cnt ≤ k,
        ∀ j ≤ r - L_c - 2, ostDigit a (p * (y_star + i_cnt * ostQ a r)) j = 0 := by
    intro p hp1 hpp2 y_star hy_star i_cnt hi_le
    have hbp_supp : ∀ j < r, ostDigit a (p * b_mult * ostQ a (r + t_shift)) j = 0 := by
      intro j hj
      have hr'_ge : R₀ ≤ r + t_shift := by omega
      rcases eq_or_lt_of_le hpp2 with rfl | hlt
      · have hsp := (hb_spec (r + t_shift) hr'_ge).1
        have hpos_b : 0 < (b_mult * p) * ostQ a (r + t_shift) := Nat.mul_pos (by positivity) (ostQ_pos ha _)
        rw [mul_comm p b_mult]
        exact ostDigit_lt_minSupp ha hpos_b (by omega)
      · rw [mul_comm p b_mult]
        exact (hb_spec (r + t_shift) hr'_ge).2.2.2 p hp1 hlt j (by omega)
    have hc_ub : (p * (c_base + i_cnt) + 1 : ℝ) < (beta a) ^ (L_c - 4) := by
      have hcb_le : (c_base : ℝ) * (p₂ : ℝ) * (ostQ a r : ℝ) ≤ (ostQ a (r + u_star) : ℝ) := by
        have h1 : c_base * (p₂ * ostQ a r) ≤ ostQ a (r + u_star) - 1 := Nat.div_mul_le_self _ _
        have h2 : c_base * (p₂ * ostQ a r) ≤ ostQ a (r + u_star) := le_trans h1 (Nat.sub_le _ _)
        have h3 : (c_base : ℝ) * ((p₂ : ℝ) * (ostQ a r : ℝ)) ≤ (ostQ a (r + u_star) : ℝ) := by exact_mod_cast h2
        linarith
      have hq_ub : (ostQ a (r + u_star) : ℝ) < 2 * (beta a) ^ u_star * (ostQ a r : ℝ) := by
        have hcpos : 0 < beta a + (beta a)⁻¹ := by positivity
        have h1 : (ostQ a (r + u_star) : ℝ) * (beta a + (beta a)⁻¹) <
            2 * (beta a) ^ u_star * ((ostQ a r : ℝ) * (beta a + (beta a)⁻¹)) := by
          rw [ostQ_binet ha (r + u_star), ostQ_binet ha r]
          have hrem1 : |(-(beta a)) ^ (-((r + sigma a : ℕ) : ℤ))| < 1 / 2 := by
            rw [abs_zpow, abs_neg, abs_of_pos hbpos]
            exact lt_of_le_of_lt (zpow_le_zpow_right₀ hb1.le (by unfold sigma; split_ifs <;> omega)) (beta_inv_sq_lt_half ha)
          have hrem2 : |(-(beta a)) ^ (-((r + u_star + sigma a : ℕ) : ℤ))| < 1 / 2 := by
            rw [abs_zpow, abs_neg, abs_of_pos hbpos]
            exact lt_of_le_of_lt (zpow_le_zpow_right₀ hb1.le (by unfold sigma; split_ifs <;> omega)) (beta_inv_sq_lt_half ha)
          have hbr_ge2 : (2 : ℝ) ≤ (beta a) ^ (r + sigma a) := by
            have hsq := beta_sq (a := a); have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
            exact le_of_lt (calc (2 : ℝ) < (beta a) ^ 2 := by nlinarith
              _ ≤ (beta a) ^ (r + sigma a) := pow_le_pow_right₀ hb1.le (by unfold sigma; split_ifs <;> omega))
          have hpow_eq : (beta a) ^ (r + u_star + sigma a) = (beta a) ^ u_star * (beta a) ^ (r + sigma a) := by
            rw [show r + u_star + sigma a = u_star + (r + sigma a) by omega, pow_add]
          have h1' := lt_of_abs_lt hrem1
          have h2' := neg_lt_of_abs_lt hrem2
          have hbu_ge1 : (1 : ℝ) ≤ (beta a) ^ u_star := one_le_pow₀ hb1.le
          rw [hpow_eq]; nlinarith
        nlinarith
      have hcb_lt : (c_base : ℝ) * (p₂ : ℝ) < 2 * (beta a) ^ u_star := by
        have hqr_pos : (0 : ℝ) < (ostQ a r : ℝ) := by exact_mod_cast ostQ_pos ha r
        nlinarith
      have hp_le : (p : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hpp2
      have hi_le_r : (i_cnt : ℝ) ≤ (k : ℝ) := by exact_mod_cast hi_le
      have hL_ge : ((2 * (k + 2) * p₂ + 1 : ℕ) : ℝ) * (beta a) ^ u_star ≤ (beta a) ^ (L_c - 4) := by
        have h1 : Real.log ((2 * (k + 2) * p₂ + 1 : ℕ) : ℝ) / Real.log (beta a) ≤ ((L_c - 4 - u_star : ℕ) : ℝ) := by
          have hc := Int.le_ceil (Real.log ((2 * (k + 2) * p₂ + 1 : ℕ) : ℝ) / Real.log (beta a))
          have hge : (⌈Real.log ((2 * (k + 2) * p₂ + 1 : ℕ) : ℝ) / Real.log (beta a)⌉ : ℝ) ≤ ((L_c - 4 - u_star : ℕ) : ℝ) := by
            have : ⌈Real.log ((2 * (k + 2) * p₂ + 1 : ℕ) : ℝ) / Real.log (beta a)⌉ ≤ ((L_c - 4 - u_star : ℕ) : ℤ) := by
              dsimp [L_c]; omega
            exact_mod_cast this
          linarith
        have h2 := (div_le_iff₀ hlogb).mp h1
        have h3 : ((2 * (k + 2) * p₂ + 1 : ℕ) : ℝ) ≤ (beta a) ^ (L_c - 4 - u_star) := by
          have hpos_c : (0 : ℝ) < ((2 * (k + 2) * p₂ + 1 : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < 2 * (k + 2) * p₂ + 1)
          rw [← Real.exp_log hpos_c, ← Real.exp_log (pow_pos hbpos (L_c - 4 - u_star)), Real.log_pow]
          exact Real.exp_le_exp.mpr h2
        have hpow_eq : (beta a) ^ (L_c - 4) = (beta a) ^ (L_c - 4 - u_star) * (beta a) ^ u_star := by
          rw [← pow_add, show L_c - 4 - u_star + u_star = L_c - 4 by dsimp [L_c]; omega]
        rw [hpow_eq]; exact mul_le_mul_of_nonneg_right h3 (pow_nonneg hbpos.le _)
      have hbu_ge1 : (1 : ℝ) ≤ (beta a) ^ u_star := one_le_pow₀ hb1.le
      have hp_cb : (p : ℝ) * (c_base : ℝ) < 2 * (beta a) ^ u_star := by
        have : (p : ℝ) * (c_base : ℝ) ≤ (c_base : ℝ) * (p₂ : ℝ) := by nlinarith
        linarith
      have hp_ic : (p : ℝ) * (i_cnt : ℝ) ≤ (k : ℝ) * (p₂ : ℝ) * (beta a) ^ u_star := by
        have h1 : (p : ℝ) * (i_cnt : ℝ) ≤ (k : ℝ) * (p₂ : ℝ) := by nlinarith
        have h2 : (k : ℝ) * (p₂ : ℝ) ≤ (k : ℝ) * (p₂ : ℝ) * (beta a) ^ u_star :=
          le_mul_of_one_le_right (by positivity) hbu_ge1
        linarith
      have hcoef : (2 + (k : ℝ) * (p₂ : ℝ) + 1) ≤ ((2 * (k + 2) * p₂ + 1 : ℕ) : ℝ) := by
        have hp2_ge1 : (1 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ p₂)
        push_cast; nlinarith
      have hmul : (2 + (k : ℝ) * (p₂ : ℝ) + 1) * (beta a) ^ u_star ≤ ((2 * (k + 2) * p₂ + 1 : ℕ) : ℝ) * (beta a) ^ u_star :=
        mul_le_mul_of_nonneg_right hcoef (pow_nonneg hbpos.le _)
      have htot : (p : ℝ) * ((c_base : ℝ) + (i_cnt : ℝ)) + 1 < (2 + (k : ℝ) * (p₂ : ℝ) + 1) * (beta a) ^ u_star := by
        linarith
      exact lt_of_lt_of_le htot (le_trans hmul hL_ge)
    set K_mid := p * (c_base + i_cnt) + 1
    let ns_mid : ℕ → ℕ := fun s =>
      if s < p * (c_base + i_cnt) then ostQ a r
      else if y_star = y_B then p * b_mult * ostQ a (r + t_shift) else 0
    have hsum_mid : ∑ s ∈ range K_mid, ns_mid s = p * (y_star + i_cnt * ostQ a r) := by
      dsimp [K_mid]; rw [Finset.sum_range_succ]
      have h1 : ∑ s ∈ range (p * (c_base + i_cnt)), ns_mid s = (p * (c_base + i_cnt)) * ostQ a r := by
        have : ∀ s ∈ range (p * (c_base + i_cnt)), ns_mid s = ostQ a r := fun s hs => by
          dsimp [ns_mid]; rw [if_pos (mem_range.mp hs)]
        rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
      rw [h1]; dsimp [ns_mid]; rw [if_neg (lt_irrefl _)]
      rcases hy_star with rfl | rfl
      · have hne_AB : y_A ≠ y_B := by
          dsimp [y_A, y_B]; have : 0 < b_mult * ostQ a (r + t_shift) := Nat.mul_pos hb_ge1 (ostQ_pos ha _); omega
        rw [if_neg hne_AB]; dsimp [y_A]; ring
      · rw [if_pos rfl]; dsimp [y_B]; ring
    have hpos_mid : 0 < ∑ s ∈ range K_mid, ns_mid s := by
      rw [hsum_mid]
      have : 0 < y_star := by
        rcases hy_star with rfl | rfl
        · exact Nat.mul_pos hc_base_pos (ostQ_pos ha r)
        · exact Nat.add_pos_left (Nat.mul_pos hc_base_pos (ostQ_pos ha r)) _
      exact Nat.mul_pos hp1 (Nat.add_pos_left this _)
    have hsupp_mid : ∀ s < K_mid, ∀ j < r, ostDigit a (ns_mid s) j = 0 := by
      intro s _ j hj; dsimp [ns_mid]; split_ifs
      · rw [ostDigit_ostQ ha r]; dsimp only; rw [if_neg (by omega)]
      · exact hbp_supp j hj
      · rw [ostDigit_zero ha]
    have hsp_mid := lem_ostrowski_spans_a ha (by dsimp [K_mid]; omega) ns_mid hsupp_mid hpos_mid
    have hlog_mid : Real.log (K_mid : ℝ) / Real.log (beta a) < ((L_c - 4 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hlogb]
      have hK_pos : (0 : ℝ) < (K_mid : ℝ) := by exact_mod_cast (by dsimp [K_mid]; omega : 0 < K_mid)
      have hK_lt : (K_mid : ℝ) < (beta a) ^ (L_c - 4) := by
        have heq : (K_mid : ℝ) = (p : ℝ) * ((c_base : ℝ) + (i_cnt : ℝ)) + 1 := by dsimp [K_mid]; push_cast; ring
        rw [heq]; exact hc_ub
      have h := Real.log_lt_log hK_pos hK_lt
      rw [Real.log_pow] at h; exact h
    have hfl_mid : ⌊Real.log (K_mid : ℝ) / Real.log (beta a)⌋ ≤ ((L_c - 4 : ℕ) : ℤ) := by
      have h1 : (⌊Real.log (K_mid : ℝ) / Real.log (beta a)⌋ : ℝ) < ((L_c - 4 : ℕ) : ℝ) :=
        lt_of_le_of_lt (Int.floor_le _) hlog_mid
      have : ⌊Real.log (K_mid : ℝ) / Real.log (beta a)⌋ < ((L_c - 4 : ℕ) : ℤ) := by exact_mod_cast h1
      omega
    have hmin_eq : ostMinSupp a (∑ s ∈ range K_mid, ns_mid s) ha hpos_mid =
        ostMinSupp a (p * (y_star + i_cnt * ostQ a r)) ha (by rwa [← hsum_mid]) := by congr 1
    dsimp only at hsp_mid; rw [hmin_eq] at hsp_mid
    intro j hj
    exact ostDigit_lt_minSupp ha (by rwa [← hsum_mid]) (by omega)
  -- Helper: upper bound (b_mult * p₂ + 3) * q_{r + t_shift} < q_{r + t_shift + U_b + 2}
  have hq_hi_lt : (b_mult * p₂ + 3) * ostQ a (r + t_shift) < ostQ a (r + t_shift + (U_b + 2)) := by
    apply hq_ratio (r + t_shift) (U_b + 2) (b_mult * p₂ + 3) _ (by omega)
    have h1' : Real.log ((2 * b_mult * p₂ + 2 : ℕ) : ℝ) / Real.log (beta a) ≤ ((U_b : ℕ) : ℝ) := by
      have hc := Int.le_ceil (Real.log ((2 * b_mult * p₂ + 2 : ℕ) : ℝ) / Real.log (beta a))
      have hge : (⌈Real.log ((2 * b_mult * p₂ + 2 : ℕ) : ℝ) / Real.log (beta a)⌉ : ℝ) ≤ (U_b : ℝ) := by
        have : ⌈Real.log ((2 * b_mult * p₂ + 2 : ℕ) : ℝ) / Real.log (beta a)⌉ ≤ (U_b : ℤ) := by dsimp [U_b]; omega
        exact_mod_cast this
      linarith
    have h2' := (div_le_iff₀ hlogb).mp h1'
    have h3' : ((2 * b_mult * p₂ + 2 : ℕ) : ℝ) ≤ (beta a) ^ U_b := by
      have hpos_c : (0 : ℝ) < ((2 * b_mult * p₂ + 2 : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < 2 * b_mult * p₂ + 2)
      rw [← Real.exp_log hpos_c, ← Real.exp_log (pow_pos hbpos U_b), Real.log_pow]
      exact Real.exp_le_exp.mpr h2'
    have hb2_gt : (2 : ℝ) < (beta a) ^ 2 := by
      have hsq := beta_sq (a := a)
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
      nlinarith
    have hmul_b : ((2 * b_mult * p₂ + 2 : ℕ) : ℝ) * 2 < (beta a) ^ U_b * (beta a) ^ 2 := by
      have hpos_c : (0 : ℝ) < ((2 * b_mult * p₂ + 2 : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < 2 * b_mult * p₂ + 2)
      nlinarith
    have hbp : (2 : ℝ) ≤ (b_mult : ℝ) * (p₂ : ℝ) := by
      have h1 : 2 ≤ b_mult * p₂ := le_trans hp₂ (Nat.le_mul_of_pos_left p₂ hb_ge1)
      exact_mod_cast h1
    rw [pow_add]; push_cast at hmul_b ⊢; linarith
  -- Part A: local configurations y_star + i_cnt * q_r are supported inside [r - d_lo, r + t_shift + u_hi + 2)!
  refine ⟨fun y_star hy_star i_cnt hi_le => ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    have h1 := hmid_lo_gen 1 le_rfl (by omega) y_star hy_star i_cnt hi_le j (by omega)
    simpa using h1
  · intro j hj
    have hlt : y_star + i_cnt * ostQ a r < ostQ a (r + t_shift + u_hi + 2) := by
      have ha_le : c_base * ostQ a r ≤ ostQ a (r + u_star) := by
        have h1 : c_base * (p₂ * ostQ a r) ≤ ostQ a (r + u_star) - 1 := Nat.div_mul_le_self _ _
        have h2 : c_base * ostQ a r ≤ c_base * (p₂ * ostQ a r) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
        omega
      have hb_le : i_cnt * ostQ a r < ostQ a (r + u_star) := by
        have h1 : i_cnt ≤ (k + 2) * p₂ ^ 2 :=
          le_trans hi_le (le_trans (Nat.le_add_right k 2) (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 p₂ (by omega))))
        have h2 : i_cnt * ostQ a r ≤ (k + 2) * p₂ ^ 2 * ostQ a r := Nat.mul_le_mul_right _ h1
        omega
      have hq_le1 : ostQ a (r + u_star) ≤ ostQ a (r + t_shift) := ostQ_le_of_le ha (by omega)
      have hq_le2 : ostQ a (r + t_shift + (U_b + 2)) ≤ ostQ a (r + t_shift + u_hi + 2) := ostQ_le_of_le ha (by omega)
      have hbm_le : b_mult * ostQ a (r + t_shift) ≤ b_mult * p₂ * ostQ a (r + t_shift) :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
      have h3_le : 2 * ostQ a (r + t_shift) + b_mult * p₂ * ostQ a (r + t_shift) ≤ (b_mult * p₂ + 3) * ostQ a (r + t_shift) := by
        rw [add_mul]; omega
      rcases hy_star with rfl | rfl
      · dsimp [y_A]; omega
      · dsimp [y_B]; omega
    by_contra hne
    have hmem : j ∈ ostSupp a (y_star + i_cnt * ostQ a r) := (mem_ostSupp_iff ha).mpr hne
    have hle : ostQ a j ≤ y_star + i_cnt * ostQ a r := by
      conv_rhs => rw [← ostSum_eval ha (y_star + i_cnt * ostQ a r)]
      exact le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne))
        (Finset.single_le_sum (f := fun i => ostDigit a (y_star + i_cnt * ostQ a r) i * ostQ a i) (fun _ _ => Nat.zero_le _) hmem)
    have hqj := ostQ_le_of_le ha hj; omega
  -- Part B: carry-isolation split + k-cube differences!
  intro n_lo n_hi h_lo h_hi hn_lo hn_hi hh_lo hh_hi n_ext h
  have hiso : ∀ (p : ℕ), 1 ≤ p → p ≤ p₂ →
      ∀ (ω : Fin k → Bool) (y_star : ℕ),
        (y_star = y_A ∨ y_star = y_B) →
        let L_ext := n_lo + ∑ j : Fin k, if ω j then h_lo j else 0
        let H_ext := n_hi + ∑ j : Fin k, if ω j then h_hi j else 0
        let i_cnt := ∑ j : Fin k, if ω j then (1 : ℕ) else 0
        ostSum a (p * (n_ext + y_star + ∑ j : Fin k, if ω j then h j else 0)) =
          ostSum a (p * L_ext) + ostSum a (p * (y_star + i_cnt * ostQ a r)) + ostSum a (p * H_ext) := by
    intro p hp1 hpp2 ω y_star hy_star L_ext H_ext i_cnt
    have hi_le : i_cnt ≤ k := by
      calc i_cnt ≤ ∑ _j : Fin k, (1 : ℕ) := Finset.sum_le_sum fun j _ => by split_ifs <;> omega
        _ = k := by simp
    have hsum_h : ∑ j : Fin k, (if ω j then h j else 0) =
        (∑ j : Fin k, if ω j then h_lo j else 0) + i_cnt * ostQ a r + (∑ j : Fin k, if ω j then h_hi j else 0) := by
      have h1 : ∀ j : Fin k, (if ω j then h j else 0) =
          (if ω j then h_lo j else 0) + (if ω j then 1 else 0) * ostQ a r + (if ω j then h_hi j else 0) := by
        intro j; dsimp [h]; split_ifs <;> simp
      dsimp [i_cnt]; simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
    have harg_eq : p * (n_ext + y_star + ∑ j : Fin k, if ω j then h j else 0) =
        (p * L_ext + p * (y_star + i_cnt * ostQ a r)) + p * H_ext := by
      dsimp [n_ext, L_ext, H_ext]; rw [hsum_h]; ring
    rw [harg_eq]
    have hL_lt : p * L_ext < ostQ a (r - L_c - 2) := by
      have hnlo_lt : n_lo < ostQ a (r - d_lo) := by
        have hsum : ∑ i ∈ range (r - d_lo), ostDigit a n_lo i * ostQ a i = n_lo := by
          conv_rhs => rw [← ostSum_eval ha n_lo]
          symm; refine Finset.sum_subset ?_ fun i _ hnot => ?_
          · intro i hi; rw [mem_ostSupp_iff ha] at hi; rw [mem_range]
            by_contra hge; exact hi (hn_lo i (by omega))
          · rw [mem_ostSupp_iff ha, not_not] at hnot; rw [hnot, zero_mul]
        rw [← hsum]; exact ostQ_sum_lt ha (ostDigit_admissible ha n_lo) (r - d_lo)
      have hhlo_lt : ∀ j : Fin k, (if ω j then h_lo j else 0) < ostQ a (r - d_lo) := by
        intro j; split_ifs
        · have hsum : ∑ i ∈ range (r - d_lo), ostDigit a (h_lo j) i * ostQ a i = h_lo j := by
            conv_rhs => rw [← ostSum_eval ha (h_lo j)]
            symm; refine Finset.sum_subset ?_ fun i _ hnot => ?_
            · intro i hi; rw [mem_ostSupp_iff ha] at hi; rw [mem_range]
              by_contra hge; exact hi (hh_lo j i (by omega))
            · rw [mem_ostSupp_iff ha, not_not] at hnot; rw [hnot, zero_mul]
          rw [← hsum]; exact ostQ_sum_lt ha (ostDigit_admissible ha (h_lo j)) (r - d_lo)
        · exact ostQ_pos ha _
      have hL_bound : L_ext < (k + 1) * ostQ a (r - d_lo) := by
        dsimp [L_ext]
        have hsum_lt : ∑ j : Fin k, (if ω j then h_lo j else 0) ≤ k * ostQ a (r - d_lo) := by
          calc _ ≤ ∑ _j : Fin k, ostQ a (r - d_lo) := Finset.sum_le_sum fun j _ => (hhlo_lt j).le
            _ = k * ostQ a (r - d_lo) := by simp
        rw [add_mul, one_mul]; omega
      have hpL_bound : p * L_ext < ((k + 1) * p₂) * ostQ a (r - d_lo) := by
        calc p * L_ext < p * ((k + 1) * ostQ a (r - d_lo)) := Nat.mul_lt_mul_of_pos_left hL_bound hp1
          _ ≤ p₂ * ((k + 1) * ostQ a (r - d_lo)) := Nat.mul_le_mul_right _ hpp2
          _ = ((k + 1) * p₂) * ostQ a (r - d_lo) := by ring
      have hq_lo_lt : ((k + 1) * p₂) * ostQ a (r - d_lo) < ostQ a (r - d_lo + C_lo) := by
        apply hq_ratio (r - d_lo) C_lo ((k + 1) * p₂) _ (by omega)
        have h1 : Real.log (((k + 2) * p₂ + 1 : ℕ) : ℝ) / Real.log (beta a) ≤ ((C_lo - 2 : ℕ) : ℝ) := by
          have hc := Int.le_ceil (Real.log (((k + 2) * p₂ + 1 : ℕ) : ℝ) / Real.log (beta a))
          have hge : (⌈Real.log (((k + 2) * p₂ + 1 : ℕ) : ℝ) / Real.log (beta a)⌉ : ℝ) ≤ ((C_lo - 2 : ℕ) : ℝ) := by
            have : ⌈Real.log (((k + 2) * p₂ + 1 : ℕ) : ℝ) / Real.log (beta a)⌉ ≤ ((C_lo - 2 : ℕ) : ℤ) := by
              dsimp [C_lo]; omega
            exact_mod_cast this
          linarith
        have h2 := (div_le_iff₀ hlogb).mp h1
        have h3 : (((k + 2) * p₂ + 1 : ℕ) : ℝ) ≤ (beta a) ^ (C_lo - 2) := by
          have hpos_c : (0 : ℝ) < (((k + 2) * p₂ + 1 : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < (k + 2) * p₂ + 1)
          rw [← Real.exp_log hpos_c, ← Real.exp_log (pow_pos hbpos (C_lo - 2)), Real.log_pow]
          exact Real.exp_le_exp.mpr h2
        have hb2_gt : (2 : ℝ) < (beta a) ^ 2 := by
          have hsq := beta_sq (a := a)
          have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
          have h1 : (1 : ℝ) < (a : ℝ) * beta a := lt_of_lt_of_le hb1 (le_mul_of_one_le_left hbpos.le ha1)
          linarith
        have hpow_split : (beta a) ^ C_lo = (beta a) ^ (C_lo - 2) * (beta a) ^ 2 := by
          rw [← pow_add, show C_lo - 2 + 2 = C_lo by dsimp [C_lo]; omega]
        have h1_lt : ((2 * ((k + 1) * p₂) : ℕ) : ℝ) < (((k + 2) * p₂ + 1 : ℕ) : ℝ) * 2 := by
          push_cast; linarith
        have h2_lt : (((k + 2) * p₂ + 1 : ℕ) : ℝ) * 2 < (beta a) ^ (C_lo - 2) * (beta a) ^ 2 := by
          have hpos_c : (0 : ℝ) < (((k + 2) * p₂ + 1 : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < (k + 2) * p₂ + 1)
          nlinarith
        rw [hpow_split]; linarith
      have hle_q : ostQ a (r - d_lo + C_lo) ≤ ostQ a (r - L_c - 2) := ostQ_le_of_le ha (by omega)
      omega
    have hL_hi0 : ∀ j ≥ r - L_c - 2, ostDigit a (p * L_ext) j = 0 :=
      ostDigit_eq_zero_of_lt_ostQ ha hL_lt
    have hmid_lo0 := hmid_lo_gen p hp1 hpp2 y_star hy_star i_cnt hi_le
    have hdisj1 := ostDigit_add_disjoint ha (M := r - L_c - 2) hL_hi0 hmid_lo0
    have hlo_mid_lt : p * L_ext + p * (y_star + i_cnt * ostQ a r) < ostQ a (r + t_shift + U_b + 2) := by
      have h1 : p * L_ext < ostQ a (r + t_shift) := lt_of_lt_of_le hL_lt (ostQ_le_of_le ha (by omega))
      have h2 : p * (c_base * ostQ a r + i_cnt * ostQ a r) < 2 * ostQ a (r + t_shift) := by
        have ha_le : p * (c_base * ostQ a r) ≤ ostQ a (r + u_star) := by
          have hdiv : c_base * (p₂ * ostQ a r) ≤ ostQ a (r + u_star) - 1 := Nat.div_mul_le_self _ _
          have hmul : p * (c_base * ostQ a r) ≤ c_base * (p₂ * ostQ a r) := by
            rw [show p * (c_base * ostQ a r) = c_base * (p * ostQ a r) by ring]
            exact Nat.mul_le_mul_left c_base (Nat.mul_le_mul_right _ hpp2)
          omega
        have hb_le : p * (i_cnt * ostQ a r) < ostQ a (r + u_star) := by
          have hle1 : p * i_cnt ≤ (k + 2) * p₂ ^ 2 := by
            calc p * i_cnt ≤ p₂ * k := Nat.mul_le_mul hpp2 hi_le
              _ ≤ p₂ * (k + 2) := Nat.mul_le_mul_left _ (Nat.le_add_right k 2)
              _ ≤ p₂ ^ 2 * (k + 2) := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_of_pos_left p₂ (by omega))
              _ = (k + 2) * p₂ ^ 2 := by ring
          have hle2 : p * (i_cnt * ostQ a r) ≤ (k + 2) * p₂ ^ 2 * ostQ a r := by
            rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hle1
          omega
        have hq_le : ostQ a (r + u_star) ≤ ostQ a (r + t_shift) := ostQ_le_of_le ha (by omega)
        rw [mul_add]; omega
      have htot_le : p * L_ext + p * (y_star + i_cnt * ostQ a r) < (b_mult * p₂ + 3) * ostQ a (r + t_shift) := by
        have h3_eq : 3 * ostQ a (r + t_shift) + b_mult * p₂ * ostQ a (r + t_shift) = (b_mult * p₂ + 3) * ostQ a (r + t_shift) := by ring
        rcases hy_star with rfl | rfl
        · dsimp [y_A]; omega
        · dsimp [y_B]
          have h3 : p * (b_mult * ostQ a (r + t_shift)) ≤ b_mult * p₂ * ostQ a (r + t_shift) := by
            rw [show p * (b_mult * ostQ a (r + t_shift)) = b_mult * p * ostQ a (r + t_shift) by ring]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left b_mult hpp2)
          have heq : p * (c_base * ostQ a r + b_mult * ostQ a (r + t_shift) + i_cnt * ostQ a r) =
              p * (c_base * ostQ a r + i_cnt * ostQ a r) + p * (b_mult * ostQ a (r + t_shift)) := by ring
          omega
      rw [show r + t_shift + U_b + 2 = r + t_shift + (U_b + 2) by omega]
      exact lt_trans htot_le hq_hi_lt
    have hlo_mid_hi0 : ∀ j ≥ r + t_shift + U_b + 2, ostDigit a (p * L_ext + p * (y_star + i_cnt * ostQ a r)) j = 0 :=
      ostDigit_eq_zero_of_lt_ostQ ha hlo_mid_lt
    have hH_lo0 : ∀ j ≤ r + t_shift + U_b + 2, ostDigit a (p * H_ext) j = 0 := by
      by_cases hH0 : p * H_ext = 0
      · intro j _; rw [hH0, ostDigit_zero ha]
      · have hH_pos : 0 < p * H_ext := Nat.pos_of_ne_zero hH0
        set K_H := p * (k + 1)
        let ns_H : ℕ → ℕ := fun s =>
          let r_idx := s % (k + 1)
          if hlt : r_idx < k then (if ω ⟨r_idx, hlt⟩ then h_hi ⟨r_idx, hlt⟩ else 0) else n_hi
        have hsum_H : ∑ s ∈ range K_H, ns_H s = p * H_ext := by
          have hblock : ∑ s ∈ range (k + 1), ns_H s = H_ext := by
            rw [Finset.sum_range_succ]
            have hlast : ns_H k = n_hi := by dsimp [ns_H]; simp
            rw [hlast]
            have hrest : ∑ s ∈ range k, ns_H s = ∑ j : Fin k, if ω j then h_hi j else 0 := by
              have hcongr : (∑ j : Fin k, if ω j then h_hi j else 0) =
                  ∑ j : Fin k, (if hlt : (j : ℕ) < k then (if ω ⟨j, hlt⟩ then h_hi ⟨j, hlt⟩ else 0) else 0) :=
                Finset.sum_congr rfl fun j _ => by simp
              rw [hcongr, Fin.sum_univ_eq_sum_range (fun j => if hlt : j < k then (if ω ⟨j, hlt⟩ then h_hi ⟨j, hlt⟩ else 0) else 0) k]
              refine Finset.sum_congr rfl fun s hs => ?_
              have hslt : s < k := mem_range.mp hs
              dsimp [ns_H]; rw [Nat.mod_eq_of_lt (by omega : s < k + 1), dif_pos hslt, dif_pos hslt]
            rw [hrest]; dsimp [H_ext]; ring
          have hper : ∀ m : ℕ, ∑ s ∈ range (m * (k + 1)), ns_H s = m * H_ext := by
            intro m; induction m with
            | zero => simp
            | succ m ihm =>
              rw [Nat.succ_mul, Finset.sum_range_add, ihm]
              have hshift : ∑ s ∈ range (k + 1), ns_H (m * (k + 1) + s) = ∑ s ∈ range (k + 1), ns_H s := by
                refine Finset.sum_congr rfl fun s _ => ?_
                dsimp [ns_H]; rw [Nat.mul_add_mod_self_right]
              rw [hshift, hblock]; ring
          exact hper p
        have hsupp_H : ∀ s < K_H, ∀ j < r + t_shift + u_hi + 2, ostDigit a (ns_H s) j = 0 := by
          intro s _ j hj; dsimp [ns_H]; split_ifs
          · exact hh_hi _ j hj
          · rw [ostDigit_zero ha]
          · exact hn_hi j hj
        have hsp_H := lem_ostrowski_spans_a ha (by dsimp [K_H]; nlinarith) ns_H hsupp_H (by rwa [hsum_H])
        have hKH_le : (K_H : ℝ) ≤ (((k + 2) * p₂ + 1 : ℕ) : ℝ) := by
          have : K_H ≤ (k + 2) * p₂ + 1 := by dsimp [K_H]; nlinarith
          exact_mod_cast this
        have hlog_H : Real.log (K_H : ℝ) / Real.log (beta a) ≤ ((C_lo - 4 : ℕ) : ℝ) := by
          have h1 : Real.log (K_H : ℝ) ≤ Real.log (((k + 2) * p₂ + 1 : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by dsimp [K_H]; nlinarith : 0 < K_H)) hKH_le
          have h2 := div_le_div_of_nonneg_right h1 hlogb.le
          have hc := Int.le_ceil (Real.log (((k + 2) * p₂ + 1 : ℕ) : ℝ) / Real.log (beta a))
          have hge : (⌈Real.log (((k + 2) * p₂ + 1 : ℕ) : ℝ) / Real.log (beta a)⌉ : ℝ) ≤ ((C_lo - 4 : ℕ) : ℝ) := by
            have : ⌈Real.log (((k + 2) * p₂ + 1 : ℕ) : ℝ) / Real.log (beta a)⌉ ≤ ((C_lo - 4 : ℕ) : ℤ) := by
              dsimp [C_lo]; omega
            exact_mod_cast this
          linarith
        have hfl_H : ⌊Real.log (K_H : ℝ) / Real.log (beta a)⌋ ≤ ((C_lo - 4 : ℕ) : ℤ) := by
          have h1 : (⌊Real.log (K_H : ℝ) / Real.log (beta a)⌋ : ℝ) ≤ ((C_lo - 4 : ℕ) : ℝ) :=
            le_trans (Int.floor_le _) hlog_H
          exact_mod_cast h1
        have hmin_eq : ostMinSupp a (∑ s ∈ range K_H, ns_H s) ha (by rwa [hsum_H]) =
            ostMinSupp a (p * H_ext) ha hH_pos := by congr 1
        dsimp only at hsp_H; rw [hmin_eq] at hsp_H
        intro j hj
        exact ostDigit_lt_minSupp ha hH_pos (by omega)
    have hdisj2 := ostDigit_add_disjoint ha (M := r + t_shift + U_b + 2) hlo_mid_hi0 hH_lo0
    rw [hdisj2.2, hdisj1.2]
  refine ⟨hiso, ?_, ?_⟩
  · unfold kCubeDiff
    rw [← Finset.sum_sub_distrib]
    have hconst : ∀ ω : Fin k → Bool,
        (-1 : ℤ) ^ ((Finset.univ.filter (fun j => ω j = true)).card) *
          (ostSum a (p₁ * (n_ext + y_B + ∑ j ∈ Finset.univ.filter (fun j => ω j = true), h j)) : ℤ) -
        (-1 : ℤ) ^ ((Finset.univ.filter (fun j => ω j = true)).card) *
          (ostSum a (p₁ * (n_ext + y_A + ∑ j ∈ Finset.univ.filter (fun j => ω j = true), h j)) : ℤ) =
        (-1 : ℤ) ^ ((Finset.univ.filter (fun j => ω j = true)).card) *
          (ostSum a (p₁ * (b_mult * ostQ a (r + t_shift))) : ℤ) := by
      intro ω
      have hfilt : ∑ j ∈ Finset.univ.filter (fun j => ω j = true), h j = ∑ j : Fin k, if ω j then h j else 0 :=
        Finset.sum_filter _ _
      rw [hfilt, hiso p₁ hp₁ hp12.le ω y_B (Or.inr rfl), hiso p₁ hp₁ hp12.le ω y_A (Or.inl rfl)]
      set i_cnt := ∑ j : Fin k, if ω j then (1 : ℕ) else 0
      have hi_le : i_cnt ≤ k := by
        calc i_cnt ≤ ∑ _j : Fin k, (1 : ℕ) := Finset.sum_le_sum fun j _ => by split_ifs <;> omega
          _ = k := by simp
      have hp1_lt : p₁ * (y_A + i_cnt * ostQ a r) < ostQ a (r + u_star) := by
        have hcb : p₂ * (c_base * ostQ a r) ≤ ostQ a (r + u_star) - 1 := by
          rw [show p₂ * (c_base * ostQ a r) = c_base * (p₂ * ostQ a r) by ring]
          exact Nat.div_mul_le_self (ostQ a (r + u_star) - 1) (p₂ * ostQ a r)
        have hmul : p₂ * (p₁ * (y_A + i_cnt * ostQ a r)) < p₂ * ostQ a (r + u_star) := by
          dsimp [y_A]
          have h1 : p₂ * (p₁ * (c_base * ostQ a r + i_cnt * ostQ a r)) =
              p₁ * (p₂ * (c_base * ostQ a r)) + p₁ * p₂ * i_cnt * ostQ a r := by ring
          have h2 : p₁ * (p₂ * (c_base * ostQ a r)) ≤ (p₂ - 1) * ostQ a (r + u_star) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h3 : p₁ * p₂ * i_cnt * ostQ a r ≤ k * p₂ ^ 2 * ostQ a r := by
            have hle1 : p₁ * p₂ * i_cnt ≤ k * p₂ ^ 2 := by
              calc p₁ * p₂ * i_cnt ≤ p₂ * p₂ * k := Nat.mul_le_mul (Nat.mul_le_mul_right p₂ hp12.le) hi_le
                _ = k * p₂ ^ 2 := by ring
            exact Nat.mul_le_mul_right _ hle1
          have h4 : (p₂ - 1) * ostQ a (r + u_star) + ostQ a (r + u_star) = p₂ * ostQ a (r + u_star) := by
            cases p₂ with | zero => omega | succ p₂' => simp [Nat.succ_mul]
          have h5 : k * p₂ ^ 2 * ostQ a r < ostQ a (r + u_star) := by
            have : k * p₂ ^ 2 * ostQ a r ≤ (k + 2) * p₂ ^ 2 * ostQ a r :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right k 2))
            omega
          omega
        exact lt_of_mul_lt_mul_left hmul (Nat.zero_le p₂)
      have hlo0 : ∀ j ≥ r + u_star, ostDigit a (p₁ * (y_A + i_cnt * ostQ a r)) j = 0 :=
        ostDigit_eq_zero_of_lt_ostQ ha hp1_lt
      have hhi0 : ∀ j ≤ r + u_star, ostDigit a (p₁ * (b_mult * ostQ a (r + t_shift))) j = 0 := by
        intro j hj
        have hsp := (hb_spec (r + t_shift) (by omega)).2.2.2 p₁ hp₁ hp12 j (by omega)
        rwa [show p₁ * (b_mult * ostQ a (r + t_shift)) = (b_mult * p₁) * ostQ a (r + t_shift) by ring]
      have hdisj := ostDigit_add_disjoint ha (M := r + u_star) hlo0 hhi0
      have hyB_eq : p₁ * (y_B + i_cnt * ostQ a r) = p₁ * (y_A + i_cnt * ostQ a r) + p₁ * (b_mult * ostQ a (r + t_shift)) := by
        dsimp [y_A, y_B]; ring
      rw [hyB_eq, hdisj.2]; push_cast; ring
    rw [Finset.sum_congr rfl fun ω _ => hconst ω, ← Finset.sum_mul, sum_sign_bool_eq_zero hk, zero_mul]
  · unfold kCubeDiff
    rw [← Finset.sum_sub_distrib]
    set C_b : ℤ := (ostSum a (p₂ * (b_mult * ostQ a (r + t_shift))) : ℤ)
    have hval : ∀ ω : Fin k → Bool,
        (-1 : ℤ) ^ ((Finset.univ.filter (fun j => ω j = true)).card) *
          (ostSum a (p₂ * (n_ext + y_B + ∑ j ∈ Finset.univ.filter (fun j => ω j = true), h j)) : ℤ) -
        (-1 : ℤ) ^ ((Finset.univ.filter (fun j => ω j = true)).card) *
          (ostSum a (p₂ * (n_ext + y_A + ∑ j ∈ Finset.univ.filter (fun j => ω j = true), h j)) : ℤ) =
        (-1 : ℤ) ^ ((Finset.univ.filter (fun j => ω j = true)).card) *
          (if ω = fun _ => false then C_b else C_b - (a : ℤ)) := by
      intro ω
      have hfilt : ∑ j ∈ Finset.univ.filter (fun j => ω j = true), h j = ∑ j : Fin k, if ω j then h j else 0 :=
        Finset.sum_filter _ _
      rw [hfilt, hiso p₂ (by omega) le_rfl ω y_B (Or.inr rfl), hiso p₂ (by omega) le_rfl ω y_A (Or.inl rfl)]
      set i_cnt := ∑ j : Fin k, if ω j then (1 : ℕ) else 0
      have hi_le : i_cnt ≤ k := by
        calc i_cnt ≤ ∑ _j : Fin k, (1 : ℕ) := Finset.sum_le_sum fun j _ => by split_ifs <;> omega
          _ = k := by simp
      have hyB_eq : p₂ * (y_B + i_cnt * ostQ a r) = p₂ * (y_A + i_cnt * ostQ a r) + p₂ * (b_mult * ostQ a (r + t_shift)) := by
        dsimp [y_A, y_B]; ring
      have hhi_spec := hb_spec (r + t_shift) (by omega)
      have hrew_b : p₂ * (b_mult * ostQ a (r + t_shift)) = (b_mult * p₂) * ostQ a (r + t_shift) := by ring
      have hhi_lo0 : ∀ j < r + u_star + 1, ostDigit a (p₂ * (b_mult * ostQ a (r + t_shift))) j = 0 := by
        intro j hj; rw [hrew_b]
        have hpos_b : 0 < (b_mult * p₂) * ostQ a (r + t_shift) := Nat.mul_pos (by positivity) (ostQ_pos ha _)
        have hL := hhi_spec.1
        exact ostDigit_lt_minSupp ha hpos_b (by omega)
      by_cases hω0 : ω = fun _ => false
      · simp only [hω0, ↓reduceIte, Bool.false_eq_true, Finset.sum_const_zero, zero_mul, add_zero]
        have hi0 : i_cnt = 0 := by dsimp [i_cnt]; simp [hω0]
        rw [hi0, zero_mul, add_zero] at hyB_eq ⊢
        have hp2_lt : p₂ * y_A < ostQ a (r + u_star) := by
          dsimp [y_A]
          have h1 : c_base * (p₂ * ostQ a r) ≤ ostQ a (r + u_star) - 1 := Nat.div_mul_le_self _ _
          have hq_pos := ostQ_pos ha (r + u_star)
          have heq : p₂ * (c_base * ostQ a r) = c_base * (p₂ * ostQ a r) := by ring
          omega
        have hlo0 : ∀ j ≥ r + u_star, ostDigit a (p₂ * y_A) j = 0 :=
          ostDigit_eq_zero_of_lt_ostQ ha hp2_lt
        have hdisj := ostDigit_add_disjoint ha (M := r + u_star) hlo0 (fun j hj => hhi_lo0 j (by omega))
        rw [hyB_eq, add_zero, hdisj.2]; dsimp [C_b]; push_cast; ring
      · simp only [hω0, ↓reduceIte]
        have hi_pos : 1 ≤ i_cnt := by
          have hex : ∃ j : Fin k, ω j = true := by
            by_contra hall; push_neg at hall
            exact hω0 (funext fun j => Bool.eq_false_iff.mpr (hall j))
          rcases hex with ⟨j₀, hj₀⟩
          have h1 : (if ω j₀ then (1 : ℕ) else 0) ≤ i_cnt :=
            Finset.single_le_sum (f := fun j : Fin k => if ω j then (1 : ℕ) else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
          rw [hj₀] at h1; simpa using h1
        have hlo_ge : ostQ a (r + u_star) ≤ p₂ * (y_A + i_cnt * ostQ a r) := by
          have hq_pos' := ostQ_pos ha (r + u_star)
          have hdiv_pos : 0 < p₂ * ostQ a r := Nat.mul_pos (by omega) (ostQ_pos ha r)
          have hdm := Nat.div_add_mod (ostQ a (r + u_star) - 1) (p₂ * ostQ a r)
          rw [mul_comm] at hdm
          have hmod := Nat.mod_lt (ostQ a (r + u_star) - 1) hdiv_pos
          have h1 : ostQ a (r + u_star) ≤ (c_base + 1) * (p₂ * ostQ a r) := by
            dsimp [c_base]; rw [add_mul, one_mul]; omega
          have h2 : (c_base + 1) * (p₂ * ostQ a r) ≤ p₂ * (y_A + i_cnt * ostQ a r) := by
            dsimp [y_A]
            rw [show (c_base + 1) * (p₂ * ostQ a r) = p₂ * (c_base * ostQ a r + 1 * ostQ a r) by ring]
            exact Nat.mul_le_mul_left p₂ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi_pos) _)
          exact le_trans h1 h2
        have hlo_lt : p₂ * (y_A + i_cnt * ostQ a r) < ostQ a (r + u_star) + ostQ a (r + u_star - 2) := by
          dsimp [y_A]
          have h1 : p₂ * (c_base * ostQ a r) ≤ ostQ a (r + u_star) - 1 := by
            rw [show p₂ * (c_base * ostQ a r) = c_base * (p₂ * ostQ a r) by ring]
            exact Nat.div_mul_le_self (ostQ a (r + u_star) - 1) (p₂ * ostQ a r)
          have h2 : p₂ * (i_cnt * ostQ a r) < ostQ a (r + u_star - 2) := by
            have hle1 : p₂ * i_cnt ≤ (k + 2) * p₂ ^ 2 := by
              calc p₂ * i_cnt ≤ p₂ * (k + 2) := Nat.mul_le_mul_left _ (le_trans hi_le (Nat.le_add_right k 2))
                _ ≤ p₂ ^ 2 * (k + 2) := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_of_pos_left p₂ (by omega))
                _ = (k + 2) * p₂ ^ 2 := by ring
            have hle2 : p₂ * (i_cnt * ostQ a r) ≤ (k + 2) * p₂ ^ 2 * ostQ a r := by
              rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hle1
            have heq : r + u_star - 2 = r + (u_star - 2) := by omega
            rw [heq]; omega
          have hq_pos' := ostQ_pos ha (r + u_star)
          rw [mul_add]; omega
        have hlo_lt_next : p₂ * (y_A + i_cnt * ostQ a r) < ostQ a (r + u_star + 1) := by
          have hrec : ostQ a (r + u_star + 1) = a * ostQ a (r + u_star) + ostQ a (r + u_star - 1) := by
            have heq1 : r + u_star + 1 = (r + u_star - 1) + 2 := by omega
            have heq2 : r + u_star = (r + u_star - 1) + 1 := by omega
            rw [heq1, heq2]; unfold ostQ; rfl
          have hq_le1 : ostQ a (r + u_star) ≤ a * ostQ a (r + u_star) := Nat.le_mul_of_pos_left _ ha
          have hq_le2 : ostQ a (r + u_star - 2) ≤ ostQ a (r + u_star - 1) := ostQ_le_of_le ha (by omega)
          omega
        have hlo_hi0 : ∀ j ≥ r + u_star + 1, ostDigit a (p₂ * (y_A + i_cnt * ostQ a r)) j = 0 :=
          ostDigit_eq_zero_of_lt_ostQ ha hlo_lt_next
        have hlo_top1 : ostDigit a (p₂ * (y_A + i_cnt * ostQ a r)) (r + u_star) = 1 := by
          have hsum_r : ∑ j ∈ range (r + u_star + 1), ostDigit a (p₂ * (y_A + i_cnt * ostQ a r)) j * ostQ a j =
              p₂ * (y_A + i_cnt * ostQ a r) := by
            conv_rhs => rw [← ostSum_eval ha (p₂ * (y_A + i_cnt * ostQ a r))]
            symm; refine Finset.sum_subset ?_ fun j _ hnot => ?_
            · intro j hj; rw [mem_ostSupp_iff ha] at hj; rw [mem_range]
              by_contra hge; exact hj (hlo_hi0 j (by omega))
            · rw [mem_ostSupp_iff ha, not_not] at hnot; rw [hnot, zero_mul]
          rw [Finset.sum_range_succ] at hsum_r
          have hrem_lt := ostQ_sum_lt ha (ostDigit_admissible ha (p₂ * (y_A + i_cnt * ostQ a r))) (r + u_star)
          have h2q : ostQ a (r + u_star) + ostQ a (r + u_star - 2) ≤ 2 * ostQ a (r + u_star) := by
            have := ostQ_le_of_le ha (show r + u_star - 2 ≤ r + u_star by omega); omega
          have hge1 : 1 ≤ ostDigit a (p₂ * (y_A + i_cnt * ostQ a r)) (r + u_star) := by
            by_contra h0; have : ostDigit a (p₂ * (y_A + i_cnt * ostQ a r)) (r + u_star) = 0 := by omega
            rw [this, zero_mul, add_zero] at hsum_r; omega
          have hle1 : ostDigit a (p₂ * (y_A + i_cnt * ostQ a r)) (r + u_star) < 2 := by
            by_contra h2; have : 2 * ostQ a (r + u_star) ≤ ostDigit a (p₂ * (y_A + i_cnt * ostQ a r)) (r + u_star) * ostQ a (r + u_star) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          omega
        have hmerge := ostSum_single_merge ha (M := r + u_star + 1) (by omega)
          hlo_hi0 (by simpa using hlo_top1) hhi_lo0
          (by rw [hrew_b, show r + u_star + 1 = r + t_shift - L_bot by omega]; exact hhi_spec.2.1)
          (by rw [hrew_b, show r + u_star + 1 + 2 = r + t_shift - L_bot + 2 by omega]; exact hhi_spec.2.2.1)
        have ha_le_sum : a ≤ ostSum a (p₂ * (y_A + i_cnt * ostQ a r)) + ostSum a (p₂ * (b_mult * ostQ a (r + t_shift))) := by
          have hmem : r + t_shift - L_bot ∈ ostSupp a (p₂ * (b_mult * ostQ a (r + t_shift))) := by
            rw [mem_ostSupp_iff ha, hrew_b, hhi_spec.2.1]; omega
          have h1 : a ≤ ostSum a (p₂ * (b_mult * ostQ a (r + t_shift))) := by
            unfold ostSum
            have h2 := Finset.single_le_sum (f := fun i => ostDigit a (p₂ * (b_mult * ostQ a (r + t_shift))) i)
              (fun _ _ => Nat.zero_le _) hmem
            have hdig_a : ostDigit a (p₂ * (b_mult * ostQ a (r + t_shift))) (r + t_shift - L_bot) = a := by
              rw [hrew_b]; exact hhi_spec.2.1
            rw [hdig_a] at h2; exact h2
          omega
        rw [hyB_eq, hmerge]
        push_cast [Nat.cast_sub ha_le_sum]
        dsimp [C_b]; ring
    rw [Finset.sum_congr rfl fun ω _ => hval ω,
        sum_sign_bool_two_val hk (fun ω => if ω = fun _ => false then C_b else C_b - (a : ℤ)) C_b (C_b - (a : ℤ)) (if_pos rfl) (fun ω hω => if_neg hω)]
    ring

/-- **Paper: D14 §4, Lemma `lem:ostrowski_kcube_iso` (Greedy Threshold `k`-Cube Isolation for `s_{α_a}`)**:
Direct statement matching D14 §4. -/
theorem lem_ostrowski_kcube_iso {a k p₁ p₂ : ℕ}
    (ha : 1 ≤ a) (hk : 1 ≤ k) (hp₁ : 1 ≤ p₁) (hp12 : p₁ < p₂) :
    ∃ b_mult L_bot u_star t_shift d_lo u_hi R_min : ℕ,
      1 ≤ b_mult ∧ 3 ≤ u_star ∧ t_shift = u_star + L_bot + 1 ∧ d_lo ≤ R_min ∧
      ∀ r ≥ R_min,
        let c_base := (ostQ a (r + u_star) - 1) / (p₂ * ostQ a r)
        let y_A := c_base * ostQ a r
        let y_B := c_base * ostQ a r + b_mult * ostQ a (r + t_shift)
        ∀ (n_lo n_hi : ℕ) (h_lo h_hi : Fin k → ℕ),
          (∀ i ≥ r - d_lo, ostDigit a n_lo i = 0) →
          (∀ i < r + t_shift + u_hi + 2, ostDigit a n_hi i = 0) →
          (∀ j i, i ≥ r - d_lo → ostDigit a (h_lo j) i = 0) →
          (∀ j i, i < r + t_shift + u_hi + 2 → ostDigit a (h_hi j) i = 0) →
          let n_ext := n_lo + n_hi
          let h : Fin k → ℕ := fun j => h_lo j + ostQ a r + h_hi j
          (kCubeDiff k (fun x => (ostSum a (p₁ * x) : ℤ)) h (n_ext + y_B) -
           kCubeDiff k (fun x => (ostSum a (p₁ * x) : ℤ)) h (n_ext + y_A) = 0) ∧
          (kCubeDiff k (fun x => (ostSum a (p₂ * x) : ℤ)) h (n_ext + y_B) -
           kCubeDiff k (fun x => (ostSum a (p₂ * x) : ℤ)) h (n_ext + y_A) = (a : ℤ)) := by
  obtain ⟨b_mult, L_bot, u_star, t_shift, d_lo, u_hi, R_min, h1, h2, h3, h4, hspec⟩ :=
    lem_ostrowski_kcube_iso_with_split ha hk hp₁ hp12
  exact ⟨b_mult, L_bot, u_star, t_shift, d_lo, u_hi, R_min, h1, h2, h3, h4,
    fun r hr n_lo n_hi h_lo h_hi h5 h6 h7 h8 =>
      let ⟨_, h9, h10⟩ := (hspec r hr).2 n_lo n_hi h_lo h_hi h5 h6 h7 h8
      ⟨h9, h10⟩⟩

/-- **Paper: D14 §4, Lemma `lem:ostrowski_pair_iso` (Ostrowski Pair Isolation with `|w₁| ≠ |w₂|`)**:
For every `a ≥ 1` and `1 ≤ p₁ < p₂`, there exist guard-window widths `d_lo, B_ost, B_pair, R_min : ℕ`
such that for every scale `r ≥ R_min`, there exist a local configuration `y_star` and an offset
`h ∈ {q_r, q_r + q_{r + B_ost}}` and integer increments `w₁, w₂ : ℤ` with `|w₁| ≠ |w₂|` such that
for every exterior `n_ext = n_lo + n_hi` (`n_lo` supported below `r - d_lo`, `n_hi` supported on
`[r + B_pair, ∞)`):
- `(ostSum a (p₁ * (n_ext + y_star + h)) : ℤ) - (ostSum a (p₁ * (n_ext + y_star)) : ℤ) = w₁`,
- `(ostSum a (p₂ * (n_ext + y_star + h)) : ℤ) - (ostSum a (p₂ * (n_ext + y_star)) : ℤ) = w₂`. -/
theorem lem_ostrowski_pair_iso {a p₁ p₂ : ℕ}
    (ha : 1 ≤ a) (hp₁ : 1 ≤ p₁) (hp12 : p₁ < p₂) :
    ∃ d_lo B_ost B_pair R_min : ℕ, d_lo ≤ R_min ∧ B_ost ≤ B_pair ∧
      ∀ r ≥ R_min,
        ∃ y_star h : ℕ, (h = ostQ a r ∨ h = ostQ a r + ostQ a (r + B_ost)) ∧
          ∃ w₁ w₂ : ℤ, |w₁| ≠ |w₂| ∧
            ∀ n_lo n_hi : ℕ,
              (∀ i ≥ r - d_lo, ostDigit a n_lo i = 0) →
              (∀ i < r + B_pair, ostDigit a n_hi i = 0) →
              ((ostSum a (p₁ * (n_lo + n_hi + y_star + h)) : ℤ) -
               (ostSum a (p₁ * (n_lo + n_hi + y_star)) : ℤ) = w₁) ∧
              ((ostSum a (p₂ * (n_lo + n_hi + y_star + h)) : ℤ) -
               (ostSum a (p₂ * (n_lo + n_hi + y_star)) : ℤ) = w₂) := by
  obtain ⟨b_mult, L_bot, u_star, t_shift, d_lo, u_hi, R_min, hb1, hu3, ht_eq, hd_le, hk1⟩ :=
    lem_ostrowski_kcube_iso_with_split (k := 1) ha le_rfl hp₁ hp12
  set B_win : ℕ := t_shift + u_hi + 2
  set B_ost : ℕ := B_win + d_lo + 4
  set B_pair : ℕ := B_ost + B_win + 1
  refine ⟨d_lo, B_ost, B_pair, R_min, hd_le, by dsimp [B_pair]; omega, fun r hr => ?_⟩
  set c_base := (ostQ a (r + u_star) - 1) / (p₂ * ostQ a r)
  set y_A := c_base * ostQ a r
  set y_B := c_base * ostQ a r + b_mult * ostQ a (r + t_shift)
  set r' := r + B_ost
  have hr' : R_min ≤ r' := by omega
  set c_base' := (ostQ a (r' + u_star) - 1) / (p₂ * ostQ a r')
  set y_A' := c_base' * ostQ a r'
  set y_B' := c_base' * ostQ a r' + b_mult * ostQ a (r' + t_shift)
  have hk1_eval : ∀ (f : ℕ → ℤ) (x r0 : ℕ),
      kCubeDiff 1 f (fun (_ : Fin 1) => 0 + ostQ a r0 + 0) x = f x - f (x + ostQ a r0) := by
    intro f x r0
    unfold kCubeDiff
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} := by
      ext ω; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      cases h0 : ω 0
      · left; funext i; fin_cases i; exact h0
      · right; funext i; fin_cases i; exact h0
    have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
      intro h; have := congrFun h 0; simp at this
    rw [huniv, Finset.sum_pair hne]; simp; ring
  -- Extract window-split and k=1 relations at r and r'
  have hspec_r := hk1 r hr
  have hspec_r' := hk1 r' hr'
  -- Single-window increment lemma at any scale r0 ≥ R_min:
  have hwin_inc : ∀ (r0 : ℕ) (hr0 : R_min ≤ r0) (n_lo n_hi : ℕ),
      (∀ i ≥ r0 - d_lo, ostDigit a n_lo i = 0) →
      (∀ i < r0 + B_win, ostDigit a n_hi i = 0) →
      ∀ (y_star : ℕ),
        (y_star = ((ostQ a (r0 + u_star) - 1) / (p₂ * ostQ a r0)) * ostQ a r0 ∨
         y_star = ((ostQ a (r0 + u_star) - 1) / (p₂ * ostQ a r0)) * ostQ a r0 + b_mult * ostQ a (r0 + t_shift)) →
        ∀ (p : ℕ), 1 ≤ p → p ≤ p₂ →
          ((ostSum a (p * (n_lo + n_hi + y_star + ostQ a r0)) : ℤ) -
           (ostSum a (p * (n_lo + n_hi + y_star)) : ℤ)) =
          ((ostSum a (p * (y_star + ostQ a r0)) : ℤ) - (ostSum a (p * y_star) : ℤ)) := by
    intro r0 hr0 n_lo n_hi hlo hhi y_star hy p hp1 hpp2
    have hsp := (hk1 r0 hr0).2 n_lo n_hi (fun _ => 0) (fun _ => 0) hlo
      (fun i hi => hhi i (by dsimp [B_win]; omega))
      (fun _ _ _ => by rw [ostDigit_zero ha]) (fun _ _ _ => by rw [ostDigit_zero ha])
    have h1 := hsp.1 p hp1 hpp2 (fun _ => true) y_star hy
    have h0 := hsp.1 p hp1 hpp2 (fun _ => false) y_star hy
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, zero_add, add_zero,
      one_mul, zero_mul, ↓reduceIte, Bool.false_eq_true] at h1 h0
    rw [h1, h0]; push_cast; ring
  -- Local increments at r and r':
  set u₁ : ℤ := (ostSum a (p₁ * (y_A + ostQ a r)) : ℤ) - (ostSum a (p₁ * y_A) : ℤ)
  set u₂ : ℤ := (ostSum a (p₂ * (y_A + ostQ a r)) : ℤ) - (ostSum a (p₂ * y_A) : ℤ)
  set v₁ : ℤ := (ostSum a (p₁ * (y_B + ostQ a r)) : ℤ) - (ostSum a (p₁ * y_B) : ℤ)
  set v₂ : ℤ := (ostSum a (p₂ * (y_B + ostQ a r)) : ℤ) - (ostSum a (p₂ * y_B) : ℤ)
  set u₁' : ℤ := (ostSum a (p₁ * (y_A' + ostQ a r')) : ℤ) - (ostSum a (p₁ * y_A') : ℤ)
  set u₂' : ℤ := (ostSum a (p₂ * (y_A' + ostQ a r')) : ℤ) - (ostSum a (p₂ * y_A') : ℤ)
  set v₁' : ℤ := (ostSum a (p₁ * (y_B' + ostQ a r')) : ℤ) - (ostSum a (p₁ * y_B') : ℤ)
  set v₂' : ℤ := (ostSum a (p₂ * (y_B' + ostQ a r')) : ℤ) - (ostSum a (p₂ * y_B') : ℤ)
  -- Relations from k=1 kCubeDiff at (0, 0): v₁ = u₁, v₂ = u₂ - a, and v₁' = u₁', v₂' = u₂' - a!
  have hrel_r : v₁ = u₁ ∧ v₂ = u₂ - (a : ℤ) := by
    have h0 := hspec_r.2 0 0 (fun _ => 0) (fun _ => 0)
      (fun _ _ => by rw [ostDigit_zero ha]) (fun _ _ => by rw [ostDigit_zero ha])
      (fun _ _ _ => by rw [ostDigit_zero ha]) (fun _ _ _ => by rw [ostDigit_zero ha])
    have h1 := h0.2.1; have h2 := h0.2.2
    rw [hk1_eval, hk1_eval] at h1 h2
    simp only [zero_add] at h1 h2
    dsimp [u₁, u₂, v₁, v₂]; constructor <;> linarith
  have hrel_r' : v₁' = u₁' ∧ v₂' = u₂' - (a : ℤ) := by
    have h0 := hspec_r'.2 0 0 (fun _ => 0) (fun _ => 0)
      (fun _ _ => by rw [ostDigit_zero ha]) (fun _ _ => by rw [ostDigit_zero ha])
      (fun _ _ _ => by rw [ostDigit_zero ha]) (fun _ _ _ => by rw [ostDigit_zero ha])
    have h1 := h0.2.1; have h2 := h0.2.2
    rw [hk1_eval, hk1_eval] at h1 h2
    simp only [zero_add] at h1 h2
    dsimp [u₁', u₂', v₁', v₂']; constructor <;> linarith
  -- Two-window additive increment lemma for y_* = y₁ + y₂ (y₁ ∈ {y_A, y_B}, y₂ ∈ {y_A', y_B'}), h = q_r + q_{r'}!
  have htwo_win : ∀ (y₁ y₂ : ℕ), (y₁ = y_A ∨ y₁ = y_B) → (y₂ = y_A' ∨ y₂ = y_B') →
      ∀ (n_lo n_hi : ℕ),
        (∀ i ≥ r - d_lo, ostDigit a n_lo i = 0) →
        (∀ i < r + B_pair, ostDigit a n_hi i = 0) →
        ∀ (p : ℕ), 1 ≤ p → p ≤ p₂ →
          ((ostSum a (p * (n_lo + n_hi + (y₁ + y₂) + (ostQ a r + ostQ a r'))) : ℤ) -
           (ostSum a (p * (n_lo + n_hi + (y₁ + y₂))) : ℤ)) =
          (((ostSum a (p * (y₁ + ostQ a r)) : ℤ) - (ostSum a (p * y₁) : ℤ)) +
           ((ostSum a (p * (y₂ + ostQ a r')) : ℤ) - (ostSum a (p * y₂) : ℤ))) := by
    intro y₁ y₂ hy₁ hy₂ n_lo n_hi hnlo hnhi p hp1 hpp2
    have hhi_supp : ∀ (i_cnt : ℕ), i_cnt ≤ 1 →
        ∀ j < r + B_win, ostDigit a (y₂ + i_cnt * ostQ a r' + n_hi) j = 0 := by
      intro i_cnt hi_cnt j hj
      have hy2_supp := hspec_r'.1 y₂ hy₂ i_cnt hi_cnt
      have hdisj := ostDigit_add_disjoint ha (M := r' + B_win)
        (fun i hi => hy2_supp.2 i (by dsimp [B_win] at hi; omega))
        (fun i hi => hnhi i (by dsimp [B_pair, r'] at hi ⊢; omega))
      rw [hdisj.1]; dsimp only
      rw [hy2_supp.1 j (by dsimp [r', B_ost]; omega), hnhi j (by dsimp [B_pair, B_ost]; omega)]
    have hsplit_r_1 := (hspec_r.2 n_lo (y₂ + 1 * ostQ a r' + n_hi) (fun _ => 0) (fun _ => 0)
      hnlo (fun i hi => hhi_supp 1 le_rfl i (by dsimp [B_win]; omega))
      (fun _ _ _ => by rw [ostDigit_zero ha]) (fun _ _ _ => by rw [ostDigit_zero ha])).1
      p hp1 hpp2 (fun _ => true) y₁ hy₁
    have hsplit_r_0 := (hspec_r.2 n_lo (y₂ + 0 * ostQ a r' + n_hi) (fun _ => 0) (fun _ => 0)
      hnlo (fun i hi => hhi_supp 0 (Nat.zero_le 1) i (by dsimp [B_win]; omega))
      (fun _ _ _ => by rw [ostDigit_zero ha]) (fun _ _ _ => by rw [ostDigit_zero ha])).1
      p hp1 hpp2 (fun _ => false) y₁ hy₁
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, zero_add, add_zero,
      one_mul, zero_mul, ↓reduceIte, Bool.false_eq_true] at hsplit_r_1 hsplit_r_0
    have harg1 : n_lo + n_hi + (y₁ + y₂) + (ostQ a r + ostQ a r') = n_lo + (y₂ + ostQ a r' + n_hi) + y₁ + ostQ a r := by ring
    have harg0 : n_lo + n_hi + (y₁ + y₂) = n_lo + (y₂ + n_hi) + y₁ := by ring
    rw [harg1, hsplit_r_1, harg0, hsplit_r_0]
    have hinc_r' := hwin_inc r' hr' 0 n_hi (fun _ _ => by rw [ostDigit_zero ha])
      (fun i hi => hnhi i (by dsimp [B_pair, r'] at hi ⊢; omega)) y₂ hy₂ p hp1 hpp2
    have harg1' : y₂ + ostQ a r' + n_hi = 0 + n_hi + y₂ + ostQ a r' := by ring
    have harg0' : y₂ + n_hi = 0 + n_hi + y₂ := by ring
    rw [harg1', harg0']
    push_cast; linarith
  -- Case split on |u₁| ≠ |u₂|, |v₁| ≠ |v₂|, else 3-choice on (y_A + y_A', y_B + y_A', y_B + y_B')!
  by_cases hA : |u₁| ≠ |u₂|
  · refine ⟨y_A, ostQ a r, Or.inl rfl, u₁, u₂, hA, fun n_lo n_hi hnlo hnhi => ?_⟩
    exact ⟨hwin_inc r hr n_lo n_hi hnlo (fun i hi => hnhi i (by dsimp [B_pair, B_ost]; omega)) y_A (Or.inl rfl) p₁ hp₁ hp12.le,
           hwin_inc r hr n_lo n_hi hnlo (fun i hi => hnhi i (by dsimp [B_pair, B_ost]; omega)) y_A (Or.inl rfl) p₂ (by omega) le_rfl⟩
  · by_cases hB : |v₁| ≠ |v₂|
    · refine ⟨y_B, ostQ a r, Or.inl rfl, v₁, v₂, hB, fun n_lo n_hi hnlo hnhi => ?_⟩
      exact ⟨hwin_inc r hr n_lo n_hi hnlo (fun i hi => hnhi i (by dsimp [B_pair, B_ost]; omega)) y_B (Or.inr rfl) p₁ hp₁ hp12.le,
             hwin_inc r hr n_lo n_hi hnlo (fun i hi => hnhi i (by dsimp [B_pair, B_ost]; omega)) y_B (Or.inr rfl) p₂ (by omega) le_rfl⟩
    · -- Three candidates with same first coordinate u₁ + u₁' and 3 distinct second coordinates
      -- spaced by a ≥ 1: u₂ + u₂', u₂ + u₂' - a, u₂ + u₂' - 2a! At most 2 can have |·| = |u₁ + u₁'|!
      by_cases hAA : |u₁ + u₁'| ≠ |u₂ + u₂'|
      · refine ⟨y_A + y_A', ostQ a r + ostQ a r', Or.inr rfl, u₁ + u₁', u₂ + u₂', hAA, fun n_lo n_hi hnlo hnhi => ?_⟩
        exact ⟨htwo_win y_A y_A' (Or.inl rfl) (Or.inl rfl) n_lo n_hi hnlo hnhi p₁ hp₁ hp12.le,
               htwo_win y_A y_A' (Or.inl rfl) (Or.inl rfl) n_lo n_hi hnlo hnhi p₂ (by omega) le_rfl⟩
      · by_cases hBA : |v₁ + u₁'| ≠ |v₂ + u₂'|
        · refine ⟨y_B + y_A', ostQ a r + ostQ a r', Or.inr rfl, v₁ + u₁', v₂ + u₂', hBA, fun n_lo n_hi hnlo hnhi => ?_⟩
          exact ⟨htwo_win y_B y_A' (Or.inr rfl) (Or.inl rfl) n_lo n_hi hnlo hnhi p₁ hp₁ hp12.le,
                 htwo_win y_B y_A' (Or.inr rfl) (Or.inl rfl) n_lo n_hi hnlo hnhi p₂ (by omega) le_rfl⟩
        · have hBB : |v₁ + v₁'| ≠ |v₂ + v₂'| := by
            push_neg at hAA hBA
            rw [hrel_r.1, hrel_r.2] at hBA
            rw [hrel_r.1, hrel_r.2, hrel_r'.1, hrel_r'.2]
            intro hEq
            have ha_pos : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
            have hBA' : |u₁ + u₁'| = |u₂ + u₂' - (a : ℤ)| := by
              rwa [show u₂ - (a : ℤ) + u₂' = u₂ + u₂' - (a : ℤ) by ring] at hBA
            have hEq' : |u₁ + u₁'| = |u₂ + u₂' - 2 * (a : ℤ)| := by
              rwa [show u₂ - (a : ℤ) + (u₂' - (a : ℤ)) = u₂ + u₂' - 2 * (a : ℤ) by ring] at hEq
            have h1 : |u₂ + u₂'| = |u₂ + u₂' - (a : ℤ)| := hAA.symm.trans hBA'
            have h2 : |u₂ + u₂' - (a : ℤ)| = |u₂ + u₂' - 2 * (a : ℤ)| := hBA'.symm.trans hEq'
            -- Three distinct numbers X, X - a, X - 2a cannot all have the same absolute value!
            rcases abs_eq_abs.mp h1 with h1a | h1b <;> rcases abs_eq_abs.mp h2 with h2a | h2b <;> linarith
          refine ⟨y_B + y_B', ostQ a r + ostQ a r', Or.inr rfl, v₁ + v₁', v₂ + v₂', hBB, fun n_lo n_hi hnlo hnhi => ?_⟩
          exact ⟨htwo_win y_B y_B' (Or.inr rfl) (Or.inr rfl) n_lo n_hi hnlo hnhi p₁ hp₁ hp12.le,
                 htwo_win y_B y_B' (Or.inr rfl) (Or.inr rfl) n_lo n_hi hnlo hnhi p₂ (by omega) le_rfl⟩

#print axioms eq_galois_id
#print axioms ostQ_binet
#print axioms ostDigit_unique
#print axioms ostSum_single_merge
#print axioms lem_ostrowski_spans_a
#print axioms lem_ostrowski_spans_b
#print axioms lem_ostrowski_spans_c
#print axioms lem_ostrowski_spans_d
#print axioms lem_ostrowski_kcube_iso
#print axioms lem_ostrowski_pair_iso

end DigitSums.D14Ostrowski
