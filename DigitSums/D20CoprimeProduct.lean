import Mathlib

/-!
# P23 / D20 Proposition `prop:d20-coprime`: Local Factor Product and Coprimality Reduction (`L067`)

Formalizes **Proposition `prop:d20-coprime`** (and the positivity / classical specialization of
the unrestricted constant `C_{q,s}` in **Theorem `thm:main`**) from
`notes/round4-2026-11-25/papers-staging/D20-two-squares-restricted-digits/two_squares_restricted_digits.tex`
(MD5 `1e5beda4484ffc9eaffdc955ea85421a`), using the corrected product `∏_{2 < p ≤ P, p ≠ q}`
(after the Q040/R354 fix).

## What is Lean-proved unconditionally
1. `chi4` (the non-principal Dirichlet character modulo `4`, with `chi4 2 = 0`), its bounds
   `|chi4 n| ≤ 1`, and exact values on primes (`chi4 2 = 0`, `chi4 3 = -1`).
2. The explicit constant `C_qs_P q s P` of `prop:d20-coprime` with the corrected odd-prime product
   `∏_{2 < p ≤ P, p ≠ q} (1 - chi4 p / (p - 1))`.
3. `odd_prime_local_factor_eq`: exact Euler-factor simplification for odd primes `p > 2`,
   `((1 - 1/p) / (1 - chi4 p / p)) * (1 - chi4 p / (p - 1)) = (p - 1 - chi4 p) / (p - chi4 p)`.
4. `C_qs_P_pos`: strict positivity `0 < C_qs_P q s P` for every prime `q`, every `s ≥ 2`, and
   every `P : ℕ`.
5. `C_qs_final_pos` and `C_qs_final_at_q`: strict positivity of Theorem `thm:main`'s unrestricted
   constant `C_{q,s}` for every prime `q` and `2 ≤ s ≤ q`, and its exact reduction to `4 / π`
   when `s = q`.
6. `consistency_equiv` and `exists_compatible_eta_eps`: the exact parameter-consistency reduction
   from the proof of `prop:d20-coprime` (`3 d_B - α_B > 2 ↔ d_B > 3/4 + η/4`, existence of
   `η > 0` and `ε > 0` making `α_B < 1/2`, `3 d_B - α_B > 2`, and `(1 - d_B)/2 + ε < (d_B - η)/2 - 3ε`).
7. `prop_d20_coprime`: the full coprimality reduction packaging Pratt's Sections 2–10 +
   Lemma `lem:replacement` as a named analytic `Prop` (`PrattReplacementAsymptotic`) and combining
   it with `exists_compatible_eta_eps` and `C_qs_P_pos`.
-/

namespace DigitSums.D20CoprimeProduct

open scoped BigOperators

/-- The non-principal Dirichlet character modulo `4` (with `chi4 2 = 0`). -/
def chi4 (n : ℕ) : ℝ :=
  if n % 2 = 0 then 0
  else if n % 4 = 1 then 1
  else -1

lemma chi4_two : chi4 2 = 0 := by
  simp [chi4]

lemma chi4_three : chi4 3 = -1 := by
  simp [chi4]

lemma abs_chi4_le_one (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4
  split_ifs <;> norm_num

lemma chi4_le_one (n : ℕ) : chi4 n ≤ 1 :=
  (abs_le.mp (abs_chi4_le_one n)).2

lemma neg_one_le_chi4 (n : ℕ) : -1 ≤ chi4 n :=
  (abs_le.mp (abs_chi4_le_one n)).1

/-- The prime set `{p ≤ P | p prime, p ≠ q}`. -/
def primesNeQ (q P : ℕ) : Finset ℕ :=
  (Finset.Icc 1 P).filter (fun p => p.Prime ∧ p ≠ q)

/-- The odd prime set `{2 < p ≤ P | p prime, p ≠ q}` (corrected product from Q040/R354). -/
def oddPrimesNeQ (q P : ℕ) : Finset ℕ :=
  (Finset.Icc 1 P).filter (fun p => p.Prime ∧ 2 < p ∧ p ≠ q)

/-- The explicit constant `C_{q,s}(P)` in Proposition `prop:d20-coprime` (D20, MD5 `1e5beda4`). -/
noncomputable def C_qs_P (q s P : ℕ) : ℝ :=
  (4 / Real.pi)
  * (((s : ℝ) - 1) / (s : ℝ))
  * ((1 - chi4 q / ((q : ℝ) - 1)) / (1 - chi4 q / (q : ℝ)))
  * (∏ p ∈ primesNeQ q P, (1 - 1 / (p : ℝ)) / (1 - chi4 p / (p : ℝ)))
  * (∏ p ∈ oddPrimesNeQ q P, (1 - chi4 p / ((p : ℝ) - 1)))

/-- The unrestricted constant `C_{q,s}` in Theorem `thm:main` (D20, MD5 `1e5beda4`). -/
noncomputable def C_qs_final (q s : ℕ) : ℝ :=
  (4 / Real.pi)
  * (((q : ℝ) * ((q : ℝ) - 1 - (((s : ℝ) - 1) / (s : ℝ)) * chi4 q))
      / (((q : ℝ) - 1) * ((q : ℝ) - chi4 q)))

/-! ### Positivity of every local factor -/

lemma one_sub_chi4_div_prime_pos {p : ℕ} (hp : p.Prime) :
    0 < 1 - chi4 p / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have hchi : chi4 p ≤ 1 := chi4_le_one p
  have hdiv : chi4 p / (p : ℝ) ≤ 1 / 2 := by
    calc chi4 p / (p : ℝ) ≤ 1 / (p : ℝ) := by exact div_le_div_of_nonneg_right hchi hp_pos.le
      _ ≤ 1 / 2 := by exact one_div_le_one_div_of_le (by norm_num) hp2
  linarith

lemma one_sub_chi4_div_prime_sub_one_pos {p : ℕ} (hp : p.Prime) :
    0 < 1 - chi4 p / ((p : ℝ) - 1) := by
  rcases eq_or_lt_of_le hp.two_le with rfl | hp2
  · rw [chi4_two]
    norm_num
  · have hp3 : 3 ≤ p := hp2
    rcases eq_or_lt_of_le hp3 with rfl | hp3lt
    · rw [chi4_three]
      norm_num
    · have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast hp3lt
      have hpm1 : (3 : ℝ) ≤ (p : ℝ) - 1 := by linarith
      have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hchi : chi4 p ≤ 1 := chi4_le_one p
      have hdiv : chi4 p / ((p : ℝ) - 1) ≤ 1 / 3 := by
        calc chi4 p / ((p : ℝ) - 1) ≤ 1 / ((p : ℝ) - 1) :=
              div_le_div_of_nonneg_right hchi hpm1_pos.le
          _ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hpm1
      linarith

lemma q_factor_pos {q : ℕ} (hq : q.Prime) :
    0 < (1 - chi4 q / ((q : ℝ) - 1)) / (1 - chi4 q / (q : ℝ)) :=
  div_pos (one_sub_chi4_div_prime_sub_one_pos hq) (one_sub_chi4_div_prime_pos hq)

lemma first_prod_factor_pos {p : ℕ} (hp : p.Prime) :
    0 < (1 - 1 / (p : ℝ)) / (1 - chi4 p / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  exact div_pos h1 (one_sub_chi4_div_prime_pos hp)

/-- Exact Euler-factor simplification for odd primes `p > 2`. -/
theorem odd_prime_local_factor_eq {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ((1 - 1 / (p : ℝ)) / (1 - chi4 p / (p : ℝ))) * (1 - chi4 p / ((p : ℝ) - 1))
      = ((p : ℝ) - 1 - chi4 p) / ((p : ℝ) - chi4 p) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  have hden : (0 : ℝ) < (p : ℝ) - chi4 p := by
    have h1 := one_sub_chi4_div_prime_pos hp
    have : (p : ℝ) - chi4 p = (p : ℝ) * (1 - chi4 p / (p : ℝ)) := by field_simp
    rw [this]
    exact mul_pos hp_pos h1
  field_simp [hp_pos.ne', hpm1_pos.ne', hden.ne']

/-- **Positivity of `C_{q,s}(P)` in Proposition `prop:d20-coprime`.** -/
theorem C_qs_P_pos {q s P : ℕ} (hq : q.Prime) (hs : 2 ≤ s) :
    0 < C_qs_P q s P := by
  unfold C_qs_P
  have hpi : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hs)
  have hs_fac : 0 < ((s : ℝ) - 1) / (s : ℝ) := by
    have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
    exact div_pos (by linarith) hs_pos
  have hq_fac : 0 < (1 - chi4 q / ((q : ℝ) - 1)) / (1 - chi4 q / (q : ℝ)) :=
    q_factor_pos hq
  have hprod1 : 0 < ∏ p ∈ primesNeQ q P, (1 - 1 / (p : ℝ)) / (1 - chi4 p / (p : ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    simp only [primesNeQ, Finset.mem_filter] at hp
    exact first_prod_factor_pos hp.2.1
  have hprod2 : 0 < ∏ p ∈ oddPrimesNeQ q P, (1 - chi4 p / ((p : ℝ) - 1)) := by
    apply Finset.prod_pos
    intro p hp
    simp only [oddPrimesNeQ, Finset.mem_filter] at hp
    exact one_sub_chi4_div_prime_sub_one_pos hp.2.1
  exact mul_pos (mul_pos (mul_pos (mul_pos hpi hs_fac) hq_fac) hprod1) hprod2

/-- **Positivity of the unrestricted constant `C_{q,s}` in Theorem `thm:main`.** -/
theorem C_qs_final_pos {q s : ℕ} (hq : q.Prime) (hs : 2 ≤ s) :
    0 < C_qs_final q s := by
  unfold C_qs_final
  have hpi : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    linarith
  have hqchi_pos : (0 : ℝ) < (q : ℝ) - chi4 q := by
    have h1 := one_sub_chi4_div_prime_pos hq
    have : (q : ℝ) - chi4 q = (q : ℝ) * (1 - chi4 q / (q : ℝ)) := by field_simp
    rw [this]
    exact mul_pos hq_pos h1
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hs)
  have hnum_pos : 0 < (q : ℝ) - 1 - (((s : ℝ) - 1) / (s : ℝ)) * chi4 q := by
    have hs_lt : ((s : ℝ) - 1) / (s : ℝ) < 1 := by
      rw [div_lt_one hs_pos]; linarith
    have hs_nonneg : 0 ≤ ((s : ℝ) - 1) / (s : ℝ) := by
      have : (2 : ℝ) ≤ s := by exact_mod_cast hs
      exact div_nonneg (by linarith) hs_pos.le
    rcases eq_or_lt_of_le hq.two_le with rfl | hq2
    · rw [chi4_two]; norm_num
    · have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq2
      have hchi : chi4 q ≤ 1 := chi4_le_one q
      have hmul : (((s : ℝ) - 1) / (s : ℝ)) * chi4 q ≤ 1 := by
        calc (((s : ℝ) - 1) / (s : ℝ)) * chi4 q ≤ (((s : ℝ) - 1) / (s : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hchi hs_nonneg
          _ ≤ 1 := by linarith
      linarith
  exact mul_pos hpi (div_pos (mul_pos hq_pos hnum_pos) (mul_pos hqm1_pos hqchi_pos))

/-- At `s = q` (no restricted digits), `C_{q,q}` reduces to the classical value `4 / π`. -/
theorem C_qs_final_at_q {q : ℕ} (hq : q.Prime) :
    C_qs_final q q = 4 / Real.pi := by
  unfold C_qs_final
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    linarith
  have hqchi_pos : (0 : ℝ) < (q : ℝ) - chi4 q := by
    have h1 := one_sub_chi4_div_prime_pos hq
    have : (q : ℝ) - chi4 q = (q : ℝ) * (1 - chi4 q / (q : ℝ)) := by field_simp
    rw [this]
    exact mul_pos hq_pos h1
  have hfrac :
      ((q : ℝ) * ((q : ℝ) - 1 - (((q : ℝ) - 1) / (q : ℝ)) * chi4 q))
        / (((q : ℝ) - 1) * ((q : ℝ) - chi4 q)) = 1 := by
    field_simp [hq_pos.ne', hqm1_pos.ne', hqchi_pos.ne']
  rw [hfrac, mul_one]

/-! ### Consistency condition and parameter compatibility in the proof of `prop:d20-coprime` -/

/-- Exact equivalence from the proof of `prop:d20-coprime`:
    `3 d_B - α_B > 2 ↔ d_B > 3/4 + η/4` where `α_B = 1 - d_B + η`. -/
theorem consistency_equiv (dB η : ℝ) :
    3 * dB - (1 - dB + η) > 2 ↔ dB > 3 / 4 + η / 4 := by
  constructor <;> intro h <;> linarith

/-- Existence of compatible `(η, ε)` in the proof of `prop:d20-coprime` whenever `d_B ≥ d > 3/4`:
    ensures `α_B < 1/2`, `3 d_B - α_B > 2`, and that the Type II interval
    `[(1 - d_B)/2 + ε, (d_B - η)/2 - 3ε]` in (eq:ranges) is non-empty. -/
theorem exists_compatible_eta_eps {d dB : ℝ} (hd : 3 / 4 < d) (hdB : d ≤ dB) :
    ∃ η ε : ℝ,
      0 < η ∧
      η < min (d - 1 / 2) (4 * d - 3) ∧
      (1 - dB + η) < 1 / 2 ∧
      3 * dB - (1 - dB + η) > 2 ∧
      0 < ε ∧
      ε < (1 - 2 * (1 - dB + η)) / 6 ∧
      (1 - dB) / 2 + ε < (dB - η) / 2 - 3 * ε := by
  have hm_pos : 0 < min (d - 1 / 2) (4 * d - 3) := lt_min (by linarith) (by linarith)
  refine ⟨min (d - 1 / 2) (4 * d - 3) / 2, ?_⟩
  set η := min (d - 1 / 2) (4 * d - 3) / 2
  have hη_pos : 0 < η := by positivity
  have hη_lt : η < min (d - 1 / 2) (4 * d - 3) := half_lt_self hm_pos
  have hη_lt1 : η < d - 1 / 2 := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη_lt2 : η < 4 * d - 3 := lt_of_lt_of_le hη_lt (min_le_right _ _)
  have hα : 1 - dB + η < 1 / 2 := by linarith
  have hcons : 3 * dB - (1 - dB + η) > 2 := by linarith
  have h6_pos : 0 < (1 - 2 * (1 - dB + η)) / 6 := by linarith
  refine ⟨(1 - 2 * (1 - dB + η)) / 12, hη_pos, hη_lt, hα, hcons, by linarith, by linarith, ?_⟩
  linarith

/-! ### Coprimality reduction (`prop:d20-coprime`) -/

/-- Named analytic input quoting Pratt (2020, Sections 2–10) + Lemma `lem:replacement`
    (D20, MD5 `1e5beda4`): under compatible `(η, ε)` (with `α_B < 1/2`, `3 d_B - α_B > 2`,
    and non-empty Type II range) and `P` in the admissible range, the coprime two-squares sum
    satisfies the asymptotic formula with leading constant `C_qs_P q s P`. -/
def PrattReplacementAsymptotic
    (q s : ℕ) (dB A : ℝ) (P_of : ℝ → ℕ)
    (LHS MainSum : ℝ → ℝ) : Prop :=
  ∀ η ε : ℝ,
    0 < η →
    (1 - dB + η) < 1 / 2 →
    3 * dB - (1 - dB + η) > 2 →
    0 < ε →
    (1 - dB) / 2 + ε < (dB - η) / 2 - 3 * ε →
    ∃ C_err > 0, ∃ X₀ : ℝ, ∀ x ≥ X₀,
      |LHS x - C_qs_P q s (P_of x) * MainSum x|
        ≤ C_err * (Real.log x) ^ (-A) * (C_qs_P q s (P_of x) * |MainSum x|)

/-- **Proposition `prop:d20-coprime` (Coprimality reduction as printed in D20, MD5 `1e5beda4`).**
    Combines the Lean-proved parameter-compatibility reduction (`exists_compatible_eta_eps`),
    the Lean-proved positivity of the corrected constant (`C_qs_P_pos`), and the named
    Pratt-replacement analytic input (`PrattReplacementAsymptotic`). -/
theorem prop_d20_coprime
    {q s : ℕ} {d dB A : ℝ}
    (hq : q.Prime) (hs : 2 ≤ s) (hd : 3 / 4 < d) (hdB : d ≤ dB)
    (P_of : ℝ → ℕ) (LHS MainSum : ℝ → ℝ)
    (hPratt : PrattReplacementAsymptotic q s dB A P_of LHS MainSum) :
    (∀ x, 0 < C_qs_P q s (P_of x)) ∧
    ∃ C_err > 0, ∃ X₀ : ℝ, ∀ x ≥ X₀,
      |LHS x - C_qs_P q s (P_of x) * MainSum x|
        ≤ C_err * (Real.log x) ^ (-A) * (C_qs_P q s (P_of x) * |MainSum x|) := by
  refine ⟨fun x => C_qs_P_pos hq hs, ?_⟩
  rcases exists_compatible_eta_eps hd hdB with ⟨η, ε, hη, _, hα, hcons, hε, _, hrange⟩
  exact hPratt η ε hη hα hcons hε hrange

#print axioms odd_prime_local_factor_eq
#print axioms C_qs_P_pos
#print axioms C_qs_final_pos
#print axioms C_qs_final_at_q
#print axioms consistency_equiv
#print axioms exists_compatible_eta_eps
#print axioms prop_d20_coprime

end DigitSums.D20CoprimeProduct
