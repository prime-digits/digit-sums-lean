import DigitSums.Intake.Q11757.DivisorAndLargeSieve
import DigitSums.Intake.Q11757.TermFullSteps23SubcaseA
import DigitSums.Intake.Q11757.CoveringP2AndB1B3Bridge
import DigitSums.Intake.Q11757.DuetAGroupedRadixPush
import DigitSums.H1.B1B5.SpecB1B5
import DigitSums.H1.App1219.R10785_Closures

/-!
# Intake Q11757: bridges to the tree

What the four delivered modules prove (all compile against the tree, std axioms):
* `DivisorAndLargeSieve`: the divisor bound `τ_k(n)^2 ≤ A₂ n^ε` (`tau_sq_subpoly`), PROVED
  unconditionally; the multiplicative large sieve enters only as the hypothesis structure
  `Lit_MultLargeSieve_Prim` (Iwaniec–Kowalski Thm 7.13), and `mult_large_sieve_dyadic_shell`
  is proved FROM it.
* `TermFullSteps23SubcaseA`: arithmetic falsifiers, the conductor split, Cauchy–Schwarz on a
  dyadic primitive-character shell, the bilinear shell bound from `Lit_MultLargeSieve_IK713`,
  and two one-line "assemblies" whose analytic inputs are hypotheses
  (`Lit_PropBaseEndblockChar` = Paper 1 `prop:base-endblock-char`, an internal open proposition,
  not literature; `hSubcaseA`, `hStep3`).
* `CoveringP2AndB1B3Bridge`: Abel summation (Appendix A conversion), and two assemblies that
  take `prop:struct-decomp`, `prop:high-full`, `prop:term-full`, `thm:main` as hypothesis
  structures/inequalities (triangle inequality only).
* `DuetAGroupedRadixPush`: the base-`b^m` block-digit identity and a geometric-series bound.

None of these discharges an open node of the tree: rows P1 1.1 (P2), 1.2 (b1), 5.3, 5.4 stay as
they are.  The divisor bound and the IK 7.13 interface are already in the tree
(`DigitSums.H1.R10785.Closures.tau_sq_subpoly`, `Lit_MultLargeSieve_Concrete`).

Bridges proved here:
1. `tauK_eq_specB1B5` / `specB1B5_tauK_sq_subpoly`: the delivered `tauK` IS the tree's
   `SpecB1B5.tauK` (used by `Node_SamplerTypeI`, `Node_TerminalR0`, ...), so the divisor bound
   holds for the tree's `τ_k` (all `k ≥ 1`).
2. `litMultLargeSieve_prim_of_concrete`: the tree's declared IK 7.13 input
   `Lit_MultLargeSieve_Concrete` yields the delivery's structure with `C_ls = 1`; so the delivery
   adds NO new literature input (also for its duplicate `Lit_MultLargeSieve_IK713`).
3. `not_lit_shiu1980_repaired`: the delivery's `Lit_Shiu1980_Repaired` (in
   `TermFullSteps23SubcaseA`) is FALSE as stated: its constant `C_shiu α β A₁` does not depend on
   the `n^ε`-constant `A₂` (Shiu 1980 Thm 1 has `≪_{A₁,A₂,α,β}`).  Counterexample: `g = 4^E` at
   `2^E`, `1` at `1`, `0` elsewhere, `x = y = 2^E`, `q = 1`.  (Also, its `∀ ε > 0, ... n ^ ε`
   hypothesis elaborates with `ε : ℕ`, so it only asks for polynomial growth.)  No delivered theorem uses it; it
   must not be used.  The tree's `Lit_Shiu1980_Repaired` (R10785 / TermFullRepaired, constant
   chosen after `A₂`) is the correct form.
-/

namespace Intake.Q11757.Bridge

open scoped BigOperators
open Finset

/-! ## 1. The delivered `τ_k` is the tree's `SpecB1B5.tauK` -/

theorem tauK_eq_specB1B5 (k n : ℕ) : Intake.Q11757.tauK k n = SpecB1B5.tauK k n := by
  induction k generalizing n with
  | zero => simp [Intake.Q11757.tauK, SpecB1B5.tauK]
  | succ k ih =>
    simp only [Intake.Q11757.tauK, SpecB1B5.tauK]
    exact Finset.sum_congr rfl fun d _ => ih d

/-- **Divisor bound for the tree's `τ_k`** (from the delivered `tau_sq_subpoly`). -/
theorem specB1B5_tauK_sq_subpoly (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ A₂ : ℝ, 0 < A₂ ∧ ∀ n : ℕ, 1 ≤ n →
      ((SpecB1B5.tauK k n : ℝ) ^ 2) ≤ A₂ * (n : ℝ) ^ ε := by
  obtain ⟨A₂, hA, h⟩ := Intake.Q11757.tau_sq_subpoly k hk ε hε
  exact ⟨A₂, hA, fun n hn => by rw [← tauK_eq_specB1B5]; exact h n hn⟩

/-! ## 2. The delivery's large-sieve hypothesis follows from the tree's IK 7.13 input -/

open DigitSums.H1.R10785.Closures in
/-- The tree's `Lit_MultLargeSieve_Concrete` (IK Thm 7.13 with the `q/φ(q)` weight) gives the
delivery's `Lit_MultLargeSieve_Prim` with `C_ls = 1`. -/
noncomputable def litMultLargeSieve_prim_of_concrete (hLS : Lit_MultLargeSieve_Concrete) :
    Intake.Q11757.Lit_MultLargeSieve_Prim where
  C_ls := 1
  hC_ls := one_pos
  bound := by
    intro Q N S hprim a _ _
    have hq : ∀ q ∈ Finset.Icc 1 Q,
        (∑ χ ∈ S q, ‖∑ n ∈ Finset.Icc 1 N, a n * χ n‖ ^ 2) ≤
          ((q : ℝ) / (q.totient : ℝ)) *
            ∑ χ ∈ primDirichletChars q, ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2 := by
      intro q hqm
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqm).1
      have hsub : S q ⊆ primDirichletChars q := by
        intro χ hχ
        simp only [primDirichletChars, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hprim q χ hχ
      have h1 : (∑ χ ∈ S q, ‖∑ n ∈ Finset.Icc 1 N, a n * χ n‖ ^ 2) ≤
          ∑ χ ∈ primDirichletChars q, ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      have htot : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hratio : (1 : ℝ) ≤ (q : ℝ) / (q.totient : ℝ) := by
        rw [one_le_div htot]; exact_mod_cast Nat.totient_le q
      have hnn : (0 : ℝ) ≤ ∑ χ ∈ primDirichletChars q,
          ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc _ ≤ _ := h1
        _ = 1 * _ := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hratio hnn
    calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ S q, ‖∑ n ∈ Finset.Icc 1 N, a n * χ n‖ ^ 2)
        ≤ ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
            ∑ χ ∈ primDirichletChars q, ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2 :=
          Finset.sum_le_sum hq
      _ ≤ ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := hLS Q N a
      _ = 1 * ((Q : ℝ) ^ 2 + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring

/-- The delivery's two copies of the IK 7.13 structure are the same statement. -/
def litIK713_of_prim (h : Intake.Q11757.Lit_MultLargeSieve_Prim) :
    Intake.Q11757.Lit_MultLargeSieve_IK713 where
  C_ls := h.C_ls
  hC_ls := h.hC_ls
  bound := h.bound

open DigitSums.H1.R10785.Closures in
/-- The delivered Step 3 bilinear shell bound, with the large sieve supplied by the tree's
declared IK 7.13 input (`C_ls = 1`). -/
theorem step3_bilinear_shell_of_concrete (hLS : Lit_MultLargeSieve_Concrete)
    (R M N₁ : ℕ) (hR : 1 ≤ R) (hM : 1 ≤ M) (hN₁ : 1 ≤ N₁)
    (S : ∀ q : ℕ, Finset (DirichletCharacter ℂ q))
    (hprim : ∀ q, ∀ χ ∈ S q, χ.IsPrimitive) (a b : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc R (2 * R), ∑ χ ∈ S q,
      ‖∑ m ∈ Finset.Icc 1 M, a m * χ m‖ * ‖∑ n ∈ Finset.Icc 1 N₁, b n * χ n‖) ^ 2
      ≤ ((((2 * R : ℕ) : ℝ) ^ 2 + (M : ℝ)) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
        ((((2 * R : ℕ) : ℝ) ^ 2 + (N₁ : ℝ)) * ∑ n ∈ Finset.Icc 1 N₁, ‖b n‖ ^ 2) := by
  have h := Intake.Q11757.prop_term_full_step3_bilinear_large_sieve_shell
    (litIK713_of_prim (litMultLargeSieve_prim_of_concrete hLS)) R M N₁ hR hM hN₁ S hprim a b
  simpa [litIK713_of_prim, litMultLargeSieve_prim_of_concrete] using h

/-! ## 3. The delivery's `Lit_Shiu1980_Repaired` is false as stated -/

/-- The counterexample weight: `1` at `1`, `4^E` at `2^E`, `0` elsewhere. -/
noncomputable def shiuBad (E : ℕ) (n : ℕ) : ℝ :=
  if n = 1 then 1 else if n = 2 ^ E then (4 : ℝ) ^ E else 0

lemma shiuBad_nonneg (E n : ℕ) : 0 ≤ shiuBad E n := by
  unfold shiuBad; split_ifs <;> positivity

lemma shiuBad_le (E n : ℕ) : shiuBad E n ≤ (4 : ℝ) ^ E := by
  unfold shiuBad
  split_ifs
  · exact one_le_pow₀ (by norm_num)
  · exact le_rfl
  · positivity

lemma shiuBad_mult (E : ℕ) (hE : 1 ≤ E) (m n : ℕ) (hmn : Nat.Coprime m n) :
    shiuBad E (m * n) = shiuBad E m * shiuBad E n := by
  have h2E : 2 ^ E ≠ 1 := by
    have : 1 < 2 ^ E := Nat.one_lt_two_pow (by omega)
    omega
  by_cases hm : m = 1
  · subst hm; simp [shiuBad]
  by_cases hn : n = 1
  · subst hn; simp [shiuBad]
  -- neither is 1: the product is not 1, and is `2^E` only if both share the prime 2
  have hprod1 : m * n ≠ 1 := fun h => hm (Nat.eq_one_of_mul_eq_one_right h)
  have hmE : m = 2 ^ E → shiuBad E n = 0 := by
    intro hm2
    unfold shiuBad
    rw [if_neg hn]
    by_cases hn2 : n = 2 ^ E
    · exfalso
      have h2m : 2 ∣ m := by rw [hm2]; exact dvd_pow_self 2 (by omega)
      have h2n : 2 ∣ n := by rw [hn2]; exact dvd_pow_self 2 (by omega)
      have := Nat.dvd_gcd h2m h2n
      rw [hmn.gcd_eq_one] at this
      exact absurd this (by norm_num)
    · rw [if_neg hn2]
  have hprodE : m * n ≠ 2 ^ E := by
    intro h
    -- `m ∣ 2^E`, `m ≠ 1` so `2 ∣ m`; likewise `2 ∣ n`; contradiction with coprimality
    have hm2 : 2 ∣ m := by
      have hmd : m ∣ 2 ^ E := h ▸ dvd_mul_right m n
      obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hmd
      have : i ≠ 0 := by rintro rfl; simp at hi; exact hm hi
      rw [hi]; exact dvd_pow_self 2 this
    have hn2 : 2 ∣ n := by
      have hnd : n ∣ 2 ^ E := h ▸ dvd_mul_left n m
      obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hnd
      have : i ≠ 0 := by rintro rfl; simp at hi; exact hn hi
      rw [hi]; exact dvd_pow_self 2 this
    have := Nat.dvd_gcd hm2 hn2
    rw [hmn.gcd_eq_one] at this
    exact absurd this (by norm_num)
  have hl : shiuBad E (m * n) = 0 := by unfold shiuBad; rw [if_neg hprod1, if_neg hprodE]
  rw [hl]
  by_cases hm2 : m = 2 ^ E
  · rw [hmE hm2, mul_zero]
  · have : shiuBad E m = 0 := by unfold shiuBad; rw [if_neg hm, if_neg hm2]
    rw [this, zero_mul]

lemma shiuBad_ppow (E : ℕ) (p e : ℕ) (hp : p.Prime) : shiuBad E (p ^ e) ≤ (4 : ℝ) ^ e := by
  unfold shiuBad
  split_ifs with h1 h2
  · exact one_le_pow₀ (by norm_num)
  · -- `p^e = 2^E` forces `e = E` (when `E ≥ 1`) or `e = 0 = E`
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he; simp at h1
    · have hp2 : p = 2 := by
        have hpd : p ∣ 2 ^ E := by rw [← h2]; exact dvd_pow_self p (by omega)
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hpd)
      subst hp2
      have : e = E := Nat.pow_right_injective (le_refl 2) h2
      simp [this]
  · positivity

/-- **The delivered `Lit_Shiu1980_Repaired` is uninhabited** (its constant ignores `A₂`). -/
theorem not_lit_shiu1980_repaired (L : Intake.Q11757.Lit_Shiu1980_Repaired) : False := by
  set C := L.C_shiu (1 / 4) (1 / 4) 4 with hCdef
  obtain ⟨E0, hE0⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  set E := E0 + 2 with hEdef
  have hE2 : 2 ≤ E := by omega
  have hE1 : 1 ≤ E := by omega
  have hCE : C < (2 : ℝ) ^ E :=
    lt_of_lt_of_le hE0 (pow_le_pow_right₀ (by norm_num) (by omega))
  set x : ℝ := (2 : ℝ) ^ E with hxdef
  have hx1 : (1 : ℝ) ≤ x := one_le_pow₀ (by norm_num)
  have hx2 : (2 : ℝ) ≤ x := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ E := pow_le_pow_right₀ (by norm_num) hE1
  have hfloor : ⌊x⌋₊ = 2 ^ E := by
    rw [hxdef]
    have := Nat.floor_natCast (R := ℝ) (2 ^ E)
    simpa using this
  have hsubpoly : ∀ ε > 0, ∃ A₂ > 0, ∀ n ≥ 1, shiuBad E n ≤ A₂ * (n : ℝ) ^ ε := by
    intro ε hε
    refine ⟨(4 : ℝ) ^ E, by positivity, fun n hn => ?_⟩
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := one_le_pow₀ (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    calc shiuBad E n ≤ (4 : ℝ) ^ E := shiuBad_le E n
      _ = (4 : ℝ) ^ E * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hxβ : x ^ (1 / 4 : ℝ) ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hq : ((1 : ℕ) : ℝ) ≤ x ^ (1 - 1 / 4 : ℝ) := by
    rw [Nat.cast_one]; exact Real.one_le_rpow hx1 (by norm_num)
  have hb := L.bound (1 / 4) (1 / 4) 4 (shiuBad E) x x 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (shiuBad_nonneg E) (shiuBad_mult E hE1)
    (fun p e hp => shiuBad_ppow E p e hp) hsubpoly hx2 hxβ le_rfl le_rfl hq (by simp)
  rw [← hCdef] at hb
  -- the left side is at least `g(2^E) = 4^E`
  have hmem : 2 ^ E ∈ (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ => x - x < (n : ℝ) ∧ n % 1 = 0 % 1) := by
    rw [Finset.mem_filter, Finset.mem_Icc, hfloor]
    refine ⟨⟨Nat.one_le_two_pow, le_rfl⟩, ?_, by simp [Nat.mod_one]⟩
    rw [sub_self]; positivity
  have hLHS : (4 : ℝ) ^ E ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ => x - x < (n : ℝ) ∧ n % 1 = 0 % 1), shiuBad E n := by
    have h := Finset.single_le_sum (f := shiuBad E) (fun n _ => shiuBad_nonneg E n) hmem
    have hv : shiuBad E (2 ^ E) = (4 : ℝ) ^ E := by
      have : 2 ^ E ≠ 1 := by have := Nat.one_lt_two_pow (n := E) (by omega); omega
      unfold shiuBad
      rw [if_neg this, if_pos rfl]
    linarith
  -- on primes the weight vanishes (`2^E` is not prime for `E ≥ 2`)
  have hprimes : (∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ 1),
      shiuBad E p / (p : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hne : p ≠ 2 ^ E := by
      intro h
      have h2 : 2 ∣ p := by rw [h]; exact dvd_pow_self 2 (by omega)
      have h2p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).1 h2
      have h4 : 4 ≤ 2 ^ E := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hE2
      omega
    have : shiuBad E p = 0 := by
      unfold shiuBad
      rw [if_neg hpp.one_lt.ne', if_neg hne]
    rw [this, zero_div]
  rw [hprimes, Real.exp_zero, mul_one] at hb
  -- the right side is `C · 2^E / (E log 2) < 4^E`
  have hlog : Real.log x = E * Real.log 2 := by rw [hxdef, Real.log_pow]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hElog : (1 : ℝ) ≤ E * Real.log 2 := by
    have hE2r : (2 : ℝ) ≤ E := by exact_mod_cast hE2
    calc (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
      _ ≤ E * Real.log 2 := mul_le_mul_of_nonneg_right hE2r (by linarith)
  have hRHS : C * (x / ((Nat.totient 1 : ℝ) * Real.log x)) < (4 : ℝ) ^ E := by
    rw [Nat.totient_one, Nat.cast_one, one_mul, hlog]
    have hpos : 0 < (E : ℝ) * Real.log 2 := by linarith
    rw [mul_div_assoc', div_lt_iff₀ hpos]
    have h4 : (4 : ℝ) ^ E = 2 ^ E * 2 ^ E := by rw [← mul_pow]; norm_num
    rw [h4]
    have hx0 : 0 < x := by positivity
    calc C * x < 2 ^ E * x := mul_lt_mul_of_pos_right hCE hx0
      _ = 2 ^ E * 2 ^ E * 1 := by rw [hxdef, mul_one]
      _ ≤ 2 ^ E * 2 ^ E * ((E : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hElog (by positivity)
  linarith

end Intake.Q11757.Bridge
