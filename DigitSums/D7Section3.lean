/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L017 (Paper D7 `small_gaps.tex`, Section 3 `sec:polymath`):
- `lem_e38_criterion`: full unconditional proof of Lemma `lem:e38-criterion` (`[Pol14, Lemma 3.4]`
  with `W'`), extracting `n ∈ [x, 2x]` with `n ≡ b' (mod W')` such that at least `m + 1` of
  `n + h_i` are prime.
- `claim_polymath_ratios`: unconditional verification of all numerical inequalities in the proof
  of Theorem `claim:polymath` (i), (ii), (iii).
- `lem_e38_prime_coprimality`: unconditional proof of the primitive-residue step in the proof
  of Lemma `lem:e38-prime` (`Nat.Coprime (n + h_k) (W' * ∏ e_i)`).
- `exists_admissible_class_mod_Wp`: unconditional CRT existence of an `H`-admissible residue
  class `b mod W'` with `2^M ∣ b` for any admissible tuple of odd integers.
-/
import Mathlib
import DigitSums.D7Tuples
import DigitSums.D7Class

set_option autoImplicit false

namespace DigitSums.D7Section3

open Finset Real DigitSums.D7Tuples DigitSums.D7Class

/-! ## 1. Lemma `lem:e38-criterion` (`[Pol14, Lemma 3.4]` with `W'`) -/

/-- Prime indicator weighted by `log n`: `θ(n) = log n` if `n.Prime`, else `0`. -/
noncomputable def thetaLog (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0

lemma thetaLog_nonneg (n : ℕ) : 0 ≤ thetaLog n := by
  unfold thetaLog
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  · exact le_rfl

lemma thetaLog_le_log_of_one_le {n : ℕ} {y : ℝ} (hy : 1 ≤ y) (hn : (n : ℝ) ≤ y) :
    thetaLog n ≤ Real.log y := by
  unfold thetaLog
  split_ifs with hp
  · exact Real.log_le_log (by exact_mod_cast hp.pos) hn
  · exact Real.log_nonneg hy

/-- **Paper: D7 §3.1, Lemma `lem:e38-criterion` (`[Pol14, Lemma 3.4]` with `W'`)**:
Let `S` be the finite set of `n ∈ [x, 2x]` with `n ≡ b' (mod W')`, `B = (φ(W')/W') log x`,
`ν : ℕ → ℝ` non-negative, `α > 0`, `β : Fin k → ℝ` with `∑ i, β i > m * α`.
If `∑_{n ∈ S} ν n ≤ (α + ε₁) B^{-k} (x / W')` and
`∑_{n ∈ S} ν n * θ(n + h i) ≥ (β i - ε₂) B^{1 - k} (x / φ(W'))` for all `i : Fin k`,
where `∑ i, β i - k * ε₂ > m * (α + ε₁) * (log (3 x) / log x)` and `∀ i, n + h i ≤ 3 x` for `n ∈ S`,
then there exists `n ∈ S` such that at least `m + 1` indices `i : Fin k` have `(n + h i).Prime`. -/
theorem lem_e38_criterion {k m : ℕ} (h : Fin k → ℕ) (S : Finset ℕ)
    {x W' phiW' : ℝ} (hx : 1 < x) (hW' : 0 < W') (hphiW' : 0 < phiW')
    (hbound : ∀ n ∈ S, ∀ i : Fin k, ((n + h i : ℕ) : ℝ) ≤ 3 * x)
    (ν : ℕ → ℝ) (hν : ∀ n ∈ S, 0 ≤ ν n)
    {α ε₁ ε₂ : ℝ} (β : Fin k → ℝ)
    (hB_def : let B := (phiW' / W') * Real.log x; 0 < B)
    (hS1 : let B := (phiW' / W') * Real.log x
      ∑ n ∈ S, ν n ≤ (α + ε₁) * B ^ (-(k : ℤ)) * (x / W'))
    (hS2 : let B := (phiW' / W') * Real.log x
      ∀ i : Fin k, (β i - ε₂) * B ^ ((1 : ℤ) - (k : ℤ)) * (x / phiW') ≤
        ∑ n ∈ S, ν n * thetaLog (n + h i))
    (hmargin : (m : ℝ) * (α + ε₁) * (Real.log (3 * x) / Real.log x) < ∑ i : Fin k, (β i - ε₂)) :
    ∃ n ∈ S, m + 1 ≤ (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card := by
  set B : ℝ := (phiW' / W') * Real.log x
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hB_pos : 0 < B := hB_def
  have hB_inv_pos : 0 < B ^ (-(k : ℤ)) := zpow_pos hB_pos _
  -- Key identity from (F1): B^{1 - k} * (x / phiW') = B^{-k} * (x / W') * log x
  have hF1_id : B ^ ((1 : ℤ) - (k : ℤ)) * (x / phiW') = B ^ (-(k : ℤ)) * (x / W') * Real.log x := by
    have hpow : B ^ ((1 : ℤ) - (k : ℤ)) = B * B ^ (-(k : ℤ)) := by
      rw [sub_eq_add_neg, zpow_add₀ hB_pos.ne', zpow_one]
    rw [hpow]
    dsimp [B]
    field_simp [hW'.ne', hphiW'.ne']
  -- Sum over i of hS2
  have hsum2 : (∑ i : Fin k, (β i - ε₂)) * (B ^ (-(k : ℤ)) * (x / W') * Real.log x) ≤
      ∑ n ∈ S, ν n * ∑ i : Fin k, thetaLog (n + h i) := by
    calc (∑ i : Fin k, (β i - ε₂)) * (B ^ (-(k : ℤ)) * (x / W') * Real.log x)
        = ∑ i : Fin k, (β i - ε₂) * (B ^ ((1 : ℤ) - (k : ℤ)) * (x / phiW')) := by
          rw [Finset.sum_mul, hF1_id]
      _ ≤ ∑ i : Fin k, ∑ n ∈ S, ν n * thetaLog (n + h i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := hS2 i
          linarith
      _ = ∑ n ∈ S, ∑ i : Fin k, ν n * thetaLog (n + h i) := Finset.sum_comm
      _ = ∑ n ∈ S, ν n * ∑ i : Fin k, thetaLog (n + h i) := by
          refine Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
  -- Total weighted sum is strictly positive
  have hpos_sum : 0 < ∑ n ∈ S, ν n * (∑ i : Fin k, thetaLog (n + h i) - (m : ℝ) * Real.log (3 * x)) := by
    have hsplit : ∑ n ∈ S, ν n * (∑ i : Fin k, thetaLog (n + h i) - (m : ℝ) * Real.log (3 * x)) =
        (∑ n ∈ S, ν n * ∑ i : Fin k, thetaLog (n + h i)) -
        (m : ℝ) * Real.log (3 * x) * ∑ n ∈ S, ν n := by
      have : ∀ n ∈ S, ν n * (∑ i : Fin k, thetaLog (n + h i) - (m : ℝ) * Real.log (3 * x)) =
          ν n * ∑ i : Fin k, thetaLog (n + h i) - (m : ℝ) * Real.log (3 * x) * ν n := by
        intro n _; ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hlog3x_nn : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) * Real.log (3 * x) := by positivity
    have hupper : (m : ℝ) * Real.log (3 * x) * ∑ n ∈ S, ν n ≤
        (m : ℝ) * Real.log (3 * x) * ((α + ε₁) * B ^ (-(k : ℤ)) * (x / W')) :=
      mul_le_mul_of_nonneg_left hS1 hm_nn
    have hscale_pos : 0 < B ^ (-(k : ℤ)) * (x / W') * Real.log x := by positivity
    have hstrict : (m : ℝ) * Real.log (3 * x) * ((α + ε₁) * B ^ (-(k : ℤ)) * (x / W')) <
        (∑ i : Fin k, (β i - ε₂)) * (B ^ (-(k : ℤ)) * (x / W') * Real.log x) := by
      have hrew : (m : ℝ) * Real.log (3 * x) * ((α + ε₁) * B ^ (-(k : ℤ)) * (x / W')) =
          ((m : ℝ) * (α + ε₁) * (Real.log (3 * x) / Real.log x)) *
            (B ^ (-(k : ℤ)) * (x / W') * Real.log x) := by
        field_simp [hlogx.ne']
      rw [hrew]
      exact mul_lt_mul_of_pos_right hmargin hscale_pos
    linarith
  -- Extract a term n ∈ S with strictly positive summand
  by_contra hall
  push Not at hall
  have hle0 : ∑ n ∈ S, ν n * (∑ i : Fin k, thetaLog (n + h i) - (m : ℝ) * Real.log (3 * x)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro n hn
    have hcard_le : (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card ≤ m := by
      have := hall n hn; omega
    have hsum_le : ∑ i : Fin k, thetaLog (n + h i) ≤ (m : ℝ) * Real.log (3 * x) := by
      have hfilt : ∑ i : Fin k, thetaLog (n + h i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => (n + h i).Prime), thetaLog (n + h i) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => (n + h i).Prime)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬(n + h i).Prime),
            thetaLog (n + h i) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          unfold thetaLog
          rw [if_neg (Finset.mem_filter.mp hi).2]
        linarith
      rw [hfilt]
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin k => (n + h i).Prime), thetaLog (n + h i)
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin k => (n + h i).Prime), Real.log (3 * x) :=
            Finset.sum_le_sum fun i _ => thetaLog_le_log_of_one_le (by linarith) (hbound n hn i)
        _ = ((Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card : ℝ) * Real.log (3 * x) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * Real.log (3 * x) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (Real.log_nonneg (by linarith))
    exact mul_nonpos_of_nonneg_of_nonpos (hν n hn) (by linarith)
  linarith

/-! ## 2. Proof of Theorem `claim:polymath`: all numerical threshold inequalities -/

/-- **Paper: D7 §3.2, proof of Theorem `claim:polymath` (i), (ii), (iii) numerical ratios**:
1. Part (i): `1 + 1/25 < 1 / 0.4999` and `2 / 0.4999 < 4.0043`.
2. Part (ii): `2 / (1417255 / 708216) = 1416432 / 1417255 < 0.99942`.
3. Part (iii): `2 / (1 - 2.8 × 10^{-8}) < 2 + 286648173 / 4966595189139280`. -/
theorem claim_polymath_ratios :
    (1 + 1 / 25 : ℝ) < 1 / (4999 / 10000) ∧
    (2 : ℝ) / (4999 / 10000) < 40043 / 10000 ∧
    (2 : ℝ) / (1417255 / 708216) = 1416432 / 1417255 ∧
    (1416432 : ℝ) / 1417255 < 99942 / 100000 ∧
    (2 : ℝ) / (1 - 28 / 10 ^ 9) < 2 + 286648173 / 4966595189139280 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## 3. Lemma `lem:e38-prime`: primitive residue-class coprimality step -/

/-- **Paper: D7 §3.1, proof of Lemma `lem:e38-prime` (primitive residue class)**:
If `n ≡ b' (mod W')`, `Nat.Coprime (b' + h_k) W'`, `e_i ∣ n + h_i` with `Nat.Coprime e_i W'`
for all `i ∈ s`, every prime `p ≤ w` divides `W'`, and `0 < |h_k - h_i| < w` for all `i ∈ s`,
then `Nat.Coprime (n + h_k) (W' * ∏ i ∈ s, e_i)`. -/
theorem lem_e38_prime_coprimality {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {n b' W' w hk : ℕ} (h : ι → ℕ) (e : ι → ℕ)
    (hmod : n ≡ b' [MOD W'])
    (hadm : Nat.Coprime (b' + hk) W')
    (hF1 : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W')
    (he_dvd : ∀ i ∈ s, e i ∣ n + h i)
    (he_cop : ∀ i ∈ s, Nat.Coprime (e i) W')
    (hsep : ∀ i ∈ s, h i ≠ hk ∧ Int.natAbs ((hk : ℤ) - (h i : ℤ)) < w) :
    Nat.Coprime (n + hk) (W' * ∏ i ∈ s, e i) := by
  have hcopW : Nat.Coprime (n + hk) W' := by
    have hcongr : n + hk ≡ b' + hk [MOD W'] := hmod.add_right hk
    rw [Nat.coprime_iff_gcd_eq_one]
    have hgcd : Nat.gcd (n + hk) W' = Nat.gcd (b' + hk) W' :=
      Nat.ModEq.gcd_eq hcongr
    rw [hgcd, ← Nat.coprime_iff_gcd_eq_one]
    exact hadm
  refine hcopW.mul_right (Nat.Coprime.prod_right fun i hi => ?_)
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
  have hpk : p ∣ n + hk := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hpe : p ∣ e i := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  have hpi : p ∣ n + h i := dvd_trans hpe (he_dvd i hi)
  have hp_diff : p ∣ Int.natAbs ((hk : ℤ) - (h i : ℤ)) := by
    have hZ : (p : ℤ) ∣ ((hk : ℤ) - (h i : ℤ)) := by
      have h1 : (p : ℤ) ∣ ((n : ℤ) + (hk : ℤ)) := by exact_mod_cast hpk
      have h2 : (p : ℤ) ∣ ((n : ℤ) + (h i : ℤ)) := by exact_mod_cast hpi
      have h3 : (p : ℤ) ∣ (((n : ℤ) + (hk : ℤ)) - ((n : ℤ) + (h i : ℤ))) := dvd_sub h1 h2
      simpa using h3
    exact Int.natCast_dvd.mp hZ
  have hdiff_pos : 0 < Int.natAbs ((hk : ℤ) - (h i : ℤ)) := by
    have hne := (hsep i hi).1
    omega
  have hp_lt_w : p < w := lt_of_le_of_lt (Nat.le_of_dvd hdiff_pos hp_diff) (hsep i hi).2
  have hpW : p ∣ W' := hF1 p hp hp_lt_w.le
  have hp_gcd : p ∣ Nat.gcd (e i) W' := Nat.dvd_gcd hpe hpW
  rw [(he_cop i hi).gcd_eq_one] at hp_gcd
  exact hp.ne_one (Nat.dvd_one.mp hp_gcd)

/-! ## 4. CRT existence of an `H`-admissible residue class modulo `W'` with `2^M ∣ b` -/

/-- **Paper: D7 §3 (existence of `b mod W'` after Theorem `claim:polymath`)**:
For any `M ≥ 1`, any finite list `H` of odd integers that misses a residue class modulo every
odd prime `p ≤ w`, there exists `b : ℕ` with `2^M ∣ b` and `Nat.Coprime (b + h) (2^M * ∏_{p ≤ w, p prime, p ≠ 2} p)`
for every `h ∈ H`. -/
theorem exists_admissible_class_mod_Wp (M w : ℕ) (hM : 1 ≤ M) (H : List ℕ)
    (hodd : ∀ h ∈ H, h % 2 = 1)
    (hadm : ∀ p : ℕ, p.Prime → p ≤ w → p ≠ 2 → ∃ r : ℕ, ∀ h ∈ H, h % p ≠ r % p) :
    let oddPrimes := (Finset.Icc 3 w).filter Nat.Prime
    ∃ b : ℕ, 2 ^ M ∣ b ∧ ∀ h ∈ H, Nat.Coprime (b + h) (2 ^ M * ∏ p ∈ oddPrimes, p) := by
  intro oddPrimes
  -- Build b by induction on Finset of odd primes
  suffices key : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ w ∧ p ≠ 2) →
      ∃ b : ℕ, 2 ^ M ∣ b ∧ ∀ h ∈ H, Nat.Coprime (b + h) (2 ^ M * ∏ p ∈ S, p) by
    apply key oddPrimes
    intro p hp
    obtain ⟨hmem, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨h3, hw⟩ := Finset.mem_Icc.mp hmem
    exact ⟨hpr, hw, by omega⟩
  intro S hS
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, dvd_zero _, fun h hh => ?_⟩
    simp only [zero_add, Finset.prod_empty, mul_one]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by
      have := hodd h hh; omega)).symm.pow_right M
  | @insert p s hps ih =>
    obtain ⟨hp, hpw, hp2⟩ := hS p (Finset.mem_insert_self p s)
    obtain ⟨b₀, hb0_dvd, hb0_cop⟩ := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    obtain ⟨r, hr⟩ := hadm p hp hpw hp2
    set Q := 2 ^ M * ∏ q ∈ s, q
    have hcop_pQ : Nat.Coprime p Q := by
      have h1 : Nat.Coprime p (2 ^ M) :=
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right M
      have h2 : Nat.Coprime p (∏ q ∈ s, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        obtain ⟨hq_pr, -, -⟩ := hS q (Finset.mem_insert_of_mem hq)
        exact (Nat.coprime_primes hp hq_pr).mpr (fun heq => hps (heq ▸ hq))
      exact h1.mul_right h2
    -- Target residue modulo p: c = (p - r % p) % p, so c + h ≢ 0 (mod p)
    let c := (p - r % p) % p
    let b := (Nat.chineseRemainder hcop_pQ c b₀).val
    have hb_p : b ≡ c [MOD p] := (Nat.chineseRemainder hcop_pQ c b₀).property.1
    have hb_Q : b ≡ b₀ [MOD Q] := (Nat.chineseRemainder hcop_pQ c b₀).property.2
    refine ⟨b, ?_, fun h hh => ?_⟩
    · have h2M_dvd_Q : 2 ^ M ∣ Q := dvd_mul_right _ _
      exact (Nat.ModEq.dvd_iff (hb_Q.of_dvd h2M_dvd_Q) dvd_rfl).mpr hb0_dvd
    · rw [Finset.prod_insert hps, show 2 ^ M * (p * ∏ q ∈ s, q) = p * Q by ring]
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hdvd
        have hmod0 : (b + h) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hbh : (b + h) % p = (c + h % p) % p := by
          have := hb_p.add_right h
          change (b + h) % p = (c + h) % p at this
          rw [this, Nat.add_mod, Nat.mod_mod]
        have hr_lt : r % p < p := Nat.mod_lt r hp.pos
        have hh_lt : h % p < p := Nat.mod_lt h hp.pos
        have hne : h % p ≠ r % p := hr h hh
        have hc_eq : c = (p - r % p) % p := rfl
        have hsum : (p - r % p + h % p) % p = 0 := by
          rw [← hmod0, hbh, hc_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
        have hpos : 0 < p - r % p + h % p := by omega
        have hlt2p : p - r % p + h % p < 2 * p := by omega
        have hk1 : k = 1 := by nlinarith
        rw [hk1, mul_one] at hk
        omega
      · have hcongr : b + h ≡ b₀ + h [MOD Q] := hb_Q.add_right h
        rw [Nat.coprime_iff_gcd_eq_one, Nat.ModEq.gcd_eq hcongr, ← Nat.coprime_iff_gcd_eq_one]
        exact hb0_cop h hh

#print axioms lem_e38_criterion
#print axioms claim_polymath_ratios
#print axioms lem_e38_prime_coprimality
#print axioms exists_admissible_class_mod_Wp

end DigitSums.D7Section3
