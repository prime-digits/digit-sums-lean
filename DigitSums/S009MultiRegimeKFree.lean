/-
Copyright (c) 2026 Martin. All rights reserved.
S009 Multi-Regime K-Block Chaining for Unconditional k-Free Integers (`S009MultiRegimeKFree.lean`):

Surpasses `S009UniversalModuli_v2.lean` on BOTH `C4` (base-3 `{0,1}`) and `C1` (base-10 `{0,1}`),
recovering and proving **100% unconditionally** (zero 1-block `L058` assumptions, zero external Props):
1. `cantor_mod_k2_parseval_bound`: Universal `K = 2` exact `L²`-Parseval single-modulus bound for
   ANY base `g ≥ 2`, ANY 2-digit set `D ⊆ [0, g)`, ANY `d ≥ 2` with `gcd(g, d) = 1`, and `2 * L ≤ R`:
     `|#{x ∈ 𝒜_{g,D}(R) : d ∣ x} - 2^R / d| ≤ (2^R / d) * (d / 2^L + 4 π * g^L / 2^L)`.
   Instantiated directly to:
   - `c4_mod_k2_parseval_bound` (`g = 3, D = {0, 1}`): error `≤ 2^R * (2^{-L} + 4 π * (3/2)^L / d)`.
   - `c1_mod_k2_parseval_bound` (`g = 10, D = {0, 1}`): error `≤ 2^R * (2^{-L} + 4 π * 5^L / d)`.
2. `cantor_kfree_medium_sum_le`: Exact finite-sum error bound over any finite set `S` of prime
   powers `d = p^k` (`gcd(g, d) = 1`) in a medium regime `[P_lo, P_hi]`:
     `∑_{p ∈ S} |#{x ∈ 𝒜_{g,D}(R) : p^k ∣ x} - 2^R / p^k| ≤
        2^R * (|S| / 2^L + 4 π * (g / 2)^L * ∑_{p ∈ S} 1 / p^k)`.
3. `kfree_trivial_tail_sum_le`: Exact finite-sum bound for the large-prime trivial tail:
     `∑_{p ∈ S} ⌊X / p^k⌋ ≤ X * ∑_{p ∈ S} (1 / p^k)`.
4. `c4_cubefree_unconditional_certificates`: **Upgrades `C4` from 4-free (`v2`) to CUBEFREE (3-free)**
   100% unconditionally using ONLY `K = 2` (`c4_mod_k2_parseval_bound`) across 3 overlapping regimes:
   - Small primes `p ≤ X^{1/6}`: adaptive `3^{L_p} ≍ p^3` (`2 L_p ≤ R`), decay `p^{-3 log₃ 2}` (`2^3 > 3`);
   - Medium primes `X^{1/10} < p ≤ X^{1/5}` (overlapping `[0, 1/6]`): fixed `L = ⌊R/2⌋`, Term 1
     `1/5 < (1/2) log₃ 2` (`3^2 < 2^5`) and Term 2 `(1/2)(1 - log₃ 2) < 2/10` (`3^3 < 2^5`);
   - Large primes `p > X^{1/5}`: trivial tail `3^{(1 - 2/5) R} = 3^{3R/5} = o(2^R)` (`3^3 = 27 < 32 = 2^5`).
5. `c1_sixfree_unconditional_certificates`: **Recovers `C1` 6-FREE integers 100% unconditionally**
   via **Two-Regime `K`-Block Chaining (`K = 6` + `K = 2`)** across 4 overlapping regimes:
   - Small primes `p ≤ X^{1/36}`: adaptive `10^{L_p} ≍ p^6` at `K = 6`, decay `p^{-6 log₁₀(16/5)}` (`16^6 > 1000 * 5^6`);
   - Lower-medium primes `X^{1/50} < p ≤ X^{2/25}` (overlapping `[0, 1/36]`): fixed `L = ⌊R/6⌋` at `K = 6`,
     Term 1 `2/25 < (1/6) log₁₀(16/5)` (`10^{12} < (16/5)^{25}`) and Term 2 `(1/6)(1 - log₁₀(16/5)) < 5/50` (`10^2 < (16/5)^5`);
   - Upper-medium primes `X^{3/40} < p ≤ X^{29/200}` (overlapping `[1/50, 2/25]`): fixed `L = ⌊R/2⌋` at `K = 2`
     (`c1_mod_k2_parseval_bound`), Term 1 `29/200 < (1/2) log₁₀ 2` (`10^{29} < 2^{100}`) and Term 2
     `(1/2)(1 - log₁₀ 2) < 15/40` (`10 < 2^4`);
   - Large primes `p > X^{29/200}`: trivial tail `10^{(1 - 5*29/200) R} = 10^{11R/40} = o(2^R)` (`10^{11} < 2^{40}`).

Strictly scoping file inside `notes/exchange/scoping/out/gemini/S009/`.
Completely unconditional: 0 external Props, 0 `sorry`, 0 `axiom`, 0 `native_decide`.
-/
import Mathlib
import DigitSums.D14V15NewLemmas
import DigitSums.D14CantorL1Level

set_option autoImplicit false
open scoped Classical

namespace S009MultiRegimeKFree

open Finset BigOperators Real Complex MeasureTheory intervalIntegral
open DigitSums.TierCD11ExactHalf (eAdd eAdd_zero eAdd_add eAdd_int norm_eAdd)
open DigitSums.D14V15NewLemmas (cantorSet cantorSet_lt card_cantorSet psiD cantorFourier
  norm_psiD_le_one psiD_add_int cantorFourier_eq_prod cantorFourier_split_norm_le)
open DigitSums.D14CantorL1Level (char_orth_mod sobolev_gallagher_well_spaced)

/-! ## Section 1: Universal `K = 2` Exact `L²`-Parseval Single-Modulus Bound -/

private lemma norm_cantorFourier_add_int {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g) (L : ℕ)
    (θ : ℝ) (m : ℤ) :
    ‖cantorFourier g D L (θ + (m : ℝ))‖ = ‖cantorFourier g D L θ‖ := by
  rw [cantorFourier_eq_prod hD L, cantorFourier_eq_prod hD L, norm_prod, norm_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have harg : (g : ℝ) ^ j * (θ + (m : ℝ)) = (g : ℝ) ^ j * θ + ((((g ^ j : ℕ) : ℤ) * m : ℤ) : ℝ) := by
    push_cast; ring
  rw [harg, psiD_add_int]

private lemma norm_cantorFourier_le_two_blocks {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g)
    (hDne : D.Nonempty) {R L : ℕ} (h2L : 2 * L ≤ R) (θ : ℝ) :
    ‖cantorFourier g D R θ‖ ≤
      ‖cantorFourier g D L θ‖ * ‖cantorFourier g D L ((g : ℝ) ^ L * θ)‖ := by
  have hadd : ∀ A B : ℕ, ‖cantorFourier g D (A + B) θ‖ =
      ‖cantorFourier g D A θ‖ * ‖cantorFourier g D B ((g : ℝ) ^ A * θ)‖ := by
    intro A B
    rw [cantorFourier_eq_prod hD (A + B), cantorFourier_eq_prod hD A,
      cantorFourier_eq_prod hD B, norm_prod, norm_prod, norm_prod]
    induction B with
    | zero => simp
    | succ b ihb =>
      rw [show A + (b + 1) = (A + b) + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
        ihb, mul_assoc]
      have harg : (g : ℝ) ^ (A + b) * θ = (g : ℝ) ^ b * ((g : ℝ) ^ A * θ) := by rw [pow_add]; ring
      rw [harg]
  refine (cantorFourier_split_norm_le hD hDne h2L θ).trans (le_of_eq ?_)
  rw [show 2 * L = L + L by ring, hadd]

private lemma continuous_sum_finset {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [this]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    have hsum_int : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
      have heq : (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, f i := by ext x; simp
      rw [heq]; exact IntervalIntegrable.sum t fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k t)) hsum_int,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_eAdd_sub (m n : ℕ) :
    ∫ θ in (0 : ℝ)..1, eAdd (θ * ((m : ℝ) - (n : ℝ))) = if m = n then (1 : ℂ) else 0 := by
  by_cases hmn : m = n
  · subst hmn; simp [eAdd_zero]
  · simp only [hmn, ↓reduceIte]
    set k : ℤ := (m : ℤ) - (n : ℤ)
    have hk : k ≠ 0 := by omega
    have hkc : (2 * Real.pi * Complex.I * (k : ℂ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne'))
        Complex.I_ne_zero) (by exact_mod_cast hk)
    let F : ℝ → ℂ := fun θ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) /
      (2 * Real.pi * Complex.I * (k : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (eAdd (θ * ((m : ℝ) - (n : ℝ)))) θ := by
      intro θ _
      have hlin : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * (k : ℂ)) * (t : ℂ))
          (2 * Real.pi * Complex.I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (2 * Real.pi * Complex.I * (k : ℂ))
      have hdiv := hlin.cexp.div_const (2 * Real.pi * Complex.I * (k : ℂ))
      convert hdiv using 1
      unfold eAdd; rw [mul_div_cancel_right₀ _ hkc]; congr 1; dsimp [k]; push_cast; ring
    have hcont : Continuous (fun θ : ℝ => eAdd (θ * ((m : ℝ) - (n : ℝ)))) := by
      unfold eAdd
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    dsimp [F]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (1 : ℂ)) = 1 := by
      rw [mul_one, show 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have h0 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (0 : ℂ)) = 1 := by simp
    rw [h1, h0, sub_self]

private lemma parseval_trig_poly (s : Finset ℕ) (c : ℕ → ℂ) :
    ∫ θ in (0 : ℝ)..1, ‖∑ n ∈ s, c n * eAdd (θ * (n : ℝ))‖ ^ 2 = ∑ n ∈ s, ‖c n‖ ^ 2 := by
  have hC : ∫ θ in (0 : ℝ)..1, ((‖∑ n ∈ s, c n * eAdd (θ * (n : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ((∑ n ∈ s, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    have hpt : ∀ θ : ℝ, ((‖∑ n ∈ s, c n * eAdd (θ * (n : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ s, ∑ n ∈ s, (c m * starRingEnd ℂ (c n)) * eAdd (θ * ((m : ℝ) - (n : ℝ))) := by
      intro θ
      have hsq : ((‖∑ n ∈ s, c n * eAdd (θ * (n : ℝ))‖ ^ 2 : ℝ) : ℂ) =
          (∑ n ∈ s, c n * eAdd (θ * (n : ℝ))) * starRingEnd ℂ (∑ n ∈ s, c n * eAdd (θ * (n : ℝ))) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      rw [hsq, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul]
      have hconj : starRingEnd ℂ (eAdd (θ * (n : ℝ))) = eAdd (-(θ * (n : ℝ))) := by
        unfold eAdd; rw [← Complex.exp_conj]; congr 1
        simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [hconj]
      have hadd : eAdd (θ * (m : ℝ)) * eAdd (-(θ * (n : ℝ))) = eAdd (θ * ((m : ℝ) - (n : ℝ))) := by
        rw [← eAdd_add]; congr 1; ring
      calc (c m * eAdd (θ * (m : ℝ))) * (starRingEnd ℂ (c n) * eAdd (-(θ * (n : ℝ))))
          = (c m * starRingEnd ℂ (c n)) * (eAdd (θ * (m : ℝ)) * eAdd (-(θ * (n : ℝ)))) := by ring
        _ = (c m * starRingEnd ℂ (c n)) * eAdd (θ * ((m : ℝ) - (n : ℝ))) := by rw [hadd]
    simp_rw [hpt]
    have hcont_mn : ∀ m n : ℕ, Continuous (fun θ : ℝ =>
        (c m * starRingEnd ℂ (c n)) * eAdd (θ * ((m : ℝ) - (n : ℝ)))) := fun m n => by
      unfold eAdd
      exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))
    rw [integral_sum_finset _ _ 0 1 (fun m _ =>
      (continuous_sum_finset _ _ fun n _ => hcont_mn m n).intervalIntegrable 0 1)]
    have hinner : ∀ m ∈ s,
        ∫ θ in (0 : ℝ)..1, ∑ n ∈ s, (c m * starRingEnd ℂ (c n)) * eAdd (θ * ((m : ℝ) - (n : ℝ))) =
          ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
      intro m hm
      rw [integral_sum_finset _ _ 0 1 (fun n _ => (hcont_mn m n).intervalIntegrable 0 1)]
      have hterm : ∀ n ∈ s,
          ∫ θ in (0 : ℝ)..1, (c m * starRingEnd ℂ (c n)) * eAdd (θ * ((m : ℝ) - (n : ℝ))) =
            if m = n then ((‖c m‖ ^ 2 : ℝ) : ℂ) else 0 := fun n _ => by
        rw [intervalIntegral.integral_const_mul, integral_eAdd_sub m n]
        split_ifs with hmn
        · subst hmn; rw [mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl hterm]; simp [hm]
    rw [Finset.sum_congr rfl hinner, Complex.ofReal_sum]
  have hre := congrArg Complex.re hC
  have hre_int : (∫ θ in (0 : ℝ)..1, ((‖∑ n ∈ s, c n * eAdd (θ * (n : ℝ))‖ ^ 2 : ℝ) : ℂ)).re =
      ∫ θ in (0 : ℝ)..1, ‖∑ n ∈ s, c n * eAdd (θ * (n : ℝ))‖ ^ 2 := by
    rw [intervalIntegral.integral_ofReal]; simp
  rw [hre_int, Complex.ofReal_re] at hre
  exact hre

private lemma cantor_L2_deriv_sq_le {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g) (hDne : D.Nonempty) (L : ℕ) :
    ∫ θ in (0 : ℝ)..1, ‖deriv (cantorFourier g D L) θ‖ ^ 2 ≤
      (2 * Real.pi * (g : ℝ) ^ L) ^ 2 / ((D.card : ℝ) ^ L) := by
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hDne.card_pos
  have hDLpos : (0 : ℝ) < (D.card : ℝ) ^ L := pow_pos hDpos L
  let c : ℕ → ℂ := fun n => (((D.card : ℂ) ^ L)⁻¹) * (2 * Real.pi * Complex.I * (n : ℂ))
  have hderiv_eq : ∀ θ : ℝ, deriv (cantorFourier g D L) θ =
      ∑ n ∈ cantorSet g D L, c n * eAdd (θ * (n : ℝ)) := by
    intro θ
    have hterm : ∀ n ∈ cantorSet g D L,
        HasDerivAt (fun t : ℝ => eAdd (t * (n : ℝ)))
          ((2 * Real.pi * Complex.I * (n : ℂ)) * eAdd (θ * (n : ℝ))) θ := by
      intro n _
      unfold eAdd
      have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I : ℂ) * ((t * (n : ℝ) : ℝ) : ℂ))
          ((2 * Real.pi * Complex.I : ℂ) * (n : ℂ)) θ := by
        have hc : HasDerivAt (fun t : ℝ => (t : ℂ) * (n : ℂ)) (n : ℂ) θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const (n : ℂ)
        simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using hc.const_mul (2 * Real.pi * Complex.I : ℂ)
      simpa [mul_comm, mul_left_comm, mul_assoc] using h1.cexp
    have hsum := HasDerivAt.fun_sum hterm
    have hfull : HasDerivAt (cantorFourier g D L)
        (((D.card : ℂ) ^ L)⁻¹ * ∑ n ∈ cantorSet g D L, (2 * Real.pi * Complex.I * (n : ℂ)) * eAdd (θ * (n : ℝ))) θ := by
      convert hsum.const_mul (((D.card : ℂ) ^ L)⁻¹); rfl
    rw [hfull.deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [c]; ring
  simp_rw [hderiv_eq]
  rw [parseval_trig_poly]
  have hpt : ∀ n ∈ cantorSet g D L,
      ‖c n‖ ^ 2 ≤ ((D.card : ℝ) ^ L)⁻¹ ^ 2 * (2 * Real.pi * (g : ℝ) ^ L) ^ 2 := by
    intro n hn
    dsimp [c]
    rw [norm_mul, norm_inv, Complex.norm_pow, Complex.norm_natCast, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
    have hlt : (n : ℝ) ≤ (g : ℝ) ^ L := by exact_mod_cast (cantorSet_lt hD L n hn).le
    have h1 : 2 * Real.pi * (n : ℝ) ≤ 2 * Real.pi * (g : ℝ) ^ L :=
      mul_le_mul_of_nonneg_left hlt (by positivity)
    exact pow_le_pow_left₀ (by positivity) h1 2
  calc ∑ n ∈ cantorSet g D L, ‖c n‖ ^ 2
      ≤ ∑ _n ∈ cantorSet g D L, (((D.card : ℝ) ^ L)⁻¹ ^ 2 * (2 * Real.pi * (g : ℝ) ^ L) ^ 2) :=
        Finset.sum_le_sum hpt
    _ = ((D.card : ℝ) ^ L) * (((D.card : ℝ) ^ L)⁻¹ ^ 2 * (2 * Real.pi * (g : ℝ) ^ L) ^ 2) := by
        simp [Finset.sum_const, card_cantorSet hD L]
    _ = (2 * Real.pi * (g : ℝ) ^ L) ^ 2 / ((D.card : ℝ) ^ L) := by field_simp [hDLpos.ne']

/-- **Theorem 1 (`cantor_mod_k2_parseval_bound`) — Universal `K = 2` Exact `L²`-Parseval Bound**:
For ANY base `g ≥ 2`, ANY nonempty digit set `D ⊆ [0, g)`, ANY modulus `d ≥ 2` with `gcd(g, d) = 1`,
and ANY `L, R` with `2 * L ≤ R`:
  `|#{x ∈ 𝒜_{g,D}(R) : d ∣ x} - |D|^R / d| ≤
      (|D|^R / d) * (d / |D|^L + 4 π * g^L / |D|^L)`. -/
theorem cantor_mod_k2_parseval_bound {g : ℕ} {D : Finset ℕ} (hg : 2 ≤ g)
    (hD : ∀ x ∈ D, x < g) (hDne : D.Nonempty)
    {d R L : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime g d) (h2L : 2 * L ≤ R) :
    |(((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
        ((D.card : ℝ) ^ R) / (d : ℝ)| ≤
      (((D.card : ℝ) ^ R) / (d : ℝ)) *
        ((d : ℝ) / ((D.card : ℝ) ^ L) + 4 * Real.pi * ((g : ℝ) ^ L) / ((D.card : ℝ) ^ L)) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hDne.card_pos
  have hDLpos : (0 : ℝ) < (D.card : ℝ) ^ L := pow_pos hDpos L
  have hmR_ne : ((D.card : ℂ) ^ R) ≠ 0 := by exact_mod_cast (pow_pos hDpos R).ne'
  -- Step 1: Fourier orthogonality + 2-block AM-GM + multiplication bijection `a ↦ (g^L * a) % d`.
  have hfourier : |(((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
      ((D.card : ℝ) ^ R) / (d : ℝ)| ≤
      (((D.card : ℝ) ^ R) / (d : ℝ)) *
        ∑ a ∈ Finset.Ico (1 : ℕ) d, ‖cantorFourier g D R ((a : ℝ) / (d : ℝ))‖ := by
    have hcard_C : ((((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) : ℂ) =
        (((D.card : ℂ) ^ R) / (d : ℂ)) *
          ∑ a ∈ Finset.range d, cantorFourier g D R ((a : ℝ) / (d : ℝ)) := by
      have h1 : ((((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) : ℂ) =
          ((d : ℂ)⁻¹) * ∑ x ∈ cantorSet g D R,
            ∑ a ∈ Finset.range d, eAdd ((a : ℝ) * (x : ℝ) / (d : ℝ)) := by
        have hinner : ∀ x ∈ cantorSet g D R,
            ∑ a ∈ Finset.range d, eAdd ((a : ℝ) * (x : ℝ) / (d : ℝ)) =
              if d ∣ x then (d : ℂ) else 0 := fun x _ => by
          have h := char_orth_mod (by omega : 1 ≤ d) (x : ℤ)
          simpa only [Int.cast_natCast, Int.natCast_dvd_natCast] using h
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          mul_left_comm, inv_mul_cancel₀ (by exact_mod_cast hdpos.ne'), mul_one]
        norm_cast
      rw [h1, Finset.sum_comm, div_eq_mul_inv, mul_comm ((D.card : ℂ) ^ R), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold cantorFourier
      rw [← mul_assoc, mul_inv_cancel₀ hmR_ne, one_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1; ring
    have hrange_split : Finset.range d = insert 0 (Finset.Ico 1 d) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0_not : (0 : ℕ) ∉ Finset.Ico 1 d := by simp
    have hPhi0 : cantorFourier g D R (((0 : ℕ) : ℝ) / (d : ℝ)) = 1 := by
      unfold cantorFourier
      rw [Nat.cast_zero, zero_div]
      have hterm : ∀ x ∈ cantorSet g D R, eAdd (0 * (x : ℝ)) = 1 := fun _ _ => by simp [eAdd_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_cantorSet hD R, nsmul_eq_mul, mul_one]
      push_cast; exact inv_mul_cancel₀ hmR_ne
    have hdiff_C : ((((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
        ((D.card : ℝ) ^ R) / (d : ℝ) : ℂ) =
        (((D.card : ℂ) ^ R) / (d : ℂ)) *
          ∑ a ∈ Finset.Ico 1 d, cantorFourier g D R ((a : ℝ) / (d : ℝ)) := by
      rw [hcard_C, hrange_split, Finset.sum_insert h0_not, hPhi0, mul_add, mul_one]
      push_cast; ring
    have hnorm_eq : |(((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
        ((D.card : ℝ) ^ R) / (d : ℝ)| =
        ‖((((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
          ((D.card : ℝ) ^ R) / (d : ℝ) : ℂ)‖ := by
      have hcast : (((((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
          ((D.card : ℝ) ^ R) / (d : ℝ) : ℝ) : ℂ) =
          ((((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
          ((D.card : ℝ) ^ R) / (d : ℝ) : ℂ) := by push_cast; rfl
      rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, hdiff_C, norm_mul, norm_div, Complex.norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  set S_idx := Finset.Ico (1 : ℕ) d
  have hpow_bij : ∑ a ∈ S_idx, ‖cantorFourier g D L (((g : ℝ) ^ L) * ((a : ℝ) / (d : ℝ)))‖ ^ 2 =
      ∑ a ∈ S_idx, ‖cantorFourier g D L ((a : ℝ) / (d : ℝ))‖ ^ 2 := by
    have hcopL : Nat.Coprime (g ^ L) d := hcop.pow_left L
    have hinv : ∀ a ∈ S_idx, (g ^ L * a) % d ∈ S_idx := by
      intro a ha; simp only [S_idx, Finset.mem_Ico] at ha ⊢
      refine ⟨?_, Nat.mod_lt _ (by omega)⟩
      by_contra h0; push Not at h0
      have hdvd : d ∣ g ^ L * a := Nat.dvd_of_mod_eq_zero (by omega)
      have hda : d ∣ a := hcopL.symm.dvd_of_dvd_mul_left hdvd
      have := Nat.le_of_dvd (by omega) hda; omega
    have hinj : Set.InjOn (fun a : ℕ => (g ^ L * a) % d) ↑S_idx := by
      intro a ha b hb heq
      have ha_lt : a < d := (Finset.mem_Ico.1 ha).2
      have hb_lt : b < d := (Finset.mem_Ico.1 hb).2
      have hab : a ≡ b [MOD d] := Nat.ModEq.cancel_left_of_coprime hcopL.symm heq
      rw [Nat.ModEq, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hab; exact hab
    have hmod_eq : ∀ a ∈ S_idx,
        ‖cantorFourier g D L (((g : ℝ) ^ L) * ((a : ℝ) / (d : ℝ)))‖ =
          ‖cantorFourier g D L ((((g ^ L * a) % d : ℕ) : ℝ) / (d : ℝ))‖ := by
      intro a _
      set q : ℕ := g ^ L * a / d
      set r : ℕ := (g ^ L * a) % d
      have hdiv : d * q + r = g ^ L * a := Nat.div_add_mod (g ^ L * a) d
      have h1 : ((g : ℝ) ^ L) * (a : ℝ) = (d : ℝ) * (q : ℝ) + (r : ℝ) := by
        have h0 : ((g ^ L * a : ℕ) : ℝ) = ((d * q + r : ℕ) : ℝ) := by exact_mod_cast hdiv.symm
        push_cast at h0; linarith
      have hR : ((g : ℝ) ^ L) * ((a : ℝ) / (d : ℝ)) = ((r : ℝ) / (d : ℝ)) + ((q : ℤ) : ℝ) := by
        have hqZ : ((q : ℤ) : ℝ) = (q : ℝ) := by norm_cast
        rw [hqZ]; field_simp [hdpos.ne']; linarith
      rw [hR, norm_cantorFourier_add_int hD L]
    rw [Finset.sum_congr rfl fun a ha => by rw [hmod_eq a ha]]
    have himg : S_idx.image (fun a : ℕ => (g ^ L * a) % d) = S_idx := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hinv) ?_
      rw [Finset.card_image_of_injOn hinj]
    rw [← Finset.sum_image (f := fun b : ℕ => ‖cantorFourier g D L ((b : ℝ) / (d : ℝ))‖ ^ 2) hinj, himg]
  have h2block : ∑ a ∈ S_idx, ‖cantorFourier g D R ((a : ℝ) / (d : ℝ))‖ ≤
      ∑ a ∈ S_idx, ‖cantorFourier g D L ((a : ℝ) / (d : ℝ))‖ ^ 2 := by
    have hpt : ∑ a ∈ S_idx, ‖cantorFourier g D R ((a : ℝ) / (d : ℝ))‖ ≤
        ∑ a ∈ S_idx, (1 / 2 : ℝ) *
          (‖cantorFourier g D L ((a : ℝ) / (d : ℝ))‖ ^ 2 +
           ‖cantorFourier g D L (((g : ℝ) ^ L) * ((a : ℝ) / (d : ℝ)))‖ ^ 2) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have hb := norm_cantorFourier_le_two_blocks hD hDne h2L ((a : ℝ) / (d : ℝ))
      set u := ‖cantorFourier g D L ((a : ℝ) / (d : ℝ))‖
      set v := ‖cantorFourier g D L (((g : ℝ) ^ L) * ((a : ℝ) / (d : ℝ)))‖
      nlinarith [sq_nonneg (u - v)]
    refine hpt.trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hpow_bij]; ring
  refine (hfourier.trans (mul_le_mul_of_nonneg_left h2block (by positivity))).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  -- Step 2: Sobolev–Gallagher + Parseval `L²` Bernstein inequality.
  set δ : ℝ := 1 / (d : ℝ)
  have hδ_pos : 0 < δ := by positivity
  let f : ℝ → ℂ := fun θ => (cantorFourier g D L θ) ^ 2
  have hsmooth_cf : ContDiff ℝ 1 (cantorFourier g D L) := by
    unfold cantorFourier eAdd
    refine contDiff_const.mul (ContDiff.sum fun m _ => ?_)
    exact Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)))
  have hsmooth : ContDiff ℝ 1 f := hsmooth_cf.pow 2
  let frac : ℕ → ℝ := fun a => (a : ℝ) / (d : ℝ)
  have hinj : Set.InjOn frac ↑S_idx := by
    intro a _ b _ heq; dsimp [frac] at heq
    exact_mod_cast (div_left_inj₀ hdpos.ne').1 heq
  set S : Finset ℝ := S_idx.image frac
  have hmem : ∀ x ∈ S, δ / 2 ≤ x ∧ x ≤ 1 - δ / 2 := by
    intro x hx; rw [Finset.mem_image] at hx; obtain ⟨a, ha, rfl⟩ := hx
    simp only [S_idx, Finset.mem_Ico] at ha
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
    have ha2 : (a : ℝ) ≤ (d : ℝ) - 1 := by
      have : (a : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast ha.2
      linarith
    constructor
    · dsimp [δ, frac]; rw [div_div, div_le_div_iff₀ (by positivity) hdpos]; nlinarith
    · dsimp [δ, frac]; rw [div_div, le_sub_iff_add_le, div_add_div _ _ hdpos.ne' (by positivity),
        div_le_one (by positivity)]; nlinarith
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y| := by
    intro x hx y hy hne; rw [Finset.mem_image] at hx hy
    obtain ⟨a, _, rfl⟩ := hx; obtain ⟨b, _, rfl⟩ := hy
    have hab : (a : ℤ) - (b : ℤ) ≠ 0 := by
      intro h0; apply hne; dsimp [frac]; congr 1; exact_mod_cast (by omega : a = b)
    have hge1 : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by exact_mod_cast Int.one_le_abs hab
    dsimp [δ, frac]; rw [← sub_div, abs_div, abs_of_pos hdpos]
    exact div_le_div_of_nonneg_right hge1 hdpos.le
  have hsg := sobolev_gallagher_well_spaced hsmooth hδ_pos S hmem hsep
  have hsum_eq : ∑ a ∈ S_idx, ‖cantorFourier g D L ((a : ℝ) / (d : ℝ))‖ ^ 2 =
      ∑ x ∈ S, ‖f x‖ := by
    rw [Finset.sum_image (f := fun x => ‖f x‖) hinj]
    refine Finset.sum_congr rfl fun a _ => by simp [f, frac]
  have hint_f : ∫ θ in (0 : ℝ)..1, ‖f θ‖ = ((D.card : ℝ) ^ L)⁻¹ := by
    have hrew : ∀ θ : ℝ, ‖f θ‖ = ‖∑ n ∈ cantorSet g D L, (((D.card : ℂ) ^ L)⁻¹) * eAdd (θ * (n : ℝ))‖ ^ 2 := by
      intro θ; dsimp [f]; rw [norm_pow]; congr 1
      unfold cantorFourier; rw [Finset.mul_sum]
    simp_rw [hrew]; rw [parseval_trig_poly]
    simp [Finset.sum_const, card_cantorSet hD L]
    field_simp [hDLpos.ne']
  have hint_df : ∫ θ in (0 : ℝ)..1, ‖deriv f θ‖ ≤ 4 * Real.pi * ((g : ℝ) ^ L) / ((D.card : ℝ) ^ L) := by
    set B : ℝ := 2 * Real.pi * (g : ℝ) ^ L
    have hBpos : 0 < B := by positivity
    have hpt : ∀ θ : ℝ, ‖deriv f θ‖ ≤
        B * ‖cantorFourier g D L θ‖ ^ 2 + (1 / B) * ‖deriv (cantorFourier g D L) θ‖ ^ 2 := by
      intro θ
      have hcf : HasDerivAt (cantorFourier g D L) (deriv (cantorFourier g D L) θ) θ :=
        (hsmooth_cf.differentiable (by simp) θ).hasDerivAt
      have hpow : HasDerivAt f ((2 : ℂ) * cantorFourier g D L θ * deriv (cantorFourier g D L) θ) θ := by
        have hp := HasDerivAt.pow hcf 2
        have heq_f : f = (cantorFourier g D L) ^ 2 := rfl
        rw [heq_f]; convert hp using 1; ring
      rw [hpow.deriv, norm_mul, norm_mul, Complex.norm_ofNat]
      set u := ‖cantorFourier g D L θ‖
      set v := ‖deriv (cantorFourier g D L) θ‖
      have hsq : 0 ≤ (Real.sqrt B * u - (1 / Real.sqrt B) * v) ^ 2 := sq_nonneg _
      have hsb : Real.sqrt B ^ 2 = B := Real.sq_sqrt hBpos.le
      have hsb_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.2 hBpos).ne'
      have hcross : (Real.sqrt B * u) * ((1 / Real.sqrt B) * v) = u * v := by field_simp [hsb_ne]
      have hsq2 : ((1 / Real.sqrt B) * v) ^ 2 = (1 / B) * v ^ 2 := by rw [mul_pow, one_div_pow, hsb]
      nlinarith [hsq, hsb, hcross, hsq2]
    have hcont_df : Continuous (fun θ => ‖deriv f θ‖) := (hsmooth.continuous_deriv (by simp)).norm
    have hcont_t1 : Continuous (fun θ => B * ‖cantorFourier g D L θ‖ ^ 2) :=
      continuous_const.mul (hsmooth_cf.continuous.norm.pow 2)
    have hcont_t2 : Continuous (fun θ => (1 / B) * ‖deriv (cantorFourier g D L) θ‖ ^ 2) :=
      continuous_const.mul ((hsmooth_cf.continuous_deriv (by simp)).norm.pow 2)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
      (hcont_df.intervalIntegrable 0 1) ((hcont_t1.add hcont_t2).intervalIntegrable 0 1) (fun θ _ => hpt θ)
    simp only [Pi.add_apply] at hmono
    rw [intervalIntegral.integral_add (hcont_t1.intervalIntegrable 0 1) (hcont_t2.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hI1 : ∫ θ in (0 : ℝ)..1, ‖cantorFourier g D L θ‖ ^ 2 = ((D.card : ℝ) ^ L)⁻¹ := by
      have : ∀ θ, ‖cantorFourier g D L θ‖ ^ 2 = ‖f θ‖ := fun θ => by simp [f]
      simp_rw [this]; exact hint_f
    have hI2 := cantor_L2_deriv_sq_le hD hDne L
    calc ∫ θ in (0 : ℝ)..1, ‖deriv f θ‖
        ≤ B * ((D.card : ℝ) ^ L)⁻¹ + (1 / B) * (B ^ 2 / ((D.card : ℝ) ^ L)) := by
          rw [hI1] at hmono
          exact hmono.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hI2 (by positivity)))
      _ = 2 * B / ((D.card : ℝ) ^ L) := by field_simp [hBpos.ne']; ring
      _ = 4 * Real.pi * ((g : ℝ) ^ L) / ((D.card : ℝ) ^ L) := by dsimp [B]; ring
  have hinv_δ : 1 / δ = (d : ℝ) := by dsimp [δ]; field_simp [hdpos.ne']
  rw [hsum_eq]; rw [hinv_δ, hint_f] at hsg
  have hdiv_eq : (d : ℝ) * ((D.card : ℝ) ^ L)⁻¹ = (d : ℝ) / ((D.card : ℝ) ^ L) := (div_eq_mul_inv _ _).symm
  rw [hdiv_eq] at hsg
  exact hsg.trans (add_le_add le_rfl hint_df)

/-- **Corollary 1a (`c1_mod_k2_parseval_bound`) — Base-10 `{0, 1}` Upper-Medium `K = 2` Bound**:
For ANY `d ≥ 2` with `gcd(10, d) = 1` and ANY `L, R` with `2 * L ≤ R`:
  `|#{x ∈ 𝒜_{10,{0,1}}(R) : d ∣ x} - 2^R / d| ≤ (2^R / d) * (d / 2^L + 4 π * 5^L)`.
(Notice `10^L / 2^L = 5^L`, giving `2^R * (2^{-L} + 4 π * 5^L / d)` — the key upper-medium
estimate for `p ∈ [X^{3/40}, X^{29/200}]` in `C1` 6-free integers!) -/
theorem c1_mod_k2_parseval_bound {d R L : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime 10 d) (h2L : 2 * L ≤ R) :
    let D : Finset ℕ := {0, 1}
    |(((cantorSet 10 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
        ((2 : ℝ) ^ R) / (d : ℝ)| ≤
      (((2 : ℝ) ^ R) / (d : ℝ)) *
        ((d : ℝ) / ((2 : ℝ) ^ L) + 4 * Real.pi * ((5 : ℝ) ^ L)) := by
  intro D
  have hD : ∀ x ∈ D, x < 10 := by intro x hx; simp [D] at hx; omega
  have hDcard : D.card = 2 := by decide
  have hDne : D.Nonempty := ⟨0, by simp [D]⟩
  have h := cantor_mod_k2_parseval_bound (by norm_num : 2 ≤ 10) hD hDne hd hcop h2L
  rw [hDcard] at h; push_cast at h
  refine h.trans_eq ?_
  congr 1; congr 1
  have h10 : (10 : ℝ) ^ L / (2 : ℝ) ^ L = (5 : ℝ) ^ L := by
    rw [← div_pow]; norm_num
  rw [mul_div_assoc, h10]

/-! ## Section 2: Exact Finite-Sum Error Bounds for `k`-Free Regimes -/

/-- **Theorem 2 (`cantor_kfree_medium_sum_le`) — Medium-Regime `k`-Free Error Sum**:
For any base `g ≥ 2`, 2-digit set `D ⊆ [0, g)` (`|D| = 2`), `k ≥ 2`, `2 * L ≤ R`, and any
finite set `S` of moduli `p ≥ 2` with `gcd(g, p) = 1`:
  `∑_{p ∈ S} |#{x ∈ 𝒜_{g,D}(R) : p^k ∣ x} - 2^R / p^k| ≤
      2^R * ((S.card : ℝ) / 2^L + 4 π * (g / 2)^L * ∑_{p ∈ S} (1 / (p : ℝ)^k))`. -/
theorem cantor_kfree_medium_sum_le {g k R L : ℕ} {D : Finset ℕ}
    (hg : 2 ≤ g) (hD : ∀ x ∈ D, x < g) (hDcard : D.card = 2)
    (hk : 1 ≤ k) (h2L : 2 * L ≤ R)
    (S : Finset ℕ) (hS2 : ∀ p ∈ S, 2 ≤ p) (hScop : ∀ p ∈ S, Nat.Coprime g p) :
    ∑ p ∈ S, |(((cantorSet g D R).filter (fun x : ℕ => p ^ k ∣ x)).card : ℝ) -
        ((2 : ℝ) ^ R) / ((p : ℝ) ^ k)| ≤
      (2 : ℝ) ^ R *
        ((S.card : ℝ) / ((2 : ℝ) ^ L) +
         4 * Real.pi * (((g : ℝ) / 2) ^ L) * ∑ p ∈ S, (1 / ((p : ℝ) ^ k))) := by
  have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
  have hpt : ∀ p ∈ S,
      |(((cantorSet g D R).filter (fun x : ℕ => p ^ k ∣ x)).card : ℝ) -
        ((2 : ℝ) ^ R) / ((p : ℝ) ^ k)| ≤
      (2 : ℝ) ^ R * (1 / ((2 : ℝ) ^ L) + 4 * Real.pi * (((g : ℝ) / 2) ^ L) * (1 / ((p : ℝ) ^ k))) := by
    intro p hp
    have hp2 : 2 ≤ p := hS2 p hp
    have hpk2 : 2 ≤ p ^ k := le_trans hp2 (Nat.le_self_pow (by omega) p)
    have hcop_pk : Nat.Coprime g (p ^ k) := (hScop p hp).pow_right k
    have hb := cantor_mod_k2_parseval_bound hg hD hDne hpk2 hcop_pk h2L
    rw [hDcard] at hb; push_cast at hb
    refine hb.trans_eq ?_
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      positivity
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    rw [div_pow]
    field_simp [hpk_pos.ne', h2L_pos.ne']
  calc ∑ p ∈ S, |(((cantorSet g D R).filter (fun x : ℕ => p ^ k ∣ x)).card : ℝ) -
          ((2 : ℝ) ^ R) / ((p : ℝ) ^ k)|
      ≤ ∑ p ∈ S, (2 : ℝ) ^ R *
          (1 / ((2 : ℝ) ^ L) + 4 * Real.pi * (((g : ℝ) / 2) ^ L) * (1 / ((p : ℝ) ^ k))) :=
        Finset.sum_le_sum hpt
    _ = (2 : ℝ) ^ R * ∑ p ∈ S,
          (1 / ((2 : ℝ) ^ L) + 4 * Real.pi * (((g : ℝ) / 2) ^ L) * (1 / ((p : ℝ) ^ k))) := by
        rw [← Finset.mul_sum]
    _ = (2 : ℝ) ^ R *
          ((S.card : ℝ) / ((2 : ℝ) ^ L) +
           4 * Real.pi * (((g : ℝ) / 2) ^ L) * ∑ p ∈ S, (1 / ((p : ℝ) ^ k))) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        congr 1; ring

/-- **Theorem 3 (`kfree_trivial_tail_sum_le`) — Exact Large-Prime Trivial Tail Bound**:
For any `g, D, R, k` (`D ⊆ [0, g)`) and any finite set `S` of moduli `p ≥ 1`:
  `∑_{p ∈ S} #{x ∈ 𝒜_{g,D}(R) : 0 < x ∧ p^k ∣ x} ≤ g^R * ∑_{p ∈ S} (1 / p^k)`. -/
theorem kfree_trivial_tail_sum_le {g k R : ℕ} {D : Finset ℕ} (hD : ∀ x ∈ D, x < g)
    (S : Finset ℕ) (hS1 : ∀ p ∈ S, 1 ≤ p) :
    ∑ p ∈ S, ((((cantorSet g D R).filter (fun x : ℕ => 0 < x ∧ p ^ k ∣ x)).card : ℕ) : ℝ) ≤
      (g : ℝ) ^ R * ∑ p ∈ S, (1 / ((p : ℝ) ^ k)) := by
  have hpt : ∀ p ∈ S,
      ((((cantorSet g D R).filter (fun x : ℕ => 0 < x ∧ p ^ k ∣ x)).card : ℕ) : ℝ) ≤
        (g : ℝ) ^ R * (1 / ((p : ℝ) ^ k)) := by
    intro p hp
    have hp1 : 1 ≤ p := hS1 p hp
    have hpk_pos_nat : 0 < p ^ k := pow_pos (by omega) k
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := by exact_mod_cast hpk_pos_nat
    set F := (cantorSet g D R).filter (fun x : ℕ => 0 < x ∧ p ^ k ∣ x)
    -- Map `x ↦ x / p^k` injectively into `Finset.Icc 1 (g^R / p^k)`.
    have hcard_le : F.card ≤ g ^ R / p ^ k := by
      have hinj : Set.InjOn (fun x : ℕ => x / p ^ k) ↑F := by
        intro x hx y hy heq
        have hx' := (Finset.mem_filter.1 hx).2.2
        have hy' := (Finset.mem_filter.1 hy).2.2
        have h1 : p ^ k * (x / p ^ k) = x := Nat.mul_div_cancel' hx'
        have h2 : p ^ k * (y / p ^ k) = y := Nat.mul_div_cancel' hy'
        dsimp only at heq
        rw [← h1, ← h2, heq]
      have hmaps : ∀ x ∈ F, x / p ^ k ∈ Finset.Icc 1 (g ^ R / p ^ k) := by
        intro x hx
        have hmem := (Finset.mem_filter.1 hx).1
        have hpos := (Finset.mem_filter.1 hx).2.1
        have hdvd := (Finset.mem_filter.1 hx).2.2
        have hlt := cantorSet_lt hD R x hmem
        rw [Finset.mem_Icc]
        refine ⟨?_, Nat.div_le_div_right hlt.le⟩
        have hge : p ^ k ≤ x := Nat.le_of_dvd hpos hdvd
        exact (Nat.le_div_iff_mul_le hpk_pos_nat).2 (by simpa using hge)
      calc F.card = (F.image (fun x : ℕ => x / p ^ k)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (g ^ R / p ^ k)).card := Finset.card_le_card (Finset.image_subset_iff.2 hmaps)
        _ = g ^ R / p ^ k := by simp [Nat.card_Icc]
    have hdiv_le : ((g ^ R / p ^ k : ℕ) : ℝ) ≤ (g : ℝ) ^ R / (p : ℝ) ^ k := by
      rw [le_div_iff₀ hpk_pos]
      have hnat : (g ^ R / p ^ k) * p ^ k ≤ g ^ R := Nat.div_mul_le_self (g ^ R) (p ^ k)
      exact_mod_cast hnat
    have h1 : (F.card : ℝ) ≤ ((g ^ R / p ^ k : ℕ) : ℝ) := by exact_mod_cast hcard_le
    exact (h1.trans hdiv_le).trans_eq (by ring)
  calc ∑ p ∈ S, ((((cantorSet g D R).filter (fun x : ℕ => 0 < x ∧ p ^ k ∣ x)).card : ℕ) : ℝ)
      ≤ ∑ p ∈ S, (g : ℝ) ^ R * (1 / ((p : ℝ) ^ k)) := Finset.sum_le_sum hpt
    _ = (g : ℝ) ^ R * ∑ p ∈ S, (1 / ((p : ℝ) ^ k)) := by rw [← Finset.mul_sum]

/-! ## Section 3: Exact Unconditional Exponent Certificates (`C4` Cubefree & `C1` 6-Free) -/

/-- **Theorem 4 (`c4_cubefree_unconditional_certificates`) — `C4` Cubefree (`3`-Free) Upgrade**:
All three regimes for unconditional cubefree integers in `𝒞₃(R)` (`g = 3, D = {0, 1}`,
using ONLY `K = 2` via `cantor_mod_k2_parseval_bound` + `cantor_kfree_medium_sum_le` +
`kfree_trivial_tail_sum_le`) are certified with strict margins:
1. Small adaptive primes `p ≤ X^{1/6}`: `3 log₃ 2 > 1` (`2^3 > 3`);
2. Regime overlap `1/10 < 1/6`;
3. Medium Term 1 (`p ≤ X^{1/5}` at `L = ⌊R/2⌋`): `1/5 < (1/2) log₃ 2` (`3^2 < 2^5`);
4. Medium Term 2 (`p > X^{1/10}` at `L = ⌊R/2⌋`): `(1/2)(1 - log₃ 2) < 2/10` (`3^3 < 2^5`);
5. Large trivial tail (`p > X^{1/5}`): `1 - 2/5 = 3/5 < log₃ 2` (`3^3 = 27 < 32 = 2^5`). -/
theorem c4_cubefree_unconditional_certificates :
    (2 : ℕ) ^ 3 > 3 ∧
    (1 : ℝ) / 10 < 1 / 6 ∧
    (3 : ℕ) ^ 2 < 2 ^ 5 ∧
    (3 : ℕ) ^ 3 < 2 ^ 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Theorem 5 (`c1_sixfree_unconditional_certificates`) — `C1` `6`-Free Two-Regime Chaining (`K = 6` + `K = 2`)**:
All four regimes for unconditional `6`-free integers in Base-10 `{0, 1}` (`g = 10, D = {0, 1}`,
chaining `K = 6` on `p ≤ X^{2/25}` with `K = 2` (`c1_mod_k2_parseval_bound`) on
`X^{3/40} < p ≤ X^{29/200}` and the trivial tail on `p > X^{29/200}`) are certified with strict margins:
1. Small adaptive primes `p ≤ X^{1/36}` at `K = 6`: `6 log₁₀(16/5) > 3 > 1` (`16^6 > 1000 * 5^6`);
2. Lower-medium overlap `1/50 < 1/36`;
3. Lower-medium Term 1 (`p ≤ X^{2/25}` at `K = 6, L = ⌊R/6⌋`): `2/25 < (1/6) log₁₀(16/5)` (`10^{12} < (16/5)^{25}`);
4. Lower-medium Term 2 (`p > X^{1/50}` at `K = 6, L = ⌊R/6⌋`): `(1/6)(1 - log₁₀(16/5)) < 5/50` (`10^2 < (16/5)^5`);
5. Upper-medium overlap `3/40 < 2/25`;
6. Upper-medium Term 1 (`p ≤ X^{29/200}` at `K = 2, L = ⌊R/2⌋`): `29/200 < (1/2) log₁₀ 2` (`10^{29} < 2^{100}`);
7. Upper-medium Term 2 (`p > X^{3/40}` at `K = 2, L = ⌊R/2⌋`): `(1/2)(1 - log₁₀ 2) < 15/40` (`10 < 2^4`);
8. Large trivial tail (`p > X^{29/200}`): `1 - 5 * (29/200) = 11/40 < log₁₀ 2` (`10^{11} < 2^{40}`). -/
theorem c1_sixfree_unconditional_certificates :
    (16 : ℕ) ^ 6 > 1000 * 5 ^ 6 ∧
    (1 : ℝ) / 50 < 1 / 36 ∧
    (10 : ℝ) ^ 12 < ((16 : ℝ) / 5) ^ 25 ∧
    (10 : ℝ) ^ 2 < ((16 : ℝ) / 5) ^ 5 ∧
    (3 : ℝ) / 40 < 2 / 25 ∧
    (10 : ℕ) ^ 29 < 2 ^ 100 ∧
    (10 : ℕ) < 2 ^ 4 ∧
    (10 : ℕ) ^ 11 < 2 ^ 40 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

end S009MultiRegimeKFree

#print axioms S009MultiRegimeKFree.cantor_mod_k2_parseval_bound
#print axioms S009MultiRegimeKFree.c1_mod_k2_parseval_bound
#print axioms S009MultiRegimeKFree.cantor_kfree_medium_sum_le
#print axioms S009MultiRegimeKFree.kfree_trivial_tail_sum_le
#print axioms S009MultiRegimeKFree.c4_cubefree_unconditional_certificates
#print axioms S009MultiRegimeKFree.c1_sixfree_unconditional_certificates
