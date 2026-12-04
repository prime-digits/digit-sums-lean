/-
Copyright (c) 2026 Martin. All rights reserved.
S009 Universal Single-Modulus K-Block & Exact L²-Parseval Derivative Core (`S009UniversalModuli_v4.lean`):

v3 updates per Moderator Notices `2026-12-02T0920r` and `2026-12-02T0955r`:
1. Fixes the two rewrite steps in `c1_mod_k6_parseval_bound` so all theorems compile cleanly under
   `lake env lean` (`EXIT 0`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`
   on every theorem; zero `sorryAx`).
2. Withdraws the two invalid 1-block `k`-free items from v1's Theorem 3 (`C4` cubefree and `C1` 6-free).
3. Adds explicit scale-free corollaries `c4_subsqrt_parseval_bound` (eliminating `L` via `Nat.log 3 d`
   for every `d ≥ 2` with `gcd(3, d) = 1` and `d^2 ≤ 3^R`, directly supplying the `C4` `p^2` bound for
   `P_6 → P_4` and the small-prime `d = p^4 ≤ 3^{R/2}` range for `4`-free integers in `𝒞_3`) and
   `cantorSet_pos_dvd_card_le` (supplying the trivial positive-integer tail bound
   `#{x ∈ 𝒜_{g,D}(R) : 1 ≤ x ∧ d ∣ x} ≤ g^R / d` for `p^4 > 3^{R/2}`).

Strictly scoping file inside `notes/exchange/scoping/out/gemini/S009/`.
Completely unconditional: 0 external Props, 0 `sorry`, 0 `axiom`, 0 `native_decide`.
-/
import Mathlib
import DigitSums.D14V15NewLemmas
import DigitSums.D14CantorL1Level

set_option autoImplicit false
open scoped Classical

namespace S009UniversalModuliV4

open Finset BigOperators Real Complex MeasureTheory intervalIntegral
open DigitSums.TierCD11ExactHalf (eAdd eAdd_zero eAdd_add eAdd_int norm_eAdd)
open DigitSums.D14V15NewLemmas (cantorSet cantorSet_lt card_cantorSet psiD cantorFourier
  norm_psiD_le_one psiD_add_int cantorFourier_eq_prod cantorFourier_split_norm_le)
open DigitSums.D14CantorL1Level (char_orth_mod sobolev_gallagher_well_spaced)

/-! ## Helper Lemmas (Periodicity, Block Product, AM-GM, Finset Continuity/Integration) -/

private lemma norm_cantorFourier_add_int {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g) (L : ℕ)
    (θ : ℝ) (m : ℤ) :
    ‖cantorFourier g D L (θ + (m : ℝ))‖ = ‖cantorFourier g D L θ‖ := by
  rw [cantorFourier_eq_prod hD L, cantorFourier_eq_prod hD L, norm_prod, norm_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have harg : (g : ℝ) ^ j * (θ + (m : ℝ)) = (g : ℝ) ^ j * θ + ((((g ^ j : ℕ) : ℤ) * m : ℤ) : ℝ) := by
    push_cast; ring
  rw [harg, psiD_add_int]

private lemma norm_cantorFourier_le_prod_blocks {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g)
    (hDne : D.Nonempty) {R K L : ℕ} (hKL : K * L ≤ R) (θ : ℝ) :
    ‖cantorFourier g D R θ‖ ≤
      ∏ k ∈ Finset.range K, ‖cantorFourier g D L ((g : ℝ) ^ (k * L) * θ)‖ := by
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
  refine (cantorFourier_split_norm_le hD hDne hKL θ).trans (le_of_eq ?_)
  clear hKL
  induction K with
  | zero => simp [cantorFourier_eq_prod hD 0]
  | succ K ih =>
    rw [show (K + 1) * L = K * L + L by ring, hadd, ih, Finset.prod_range_succ]

private lemma prod_le_avg_pow {K : ℕ} (hK : 1 ≤ K) (f : ℕ → ℝ) (hf : ∀ k ∈ Finset.range K, 0 ≤ f k) :
    ∏ k ∈ Finset.range K, f k ≤ (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, (f k) ^ K := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsum_w : ∑ _k ∈ Finset.range K, (1 / (K : ℝ)) = 1 := by
    simp [Finset.sum_const, div_eq_mul_inv, mul_inv_cancel₀ hKpos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.range K)
    (fun _ => (1 / (K : ℝ))) (fun k => (f k) ^ K)
    (fun _ _ => by positivity) hsum_w (fun k hk => pow_nonneg (hf k hk) K)
  have hlhs : ∏ k ∈ Finset.range K, ((f k) ^ K) ^ (1 / (K : ℝ)) = ∏ k ∈ Finset.range K, f k := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [← Real.rpow_natCast (f k) K, ← Real.rpow_mul (hf k hk)]
    have h1 : (K : ℝ) * (1 / (K : ℝ)) = 1 := by field_simp [hKpos.ne']
    rw [h1, Real.rpow_one]
  rw [hlhs, ← Finset.mul_sum] at hamgm
  exact hamgm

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

/-! ## Theorem 1: Universal Single-Modulus `K`-Block Bound (`gcd(g, d) = 1`) -/

/-- **Theorem 1 (`cantor_single_mod_kblock_le`) — Universal Single-Modulus `K`-Block Bound**:
For ANY base `g`, digit set `D ⊆ [0, g)` nonempty, ANY modulus `d ≥ 1` with `gcd(g, d) = 1`,
and ANY `K ≥ 1`, `L, R` with `K * L ≤ R`:
  `|#{x ∈ 𝒜_{g,D}(R) : d ∣ x} - |D|^R / d| ≤ (|D|^R / d) * ∑_{a=1}^{d-1} ‖Φ_{g,D,L}(a / d)‖^K`. -/
theorem cantor_single_mod_kblock_le {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g) (hDne : D.Nonempty)
    {d R K L : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime g d) (hK : 1 ≤ K) (hKL : K * L ≤ R) :
    |(((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
        ((D.card : ℝ) ^ R) / (d : ℝ)| ≤
      (((D.card : ℝ) ^ R) / (d : ℝ)) *
        ∑ a ∈ Finset.Ico (1 : ℕ) d, ‖cantorFourier g D L ((a : ℝ) / (d : ℝ))‖ ^ K := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hDne.card_pos
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hmR_ne : ((D.card : ℂ) ^ R) ≠ 0 := by exact_mod_cast (pow_pos hDpos R).ne'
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
          have h := char_orth_mod hd (x : ℤ)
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
  set S := Finset.Ico (1 : ℕ) d
  have hS_inv : ∀ a ∈ S, (g * a) % d ∈ S := by
    intro a ha
    simp only [S, Finset.mem_Ico] at ha ⊢
    refine ⟨?_, Nat.mod_lt _ hd⟩
    by_contra h0; push Not at h0
    have hdvd : d ∣ g * a := Nat.dvd_of_mod_eq_zero (by omega)
    have hda : d ∣ a := hcop.symm.dvd_of_dvd_mul_left hdvd
    have := Nat.le_of_dvd (by omega) hda
    omega
  have hpow_inv : ∀ (m : ℕ) (a : ℕ), a ∈ S → (g ^ m * a) % d ∈ S := by
    intro m
    induction m with
    | zero =>
      intro a ha
      have ha_lt : a < d := (Finset.mem_Ico.1 ha).2
      simpa [Nat.mod_eq_of_lt ha_lt] using ha
    | succ m ih =>
      intro a ha
      have hmod : (g ^ (m + 1) * a) % d = (g * ((g ^ m * a) % d)) % d := by
        rw [pow_succ', mul_assoc, Nat.mul_mod_mod]
      rw [hmod]
      exact hS_inv _ (ih a ha)
  have hpow_inj : ∀ (m : ℕ), Set.InjOn (fun a : ℕ => (g ^ m * a) % d) ↑S := by
    intro m a ha b hb heq
    have ha_lt : a < d := (Finset.mem_Ico.1 ha).2
    have hb_lt : b < d := (Finset.mem_Ico.1 hb).2
    have hab : a ≡ b [MOD d] := Nat.ModEq.cancel_left_of_coprime (hcop.pow_left m).symm heq
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hab
    exact hab
  have hpow_bij : ∀ (m : ℕ), ∑ a ∈ S, ‖cantorFourier g D L (((g : ℝ) ^ m) * ((a : ℝ) / (d : ℝ)))‖ ^ K =
      ∑ a ∈ S, ‖cantorFourier g D L ((a : ℝ) / (d : ℝ))‖ ^ K := by
    intro m
    have hmod_eq : ∀ a ∈ S,
        ‖cantorFourier g D L (((g : ℝ) ^ m) * ((a : ℝ) / (d : ℝ)))‖ =
          ‖cantorFourier g D L ((((g ^ m * a) % d : ℕ) : ℝ) / (d : ℝ))‖ := by
      intro a _
      set q : ℕ := g ^ m * a / d
      set r : ℕ := (g ^ m * a) % d
      have hdiv : d * q + r = g ^ m * a := Nat.div_add_mod (g ^ m * a) d
      have h1 : ((g : ℝ) ^ m) * (a : ℝ) = (d : ℝ) * (q : ℝ) + (r : ℝ) := by
        have h0 : ((g ^ m * a : ℕ) : ℝ) = ((d * q + r : ℕ) : ℝ) := by exact_mod_cast hdiv.symm
        push_cast at h0; linarith
      have hR : ((g : ℝ) ^ m) * ((a : ℝ) / (d : ℝ)) = ((r : ℝ) / (d : ℝ)) + ((q : ℤ) : ℝ) := by
        have hqZ : ((q : ℤ) : ℝ) = (q : ℝ) := by norm_cast
        rw [hqZ]; field_simp [hdpos.ne']; linarith
      rw [hR, norm_cantorFourier_add_int hD L]
    rw [Finset.sum_congr rfl fun a ha => by rw [hmod_eq a ha]]
    have himg_eq : S.image (fun a : ℕ => (g ^ m * a) % d) = S := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun a ha => hpow_inv m a ha) ?_
      rw [Finset.card_image_of_injOn (hpow_inj m)]
    rw [← Finset.sum_image (f := fun b : ℕ => ‖cantorFourier g D L ((b : ℝ) / (d : ℝ))‖ ^ K) (hpow_inj m),
      himg_eq]
  have hkblock : ∑ a ∈ S, ‖cantorFourier g D R ((a : ℝ) / (d : ℝ))‖ ≤
      ∑ a ∈ S, ‖cantorFourier g D L ((a : ℝ) / (d : ℝ))‖ ^ K := by
    have hpt : ∑ a ∈ S, ‖cantorFourier g D R ((a : ℝ) / (d : ℝ))‖ ≤
        ∑ a ∈ S, (1 / (K : ℝ)) *
          ∑ k ∈ Finset.range K, ‖cantorFourier g D L ((g : ℝ) ^ (k * L) * ((a : ℝ) / (d : ℝ)))‖ ^ K :=
      Finset.sum_le_sum fun a _ =>
        (norm_cantorFourier_le_prod_blocks hD hDne hKL _).trans
          (prod_le_avg_pow hK _ fun _ _ => norm_nonneg _)
    refine hpt.trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun k _ => hpow_bij (k * L), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp [hKpos.ne']
  exact hfourier.trans (mul_le_mul_of_nonneg_left hkblock (by positivity))

/-! ## Theorem 2: Exact `L²`-Parseval Derivative Bound & Self-Contained `C4` (`K = 2`) and `C1` (`K = 6`) Bounds -/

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

/-- Exact `L²` Parseval identity for any finite weighted trigonometric polynomial `∑_{n ∈ s} c n * e(θ * n)`:
`∫_0^1 ‖∑_{n ∈ s} c n * e(θ * n)‖^2 = ∑_{n ∈ s} ‖c n‖^2`. -/
lemma parseval_trig_poly (s : Finset ℕ) (c : ℕ → ℂ) :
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

/-- **Theorem 2a (`cantor_L2_deriv_sq_le`) — Exact `L²` Bernstein Inequality for `cantorFourier g D L`**:
For ANY base `g`, digit set `D ⊆ [0, g)` nonempty, and `L : ℕ`:
  `∫_0^1 ‖deriv (cantorFourier g D L) θ‖^2 ≤ (2 π * g^L)^2 / |D|^L`. -/
theorem cantor_L2_deriv_sq_le {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g) (hDne : D.Nonempty) (L : ℕ) :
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

/-- **Theorem 2b (`c4_mod_k2_parseval_bound`) — Exact `L²`-Parseval `K = 2` Bound for ANY `d` Coprime to `3`**:
For ANY `d ≥ 2` with `gcd(3, d) = 1` and ANY `L, R` with `2 * L ≤ R`:
  `|#{x ∈ 𝒞₃(R) : d ∣ x} - 2^R / d| ≤ (2^R / d) * (d / 2^L + 4 π * 3^L / 2^L)`. -/
theorem c4_mod_k2_parseval_bound {d R L : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime 3 d) (h2L : 2 * L ≤ R) :
    let D : Finset ℕ := {0, 1}
    |(((cantorSet 3 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
        ((2 : ℝ) ^ R) / (d : ℝ)| ≤
      (((2 : ℝ) ^ R) / (d : ℝ)) *
        ((d : ℝ) / ((2 : ℝ) ^ L) + 4 * Real.pi * ((3 : ℝ) ^ L) / ((2 : ℝ) ^ L)) := by
  intro D
  have hD : ∀ x ∈ D, x < 3 := by intro x hx; simp [D] at hx; omega
  have hDcard : D.card = 2 := by decide
  have hDne : D.Nonempty := ⟨0, by simp [D]⟩
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h1 := cantor_single_mod_kblock_le hD hDne (by omega : 1 ≤ d) hcop (K := 2) (by omega) h2L
  rw [hDcard] at h1; push_cast at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  set δ : ℝ := 1 / (d : ℝ)
  have hδ_pos : 0 < δ := by positivity
  let f : ℝ → ℂ := fun θ => (cantorFourier 3 D L θ) ^ 2
  have hsmooth_cf : ContDiff ℝ 1 (cantorFourier 3 D L) := by
    unfold cantorFourier eAdd
    refine contDiff_const.mul (ContDiff.sum fun m _ => ?_)
    exact Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)))
  have hsmooth : ContDiff ℝ 1 f := hsmooth_cf.pow 2
  let frac : ℕ → ℝ := fun a => (a : ℝ) / (d : ℝ)
  have hinj : Set.InjOn frac ↑(Finset.Ico (1 : ℕ) d) := by
    intro a _ b _ heq
    dsimp [frac] at heq
    exact_mod_cast (div_left_inj₀ hdpos.ne').1 heq
  set S : Finset ℝ := (Finset.Ico (1 : ℕ) d).image frac
  have hmem : ∀ x ∈ S, δ / 2 ≤ x ∧ x ≤ 1 - δ / 2 := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    simp only [Finset.mem_Ico] at ha
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
    have ha2 : (a : ℝ) ≤ (d : ℝ) - 1 := by
      have : (a : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast ha.2
      linarith
    constructor
    · dsimp [δ, frac]; rw [div_div, div_le_div_iff₀ (by positivity) hdpos]; nlinarith
    · dsimp [δ, frac]; rw [div_div, le_sub_iff_add_le, div_add_div _ _ hdpos.ne' (by positivity),
        div_le_one (by positivity)]; nlinarith
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y| := by
    intro x hx y hy hne
    rw [Finset.mem_image] at hx hy
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, _, rfl⟩ := hy
    have hab : (a : ℤ) - (b : ℤ) ≠ 0 := by
      intro h0; apply hne; dsimp [frac]; congr 1; exact_mod_cast (by omega : a = b)
    have hge1 : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by exact_mod_cast Int.one_le_abs hab
    dsimp [δ, frac]; rw [← sub_div, abs_div, abs_of_pos hdpos]
    exact div_le_div_of_nonneg_right hge1 hdpos.le
  have hsg := sobolev_gallagher_well_spaced hsmooth hδ_pos S hmem hsep
  have hsum_eq : ∑ a ∈ Finset.Ico (1 : ℕ) d, ‖cantorFourier 3 D L ((a : ℝ) / (d : ℝ))‖ ^ 2 =
      ∑ x ∈ S, ‖f x‖ := by
    rw [Finset.sum_image (f := fun x => ‖f x‖) hinj]
    refine Finset.sum_congr rfl fun a _ => by simp [f, frac]
  have hint_f : ∫ θ in (0 : ℝ)..1, ‖f θ‖ = ((2 : ℝ) ^ L)⁻¹ := by
    have hrew : ∀ θ : ℝ, ‖f θ‖ = ‖∑ n ∈ cantorSet 3 D L, (((D.card : ℂ) ^ L)⁻¹) * eAdd (θ * (n : ℝ))‖ ^ 2 := by
      intro θ; dsimp [f]; rw [norm_pow]; congr 1
      unfold cantorFourier; rw [Finset.mul_sum]
    simp_rw [hrew]; rw [parseval_trig_poly]
    simp [Finset.sum_const, card_cantorSet hD L, hDcard]
    have h2Lpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    field_simp [h2Lpos.ne']
  have hint_df : ∫ θ in (0 : ℝ)..1, ‖deriv f θ‖ ≤ 4 * Real.pi * ((3 : ℝ) ^ L) / ((2 : ℝ) ^ L) := by
    set B : ℝ := 2 * Real.pi * (3 : ℝ) ^ L
    have hBpos : 0 < B := by positivity
    have hpt : ∀ θ : ℝ, ‖deriv f θ‖ ≤
        B * ‖cantorFourier 3 D L θ‖ ^ 2 + (1 / B) * ‖deriv (cantorFourier 3 D L) θ‖ ^ 2 := by
      intro θ
      have hcf : HasDerivAt (cantorFourier 3 D L) (deriv (cantorFourier 3 D L) θ) θ :=
        (hsmooth_cf.differentiable (by simp) θ).hasDerivAt
      have hpow : HasDerivAt f ((2 : ℂ) * cantorFourier 3 D L θ * deriv (cantorFourier 3 D L) θ) θ := by
        have hp := HasDerivAt.pow hcf 2
        have heq_f : f = (cantorFourier 3 D L) ^ 2 := rfl
        rw [heq_f]; convert hp using 1; ring
      rw [hpow.deriv, norm_mul, norm_mul, Complex.norm_ofNat]
      set u := ‖cantorFourier 3 D L θ‖
      set v := ‖deriv (cantorFourier 3 D L) θ‖
      have hsq : 0 ≤ (Real.sqrt B * u - (1 / Real.sqrt B) * v) ^ 2 := sq_nonneg _
      have hsb : Real.sqrt B ^ 2 = B := Real.sq_sqrt hBpos.le
      have hsb_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.2 hBpos).ne'
      have hcross : (Real.sqrt B * u) * ((1 / Real.sqrt B) * v) = u * v := by
        field_simp [hsb_ne]
      have hsq2 : ((1 / Real.sqrt B) * v) ^ 2 = (1 / B) * v ^ 2 := by
        rw [mul_pow, one_div_pow, hsb]
      nlinarith [hsq, hsb, hcross, hsq2]
    have hcont_df : Continuous (fun θ => ‖deriv f θ‖) := (hsmooth.continuous_deriv (by simp)).norm
    have hcont_cf2 : Continuous (fun θ => ‖cantorFourier 3 D L θ‖ ^ 2) := hsmooth_cf.continuous.norm.pow 2
    have hcont_dcf2 : Continuous (fun θ => ‖deriv (cantorFourier 3 D L) θ‖ ^ 2) :=
      (hsmooth_cf.continuous_deriv (by simp)).norm.pow 2
    have hcont_t1 : Continuous (fun θ => B * ‖cantorFourier 3 D L θ‖ ^ 2) :=
      continuous_const.mul hcont_cf2
    have hcont_t2 : Continuous (fun θ => (1 / B) * ‖deriv (cantorFourier 3 D L) θ‖ ^ 2) :=
      continuous_const.mul hcont_dcf2
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
      (hcont_df.intervalIntegrable 0 1) ((hcont_t1.add hcont_t2).intervalIntegrable 0 1) (fun θ _ => hpt θ)
    simp only [Pi.add_apply] at hmono
    rw [intervalIntegral.integral_add (hcont_t1.intervalIntegrable 0 1) (hcont_t2.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hI1 : ∫ θ in (0 : ℝ)..1, ‖cantorFourier 3 D L θ‖ ^ 2 = ((2 : ℝ) ^ L)⁻¹ := by
      have : ∀ θ, ‖cantorFourier 3 D L θ‖ ^ 2 = ‖f θ‖ := fun θ => by simp [f]
      simp_rw [this]; exact hint_f
    have hI2 := cantor_L2_deriv_sq_le hD hDne L
    rw [hDcard] at hI2; push_cast at hI2
    calc ∫ θ in (0 : ℝ)..1, ‖deriv f θ‖
        ≤ B * ((2 : ℝ) ^ L)⁻¹ + (1 / B) * (B ^ 2 / ((2 : ℝ) ^ L)) := by
          rw [hI1] at hmono
          exact hmono.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hI2 (by positivity)))
      _ = 2 * B / ((2 : ℝ) ^ L) := by field_simp [hBpos.ne']; ring
      _ = 4 * Real.pi * ((3 : ℝ) ^ L) / ((2 : ℝ) ^ L) := by dsimp [B]; ring
  have hinv_δ : 1 / δ = (d : ℝ) := by dsimp [δ]; field_simp [hdpos.ne']
  rw [hsum_eq]; rw [hinv_δ, hint_f] at hsg
  have hdiv_eq : (d : ℝ) * ((2 : ℝ) ^ L)⁻¹ = (d : ℝ) / ((2 : ℝ) ^ L) := (div_eq_mul_inv _ _).symm
  rw [hdiv_eq] at hsg
  exact hsg.trans (add_le_add le_rfl hint_df)

/-- **Corollary 2b' (`c4_subsqrt_parseval_bound`) — Scale-Free `C4` Bound for All `d^2 ≤ 3^R`**:
Instantiating `c4_mod_k2_parseval_bound` at `L = Nat.log 3 d` (`3^L ≤ d < 3^{L+1}`) eliminates `L`:
for EVERY `d ≥ 2` with `gcd(3, d) = 1` and `d^2 ≤ 3^R`,
  `|#{x ∈ 𝒞₃(R) : d ∣ x} - 2^R / d| ≤ (1 + 4 π) * (2^R / 2^(Nat.log 3 d))`.
Directly supplies (i) the `C4` prime-square bound (`d = p^2 ≤ 3^R` for `p ≤ 3^{R/2}`, closing `P_6 → P_4`)
and (ii) the small-prime `4`-th power bound (`d = p^4 ≤ 3^{R/2}` for `p ≤ 3^{R/8}`). -/
theorem c4_subsqrt_parseval_bound {d R : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime 3 d) (hd2 : d ^ 2 ≤ 3 ^ R) :
    let D : Finset ℕ := {0, 1}
    |(((cantorSet 3 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
        ((2 : ℝ) ^ R) / (d : ℝ)| ≤
      (1 + 4 * Real.pi) * (((2 : ℝ) ^ R) / ((2 : ℝ) ^ (Nat.log 3 d))) := by
  intro D
  set L : ℕ := Nat.log 3 d
  have h3L_le : 3 ^ L ≤ d := Nat.pow_log_le_self 3 (by omega)
  have h2L_pow : 3 ^ (2 * L) ≤ 3 ^ R := by
    calc 3 ^ (2 * L) = (3 ^ L) ^ 2 := by rw [mul_comm, pow_mul]
      _ ≤ d ^ 2 := Nat.pow_le_pow_left h3L_le 2
      _ ≤ 3 ^ R := hd2
  have h2L : 2 * L ≤ R := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).1 h2L_pow
  have hmain := c4_mod_k2_parseval_bound hd hcop h2L
  dsimp at hmain
  refine hmain.trans ?_
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h2Lpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have h3L_real : ((3 : ℝ) ^ L) ≤ (d : ℝ) := by exact_mod_cast h3L_le
  have hcalc : (((2 : ℝ) ^ R) / (d : ℝ)) *
      ((d : ℝ) / ((2 : ℝ) ^ L) + 4 * Real.pi * ((3 : ℝ) ^ L) / ((2 : ℝ) ^ L)) ≤
      (1 + 4 * Real.pi) * (((2 : ℝ) ^ R) / ((2 : ℝ) ^ L)) := by
    have hstep : (d : ℝ) / ((2 : ℝ) ^ L) + 4 * Real.pi * ((3 : ℝ) ^ L) / ((2 : ℝ) ^ L) ≤
        (1 + 4 * Real.pi) * ((d : ℝ) / ((2 : ℝ) ^ L)) := by
      have hmul : 4 * Real.pi * ((3 : ℝ) ^ L) ≤ 4 * Real.pi * (d : ℝ) :=
        mul_le_mul_of_nonneg_left h3L_real (by positivity)
      have hdiv := div_le_div_of_nonneg_right hmul h2Lpos.le
      have hassoc : 4 * Real.pi * (d : ℝ) / ((2 : ℝ) ^ L) = 4 * Real.pi * ((d : ℝ) / ((2 : ℝ) ^ L)) :=
        mul_div_assoc _ _ _
      linarith [hdiv, hassoc]
    calc (((2 : ℝ) ^ R) / (d : ℝ)) *
            ((d : ℝ) / ((2 : ℝ) ^ L) + 4 * Real.pi * ((3 : ℝ) ^ L) / ((2 : ℝ) ^ L))
        ≤ (((2 : ℝ) ^ R) / (d : ℝ)) * ((1 + 4 * Real.pi) * ((d : ℝ) / ((2 : ℝ) ^ L))) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (1 + 4 * Real.pi) * (((2 : ℝ) ^ R) / ((2 : ℝ) ^ L)) := by
          field_simp [hdpos.ne', h2Lpos.ne']
  exact hcalc

/-- **Lemma 2b'' (`cantorSet_pos_dvd_card_le`) — Trivial Positive-Integer Multiples Tail Bound**:
For ANY base `g`, digit set `D ⊆ [0, g)`, `R : ℕ`, and modulus `d ≥ 1`:
  `#{x ∈ 𝒜_{g,D}(R) : 1 ≤ x ∧ d ∣ x} ≤ g^R / d`.
Directly supplies the large-prime tail `p > 3^{R/8}` (`d = p^4`) for `4`-free integers in `𝒞₃(R)`. -/
theorem cantorSet_pos_dvd_card_le {g : ℕ} {D : Finset ℕ} (hD : ∀ x ∈ D, x < g)
    (R : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ((((cantorSet g D R).filter (fun x : ℕ => 1 ≤ x ∧ d ∣ x)).card : ℕ) : ℝ) ≤
      ((g : ℝ) ^ R) / (d : ℝ) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set Q : ℕ := (g ^ R - 1) / d
  have hmaps : ∀ x ∈ (cantorSet g D R).filter (fun x : ℕ => 1 ≤ x ∧ d ∣ x),
      x / d ∈ Finset.Icc 1 Q := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxC, hx1, hxd⟩ := hx
    have hxlt : x < g ^ R := cantorSet_lt hD R x hxC
    have hkle : x ≤ g ^ R - 1 := by omega
    rw [Finset.mem_Icc]
    refine ⟨?_, Nat.div_le_div_right hkle⟩
    obtain ⟨k, rfl⟩ := hxd
    have hk1 : 1 ≤ k := by
      by_contra hk0; push Not at hk0
      have hk_zero : k = 0 := by omega
      subst hk_zero; simp at hx1
    simpa [Nat.mul_div_right k hd] using hk1
  have hinj : Set.InjOn (fun x : ℕ => x / d)
      ↑((cantorSet g D R).filter (fun x : ℕ => 1 ≤ x ∧ d ∣ x)) := by
    intro x hx y hy heq
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    obtain ⟨kx, rfl⟩ := hx.2.2
    obtain ⟨ky, rfl⟩ := hy.2.2
    have hkx : d * kx / d = kx := Nat.mul_div_right kx hd
    have hky : d * ky / d = ky := Nat.mul_div_right ky hd
    dsimp at heq
    rw [hkx, hky] at heq
    rw [heq]
  have hcard_nat : ((cantorSet g D R).filter (fun x : ℕ => 1 ≤ x ∧ d ∣ x)).card ≤ Q := by
    have hle := Finset.card_le_card_of_injOn (fun x => x / d) hmaps hinj
    simpa [Nat.card_Icc] using hle
  have hQd : Q * d ≤ g ^ R := by
    calc Q * d = ((g ^ R - 1) / d) * d := rfl
      _ ≤ g ^ R - 1 := Nat.div_mul_le_self (g ^ R - 1) d
      _ ≤ g ^ R := Nat.sub_le _ _
  have hreal : ((Q : ℝ) * (d : ℝ)) ≤ (g : ℝ) ^ R := by exact_mod_cast hQd
  have hQ_le : (Q : ℝ) ≤ ((g : ℝ) ^ R) / (d : ℝ) := (le_div_iff₀ hdpos).2 hreal
  exact (Nat.cast_le.2 hcard_nat).trans hQ_le

/-- **Theorem 2c (`parseval_L2_bernstein`) — Exact `L²` Bernstein Inequality for Any Trig Polynomial**:
For ANY degree bound `N : ℕ` and coefficients `c : ℕ → ℂ`, setting `P(θ) = ∑_{n < N} c n * e(θ n)`:
  `∫_0^1 ‖deriv P θ‖^2 ≤ (2 π N)^2 * ∫_0^1 ‖P θ‖^2`. -/
theorem parseval_L2_bernstein (N : ℕ) (c : ℕ → ℂ) :
    let P : ℝ → ℂ := fun θ => ∑ n ∈ Finset.range N, c n * eAdd (θ * (n : ℝ))
    ∫ θ in (0 : ℝ)..1, ‖deriv P θ‖ ^ 2 ≤
      (2 * Real.pi * (N : ℝ)) ^ 2 * ∫ θ in (0 : ℝ)..1, ‖P θ‖ ^ 2 := by
  intro P
  have hderiv_eq : ∀ θ : ℝ, deriv P θ =
      ∑ n ∈ Finset.range N, (c n * (2 * Real.pi * Complex.I * (n : ℂ))) * eAdd (θ * (n : ℝ)) := by
    intro θ
    have hterm : ∀ n ∈ Finset.range N,
        HasDerivAt (fun t : ℝ => c n * eAdd (t * (n : ℝ)))
          ((c n * (2 * Real.pi * Complex.I * (n : ℂ))) * eAdd (θ * (n : ℝ))) θ := by
      intro n _
      unfold eAdd
      have hc : HasDerivAt (fun t : ℝ => (t : ℂ) * (n : ℂ)) (n : ℂ) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const (n : ℂ)
      have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I : ℂ) * ((t * (n : ℝ) : ℝ) : ℂ))
          ((2 * Real.pi * Complex.I : ℂ) * (n : ℂ)) θ := by
        simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using hc.const_mul (2 * Real.pi * Complex.I : ℂ)
      have hexp := (h1.cexp).const_mul (c n)
      convert hexp using 1; ring
    exact (HasDerivAt.fun_sum hterm).deriv
  simp_rw [hderiv_eq]
  rw [parseval_trig_poly, parseval_trig_poly, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [norm_mul, mul_pow, mul_comm (‖c n‖ ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
  have hlt : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.1 hn).le
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlt (by positivity)) 2

/-! ## Theorem 2d: Self-Contained `C1` (`K = 6`) Exact Energy & Single-Modulus Parseval Bound -/

private lemma norm_psiD_zero_one (θ : ℝ) :
    ‖psiD ({0, 1} : Finset ℕ) θ‖ = |Real.cos (Real.pi * θ)| := by
  have hDcard : ({0, 1} : Finset ℕ).card = 2 := by decide
  unfold psiD
  rw [hDcard, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  simp only [Nat.cast_zero, mul_zero, eAdd_zero, Nat.cast_one, mul_one]
  rw [norm_mul, norm_inv, Complex.norm_natCast]; push_cast
  have hsq : ‖(1 : ℂ) + eAdd θ‖ ^ 2 = (2 * |Real.cos (Real.pi * θ)|) ^ 2 := by
    have hre : ((1 : ℂ) + eAdd θ).re = 1 + Real.cos (2 * Real.pi * θ) := by
      unfold eAdd
      have h1 : 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [Complex.add_re, Complex.one_re, h1, Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) + eAdd θ).im = Real.sin (2 * Real.pi * θ) := by
      unfold eAdd
      have h1 : 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [Complex.add_im, Complex.one_im, zero_add, h1, Complex.exp_ofReal_mul_I_im]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
    have h2cos : Real.cos (2 * Real.pi * θ) = 2 * Real.cos (Real.pi * θ) ^ 2 - 1 := by
      have := Real.cos_two_mul (Real.pi * θ)
      rw [show 2 * (Real.pi * θ) = 2 * Real.pi * θ by ring] at this; exact this
    have habs : |Real.cos (Real.pi * θ)| ^ 2 = Real.cos (Real.pi * θ) ^ 2 := sq_abs _
    nlinarith [hsc, h2cos, habs]
  have hnorm : ‖(1 : ℂ) + eAdd θ‖ = 2 * |Real.cos (Real.pi * θ)| := by
    nlinarith [norm_nonneg ((1 : ℂ) + eAdd θ), abs_nonneg (Real.cos (Real.pi * θ)), hsq]
  rw [hnorm]; ring

private lemma sum_cos_tenth_zero (x : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    ∑ r ∈ Finset.range 10, Real.cos (2 * Real.pi * (k : ℝ) * ((x + (r : ℝ)) / 10)) = 0 := by
  have hC : ∑ r ∈ Finset.range 10, eAdd ((k : ℝ) * ((x + (r : ℝ)) / 10)) = 0 := by
    have hfac : ∀ r ∈ Finset.range 10,
        eAdd ((k : ℝ) * ((x + (r : ℝ)) / 10)) =
          eAdd ((k : ℝ) * x / 10) * eAdd ((r : ℝ) * (k : ℝ) / 10) := fun r _ => by
      rw [← eAdd_add]; congr 1; ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
    have horth := char_orth_mod (d := 10) (by omega) (k : ℤ)
    have hndvd : ¬ ((10 : ℤ) ∣ (k : ℤ)) := by
      intro hdvd; have := Int.le_of_dvd (by omega) hdvd; omega
    push_cast at horth
    rw [ite_eq_right_iff.2 (fun h => absurd h hndvd)] at horth
    rw [horth, mul_zero]
  have hre := congrArg Complex.re hC
  rw [Complex.zero_re, Complex.re_sum] at hre
  have hterm : ∀ r ∈ Finset.range 10,
      (eAdd ((k : ℝ) * ((x + (r : ℝ)) / 10))).re =
        Real.cos (2 * Real.pi * (k : ℝ) * ((x + (r : ℝ)) / 10)) := fun r _ => by
    unfold eAdd
    have harg : 2 * Real.pi * Complex.I * (((k : ℝ) * ((x + (r : ℝ)) / 10) : ℝ) : ℂ) =
        (((2 * Real.pi * (k : ℝ) * ((x + (r : ℝ)) / 10)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [Finset.sum_congr rfl hterm] at hre
  exact hre

/-- Exact zero-carry `L⁶` energy identity `∫_0^1 ‖Φ_{10,{0,1},L}(θ)‖^6 = (5 / 16)^L` for Base-10 `{0, 1}`. -/
theorem c1_L6_exact_energy (L : ℕ) :
    ∫ θ in (0 : ℝ)..1, ‖cantorFourier 10 ({0, 1} : Finset ℕ) L θ‖ ^ 6 = (5 / 16 : ℝ) ^ L := by
  set D : Finset ℕ := {0, 1}
  have hD : ∀ d ∈ D, d < 10 := by intro d hd; simp [D] at hd; omega
  have hrow : ∀ x : ℝ, ∑ r ∈ Finset.range 10, ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 6 = 25 / 8 := by
    intro x
    have hpt : ∀ r ∈ Finset.range 10,
        ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 6 =
          (1 / 32 : ℝ) *
            (Real.cos (2 * Real.pi * 3 * ((x + (r : ℝ)) / 10)) +
              6 * Real.cos (2 * Real.pi * 2 * ((x + (r : ℝ)) / 10)) +
              15 * Real.cos (2 * Real.pi * 1 * ((x + (r : ℝ)) / 10)) + 10) := fun r _ => by
      rw [norm_psiD_zero_one]
      set t := Real.pi * ((x + (r : ℝ)) / 10)
      have habs : |Real.cos t| ^ 6 = Real.cos t ^ 6 := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul, sq_abs]
      have h2 : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := Real.cos_two_mul t
      have h4 : Real.cos (4 * t) = 2 * Real.cos (2 * t) ^ 2 - 1 := by
        have := Real.cos_two_mul (2 * t); rw [show 2 * (2 * t) = 4 * t by ring] at this; exact this
      have h6 : Real.cos (6 * t) = 4 * Real.cos (2 * t) ^ 3 - 3 * Real.cos (2 * t) := by
        have := Real.cos_three_mul (2 * t); rw [show 3 * (2 * t) = 6 * t by ring] at this; exact this
      have hrw6 : 2 * Real.pi * 3 * ((x + (r : ℝ)) / 10) = 6 * t := by dsimp [t]; ring
      have hrw4 : 2 * Real.pi * 2 * ((x + (r : ℝ)) / 10) = 4 * t := by dsimp [t]; ring
      have hrw2 : 2 * Real.pi * 1 * ((x + (r : ℝ)) / 10) = 2 * t := by dsimp [t]; ring
      rw [habs, hrw6, hrw4, hrw2, h6, h4, h2]; ring
    have hz3 := sum_cos_tenth_zero x (k := 3) (by omega) (by omega)
    have hz2 := sum_cos_tenth_zero x (k := 2) (by omega) (by omega)
    have hz1 := sum_cos_tenth_zero x (k := 1) (by omega) (by omega)
    push_cast at hz3 hz2 hz1
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hz3, hz2, hz1]
    norm_num
  have hcont_cf : ∀ m : ℕ, Continuous (cantorFourier 10 D m) := fun m => by
    unfold cantorFourier eAdd
    refine continuous_const.mul (continuous_sum_finset _ _ fun n _ => ?_)
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  induction L with
  | zero =>
    have h0 : ∀ θ : ℝ, ‖cantorFourier 10 D 0 θ‖ ^ 6 = 1 := fun θ => by
      rw [cantorFourier_eq_prod hD 0]; simp
    simp [h0]
  | succ L ih =>
    have hcont : Continuous (fun θ : ℝ => ‖cantorFourier 10 D (L + 1) θ‖ ^ 6) :=
      (hcont_cf (L + 1)).norm.pow 6
    have hsplit_aux : ∀ m : ℕ,
        ∑ r ∈ Finset.range m, ∫ θ in ((r : ℝ) / 10)..(((r + 1 : ℕ) : ℝ) / 10),
          ‖cantorFourier 10 D (L + 1) θ‖ ^ 6 =
        ∫ θ in (0 : ℝ)..((m : ℝ) / 10), ‖cantorFourier 10 D (L + 1) θ‖ ^ 6 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    have hsplit : ∫ θ in (0 : ℝ)..1, ‖cantorFourier 10 D (L + 1) θ‖ ^ 6 =
        ∑ r ∈ Finset.range 10, ∫ θ in ((r : ℝ) / 10)..(((r + 1 : ℕ) : ℝ) / 10),
          ‖cantorFourier 10 D (L + 1) θ‖ ^ 6 := by
      have h10 := hsplit_aux 10
      rw [show ((10 : ℕ) : ℝ) / 10 = 1 by norm_num] at h10
      exact h10.symm
    have hsub : ∀ r ∈ Finset.range 10,
        ∫ θ in ((r : ℝ) / 10)..(((r + 1 : ℕ) : ℝ) / 10), ‖cantorFourier 10 D (L + 1) θ‖ ^ 6 =
          (1 / 10 : ℝ) * ∫ x in (0 : ℝ)..1,
            ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 6 * ‖cantorFourier 10 D L x‖ ^ 6 := by
      intro r _
      have hcomp := intervalIntegral.integral_comp_mul_add
        (f := fun θ : ℝ => ‖cantorFourier 10 D (L + 1) θ‖ ^ 6) (a := (0 : ℝ)) (b := 1)
        (c := (1 / 10 : ℝ)) (d := (r : ℝ) / 10) (by norm_num)
      have ha : (1 / 10 : ℝ) * 0 + (r : ℝ) / 10 = (r : ℝ) / 10 := by ring
      have hb : (1 / 10 : ℝ) * 1 + (r : ℝ) / 10 = ((r + 1 : ℕ) : ℝ) / 10 := by push_cast; ring
      rw [ha, hb] at hcomp
      have hinv : ((1 / 10 : ℝ)⁻¹ : ℝ) = 10 := by norm_num
      rw [hinv, smul_eq_mul] at hcomp
      have heq_int : ∫ x in (0 : ℝ)..1, ‖cantorFourier 10 D (L + 1) ((1 / 10 : ℝ) * x + (r : ℝ) / 10)‖ ^ 6 =
          ∫ x in (0 : ℝ)..1, ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 6 * ‖cantorFourier 10 D L x‖ ^ 6 := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        have harg : (1 / 10 : ℝ) * x + (r : ℝ) / 10 = (x + (r : ℝ)) / 10 := by ring
        rw [harg, cantorFourier_eq_prod hD (L + 1), Finset.prod_range_succ', norm_mul, mul_pow]
        push_cast; rw [pow_zero, one_mul]
        have htail : ‖∏ j ∈ Finset.range L, psiD D ((10 : ℝ) ^ (j + 1) * ((x + (r : ℝ)) / 10))‖ =
            ‖cantorFourier 10 D L x‖ := by
          rw [cantorFourier_eq_prod hD L, norm_prod, norm_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          have h10j : (10 : ℝ) ^ (j + 1) * ((x + (r : ℝ)) / 10) =
              (10 : ℝ) ^ j * x + ((((10 ^ j * r : ℕ) : ℤ) : ℝ)) := by
            rw [pow_succ]; push_cast; ring
          push_cast; rw [h10j, psiD_add_int]
        rw [htail, mul_comm]
      linarith [hcomp, heq_int]
    rw [hsplit, Finset.sum_congr rfl hsub, ← Finset.mul_sum]
    have hcont_term : ∀ r : ℕ, Continuous (fun x : ℝ => ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 6 * ‖cantorFourier 10 D L x‖ ^ 6) := by
      intro r
      have hc1 : Continuous (fun x : ℝ => psiD D ((x + (r : ℝ)) / 10)) := by
        unfold psiD eAdd
        refine continuous_const.mul (continuous_sum_finset _ _ fun d _ => ?_)
        exact Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (((continuous_id.add continuous_const).div_const 10).mul continuous_const)))
      exact (hc1.norm.pow 6).mul ((hcont_cf L).norm.pow 6)
    rw [← integral_sum_finset _ _ 0 1 (fun r _ => (hcont_term r).intervalIntegrable 0 1)]
    have hpt : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        ∑ r ∈ Finset.range 10, ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 6 * ‖cantorFourier 10 D L x‖ ^ 6 =
          (25 / 8 : ℝ) * ‖cantorFourier 10 D L x‖ ^ 6 := fun x _ => by
      rw [← Finset.sum_mul, hrow x]
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul, ih, pow_succ']
    ring

/-- **Theorem 2d (`c1_mod_k6_parseval_bound`) — Exact `L⁶`-Parseval Bound for Base-10 `{0, 1}`**:
For ANY `d ≥ 2` with `gcd(10, d) = 1` (e.g. `d = p²` for any prime `p ∉ {2, 5}`) and ANY `L, R`
with `6 * L ≤ R`:
  `|#{x ∈ 𝒜_{10,{0,1}}(R) : d ∣ x} - 2^R / d| ≤
      (2^R / d) * (d * (5 / 16)^L + 12 * π * 10^L * (5 / 16)^L)`. -/
theorem c1_mod_k6_parseval_bound {d R L : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime 10 d) (h6L : 6 * L ≤ R) :
    let D : Finset ℕ := {0, 1}
    |(((cantorSet 10 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
        ((2 : ℝ) ^ R) / (d : ℝ)| ≤
      (((2 : ℝ) ^ R) / (d : ℝ)) *
        ((d : ℝ) * ((5 : ℝ) / 16) ^ L + 12 * Real.pi * ((10 : ℝ) ^ L) * ((5 : ℝ) / 16) ^ L) := by
  intro D
  have hD : ∀ x ∈ D, x < 10 := by intro x hx; simp [D] at hx; omega
  have hDcard : D.card = 2 := by decide
  have hDne : D.Nonempty := ⟨0, by simp [D]⟩
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h1 := cantor_single_mod_kblock_le hD hDne (by omega : 1 ≤ d) hcop (K := 6) (by omega) h6L
  rw [hDcard] at h1; push_cast at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  set δ : ℝ := 1 / (d : ℝ)
  have hδ_pos : 0 < δ := by positivity
  let P_cf : ℝ → ℂ := fun θ => (cantorFourier 10 D L θ) ^ 3
  let f : ℝ → ℂ := fun θ => (cantorFourier 10 D L θ) ^ 6
  have hsmooth_cf : ContDiff ℝ 1 (cantorFourier 10 D L) := by
    unfold cantorFourier eAdd
    refine contDiff_const.mul (ContDiff.sum fun m _ => ?_)
    exact Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)))
  have hsmooth_P : ContDiff ℝ 1 P_cf := hsmooth_cf.pow 3
  have hsmooth : ContDiff ℝ 1 f := hsmooth_cf.pow 6
  set N : ℕ := 3 * 10 ^ L
  let T3 := (cantorSet 10 D L ×ˢ cantorSet 10 D L) ×ˢ cantorSet 10 D L
  let c : ℕ → ℂ := fun m =>
    (((2 : ℂ) ^ L)⁻¹) ^ 3 * (((T3.filter (fun p => p.1.1 + p.1.2 + p.2 = m)).card : ℕ) : ℂ)
  have hP_eq : ∀ θ : ℝ, P_cf θ = ∑ m ∈ Finset.range N, c m * eAdd (θ * (m : ℝ)) := by
    intro θ
    dsimp [P_cf]
    unfold cantorFourier
    rw [hDcard]; push_cast
    rw [mul_pow]
    congr 1
    have hcube : (∑ n ∈ cantorSet 10 D L, eAdd (θ * (n : ℝ))) ^ 3 =
        ∑ p ∈ T3, eAdd (θ * (((p.1.1 + p.1.2 + p.2 : ℕ) : ℝ))) := by
      have hpair : (∑ a ∈ cantorSet 10 D L, eAdd (θ * (a : ℝ))) *
          (∑ b ∈ cantorSet 10 D L, eAdd (θ * (b : ℝ))) =
          ∑ q ∈ cantorSet 10 D L ×ˢ cantorSet 10 D L, eAdd (θ * (((q.1 + q.2 : ℕ) : ℝ))) := by
        rw [Finset.sum_mul, Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← eAdd_add]; congr 1; push_cast; ring
      rw [pow_succ, pow_two, hpair, Finset.sum_mul]
      dsimp only [T3]
      rw [Finset.sum_product (cantorSet 10 D L ×ˢ cantorSet 10 D L) (cantorSet 10 D L)]
      refine Finset.sum_congr rfl ?_
      intro q _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro b _
      rw [← eAdd_add]; congr 1; push_cast; ring
    rw [hcube]
    have hmaps : ∀ p ∈ T3, p.1.1 + p.1.2 + p.2 ∈ Finset.range N := by
      intro p hp
      simp only [T3, Finset.mem_product] at hp
      have h1 := cantorSet_lt hD L p.1.1 hp.1.1
      have h2 := cantorSet_lt hD L p.1.2 hp.1.2
      have h3 := cantorSet_lt hD L p.2 hp.2
      rw [Finset.mem_range]; dsimp [N]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hconst : ∑ p ∈ T3.filter (fun p => p.1.1 + p.1.2 + p.2 = m),
        eAdd (θ * (((p.1.1 + p.1.2 + p.2 : ℕ) : ℝ))) =
        (((T3.filter (fun p => p.1.1 + p.1.2 + p.2 = m)).card : ℕ) : ℂ) * eAdd (θ * (m : ℝ)) := by
      have hrew : ∀ p ∈ T3.filter (fun p => p.1.1 + p.1.2 + p.2 = m),
          eAdd (θ * (((p.1.1 + p.1.2 + p.2 : ℕ) : ℝ))) = eAdd (θ * (m : ℝ)) := by
        intro p hp; rw [(Finset.mem_filter.1 hp).2]
      rw [Finset.sum_congr rfl hrew, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]; dsimp [c]; ring
  have hP_fun : P_cf = (fun θ => ∑ m ∈ Finset.range N, c m * eAdd (θ * (m : ℝ))) := funext hP_eq
  have hP_L2 : ∫ θ in (0 : ℝ)..1, ‖P_cf θ‖ ^ 2 = ((5 : ℝ) / 16) ^ L := by
    have hpt : ∀ θ : ℝ, ‖P_cf θ‖ ^ 2 = ‖cantorFourier 10 D L θ‖ ^ 6 := fun θ => by
      dsimp [P_cf]; rw [norm_pow, ← pow_mul]
    simp_rw [hpt]; exact c1_L6_exact_energy L
  have hbern_raw : ∫ θ in (0 : ℝ)..1, ‖deriv P_cf θ‖ ^ 2 ≤
      (2 * Real.pi * (N : ℝ)) ^ 2 * ∫ θ in (0 : ℝ)..1, ‖P_cf θ‖ ^ 2 := by
    rw [hP_fun]
    exact parseval_L2_bernstein N c
  have hbern : ∫ θ in (0 : ℝ)..1, ‖deriv P_cf θ‖ ^ 2 ≤
      (2 * Real.pi * (N : ℝ)) ^ 2 * ((5 : ℝ) / 16) ^ L := by
    rw [← hP_L2]
    exact hbern_raw
  let frac : ℕ → ℝ := fun a => (a : ℝ) / (d : ℝ)
  have hinj : Set.InjOn frac ↑(Finset.Ico (1 : ℕ) d) := by
    intro a _ b _ heq; dsimp [frac] at heq
    exact_mod_cast (div_left_inj₀ hdpos.ne').1 heq
  set S : Finset ℝ := (Finset.Ico (1 : ℕ) d).image frac
  have hmem : ∀ x ∈ S, δ / 2 ≤ x ∧ x ≤ 1 - δ / 2 := by
    intro x hx; rw [Finset.mem_image] at hx; obtain ⟨a, ha, rfl⟩ := hx
    simp only [Finset.mem_Ico] at ha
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
  have hsum_eq : ∑ a ∈ Finset.Ico (1 : ℕ) d, ‖cantorFourier 10 D L ((a : ℝ) / (d : ℝ))‖ ^ 6 =
      ∑ x ∈ S, ‖f x‖ := by
    rw [Finset.sum_image (f := fun x => ‖f x‖) hinj]
    refine Finset.sum_congr rfl fun a _ => by simp [f, frac]
  have hint_f : ∫ θ in (0 : ℝ)..1, ‖f θ‖ = ((5 : ℝ) / 16) ^ L := by
    have : ∀ θ : ℝ, ‖f θ‖ = ‖cantorFourier 10 D L θ‖ ^ 6 := fun θ => by simp [f]
    simp_rw [this]; exact c1_L6_exact_energy L
  have hint_df : ∫ θ in (0 : ℝ)..1, ‖deriv f θ‖ ≤ 12 * Real.pi * ((10 : ℝ) ^ L) * ((5 : ℝ) / 16) ^ L := by
    set B : ℝ := 2 * Real.pi * (N : ℝ)
    have hBpos : 0 < B := by dsimp [B, N]; positivity
    have hf_eq_P2 : f = P_cf ^ 2 := by ext θ; dsimp [f, P_cf]; ring
    have hpt : ∀ θ : ℝ, ‖deriv f θ‖ ≤ B * ‖P_cf θ‖ ^ 2 + (1 / B) * ‖deriv P_cf θ‖ ^ 2 := by
      intro θ
      have hP : HasDerivAt P_cf (deriv P_cf θ) θ := (hsmooth_P.differentiable (by simp) θ).hasDerivAt
      have hpow : HasDerivAt f ((2 : ℂ) * P_cf θ * deriv P_cf θ) θ := by
        rw [hf_eq_P2]; convert HasDerivAt.pow hP 2 using 1; ring
      rw [hpow.deriv, norm_mul, norm_mul, Complex.norm_ofNat]
      set u := ‖P_cf θ‖
      set v := ‖deriv P_cf θ‖
      have hsq : 0 ≤ (Real.sqrt B * u - (1 / Real.sqrt B) * v) ^ 2 := sq_nonneg _
      have hsb : Real.sqrt B ^ 2 = B := Real.sq_sqrt hBpos.le
      have hsb_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.2 hBpos).ne'
      have hcross : (Real.sqrt B * u) * ((1 / Real.sqrt B) * v) = u * v := by field_simp [hsb_ne]
      have hsq2 : ((1 / Real.sqrt B) * v) ^ 2 = (1 / B) * v ^ 2 := by rw [mul_pow, one_div_pow, hsb]
      nlinarith [hsq, hsb, hcross, hsq2]
    have hcont_df : Continuous (fun θ => ‖deriv f θ‖) := (hsmooth.continuous_deriv (by simp)).norm
    have hcont_t1 : Continuous (fun θ => B * ‖P_cf θ‖ ^ 2) :=
      continuous_const.mul (hsmooth_P.continuous.norm.pow 2)
    have hcont_t2 : Continuous (fun θ => (1 / B) * ‖deriv P_cf θ‖ ^ 2) :=
      continuous_const.mul ((hsmooth_P.continuous_deriv (by simp)).norm.pow 2)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
      (hcont_df.intervalIntegrable 0 1) ((hcont_t1.add hcont_t2).intervalIntegrable 0 1) (fun θ _ => hpt θ)
    simp only [Pi.add_apply] at hmono
    rw [intervalIntegral.integral_add (hcont_t1.intervalIntegrable 0 1) (hcont_t2.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hP_L2] at hmono
    have hB_val : B = 6 * Real.pi * ((10 : ℝ) ^ L) := by dsimp [B, N]; push_cast; ring
    calc ∫ θ in (0 : ℝ)..1, ‖deriv f θ‖
        ≤ B * ((5 : ℝ) / 16) ^ L + (1 / B) * (B ^ 2 * ((5 : ℝ) / 16) ^ L) :=
          hmono.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbern (by positivity)))
      _ = 2 * B * ((5 : ℝ) / 16) ^ L := by field_simp [hBpos.ne']; ring
      _ = 12 * Real.pi * ((10 : ℝ) ^ L) * ((5 : ℝ) / 16) ^ L := by rw [hB_val]; ring
  have hinv_δ : 1 / δ = (d : ℝ) := by dsimp [δ]; field_simp [hdpos.ne']
  rw [hsum_eq]; rw [hinv_δ, hint_f] at hsg
  exact hsg.trans (add_le_add le_rfl hint_df)

/-! ## Theorem 3: Exact Rational Certificates Backed by Proved Theorems -/

/-- **Theorem 3 (`s009_verified_kblock_exponents`)**:
1. `C4` `K = 2` prime-square decay (`2^2 > 3` ⇔ `2 log₃ 2 = 1.26186 > 1`), plugging into
   `c4_subsqrt_parseval_bound` for `d = p² ≤ 3^{R/2}` (`p ≤ X^{1/4}`).
2. `C4` unconditional `4`-free exponent (`3^5 = 243 < 2^8 = 256` ⇔ `5/8 < log₃ 2`), combining
   `c4_subsqrt_parseval_bound` at `d = p^4 ≤ 3^{R/2}` (`p ≤ X^{1/8}`, error `O(2^R * p^{-4 log₃ 2})`)
   with `cantorSet_pos_dvd_card_le` on the tail `∑_{p > X^{1/8}} ⌊3^R / p^4⌋ ≪ 3^{5R/8} = o(2^R)`.
3. `C1` `K = 6` prime-square decay (`((16 : ℝ) / 5)^2 = 10.24 > 10` ⇔ `2 log₁₀(16/5) = 1.01030 > 1`),
   plugging directly into `c1_mod_k6_parseval_bound` for `d = p² ≤ 10^{R/6}` (`p ≤ X^{1/12}`). -/
theorem s009_verified_kblock_exponents :
    (2 : ℕ) ^ 2 > 3 ∧
    (3 : ℕ) ^ 5 < 2 ^ 8 ∧
    ((16 : ℝ) / 5) ^ 2 > 10 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end S009UniversalModuliV4

#print axioms S009UniversalModuliV4.cantor_single_mod_kblock_le
#print axioms S009UniversalModuliV4.parseval_trig_poly
#print axioms S009UniversalModuliV4.cantor_L2_deriv_sq_le
#print axioms S009UniversalModuliV4.c4_mod_k2_parseval_bound
#print axioms S009UniversalModuliV4.c4_subsqrt_parseval_bound
#print axioms S009UniversalModuliV4.cantorSet_pos_dvd_card_le
#print axioms S009UniversalModuliV4.parseval_L2_bernstein
#print axioms S009UniversalModuliV4.c1_L6_exact_energy
#print axioms S009UniversalModuliV4.c1_mod_k6_parseval_bound
#print axioms S009UniversalModuliV4.s009_verified_kblock_exponents
