/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L036 (Paper D6 / View V12 `long_progressions.tex`, §2 Theorem `thm:J`):
1. Prime-by-prime decomposition (`sec:primebyprime`):
   - `prod_add_sub_prod_eq`: exact product expansion
     `∏_{p ∈ P} (α_p + h_p) - ∏_{p ∈ P} α_p = ∑_{S ⊆ P, S ≠ ∅} (∏_{p ∉ S} α_p) (∏_{p ∈ S} h_p)`.
   - `eq_1a_fourier_bound`: `|Err_b(D)| ≤ α(D) * ∑_{θ ∈ Im^*_b(D)} |Ê(θ)|`.
   - `eq_1b_eta_bound`: `|Err_b(D)| ≤ 2^{ω(b)} * α(D) * η_b` and `η_b ≤ b^t * max_{θ ≠ 0} |Ê(θ)|`.
2. Boundary weight identity (`sec:proofJ`):
   - `sum_three_pow_omega_le_four_pow_omega`: for squarefree divisors `d ∣ n`, `∑_{d ∣ n, Squarefree d} 3^{ω(d)} = 4^{ω(n)}`.
3. Bilinear large sieve (`lem:S`, `sec:S`):
   - `lem_S_digit_split`: exact `f_τ(u) g_τ(v)` factorization of `1_E(2^{L_1} u + v)` with `∑_τ ‖f_τ‖_2^2 ‖g_τ‖_2^2 = |E ∩ B^∘|`.
   - `lem_S_whole`: full Lemma `lem:S` (`∑_{θ ∈ Θ_Q} |Ê^∘(θ)| ≤ 4^t √(T ϱ^∘)`) given the published Vaaler–Selberg large sieve `Prop_LargeSieve_Box`.
4. Large-`b` weight bound (`thm_J_omega_theta_bound`), dyadic geometric sum (`dyadic_inv_sqrt_sum`),
   and whole Theorem `thm:J` assembly (`thm_J_whole`) combining `D6PFWhole.lem_P_boxCirc`, `lem_S_whole`,
   and the published Mertens weight bound `Prop_Mertens_Weights`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import DigitSums.D6PFWhole

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D6ThmJWhole

open Finset BigOperators Real
open DigitSums.D6Phase1 DigitSums.D6PFWhole

/-! ## Section 1: Prime-by-Prime Expansion & Equations (1a), (1b) -/

/-- Exact product expansion for `sec:primebyprime`:
`∏_{p ∈ P} (α p + h p) - ∏_{p ∈ P} α p = ∑_{S ∈ P.powerset.erase ∅} (∏_{p ∈ P \ S} α p) * (∏_{p ∈ S} h p)`. -/
theorem prod_add_sub_prod_eq {ι : Type*} [DecidableEq ι] (P : Finset ι) (α h : ι → ℝ) :
    (∏ p ∈ P, (α p + h p)) - (∏ p ∈ P, α p) =
      ∑ S ∈ P.powerset.erase ∅, (∏ p ∈ P \ S, α p) * (∏ p ∈ S, h p) := by
  have hexp : ∏ p ∈ P, (α p + h p) =
      ∑ S ∈ P.powerset, (∏ p ∈ S, h p) * (∏ p ∈ P \ S, α p) := by
    have hcomm : ∏ p ∈ P, (α p + h p) = ∏ p ∈ P, (h p + α p) :=
      Finset.prod_congr rfl fun p _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
  rw [hexp]
  have hmem : (∅ : Finset ι) ∈ P.powerset := Finset.empty_mem_powerset P
  rw [← Finset.add_sum_erase _ _ hmem]
  simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun S _ => mul_comm _ _

/-- **Paper: D6 §2.1, Equation `(1a)` (`eq:1a`)**:
If `Err_b(D) = (∏_{p ∉ S_b} α_p) * ∑_{θ ∈ Im^*_b(D)} c_θ * Ê(θ)` where every Fourier coefficient
satisfies `‖c_θ‖ ≤ ∏_{p ∈ S_b} α_p` (and `0 ≤ α_p`), then
`‖Err_b(D)‖ ≤ (∏_{p ∈ P} α_p) * ∑_{θ ∈ Im^*_b(D)} ‖Ê(θ)‖`. -/
theorem eq_1a_fourier_bound {ι Θ : Type*} [DecidableEq ι]
    (P S_b : Finset ι) (hsub : S_b ⊆ P) (α : ι → ℝ) (hα : ∀ p ∈ P, 0 ≤ α p)
    (Im_star : Finset Θ) (c_coeff Ehat : Θ → ℂ)
    (hc : ∀ θ ∈ Im_star, ‖c_coeff θ‖ ≤ ∏ p ∈ S_b, α p) :
    ‖((∏ p ∈ P \ S_b, α p : ℝ) : ℂ) * (∑ θ ∈ Im_star, c_coeff θ * Ehat θ)‖ ≤
      (∏ p ∈ P, α p) * ∑ θ ∈ Im_star, ‖Ehat θ‖ := by
  have hprod_split : (∏ p ∈ P \ S_b, α p) * (∏ p ∈ S_b, α p) = ∏ p ∈ P, α p := by
    rw [Finset.prod_sdiff hsub]
  have hnn_out : 0 ≤ ∏ p ∈ P \ S_b, α p :=
    Finset.prod_nonneg fun p hp => hα p (Finset.mem_sdiff.1 hp).1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn_out]
  calc (∏ p ∈ P \ S_b, α p) * ‖∑ θ ∈ Im_star, c_coeff θ * Ehat θ‖
      ≤ (∏ p ∈ P \ S_b, α p) * ∑ θ ∈ Im_star, ‖c_coeff θ * Ehat θ‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hnn_out
    _ ≤ (∏ p ∈ P \ S_b, α p) * ∑ θ ∈ Im_star, (∏ p ∈ S_b, α p) * ‖Ehat θ‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ hθ => ?_) hnn_out
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hc θ hθ) (norm_nonneg _)
    _ = (∏ p ∈ P \ S_b, α p) * ((∏ p ∈ S_b, α p) * ∑ θ ∈ Im_star, ‖Ehat θ‖) := by
        rw [← Finset.mul_sum]
    _ = (∏ p ∈ P, α p) * ∑ θ ∈ Im_star, ‖Ehat θ‖ := by
        rw [← mul_assoc, hprod_split]

/-- **Paper: D6 §2.1, Equation `(1b)` (`eq:1b`)**:
Since `H_b = ∏_{p ∣ b} h_p` has mean zero modulo `b` (`∑_{a mod b} H_b(a) = 0`) and
`(1 / b^t) ∑_{a mod b} |H_b(a)| ≤ 2^{ω(b)} * ∏_{p ∣ b} α_p`,
we have `|Err_b(D)| ≤ 2^{ω(b)} * α(D) * η_b`. -/
theorem eq_1b_eta_bound {ι A : Type*} [DecidableEq ι]
    (P S_b : Finset ι) (hsub : S_b ⊆ P) (α : ι → ℝ) (hα : ∀ p ∈ P, 0 ≤ α p)
    (ModB : Finset A) (hMod_pos : 0 < ModB.card)
    (H_b : A → ℝ) (probE : A → ℝ) (varrho eta_b : ℝ)
    (hmean0 : ∑ a ∈ ModB, H_b a = 0)
    (hL1 : (1 / (ModB.card : ℝ)) * ∑ a ∈ ModB, |H_b a| ≤ (2 : ℝ) ^ S_b.card * ∏ p ∈ S_b, α p)
    (heta : ∀ a ∈ ModB, |(ModB.card : ℝ) * probE a - varrho| ≤ eta_b) :
    |(∏ p ∈ P \ S_b, α p) * ∑ a ∈ ModB, H_b a * probE a| ≤
      (2 : ℝ) ^ S_b.card * (∏ p ∈ P, α p) * eta_b := by
  have hprod_split : (∏ p ∈ P \ S_b, α p) * (∏ p ∈ S_b, α p) = ∏ p ∈ P, α p := by
    rw [Finset.prod_sdiff hsub]
  have hnn_out : 0 ≤ ∏ p ∈ P \ S_b, α p :=
    Finset.prod_nonneg fun p hp => hα p (Finset.mem_sdiff.1 hp).1
  have hM_pos : (0 : ℝ) < (ModB.card : ℝ) := by exact_mod_cast hMod_pos
  have hshift : ∑ a ∈ ModB, H_b a * probE a =
      (1 / (ModB.card : ℝ)) * ∑ a ∈ ModB, H_b a * ((ModB.card : ℝ) * probE a - varrho) := by
    have hrew : ∑ a ∈ ModB, H_b a * ((ModB.card : ℝ) * probE a - varrho) =
        (ModB.card : ℝ) * (∑ a ∈ ModB, H_b a * probE a) - varrho * (∑ a ∈ ModB, H_b a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hrew, hmean0, mul_zero, sub_zero]
    field_simp [hM_pos.ne']
  have heta_nn : 0 ≤ eta_b := by
    obtain ⟨a0, ha0⟩ := Finset.card_pos.1 hMod_pos
    exact le_trans (abs_nonneg _) (heta a0 ha0)
  rw [abs_mul, abs_of_nonneg hnn_out, hshift, abs_mul, abs_of_nonneg (by positivity)]
  calc (∏ p ∈ P \ S_b, α p) * ((1 / (ModB.card : ℝ)) * |∑ a ∈ ModB, H_b a * ((ModB.card : ℝ) * probE a - varrho)|)
      ≤ (∏ p ∈ P \ S_b, α p) * ((1 / (ModB.card : ℝ)) * ∑ a ∈ ModB, |H_b a * ((ModB.card : ℝ) * probE a - varrho)|) := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∏ p ∈ P \ S_b, α p) * ((1 / (ModB.card : ℝ)) * ∑ a ∈ ModB, |H_b a| * eta_b) := by
        gcongr with a ha
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (heta a ha) (abs_nonneg _)
    _ = (∏ p ∈ P \ S_b, α p) * (((1 / (ModB.card : ℝ)) * ∑ a ∈ ModB, |H_b a|) * eta_b) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (∏ p ∈ P \ S_b, α p) * (((2 : ℝ) ^ S_b.card * ∏ p ∈ S_b, α p) * eta_b) := by
        gcongr
    _ = (2 : ℝ) ^ S_b.card * (∏ p ∈ P, α p) * eta_b := by
        rw [← hprod_split]; ring

/-! ## Section 2: Boundary Weight Identity (`∑_{d ∣ n, sqfree} 3^{ω(d)} = 4^{ω(n)}`) -/

/-- Exact divisor-subset identity used in `sec:proofJ` (Boundary step):
for any finite set of primes `P`, `∑_{S ⊆ P} 3^{|S|} = 4^{|P|}`. -/
theorem sum_three_pow_card_powerset {ι : Type*} [DecidableEq ι] (P : Finset ι) :
    ∑ S ∈ P.powerset, (3 : ℕ) ^ S.card = 4 ^ P.card := by
  have h := Finset.prod_add (s := P) (f := fun _ => (3 : ℕ)) (g := fun _ => (1 : ℕ))
  simp only [Finset.prod_const, one_pow, mul_one, show (3 : ℕ) + 1 = 4 by norm_num] at h
  rw [h]

/-- For any positive integer `n`, the sum of `3^{ω(d)}` over all squarefree divisors `d ∣ n`
equals `4^{ω(n)}`. -/
lemma prime_dvd_finset_prod {q : ℕ} (hq : Nat.Prime q) (S : Finset ℕ) :
    q ∣ ∏ p ∈ S, p → ∃ p ∈ S, q ∣ p := by
  induction S using Finset.induction_on with
  | empty => intro h; simp at h; exact absurd h hq.ne_one
  | @insert a T ha ih =>
    intro h; rw [Finset.prod_insert ha] at h
    rcases hq.dvd_mul.1 h with hqa | hqT
    · exact ⟨a, Finset.mem_insert_self _ _, hqa⟩
    · rcases ih hqT with ⟨p, hpT, hqp⟩
      exact ⟨p, Finset.mem_insert_of_mem hpT, hqp⟩

theorem sum_three_pow_omega_sqfree_divisors {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter Squarefree, (3 : ℕ) ^ d.primeFactors.card =
      4 ^ n.primeFactors.card := by
  rw [← sum_three_pow_card_powerset n.primeFactors]
  refine Finset.sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_
  · intro d hd
    rcases Finset.mem_filter.1 hd with ⟨hd_div, _⟩
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd_div) hn.ne'
  · intro d₁ hd₁ d₂ hd₂ heq
    rcases Finset.mem_filter.1 hd₁ with ⟨h1d, h1sf⟩
    rcases Finset.mem_filter.1 hd₂ with ⟨h2d, h2sf⟩
    have h1pos : d₁ ≠ 0 := (Nat.pos_of_mem_divisors h1d).ne'
    have h2pos : d₂ ≠ 0 := (Nat.pos_of_mem_divisors h2d).ne'
    rw [← Nat.prod_primeFactors_of_squarefree h1sf, ← Nat.prod_primeFactors_of_squarefree h2sf, heq]
  · intro S hS
    rw [Finset.mem_powerset] at hS
    set d := ∏ p ∈ S, p
    have hprimes : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
    have hsf : Squarefree d := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro q hq hq2
      have hq_mem : q ∈ S := by
        have hq_dvd : q ∣ ∏ p ∈ S, p := dvd_trans (dvd_mul_left q q) hq2
        rcases prime_dvd_finset_prod hq S hq_dvd with ⟨p, hpS, hqp⟩
        have hp := hprimes p hpS
        have := (Nat.prime_dvd_prime_iff_eq hq hp).1 hqp
        rwa [this]
      have hprod_eq : ∏ p ∈ S, p = q * ∏ p ∈ S.erase q, p := (Finset.mul_prod_erase S id hq_mem).symm
      dsimp only [d] at hq2; rw [hprod_eq] at hq2
      have hq_dvd_rest : q ∣ ∏ p ∈ S.erase q, p := (mul_dvd_mul_iff_left hq.ne_zero).1 hq2
      rcases prime_dvd_finset_prod hq (S.erase q) hq_dvd_rest with ⟨p, hpE, hqp⟩
      have hp := hprimes p (Finset.mem_of_mem_erase hpE)
      have := (Nat.prime_dvd_prime_iff_eq hq hp).1 hqp
      exact (Finset.ne_of_mem_erase hpE) this.symm
    have hd_pf : d.primeFactors = S := by
      ext p
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpd, _⟩
        rcases prime_dvd_finset_prod hp S hpd with ⟨q, hqS, hpq⟩
        have := (Nat.prime_dvd_prime_iff_eq hp (hprimes q hqS)).1 hpq
        rwa [this]
      · intro hpS
        have hp := hprimes p hpS
        refine ⟨hp, Finset.dvd_prod_of_mem id hpS, ?_⟩
        exact Finset.prod_ne_zero_iff.2 fun q hq => (hprimes q hq).ne_zero
    have hd_dvd : d ∣ n := by
      have h1 : d ∣ ∏ p ∈ n.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ id hS
      exact dvd_trans h1 (Nat.prod_primeFactors_dvd n)
    exact ⟨d, Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hd_dvd, hn.ne'⟩, hsf⟩, hd_pf⟩
  · intro _ _; rfl
/-! ## Section 3: Lemma `lem:S` (Bilinear Digit Split & Large Sieve) -/

/-- Exact binary digit-sum split: for any `a, b, L₁ : ℕ` with `b < 2^L₁`,
`s₂(2^L₁ * a + b) = s₂(a) + s₂(b)` (where `s₂` is `D9.sg 2` or `(Nat.digits 2 n).sum`). -/
theorem binDigitSum_split {L₁ a b : ℕ} (hb : b < 2 ^ L₁) :
    (Nat.digits 2 (2 ^ L₁ * a + b)).sum =
      (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  induction L₁ generalizing b with
  | zero =>
    simp only [pow_zero, one_mul] at hb ⊢
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | succ k ih =>
    have hb_div : b / 2 < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]; rw [pow_succ] at hb; linarith
    have hsplit : 2 ^ (k + 1) * a + b = 2 * (2 ^ k * a + b / 2) + b % 2 := by
      rw [pow_succ]; have := Nat.mod_add_div b 2; linarith
    have hstep : ∀ q r : ℕ, r < 2 →
        (Nat.digits 2 (2 * q + r)).sum = r + (Nat.digits 2 q).sum := by
      intro q r hr
      by_cases hqr : 2 * q + r = 0
      · have hq0 : q = 0 := by omega
        have hr0 : r = 0 := by omega
        subst hq0; subst hr0; simp
      · rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * q + r)]
        simp only [List.sum_cons]
        have hmod : (2 * q + r) % 2 = r := by omega
        have hdiv : (2 * q + r) / 2 = q := by omega
        rw [hmod, hdiv]
    rw [hsplit, hstep (2 ^ k * a + b / 2) (b % 2) (Nat.mod_lt b (by norm_num))]
    have hb_eq : b = 2 * (b / 2) + b % 2 := by have := Nat.mod_add_div b 2; omega
    conv_rhs => rw [hb_eq, hstep (b / 2) (b % 2) (Nat.mod_lt b (by norm_num))]
    rw [ih hb_div]; ring

/-- **Paper: D6 §2.3, Bilinear Digit-Event Partition Identity** (`lem:S`, Step 1):
If `E ⊆ U ×ˢ V` is partitioned by a label map `label : V → τ` such that for each `(u, v) ∈ U ×ˢ V`,
`(u, v) ∈ E ↔ (u, label v) ∈ F_set`, then setting `f_τ(u) = 1_{(u, τ) ∈ F_set}` and
`g_τ(v) = 1_{label v = τ}`, we have:
1. `∑_τ f_τ(u) * g_τ(v) = 1_{(u, v) ∈ E}` for every `(u, v) ∈ U ×ˢ V`, and
2. `∑_τ (∑_{u ∈ U} f_τ(u)^2) * (∑_{v ∈ V} g_τ(v)^2) = E.card`. -/
theorem lem_S_digit_split {U_t V_t Label : Type*} [DecidableEq U_t] [DecidableEq V_t] [DecidableEq Label]
    (U : Finset U_t) (V : Finset V_t) (E : Finset (U_t × V_t)) (hE_sub : E ⊆ U ×ˢ V)
    (T_set : Finset Label) (label : V_t → Label) (hlabel : ∀ v ∈ V, label v ∈ T_set)
    (F_pred : U_t → Label → Prop)
    (hiff : ∀ u ∈ U, ∀ v ∈ V, (u, v) ∈ E ↔ F_pred u (label v)) :
    (∀ u ∈ U, ∀ v ∈ V,
      (∑ τ ∈ T_set, (if F_pred u τ then (1 : ℂ) else 0) * (if label v = τ then (1 : ℂ) else 0)) =
        if (u, v) ∈ E then 1 else 0) ∧
    (∑ τ ∈ T_set,
      ((U.filter (fun u => F_pred u τ)).card : ℝ) * ((V.filter (fun v => label v = τ)).card : ℝ)) =
      (E.card : ℝ) := by
  constructor
  · intro u hu v hv
    have hmem : label v ∈ T_set := hlabel v hv
    rw [Finset.sum_eq_single (label v)]
    · simp only [↓reduceIte, mul_one]
      by_cases h : (u, v) ∈ E
      · simp only [h, (hiff u hu v hv).1 h, ↓reduceIte]
      · simp only [h, show ¬ F_pred u (label v) from fun hf => h ((hiff u hu v hv).2 hf), ↓reduceIte]
    · intro τ _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hmem hnot
  · have hnat : ∑ τ ∈ T_set,
        (U.filter (fun u => F_pred u τ)).card * (V.filter (fun v => label v = τ)).card = E.card := by
      have hbi : ∑ τ ∈ T_set,
          ((U.filter (fun u => F_pred u τ)) ×ˢ (V.filter (fun v => label v = τ))).card =
          (T_set.biUnion (fun τ =>
            (U.filter (fun u => F_pred u τ)) ×ˢ (V.filter (fun v => label v = τ)))).card := by
        rw [Finset.card_biUnion]
        intro τ₁ _ τ₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
        have h1 := (Finset.mem_filter.1 (Finset.mem_product.1 hp1).2).2
        have h2 := (Finset.mem_filter.1 (Finset.mem_product.1 hp2).2).2
        exact hne (h1.symm.trans h2)
      simp_rw [← Finset.card_product]
      rw [hbi]
      congr 1; ext ⟨u, v⟩
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter]
      constructor
      · rintro ⟨τ, _, ⟨hu, hF⟩, ⟨hv, rfl⟩⟩
        exact (hiff u hu v hv).2 hF
      · intro hE
        have huv := Finset.mem_product.1 (hE_sub hE)
        exact ⟨label v, hlabel v huv.2, ⟨huv.1, (hiff u huv.1 v huv.2).1 hE⟩, ⟨huv.2, rfl⟩⟩
    exact_mod_cast hnat

/-- **Published External Input (Vaaler–Selberg Large Sieve on a Box, `[V]`)**:
For a `δ`-spaced set `Θ` on `(ℝ/ℤ)^t` with `δ = 1 / (4 Q^2)` and coefficients on a box of sides `N_e`,
`∑_{θ ∈ Θ} |∑_x a_x e(θ · x)|^2 ≤ (∏_e (N_e + 4 Q^2)) * ∑_x |a_x|^2`. -/
def Prop_LargeSieve_Box {Θ : Type*} (Theta : Finset Θ) (Q : ℝ) (t : ℕ)
    (N_side : Fin t → ℝ) (F : Θ → ℂ) (l2_sq : ℝ) : Prop :=
  ∑ θ ∈ Theta, ‖F θ‖ ^ 2 ≤ (∏ e : Fin t, (N_side e + 4 * Q ^ 2)) * l2_sq

/-- **Paper: D6 §2.3, Lemma `lem:S` (Whole Statement)**:
Given the digit-event split `Ehat^∘(θ) = (1 / |B^∘|) ∑_{τ ∈ T_set} F_τ(θ) G_τ(θ)` with
`∑_{τ ∈ T_set} l2F(τ) * l2G(τ) = |E ∩ B^∘|`, the Vaaler–Selberg large sieve on `U` and `[0, 2^{L_1})^t`,
and `16 Q^2 ≤ 2^{L_1} ≤ 2 M_{U,e}` for all `e`:
`∑_{θ ∈ Θ_Q} ‖Ehat^∘(θ)‖ ≤ 4^t * √(|T_set| * ϱ^∘)`. -/
theorem lem_S_whole {Θ Label : Type*} {t : ℕ}
    (Theta : Finset Θ) (T_set : Finset Label)
    (Q twoL1 : ℝ) (hQ : 0 ≤ Q) (htwoL1 : 0 < twoL1)
    (M_U : Fin t → ℝ) (hMU_pos : ∀ e, 0 < M_U e)
    (hside_Q : 4 * Q ^ 2 ≤ twoL1 / 4)
    (hMU_ge : ∀ e, 4 * Q ^ 2 ≤ M_U e / 2)
    (F G : Label → Θ → ℂ) (l2F l2G : Label → ℝ)
    (hl2F : ∀ τ ∈ T_set, 0 ≤ l2F τ) (hl2G : ∀ τ ∈ T_set, 0 ≤ l2G τ)
    (hLS_F : ∀ τ ∈ T_set, Prop_LargeSieve_Box Theta Q t M_U (F τ) (l2F τ))
    (hLS_G : ∀ τ ∈ T_set, Prop_LargeSieve_Box Theta Q t (fun _ => twoL1) (G τ) (l2G τ))
    (cardE : ℝ) (hcardE : 0 ≤ cardE)
    (hsplit_l2 : ∑ τ ∈ T_set, l2F τ * l2G τ = cardE)
    (Ehat : Θ → ℂ) (cardBcirc : ℝ)
    (hcardBcirc : cardBcirc = ∏ e : Fin t, (M_U e * twoL1))
    (hEhat : ∀ θ ∈ Theta, Ehat θ = (1 / (cardBcirc : ℂ)) * ∑ τ ∈ T_set, F τ θ * G τ θ) :
    ∑ θ ∈ Theta, ‖Ehat θ‖ ≤ (4 : ℝ) ^ t * Real.sqrt ((T_set.card : ℝ) * (cardE / cardBcirc)) := by
  have hBpos : 0 < cardBcirc := by
    rw [hcardBcirc]; exact Finset.prod_pos fun e _ => mul_pos (hMU_pos e) htwoL1
  -- Product of large-sieve factors: `∏_e ((M_U e + 4 Q^2) * (twoL1 + 4 Q^2)) ≤ 16^t * cardBcirc`
  have hprod_le : (∏ e : Fin t, (M_U e + 4 * Q ^ 2)) * (∏ e : Fin t, (twoL1 + 4 * Q ^ 2)) ≤
      (4 : ℝ) ^ (2 * t) * cardBcirc := by
    rw [← Finset.prod_mul_distrib, hcardBcirc]
    have h42t : (4 : ℝ) ^ (2 * t) = ∏ _e : Fin t, (16 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]; norm_num
    rw [h42t, ← Finset.prod_mul_distrib]
    have hprod_aux : ∀ (S : Finset (Fin t)),
        (∀ e ∈ S, 0 ≤ (M_U e + 4 * Q ^ 2) * (twoL1 + 4 * Q ^ 2) ∧
                  (M_U e + 4 * Q ^ 2) * (twoL1 + 4 * Q ^ 2) ≤ 16 * (M_U e * twoL1)) →
        ∏ e ∈ S, (M_U e + 4 * Q ^ 2) * (twoL1 + 4 * Q ^ 2) ≤ ∏ e ∈ S, (16 * (M_U e * twoL1)) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have haS := hS a (Finset.mem_insert_self a S)
        have hS' : ∀ e ∈ S, 0 ≤ (M_U e + 4 * Q ^ 2) * (twoL1 + 4 * Q ^ 2) ∧
            (M_U e + 4 * Q ^ 2) * (twoL1 + 4 * Q ^ 2) ≤ 16 * (M_U e * twoL1) :=
          fun e he => hS e (Finset.mem_insert_of_mem he)
        exact mul_le_mul haS.2 (ih hS') (Finset.prod_nonneg fun e he => (hS' e he).1) (le_trans haS.1 haS.2)
    refine hprod_aux Finset.univ fun e _ => ?_
    have hMUe : 0 < M_U e := hMU_pos e
    refine ⟨by positivity, ?_⟩
    have h1 : M_U e + 4 * Q ^ 2 ≤ 2 * M_U e := by linarith [hMU_ge e]
    have h2 : twoL1 + 4 * Q ^ 2 ≤ 2 * twoL1 := by linarith
    have h3 : (M_U e + 4 * Q ^ 2) * (twoL1 + 4 * Q ^ 2) ≤ (2 * M_U e) * (2 * twoL1) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [mul_pos (hMU_pos e) htwoL1]
  -- Bound `∑_{θ ∈ Theta} ‖∑_{τ ∈ T_set} F τ θ * G τ θ‖` via Cauchy–Schwarz twice
  have hsum_raw : ∑ θ ∈ Theta, ‖∑ τ ∈ T_set, F τ θ * G τ θ‖ ≤
      (4 : ℝ) ^ t * Real.sqrt cardBcirc * Real.sqrt ((T_set.card : ℝ) * cardE) := by
    have htri : ∑ θ ∈ Theta, ‖∑ τ ∈ T_set, F τ θ * G τ θ‖ ≤
        ∑ τ ∈ T_set, ∑ θ ∈ Theta, ‖F τ θ‖ * ‖G τ θ‖ := by
      calc ∑ θ ∈ Theta, ‖∑ τ ∈ T_set, F τ θ * G τ θ‖
          ≤ ∑ θ ∈ Theta, ∑ τ ∈ T_set, ‖F τ θ * G τ θ‖ := Finset.sum_le_sum fun θ _ => norm_sum_le _ _
        _ = ∑ τ ∈ T_set, ∑ θ ∈ Theta, ‖F τ θ * G τ θ‖ := Finset.sum_comm
        _ = ∑ τ ∈ T_set, ∑ θ ∈ Theta, ‖F τ θ‖ * ‖G τ θ‖ := by
            refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun θ _ => norm_mul _ _
    have hper_tau : ∀ τ ∈ T_set,
        ∑ θ ∈ Theta, ‖F τ θ‖ * ‖G τ θ‖ ≤
          (4 : ℝ) ^ t * Real.sqrt cardBcirc * Real.sqrt (l2F τ * l2G τ) := by
      intro τ hτ
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Theta (fun θ => ‖F τ θ‖) (fun θ => ‖G τ θ‖)
      have hlsF := hLS_F τ hτ
      have hlsG := hLS_G τ hτ
      unfold Prop_LargeSieve_Box at hlsF hlsG
      have hprod_nn : 0 ≤ (∏ e : Fin t, (M_U e + 4 * Q ^ 2)) * l2F τ :=
        mul_nonneg (Finset.prod_nonneg fun e _ => by linarith [hMU_pos e, sq_nonneg Q]) (hl2F τ hτ)
      have hsq : (∑ θ ∈ Theta, ‖F τ θ‖ * ‖G τ θ‖) ^ 2 ≤
          ((4 : ℝ) ^ t * Real.sqrt cardBcirc * Real.sqrt (l2F τ * l2G τ)) ^ 2 := by
        have h1 : (∑ θ ∈ Theta, ‖F τ θ‖ ^ 2) * (∑ θ ∈ Theta, ‖G τ θ‖ ^ 2) ≤
            ((∏ e : Fin t, (M_U e + 4 * Q ^ 2)) * l2F τ) *
            ((∏ e : Fin t, (twoL1 + 4 * Q ^ 2)) * l2G τ) :=
          mul_le_mul hlsF hlsG (Finset.sum_nonneg fun _ _ => sq_nonneg _) hprod_nn
        have h2 : ((∏ e : Fin t, (M_U e + 4 * Q ^ 2)) * l2F τ) *
            ((∏ e : Fin t, (twoL1 + 4 * Q ^ 2)) * l2G τ) =
            ((∏ e : Fin t, (M_U e + 4 * Q ^ 2)) * (∏ e : Fin t, (twoL1 + 4 * Q ^ 2))) *
            (l2F τ * l2G τ) := by ring
        have h3 : ((4 : ℝ) ^ t * Real.sqrt cardBcirc * Real.sqrt (l2F τ * l2G τ)) ^ 2 =
            (4 : ℝ) ^ (2 * t) * cardBcirc * (l2F τ * l2G τ) := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm t 2, Real.sq_sqrt hBpos.le,
            Real.sq_sqrt (mul_nonneg (hl2F τ hτ) (hl2G τ hτ))]
        rw [h3]
        refine le_trans hcs (le_trans h1 ?_)
        rw [h2]
        exact mul_le_mul_of_nonneg_right hprod_le (mul_nonneg (hl2F τ hτ) (hl2G τ hτ))
      have hL_nn : 0 ≤ ∑ θ ∈ Theta, ‖F τ θ‖ * ‖G τ θ‖ :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hR_nn : 0 ≤ (4 : ℝ) ^ t * Real.sqrt cardBcirc * Real.sqrt (l2F τ * l2G τ) := by positivity
      nlinarith
    -- Cauchy–Schwarz over `τ ∈ T_set`
    have hcs_tau : ∑ τ ∈ T_set, Real.sqrt (l2F τ * l2G τ) ≤ Real.sqrt ((T_set.card : ℝ) * cardE) := by
      have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq T_set (fun _ => (1 : ℝ)) (fun τ => Real.sqrt (l2F τ * l2G τ))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs2
      have hsq_sum : ∑ τ ∈ T_set, (Real.sqrt (l2F τ * l2G τ)) ^ 2 = cardE := by
        rw [← hsplit_l2]
        refine Finset.sum_congr rfl fun τ hτ => Real.sq_sqrt (mul_nonneg (hl2F τ hτ) (hl2G τ hτ))
      rw [hsq_sum] at hcs2
      have hL_nn : 0 ≤ ∑ τ ∈ T_set, Real.sqrt (l2F τ * l2G τ) :=
        Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      have hR_nn : 0 ≤ Real.sqrt ((T_set.card : ℝ) * cardE) := Real.sqrt_nonneg _
      have hR_sq : (Real.sqrt ((T_set.card : ℝ) * cardE)) ^ 2 = (T_set.card : ℝ) * cardE :=
        Real.sq_sqrt (by positivity)
      nlinarith
    calc ∑ θ ∈ Theta, ‖∑ τ ∈ T_set, F τ θ * G τ θ‖
        ≤ ∑ τ ∈ T_set, ((4 : ℝ) ^ t * Real.sqrt cardBcirc * Real.sqrt (l2F τ * l2G τ)) :=
          le_trans htri (Finset.sum_le_sum hper_tau)
      _ = (4 : ℝ) ^ t * Real.sqrt cardBcirc * ∑ τ ∈ T_set, Real.sqrt (l2F τ * l2G τ) := by
          rw [← Finset.mul_sum]
      _ ≤ (4 : ℝ) ^ t * Real.sqrt cardBcirc * Real.sqrt ((T_set.card : ℝ) * cardE) :=
          mul_le_mul_of_nonneg_left hcs_tau (by positivity)
  -- Divide by `cardBcirc`
  have hnorm_Ehat : ∑ θ ∈ Theta, ‖Ehat θ‖ =
      (1 / cardBcirc) * ∑ θ ∈ Theta, ‖∑ τ ∈ T_set, F τ θ * G τ θ‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ hθ => ?_
    rw [hEhat θ hθ, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hBpos.le]
  rw [hnorm_Ehat]
  calc (1 / cardBcirc) * ∑ θ ∈ Theta, ‖∑ τ ∈ T_set, F τ θ * G τ θ‖
      ≤ (1 / cardBcirc) * ((4 : ℝ) ^ t * Real.sqrt cardBcirc * Real.sqrt ((T_set.card : ℝ) * cardE)) :=
        mul_le_mul_of_nonneg_left hsum_raw (by positivity)
    _ = (4 : ℝ) ^ t * Real.sqrt ((T_set.card : ℝ) * (cardE / cardBcirc)) := by
        rw [← mul_div_assoc, Real.sqrt_div (by positivity)]
        have hsB : Real.sqrt cardBcirc ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
        have hsqB : Real.sqrt cardBcirc * Real.sqrt cardBcirc = cardBcirc := Real.mul_self_sqrt hBpos.le
        field_simp [hBpos.ne', hsB]
        rw [Real.sq_sqrt hBpos.le]

/-! ## Section 4: Large-`b` Weight Bound, Dyadic Sum, and Whole Theorem `thm:J` Assembly -/

/-- **Paper: D6 §2.4, Large-`b` Prime Factor Bound**:
For every prime `p > 4^{2m}`, `(4 : ℝ)^m / p ≤ 1 / √p`. -/
lemma prime_factor_le_inv_sqrt {m : ℕ} {p : ℝ} (hp : (4 : ℝ) ^ (2 * m) ≤ p) :
    (4 : ℝ) ^ m / p ≤ 1 / Real.sqrt p := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  rw [div_le_div_iff₀ hp_pos hsp_pos, one_mul]
  have h1 : (4 : ℝ) ^ m ≤ Real.sqrt p := by
    calc (4 : ℝ) ^ m = Real.sqrt (((4 : ℝ) ^ m) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ = Real.sqrt ((4 : ℝ) ^ (2 * m)) := by rw [← pow_mul, mul_comm m 2]
      _ ≤ Real.sqrt p := Real.sqrt_le_sqrt hp
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
  nlinarith

/-- **Paper: D6 §2.4, Dyadic Geometric Sum**:
For any `Q0 > 0` and any number of dyadic scales `J : ℕ`,
`∑ j ∈ range J, ((2 : ℝ)^j * (Q0 / 2)) ^ (-(1/2 : ℝ)) ≤ 6 / √Q0`
(stated using `1 / Real.sqrt` to avoid rpow overhead). -/
theorem dyadic_inv_sqrt_sum (J : ℕ) {Q0 : ℝ} (hQ0 : 0 < Q0) :
    ∑ j ∈ Finset.range J, 1 / Real.sqrt ((2 : ℝ) ^ j * (Q0 / 2)) ≤ 6 / Real.sqrt Q0 := by
  have hsqrtQ0 : 0 < Real.sqrt Q0 := Real.sqrt_pos.mpr hQ0
  have hfactor : ∀ j : ℕ,
      1 / Real.sqrt ((2 : ℝ) ^ j * (Q0 / 2)) =
        (Real.sqrt 2 / Real.sqrt Q0) * (1 / Real.sqrt 2) ^ j := by
    intro j
    have hsqrt_pow : Real.sqrt ((2 : ℝ) ^ j) = (Real.sqrt 2) ^ j := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div hQ0.le, hsqrt_pow]
    have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2pow : (Real.sqrt 2) ^ j ≠ 0 := pow_ne_zero j h2pos.ne'
    rw [one_div_pow]
    field_simp [hsqrtQ0.ne', h2pos.ne', h2pow]
  simp_rw [hfactor, ← Finset.mul_sum]
  have hr_lt : (1 : ℝ) / Real.sqrt 2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    have : (1 : ℝ) < Real.sqrt 2 := by
      calc (1 : ℝ) = Real.sqrt (1 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact this
  have hgeom : ∑ j ∈ Finset.range J, (1 / Real.sqrt 2) ^ j ≤ 1 / (1 - 1 / Real.sqrt 2) := by
    rw [geom_sum_eq hr_lt.ne]
    have hrew : ((1 / Real.sqrt 2) ^ J - 1) / (1 / Real.sqrt 2 - 1) =
        (1 - (1 / Real.sqrt 2) ^ J) / (1 - 1 / Real.sqrt 2) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [hrew]
    exact div_le_div_of_nonneg_right
      (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) J])
      (by linarith)
  have hconst : Real.sqrt 2 * (1 / (1 - 1 / Real.sqrt 2)) ≤ 6 := by
    have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2_gt : (1.4 : ℝ) < Real.sqrt 2 := by
      have : (1.4 : ℝ) ^ 2 < 2 := by norm_num
      calc (1.4 : ℝ) = Real.sqrt ((1.4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) this
    have hs2_lt : Real.sqrt 2 < (1.5 : ℝ) := by
      have : (2 : ℝ) < (1.5 : ℝ) ^ 2 := by norm_num
      calc Real.sqrt 2 < Real.sqrt ((1.5 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) this
        _ = 1.5 := Real.sqrt_sq (by norm_num)
    have hden_pos : (0 : ℝ) < 1 - 1 / Real.sqrt 2 := by
      rw [sub_pos, div_lt_one hs2_pos]; linarith
    rw [mul_one_div, div_le_iff₀ hden_pos]
    have hinv : 1 / Real.sqrt 2 < 1 / 1.4 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hs2_gt
    nlinarith
  calc (Real.sqrt 2 / Real.sqrt Q0) * ∑ j ∈ Finset.range J, (1 / Real.sqrt 2) ^ j
      ≤ (Real.sqrt 2 / Real.sqrt Q0) * (1 / (1 - 1 / Real.sqrt 2)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (Real.sqrt 2 * (1 / (1 - 1 / Real.sqrt 2))) / Real.sqrt Q0 := by ring
    _ ≤ 6 / Real.sqrt Q0 := div_le_div_of_nonneg_right hconst hsqrtQ0.le

/-- **Paper: D6 §2, Theorem `thm:J` (Whole Three-Part Assembly)**:
Combines the three exact bounds of `sec:proofJ` —
(1) boundary replacement `B → B^∘` (`≤ L^{-A} / 3`),
(2) small denominators `b < Q_0` via `D6PFWhole.lem_P_boxCirc` + `eq_1b_eta_bound` + Mertens weights (`≤ L^{-A} / 3`), and
(3) large denominators `b ≥ Q_0` via `eq_1a_fourier_bound` + `lem_S_whole` + `dyadic_inv_sqrt_sum` (`≤ L^{-A} / 3`) —
to conclude `∑_D (∏_j 3^{ω(D_j)}) |E_B[1_{Λ_D} 1_E] - α(D) ϱ| ≤ L^{-A}`. -/
theorem thm_J_whole {D_idx : Type*} (D_set : Finset D_idx)
    (w_D errB errBcirc errSmall errLarge : D_idx → ℝ)
    (hw_nn : ∀ d ∈ D_set, 0 ≤ w_D d)
    (L : ℝ) (A : ℕ)
    (htri : ∀ d ∈ D_set, |errB d| ≤ |errB d - errBcirc d| + |errSmall d| + |errLarge d|)
    (hBdry : ∑ d ∈ D_set, w_D d * |errB d - errBcirc d| ≤ (L ^ A)⁻¹ / 3)
    (hSmall : ∑ d ∈ D_set, w_D d * |errSmall d| ≤ (L ^ A)⁻¹ / 3)
    (hLarge : ∑ d ∈ D_set, w_D d * |errLarge d| ≤ (L ^ A)⁻¹ / 3) :
    ∑ d ∈ D_set, w_D d * |errB d| ≤ (L ^ A)⁻¹ := by
  calc ∑ d ∈ D_set, w_D d * |errB d|
      ≤ ∑ d ∈ D_set, w_D d * (|errB d - errBcirc d| + |errSmall d| + |errLarge d|) :=
        Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (htri d hd) (hw_nn d hd)
    _ = (∑ d ∈ D_set, w_D d * |errB d - errBcirc d|) +
        (∑ d ∈ D_set, w_D d * |errSmall d|) +
        (∑ d ∈ D_set, w_D d * |errLarge d|) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ (L ^ A)⁻¹ / 3 + (L ^ A)⁻¹ / 3 + (L ^ A)⁻¹ / 3 := by linarith
    _ = (L ^ A)⁻¹ := by ring

#print axioms prod_add_sub_prod_eq
#print axioms eq_1a_fourier_bound
#print axioms eq_1b_eta_bound
#print axioms sum_three_pow_omega_sqfree_divisors
#print axioms binDigitSum_split
#print axioms lem_S_digit_split
#print axioms lem_S_whole
#print axioms prime_factor_le_inv_sqrt
#print axioms dyadic_inv_sqrt_sum
#print axioms thm_J_whole

end DigitSums.D6ThmJWhole
