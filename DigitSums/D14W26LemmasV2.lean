/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L051 Part 1 (Paper D14 `sarnak_numeration_and_cantor_divisors.tex`,
Section `sec:mr_powersaving` / W26):
- `mrBalanced` (`def:mr_balanced`) and `mr_balanced_divisibility` (`eq:mr_divisibility`: `B₂ ∣ B₁`).
- `lem_mr_prelim_a` and `lem_mr_prelim_b` (`lem:mr_prelim`: smooth-part Rankin tail and
  mixed-radix carry truncation).
- `lem_mr_u2` (`lem:mr_u2`: mixed-radix cyclic `U^2(ℤ/Bℤ)` uniformity and Fourier `L^∞` bound
  via greedy 5-digit window extraction and carry-conditioned block transfer).
- `lem_mr_halfscale` (`lem:mr_halfscale`: asymmetric half-scale `U^2`-decoupling bound).
-/
import Mathlib
import DigitSums.D14MixedRadix
import DigitSums.D14TwoMultU2

set_option autoImplicit false

namespace DigitSums.D14W26Lemmas

open Finset Complex Real
open DigitSums.D14MixedRadix
open DigitSums.D14TwoMultU2

/-! ## 1. Balanced Mixed-Radix Profiles (`def:mr_balanced`) and Divisibility (`eq:mr_divisibility`) -/

/-- Maximum prime exponent `E_max = ⌊log₂ M_max⌋`. -/
def mrEmax (M_max : ℕ) : ℕ := Nat.log 2 M_max

lemma mrEmax_pos {M_max : ℕ} (hM : 2 ≤ M_max) : 0 < mrEmax M_max :=
  Nat.log_pos (by omega) hM

/-- Block increment `Δ(K) = ⌊δ₁ K / E_max⌋` where `E_max = ⌊log₂ M_max⌋`. -/
noncomputable def mrDelta (δ₁ : ℝ) (M_max K : ℕ) : ℕ :=
  ⌊δ₁ * (K : ℝ) / (mrEmax M_max : ℝ)⌋₊

/-- **Paper: D14 §7, Definition `def:mr_balanced` (`(δ₁, δ₂, Δ₀, J₀)`-balanced mixed-radix pair)**:
Using the 1-indexed convention `m (j + 1)` of `DigitSums.D14MixedRadix` (so `m (j + 1)` corresponds
to `m_j` in D14 §7). -/
structure mrBalanced (m : ℕ → ℕ) (M_max : ℕ) (γ δ₁ δ₂ Δ₀ : ℝ) (J₀ : ℕ) : Prop where
  hM : 2 ≤ M_max
  hbound : ∀ j, 2 ≤ m (j + 1) ∧ m (j + 1) ≤ M_max
  hδ₁ : 0 < δ₁ ∧ δ₁ ≤ 1
  hδ₂ : 0 < δ₂ ∧ δ₂ ≤ 1
  hΔ₀ : 0 < Δ₀ ∧ Δ₀ ≤ 1 / 2
  hJ₀ : 1 ≤ J₀
  hH1 : ∀ J ≥ J₀, ∀ p : ℕ, p.Prime → (∃ j, p ∣ m (j + 1)) →
    δ₁ * (J : ℝ) ≤ (((range J).filter (fun j => p ∣ m (j + 1))).card : ℝ)
  hH2 : ∀ K ≥ J₀,
    let Δ := mrDelta δ₁ M_max K
    δ₂ * (Δ : ℝ) ≤
      (((range Δ).filter (fun r => Δ₀ ≤ distInt (((m (K + r + 1) : ℝ) - 1) * γ))).card : ℝ)

lemma mrBalanced.hm_ge_two {m : ℕ → ℕ} {M_max : ℕ} {γ δ₁ δ₂ Δ₀ : ℝ} {J₀ : ℕ}
    (hb : mrBalanced m M_max γ δ₁ δ₂ Δ₀ J₀) : ∀ j, 2 ≤ m (j + 1) :=
  fun j => (hb.hbound j).1

lemma mrQ_factorization_eq_sum {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m (j + 1)) (K p : ℕ) :
    (mrQ m K).factorization p = ∑ j ∈ range K, (m (j + 1)).factorization p := by
  induction K with
  | zero => simp [mrQ]
  | succ K ih =>
    rw [mrQ, Nat.factorization_mul (mrQ_pos hm K).ne' (by have := hm K; omega),
      Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_range_succ]

lemma factorization_le_log2 {n M_max p : ℕ} (hn_pos : 0 < n) (hn_le : n ≤ M_max) (hp : p.Prime) :
    n.factorization p ≤ Nat.log 2 M_max := by
  have hpow_dvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
  have hpow_le : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd hn_pos hpow_dvd
  have h2_le : 2 ^ (n.factorization p) ≤ M_max :=
    le_trans (Nat.pow_le_pow_left hp.two_le _) (le_trans hpow_le hn_le)
  exact Nat.le_log_of_pow_le (by omega) h2_le

lemma mrQ_prime_dvd_exists {m : ℕ → ℕ} {K p : ℕ} (hp : p.Prime) (hdvd : p ∣ mrQ m K) :
    ∃ j < K, p ∣ m (j + 1) := by
  induction K with
  | zero =>
    rw [mrQ] at hdvd
    exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by have := hp.two_le; omega)
  | succ K ih =>
    rw [mrQ] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · obtain ⟨j, hj, hdiv⟩ := ih h1
      exact ⟨j, Nat.lt_succ_of_lt hj, hdiv⟩
    · exact ⟨K, Nat.lt_succ_self K, h2⟩

/-- **Paper: D14 §7, Equation `eq:mr_divisibility` (`B₂ ∣ B₁`)**:
For a `(δ₁, δ₂, Δ₀, J₀)`-balanced pair and any `K₁ ≥ J₀`, setting `Δ = mrDelta δ₁ M_max K₁`,
`B₁ = mrQ m K₁`, and `B₂ = mrQ (mrShift m K₁) Δ`, we have `B₂ ∣ B₁`. -/
private theorem mr_balanced_divisibility_1 {m : ℕ → ℕ} {M_max : ℕ} {γ δ₁ δ₂ Δ₀ : ℝ} {J₀ : ℕ}
    (hb : mrBalanced m M_max γ δ₁ δ₂ Δ₀ J₀) {K₁ : ℕ} (hK₁ : J₀ ≤ K₁) :
    mrQ (mrShift m K₁) (mrDelta δ₁ M_max K₁) ∣ mrQ m K₁ := by
  set Δ := mrDelta δ₁ M_max K₁
  set B₁ := mrQ m K₁
  set B₂ := mrQ (mrShift m K₁) Δ
  have hm : ∀ j, 2 ≤ m (j + 1) := hb.hm_ge_two
  have hm' : ∀ j, 2 ≤ mrShift m K₁ (j + 1) := fun j => hm (K₁ + j)
  have hB₁_ne : B₁ ≠ 0 := (mrQ_pos hm K₁).ne'
  have hB₂_ne : B₂ ≠ 0 := (mrQ_pos hm' Δ).ne'
  rw [← Nat.factorization_le_iff_dvd hB₂_ne hB₁_ne]
  intro p
  by_cases hp : p.Prime
  · by_cases hex : ∃ j, p ∣ m (j + 1)
    · have hE_pos : 0 < Nat.log 2 M_max := Nat.log_pos (by omega) hb.hM
      have hB₂_ub : B₂.factorization p ≤ Δ * Nat.log 2 M_max := by
        rw [mrQ_factorization_eq_sum hm' Δ p]
        calc ∑ r ∈ range Δ, (mrShift m K₁ (r + 1)).factorization p
            ≤ ∑ _r ∈ range Δ, Nat.log 2 M_max := by
              refine Finset.sum_le_sum fun r _ => ?_
              have hb' := hb.hbound (K₁ + r)
              exact factorization_le_log2 (by dsimp [mrShift]; rw [← add_assoc]; have := hb'.1; omega) (by dsimp [mrShift]; rw [← add_assoc]; exact hb'.2) hp
          _ = Δ * Nat.log 2 M_max := by simp
      have hB₁_lb : ((range K₁).filter (fun j => p ∣ m (j + 1))).card ≤ B₁.factorization p := by
        rw [mrQ_factorization_eq_sum hm K₁ p]
        calc ((range K₁).filter (fun j => p ∣ m (j + 1))).card
            = ∑ _j ∈ (range K₁).filter (fun j => p ∣ m (j + 1)), 1 := by simp
          _ ≤ ∑ j ∈ (range K₁).filter (fun j => p ∣ m (j + 1)), (m (j + 1)).factorization p := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [mem_filter] at hj
              have hm_ne : m (j + 1) ≠ 0 := by have := hm j; omega
              exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
                (Nat.mem_primeFactors.mpr ⟨hp, hj.2, hm_ne⟩))
          _ ≤ ∑ j ∈ range K₁, (m (j + 1)).factorization p :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hΔ_real : (Δ : ℝ) * (Nat.log 2 M_max : ℝ) ≤ δ₁ * (K₁ : ℝ) := by
        have hE_r : (0 : ℝ) < (Nat.log 2 M_max : ℝ) := Nat.cast_pos.mpr hE_pos
        have h1 : (Δ : ℝ) ≤ δ₁ * (K₁ : ℝ) / (Nat.log 2 M_max : ℝ) :=
          Nat.floor_le (by have := hb.hδ₁.1; positivity)
        exact (le_div_iff₀ hE_r).mp h1
      have hH1 := hb.hH1 K₁ hK₁ p hp hex
      have hle_R : (B₂.factorization p : ℝ) ≤ (B₁.factorization p : ℝ) := by
        calc (B₂.factorization p : ℝ)
            ≤ (Δ : ℝ) * (Nat.log 2 M_max : ℝ) := by exact_mod_cast hB₂_ub
          _ ≤ δ₁ * (K₁ : ℝ) := hΔ_real
          _ ≤ (((range K₁).filter (fun j => p ∣ m (j + 1))).card : ℝ) := hH1
          _ ≤ (B₁.factorization p : ℝ) := by exact_mod_cast hB₁_lb
      exact_mod_cast hle_R
    · have hndvd : ¬(p ∣ B₂) := by
        intro hdvd
        obtain ⟨r, _, hdiv⟩ := mrQ_prime_dvd_exists hp hdvd
        exact hex ⟨K₁ + r, hdiv⟩
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime B₂ hp]
    exact Nat.zero_le _

/-! ## 2. Lemma `lem:mr_prelim`: Smooth-Part Rankin Tail & Mixed-Radix Carry Truncation -/

/-- Truncated mixed-radix exponential phase `Φ_K(x) = e(γ s_{m, K}(x mod q_K))`. -/
noncomputable def PhiK (m : ℕ → ℕ) (γ : ℝ) (K : ℕ) (x : ℕ) : ℂ :=
  ePhase (γ * (mrSum m (x % mrQ m K) : ℝ))

/-- Extracting a divisor `d' ∣ g` in `(Y, M_max * Y]` whenever `g > Y` is `M_max`-smooth. -/
private lemma exists_smooth_dvd_in_band {M_max : ℕ} {Y : ℝ} (hM : 2 ≤ M_max) (hY : 1 ≤ Y) :
    ∀ g : ℕ, 0 < g → (∀ p : ℕ, p.Prime → p ∣ g → p ≤ M_max) → Y < (g : ℝ) →
      ∃ d' : ℕ, d' ∣ g ∧ Y < (d' : ℝ) ∧ (d' : ℝ) ≤ (M_max : ℝ) * Y := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg_pos hsmooth hgY
    by_cases hle : (g : ℝ) ≤ (M_max : ℝ) * Y
    · exact ⟨g, dvd_refl g, hgY, hle⟩
    · push Not at hle
      have hg_ge2 : 2 ≤ g := by
        have h2Y : (2 : ℝ) ≤ (M_max : ℝ) * Y := by
          have : (2 : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hM
          nlinarith
        have : (2 : ℝ) < (g : ℝ) := lt_of_le_of_lt h2Y hle
        exact_mod_cast this.le
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : g ≠ 1)
      have hp_le : p ≤ M_max := hsmooth p hp hpdvd
      rcases hpdvd with ⟨g', hg'⟩
      have hg'_pos : 0 < g' := by
        by_contra h0; push Not at h0
        have : g' = 0 := by omega
        subst this; simp at hg'; omega
      have hg'_lt : g' < g := by
        have := hp.two_le
        calc g' = 1 * g' := (one_mul g').symm
          _ < p * g' := Nat.mul_lt_mul_of_pos_right (by omega) hg'_pos
          _ = g := hg'.symm
      have hg'_smooth : ∀ q : ℕ, q.Prime → q ∣ g' → q ≤ M_max := fun q hq hqd =>
        hsmooth q hq (dvd_trans hqd ⟨p, by rw [hg', mul_comm]⟩)
      have hg'_gt : Y < (g' : ℝ) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
        have hp_leR : (p : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hp_le
        have hg_eqR : (g : ℝ) = (p : ℝ) * (g' : ℝ) := by exact_mod_cast hg'
        nlinarith
      obtain ⟨d', hd'dvd, hd'lo, hd'hi⟩ := ih g' hg'_lt hg'_pos hg'_smooth hg'_gt
      exact ⟨d', dvd_trans hd'dvd ⟨p, by rw [hg', mul_comm]⟩, hd'lo, hd'hi⟩

/-- Euler product upper bound for `∑_{d ∈ M.divisors} d^{-1/2}` when `M` is `M_max`-smooth. -/
private lemma sum_divisors_rpow_neg_half_le {M_max M : ℕ} (hM_pos : 0 < M)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ M_max) :
    ∑ d ∈ M.divisors, (d : ℝ) ^ (-(1 : ℝ) / 2) ≤
      ∏ p ∈ (range (M_max + 1)).filter Nat.Prime, (1 - (p : ℝ) ^ (-(1 : ℝ) / 2))⁻¹ := by
  have haux : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n → p ∈ S) →
        ∑ d ∈ n.divisors, (d : ℝ) ^ (-(1 : ℝ) / 2) ≤
          ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 : ℝ) / 2))⁻¹ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ n hn_pos hn_sub
      have hn1 : n = 1 := by
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        exact Finset.notMem_empty p (hn_sub p hp hpd)
      subst hn1; simp
    | @insert p S hpS ih =>
      intro hprime n hn_pos hn_sub
      have hp : p.Prime := hprime p (mem_insert_self p S)
      have hS_prime : ∀ q ∈ S, q.Prime := fun q hq => hprime q (mem_insert_of_mem hq)
      set e := n.factorization p
      set m := n / p ^ e
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      have hn_eq : n = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
      have hm_pos : 0 < m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
        rw [hm0, mul_zero] at hn_eq; omega
      have hp_ndvd_m : ¬(p ∣ m) := by
        intro hpm
        have hpe1 : p ^ (e + 1) ∣ n := by
          rcases hpm with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          rw [hn_eq, hk, pow_succ]; ring
        have hle := (hp.pow_dvd_iff_le_factorization hn_pos.ne').mp hpe1
        omega
      have hcop : Nat.Coprime (p ^ e) m :=
        Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr hp_ndvd_m)
      have hm_sub : ∀ q : ℕ, q.Prime → q ∣ m → q ∈ S := by
        intro q hq hqm
        have hqn : q ∣ n := dvd_trans hqm ⟨p ^ e, by rw [hn_eq, mul_comm]⟩
        have hmem := hn_sub q hq hqn
        rcases mem_insert.mp hmem with rfl | hqS
        · exact absurd hqm hp_ndvd_m
        · exact hqS
      have hdiv_sum : ∑ d ∈ n.divisors, (d : ℝ) ^ (-(1 : ℝ) / 2) =
          (∑ a ∈ (p ^ e).divisors, (a : ℝ) ^ (-(1 : ℝ) / 2)) *
          (∑ b ∈ m.divisors, (b : ℝ) ^ (-(1 : ℝ) / 2)) := by
        rw [hn_eq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        symm
        refine Finset.sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_
        · intro ⟨a, b⟩ hab
          rw [mem_product] at hab
          exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hab.1)
            (Nat.dvd_of_mem_divisors hab.2), (Nat.mul_pos (pow_pos hp.pos e) hm_pos).ne'⟩
        · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
          rw [mem_product] at h1 h2
          have ha1 : a₁ ∣ p ^ e := Nat.dvd_of_mem_divisors h1.1
          have hb1 : b₁ ∣ m := Nat.dvd_of_mem_divisors h1.2
          have ha2 : a₂ ∣ p ^ e := Nat.dvd_of_mem_divisors h2.1
          have hb2 : b₂ ∣ m := Nat.dvd_of_mem_divisors h2.2
          have hcop12 : Nat.Coprime a₁ b₂ := hcop.coprime_dvd_left ha1 |>.coprime_dvd_right hb2
          have hcop21 : Nat.Coprime a₂ b₁ := hcop.coprime_dvd_left ha2 |>.coprime_dvd_right hb1
          have ha12 : a₁ ∣ a₂ := hcop12.dvd_of_dvd_mul_right ⟨b₁, by linarith⟩
          have ha21 : a₂ ∣ a₁ := hcop21.dvd_of_dvd_mul_right ⟨b₂, by linarith⟩
          have ha : a₁ = a₂ := Nat.dvd_antisymm ha12 ha21
          have ha_pos : 0 < a₁ := Nat.pos_of_mem_divisors h1.1
          have hb : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left ha_pos (by dsimp only at heq; rw [← ha] at heq; exact heq)
          exact Prod.ext ha hb
        · intro d hd
          rw [Nat.mem_divisors] at hd
          set a := Nat.gcd d (p ^ e)
          have ha_pos : 0 < a := Nat.gcd_pos_of_pos_right d (pow_pos hp.pos e)
          have ha_dvd_d : a ∣ d := Nat.gcd_dvd_left d (p ^ e)
          have ha_dvd_pe : a ∣ p ^ e := Nat.gcd_dvd_right d (p ^ e)
          set b := d / a
          have hab : a * b = d := Nat.mul_div_cancel' ha_dvd_d
          have hcop_ba : Nat.Coprime b (p ^ e / a) := by
            have := Nat.coprime_div_gcd_div_gcd ha_pos; simpa [a, b] using this
          have hb_dvd_m : b ∣ m := by
            have h1 : a * b ∣ a * ((p ^ e / a) * m) := by
              rw [← mul_assoc, Nat.mul_div_cancel' ha_dvd_pe, hab]; exact hd.1
            have h2 : b ∣ (p ^ e / a) * m := (Nat.mul_dvd_mul_iff_left ha_pos).mp h1
            exact hcop_ba.dvd_of_dvd_mul_left h2
          exact ⟨(a, b), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha_dvd_pe, (pow_pos hp.pos e).ne'⟩,
            Nat.mem_divisors.mpr ⟨hb_dvd_m, hm_pos.ne'⟩⟩, hab⟩
        · intro ⟨a, b⟩ _
          rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
      have hgeom : ∑ a ∈ (p ^ e).divisors, (a : ℝ) ^ (-(1 : ℝ) / 2) ≤
          (1 - (p : ℝ) ^ (-(1 : ℝ) / 2))⁻¹ := by
        rw [Nat.divisors_prime_pow hp, Finset.sum_map]
        set r : ℝ := (p : ℝ) ^ (-(1 : ℝ) / 2)
        have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hr_pos : 0 < r := Real.rpow_pos_of_pos (by linarith) _
        have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
        have hterm : ∀ k ∈ range (e + 1), (((p ^ k : ℕ) : ℝ)) ^ (-(1 : ℝ) / 2) = r ^ k := by
          intro k _
          rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (by linarith),
            mul_comm, Real.rpow_mul (by linarith), Real.rpow_natCast]
        have hsum_eq : ∑ k ∈ range (e + 1), (((Function.Embedding.mk (fun k => p ^ k)
            (Nat.pow_right_injective hp.two_le) k : ℕ) : ℝ)) ^ (-(1 : ℝ) / 2) =
            ∑ k ∈ range (e + 1), r ^ k :=
          Finset.sum_congr rfl fun k hk => hterm k hk
        rw [hsum_eq, geom_sum_eq hr_lt1.ne]
        have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt1
        have hrew : (r ^ (e + 1) - 1) / (r - 1) = (1 - r ^ (e + 1)) / (1 - r) := by
          have : r - 1 = -(1 - r) := by ring
          have : r ^ (e + 1) - 1 = -(1 - r ^ (e + 1)) := by ring
          rw [‹r ^ (e + 1) - 1 = _›, ‹r - 1 = _›, neg_div_neg_eq]
        rw [hrew, div_le_iff₀ h1mr, inv_mul_cancel₀ h1mr.ne']
        linarith [pow_nonneg hr_pos.le (e + 1)]
      rw [hdiv_sum, Finset.prod_insert hpS]
      have hm_ih := ih hS_prime m hm_pos hm_sub
      have hm_nonneg : 0 ≤ ∑ b ∈ m.divisors, (b : ℝ) ^ (-(1 : ℝ) / 2) :=
        Finset.sum_nonneg fun b _ => Real.rpow_nonneg (Nat.cast_nonneg b) _
      have hp_inv_nonneg : 0 ≤ (1 - (p : ℝ) ^ (-(1 : ℝ) / 2))⁻¹ := by
        have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hr_lt1 : (p : ℝ) ^ (-(1 : ℝ) / 2) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
        exact inv_nonneg.mpr (sub_nonneg.mpr hr_lt1.le)
      exact mul_le_mul hgeom hm_ih hm_nonneg hp_inv_nonneg
  refine haux ((range (M_max + 1)).filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2) M hM_pos ?_
  intro p hp hpd
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hsmooth p hp hpd)), hp⟩

/-- Counting multiples of `d ≥ 1` in `[a, a + N)`. -/
private lemma card_multiples_Ico_le (a N d : ℕ) (hd : 0 < d) :
    (((Finset.Ico a (a + N)).filter (fun n => d ∣ n)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) + 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hinj2 : ((Finset.Ico a (a + N)).filter (fun n => d ∣ n)).card ≤
      (Finset.Ico ((a + d - 1) / d) ((a + N + d - 1) / d)).card := by
    refine Finset.card_le_card_of_injOn (fun n => n / d) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, mem_filter, Finset.mem_Ico] at hn ⊢
      rcases hn.2 with ⟨k, rfl⟩
      have hk : d * k / d = k := Nat.mul_div_right k hd
      rw [hk]
      constructor
      · exact (Nat.div_le_iff_le_mul_add_pred hd).mpr (by have hcomm : k * d = d * k := mul_comm k d; omega)
      · have hle : k + 1 ≤ (a + N + d - 1) / d :=
          (Nat.le_div_iff_mul_le hd).mpr (by have h1 : (k + 1) * d = d * k + d := (by ring); omega)
        omega
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_coe, mem_filter] at hn₁ hn₂
      dsimp only at heq
      rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
  rw [Nat.card_Ico] at hinj2
  have hR : (((a + N + d - 1) / d - (a + d - 1) / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) + 1 := by
    have hmul : (d : ℝ) * (((a + N + d - 1) / d - (a + d - 1) / d : ℕ) : ℝ) ≤ (N : ℝ) + (d : ℝ) := by
      have hle_sub : (a + d - 1) / d ≤ (a + N + d - 1) / d := Nat.div_le_div_right (by omega)
      have h1 : d * ((a + N + d - 1) / d) ≤ a + N + d - 1 := Nat.mul_div_le _ _
      have h2 : a ≤ d * ((a + d - 1) / d) := by
        have hdm := Nat.div_add_mod (a + d - 1) d
        have hmod := Nat.mod_lt (a + d - 1) hd
        omega
      have hnat : d * ((a + N + d - 1) / d - (a + d - 1) / d) ≤ N + d := by
        rw [Nat.mul_sub]; omega
      exact_mod_cast hnat
    have hdiv := (le_div_iff₀ hd_pos).mpr (by linarith : (((a + N + d - 1) / d - (a + d - 1) / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) + (d : ℝ))
    calc (((a + N + d - 1) / d - (a + d - 1) / d : ℕ) : ℝ)
        ≤ ((N : ℝ) + (d : ℝ)) / (d : ℝ) := hdiv
      _ = (N : ℝ) / (d : ℝ) + 1 := by rw [add_div, div_self hd_pos.ne']
  exact le_trans (by exact_mod_cast hinj2) hR

/-- **Paper: D14 §7, Lemma `lem:mr_prelim` (Part (a): Smooth-part Rankin tail)**:
For `M_max ≥ 2`, `M ≥ 1` whose prime factors are all `≤ M_max`, `Y ≥ 1`, and interval `[a, a + N)`:
`#{x ∈ [a, a + N) | gcd(x, M) > Y} ≤ C_R * (N * Y^{-1/2} + M_max^{1/2} * Y^{1/2})`
where `C_R = ∏_{p ≤ M_max prime} (1 - p^{-1/2})⁻¹`. -/
private theorem lem_mr_prelim_a_nat {M_max M a N : ℕ} {Y : ℝ}
    (hM : 2 ≤ M_max) (hM_pos : 0 < M)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ M_max)
    (hY : 1 ≤ Y) :
    let C_R : ℝ := ∏ p ∈ (range (M_max + 1)).filter Nat.Prime, (1 - (p : ℝ) ^ (-(1 : ℝ) / 2))⁻¹
    (((Finset.Ico a (a + N)).filter (fun x => Y < (Nat.gcd x M : ℝ))).card : ℝ) ≤
      C_R * ((N : ℝ) * Y ^ (-(1 : ℝ) / 2) + (M_max : ℝ) ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)) := by
  intro C_R
  classical
  set S_bad := (Finset.Ico a (a + N)).filter (fun x => Y < (Nat.gcd x M : ℝ))
  set D_band : Finset ℕ := M.divisors.filter (fun d : ℕ => Y < (d : ℝ) ∧ (d : ℝ) ≤ (M_max : ℝ) * Y)
  have hcover : S_bad ⊆ D_band.biUnion (fun d => (Finset.Ico a (a + N)).filter (fun x => d ∣ x)) := by
    intro x hx
    rw [mem_filter] at hx
    have hg_pos : 0 < Nat.gcd x M := Nat.gcd_pos_of_pos_right x hM_pos
    have hg_smooth : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd x M → p ≤ M_max := fun p hp hpd =>
      hsmooth p hp (dvd_trans hpd (Nat.gcd_dvd_right x M))
    obtain ⟨d', hd'dvd, hd'lo, hd'hi⟩ := exists_smooth_dvd_in_band hM hY (Nat.gcd x M) hg_pos hg_smooth hx.2
    rw [mem_biUnion]
    refine ⟨d', mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans hd'dvd (Nat.gcd_dvd_right x M), hM_pos.ne'⟩,
      hd'lo, hd'hi⟩, mem_filter.mpr ⟨hx.1, dvd_trans hd'dvd (Nat.gcd_dvd_left x M)⟩⟩
  have hcard_le : (S_bad.card : ℝ) ≤ ∑ d ∈ D_band, ((N : ℝ) / (d : ℝ) + 1) := by
    calc (S_bad.card : ℝ)
        ≤ ((D_band.biUnion (fun d => (Finset.Ico a (a + N)).filter (fun x => d ∣ x))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hcover
      _ ≤ (∑ d ∈ D_band, ((Finset.Ico a (a + N)).filter (fun x => d ∣ x)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ d ∈ D_band, (((Finset.Ico a (a + N)).filter (fun x => d ∣ x)).card : ℝ) := by rfl
      _ ≤ ∑ d ∈ D_band, ((N : ℝ) / (d : ℝ) + 1) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
          exact card_multiples_Ico_le a N d hd_pos
  have hterm_le : ∀ d ∈ D_band,
      (N : ℝ) / (d : ℝ) + 1 ≤
        ((N : ℝ) * Y ^ (-(1 : ℝ) / 2) + (M_max : ℝ) ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)) *
          (d : ℝ) ^ (-(1 : ℝ) / 2) := by
    intro d hd
    rw [mem_filter] at hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := lt_trans (by linarith) hd.2.1
    have hY_pos : (0 : ℝ) < Y := by linarith
    have h1 : (N : ℝ) / (d : ℝ) ≤ (N : ℝ) * Y ^ (-(1 : ℝ) / 2) * (d : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hinv : (d : ℝ)⁻¹ = (d : ℝ) ^ (-(1 : ℝ) / 2) * (d : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_add hd_pos]
        norm_num
        exact (Real.rpow_neg_one (d : ℝ)).symm
      have hd_rpow_le : (d : ℝ) ^ (-(1 : ℝ) / 2) ≤ Y ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hY_pos hd.2.1.le (by norm_num)
      rw [div_eq_mul_inv, hinv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd_rpow_le (Nat.cast_nonneg N))
        (Real.rpow_nonneg hd_pos.le _)
    have h2 : (1 : ℝ) ≤ (M_max : ℝ) ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2) * (d : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hd_half : (d : ℝ) ^ ((1 : ℝ) / 2) ≤ (M_max : ℝ) ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2) := by
        rw [← Real.mul_rpow (Nat.cast_nonneg M_max) hY_pos.le]
        exact Real.rpow_le_rpow hd_pos.le hd.2.2 (by norm_num)
      have hprod : (d : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ (-(1 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hd_pos]; norm_num
      calc (1 : ℝ) = (d : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ (-(1 : ℝ) / 2) := hprod.symm
        _ ≤ ((M_max : ℝ) ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)) * (d : ℝ) ^ (-(1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hd_half (Real.rpow_nonneg hd_pos.le _)
    linarith
  have hsum_div := sum_divisors_rpow_neg_half_le hM_pos hsmooth
  calc (S_bad.card : ℝ)
      ≤ ∑ d ∈ D_band, ((N : ℝ) / (d : ℝ) + 1) := hcard_le
    _ ≤ ∑ d ∈ D_band, ((N : ℝ) * Y ^ (-(1 : ℝ) / 2) + (M_max : ℝ) ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)) *
          (d : ℝ) ^ (-(1 : ℝ) / 2) := Finset.sum_le_sum hterm_le
    _ = ((N : ℝ) * Y ^ (-(1 : ℝ) / 2) + (M_max : ℝ) ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)) *
          ∑ d ∈ D_band, (d : ℝ) ^ (-(1 : ℝ) / 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((N : ℝ) * Y ^ (-(1 : ℝ) / 2) + (M_max : ℝ) ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)) *
          ∑ d ∈ M.divisors, (d : ℝ) ^ (-(1 : ℝ) / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ ((N : ℝ) * Y ^ (-(1 : ℝ) / 2) + (M_max : ℝ) ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)) * C_R :=
        mul_le_mul_of_nonneg_left hsum_div (by positivity)
    _ = C_R * ((N : ℝ) * Y ^ (-(1 : ℝ) / 2) + (M_max : ℝ) ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)) :=
        mul_comm _ _

/-- **Paper: D14 §7, Lemma `lem:mr_prelim` (Part (b): Mixed-radix carry truncation)**:
For `m` with `m (j + 1) ≥ 2`, `K ≥ 1`, `L = mrQ m K`, `d_mult ≥ 1`, `h ≥ 1`, `N₀ ≥ 1`:
the number of `n ∈ [N₀, 2 N₀]` where `e(γ (s_m(d_mult*(n+h)) - s_m(d_mult*n))) ≠ Φ_K(d_mult*(n+h)) * conj(Φ_K(d_mult*n))`
is at most `h * (d_mult * (N₀ + h) / L + 1)`. -/
private theorem lem_mr_prelim_b_1 {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m (j + 1)) (γ : ℝ)
    {K d_mult h N₀ : ℕ} (hd : 1 ≤ d_mult) (hh : 1 ≤ h) :
    let L := mrQ m K
    ((Finset.Icc N₀ (2 * N₀)).filter (fun n =>
      ePhase (γ * (((mrSum m (d_mult * (n + h)) : ℤ) - (mrSum m (d_mult * n) : ℤ) : ℤ) : ℝ)) ≠
        PhiK m γ K (d_mult * (n + h)) * starRingEnd ℂ (PhiK m γ K (d_mult * n)))).card ≤
      h * (d_mult * (N₀ + h) / L + 1) := by
  intro L
  have hL_pos : 0 < L := mrQ_pos hm K
  -- If (d_mult * n) / L = (d_mult * (n + h)) / L, the phases agree!
  have hsub : (Finset.Icc N₀ (2 * N₀)).filter (fun n =>
        ePhase (γ * (((mrSum m (d_mult * (n + h)) : ℤ) - (mrSum m (d_mult * n) : ℤ) : ℤ) : ℝ)) ≠
          PhiK m γ K (d_mult * (n + h)) * starRingEnd ℂ (PhiK m γ K (d_mult * n))) ⊆
      (Finset.Icc N₀ (2 * N₀)).filter (fun n => (d_mult * n) / L ≠ (d_mult * (n + h)) / L) := by
    intro n hn
    rw [mem_filter] at hn ⊢
    refine ⟨hn.1, fun heq => hn.2 ?_⟩
    have hsplit : ∀ x : ℕ, mrSum m x = mrSum m (x % L) + mrSum (mrShift m K) (x / L) := by
      intro x
      have hdm := Nat.div_add_mod x L
      have hrew : x = x % L + (x / L) * L := by linarith
      conv_lhs => rw [hrew]
      exact mrSum_add_mul_mrQ hm K (x % L) (x / L) (Nat.mod_lt x hL_pos)
    unfold PhiK
    rw [← ePhase_sub]
    congr 1
    rw [hsplit (d_mult * (n + h)), hsplit (d_mult * n), heq]
    push_cast; ring
  -- Every bad n has a unique minimal k = (d_mult * n) / L + 1 in [k_min, k_max] with k * L ∈ (d_mult * n, d_mult * (n + h)]
  set k_lo := (d_mult * N₀) / L + 1
  set k_hi := (d_mult * (2 * N₀ + h)) / L
  have hcover : (Finset.Icc N₀ (2 * N₀)).filter (fun n => (d_mult * n) / L ≠ (d_mult * (n + h)) / L) ⊆
      (Finset.Icc k_lo k_hi).biUnion (fun k =>
        (Finset.Icc N₀ (2 * N₀)).filter (fun n => d_mult * n < k * L ∧ k * L ≤ d_mult * (n + h))) := by
    intro n hn
    rw [mem_filter, Finset.mem_Icc] at hn
    have hlt : (d_mult * n) / L < (d_mult * (n + h)) / L :=
      lt_of_le_of_ne (Nat.div_le_div_right (Nat.mul_le_mul_left d_mult (by omega))) hn.2
    set k := (d_mult * n) / L + 1
    rw [mem_biUnion]
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, ?_, ?_⟩⟩
    · exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left d_mult hn.1.1)) 1
    · exact le_trans hlt (Nat.div_le_div_right (Nat.mul_le_mul_left d_mult (by omega)))
    · have hdm := Nat.div_add_mod (d_mult * n) L
      have hmod := Nat.mod_lt (d_mult * n) hL_pos
      dsimp [k]; nlinarith
    · have hmul : k * L ≤ ((d_mult * (n + h)) / L) * L := Nat.mul_le_mul_right L hlt
      have hle : ((d_mult * (n + h)) / L) * L ≤ d_mult * (n + h) := by
        rw [mul_comm]; exact Nat.mul_div_le _ _
      exact le_trans hmul hle
  -- For each k, at most h values of n satisfy d_mult * n < k * L ≤ d_mult * (n + h)
  have hfiber : ∀ k : ℕ,
      ((Finset.Icc N₀ (2 * N₀)).filter (fun n => d_mult * n < k * L ∧ k * L ≤ d_mult * (n + h))).card ≤ h := by
    intro k
    by_cases hk0 : k * L = 0
    · have hempty : (Finset.Icc N₀ (2 * N₀)).filter (fun n => d_mult * n < k * L ∧ k * L ≤ d_mult * (n + h)) = ∅ := by
        ext n; simp [hk0]
      rw [hempty]; simp
    · set n_hi := (k * L - 1) / d_mult
      have hsub_n : (Finset.Icc N₀ (2 * N₀)).filter (fun n => d_mult * n < k * L ∧ k * L ≤ d_mult * (n + h)) ⊆
          Finset.Icc (n_hi + 1 - h) n_hi := by
        intro n hn
        rw [mem_filter] at hn
        rw [Finset.mem_Icc]
        have hn_le : n ≤ n_hi := (Nat.le_div_iff_mul_le (by omega : 0 < d_mult)).mpr (by rw [mul_comm]; omega)
        have hn_ge : n_hi + 1 ≤ n + h := by
          have hdm := Nat.div_add_mod (k * L - 1) d_mult
          have h1 : d_mult * n_hi ≤ k * L - 1 := Nat.mul_div_le _ _
          have h2 : k * L - 1 < d_mult * (n + h) := by omega
          have h3 : d_mult * n_hi < d_mult * (n + h) := lt_of_le_of_lt h1 h2
          exact Nat.lt_of_mul_lt_mul_left h3
        omega
      calc ((Finset.Icc N₀ (2 * N₀)).filter (fun n => d_mult * n < k * L ∧ k * L ≤ d_mult * (n + h))).card
          ≤ (Finset.Icc (n_hi + 1 - h) n_hi).card := Finset.card_le_card hsub_n
        _ = n_hi + 1 - (n_hi + 1 - h) := Nat.card_Icc _ _
        _ ≤ h := by omega
  -- Number of k ∈ [k_lo, k_hi] is at most d_mult * (N₀ + h) / L + 1
  have hk_card : (Finset.Icc k_lo k_hi).card ≤ d_mult * (N₀ + h) / L + 1 := by
    rw [Nat.card_Icc]
    have hdiff : k_hi ≤ (d_mult * N₀) / L + (d_mult * (N₀ + h)) / L + 1 := by
      have h1 := Nat.div_add_mod (d_mult * N₀) L
      have h2 := Nat.div_add_mod (d_mult * (N₀ + h)) L
      have hm1 := Nat.mod_lt (d_mult * N₀) hL_pos
      have hm2 := Nat.mod_lt (d_mult * (N₀ + h)) hL_pos
      have hsum : d_mult * (2 * N₀ + h) = d_mult * N₀ + d_mult * (N₀ + h) := by ring
      have hlt : d_mult * (2 * N₀ + h) < L * ((d_mult * N₀) / L + (d_mult * (N₀ + h)) / L + 2) := by
        rw [hsum]; nlinarith
      have hdiv := Nat.div_lt_of_lt_mul hlt
      omega
    have hk_le : k_lo ≤ k_hi + 1 := by dsimp [k_lo, k_hi]; have := Nat.div_le_div_right (c := L) (show d_mult * N₀ ≤ d_mult * (2 * N₀ + h) by nlinarith); omega
    have hlo_eq : k_lo = (d_mult * N₀) / L + 1 := rfl
    omega
  calc ((Finset.Icc N₀ (2 * N₀)).filter (fun n =>
          ePhase (γ * (((mrSum m (d_mult * (n + h)) : ℤ) - (mrSum m (d_mult * n) : ℤ) : ℤ) : ℝ)) ≠
            PhiK m γ K (d_mult * (n + h)) * starRingEnd ℂ (PhiK m γ K (d_mult * n)))).card
      ≤ ((Finset.Icc N₀ (2 * N₀)).filter (fun n => (d_mult * n) / L ≠ (d_mult * (n + h)) / L)).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.Icc k_lo k_hi).biUnion (fun k =>
          (Finset.Icc N₀ (2 * N₀)).filter (fun n => d_mult * n < k * L ∧ k * L ≤ d_mult * (n + h)))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ k ∈ Finset.Icc k_lo k_hi,
          ((Finset.Icc N₀ (2 * N₀)).filter (fun n => d_mult * n < k * L ∧ k * L ≤ d_mult * (n + h))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.Icc k_lo k_hi, h := Finset.sum_le_sum fun k _ => hfiber k
    _ = (Finset.Icc k_lo k_hi).card * h := by simp
    _ ≤ (d_mult * (N₀ + h) / L + 1) * h := Nat.mul_le_mul_right h hk_card
    _ = h * (d_mult * (N₀ + h) / L + 1) := mul_comm _ _

/-! ## 3. Lemma `lem:mr_u2`: Mixed-Radix Cyclic `U^2`-Uniformity -/

/-- Valid incoming carry state for the mixed-radix `U^2` sum: `c(0,0) = 0`, `c(1,0) ≤ 1`,
`c(0,1) ≤ 1`, `c(1,1) ≤ 2`. -/
def mrCarryValid (c : Bool → Bool → ℕ) : Prop :=
  c false false = 0 ∧ c true false ≤ 1 ∧ c false true ≤ 1 ∧ c true true ≤ 2

/-- Truncated mixed-radix digit sum on the lowest `R` digits `∑_{j < R} mrDigit m n j`. -/
def mrSumTrunc (m : ℕ → ℕ) (R n : ℕ) : ℕ :=
  mrSum m (n % mrQ m R)

lemma mrSumTrunc_add_block {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m (j + 1)) (B R n : ℕ) :
    mrSumTrunc m (B + R) n =
      mrSumTrunc m B n + mrSumTrunc (mrShift m B) R (n / mrQ m B) := by
  unfold mrSumTrunc
  have hm' : ∀ j, 2 ≤ mrShift m B (j + 1) := fun j => hm (B + j)
  have hqB_pos : 0 < mrQ m B := mrQ_pos hm B
  have hqR_pos : 0 < mrQ (mrShift m B) R := mrQ_pos hm' R
  have hmod_split : n % mrQ m (B + R) = n % mrQ m B + ((n / mrQ m B) % mrQ (mrShift m B) R) * mrQ m B := by
    rw [mrQ_add]
    have h1 := Nat.div_add_mod n (mrQ m B)
    have h2 := Nat.div_add_mod (n / mrQ m B) (mrQ (mrShift m B) R)
    have hrew : n = (n % mrQ m B + ((n / mrQ m B) % mrQ (mrShift m B) R) * mrQ m B) +
        ((n / mrQ m B) / mrQ (mrShift m B) R) * (mrQ m B * mrQ (mrShift m B) R) := by
      have : n = mrQ m B * (mrQ (mrShift m B) R * ((n / mrQ m B) / mrQ (mrShift m B) R) +
          (n / mrQ m B) % mrQ (mrShift m B) R) + n % mrQ m B := by rw [h2]; exact h1.symm
      linarith
    have hlt : n % mrQ m B + ((n / mrQ m B) % mrQ (mrShift m B) R) * mrQ m B <
        mrQ m B * mrQ (mrShift m B) R := by
      have ha := Nat.mod_lt n hqB_pos
      have hb := Nat.mod_lt (n / mrQ m B) hqR_pos
      have : ((n / mrQ m B) % mrQ (mrShift m B) R + 1) * mrQ m B ≤ mrQ (mrShift m B) R * mrQ m B :=
        Nat.mul_le_mul_right _ hb
      nlinarith
    conv_lhs => rw [hrew]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [hmod_split]
  exact mrSum_add_mul_mrQ hm B (n % mrQ m B) ((n / mrQ m B) % mrQ (mrShift m B) R) (Nat.mod_lt n hqB_pos)

/-- Carry-conditioned mixed-radix `U^2` sum on `R` digits of `m` with incoming carry `c`. -/
noncomputable def mrU2CarrySum (m : ℕ → ℕ) (γ : ℝ) (R : ℕ) (c : Bool → Bool → ℕ) : ℂ :=
  let B := mrQ m R
  (1 / (B : ℂ) ^ 3) *
    ∑ x ∈ range B, ∑ h₁ ∈ range B, ∑ h₂ ∈ range B,
      let s (ω₁ ω₂ : Bool) : ℕ :=
        mrSumTrunc m R (c ω₁ ω₂ + x + (if ω₁ then h₁ else 0) + (if ω₂ then h₂ else 0))
      ePhase (γ * (((s false false : ℤ) - (s true false : ℤ) - (s false true : ℤ) + (s true true : ℤ) : ℤ) : ℝ))

lemma mrU2CarrySum_zero_eq_u2Norm4 {m : ℕ → ℕ} (_hm : ∀ j, 2 ≤ m (j + 1)) (γ : ℝ) (R : ℕ) :
    mrU2CarrySum m γ R (fun _ _ => 0) =
      u2Norm4 (mrQ m R) (fun z => ePhase (γ * (mrSum m (z % mrQ m R) : ℝ))) := by
  unfold mrU2CarrySum u2Norm4 mrSumTrunc
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₁ _ =>
    Finset.sum_congr rfl fun h₂ _ => ?_
  simp only [zero_add, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.mod_mod]
  rw [ePhase_conj, ePhase_conj, ← ePhase_add, ← ePhase_add, ← ePhase_add]
  congr 1; push_cast; ring

lemma norm_mrU2CarrySum_le_one {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m (j + 1)) (γ : ℝ) (R : ℕ)
    (c : Bool → Bool → ℕ) :
    ‖mrU2CarrySum m γ R c‖ ≤ 1 := by
  unfold mrU2CarrySum
  set B := mrQ m R
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (mrQ_pos hm R)
  rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
  have hsum : ‖∑ x ∈ range B, ∑ h₁ ∈ range B, ∑ h₂ ∈ range B,
      ePhase (γ * (((mrSumTrunc m R (c false false + x + 0 + 0) : ℤ) -
                    (mrSumTrunc m R (c true false + x + h₁ + 0) : ℤ) -
                    (mrSumTrunc m R (c false true + x + 0 + h₂) : ℤ) +
                    (mrSumTrunc m R (c true true + x + h₁ + h₂) : ℤ) : ℤ) : ℝ))‖ ≤ (B : ℝ) ^ 3 := by
    calc _ ≤ ∑ _x ∈ range B, ∑ _h₁ ∈ range B, ∑ _h₂ ∈ range B, (1 : ℝ) := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => ?_)
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => ?_)
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => ?_)
          exact (ePhase_norm _).le
      _ = (B : ℝ) ^ 3 := by simp [pow_three]
  have hrew : ‖∑ x ∈ range B, ∑ h₁ ∈ range B, ∑ h₂ ∈ range B,
      ePhase (γ * (((mrSumTrunc m R (c false false + x + (if false then h₁ else 0) + (if false then h₂ else 0)) : ℤ) -
                    (mrSumTrunc m R (c true false + x + (if true then h₁ else 0) + (if false then h₂ else 0)) : ℤ) -
                    (mrSumTrunc m R (c false true + x + (if false then h₁ else 0) + (if true then h₂ else 0)) : ℤ) +
                    (mrSumTrunc m R (c true true + x + (if true then h₁ else 0) + (if true then h₂ else 0)) : ℤ) : ℤ) : ℝ))‖ ≤ (B : ℝ) ^ 3 := by
    simpa using hsum
  have hB3_pos : (0 : ℝ) < (B : ℝ) ^ 3 := by positivity
  rw [one_div, inv_mul_le_iff₀ hB3_pos, mul_one]; exact hrew

/-- Block decomposition identity for `mrU2CarrySum` across a prefix of length `d` and suffix `R'`. -/
private lemma mrU2CarrySum_block_decomp {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m (j + 1)) (γ : ℝ)
    (d R' : ℕ) (c : Bool → Bool → ℕ) :
    let G := mrQ m d
    let outCarry (xl h1l h2l : ℕ) : Bool → Bool → ℕ := fun ω₁ ω₂ =>
      (c ω₁ ω₂ + xl + (if ω₁ then h1l else 0) + (if ω₂ then h2l else 0)) / G
    let locPhase (xl h1l h2l : ℕ) : ℤ :=
      let s (ω₁ ω₂ : Bool) : ℕ :=
        mrSumTrunc m d (c ω₁ ω₂ + xl + (if ω₁ then h1l else 0) + (if ω₂ then h2l else 0))
      (s false false : ℤ) - (s true false : ℤ) - (s false true : ℤ) + (s true true : ℤ)
    mrU2CarrySum m γ (d + R') c =
      (1 / (G : ℂ) ^ 3) *
        ∑ xl ∈ range G, ∑ h1l ∈ range G, ∑ h2l ∈ range G,
          ePhase (γ * (locPhase xl h1l h2l : ℝ)) *
            mrU2CarrySum (mrShift m d) γ R' (outCarry xl h1l h2l) := by
  intro G outCarry locPhase
  set G' := mrQ (mrShift m d) R'
  have hm' : ∀ j, 2 ≤ mrShift m d (j + 1) := fun j => hm (d + j)
  have hG_pos : 0 < G := mrQ_pos hm d
  have hG'_pos : 0 < G' := mrQ_pos hm' R'
  have hsplit_sum : ∀ (F : ℕ → ℂ),
      ∑ u ∈ range (mrQ m (d + R')), F u = ∑ ul ∈ range G, ∑ uh ∈ range G', F (ul + uh * G) := by
    intro F
    rw [mrQ_add, mul_comm G G', Finset.sum_comm, ← Finset.sum_product']
    refine Finset.sum_bij (fun u _ => (u / G, u % G)) ?_ ?_ ?_ ?_
    · intro u hu; rw [mem_range] at hu; rw [mem_product, mem_range, mem_range]
      exact ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hu), Nat.mod_lt _ hG_pos⟩
    · intro u₁ _ u₂ _ heq
      have h1 : u₁ / G = u₂ / G := congrArg Prod.fst heq
      have h2 : u₁ % G = u₂ % G := congrArg Prod.snd heq
      have hd1 := Nat.div_add_mod u₁ G; have hd2 := Nat.div_add_mod u₂ G; rw [h1, h2] at hd1; linarith
    · intro ⟨uh, ul⟩ hmem; rw [mem_product, mem_range, mem_range] at hmem
      refine ⟨ul + uh * G, mem_range.mpr ?_, ?_⟩
      · have : (uh + 1) * G ≤ G' * G := Nat.mul_le_mul_right G hmem.1
        nlinarith
      · ext
        · simp [Nat.add_mul_div_right _ _ hG_pos, Nat.div_eq_of_lt hmem.2]
        · simp [Nat.mod_eq_of_lt hmem.2]
    · intro u _; congr 1
      have hd := Nat.div_add_mod u G; rw [mul_comm (u / G) G]; linarith
  unfold mrU2CarrySum
  dsimp only
  rw [hsplit_sum]
  simp_rw [hsplit_sum]
  have hpow_C : ((mrQ m (d + R') : ℕ) : ℂ) ^ 3 = (G : ℂ) ^ 3 * (G' : ℂ) ^ 3 := by
    dsimp [G, G']; rw [mrQ_add]; push_cast; ring
  rw [hpow_C]
  have hcoef : (1 / ((G : ℂ) ^ 3 * (G' : ℂ) ^ 3)) = (1 / (G : ℂ) ^ 3) * (1 / (G' : ℂ) ^ 3) := by ring
  rw [hcoef, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun xl _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h1l _ => ?_
  have hswap : ∀ (F : ℕ → ℕ → ℕ → ℕ → ℂ),
      (1 / (G' : ℂ) ^ 3) * ∑ xh ∈ range G', ∑ h1h ∈ range G', ∑ h2l ∈ range G, ∑ h2h ∈ range G', F xh h1h h2l h2h =
      ∑ h2l ∈ range G, (1 / (G' : ℂ) ^ 3) * ∑ xh ∈ range G', ∑ h1h ∈ range G', ∑ h2h ∈ range G', F xh h1h h2l h2h := by
    intro F
    have h1 : ∑ xh ∈ range G', ∑ h1h ∈ range G', ∑ h2l ∈ range G, ∑ h2h ∈ range G', F xh h1h h2l h2h =
        ∑ h2l ∈ range G, ∑ xh ∈ range G', ∑ h1h ∈ range G', ∑ h2h ∈ range G', F xh h1h h2l h2h := by
      have ha : ∀ xh, ∑ h1h ∈ range G', ∑ h2l ∈ range G, ∑ h2h ∈ range G', F xh h1h h2l h2h =
          ∑ h2l ∈ range G, ∑ h1h ∈ range G', ∑ h2h ∈ range G', F xh h1h h2l h2h := fun _ => Finset.sum_comm
      simp_rw [ha]; exact Finset.sum_comm
    rw [h1, Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_congr rfl fun h2l _ => ?_
  rw [mul_left_comm (ePhase (γ * (locPhase xl h1l h2l : ℝ)))]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun xh _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h1h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h2h _ => ?_
  have hf_split : ∀ (ω₁ ω₂ : Bool),
      mrSumTrunc m (d + R') (c ω₁ ω₂ + (xl + xh * G) + (if ω₁ then h1l + h1h * G else 0) +
          (if ω₂ then h2l + h2h * G else 0)) =
        mrSumTrunc m d (c ω₁ ω₂ + xl + (if ω₁ then h1l else 0) + (if ω₂ then h2l else 0)) +
        mrSumTrunc (mrShift m d) R' (outCarry xl h1l h2l ω₁ ω₂ + xh + (if ω₁ then h1h else 0) + (if ω₂ then h2h else 0)) := by
    intro ω₁ ω₂
    rw [mrSumTrunc_add_block hm d R']
    have hrew : c ω₁ ω₂ + (xl + xh * G) + (if ω₁ then h1l + h1h * G else 0) + (if ω₂ then h2l + h2h * G else 0) =
        (c ω₁ ω₂ + xl + (if ω₁ then h1l else 0) + (if ω₂ then h2l else 0)) +
        (xh + (if ω₁ then h1h else 0) + (if ω₂ then h2h else 0)) * G := by
      cases ω₁ <;> cases ω₂ <;> simp <;> ring
    congr 1
    · unfold mrSumTrunc; rw [hrew, Nat.add_mul_mod_self_right]
    · dsimp [outCarry]
      rw [hrew, Nat.add_mul_div_right _ _ hG_pos]
      ring_nf
  rw [← ePhase_add]; congr 1
  have h00 := hf_split false false
  have h10 := hf_split true false
  have h01 := hf_split false true
  have h11 := hf_split true true
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h00 h10 h01 h11
  dsimp only [locPhase]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  rw [h00, h10, h01, h11]
  push_cast; ring

/-- Outgoing carry invariant: `mrCarryValid` is preserved by any block split of length `d`. -/
private lemma outCarry_valid {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m (j + 1)) {d xl h1l h2l : ℕ}
    (hxl : xl < mrQ m d) (hh1 : h1l < mrQ m d) (hh2 : h2l < mrQ m d)
    {c : Bool → Bool → ℕ} (hc : mrCarryValid c) :
    mrCarryValid (fun ω₁ ω₂ => (c ω₁ ω₂ + xl + (if ω₁ then h1l else 0) + (if ω₂ then h2l else 0)) / mrQ m d) := by
  set G := mrQ m d
  have hG_pos : 0 < G := mrQ_pos hm d
  rcases hc with ⟨hc00, hc10, hc01, hc11⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hc00, Nat.div_eq_of_lt hxl]
  · simp only [↓reduceIte, Bool.false_eq_true, add_zero]
    have hlt : c true false + xl + h1l < 2 * G := by omega
    have := Nat.div_lt_of_lt_mul (by linarith : c true false + xl + h1l < G * 2)
    omega
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have hlt : c false true + xl + h2l < 2 * G := by omega
    have := Nat.div_lt_of_lt_mul (by linarith : c false true + xl + h2l < G * 2)
    omega
  · simp only [↓reduceIte]
    have hlt : c true true + xl + h1l + h2l < 3 * G := by omega
    have := Nat.div_lt_of_lt_mul (by linarith : c true true + xl + h1l + h2l < G * 3)
    omega

/-- Trivial transfer across a gap block of length `d`: preserves any uniform upper bound `U`. -/
private lemma norm_mrU2CarrySum_gap_step {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m (j + 1)) (γ : ℝ)
    (d R' : ℕ) {U : ℝ}
    (hU : ∀ c', mrCarryValid c' → ‖mrU2CarrySum (mrShift m d) γ R' c'‖ ≤ U)
    {c : Bool → Bool → ℕ} (hc : mrCarryValid c) :
    ‖mrU2CarrySum m γ (d + R') c‖ ≤ U := by
  rw [mrU2CarrySum_block_decomp hm γ d R' c]
  set G := mrQ m d
  have hG_pos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr (mrQ_pos hm d)
  rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
  have hsum : ‖∑ xl ∈ range G, ∑ h1l ∈ range G, ∑ h2l ∈ range G,
      ePhase (γ * (((mrSumTrunc m d (c false false + xl + (if false then h1l else 0) + (if false then h2l else 0)) : ℤ) -
                    (mrSumTrunc m d (c true false + xl + (if true then h1l else 0) + (if false then h2l else 0)) : ℤ) -
                    (mrSumTrunc m d (c false true + xl + (if false then h1l else 0) + (if true then h2l else 0)) : ℤ) +
                    (mrSumTrunc m d (c true true + xl + (if true then h1l else 0) + (if true then h2l else 0)) : ℤ) : ℤ) : ℝ)) *
      mrU2CarrySum (mrShift m d) γ R' (fun ω₁ ω₂ => (c ω₁ ω₂ + xl + (if ω₁ then h1l else 0) + (if ω₂ then h2l else 0)) / G)‖ ≤
      (G : ℝ) ^ 3 * U := by
    calc _ ≤ ∑ xl ∈ range G, ∑ h1l ∈ range G, ∑ h2l ∈ range G, U := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun xl hxl => ?_)
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun h1l hh1 => ?_)
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun h2l hh2 => ?_)
          rw [norm_mul, ePhase_norm, one_mul]
          exact hU _ (outCarry_valid hm (mem_range.mp hxl) (mem_range.mp hh1) (mem_range.mp hh2) hc)
      _ = (G : ℝ) ^ 3 * U := by simp [pow_three, mul_assoc]
  have hG3_pos : (0 : ℝ) < (G : ℝ) ^ 3 := by positivity
  calc (1 / (G : ℝ) ^ 3) * _
      ≤ (1 / (G : ℝ) ^ 3) * ((G : ℝ) ^ 3 * U) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = U := by field_simp [hG3_pos.ne']

set_option maxHeartbeats 600000 in
/-- 5-digit window contraction step: for `G = mrQ m 5 ≤ M_max^5`, pairing
`T₀ = (q₂ * (r₂ * r₃ - 1), 0, q₂)` against `T₁ = (q₂ * (r₂ * r₃ - 1), q₂ * r₂, q₂)` contracts
by `1 - 4 * distInt((m 4 - 1) * γ)^2 / M_max^15`. -/
private lemma norm_mrU2CarrySum_window5_step {m : ℕ → ℕ} {M_max : ℕ}
    (hbound : ∀ j, 2 ≤ m (j + 1) ∧ m (j + 1) ≤ M_max) (γ : ℝ)
    (R' : ℕ) {U : ℝ} (hU_nonneg : 0 ≤ U)
    (hU : ∀ c', mrCarryValid c' → ‖mrU2CarrySum (mrShift m 5) γ R' c'‖ ≤ U)
    {c : Bool → Bool → ℕ} (hc : mrCarryValid c) :
    ‖mrU2CarrySum m γ (5 + R') c‖ ≤
      (1 - 4 * (distInt (((m 4 : ℝ) - 1) * γ)) ^ 2 / (M_max : ℝ) ^ 15) * U := by
  have hm : ∀ j, 2 ≤ m (j + 1) := fun j => (hbound j).1
  rw [mrU2CarrySum_block_decomp hm γ 5 R' c]
  set G := mrQ m 5
  set q₂ := mrQ m 2
  set r₂ := m 3
  set r₃ := m 4
  set r₄ := m 5
  have hq₂_ge4 : 4 ≤ q₂ := by
    have h1 := hm 0; have h2 := hm 1
    dsimp [q₂]; simp [mrQ]; nlinarith
  have hr₂ : 2 ≤ r₂ := hm 2
  have hr₃ : 2 ≤ r₃ := hm 3
  have hr₄ : 2 ≤ r₄ := hm 4
  have hG_eq : G = q₂ * (r₂ * r₃ * r₄) := by
    dsimp [G, q₂, r₂, r₃, r₄]; simp [mrQ]; ring
  have hG_le : G ≤ M_max ^ 5 := by
    have h0 := (hbound 0).2; have h1 := (hbound 1).2; have h2 := (hbound 2).2
    have h3 := (hbound 3).2; have h4 := (hbound 4).2
    dsimp [G]; simp [mrQ]
    calc m 1 * m 2 * m 3 * m 4 * m 5
        ≤ M_max * M_max * M_max * M_max * M_max := by gcongr
      _ = M_max ^ 5 := by ring
  have hG_pos : 0 < G := mrQ_pos hm 5
  have hq₂_pos : 0 < q₂ := by omega
  let outCarry (xl h1l h2l : ℕ) : Bool → Bool → ℕ := fun ω₁ ω₂ =>
    (c ω₁ ω₂ + xl + (if ω₁ then h1l else 0) + (if ω₂ then h2l else 0)) / G
  let locPhase (xl h1l h2l : ℕ) : ℤ :=
    let s (ω₁ ω₂ : Bool) : ℕ :=
      mrSumTrunc m 5 (c ω₁ ω₂ + xl + (if ω₁ then h1l else 0) + (if ω₂ then h2l else 0))
    (s false false : ℤ) - (s true false : ℤ) - (s false true : ℤ) + (s true true : ℤ)
  -- Define the paired triples T₀ and T₁
  set u := r₂ * r₃ - 1
  set T₀ : ℕ × ℕ × ℕ := (q₂ * u, 0, q₂)
  set T₁ : ℕ × ℕ × ℕ := (q₂ * u, q₂ * r₂, q₂)
  have hu_lt : u < r₂ * r₃ := by
    have : 1 ≤ r₂ * r₃ := by nlinarith
    omega
  have hmax_lt : u + r₂ + 1 < r₂ * r₃ * r₄ := by
    have h1 : u + r₂ + 1 = r₂ * r₃ + r₂ := by
      have : 1 ≤ r₂ * r₃ := by nlinarith
      omega
    rw [h1]
    have h2 : r₂ * r₃ + r₂ < 2 * (r₂ * r₃) := by nlinarith
    have h3 : 2 * (r₂ * r₃) ≤ r₂ * r₃ * r₄ := by nlinarith
    omega
  have hT₀_mem : T₀ ∈ (range G) ×ˢ ((range G) ×ˢ (range G)) := by
    rw [mem_product, mem_product, mem_range, mem_range, mem_range, hG_eq]
    refine ⟨Nat.mul_lt_mul_of_pos_left (by omega) hq₂_pos, by positivity, ?_⟩
    exact lt_mul_of_one_lt_right hq₂_pos (by nlinarith)
  have hT₁_mem : T₁ ∈ (range G) ×ˢ ((range G) ×ˢ (range G)) := by
    rw [mem_product, mem_product, mem_range, mem_range, mem_range, hG_eq]
    refine ⟨Nat.mul_lt_mul_of_pos_left (by omega) hq₂_pos,
      Nat.mul_lt_mul_of_pos_left (by nlinarith) hq₂_pos,
      lt_mul_of_one_lt_right hq₂_pos (by nlinarith)⟩
  have hT_ne : T₀ ≠ T₁ := by
    intro h; have := congrArg (fun p => p.2.1) h
    dsimp [T₀, T₁] at this; nlinarith
  have hc_lt_q₂ : ∀ ω₁ ω₂, c ω₁ ω₂ < q₂ := by
    rcases hc with ⟨h00, h10, h01, h11⟩
    intro ω₁ ω₂; cases ω₁ <;> cases ω₂ <;> omega
  -- Key property 1: outCarry T₀ = outCarry T₁ = 0 identically!
  have hout_eq : outCarry T₀.1 T₀.2.1 T₀.2.2 = outCarry T₁.1 T₁.2.1 T₁.2.2 := by
    ext ω₁ ω₂
    dsimp [outCarry, T₀, T₁]
    have hlt0 : c ω₁ ω₂ + q₂ * u + (if ω₁ then 0 else 0) + (if ω₂ then q₂ else 0) < G := by
      rw [hG_eq]
      have h1 : c ω₁ ω₂ < q₂ := hc_lt_q₂ ω₁ ω₂
      cases ω₁ <;> cases ω₂ <;> simp <;> nlinarith
    have hlt1 : c ω₁ ω₂ + q₂ * u + (if ω₁ then q₂ * r₂ else 0) + (if ω₂ then q₂ else 0) < G := by
      rw [hG_eq]
      have h1 : c ω₁ ω₂ < q₂ := hc_lt_q₂ ω₁ ω₂
      cases ω₁ <;> cases ω₂ <;> simp <;> nlinarith
    rw [Nat.div_eq_of_lt hlt0, Nat.div_eq_of_lt hlt1]
  -- Key property 2: locPhase T₁ - locPhase T₀ = r₃ - 1!
  have hmr3 : ∀ w : ℕ, w < r₂ * r₃ * r₄ →
      mrSum (mrShift m 2) w = w % r₂ + (w / r₂) % r₃ + w / (r₂ * r₃) := by
    intro w hw
    have hm2 : ∀ j, 2 ≤ mrShift m 2 (j + 1) := fun j => hm (2 + j)
    have hq3 : mrQ (mrShift m 2) 3 = r₂ * r₃ * r₄ := by
      dsimp [r₂, r₃, r₄]; simp [mrQ, mrShift]
    rw [mrSum_eq_sum_range hm2 (by rw [hq3]; exact hw)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    unfold mrDigit mrShift
    have hq0 : mrQ (fun j => m (2 + j)) 0 = 1 := rfl
    have hq1 : mrQ (fun j => m (2 + j)) 1 = r₂ := by simp [mrQ, r₂]
    have hq2 : mrQ (fun j => m (2 + j)) 2 = r₂ * r₃ := by simp [mrQ, r₂, r₃]
    rw [hq0, hq1, hq2, Nat.div_one]
    have hdiv_lt : w / (r₂ * r₃) < r₄ := Nat.div_lt_of_lt_mul hw
    rw [Nat.mod_eq_of_lt hdiv_lt]
  have hsum_split : ∀ (c₀ w : ℕ), c₀ < q₂ → w < r₂ * r₃ * r₄ →
      mrSumTrunc m 5 (c₀ + q₂ * w) = mrSum m c₀ + mrSum (mrShift m 2) w := by
    intro c₀ w hc₀ hw
    unfold mrSumTrunc
    have hlt : c₀ + q₂ * w < G := by rw [hG_eq]; nlinarith
    rw [Nat.mod_eq_of_lt hlt, mul_comm q₂ w]
    exact mrSum_add_mul_mrQ hm 2 c₀ w hc₀
  have hphase_diff : locPhase T₁.1 T₁.2.1 T₁.2.2 - locPhase T₀.1 T₀.2.1 T₀.2.2 = (r₃ : ℤ) - 1 := by
    -- Compute the 4 values of mrSum (mrShift m 2) at u, u + r₂, u + 1, u + r₂ + 1
    have hsu : mrSum (mrShift m 2) u = (r₂ - 1) + (r₃ - 1) := by
      rw [hmr3 u (lt_of_lt_of_le hu_lt (Nat.le_mul_of_pos_right _ (by omega)))]
      have hu_eq : u = (r₂ - 1) + (r₃ - 1) * r₂ := by
        have : 1 ≤ r₂ * r₃ := by nlinarith
        dsimp [u]; zify [show 1 ≤ r₂ by omega, show 1 ≤ r₃ by omega, this]; ring
      have hmod1 : u % r₂ = r₂ - 1 := by
        rw [hu_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hdiv1 : u / r₂ = r₃ - 1 := by
        rw [hu_eq, Nat.add_mul_div_right _ _ (by omega : 0 < r₂), Nat.div_eq_of_lt (by omega), zero_add]
      have hdiv2 : u / (r₂ * r₃) = 0 := Nat.div_eq_of_lt hu_lt
      rw [hmod1, hdiv1, Nat.mod_eq_of_lt (by omega), hdiv2, add_zero]
    have hsu1 : mrSum (mrShift m 2) (u + 1) = 1 := by
      have heq : u + 1 = r₂ * r₃ := by
        have : 1 ≤ r₂ * r₃ := by nlinarith
        omega
      rw [heq, hmr3 (r₂ * r₃) (by nlinarith)]
      rw [Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < r₂), Nat.mod_self,
        Nat.div_self (by nlinarith : 0 < r₂ * r₃)]
    have hsur2 : mrSum (mrShift m 2) (u + r₂) = r₂ := by
      rw [hmr3 (u + r₂) (by omega)]
      have heq : u + r₂ = (r₂ - 1) + r₃ * r₂ := by
        have : 1 ≤ r₂ * r₃ := by nlinarith
        dsimp [u]; zify [show 1 ≤ r₂ by omega, this]; ring
      have hmod1 : (u + r₂) % r₂ = r₂ - 1 := by
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hdiv1 : (u + r₂) / r₂ = r₃ := by
        rw [heq, Nat.add_mul_div_right _ _ (by omega : 0 < r₂), Nat.div_eq_of_lt (by omega), zero_add]
      have hdiv2 : (u + r₂) / (r₂ * r₃) = 1 := by
        have h1 : u + r₂ = (r₂ - 1) + 1 * (r₂ * r₃) := by
          have : 1 ≤ r₂ * r₃ := by nlinarith
          dsimp [u]; zify [show 1 ≤ r₂ by omega, this]; ring
        rw [h1, Nat.add_mul_div_right _ _ (by nlinarith : 0 < r₂ * r₃),
          Nat.div_eq_of_lt (by nlinarith), zero_add]
      rw [hmod1, hdiv1, Nat.mod_self, hdiv2]; omega
    have hsur21 : mrSum (mrShift m 2) (u + r₂ + 1) = 2 := by
      have heq : u + r₂ + 1 = r₂ * r₃ + r₂ := by
        have : 1 ≤ r₂ * r₃ := by nlinarith
        omega
      rw [heq, hmr3 (r₂ * r₃ + r₂) (by rw [← heq]; exact hmax_lt)]
      have h1 : r₂ * r₃ + r₂ = (r₃ + 1) * r₂ := by ring
      have hmod1 : (r₂ * r₃ + r₂) % r₂ = 0 := by rw [h1]; exact Nat.mul_mod_left _ _
      have hdiv1 : (r₂ * r₃ + r₂) / r₂ = r₃ + 1 := by
        rw [h1, Nat.mul_div_left _ (by omega : 0 < r₂)]
      have hmod2 : (r₃ + 1) % r₃ = 1 := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv2 : (r₂ * r₃ + r₂) / (r₂ * r₃) = 1 := by
        have h2 : r₂ * r₃ + r₂ = r₂ + 1 * (r₂ * r₃) := by ring
        rw [h2, Nat.add_mul_div_right _ _ (by nlinarith : 0 < r₂ * r₃),
          Nat.div_eq_of_lt (by nlinarith), zero_add]
      rw [hmod1, hdiv1, hmod2, hdiv2]
    dsimp only [locPhase, T₀, T₁]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have ha1 : c false false + q₂ * u = c false false + q₂ * u := rfl
    have ha2 : c true false + q₂ * u + q₂ * r₂ = c true false + q₂ * (u + r₂) := by ring
    have ha3 : c false true + q₂ * u + q₂ = c false true + q₂ * (u + 1) := by ring
    have ha4 : c true true + q₂ * u + q₂ * r₂ + q₂ = c true true + q₂ * (u + r₂ + 1) := by ring
    have ha5 : c true true + q₂ * u + q₂ = c true true + q₂ * (u + 1) := by ring
    rw [ha2, ha3, ha4, ha5,
        hsum_split _ u (hc_lt_q₂ false false) (by omega),
        hsum_split _ (u + r₂) (hc_lt_q₂ true false) (by omega),
        hsum_split _ (u + 1) (hc_lt_q₂ false true) (by omega),
        hsum_split _ (u + r₂ + 1) (hc_lt_q₂ true true) (by omega),
        hsum_split _ u (hc_lt_q₂ true false) (by omega),
        hsum_split _ (u + 1) (hc_lt_q₂ true true) (by omega),
        hsu, hsu1, hsur2, hsur21]
    have : (1 : ℕ) ≤ r₂ := by omega
    have : (1 : ℕ) ≤ r₃ := by omega
    zify [‹1 ≤ r₂›, ‹1 ≤ r₃›]; ring
  -- Combine triple sum over S = range G ×ˢ (range G ×ˢ range G), isolate {T₀, T₁}
  set S := (range G) ×ˢ ((range G) ×ˢ (range G))
  let term : ℕ × ℕ × ℕ → ℂ := fun p =>
    ePhase (γ * (locPhase p.1 p.2.1 p.2.2 : ℝ)) *
      mrU2CarrySum (mrShift m 5) γ R' (outCarry p.1 p.2.1 p.2.2)
  have hsum_eq : ∑ xl ∈ range G, ∑ h1l ∈ range G, ∑ h2l ∈ range G,
      ePhase (γ * (locPhase xl h1l h2l : ℝ)) *
        mrU2CarrySum (mrShift m 5) γ R' (outCarry xl h1l h2l) =
      ∑ p ∈ S, term p := by
    symm; dsimp [S, term]; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun xl _ => by rw [Finset.sum_product]
  rw [hsum_eq, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
  have hS_split : ∑ p ∈ S, term p = (term T₀ + term T₁) + ∑ p ∈ (S.erase T₀).erase T₁, term p := by
    have h1 := Finset.add_sum_erase S term hT₀_mem
    have hT₁_er : T₁ ∈ S.erase T₀ := mem_erase.mpr ⟨hT_ne.symm, hT₁_mem⟩
    have h2 := Finset.add_sum_erase (S.erase T₀) term hT₁_er
    rw [← h1, ← h2]; ring
  have hpair_norm : ‖term T₀ + term T₁‖ ≤ (2 - 4 * (distInt (((r₃ : ℝ) - 1) * γ)) ^ 2) * U := by
    dsimp [term]
    rw [← hout_eq, ← add_mul, norm_mul]
    have hU0 : ‖mrU2CarrySum (mrShift m 5) γ R' (outCarry T₀.1 T₀.2.1 T₀.2.2)‖ ≤ U := by
      rw [mem_product, mem_product, mem_range, mem_range, mem_range] at hT₀_mem
      exact hU _ (outCarry_valid hm hT₀_mem.1 hT₀_mem.2.1 hT₀_mem.2.2 hc)
    have hdist_eq : distInt (γ * (locPhase T₀.1 T₀.2.1 T₀.2.2 : ℝ) - γ * (locPhase T₁.1 T₁.2.1 T₁.2.2 : ℝ)) =
        distInt (((r₃ : ℝ) - 1) * γ) := by
      have hsub : γ * (locPhase T₀.1 T₀.2.1 T₀.2.2 : ℝ) - γ * (locPhase T₁.1 T₁.2.1 T₁.2.2 : ℝ) =
          -(γ * ((locPhase T₁.1 T₁.2.1 T₁.2.2 - locPhase T₀.1 T₀.2.1 T₀.2.2 : ℤ) : ℝ)) := by push_cast; ring
      rw [hsub, distInt_neg, hphase_diff]; congr 1; push_cast; ring
    have hph_bd := norm_ePhase_add_le (γ * (locPhase T₀.1 T₀.2.1 T₀.2.2 : ℝ)) (γ * (locPhase T₁.1 T₁.2.1 T₁.2.2 : ℝ))
    rw [hdist_eq] at hph_bd
    exact mul_le_mul hph_bd hU0 (norm_nonneg _) (by
      have := distInt_le_half (((r₃ : ℝ) - 1) * γ)
      nlinarith [distInt_nonneg (((r₃ : ℝ) - 1) * γ)])
  have hrest_norm : ‖∑ p ∈ (S.erase T₀).erase T₁, term p‖ ≤ ((G : ℝ) ^ 3 - 2) * U := by
    have hcard : ((S.erase T₀).erase T₁).card = G ^ 3 - 2 := by
      have hT₁_er : T₁ ∈ S.erase T₀ := mem_erase.mpr ⟨hT_ne.symm, hT₁_mem⟩
      rw [Finset.card_erase_of_mem hT₁_er, Finset.card_erase_of_mem hT₀_mem]
      have hScard : S.card = G ^ 3 := by dsimp [S]; simp [pow_three]
      rw [hScard]; omega
    have hG3_ge2 : 2 ≤ G ^ 3 := by
      have hG2 : 2 ≤ G := by rw [hG_eq]; nlinarith
      nlinarith [show G ^ 3 = G * G * G by ring]
    calc ‖∑ p ∈ (S.erase T₀).erase T₁, term p‖
        ≤ ∑ p ∈ (S.erase T₀).erase T₁, ‖term p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ (S.erase T₀).erase T₁, U := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpS : p ∈ S := mem_of_mem_erase (mem_of_mem_erase hp)
          rw [mem_product, mem_product, mem_range, mem_range, mem_range] at hpS
          dsimp [term]; rw [norm_mul, ePhase_norm, one_mul]
          exact hU _ (outCarry_valid hm hpS.1 hpS.2.1 hpS.2.2 hc)
      _ = (((S.erase T₀).erase T₁).card : ℝ) * U := by simp
      _ = ((G : ℝ) ^ 3 - 2) * U := by rw [hcard]; push_cast [hG3_ge2]; ring
  have htot : ‖∑ p ∈ S, term p‖ ≤ ((G : ℝ) ^ 3 - 4 * (distInt (((r₃ : ℝ) - 1) * γ)) ^ 2) * U := by
    rw [hS_split]
    calc ‖(term T₀ + term T₁) + ∑ p ∈ (S.erase T₀).erase T₁, term p‖
        ≤ ‖term T₀ + term T₁‖ + ‖∑ p ∈ (S.erase T₀).erase T₁, term p‖ := norm_add_le _ _
      _ ≤ (2 - 4 * (distInt (((r₃ : ℝ) - 1) * γ)) ^ 2) * U + ((G : ℝ) ^ 3 - 2) * U :=
          add_le_add hpair_norm hrest_norm
      _ = ((G : ℝ) ^ 3 - 4 * (distInt (((r₃ : ℝ) - 1) * γ)) ^ 2) * U := by ring
  have hG3_pos : (0 : ℝ) < (G : ℝ) ^ 3 := by positivity
  have hG3_le : (G : ℝ) ^ 3 ≤ (M_max : ℝ) ^ 15 := by
    have hG_leR : (G : ℝ) ≤ (M_max : ℝ) ^ 5 := by exact_mod_cast hG_le
    calc (G : ℝ) ^ 3 ≤ ((M_max : ℝ) ^ 5) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg G) hG_leR 3
      _ = (M_max : ℝ) ^ 15 := by ring
  have hdiv_le : 4 * (distInt (((r₃ : ℝ) - 1) * γ)) ^ 2 / (M_max : ℝ) ^ 15 ≤
      4 * (distInt (((r₃ : ℝ) - 1) * γ)) ^ 2 / (G : ℝ) ^ 3 :=
    div_le_div_of_nonneg_left (by positivity) hG3_pos hG3_le
  calc (1 / (G : ℝ) ^ 3) * ‖∑ p ∈ S, term p‖
      ≤ (1 / (G : ℝ) ^ 3) * (((G : ℝ) ^ 3 - 4 * (distInt (((r₃ : ℝ) - 1) * γ)) ^ 2) * U) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = (1 - 4 * (distInt (((r₃ : ℝ) - 1) * γ)) ^ 2 / (G : ℝ) ^ 3) * U := by
        field_simp [hG3_pos.ne']
    _ ≤ (1 - 4 * (distInt (((r₃ : ℝ) - 1) * γ)) ^ 2 / (M_max : ℝ) ^ 15) * U :=
        mul_le_mul_of_nonneg_right (by linarith) hU_nonneg

/-- Greedy extraction of disjoint 5-digit windows from a set `S ⊆ range R` of good indices:
returns a list `ws` of start indices `w` such that `[w, w + 5) ⊆ [0, R)`, `w + 3 ∈ S`,
consecutive starts are separated by `≥ 5`, and `5 * ws.length + 4 ≥ S.card`. -/
private lemma exists_greedy_windows5 (R : ℕ) (S : Finset ℕ) (hS : S ⊆ range R) :
    ∃ ws : List ℕ,
      (∀ w ∈ ws, w + 5 ≤ R ∧ w + 3 ∈ S) ∧
      ws.Pairwise (fun a b => a + 5 ≤ b) ∧
      S.card ≤ 5 * ws.length + 4 := by
  -- Restrict S to S_in = S ∩ [3, R - 1)
  set S_in := S.filter (fun j => 3 ≤ j ∧ j + 1 < R)
  have hSin_card : S.card ≤ S_in.card + 4 := by
    have hsub : S \ S_in ⊆ ({0, 1, 2, R - 1} : Finset ℕ) := by
      intro j hj
      rw [mem_sdiff] at hj
      have hjR : j < R := mem_range.mp (hS hj.1)
      have hnot : ¬(3 ≤ j ∧ j + 1 < R) := fun h => hj.2 (mem_filter.mpr ⟨hj.1, h⟩)
      simp only [mem_insert, mem_singleton]; omega
    have hcard_diff : (S \ S_in).card ≤ 4 := by
      calc (S \ S_in).card ≤ ({0, 1, 2, R - 1} : Finset ℕ).card := Finset.card_le_card hsub
        _ ≤ 4 := by
          refine le_trans (Finset.card_insert_le _ _) ?_
          refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
          refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
          simp
    have h1 := Finset.card_sdiff_add_card_inter S S_in
    have h2 : S ∩ S_in = S_in := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [h2] at h1; omega
  -- Strong induction on A.card for any A ⊆ S_in
  have hgreedy : ∀ (n : ℕ) (A : Finset ℕ), A.card ≤ n → A ⊆ S_in →
      ∃ ws : List ℕ,
        (∀ w ∈ ws, w + 3 ∈ A) ∧
        ws.Pairwise (fun a b => a + 5 ≤ b) ∧
        A.card ≤ 5 * ws.length := by
    intro n
    induction n with
    | zero =>
      intro A hA _
      have hA0 : A.card = 0 := by omega
      exact ⟨[], by simp, List.Pairwise.nil, by omega⟩
    | succ n ih =>
      intro A hA hAsub
      by_cases hne : A.Nonempty
      · set j₀ := A.min' hne
        have hj₀_mem : j₀ ∈ A := Finset.min'_mem A hne
        have hj₀_ge3 : 3 ≤ j₀ := (mem_filter.mp (hAsub hj₀_mem)).2.1
        set A' := A.filter (fun j => j₀ + 5 ≤ j)
        have hA'_sub : A' ⊆ S_in := Subset.trans (Finset.filter_subset _ _) hAsub
        have hA'_lt : A'.card < A.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
          exact ⟨j₀, hj₀_mem, by simp⟩
        have hdiff_le : (A \ A').card ≤ 5 := by
          have hsub5 : A \ A' ⊆ Finset.Ico j₀ (j₀ + 5) := by
            intro j hj
            rw [mem_sdiff] at hj
            have hge : j₀ ≤ j := Finset.min'_le A j hj.1
            have hlt : ¬(j₀ + 5 ≤ j) := fun h => hj.2 (mem_filter.mpr ⟨hj.1, h⟩)
            exact Finset.mem_Ico.mpr ⟨hge, by omega⟩
          calc (A \ A').card ≤ (Finset.Ico j₀ (j₀ + 5)).card := Finset.card_le_card hsub5
            _ = 5 := by rw [Nat.card_Ico]; omega
        obtain ⟨ws', hws'_mem, hws'_pw, hws'_card⟩ := ih A' (by omega) hA'_sub
        refine ⟨(j₀ - 3) :: ws', ?_, ?_, ?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hmem
          · have : j₀ - 3 + 3 = j₀ := by omega
            rw [this]; exact hj₀_mem
          · exact (Finset.filter_subset _ _) (hws'_mem w hmem)
        · refine List.pairwise_cons.mpr ⟨?_, hws'_pw⟩
          intro w hw
          have hwA' := hws'_mem w hw
          have hw_ge : j₀ + 5 ≤ w + 3 := (mem_filter.mp hwA').2
          omega
        · rw [List.length_cons]
          have h1 := Finset.card_sdiff_add_card_inter A A'
          have h2 : A ∩ A' = A' := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
          rw [h2] at h1; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨[], by simp, List.Pairwise.nil, by simp⟩
  obtain ⟨ws, hws_mem, hws_pw, hws_card⟩ := hgreedy S_in.card S_in le_rfl (Subset.refl _)
  refine ⟨ws, ?_, hws_pw, by omega⟩
  intro w hw
  have hmem := mem_filter.mp (hws_mem w hw)
  exact ⟨by omega, hmem.1⟩

/-- Inductive contraction along a pairwise separated list of 5-digit windows. -/
private lemma norm_mrU2CarrySum_of_windows {M_max : ℕ} {γ Δ₀ : ℝ}
    (hM : 2 ≤ M_max) (hΔ₀ : 0 < Δ₀ ∧ Δ₀ ≤ 1 / 2) :
    ∀ (ws : List ℕ) (m : ℕ → ℕ) (R : ℕ),
      (∀ j, 2 ≤ m (j + 1) ∧ m (j + 1) ≤ M_max) →
      (∀ w ∈ ws, w + 5 ≤ R ∧ Δ₀ ≤ distInt (((m (w + 4) : ℝ) - 1) * γ)) →
      ws.Pairwise (fun a b => a + 5 ≤ b) →
      ∀ c, mrCarryValid c →
        ‖mrU2CarrySum m γ R c‖ ≤ (1 - 4 * Δ₀ ^ 2 / (M_max : ℝ) ^ 15) ^ ws.length := by
  intro ws
  have hbase_nonneg : 0 ≤ 1 - 4 * Δ₀ ^ 2 / (M_max : ℝ) ^ 15 := by
    have hM1 : (1 : ℝ) ≤ (M_max : ℝ) ^ 15 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ M_max))
    have hsq : 4 * Δ₀ ^ 2 ≤ 1 := by nlinarith
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  suffices hgen : ∀ n : ℕ, ∀ ws : List ℕ, ws.length = n →
      ∀ m : ℕ → ℕ, ∀ R : ℕ, (∀ j, 2 ≤ m (j + 1) ∧ m (j + 1) ≤ M_max) →
      (∀ w ∈ ws, w + 5 ≤ R ∧ Δ₀ ≤ distInt (((m (w + 4) : ℝ) - 1) * γ)) →
      ws.Pairwise (fun a b => a + 5 ≤ b) →
      ∀ c, mrCarryValid c →
        ‖mrU2CarrySum m γ R c‖ ≤ (1 - 4 * Δ₀ ^ 2 / (M_max : ℝ) ^ 15) ^ n by
    intro m R hbound hws hpw c hc
    exact hgen ws.length ws rfl m R hbound hws hpw c hc
  intro n
  induction n with
  | zero =>
    intro ws _ m R hbound _ _ c _
    simp [norm_mrU2CarrySum_le_one (fun j => (hbound j).1)]
  | succ n ih =>
    intro ws hlen_ws m R hbound hws hpw c hc
    cases ws with
    | nil => simp at hlen_ws
    | cons w₀ ws' =>
      have hws'_len : ws'.length = n := by simpa using hlen_ws
      have hw₀ : w₀ + 5 ≤ R ∧ Δ₀ ≤ distInt (((m (w₀ + 4) : ℝ) - 1) * γ) := hws w₀ List.mem_cons_self
      have hpw_cons := List.pairwise_cons.mp hpw
      have hm : ∀ j, 2 ≤ m (j + 1) := fun j => (hbound j).1
      -- Split R = w₀ + (5 + (R - (w₀ + 5)))
      have hR_eq : R = w₀ + (5 + (R - (w₀ + 5))) := by omega
      rw [hR_eq, pow_succ']
      -- First cross the gap w₀
      apply norm_mrU2CarrySum_gap_step hm γ w₀ (5 + (R - (w₀ + 5))) _ hc
      intro c₁ hc₁
      -- Now cross the 5-digit window at w₀ using mrShift m w₀
      have hbound1 : ∀ j, 2 ≤ mrShift m w₀ (j + 1) ∧ mrShift m w₀ (j + 1) ≤ M_max := fun j => hbound (w₀ + j)
      have hstep := norm_mrU2CarrySum_window5_step hbound1 γ (R - (w₀ + 5))
        (pow_nonneg hbase_nonneg n) ?_ hc₁
      · -- Compare distInt ((mrShift m w₀ 4 - 1) * γ) ≥ Δ₀
        have hshift4 : mrShift m w₀ 4 = m (w₀ + 4) := rfl
        rw [hshift4] at hstep
        have hdist_sq : Δ₀ ^ 2 ≤ (distInt (((m (w₀ + 4) : ℝ) - 1) * γ)) ^ 2 := by
          nlinarith [hΔ₀.1, hw₀.2]
        have hfac_le : 1 - 4 * (distInt (((m (w₀ + 4) : ℝ) - 1) * γ)) ^ 2 / (M_max : ℝ) ^ 15 ≤
            1 - 4 * Δ₀ ^ 2 / (M_max : ℝ) ^ 15 := by
          have hM15 : (0 : ℝ) < (M_max : ℝ) ^ 15 := by positivity
          have := div_le_div_of_nonneg_right (by linarith : 4 * Δ₀ ^ 2 ≤ 4 * (distInt (((m (w₀ + 4) : ℝ) - 1) * γ)) ^ 2) hM15.le
          linarith
        exact le_trans hstep (mul_le_mul_of_nonneg_right hfac_le (pow_nonneg hbase_nonneg n))
      · intro c₂ hc₂
        -- Apply IH to shifted windows ws'.map (· - (w₀ + 5)) on mrShift (mrShift m w₀) 5
        have hshift5 : mrShift (mrShift m w₀) 5 = mrShift m (w₀ + 5) := by
          ext j; simp [mrShift, ← add_assoc]
        rw [hshift5]
        set ws_sh := ws'.map (fun w => w - (w₀ + 5))
        have hlen : ws_sh.length = n := by rw [List.length_map, hws'_len]
        refine ih ws_sh hlen (mrShift m (w₀ + 5)) (R - (w₀ + 5)) (fun j => hbound (w₀ + 5 + j)) ?_ ?_ c₂ hc₂
        · intro u hu
          rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩
          have hw_ge : w₀ + 5 ≤ w := hpw_cons.1 w hw
          have hw_spec := hws w (List.mem_cons_of_mem w₀ hw)
          refine ⟨by omega, ?_⟩
          have heq : mrShift m (w₀ + 5) (w - (w₀ + 5) + 4) = m (w + 4) := by
            dsimp [mrShift]; congr 1; omega
          rw [heq]; exact hw_spec.2
        · rw [List.pairwise_map]
          refine List.Pairwise.imp_of_mem ?_ hpw_cons.2
          intro a b ha hb hab
          have ha_ge : w₀ + 5 ≤ a := hpw_cons.1 a ha
          have hb_ge : w₀ + 5 ≤ b := hpw_cons.1 b hb
          omega

/-- **Paper: D14 §7, Lemma `lem:mr_u2` (Mixed-radix cyclic `U^2`-uniformity)**:
For `2 ≤ m' (j + 1) ≤ M_max`, `R ≥ 5`, `B = mrQ m' R`, `ψ(x) = e(γ s_{m'}(x mod B))`,
`0 < Δ₀ ≤ 1/2`, `0 < δ₂ ≤ 1`: if
`#{0 ≤ j < R | distInt ((m' (j + 1) - 1) * γ) ≥ Δ₀} ≥ δ₂ * R`, then setting
`T := ⌊max 0 ((δ₂ * R - 4) / 5)⌋₊`:
1. `‖u2Norm4 B ψ‖ ≤ (1 - 4 * Δ₀^2 / M_max^15) ^ T`,
2. `∀ ξ < B, ‖fourierCoeff B ψ ξ‖ ≤ (1 - 4 * Δ₀^2 / M_max^15) ^ ((T : ℝ) / 4)`. -/
private theorem lem_mr_u2_1 {m' : ℕ → ℕ} {M_max R : ℕ} {γ Δ₀ δ₂ : ℝ}
    (hM : 2 ≤ M_max) (hbound : ∀ j, 2 ≤ m' (j + 1) ∧ m' (j + 1) ≤ M_max)
    (hΔ₀ : 0 < Δ₀ ∧ Δ₀ ≤ 1 / 2)
    (hgood : δ₂ * (R : ℝ) ≤ (((range R).filter (fun j => Δ₀ ≤ distInt (((m' (j + 1) : ℝ) - 1) * γ))).card : ℝ)) :
    let B := mrQ m' R
    let ψ : ℕ → ℂ := fun x => ePhase (γ * (mrSum m' (x % B) : ℝ))
    let T := ⌊(δ₂ * (R : ℝ) - 4) / 5⌋₊
    ‖u2Norm4 B ψ‖ ≤ (1 - 4 * Δ₀ ^ 2 / (M_max : ℝ) ^ 15) ^ T ∧
    ∀ ξ < B, ‖fourierCoeff B ψ ξ‖ ≤ (1 - 4 * Δ₀ ^ 2 / (M_max : ℝ) ^ 15) ^ ((T : ℝ) / 4) := by
  intro B ψ T
  have hm' : ∀ j, 2 ≤ m' (j + 1) := fun j => (hbound j).1
  set S := (range R).filter (fun j => Δ₀ ≤ distInt (((m' (j + 1) : ℝ) - 1) * γ))
  obtain ⟨ws, hws_mem, hws_pw, hws_card⟩ := exists_greedy_windows5 R S (Finset.filter_subset _ _)
  have hT_le : T ≤ ws.length := by
    by_cases hneg : δ₂ * (R : ℝ) - 4 ≤ 0
    · have : T = 0 := Nat.floor_eq_zero.mpr (by linarith)
      omega
    · push Not at hneg
      have h1 : (T : ℝ) ≤ (δ₂ * (R : ℝ) - 4) / 5 := Nat.floor_le (by linarith)
      have h2 : (S.card : ℝ) ≤ 5 * (ws.length : ℝ) + 4 := by exact_mod_cast hws_card
      have h3 : (T : ℝ) ≤ (ws.length : ℝ) := by linarith
      exact_mod_cast h3
  have hbase_nonneg : 0 ≤ 1 - 4 * Δ₀ ^ 2 / (M_max : ℝ) ^ 15 := by
    have hM1 : (1 : ℝ) ≤ (M_max : ℝ) ^ 15 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ M_max))
    have hsq : 4 * Δ₀ ^ 2 ≤ 1 := by nlinarith
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hbase_le1 : 1 - 4 * Δ₀ ^ 2 / (M_max : ℝ) ^ 15 ≤ 1 := by
    have : 0 ≤ 4 * Δ₀ ^ 2 / (M_max : ℝ) ^ 15 := by positivity
    linarith
  have hu2 : ‖u2Norm4 B ψ‖ ≤ (1 - 4 * Δ₀ ^ 2 / (M_max : ℝ) ^ 15) ^ T := by
    have hzero := mrU2CarrySum_zero_eq_u2Norm4 hm' γ R
    rw [← hzero]
    have hwin := norm_mrU2CarrySum_of_windows hM hΔ₀ ws m' R hbound
      (fun w hw => ⟨(hws_mem w hw).1, (mem_filter.mp (hws_mem w hw).2).2⟩) hws_pw
      (fun _ _ => 0) ⟨rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    exact le_trans hwin (pow_le_pow_of_le_one hbase_nonneg hbase_le1 hT_le)
  refine ⟨hu2, fun ξ hξ => ?_⟩
  have hB_pos : 0 < B := mrQ_pos hm' R
  have hfour := (fourier_pow_four_le_u2Norm4 hB_pos ψ).2 ξ hξ
  have hle4 : ‖fourierCoeff B ψ ξ‖ ^ 4 ≤ (1 - 4 * Δ₀ ^ 2 / (M_max : ℝ) ^ 15) ^ T :=
    le_trans hfour hu2
  have hpow4 : (‖fourierCoeff B ψ ξ‖ ^ 4) ^ ((1 : ℝ) / 4) = ‖fourierCoeff B ψ ξ‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  calc ‖fourierCoeff B ψ ξ‖
      = (‖fourierCoeff B ψ ξ‖ ^ 4) ^ ((1 : ℝ) / 4) := hpow4.symm
    _ ≤ ((1 - 4 * Δ₀ ^ 2 / (M_max : ℝ) ^ 15) ^ T) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) 4) hle4 (by norm_num)
    _ = (1 - 4 * Δ₀ ^ 2 / (M_max : ℝ) ^ 15) ^ ((T : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nonneg]; congr 1; ring

/-! ## 4. Zero-Indexed D14 §7 Interface, Fourier Inversion, and Exponential Sum Bounds -/

/-- Zero-indexed mixed-radix place value `M_K = ∏_{j < K} m j`. -/
def mrPlace (m : ℕ → ℕ) (K : ℕ) : ℕ := ∏ j ∈ range K, m j

lemma mrPlace_eq_prod (m : ℕ → ℕ) (K : ℕ) : mrPlace m K = ∏ j ∈ range K, m j := rfl

lemma mrPlace_pos {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (K : ℕ) : 0 < mrPlace m K :=
  Finset.prod_pos fun j _ => by have := hm j; omega

lemma mrPlace_add (m : ℕ → ℕ) (K₁ R : ℕ) :
    mrPlace m (K₁ + R) = mrPlace m K₁ * mrPlace (fun j => m (K₁ + j)) R := by
  simp only [mrPlace_eq_prod, Finset.prod_range_add]

private lemma mrQ_zero_eq_mrPlace (m : ℕ → ℕ) (K : ℕ) :
    mrQ (fun j => m (j - 1)) K = mrPlace m K := by
  induction K with
  | zero => rfl
  | succ k ih =>
    rw [mrQ, ih, mrPlace, mrPlace, Finset.prod_range_succ]; rfl

private lemma mrQ_shift_zero_eq_mrPlace (m : ℕ → ℕ) (K₁ R : ℕ) :
    mrQ (mrShift (fun j => m (j - 1)) K₁) R = mrPlace (fun j => m (K₁ + j)) R := by
  induction R with
  | zero => rfl
  | succ r ih =>
    rw [mrQ, ih, mrPlace, mrPlace, Finset.prod_range_succ]
    simp [mrShift]

/-- Zero-indexed mixed-radix sum of digits `s_m(n)`. -/
def mrSum0 (m : ℕ → ℕ) (n : ℕ) : ℕ := mrSum (fun j => m (j - 1)) n

/-- Zero-indexed truncated mixed-radix phase `Φ_K(n) = e(γ s_m(n mod M_K))`. -/
noncomputable def mrPhaseTrunc (m : ℕ → ℕ) (γ : ℝ) (K n : ℕ) : ℂ :=
  ePhase (γ * (mrSum0 m (n % mrPlace m K) : ℝ))

/-- **Paper: D14 §7, Definition `def:mr_balanced` (`(δ₁, δ₂, Δ₀, J₀)`-balanced mixed-radix pair)**:
Zero-indexed convention matching D14 §7 directly (`m_j` for `j ≥ 0`). -/
structure IsMRBalanced (m : ℕ → ℕ) (γ : ℝ) (M_max : ℕ) (δ₁ δ₂ Δ₀ : ℝ) (J₀ : ℕ) : Prop where
  hM_max : 2 ≤ M_max
  hδ₁_pos : 0 < δ₁
  hδ₁_le : δ₁ ≤ 1
  hδ₂_pos : 0 < δ₂
  hδ₂_le : δ₂ ≤ 1
  hΔ₀_pos : 0 < Δ₀
  hΔ₀_le : Δ₀ ≤ 1 / 2
  hJ₀ : 0 < J₀
  hm_lo : ∀ j, 2 ≤ m j
  hm_hi : ∀ j, m j ≤ M_max
  hH1 : ∀ J : ℕ, J₀ ≤ J → ∀ p : ℕ, p.Prime → (∃ j, p ∣ m j) →
    δ₁ * (J : ℝ) ≤ (((range J).filter (fun j => p ∣ m j)).card : ℝ)
  hH2 : ∀ K : ℕ, J₀ ≤ K →
    δ₂ * (mrDelta δ₁ M_max K : ℝ) ≤
      (((Ico K (K + mrDelta δ₁ M_max K)).filter (fun j => Δ₀ ≤ distInt (((m j : ℝ) - 1) * γ))).card : ℝ)

/-- Rankin Euler product constant `∏_{p ≤ M_max prime} (1 - p^{-1/2})⁻¹`. -/
noncomputable def rankinEulerConst (M_max : ℕ) : ℝ :=
  ∏ p ∈ (range (M_max + 1)).filter Nat.Prime, (1 - (p : ℝ) ^ (-(1 : ℝ) / 2))⁻¹

lemma rankinEulerConst_pos (M_max : ℕ) : 0 < rankinEulerConst M_max := by
  unfold rankinEulerConst
  refine Finset.prod_pos fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
  have hlt1 : (p : ℝ) ^ (-(1 : ℝ) / 2) < 1 := by
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by linarith)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by norm_num))
  exact inv_pos.mpr (by linarith)

/-- Discrete Fourier inversion on `ℤ / B ℤ`. -/
lemma fourier_inversion_mod {B : ℕ} (hB : 0 < B) (Φ : ℕ → ℂ) (x : ℕ) :
    ∑ ξ ∈ range B, fourierCoeff B Φ ξ * ePhase (((ξ * x : ℕ) : ℝ) / (B : ℝ)) = Φ (x % B) := by
  have hB_ne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  unfold D14TwoMultU2.fourierCoeff
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ n ∈ range B,
      ∑ ξ ∈ range B, (1 / (B : ℂ)) * (Φ n * ePhase (-(((ξ * n : ℕ) : ℝ) / (B : ℝ)))) *
        ePhase (((ξ * x : ℕ) : ℝ) / (B : ℝ)) =
      if n = x % B then Φ n else 0 := by
    intro n hn
    have hpull : ∑ ξ ∈ range B, (1 / (B : ℂ)) * (Φ n * ePhase (-(((ξ * n : ℕ) : ℝ) / (B : ℝ)))) *
          ePhase (((ξ * x : ℕ) : ℝ) / (B : ℝ)) =
        (Φ n / (B : ℂ)) * ∑ ξ ∈ range B, ePhase ((((x : ℤ) - (n : ℤ) : ℤ) : ℝ) * (ξ : ℝ) / (B : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [mul_assoc, mul_assoc, ← ePhase_add]
      have hexp : -(((ξ * n : ℕ) : ℝ) / (B : ℝ)) + ((ξ * x : ℕ) : ℝ) / (B : ℝ) =
          ((((x : ℤ) - (n : ℤ) : ℤ) : ℝ) * (ξ : ℝ)) / (B : ℝ) := by
        push_cast; ring
      rw [hexp]; ring
    rw [hpull, sum_ePhase_div_eq B hB ((x : ℤ) - (n : ℤ))]
    have hdvd_iff : (B : ℤ) ∣ ((x : ℤ) - (n : ℤ)) ↔ n = x % B := by
      have hn_lt : n < B := mem_range.mp hn
      constructor
      · rintro ⟨q, hq⟩
        have hmod : (x : ℤ) % (B : ℤ) = (n : ℤ) % (B : ℤ) := by
          have h1 : (x : ℤ) = (n : ℤ) + (B : ℤ) * q := by linarith
          rw [h1, Int.add_mul_emod_self_left]
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg n) (Int.ofNat_lt.mpr hn_lt)] at hmod
        have h2 : ((x % B : ℕ) : ℤ) = (n : ℤ) := by rw [Int.natCast_emod]; exact hmod
        exact_mod_cast h2.symm
      · intro h; subst h
        refine ⟨(x / B : ℕ), ?_⟩
        have := Nat.div_add_mod x B; omega
    split_ifs with h1 h2
    · field_simp [hB_ne]
    · exact absurd (hdvd_iff.mp h1) h2
    · exact absurd (hdvd_iff.mpr (by assumption)) h1
    · simp
  simp_rw [neg_div]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [Nat.mod_lt x hB]

/-- Geometric series exponential sum bound on `Ico lo hi`. -/
lemma norm_sum_ePhase_Ico_le (lo hi : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Ico lo hi, ePhase (θ * (n : ℝ))‖ ≤
      if distInt θ = 0 then ((Ico lo hi).card : ℝ)
      else min ((Ico lo hi).card : ℝ) (1 / (2 * distInt θ)) := by
  have htriv : ‖∑ n ∈ Ico lo hi, ePhase (θ * (n : ℝ))‖ ≤ ((Ico lo hi).card : ℝ) := by
    calc ‖∑ n ∈ Ico lo hi, ePhase (θ * (n : ℝ))‖
        ≤ ∑ _n ∈ Ico lo hi, (1 : ℝ) :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => (ePhase_norm _).le)
      _ = ((Ico lo hi).card : ℝ) := by simp
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    by_cases hle : hi ≤ lo
    · have hempty : Ico lo hi = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hempty, Finset.sum_empty, norm_zero]
      exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (distInt_nonneg θ))
    · push Not at hle
      have hd_pos : 0 < distInt θ := lt_of_le_of_ne (distInt_nonneg θ) (Ne.symm h0)
      -- Lower bound ‖ePhase θ - 1‖ ≥ 4 * distInt θ
      have hdenom_lb : 4 * distInt θ ≤ ‖ePhase θ - 1‖ := by
        set t := θ - (round θ : ℝ)
        have ht_abs : |t| = distInt θ := rfl
        have ht_le : |t| ≤ 1 / 2 := abs_sub_round θ
        have heq_t : ePhase θ = ePhase t := by
          have : θ = t + ((round θ : ℤ) : ℝ) := by dsimp [t]; ring
          rw [this, ePhase_add, ePhase_int, mul_one]
        rw [heq_t]
        have hnorm_eq : ‖ePhase t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
          unfold ePhase
          have h1 : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1 =
              Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
                (Complex.exp (Real.pi * Complex.I * (t : ℂ)) - Complex.exp (-(Real.pi * Complex.I * (t : ℂ)))) := by
            rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
            congr 2; ring
          rw [h1, norm_mul]
          have hunit : ‖Complex.exp (Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
            rw [show (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [hunit, one_mul]
          have hsin : Complex.exp (Real.pi * Complex.I * (t : ℂ)) - Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) =
              2 * Complex.I * ((Real.sin (Real.pi * t) : ℝ) : ℂ) := by
            rw [show (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
                show -(((Real.pi * t : ℝ) : ℂ) * Complex.I) = -(((Real.pi * t : ℝ) : ℂ) * Complex.I) from rfl,
                Complex.exp_mul_I, Complex.exp_neg, ← Complex.exp_neg]
            have hneg : Complex.exp (-(((Real.pi * t : ℝ) : ℂ) * Complex.I)) =
                Complex.cos ((Real.pi * t : ℝ) : ℂ) - Complex.sin ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
              rw [show -(((Real.pi * t : ℝ) : ℂ) * Complex.I) = ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
              ring
            rw [hneg, Complex.ofReal_sin]; ring
          rw [hsin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm_eq]
        have hsin_ge : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
          have habs_sin : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
            rcases le_total 0 t with ht0 | ht0
            · rw [abs_of_nonneg ht0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, abs_of_nonneg ht0]))]
            · rw [abs_of_nonpos ht0, mul_neg, Real.sin_neg]
              have hsn : Real.sin (Real.pi * t) ≤ 0 := by
                have h1 : 0 ≤ Real.sin (Real.pi * (-t)) :=
                  Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, abs_of_nonpos ht0])
                rw [mul_neg, Real.sin_neg] at h1; linarith
              rw [abs_of_nonpos hsn]
          rw [habs_sin]
          have hmul := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |t|) (by nlinarith [Real.pi_pos] : Real.pi * |t| ≤ Real.pi / 2)
          have hcancel : (2 / Real.pi) * (Real.pi * |t|) = 2 * |t| := by field_simp [Real.pi_ne_zero]
          linarith
        linarith
      have hdenom_pos : 0 < ‖ePhase θ - 1‖ := by linarith
      have htele : (ePhase θ - 1) * ∑ n ∈ Ico lo hi, ePhase (θ * (n : ℝ)) =
          ePhase (θ * (hi : ℝ)) - ePhase (θ * (lo : ℝ)) := by
        rw [Finset.mul_sum]
        have hstep : ∀ n : ℕ, (ePhase θ - 1) * ePhase (θ * (n : ℝ)) =
            ePhase (θ * ((n + 1 : ℕ) : ℝ)) - ePhase (θ * (n : ℝ)) := fun n => by
          rw [sub_mul, one_mul, ← ePhase_add]; congr 2; push_cast; ring
        rw [Finset.sum_congr rfl fun n _ => hstep n]
        exact Finset.sum_Ico_sub (f := fun n => ePhase (θ * (n : ℝ))) hle.le
      have hnum_le : ‖ePhase (θ * (hi : ℝ)) - ePhase (θ * (lo : ℝ))‖ ≤ 2 := by
        calc _ ≤ ‖ePhase (θ * (hi : ℝ))‖ + ‖ePhase (θ * (lo : ℝ))‖ := norm_sub_le _ _
          _ = 2 := by rw [ePhase_norm, ePhase_norm]; norm_num
      have hprod_le : ‖ePhase θ - 1‖ * ‖∑ n ∈ Ico lo hi, ePhase (θ * (n : ℝ))‖ ≤ 2 := by
        rw [← norm_mul, htele]; exact hnum_le
      have hbd1 : ‖∑ n ∈ Ico lo hi, ePhase (θ * (n : ℝ))‖ ≤ 2 / ‖ePhase θ - 1‖ :=
        (le_div_iff₀' hdenom_pos).mpr hprod_le
      have hbd2 : 2 / ‖ePhase θ - 1‖ ≤ 1 / (2 * distInt θ) := by
        rw [div_le_div_iff₀ hdenom_pos (by positivity)]; linarith
      exact le_trans hbd1 hbd2

/-- **Paper: D14 §7, Equation `eq:mr_divisibility` (`B₂ ∣ B₁`)** (0-indexed). -/
theorem mr_divisibility {m : ℕ → ℕ} {γ : ℝ} {M_max : ℕ} {δ₁ δ₂ Δ₀ : ℝ} {J₀ : ℕ}
    (hb : IsMRBalanced m γ M_max δ₁ δ₂ Δ₀ J₀) {K₁ : ℕ} (hK₁ : J₀ ≤ K₁) :
    (mrPlace m (K₁ + mrDelta δ₁ M_max K₁) / mrPlace m K₁) ∣ mrPlace m K₁ := by
  let m1 : ℕ → ℕ := fun j => m (j - 1)
  have hb1 : mrBalanced m1 M_max γ δ₁ δ₂ Δ₀ J₀ := {
    hM := hb.hM_max
    hbound := fun j => ⟨hb.hm_lo j, hb.hm_hi j⟩
    hδ₁ := ⟨hb.hδ₁_pos, hb.hδ₁_le⟩
    hδ₂ := ⟨hb.hδ₂_pos, hb.hδ₂_le⟩
    hΔ₀ := ⟨hb.hΔ₀_pos, hb.hΔ₀_le⟩
    hJ₀ := hb.hJ₀
    hH1 := fun J hJ p hp hex => hb.hH1 J hJ p hp (by rcases hex with ⟨j, hj⟩; exact ⟨j, hj⟩)
    hH2 := fun K hK => by
      have h2 := hb.hH2 K hK
      have hbij : ((Ico K (K + mrDelta δ₁ M_max K)).filter
            (fun j => Δ₀ ≤ distInt (((m j : ℝ) - 1) * γ))).card =
          ((range (mrDelta δ₁ M_max K)).filter
            (fun r => Δ₀ ≤ distInt (((m1 (K + r + 1) : ℝ) - 1) * γ))).card := by
        refine Finset.card_bij (fun j _ => j - K) ?_ ?_ ?_
        · intro j hj; rw [mem_filter, mem_Ico] at hj; rw [mem_filter, mem_range]
          refine ⟨by omega, ?_⟩
          dsimp [m1]; rw [Nat.add_sub_of_le hj.1.1]; exact hj.2
        · intro a ha b hb' heq
          have ha1 := (mem_Ico.mp (mem_filter.mp ha).1).1
          have hb1' := (mem_Ico.mp (mem_filter.mp hb').1).1
          omega
        · intro r hr; rw [mem_filter, mem_range] at hr
          refine ⟨K + r, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
          dsimp [m1] at hr; simpa using hr.2
      simpa only [hbij] using h2
  }
  have hdvd := mr_balanced_divisibility_1 hb1 hK₁
  have hQ1 : mrQ m1 K₁ = mrPlace m K₁ := mrQ_zero_eq_mrPlace m K₁
  have hQ2 : mrQ (mrShift m1 K₁) (mrDelta δ₁ M_max K₁) =
      mrPlace m (K₁ + mrDelta δ₁ M_max K₁) / mrPlace m K₁ := by
    have hadd := mrPlace_add m K₁ (mrDelta δ₁ M_max K₁)
    rw [hadd, Nat.mul_div_cancel_left _ (mrPlace_pos hb.hm_lo K₁)]
    exact mrQ_shift_zero_eq_mrPlace m K₁ (mrDelta δ₁ M_max K₁)
  rwa [hQ1, hQ2] at hdvd

/-- **Paper: D14 §7, Lemma `lem:mr_prelim`(a)** (integer interval `[a, a + L)`). -/
theorem lem_mr_prelim_a {M_max M : ℕ} {Y : ℝ}
    (hM : 2 ≤ M_max) (hM_pos : 0 < M)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ M_max)
    (a : ℤ) (hY : 1 ≤ Y) {L : ℕ} :
    (((Finset.Ico a (a + (L : ℤ))).filter (fun x => Y < (Nat.gcd x.natAbs M : ℝ))).card : ℝ) ≤
      ((M_max : ℝ) ^ (1 / 2 : ℝ) * rankinEulerConst M_max) *
        ((L : ℝ) * Y ^ (-(1 / 2 : ℝ)) + Y ^ (1 / 2 : ℝ)) := by
  -- Shift interval by a multiple of M so it starts at a nonnegative integer a₀
  set k : ℕ := Int.natAbs a
  set a₀ : ℕ := (a + (k : ℤ) * (M : ℤ)).toNat
  have ha₀_nn : 0 ≤ a + (k : ℤ) * (M : ℤ) := by
    have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM_pos
    have hk : -a ≤ (k : ℤ) := by dsimp [k]; omega
    nlinarith [Int.natCast_nonneg k]
  have ha₀_eq : (a₀ : ℤ) = a + (k : ℤ) * (M : ℤ) := Int.toNat_of_nonneg ha₀_nn
  have hbij : ((Finset.Ico a (a + (L : ℤ))).filter (fun x => Y < (Nat.gcd x.natAbs M : ℝ))).card =
      ((Finset.Ico a₀ (a₀ + L)).filter (fun x => Y < (Nat.gcd x M : ℝ))).card := by
    refine Finset.card_bij (fun x _ => (x + (k : ℤ) * (M : ℤ)).toNat) ?_ ?_ ?_
    · intro x hx; rw [mem_filter, mem_Ico] at hx; rw [mem_filter, mem_Ico]
      have hx_nn : 0 ≤ x + (k : ℤ) * (M : ℤ) := by linarith
      have hgcd : Nat.gcd (x + (k : ℤ) * (M : ℤ)).toNat M = Nat.gcd x.natAbs M := by
        have h2 : (x + (k : ℤ) * (M : ℤ)).natAbs = (x + (k : ℤ) * (M : ℤ)).toNat := by omega
        rw [← h2]
        have hmod : Int.gcd (x + (k : ℤ) * (M : ℤ)) (M : ℤ) = Int.gcd x (M : ℤ) := by
          rw [← Int.gcd_emod, Int.add_mul_emod_self_right, Int.gcd_emod]
        simpa [Int.gcd] using hmod
      refine ⟨⟨by omega, by omega⟩, by rw [hgcd]; exact hx.2⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (mem_Ico.mp (mem_filter.mp hx₁).1).1
      have h2 := (mem_Ico.mp (mem_filter.mp hx₂).1).1
      omega
    · intro y hy; rw [mem_filter, mem_Ico] at hy
      refine ⟨(y : ℤ) - (k : ℤ) * (M : ℤ), mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      have hgcd : Nat.gcd ((y : ℤ) - (k : ℤ) * (M : ℤ)).natAbs M = Nat.gcd y M := by
        have hmod : Int.gcd ((y : ℤ) - (k : ℤ) * (M : ℤ)) (M : ℤ) = Int.gcd (y : ℤ) (M : ℤ) := by
          rw [← Int.gcd_emod, sub_eq_add_neg, ← neg_mul, Int.add_mul_emod_self_right, Int.gcd_emod]
        simpa [Int.gcd] using hmod
      rw [hgcd]; exact hy.2
  rw [hbij]
  have hnat := lem_mr_prelim_a_nat (a := a₀) (N := L) hM hM_pos hsmooth hY
  have hM_half : (1 : ℝ) ≤ (M_max : ℝ) ^ (1 / 2 : ℝ) := by
    have hM1 : (1 : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast (by omega : 1 ≤ M_max)
    exact Real.one_le_rpow hM1 (by norm_num)
  have hC_pos : 0 < rankinEulerConst M_max := rankinEulerConst_pos M_max
  have h1 : (L : ℝ) * Y ^ (-(1 / 2 : ℝ)) ≤ (M_max : ℝ) ^ (1 / 2 : ℝ) * ((L : ℝ) * Y ^ (-(1 / 2 : ℝ))) := by
    have hnn : 0 ≤ (L : ℝ) * Y ^ (-(1 / 2 : ℝ)) := by positivity
    nlinarith
  calc (((Finset.Ico a₀ (a₀ + L)).filter (fun x => Y < (Nat.gcd x M : ℝ))).card : ℝ)
      ≤ rankinEulerConst M_max * ((L : ℝ) * Y ^ (-(1 : ℝ) / 2) + (M_max : ℝ) ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)) := hnat
    _ ≤ ((M_max : ℝ) ^ (1 / 2 : ℝ) * rankinEulerConst M_max) *
        ((L : ℝ) * Y ^ (-(1 / 2 : ℝ)) + Y ^ (1 / 2 : ℝ)) := by
        have hneg : -(1 : ℝ) / 2 = -(1 / 2 : ℝ) := by ring
        rw [hneg]
        nlinarith

/-- **Paper: D14 §7, Lemma `lem:mr_prelim`(b)** (0-indexed). -/
theorem lem_mr_prelim_b {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (γ : ℝ)
    {K m_mul h N₀ : ℕ} (hm_mul : 1 ≤ m_mul) (hh : 1 ≤ h) (_hN₀ : 1 ≤ N₀) :
    let L := mrPlace m K
    (((Finset.Icc N₀ (2 * N₀)).filter (fun n =>
      ePhase (γ * (((mrSum0 m (m_mul * (n + h)) : ℤ) - (mrSum0 m (m_mul * n) : ℤ) : ℤ) : ℝ)) ≠
        mrPhaseTrunc m γ K (m_mul * (n + h)) * starRingEnd ℂ (mrPhaseTrunc m γ K (m_mul * n)))).card : ℝ) ≤
      (h : ℝ) * ((m_mul : ℝ) * ((N₀ : ℝ) + (h : ℝ)) / (L : ℝ) + 1) := by
  intro L
  let m1 : ℕ → ℕ := fun j => m (j - 1)
  have hpre := lem_mr_prelim_b_1 (m := m1) hm γ (K := K) (d_mult := m_mul) (h := h) (N₀ := N₀) hm_mul hh
  have hL_eq : mrQ m1 K = L := mrQ_zero_eq_mrPlace m K
  have hPhi_eq : ∀ x, PhiK m1 γ K x = mrPhaseTrunc m γ K x := fun x => by
    simp [PhiK, mrPhaseTrunc, mrSum0, m1, hL_eq, L]
  have hnat : ((Finset.Icc N₀ (2 * N₀)).filter (fun n =>
      ePhase (γ * (((mrSum0 m (m_mul * (n + h)) : ℤ) - (mrSum0 m (m_mul * n) : ℤ) : ℤ) : ℝ)) ≠
        mrPhaseTrunc m γ K (m_mul * (n + h)) * starRingEnd ℂ (mrPhaseTrunc m γ K (m_mul * n)))).card ≤
      h * (m_mul * (N₀ + h) / L + 1) := by
    have hflt : (Finset.Icc N₀ (2 * N₀)).filter (fun n =>
        ePhase (γ * (((mrSum0 m (m_mul * (n + h)) : ℤ) - (mrSum0 m (m_mul * n) : ℤ) : ℤ) : ℝ)) ≠
          mrPhaseTrunc m γ K (m_mul * (n + h)) * starRingEnd ℂ (mrPhaseTrunc m γ K (m_mul * n))) =
      (Finset.Icc N₀ (2 * N₀)).filter (fun n =>
        ePhase (γ * (((mrSum m1 (m_mul * (n + h)) : ℤ) - (mrSum m1 (m_mul * n) : ℤ) : ℤ) : ℝ)) ≠
          PhiK m1 γ K (m_mul * (n + h)) * starRingEnd ℂ (PhiK m1 γ K (m_mul * n))) := by
      ext n; simp only [Finset.mem_filter, hPhi_eq]; rfl
    rw [hflt, ← hL_eq]; exact hpre
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast mrPlace_pos hm K
  have hdiv : ((m_mul * (N₀ + h) / L : ℕ) : ℝ) ≤ (m_mul : ℝ) * ((N₀ : ℝ) + (h : ℝ)) / (L : ℝ) := by
    rw [le_div_iff₀ hL_pos]
    exact_mod_cast Nat.div_mul_le_self (m_mul * (N₀ + h)) L
  calc (((Finset.Icc N₀ (2 * N₀)).filter (fun n =>
        ePhase (γ * (((mrSum0 m (m_mul * (n + h)) : ℤ) - (mrSum0 m (m_mul * n) : ℤ) : ℤ) : ℝ)) ≠
          mrPhaseTrunc m γ K (m_mul * (n + h)) * starRingEnd ℂ (mrPhaseTrunc m γ K (m_mul * n)))).card : ℝ)
      ≤ ((h * (m_mul * (N₀ + h) / L + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (h : ℝ) * (((m_mul * (N₀ + h) / L : ℕ) : ℝ) + 1) := by push_cast; ring
    _ ≤ (h : ℝ) * ((m_mul : ℝ) * ((N₀ : ℝ) + (h : ℝ)) / (L : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg h)

/-- **Paper: D14 §7, Lemma `lem:mr_u2`** (0-indexed window `[K₁, K₂)`). -/
theorem lem_mr_u2 {m : ℕ → ℕ} {M_max K₁ K₂ : ℕ} {γ Δ₀ δ₂ : ℝ}
    (hm_lo : ∀ j, 2 ≤ m j) (hm_hi : ∀ j, m j ≤ M_max)
    (_hR : 5 ≤ K₂ - K₁) (hΔ₀_nn : 0 ≤ Δ₀) (hΔ₀_le : Δ₀ ≤ 1 / 2)
    (hgood : δ₂ * ((K₂ - K₁ : ℕ) : ℝ) ≤
      (((range (K₂ - K₁)).filter (fun j => Δ₀ ≤ distInt (((m (K₁ + j) : ℝ) - 1) * γ))).card : ℝ)) :
    let B := mrPlace (fun j => m (K₁ + j)) (K₂ - K₁)
    let ψ : ℕ → ℂ := fun x => ePhase (γ * (mrSum0 (fun j => m (K₁ + j)) (x % B) : ℝ))
    let T := ⌊(δ₂ * ((K₂ - K₁ : ℕ) : ℝ) - 4) / 5⌋₊
    ‖u2Norm4 B ψ‖ ≤ (1 - 4 * Δ₀ ^ 2 / (M_max : ℝ) ^ 15) ^ T ∧
    ∀ ξ < B, ‖fourierCoeff B ψ ξ‖ ≤ (1 - 4 * Δ₀ ^ 2 / (M_max : ℝ) ^ 15) ^ ((T : ℝ) / 4) := by
  intro B ψ T
  have hM : 2 ≤ M_max := le_trans (hm_lo 0) (hm_hi 0)
  rcases eq_or_lt_of_le hΔ₀_nn with rfl | hΔ₀_pos
  · simp only [sq, mul_zero, zero_div, sub_zero, one_pow, Real.one_rpow]
    have hB_pos : 0 < B := mrPlace_pos (fun j => hm_lo (K₁ + j)) (K₂ - K₁)
    have hu2_1 : ‖u2Norm4 B ψ‖ ≤ 1 := by
      let m' : ℕ → ℕ := fun j => m (K₁ + (j - 1))
      have h1 := norm_mrU2CarrySum_le_one (m := m') (fun j => hm_lo (K₁ + j)) γ (K₂ - K₁) (fun _ _ => 0)
      rw [mrU2CarrySum_zero_eq_u2Norm4 (fun j => hm_lo (K₁ + j)) γ (K₂ - K₁)] at h1
      have hQ_eq : mrQ m' (K₂ - K₁) = B := mrQ_zero_eq_mrPlace (fun j => m (K₁ + j)) (K₂ - K₁)
      simpa only [hQ_eq, ψ, mrSum0, m'] using h1
    refine ⟨hu2_1, fun ξ hξ => ?_⟩
    have hfour := (fourier_pow_four_le_u2Norm4 hB_pos ψ).2 ξ hξ
    have hle4 : ‖fourierCoeff B ψ ξ‖ ^ 4 ≤ 1 := le_trans hfour hu2_1
    have hpow4 : (‖fourierCoeff B ψ ξ‖ ^ 4) ^ ((1 : ℝ) / 4) = ‖fourierCoeff B ψ ξ‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    calc ‖fourierCoeff B ψ ξ‖ = (‖fourierCoeff B ψ ξ‖ ^ 4) ^ ((1 : ℝ) / 4) := hpow4.symm
      _ ≤ (1 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) 4) hle4 (by norm_num)
      _ = 1 := Real.one_rpow _
  · let m' : ℕ → ℕ := fun j => m (K₁ + (j - 1))
    have hres := lem_mr_u2_1 (m' := m') (M_max := M_max) (R := K₂ - K₁) (γ := γ) (Δ₀ := Δ₀) (δ₂ := δ₂)
      hM (fun j => ⟨hm_lo (K₁ + j), hm_hi (K₁ + j)⟩) ⟨hΔ₀_pos, hΔ₀_le⟩ hgood
    have hQ_eq : mrQ m' (K₂ - K₁) = B := mrQ_zero_eq_mrPlace (fun j => m (K₁ + j)) (K₂ - K₁)
    simpa only [hQ_eq, ψ, mrSum0, m', T] using hres

/-! ## 5. Asymmetric Half-Scale `U^2`-Decoupling (`lem:mr_halfscale`) -/

private lemma parseval_inv_mod {B : ℕ} (hB : 0 < B) (A : ℕ → ℂ) :
    (1 / (B : ℝ)) * ∑ y ∈ range B, ‖∑ r ∈ range B, A r * ePhase (((r * y : ℕ) : ℝ) / (B : ℝ))‖ ^ 2 =
      ∑ r ∈ range B, ‖A r‖ ^ 2 := by
  have hB_ne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hC : (((1 / (B : ℝ)) * ∑ y ∈ range B, ‖∑ r ∈ range B, A r * ePhase (((r * y : ℕ) : ℝ) / (B : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ((∑ r ∈ range B, ‖A r‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
        Complex.ofReal_sum, Complex.ofReal_sum]
    have hsq : ∀ y ∈ range B, ((‖∑ r ∈ range B, A r * ePhase (((r * y : ℕ) : ℝ) / (B : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ r₁ ∈ range B, ∑ r₂ ∈ range B,
          A r₁ * starRingEnd ℂ (A r₂) * ePhase ((((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * (y : ℝ) / (B : ℝ)) := by
      intro y _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [map_mul, ePhase_conj]
      have hrew : A r₁ * ePhase (((r₁ * y : ℕ) : ℝ) / (B : ℝ)) *
          (starRingEnd ℂ (A r₂) * ePhase (-(((r₂ * y : ℕ) : ℝ) / (B : ℝ)))) =
          A r₁ * starRingEnd ℂ (A r₂) *
            (ePhase (((r₁ * y : ℕ) : ℝ) / (B : ℝ)) * ePhase (-(((r₂ * y : ℕ) : ℝ) / (B : ℝ)))) := by ring
      rw [hrew, ← ePhase_add]; congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    have hswap : ∑ r₁ ∈ range B, ∑ y ∈ range B, ∑ r₂ ∈ range B,
          A r₁ * starRingEnd ℂ (A r₂) * ePhase ((((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * (y : ℝ) / (B : ℝ)) =
        ∑ r₁ ∈ range B, ∑ r₂ ∈ range B,
          A r₁ * starRingEnd ℂ (A r₂) * ∑ y ∈ range B, ePhase ((((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * (y : ℝ) / (B : ℝ)) := by
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ => by rw [← Finset.mul_sum]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
    have hinner : ∀ r₂ ∈ range B,
        A r₁ * starRingEnd ℂ (A r₂) * ∑ y ∈ range B, ePhase ((((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * (y : ℝ) / (B : ℝ)) =
        if r₂ = r₁ then (B : ℂ) * ((‖A r₁‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro r₂ hr₂
      rw [sum_ePhase_div_eq B hB ((r₁ : ℤ) - (r₂ : ℤ))]
      have hr1 := mem_range.mp hr₁; have hr2 := mem_range.mp hr₂
      have hdvd : (B : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) ↔ r₂ = r₁ := by
        constructor
        · rintro ⟨q, hq⟩
          have hq0 : q = 0 := by
            by_contra hne; have : 1 ≤ |q| := Int.one_le_abs hne
            have hlt : |(r₁ : ℤ) - (r₂ : ℤ)| < (B : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
            rw [hq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < B)] at hlt; nlinarith
          rw [hq0, mul_zero] at hq; omega
        · intro h; subst h; simp
      simp only [hdvd]
      split_ifs with h1
      · subst h1; rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring
      · simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp [hr₁]; field_simp [hB_ne]
  exact Complex.ofReal_injective hC

private lemma parseval_fourier_sq {B : ℕ} (hB : 0 < B) (F : ℕ → ℂ) :
    ∑ r ∈ range B, ‖fourierCoeff B F r‖ ^ 2 = (1 / (B : ℝ)) * ∑ y ∈ range B, ‖F y‖ ^ 2 := by
  rw [← parseval_inv_mod hB (fourierCoeff B F)]
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [fourier_inversion_mod hB F y, Nat.mod_eq_of_lt (mem_range.mp hy)]

private lemma harmonic_le_one_add_log_lem {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 : 1 - ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
      have h2 := Real.add_one_le_exp (-(1 / ((k + 1 : ℕ) : ℝ)))
      have h3 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((k + 1 : ℕ) : ℝ))) := by linarith
      have h4 := Real.log_le_log (by positivity) h3
      rw [Real.log_exp, Real.log_div hk_pos.ne' (by positivity)] at h4; linarith
    linarith

set_option maxHeartbeats 800000 in
private lemma dirichlet_l1_Ico_B2 {B₂ : ℕ} (hB₂ : 2 ≤ B₂) (a : ℕ) (φ : ℝ) {lo hi : ℕ}
    (hlen : (Ico lo hi).card ≤ 2 * B₂) :
    ∑ k ∈ range B₂, ‖∑ m₁ ∈ Ico lo hi, ePhase ((φ + (a : ℝ) * (k : ℝ) / (B₂ : ℝ)) * (m₁ : ℝ))‖ ≤
      12 * (Nat.gcd a B₂ : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ)) := by
  have hB : 0 < B₂ := by omega
  set d := Nat.gcd a B₂
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a hB
  set B' := B₂ / d
  have hB'_pos : 0 < B' := Nat.div_pos (Nat.le_of_dvd hB (Nat.gcd_dvd_right a B₂)) hd_pos
  have hdB' : d * B' = B₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a B₂)
  set a' := a / d
  have hcop : Nat.Coprime a' B' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hterm_per : ∀ k : ℕ,
      ‖∑ n ∈ Ico lo hi, ePhase ((φ + (a : ℝ) * (k : ℝ) / (B₂ : ℝ)) * (n : ℝ))‖ =
      ‖∑ n ∈ Ico lo hi, ePhase ((φ + (((a' * k) % B' : ℕ) : ℝ) / (B' : ℝ)) * (n : ℝ))‖ := by
    intro k
    have hfrac : (a : ℝ) * (k : ℝ) / (B₂ : ℝ) = (a' : ℝ) * (k : ℝ) / (B' : ℝ) := by
      have ha : (a : ℝ) = (d : ℝ) * (a' : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left a B₂)).symm
      have hB_r : (B₂ : ℝ) = (d : ℝ) * (B' : ℝ) := by exact_mod_cast hdB'.symm
      rw [ha, hB_r]; field_simp [show (d : ℝ) ≠ 0 by positivity, show (B' : ℝ) ≠ 0 by positivity]
    rw [hfrac]; congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have hdm := Nat.div_add_mod (a' * k) B'
    have hshift : (φ + (a' : ℝ) * (k : ℝ) / (B' : ℝ)) * (n : ℝ) =
        (φ + (((a' * k) % B' : ℕ) : ℝ) / (B' : ℝ)) * (n : ℝ) +
          (((((a' * k) / B') * n : ℕ) : ℤ) : ℝ) := by
      have h1 : (a' : ℝ) * (k : ℝ) = (B' : ℝ) * (((a' * k) / B' : ℕ) : ℝ) + (((a' * k) % B' : ℕ) : ℝ) := by
        exact_mod_cast hdm.symm
      have hq_r : (((((a' * k) / B') * n : ℕ) : ℤ) : ℝ) = (((a' * k) / B' : ℕ) : ℝ) * (n : ℝ) := by
        rw [Int.cast_natCast, Nat.cast_mul]
      rw [hq_r, h1]; field_simp [show (B' : ℝ) ≠ 0 by positivity]; ring
    rw [hshift, ePhase_add, ePhase_int, mul_one]
  simp_rw [hterm_per]
  have hsum_fold : ∑ k ∈ range B₂,
      ‖∑ n ∈ Ico lo hi, ePhase ((φ + (((a' * k) % B' : ℕ) : ℝ) / (B' : ℝ)) * (n : ℝ))‖ =
      (d : ℝ) * ∑ j ∈ range B',
        ‖∑ n ∈ Ico lo hi, ePhase ((φ + (j : ℝ) / (B' : ℝ)) * (n : ℝ))‖ := by
    have hfib : ∀ j ∈ range B', ((range B₂).filter (fun k => (a' * k) % B' = j)).card = d := by
      intro j hj; rw [mem_range] at hj
      have : NeZero B' := ⟨hB'_pos.ne'⟩
      have hunit : IsUnit (a' : ZMod B') := (ZMod.isUnit_iff_coprime a' B').mpr hcop
      set k₀ := (((hunit.unit⁻¹ : (ZMod B')ˣ) : ZMod B') * (j : ZMod B')).val
      have hk₀_lt : k₀ < B' := ZMod.val_lt _
      have hiff : ∀ k, (a' * k) % B' = j ↔ k % B' = k₀ := by
        intro k
        have h1 : (a' * k) % B' = j ↔ ((a' * k : ℕ) : ZMod B') = (j : ZMod B') := by
          constructor
          · intro h; rw [← h, ZMod.natCast_mod]
          · intro h; have hv := congrArg ZMod.val h
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hj] at hv; exact hv
        have h2 : k % B' = k₀ ↔ (k : ZMod B') = (k₀ : ZMod B') := by
          constructor
          · intro h; rw [← h, ZMod.natCast_mod]
          · intro h; have hv := congrArg ZMod.val h
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hk₀_lt] at hv; exact hv
        rw [h1, h2]
        have hk₀Z : (k₀ : ZMod B') = ((hunit.unit⁻¹ : (ZMod B')ˣ) : ZMod B') * (j : ZMod B') :=
          ZMod.natCast_zmod_val _
        rw [hk₀Z, Nat.cast_mul]
        constructor
        · intro h; rw [← h, ← mul_assoc]; simp
        · intro h; rw [h, ← mul_assoc]; simp
      have hbij : ((range B₂).filter (fun k => (a' * k) % B' = j)).card = (range d).card := by
        refine Finset.card_bij (fun k _ => k / B') ?_ ?_ ?_
        · intro k hk; rw [mem_filter, mem_range] at hk; rw [mem_range]
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm, hdB']; exact hk.1)
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 := (hiff k₁).mp (mem_filter.mp hk₁).2
          have h2 := (hiff k₂).mp (mem_filter.mp hk₂).2
          have hd1 := Nat.div_add_mod k₁ B'; have hd2 := Nat.div_add_mod k₂ B'
          rw [heq, h1, ← h2] at hd1; linarith
        · intro q hq; rw [mem_range] at hq
          refine ⟨k₀ + q * B', mem_filter.mpr ⟨mem_range.mpr ?_, (hiff _).mpr ?_⟩, ?_⟩
          · have : (q + 1) * B' ≤ d * B' := Nat.mul_le_mul_right B' hq
            rw [hdB'] at this; nlinarith
          · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk₀_lt]
          · rw [Nat.add_mul_div_right _ _ hB'_pos, Nat.div_eq_of_lt hk₀_lt, zero_add]
      rw [hbij, Finset.card_range]
    have hpart := Finset.sum_fiberwise_of_maps_to (s := range B₂) (t := range B')
      (g := fun k => (a' * k) % B') (fun _ _ => mem_range.mpr (Nat.mod_lt _ hB'_pos))
      (f := fun k => ‖∑ n ∈ Ico lo hi, ePhase ((φ + (((a' * k) % B' : ℕ) : ℝ) / (B' : ℝ)) * (n : ℝ))‖)
    rw [← hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hconst : ∑ k ∈ (range B₂).filter (fun k => (a' * k) % B' = j),
        ‖∑ n ∈ Ico lo hi, ePhase ((φ + (((a' * k) % B' : ℕ) : ℝ) / (B' : ℝ)) * (n : ℝ))‖ =
        (((range B₂).filter (fun k => (a' * k) % B' = j)).card : ℝ) *
          ‖∑ n ∈ Ico lo hi, ePhase ((φ + (j : ℝ) / (B' : ℝ)) * (n : ℝ))‖ := by
      rw [Finset.sum_congr rfl (fun k hk => by rw [(mem_filter.mp hk).2])]; simp
    rw [hconst, hfib j hj]
  rw [hsum_fold]
  set m_φ : ℤ := round (φ * (B' : ℝ))
  set r_φ : ℝ := φ * (B' : ℝ) - (m_φ : ℝ)
  have hr_abs : |r_φ| ≤ 1 / 2 := abs_sub_round _
  have hshift_dist : ∀ j : ℕ,
      let t := ((j : ℤ) + m_φ) % (B' : ℤ)
      distInt (φ + (j : ℝ) / (B' : ℝ)) = distInt (((t : ℝ) + r_φ) / (B' : ℝ)) := by
    intro j t
    have hB'_ne : (B' : ℝ) ≠ 0 := by positivity
    have hq : ∃ q : ℤ, (j : ℤ) + m_φ = q * (B' : ℤ) + t :=
      ⟨((j : ℤ) + m_φ) / (B' : ℤ), by dsimp [t]; rw [mul_comm, Int.mul_ediv_add_emod]⟩
    rcases hq with ⟨q, hq⟩
    have heq : φ + (j : ℝ) / (B' : ℝ) = ((t : ℝ) + r_φ) / (B' : ℝ) + (q : ℝ) := by
      have h1 : (j : ℝ) + (m_φ : ℝ) = (q : ℝ) * (B' : ℝ) + (t : ℝ) := by exact_mod_cast hq
      dsimp [r_φ]; field_simp [hB'_ne]; linarith
    rw [heq]; unfold distInt
    refine le_antisymm ?_ ?_
    · have h := abs_sub_round_le_int (((t : ℝ) + r_φ) / (B' : ℝ) + (q : ℝ))
        (round (((t : ℝ) + r_φ) / (B' : ℝ)) + q)
      push_cast at h; ring_nf at h ⊢; exact h
    · have h := abs_sub_round_le_int (((t : ℝ) + r_φ) / (B' : ℝ))
        (round (((t : ℝ) + r_φ) / (B' : ℝ) + (q : ℝ)) - q)
      push_cast at h; ring_nf at h ⊢; exact h
  have hsum_reindex : ∑ j ∈ range B',
      (if distInt (φ + (j : ℝ) / (B' : ℝ)) = 0 then ((Ico lo hi).card : ℝ)
       else min ((Ico lo hi).card : ℝ) (1 / (2 * distInt (φ + (j : ℝ) / (B' : ℝ))))) =
      ∑ t ∈ range B',
        (if distInt (((t : ℝ) + r_φ) / (B' : ℝ)) = 0 then ((Ico lo hi).card : ℝ)
         else min ((Ico lo hi).card : ℝ) (1 / (2 * distInt (((t : ℝ) + r_φ) / (B' : ℝ))))) := by
    refine Finset.sum_bij (fun j _ => (((j : ℤ) + m_φ) % (B' : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro j _; rw [mem_range]
      have hnn := Int.emod_nonneg ((j : ℤ) + m_φ) (by positivity : (B' : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos ((j : ℤ) + m_φ) (by positivity : (0 : ℤ) < B')
      omega
    · intro j₁ hj₁ j₂ hj₂ heq; rw [mem_range] at hj₁ hj₂
      have hnn1 := Int.emod_nonneg ((j₁ : ℤ) + m_φ) (by positivity : (B' : ℤ) ≠ 0)
      have hnn2 := Int.emod_nonneg ((j₂ : ℤ) + m_φ) (by positivity : (B' : ℤ) ≠ 0)
      have hmod : ((j₁ : ℤ) + m_φ) % (B' : ℤ) = ((j₂ : ℤ) + m_φ) % (B' : ℤ) := by omega
      have hdvd : (B' : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) := by
        have h1 := Int.mul_ediv_add_emod ((j₁ : ℤ) + m_φ) (B' : ℤ)
        have h2 := Int.mul_ediv_add_emod ((j₂ : ℤ) + m_φ) (B' : ℤ)
        refine ⟨((j₁ : ℤ) + m_φ) / (B' : ℤ) - ((j₂ : ℤ) + m_φ) / (B' : ℤ), ?_⟩; linarith
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hne; have : 1 ≤ |q| := Int.one_le_abs hne
        have hlt : |(j₁ : ℤ) - (j₂ : ℤ)| < (B' : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
        rw [hq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < B')] at hlt; nlinarith
      rw [hq0, mul_zero] at hq; omega
    · intro t ht; rw [mem_range] at ht
      set j := (((t : ℤ) - m_φ) % (B' : ℤ)).toNat
      have hj_lt : j < B' := by
        have hnn := Int.emod_nonneg ((t : ℤ) - m_φ) (by positivity : (B' : ℤ) ≠ 0)
        have hlt := Int.emod_lt_of_pos ((t : ℤ) - m_φ) (by positivity : (0 : ℤ) < B')
        omega
      refine ⟨j, mem_range.mpr hj_lt, ?_⟩
      have hj_z : (j : ℤ) = ((t : ℤ) - m_φ) % (B' : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
      have hmod : ((j : ℤ) + m_φ) % (B' : ℤ) = (t : ℤ) := by
        rw [hj_z, Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel,
            Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hmod]; exact Int.toNat_natCast t
    · intro j _
      have hnn := Int.emod_nonneg ((j : ℤ) + m_φ) (by positivity : (B' : ℤ) ≠ 0)
      have hcast : ((((j : ℤ) + m_φ) % (B' : ℤ)).toNat : ℝ) = ((((j : ℤ) + m_φ) % (B' : ℤ) : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
      rw [hcast, hshift_dist j]
  have hB'_bound : ∑ t ∈ range B',
      (if distInt (((t : ℝ) + r_φ) / (B' : ℝ)) = 0 then ((Ico lo hi).card : ℝ)
       else min ((Ico lo hi).card : ℝ) (1 / (2 * distInt (((t : ℝ) + r_φ) / (B' : ℝ))))) ≤
      2 * ((Ico lo hi).card : ℝ) + 4 * (B' : ℝ) * Real.log (2 * (B₂ : ℝ)) := by
    have hterm_bd : ∀ t ∈ range B',
        (if distInt (((t : ℝ) + r_φ) / (B' : ℝ)) = 0 then ((Ico lo hi).card : ℝ)
         else min ((Ico lo hi).card : ℝ) (1 / (2 * distInt (((t : ℝ) + r_φ) / (B' : ℝ))))) ≤
        if t = 0 ∨ t + 1 = B' then ((Ico lo hi).card : ℝ)
        else (B' : ℝ) / (t : ℝ) + (B' : ℝ) / ((B' - t : ℕ) : ℝ) := by
      intro t ht; rw [mem_range] at ht
      by_cases hedge : t = 0 ∨ t + 1 = B'
      · simp only [hedge, ↓reduceIte]; split_ifs
        · exact le_rfl
        · exact min_le_left _ _
      · simp only [hedge, ↓reduceIte]
        have ht1 : 1 ≤ t := by omega
        have ht2 : t + 1 < B' := by omega
        have hpos1 : (t : ℝ) / 2 ≤ (t : ℝ) + r_φ := by
          have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
          have := (abs_le.mp hr_abs).1; linarith
        have hpos2 : ((B' - t : ℕ) : ℝ) / 2 ≤ (B' : ℝ) - ((t : ℝ) + r_φ) := by
          have : (2 : ℝ) ≤ ((B' - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ B' - t)
          have hsub : ((B' - t : ℕ) : ℝ) = (B' : ℝ) - (t : ℝ) := by exact_mod_cast Nat.cast_sub ht.le
          have := (abs_le.mp hr_abs).2; linarith
        have hdist_lb : min ((t : ℝ) / 2) (((B' - t : ℕ) : ℝ) / 2) / (B' : ℝ) ≤
            distInt (((t : ℝ) + r_φ) / (B' : ℝ)) := by
          unfold distInt
          set x := ((t : ℝ) + r_φ) / (B' : ℝ)
          have hx0 : 0 < x := div_pos (by linarith [show (0 : ℝ) < (t : ℝ) by positivity]) (by positivity)
          have hx1 : x < 1 := by
            rw [div_lt_one (by positivity)]
            have : (0 : ℝ) < ((B' - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B' - t)
            linarith
          have hrnd : round x = 0 ∨ round x = 1 := by
            have h2 := abs_le.mp (abs_sub_round x)
            have hz1 : -1 < round x := by exact_mod_cast (by linarith : (-1 : ℝ) < (round x : ℝ))
            have hz2 : round x < 2 := by exact_mod_cast (by linarith : (round x : ℝ) < 2)
            omega
          rcases hrnd with hr0 | hr1
          · rw [hr0, Int.cast_zero, sub_zero, abs_of_pos hx0]
            exact div_le_div_of_nonneg_right (le_trans (min_le_left _ _) hpos1) (Nat.cast_nonneg _)
          · rw [hr1, Int.cast_one, abs_of_neg (by linarith), neg_sub]
            have h1x : 1 - x = ((B' : ℝ) - ((t : ℝ) + r_φ)) / (B' : ℝ) := by
              dsimp [x]; field_simp [show (B' : ℝ) ≠ 0 by positivity]
            rw [h1x]
            exact div_le_div_of_nonneg_right (le_trans (min_le_right _ _) hpos2) (Nat.cast_nonneg _)
        have hlb_pos : 0 < min ((t : ℝ) / 2) (((B' - t : ℕ) : ℝ) / 2) / (B' : ℝ) := by
          have h1 : (0 : ℝ) < ((B' - t : ℕ) : ℝ) / 2 := by
            have : (0 : ℝ) < ((B' - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B' - t)
            linarith
          exact div_pos (lt_min (by positivity) h1) (by positivity)
        have hd_ne : distInt (((t : ℝ) + r_φ) / (B' : ℝ)) ≠ 0 := (lt_of_lt_of_le hlb_pos hdist_lb).ne'
        simp only [hd_ne, ↓reduceIte]
        refine le_trans (min_le_right _ _) ?_
        calc 1 / (2 * distInt (((t : ℝ) + r_φ) / (B' : ℝ)))
            ≤ 1 / (2 * (min ((t : ℝ) / 2) (((B' - t : ℕ) : ℝ) / 2) / (B' : ℝ))) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
          _ = (B' : ℝ) / min (t : ℝ) ((B' - t : ℕ) : ℝ) := by
              have hmin_eq : 2 * (min ((t : ℝ) / 2) (((B' - t : ℕ) : ℝ) / 2) / (B' : ℝ)) =
                  min (t : ℝ) ((B' - t : ℕ) : ℝ) / (B' : ℝ) := by
                rcases le_total (t : ℝ) ((B' - t : ℕ) : ℝ) with hle | hle
                · rw [min_eq_left (by linarith), min_eq_left hle]; ring
                · rw [min_eq_right (by linarith), min_eq_right hle]; ring
              rw [hmin_eq, one_div_div]
          _ ≤ (B' : ℝ) / (t : ℝ) + (B' : ℝ) / ((B' - t : ℕ) : ℝ) := by
              rcases le_total (t : ℝ) ((B' - t : ℕ) : ℝ) with hle | hle
              · rw [min_eq_left hle]; linarith [show (0 : ℝ) ≤ (B' : ℝ) / ((B' - t : ℕ) : ℝ) by positivity]
              · rw [min_eq_right hle]; linarith [show (0 : ℝ) ≤ (B' : ℝ) / (t : ℝ) by positivity]
    have hharm := harmonic_le_one_add_log_lem hB'_pos
    calc ∑ t ∈ range B',
            (if distInt (((t : ℝ) + r_φ) / (B' : ℝ)) = 0 then ((Ico lo hi).card : ℝ)
             else min ((Ico lo hi).card : ℝ) (1 / (2 * distInt (((t : ℝ) + r_φ) / (B' : ℝ)))))
        ≤ ∑ t ∈ range B', (if t = 0 ∨ t + 1 = B' then ((Ico lo hi).card : ℝ)
            else (B' : ℝ) / (t : ℝ) + (B' : ℝ) / ((B' - t : ℕ) : ℝ)) := Finset.sum_le_sum hterm_bd
      _ ≤ 2 * ((Ico lo hi).card : ℝ) + 2 * (B' : ℝ) * (1 + Real.log (B' : ℝ)) := by
          have hedge_sum : ∑ t ∈ range B', (if t = 0 ∨ t + 1 = B' then ((Ico lo hi).card : ℝ) else 0) ≤
              2 * ((Ico lo hi).card : ℝ) := by
            have hsub : (range B').filter (fun t => t = 0 ∨ t + 1 = B') ⊆ {0, B' - 1} := by
              intro t ht; rw [mem_filter, mem_range] at ht
              rcases ht.2 with rfl | h1
              · simp
              · simp [show t = B' - 1 by omega]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hc : (((range B').filter (fun t => t = 0 ∨ t + 1 = B')).card : ℝ) ≤ 2 := by
              exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_le_two
            nlinarith [Nat.cast_nonneg (α := ℝ) (Ico lo hi).card]
          have hmid_sum : ∑ t ∈ range B', (if t = 0 ∨ t + 1 = B' then (0 : ℝ)
              else (B' : ℝ) / (t : ℝ) + (B' : ℝ) / ((B' - t : ℕ) : ℝ)) ≤
              2 * (B' : ℝ) * (1 + Real.log (B' : ℝ)) := by
            have hsplit_ite : ∀ t ∈ range B',
                (if t = 0 ∨ t + 1 = B' then (0 : ℝ) else (B' : ℝ) / (t : ℝ) + (B' : ℝ) / ((B' - t : ℕ) : ℝ)) =
                (if ¬(t = 0 ∨ t + 1 = B') then (B' : ℝ) / (t : ℝ) else 0) +
                (if ¬(t = 0 ∨ t + 1 = B') then (B' : ℝ) / ((B' - t : ℕ) : ℝ) else 0) := by
              intro t _; split_ifs <;> ring
            rw [Finset.sum_congr rfl hsplit_ite, Finset.sum_add_distrib]
            have h1 : ∑ t ∈ range B', (if ¬(t = 0 ∨ t + 1 = B') then (B' : ℝ) / (t : ℝ) else 0) ≤
                (B' : ℝ) * ∑ t ∈ Icc 1 B', (1 : ℝ) / (t : ℝ) := by
              rw [← Finset.sum_filter, Finset.mul_sum]
              calc ∑ t ∈ (range B').filter (fun t => ¬(t = 0 ∨ t + 1 = B')), (B' : ℝ) / (t : ℝ)
                  ≤ ∑ t ∈ Icc 1 B', (B' : ℝ) / (t : ℝ) := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                    intro t ht; rw [mem_filter, mem_range] at ht; exact mem_Icc.mpr ⟨by omega, by omega⟩
                _ = ∑ t ∈ Icc 1 B', (B' : ℝ) * ((1 : ℝ) / (t : ℝ)) := Finset.sum_congr rfl fun t _ => by ring
            have h2 : ∑ t ∈ range B', (if ¬(t = 0 ∨ t + 1 = B') then (B' : ℝ) / ((B' - t : ℕ) : ℝ) else 0) ≤
                (B' : ℝ) * ∑ t ∈ Icc 1 B', (1 : ℝ) / (t : ℝ) := by
              rw [← Finset.sum_filter]
              have hinj : ∑ t ∈ (range B').filter (fun t => ¬(t = 0 ∨ t + 1 = B')), (B' : ℝ) / ((B' - t : ℕ) : ℝ) =
                  ∑ s ∈ ((range B').filter (fun t => ¬(t = 0 ∨ t + 1 = B'))).image (fun t => B' - t), (B' : ℝ) / (s : ℝ) := by
                rw [Finset.sum_image]
                intro t₁ ht₁ t₂ ht₂ heq
                have ha := mem_range.mp (mem_filter.mp ht₁).1
                have hb := mem_range.mp (mem_filter.mp ht₂).1
                dsimp only at heq; omega
              rw [hinj, Finset.mul_sum]
              calc ∑ s ∈ ((range B').filter (fun t => ¬(t = 0 ∨ t + 1 = B'))).image (fun t => B' - t), (B' : ℝ) / (s : ℝ)
                  ≤ ∑ s ∈ Icc 1 B', (B' : ℝ) / (s : ℝ) := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                    intro s hs; rcases mem_image.mp hs with ⟨t, ht, rfl⟩
                    have ht' := mem_filter.mp ht; rw [mem_range] at ht'
                    exact mem_Icc.mpr ⟨by omega, by omega⟩
                _ = ∑ t ∈ Icc 1 B', (B' : ℝ) * ((1 : ℝ) / (t : ℝ)) := Finset.sum_congr rfl fun t _ => by ring
            have := mul_le_mul_of_nonneg_left hharm (Nat.cast_nonneg B')
            linarith
          have hadd_ite : ∀ t ∈ range B',
              (if t = 0 ∨ t + 1 = B' then ((Ico lo hi).card : ℝ)
               else (B' : ℝ) / (t : ℝ) + (B' : ℝ) / ((B' - t : ℕ) : ℝ)) =
              (if t = 0 ∨ t + 1 = B' then ((Ico lo hi).card : ℝ) else 0) +
              (if t = 0 ∨ t + 1 = B' then 0 else (B' : ℝ) / (t : ℝ) + (B' : ℝ) / ((B' - t : ℕ) : ℝ)) := by
            intro t _; split_ifs <;> ring
          rw [Finset.sum_congr rfl hadd_ite, Finset.sum_add_distrib]; linarith
      _ ≤ 2 * ((Ico lo hi).card : ℝ) + 4 * (B' : ℝ) * Real.log (2 * (B₂ : ℝ)) := by
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hB'_le : (B' : ℝ) ≤ (B₂ : ℝ) := by
            exact_mod_cast (by rw [← hdB']; exact Nat.le_mul_of_pos_left _ hd_pos : B' ≤ B₂)
          have hlogB' : Real.log (B' : ℝ) ≤ Real.log (B₂ : ℝ) := Real.log_le_log (by positivity) hB'_le
          have hlog_add : Real.log (2 * (B₂ : ℝ)) = Real.log 2 + Real.log (B₂ : ℝ) :=
            Real.log_mul (by norm_num) (by positivity)
          have hlogB_nn : 0 ≤ Real.log (B₂ : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hB)
          have h1 : 1 + Real.log (B' : ℝ) ≤ 2 * Real.log (2 * (B₂ : ℝ)) := by linarith
          nlinarith
  have hdB'_r : (d : ℝ) * (B' : ℝ) = (B₂ : ℝ) := by exact_mod_cast hdB'
  have hlen_r : ((Ico lo hi).card : ℝ) ≤ 2 * (B₂ : ℝ) := by exact_mod_cast hlen
  have hlog2B : (1 : ℝ) ≤ Real.log (2 * (B₂ : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * (B₂ : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * B₂)
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_gt_d9]
    exact le_trans hlog4 (Real.log_le_log (by norm_num) h4)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  calc (d : ℝ) * ∑ j ∈ range B',
          ‖∑ n ∈ Ico lo hi, ePhase ((φ + (j : ℝ) / (B' : ℝ)) * (n : ℝ))‖
      ≤ (d : ℝ) * ∑ j ∈ range B',
          (if distInt (φ + (j : ℝ) / (B' : ℝ)) = 0 then ((Ico lo hi).card : ℝ)
           else min ((Ico lo hi).card : ℝ) (1 / (2 * distInt (φ + (j : ℝ) / (B' : ℝ))))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => norm_sum_ePhase_Ico_le lo hi _) (Nat.cast_nonneg d)
    _ = (d : ℝ) * ∑ t ∈ range B',
          (if distInt (((t : ℝ) + r_φ) / (B' : ℝ)) = 0 then ((Ico lo hi).card : ℝ)
           else min ((Ico lo hi).card : ℝ) (1 / (2 * distInt (((t : ℝ) + r_φ) / (B' : ℝ))))) := by rw [hsum_reindex]
    _ ≤ (d : ℝ) * (2 * ((Ico lo hi).card : ℝ) + 4 * (B' : ℝ) * Real.log (2 * (B₂ : ℝ))) :=
        mul_le_mul_of_nonneg_left hB'_bound (Nat.cast_nonneg d)
    _ = 2 * (d : ℝ) * ((Ico lo hi).card : ℝ) + 4 * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ)) := by
        linear_combination 4 * Real.log (2 * (B₂ : ℝ)) * hdB'_r
    _ ≤ 12 * (d : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ)) := by
        have h1 : 2 * (d : ℝ) * ((Ico lo hi).card : ℝ) ≤ 4 * (d : ℝ) * (B₂ : ℝ) := by nlinarith
        have h2 : 4 * (d : ℝ) * (B₂ : ℝ) ≤ 4 * (d : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ)) := by
          have hnn : 0 ≤ 4 * (d : ℝ) * (B₂ : ℝ) := by positivity
          nlinarith
        have h3 : 4 * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ)) ≤ 4 * (d : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ)) := by
          have hnn : 0 ≤ 4 * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ)) := by positivity
          nlinarith
        have hlog_nn : 0 ≤ (d : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ)) := by positivity
        linarith

private lemma avg_gcd_mod_le_divisors {B₁ B₂ : ℕ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hdvd : B₂ ∣ B₁) (h : ℕ) :
    (1 / (B₁ : ℝ)) * ∑ y₀ ∈ range B₁, (Nat.gcd (y₀ + h) B₂ : ℝ) ≤ ((Nat.divisors B₂).card : ℝ) := by
  rcases hdvd with ⟨q, hq⟩
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
  have hrew : ∑ y₀ ∈ range B₁, (Nat.gcd (y₀ + h) B₂ : ℝ) =
      (q : ℝ) * ∑ r ∈ range B₂, (Nat.gcd r B₂ : ℝ) := by
    have hmod : ∀ y₀ : ℕ, Nat.gcd (y₀ + h) B₂ = Nat.gcd ((y₀ + h) % B₂) B₂ := fun y₀ => by
      rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    simp_rw [hmod]
    have hpart := Finset.sum_fiberwise_of_maps_to (s := range B₁) (t := range B₂)
      (g := fun y₀ => (y₀ + h) % B₂) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hB₂))
      (f := fun y₀ => (Nat.gcd ((y₀ + h) % B₂) B₂ : ℝ))
    rw [← hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hconst : ∑ y₀ ∈ (range B₁).filter (fun y₀ => (y₀ + h) % B₂ = r), (Nat.gcd ((y₀ + h) % B₂) B₂ : ℝ) =
        (((range B₁).filter (fun y₀ => (y₀ + h) % B₂ = r)).card : ℝ) * (Nat.gcd r B₂ : ℝ) := by
      rw [Finset.sum_congr rfl (fun y₀ hy₀ => by rw [(mem_filter.mp hy₀).2])]; simp
    rw [hconst]
    have hfib : ((range B₁).filter (fun y₀ => (y₀ + h) % B₂ = r)).card = q := by
      have hr_lt : r < B₂ := mem_range.mp hr
      set r₀ := (r + B₂ - h % B₂) % B₂
      have hr₀_lt : r₀ < B₂ := Nat.mod_lt _ hB₂
      have hiff : ∀ y₀, (y₀ + h) % B₂ = r ↔ y₀ % B₂ = r₀ := by
        intro y₀
        have hhm : h % B₂ < B₂ := Nat.mod_lt h hB₂
        have hr₀_add : (r₀ + h) % B₂ = r := by
          dsimp [r₀]
          rw [Nat.add_mod, Nat.mod_mod, Nat.mod_add_mod, show r + B₂ - h % B₂ + h % B₂ = r + B₂ by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
        constructor
        · intro h1
          have h2 : (y₀ % B₂ + h % B₂) % B₂ = (r₀ + h % B₂) % B₂ := by
            rw [← Nat.add_mod, h1, ← hr₀_add, Nat.add_mod r₀ h, Nat.mod_eq_of_lt hr₀_lt]
          have hy_lt : y₀ % B₂ < B₂ := Nat.mod_lt y₀ hB₂
          have hdiv1 := Nat.div_add_mod (y₀ % B₂ + h % B₂) B₂
          have hdiv2 := Nat.div_add_mod (r₀ + h % B₂) B₂
          have hq1 : (y₀ % B₂ + h % B₂) / B₂ < 2 := Nat.div_lt_of_lt_mul (by omega)
          have hq2 : (r₀ + h % B₂) / B₂ < 2 := Nat.div_lt_of_lt_mul (by omega)
          have ha01 : (y₀ % B₂ + h % B₂) / B₂ = 0 ∨ (y₀ % B₂ + h % B₂) / B₂ = 1 :=
            Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq1)
          have hb01 : (r₀ + h % B₂) / B₂ = 0 ∨ (r₀ + h % B₂) / B₂ = 1 :=
            Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq2)
          rcases ha01 with ha | ha <;> rcases hb01 with hb | hb <;>
          simp only [ha, hb, mul_zero, mul_one, zero_add] at hdiv1 hdiv2 <;> omega
        · intro h1; rw [Nat.add_mod, h1, ← Nat.mod_eq_of_lt hr₀_lt, ← Nat.add_mod]; exact hr₀_add
      have hbij : ((range B₁).filter (fun y₀ => (y₀ + h) % B₂ = r)).card = (range q).card := by
        refine Finset.card_bij (fun y₀ _ => y₀ / B₂) ?_ ?_ ?_
        · intro y₀ hy₀; rw [mem_filter, mem_range] at hy₀; rw [mem_range]
          exact Nat.div_lt_of_lt_mul (by rw [← hq]; exact hy₀.1)
        · intro a ha b hb heq
          have h1 := (hiff a).mp (mem_filter.mp ha).2
          have h2 := (hiff b).mp (mem_filter.mp hb).2
          have hd1 := Nat.div_add_mod a B₂; have hd2 := Nat.div_add_mod b B₂
          rw [heq, h1, ← h2] at hd1; linarith
        · intro t ht; rw [mem_range] at ht
          refine ⟨r₀ + t * B₂, mem_filter.mpr ⟨mem_range.mpr ?_, (hiff _).mpr ?_⟩, ?_⟩
          · have : (t + 1) * B₂ ≤ q * B₂ := Nat.mul_le_mul_right B₂ ht
            rw [mul_comm q B₂, ← hq] at this; nlinarith
          · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₀_lt]
          · rw [Nat.add_mul_div_right _ _ hB₂, Nat.div_eq_of_lt hr₀_lt, zero_add]
      rw [hbij, Finset.card_range]
    rw [hfib]
  have hsum_r : ∑ r ∈ range B₂, (Nat.gcd r B₂ : ℝ) ≤ ((Nat.divisors B₂).card : ℝ) * (B₂ : ℝ) := by
    have hpart := Finset.sum_fiberwise_of_maps_to (s := range B₂) (t := Nat.divisors B₂)
      (g := fun r => Nat.gcd r B₂)
      (fun r _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right r B₂, hB₂.ne'⟩)
      (f := fun r => (Nat.gcd r B₂ : ℝ))
    rw [← hpart]
    calc ∑ d ∈ Nat.divisors B₂, ∑ r ∈ (range B₂).filter (fun r => Nat.gcd r B₂ = d), (Nat.gcd r B₂ : ℝ)
        ≤ ∑ _d ∈ Nat.divisors B₂, (B₂ : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_dvd : d ∣ B₂ := (Nat.mem_divisors.mp hd).1
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hB₂
          have hconst : ∑ r ∈ (range B₂).filter (fun r => Nat.gcd r B₂ = d), (Nat.gcd r B₂ : ℝ) =
              (((range B₂).filter (fun r => Nat.gcd r B₂ = d)).card : ℝ) * (d : ℝ) := by
            rw [Finset.sum_congr rfl (fun r hr => by rw [(mem_filter.mp hr).2])]; simp
          rw [hconst]
          have hsub : (range B₂).filter (fun r => Nat.gcd r B₂ = d) ⊆ (range B₂).filter (fun r => d ∣ r) := by
            intro r hr; rw [mem_filter] at hr ⊢
            exact ⟨hr.1, hr.2 ▸ Nat.gcd_dvd_left r B₂⟩
          have hcard : ((range B₂).filter (fun r => d ∣ r)).card ≤ B₂ / d := by
            have hbij : ((range B₂).filter (fun r => d ∣ r)).card = (range (B₂ / d)).card := by
              refine Finset.card_bij (fun r _ => r / d) ?_ ?_ ?_
              · intro r hr; rw [mem_filter, mem_range] at hr; rw [mem_range]
                exact Nat.div_lt_div_of_lt_of_dvd hd_dvd hr.1
              · intro a ha b hb heq
                have h1 := Nat.mul_div_cancel' (mem_filter.mp ha).2
                have h2 := Nat.mul_div_cancel' (mem_filter.mp hb).2
                rw [← h1, ← h2, heq]
              · intro t ht; rw [mem_range] at ht
                refine ⟨d * t, mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right d t⟩, Nat.mul_div_cancel_left t hd_pos⟩
                calc d * t < d * (B₂ / d) := Nat.mul_lt_mul_of_pos_left ht hd_pos
                  _ = B₂ := Nat.mul_div_cancel' hd_dvd
            rw [hbij, Finset.card_range]
          have hle : (((range B₂).filter (fun r => Nat.gcd r B₂ = d)).card : ℝ) * (d : ℝ) ≤
              ((B₂ / d : ℕ) : ℝ) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (Finset.card_le_card hsub) hcard) (Nat.cast_nonneg d)
          have hmul : ((B₂ / d : ℕ) : ℝ) * (d : ℝ) = (B₂ : ℝ) := by
            exact_mod_cast Nat.div_mul_cancel hd_dvd
          linarith
      _ = ((Nat.divisors B₂).card : ℝ) * (B₂ : ℝ) := by simp
  rw [hrew]
  have hB₁_r : (B₁ : ℝ) = (B₂ : ℝ) * (q : ℝ) := by exact_mod_cast hq
  have hB₂_ne : (B₂ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB₂).ne'
  have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq_pos).ne'
  calc (1 / (B₁ : ℝ)) * ((q : ℝ) * ∑ r ∈ range B₂, (Nat.gcd r B₂ : ℝ))
      ≤ (1 / (B₁ : ℝ)) * ((q : ℝ) * (((Nat.divisors B₂).card : ℝ) * (B₂ : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_r (Nat.cast_nonneg q)) (by positivity)
    _ = ((Nat.divisors B₂).card : ℝ) := by rw [hB₁_r]; field_simp [hB₂_ne, hq_ne]

private lemma card_divisors_smooth_le {M_max B₂ : ℕ} (hM : 2 ≤ M_max) (hB₂ : 2 ≤ B₂)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ B₂ → p ≤ M_max) :
    ((Nat.divisors B₂).card : ℝ) ≤ (2 : ℝ) ^ M_max * (Real.log (2 * (B₂ : ℝ))) ^ M_max := by
  have hB₂_ne : B₂ ≠ 0 := by omega
  have hcard : (Nat.divisors B₂).card = ∏ p ∈ B₂.primeFactors, (B₂.factorization p + 1) := by
    exact Nat.card_divisors hB₂_ne
  have hpf_card : B₂.primeFactors.card ≤ M_max := by
    have hsub : B₂.primeFactors ⊆ Icc 2 M_max := by
      intro p hp
      have hp' := Nat.mem_primeFactors.mp hp
      exact mem_Icc.mpr ⟨hp'.1.two_le, hsmooth p hp'.1 hp'.2.1⟩
    calc B₂.primeFactors.card ≤ (Icc 2 M_max).card := Finset.card_le_card hsub
      _ = M_max - 1 := by rw [Nat.card_Icc]; omega
      _ ≤ M_max := by omega
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2B_ge1 : (1 : ℝ) ≤ Real.log (2 * (B₂ : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * (B₂ : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * B₂)
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
    exact le_trans hlog4 (Real.log_le_log (by norm_num) h4)
  have hfac : ∀ p ∈ B₂.primeFactors, ((B₂.factorization p + 1 : ℕ) : ℝ) ≤ 2 * Real.log (2 * (B₂ : ℝ)) := by
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    have hpow : 2 ^ B₂.factorization p ≤ B₂ := by
      calc 2 ^ B₂.factorization p ≤ p ^ B₂.factorization p := Nat.pow_le_pow_left hp'.1.two_le _
        _ ≤ B₂ := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd B₂ p)
    have hpow_r : (2 : ℝ) ^ B₂.factorization p ≤ (B₂ : ℝ) := by exact_mod_cast hpow
    have hlog_pow := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ B₂.factorization p) hpow_r
    rw [Real.log_pow] at hlog_pow
    have hlog_mul : Real.log (2 * (B₂ : ℝ)) = Real.log 2 + Real.log (B₂ : ℝ) :=
      Real.log_mul (by norm_num) (by exact_mod_cast (by omega : B₂ ≠ 0))
    push_cast; nlinarith
  calc ((Nat.divisors B₂).card : ℝ)
      = ∏ p ∈ B₂.primeFactors, ((B₂.factorization p + 1 : ℕ) : ℝ) := by rw [hcard]; push_cast; rfl
    _ ≤ ∏ _p ∈ B₂.primeFactors, (2 * Real.log (2 * (B₂ : ℝ))) := by
        gcongr with p hp; exact hfac p hp
    _ = (2 * Real.log (2 * (B₂ : ℝ))) ^ B₂.primeFactors.card := by simp
    _ ≤ (2 * Real.log (2 * (B₂ : ℝ))) ^ M_max := pow_le_pow_right₀ (by linarith) hpf_card
    _ = (2 : ℝ) ^ M_max * (Real.log (2 * (B₂ : ℝ))) ^ M_max := mul_pow _ _ _

private lemma mrPhaseTrunc_split {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (γ : ℝ) {K₁ K₂ : ℕ}
    (hK12 : K₁ < K₂) (x : ℕ) :
    let B₁ := mrPlace m K₁
    let B₂ := mrPlace m K₂ / mrPlace m K₁
    let L := mrPlace m K₂
    let ψ : ℕ → ℂ := fun u => ePhase (γ * (mrSum0 (fun j => m (K₁ + j)) (u % B₂) : ℝ))
    mrPhaseTrunc m γ K₂ x = mrPhaseTrunc m γ K₁ x * ψ ((x % L) / B₁) := by
  intro B₁ B₂ L ψ
  have hB₁_pos : 0 < B₁ := mrPlace_pos hm K₁
  have hadd : L = B₁ * B₂ := by
    have ha := mrPlace_add m K₁ (K₂ - K₁)
    rw [Nat.add_sub_of_le hK12.le] at ha
    dsimp [L, B₁, B₂]; rw [ha, Nat.mul_div_cancel_left _ hB₁_pos]
  have hB₂_eq : B₂ = mrPlace (fun j => m (K₁ + j)) (K₂ - K₁) := by
    have ha := mrPlace_add m K₁ (K₂ - K₁)
    rw [Nat.add_sub_of_le hK12.le] at ha
    dsimp [B₂]; rw [ha, Nat.mul_div_cancel_left _ hB₁_pos]
  have hB₂_pos : 0 < B₂ := by rw [hB₂_eq]; exact mrPlace_pos (fun j => hm (K₁ + j)) (K₂ - K₁)
  have hL_pos : 0 < L := by rw [hadd]; positivity
  let m1 : ℕ → ℕ := fun j => m (j - 1)
  have hQ1 : mrQ m1 K₁ = B₁ := mrQ_zero_eq_mrPlace m K₁
  have hm1 : ∀ j, 2 ≤ m1 (j + 1) := fun j => hm j
  have hsplit : mrSum m1 (x % L) = mrSum m1 ((x % L) % B₁) + mrSum (mrShift m1 K₁) ((x % L) / B₁) := by
    have hdiv : (x % L) % B₁ + ((x % L) / B₁) * B₁ = x % L := by
      rw [mul_comm, add_comm]; exact Nat.div_add_mod (x % L) B₁
    have hlt : (x % L) % B₁ < mrQ m1 K₁ := by rw [hQ1]; exact Nat.mod_lt _ hB₁_pos
    have hs := mrSum_add_mul_mrQ hm1 K₁ ((x % L) % B₁) ((x % L) / B₁) hlt
    rw [hQ1, hdiv] at hs; exact hs
  have hmod1 : (x % L) % B₁ = x % B₁ := by
    rw [hadd]; exact Nat.mod_mul_right_mod x B₁ B₂
  have hdiv_lt : (x % L) / B₁ < B₂ := by
    exact Nat.div_lt_of_lt_mul (by rw [← hadd]; exact Nat.mod_lt x hL_pos)
  have hsh_sum : mrSum (mrShift m1 K₁) ((x % L) / B₁) = mrSum0 (fun j => m (K₁ + j)) (((x % L) / B₁) % B₂) := by
    rw [Nat.mod_eq_of_lt hdiv_lt]; dsimp [mrSum0]
    have hmrQ_eq : ∀ k : ℕ, mrQ (mrShift m1 K₁) k = mrQ (fun j => m (K₁ + (j - 1))) k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        simp only [mrQ, ih, mrShift, m1]
        congr 2
    have hmr_eq : ∀ n : ℕ, mrSum (mrShift m1 K₁) n = mrSum (fun j => m (K₁ + (j - 1))) n := by
      intro n; unfold mrSum mrDigit
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hmrQ_eq j]
      simp only [mrShift, m1]
      congr 2
    exact hmr_eq _
  unfold mrPhaseTrunc; dsimp only [ψ]
  rw [← ePhase_add, ← mul_add]
  congr 2
  have : mrSum0 m (x % L) = mrSum0 m (x % B₁) + mrSum0 (fun j => m (K₁ + j)) (((x % L) / B₁) % B₂) := by
    dsimp only [mrSum0]; rw [hsplit, hmod1, hsh_sum]; rfl
  exact_mod_cast this

set_option maxHeartbeats 4800000 in
/-- **Paper: D14 §7, Lemma `lem:mr_halfscale` (Asymmetric half-scale `U^2`-decoupling)**:
For `0 < K₁ < K₂` with `B₂ = M_{K₂} / M_{K₁} ∣ B₁ = M_{K₁}` and `B₁ ≤ M₀ ≤ L_mod = M_{K₂}`,
the mean-square average of the `B₂`-coprime-filtered phase sum over `y ∈ ℤ/L_mod ℤ` is bounded by
`(144 * 2^M_max) * L_mod^2 * H * Y * (log (2 * B₂))^(M_max + 2) * √‖u2Norm4 B₂ ψ‖`. -/
theorem lem_mr_halfscale {m_seq : ℕ → ℕ} {M_max M₀ m_lo m_hi K₁ K₂ H h : ℕ} {Y γ α : ℝ}
    (hm_lo : ∀ j, 2 ≤ m_seq j) (hm_hi : ∀ j, m_seq j ≤ M_max)
    (_hK₁_pos : 0 < K₁) (hK12 : K₁ < K₂)
    (hdvd : (mrPlace m_seq K₂ / mrPlace m_seq K₁) ∣ mrPlace m_seq K₁)
    (_hB₁_le_M₀ : mrPlace m_seq K₁ ≤ M₀) (hM₀_le_L : M₀ ≤ mrPlace m_seq K₂)
    (hI_M : Ico m_lo m_hi ⊆ Icc M₀ (2 * M₀))
    (hh1 : 1 ≤ h) (hhH : h ≤ H) (hY : 1 ≤ Y) :
    let B₂ := mrPlace m_seq K₂ / mrPlace m_seq K₁
    let L_mod := mrPlace m_seq K₂
    let ψ : ℕ → ℂ := fun u => ePhase (γ * (mrSum0 (fun j => m_seq (K₁ + j)) (u % B₂) : ℝ))
    let M_good := (Ico m_lo m_hi).filter (fun m => (Nat.gcd m B₂ : ℝ) ≤ Y)
    let P_term : ℕ → ℂ := fun n => ∑ m ∈ M_good,
      ePhase (α * (h : ℝ) * (m : ℝ)) * mrPhaseTrunc m_seq γ K₂ (m * (n + h)) *
        starRingEnd ℂ (mrPhaseTrunc m_seq γ K₂ (m * n))
    (1 / (L_mod : ℝ)) * ∑ y ∈ range L_mod, ‖P_term y‖ ^ 2 ≤
      (144 * (2 : ℝ) ^ M_max) * (L_mod : ℝ) ^ 2 * (H : ℝ) * Y *
        (Real.log (2 * (B₂ : ℝ))) ^ (M_max + 2) * Real.sqrt ‖u2Norm4 B₂ ψ‖ := by
  intro B₂ L_mod ψ M_good P_term
  set B₁ := mrPlace m_seq K₁
  have hM2 : 2 ≤ M_max := le_trans (hm_lo 0) (hm_hi 0)
  have hB₁_pos : 0 < B₁ := mrPlace_pos hm_lo K₁
  have hL_eq : L_mod = B₁ * B₂ := by
    have ha := mrPlace_add m_seq K₁ (K₂ - K₁)
    rw [Nat.add_sub_of_le hK12.le] at ha
    dsimp [L_mod, B₁, B₂]; rw [ha, Nat.mul_div_cancel_left _ hB₁_pos]
  have hB₂_eq : B₂ = mrPlace (fun j => m_seq (K₁ + j)) (K₂ - K₁) := by
    have ha := mrPlace_add m_seq K₁ (K₂ - K₁)
    rw [Nat.add_sub_of_le hK12.le] at ha
    dsimp [B₂]; rw [ha, Nat.mul_div_cancel_left _ hB₁_pos]
  have hB₂_ge2 : 2 ≤ B₂ := by
    rw [hB₂_eq, mrPlace_eq_prod]
    calc 2 ≤ 2 ^ (K₂ - K₁) := Nat.le_self_pow (by omega) 2
      _ = ∏ _j ∈ range (K₂ - K₁), 2 := by simp
      _ ≤ ∏ j ∈ range (K₂ - K₁), m_seq (K₁ + j) := Finset.prod_le_prod fun j _ => hm_lo (K₁ + j)
  have hB₂_pos : 0 < B₂ := by omega
  have hL_pos : 0 < L_mod := by rw [hL_eq]; positivity
  have hH_pos : 0 < H := by omega
  -- ψ is B₂-periodic and has unit norm
  have hψ_mod : ∀ u : ℕ, ψ (u % B₂) = ψ u := fun u => by simp [ψ]
  have hψ_norm : ∀ u : ℕ, ‖ψ u‖ = 1 := fun _ => ePhase_norm _
  -- Fourier L^2 and L^∞ bounds on ψ
  have hψ_l2 : ∑ ξ ∈ range B₂, ‖fourierCoeff B₂ ψ ξ‖ ^ 2 = 1 := by
    rw [parseval_fourier_sq hB₂_pos ψ]
    have h1 : ∑ y ∈ range B₂, ‖ψ y‖ ^ 2 = (B₂ : ℝ) := by
      simp [hψ_norm]
    rw [h1]; field_simp [show (B₂ : ℝ) ≠ 0 by positivity]
  have hψ_linf : ∀ ξ ∈ range B₂, ‖fourierCoeff B₂ ψ ξ‖ ^ 2 ≤ Real.sqrt ‖u2Norm4 B₂ ψ‖ := by
    intro ξ hξ
    have h4 := (fourier_pow_four_le_u2Norm4 hB₂_pos ψ).2 ξ (mem_range.mp hξ)
    have hsq : (‖fourierCoeff B₂ ψ ξ‖ ^ 2) ^ 2 ≤ (Real.sqrt ‖u2Norm4 B₂ ψ‖) ^ 2 := by
      rw [Real.sq_sqrt (norm_nonneg _)]; linarith [show (‖fourierCoeff B₂ ψ ξ‖ ^ 2) ^ 2 = ‖fourierCoeff B₂ ψ ξ‖ ^ 4 by ring]
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (Real.sqrt_nonneg _) hsq
  -- B₂ is M_max-smooth
  have hB₂_smooth : ∀ p : ℕ, p.Prime → p ∣ B₂ → p ≤ M_max := by
    intro p hp hpd
    rw [hB₂_eq, mrPlace_eq_prod] at hpd
    have hpd_ex : ∀ (s : Finset ℕ), p ∣ ∏ j ∈ s, m_seq (K₁ + j) → ∃ j ∈ s, p ∣ m_seq (K₁ + j) := by
      intro s; induction s using Finset.induction_on with
      | empty => intro h; have := hp.two_le; have := Nat.le_of_dvd one_pos h; omega
      | insert a s ha ih =>
        intro h; rw [Finset.prod_insert ha] at h
        rcases hp.dvd_mul.mp h with h1 | h2
        · exact ⟨a, mem_insert_self a s, h1⟩
        · rcases ih h2 with ⟨j, hj, hjp⟩; exact ⟨j, mem_insert_of_mem hj, hjp⟩
    rcases hpd_ex (range (K₂ - K₁)) hpd with ⟨j, _, hjm⟩
    exact le_trans (Nat.le_of_dvd (by have := hm_lo (K₁ + j); omega) hjm) (hm_hi (K₁ + j))
  -- Decompose M_good by m₀ = m % B₁ ∈ G₀ and m₁ = m / B₁ ∈ Ico (lo m₀) (hi m₀)
  set G₀ := (range B₁).filter (fun m₀ => (Nat.gcd m₀ B₂ : ℝ) ≤ Y)
  let lo_m (m₀ : ℕ) : ℕ := if m_lo ≤ m₀ then 0 else (m_lo - m₀ + B₁ - 1) / B₁
  let hi_m (m₀ : ℕ) : ℕ := if m_hi ≤ m₀ then 0 else (m_hi - m₀ + B₁ - 1) / B₁
  have hI_mem : ∀ m₀ < B₁, ∀ m₁ : ℕ, m₁ ∈ Ico (lo_m m₀) (hi_m m₀) ↔ m₀ + B₁ * m₁ ∈ Ico m_lo m_hi := by
    intro m₀ hm₀ m₁; rw [mem_Ico, mem_Ico]
    have hceil_iff : ∀ a : ℕ, (if a ≤ m₀ then 0 else (a - m₀ + B₁ - 1) / B₁) ≤ m₁ ↔ a ≤ m₀ + B₁ * m₁ := by
      intro a; split_ifs with ha
      · constructor <;> intro _ <;> omega
      · constructor
        · intro hle
          have hdm := Nat.div_add_mod (a - m₀ + B₁ - 1) B₁
          have hmod := Nat.mod_lt (a - m₀ + B₁ - 1) hB₁_pos
          have hmul : B₁ * ((a - m₀ + B₁ - 1) / B₁) ≤ B₁ * m₁ := Nat.mul_le_mul_left B₁ hle
          omega
        · intro hle
          have hsub : a - m₀ ≤ B₁ * m₁ := by omega
          have hmul : B₁ * m₁ + B₁ = B₁ * (m₁ + 1) := by ring
          have h1 : a - m₀ + B₁ - 1 < B₁ * (m₁ + 1) := by omega
          have h2 := Nat.div_lt_of_lt_mul h1
          omega
    have hlt_iff : m₁ < (if m_hi ≤ m₀ then 0 else (m_hi - m₀ + B₁ - 1) / B₁) ↔ m₀ + B₁ * m₁ < m_hi := by
      have h := hceil_iff m_hi; omega
    exact and_congr (hceil_iff m_lo) hlt_iff
  have hI_len : ∀ m₀ < B₁, (Ico (lo_m m₀) (hi_m m₀)).card ≤ 2 * B₂ := by
    intro m₀ hm₀
    by_cases hle : hi_m m₀ ≤ lo_m m₀
    · rw [Nat.card_Ico]; omega
    · push Not at hle
      have hlo_in : m₀ + B₁ * lo_m m₀ ∈ Ico m_lo m_hi := (hI_mem m₀ hm₀ (lo_m m₀)).mp (mem_Ico.mpr ⟨le_rfl, hle⟩)
      have hhi_in : m₀ + B₁ * (hi_m m₀ - 1) ∈ Ico m_lo m_hi := (hI_mem m₀ hm₀ (hi_m m₀ - 1)).mp (mem_Ico.mpr ⟨by omega, by omega⟩)
      have hlo_I := mem_Icc.mp (hI_M hlo_in)
      have hhi_I := mem_Icc.mp (hI_M hhi_in)
      have hdiff : B₁ * (hi_m m₀ - 1 - lo_m m₀) ≤ M₀ := by
        have : (m₀ + B₁ * (hi_m m₀ - 1)) - (m₀ + B₁ * lo_m m₀) ≤ M₀ := by omega
        have hmul : B₁ * (hi_m m₀ - 1 - lo_m m₀) = B₁ * (hi_m m₀ - 1) - B₁ * lo_m m₀ := Nat.mul_sub_left_distrib _ _ _
        omega
      have hdiv : hi_m m₀ - 1 - lo_m m₀ ≤ B₂ := by
        have : B₁ * (hi_m m₀ - 1 - lo_m m₀) ≤ B₁ * B₂ := le_trans hdiff (by rwa [← hL_eq])
        exact Nat.le_of_mul_le_mul_left this hB₁_pos
      rw [Nat.card_Ico]; omega
  -- Define inner T(m₀, y₀) and bound it via Parseval + Cauchy-Schwarz + Dirichlet L^1
  let T_inner (m₀ y₀ : ℕ) : ℝ :=
    let q₀ := (m₀ * y₀) / B₁
    let q₁ := (m₀ * (y₀ + h)) / B₁
    (1 / (B₂ : ℝ)) * ∑ y₁ ∈ range B₂,
      ‖∑ m₁ ∈ Ico (lo_m m₀) (hi_m m₀),
        ePhase (α * (h : ℝ) * (B₁ : ℝ) * (m₁ : ℝ)) *
        ψ (q₁ + m₀ * y₁ + m₁ * (y₀ + h)) *
        starRingEnd ℂ (ψ (q₀ + m₀ * y₁ + m₁ * y₀))‖ ^ 2
  have hT_bound : ∀ m₀ ∈ G₀, ∀ y₀ ∈ range B₁,
      T_inner m₀ y₀ ≤ 144 * Y * (H : ℝ) * (Nat.gcd (y₀ + h) B₂ : ℝ) *
        (B₂ : ℝ) ^ 2 * (Real.log (2 * (B₂ : ℝ))) ^ 2 * Real.sqrt ‖u2Norm4 B₂ ψ‖ := by
    intro m₀ hm₀ y₀ _
    have hm₀_lt : m₀ < B₁ := mem_range.mp (mem_filter.mp hm₀).1
    have hm₀_gcd : (Nat.gcd m₀ B₂ : ℝ) ≤ Y := (mem_filter.mp hm₀).2
    set q₀ := (m₀ * y₀) / B₁
    set q₁ := (m₀ * (y₀ + h)) / B₁
    let Fhat (θ : ℝ) : ℂ := ∑ m₁ ∈ Ico (lo_m m₀) (hi_m m₀), ePhase ((α * (h : ℝ) * (B₁ : ℝ) + θ) * (m₁ : ℝ))
    let A_coeff (r : ℕ) : ℂ := ∑ ξ₁ ∈ range B₂, ∑ ξ₂ ∈ range B₂,
      if (m₀ * ((ξ₁ + B₂ - ξ₂) % B₂)) % B₂ = r then
        fourierCoeff B₂ ψ ξ₁ * starRingEnd ℂ (fourierCoeff B₂ ψ ξ₂) *
        ePhase ((((ξ₁ * q₁ : ℕ) : ℝ) - ((ξ₂ * q₀ : ℕ) : ℝ)) / (B₂ : ℝ)) *
        Fhat ((((ξ₁ * (y₀ + h) : ℕ) : ℝ) - ((ξ₂ * y₀ : ℕ) : ℝ)) / (B₂ : ℝ))
      else 0
    -- Expand inner sum over m₁ into Fourier series in y₁ mod B₂
    have hexp_y₁ : ∀ y₁ ∈ range B₂,
        ∑ m₁ ∈ Ico (lo_m m₀) (hi_m m₀),
          ePhase (α * (h : ℝ) * (B₁ : ℝ) * (m₁ : ℝ)) *
          ψ (q₁ + m₀ * y₁ + m₁ * (y₀ + h)) *
          starRingEnd ℂ (ψ (q₀ + m₀ * y₁ + m₁ * y₀)) =
        ∑ r ∈ range B₂, A_coeff r * ePhase (((r * y₁ : ℕ) : ℝ) / (B₂ : ℝ)) := by
      intro y₁ _
      have h1 : ∀ m₁ ∈ Ico (lo_m m₀) (hi_m m₀),
          ePhase (α * (h : ℝ) * (B₁ : ℝ) * (m₁ : ℝ)) *
          ψ (q₁ + m₀ * y₁ + m₁ * (y₀ + h)) *
          starRingEnd ℂ (ψ (q₀ + m₀ * y₁ + m₁ * y₀)) =
          ∑ ξ₁ ∈ range B₂, ∑ ξ₂ ∈ range B₂,
            fourierCoeff B₂ ψ ξ₁ * starRingEnd ℂ (fourierCoeff B₂ ψ ξ₂) *
            ePhase ((((ξ₁ * q₁ : ℕ) : ℝ) - ((ξ₂ * q₀ : ℕ) : ℝ)) / (B₂ : ℝ)) *
            ePhase ((α * (h : ℝ) * (B₁ : ℝ) + (((ξ₁ * (y₀ + h) : ℕ) : ℝ) - ((ξ₂ * y₀ : ℕ) : ℝ)) / (B₂ : ℝ)) * (m₁ : ℝ)) *
            ePhase (((((m₀ * ((ξ₁ + B₂ - ξ₂) % B₂)) % B₂) * y₁ : ℕ) : ℝ) / (B₂ : ℝ)) := by
        intro m₁ _
        have hinv1 := (fourier_inversion_mod hB₂_pos ψ (q₁ + m₀ * y₁ + m₁ * (y₀ + h))).symm
        have hinv2 := (fourier_inversion_mod hB₂_pos ψ (q₀ + m₀ * y₁ + m₁ * y₀)).symm
        rw [hψ_mod] at hinv1 hinv2
        rw [hinv1, hinv2, map_sum]
        have hexp : ePhase (α * (h : ℝ) * (B₁ : ℝ) * (m₁ : ℝ)) *
            (∑ ξ₁ ∈ range B₂, fourierCoeff B₂ ψ ξ₁ * ePhase (((ξ₁ * (q₁ + m₀ * y₁ + m₁ * (y₀ + h)) : ℕ) : ℝ) / (B₂ : ℝ))) *
            (∑ ξ₂ ∈ range B₂, starRingEnd ℂ (fourierCoeff B₂ ψ ξ₂ * ePhase (((ξ₂ * (q₀ + m₀ * y₁ + m₁ * y₀) : ℕ) : ℝ) / (B₂ : ℝ)))) =
            ∑ ξ₁ ∈ range B₂, ∑ ξ₂ ∈ range B₂,
              ePhase (α * (h : ℝ) * (B₁ : ℝ) * (m₁ : ℝ)) *
              (fourierCoeff B₂ ψ ξ₁ * ePhase (((ξ₁ * (q₁ + m₀ * y₁ + m₁ * (y₀ + h)) : ℕ) : ℝ) / (B₂ : ℝ))) *
              starRingEnd ℂ (fourierCoeff B₂ ψ ξ₂ * ePhase (((ξ₂ * (q₀ + m₀ * y₁ + m₁ * y₀) : ℕ) : ℝ) / (B₂ : ℝ))) := by
          rw [Finset.mul_sum (s := range B₂) (a := ePhase _), Finset.sum_mul]
          refine Finset.sum_congr rfl fun ξ₁ _ => by rw [Finset.mul_sum]
        rw [hexp]
        refine Finset.sum_congr rfl fun ξ₁ _ => ?_
        refine Finset.sum_congr rfl fun ξ₂ hξ₂ => ?_
        have hξ₂_lt : ξ₂ < B₂ := mem_range.mp hξ₂
        rw [map_mul, ePhase_conj]
        have hmod_y₁ : ePhase (((((m₀ * ((ξ₁ + B₂ - ξ₂) % B₂)) % B₂) * y₁ : ℕ) : ℝ) / (B₂ : ℝ)) =
            ePhase ((((ξ₁ * (m₀ * y₁) : ℕ) : ℝ) - ((ξ₂ * (m₀ * y₁) : ℕ) : ℝ)) / (B₂ : ℝ)) := by
          have hdvd_z : (B₂ : ℤ) ∣ (((((m₀ * ((ξ₁ + B₂ - ξ₂) % B₂)) % B₂) * y₁ : ℕ) : ℤ) -
              (((ξ₁ * (m₀ * y₁) : ℕ) : ℤ) - ((ξ₂ * (m₀ * y₁) : ℕ) : ℤ))) := by
            have h1 : (((m₀ * ((ξ₁ + B₂ - ξ₂) % B₂)) % B₂ : ℕ) : ℤ) ≡ (m₀ : ℤ) * ((ξ₁ : ℤ) - (ξ₂ : ℤ)) [ZMOD (B₂ : ℤ)] := by
              rw [Int.ModEq, Int.natCast_emod, Int.emod_emod, Int.natCast_mul, Int.natCast_emod]
              have hsub : ((ξ₁ + B₂ - ξ₂ : ℕ) : ℤ) = (ξ₁ : ℤ) + (B₂ : ℤ) - (ξ₂ : ℤ) := by omega
              rw [hsub, Int.mul_emod, Int.emod_emod, show (ξ₁ : ℤ) + (B₂ : ℤ) - (ξ₂ : ℤ) = ((ξ₁ : ℤ) - (ξ₂ : ℤ)) + (B₂ : ℤ) by ring,
                  Int.add_emod_right, ← Int.mul_emod]
            have h2 := h1.mul_right (y₁ : ℤ)
            rw [Int.modEq_iff_dvd] at h2
            rcases h2 with ⟨k, hk⟩
            refine ⟨-k, ?_⟩; push_cast at hk ⊢; linarith
          rcases hdvd_z with ⟨k, hk⟩
          have hdiff : (((((m₀ * ((ξ₁ + B₂ - ξ₂) % B₂)) % B₂) * y₁ : ℕ) : ℝ) / (B₂ : ℝ)) =
              ((((ξ₁ * (m₀ * y₁) : ℕ) : ℝ) - ((ξ₂ * (m₀ * y₁) : ℕ) : ℝ)) / (B₂ : ℝ)) + (k : ℝ) := by
            have hkr : (((((m₀ * ((ξ₁ + B₂ - ξ₂) % B₂)) % B₂) * y₁ : ℕ) : ℝ) -
                (((ξ₁ * (m₀ * y₁) : ℕ) : ℝ) - ((ξ₂ * (m₀ * y₁) : ℕ) : ℝ))) = (B₂ : ℝ) * (k : ℝ) := by
              have hk' := congrArg (Int.cast (R := ℝ)) hk; push_cast at hk' ⊢; exact hk'
            field_simp [show (B₂ : ℝ) ≠ 0 by positivity]; linarith
          rw [hdiff, ePhase_add, ePhase_int, mul_one]
        rw [hmod_y₁]
        have hphase_eq : ePhase (α * (h : ℝ) * (B₁ : ℝ) * (m₁ : ℝ)) *
            ePhase (((ξ₁ * (q₁ + m₀ * y₁ + m₁ * (y₀ + h)) : ℕ) : ℝ) / (B₂ : ℝ)) *
            ePhase (-(((ξ₂ * (q₀ + m₀ * y₁ + m₁ * y₀) : ℕ) : ℝ) / (B₂ : ℝ))) =
            ePhase ((((ξ₁ * q₁ : ℕ) : ℝ) - ((ξ₂ * q₀ : ℕ) : ℝ)) / (B₂ : ℝ)) *
            ePhase ((α * (h : ℝ) * (B₁ : ℝ) + (((ξ₁ * (y₀ + h) : ℕ) : ℝ) - ((ξ₂ * y₀ : ℕ) : ℝ)) / (B₂ : ℝ)) * (m₁ : ℝ)) *
            ePhase ((((ξ₁ * (m₀ * y₁) : ℕ) : ℝ) - ((ξ₂ * (m₀ * y₁) : ℕ) : ℝ)) / (B₂ : ℝ)) := by
          rw [← ePhase_add, ← ePhase_add, ← ePhase_add, ← ePhase_add]
          congr 1; push_cast; ring
        linear_combination (fourierCoeff B₂ ψ ξ₁ * starRingEnd ℂ (fourierCoeff B₂ ψ ξ₂)) * hphase_eq
      rw [Finset.sum_congr rfl h1]
      -- Swap m₁ inside (ξ₁, ξ₂) and group by r = (m₀ * ((ξ₁ + B₂ - ξ₂) % B₂)) % B₂
      rw [Finset.sum_comm]
      have hswap2 : ∑ ξ₁ ∈ range B₂, ∑ m₁ ∈ Ico (lo_m m₀) (hi_m m₀), ∑ ξ₂ ∈ range B₂,
            fourierCoeff B₂ ψ ξ₁ * starRingEnd ℂ (fourierCoeff B₂ ψ ξ₂) *
            ePhase ((((ξ₁ * q₁ : ℕ) : ℝ) - ((ξ₂ * q₀ : ℕ) : ℝ)) / (B₂ : ℝ)) *
            ePhase ((α * (h : ℝ) * (B₁ : ℝ) + (((ξ₁ * (y₀ + h) : ℕ) : ℝ) - ((ξ₂ * y₀ : ℕ) : ℝ)) / (B₂ : ℝ)) * (m₁ : ℝ)) *
            ePhase (((((m₀ * ((ξ₁ + B₂ - ξ₂) % B₂)) % B₂) * y₁ : ℕ) : ℝ) / (B₂ : ℝ)) =
          ∑ ξ₁ ∈ range B₂, ∑ ξ₂ ∈ range B₂,
            fourierCoeff B₂ ψ ξ₁ * starRingEnd ℂ (fourierCoeff B₂ ψ ξ₂) *
            ePhase ((((ξ₁ * q₁ : ℕ) : ℝ) - ((ξ₂ * q₀ : ℕ) : ℝ)) / (B₂ : ℝ)) *
            Fhat ((((ξ₁ * (y₀ + h) : ℕ) : ℝ) - ((ξ₂ * y₀ : ℕ) : ℝ)) / (B₂ : ℝ)) *
            ePhase (((((m₀ * ((ξ₁ + B₂ - ξ₂) % B₂)) % B₂) * y₁ : ℕ) : ℝ) / (B₂ : ℝ)) := by
        refine Finset.sum_congr rfl fun ξ₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ξ₂ _ => ?_
        dsimp only [Fhat]; rw [← Finset.sum_mul, Finset.mul_sum]
      rw [hswap2]
      -- Expand RHS ∑ r, A_coeff r * ePhase (r * y₁ / B₂)
      dsimp only [A_coeff]
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ₁ _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ₂ _ => ?_
      rw [Finset.sum_ite_eq, if_pos (mem_range.mpr (Nat.mod_lt _ hB₂_pos))]
    -- Apply Parseval in y₁ mod B₂!
    have hT_eq : T_inner m₀ y₀ = ∑ r ∈ range B₂, ‖A_coeff r‖ ^ 2 := by
      dsimp only [T_inner]
      rw [Finset.sum_congr rfl (fun y₁ hy₁ => by rw [hexp_y₁ y₁ hy₁])]
      exact parseval_inv_mod hB₂_pos A_coeff
    rw [hT_eq]
    -- Reindex A_coeff r by u = (ξ₁ + B₂ - ξ₂) % B₂ ∈ range B₂ (with ξ₁ = (ξ₂ + u) % B₂)
    let S_u (u : ℕ) : ℝ := ∑ ξ₂ ∈ range B₂,
      ‖fourierCoeff B₂ ψ ((ξ₂ + u) % B₂)‖ * ‖fourierCoeff B₂ ψ ξ₂‖ *
      ‖Fhat ((((u * (y₀ + h) : ℕ) : ℝ) + ((h * ξ₂ : ℕ) : ℝ)) / (B₂ : ℝ))‖
    have hA_le : ∀ r ∈ range B₂,
        ‖A_coeff r‖ ≤ ∑ u ∈ (range B₂).filter (fun u => (m₀ * u) % B₂ = r), S_u u := by
      intro r _
      -- Rewrite A_coeff r as sum over u with (m₀ * u) % B₂ = r of sum over ξ₂
      have hA_rew : A_coeff r = ∑ u ∈ (range B₂).filter (fun u => (m₀ * u) % B₂ = r),
          ∑ ξ₂ ∈ range B₂,
            fourierCoeff B₂ ψ ((ξ₂ + u) % B₂) * starRingEnd ℂ (fourierCoeff B₂ ψ ξ₂) *
            ePhase ((((((ξ₂ + u) % B₂) * q₁ : ℕ) : ℝ) - ((ξ₂ * q₀ : ℕ) : ℝ)) / (B₂ : ℝ)) *
            Fhat ((((((ξ₂ + u) % B₂) * (y₀ + h) : ℕ) : ℝ) - ((ξ₂ * y₀ : ℕ) : ℝ)) / (B₂ : ℝ)) := by
        dsimp only [A_coeff]
        rw [Finset.sum_comm]
        rw [Finset.sum_comm (s := (range B₂).filter _)]
        refine Finset.sum_congr rfl fun ξ₂ hξ₂ => ?_
        have hξ₂_lt : ξ₂ < B₂ := mem_range.mp hξ₂
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun ξ₁ _ => (ξ₁ + B₂ - ξ₂) % B₂) ?_ ?_ ?_ ?_
        · intro ξ₁ hξ₁; rw [mem_filter] at hξ₁ ⊢
          exact ⟨mem_range.mpr (Nat.mod_lt _ hB₂_pos), hξ₁.2⟩
        · intro a ha b hb heq
          have ha' := mem_range.mp (mem_filter.mp ha).1
          have hb' := mem_range.mp (mem_filter.mp hb).1
          have hmod_a : (ξ₂ + (a + B₂ - ξ₂) % B₂) % B₂ = a := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show ξ₂ + (a + B₂ - ξ₂) = a + B₂ by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt ha']
          have hmod_b : (ξ₂ + (b + B₂ - ξ₂) % B₂) % B₂ = b := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show ξ₂ + (b + B₂ - ξ₂) = b + B₂ by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hb']
          rw [← hmod_a, ← hmod_b, heq]
        · intro u hu; rw [mem_filter, mem_range] at hu
          refine ⟨(ξ₂ + u) % B₂, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hB₂_pos), ?_⟩, ?_⟩
          · have hback : ((ξ₂ + u) % B₂ + B₂ - ξ₂) % B₂ = u := by
              have h1 : (ξ₂ + u) % B₂ < B₂ := Nat.mod_lt _ hB₂_pos
              have hz : ((((ξ₂ + u) % B₂ + B₂ - ξ₂ : ℕ) : ℤ)) % (B₂ : ℤ) = (u : ℤ) := by
                have hsub : (((ξ₂ + u) % B₂ + B₂ - ξ₂ : ℕ) : ℤ) = (((ξ₂ + u) % B₂ : ℕ) : ℤ) + (B₂ : ℤ) - (ξ₂ : ℤ) := by omega
                rw [hsub, show (((ξ₂ + u) % B₂ : ℕ) : ℤ) + (B₂ : ℤ) - (ξ₂ : ℤ) = ((((ξ₂ + u) % B₂ : ℕ) : ℤ) - (ξ₂ : ℤ)) + (B₂ : ℤ) by ring,
                    Int.add_emod_right, Int.sub_emod, Int.natCast_emod, Int.emod_emod, ← Int.sub_emod]
                push_cast; rw [add_sub_cancel_left, Int.emod_eq_of_lt (by omega) (by omega)]
              have hz' : ((((ξ₂ + u) % B₂ + B₂ - ξ₂) % B₂ : ℕ) : ℤ) = (u : ℤ) := by rw [Int.natCast_emod]; exact hz
              exact_mod_cast hz'
            rw [hback]; exact hu.2
          · have h1 : (ξ₂ + u) % B₂ < B₂ := Nat.mod_lt _ hB₂_pos
            have hz : ((((ξ₂ + u) % B₂ + B₂ - ξ₂ : ℕ) : ℤ)) % (B₂ : ℤ) = (u : ℤ) := by
              have hsub : (((ξ₂ + u) % B₂ + B₂ - ξ₂ : ℕ) : ℤ) = (((ξ₂ + u) % B₂ : ℕ) : ℤ) + (B₂ : ℤ) - (ξ₂ : ℤ) := by omega
              rw [hsub, show (((ξ₂ + u) % B₂ : ℕ) : ℤ) + (B₂ : ℤ) - (ξ₂ : ℤ) = ((((ξ₂ + u) % B₂ : ℕ) : ℤ) - (ξ₂ : ℤ)) + (B₂ : ℤ) by ring,
                  Int.add_emod_right, Int.sub_emod, Int.natCast_emod, Int.emod_emod, ← Int.sub_emod]
              push_cast; rw [add_sub_cancel_left, Int.emod_eq_of_lt (by omega) (by omega)]
            have hz' : ((((ξ₂ + u) % B₂ + B₂ - ξ₂) % B₂ : ℕ) : ℤ) = (u : ℤ) := by rw [Int.natCast_emod]; exact hz
            exact_mod_cast hz'
        · intro ξ₁ hξ₁
          have hξ₁_lt := mem_range.mp (mem_filter.mp hξ₁).1
          have hmod : (ξ₂ + (ξ₁ + B₂ - ξ₂) % B₂) % B₂ = ξ₁ := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show ξ₂ + (ξ₁ + B₂ - ξ₂) = ξ₁ + B₂ by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hξ₁_lt]
          rw [hmod]
      rw [hA_rew]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun u _ => ?_)
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun ξ₂ _ => ?_)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, ePhase_norm, mul_one]
      -- Fhat is 1-periodic in θ, so Fhat((((ξ₂ + u) % B₂) * (y₀ + h) - ξ₂ * y₀) / B₂) = Fhat((u * (y₀ + h) + h * ξ₂) / B₂)
      have hF_eq : Fhat ((((((ξ₂ + u) % B₂) * (y₀ + h) : ℕ) : ℝ) - ((ξ₂ * y₀ : ℕ) : ℝ)) / (B₂ : ℝ)) =
          Fhat ((((u * (y₀ + h) : ℕ) : ℝ) + ((h * ξ₂ : ℕ) : ℝ)) / (B₂ : ℝ)) := by
        dsimp only [Fhat]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        have hdm := Nat.div_add_mod (ξ₂ + u) B₂
        have hshift : (α * (h : ℝ) * (B₁ : ℝ) + (((((ξ₂ + u) % B₂) * (y₀ + h) : ℕ) : ℝ) - ((ξ₂ * y₀ : ℕ) : ℝ)) / (B₂ : ℝ)) * (m₁ : ℝ) =
            (α * (h : ℝ) * (B₁ : ℝ) + ((((u * (y₀ + h) : ℕ) : ℝ) + ((h * ξ₂ : ℕ) : ℝ)) / (B₂ : ℝ))) * (m₁ : ℝ) +
              (((-((((ξ₂ + u) / B₂) * (y₀ + h) * m₁ : ℕ) : ℤ) : ℤ)) : ℝ) := by
          set q := (ξ₂ + u) / B₂
          have h1 : (((ξ₂ + u) % B₂ : ℕ) : ℝ) = (ξ₂ : ℝ) + (u : ℝ) - (B₂ : ℝ) * (q : ℝ) := by
            have : (B₂ : ℝ) * (q : ℝ) + (((ξ₂ + u) % B₂ : ℕ) : ℝ) = (ξ₂ : ℝ) + (u : ℝ) := by
              exact_mod_cast hdm
            linarith
          push_cast; rw [h1]; field_simp [show (B₂ : ℝ) ≠ 0 by positivity]; ring
        rw [hshift, ePhase_add, ePhase_int (-((((ξ₂ + u) / B₂) * (y₀ + h) * m₁ : ℕ) : ℤ)), mul_one]
      rw [hF_eq]
    -- Fiber cardinality bound: # {u < B₂ | (m₀ * u) % B₂ = r} ≤ gcd(m₀, B₂)
    have hfib_card : ∀ r ∈ range B₂, ((range B₂).filter (fun u => (m₀ * u) % B₂ = r)).card ≤ Nat.gcd m₀ B₂ := by
      intro r _
      set d₀ := Nat.gcd m₀ B₂
      set B' := B₂ / d₀
      have hd₀_pos : 0 < d₀ := Nat.gcd_pos_of_pos_right m₀ hB₂_pos
      have hB'_pos : 0 < B' := Nat.div_pos (Nat.le_of_dvd hB₂_pos (Nat.gcd_dvd_right m₀ B₂)) hd₀_pos
      have hdB' : d₀ * B' = B₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right m₀ B₂)
      by_cases hemp : ((range B₂).filter (fun u => (m₀ * u) % B₂ = r)).Nonempty
      · rcases hemp with ⟨u₀, hu₀⟩
        have hu₀_eq := (mem_filter.mp hu₀).2
        have hcop : Nat.Coprime (m₀ / d₀) B' := Nat.coprime_div_gcd_div_gcd hd₀_pos
        have hinj : Set.InjOn (fun u => u / B') ((range B₂).filter (fun u => (m₀ * u) % B₂ = r)) := by
          intro a ha b hb heq
          have ha_eq := (mem_filter.mp ha).2; have hb_eq := (mem_filter.mp hb).2
          have hdvd_ab : (B₂ : ℤ) ∣ (m₀ : ℤ) * ((a : ℤ) - (b : ℤ)) := by
            have h1 := Nat.div_add_mod (m₀ * a) B₂; have h2 := Nat.div_add_mod (m₀ * b) B₂
            refine ⟨((m₀ * a) / B₂ : ℤ) - ((m₀ * b) / B₂ : ℤ), ?_⟩
            zify at h1 h2 ha_eq hb_eq ⊢; linarith
          have hdvd_B' : (B' : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
            have h1 : (d₀ : ℤ) * (B' : ℤ) ∣ (d₀ : ℤ) * ((m₀ / d₀ : ℕ) : ℤ) * ((a : ℤ) - (b : ℤ)) := by
              have hm0 : (m₀ : ℤ) = (d₀ : ℤ) * ((m₀ / d₀ : ℕ) : ℤ) := by
                exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left m₀ B₂)).symm
              have hB2z : (B₂ : ℤ) = (d₀ : ℤ) * (B' : ℤ) := by exact_mod_cast hdB'.symm
              rwa [← hB2z, ← hm0]
            rw [mul_assoc] at h1
            have h2 := (mul_dvd_mul_iff_left (by positivity : (d₀ : ℤ) ≠ 0)).mp h1
            exact IsCoprime.dvd_of_dvd_mul_left (Nat.isCoprime_iff_coprime.mpr hcop.symm) h2
          have hmod_ab : a % B' = b % B' := by
            have h1 : (a : ℤ) ≡ (b : ℤ) [ZMOD (B' : ℤ)] := Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr hdvd_B')
            rw [Int.ModEq, ← Int.natCast_emod, ← Int.natCast_emod] at h1; exact_mod_cast h1
          have hd1 := Nat.div_add_mod a B'; have hd2 := Nat.div_add_mod b B'
          dsimp only at heq; rw [heq, hmod_ab] at hd1; omega
        have hmaps : Set.MapsTo (fun u => u / B') ((range B₂).filter (fun u => (m₀ * u) % B₂ = r)) (range d₀) := by
          intro u hu; rw [Finset.mem_coe, mem_range]
          have hu_lt := mem_range.mp (mem_filter.mp hu).1
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm, hdB']; exact hu_lt)
        calc ((range B₂).filter (fun u => (m₀ * u) % B₂ = r)).card
            ≤ (range d₀).card := Finset.card_le_card_of_injOn _ hmaps hinj
          _ = d₀ := Finset.card_range d₀
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp
    -- Apply Cauchy-Schwarz over u in each fiber r, then sum over r ∈ range B₂
    have hsum_r_le : ∑ r ∈ range B₂, ‖A_coeff r‖ ^ 2 ≤ Y * ∑ u ∈ range B₂, (S_u u) ^ 2 := by
      have h1 : ∀ r ∈ range B₂, ‖A_coeff r‖ ^ 2 ≤
          Y * ∑ u ∈ (range B₂).filter (fun u => (m₀ * u) % B₂ = r), (S_u u) ^ 2 := by
        intro r hr
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((range B₂).filter (fun u => (m₀ * u) % B₂ = r))
          (fun _ => (1 : ℝ)) S_u
        have h2 : (∑ u ∈ (range B₂).filter (fun u => (m₀ * u) % B₂ = r), S_u u) ^ 2 ≤
            (((range B₂).filter (fun u => (m₀ * u) % B₂ = r)).card : ℝ) *
              ∑ u ∈ (range B₂).filter (fun u => (m₀ * u) % B₂ = r), (S_u u) ^ 2 := by simpa using hcs
        have hcard_le : (((range B₂).filter (fun u => (m₀ * u) % B₂ = r)).card : ℝ) ≤ Y :=
          le_trans (by exact_mod_cast hfib_card r hr) hm₀_gcd
        exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (hA_le r hr) 2)
          (le_trans h2 (mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      calc ∑ r ∈ range B₂, ‖A_coeff r‖ ^ 2
          ≤ ∑ r ∈ range B₂, Y * ∑ u ∈ (range B₂).filter (fun u => (m₀ * u) % B₂ = r), (S_u u) ^ 2 :=
            Finset.sum_le_sum h1
        _ = Y * ∑ r ∈ range B₂, ∑ u ∈ (range B₂).filter (fun u => (m₀ * u) % B₂ = r), (S_u u) ^ 2 := by
            rw [← Finset.mul_sum]
        _ = Y * ∑ u ∈ range B₂, (S_u u) ^ 2 := by
            congr 1
            exact Finset.sum_fiberwise_of_maps_to (s := range B₂) (t := range B₂)
              (g := fun u => (m₀ * u) % B₂) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hB₂_pos))
              (f := fun u => (S_u u) ^ 2)
    -- Bound (S_u u)^2 via weighted Cauchy-Schwarz over ξ₂ ∈ range B₂!
    have hSu_sq : ∀ u ∈ range B₂, (S_u u) ^ 2 ≤
        (12 * (H : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ))) * Real.sqrt ‖u2Norm4 B₂ ψ‖ *
          ∑ ξ₂ ∈ range B₂, ‖fourierCoeff B₂ ψ ξ₂‖ ^ 2 *
            ‖Fhat ((((u * (y₀ + h) : ℕ) : ℝ) + ((h * ξ₂ : ℕ) : ℝ)) / (B₂ : ℝ))‖ := by
      intro u _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range B₂)
        (fun ξ₂ => ‖fourierCoeff B₂ ψ ((ξ₂ + u) % B₂)‖ * ‖fourierCoeff B₂ ψ ξ₂‖ *
          Real.sqrt ‖Fhat ((((u * (y₀ + h) : ℕ) : ℝ) + ((h * ξ₂ : ℕ) : ℝ)) / (B₂ : ℝ))‖)
        (fun ξ₂ => Real.sqrt ‖Fhat ((((u * (y₀ + h) : ℕ) : ℝ) + ((h * ξ₂ : ℕ) : ℝ)) / (B₂ : ℝ))‖)
      have hlhs : S_u u = ∑ ξ₂ ∈ range B₂,
          (‖fourierCoeff B₂ ψ ((ξ₂ + u) % B₂)‖ * ‖fourierCoeff B₂ ψ ξ₂‖ *
            Real.sqrt ‖Fhat ((((u * (y₀ + h) : ℕ) : ℝ) + ((h * ξ₂ : ℕ) : ℝ)) / (B₂ : ℝ))‖) *
          Real.sqrt ‖Fhat ((((u * (y₀ + h) : ℕ) : ℝ) + ((h * ξ₂ : ℕ) : ℝ)) / (B₂ : ℝ))‖ := by
        dsimp only [S_u]; refine Finset.sum_congr rfl fun ξ₂ _ => ?_
        rw [mul_assoc (‖fourierCoeff B₂ ψ ((ξ₂ + u) % B₂)‖ * _), Real.mul_self_sqrt (norm_nonneg _), mul_assoc]
      rw [hlhs]
      have hfirst : ∑ ξ₂ ∈ range B₂,
          (‖fourierCoeff B₂ ψ ((ξ₂ + u) % B₂)‖ * ‖fourierCoeff B₂ ψ ξ₂‖ *
            Real.sqrt ‖Fhat ((((u * (y₀ + h) : ℕ) : ℝ) + ((h * ξ₂ : ℕ) : ℝ)) / (B₂ : ℝ))‖) ^ 2 ≤
          Real.sqrt ‖u2Norm4 B₂ ψ‖ * ∑ ξ₂ ∈ range B₂, ‖fourierCoeff B₂ ψ ξ₂‖ ^ 2 *
            ‖Fhat ((((u * (y₀ + h) : ℕ) : ℝ) + ((h * ξ₂ : ℕ) : ℝ)) / (B₂ : ℝ))‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ξ₂ _ => ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg _)]
        have hinf := hψ_linf ((ξ₂ + u) % B₂) (mem_range.mpr (Nat.mod_lt _ hB₂_pos))
        have hnn : 0 ≤ ‖fourierCoeff B₂ ψ ξ₂‖ ^ 2 * ‖Fhat ((((u * (y₀ + h) : ℕ) : ℝ) + ((h * ξ₂ : ℕ) : ℝ)) / (B₂ : ℝ))‖ := by positivity
        nlinarith
      have hsecond : ∑ ξ₂ ∈ range B₂,
          (Real.sqrt ‖Fhat ((((u * (y₀ + h) : ℕ) : ℝ) + ((h * ξ₂ : ℕ) : ℝ)) / (B₂ : ℝ))‖) ^ 2 ≤
          12 * (H : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ)) := by
        have hsq : ∀ ξ₂ ∈ range B₂,
            (Real.sqrt ‖Fhat ((((u * (y₀ + h) : ℕ) : ℝ) + ((h * ξ₂ : ℕ) : ℝ)) / (B₂ : ℝ))‖) ^ 2 =
            ‖∑ m₁ ∈ Ico (lo_m m₀) (hi_m m₀),
              ePhase (((α * (h : ℝ) * (B₁ : ℝ) + ((u * (y₀ + h) : ℕ) : ℝ) / (B₂ : ℝ)) +
                (h : ℝ) * (ξ₂ : ℝ) / (B₂ : ℝ)) * (m₁ : ℝ))‖ := by
          intro ξ₂ _; rw [Real.sq_sqrt (norm_nonneg _)]; dsimp only [Fhat]
          congr 1; refine Finset.sum_congr rfl fun m₁ _ => ?_; congr 1; push_cast; ring
        rw [Finset.sum_congr rfl hsq]
        have hdir := dirichlet_l1_Ico_B2 hB₂_ge2 h (α * (h : ℝ) * (B₁ : ℝ) + ((u * (y₀ + h) : ℕ) : ℝ) / (B₂ : ℝ))
          (hI_len m₀ hm₀_lt)
        have hgcd_H : (Nat.gcd h B₂ : ℝ) ≤ (H : ℝ) := by
          exact_mod_cast le_trans (Nat.gcd_le_left B₂ hh1) hhH
        have hlog_nn : 0 ≤ Real.log (2 * (B₂ : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * B₂))
        calc _ ≤ 12 * (Nat.gcd h B₂ : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ)) := hdir
          _ ≤ 12 * (H : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ)) := by
              have hnn : 0 ≤ 12 * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ)) := by positivity
              nlinarith
      have hprod := mul_le_mul hfirst hsecond (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      linarith [le_trans hcs hprod]
    -- Sum over u ∈ range B₂, swap with ξ₂, apply dirichlet_l1_Ico_B2 with a = y₀ + h, and use hψ_l2 = 1!
    have hsum_u : ∑ u ∈ range B₂, (S_u u) ^ 2 ≤
        (12 * (H : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ))) * Real.sqrt ‖u2Norm4 B₂ ψ‖ *
          (12 * (Nat.gcd (y₀ + h) B₂ : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ))) := by
      calc ∑ u ∈ range B₂, (S_u u) ^ 2
          ≤ ∑ u ∈ range B₂,
              ((12 * (H : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ))) * Real.sqrt ‖u2Norm4 B₂ ψ‖ *
                ∑ ξ₂ ∈ range B₂, ‖fourierCoeff B₂ ψ ξ₂‖ ^ 2 *
                  ‖Fhat ((((u * (y₀ + h) : ℕ) : ℝ) + ((h * ξ₂ : ℕ) : ℝ)) / (B₂ : ℝ))‖) :=
            Finset.sum_le_sum hSu_sq
        _ = (12 * (H : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ))) * Real.sqrt ‖u2Norm4 B₂ ψ‖ *
              ∑ ξ₂ ∈ range B₂, ‖fourierCoeff B₂ ψ ξ₂‖ ^ 2 *
                ∑ u ∈ range B₂, ‖Fhat ((((u * (y₀ + h) : ℕ) : ℝ) + ((h * ξ₂ : ℕ) : ℝ)) / (B₂ : ℝ))‖ := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun ξ₂ _ => by rw [← Finset.mul_sum]
        _ ≤ (12 * (H : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ))) * Real.sqrt ‖u2Norm4 B₂ ψ‖ *
              ∑ ξ₂ ∈ range B₂, ‖fourierCoeff B₂ ψ ξ₂‖ ^ 2 *
                (12 * (Nat.gcd (y₀ + h) B₂ : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ₂ _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) ?_
            · have hrew_u : ∀ u ∈ range B₂,
                  ‖Fhat ((((u * (y₀ + h) : ℕ) : ℝ) + ((h * ξ₂ : ℕ) : ℝ)) / (B₂ : ℝ))‖ =
                  ‖∑ m₁ ∈ Ico (lo_m m₀) (hi_m m₀),
                    ePhase (((α * (h : ℝ) * (B₁ : ℝ) + ((h * ξ₂ : ℕ) : ℝ) / (B₂ : ℝ)) +
                      ((y₀ + h : ℕ) : ℝ) * (u : ℝ) / (B₂ : ℝ)) * (m₁ : ℝ))‖ := by
                intro u _; dsimp only [Fhat]; congr 1; refine Finset.sum_congr rfl fun m₁ _ => ?_; congr 1; push_cast; ring
              rw [Finset.sum_congr rfl hrew_u]
              exact dirichlet_l1_Ico_B2 hB₂_ge2 (y₀ + h) (α * (h : ℝ) * (B₁ : ℝ) + ((h * ξ₂ : ℕ) : ℝ) / (B₂ : ℝ))
                (hI_len m₀ hm₀_lt)
            · have hlog_nn : 0 ≤ Real.log (2 * (B₂ : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * B₂))
              positivity
        _ = (12 * (H : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ))) * Real.sqrt ‖u2Norm4 B₂ ψ‖ *
              (12 * (Nat.gcd (y₀ + h) B₂ : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ))) := by
            rw [← Finset.sum_mul, hψ_l2, one_mul]
    calc ∑ r ∈ range B₂, ‖A_coeff r‖ ^ 2
        ≤ Y * ∑ u ∈ range B₂, (S_u u) ^ 2 := hsum_r_le
      _ ≤ Y * ((12 * (H : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ))) * Real.sqrt ‖u2Norm4 B₂ ψ‖ *
            (12 * (Nat.gcd (y₀ + h) B₂ : ℝ) * (B₂ : ℝ) * Real.log (2 * (B₂ : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_u (by positivity)
      _ = 144 * Y * (H : ℝ) * (Nat.gcd (y₀ + h) B₂ : ℝ) *
            (B₂ : ℝ) ^ 2 * (Real.log (2 * (B₂ : ℝ))) ^ 2 * Real.sqrt ‖u2Norm4 B₂ ψ‖ := by ring
  -- Relate (1 / L_mod) * ∑ y ∈ range L_mod, ‖P_term y‖^2 to B₁ * ∑ m₀ ∈ G₀, (1 / B₁) * ∑ y₀ ∈ range B₁, T_inner m₀ y₀
  have hP_cs : ∀ y₀ ∈ range B₁, ∀ y₁ ∈ range B₂,
      ‖P_term (y₀ + B₁ * y₁)‖ ^ 2 ≤ (B₁ : ℝ) * ∑ m₀ ∈ G₀,
        ‖∑ m₁ ∈ Ico (lo_m m₀) (hi_m m₀),
          ePhase (α * (h : ℝ) * (B₁ : ℝ) * (m₁ : ℝ)) *
          ψ ((m₀ * (y₀ + h)) / B₁ + m₀ * y₁ + m₁ * (y₀ + h)) *
          starRingEnd ℂ (ψ ((m₀ * y₀) / B₁ + m₀ * y₁ + m₁ * y₀))‖ ^ 2 := by
    intro y₀ hy₀ y₁ hy₁
    set y := y₀ + B₁ * y₁
    -- Rewrite P_term y as ∑ m₀ ∈ G₀, c(m₀, y₀) * (inner sum over m₁)
    have hP_rew : P_term y = ∑ m₀ ∈ G₀,
        (ePhase (α * (h : ℝ) * (m₀ : ℝ)) * mrPhaseTrunc m_seq γ K₁ (m₀ * (y₀ + h)) *
          starRingEnd ℂ (mrPhaseTrunc m_seq γ K₁ (m₀ * y₀))) *
        ∑ m₁ ∈ Ico (lo_m m₀) (hi_m m₀),
          ePhase (α * (h : ℝ) * (B₁ : ℝ) * (m₁ : ℝ)) *
          ψ ((m₀ * (y₀ + h)) / B₁ + m₀ * y₁ + m₁ * (y₀ + h)) *
          starRingEnd ℂ (ψ ((m₀ * y₀) / B₁ + m₀ * y₁ + m₁ * y₀)) := by
      dsimp only [P_term]
      have hpart := Finset.sum_fiberwise_of_maps_to (s := M_good) (t := G₀)
        (g := fun m => m % B₁) (fun m hm => by
          rw [mem_filter] at hm ⊢
          refine ⟨mem_range.mpr (Nat.mod_lt m hB₁_pos), ?_⟩
          have hgcd_eq : Nat.gcd (m % B₁) B₂ = Nat.gcd m B₂ := by
            rcases hdvd with ⟨q, hq⟩
            have h1 := Nat.div_add_mod m B₁
            have h2 : m = m % B₁ + (B₁ / B₂ * (m / B₁)) * B₂ := by
              have hq_div : B₁ / B₂ = q := by rw [hq, Nat.mul_div_cancel_left _ hB₂_pos]
              calc m = B₁ * (m / B₁) + m % B₁ := h1.symm
                _ = (B₂ * q) * (m / B₁) + m % B₁ := by rw [hq]
                _ = m % B₁ + (q * (m / B₁)) * B₂ := by ring
                _ = m % B₁ + (B₁ / B₂ * (m / B₁)) * B₂ := by rw [hq_div]
            conv_rhs => rw [h2]
            rw [Nat.gcd_comm (m % B₁), Nat.gcd_comm _ B₂, Nat.gcd_add_mul_right_right]
          rw [hgcd_eq]; exact hm.2)
        (f := fun m => ePhase (α * (h : ℝ) * (m : ℝ)) * mrPhaseTrunc m_seq γ K₂ (m * (y + h)) *
          starRingEnd ℂ (mrPhaseTrunc m_seq γ K₂ (m * y)))
      rw [← hpart]
      refine Finset.sum_congr rfl fun m₀ hm₀ => ?_
      have hm₀_lt := mem_range.mp (mem_filter.mp hm₀).1
      have hm₀_gcd := (mem_filter.mp hm₀).2
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m / B₁) ?_ ?_ ?_ ?_
      · intro m hm; rw [mem_filter] at hm
        have hdecomp : m₀ + B₁ * (m / B₁) = m := by have := Nat.div_add_mod m B₁; rw [hm.2] at this; omega
        exact (hI_mem m₀ hm₀_lt (m / B₁)).mpr (by rw [hdecomp]; exact (mem_filter.mp hm.1).1)
      · intro a ha b hb heq
        have ha2 := (mem_filter.mp ha).2; have hb2 := (mem_filter.mp hb).2
        have h1 := Nat.div_add_mod a B₁; have h2 := Nat.div_add_mod b B₁
        rw [heq, ha2, ← hb2] at h1; omega
      · intro m₁ hm₁
        refine ⟨m₀ + B₁ * m₁, mem_filter.mpr ⟨mem_filter.mpr ⟨(hI_mem m₀ hm₀_lt m₁).mp hm₁, ?_⟩, ?_⟩, ?_⟩
        · rcases hdvd with ⟨q, hq⟩
          have h2 : m₀ + B₁ * m₁ = m₀ + (q * m₁) * B₂ := by rw [hq]; ring
          rw [h2, Nat.gcd_comm, Nat.gcd_add_mul_right_right, Nat.gcd_comm]; exact hm₀_gcd
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm₀_lt]
        · rw [Nat.add_mul_div_left _ _ hB₁_pos, Nat.div_eq_of_lt hm₀_lt, zero_add]
      · intro m hm; rw [mem_filter] at hm
        set m₁ := m / B₁
        have hm_eq : m = m₀ + B₁ * m₁ := by dsimp only [m₁]; have := Nat.div_add_mod m B₁; rw [hm.2] at this; omega
        rw [mrPhaseTrunc_split hm_lo γ hK12 (m * (y + h)), mrPhaseTrunc_split hm_lo γ hK12 (m * y), map_mul]
        -- Compute residues mod B₁ and quotients by B₁ mod B₂ using B₂ ∣ B₁ (so L_mod ∣ B₁^2)
        have hB1_sq : L_mod ∣ B₁ * B₁ := by rw [hL_eq]; exact mul_dvd_mul_left B₁ hdvd
        have hmy_mod1 : (m * y) % B₁ = (m₀ * y₀) % B₁ := by
          rw [hm_eq]; dsimp only [y]
          have : (m₀ + B₁ * m₁) * (y₀ + B₁ * y₁) = m₀ * y₀ + B₁ * (m₀ * y₁ + m₁ * y₀ + B₁ * m₁ * y₁) := by ring
          rw [this, Nat.add_mul_mod_self_left]
        have hmyh_mod1 : (m * (y + h)) % B₁ = (m₀ * (y₀ + h)) % B₁ := by
          rw [hm_eq]; dsimp only [y]
          have : (m₀ + B₁ * m₁) * (y₀ + B₁ * y₁ + h) = m₀ * (y₀ + h) + B₁ * (m₀ * y₁ + m₁ * (y₀ + h) + B₁ * m₁ * y₁) := by ring
          rw [this, Nat.add_mul_mod_self_left]
        have hmy_q : ((m * y) % L_mod) / B₁ % B₂ = ((m₀ * y₀) / B₁ + m₀ * y₁ + m₁ * y₀) % B₂ := by
          rcases hdvd with ⟨q, hq⟩
          have hexp : m * y = (m₀ * y₀) % B₁ + B₁ * ((m₀ * y₀) / B₁ + m₀ * y₁ + m₁ * y₀) + L_mod * (q * m₁ * y₁) := by
            have hdm := Nat.div_add_mod (m₀ * y₀) B₁
            rw [hm_eq]; dsimp only [y]; rw [hL_eq]
            calc (m₀ + B₁ * m₁) * (y₀ + B₁ * y₁)
                = m₀ * y₀ + B₁ * (m₀ * y₁ + m₁ * y₀) + B₁ * B₁ * m₁ * y₁ := by ring
              _ = (B₁ * ((m₀ * y₀) / B₁) + (m₀ * y₀) % B₁) + B₁ * (m₀ * y₁ + m₁ * y₀) + B₁ * (B₂ * q) * m₁ * y₁ := by rw [hdm, hq]
              _ = (m₀ * y₀) % B₁ + B₁ * ((m₀ * y₀) / B₁ + m₀ * y₁ + m₁ * y₀) + B₁ * B₂ * (q * m₁ * y₁) := by ring
          have hdiv_L : ((m * y) % L_mod) / B₁ = ((m * y) / B₁) % B₂ := by
            rw [hL_eq, Nat.mod_mul_right_div_self]
          rw [hdiv_L, Nat.mod_mod, hexp, hL_eq, show B₁ * B₂ * (q * m₁ * y₁) = B₁ * (B₂ * (q * m₁ * y₁)) by ring,
              add_assoc, ← mul_add, Nat.add_mul_div_left _ _ hB₁_pos,
              Nat.div_eq_of_lt (Nat.mod_lt _ hB₁_pos), zero_add, Nat.add_mul_mod_self_left]
        have hmyh_q : ((m * (y + h)) % L_mod) / B₁ % B₂ = ((m₀ * (y₀ + h)) / B₁ + m₀ * y₁ + m₁ * (y₀ + h)) % B₂ := by
          rcases hdvd with ⟨q, hq⟩
          have hexp : m * (y + h) = (m₀ * (y₀ + h)) % B₁ + B₁ * ((m₀ * (y₀ + h)) / B₁ + m₀ * y₁ + m₁ * (y₀ + h)) + L_mod * (q * m₁ * y₁) := by
            have hdm := Nat.div_add_mod (m₀ * (y₀ + h)) B₁
            rw [hm_eq]; dsimp only [y]; rw [hL_eq]
            calc (m₀ + B₁ * m₁) * (y₀ + B₁ * y₁ + h)
                = m₀ * (y₀ + h) + B₁ * (m₀ * y₁ + m₁ * (y₀ + h)) + B₁ * B₁ * m₁ * y₁ := by ring
              _ = (B₁ * ((m₀ * (y₀ + h)) / B₁) + (m₀ * (y₀ + h)) % B₁) + B₁ * (m₀ * y₁ + m₁ * (y₀ + h)) + B₁ * (B₂ * q) * m₁ * y₁ := by rw [hdm, hq]
              _ = (m₀ * (y₀ + h)) % B₁ + B₁ * ((m₀ * (y₀ + h)) / B₁ + m₀ * y₁ + m₁ * (y₀ + h)) + B₁ * B₂ * (q * m₁ * y₁) := by ring
          have hdiv_L : ((m * (y + h)) % L_mod) / B₁ = ((m * (y + h)) / B₁) % B₂ := by
            rw [hL_eq, Nat.mod_mul_right_div_self]
          rw [hdiv_L, Nat.mod_mod, hexp, hL_eq, show B₁ * B₂ * (q * m₁ * y₁) = B₁ * (B₂ * (q * m₁ * y₁)) by ring,
              add_assoc, ← mul_add, Nat.add_mul_div_left _ _ hB₁_pos,
              Nat.div_eq_of_lt (Nat.mod_lt _ hB₁_pos), zero_add, Nat.add_mul_mod_self_left]
        have hK1_my : mrPhaseTrunc m_seq γ K₁ (m * y) = mrPhaseTrunc m_seq γ K₁ (m₀ * y₀) := by
          unfold mrPhaseTrunc; congr 4
        have hK1_myh : mrPhaseTrunc m_seq γ K₁ (m * (y + h)) = mrPhaseTrunc m_seq γ K₁ (m₀ * (y₀ + h)) := by
          unfold mrPhaseTrunc; congr 4
        have hψ1 : ψ (((m * (y + h)) % L_mod) / B₁) = ψ ((m₀ * (y₀ + h)) / B₁ + m₀ * y₁ + m₁ * (y₀ + h)) := by
          rw [← hψ_mod, hmyh_q, hψ_mod]
        have hψ0 : ψ (((m * y) % L_mod) / B₁) = ψ ((m₀ * y₀) / B₁ + m₀ * y₁ + m₁ * y₀) := by
          rw [← hψ_mod, hmy_q, hψ_mod]
        have hα_split : ePhase (α * (h : ℝ) * (m : ℝ)) =
            ePhase (α * (h : ℝ) * (m₀ : ℝ)) * ePhase (α * (h : ℝ) * (B₁ : ℝ) * (m₁ : ℝ)) := by
          rw [← ePhase_add, hm_eq]; congr 1; push_cast; ring
        dsimp only [ψ, L_mod, B₁, B₂] at hψ1 hψ0 ⊢; rw [hK1_my, hK1_myh, hψ1, hψ0, hα_split]; ring
    rw [hP_rew]
    have htri : ‖∑ m₀ ∈ G₀,
        (ePhase (α * (h : ℝ) * (m₀ : ℝ)) * mrPhaseTrunc m_seq γ K₁ (m₀ * (y₀ + h)) *
          starRingEnd ℂ (mrPhaseTrunc m_seq γ K₁ (m₀ * y₀))) *
        ∑ m₁ ∈ Ico (lo_m m₀) (hi_m m₀),
          ePhase (α * (h : ℝ) * (B₁ : ℝ) * (m₁ : ℝ)) *
          ψ ((m₀ * (y₀ + h)) / B₁ + m₀ * y₁ + m₁ * (y₀ + h)) *
          starRingEnd ℂ (ψ ((m₀ * y₀) / B₁ + m₀ * y₁ + m₁ * y₀))‖ ≤
        ∑ m₀ ∈ G₀, ‖∑ m₁ ∈ Ico (lo_m m₀) (hi_m m₀),
          ePhase (α * (h : ℝ) * (B₁ : ℝ) * (m₁ : ℝ)) *
          ψ ((m₀ * (y₀ + h)) / B₁ + m₀ * y₁ + m₁ * (y₀ + h)) *
          starRingEnd ℂ (ψ ((m₀ * y₀) / B₁ + m₀ * y₁ + m₁ * y₀))‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m₀ _ => ?_)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj]
      unfold mrPhaseTrunc; rw [ePhase_norm, ePhase_norm, ePhase_norm]; norm_num
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq G₀ (fun _ => (1 : ℝ)) (fun m₀ =>
      ‖∑ m₁ ∈ Ico (lo_m m₀) (hi_m m₀),
        ePhase (α * (h : ℝ) * (B₁ : ℝ) * (m₁ : ℝ)) *
        ψ ((m₀ * (y₀ + h)) / B₁ + m₀ * y₁ + m₁ * (y₀ + h)) *
        starRingEnd ℂ (ψ ((m₀ * y₀) / B₁ + m₀ * y₁ + m₁ * y₀))‖)
    have hG₀_le : (G₀.card : ℝ) ≤ (B₁ : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by rw [Finset.card_range])
    have hcs' : (∑ m₀ ∈ G₀, ‖∑ m₁ ∈ Ico (lo_m m₀) (hi_m m₀),
        ePhase (α * (h : ℝ) * (B₁ : ℝ) * (m₁ : ℝ)) *
        ψ ((m₀ * (y₀ + h)) / B₁ + m₀ * y₁ + m₁ * (y₀ + h)) *
        starRingEnd ℂ (ψ ((m₀ * y₀) / B₁ + m₀ * y₁ + m₁ * y₀))‖) ^ 2 ≤
        (G₀.card : ℝ) * ∑ m₀ ∈ G₀, ‖∑ m₁ ∈ Ico (lo_m m₀) (hi_m m₀),
          ePhase (α * (h : ℝ) * (B₁ : ℝ) * (m₁ : ℝ)) *
          ψ ((m₀ * (y₀ + h)) / B₁ + m₀ * y₁ + m₁ * (y₀ + h)) *
          starRingEnd ℂ (ψ ((m₀ * y₀) / B₁ + m₀ * y₁ + m₁ * y₀))‖ ^ 2 := by simpa using hcs
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2)
      (le_trans hcs' (mul_le_mul_of_nonneg_right hG₀_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  -- Reindex ∑ y ∈ range L_mod as ∑ y₀ ∈ range B₁, ∑ y₁ ∈ range B₂ and apply hP_cs + hT_bound!
  have hy_split : ∑ y ∈ range L_mod, ‖P_term y‖ ^ 2 =
      ∑ y₀ ∈ range B₁, ∑ y₁ ∈ range B₂, ‖P_term (y₀ + B₁ * y₁)‖ ^ 2 := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun y _ => (y % B₁, y / B₁)) ?_ ?_ ?_ ?_
    · intro y hy; rw [mem_range] at hy; rw [mem_product, mem_range, mem_range]
      exact ⟨Nat.mod_lt y hB₁_pos, Nat.div_lt_of_lt_mul (by rw [← hL_eq]; exact hy)⟩
    · intro a _ b _ heq
      have h1 : a % B₁ = b % B₁ := congrArg Prod.fst heq
      have h2 : a / B₁ = b / B₁ := congrArg Prod.snd heq
      have da := Nat.div_add_mod a B₁; have db := Nat.div_add_mod b B₁
      rw [h1, h2] at da; linarith
    · intro p hp; rw [mem_product, mem_range, mem_range] at hp
      refine ⟨p.1 + B₁ * p.2, mem_range.mpr ?_, ?_⟩
      · rw [hL_eq]; have : (p.2 + 1) * B₁ ≤ B₂ * B₁ := Nat.mul_le_mul_right B₁ hp.2; nlinarith
      · exact Prod.ext (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1])
          (by rw [Nat.add_mul_div_left _ _ hB₁_pos, Nat.div_eq_of_lt hp.1, zero_add])
    · intro y _; have hy_eq : y = y % B₁ + B₁ * (y / B₁) := by have := Nat.div_add_mod y B₁; omega
      exact congrArg (fun z => ‖P_term z‖ ^ 2) hy_eq
  have havg_gcd := avg_gcd_mod_le_divisors hB₁_pos hB₂_pos hdvd h
  have hdiv_bd := card_divisors_smooth_le hM2 hB₂_ge2 hB₂_smooth
  have hG₀_le : (G₀.card : ℝ) ≤ (B₁ : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by rw [Finset.card_range])
  have hL_r : (L_mod : ℝ) = (B₁ : ℝ) * (B₂ : ℝ) := by exact_mod_cast hL_eq
  have hlog_nn : 0 ≤ Real.log (2 * (B₂ : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * B₂))
  calc (1 / (L_mod : ℝ)) * ∑ y ∈ range L_mod, ‖P_term y‖ ^ 2
      = (1 / ((B₁ : ℝ) * (B₂ : ℝ))) * ∑ y₀ ∈ range B₁, ∑ y₁ ∈ range B₂, ‖P_term (y₀ + B₁ * y₁)‖ ^ 2 := by
          rw [hy_split, hL_r]
    _ ≤ (1 / ((B₁ : ℝ) * (B₂ : ℝ))) * ∑ y₀ ∈ range B₁, ∑ y₁ ∈ range B₂,
          ((B₁ : ℝ) * ∑ m₀ ∈ G₀,
            ‖∑ m₁ ∈ Ico (lo_m m₀) (hi_m m₀),
              ePhase (α * (h : ℝ) * (B₁ : ℝ) * (m₁ : ℝ)) *
              ψ ((m₀ * (y₀ + h)) / B₁ + m₀ * y₁ + m₁ * (y₀ + h)) *
              starRingEnd ℂ (ψ ((m₀ * y₀) / B₁ + m₀ * y₁ + m₁ * y₀))‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y₀ hy₀ => Finset.sum_le_sum fun y₁ hy₁ => hP_cs y₀ hy₀ y₁ hy₁) (by positivity)
    _ = (B₁ : ℝ) * ∑ m₀ ∈ G₀, (1 / (B₁ : ℝ)) * ∑ y₀ ∈ range B₁, T_inner m₀ y₀ := by
        have h1 : ∀ y₀ ∈ range B₁,
            ∑ y₁ ∈ range B₂, (B₁ : ℝ) * ∑ m₀ ∈ G₀,
              ‖∑ m₁ ∈ Ico (lo_m m₀) (hi_m m₀),
                ePhase (α * (h : ℝ) * (B₁ : ℝ) * (m₁ : ℝ)) *
                ψ ((m₀ * (y₀ + h)) / B₁ + m₀ * y₁ + m₁ * (y₀ + h)) *
                starRingEnd ℂ (ψ ((m₀ * y₀) / B₁ + m₀ * y₁ + m₁ * y₀))‖ ^ 2 =
            (B₁ : ℝ) * (B₂ : ℝ) * ∑ m₀ ∈ G₀, T_inner m₀ y₀ := by
          intro y₀ _; rw [← Finset.mul_sum, Finset.sum_comm]
          dsimp only [T_inner]; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₀ _ => by field_simp [show (B₂ : ℝ) ≠ 0 by positivity]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← mul_assoc]
        have hcancel : (1 / ((B₁ : ℝ) * (B₂ : ℝ))) * ((B₁ : ℝ) * (B₂ : ℝ)) = 1 := by
          field_simp [show (B₁ : ℝ) ≠ 0 by positivity, show (B₂ : ℝ) ≠ 0 by positivity]
        rw [hcancel, one_mul, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₀ _ => by field_simp [show (B₁ : ℝ) ≠ 0 by positivity]
    _ ≤ (B₁ : ℝ) * ∑ _m₀ ∈ G₀, (1 / (B₁ : ℝ)) * ∑ y₀ ∈ range B₁,
          (144 * Y * (H : ℝ) * (Nat.gcd (y₀ + h) B₂ : ℝ) *
            (B₂ : ℝ) ^ 2 * (Real.log (2 * (B₂ : ℝ))) ^ 2 * Real.sqrt ‖u2Norm4 B₂ ψ‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m₀ hm₀ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y₀ hy₀ => hT_bound m₀ hm₀ y₀ hy₀) (by positivity)) (by positivity)
    _ = (B₁ : ℝ) * (G₀.card : ℝ) *
          ((1 / (B₁ : ℝ)) * ∑ y₀ ∈ range B₁, (Nat.gcd (y₀ + h) B₂ : ℝ)) *
          (144 * Y * (H : ℝ) * (B₂ : ℝ) ^ 2 * (Real.log (2 * (B₂ : ℝ))) ^ 2 * Real.sqrt ‖u2Norm4 B₂ ψ‖) := by
        have hpull : ∑ y₀ ∈ range B₁,
            (144 * Y * (H : ℝ) * (Nat.gcd (y₀ + h) B₂ : ℝ) *
              (B₂ : ℝ) ^ 2 * (Real.log (2 * (B₂ : ℝ))) ^ 2 * Real.sqrt ‖u2Norm4 B₂ ψ‖) =
            (∑ y₀ ∈ range B₁, (Nat.gcd (y₀ + h) B₂ : ℝ)) *
              (144 * Y * (H : ℝ) * (B₂ : ℝ) ^ 2 * (Real.log (2 * (B₂ : ℝ))) ^ 2 * Real.sqrt ‖u2Norm4 B₂ ψ‖) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hpull, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (B₁ : ℝ) * (B₁ : ℝ) * ((2 : ℝ) ^ M_max * (Real.log (2 * (B₂ : ℝ))) ^ M_max) *
          (144 * Y * (H : ℝ) * (B₂ : ℝ) ^ 2 * (Real.log (2 * (B₂ : ℝ))) ^ 2 * Real.sqrt ‖u2Norm4 B₂ ψ‖) := by
        have h1 : (B₁ : ℝ) * (G₀.card : ℝ) ≤ (B₁ : ℝ) * (B₁ : ℝ) := mul_le_mul_of_nonneg_left hG₀_le (by positivity)
        have h2 : (1 / (B₁ : ℝ)) * ∑ y₀ ∈ range B₁, (Nat.gcd (y₀ + h) B₂ : ℝ) ≤
            (2 : ℝ) ^ M_max * (Real.log (2 * (B₂ : ℝ))) ^ M_max := le_trans havg_gcd hdiv_bd
        have h3 := mul_le_mul h1 h2 (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) (by positivity)
        exact mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (144 * (2 : ℝ) ^ M_max) * (L_mod : ℝ) ^ 2 * (H : ℝ) * Y *
          (Real.log (2 * (B₂ : ℝ))) ^ (M_max + 2) * Real.sqrt ‖u2Norm4 B₂ ψ‖ := by
        rw [hL_r, pow_add]; ring

#print axioms mr_divisibility
#print axioms lem_mr_prelim_a
#print axioms lem_mr_prelim_b
#print axioms lem_mr_u2
#print axioms lem_mr_halfscale

end DigitSums.D14W26Lemmas
