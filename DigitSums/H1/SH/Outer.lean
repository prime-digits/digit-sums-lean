import Mathlib
import DigitSums.H1.SH.Core
import DigitSums.H1.CoveringSpec
import DigitSums.H1.DenCount
import DigitSums.H1.SH.Counting
import DigitSums.H4.DivisorBound

/-!
# `prop:small-height`: the outer reductions (Paper 1 v4.3, Steps 0–1 and the final count)

From the core estimate `CoreBound` for `Λ` and `μ` we derive `Spec_prop_small_height`.
-/

open Finset

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec (e dyadic SfChoice vonMangoldtC moebiusC)

namespace OuterAux

lemma e_add (a b : ℝ) : e (a + b) = e a * e b := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [show (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Additive orthogonality modulo `q`. -/
lemma orth {q : ℕ} (hq : 1 ≤ q) (x c : ℕ) :
    (if x ≡ c [MOD q] then (1 : ℂ) else 0) =
      (1 / (q : ℂ)) * ∑ h ∈ range q, e ((h : ℝ) * ((x : ℝ) - (c : ℝ)) / (q : ℝ)) := by
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hq_r_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  let ζ : ℂ := e (((x : ℝ) - (c : ℝ)) / (q : ℝ))
  have hpow : ∀ h : ℕ, e ((h : ℝ) * ((x : ℝ) - (c : ℝ)) / (q : ℝ)) = ζ ^ h := fun h => by
    dsimp [ζ, e]
    rw [← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  simp_rw [hpow]
  by_cases hmod : x % q = c % q
  · have hζ1 : ζ = 1 := by
      dsimp [ζ, e]
      have hdvd : (q : ℤ) ∣ ((x : ℤ) - (c : ℤ)) :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by exact_mod_cast hmod))
      rcases hdvd with ⟨k, hk⟩
      have hdiv : ((x : ℝ) - (c : ℝ)) / (q : ℝ) = (k : ℝ) := by
        rw [div_eq_iff hq_r_ne]
        have hk' : ((x : ℝ) - (c : ℝ)) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
        linarith
      rw [hdiv]
      have : (2 : ℂ) * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have : x ≡ c [MOD q] := hmod
    simp [this, hζ1, hq_ne]
  · have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      dsimp [ζ, e] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hreal : ((x : ℝ) - (c : ℝ)) / (q : ℝ) = (k : ℝ) := by
        have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hk' : ((((x : ℝ) - (c : ℝ)) / (q : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
            ((k : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [mul_comm, hk]; push_cast; rfl
        exact Complex.ofReal_injective (mul_right_cancel₀ hpi hk')
      have hk_int : (x : ℤ) - (c : ℤ) = (q : ℤ) * k := by
        have hmul : (x : ℝ) - (c : ℝ) = (q : ℝ) * (k : ℝ) := by
          have := (div_eq_iff hq_r_ne).mp hreal; linarith
        exact_mod_cast hmul
      have hmod' : (x : ℤ) % (q : ℤ) = (c : ℤ) % (q : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨k, hk_int⟩)
      exact hmod (by exact_mod_cast hmod')
    have hζq : ζ ^ q = 1 := by
      rw [← hpow q]
      dsimp [e]
      have hcancel : (q : ℝ) * ((x : ℝ) - (c : ℝ)) / (q : ℝ) = ((x : ℤ) - (c : ℤ) : ℝ) := by
        rw [mul_div_cancel_left₀ _ hq_r_ne]; push_cast; rfl
      rw [hcancel]
      have : (2 : ℂ) * Real.pi * Complex.I * (((x : ℤ) - (c : ℤ) : ℝ) : ℂ) =
          (((x : ℤ) - (c : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : ∑ h ∈ range q, ζ ^ h = 0 := by
      have := geom_sum_mul ζ q
      rw [hζq, sub_self] at this
      exact eq_zero_of_ne_zero_of_mul_right_eq_zero (sub_ne_zero.mpr hζ_ne1) this
    have : ¬ x ≡ c [MOD q] := hmod
    simp [this, hgeom]

/-- Counting a residue class in a real interval of length `ℓ`. -/
lemma card_le_of_modEq (S : Finset ℕ) (q r : ℕ) (hq : 0 < q) (x ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hS : ∀ n ∈ S, n ≡ r [MOD q] ∧ x ≤ n ∧ (n : ℝ) ≤ x + ℓ) :
    (#S : ℝ) ≤ ℓ / q + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; positivity
  set m := S.min' hne
  have hm : m ∈ S := S.min'_mem hne
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hmap : ∀ n ∈ S, (n - m) / q ∈ range (⌊ℓ / q⌋₊ + 1) := by
    intro n hn
    have hmn : m ≤ n := S.min'_le n hn
    have hdvd : q ∣ n - m := (Nat.modEq_iff_dvd' hmn).1 (((hS m hm).1).trans (hS n hn).1.symm)
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    rw [le_div_iff₀ hqR]
    have h1 : (((n - m) / q : ℕ) : ℝ) * q = ((n - m : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [h1, Nat.cast_sub hmn]
    linarith [(hS m hm).2.1, (hS n hn).2.2]
  have hinj : Set.InjOn (fun n => (n - m) / q) S := by
    intro n hn n' hn' h
    simp only at h
    have hmn : m ≤ n := S.min'_le n hn
    have hmn' : m ≤ n' := S.min'_le n' hn'
    have hd1 : q ∣ n - m := (Nat.modEq_iff_dvd' hmn).1 (((hS m hm).1).trans (hS n hn).1.symm)
    have hd2 : q ∣ n' - m := (Nat.modEq_iff_dvd' hmn').1 (((hS m hm).1).trans (hS n' hn').1.symm)
    have : n - m = n' - m := by
      rw [← Nat.div_mul_cancel hd1, ← Nat.div_mul_cancel hd2, h]
    omega
  have hcard := card_le_card_of_injOn _ hmap hinj
  rw [card_range] at hcard
  have : ((⌊ℓ / q⌋₊ + 1 : ℕ) : ℝ) ≤ ℓ / q + 1 := by
    push_cast; linarith [Nat.floor_le (div_nonneg hℓ hqR.le)]
  calc (#S : ℝ) ≤ ((⌊ℓ / q⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := this


/-- `q = q₀ q₁` with `q₀ = (q, s^q)`: every prime of `q₀` divides `s`, `(q₁, s) = 1`. -/
lemma q0_props (s q : ℕ) (hs : 1 ≤ s) (hq : 1 ≤ q) :
    Nat.gcd q (s ^ q) ∣ q ∧ 1 ≤ Nat.gcd q (s ^ q) ∧
    (∀ p, p.Prime → p ∣ Nat.gcd q (s ^ q) → p ∣ s) ∧
    Nat.Coprime (q / Nat.gcd q (s ^ q)) s ∧
    Nat.Coprime (Nat.gcd q (s ^ q)) (q / Nat.gcd q (s ^ q)) := by
  set g := Nat.gcd q (s ^ q) with hg
  have hgq : g ∣ q := Nat.gcd_dvd_left _ _
  have hq0 : q ≠ 0 := by omega
  have hs0 : s ≠ 0 := by omega
  have hsq0 : s ^ q ≠ 0 := pow_ne_zero _ hs0
  have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
  have hprime : ∀ p, p.Prime → p ∣ g → p ∣ s := fun p hp hpg =>
    hp.dvd_of_dvd_pow (hpg.trans (Nat.gcd_dvd_right _ _))
  have hcop : Nat.Coprime (q / g) s := by
    apply Nat.coprime_of_dvd
    intro p hp hpq hps
    have hqg0 : q / g ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hgq) (by omega)).ne'
    have h1 : 1 ≤ (q / g).factorization p := (hp.dvd_iff_one_le_factorization hqg0).1 hpq
    have h2 : 1 ≤ s.factorization p := (hp.dvd_iff_one_le_factorization hs0).1 hps
    rw [Nat.factorization_div hgq, hg, Nat.factorization_gcd hq0 hsq0, Nat.factorization_pow] at h1
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.inf_apply, Finsupp.smul_apply,
      smul_eq_mul] at h1
    have h3 : q.factorization p < q := Nat.factorization_lt p hq0
    have h4 : q ≤ q * s.factorization p := Nat.le_mul_of_pos_right _ h2
    have : q.factorization p ⊓ q * s.factorization p = q.factorization p :=
      inf_eq_left.2 (by omega)
    rw [this] at h1
    omega
  refine ⟨hgq, hg1, hprime, hcop, ?_⟩
  have : Nat.Coprime (q / g) (s ^ q) := Nat.Coprime.pow_right _ hcop
  exact (this.coprime_dvd_right (Nat.gcd_dvd_right _ _)).symm

lemma norm_f_le (f : ℕ → ℂ) (hf : f ∈ ({vonMangoldtC, moebiusC} : Set (ℕ → ℂ))) {N : ℝ}
    (hN : 2 ≤ N) (n : ℕ) (hn : (n : ℝ) ≤ 2 * N) : ‖f n‖ ≤ Real.log (2 * N) := by
  have hlog1 : 1 ≤ Real.log (2 * N) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  rcases hf with rfl | rfl
  · simp only [vonMangoldtC, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp; linarith
    · exact Real.log_le_log (by exact_mod_cast hn0) hn
  · simp only [moebiusC, Complex.norm_intCast]
    refine le_trans ?_ hlog1
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one

lemma phase (h : ℤ) (s q0 j : ℕ) (_hs : 0 < s) (_hq : 0 < q0) (n : ℕ) :
    e ((h : ℝ) * n / s) * e ((j : ℝ) * n / q0) =
      e (((DenCount.xj h s q0 j).num : ℝ) * n / (DenCount.sj h s q0 j)) := by
  rw [← e_add]
  congr 1
  have hx : ((DenCount.xj h s q0 j : ℚ) : ℝ) = (h : ℝ) / s + (j : ℝ) / q0 := by
    simp [DenCount.xj]
  rw [Rat.cast_def] at hx
  simp only [DenCount.sj]
  have hden : ((DenCount.xj h s q0 j).den : ℝ) ≠ 0 := by
    exact_mod_cast (DenCount.xj h s q0 j).den_pos.ne'
  rw [show ((DenCount.xj h s q0 j).num : ℝ) * n / ((DenCount.xj h s q0 j).den : ℝ) =
    (((DenCount.xj h s q0 j).num : ℝ) / ((DenCount.xj h s q0 j).den : ℝ)) * n by ring, hx]
  ring

lemma wI_facts (Δ L U x : ℝ) (hΔ : 0 < Δ) :
    0 ≤ wI Real.smoothTransition Δ L U x ∧ wI Real.smoothTransition Δ L U x ≤ 1 ∧
    (x < L → wI Real.smoothTransition Δ L U x = 0) ∧
    (U < x → wI Real.smoothTransition Δ L U x = 0) ∧
    (L + Δ ≤ x → x ≤ U - Δ → wI Real.smoothTransition Δ L U x = 1) := by
  unfold wI
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_,
    ?_, ?_, ?_⟩
  · calc Real.smoothTransition ((x - L) / Δ) * Real.smoothTransition ((U - x) / Δ) ≤ 1 * 1 :=
          mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
            (Real.smoothTransition.nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · intro hx
    have : (x - L) / Δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le
    rw [Real.smoothTransition.zero_of_nonpos this, zero_mul]
  · intro hx
    have : (U - x) / Δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le
    rw [Real.smoothTransition.zero_of_nonpos this, mul_zero]
  · intro h1 h2
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hΔ).2 (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div hΔ).2 (by linarith)), mul_one]

/-- Step 1 for one modulus: detect `n ≡ a (q₀)` additively and merge the twists. -/
lemma step1_q (F : ℕ → ℂ) (h : ℤ) (s q0 q1 a : ℕ) (hs : 0 < s) (hq0 : 0 < q0)
    (hcop : Nat.Coprime q0 q1) (S : Finset ℕ) :
    ‖∑ n ∈ S, if n ≡ a [MOD q0 * q1] then F n * e ((h : ℝ) * n / s) else 0‖ ≤
      (1 / (q0 : ℝ)) * ∑ j ∈ range q0,
        ‖∑ n ∈ S, if n ≡ a [MOD q1] then
            F n * e (((DenCount.xj h s q0 j).num : ℝ) * n / (DenCount.sj h s q0 j)) else 0‖ := by
  have hterm : ∀ n, (if n ≡ a [MOD q0 * q1] then F n * e ((h : ℝ) * n / s) else 0) =
      (1 / (q0 : ℂ)) * ∑ j ∈ range q0, e (-((j : ℝ) * a / q0)) *
        (if n ≡ a [MOD q1] then
            F n * e (((DenCount.xj h s q0 j).num : ℝ) * n / (DenCount.sj h s q0 j)) else 0) := by
    intro n
    have horth := orth (Nat.one_le_iff_ne_zero.2 hq0.ne') n a
    by_cases h1 : n ≡ a [MOD q1]
    · have hiff : n ≡ a [MOD q0 * q1] ↔ n ≡ a [MOD q0] := by
        rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]; tauto
      simp only [h1, ite_true]
      have : (if n ≡ a [MOD q0 * q1] then F n * e ((h : ℝ) * n / s) else 0) =
          (if n ≡ a [MOD q0] then (1 : ℂ) else 0) * (F n * e ((h : ℝ) * n / s)) := by
        by_cases h2 : n ≡ a [MOD q0]
        · simp [h2, hiff.2 h2]
        · simp [h2, mt hiff.1 h2]
      rw [this, horth, mul_assoc, sum_mul]
      refine congrArg (fun z => (1 / (q0 : ℂ)) * z) (sum_congr rfl fun j _ => ?_)
      rw [← phase h s q0 j hs hq0 n]
      have : e ((j : ℝ) * ((n : ℝ) - (a : ℝ)) / (q0 : ℝ)) =
          e (-((j : ℝ) * a / q0)) * e ((j : ℝ) * n / q0) := by
        rw [← e_add]; congr 1; ring
      rw [this]; ring
    · have h2 : ¬ n ≡ a [MOD q0 * q1] := fun h2 => h1 (Nat.ModEq.of_mul_left q0 h2)
      simp [h1, h2]
  simp_rw [hterm]
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum]
  rw [norm_mul]
  have hq0R : (0 : ℝ) < q0 := by exact_mod_cast hq0
  have : ‖(1 / (q0 : ℂ))‖ = 1 / (q0 : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [this]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_e, one_mul]

/-- Step 0 for one modulus: replace the sharp cut-off by the smooth weight `w_I`. -/
lemma step0_q (f : ℕ → ℂ) (N Δ β : ℝ) (h : ℤ) (s q a : ℕ) (L U : ℝ) (hq : 0 < q)
    (hN : 2 ≤ N) (hΔ : 0 < Δ) (hL : N ≤ L)
    (hf : ∀ n : ℕ, (n : ℝ) ≤ 2 * N → ‖f n‖ ≤ Real.log (2 * N)) :
    ‖∑ n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊,
        if L ≤ n ∧ (n : ℝ) ≤ U ∧ n ≡ a [MOD q] then f n * e (((h : ℝ) / s + β) * n) else 0‖ ≤
      (if L + 2 * Δ ≤ U then
        ‖∑ n ∈ Icc 1 ⌊2 * N⌋₊, if n ≡ a [MOD q] then
            f n * Fw Real.smoothTransition Δ L U β n * e ((h : ℝ) * n / s) else 0‖ else 0)
      + 2 * (Δ / q + 1) * Real.log (2 * N) := by
  set I := Icc 1 ⌊2 * N⌋₊ with hIdef
  set lg := Real.log (2 * N) with hlgdef
  have hlg : 0 ≤ lg := Real.log_nonneg (by linarith)
  set P : ℕ → Prop := fun n =>
    n ≡ a [MOD q] ∧ L ≤ (n : ℝ) ∧ (n : ℝ) ≤ U ∧ ((n : ℝ) < L + Δ ∨ U - Δ < n) with hPdef
  set bad := I.filter P with hbaddef
  have hbad : (#bad : ℝ) ≤ 2 * (Δ / q + 1) := by
    set S1 := I.filter (fun n => n ≡ a [MOD q] ∧ L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + Δ)
    set S2 := I.filter (fun n => n ≡ a [MOD q] ∧ U - Δ ≤ (n : ℝ) ∧ (n : ℝ) ≤ U - Δ + Δ)
    have hsub : bad ⊆ S1 ∪ S2 := by
      intro n hn
      simp only [bad, P, mem_filter] at hn
      rw [mem_union, mem_filter, mem_filter]
      rcases hn.2.2.2.2 with h1 | h1
      · left; exact ⟨hn.1, hn.2.1, hn.2.2.1, by linarith⟩
      · right; exact ⟨hn.1, hn.2.1, by linarith, by linarith [hn.2.2.2.1]⟩
    have c1 := card_le_of_modEq S1 q a hq L Δ hΔ.le (fun n hn => (mem_filter.1 hn).2)
    have c2 := card_le_of_modEq S2 q a hq (U - Δ) Δ hΔ.le (fun n hn => (mem_filter.1 hn).2)
    have := (card_le_card hsub).trans (card_union_le _ _)
    calc (#bad : ℝ) ≤ ((#S1 + #S2 : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ _ := by push_cast; linarith
  have hN1 : 1 ≤ ⌈N⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
  have hA : (∑ n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊,
        if L ≤ n ∧ (n : ℝ) ≤ U ∧ n ≡ a [MOD q] then f n * e (((h : ℝ) / s + β) * n) else 0) =
      ∑ n ∈ I, if L ≤ n ∧ (n : ℝ) ≤ U ∧ n ≡ a [MOD q] then
        f n * e (((h : ℝ) / s + β) * n) else 0 := by
    apply sum_subset
    · intro n hn; simp only [mem_Icc, I] at hn ⊢; exact ⟨le_trans hN1 hn.1, hn.2⟩
    · intro n hn hn'
      simp only [mem_Icc, I, not_and, not_le] at hn hn'
      have h1 : n < ⌈N⌉₊ := by
        by_contra hc; exact absurd (hn' (not_lt.1 hc)) (not_lt.2 hn.2)
      have : (n : ℝ) < N := Nat.lt_ceil.1 h1
      rw [ite_eq_right]; intro hc; linarith [hc.1]
  rw [hA]
  have hIle : ∀ n ∈ I, (n : ℝ) ≤ 2 * N := fun n hn =>
    (Nat.le_floor_iff (by linarith)).1 (mem_Icc.1 hn).2
  have hsumbad : ∑ n ∈ I, (if P n then lg else 0) = #bad * lg := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hbadlg : (#bad : ℝ) * lg ≤ 2 * (Δ / q + 1) * lg := mul_le_mul_of_nonneg_right hbad hlg
  have hephase : ∀ n : ℕ, e (((h : ℝ) / s + β) * n) = e ((h : ℝ) * n / s) * e (β * n) := by
    intro n; rw [← e_add]; congr 1; ring
  split_ifs with hlong
  · -- long interval
    have hterm : ∀ n ∈ I,
        ‖(if L ≤ n ∧ (n : ℝ) ≤ U ∧ n ≡ a [MOD q] then f n * e (((h : ℝ) / s + β) * n) else 0) -
          (if n ≡ a [MOD q] then
            f n * Fw Real.smoothTransition Δ L U β n * e ((h : ℝ) * n / s) else 0)‖ ≤
        if P n then lg else 0 := by
      intro n hn
      have hfn := hf n (hIle n hn)
      obtain ⟨w0, w1, wL, wU, wmid⟩ := wI_facts Δ L U n hΔ
      by_cases hmod : n ≡ a [MOD q]
      · set ind : ℝ := if L ≤ (n : ℝ) ∧ (n : ℝ) ≤ U then 1 else 0 with hind
        have key : (if L ≤ n ∧ (n : ℝ) ≤ U ∧ n ≡ a [MOD q] then
              f n * e (((h : ℝ) / s + β) * n) else 0) -
            (if n ≡ a [MOD q] then
              f n * Fw Real.smoothTransition Δ L U β n * e ((h : ℝ) * n / s) else 0) =
            f n * e ((h : ℝ) * n / s) * e (β * n) *
              ((ind - wI Real.smoothTransition Δ L U n : ℝ) : ℂ) := by
          rw [ite_eq_left hmod, hephase]
          unfold Fw
          by_cases hI : L ≤ (n : ℝ) ∧ (n : ℝ) ≤ U
          · rw [ite_eq_left ⟨hI.1, hI.2, hmod⟩, hind, ite_eq_left hI]; push_cast; ring
          · rw [ite_eq_right (fun hc => hI ⟨hc.1, hc.2.1⟩), hind, ite_eq_right hI]; push_cast; ring
        rw [key, norm_mul, norm_mul, norm_mul, norm_e, norm_e, Complex.norm_real,
          Real.norm_eq_abs, mul_one, mul_one]
        by_cases hPn : P n
        · rw [ite_eq_left hPn]
          have hind01 : 0 ≤ ind ∧ ind ≤ 1 := by rw [hind]; split_ifs <;> norm_num
          have : |ind - wI Real.smoothTransition Δ L U n| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [hind01.1, hind01.2]
          calc ‖f n‖ * |ind - wI Real.smoothTransition Δ L U n| ≤ ‖f n‖ * 1 :=
                mul_le_mul_of_nonneg_left this (norm_nonneg _)
            _ ≤ lg := by rw [mul_one]; exact hfn
        · rw [ite_eq_right hPn]
          have : ind = wI Real.smoothTransition Δ L U n := by
            rw [hind]
            by_cases hI : L ≤ (n : ℝ) ∧ (n : ℝ) ≤ U
            · rw [ite_eq_left hI]
              have hn1 : L + Δ ≤ (n : ℝ) := by
                by_contra hc; exact hPn ⟨hmod, hI.1, hI.2, Or.inl (not_le.1 hc)⟩
              have hn2 : (n : ℝ) ≤ U - Δ := by
                by_contra hc; exact hPn ⟨hmod, hI.1, hI.2, Or.inr (not_le.1 hc)⟩
              exact (wmid hn1 hn2).symm
            · rw [ite_eq_right hI]
              rcases not_and_or.1 hI with h1 | h1
              · exact (wL (not_le.1 h1)).symm
              · exact (wU (not_le.1 h1)).symm
          rw [this, sub_self, abs_zero, mul_zero]
      · have hPn : ¬ P n := fun hc => hmod hc.1
        rw [ite_eq_right hPn, ite_eq_right hmod, ite_eq_right (fun hc => hmod hc.2.2), sub_zero, norm_zero]
    calc _ = ‖(∑ n ∈ I, if n ≡ a [MOD q] then
            f n * Fw Real.smoothTransition Δ L U β n * e ((h : ℝ) * n / s) else 0) +
          ∑ n ∈ I, ((if L ≤ n ∧ (n : ℝ) ≤ U ∧ n ≡ a [MOD q] then
              f n * e (((h : ℝ) / s + β) * n) else 0) -
            (if n ≡ a [MOD q] then
              f n * Fw Real.smoothTransition Δ L U β n * e ((h : ℝ) * n / s) else 0))‖ := by
          rw [sum_sub_distrib, add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by
          gcongr
          refine (norm_sum_le _ _).trans ?_
          refine (sum_le_sum hterm).trans ?_
          rw [hsumbad]; exact hbadlg
  · -- short interval
    have hterm : ∀ n ∈ I,
        ‖(if L ≤ n ∧ (n : ℝ) ≤ U ∧ n ≡ a [MOD q] then
          f n * e (((h : ℝ) / s + β) * n) else 0)‖ ≤ if P n then lg else 0 := by
      intro n hn
      by_cases hc : L ≤ n ∧ (n : ℝ) ≤ U ∧ n ≡ a [MOD q]
      · have hPn : P n := by
          refine ⟨hc.2.2, hc.1, hc.2.1, ?_⟩
          by_contra hcon
          push Not at hcon
          exact hlong (by linarith [hcon.1, hcon.2])
        rw [ite_eq_left hc, ite_eq_left hPn, norm_mul, norm_e, mul_one]
        exact hf n (hIle n hn)
      · rw [ite_eq_right hc, norm_zero]; split_ifs <;> simp [hlg]
    rw [zero_add]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum hterm).trans ?_
    rw [hsumbad]; exact hbadlg

/-- `q₀(q) = (q, s^q)`. -/
def g0 (s q : ℕ) : ℕ := Nat.gcd q (s ^ q)

/-- The moduli `q₁ = q / q₀` attached to a given `q₀`. -/
def Qset (s : ℕ) (DL : Finset ℕ) (q0 : ℕ) : Finset ℕ :=
  (DL.filter (fun q => g0 s q = q0)).image (fun q => q / q0)

/-- Step 1 summed over the long moduli. -/
lemma step1_sum (f : ℕ → ℂ) (N η β : ℝ) (h : ℤ) (s : ℕ) (hs : 1 ≤ s) (DL : Finset ℕ)
    (hDL : ∀ q ∈ DL, 1 ≤ q) (a : ℕ → ℕ) (L U : ℕ → ℝ) :
    ∑ q ∈ DL, ‖∑ n ∈ Icc 1 ⌊2 * N⌋₊, if n ≡ a q [MOD q] then
        f n * Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β n * e ((h : ℝ) * n / s)
        else 0‖ ≤
      ∑ q0 ∈ DL.image (g0 s), (1 / (q0 : ℝ)) * ∑ j ∈ range q0,
        CoreSum f N η β (DenCount.xj h s q0 j).num (DenCount.sj h s q0 j) (Qset s DL q0)
          (fun q1 => a (q0 * q1)) (fun q1 => L (q0 * q1)) (fun q1 => U (q0 * q1)) := by
  set B : ℕ → ℝ := fun q => ‖∑ n ∈ Icc 1 ⌊2 * N⌋₊, if n ≡ a q [MOD q] then
        f n * Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β n * e ((h : ℝ) * n / s)
        else 0‖ with hB
  rw [← sum_fiberwise_of_maps_to (g := g0 s) (t := DL.image (g0 s))
    (fun q hq => mem_image_of_mem _ hq) B]
  refine sum_le_sum fun q0 hq0 => ?_
  obtain ⟨q', hq', hgq'⟩ := mem_image.1 hq0
  have hq0pos : 0 < q0 := by
    rw [← hgq']; exact (q0_props s q' hs (hDL q' hq')).2.1
  -- reindex the fibre by `q₁ = q / q₀`
  have hfib : ∑ q ∈ DL.filter (fun q => g0 s q = q0), B q =
      ∑ q1 ∈ Qset s DL q0, B (q0 * q1) := by
    rw [Qset, sum_image]
    · refine sum_congr rfl fun q hq => ?_
      obtain ⟨hqDL, hgq⟩ := mem_filter.1 hq
      rw [← hgq, g0, Nat.mul_div_cancel' (q0_props s q hs (hDL q hqDL)).1]
    · intro x hx y hy hxy
      obtain ⟨hxDL, hgx⟩ := mem_filter.1 hx
      obtain ⟨hyDL, hgy⟩ := mem_filter.1 hy
      have h1 := (q0_props s x hs (hDL x hxDL)).1
      have h2 := (q0_props s y hs (hDL y hyDL)).1
      simp only [g0] at hgx hgy h1 h2
      rw [hgx] at h1; rw [hgy] at h2
      simp only at hxy
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hxy]
  rw [hfib]
  have hstep : ∀ q1 ∈ Qset s DL q0, B (q0 * q1) ≤ (1 / (q0 : ℝ)) * ∑ j ∈ range q0,
      ‖∑ n ∈ Icc 1 ⌊2 * N⌋₊, if n ≡ a (q0 * q1) [MOD q1] then
        f n * Fw Real.smoothTransition (N ^ (1 - η / 16)) (L (q0 * q1)) (U (q0 * q1)) β n *
          e (((DenCount.xj h s q0 j).num : ℝ) * n / (DenCount.sj h s q0 j)) else 0‖ := by
    intro q1 hq1
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hq1
    obtain ⟨hqDL, hgq⟩ := mem_filter.1 hq
    have hcop := (q0_props s q hs (hDL q hqDL)).2.2.2.2
    simp only [g0] at hgq
    rw [hgq] at hcop
    exact step1_q (fun n => f n * Fw Real.smoothTransition (N ^ (1 - η / 16)) (L (q0 * (q / q0)))
      (U (q0 * (q / q0))) β n) h s q0 (q / q0) (a (q0 * (q / q0))) (by omega) hq0pos hcop _
  refine (sum_le_sum hstep).trans (le_of_eq ?_)
  rw [← mul_sum, sum_comm]
  rfl

lemma mem_dyadic_real {Q : ℝ} (hQ : 0 ≤ Q) {q : ℕ} (hq : q ∈ dyadic Q) :
    Q < q ∧ (q : ℝ) ≤ 2 * Q := by
  simp only [dyadic, mem_Ioc] at hq
  constructor
  · have := Nat.lt_floor_add_one Q
    have h2 : ((⌊Q⌋₊ + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hq.1
    push_cast at h2; linarith
  · exact (Nat.le_floor_iff (by linarith)).1 hq.2

lemma card_dyadic_le {Q : ℝ} (hQ : 0 ≤ Q) : (#(dyadic Q) : ℝ) ≤ Q + 1 := by
  simp only [dyadic, Nat.card_Ioc]
  have hle : ⌊Q⌋₊ ≤ ⌊2 * Q⌋₊ := Nat.floor_le_floor (by linarith)
  rw [Nat.cast_sub hle]
  have h1 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
  have h2 := Nat.lt_floor_add_one Q
  linarith

/-- Averaging over `j` with `lem:den-count` (`κ = 1/2`). -/
lemma avg_q0 (K1 X N T Δ : ℝ) (h : ℤ) (s q0 : ℕ) (hs : 0 < s) (hq0 : 0 < q0)
    (hcop : IsCoprime h (s : ℤ)) (hK1 : 0 ≤ K1) (hX : 0 ≤ X) (hN : 0 ≤ N) (hT : 0 < T)
    (c : ℕ → ℝ)
    (hc : ∀ j ∈ range q0,
      c j ≤ K1 * X * (N * ((DenCount.sj h s q0 j : ℝ) * T) ^ (-(1 / 2 : ℝ)) + Δ)) :
    (1 / (q0 : ℝ)) * ∑ j ∈ range q0, c j ≤
      K1 * X * (N * ((s : ℝ) * T) ^ (-(1 / 2 : ℝ)) *
        ((#(Nat.divisors s) : ℝ) * #(Nat.divisors q0)) + Δ) := by
  have hq0R : (0 : ℝ) < q0 := by exact_mod_cast hq0
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  set A := K1 * X * N * T ^ (-(1 / 2 : ℝ)) with hA
  have hA0 : 0 ≤ A := by positivity
  have hrw : ∀ j, K1 * X * (N * ((DenCount.sj h s q0 j : ℝ) * T) ^ (-(1 / 2 : ℝ)) + Δ) =
      A * (DenCount.sj h s q0 j : ℝ) ^ (-(1 / 2 : ℝ)) + K1 * X * Δ := by
    intro j
    rw [Real.mul_rpow (Nat.cast_nonneg _) hT.le, hA]; ring
  have hden := DenCount.den_count h s q0 hs hq0 hcop (1 / 2) (by norm_num) (by norm_num)
  calc (1 / (q0 : ℝ)) * ∑ j ∈ range q0, c j
      ≤ (1 / (q0 : ℝ)) * ∑ j ∈ range q0,
          (A * (DenCount.sj h s q0 j : ℝ) ^ (-(1 / 2 : ℝ)) + K1 * X * Δ) := by
        gcongr with j hj; rw [← hrw]; exact hc j hj
    _ = A * ((1 / (q0 : ℝ)) * ∑ j ∈ range q0, (DenCount.sj h s q0 j : ℝ) ^ (-(1 / 2 : ℝ)))
          + K1 * X * Δ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
        field_simp
    _ ≤ A * ((#(Nat.divisors s) : ℝ) * #(Nat.divisors q0) * (s : ℝ) ^ (-(1 / 2 : ℝ)))
          + K1 * X * Δ := by gcongr
    _ = _ := by
        rw [Real.mul_rpow hsR.le hT.le, hA]; ring

/-- The trivial bound `S_f ≤ (Q + 1) · 2N · log(2N)`. -/
lemma trivial_bound (f : ℕ → ℂ) {N Q : ℝ} (hN : 2 ≤ N) (hQ : 0 ≤ Q)
    (hf : ∀ n : ℕ, (n : ℝ) ≤ 2 * N → ‖f n‖ ≤ Real.log (2 * N)) (ξ : ℝ) (a : ℕ → ℕ)
    (L U : ℕ → ℝ) :
    SfChoice f N Q ξ a L U ≤ (Q + 1) * (2 * N) * Real.log (2 * N) := by
  have hlg : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hN1 : 1 ≤ ⌈N⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
  have hcard : (#(Icc ⌈N⌉₊ ⌊2 * N⌋₊) : ℝ) ≤ 2 * N := by
    have h1 : #(Icc ⌈N⌉₊ ⌊2 * N⌋₊) ≤ #(Icc 1 ⌊2 * N⌋₊) := card_le_card (by
      intro n hn; simp only [mem_Icc] at hn ⊢; exact ⟨le_trans hN1 hn.1, hn.2⟩)
    rw [Nat.card_Icc 1, Nat.add_sub_cancel] at h1
    calc (#(Icc ⌈N⌉₊ ⌊2 * N⌋₊) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ 2 * N := Nat.floor_le (by linarith)
  have hinner : ∀ q ∈ dyadic Q, ‖∑ n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊,
      (if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then f n * e (ξ * n) else 0)‖ ≤
      2 * N * Real.log (2 * N) := by
    intro q _
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊,
          ‖(if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then f n * e (ξ * n) else 0)‖
        ≤ ∑ _n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊, Real.log (2 * N) := by
          refine sum_le_sum fun n hn => ?_
          split_ifs
          · rw [norm_mul, norm_e, mul_one]
            exact hf n ((Nat.le_floor_iff (by linarith)).1 (mem_Icc.1 hn).2)
          · rw [norm_zero]; exact hlg
      _ = #(Icc ⌈N⌉₊ ⌊2 * N⌋₊) * Real.log (2 * N) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * N * Real.log (2 * N) := mul_le_mul_of_nonneg_right hcard hlg
  unfold SfChoice
  calc _ ≤ ∑ _q ∈ dyadic Q, 2 * N * Real.log (2 * N) := sum_le_sum hinner
    _ = #(dyadic Q) * (2 * N * Real.log (2 * N)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Q + 1) * (2 * N * Real.log (2 * N)) :=
        mul_le_mul_of_nonneg_right (card_dyadic_le hQ) (by positivity)
    _ = _ := by ring

end OuterAux

set_option maxHeartbeats 800000 in
open OuterAux in
/-- **`prop:small-height`** (Paper 1 v4.3) from the core estimate for `Λ` and `μ`. -/
theorem small_height_of_core (hΛ : DigitSums.H1.SH.CoreBound DigitSums.H1.Spec.vonMangoldtC)
    (hμ : DigitSums.H1.SH.CoreBound DigitSums.H1.Spec.moebiusC) :
    DigitSums.H1.Covering.Spec_prop_small_height := by
  intro η ε hη0 hη1 hε
  set ε' := ε / 5 with hε'def
  have hε' : 0 < ε' := by positivity
  obtain ⟨KΛ, NΛ, hKΛ⟩ := hΛ η ε' hη0 hη1 hε'
  obtain ⟨Kμ, Nμ, hKμ⟩ := hμ η ε' hη0 hη1 hε'
  obtain ⟨Cτ, hCτ0, hτ⟩ := H4.tau_bound ε' hε'
  obtain ⟨C3, hC3⟩ := K3 ε' hε'
  set K1 := max (max KΛ Kμ) 0 with hK1def
  set N0 := max (max NΛ Nμ) 2 with hN0def
  set C3' := max C3 0 with hC3'def
  set M0 := (N0 + 1) * (2 * N0) * Real.log (2 * N0) with hM0def
  set A := C3' * 8 ^ ε' * K1 * (Cτ ^ 2 * 8 ^ ε' + 1) + 10 * 2 ^ ε' / ε' with hAdef
  have hK10 : 0 ≤ K1 := le_max_right _ _
  have hC3'0 : 0 ≤ C3' := le_max_right _ _
  have hN02 : 2 ≤ N0 := le_max_right _ _
  refine ⟨max (max M0 A) 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro N Q hN hQ h s β hs hcop hQH f hf a ha L U hLU
  -- the core estimate for `f`, with the uniform constants
  have hcore : ∀ (h' : ℤ) (s' : ℕ), 1 ≤ s' → IsCoprime h' (s' : ℤ) →
      ∀ Q' : ℝ, 1 / 2 ≤ Q' → Q' ^ 2 * s' * (1 + N * |β|) ≤ N ^ (1 - η) →
      ∀ Qs : Finset ℕ, (∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ 2 * Q' ∧ Nat.Coprime q s') →
      ∀ a' : ℕ → ℕ, (∀ q, Nat.Coprime (a' q) q) →
      ∀ L' U' : ℕ → ℝ,
        (∀ q ∈ Qs, N ≤ L' q ∧ L' q + 2 * N ^ (1 - η / 16) ≤ U' q ∧ U' q ≤ 2 * N) →
      N0 ≤ N →
      CoreSum f N η β h' s' Qs a' L' U' ≤
        K1 * N ^ ε' * (N * ((s' : ℝ) * (1 + N * |β|)) ^ (-(1 / 2 : ℝ)) + N ^ (1 - η / 16)) := by
    intro h' s' hs' hc' Q' hQ' hQH' Qs hQs a' ha' L' U' hLU' hNN0
    have hnn : 0 ≤ N ^ ε' * (N * ((s' : ℝ) * (1 + N * |β|)) ^ (-(1 / 2 : ℝ)) +
        N ^ (1 - η / 16)) := by
      have : 0 ≤ N := by linarith
      positivity
    have h2N : 2 ≤ N := hN
    rcases hf with rfl | hf
    · have := hKΛ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNN0) h2N β h' s'
        hs' hc' Q' hQ' hQH' Qs hQs a' ha' L' U' hLU'
      calc _ ≤ _ := this
        _ = KΛ * (N ^ ε' * (N * ((s' : ℝ) * (1 + N * |β|)) ^ (-(1 / 2 : ℝ)) +
            N ^ (1 - η / 16))) := by ring
        _ ≤ K1 * (N ^ ε' * (N * ((s' : ℝ) * (1 + N * |β|)) ^ (-(1 / 2 : ℝ)) +
            N ^ (1 - η / 16))) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hnn
        _ = _ := by ring
    · rw [Set.mem_singleton_iff] at hf
      subst hf
      have := hKμ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNN0) h2N β h' s'
        hs' hc' Q' hQ' hQH' Qs hQs a' ha' L' U' hLU'
      calc _ ≤ _ := this
        _ = Kμ * (N ^ ε' * (N * ((s' : ℝ) * (1 + N * |β|)) ^ (-(1 / 2 : ℝ)) +
            N ^ (1 - η / 16))) := by ring
        _ ≤ K1 * (N ^ ε' * (N * ((s' : ℝ) * (1 + N * |β|)) ^ (-(1 / 2 : ℝ)) +
            N ^ (1 - η / 16))) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) hnn
        _ = _ := by ring
  -- basic sizes
  have hN0' : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  set T := 1 + N * |β| with hTdef
  have hT1 : 1 ≤ T := by have : 0 ≤ N * |β| := by positivity
                         linarith
  have hsR1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set H := (s : ℝ) * T with hHdef
  have hHeq : DigitSums.H1.Covering.smallHeight N s β = H := rfl
  rw [hHeq] at hQH ⊢
  have hH1 : 1 ≤ H := one_le_mul_of_one_le_of_one_le hsR1 hT1
  set Δ := N ^ (1 - η / 16) with hΔdef
  have hΔ1 : 1 ≤ Δ := Real.one_le_rpow hN1 (by linarith)
  have hΔN : Δ ≤ N := by
    have := Real.rpow_le_rpow_of_exponent_le hN1 (show 1 - η / 16 ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have hNη : N ^ (1 - η) ≤ N := by
    have := Real.rpow_le_rpow_of_exponent_le hN1 (show 1 - η ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have hQ0 : 0 < Q := by linarith
  have hQ2 : Q ^ 2 ≤ N ^ (1 - η) :=
    le_trans (le_mul_of_one_le_right (sq_nonneg _) hH1) hQH
  have hQΔ : Q ≤ Δ := by
    by_contra hc
    push Not at hc
    have h1 : Δ * Δ < Q ^ 2 := by nlinarith
    have hΔΔ : Δ * Δ = N ^ ((1 - η / 16) + (1 - η / 16)) := (Real.rpow_add hN0' _ _).symm
    have h2 : N ^ (1 - η) ≤ N ^ ((1 - η / 16) + (1 - η / 16)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    linarith
  have hQN : Q ≤ N := hQΔ.trans hΔN
  have hH4 : H ≤ 4 * N := by
    have : (1 / 4) * H ≤ Q ^ 2 * H := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    linarith
  have hsH : (s : ℝ) ≤ H := le_mul_of_one_le_right (by positivity) hT1
  have hfb := norm_f_le f hf hN
  set Y := N ^ ε with hYdef
  have hY1 : 1 ≤ Y := Real.one_le_rpow hN1 hε.le
  set P1 := N * H ^ (-(1 / 2 : ℝ)) with hP1def
  have hP10 : 0 ≤ P1 := by positivity
  have hrhs1 : N ^ (1 + ε) * H ^ (-(1 / 2 : ℝ)) = Y * P1 := by
    rw [Real.rpow_add hN0', Real.rpow_one]; ring
  have hrhs2 : N ^ (1 - η / 16 + ε) = Y * Δ := by
    rw [Real.rpow_add hN0']; ring
  rw [hrhs1, hrhs2]
  have hKA : A ≤ max (max M0 A) 1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKM : M0 ≤ max (max M0 A) 1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK1' : 1 ≤ max (max M0 A) 1 := le_max_right _ _
  have hbr0 : 0 ≤ Y * P1 + Y * Δ := by positivity
  rcases lt_or_ge N N0 with hsmall | hlarge
  · -- small `N`: the trivial bound
    have htriv := trivial_bound f hN hQ0.le hfb ((h : ℝ) / s + β) a L U
    have h1 : (Q + 1) * (2 * N) * Real.log (2 * N) ≤ M0 := by
      rw [hM0def]
      have hl1 : Real.log (2 * N) ≤ Real.log (2 * N0) := Real.log_le_log (by linarith) (by linarith)
      have hl0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
      have : (Q + 1) * (2 * N) ≤ (N0 + 1) * (2 * N0) := by nlinarith
      calc (Q + 1) * (2 * N) * Real.log (2 * N) ≤ (N0 + 1) * (2 * N0) * Real.log (2 * N) :=
            mul_le_mul_of_nonneg_right this hl0
        _ ≤ _ := mul_le_mul_of_nonneg_left hl1 (by positivity)
    have hYΔ : 1 ≤ Y * Δ := one_le_mul_of_one_le_of_one_le hY1 hΔ1
    calc _ ≤ M0 := htriv.trans h1
      _ ≤ max (max M0 A) 1 * 1 := by rw [mul_one]; exact hKM
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        have : 0 ≤ Y * P1 := by positivity
        linarith
  · -- large `N`
    have hlg0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    set X := N ^ ε' with hXdef
    have hX1 : 1 ≤ X := Real.one_le_rpow hN1 hε'.le
    have hX5 : X ^ 5 = Y := by
      rw [hXdef, hYdef, ← Real.rpow_natCast, ← Real.rpow_mul hN0'.le, hε'def]
      congr 1; push_cast; ring
    have hcopZ : IsCoprime h (s : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Int.gcd] using hcop)
    set DL := (dyadic Q).filter (fun q => L q + 2 * Δ ≤ U q) with hDLdef
    have hDL1 : ∀ q ∈ DL, 1 ≤ q := by
      intro q hq
      have := (mem_Ioc.1 (mem_filter.1 hq).1).1
      omega
    have hDLQ : ∀ q ∈ DL, (q : ℝ) ≤ 2 * Q := fun q hq =>
      (mem_dyadic_real hQ0.le (mem_filter.1 hq).1).2
    -- Step 0
    have hS0 : SfChoice f N Q ((h : ℝ) / s + β) a L U ≤
        (∑ q ∈ DL, ‖∑ n ∈ Icc 1 ⌊2 * N⌋₊, if n ≡ a q [MOD q] then
          f n * Fw Real.smoothTransition Δ (L q) (U q) β n * e ((h : ℝ) * n / s) else 0‖) +
        #(dyadic Q) * (2 * (Δ / Q + 1) * Real.log (2 * N)) := by
      unfold SfChoice
      calc _ ≤ ∑ q ∈ dyadic Q, ((if L q + 2 * Δ ≤ U q then
              ‖∑ n ∈ Icc 1 ⌊2 * N⌋₊, if n ≡ a q [MOD q] then
                f n * Fw Real.smoothTransition Δ (L q) (U q) β n * e ((h : ℝ) * n / s) else 0‖
              else 0) + 2 * (Δ / Q + 1) * Real.log (2 * N)) := by
            refine sum_le_sum fun q hq => ?_
            have hqQ := mem_dyadic_real hQ0.le hq
            have hq0 : 0 < q := by
              have : (0 : ℝ) < q := lt_trans hQ0 hqQ.1
              exact_mod_cast this
            refine (step0_q f N Δ β h s q (a q) (L q) (U q) hq0 hN (by linarith) (hLU q).1
              hfb).trans (add_le_add le_rfl ?_)
            have : Δ / q ≤ Δ / Q := div_le_div_of_nonneg_left (by linarith) hQ0 hqQ.1.le
            gcongr
        _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    -- error term
    have herr : (#(dyadic Q) : ℝ) * (2 * (Δ / Q + 1) * Real.log (2 * N)) ≤
        10 * 2 ^ ε' / ε' * (X * Δ) := by
      have hc := card_dyadic_le hQ0.le
      have hΔQ : Δ / Q ≤ 2 * Δ := by rw [div_le_iff₀ hQ0]; nlinarith
      have h5 : (Q + 1) * (Δ / Q + 1) ≤ 5 * Δ := by
        have e1 : Q * (Δ / Q) = Δ := mul_div_cancel₀ Δ hQ0.ne'
        have : (Q + 1) * (Δ / Q + 1) = Q * (Δ / Q) + Δ / Q + Q + 1 := by ring
        rw [this, e1]; linarith
      have hlog : Real.log (2 * N) ≤ 2 ^ ε' * X / ε' := by
        have h1 := Real.log_le_rpow_div (show (0 : ℝ) ≤ 2 * N by linarith) hε'
        have h2 : (2 * N) ^ ε' = 2 ^ ε' * X := Real.mul_rpow (by norm_num) hN0'.le
        rw [h2] at h1; exact h1
      calc (#(dyadic Q) : ℝ) * (2 * (Δ / Q + 1) * Real.log (2 * N))
          ≤ (Q + 1) * (2 * (Δ / Q + 1) * Real.log (2 * N)) := by gcongr
        _ = 2 * ((Q + 1) * (Δ / Q + 1)) * Real.log (2 * N) := by ring
        _ ≤ 2 * (5 * Δ) * (2 ^ ε' * X / ε') := by gcongr
        _ = _ := by ring
    -- Step 1 and the core estimate
    set P := DL.image (g0 s) with hPdef
    have hPf : ∀ q0 ∈ P, 1 ≤ q0 ∧ (q0 : ℝ) ≤ 2 * Q ∧ (∀ p, p.Prime → p ∣ q0 → p ∣ s) := by
      intro q0 hq0
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hq0
      obtain ⟨hd, h1, hp, -, -⟩ := q0_props s q hs (hDL1 q hq)
      refine ⟨h1, ?_, hp⟩
      have : g0 s q ≤ q := Nat.le_of_dvd (by have := hDL1 q hq; omega) hd
      calc ((g0 s q : ℕ) : ℝ) ≤ q := by exact_mod_cast this
        _ ≤ 2 * Q := hDLQ q hq
    have hQsf : ∀ q0 ∈ P, ∀ q1 ∈ Qset s DL q0,
        1 ≤ q1 ∧ q0 * q1 ∈ DL ∧ Nat.Coprime q1 s := by
      intro q0 hq0 q1 hq1
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hq1
      obtain ⟨hqDL, hgq⟩ := mem_filter.1 hq
      obtain ⟨hd, h1, -, hc, -⟩ := q0_props s q hs (hDL1 q hqDL)
      simp only [g0] at hgq
      rw [hgq] at hd hc
      have hq0pos : 0 < q0 := by rw [← hgq]; exact h1
      refine ⟨Nat.div_pos (Nat.le_of_dvd (by have := hDL1 q hqDL; omega) hd) hq0pos, ?_, hc⟩
      rw [Nat.mul_div_cancel' hd]; exact hqDL
    have hstep1 := step1_sum f N η β h s hs DL hDL1 a L U
    have hτs : (#(Nat.divisors s) : ℝ) ≤ Cτ * 4 ^ ε' * X := by
      have h1 := hτ s hs
      have h2 : (s : ℝ) ^ ε' ≤ (4 * N) ^ ε' :=
        Real.rpow_le_rpow (by positivity) (hsH.trans hH4) hε'.le
      rw [Real.mul_rpow (by norm_num) hN0'.le] at h2
      calc (#(Nat.divisors s) : ℝ) ≤ Cτ * (s : ℝ) ^ ε' := h1
        _ ≤ Cτ * (4 ^ ε' * X) := mul_le_mul_of_nonneg_left h2 hCτ0.le
        _ = _ := by ring
    have hτq : ∀ q0 ∈ P, (#(Nat.divisors q0) : ℝ) ≤ Cτ * 2 ^ ε' * X := by
      intro q0 hq0
      obtain ⟨h1, h2, -⟩ := hPf q0 hq0
      have h3 : (q0 : ℝ) ^ ε' ≤ (2 * N) ^ ε' :=
        Real.rpow_le_rpow (by positivity) (by linarith) hε'.le
      rw [Real.mul_rpow (by norm_num) hN0'.le] at h3
      calc (#(Nat.divisors q0) : ℝ) ≤ Cτ * (q0 : ℝ) ^ ε' := hτ q0 h1
        _ ≤ Cτ * (2 ^ ε' * X) := mul_le_mul_of_nonneg_left h3 hCτ0.le
        _ = _ := by ring
    set Bq := K1 * X * (P1 * ((Cτ * 4 ^ ε' * X) * (Cτ * 2 ^ ε' * X)) + Δ) with hBqdef
    have hBq0 : 0 ≤ Bq := by positivity
    have hcoreq : ∀ q0 ∈ P, (1 / (q0 : ℝ)) * ∑ j ∈ range q0,
        CoreSum f N η β (DenCount.xj h s q0 j).num (DenCount.sj h s q0 j) (Qset s DL q0)
          (fun q1 => a (q0 * q1)) (fun q1 => L (q0 * q1)) (fun q1 => U (q0 * q1)) ≤ Bq := by
      intro q0 hq0
      obtain ⟨hq01, hq0Q, hq0p⟩ := hPf q0 hq0
      have hq0R : (1 : ℝ) ≤ q0 := by exact_mod_cast hq01
      have havg := avg_q0 K1 X N T Δ h s q0 (by omega) (by omega) hcopZ hK10 (by positivity)
        hN0'.le (by linarith) (fun j => CoreSum f N η β (DenCount.xj h s q0 j).num
          (DenCount.sj h s q0 j) (Qset s DL q0)
          (fun q1 => a (q0 * q1)) (fun q1 => L (q0 * q1)) (fun q1 => U (q0 * q1))) (by
        intro j _
        have hsj1 : 1 ≤ DenCount.sj h s q0 j := DenCount.sj_pos h s q0 j
        have hsjle : (DenCount.sj h s q0 j : ℝ) ≤ s * q0 := by
          exact_mod_cast DenCount.sj_le h s q0 j (by omega) (by omega)
        refine hcore _ _ hsj1 ?_ (Q / q0) ?_ ?_ _ ?_ _ ?_ _ _ ?_ hlarge
        · exact Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Int.gcd, DenCount.sj] using (DenCount.xj h s q0 j).reduced)
        · rw [le_div_iff₀ (by linarith)]; linarith
        · calc (Q / q0) ^ 2 * (DenCount.sj h s q0 j : ℝ) * (1 + N * |β|)
              ≤ (Q / q0) ^ 2 * (s * q0) * T := by gcongr
            _ = Q ^ 2 * H / q0 := by rw [hHdef]; field_simp
            _ ≤ Q ^ 2 * H := div_le_self (by positivity) hq0R
            _ ≤ _ := hQH
        · intro q1 hq1
          obtain ⟨h1, hmem, hc⟩ := hQsf q0 hq0 q1 hq1
          refine ⟨h1, ?_, ?_⟩
          · have := hDLQ _ hmem
            push_cast at this
            rw [mul_div_assoc', le_div_iff₀ (by linarith)]; linarith
          · apply Nat.coprime_of_dvd
            intro p hp hpq1 hpsj
            have hps := DenCount.prime_dvd_s h s q0 j hq0p p hp hpsj
            exact (Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hp, hpq1, hps⟩) hc
        · intro q1; exact Nat.Coprime.coprime_mul_left_right (ha (q0 * q1))
        · intro q1 hq1
          obtain ⟨-, hmem, -⟩ := hQsf q0 hq0 q1 hq1
          exact ⟨(hLU _).1, (mem_filter.1 hmem).2, (hLU _).2⟩)
      refine havg.trans ?_
      rw [hBqdef]
      have hHP : N * ((s : ℝ) * T) ^ (-(1 / 2 : ℝ)) = P1 := rfl
      rw [hHP]
      gcongr
      exact hτq q0 hq0
    have hcard : (#P : ℝ) ≤ C3' * 8 ^ ε' * X ^ 2 := by
      have hK := hC3 (2 * Q) (by linarith) s hs
      have hsub : (#P : ℝ) ≤ C3 * (2 * Q * s) ^ ε' := by
        classical
        refine le_trans ?_ hK
        refine Nat.cast_le.2 (card_le_card ?_)
        intro q0 hq0
        obtain ⟨h1, h2, h3⟩ := hPf q0 hq0
        exact Finset.mem_filter.2 ⟨mem_Icc.2 ⟨h1, Nat.le_floor h2⟩, h3⟩
      have h8 : (2 * Q * s) ^ ε' ≤ 8 ^ ε' * X ^ 2 := by
        have : 2 * Q * s ≤ 8 * N * N := by
          have := hsH.trans hH4
          nlinarith
        calc (2 * Q * s) ^ ε' ≤ (8 * N * N) ^ ε' := Real.rpow_le_rpow (by positivity) this hε'.le
          _ = 8 ^ ε' * X ^ 2 := by
            rw [Real.mul_rpow (by positivity) hN0'.le, Real.mul_rpow (by norm_num) hN0'.le]; ring
      calc (#P : ℝ) ≤ C3 * (2 * Q * s) ^ ε' := hsub
        _ ≤ C3' * (2 * Q * s) ^ ε' := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ C3' * (8 ^ ε' * X ^ 2) := mul_le_mul_of_nonneg_left h8 hC3'0
        _ = _ := by ring
    have hcoreTot : ∑ q ∈ DL, ‖∑ n ∈ Icc 1 ⌊2 * N⌋₊, if n ≡ a q [MOD q] then
          f n * Fw Real.smoothTransition Δ (L q) (U q) β n * e ((h : ℝ) * n / s) else 0‖ ≤
        C3' * 8 ^ ε' * X ^ 2 * Bq := by
      refine hstep1.trans ?_
      refine (sum_le_card_nsmul _ _ Bq hcoreq).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hBq0
    -- final count
    have h48 : (4 : ℝ) ^ ε' * 2 ^ ε' = 8 ^ ε' := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hX3 : X ^ 3 ≤ Y := by rw [← hX5]; exact pow_le_pow_right₀ hX1 (by norm_num)
    have hXY : X ≤ Y := by
      rw [← hX5]; calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ 5 := pow_le_pow_right₀ hX1 (by norm_num)
    have hexp : C3' * 8 ^ ε' * X ^ 2 * Bq =
        (C3' * 8 ^ ε' * K1 * (Cτ ^ 2 * 8 ^ ε')) * X ^ 5 * P1 + (C3' * 8 ^ ε' * K1) * X ^ 3 * Δ := by
      rw [hBqdef, ← h48]; ring
    have hc1 : 0 ≤ C3' * 8 ^ ε' * K1 * (Cτ ^ 2 * 8 ^ ε') := by positivity
    have hc2 : 0 ≤ C3' * 8 ^ ε' * K1 := by positivity
    have hc3 : 0 ≤ 10 * 2 ^ ε' / ε' := by positivity
    have hΔ0 : 0 ≤ Δ := by linarith
    calc SfChoice f N Q ((h : ℝ) / s + β) a L U
        ≤ C3' * 8 ^ ε' * X ^ 2 * Bq + 10 * 2 ^ ε' / ε' * (X * Δ) := by linarith
      _ ≤ (C3' * 8 ^ ε' * K1 * (Cτ ^ 2 * 8 ^ ε')) * Y * P1 + (C3' * 8 ^ ε' * K1) * Y * Δ +
          10 * 2 ^ ε' / ε' * (Y * Δ) := by
        rw [hexp, hX5]; gcongr
      _ ≤ A * (Y * P1 + Y * Δ) := by
        rw [hAdef]
        have : 0 ≤ Y * P1 := by positivity
        have : 0 ≤ Y * Δ := by positivity
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hKA hbr0

end DigitSums.H1.SH

#print axioms DigitSums.H1.SH.small_height_of_core
