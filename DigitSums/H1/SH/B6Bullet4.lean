import Mathlib
import DigitSums.H1.CoveringSpec
import DigitSums.H1.PrimeTransfer
import DigitSums.H1.LiouvilleSquares
import DigitSums.H1.SquareDiscard

/-!
# Paper 1 v4.3, `thm:main-unified` (b6), fourth bullet, first display

`headlineB6Bullet4_of_small_height : Spec_prop_small_height → HeadlineB6Bullet4`.

Single fixed twist `ξ = h/s + β` with `(h, s) = 1` and height `H = s(1 + N|β|)` in
`[N^{σ₀}, N^{σ₁}]`, `0 < σ₀ < σ₁ < 1 - 2θ`, `θ ∈ [4/9, 1/2)`; all `f ∈ {Λ, μ, λ, 1_P}`;
saving `c = cft θ σ₀ σ₁`.

This extends the `β = 0` private lemmas `single_freq_liouville_of_small_height` and
`single_freq_all4_of_small_height` of `DigitSums/H1/CoveringP3.lean` (copied here, since they
are private) to arbitrary `β`, following the proof of `thm:covering` (P3):
* `Λ, μ`: `Spec_prop_small_height` at `(η, c)`, `η = 1 - 2θ - σ₁`, since `Q² H ≤ N^{1-η}`.
* `1_P`: `DigitSums.H1.prime_transfer` from the `Λ` bound (valid for every `ξ`).
* `λ = μ * 1_□`: split at `e = N^{η/4}`; tail by `square_discard`; head by `n = e² m`, frequency
  `ξ e² = h'/s' + β e²` with `h'/s' = h e²/s` reduced, height `H' = s'(1 + N|β|) ∈ [H/e², H]`,
  `Spec_prop_small_height` at scale `N/e²` and `(η/2, c/2)`.
-/

set_option linter.style.longLine false
set_option linter.style.openClassical false

open Finset Real Complex
open scoped BigOperators Classical

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec
open DigitSums.H1.SpecHeadline
open DigitSums.H1.Covering

/-- Paper 1 v4.3, thm:main-unified (b6), fourth bullet, first display. -/
def HeadlineB6Bullet4 : Prop :=
  ∀ θ σ₀ σ₁ : ℝ, 4 / 9 ≤ θ → θ < 1 / 2 → 0 < σ₀ → σ₀ < σ₁ → σ₁ < 1 - 2 * θ →
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ (N Q : ℝ), 2 ≤ N → 1 / 2 ≤ Q → Q ≤ N ^ θ →
    ∀ (h : ℤ) (s : ℕ) (β : ℝ), 1 ≤ s → Nat.Coprime h.natAbs s →
      N ^ σ₀ ≤ DigitSums.H1.Covering.smallHeight N s β →
      DigitSums.H1.Covering.smallHeight N s β ≤ N ^ σ₁ →
    ∀ f ∈ ({vonMangoldtC, moebiusC, liouville, primeInd} : Set (ℕ → ℂ)),
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
    ∀ (L U : ℕ → ℝ), (∀ q, N ≤ L q ∧ U q ≤ 2 * N) →
      SfChoice f N Q ((h : ℝ) / (s : ℝ) + β) a L U ≤ K * N ^ (1 - c)

/-! ## 1. Helpers (copied from `CoveringP3.lean`, where they are private) -/

private lemma norm_e_p3 (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma log_le_rpow_div_p3 {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have hxpos : 0 < x := by linarith
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos δ)
  rw [Real.log_rpow hxpos] at h1
  rw [le_div_iff₀ hδ]
  linarith

private lemma harmonic_le_one_add_log_p3 (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : 1 ≤ n := by omega
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hlog : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have h1 : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) =
            -Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          rw [Real.log_div hn_pos.ne' (by positivity)]; ring
        rw [h1]
        have hle := Real.log_le_sub_one_of_pos (div_pos hn_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)))
        have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hn1]

/-! ## 2. Liouville `e²`-Splitting & Single-Frequency Bound from `prop:small-height` -/

private lemma liouville_eq_sum_sqrt (n M : ℕ) (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    liouville n = ∑ e ∈ Finset.Icc 1 (Nat.sqrt M),
      if e ^ 2 ∣ n then moebiusC (n / e ^ 2) else 0 := by
  rw [DigitSums.H1.liouville_eq_sum n hn1]
  have hmap :
      ∑ d ∈ n.divisors.filter (fun d => IsSquare d), (ArithmeticFunction.moebius (n / d) : ℂ) =
      ∑ e ∈ (Finset.Icc 1 (Nat.sqrt M)).filter (fun e => e ^ 2 ∣ n),
        (ArithmeticFunction.moebius (n / e ^ 2) : ℂ) := by
    refine (Finset.sum_bij (fun e _ => e ^ 2) ?_ ?_ ?_ ?_).symm
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_Icc] at he
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he.2, by omega⟩, ⟨e, by ring⟩⟩
    · intro e₁ _ e₂ _ hsq
      nlinarith
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdn, _⟩, ⟨e, rfl⟩⟩ := hd
      have he_pos : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        subst he0; simp at hdn; omega
      have he2_le : e * e ≤ M := (Nat.le_of_dvd (by omega) hdn).trans hnM
      have he_le : e ≤ Nat.sqrt M := Nat.le_sqrt.mpr he2_le
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he_pos, he_le⟩, ?_⟩, by ring⟩
      simpa [sq] using hdn
    · intro e _; rfl
  rw [hmap, Finset.sum_filter]
  rfl

private lemma coprime_sq_inv_exists {e q a : ℕ} (hq : 1 ≤ q) (heq : Nat.Coprime e q)
    (haq : Nat.Coprime a q) :
    ∃ b : ℕ, Nat.Coprime b q ∧ e ^ 2 * b ≡ a [MOD q] := by
  have he2q : Nat.Coprime (e ^ 2) q := heq.pow_left 2
  haveI : NeZero q := ⟨by omega⟩
  set u : (ZMod q)ˣ := ZMod.unitOfCoprime (e ^ 2) he2q
  set b : ℕ := ((u⁻¹ * (a : ZMod q) : ZMod q)).val
  have hmod : e ^ 2 * b ≡ a [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have hb_cast : (b : ZMod q) = (u⁻¹ : ZMod q) * (a : ZMod q) := ZMod.natCast_zmod_val _
    have hu_cast : (e : ZMod q) ^ 2 = (u : ZMod q) := by
      have h1 : ((e ^ 2 : ℕ) : ZMod q) = (u : ZMod q) := by simp [u, ZMod.coe_unitOfCoprime]
      simpa using h1
    rw [hb_cast, hu_cast, ← mul_assoc]; simp
  have hcop_b : Nat.Coprime b q := by
    have hcop_prod : Nat.Coprime (e ^ 2 * b) q := by
      rw [Nat.Coprime, Nat.ModEq.gcd_eq hmod]; exact haq
    exact (Nat.coprime_mul_iff_left.mp hcop_prod).2
  exact ⟨b, hcop_b, hmod⟩

private lemma square_discard_half_ge (N Q D : ℝ) (hN : 2 ≤ N) (hQ : 1 / 2 ≤ Q) (hD : 1 ≤ D)
    (a : ℕ → ℕ) (ha : ∀ q, Nat.Coprime (a q) q) :
    (∑ q ∈ dyadic Q, ∑ e ∈ (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun e : ℕ => D < e),
        (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => e ^ 2 ∣ n ∧ n ≡ a q [MOD q])).card : ℝ))
      ≤ 4 * N / D + 2 * Q * Real.sqrt (2 * N) + 2 * Real.sqrt (2 * N) := by
  by_cases hQ1 : 1 ≤ Q
  · exact DigitSums.H1.square_discard N Q D (by linarith) hQ1 hD a ha
  · push_neg at hQ1
    have hflQ : ⌊Q⌋₊ = 0 := Nat.floor_eq_zero.mpr hQ1
    have hfl2Q : ⌊2 * Q⌋₊ = 1 := by
      apply (Nat.floor_eq_iff (by linarith)).mpr
      push_cast; constructor <;> linarith
    have hdyad : dyadic Q = {1} := by
      unfold dyadic
      rw [hflQ, hfl2Q]
      ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    rw [hdyad, Finset.sum_singleton]
    have hS : 0 ≤ Real.sqrt (2 * N) := Real.sqrt_nonneg _
    have hcd : (((Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun e : ℕ => D < e)).card : ℝ) ≤
        Real.sqrt (2 * N) := by
      have h1 := Finset.card_filter_le (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊) (fun e : ℕ => D < e)
      have h2 : (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).card = ⌊Real.sqrt (2 * N)⌋₊ := by simp
      exact le_trans (by exact_mod_cast h1.trans h2.le) (Nat.floor_le hS)
    calc ∑ e ∈ (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun e : ℕ => D < e),
            (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => e ^ 2 ∣ n ∧ n ≡ a 1 [MOD 1])).card : ℝ)
        ≤ ∑ e ∈ (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun e : ℕ => D < e),
            (N * ((1 : ℝ) / (e : ℝ) ^ 2) + 2) := by
          refine Finset.sum_le_sum fun e he => ?_
          have he1 : 0 < e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
          have hcls := DigitSums.H1.SquareDiscard_aux_class N (by linarith) 1 e (by norm_num) he1 (a 1) (ha 1)
          have heq : N / ((e : ℝ) ^ 2 * (1 : ℕ)) = N * ((1 : ℝ) / (e : ℝ) ^ 2) := by push_cast; ring
          linarith
      _ = N * (∑ e ∈ (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun e : ℕ => D < e),
            (1 : ℝ) / (e : ℝ) ^ 2) +
          2 * (((Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun e : ℕ => D < e)).card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm _ (2 : ℝ)]
      _ ≤ N * (2 / D) + 2 * Real.sqrt (2 * N) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left
              (DigitSums.H1.SquareDiscard_aux_tail D hD _) (by linarith)
          · linarith
      _ ≤ 4 * N / D + 2 * Q * Real.sqrt (2 * N) + 2 * Real.sqrt (2 * N) := by
          have hND : 0 ≤ N / D := by positivity
          have hQS : 0 ≤ 2 * Q * Real.sqrt (2 * N) := by positivity
          have : N * (2 / D) = 2 * (N / D) := by ring
          have : 4 * N / D = 4 * (N / D) := by ring
          linarith

private lemma single_freq_liouville_beta (hSH : Spec_prop_small_height)
    {θ σ₀ σ₁ : ℝ} (hθ1 : 4 / 9 ≤ θ) (hθ2 : θ < 1 / 2)
    (hσ0 : 0 < σ₀) (hσ01 : σ₀ < σ₁) (hσ1 : σ₁ < 1 - 2 * θ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (N Q : ℝ), 2 ≤ N → 1 / 2 ≤ Q → Q ≤ N ^ θ →
      ∀ (h : ℤ) (s : ℕ) (β : ℝ), 1 ≤ s → Nat.Coprime h.natAbs s →
        N ^ σ₀ ≤ smallHeight N s β → smallHeight N s β ≤ N ^ σ₁ →
      ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∀ (L U : ℕ → ℝ), (∀ q, N ≤ L q ∧ U q ≤ 2 * N) →
        SfChoice liouville N Q ((h : ℝ) / (s : ℝ) + β) a L U ≤ K * N ^ (1 - cft θ σ₀ σ₁) := by
  set η : ℝ := 1 - 2 * θ - σ₁
  set c : ℝ := cft θ σ₀ σ₁
  have hη_pos : 0 < η := by simp only [η]; linarith
  have hη_lt : η < 1 / 9 := by simp only [η]; linarith
  have hc_pos : 0 < c := by
    simp only [c, cft]
    exact mul_pos (by norm_num) (lt_min (by linarith) (by linarith))
  have hc_le_σ : 2 * c ≤ σ₀ / 2 := by
    simp only [c, cft]
    linarith [min_le_left (σ₀ / 2) ((1 - 2 * θ - σ₁) / 32)]
  have hc_le_η : 2 * c ≤ η / 32 := by
    simp only [c, cft, η]
    linarith [min_le_right (σ₀ / 2) ((1 - 2 * θ - σ₁) / 32)]
  obtain ⟨K1, hK1_pos, hK1⟩ := hSH (η / 2) (c / 2) (by linarith) (by linarith) (by linarith)
  set Clog : ℝ := 1 + 1 / (c / 2)
  set Khead : ℝ := 2 * K1 * Clog
  set Ktail : ℝ := 4 + 4 * Real.sqrt 2
  set Ksmall : ℝ := 200
  set K : ℝ := max (Khead + Ktail) Ksmall
  have hClog_pos : 0 < Clog := by simp only [Clog]; positivity
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < Ksmall) (le_max_right _ _)
  refine ⟨K, hK_pos, ?_⟩
  intro N Q hN hQ hQ_le h s β hs hcop hs0 hs1 a ha L U hLU
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  by_cases hN4 : N < 4
  · -- Small N ∈ [2, 4): trivial bound
    have hcardQ : ((dyadic Q).card : ℝ) ≤ 2 * Q + 1 := by
      unfold dyadic; rw [Nat.card_Ioc]
      have hle : ⌊2 * Q⌋₊ - ⌊Q⌋₊ ≤ ⌊2 * Q⌋₊ := Nat.sub_le _ _
      calc ((⌊2 * Q⌋₊ - ⌊Q⌋₊ : ℕ) : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast hle
        _ ≤ 2 * Q := Nat.floor_le (by linarith)
        _ ≤ 2 * Q + 1 := by linarith
    have hQ_le_4 : Q ≤ 4 := by
      calc Q ≤ N ^ θ := hQ_le
        _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = N := Real.rpow_one N
        _ ≤ 4 := hN4.le
    have hIcc_card : ((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).card : ℝ) ≤ 2 * N + 1 := by
      rw [Nat.card_Icc]
      have hle : ⌊2 * N⌋₊ + 1 - ⌈N⌉₊ ≤ ⌊2 * N⌋₊ + 1 := Nat.sub_le _ _
      calc ((⌊2 * N⌋₊ + 1 - ⌈N⌉₊ : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) + 1 := by exact_mod_cast hle
        _ ≤ 2 * N + 1 := by linarith [Nat.floor_le (by linarith : 0 ≤ 2 * N)]
    have htriv : SfChoice liouville N Q ((h : ℝ) / (s : ℝ) + β) a L U ≤ (2 * Q + 1) * (2 * N + 1) := by
      unfold SfChoice
      calc ∑ q ∈ dyadic Q,
              ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
                if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then liouville n * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0‖
          ≤ ∑ _q ∈ dyadic Q, (2 * N + 1) := by
            refine Finset.sum_le_sum fun q _ => ?_
            calc ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
                    if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then liouville n * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0‖
                ≤ ∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
                    ‖if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then liouville n * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ _n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun n _ => ?_
                  split_ifs
                  · rw [norm_mul, norm_e_p3, mul_one]; unfold liouville; simp
                  · simp
              _ = ((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).card : ℝ) := by simp
              _ ≤ 2 * N + 1 := hIcc_card
        _ = ((dyadic Q).card : ℝ) * (2 * N + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * Q + 1) * (2 * N + 1) := mul_le_mul_of_nonneg_right hcardQ (by linarith)
    have h1_le_Nr : 1 ≤ N ^ (1 - c) := Real.one_le_rpow hN1 (by linarith)
    have hKsm : Ksmall ≤ K := le_max_right _ _
    have hprod : (2 * Q + 1) * (2 * N + 1) ≤ 81 := by nlinarith
    have h81 : (81 : ℝ) ≤ K * N ^ (1 - c) := by
      calc (81 : ℝ) ≤ Ksmall * 1 := by norm_num [Ksmall]
        _ ≤ K * N ^ (1 - c) := mul_le_mul hKsm h1_le_Nr (by norm_num) hK_pos.le
    linarith
  · -- Main regime: N ≥ 4
    push_neg at hN4
    set D : ℝ := N ^ (η / 4)
    have hD1 : 1 ≤ D := Real.one_le_rpow hN1 (by positivity)
    set R : ℕ := ⌊Real.sqrt (2 * N)⌋₊
    have hR_eq : Nat.sqrt ⌊2 * N⌋₊ ≤ R := by
      apply Nat.le_floor
      have h1 : (Nat.sqrt ⌊2 * N⌋₊ : ℝ) ≤ Real.sqrt (⌊2 * N⌋₊ : ℝ) := Real.nat_sqrt_le_real_sqrt
      have h2 : Real.sqrt (⌊2 * N⌋₊ : ℝ) ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt (Nat.floor_le (by linarith))
      exact h1.trans h2
    have hR_ge : ∀ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
        liouville n = ∑ e ∈ Finset.Icc 1 R, if e ^ 2 ∣ n then moebiusC (n / e ^ 2) else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := by
        have hN_le : N ≤ (n : ℝ) := (Nat.le_ceil N).trans (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
        exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
      have hnM : n ≤ ⌊2 * N⌋₊ := (Finset.mem_Icc.mp hn).2
      rw [liouville_eq_sum_sqrt n ⌊2 * N⌋₊ hn1 hnM]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hR_eq) ?_
      intro e he hnot
      rw [Finset.mem_Icc] at he hnot
      have he_gt : Nat.sqrt ⌊2 * N⌋₊ < e := by omega
      have hnot_dvd : ¬ e ^ 2 ∣ n := by
        intro hdvd
        have hle : e ^ 2 ≤ ⌊2 * N⌋₊ := (Nat.le_of_dvd (by omega) hdvd).trans hnM
        have : e ≤ Nat.sqrt ⌊2 * N⌋₊ := Nat.le_sqrt.mpr (by simpa [sq] using hle)
        omega
      simp [hnot_dvd]
    -- Split e ∈ Icc 1 R into Head (e ≤ D) and Tail (D < e)
    set Head := (Finset.Icc 1 R).filter (fun e : ℕ => (e : ℝ) ≤ D)
    set Tail := (Finset.Icc 1 R).filter (fun e : ℕ => D < (e : ℝ))
    have hsplit_q : ∀ q ∈ dyadic Q,
        ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then liouville n * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0‖ ≤
        (∑ e ∈ Head,
          ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
              moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0‖) +
        (∑ e ∈ Tail,
          (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => e ^ 2 ∣ n ∧ n ≡ a q [MOD q])).card : ℝ)) := by
      intro q _
      have hrew :
          (∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then liouville n * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0) =
          (∑ e ∈ Head, ∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
              moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0) +
          (∑ e ∈ Tail, ∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
              moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0) := by
        have h1 : ∀ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            (if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then liouville n * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0) =
            ∑ e ∈ Finset.Icc 1 R,
              if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
                moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0 := by
          intro n hn
          rw [hR_ge n hn]
          by_cases hcnd : L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q]
          · rw [if_pos hcnd, Finset.sum_mul]
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases hdvd : e ^ 2 ∣ n <;> simp [hcnd, hdvd]
          · rw [if_neg hcnd]
            symm; refine Finset.sum_eq_zero fun e _ => ?_
            have : ¬ (L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n) := fun h' =>
              hcnd ⟨h'.1, h'.2.1, h'.2.2.1⟩
            rw [if_neg this]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 R) (fun e : ℕ => (e : ℝ) ≤ D)
          (fun e => ∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
              moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0)).symm
        simpa only [Head, Tail, not_le] using hpart
      rw [hrew]
      refine (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
      calc ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
              if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
                moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0‖
          ≤ ∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
              ‖if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
                moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
              if e ^ 2 ∣ n ∧ n ≡ a q [MOD q] then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun n _ => ?_
            by_cases h1 : L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n
            · rw [if_pos h1, if_pos ⟨h1.2.2.2, h1.2.2.1⟩, norm_mul, norm_e_p3, mul_one]
              unfold moebiusC
              by_cases hsf : Squarefree (n / e ^ 2)
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
            · rw [if_neg h1, norm_zero]; split_ifs <;> norm_num
        _ = (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => e ^ 2 ∣ n ∧ n ≡ a q [MOD q])).card : ℝ) := by
            rw [Finset.sum_boole]
    -- Bound the Tail sum using square_discard_half_ge
    have hTail_bd :
        (∑ q ∈ dyadic Q, ∑ e ∈ Tail,
          (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => e ^ 2 ∣ n ∧ n ≡ a q [MOD q])).card : ℝ)) ≤
        Ktail * N ^ (1 - c) := by
      have hsd := square_discard_half_ge N Q D hN hQ hD1 a ha
      have hND : N / D ≤ N ^ (1 - c) := by
        calc N / D = N ^ (1 : ℝ) * N ^ (-(η / 4)) := by
              rw [Real.rpow_one, Real.rpow_neg hNpos.le, div_eq_mul_inv]
          _ = N ^ (1 - η / 4) := by rw [← Real.rpow_add hNpos]; ring_nf
          _ ≤ N ^ (1 - c) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hQsqrt : (2 * Q + 2) * Real.sqrt (2 * N) ≤ 4 * Real.sqrt 2 * N ^ (1 - c) := by
        have h1_le_Nth : 1 ≤ N ^ θ := Real.one_le_rpow hN1 (by linarith)
        have h2Q2 : 2 * Q + 2 ≤ 4 * N ^ θ := by linarith
        have hsqrt_eq : Real.sqrt (2 * N) = Real.sqrt 2 * N ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow N]
        calc (2 * Q + 2) * Real.sqrt (2 * N)
            ≤ (4 * N ^ θ) * (Real.sqrt 2 * N ^ (1 / 2 : ℝ)) := by
              rw [hsqrt_eq]; exact mul_le_mul_of_nonneg_right h2Q2 (by positivity)
          _ = 4 * Real.sqrt 2 * (N ^ θ * N ^ (1 / 2 : ℝ)) := by ring
          _ = 4 * Real.sqrt 2 * N ^ (θ + 1 / 2) := by rw [← Real.rpow_add hNpos]
          _ ≤ 4 * Real.sqrt 2 * N ^ (1 - c) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      calc _ ≤ 4 * N / D + 2 * Q * Real.sqrt (2 * N) + 2 * Real.sqrt (2 * N) := hsd
        _ = 4 * (N / D) + (2 * Q + 2) * Real.sqrt (2 * N) := by ring
        _ ≤ 4 * N ^ (1 - c) + 4 * Real.sqrt 2 * N ^ (1 - c) := by linarith
        _ = Ktail * N ^ (1 - c) := by simp [Ktail]; ring
    -- Bound the Head sum term-by-term via Spec_prop_small_height at (η/2, c/2)
    have hHead_per_e : ∀ e ∈ Head,
        (∑ q ∈ dyadic Q,
          ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
              moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0‖) ≤
        2 * K1 * ((1 : ℝ) / (e : ℝ)) * N ^ (1 - 3 * c / 2) := by
      intro e he
      have he_mem := Finset.mem_filter.mp he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he_mem.1).1
      have he_le_D : (e : ℝ) ≤ D := he_mem.2
      have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
      have he2_pos : (0 : ℝ) < (e : ℝ) ^ 2 := by positivity
      set Ne : ℝ := N / (e : ℝ) ^ 2
      have hNe_pos : 0 < Ne := div_pos hNpos he2_pos
      have he2_le : (e : ℝ) ^ 2 ≤ N ^ (η / 2) := by
        calc (e : ℝ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ he_pos.le he_le_D 2
          _ = (N ^ (η / 4)) ^ (2 : ℝ) := by norm_cast
          _ = N ^ (η / 2) := by rw [← Real.rpow_mul hNpos.le]; congr 1; ring
      have hNe_ge2 : 2 ≤ Ne := by
        have h1 : N ^ (1 - η / 2) ≤ Ne := by
          rw [le_div_iff₀ he2_pos]
          calc N ^ (1 - η / 2) * (e : ℝ) ^ 2 ≤ N ^ (1 - η / 2) * N ^ (η / 2) :=
                mul_le_mul_of_nonneg_left he2_le (Real.rpow_nonneg hNpos.le _)
            _ = N ^ (1 : ℝ) := by rw [← Real.rpow_add hNpos]; congr 1; ring
            _ = N := Real.rpow_one N
        have h2 : (2 : ℝ) ≤ N ^ (1 - η / 2) := by
          calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
                rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
                norm_num
            _ ≤ N ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hN4 (by norm_num)
            _ ≤ N ^ (1 - η / 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        exact h2.trans h1
      -- Construct (ae, Le, Ue) on dyadic Q
      have hex_ae : ∀ q : ℕ, ∃ b : ℕ, Nat.Coprime b q ∧
          (1 ≤ q → Nat.Coprime e q → e ^ 2 * b ≡ a q [MOD q]) := by
        intro q
        by_cases hq : 1 ≤ q ∧ Nat.Coprime e q
        · obtain ⟨b, hbcop, hbmod⟩ := coprime_sq_inv_exists hq.1 hq.2 (ha q)
          exact ⟨b, hbcop, fun _ _ => hbmod⟩
        · exact ⟨1, Nat.coprime_one_left q, fun h1 h2 => absurd ⟨h1, h2⟩ hq⟩
      choose ae hae_cop hae_mod using hex_ae
      let Le : ℕ → ℝ := fun q => if Nat.Coprime e q then L q / (e : ℝ) ^ 2 else 2 * Ne
      let Ue : ℕ → ℝ := fun q => if Nat.Coprime e q then U q / (e : ℝ) ^ 2 else Ne
      have hLUe : ∀ q, Ne ≤ Le q ∧ Ue q ≤ 2 * Ne := by
        intro q
        by_cases hcop_eq : Nat.Coprime e q
        · simp only [Le, Ue, if_pos hcop_eq]
          exact ⟨div_le_div_of_nonneg_right (hLU q).1 he2_pos.le,
            by rw [show 2 * Ne = (2 * N) / (e : ℝ) ^ 2 by simp [Ne]; ring]
               exact div_le_div_of_nonneg_right (hLU q).2 he2_pos.le⟩
        · simp only [Le, Ue, if_neg hcop_eq]
          constructor <;> linarith
      -- Reduce frequency e^2 * h / s = he_num / se
      set g_e : ℕ := Nat.gcd ((e ^ 2 : ℕ) * h.natAbs) s
      set he_num : ℤ := ((e ^ 2 : ℕ) : ℤ) * h / (g_e : ℤ)
      set se : ℕ := s / g_e
      have hg_pos : 0 < g_e := Nat.gcd_pos_of_pos_right _ (by omega)
      have hse_pos : 1 ≤ se := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hg_pos
      have hg_dvd_num : (g_e : ℤ) ∣ ((e ^ 2 : ℕ) : ℤ) * h := by
        have h1 : g_e ∣ (e ^ 2 * h.natAbs) := Nat.gcd_dvd_left _ _
        have h2 : (g_e : ℤ) ∣ (((e ^ 2 : ℕ) * h.natAbs : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h1
        have h3 : (((e ^ 2 : ℕ) * h.natAbs : ℕ) : ℤ) = (((e ^ 2 : ℕ) : ℤ) * h).natAbs := by
          simp [Int.natAbs_mul]
        rw [h3] at h2
        exact Int.dvd_natAbs.mp h2
      have hhe_cop : Nat.Coprime he_num.natAbs se := by
        have hnat : he_num.natAbs = (e ^ 2 * h.natAbs) / g_e := by
          have hmul : (g_e : ℤ) * he_num = ((e ^ 2 : ℕ) : ℤ) * h := Int.mul_ediv_cancel' hg_dvd_num
          have h1 : g_e * he_num.natAbs = e ^ 2 * h.natAbs := by
            have := congrArg Int.natAbs hmul
            simpa [Int.natAbs_mul] using this
          exact Nat.eq_div_of_mul_eq_right hg_pos.ne' h1
        rw [hnat]
        exact Nat.coprime_div_gcd_div_gcd hg_pos
      have hfreq_eq : ((he_num : ℝ) / (se : ℝ) + β * (e : ℝ) ^ 2) = ((h : ℝ) / (s : ℝ) + β) * (e : ℝ) ^ 2 := by
        suffices hrat : (he_num : ℝ) / (se : ℝ) = ((h : ℝ) / (s : ℝ)) * (e : ℝ) ^ 2 by
          rw [hrat]; ring
        have h1 : ((g_e : ℤ) * he_num : ℤ) = ((e ^ 2 : ℕ) : ℤ) * h := Int.mul_ediv_cancel' hg_dvd_num
        have h2 : s = se * g_e := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
        have hgr : (g_e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
        have hser : (se : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h1r : (g_e : ℝ) * (he_num : ℝ) = (e : ℝ) ^ 2 * (h : ℝ) := by exact_mod_cast h1
        have h2r : (s : ℝ) = (se : ℝ) * (g_e : ℝ) := by exact_mod_cast h2
        rw [h2r]
        field_simp [hgr, hser]
        linarith
      -- Relate the inner sum for each q to SfChoice moebiusC Ne Q (he_num / se) ae Le Ue
      have hsum_eq_Sf :
          (∑ q ∈ dyadic Q,
            ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
              if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
                moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0‖) =
          SfChoice moebiusC Ne Q ((he_num : ℝ) / (se : ℝ) + β * (e : ℝ) ^ 2) ae Le Ue := by
        unfold SfChoice
        refine Finset.sum_congr rfl fun q hq => congrArg norm ?_
        have hq1 : 1 ≤ q := by
          unfold dyadic at hq; rw [Finset.mem_Ioc] at hq; omega
        by_cases hcop_eq : Nat.Coprime e q
        · -- Bijection n = e^2 * m
          have hlhs :
              (∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
                if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
                  moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0) =
              ∑ n ∈ (Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n => e ^ 2 ∣ n),
                if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then
                  moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ => ?_
            by_cases hd : e ^ 2 ∣ n <;> simp [hd]
          rw [hlhs]
          refine (Finset.sum_bij (fun m _ => e ^ 2 * m) ?_ ?_ ?_ ?_).symm
          · intro m hm
            rw [Finset.mem_Icc] at hm
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩
            · apply Nat.ceil_le.mpr
              have h1 : Ne ≤ (m : ℝ) := (Nat.le_ceil Ne).trans (by exact_mod_cast hm.1)
              have h2 : N ≤ (e : ℝ) ^ 2 * (m : ℝ) := by
                have := mul_le_mul_of_nonneg_left h1 he2_pos.le
                have : (e : ℝ) ^ 2 * Ne = N := by simp [Ne]; field_simp [he2_pos.ne']
                linarith
              exact_mod_cast h2
            · apply Nat.le_floor
              have h1 : (m : ℝ) ≤ 2 * Ne := (Nat.cast_le.mpr hm.2).trans (Nat.floor_le (by linarith))
              have h2 : (e : ℝ) ^ 2 * (m : ℝ) ≤ 2 * N := by
                have := mul_le_mul_of_nonneg_left h1 he2_pos.le
                have : (e : ℝ) ^ 2 * (2 * Ne) = 2 * N := by simp [Ne]; field_simp [he2_pos.ne']
                linarith
              exact_mod_cast h2
          · intro m₁ _ m₂ _ hmul
            exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < e ^ 2) hmul
          · intro n hn
            simp only [Finset.mem_filter, Finset.mem_Icc] at hn
            obtain ⟨⟨hn1, hn2⟩, ⟨m, rfl⟩⟩ := hn
            refine ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
            · apply Nat.ceil_le.mpr
              have h1 : N ≤ (e : ℝ) ^ 2 * (m : ℝ) := by
                have htmp : N ≤ ((e ^ 2 * m : ℕ) : ℝ) := (Nat.le_ceil N).trans (Nat.cast_le.mpr hn1)
                simpa [Nat.cast_mul, Nat.cast_pow] using htmp
              exact (div_le_iff₀' he2_pos).mpr h1
            · apply Nat.le_floor
              have h1 : (e : ℝ) ^ 2 * (m : ℝ) ≤ 2 * N := by
                have htmp : ((e ^ 2 * m : ℕ) : ℝ) ≤ 2 * N :=
                  (Nat.cast_le.mpr hn2).trans (Nat.floor_le (by linarith : 0 ≤ 2 * N))
                simpa [Nat.cast_mul, Nat.cast_pow] using htmp
              have : 2 * Ne = (2 * N) / (e : ℝ) ^ 2 := by simp [Ne]; ring
              rw [this, le_div_iff₀' he2_pos]; exact h1
          · intro m _
            have hdiv_eq : e ^ 2 * m / e ^ 2 = m := Nat.mul_div_right m (by positivity)
            have hL_iff : Le q ≤ (m : ℝ) ↔ L q ≤ ((e ^ 2 * m : ℕ) : ℝ) := by
              simp only [Le, if_pos hcop_eq, Nat.cast_mul, Nat.cast_pow]
              rw [div_le_iff₀' he2_pos]
            have hU_iff : (m : ℝ) ≤ Ue q ↔ ((e ^ 2 * m : ℕ) : ℝ) ≤ U q := by
              simp only [Ue, if_pos hcop_eq, Nat.cast_mul, Nat.cast_pow]
              rw [le_div_iff₀' he2_pos]
            have hmod_iff : m ≡ ae q [MOD q] ↔ e ^ 2 * m ≡ a q [MOD q] := by
              have hbase : e ^ 2 * ae q ≡ a q [MOD q] := hae_mod q hq1 hcop_eq
              constructor
              · intro hm; exact (hm.mul_left (e ^ 2)).trans hbase
              · intro hm
                have h1 : e ^ 2 * m ≡ e ^ 2 * ae q [MOD q] := hm.trans hbase.symm
                exact Nat.ModEq.cancel_left_of_coprime (hcop_eq.pow_left 2).symm h1
            have harg : ((he_num : ℝ) / (se : ℝ) + β * (e : ℝ) ^ 2) * (m : ℝ) =
                ((h : ℝ) / (s : ℝ) + β) * ((e ^ 2 * m : ℕ) : ℝ) := by
              rw [hfreq_eq]; push_cast; ring
            simp only [hL_iff, hU_iff, hmod_iff, hdiv_eq, harg]
        · -- Both sides are 0 when ¬ Nat.Coprime e q
          have hlhs0 : (∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
              if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
                moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0) = 0 := by
            refine Finset.sum_eq_zero fun n _ => ?_
            have hfalse : ¬ (L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n) := by
              rintro ⟨_, _, hmod, hdvd⟩
              have hcop_nq : Nat.Coprime n q := by
                rw [Nat.Coprime, Nat.ModEq.gcd_eq hmod]; exact ha q
              have hedvd : e ∣ n := dvd_trans (dvd_pow_self e two_ne_zero) hdvd
              exact hcop_eq (hcop_nq.coprime_dvd_left hedvd)
            rw [if_neg hfalse]
          have hrhs0 : (∑ n ∈ Finset.Icc ⌈Ne⌉₊ ⌊2 * Ne⌋₊,
              if Le q ≤ n ∧ (n : ℝ) ≤ Ue q ∧ n ≡ ae q [MOD q] then
                moebiusC n * Spec.e (((he_num : ℝ) / (se : ℝ) + β * (e : ℝ) ^ 2) * n) else 0) = 0 := by
            refine Finset.sum_eq_zero fun n _ => ?_
            have hfalse : ¬ (Le q ≤ n ∧ (n : ℝ) ≤ Ue q ∧ n ≡ ae q [MOD q]) := by
              simp only [Le, Ue, hcop_eq, ↓reduceIte]
              intro h'; linarith
            rw [if_neg hfalse]
          rw [hlhs0, hrhs0]
      -- Verify Q^2 * se ≤ Ne^(1 - η/2) and apply hK1
      have hse_le_s : (se : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.div_le_self s g_e
      have hB1 : (1 : ℝ) ≤ 1 + N * |β| := by
        have : 0 ≤ N * |β| := mul_nonneg hNpos.le (abs_nonneg β)
        linarith
      have hH'eq : smallHeight Ne se (β * (e : ℝ) ^ 2) = (se : ℝ) * (1 + N * |β|) := by
        have hNeβ : Ne * |β * (e : ℝ) ^ 2| = N * |β| := by
          rw [abs_mul, abs_of_nonneg (le_of_lt he2_pos)]
          simp only [Ne]; field_simp
        simp only [smallHeight, hNeβ]
      have hHeq : smallHeight N s β = (s : ℝ) * (1 + N * |β|) := rfl
      have hQ2se : Q ^ 2 * smallHeight Ne se (β * (e : ℝ) ^ 2) ≤ Ne ^ (1 - η / 2) := by
        rw [hH'eq]
        have h1 : Q ^ 2 * ((se : ℝ) * (1 + N * |β|)) ≤ N ^ (1 - η) := by
          calc Q ^ 2 * ((se : ℝ) * (1 + N * |β|)) ≤ (N ^ θ) ^ 2 * smallHeight N s β := by
                rw [hHeq]
                apply mul_le_mul (pow_le_pow_left₀ (by linarith) hQ_le 2)
                  (mul_le_mul_of_nonneg_right hse_le_s (by linarith)) (by positivity) (by positivity)
            _ ≤ (N ^ θ) ^ 2 * N ^ σ₁ := mul_le_mul_of_nonneg_left hs1 (by positivity)
            _ = N ^ (2 * θ + σ₁) := by
                rw [show (N ^ θ) ^ 2 = (N ^ θ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hNpos.le,
                    ← Real.rpow_add hNpos]; congr 1; ring
            _ = N ^ (1 - η) := by simp [η]; ring_nf
        have h2 : N ^ (1 - η) ≤ Ne ^ (1 - η / 2) := by
          have hpow_le : ((e : ℝ) ^ 2) ^ (1 - η / 2) ≤ N ^ (η / 2) := by
            calc ((e : ℝ) ^ 2) ^ (1 - η / 2)
                ≤ (N ^ (η / 2)) ^ (1 - η / 2) :=
                  Real.rpow_le_rpow he2_pos.le he2_le (by linarith)
              _ = N ^ ((η / 2) * (1 - η / 2)) := by rw [← Real.rpow_mul hNpos.le]
              _ ≤ N ^ (η / 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
          rw [show Ne = N / (e : ℝ) ^ 2 from rfl, Real.div_rpow hNpos.le he2_pos.le,
              le_div_iff₀ (Real.rpow_pos_of_pos he2_pos _)]
          calc N ^ (1 - η) * ((e : ℝ) ^ 2) ^ (1 - η / 2)
              ≤ N ^ (1 - η) * N ^ (η / 2) :=
                mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hNpos.le _)
            _ = N ^ (1 - η / 2) := by rw [← Real.rpow_add hNpos]; congr 1; ring
        exact h1.trans h2
      have hbound := hK1 Ne Q hNe_ge2 hQ he_num se (β * (e : ℝ) ^ 2) hse_pos hhe_cop hQ2se moebiusC
        (by simp) ae hae_cop Le Ue hLUe
      rw [hsum_eq_Sf]
      -- Bound both terms of hbound by (1/e) * N^(1 - 3c/2)
      have hse_ge : (s : ℝ) / (e : ℝ) ^ 2 ≤ (se : ℝ) := by
        have hg_eq : g_e = Nat.gcd (e ^ 2) s := by
          simp only [g_e]
          exact Nat.Coprime.gcd_mul_right_cancel (e ^ 2) hcop
        have hg_le : g_e ≤ e ^ 2 := by
          rw [hg_eq]; exact Nat.gcd_le_left s (by positivity)
        have hmul : (s : ℝ) = (se : ℝ) * (g_e : ℝ) := by
          exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
        rw [div_le_iff₀ he2_pos, hmul]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hg_le) (Nat.cast_nonneg _)
      have hterm1 : Ne ^ (1 + c / 2) * (smallHeight Ne se (β * (e : ℝ) ^ 2)) ^ (-(1 / 2 : ℝ)) ≤
          ((1 : ℝ) / (e : ℝ)) * N ^ (1 - 3 * c / 2) := by
        rw [hH'eq]
        set S : ℝ := (s : ℝ) * (1 + N * |β|) with hS_def
        set S' : ℝ := (se : ℝ) * (1 + N * |β|) with hS'_def
        have hs_pos : (0 : ℝ) < S := mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
        have hSge : S / (e : ℝ) ^ 2 ≤ S' := by
          rw [hS_def, hS'_def, mul_div_right_comm]
          exact mul_le_mul_of_nonneg_right hse_ge (by linarith)
        have hs0' : N ^ σ₀ ≤ S := hs0
        have hse_rpow : S' ^ (-(1 / 2 : ℝ)) ≤ S ^ (-(1 / 2 : ℝ)) * (e : ℝ) := by
          have h1 : S' ^ (-(1 / 2 : ℝ)) ≤ (S / (e : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (div_pos hs_pos he2_pos) hSge (by norm_num)
          have h2 : (S / (e : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = S ^ (-(1 / 2 : ℝ)) * (e : ℝ) := by
            rw [Real.div_rpow hs_pos.le he2_pos.le,
                show ((e : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = (e : ℝ) ^ (-(1 : ℝ)) by
                  rw [show (e : ℝ) ^ 2 = (e : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul he_pos.le]
                  congr 1; norm_num,
                Real.rpow_neg_one, div_inv_eq_mul]
          linarith
        have hNe_eq : Ne ^ (1 + c / 2) = N ^ (1 + c / 2) * (e : ℝ) ^ (-(2 + c)) := by
          rw [show Ne = N / (e : ℝ) ^ 2 from rfl, Real.div_rpow hNpos.le he2_pos.le,
              div_eq_mul_inv, ← Real.rpow_neg he2_pos.le,
              show (e : ℝ) ^ 2 = (e : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul he_pos.le]
          congr 2; ring
        have he_pow : (e : ℝ) ^ (-(2 + c)) * (e : ℝ) ≤ (1 : ℝ) / (e : ℝ) := by
          have he1r : (1 : ℝ) ≤ e := by exact_mod_cast he1
          calc (e : ℝ) ^ (-(2 + c)) * (e : ℝ)
              = (e : ℝ) ^ (-(2 + c)) * (e : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (e : ℝ) ^ (-(1 + c)) := by rw [← Real.rpow_add he_pos]; congr 1; ring
            _ ≤ (e : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le he1r (by linarith)
            _ = (1 : ℝ) / (e : ℝ) := by rw [Real.rpow_neg_one, one_div]
        have hs_bd : S ^ (-(1 / 2 : ℝ)) ≤ N ^ (-(σ₀ / 2)) := by
          calc S ^ (-(1 / 2 : ℝ)) ≤ (N ^ σ₀) ^ (-(1 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos _) hs0' (by norm_num)
            _ = N ^ (-(σ₀ / 2)) := by rw [← Real.rpow_mul hNpos.le]; congr 1; ring
        calc Ne ^ (1 + c / 2) * S' ^ (-(1 / 2 : ℝ))
            ≤ (N ^ (1 + c / 2) * (e : ℝ) ^ (-(2 + c))) * (S ^ (-(1 / 2 : ℝ)) * (e : ℝ)) := by
              rw [hNe_eq]; exact mul_le_mul_of_nonneg_left hse_rpow (by positivity)
          _ = ((e : ℝ) ^ (-(2 + c)) * (e : ℝ)) * (N ^ (1 + c / 2) * S ^ (-(1 / 2 : ℝ))) := by ring
          _ ≤ ((1 : ℝ) / (e : ℝ)) * (N ^ (1 + c / 2) * N ^ (-(σ₀ / 2))) := by
              apply mul_le_mul he_pow (mul_le_mul_of_nonneg_left hs_bd (by positivity))
                (by positivity) (by positivity)
          _ = ((1 : ℝ) / (e : ℝ)) * N ^ (1 + c / 2 - σ₀ / 2) := by
              rw [← Real.rpow_add hNpos, sub_eq_add_neg]
          _ ≤ ((1 : ℝ) / (e : ℝ)) * N ^ (1 - 3 * c / 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hterm2 : Ne ^ (1 - (η / 2) / 16 + c / 2) ≤ ((1 : ℝ) / (e : ℝ)) * N ^ (1 - 3 * c / 2) := by
        have he1r : (1 : ℝ) ≤ e := by exact_mod_cast he1
        have hNe_eq : Ne ^ (1 - (η / 2) / 16 + c / 2) =
            ((e : ℝ) ^ (-2 * (1 - (η / 2) / 16 + c / 2))) * N ^ (1 - (η / 2) / 16 + c / 2) := by
          rw [show Ne = N / (e : ℝ) ^ 2 from rfl, Real.div_rpow hNpos.le he2_pos.le,
              div_eq_mul_inv, ← Real.rpow_neg he2_pos.le,
              show (e : ℝ) ^ 2 = (e : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul he_pos.le, mul_comm]
          congr 2; ring
        rw [hNe_eq]
        apply mul_le_mul
        · calc (e : ℝ) ^ (-2 * (1 - (η / 2) / 16 + c / 2))
              ≤ (e : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le he1r (by linarith)
            _ = (1 : ℝ) / (e : ℝ) := by rw [Real.rpow_neg_one, one_div]
        · exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        · exact Real.rpow_nonneg hNpos.le _
        · positivity
      calc SfChoice moebiusC Ne Q ((he_num : ℝ) / (se : ℝ) + β * (e : ℝ) ^ 2) ae Le Ue
          ≤ K1 * (Ne ^ (1 + c / 2) * (smallHeight Ne se (β * (e : ℝ) ^ 2)) ^ (-(1 / 2 : ℝ)) +
              Ne ^ (1 - (η / 2) / 16 + c / 2)) := hbound
        _ ≤ K1 * (((1 : ℝ) / (e : ℝ)) * N ^ (1 - 3 * c / 2) +
              ((1 : ℝ) / (e : ℝ)) * N ^ (1 - 3 * c / 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hK1_pos.le
        _ = 2 * K1 * ((1 : ℝ) / (e : ℝ)) * N ^ (1 - 3 * c / 2) := by ring
    -- Sum Head over e ∈ Head (subset of Icc 1 ⌊D⌋₊)
    have hHead_bd :
        (∑ q ∈ dyadic Q, ∑ e ∈ Head,
          ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
              moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0‖) ≤
        Khead * N ^ (1 - c) := by
      rw [Finset.sum_comm]
      have hsub : Head ⊆ Finset.Icc 1 ⌊D⌋₊ := by
        intro e he
        simp only [Head, Finset.mem_filter, Finset.mem_Icc] at he ⊢
        exact ⟨he.1.1, Nat.le_floor he.2⟩
      have hflD1 : 1 ≤ ⌊D⌋₊ := Nat.le_floor (by norm_cast)
      have hharm : ∑ e ∈ Head, (1 : ℝ) / (e : ℝ) ≤ 1 + Real.log N := by
        calc ∑ e ∈ Head, (1 : ℝ) / (e : ℝ)
            ≤ ∑ e ∈ Finset.Icc 1 ⌊D⌋₊, (1 : ℝ) / (e : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ 1 + Real.log (⌊D⌋₊ : ℝ) := harmonic_le_one_add_log_p3 ⌊D⌋₊ hflD1
          _ ≤ 1 + Real.log N := by
              have hfl_le : (⌊D⌋₊ : ℝ) ≤ N :=
                (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hN1 (by linarith))
              linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega)) hfl_le]
      have hlog_abs : 1 + Real.log N ≤ Clog * N ^ (c / 2) := by
        have h1 : 1 ≤ N ^ (c / 2) := Real.one_le_rpow hN1 (by positivity)
        have h2 := log_le_rpow_div_p3 hN1 (by positivity : 0 < c / 2)
        have hrew : Clog * N ^ (c / 2) = N ^ (c / 2) + N ^ (c / 2) / (c / 2) := by simp only [Clog]; ring
        linarith
      calc ∑ e ∈ Head, ∑ q ∈ dyadic Q,
              ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
                if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
                  moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0‖
          ≤ ∑ e ∈ Head, (2 * K1 * ((1 : ℝ) / (e : ℝ)) * N ^ (1 - 3 * c / 2)) :=
            Finset.sum_le_sum hHead_per_e
        _ = (2 * K1 * N ^ (1 - 3 * c / 2)) * (∑ e ∈ Head, (1 : ℝ) / (e : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
        _ ≤ (2 * K1 * N ^ (1 - 3 * c / 2)) * (Clog * N ^ (c / 2)) := by
            apply mul_le_mul_of_nonneg_left (hharm.trans hlog_abs) (by positivity)
        _ = Khead * (N ^ (1 - 3 * c / 2) * N ^ (c / 2)) := by simp [Khead]; ring
        _ = Khead * N ^ (1 - c) := by rw [← Real.rpow_add hNpos]; congr 2; ring
    -- Combine Head and Tail
    unfold SfChoice
    calc ∑ q ∈ dyadic Q,
            ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
              if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then liouville n * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0‖
        ≤ ∑ q ∈ dyadic Q,
            ((∑ e ∈ Head,
              ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
                if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
                  moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ) + β) * n) else 0‖) +
            (∑ e ∈ Tail,
              (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => e ^ 2 ∣ n ∧ n ≡ a q [MOD q])).card : ℝ))) :=
          Finset.sum_le_sum hsplit_q
      _ = (∑ q ∈ dyadic Q, ∑ e ∈ Head, _) + (∑ q ∈ dyadic Q, ∑ e ∈ Tail, _) := Finset.sum_add_distrib
      _ ≤ Khead * N ^ (1 - c) + Ktail * N ^ (1 - c) := add_le_add hHead_bd hTail_bd
      _ = (Khead + Ktail) * N ^ (1 - c) := by ring
      _ ≤ K * N ^ (1 - c) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hNpos.le _)

private lemma single_freq_all4_beta (hSH : Spec_prop_small_height)
    {θ σ₀ σ₁ : ℝ} (hθ1 : 4 / 9 ≤ θ) (hθ2 : θ < 1 / 2)
    (hσ0 : 0 < σ₀) (hσ01 : σ₀ < σ₁) (hσ1 : σ₁ < 1 - 2 * θ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (N Q : ℝ), 2 ≤ N → 1 / 2 ≤ Q → Q ≤ N ^ θ →
      ∀ (h : ℤ) (s : ℕ) (β : ℝ), 1 ≤ s → Nat.Coprime h.natAbs s →
        N ^ σ₀ ≤ smallHeight N s β → smallHeight N s β ≤ N ^ σ₁ →
      ∀ f ∈ ({vonMangoldtC, moebiusC, liouville, primeInd} : Set (ℕ → ℂ)),
      ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∀ (L U : ℕ → ℝ), (∀ q, N ≤ L q ∧ U q ≤ 2 * N) →
        SfChoice f N Q ((h : ℝ) / (s : ℝ) + β) a L U ≤ K * N ^ (1 - cft θ σ₀ σ₁) := by
  set η : ℝ := 1 - 2 * θ - σ₁
  set c : ℝ := cft θ σ₀ σ₁
  have hη_pos : 0 < η := by simp only [η]; linarith
  have hη_lt1 : η < 1 := by simp only [η]; linarith
  have hc_pos : 0 < c := by
    simp only [c, cft]
    exact mul_pos (by norm_num) (lt_min (by linarith) (by linarith))
  have hc_le_σ : 2 * c ≤ σ₀ / 2 := by
    simp only [c, cft]
    linarith [min_le_left (σ₀ / 2) ((1 - 2 * θ - σ₁) / 32)]
  have hc_le_η : 2 * c ≤ η / 32 := by
    simp only [c, cft, η]
    linarith [min_le_right (σ₀ / 2) ((1 - 2 * θ - σ₁) / 32)]
  obtain ⟨K0, hK0_pos, hK0⟩ := hSH η c hη_pos hη_lt1 hc_pos
  obtain ⟨Klam, hKlam_pos, hKlam⟩ := single_freq_liouville_beta hSH hθ1 hθ2 hσ0 hσ01 hσ1
  set δ : ℝ := (1 - c) - (θ + 1 / 2)
  have hδ_pos : 0 < δ := by simp only [δ]; linarith
  set Kp : ℝ := 4 * K0 / Real.log 2 + 3 * Real.sqrt 2 * ((2 : ℝ) ^ δ / (δ * Real.log 2) + 1)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hKp_pos : 0 < Kp := by simp only [Kp]; positivity
  set K : ℝ := max (2 * K0) (max Klam Kp)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K, hK_pos, ?_⟩
  intro N Q hN hQ hQ_le h s β hs hcop hs0 hs1 f hf a ha L U hLU
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hVM_mu : ∀ f' ∈ ({vonMangoldtC, moebiusC} : Set (ℕ → ℂ)),
      ∀ (a' : ℕ → ℕ), (∀ q, Nat.Coprime (a' q) q) →
      ∀ (L' U' : ℕ → ℝ), (∀ q, N ≤ L' q ∧ U' q ≤ 2 * N) →
        SfChoice f' N Q ((h : ℝ) / (s : ℝ) + β) a' L' U' ≤ (2 * K0) * N ^ (1 - c) := by
    intro f' hf' a' ha' L' U' hLU'
    have hQ2s : Q ^ 2 * smallHeight N s β ≤ N ^ (1 - η) := by
      calc Q ^ 2 * smallHeight N s β ≤ (N ^ θ) ^ 2 * N ^ σ₁ :=
            mul_le_mul (pow_le_pow_left₀ (by linarith) hQ_le 2) hs1
              (le_trans (Real.rpow_nonneg hNpos.le _) hs0) (by positivity)
        _ = N ^ (2 * θ + σ₁) := by
            rw [show (N ^ θ) ^ 2 = (N ^ θ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hNpos.le,
                ← Real.rpow_add hNpos]; congr 1; ring
        _ = N ^ (1 - η) := by simp [η]; ring_nf
    have hb := hK0 N Q hN hQ h s β hs hcop hQ2s f' hf' a' ha' L' U' hLU'
    have ht1 : N ^ (1 + c) * (smallHeight N s β) ^ (-(1 / 2 : ℝ)) ≤ N ^ (1 - c) := by
      have hs_bd : (smallHeight N s β) ^ (-(1 / 2 : ℝ)) ≤ N ^ (-(σ₀ / 2)) := by
        calc (smallHeight N s β) ^ (-(1 / 2 : ℝ)) ≤ (N ^ σ₀) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos _) hs0 (by norm_num)
          _ = N ^ (-(σ₀ / 2)) := by rw [← Real.rpow_mul hNpos.le]; congr 1; ring
      calc N ^ (1 + c) * (smallHeight N s β) ^ (-(1 / 2 : ℝ))
          ≤ N ^ (1 + c) * N ^ (-(σ₀ / 2)) := mul_le_mul_of_nonneg_left hs_bd (by positivity)
        _ = N ^ (1 + c - σ₀ / 2) := by rw [← Real.rpow_add hNpos]; ring_nf
        _ ≤ N ^ (1 - c) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have ht2 : N ^ (1 - η / 16 + c) ≤ N ^ (1 - c) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc SfChoice f' N Q ((h : ℝ) / (s : ℝ) + β) a' L' U'
        ≤ K0 * (N ^ (1 + c) * (smallHeight N s β) ^ (-(1 / 2 : ℝ)) + N ^ (1 - η / 16 + c)) := hb
      _ ≤ K0 * (N ^ (1 - c) + N ^ (1 - c)) :=
          mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hK0_pos.le
      _ = (2 * K0) * N ^ (1 - c) := by ring
  rcases hf with rfl | rfl | rfl | rfl
  · exact (hVM_mu vonMangoldtC (by simp) a ha L U hLU).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hNpos.le _))
  · exact (hVM_mu moebiusC (by simp) a ha L U hLU).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hNpos.le _))
  · exact (hKlam N Q hN hQ hQ_le h s β hs hcop hs0 hs1 a ha L U hLU).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hNpos.le _))
  · -- primeInd via unconditional DigitSums.H1.prime_transfer
    have hpt := DigitSums.H1.prime_transfer N Q ((h : ℝ) / (s : ℝ) + β) ((2 * K0) * N ^ (1 - c)) hN hQ
      (fun a' ha' L' U' hLU' => hVM_mu vonMangoldtC (by simp) a' ha' L' U' hLU') a ha L U hLU
    have hlogN_ge : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
    have hpart1 : 2 * (2 * K0 * N ^ (1 - c)) / Real.log N ≤ (4 * K0 / Real.log 2) * N ^ (1 - c) := by
      rw [show 2 * (2 * K0 * N ^ (1 - c)) / Real.log N = (4 * K0 / Real.log N) * N ^ (1 - c) by ring]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hNpos.le _)
      exact div_le_div_of_nonneg_left (by positivity) hlog2 hlogN_ge
    have hpart2 :
        (2 * Q + 1) * Real.sqrt (2 * N) * (Real.log (2 * N) / Real.log 2 + 1) ≤
        (3 * Real.sqrt 2 * ((2 : ℝ) ^ δ / (δ * Real.log 2) + 1)) * N ^ (1 - c) := by
      have h1_le_Nth : 1 ≤ N ^ θ := Real.one_le_rpow hN1 (by linarith)
      have h2Q1 : 2 * Q + 1 ≤ 3 * N ^ θ := by linarith
      have hsqrt_eq : Real.sqrt (2 * N) = Real.sqrt 2 * N ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow N]
      have hlog2N_nn : 0 ≤ Real.log (2 * N) / Real.log 2 + 1 := by
        have h1 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
        positivity
      have hlog2N : Real.log (2 * N) / Real.log 2 + 1 ≤
          ((2 : ℝ) ^ δ / (δ * Real.log 2) + 1) * N ^ δ := by
        have hl := log_le_rpow_div_p3 (by linarith : 1 ≤ 2 * N) hδ_pos
        have h2Nr : (2 * N) ^ δ = (2 : ℝ) ^ δ * N ^ δ := Real.mul_rpow (by norm_num) hNpos.le
        have h1Nδ : 1 ≤ N ^ δ := Real.one_le_rpow hN1 hδ_pos.le
        have hdiv : Real.log (2 * N) / Real.log 2 ≤ ((2 : ℝ) ^ δ / (δ * Real.log 2)) * N ^ δ := by
          calc Real.log (2 * N) / Real.log 2
              ≤ ((2 * N) ^ δ / δ) / Real.log 2 := div_le_div_of_nonneg_right hl hlog2.le
            _ = ((2 : ℝ) ^ δ / (δ * Real.log 2)) * N ^ δ := by
                rw [h2Nr, div_div, mul_div_right_comm]
        linarith
      calc (2 * Q + 1) * Real.sqrt (2 * N) * (Real.log (2 * N) / Real.log 2 + 1)
          ≤ (3 * N ^ θ) * (Real.sqrt 2 * N ^ (1 / 2 : ℝ)) *
              (((2 : ℝ) ^ δ / (δ * Real.log 2) + 1) * N ^ δ) := by
            rw [hsqrt_eq]
            apply mul_le_mul (mul_le_mul_of_nonneg_right h2Q1 (by positivity)) hlog2N
              hlog2N_nn (by positivity)
        _ = (3 * Real.sqrt 2 * ((2 : ℝ) ^ δ / (δ * Real.log 2) + 1)) *
              (N ^ θ * N ^ (1 / 2 : ℝ) * N ^ δ) := by ring
        _ = (3 * Real.sqrt 2 * ((2 : ℝ) ^ δ / (δ * Real.log 2) + 1)) * N ^ (1 - c) := by
            rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
            congr 2; simp only [δ]; ring
    calc SfChoice primeInd N Q ((h : ℝ) / (s : ℝ) + β) a L U
        ≤ (4 * K0 / Real.log 2) * N ^ (1 - c) +
            (3 * Real.sqrt 2 * ((2 : ℝ) ^ δ / (δ * Real.log 2) + 1)) * N ^ (1 - c) := by linarith
      _ = Kp * N ^ (1 - c) := by simp [Kp]; ring
      _ ≤ K * N ^ (1 - c) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hNpos.le _)

/-! ## 3. Main theorem -/

/-- **Paper 1 v4.3, `thm:main-unified` (b6), fourth bullet, first display**, from
`prop:small-height`, with saving `c = cft θ σ₀ σ₁`. -/
theorem headlineB6Bullet4_of_small_height
    (hSH : DigitSums.H1.Covering.Spec_prop_small_height) : HeadlineB6Bullet4 := by
  intro θ σ₀ σ₁ hθ1 hθ2 hσ0 hσ01 hσ1
  obtain ⟨K, hK_pos, hK⟩ := single_freq_all4_beta hSH hθ1 hθ2 hσ0 hσ01 hσ1
  have hc_pos : 0 < cft θ σ₀ σ₁ := by
    unfold cft
    exact mul_pos (by norm_num) (lt_min (by linarith) (by linarith))
  exact ⟨cft θ σ₀ σ₁, K, hc_pos, hK_pos, hK⟩

end DigitSums.H1.SH

#print axioms DigitSums.H1.SH.headlineB6Bullet4_of_small_height
