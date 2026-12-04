import Mathlib
import DigitSums.D8RowMidband7
import DigitSums.D8RowB2m
import DigitSums.D8RowB2o

/-!
# D8 Row 4 (`L003`, part 2): Stage 3 Type II ingredients (Parseval off-diagonal, uniform digits,
unified Subcase 2a/2b diagonal `DII` bound, and Steps 2–4)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
Subsection `pv-sec-midband`, Theorem `pvmb-thm:midband`, Stage 3 (Subcases 2a and 2b).

Proves:
* Part 1: Discrete Parseval (`parseval_norm_sq`), Cauchy–Schwarz convolution bound
  (`sum_coef_mul_le_one`), and `∑_{0 < |H| ≤ B} 2^{v_2(H)} ≤ 4 B (log_2 B + 1)`
  (`sum_two_pow_v2_le`).
* Part 2: Exact uniform-digit averaging for `k₀` (`sum_digits_uniform_k0`) and `m`
  (`sum_digits_uniform_m`).
* Part 3: Unified diagonal `DII` bound (`sum_DII_midband_le`) covering both Subcase 2a
  (`μ ≤ j'₀`, `d = 2^{j'₀ - μ}`, `μ₁ = μ - 2ρ`, `μ₂ = j'₀ + 2ρ + 2`) and Subcase 2b
  (`j'₁ ≤ μ`, `d = 1`, `μ₁ = j'₀ - 2ρ`, `μ₂ = μ + 2ρ + 2`).
* Part 4: Stage 3 Steps 2–4 (`midband_step2`, `midband_step3`, `midband_step4`), using
  `D8RowB2o.lemma17m` unconditionally.
-/

set_option autoImplicit false

namespace DigitSums.D8RowMidband8

open Finset BigOperators ClassicalIneq
open DigitSums.D8Analytic DigitSums.D8Analytic5
open DigitSums.D8RowMidband DigitSums.D8RowMidband2 DigitSums.D8RowMidband7
open DigitSums.D8RowB2b DigitSums.D8RowB2e DigitSums.D8RowB2g DigitSums.D8RowB2h
open DigitSums.D8RowB2j DigitSums.D8RowB2k DigitSums.D8RowB2l DigitSums.D8RowB2m DigitSums.D8RowB2o
open DigitSums.D8Windows2 DigitSums.D8Windows3 DigitSums.D8DivMoments

private abbrev conj (z : ℂ) : ℂ := starRingEnd ℂ z

private lemma norm_neg_one_pow (k : ℕ) : ‖(-1 : ℂ) ^ k‖ = 1 := by
  rw [norm_pow, norm_neg, norm_one, one_pow]

/-! ## Part 1: Parseval, Cauchy–Schwarz for `coef`, and `∑ 2^{v_2(H)}` -/

/-- Discrete Parseval inequality on `ℤ/N0`: if `‖G y‖ ≤ 1` for all `y < N0`, then
`∑_{h < N0} ‖coef N0 G h‖^2 ≤ 1`. -/
theorem parseval_norm_sq (N0 : ℕ) (hN0 : 1 ≤ N0) (G : ℕ → ℂ) (hG : ∀ y ∈ range N0, ‖G y‖ ≤ 1) :
    ∑ h ∈ range N0, ‖coef N0 G h‖ ^ 2 ≤ 1 := by
  have hparseval : ((∑ h ∈ range N0, ‖coef N0 G h‖ ^ 2 : ℝ) : ℂ) =
      (1 / (N0 : ℂ)) * ∑ y ∈ range N0, ((‖G y‖ ^ 2 : ℝ) : ℂ) := by
    have hL : ∀ h ∈ range N0, ((‖coef N0 G h‖ ^ 2 : ℝ) : ℂ) = coef N0 G h * conj (coef N0 G h) := by
      intro h _; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hR : ∀ y ∈ range N0, ((‖G y‖ ^ 2 : ℝ) : ℂ) = G y * conj (G y) := by
      intro y _; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_sum, sum_congr rfl hL, sum_congr rfl hR]
    -- Expand `coef N0 G h * conj (coef N0 G h)` and apply orthogonality `D8Analytic.orth`
    have hexp : ∀ h ∈ range N0, coef N0 G h * conj (coef N0 G h) =
        (1 / ((N0 : ℂ) ^ 2)) * ∑ y1 ∈ range N0, ∑ y2 ∈ range N0,
          G y1 * conj (G y2) * eC ((((y2 : ℤ) - (y1 : ℤ) : ℤ) : ℝ) * h / N0) := by
      intro h _
      unfold coef
      simp only [conj, map_mul, map_div₀, map_one, map_natCast, map_sum, D8RowB2e.conj_eC]
      rw [show (1 / (N0 : ℂ)) * (∑ x ∈ range N0, G x * eC (-((h : ℝ) * x / N0))) *
            ((1 / (N0 : ℂ)) * ∑ x ∈ range N0, starRingEnd ℂ (G x) * eC (- -((h : ℝ) * x / N0))) =
          (1 / (N0 : ℂ) ^ 2) * ((∑ x ∈ range N0, G x * eC (-((h : ℝ) * x / N0))) *
            ∑ x ∈ range N0, starRingEnd ℂ (G x) * eC ((h : ℝ) * x / N0)) by
        simp only [neg_neg]; ring]
      congr 1
      rw [sum_mul_sum]
      apply sum_congr rfl; intro y1 _; apply sum_congr rfl; intro y2 _
      have he : eC (-((h : ℝ) * y1 / N0)) * eC ((h : ℝ) * y2 / N0) =
          eC ((((y2 : ℤ) - (y1 : ℤ) : ℤ) : ℝ) * h / N0) := by
        rw [← eC_add]; congr 1; push_cast; ring
      calc G y1 * eC (-((h : ℝ) * y1 / N0)) * (starRingEnd ℂ (G y2) * eC ((h : ℝ) * y2 / N0))
          = G y1 * starRingEnd ℂ (G y2) * (eC (-((h : ℝ) * y1 / N0)) * eC ((h : ℝ) * y2 / N0)) := by ring
        _ = _ := by rw [he]
    rw [sum_congr rfl hexp, ← mul_sum, sum_comm]
    have hswap : ∑ y1 ∈ range N0, ∑ h ∈ range N0, ∑ y2 ∈ range N0,
          G y1 * conj (G y2) * eC ((((y2 : ℤ) - (y1 : ℤ) : ℤ) : ℝ) * h / N0) =
        ∑ y1 ∈ range N0, ∑ y2 ∈ range N0,
          G y1 * conj (G y2) * ∑ h ∈ range N0, eC ((((y2 : ℤ) - (y1 : ℤ) : ℤ) : ℝ) * h / N0) := by
      apply sum_congr rfl; intro y1 _; rw [sum_comm]
      apply sum_congr rfl; intro y2 _; rw [← mul_sum]
    rw [hswap]
    have hdiag : ∀ y1 ∈ range N0, ∑ y2 ∈ range N0,
        G y1 * conj (G y2) * ∑ h ∈ range N0, eC ((((y2 : ℤ) - (y1 : ℤ) : ℤ) : ℝ) * h / N0) =
        (N0 : ℂ) * (G y1 * conj (G y1)) := by
      intro y1 hy1
      have h1 : ∀ y2 ∈ range N0,
          ∑ h ∈ range N0, eC ((((y2 : ℤ) - (y1 : ℤ) : ℤ) : ℝ) * h / N0) =
          if y2 = y1 then (N0 : ℂ) else 0 := by
        intro y2 hy2
        rw [D8Analytic.orth N0 hN0 ((y2 : ℤ) - (y1 : ℤ))]
        have h1' := mem_range.1 hy1; have h2' := mem_range.1 hy2
        have hiff : (N0 : ℤ) ∣ ((y2 : ℤ) - (y1 : ℤ)) ↔ y2 = y1 := by
          constructor
          · intro hdvd
            have hnat : N0 ∣ ((y2 : ℤ) - (y1 : ℤ)).natAbs := Int.natCast_dvd.1 hdvd
            have hzero := Nat.eq_zero_of_dvd_of_lt hnat (by omega)
            omega
          · intro h; subst h; simp
        by_cases h : y2 = y1
        · rw [if_pos (hiff.2 h), if_pos h]
        · rw [if_neg (fun hc => h (hiff.1 hc)), if_neg h]
      rw [sum_congr rfl (fun y2 hy2 => by rw [h1 y2 hy2])]
      simp only [mul_ite, mul_zero, sum_ite_eq', hy1, ↓reduceIte]
      ring
    rw [sum_congr rfl hdiag, ← mul_sum]
    have hN0ne : (N0 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  have hreal : ∑ h ∈ range N0, ‖coef N0 G h‖ ^ 2 = (1 / (N0 : ℝ)) * ∑ y ∈ range N0, ‖G y‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [hparseval]; push_cast; rfl
  rw [hreal]
  calc (1 / (N0 : ℝ)) * ∑ y ∈ range N0, ‖G y‖ ^ 2
      ≤ (1 / (N0 : ℝ)) * ∑ _y ∈ range N0, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum; intro y hy
        have h1 := hG y hy
        nlinarith [norm_nonneg (G y)]
    _ = 1 := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_one, one_div_mul_cancel (by positivity)]

/-- Cauchy–Schwarz + Parseval: for any `H : ℕ` and `G1, G0` bounded by `1` on `range N0`,
`∑_{h1 < N0} ‖coef N0 G1 h1 * coef N0 G0 ((H + N0 - h1) % N0)‖ ≤ 1`. -/
theorem sum_coef_mul_le_one (N0 : ℕ) (hN0 : 1 ≤ N0) (G1 G0 : ℕ → ℂ)
    (hG1 : ∀ y ∈ range N0, ‖G1 y‖ ≤ 1) (hG0 : ∀ y ∈ range N0, ‖G0 y‖ ≤ 1) (H : ℕ) :
    ∑ h1 ∈ range N0, ‖coef N0 G1 h1 * coef N0 G0 ((H + N0 - h1) % N0)‖ ≤ 1 := by
  have hCS := sum_mul_sq_le_sq_mul_sq (range N0)
    (fun h1 => ‖coef N0 G1 h1‖) (fun h1 => ‖coef N0 G0 ((H + N0 - h1) % N0)‖)
  have hbij : ∑ h1 ∈ range N0, ‖coef N0 G0 ((H + N0 - h1) % N0)‖ ^ 2 =
      ∑ h0 ∈ range N0, ‖coef N0 G0 h0‖ ^ 2 := by
    refine sum_bij (fun h1 _ => (H + N0 - h1) % N0) ?_ ?_ ?_ ?_
    · intro h1 _; exact mem_range.2 (Nat.mod_lt _ (by omega))
    · intro a ha b hb heq
      have ha' := mem_range.1 ha; have hb' := mem_range.1 hb
      have h1 : (H + N0 - a + a) % N0 = (H + N0 - b + b) % N0 := by
        rw [show H + N0 - a + a = H + N0 by omega, show H + N0 - b + b = H + N0 by omega]
      have h2 : ((H + N0 - a) % N0 + a) % N0 = ((H + N0 - b) % N0 + b) % N0 := by
        simpa [Nat.add_mod] using h1
      rw [heq] at h2
      set c := (H + N0 - b) % N0
      have hZ : ((c + a : ℕ) : ℤ) % (N0 : ℤ) = ((c + b : ℕ) : ℤ) % (N0 : ℤ) := by exact_mod_cast h2
      have hdvd : (N0 : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
        have := Int.dvd_iff_emod_eq_zero.2 (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hZ)
        simpa [show ((c + a : ℕ) : ℤ) - ((c + b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) by push_cast; ring] using this
      have hzero := Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.1 hdvd) (by omega)
      omega
    · intro h0 hh0
      have hh0' := mem_range.1 hh0
      set h1 := (H + N0 - h0) % N0
      refine ⟨h1, mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
      have h1lt : h1 < N0 := Nat.mod_lt _ (by omega)
      have hZ : (((H + N0 - h1 : ℕ) : ℤ) % (N0 : ℤ)) = (h0 : ℤ) % (N0 : ℤ) := by
        have h1Z : (h1 : ℤ) % (N0 : ℤ) = ((H : ℤ) - (h0 : ℤ)) % (N0 : ℤ) := by
          have ha : (H + N0 - h0 : ℕ) = H + (N0 - h0) := by omega
          simp only [h1]
          rw [Int.natCast_emod, Int.emod_emod, ha, Nat.cast_add, Nat.cast_sub hh0'.le]
          have : (H : ℤ) + ((N0 : ℤ) - (h0 : ℤ)) = ((H : ℤ) - (h0 : ℤ)) + (N0 : ℤ) * 1 := by ring
          rw [this, Int.add_mul_emod_self_left]
        have hc : (H + N0 - h1 : ℕ) = H + (N0 - h1) := by omega
        rw [hc, Nat.cast_add, Nat.cast_sub h1lt.le]
        have hd : (H : ℤ) + ((N0 : ℤ) - (h1 : ℤ)) = ((H : ℤ) - (h1 : ℤ)) + (N0 : ℤ) * 1 := by ring
        rw [hd, Int.add_mul_emod_self_left, Int.sub_emod, h1Z, ← Int.sub_emod]
        have : (H : ℤ) - ((H : ℤ) - (h0 : ℤ)) = (h0 : ℤ) := by ring
        rw [this]
      have hnat : (H + N0 - h1) % N0 = h0 % N0 := by exact_mod_cast hZ
      rwa [Nat.mod_eq_of_lt hh0'] at hnat
    · intro _ _; rfl
  have hp1 := parseval_norm_sq N0 hN0 G1 hG1
  have hp0 := parseval_norm_sq N0 hN0 G0 hG0
  have hsq : (∑ h1 ∈ range N0, ‖coef N0 G1 h1 * coef N0 G0 ((H + N0 - h1) % N0)‖) ^ 2 ≤ 1 := by
    simp_rw [norm_mul]
    calc (∑ h1 ∈ range N0, ‖coef N0 G1 h1‖ * ‖coef N0 G0 ((H + N0 - h1) % N0)‖) ^ 2
        ≤ (∑ h1 ∈ range N0, ‖coef N0 G1 h1‖ ^ 2) *
          (∑ h1 ∈ range N0, ‖coef N0 G0 ((H + N0 - h1) % N0)‖ ^ 2) := hCS
      _ ≤ 1 * 1 := by rw [hbij]; exact mul_le_mul hp1 hp0 (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  nlinarith [sum_nonneg (s := range N0) (f := fun h1 => ‖coef N0 G1 h1 * coef N0 G0 ((H + N0 - h1) % N0)‖) fun _ _ => norm_nonneg _]

/-- `∑_{m ∈ Icc 1 B} 2^{v_2(m)} ≤ B * (Nat.log 2 B + 1)`. -/
theorem sum_two_pow_v2_Icc_le (B : ℕ) :
    ∑ m ∈ Icc 1 B, (2 : ℝ) ^ (m.factorization 2) ≤ (B : ℝ) * ((Nat.log 2 B + 1 : ℕ) : ℝ) := by
  by_cases hB0 : B = 0
  · subst hB0; simp
  have hmaps : ∀ m ∈ Icc 1 B, m.factorization 2 ∈ range (Nat.log 2 B + 1) := by
    intro m hm
    rw [mem_range]
    have hm1 : 1 ≤ m := (mem_Icc.1 hm).1
    have hmB : m ≤ B := (mem_Icc.1 hm).2
    have hpow : 2 ^ (m.factorization 2) ≤ B := (Nat.ordProj_le 2 (by omega)).trans hmB
    have hlt : 2 ^ (m.factorization 2) < 2 ^ (Nat.log 2 B + 1) :=
      lt_of_le_of_lt hpow (Nat.lt_pow_succ_log_self (by norm_num) B)
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 hlt
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc ∑ t ∈ range (Nat.log 2 B + 1), ∑ m ∈ (Icc 1 B).filter (fun m => m.factorization 2 = t),
          (2 : ℝ) ^ (m.factorization 2)
      ≤ ∑ _t ∈ range (Nat.log 2 B + 1), (B : ℝ) := by
        apply sum_le_sum; intro t _
        have hconst : ∑ m ∈ (Icc 1 B).filter (fun m => m.factorization 2 = t), (2 : ℝ) ^ (m.factorization 2) =
            (((Icc 1 B).filter (fun m => m.factorization 2 = t)).card : ℝ) * (2 : ℝ) ^ t := by
          rw [sum_congr rfl (fun m hm => by rw [(mem_filter.1 hm).2]), sum_const, nsmul_eq_mul]
        rw [hconst]
        -- Every `m` in the fiber is a multiple of `2^t` in `[1, B]`, so at most `B / 2^t` of them!
        have hcard : ((Icc 1 B).filter (fun m => m.factorization 2 = t)).card ≤ B / 2 ^ t := by
          have hinj : Set.InjOn (fun m => m / 2 ^ t)
              (((Icc 1 B).filter (fun m => m.factorization 2 = t)) : Set ℕ) := by
            intro m1 hm1 m2 hm2 heq
            simp only [mem_coe, mem_filter] at hm1 hm2
            have hd1 : 2 ^ t ∣ m1 := hm1.2 ▸ Nat.ordProj_dvd m1 2
            have hd2 : 2 ^ t ∣ m2 := hm2.2 ▸ Nat.ordProj_dvd m2 2
            dsimp only at heq
            rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
          calc ((Icc 1 B).filter (fun m => m.factorization 2 = t)).card
              = (((Icc 1 B).filter (fun m => m.factorization 2 = t)).image (fun m => m / 2 ^ t)).card :=
                (card_image_of_injOn hinj).symm
            _ ≤ (Icc 1 (B / 2 ^ t)).card := card_le_card (by
                intro q hq; obtain ⟨m, hm, rfl⟩ := mem_image.1 hq
                simp only [mem_filter, mem_Icc] at hm ⊢
                have hd : 2 ^ t ∣ m := hm.2 ▸ Nat.ordProj_dvd m 2
                have hm_ge : 2 ^ t ≤ m := Nat.le_of_dvd (by omega) hd
                exact ⟨Nat.div_pos hm_ge (by positivity), Nat.div_le_div_right hm.1.2⟩)
            _ = B / 2 ^ t := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel _ 1
        have hmul : (B / 2 ^ t) * 2 ^ t ≤ B := Nat.div_mul_le_self B (2 ^ t)
        calc (((Icc 1 B).filter (fun m => m.factorization 2 = t)).card : ℝ) * (2 : ℝ) ^ t
            ≤ ((B / 2 ^ t : ℕ) : ℝ) * (2 : ℝ) ^ t := by gcongr
          _ ≤ (B : ℝ) := by exact_mod_cast hmul
    _ = (B : ℝ) * ((Nat.log 2 B + 1 : ℕ) : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem sum_two_pow_v2_IccZ_le (B : ℕ) :
    ∑ H ∈ (Icc (-(B : ℤ)) (B : ℤ)).filter (· ≠ 0), (2 : ℝ) ^ (H.natAbs.factorization 2) ≤
      2 * (B : ℝ) * ((Nat.log 2 B + 1 : ℕ) : ℝ) := by
  have hsplit : (Icc (-(B : ℤ)) (B : ℤ)).filter (· ≠ 0) =
      Icc (1 : ℤ) (B : ℤ) ∪ Icc (-(B : ℤ)) (-1) := by
    ext H; simp only [mem_filter, mem_Icc, mem_union]; omega
  have hdj : Disjoint (Icc (1 : ℤ) (B : ℤ)) (Icc (-(B : ℤ)) (-1)) := by
    rw [disjoint_left]; intro H h1 h2; simp only [mem_Icc] at h1 h2; omega
  rw [hsplit, sum_union hdj]
  have hpos : ∑ H ∈ Icc (1 : ℤ) (B : ℤ), (2 : ℝ) ^ (H.natAbs.factorization 2) =
      ∑ m ∈ Icc 1 B, (2 : ℝ) ^ (m.factorization 2) := by
    refine sum_bij (fun H _ => H.natAbs) ?_ ?_ ?_ ?_
    · intro H hH; simp only [mem_Icc] at hH ⊢; omega
    · intro H1 h1 H2 h2 heq; simp only [mem_Icc] at h1 h2; omega
    · intro m hm; simp only [mem_Icc] at hm; exact ⟨(m : ℤ), mem_Icc.2 ⟨by omega, by omega⟩, by simp⟩
    · intro _ _; rfl
  have hneg : ∑ H ∈ Icc (-(B : ℤ)) (-1), (2 : ℝ) ^ (H.natAbs.factorization 2) =
      ∑ m ∈ Icc 1 B, (2 : ℝ) ^ (m.factorization 2) := by
    refine sum_bij (fun H _ => H.natAbs) ?_ ?_ ?_ ?_
    · intro H hH; simp only [mem_Icc] at hH ⊢; omega
    · intro H1 h1 H2 h2 heq; simp only [mem_Icc] at h1 h2; omega
    · intro m hm; simp only [mem_Icc] at hm; exact ⟨-(m : ℤ), mem_Icc.2 ⟨by omega, by omega⟩, by simp⟩
    · intro _ _; rfl
  rw [hpos, hneg]
  linarith [sum_two_pow_v2_Icc_le B]

/-! ## Part 2: Exact uniform-digit averaging for `k₀` and `m` -/

/-- Exact uniformity of `k₀ ↦ (2^μ1 * s * k₀) / 2^j0' % 2^ρ` over `k₀ ∈ range (2^K)`:
when `s = 2^v * s_odd`, `μ1 + v ≤ j0'`, and `j0' + ρ ≤ μ1 + K`. -/
theorem sum_digits_uniform_k0 (μ1 j0' ρ K s : ℕ) (f : ℕ → ℝ)
    (hs : 1 ≤ s) (hv : μ1 + s.factorization 2 ≤ j0') (hK : j0' + ρ ≤ μ1 + K) :
    ∑ k0 ∈ range (2 ^ K), f (2 ^ μ1 * s * k0 / 2 ^ j0' % 2 ^ ρ) =
      (2 : ℝ) ^ (K - ρ) * ∑ x ∈ range (2 ^ ρ), f x := by
  set v := s.factorization 2
  set s_odd := s / 2 ^ v
  have hs_eq : s = 2 ^ v * s_odd := (Nat.mul_div_cancel' (Nat.ordProj_dvd s 2)).symm
  have hs_odd : Odd s_odd := by
    rw [Nat.odd_iff]
    by_contra h
    have h2 : 2 ∣ s_odd := by omega
    obtain ⟨q, hq⟩ := h2
    have hdvd : 2 ^ (v + 1) ∣ s := ⟨q, by rw [hs_eq, hq, pow_succ]; ring⟩
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : s ≠ 0)).1 hdvd
    omega
  set d := j0' - (μ1 + v)
  -- `2^μ1 * s * k0 / 2^j0' = s_odd * k0 / 2^d`
  have hdiv_eq : ∀ k0, 2 ^ μ1 * s * k0 / 2 ^ j0' = s_odd * k0 / 2 ^ d := by
    intro k0
    have h1 : 2 ^ μ1 * s * k0 = 2 ^ (μ1 + v) * (s_odd * k0) := by
      rw [hs_eq, pow_add]; ring
    have h2 : 2 ^ j0' = 2 ^ (μ1 + v) * 2 ^ d := by
      rw [← pow_add]; congr 1; omega
    rw [h1, h2, Nat.mul_div_mul_left _ _ (by positivity)]
  simp_rw [hdiv_eq]
  -- Biject `k0 ∈ range (2^K)` via `k0 ↦ (s_odd * k0) % 2^K` (since `Odd s_odd`)
  have hcop : Nat.Coprime s_odd (2 ^ K) := Nat.Coprime.pow_right K (Nat.coprime_two_right.2 hs_odd)
  have hmod_inv : ∀ k0, s_odd * k0 / 2 ^ d % 2 ^ ρ = (s_odd * k0 % 2 ^ K) / 2 ^ d % 2 ^ ρ := by
    intro k0
    have hdρ : d + ρ ≤ K := by omega
    have hpow : 2 ^ K = 2 ^ d * 2 ^ ρ * 2 ^ (K - (d + ρ)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hdiv := Nat.div_add_mod (s_odd * k0) (2 ^ K)
    have hrew : s_odd * k0 = s_odd * k0 % 2 ^ K + 2 ^ d * (2 ^ ρ * (2 ^ (K - (d + ρ)) * (s_odd * k0 / 2 ^ K))) := by
      calc s_odd * k0 = s_odd * k0 % 2 ^ K + 2 ^ K * (s_odd * k0 / 2 ^ K) := by omega
        _ = s_odd * k0 % 2 ^ K + (2 ^ d * 2 ^ ρ * 2 ^ (K - (d + ρ))) * (s_odd * k0 / 2 ^ K) := by rw [hpow]
        _ = _ := by ring
    conv_lhs => rw [hrew]
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  simp_rw [hmod_inv]
  have hbi : ∑ k0 ∈ range (2 ^ K), f ((s_odd * k0 % 2 ^ K) / 2 ^ d % 2 ^ ρ) =
      ∑ Y ∈ range (2 ^ K), f (Y / 2 ^ d % 2 ^ ρ) := by
    haveI : NeZero (2 ^ K) := ⟨by positivity⟩
    refine sum_bij (fun k0 _ => s_odd * k0 % 2 ^ K) ?_ ?_ ?_ ?_
    · intro k0 _; exact mem_range.2 (Nat.mod_lt _ (by positivity))
    · intro a ha b hb heq
      have hzm : ((s_odd * a : ℕ) : ZMod (2 ^ K)) = ((s_odd * b : ℕ) : ZMod (2 ^ K)) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).2 heq
      have hab : (a : ZMod (2 ^ K)) = (b : ZMod (2 ^ K)) := by
        push_cast at hzm
        have h3 := congrArg (fun z => (s_odd : ZMod (2 ^ K))⁻¹ * z) hzm
        simp only [← mul_assoc, mul_comm ((s_odd : ZMod (2 ^ K))⁻¹) (s_odd : ZMod (2 ^ K)),
          ZMod.coe_mul_inv_eq_one s_odd hcop, one_mul] at h3
        exact h3
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hab
      rw [Nat.mod_eq_of_lt (mem_range.1 ha), Nat.mod_eq_of_lt (mem_range.1 hb)] at hmod; exact hmod
    · intro Y hY
      set sinv := ((s_odd : ZMod (2 ^ K))⁻¹).val
      set k0 := sinv * Y % 2 ^ K
      refine ⟨k0, mem_range.2 (Nat.mod_lt _ (by positivity)), ?_⟩
      have hzm : ((s_odd * k0 : ℕ) : ZMod (2 ^ K)) = (Y : ZMod (2 ^ K)) := by
        simp only [k0, sinv, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_zmod_val, ← mul_assoc]
        rw [ZMod.coe_mul_inv_eq_one s_odd hcop, one_mul]
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hzm
      rwa [Nat.mod_eq_of_lt (mem_range.1 hY)] at this
    · intro _ _; rfl
  rw [hbi]
  -- Split `Y ∈ range (2^K)` as `(Y / 2^(d + ρ), Y / 2^d % 2^ρ, Y % 2^d)`
  set P := 2 ^ d
  set Q := 2 ^ (K - (d + ρ))
  have hpow : 2 ^ K = P * (2 ^ ρ * Q) := by
    simp only [P, Q, ← pow_add]; congr 1; omega
  have hsplit : ∑ Y ∈ range (2 ^ K), f (Y / P % 2 ^ ρ) =
      (∑ _yh ∈ range Q, (1 : ℝ)) * (∑ x ∈ range (2 ^ ρ), f x) * (∑ _yl ∈ range P, (1 : ℝ)) := by
    rw [sum_mul_sum, ← sum_product', sum_mul_sum, ← sum_product']
    refine sum_bij (fun Y _ => ((Y / (P * 2 ^ ρ), Y / P % 2 ^ ρ), Y % P)) ?_ ?_ ?_ ?_
    · intro Y hY
      have hYlt : Y < P * 2 ^ ρ * Q := by rw [mul_assoc, ← hpow]; exact mem_range.1 hY
      refine mem_product.2 ⟨mem_product.2 ⟨mem_range.2 ?_, mem_range.2 (Nat.mod_lt _ (by positivity))⟩,
        mem_range.2 (Nat.mod_lt _ (by positivity))⟩
      exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by linarith)
    · intro Y1 _ Y2 _ heq
      have h1 : Y1 / (P * 2 ^ ρ) = Y2 / (P * 2 ^ ρ) := congrArg (fun p => p.1.1) heq
      have h2 : Y1 / P % 2 ^ ρ = Y2 / P % 2 ^ ρ := congrArg (fun p => p.1.2) heq
      have h3 : Y1 % P = Y2 % P := congrArg Prod.snd heq
      have hdiv : ∀ Y, Y = Y % P + P * (Y / P % 2 ^ ρ) + P * 2 ^ ρ * (Y / (P * 2 ^ ρ)) := by
        intro Y; have ha := Nat.div_add_mod Y P; have hb := Nat.div_add_mod (Y / P) (2 ^ ρ)
        rw [Nat.div_div_eq_div_mul] at hb; nlinarith
      rw [hdiv Y1, hdiv Y2, h1, h2, h3]
    · rintro ⟨⟨yh, x⟩, yl⟩ hmem
      simp only [mem_product, mem_range] at hmem
      obtain ⟨⟨hyh, hx⟩, hyl⟩ := hmem
      set Y := yl + P * x + P * 2 ^ ρ * yh
      have hYlt : Y < 2 ^ K := by
        rw [hpow]; have h1 : yl + P * x < P * 2 ^ ρ := by nlinarith
        have h2 : Y = (yl + P * x) + P * 2 ^ ρ * yh := rfl
        nlinarith
      refine ⟨Y, mem_range.2 hYlt, ?_⟩
      have hmodP : Y % P = yl := by
        have : Y = yl + P * (x + 2 ^ ρ * yh) := by simp only [Y]; ring
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hyl]
      have hdivP : Y / P = x + 2 ^ ρ * yh := by
        have : Y = yl + P * (x + 2 ^ ρ * yh) := by simp only [Y]; ring
        rw [this, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hyl, zero_add]
      have hx' : Y / P % 2 ^ ρ = x := by rw [hdivP, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have hyh' : Y / (P * 2 ^ ρ) = yh := by
        rw [← Nat.div_div_eq_div_mul, hdivP, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add]
      ext <;> simp [hmodP, hx', hyh']
    · intro Y _; simp
  rw [hsplit]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  have hPQ : (Q : ℝ) * (P : ℝ) = (2 : ℝ) ^ (K - ρ) := by
    simp only [P, Q, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]; congr 1; omega
  calc (Q : ℝ) * (∑ x ∈ range (2 ^ ρ), f x) * (P : ℝ)
      = ((Q : ℝ) * (P : ℝ)) * ∑ x ∈ range (2 ^ ρ), f x := by ring
    _ = _ := by rw [hPQ]

/-- Exact uniformity of `m ↦ (m * r) / 2^j0' % 2^ρ'` over `m ∈ Ioc (2^(μ-1)) (2 * 2^(μ-1))`:
when `r ≥ 1`, `r.factorization 2 ≤ j0'`, and `j0' + ρ' ≤ μ - 1`. -/
theorem sum_digits_uniform_m (μ j0' ρ' r : ℕ) (f : ℕ → ℝ)
    (hr : 1 ≤ r) (hv : r.factorization 2 ≤ j0') (hμ : j0' + ρ' ≤ μ - 1) :
    ∑ m ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), f (m * r / 2 ^ j0' % 2 ^ ρ') =
      (2 : ℝ) ^ (μ - 1 - ρ') * ∑ x ∈ range (2 ^ ρ'), f x := by
  set M := 2 ^ (μ - 1)
  have hmod_inv : ∀ m, m * r / 2 ^ j0' % 2 ^ ρ' = (m % M) * r / 2 ^ j0' % 2 ^ ρ' := by
    intro m
    have hpow : M = 2 ^ j0' * 2 ^ ρ' * 2 ^ (μ - 1 - (j0' + ρ')) := by
      simp only [M, ← pow_add]; congr 1; omega
    have hdiv := Nat.div_add_mod m M
    have hrew : m * r = (m % M) * r + 2 ^ j0' * (2 ^ ρ' * (2 ^ (μ - 1 - (j0' + ρ')) * ((m / M) * r))) := by
      calc m * r = (m % M + M * (m / M)) * r := by rw [show m % M + M * (m / M) = m by omega]
        _ = (m % M) * r + (2 ^ j0' * 2 ^ ρ' * 2 ^ (μ - 1 - (j0' + ρ'))) * (m / M) * r := by rw [hpow]; ring
        _ = _ := by ring
    conv_lhs => rw [hrew]
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  rw [sum_congr rfl fun m _ => by rw [hmod_inv m]]
  have hbi : ∑ m ∈ Ioc M (2 * M), f ((m % M) * r / 2 ^ j0' % 2 ^ ρ') =
      ∑ k ∈ range M, f (2 ^ 0 * r * k / 2 ^ j0' % 2 ^ ρ') := by
    refine sum_bij (fun m _ => m % M) ?_ ?_ ?_ ?_
    · intro m _; exact mem_range.2 (Nat.mod_lt _ (by positivity))
    · intro m1 hm1 m2 hm2 heq
      simp only [mem_Ioc] at hm1 hm2
      have h1 : m1 = if m1 = 2 * M then 2 * M else M + m1 % M := by
        split_ifs with h
        · exact h
        · have hq : m1 / M = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
          have := Nat.div_add_mod m1 M; rw [hq] at this; omega
      have h2 : m2 = if m2 = 2 * M then 2 * M else M + m2 % M := by
        split_ifs with h
        · exact h
        · have hq : m2 / M = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
          have := Nat.div_add_mod m2 M; rw [hq] at this; omega
      have hne1 : m1 = 2 * M ↔ m1 % M = 0 := by
        constructor
        · intro h; rw [h, Nat.mul_mod_left]
        · intro h
          have hd : M ∣ m1 := Nat.dvd_of_mod_eq_zero h
          obtain ⟨q, hq⟩ := hd
          have hq1 : 1 < q := by nlinarith
          have hq2 : q ≤ 2 := by nlinarith
          have : q = 2 := by omega
          rw [hq, this, mul_comm]
      have hne2 : m2 = 2 * M ↔ m2 % M = 0 := by
        constructor
        · intro h; rw [h, Nat.mul_mod_left]
        · intro h
          have hd : M ∣ m2 := Nat.dvd_of_mod_eq_zero h
          obtain ⟨q, hq⟩ := hd
          have hq1 : 1 < q := by nlinarith
          have hq2 : q ≤ 2 := by nlinarith
          have : q = 2 := by omega
          rw [hq, this, mul_comm]
      by_cases hz : m1 % M = 0
      · rw [hne1.2 hz, hne2.2 (heq ▸ hz)]
      · rw [h1, h2, if_neg (fun h => hz (hne1.1 h)), if_neg (fun h => hz (heq.trans (hne2.1 h))), heq]
    · intro k hk
      have hklt : k < M := mem_range.1 hk
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨2 * M, mem_Ioc.2 ⟨by have : 1 ≤ M := Nat.one_le_two_pow; omega, le_rfl⟩, Nat.mul_mod_left 2 M⟩
      · exact ⟨M + k, mem_Ioc.2 ⟨by omega, by omega⟩, by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hklt]⟩
    · intro m _; rw [pow_zero, one_mul, mul_comm]
  rw [hbi]
  exact sum_digits_uniform_k0 0 j0' ρ' (μ - 1) r f hr (by simpa using hv) (by simpa using hμ)

/-! ## Part 3: Unified diagonal `DII` bound (Subcases 2a and 2b) -/

set_option maxHeartbeats 1600000 in
/-- **Unified Stage 3 diagonal `DII` bound** covering BOTH Subcase 2a (`μ ≤ j0'`) and
Subcase 2b (`j1' ≤ μ`), with unified parameters:
- `μ1 := min μ j0' - 2 * ρ`
- `σ2 := max μ j0'`
- `d := 2 ^ (σ2 - μ)`
- `μ2 := σ2 + 2 * ρ + 2`
- `Q0 := 2 ^ (μ2 - μ1)`

Gives `∑_{m ∈ Ioc M (2M)} ∑_{r ∈ Ico 1 R} ∑_{k0 < Q0} ‖DII (1/2) μ2 n (m*d*r) (2^μ1*s*k0) (2^μ1*s*d*r)‖ ≤ 2 * M * R * Q0 * ((1 - 2^{-35})^{Bs.card - 1} + 2^{-ρ/2})`. -/
theorem sum_DII_midband_le (n μ j0' j1' ρ s : ℕ) (Bs : Finset ℕ)
    (hρ : 24 ≤ ρ) (hμ_ge : 2 * ρ + 2 ≤ μ) (hj0_ge : 2 * ρ + 2 ≤ j0')
    (hj_sub : j0' ≤ j1') (hj_len : j1' - j0' ≤ ρ)
    (hcase : μ ≤ j0' ∨ j1' ≤ μ)
    (hs1 : 1 ≤ s) (hs2 : s < 2 ^ (ρ / 2))
    (hBs_lo : ∀ lo ∈ Bs, j0' ≤ lo) (hBs_hi : ∀ lo ∈ Bs, lo + 12 ≤ j1')
    (hBs_gap : ∀ lo ∈ Bs, ∀ lo' ∈ Bs, lo < lo' → lo + 12 ≤ lo')
    (hBs_tr : ∀ lo ∈ Bs, bit n (lo + 7) ≠ bit n (lo + 8)) :
    let M := 2 ^ (μ - 1)
    let R := 2 ^ ρ
    let μ1 := min μ j0' - 2 * ρ
    let σ2 := max μ j0'
    let d := 2 ^ (σ2 - μ)
    let μ2 := σ2 + 2 * ρ + 2
    let Q0 := 2 ^ (μ2 - μ1)
    ∑ m ∈ Ioc M (2 * M), ∑ r ∈ Ico 1 R, ∑ k0 ∈ range Q0,
        ‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ ≤
      2 * (M : ℝ) * (R : ℝ) * (Q0 : ℝ) *
        ((1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) + (2 : ℝ) ^ (-(ρ : ℝ) / 2)) := by
  intro M R μ1 σ2 d μ2 Q0
  classical
  have hDII_eq : ∀ h1 h2 e1 : ℕ,
      DII (1 / 2) μ2 n h1 h2 e1 =
        ((1 / (2 ^ μ2 : ℝ)) : ℂ) * ∑ Y ∈ range (2 ^ μ2),
          Vl n μ2 (Y + h1 + h2 + e1) * Vl n μ2 (Y + h1) * Vl n μ2 (Y + h2) * Vl n μ2 Y := by
    intro h1 h2 e1
    have h0 := avg_Vl_typeII_eq_DII n μ2 h1 h2 e1 (by omega)
    have hsum : ∑ Y ∈ range (2 ^ μ2),
          Vl n μ2 (Y + h1 + h2 + e1) * Vl n μ2 (Y + h1) * Vl n μ2 (Y + h2) * Vl n μ2 Y =
        ∑ Y ∈ range (2 ^ μ2),
          Vl n μ2 (Y + (h1 + h2 + e1)) * Vl n μ2 (Y + h1) * Vl n μ2 (Y + h2) * Vl n μ2 Y := by
      apply sum_congr rfl; intro Y _; rw [show Y + h1 + h2 + e1 = Y + (h1 + h2 + e1) by omega]
    rw [hsum, ← h0]; push_cast; rfl
  have he1_lt : ∀ r ∈ Ico 1 R, 2 ^ μ1 * s * d * r < 2 ^ j0' := by
    intro r hr
    have hrlt : r < 2 ^ ρ := (mem_Ico.1 hr).2
    have h1 : 2 ^ μ1 * s * d * r < 2 ^ μ1 * 2 ^ (ρ / 2) * d * 2 ^ ρ := by
      have ha : 2 ^ μ1 * s < 2 ^ μ1 * 2 ^ (ρ / 2) := Nat.mul_lt_mul_of_pos_left hs2 (by positivity)
      have hb : 2 ^ μ1 * s * d < 2 ^ μ1 * 2 ^ (ρ / 2) * d := Nat.mul_lt_mul_of_pos_right ha (by positivity)
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hrlt (by positivity))
        (Nat.mul_le_mul_right _ hb.le)
    refine h1.trans_le ?_
    simp only [d, μ1, σ2]
    rw [← pow_add, ← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by norm_num)
    rcases hcase with h2a | h2b
    · rw [min_eq_left h2a, max_eq_right h2a]; omega
    · have hj0μ : j0' ≤ μ := le_trans hj_sub h2b
      rw [min_eq_right hj0μ, max_eq_left hj0μ]; omega
  have hvs_lt : s.factorization 2 < ρ / 2 := by
    have h1 : 2 ^ s.factorization 2 ≤ s := Nat.ordProj_le 2 (by omega)
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt h1 hs2)
  set c : ℝ := 2 ^ (-11 : ℤ)
  have hc35 : 1 - c / 4096 ^ 2 = 1 - (2 : ℝ) ^ (-35 : ℤ) := by
    simp only [c, zpow_neg]; norm_num
  -- Split into Subcase 2a (`μ ≤ j0'`) and Subcase 2b (`j1' ≤ μ`)
  rcases hcase with h2a | h2b
  · -- Subcase 2a: `μ ≤ j0'`, `d = 2^(j0' - μ)`, `μ1 = μ - 2ρ`, `μ2 = j0' + 2ρ + 2`
    set Bs0 := Bs.image (fun lo => lo - j0')
    have hBs0_card : Bs0.card = Bs.card := by
      apply card_image_of_injOn; intro a ha b hb hab; dsimp only at hab
      have := hBs_lo a ha; have := hBs_lo b hb; omega
    have hBs0_hi : ∀ b ∈ Bs0, b + 12 ≤ ρ := by
      intro b hb; obtain ⟨lo, hlo, rfl⟩ := mem_image.1 hb
      have := hBs_lo lo hlo; have := hBs_hi lo hlo; omega
    have hBs0_gap : ∀ b ∈ Bs0, ∀ b' ∈ Bs0, b < b' → b + 12 ≤ b' := by
      intro b hb b' hb' hlt
      obtain ⟨lo, hlo, rfl⟩ := mem_image.1 hb; obtain ⟨lo', hlo', rfl⟩ := mem_image.1 hb'
      have := hBs_lo lo hlo; have := hBs_lo lo' hlo'; have := hBs_gap lo hlo lo' hlo' (by omega); omega
    set P : ℕ → ℕ → ℝ := fun x1 x2 =>
      ∏ b ∈ Bs0, (1 - c * if x1 / 2 ^ b % 4096 = 16 ∧ x2 / 2 ^ b % 4096 = 16 then 1 else 0)
    have hP0 : ∀ x1 x2, 0 ≤ P x1 x2 := fun x1 x2 =>
      prod_nonneg fun _ _ => by split_ifs <;> norm_num [c, zpow_neg]
    have hper_m : ∀ m ∈ Ioc M (2 * M),
        ∑ r ∈ Ico 1 R, ∑ k0 ∈ range Q0,
            ‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ ≤
          2 * (R : ℝ) * (Q0 : ℝ) * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ Bs.card := by
      intro m hm
      simp only [mem_Ioc] at hm
      have hm1 : 2 ^ μ < 2 * m := by
        have : 2 * M = 2 ^ μ := by simp only [M]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
        omega
      have hm2 : m ≤ 2 ^ μ := by
        have : 2 * M = 2 ^ μ := by simp only [M]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
        omega
      set τ : ℕ → ℕ := fun r => m * r / 2 ^ μ
      have hpt : ∀ r ∈ Ico 1 R, ∀ k0 ∈ range Q0,
          ‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ ≤
            P (τ r) (2 ^ μ1 * s * k0 / 2 ^ j0' % 2 ^ ρ) := by
        intro r hr k0 _
        rw [hDII_eq]
        set h1 := m * d * r
        set h2 := 2 ^ μ1 * s * k0
        set e1 := 2 ^ μ1 * s * d * r
        set Bs_hit := Bs.filter (fun lo => h1 / 2 ^ lo % 4096 = 16 ∧ h2 / 2 ^ lo % 4096 = 16)
        have hvb := Vl_avg_bound_two μ2 n h1 h2 e1 Bs_hit (by omega)
          (fun lo hlo => by have := hBs_hi lo (mem_filter.1 hlo).1; simp only [μ2, σ2]; rw [max_eq_right h2a]; omega)
          (fun lo hlo lo' hlo' hlt => hBs_gap lo (mem_filter.1 hlo).1 lo' (mem_filter.1 hlo').1 hlt)
          (fun lo hlo => hBs_tr lo (mem_filter.1 hlo).1)
          (fun lo hlo => (mem_filter.1 hlo).2.1)
          (fun lo hlo => (mem_filter.1 hlo).2.2)
          (fun lo hlo => lt_of_lt_of_le (he1_lt r hr) (Nat.pow_le_pow_right (by norm_num) (hBs_lo lo (mem_filter.1 hlo).1)))
        refine hvb.trans (le_of_eq ?_)
        have hprod_eq : (1 - c) ^ Bs_hit.card =
            ∏ lo ∈ Bs, (1 - c * if h1 / 2 ^ lo % 4096 = 16 ∧ h2 / 2 ^ lo % 4096 = 16 then 1 else 0) := by
          rw [← prod_const, prod_filter]
          apply prod_congr rfl; intro lo _; split_ifs <;> ring
        rw [hprod_eq]
        simp only [P, Bs0]
        rw [Finset.prod_image (fun a ha b hb hab => by have := hBs_lo a ha; have := hBs_lo b hb; omega)]
        apply prod_congr rfl; intro lo hlo
        have hlo1 := hBs_lo lo hlo; have hlo2 := hBs_hi lo hlo
        have hd1 : h1 / 2 ^ lo % 4096 = τ r / 2 ^ (lo - j0') % 4096 := by
          have hdiv : h1 / 2 ^ j0' = τ r := by
            simp only [h1, d, σ2, τ]; rw [max_eq_right h2a]
            have hpow : 2 ^ j0' = 2 ^ (j0' - μ) * 2 ^ μ := by rw [← pow_add]; congr 1; omega
            rw [hpow, show m * 2 ^ (j0' - μ) * r = 2 ^ (j0' - μ) * (m * r) by ring,
              Nat.mul_div_mul_left _ _ (by positivity)]
          rw [← hdiv, Nat.div_div_eq_div_mul, ← pow_add, show j0' + (lo - j0') = lo by omega]
        have hd2 : h2 / 2 ^ lo % 4096 = (h2 / 2 ^ j0' % 2 ^ ρ) / 2 ^ (lo - j0') % 4096 := by
          have hpow : 2 ^ ρ = 2 ^ (lo - j0') * 4096 * 2 ^ (ρ - (lo - j0' + 12)) := by
            rw [show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
          have hdiv := Nat.div_add_mod (h2 / 2 ^ j0') (2 ^ ρ)
          have hrew : h2 / 2 ^ j0' = h2 / 2 ^ j0' % 2 ^ ρ +
              2 ^ (lo - j0') * (4096 * (2 ^ (ρ - (lo - j0' + 12)) * (h2 / 2 ^ j0' / 2 ^ ρ))) := by
            calc h2 / 2 ^ j0' = h2 / 2 ^ j0' % 2 ^ ρ + 2 ^ ρ * (h2 / 2 ^ j0' / 2 ^ ρ) := by omega
              _ = h2 / 2 ^ j0' % 2 ^ ρ + (2 ^ (lo - j0') * 4096 * 2 ^ (ρ - (lo - j0' + 12))) * (h2 / 2 ^ j0' / 2 ^ ρ) := by rw [hpow]
              _ = _ := by ring
          have hl : h2 / 2 ^ lo = (h2 / 2 ^ j0') / 2 ^ (lo - j0') := by
            rw [Nat.div_div_eq_div_mul, ← pow_add, show j0' + (lo - j0') = lo by omega]
          rw [hl]; conv_lhs => rw [hrew]
          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
        rw [hd1, hd2]
      have hinner : ∀ r ∈ Ico 1 R,
          ∑ k0 ∈ range Q0, ‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ ≤
            (2 : ℝ) ^ (μ2 - μ1 - ρ) * ∑ x2 ∈ range (2 ^ ρ), P (τ r) x2 := by
        intro r hr
        calc _ ≤ ∑ k0 ∈ range Q0, P (τ r) (2 ^ μ1 * s * k0 / 2 ^ j0' % 2 ^ ρ) :=
              sum_le_sum fun k0 hk0 => hpt r hr k0 hk0
          _ = _ := sum_digits_uniform_k0 μ1 j0' ρ (μ2 - μ1) s (P (τ r)) hs1
              (by simp only [μ1]; rw [min_eq_left h2a]; omega)
              (by simp only [μ1, μ2, σ2]; rw [min_eq_left h2a, max_eq_right h2a]; omega)
      -- 2-to-1 Beatty average over `r ∈ Ico 1 R`
      set g : ℕ → ℝ := fun x1 => ∑ x2 ∈ range (2 ^ ρ), P x1 x2
      have hR2 : 2 ≤ R := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ ρ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hV : (Ico 1 R).Nonempty := ⟨1, by simp; omega⟩
      have hVpos : (0 : ℝ) < ((R - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ R - 1 by omega)
      have hτ_lt : ∀ v ∈ Ico 1 R, τ v ∈ range (2 ^ ρ) := by
        intro v hv; rw [mem_range]
        exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (lt_of_le_of_lt (Nat.mul_le_mul_right v hm2)
          (by rw [mul_comm (2 ^ ρ) (2 ^ μ)]; exact Nat.mul_lt_mul_of_pos_left (mem_Ico.1 hv).2 (by positivity)))
      have hτ_2to1 : ∀ x ∈ range (2 ^ ρ), ((Ico 1 R).filter (fun v => τ v = x)).card ≤ 2 := by
        intro x _; by_contra hgt; push Not at hgt
        set Sx := (Ico 1 R).filter (fun v => τ v = x)
        have hne : Sx.Nonempty := Finset.card_pos.1 (by omega)
        set v0 := Sx.min' hne; set v1 := Sx.max' hne
        have hsub : Sx ⊆ Icc v0 v1 := fun v hv => mem_Icc.2 ⟨Sx.min'_le v hv, Sx.le_max' v hv⟩
        have hgap : 2 ≤ v1 - v0 := by have := (card_le_card hsub).trans (by rw [Nat.card_Icc]); omega
        have heq0 : m * v0 / 2 ^ μ = x := (mem_filter.1 (Sx.min'_mem hne)).2
        have heq1 : m * v1 / 2 ^ μ = x := (mem_filter.1 (Sx.max'_mem hne)).2
        have hlo : x * 2 ^ μ ≤ m * v0 := by rw [← heq0, mul_comm]; exact Nat.mul_div_le _ _
        have hhi : m * v1 < (x + 1) * 2 ^ μ := by
          have := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ μ)).1 (show m * v1 / 2 ^ μ < x + 1 by omega)
          linarith
        have hdiff : 2 * m ≤ m * v1 - m * v0 := by
          have h1 := Nat.mul_le_mul_left m (show v0 + 2 ≤ v1 by omega)
          rw [mul_add] at h1; omega
        have hspan : (x + 1) * 2 ^ μ = x * 2 ^ μ + 2 ^ μ := by ring
        omega
      have h2to1 := D8Analytic.avg_two_to_one (Ico 1 R) (range (2 ^ ρ)) τ hτ_lt hτ_2to1 hV g
        (fun x _ => sum_nonneg fun _ _ => hP0 _ _)
      rw [card_range, Nat.card_Ico] at h2to1
      have hsum_g : ∑ r ∈ Ico 1 R, g (τ r) ≤ 2 * ∑ x1 ∈ range (2 ^ ρ), g x1 := by
        have := mul_le_mul_of_nonneg_right h2to1 hVpos.le
        rw [div_mul_cancel₀ _ hVpos.ne'] at this
        refine this.trans (le_of_eq ?_); have : ((2 ^ ρ : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      have havg2 := sum_prod_blocks12_two c Bs0 ρ hBs0_hi hBs0_gap
      have hQ0_eq : (2 : ℝ) ^ (μ2 - μ1 - ρ) * ((2 : ℝ) ^ ρ * (2 : ℝ) ^ ρ) = (R : ℝ) * (Q0 : ℝ) := by
        simp only [R, Q0, Nat.cast_pow, Nat.cast_ofNat]
        rw [← mul_assoc, ← pow_add]
        have h1 : μ2 - μ1 - ρ + ρ = μ2 - μ1 := by
          simp only [μ1, μ2, σ2]; rw [min_eq_left h2a, max_eq_right h2a]; omega
        rw [h1]; ring
      calc ∑ r ∈ Ico 1 R, ∑ k0 ∈ range Q0, _
          ≤ ∑ r ∈ Ico 1 R, (2 : ℝ) ^ (μ2 - μ1 - ρ) * g (τ r) := sum_le_sum hinner
        _ = (2 : ℝ) ^ (μ2 - μ1 - ρ) * ∑ r ∈ Ico 1 R, g (τ r) := (mul_sum _ _ _).symm
        _ ≤ (2 : ℝ) ^ (μ2 - μ1 - ρ) * (2 * ((2 : ℝ) ^ ρ * (2 : ℝ) ^ ρ * (1 - c / 4096 ^ 2) ^ Bs0.card)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); rw [← havg2]; exact hsum_g
        _ = 2 * ((2 : ℝ) ^ (μ2 - μ1 - ρ) * ((2 : ℝ) ^ ρ * (2 : ℝ) ^ ρ)) * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ Bs.card := by
            rw [hc35, hBs0_card]; ring
        _ = 2 * (R : ℝ) * (Q0 : ℝ) * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ Bs.card := by rw [hQ0_eq]; ring
    have hpow_le : (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ Bs.card ≤ (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) :=
      pow_le_pow_of_le_one (by rw [zpow_neg]; norm_num) (by rw [zpow_neg]; norm_num) (Nat.sub_le _ 1)
    calc ∑ m ∈ Ioc M (2 * M), ∑ r ∈ Ico 1 R, ∑ k0 ∈ range Q0, _
        ≤ ∑ _m ∈ Ioc M (2 * M), (2 * (R : ℝ) * (Q0 : ℝ) * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ Bs.card) :=
          sum_le_sum hper_m
      _ = 2 * (M : ℝ) * (R : ℝ) * (Q0 : ℝ) * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ Bs.card := by
          rw [sum_const, Nat.card_Ioc, show 2 * M - M = M by omega, nsmul_eq_mul]; ring
      _ ≤ 2 * (M : ℝ) * (R : ℝ) * (Q0 : ℝ) *
            ((1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) + (2 : ℝ) ^ (-(ρ : ℝ) / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hpow_le.trans (le_add_of_nonneg_right (by positivity))
  · -- Subcase 2b: `j1' ≤ μ`, `d = 1`, `μ1 = j0' - 2ρ`, `μ2 = μ + 2ρ + 2`
    have hj0μ : j0' ≤ μ := le_trans hj_sub h2b
    have hd_eq : d = 1 := by simp only [d, σ2]; rw [max_eq_left hj0μ, Nat.sub_self, pow_zero]
    -- Restrict `Bs` to blocks with `lo + 12 ≤ μ - 1` (losing at most 1 block when `j1' = μ`)
    set Bs' := Bs.filter (fun lo => lo + 12 ≤ μ - 1)
    have hBs'_card : Bs.card - 1 ≤ Bs'.card := by
      have hbad : (Bs.filter (fun lo => ¬ (lo + 12 ≤ μ - 1))).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [mem_filter] at ha hb
        have ha1 := hBs_hi a ha.1; have hb1 := hBs_hi b hb.1
        omega
      have hpart := Finset.card_filter_add_card_filter_not (s := Bs) (p := fun lo => lo + 12 ≤ μ - 1)
      change Bs'.card + _ = Bs.card at hpart
      omega
    -- Swap `m` and `r` sums!
    rw [sum_comm]
    -- Split `r ∈ Ico 1 R` into `r.factorization 2 < ρ / 2` (good) and `r.factorization 2 ≥ ρ / 2` (bad)
    have hsplit_r : ∑ r ∈ Ico 1 R, ∑ m ∈ Ioc M (2 * M), ∑ k0 ∈ range Q0,
          ‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ =
        (∑ r ∈ (Ico 1 R).filter (fun r => r.factorization 2 < ρ / 2),
          ∑ m ∈ Ioc M (2 * M), ∑ k0 ∈ range Q0,
            ‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖) +
        (∑ r ∈ (Ico 1 R).filter (fun r => ¬ (r.factorization 2 < ρ / 2)),
          ∑ m ∈ Ioc M (2 * M), ∑ k0 ∈ range Q0,
            ‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit_r]
    -- Bad `r` (`2^(ρ/2) ∣ r`): at most `R / 2^(ρ/2) ≤ 2 * R * 2^(-ρ/2)` such `r`
    have hbad_r : ∑ r ∈ (Ico 1 R).filter (fun r => ¬ (r.factorization 2 < ρ / 2)),
        ∑ m ∈ Ioc M (2 * M), ∑ k0 ∈ range Q0,
          ‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ ≤
        2 * (M : ℝ) * (R : ℝ) * (Q0 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
      have hcard_bad : (((Ico 1 R).filter (fun r => ¬ (r.factorization 2 < ρ / 2))).card : ℝ) ≤
          2 * (R : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
        have hnat : ((Ico 1 R).filter (fun r => ¬ (r.factorization 2 < ρ / 2))).card ≤ R / 2 ^ (ρ / 2) := by
          have hinj : Set.InjOn (fun r => r / 2 ^ (ρ / 2))
              (((Ico 1 R).filter (fun r => ¬ (r.factorization 2 < ρ / 2))) : Set ℕ) := by
            intro r1 hr1 r2 hr2 heq
            simp only [mem_coe, mem_filter, mem_Ico] at hr1 hr2
            have hd1 : 2 ^ (ρ / 2) ∣ r1 :=
              (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).2 (by omega)
            have hd2 : 2 ^ (ρ / 2) ∣ r2 :=
              (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).2 (by omega)
            dsimp only at heq
            rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
          calc ((Ico 1 R).filter (fun r => ¬ (r.factorization 2 < ρ / 2))).card
              = (((Ico 1 R).filter (fun r => ¬ (r.factorization 2 < ρ / 2))).image (fun r => r / 2 ^ (ρ / 2))).card :=
                (card_image_of_injOn hinj).symm
            _ ≤ (Icc 1 (R / 2 ^ (ρ / 2))).card := card_le_card (by
                intro q hq; obtain ⟨r, hr, rfl⟩ := mem_image.1 hq
                simp only [mem_filter, mem_Ico, mem_Icc] at hr ⊢
                have hd : 2 ^ (ρ / 2) ∣ r :=
                  (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).2 (by omega)
                exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by positivity), Nat.div_le_div_right hr.1.2.le⟩)
            _ = R / 2 ^ (ρ / 2) := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel _ 1
        have hdiv : ((R / 2 ^ (ρ / 2) : ℕ) : ℝ) ≤ (R : ℝ) / (2 : ℝ) ^ (ρ / 2) := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self R (2 ^ (ρ / 2))
        have h2half : (2 : ℝ) ^ ((ρ : ℝ) / 2 - 1) ≤ (2 : ℝ) ^ (ρ / 2) := by
          rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : ρ ≤ 2 * (ρ / 2) + 1 := by omega
          have : (ρ : ℝ) ≤ 2 * ((ρ / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
          linarith
        calc (((Ico 1 R).filter (fun r => ¬ (r.factorization 2 < ρ / 2))).card : ℝ)
            ≤ ((R / 2 ^ (ρ / 2) : ℕ) : ℝ) := by exact_mod_cast hnat
          _ ≤ (R : ℝ) / (2 : ℝ) ^ (ρ / 2) := hdiv
          _ ≤ (R : ℝ) / (2 : ℝ) ^ ((ρ : ℝ) / 2 - 1) := div_le_div_of_nonneg_left (by positivity) (by positivity) h2half
          _ = 2 * (R : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
                show -((ρ : ℝ) / 2 - 1) = 1 + -(ρ : ℝ) / 2 by ring, Real.rpow_add (by norm_num), Real.rpow_one]; ring
      have hDII1 : ∀ h1 h2 e1, ‖DII (1 / 2) μ2 n h1 h2 e1‖ ≤ 1 := by
        intro h1 h2 e1
        rw [hDII_eq, norm_mul]
        have h1' : ‖((1 / (2 ^ μ2 : ℝ)) : ℂ)‖ = 1 / (2 : ℝ) ^ μ2 := by simp
        rw [h1']
        calc (1 / (2 : ℝ) ^ μ2) * ‖∑ Y ∈ range (2 ^ μ2), _‖
            ≤ (1 / (2 : ℝ) ^ μ2) * ∑ _Y ∈ range (2 ^ μ2), (1 : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              refine (norm_sum_le _ _).trans (sum_le_sum fun _ _ => ?_)
              simp only [Vl, norm_mul, norm_neg_one_pow]; norm_num
          _ = 1 := by rw [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, one_div_mul_cancel (by positivity)]
      calc ∑ r ∈ (Ico 1 R).filter (fun r => ¬ (r.factorization 2 < ρ / 2)),
            ∑ m ∈ Ioc M (2 * M), ∑ k0 ∈ range Q0, _
          ≤ ∑ _r ∈ (Ico 1 R).filter (fun r => ¬ (r.factorization 2 < ρ / 2)),
            ∑ _m ∈ Ioc M (2 * M), ∑ _k0 ∈ range Q0, (1 : ℝ) :=
            sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => hDII1 _ _ _
        _ = (((Ico 1 R).filter (fun r => ¬ (r.factorization 2 < ρ / 2))).card : ℝ) * ((M : ℝ) * (Q0 : ℝ)) := by
            simp [Nat.card_Ioc, show 2 * M - M = M by omega, mul_assoc]
        _ ≤ (2 * (R : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2)) * ((M : ℝ) * (Q0 : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_bad (by positivity)
        _ = _ := by ring
    -- Good `r` (`r.factorization 2 < ρ / 2`): exact uniformity in BOTH `m` and `k0`!
    set ρ' := min ρ (μ - 1 - j0')
    set Bs0' := Bs'.image (fun lo => lo - j0')
    have hBs0'_card : Bs0'.card = Bs'.card := by
      apply card_image_of_injOn; intro a ha b hb hab; dsimp only at hab
      have := hBs_lo a (mem_filter.1 ha).1; have := hBs_lo b (mem_filter.1 hb).1; omega
    have hBs0'_hi : ∀ b ∈ Bs0', b + 12 ≤ ρ' := by
      intro b hb; obtain ⟨lo, hlo, rfl⟩ := mem_image.1 hb
      have h1 := hBs_lo lo (mem_filter.1 hlo).1; have h2 := hBs_hi lo (mem_filter.1 hlo).1
      have h3 := (mem_filter.1 hlo).2
      simp only [ρ']; omega
    have hBs0'_gap : ∀ b ∈ Bs0', ∀ b' ∈ Bs0', b < b' → b + 12 ≤ b' := by
      intro b hb b' hb' hlt
      obtain ⟨lo, hlo, rfl⟩ := mem_image.1 hb; obtain ⟨lo', hlo', rfl⟩ := mem_image.1 hb'
      have := hBs_lo lo (mem_filter.1 hlo).1; have := hBs_lo lo' (mem_filter.1 hlo').1
      have := hBs_gap lo (mem_filter.1 hlo).1 lo' (mem_filter.1 hlo').1 (by omega); omega
    set P' : ℕ → ℕ → ℝ := fun x1 x2 =>
      ∏ b ∈ Bs0', (1 - c * if x1 / 2 ^ b % 4096 = 16 ∧ x2 / 2 ^ b % 4096 = 16 then 1 else 0)
    have hgood_r : ∀ r ∈ (Ico 1 R).filter (fun r => r.factorization 2 < ρ / 2),
        ∑ m ∈ Ioc M (2 * M), ∑ k0 ∈ range Q0,
            ‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ ≤
          (M : ℝ) * (Q0 : ℝ) * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ Bs'.card := by
      intro r hr
      by_cases hBs'0 : Bs'.card = 0
      · rw [hBs'0, pow_zero, mul_one]
        have hDII1 : ∀ h1 h2 e1, ‖DII (1 / 2) μ2 n h1 h2 e1‖ ≤ 1 := by
          intro h1 h2 e1; rw [hDII_eq, norm_mul]
          have h1' : ‖((1 / (2 ^ μ2 : ℝ)) : ℂ)‖ = 1 / (2 : ℝ) ^ μ2 := by simp
          rw [h1']
          calc (1 / (2 : ℝ) ^ μ2) * ‖∑ Y ∈ range (2 ^ μ2), _‖
              ≤ (1 / (2 : ℝ) ^ μ2) * ∑ _Y ∈ range (2 ^ μ2), (1 : ℝ) :=
                mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun _ _ => by simp only [Vl, norm_mul, norm_neg_one_pow]; norm_num)) (by positivity)
            _ = 1 := by rw [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, one_div_mul_cancel (by positivity)]
        calc ∑ m ∈ Ioc M (2 * M), ∑ k0 ∈ range Q0, _
            ≤ ∑ _m ∈ Ioc M (2 * M), ∑ _k0 ∈ range Q0, (1 : ℝ) := sum_le_sum fun _ _ => sum_le_sum fun _ _ => hDII1 _ _ _
          _ = (M : ℝ) * (Q0 : ℝ) := by simp [Nat.card_Ioc, show 2 * M - M = M by omega]
      have hBs'_ne : Bs'.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero hBs'0)
      obtain ⟨lo_ex, hlo_ex⟩ := hBs'_ne
      have hj0_le_μ1 : j0' ≤ μ - 1 := by
        have := hBs_lo lo_ex (mem_filter.1 hlo_ex).1; have := (mem_filter.1 hlo_ex).2; omega
      have hrIco : r ∈ Ico 1 R := (mem_filter.1 hr).1
      have hr_pos : 1 ≤ r := (mem_Ico.1 hrIco).1
      have hvr : r.factorization 2 < ρ / 2 := (mem_filter.1 hr).2
      have hpt : ∀ m ∈ Ioc M (2 * M), ∀ k0 ∈ range Q0,
          ‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ ≤
            P' (m * r / 2 ^ j0' % 2 ^ ρ') (2 ^ μ1 * s * k0 / 2 ^ j0' % 2 ^ ρ') := by
        intro m _ k0 _
        rw [hDII_eq, hd_eq, mul_one]
        set h1 := m * r
        set h2 := 2 ^ μ1 * s * k0
        set e1 := 2 ^ μ1 * s * 1 * r
        set Bs_hit := Bs'.filter (fun lo => h1 / 2 ^ lo % 4096 = 16 ∧ h2 / 2 ^ lo % 4096 = 16)
        have hvb := Vl_avg_bound_two μ2 n h1 h2 e1 Bs_hit (by omega)
          (fun lo hlo => by have := (mem_filter.1 (mem_filter.1 hlo).1).2; simp only [μ2, σ2]; rw [max_eq_left hj0μ]; omega)
          (fun lo hlo lo' hlo' hlt => hBs_gap lo (mem_filter.1 (mem_filter.1 hlo).1).1 lo' (mem_filter.1 (mem_filter.1 hlo').1).1 hlt)
          (fun lo hlo => hBs_tr lo (mem_filter.1 (mem_filter.1 hlo).1).1)
          (fun lo hlo => (mem_filter.1 hlo).2.1)
          (fun lo hlo => (mem_filter.1 hlo).2.2)
          (fun lo hlo => by
            have he' := he1_lt r hrIco; rw [hd_eq] at he'
            exact lt_of_lt_of_le he' (Nat.pow_le_pow_right (by norm_num) (hBs_lo lo (mem_filter.1 (mem_filter.1 hlo).1).1)))
        refine hvb.trans (le_of_eq ?_)
        have hprod_eq : (1 - c) ^ Bs_hit.card =
            ∏ lo ∈ Bs', (1 - c * if h1 / 2 ^ lo % 4096 = 16 ∧ h2 / 2 ^ lo % 4096 = 16 then 1 else 0) := by
          rw [← prod_const, prod_filter]; apply prod_congr rfl; intro lo _; split_ifs <;> ring
        rw [hprod_eq]
        simp only [P', Bs0']
        rw [Finset.prod_image (fun a ha b hb hab => by
          have := hBs_lo a (mem_filter.1 ha).1; have := hBs_lo b (mem_filter.1 hb).1; omega)]
        apply prod_congr rfl; intro lo hlo
        have hlo1 := hBs_lo lo (mem_filter.1 hlo).1
        have hlo2 := hBs_hi lo (mem_filter.1 hlo).1
        have hlo3 := (mem_filter.1 hlo).2
        have hdig : ∀ z : ℕ, z / 2 ^ lo % 4096 = (z / 2 ^ j0' % 2 ^ ρ') / 2 ^ (lo - j0') % 4096 := by
          intro z
          have hpow : 2 ^ ρ' = 2 ^ (lo - j0') * 4096 * 2 ^ (ρ' - (lo - j0' + 12)) := by
            rw [show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_add, ← pow_add]; congr 1
            simp only [ρ']; omega
          have hdiv := Nat.div_add_mod (z / 2 ^ j0') (2 ^ ρ')
          have hrew : z / 2 ^ j0' = z / 2 ^ j0' % 2 ^ ρ' +
              2 ^ (lo - j0') * (4096 * (2 ^ (ρ' - (lo - j0' + 12)) * (z / 2 ^ j0' / 2 ^ ρ'))) := by
            calc z / 2 ^ j0' = z / 2 ^ j0' % 2 ^ ρ' + 2 ^ ρ' * (z / 2 ^ j0' / 2 ^ ρ') := by omega
              _ = z / 2 ^ j0' % 2 ^ ρ' + (2 ^ (lo - j0') * 4096 * 2 ^ (ρ' - (lo - j0' + 12))) * (z / 2 ^ j0' / 2 ^ ρ') := by rw [hpow]
              _ = _ := by ring
          have hl : z / 2 ^ lo = (z / 2 ^ j0') / 2 ^ (lo - j0') := by
            rw [Nat.div_div_eq_div_mul, ← pow_add, show j0' + (lo - j0') = lo by omega]
          rw [hl]; conv_lhs => rw [hrew]
          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
        rw [hdig h1, hdig h2]
      have hρ'_le : j0' + ρ' ≤ μ - 1 := by simp only [ρ']; omega
      have havg2 := sum_prod_blocks12_two c Bs0' ρ' hBs0'_hi hBs0'_gap
      have hMQ_eq : (2 : ℝ) ^ (μ - 1 - ρ') * (2 : ℝ) ^ (μ2 - μ1 - ρ') * ((2 : ℝ) ^ ρ' * (2 : ℝ) ^ ρ') =
          (M : ℝ) * (Q0 : ℝ) := by
        simp only [M, Q0, Nat.cast_pow, Nat.cast_ofNat]
        have h1 : (2 : ℝ) ^ (μ - 1 - ρ') * (2 : ℝ) ^ ρ' = (2 : ℝ) ^ (μ - 1) := by
          rw [← pow_add]; congr 1; omega
        have h2 : (2 : ℝ) ^ (μ2 - μ1 - ρ') * (2 : ℝ) ^ ρ' = (2 : ℝ) ^ (μ2 - μ1) := by
          rw [← pow_add]; congr 1; simp only [μ1, μ2, σ2, ρ']; rw [min_eq_right hj0μ, max_eq_left hj0μ]; omega
        calc _ = ((2 : ℝ) ^ (μ - 1 - ρ') * (2 : ℝ) ^ ρ') * ((2 : ℝ) ^ (μ2 - μ1 - ρ') * (2 : ℝ) ^ ρ') := by ring
          _ = _ := by rw [h1, h2]
      calc ∑ m ∈ Ioc M (2 * M), ∑ k0 ∈ range Q0, _
          ≤ ∑ m ∈ Ioc M (2 * M), ∑ k0 ∈ range Q0,
              P' (m * r / 2 ^ j0' % 2 ^ ρ') (2 ^ μ1 * s * k0 / 2 ^ j0' % 2 ^ ρ') :=
            sum_le_sum fun m hm => sum_le_sum fun k0 hk0 => hpt m hm k0 hk0
        _ = ∑ m ∈ Ioc M (2 * M), (2 : ℝ) ^ (μ2 - μ1 - ρ') *
              ∑ x2 ∈ range (2 ^ ρ'), P' (m * r / 2 ^ j0' % 2 ^ ρ') x2 := by
            apply sum_congr rfl; intro m _
            exact sum_digits_uniform_k0 μ1 j0' ρ' (μ2 - μ1) s (P' (m * r / 2 ^ j0' % 2 ^ ρ')) hs1
              (by simp only [μ1]; rw [min_eq_right hj0μ]; omega)
              (by simp only [μ1, μ2, σ2, ρ']; rw [min_eq_right hj0μ, max_eq_left hj0μ]; omega)
        _ = (2 : ℝ) ^ (μ2 - μ1 - ρ') * ∑ m ∈ Ioc M (2 * M),
              ∑ x2 ∈ range (2 ^ ρ'), P' (m * r / 2 ^ j0' % 2 ^ ρ') x2 := (mul_sum _ _ _).symm
        _ = (2 : ℝ) ^ (μ2 - μ1 - ρ') * ((2 : ℝ) ^ (μ - 1 - ρ') *
              ∑ x1 ∈ range (2 ^ ρ'), ∑ x2 ∈ range (2 ^ ρ'), P' x1 x2) := by
            congr 1
            exact sum_digits_uniform_m μ j0' ρ' r (fun x1 => ∑ x2 ∈ range (2 ^ ρ'), P' x1 x2)
              hr_pos (by omega) hρ'_le
        _ = (2 : ℝ) ^ (μ - 1 - ρ') * (2 : ℝ) ^ (μ2 - μ1 - ρ') *
              ((2 : ℝ) ^ ρ' * (2 : ℝ) ^ ρ' * (1 - c / 4096 ^ 2) ^ Bs0'.card) := by
            rw [havg2]; ring
        _ = (M : ℝ) * (Q0 : ℝ) * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ Bs'.card := by
            rw [hc35, hBs0'_card, ← mul_assoc, hMQ_eq]
    have hgood_tot : ∑ r ∈ (Ico 1 R).filter (fun r => r.factorization 2 < ρ / 2),
        ∑ m ∈ Ioc M (2 * M), ∑ k0 ∈ range Q0,
          ‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ ≤
        2 * (M : ℝ) * (R : ℝ) * (Q0 : ℝ) * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) := by
      have hcard : (((Ico 1 R).filter (fun r => r.factorization 2 < ρ / 2)).card : ℝ) ≤ (R : ℝ) := by
        have h1 : ((Ico 1 R).filter (fun r => r.factorization 2 < ρ / 2)).card ≤ (Ico 1 R).card :=
          card_le_card (filter_subset _ _)
        rw [Nat.card_Ico] at h1
        exact_mod_cast h1.trans (Nat.sub_le R 1)
      have hpow_le : (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ Bs'.card ≤ (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) :=
        pow_le_pow_of_le_one (by rw [zpow_neg]; norm_num) (by rw [zpow_neg]; norm_num) hBs'_card
      calc ∑ r ∈ (Ico 1 R).filter (fun r => r.factorization 2 < ρ / 2), _
          ≤ ∑ _r ∈ (Ico 1 R).filter (fun r => r.factorization 2 < ρ / 2),
              ((M : ℝ) * (Q0 : ℝ) * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ Bs'.card) := sum_le_sum hgood_r
        _ = (((Ico 1 R).filter (fun r => r.factorization 2 < ρ / 2)).card : ℝ) *
              ((M : ℝ) * (Q0 : ℝ) * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ Bs'.card) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (R : ℝ) * ((M : ℝ) * (Q0 : ℝ) * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1)) := by
            have hnn : 0 ≤ (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ Bs'.card :=
              pow_nonneg (by rw [zpow_neg]; norm_num) _
            gcongr
        _ ≤ 2 * (M : ℝ) * (R : ℝ) * (Q0 : ℝ) * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) := by
            have hnn : 0 ≤ (M : ℝ) * (R : ℝ) * (Q0 : ℝ) * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) :=
              mul_nonneg (by positivity) (pow_nonneg (by rw [zpow_neg]; norm_num) _)
            linarith
    linarith

/-! ## Part 4: Stage 3 Steps 2–4 (`midband_step2`, `midband_step3`, `midband_step4`) -/

set_option maxHeartbeats 600000 in
/-- **Stage 3, Step 2** (borrow truncation `Flo n a' → Vl n μ2`):
replaces `Flo n a' (km + mdr) * Flo n a' (km)` by `Vl n μ2 (km + mdr) * Vl n μ2 (km)` inside
the `r, k` sum from `typeII_step1` (with `A = K`, `B = M`). -/
theorem midband_step2 (L n a' ρ σ2 ν μ x : ℕ) (ϑ : ℝ)
    (hL : 200 ≤ L) (hρ : 24 ≤ ρ) (hν1 : 1 ≤ ν) (hμ1 : 1 ≤ μ)
    (hμσ : μ ≤ σ2) (hνμ_lo : σ2 + 2 * ρ + 2 ≤ ν + μ) (hνμ_hi : ν + μ ≤ L + 2)
    (hμ2_a' : σ2 + 2 * ρ + 2 ≤ a') (hxn : x ≤ n) :
    let K := 2 ^ (ν - 1)
    let M := 2 ^ (μ - 1)
    let R := 2 ^ ρ
    let d := 2 ^ (σ2 - μ)
    let μ2 := σ2 + 2 * ρ + 2
    let f : ℕ → ℂ := fun u => Flo n a' u * eC (ϑ * (u : ℝ))
    |∑ r ∈ Ico 1 R, ∑ k ∈ Ioc K (2 * K),
        ‖∑ m ∈ (Ioc M (2 * M)).filter (fun m => (k + d * r) * m ≤ x),
          f (k * m + m * d * r) * conj (f (k * m))‖ ^ 2 -
     ∑ r ∈ Ico 1 R, ∑ k ∈ Ioc K (2 * K),
        ‖∑ m ∈ (Ioc M (2 * M)).filter (fun m => (k + d * r) * m ≤ x),
          eC (ϑ * ((m * d * r : ℕ) : ℝ)) * Vl n μ2 (k * m + m * d * r) * Vl n μ2 (k * m)‖ ^ 2| ≤
      48 * (R : ℝ) * (K : ℝ) * (M : ℝ) ^ 2 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
  intro K M R d μ2 f
  set H := 2 ^ (μ2 - ρ - 2)
  set N0 := 2 ^ μ2
  set Bad : ℕ → Prop := fun u => N0 - H ≤ u % N0 ∨ (n + N0 - u % N0) % N0 < H
  classical
  have hgood : ∀ r ∈ Ico 1 R, ∀ k ∈ Ioc K (2 * K), ∀ m ∈ (Ioc M (2 * M)).filter (fun m => (k + d * r) * m ≤ x),
      ¬ Bad (k * m) →
      f (k * m + m * d * r) * conj (f (k * m)) =
        eC (ϑ * ((m * d * r : ℕ) : ℝ)) * Vl n μ2 (k * m + m * d * r) * Vl n μ2 (k * m) := by
    intro r hr k _ m hm hnb
    have hr' := mem_Ico.1 hr
    have hmIoc := mem_Ioc.1 (mem_filter.1 hm).1
    have hkmx : (k + d * r) * m ≤ x := (mem_filter.1 hm).2
    have hmdr_lt : m * d * r < H := by
      have h1 : m ≤ 2 ^ μ := by
        have : 2 * M = 2 ^ μ := by simp only [M]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
        omega
      have h2 : m * d ≤ 2 ^ σ2 := by
        calc m * d ≤ 2 ^ μ * 2 ^ (σ2 - μ) := Nat.mul_le_mul_right _ h1
          _ = 2 ^ σ2 := by rw [← pow_add, show μ + (σ2 - μ) = σ2 by omega]
      have h3 : m * d * r < 2 ^ (σ2 + ρ) := by
        rw [pow_add]
        exact lt_of_le_of_lt (Nat.mul_le_mul_right r h2) (Nat.mul_lt_mul_of_pos_left hr'.2 (by positivity))
      have hH : H = 2 ^ (σ2 + ρ) := by simp only [H, μ2]; congr 1; omega
      omega
    have hnb1 : (k * m) % 2 ^ μ2 + H < 2 ^ μ2 := by
      have h1 : ¬ (N0 - H ≤ k * m % N0) := fun h => hnb (Or.inl h)
      have hHle : H ≤ N0 := Nat.pow_le_pow_right (by norm_num) (by omega)
      change (k * m) % N0 + H < N0; omega
    have hnb2Z : (H : ℤ) ≤ ((n : ℤ) - (k * m : ℕ)) % (2 ^ μ2 : ℤ) := by
      have hnb2 : ¬ ((n + N0 - k * m % N0) % N0 < H) := fun h => hnb (Or.inr h)
      have hmod_eq : (((n + N0 - k * m % N0) % N0 : ℕ) : ℤ) = ((n : ℤ) - (k * m : ℕ)) % (2 ^ μ2 : ℤ) := by
        have hkmlt : k * m % N0 < N0 := Nat.mod_lt _ (by positivity)
        have h1 : (n + N0 - k * m % N0 : ℕ) = n + (N0 - k * m % N0) := by omega
        have h2 : (((n + N0 - k * m % N0 : ℕ) : ℤ)) % (N0 : ℤ) = ((n : ℤ) - (k * m : ℕ)) % (N0 : ℤ) := by
          rw [h1, Nat.cast_add, Nat.cast_sub hkmlt.le]
          have h3 : (n : ℤ) + ((N0 : ℤ) - (k * m % N0 : ℕ)) =
              ((n : ℤ) - (k * m : ℕ)) + (N0 : ℤ) * ((k * m / N0 : ℕ) + 1) := by
            have hd := Nat.div_add_mod (k * m) N0
            have hdZ : (N0 : ℤ) * (k * m / N0 : ℕ) + (k * m % N0 : ℕ) = (k * m : ℕ) := by exact_mod_cast hd
            linarith
          rw [h3, Int.add_mul_emod_self_left]
        exact_mod_cast h2
      rw [← hmod_eq]; exact_mod_cast (show H ≤ (n + N0 - k * m % N0) % N0 by omega)
    have hkm1 : k * m + m * d * r ≤ n := by
      have : k * m + m * d * r = (k + d * r) * m := by ring
      omega
    have hkm0 : k * m ≤ n := by omega
    have hpt := parity_trunc_c_prod (Finset.univ : Finset (Fin 2)) (by decide) n a' μ2 H (k * m)
      (fun i => if i = 0 then m * d * r else 0)
      (fun i _ => by fin_cases i <;> simp [hmdr_lt]; positivity)
      (by omega) hμ2_a' hnb1 hnb2Z
    norm_num [Fin.prod_univ_two] at hpt
    simp only [f]
    have hconj : conj (Flo n a' (k * m) * eC (ϑ * ((k * m : ℕ) : ℝ))) =
        Flo n a' (k * m) * eC (-(ϑ * ((k * m : ℕ) : ℝ))) := by
      simp only [conj, Flo, map_mul, map_pow, map_neg, map_one, D8RowB2e.conj_eC]
    rw [hconj]
    have heC : eC (ϑ * ((k * m + m * d * r : ℕ) : ℝ)) * eC (-(ϑ * ((k * m : ℕ) : ℝ))) =
        eC (ϑ * ((m * d * r : ℕ) : ℝ)) := by rw [← eC_add]; congr 1; push_cast; ring
    have hFlo : Flo n a' (k * m + m * d * r) * Flo n a' (k * m) =
        Vl n μ2 (k * m + m * d * r) * Vl n μ2 (k * m) := by
      rw [Flo_mul_Flo_eq_Vl_mul_Vl n a' _ _ (by omega) hkm1 hkm0]
      exact hpt
    calc Flo n a' (k * m + m * d * r) * eC (ϑ * ((k * m + m * d * r : ℕ) : ℝ)) *
          (Flo n a' (k * m) * eC (-(ϑ * ((k * m : ℕ) : ℝ))))
        = (Flo n a' (k * m + m * d * r) * Flo n a' (k * m)) *
          (eC (ϑ * ((k * m + m * d * r : ℕ) : ℝ)) * eC (-(ϑ * ((k * m : ℕ) : ℝ)))) := by ring
      _ = (Vl n μ2 (k * m + m * d * r) * Vl n μ2 (k * m)) * eC (ϑ * ((m * d * r : ℕ) : ℝ)) := by rw [hFlo, heC]
      _ = _ := by ring
  -- Difference of squares bound (identical to `D8RowB2k.typeII_step2` with `4KM ≤ 2^(L+2)`)
  have hdiff_rk : ∀ r ∈ Ico 1 R, ∀ k ∈ Ioc K (2 * K),
      |‖∑ m ∈ (Ioc M (2 * M)).filter (fun m => (k + d * r) * m ≤ x), f (k * m + m * d * r) * conj (f (k * m))‖ ^ 2 -
       ‖∑ m ∈ (Ioc M (2 * M)).filter (fun m => (k + d * r) * m ≤ x),
          eC (ϑ * ((m * d * r : ℕ) : ℝ)) * Vl n μ2 (k * m + m * d * r) * Vl n μ2 (k * m)‖ ^ 2| ≤
        4 * (M : ℝ) * ∑ m ∈ Ioc M (2 * M), if Bad (k * m) then (1 : ℝ) else 0 := by
    intro r hr k hk
    set S1 := ∑ m ∈ (Ioc M (2 * M)).filter (fun m => (k + d * r) * m ≤ x), f (k * m + m * d * r) * conj (f (k * m))
    set S2 := ∑ m ∈ (Ioc M (2 * M)).filter (fun m => (k + d * r) * m ≤ x),
        eC (ϑ * ((m * d * r : ℕ) : ℝ)) * Vl n μ2 (k * m + m * d * r) * Vl n μ2 (k * m)
    have hS1 : ‖S1‖ ≤ M := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _m ∈ (Ioc M (2 * M)).filter (fun m => (k + d * r) * m ≤ x), (1 : ℝ) :=
            sum_le_sum fun m _ => by simp only [f, Flo, norm_mul, Complex.norm_conj, norm_neg_one_pow, norm_eC]; norm_num
        _ ≤ ∑ _m ∈ Ioc M (2 * M), (1 : ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => zero_le_one
        _ = M := by simp [Nat.card_Ioc, show 2 * M - M = M by omega]
    have hS2 : ‖S2‖ ≤ M := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _m ∈ (Ioc M (2 * M)).filter (fun m => (k + d * r) * m ≤ x), (1 : ℝ) :=
            sum_le_sum fun m _ => by simp only [Vl, norm_mul, norm_eC, norm_neg_one_pow]; norm_num
        _ ≤ ∑ _m ∈ Ioc M (2 * M), (1 : ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => zero_le_one
        _ = M := by simp [Nat.card_Ioc, show 2 * M - M = M by omega]
    have hsub : ‖S1 - S2‖ ≤ 2 * ∑ m ∈ Ioc M (2 * M), if Bad (k * m) then (1 : ℝ) else 0 := by
      rw [show S1 - S2 = ∑ m ∈ (Ioc M (2 * M)).filter (fun m => (k + d * r) * m ≤ x),
          (f (k * m + m * d * r) * conj (f (k * m)) -
            eC (ϑ * ((m * d * r : ℕ) : ℝ)) * Vl n μ2 (k * m + m * d * r) * Vl n μ2 (k * m)) by rw [← sum_sub_distrib]]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ m ∈ (Ioc M (2 * M)).filter (fun m => (k + d * r) * m ≤ x), if Bad (k * m) then (2 : ℝ) else 0 := by
            apply sum_le_sum; intro m hm
            by_cases hbad : Bad (k * m)
            · rw [if_pos hbad]; refine (norm_sub_le _ _).trans ?_
              simp only [f, Flo, Vl, norm_mul, Complex.norm_conj, norm_neg_one_pow, norm_eC]; norm_num
            · rw [if_neg hbad, hgood r hr k hk m hm hbad, sub_self, norm_zero]
        _ ≤ ∑ m ∈ Ioc M (2 * M), if Bad (k * m) then (2 : ℝ) else 0 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by split_ifs <;> norm_num
        _ = 2 * ∑ m ∈ Ioc M (2 * M), if Bad (k * m) then (1 : ℝ) else 0 := by
            rw [mul_sum]; apply sum_congr rfl; intro m _; split_ifs <;> ring
    have hsq : |‖S1‖ ^ 2 - ‖S2‖ ^ 2| = |‖S1‖ - ‖S2‖| * (‖S1‖ + ‖S2‖) := by
      rw [show ‖S1‖ ^ 2 - ‖S2‖ ^ 2 = (‖S1‖ - ‖S2‖) * (‖S1‖ + ‖S2‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [hsq]
    calc |‖S1‖ - ‖S2‖| * (‖S1‖ + ‖S2‖)
        ≤ ‖S1 - S2‖ * (2 * M) := mul_le_mul (abs_norm_sub_norm_le S1 S2) (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (2 * ∑ m ∈ Ioc M (2 * M), if Bad (k * m) then (1 : ℝ) else 0) * (2 * M) :=
          mul_le_mul_of_nonneg_right hsub (by positivity)
      _ = _ := by ring
  -- Sum over `r, k` and bound via `tauk 2` + Cauchy–Schwarz
  have htot : |∑ r ∈ Ico 1 R, ∑ k ∈ Ioc K (2 * K),
        ‖∑ m ∈ (Ioc M (2 * M)).filter (fun m => (k + d * r) * m ≤ x), f (k * m + m * d * r) * conj (f (k * m))‖ ^ 2 -
     ∑ r ∈ Ico 1 R, ∑ k ∈ Ioc K (2 * K),
        ‖∑ m ∈ (Ioc M (2 * M)).filter (fun m => (k + d * r) * m ≤ x),
          eC (ϑ * ((m * d * r : ℕ) : ℝ)) * Vl n μ2 (k * m + m * d * r) * Vl n μ2 (k * m)‖ ^ 2| ≤
      4 * (M : ℝ) * (R : ℝ) * ∑ u ∈ (Ioc 0 (4 * K * M)).filter Bad, (tauk 2 u : ℝ) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ r ∈ Ico 1 R, ∑ k ∈ Ioc K (2 * K),
            4 * (M : ℝ) * ∑ m ∈ Ioc M (2 * M), if Bad (k * m) then (1 : ℝ) else 0 := by
          apply sum_le_sum; intro r hr; rw [← sum_sub_distrib]
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => hdiff_rk r hr k hk)
      _ = ((R - 1 : ℕ) : ℝ) * (4 * (M : ℝ) * ∑ k ∈ Ioc K (2 * K), ∑ m ∈ Ioc M (2 * M), if Bad (k * m) then (1 : ℝ) else 0) := by
          simp only [← mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
      _ ≤ (R : ℝ) * (4 * (M : ℝ) * ∑ k ∈ Ioc K (2 * K), ∑ m ∈ Ioc M (2 * M), if Bad (k * m) then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le R 1)
            (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num))
      _ ≤ 4 * (M : ℝ) * (R : ℝ) * ∑ u ∈ (Ioc 0 (4 * K * M)).filter Bad, (tauk 2 u : ℝ) := by
          rw [show (R : ℝ) * (4 * (M : ℝ) * ∑ k ∈ Ioc K (2 * K), ∑ m ∈ Ioc M (2 * M), if Bad (k * m) then (1 : ℝ) else 0) =
            4 * (M : ℝ) * (R : ℝ) * ∑ k ∈ Ioc K (2 * K), ∑ m ∈ Ioc M (2 * M), if Bad (k * m) then (1 : ℝ) else 0 by ring]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hfiber : ∑ k ∈ Ioc K (2 * K), ∑ m ∈ Ioc M (2 * M), (if Bad (k * m) then (1 : ℝ) else 0) =
              ∑ p ∈ ((Ioc K (2 * K)) ×ˢ (Ioc M (2 * M))).filter (fun p => Bad (p.1 * p.2)), (1 : ℝ) := by
            rw [sum_filter, sum_product]
          rw [hfiber]
          have hgroup := Finset.sum_fiberwise_of_maps_to
            (s := ((Ioc K (2 * K)) ×ˢ (Ioc M (2 * M))).filter (fun p => Bad (p.1 * p.2)))
            (t := (Ioc 0 (4 * K * M)).filter Bad)
            (g := fun p : ℕ × ℕ => p.1 * p.2) (f := fun _ => (1 : ℝ))
            (fun p hp => by simp only [mem_filter, mem_product, mem_Ioc] at hp ⊢; exact ⟨⟨by nlinarith, by nlinarith⟩, hp.2⟩)
          rw [← hgroup]
          apply sum_le_sum; intro u hu
          simp only [sum_const, nsmul_eq_mul, mul_one, tauk_two_eq_sigma_zero, ArithmeticFunction.sigma_zero_apply]
          have hupos : 0 < u := by simp only [mem_filter, mem_Ioc] at hu; omega
          exact_mod_cast Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
            (fun p hp => by simp only [mem_coe, mem_filter, mem_product, mem_Ioc] at hp; exact Nat.mem_divisors.2 ⟨⟨p.2, hp.2.symm⟩, hupos.ne'⟩)
            (fun p1 hp1 p2 hp2 heq => by
              simp only [mem_coe, mem_filter, mem_product, mem_Ioc] at hp1 hp2
              have hk1 : 0 < p1.1 := by omega
              dsimp only at heq
              exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hk1 (by rw [hp1.2, ← hp2.2, heq])))
  have hCS_bad : ∑ u ∈ (Ioc 0 (4 * K * M)).filter Bad, (tauk 2 u : ℝ) ≤
      Real.sqrt (∑ u ∈ Ioc 0 (4 * K * M), (tauk 2 u : ℝ) ^ 2) *
      Real.sqrt (((Ioc 0 (4 * K * M)).filter Bad).card : ℝ) := by
    have h1 := sum_mul_sq_le_sq_mul_sq ((Ioc 0 (4 * K * M)).filter Bad) (fun u => (tauk 2 u : ℝ)) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ u ∈ (Ioc 0 (4 * K * M)).filter Bad, (tauk 2 u : ℝ) ^ 2 ≤ ∑ u ∈ Ioc 0 (4 * K * M), (tauk 2 u : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hsq := Real.sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity)))
    rwa [Real.sqrt_sq (sum_nonneg fun _ _ => by positivity), Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  have htau2 : ∑ u ∈ Ioc 0 (4 * K * M), (tauk 2 u : ℝ) ^ 2 ≤ 4 * (K : ℝ) * (M : ℝ) * (L : ℝ) ^ 3 := by
    have hX1 : (1 : ℝ) ≤ ((4 * K * M : ℕ) : ℝ) := by
      have hK1 : 1 ≤ K := Nat.one_le_two_pow
      have hM1 : 1 ≤ M := Nat.one_le_two_pow
      have : 1 ≤ 4 * K * M := by nlinarith
      exact_mod_cast this
    have hdm := D8DivMoments.sum_tau_sq_le hX1
    rw [Nat.floor_natCast] at hdm
    refine hdm.trans ?_
    have h4KM : 4 * K * M ≤ 2 ^ (L + 2) := by
      have h1 : 4 * K * M = 2 ^ (ν + μ) := by
        simp only [K, M]; rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
      rw [h1]; exact Nat.pow_le_pow_right (by norm_num) hνμ_hi
    have hlog : Real.log ((4 * K * M : ℕ) : ℝ) + 3 ≤ L := by
      have h1 : Real.log ((4 * K * M : ℕ) : ℝ) ≤ ((L : ℝ) + 2) * Real.log 2 := by
        calc Real.log ((4 * K * M : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (L + 2)) :=
              Real.log_le_log (by positivity) (by exact_mod_cast h4KM)
          _ = ((L : ℝ) + 2) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      have hlog2 := Real.log_two_lt_d9
      have hL200 : (200 : ℝ) ≤ L := by exact_mod_cast hL
      nlinarith
    have hcube : (Real.log ((4 * K * M : ℕ) : ℝ) + 3) ^ 3 ≤ (L : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by have := Real.log_nonneg hX1; linarith) hlog 3
    calc (1 / 6 : ℝ) * ((4 * K * M : ℕ) : ℝ) * (Real.log ((4 * K * M : ℕ) : ℝ) + 3) ^ 3
        ≤ (1 / 6 : ℝ) * ((4 * K * M : ℕ) : ℝ) * (L : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hcube (by positivity)
      _ ≤ 4 * (K : ℝ) * (M : ℝ) * (L : ℝ) ^ 3 := by
          push_cast; linarith [show 0 ≤ (K : ℝ) * (M : ℝ) * (L : ℝ) ^ 3 by positivity]
  have hbad_card : (((Ioc 0 (4 * K * M)).filter Bad).card : ℝ) ≤ 36 * (K : ℝ) * (M : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    set Q := 4 * K * M / N0 + 1
    have hsub : (Ioc 0 (4 * K * M)).filter Bad ⊆ (range (Q * N0)).filter Bad := by
      intro u hu; simp only [mem_filter, mem_Ioc, mem_range] at hu ⊢
      have h1 : 4 * K * M < Q * N0 := by
        have := Nat.div_add_mod (4 * K * M) N0
        have := Nat.mod_lt (4 * K * M) (show 0 < N0 by positivity)
        simp only [Q]; nlinarith
      exact ⟨by omega, hu.2⟩
    have hblock_bad : ∀ q0 : ℕ, ((Ico (q0 * N0) (q0 * N0 + N0)).filter Bad).card ≤ 2 * H := by
      intro q0
      have hbij : ((Ico (q0 * N0) (q0 * N0 + N0)).filter Bad).card = ((range N0).filter Bad).card := by
        apply Finset.card_bij (fun u _ => u % N0)
        · intro u hu; simp only [mem_filter, mem_Ico, mem_range] at hu ⊢
          exact ⟨Nat.mod_lt u (by positivity), by simpa only [Bad, Nat.mod_mod] using hu.2⟩
        · intro u1 hu1 u2 hu2 h; simp only [mem_filter, mem_Ico] at hu1 hu2
          have h1 : u1 = q0 * N0 + u1 % N0 := by
            have hd : u1 / N0 = q0 := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
            have := Nat.div_add_mod u1 N0; nlinarith
          have h2 : u2 = q0 * N0 + u2 % N0 := by
            have hd : u2 / N0 = q0 := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
            have := Nat.div_add_mod u2 N0; nlinarith
          omega
        · intro r hr; simp only [mem_filter, mem_range] at hr
          refine ⟨q0 * N0 + r, mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩,
            by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]⟩
          have hmod : (q0 * N0 + r) % N0 = r := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]
          simpa only [Bad, hmod, Nat.mod_eq_of_lt hr.1] using hr.2
      rw [hbij]
      have hunion : (range N0).filter Bad ⊆
          (range N0).filter (fun r => N0 - H ≤ r) ∪ (range N0).filter (fun r => (n + N0 - r) % N0 < H) := by
        intro r hr; simp only [mem_filter, mem_range, mem_union, Bad] at hr ⊢
        rw [Nat.mod_eq_of_lt hr.1] at hr
        rcases hr.2 with h1 | h2
        · exact Or.inl ⟨hr.1, h1⟩
        · exact Or.inr ⟨hr.1, h2⟩
      have hc1 : ((range N0).filter (fun r => N0 - H ≤ r)).card ≤ H := by
        have hsub1 : (range N0).filter (fun r => N0 - H ≤ r) ⊆ Ico (N0 - H) N0 := by
          intro r hr; simp only [mem_filter, mem_range, mem_Ico] at hr ⊢; omega
        have hHN0 : H ≤ N0 := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact (card_le_card hsub1).trans (by rw [Nat.card_Ico, Nat.sub_sub_self hHN0])
      have hc2 : ((range N0).filter (fun r => (n + N0 - r) % N0 < H)).card ≤ H := by
        have hinj : Set.InjOn (fun r => (n + N0 - r) % N0)
            (((range N0).filter (fun r => (n + N0 - r) % N0 < H)) : Set ℕ) := by
          intro r1 hr1 r2 hr2 heq; simp only [mem_coe, mem_filter, mem_range] at hr1 hr2
          have h1 : (n + N0 - r1 + r1) % N0 = (n + N0 - r2 + r2) % N0 := by
            rw [show n + N0 - r1 + r1 = n + N0 by omega, show n + N0 - r2 + r2 = n + N0 by omega]
          have h2 : ((n + N0 - r1) % N0 + r1) % N0 = ((n + N0 - r2) % N0 + r2) % N0 := by
            simpa [Nat.add_mod] using h1
          dsimp only at heq; rw [heq] at h2
          set c := (n + N0 - r2) % N0
          have hZ : ((c + r1 : ℕ) : ℤ) % (N0 : ℤ) = ((c + r2 : ℕ) : ℤ) % (N0 : ℤ) := by exact_mod_cast h2
          have hdvd : (N0 : ℤ) ∣ ((r1 : ℤ) - (r2 : ℤ)) := by
            have := Int.dvd_iff_emod_eq_zero.2 (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hZ)
            simpa [show ((c + r1 : ℕ) : ℤ) - ((c + r2 : ℕ) : ℤ) = (r1 : ℤ) - (r2 : ℤ) by push_cast; ring] using this
          have hzero := Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.1 hdvd) (by omega)
          omega
        calc ((range N0).filter (fun r => (n + N0 - r) % N0 < H)).card
            = (((range N0).filter (fun r => (n + N0 - r) % N0 < H)).image (fun r => (n + N0 - r) % N0)).card :=
              (card_image_of_injOn hinj).symm
          _ ≤ (range H).card := card_le_card (fun y hy => by obtain ⟨r, hr, rfl⟩ := mem_image.1 hy; exact mem_range.2 (mem_filter.1 hr).2)
          _ = H := card_range H
      have := (card_le_card hunion).trans (card_union_le _ _); omega
    have hcard_Q : ((range (Q * N0)).filter Bad).card ≤ Q * (2 * H) := by
      clear hsub
      induction Q with
      | zero => simp
      | succ q ih =>
        have hspl : range ((q + 1) * N0) = range (q * N0) ∪ Ico (q * N0) (q * N0 + N0) := by
          rw [show (q + 1) * N0 = q * N0 + N0 by ring]
          have hle : q * N0 ≤ q * N0 + N0 := Nat.le_add_right _ _
          ext u; simp only [mem_range, mem_union, mem_Ico]; omega
        rw [hspl, filter_union]
        calc _ ≤ ((range (q * N0)).filter Bad).card + ((Ico (q * N0) (q * N0 + N0)).filter Bad).card := card_union_le _ _
          _ ≤ q * (2 * H) + 2 * H := Nat.add_le_add ih (hblock_bad q)
          _ = (q + 1) * (2 * H) := by ring
    have hle : (((Ioc 0 (4 * K * M)).filter Bad).card : ℝ) ≤ (Q : ℝ) * (2 * (H : ℝ)) := by
      exact_mod_cast (card_le_card hsub).trans hcard_Q
    have hN0_le : N0 ≤ 4 * K * M := by
      have h1 : 4 * K * M = 2 ^ (ν + μ) := by
        simp only [K, M]; rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
      rw [h1]; exact Nat.pow_le_pow_right (by norm_num) hνμ_lo
    have hQN0 : Q * N0 ≤ 8 * K * M := by
      have hdiv := Nat.div_mul_le_self (4 * K * M) N0; simp only [Q]; nlinarith
    have hHN0 : N0 = H * 2 ^ (ρ + 2) := by simp only [N0, H, μ2]; rw [← pow_add]; congr 1; omega
    have hQH : Q * (2 * H) * 2 ^ ρ ≤ 4 * K * M := by
      have h1 : Q * (2 * H) * 2 ^ ρ * 2 = Q * N0 := by
        rw [hHN0, show 2 ^ (ρ + 2) = 2 ^ ρ * 4 by rw [pow_add]; norm_num]; ring
      nlinarith
    have hQHR : (Q : ℝ) * (2 * (H : ℝ)) ≤ 4 * (K : ℝ) * (M : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact_mod_cast hQH
    linarith [show 0 ≤ (K : ℝ) * (M : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) by positivity]
  have hprod : Real.sqrt (∑ u ∈ Ioc 0 (4 * K * M), (tauk 2 u : ℝ) ^ 2) *
      Real.sqrt (((Ioc 0 (4 * K * M)).filter Bad).card : ℝ) ≤
      12 * (K : ℝ) * (M : ℝ) * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
    calc _ ≤ Real.sqrt (4 * (K : ℝ) * (M : ℝ) * (L : ℝ) ^ 3) *
            Real.sqrt (36 * (K : ℝ) * (M : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) :=
          mul_le_mul (Real.sqrt_le_sqrt htau2) (Real.sqrt_le_sqrt hbad_card) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((12 * (K : ℝ) * (M : ℝ) * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2)) ^ 2) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1
          have hL3 : ((L : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (L : ℝ) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          have h2r : ((2 : ℝ) ^ (-(ρ : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (-(ρ : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
          calc 4 * (K : ℝ) * (M : ℝ) * (L : ℝ) ^ 3 * (36 * (K : ℝ) * (M : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)))
              = 144 * (K : ℝ) ^ 2 * (M : ℝ) ^ 2 * ((L : ℝ) ^ (3 / 2 : ℝ)) ^ 2 * ((2 : ℝ) ^ (-(ρ : ℝ) / 2)) ^ 2 := by
                rw [hL3, h2r]; ring
            _ = _ := by ring
      _ = 12 * (K : ℝ) * (M : ℝ) * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) :=
          Real.sqrt_sq (by positivity)
  calc _ ≤ 4 * (M : ℝ) * (R : ℝ) * ∑ u ∈ (Ioc 0 (4 * K * M)).filter Bad, (tauk 2 u : ℝ) := htot
    _ ≤ 4 * (M : ℝ) * (R : ℝ) * (12 * (K : ℝ) * (M : ℝ) * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (hCS_bad.trans hprod) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- **Stage 3, Step 3** (van der Corput in `m` along `q = 2^μ1` with arbitrary `μ1` satisfying
`μ1 + ρ/2 ≤ μ - 1` and `μ1 ≤ μ2`). -/
theorem midband_step3 (n ρ σ2 μ1 ν μ x : ℕ) (ϑ : ℝ)
    (hρ : 24 ≤ ρ) (hν1 : 1 ≤ ν) (hμ1_le : μ1 + ρ / 2 ≤ μ - 1) (hμσ : μ ≤ σ2) :
    let K := 2 ^ (ν - 1)
    let M := 2 ^ (μ - 1)
    let R := 2 ^ ρ
    let S := 2 ^ (ρ / 2)
    let d := 2 ^ (σ2 - μ)
    let q := 2 ^ μ1
    let μ2 := σ2 + 2 * ρ + 2
    let Q0 := 2 ^ (μ2 - μ1)
    ∑ r ∈ Ico 1 R, ∑ k ∈ Ioc K (2 * K),
        ‖∑ m ∈ (Ioc M (2 * M)).filter (fun m => (k + d * r) * m ≤ x),
          eC (ϑ * ((m * d * r : ℕ) : ℝ)) * Vl n μ2 (k * m + m * d * r) * Vl n μ2 (k * m)‖ ^ 2 ≤
      (2 * (M : ℝ) / S) * ∑ r ∈ Ico 1 R, ((K : ℝ) * M +
        2 * ∑ s ∈ Ico 1 S, ∑ m ∈ Ioc M (2 * M - q * s),
          ‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
            Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ))) (k * m + m * d * r) *
            Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ)) (k * m)‖) := by
  intro K M R S d q μ2 Q0
  have hS1 : 1 ≤ S := Nat.one_le_two_pow
  have hqS : q * S ≤ M := by
    simp only [q, S, M, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) hμ1_le
  have hqQ0 : q * Q0 = 2 ^ μ2 := by
    simp only [q, Q0, μ2, ← pow_add]; congr 1; omega
  have hVl_Fw : ∀ (y s k : ℕ), Vl n μ2 (y + q * s * k) * Vl n μ2 y = Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ)) y := by
    intro y s k
    unfold Fw; congr 1
    have hmod : (y + q * s * k) % 2 ^ μ2 =
        (((y : ℤ) + (2 ^ μ1 : ℤ) * ((s : ℤ) * (k % Q0 : ℕ))) % (2 ^ μ2 : ℤ)).toNat := by
      have h1 : (y + q * s * k) % 2 ^ μ2 = (y + q * (s * (k % Q0))) % 2 ^ μ2 := by
        have hk : k = k % Q0 + Q0 * (k / Q0) := by have := Nat.div_add_mod k Q0; omega
        conv_lhs => rw [hk]
        have hrew : y + q * s * (k % Q0 + Q0 * (k / Q0)) = (y + q * (s * (k % Q0))) + 2 ^ μ2 * (s * (k / Q0)) := by
          rw [← hqQ0]; ring
        rw [hrew, Nat.add_mul_mod_self_left]
      rw [h1]
      have hnn : 0 ≤ ((y : ℤ) + (2 ^ μ1 : ℤ) * ((s : ℤ) * (k % Q0 : ℕ))) % (2 ^ μ2 : ℤ) := Int.emod_nonneg _ (by positivity)
      have hcast : (((y + q * (s * (k % Q0)) : ℕ) : ℤ) % (2 ^ μ2 : ℤ)) =
          ((y : ℤ) + (2 ^ μ1 : ℤ) * ((s : ℤ) * (k % Q0 : ℕ))) % (2 ^ μ2 : ℤ) := by
        simp only [q]; push_cast; ring_nf
      have hnat : (((y + q * (s * (k % Q0))) % 2 ^ μ2 : ℕ) : ℤ) =
          ((y : ℤ) + (2 ^ μ1 : ℤ) * ((s : ℤ) * (k % Q0 : ℕ))) % (2 ^ μ2 : ℤ) := by rw [← hcast]; exact_mod_cast rfl
      rw [← Int.toNat_of_nonneg hnn] at hnat; exact_mod_cast hnat
    have hper : ∀ u : ℕ, Vl n μ2 u = Vl n μ2 (u % 2 ^ μ2) := by
      intro u; unfold Vl; congr 1; apply sum_congr rfl; intro j hj
      exact bor_eq_of_mod_eq n j u (u % 2 ^ μ2) (Nat.mod_mod_of_dvd u (pow_dvd_pow 2 (by simp only [mem_Ico] at hj; omega))).symm
    rw [hper (y + q * s * k), hmod]
  rw [mul_sum]
  apply sum_le_sum; intro r _
  set w : ℕ → ℤ → ℂ := fun k m =>
    if M < m ∧ m ≤ 2 * M ∧ (k + d * r) * m.toNat ≤ x then
      eC (ϑ * ((m.toNat * d * r : ℕ) : ℝ)) * Vl n μ2 (k * m.toNat + m.toNat * d * r) * Vl n μ2 (k * m.toNat)
    else 0
  have hvdc : ∀ k ∈ Ioc K (2 * K),
      ‖∑ m ∈ (Ioc M (2 * M)).filter (fun m => (k + d * r) * m ≤ x),
        eC (ϑ * ((m * d * r : ℕ) : ℝ)) * Vl n μ2 (k * m + m * d * r) * Vl n μ2 (k * m)‖ ^ 2 ≤
      (2 * (M : ℝ) / S) * (∑ m ∈ Ico ((M : ℤ) + 1) ((M : ℤ) + 1 + M), ‖w k m‖ ^ 2 +
        2 * ∑ s ∈ Ico 1 S, (1 - (s : ℝ) / S) *
          (∑ m ∈ Ico ((M : ℤ) + 1) ((M : ℤ) + 1 + M), w k (m + q * s) * conj (w k m)).re) := by
    intro k _
    have hEq : ∑ m ∈ (Ioc M (2 * M)).filter (fun m => (k + d * r) * m ≤ x),
          eC (ϑ * ((m * d * r : ℕ) : ℝ)) * Vl n μ2 (k * m + m * d * r) * Vl n μ2 (k * m) =
        ∑ m ∈ Ico ((M : ℤ) + 1) ((M : ℤ) + 1 + M), w k m := by
      rw [sum_filter]
      refine sum_bij (fun (m : ℕ) _ => (m : ℤ)) ?_ ?_ ?_ ?_
      · intro m hm; simp only [mem_Ioc, mem_Ico] at hm ⊢; omega
      · intro m1 _ m2 _ h; omega
      · intro m hm; simp only [mem_Ico] at hm; exact ⟨m.toNat, mem_Ioc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro m hm; simp only [mem_Ioc] at hm; simp only [w, Int.toNat_natCast]
        by_cases hmx : (k + d * r) * m ≤ x
        · rw [if_pos hmx, if_pos ⟨by omega, by omega, hmx⟩]
        · rw [if_neg hmx, if_neg (by omega)]
    rw [hEq]
    exact lemma_wg15_V (w k) ((M : ℤ) + 1) M q S hS1 hqS (fun m hm => by simp only [mem_Ico] at hm; simp only [w]; rw [if_neg (by omega)])
  have hsum := sum_le_sum hvdc
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hdiag : ∑ k ∈ Ioc K (2 * K), ∑ m ∈ Ico ((M : ℤ) + 1) ((M : ℤ) + 1 + M), ‖w k m‖ ^ 2 ≤ (K : ℝ) * M := by
    calc _ ≤ ∑ _k ∈ Ioc K (2 * K), ∑ _m ∈ Ico ((M : ℤ) + 1) ((M : ℤ) + 1 + M), (1 : ℝ) := by
          apply sum_le_sum; intro k _; apply sum_le_sum; intro m _
          simp only [w]; split_ifs
          · simp only [Vl, norm_mul, norm_eC, norm_neg_one_pow]; norm_num
          · norm_num
      _ = (K : ℝ) * M := by simp [Nat.card_Ioc, show 2 * K - K = K by omega]
  have hoff : ∑ k ∈ Ioc K (2 * K), ∑ s ∈ Ico 1 S, (1 - (s : ℝ) / S) *
        (∑ m ∈ Ico ((M : ℤ) + 1) ((M : ℤ) + 1 + M), w k (m + q * s) * conj (w k m)).re ≤
      ∑ s ∈ Ico 1 S, ∑ m ∈ Ioc M (2 * M - q * s),
        ‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
          Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ))) (k * m + m * d * r) *
          Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ)) (k * m)‖ := by
    rw [sum_comm]
    apply sum_le_sum; intro s hs
    have hs' := mem_Ico.1 hs
    have h1 : 0 ≤ 1 - (s : ℝ) / S := by
      have : (s : ℝ) / S ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hs'.2.le
      linarith
    have h2 : 1 - (s : ℝ) / S ≤ 1 := by linarith [show (0 : ℝ) ≤ (s : ℝ) / S by positivity]
    rw [← mul_sum, ← Complex.re_sum]
    refine ((mul_le_mul_of_nonneg_left (Complex.re_le_norm _) h1).trans
      ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (le_of_eq (one_mul _)))).trans ?_
    rw [sum_comm]
    have hreidx : ∑ m ∈ Ico ((M : ℤ) + 1) ((M : ℤ) + 1 + M), ∑ k ∈ Ioc K (2 * K), w k (m + q * s) * conj (w k m) =
        ∑ m ∈ Ioc M (2 * M - q * s), eC (ϑ * ((q * s * d * r : ℕ) : ℝ)) *
          ∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
            Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ))) (k * m + m * d * r) *
            Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ)) (k * m) := by
      have hbi : ∑ m ∈ Ico ((M : ℤ) + 1) ((M : ℤ) + 1 + M), ∑ k ∈ Ioc K (2 * K), w k (m + q * s) * conj (w k m) =
          ∑ m ∈ Ioc M (2 * M), ∑ k ∈ Ioc K (2 * K), w k ((m : ℤ) + q * s) * conj (w k m) := by
        refine sum_bij (fun m _ => m.toNat) ?_ ?_ ?_ ?_
        · intro m hm; simp only [mem_Ico, mem_Ioc] at hm ⊢; omega
        · intro m1 hm1 m2 hm2 h; simp only [mem_Ico] at hm1 hm2; omega
        · intro m hm; simp only [mem_Ioc] at hm; exact ⟨(m : ℤ), mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
        · intro m hm; simp only [mem_Ico] at hm; rw [Int.toNat_of_nonneg (by omega)]
      rw [hbi]; symm
      rw [← sum_subset (by intro m hm; simp only [mem_Ioc] at hm ⊢; omega : Ioc M (2 * M - q * s) ⊆ Ioc M (2 * M))]
      · apply sum_congr rfl; intro m hm; simp only [mem_Ioc] at hm
        rw [mul_sum, sum_filter]
        apply sum_congr rfl; intro k _
        simp only [w]
        have haddZ : (m : ℤ) + (q : ℤ) * (s : ℤ) = ((m + q * s : ℕ) : ℤ) := by push_cast; ring
        have htoNat : ((m : ℤ) + (q : ℤ) * (s : ℤ)).toNat = m + q * s := by rw [haddZ, Int.toNat_natCast]
        rw [htoNat, Int.toNat_natCast]
        by_cases hmx : (k + d * r) * (m + q * s) ≤ x
        · have hmx0 : (k + d * r) * m ≤ x := Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hmx
          have hcond1 : (M : ℤ) < (m : ℤ) + (q : ℤ) * (s : ℤ) ∧ (m : ℤ) + (q : ℤ) * (s : ℤ) ≤ 2 * (M : ℤ) ∧ (k + d * r) * (m + q * s) ≤ x := by
            rw [haddZ]; exact ⟨by exact_mod_cast (show M < m + q * s by omega), by exact_mod_cast (show m + q * s ≤ 2 * M by omega), hmx⟩
          rw [if_pos hmx, if_pos hcond1, if_pos ⟨by omega, by omega, hmx0⟩]
          have hconj : conj (eC (ϑ * ((m * d * r : ℕ) : ℝ)) * Vl n μ2 (k * m + m * d * r) * Vl n μ2 (k * m)) =
              eC (-(ϑ * ((m * d * r : ℕ) : ℝ))) * Vl n μ2 (k * m + m * d * r) * Vl n μ2 (k * m) := by
            simp only [conj, Vl, map_mul, map_pow, map_neg, map_one, D8RowB2e.conj_eC]
          rw [hconj]
          have heC : eC (ϑ * (((m + q * s) * d * r : ℕ) : ℝ)) * eC (-(ϑ * ((m * d * r : ℕ) : ℝ))) =
              eC (ϑ * ((q * s * d * r : ℕ) : ℝ)) := by rw [← eC_add]; congr 1; push_cast; ring
          have hFw1 : Vl n μ2 (k * (m + q * s) + (m + q * s) * d * r) * Vl n μ2 (k * m + m * d * r) =
              Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ))) (k * m + m * d * r) := by
            have harg : k * (m + q * s) + (m + q * s) * d * r = (k * m + m * d * r) + q * s * (k + d * r) := by ring
            rw [harg, hVl_Fw (k * m + m * d * r) s (k + d * r)]
            unfold Fw; congr 1
            have hmod : (((((k * m + m * d * r : ℕ) : ℤ) + 2 ^ μ1 * ((s : ℤ) * ((k + d * r) % Q0 : ℕ))) % (2 ^ μ2 : ℤ))) =
                ((((k * m + m * d * r : ℕ) : ℤ) + 2 ^ μ1 * ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ)))) % (2 ^ μ2 : ℤ)) := by
              have hdvd : (Q0 : ℤ) ∣ (((k + d * r) % Q0 : ℕ) : ℤ) - (((k % Q0 : ℕ) : ℤ) + ((d * r : ℕ) : ℤ)) := by
                rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
                have h1 : (((k + d * r) % Q0 : ℕ) : ℤ) % (Q0 : ℤ) = (((k : ℤ) + (d * r : ℤ)) % (Q0 : ℤ)) := by
                  exact_mod_cast Nat.mod_mod (k + d * r) Q0
                have h2 : ((((k % Q0 : ℕ) : ℤ) + (d * r : ℤ)) % (Q0 : ℤ)) = (((k : ℤ) + (d * r : ℤ)) % (Q0 : ℤ)) := by
                  rw [Int.add_emod, show (((k % Q0 : ℕ) : ℤ) % (Q0 : ℤ)) = (k : ℤ) % (Q0 : ℤ) by exact_mod_cast Nat.mod_mod k Q0, ← Int.add_emod]
                push_cast at h1 h2 ⊢; rw [h1, h2, sub_self, Int.zero_emod]
              obtain ⟨c0, hc0⟩ := hdvd
              have hqQ0Z : (2 ^ μ2 : ℤ) = (2 ^ μ1 : ℤ) * (Q0 : ℤ) := by exact_mod_cast hqQ0.symm
              have hdiff : (((k * m + m * d * r : ℕ) : ℤ) + 2 ^ μ1 * ((s : ℤ) * ((k + d * r) % Q0 : ℕ))) =
                  (((k * m + m * d * r : ℕ) : ℤ) + 2 ^ μ1 * ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ)))) +
                  (2 ^ μ2 : ℤ) * ((s : ℤ) * c0) := by rw [hqQ0Z]; linear_combination (2 ^ μ1 : ℤ) * (s : ℤ) * hc0
              rw [hdiff, Int.add_mul_emod_self_left]
            rw [hmod]
          have hFw0 : Vl n μ2 (k * (m + q * s)) * Vl n μ2 (k * m) = Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ)) (k * m) := by
            rw [show k * (m + q * s) = k * m + q * s * k by ring]; exact hVl_Fw (k * m) s k
          symm
          calc eC (ϑ * (((m + q * s) * d * r : ℕ) : ℝ)) * Vl n μ2 (k * (m + q * s) + (m + q * s) * d * r) * Vl n μ2 (k * (m + q * s)) *
                (eC (-(ϑ * ((m * d * r : ℕ) : ℝ))) * Vl n μ2 (k * m + m * d * r) * Vl n μ2 (k * m))
              = (eC (ϑ * (((m + q * s) * d * r : ℕ) : ℝ)) * eC (-(ϑ * ((m * d * r : ℕ) : ℝ)))) *
                ((Vl n μ2 (k * (m + q * s) + (m + q * s) * d * r) * Vl n μ2 (k * m + m * d * r)) *
                 (Vl n μ2 (k * (m + q * s)) * Vl n μ2 (k * m))) := by ring
            _ = _ := by rw [heC, hFw1, hFw0]
        · rw [if_neg hmx, if_neg (by intro hc; exact hmx hc.2.2), zero_mul]
      · intro m hm hnot; simp only [mem_Ioc] at hm hnot
        apply sum_eq_zero; intro k _; simp only [w]
        have haddZ : (m : ℤ) + (q : ℤ) * (s : ℤ) = ((m + q * s : ℕ) : ℤ) := by push_cast; ring
        have hfalse : ¬ ((M : ℤ) < (m : ℤ) + (q : ℤ) * (s : ℤ) ∧ (m : ℤ) + (q : ℤ) * (s : ℤ) ≤ 2 * (M : ℤ) ∧
            (k + d * r) * ((m : ℤ) + (q : ℤ) * (s : ℤ)).toNat ≤ x) := by
          intro hc; rw [haddZ] at hc
          have hle : m + q * s ≤ 2 * M := by exact_mod_cast hc.2.1
          exact hnot ⟨hm.1, Nat.le_sub_of_add_le hle⟩
        rw [if_neg hfalse, zero_mul]
    rw [hreidx]
    refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
    rw [norm_mul, norm_eC, one_mul]
  linarith

set_option maxHeartbeats 800000 in
/-- **Stage 3, Step 4** (Jackson smoothing with arbitrary `μ1` via unconditional `D8RowB2o.lemma17m`). -/
theorem midband_step4 (L n ρ σ2 μ1 ν μ x r s : ℕ)
    (hL : 200 ≤ L) (hρ : 24 ≤ ρ) (hμ1_ge : 4 * ρ + 10 ≤ μ1) (hμ1_le : μ1 + 2 * ρ ≤ μ)
    (hμσ : μ ≤ σ2) (hν_ge : ρ + 10 ≤ ν) (hμ1_ν : μ1 + ρ + 10 ≤ ν + μ) (hσ2_μ1 : σ2 + 4 * ρ + 4 ≤ μ1 + μ1)
    (hμ1_L : μ1 ≤ L) (hr : r ∈ Ico 1 (2 ^ ρ)) (hs : s ∈ Ico 1 (2 ^ (ρ / 2))) :
    let K := 2 ^ (ν - 1)
    let M := 2 ^ (μ - 1)
    let d := 2 ^ (σ2 - μ)
    let q := 2 ^ μ1
    let μ2 := σ2 + 2 * ρ + 2
    let N0 := 2 ^ μ2
    let Q0 := 2 ^ (μ2 - μ1)
    let J := Q0 * 2 ^ (2 * ρ - 1)
    ∑ m ∈ Ioc M (2 * M - q * s),
        |‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
            Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ))) (k * m + m * d * r) *
            Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ)) (k * m)‖ -
         ‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
            conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ)))) (k * m + m * d * r) *
            conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ))) (k * m)‖| ≤
      80 * (K : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
  intro K M d q μ2 N0 Q0 J
  set T := 2 ^ (μ1 - ρ)
  have hN0_8 : 8 ≤ N0 := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hJ1 : 1 ≤ J := Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow
  have h4J : 4 * J < N0 := by
    have h1 : 4 * J = 2 ^ (μ2 - μ1 + 2 * ρ + 1) := by
      simp only [J, Q0]; rw [show 4 = 2 ^ 2 by norm_num, mul_comm (2 ^ 2), mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
    rw [h1]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hT2 : 2 ≤ T := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2TN : 2 * T ≤ N0 := by
    have h1 : 2 * T = 2 ^ (μ1 - ρ + 1) := by simp only [T]; rw [← pow_succ']
    rw [h1]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hNJT : (N0 : ℝ) / ((J : ℝ) * (T : ℝ)) = (2 : ℝ) ^ (1 - (ρ : ℝ)) := by
    have hJT : N0 * 2 ^ (ρ - 1) = J * T := by
      simp only [J, Q0, T, N0]; rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have hJTR : (N0 : ℝ) * (2 : ℝ) ^ (ρ - 1) = (J : ℝ) * (T : ℝ) := by exact_mod_cast hJT
    have hpow : (2 : ℝ) ^ (1 - (ρ : ℝ)) = ((2 : ℝ) ^ (ρ - 1))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]; congr 1; rw [Nat.cast_sub (by omega : 1 ≤ ρ)]; push_cast; ring
    rw [hpow, ← one_div, div_eq_div_iff (by positivity) (by positivity), one_mul]; linarith
  have htail_le : 1 / 3 * ((N0 : ℝ) / ((J : ℝ) * (T : ℝ))) ^ 3 ≤ 4 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := by
    rw [hNJT, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h3 : (2 : ℝ) ^ ((1 - (ρ : ℝ)) * (3 : ℕ)) = 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := by
      push_cast; rw [show (1 - (ρ : ℝ)) * 3 = 3 + -(3 * (ρ : ℝ)) by ring, Real.rpow_add (by norm_num)]; norm_num
    rw [h3]; linarith [show 0 ≤ (2 : ℝ) ^ (-(3 * (ρ : ℝ))) by positivity]
  set Lbad : ℕ → Prop := fun y =>
    dn ((y : ℝ) / 2 ^ μ1) ≤ (2 : ℝ)⁻¹ ^ ρ ∨ dn (((y : ℤ) - n : ℝ) / 2 ^ μ1) ≤ (2 : ℝ)⁻¹ ^ ρ
  classical
  have hpt_err : ∀ (c : ℤ) (y : ℕ), ¬ Lbad y →
      ‖conv_KJ N0 J (Fw n μ1 μ2 c) y - Fw n μ1 μ2 c y‖ ≤ 4 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := by
    intro c y hnb
    have h1 : (2 : ℝ)⁻¹ ^ ρ < dn ((y : ℝ) / 2 ^ μ1) := by by_contra hle; push Not at hle; exact hnb (Or.inl hle)
    have h2 : (2 : ℝ)⁻¹ ^ ρ < dn (((y : ℤ) - n : ℝ) / 2 ^ μ1) := by by_contra hle; push Not at hle; exact hnb (Or.inr hle)
    rw [← Fw_periodic n μ1 μ2 c y]
    exact (conv_KJ_approx N0 J T hN0_8 hJ1 h4J hT2 h2TN (Fw n μ1 μ2 c)
      (fun u _ => Fw_norm_le_one n μ1 μ2 c u) y (fun t ht htT =>
        Fw_const_near n μ1 μ2 ρ (by omega) (by omega) (by omega) c y h1 h2 t (mem_range.1 ht) htT)).trans htail_le
  have hdiff_tot : ∑ m ∈ Ioc M (2 * M - q * s),
        |‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
            Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ))) (k * m + m * d * r) *
            Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ)) (k * m)‖ -
         ‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
            conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ)))) (k * m + m * d * r) *
            conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ))) (k * m)‖| ≤
      8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) * (K : ℝ) * (M : ℝ) +
      2 * (∑ m ∈ Ico M (2 * M), ∑ k ∈ Ioc K (2 * K), (if Lbad (k * m) then (1 : ℝ) else 0) +
           ∑ m ∈ Ico M (2 * M), ∑ k ∈ Ioc K (2 * K), (if Lbad (k * m + m * d * r) then (1 : ℝ) else 0)) := by
    have hsub_m : Ioc M (2 * M - q * s) ⊆ Ico M (2 * M) := by
      intro m hm; simp only [mem_Ioc, mem_Ico] at hm ⊢
      have : 1 ≤ q * s := Nat.mul_pos Nat.one_le_two_pow (mem_Ico.1 hs).1; omega
    calc _ ≤ ∑ m ∈ Ioc M (2 * M - q * s), ∑ k ∈ Ioc K (2 * K),
            (8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) +
              (if Lbad (k * m) then (2 : ℝ) else 0) +
              (if Lbad (k * m + m * d * r) then (2 : ℝ) else 0)) := by
          apply sum_le_sum; intro m _
          refine (abs_norm_sub_norm_le _ _).trans ?_; rw [← sum_sub_distrib]
          refine (norm_sum_le _ _).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _).trans ?_)
          apply sum_le_sum; intro k _
          set F1 := Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ)))
          set F0 := Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ))
          set G1 := conv_KJ N0 J F1; set G0 := conv_KJ N0 J F0
          have hF1 : ‖F1 (k * m + m * d * r)‖ ≤ 1 := Fw_norm_le_one _ _ _ _ _
          have hF0 : ‖F0 (k * m)‖ ≤ 1 := Fw_norm_le_one _ _ _ _ _
          have hG1 : ‖G1 (k * m + m * d * r)‖ ≤ 1 := conv_KJ_norm_le_one N0 J hN0_8 hJ1 h4J F1 (fun u _ => Fw_norm_le_one _ _ _ _ _) _
          have hG0 : ‖G0 (k * m)‖ ≤ 1 := conv_KJ_norm_le_one N0 J hN0_8 hJ1 h4J F0 (fun u _ => Fw_norm_le_one _ _ _ _ _) _
          by_cases hb0 : Lbad (k * m)
          · rw [if_pos hb0]
            have h2 : ‖F1 (k * m + m * d * r) * F0 (k * m) - G1 (k * m + m * d * r) * G0 (k * m)‖ ≤ 2 := by
              refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
              nlinarith [norm_nonneg (F1 (k * m + m * d * r)), norm_nonneg (F0 (k * m)), norm_nonneg (G1 (k * m + m * d * r)), norm_nonneg (G0 (k * m))]
            linarith [show 0 ≤ 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) by positivity,
              show 0 ≤ (if Lbad (k * m + m * d * r) then (2 : ℝ) else 0) by split_ifs <;> norm_num]
          · by_cases hb1 : Lbad (k * m + m * d * r)
            · rw [if_neg hb0, if_pos hb1]
              have h2 : ‖F1 (k * m + m * d * r) * F0 (k * m) - G1 (k * m + m * d * r) * G0 (k * m)‖ ≤ 2 := by
                refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
                nlinarith [norm_nonneg (F1 (k * m + m * d * r)), norm_nonneg (F0 (k * m)), norm_nonneg (G1 (k * m + m * d * r)), norm_nonneg (G0 (k * m))]
              linarith [show 0 ≤ 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) by positivity]
            · rw [if_neg hb0, if_neg hb1, add_zero, add_zero]
              have he1 := hpt_err ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ))) (k * m + m * d * r) hb1
              have he0 := hpt_err ((s : ℤ) * (k % Q0 : ℕ)) (k * m) hb0
              rw [show F1 (k * m + m * d * r) * F0 (k * m) - G1 (k * m + m * d * r) * G0 (k * m) =
                (F1 (k * m + m * d * r) - G1 (k * m + m * d * r)) * F0 (k * m) +
                G1 (k * m + m * d * r) * (F0 (k * m) - G0 (k * m)) by ring]
              refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, norm_sub_rev (F1 _), norm_sub_rev (F0 _)]
              linarith [(mul_le_of_le_one_right (norm_nonneg _) hF0).trans he1,
                (mul_le_of_le_one_left (norm_nonneg _) hG1).trans he0]
      _ ≤ ∑ m ∈ Ico M (2 * M), ∑ k ∈ Ioc K (2 * K),
            (8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) +
              (if Lbad (k * m) then (2 : ℝ) else 0) +
              (if Lbad (k * m + m * d * r) then (2 : ℝ) else 0)) :=
          sum_le_sum_of_subset_of_nonneg hsub_m fun m _ _ => sum_nonneg fun k _ => by
            linarith [show 0 ≤ 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) by positivity,
              show 0 ≤ (if Lbad (k * m) then (2 : ℝ) else 0) by split_ifs <;> norm_num,
              show 0 ≤ (if Lbad (k * m + m * d * r) then (2 : ℝ) else 0) by split_ifs <;> norm_num]
      _ = _ := by
          simp_rw [sum_add_distrib]
          have hc : ∑ _m ∈ Ico M (2 * M), ∑ _k ∈ Ioc K (2 * K), (8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ)))) =
              8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) * (K : ℝ) * (M : ℝ) := by
            simp [Nat.card_Ico, Nat.card_Ioc, show 2 * M - M = M by omega, show 2 * K - K = K by omega]; ring
          have h2a : ∀ P : ℕ → ℕ → Prop, [∀ m k, Decidable (P m k)] →
              ∑ m ∈ Ico M (2 * M), ∑ k ∈ Ioc K (2 * K), (if P m k then (2 : ℝ) else 0) =
              2 * ∑ m ∈ Ico M (2 * M), ∑ k ∈ Ioc K (2 * K), (if P m k then (1 : ℝ) else 0) := by
            intro P _; rw [mul_sum]; apply sum_congr rfl; intro m _; rw [mul_sum]; apply sum_congr rfl; intro k _; split_ifs <;> ring
          rw [hc, h2a (fun m k => Lbad (k * m)), h2a (fun m k => Lbad (k * m + m * d * r))]; ring
  -- Apply `D8RowB2o.lemma17m` for each shift `ashift`
  have h17_one : ∀ (ashift : ℕ → ℤ),
      ∑ m ∈ Ico M (2 * M), ∑ k ∈ Ioc K (2 * K),
          (if dn ((((k - (K + 1) : ℕ) : ℝ) * (m : ℝ) + (ashift m : ℝ)) / 2 ^ μ1) ≤ (2 : ℝ)⁻¹ ^ ρ then (1 : ℝ) else 0) ≤
        9 * (K : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    intro ashift
    set Lstar := ν + μ - 2
    have hK1 : 1 ≤ K := Nat.one_le_two_pow
    have hLstar : 2 ^ Lstar ≤ 2 ^ (μ - 1) * K := by
      simp only [K, Lstar, ← pow_add]; apply Nat.pow_le_pow_right (by norm_num); omega
    have h17 := D8RowB2o.lemma17m (μ - 1) K Lstar μ1 ρ hK1 hLstar (by omega) (by omega) ashift
    have hMK_pos : (0 : ℝ) < (2 ^ (μ - 1) : ℝ) * K := by positivity
    have h17' : ∑ m ∈ Ico M (2 * M),
          (((range K).filter (fun j : ℕ => dn (((j : ℝ) * (m : ℝ) + (ashift m : ℝ)) / 2 ^ μ1) ≤ (2 : ℝ)⁻¹ ^ ρ)).card : ℝ) ≤
        ((M : ℝ) * (K : ℝ)) *
          (5 / 2 ^ ρ + 5 * ρ / 2 ^ μ1 + 5 / M + 10 * μ1 / K + 10 * μ1 * 2 ^ μ1 / 2 ^ Lstar) := by
      have hM_eq : (M : ℝ) = (2 : ℝ) ^ (μ - 1) := by simp [M]
      rw [one_div, inv_mul_le_iff₀ hMK_pos] at h17
      change ∑ m ∈ Ico (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), _ ≤ _
      simpa [hM_eq, mul_comm] using h17
    have hreidx : ∑ m ∈ Ico M (2 * M), ∑ k ∈ Ioc K (2 * K),
          (if dn ((((k - (K + 1) : ℕ) : ℝ) * (m : ℝ) + (ashift m : ℝ)) / 2 ^ μ1) ≤ (2 : ℝ)⁻¹ ^ ρ then (1 : ℝ) else 0) =
        ∑ m ∈ Ico M (2 * M),
          (((range K).filter (fun j : ℕ => dn (((j : ℝ) * (m : ℝ) + (ashift m : ℝ)) / 2 ^ μ1) ≤ (2 : ℝ)⁻¹ ^ ρ)).card : ℝ) := by
      apply sum_congr rfl; intro m _
      rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
      refine sum_bij (fun k _ => k - (K + 1)) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_Ioc, mem_range] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 h; simp only [mem_Ioc] at hk1 hk2; omega
      · intro j hj; simp only [mem_range] at hj; exact ⟨K + 1 + j, mem_Ioc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; simp
    rw [hreidx]
    refine h17'.trans ?_
    have hinv : (1 : ℝ) / (2 : ℝ) ^ ρ = (2 : ℝ) ^ (-(ρ : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    have h2ρ_pos : (0 : ℝ) < (2 : ℝ) ^ ρ := by positivity
    have hterm1 : (5 : ℝ) / 2 ^ ρ ≤ 5 * (2 : ℝ) ^ (-(ρ : ℝ)) := by rw [div_eq_mul_one_div, hinv]
    have hterm2 : 5 * (ρ : ℝ) / 2 ^ μ1 ≤ (2 : ℝ) ^ (-(ρ : ℝ)) := by
      rw [← hinv, div_le_div_iff₀ (by positivity) h2ρ_pos, one_mul]
      have h1 : 5 * ρ * 2 ^ ρ ≤ 2 ^ μ1 := by
        have h5 : 5 * ρ ≤ 2 ^ (3 * ρ + 10) := by
          calc 5 * ρ ≤ 2 ^ 3 * 2 ^ ρ := Nat.mul_le_mul (by norm_num) (Nat.lt_two_pow_self).le
            _ = 2 ^ (ρ + 3) := by rw [← pow_add]; congr 1; omega
            _ ≤ 2 ^ (3 * ρ + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 5 * ρ * 2 ^ ρ ≤ 2 ^ (3 * ρ + 10) * 2 ^ ρ := Nat.mul_le_mul_right _ h5
          _ = 2 ^ (4 * ρ + 10) := by rw [← pow_add]; congr 1; omega
          _ ≤ 2 ^ μ1 := Nat.pow_le_pow_right (by norm_num) hμ1_ge
      exact_mod_cast h1
    have hterm3 : (5 : ℝ) / M ≤ (2 : ℝ) ^ (-(ρ : ℝ)) := by
      rw [← hinv, div_le_div_iff₀ (by positivity) h2ρ_pos, one_mul]
      have h1 : 5 * 2 ^ ρ ≤ M := by
        calc 5 * 2 ^ ρ ≤ 2 ^ 3 * 2 ^ ρ := Nat.mul_le_mul_right _ (by norm_num)
          _ = 2 ^ (ρ + 3) := by rw [← pow_add]; congr 1; omega
          _ ≤ 2 ^ (μ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast h1
    have hterm4 : 10 * (μ1 : ℝ) / K ≤ (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
      rw [← hinv, mul_one_div, div_le_div_iff₀ (by positivity) h2ρ_pos]
      have h1 : 10 * μ1 * 2 ^ ρ ≤ L * K := by
        have h10 : 10 * 2 ^ ρ ≤ K := by
          calc 10 * 2 ^ ρ ≤ 2 ^ 4 * 2 ^ ρ := Nat.mul_le_mul_right _ (by norm_num)
            _ = 2 ^ (ρ + 4) := by rw [← pow_add]; congr 1; omega
            _ ≤ 2 ^ (ν - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 10 * μ1 * 2 ^ ρ = μ1 * (10 * 2 ^ ρ) := by ring
          _ ≤ L * K := Nat.mul_le_mul hμ1_L h10
      exact_mod_cast h1
    have hterm5 : 10 * (μ1 : ℝ) * 2 ^ μ1 / 2 ^ Lstar ≤ (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
      rw [← hinv, mul_one_div, div_le_div_iff₀ (by positivity) h2ρ_pos]
      have h1 : 10 * μ1 * 2 ^ μ1 * 2 ^ ρ ≤ L * 2 ^ Lstar := by
        have h10 : 10 * 2 ^ μ1 * 2 ^ ρ ≤ 2 ^ Lstar := by
          calc 10 * 2 ^ μ1 * 2 ^ ρ ≤ 2 ^ 4 * 2 ^ μ1 * 2 ^ ρ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
            _ = 2 ^ (μ1 + ρ + 4) := by rw [← pow_add, ← pow_add]; congr 1; omega
            _ ≤ 2 ^ Lstar := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 10 * μ1 * 2 ^ μ1 * 2 ^ ρ = μ1 * (10 * 2 ^ μ1 * 2 ^ ρ) := by ring
          _ ≤ L * 2 ^ Lstar := Nat.mul_le_mul hμ1_L h10
      exact_mod_cast h1
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have hbr : 5 / 2 ^ ρ + 5 * (ρ : ℝ) / 2 ^ μ1 + 5 / M + 10 * (μ1 : ℝ) / K +
        10 * (μ1 : ℝ) * 2 ^ μ1 / 2 ^ Lstar ≤ 9 * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(ρ : ℝ)) by positivity]
    calc ((M : ℝ) * (K : ℝ)) * _ ≤ ((M : ℝ) * (K : ℝ)) * (9 * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = _ := by ring
  have hbad0 : ∑ m ∈ Ico M (2 * M), ∑ k ∈ Ioc K (2 * K), (if Lbad (k * m) then (1 : ℝ) else 0) ≤
      18 * (K : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    let ash1 : ℕ → ℤ := fun m => (((K + 1) * m : ℕ) : ℤ)
    let ash2 : ℕ → ℤ := fun m => (((K + 1) * m : ℕ) : ℤ) - n
    have hle : ∑ m ∈ Ico M (2 * M), ∑ k ∈ Ioc K (2 * K), (if Lbad (k * m) then (1 : ℝ) else 0) ≤
        ∑ m ∈ Ico M (2 * M), ∑ k ∈ Ioc K (2 * K),
          (if dn ((((k - (K + 1) : ℕ) : ℝ) * (m : ℝ) + (ash1 m : ℝ)) / 2 ^ μ1) ≤ (2 : ℝ)⁻¹ ^ ρ then (1 : ℝ) else 0) +
        ∑ m ∈ Ico M (2 * M), ∑ k ∈ Ioc K (2 * K),
          (if dn ((((k - (K + 1) : ℕ) : ℝ) * (m : ℝ) + (ash2 m : ℝ)) / 2 ^ μ1) ≤ (2 : ℝ)⁻¹ ^ ρ then (1 : ℝ) else 0) := by
      rw [← sum_add_distrib]; apply sum_le_sum; intro m _; rw [← sum_add_distrib]; apply sum_le_sum; intro k hk
      have hk1 : K + 1 ≤ k := by simp only [mem_Ioc] at hk; omega
      have h1 : (((k - (K + 1) : ℕ) : ℝ) * (m : ℝ) + (ash1 m : ℝ)) = ((k * m : ℕ) : ℝ) := by
        simp only [ash1]; push_cast [Nat.cast_sub hk1]; ring
      have h2 : (((k - (K + 1) : ℕ) : ℝ) * (m : ℝ) + (ash2 m : ℝ)) = (((k * m : ℕ) : ℤ) - n : ℝ) := by
        simp only [ash2]; push_cast [Nat.cast_sub hk1]; ring
      rw [h1, h2]; simp only [Lbad]; split_ifs with ha hb hc <;> try norm_num
      rcases ha with h | h <;> contradiction
    linarith [h17_one ash1, h17_one ash2]
  have hbad1 : ∑ m ∈ Ico M (2 * M), ∑ k ∈ Ioc K (2 * K), (if Lbad (k * m + m * d * r) then (1 : ℝ) else 0) ≤
      18 * (K : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    let ash1 : ℕ → ℤ := fun m => (((K + 1) * m + m * d * r : ℕ) : ℤ)
    let ash2 : ℕ → ℤ := fun m => (((K + 1) * m + m * d * r : ℕ) : ℤ) - n
    have hle : ∑ m ∈ Ico M (2 * M), ∑ k ∈ Ioc K (2 * K), (if Lbad (k * m + m * d * r) then (1 : ℝ) else 0) ≤
        ∑ m ∈ Ico M (2 * M), ∑ k ∈ Ioc K (2 * K),
          (if dn ((((k - (K + 1) : ℕ) : ℝ) * (m : ℝ) + (ash1 m : ℝ)) / 2 ^ μ1) ≤ (2 : ℝ)⁻¹ ^ ρ then (1 : ℝ) else 0) +
        ∑ m ∈ Ico M (2 * M), ∑ k ∈ Ioc K (2 * K),
          (if dn ((((k - (K + 1) : ℕ) : ℝ) * (m : ℝ) + (ash2 m : ℝ)) / 2 ^ μ1) ≤ (2 : ℝ)⁻¹ ^ ρ then (1 : ℝ) else 0) := by
      rw [← sum_add_distrib]; apply sum_le_sum; intro m _; rw [← sum_add_distrib]; apply sum_le_sum; intro k hk
      have hk1 : K + 1 ≤ k := by simp only [mem_Ioc] at hk; omega
      have h1 : (((k - (K + 1) : ℕ) : ℝ) * (m : ℝ) + (ash1 m : ℝ)) = ((k * m + m * d * r : ℕ) : ℝ) := by
        simp only [ash1]; push_cast [Nat.cast_sub hk1]; ring
      have h2 : (((k - (K + 1) : ℕ) : ℝ) * (m : ℝ) + (ash2 m : ℝ)) = (((k * m + m * d * r : ℕ) : ℤ) - n : ℝ) := by
        simp only [ash2]; push_cast [Nat.cast_sub hk1]; ring
      rw [h1, h2]; simp only [Lbad]; split_ifs with ha hb hc <;> try norm_num
      rcases ha with h | h <;> contradiction
    linarith [h17_one ash1, h17_one ash2]
  have h3ρ : (2 : ℝ) ^ (-(3 * (ρ : ℝ))) ≤ (2 : ℝ) ^ (-(ρ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [show (0 : ℝ) ≤ ρ by positivity])
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have h8 : 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) * (K : ℝ) * (M : ℝ) ≤
      8 * (K : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    have h1 : 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) ≤ 8 * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(ρ : ℝ)) by positivity]
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (K : ℝ) * (M : ℝ) by positivity)
    linarith
  linarith

end DigitSums.D8RowMidband8

#print axioms DigitSums.D8RowMidband8.parseval_norm_sq
#print axioms DigitSums.D8RowMidband8.sum_coef_mul_le_one
#print axioms DigitSums.D8RowMidband8.sum_two_pow_v2_IccZ_le
#print axioms DigitSums.D8RowMidband8.sum_digits_uniform_k0
#print axioms DigitSums.D8RowMidband8.sum_digits_uniform_m
#print axioms DigitSums.D8RowMidband8.sum_DII_midband_le
#print axioms DigitSums.D8RowMidband8.midband_step2
#print axioms DigitSums.D8RowMidband8.midband_step3
#print axioms DigitSums.D8RowMidband8.midband_step4
