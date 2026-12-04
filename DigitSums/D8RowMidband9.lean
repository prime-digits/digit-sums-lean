import Mathlib
import DigitSums.D8RowMidband8

/-!
# D8 Row 4 (`L003`, part 3): Stage 3 Step 5 (Parseval off-diagonal + unified diagonal) and
`midband_typeII_box` (Steps 1–6 assembly)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
Subsection `pv-sec-midband`, Theorem `pvmb-thm:midband`, Stage 3 (Subcases 2a and 2b).

Proves:
* `midband_unsmooth_diag_err`: diagonal unsmoothing `G1 * G0 → F1 * F0` in `L¹(ℤ/N₀)` for
  arbitrary `μ1`, costing `≤ 40 * 2^{-ρ}`.
* `midband_step5`: Stage 3 Step 5 using Parseval + Cauchy–Schwarz (`sum_coef_mul_le_one`) and
  `sum_two_pow_v2_IccZ_le` for `H ≠ 0` (zero Wiener-norm hypothesis needed!) and
  `sum_DII_midband_le` for `H = 0`, covering both Subcase 2a (`μ ≤ j0'`) and Subcase 2b (`j1' ≤ μ`).
* `midband_typeII_box`: full Stage 3 Type II bilinear box bound assembling `typeII_step1`,
  `midband_step2`, `midband_step3`, `midband_step4`, and `midband_step5` via fourth roots,
  unconditional (zero open hypotheses).
-/

set_option autoImplicit false

namespace DigitSums.D8RowMidband9

open Finset BigOperators ClassicalIneq
open DigitSums.D8Analytic DigitSums.D8Analytic5
open DigitSums.D8RowMidband DigitSums.D8RowMidband2 DigitSums.D8RowMidband7 DigitSums.D8RowMidband8
open DigitSums.D8RowB2b DigitSums.D8RowB2e DigitSums.D8RowB2g DigitSums.D8RowB2h
open DigitSums.D8RowB2j DigitSums.D8RowB2k DigitSums.D8RowB2l DigitSums.D8RowB2m DigitSums.D8RowB2o
open DigitSums.D8Windows2 DigitSums.D8Windows3

private abbrev conj (z : ℂ) : ℂ := starRingEnd ℂ z

private theorem eC_add_int (x : ℝ) (k : ℤ) : eC (x + (k : ℤ)) = eC x := by
  rw [eC_add]
  have hk : eC (k : ℤ) = 1 := by
    unfold eC; push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [hk, mul_one]

private def symRep (N0 h : ℕ) : ℤ :=
  if 2 * h ≤ N0 then (h : ℤ) else (h : ℤ) - (N0 : ℤ)

private theorem symRep_eq_mod (N0 h : ℕ) (hN0 : 1 ≤ N0) :
    (symRep N0 h : ℝ) / N0 = (h : ℝ) / N0 + (if 2 * h ≤ N0 then (0 : ℤ) else (-1 : ℤ)) := by
  unfold symRep
  by_cases hle : 2 * h ≤ N0
  · simp [hle]
  · simp only [hle, ↓reduceIte, Int.cast_sub, Int.cast_natCast, Int.cast_neg, Int.cast_one]
    have hN0ne : (N0 : ℝ) ≠ 0 := by positivity
    field_simp; ring

private theorem Ktil_symRep (N0 J h : ℕ) (hN0 : 1 ≤ N0) :
    Ktil N0 J (symRep N0 h) = Ktil N0 J (h : ℤ) := by
  unfold Ktil
  apply sum_congr rfl; intro t _
  congr 1
  have hN0ne : (N0 : ℝ) ≠ 0 := by positivity
  unfold symRep
  by_cases hle : 2 * h ≤ N0
  · simp [hle]
  · simp only [hle, ↓reduceIte, Int.cast_sub, Int.cast_natCast]
    have harg : -(((h : ℝ) - (N0 : ℝ)) * (t : ℝ)) / (N0 : ℝ) =
        -((h : ℝ) * (t : ℝ)) / (N0 : ℝ) + ((t : ℤ) : ℝ) := by
      push_cast; field_simp; ring
    rw [harg, eC_add_int]

private theorem symRep_abs_lt_twoJ (N0 J h : ℕ) (hN0 : 8 ≤ N0) (hJ1 : 1 ≤ J) (h4J : 4 * J < N0)
    (hh : h < N0) (hK : Ktil N0 J (h : ℤ) ≠ 0) :
    |symRep N0 h| < 2 * (J : ℤ) := by
  obtain ⟨-, -, -, hsupp, -⟩ := vdc_jackson_b N0 J hN0 hJ1 h4J
  have hKs : Ktil N0 J (symRep N0 h) ≠ 0 := by rwa [Ktil_symRep N0 J h (by omega)]
  have h2le : 2 * |symRep N0 h| ≤ (N0 : ℤ) := by
    unfold symRep
    split_ifs with hle
    · rw [abs_of_nonneg (by positivity)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  by_contra hge
  push Not at hge
  exact hKs (hsupp (symRep N0 h) hge h2le)

private theorem sum_filter_mod_decomp (Q0 K1 c d x : ℕ) (hQ0 : 1 ≤ Q0) (hK1 : 1 ≤ K1)
    (g : ℕ → ℂ) :
    ∃ tHi : ℕ → ℕ,
      (∀ k0, K1 + (if k0 = 0 then 1 else 0) ≤ tHi k0 ∧ tHi k0 ≤ 2 * K1 + (if k0 = 0 then 1 else 0)) ∧
      ∑ k ∈ (Ioc (Q0 * K1) (2 * (Q0 * K1))).filter (fun k => (k + c) * d ≤ x), g k =
        ∑ k0 ∈ range Q0, ∑ t ∈ Ico (K1 + (if k0 = 0 then 1 else 0)) (tHi k0), g (k0 + Q0 * t) := by
  classical
  let t0 : ℕ → ℕ := fun k0 => K1 + (if k0 = 0 then 1 else 0)
  let S : ℕ → Finset ℕ := fun k0 =>
    (Ico (t0 k0) (t0 k0 + K1)).filter (fun t => (k0 + Q0 * t + c) * d ≤ x)
  let tHi : ℕ → ℕ := fun k0 => t0 k0 + (S k0).card
  refine ⟨tHi, ?_, ?_⟩
  · intro k0
    have hcard : (S k0).card ≤ K1 := by
      calc (S k0).card ≤ (Ico (t0 k0) (t0 k0 + K1)).card := card_le_card (filter_subset _ _)
        _ = K1 := by rw [Nat.card_Ico]; omega
    constructor <;> dsimp only [tHi, t0] <;> omega
  · have hSeq : ∀ k0, S k0 = Ico (t0 k0) (tHi k0) := by
      intro k0
      have hdown : ∀ t1 t2, t0 k0 ≤ t1 → t1 ≤ t2 → t2 ∈ S k0 → t1 ∈ S k0 := by
        intro t1 t2 h1 h12 h2
        simp only [S, mem_filter, mem_Ico] at h2 ⊢
        refine ⟨⟨h1, by omega⟩, le_trans ?_ h2.2⟩
        exact Nat.mul_le_mul_right d (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left Q0 h12) k0) c)
      have hsub1 : S k0 ⊆ Ico (t0 k0) (tHi k0) := by
        intro t ht
        have ht0 : t0 k0 ≤ t := (mem_Ico.1 (mem_filter.1 ht).1).1
        have hinc : Ico (t0 k0) (t + 1) ⊆ S k0 := by
          intro k hk; rw [mem_Ico] at hk; exact hdown k t hk.1 (by omega) ht
        have hcard : t + 1 - t0 k0 ≤ (S k0).card := by
          have := card_le_card hinc; rw [Nat.card_Ico] at this; exact this
        rw [mem_Ico]; dsimp only [tHi]; omega
      exact eq_of_subset_of_card_le hsub1 (by rw [Nat.card_Ico]; dsimp only [tHi]; omega)
    change _ = ∑ k0 ∈ range Q0, ∑ t ∈ Ico (t0 k0) (tHi k0), g (k0 + Q0 * t)
    simp_rw [← hSeq]
    have hsig : ∑ k0 ∈ range Q0, ∑ t ∈ S k0, g (k0 + Q0 * t) = ∑ p ∈ (range Q0).sigma S, g (p.1 + Q0 * p.2) :=
      (Finset.sum_sigma (range Q0) S (fun p => g (p.1 + Q0 * p.2))).symm
    rw [hsig]
    refine Finset.sum_bij (fun k _ => ⟨k % Q0, k / Q0⟩) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_filter, mem_Ioc] at hk
      simp only [mem_sigma, mem_range, S, mem_filter, mem_Ico, t0]
      have hlt : k % Q0 < Q0 := Nat.mod_lt k (by omega)
      have hdiv : k % Q0 + Q0 * (k / Q0) = k := Nat.mod_add_div k Q0
      refine ⟨hlt, ⟨?_, ?_⟩, ?_⟩
      · by_cases h0 : k % Q0 = 0
        · simp only [h0, ↓reduceIte]; rw [h0, zero_add] at hdiv
          have : K1 < k / Q0 := by nlinarith
          omega
        · simp only [h0, ↓reduceIte]
          have : K1 ≤ k / Q0 := by nlinarith
          omega
      · by_cases h0 : k % Q0 = 0
        · simp only [h0, ↓reduceIte]; rw [h0, zero_add] at hdiv
          have : k / Q0 ≤ 2 * K1 := by nlinarith
          omega
        · simp only [h0, ↓reduceIte]
          have hpos : 1 ≤ k % Q0 := by omega
          have : k / Q0 < 2 * K1 := by nlinarith
          omega
      · rw [hdiv]; exact hk.2
    · intro k1 _ k2 _ heq
      have h1 : k1 % Q0 = k2 % Q0 := congrArg Sigma.fst heq
      have h2 : k1 / Q0 = k2 / Q0 := by simpa using congrArg Sigma.snd heq
      rw [← Nat.mod_add_div k1 Q0, ← Nat.mod_add_div k2 Q0, h1, h2]
    · intro p hp
      simp only [mem_sigma, mem_range, S, mem_filter, mem_Ico, t0] at hp
      refine ⟨p.1 + Q0 * p.2, ?_, ?_⟩
      · simp only [mem_filter, mem_Ioc]
        refine ⟨⟨?_, ?_⟩, hp.2.2⟩
        · by_cases h0 : p.1 = 0
          · simp only [h0, ↓reduceIte] at hp; rw [h0, zero_add]; nlinarith
          · simp only [h0, ↓reduceIte] at hp
            have : 1 ≤ p.1 := by omega
            nlinarith
        · by_cases h0 : p.1 = 0
          · simp only [h0, ↓reduceIte] at hp; rw [h0, zero_add]; nlinarith
          · simp only [h0, ↓reduceIte] at hp; nlinarith
      · ext
        · dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
        · dsimp only; rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hp.1, zero_add]
    · intro k _; dsimp only; rw [Nat.mod_add_div]

private theorem fourier_prod_mod_decomp (N0 Q0 q k0 m sft t0 tHi : ℕ)
    (hN0 : 1 ≤ N0) (hq : 1 ≤ q) (hQ0q : Q0 * q = N0)
    (G1 G0 : ℕ → ℂ)
    (hG1 : ∀ y, G1 y = ∑ h ∈ range N0, coef N0 G1 h * eC ((h : ℝ) * (y : ℝ) / N0))
    (hG0 : ∀ y, G0 y = ∑ h ∈ range N0, coef N0 G0 h * eC ((h : ℝ) * (y : ℝ) / N0)) :
    ∑ t ∈ Ico t0 tHi, G1 ((k0 + Q0 * t) * m + sft) * G0 ((k0 + Q0 * t) * m) =
      ∑ h1 ∈ range N0, ∑ h0 ∈ range N0,
        coef N0 G1 h1 * coef N0 G0 h0 *
          eC (((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + h0) * (k0 * m : ℕ)) / N0) *
          ∑ t ∈ Ico t0 tHi, eC ((((symRep N0 h1 + symRep N0 h0) * (m : ℤ) : ℤ) : ℝ) / q * (t : ℝ)) := by
  have hterm : ∀ t ∈ Ico t0 tHi,
      G1 ((k0 + Q0 * t) * m + sft) * G0 ((k0 + Q0 * t) * m) =
      ∑ h1 ∈ range N0, ∑ h0 ∈ range N0,
        coef N0 G1 h1 * coef N0 G0 h0 *
          eC (((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + h0) * (k0 * m : ℕ)) / N0) *
          eC ((((symRep N0 h1 + symRep N0 h0) * (m : ℤ) : ℤ) : ℝ) / q * (t : ℝ)) := by
    intro t _
    rw [hG1 _, hG0 _, sum_mul]
    apply sum_congr rfl; intro h1 _
    rw [mul_sum]
    apply sum_congr rfl; intro h0 _
    have he : eC ((h1 : ℝ) * (((k0 + Q0 * t) * m + sft : ℕ) : ℝ) / N0) *
        eC ((h0 : ℝ) * (((k0 + Q0 * t) * m : ℕ) : ℝ) / N0) =
        eC (((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + h0) * (k0 * m : ℕ)) / N0) *
        eC ((((symRep N0 h1 + symRep N0 h0) * (m : ℤ) : ℤ) : ℝ) / q * (t : ℝ)) := by
      rw [← eC_add, ← eC_add]
      have hQ0qR : (Q0 : ℝ) * (q : ℝ) = (N0 : ℝ) := by exact_mod_cast hQ0q
      have hqne : (q : ℝ) ≠ 0 := by positivity
      have hN0ne : (N0 : ℝ) ≠ 0 := by positivity
      have hsr1 := symRep_eq_mod N0 h1 hN0
      have hsr0 := symRep_eq_mod N0 h0 hN0
      set k1 : ℤ := if 2 * h1 ≤ N0 then 0 else -1
      set k0z : ℤ := if 2 * h0 ≤ N0 then 0 else -1
      have hs1 : (symRep N0 h1 : ℝ) = (h1 : ℝ) + (k1 : ℝ) * (N0 : ℝ) := by
        have := congrArg (· * (N0 : ℝ)) hsr1; field_simp at this; linarith
      have hs0 : (symRep N0 h0 : ℝ) = (h0 : ℝ) + (k0z : ℝ) * (N0 : ℝ) := by
        have := congrArg (· * (N0 : ℝ)) hsr0; field_simp at this; linarith
      have hdiff : ((h1 : ℝ) * (((k0 + Q0 * t) * m + sft : ℕ) : ℝ) / N0 +
          (h0 : ℝ) * (((k0 + Q0 * t) * m : ℕ) : ℝ) / N0) =
          (((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + h0) * (k0 * m : ℕ)) / N0 +
          (((symRep N0 h1 + symRep N0 h0) * (m : ℤ) : ℤ) : ℝ) / q * (t : ℝ)) +
          ((-(k1 + k0z) * (Q0 : ℤ) * (m : ℤ) * (t : ℤ) : ℤ) : ℝ) := by
        have hQ0ne : (Q0 : ℝ) ≠ 0 := by
          have : 0 < Q0 := by nlinarith
          positivity
        push_cast; rw [hs1, hs0, ← hQ0qR]; field_simp; ring
      rw [hdiff, eC_add_int]
    calc coef N0 G1 h1 * eC ((h1 : ℝ) * (((k0 + Q0 * t) * m + sft : ℕ) : ℝ) / N0) *
          (coef N0 G0 h0 * eC ((h0 : ℝ) * (((k0 + Q0 * t) * m : ℕ) : ℝ) / N0))
        = coef N0 G1 h1 * coef N0 G0 h0 *
          (eC ((h1 : ℝ) * (((k0 + Q0 * t) * m + sft : ℕ) : ℝ) / N0) *
           eC ((h0 : ℝ) * (((k0 + Q0 * t) * m : ℕ) : ℝ) / N0)) := by ring
      _ = _ := by rw [he]; ring
  rw [sum_congr rfl hterm, sum_comm]
  apply sum_congr rfl; intro h1 _
  rw [sum_comm]
  apply sum_congr rfl; intro h0 _
  rw [← mul_sum]

private theorem fourier_diag_offdiag_split (N0 Q0 q k0 m sft t0 tHi : ℕ)
    (hN0 : 1 ≤ N0) (hq : 1 ≤ q) (hQ0q : Q0 * q = N0)
    (G1 G0 : ℕ → ℂ) :
    ∑ h1 ∈ range N0, ∑ h0 ∈ range N0,
      coef N0 G1 h1 * coef N0 G0 h0 *
        eC (((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + h0) * (k0 * m : ℕ)) / N0) *
        ∑ t ∈ Ico t0 tHi, eC ((((symRep N0 h1 + symRep N0 h0) * (m : ℤ) : ℤ) : ℝ) / q * (t : ℝ)) =
    ((tHi - t0 : ℕ) : ℂ) *
      ((1 / (N0 : ℂ)) * ∑ y ∈ range N0, G1 ((y + sft) % N0) * G0 y) +
    ∑ h1 ∈ range N0, ∑ h0 ∈ range N0,
      if h0 = (N0 - h1) % N0 then 0 else
      coef N0 G1 h1 * coef N0 G0 h0 *
        eC (((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + h0) * (k0 * m : ℕ)) / N0) *
        ∑ t ∈ Ico t0 tHi, eC ((((symRep N0 h1 + symRep N0 h0) * (m : ℤ) : ℤ) : ℝ) / q * (t : ℝ)) := by
  rw [← parseval_shift N0 hN0 G0 G1 sft, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro h1 hh1
  have hh1lt : h1 < N0 := mem_range.1 hh1
  have hmem : (N0 - h1) % N0 ∈ range N0 := mem_range.2 (Nat.mod_lt _ (by omega))
  rw [← add_sum_erase _ _ hmem]
  have hrest : ∑ h0 ∈ range N0,
        (if h0 = (N0 - h1) % N0 then (0 : ℂ) else
          coef N0 G1 h1 * coef N0 G0 h0 *
            eC (((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + h0) * (k0 * m : ℕ)) / N0) *
            ∑ t ∈ Ico t0 tHi, eC ((((symRep N0 h1 + symRep N0 h0) * (m : ℤ) : ℤ) : ℝ) / q * (t : ℝ))) =
      ∑ h0 ∈ (range N0).erase ((N0 - h1) % N0),
        coef N0 G1 h1 * coef N0 G0 h0 *
          eC (((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + h0) * (k0 * m : ℕ)) / N0) *
          ∑ t ∈ Ico t0 tHi, eC ((((symRep N0 h1 + symRep N0 h0) * (m : ℤ) : ℤ) : ℝ) / q * (t : ℝ)) := by
    rw [← add_sum_erase _ _ hmem]; simp only [↓reduceIte, zero_add]
    apply sum_congr rfl; intro h0 hh0
    have hne : h0 ≠ (N0 - h1) % N0 := ne_of_mem_erase hh0
    simp only [hne, ↓reduceIte]
  rw [hrest]; congr 1
  have hdvd : (N0 : ℤ) ∣ ((h1 : ℤ) + ((N0 - h1) % N0 : ℕ)) := by
    by_cases h0 : h1 = 0
    · subst h0; simp
    · rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨1, by omega⟩
  obtain ⟨kz, hkz⟩ := hdvd
  have he1 : eC (((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + ((N0 - h1) % N0 : ℕ)) * (k0 * m : ℕ)) / N0) =
      eC ((h1 : ℝ) * (sft : ℕ) / N0) := by
    have hkzR : ((h1 : ℝ) + ((N0 - h1) % N0 : ℕ)) = (N0 : ℝ) * (kz : ℝ) := by
      have h1' : (((h1 : ℤ) + ((N0 - h1) % N0 : ℕ) : ℤ) : ℝ) = (((N0 : ℤ) * kz : ℤ) : ℝ) := by exact_mod_cast hkz
      push_cast at h1'; exact h1'
    have hN0ne : (N0 : ℝ) ≠ 0 := by positivity
    have harg : ((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + ((N0 - h1) % N0 : ℕ)) * (k0 * m : ℕ)) / N0 =
        (h1 : ℝ) * (sft : ℕ) / N0 + ((kz * (k0 * m : ℕ) : ℤ) : ℝ) := by
      rw [hkzR]; push_cast; field_simp
    rw [harg, eC_add_int]
  have he2 : ∀ t ∈ Ico t0 tHi,
      eC ((((symRep N0 h1 + symRep N0 ((N0 - h1) % N0)) * (m : ℤ) : ℤ) : ℝ) / q * (t : ℝ)) = 1 := by
    intro t _
    have hq_dvd : (q : ℤ) ∣ (symRep N0 h1 + symRep N0 ((N0 - h1) % N0)) := by
      have hN0_dvd : (N0 : ℤ) ∣ (symRep N0 h1 + symRep N0 ((N0 - h1) % N0)) := by
        have h1' : (N0 : ℤ) ∣ (symRep N0 h1 - (h1 : ℤ)) := by
          unfold symRep; split_ifs <;> [exact ⟨0, by ring⟩; exact ⟨-1, by ring⟩]
        have h2' : (N0 : ℤ) ∣ (symRep N0 ((N0 - h1) % N0) - (((N0 - h1) % N0 : ℕ) : ℤ)) := by
          unfold symRep; split_ifs <;> [exact ⟨0, by ring⟩; exact ⟨-1, by ring⟩]
        have hsum := dvd_add (dvd_add h1' h2') ⟨kz, hkz⟩
        have heq : (symRep N0 h1 - (h1 : ℤ)) + (symRep N0 ((N0 - h1) % N0) - (((N0 - h1) % N0 : ℕ) : ℤ)) +
            ((h1 : ℤ) + (((N0 - h1) % N0 : ℕ) : ℤ)) = symRep N0 h1 + symRep N0 ((N0 - h1) % N0) := by ring
        rwa [heq] at hsum
      exact dvd_trans ⟨(Q0 : ℤ), by rw [← hQ0q]; push_cast; ring⟩ hN0_dvd
    obtain ⟨kt, hkt⟩ := hq_dvd
    have hqne : (q : ℝ) ≠ 0 := by positivity
    have harg : ((((symRep N0 h1 + symRep N0 ((N0 - h1) % N0)) * (m : ℤ) : ℤ) : ℝ) / q * (t : ℝ)) =
        (0 : ℝ) + ((kt * (m : ℤ) * (t : ℤ) : ℤ) : ℝ) := by
      have hktR : ((symRep N0 h1 + symRep N0 ((N0 - h1) % N0) : ℤ) : ℝ) = (q : ℝ) * (kt : ℝ) := by
        exact_mod_cast hkt
      push_cast at hktR ⊢; rw [hktR]; field_simp; ring
    rw [harg, eC_add_int]; simp [eC]
  rw [he1, sum_congr rfl he2, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]; ring

private theorem norm_geom_sum_Ico_nat_le_card (t0 tHi : ℕ) (_ht : t0 ≤ tHi) (θ : ℝ) :
    ‖∑ t ∈ Ico t0 tHi, eC (θ * (t : ℝ))‖ ≤ ((tHi - t0 : ℕ) : ℝ) := by
  calc ‖∑ t ∈ Ico t0 tHi, eC (θ * (t : ℝ))‖
      ≤ ∑ t ∈ Ico t0 tHi, ‖eC (θ * (t : ℝ))‖ := norm_sum_le _ _
    _ = ∑ _t ∈ Ico t0 tHi, (1 : ℝ) := by apply sum_congr rfl; intro t _; exact norm_eC _
    _ = ((tHi - t0 : ℕ) : ℝ) := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]

private theorem norm_geom_sum_Ico_nat_le_inv_dn (t0 tHi : ℕ) (ht : t0 ≤ tHi) (θ : ℝ) (hdn : 0 < dn θ) :
    ‖∑ t ∈ Ico t0 tHi, eC (θ * (t : ℝ))‖ ≤ 1 / (2 * dn θ) := by
  have heq : ∑ t ∈ Ico t0 tHi, eC (θ * (t : ℝ)) =
      ∑ k ∈ Ico (t0 : ℤ) ((t0 : ℤ) + ((tHi - t0 : ℕ) : ℤ)), eC ((k : ℝ) * θ) := by
    refine Finset.sum_bij (fun t _ => (t : ℤ)) ?_ ?_ ?_ ?_
    · intro t ht'; simp only [mem_Ico] at ht' ⊢; omega
    · intro t1 _ t2 _ h; exact_mod_cast h
    · intro k hk; simp only [mem_Ico] at hk
      refine ⟨k.toNat, ?_, Int.toNat_of_nonneg (by omega)⟩
      simp only [mem_Ico]; omega
    · intro t _; push_cast; rw [mul_comm]
  rw [heq]
  exact norm_geom_sum_Ico_le_inv_dn (t0 : ℤ) (tHi - t0) θ hdn

/-! ## Part 1: Generalized diagonal unsmoothing (`midband_unsmooth_diag_err`) -/

/-- Unsmoothing the diagonal average `G1 * G0 → F1 * F0` in `L¹(ℤ/N₀)` for arbitrary `μ1`
satisfying `2 * ρ + 2 ≤ μ1 ≤ μ2` and `μ2 + 2 * ρ + 1 < 2 * μ1`, costing `≤ 40 * 2^{-ρ}`. -/
theorem midband_unsmooth_diag_err (n ρ μ1 μ2 d r s m k0 : ℕ)
    (hρ : 24 ≤ ρ) (hμ1_ge : ρ + 2 ≤ μ1) (hμ1_le : μ1 ≤ μ2) (h4J_lt : μ2 + 2 * ρ + 1 < μ1 + μ1) :
    let N0 : ℕ := 2 ^ μ2
    let Q0 := 2 ^ (μ2 - μ1)
    let J := Q0 * 2 ^ (2 * ρ - 1)
    let F0 := Fw n μ1 μ2 ((s : ℤ) * (k0 : ℕ))
    let F1 := Fw n μ1 μ2 ((s : ℤ) * ((k0 : ℕ) + (d * r : ℕ)))
    ‖(1 / (N0 : ℂ)) * ∑ y ∈ range N0,
        conv_KJ N0 J F1 ((y + m * d * r) % N0) * conv_KJ N0 J F0 y -
      DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ ≤
      40 * (2 : ℝ) ^ (-(ρ : ℝ)) := by
  intro N0 Q0 J F0 F1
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
  rw [← diag_Fw_eq_DII n μ1 μ2 s k0 d r m (by omega) hμ1_le]
  have hcast : ((1 / (2 ^ μ2 : ℕ) : ℝ) : ℂ) = (1 / (N0 : ℂ)) := by simp [N0]
  rw [hcast, ← mul_sub, ← sum_sub_distrib, norm_mul]
  have hnormN : ‖(1 / (N0 : ℂ))‖ = 1 / (N0 : ℝ) := by simp
  rw [hnormN]
  set Lbad : ℕ → Prop := fun y =>
    dn ((y : ℝ) / 2 ^ μ1) ≤ (2 : ℝ)⁻¹ ^ ρ ∨ dn (((y : ℤ) - n : ℝ) / 2 ^ μ1) ≤ (2 : ℝ)⁻¹ ^ ρ
  classical
  have hpt : ∀ (c : ℤ) (y : ℕ), ¬ Lbad y →
      ‖conv_KJ N0 J (Fw n μ1 μ2 c) y - Fw n μ1 μ2 c y‖ ≤ 4 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := by
    intro c y hnb
    have h1 : (2 : ℝ)⁻¹ ^ ρ < dn ((y : ℝ) / 2 ^ μ1) := by by_contra hle; push Not at hle; exact hnb (Or.inl hle)
    have h2 : (2 : ℝ)⁻¹ ^ ρ < dn (((y : ℤ) - n : ℝ) / 2 ^ μ1) := by by_contra hle; push Not at hle; exact hnb (Or.inr hle)
    rw [← Fw_periodic n μ1 μ2 c y]
    exact (conv_KJ_approx N0 J T hN0_8 hJ1 h4J hT2 h2TN (Fw n μ1 μ2 c)
      (fun u _ => Fw_norm_le_one n μ1 μ2 c u) y (fun t ht htT =>
        Fw_const_near n μ1 μ2 ρ hμ1_le (by omega) (by omega) c y h1 h2 t (mem_range.1 ht) htT)).trans htail_le
  have hsum_err : ‖∑ y ∈ range N0,
        (conv_KJ N0 J F1 ((y + m * d * r) % N0) * conv_KJ N0 J F0 y - F1 ((y + m * d * r) % N0) * F0 y)‖ ≤
      8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) * (N0 : ℝ) +
      2 * (((range N0).filter Lbad).card : ℝ) +
      2 * (((range N0).filter (fun y => Lbad ((y + m * d * r) % N0))).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ y ∈ range N0,
            (8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) +
              (if Lbad y then (2 : ℝ) else 0) +
              (if Lbad ((y + m * d * r) % N0) then (2 : ℝ) else 0)) := by
          apply sum_le_sum; intro y _
          have hF1 : ‖F1 ((y + m * d * r) % N0)‖ ≤ 1 := Fw_norm_le_one _ _ _ _ _
          have hF0 : ‖F0 y‖ ≤ 1 := Fw_norm_le_one _ _ _ _ _
          have hG1 : ‖conv_KJ N0 J F1 ((y + m * d * r) % N0)‖ ≤ 1 :=
            conv_KJ_norm_le_one N0 J hN0_8 hJ1 h4J F1 (fun u _ => Fw_norm_le_one _ _ _ _ _) _
          have hG0 : ‖conv_KJ N0 J F0 y‖ ≤ 1 :=
            conv_KJ_norm_le_one N0 J hN0_8 hJ1 h4J F0 (fun u _ => Fw_norm_le_one _ _ _ _ _) _
          by_cases hb0 : Lbad y
          · simp only [hb0, ↓reduceIte]
            have h2 : ‖conv_KJ N0 J F1 ((y + m * d * r) % N0) * conv_KJ N0 J F0 y - F1 ((y + m * d * r) % N0) * F0 y‖ ≤ 2 := by
              refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
              nlinarith [norm_nonneg (conv_KJ N0 J F1 ((y + m * d * r) % N0)),
                norm_nonneg (conv_KJ N0 J F0 y), norm_nonneg (F1 ((y + m * d * r) % N0)), norm_nonneg (F0 y)]
            linarith [show 0 ≤ 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) by positivity,
              show 0 ≤ (if Lbad ((y + m * d * r) % N0) then (2 : ℝ) else 0) by split_ifs <;> norm_num]
          · by_cases hb1 : Lbad ((y + m * d * r) % N0)
            · simp only [hb0, hb1, ↓reduceIte]
              have h2 : ‖conv_KJ N0 J F1 ((y + m * d * r) % N0) * conv_KJ N0 J F0 y - F1 ((y + m * d * r) % N0) * F0 y‖ ≤ 2 := by
                refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
                nlinarith [norm_nonneg (conv_KJ N0 J F1 ((y + m * d * r) % N0)),
                  norm_nonneg (conv_KJ N0 J F0 y), norm_nonneg (F1 ((y + m * d * r) % N0)), norm_nonneg (F0 y)]
              linarith [show 0 ≤ 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) by positivity]
            · simp only [hb0, hb1, ↓reduceIte, add_zero]
              have he1 := hpt ((s : ℤ) * ((k0 : ℕ) + (d * r : ℕ))) ((y + m * d * r) % N0) hb1
              have he0 := hpt ((s : ℤ) * (k0 : ℕ)) y hb0
              rw [show conv_KJ N0 J F1 ((y + m * d * r) % N0) * conv_KJ N0 J F0 y - F1 ((y + m * d * r) % N0) * F0 y =
                (conv_KJ N0 J F1 ((y + m * d * r) % N0) - F1 ((y + m * d * r) % N0)) * conv_KJ N0 J F0 y +
                F1 ((y + m * d * r) % N0) * (conv_KJ N0 J F0 y - F0 y) by ring]
              refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
              linarith [(mul_le_of_le_one_right (norm_nonneg _) hG0).trans he1,
                (mul_le_of_le_one_left (norm_nonneg _) hF1).trans he0]
      _ = 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) * (N0 : ℝ) +
          2 * (((range N0).filter Lbad).card : ℝ) +
          2 * (((range N0).filter (fun y => Lbad ((y + m * d * r) % N0))).card : ℝ) := by
          simp_rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_ite, sum_const_zero, add_zero,
            sum_const, nsmul_eq_mul]; ring
  have hcard_Lbad : (((range N0).filter Lbad).card : ℝ) ≤ 8 * (N0 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    have hunion : (range N0).filter Lbad ⊆
        (range N0).filter (fun y : ℕ => dn (((y : ℤ) - (0 : ℤ) : ℝ) / 2 ^ μ1) ≤ (2 : ℝ)⁻¹ ^ ρ) ∪
        (range N0).filter (fun y : ℕ => dn (((y : ℤ) - (n : ℤ) : ℝ) / 2 ^ μ1) ≤ (2 : ℝ)⁻¹ ^ ρ) := by
      intro y hy; simp only [mem_filter, mem_union, Lbad] at hy ⊢
      rcases hy.2 with h1 | h2
      · left; exact ⟨hy.1, by simpa using h1⟩
      · right; exact ⟨hy.1, h2⟩
    have hle : (((range N0).filter Lbad).card : ℝ) ≤
        (((range N0).filter (fun y : ℕ => dn (((y : ℤ) - (0 : ℤ) : ℝ) / 2 ^ μ1) ≤ (2 : ℝ)⁻¹ ^ ρ)).card : ℝ) +
        (((range N0).filter (fun y : ℕ => dn (((y : ℤ) - (n : ℤ) : ℝ) / 2 ^ μ1) ≤ (2 : ℝ)⁻¹ ^ ρ)).card : ℝ) := by
      exact_mod_cast (card_le_card hunion).trans (card_union_le _ _)
    have h0 := card_Lbad_shift_le μ1 μ2 ρ (by omega) hμ1_ge hμ1_le 0
    have hn := card_Lbad_shift_le μ1 μ2 ρ (by omega) hμ1_ge hμ1_le n
    have hN0R : (N0 : ℝ) = (2 : ℝ) ^ μ2 := by simp [N0]
    rw [hN0R]; linarith
  have hcard_shift : ((range N0).filter (fun y => Lbad ((y + m * d * r) % N0))).card =
      ((range N0).filter Lbad).card := by
    apply Finset.card_bij (fun y _ => (y + m * d * r) % N0)
    · intro y hy; simp only [mem_filter, mem_range] at hy ⊢; exact ⟨Nat.mod_lt _ (by positivity), hy.2⟩
    · intro y1 hy1 y2 hy2 heq; simp only [mem_filter, mem_range] at hy1 hy2
      have hZ : (((y1 + m * d * r : ℕ) : ℤ) % (N0 : ℤ)) = (((y2 + m * d * r : ℕ) : ℤ) % (N0 : ℤ)) := by exact_mod_cast heq
      have hdvd : (N0 : ℤ) ∣ ((y1 : ℤ) - (y2 : ℤ)) := by
        have := Int.dvd_iff_emod_eq_zero.2 (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hZ)
        simpa [show ((y1 + m * d * r : ℕ) : ℤ) - ((y2 + m * d * r : ℕ) : ℤ) = (y1 : ℤ) - (y2 : ℤ) by push_cast; ring] using this
      have hzero := Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.1 hdvd) (by omega); omega
    · intro z hz; simp only [mem_filter, mem_range] at hz
      have hback : ((z + N0 - (m * d * r) % N0) % N0 + m * d * r) % N0 = z := by
        have hlt : (m * d * r) % N0 < N0 := Nat.mod_lt _ (by positivity)
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_add_mod,
          show z + N0 - (m * d * r) % N0 + (m * d * r) % N0 = z + N0 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hz.1]
      exact ⟨(z + N0 - (m * d * r) % N0) % N0, by simp only [mem_filter, mem_range]; exact ⟨Nat.mod_lt _ (by positivity), by rw [hback]; exact hz.2⟩, hback⟩
  have h3ρ : (2 : ℝ) ^ (-(3 * (ρ : ℝ))) ≤ (2 : ℝ) ^ (-(ρ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [show (0 : ℝ) ≤ ρ by positivity])
  calc (1 / (N0 : ℝ)) * ‖∑ y ∈ range N0,
          (conv_KJ N0 J F1 ((y + m * d * r) % N0) * conv_KJ N0 J F0 y - F1 ((y + m * d * r) % N0) * F0 y)‖
      ≤ (1 / (N0 : ℝ)) * (8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) * (N0 : ℝ) +
          2 * (((range N0).filter Lbad).card : ℝ) +
          2 * (((range N0).filter (fun y => Lbad ((y + m * d * r) % N0))).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_err (by positivity)
    _ ≤ (1 / (N0 : ℝ)) * (8 * (2 : ℝ) ^ (-(ρ : ℝ)) * (N0 : ℝ) +
          2 * (8 * (N0 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) +
          2 * (8 * (N0 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); rw [hcard_shift]
        nlinarith [show (0 : ℝ) ≤ N0 by positivity]
    _ = 40 * (2 : ℝ) ^ (-(ρ : ℝ)) := by
        have hN0ne : (N0 : ℝ) ≠ 0 := by positivity
        field_simp; ring

/-! ## Part 2: Stage 3 Step 5 (Parseval off-diagonal + unified diagonal) -/

private theorem midband_step5_offdiag (L ρ μ1 μ2 K1 M s : ℕ) (G1 G0 : ℕ → ℂ)
    (hN0_8 : 8 ≤ 2 ^ μ2) (hJ1 : 1 ≤ 2 ^ (μ2 - μ1) * 2 ^ (2 * ρ - 1))
    (_h4J_eq : 4 * (2 ^ (μ2 - μ1) * 2 ^ (2 * ρ - 1)) = 2 ^ (μ2 - μ1 + 2 * ρ + 1))
    (h4J : 4 * (2 ^ (μ2 - μ1) * 2 ^ (2 * ρ - 1)) < 2 ^ μ2)
    (h4J_lt_q : 4 * (2 ^ (μ2 - μ1) * 2 ^ (2 * ρ - 1)) < 2 ^ μ1)
    (hNm_ge : 2 ^ μ1 ≤ M - 2 ^ μ1 * s)
    (hlog4J : ((Nat.log 2 (4 * (2 ^ (μ2 - μ1) * 2 ^ (2 * ρ - 1))) + 1 : ℕ) : ℝ) ≤ (L : ℝ))
    (hμ1L : (μ1 : ℝ) ≤ (L : ℝ))
    (hJ_over_q : ((2 ^ (μ2 - μ1) * 2 ^ (2 * ρ - 1) : ℕ) : ℝ) / ((2 ^ μ1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-(ρ : ℝ)))
    (hJ_over_K1 : ((2 ^ (μ2 - μ1) * 2 ^ (2 * ρ - 1) : ℕ) : ℝ) / (K1 : ℝ) ≤ (2 : ℝ) ^ (-(ρ : ℝ)))
    (hK1_pos : 1 ≤ K1)
    (hG1_le : ∀ y ∈ range (2 ^ μ2), ‖G1 y‖ ≤ 1)
    (hG0_le : ∀ y ∈ range (2 ^ μ2), ‖G0 y‖ ≤ 1) :
    let N0 := 2 ^ μ2
    let q := 2 ^ μ1
    let J := 2 ^ (μ2 - μ1) * 2 ^ (2 * ρ - 1)
    ∑ m ∈ Ioc M (2 * M - q * s), ∑ h1 ∈ range N0, ∑ h0 ∈ range N0,
      (if h0 = (N0 - h1) % N0 ∨ Ktil N0 J h1 = 0 ∨ Ktil N0 J h0 = 0 then (0 : ℝ)
       else ‖coef N0 G1 h1 * coef N0 G0 h0‖ *
         (if (q : ℤ) ∣ (symRep N0 h1 + symRep N0 h0) * (m : ℤ) then (K1 : ℝ)
          else min (K1 : ℝ) (1 / (2 * dn ((((symRep N0 h1 + symRep N0 h0) * (m : ℤ) : ℤ) : ℝ) / q))))) ≤
      32 * (K1 : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
  intro N0 q J
  classical
  let odTerm : ℕ → ℕ → ℕ → ℝ := fun m h1 h0 =>
    if h0 = (N0 - h1) % N0 ∨ Ktil N0 J h1 = 0 ∨ Ktil N0 J h0 = 0 then 0
    else ‖coef N0 G1 h1 * coef N0 G0 h0‖ *
      (if (q : ℤ) ∣ (symRep N0 h1 + symRep N0 h0) * (m : ℤ) then (K1 : ℝ)
       else min (K1 : ℝ) (1 / (2 * dn ((((symRep N0 h1 + symRep N0 h0) * (m : ℤ) : ℤ) : ℝ) / q))))
  change ∑ m ∈ Ioc M (2 * M - q * s), ∑ h1 ∈ range N0, ∑ h0 ∈ range N0, odTerm m h1 h0 ≤ _
  set Hset : Finset ℤ := (Icc (-(4 * J : ℤ)) (4 * J : ℤ)).filter (· ≠ 0)
  set Pgood : Finset (ℕ × ℕ) :=
    (range N0 ×ˢ range N0).filter (fun p =>
      ¬ (p.2 = (N0 - p.1) % N0 ∨ Ktil N0 J p.1 = 0 ∨ Ktil N0 J p.2 = 0))
  have hrew_P : ∑ m ∈ Ioc M (2 * M - q * s), ∑ h1 ∈ range N0, ∑ h0 ∈ range N0, odTerm m h1 h0 =
      ∑ p ∈ Pgood, ∑ m ∈ Ioc M (2 * M - q * s), odTerm m p.1 p.2 := by
    rw [sum_comm]
    have h1 : ∀ h1 ∈ range N0, ∑ m ∈ Ioc M (2 * M - q * s), ∑ h0 ∈ range N0, odTerm m h1 h0 =
        ∑ h0 ∈ range N0, ∑ m ∈ Ioc M (2 * M - q * s), odTerm m h1 h0 := fun _ _ => sum_comm
    rw [sum_congr rfl h1, ← sum_product']
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro p hp hnot
    simp only [Pgood, mem_filter] at hnot
    have hskip : p.2 = (N0 - p.1) % N0 ∨ Ktil N0 J p.1 = 0 ∨ Ktil N0 J p.2 = 0 := by
      by_contra hc; exact hnot ⟨hp, hc⟩
    simp [odTerm, hskip]
  rw [hrew_P]
  have hmaps : ∀ p ∈ Pgood, symRep N0 p.1 + symRep N0 p.2 ∈ Hset := by
    intro p hp
    simp only [Pgood, mem_filter, mem_product, mem_range] at hp
    push Not at hp
    obtain ⟨⟨hp1, hp2⟩, hdiag, hK1, hK0⟩ := hp
    set H : ℤ := symRep N0 p.1 + symRep N0 p.2
    have h1' := symRep_abs_lt_twoJ N0 J p.1 hN0_8 hJ1 h4J hp1 hK1
    have h0' := symRep_abs_lt_twoJ N0 J p.2 hN0_8 hJ1 h4J hp2 hK0
    have htri : |H| ≤ 4 * (J : ℤ) := by
      have := abs_add_le (symRep N0 p.1) (symRep N0 p.2); linarith
    have hne0 : H ≠ 0 := by
      intro hH0
      have hdvdN : (N0 : ℤ) ∣ ((p.1 : ℤ) + (p.2 : ℤ)) := by
        have ha : (N0 : ℤ) ∣ ((p.1 : ℤ) - symRep N0 p.1) := by
          unfold symRep; split_ifs <;> [exact ⟨0, by ring⟩; exact ⟨1, by ring⟩]
        have hb : (N0 : ℤ) ∣ ((p.2 : ℤ) - symRep N0 p.2) := by
          unfold symRep; split_ifs <;> [exact ⟨0, by ring⟩; exact ⟨1, by ring⟩]
        have hs := dvd_add ha hb
        have : ((p.1 : ℤ) - symRep N0 p.1) + ((p.2 : ℤ) - symRep N0 p.2) = (p.1 : ℤ) + (p.2 : ℤ) := by
          dsimp only [H] at hH0; linarith
        rwa [this] at hs
      obtain ⟨k, hk⟩ := hdvdN
      have hN0pos : (0 : ℤ) < (N0 : ℤ) := by omega
      have hk0 : 0 ≤ k := by nlinarith
      have hk1 : k ≤ 1 := by nlinarith
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · apply hdiag; have : p.1 = 0 ∧ p.2 = 0 := by omega
        rcases this with ⟨h10, h20⟩; rw [h10, h20]; simp
      · apply hdiag; have : p.1 ≠ 0 := by omega
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [Hset, mem_filter, mem_Icc]
    exact ⟨abs_le.1 htri, hne0⟩
  have hp_le : ∀ p ∈ Pgood,
      ∑ m ∈ Ioc M (2 * M - q * s), odTerm m p.1 p.2 ≤
        ‖coef N0 G1 p.1 * coef N0 G0 p.2‖ *
          (2 * (M : ℝ) * ((K1 : ℝ) * (2 : ℝ) ^ ((symRep N0 p.1 + symRep N0 p.2).natAbs.factorization 2) / 2 ^ μ1 + (μ1 : ℝ))) := by
    intro p hp
    have hHmem := hmaps p hp
    simp only [Hset, mem_filter, mem_Icc] at hHmem
    simp only [Pgood, mem_filter, mem_product, mem_range] at hp
    push Not at hp
    obtain ⟨⟨_, _⟩, hdiag, hK1, hK0⟩ := hp
    simp only [odTerm, hdiag, hK1, hK0, or_self, ↓reduceIte, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    set H : ℤ := symRep N0 p.1 + symRep N0 p.2
    have hH1 : 0 < |H| := abs_pos.2 hHmem.2
    have hH2 : |H| < (2 : ℤ) ^ μ1 := by
      have h1 : |H| ≤ 4 * (J : ℤ) := abs_le.2 hHmem.1
      have h2 : (4 * (J : ℤ)) < (2 : ℤ) ^ μ1 := by exact_mod_cast h4J_lt_q
      linarith
    have hreidx : ∑ m ∈ Ioc M (2 * M - q * s),
          (if (q : ℤ) ∣ H * (m : ℤ) then (K1 : ℝ)
           else min (K1 : ℝ) (1 / (2 * dn (((H * (m : ℤ) : ℤ) : ℝ) / q)))) =
        ∑ mz ∈ Ico ((M + 1 : ℕ) : ℤ) (((M + 1 : ℕ) : ℤ) + ((M - q * s : ℕ) : ℤ)),
          (if ((2 : ℤ) ^ μ1) ∣ H * mz then (K1 : ℝ)
           else min (K1 : ℝ) (1 / (2 * dn ((H * mz : ℝ) / 2 ^ μ1)))) := by
      refine Finset.sum_bij (fun m _ => (m : ℤ)) ?_ ?_ ?_ ?_
      · intro m hm; simp only [mem_Ioc, mem_Ico] at hm ⊢; omega
      · intro m1 _ m2 _ heq; exact_mod_cast heq
      · intro mz hmz; simp only [mem_Ico] at hmz
        exact ⟨mz.toNat, mem_Ioc.2 ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
      · intro m _
        have hqZ : (q : ℤ) = (2 : ℤ) ^ μ1 := by simp [q]
        have hqR : (q : ℝ) = (2 : ℝ) ^ μ1 := by simp [q]
        simp only [hqZ, hqR, Int.cast_mul, Int.cast_natCast]
    rw [hreidx]
    refine (lemma_OD_first μ1 H hH1 hH2 ((M + 1 : ℕ) : ℤ) (M - q * s) hNm_ge (K1 : ℝ) (by positivity)).trans ?_
    have hM_le : ((M - q * s : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M (q * s)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (by norm_num)) (by positivity)
  have hfiber_le : ∀ H ∈ Hset,
      ∑ p ∈ Pgood.filter (fun p => symRep N0 p.1 + symRep N0 p.2 = H),
        ‖coef N0 G1 p.1 * coef N0 G0 p.2‖ ≤ 1 := by
    intro H _
    set Hnat : ℕ := (H % (N0 : ℤ)).toNat
    have hHnat_mod : (Hnat : ℤ) % (N0 : ℤ) = H % (N0 : ℤ) := by
      have hnn : 0 ≤ H % (N0 : ℤ) := Int.emod_nonneg H (by positivity)
      simp only [Hnat, Int.toNat_of_nonneg hnn, Int.emod_emod]
    have hp2_eq : ∀ p ∈ Pgood.filter (fun p => symRep N0 p.1 + symRep N0 p.2 = H),
        p.2 = (Hnat + N0 - p.1) % N0 := by
      intro p hp
      simp only [mem_filter, Pgood, mem_product, mem_range] at hp
      have hp1 : p.1 < N0 := hp.1.1.1
      have hp2 : p.2 < N0 := hp.1.1.2
      have hH : symRep N0 p.1 + symRep N0 p.2 = H := hp.2
      have hZ : ((p.1 : ℤ) + (p.2 : ℤ)) % (N0 : ℤ) = (Hnat : ℤ) % (N0 : ℤ) := by
        rw [hHnat_mod, ← hH]
        have h1 : (N0 : ℤ) ∣ ((p.1 : ℤ) - symRep N0 p.1) := by
          unfold symRep; split_ifs <;> [exact ⟨0, by ring⟩; exact ⟨1, by ring⟩]
        have h2 : (N0 : ℤ) ∣ ((p.2 : ℤ) - symRep N0 p.2) := by
          unfold symRep; split_ifs <;> [exact ⟨0, by ring⟩; exact ⟨1, by ring⟩]
        have hd := dvd_add h1 h2
        rw [show ((p.1 : ℤ) - symRep N0 p.1) + ((p.2 : ℤ) - symRep N0 p.2) =
          ((p.1 : ℤ) + (p.2 : ℤ)) - (symRep N0 p.1 + symRep N0 p.2) by ring] at hd
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.dvd_iff_emod_eq_zero.1 hd)
      have hZ2 : (((Hnat + N0 - p.1 : ℕ) : ℤ) % (N0 : ℤ)) = (p.2 : ℤ) % (N0 : ℤ) := by
        have ha : (Hnat + N0 - p.1 : ℕ) = Hnat + (N0 - p.1) := by omega
        rw [ha, Nat.cast_add, Nat.cast_sub hp1.le]
        have hb : (Hnat : ℤ) + ((N0 : ℤ) - (p.1 : ℤ)) = ((Hnat : ℤ) - (p.1 : ℤ)) + (N0 : ℤ) * 1 := by ring
        rw [hb, Int.add_mul_emod_self_left, Int.sub_emod, ← hZ, ← Int.sub_emod]
        congr 1; ring
      have hnat : (Hnat + N0 - p.1) % N0 = p.2 % N0 := by exact_mod_cast hZ2
      rw [Nat.mod_eq_of_lt hp2] at hnat; exact hnat.symm
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1)
        ((Pgood.filter (fun p => symRep N0 p.1 + symRep N0 p.2 = H)) : Set (ℕ × ℕ)) := by
      intro p1 hp1 p2 hp2 heq
      dsimp only at heq
      exact Prod.ext heq (by rw [hp2_eq p1 hp1, hp2_eq p2 hp2, heq])
    calc ∑ p ∈ Pgood.filter (fun p => symRep N0 p.1 + symRep N0 p.2 = H),
            ‖coef N0 G1 p.1 * coef N0 G0 p.2‖
        = ∑ p ∈ Pgood.filter (fun p => symRep N0 p.1 + symRep N0 p.2 = H),
            ‖coef N0 G1 p.1 * coef N0 G0 ((Hnat + N0 - p.1) % N0)‖ :=
          sum_congr rfl fun p hp => by rw [hp2_eq p hp]
      _ = ∑ h1 ∈ (Pgood.filter (fun p => symRep N0 p.1 + symRep N0 p.2 = H)).image (fun p : ℕ × ℕ => p.1),
            ‖coef N0 G1 h1 * coef N0 G0 ((Hnat + N0 - h1) % N0)‖ :=
          (Finset.sum_image (f := fun h1 => ‖coef N0 G1 h1 * coef N0 G0 ((Hnat + N0 - h1) % N0)‖)
            (fun p1 hp1 p2 hp2 heq => hinj hp1 hp2 heq)).symm
      _ ≤ ∑ h1 ∈ range N0, ‖coef N0 G1 h1 * coef N0 G0 ((Hnat + N0 - h1) % N0)‖ :=
          sum_le_sum_of_subset_of_nonneg (fun h1 hh1 => by
            obtain ⟨p, hp, rfl⟩ := mem_image.1 hh1
            simp only [mem_filter, Pgood, mem_product] at hp; exact hp.1.1.1)
            fun _ _ _ => norm_nonneg _
      _ ≤ 1 := sum_coef_mul_le_one N0 (by omega) G1 G0 hG1_le hG0_le Hnat
  have hcard_Hset : (Hset.card : ℝ) ≤ 8 * (J : ℝ) := by
    have hsub : Hset ⊆ Icc (1 : ℤ) (4 * J : ℤ) ∪ Icc (-(4 * J : ℤ)) (-1) := by
      intro H hH; simp only [Hset, mem_filter, mem_Icc, mem_union] at hH ⊢; omega
    have hle : Hset.card ≤ 4 * J + 4 * J := by
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      have h1 : (Icc (1 : ℤ) (4 * J : ℤ)).card = 4 * J := by rw [Int.card_Icc]; omega
      have h2 : (Icc (-(4 * J : ℤ)) (-1)).card = 4 * J := by rw [Int.card_Icc]; omega
      omega
    exact_mod_cast (show Hset.card ≤ 8 * J by omega)
  calc ∑ p ∈ Pgood, ∑ m ∈ Ioc M (2 * M - q * s), odTerm m p.1 p.2
      ≤ ∑ p ∈ Pgood, ‖coef N0 G1 p.1 * coef N0 G0 p.2‖ *
          (2 * (M : ℝ) * ((K1 : ℝ) * (2 : ℝ) ^ ((symRep N0 p.1 + symRep N0 p.2).natAbs.factorization 2) / 2 ^ μ1 + (μ1 : ℝ))) :=
        sum_le_sum hp_le
    _ = ∑ H ∈ Hset, ∑ p ∈ Pgood.filter (fun p => symRep N0 p.1 + symRep N0 p.2 = H),
          ‖coef N0 G1 p.1 * coef N0 G0 p.2‖ *
          (2 * (M : ℝ) * ((K1 : ℝ) * (2 : ℝ) ^ ((symRep N0 p.1 + symRep N0 p.2).natAbs.factorization 2) / 2 ^ μ1 + (μ1 : ℝ))) :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ H ∈ Hset,
          2 * (M : ℝ) * ((K1 : ℝ) * (2 : ℝ) ^ (H.natAbs.factorization 2) / 2 ^ μ1 + (μ1 : ℝ)) := by
        apply sum_le_sum; intro H hH
        have hrew : ∑ p ∈ Pgood.filter (fun p => symRep N0 p.1 + symRep N0 p.2 = H),
              ‖coef N0 G1 p.1 * coef N0 G0 p.2‖ *
              (2 * (M : ℝ) * ((K1 : ℝ) * (2 : ℝ) ^ ((symRep N0 p.1 + symRep N0 p.2).natAbs.factorization 2) / 2 ^ μ1 + (μ1 : ℝ))) =
            (∑ p ∈ Pgood.filter (fun p => symRep N0 p.1 + symRep N0 p.2 = H),
              ‖coef N0 G1 p.1 * coef N0 G0 p.2‖) *
            (2 * (M : ℝ) * ((K1 : ℝ) * (2 : ℝ) ^ (H.natAbs.factorization 2) / 2 ^ μ1 + (μ1 : ℝ))) := by
          rw [sum_mul]; apply sum_congr rfl; intro p hp; rw [(mem_filter.1 hp).2]
        rw [hrew]
        exact mul_le_of_le_one_left (by positivity) (hfiber_le H hH)
    _ = (2 * (M : ℝ) * (K1 : ℝ) / (q : ℝ)) * (∑ H ∈ Hset, (2 : ℝ) ^ (H.natAbs.factorization 2)) +
        (2 * (M : ℝ) * (μ1 : ℝ)) * (Hset.card : ℝ) := by
        have hqR : (q : ℝ) = (2 : ℝ) ^ μ1 := by simp [q]
        rw [hqR]
        calc ∑ H ∈ Hset, 2 * (M : ℝ) * ((K1 : ℝ) * (2 : ℝ) ^ (H.natAbs.factorization 2) / 2 ^ μ1 + (μ1 : ℝ))
            = ∑ H ∈ Hset, ((2 * (M : ℝ) * (K1 : ℝ) / 2 ^ μ1) * (2 : ℝ) ^ (H.natAbs.factorization 2) + 2 * (M : ℝ) * (μ1 : ℝ)) :=
              sum_congr rfl fun H _ => by ring
          _ = (2 * (M : ℝ) * (K1 : ℝ) / 2 ^ μ1) * (∑ H ∈ Hset, (2 : ℝ) ^ (H.natAbs.factorization 2)) +
              (2 * (M : ℝ) * (μ1 : ℝ)) * (Hset.card : ℝ) := by
              rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * (M : ℝ) * (K1 : ℝ) / (q : ℝ)) * (2 * ((4 * J : ℕ) : ℝ) * ((Nat.log 2 (4 * J) + 1 : ℕ) : ℝ)) +
        (2 * (M : ℝ) * (L : ℝ)) * (8 * (J : ℝ)) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hsumv := sum_two_pow_v2_IccZ_le (4 * J)
          simpa only [Hset, Nat.cast_mul, Nat.cast_ofNat] using hsumv
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hμ1L (by positivity)) hcard_Hset (by positivity) (by positivity)
    _ ≤ (2 * (M : ℝ) * (K1 : ℝ) / (q : ℝ)) * (8 * (J : ℝ) * (L : ℝ)) +
        16 * (M : ℝ) * (L : ℝ) * (J : ℝ) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := mul_le_mul_of_nonneg_left hlog4J (show 0 ≤ 8 * (J : ℝ) by positivity)
          push_cast at this ⊢; linarith
        · linarith
    _ = 16 * (K1 : ℝ) * (M : ℝ) * (L : ℝ) * ((J : ℝ) / (q : ℝ)) +
        16 * (K1 : ℝ) * (M : ℝ) * (L : ℝ) * ((J : ℝ) / (K1 : ℝ)) := by
        have hK1ne : (K1 : ℝ) ≠ 0 := by positivity
        field_simp; ring
    _ ≤ 16 * (K1 : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) +
        16 * (K1 : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hJ_over_q (by positivity))
          (mul_le_mul_of_nonneg_left hJ_over_K1 (by positivity))
    _ = 32 * (K1 : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by ring

private theorem midband_step5_rs (L n ρ μ1 μ2 d K K1 M x r s : ℕ)
    (hρ : 24 ≤ ρ) (hμ1_ge : ρ + 2 ≤ μ1) (hμ1_le : μ1 ≤ μ2)
    (hK1_pos : 1 ≤ K1) (hK_eq : 2 ^ (μ2 - μ1) * K1 = K)
    (h4J_lt : μ2 + 2 * ρ + 1 < μ1 + μ1)
    (hNm_ge : 2 ^ μ1 ≤ M - 2 ^ μ1 * s)
    (hlog4J : ((Nat.log 2 (4 * (2 ^ (μ2 - μ1) * 2 ^ (2 * ρ - 1))) + 1 : ℕ) : ℝ) ≤ (L : ℝ))
    (hμ1L : (μ1 : ℝ) ≤ (L : ℝ))
    (hJ_over_q : ((2 ^ (μ2 - μ1) * 2 ^ (2 * ρ - 1) : ℕ) : ℝ) / ((2 ^ μ1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-(ρ : ℝ)))
    (hJ_over_K1 : ((2 ^ (μ2 - μ1) * 2 ^ (2 * ρ - 1) : ℕ) : ℝ) / (K1 : ℝ) ≤ (2 : ℝ) ^ (-(ρ : ℝ))) :
    let q := 2 ^ μ1
    let N0 := 2 ^ μ2
    let Q0 := 2 ^ (μ2 - μ1)
    let J := Q0 * 2 ^ (2 * ρ - 1)
    ∑ m ∈ Ioc M (2 * M - q * s),
        ‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
            conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ)))) (k * m + m * d * r) *
            conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ))) (k * m)‖ ≤
      (∑ m ∈ Ioc M (2 * M), (K1 : ℝ) * ∑ k0 ∈ range Q0,
          (‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ +
            40 * (2 : ℝ) ^ (-(ρ : ℝ)))) +
      32 * (K : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
  intro q N0 Q0 J
  subst hK_eq
  have hQ0_pos : 1 ≤ Q0 := Nat.one_le_two_pow
  have hN0_8 : 8 ≤ N0 := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hJ1 : 1 ≤ J := Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow
  have h4J_eq : 4 * J = 2 ^ (μ2 - μ1 + 2 * ρ + 1) := by
    simp only [J, Q0]; rw [show 4 = 2 ^ 2 by norm_num, mul_comm (2 ^ 2), mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
  have h4J : 4 * J < N0 := by rw [h4J_eq]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h4J_lt_q : 4 * J < q := by rw [h4J_eq]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hQ0q : Q0 * q = N0 := by simp only [Q0, q, N0, ← pow_add]; congr 1; omega
  let G1 : ℕ → ℕ → ℂ := fun k0 => conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * ((k0 : ℕ) + (d * r : ℕ))))
  let G0 : ℕ → ℕ → ℂ := fun k0 => conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * (k0 : ℕ)))
  let odTerm : ℕ → ℕ → ℕ → ℕ → ℝ := fun m k0 h1 h0 =>
    if h0 = (N0 - h1) % N0 ∨ Ktil N0 J h1 = 0 ∨ Ktil N0 J h0 = 0 then 0
    else ‖coef N0 (G1 k0) h1 * coef N0 (G0 k0) h0‖ *
      (if (q : ℤ) ∣ (symRep N0 h1 + symRep N0 h0) * (m : ℤ) then (K1 : ℝ)
       else min (K1 : ℝ) (1 / (2 * dn ((((symRep N0 h1 + symRep N0 h0) * (m : ℤ) : ℤ) : ℝ) / q))))
  have hpt_m : ∀ m ∈ Ioc M (2 * M - q * s),
      ‖∑ k ∈ (Ioc (Q0 * K1) (2 * (Q0 * K1))).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
          conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ)))) (k * m + m * d * r) *
          conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ))) (k * m)‖ ≤
        (K1 : ℝ) * ∑ k0 ∈ range Q0,
            (‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ +
              40 * (2 : ℝ) ^ (-(ρ : ℝ))) +
        ∑ k0 ∈ range Q0, ∑ h1 ∈ range N0, ∑ h0 ∈ range N0, odTerm m k0 h1 h0 := by
    intro m _
    obtain ⟨tHi, htHi, hdecomp⟩ := sum_filter_mod_decomp Q0 K1 (d * r) (m + q * s) x hQ0_pos hK1_pos
      (fun k => conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ)))) (k * m + m * d * r) *
        conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ))) (k * m))
    rw [hdecomp]
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro k0 hk0
    have hk0lt : k0 < Q0 := mem_range.1 hk0
    let t0 := K1 + (if k0 = 0 then 1 else 0)
    have ht_len : tHi k0 - t0 ≤ K1 := by have := htHi k0; omega
    have hmod : ∀ t, (k0 + Q0 * t) % Q0 = k0 := fun t => by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk0lt]
    have hstep : ∑ t ∈ Ico t0 (tHi k0),
        conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * (((k0 + Q0 * t) % Q0 : ℕ) + (d * r : ℕ))))
          ((k0 + Q0 * t) * m + m * d * r) *
        conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * ((k0 + Q0 * t) % Q0 : ℕ))) ((k0 + Q0 * t) * m) =
        ∑ t ∈ Ico t0 (tHi k0), G1 k0 ((k0 + Q0 * t) * m + m * d * r) * G0 k0 ((k0 + Q0 * t) * m) := by
      apply sum_congr rfl; intro t _; dsimp only [G1, G0]; rw [hmod t]
    have hN0_1 : 1 ≤ N0 := Nat.one_le_two_pow
    have hG1f : ∀ y, G1 k0 y = ∑ h ∈ range N0, coef N0 (G1 k0) h * eC ((h : ℝ) * (y : ℝ) / N0) :=
      fun y => by dsimp only [G1]; rw [← conv_KJ_periodic]; exact fourier_inv N0 hN0_1 (G1 k0) y
    have hG0f : ∀ y, G0 k0 y = ∑ h ∈ range N0, coef N0 (G0 k0) h * eC ((h : ℝ) * (y : ℝ) / N0) :=
      fun y => by dsimp only [G0]; rw [← conv_KJ_periodic]; exact fourier_inv N0 hN0_1 (G0 k0) y
    have hcomb := hstep.trans
      ((fourier_prod_mod_decomp N0 Q0 q k0 m (m * d * r) t0 (tHi k0) hN0_1 Nat.one_le_two_pow hQ0q
        (G1 k0) (G0 k0) hG1f hG0f).trans
      (fourier_diag_offdiag_split N0 Q0 q k0 m (m * d * r) t0 (tHi k0) hN0_1 Nat.one_le_two_pow hQ0q (G1 k0) (G0 k0)))
    refine (le_of_eq (congrArg (‖·‖) hcomb)).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [norm_mul, Complex.norm_natCast]
      have hlenR : ((tHi k0 - t0 : ℕ) : ℝ) ≤ (K1 : ℝ) := by exact_mod_cast ht_len
      have hdiag_le : ‖(1 / (N0 : ℂ)) * ∑ y ∈ range N0, G1 k0 ((y + m * d * r) % N0) * G0 k0 y‖ ≤
          ‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ +
            40 * (2 : ℝ) ^ (-(ρ : ℝ)) := by
        have herr := midband_unsmooth_diag_err n ρ μ1 μ2 d r s m k0 hρ hμ1_ge hμ1_le h4J_lt
        have htri := norm_sub_norm_le
          ((1 / (N0 : ℂ)) * ∑ y ∈ range N0, G1 k0 ((y + m * d * r) % N0) * G0 k0 y)
          (DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r))
        linarith
      calc ((tHi k0 - t0 : ℕ) : ℝ) * ‖(1 / (N0 : ℂ)) * ∑ y ∈ range N0, G1 k0 ((y + m * d * r) % N0) * G0 k0 y‖
          ≤ (K1 : ℝ) * ‖(1 / (N0 : ℂ)) * ∑ y ∈ range N0, G1 k0 ((y + m * d * r) % N0) * G0 k0 y‖ :=
            mul_le_mul_of_nonneg_right hlenR (norm_nonneg _)
        _ ≤ (K1 : ℝ) * (‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ +
              40 * (2 : ℝ) ^ (-(ρ : ℝ))) := mul_le_mul_of_nonneg_left hdiag_le (by positivity)
    · refine (norm_sum_le _ _).trans (sum_le_sum fun h1 _ => (norm_sum_le _ _).trans (sum_le_sum fun h0 _ => ?_))
      dsimp only [odTerm]
      by_cases hdiag : h0 = (N0 - h1) % N0
      · simp [hdiag]
      · by_cases hK1 : Ktil N0 J h1 = 0
        · have hc1 : coef N0 (G1 k0) h1 = 0 := by rw [coef_conv_KJ N0 J (by omega), hK1, mul_zero]
          simp [hdiag, hK1, hc1]
        · by_cases hK0 : Ktil N0 J h0 = 0
          · have hc0 : coef N0 (G0 k0) h0 = 0 := by rw [coef_conv_KJ N0 J (by omega), hK0, mul_zero]
            simp [hdiag, hK1, hK0, hc0]
          · simp only [hdiag, hK1, hK0, or_self, ↓reduceIte]
            rw [norm_mul, norm_mul, norm_eC, mul_one]
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            set θ : ℝ := (((symRep N0 h1 + symRep N0 h0) * (m : ℤ) : ℤ) : ℝ) / q
            have ht_le : t0 ≤ tHi k0 := (htHi k0).1
            have hcard : ‖∑ t ∈ Ico t0 (tHi k0), eC (θ * (t : ℝ))‖ ≤ (K1 : ℝ) :=
              (norm_geom_sum_Ico_nat_le_card t0 (tHi k0) ht_le θ).trans (by exact_mod_cast ht_len)
            by_cases hdvd : (q : ℤ) ∣ (symRep N0 h1 + symRep N0 h0) * (m : ℤ)
            · simp only [hdvd, ↓reduceIte]; exact hcard
            · simp only [hdvd, ↓reduceIte]
              refine le_min hcard ?_
              have hdn_pos : 0 < dn θ := by
                have hnonint : ∀ k : ℤ, θ ≠ (k : ℝ) := by
                  intro k heq
                  have hqne : (q : ℝ) ≠ 0 := by positivity
                  have hZ : (((symRep N0 h1 + symRep N0 h0) * (m : ℤ) : ℤ) : ℝ) = (k : ℝ) * (q : ℝ) := by
                    have := congrArg (· * (q : ℝ)) heq; simpa [θ, div_mul_cancel₀ _ hqne] using this
                  have hZ' : (symRep N0 h1 + symRep N0 h0) * (m : ℤ) = (q : ℤ) * k := by
                    have : (((symRep N0 h1 + symRep N0 h0) * (m : ℤ) : ℤ) : ℝ) = (((q : ℤ) * k : ℤ) : ℝ) := by
                      push_cast at hZ ⊢; linarith
                    exact_mod_cast this
                  exact hdvd ⟨k, hZ'⟩
                have hge : 0 ≤ dn θ := by unfold dn; exact abs_nonneg _
                rcases eq_or_lt_of_le hge with heq | hlt
                · exfalso; exact hnonint (round θ) (by linarith [abs_eq_zero.1 heq.symm])
                · exact hlt
              exact norm_geom_sum_Ico_nat_le_inv_dn t0 (tHi k0) ht_le θ hdn_pos
  calc ∑ m ∈ Ioc M (2 * M - q * s),
          ‖∑ k ∈ (Ioc (Q0 * K1) (2 * (Q0 * K1))).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
              conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ)))) (k * m + m * d * r) *
              conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ))) (k * m)‖
      ≤ ∑ m ∈ Ioc M (2 * M - q * s),
          ((K1 : ℝ) * ∑ k0 ∈ range Q0,
              (‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ +
                40 * (2 : ℝ) ^ (-(ρ : ℝ))) +
          ∑ k0 ∈ range Q0, ∑ h1 ∈ range N0, ∑ h0 ∈ range N0, odTerm m k0 h1 h0) :=
        sum_le_sum hpt_m
    _ = (∑ m ∈ Ioc M (2 * M - q * s), (K1 : ℝ) * ∑ k0 ∈ range Q0,
            (‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ +
              40 * (2 : ℝ) ^ (-(ρ : ℝ)))) +
        ∑ m ∈ Ioc M (2 * M - q * s), ∑ k0 ∈ range Q0, ∑ h1 ∈ range N0, ∑ h0 ∈ range N0, odTerm m k0 h1 h0 :=
        sum_add_distrib
    _ ≤ (∑ m ∈ Ioc M (2 * M), (K1 : ℝ) * ∑ k0 ∈ range Q0,
            (‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ +
              40 * (2 : ℝ) ^ (-(ρ : ℝ)))) +
        32 * ((Q0 * K1 : ℕ) : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
        apply add_le_add
        · exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.sub_le _ _)) fun _ _ _ => by positivity
        · rw [sum_comm]
          have hOD_k0 : ∀ k0 ∈ range Q0,
              ∑ m ∈ Ioc M (2 * M - q * s), ∑ h1 ∈ range N0, ∑ h0 ∈ range N0, odTerm m k0 h1 h0 ≤
                32 * (K1 : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := fun k0 _ =>
            midband_step5_offdiag L ρ μ1 μ2 K1 M s (G1 k0) (G0 k0) hN0_8 hJ1 h4J_eq h4J h4J_lt_q
              hNm_ge hlog4J hμ1L hJ_over_q hJ_over_K1 hK1_pos
              (fun y _ => conv_KJ_norm_le_one N0 J hN0_8 hJ1 h4J _ (fun u _ => Fw_norm_le_one _ _ _ _ _) y)
              (fun y _ => conv_KJ_norm_le_one N0 J hN0_8 hJ1 h4J _ (fun u _ => Fw_norm_le_one _ _ _ _ _) y)
          calc ∑ k0 ∈ range Q0, ∑ m ∈ Ioc M (2 * M - q * s), ∑ h1 ∈ range N0, ∑ h0 ∈ range N0, odTerm m k0 h1 h0
              ≤ ∑ _k0 ∈ range Q0, (32 * (K1 : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) := sum_le_sum hOD_k0
            _ = (Q0 : ℝ) * (32 * (K1 : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) := by
                rw [sum_const, card_range, nsmul_eq_mul]
            _ = 32 * ((Q0 * K1 : ℕ) : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by push_cast; ring

private theorem sum_4_rearrange {α β γ δ : Type*} (sR : Finset α) (sS : Finset β) (sM : Finset γ) (sQ : Finset δ)
    (f : α → β → γ → δ → ℝ) (K1 c1 c2 : ℝ) :
    ∑ r ∈ sR, ∑ s ∈ sS, ((∑ m ∈ sM, K1 * ∑ k0 ∈ sQ, (f r s m k0 + c1)) + c2) =
      (∑ s ∈ sS, K1 * ((∑ m ∈ sM, ∑ r ∈ sR, ∑ k0 ∈ sQ, f r s m k0) +
        ∑ _m ∈ sM, ∑ _r ∈ sR, ∑ _k0 ∈ sQ, c1)) +
      ∑ _r ∈ sR, ∑ _s ∈ sS, c2 := by
  simp_rw [sum_add_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl; intro s _
  rw [sum_comm]
  simp_rw [← mul_sum]; congr 1
  rw [sum_comm]; simp_rw [sum_add_distrib]
  congr 1
  · exact sum_comm
  · rw [sum_comm]

set_option maxHeartbeats 800000 in
/-- **Stage 3, Step 5** (Fourier split via Parseval+CS off-diagonal + `sum_DII_midband_le` diagonal).
Zero Wiener-norm hypothesis! Covers both Subcase 2a (`μ ≤ j0'`) and Subcase 2b (`j1' ≤ μ`). -/
theorem midband_step5 (L n ρ ν μ j0' j1' x : ℕ) (Bs : Finset ℕ)
    (hL : 200 ≤ L) (hρ : 24 ≤ ρ)
    (hμ_ge : 6 * ρ + 10 ≤ μ) (hj0_ge : 6 * ρ + 10 ≤ j0')
    (hj_sub : j0' ≤ j1') (hj_len : j1' - j0' ≤ ρ)
    (hcase : μ ≤ j0' ∨ j1' ≤ μ)
    (hJq : max μ j0' + 5 * ρ + 3 ≤ 2 * (min μ j0' - 2 * ρ))
    (hJK1 : 2 * (max μ j0' + 2 * ρ + 2 - (min μ j0' - 2 * ρ)) + 3 * ρ ≤ ν)
    (hμ2_L : max μ j0' + 2 * ρ + 2 ≤ L)
    (hBs_lo : ∀ lo ∈ Bs, j0' ≤ lo) (hBs_hi : ∀ lo ∈ Bs, lo + 12 ≤ j1')
    (hBs_gap : ∀ lo ∈ Bs, ∀ lo' ∈ Bs, lo < lo' → lo + 12 ≤ lo')
    (hBs_tr : ∀ lo ∈ Bs, bit n (lo + 7) ≠ bit n (lo + 8)) :
    let K := 2 ^ (ν - 1)
    let M := 2 ^ (μ - 1)
    let R := 2 ^ ρ
    let S := 2 ^ (ρ / 2)
    let μ1 := min μ j0' - 2 * ρ
    let σ2 := max μ j0'
    let d := 2 ^ (σ2 - μ)
    let q := 2 ^ μ1
    let μ2 := σ2 + 2 * ρ + 2
    let N0 := 2 ^ μ2
    let Q0 := 2 ^ (μ2 - μ1)
    let J := Q0 * 2 ^ (2 * ρ - 1)
    ∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S, ∑ m ∈ Ioc M (2 * M - q * s),
        ‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
            conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ)))) (k * m + m * d * r) *
            conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ))) (k * m)‖ ≤
      (R : ℝ) * (S : ℝ) * (K : ℝ) * (M : ℝ) *
        (2 * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) +
          2 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) +
          (32 * (L : ℝ) + 40) * (2 : ℝ) ^ (-(ρ : ℝ))) := by
  intro K M R S μ1 σ2 d q μ2 N0 Q0 J
  set K1 := 2 ^ (ν - 1 - (μ2 - μ1))
  have hK_eq : Q0 * K1 = K := by simp only [Q0, K1, K, ← pow_add]; congr 1; omega
  have h4J_eq : 4 * J = 2 ^ (μ2 - μ1 + 2 * ρ + 1) := by
    simp only [J, Q0]; rw [show 4 = 2 ^ 2 by norm_num, mul_comm (2 ^ 2), mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
  have hJ_over_q : (J : ℝ) / (q : ℝ) ≤ (2 : ℝ) ^ (-(ρ : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h1 : J * 2 ^ ρ ≤ q := by simp only [J, Q0, q, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h1
  have hJ_over_K1 : (J : ℝ) / (K1 : ℝ) ≤ (2 : ℝ) ^ (-(ρ : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h1 : J * 2 ^ ρ ≤ K1 := by simp only [J, Q0, K1, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h1
  have hlog4J : ((Nat.log 2 (4 * J) + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
    have h1 : Nat.log 2 (4 * J) + 1 ≤ L := by rw [h4J_eq, Nat.log_pow (by norm_num)]; omega
    exact_mod_cast h1
  have hμ1L : (μ1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : μ1 ≤ L)
  have hsplit_rs : ∀ r ∈ Ico 1 R, ∀ s ∈ Ico 1 S,
      ∑ m ∈ Ioc M (2 * M - q * s),
          ‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
              conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ)))) (k * m + m * d * r) *
              conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ))) (k * m)‖ ≤
        (∑ m ∈ Ioc M (2 * M), (K1 : ℝ) * ∑ k0 ∈ range Q0,
            (‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ +
              40 * (2 : ℝ) ^ (-(ρ : ℝ)))) +
        32 * (K : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    intro r _ s hs
    have hs1 : 1 ≤ s ∧ s < S := by simpa [mem_Ico] using hs
    have hqs_le : q * s ≤ M / 2 := by
      have h1 : q * s ≤ q * S := Nat.mul_le_mul_left q hs1.2.le
      have h2 : q * S = 2 ^ (μ1 + ρ / 2) := by simp only [q, S, ← pow_add]
      have h3 : M / 2 = 2 ^ (μ - 2) := by
        simp only [M]; rw [show μ - 1 = (μ - 2) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
      rw [h3]; exact h1.trans (by rw [h2]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
    have hNm_ge : q ≤ M - q * s := by
      have h1 : q ≤ M / 2 := by
        have h3 : M / 2 = 2 ^ (μ - 2) := by
          simp only [M]; rw [show μ - 1 = (μ - 2) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
        rw [h3]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact midband_step5_rs L n ρ μ1 μ2 d K K1 M x r s hρ (by omega) (by omega) Nat.one_le_two_pow
      hK_eq (by omega) hNm_ge hlog4J hμ1L hJ_over_q hJ_over_K1
  -- Sum `hsplit_rs` over `r ∈ Ico 1 R` and `s ∈ Ico 1 S`, and apply `sum_DII_midband_le`!
  have hcardR : ((Ico 1 R).card : ℝ) ≤ (R : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le R 1
  have hcardS : ((Ico 1 S).card : ℝ) ≤ (S : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le S 1
  have hcardM : ((Ioc M (2 * M)).card : ℝ) = (M : ℝ) := by
    rw [Nat.card_Ioc]; exact_mod_cast (show 2 * M - M = M by omega)
  have hKR : (Q0 : ℝ) * (K1 : ℝ) = (K : ℝ) := by exact_mod_cast hK_eq
  calc ∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S, ∑ m ∈ Ioc M (2 * M - q * s),
          ‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
              conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ)))) (k * m + m * d * r) *
              conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ))) (k * m)‖
      ≤ ∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S,
          ((∑ m ∈ Ioc M (2 * M), (K1 : ℝ) * ∑ k0 ∈ range Q0,
              (‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ +
                40 * (2 : ℝ) ^ (-(ρ : ℝ)))) +
            32 * (K : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) :=
        sum_le_sum fun r hr => sum_le_sum fun s hs => hsplit_rs r hr s hs
    _ = (∑ s ∈ Ico 1 S, (K1 : ℝ) *
          (∑ m ∈ Ioc M (2 * M), ∑ r ∈ Ico 1 R, ∑ k0 ∈ range Q0,
            ‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ +
           ∑ _m ∈ Ioc M (2 * M), ∑ _r ∈ Ico 1 R, ∑ _k0 ∈ range Q0, (40 * (2 : ℝ) ^ (-(ρ : ℝ))))) +
        ∑ _r ∈ Ico 1 R, ∑ _s ∈ Ico 1 S, (32 * (K : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) :=
        sum_4_rearrange (Ico 1 R) (Ico 1 S) (Ioc M (2 * M)) (range Q0)
          (fun r s m k0 => ‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖)
          (K1 : ℝ) (40 * (2 : ℝ) ^ (-(ρ : ℝ))) (32 * (K : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)))
    _ ≤ (R : ℝ) * (S : ℝ) * (K : ℝ) * (M : ℝ) *
          (2 * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) + 2 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) + 40 * (2 : ℝ) ^ (-(ρ : ℝ))) +
        (R : ℝ) * (S : ℝ) * (32 * (K : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) := by
        apply add_le_add
        · have hs_le : ∀ s ∈ Ico 1 S,
              (K1 : ℝ) * (∑ m ∈ Ioc M (2 * M), ∑ r ∈ Ico 1 R, ∑ k0 ∈ range Q0,
                  ‖DII (1 / 2) μ2 n (m * d * r) (2 ^ μ1 * s * k0) (2 ^ μ1 * s * d * r)‖ +
                ∑ _m ∈ Ioc M (2 * M), ∑ _r ∈ Ico 1 R, ∑ _k0 ∈ range Q0, (40 * (2 : ℝ) ^ (-(ρ : ℝ)))) ≤
              (R : ℝ) * (K : ℝ) * (M : ℝ) *
                (2 * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) + 2 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) + 40 * (2 : ℝ) ^ (-(ρ : ℝ))) := by
            intro s hs
            have hDII := sum_DII_midband_le n μ j0' j1' ρ s Bs hρ (by omega) (by omega) hj_sub hj_len
              hcase (mem_Ico.1 hs).1 (mem_Ico.1 hs).2 hBs_lo hBs_hi hBs_gap hBs_tr
            have herr : ∑ _m ∈ Ioc M (2 * M), ∑ _r ∈ Ico 1 R, ∑ _k0 ∈ range Q0, (40 * (2 : ℝ) ^ (-(ρ : ℝ))) ≤
                (M : ℝ) * (R : ℝ) * (Q0 : ℝ) * (40 * (2 : ℝ) ^ (-(ρ : ℝ))) := by
              simp_rw [sum_const, card_range, nsmul_eq_mul]; rw [hcardM]
              have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardR (by positivity : 0 ≤ (Q0 : ℝ) * (40 * (2 : ℝ) ^ (-(ρ : ℝ))))) (by positivity : 0 ≤ (M : ℝ))
              linarith
            calc (K1 : ℝ) * _
                ≤ (K1 : ℝ) * (2 * (M : ℝ) * (R : ℝ) * (Q0 : ℝ) *
                    ((1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) + (2 : ℝ) ^ (-(ρ : ℝ) / 2)) +
                    (M : ℝ) * (R : ℝ) * (Q0 : ℝ) * (40 * (2 : ℝ) ^ (-(ρ : ℝ)))) :=
                  mul_le_mul_of_nonneg_left (add_le_add hDII herr) (by positivity)
              _ = (R : ℝ) * ((Q0 : ℝ) * (K1 : ℝ)) * (M : ℝ) *
                    (2 * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) + 2 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) + 40 * (2 : ℝ) ^ (-(ρ : ℝ))) := by ring
              _ = _ := by rw [hKR]
          calc ∑ s ∈ Ico 1 S, _
              ≤ ∑ _s ∈ Ico 1 S, ((R : ℝ) * (K : ℝ) * (M : ℝ) *
                  (2 * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) + 2 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) + 40 * (2 : ℝ) ^ (-(ρ : ℝ)))) :=
                sum_le_sum hs_le
            _ = ((Ico 1 S).card : ℝ) * _ := by rw [sum_const, nsmul_eq_mul]
            _ ≤ (S : ℝ) * ((R : ℝ) * (K : ℝ) * (M : ℝ) *
                  (2 * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) + 2 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) + 40 * (2 : ℝ) ^ (-(ρ : ℝ)))) :=
                mul_le_mul_of_nonneg_right hcardS (mul_nonneg (by positivity)
                  (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by rw [zpow_neg]; norm_num) _)) (by positivity)) (by positivity)))
            _ = _ := by ring
        · simp_rw [sum_const, nsmul_eq_mul]
          have := mul_le_mul hcardR (mul_le_mul_of_nonneg_right hcardS (by positivity : 0 ≤ 32 * (K : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)))) (by positivity) (by positivity)
          linarith
    _ = _ := by ring

/-! ## Part 3: Full Stage 3 Type II box bound (`midband_typeII_box`) -/

set_option maxHeartbeats 800000 in
/-- **Full Stage 3 Type II bilinear box bound** for `Flo n a'` (Subcases 2a and 2b unified,
unconditional — zero open hypotheses!).
Assembles `typeII_step1`, `midband_step2`, `midband_step3`, `midband_step4`, and `midband_step5`
via fourth roots. -/
theorem midband_typeII_box (L n a' ρ ν μ j0' j1' x : ℕ) (ϑ : ℝ) (α β : ℕ → ℂ) (Bs : Finset ℕ)
    (hL : 200 ≤ L) (hρ : 24 ≤ ρ)
    (hμ_ge : 6 * ρ + 10 ≤ μ) (hj0_ge : 6 * ρ + 10 ≤ j0')
    (hj_sub : j0' ≤ j1') (hj_len : j1' - j0' ≤ ρ)
    (hcase : μ ≤ j0' ∨ j1' ≤ μ)
    (hJq : max μ j0' + 5 * ρ + 3 ≤ 2 * (min μ j0' - 2 * ρ))
    (hJK1 : 2 * (max μ j0' + 2 * ρ + 2 - (min μ j0' - 2 * ρ)) + 3 * ρ ≤ ν)
    (hμ2_a' : max μ j0' + 2 * ρ + 2 ≤ a')
    (hμ2_L : max μ j0' + 2 * ρ + 2 ≤ L)
    (hνμ_hi : ν + μ ≤ L + 2)
    (hxn : x ≤ n)
    (hBs_lo : ∀ lo ∈ Bs, j0' ≤ lo) (hBs_hi : ∀ lo ∈ Bs, lo + 12 ≤ j1')
    (hBs_gap : ∀ lo ∈ Bs, ∀ lo' ∈ Bs, lo < lo' → lo + 12 ≤ lo')
    (hBs_tr : ∀ lo ∈ Bs, bit n (lo + 7) ≠ bit n (lo + 8)) :
    let K := 2 ^ (ν - 1)
    let M := 2 ^ (μ - 1)
    let M2 := ∑ m ∈ Ioc M (2 * M), ‖β m‖ ^ 2
    let K2 := ∑ k ∈ Ioc K (2 * K), ‖α k‖ ^ 2
    let K4 := ∑ k ∈ Ioc K (2 * K), ‖α k‖ ^ 4
    ‖∑ k ∈ Ioc K (2 * K), α k *
        ∑ m ∈ (Ioc M (2 * M)).filter (fun m => k * m ≤ x),
          β m * (Flo n a' (k * m) * eC (ϑ * ((k * m : ℕ) : ℝ)))‖ ≤
      2 * ((K : ℝ) * (M : ℝ) * M2 * K2) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) +
      13 * ((K : ℝ) ^ 3 * (M : ℝ) ^ 2 * M2 ^ 2 * K4) ^ (1 / 4 : ℝ) *
        ((1 - (2 : ℝ) ^ (-35 : ℤ)) ^ ((Bs.card - 1 : ℕ) / (4 : ℝ)) +
          (L : ℝ) ^ (3 / 8 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 8)) := by
  intro K M M2 K2 K4
  set R := 2 ^ ρ
  set S := 2 ^ (ρ / 2)
  set μ1 := min μ j0' - 2 * ρ
  set σ2 := max μ j0'
  set d := 2 ^ (σ2 - μ)
  set q := 2 ^ μ1
  set μ2 := σ2 + 2 * ρ + 2
  set N0 := 2 ^ μ2
  set Q0 := 2 ^ (μ2 - μ1)
  set J := Q0 * 2 ^ (2 * ρ - 1)
  set f : ℕ → ℂ := fun u => Flo n a' u * eC (ϑ * (u : ℝ))
  have hf : ∀ u, ‖f u‖ ≤ 1 := fun u => by
    simp only [f, Flo, norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_eC, mul_one, le_refl]
  have hdR : d * R ≤ K := by
    simp only [d, R, K, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 := typeII_step1 K M R d x Nat.one_le_two_pow Nat.one_le_two_pow Nat.one_le_two_pow hdR α β f hf
  have h2 := midband_step2 L n a' ρ σ2 ν μ x ϑ hL hρ (by omega) (by omega) (le_max_left μ j0')
    (by omega) hνμ_hi hμ2_a' hxn
  have h3 := midband_step3 n ρ σ2 μ1 ν μ x ϑ hρ (by omega) (by omega) (le_max_left μ j0')
  have h5 := midband_step5 L n ρ ν μ j0' j1' x Bs hL hρ hμ_ge hj0_ge hj_sub hj_len hcase hJq hJK1
    hμ2_L hBs_lo hBs_hi hBs_gap hBs_tr
  -- Combine Steps 4 and 5
  have h45 : ∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S, ∑ m ∈ Ioc M (2 * M - q * s),
        ‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
            Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ))) (k * m + m * d * r) *
            Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ)) (k * m)‖ ≤
      (R : ℝ) * (S : ℝ) * (K : ℝ) * (M : ℝ) *
        (2 * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) +
          2 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) +
          (112 * (L : ℝ) + 40) * (2 : ℝ) ^ (-(ρ : ℝ))) := by
    have hcardR : ((Ico 1 R).card : ℝ) ≤ (R : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le R 1
    have hcardS : ((Ico 1 S).card : ℝ) ≤ (S : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le S 1
    have hper : ∀ r ∈ Ico 1 R, ∀ s ∈ Ico 1 S,
        ∑ m ∈ Ioc M (2 * M - q * s),
          ‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
              Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ))) (k * m + m * d * r) *
              Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ)) (k * m)‖ ≤
        (∑ m ∈ Ioc M (2 * M - q * s),
          ‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
              conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ)))) (k * m + m * d * r) *
              conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ))) (k * m)‖) +
        80 * (K : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
      intro r hr s hs
      have h4 := midband_step4 L n ρ σ2 μ1 ν μ x r s hL hρ (by omega) (by omega)
        (le_max_left μ j0') (by omega) (by omega) (by omega) (by omega) hr hs
      have hle : ∑ m ∈ Ioc M (2 * M - q * s),
            (‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
                Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ))) (k * m + m * d * r) *
                Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ)) (k * m)‖ -
             ‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
                conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ)))) (k * m + m * d * r) *
                conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ))) (k * m)‖) ≤
          80 * (K : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) :=
        (sum_le_sum fun _ _ => le_abs_self _).trans h4
      rw [sum_sub_distrib] at hle; linarith
    have h4sum : ∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S, ∑ m ∈ Ioc M (2 * M - q * s),
          ‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
              Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ))) (k * m + m * d * r) *
              Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ)) (k * m)‖ ≤
        (∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S, ∑ m ∈ Ioc M (2 * M - q * s),
          ‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
              conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ)))) (k * m + m * d * r) *
              conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ))) (k * m)‖) +
        (R : ℝ) * (S : ℝ) * (80 * (K : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) := by
      calc _ ≤ ∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S,
              ((∑ m ∈ Ioc M (2 * M - q * s),
                ‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
                    conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ)))) (k * m + m * d * r) *
                    conv_KJ N0 J (Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ))) (k * m)‖) +
              80 * (K : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) :=
            sum_le_sum fun r hr => sum_le_sum fun s hs => hper r hr s hs
        _ = (∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S, ∑ m ∈ Ioc M (2 * M - q * s), _) +
            ((Ico 1 R).card : ℝ) * (((Ico 1 S).card : ℝ) * (80 * (K : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)))) := by
            simp_rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        _ ≤ _ := add_le_add le_rfl (by
            have := mul_le_mul hcardR (mul_le_mul_of_nonneg_right hcardS (by positivity : 0 ≤ 80 * (K : ℝ) * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)))) (by positivity) (by positivity)
            linarith)
    linarith
  -- Combine Steps 2, 3, 4, 5 into `Isum`
  set Isum := ∑ r ∈ Ico 1 R, ∑ k ∈ Ioc K (2 * K),
      ‖∑ m ∈ (Ioc M (2 * M)).filter (fun m => (k + d * r) * m ≤ x),
        f (k * m + m * d * r) * conj (f (k * m))‖ ^ 2
  have hIsum : Isum ≤ (R : ℝ) * (K : ℝ) * (M : ℝ) ^ 2 *
      (8 * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) +
        668 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2)) := by
    have h2' : Isum ≤ (∑ r ∈ Ico 1 R, ∑ k ∈ Ioc K (2 * K),
          ‖∑ m ∈ (Ioc M (2 * M)).filter (fun m => (k + d * r) * m ≤ x),
            eC (ϑ * ((m * d * r : ℕ) : ℝ)) * Vl n μ2 (k * m + m * d * r) * Vl n μ2 (k * m)‖ ^ 2) +
        48 * (R : ℝ) * (K : ℝ) * (M : ℝ) ^ 2 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
      linarith [(abs_le.1 h2).2]
    have hcardR : ((Ico 1 R).card : ℝ) ≤ (R : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le R 1
    set T_F : ℝ := ∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S, ∑ m ∈ Ioc M (2 * M - q * s),
        ‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
          Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ))) (k * m + m * d * r) *
          Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ)) (k * m)‖
    have h3' : (2 * (M : ℝ) / S) * ∑ r ∈ Ico 1 R, ((K : ℝ) * M +
          2 * ∑ s ∈ Ico 1 S, ∑ m ∈ Ioc M (2 * M - q * s),
            ‖∑ k ∈ (Ioc K (2 * K)).filter (fun k => (k + d * r) * (m + q * s) ≤ x),
              Fw n μ1 μ2 ((s : ℤ) * ((k % Q0 : ℕ) + (d * r : ℕ))) (k * m + m * d * r) *
              Fw n μ1 μ2 ((s : ℤ) * (k % Q0 : ℕ)) (k * m)‖) ≤
        2 * (R : ℝ) * (K : ℝ) * (M : ℝ) ^ 2 / (S : ℝ) +
        4 * (R : ℝ) * (K : ℝ) * (M : ℝ) ^ 2 *
          (2 * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) +
            2 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) +
            (112 * (L : ℝ) + 40) * (2 : ℝ) ^ (-(ρ : ℝ))) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      change (2 * (M : ℝ) / S) * (((Ico 1 R).card : ℝ) * ((K : ℝ) * M) + 2 * T_F) ≤ _
      have hSne : (S : ℝ) ≠ 0 := by positivity
      have h1' := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hcardR (by positivity : 0 ≤ (K : ℝ) * M))
          (mul_le_mul_of_nonneg_left h45 (by norm_num : (0 : ℝ) ≤ 2))) (by positivity : 0 ≤ 2 * (M : ℝ) / S)
      have h2'' : (2 * (M : ℝ) / S) * ((R : ℝ) * ((K : ℝ) * M) +
            2 * ((R : ℝ) * (S : ℝ) * (K : ℝ) * (M : ℝ) *
              (2 * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) +
                2 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) +
                (112 * (L : ℝ) + 40) * (2 : ℝ) ^ (-(ρ : ℝ))))) =
          2 * (R : ℝ) * (K : ℝ) * (M : ℝ) ^ 2 / (S : ℝ) +
          4 * (R : ℝ) * (K : ℝ) * (M : ℝ) ^ 2 *
            (2 * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) +
              2 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) +
              (112 * (L : ℝ) + 40) * (2 : ℝ) ^ (-(ρ : ℝ))) := by field_simp; ring
      linarith
    have hinvS : 1 / (S : ℝ) ≤ 2 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
      have hS_ge : (2 : ℝ) ^ ((ρ : ℝ) / 2 - 1) ≤ (S : ℝ) := by
        have h1 : (S : ℝ) = (2 : ℝ) ^ ((ρ / 2 : ℕ) : ℝ) := by
          simp only [S, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
        rw [h1]; apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : ρ ≤ 2 * (ρ / 2) + 1 := by omega
        have : (ρ : ℝ) ≤ 2 * ((ρ / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      calc 1 / (S : ℝ) ≤ 1 / (2 : ℝ) ^ ((ρ : ℝ) / 2 - 1) := one_div_le_one_div_of_le (by positivity) hS_ge
        _ = (2 : ℝ) ^ (-((ρ : ℝ) / 2 - 1)) := by rw [one_div, ← Real.rpow_neg (by norm_num)]
        _ = 2 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
            rw [show -((ρ : ℝ) / 2 - 1) = 1 + -(ρ : ℝ) / 2 by ring, Real.rpow_add (by norm_num), Real.rpow_one]
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have hL32 : (L : ℝ) ≤ (L : ℝ) ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (L : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h1L32 : (1 : ℝ) ≤ (L : ℝ) ^ (3 / 2 : ℝ) := hL1.trans hL32
    have h2ρ : (2 : ℝ) ^ (-(ρ : ℝ)) ≤ (2 : ℝ) ^ (-(ρ : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [show (0 : ℝ) ≤ ρ by positivity])
    have hcomb : 48 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) + 2 / (S : ℝ) +
          8 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) + 4 * ((112 * (L : ℝ) + 40) * (2 : ℝ) ^ (-(ρ : ℝ))) ≤
        668 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
      have ht1 : 2 / (S : ℝ) ≤ 4 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
        have : 2 / (S : ℝ) ≤ 4 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by rw [show 2 / (S : ℝ) = 2 * (1 / (S : ℝ)) by ring]; linarith
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-(ρ : ℝ) / 2) by positivity]
      have ht2 : 8 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) ≤ 8 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-(ρ : ℝ) / 2) by positivity]
      have ht3 : 4 * ((112 * (L : ℝ) + 40) * (2 : ℝ) ^ (-(ρ : ℝ))) ≤
          608 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
        have h1 : 112 * (L : ℝ) + 40 ≤ 152 * (L : ℝ) ^ (3 / 2 : ℝ) := by linarith
        have := mul_le_mul h1 h2ρ (by positivity) (by positivity)
        linarith
      linarith
    have h23 := h2'.trans (add_le_add (h3.trans h3') le_rfl)
    calc Isum
        ≤ _ := h23
      _ = (R : ℝ) * (K : ℝ) * (M : ℝ) ^ 2 *
            (8 * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) +
              (48 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) + 2 / (S : ℝ) +
                8 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) + 4 * ((112 * (L : ℝ) + 40) * (2 : ℝ) ^ (-(ρ : ℝ))))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- Plug `hIsum` into `h1` and take fourth roots!
  set T0 : ℝ := 2 * ((K : ℝ) * (M : ℝ) * M2 * K2) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2)
  set C4 : ℝ := ((K : ℝ) ^ 3 * (M : ℝ) ^ 2 * M2 ^ 2 * K4) ^ (1 / 4 : ℝ)
  set E1 : ℝ := (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ ((Bs.card - 1 : ℕ) / (4 : ℝ))
  set E2 : ℝ := (L : ℝ) ^ (3 / 8 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 8)
  have hM2nn : 0 ≤ M2 := sum_nonneg fun _ _ => sq_nonneg _
  have hK2nn : 0 ≤ K2 := sum_nonneg fun _ _ => sq_nonneg _
  have hK4nn : 0 ≤ K4 := sum_nonneg fun _ _ => by positivity
  have hbase_nn : 0 ≤ 1 - (2 : ℝ) ^ (-35 : ℤ) := by rw [zpow_neg]; norm_num
  have hT0nn : 0 ≤ T0 := by positivity
  have hC4nn : 0 ≤ C4 := by positivity
  have hE1nn : 0 ≤ E1 := Real.rpow_nonneg hbase_nn _
  have hE2nn : 0 ≤ E2 := by positivity
  have hT0_4 : T0 ^ 4 = 16 * (K : ℝ) ^ 2 * (M : ℝ) ^ 2 / (R : ℝ) ^ 2 * M2 ^ 2 * K2 ^ 2 := by
    have h1' : (((K : ℝ) * (M : ℝ) * M2 * K2) ^ (1 / 2 : ℝ)) ^ 4 = ((K : ℝ) * (M : ℝ) * M2 * K2) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h2' : ((2 : ℝ) ^ (-(ρ : ℝ) / 2)) ^ 4 = 1 / (R : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have : -(ρ : ℝ) / 2 * (4 : ℕ) = -((2 * ρ : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div]
      congr 1; simp only [R]; push_cast; rw [← pow_mul, mul_comm]
    dsimp only [T0]; rw [mul_pow, mul_pow, h1', h2']; ring
  have hC4_4 : C4 ^ 4 = (K : ℝ) ^ 3 * (M : ℝ) ^ 2 * M2 ^ 2 * K4 := by
    dsimp only [C4]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hE1_4 : E1 ^ 4 = (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) := by
    dsimp only [E1]; rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
    have : ((Bs.card - 1 : ℕ) : ℝ) / 4 * (4 : ℕ) = ((Bs.card - 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  have hE2_4 : E2 ^ 4 = (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
    dsimp only [E2]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
  have hpow4_sum : T0 ^ 4 + (13 * C4 * E1) ^ 4 + (13 * C4 * E2) ^ 4 ≤ (T0 + 13 * C4 * (E1 + E2)) ^ 4 := by
    have hsplit : T0 + 13 * C4 * (E1 + E2) = T0 + 13 * C4 * E1 + 13 * C4 * E2 := by ring
    rw [hsplit]
    have hpair : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 4 + y ^ 4 ≤ (x + y) ^ 4 := fun x y hx hy => by
      have : (x + y) ^ 4 - (x ^ 4 + y ^ 4) = 4 * x ^ 3 * y + 6 * x ^ 2 * y ^ 2 + 4 * x * y ^ 3 := by ring
      nlinarith [pow_nonneg hx 2, pow_nonneg hy 2, pow_nonneg hx 3, pow_nonneg hy 3]
    have ha := hpair T0 (13 * C4 * E1) hT0nn (by positivity)
    have hb := hpair (T0 + 13 * C4 * E1) (13 * C4 * E2) (by positivity) (by positivity)
    linarith
  refine h1.trans (le_trans ?_ hpow4_sum)
  have hRne : (R : ℝ) ≠ 0 := by positivity
  have hstep1' : 8 * (K : ℝ) ^ 2 * (M : ℝ) ^ 2 / (R : ℝ) ^ 2 * M2 ^ 2 * K2 ^ 2 +
        32 * (K : ℝ) ^ 2 / (R : ℝ) * M2 ^ 2 * K4 * Isum ≤
      8 * (K : ℝ) ^ 2 * (M : ℝ) ^ 2 / (R : ℝ) ^ 2 * M2 ^ 2 * K2 ^ 2 +
        32 * (K : ℝ) ^ 3 * (M : ℝ) ^ 2 * M2 ^ 2 * K4 * (8 * E1 ^ 4 + 668 * E2 ^ 4) := by
    apply add_le_add le_rfl
    calc 32 * (K : ℝ) ^ 2 / (R : ℝ) * M2 ^ 2 * K4 * Isum
        ≤ 32 * (K : ℝ) ^ 2 / (R : ℝ) * M2 ^ 2 * K4 *
            ((R : ℝ) * (K : ℝ) * (M : ℝ) ^ 2 *
              (8 * (1 - (2 : ℝ) ^ (-35 : ℤ)) ^ (Bs.card - 1) +
                668 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hIsum (by positivity)
      _ = 32 * (K : ℝ) ^ 3 * (M : ℝ) ^ 2 * M2 ^ 2 * K4 * (8 * E1 ^ 4 + 668 * E2 ^ 4) := by
          rw [hE1_4, hE2_4]; field_simp
  refine hstep1'.trans ?_
  have hE1p : (13 * C4 * E1) ^ 4 = 28561 * C4 ^ 4 * E1 ^ 4 := by ring
  have hE2p : (13 * C4 * E2) ^ 4 = 28561 * C4 ^ 4 * E2 ^ 4 := by ring
  rw [hT0_4, hE1p, hE2p, hC4_4]
  have hX : 0 ≤ (K : ℝ) ^ 2 * (M : ℝ) ^ 2 / (R : ℝ) ^ 2 * M2 ^ 2 * K2 ^ 2 := by positivity
  have hY1 : 0 ≤ (K : ℝ) ^ 3 * (M : ℝ) ^ 2 * M2 ^ 2 * K4 * E1 ^ 4 := by positivity
  have hY2 : 0 ≤ (K : ℝ) ^ 3 * (M : ℝ) ^ 2 * M2 ^ 2 * K4 * E2 ^ 4 := by positivity
  have hLHS : 8 * (K : ℝ) ^ 2 * (M : ℝ) ^ 2 / (R : ℝ) ^ 2 * M2 ^ 2 * K2 ^ 2 +
      32 * (K : ℝ) ^ 3 * (M : ℝ) ^ 2 * M2 ^ 2 * K4 * (8 * E1 ^ 4 + 668 * E2 ^ 4) =
      8 * ((K : ℝ) ^ 2 * (M : ℝ) ^ 2 / (R : ℝ) ^ 2 * M2 ^ 2 * K2 ^ 2) +
      256 * ((K : ℝ) ^ 3 * (M : ℝ) ^ 2 * M2 ^ 2 * K4 * E1 ^ 4) +
      21376 * ((K : ℝ) ^ 3 * (M : ℝ) ^ 2 * M2 ^ 2 * K4 * E2 ^ 4) := by ring
  have hRHS : 16 * (K : ℝ) ^ 2 * (M : ℝ) ^ 2 / (R : ℝ) ^ 2 * M2 ^ 2 * K2 ^ 2 +
      28561 * ((K : ℝ) ^ 3 * (M : ℝ) ^ 2 * M2 ^ 2 * K4) * E1 ^ 4 +
      28561 * ((K : ℝ) ^ 3 * (M : ℝ) ^ 2 * M2 ^ 2 * K4) * E2 ^ 4 =
      16 * ((K : ℝ) ^ 2 * (M : ℝ) ^ 2 / (R : ℝ) ^ 2 * M2 ^ 2 * K2 ^ 2) +
      28561 * ((K : ℝ) ^ 3 * (M : ℝ) ^ 2 * M2 ^ 2 * K4 * E1 ^ 4) +
      28561 * ((K : ℝ) ^ 3 * (M : ℝ) ^ 2 * M2 ^ 2 * K4 * E2 ^ 4) := by ring
  linarith

end DigitSums.D8RowMidband9

#print axioms DigitSums.D8RowMidband9.midband_unsmooth_diag_err
#print axioms DigitSums.D8RowMidband9.midband_step5
#print axioms DigitSums.D8RowMidband9.midband_typeII_box
