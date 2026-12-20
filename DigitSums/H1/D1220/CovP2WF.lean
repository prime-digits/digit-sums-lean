import Mathlib
import DigitSums.H1.D1220.CovP2Level

/-!
# Paper 1 v4.3, `thm:covering` (P2), clause 3 (well-factorable, `1/2 - ε`) glue (seat D1220)
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.CovP2

open DigitSums.H1.Spec

/-- Translation of `LevelHalfWF` (b1/b2 form, order `C₀ = 1`) to the (P2) clause-3 form. -/
lemma wf_of_level (f : ℕ → ℝ) (g : ℕ → ℂ) (hg : ∀ m, 1 ≤ m → g m = (f m : ℂ))
    (b r d : ℕ) (hb : 2 ≤ b) (ε ε' A : ℝ) (hεε : ε' ≤ ε) (hε2 : ε ≤ 1 / 2)
    (hlev : SpecB1B5.LevelHalfWF f b r d 1 ε' A) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (t : ℕ) (Q : MvPolynomial (Fin n) ℤ) (Qs : Fin t → MvPolynomial (Fin n) ℤ)
      (v : Fin t → ℤ), Q.totalDegree ≤ d → (∀ j, (Qs j).totalDegree ≤ d) →
    ∀ (L U a : ℕ), 1 ≤ L → U < b ^ n → 1 ≤ a →
    ∀ (lam : ℕ → ℝ), Covering.IsWellFactorable (((b : ℝ) ^ n) ^ (1 / 2 - ε)) lam →
      ‖∑ q ∈ (Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 2 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (rad (b * r) * a)),
        (lam q : ℂ) * Delta (fun m => g m * digitF b r n t Q Qs v m) L U q a‖
        ≤ K * (b : ℝ) ^ n * (n : ℝ) ^ (-A) := by
  obtain ⟨C, hC, hCb⟩ := hlev
  refine ⟨C, hC, fun n hn t Q Qs v hQ hQs L U a hL hU ha lam hwf => ?_⟩
  have hRHS : 0 ≤ C * (b : ℝ) ^ n * (n : ℝ) ^ (-A) := by positivity
  have hX := bn_ge_one b n hb
  by_cases hLU : L ≤ U + 1
  · have hQ01 : (1 : ℝ) ≤ ((b : ℝ) ^ n) ^ (1 / 2 - ε) :=
      Real.one_le_rpow hX (by linarith)
    have hQ0le : ((b : ℝ) ^ n) ^ (1 / 2 - ε) ≤ (((b ^ n : ℕ) : ℝ)) ^ ((1 : ℝ) / 2 - ε') := by
      push_cast; exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    have hmain := hCb n hn t Q Qs v hQ hQs L (U + 1) hL hLU hU (a : ℤ)
      (by exact_mod_cast (by omega : a ≠ 0)) _ (fun q => (lam q : ℂ)) hQ01 hQ0le
      (wf_to_B1B5 hwf)
    have hfg : ∀ m, L ≤ m → m ≤ U →
        g m * digitF b r n t Q Qs v m = (f m : ℂ) * SpecB1B5.polyCellTest b r n t Q Qs v m := by
      intro m hm _; rw [hg m (hL.trans hm), digitF_eq_polyCellTest]
    have heq : ∑ q ∈ (Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 2 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (rad (b * r) * a)),
        (lam q : ℂ) * Delta (fun m => g m * digitF b r n t Q Qs v m) L U q a =
        ∑ q ∈ (Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 2 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (SpecB1B5.radNat (b * r)) ∧ Nat.Coprime q (a : ℤ).natAbs),
        (fun q => (lam q : ℂ)) q * SpecB1B5.deltaDisc f (SpecB1B5.polyCellTest b r n t Q Qs v)
          (SpecB1B5.discInterval L (U + 1)) q ((a : ℤ).natAbs % q) := by
      have hfil : (Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 2 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (rad (b * r) * a)) =
          (Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 2 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (SpecB1B5.radNat (b * r)) ∧ Nat.Coprime q (a : ℤ).natAbs) := by
        refine Finset.filter_congr fun q _ => ?_
        rw [Nat.coprime_mul_iff_right, rad_eq_radNat, Int.natAbs_natCast]
      rw [hfil]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Int.natAbs_natCast, deltaDisc_mod, delta_eq_deltaDisc f _ _ L U q a hfg]
    rw [heq]
    refine hmain.trans (le_of_eq ?_); push_cast; rfl
  · have h0 : ∀ q, Delta (fun m => g m * digitF b r n t Q Qs v m) L U q a = 0 := by
      intro q
      unfold Delta
      rw [Finset.Icc_eq_empty (by omega)]; simp
    simp only [h0, mul_zero, Finset.sum_const_zero, norm_zero]; exact hRHS

/-- (P2) clause 3 for `1_P` from the clause-3 bound for `Λ`. -/
lemma wf_primeInd (b r n t : ℕ) (hb : 2 ≤ b) (Q : MvPolynomial (Fin n) ℤ)
    (Qs : Fin t → MvPolynomial (Fin n) ℤ) (v : Fin t → ℤ) (ε : ℝ) (hε2 : ε ≤ 1 / 2)
    (L U a : ℕ) (hL : 1 ≤ L) (lam : ℕ → ℝ)
    (hwf : Covering.IsWellFactorable (((b : ℝ) ^ n) ^ (1 / 2 - ε)) lam) (B E : ℝ)
    (hB : ∀ y ≤ U, ‖∑ q ∈ (Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 2 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (rad (b * r) * a)),
        (lam q : ℂ) * Delta (fun m => vonMangoldtC m * digitF b r n t Q Qs v m) L y q a‖ ≤ B)
    (hE : ∀ D : ℝ, 0 ≤ D → D ≤ ((b : ℝ) ^ n) ^ (1 / 2 - ε) →
      D * (2 * (((Nat.sqrt U + 1) * (Nat.log 2 U + 1) : ℕ) : ℝ)) ≤ E) :
    ‖∑ q ∈ (Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 2 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (rad (b * r) * a)),
        (lam q : ℂ) * Delta (fun m => primeInd m * digitF b r n t Q Qs v m) L U q a‖
      ≤ wlog 0 * B + E := by
  set S := (Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 2 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (rad (b * r) * a))
  set F := digitF b r n t Q Qs v
  have hX := bn_ge_one b n hb
  have hD1 : (1 : ℝ) ≤ ((b : ℝ) ^ n) ^ (1 / 2 - ε) := Real.one_le_rpow hX (by linarith)
  have hF : ∀ m, ‖F m‖ ≤ 1 := by
    intro m; simp only [F, digitF]
    split_ifs
    · unfold e; rw [Complex.norm_exp]
      simp
    · simp
  have hsplit : ∑ q ∈ S, (lam q : ℂ) * Delta (fun m => primeInd m * F m) L U q a =
      ∑ q ∈ S, (lam q : ℂ) * Delta (fun m => (vonMangoldtC m * F m) * (wlog m : ℂ)) L U q a -
        ∑ q ∈ S, (lam q : ℂ) * Delta (fun m => Epp m * F m) L U q a := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_sub, ← delta_sub]
    congr 2; funext m; rw [primeInd_eq]; ring
  have h1 := abel_wsum_norm_le (fun m => vonMangoldtC m * F m) wlog wlog_antitone wlog_nonneg
    S (fun q => (lam q : ℂ)) a L U B hB
  have h2 : ‖∑ q ∈ S, (lam q : ℂ) * Delta (fun m => Epp m * F m) L U q a‖ ≤
      (S.card : ℝ) * (2 * (((Nat.sqrt U + 1) * (Nat.log 2 U + 1) : ℕ) : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.1 (Finset.mem_filter.1 hq).1).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |lam q| * ‖Delta (fun m => Epp m * F m) L U q a‖
        ≤ 1 * (2 * (((Nat.sqrt U + 1) * (Nat.log 2 U + 1) : ℕ) : ℝ)) :=
          mul_le_mul (wf_abs_le_one hD1 hwf q) (delta_Epp_le F hF L U q a hq1 hL)
            (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hcard : (S.card : ℝ) ≤ ((b : ℝ) ^ n) ^ (1 / 2 - ε) := by
    calc (S.card : ℝ) ≤ ((Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 2 - ε)⌋₊).card : ℝ) := by
          have hc : S.card ≤ (Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 2 - ε)⌋₊).card :=
            Finset.card_filter_le _ _
          exact Nat.cast_le.2 hc
      _ = (⌊((b : ℝ) ^ n) ^ (1 / 2 - ε)⌋₊ : ℝ) := by simp
      _ ≤ _ := Nat.floor_le (by positivity)
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add h1 (h2.trans (hE _ (Nat.cast_nonneg _) hcard)))

end DigitSums.H1.CovP2
