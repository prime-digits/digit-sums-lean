import Mathlib
import DigitSums.H1.D1220.CovP2Trans

/-!
# Paper 1 v4.3, `thm:covering` (P2), clauses 2 and 3 from (b1), (b2) (seat D1220)

* Clause 2 (`1/3 - ε`, all coprime moduli) and clause 3 (`1/2 - ε`, well-factorable) of
  `Covering.Spec_thm_covering_P2` for `f ∈ {Λ, μ, λ}` are the displays `eq:full-level-unfactored`
  and `eq:full-level-wf` of (b1)/(b2) (paper l. 2088), after: `ε ↦ min(ε, 1/200)` (the (b1)/(b2)
  specs need `ε < 1/100`, (P2) allows `ε < 1/10`), range monotonicity, `Delta` ↔ `deltaDisc`,
  the residue choice `a(q)` ↔ max over units, and covering-`IsWellFactorable` ↔ order-`1`
  `SpecB1B5.IsWellFactorable`.
* `f = 1_P` from `f = Λ`: `1_P = Λ · (1/log) - E` (`E` = proper prime powers), Abel summation in
  the interval endpoint, and the trivial bound for `E` (paper l. 2089).
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.CovP2

open DigitSums.H1.Spec

/-! ## 0. Real-number bookkeeping -/

lemma bn_ge_one (b n : ℕ) (hb : 2 ≤ b) : (1 : ℝ) ≤ (b : ℝ) ^ n :=
  one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))

lemma floor_rpow_mono (b n : ℕ) (hb : 2 ≤ b) {x y : ℝ} (hxy : x ≤ y) :
    ⌊((b : ℝ) ^ n) ^ x⌋₊ ≤ ⌊(((b ^ n : ℕ) : ℝ)) ^ y⌋₊ := by
  push_cast
  exact Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (bn_ge_one b n hb) hxy)

lemma log2_le (b n U : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n) (hU : U < b ^ n) :
    Nat.log 2 U + 1 ≤ 2 * b * n := by
  have h1 : b ^ n < 2 ^ (b * n) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left (Nat.lt_two_pow_self) (by omega)
  have h2 : Nat.log 2 U < b * n := by
    rcases Nat.eq_zero_or_pos U with h0 | h0
    · subst h0; simp; exact ⟨by omega, by omega⟩
    exact Nat.log_lt_of_lt_pow h0.ne' (hU.trans h1)
  have : 1 ≤ b * n := Nat.mul_pos (by omega) hn
  nlinarith

lemma sqrt_le (b n U : ℕ) (hU : U < b ^ n) :
    ((Nat.sqrt U + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((b : ℝ) ^ n) := by
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ n := by
    have : 1 ≤ b ^ n := by omega
    exact_mod_cast this
  have h1 : ((Nat.sqrt U : ℕ) : ℝ) ≤ Real.sqrt ((b : ℝ) ^ n) := by
    apply Real.le_sqrt_of_sq_le
    have : Nat.sqrt U * Nat.sqrt U ≤ U := Nat.sqrt_le U
    have h2 : ((Nat.sqrt U : ℕ) : ℝ) ^ 2 ≤ (U : ℝ) := by exact_mod_cast (by nlinarith)
    have h3 : (U : ℝ) ≤ (b : ℝ) ^ n := by exact_mod_cast hU.le
    linarith
  have h4 : (1 : ℝ) ≤ Real.sqrt ((b : ℝ) ^ n) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hX
  push_cast; linarith

/-- The prime-power error is `≪ N n^{-A}` over `≤ N^{1/2-ε}` moduli. -/
lemma ppp_error (b : ℕ) (hb : 2 ≤ b) (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ U : ℕ, U < b ^ n → ∀ D : ℝ, 0 ≤ D →
      D ≤ ((b : ℝ) ^ n) ^ (1 / 2 - ε) →
      D * (2 * (((Nat.sqrt U + 1) * (Nat.log 2 U + 1) : ℕ) : ℝ)) ≤
        K * (b : ℝ) ^ n * (n : ℝ) ^ (-A) := by
  obtain ⟨K0, hK0, hK0b⟩ := poly_le_exp b hb ε A hε hA.le
  refine ⟨8 * b * K0, by positivity, fun n hn U hU D hD0 hD => ?_⟩
  set X : ℝ := (b : ℝ) ^ n
  have hX1 : 1 ≤ X := bn_ge_one b n hb
  have hX0 : 0 < X := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := sqrt_le b n U hU
  have hl : ((Nat.log 2 U + 1 : ℕ) : ℝ) ≤ 2 * b * n := by exact_mod_cast log2_le b n U hb hn hU
  have hP : (((Nat.sqrt U + 1) * (Nat.log 2 U + 1) : ℕ) : ℝ) ≤
      2 * Real.sqrt X * (2 * b * n) := by
    push_cast at hs hl ⊢
    exact mul_le_mul hs hl (by positivity) (by positivity)
  have hsq : Real.sqrt X = X ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow X
  have hkey : X ^ (1 / 2 - ε) * Real.sqrt X * X ^ ε = X := by
    rw [hsq, ← Real.rpow_add hX0, ← Real.rpow_add hX0,
      show (1 / 2 - ε + 1 / 2 + ε) = (1 : ℝ) by ring, Real.rpow_one]
  have hY : 0 < X ^ ε := Real.rpow_pos_of_pos hX0 ε
  have hnA : (n : ℝ) = (n : ℝ) ^ (1 + A) * (n : ℝ) ^ (-A) := by
    rw [← Real.rpow_add hn0]; norm_num
  have hbig := hK0b n hn
  calc D * (2 * (((Nat.sqrt U + 1) * (Nat.log 2 U + 1) : ℕ) : ℝ))
      ≤ X ^ (1 / 2 - ε) * (2 * (2 * Real.sqrt X * (2 * b * n))) :=
        mul_le_mul hD (by linarith) (by positivity) (by positivity)
    _ = 8 * b * (X ^ (1 / 2 - ε) * Real.sqrt X) * (n : ℝ) := by ring
    _ = 8 * b * (X / X ^ ε) * ((n : ℝ) ^ (1 + A) * (n : ℝ) ^ (-A)) := by
        have hdiv : X ^ (1 / 2 - ε) * Real.sqrt X = X / X ^ ε := by
          rw [eq_div_iff hY.ne']; exact hkey
        rw [hdiv, ← hnA]
    _ ≤ 8 * b * (X / X ^ ε) * ((K0 * X ^ ε) * (n : ℝ) ^ (-A)) := by
        gcongr
    _ = 8 * b * K0 * X * (n : ℝ) ^ (-A) := by field_simp
    _ = _ := rfl

/-! ## 1. Clause 2 (`1/3 - ε`) -/

/-- Translation of `LevelThirdUnfactored` (b1/b2 form) to the (P2) form at any `ε ≥ ε'`. -/
lemma third_of_level (f : ℕ → ℝ) (g : ℕ → ℂ) (hg : ∀ m, 1 ≤ m → g m = (f m : ℂ))
    (b r d : ℕ) (hb : 2 ≤ b) (ε ε' A : ℝ) (hεε : ε' ≤ ε)
    (hlev : SpecB1B5.LevelThirdUnfactored f b r d ε' A) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (t : ℕ) (Q : MvPolynomial (Fin n) ℤ) (Qs : Fin t → MvPolynomial (Fin n) ℤ)
      (v : Fin t → ℤ), Q.totalDegree ≤ d → (∀ j, (Qs j).totalDegree ≤ d) →
    ∀ (L U : ℕ), 1 ≤ L → U < b ^ n →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ (Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 3 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (rad (b * r))),
        ‖Delta (fun m => g m * digitF b r n t Q Qs v m) L U q (a q)‖
        ≤ K * (b : ℝ) ^ n * (n : ℝ) ^ (-A) := by
  obtain ⟨C, hC, hCb⟩ := hlev
  refine ⟨C, hC, fun n hn t Q Qs v hQ hQs L U hL hU a ha => ?_⟩
  have hRHS : 0 ≤ C * (b : ℝ) ^ n * (n : ℝ) ^ (-A) := by positivity
  by_cases hLU : L ≤ U + 1
  · have hmain := hCb n hn t Q Qs v hQ hQs L (U + 1) hL hLU hU
    have hfg : ∀ m, L ≤ m → m ≤ U →
        g m * digitF b r n t Q Qs v m = (f m : ℂ) * SpecB1B5.polyCellTest b r n t Q Qs v m := by
      intro m hm _; rw [hg m (hL.trans hm), digitF_eq_polyCellTest]
    calc _ ≤ ∑ q ∈ (Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 3 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (rad (b * r))), SpecB1B5.maxUnitNorm q
            (fun a => SpecB1B5.deltaDisc f (SpecB1B5.polyCellTest b r n t Q Qs v)
              (SpecB1B5.discInterval L (U + 1)) q a) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : 1 ≤ q := (Finset.mem_Icc.1 (Finset.mem_filter.1 hq).1).1
          exact delta_le_max f _ _ L U q (a q) hq1 (ha q) hfg
      _ ≤ ∑ q ∈ (Finset.Icc 1 ⌊(((b ^ n : ℕ) : ℝ)) ^ ((1 : ℝ) / 3 - ε')⌋₊).filter
          (fun q => Nat.Coprime q (SpecB1B5.radNat (b * r))), SpecB1B5.maxUnitNorm q
            (fun a => SpecB1B5.deltaDisc f (SpecB1B5.polyCellTest b r n t Q Qs v)
              (SpecB1B5.discInterval L (U + 1)) q a) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => maxUnitNorm_nonneg _ _)
          intro q hq
          rw [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
          refine ⟨⟨hq.1.1, hq.1.2.trans (floor_rpow_mono b n hb (by linarith))⟩, ?_⟩
          rw [← rad_eq_radNat]; exact hq.2
      _ ≤ _ := by
          refine hmain.trans (le_of_eq ?_); push_cast; rfl
  · have h0 : ∀ q, Delta (fun m => g m * digitF b r n t Q Qs v m) L U q (a q) = 0 := by
      intro q
      unfold Delta
      rw [Finset.Icc_eq_empty (by omega)]; simp
    simp only [h0, norm_zero, Finset.sum_const_zero]; exact hRHS

/-- (P2) clause 2 for `1_P` from the clause-2 bound for `Λ`. -/
lemma third_primeInd (b r n t : ℕ) (hb : 2 ≤ b) (Q : MvPolynomial (Fin n) ℤ)
    (Qs : Fin t → MvPolynomial (Fin n) ℤ) (v : Fin t → ℤ) (ε : ℝ) (hε : ε < 1 / 10)
    (L U : ℕ) (hL : 1 ≤ L) (hU : U < b ^ n) (a : ℕ → ℕ) (B E : ℝ)
    (hB : ∀ y ≤ U, ∑ q ∈ (Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 3 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (rad (b * r))),
        ‖Delta (fun m => vonMangoldtC m * digitF b r n t Q Qs v m) L y q (a q)‖ ≤ B)
    (hE : ∀ D : ℝ, 0 ≤ D → D ≤ ((b : ℝ) ^ n) ^ (1 / 2 - ε) →
      D * (2 * (((Nat.sqrt U + 1) * (Nat.log 2 U + 1) : ℕ) : ℝ)) ≤ E) :
    ∑ q ∈ (Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 3 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (rad (b * r))),
        ‖Delta (fun m => primeInd m * digitF b r n t Q Qs v m) L U q (a q)‖
      ≤ wlog 0 * B + E := by
  set S := (Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 3 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (rad (b * r)))
  set F := digitF b r n t Q Qs v
  have hF : ∀ m, ‖F m‖ ≤ 1 := by
    intro m; simp only [F, digitF]
    split_ifs
    · unfold e; rw [Complex.norm_exp]
      simp
    · simp
  have hsplit : ∀ q, Delta (fun m => primeInd m * F m) L U q (a q) =
      Delta (fun m => (vonMangoldtC m * F m) * (wlog m : ℂ)) L U q (a q) -
        Delta (fun m => Epp m * F m) L U q (a q) := by
    intro q
    rw [← delta_sub]
    congr 1; funext m; rw [primeInd_eq]; ring
  have h1 := abel_sum_norm_le (fun m => vonMangoldtC m * F m) wlog wlog_antitone wlog_nonneg
    S a L U B hB
  have h2 : ∑ q ∈ S, ‖Delta (fun m => Epp m * F m) L U q (a q)‖ ≤
      (S.card : ℝ) * (2 * (((Nat.sqrt U + 1) * (Nat.log 2 U + 1) : ℕ) : ℝ)) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.1 (Finset.mem_filter.1 hq).1).1
    exact delta_Epp_le F hF L U q (a q) hq1 hL
  have hcard : (S.card : ℝ) ≤ ((b : ℝ) ^ n) ^ (1 / 2 - ε) := by
    have hX := bn_ge_one b n hb
    calc (S.card : ℝ) ≤ ((Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 3 - ε)⌋₊).card : ℝ) := by
          have hc : S.card ≤ (Finset.Icc 1 ⌊((b : ℝ) ^ n) ^ (1 / 3 - ε)⌋₊).card :=
            Finset.card_filter_le _ _
          exact Nat.cast_le.2 hc
      _ = (⌊((b : ℝ) ^ n) ^ (1 / 3 - ε)⌋₊ : ℝ) := by simp
      _ ≤ ((b : ℝ) ^ n) ^ (1 / 3 - ε) := Nat.floor_le (by positivity)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  calc _ ≤ ∑ q ∈ S, (‖Delta (fun m => (vonMangoldtC m * F m) * (wlog m : ℂ)) L U q (a q)‖ +
          ‖Delta (fun m => Epp m * F m) L U q (a q)‖) :=
        Finset.sum_le_sum fun q _ => by rw [hsplit]; exact norm_sub_le _ _
    _ ≤ wlog 0 * B + E := by
        rw [Finset.sum_add_distrib]
        exact add_le_add h1 (h2.trans (hE _ (Nat.cast_nonneg _) hcard))

end DigitSums.H1.CovP2
