import Mathlib
import DigitSums.H1.D1220.CovP2Trans

/-!
# Paper 1 v4.3, `thm:covering` (P2), clause 4 (Type I, level `1 - ε`) from (b3) (seat D1220)

The frozen clause `Covering.Spec_thm_covering_P2_typeI` is an alias of `Spec.typeIStatement`
(frozen `thm:typeI-level-one`, real cut-offs `U₀, Q₀`, sums over `v` with `L ≤ uv ≤ U`,
`τ_k = ζ^k`). Paper (P2) bullet 4 is "in the sense of Theorem `thm:typeI-level-one`" (l. 103),
and its proof cites (b3) (l. 2088). We derive it from the frozen (b3) statement
`SpecB1B5.SpecB3_typeI` (natural cut-offs, sums over `m ∈ [L, R)` with `u ∣ m`, recursive `τ_k`).
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.CovP2

open DigitSums.H1.Spec

/-- The two divisor functions agree. -/
lemma tauK_eq_zeta_pow (k u : ℕ) :
    SpecB1B5.tauK k u = ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) u := by
  induction k generalizing u with
  | zero =>
    simp [SpecB1B5.tauK, ArithmeticFunction.one_apply]
  | succ k ih =>
    rw [pow_succ, SpecB1B5.tauK]
    simp only [ih]
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun i j => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) i *
        (ArithmeticFunction.zeta : ArithmeticFunction ℕ) j)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hpos : 0 < u / i := Nat.div_pos (Nat.divisor_le hi) (Nat.pos_of_mem_divisors hi)
    rw [ArithmeticFunction.zeta_apply, if_neg hpos.ne', mul_one]

lemma tauK_real_eq (k u : ℕ) : (SpecB1B5.tauK k u : ℝ) = Spec.tauK k u := by
  rw [tauK_eq_zeta_pow]; rfl

/-- Reindexing `m = u v`. -/
lemma sum_uv (F : ℕ → ℂ) (P : ℕ → Prop) [DecidablePred P] (u N L U : ℕ) (hu : 1 ≤ u)
    (hUN : U ≤ N) :
    (∑ v ∈ Finset.range (N + 1), if L ≤ u * v ∧ u * v ≤ U ∧ P (u * v) then F (u * v) else 0) =
      ∑ m ∈ (Finset.Ico L (U + 1)).filter (fun m => u ∣ m ∧ P m), F m := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun v _ => u * v) ?_ ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_Ico.2 ⟨hv.2.1, Nat.lt_succ_of_le hv.2.2.1⟩, dvd_mul_right u v, hv.2.2.2⟩
  · intro v₁ _ v₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hu h
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Ico] at hm
    obtain ⟨⟨hLm, hmU⟩, ⟨k, rfl⟩, hP⟩ := hm
    refine ⟨k, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    have hk : k ≤ u * k := Nat.le_mul_of_pos_left k hu
    exact ⟨by omega, hLm, by omega, hP⟩
  · intro v _; rfl

lemma typeIInner_eq (F : ℕ → ℂ) (α : ℕ → ℂ) (U0 : ℝ) (N L U q a : ℕ) (hUN : U ≤ N) :
    typeIInner F α U0 N L U q a =
      SpecB1B5.typeIDisc F (SpecB1B5.discInterval L (U + 1)) ⌊U0⌋₊ α q a := by
  unfold typeIInner SpecB1B5.typeIDisc SpecB1B5.discInterval
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu1 : 1 ≤ u := (Finset.mem_Icc.1 (Finset.mem_filter.1 hu).1).1
  rw [one_div]
  congr 2
  · exact sum_uv F (fun m => m ≡ a [MOD q]) u N L U hu1 hUN
  · congr 1
    exact sum_uv F (fun m => Nat.Coprime m q) u N L U hu1 hUN

lemma typeIDisc_mod (F : ℕ → ℂ) (I : Finset ℕ) (U0 : ℕ) (α : ℕ → ℂ) (q a : ℕ) :
    SpecB1B5.typeIDisc F I U0 α q (a % q) = SpecB1B5.typeIDisc F I U0 α q a := by
  unfold SpecB1B5.typeIDisc; simp [Nat.mod_mod]

lemma typeIDisc_empty (F : ℕ → ℂ) (L U U0 : ℕ) (α : ℕ → ℂ) (q a : ℕ) (h : U + 1 < L) :
    SpecB1B5.typeIDisc F (SpecB1B5.discInterval L (U + 1)) U0 α q a = 0 := by
  unfold SpecB1B5.typeIDisc SpecB1B5.discInterval
  rw [Finset.Ico_eq_empty (by omega)]; simp

/-- **(P2) clause 4 (Type I level `1 - ε`) from the frozen (b3) statement.** -/
theorem p2_typeI_of_b3
    (hB3 : ∀ b r d C0 ε A, SpecB1B5.SpecB3_typeI b r d C0 ε A) :
    Covering.Spec_thm_covering_P2_typeI := by
  intro b r d C0 hb hr hd hC0 ε hε hε1 A hA
  obtain ⟨C, hC, hCb⟩ := hB3 b r d C0 ε A hb hr hd hC0 hε hε1 hA
  refine ⟨C, fun n hn t Q Qs v hQ hQs L U hL hU U0 Q0 hU0 hQ0 hUQ α hα a ha => ?_⟩
  have hUN : U ≤ b ^ n := hU.le
  have hα' : ∀ u, ‖α u‖ ≤ (SpecB1B5.tauK C0 u : ℝ) := fun u => by
    rw [tauK_real_eq]; exact hα u
  have hfl : ((⌊U0⌋₊ : ℕ) : ℝ) * ((⌊Q0⌋₊ : ℕ) : ℝ) ≤ (((b ^ n : ℕ) : ℝ)) ^ (1 - ε) := by
    push_cast
    exact (mul_le_mul (Nat.floor_le (by linarith)) (Nat.floor_le (by linarith))
      (by positivity) (by linarith)).trans hUQ
  have hterm : ∀ q ∈ (Finset.Icc 1 ⌊Q0⌋₊).filter (fun q => Nat.Coprime q (rad (b * r))),
      ‖typeIInner (digitF b r n t Q Qs v) α U0 (b ^ n) L U q (a q)‖ ≤
        SpecB1B5.maxUnitNorm q (fun a => SpecB1B5.typeIDisc
          (SpecB1B5.polyCellTest b r n t Q Qs v) (SpecB1B5.discInterval L (U + 1)) ⌊U0⌋₊ α q a) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.1 (Finset.mem_filter.1 hq).1).1
    have hF : digitF b r n t Q Qs v = SpecB1B5.polyCellTest b r n t Q Qs v :=
      funext (digitF_eq_polyCellTest b r n t Q Qs v)
    rw [typeIInner_eq _ _ _ _ _ _ _ _ hUN, hF]
    exact le_maxUnitNorm _ q (a q) hq1 (ha q) (typeIDisc_mod _ _ _ _ _ _)
  by_cases hLU : L ≤ U + 1
  · have hmain := hCb n hn t Q Qs v hQ hQs L (U + 1) hL hLU hU ⌊U0⌋₊ ⌊Q0⌋₊ α hfl hα'
    refine (Finset.sum_le_sum hterm).trans (hmain.trans (le_of_eq ?_))
    push_cast; rfl
  · refine (Finset.sum_le_sum hterm).trans (le_trans (le_of_eq (Finset.sum_eq_zero ?_))
      (by positivity))
    intro q _
    have : (fun a => SpecB1B5.typeIDisc (SpecB1B5.polyCellTest b r n t Q Qs v)
        (SpecB1B5.discInterval L (U + 1)) ⌊U0⌋₊ α q a) = fun _ => 0 := by
      funext a'; exact typeIDisc_empty _ _ _ _ _ _ _ (by omega)
    rw [this]; unfold SpecB1B5.maxUnitNorm; simp

end DigitSums.H1.CovP2
