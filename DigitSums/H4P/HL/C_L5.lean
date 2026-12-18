import Mathlib

/-!
# Node L5 (Duet C): the logic of the proof of `thm:reduction`

Blueprint node **L5** (paper v3, lines 506–520; `BLUEPRINT.md` §1d), "MATHLIB-READY (logic
only)": after `eq:y-m-avg`, "the Paley–Zygmund / Cauchy–Schwarz inequality against the uniform
`L²` bound `C_k`" gives a `δ²/C_k`-proportion of rich pairs `(y, u)`; Lemma
`lem:w-uniform-peluse` gives each rich pair some `q₀ ∈ [1, Q]`; "pigeonholing `q₀`" gives one
`q` carrying a `1/Q` share of the mass; Lemma `lem:parseval-collapse` bounds that mass by
`O(Q/w²)`, which is a contradiction once `w` is large.

Formalized here, over an arbitrary finite set `P` of pairs (no analytic content; the analytic
inputs enter as hypotheses):
* `paley_zygmund`: if `E_P |Z|² ≤ C` and `|E_P Z| ≥ 2δ` (`δ > 0`) then
  `#{p : |Z_p| ≥ δ} ≥ (δ²/C) #P`;
* `pigeonhole_q`: if every `p ∈ A` has some `q(p) ∈ [1, Q]` with `V_{q(p)}(p) ≥ c` (`V ≥ 0`), then
  some `q₀ ∈ [1, Q]` has `∑_{p∈A} V_{q₀}(p) ≥ #A c / Q`;
* `reduction_contradiction` (**L5**): with `E_P|Z|² ≤ C`, `|E_P Z| ≥ 2δ`, the conclusion of
  `lem:w-uniform-peluse` on rich pairs (`|Z_p| ≥ δ ⇒ ∃ q ∈ [1,Q], V_q(p) ≥ c₁`) and the upper
  bound of `lem:parseval-collapse` (`E_P V_q ≤ B` for every `q ∈ [1,Q]`):
  `δ² c₁ / (C Q) ≤ B`; `reduction_contradiction'`: hence `B < δ² c₁/(C Q)` is impossible, which
  is the paper's choice (iii) of `w` (`B = O(Q/w²)`).
-/

open Finset

namespace DigitSums.H4P.HL.C

/-- **L5, Paley–Zygmund.** -/
theorem paley_zygmund {ι : Type*} (P : Finset ι) (Z : ι → ℂ) (C δ : ℝ) (hC : 0 < C)
    (hδ : 0 < δ) (h2 : ∑ p ∈ P, ‖Z p‖ ^ 2 ≤ C * P.card)
    (h1 : 2 * δ * P.card ≤ ‖∑ p ∈ P, Z p‖) :
    δ ^ 2 / C * P.card ≤ ((P.filter (fun p => δ ≤ ‖Z p‖)).card : ℝ) := by
  classical
  set A := P.filter (fun p => δ ≤ ‖Z p‖) with hA
  have hsplit : ∑ p ∈ P, Z p = ∑ p ∈ A, Z p + ∑ p ∈ P.filter (fun p => ¬ δ ≤ ‖Z p‖), Z p :=
    (sum_filter_add_sum_filter_not P _ _).symm
  have hsmall : ‖∑ p ∈ P.filter (fun p => ¬ δ ≤ ‖Z p‖), Z p‖ ≤ δ * P.card := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ P.filter (fun p => ¬ δ ≤ ‖Z p‖), ‖Z p‖
        ≤ ∑ _p ∈ P.filter (fun p => ¬ δ ≤ ‖Z p‖), δ :=
          sum_le_sum fun p hp => le_of_lt (not_le.mp (mem_filter.mp hp).2)
      _ = δ * (P.filter (fun p => ¬ δ ≤ ‖Z p‖)).card := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ δ * P.card := mul_le_mul_of_nonneg_left
          (by exact_mod_cast card_filter_le _ _) hδ.le
  have hbig : δ * P.card ≤ ∑ p ∈ A, ‖Z p‖ := by
    have : δ * P.card ≤ ‖∑ p ∈ A, Z p‖ := by
      have := norm_add_le (∑ p ∈ A, Z p) (∑ p ∈ P.filter (fun p => ¬ δ ≤ ‖Z p‖), Z p)
      rw [← hsplit] at this
      linarith
    exact this.trans (norm_sum_le _ _)
  have hcs : (∑ p ∈ A, ‖Z p‖) ^ 2 ≤ A.card * ∑ p ∈ A, ‖Z p‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  have hAP : ∑ p ∈ A, ‖Z p‖ ^ 2 ≤ ∑ p ∈ P, ‖Z p‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hN0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have key : (δ * P.card) ^ 2 ≤ A.card * (C * P.card) := by
    calc (δ * P.card) ^ 2 ≤ (∑ p ∈ A, ‖Z p‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hbig 2
      _ ≤ A.card * ∑ p ∈ A, ‖Z p‖ ^ 2 := hcs
      _ ≤ A.card * (C * P.card) := mul_le_mul_of_nonneg_left (hAP.trans h2) hA0
  rcases eq_or_lt_of_le hN0 with h0 | hpos
  · rw [← h0]; simp
  · rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    have : δ ^ 2 * P.card * P.card ≤ A.card * C * P.card := by nlinarith
    nlinarith

/-- **L5, pigeonhole in `q₀`.** -/
theorem pigeonhole_q {ι : Type*} (A : Finset ι) (Q : ℕ) (hQ : 1 ≤ Q) (V : ℕ → ι → ℝ)
    (hV : ∀ q p, 0 ≤ V q p) (c : ℝ) (q : ι → ℕ) (hq : ∀ p ∈ A, q p ∈ Icc 1 Q)
    (hc : ∀ p ∈ A, c ≤ V (q p) p) :
    ∃ q₀ ∈ Icc 1 Q, A.card * c / Q ≤ ∑ p ∈ A, V q₀ p := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have htot : A.card * c ≤ ∑ q₀ ∈ Icc 1 Q, ∑ p ∈ A, V q₀ p := by
    rw [sum_comm]
    calc (A.card : ℝ) * c = ∑ _p ∈ A, c := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ A, V (q p) p := sum_le_sum hc
      _ ≤ ∑ p ∈ A, ∑ q₀ ∈ Icc 1 Q, V q₀ p := by
          apply sum_le_sum; intro p hp
          exact single_le_sum (f := fun q₀ => V q₀ p) (fun q₀ _ => hV q₀ p) (hq p hp)
  have hne : (Icc 1 Q).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hQ⟩⟩
  have hle : ∑ _q₀ ∈ Icc 1 Q, (A.card * c / Q) ≤ ∑ q₀ ∈ Icc 1 Q, ∑ p ∈ A, V q₀ p := by
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    calc (Q : ℝ) * (A.card * c / Q) = A.card * c := by field_simp
      _ ≤ _ := htot
  exact exists_le_of_sum_le hne hle

/-- **L5, the contradiction.** `P` is the set of pairs `(y, u)`, `Z_p = Λ_{I_u}(F^{(y)})`,
`V_q(p) ≥ 0` the `U¹`/Parseval mass at modulus `q` of the pair `p`. Hypotheses: the uniform
second moment `E_P |Z|² ≤ C` (Selberg sieve), `|E_P Z| ≥ 2δ` (the failure of `eq:Vk-goal`
after `eq:y-m-avg`), `lem:w-uniform-peluse` on rich pairs, and `lem:parseval-collapse`
(`E_P V_q ≤ B` for every `q ≤ Q`). Conclusion: `δ² c₁/(C Q) ≤ B`. -/
theorem reduction_contradiction {ι : Type*} (P : Finset ι) (hP : P.Nonempty) (Z : ι → ℂ)
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ)
    (h2 : ∑ p ∈ P, ‖Z p‖ ^ 2 ≤ C * P.card) (h1 : 2 * δ * P.card ≤ ‖∑ p ∈ P, Z p‖)
    (Q : ℕ) (hQ : 1 ≤ Q) (V : ℕ → ι → ℝ) (hV : ∀ q p, 0 ≤ V q p) (c₁ : ℝ) (hc₁ : 0 ≤ c₁)
    (hpel : ∀ p ∈ P, δ ≤ ‖Z p‖ → ∃ q ∈ Icc 1 Q, c₁ ≤ V q p)
    (B : ℝ) (hcol : ∀ q ∈ Icc 1 Q, ∑ p ∈ P, V q p ≤ B * P.card) :
    δ ^ 2 * c₁ / (C * Q) ≤ B := by
  classical
  set A := P.filter (fun p => δ ≤ ‖Z p‖) with hA
  have hrich : δ ^ 2 / C * P.card ≤ (A.card : ℝ) := paley_zygmund P Z C δ hC hδ h2 h1
  have hch : ∀ p ∈ A, ∃ q ∈ Icc 1 Q, c₁ ≤ V q p := fun p hp =>
    hpel p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  choose! qf hqf hcf using hch
  obtain ⟨q₀, hq₀, hmass⟩ := pigeonhole_q A Q hQ V hV c₁ qf hqf hcf
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNr : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have hsub : ∑ p ∈ A, V q₀ p ≤ ∑ p ∈ P, V q₀ p :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hV _ _)
  have hchain : δ ^ 2 / C * P.card * c₁ / Q ≤ B * P.card := by
    calc δ ^ 2 / C * P.card * c₁ / Q ≤ A.card * c₁ / Q := by
          apply div_le_div_of_nonneg_right _ hQr.le
          exact mul_le_mul_of_nonneg_right hrich hc₁
      _ ≤ ∑ p ∈ A, V q₀ p := hmass
      _ ≤ ∑ p ∈ P, V q₀ p := hsub
      _ ≤ B * P.card := hcol q₀ hq₀
  have : δ ^ 2 * c₁ / (C * Q) * P.card ≤ B * P.card := by
    calc δ ^ 2 * c₁ / (C * Q) * P.card = δ ^ 2 / C * P.card * c₁ / Q := by
          field_simp
      _ ≤ B * P.card := hchain
  exact le_of_mul_le_mul_right this hNr

/-- **L5, contrapositive form**: the choice (iii) of `w` in the paper, `B < δ² c₁/(C Q)`,
contradicts the hypotheses of `reduction_contradiction`. -/
theorem reduction_contradiction' {ι : Type*} (P : Finset ι) (hP : P.Nonempty) (Z : ι → ℂ)
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ)
    (h2 : ∑ p ∈ P, ‖Z p‖ ^ 2 ≤ C * P.card)
    (Q : ℕ) (hQ : 1 ≤ Q) (V : ℕ → ι → ℝ) (hV : ∀ q p, 0 ≤ V q p) (c₁ : ℝ) (hc₁ : 0 ≤ c₁)
    (hpel : ∀ p ∈ P, δ ≤ ‖Z p‖ → ∃ q ∈ Icc 1 Q, c₁ ≤ V q p)
    (B : ℝ) (hcol : ∀ q ∈ Icc 1 Q, ∑ p ∈ P, V q p ≤ B * P.card)
    (hw : B < δ ^ 2 * c₁ / (C * Q)) :
    ‖∑ p ∈ P, Z p‖ < 2 * δ * P.card := by
  by_contra h
  have := reduction_contradiction P hP Z C δ hC hδ h2 (not_lt.mp h) Q hQ V hV c₁ hc₁ hpel B hcol
  linarith

end DigitSums.H4P.HL.C

#print axioms DigitSums.H4P.HL.C.paley_zygmund
#print axioms DigitSums.H4P.HL.C.pigeonhole_q
#print axioms DigitSums.H4P.HL.C.reduction_contradiction
#print axioms DigitSums.H4P.HL.C.reduction_contradiction'
