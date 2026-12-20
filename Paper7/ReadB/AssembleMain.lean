/-
  ReadB/AssembleMain.lean — the one-length theorem: numeric loss bounds ⟹ a rectangle in ∩F.
-/
import Mathlib
import ReadB.Assemble

open Finset Real

namespace ReadB

variable {n k : ℕ}

theorem sum_log_fib_eq {τ' : Type*} [DecidableEq τ'] (E : Finset (Fin n → Bool)) (hE : E.Nonempty)
    (u : (Fin n → Bool) → τ') {m : ℕ} (hm : m ≤ n) :
    ((n.choose m : ℕ) * E.card : ℝ) * Phi E u m
      = ∑ Vx ∈ powersetCard m (univ : Finset (Fin n)) ×ˢ E, Real.log (fib E u Vx.1 Vx.2).card := by
  have hC : ((n.choose m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  have hc : (E.card : ℝ) ≠ 0 := by exact_mod_cast hE.card_pos.ne'
  unfold Phi phi
  rw [sum_product, ← mul_sum]
  field_simp

/-- lem:E0, red part: `P(log|F_red| ≥ rm/2) ≥ r/2` when `Φ_{red}(m) ≥ rm`. -/
theorem count_red {τ' : Type*} [DecidableEq τ'] (E : Finset (Fin n → Bool)) (hE : E.Nonempty)
    (u : (Fin n → Bool) → τ') {m : ℕ} (hm : m ≤ n) (hm0 : 0 < m) {r : ℝ} (hr : 0 ≤ r)
    (hred : r * m ≤ Phi E u m) :
    ((n.choose m : ℕ) * E.card : ℝ) * (r / 2) ≤ (((powersetCard m (univ : Finset (Fin n)) ×ˢ E).filter
      (fun Vx => r / 2 * m ≤ Real.log (fib E u Vx.1 Vx.2).card)).card : ℝ) := by
  classical
  set PV := powersetCard m (univ : Finset (Fin n)) with hPV
  set N := ((n.choose m : ℕ) * E.card : ℝ) with hN
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hC : (0 : ℝ) < (n.choose m : ℕ) := by exact_mod_cast Nat.choose_pos hm
  have hc : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have hN0 : 0 < N := by rw [hN]; positivity
  have hcard : ((PV ×ˢ E).card : ℝ) = N := by
    rw [card_product, hPV, card_powersetCard, card_univ, Fintype.card_fin]; push_cast; rfl
  set G := (PV ×ˢ E).filter (fun Vx => r / 2 * m ≤ Real.log (fib E u Vx.1 Vx.2).card) with hG
  set Bd := (PV ×ˢ E).filter (fun Vx => ¬ (r / 2 * m ≤ Real.log (fib E u Vx.1 Vx.2).card))
    with hBd
  have hS := sum_log_fib_eq E hE u hm
  have hup : ∀ Vx ∈ PV ×ˢ E, Real.log (fib E u Vx.1 Vx.2).card ≤ m := by
    intro Vx hVx
    have hV := (mem_powersetCard.1 (mem_product.1 hVx).1).2
    have hx := (mem_product.1 hVx).2
    have h1 := card_fib_le E u Vx.1 Vx.2
    rw [hV] at h1
    have hpos : (0 : ℝ) < (fib E u Vx.1 Vx.2).card := by
      exact_mod_cast (fib_nonempty hx).card_pos
    calc Real.log (fib E u Vx.1 Vx.2).card ≤ Real.log ((2 : ℝ) ^ m) :=
          Real.log_le_log hpos (by exact_mod_cast h1)
      _ = m * Real.log 2 := by rw [Real.log_pow]
      _ ≤ m := by
          have := Real.log_two_lt_d9
          have : Real.log 2 ≤ 1 := by linarith
          nlinarith
  have hsplit : ∑ Vx ∈ PV ×ˢ E, Real.log (fib E u Vx.1 Vx.2).card
      ≤ G.card * m + Bd.card * (r / 2 * m) := by
    rw [← sum_filter_add_sum_filter_not (PV ×ˢ E)
      (fun Vx => r / 2 * m ≤ Real.log (fib E u Vx.1 Vx.2).card)]
    have h1 : ∑ Vx ∈ G, Real.log (fib E u Vx.1 Vx.2).card ≤ G.card * m := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun Vx hVx => hup Vx (mem_filter.1 hVx).1
    have h2 : ∑ Vx ∈ Bd, Real.log (fib E u Vx.1 Vx.2).card ≤ Bd.card * (r / 2 * m) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun Vx hVx => le_of_lt (not_le.1 (mem_filter.1 hVx).2)
    linarith
  have hBdN : (Bd.card : ℝ) ≤ N := by rw [← hcard]; exact_mod_cast card_filter_le _ _
  have h3 : (Bd.card : ℝ) * (r / 2 * m) ≤ N * (r / 2 * m) :=
    mul_le_mul_of_nonneg_right hBdN (by positivity)
  have h4 : N * (r * m) ≤ G.card * m + N * (r / 2 * m) := by
    calc N * (r * m) ≤ N * Phi E u m := mul_le_mul_of_nonneg_left hred hN0.le
      _ = _ := hS
      _ ≤ _ := hsplit
      _ ≤ _ := by linarith
  have h5 : N * (r / 2) * m ≤ G.card * m := by linarith
  exact le_of_mul_le_mul_right h5 hmr

set_option maxHeartbeats 4000000 in
open Classical in
/-- **thm:rect at one length.**  Numeric bounds on the losses give a rectangle of leg size `D`. -/
theorem rect_one_length (F : Fin k → DNF n) (E : Finset (Word n)) (hE : E.Nonempty)
    (t : Fin k → Word n → Term n)
    (hsat : ∀ x ∈ E, ∀ j, t j x ∈ F j ∧ (t j x).Sat x)
    (R : Finset (Fin k)) {m : ℕ} (hm : m ≤ n) (hm0 : 0 < m)
    {r α ω pf ph pb pr pB ps : ℝ} (hr : 0 < r) (hα : 0 < α) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (a b0 s s1 D : ℕ) (hD : 2 ≤ D) (ha : 2 * (α * m) ≤ a)
    (hred : r * m ≤ Phi E (tJ t Rᶜ) m)
    (hmin : α * m / 2 ≤ (r / 2) ^ 2 * m / 8 - b0 / 2)
    (hfew : (((powersetCard m (univ : Finset (Fin n)) ×ˢ E).filter
        (fun Vx => Real.log (fib E (tJ t R) Vx.1 Vx.2).card < m / 2)).card : ℝ)
        ≤ pf * ((n.choose m : ℕ) * E.card))
    (hhyp : (((powersetCard m (univ : Finset (Fin n)) ×ˢ E).filter
        (fun Vx => s1 + 1 ≤ (Vx.1 ∩ PJ t Term.tested R Vx.2).card)).card : ℝ)
        ≤ ph * ((n.choose m : ℕ) * E.card))
    (hQb : Real.log (((∑ i ∈ range (a + 1), m.choose i * 2 ^ i : ℕ) : ℝ) * D) < ω * m / 32)
    (hblue : Tbar E (tJ t R) m + Real.log 2 ≤ pb * (ω * m / 32
        - Real.log (((∑ i ∈ range (a + 1), m.choose i * 2 ^ i : ℕ) : ℝ) * D)))
    (hQr : Qred α m (∑ i ∈ range (s + 1), b0.choose i) D < 1)
    (hredT : Tbar E (tJ t Rᶜ) m + Real.log 2
        ≤ pr * Real.log (1 / Qred α m (∑ i ∈ range (s + 1), b0.choose i) D))
    (hpB : Real.exp (ω * m) * (1 / 2) ^ (b0 + 1) ≤ pB)
    (hps : Real.exp (ω * s1) * (1 / 2) ^ (s + 1) ≤ ps)
    (hsum : pf + ph + pb + pr + pB + ps < r / 2) :
    HasRect {w | w ∈ inter F} D := by
  set PV := powersetCard m (univ : Finset (Fin n)) with hPV
  set N := ((n.choose m : ℕ) * E.card : ℝ) with hN
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hC : (0 : ℝ) < (n.choose m : ℕ) := by exact_mod_cast Nat.choose_pos hm
  have hc : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have hN0 : 0 < N := by rw [hN]; positivity
  set Pr := PJ t Term.tested R with hPr
  set Pb := PJ t Term.tested Rᶜ with hPb
  set C0 := ((∑ i ∈ range (a + 1), m.choose i * 2 ^ i : ℕ) : ℝ) with hC0
  set Cρ := ∑ i ∈ range (s + 1), b0.choose i with hCρ
  set w : Finset (Fin n) → Word n → Finset (Fin n) × Finset (Fin n) → ℝ :=
    fun V x b => kR ω α m b0 V (fib E (tJ t Rᶜ) V x) x b with hw
  have hw0 : ∀ V x b, 0 ≤ w V x b := fun V x b => kR_nonneg hω0 hω1 hα hm0 V _ x b
  have hw1 : ∀ V x, ∑ b, w V x b = 1 := fun V x => sum_kR ω α m b0 V _ x
  -- the events
  set E0 : Finset (Fin n) → Word n → Prop := fun V x =>
    r / 2 * m ≤ Real.log (fib E (tJ t Rᶜ) V x).card ∧
    (m : ℝ) / 2 ≤ Real.log (fib E (tJ t R) V x).card ∧ (V ∩ Pr x).card ≤ s1 with hE0
  set Bbad : Finset (Fin n) → Word n → Finset (Fin n) → Prop := fun V x B =>
    (m : ℝ) / 2 ≤ Real.log (fib E (tJ t R) V x).card ∧ ∃ q ∈ pairsB V a,
      x ∈ lst (fib E (tJ t R) V x) V B Pb q x ∧ (lst (fib E (tJ t R) V x) V B Pb q x).card < D
    with hBbad
  set Rbad : Finset (Fin n) → Word n → Finset (Fin n) × Finset (Fin n) → Prop := fun V x b =>
    condR α m b0 (fib E (tJ t Rᶜ) V x) V b.1 ∧ EvR α m Pr s D (fib E (tJ t Rᶜ) V x) b.1 b.2 x
    with hRbad
  set Good : Finset (Fin n) → Word n → Finset (Fin n) × Finset (Fin n) → Prop := fun V x b =>
    E0 V x ∧ ¬ (b0 < (b.1 ∩ univ).card) ∧ ¬ (s < (b.1 ∩ Pr x).card) ∧ ¬ Bbad V x b.1 ∧
      ¬ Rbad V x b with hGood
  -- pointwise union bound
  have hpt : ∀ V x b, (if E0 V x then w V x b else 0)
      ≤ (if Good V x b then w V x b else 0) + (if b0 < (b.1 ∩ univ).card then w V x b else 0)
        + (if (V ∩ Pr x).card ≤ s1 then (if s < (b.1 ∩ Pr x).card then w V x b else 0) else 0)
        + (if Bbad V x b.1 then w V x b else 0) + (if Rbad V x b then w V x b else 0) := by
    intro V x b
    have h0 := hw0 V x b
    by_cases hE : E0 V x
    · rw [if_pos hE]
      by_cases hG : Good V x b
      · rw [if_pos hG]
        have : 0 ≤ (if b0 < (b.1 ∩ univ).card then w V x b else 0) := by split_ifs <;> linarith
        have : 0 ≤ (if (V ∩ Pr x).card ≤ s1 then (if s < (b.1 ∩ Pr x).card then w V x b else 0)
          else 0) := by split_ifs <;> linarith
        have : 0 ≤ (if Bbad V x b.1 then w V x b else 0) := by split_ifs <;> linarith
        have : 0 ≤ (if Rbad V x b then w V x b else 0) := by split_ifs <;> linarith
        linarith
      · rw [if_neg hG]
        have hEh : (V ∩ Pr x).card ≤ s1 := hE.2.2
        simp only [hGood, not_and, not_not] at hG
        have hG' := hG hE
        by_cases h1 : b0 < (b.1 ∩ univ).card
        · rw [if_pos h1]
          have : 0 ≤ (if (V ∩ Pr x).card ≤ s1 then (if s < (b.1 ∩ Pr x).card then w V x b else 0)
            else 0) := by split_ifs <;> linarith
          have : 0 ≤ (if Bbad V x b.1 then w V x b else 0) := by split_ifs <;> linarith
          have : 0 ≤ (if Rbad V x b then w V x b else 0) := by split_ifs <;> linarith
          linarith
        by_cases h2 : s < (b.1 ∩ Pr x).card
        · rw [if_pos hEh, if_pos h2]
          have : 0 ≤ (if b0 < (b.1 ∩ univ).card then w V x b else 0) := by split_ifs <;> linarith
          have : 0 ≤ (if Bbad V x b.1 then w V x b else 0) := by split_ifs <;> linarith
          have : 0 ≤ (if Rbad V x b then w V x b else 0) := by split_ifs <;> linarith
          linarith
        by_cases h3 : Bbad V x b.1
        · rw [if_pos h3]
          have : 0 ≤ (if b0 < (b.1 ∩ univ).card then w V x b else 0) := by split_ifs <;> linarith
          have : 0 ≤ (if (V ∩ Pr x).card ≤ s1 then (if s < (b.1 ∩ Pr x).card then w V x b else 0)
            else 0) := by split_ifs <;> linarith
          have : 0 ≤ (if Rbad V x b then w V x b else 0) := by split_ifs <;> linarith
          linarith
        have h4 : Rbad V x b := hG' h1 h2 h3
        rw [if_pos h4]
        have : 0 ≤ (if b0 < (b.1 ∩ univ).card then w V x b else 0) := by split_ifs <;> linarith
        have : 0 ≤ (if (V ∩ Pr x).card ≤ s1 then (if s < (b.1 ∩ Pr x).card then w V x b else 0)
          else 0) := by split_ifs <;> linarith
        have : 0 ≤ (if Bbad V x b.1 then w V x b else 0) := by split_ifs <;> linarith
        linarith
    · rw [if_neg hE]
      have : 0 ≤ (if Good V x b then w V x b else 0) := by split_ifs <;> linarith
      have : 0 ≤ (if b0 < (b.1 ∩ univ).card then w V x b else 0) := by split_ifs <;> linarith
      have : 0 ≤ (if (V ∩ Pr x).card ≤ s1 then (if s < (b.1 ∩ Pr x).card then w V x b else 0)
        else 0) := by split_ifs <;> linarith
      have : 0 ≤ (if Bbad V x b.1 then w V x b else 0) := by split_ifs <;> linarith
      have : 0 ≤ (if Rbad V x b then w V x b else 0) := by split_ifs <;> linarith
      linarith
  -- S1: mass of E0
  have hS1 : N * (r / 2 - pf - ph) ≤ ∑ V ∈ PV, ∑ x ∈ E, ∑ b, (if E0 V x then w V x b else 0) := by
    have e : ∑ V ∈ PV, ∑ x ∈ E, ∑ b, (if E0 V x then w V x b else 0)
        = (((PV ×ˢ E).filter fun Vx => E0 Vx.1 Vx.2).card : ℝ) := by
      rw [card_filter, sum_product]; push_cast
      apply sum_congr rfl; intro V _; apply sum_congr rfl; intro x _
      split_ifs
      · exact hw1 V x
      · simp
    rw [e]
    have hcr := count_red E hE (tJ t Rᶜ) hm hm0 hr.le hred
    have hsub : (PV ×ˢ E).filter (fun Vx => r / 2 * m ≤ Real.log (fib E (tJ t Rᶜ) Vx.1 Vx.2).card)
        ⊆ ((PV ×ˢ E).filter fun Vx => E0 Vx.1 Vx.2)
          ∪ ((PV ×ˢ E).filter (fun Vx => Real.log (fib E (tJ t R) Vx.1 Vx.2).card < m / 2))
          ∪ ((PV ×ˢ E).filter (fun Vx => s1 + 1 ≤ (Vx.1 ∩ PJ t Term.tested R Vx.2).card)) := by
      intro Vx hVx
      obtain ⟨hmem, hlog⟩ := mem_filter.1 hVx
      by_cases hb : (m : ℝ) / 2 ≤ Real.log (fib E (tJ t R) Vx.1 Vx.2).card
      · by_cases hh : (Vx.1 ∩ Pr Vx.2).card ≤ s1
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hmem, hlog, hb, hh⟩))
        · exact mem_union_right _ (mem_filter.2 ⟨hmem, by rw [← hPr]; omega⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hmem, not_le.1 hb⟩))
    set A1 := (PV ×ˢ E).filter fun Vx => E0 Vx.1 Vx.2 with hA1
    set A2 := (PV ×ˢ E).filter (fun Vx => Real.log (fib E (tJ t R) Vx.1 Vx.2).card < m / 2)
      with hA2
    set A3 := (PV ×ˢ E).filter (fun Vx => s1 + 1 ≤ (Vx.1 ∩ PJ t Term.tested R Vx.2).card)
      with hA3
    have hcard := (card_le_card hsub).trans ((card_union_le (A1 ∪ A2) A3).trans
      (Nat.add_le_add_right (card_union_le A1 A2) _))
    have : (((PV ×ˢ E).filter (fun Vx => r / 2 * m ≤
        Real.log (fib E (tJ t Rᶜ) Vx.1 Vx.2).card)).card : ℝ)
        ≤ (A1.card : ℝ) + A2.card + A3.card := by
      exact_mod_cast hcard
    nlinarith
  -- S2: |B| > b0
  have hS2 : ∑ V ∈ PV, ∑ x ∈ E, ∑ b, (if b0 < (b.1 ∩ univ).card then w V x b else 0) ≤ N * pB := by
    have hV : ∀ V ∈ PV, ∀ x ∈ E, ∑ b, (if b0 < (b.1 ∩ univ).card then w V x b else 0) ≤ pB := by
      intro V hV x _
      rw [hw, sum_kR_fst ω α m b0 V _ x (fun B => b0 < (B ∩ univ).card)]
      have ht := maskW_tail hω0 hω1 V univ b0
      rw [inter_univ, (mem_powersetCard.1 hV).2] at ht
      linarith
    calc _ ≤ ∑ V ∈ PV, ∑ x ∈ E, pB := sum_le_sum fun V hV' => sum_le_sum fun x hx => hV V hV' x hx
      _ = N * pB := by
          rw [sum_const, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
            nsmul_eq_mul, hN]; ring
  -- S3: |P_red ∩ B| > s
  have hS3 : ∑ V ∈ PV, ∑ x ∈ E, ∑ b, (if (V ∩ Pr x).card ≤ s1 then
      (if s < (b.1 ∩ Pr x).card then w V x b else 0) else 0) ≤ N * ps := by
    have hV : ∀ V ∈ PV, ∀ x ∈ E, ∑ b, (if (V ∩ Pr x).card ≤ s1 then
        (if s < (b.1 ∩ Pr x).card then w V x b else 0) else 0) ≤ ps := by
      intro V _ x _
      by_cases hh : (V ∩ Pr x).card ≤ s1
      · simp only [if_pos hh]
        rw [hw, sum_kR_fst ω α m b0 V _ x (fun B => s < (B ∩ Pr x).card)]
        have ht := maskW_tail hω0 hω1 V (Pr x) s
        have : Real.exp (ω * (V ∩ Pr x).card) ≤ Real.exp (ω * s1) := by
          apply Real.exp_le_exp.2
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) hω0
        have : Real.exp (ω * (V ∩ Pr x).card) * (1 / 2) ^ (s + 1)
            ≤ Real.exp (ω * s1) * (1 / 2) ^ (s + 1) :=
          mul_le_mul_of_nonneg_right this (by positivity)
        linarith
      · simp only [if_neg hh, sum_const_zero]
        exact le_trans (by positivity) hps
    calc _ ≤ ∑ V ∈ PV, ∑ x ∈ E, ps := sum_le_sum fun V hV' => sum_le_sum fun x hx => hV V hV' x hx
      _ = N * ps := by
          rw [sum_const, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
            nsmul_eq_mul, hN]; ring
  -- S4: blue
  have hS4 : ∑ V ∈ PV, ∑ x ∈ E, ∑ b, (if Bbad V x b.1 then w V x b else 0) ≤ N * pb := by
    have e : ∑ V ∈ PV, ∑ x ∈ E, ∑ b, (if Bbad V x b.1 then w V x b else 0)
        = ∑ V ∈ PV, ∑ x ∈ E, ∑ B, (if Bbad V x B then maskW ω V B else 0) := by
      apply sum_congr rfl; intro V _; apply sum_congr rfl; intro x _
      exact sum_kR_fst ω α m b0 V _ x (fun B => Bbad V x B)
    rw [e]
    have hC0pos : (0 : ℝ) < C0 := by
      rw [hC0]
      exact_mod_cast (sum_pos' (fun i _ => Nat.zero_le _) ⟨0, by simp, by simp⟩ :
        0 < ∑ i ∈ range (a + 1), m.choose i * 2 ^ i)
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have hlt : C0 * D * Real.exp (-(ω * m / 32)) < 1 := by
      have h1 : C0 * D < Real.exp (ω * m / 32) := by
        rw [← Real.exp_log (show 0 < C0 * (D : ℝ) by positivity)]
        exact Real.exp_lt_exp.2 hQb
      calc C0 * D * Real.exp (-(ω * m / 32)) < Real.exp (ω * m / 32) * Real.exp (-(ω * m / 32)) :=
            mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add]; simp
    have hb := blue_length E hE t Term.tested R hm hm0 a D (by omega) hω0 hω1 hlt
    have hX : 0 < ω * m / 32 - Real.log (C0 * D) := by linarith
    set SB := ∑ V ∈ PV, ∑ x ∈ E, ∑ B, (if Bbad V x B then maskW ω V B else 0) with hSB
    have hb' : N⁻¹ * SB * (ω * m / 32 - Real.log (C0 * D)) ≤ pb * (ω * m / 32 - Real.log (C0 * D)) :=
      hb.trans hblue
    have := le_of_mul_le_mul_right hb' hX
    rw [inv_mul_le_iff₀ hN0] at this
    linarith
  -- S5: red
  have hS5 : ∑ V ∈ PV, ∑ x ∈ E, ∑ b, (if Rbad V x b then w V x b else 0) ≤ N * pr := by
    have hrl := red_length E hE t Term.tested R hm hm0 hω0 hω1 hα b0 s D hQr
    have hQpos : 0 < Qred α m Cρ D := by unfold Qred; positivity
    have hX : 0 < Real.log (1 / Qred α m Cρ D) := by
      apply Real.log_pos; rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hQpos, hQr⟩
    set SR := ∑ V ∈ PV, ∑ x ∈ E, ∑ b, (if Rbad V x b then w V x b else 0) with hSR
    have hrl' : N⁻¹ * SR * Real.log (1 / Qred α m Cρ D) ≤ pr * Real.log (1 / Qred α m Cρ D) :=
      hrl.trans hredT
    have := le_of_mul_le_mul_right hrl' hX
    rw [inv_mul_le_iff₀ hN0] at this
    linarith
  -- the good mass is positive
  have hpos : 0 < ∑ V ∈ PV, ∑ x ∈ E, ∑ b, (if Good V x b then w V x b else 0) := by
    have hsumle : ∑ V ∈ PV, ∑ x ∈ E, ∑ b, (if E0 V x then w V x b else 0)
        ≤ ∑ V ∈ PV, ∑ x ∈ E, ∑ b, (if Good V x b then w V x b else 0)
          + ∑ V ∈ PV, ∑ x ∈ E, ∑ b, (if b0 < (b.1 ∩ univ).card then w V x b else 0)
          + ∑ V ∈ PV, ∑ x ∈ E, ∑ b, (if (V ∩ Pr x).card ≤ s1 then
              (if s < (b.1 ∩ Pr x).card then w V x b else 0) else 0)
          + ∑ V ∈ PV, ∑ x ∈ E, ∑ b, (if Bbad V x b.1 then w V x b else 0)
          + ∑ V ∈ PV, ∑ x ∈ E, ∑ b, (if Rbad V x b then w V x b else 0) := by
      simp only [← sum_add_distrib]
      exact sum_le_sum fun V _ => sum_le_sum fun x _ => sum_le_sum fun b _ => hpt V x b
    have : N * (r / 2 - pf - ph) - N * pB - N * ps - N * pb - N * pr > 0 := by
      have : 0 < r / 2 - pf - ph - pB - ps - pb - pr := by linarith
      nlinarith
    linarith
  obtain ⟨V, hV, x, hx, b, hGd, hwpos⟩ : ∃ V ∈ PV, ∃ x ∈ E, ∃ b, Good V x b ∧ 0 < w V x b := by
    by_contra hno
    push_neg at hno
    have : ∑ V ∈ PV, ∑ x ∈ E, ∑ b, (if Good V x b then w V x b else 0) ≤ 0 :=
      sum_nonpos fun V hV => sum_nonpos fun x hx => sum_nonpos fun b _ => by
        split_ifs with h
        · exact hno V hV x hx b h
        · exact le_rfl
    linarith
  obtain ⟨B, A⟩ := b
  obtain ⟨hE0, hBs, hSs, hBb, hRb⟩ := hGd
  obtain ⟨hlogr, hlogb, hhy⟩ := hE0
  simp only at hBs hSs hBb hRb
  have hVm : V.card = m := (mem_powersetCard.1 hV).2
  set Fr := fib E (tJ t Rᶜ) V x with hFr
  set Fb := fib E (tJ t R) V x with hFb
  have hkR : 0 < kR ω α m b0 V Fr x (B, A) := hwpos
  have hBV : B ⊆ V := by
    by_contra h
    have h0 : maskW ω V B = 0 := by unfold maskW; simp [h]
    simp [kR, h0] at hkR
  have hBcard : B.card ≤ b0 := by rw [inter_univ] at hBs; omega
  have hFV : ∀ y ∈ Fr, ∀ z ∈ Fr, ∀ i ∉ V, y i = z i := fun y hy z hz i hi => by
    rw [(mem_fib.1 hy).2.1 i hi, (mem_fib.1 hz).2.1 i hi]
  have hmin' := minority_fiber Fr (fib_nonempty hx) V hFV (μ := m) (κ := r / 2) hmr
    (by positivity) (by rw [hVm]; linarith) hlogr
  have hRsum : α * m / 2 ≤ Rsum Fr (V \ B) := by
    unfold Rsum
    have hsplit := sum_sdiff hBV (f := pmin Fr)
    have hBp : ∑ i ∈ B, pmin Fr i ≤ B.card / 2 := by
      calc ∑ i ∈ B, pmin Fr i ≤ ∑ i ∈ B, (1 / 2 : ℝ) := sum_le_sum fun i _ => pmin_le_half Fr i
        _ = B.card / 2 := by rw [sum_const, nsmul_eq_mul]; ring
    have hb0 : (B.card : ℝ) ≤ b0 := by exact_mod_cast hBcard
    linarith
  have hcond : condR α m b0 Fr V B := ⟨hBcard, hRsum⟩
  have hAsub : A ⊆ V \ B := by
    by_contra h
    have h0 : aW Fr (V \ B) (cR α m Fr V B) x A = 0 := by unfold aW; simp [h]
    simp [kR, hcond, h0] at hkR
  have hEv : ¬ EvR α m Pr s D Fr B A x := fun h => hRb ⟨hcond, h⟩
  unfold EvR at hEv
  push_neg at hEv
  obtain ⟨hAlo, hAhi, hlist⟩ := hEv
  set ρ := Pr x ∩ B with hρ
  have hρmem : ρ ∈ rhoSet B s := by
    simp only [rhoSet, mem_filter, mem_powerset]
    refine ⟨inter_subset_right, ?_⟩
    rw [hρ, inter_comm]; omega
  have hxR : x ∈ lstR Fr A B Pr ρ x := mem_filter.2 ⟨self_mem_fib hx, fun i _ => rfl, rfl⟩
  have hYs : D ≤ (lstR Fr A B Pr ρ x).card := hlist ρ hρmem hxR
  have hAcard : A.card ≤ a := by
    have : (A.card : ℝ) ≤ a := le_trans hAhi ha
    exact_mod_cast this
  have hAV : A ⊆ V := hAsub.trans sdiff_subset
  set q : Finset (Fin n) × Finset (Fin n) := (A, Pb x ∩ A) with hq
  have hqmem : q ∈ pairsB V a := by
    simp only [pairsB, mem_biUnion, mem_filter, mem_powerset, mem_image]
    exact ⟨A, ⟨hAV, hAcard⟩, Pb x ∩ A, inter_subset_right, rfl⟩
  have hxB : x ∈ lst Fb V B Pb q x := mem_filter.2 ⟨self_mem_fib hx, fun i _ => rfl, rfl⟩
  have hZs : D ≤ (lst Fb V B Pb q x).card := by
    by_contra hlt; push_neg at hlt
    exact hBb ⟨hlogb, q, hqmem, hxB, hlt⟩
  have hAne : A.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hAlo
    exact_mod_cast this
  have hBne : B.Nonempty := by
    by_contra hBe
    rw [not_nonempty_iff_eq_empty] at hBe
    have hsub1 : lst Fb V B Pb q x ⊆ {x} := by
      intro z hz
      rw [mem_singleton]
      funext i
      by_cases hi : i ∈ V
      · exact (mem_filter.1 hz).2.1 i (by rw [hBe]; simpa using hi)
      · exact (mem_fib.1 (mem_filter.1 hz).1).2.1 i hi
    have := card_le_card hsub1
    rw [card_singleton] at this
    omega
  exact splice_rect F t R A B (disjoint_of_subset_left hAsub sdiff_disjoint) hAne hBne x
    (lstR Fr A B Pr ρ x) (lst Fb V B Pb q x) D hYs hZs
    (fun j v hv => by
      have hvE : v ∈ E := by
        rcases hv with rfl | hv | hv
        · exact hx
        · exact (mem_fib.1 (mem_filter.1 hv).1).1
        · exact (mem_fib.1 (mem_filter.1 hv).1).1
      exact ⟨(hsat v hvE j).2, (hsat v hvE j).1⟩)
    (fun y hy i hi => (mem_filter.1 hy).2.1 i hi)
    (fun z hz i hi => by
      by_cases hiV : i ∈ V
      · exact (mem_filter.1 hz).2.1 i (mem_sdiff.2 ⟨hiV, hi⟩)
      · exact (mem_fib.1 (mem_filter.1 hz).1).2.1 i hiV)
    (fun y hy j hj => (tJ_eq_iff t Rᶜ x y).1 (mem_fib.1 (mem_filter.1 hy).1).2.2 j
      (mem_compl.2 hj))
    (fun z hz j hj => (tJ_eq_iff t R x z).1 (mem_fib.1 (mem_filter.1 hz).1).2.2 j hj)
    (fun y hy => (mem_filter.1 hy).2.2)
    (fun z hz => (mem_filter.1 hz).2.2)

end ReadB
