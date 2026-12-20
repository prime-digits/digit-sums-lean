/-
  ReadB/RedLength.lean — lem:red at one length (paper §7.5), in the m-subset model, and the
  generic transfer finish `transfer_fiber_bound` (a uniform per-fiber comparison bound Q_b < 1
  gives P_actual(Ev) · log(1/Q_b) ≤ T̄(m) + log 2).

  Kernel: B ~ maskW ω V; given B, if `condR` (|B| ≤ b₀ and ℛ = Σ_{i∈V∖B} p_i ≥ αm/2) then
  A ~ aW (word-dependent rates ρ_i(z_i) = c p_i / Q_{F,i}(z_i), c = αm/(2ℛ)), else A = ∅.
  Bad event: condR ∧ (|A| ∉ [αm/2, 2αm] ∨ some pattern ρ ⊆ B, |ρ| ≤ s, has a list of fewer
  than D words containing the word).
-/
import Mathlib
import ReadB.Red

open Finset Real

namespace ReadB

variable {n k : ℕ}

/-- **Transfer finish.**  A uniform bound `Qb < 1` on the comparison probability of `Ev` in every
fiber gives `P_actual(Ev) · log(1/Qb) ≤ T̄_u(m) + log 2`. -/
theorem transfer_fiber_bound {τ' : Type*} [DecidableEq τ'] (E : Finset (Fin n → Bool))
    (hE : E.Nonempty) (u : (Fin n → Bool) → τ') {m : ℕ} (hm : m ≤ n) {M : Type*} [Fintype M]
    [DecidableEq M] (κ : Finset (Fin n) → Finset (Fin n → Bool) → (Fin n → Bool) → M → ℝ)
    (hκ0 : ∀ V F z b, 0 ≤ κ V F z b) (hκ1 : ∀ V F z, ∑ b, κ V F z b = 1)
    (Ev : Finset (Fin n) → Finset (Fin n → Bool) → (Fin n → Bool) → M → Prop)
    [∀ V F z b, Decidable (Ev V F z b)] (Qb : ℝ) (hQb : Qb < 1)
    (hfib : ∀ V ∈ powersetCard m (univ : Finset (Fin n)), ∀ x ∈ E,
      ∑ z, Qp (fib E u V x) z *
        ∑ b, (if Ev V (fib E u V x) z b then κ V (fib E u V x) z b else 0) ≤ Qb) :
    (((n.choose m : ℕ) * E.card : ℝ)⁻¹ * ∑ V ∈ powersetCard m (univ : Finset (Fin n)),
        ∑ x ∈ E, ∑ b, (if Ev V (fib E u V x) x b then κ V (fib E u V x) x b else 0))
      * Real.log (1 / Qb) ≤ Tbar E u m + Real.log 2 := by
  set PV := powersetCard m (univ : Finset (Fin n)) with hPV
  set N := ((n.choose m : ℕ) * E.card : ℝ) with hN
  have hC : (0 : ℝ) < (n.choose m : ℕ) := by exact_mod_cast Nat.choose_pos hm
  have hc : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have hN0 : 0 < N := by rw [hN]; positivity
  have hPVc : (PV.card : ℝ) = (n.choose m : ℕ) := by
    rw [hPV, card_powersetCard, card_univ, Fintype.card_fin]
  have hQp0 : ∀ (F : Finset (Fin n → Bool)) (z : Fin n → Bool), 0 ≤ Qp F z :=
    fun F z => prod_nonneg fun i _ => margAt_nonneg' F i _
  have hind0 : ∀ V F z b, 0 ≤ (if Ev V F z b then κ V F z b else 0) := fun V F z b => by
    split_ifs; exacts [hκ0 V F z b, le_rfl]
  set Qc := N⁻¹ * ∑ V ∈ PV, ∑ x ∈ E, ∑ z, Qp (fib E u V x) z *
      ∑ b, (if Ev V (fib E u V x) z b then κ V (fib E u V x) z b else 0) with hQc
  have hQcle : Qc ≤ Qb := by
    rw [hQc]
    calc N⁻¹ * ∑ V ∈ PV, ∑ x ∈ E, _ ≤ N⁻¹ * ∑ V ∈ PV, ∑ x ∈ E, Qb := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hN0.le)
          exact sum_le_sum fun V hV => sum_le_sum fun x hx => hfib V hV x hx
      _ = Qb := by
          simp only [sum_const, nsmul_eq_mul]; rw [hPVc, hN]; field_simp
  have hT := fiber_transfer E hE u hm κ hκ0 hκ1 Ev (lt_of_le_of_lt hQcle hQb)
  set Pa := N⁻¹ * ∑ V ∈ PV, ∑ x ∈ E, ∑ b,
    (if Ev V (fib E u V x) x b then κ V (fib E u V x) x b else 0) with hPa
  have hPa0 : 0 ≤ Pa := mul_nonneg (inv_nonneg.2 hN0.le) (sum_nonneg fun V _ => sum_nonneg
    fun x _ => sum_nonneg fun b _ => hind0 _ _ _ _)
  have hTb0 : 0 ≤ Tbar E u m + Real.log 2 :=
    add_nonneg (Tbar_nonneg _ _ _) (Real.log_nonneg (by norm_num))
  rcases hPa0.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; exact hTb0
  have hQcpos : 0 < Qc := by
    obtain ⟨V, hV, x, hx, b, hEvb⟩ : ∃ V ∈ PV, ∃ x ∈ E, ∃ b,
        0 < (if Ev V (fib E u V x) x b then κ V (fib E u V x) x b else 0) := by
      by_contra hno
      push_neg at hno
      have : Pa ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hN0.le)
        (sum_nonpos fun V hV => sum_nonpos fun x hx => sum_nonpos fun b _ => hno V hV x hx b)
      linarith
    have hnn : ∀ V ∈ PV, ∀ x ∈ E, ∀ z, 0 ≤ Qp (fib E u V x) z *
        ∑ b', (if Ev V (fib E u V x) z b' then κ V (fib E u V x) z b' else 0) :=
      fun V _ x _ z => mul_nonneg (hQp0 _ _) (sum_nonneg fun b' _ => hind0 _ _ _ _)
    have hterm : 0 < Qp (fib E u V x) x *
        ∑ b', (if Ev V (fib E u V x) x b' then κ V (fib E u V x) x b' else 0) := by
      apply mul_pos (Qp_pos (fib_nonempty hx) (self_mem_fib hx))
      exact lt_of_lt_of_le hEvb (single_le_sum (f := fun b' =>
        if Ev V (fib E u V x) x b' then κ V (fib E u V x) x b' else 0)
        (fun b' _ => hind0 _ _ _ _) (mem_univ b))
    rw [hQc]
    apply mul_pos (inv_pos.2 hN0)
    calc (0 : ℝ) < _ := hterm
      _ ≤ ∑ z, Qp (fib E u V x) z *
          ∑ b', (if Ev V (fib E u V x) z b' then κ V (fib E u V x) z b' else 0) :=
          single_le_sum (fun z _ => hnn V hV x hx z) (mem_univ x)
      _ ≤ ∑ x' ∈ E, ∑ z, Qp (fib E u V x') z *
          ∑ b', (if Ev V (fib E u V x') z b' then κ V (fib E u V x') z b' else 0) :=
          single_le_sum (f := fun x' => ∑ z, Qp (fib E u V x') z *
            ∑ b', (if Ev V (fib E u V x') z b' then κ V (fib E u V x') z b' else 0))
            (fun x' hx' => sum_nonneg fun z _ => hnn V hV x' hx' z) hx
      _ ≤ _ := single_le_sum (f := fun V' => ∑ x' ∈ E, ∑ z, Qp (fib E u V' x') z *
            ∑ b', (if Ev V' (fib E u V' x') z b' then κ V' (fib E u V' x') z b' else 0))
            (fun V' hV' => sum_nonneg fun x' hx' => sum_nonneg fun z _ => hnn V' hV' x' hx' z) hV
  have hlog : Real.log (1 / Qb) ≤ Real.log (1 / Qc) := by
    apply Real.log_le_log (by have := hQcpos.trans_le hQcle; positivity)
    exact one_div_le_one_div_of_le hQcpos hQcle
  calc Pa * Real.log (1 / Qb) ≤ Pa * Real.log (1 / Qc) := mul_le_mul_of_nonneg_left hlog hPa0
    _ ≤ _ := hT

/-- `ℛ = Σ_{i∈W} p_i`. -/
noncomputable def Rsum (F : Finset (Fin n → Bool)) (W : Finset (Fin n)) : ℝ := ∑ i ∈ W, pmin F i

/-- The condition under which the second mask is drawn. -/
def condR (α : ℝ) (m b0 : ℕ) (F : Finset (Fin n → Bool)) (V B : Finset (Fin n)) : Prop :=
  B.card ≤ b0 ∧ α * m / 2 ≤ Rsum F (V \ B)

/-- `c = αm/(2ℛ)`. -/
noncomputable def cR (α : ℝ) (m : ℕ) (F : Finset (Fin n → Bool)) (V B : Finset (Fin n)) : ℝ :=
  α * m / (2 * Rsum F (V \ B))

theorem cR_props {α : ℝ} (hα : 0 < α) {m b0 : ℕ} (hm : 0 < m) {F : Finset (Fin n → Bool)}
    {V B : Finset (Fin n)} (h : condR α m b0 F V B) :
    0 ≤ cR α m F V B ∧ cR α m F V B ≤ 1 ∧ ∑ i ∈ V \ B, qR F (cR α m F V B) i = α * m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hR : 0 < Rsum F (V \ B) := lt_of_lt_of_le (by positivity) h.2
  refine ⟨by unfold cR; positivity, ?_, ?_⟩
  · unfold cR; rw [div_le_one (by positivity)]; linarith [h.2]
  · unfold qR
    rw [← mul_sum]
    change 2 * cR α m F V B * Rsum F (V \ B) = α * m
    unfold cR; field_simp

open Classical in
/-- The kernel of the two masks `(B, A)`. -/
noncomputable def kR (ω α : ℝ) (m b0 : ℕ) (V : Finset (Fin n)) (F : Finset (Fin n → Bool))
    (z : Fin n → Bool) (b : Finset (Fin n) × Finset (Fin n)) : ℝ :=
  maskW ω V b.1 * (if condR α m b0 F V b.1 then aW F (V \ b.1) (cR α m F V b.1) z b.2
    else if b.2 = ∅ then 1 else 0)

theorem kR_nonneg {ω α : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hα : 0 < α) {m b0 : ℕ} (hm : 0 < m)
    (V : Finset (Fin n)) (F : Finset (Fin n → Bool)) (z : Fin n → Bool)
    (b : Finset (Fin n) × Finset (Fin n)) : 0 ≤ kR ω α m b0 V F z b := by
  classical
  unfold kR
  apply mul_nonneg (maskW_nonneg hω0 hω1 V b.1)
  split_ifs with h
  · obtain ⟨h0, h1, -⟩ := cR_props hα hm h
    exact aW_nonneg F _ h0 h1 z b.2
  · norm_num
  · norm_num

theorem sum_kR (ω α : ℝ) (m b0 : ℕ) (V : Finset (Fin n)) (F : Finset (Fin n → Bool))
    (z : Fin n → Bool) : ∑ b, kR ω α m b0 V F z b = 1 := by
  classical
  unfold kR
  rw [Fintype.sum_prod_type]
  simp only
  have h : ∀ B : Finset (Fin n), ∑ A : Finset (Fin n), maskW ω V B *
      (if condR α m b0 F V B then aW F (V \ B) (cR α m F V B) z A else if A = ∅ then 1 else 0)
      = maskW ω V B := by
    intro B
    rw [← mul_sum]
    split_ifs with hc
    · rw [sum_aW, mul_one]
    · rw [sum_ite_eq' univ (∅ : Finset (Fin n)) (fun _ => (1 : ℝ))]; simp
  rw [sum_congr rfl fun B _ => h B, sum_maskW]

open Classical in
/-- **lem:red at one length.**  With `u = t_{[k]∖R}` (red fiber), `Pr = P_red`,
`Cρ = Σ_{i≤s} C(b₀,i)`:  `P(bad) · log(1/Qred) ≤ T̄_u(m) + log 2` whenever `Qred < 1`. -/
theorem red_length {τ : Type*} [DecidableEq τ] (E : Finset (Fin n → Bool)) (hE : E.Nonempty)
    (t : Fin k → (Fin n → Bool) → τ) (S : τ → Finset (Fin n)) (R : Finset (Fin k)) {m : ℕ}
    (hm : m ≤ n) (hm0 : 0 < m) {ω α : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hα : 0 < α)
    (b0 s D : ℕ)
    (hlt : Qred α m (∑ i ∈ range (s + 1), b0.choose i) D < 1) :
    (((n.choose m : ℕ) * E.card : ℝ)⁻¹ * ∑ V ∈ powersetCard m (univ : Finset (Fin n)),
        ∑ x ∈ E, ∑ b : Finset (Fin n) × Finset (Fin n),
          (if condR α m b0 (fib E (tJ t Rᶜ) V x) V b.1 ∧
              EvR α m (PJ t S R) s D (fib E (tJ t Rᶜ) V x) b.1 b.2 x
            then kR ω α m b0 V (fib E (tJ t Rᶜ) V x) x b else 0))
      * Real.log (1 / Qred α m (∑ i ∈ range (s + 1), b0.choose i) D)
      ≤ Tbar E (tJ t Rᶜ) m + Real.log 2 := by
  set Cρ := ∑ i ∈ range (s + 1), b0.choose i with hCρ
  set Pr := PJ t S R with hPr
  refine transfer_fiber_bound E hE (tJ t Rᶜ) hm (kR ω α m b0)
    (fun V F z b => kR_nonneg hω0 hω1 hα hm0 V F z b) (fun V F z => sum_kR ω α m b0 V F z)
    (fun V F z b => condR α m b0 F V b.1 ∧ EvR α m Pr s D F b.1 b.2 z) _ hlt ?_
  intro V _ x _
  beta_reduce
  set F := fib E (tJ t Rᶜ) V x with hF
  have hQred0 : 0 ≤ Qred α m Cρ D := by unfold Qred; positivity
  have hB : ∀ B : Finset (Fin n), ∑ A, ∑ z, Qp F z *
      (if condR α m b0 F V B ∧ EvR α m Pr s D F B A z then kR ω α m b0 V F z (B, A) else 0)
      ≤ maskW ω V B * Qred α m Cρ D := by
    intro B
    by_cases hc : condR α m b0 F V B
    · obtain ⟨h0, h1, hq⟩ := cR_props hα hm0 hc
      have hCρB : (rhoSet B s).card ≤ Cρ := card_rhoSet B s b0 hc.1
      have hfb := red_fiber_bound F (V \ B) B h0 h1 hq Pr s D Cρ hCρB
      have e : ∀ A z, Qp F z * (if condR α m b0 F V B ∧ EvR α m Pr s D F B A z
          then kR ω α m b0 V F z (B, A) else 0) = maskW ω V B * (Qp F z *
          (if EvR α m Pr s D F B A z then aW F (V \ B) (cR α m F V B) z A else 0)) := by
        intro A z
        simp only [kR, hc, if_true, true_and]
        split_ifs <;> ring
      simp only [e, ← mul_sum]
      exact mul_le_mul_of_nonneg_left hfb (maskW_nonneg hω0 hω1 V B)
    · simp only [hc, false_and, if_false, mul_zero, sum_const_zero]
      exact mul_nonneg (maskW_nonneg hω0 hω1 V B) hQred0
  calc _ = ∑ B, ∑ A, ∑ z, Qp F z * (if condR α m b0 F V B ∧ EvR α m Pr s D F B A z
          then kR ω α m b0 V F z (B, A) else 0) := by
        simp only [mul_sum]; rw [sum_comm, Fintype.sum_prod_type]
    _ ≤ ∑ B, maskW ω V B * Qred α m Cρ D := sum_le_sum fun B _ => hB B
    _ = Qred α m Cρ D := by rw [← sum_mul, sum_maskW, one_mul]

end ReadB
