/-
  ReadB/BlueLength.lean — lem:blue at one length (paper §7.4), in the m-subset model.

  Hidden set V uniform among the m-subsets, X uniform on E, blue fiber F = fib E (t_R) V X,
  mask B ⊆ V with density ω.  The bad event: F is good (log |F| ≥ m/2) and for some A' ⊆ V with
  |A'| ≤ a and some π the list L = {z ∈ F : z = X on V∖B, P_blue(z) ∩ A' = π} contains X and has
  fewer than D elements.  (With π = P_blue(X) ∩ A' this is the paper's event "some
  Lst_blue(A') has fewer than D elements".)  We prove
      P(bad) · (ωm/32 - log(C₀ D)) ≤ T̄_{t_R}(m) + log 2,   C₀ = Σ_{i≤a} C(m,i) 2^i,
  whenever C₀ D e^{-ωm/32} < 1.  Since T̄ = o(m) at the scale of lem:scale, P(bad) = o(1).
-/
import Mathlib
import ReadB.FiberTransfer
import ReadB.FewProb

open Finset Real

namespace ReadB

variable {n k : ℕ} {τ : Type*} [DecidableEq τ]

/-- Mask weight `ω^|B| (1-ω)^{|V∖B|}` for `B ⊆ V`, else `0`. -/
noncomputable def maskW (ω : ℝ) (V B : Finset (Fin n)) : ℝ :=
  if B ⊆ V then ω ^ B.card * (1 - ω) ^ (V \ B).card else 0

theorem maskW_nonneg {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 1) (V B : Finset (Fin n)) :
    0 ≤ maskW ω V B := by
  unfold maskW; split_ifs
  · have : 0 ≤ 1 - ω := by linarith
    positivity
  · exact le_rfl

theorem sum_maskW (ω : ℝ) (V : Finset (Fin n)) : ∑ B, maskW ω V B = 1 := by
  classical
  unfold maskW
  rw [← sum_filter]
  have : (univ.filter fun B : Finset (Fin n) => B ⊆ V) = V.powerset := by
    ext B; simp
  rw [this]
  have := sum_mask_prod V ω (fun _ => 0)
  simp only [sub_zero, prod_const_one, mul_one, mul_zero] at this
  exact this

open Classical in
/-- **lem:blue at one length.** -/
theorem blue_length (E : Finset (Fin n → Bool)) (hE : E.Nonempty) (t : Fin k → (Fin n → Bool) → τ)
    (S : τ → Finset (Fin n)) (R : Finset (Fin k)) {m : ℕ} (hm : m ≤ n) (hm0 : 0 < m) (a D : ℕ)
    (hD : 1 ≤ D) {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hlt : ((∑ i ∈ range (a + 1), m.choose i * 2 ^ i : ℕ) : ℝ) * D * Real.exp (-(ω * m / 32)) < 1) :
    (((n.choose m : ℕ) * E.card : ℝ)⁻¹ * ∑ V ∈ powersetCard m (univ : Finset (Fin n)),
        ∑ x ∈ E, ∑ B, (if ((m : ℝ) / 2 ≤ Real.log (fib E (tJ t R) V x).card ∧
          ∃ q ∈ pairsB V a, x ∈ lst (fib E (tJ t R) V x) V B (PJ t S Rᶜ) q x ∧
            (lst (fib E (tJ t R) V x) V B (PJ t S Rᶜ) q x).card < D)
          then maskW ω V B else 0))
      * (ω * m / 32 - Real.log (((∑ i ∈ range (a + 1), m.choose i * 2 ^ i : ℕ) : ℝ) * D))
      ≤ Tbar E (tJ t R) m + Real.log 2 := by
  set u := tJ t R with hu
  set Pb := PJ t S Rᶜ with hPb
  set C0 := ((∑ i ∈ range (a + 1), m.choose i * 2 ^ i : ℕ) : ℝ) with hC0
  set Qb := C0 * D * Real.exp (-(ω * m / 32)) with hQb
  set Ev : Finset (Fin n) → Finset (Fin n → Bool) → (Fin n → Bool) → Finset (Fin n) → Prop :=
    fun V F z B => (m : ℝ) / 2 ≤ Real.log F.card ∧
      ∃ q ∈ pairsB V a, z ∈ lst F V B Pb q z ∧ (lst F V B Pb q z).card < D with hEv
  set κ : Finset (Fin n) → Finset (Fin n → Bool) → (Fin n → Bool) → Finset (Fin n) → ℝ :=
    fun V _ _ B => maskW ω V B with hκ
  set PV := powersetCard m (univ : Finset (Fin n)) with hPV
  set N := ((n.choose m : ℕ) * E.card : ℝ) with hN
  have hC : (0 : ℝ) < (n.choose m : ℕ) := by exact_mod_cast Nat.choose_pos hm
  have hc : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have hN0 : 0 < N := by rw [hN]; positivity
  have hPVc : (PV.card : ℝ) = (n.choose m : ℕ) := by
    rw [hPV, card_powersetCard, card_univ, Fintype.card_fin]
  -- the comparison probability
  set Qc := N⁻¹ * ∑ V ∈ PV, ∑ x ∈ E, ∑ z, Qp (fib E u V x) z *
      ∑ B, (if Ev V (fib E u V x) z B then κ V (fib E u V x) z B else 0) with hQc
  have hQp0 : ∀ (F : Finset (Fin n → Bool)) (z : Fin n → Bool), 0 ≤ Qp F z :=
    fun F z => prod_nonneg fun i _ => margAt_nonneg' F i _
  have hfib : ∀ V ∈ PV, ∀ x ∈ E, ∑ z, Qp (fib E u V x) z *
      ∑ B, (if Ev V (fib E u V x) z B then κ V (fib E u V x) z B else 0) ≤ Qb := by
    intro V hV x hx
    set F := fib E u V x with hF
    have hFne : F.Nonempty := fib_nonempty hx
    have hVm : V.card = m := (mem_powersetCard.1 hV).2
    have hFV : ∀ y ∈ F, ∀ z ∈ F, ∀ i ∉ V, y i = z i := by
      intro y hy z hz i hi
      rw [(mem_fib.1 hy).2.1 i hi, (mem_fib.1 hz).2.1 i hi]
    by_cases hgood : (m : ℝ) / 2 ≤ Real.log F.card
    · have hb := blue_fiber_bound F hFne V hFV hVm hm0 hgood Pb a D hω0 hω1
      -- rewrite the left side into the form of blue_fiber_bound
      have e : ∑ z, Qp F z * ∑ B, (if Ev V F z B then κ V F z B else 0)
          = ∑ B ∈ V.powerset, ω ^ B.card * (1 - ω) ^ (V \ B).card *
            ∑ z ∈ F.filter (fun z => ∃ q ∈ pairsB V a, z ∈ lst F V B Pb q z ∧
              (lst F V B Pb q z).card < D), Qp F z := by
        have e1 : ∑ z, Qp F z * ∑ B, (if Ev V F z B then κ V F z B else 0)
            = ∑ B, ∑ z, Qp F z * (if Ev V F z B then κ V F z B else 0) := by
          simp only [mul_sum]; rw [sum_comm]
        rw [e1]
        have hB : ∀ B : Finset (Fin n), ∑ z, Qp F z * (if Ev V F z B then κ V F z B else 0)
            = if B ⊆ V then ω ^ B.card * (1 - ω) ^ (V \ B).card *
              ∑ z ∈ F.filter (fun z => ∃ q ∈ pairsB V a, z ∈ lst F V B Pb q z ∧
                (lst F V B Pb q z).card < D), Qp F z else 0 := by
          intro B
          split_ifs with hBV
          · rw [mul_sum, sum_filter]
            have hsub : F.filter (fun z => ∃ q ∈ pairsB V a, z ∈ lst F V B Pb q z ∧
                (lst F V B Pb q z).card < D) = univ.filter (fun z => ∃ q ∈ pairsB V a,
                  z ∈ lst F V B Pb q z ∧ (lst F V B Pb q z).card < D) := by
              ext z; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
              rintro ⟨q, _, hz, _⟩; exact (mem_filter.1 hz).1
            rw [← sum_filter, hsub, sum_filter]
            apply sum_congr rfl; intro z _
            simp only [hEv, hgood, true_and, hκ, maskW, if_pos hBV]
            split_ifs <;> ring
          · apply sum_eq_zero; intro z _
            simp only [hκ, maskW, if_neg hBV]; split_ifs <;> simp
        rw [sum_congr rfl fun B _ => hB B, ← sum_filter]
        congr 1; ext B; simp
      rw [e]; exact hb
    · have : ∀ z B, ¬ Ev V F z B := fun z B h => hgood h.1
      simp only [this, if_false, sum_const_zero, mul_zero]
      positivity
  have hQcle : Qc ≤ Qb := by
    rw [hQc]
    calc N⁻¹ * ∑ V ∈ PV, ∑ x ∈ E, _ ≤ N⁻¹ * ∑ V ∈ PV, ∑ x ∈ E, Qb := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hN0.le)
          exact sum_le_sum fun V hV => sum_le_sum fun x hx => hfib V hV x hx
      _ = Qb := by
          simp only [sum_const, nsmul_eq_mul]; rw [hPVc, hN]; field_simp
  have hT := fiber_transfer E hE u hm κ (fun V F z B => maskW_nonneg hω0 hω1 V B)
    (fun V F z => sum_maskW ω V) Ev (lt_of_le_of_lt hQcle hlt)
  set Pa := N⁻¹ * ∑ V ∈ PV, ∑ x ∈ E, ∑ B,
    (if Ev V (fib E u V x) x B then κ V (fib E u V x) x B else 0) with hPa
  have hPa0 : 0 ≤ Pa := mul_nonneg (inv_nonneg.2 hN0.le) (sum_nonneg fun V _ => sum_nonneg
    fun x _ => sum_nonneg fun B _ => by split_ifs; exacts [maskW_nonneg hω0 hω1 V B, le_rfl])
  have hTb0 : 0 ≤ Tbar E u m + Real.log 2 :=
    add_nonneg (Tbar_nonneg _ _ _) (Real.log_nonneg (by norm_num))
  have hC01 : (1 : ℝ) ≤ C0 := by
    rw [hC0]
    have : 1 ≤ ∑ i ∈ range (a + 1), m.choose i * 2 ^ i := by
      calc 1 = m.choose 0 * 2 ^ 0 := by simp
        _ ≤ _ := single_le_sum (f := fun i => m.choose i * 2 ^ i) (fun _ _ => Nat.zero_le _)
              (mem_range.2 (Nat.succ_pos a))
    exact_mod_cast this
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  change Pa * (ω * m / 32 - Real.log (C0 * D)) ≤ Tbar E u m + Real.log 2
  rcases hPa0.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; exact hTb0
  -- Pa > 0 forces Qc > 0
  have hQcpos : 0 < Qc := by
    obtain ⟨V, hV, x, hx, B, hEvB⟩ : ∃ V ∈ PV, ∃ x ∈ E, ∃ B,
        0 < (if Ev V (fib E u V x) x B then κ V (fib E u V x) x B else 0) := by
      by_contra hno
      push_neg at hno
      have : Pa ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hN0.le)
        (sum_nonpos fun V hV => sum_nonpos fun x hx => sum_nonpos fun B _ => hno V hV x hx B)
      linarith
    have hterm : 0 < Qp (fib E u V x) x *
        ∑ B', (if Ev V (fib E u V x) x B' then κ V (fib E u V x) x B' else 0) := by
      apply mul_pos (Qp_pos (fib_nonempty hx) (self_mem_fib hx))
      exact lt_of_lt_of_le hEvB (single_le_sum (f := fun B' =>
        if Ev V (fib E u V x) x B' then κ V (fib E u V x) x B' else 0)
        (fun B' _ => by split_ifs; exacts [maskW_nonneg hω0 hω1 V B', le_rfl]) (mem_univ B))
    have hnn : ∀ V ∈ PV, ∀ x ∈ E, ∀ z, 0 ≤ Qp (fib E u V x) z *
        ∑ B', (if Ev V (fib E u V x) z B' then κ V (fib E u V x) z B' else 0) :=
      fun V _ x _ z => mul_nonneg (hQp0 _ _) (sum_nonneg fun B' _ => by
        split_ifs; exacts [maskW_nonneg hω0 hω1 V B', le_rfl])
    rw [hQc]
    apply mul_pos (inv_pos.2 hN0)
    calc (0 : ℝ) < Qp (fib E u V x) x *
          ∑ B', (if Ev V (fib E u V x) x B' then κ V (fib E u V x) x B' else 0) := hterm
      _ ≤ ∑ z, Qp (fib E u V x) z *
          ∑ B', (if Ev V (fib E u V x) z B' then κ V (fib E u V x) z B' else 0) :=
          single_le_sum (fun z _ => hnn V hV x hx z) (mem_univ x)
      _ ≤ ∑ x' ∈ E, ∑ z, Qp (fib E u V x') z *
          ∑ B', (if Ev V (fib E u V x') z B' then κ V (fib E u V x') z B' else 0) :=
          single_le_sum (f := fun x' => ∑ z, Qp (fib E u V x') z *
            ∑ B', (if Ev V (fib E u V x') z B' then κ V (fib E u V x') z B' else 0))
            (fun x' hx' => sum_nonneg fun z _ => hnn V hV x' hx' z) hx
      _ ≤ _ := single_le_sum (f := fun V' => ∑ x' ∈ E, ∑ z, Qp (fib E u V' x') z *
            ∑ B', (if Ev V' (fib E u V' x') z B' then κ V' (fib E u V' x') z B' else 0))
            (fun V' hV' => sum_nonneg fun x' hx' => sum_nonneg fun z _ => hnn V' hV' x' hx' z) hV
  have hlog : ω * m / 32 - Real.log (C0 * D) ≤ Real.log (1 / Qc) := by
    have h1 : Real.log (1 / Qb) = ω * m / 32 - Real.log (C0 * D) := by
      rw [hQb, one_div, Real.log_inv, Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_exp]; ring
    rw [← h1]
    apply Real.log_le_log (by positivity)
    exact one_div_le_one_div_of_le hQcpos hQcle
  calc Pa * (ω * m / 32 - Real.log (C0 * D)) ≤ Pa * Real.log (1 / Qc) :=
        mul_le_mul_of_nonneg_left hlog hPa0
    _ ≤ _ := hT

end ReadB
