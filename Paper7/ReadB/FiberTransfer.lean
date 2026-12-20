/-
  ReadB/FiberTransfer.lean — the comparison experiment of §7.3 and its transfer (lem:transfer
  applied to joint laws with an adjoined kernel), in the m-subset model.

  Actual experiment: V uniform m-subset, X uniform on E, masks b drawn by a kernel κ(V, F, z, ·)
  where F = fib E u V X and z = X.  Comparison: the same, except that z is drawn from the
  product Q_F of the one-site marginals of F.  We realise both on the finite space of
  (V, x, z, b) with x ∈ E a representative of the fiber (each fiber appears |F| times, with P and
  Q both split evenly), so that KL(P ‖ Q) = T̄(m) exactly, and conclude
      P_actual(Ev) · log (1 / Q_comp(Ev)) ≤ T̄(m) + log 2.
-/
import Mathlib
import ReadB.Scale
import ReadB.Blue
import ReadB.Transfer

open Finset Real

namespace ReadB

variable {n : ℕ} {τ' : Type*} [DecidableEq τ']

theorem Qp_pos {F : Finset (Fin n → Bool)} (hF : F.Nonempty) {z : Fin n → Bool} (hz : z ∈ F) :
    0 < Qp F z := prod_pos fun i _ => margAt_pos F hF hz i

theorem sum_Qp (F : Finset (Fin n → Bool)) : ∑ z, Qp F z = 1 := by
  unfold Qp
  rw [← Fintype.prod_sum (fun i a => margAt F i a)]
  apply prod_eq_one; intro i _; simp [margAt, Fintype.sum_bool]

theorem sum_neg_log_Qp (F : Finset (Fin n → Bool)) (hF : F.Nonempty) :
    ∑ z ∈ F, - Real.log (Qp F z) = F.card * ∑ i, binEntropy (marg F i) := by
  have : ∀ z ∈ F, - Real.log (Qp F z) = ∑ i, - Real.log (margAt F i (z i)) := by
    intro z hz
    unfold Qp
    rw [Real.log_prod (fun i _ => (margAt_pos F hF hz i).ne'), ← sum_neg_distrib]
  rw [sum_congr rfl this, sum_comm, mul_sum]
  apply sum_congr rfl; intro i _
  rw [sum_neg_distrib, sum_log_margAt F hF i]; ring

/-- **Transfer from the comparison experiment.** -/
theorem fiber_transfer (E : Finset (Fin n → Bool)) (hE : E.Nonempty) (u : (Fin n → Bool) → τ')
    {m : ℕ} (hm : m ≤ n) {M : Type*} [Fintype M] [DecidableEq M]
    (κ : Finset (Fin n) → Finset (Fin n → Bool) → (Fin n → Bool) → M → ℝ)
    (hκ0 : ∀ V F z b, 0 ≤ κ V F z b) (hκ1 : ∀ V F z, ∑ b, κ V F z b = 1)
    (Ev : Finset (Fin n) → Finset (Fin n → Bool) → (Fin n → Bool) → M → Prop)
    [∀ V F z b, Decidable (Ev V F z b)]
    (hq : ((n.choose m : ℕ) * E.card : ℝ)⁻¹ * ∑ V ∈ powersetCard m (univ : Finset (Fin n)),
        ∑ x ∈ E, ∑ z, Qp (fib E u V x) z *
          ∑ b, (if Ev V (fib E u V x) z b then κ V (fib E u V x) z b else 0) < 1) :
    (((n.choose m : ℕ) * E.card : ℝ)⁻¹ * ∑ V ∈ powersetCard m (univ : Finset (Fin n)),
        ∑ x ∈ E, ∑ b, (if Ev V (fib E u V x) x b then κ V (fib E u V x) x b else 0))
      * Real.log (1 / (((n.choose m : ℕ) * E.card : ℝ)⁻¹ *
          ∑ V ∈ powersetCard m (univ : Finset (Fin n)), ∑ x ∈ E, ∑ z, Qp (fib E u V x) z *
            ∑ b, (if Ev V (fib E u V x) z b then κ V (fib E u V x) z b else 0)))
      ≤ Tbar E u m + Real.log 2 := by
  classical
  set PV := powersetCard m (univ : Finset (Fin n)) with hPV
  set N := ((n.choose m : ℕ) * E.card : ℝ) with hN
  have hC : (0 : ℝ) < (n.choose m : ℕ) := by exact_mod_cast Nat.choose_pos hm
  have hc : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have hN0 : 0 < N := by rw [hN]; positivity
  have hPVc : (PV.card : ℝ) = (n.choose m : ℕ) := by
    rw [hPV, card_powersetCard, card_univ, Fintype.card_fin]
  set Fx := fun V x => fib E u V x with hFx
  have hFne : ∀ V, ∀ x ∈ E, (Fx V x).Nonempty := fun V x hx => fib_nonempty hx
  have hFpos : ∀ V, ∀ x ∈ E, (0 : ℝ) < (Fx V x).card := fun V x hx => by
    exact_mod_cast (hFne V x hx).card_pos
  set s := ((PV ×ˢ E) ×ˢ (univ : Finset (Fin n → Bool))) ×ˢ (univ : Finset M) with hs
  set P : ((Finset (Fin n) × (Fin n → Bool)) × (Fin n → Bool)) × M → ℝ := fun ω =>
    if ω.1.2 ∈ Fx ω.1.1.1 ω.1.1.2 then
      κ ω.1.1.1 (Fx ω.1.1.1 ω.1.1.2) ω.1.2 ω.2 / (N * (Fx ω.1.1.1 ω.1.1.2).card) else 0 with hP
  set Q : ((Finset (Fin n) × (Fin n → Bool)) × (Fin n → Bool)) × M → ℝ := fun ω =>
    Qp (Fx ω.1.1.1 ω.1.1.2) ω.1.2 * κ ω.1.1.1 (Fx ω.1.1.1 ω.1.1.2) ω.1.2 ω.2 / N with hQ
  have hQp0 : ∀ (F : Finset (Fin n → Bool)) (z : Fin n → Bool), 0 ≤ Qp F z :=
    fun F z => prod_nonneg fun i _ => margAt_nonneg' F i _
  -- generic sum over s
  have hsum : ∀ g : ((Finset (Fin n) × (Fin n → Bool)) × (Fin n → Bool)) × M → ℝ,
      ∑ ω ∈ s, g ω = ∑ V ∈ PV, ∑ x ∈ E, ∑ z, ∑ b, g (((V, x), z), b) := by
    intro g
    rw [hs, sum_product, sum_product, sum_product]
  have hP0 : ∀ ω ∈ s, 0 ≤ P ω := by
    intro ω hω
    have hx := (mem_product.1 (mem_product.1 (mem_product.1 hω).1).1).2
    simp only [hP]; split_ifs
    · exact div_nonneg (hκ0 _ _ _ _) (mul_nonneg hN0.le (Nat.cast_nonneg _))
    · exact le_rfl
  have hQ0 : ∀ ω ∈ s, 0 ≤ Q ω := fun ω _ =>
    div_nonneg (mul_nonneg (hQp0 _ _) (hκ0 _ _ _ _)) hN0.le
  have hP1 : ∑ ω ∈ s, P ω = 1 := by
    rw [hsum]
    have : ∀ V ∈ PV, ∀ x ∈ E, ∑ z, ∑ b, P (((V, x), z), b) = N⁻¹ := by
      intro V _ x hx
      simp only [hP]
      rw [← sum_filter_add_sum_filter_not univ (fun z => z ∈ Fx V x)]
      rw [sum_eq_zero (s := univ.filter fun z => ¬ z ∈ Fx V x) (fun z hz => by
        rw [sum_eq_zero fun b _ => if_neg (mem_filter.1 hz).2]), add_zero]
      rw [sum_congr rfl (g := fun _ => ((Fx V x).card : ℝ)⁻¹ * N⁻¹) fun z hz => by
        rw [sum_congr rfl fun b _ => if_pos (mem_filter.1 hz).2, ← sum_div, hκ1]
        field_simp]
      rw [sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
      have := hFpos V x hx
      field_simp
    rw [sum_congr rfl fun V hV => sum_congr rfl fun x hx => this V hV x hx]
    simp only [sum_const, nsmul_eq_mul]
    rw [hPVc, hN]; field_simp
  have hQ1 : ∑ ω ∈ s, Q ω = 1 := by
    rw [hsum]
    have : ∀ V ∈ PV, ∀ x ∈ E, ∑ z, ∑ b, Q (((V, x), z), b) = N⁻¹ := by
      intro V _ x _
      simp only [hQ]
      rw [sum_congr rfl fun z _ => by rw [← sum_div, ← mul_sum, hκ1, mul_one], ← sum_div, sum_Qp]
      rw [one_div]
    rw [sum_congr rfl fun V hV => sum_congr rfl fun x hx => this V hV x hx]
    simp only [sum_const, nsmul_eq_mul]
    rw [hPVc, hN]; field_simp
  have hPQ : ∀ ω ∈ s, 0 < P ω → 0 < Q ω := by
    intro ω hω hPω
    have hx := (mem_product.1 (mem_product.1 (mem_product.1 hω).1).1).2
    simp only [hP] at hPω
    split_ifs at hPω with hz
    · have hκp : 0 < κ ω.1.1.1 (Fx ω.1.1.1 ω.1.1.2) ω.1.2 ω.2 := by
        by_contra h; push_neg at h
        have : κ ω.1.1.1 (Fx ω.1.1.1 ω.1.1.2) ω.1.2 ω.2 = 0 := le_antisymm h (hκ0 _ _ _ _)
        rw [this, zero_div] at hPω; exact lt_irrefl 0 hPω
      simp only [hQ]
      exact div_pos (mul_pos (Qp_pos (hFne _ _ hx) hz) hκp) hN0
    · exact absurd hPω (lt_irrefl 0)
  -- the event
  set Evs := s.filter (fun ω => Ev ω.1.1.1 (Fx ω.1.1.1 ω.1.1.2) ω.1.2 ω.2) with hEvs
  have hEvsub : Evs ⊆ s := filter_subset _ _
  have hEvsum : ∀ g : ((Finset (Fin n) × (Fin n → Bool)) × (Fin n → Bool)) × M → ℝ,
      ∑ ω ∈ Evs, g ω = ∑ V ∈ PV, ∑ x ∈ E, ∑ z, ∑ b,
        (if Ev V (Fx V x) z b then g (((V, x), z), b) else 0) := by
    intro g; rw [hEvs, sum_filter, hsum]
  have hQE : ∑ ω ∈ Evs, Q ω = N⁻¹ * ∑ V ∈ PV, ∑ x ∈ E, ∑ z, Qp (Fx V x) z *
      ∑ b, (if Ev V (Fx V x) z b then κ V (Fx V x) z b else 0) := by
    rw [hEvsum, mul_sum]; apply sum_congr rfl; intro V _
    rw [mul_sum]; apply sum_congr rfl; intro x _
    rw [mul_sum]; apply sum_congr rfl; intro z _
    rw [mul_sum, mul_sum]; apply sum_congr rfl; intro b _
    simp only [hQ]
    split_ifs
    · field_simp
    · simp
  have hPE : ∑ ω ∈ Evs, P ω = N⁻¹ * ∑ V ∈ PV, ∑ x ∈ E,
      ∑ b, (if Ev V (Fx V x) x b then κ V (Fx V x) x b else 0) := by
    rw [hEvsum, mul_sum]; apply sum_congr rfl; intro V _
    set ψ := fun y => ∑ b, (if Ev V (Fx V y) y b then κ V (Fx V y) y b else 0) with hψ
    have ha : ∀ x ∈ E, ∑ z, ∑ b, (if Ev V (Fx V x) z b then P (((V, x), z), b) else 0)
        = N⁻¹ * ((∑ y ∈ Fx V x, ψ y) / (Fx V x).card) := by
      intro x hx
      rw [← sum_filter_add_sum_filter_not univ (fun z => z ∈ Fx V x)]
      rw [sum_eq_zero (s := univ.filter fun z => ¬ z ∈ Fx V x) (fun z hz => by
        apply sum_eq_zero; intro b _; simp only [hP, if_neg (mem_filter.1 hz).2]; split_ifs <;> rfl),
        add_zero, filter_mem_eq_inter, univ_inter, sum_div, mul_sum]
      apply sum_congr rfl; intro y hy
      have hFy : Fx V y = Fx V x := fib_eq_of_mem hy
      simp only [hψ, hFy]
      rw [sum_div, mul_sum]; apply sum_congr rfl; intro b _
      simp only [hP, if_pos hy]
      split_ifs
      · field_simp
      · simp
    rw [sum_congr rfl ha, ← mul_sum]
    congr 1
    rw [sum_tower E (vkey u V) ψ]
    rfl
  -- KL = T̄
  have hKL : ∑ ω ∈ s, P ω * Real.log (P ω / Q ω) = Tbar E u m := by
    rw [hsum]
    have hin : ∀ V ∈ PV, ∀ x ∈ E, ∑ z, ∑ b, P (((V, x), z), b) * Real.log
        (P (((V, x), z), b) / Q (((V, x), z), b)) = N⁻¹ * TC (Fx V x) := by
      intro V _ x hx
      have hF := hFne V x hx
      have hFc := hFpos V x hx
      rw [← sum_filter_add_sum_filter_not univ (fun z => z ∈ Fx V x)]
      rw [sum_eq_zero (s := univ.filter fun z => ¬ z ∈ Fx V x) (fun z hz => by
        apply sum_eq_zero; intro b _; simp only [hP, if_neg (mem_filter.1 hz).2, zero_mul]),
        add_zero, filter_mem_eq_inter, univ_inter]
      have hz : ∀ z ∈ Fx V x, ∑ b, P (((V, x), z), b) * Real.log
          (P (((V, x), z), b) / Q (((V, x), z), b))
          = (N * (Fx V x).card)⁻¹ * (- Real.log (Fx V x).card - Real.log (Qp (Fx V x) z)) := by
        intro z hzF
        have hQz := Qp_pos hF hzF
        have hb : ∀ b, P (((V, x), z), b) * Real.log (P (((V, x), z), b) / Q (((V, x), z), b))
            = κ V (Fx V x) z b * ((N * (Fx V x).card)⁻¹ *
              (- Real.log (Fx V x).card - Real.log (Qp (Fx V x) z))) := by
          intro b
          simp only [hP, hQ, if_pos hzF]
          rcases (hκ0 V (Fx V x) z b).eq_or_lt with h0 | hpos
          · rw [← h0]; simp
          · have : κ V (Fx V x) z b / (N * (Fx V x).card) / (Qp (Fx V x) z * κ V (Fx V x) z b / N)
                = ((Fx V x).card * Qp (Fx V x) z)⁻¹ := by
              field_simp
            rw [this, Real.log_inv, Real.log_mul hFc.ne' hQz.ne']
            field_simp
            ring
        rw [sum_congr rfl fun b _ => hb b, ← sum_mul, hκ1, one_mul]
      have hsQ : ∑ z ∈ Fx V x, Real.log (Qp (Fx V x) z)
          = -((Fx V x).card * ∑ i, binEntropy (marg (Fx V x) i)) := by
        have := sum_neg_log_Qp _ hF; rw [sum_neg_distrib] at this; linarith
      rw [sum_congr rfl hz, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, hsQ]
      unfold TC
      field_simp
      ring
    rw [sum_congr rfl fun V hV => sum_congr rfl fun x hx => hin V hV x hx]
    unfold Tbar Tv
    rw [← hPV]
    simp only [← mul_sum]
    rw [hN]; field_simp
    try rfl
  have hT := transfer s Evs hEvsub P Q hP0 hP1 hQ0 hQ1 hPQ (by rw [hQE]; exact hq)
  rw [hPE, hQE, hKL] at hT
  exact hT

end ReadB
