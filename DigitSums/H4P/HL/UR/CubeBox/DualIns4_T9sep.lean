import DigitSums.H4P.HL.UR.CubeBox.DualIns4_FejerSched

/-!
# DualIns4 (Q12999): the separation clause `T9sep` is a dichotomy on frequency VALUES

Falsified first (`work/falsify_t9sep.py`): pairwise separation of distinct INDICES `(ω, v, n)` is false,
because distinct indices carry the same frequency (glued corners `a_ω = a_0`; `n L^j = n'` across
endpoints).  The correct clause is a dichotomy: two resonant frequencies agree mod 1 or are
`δ`-separated in some coordinate; coefficients of agreeing frequencies are merged first.

* **`e_congr_of_dist1_zero`**: `dist1 (θ j - θ' j) = 0` for all `j` gives equal phases at integer `σ`.
* **`fejer_pi_avg_norm_merge`**: the averaging bound with the merged coefficients
  `c̃_m = Σ_{k ~ m} c_k` on the diagonal; hypothesis = the dichotomy (no separation of equal classes).
* **`fejer_pi_avg_norm_sched_merge`**: at the schedule `J = ⌊√Y⌋`, `δ = Y^{-1/4}`.
-/

open Finset BigOperators

namespace H4P.HL.UR.DC.DualIns4

open H4P.HL.UR

noncomputable section

theorem exists_int_of_dist1_zero (t : ℝ) (h : H4.dist1 t = 0) : ∃ z : ℤ, t = z := by
  refine ⟨round t, ?_⟩
  unfold H4.dist1 at h
  have := abs_eq_zero.mp h
  linarith

theorem spec_e_int (z : ℤ) : H4.Spec.e (z : ℝ) = 1 := by
  unfold H4.Spec.e
  have : (2 * (Real.pi : ℂ) * Complex.I * ((z : ℝ) : ℂ)) = (z : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this]
  exact Complex.exp_int_mul_two_pi_mul_I z

theorem e_congr_of_int {r : ℕ} (θ θ' : Fin r → ℝ) (σ : Fin r → ℤ)
    (h : ∀ j, ∃ z : ℤ, θ j - θ' j = z) :
    H4.Spec.e (∑ j : Fin r, θ j * (σ j : ℝ)) = H4.Spec.e (∑ j : Fin r, θ' j * (σ j : ℝ)) := by
  choose z hz using h
  have : ∑ j : Fin r, θ j * (σ j : ℝ)
      = ∑ j : Fin r, θ' j * (σ j : ℝ) + ((∑ j : Fin r, z j * σ j : ℤ) : ℝ) := by
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : θ j = θ' j + z j := by have := hz j; linarith
    rw [h2]; ring
  rw [this, spec_e_add, spec_e_int, mul_one]

/-- **PROVED (merged averaging)**: frequencies agreeing mod 1 are merged; classes are `δ`-separated.
The diagonal term is `Σ_{m rep} ‖Σ_{k ~ m} c_k‖²`; the off-diagonal cost is unchanged. -/
theorem fejer_pi_avg_norm_merge (r J : ℕ) (hJ : 1 ≤ J) (n : ℕ) (c : Fin n → ℂ)
    (θ : Fin n → Fin r → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hdich : ∀ k k' : Fin n, (∀ j, ∃ z : ℤ, θ k j - θ k' j = z) ∨
      ∃ j : Fin r, δ ≤ H4.dist1 (θ k j - θ k' j)) :
    ∃ (S : Finset (Fin n)) (c' : Fin n → ℂ),
      (∀ σ : Fin r → ℤ, ∑ k : Fin n, c k * H4.Spec.e (∑ j : Fin r, θ k j * (σ j : ℝ))
          = ∑ m ∈ S, c' m * H4.Spec.e (∑ j : Fin r, θ m j * (σ j : ℝ))) ∧
      (∑ m ∈ S, ‖c' m‖) ≤ ∑ k : Fin n, ‖c k‖ ∧
      ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
        (∏ j : Fin r, fejerWeight J (σ j)) *
          ‖∑ k : Fin n, c k * H4.Spec.e (∑ j : Fin r, θ k j * (σ j : ℝ))‖
      ≤ Real.sqrt (∑ m ∈ S, ‖c' m‖ ^ 2
          + (∑ k : Fin n, ‖c k‖) ^ 2 * (1 / (4 * (J : ℝ) ^ 2 * δ ^ 2))) := by
  classical
  let R : Fin n → Fin n → Prop := fun k k' => ∀ j, ∃ z : ℤ, θ k j - θ k' j = z
  have Rrefl : ∀ k, R k k := fun k j => ⟨0, by simp⟩
  have Rsymm : ∀ k k', R k k' → R k' k := by
    intro k k' h j
    obtain ⟨z, hz⟩ := h j
    exact ⟨-z, by push_cast; linarith⟩
  have Rtrans : ∀ k k' k'', R k k' → R k' k'' → R k k'' := by
    intro k k' k'' h1 h2 j
    obtain ⟨z, hz⟩ := h1 j
    obtain ⟨w, hw⟩ := h2 j
    exact ⟨z + w, by push_cast; linarith⟩
  let g : Fin n → Fin n := fun k => (univ.filter (R k)).min' ⟨k, by simp [Rrefl]⟩
  have hgR : ∀ k, R k (g k) := by
    intro k
    have := Finset.min'_mem (univ.filter (R k)) ⟨k, by simp [Rrefl]⟩
    simpa using this
  have hgeq : ∀ k k', R k k' → g k = g k' := by
    intro k k' h
    have hf : univ.filter (R k) = univ.filter (R k') := by
      ext x; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hx => Rtrans _ _ _ (Rsymm _ _ h) hx, fun hx => Rtrans _ _ _ h hx⟩
    simp only [g]; congr 1
  have hgg : ∀ k, g (g k) = g k := fun k => hgeq _ _ (Rsymm _ _ (hgR k))
  let S : Finset (Fin n) := univ.image g
  let c' : Fin n → ℂ := fun m => ∑ k ∈ univ.filter (fun k => g k = m), c k
  have hmaps : ∀ k ∈ (univ : Finset (Fin n)), g k ∈ S := fun k _ => mem_image_of_mem g (mem_univ k)
  have hid : ∀ σ : Fin r → ℤ, ∑ k : Fin n, c k * H4.Spec.e (∑ j : Fin r, θ k j * (σ j : ℝ))
      = ∑ m ∈ S, c' m * H4.Spec.e (∑ j : Fin r, θ m j * (σ j : ℝ)) := by
    intro σ
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [c', Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : g k = m := (mem_filter.mp hk).2
    rw [← hkm, e_congr_of_int (θ k) (θ (g k)) σ (hgR k)]
  have hl1 : (∑ m ∈ S, ‖c' m‖) ≤ ∑ k : Fin n, ‖c k‖ := by
    calc (∑ m ∈ S, ‖c' m‖) ≤ ∑ m ∈ S, ∑ k ∈ univ.filter (fun k => g k = m), ‖c k‖ :=
          Finset.sum_le_sum fun m _ => norm_sum_le _ _
      _ = ∑ k : Fin n, ‖c k‖ := Finset.sum_fiberwise_of_maps_to hmaps _
  refine ⟨S, c', hid, hl1, ?_⟩
  -- reindex the representatives by `Fin S.card`
  let e := S.equivFin
  have hsep : ∀ i i' : Fin S.card, i ≠ i' →
      ∃ j : Fin r, δ ≤ H4.dist1 (θ (e.symm i) j - θ (e.symm i') j) := by
    intro i i' hii
    rcases hdich (e.symm i) (e.symm i') with h | h
    · exfalso
      have h1 := hgeq _ _ h
      obtain ⟨a, ha⟩ := mem_image.mp (e.symm i).2
      obtain ⟨a', ha'⟩ := mem_image.mp (e.symm i').2
      have hs1 : g (e.symm i : Fin n) = (e.symm i : Fin n) := by rw [← ha.2, hgg]
      have hs2 : g (e.symm i' : Fin n) = (e.symm i' : Fin n) := by rw [← ha'.2, hgg]
      have : (e.symm i : Fin n) = (e.symm i' : Fin n) := by rw [← hs1, ← hs2]; exact h1
      exact hii (e.symm.injective (Subtype.ext this))
    · exact h
  have key := fejer_pi_avg_norm_le r J hJ S.card (fun i => c' (e.symm i)) (fun i => θ (e.symm i)) δ hδ hsep
  have hsum : ∀ σ : Fin r → ℤ, ∑ i : Fin S.card, c' (e.symm i) * H4.Spec.e (∑ j : Fin r, θ (e.symm i) j * (σ j : ℝ))
      = ∑ k : Fin n, c k * H4.Spec.e (∑ j : Fin r, θ k j * (σ j : ℝ)) := by
    intro σ
    rw [hid σ, ← Finset.sum_coe_sort S]
    exact Equiv.sum_comp e.symm (fun m : S => c' m * H4.Spec.e (∑ j : Fin r, θ m j * (σ j : ℝ)))
  have hn2 : ∑ i : Fin S.card, ‖c' (e.symm i)‖ ^ 2 = ∑ m ∈ S, ‖c' m‖ ^ 2 := by
    rw [← Finset.sum_coe_sort S]
    exact Equiv.sum_comp e.symm (fun m : S => ‖c' m‖ ^ 2)
  have hn1 : ∑ i : Fin S.card, ‖c' (e.symm i)‖ = ∑ m ∈ S, ‖c' m‖ := by
    rw [← Finset.sum_coe_sort S]
    exact Equiv.sum_comp e.symm (fun m : S => ‖c' m‖)
  simp only [hsum, hn2, hn1] at key
  refine key.trans (Real.sqrt_le_sqrt ?_)
  have h0 : 0 ≤ 1 / (4 * (J : ℝ) ^ 2 * δ ^ 2) := by positivity
  have h1 : 0 ≤ ∑ m ∈ S, ‖c' m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1 hl1 2) h0
  linarith

/-- **PROVED**: the merged averaging bound at the schedule `J = ⌊√Y⌋`, `δ = Y^{-1/4}`. -/
theorem fejer_pi_avg_norm_sched_merge (r Y : ℕ) (hY : 4 ≤ Y) (n : ℕ) (c : Fin n → ℂ)
    (θ : Fin n → Fin r → ℝ)
    (hdich : ∀ k k' : Fin n, (∀ j, ∃ z : ℤ, θ k j - θ k' j = z) ∨
      ∃ j : Fin r, (Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤ H4.dist1 (θ k j - θ k' j)) :
    ∃ (S : Finset (Fin n)) (c' : Fin n → ℂ),
      (∑ m ∈ S, ‖c' m‖) ≤ ∑ k : Fin n, ‖c k‖ ∧
      ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-((Nat.sqrt Y : ℕ) : ℤ)) (Nat.sqrt Y : ℕ)),
        (∏ j : Fin r, fejerWeight (Nat.sqrt Y) (σ j)) *
          ‖∑ k : Fin n, c k * H4.Spec.e (∑ j : Fin r, θ k j * (σ j : ℝ))‖
      ≤ Real.sqrt (∑ m ∈ S, ‖c' m‖ ^ 2
          + (∑ k : Fin n, ‖c k‖) ^ 2 * (Y : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hJ : 1 ≤ Nat.sqrt Y := by
    have : 2 ≤ Nat.sqrt Y := by rw [Nat.le_sqrt]; omega
    omega
  obtain ⟨S, c', -, h1, h2⟩ := fejer_pi_avg_norm_merge r (Nat.sqrt Y) hJ n c θ _
    (Real.rpow_pos_of_pos hY0 _) hdich
  refine ⟨S, c', h1, h2.trans (Real.sqrt_le_sqrt ?_)⟩
  have := fejer_sched_cost_le Y hY
  have h0 : 0 ≤ (∑ k : Fin n, ‖c k‖) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left this h0]

end

end H4P.HL.UR.DC.DualIns4

#print axioms H4P.HL.UR.DC.DualIns4.fejer_pi_avg_norm_merge
#print axioms H4P.HL.UR.DC.DualIns4.fejer_pi_avg_norm_sched_merge
