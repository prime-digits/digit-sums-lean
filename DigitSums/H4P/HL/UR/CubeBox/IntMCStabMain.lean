import DigitSums.H4P.HL.UR.CubeBox.IntMCStabChain

/-!
# Thread stab: the `W⁺` comparison along shifts and one scale of stability

Port of `claim_stability_W_one`, `_W_two`, `_perM`, `_main` to the `S⁺` weight `MC.WP`
(G3-CORNERS §14.2). PROVED, standard axioms.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4 H4.Int H4.IntU
open scoped Classical

noncomputable section

set_option maxHeartbeats 1000000 in
/-- one-sided comparison of `W` along a chain of shifts, from a point of the support. -/
lemma stP_W_one (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) (hb : 2 ≤ ct.b) (hd : 3 ≤ ct.d) (c0 : ℝ) (hΔ : 0 < ct.Δ)
    (hΔc : 20 * ct.d * ct.Δ ≤ c0)
    (hsep : ∀ τ ∈ MC.slotsP ct, ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d) * ct.ν ≤ τ.2.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + c0) * ct.ν ≤ τ.2.2.2)
    (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ z : ℤ, |(z : ℝ)| ≤ 5 * ct.Xr → ∀ n ≤ ct.d, ∀ e ≤ ct.d, (m : ℝ) ^ e *
      |(((hasseDeriv n ct.P).eval ((m : ℤ) * z + ρ (lab0 q)) : ℤ) : ℝ)| ≤ K * ct.Xr ^ ((ct.d : ℝ) - n))
    (M : ℕ) (hM : ∀ r ≤ ct.d, (M : ℝ) ^ r ≤ 2 ^ ct.d * ct.Xr ^ (mu ct.d * r))
    (L : List ℤ) (hL : ∀ s ∈ L, claim_stability_Shift ct M s) (x : ℤ)
    (hx : |(x : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ 5 * ct.Xr)
    (hsmall : L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ))) ≤ 1)
    (hW : MC.WP ct m ρ 1 x M ≠ 0) :
    |MC.WP ct m ρ 1 (x + L.sum) M - MC.WP ct m ρ 1 x M| ≤ 8 ^ (MC.activeP ct).card * ((MC.activeP ct).card *
      (L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ))))) * MC.WP ct m ρ 4 x M := by
  set ε := L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ))) with hε
  have hε0 : 0 ≤ ε := by have := claim_stability_Xr_ge ct hb; rw [hε]; positivity
  have hgood : ∀ τ ∈ MC.activeP ct, dist1 (MC.phiP ct m ρ τ x M) ≤ 1 * MC.sigP ct τ := by
    intro τ hτ
    unfold MC.WP at hW
    have := (Finset.prod_ne_zero_iff.mp hW) τ hτ
    exact claim_stability_ptent_pos _ _ (by rw [one_mul]; exact stP_sig_pos ct hb τ) this
  have hch := stP_chain ct m ρ hb hd c0 hΔ hΔc hsep K hK0 hK M hM L hL x 1 zero_le_one hx hgood
    (by rw [← hε]; linarith)
  rw [← hε] at hch
  set δ : (ℕ × ℕ × ℕ × ℤ) → ℝ := fun τ => (MC.phiP ct m ρ τ (x + L.sum) M - MC.phiP ct m ρ τ x M)
    - round (MC.phiP ct m ρ τ (x + L.sum) M - MC.phiP ct m ρ τ x M)
  have hδ : ∀ τ ∈ MC.activeP ct, |δ τ| ≤ ε * MC.sigP ct τ := fun τ hτ => hch τ hτ
  have hA : ∀ τ, ktent (MC.sigP ct τ) (MC.phiP ct m ρ τ (x + L.sum) M) = ktent (MC.sigP ct τ) (MC.phiP ct m ρ τ x M + δ τ) := by
    intro τ
    unfold ktent
    congr 3
    have : MC.phiP ct m ρ τ x M + δ τ = MC.phiP ct m ρ τ (x + L.sum) M - (round (MC.phiP ct m ρ τ (x + L.sum) M - MC.phiP ct m ρ τ x M) : ℤ) := by
      simp only [δ]; ring
    rw [this, claim_stability_dist1_sub_int]
  unfold MC.WP
  rw [← Finset.prod_coe_sort, ← Finset.prod_coe_sort (MC.activeP ct) (fun τ => ptent (1 * MC.sigP ct τ) (MC.phiP ct m ρ τ x M)),
    ← Finset.prod_coe_sort (MC.activeP ct) (fun τ => ptent (4 * MC.sigP ct τ) (MC.phiP ct m ρ τ x M))]
  simp only [one_mul, claim_stability_ptent_eq]
  simp only [hA]
  have hσ : ∀ τ : (MC.activeP ct), 0 < MC.sigP ct τ := fun τ => stP_sig_pos ct hb τ
  have key := prod_diff_aux (Finset.univ : Finset (MC.activeP ct))
    (fun τ => ktent (MC.sigP ct τ) (MC.phiP ct m ρ τ x M + δ τ)) (fun τ => ktent (MC.sigP ct τ) (MC.phiP ct m ρ τ x M))
    (fun τ => ktent (4 * MC.sigP ct τ) (MC.phiP ct m ρ τ x M)) (fun _ => ε)
    (fun τ => ktent_nonneg _ _ (hσ τ)) (fun τ => ktent_nonneg _ _ (hσ τ))
    (fun τ => ktent_nonneg _ _ (by linarith [hσ τ])) (fun _ => hε0)
    (fun τ => ktent_le_wide _ _ _ (hσ τ) (by
      have := hδ τ τ.2; have := hσ τ; nlinarith))
    (fun τ => by
      have := ktent_le_wide (MC.sigP ct τ) (MC.phiP ct m ρ τ x M) 0 (hσ τ) (by simp [(hσ τ).le])
      simpa using this)
    (fun τ => ktent_shift _ _ _ _ (hσ τ) hε0 (by linarith) (hδ τ τ.2))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at key
  exact key

set_option maxHeartbeats 1000000 in
/-- two-sided comparison (also in reverse, from the translated support). -/
lemma stP_W_two (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) (hb : 2 ≤ ct.b) (hd : 3 ≤ ct.d) (c0 : ℝ) (hΔ : 0 < ct.Δ)
    (hΔc : 20 * ct.d * ct.Δ ≤ c0)
    (hsep : ∀ τ ∈ MC.slotsP ct, ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d) * ct.ν ≤ τ.2.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + c0) * ct.ν ≤ τ.2.2.2)
    (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ z : ℤ, |(z : ℝ)| ≤ 5 * ct.Xr → ∀ n ≤ ct.d, ∀ e ≤ ct.d, (m : ℝ) ^ e *
      |(((hasseDeriv n ct.P).eval ((m : ℤ) * z + ρ (lab0 q)) : ℤ) : ℝ)| ≤ K * ct.Xr ^ ((ct.d : ℝ) - n))
    (M : ℕ) (hM : ∀ r ≤ ct.d, (M : ℝ) ^ r ≤ 2 ^ ct.d * ct.Xr ^ (mu ct.d * r))
    (L : List ℤ) (hL : ∀ s ∈ L, claim_stability_Shift ct M s) (x : ℤ)
    (hx : |(x : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ 5 * ct.Xr)
    (hx' : |((x + L.sum : ℤ) : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ 5 * ct.Xr)
    (hsmall : L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ))) ≤ 1) :
    |MC.WP ct m ρ 1 (x + L.sum) M - MC.WP ct m ρ 1 x M| ≤ 8 ^ (MC.activeP ct).card * ((MC.activeP ct).card *
      (L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ)))))
        * (MC.WP ct m ρ 4 x M + MC.WP ct m ρ 4 (x + L.sum) M) := by
  set ε := L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ))) with hε
  have hε0 : 0 ≤ ε := by have := claim_stability_Xr_ge ct hb; rw [hε]; positivity
  have hK0' : 0 ≤ 8 ^ (MC.activeP ct).card * ((MC.activeP ct).card * ε) := by positivity
  have h4x := stP_W_nonneg ct m ρ hb 4 (by norm_num) x M
  have h4y := stP_W_nonneg ct m ρ hb 4 (by norm_num) (x + L.sum) M
  by_cases hW : MC.WP ct m ρ 1 x M ≠ 0
  · have := stP_W_one ct m ρ hb hd c0 hΔ hΔc hsep K hK0 hK M hM L hL x hx hsmall hW
    rw [← hε] at this
    calc _ ≤ _ := this
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hK0'
  push_neg at hW
  by_cases hW' : MC.WP ct m ρ 1 (x + L.sum) M ≠ 0
  · set L' := L.map (fun s => -s) with hL'
    have hL'S : ∀ s ∈ L', claim_stability_Shift ct M s := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      exact claim_stability_Shift_neg ct M t (hL t ht)
    have hneg : ∀ L0 : List ℤ, (L0.map (fun s => -s)).sum = -L0.sum := by
      intro L0; induction L0 with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hsum : L'.sum = -L.sum := by rw [hL']; exact hneg L
    have habs : (L'.map (fun s : ℤ => |(s : ℝ)|)).sum = (L.map (fun s : ℤ => |(s : ℝ)|)).sum := by
      rw [hL', List.map_map]; congr 1; apply List.map_congr_left; intro a _; simp
    have hlen : L'.length = L.length := by rw [hL', List.length_map]
    have := stP_W_one ct m ρ hb hd c0 hΔ hΔc hsep K hK0 hK M hM L' hL'S (x + L.sum)
      (by rw [habs]; exact hx') (by rw [hlen]; exact hsmall) hW'
    rw [hsum, hlen, ← hε, add_neg_cancel_right] at this
    rw [abs_sub_comm]
    calc _ ≤ _ := this
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hK0'
  push_neg at hW'
  rw [hW, hW', sub_self, abs_zero]
  positivity


/-- at fixed `M`: interior comparison plus the two endpoint strips. -/
lemma stP_perM (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) (hb : 2 ≤ ct.b) (M : ℕ) (S : ℤ) (Smax Kε : ℝ) (hKε : 0 ≤ Kε)
    (hS : |(S : ℝ)| ≤ Smax)
    (hint : ∀ x : ℤ, 0 ≤ x → x < 4 * (ct.Xn : ℤ) → 0 ≤ x + S → x + S < 4 * (ct.Xn : ℤ) →
      |MC.WP ct m ρ 1 (x + S) M - MC.WP ct m ρ 1 x M| ≤ Kε * (MC.WP ct m ρ 4 x M + MC.WP ct m ρ 4 (x + S) M)) :
    ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), |MC.WextP ct m ρ 1 (x + S) M - MC.WextP ct m ρ 1 x M|
      ≤ 2 * ∑ z ∈ Finset.Ico (0 : ℤ) (4 * ct.Xn : ℕ), (Kε * MC.WP ct m ρ 4 z M +
          (if (z : ℝ) < Smax ∨ 4 * (ct.Xn : ℝ) - Smax ≤ z then MC.WP ct m ρ 1 z M else 0)) := by
  set N : ℕ := 4 * ct.Xn
  have hN : (N : ℤ) = 4 * (ct.Xn : ℤ) := by simp [N]
  have hNr : ((N : ℤ) : ℝ) = 4 * (ct.Xn : ℝ) := by simp [N]
  set st : ℤ → ℝ := fun z => if (z : ℝ) < Smax ∨ 4 * (ct.Xn : ℝ) - Smax ≤ z then MC.WP ct m ρ 1 z M else 0
  have hst0 : ∀ z, 0 ≤ st z := fun z => by
    simp only [st]; split_ifs
    · exact stP_W_nonneg ct m ρ hb 1 one_pos z M
    · exact le_refl _
  set f : ℤ → ℝ := fun z => if 0 ≤ z ∧ z < (N : ℤ) then Kε * MC.WP ct m ρ 4 z M + st z else 0
  have hf0 : ∀ z, 0 ≤ f z := fun z => by
    simp only [f]; split_ifs
    · have := stP_W_nonneg ct m ρ hb 4 (by norm_num) z M
      have := hst0 z
      positivity
    · exact le_refl _
  have hfz : ∀ z, ¬ (0 ≤ z ∧ z < (N : ℤ)) → f z = 0 := fun z h => by simp only [f]; rw [if_neg h]
  have hSabs := abs_le.mp hS
  have hpt : ∀ x : ℤ, |MC.WextP ct m ρ 1 (x + S) M - MC.WextP ct m ρ 1 x M| ≤ f x + f (x + S) := by
    intro x
    have hW1x := stP_W_nonneg ct m ρ hb 1 one_pos x M
    have hW1y := stP_W_nonneg ct m ρ hb 1 one_pos (x + S) M
    have hW4x := stP_W_nonneg ct m ρ hb 4 (by norm_num) x M
    have hW4y := stP_W_nonneg ct m ρ hb 4 (by norm_num) (x + S) M
    have hfx := hf0 x
    have hfy := hf0 (x + S)
    unfold MC.WextP
    by_cases h1 : 0 ≤ x ∧ x < 4 * (ct.Xn : ℤ) <;> by_cases h2 : 0 ≤ x + S ∧ x + S < 4 * (ct.Xn : ℤ)
    · rw [if_pos h1, if_pos h2]
      have e1 : f x = Kε * MC.WP ct m ρ 4 x M + st x := by simp only [f]; rw [if_pos (by rw [hN]; exact h1)]
      have e2 : f (x + S) = Kε * MC.WP ct m ρ 4 (x + S) M + st (x + S) := by
        simp only [f]; rw [if_pos (by rw [hN]; exact h2)]
      have := hint x h1.1 h1.2 h2.1 h2.2
      have := hst0 x; have := hst0 (x + S)
      rw [e1, e2]; nlinarith
    · rw [if_pos h1, if_neg h2, zero_sub, abs_neg, abs_of_nonneg hW1x]
      have e1 : f x = Kε * MC.WP ct m ρ 4 x M + st x := by simp only [f]; rw [if_pos (by rw [hN]; exact h1)]
      have hs : st x = MC.WP ct m ρ 1 x M := by
        simp only [st]; rw [if_pos]
        have hx0 : (0 : ℝ) ≤ x := by exact_mod_cast h1.1
        rcases not_and_or.mp h2 with h | h
        · left; push_neg at h
          have : ((x + S : ℤ) : ℝ) < 0 := by exact_mod_cast h
          push_cast at this; linarith
        · right; push_neg at h
          have : (4 * (ct.Xn : ℤ) : ℝ) ≤ ((x + S : ℤ) : ℝ) := by exact_mod_cast h
          push_cast at this; linarith
      rw [e1, hs]
      have : 0 ≤ Kε * MC.WP ct m ρ 4 x M := by positivity
      linarith
    · rw [if_neg h1, if_pos h2, sub_zero, abs_of_nonneg hW1y]
      have e2 : f (x + S) = Kε * MC.WP ct m ρ 4 (x + S) M + st (x + S) := by
        simp only [f]; rw [if_pos (by rw [hN]; exact h2)]
      have hs : st (x + S) = MC.WP ct m ρ 1 (x + S) M := by
        simp only [st]; rw [if_pos]
        push_cast
        rcases not_and_or.mp h1 with h | h
        · left; push_neg at h
          have : (x : ℝ) < 0 := by exact_mod_cast h
          linarith
        · right; push_neg at h
          have : (4 * (ct.Xn : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
          push_cast at this; linarith
      rw [e2, hs]
      have : 0 ≤ Kε * MC.WP ct m ρ 4 (x + S) M := by positivity
      linarith
    · rw [if_neg h1, if_neg h2, sub_zero, abs_zero]; linarith
  calc ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), |MC.WextP ct m ρ 1 (x + S) M - MC.WextP ct m ρ 1 x M|
      ≤ ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), (f (x + 0) + f (x + S)) :=
        Finset.sum_le_sum fun x _ => by rw [add_zero]; exact hpt x
    _ = ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), f (x + 0)
          + ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), f (x + S) := Finset.sum_add_distrib
    _ ≤ ∑ z ∈ Finset.Ico (0 : ℤ) N, f z + ∑ z ∈ Finset.Ico (0 : ℤ) N, f z :=
        add_le_add (claim_stability_sum_shift f hf0 N hfz _ 0) (claim_stability_sum_shift f hf0 N hfz _ S)
    _ = 2 * ∑ z ∈ Finset.Ico (0 : ℤ) N, (Kε * MC.WP ct m ρ 4 z M + st z) := by
        rw [← two_mul]; congr 1
        refine Finset.sum_congr rfl fun z hz => ?_
        simp only [f]; rw [if_pos (Finset.mem_Ico.mp hz)]


lemma stP_slots_card (ct : Ctx) (Hn : ℕ) (hH : ct.H ≤ Hn) :
    ct.slots.card ≤ (ct.d + 1) ^ 2 * (Hn + 1) ^ ct.d := by
  unfold Ctx.slots
  refine (Finset.card_biUnion_le).trans ?_
  have : ∀ rj ∈ (range (ct.d + 1)) ×ˢ (range (ct.d + 1)),
      (if 2 ≤ rj.1 ∧ rj.1 + rj.2 ≤ ct.d then
        (Finset.range ct.H).biUnion fun h =>
          (Fintype.piFinset fun _ : Fin (rj.1 - 2) => Finset.range ct.H).image fun is =>
            (rj.1, rj.2, (ct.bd.p h : ℤ) - 2 * (ct.bd.a h : ℤ) - ∑ i, (ct.bd.a (is i) : ℤ)
              - (rj.2 : ℤ) * ct.A)
      else ∅).card ≤ (Hn + 1) ^ ct.d := by
    intro rj _
    split_ifs with hc
    · refine (Finset.card_biUnion_le).trans ?_
      have : ∀ h ∈ range ct.H, ((Fintype.piFinset fun _ : Fin (rj.1 - 2) => Finset.range ct.H).image
          fun is => (rj.1, rj.2, (ct.bd.p h : ℤ) - 2 * (ct.bd.a h : ℤ) - ∑ i, (ct.bd.a (is i) : ℤ)
              - (rj.2 : ℤ) * ct.A)).card ≤ (Hn + 1) ^ (rj.1 - 2) := by
        intro h _
        refine Finset.card_image_le.trans ?_
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
          Fintype.card_fin]
        exact Nat.pow_le_pow_left (by omega) _
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      calc ct.H * (Hn + 1) ^ (rj.1 - 2) ≤ (Hn + 1) * (Hn + 1) ^ (rj.1 - 2) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (Hn + 1) ^ (rj.1 - 2 + 1) := by ring
        _ ≤ (Hn + 1) ^ ct.d := Nat.pow_le_pow_right (by omega) (by omega)
    · simp
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]
  ring_nf; exact le_refl _

/-- `|S⁺_active| ≤ (d + 1)^3 (H + 1)^d` (each `S⁺` slot is an INT slot with a `j' ≤ d`). -/
lemma stP_activeP_card (ct : Ctx) (Hn : ℕ) (hH : ct.H ≤ Hn) :
    (MC.activeP ct).card ≤ (ct.d + 1) ^ 3 * (Hn + 1) ^ ct.d := by
  unfold MC.activeP
  refine (Finset.card_filter_le _ _).trans ?_
  unfold MC.slotsP
  refine Finset.card_image_le.trans ?_
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_range]
  have := stP_slots_card ct Hn hH
  calc _ ≤ (ct.d + 1) ^ 2 * (Hn + 1) ^ ct.d * (ct.d + 1) := Nat.mul_le_mul_right _ this
    _ = _ := by ring


set_option maxHeartbeats 2000000 in
lemma stP_main (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) (hb : 2 ≤ ct.b) (hd : 3 ≤ ct.d)
    (hB : BandsOK ct.P ct.pr ct.ν ct.bd)
    (c0 : ℝ) (l' : ℕ) (hS : SepOKPlus ct.d ct.pr.m ct.pr.E ct.pr.a0 c0 l') (hk : l' ≤ ct.pr.k)
    (ha1 : lam ct.d ≤ ct.pr.a0) (ha2 : ct.pr.a0 ≤ 2 * lam ct.d) (hEm : ∀ x ∈ ct.pr.E, x < ct.pr.m)
    (hm1 : 1 ≤ ct.pr.m) (hΔ : 0 < ct.Δ) (hΔle : ct.Δ ≤ 2 * lam ct.d) (hΔc : 20 * ct.d * ct.Δ ≤ c0)
    (Hn : ℕ) (hHn : ct.H ≤ Hn)
    (hν1 : 1 ≤ ct.ν) (hνc : ((ct.d : ℝ) + 1) < c0 * ct.ν)
    (K : ℝ) (hK0 : 0 ≤ K)
    (hKb : ∀ z : ℤ, |(z : ℝ)| ≤ 5 * ct.Xr → ∀ n ≤ ct.d, ∀ e ≤ ct.d, (m : ℝ) ^ e *
      |(((hasseDeriv n ct.P).eval ((m : ℤ) * z + ρ (lab0 q)) : ℤ) : ℝ)| ≤ K * ct.Xr ^ ((ct.d : ℝ) - n))
    (hsmall : ((Hn : ℝ) + 1) * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K))
      * ct.Xr ^ (-(9 * ct.Δ))) ≤ 1)
    (hSX : 2 * ((Hn : ℝ) + 1) * ct.Xr ^ (0.95 : ℝ) ≤ ct.Xr)
    (B : ℝ) (h4 : ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn),
          ((ct.Mset.card : ℝ)⁻¹ * ∑ M ∈ ct.Mset, MC.WP ct m ρ 4 x M - MC.ZP ct m 4) ^ 2 ≤ B)
    (hZ4 : MC.ZP ct m 4 ≤ MC.ZP ct m 1) (hZ1 : 1 ≤ MC.ZP ct m 1)
    (Bm : ℝ) (hmass : ∑ x ∈ Finset.range (4 * ct.Xn),
        |∑ M ∈ ct.Mset, MC.jwP ct m ρ x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| ≤ Bm)
    (u : Fin ct.H → ℕ → ℤ) (y : ℕ → ℤ)
    (hu : ∀ h M, (|u h M| : ℝ) ≤ ct.Xr ^ (ct.Δ / 10)) (hy : ∀ M, (|y M| : ℝ) ≤ ct.Xr ^ (ct.Δ / 10)) :
    ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ ct.Mset,
        |MC.WextP ct m ρ 1 (x + ∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M) M - MC.WextP ct m ρ 1 x M|
          / MC.ZP ct m 1 / (4 * (ct.Xn : ℝ) * ct.Mset.card)
      ≤ 2 * (8 ^ ((ct.d + 1) ^ 3 * (Hn + 1) ^ ct.d) * (((ct.d + 1) ^ 3 * (Hn + 1) ^ ct.d : ℕ) *
          (((Hn : ℝ) + 1) * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K))
            * ct.Xr ^ (-(9 * ct.Δ)))))) * (1 + Real.sqrt B)
        + 2 * ((2 * (2 * ((Hn : ℝ) + 1) * ct.Xr ^ (0.95 : ℝ)) + 2) / (4 * ct.Xr) + Bm) := by
  set X := ct.Xr with hXdef
  have hX1 : 1 ≤ X := claim_stability_Xr_ge ct hb
  have hX0 : 0 < X := by linarith
  have hXn : (ct.Xn : ℝ) = X := by rw [hXdef]; unfold Ctx.Xn Ctx.Xr; push_cast; rfl
  set e := ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * X ^ (-(9 * ct.Δ)) with he
  have he0 : 0 ≤ e := by rw [he]; positivity
  set Nc : ℕ := (ct.d + 1) ^ 3 * (Hn + 1) ^ ct.d
  set Kε := 8 ^ Nc * ((Nc : ℝ) * (((Hn : ℝ) + 1) * e)) with hKε
  have hKε0 : 0 ≤ Kε := by positivity
  set Smax := 2 * ((Hn : ℝ) + 1) * X ^ (0.95 : ℝ) with hSmax
  have hSmax0 : 0 ≤ Smax := by positivity
  have hsep := stP_sep ct (by omega) hB c0 l' hS hk
    (le_trans (claim_stability_lam_pos _ (by omega)).le ha1) hm1 hν1 hνc
  have hcard := stP_activeP_card ct Hn hHn
  set Z := MC.ZP ct m 1
  have hZ0 : 0 < Z := by linarith
  set N : ℕ := 4 * ct.Xn
  have hNr : (N : ℝ) = 4 * X := by simp only [N]; push_cast; rw [hXn]
  set c := (ct.Mset.card : ℝ)
  -- per M: the bound of the x-sum
  have hperM : ∀ M ∈ ct.Mset,
      ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn),
        |MC.WextP ct m ρ 1 (x + ∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M) M - MC.WextP ct m ρ 1 x M|
      ≤ 2 * ∑ z ∈ Finset.Ico (0 : ℤ) (4 * ct.Xn : ℕ), (Kε * MC.WP ct m ρ 4 z M +
          (if (z : ℝ) < Smax ∨ 4 * (ct.Xn : ℝ) - Smax ≤ z then MC.WP ct m ρ 1 z M else 0)) := by
    intro M hM
    obtain ⟨L, hL, hLs, hLl, hLa⟩ := claim_stability_list ct hb hd hB hEm hm1 ha1 ha2 hΔle hΔ.le M hM u y hu hy
    have hHr : (ct.H : ℝ) ≤ Hn := by exact_mod_cast hHn
    have hLa' : (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ Smax := by
      refine hLa.trans ?_
      rw [hSmax]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    have hSabs : |((L.sum : ℤ) : ℝ)| ≤ Smax := by
      refine le_trans ?_ hLa'
      have : ∀ L0 : List ℤ, |((L0.sum : ℤ) : ℝ)| ≤ (L0.map (fun s : ℤ => |(s : ℝ)|)).sum := by
        intro L0; induction L0 with
        | nil => simp
        | cons a t ih =>
          simp only [List.sum_cons, List.map_cons]; rw [Int.cast_add]
          exact (abs_add_le _ _).trans (by linarith)
      exact this L
    have eL : ∀ x : ℤ, x + ∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M = x + L.sum :=
      fun x => by rw [hLs, add_assoc]
    simp only [eL]
    refine stP_perM ct m ρ hb M L.sum Smax Kε hKε0 hSabs ?_
    intro x hx0 hx4 hy0 hy4
    have hxr : |(x : ℝ)| ≤ 4 * X := by
      rw [abs_of_nonneg (by exact_mod_cast hx0)]
      have : (x : ℝ) < 4 * (ct.Xn : ℝ) := by exact_mod_cast hx4
      rw [hXn] at this; linarith
    have hyr : |((x + L.sum : ℤ) : ℝ)| ≤ 4 * X := by
      rw [abs_of_nonneg (by exact_mod_cast hy0)]
      have : ((x + L.sum : ℤ) : ℝ) < 4 * (ct.Xn : ℝ) := by exact_mod_cast hy4
      rw [hXn] at this; linarith
    have hsm : (L.length : ℝ) * e ≤ 1 := by
      rw [hLl]; push_cast
      have : ((ct.H : ℝ) + 1) * e ≤ ((Hn : ℝ) + 1) * e :=
        mul_le_mul_of_nonneg_right (by linarith) he0
      linarith
    have := stP_W_two ct m ρ hb hd c0 hΔ hΔc hsep K hK0 hKb M (claim_stability_hM ct hb M hM)
      L hL x (by linarith) (by linarith) hsm
    rw [← he] at this
    refine this.trans ?_
    have h4x := stP_W_nonneg ct m ρ hb 4 (by norm_num) x M
    have h4y := stP_W_nonneg ct m ρ hb 4 (by norm_num) (x + L.sum) M
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [hKε]
    have hc1 : ((MC.activeP ct).card : ℝ) ≤ Nc := by exact_mod_cast hcard
    have hc2 : (8 : ℝ) ^ (MC.activeP ct).card ≤ 8 ^ Nc := pow_le_pow_right₀ (by norm_num) hcard
    have hc3 : (L.length : ℝ) * e ≤ ((Hn : ℝ) + 1) * e := by
      rw [hLl]; push_cast; exact mul_le_mul_of_nonneg_right (by linarith) he0
    exact mul_le_mul hc2 (mul_le_mul hc1 hc3 (by positivity) (by positivity)) (by positivity) (by positivity)
  -- assemble
  have hD0 : 0 ≤ 4 * (ct.Xn : ℝ) * c := by positivity
  set st : ℤ → ℕ → ℝ := fun z M =>
    if (z : ℝ) < Smax ∨ 4 * (ct.Xn : ℝ) - Smax ≤ z then MC.WP ct m ρ 1 z M else 0 with hst
  set A := ∑ M ∈ ct.Mset, ∑ n ∈ Finset.range N, MC.WP ct m ρ 4 (n : ℤ) M / Z / (4 * (ct.Xn : ℝ) * c)
  set Bst := ∑ M ∈ ct.Mset, ∑ n ∈ Finset.range N, st (n : ℤ) M / Z / (4 * (ct.Xn : ℝ) * c)
  have step1 : ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ ct.Mset,
        |MC.WextP ct m ρ 1 (x + ∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M) M - MC.WextP ct m ρ 1 x M|
          / MC.ZP ct m 1 / (4 * (ct.Xn : ℝ) * ct.Mset.card) ≤ 2 * Kε * A + 2 * Bst := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ M ∈ ct.Mset, (2 * ∑ z ∈ Finset.Ico (0 : ℤ) (4 * ct.Xn : ℕ), (Kε * MC.WP ct m ρ 4 z M + st z M))
            / Z / (4 * (ct.Xn : ℝ) * c) := by
          refine Finset.sum_le_sum fun M hM => ?_
          rw [← Finset.sum_div, ← Finset.sum_div]
          exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hperM M hM) hZ0.le) hD0
      _ = 2 * Kε * A + 2 * Bst := by
          simp only [A, Bst, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun M _ => ?_
          rw [claim_stability_Ico_range (fun z => 2 * (Kε * MC.WP ct m ρ 4 z M + st z M)) (4 * ct.Xn),
            Finset.sum_div, Finset.sum_div]
          refine Finset.sum_congr rfl fun n _ => ?_
          ring
  -- the W⁺ mass
  have hA : A ≤ 1 + Real.sqrt B := by
    have e1 : A = Z⁻¹ * (((N : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (c⁻¹ * ∑ M ∈ ct.Mset, MC.WP ct m ρ 4 (n : ℤ) M)) := by
      simp only [A]
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => ?_
      have : ((N : ℕ) : ℝ) = 4 * (ct.Xn : ℝ) := by simp only [N]; push_cast; ring
      rw [this]; ring
    rw [e1]
    exact claim_stability_partA N (fun n => c⁻¹ * ∑ M ∈ ct.Mset, MC.WP ct m ρ 4 (n : ℤ) M) (MC.ZP ct m 4) Z hZ1 hZ4 B h4
  -- the strips
  have hBst : Bst ≤ (2 * Smax + 2) / (4 * X) + Bm := by
    have e1 : ∀ n ∈ Finset.range N, ∑ M ∈ ct.Mset, st (n : ℤ) M / Z / (4 * (ct.Xn : ℝ) * c)
        ≤ (if (n : ℝ) < Smax ∨ (N : ℝ) - Smax ≤ n then ((N : ℕ) : ℝ)⁻¹ else 0)
          + |∑ M ∈ ct.Mset, MC.jwP ct m ρ n M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| := by
      intro n hn
      have hn' : (0 : ℤ) ≤ n ∧ (n : ℤ) < 4 * (ct.Xn : ℤ) := by
        have := Finset.mem_range.mp hn; constructor <;> omega
      have hjw : ∀ M, MC.jwP ct m ρ n M = MC.WP ct m ρ 1 (n : ℤ) M / Z / (4 * (ct.Xn : ℝ) * c) := by
        intro M; unfold MC.jwP MC.WextP; rw [if_pos hn']
      have hNN : ((N : ℕ) : ℝ) = ((4 * ct.Xn : ℕ) : ℝ) := rfl
      have hNr' : (N : ℝ) = 4 * (ct.Xn : ℝ) := by simp only [N]; push_cast; ring
      by_cases hs : (n : ℝ) < Smax ∨ (N : ℝ) - Smax ≤ n
      · rw [if_pos hs]
        have hs' : ((n : ℤ) : ℝ) < Smax ∨ 4 * (ct.Xn : ℝ) - Smax ≤ ((n : ℤ) : ℝ) := by
          rw [Int.cast_natCast, ← hNr']; exact hs
        have : ∑ M ∈ ct.Mset, st (n : ℤ) M / Z / (4 * (ct.Xn : ℝ) * c) = ∑ M ∈ ct.Mset, MC.jwP ct m ρ n M := by
          refine Finset.sum_congr rfl fun M _ => ?_
          rw [hjw M]; simp only [st]; rw [if_pos hs']
        rw [this, hNN]
        have := le_abs_self (∑ M ∈ ct.Mset, MC.jwP ct m ρ n M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹)
        linarith
      · rw [if_neg hs]
        have hs' : ¬ (((n : ℤ) : ℝ) < Smax ∨ 4 * (ct.Xn : ℝ) - Smax ≤ ((n : ℤ) : ℝ)) := by
          rw [Int.cast_natCast, ← hNr']; exact hs
        have : ∑ M ∈ ct.Mset, st (n : ℤ) M / Z / (4 * (ct.Xn : ℝ) * c) = 0 := by
          refine Finset.sum_eq_zero fun M _ => ?_
          simp only [st]; rw [if_neg hs']; simp
        rw [this]; simp
    have e2 : Bst = ∑ n ∈ Finset.range N, ∑ M ∈ ct.Mset, st (n : ℤ) M / Z / (4 * (ct.Xn : ℝ) * c) := by
      simp only [Bst]; rw [Finset.sum_comm]
    rw [e2]
    refine (Finset.sum_le_sum e1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc := claim_stability_strip_card N Smax hSmax0
    have hN0 : (0 : ℝ) < N := by rw [hNr]; linarith
    have : ((((range N).filter (fun z : ℕ => (z : ℝ) < Smax ∨ (N : ℝ) - Smax ≤ z)).card : ℝ))
        * ((N : ℕ) : ℝ)⁻¹ ≤ (2 * Smax + 2) / (4 * X) := by
      rw [← hNr, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hc hN0.le
    linarith
  calc _ ≤ 2 * Kε * A + 2 * Bst := step1
    _ ≤ 2 * Kε * (1 + Real.sqrt B) + 2 * ((2 * Smax + 2) / (4 * X) + Bm) := by
        have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * Kε)
        linarith
    _ = _ := by rw [hKε, hSmax]

/-! ## the claim -/

end

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.stP_W_two
#print axioms H4P.HL.UR.DC.IntMC.stP_perM
#print axioms H4P.HL.UR.DC.IntMC.stP_main
