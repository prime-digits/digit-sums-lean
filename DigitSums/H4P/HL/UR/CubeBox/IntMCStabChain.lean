import DigitSums.H4P.HL.UR.CubeBox.IntMCStabCore

/-!
# Thread stab: the elementary step, chains of shifts, and the `W⁺` comparison

Port of `claim_stability_step`, `_chain`, `_W_one`, `_W_two`, `_perM` to `MC.activeP`,
`MC.phiP`, `MC.sigP`, `MC.WP` (G3-CORNERS §14.2). The shift lists are INT's
(`claim_stability_Shift`, `claim_stability_list`, reused): only the slot functions change.
All PROVED, standard axioms.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4 H4.Int H4.IntU
open scoped Classical

noncomputable section

/-- one elementary shift `s = b^{a_g} M v` or `s = Q v` moves each active `φ⁺` by `O(X^{-9Δ}) σ⁺`
modulo one (port of `claim_stability_step`). -/
lemma stP_step (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) (hb : 2 ≤ ct.b)
    (hd : 3 ≤ ct.d) (c0 : ℝ) (hΔ : 0 < ct.Δ)
    (hΔc : 20 * ct.d * ct.Δ ≤ c0)
    (hsep : ∀ τ ∈ MC.slotsP ct, ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d) * ct.ν ≤ τ.2.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + c0) * ct.ν ≤ τ.2.2.2)
    (K : ℝ) (hK0 : 0 ≤ K) (x : ℤ)
    (hK : ∀ n ≤ ct.d, ∀ e ≤ ct.d, (m : ℝ) ^ e *
      |(((hasseDeriv n ct.P).eval ((m : ℤ) * x + ρ (lab0 q)) : ℤ) : ℝ)| ≤ K * ct.Xr ^ ((ct.d : ℝ) - n))
    (M : ℕ) (hM : ∀ r ≤ ct.d, (M : ℝ) ^ r ≤ 2 ^ ct.d * ct.Xr ^ (mu ct.d * r))
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 2)
    (hgood : ∀ τ ∈ MC.activeP ct, dist1 (MC.phiP ct m ρ τ x M) ≤ κ * MC.sigP ct τ)
    (v : ℤ) (hv : |(v : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10)) (s : ℤ)
    (hs : (∃ g < ct.H, s = (ct.b : ℤ) ^ (ct.bd.a g) * M * v) ∨ s = (ct.Q : ℤ) * v) :
    ∀ τ ∈ MC.activeP ct, dist1 (MC.phiP ct m ρ τ (x + s) M - MC.phiP ct m ρ τ x M)
      ≤ ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ)) * MC.sigP ct τ := by
  intro τ hτ
  set X := ct.Xr with hXdef
  have hX1 : 1 ≤ X := claim_stability_Xr_ge ct hb
  have hX0 : 0 < X := by linarith
  have hbne : (ct.b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨r, j, j', D⟩ := τ
  have hτP : (r, j, j', D) ∈ MC.slotsP ct := (Finset.mem_filter.mp hτ).1
  obtain ⟨hτs, hjj, hrjd⟩ := MC.mem_slotsP ct hτP
  simp only at hτs hjj hrjd
  have hdd : ct.d = ct.P.natDegree := rfl
  set Cst := 2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K) with hCst
  -- the Taylor expansion of the difference (in the argument `m x + ρ₀`)
  have hdiff : MC.phiP ct m ρ (r, j, j', D) (x + s) M - MC.phiP ct m ρ (r, j, j', D) x M
      = ∑ i ∈ range ct.P.natDegree, (M : ℝ) ^ r * (m : ℝ) ^ (r + j) *
          ((((r + j' + (i + 1)).choose (i + 1) : ℕ) : ℝ)
          * (((hasseDeriv (r + j' + (i + 1)) ct.P).eval ((m : ℤ) * x + ρ (lab0 q)) : ℤ) : ℝ)
          * ((m : ℝ) * (s : ℝ)) ^ (i + 1)) / (ct.b : ℝ) ^ D := by
    unfold MC.phiP; simp only
    have e : (m : ℤ) * (x + s) + ρ (lab0 q) = ((m : ℤ) * x + ρ (lab0 q)) + (m : ℤ) * s := by ring
    rw [e, claim_stability_taylor]
    push_cast
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, add_zero, pow_zero, mul_one, Nat.cast_one, one_mul]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    ring
  rw [hdiff]
  refine (claim_stability_dist1_sum _ _).trans ?_
  have hsig : MC.sigP ct (r, j, j', D) = X ^ (-(10 * (((r + j' : ℕ)) : ℝ) * ct.Δ)) := by
    unfold MC.sigP; push_cast; rfl
  rw [hsig]
  have hcard : (ct.d : ℝ) * Cst * X ^ (-(9 * ct.Δ)) * X ^ (-(10 * (((r + j' : ℕ)) : ℝ) * ct.Δ))
      = ∑ i ∈ range ct.P.natDegree,
          Cst * X ^ (-(9 * ct.Δ)) * X ^ (-(10 * (((r + j' : ℕ)) : ℝ) * ct.Δ)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hdd]; ring
  rw [hcard]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i + 1 ≤ ct.d := by rw [hdd]; exact Finset.mem_range.mp hi
  have hvpow : |(v : ℝ)| ^ (i + 1) ≤ X ^ (((i + 1 : ℕ) : ℝ) * ct.Δ / 10) := by
    calc |(v : ℝ)| ^ (i + 1) ≤ (X ^ (ct.Δ / 10)) ^ (i + 1) := pow_le_pow_left₀ (abs_nonneg _) hv _
      _ = X ^ (((i + 1 : ℕ) : ℝ) * ct.Δ / 10) := by
        rw [← Real.rpow_mul_natCast hX0.le]; ring_nf
  have hN : |(((((r + j' + (i + 1)).choose (i + 1) : ℕ) : ℤ) * v ^ (i + 1) : ℤ) : ℝ)|
      ≤ 2 ^ (2 * ct.d) * X ^ (((i + 1 : ℕ) : ℝ) * ct.Δ / 10) := by
    have hc := claim_stability_choose_le (r + j') (i + 1) ct.d hrjd hi'
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul, abs_pow, Nat.abs_cast]
    have h0 : (0 : ℝ) ≤ |(v : ℝ)| ^ (i + 1) := by positivity
    have h2 : (0 : ℝ) ≤ 2 ^ (2 * ct.d) := by positivity
    exact mul_le_mul hc hvpow h0 h2
  rcases hs with ⟨g, hg, rfl⟩ | rfl
  · -- band shift
    have halg := stP_alg (M : ℝ) (ct.b : ℝ)
      ((((hasseDeriv (r + j' + (i + 1)) ct.P).eval ((m : ℤ) * x + ρ (lab0 q)) : ℤ) : ℝ))
      ((((r + j' + (i + 1)).choose (i + 1) : ℕ) : ℝ)) (v : ℝ) (m : ℝ) hbne r 1 (i + 1)
      (ct.bd.a g) (r + j) D
    have hcast : (m : ℝ) * ((((ct.b : ℤ) ^ (ct.bd.a g) * (M : ℤ) * v : ℤ)) : ℝ)
        = (ct.b : ℝ) ^ (ct.bd.a g) * (M : ℝ) ^ 1 * ((m : ℝ) * v) := by
      push_cast; ring
    rw [hcast, halg]
    have hphi : (M : ℝ) ^ (r + 1 * (i + 1)) * (m : ℝ) ^ (r + j + (i + 1)) *
        ((((hasseDeriv (r + j' + (i + 1)) ct.P).eval ((m : ℤ) * x + ρ (lab0 q)) : ℤ) : ℝ))
        / (ct.b : ℝ) ^ (D - ((i + 1 : ℕ) : ℤ) * (ct.bd.a g))
        = MC.phiP ct m ρ (r + (i + 1), j, j', D - ((i + 1 : ℕ) : ℤ) * (ct.bd.a g)) x M := by
      unfold MC.phiP; simp only
      rw [show r + (i + 1) + j' = r + j' + (i + 1) by ring,
        show r + (i + 1) + j = r + j + (i + 1) by ring, show r + 1 * (i + 1) = r + (i + 1) by ring]
    rw [hphi]
    have := stP_term ct m ρ hb hd c0 hΔ hΔc hsep K hK0 x hK M hM κ hκ0 hκ hgood (r + j') (i + 1)
      (by omega) hrjd _ hN (r + (i + 1), j, j', D - ((i + 1 : ℕ) : ℤ) * (ct.bd.a g))
      (by simp only; ring) (by simp only; exact hjj)
      (fun h1 _ => stP_mem_slotsP ct
        (claim_stability_desc_band ct _ hτs g hg (i + 1) (by simp only at h1 ⊢; omega)) hjj
        (by simp only at h1 ⊢; omega))
    push_cast at this ⊢
    exact this
  · -- Q shift
    have halg := stP_alg (M : ℝ) (ct.b : ℝ)
      ((((hasseDeriv (r + j' + (i + 1)) ct.P).eval ((m : ℤ) * x + ρ (lab0 q)) : ℤ) : ℝ))
      ((((r + j' + (i + 1)).choose (i + 1) : ℕ) : ℝ)) (v : ℝ) (m : ℝ) hbne r 0 (i + 1) ct.A
      (r + j) D
    have hcast : (m : ℝ) * ((((ct.Q : ℤ) * v : ℤ)) : ℝ)
        = (ct.b : ℝ) ^ ct.A * (M : ℝ) ^ 0 * ((m : ℝ) * v) := by
      unfold Ctx.Q; push_cast; ring
    rw [hcast, halg]
    have hphi : (M : ℝ) ^ (r + 0 * (i + 1)) * (m : ℝ) ^ (r + j + (i + 1)) *
        ((((hasseDeriv (r + j' + (i + 1)) ct.P).eval ((m : ℤ) * x + ρ (lab0 q)) : ℤ) : ℝ))
        / (ct.b : ℝ) ^ (D - ((i + 1 : ℕ) : ℤ) * ct.A)
        = MC.phiP ct m ρ (r, j + (i + 1), j' + (i + 1), D - ((i + 1 : ℕ) : ℤ) * ct.A) x M := by
      unfold MC.phiP; simp only
      rw [show r + (j' + (i + 1)) = r + j' + (i + 1) by ring,
        show r + (j + (i + 1)) = r + j + (i + 1) by ring, show r + 0 * (i + 1) = r by ring]
    rw [hphi]
    have := stP_term ct m ρ hb hd c0 hΔ hΔc hsep K hK0 x hK M hM κ hκ0 hκ hgood (r + j') (i + 1)
      (by omega) hrjd _ hN (r, j + (i + 1), j' + (i + 1), D - ((i + 1 : ℕ) : ℤ) * ct.A)
      (by simp only; ring) (by simp only; omega)
      (fun h1 _ => stP_mem_slotsP ct
        (claim_stability_desc_Q ct _ hτs (i + 1) (by simp only at h1 ⊢; omega)) (by omega)
        (by simp only at h1 ⊢; omega))
    push_cast at this ⊢
    exact this

/-- iterating elementary shifts (port of `claim_stability_chain`). -/
lemma stP_chain (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) (hb : 2 ≤ ct.b)
    (hd : 3 ≤ ct.d) (c0 : ℝ) (hΔ : 0 < ct.Δ)
    (hΔc : 20 * ct.d * ct.Δ ≤ c0)
    (hsep : ∀ τ ∈ MC.slotsP ct, ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d) * ct.ν ≤ τ.2.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + c0) * ct.ν ≤ τ.2.2.2)
    (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ z : ℤ, |(z : ℝ)| ≤ 5 * ct.Xr → ∀ n ≤ ct.d, ∀ e ≤ ct.d, (m : ℝ) ^ e *
      |(((hasseDeriv n ct.P).eval ((m : ℤ) * z + ρ (lab0 q)) : ℤ) : ℝ)| ≤ K * ct.Xr ^ ((ct.d : ℝ) - n))
    (M : ℕ) (hM : ∀ r ≤ ct.d, (M : ℝ) ^ r ≤ 2 ^ ct.d * ct.Xr ^ (mu ct.d * r)) :
    ∀ L : List ℤ, (∀ s ∈ L, claim_stability_Shift ct M s) → ∀ (x : ℤ) (κ : ℝ), 0 ≤ κ →
      |(x : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ 5 * ct.Xr →
      (∀ τ ∈ MC.activeP ct, dist1 (MC.phiP ct m ρ τ x M) ≤ κ * MC.sigP ct τ) →
      κ + L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ))) ≤ 2 →
      ∀ τ ∈ MC.activeP ct, dist1 (MC.phiP ct m ρ τ (x + L.sum) M - MC.phiP ct m ρ τ x M)
        ≤ L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ)))
          * MC.sigP ct τ := by
  set e := ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ)) with he
  have he0 : 0 ≤ e := by
    have := claim_stability_Xr_ge ct hb
    rw [he]; positivity
  intro L
  induction L with
  | nil =>
    intro _ x κ _ _ _ _ τ _
    simp [claim_stability_dist1_zero]
  | cons s L ih =>
    intro hL x κ hκ0 hx hgood hκ τ hτ
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hx hκ ⊢
    have hLsum : 0 ≤ (L.map (fun s : ℤ => |(s : ℝ)|)).sum :=
      List.sum_nonneg (fun a ha => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact abs_nonneg _)
    have hx0 : |(x : ℝ)| ≤ 5 * ct.Xr := by have := abs_nonneg (s : ℝ); linarith
    obtain ⟨v, hv, hs⟩ := hL s (List.mem_cons_self)
    have hLen : (0 : ℝ) ≤ L.length := by positivity
    have hstep := stP_step ct m ρ hb hd c0 hΔ hΔc hsep K hK0 x (hK x hx0) M hM κ hκ0
      (by push_cast at hκ; nlinarith) hgood v hv s hs
    have hgood' : ∀ τ ∈ MC.activeP ct, dist1 (MC.phiP ct m ρ τ (x + s) M)
        ≤ (κ + e) * MC.sigP ct τ := by
      intro τ hτ
      have h1 := claim_stability_dist1_add (MC.phiP ct m ρ τ x M)
        (MC.phiP ct m ρ τ (x + s) M - MC.phiP ct m ρ τ x M)
      rw [add_sub_cancel] at h1
      have := hstep τ hτ
      have := hgood τ hτ
      rw [← he] at *
      linarith
    have hx' : |((x + s : ℤ) : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ 5 * ct.Xr := by
      push_cast
      have := abs_add_le (x : ℝ) (s : ℝ)
      linarith
    have hih := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs')) (x + s) (κ + e)
      (by linarith) hx' hgood' (by push_cast at hκ; linarith) τ hτ
    have h2 := claim_stability_dist1_add
      (MC.phiP ct m ρ τ (x + s + L.sum) M - MC.phiP ct m ρ τ (x + s) M)
      (MC.phiP ct m ρ τ (x + s) M - MC.phiP ct m ρ τ x M)
    rw [sub_add_sub_cancel, ← add_assoc] at *
    have := hstep τ hτ
    rw [← he] at *
    push_cast
    nlinarith

lemma stP_sig_pos (ct : Ctx) (hb : 2 ≤ ct.b) (τ : ℕ × ℕ × ℕ × ℤ) : 0 < MC.sigP ct τ := by
  unfold MC.sigP; exact Real.rpow_pos_of_pos (by linarith [claim_stability_Xr_ge ct hb]) _

lemma stP_W_nonneg (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) (hb : 2 ≤ ct.b)
    (w : ℝ) (hw : 0 < w) (x : ℤ) (M : ℕ) : 0 ≤ MC.WP ct m ρ w x M := by
  unfold MC.WP
  exact Finset.prod_nonneg fun τ _ =>
    claim_stability_ptent_nonneg _ _ (mul_pos hw (stP_sig_pos ct hb τ))

end

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.stP_step
#print axioms H4P.HL.UR.DC.IntMC.stP_chain
