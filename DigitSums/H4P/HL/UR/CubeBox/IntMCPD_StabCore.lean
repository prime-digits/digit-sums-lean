import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Marg
import DigitSums.H4P.HL.UR.CubeBox.IntMCStabCore

/-!
# App. G, pairs (`d ≥ 3`): INT §5 stability for the `S⁺` pair weight, the per-label chain

Merge of the public `claimP_stability_term/_step/_chain` (threshold shifted by `ee = d t`) with
the `S⁺` 4-tuple bookkeeping of `stP_term/stP_step` (G3-CORNERS §18, row "§5 stability"):
slots `(r, j, j', D) ∈ MC.slotsP ct`, slot function `ct.phi (r, j', D)` of a label context `ct`
(polynomial `Q_k(x + ρ₀)`), width `MC.sigP ct τ = X^{-10(r+j')Δ}`, active iff
`0 < D < (d − r − j' + rμ + ee)ν`.

* band shift `(r, j, j', D) ↦ (r + i, j, j', D − i a_g)`, `Q`-shift `↦ (r, j + i, j' + i, D − iA)`;
* `stPP_term`, `stPP_step`, `stPP_chain` (PROVED, standard axioms).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

/-- one Taylor term `N φ⁺_{τ'}` with the shifted threshold: integral, negligible, or controlled by
the active slot `τ'` (merge of `claimP_stability_term` and `stP_term`). -/
lemma stPP_term (ct : Ctx) (act : Finset (ℕ × ℕ × ℕ × ℤ)) (ee : ℝ) (hb : 2 ≤ ct.b)
    (hd : 3 ≤ ct.d) (c0 : ℝ) (hΔ : 0 < ct.Δ)
    (hΔc : 20 * ct.d * ct.Δ ≤ c0)
    (hact : ∀ τ, τ ∈ act ↔ τ ∈ MC.slotsP ct ∧ 0 < τ.2.2.2 ∧
      (τ.2.2.2 : ℝ) < ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + ee) * ct.ν)
    (hsep : ∀ τ ∈ MC.slotsP ct, ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + ee) * ct.ν ≤ τ.2.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + ee + c0) * ct.ν ≤ τ.2.2.2)
    (K : ℝ) (hK0 : 0 ≤ K) (x : ℤ)
    (hK : ∀ n ≤ ct.d, |(((hasseDeriv n ct.P).eval x : ℤ) : ℝ)| ≤ K * ct.Xr ^ ((ct.d : ℝ) - n + ee))
    (M : ℕ) (hM : ∀ r ≤ ct.d, (M : ℝ) ^ r ≤ 2 ^ ct.d * ct.Xr ^ (mu ct.d * r))
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 2)
    (hgood : ∀ τ ∈ act, dist1 (ct.phi (τ.1, τ.2.2.1, τ.2.2.2) x M) ≤ κ * MC.sigP ct τ)
    (n i : ℕ) (hi : 1 ≤ i) (hn : n ≤ ct.d) (N : ℤ)
    (hN : |(N : ℝ)| ≤ 2 ^ (2 * ct.d) * ct.Xr ^ (i * ct.Δ / 10))
    (τ' : ℕ × ℕ × ℕ × ℤ) (hn' : τ'.1 + τ'.2.2.1 = n + i)
    (hslot : τ'.1 + τ'.2.2.1 ≤ ct.d → 0 < τ'.2.2.2 → τ' ∈ MC.slotsP ct) :
    dist1 (N * ct.phi (τ'.1, τ'.2.2.1, τ'.2.2.2) x M)
      ≤ 2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K) * ct.Xr ^ (-(9 * ct.Δ))
        * ct.Xr ^ (-(10 * (n : ℝ) * ct.Δ)) := by
  set X := ct.Xr with hXdef
  have hX1 : 1 ≤ X := claim_stability_Xr_ge ct hb
  have hX0 : 0 < X := by linarith
  have hRHS : 0 ≤ 2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K) * X ^ (-(9 * ct.Δ)) *
      X ^ (-(10 * (n : ℝ) * ct.Δ)) := by
    positivity
  have hN0 : 0 ≤ |(N : ℝ)| := abs_nonneg _
  obtain ⟨r', j0, j', D'⟩ := τ'
  simp only at hn' hslot ⊢
  by_cases hdeg : ct.d < n + i
  · have : hasseDeriv (r' + j') ct.P = 0 := hasseDeriv_eq_zero_of_lt_natDegree _ _ (by
      rw [hn']; exact hdeg)
    have hphi : ct.phi (r', j', D') x M = 0 := by unfold Ctx.phi; simp [this]
    rw [hphi, mul_zero, claim_stability_dist1_zero]; exact hRHS
  push_neg at hdeg
  by_cases hD : D' ≤ 0
  · obtain ⟨z, hz⟩ := claim_stability_phi_int ct hb (r', j', D') x M hD
    rw [hz, ← Int.cast_mul, claim_stability_dist1_int]; exact hRHS
  push_neg at hD
  have hτs := hslot (by omega) hD
  have hrd : r' ≤ ct.d := by omega
  have hXi : X ^ (i * ct.Δ / 10) ≤ X ^ (ct.d * ct.Δ / 10) := by
    apply Real.rpow_le_rpow_of_exponent_le hX1
    have : (i : ℝ) ≤ ct.d := by exact_mod_cast (by omega : i ≤ ct.d)
    nlinarith
  by_cases hact' : (D' : ℝ) < ((ct.d : ℝ) - r' - j' + r' * mu ct.d + ee) * ct.ν
  · have hmem : (r', j0, j', D') ∈ act := (hact _).mpr ⟨hτs, hD, hact'⟩
    have h1 := hgood _ hmem
    have hsig : MC.sigP ct (r', j0, j', D') = X ^ (-(10 * ((n : ℝ) + i) * ct.Δ)) := by
      unfold MC.sigP; simp only
      have : (r' : ℝ) + j' = n + i := by exact_mod_cast hn'
      rw [this]
    rw [hsig] at h1
    simp only at h1
    calc dist1 (N * ct.phi (r', j', D') x M) ≤ |(N : ℝ)| * dist1 (ct.phi (r', j', D') x M) :=
          claim_stability_dist1_zmul _ _
      _ ≤ (2 ^ (2 * ct.d) * X ^ (i * ct.Δ / 10)) * (2 * X ^ (-(10 * ((n : ℝ) + i) * ct.Δ))) := by
          apply mul_le_mul hN (h1.trans _) (dist1_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hκ (by positivity)
      _ = 2 ^ (2 * ct.d) * 2 * X ^ (i * ct.Δ / 10 + -(10 * ((n : ℝ) + i) * ct.Δ)) := by
          rw [Real.rpow_add hX0]; ring
      _ ≤ 2 ^ (2 * ct.d) * 2 * X ^ (-(9 * ct.Δ) + -(10 * (n : ℝ) * ct.Δ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le hX1
          have : (1 : ℝ) ≤ i := by exact_mod_cast hi
          nlinarith
      _ ≤ 2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K) * X ^ (-(9 * ct.Δ)) *
            X ^ (-(10 * (n : ℝ) * ct.Δ)) := by
          rw [Real.rpow_add hX0, ← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : 0 ≤ (2 : ℝ) ^ ct.d * K := by positivity
          linarith
  · push_neg at hact'
    have hbig := hsep _ hτs hact'
    simp only at hbig
    have hbD := claim_stability_bpow ct hb _ _ hbig
    rw [← hXdef] at hbD
    have hEpos : 0 < X ^ ((ct.d : ℝ) - r' - j' + r' * mu ct.d + ee + c0) :=
      Real.rpow_pos_of_pos hX0 _
    have hphi : |ct.phi (r', j', D') x M| ≤ 2 ^ ct.d * K * X ^ (-c0) := by
      unfold Ctx.phi; simp only
      rw [abs_div, abs_mul, abs_pow, Nat.abs_cast]
      have hbpos : (0 : ℝ) < (ct.b : ℝ) ^ D' := lt_of_lt_of_le hEpos hbD
      rw [abs_of_pos hbpos, div_le_iff₀ hbpos]
      have hP := hK (r' + j') (by omega)
      have hMr := hM r' hrd
      calc (M : ℝ) ^ r' * |(((hasseDeriv (r' + j') ct.P).eval x : ℤ) : ℝ)|
          ≤ (2 ^ ct.d * X ^ (mu ct.d * r')) * (K * X ^ ((ct.d : ℝ) - ↑(r' + j') + ee)) :=
            mul_le_mul hMr hP (abs_nonneg _) (by positivity)
        _ = 2 ^ ct.d * K * X ^ (-c0) * X ^ ((ct.d : ℝ) - r' - j' + r' * mu ct.d + ee + c0) := by
            rw [mul_assoc (2 ^ ct.d * K), ← Real.rpow_add hX0]
            have : mu ct.d * r' + ((ct.d : ℝ) - ↑(r' + j') + ee)
                = -c0 + ((ct.d : ℝ) - r' - j' + r' * mu ct.d + ee + c0) := by
              push_cast; ring
            rw [mul_mul_mul_comm, ← Real.rpow_add hX0, this, Real.rpow_add hX0]
        _ ≤ 2 ^ ct.d * K * X ^ (-c0) * (ct.b : ℝ) ^ D' :=
            mul_le_mul_of_nonneg_left hbD (by positivity)
    have hc0 : X ^ (ct.d * ct.Δ / 10) * X ^ (-c0)
        ≤ X ^ (-(9 * ct.Δ)) * X ^ (-(10 * (n : ℝ) * ct.Δ)) := by
      rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      have : (n : ℝ) ≤ ct.d := by exact_mod_cast hn
      have : (3 : ℝ) ≤ ct.d := by exact_mod_cast hd
      nlinarith
    calc dist1 (N * ct.phi (r', j', D') x M) ≤ |(N : ℝ) * ct.phi (r', j', D') x M| :=
          claim_stability_dist1_le_abs _
      _ = |(N : ℝ)| * |ct.phi (r', j', D') x M| := abs_mul _ _
      _ ≤ (2 ^ (2 * ct.d) * X ^ (ct.d * ct.Δ / 10)) * (2 ^ ct.d * K * X ^ (-c0)) :=
          mul_le_mul (hN.trans (mul_le_mul_of_nonneg_left hXi (by positivity))) hphi (abs_nonneg _)
            (by positivity)
      _ = 2 ^ (2 * ct.d) * (2 ^ ct.d * K) * (X ^ (ct.d * ct.Δ / 10) * X ^ (-c0)) := by ring
      _ ≤ 2 ^ (2 * ct.d) * (2 ^ ct.d * K) * (X ^ (-(9 * ct.Δ)) * X ^ (-(10 * (n : ℝ) * ct.Δ))) :=
          mul_le_mul_of_nonneg_left hc0 (by positivity)
      _ ≤ 2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K) * X ^ (-(9 * ct.Δ)) *
            X ^ (-(10 * (n : ℝ) * ct.Δ)) := by
          rw [mul_assoc (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K))]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith

/-- one elementary shift moves each active `φ⁺` by `O(X^{-9Δ}) σ⁺` modulo one (merge of
`claimP_stability_step` and `stP_step`). -/
lemma stPP_step (ct : Ctx) (act : Finset (ℕ × ℕ × ℕ × ℤ)) (ee : ℝ) (hb : 2 ≤ ct.b)
    (hd : 3 ≤ ct.d) (c0 : ℝ) (hΔ : 0 < ct.Δ)
    (hΔc : 20 * ct.d * ct.Δ ≤ c0)
    (hact : ∀ τ, τ ∈ act ↔ τ ∈ MC.slotsP ct ∧ 0 < τ.2.2.2 ∧
      (τ.2.2.2 : ℝ) < ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + ee) * ct.ν)
    (hsep : ∀ τ ∈ MC.slotsP ct, ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + ee) * ct.ν ≤ τ.2.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + ee + c0) * ct.ν ≤ τ.2.2.2)
    (K : ℝ) (hK0 : 0 ≤ K) (x : ℤ)
    (hK : ∀ n ≤ ct.d, |(((hasseDeriv n ct.P).eval x : ℤ) : ℝ)| ≤ K * ct.Xr ^ ((ct.d : ℝ) - n + ee))
    (M : ℕ) (hM : ∀ r ≤ ct.d, (M : ℝ) ^ r ≤ 2 ^ ct.d * ct.Xr ^ (mu ct.d * r))
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 2)
    (hgood : ∀ τ ∈ act, dist1 (ct.phi (τ.1, τ.2.2.1, τ.2.2.2) x M) ≤ κ * MC.sigP ct τ)
    (v : ℤ) (hv : |(v : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10)) (s : ℤ)
    (hs : (∃ g < ct.H, s = (ct.b : ℤ) ^ (ct.bd.a g) * M * v) ∨ s = (ct.Q : ℤ) * v) :
    ∀ τ ∈ act, dist1 (ct.phi (τ.1, τ.2.2.1, τ.2.2.2) (x + s) M - ct.phi (τ.1, τ.2.2.1, τ.2.2.2) x M)
      ≤ ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ)) * MC.sigP ct τ := by
  intro τ hτ
  set X := ct.Xr with hXdef
  have hX1 : 1 ≤ X := claim_stability_Xr_ge ct hb
  have hX0 : 0 < X := by linarith
  have hbne : (ct.b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨r, j, j', D⟩ := τ
  have hτP : (r, j, j', D) ∈ MC.slotsP ct := ((hact _).mp hτ).1
  obtain ⟨hτs, hjj, hrjd⟩ := MC.mem_slotsP ct hτP
  simp only at hτs hjj hrjd ⊢
  have hdd : ct.d = ct.P.natDegree := rfl
  set Cst := 2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K) with hCst
  have hdiff : ct.phi (r, j', D) (x + s) M - ct.phi (r, j', D) x M
      = ∑ i ∈ range ct.P.natDegree, (M : ℝ) ^ r * ((((r + j' + (i + 1)).choose (i + 1) : ℕ) : ℝ)
          * (((hasseDeriv (r + j' + (i + 1)) ct.P).eval x : ℤ) : ℝ) * (s : ℝ) ^ (i + 1))
            / (ct.b : ℝ) ^ D := by
    unfold Ctx.phi; simp only
    rw [claim_stability_taylor]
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
  · have halg := claim_stability_alg (M : ℝ) (ct.b : ℝ)
      ((((hasseDeriv (r + j' + (i + 1)) ct.P).eval x : ℤ) : ℝ))
      ((((r + j' + (i + 1)).choose (i + 1) : ℕ) : ℝ)) (v : ℝ) hbne r 1 (i + 1) (ct.bd.a g) D
    have hcast : (((ct.b : ℤ) ^ (ct.bd.a g) * (M : ℤ) * v : ℤ) : ℝ)
        = (ct.b : ℝ) ^ (ct.bd.a g) * (M : ℝ) ^ 1 * v := by
      push_cast; ring
    rw [hcast, halg]
    have hphi : (M : ℝ) ^ (r + 1 * (i + 1)) * ((((hasseDeriv (r + j' + (i + 1)) ct.P).eval x : ℤ) : ℝ))
        / (ct.b : ℝ) ^ (D - ((i + 1 : ℕ) : ℤ) * (ct.bd.a g))
        = ct.phi (r + (i + 1), j', D - ((i + 1 : ℕ) : ℤ) * (ct.bd.a g)) x M := by
      unfold Ctx.phi; simp only
      rw [show r + (i + 1) + j' = r + j' + (i + 1) by ring, show r + 1 * (i + 1) = r + (i + 1) by ring]
    rw [hphi]
    have := stPP_term ct act ee hb hd c0 hΔ hΔc hact hsep K hK0 x hK M hM κ hκ0 hκ hgood
      (r + j') (i + 1) (by omega) hrjd _ hN (r + (i + 1), j, j', D - ((i + 1 : ℕ) : ℤ) * (ct.bd.a g))
      (by simp only; ring)
      (fun h1 _ => stP_mem_slotsP ct
        (claim_stability_desc_band ct _ hτs g hg (i + 1) (by simp only at h1 ⊢; omega)) hjj
        (by simp only at h1 ⊢; omega))
    simp only at this
    push_cast at this ⊢
    exact this
  · have halg := claim_stability_alg (M : ℝ) (ct.b : ℝ)
      ((((hasseDeriv (r + j' + (i + 1)) ct.P).eval x : ℤ) : ℝ))
      ((((r + j' + (i + 1)).choose (i + 1) : ℕ) : ℝ)) (v : ℝ) hbne r 0 (i + 1) ct.A D
    have hcast : (((ct.Q : ℤ) * v : ℤ) : ℝ) = (ct.b : ℝ) ^ ct.A * (M : ℝ) ^ 0 * v := by
      unfold Ctx.Q; push_cast; ring
    rw [hcast, halg]
    have hphi : (M : ℝ) ^ (r + 0 * (i + 1)) * ((((hasseDeriv (r + j' + (i + 1)) ct.P).eval x : ℤ) : ℝ))
        / (ct.b : ℝ) ^ (D - ((i + 1 : ℕ) : ℤ) * ct.A)
        = ct.phi (r, j' + (i + 1), D - ((i + 1 : ℕ) : ℤ) * ct.A) x M := by
      unfold Ctx.phi; simp only
      rw [show r + (j' + (i + 1)) = r + j' + (i + 1) by ring, show r + 0 * (i + 1) = r by ring]
    rw [hphi]
    have := stPP_term ct act ee hb hd c0 hΔ hΔc hact hsep K hK0 x hK M hM κ hκ0 hκ hgood
      (r + j') (i + 1) (by omega) hrjd _ hN (r, j + (i + 1), j' + (i + 1), D - ((i + 1 : ℕ) : ℤ) * ct.A)
      (by simp only; ring)
      (fun h1 _ => stP_mem_slotsP ct
        (claim_stability_desc_Q ct _ hτs (i + 1) (by simp only at h1 ⊢; omega)) (by omega)
        (by simp only at h1 ⊢; omega))
    simp only at this
    push_cast at this ⊢
    exact this

/-- iterating elementary shifts (merge of `claimP_stability_chain` and `stP_chain`). -/
lemma stPP_chain (ct : Ctx) (act : Finset (ℕ × ℕ × ℕ × ℤ)) (ee : ℝ) (hb : 2 ≤ ct.b)
    (hd : 3 ≤ ct.d) (c0 : ℝ) (hΔ : 0 < ct.Δ)
    (hΔc : 20 * ct.d * ct.Δ ≤ c0)
    (hact : ∀ τ, τ ∈ act ↔ τ ∈ MC.slotsP ct ∧ 0 < τ.2.2.2 ∧
      (τ.2.2.2 : ℝ) < ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + ee) * ct.ν)
    (hsep : ∀ τ ∈ MC.slotsP ct, ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + ee) * ct.ν ≤ τ.2.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + ee + c0) * ct.ν ≤ τ.2.2.2)
    (K : ℝ) (hK0 : 0 ≤ K) (R : ℝ)
    (hK : ∀ z : ℤ, |(z : ℝ)| ≤ R → ∀ n ≤ ct.d,
      |(((hasseDeriv n ct.P).eval z : ℤ) : ℝ)| ≤ K * ct.Xr ^ ((ct.d : ℝ) - n + ee))
    (M : ℕ) (hM : ∀ r ≤ ct.d, (M : ℝ) ^ r ≤ 2 ^ ct.d * ct.Xr ^ (mu ct.d * r)) :
    ∀ L : List ℤ, (∀ s ∈ L, claim_stability_Shift ct M s) → ∀ (x : ℤ) (κ : ℝ), 0 ≤ κ →
      |(x : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ R →
      (∀ τ ∈ act, dist1 (ct.phi (τ.1, τ.2.2.1, τ.2.2.2) x M) ≤ κ * MC.sigP ct τ) →
      κ + L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ))) ≤ 2 →
      ∀ τ ∈ act, dist1 (ct.phi (τ.1, τ.2.2.1, τ.2.2.2) (x + L.sum) M
          - ct.phi (τ.1, τ.2.2.1, τ.2.2.2) x M)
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
    have hx0 : |(x : ℝ)| ≤ R := by have := abs_nonneg (s : ℝ); linarith
    obtain ⟨v, hv, hs⟩ := hL s (List.mem_cons_self)
    have hLen : (0 : ℝ) ≤ L.length := by positivity
    have hstep := stPP_step ct act ee hb hd c0 hΔ hΔc hact hsep K hK0 x (hK x hx0) M hM κ
      hκ0 (by push_cast at hκ; nlinarith) hgood v hv s hs
    have hgood' : ∀ τ ∈ act, dist1 (ct.phi (τ.1, τ.2.2.1, τ.2.2.2) (x + s) M)
        ≤ (κ + e) * MC.sigP ct τ := by
      intro τ hτ
      have h1 := claim_stability_dist1_add (ct.phi (τ.1, τ.2.2.1, τ.2.2.2) x M)
        (ct.phi (τ.1, τ.2.2.1, τ.2.2.2) (x + s) M - ct.phi (τ.1, τ.2.2.1, τ.2.2.2) x M)
      rw [add_sub_cancel] at h1
      have := hstep τ hτ
      have := hgood τ hτ
      rw [← he] at *
      linarith
    have hx' : |((x + s : ℤ) : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ R := by
      push_cast
      have := abs_add_le (x : ℝ) (s : ℝ)
      linarith
    have hih := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs')) (x + s) (κ + e) (by linarith) hx'
      hgood' (by push_cast at hκ; linarith) τ hτ
    have h2 := claim_stability_dist1_add
      (ct.phi (τ.1, τ.2.2.1, τ.2.2.2) (x + s + L.sum) M - ct.phi (τ.1, τ.2.2.1, τ.2.2.2) (x + s) M)
      (ct.phi (τ.1, τ.2.2.1, τ.2.2.2) (x + s) M - ct.phi (τ.1, τ.2.2.1, τ.2.2.2) x M)
    rw [sub_add_sub_cancel, ← add_assoc] at *
    have := hstep τ hτ
    rw [← he] at *
    push_cast
    nlinarith

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.stPP_term
#print axioms H4P.HL.UR.DC.IntMCPD.stPP_step
#print axioms H4P.HL.UR.DC.IntMCPD.stPP_chain
