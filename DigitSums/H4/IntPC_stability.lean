import Mathlib
import DigitSums.H4.IntPairSkeleton

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntP

open H4.Int

noncomputable section

/-! ## label contexts -/

lemma claimP_stability_Pk_deg (P : ℤ[X]) (k : ℕ) (hk : k ≠ 0) :
    (Pk P k).natDegree = P.natDegree := by
  unfold Pk
  rw [natDegree_comp, natDegree_C_mul_X _ (by exact_mod_cast hk), mul_one]

lemma claimP_stability_congr (c1 c2 : Ctx) (hb : c1.b = c2.b) (hpr : c1.pr = c2.pr)
    (hν : c1.ν = c2.ν) (hbd : c1.bd = c2.bd) (hd : c1.d = c2.d) :
    c1.slots = c2.slots ∧ c1.sig = c2.sig ∧ c1.Mset = c2.Mset ∧ c1.Δ = c2.Δ := by
  obtain ⟨b1, P1, pr1, ν1, bd1⟩ := c1
  obtain ⟨b2, P2, pr2, ν2, bd2⟩ := c2
  simp only at hb hpr hν hbd
  subst hb hpr hν hbd
  unfold Ctx.d at hd
  simp only at hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Ctx.slots, Ctx.d, Ctx.H, Ctx.A, hd]
  · funext τ; simp only [Ctx.sig, Ctx.Δ, Ctx.d, Ctx.Xr, hd]
  · simp only [Ctx.Mset, Ctx.d, Ctx.Xr, hd]
  · simp only [Ctx.Δ, Ctx.d, hd]

lemma claimP_stability_lab (pc : PCtx) (k : ℕ) (hk : k ≠ 0) :
    (pc.lab k).d = pc.base.d ∧ (pc.lab k).slots = pc.base.slots ∧ (pc.lab k).sig = pc.base.sig ∧
      (pc.lab k).Mset = pc.base.Mset ∧ (pc.lab k).Δ = pc.base.Δ := by
  have hd : (pc.lab k).d = pc.base.d := claimP_stability_Pk_deg pc.P k hk
  exact ⟨hd, claimP_stability_congr (pc.lab k) pc.base rfl rfl rfl rfl hd⟩

/-! ## the term estimate with the threshold shifted by `ee` -/

lemma claimP_stability_term (ct : Ctx) (act : Finset (ℕ × ℕ × ℤ)) (ee : ℝ) (hb : 2 ≤ ct.b)
    (hd : 3 ≤ ct.d) (c0 : ℝ) (hΔ : 0 < ct.Δ)
    (hΔc : 20 * ct.d * ct.Δ ≤ c0)
    (hact : ∀ τ, τ ∈ act ↔ τ ∈ ct.slots ∧ 0 < τ.2.2 ∧
      (τ.2.2 : ℝ) < ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + ee) * ct.ν)
    (hsep : ∀ τ ∈ ct.slots, ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + ee) * ct.ν ≤ τ.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + ee + c0) * ct.ν ≤ τ.2.2)
    (K : ℝ) (hK0 : 0 ≤ K) (x : ℤ)
    (hK : ∀ n ≤ ct.d, |(((hasseDeriv n ct.P).eval x : ℤ) : ℝ)| ≤ K * ct.Xr ^ ((ct.d : ℝ) - n + ee))
    (M : ℕ) (hM : ∀ r ≤ ct.d, (M : ℝ) ^ r ≤ 2 ^ ct.d * ct.Xr ^ (mu ct.d * r))
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 2)
    (hgood : ∀ τ ∈ act, dist1 (ct.phi τ x M) ≤ κ * ct.sig τ)
    (n i : ℕ) (hi : 1 ≤ i) (hn : n ≤ ct.d) (N : ℤ)
    (hN : |(N : ℝ)| ≤ 2 ^ (2 * ct.d) * ct.Xr ^ (i * ct.Δ / 10))
    (τ' : ℕ × ℕ × ℤ) (hn' : τ'.1 + τ'.2.1 = n + i)
    (hslot : τ'.1 + τ'.2.1 ≤ ct.d → 0 < τ'.2.2 → τ' ∈ ct.slots) :
    dist1 (N * ct.phi τ' x M) ≤ 2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K) * ct.Xr ^ (-(9 * ct.Δ))
      * ct.Xr ^ (-(10 * (n : ℝ) * ct.Δ)) := by
  set X := ct.Xr with hXdef
  have hX1 : 1 ≤ X := claim_stability_Xr_ge ct hb
  have hX0 : 0 < X := by linarith
  have hRHS : 0 ≤ 2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K) * X ^ (-(9 * ct.Δ)) * X ^ (-(10 * (n : ℝ) * ct.Δ)) := by
    positivity
  have hN0 : 0 ≤ |(N : ℝ)| := abs_nonneg _
  obtain ⟨r', j', D'⟩ := τ'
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
  · have hmem : (r', j', D') ∈ act := (hact _).mpr ⟨hτs, hD, hact'⟩
    have h1 := hgood _ hmem
    have hsig : ct.sig (r', j', D') = X ^ (-(10 * ((n : ℝ) + i) * ct.Δ)) := by
      unfold Ctx.sig; simp only
      have : (r' : ℝ) + j' = n + i := by exact_mod_cast hn'
      rw [this]
    rw [hsig] at h1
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
      _ ≤ 2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K) * X ^ (-(9 * ct.Δ)) * X ^ (-(10 * (n : ℝ) * ct.Δ)) := by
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
    have hEpos : 0 < X ^ ((ct.d : ℝ) - r' - j' + r' * mu ct.d + ee + c0) := Real.rpow_pos_of_pos hX0 _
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
    have hc0 : X ^ (ct.d * ct.Δ / 10) * X ^ (-c0) ≤ X ^ (-(9 * ct.Δ)) * X ^ (-(10 * (n : ℝ) * ct.Δ)) := by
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
      _ ≤ 2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K) * X ^ (-(9 * ct.Δ)) * X ^ (-(10 * (n : ℝ) * ct.Δ)) := by
          rw [mul_assoc (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K))]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith

lemma claimP_stability_step (ct : Ctx) (act : Finset (ℕ × ℕ × ℤ)) (ee : ℝ) (hb : 2 ≤ ct.b)
    (hd : 3 ≤ ct.d) (c0 : ℝ) (hΔ : 0 < ct.Δ)
    (hΔc : 20 * ct.d * ct.Δ ≤ c0)
    (hact : ∀ τ, τ ∈ act ↔ τ ∈ ct.slots ∧ 0 < τ.2.2 ∧
      (τ.2.2 : ℝ) < ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + ee) * ct.ν)
    (hsep : ∀ τ ∈ ct.slots, ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + ee) * ct.ν ≤ τ.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + ee + c0) * ct.ν ≤ τ.2.2)
    (K : ℝ) (hK0 : 0 ≤ K) (x : ℤ)
    (hK : ∀ n ≤ ct.d, |(((hasseDeriv n ct.P).eval x : ℤ) : ℝ)| ≤ K * ct.Xr ^ ((ct.d : ℝ) - n + ee))
    (M : ℕ) (hM : ∀ r ≤ ct.d, (M : ℝ) ^ r ≤ 2 ^ ct.d * ct.Xr ^ (mu ct.d * r))
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 2)
    (hgood : ∀ τ ∈ act, dist1 (ct.phi τ x M) ≤ κ * ct.sig τ)
    (v : ℤ) (hv : |(v : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10)) (s : ℤ)
    (hs : (∃ g < ct.H, s = (ct.b : ℤ) ^ (ct.bd.a g) * M * v) ∨ s = (ct.Q : ℤ) * v) :
    ∀ τ ∈ act, dist1 (ct.phi τ (x + s) M - ct.phi τ x M)
      ≤ ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ)) * ct.sig τ := by
  intro τ hτ
  set X := ct.Xr with hXdef
  have hX1 : 1 ≤ X := claim_stability_Xr_ge ct hb
  have hX0 : 0 < X := by linarith
  have hbne : (ct.b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨r, j, D⟩ := τ
  have hτs : (r, j, D) ∈ ct.slots := ((hact _).mp hτ).1
  obtain ⟨_, hrjd, _⟩ := (claim_stability_mem_slots ct _).mp hτs
  simp only at hrjd
  have hdd : ct.d = ct.P.natDegree := rfl
  set Cst := 2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K) with hCst
  have hdiff : ct.phi (r, j, D) (x + s) M - ct.phi (r, j, D) x M
      = ∑ i ∈ range ct.P.natDegree, (M : ℝ) ^ r * ((((r + j + (i + 1)).choose (i + 1) : ℕ) : ℝ)
          * (((hasseDeriv (r + j + (i + 1)) ct.P).eval x : ℤ) : ℝ) * (s : ℝ) ^ (i + 1)) / (ct.b : ℝ) ^ D := by
    unfold Ctx.phi; simp only
    rw [claim_stability_taylor]
    push_cast
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, add_zero, pow_zero, mul_one, Nat.cast_one, one_mul]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    ring
  rw [hdiff]
  refine (claim_stability_dist1_sum _ _).trans ?_
  have hsig : ct.sig (r, j, D) = X ^ (-(10 * (((r + j : ℕ)) : ℝ) * ct.Δ)) := by
    unfold Ctx.sig; push_cast; rfl
  rw [hsig]
  have hcard : (ct.d : ℝ) * Cst * X ^ (-(9 * ct.Δ)) * X ^ (-(10 * (((r + j : ℕ)) : ℝ) * ct.Δ))
      = ∑ i ∈ range ct.P.natDegree, Cst * X ^ (-(9 * ct.Δ)) * X ^ (-(10 * (((r + j : ℕ)) : ℝ) * ct.Δ)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hdd]; ring
  rw [hcard]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i + 1 ≤ ct.d := by rw [hdd]; exact Finset.mem_range.mp hi
  have hvpow : |(v : ℝ)| ^ (i + 1) ≤ X ^ (((i + 1 : ℕ) : ℝ) * ct.Δ / 10) := by
    calc |(v : ℝ)| ^ (i + 1) ≤ (X ^ (ct.Δ / 10)) ^ (i + 1) := pow_le_pow_left₀ (abs_nonneg _) hv _
      _ = X ^ (((i + 1 : ℕ) : ℝ) * ct.Δ / 10) := by
        rw [← Real.rpow_mul_natCast hX0.le]; ring_nf
  have hN : |(((((r + j + (i + 1)).choose (i + 1) : ℕ) : ℤ) * v ^ (i + 1) : ℤ) : ℝ)|
      ≤ 2 ^ (2 * ct.d) * X ^ (((i + 1 : ℕ) : ℝ) * ct.Δ / 10) := by
    have hc := claim_stability_choose_le (r + j) (i + 1) ct.d hrjd hi'
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul, abs_pow, Nat.abs_cast]
    have h0 : (0 : ℝ) ≤ |(v : ℝ)| ^ (i + 1) := by positivity
    have h2 : (0 : ℝ) ≤ 2 ^ (2 * ct.d) := by positivity
    exact mul_le_mul hc hvpow h0 h2
  rcases hs with ⟨g, hg, rfl⟩ | rfl
  · have halg := claim_stability_alg (M : ℝ) (ct.b : ℝ)
      ((((hasseDeriv (r + j + (i + 1)) ct.P).eval x : ℤ) : ℝ))
      ((((r + j + (i + 1)).choose (i + 1) : ℕ) : ℝ)) (v : ℝ) hbne r 1 (i + 1) (ct.bd.a g) D
    have hcast : (((ct.b : ℤ) ^ (ct.bd.a g) * (M : ℤ) * v : ℤ) : ℝ) = (ct.b : ℝ) ^ (ct.bd.a g) * (M : ℝ) ^ 1 * v := by
      push_cast; ring
    rw [hcast, halg]
    have hphi : (M : ℝ) ^ (r + 1 * (i + 1)) * ((((hasseDeriv (r + j + (i + 1)) ct.P).eval x : ℤ) : ℝ))
        / (ct.b : ℝ) ^ (D - ((i + 1 : ℕ) : ℤ) * (ct.bd.a g))
        = ct.phi (r + (i + 1), j, D - ((i + 1 : ℕ) : ℤ) * (ct.bd.a g)) x M := by
      unfold Ctx.phi; simp only
      rw [show r + (i + 1) + j = r + j + (i + 1) by ring, show r + 1 * (i + 1) = r + (i + 1) by ring]
    rw [hphi]
    have := claimP_stability_term ct act ee hb hd c0 hΔ hΔc hact hsep K hK0 x hK M hM κ hκ0 hκ hgood
      (r + j) (i + 1) (by omega) hrjd _ hN (r + (i + 1), j, D - ((i + 1 : ℕ) : ℤ) * (ct.bd.a g))
      (by simp only; ring)
      (fun h1 _ => claim_stability_desc_band ct _ hτs g hg (i + 1) (by simp only at h1 ⊢; omega))
    push_cast at this ⊢
    exact this
  · have halg := claim_stability_alg (M : ℝ) (ct.b : ℝ)
      ((((hasseDeriv (r + j + (i + 1)) ct.P).eval x : ℤ) : ℝ))
      ((((r + j + (i + 1)).choose (i + 1) : ℕ) : ℝ)) (v : ℝ) hbne r 0 (i + 1) ct.A D
    have hcast : (((ct.Q : ℤ) * v : ℤ) : ℝ) = (ct.b : ℝ) ^ ct.A * (M : ℝ) ^ 0 * v := by
      unfold Ctx.Q; push_cast; ring
    rw [hcast, halg]
    have hphi : (M : ℝ) ^ (r + 0 * (i + 1)) * ((((hasseDeriv (r + j + (i + 1)) ct.P).eval x : ℤ) : ℝ))
        / (ct.b : ℝ) ^ (D - ((i + 1 : ℕ) : ℤ) * ct.A)
        = ct.phi (r, j + (i + 1), D - ((i + 1 : ℕ) : ℤ) * ct.A) x M := by
      unfold Ctx.phi; simp only
      rw [show r + (j + (i + 1)) = r + j + (i + 1) by ring, show r + 0 * (i + 1) = r by ring]
    rw [hphi]
    have := claimP_stability_term ct act ee hb hd c0 hΔ hΔc hact hsep K hK0 x hK M hM κ hκ0 hκ hgood
      (r + j) (i + 1) (by omega) hrjd _ hN (r, j + (i + 1), D - ((i + 1 : ℕ) : ℤ) * ct.A)
      (by simp only; ring)
      (fun h1 _ => claim_stability_desc_Q ct _ hτs (i + 1) (by simp only at h1 ⊢; omega))
    push_cast at this ⊢
    exact this

lemma claimP_stability_chain (ct : Ctx) (act : Finset (ℕ × ℕ × ℤ)) (ee : ℝ) (hb : 2 ≤ ct.b)
    (hd : 3 ≤ ct.d) (c0 : ℝ) (hΔ : 0 < ct.Δ)
    (hΔc : 20 * ct.d * ct.Δ ≤ c0)
    (hact : ∀ τ, τ ∈ act ↔ τ ∈ ct.slots ∧ 0 < τ.2.2 ∧
      (τ.2.2 : ℝ) < ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + ee) * ct.ν)
    (hsep : ∀ τ ∈ ct.slots, ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + ee) * ct.ν ≤ τ.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + ee + c0) * ct.ν ≤ τ.2.2)
    (K : ℝ) (hK0 : 0 ≤ K) (R : ℝ)
    (hK : ∀ z : ℤ, |(z : ℝ)| ≤ R → ∀ n ≤ ct.d,
      |(((hasseDeriv n ct.P).eval z : ℤ) : ℝ)| ≤ K * ct.Xr ^ ((ct.d : ℝ) - n + ee))
    (M : ℕ) (hM : ∀ r ≤ ct.d, (M : ℝ) ^ r ≤ 2 ^ ct.d * ct.Xr ^ (mu ct.d * r)) :
    ∀ L : List ℤ, (∀ s ∈ L, claim_stability_Shift ct M s) → ∀ (x : ℤ) (κ : ℝ), 0 ≤ κ →
      |(x : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ R →
      (∀ τ ∈ act, dist1 (ct.phi τ x M) ≤ κ * ct.sig τ) →
      κ + L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ))) ≤ 2 →
      ∀ τ ∈ act, dist1 (ct.phi τ (x + L.sum) M - ct.phi τ x M)
        ≤ L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ))) * ct.sig τ := by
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
    have hstep := claimP_stability_step ct act ee hb hd c0 hΔ hΔc hact hsep K hK0 x (hK x hx0) M hM κ
      hκ0 (by push_cast at hκ; nlinarith) hgood v hv s hs
    have hgood' : ∀ τ ∈ act, dist1 (ct.phi τ (x + s) M) ≤ (κ + e) * ct.sig τ := by
      intro τ hτ
      have h1 := claim_stability_dist1_add (ct.phi τ x M) (ct.phi τ (x + s) M - ct.phi τ x M)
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
    have h2 := claim_stability_dist1_add (ct.phi τ (x + s + L.sum) M - ct.phi τ (x + s) M)
      (ct.phi τ (x + s) M - ct.phi τ x M)
    rw [sub_add_sub_cancel, ← add_assoc] at *
    have := hstep τ hτ
    rw [← he] at *
    push_cast
    nlinarith

/-! ## product comparison over any finite index set -/

set_option maxHeartbeats 1000000 in
lemma claimP_stability_cmp {ι : Type*} [DecidableEq ι] (s : Finset ι) (σ φ0 φ1 : ι → ℝ)
    (hσ : ∀ i, 0 < σ i) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hmove : ∀ i ∈ s, dist1 (φ1 i - φ0 i) ≤ ε * σ i) :
    |∏ i ∈ s, ptent (1 * σ i) (φ1 i) - ∏ i ∈ s, ptent (1 * σ i) (φ0 i)|
      ≤ 8 ^ s.card * (s.card * ε) * ∏ i ∈ s, ptent (4 * σ i) (φ0 i) := by
  set δ : ι → ℝ := fun i => (φ1 i - φ0 i) - round (φ1 i - φ0 i)
  have hδ : ∀ i ∈ s, |δ i| ≤ ε * σ i := fun i hi => hmove i hi
  have hA : ∀ i, ktent (σ i) (φ1 i) = ktent (σ i) (φ0 i + δ i) := by
    intro i
    unfold ktent
    congr 3
    have : φ0 i + δ i = φ1 i - (round (φ1 i - φ0 i) : ℤ) := by simp only [δ]; ring
    rw [this, claim_stability_dist1_sub_int]
  rw [← Finset.prod_coe_sort, ← Finset.prod_coe_sort s (fun i => ptent (1 * σ i) (φ0 i)),
    ← Finset.prod_coe_sort s (fun i => ptent (4 * σ i) (φ0 i))]
  simp only [one_mul, claim_stability_ptent_eq]
  simp only [hA]
  have key := prod_diff_aux (Finset.univ : Finset s)
    (fun i => ktent (σ i) (φ0 i + δ i)) (fun i => ktent (σ i) (φ0 i))
    (fun i => ktent (4 * σ i) (φ0 i)) (fun _ => ε)
    (fun i => ktent_nonneg _ _ (hσ i)) (fun i => ktent_nonneg _ _ (hσ i))
    (fun i => ktent_nonneg _ _ (by linarith [hσ i])) (fun _ => hε0)
    (fun i => ktent_le_wide _ _ _ (hσ i) (by
      have := hδ i i.2; have := hσ i; nlinarith))
    (fun i => by
      have := ktent_le_wide (σ i) (φ0 i) 0 (hσ i) (by simp [(hσ i).le])
      simpa using this)
    (fun i => ktent_shift _ _ _ _ (hσ i) hε0 hε1 (hδ i i.2))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at key
  exact key

/-! ## band facts for the pair bands -/

lemma claimP_stability_p_pos (P : ℤ[X]) (pr : Prm) (ν : ℕ) (s : ℝ) (bd : Bands)
    (hB : BandsOKP P pr ν s bd)
    (hΔ : 0 < Dl P.natDegree pr) (hν : 1 ≤ ν) (g : ℕ) (hg : g < bd.H) : 0 < bd.p g := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (hB.2.2.2.2 g hg)
  have : (0 : ℝ) < Dl P.natDegree pr * ν / 4 := by
    have : (1 : ℝ) ≤ ν := by exact_mod_cast hν
    positivity
  have : (bd.bot g : ℝ) < bd.top g := by linarith
  have : bd.bot g < bd.top g := by exact_mod_cast this
  omega

lemma claimP_stability_a_le (P : ℤ[X]) (pr : Prm) (ν : ℕ) (s : ℝ) (bd : Bands)
    (hB : BandsOKP P pr ν s bd)
    (hm : ∀ x ∈ pr.E, x < pr.m) (hm1 : 1 ≤ pr.m) (ha0 : 0 ≤ pr.a0)
    (ha2 : pr.a0 ≤ 2 * lam P.natDegree) (hl : 0 ≤ lam P.natDegree) (g : ℕ) (hg : g < bd.H) :
    (bd.a g : ℝ) ≤ 3 * lam P.natDegree * ν := by
  obtain ⟨_, _, _, _, l, _, _, e, he, e', _, _, hag⟩ := (hB.2.2.2.2 g hg)
  rw [hag]
  have hmk : (0 : ℝ) < (pr.m : ℝ) ^ pr.k := pow_pos (by exact_mod_cast hm1) _
  have helt : (e : ℝ) < (pr.m : ℝ) ^ pr.k := by
    exact_mod_cast claim_stability_digit_lt pr.m pr.E hm pr.k e he
  have h1 : (e : ℝ) / (pr.m : ℝ) ^ pr.k ≤ 1 := by rw [div_le_one hmk]; exact helt.le
  have h0 : 0 ≤ (e : ℝ) / (pr.m : ℝ) ^ pr.k := by positivity
  have hw : 0 ≤ (pr.a0 + lam P.natDegree * e / (pr.m : ℝ) ^ pr.k) * ν := by
    have : 0 ≤ lam P.natDegree * e / (pr.m : ℝ) ^ pr.k := by positivity
    positivity
  refine (Nat.floor_le hw).trans ?_
  have : lam P.natDegree * e / (pr.m : ℝ) ^ pr.k ≤ lam P.natDegree := by
    rw [mul_div_assoc]; nlinarith
  have hν : (0 : ℝ) ≤ ν := by positivity
  nlinarith

lemma claimP_stability_H_bound (P : ℤ[X]) (pr : Prm) (ν : ℕ) (s : ℝ) (bd : Bands)
    (hB : BandsOKP P pr ν s bd) :
    (bd.H : ℝ) * (Dl P.natDegree pr * ν / 4) ≤ (topP P.natDegree ν s pr.CP : ℝ) := by
  obtain ⟨hH1, hbot, htop, hcont, hall⟩ := hB
  have key : ∀ h, h < bd.H → ((h : ℝ) + 1) * (Dl P.natDegree pr * ν / 4) ≤ (bd.top h : ℝ) - bd.bot 0 := by
    intro h
    induction h with
    | zero => intro hh; have := (hall 0 hh).1; simp only [Nat.cast_zero, zero_add, one_mul]; exact this
    | succ h ih =>
      intro hh
      have h1 := ih (by omega)
      have h2 := (hall (h + 1) hh).1
      have h3 := hcont h hh
      rw [h3] at h1
      push_cast
      linarith
  have := key (bd.H - 1) (by omega)
  rw [htop, hbot] at this
  have e : ((bd.H - 1 : ℕ) : ℝ) + 1 = bd.H := by
    rw [Nat.cast_sub hH1]; ring
  rw [e] at this
  have : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- separation for the pair threshold (PR l.32–35): an inactive slot above the boundary
`(s + rμ + dt)ν` is at distance `c0 ν` above it. -/
lemma claimP_stability_sep (ct : Ctx) (hd : 3 ≤ ct.d) (s : ℝ)
    (hB : BandsOKP ct.P ct.pr ct.ν s ct.bd)
    (c0 : ℝ) (l' : ℕ) (hS : SepOKP ct.d ct.pr.m ct.pr.E ct.pr.a0 c0 l' s) (hk : l' ≤ ct.pr.k)
    (ha1 : lam ct.d ≤ ct.pr.a0) (hm1 : 1 ≤ ct.pr.m) (hν1 : 1 ≤ ct.ν)
    (hνc : ((ct.d : ℝ) + 1) < c0 * ct.ν) :
    ∀ τ ∈ ct.slots, ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + ct.d * s) * ct.ν ≤ τ.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + ct.d * s + c0) * ct.ν ≤ τ.2.2 := by
  intro τ hτ hge
  obtain ⟨r, j, D⟩ := τ
  simp only at hge ⊢
  obtain ⟨h2, hrj, h, hh, F, hF, hD⟩ := (claim_stability_mem_slots ct _).mp hτ
  simp only at h2 hrj hF hD
  simp only [Ctx.d] at *
  have hΔ : 0 < Dl ct.P.natDegree ct.pr := claim_stability_Dl_pos _ (by omega) _ hm1
  have hlam : 0 < lam ct.P.natDegree := claim_stability_lam_pos _ (by omega)
  set m := ct.pr.m
  set k := ct.pr.k
  set ν := ct.ν
  set a0 := ct.pr.a0
  set lm := lam ct.P.natDegree
  have hmk : (0 : ℝ) < (m : ℝ) ^ k := pow_pos (by exact_mod_cast hm1) _
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  have hdata : ∀ g, ∃ e : ℕ, g < ct.H → e ∈ digitSet m ct.pr.E k ∧
      (ct.bd.a g : ℝ) ≤ (a0 + lm * e / (m : ℝ) ^ k) * ν ∧
      (a0 + lm * e / (m : ℝ) ^ k) * ν - 1 < ct.bd.a g := by
    intro g
    by_cases hg : g < ct.H
    · obtain ⟨_, _, _, _, l, _, _, e, he, e', _, _, hag⟩ := (hB.2.2.2.2 g hg)
      refine ⟨e, fun _ => ⟨he, ?_, ?_⟩⟩
      · rw [hag]; apply Nat.floor_le
        exact mul_nonneg (by have : 0 ≤ lm * e / (m:ℝ)^k :=
                               div_nonneg (mul_nonneg hlam.le (Nat.cast_nonneg _)) hmk.le
                             linarith) (by positivity)
      · rw [hag]; have := Nat.lt_floor_add_one ((a0 + lm * e / (m : ℝ) ^ k) * ν); linarith
    · exact ⟨0, fun h' => absurd h' hg⟩
  choose Ee hEe using hdata
  obtain ⟨_, _, _, _, l, hl0, hl1, e, he, e', he', hph, hah⟩ := (hB.2.2.2.2 h hh)
  set v := 2 * lm * (l + ((e : ℝ) - e') / (m : ℝ) ^ k) * ν with hv
  have hp0 := claimP_stability_p_pos ct.P ct.pr ct.ν s ct.bd hB hΔ hν1 h hh
  have hv0 : 0 ≤ v := by
    by_contra hc; push_neg at hc
    have : ct.bd.p h = 0 := by rw [hph]; exact Nat.ceil_eq_zero.mpr hc.le
    omega
  have hp1 : v ≤ ct.bd.p h := by rw [hph]; exact Nat.le_ceil _
  have hp2 : (ct.bd.p h : ℝ) < v + 1 := by rw [hph]; exact Nat.ceil_lt_add_one hv0
  set w := (a0 + lm * e / (m : ℝ) ^ k) * ν with hw
  have hw0 : 0 ≤ w := by
    have : 0 ≤ lm * e / (m : ℝ) ^ k := div_nonneg (mul_nonneg hlam.le (Nat.cast_nonneg _)) hmk.le
    exact mul_nonneg (by linarith) (by positivity)
  have ha1' : (ct.bd.a h : ℝ) ≤ w := by rw [hah]; exact Nat.floor_le hw0
  have ha2' : w - 1 < (ct.bd.a h : ℝ) := by
    rw [hah]; have := Nat.lt_floor_add_one w; linarith
  have hA0 : (0 : ℝ) ≤ 0.9 * ν := by positivity
  have hA1 : (ct.A : ℝ) ≤ 0.9 * ν := Nat.floor_le hA0
  have hA2 : 0.9 * ν - 1 < (ct.A : ℝ) := by
    have := Nat.lt_floor_add_one ((0.9 : ℝ) * ν); unfold Ctx.A Aex; linarith
  set wF : ℕ → ℝ := fun q => (a0 + lm * (Ee (F q) : ℝ) / (m : ℝ) ^ k) * ν
  have hsum1 : ∑ q ∈ range (r - 2), (ct.bd.a (F q) : ℝ) ≤ ∑ q ∈ range (r - 2), wF q :=
    Finset.sum_le_sum fun q hq => (hEe (F q) (hF q (Finset.mem_range.mp hq))).2.1
  have hsum2 : ∑ q ∈ range (r - 2), wF q - (r - 2 : ℕ) ≤ ∑ q ∈ range (r - 2), (ct.bd.a (F q) : ℝ) := by
    have : ∑ q ∈ range (r - 2), (wF q - 1) ≤ ∑ q ∈ range (r - 2), (ct.bd.a (F q) : ℝ) :=
      Finset.sum_le_sum fun q hq => (hEe (F q) (hF q (Finset.mem_range.mp hq))).2.2.le
    rw [Finset.sum_sub_distrib] at this; simpa using this
  set σ : ℕ := e' + e' + ∑ q ∈ range (r - 2), Ee (F q) with hσ
  have hσmem : σ ∈ nfold (digitSet m ct.pr.E k) r := by
    obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + 2 := ⟨r - 2, by omega⟩
    have h0 := claim_stability_nfold_sum (digitSet m ct.pr.E k) (fun q => Ee (F q)) r0
      (fun q hq => (hEe (F q) (hF q (by omega))).1)
    simp only [Nat.add_sub_cancel] at hσ ⊢
    rw [hσ, show r0 + 2 = r0 + 1 + 1 by ring, nfold_succ_eq, nfold_succ_eq]
    refine Finset.mem_add.2 ⟨e' + ∑ q ∈ range r0, Ee (F q), ?_, e', he', by ring⟩
    exact Finset.mem_add.2 ⟨∑ q ∈ range r0, Ee (F q), h0, e', he', by ring⟩
  have hsep := (hS k hk r j h2 hrj l hl0 hl1 σ hσmem).2
  set V := 2 * lm * l - r * a0 - 0.9 * j - lm * (σ : ℝ) / (m : ℝ) ^ k with hV
  have hDr : (D : ℝ) = (ct.bd.p h : ℝ) - 2 * (ct.bd.a h : ℝ) - ∑ q ∈ range (r - 2), (ct.bd.a (F q) : ℝ)
      - j * ct.A := by rw [hD]; push_cast; ring
  have hsumw : ∑ q ∈ range (r - 2), wF q = ((r - 2 : ℕ) : ℝ) * a0 * ν
      + lm * ((∑ q ∈ range (r - 2), Ee (F q) : ℕ) : ℝ) / (m : ℝ) ^ k * ν := by
    simp only [wF]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_div, ← Finset.mul_sum]
    push_cast; ring
  have hr2 : ((r - 2 : ℕ) : ℝ) = r - 2 := by rw [Nat.cast_sub h2]; norm_num
  have hVν : V * ν = v - 2 * w - ∑ q ∈ range (r - 2), wF q - 0.9 * ν * j := by
    rw [hsumw, hr2, hV, hσ, hv, hw]; push_cast
    field_simp
    ring
  have hlow : V * ν ≤ D := by
    rw [hVν, hDr]
    have : (j : ℝ) * ct.A ≤ 0.9 * ν * j := by
      have : (0 : ℝ) ≤ j := by positivity
      nlinarith
    linarith
  have hup : (D : ℝ) < V * ν + (ct.P.natDegree + 1) := by
    rw [hVν, hDr]
    have hjA : 0.9 * ν * j - j ≤ (j : ℝ) * ct.A := by
      have : (0 : ℝ) ≤ j := by positivity
      nlinarith
    have hrjr : (r : ℝ) + j ≤ ct.P.natDegree := by exact_mod_cast hrj
    have : ((r - 2 : ℕ) : ℝ) + 2 + j ≤ ct.P.natDegree := by rw [hr2]; linarith
    linarith
  have hνpos : (0 : ℝ) < ν := by linarith
  rcases le_abs'.mp hsep with h' | h'
  · exfalso
    have : V * ν ≤ ((ct.P.natDegree : ℝ) - r - j + r * mu ct.P.natDegree + ct.P.natDegree * s - c0) * ν :=
      mul_le_mul_of_nonneg_right (by linarith) hνpos.le
    have h3 : ((ct.P.natDegree : ℝ) - r - j + r * mu ct.P.natDegree + ct.P.natDegree * s - c0) * ν
        = ((ct.P.natDegree : ℝ) - r - j + r * mu ct.P.natDegree + ct.P.natDegree * s) * ν - c0 * ν := by
      ring
    linarith
  · have : ((ct.P.natDegree : ℝ) - r - j + r * mu ct.P.natDegree + ct.P.natDegree * s + c0) * ν ≤ V * ν :=
      mul_le_mul_of_nonneg_right (by linarith) hνpos.le
    linarith

/-! ## the label bound: `|P_{k,n}(z)| ≤ K_l X^{d - n + dt}` -/

def claimP_stability_Kl (P : ℤ[X]) (c : ℝ) : ℝ :=
  2 ^ P.natDegree * c ^ P.natDegree * ∑ n ∈ range (P.natDegree + 1), ∑ i ∈ range (P.natDegree + 1),
    (((i + n).choose n : ℕ) : ℝ) * |(P.coeff (i + n) : ℝ)|

lemma claimP_stability_Kl_nonneg (P : ℤ[X]) (c : ℝ) (hc : 0 ≤ c) : 0 ≤ claimP_stability_Kl P c := by
  unfold claimP_stability_Kl; positivity

lemma claimP_stability_hK (P : ℤ[X]) (k : ℕ) (hk : k ≠ 0) (X c t : ℝ) (hX : 1 ≤ X) (hc : 1 ≤ c)
    (ht : 0 ≤ t) (hkT : (k : ℝ) ≤ 2 * X ^ t) :
    ∀ z : ℤ, |(z : ℝ)| ≤ c * X → ∀ n ≤ P.natDegree,
      |(((hasseDeriv n (Pk P k)).eval z : ℤ) : ℝ)|
        ≤ claimP_stability_Kl P c * X ^ ((P.natDegree : ℝ) - n + P.natDegree * t) := by
  intro z hz n hn
  set d := P.natDegree with hdd
  have hX0 : 0 < X := by linarith
  have hT1 : 1 ≤ X ^ t := Real.one_le_rpow hX ht
  have hQd : (Pk P k).natDegree = d := claimP_stability_Pk_deg P k hk
  have hlt : (hasseDeriv n (Pk P k)).natDegree < d + 1 := by
    have := natDegree_hasseDeriv_le (Pk P k) n; omega
  have hev : (((hasseDeriv n (Pk P k)).eval z : ℤ) : ℝ) = ∑ i ∈ range (d + 1),
      ((((i + n).choose n : ℕ) : ℝ) * (P.coeff (i + n) : ℝ) * (k : ℝ) ^ (i + n)) * (z : ℝ) ^ i := by
    rw [eval_eq_sum_range' hlt]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hasseDeriv_coeff, Pk, comp_C_mul_X_coeff]; push_cast; ring
  set Bd : ℝ := 2 ^ d * c ^ d * (X ^ t) ^ d * X ^ (d - n) with hBd
  have hterm : ∀ i ∈ range (d + 1), |((((i + n).choose n : ℕ) : ℝ) * (P.coeff (i + n) : ℝ) * (k : ℝ) ^ (i + n))
      * (z : ℝ) ^ i| ≤ (((i + n).choose n : ℕ) : ℝ) * |(P.coeff (i + n) : ℝ)| * Bd := by
    intro i hi
    by_cases hin : i + n ≤ d
    · rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, Nat.abs_cast, hBd]
      have h1 : (k : ℝ) ^ (i + n) ≤ 2 ^ d * (X ^ t) ^ d := by
        calc (k : ℝ) ^ (i + n) ≤ (2 * X ^ t) ^ (i + n) := pow_le_pow_left₀ (by positivity) hkT _
          _ ≤ (2 * X ^ t) ^ d := pow_le_pow_right₀ (by nlinarith) hin
          _ = 2 ^ d * (X ^ t) ^ d := mul_pow _ _ _
      have h2 : |(z : ℝ)| ^ i ≤ c ^ d * X ^ (d - n) := by
        calc |(z : ℝ)| ^ i ≤ (c * X) ^ i := pow_le_pow_left₀ (abs_nonneg _) hz _
          _ ≤ (c * X) ^ (d - n) := pow_le_pow_right₀ (by nlinarith) (by omega)
          _ = c ^ (d - n) * X ^ (d - n) := mul_pow _ _ _
          _ ≤ c ^ d * X ^ (d - n) := mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hc (by omega)) (by positivity)
      calc (((i + n).choose n : ℕ) : ℝ) * |(P.coeff (i + n) : ℝ)| * (k : ℝ) ^ (i + n) * |(z : ℝ)| ^ i
          ≤ (((i + n).choose n : ℕ) : ℝ) * |(P.coeff (i + n) : ℝ)| * (2 ^ d * (X ^ t) ^ d)
              * (c ^ d * X ^ (d - n)) := by gcongr
        _ = _ := by ring
    · push_neg at hin
      have : P.coeff (i + n) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [this]; simp
  have hsum : ∑ i ∈ range (d + 1), (((i + n).choose n : ℕ) : ℝ) * |(P.coeff (i + n) : ℝ)|
      ≤ ∑ n' ∈ range (d + 1), ∑ i ∈ range (d + 1), (((i + n').choose n' : ℕ) : ℝ) * |(P.coeff (i + n') : ℝ)| :=
    Finset.single_le_sum (f := fun n' => ∑ i ∈ range (d + 1),
      (((i + n').choose n' : ℕ) : ℝ) * |(P.coeff (i + n') : ℝ)|) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (by omega))
  have hXe : X ^ ((d : ℝ) - n + d * t) = X ^ (d - n) * (X ^ t) ^ d := by
    rw [Real.rpow_add hX0, ← Real.rpow_mul_natCast hX0.le, mul_comm t]
    congr 1
    rw [← Nat.cast_sub hn, Real.rpow_natCast]
  rw [hev, hXe]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul]
  unfold claimP_stability_Kl
  rw [← hdd]
  have hB0 : 0 ≤ Bd := by positivity
  calc (∑ i ∈ range (d + 1), (((i + n).choose n : ℕ) : ℝ) * |(P.coeff (i + n) : ℝ)|) * Bd
      ≤ (∑ n' ∈ range (d + 1), ∑ i ∈ range (d + 1), (((i + n').choose n' : ℕ) : ℝ) * |(P.coeff (i + n') : ℝ)|) * Bd :=
        mul_le_mul_of_nonneg_right hsum hB0
    _ = _ := by rw [hBd]; ring

/-! ## the pair weight as one product -/

lemma claimP_stability_W_prod (pc : PCtx) (w : ℝ) (x : ℤ) (M k1 k2 : ℕ) :
    pc.W w x M k1 k2 = ∏ p ∈ pc.activeP ×ˢ (Finset.univ : Finset Bool),
      ptent (w * pc.base.sig p.1) ((pc.lab (kOf k1 k2 p.2)).phi p.1 x M) := by
  unfold PCtx.W
  rw [Finset.prod_product]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [Fintype.prod_bool]
  simp only [kOf, ite_true, Bool.false_eq_true, ite_false]
  ring

lemma claimP_stability_W_nonneg (pc : PCtx) (hb : 2 ≤ pc.b) (w : ℝ) (hw : 0 < w) (x : ℤ)
    (M k1 k2 : ℕ) : 0 ≤ pc.W w x M k1 k2 := by
  rw [claimP_stability_W_prod]
  exact Finset.prod_nonneg fun p _ =>
    claim_stability_ptent_nonneg _ _ (mul_pos hw (claim_stability_sig_pos pc.base hb p.1))

/-- one-sided comparison at fixed `(M, k₁, k₂)` from a point of the support. -/
lemma claimP_stability_one (pc : PCtx) (hb : 2 ≤ pc.b) (hd : 3 ≤ pc.d) (c0 : ℝ)
    (hΔ : 0 < pc.base.Δ) (hΔc : 20 * pc.d * pc.base.Δ ≤ c0)
    (hsep : ∀ τ ∈ pc.base.slots,
      ((pc.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu pc.d + pc.d * pc.t) * pc.ν ≤ τ.2.2 →
      ((pc.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu pc.d + pc.d * pc.t + c0) * pc.ν ≤ τ.2.2)
    (Kl : ℝ) (hKl : 0 ≤ Kl) (R : ℝ) (k1 k2 : ℕ) (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0)
    (hK : ∀ k, (k = k1 ∨ k = k2) → ∀ z : ℤ, |(z : ℝ)| ≤ R → ∀ n ≤ pc.d,
      |(((hasseDeriv n (Pk pc.P k)).eval z : ℤ) : ℝ)| ≤ Kl * pc.Xr ^ ((pc.d : ℝ) - n + pc.d * pc.t))
    (M : ℕ) (hM : M ∈ pc.base.Mset) (L : List ℤ) (hL : ∀ s ∈ L, claim_stability_Shift pc.base M s)
    (y : ℤ) (hy : |(y : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ R)
    (hsmall : L.length * (pc.d * (2 ^ (2 * pc.d) * (2 + 2 ^ pc.d * Kl)) * pc.Xr ^ (-(9 * pc.base.Δ))) ≤ 1)
    (hW : pc.W 1 y M k1 k2 ≠ 0) :
    |pc.W 1 (y + L.sum) M k1 k2 - pc.W 1 y M k1 k2| ≤ 8 ^ (pc.activeP.card * 2) *
      (((pc.activeP.card * 2 : ℕ) : ℝ) *
        (L.length * (pc.d * (2 ^ (2 * pc.d) * (2 + 2 ^ pc.d * Kl)) * pc.Xr ^ (-(9 * pc.base.Δ)))))
      * pc.W 4 y M k1 k2 := by
  set ε := L.length * (pc.d * (2 ^ (2 * pc.d) * (2 + 2 ^ pc.d * Kl)) * pc.Xr ^ (-(9 * pc.base.Δ)))
    with hε
  have hX1 : 1 ≤ pc.Xr := claim_stability_Xr_ge pc.base hb
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  set s := pc.activeP ×ˢ (Finset.univ : Finset Bool) with hs
  have hscard : s.card = pc.activeP.card * 2 := by
    rw [hs, Finset.card_product, Finset.card_univ, Fintype.card_bool]
  -- the move bound for every label
  have hmove : ∀ p ∈ s, dist1 ((pc.lab (kOf k1 k2 p.2)).phi p.1 (y + L.sum) M
      - (pc.lab (kOf k1 k2 p.2)).phi p.1 y M) ≤ ε * pc.base.sig p.1 := by
    rintro ⟨τ, i⟩ hp
    have hτ : τ ∈ pc.activeP := (Finset.mem_product.mp hp).1
    simp only
    set k := kOf k1 k2 i with hkdef
    have hk0 : k ≠ 0 := by rw [hkdef]; unfold kOf; split_ifs <;> assumption
    obtain ⟨hld, hls, hlg, hlM, hlΔ⟩ := claimP_stability_lab pc k hk0
    set ct := pc.lab k with hct
    have hact : ∀ τ, τ ∈ pc.activeP ↔ τ ∈ ct.slots ∧ 0 < τ.2.2 ∧
        (τ.2.2 : ℝ) < ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + pc.d * pc.t) * ct.ν := by
      intro τ; rw [hld, hls]; unfold PCtx.activeP; rw [Finset.mem_filter]; rfl
    have hsep' : ∀ τ ∈ ct.slots, ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + pc.d * pc.t) * ct.ν ≤ τ.2.2 →
        ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + pc.d * pc.t + c0) * ct.ν ≤ τ.2.2 := by
      rw [hld, hls]; exact hsep
    have hK' : ∀ z : ℤ, |(z : ℝ)| ≤ R → ∀ n ≤ ct.d,
        |(((hasseDeriv n ct.P).eval z : ℤ) : ℝ)| ≤ Kl * ct.Xr ^ ((ct.d : ℝ) - n + pc.d * pc.t) := by
      rw [hld]; exact hK k (by rw [hkdef]; unfold kOf; split_ifs <;> simp)
    have hM' := claim_stability_hM ct hb M (by rw [hlM]; exact hM)
    have hL' : ∀ s ∈ L, claim_stability_Shift ct M s := by
      intro s hs'; have := hL s hs'; unfold claim_stability_Shift at this ⊢; rw [hlΔ]; exact this
    have hgood : ∀ τ ∈ pc.activeP, dist1 (ct.phi τ y M) ≤ 1 * ct.sig τ := by
      intro τ' hτ'
      rw [claimP_stability_W_prod] at hW
      have := (Finset.prod_ne_zero_iff.mp hW) (τ', i) (Finset.mem_product.mpr ⟨hτ', Finset.mem_univ _⟩)
      rw [hlg]
      exact claim_stability_ptent_pos _ _ (by rw [one_mul]; exact claim_stability_sig_pos pc.base hb τ') this
    have hch := claimP_stability_chain ct pc.activeP (pc.d * pc.t) hb (by rw [hld]; exact hd) c0
      (by rw [hlΔ]; exact hΔ) (by rw [hld, hlΔ]; exact hΔc) hact hsep' Kl hKl R hK' M hM' L hL' y 1
      zero_le_one hy hgood (by rw [hld, hlΔ]; change 1 + ε ≤ 2; linarith) τ hτ
    rw [hld, hlΔ, hlg] at hch
    exact hch
  have key := claimP_stability_cmp s (fun p => pc.base.sig p.1)
    (fun p => (pc.lab (kOf k1 k2 p.2)).phi p.1 y M)
    (fun p => (pc.lab (kOf k1 k2 p.2)).phi p.1 (y + L.sum) M)
    (fun p => claim_stability_sig_pos pc.base hb p.1) ε hε0 hsmall hmove
  rw [claimP_stability_W_prod, claimP_stability_W_prod, claimP_stability_W_prod]
  rw [hscard] at key
  exact key

/-! ## summation lemmas -/

lemma claimP_stability_perM (W1 W4 : ℤ → ℝ) (h1 : ∀ z, 0 ≤ W1 z) (h4 : ∀ z, 0 ≤ W4 z) (N : ℕ)
    (I : Finset ℤ) (S : ℤ) (Smax Kε : ℝ) (hKε : 0 ≤ Kε) (hS : |(S : ℝ)| ≤ Smax)
    (hint : ∀ x : ℤ, 0 ≤ x → x < (N : ℤ) → 0 ≤ x + S → x + S < (N : ℤ) →
      |W1 (x + S) - W1 x| ≤ Kε * (W4 x + W4 (x + S))) :
    ∑ x ∈ I, |(if 0 ≤ x + S ∧ x + S < (N : ℤ) then W1 (x + S) else 0)
        - (if 0 ≤ x ∧ x < (N : ℤ) then W1 x else 0)|
      ≤ 2 * ∑ z ∈ Finset.Ico (0 : ℤ) N, (Kε * W4 z +
          (if (z : ℝ) < Smax ∨ (N : ℝ) - Smax ≤ z then W1 z else 0)) := by
  set st : ℤ → ℝ := fun z => if (z : ℝ) < Smax ∨ (N : ℝ) - Smax ≤ z then W1 z else 0
  have hst0 : ∀ z, 0 ≤ st z := fun z => by
    simp only [st]; split_ifs
    · exact h1 z
    · exact le_refl _
  set f : ℤ → ℝ := fun z => if 0 ≤ z ∧ z < (N : ℤ) then Kε * W4 z + st z else 0
  have hf0 : ∀ z, 0 ≤ f z := fun z => by
    simp only [f]; split_ifs
    · have := h4 z
      have := hst0 z
      positivity
    · exact le_refl _
  have hfz : ∀ z, ¬ (0 ≤ z ∧ z < (N : ℤ)) → f z = 0 := fun z h => by simp only [f]; rw [if_neg h]
  have hSabs := abs_le.mp hS
  have hpt : ∀ x : ℤ, |(if 0 ≤ x + S ∧ x + S < (N : ℤ) then W1 (x + S) else 0)
        - (if 0 ≤ x ∧ x < (N : ℤ) then W1 x else 0)| ≤ f x + f (x + S) := by
    intro x
    have hW1x := h1 x
    have hW1y := h1 (x + S)
    have hW4x := h4 x
    have hW4y := h4 (x + S)
    have hfx := hf0 x
    have hfy := hf0 (x + S)
    by_cases hc1 : 0 ≤ x ∧ x < (N : ℤ) <;> by_cases hc2 : 0 ≤ x + S ∧ x + S < (N : ℤ)
    · rw [if_pos hc1, if_pos hc2]
      have e1 : f x = Kε * W4 x + st x := by simp only [f]; rw [if_pos hc1]
      have e2 : f (x + S) = Kε * W4 (x + S) + st (x + S) := by simp only [f]; rw [if_pos hc2]
      have := hint x hc1.1 hc1.2 hc2.1 hc2.2
      have := hst0 x; have := hst0 (x + S)
      rw [e1, e2]; nlinarith
    · rw [if_pos hc1, if_neg hc2, zero_sub, abs_neg, abs_of_nonneg hW1x]
      have e1 : f x = Kε * W4 x + st x := by simp only [f]; rw [if_pos hc1]
      have hs : st x = W1 x := by
        simp only [st]; rw [if_pos]
        have hx0 : (0 : ℝ) ≤ x := by exact_mod_cast hc1.1
        rcases not_and_or.mp hc2 with h | h
        · left; push_neg at h
          have : ((x + S : ℤ) : ℝ) < 0 := by exact_mod_cast h
          push_cast at this; linarith
        · right; push_neg at h
          have : ((N : ℤ) : ℝ) ≤ ((x + S : ℤ) : ℝ) := by exact_mod_cast h
          push_cast at this; linarith
      rw [e1, hs]
      have : 0 ≤ Kε * W4 x := by positivity
      linarith
    · rw [if_neg hc1, if_pos hc2, sub_zero, abs_of_nonneg hW1y]
      have e2 : f (x + S) = Kε * W4 (x + S) + st (x + S) := by simp only [f]; rw [if_pos hc2]
      have hs : st (x + S) = W1 (x + S) := by
        simp only [st]; rw [if_pos]
        push_cast
        rcases not_and_or.mp hc1 with h | h
        · left; push_neg at h
          have : (x : ℝ) < 0 := by exact_mod_cast h
          linarith
        · right; push_neg at h
          have : ((N : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
          push_cast at this; linarith
      rw [e2, hs]
      have : 0 ≤ Kε * W4 (x + S) := by positivity
      linarith
    · rw [if_neg hc1, if_neg hc2, sub_zero, abs_zero]; linarith
  calc ∑ x ∈ I, |(if 0 ≤ x + S ∧ x + S < (N : ℤ) then W1 (x + S) else 0)
        - (if 0 ≤ x ∧ x < (N : ℤ) then W1 x else 0)|
      ≤ ∑ x ∈ I, (f (x + 0) + f (x + S)) :=
        Finset.sum_le_sum fun x _ => by rw [add_zero]; exact hpt x
    _ = ∑ x ∈ I, f (x + 0) + ∑ x ∈ I, f (x + S) := Finset.sum_add_distrib
    _ ≤ ∑ z ∈ Finset.Ico (0 : ℤ) N, f z + ∑ z ∈ Finset.Ico (0 : ℤ) N, f z :=
        add_le_add (claim_stability_sum_shift f hf0 N hfz _ 0) (claim_stability_sum_shift f hf0 N hfz _ S)
    _ = 2 * ∑ z ∈ Finset.Ico (0 : ℤ) N, (Kε * W4 z + st z) := by
        rw [← two_mul]; congr 1
        refine Finset.sum_congr rfl fun z hz => ?_
        simp only [f]; rw [if_pos (Finset.mem_Ico.mp hz)]

lemma claimP_stability_partA {ι : Type*} (s : Finset ι) (f : ι → ℝ) (Z4 Z : ℝ) (hZ : 1 ≤ Z)
    (hZ4 : Z4 ≤ Z) (B : ℝ)
    (h : ((s.card : ℝ))⁻¹ * ∑ x ∈ s, (f x - Z4) ^ 2 ≤ B) :
    Z⁻¹ * (((s.card : ℝ))⁻¹ * ∑ x ∈ s, f x) ≤ 1 + Real.sqrt B := by
  rcases Nat.eq_zero_or_pos s.card with hN | hN
  · rw [hN]; simp; positivity
  have hNpos : (0 : ℝ) < s.card := by exact_mod_cast hN
  set g : ι → ℝ := fun x => f x - Z4
  have hCS := sq_sum_le_card_mul_sum_sq (s := s) (f := g)
  have hm : (((s.card : ℝ))⁻¹ * ∑ x ∈ s, g x) ^ 2 ≤ B := by
    refine le_trans ?_ h
    rw [mul_pow]
    calc ((s.card : ℝ))⁻¹ ^ 2 * (∑ x ∈ s, g x) ^ 2
        ≤ ((s.card : ℝ))⁻¹ ^ 2 * ((s.card : ℝ) * ∑ x ∈ s, g x ^ 2) :=
          mul_le_mul_of_nonneg_left hCS (by positivity)
      _ = ((s.card : ℝ))⁻¹ * ∑ x ∈ s, (f x - Z4) ^ 2 := by simp only [g]; field_simp
  have hs := Real.abs_le_sqrt hm
  have hmean : ((s.card : ℝ))⁻¹ * ∑ x ∈ s, f x = Z4 + ((s.card : ℝ))⁻¹ * ∑ x ∈ s, g x := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring
  rw [hmean]
  have h1 : Z4 + ((s.card : ℝ))⁻¹ * ∑ x ∈ s, g x ≤ Z + Real.sqrt B := by
    have := (abs_le.mp hs).2; linarith
  have hZpos : 0 < Z := by linarith
  have hsq := Real.sqrt_nonneg B
  calc Z⁻¹ * (Z4 + ((s.card : ℝ))⁻¹ * ∑ x ∈ s, g x) ≤ Z⁻¹ * (Z + Real.sqrt B) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 + Z⁻¹ * Real.sqrt B := by field_simp
    _ ≤ 1 + Real.sqrt B := by
        have : Z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ
        nlinarith

lemma claimP_stability_slots_card (pc : PCtx) (Hn : ℕ) (hH : pc.base.H ≤ Hn) :
    pc.activeP.card ≤ (pc.base.d + 1) ^ 2 * (Hn + 1) ^ pc.base.d := by
  set ct := pc.base
  unfold PCtx.activeP
  refine (Finset.card_filter_le _ _).trans ?_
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
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ, Fintype.card_fin]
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

lemma claimP_stability_list (ct : Ctx) (hb : 2 ≤ ct.b) (hd : 3 ≤ ct.d) (s : ℝ)
    (hB : BandsOKP ct.P ct.pr ct.ν s ct.bd) (hEm : ∀ x ∈ ct.pr.E, x < ct.pr.m) (hm1 : 1 ≤ ct.pr.m)
    (ha1 : lam ct.d ≤ ct.pr.a0) (ha2 : ct.pr.a0 ≤ 2 * lam ct.d) (hΔle : ct.Δ ≤ 2 * lam ct.d)
    (hΔ0 : 0 ≤ ct.Δ)
    (M : ℕ) (hM : M ∈ ct.Mset) (u : Fin ct.H → ℤ) (y : ℤ)
    (hu : ∀ h, (|u h| : ℝ) ≤ ct.Xr ^ (ct.Δ / 10)) (hy : (|y| : ℝ) ≤ ct.Xr ^ (ct.Δ / 10)) :
    ∃ L : List ℤ, (∀ s ∈ L, claim_stability_Shift ct M s) ∧
      L.sum = ∑ h : Fin ct.H, ct.q h M * u h + (ct.Q : ℤ) * y ∧ L.length = ct.H + 1 ∧
      (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ 2 * ((ct.H : ℝ) + 1) * ct.Xr ^ (0.95 : ℝ) := by
  have hX1 := claim_stability_Xr_ge ct hb
  have hX0 : 0 < ct.Xr := by linarith
  have hlam0 : 0 < lam ct.d := claim_stability_lam_pos _ (by omega)
  have hlam1 := claim_stability_lam_le ct.d hd
  have hmu := claim_stability_mu_le ct.d hd
  have hMb : (M : ℝ) ≤ 2 * ct.Xr ^ mu ct.d := by
    have := (Finset.mem_Icc.mp hM).2
    have h0 : 0 ≤ 2 * ct.Xr ^ mu ct.d := by positivity
    exact (Nat.le_floor_iff h0).mp this
  refine ⟨List.ofFn (fun h : Fin ct.H => ct.q h M * u h) ++ [(ct.Q : ℤ) * y], ?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨h, rfl⟩ := List.mem_ofFn.mp hs
      exact ⟨u h, hu h, Or.inl ⟨h, h.2, by unfold Ctx.q; push_cast; ring⟩⟩
    · rw [List.mem_singleton] at hs
      exact ⟨y, hy, Or.inr hs⟩
  · rw [List.sum_append, List.sum_ofFn, List.sum_singleton]
  · simp
  · rw [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hband : ∀ h : Fin ct.H, |((ct.q h M * u h : ℤ) : ℝ)| ≤ 2 * ct.Xr ^ (0.95 : ℝ) := by
      intro h
      have ha := claimP_stability_a_le ct.P ct.pr ct.ν s ct.bd hB hEm hm1 (by linarith) ha2 hlam0.le h h.2
      have hbp := claim_stability_bpow_le ct hb (ct.bd.a h) (3 * lam ct.d) (by
        have := ha; unfold Ctx.d; linarith)
      unfold Ctx.q
      push_cast
      rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
      calc (ct.b : ℝ) ^ (ct.bd.a h) * (M : ℝ) * |(u h : ℝ)|
          ≤ ct.Xr ^ (3 * lam ct.d) * (2 * ct.Xr ^ mu ct.d) * ct.Xr ^ (ct.Δ / 10) :=
            mul_le_mul (mul_le_mul hbp hMb (by positivity) (by positivity)) (hu h) (abs_nonneg _)
              (by positivity)
        _ = 2 * ct.Xr ^ (3 * lam ct.d + mu ct.d + ct.Δ / 10) := by
            rw [Real.rpow_add hX0, Real.rpow_add hX0]; ring
        _ ≤ 2 * ct.Xr ^ (0.95 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply Real.rpow_le_rpow_of_exponent_le hX1
            linarith
    have hQ : |(((ct.Q : ℤ) * y : ℤ) : ℝ)| ≤ 2 * ct.Xr ^ (0.95 : ℝ) := by
      have hA : (ct.A : ℝ) ≤ 0.9 * ct.ν := Nat.floor_le (by positivity)
      have hbp := claim_stability_bpow_le ct hb ct.A 0.9 hA
      unfold Ctx.Q
      push_cast
      rw [abs_mul, abs_pow, Nat.abs_cast]
      calc (ct.b : ℝ) ^ ct.A * |(y : ℝ)| ≤ ct.Xr ^ (0.9 : ℝ) * ct.Xr ^ (ct.Δ / 10) :=
            mul_le_mul hbp hy (abs_nonneg _) (by positivity)
        _ = ct.Xr ^ ((0.9 : ℝ) + ct.Δ / 10) := by rw [Real.rpow_add hX0]
        _ ≤ 1 * ct.Xr ^ (0.95 : ℝ) := by
            rw [one_mul]; apply Real.rpow_le_rpow_of_exponent_le hX1; linarith
        _ ≤ 2 * ct.Xr ^ (0.95 : ℝ) := by
            apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc ∑ h : Fin ct.H, |((ct.q h M * u h : ℤ) : ℝ)| + |(((ct.Q : ℤ) * y : ℤ) : ℝ)|
        ≤ ∑ h : Fin ct.H, 2 * ct.Xr ^ (0.95 : ℝ) + 2 * ct.Xr ^ (0.95 : ℝ) :=
          add_le_add (Finset.sum_le_sum fun h _ => hband h) hQ
      _ = 2 * ((ct.H : ℝ) + 1) * ct.Xr ^ (0.95 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ## one scale `(ν, K)` -/

set_option maxHeartbeats 4000000 in
lemma claimP_stability_main (pc : PCtx) (hb : 2 ≤ pc.b) (hd : 3 ≤ pc.d)
    (hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd) (ht0 : 0 ≤ pc.t) (hK1 : 1 ≤ pc.K)
    (hKX : (pc.K : ℝ) = pc.Xr ^ pc.t)
    (c0 : ℝ) (l' : ℕ) (hS : SepOKP pc.d pc.pr.m pc.pr.E pc.pr.a0 c0 l' pc.t) (hk : l' ≤ pc.pr.k)
    (ha1 : lam pc.d ≤ pc.pr.a0) (ha2 : pc.pr.a0 ≤ 2 * lam pc.d) (hEm : ∀ x ∈ pc.pr.E, x < pc.pr.m)
    (hm1 : 1 ≤ pc.pr.m) (hΔ : 0 < pc.base.Δ) (hΔle : pc.base.Δ ≤ 2 * lam pc.d)
    (hΔc : 20 * pc.d * pc.base.Δ ≤ c0)
    (Hn : ℕ) (hHn : pc.H ≤ Hn) (hν1 : 1 ≤ pc.ν) (hνc : ((pc.d : ℝ) + 1) < c0 * pc.ν)
    (hsmall : ((Hn : ℝ) + 1) * (pc.d * (2 ^ (2 * pc.d) * (2 + 2 ^ pc.d *
      claimP_stability_Kl pc.P (5 * pc.b))) * pc.Xr ^ (-(9 * pc.base.Δ))) ≤ 1)
    (hSX : 2 * ((Hn : ℝ) + 1) * pc.Xr ^ (0.95 : ℝ) ≤ pc.Xr)
    (B : ℝ) (h4 : ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ *
        ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          (((pc.base.Mset.card : ℝ))⁻¹ * ∑ M ∈ pc.base.Mset, pc.W 4 x M k1 k2 - pc.Z 4) ^ 2 ≤ B)
    (hZ4 : pc.Z 4 ≤ pc.Z 1) (hZ1 : 1 ≤ pc.Z 1)
    (Bm : ℝ) (hmass : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        |∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹| ≤ Bm)
    (uu : Fin pc.H → ℕ → ℕ → ℕ → ℤ) (y : ℕ → ℕ → ℕ → ℤ)
    (hu : ∀ h M k1 k2, (|uu h M k1 k2| : ℝ) ≤ pc.Xr ^ (pc.base.Δ / 10))
    (hy : ∀ M k1 k2, (|y M k1 k2| : ℝ) ≤ pc.Xr ^ (pc.base.Δ / 10)) :
    ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ∑ x ∈ Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ pc.base.Mset,
        |pc.Wext 1 (x + ∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2
            + (pc.base.Q : ℤ) * y M k1 k2) M k1 k2
          - pc.Wext 1 x M k1 k2| / pc.Z 1 / ((pc.xN : ℝ) * pc.base.Mset.card * (pc.K : ℝ) ^ 2)
      ≤ 2 * (8 ^ ((pc.d + 1) ^ 2 * (Hn + 1) ^ pc.d * 2) *
          ((((pc.d + 1) ^ 2 * (Hn + 1) ^ pc.d * 2 : ℕ) : ℝ) * (((Hn : ℝ) + 1) *
            (pc.d * (2 ^ (2 * pc.d) * (2 + 2 ^ pc.d * claimP_stability_Kl pc.P (5 * pc.b)))
              * pc.Xr ^ (-(9 * pc.base.Δ)))))) * (1 + Real.sqrt B)
        + 2 * ((2 * (2 * ((Hn : ℝ) + 1) * pc.Xr ^ (0.95 : ℝ)) + 2) / (4 * pc.Xr) + Bm) := by
  set X := pc.Xr with hXdef
  have hX1 : 1 ≤ X := claim_stability_Xr_ge pc.base hb
  have hX0 : 0 < X := by linarith
  have hXn : (pc.Xn : ℝ) = X := by rw [hXdef]; unfold PCtx.Xn PCtx.Xr; push_cast; rfl
  have hbr : (2 : ℝ) ≤ pc.b := by exact_mod_cast hb
  have hxN : (pc.xN : ℝ) = 4 * pc.b * X := by unfold PCtx.xN; push_cast; rw [hXn]
  have hxNpos : (0 : ℝ) < pc.xN := by rw [hxN]; positivity
  set Kl := claimP_stability_Kl pc.P (5 * pc.b) with hKldef
  have hKl0 : 0 ≤ Kl := claimP_stability_Kl_nonneg _ _ (by positivity)
  set e := pc.d * (2 ^ (2 * pc.d) * (2 + 2 ^ pc.d * Kl)) * X ^ (-(9 * pc.base.Δ)) with he
  have he0 : 0 ≤ e := by rw [he]; positivity
  set Nc : ℕ := (pc.d + 1) ^ 2 * (Hn + 1) ^ pc.d with hNc
  set Kε := 8 ^ (Nc * 2) * (((Nc * 2 : ℕ) : ℝ) * (((Hn : ℝ) + 1) * e)) with hKε
  have hKε0 : 0 ≤ Kε :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) he0))
  set Smax := 2 * ((Hn : ℝ) + 1) * X ^ (0.95 : ℝ) with hSmax
  have hSmax0 : 0 ≤ Smax := by positivity
  have hsep := claimP_stability_sep pc.base hd pc.t hB c0 l' hS hk ha1 hm1 hν1 hνc
  have hcard : pc.activeP.card ≤ Nc := claimP_stability_slots_card pc Hn hHn
  set R : ℝ := 5 * (pc.b : ℝ) * X with hR
  have hkmem : ∀ k ∈ pc.kbox, pc.K ≤ k ∧ k < 2 * pc.K := fun k hk => by
    unfold PCtx.kbox at hk; exact Finset.mem_Ico.mp hk
  have hKlab : ∀ k ∈ pc.kbox, ∀ z : ℤ, |(z : ℝ)| ≤ R → ∀ n ≤ pc.d,
      |(((hasseDeriv n (Pk pc.P k)).eval z : ℤ) : ℝ)| ≤ Kl * X ^ ((pc.d : ℝ) - n + pc.d * pc.t) := by
    intro k hk z hz n hn
    obtain ⟨hk1', hk2'⟩ := hkmem k hk
    have hkr : (k : ℝ) ≤ 2 * X ^ pc.t := by
      rw [← hKX]; exact_mod_cast (by omega : k ≤ 2 * pc.K)
    exact claimP_stability_hK pc.P k (by omega) X (5 * pc.b) pc.t hX1 (by linarith) ht0 hkr z
      (by rw [hR] at hz; linarith) n hn
  -- per (k₁, k₂, M)
  have hperM : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∀ M ∈ pc.base.Mset,
      ∑ x ∈ Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn),
        |pc.Wext 1 (x + ∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2
            + (pc.base.Q : ℤ) * y M k1 k2) M k1 k2 - pc.Wext 1 x M k1 k2|
      ≤ 2 * ∑ z ∈ Finset.Ico (0 : ℤ) pc.xN, (Kε * pc.W 4 z M k1 k2 +
          (if (z : ℝ) < Smax ∨ (pc.xN : ℝ) - Smax ≤ z then pc.W 1 z M k1 k2 else 0)) := by
    intro k1 hk1 k2 hk2 M hM
    have hk1' : k1 ≠ 0 := by have := hkmem k1 hk1; omega
    have hk2' : k2 ≠ 0 := by have := hkmem k2 hk2; omega
    obtain ⟨L, hL, hLs, hLl, hLa⟩ := claimP_stability_list pc.base hb hd pc.t hB hEm hm1 ha1 ha2 hΔle
      hΔ.le M hM (fun h => uu h M k1 k2) (y M k1 k2) (fun h => hu h M k1 k2) (hy M k1 k2)
    have hHr : (pc.H : ℝ) ≤ Hn := by exact_mod_cast hHn
    have hLa' : (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ Smax := by
      refine hLa.trans ?_
      rw [hSmax]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX0.le _)
      change 2 * ((pc.H : ℝ) + 1) ≤ 2 * ((Hn : ℝ) + 1)
      linarith
    have habsL : ∀ L0 : List ℤ, |((L0.sum : ℤ) : ℝ)| ≤ (L0.map (fun s : ℤ => |(s : ℝ)|)).sum := by
      intro L0; induction L0 with
      | nil => simp
      | cons a t ih =>
        simp only [List.sum_cons, List.map_cons]; rw [Int.cast_add]
        exact (abs_add_le _ _).trans (by linarith)
    have hSabs : |((L.sum : ℤ) : ℝ)| ≤ Smax := (habsL L).trans hLa'
    have eL : ∀ x : ℤ, x + ∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2 + (pc.base.Q : ℤ) * y M k1 k2
        = x + L.sum := fun x => by rw [hLs, add_assoc]; rfl
    simp only [eL]
    unfold PCtx.Wext
    have hsm : (L.length : ℝ) * e ≤ 1 := by
      rw [hLl]; push_cast
      have : ((pc.base.H : ℝ) + 1) * e ≤ ((Hn : ℝ) + 1) * e :=
        mul_le_mul_of_nonneg_right (by change (pc.H : ℝ) + 1 ≤ (Hn : ℝ) + 1; linarith) he0
      linarith
    have hKε' : 8 ^ (pc.activeP.card * 2) * (((pc.activeP.card * 2 : ℕ) : ℝ) * (L.length * e)) ≤ Kε := by
      rw [hKε]
      have hc1 : ((pc.activeP.card * 2 : ℕ) : ℝ) ≤ ((Nc * 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have hc2 : (8 : ℝ) ^ (pc.activeP.card * 2) ≤ 8 ^ (Nc * 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hc3 : (L.length : ℝ) * e ≤ ((Hn : ℝ) + 1) * e := by
        rw [hLl]; push_cast
        exact mul_le_mul_of_nonneg_right (by change (pc.H : ℝ) + 1 ≤ (Hn : ℝ) + 1; linarith) he0
      exact mul_le_mul hc2 (mul_le_mul hc1 hc3 (by positivity) (by positivity)) (by positivity) (by positivity)
    have hKab : ∀ k, (k = k1 ∨ k = k2) → ∀ z : ℤ, |(z : ℝ)| ≤ R → ∀ n ≤ pc.d,
        |(((hasseDeriv n (Pk pc.P k)).eval z : ℤ) : ℝ)| ≤ Kl * pc.Xr ^ ((pc.d : ℝ) - n + pc.d * pc.t) := by
      rintro k (rfl | rfl) <;> [exact hKlab k hk1; exact hKlab k hk2]
    refine claimP_stability_perM (fun z => pc.W 1 z M k1 k2) (fun z => pc.W 4 z M k1 k2)
      (fun z => claimP_stability_W_nonneg pc hb 1 one_pos z M k1 k2)
      (fun z => claimP_stability_W_nonneg pc hb 4 (by norm_num) z M k1 k2) pc.xN _ L.sum Smax Kε hKε0
      hSabs ?_
    intro x hx0 hx4 hy0 hy4
    have hxr : |(x : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ R := by
      rw [abs_of_nonneg (by exact_mod_cast hx0)]
      have : (x : ℝ) < pc.xN := by exact_mod_cast hx4
      rw [hxN] at this
      have : Smax ≤ X := hSX
      rw [hR]; nlinarith
    have hyr : |((x + L.sum : ℤ) : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ R := by
      rw [abs_of_nonneg (by exact_mod_cast hy0)]
      have : ((x + L.sum : ℤ) : ℝ) < pc.xN := by exact_mod_cast hy4
      rw [hxN] at this
      have : Smax ≤ X := hSX
      rw [hR]; nlinarith
    have h4x := claimP_stability_W_nonneg pc hb 4 (by norm_num) x M k1 k2
    have h4y := claimP_stability_W_nonneg pc hb 4 (by norm_num) (x + L.sum) M k1 k2
    have hpos : 0 ≤ 8 ^ (pc.activeP.card * 2) * (((pc.activeP.card * 2 : ℕ) : ℝ) * (L.length * e)) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) he0))
    by_cases hW : pc.W 1 x M k1 k2 ≠ 0
    · have := claimP_stability_one pc hb hd c0 hΔ hΔc hsep Kl hKl0 R k1 k2 hk1' hk2' hKab M hM L hL x
        hxr hsm hW
      rw [← he] at this
      calc _ ≤ _ := this
        _ ≤ Kε * pc.W 4 x M k1 k2 := mul_le_mul_of_nonneg_right hKε' h4x
        _ ≤ _ := by nlinarith
    push_neg at hW
    by_cases hW' : pc.W 1 (x + L.sum) M k1 k2 ≠ 0
    · set L' := L.map (fun s => -s) with hL'
      have hL'S : ∀ s ∈ L', claim_stability_Shift pc.base M s := by
        intro s hs
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        exact claim_stability_Shift_neg pc.base M t (hL t ht)
      have hneg : ∀ L0 : List ℤ, (L0.map (fun s => -s)).sum = -L0.sum := by
        intro L0; induction L0 with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      have hsum : L'.sum = -L.sum := by rw [hL']; exact hneg L
      have habs : (L'.map (fun s : ℤ => |(s : ℝ)|)).sum = (L.map (fun s : ℤ => |(s : ℝ)|)).sum := by
        rw [hL', List.map_map]; congr 1; apply List.map_congr_left; intro a _; simp
      have hlen : L'.length = L.length := by rw [hL', List.length_map]
      have := claimP_stability_one pc hb hd c0 hΔ hΔc hsep Kl hKl0 R k1 k2 hk1' hk2' hKab M hM L' hL'S
        (x + L.sum) (by rw [habs]; exact hyr) (by rw [hlen]; exact hsm) hW'
      rw [hsum, hlen, ← he, add_neg_cancel_right] at this
      rw [abs_sub_comm]
      calc _ ≤ _ := this
        _ ≤ Kε * pc.W 4 (x + L.sum) M k1 k2 := mul_le_mul_of_nonneg_right hKε' h4y
        _ ≤ _ := by nlinarith
    push_neg at hW'
    rw [hW, hW', sub_self, abs_zero]
    positivity
  -- assemble
  set Z := pc.Z 1 with hZdef
  have hZ0 : 0 < Z := by linarith
  set c := (pc.base.Mset.card : ℝ) with hc
  set DD := (pc.xN : ℝ) * c * (pc.K : ℝ) ^ 2 with hDD
  have hD0 : 0 ≤ DD := by positivity
  set st : ℕ → ℕ → ℕ → ℕ → ℝ := fun n M k1 k2 =>
    if (n : ℝ) < Smax ∨ (pc.xN : ℝ) - Smax ≤ n then pc.W 1 (n : ℤ) M k1 k2 else 0 with hst
  have step1 : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox,
      ∑ x ∈ Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ pc.base.Mset,
        |pc.Wext 1 (x + ∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2
            + (pc.base.Q : ℤ) * y M k1 k2) M k1 k2
          - pc.Wext 1 x M k1 k2| / Z / DD
      ≤ ∑ n ∈ Finset.range pc.xN, (2 * Kε * ∑ M ∈ pc.base.Mset, pc.W 4 (n : ℤ) M k1 k2 / Z / DD
          + 2 * ∑ M ∈ pc.base.Mset, st n M k1 k2 / Z / DD) := by
    intro k1 hk1 k2 hk2
    rw [Finset.sum_comm]
    calc _ ≤ ∑ M ∈ pc.base.Mset, (2 * ∑ z ∈ Finset.Ico (0 : ℤ) pc.xN, (Kε * pc.W 4 z M k1 k2 +
          (if (z : ℝ) < Smax ∨ (pc.xN : ℝ) - Smax ≤ z then pc.W 1 z M k1 k2 else 0))) / Z / DD := by
          refine Finset.sum_le_sum fun M hM => ?_
          rw [← Finset.sum_div, ← Finset.sum_div]
          exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hperM k1 hk1 k2 hk2 M hM) hZ0.le) hD0
      _ = _ := by
          symm
          calc ∑ n ∈ Finset.range pc.xN, (2 * Kε * ∑ M ∈ pc.base.Mset, pc.W 4 (n : ℤ) M k1 k2 / Z / DD
                + 2 * ∑ M ∈ pc.base.Mset, st n M k1 k2 / Z / DD)
              = ∑ n ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
                  (2 * (Kε * pc.W 4 (n : ℤ) M k1 k2 + st n M k1 k2)) / Z / DD := by
                refine Finset.sum_congr rfl fun n _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun M _ => ?_
                ring
            _ = ∑ M ∈ pc.base.Mset, ∑ n ∈ Finset.range pc.xN,
                  (2 * (Kε * pc.W 4 (n : ℤ) M k1 k2 + st n M k1 k2)) / Z / DD := Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun M _ => ?_
                rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum,
                  claim_stability_Ico_range (fun z => Kε * pc.W 4 z M k1 k2 +
                    (if (z : ℝ) < Smax ∨ (pc.xN : ℝ) - Smax ≤ z then pc.W 1 z M k1 k2 else 0)) pc.xN]
                simp only [hst, Int.cast_natCast]
  have hkc : pc.kbox.card = pc.K := by
    show (Finset.Ico pc.K (2 * pc.K)).card = pc.K
    simp; omega
  set sset : Finset (ℕ × ℕ × ℕ) := pc.kbox ×ˢ (pc.kbox ×ˢ Finset.range pc.xN) with hsset
  have hscard : ((sset.card : ℕ) : ℝ) = (pc.xN : ℝ) * (pc.K : ℝ) ^ 2 := by
    rw [hsset, Finset.card_product, Finset.card_product, hkc, Finset.card_range]; push_cast; ring
  have hsumeq : ∀ (g : ℕ → ℕ → ℕ → ℝ),
      ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, g k1 k2 x
        = ∑ p ∈ sset, g p.1 p.2.1 p.2.2 := by
    intro g
    rw [hsset, Finset.sum_product]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.sum_product]
  set f : ℕ × ℕ × ℕ → ℝ := fun p => c⁻¹ * ∑ M ∈ pc.base.Mset, pc.W 4 (p.2.2 : ℤ) M p.1 p.2.1 with hf
  have hA : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ n ∈ Finset.range pc.xN,
      ∑ M ∈ pc.base.Mset, pc.W 4 (n : ℤ) M k1 k2 / Z / DD ≤ 1 + Real.sqrt B := by
    have e1 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ n ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, pc.W 4 (n : ℤ) M k1 k2 / Z / DD
        = Z⁻¹ * (((sset.card : ℕ) : ℝ)⁻¹ * ∑ p ∈ sset, f p) := by
      rw [hsumeq (fun k1 k2 n => ∑ M ∈ pc.base.Mset, pc.W 4 (n : ℤ) M k1 k2 / Z / DD),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hscard, hf, ← Finset.sum_div, ← Finset.sum_div, hDD]
      ring
    rw [e1]
    apply claimP_stability_partA sset f (pc.Z 4) Z hZ1 hZ4 B
    rw [hscard, ← hsumeq (fun k1 k2 n => (f (k1, k2, n) - pc.Z 4) ^ 2)]
    exact h4
  have hBst : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ n ∈ Finset.range pc.xN,
      ∑ M ∈ pc.base.Mset, st n M k1 k2 / Z / DD ≤ (2 * Smax + 2) / (4 * X) + Bm := by
    have hNK : (0 : ℝ) < (pc.xN : ℝ) * (pc.K : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ pc.K := by exact_mod_cast hK1
      positivity
    have e1 : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∀ n ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, st n M k1 k2 / Z / DD
          ≤ (if (n : ℝ) < Smax ∨ (pc.xN : ℝ) - Smax ≤ n then ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ else 0)
            + |∑ M ∈ pc.base.Mset, pc.jw n M k1 k2 - ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹| := by
      intro k1 _ k2 _ n hn
      have hn' : (0 : ℤ) ≤ n ∧ (n : ℤ) < (pc.xN : ℤ) :=
        ⟨by positivity, by exact_mod_cast Finset.mem_range.mp hn⟩
      have hjw : ∀ M, pc.jw n M k1 k2 = pc.W 1 n M k1 k2 / Z / DD := by
        intro M; unfold PCtx.jw PCtx.Wext; rw [if_pos hn']
      by_cases hs : (n : ℝ) < Smax ∨ (pc.xN : ℝ) - Smax ≤ n
      · rw [if_pos hs]
        have : ∑ M ∈ pc.base.Mset, st n M k1 k2 / Z / DD = ∑ M ∈ pc.base.Mset, pc.jw n M k1 k2 := by
          refine Finset.sum_congr rfl fun M _ => ?_
          rw [hjw M]; simp only [hst]; rw [if_pos hs]
        rw [this]
        have := le_abs_self (∑ M ∈ pc.base.Mset, pc.jw n M k1 k2 - ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹)
        linarith
      · rw [if_neg hs]
        have : ∑ M ∈ pc.base.Mset, st n M k1 k2 / Z / DD = 0 := by
          refine Finset.sum_eq_zero fun M _ => ?_
          simp only [hst]; rw [if_neg hs]; simp
        rw [this]; simp
    have hcs := claim_stability_strip_card pc.xN Smax hSmax0
    set cs := (((range pc.xN).filter (fun z : ℕ => (z : ℝ) < Smax ∨ (pc.xN : ℝ) - Smax ≤ z)).card : ℝ)
      with hcsdef
    have hstrip : ∑ n ∈ Finset.range pc.xN,
        (if (n : ℝ) < Smax ∨ (pc.xN : ℝ) - Smax ≤ n then ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ else 0)
          = cs * ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ n ∈ Finset.range pc.xN,
          ((if (n : ℝ) < Smax ∨ (pc.xN : ℝ) - Smax ≤ n then ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ else 0)
            + |∑ M ∈ pc.base.Mset, pc.jw n M k1 k2 - ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹|) :=
          Finset.sum_le_sum fun k1 hk1 => Finset.sum_le_sum fun k2 hk2 =>
            Finset.sum_le_sum fun n hn => e1 k1 hk1 k2 hk2 n hn
      _ = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, cs * ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹
          + ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ n ∈ Finset.range pc.xN,
            |∑ M ∈ pc.base.Mset, pc.jw n M k1 k2 - ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹| := by
          simp only [Finset.sum_add_distrib, hstrip]
      _ ≤ (2 * Smax + 2) / (4 * X) + Bm := by
          rw [Finset.sum_const, Finset.sum_const, hkc, nsmul_eq_mul, nsmul_eq_mul]
          have hK0 : (0 : ℝ) < pc.K := by exact_mod_cast hK1
          have e2 : (pc.K : ℝ) * ((pc.K : ℝ) * (cs * ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹)) = cs / pc.xN := by
            field_simp
          rw [e2]
          have h4X : 4 * X ≤ (pc.xN : ℝ) := by rw [hxN]; nlinarith
          have : cs / pc.xN ≤ (2 * Smax + 2) / (4 * X) := by
            rw [div_le_div_iff₀ hxNpos (by positivity)]
            have : 0 ≤ cs := by positivity
            nlinarith
          linarith
  calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ n ∈ Finset.range pc.xN,
        (2 * Kε * ∑ M ∈ pc.base.Mset, pc.W 4 (n : ℤ) M k1 k2 / Z / DD
          + 2 * ∑ M ∈ pc.base.Mset, st n M k1 k2 / Z / DD) :=
        Finset.sum_le_sum fun k1 hk1 => Finset.sum_le_sum fun k2 hk2 => step1 k1 hk1 k2 hk2
    _ = 2 * Kε * ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ n ∈ Finset.range pc.xN,
          ∑ M ∈ pc.base.Mset, pc.W 4 (n : ℤ) M k1 k2 / Z / DD
        + 2 * ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ n ∈ Finset.range pc.xN,
          ∑ M ∈ pc.base.Mset, st n M k1 k2 / Z / DD := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * Kε * (1 + Real.sqrt B) + 2 * ((2 * Smax + 2) / (4 * X) + Bm) := by
        have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * Kε)
        linarith
    _ = _ := by rw [hKε, hSmax]

/-! ## the claim -/

set_option maxHeartbeats 4000000 in
theorem claimP_stability_holds (h_eq4 : claimP_eq4) (h_mass : claimP_mass) : claimP_stability := by
  intro b hb P hd hlead γ hγ D u hu
  intro m E hE a0 c0 l' ha hc0 CP hCP
  obtain ⟨k1, hk1⟩ := h_eq4 b hb P hd hlead γ hγ D u hu m E hE a0 c0 l' ha hc0 CP hCP
  obtain ⟨k2, hk2⟩ := h_mass b hb P hd hlead γ hγ D u hu m E hE a0 c0 l' ha hc0 CP hCP
  refine ⟨max (max k1 k2) (⌈1 / c0⌉₊ + 1), fun k hk hl => ?_⟩
  obtain ⟨e1, he1, H1⟩ := hk1 k (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)) hl
  obtain ⟨e2, he2, H2⟩ := hk2 k (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)) hl
  refine ⟨min e1 e2, lt_min he1 he2, fun η1 hη hη' => ?_⟩
  obtain ⟨x1, hx1, G1⟩ := H1 η1 hη (lt_of_lt_of_le hη' (min_le_left _ _))
  obtain ⟨x2, hx2, G2⟩ := H2 η1 hη (lt_of_lt_of_le hη' (min_le_right _ _))
  refine ⟨min x1 x2, lt_min hx1 hx2, fun χ hχ hχ' => ?_⟩
  have F1 := G1 χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have F2 := G2 χ hχ (lt_of_lt_of_le hχ' (min_le_right _ _))
  intro ν1 bands hbands
  obtain ⟨c1, hc1, C1, hC1, ν01, hE4⟩ := F1 ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, ν02, hMs⟩ := F2 ν1 bands hbands
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  set d := P.natDegree with hdd
  have hd1 : 1 ≤ d := by omega
  have hm2 : 2 ≤ m := claim_stability_m_ge d m E hd1 hE
  have hm1 : 1 ≤ m := by omega
  have hEm : ∀ x ∈ E, x < m := hE.2.1
  have hlam : 0 < lam d := claim_stability_lam_pos d hd1
  have hmk1 : (1 : ℝ) ≤ (m : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hm1)
  set Δ : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔdef
  have hΔ : 0 < Δ := by rw [hΔdef]; positivity
  have hΔle : Δ ≤ 2 * lam d := by rw [hΔdef]; exact div_le_self (by positivity) hmk1
  have hΔc : 20 * (d : ℝ) * Δ ≤ c0 := by
    have hk' : ⌈1 / c0⌉₊ + 1 ≤ k := le_trans (le_max_right _ _) hk
    have hkc : 1 / c0 < k := by
      have h1 := Nat.le_ceil (1 / c0)
      have h2 : ((⌈1 / c0⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk'
      push_cast at h2; linarith
    have hmk : (k : ℝ) ≤ (m : ℝ) ^ k := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      have : 2 ^ k ≤ m ^ k := Nat.pow_le_pow_left hm2 k
      exact_mod_cast (by omega : k ≤ m ^ k)
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have e : 20 * (d : ℝ) * Δ = 0.04 / (m : ℝ) ^ k := by
      rw [hΔdef]; unfold lam; field_simp; ring
    rw [e, div_le_iff₀ (by linarith)]
    have : 1 < c0 * k := by rwa [div_lt_iff₀' hc0] at hkc
    nlinarith
  set Hn : ℕ := ⌊4 * (3 * (d : ℝ) + 1 + CP) / Δ⌋₊ with hHndef
  set Kl := claimP_stability_Kl P (5 * b) with hKldef
  have hKl0 : 0 ≤ Kl := claimP_stability_Kl_nonneg P _ (by positivity)
  set Cst : ℝ := 2 ^ (2 * d) * (2 + 2 ^ d * Kl) with hCst
  set Nc : ℕ := (d + 1) ^ 2 * (Hn + 1) ^ d with hNc
  set T1 : ℝ := 2 * (8 ^ (Nc * 2) * (((Nc * 2 : ℕ) : ℝ) * (((Hn : ℝ) + 1) * (d * Cst)))) with hT1
  have hT10 : 0 ≤ T1 := by positivity
  obtain ⟨νa, hνa⟩ := claim_stability_eventually b hb (9 * Δ) (by positivity) (((Hn : ℝ) + 1) * (d * Cst))
  obtain ⟨νb, hνb⟩ := claim_stability_eventually b hb 0.05 (by norm_num) (2 * ((Hn : ℝ) + 1))
  obtain ⟨νc, hνcdef⟩ : ∃ n : ℕ, n = ⌈((d : ℝ) + 1) / c0⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨min (min (9 * Δ) 0.05) cm, lt_min (lt_min (by positivity) (by norm_num)) hcm,
    T1 * (1 + Real.sqrt C1) + 2 * ((Hn : ℝ) + 2) + Cm * 2, by positivity,
    max (max (max ν1 ν01) (max ν02 1)) (max (max νa νb) νc), fun ν hν K hK uu y hu' hy' => ?_⟩
  have hν1' : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hν)
  have hν01 : ν01 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hν)
  have hν02 : ν02 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hν)
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hν)
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hν)
  have hνb' : νb ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hν)
  have hνc' : νc ≤ ν := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hν)
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone hK1 hK.2
  have hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd := hbands ν hν1' K hK
  obtain ⟨ha1, ha2, hS⟩ := ha (tv b ν K) ht0 ht2
  set X := (b : ℝ) ^ ν with hX
  have hXr : pc.Xr = X := rfl
  have hX1 : 1 ≤ X := claim_stability_Xr_ge pc.base hb
  have hX0 : 0 < X := by linarith
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hXne : X ≠ 1 := by
    rw [hX]; exact ne_of_gt (one_lt_pow₀ hb1 (by omega))
  have hKX : (pc.K : ℝ) = pc.Xr ^ pc.t := by
    change (K : ℝ) = X ^ (Real.logb X K)
    rw [Real.rpow_logb hX0 hXne (by exact_mod_cast hK1)]
  have hΔeq : pc.base.Δ = Δ := rfl
  -- H ≤ Hn
  have hHn : pc.H ≤ Hn := by
    have h1 := claimP_stability_H_bound pc.P pc.pr pc.ν pc.t pc.bd hB
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hνone
    change ((bands ν K).H : ℝ) * (Δ * ν / 4) ≤ (topP d ν (tv b ν K) CP : ℝ) at h1
    have htop : (topP d ν (tv b ν K) CP : ℝ) ≤ (3 * (d : ℝ) + 1 + CP) * ν := by
      unfold topP
      push_cast
      have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (d : ℝ) * (1 + tv b ν K) * ν by positivity)
      have : (d : ℝ) * (1 + tv b ν K) * ν ≤ 3 * d * ν := by
        have : (0 : ℝ) ≤ d * ν := by positivity
        nlinarith
      have hCP0 : (0 : ℝ) ≤ CP := by positivity
      nlinarith
    apply Nat.le_floor
    rw [le_div_iff₀ hΔ]
    have : ((bands ν K).H : ℝ) * Δ / 4 * ν ≤ (3 * (d : ℝ) + 1 + CP) * ν := by nlinarith
    have := le_of_mul_le_mul_right this (by linarith)
    change ((bands ν K).H : ℝ) * Δ ≤ 4 * (3 * (d : ℝ) + 1 + CP)
    linarith
  have hνc0 : ((d : ℝ) + 1) < c0 * ν := by
    have h1 : ((d : ℝ) + 1) / c0 < ν := by
      have h1 := Nat.le_ceil (((d : ℝ) + 1) / c0)
      have h2 : ((⌈((d : ℝ) + 1) / c0⌉₊ + 1 : ℕ) : ℝ) ≤ ν := by rw [← hνcdef]; exact_mod_cast hνc'
      push_cast at h2; linarith
    rwa [div_lt_iff₀ hc0, mul_comm] at h1
  have hsmall : ((Hn : ℝ) + 1) * (pc.d * (2 ^ (2 * pc.d) * (2 + 2 ^ pc.d *
      claimP_stability_Kl pc.P (5 * pc.b))) * pc.Xr ^ (-(9 * pc.base.Δ))) ≤ 1 := by
    have h1 := hνa ν hνa'
    change ((Hn : ℝ) + 1) * (d * Cst * X ^ (-(9 * Δ))) ≤ 1
    rw [Real.rpow_neg hX0.le]
    have hpos : 0 < X ^ (9 * Δ) := Real.rpow_pos_of_pos hX0 _
    rw [← mul_assoc, ← mul_assoc, mul_inv_le_iff₀ hpos, one_mul]
    linarith
  have hSX : 2 * ((Hn : ℝ) + 1) * pc.Xr ^ (0.95 : ℝ) ≤ pc.Xr := by
    have h1 := hνb ν hνb'
    rw [hXr]
    calc 2 * ((Hn : ℝ) + 1) * X ^ (0.95 : ℝ) ≤ X ^ (0.05 : ℝ) * X ^ (0.95 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = X := by rw [← Real.rpow_add hX0, show (0.05 : ℝ) + 0.95 = 1 by norm_num, Real.rpow_one]
  obtain ⟨h4all, hZ4, hZ1⟩ := hE4 ν hν01 K hK
  have h4 := h4all 4 (by simp)
  have hmass := (hMs ν hν02 K hK).2
  have hmain := claimP_stability_main pc hb hd hB ht0 hK1 hKX c0 l' hS hl ha1 ha2 hEm hm1 hΔ hΔle hΔc
    Hn hHn hνone hνc0 hsmall hSX _ h4 hZ4 hZ1 _ hmass uu y hu' hy'
  refine hmain.trans ?_
  set c2 := min (min (9 * Δ) 0.05) cm
  have hc2a : c2 ≤ 9 * Δ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc2b : c2 ≤ 0.05 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc2c : c2 ≤ cm := min_le_right _ _
  have hXa : X ^ (-(9 * Δ)) ≤ X ^ (-c2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXb : X ^ (-(0.05 : ℝ)) ≤ X ^ (-c2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXc : X ^ (-cm) ≤ X ^ (-c2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXc1 : X ^ (-c1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
  have hsq : Real.sqrt (C1 * X ^ (-c1)) ≤ Real.sqrt C1 :=
    Real.sqrt_le_sqrt (by nlinarith [Real.rpow_nonneg hX0.le (-c1)])
  have hX95 : X ^ (0.95 : ℝ) = X ^ (-(0.05 : ℝ)) * X := by
    rw [← Real.rpow_add_one hX0.ne']; norm_num
  have hX95' : 1 ≤ X ^ (0.95 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  change 2 * (8 ^ (Nc * 2) * (((Nc * 2 : ℕ) : ℝ) * (((Hn : ℝ) + 1) * (d * Cst * X ^ (-(9 * Δ)))))) *
      (1 + Real.sqrt (C1 * X ^ (-c1))) + 2 * ((2 * (2 * ((Hn : ℝ) + 1) * X ^ (0.95 : ℝ)) + 2) / (4 * X)
        + Cm * X ^ (-cm)) ≤ (T1 * (1 + Real.sqrt C1) + 2 * ((Hn : ℝ) + 2) + Cm * 2) * X ^ (-c2)
  have e1 : 2 * (8 ^ (Nc * 2) * (((Nc * 2 : ℕ) : ℝ) * (((Hn : ℝ) + 1) * (d * Cst * X ^ (-(9 * Δ))))))
      = T1 * X ^ (-(9 * Δ)) := by rw [hT1]; ring
  rw [e1]
  have hsq0 := Real.sqrt_nonneg (C1 * X ^ (-c1))
  have hp1 : T1 * X ^ (-(9 * Δ)) * (1 + Real.sqrt (C1 * X ^ (-c1))) ≤ T1 * X ^ (-c2) * (1 + Real.sqrt C1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hXa hT10) (by linarith) (by positivity) (by positivity)
  have hp2 : (2 * (2 * ((Hn : ℝ) + 1) * X ^ (0.95 : ℝ)) + 2) / (4 * X) ≤ ((Hn : ℝ) + 2) * X ^ (-c2) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ((Hn : ℝ) + 2) * X ^ (-(0.05 : ℝ)) * (4 * X) = 4 * ((Hn : ℝ) + 2) * X ^ (0.95 : ℝ) := by
      rw [hX95]; ring
    have h2 : ((Hn : ℝ) + 2) * X ^ (-(0.05 : ℝ)) * (4 * X) ≤ ((Hn : ℝ) + 2) * X ^ (-c2) * (4 * X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXb (by positivity)) (by positivity)
    nlinarith
  have hp3 : Cm * X ^ (-cm) ≤ Cm * X ^ (-c2) := mul_le_mul_of_nonneg_left hXc hCm
  nlinarith

end

end H4.IntP
