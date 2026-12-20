import DigitSums.H4P.HL.UR.CubeBox.IntMCEq4Var

/-!
# Thread stab (20 Dec): INT §5 stability for the `S⁺` weight, the per-scale core

Port of `H4/IntC_claim_stability.lean` (`claim_stability_term`, `_step`, `_chain`, `_W_one`,
`_W_two`, `_perM`) to the 4-tuple slots `(r, j, j', D)` of `MC.activeP` (G3-CORNERS §14.2).

The descendant map is exact in `S⁺` (Taylor in the argument `m x + ρ₀`):
* band shift `x ↦ x + b^{a_g} M v`: `φ⁺_{(r,j,j',D)}` gives `C(r+j'+i, i) v^i φ⁺_{(r+i, j, j', D − i a_g)}`;
* `Q`-shift `x ↦ x + b^A v`: `φ⁺_{(r,j,j',D)}` gives `C(r+j'+i, i) v^i φ⁺_{(r, j+i, j'+i, D − iA)}`;
the factor `m^i` of the inner shift `m s` joins `m^{r+j}` (`stP_alg`). Inactive descendants above the
boundary are negligible by `SepOK⁺` (`stP_sep`: the targets `d − r − j' + rμ`).

All results PROVED, standard axioms.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4 H4.Int H4.IntU
open scoped Classical

noncomputable section

/-- membership in `S⁺` from an INT slot. -/
lemma stP_mem_slotsP (ct : Ctx) {r j j' : ℕ} {D : ℤ} (h : (r, j, D) ∈ ct.slots) (hjj : j ≤ j')
    (hd : r + j' ≤ ct.d) : (r, j, j', D) ∈ MC.slotsP ct := by
  unfold MC.slotsP
  refine Finset.mem_image.mpr ⟨((r, j, D), j'), ?_, rfl⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h, Finset.mem_range.mpr (by omega)⟩, hjj, hd⟩

/-- separation for `S⁺` (port of `claim_stability_sep`, from `SepOK⁺`): a slot above its boundary
`d − r − j' + rμ` is above it by `c₀ ν`. -/
lemma stP_sep (ct : Ctx) (hd : 1 ≤ ct.d) (hB : BandsOK ct.P ct.pr ct.ν ct.bd)
    (c0 : ℝ) (l' : ℕ) (hS : SepOKPlus ct.d ct.pr.m ct.pr.E ct.pr.a0 c0 l') (hk : l' ≤ ct.pr.k)
    (ha0 : 0 ≤ ct.pr.a0) (hm1 : 1 ≤ ct.pr.m) (hν1 : 1 ≤ ct.ν)
    (hνc : ((ct.d : ℝ) + 1) < c0 * ct.ν) :
    ∀ τ ∈ MC.slotsP ct, ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d) * ct.ν ≤ τ.2.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + c0) * ct.ν ≤ τ.2.2.2 := by
  intro τ hτ hge
  obtain ⟨hτs, hjj, hrj'⟩ := MC.mem_slotsP ct hτ
  obtain ⟨hr2, _, l, hl0, hll, σ, hσ, hlo, hhi⟩ := ct.claim_eq4_slot_near hB hν1 ha0 hm1 hd hτs
  have hsep := (hS ct.pr.k hk τ.1 τ.2.1 τ.2.2.1 hr2 hjj hrj' l hl0 hll σ hσ).2
  set v : ℝ := 2 * lam ct.d * l - τ.1 * ct.pr.a0 - 0.9 * τ.2.1
    - lam ct.d * σ / (ct.pr.m : ℝ) ^ ct.pr.k with hv
  set Q : ℝ := (ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d with hQ
  have hν0 : (0 : ℝ) ≤ ct.ν := Nat.cast_nonneg _
  rcases le_abs'.mp hsep with h | h
  · exfalso
    have : (ct.ν : ℝ) * v ≤ (ct.ν : ℝ) * (Q - c0) := mul_le_mul_of_nonneg_left (by linarith) hν0
    nlinarith
  · have : (ct.ν : ℝ) * (Q + c0) ≤ (ct.ν : ℝ) * v := mul_le_mul_of_nonneg_left (by linarith) hν0
    nlinarith

lemma stP_phi_int (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) (hb : 2 ≤ ct.b)
    (τ : ℕ × ℕ × ℕ × ℤ) (x : ℤ) (M : ℕ) (hD : τ.2.2.2 ≤ 0) :
    ∃ z : ℤ, MC.phiP ct m ρ τ x M = z := by
  unfold MC.phiP
  have hbne : (ct.b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, τ.2.2.2 = -(t : ℤ) := ⟨(-τ.2.2.2).toNat, by omega⟩
  refine ⟨(M : ℤ) ^ τ.1 * (m : ℤ) ^ (τ.1 + τ.2.1) *
    (hasseDeriv (τ.1 + τ.2.2.1) ct.P).eval ((m : ℤ) * x + ρ (lab0 q)) * (ct.b : ℤ) ^ t, ?_⟩
  rw [ht, zpow_neg, zpow_natCast]
  push_cast
  field_simp

lemma stP_alg (M B P C v mm : ℝ) (hB : B ≠ 0) (r ρ e a c : ℕ) (D : ℤ) :
    M ^ r * mm ^ c * (C * P * (B ^ a * M ^ ρ * (mm * v)) ^ e) / B ^ D
      = (C * v ^ e) * (M ^ (r + ρ * e) * mm ^ (c + e) * P / B ^ (D - (e : ℤ) * a)) := by
  rw [zpow_sub₀ hB]
  have : B ^ ((e : ℤ) * a) = B ^ (a * e) := by
    rw [← zpow_natCast]; push_cast; ring_nf
  rw [this, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]
  have hBD : B ^ D ≠ 0 := zpow_ne_zero _ hB
  have hBae : B ^ (a * e) ≠ 0 := pow_ne_zero _ hB
  field_simp

/-- one Taylor term `N φ⁺_{τ'}`: integral, negligible, or controlled by the active slot `τ'`
(port of `claim_stability_term`). -/
lemma stP_term (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) (hb : 2 ≤ ct.b)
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
    (n i : ℕ) (hi : 1 ≤ i) (hn : n ≤ ct.d) (N : ℤ)
    (hN : |(N : ℝ)| ≤ 2 ^ (2 * ct.d) * ct.Xr ^ (i * ct.Δ / 10))
    (τ' : ℕ × ℕ × ℕ × ℤ) (hn' : τ'.1 + τ'.2.2.1 = n + i) (hjj : τ'.2.1 ≤ τ'.2.2.1)
    (hslot : τ'.1 + τ'.2.2.1 ≤ ct.d → 0 < τ'.2.2.2 → τ' ∈ MC.slotsP ct) :
    dist1 (N * MC.phiP ct m ρ τ' x M) ≤ 2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K) * ct.Xr ^ (-(9 * ct.Δ))
      * ct.Xr ^ (-(10 * (n : ℝ) * ct.Δ)) := by
  set X := ct.Xr with hXdef
  have hX1 : 1 ≤ X := claim_stability_Xr_ge ct hb
  have hX0 : 0 < X := by linarith
  have hRHS : 0 ≤ 2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K) * X ^ (-(9 * ct.Δ)) *
      X ^ (-(10 * (n : ℝ) * ct.Δ)) := by
    positivity
  have hN0 : 0 ≤ |(N : ℝ)| := abs_nonneg _
  obtain ⟨r', j0, j', D'⟩ := τ'
  simp only at hn' hslot hjj ⊢
  -- case 1: beyond the degree
  by_cases hdeg : ct.d < n + i
  · have : hasseDeriv (r' + j') ct.P = 0 := hasseDeriv_eq_zero_of_lt_natDegree _ _ (by
      rw [hn']; exact hdeg)
    have hphi : MC.phiP ct m ρ (r', j0, j', D') x M = 0 := by unfold MC.phiP; simp [this]
    rw [hphi, mul_zero, claim_stability_dist1_zero]; exact hRHS
  push_neg at hdeg
  -- case 2: integral
  by_cases hD : D' ≤ 0
  · obtain ⟨z, hz⟩ := stP_phi_int ct m ρ hb (r', j0, j', D') x M hD
    rw [hz, ← Int.cast_mul, claim_stability_dist1_int]; exact hRHS
  push_neg at hD
  have hτs := hslot (by omega) hD
  have hrd : r' ≤ ct.d := by omega
  have hXi : X ^ (i * ct.Δ / 10) ≤ X ^ (ct.d * ct.Δ / 10) := by
    apply Real.rpow_le_rpow_of_exponent_le hX1
    have : (i : ℝ) ≤ ct.d := by exact_mod_cast (by omega : i ≤ ct.d)
    nlinarith
  by_cases hact : (D' : ℝ) < ((ct.d : ℝ) - r' - j' + r' * mu ct.d) * ct.ν
  · -- active descendant
    have hmem : (r', j0, j', D') ∈ MC.activeP ct := by
      unfold MC.activeP; exact Finset.mem_filter.mpr ⟨hτs, hD, hact⟩
    have h1 := hgood _ hmem
    have hsig : MC.sigP ct (r', j0, j', D') = X ^ (-(10 * ((n : ℝ) + i) * ct.Δ)) := by
      unfold MC.sigP; simp only
      have : (r' : ℝ) + j' = n + i := by exact_mod_cast hn'
      rw [this]
    rw [hsig] at h1
    calc dist1 (N * MC.phiP ct m ρ (r', j0, j', D') x M)
          ≤ |(N : ℝ)| * dist1 (MC.phiP ct m ρ (r', j0, j', D') x M) :=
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
  · -- inactive: negligible by separation
    push_neg at hact
    have hbig := hsep _ hτs hact
    simp only at hbig
    have hbD := claim_stability_bpow ct hb _ _ hbig
    rw [← hXdef] at hbD
    have hEpos : 0 < X ^ ((ct.d : ℝ) - r' - j' + r' * mu ct.d + c0) := Real.rpow_pos_of_pos hX0 _
    have hphi : |MC.phiP ct m ρ (r', j0, j', D') x M| ≤ 2 ^ ct.d * K * X ^ (-c0) := by
      unfold MC.phiP; simp only
      rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, Nat.abs_cast]
      have hbpos : (0 : ℝ) < (ct.b : ℝ) ^ D' := lt_of_lt_of_le hEpos hbD
      rw [abs_of_pos hbpos, div_le_iff₀ hbpos]
      have hP := hK (r' + j') (by omega) (r' + j0) (by omega)
      have hMr := hM r' hrd
      calc (M : ℝ) ^ r' * (m : ℝ) ^ (r' + j0) *
            |(((hasseDeriv (r' + j') ct.P).eval ((m : ℤ) * x + ρ (lab0 q)) : ℤ) : ℝ)|
          = (M : ℝ) ^ r' * ((m : ℝ) ^ (r' + j0) *
            |(((hasseDeriv (r' + j') ct.P).eval ((m : ℤ) * x + ρ (lab0 q)) : ℤ) : ℝ)|) := by ring
        _ ≤ (2 ^ ct.d * X ^ (mu ct.d * r')) * (K * X ^ ((ct.d : ℝ) - ↑(r' + j'))) :=
            mul_le_mul hMr hP (by positivity) (by positivity)
        _ = 2 ^ ct.d * K * X ^ (-c0) * X ^ ((ct.d : ℝ) - r' - j' + r' * mu ct.d + c0) := by
            rw [mul_assoc (2 ^ ct.d * K), ← Real.rpow_add hX0]
            have : mu ct.d * r' + ((ct.d : ℝ) - ↑(r' + j'))
                = -c0 + ((ct.d : ℝ) - r' - j' + r' * mu ct.d + c0) := by
              push_cast; ring
            rw [← this, Real.rpow_add hX0]; ring
        _ ≤ 2 ^ ct.d * K * X ^ (-c0) * (ct.b : ℝ) ^ D' :=
            mul_le_mul_of_nonneg_left hbD (by positivity)
    have hc0 : X ^ (ct.d * ct.Δ / 10) * X ^ (-c0)
        ≤ X ^ (-(9 * ct.Δ)) * X ^ (-(10 * (n : ℝ) * ct.Δ)) := by
      rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      have : (n : ℝ) ≤ ct.d := by exact_mod_cast hn
      have : (3 : ℝ) ≤ ct.d := by exact_mod_cast hd
      nlinarith
    calc dist1 (N * MC.phiP ct m ρ (r', j0, j', D') x M)
          ≤ |(N : ℝ) * MC.phiP ct m ρ (r', j0, j', D') x M| :=
          claim_stability_dist1_le_abs _
      _ = |(N : ℝ)| * |MC.phiP ct m ρ (r', j0, j', D') x M| := abs_mul _ _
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

end

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.stP_sep
#print axioms H4P.HL.UR.DC.IntMC.stP_term
