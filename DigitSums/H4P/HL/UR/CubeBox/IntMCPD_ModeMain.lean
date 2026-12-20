import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_ModeBox

/-!
# App. G, pairs (`d ≥ 3`): `ModeMCPP` PROVED (Duet seat, 20 Dec)

Port of `claimP_eq4_g_lower`, `_g_upper`, `_pick`, `_mode_pc`, `_mode` (H4/IntPC_eq4.lean) to the
`S⁺` pair phase (index `j` replaced by `j'`, grouped coefficient `PPE.gPP`), on the shifted box
`(k₁, k₂, y = x + ρ₀, M, M')` of `IntMCPD_ModeBox.lean`. The coefficient of `M^r k_i^d y^{d−r−j'}`
is `C(d, r+j') a_d G_{r j'}(n_i)` (`ρ₀` does not enter); `|ρ₀| ≤ X^η` with `η = 1` keeps the
window corner within the inverse box (`|ρ₀| ≤ 2 xN`).
* PROVED `PPE.g_lower`, `PPE.g_upper`, `PPE.pick`, `PPE.mode_pc`;
* PROVED **`modeMCPP_holds : ModeMCPP b d q u`** (`d ≥ 3`, `κ' = min(κ, μ, u)/(4K)` with `K` from
  `inverse_box 5 (3d) 2`, offset exponent `η = 1`), hence **`eq4MCPP_holds : Eq4MCPP b d q u`**.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace PPE

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

/-- **PROVED**: `b^{D_max} G_{r j'} ∈ ℤ`, so `G ≠ 0 ⇒ |G| ≥ b^{−D_max}`. -/
theorem g_lower (hb : 2 ≤ pc.b) (m : PMC.activePP pc → ℤ) (r j : ℕ) (Dm : ℤ)
    (hD : ∀ τ : PMC.activePP pc, τ.1.1 = r → τ.1.2.2.1 = j → τ.1.2.2.2 ≤ Dm)
    (hne : gPP pc m r j ≠ 0) :
    (pc.b : ℝ) ^ (-Dm) ≤ |gPP pc m r j| := by
  have hb0 : (pc.b : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ pc.b := by exact_mod_cast hb
    linarith
  have hbpos : (0 : ℝ) < (pc.b : ℝ) ^ Dm := zpow_pos (by
    have : (2 : ℝ) ≤ pc.b := by exact_mod_cast hb
    linarith) _
  set N : ℤ := ∑ τ : PMC.activePP pc, if τ.1.1 = r ∧ τ.1.2.2.1 = j then
    m τ * (pc.b : ℤ) ^ (Dm - τ.1.2.2.2).toNat else 0 with hN
  have hcast : ((pc.b : ℝ) ^ Dm) * gPP pc m r j = (N : ℝ) := by
    rw [hN, gPP, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with hc
    · have h1 : ((Dm - τ.1.2.2.2).toNat : ℤ) = Dm - τ.1.2.2.2 :=
        Int.toNat_of_nonneg (by linarith [hD τ hc.1 hc.2])
      rw [← zpow_natCast, h1, mul_left_comm, ← zpow_add₀ hb0]
      congr 2
    · simp
  have hNne : N ≠ 0 := by
    intro h0
    apply hne
    rw [h0] at hcast
    simp only [Int.cast_zero] at hcast
    rcases mul_eq_zero.mp hcast with h | h
    · exact absurd h hbpos.ne'
    · exact h
  have h1 : (1 : ℝ) ≤ |(N : ℝ)| := by
    have : (1 : ℤ) ≤ |N| := Int.one_le_abs hNne
    exact_mod_cast this
  rw [← hcast, abs_mul, abs_of_pos hbpos] at h1
  rw [zpow_neg, inv_le_iff_one_le_mul₀ hbpos]
  linarith

/-- **PROVED**: `|G_{r j'}| ≤ |activePP| N b^{−D_min}`. -/
theorem g_upper (hb : 2 ≤ pc.b) (m : PMC.activePP pc → ℤ) (r j : ℕ) (Dl Nb : ℝ)
    (hD : ∀ τ : PMC.activePP pc, τ.1.1 = r → τ.1.2.2.1 = j → Dl ≤ (τ.1.2.2.2 : ℝ))
    (hn : ∀ τ : PMC.activePP pc, |(m τ : ℝ)| ≤ Nb) :
    |gPP pc m r j| ≤ (PMC.activePP pc).card * Nb * (pc.b : ℝ) ^ (-Dl) := by
  have hb1 : (1 : ℝ) ≤ pc.b := by
    have : (2 : ℝ) ≤ pc.b := by exact_mod_cast hb
    linarith
  unfold gPP
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hc : ∀ τ : PMC.activePP pc, |(if τ.1.1 = r ∧ τ.1.2.2.1 = j then
      (m τ : ℝ) * (pc.b : ℝ) ^ (-τ.1.2.2.2) else 0)| ≤ Nb * (pc.b : ℝ) ^ (-Dl) := by
    intro τ
    have hNb : 0 ≤ Nb := le_trans (abs_nonneg _) (hn τ)
    have hpos : 0 ≤ (pc.b : ℝ) ^ (-Dl) := Real.rpow_nonneg (by linarith) _
    split_ifs with h
    · have hb0 : (0 : ℝ) < pc.b := by linarith
      rw [abs_mul, abs_of_pos (zpow_pos hb0 _)]
      apply mul_le_mul (hn τ) _ (zpow_pos hb0 _).le hNb
      rw [← Real.rpow_intCast]
      apply Real.rpow_le_rpow_of_exponent_le hb1
      push_cast
      linarith [hD τ h.1 h.2]
    · rw [abs_zero]; positivity
  refine (Finset.sum_le_sum fun τ _ => hc τ).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

/-- **PROVED**: the label carrying a non-constant pair mode, its monomial `M^r k_i^d y^{d−r−j'}`,
and the coefficient there. -/
theorem pick (hdc : 3 ≤ pc.d) (N : ℕ)
    (n : (PMC.activePP pc → ℤ) × (PMC.activePP pc → ℤ)) (hn : n ∈ SP pc N)
    (hnz : ¬ zm2P pc n) (n' : (PMC.activePP pc → ℤ) × (PMC.activePP pc → ℤ)) :
    ∃ (vs : Fin 5 → ℕ) (m : PMC.activePP pc → ℤ) (r j : ℕ), m ∈ claimP_eq4_box N ∧
      gPP pc m r j ≠ 0 ∧ 2 ≤ r ∧ r + j ≤ pc.d ∧
      ccP pc n n' vs = AG pc (gPP pc m) (r, j, pc.d - r - j) ∧
      (∏ i, ((claimP_eq4_bL pc i : ℝ) ^ (vs i))⁻¹) =
        (((pc.K : ℝ) ^ pc.d)⁻¹ * (((pc.xN : ℝ) ^ (pc.d - r - j))⁻¹ *
          (((pc.base.Mset.card : ℝ)) ^ r)⁻¹)) ∧
      (∀ i, vs i ≤ 3 * pc.d) ∧ vs ≠ 0 := by
  have hpick : ∀ m : PMC.activePP pc → ℤ, ¬ PMC.zeroModePP pc m →
      ∃ r j, gPP pc m r j ≠ 0 ∧ 2 ≤ r ∧ r + j ≤ pc.d := by
    intro m hm
    have : ∃ r j, gPP pc m r j ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hm ((zeroModePP_iff pc m).mpr hcon)
    obtain ⟨r, j, hrj⟩ := this
    have hrj' := hrj
    unfold gPP at hrj'
    obtain ⟨τ0, _, hτ0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrj'
    have hc0 : τ0.1.1 = r ∧ τ0.1.2.2.1 = j := by
      by_contra h; exact hτ0 (if_neg h)
    have hmem := mem_activePP pc τ0.2
    rw [hc0.1, hc0.2] at hmem
    exact ⟨r, j, hrj, hmem.1, hmem.2.2⟩
  have hn12 := Finset.mem_product.mp hn
  by_cases h1 : PMC.zeroModePP pc n.1
  · have h2 : ¬ PMC.zeroModePP pc n.2 := fun h2 => hnz ⟨h1, h2⟩
    obtain ⟨r, j, hg, hr, hrj⟩ := hpick n.2 h2
    refine ⟨![0, pc.d, pc.d - r - j, r, 0], n.2, r, j, hn12.2, hg, hr, hrj,
      cc_v2 pc n n' r j hr hrj hdc, ?_, ?_, ?_⟩
    · rw [Fin.prod_univ_five]
      simp only [claimP_eq4_bL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, pow_zero,
        inv_one, one_mul, mul_one]
      ring
    · intro i; fin_cases i <;> simp <;> omega
    · intro h; have := congrFun h 1; simp at this; omega
  · obtain ⟨r, j, hg, hr, hrj⟩ := hpick n.1 h1
    refine ⟨![pc.d, 0, pc.d - r - j, r, 0], n.1, r, j, hn12.1, hg, hr, hrj,
      cc_v1 pc n n' r j hr hrj hdc, ?_, ?_, ?_⟩
    · rw [Fin.prod_univ_five]
      simp only [claimP_eq4_bL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, pow_zero,
        inv_one, one_mul, mul_one]
      ring
    · intro i; fin_cases i <;> simp <;> omega
    · intro h; have := congrFun h 0; simp at this; omega

set_option maxHeartbeats 8000000 in
/-- **PROVED**: the `S⁺` pair mode estimate at one scale (`claimP_eq4_mode_pc` with `j'`, on the
shifted box `(k₁, k₂, x + ρ₀, M, M')`). -/
theorem mode_pc (hbc : 2 ≤ pc.b) (hdc : 3 ≤ pc.d)
    (hlead : 0 < pc.P.leadingCoeff) (hK1 : 1 ≤ pc.K) (hKt : ((pc.K : ℝ)) = pc.Xr ^ pc.t)
    (κ : ℝ) (hκ : 0 < κ) (u : ℝ) (hu : 0 < u) (hKu : pc.Xr ^ u ≤ pc.K) (C0 Kx : ℝ) (hC0 : 0 < C0)
    (hKx : 0 < Kx)
    (IB : ∀ (L : Fin 5 → ℕ) (a : Fin 5 → ℤ) (T : ℝ) (c : (Fin 5 → ℕ) → ℝ),
      2 ≤ T → (∀ i, C0 * T ^ Kx ≤ L i) → (∀ i, |(a i : ℝ)| ≤ 2 * L i) →
      (∏ i, (L i : ℝ)) / T ≤
        ‖∑ x ∈ Fintype.piFinset (fun i => Finset.Ico (a i) (a i + L i)),
            Spec.e (∑ v ∈ Fintype.piFinset (fun _ : Fin 5 => Finset.range (3 * pc.d + 1)),
              c v * ∏ i, ((x i : ℝ)) ^ (v i))‖ →
      ∀ v : Fin 5 → ℕ, (∀ i, v i ≤ 3 * pc.d) → v ≠ 0 →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C0 * T ^ Kx ∧
          dist1 (q * c v) ≤ C0 * T ^ Kx * ∏ i, ((L i : ℝ) ^ (v i))⁻¹)
    (A : ℕ) (hcardA : (PMC.activePP pc).card ≤ A) (hsep : SepDPP pc κ)
    (hρ : |((ρ (lab0 q) : ℤ) : ℝ)| ≤ 2 * (pc.xN : ℝ))
    (ha : 2 ≤ pc.Xr ^ (min (min κ (mu pc.d)) u / 4 / Kx))
    (hb' : 2 * C0 + 3 ≤ pc.Xr ^ (3 * mu pc.d / 4))
    (hc' : 2 * C0 * A * (2 ^ pc.d * (pc.P.leadingCoeff : ℝ)) + 1 ≤ pc.Xr ^ (κ / 2))
    (hd' : C0 * 2 ^ pc.d + 1 ≤ pc.Xr ^ (3 * κ / 4))
    (he' : C0 ≤ pc.Xr ^ (3 * u / 4))
    (n : (PMC.activePP pc → ℤ) × (PMC.activePP pc → ℤ)) (hn : n ∈ SP pc ⌊pc.Xr ^ (κ / 4)⌋₊)
    (hnz : ¬ zm2P pc n) (n' : (PMC.activePP pc → ℤ) × (PMC.activePP pc → ℤ)) :
    ‖(((claimP_eq4_Xi pc).card : ℂ))⁻¹ * ((pc.base.Mset.card : ℂ) ^ 2)⁻¹ *
      ∑ ξ ∈ claimP_eq4_Xi pc, ∑ m ∈ pc.base.Mset, ∑ m' ∈ pc.base.Mset,
        Spec.e (PhiP pc ρ n ξ m - PhiP pc ρ n' ξ m')‖
      ≤ pc.Xr ^ (-(min (min κ (mu pc.d)) u / 4 / Kx)) := by
  set d := pc.d with hdd
  have hd3' : 3 ≤ d := hdc
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd3'
  have hμ : 0 < mu d := by unfold mu lam; split_ifs <;> positivity
  have hμ1 : mu d ≤ 1 := by
    unfold mu lam; split_ifs
    · norm_num
    · rw [div_le_one (by positivity)]; nlinarith
  set m4 : ℝ := min (min κ (mu d)) u / 4 with hm4
  have hm40 : 0 < m4 := by positivity
  have hm4κ : m4 ≤ κ / 4 := by
    rw [hm4]; linarith [min_le_left (min κ (mu d)) u, min_le_left κ (mu d)]
  have hm4μ : m4 ≤ mu d / 4 := by
    rw [hm4]; linarith [min_le_left (min κ (mu d)) u, min_le_right κ (mu d)]
  have hm4u : m4 ≤ u / 4 := by rw [hm4]; linarith [min_le_right (min κ (mu d)) u]
  have hlead' : (0 : ℝ) < (pc.P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  set Bd : ℝ := 2 ^ d * (pc.P.leadingCoeff : ℝ) with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  set X := pc.Xr with hXdef
  have hXb : X = (pc.b : ℝ) ^ pc.ν := rfl
  have hX1 : 1 ≤ X := pc.base.claim_eq4_Xr_ge_one hbc
  have hX0 : 0 < X := by linarith
  have hdP : pc.P.natDegree = d := rfl
  -- the monomial
  obtain ⟨vs, m, r, j, hmbox, hgne, hr2, hrj0, hccv, hprodv, hvs, hvs0⟩ :=
    pick pc hdc ⌊X ^ (κ / 4)⌋₊ n hn hnz n'
  set s := d - r - j with hs
  have hsR : (s : ℝ) = (d : ℝ) - r - j := by
    rw [hs, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  set θ := AG pc (gPP pc m) (r, j, s) with hθ
  have hθe : θ = gPP pc m r j * ((d.choose (r + j) : ℕ) : ℝ) *
      (pc.P.leadingCoeff : ℝ) := by
    rw [hθ, AG]
    simp only
    have e : s + (r + j) = d := by omega
    rw [e, Polynomial.leadingCoeff, hdP]
    ring
  have hch1 : (1 : ℝ) ≤ ((d.choose (r + j) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hrj0).ne'
  have hch2 : ((d.choose (r + j) : ℕ) : ℝ) ≤ 2 ^ d := by
    exact_mod_cast Nat.choose_le_two_pow d (r + j)
  have hlead1 : (1 : ℝ) ≤ (pc.P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  set t := pc.t with ht
  -- lower bound for |g|
  set Dm : ℤ := ⌊((s : ℝ) + r * mu d + d * t - κ) * pc.ν⌋ with hDm
  have hDle : ∀ τ : PMC.activePP pc, τ.1.1 = r → τ.1.2.2.1 = j → τ.1.2.2.2 ≤ Dm := by
    intro τ h1 h2
    have := (hsep τ.1 τ.2).2
    rw [h1, h2] at this
    apply Int.le_floor.mpr
    have e : ((pc.d : ℝ) - r - j + r * mu pc.d + pc.d * pc.t - κ) =
        ((s : ℝ) + r * mu d + d * t - κ) := by rw [hsR]
    rw [e] at this
    exact_mod_cast this
  have hglow := g_lower pc hbc m r j Dm hDle hgne
  have hb1 : (1 : ℝ) ≤ pc.b := by exact_mod_cast (by omega : 1 ≤ pc.b)
  have hbDm : X ^ (-((s : ℝ) + r * mu d + d * t - κ)) ≤ (pc.b : ℝ) ^ (-Dm) := by
    rw [hXb, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0:ℝ) ≤ pc.b), ← Real.rpow_intCast]
    apply Real.rpow_le_rpow_of_exponent_le hb1
    have := Int.floor_le (((s : ℝ) + r * mu d + d * t - κ) * pc.ν)
    push_cast
    linarith
  have hθlow : X ^ (-((s : ℝ) + r * mu d + d * t - κ)) ≤ |θ| := by
    rw [hθe, abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < ((d.choose (r + j) : ℕ) : ℝ)),
      abs_of_pos hlead']
    calc X ^ (-((s : ℝ) + r * mu d + d * t - κ)) ≤ |gPP pc m r j| := hbDm.trans hglow
      _ ≤ |gPP pc m r j| * ((d.choose (r + j) : ℕ) : ℝ) * (pc.P.leadingCoeff : ℝ) := by
        have h := abs_nonneg (gPP pc m r j)
        nlinarith [mul_le_mul hch1 hlead1 zero_le_one (by linarith)]
  -- upper bound for |g|
  set N := ⌊X ^ (κ / 4)⌋₊ with hN
  have hnb : ∀ τ : PMC.activePP pc, |(m τ : ℝ)| ≤ X ^ (κ / 4) := by
    intro τ
    have h := claimP_eq4_mem_box hmbox τ
    have h' : |m τ| ≤ (N : ℤ) := abs_le.mpr ⟨h.1, h.2⟩
    have h'' : |(m τ : ℝ)| ≤ (N : ℝ) := by exact_mod_cast h'
    exact h''.trans (Nat.floor_le (Real.rpow_nonneg hX0.le _))
  have hgup := g_upper pc hbc m r j (κ * pc.ν) (X ^ (κ / 4))
    (fun τ h1 h2 => (hsep τ.1 τ.2).1) hnb
  have hbκ : (pc.b : ℝ) ^ (-(κ * pc.ν)) = X ^ (-κ) := by
    rw [hXb, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0:ℝ) ≤ pc.b)]; ring_nf
  rw [hbκ] at hgup
  have hcardR : ((PMC.activePP pc).card : ℝ) ≤ A := by exact_mod_cast hcardA
  have hθup : |θ| ≤ A * X ^ (κ / 4) * X ^ (-κ) * Bd := by
    rw [hθe, abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < ((d.choose (r + j) : ℕ) : ℝ)),
      abs_of_pos hlead', hBd]
    have h1 : |gPP pc m r j| ≤ A * X ^ (κ / 4) * X ^ (-κ) :=
      hgup.trans (by gcongr)
    have h0 := abs_nonneg (gPP pc m r j)
    calc |gPP pc m r j| * ((d.choose (r + j) : ℕ) : ℝ) * (pc.P.leadingCoeff : ℝ)
        ≤ (A * X ^ (κ / 4) * X ^ (-κ)) * 2 ^ d * (pc.P.leadingCoeff : ℝ) := by gcongr
      _ = _ := by ring
  -- the box data
  set y := X ^ mu d with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hX1 hμ.le
  have hyb : 2 * C0 + 3 ≤ X ^ (3 * mu d / 4) := hb'
  have hy34 : X ^ (3 * mu d / 4) ≤ y := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  set L1 := pc.base.Mset.card with hL1
  have hMd : pc.base.d = d := rfl
  have hMX : pc.base.Xr = X := rfl
  have hL1y' : y - 1 ≤ (L1 : ℝ) := by
    rw [hL1]
    unfold Ctx.Mset
    rw [Nat.card_Icc]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ pc.base.Xr ^ mu pc.base.d by
      rw [hMX]; positivity)
    have hfloor := Nat.lt_floor_add_one (2 * pc.base.Xr ^ mu pc.base.d)
    have hle : ⌈pc.base.Xr ^ mu pc.base.d⌉₊ ≤ ⌊2 * pc.base.Xr ^ mu pc.base.d⌋₊ + 1 := by
      have := pc.base.claim_eq4_Mset_nonempty hbc
      unfold Ctx.Mset at this
      rw [Finset.nonempty_Icc] at this; omega
    rw [Nat.cast_sub hle]
    push_cast
    have : pc.base.Xr ^ mu pc.base.d = y := rfl
    rw [this] at hceil hfloor ⊢
    linarith
  have hy3 : 3 ≤ y := by linarith
  have hL1y : y / 2 ≤ (L1 : ℝ) := by linarith
  set p0 := claimP_eq4_p0 pc with hp0
  have hp0L : (p0 : ℝ) ≤ 2 * L1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
    have e : (p0 : ℝ) = (⌈y⌉₊ : ℝ) := rfl
    linarith
  -- T
  set T := X ^ (m4 / Kx) with hT
  have hT2 : 2 ≤ T := ha
  have hTK : T ^ Kx = X ^ m4 := by
    rw [hT, ← Real.rpow_mul hX0.le, div_mul_cancel₀ _ hKx.ne']
  have hXm4 : X ^ m4 ≤ X ^ (mu d / 4) := Real.rpow_le_rpow_of_exponent_le hX1 hm4μ
  have hCTy : C0 * T ^ Kx ≤ y / 2 := by
    rw [hTK]
    have e : y = X ^ (mu d / 4) * X ^ (3 * mu d / 4) := by
      rw [hy, ← Real.rpow_add hX0]; ring_nf
    have hq : 0 ≤ X ^ (mu d / 4) := Real.rpow_nonneg hX0.le _
    nlinarith
  have hyX : y ≤ X := by
    calc y = X ^ mu d := rfl
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hμ1
      _ = X := Real.rpow_one X
  have hXn : X ≤ (pc.xN : ℝ) := by
    have : X = (pc.Xn : ℝ) := by rw [hXb]; unfold PCtx.Xn; push_cast; rfl
    rw [this]; unfold PCtx.xN; push_cast
    have : (2 : ℝ) ≤ pc.b := by exact_mod_cast hbc
    have : (0 : ℝ) ≤ pc.Xn := Nat.cast_nonneg _
    nlinarith
  have hCTK : C0 * T ^ Kx ≤ pc.K := by
    rw [hTK]
    have h1 : X ^ m4 ≤ X ^ (u / 4) := Real.rpow_le_rpow_of_exponent_le hX1 hm4u
    have e : X ^ u = X ^ (3 * u / 4) * X ^ (u / 4) := by
      rw [← Real.rpow_add hX0]; ring_nf
    have h2 : 0 ≤ X ^ m4 := Real.rpow_nonneg hX0.le _
    have h3 : C0 * X ^ m4 ≤ X ^ (3 * u / 4) * X ^ (u / 4) :=
      mul_le_mul he' h1 h2 (Real.rpow_nonneg hX0.le _)
    linarith
  have hCTL1 : C0 * T ^ Kx ≤ L1 := by linarith
  have hCTL0 : C0 * T ^ Kx ≤ (pc.xN : ℝ) := by linarith
  -- the contradiction
  by_contra hcon
  push_neg at hcon
  set S := ∑ ξ ∈ claimP_eq4_Xi pc, ∑ m ∈ pc.base.Mset, ∑ m' ∈ pc.base.Mset,
        Spec.e (PhiP pc ρ n ξ m - PhiP pc ρ n' ξ m') with hSdef
  have hL1pos : (0 : ℝ) < L1 := by linarith
  have hKpos : (0 : ℝ) < pc.K := by exact_mod_cast hK1
  have hxNpos : (0 : ℝ) < pc.xN := by linarith
  have hcardXi : ((claimP_eq4_Xi pc).card : ℝ) = (pc.K : ℝ) * ((pc.K : ℝ) * (pc.xN : ℝ)) := by
    unfold claimP_eq4_Xi
    rw [Finset.card_product, Finset.card_product, claimP_eq4_kbox_card, Finset.card_range]
    push_cast; ring
  have hnormS : ‖(((claimP_eq4_Xi pc).card : ℂ))⁻¹ * ((L1 : ℂ) ^ 2)⁻¹ * S‖
      = ‖S‖ / (((claimP_eq4_Xi pc).card : ℝ) * (L1 : ℝ) ^ 2) := by
    rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast]
    field_simp
  rw [hnormS, lt_div_iff₀ (by rw [hcardXi]; positivity)] at hcon
  have hS : (∏ i, ((claimP_eq4_bL pc i : ℕ) : ℝ)) / T ≤ ‖S‖ := by
    rw [Fin.prod_univ_five]
    simp only [claimP_eq4_bL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    have hTi : T⁻¹ = X ^ (-(m4 / Kx)) := by rw [hT, Real.rpow_neg hX0.le]
    rw [div_eq_mul_inv, hTi]
    rw [hcardXi] at hcon
    nlinarith
  rw [hSdef, box5 pc ρ n n'] at hS
  obtain ⟨q, hq1, hqb, hqd⟩ := IB (claimP_eq4_bL pc) (baP pc ρ) T (ccP pc n n')
    hT2
    (by intro i; fin_cases i <;> simp [claimP_eq4_bL] <;> linarith)
    (by
      intro i; fin_cases i <;> simp [baP, claimP_eq4_bL] <;> first | linarith | exact hp0L | exact hρ | simpa using hρ)
    hS vs hvs hvs0
  rw [hccv, hprodv] at hqd
  -- |q θ| ≤ 1/2
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqθ : |(q : ℝ) * θ| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < q)]
    have hqb' : (q : ℝ) ≤ C0 * X ^ (κ / 4) := by
      rw [hTK] at hqb
      exact hqb.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX1 hm4κ) hC0.le)
    have hprod : X ^ (κ / 4) * (X ^ (κ / 4) * X ^ (-κ)) = (X ^ (κ / 2))⁻¹ := by
      rw [← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_neg hX0.le]; ring_nf
    have hc2 := hc'
    have hxk : 0 < X ^ (κ / 2) := Real.rpow_pos_of_pos hX0 _
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    calc (q : ℝ) * |θ| ≤ (C0 * X ^ (κ / 4)) * (A * X ^ (κ / 4) * X ^ (-κ) * Bd) :=
          mul_le_mul hqb' hθup (abs_nonneg _) (by positivity)
      _ = C0 * A * Bd * (X ^ (κ / 4) * (X ^ (κ / 4) * X ^ (-κ))) := by ring
      _ = C0 * A * Bd / X ^ (κ / 2) := by rw [hprod]; ring
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hxk (by norm_num)]
          nlinarith [mul_nonneg (mul_nonneg hC0.le hA0) hBd0]
  have hqd2 : |(q : ℝ) * θ| ≤ C0 * T ^ Kx * (((pc.K : ℝ) ^ d)⁻¹ * (((pc.xN : ℝ) ^ s)⁻¹ *
      ((L1 : ℝ) ^ r)⁻¹)) := by
    have h := ib_dist1_eq_abs ((q : ℝ) * θ) hqθ
    rw [← h]
    exact hqd
  have hθq : |θ| ≤ |(q : ℝ) * θ| := by
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < q)]
    nlinarith [abs_nonneg θ]
  have hnum := claim_eq4_numeric X (pc.xN : ℝ) (L1 : ℝ) C0 κ (mu d) (T ^ Kx) s r hX1 hXn
    hL1y hC0.le (by
      have h2r : (2 : ℝ) ^ r ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
      have := hd'
      nlinarith [hC0.le])
    (by rw [hTK]; exact Real.rpow_le_rpow_of_exponent_le hX1 hm4κ)
    (by rw [hTK]; positivity)
  have hKd : ((pc.K : ℝ) ^ d)⁻¹ = X ^ (-(d * t)) := by
    rw [hKt, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le, Real.rpow_neg hX0.le, mul_comm]
  have hfin : C0 * T ^ Kx * (((pc.K : ℝ) ^ d)⁻¹ * (((pc.xN : ℝ) ^ s)⁻¹ * ((L1 : ℝ) ^ r)⁻¹))
      < X ^ (-((s : ℝ) + r * mu d + d * t - κ)) := by
    have e1 : C0 * T ^ Kx * (((pc.K : ℝ) ^ d)⁻¹ * (((pc.xN : ℝ) ^ s)⁻¹ * ((L1 : ℝ) ^ r)⁻¹))
        = (C0 * T ^ Kx * (((pc.xN : ℝ) ^ s)⁻¹ * ((L1 : ℝ) ^ r)⁻¹)) * X ^ (-(d * t)) := by
      rw [← hKd]; ring
    have e2 : X ^ (-((s : ℝ) + r * mu d + d * t - κ)) =
        X ^ (-((s : ℝ) + r * mu d - κ)) * X ^ (-(d * t)) := by
      rw [← Real.rpow_add hX0]; ring_nf
    rw [e1, e2]
    exact mul_lt_mul_of_pos_right hnum (Real.rpow_pos_of_pos hX0 _)
  linarith [hθlow, hθq, hqd2, hfin]

end PPE

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.PPE.g_lower
#print axioms H4P.HL.UR.DC.IntMCPD.PPE.g_upper
#print axioms H4P.HL.UR.DC.IntMCPD.PPE.pick
#print axioms H4P.HL.UR.DC.IntMCPD.PPE.mode_pc
