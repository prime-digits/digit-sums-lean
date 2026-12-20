import DigitSums.H4P.HL.UR.CubeBox.IntMCStabMain

/-!
# Thread stab: `StabilityMCP` (INT §5 stability for the `S⁺` weight, `RegimeUP` form)

* `stP_Kc`, `stP_hK`: `|m^e P^{[n]}(m z + ρ₀)| ≤ K X^{d-n}` on `|z| ≤ 5X`, `m ≤ b`, `|ρ₀| ≤ X`,
  with `K = b^d (6b)^d Σ|coeff|` (after `P`, before `ν`, `m`, `ρ`);
* **`stabilityMCP_of_eq4 : Eq4MCP → StabilityMCP`** (PROVED; port of `IntU.stabilityU_holds`:
  `k ≥ ⌈1/c₀⁺⌉ + 1` gives `20 d Δ ≤ c₀⁺`, the `SepOK⁺` constant being an input of `RegimeUP`;
  offset exponent `η = min(η₄, η_mass, 1)`, so `|ρ₀| ≤ X`);
* **`stabilityMCP_of_mode : ModeMC → StabilityMCP`** (PROVED, via `eq4MCP_of_mode`).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4 H4.Int H4.IntU
open scoped Classical

/-- the constant bounding `m^e |P^{[n]}(m z + ρ₀)|` on `|z| ≤ 5X` (`m ≤ b`, `|ρ₀| ≤ X`). -/
noncomputable def stP_Kc (b : ℕ) (P : ℤ[X]) : ℝ :=
  (b : ℝ) ^ P.natDegree * ((6 * (b : ℝ)) ^ P.natDegree *
    ∑ n ∈ range (P.natDegree + 1), ∑ i ∈ range (P.natDegree + 1), |((hasseDeriv n P).coeff i : ℝ)|)

lemma stP_Kc_nonneg (b : ℕ) (P : ℤ[X]) : 0 ≤ stP_Kc b P := by
  unfold stP_Kc; positivity

lemma stP_hK (ct : Ctx) (hb : 2 ≤ ct.b) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)
    (hmb : m ≤ ct.b) (hρ : |((ρ (lab0 q) : ℤ) : ℝ)| ≤ ct.Xr) :
    ∀ z : ℤ, |(z : ℝ)| ≤ 5 * ct.Xr → ∀ n ≤ ct.d, ∀ e ≤ ct.d, (m : ℝ) ^ e *
      |(((hasseDeriv n ct.P).eval ((m : ℤ) * z + ρ (lab0 q)) : ℤ) : ℝ)|
        ≤ stP_Kc ct.b ct.P * ct.Xr ^ ((ct.d : ℝ) - n) := by
  intro z hz n hn e he
  have hX1 := claim_stability_Xr_ge ct hb
  have hdd : ct.d = ct.P.natDegree := rfl
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hm : (m : ℝ) ≤ ct.b := by exact_mod_cast hmb
  set R : ℝ := 6 * (ct.b : ℝ) * ct.Xr with hR
  have hR1 : 1 ≤ R := by rw [hR]; nlinarith
  have hzR : |((((m : ℤ) * z + ρ (lab0 q) : ℤ)) : ℝ)| ≤ R := by
    push_cast
    have h1 := abs_add_le ((m : ℝ) * z) ((ρ (lab0 q) : ℤ) : ℝ)
    rw [abs_mul, Nat.abs_cast] at h1
    have h2 : (m : ℝ) * |(z : ℝ)| ≤ ct.b * (5 * ct.Xr) :=
      mul_le_mul hm hz (abs_nonneg _) (by positivity)
    have h3 : ct.Xr ≤ ct.b * ct.Xr := by nlinarith
    rw [hR]; linarith
  have hdeg : (hasseDeriv n ct.P).natDegree ≤ ct.d - n := by
    have := natDegree_hasseDeriv_le ct.P n; rw [hdd]; exact this
  have h1 := claim_stability_eval_bound' (hasseDeriv n ct.P) (ct.d - n) hdeg _ R hR1 hzR
  have hc1 : ∑ i ∈ range (ct.d - n + 1), |((hasseDeriv n ct.P).coeff i : ℝ)|
      ≤ ∑ m ∈ range (ct.P.natDegree + 1), ∑ i ∈ range (ct.P.natDegree + 1),
          |((hasseDeriv m ct.P).coeff i : ℝ)| := by
    calc ∑ i ∈ range (ct.d - n + 1), |((hasseDeriv n ct.P).coeff i : ℝ)|
        ≤ ∑ i ∈ range (ct.P.natDegree + 1), |((hasseDeriv n ct.P).coeff i : ℝ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_succ (le_trans (Nat.sub_le _ _) (le_of_eq hdd))))
            (fun _ _ _ => abs_nonneg _)
      _ ≤ _ := Finset.single_le_sum (f := fun m => ∑ i ∈ range (ct.P.natDegree + 1),
            |((hasseDeriv m ct.P).coeff i : ℝ)|) (fun _ _ => by positivity)
            (Finset.mem_range.mpr (by rw [← hdd]; omega))
  have hp : R ^ (ct.d - n) ≤ (6 * (ct.b : ℝ)) ^ ct.P.natDegree * ct.Xr ^ ((ct.d : ℝ) - n) := by
    rw [hR, mul_pow, ← Real.rpow_natCast ct.Xr, Nat.cast_sub hn]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_right₀ (by linarith) (by rw [← hdd]; omega)
  have hme : (m : ℝ) ^ e ≤ (ct.b : ℝ) ^ ct.P.natDegree :=
    (pow_le_pow_left₀ (by positivity) hm e).trans (pow_le_pow_right₀ hb1 (by rw [← hdd]; exact he))
  have hc0 : 0 ≤ ∑ i ∈ range (ct.d - n + 1), |((hasseDeriv n ct.P).coeff i : ℝ)| := by positivity
  unfold stP_Kc
  calc (m : ℝ) ^ e * |(((hasseDeriv n ct.P).eval ((m : ℤ) * z + ρ (lab0 q)) : ℤ) : ℝ)|
      ≤ (ct.b : ℝ) ^ ct.P.natDegree * ((∑ m ∈ range (ct.P.natDegree + 1),
          ∑ i ∈ range (ct.P.natDegree + 1), |((hasseDeriv m ct.P).coeff i : ℝ)|) *
          ((6 * (ct.b : ℝ)) ^ ct.P.natDegree * ct.Xr ^ ((ct.d : ℝ) - n))) :=
        mul_le_mul hme (h1.trans (mul_le_mul hc1 hp (by positivity) (by positivity)))
          (abs_nonneg _) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **PROVED**: INT §5 stability for the `S⁺` weight (`RegimeUP` form) from the `S⁺` variance
bound (4) (port of `IntU.stabilityU_holds`; G3-CORNERS §14.2). -/
theorem stabilityMCP_of_eq4 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) (h4 : Eq4MCP b d q) :
    StabilityMCP b d q := by
  have hMa := massMCP_of_eq4 b hb d q h4
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k1, hk1⟩ := h4 m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k2, hk2⟩ := hMa m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨max (max k1 k2) (⌈1 / c0⌉₊ + 1), fun k hk hl => ?_⟩
  obtain ⟨e1, he1, H1⟩ := hk1 k (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)) hl
  obtain ⟨e2, he2, H2⟩ := hk2 k (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)) hl
  refine ⟨min e1 e2, lt_min he1 he2, fun η1 hη hη' => ?_⟩
  obtain ⟨x1, hx1, G1⟩ := H1 η1 hη (lt_of_lt_of_le hη' (min_le_left _ _))
  obtain ⟨x2, hx2, G2⟩ := H2 η1 hη (lt_of_lt_of_le hη' (min_le_right _ _))
  refine ⟨min x1 x2, lt_min hx1 hx2, fun χ hχ hχ' => ?_⟩
  have F1 := G1 χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have F2 := G2 χ hχ (lt_of_lt_of_le hχ' (min_le_right _ _))
  obtain ⟨c1, hc1, ηa, hηa, F1'⟩ := F1
  obtain ⟨cm, hcm, ηb, hηb, F2'⟩ := F2
  have hΔU : 0 < Dl d ⟨m, E, a0, k, 0, η1, χ⟩ := by
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
    have hd0' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    unfold Dl lam; positivity
  refine ⟨min (min (9 * Dl d ⟨m, E, a0, k, 0, η1, χ⟩) 0.05) cm,
    lt_min (lt_min (by positivity) (by norm_num)) hcm, min (min ηa ηb) 1,
    lt_min (lt_min hηa hηb) one_pos, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  obtain ⟨C1, hC1, ν01, hE4⟩ := F1' P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, ν02, hMs⟩ := F2' P rfl hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at hbands hE4 hMs
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  set d := P.natDegree with hdd
  have hd1 : 1 ≤ d := by omega
  have hm2 : 2 ≤ m := claim_stability_m_ge d m E hd1 hE
  have hm1 : 1 ≤ m := by omega
  have hEm : ∀ x ∈ E, x < m := hE.2.1
  have hlam : 0 < lam d := claim_stability_lam_pos d hd1
  have hmk1 : (1 : ℝ) ≤ (m : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hm1)
  have hΔ : 0 < Dl d pr := claim_stability_Dl_pos d hd1 pr hm1
  have hΔle : Dl d pr ≤ 2 * lam d := by
    unfold Dl; exact div_le_self (by positivity) hmk1
  have hΔc : 20 * (d : ℝ) * Dl d pr ≤ c0 := by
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
    have e : 20 * (d : ℝ) * Dl d pr = 0.04 / (m : ℝ) ^ k := by
      unfold Dl lam; rw [show pr.m = m from rfl, show pr.k = k from rfl]; field_simp; ring
    rw [e, div_le_iff₀ (by linarith)]
    have : 1 < c0 * k := by rwa [div_lt_iff₀' hc0] at hkc
    nlinarith
  set Δ := Dl d pr with hΔdef
  rw [show Dl d ⟨m, E, a0, k, 0, η1, χ⟩ = Δ from rfl]
  set Hn : ℕ := ⌊4 * ((d : ℝ) + CP) / Δ⌋₊ with hHndef
  set K := stP_Kc b P
  have hK0 : 0 ≤ K := stP_Kc_nonneg b P
  set Cst : ℝ := 2 ^ (2 * d) * (2 + 2 ^ d * K) with hCst
  set Nc : ℕ := (d + 1) ^ 3 * (Hn + 1) ^ d
  set T1 : ℝ := 2 * (8 ^ Nc * ((Nc : ℝ) * (((Hn : ℝ) + 1) * (d * Cst)))) with hT1
  have hT10 : 0 ≤ T1 := by positivity
  obtain ⟨νa, hνa⟩ := claim_stability_eventually b hb (9 * Δ) (by positivity) (((Hn : ℝ) + 1) * (d * Cst))
  obtain ⟨νb, hνb⟩ := claim_stability_eventually b hb 0.05 (by norm_num) (2 * ((Hn : ℝ) + 1))
  obtain ⟨νc, hνcdef⟩ : ∃ n : ℕ, n = ⌈((d : ℝ) + 1) / c0⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨T1 * (1 + Real.sqrt C1) + 2 * ((Hn : ℝ) + 2) + Cm * 2, by positivity,
    max (max (max ν1 ν01) (max ν02 1)) (max (max νa νb) νc), fun ν hν mf ρ hF u y hu hy => ?_⟩
  have hν1' : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hν)
  have hν01 : ν01 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hν)
  have hν02 : ν02 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hν)
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hν)
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hν)
  have hνb' : νb ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hν)
  have hνc' : νc ≤ ν := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hν)
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hB : BandsOK ct.P ct.pr ct.ν ct.bd := hbands ν hν1'
  set X := (b : ℝ) ^ ν with hX
  have hXr : ct.Xr = X := rfl
  have hX1 : 1 ≤ X := claim_stability_Xr_ge ct hb
  have hX0 : 0 < X := by linarith
  -- H ≤ Hn
  have hHn : ct.H ≤ Hn := by
    have h1 := claim_stability_H_bound ct.P ct.pr ct.ν ct.bd hB
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hνone
    apply Nat.le_floor
    rw [le_div_iff₀ hΔ]
    change ((bands ν).H : ℝ) * (Δ * ν / 4) ≤ d * ν + CP at h1
    have : ((bands ν).H : ℝ) * Δ / 4 * ν ≤ ((d : ℝ) + CP) * ν := by
      have hCP : (0 : ℝ) ≤ CP := by positivity
      nlinarith
    have := le_of_mul_le_mul_right this (by linarith)
    change ((bands ν).H : ℝ) * Δ ≤ 4 * ((d : ℝ) + CP)
    linarith
  have hνc0 : ((d : ℝ) + 1) < c0 * ν := by
    have h1 : ((d : ℝ) + 1) / c0 < ν := by
      have h1 := Nat.le_ceil (((d : ℝ) + 1) / c0)
      have h2 : ((⌈((d : ℝ) + 1) / c0⌉₊ + 1 : ℕ) : ℝ) ≤ ν := by rw [← hνcdef]; exact_mod_cast hνc'
      push_cast at h2; linarith
    rwa [div_lt_iff₀ hc0, mul_comm] at h1
  have hsmall : ((Hn : ℝ) + 1) * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K))
      * ct.Xr ^ (-(9 * ct.Δ))) ≤ 1 := by
    have h1 := hνa ν hνa'
    change ((Hn : ℝ) + 1) * (d * Cst * X ^ (-(9 * Δ))) ≤ 1
    rw [Real.rpow_neg hX0.le]
    have hpos : 0 < X ^ (9 * Δ) := Real.rpow_pos_of_pos hX0 _
    rw [← mul_assoc, ← mul_assoc, mul_inv_le_iff₀ hpos, one_mul]
    linarith
  have hSX : 2 * ((Hn : ℝ) + 1) * ct.Xr ^ (0.95 : ℝ) ≤ ct.Xr := by
    have h1 := hνb ν hνb'
    rw [hXr]
    calc 2 * ((Hn : ℝ) + 1) * X ^ (0.95 : ℝ) ≤ X ^ (0.05 : ℝ) * X ^ (0.95 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = X := by rw [← Real.rpow_add hX0, show (0.05 : ℝ) + 0.95 = 1 by norm_num, Real.rpow_one]
  have hFa : FamOK b ν ηa mf ρ :=
    famOK_mono (by omega) (le_trans (min_le_left _ _) (min_le_left _ _)) hF
  have hFb : FamOK b ν ηb mf ρ :=
    famOK_mono (by omega) (le_trans (min_le_left _ _) (min_le_right _ _)) hF
  have h4w := hE4 ν hν01 mf ρ hFa 4 (by simp)
  have hmass := (hMs ν hν02 mf ρ hFb).2
  have hZ4 : MC.ZP ct mf 4 ≤ MC.ZP ct mf 1 := MC.ZP_four_le ct mf hb
  have hZ1 : 1 ≤ MC.ZP ct mf 1 := MC.ZP_one_le ct mf hb
  have hρX : |((ρ (lab0 q) : ℤ) : ℝ)| ≤ ct.Xr := by
    have h1 := hF.2.2.2 (lab0 q)
    rw [Int.cast_abs] at h1
    refine h1.trans ?_
    rw [hXr]
    calc X ^ (min (min ηa ηb) 1) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (min_le_right _ _)
      _ = X := Real.rpow_one X
  have hKb := stP_hK ct hb mf ρ hF.2.1.le hρX
  have hmain := stP_main ct mf ρ hb hd hB c0 l' hs hl ha1 ha2 hEm hm1 hΔ hΔle hΔc Hn hHn hνone
    hνc0 K hK0 hKb hsmall hSX _ h4w hZ4 hZ1 _ hmass u y hu hy
  refine hmain.trans ?_
  -- final arithmetic
  rw [hXr]
  set c2 := min (min (9 * Δ) 0.05) cm
  have hc2a : c2 ≤ 9 * Δ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc2b : c2 ≤ 0.05 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc2c : c2 ≤ cm := min_le_right _ _
  have hXa : X ^ (-(9 * Δ)) ≤ X ^ (-c2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXb : X ^ (-(0.05 : ℝ)) ≤ X ^ (-c2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXc : X ^ (-cm) ≤ X ^ (-c2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXc1 : X ^ (-c1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
  have hsq : Real.sqrt (C1 * X ^ (-c1)) ≤ Real.sqrt C1 := Real.sqrt_le_sqrt (by nlinarith [Real.rpow_nonneg hX0.le (-c1)])
  have hX95 : X ^ (0.95 : ℝ) = X ^ (-(0.05 : ℝ)) * X := by
    rw [← Real.rpow_add_one hX0.ne']; norm_num
  have hX95' : 1 ≤ X ^ (0.95 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  change 2 * (8 ^ Nc * ((Nc : ℝ) * (((Hn : ℝ) + 1) * (d * Cst * X ^ (-(9 * Δ)))))) *
      (1 + Real.sqrt (C1 * X ^ (-c1))) + 2 * ((2 * (2 * ((Hn : ℝ) + 1) * X ^ (0.95 : ℝ)) + 2) / (4 * X)
        + Cm * X ^ (-cm)) ≤ (T1 * (1 + Real.sqrt C1) + 2 * ((Hn : ℝ) + 2) + Cm * 2) * X ^ (-c2)
  have e1 : 2 * (8 ^ Nc * ((Nc : ℝ) * (((Hn : ℝ) + 1) * (d * Cst * X ^ (-(9 * Δ))))))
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

/-- **PROVED** (conditional only on the open `ModeMC`): `StabilityMCP`. -/
theorem stabilityMCP_of_mode (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hmode : ModeMC b d q) : StabilityMCP b d q :=
  stabilityMCP_of_eq4 b hb d hd q (eq4MCP_of_mode b hb d hd q hmode)

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.stP_hK
#print axioms H4P.HL.UR.DC.IntMC.stabilityMCP_of_eq4
#print axioms H4P.HL.UR.DC.IntMC.stabilityMCP_of_mode
