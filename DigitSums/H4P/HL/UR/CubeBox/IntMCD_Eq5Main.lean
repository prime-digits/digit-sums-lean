import DigitSums.H4P.HL.UR.CubeBox.IntMCD_Eq5

/-!
# Duet D (20 Dec): `Eq5MCP` PROVED — assembly

* `eq5_at` (PROVED): INT (5) for `P̂` against `W⁺/Z⁺` at one scale, from `eq5_fourier`,
  `cf_window` and the abstract mode bound `eq5_mode_abs`;
* **`eq5MCP_holds : Eq5MCP b d q`** (PROVED): the `RegimeUP` wrapper (as `eq4MCP_of_mode`): `τ₀`
  from `eq5_mode_abs` (before everything), `c₁ = min(1/40, τ₀/2)`, `k` with `Cρ⁺ 10^{-k} ≤ c₁`
  (`countP`), `η₀ = c₁/10` (so `10 η₁ < c₁`), offset exponent `η = 1/(100 d)`; after `P`: the
  card bound `A`, `|c'| ≤ KcP`, the thresholds in `ν`. `SepOK⁺` is not used.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4 H4.Int H4.IntU
open scoped Classical

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **PROVED**: INT (5) for `P̂` against `W⁺/Z⁺` at one scale, from the per-scale inputs
(mass exponent `≤ c₁`, widths `≤ 1/2`, the abstract mode bound, the size of `X`). -/
theorem eq5_at (ct : Ctx) (hb : 2 ≤ ct.b) (hd : 3 ≤ ct.d) (hlead : 0 < ct.P.leadingCoeff)
    (hE : HaightOK ct.P.natDegree ct.pr.m ct.pr.E) (ha1 : lam ct.P.natDegree ≤ ct.pr.a0)
    (ha2 : ct.pr.a0 ≤ 2 * lam ct.P.natDegree) (hB : BandsOK ct.P ct.pr ct.ν ct.bd)
    (A : ℕ) (hA : (IntMC.MC.activeP ct).card ≤ A) (c1 τ0 : ℝ) (hc10 : 0 < c1)
    (hc1a : c1 ≤ 1 / 40) (hc1b : c1 ≤ τ0 / 2)
    (hexp : ∑ τ ∈ IntMC.MC.activeP ct, 10 * ((τ.1 : ℝ) + τ.2.2.1) * ct.Δ ≤ c1)
    (hσ : ∀ τ : IntMC.MC.activeP ct, 1 * IntMC.MC.sigP ct τ.1 ≤ 1 / 2)
    (Hm : ∀ bB : ℝ, 0 < bB →
      bB ≤ ct.Xr ^ (1 / 2 : ℝ) → (ct.d = 3 → bB ≤ ct.Xr ^ (1 / 20 : ℝ)) →
      ct.Xr ^ (1 / 20 : ℝ) ≤ ct.b * bB →
      ∀ cf : ℕ → ℕ → ℝ, 1 / (2 * bB) ≤ |cf (ct.d - 3) 2| →
        |cf (ct.d - 3) 2| ≤ (KcP ct + 1) * ct.Xr ^ (12 / 1000 : ℝ) / bB →
        ‖∑ x ∈ Finset.range (4 * ct.b ^ ct.ν), ∑ M ∈ MsetN ct.b ct.d ct.ν,
            Spec.e (∑ i ∈ Finset.range (ct.d + 1), ∑ l ∈ Finset.range (ct.d + 1),
              cf i l * (x : ℝ) ^ i * (M : ℝ) ^ l)‖
          ≤ ((4 * ct.b ^ ct.ν : ℕ) : ℝ) * ((MsetN ct.b ct.d ct.ν).card : ℝ) * ct.Xr ^ (-τ0))
    (hbig : 2 * K2P ct A ≤ ct.Xr ^ (288 / 1000 : ℝ))
    (mf : ℕ) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)
    (hF : FamOK ct.b ct.ν (1 / (100 * (ct.d : ℝ))) mf ρ)
    (h : ℕ) (hh : h < ct.H) (v : ℤ) (hv0 : v ≠ 0) (hv : (|v| : ℝ) ≤ ct.Xr ^ (0.01 : ℝ)) :
    ‖∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        ((IntMC.MC.jwP ct mf ρ x M : ℝ) : ℂ) *
        Spec.e (v * (ct.q h M : ℝ) ^ 2 *
          (((hasseDeriv 2 (derivative (IntMC.MC.labCtx ct mf ρ (lab0 q)).P)).eval (x : ℤ) : ℤ) : ℝ)
            / (ct.b : ℝ) ^ ct.B)‖ ≤ ((A : ℝ) + 1) * ct.Xr ^ (-c1) := by
  have hmf1 : 1 ≤ mf := hF.1
  have hmf : mf ≠ 0 := by omega
  set X : ℝ := ct.Xr with hXdef
  have hX1 : 1 ≤ X := ct.claim_eq4_Xr_ge_one hb
  have hX0 : 0 < X := by linarith
  set N : ℕ := ⌊X ^ (1 / 10 : ℝ)⌋₊ with hN
  have hNle : (N : ℝ) ≤ X ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
  have hNlt : X ^ (1 / 10 : ℝ) ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  obtain ⟨hBhalf, hB3, hBlow⟩ := bB_facts ct.b hb ct.d ct.ν
  have hρ0 : |((ρ (lab0 q) : ℤ) : ℝ)| ≤ ct.Xr ^ (1 / (100 * (ct.d : ℝ))) := by
    have := hF.2.2.2 (lab0 q)
    rw [Int.cast_abs] at this
    exact this
  set ψ : ℤ → ℕ → ℝ := fun x M => (v : ℝ) * (ct.q h M : ℝ) ^ 2 *
    (((hasseDeriv 2 (derivative (IntMC.MC.labCtx ct mf ρ (lab0 q)).P)).eval x : ℤ) : ℝ) /
      (ct.b : ℝ) ^ ct.B with hψ
  have hmode : ∀ n ∈ IntMC.MC.boxP ct N,
      ‖∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
          Spec.e (IntMC.MC.PhiM ct mf ρ n x M + ψ x M)‖
        ≤ ((4 * ct.Xn : ℕ) : ℝ) * (ct.Mset.card : ℝ) * X ^ (-τ0) := by
    intro n hn
    have hnb : ∀ τ, |(n τ : ℝ)| ≤ X ^ (1 / 10 : ℝ) := by
      intro τ
      have := Fintype.mem_piFinset.1 hn τ
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 this
      have : |n τ| ≤ (N : ℤ) := abs_le.2 ⟨h1, h2⟩
      have : (|n τ| : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    obtain ⟨hlo, hhi⟩ := cf_window ct mf hb hd hmf1 hF.2.1.le hE ha1 ha2 hB hlead
      (ρ (lab0 q)) hρ0 A hA n hnb h hh v hv0 hv hbig
    have hsum : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
          Spec.e (IntMC.MC.PhiM ct mf ρ n x M + ψ x M)
        = ∑ x ∈ Finset.range (4 * ct.b ^ ct.ν), ∑ M ∈ MsetN ct.b ct.d ct.ν,
            Spec.e (∑ i ∈ Finset.range (ct.d + 1), ∑ l ∈ Finset.range (ct.d + 1),
              cfP ct mf (ρ (lab0 q)) n h v i l * (x : ℝ) ^ i * (M : ℝ) ^ l) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
      rw [hψ, phaseP_poly ct mf hmf (by omega) ρ n h v (x : ℤ) M]
      push_cast
      rfl
    rw [hsum]
    exact Hm _ (by positivity) hBhalf hB3 hBlow _ hlo hhi
  have hcore := eq5_fourier ct mf ρ hmf hb N hσ ψ (X ^ (-τ0)) (by positivity) hmode
  refine hcore.trans ?_
  have hmass0 : 0 ≤ IntMC.MC.massP ct 1 :=
    Finset.prod_nonneg fun τ _ => (inv_pos.mpr (mul_pos one_pos
      (IntMC.MC.sigP_pos ct hb τ.1))).le
  have hmass : IntMC.MC.massP ct 1 ≤ X ^ c1 := by
    refine (IntMC.MC.massP_le ct hb 1 le_rfl).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 hexp
  have hε : IntMC.MC.massP ct 1 - IntMC.MC.tmassP ct 1 N
      ≤ (A : ℝ) * IntMC.MC.massP ct 1 ^ 3 / ((N : ℝ) + 1) := by
    refine (IntMC.MC.epsP_le ct hb 1 le_rfl hσ N).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hA
  have hp3 : IntMC.MC.massP ct 1 ^ 3 ≤ X ^ (3 * c1) := by
    calc IntMC.MC.massP ct 1 ^ 3 ≤ (X ^ c1) ^ 3 := pow_le_pow_left₀ hmass0 hmass 3
      _ = X ^ (3 * c1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num; ring_nf
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hT1 : (A : ℝ) * IntMC.MC.massP ct 1 ^ 3 / ((N : ℝ) + 1) ≤ (A : ℝ) * X ^ (-c1) := by
    rw [div_le_iff₀ (by positivity)]
    have e : X ^ (-c1) * X ^ (1 / 10 : ℝ) = X ^ (1 / 10 - c1) := by
      rw [← Real.rpow_add hX0]; ring_nf
    have h3 : X ^ (3 * c1) ≤ X ^ (-c1) * X ^ (1 / 10 : ℝ) := by
      rw [e]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    calc (A : ℝ) * IntMC.MC.massP ct 1 ^ 3 ≤ (A : ℝ) * (X ^ (-c1) * X ^ (1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hp3.trans h3) hA0
      _ ≤ (A : ℝ) * X ^ (-c1) * ((N : ℝ) + 1) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hNlt (by positivity)
  have hT2 : IntMC.MC.massP ct 1 * X ^ (-τ0) ≤ X ^ (-c1) := by
    calc IntMC.MC.massP ct 1 * X ^ (-τ0) ≤ X ^ c1 * X ^ (-τ0) :=
          mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = X ^ (c1 - τ0) := by rw [← Real.rpow_add hX0]; ring_nf
      _ ≤ X ^ (-c1) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hfin : (A : ℝ) * X ^ (-c1) + X ^ (-c1) = ((A : ℝ) + 1) * X ^ (-c1) := by ring
  linarith

set_option maxHeartbeats 4000000 in
/-- **PROVED**: `Eq5MCP` (INT (5) for `P̂ = P(m · + ρ₀)` under `W⁺/Z⁺`, `RegimeUP` form);
`c₁ = min(1/40, τ₀/2)` after `k`, before `η₁`; offset exponent `η = 1/(100 d)`. -/
theorem eq5MCP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) : Eq5MCP b d q := by
  obtain ⟨τ0, hτ0, Hmode⟩ := eq5_mode_abs b hb d hd
  set c1 : ℝ := min (1 / 40) (τ0 / 2) with hc1
  have hc10 : 0 < c1 := lt_min (by norm_num) (by positivity)
  have hc1a : c1 ≤ 1 / 40 := min_le_left _ _
  have hc1b : c1 ≤ τ0 / 2 := min_le_right _ _
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨Cρ, hCρ, Hcount⟩ := countP b hb d hd m E hE a0 ha1 ha2
  obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one (show 0 < c1 / (Cρ + 1) by positivity)
    (show (1 / 10 : ℝ) < 1 by norm_num)
  refine ⟨max k1 1, fun k hk hl => ⟨c1 / 10, by positivity, fun η1 h1 h2 =>
    ⟨1, one_pos, fun χ _ _ => ?_⟩⟩⟩
  refine ⟨c1, hc10, by show 10 * η1 < c1; linarith, 1 / (100 * (d : ℝ)), by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hk1' : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hρk : Cρ * (1 / 10 : ℝ) ^ k ≤ c1 := by
    have h1 : (1 / 10 : ℝ) ^ k ≤ (1 / 10) ^ k1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_left _ _) hk)
    have h2 : (1 / 10 : ℝ) ^ k1 * (Cρ + 1) < c1 := by
      rwa [lt_div_iff₀ (by positivity)] at hk1
    have h3 : (0 : ℝ) ≤ (1 / 10) ^ k := by positivity
    nlinarith
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  obtain ⟨ν2, hcnt⟩ := Hcount P rfl CP k hk1' η1 χ ν1 bands hbands
  have hm1 : 1 ≤ m := hE.1
  have hΔ0 : 0 < Dl P.natDegree pr := by
    unfold Dl lam
    have : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
    have : (1 : ℝ) ≤ (pr.m : ℝ) := by exact_mod_cast hm1
    positivity
  set A : ℕ := ⌈Cρ / (20 * Dl P.natDegree pr)⌉₊ with hA
  have hcard : ∀ ν, ν2 ≤ ν → (IntMC.MC.activeP (claim_eq4_ct b P pr bands ν)).card ≤ A := by
    intro ν hν
    have hsum := hcnt ν hν
    set ct := claim_eq4_ct b P pr bands ν
    have hΔ : ct.Δ = Dl P.natDegree pr := rfl
    have hlow := Finset.card_nsmul_le_sum (IntMC.MC.activeP ct)
      (fun τ => 10 * ((τ.1 : ℝ) + τ.2.2.1) * ct.Δ) (20 * Dl P.natDegree pr) (fun τ hτ => by
        have := (IntMC.MC.mem_activeP ct hτ).1
        have h2 : (2 : ℝ) ≤ τ.1 := by exact_mod_cast this
        have h3 : (0 : ℝ) ≤ τ.2.2.1 := Nat.cast_nonneg _
        rw [hΔ]; nlinarith)
    rw [nsmul_eq_mul] at hlow
    have hp : (1 / 10 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc : ((IntMC.MC.activeP ct).card : ℝ) ≤ Cρ / (20 * Dl P.natDegree pr) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast hc.trans (Nat.le_ceil _)
  -- constants after `P` (they do not depend on `ν`)
  set ct0 : Ctx := claim_eq4_ct b P pr bands 0 with hct0
  have hKc0 : 0 ≤ KcP ct0 := by
    have hl : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlead
    unfold KcP
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hl.le) (by positivity))
      (by positivity)
  obtain ⟨νm, Hm⟩ := Hmode (KcP ct0 + 1) (by linarith)
  obtain ⟨ν6, H6⟩ := claim_eq5_large b hb (288 / 1000) (by norm_num) (2 * K2P ct0 A)
  -- smallness of the tent widths
  set qq : ℝ := (b : ℝ) ^ (-(20 * Dl P.natDegree pr)) with hq
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hq0 : 0 ≤ qq := Real.rpow_nonneg (by linarith) _
  have hq1 : qq < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb1 (by linarith)
  obtain ⟨ν5, hν5⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 8 by norm_num) hq1
  refine ⟨(A : ℝ) + 1, by positivity,
    max (max (max ν1 ν2) (max νm ν5)) ν6, fun ν hν mf ρ hF h hh v hv0 hv => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hν)
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hν)
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hν)
  have hν5' : ν5 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hν)
  have hν6 : ν6 ≤ ν := le_trans (le_max_right _ _) hν
  have hσ : ∀ τ : IntMC.MC.activeP (claim_eq4_ct b P pr bands ν),
      1 * IntMC.MC.sigP (claim_eq4_ct b P pr bands ν) τ.1 ≤ 1 / 2 := by
    set ct := claim_eq4_ct b P pr bands ν
    have hX1 := ct.claim_eq4_Xr_ge_one hb
    intro τ
    have h2 : (2 : ℝ) ≤ τ.1.1 := by exact_mod_cast (IntMC.MC.mem_activeP ct τ.2).1
    have h3 : (0 : ℝ) ≤ τ.1.2.2.1 := Nat.cast_nonneg _
    have hle : IntMC.MC.sigP ct τ.1 ≤ ct.Xr ^ (-(20 * Dl P.natDegree pr)) := by
      unfold IntMC.MC.sigP
      apply Real.rpow_le_rpow_of_exponent_le hX1
      have : ct.Δ = Dl P.natDegree pr := rfl
      rw [this]; nlinarith
    have hXq : ct.Xr ^ (-(20 * Dl P.natDegree pr)) = qq ^ ν := by
      show ((b : ℝ) ^ ν) ^ (-(20 * Dl P.natDegree pr)) = _
      rw [hq, ← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_natCast (b : ℝ) ν,
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), mul_comm]
    have hqν : qq ^ ν ≤ qq ^ ν5 := pow_le_pow_of_le_one hq0 hq1.le hν5'
    have hs0 := (IntMC.MC.sigP_pos ct hb τ.1).le
    nlinarith
  exact eq5_at (claim_eq4_ct b P pr bands ν) hb hd hlead hE ha1 ha2 (hbands ν hν1) A
    (hcard ν hν2) c1 τ0 hc10 hc1a hc1b ((hcnt ν hν2).trans hρk) hσ
    (fun bB hbB0 h1 h2 h3 cf hlo hhi => Hm ν hνm bB hbB0 h1 h2 h3 cf hlo hhi)
    (H6 ν hν6) mf ρ hF h hh v hv0 hv

end

end H4P.HL.UR.DC.IntMCD

#print axioms H4P.HL.UR.DC.IntMCD.eq5_at
#print axioms H4P.HL.UR.DC.IntMCD.eq5MCP_holds
