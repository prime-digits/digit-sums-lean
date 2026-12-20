import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_CStepOne

/-!
# App. G, pairs (`d ≥ 3`): `CauchyStepMCPP` PROVED

**`cauchyStepMCPP_holds : CauchyStepMCPP b d q u`** (`d ≥ 3`, `0 < u`): the proofs of the public
`eq6PU_holds`/`cauchyPU_holds` over `PRegimeUP` (`SepOK⁺` as input), with `csAtPP_one` at each
scale: regime threshold `k0 = ⌈2λ_d(d+15)/c₀⌉`, `η₀ = Δ/20`, `χ₀ = 1`,
`c40 = χ^{2H_max+1}η₁/2` with `H_max = ⌈4(3d+2)/Δ⌉` (`Δ = 2λ_d/m^k`), offset exponent `η = Δ/40`
(so `|ρ ι − ρ₀| ≤ 2X^{Δ/40} ≤ X^{Δ/10}` and `|ρ₀| ≤ X`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

set_option maxHeartbeats 8000000 in
/-- **`CauchyStepMCPP` PROVED** (`d ≥ 3`, `0 < u`). -/
theorem cauchyStepMCPP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd3 : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) : CauchyStepMCPP b d q u := by
  intro m E hE a0 c0 l' ha hc0
  have hm2 : 2 ≤ m := claim_stability_m_ge d m E (by omega) hE
  have hm1 : 1 ≤ m := by omega
  have hlam : 0 < lam d := claim_stability_lam_pos d (by omega)
  set KK : ℝ := 2 * lam d * ((d : ℝ) + 15) / c0 with hKK
  refine ⟨⌈KK⌉₊, fun k hk hl' => ?_⟩
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hmk : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  set Δ0 : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔ0
  have hΔ0pos : 0 < Δ0 := by positivity
  have hkK : KK < (m : ℝ) ^ k := by
    have h1 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ k ≤ (m : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hmR k
    have h3 : KK ≤ (k : ℝ) := (Nat.le_ceil KK).trans (by exact_mod_cast hk)
    linarith
  have hgap : (d : ℝ) * Δ0 / 10 + 15 * Δ0 < c0 := by
    have h1 : 2 * lam d * ((d : ℝ) + 15) < (m : ℝ) ^ k * c0 := (div_lt_iff₀ hc0).1 hkK
    have h2 : Δ0 * ((d : ℝ) + 15) < c0 := by
      rw [hΔ0, div_mul_eq_mul_div, div_lt_iff₀ hmk]
      linarith
    have h3 : (d : ℝ) * Δ0 ≥ 0 := by positivity
    nlinarith
  refine ⟨Δ0 / 20, by positivity, fun η1 hη1pos hη1lt => ?_⟩
  refine ⟨1, one_pos, fun χ hχpos hχlt => ?_⟩
  have hχ1 : χ ≤ 1 := hχlt.le
  set Hmax : ℕ := ⌈4 * (3 * (d : ℝ) + 2) / Δ0⌉₊ with hHmax
  set c40 : ℝ := χ ^ (2 * Hmax + 1) * η1 / 2 with hc40
  have hc40pos : 0 < c40 := by positivity
  refine ⟨c40, hc40pos, fun c4 hc4 hc4lt => ?_⟩
  refine ⟨Δ0 / 40, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : 3 ≤ P.natDegree := hd3
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  have hc40le : c40 ≤ η1 / 2 := by
    have : χ ^ (2 * Hmax + 1) ≤ 1 := pow_le_one₀ hχpos.le hχ1
    rw [hc40]; nlinarith
  -- the band count before `P`
  have hHb : ∀ ν, ν1 ≤ ν → CP + 1 ≤ ν → ∀ K, Kok b u ν K → (bands ν K).H ≤ Hmax := by
    intro ν hν hCPν K hK
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν K hK
    have hDl : Dl P.natDegree ((pwithCP ⟨m, E, a0, k, 0, η1, χ⟩ CP).at b ν K) = Δ0 := rfl
    rw [hDl] at hlen
    have tele : ∀ n, n < (bands ν K).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν K).top h : ℝ) - (bands ν K).bot h) = (bands ν K).top n - (bands ν K).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν K).H - 1) (by omega)
    rw [show (bands ν K).H - 1 + 1 = (bands ν K).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν K).H,
        Δ0 * ν / 4 ≤ ((bands ν K).top h : ℝ) - (bands ν K).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast (by omega : 1 ≤ ν)
    have hCPr : (CP : ℝ) + 1 ≤ ν := by exact_mod_cast hCPν
    obtain ⟨ht0, ht2⟩ := tv_bounds hb (by omega) (Kok_one_le hb hu hK) hK.2
    have hceil : ((⌈(P.natDegree : ℝ) * (1 + tv b ν K) * ν⌉₊ : ℕ) : ℝ)
        ≤ (P.natDegree : ℝ) * (1 + tv b ν K) * ν + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have htv : (P.natDegree : ℝ) * (1 + tv b ν K) * ν ≤ 3 * (P.natDegree : ℝ) * ν := by
      have : (1 + tv b ν K) ≤ 3 := by linarith
      have h0 : (0 : ℝ) ≤ P.natDegree * ν := by positivity
      nlinarith
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    unfold topP at hcn
    push_cast at hcn hA hceil
    have hCPe : ((((pwithCP ⟨m, E, a0, k, 0, η1, χ⟩ CP).at b ν K).CP : ℕ) : ℝ) = CP := rfl
    rw [hCPe] at hcn
    have key : ((bands ν K).H : ℝ) * (Δ0 * ν) ≤ 4 * ((3 * (P.natDegree : ℝ) + 2) * ν) := by
      nlinarith
    have hle : ((bands ν K).H : ℝ) ≤ 4 * (3 * (P.natDegree : ℝ) + 2) / Δ0 := by
      rw [le_div_iff₀ hΔ0pos]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  -- the constants of the final inequality of (6)
  set Kl : ℝ := claimP_stability_Kl P (6 * b) with hKldef
  have hKl0 : 0 ≤ Kl := claimP_stability_Kl_nonneg P _ (by positivity)
  set K0 : ℝ := (P.natDegree : ℝ) * ((P.natDegree : ℝ) * (((Hmax : ℝ) + 2) ^ P.natDegree))
    with hK0
  have hK00 : 0 ≤ K0 := by positivity
  set K1 : ℝ := K0 * P.natDegree with hK1
  set K2 : ℝ := K0 * P.natDegree * 2 ^ P.natDegree * Kl with hK2
  have hK1p : 0 ≤ K1 := by positivity
  have hK2p : 0 ≤ K2 := by positivity
  obtain ⟨νa, hνa⟩ := claim_eq6_tend b hb (4.8 * Δ0) (by positivity) (2 * K1)
  obtain ⟨νb, hνb⟩ := claim_eq6_tend b hb (c0 - (P.natDegree : ℝ) * Δ0 / 10 - 15 * Δ0)
    (by linarith) (2 * K2)
  obtain ⟨νc, hνc⟩ : ∃ νc : ℕ, ∀ ν : ℕ, νc ≤ ν → ((P.natDegree : ℝ) + 1) < c0 * ν := by
    refine ⟨⌈((P.natDegree : ℝ) + 1) / c0⌉₊ + 1, fun ν hν => ?_⟩
    have h1 : ((P.natDegree : ℝ) + 1) / c0 ≤ ⌈((P.natDegree : ℝ) + 1) / c0⌉₊ := Nat.le_ceil _
    have h2 : (⌈((P.natDegree : ℝ) + 1) / c0⌉₊ : ℝ) + 1 ≤ ν := by exact_mod_cast hν
    have := (div_le_iff₀ hc0).1 h1
    nlinarith
  obtain ⟨n1, hn1⟩ := claim_cauchy_step_large b hb c4
    (4 * ((P.natDegree * P.natDegree ^ (Hmax + 1) : ℕ) : ℝ)) hc4
  obtain ⟨n2, hn2⟩ := claim_cauchy_step_large b hb Δ0 4 hΔ0pos
  obtain ⟨n3, hn3⟩ := claim_cauchy_step_large b hb (Δ0 / 20) 2 (by positivity)
  obtain ⟨n4, hn4⟩ := claim_cauchy_step_large b hb (Δ0 / 40) 2 (by positivity)
  refine ⟨max (max ν1 (CP + 1)) (max (max νa νb) (max νc (max (max n1 n2) (max n3 n4)))),
    fun ν hν K hK ρ hρ k1 hk1 k2 hk2 lb => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP + 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνr : max (max νa νb) (max νc (max (max n1 n2) (max n3 n4))) ≤ ν :=
    le_trans (le_max_right _ _) hν
  have hνa' : νa ≤ ν := by omega
  have hνb' : νb ≤ ν := by omega
  have hνc' : νc ≤ ν := by omega
  have hνn1 : n1 ≤ ν := by omega
  have hνn2 : n2 ≤ ν := by omega
  have hνn3 : n3 ≤ ν := by omega
  have hνn4 : n4 ≤ ν := by omega
  have hνone : 1 ≤ ν := by omega
  set pc : PCtx := ⟨b, P, (pwithCP ⟨m, E, a0, k, 0, η1, χ⟩ CP).at b ν K, ν, K, bands ν K⟩
    with hpc
  have hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd := hbands ν hν1 K hK
  have hKone : 1 ≤ K := Kok_one_le hb hu hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone hKone hK.2
  obtain ⟨ha1, ha2, hS⟩ := ha (tv b ν K) ht0 ht2
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hXr : pc.Xr = X := rfl
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXne : X ≠ 1 := by rw [hX]; exact ne_of_gt (one_lt_pow₀ hb1 (by omega))
  have hKX : (pc.K : ℝ) = pc.Xr ^ pc.t := by
    change (K : ℝ) = X ^ (Real.logb X K)
    rw [Real.rpow_logb hX0 hXne (by exact_mod_cast hKone)]
  have hΔe : pc.base.Δ = Δ0 := rfl
  have hHν : pc.base.H ≤ Hmax := hHb ν hν1 hνCP K hK
  -- offsets
  have hX40 : X ^ (Δ0 / 40) ≤ X := by
    calc X ^ (Δ0 / 40) ≤ X ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hX1
          have : Δ0 ≤ 1 := by
            rw [hΔ0, div_le_one hmk]
            have h1 : (1 : ℝ) ≤ (m : ℝ) ^ k := one_le_pow₀ (by linarith)
            have h2 : 2 * lam P.natDegree ≤ 1 := by
              unfold lam
              have : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
              have h3 : 1 / (1000 * (P.natDegree : ℝ)) ≤ 1 / 2 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
              linarith
            linarith
          linarith
      _ = X := Real.rpow_one X
  have hρ0 : |((ρ (lab0 q) : ℤ) : ℝ)| ≤ pc.Xr := by
    have h1 := hρ.2 (lab0 q)
    rw [Int.cast_abs] at h1
    exact h1.trans hX40
  have h2X := hn4 ν hνn4
  have hδ : ∀ ι : Fin q → Bool,
      |(((ρ ι - ρ (lab0 q) : ℤ)) : ℝ)| ≤ pc.Xr ^ (pc.base.Δ / 10) := by
    intro ι
    rw [hXr, hΔe]
    have e1 := hρ.2 ι
    have e2 := hρ.2 (lab0 q)
    rw [Int.cast_abs] at e1 e2
    push_cast
    have hpos : 0 ≤ X ^ (Δ0 / 40) := by positivity
    calc |(ρ ι : ℝ) - ρ (lab0 q)| ≤ |(ρ ι : ℝ)| + |(ρ (lab0 q) : ℝ)| := abs_sub _ _
      _ ≤ X ^ (Δ0 / 40) + X ^ (Δ0 / 40) := add_le_add e1 e2
      _ ≤ X ^ (Δ0 / 40) * X ^ (Δ0 / 40) := by nlinarith
      _ = X ^ (Δ0 / 20) := by rw [← Real.rpow_add hX0]; ring_nf
      _ ≤ X ^ (Δ0 / 10) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  -- the final inequality of (6)
  have hfin : (pc.d : ℝ) * ((pc.d : ℝ) * (((Hmax : ℝ) + 2) ^ pc.d *
      claimP_eq6_B pc.base c0 (claimP_stability_Kl pc.P (6 * pc.b)))) ≤
        pc.Xr ^ (-(15 * pc.base.Δ)) := by
    have heq : (pc.d : ℝ) * ((pc.d : ℝ) * (((Hmax : ℝ) + 2) ^ pc.d *
        claimP_eq6_B pc.base c0 (claimP_stability_Kl pc.P (6 * pc.b)))) =
        K1 * X ^ (-(19.8 * Δ0)) +
          K2 * (X ^ ((P.natDegree : ℝ) * Δ0 / 10) * X ^ (-c0)) := by
      unfold claimP_eq6_B
      show (P.natDegree : ℝ) * ((P.natDegree : ℝ) * (((Hmax : ℝ) + 2) ^ P.natDegree *
        ((P.natDegree : ℝ) * X ^ (-(19.8 * Δ0)) + (P.natDegree : ℝ) * 2 ^ P.natDegree * Kl *
          (X ^ ((P.natDegree : ℝ) * Δ0 / 10) * X ^ (-c0))))) = _
      rw [hK1, hK2, hK0]; ring
    rw [heq, hXr, hΔe]
    exact claim_eq6_final X Δ0 c0 K1 K2 P.natDegree hX1 hΔ0pos hK1p hK2p (hνa ν hνa')
      (hνb ν hνb')
  -- the band facts of the word step
  have hBP : ∀ h : Fin pc.base.H, pc.bd.top h ≤ pc.bd.p h ∧
      (pc.bd.p h : ℝ) ≤ pc.bd.bot h + 4 * pc.base.Δ * pc.ν := by
    intro h
    obtain ⟨-, -, -, -, hall⟩ := hB
    obtain ⟨-, -, htp, hpb, -⟩ := hall h.val h.isLt
    exact ⟨htp, hpb⟩
  have hc4w : ∀ h : Fin pc.base.H, 2 * c4 ≤ pc.pr.χ * pc.base.η h := by
    intro h
    show 2 * c4 ≤ χ * (χ ^ (2 * (h : ℕ)) * η1)
    have hhC : (h : ℕ) ≤ Hmax := le_trans (Nat.le_of_lt h.isLt) hHν
    have h1 : χ ^ (2 * Hmax + 1) ≤ χ ^ (2 * (h : ℕ) + 1) :=
      pow_le_pow_of_le_one hχpos.le hχ1 (by omega)
    have : χ * (χ ^ (2 * (h : ℕ)) * η1) = χ ^ (2 * (h : ℕ) + 1) * η1 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right h1 hη1pos.le
    rw [hc40] at hc4lt
    linarith
  have hl1 : 4 * ((pc.d * pc.d ^ (pc.base.H + 1) : ℕ) : ℝ) ≤ ((pc.b : ℝ) ^ pc.ν) ^ c4 := by
    show 4 * ((P.natDegree * P.natDegree ^ ((bands ν K).H + 1) : ℕ) : ℝ) ≤ X ^ c4
    have hd0 : 1 ≤ P.natDegree := by omega
    have hHν' : (bands ν K).H ≤ Hmax := hHν
    have hKmono : (P.natDegree * P.natDegree ^ ((bands ν K).H + 1) : ℕ) ≤
        P.natDegree * P.natDegree ^ (Hmax + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd0 (by omega))
    have hKR : (((P.natDegree * P.natDegree ^ ((bands ν K).H + 1) : ℕ)) : ℝ) ≤
        ((P.natDegree * P.natDegree ^ (Hmax + 1) : ℕ) : ℝ) := by exact_mod_cast hKmono
    have := hn1 ν hνn1
    linarith
  exact CSP.csAtPP_one pc ρ hb hd hB ht0 hKX c0 hc0 l' hS hl' ha1 hm1 hνone (hνc ν hνc') hρ0 hδ
    Hmax hHν hfin c4 hc4 hBP hΔ0pos hη1pos (by show η1 ≤ Δ0 / 20; linarith) hχpos hχ1 hc4w
    (by show c4 ≤ 10 * Δ0; linarith) hl1 (hn2 ν hνn2) (hn3 ν hνn3) k1 k2 hk1 hk2 lb

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.cauchyStepMCPP_holds
