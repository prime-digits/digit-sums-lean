import DigitSums.H4P.HL.UR.CubeBox.IntMCCauchyC

/-!
# `CauchyStepMC` over `RegimeUP`: PROVED (G3-CORNERS §5, INT (6) per label on the `S⁺` support)

`CauchyStepMCP` is `CauchyStepMC` (`IntMCHighE`: `MC.CSAt` for every label, `c40` and `η` before
`P`) over the regime `RegimeUP` (input `SepOK⁺`, G3-CORNERS §13). The `RegimeU` form is not the
right target: the small case of the family (6) needs the `SepOK⁺` targets `d − r − j' + rμ`
(`j' > j`), which `SepOK` does not give.

**`cauchyStepMCP_holds : CauchyStepMCP b d q`** (PROVED, no hypotheses): the proofs of
`H4.IntU.eq6U_holds` and `cauchyU_holds`, with
* (6) for the label context `labCtx ct m ρ ι` from `MC.eq6Lab` (the family expansion with the
  extra letter `δ = ρ ι − ρ₀`, `MC.coreF`), on the support of `W⁺`;
* the Cauchy step from `cauchy_step_gen` with the support predicate `W⁺ ≠ 0`;
* the family exponent `η = Δ/40` (G3-CORNERS §5 asks `η ≤ Δ/20`): then `|δ| ≤ 2X^{Δ/40} ≤ X^{Δ/10}`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4 H4.Int H4.IntU
open scoped Classical

/-- `CauchyStepMC` over `RegimeUP`. -/
def CauchyStepMCP (b d q : ℕ) : Prop :=
  RegimeUP d (fun pr => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 → ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ ι : Fin q → Bool,
        MC.CSAt (cts ν) m ρ ι c4))

theorem cauchyStepMCP_of (b d q : ℕ) (h : CauchyStepMC b d q) : CauchyStepMCP b d q :=
  regimeUP_of_U h

set_option maxHeartbeats 8000000 in
/-- **`CauchyStepMCP` PROVED.** -/
theorem cauchyStepMCP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) :
    CauchyStepMCP b d q := by
  intro mm E hE a0 c0 l' ha1 ha2 hc0 hs
  have hm2 : 2 ≤ mm := claim_eq6_m_ge d mm E hd hE
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlam : 0 < lam d := by unfold lam; positivity
  have hd3' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam1 : lam d ≤ 1 / 3000 := by
    unfold lam
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set K : ℝ := 2 * lam d * ((d : ℝ) + 15) / c0 with hK
  refine ⟨⌈K⌉₊, fun k hk hl' => ?_⟩
  have hmR : (2 : ℝ) ≤ mm := by exact_mod_cast hm2
  have hmk : (0 : ℝ) < (mm : ℝ) ^ k := by positivity
  set Δ0 : ℝ := 2 * lam d / (mm : ℝ) ^ k with hΔ0
  have hΔ0pos : 0 < Δ0 := by positivity
  have hΔ0le : Δ0 ≤ 1 := by
    rw [hΔ0, div_le_one hmk]
    have : (1 : ℝ) ≤ (mm : ℝ) ^ k := one_le_pow₀ (by linarith)
    linarith
  have hkK : K < (mm : ℝ) ^ k := by
    have h1 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ k ≤ (mm : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hmR k
    have h3 : K ≤ (k : ℝ) := (Nat.le_ceil K).trans (by exact_mod_cast hk)
    linarith
  have hgap : (d : ℝ) * Δ0 / 10 + 15 * Δ0 < c0 := by
    have h1 : 2 * lam d * ((d : ℝ) + 15) < (mm : ℝ) ^ k * c0 := (div_lt_iff₀ hc0).1 hkK
    have h2 : Δ0 * ((d : ℝ) + 15) < c0 := by
      rw [hΔ0, div_mul_eq_mul_div, div_lt_iff₀ hmk]
      linarith
    have h3 : (d : ℝ) * Δ0 ≥ 0 := by positivity
    nlinarith
  refine ⟨Δ0 / 20, by positivity, fun η1 hη1pos hη1lt => ?_⟩
  refine ⟨1, one_pos, fun χ hχpos hχlt => ?_⟩
  have hχ1 : χ ≤ 1 := hχlt.le
  set C0 : ℕ := ⌈4 * ((d : ℝ) + 1) / Δ0⌉₊ with hC0
  set c40 : ℝ := χ ^ (2 * C0 + 1) * η1 / 2 with hc40
  have hc40pos : 0 < c40 := by positivity
  refine ⟨c40, hc40pos, fun c4 hc4 hc4lt => ?_⟩
  refine ⟨Δ0 / 40, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hB _hCPM
  subst hPd
  dsimp (config := { zeta := false }) only [withCP] at hB ⊢
  set pr : Prm := ⟨mm, E, a0, k, CP, η1, χ⟩ with hpr
  have hDl : Dl P.natDegree pr = Δ0 := rfl
  have hΔ : 0 < Dl P.natDegree pr := hΔ0pos
  set KPv : ℝ := claim_eq6_KP P * (2 * (b : ℝ)) ^ P.natDegree * (b : ℝ) ^ P.natDegree with hKPv
  have hKPv0 : 0 ≤ KPv := by have := claim_eq6_KP_nonneg P; positivity
  set K0 : ℝ := (P.natDegree : ℝ) * ((P.natDegree : ℝ) * (((C0 : ℝ) + 2) ^ P.natDegree)) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  set K1 : ℝ := K0 * P.natDegree with hK1
  set K2 : ℝ := K0 * P.natDegree * 2 ^ P.natDegree * KPv with hK2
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
    (4 * ((P.natDegree * P.natDegree ^ (C0 + 1) : ℕ) : ℝ)) hc4
  obtain ⟨n2, hn2⟩ := claim_cauchy_step_large b hb Δ0 4 hΔ0pos
  obtain ⟨n3, hn3⟩ := claim_cauchy_step_large b hb (Δ0 / 20) 2 (by positivity)
  obtain ⟨n4, hn4⟩ := claim_cauchy_step_large b hb (Δ0 / 40) 2 (by positivity)
  refine ⟨max (max ν1 (max CP 1)) (max (max νa νb) (max νc (max (max n1 n2) (max n3 n4)))),
    fun ν hν m ρ hF ι => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνr : max (max νa νb) (max νc (max (max n1 n2) (max n3 n4))) ≤ ν :=
    le_trans (le_max_right _ _) hν
  have hνa' : νa ≤ ν := by omega
  have hνb' : νb ≤ ν := by omega
  have hνc' : νc ≤ ν := by omega
  have hνn1 : n1 ≤ ν := by omega
  have hνn2 : n2 ≤ ν := by omega
  have hνn3 : n3 ≤ ν := by omega
  have hνn4 : n4 ≤ ν := by omega
  have hband := hB ν hν1
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hH : ct.H ≤ C0 := claim_eq6_Hbound P pr ν (bands ν) hνone hνCP hΔ hband
  have hex := fun i : Fin (bands ν).H => (hband.2.2.2.2 i i.2).2.2.2.2
  choose ll hll0 hll1 ee hee ee' hee' hpe hae using hex
  have hppos : ∀ i : Fin (bands ν).H, 0 < (bands ν).p i := by
    intro i
    obtain ⟨hl1, _, hl3, _⟩ := hband.2.2.2.2 i i.2
    have h1 : (0 : ℝ) < Dl P.natDegree pr * ν / 4 := by
      have : (0 : ℝ) < ν := by exact_mod_cast hνone
      positivity
    have h2 : (bands ν).bot i < (bands ν).top i := by
      exact_mod_cast (by linarith : ((bands ν).bot i : ℝ) < (bands ν).top i)
    omega
  have hy : claim_eq6_Hyps ct c0 l' :=
    { hd3 := hd, hb := hb, hν := hνone, hc0 := hc0, hSep := sepOK_of_plus hs, hk := hl',
      ha1 := ha1, hνc := hνc ν hνc', hΔ := hΔ, hm := hE.1, ll := ll, ee := ee, ee' := ee',
      hll := fun i => ⟨hll0 i, hll1 i⟩, hee := hee, hee' := hee', hp := hpe, ha := hae,
      hppos := hppos }
  -- the final inequality of (6)
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hBF : (ct.d : ℝ) * ((ct.d : ℝ) * (((C0 : ℝ) + 2) ^ ct.d * MC.BF ct c0)) =
      K1 * X ^ (-(19.8 * Δ0)) + K2 * (X ^ ((P.natDegree : ℝ) * Δ0 / 10) * X ^ (-c0)) := by
    show (P.natDegree : ℝ) * ((P.natDegree : ℝ) * (((C0 : ℝ) + 2) ^ P.natDegree *
      ((P.natDegree : ℝ) * X ^ (-(19.8 * Δ0)) + (P.natDegree : ℝ) * 2 ^ P.natDegree * KPv *
        (X ^ ((P.natDegree : ℝ) * Δ0 / 10) * X ^ (-c0))))) = _
    rw [hK1, hK2, hK0]; ring
  have hfin : (ct.d : ℝ) * ((ct.d : ℝ) * (((C0 : ℝ) + 2) ^ ct.d * MC.BF ct c0))
      ≤ ct.Xr ^ (-(15 * ct.Δ)) := by
    rw [hBF]
    exact claim_eq6_final X Δ0 c0 K1 K2 P.natDegree hX1 hΔ0pos hK1p hK2p (hνa ν hνa')
      (hνb ν hνb')
  -- the offsets
  obtain ⟨hm1, hmb, -, hρ⟩ := hF
  have hX40 : X ^ (Δ0 / 40) ≤ X := by
    calc X ^ (Δ0 / 40) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one X
  have hρ0 : |(ρ (lab0 q) : ℝ)| ≤ ct.Xr := by
    have := hρ (lab0 q)
    push_cast at this
    exact this.trans hX40
  have h2 := hn4 ν hνn4
  have hδ : |((ρ ι - ρ (lab0 q) : ℤ) : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10) := by
    have e1 := hρ ι
    have e2 := hρ (lab0 q)
    push_cast at e1 e2 ⊢
    have hpos : 0 ≤ X ^ (Δ0 / 40) := by positivity
    calc |(ρ ι : ℝ) - ρ (lab0 q)| ≤ |(ρ ι : ℝ)| + |(ρ (lab0 q) : ℝ)| := abs_sub _ _
      _ ≤ X ^ (Δ0 / 40) + X ^ (Δ0 / 40) := add_le_add e1 e2
      _ ≤ X ^ (Δ0 / 40) * X ^ (Δ0 / 40) := by nlinarith
      _ = X ^ (Δ0 / 20) := by rw [← Real.rpow_add hX0]; ring_nf
      _ ≤ X ^ (Δ0 / 10) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have E6 := MC.eq6Lab ct m ρ c0 l' hy hs hm1 hmb.le hρ0 ι hδ C0 hH hfin
  -- the Cauchy step for the label context
  have hN : (MC.labCtx ct m ρ ι).P.natDegree = P.natDegree := MC.labD ct m ρ hm1 ι
  have hLΔ : (MC.labCtx ct m ρ ι).Δ = Δ0 := MC.labΔ ct m ρ hm1 ι
  have hBO : BandsOK (MC.labCtx ct m ρ ι).P (MC.labCtx ct m ρ ι).pr (MC.labCtx ct m ρ ι).ν
      (MC.labCtx ct m ρ ι).bd := by
    unfold BandsOK; rw [hN]; exact hband
  have hHν : (MC.labCtx ct m ρ ι).H ≤ C0 := hH
  have hc40le : c40 ≤ η1 / 2 := by
    have : χ ^ (2 * C0 + 1) ≤ 1 := pow_le_one₀ hχpos.le hχ1
    rw [hc40]; nlinarith
  have G := cauchy_step_gen (MC.labCtx ct m ρ ι) (fun x M => MC.WP ct m ρ 1 x M ≠ 0) hb
    (by rw [hN]; omega) c4 hc4 hBO (by rw [hLΔ]; exact hΔ0pos) hη1pos
    (by rw [hLΔ]; exact hη1lt.le) hχpos hχ1
    (by
      intro h
      show 2 * c4 ≤ χ * (χ ^ (2 * (h : ℕ)) * η1)
      have hhC : (h : ℕ) ≤ C0 := le_trans (Nat.le_of_lt h.isLt) hHν
      have h1 : χ ^ (2 * C0 + 1) ≤ χ ^ (2 * (h : ℕ) + 1) :=
        pow_le_pow_of_le_one hχpos.le hχ1 (by omega)
      have : χ * (χ ^ (2 * (h : ℕ)) * η1) = χ ^ (2 * (h : ℕ) + 1) * η1 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right h1 hη1pos.le
      rw [hc40] at hc4lt
      linarith)
    (by rw [hLΔ]; linarith)
    (by
      have hd' : (MC.labCtx ct m ρ ι).d = P.natDegree := hN
      rw [hd']
      have hd1 : 1 ≤ P.natDegree := by omega
      have hKmono : (P.natDegree * P.natDegree ^ ((MC.labCtx ct m ρ ι).H + 1) : ℕ) ≤
          P.natDegree * P.natDegree ^ (C0 + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd1 (by omega))
      have hKR : (((P.natDegree * P.natDegree ^ ((MC.labCtx ct m ρ ι).H + 1) : ℕ)) : ℝ) ≤
          ((P.natDegree * P.natDegree ^ (C0 + 1) : ℕ) : ℝ) := by exact_mod_cast hKmono
      have := hn1 ν hνn1
      show _ ≤ X ^ c4
      linarith)
    (by rw [hLΔ]; exact hn2 ν hνn2)
    (by rw [hLΔ]; exact hn3 ν hνn3) E6
  -- read it in the `CSAt` form
  unfold MC.CSAt
  intro x hx0 hx4 M hM hW hh lo hi hlo hhi hw1 hw2 v hv uh huh ul hul y hy0 Δt hΔt hmon hguard
  have hM' : M ∈ (MC.labCtx ct m ρ ι).Mset := by rw [MC.labMset ct m ρ hm1]; exact hM
  have hv' : ∀ i, (|v i| : ℝ) ≤ (((MC.labCtx ct m ρ ι).b : ℝ) ^ (MC.labCtx ct m ρ ι).ν) ^
      ((MC.labCtx ct m ρ ι).Δ / 20) := by rw [hLΔ]; exact hv
  have huh' : (|uh| : ℝ) ≤ (((MC.labCtx ct m ρ ι).b : ℝ) ^ (MC.labCtx ct m ρ ι).ν) ^
      ((MC.labCtx ct m ρ ι).Δ / 20) := by rw [hLΔ]; exact huh
  have := G x hx0 hx4 M hM' hW hh lo hi hlo hhi hw1 hw2 v hv' uh huh' ul hul y hy0 Δt hΔt hmon
    (by rw [MC.labEval]; exact hguard)
  simp only [MC.labEval] at this
  exact this

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.cauchyStepMCP_of
#print axioms H4P.HL.UR.DC.IntMC.cauchyStepMCP_holds
