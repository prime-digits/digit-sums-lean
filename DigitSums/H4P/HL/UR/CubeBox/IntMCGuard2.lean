import DigitSums.H4P.HL.UR.CubeBox.IntMCGuard2A
import DigitSums.H4P.HL.UR.CubeBox.IntMCHighG

/-!
# `GuardMC` over `RegimeUP`: PROVED from the `S⁺` mass and stability (G3-CORNERS §6 ¶3)

`GuardMCP` is `GuardMC` (`IntMCHighE`) over the regime `RegimeUP` (input `SepOK⁺`, G3-CORNERS §13).
It is proved from `MassMCP` and `StabilityMCP` (the `S⁺` mass and stability: other threads' nodes,
taken as hypotheses), exactly as `H4.IntU.guardU_holds` is proved from `massU_holds` and
`stabilityU_holds`, label by label:

* the law `jwP` moves to the copy `x + pos` at the cost of the `W⁺` stability (`StabilityMCP`),
  the shift is undone, and the `x`-marginal of `jwP` is uniform up to the `W⁺` mass error
  (`MassMCP`) (`guard_mainG`);
* the uniform count is `guard_countF` for the label polynomial `P(m x + ρ ι)`, of degree `d` with
  leading coefficient `a_d m^d ∈ (0, a_d b^d]` (G3-CORNERS §6: "INT's arc bound applies to each").

The union over labels is not needed in this form: `GuardMC` is stated per label (the union costs
the factor `K` downstream, in `IntMCHighG`).

* **`guardMCP_of_parts : MassMCP → StabilityMCP → GuardMCP`** (PROVED);
* `guardMCP_of : GuardMC → GuardMCP` (lift).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4 H4.Int H4.IntU
open scoped Classical

/-- `GuardMC` over `RegimeUP`. -/
def GuardMCP (b d q : ℕ) : Prop :=
  RegimeUP d (fun pr => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 → ∃ c : ℝ, 0 < c ∧
    ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ ι : Fin q → Bool, ∀ l : ℕ, (1.79 : ℝ) * ν ≤ l →
        (l : ℝ) + (cts ν).wd ((cts ν).H - 1) ≤ P.natDegree * ν + (cts ν).pr.CP →
        ∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M *
          ((((cts ν).ubox ×ˢ Finset.range (cts ν).Y).filter (fun uy =>
            H4.dist1 (((P.eval ((m : ℤ) * (cts ν).pos x M uy.1 uy.2 + ρ ι) : ℤ) : ℝ) / (b : ℝ) ^ l)
              ≤ ((b : ℝ) ^ ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin (cts ν).H, ((cts ν).R h : ℝ)) * (cts ν).Y)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

theorem guardMCP_of (b d q : ℕ) (h : GuardMC b d q) : GuardMCP b d q := regimeUP_of_U h

/-- the label polynomial `P(m x + ρ)`: degree `d`, leading coefficient `a_d m^d`. -/
theorem labPoly_facts (P : ℤ[X]) (m : ℕ) (r : ℤ) (hm : 1 ≤ m) :
    (P.comp (Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C r)).natDegree = P.natDegree ∧
    (P.comp (Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C r)).leadingCoeff =
      P.leadingCoeff * (m : ℤ) ^ P.natDegree := by
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  refine ⟨by rw [natDegree_comp, natDegree_linear hm0, mul_one], ?_⟩
  rw [leadingCoeff_comp (by rw [natDegree_linear hm0]; norm_num), leadingCoeff_linear hm0]

set_option maxHeartbeats 4000000 in
/-- **`GuardMCP` PROVED** from the `S⁺` mass and stability. -/
theorem guardMCP_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hMa : MassMCP b d q) (hSt : StabilityMCP b d q) : GuardMCP b d q := by
  have hms := regimeUP_and hMa hSt
  intro mm E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := hms mm E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  have hm1 : (1 : ℝ) ≤ mm := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set Δk : ℝ := 2 * lam d / (mm : ℝ) ^ k with hΔk
  have hΔk0 : 0 < Δk := by rw [hΔk]; unfold lam; positivity
  refine ⟨min η0 (min (1 / 2) (Δk / 10)), lt_min hη0 (lt_min (by norm_num) (by positivity)),
    fun η1 hη1 hη1' => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1 (lt_of_lt_of_le hη1' (min_le_left _ _))
  have hη1Δ : η1 ≤ Δk / 10 :=
    (lt_of_lt_of_le hη1' (le_trans (min_le_right _ _) (min_le_right _ _))).le
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  obtain ⟨⟨cm, hcm, ηm, hηm, Gm⟩, ⟨c2, hc2, ηs, hηs, Gs⟩⟩ :=
    G χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  set HmaxU : ℕ := ⌈4 * ((d : ℝ) + 1) / Δk⌉₊ with hHmaxU
  set εU : ℝ := χ * χ ^ (2 * HmaxU) * η1 with hεU
  have hεU0 : 0 < εU := by positivity
  have hεU1 : εU ≤ 1 := by
    have h1 : χ * χ ^ (2 * HmaxU) ≤ 1 := mul_le_one₀ hχ1 (by positivity) (pow_le_one₀ hχ.le hχ1)
    have hη1h : η1 ≤ 1 / 2 :=
      (lt_of_lt_of_le hη1' (le_trans (min_le_right _ _) (min_le_left _ _))).le
    calc εU ≤ 1 * η1 := mul_le_mul_of_nonneg_right h1 hη1.le
      _ ≤ 1 := by linarith
  obtain ⟨τ, hτ, Hg0⟩ := guard_countF b hb d (by omega) εU hεU0 hεU1
  refine ⟨1, one_pos, fun c4 hc4 _ => ?_⟩
  set c : ℝ := min (min c4 τ) (min cm c2) with hc
  have hc0' : 0 < c := lt_min (lt_min hc4 hτ) (lt_min hcm hc2)
  refine ⟨c, hc0', min ηm ηs, lt_min hηm hηs, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands _hCPM
  obtain ⟨Cm, hCm, νm, Hm⟩ := Gm P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, νs, Hs⟩ := Gs P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νg, Hg⟩ := Hg0 ((P.leadingCoeff : ℝ) * (b : ℝ) ^ d) CP
  subst hPd
  dsimp (config := { zeta := false }) only [withCP] at hbands Hm Hs ⊢
  set pr : Prm := ⟨mm, E, a0, k, CP, η1, χ⟩ with hpr
  have hΔ : 0 < Dl P.natDegree pr := hΔk0
  set Hmax : ℕ := ⌈4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr⌉₊ with hHmax
  have hHb : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax := by
    intro ν hν hCPν hν1
    have hb' := hbands ν hν
    have := claim_eq6_Hbound P pr ν (bands ν) hν1 hCPν hΔ hb'
    exact this
  set ε : ℝ := χ * χ ^ (2 * Hmax) * η1 with hε
  have hεε : ε = εU := rfl
  refine ⟨2 + 12 + Cm + C2, by positivity,
    max (max ν1 (max CP 1)) (max νg (max νm νs)), fun ν hν m ρ hF ι l hl1 hl2 => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνg : νg ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνm : νm ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνs : νs ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hFm : FamOK b ν ηm m ρ := famOK_mono (by omega) (min_le_left _ _) hF
  have hFs : FamOK b ν ηs m ρ := famOK_mono (by omega) (min_le_right _ _) hF
  have hm1' : 1 ≤ m := hF.1
  have hmb : m < b := hF.2.1
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hRb : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ (Δk / 10) := by
    intro h
    have hηh : ct.η h ≤ Δk / 10 := by
      show χ ^ (2 * h) * η1 ≤ Δk / 10
      have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
      nlinarith
    calc (ct.R h : ℝ) ≤ X ^ ct.η h := Nat.floor_le (Real.rpow_nonneg hX0.le _)
      _ ≤ X ^ (Δk / 10) := Real.rpow_le_rpow_of_exponent_le hX1 hηh
  have hstab : ∀ u ∈ ct.ubox, ∀ y < ct.Y, ∑ x ∈ Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ ct.Mset,
        |MC.WextP ct m ρ 1 (ct.pos x M u y) M - MC.WextP ct m ρ 1 x M| / MC.ZP ct m 1 /
          (4 * (ct.Xn : ℝ) * ct.Mset.card) ≤ C2 * X ^ (-c2) := by
    intro u hu y hy
    rw [Ctx.ubox, Fintype.mem_piFinset] at hu
    refine Hs ν hνs m ρ hFs (fun h _ => (u h : ℤ)) (fun _ => (y : ℤ)) (fun h _ => ?_) (fun _ => ?_)
    · have h1 : ((u h : ℤ) : ℝ) ≤ ct.R h := by
        have := Finset.mem_range.1 (hu h)
        exact_mod_cast this.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb h)
    · have h1 : ((y : ℤ) : ℝ) ≤ ct.Y := by exact_mod_cast hy.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb _)
  have hmass := (Hm ν hνm m ρ hFm).2
  have hwd : ε * ν ≤ ct.wd (ct.H - 1) := by
    show χ * χ ^ (2 * Hmax) * η1 * ν ≤ χ * (χ ^ (2 * ((bands ν).H - 1)) * η1) * ν
    have hH := hHb ν hν1 hνCP hνone
    have : χ ^ (2 * Hmax) ≤ χ ^ (2 * ((bands ν).H - 1)) :=
      pow_le_pow_of_le_one hχ.le hχ1 (by omega)
    have hνr : (0 : ℝ) ≤ ν := by positivity
    have := mul_le_mul_of_nonneg_left this hχ.le
    have := mul_le_mul_of_nonneg_right this hη1.le
    have := mul_le_mul_of_nonneg_right this hνr
    nlinarith
  have hl1' : (ν : ℝ) ≤ l := by
    have : (0 : ℝ) ≤ ν := by positivity
    linarith
  have hl2' : (l : ℝ) ≤ P.natDegree * ν + CP - εU * ν := by
    have : (l : ℝ) + ct.wd (ct.H - 1) ≤ P.natDegree * ν + CP := hl2
    rw [← hεε]
    linarith
  -- the label polynomial
  set Q : ℤ[X] := P.comp (Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C (ρ ι)) with hQ
  obtain ⟨hQd, hQl⟩ := labPoly_facts P m (ρ ι) hm1'
  have hQl0 : 0 < Q.leadingCoeff := by
    rw [hQl]; exact mul_pos hlead (pow_pos (by exact_mod_cast (by omega : 0 < m)) _)
  have hQlc : (Q.leadingCoeff : ℝ) ≤ (P.leadingCoeff : ℝ) * (b : ℝ) ^ P.natDegree := by
    rw [hQl]; push_cast
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hlead.le)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hmb.le) _
  have hQev : ∀ n : ℤ, Q.eval n = P.eval ((m : ℤ) * n + ρ ι) := by
    intro n; simp [hQ, eval_comp]
  have hcount := Hg ν hνg Q hQd hQl0 hQlc l hl1' hl2' (X ^ (-c4)) (by positivity)
  have hmain := guard_mainG ct (MC.jwP ct m ρ) (MC.WextP ct m ρ 1) (MC.ZP ct m 1)
    (fun n => P.eval ((m : ℤ) * n + ρ ι)) l (X ^ (-c4)) (Cm * X ^ (-cm)) (C2 * X ^ (-c2))
    (2 * X ^ (-c4) + 12 * X ^ (-τ)) (fun x M => rfl) (fun x M => MC.jwP_nonneg ct m ρ x M)
    (MC.ZP_nonneg ct m 1) (fun n M hn => by unfold MC.WextP; rw [if_neg hn]) hmass hstab
    (by simp only [hQev] at hcount; exact hcount) (by positivity)
  refine le_trans hmain ?_
  have hpow : ∀ a : ℝ, c ≤ a → X ^ (-a) ≤ X ^ (-c) := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hX1 (neg_le_neg ha)
  have e1 := hpow c4 (le_trans (min_le_left _ _) (min_le_left _ _))
  have e2 := hpow τ (le_trans (min_le_left _ _) (min_le_right _ _))
  have e3 := hpow cm (le_trans (min_le_right _ _) (min_le_left _ _))
  have e4 := hpow c2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have f3 := mul_le_mul_of_nonneg_left e3 hCm
  have f4 := mul_le_mul_of_nonneg_left e4 hC2
  nlinarith

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.guardMCP_of
#print axioms H4P.HL.UR.DC.IntMC.labPoly_facts
#print axioms H4P.HL.UR.DC.IntMC.guardMCP_of_parts
