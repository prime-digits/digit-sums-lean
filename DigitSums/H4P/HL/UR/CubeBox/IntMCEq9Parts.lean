import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9EasyCt

/-!
# mcL (G3-CORNERS §13): `Eq9MC` reduced to two open per-test bounds

* `eq9EasyMC_of_base` (PROVED, any guard): (B) gives the per-test bound for
  `max F1zP F2P F3P F5P` — the three distinguished tests of INT and the NEW same-path test.
  The offset exponent is `min η_B (θ_Y / 2000)` (`θ_Y` from `L` growth at `ℓ = 1`), so that the
  leading coefficients `a_d m^d d` and `a_d d (ρ_{lab0} - ρ_ι) m^{d-1}(d-1)` are `≤ Y^{0.001}`;
* `eq9W_of_parts` (PROVED, any guard): `(B) → F1pP-bound → F4P-bound → Eq9` (guarded form);
* `eq9MC_of_parts` (PROVED): the unguarded `Eq9MC` from (B), `F1pP` and `F4P`.

OPEN inputs left: `Eq9BndMC G b d q MC.F1pP` (first test on paths `ω ≠ 0`, the family form of
`claim_eq9_single_path` = `claim_eq9_undo` with each step's label draw law) and
`Eq9BndMC G b d q MC.F4P` (mixed test on paths `ω ≠ 0`, the family form of
`claim_eq9_mixed_path`).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

set_option maxHeartbeats 4000000 in
/-- **PROVED** (any guard): the three distinguished tests and the NEW same-path test from (B). -/
theorem eq9EasyMC_of_base (G : Prm → Prop) (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hB : Eq9PolyBaseMC G b d q) :
    Eq9BndMC G b d q (fun ct m ρ ℓ N ms l n v ω ι =>
      max (max (max (MC.F1zP ct m ρ ℓ N ms l n v ω ι) (MC.F2P ct m ρ ℓ N ms l n v ω ι))
        (MC.F3P ct m ρ ℓ N ms l n v ω ι)) (MC.F5P ct m ρ ℓ N ms l n v ω ι)) := by
  have hb2 : RegimeU d (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
    intro m E hE a0 c0 l' ha1 ha2 hc0 hs
    exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
      ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩
  unfold Eq9BndMC
  refine regimeU_mono (regimeU_and hb2 (regimeU_and hB (lGrowthU_holds b hb d hd))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, hB', hLg⟩ hg
  obtain ⟨θ, hθ, ηB, hηB, hbase⟩ := hB' hg
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  refine ⟨θ, hθ, 1 / 100000, by norm_num, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ', hθ', HL0⟩ := hLg ℓ hℓ
  refine ⟨min ηB (θY / 2000), lt_min hηB (by positivity), ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, νb, HB⟩ := hbase P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  set K1 : ℝ := |(P.leadingCoeff : ℝ)| * (d : ℝ) * (b : ℝ) ^ d * (d : ℝ) with hK1
  obtain ⟨νK, HK⟩ := claim_eq9_tend b hb (θY / 2000) (by positivity) (2 * K1)
  refine ⟨C, hC, max (max (max νb νL) (max νY νK)) 100,
    fun ν hν m ρ hF N hN ms hs l n hl1 hl2 hn1 hn2 v hv ω ι => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hν100 : 100 ≤ ν := le_trans (le_max_right _ _) hν
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hlexp : 1 ≤ ct.lexp ℓ := by
    by_contra h0
    have h0' : ct.lexp ℓ = 0 := by omega
    have hL := HL ν hνL
    have hL1 : (ct.L ℓ : ℝ) = 1 := by
      show ((b ^ ct.lexp ℓ : ℕ) : ℝ) = 1
      rw [h0']; simp
    have := Real.one_lt_rpow hX1' hθ'
    rw [hL1] at hL
    linarith
  have hY : X ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HY ν hνY
    have h2 := claim_eq9_L_le_Y ct hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have hY0 : (0 : ℝ) < ct.Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 _) hY
  -- `X^{θ_Y/1000} ≤ Y^{0.001}`
  have hY001 : X ^ (θY / 1000) ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hX0.le θY) hY (by norm_num : (0 : ℝ) ≤ 0.001)
    rw [← Real.rpow_mul hX0.le] at h
    convert h using 2; ring
  set Xη : ℝ := X ^ (θY / 2000) with hXη
  have hXη0 : 0 ≤ Xη := Real.rpow_nonneg hX0.le _
  have hXη1 : 1 ≤ Xη := Real.one_le_rpow hX1 (by positivity)
  have hXηsq : Xη * Xη = X ^ (θY / 1000) := by
    rw [hXη, ← Real.rpow_add hX0]; ring_nf
  have hK : 2 * K1 ≤ Xη := HK ν hνK
  have hK0 : 0 ≤ K1 := by positivity
  have hKY : K1 * (2 * Xη) ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := by
    have : K1 * (2 * Xη) = (2 * K1) * Xη := by ring
    rw [this]
    calc (2 * K1) * Xη ≤ Xη * Xη := mul_le_mul_of_nonneg_right hK hXη0
      _ = X ^ (θY / 1000) := hXηsq
      _ ≤ _ := hY001
  have hb1' : 1 ≤ b := by omega
  have hFb : FamOK b ν ηB m ρ := famOK_mono hb1' (min_le_left _ _) hF
  obtain ⟨hm1, hmb, hinj, hρb⟩ := famOK_mono hb1' (min_le_right _ _) hF
  have hPd' : ct.P.natDegree = d := hPd
  have hlc : ct.P.leadingCoeff = P.leadingCoeff := rfl
  have hmb' : (m : ℝ) ≤ b := by exact_mod_cast hmb.le
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hρ' : ∀ ω, |(ρ ω : ℝ)| ≤ Xη := by
    intro ω
    have := hρb ω
    push_cast at this
    exact this
  have hTop : |(((ct.P.leadingCoeff * (m : ℤ) ^ ct.P.natDegree * (ct.P.natDegree : ℤ)) : ℤ) : ℝ)|
      ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := by
    rw [hPd', hlc]
    push_cast
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ d),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ))]
    have hpm : (m : ℝ) ^ d ≤ (b : ℝ) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hmb' d
    have : |(P.leadingCoeff : ℝ)| * (m : ℝ) ^ d * (d : ℝ) ≤ K1 * (2 * Xη) := by
      rw [hK1]
      calc |(P.leadingCoeff : ℝ)| * (m : ℝ) ^ d * (d : ℝ)
          ≤ |(P.leadingCoeff : ℝ)| * (b : ℝ) ^ d * (d : ℝ) := by gcongr
        _ = (|(P.leadingCoeff : ℝ)| * 1 * (b : ℝ) ^ d * (d : ℝ)) * 1 := by ring
        _ ≤ (|(P.leadingCoeff : ℝ)| * (d : ℝ) * (b : ℝ) ^ d * (d : ℝ)) * (2 * Xη) := by
          gcongr
          linarith
    linarith
  have hDiff : ∀ ι : Fin q → Bool, ι ≠ lab0 q →
      |(((ct.P.leadingCoeff * (ct.P.natDegree : ℤ) * (ρ (lab0 q) - ρ ι) *
        (m : ℤ) ^ (ct.P.natDegree - 1) * ((ct.P.natDegree : ℤ) - 1)) : ℤ) : ℝ)|
        ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := by
    intro ι _
    rw [hPd', hlc]
    push_cast
    have r1 : |(ρ (lab0 q) : ℝ) - ρ ι| ≤ 2 * Xη :=
      (abs_sub _ _).trans (by linarith [hρ' (lab0 q), hρ' ι])
    have r2 : (m : ℝ) ^ (d - 1) ≤ (b : ℝ) ^ d :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hmb' _).trans (pow_le_pow_right₀ hb1.le (Nat.sub_le _ _))
    have r3 : |(d : ℝ) - 1| ≤ d := by rw [abs_of_nonneg (by linarith)]; linarith
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 1))]
    have : |(P.leadingCoeff : ℝ)| * (d : ℝ) * |(ρ (lab0 q) : ℝ) - ρ ι| * (m : ℝ) ^ (d - 1) *
        |(d : ℝ) - 1| ≤ |(P.leadingCoeff : ℝ)| * (d : ℝ) * (2 * Xη) * (b : ℝ) ^ d * (d : ℝ) := by
      gcongr
    have e : |(P.leadingCoeff : ℝ)| * (d : ℝ) * (2 * Xη) * (b : ℝ) ^ d * (d : ℝ)
        = K1 * (2 * Xη) := by rw [hK1]; ring
    linarith
  have hE0 : 0 ≤ C * ct.Xr ^ (-θ) := by
    have : (0 : ℝ) ≤ ct.Xr := by show (0 : ℝ) ≤ (b : ℝ) ^ ν; positivity
    positivity
  obtain ⟨e1, e2, e3, e5⟩ := MC.easyP_ct ct m ρ hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100
    (by rw [hPd']; exact hd) (by rw [hlc]; exact hlead.ne') hm1 hinj hY0 hTop hDiff ms hs
    l n hl1 hl2 hn1 hn2 v hv ω ι _ hE0
    (fun f w h1 h2 h3 h4 => HB ν hνb m ρ hFb f w h1 (by rw [hPd'] at h2; exact h2) h3 h4)
  exact max_le (max_le (max_le e1 e2) e3) e5

/-- **PROVED** (any guard): the guarded `Eq9` from (B) and the two open path tests. With
`G = SepPlusAt d` this is mcA's `Eq9MCG` (definitionally, as for `eq9W_of_bnds`). -/
theorem eq9W_of_parts (G : Prm → Prop) (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hB : Eq9PolyBaseMC G b d q) (h1p : Eq9BndMC G b d q MC.F1pP)
    (h4 : Eq9BndMC G b d q MC.F4P) :
    RegimeU d (fun pr => G pr → ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ,
      ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
          MC.failMassP (cts ν) m ρ ms ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c))) := by
  have hE := eq9EasyMC_of_base G b hb d hd q hB
  have hz : Eq9BndMC G b d q MC.F1zP := eq9_bnd_monoMC G b d q _ _
    (fun _ _ _ _ _ _ _ _ _ _ _ =>
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hE
  have h1 : Eq9BndMC G b d q MC.F1P := eq9_bnd_monoMC G b d q _ _ MC.F1P_le
    (eq9_bnd_maxMC G b hb d q _ _ hz h1p)
  have h2 : Eq9BndMC G b d q MC.F2P := eq9_bnd_monoMC G b d q _ _
    (fun _ _ _ _ _ _ _ _ _ _ _ =>
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hE
  have h3 : Eq9BndMC G b d q MC.F3P := eq9_bnd_monoMC G b d q _ _
    (fun _ _ _ _ _ _ _ _ _ _ _ => (le_max_right _ _).trans (le_max_left _ _)) hE
  have h5 : Eq9BndMC G b d q MC.F5P := eq9_bnd_monoMC G b d q _ _
    (fun _ _ _ _ _ _ _ _ _ _ _ => le_max_right _ _) hE
  exact eq9W_of_bnds G b hb d q h1 h2 h3 h4 h5

/-- **PROVED**: `Eq9MC` from (B) (unguarded) and the two open path tests. -/
theorem eq9MC_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hB : Eq9PolyBaseMC (fun _ => True) b d q) (h1p : Eq9BndMC (fun _ => True) b d q MC.F1pP)
    (h4 : Eq9BndMC (fun _ => True) b d q MC.F4P) : Eq9MC b d q :=
  regimeU_mono (eq9W_of_parts (fun _ => True) b hb d hd q hB h1p h4) (fun _ h => h trivial)

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.eq9EasyMC_of_base
#print axioms H4P.HL.UR.DC.IntMC.eq9W_of_parts
#print axioms H4P.HL.UR.DC.IntMC.eq9MC_of_parts
