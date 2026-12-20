import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_HighCauchy

/-!
# App. G, pairs (`d ≥ 3`): `HSchedMCPP` (the pair corner-family schedule)

Port of `hSchedMC_holds` / the public `claimP_high_bands_deleted_sched`: INT's staged schedule
(`claim_high_bands_deleted_stg`) run with `L = 2 · 2^q` virtual words per real word; the virtual
word `w` of band `h` is the word `w / L` of the band's word partition with label
`eL.symm (w % L)` (`eL : Bool × (Fin q → Bool) ≃ Fin L`). So for every copy `ω`, label `(i, ι)`
and digit `n ∈ [2A, top)` exactly one word of that label acting on `ω` covers `n`.

* `PH.schedPP_exists` (one context): `∃ N ≤ Bk (Kn · L) Hmax`, a schedule with `SchedOKPP`, `INTPP`;
* **`hSchedMCPP_holds : HSchedMCPP b d q u`** (PROVED, `b ≥ 2`, `d ≥ 3`, `u > 0`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace PH

set_option maxHeartbeats 4000000 in
/-- the pair corner-family schedule at one context (port of `claimP_high_bands_deleted_sched`
with `L = card (Bool × (Fin q → Bool))` virtual words per word). -/
theorem schedPP_exists (pc : PCtx) (q : ℕ) (Hmax : ℕ) (hH : pc.H ≤ Hmax)
    (hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd)
    (hη1 : 0 < pc.pr.η1) (hηΔ : pc.pr.η1 ≤ Dl pc.P.natDegree pc.pr / 80) (hχ : 0 < pc.pr.χ)
    (hχ1 : pc.pr.χ ≤ 1) (hΔ : 0 < Dl pc.P.natDegree pc.pr)
    (hνc : 2 / (pc.pr.χ ^ (2 * Hmax + 1) * pc.pr.η1) ≤ pc.ν)
    (hνd : 80 / (19 * Dl pc.P.natDegree pc.pr) < pc.ν) :
    ∃ N ≤ claim_high_bands_deleted_Bk
        (⌈3 * Dl pc.P.natDegree pc.pr / (pc.pr.χ ^ (2 * Hmax + 1) * pc.pr.η1)⌉₊ *
          Fintype.card (Bool × (Fin q → Bool))) Hmax,
      ∃ s : PMSched pc.H N q, PMC.SchedOKPP pc s ∧ INTPP pc s := by
  set χ := pc.pr.χ with hχdef
  set η1 := pc.pr.η1 with hη1def
  set Δ : ℝ := Dl pc.P.natDegree pc.pr with hΔdef
  set ν := pc.ν with hνdef
  set bd := pc.bd with hbd
  set cs : ℝ := χ ^ (2 * Hmax + 1) * η1 with hcs
  have hcs0 : 0 < cs := by positivity
  set Kn : ℕ := ⌈3 * Δ / cs⌉₊ with hKn
  set L : ℕ := Fintype.card (Bool × (Fin q → Bool)) with hLdef
  have hL : 0 < L := Fintype.card_pos
  set eL : (Bool × (Fin q → Bool)) ≃ Fin L := Fintype.equivFin _ with heL
  obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hB
  have hνr : (0 : ℝ) < ν := lt_of_le_of_lt (by positivity) hνd
  set ct : Ctx := pc.base with hct
  have hwd_lo : ∀ h : Fin ct.H, cs * ν ≤ ct.wd h := by
    intro h
    show χ ^ (2 * Hmax + 1) * η1 * ν ≤ χ * (χ ^ (2 * (h : ℕ)) * η1) * ν
    have hh : (h : ℕ) ≤ Hmax := by have := h.2; have : ct.H = pc.H := rfl; omega
    have : χ ^ (2 * Hmax + 1) ≤ χ * χ ^ (2 * (h : ℕ)) := by
      rw [pow_succ, mul_comm]
      apply mul_le_mul_of_nonneg_left _ hχ.le
      exact pow_le_of_le_one' hχ.le hχ1 (by omega)
    have := mul_le_mul_of_nonneg_right this hη1.le
    nlinarith
  have hwd_hi : ∀ h : Fin ct.H, ct.wd h ≤ Δ / 80 * ν := by
    intro h
    show χ * (χ ^ (2 * (h : ℕ)) * η1) * ν ≤ Δ / 80 * ν
    have h1 : χ ^ (2 * (h : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1
    have h2 : χ * (χ ^ (2 * (h : ℕ)) * η1) ≤ η1 := by
      have : χ ^ (2 * (h : ℕ)) * η1 ≤ η1 := by nlinarith
      nlinarith
    nlinarith
  have hwd2 : ∀ h : Fin ct.H, 2 ≤ ct.wd h := by
    intro h
    have := hwd_lo h
    have : 2 ≤ cs * ν := by rw [div_le_iff₀ hcs0] at hνc; linarith
    linarith
  set ω0 : Fin ct.H → ℕ := fun h => ⌈ct.wd h⌉₊ with hω0
  have hω0lo : ∀ h : Fin ct.H, ct.wd h ≤ ω0 h := fun h => Nat.le_ceil _
  have hω0hi : ∀ h : Fin ct.H, (ω0 h : ℝ) < ct.wd h + 1 := fun h =>
    Nat.ceil_lt_add_one (by linarith [hwd2 h])
  have hω01 : ∀ h : Fin ct.H, 1 ≤ ω0 h := fun h => by
    have := hω0lo h; have := hwd2 h
    exact_mod_cast (show (1 : ℝ) ≤ ω0 h by linarith)
  have hlenlo : ∀ h : Fin ct.H, Δ * ν / 4 ≤ (bd.top h : ℝ) - bd.bot h :=
    fun h => (hlen h h.2).1
  have hfit : ∀ h : Fin ct.H, bd.bot h + ω0 h ≤ bd.top h := by
    intro h
    have h1 := hω0hi h
    have h2 := hwd_hi h
    have h3 := hlenlo h
    have h5 : 80 < 19 * Δ * ν := by
      rw [div_lt_iff₀ (by positivity)] at hνd; linarith
    have : (bd.bot h : ℝ) + ω0 h ≤ bd.top h := by nlinarith
    exact_mod_cast this
  set nW : Fin ct.H → ℕ := fun h => (bd.top h - bd.bot h) / ω0 h with hnW
  have hWd := fun h : Fin ct.H => claim_high_bands_deleted_words (bd.bot h) (bd.top h)
    (ω0 h) (hω01 h) (hfit h)
  have hnWK : ∀ h, nW h ≤ Kn := by
    intro h
    have h1 : nW h * ω0 h ≤ bd.top h - bd.bot h := Nat.div_mul_le_self _ _
    have h2 := (hlen h h.2).2.1
    have h3 : ((bd.top h - bd.bot h : ℕ) : ℝ) = (bd.top h : ℝ) - bd.bot h := by
      have := hfit h; push_cast [Nat.cast_sub (by omega : bd.bot h ≤ bd.top h)]; ring
    have h4 : (nW h : ℝ) * ω0 h ≤ 3 * Δ * ν := by
      have : ((nW h * ω0 h : ℕ) : ℝ) ≤ (((bd.top h - bd.bot h : ℕ)) : ℝ) := by
        exact_mod_cast h1
      push_cast at this; rw [h3] at this; linarith
    have h5 : cs * ν ≤ ω0 h := (hwd_lo h).trans (hω0lo h)
    have h6 : (nW h : ℝ) * (cs * ν) ≤ 3 * Δ * ν :=
      le_trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)) h4
    have h7 : (nW h : ℝ) ≤ 3 * Δ / cs := by
      rw [le_div_iff₀ hcs0]; nlinarith
    exact_mod_cast h7.trans (Nat.le_ceil _)
  set nW' : Fin ct.H → ℕ := fun h => nW h * L with hnW'
  have hnWK' : ∀ h, nW' h ≤ Kn * L := fun h => Nat.mul_le_mul_right _ (hnWK h)
  set st := claim_high_bands_deleted_stg nW' ct.H with hst
  obtain ⟨J1, J2, J3, J4', J5⟩ := claim_high_bands_deleted_Inv_stg nW' ct.H le_rfl
  have J4 : ∀ i, st.word i / L < nW (st.band i) := fun i =>
    (Nat.div_lt_iff_lt_mul hL).2 (J4' i)
  have hN : st.S ≤ claim_high_bands_deleted_Bk (Kn * L) Hmax :=
    (claim_high_bands_deleted_stg_S nW' (Kn * L) hnWK' ct.H).trans
      (claim_high_bands_deleted_Bk_mono (Kn * L) hH)
  set sch : Sched pc.H st.S := ⟨st.band,
    fun i => claim_high_bands_deleted_wlo (bd.bot (st.band i)) (ω0 (st.band i)) (st.word i / L),
    fun i => claim_high_bands_deleted_whi (bd.bot (st.band i)) (bd.top (st.band i))
      (ω0 (st.band i)) (st.word i / L), st.corner⟩ with hsch
  set ms : PMSched pc.H st.S q := ⟨sch, fun i => eL.symm ⟨st.word i % L, Nat.mod_lt _ hL⟩⟩
    with hms
  have hwp : ∀ i : Fin st.S, bd.bot (st.band i) ≤ sch.lo i ∧ sch.lo i + ω0 (st.band i) ≤ sch.hi i ∧
      sch.hi i < sch.lo i + 2 * ω0 (st.band i) ∧ sch.hi i ≤ bd.top (st.band i) :=
    fun i => (hWd (st.band i)).2.1 (st.word i / L) (J4 i)
  refine ⟨st.S, hN, ms, ?_, ?_⟩
  · change ct.SchedOK sch
    intro i
    obtain ⟨w1, w2, w3, w4⟩ := hwp i
    refine ⟨w1, by have := hω01 (st.band i); omega, w4, ?_, fun j hj => J3 i j hj⟩
    have : ((sch.lo i + ω0 (st.band i) : ℕ) : ℝ) ≤ sch.hi i := by exact_mod_cast w2
    push_cast at this
    have := hω0lo (st.band i)
    show ct.wd (st.band i) ≤ (sch.hi i : ℝ) - sch.lo i
    linarith
  · refine ⟨J2, ?_, ?_⟩
    · intro i
      obtain ⟨w1, w2, w3, w4⟩ := hwp i
      have h1 : (sch.hi i : ℝ) < sch.lo i + 2 * ω0 (st.band i) := by exact_mod_cast w3
      have h2 := hω0hi (st.band i)
      have h3 := hwd2 (st.band i)
      show (sch.hi i : ℝ) - sch.lo i ≤ 3 * ct.wd (st.band i)
      linarith
    · intro ω lb
      have hmemd : ∀ w, w ∈ delsPP pc ms st.S ω lb ↔
          ∃ i : Fin st.S, claim_high_bands_deleted_actsS st i ω ∧ ms.lab i = lb ∧
            (sch.lo i, sch.hi i) = w := by
        intro w
        unfold delsPP
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, ⟨_, ha, hl⟩, rfl⟩; exact ⟨i, ha, hl, rfl⟩
        · rintro ⟨i, ha, hl, rfl⟩; exact ⟨i, ⟨i.2, ha, hl⟩, rfl⟩
      have hbt := claimP_high_bands_deleted_bot_ge pc.P pc.pr ν bd pc.t
        ⟨hH1, hbot, htop, hcont, hlen⟩
      have htl := claimP_high_bands_deleted_top_le pc.P pc.pr ν bd pc.t
        ⟨hH1, hbot, htop, hcont, hlen⟩
      constructor
      · intro w hw
        obtain ⟨i, _, _, rfl⟩ := (hmemd w).1 hw
        obtain ⟨w1, w2, w3, w4⟩ := hwp i
        have hb := hbt (st.band i) (st.band i).2
        have ht := htl (st.band i) (st.band i).2
        have := hω01 (st.band i)
        refine ⟨?_, ?_, ?_⟩
        · show 2 * Aex ν ≤ sch.lo i; omega
        · show sch.lo i < sch.hi i; omega
        · show sch.hi i ≤ topP pc.P.natDegree ν pc.t pc.pr.CP; omega
      · intro mm hm1 hm2
        obtain ⟨hb, ⟨hbH, hb1, hb2⟩, hbu⟩ := claimP_high_bands_deleted_bands_tile pc.P pc.pr ν bd
          pc.t ⟨hH1, hbot, htop, hcont, hlen⟩ mm hm1 hm2
        set hbF : Fin ct.H := ⟨hb, hbH⟩ with hhbF
        obtain ⟨wi, ⟨hwi, hwi1, hwi2⟩, hwiu⟩ := (hWd hbF).2.2 mm hb1 hb2
        set r : ℕ := (eL lb : ℕ) with hr
        have hrL : r < L := (eL lb).2
        have hwv : wi * L + r < nW' hbF := by
          show wi * L + r < nW hbF * L
          have : (wi + 1) * L ≤ nW hbF * L := Nat.mul_le_mul_right _ hwi
          nlinarith
        have hdiv : (wi * L + r) / L = wi := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hrL, zero_add]
        have hmod : (wi * L + r) % L = r := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrL]
        obtain ⟨i, hact, hbi, hwdi⟩ := J5 ω hbF hbF.2 _ hwv
        have hlab : ms.lab i = lb := by
          show eL.symm ⟨st.word i % L, Nat.mod_lt _ hL⟩ = lb
          have : (⟨st.word i % L, Nat.mod_lt _ hL⟩ : Fin L) = eL lb := by
            ext; simp only; rw [hwdi, hmod]
          rw [this, Equiv.symm_apply_apply]
        have hwd' : st.word i / L = wi := by rw [hwdi, hdiv]
        refine ⟨(sch.lo i, sch.hi i), ⟨(hmemd _).2 ⟨i, hact, hlab, rfl⟩, ?_, ?_⟩, ?_⟩
        · show claim_high_bands_deleted_wlo _ _ (st.word i / L) ≤ mm
          rw [hbi, hwd']; exact hwi1
        · show mm < claim_high_bands_deleted_whi _ _ _ (st.word i / L)
          rw [hbi, hwd']; exact hwi2
        · rintro w' ⟨hw', hw'1, hw'2⟩
          obtain ⟨i', _, _, rfl⟩ := (hmemd w').1 hw'
          obtain ⟨v1, v2, v3, v4⟩ := hwp i'
          have hband' : (st.band i' : ℕ) = hb := hbu (st.band i') ⟨(st.band i').2,
            le_trans v1 hw'1, lt_of_lt_of_le hw'2 v4⟩
          have hbF' : st.band i' = hbF := Fin.ext hband'
          have hword' : st.word i' / L = wi := by
            refine hwiu (st.word i' / L) ⟨?_, ?_, ?_⟩
            · have := J4 i'; rw [hbF'] at this; exact this
            · have : sch.lo i' ≤ mm := hw'1
              simp only [hsch] at this; rw [hbF'] at this; exact this
            · have : mm < sch.hi i' := hw'2
              simp only [hsch] at this; rw [hbF'] at this; exact this
          show (sch.lo i', sch.hi i') = (sch.lo i, sch.hi i)
          simp only [hsch]
          rw [hbF', hword', hbi, hwd']

end PH

/-- the small-parameter facts used by the schedule, over `PRegimeUP` (as `high_paramsPU`). -/
theorem paramsUP (d : ℕ) (hd : 3 ≤ d) :
    PRegimeUP d (fun pp => 0 < pp.η1 ∧ pp.η1 ≤ 2 * lam d / (pp.m : ℝ) ^ pp.k / 80 ∧
      0 < pp.χ ∧ pp.χ ≤ 1 ∧ HaightOK d pp.m pp.E) := by
  intro m E hE a0 c0 l' ha hc0
  have hm : (0 : ℝ) < m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨0, fun k _ _ => ⟨2 * lam d / (m : ℝ) ^ k / 80, ?_,
    fun η1 h1 h2 => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le, hE⟩⟩⟩⟩
  have : 0 < lam d := by unfold lam; positivity
  positivity

set_option maxHeartbeats 4000000 in
/-- **`HSchedMCPP` PROVED** (`b ≥ 2`, `d ≥ 3`, `u > 0`; `Nmax = Bk (Kn · 2·2^q) Hmax` before `P`). -/
theorem hSchedMCPP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) : HSchedMCPP b d q u := by
  refine pregimeUP_mono (paramsUP d hd) ?_
  rintro pp ⟨hη1, hηΔ, hχ, hχ1, hE⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hm1 : (1 : ℝ) ≤ pp.m := by exact_mod_cast hE.1
  set Δ : ℝ := 2 * lam d / (pp.m : ℝ) ^ pp.k with hΔdef
  have hΔ : 0 < Δ := by rw [hΔdef]; unfold lam; positivity
  set Hmax : ℕ := ⌈4 * (3 * (d : ℝ) + 3) / Δ⌉₊ with hHmax
  set cs : ℝ := pp.χ ^ (2 * Hmax + 1) * pp.η1 with hcs
  have hcs0 : 0 < cs := by positivity
  set Kn : ℕ := ⌈3 * Δ / cs⌉₊ with hKn
  refine ⟨claim_high_bands_deleted_Bk (Kn * Fintype.card (Bool × (Fin q → Bool))) Hmax, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  refine ⟨ν1 + CP + 1 + ⌈2 / cs⌉₊ + (⌈80 / (19 * Δ)⌉₊ + 1), fun ν hν K hK => ?_⟩
  have hν1 : ν1 ≤ ν := by omega
  have hνone : 1 ≤ ν := by omega
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd := hbands ν hν1 K hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone (Kok_one_le hb hu hK) hK.2
  have hH : pc.H ≤ Hmax :=
    claimP_high_bands_deleted_Hbound P hd ((pwithCP pp CP).at b ν K) hE.1 ν (tv b ν K) ht0 ht2
      (bands ν K) hB (by show CP ≤ ν; omega) hνone
  have hνcs : 2 / (pc.pr.χ ^ (2 * Hmax + 1) * pc.pr.η1) ≤ pc.ν := by
    have := Nat.le_ceil (2 / cs)
    have h2 : ((⌈2 / cs⌉₊ : ℕ) : ℝ) ≤ ν := by exact_mod_cast (show ⌈2 / cs⌉₊ ≤ ν by omega)
    show 2 / cs ≤ (ν : ℝ)
    linarith
  have hνd : 80 / (19 * Dl pc.P.natDegree pc.pr) < pc.ν := by
    have := Nat.le_ceil (80 / (19 * Δ))
    have h2 : ((⌈80 / (19 * Δ)⌉₊ : ℕ) : ℝ) + 1 ≤ ν := by
      exact_mod_cast (show ⌈80 / (19 * Δ)⌉₊ + 1 ≤ ν by omega)
    show 80 / (19 * Δ) < (ν : ℝ)
    linarith
  exact PH.schedPP_exists pc q Hmax hH hB hη1 hηΔ hχ hχ1 hΔ hνcs hνd

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.PH.schedPP_exists
#print axioms H4P.HL.UR.DC.IntMCPD.hSchedMCPP_holds
