import DigitSums.H4P.HL.UR.CubeBox.IntMCHighA

/-!
# G5 (App. G plan): `HSchedMC` (the family schedule: every word × earlier path × label)

Port of `H4.IntU.hSchedU_holds`. The labelled schedule is INT's staged schedule
(`claim_high_bands_deleted_stg`) run with `K = 2^q` times as many virtual words per band: the
virtual word `w` of band `h` is the word `w / K` of INT's word partition with label `w % K`
(through `Fintype.equivFin`). So for every copy `ω`, label `ι` and digit position `n` there is
exactly one word of label `ι` acting on `ω` that covers `n` (the INT tiling, label by label);
`Nmax = Bk (Kn·K) Hmax` is chosen before `P` (`K` depends on `q` only).

**`hSchedMC_holds : HSchedMC b d q`** (PROVED, `b ≥ 2`, `d ≥ 3`).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

set_option maxHeartbeats 2000000 in
theorem hSchedMC_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) : HSchedMC b d q := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  have hm : (0 : ℝ) < m := by exact_mod_cast hE.1
  have hd0' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨0, fun k _ _ => ⟨2 * lam d / (m : ℝ) ^ k / 80, by unfold lam; positivity,
    fun η1 hη1 hη1' => ⟨1, one_pos, fun χ hχ hχ1 => ?_⟩⟩⟩
  set Δ : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔe'
  have hΔ : 0 < Δ := by rw [hΔe']; unfold lam; positivity
  set Hmax : ℕ := ⌈4 * ((d : ℝ) + 1) / Δ⌉₊ with hHmaxdef
  set cs : ℝ := χ ^ (2 * Hmax + 1) * η1 with hcs
  have hcs0 : 0 < cs := by positivity
  set Kn : ℕ := ⌈3 * Δ / cs⌉₊ with hKn
  set K : ℕ := Fintype.card (Fin q → Bool) with hKdef
  have hK : 0 < K := Fintype.card_pos
  set eι : (Fin q → Bool) ≃ Fin K := Fintype.equivFin _ with heι
  refine ⟨claim_high_bands_deleted_Bk (Kn * K) Hmax, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands _hCPM
  subst hPd
  dsimp (config := { zeta := false }) only [withCP] at hbands ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hΔdef : Δ = Dl P.natDegree pr := rfl
  have hΔe : Δ = 2 * lam P.natDegree / (m : ℝ) ^ k := rfl
  have hηΔ : η1 ≤ Δ / 80 := by rw [hΔe]; exact hη1'.le
  have hHmax : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax :=
    hbound_explicitU P hd pr hE.1 ν1 bands hbands
  refine ⟨max (max ν1 (max CP 1)) (max ⌈2 / cs⌉₊ (⌈80 / (19 * Δ)⌉₊ + 1)), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνc : ⌈2 / cs⌉₊ ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνd : ⌈80 / (19 * Δ)⌉₊ + 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hH := hHmax ν hν1 hνCP hνone
  have hBOK := hbands ν hν1
  obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hBOK
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hνr : (0 : ℝ) < ν := by exact_mod_cast (by omega : 0 < ν)
  -- word widths
  have hwd_lo : ∀ h : Fin ct.H, cs * ν ≤ ct.wd h := by
    intro h
    show χ ^ (2 * Hmax + 1) * η1 * ν ≤ χ * (χ ^ (2 * (h : ℕ)) * η1) * ν
    have hh : (h : ℕ) ≤ Hmax := by have := h.2; have : ct.H = (bands ν).H := rfl; omega
    have : χ ^ (2 * Hmax + 1) ≤ χ * χ ^ (2 * (h : ℕ)) := by
      rw [pow_succ, mul_comm]
      apply mul_le_mul_of_nonneg_left _ hχ.le
      exact pow_le_of_le_one' hχ.le hχ1.le (by omega)
    have := mul_le_mul_of_nonneg_right this hη1.le
    nlinarith
  have hwd_hi : ∀ h : Fin ct.H, ct.wd h ≤ Δ / 80 * ν := by
    intro h
    show χ * (χ ^ (2 * (h : ℕ)) * η1) * ν ≤ Δ / 80 * ν
    have h1 : χ ^ (2 * (h : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1.le
    have h2 : χ * (χ ^ (2 * (h : ℕ)) * η1) ≤ η1 := by
      have : χ ^ (2 * (h : ℕ)) * η1 ≤ η1 := by nlinarith
      nlinarith
    nlinarith
  have hwd2 : ∀ h : Fin ct.H, 2 ≤ ct.wd h := by
    intro h
    have := hwd_lo h
    have h2 : 2 / cs ≤ ν := (Nat.le_ceil _).trans (by exact_mod_cast hνc)
    have : 2 ≤ cs * ν := by rw [div_le_iff₀ hcs0] at h2; linarith
    linarith
  set ω0 : Fin ct.H → ℕ := fun h => ⌈ct.wd h⌉₊ with hω0
  have hω0lo : ∀ h : Fin ct.H, ct.wd h ≤ ω0 h := fun h => Nat.le_ceil _
  have hω0hi : ∀ h : Fin ct.H, (ω0 h : ℝ) < ct.wd h + 1 := fun h =>
    Nat.ceil_lt_add_one (by linarith [hwd2 h])
  have hω01 : ∀ h : Fin ct.H, 1 ≤ ω0 h := fun h => by
    have := hω0lo h; have := hwd2 h
    exact_mod_cast (show (1 : ℝ) ≤ ω0 h by linarith)
  have hlenlo : ∀ h : Fin ct.H, Δ * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
    fun h => (hlen h h.2).1
  have hfit : ∀ h : Fin ct.H, (bands ν).bot h + ω0 h ≤ (bands ν).top h := by
    intro h
    have h1 := hω0hi h
    have h2 := hwd_hi h
    have h3 := hlenlo h
    have h4 : 80 / (19 * Δ) < ν := by
      have := Nat.le_ceil (80 / (19 * Δ))
      have : ((⌈80 / (19 * Δ)⌉₊ : ℕ) : ℝ) + 1 ≤ ν := by exact_mod_cast hνd
      linarith
    have h5 : 80 < 19 * Δ * ν := by
      rw [div_lt_iff₀ (by positivity)] at h4; linarith
    have : ((bands ν).bot h : ℝ) + ω0 h ≤ (bands ν).top h := by nlinarith
    exact_mod_cast this
  set nW : Fin ct.H → ℕ := fun h => ((bands ν).top h - (bands ν).bot h) / ω0 h with hnW
  have hWd := fun h : Fin ct.H => claim_high_bands_deleted_words ((bands ν).bot h) ((bands ν).top h)
    (ω0 h) (hω01 h) (hfit h)
  have hnWK : ∀ h, nW h ≤ Kn := by
    intro h
    have h1 : nW h * ω0 h ≤ (bands ν).top h - (bands ν).bot h := Nat.div_mul_le_self _ _
    have h2 := (hlen h h.2).2.1
    rw [← hΔdef] at h2
    have h3 : ((bands ν).top h - (bands ν).bot h : ℕ) = ((bands ν).top h : ℝ) - (bands ν).bot h := by
      have := hfit h; push_cast [Nat.cast_sub (by omega : (bands ν).bot h ≤ (bands ν).top h)]; ring
    have h4 : (nW h : ℝ) * ω0 h ≤ 3 * Δ * ν := by
      have : ((nW h * ω0 h : ℕ) : ℝ) ≤ ((((bands ν).top h - (bands ν).bot h : ℕ)) : ℝ) := by
        exact_mod_cast h1
      push_cast at this; rw [h3] at this; linarith
    have h5 : cs * ν ≤ ω0 h := (hwd_lo h).trans (hω0lo h)
    have h6 : (nW h : ℝ) * (cs * ν) ≤ 3 * Δ * ν :=
      le_trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)) h4
    have h7 : (nW h : ℝ) ≤ 3 * Δ / cs := by
      rw [le_div_iff₀ hcs0]; nlinarith
    exact_mod_cast h7.trans (Nat.le_ceil _)
  set nW' : Fin ct.H → ℕ := fun h => nW h * K with hnW'
  have hnWK' : ∀ h, nW' h ≤ Kn * K := fun h => Nat.mul_le_mul_right _ (hnWK h)
  set st := claim_high_bands_deleted_stg nW' ct.H with hst
  obtain ⟨J1, J2, J3, J4', J5⟩ := claim_high_bands_deleted_Inv_stg nW' ct.H le_rfl
  have J4 : ∀ i, st.word i / K < nW (st.band i) := fun i =>
    (Nat.div_lt_iff_lt_mul hK).2 (J4' i)
  have hN : st.S ≤ claim_high_bands_deleted_Bk (Kn * K) Hmax :=
    (claim_high_bands_deleted_stg_S nW' (Kn * K) hnWK' ct.H).trans
      (claim_high_bands_deleted_Bk_mono (Kn * K) hH)
  set sch : Sched ct.H st.S := ⟨st.band,
    fun i => claim_high_bands_deleted_wlo ((bands ν).bot (st.band i)) (ω0 (st.band i)) (st.word i / K),
    fun i => claim_high_bands_deleted_whi ((bands ν).bot (st.band i)) ((bands ν).top (st.band i))
      (ω0 (st.band i)) (st.word i / K), st.corner⟩ with hsch
  set ms : MSched ct.H st.S q := ⟨sch, fun i => eι.symm ⟨st.word i % K, Nat.mod_lt _ hK⟩⟩ with hms
  have hwp : ∀ i : Fin st.S, (bands ν).bot (st.band i) ≤ sch.lo i ∧ sch.lo i + ω0 (st.band i) ≤ sch.hi i ∧
      sch.hi i < sch.lo i + 2 * ω0 (st.band i) ∧ sch.hi i ≤ (bands ν).top (st.band i) :=
    fun i => (hWd (st.band i)).2.1 (st.word i / K) (J4 i)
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
    · intro ω ι
      have hmemd : ∀ w, w ∈ MC.delsP ct ms st.S ω ι ↔
          ∃ i : Fin st.S, claim_high_bands_deleted_actsS st i ω ∧ ms.lab i = ι ∧
            (sch.lo i, sch.hi i) = w := by
        intro w
        unfold MC.delsP
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, ⟨_, ha, hl⟩, rfl⟩; exact ⟨i, ha, hl, rfl⟩
        · rintro ⟨i, ha, hl, rfl⟩; exact ⟨i, ⟨i.2, ha, hl⟩, rfl⟩
      constructor
      · intro w hw
        obtain ⟨i, _, _, rfl⟩ := (hmemd w).1 hw
        obtain ⟨w1, w2, w3, w4⟩ := hwp i
        have hb := claim_high_bands_deleted_bot_ge P pr ν (bands ν) ⟨hH1, hbot, htop, hcont, hlen⟩
          (st.band i) (st.band i).2
        have ht := claim_high_bands_deleted_top_le P pr ν (bands ν) ⟨hH1, hbot, htop, hcont, hlen⟩
          (st.band i) (st.band i).2
        have := hω01 (st.band i)
        exact ⟨by show 2 * Aex ν ≤ _; omega, by omega, by show _ ≤ P.natDegree * ν + pr.CP; omega⟩
      · intro mm hm1 hm2
        obtain ⟨hb, ⟨hbH, hb1, hb2⟩, hbu⟩ := claim_high_bands_deleted_bands_tile P pr ν (bands ν)
          ⟨hH1, hbot, htop, hcont, hlen⟩ mm hm1 hm2
        set hbF : Fin ct.H := ⟨hb, hbH⟩ with hhbF
        obtain ⟨wi, ⟨hwi, hwi1, hwi2⟩, hwiu⟩ := (hWd hbF).2.2 mm hb1 hb2
        set r : ℕ := (eι ι : ℕ) with hr
        have hrK : r < K := (eι ι).2
        have hwv : wi * K + r < nW' hbF := by
          show wi * K + r < nW hbF * K
          have : (wi + 1) * K ≤ nW hbF * K := Nat.mul_le_mul_right _ hwi
          nlinarith
        have hdiv : (wi * K + r) / K = wi := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hrK, zero_add]
        have hmod : (wi * K + r) % K = r := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrK]
        obtain ⟨i, hact, hbi, hwdi⟩ := J5 ω hbF (by have := hbF.2; exact this) _ hwv
        have hlab : ms.lab i = ι := by
          show eι.symm ⟨st.word i % K, Nat.mod_lt _ hK⟩ = ι
          have : (⟨st.word i % K, Nat.mod_lt _ hK⟩ : Fin K) = eι ι := by
            ext; simp only; rw [hwdi, hmod]
          rw [this, Equiv.symm_apply_apply]
        have hwd' : st.word i / K = wi := by rw [hwdi, hdiv]
        refine ⟨(sch.lo i, sch.hi i), ⟨(hmemd _).2 ⟨i, hact, hlab, rfl⟩, ?_, ?_⟩, ?_⟩
        · show claim_high_bands_deleted_wlo _ _ (st.word i / K) ≤ mm
          rw [hbi, hwd']; exact hwi1
        · show mm < claim_high_bands_deleted_whi _ _ _ (st.word i / K)
          rw [hbi, hwd']; exact hwi2
        · rintro w' ⟨hw', hw'1, hw'2⟩
          obtain ⟨i', _, _, rfl⟩ := (hmemd w').1 hw'
          obtain ⟨v1, v2, v3, v4⟩ := hwp i'
          have hband' : (st.band i' : ℕ) = hb := hbu (st.band i') ⟨(st.band i').2,
            le_trans v1 hw'1, lt_of_lt_of_le hw'2 v4⟩
          have hbF' : st.band i' = hbF := Fin.ext hband'
          have hword' : st.word i' / K = wi := by
            refine hwiu (st.word i' / K) ⟨?_, ?_, ?_⟩
            · have := J4 i'; rw [hbF'] at this; exact this
            · have : sch.lo i' ≤ mm := hw'1
              simp only [hsch] at this; rw [hbF'] at this; exact this
            · have : mm < sch.hi i' := hw'2
              simp only [hsch] at this; rw [hbF'] at this; exact this
          show (sch.lo i', sch.hi i') = (sch.lo i, sch.hi i)
          simp only [hsch]
          rw [hbF', hword', hbi, hwd']

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.hSchedMC_holds
