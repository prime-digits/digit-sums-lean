import Mathlib
import DigitSums.H4.IntPQUniform
import DigitSums.H4.IntPQC_eq4

/-!
# G2 pairs `d = 2`: `claimPQ_eq4` with the saving chosen before `P` (`H4.IntPQU.eq4PQU_holds`)

Port of `IntPQC_eq4.lean` (top level): `claimPQ_eq4_count` (`Cρ` is a function of `d`),
`claimPQ_eq4_mode` (`κ'` from `inverse_box 5 (3d) 2`, `κ`, `μ = .05`, `u`) and `claimPQ_eq4_holds`
(saving `min κ' (c0/8) / 2`), with `P` introduced after the witnesses.  The proofs below the
witness choices are the public ones verbatim.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQU

open H4.Int H4.IntPQ H4.IntPU
open H4.IntP hiding claimP_eq4_Ico_sum claimP_eq4_R3 claimP_eq4_Xi claimP_eq4_e1 claimP_eq4_e2 claimP_eq4_e3 claimP_eq4_e4 claimP_eq4_hasse_eval claimP_eq4_kbox_card claimP_eq4_mono claimP_eq4_pc claimP_eq4_sum_pi5
open H4.IntQ (muQ BexQ)

noncomputable section

/-- `claimPQ_eq4_count` with `Cρ` chosen before `P`. -/
theorem eq4_countPQU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : d = 2) (u : ℝ) (hu : 0 < u) :
    ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ P : ℤ[X], P.natDegree = d → ∀ (m : ℕ) (E : Finset ℕ),
      HaightOK P.natDegree m E → ∀ (a0 : ℝ → ℝ),
      (∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ a0 s ∧ a0 s ≤ 2 * lam P.natDegree) →
      ∀ (CP : ℕ), ∀ k : ℕ, 1 ≤ k → ∀ η1 χ : ℝ, ∀ ν1 : ℕ, ∀ bands : ℕ → ℕ → Bands,
      (∀ ν, ν1 ≤ ν → ∀ K, Kok b u ν K →
        BandsOKP P ((⟨m, E, a0, k, CP, η1, χ⟩ : PPrm).at b ν K) ν (tv b ν K) (bands ν K)) →
      ∃ ν2 : ℕ, ∀ ν, ν2 ≤ ν → ∀ K, Kok b u ν K →
        ∑ τ ∈ Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K),
          10 * ((τ.1 : ℝ) + τ.2.1) * (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K).base.Δ
          ≤ Cρ * (1 / 10 : ℝ) ^ k := by
  have hd3 : (2 : ℝ) ≤ d := by rw [hd0]; norm_num
  have hlam0 : 0 < lam d := by unfold lam; positivity
  set cL : ℕ := (Icc (0 : ℤ) (lmaxP d)).card with hcL
  set Cρ : ℝ := ((d : ℝ) + 1) ^ 2 * cL * ((d : ℝ) + 1) * ((d : ℝ) + 2) * (10 * d * (2 * lam d))
    with hCρ
  refine ⟨Cρ, by positivity, fun P hPd m E hE a0 ha CP k hk η1 χ ν1 bands hbands => ?_⟩
  subst hPd
  have hd : 2 ≤ P.natDegree := hd0.ge
  set d := P.natDegree with hdd
  have hm : 1 ≤ m := hE.1
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set M' := ((nfold E d).image (· % m)).card with hM'
  have hM'm : 10 * d * M' < m := hE.2.2.2.2
  refine ⟨max ν1 1, fun ν hν K hK => ?_⟩

  set ct := (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K).base with hct
  have hν1 : ν1 ≤ ν := le_trans (le_max_left _ _) hν
  have hνone : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hB : BandsOKP ct.P ct.pr ct.ν (tv b ν K) ct.bd := hbands ν hν1 K hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone (Kok_one_le hb hu hK) hK.2
  have ha0 : 0 ≤ ct.pr.a0 := by
    have := (ha (tv b ν K) ht0 ht2).1
    show 0 ≤ a0 (tv b ν K)
    linarith
  set mk : ℝ := (m : ℝ) ^ k with hmk
  have hmk0 : 0 < mk := by positivity
  set U : Finset ℕ := (range (d + 1)).biUnion (fun r => nfold (digitSet m E k) r) with hU
  set T : Finset (((ℕ × ℕ) × (ℤ × ℕ)) × ℕ) :=
    ((range (d + 1) ×ˢ range (d + 1)) ×ˢ (Icc (0 : ℤ) (lmaxP d) ×ˢ U)) ×ˢ range (d + 2) with hT
  set f : (((ℕ × ℕ) × (ℤ × ℕ)) × ℕ) → ℕ × ℕ × ℤ := fun q =>
    (q.1.1.1, q.1.1.2, ⌈(ν : ℝ) * (2 * lam d * q.1.2.1 - q.1.1.1 * ct.pr.a0 - 0.9 * q.1.1.2
      - lam d * q.1.2.2 / mk)⌉ + (q.2 : ℤ)) with hf
  have hsub : ct.slots ⊆ T.image f := by
    intro τ hτ
    obtain ⟨hr2, hrj, l, hl0, hll, σ, hσ, hlo, hhi⟩ :=
      claimP_eq4_slot_near ct _ hB hνone ha0 hm (by show 1 ≤ P.natDegree; omega) hτ
    have hrj' : τ.1 + τ.2.1 ≤ d := hrj
    set x : ℝ := (ν : ℝ) * (2 * lam d * l - τ.1 * ct.pr.a0 - 0.9 * τ.2.1 - lam d * σ / mk) with hx
    have hlo' : x ≤ τ.2.2 := hlo
    have hhi' : (τ.2.2 : ℝ) ≤ x + ((d : ℝ) + 1) := hhi
    set c := ⌈x⌉ with hc
    have hc1 : c ≤ τ.2.2 := Int.ceil_le.mpr hlo'
    have hc2 : τ.2.2 - c ≤ d + 1 := by
      have h1 : x ≤ (c : ℝ) := Int.le_ceil x
      have h2 : ((τ.2.2 - c : ℤ) : ℝ) ≤ ((d + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h2
    rw [Finset.mem_image]
    refine ⟨(((τ.1, τ.2.1), (l, σ)), (τ.2.2 - c).toNat), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (show τ.1 < d + 1 by omega),
          Finset.mem_range.mpr (show τ.2.1 < d + 1 by omega)⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hl0, hll⟩,
          Finset.mem_biUnion.mpr ⟨τ.1, Finset.mem_range.mpr (by omega), hσ⟩⟩⟩,
        Finset.mem_range.mpr (show (τ.2.2 - c).toNat < d + 2 by omega)⟩
    · simp only [hf]
      rw [Int.toNat_of_nonneg (by omega)]
      ext
      · rfl
      · rfl
      · simp only [← hc]; ring
  have hcardT : (T.card : ℝ) ≤ ((d : ℝ) + 1) ^ 2 * cL * (((d : ℝ) + 1) * ((d : ℝ) * M') ^ k)
      * ((d : ℝ) + 2) := by
    have hUc : (U.card : ℝ) ≤ ((d : ℝ) + 1) * ((d : ℝ) * M') ^ k := by
      have h1 : U.card ≤ ∑ r ∈ range (d + 1), (nfold (digitSet m E k) r).card :=
        Finset.card_biUnion_le
      have h2 : ∀ r ∈ range (d + 1), (nfold (digitSet m E k) r).card ≤ (d * M') ^ k := by
        intro r hr
        exact nfold_digitSet_card_le m d r k hm (by omega) E hE.2.1 hE.2.2.1
          (by have := Finset.mem_range.mp hr; omega)
      have h3 := h1.trans (Finset.sum_le_sum h2)
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h3
      have : ((U.card : ℕ) : ℝ) ≤ ((d + 1) * (d * M') ^ k : ℕ) := by exact_mod_cast h3
      push_cast at this; exact this
    rw [hT, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_range, Finset.card_range]
    push_cast
    rw [← hcL]
    have : (0 : ℝ) ≤ cL := Nat.cast_nonneg _
    have : ((d : ℝ) + 1) * ((d : ℝ) + 1) = ((d : ℝ) + 1) ^ 2 := by ring
    calc ((d : ℝ) + 1) * ((d : ℝ) + 1) * ((cL : ℝ) * (U.card : ℝ)) * ((d : ℝ) + 2)
        ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) * ((cL : ℝ) * (((d : ℝ) + 1) * ((d : ℝ) * M') ^ k))
          * ((d : ℝ) + 2) := by gcongr
      _ = _ := by ring
  have hcardA : ((Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K)).card : ℝ) ≤ T.card := by
    have : (Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K)).card ≤ T.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans
        ((Finset.card_le_card hsub).trans Finset.card_image_le)
    exact_mod_cast this
  have hΔ : ct.Δ = 2 * lam d / mk := rfl
  have hterm : ∀ τ ∈ Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K), 10 * ((τ.1 : ℝ) + τ.2.1) * ct.Δ ≤ 10 * d * (2 * lam d / mk) := by
    intro τ hτ
    have := (ct.claim_eq4_mem_slots (Finset.mem_filter.mp hτ).1).2
    have h : (τ.1 : ℝ) + τ.2.1 ≤ d := by exact_mod_cast this
    rw [hΔ]
    have : 0 ≤ 2 * lam d / mk := by positivity
    nlinarith
  calc ∑ τ ∈ Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K), 10 * ((τ.1 : ℝ) + τ.2.1) * ct.Δ
      ≤ ∑ τ ∈ Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K), 10 * (d : ℝ) * (2 * lam d / mk) := Finset.sum_le_sum hterm
    _ = ((Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K)).card : ℝ) * (10 * d * (2 * lam d / mk)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((d : ℝ) + 1) ^ 2 * cL * (((d : ℝ) + 1) * ((d : ℝ) * M') ^ k) * ((d : ℝ) + 2))
          * (10 * d * (2 * lam d / mk)) := by
        gcongr
        exact hcardA.trans hcardT
    _ = Cρ * (((d : ℝ) * M') ^ k / mk) := by rw [hCρ]; field_simp
    _ ≤ Cρ * (1 / 10 : ℝ) ^ k := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hmk, ← div_pow]
        apply pow_le_pow_left₀ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        have : ((10 * d * M' : ℕ) : ℝ) < m := by exact_mod_cast hM'm
        push_cast at this
        linarith


set_option maxHeartbeats 8000000 in

set_option maxHeartbeats 8000000 in
/-- `claimPQ_eq4_mode` with `κ'` chosen before `P`. -/
theorem eq4_modePQU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : d = 2) (u : ℝ) (hu : 0 < u) (κ : ℝ)
    (hκ : 0 < κ) :
    ∃ κ' : ℝ, 0 < κ' ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      ∀ (pp : PPrm) (bands : ℕ → ℕ → Bands) (A ν1 : ℕ),
      (∀ ν, ν1 ≤ ν → ∀ K, Kok b u ν K →
        (Q2.activeP (claimP_eq4_pc b P pp bands ν K)).card ≤ A ∧
        claimPQ_eq4_SepD (claimP_eq4_pc b P pp bands ν K) κ) →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        claimPQ_eq4_ModeBd (claimP_eq4_pc b P pp bands ν K)
          ⌊(claimP_eq4_pc b P pp bands ν K).Xr ^ (κ / 4)⌋₊
          ((claimP_eq4_pc b P pp bands ν K).Xr ^ (-κ')) := by
  obtain ⟨C0, Kx, hC0, hKx, IB⟩ := inverse_box 5 (3 * d) 2 (by norm_num)
  have hd3 : (2 : ℝ) ≤ d := by rw [hd0]; norm_num
  have hμ : 0 < muQ := by unfold muQ; norm_num
  set m4 : ℝ := min (min κ (muQ)) u / 4 with hm4
  have hm40 : 0 < m4 := by positivity
  refine ⟨m4 / Kx, by positivity, ?_⟩
  intro P hPd hlead
  subst hPd
  have hd : 2 ≤ P.natDegree := hd0.ge
  intro pp bands A ν1 hyp

  have hlead' : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  obtain ⟨νa, ha⟩ := claim_eq4_eventually_large b hb (m4 / Kx) 2 (by positivity)
  obtain ⟨νb, hb'⟩ := claim_eq4_eventually_large b hb (3 * muQ / 4) (2 * C0 + 3)
    (by positivity)
  obtain ⟨νc, hc'⟩ := claim_eq4_eventually_large b hb (κ / 2)
    (2 * C0 * A * (2 ^ P.natDegree * (P.leadingCoeff : ℝ)) + 1) (by positivity)
  obtain ⟨νd, hd'⟩ := claim_eq4_eventually_large b hb (3 * κ / 4) (C0 * 2 ^ P.natDegree + 1)
    (by positivity)
  obtain ⟨νe, he'⟩ := claim_eq4_eventually_large b hb (3 * u / 4) C0 (by positivity)
  refine ⟨max (max ν1 (max νa 1)) (max (max νb νc) (max νd νe)), fun ν hν K hK => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνa : νa ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνb : νb ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνc : νc ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνd : νd ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνe : νe ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  obtain ⟨hcardA, hsep⟩ := hyp ν hν1 K hK
  intro n hn hnz n'
  let pc := claimP_eq4_pc b P pp bands ν K
  have hK1 : 1 ≤ pc.K := Kok_one_le hb hu hK
  have hX2 : (2 : ℝ) ≤ (b : ℝ) ^ ν := by
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    calc (2 : ℝ) ≤ b := hb2
      _ = (b : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (b : ℝ) ^ ν := pow_le_pow_right₀ (by linarith) hνone
  have hKt : ((pc.K : ℝ)) = pc.Xr ^ pc.t := by
    show (K : ℝ) = ((b : ℝ) ^ ν) ^ (Real.logb ((b : ℝ) ^ ν) K)
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
    rw [Real.rpow_logb (by linarith) (by linarith) hK0]
  have hKu : pc.Xr ^ u ≤ pc.K := hK.1
  exact claimPQ_eq4_mode_pc pc hb hd hlead hK1 hKt κ hκ u hu hKu C0 Kx hC0 hKx IB A hcardA hsep
    (ha ν hνa) (hb' ν hνb) (hc' ν hνc) (hd' ν hνd) (he' ν hνe) n hn hnz n'

/-- `claimPQ_eq4`, uniform form: the saving `c1` before `P`. -/
def Eq4PQU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pp => ∃ c1 : ℝ, 0 < c1 ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        (∀ w ∈ ({1, 4} : Finset ℝ),
          (((pcs ν K).xN : ℝ) * (K : ℝ) ^ 2)⁻¹ *
            ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
              ((((Q2.Mset (pcs ν K)).card : ℝ))⁻¹ * ∑ M ∈ Q2.Mset (pcs ν K),
                Q2.W (pcs ν K) w x M k1 k2 - Q2.Z (pcs ν K) w) ^ 2
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)) ∧
        Q2.Z (pcs ν K) 4 ≤ Q2.Z (pcs ν K) 1 ∧ 1 ≤ Q2.Z (pcs ν K) 1))

/-- **PROVED**: `Eq4PQU` (the proof of `claimPQ_eq4_holds`, saving `min κ' (c0/8)/2` before `P`). -/
theorem eq4PQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : d = 2) (u : ℝ) (hu : 0 < u) :
    Eq4PQU b d u := by
  intro m E hE a0 c0 l' ha hc0
  have ha12 : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam d ≤ a0 s ∧ a0 s ≤ 2 * lam d :=
    fun s h0 h2 => ⟨(ha s h0 h2).1, (ha s h0 h2).2.1⟩
  obtain ⟨κ', hκ', Hmode⟩ := eq4_modePQU b hb d hd0 u hu (c0 / 2) (by positivity)
  obtain ⟨Cρ, hCρ, Hcount⟩ := eq4_countPQU b hb d hd0 u hu

  have hζ0 : 0 < c0 / 2 / 4 := by positivity
  set mn : ℝ := min κ' (c0 / 2 / 4) with hmn
  have hmn0 : 0 < mn := lt_min hκ' hζ0
  have hmn1 : mn ≤ κ' := min_le_left _ _
  have hmn2 : mn ≤ c0 / 2 / 4 := min_le_right _ _
  obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one (show 0 < mn / 16 / (Cρ + 1) by positivity)
    (show (1 / 10 : ℝ) < 1 by norm_num)
  refine ⟨max k1 1, fun k hk hl => ⟨1, one_pos, fun η1 _ _ => ⟨1, one_pos, fun χ _ _ => ?_⟩⟩⟩
  refine ⟨mn / 2, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : 2 ≤ P.natDegree := hd0.ge
  dsimp only [pwithCP] at hbands ⊢

  have hk1' : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hρk : Cρ * (1 / 10 : ℝ) ^ k ≤ mn / 16 := by
    have h1 : (1 / 10 : ℝ) ^ k ≤ (1 / 10) ^ k1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_left _ _) hk)
    have h2 : (1 / 10 : ℝ) ^ k1 * (Cρ + 1) < mn / 16 := by
      rwa [lt_div_iff₀ (by positivity)] at hk1
    have h3 : (0 : ℝ) ≤ (1 / 10) ^ k := by positivity
    nlinarith
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  obtain ⟨ν2, hcnt⟩ := Hcount P rfl m E hE a0 ha12 CP k hk1' η1 χ ν1 bands hbands
  obtain ⟨ν3, hsep⟩ := claimPQ_eq4_sepD b hb P hd u hu pp hE c0 hc0 l' ha hl hk1' ν1 bands hbands
  have hm1 : 1 ≤ m := hE.1
  have hlam0 : 0 < lam P.natDegree := by
    unfold lam; have : (2 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
    positivity
  set Δ0 : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔ0def
  have hΔ0 : 0 < Δ0 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    positivity
  have hΔpc : ∀ ν K, (claimP_eq4_pc b P pp bands ν K).base.Δ = Δ0 := fun ν K => rfl
  set A : ℕ := ⌈Cρ / (20 * Δ0)⌉₊ with hA
  have hcard : ∀ ν, max ν2 ν3 ≤ ν → ∀ K, Kok b u ν K →
      (Q2.activeP (claimP_eq4_pc b P pp bands ν K)).card ≤ A := by
    intro ν hν K hK
    have hsum := hcnt ν (le_trans (le_max_left _ _) hν) K hK
    set pc := claimP_eq4_pc b P pp bands ν K
    have hlow := Finset.card_nsmul_le_sum (Q2.activeP pc)
      (fun τ => 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ) (20 * Δ0) (fun τ hτ => by
        have := (pc.base.claim_eq4_mem_slots (Finset.mem_filter.mp hτ).1).1
        have h2 : (2 : ℝ) ≤ τ.1 := by exact_mod_cast this
        have h3 : (0 : ℝ) ≤ τ.2.1 := Nat.cast_nonneg _
        show 20 * Δ0 ≤ 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ
        rw [hΔpc]; nlinarith)
    rw [nsmul_eq_mul] at hlow
    have hp : (1 / 10 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc : ((Q2.activeP pc).card : ℝ) ≤ Cρ / (20 * Δ0) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast hc.trans (Nat.le_ceil _)
  obtain ⟨ν4, Hm⟩ := Hmode P rfl hlead pp bands A (max ν2 ν3)
    (fun ν hν K hK => ⟨hcard ν hν K hK, hsep ν (le_trans (le_max_right _ _) hν) K hK⟩)
  -- smallness of the tent widths
  set q : ℝ := (b : ℝ) ^ (-(20 * Δ0)) with hq
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by linarith) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb1 (by linarith)
  obtain ⟨ν5, hν5⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 8 by norm_num) hq1
  refine ⟨2 * 1 + 32 * (A : ℝ) ^ 2, by positivity,
    max (max ν4 (max ν2 ν3)) ν5, fun ν hν K hK => ?_⟩
  have hν4 : ν4 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν23 : max ν2 ν3 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν5' : ν5 ≤ ν := le_trans (le_max_right _ _) hν
  set pc := claimP_eq4_pc b P pp bands ν K with hpc
  change (∀ w ∈ ({1, 4} : Finset ℝ),
      ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ *
        ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ((((Q2.Mset pc).card : ℝ))⁻¹ * ∑ M ∈ (Q2.Mset pc), Q2.W pc w x M k1 k2 - Q2.Z pc w) ^ 2
        ≤ (2 * 1 + 32 * (A : ℝ) ^ 2) * pc.Xr ^ (-(mn / 2))) ∧ Q2.Z pc 4 ≤ Q2.Z pc 1 ∧ 1 ≤ Q2.Z pc 1
  have hbc : 2 ≤ pc.b := hb
  refine ⟨fun w hw => ?_, claimPQ_eq4_Z_bounds pc hbc⟩
  have hw' : w = 1 ∨ w = 4 := by simpa using hw
  have hw1 : 1 ≤ w := by rcases hw' with h | h <;> rw [h] <;> norm_num
  have hw4 : w ≤ 4 := by rcases hw' with h | h <;> rw [h] <;> norm_num
  have hY1 : 1 ≤ pc.Xr := pc.base.claim_eq4_Xr_ge_one hbc
  have hY0 : 0 < pc.Xr := by linarith
  have hσ : ∀ τ : (Q2.activeP pc), claimPQ_eq4_sg pc w τ ≤ 1 / 2 := by
    intro τ
    have h2 : (2 : ℝ) ≤ τ.1.1 := by
      exact_mod_cast (pc.base.claim_eq4_mem_slots (Finset.mem_filter.mp τ.2).1).1
    have h3 : (0 : ℝ) ≤ τ.1.2.1 := Nat.cast_nonneg _
    have hle : pc.base.sig τ.1 ≤ pc.Xr ^ (-(20 * Δ0)) := by
      unfold Ctx.sig
      apply Real.rpow_le_rpow_of_exponent_le hY1
      rw [hΔpc]; nlinarith
    have hXq : pc.Xr ^ (-(20 * Δ0)) = q ^ ν := by
      show ((b : ℝ) ^ ν) ^ (-(20 * Δ0)) = _
      rw [hq, ← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_natCast (b : ℝ) ν,
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), mul_comm]
    have hqν : q ^ ν ≤ q ^ ν5 := pow_le_pow_of_le_one hq0 hq1.le hν5'
    have hs0 := (pc.base.claim_eq4_sig_pos hbc τ.1).le
    show w * pc.base.sig τ.1 ≤ 1 / 2
    nlinarith
  have hσ0 : ∀ τ, 0 < claimPQ_eq4_sg pc w τ := claimPQ_eq4_sg_pos pc hbc w (by linarith)
  have hM := claimPQ_eq4_Mset_nonempty pc.base hbc
  have hX : 0 < pc.xN := by
    unfold PCtx.xN PCtx.Xn; have : 0 < b ^ ν := pow_pos (by omega) _
    show 0 < 4 * b * b ^ ν
    positivity
  have hK0 : 0 < pc.K := Kok_one_le hb hu hK
  set N : ℕ := ⌊pc.Xr ^ (c0 / 2 / 4)⌋₊ with hN
  set β : ℝ := 1 * pc.Xr ^ (-κ') with hβ
  have hβ0 : 0 ≤ β := mul_nonneg zero_le_one (Real.rpow_nonneg hY0.le _)
  have hcore := claimPQ_eq4_core pc hbc w (by linarith) hσ N β hβ0 hM hX hK0 (by
    rw [hβ, one_mul]; exact Hm ν hν4 K hK)
  refine hcore.trans ?_
  have hmass0 : 0 ≤ claimP_eq4_mass (claimPQ_eq4_sg pc w) :=
    Finset.prod_nonneg fun τ _ => (inv_pos.mpr (hσ0 τ)).le
  have hmass : claimP_eq4_mass (claimPQ_eq4_sg pc w) ≤ pc.Xr ^ (mn / 16) := by
    refine (claimPQ_eq4_mass_le pc hbc w hw1).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hY1
    exact (hcnt ν (le_trans (le_max_left _ _) hν23) K hK).trans hρk
  have hε0 : 0 ≤ claimP_eq4_mass (claimPQ_eq4_sg pc w) - claimP_eq4_tmass (claimPQ_eq4_sg pc w) N := by
    linarith [claimP_eq4_tmass_le _ hσ0 hσ N]
  have hε : claimP_eq4_mass (claimPQ_eq4_sg pc w) - claimP_eq4_tmass (claimPQ_eq4_sg pc w) N
      ≤ (A : ℝ) * claimP_eq4_mass (claimPQ_eq4_sg pc w) ^ 3 / ((N : ℝ) + 1) := by
    refine (claimP_eq4_eps_le _ hσ0 hσ N).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Fintype.card_coe]
    exact_mod_cast hcard ν hν23 K hK
  have hNb : pc.Xr ^ (c0 / 2 / 4) ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  exact claimP_eq4_final_arith pc.Xr _ _ β 1 A ((N : ℝ) + 1) (mn / 16) (c0 / 2 / 4) κ' (mn / 2)
    hY1 hmass0 hmass hε0 hε (by positivity) hNb zero_le_one rfl (by linarith) (by linarith)

/-- **PROVED**: `MassPQU` (proof of `claimPQ_mass_of`, saving `c1/2` before `P`). -/
theorem massPQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (u : ℝ) (hu : 0 < u) :
    MassPQU b d u := by
  refine pregimeQU_mono (eq4PQU_holds b hb d hd u hu) ?_
  rintro pp ⟨c1, hc1, F⟩
  refine ⟨c1 / 2, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hB
  obtain ⟨C, hC, ν0, H⟩ := F P hPd hlead CP hCP ν1 bands hB
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ν0, fun ν hν K hK => ?_⟩
  obtain ⟨h4, -, hZ1⟩ := H ν hν K hK

  have h4' := h4 1 (by simp)
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hXn : pc.Xn = b ^ ν := rfl
  have hXpos : 0 < pc.Xn := by rw [hXn]; exact pow_pos (by omega) _
  have hxN : pc.xN = 4 * b * pc.Xn := rfl
  have hxNpos : 0 < pc.xN := by
    rw [hxN]; have : 0 < b := by omega
    positivity
  have hkc : pc.kbox.card = K := by
    show (Finset.Ico K (2 * K)).card = K
    simp; omega
  set s : Finset (ℕ × ℕ × ℕ) := pc.kbox ×ˢ (pc.kbox ×ˢ Finset.range pc.xN) with hs
  have hscard : s.card = K * (K * pc.xN) := by
    rw [hs, Finset.card_product, Finset.card_product, hkc, Finset.card_range]
  have hsne : s.Nonempty := by
    rw [← Finset.card_pos, hscard]
    have : 0 < K := hK1
    have := hxNpos
    positivity
  have hscardR : ((s.card : ℕ) : ℝ) = (pc.xN : ℝ) * (K : ℝ) ^ 2 := by
    rw [hscard]; push_cast; ring
  set Z := Q2.Z pc 1 with hZdef
  set f : ℕ × ℕ × ℕ → ℝ := fun p =>
    ((Q2.Mset pc).card : ℝ)⁻¹ * ∑ M ∈ Q2.Mset pc, Q2.W pc 1 (p.2.2 : ℤ) M p.1 p.2.1 with hf
  have hZ0 : Z ≠ 0 := by have : (1:ℝ) ≤ Z := hZ1; linarith
  have hsumeq : ∀ (g : ℕ → ℕ → ℕ → ℝ),
      ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, g k1 k2 x
        = ∑ p ∈ s, g p.1 p.2.1 p.2.2 := by
    intro g
    rw [hs, Finset.sum_product]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.sum_product]
  have hjw : ∀ k1 k2 x, x ∈ Finset.range pc.xN →
      ∑ M ∈ Q2.Mset pc, Q2.jw pc (x : ℤ) M k1 k2
        = f (k1, k2, x) / Z / ((pc.xN : ℝ) * (K : ℝ) ^ 2) := by
    intro k1 k2 x hx
    have hx' : 0 ≤ (x : ℤ) ∧ (x : ℤ) < (pc.xN : ℤ) := by
      rw [Finset.mem_range] at hx
      exact ⟨by positivity, by exact_mod_cast hx⟩
    simp only [Q2.jw, Q2.Wext, if_pos hx', hf]
    rw [← Finset.sum_div, ← Finset.sum_div]
    have hX0 : (pc.xN : ℝ) ≠ 0 := by exact_mod_cast hxNpos.ne'
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    by_cases hc : ((Q2.Mset pc).card : ℝ) = 0
    · simp [hc]
    · have hKK : pc.K = K := rfl
      have hZZ : Q2.Z pc 1 = Z := rfl
      rw [hKK, hZZ]
      field_simp
  have hS : ((s.card : ℝ))⁻¹ * ∑ p ∈ s, (f p - Z) ^ 2 ≤ C * ((b : ℝ) ^ ν) ^ (-c1) := by
    rw [hscardR, ← hsumeq (fun k1 k2 x => (f (k1, k2, x) - Z) ^ 2)]
    exact h4'
  obtain ⟨hm1, hm2⟩ := claimP_mass_core s hsne f Z _ hZ1 hS
  have hsq : Real.sqrt (C * ((b : ℝ) ^ ν) ^ (-c1))
      = Real.sqrt C * ((b : ℝ) ^ ν) ^ (-(c1 / 2)) := by
    rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow (((b : ℝ) ^ ν) ^ (-c1)),
      ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  rw [hsq] at hm1 hm2
  have hNr : (0 : ℝ) < (pc.xN : ℝ) * (K : ℝ) ^ 2 := by
    have : (0:ℝ) < pc.xN := by exact_mod_cast hxNpos
    have : (0:ℝ) < K := by exact_mod_cast hK1
    positivity
  rw [hscardR] at hm1 hm2
  constructor
  · have e1 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ Q2.Mset pc, Q2.jw pc (x : ℤ) M k1 k2 - 1
        = ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ * ∑ p ∈ s, (f p / Z - 1) := by
      rw [hsumeq (fun k1 k2 x => ∑ M ∈ Q2.Mset pc, Q2.jw pc (x : ℤ) M k1 k2)]
      rw [Finset.sum_congr rfl (fun p hp => by
        have hx : p.2.2 ∈ Finset.range pc.xN := (Finset.mem_product.1 (Finset.mem_product.1 hp).2).2
        exact hjw p.1 p.2.1 p.2.2 hx), Finset.sum_sub_distrib]
      have hc : ∑ p ∈ s, (1:ℝ) = (pc.xN : ℝ) * (K : ℝ) ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact hscardR
      rw [hc, ← Finset.sum_div]
      field_simp
    show |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ Q2.Mset pc, Q2.jw pc (x : ℤ) M k1 k2 - 1| ≤ _
    rw [e1]; exact hm1
  · have e2 : ∀ p ∈ s,
        |∑ M ∈ Q2.Mset pc, Q2.jw pc (p.2.2 : ℤ) M p.1 p.2.1 - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹|
          = ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ * |f p / Z - 1| := by
      intro p hp
      have hx : p.2.2 ∈ Finset.range pc.xN := (Finset.mem_product.1 (Finset.mem_product.1 hp).2).2
      rw [hjw p.1 p.2.1 p.2.2 hx]
      have : f p / Z / ((pc.xN : ℝ) * (K : ℝ) ^ 2) - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹
          = ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ * (f p / Z - 1) := by ring
      rw [this, abs_mul, abs_of_pos (inv_pos.mpr hNr)]
    show ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          |∑ M ∈ Q2.Mset pc, Q2.jw pc (x : ℤ) M k1 k2 - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹| ≤ _
    rw [hsumeq (fun k1 k2 x => |∑ M ∈ Q2.Mset pc, Q2.jw pc (x : ℤ) M k1 k2
        - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹|), Finset.sum_congr rfl e2, ← Finset.mul_sum]
    exact hm2

end

end H4.IntPQU

#print axioms H4.IntPQU.eq4_countPQU
#print axioms H4.IntPQU.eq4_modePQU
#print axioms H4.IntPQU.eq4PQU_holds

#print axioms H4.IntPQU.massPQU_holds
