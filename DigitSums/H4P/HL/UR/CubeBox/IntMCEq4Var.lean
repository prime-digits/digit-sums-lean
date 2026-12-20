import DigitSums.H4P.HL.UR.CubeBox.IntMCEq4Core

/-!
# G4 corner family (thread mcA): the `S⁺` rerun of (4), counting, separation, assembly

* PROVED `countP` (port of `IntU.eq4_countU`): `Σ_{activeP} 10(r + j')Δ ≤ Cρ⁺ 10^{-k}` with
  `Cρ⁺ = (d + 1) Cρ` and `Cρ⁺` before `P` (each `S⁺` slot is an INT slot with a `j' ≤ d`);
* PROVED `sepDP_holds` (port of `claim_eq4_sepD`): under `SepOK⁺` the active `S⁺` exponents
  satisfy `(c₀/2)ν ≤ D ≤ (d − r − j' + rμ − c₀/2)ν`;
* OPEN `ModeMC` (closed `Prop`, G3-CORNERS §4/§14): the mode bound for `S⁺` (a non-zero mode, grouped
  per `(r, j')` with `m^{-(j'-j)}`, has power-small `(x, M, M')` mean), `κ'` and the offset exponent
  before `P` (the analogue of `IntU.eq4_modeU`);
* PROVED `eq4MCP_of_mode : ModeMC → Eq4MCP` (port of `IntU.eq4_varianceU` through `MC.coreP`),
  and `mcSingle_of_openM` (the `RegimeUP` assembly with `ModeMC` in place of the mass node).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4 H4.Int H4.IntU
open scoped Classical

/-- separation of the active `S⁺` exponents from both ends. -/
def SepDP (ct : Ctx) (κ : ℝ) : Prop :=
  ∀ τ ∈ MC.activeP ct, κ * ct.ν ≤ (τ.2.2.2 : ℝ) ∧
    (τ.2.2.2 : ℝ) ≤ ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d - κ) * ct.ν

theorem countP (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (m : ℕ)
    (E : Finset ℕ) (hE : HaightOK d m E) (a0 : ℝ) (ha1 : lam d ≤ a0)
    (ha2 : a0 ≤ 2 * lam d) :
    ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ P : ℤ[X], P.natDegree = d → ∀ CP : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ η1 χ : ℝ,
      ∀ ν1 : ℕ, ∀ bands : ℕ → Bands,
      (∀ ν, ν1 ≤ ν → BandsOK P ⟨m, E, a0, k, CP, η1, χ⟩ ν (bands ν)) →
      ∃ ν2 : ℕ, ∀ ν, ν2 ≤ ν →
        ∑ τ ∈ MC.activeP (claim_eq4_ct b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν),
          10 * ((τ.1 : ℝ) + τ.2.2.1) * (claim_eq4_ct b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν).Δ
          ≤ Cρ * (1 / 10 : ℝ) ^ k := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam0 : 0 < lam d := by unfold lam; positivity
  have ha0 : 0 ≤ a0 := by linarith
  have hm : 1 ≤ m := hE.1
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set M' := ((nfold E d).image (· % m)).card with hM'
  have hM'm : 10 * d * M' < m := hE.2.2.2.2
  set cL : ℕ := (Icc (0 : ℤ) (lmax d)).card with hcL
  set Cρ : ℝ := ((d : ℝ) + 1) * (((d : ℝ) + 1) ^ 2 * cL * ((d : ℝ) + 1) * ((d : ℝ) + 2)
    * (10 * d * (2 * lam d))) with hCρ
  refine ⟨Cρ, by positivity, fun P hPd CP k hk η1 χ ν1 bands hbands => ?_⟩
  subst hPd
  set d := P.natDegree with hdd
  refine ⟨max ν1 1, fun ν hν => ?_⟩
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  set ct := claim_eq4_ct b P pr bands ν with hct
  have hν1 : ν1 ≤ ν := le_trans (le_max_left _ _) hν
  have hνone : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hB : BandsOK ct.P ct.pr ct.ν ct.bd := hbands ν hν1
  set mk : ℝ := (m : ℝ) ^ k with hmk
  have hmk0 : 0 < mk := by positivity
  set U : Finset ℕ := (range (d + 1)).biUnion (fun r => nfold (digitSet m E k) r) with hU
  set T : Finset (((ℕ × ℕ) × (ℤ × ℕ)) × ℕ) :=
    ((range (d + 1) ×ˢ range (d + 1)) ×ˢ (Icc (0 : ℤ) (lmax d) ×ˢ U)) ×ˢ range (d + 2) with hT
  set f : (((ℕ × ℕ) × (ℤ × ℕ)) × ℕ) → ℕ × ℕ × ℤ := fun q =>
    (q.1.1.1, q.1.1.2, ⌈(ν : ℝ) * (2 * lam d * q.1.2.1 - q.1.1.1 * a0 - 0.9 * q.1.1.2
      - lam d * q.1.2.2 / mk)⌉ + (q.2 : ℤ)) with hf
  have hsub : ct.slots ⊆ T.image f := by
    intro τ hτ
    obtain ⟨hr2, hrj, l, hl0, hll, σ, hσ, hlo, hhi⟩ :=
      ct.claim_eq4_slot_near hB hνone ha0 hm (by show 1 ≤ P.natDegree; omega) hτ
    have hrj' : τ.1 + τ.2.1 ≤ d := hrj
    set x : ℝ := (ν : ℝ) * (2 * lam d * l - τ.1 * a0 - 0.9 * τ.2.1 - lam d * σ / mk) with hx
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
  have hslots : (ct.slots.card : ℝ) ≤ T.card := by
    have : ct.slots.card ≤ T.card := (Finset.card_le_card hsub).trans Finset.card_image_le
    exact_mod_cast this
  have hcardA : ((MC.activeP ct).card : ℝ) ≤ ((d : ℝ) + 1) * T.card := by
    have h1 : (MC.activeP ct).card ≤ ct.slots.card * (ct.d + 1) := by
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      refine Finset.card_image_le.trans ?_
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Finset.card_range]
    have h2 : ((MC.activeP ct).card : ℝ) ≤ (ct.slots.card : ℝ) * ((d : ℝ) + 1) := by
      have : ((MC.activeP ct).card : ℝ) ≤ ((ct.slots.card * (ct.d + 1) : ℕ) : ℝ) := by
        exact_mod_cast h1
      rw [Nat.cast_mul] at this
      have hdd' : ((ct.d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; rfl
      rw [hdd'] at this; exact this
    nlinarith
  have hΔ : ct.Δ = 2 * lam d / mk := rfl
  have hterm : ∀ τ ∈ MC.activeP ct, 10 * ((τ.1 : ℝ) + τ.2.2.1) * ct.Δ
      ≤ 10 * d * (2 * lam d / mk) := by
    intro τ hτ
    have := (MC.mem_activeP ct hτ).2.2
    have h : (τ.1 : ℝ) + τ.2.2.1 ≤ d := by exact_mod_cast this
    rw [hΔ]
    have : 0 ≤ 2 * lam d / mk := by positivity
    nlinarith
  calc ∑ τ ∈ MC.activeP ct, 10 * ((τ.1 : ℝ) + τ.2.2.1) * ct.Δ
      ≤ ∑ τ ∈ MC.activeP ct, 10 * (d : ℝ) * (2 * lam d / mk) := Finset.sum_le_sum hterm
    _ = ((MC.activeP ct).card : ℝ) * (10 * d * (2 * lam d / mk)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((d : ℝ) + 1) * (((d : ℝ) + 1) ^ 2 * cL * (((d : ℝ) + 1) * ((d : ℝ) * M') ^ k)
          * ((d : ℝ) + 2))) * (10 * d * (2 * lam d / mk)) := by
        gcongr
        exact hcardA.trans (mul_le_mul_of_nonneg_left hcardT (by positivity))
    _ = Cρ * (((d : ℝ) * M') ^ k / mk) := by rw [hCρ]; field_simp
    _ ≤ Cρ * (1 / 10 : ℝ) ^ k := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hmk, ← div_pow]
        apply pow_le_pow_left₀ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        have : ((10 * d * M' : ℕ) : ℝ) < m := by exact_mod_cast hM'm
        push_cast at this
        linarith


theorem sepDP_holds (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (pr : Prm)
    (hE : HaightOK P.natDegree pr.m pr.E) (ha1 : lam P.natDegree ≤ pr.a0)
    (ha2 : pr.a0 ≤ 2 * lam P.natDegree) (c0 : ℝ) (hc0 : 0 < c0) (l' : ℕ)
    (hs : SepOKPlus P.natDegree pr.m pr.E pr.a0 c0 l') (hl : l' ≤ pr.k) (hk : 1 ≤ pr.k)
    (ν1 : ℕ) (bands : ℕ → Bands) (hbands : ∀ ν, ν1 ≤ ν → BandsOK P pr ν (bands ν)) :
    ∃ ν2 : ℕ, ∀ ν, ν2 ≤ ν → SepDP (claim_eq4_ct b P pr bands ν) (c0 / 2) := by
  have hd3 : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
  have hlam0 : 0 < lam P.natDegree := by unfold lam; positivity
  have ha0 : 0 ≤ pr.a0 := by linarith
  have hm : 1 ≤ pr.m := hE.1
  set N0 : ℕ := ⌈2 * ((P.natDegree : ℝ) + 1) / c0⌉₊ with hN0
  refine ⟨max (max ν1 1) N0, fun ν hν τ hτ => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνN : N0 ≤ ν := le_trans (le_max_right _ _) hν
  set ct := claim_eq4_ct b P pr bands ν with hct
  have hB : BandsOK ct.P ct.pr ct.ν ct.bd := hbands ν hν1
  have hact := (Finset.mem_filter.mp hτ).2
  obtain ⟨hτs, hjj, hrj'⟩ := MC.mem_slotsP ct (Finset.mem_filter.mp hτ).1
  obtain ⟨hr2, hrj, l, hl0, hll, σ, hσ, hlo, hhi⟩ :=
    ct.claim_eq4_slot_near hB hνone ha0 hm (by show 1 ≤ P.natDegree; omega) hτs
  have hsep := hs pr.k hl τ.1 τ.2.1 τ.2.2.1 hr2 hjj hrj' l hl0 hll σ hσ
  set v : ℝ := 2 * lam P.natDegree * l - τ.1 * pr.a0 - 0.9 * τ.2.1
    - lam P.natDegree * σ / (pr.m : ℝ) ^ pr.k with hv
  have hνR : (ν : ℝ) ≥ 2 * ((P.natDegree : ℝ) + 1) / c0 := by
    have h1 : ((N0 : ℕ) : ℝ) ≤ ν := by exact_mod_cast hνN
    exact le_trans (Nat.le_ceil _) h1
  have hνc : 2 * ((P.natDegree : ℝ) + 1) ≤ c0 * ν := by
    rw [ge_iff_le, div_le_iff₀ hc0] at hνR; linarith
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
  change (ν : ℝ) * v ≤ τ.2.2.2 at hlo
  change (τ.2.2.2 : ℝ) ≤ (ν : ℝ) * v + ((P.natDegree : ℝ) + 1) at hhi
  change 0 < τ.2.2.2 ∧ (τ.2.2.2 : ℝ) < ((P.natDegree : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu P.natDegree) * ν at hact
  change c0 / 2 * ν ≤ (τ.2.2.2 : ℝ) ∧
    (τ.2.2.2 : ℝ) ≤ ((P.natDegree : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu P.natDegree - c0 / 2) * ν
  set Q : ℝ := (P.natDegree : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu P.natDegree with hQ
  have hD0 : (0 : ℝ) < τ.2.2.2 := by exact_mod_cast hact.1
  have hsep1 : c0 ≤ |v| := hsep.1
  have hsep2 : c0 ≤ |v - Q| := hsep.2
  have hvpos : c0 ≤ v := by
    rcases le_abs'.mp hsep1 with h | h
    · exfalso
      have : (ν : ℝ) * v ≤ (ν : ℝ) * (-c0) := mul_le_mul_of_nonneg_left (by linarith) hν0
      nlinarith
    · exact h
  have hvQ : v ≤ Q - c0 := by
    rcases le_abs'.mp hsep2 with h | h
    · linarith
    · exfalso
      have : (ν : ℝ) * (Q + c0) ≤ (ν : ℝ) * v := mul_le_mul_of_nonneg_left (by linarith) hν0
      nlinarith [hact.2]
  constructor
  · have : (ν : ℝ) * c0 ≤ (ν : ℝ) * v := mul_le_mul_of_nonneg_left hvpos hν0
    nlinarith
  · have : (ν : ℝ) * v ≤ (ν : ℝ) * (Q - c0) := mul_le_mul_of_nonneg_left hvQ hν0
    nlinarith


/-- **OPEN** (G3-CORNERS §4, §14): the `S⁺` mode bound, the analogue of `IntU.eq4_modeU`. Given the
separation `κ`, a saving `κ'` and an offset exponent `η` are fixed before `P`; for every `P` of
degree `d` (lead `> 0`), every choice and band family with at most `A` active `S⁺` slots, all
separated by `κ`, every admissible family `(m, ρ)` and every mode `n` of the box `|n| ≤ X^{κ/4}`
that is not a zero mode (some grouped coefficient `G_{r j'}(n) ≠ 0`), the `(x, M, M')` mean of
`e(Φ_n(x, M) − Φ_{n'}(x, M'))` is at most `X^{-κ'}`. -/
def ModeMC (b d q : ℕ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ κ' : ℝ, 0 < κ' ∧ ∃ η : ℝ, 0 < η ∧
    ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → ∀ (pr : Prm) (bands : ℕ → Bands) (A ν1 : ℕ),
      (∀ ν, ν1 ≤ ν → (MC.activeP (claim_eq4_ct b P pr bands ν)).card ≤ A ∧
        SepDP (claim_eq4_ct b P pr bands ν) κ) →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ mf : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η mf ρ →
        ∀ n ∈ MC.boxP (claim_eq4_ct b P pr bands ν)
            ⌊(claim_eq4_ct b P pr bands ν).Xr ^ (κ / 4)⌋₊,
          ¬ MC.zeroModeP (claim_eq4_ct b P pr bands ν) mf n → ∀ n' : _ → ℤ,
          ‖((range (4 * (claim_eq4_ct b P pr bands ν).Xn)).card : ℂ)⁻¹ *
            (((claim_eq4_ct b P pr bands ν).Mset.card : ℂ) ^ 2)⁻¹ *
            ∑ x ∈ range (4 * (claim_eq4_ct b P pr bands ν).Xn),
              ∑ M ∈ (claim_eq4_ct b P pr bands ν).Mset,
                ∑ M' ∈ (claim_eq4_ct b P pr bands ν).Mset,
                  Spec.e (MC.PhiM (claim_eq4_ct b P pr bands ν) mf ρ n x M -
                    MC.PhiM (claim_eq4_ct b P pr bands ν) mf ρ n' x M')‖
            ≤ (claim_eq4_ct b P pr bands ν).Xr ^ (-κ')

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on `ModeMC`): the `S⁺` variance bound (4) in `RegimeUP` form (port of
`IntU.eq4_varianceU`: `k` is chosen after the `SepOK⁺` constant `c₀`, so that the mass exponent
`Cρ⁺ 10^{-k}` is small against `min(κ'(c₀/2), c₀/8)`). -/
theorem eq4MCP_of_mode (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) (hmode : ModeMC b d q) :
    Eq4MCP b d q := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨κ', hκ', ηm, hηm, Hmode⟩ := hmode (c0 / 2) (by positivity)
  obtain ⟨Cρ, hCρ, Hcount⟩ := countP b hb d hd m E hE a0 ha1 ha2
  have hζ0 : 0 < c0 / 2 / 4 := by positivity
  set mn : ℝ := min κ' (c0 / 2 / 4) with hmn
  have hmn0 : 0 < mn := lt_min hκ' hζ0
  have hmn1 : mn ≤ κ' := min_le_left _ _
  have hmn2 : mn ≤ c0 / 2 / 4 := min_le_right _ _
  obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one (show 0 < mn / 16 / (Cρ + 1) by positivity)
    (show (1 / 10 : ℝ) < 1 by norm_num)
  refine ⟨max k1 1, fun k hk hl => ⟨1, one_pos, fun η1 _ _ => ⟨1, one_pos, fun χ _ _ => ?_⟩⟩⟩
  refine ⟨mn / 2, by positivity, ηm, hηm, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hk1' : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hρk : Cρ * (1 / 10 : ℝ) ^ k ≤ mn / 16 := by
    have h1 : (1 / 10 : ℝ) ^ k ≤ (1 / 10) ^ k1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_left _ _) hk)
    have h2 : (1 / 10 : ℝ) ^ k1 * (Cρ + 1) < mn / 16 := by
      rwa [lt_div_iff₀ (by positivity)] at hk1
    have h3 : (0 : ℝ) ≤ (1 / 10) ^ k := by positivity
    nlinarith
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  obtain ⟨ν2, hcnt⟩ := Hcount P rfl CP k hk1' η1 χ ν1 bands hbands
  obtain ⟨ν3, hsep⟩ := sepDP_holds b hb P hd pr hE ha1 ha2 c0 hc0 l' hs hl hk1' ν1 bands hbands
  have hm1 : 1 ≤ m := hE.1
  have hΔ0 : 0 < Dl P.natDegree pr := by
    unfold Dl lam
    have : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
    have : (1 : ℝ) ≤ (pr.m : ℝ) := by exact_mod_cast hm1
    positivity
  set A : ℕ := ⌈Cρ / (20 * Dl P.natDegree pr)⌉₊ with hA
  have hcard : ∀ ν, max ν2 ν3 ≤ ν → (MC.activeP (claim_eq4_ct b P pr bands ν)).card ≤ A := by
    intro ν hν
    have hsum := hcnt ν (le_trans (le_max_left _ _) hν)
    set ct := claim_eq4_ct b P pr bands ν
    have hΔ : ct.Δ = Dl P.natDegree pr := rfl
    have hlow := Finset.card_nsmul_le_sum (MC.activeP ct)
      (fun τ => 10 * ((τ.1 : ℝ) + τ.2.2.1) * ct.Δ) (20 * Dl P.natDegree pr) (fun τ hτ => by
        have := (MC.mem_activeP ct hτ).1
        have h2 : (2 : ℝ) ≤ τ.1 := by exact_mod_cast this
        have h3 : (0 : ℝ) ≤ τ.2.2.1 := Nat.cast_nonneg _
        rw [hΔ]; nlinarith)
    rw [nsmul_eq_mul] at hlow
    have hp : (1 / 10 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc : ((MC.activeP ct).card : ℝ) ≤ Cρ / (20 * Dl P.natDegree pr) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast hc.trans (Nat.le_ceil _)
  obtain ⟨ν4, Hm⟩ := Hmode P rfl hlead pr bands A (max ν2 ν3)
    (fun ν hν => ⟨hcard ν hν, hsep ν (le_trans (le_max_right _ _) hν)⟩)
  -- smallness of the tent widths
  set qq : ℝ := (b : ℝ) ^ (-(20 * Dl P.natDegree pr)) with hq
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hq0 : 0 ≤ qq := Real.rpow_nonneg (by linarith) _
  have hq1 : qq < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb1 (by linarith)
  obtain ⟨ν5, hν5⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 8 by norm_num) hq1
  set C : ℝ := 1 with hCdef
  have hC : (0 : ℝ) ≤ C := zero_le_one
  refine ⟨2 * C + 8 * (A : ℝ) ^ 2, by positivity,
    max (max ν4 (max ν2 ν3)) ν5, fun ν hν mf ρ hF w hw => ?_⟩
  have hν4 : ν4 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν23 : max ν2 ν3 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν5' : ν5 ≤ ν := le_trans (le_max_right _ _) hν
  have hmf : mf ≠ 0 := by have := hF.1; omega
  set ct := claim_eq4_ct b P pr bands ν with hct
  change ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn),
      ((ct.Mset.card : ℝ)⁻¹ * ∑ M ∈ ct.Mset, MC.WP ct mf ρ w x M - MC.ZP ct mf w) ^ 2
    ≤ (2 * C + 8 * (A : ℝ) ^ 2) * ct.Xr ^ (-(mn / 2))
  have hbc : 2 ≤ ct.b := hb
  have hw' : w = 1 ∨ w = 4 := by simpa using hw
  have hw1 : 1 ≤ w := by rcases hw' with h | h <;> rw [h] <;> norm_num
  have hY1 := ct.claim_eq4_Xr_ge_one hbc
  have hY0 : 0 < ct.Xr := by linarith
  have hσ : ∀ τ : MC.activeP ct, w * MC.sigP ct τ.1 ≤ 1 / 2 := by
    intro τ
    have h2 : (2 : ℝ) ≤ τ.1.1 := by exact_mod_cast (MC.mem_activeP ct τ.2).1
    have h3 : (0 : ℝ) ≤ τ.1.2.2.1 := Nat.cast_nonneg _
    have hle : MC.sigP ct τ.1 ≤ ct.Xr ^ (-(20 * Dl P.natDegree pr)) := by
      unfold MC.sigP
      apply Real.rpow_le_rpow_of_exponent_le hY1
      have : ct.Δ = Dl P.natDegree pr := rfl
      rw [this]; nlinarith
    have hXq : ct.Xr ^ (-(20 * Dl P.natDegree pr)) = qq ^ ν := by
      show ((b : ℝ) ^ ν) ^ (-(20 * Dl P.natDegree pr)) = _
      rw [hq, ← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_natCast (b : ℝ) ν,
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), mul_comm]
    have hqν : qq ^ ν ≤ qq ^ ν5 := pow_le_pow_of_le_one hq0 hq1.le hν5'
    have hs0 := (MC.sigP_pos ct hbc τ.1).le
    have hw4 : w ≤ 4 := by rcases hw' with h | h <;> rw [h] <;> norm_num
    nlinarith
  have hM := ct.claim_eq4_Mset_nonempty hbc
  have hX : 0 < ct.Xn := pow_pos (by omega) _
  set N : ℕ := ⌊ct.Xr ^ (c0 / 2 / 4)⌋₊ with hN
  set β : ℝ := C * ct.Xr ^ (-κ') with hβ
  have hβ0 : 0 ≤ β := mul_nonneg hC (Real.rpow_nonneg hY0.le _)
  have hpair : ∀ n ∈ MC.boxP ct N \ (MC.boxP ct N).filter (MC.zeroModeP ct mf),
      ∀ n' ∈ MC.boxP ct N \ (MC.boxP ct N).filter (MC.zeroModeP ct mf),
      ‖((range (4 * ct.Xn)).card : ℂ)⁻¹ * ((ct.Mset.card : ℂ) ^ 2)⁻¹ *
        ∑ x ∈ range (4 * ct.Xn), ∑ m ∈ ct.Mset, ∑ m' ∈ ct.Mset,
          Spec.e (MC.PhiM ct mf ρ n x m - MC.PhiM ct mf ρ n' x m')‖ ≤ β := by
    intro n hn n' _
    have hn1 : n ∈ MC.boxP ct N := (Finset.mem_sdiff.mp hn).1
    have hn2 : ¬ MC.zeroModeP ct mf n := fun h =>
      (Finset.mem_sdiff.mp hn).2 (Finset.mem_filter.mpr ⟨hn1, h⟩)
    refine (Hm ν hν4 mf ρ hF n hn1 hn2 n').trans (le_of_eq ?_)
    rw [hβ, hCdef, one_mul]
  have hcore := MC.coreP ct mf ρ hmf hbc w (by linarith) hσ N β hβ0 hM hX hpair
  refine hcore.trans ?_
  have hmass0 : 0 ≤ MC.massP ct w :=
    Finset.prod_nonneg fun τ _ => (inv_pos.mpr (mul_pos (by linarith)
      (MC.sigP_pos ct hbc τ.1))).le
  have hmass : MC.massP ct w ≤ ct.Xr ^ (mn / 16) := by
    refine (MC.massP_le ct hbc w hw1).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hY1
    exact (hcnt ν (le_trans (le_max_left _ _) hν23)).trans hρk
  have hε0 : 0 ≤ MC.massP ct w - MC.tmassP ct w N := by
    linarith [MC.tmassP_le ct hbc w (by linarith) hσ N]
  have hε : MC.massP ct w - MC.tmassP ct w N
      ≤ (A : ℝ) * MC.massP ct w ^ 3 / ((N : ℝ) + 1) := by
    refine (MC.epsP_le ct hbc w hw1 hσ N).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hcard ν hν23
  have hNb : ct.Xr ^ (c0 / 2 / 4) ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  exact claim_eq4_final_arith ct.Xr _ _ β C A ((N : ℝ) + 1) (mn / 16) (c0 / 2 / 4) κ' (mn / 2)
    hY1 hmass0 hmass hε0 hε (by positivity) hNb hC rfl (by linarith) (by linarith)

/-- **G4 assembly with the mode bound** (PROVED): `ModeMC` (with `StabilityMCP` and the seven other
family nodes in `RegimeUP` form) gives `MCSingle`, `d ≥ 3`, `u₀, c, η` before `P`. -/
theorem mcSingle_of_openM (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ)
    (hmo : ModeMC b d q) (hSt : StabilityMCP b d q)
    (hSch : HSchedMCP b d q) (hSM : HStartMonoMCP b d γ q) (hCa : HCauchyMCP b d γ q)
    (hCn : HCancelMCP b d γ q) (hFi : HFinishMCP b d γ q)
    (h9 : Eq9MCP b d q) (hbd : BlockDelMCP b hb d γ 1 q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c η :=
  mcSingle_of_openEP b hb d hd γ hγ q (eq4MCP_of_mode b hb d hd q hmo) hSt hSch hSM hCa hCn hFi
    h9 hbd

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.countP
#print axioms H4P.HL.UR.DC.IntMC.sepDP_holds
#print axioms H4P.HL.UR.DC.IntMC.eq4MCP_of_mode
#print axioms H4P.HL.UR.DC.IntMC.mcSingle_of_openM
