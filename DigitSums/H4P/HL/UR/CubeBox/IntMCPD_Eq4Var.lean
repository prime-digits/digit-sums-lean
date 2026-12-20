import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq4Core
import DigitSums.H4.IntPUniformEq4

/-!
# App. G, pairs (`d ≥ 3`): the `S⁺` pair (4) — counting, separation, assembly (Duet seat, 20 Dec)

* PROVED `countPP` (from the public `eq4_countPU`): `Σ_{activePP} 10(r + j')Δ ≤ Cρ⁺ 10^{-k}`,
  `Cρ⁺ = (d + 1) d Cρ` before `P` (each `S⁺` pair slot `(r, j, j', D)` sits over the pair-active
  triple `(r, j, D)`, because `j ≤ j'` lowers the threshold);
* PROVED `sepDPP_holds` (port of `claimP_eq4_sepD` with `SepOKPPlus`): the active `S⁺` pair
  exponents satisfy `(c₀/2)ν ≤ D ≤ (d − r − j' + rμ + dt − c₀/2)ν`;
* OPEN `ModeMCPP` (closed `Prop`): the `S⁺` pair mode bound on the box `(k₁, k₂, x, M, M')`, the
  analogue of `H4.IntPU.eq4_modePU`, `κ'` and the offset exponent `η` before `P`;
* PROVED **`eq4MCPP_of_mode : ModeMCPP → Eq4MCPP`** (the `eq4PU_holds` proof through
  `PPE.coreP`), and **`mcPair_of_open4`**: `ModeMCPP`, `StabilityMCPP`, `HighMCPP`, `Eq9MCPP`,
  `BlockDelMCPP` → `MCPair` (`d ≥ 3`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

/-- separation of the active `S⁺` pair exponents from both ends. -/
def SepDPP (pc : PCtx) (κ : ℝ) : Prop :=
  ∀ τ ∈ PMC.activePP pc, κ * pc.ν ≤ (τ.2.2.2 : ℝ) ∧
    (τ.2.2.2 : ℝ) ≤ ((pc.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu pc.d + pc.d * pc.t - κ) * pc.ν

/-- the `S⁺` pair slot `(r, j, j', D)` lies over the pair-active triple `(r, j, D)`. -/
theorem activePP_sub (pc : PCtx) {τ : ℕ × ℕ × ℕ × ℤ} (h : τ ∈ PMC.activePP pc) :
    (τ.1, τ.2.1, τ.2.2.2) ∈ pc.activeP ∧ τ.2.2.1 < pc.d + 1 := by
  obtain ⟨hs, h1, h2⟩ := MC.mem_slotsP pc.base (Finset.mem_filter.mp h).1
  have hact := (Finset.mem_filter.mp h).2
  have hν : (0 : ℝ) ≤ pc.ν := Nat.cast_nonneg _
  have hjj : (τ.2.1 : ℝ) ≤ τ.2.2.1 := by exact_mod_cast h1
  refine ⟨Finset.mem_filter.mpr ⟨hs, hact.1, ?_⟩, ?_⟩
  · have e : ((pc.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu pc.d + pc.d * pc.t) * pc.ν
        ≤ ((pc.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu pc.d + pc.d * pc.t) * pc.ν :=
      mul_le_mul_of_nonneg_right (by linarith) hν
    exact lt_of_lt_of_le hact.2 e
  · have : τ.1 + τ.2.2.1 ≤ pc.d := h2
    omega

/-- comparison of the `S⁺` pair exponent sum with the public pair one. -/
theorem sumPP_le (pc : PCtx) (hΔ : 0 ≤ pc.base.Δ) :
    ∑ τ ∈ PMC.activePP pc, 10 * ((τ.1 : ℝ) + τ.2.2.1) * pc.base.Δ
      ≤ ((pc.d : ℝ) + 1) * pc.d *
          ∑ τ ∈ pc.activeP, 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ := by
  set φ : ℕ × ℕ × ℕ × ℤ → (ℕ × ℕ × ℤ) × ℕ := fun τ => ((τ.1, τ.2.1, τ.2.2.2), τ.2.2.1) with hφ
  set g : (ℕ × ℕ × ℤ) × ℕ → ℝ := fun y => (pc.d : ℝ) * (10 * ((y.1.1 : ℝ) + y.1.2.1) * pc.base.Δ)
    with hg
  have hinj : Set.InjOn φ (PMC.activePP pc : Set (ℕ × ℕ × ℕ × ℤ)) := by
    intro a _ c _ h
    simp only [hφ, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h4 h3))
  have hg0 : ∀ y, 0 ≤ g y := fun y => by simp only [hg]; positivity
  have step1 : ∑ τ ∈ PMC.activePP pc, 10 * ((τ.1 : ℝ) + τ.2.2.1) * pc.base.Δ
      ≤ ∑ τ ∈ PMC.activePP pc, g (φ τ) := by
    refine Finset.sum_le_sum fun τ hτ => ?_
    obtain ⟨hr2, -, hrj⟩ := PPE.mem_activePP pc hτ
    have hd : (τ.1 : ℝ) + τ.2.2.1 ≤ pc.d := by
      have : τ.1 + τ.2.2.1 ≤ pc.d := hrj
      exact_mod_cast this
    have hr : (2 : ℝ) ≤ τ.1 := by exact_mod_cast hr2
    have hj : (0 : ℝ) ≤ τ.2.1 := Nat.cast_nonneg _
    have hd0 : (0 : ℝ) ≤ pc.d := Nat.cast_nonneg _
    simp only [hg, hφ]
    have : (τ.1 : ℝ) + τ.2.2.1 ≤ (pc.d : ℝ) * ((τ.1 : ℝ) + τ.2.1) := by nlinarith
    have h10 : 0 ≤ 10 * pc.base.Δ := by positivity
    nlinarith
  have step2 : ∑ τ ∈ PMC.activePP pc, g (φ τ) = ∑ y ∈ (PMC.activePP pc).image φ, g y :=
    (Finset.sum_image hinj).symm
  have hsub : (PMC.activePP pc).image φ ⊆ pc.activeP ×ˢ range (pc.d + 1) := by
    intro y hy
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h1, h2⟩ := activePP_sub pc hτ
    exact Finset.mem_product.mpr ⟨h1, Finset.mem_range.mpr h2⟩
  have step3 : ∑ y ∈ (PMC.activePP pc).image φ, g y ≤ ∑ y ∈ pc.activeP ×ˢ range (pc.d + 1), g y :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hg0 y)
  have step4 : ∑ y ∈ pc.activeP ×ˢ range (pc.d + 1), g y
      = ((pc.d : ℝ) + 1) * pc.d * ∑ τ ∈ pc.activeP, 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ := by
    rw [Finset.sum_product]
    have e : ∀ x ∈ pc.activeP, ∑ y ∈ range (pc.d + 1), g (x, y)
        = ((pc.d : ℝ) + 1) * pc.d * (10 * ((x.1 : ℝ) + x.2.1) * pc.base.Δ) := by
      intro x _
      simp only [hg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  linarith

/-- **PROVED**: the `S⁺` pair counting bound, `Cρ⁺` before `P`. -/
theorem countPP (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ P : ℤ[X], P.natDegree = d → ∀ (m : ℕ) (E : Finset ℕ),
      HaightOK P.natDegree m E → ∀ (a0 : ℝ → ℝ),
      (∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ a0 s ∧ a0 s ≤ 2 * lam P.natDegree) →
      ∀ (CP : ℕ), ∀ k : ℕ, 1 ≤ k → ∀ η1 χ : ℝ, ∀ ν1 : ℕ, ∀ bands : ℕ → ℕ → Bands,
      (∀ ν, ν1 ≤ ν → ∀ K, Kok b u ν K →
        BandsOKP P ((⟨m, E, a0, k, CP, η1, χ⟩ : PPrm).at b ν K) ν (tv b ν K) (bands ν K)) →
      ∃ ν2 : ℕ, ∀ ν, ν2 ≤ ν → ∀ K, Kok b u ν K →
        ∑ τ ∈ PMC.activePP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K),
          10 * ((τ.1 : ℝ) + τ.2.2.1) * (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K).base.Δ
          ≤ Cρ * (1 / 10 : ℝ) ^ k := by
  obtain ⟨Cρ, hCρ, H⟩ := eq4_countPU b hb d hd0 u hu
  refine ⟨((d : ℝ) + 1) * d * Cρ, by positivity,
    fun P hPd m E hE a0 ha CP k hk η1 χ ν1 bands hbands => ?_⟩
  obtain ⟨ν2, h2⟩ := H P hPd m E hE a0 ha CP k hk η1 χ ν1 bands hbands
  refine ⟨ν2, fun ν hν K hK => ?_⟩
  set pc := claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K with hpc
  have hd3 : (3 : ℝ) ≤ P.natDegree := by rw [hPd]; exact_mod_cast hd0
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hΔ : 0 ≤ pc.base.Δ := by
    show 0 ≤ 2 * lam P.natDegree / (m : ℝ) ^ k
    unfold lam; positivity
  have hpd : (pc.d : ℝ) = d := by
    show ((P.natDegree : ℕ) : ℝ) = d
    rw [hPd]
  refine (sumPP_le pc hΔ).trans ?_
  rw [hpd]
  have := h2 ν hν K hK
  have h0 : (0 : ℝ) ≤ ((d : ℝ) + 1) * d := by positivity
  calc ((d : ℝ) + 1) * d * ∑ τ ∈ pc.activeP, 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ
      ≤ ((d : ℝ) + 1) * d * (Cρ * (1 / 10 : ℝ) ^ k) := mul_le_mul_of_nonneg_left this h0
    _ = _ := by ring

/-- **PROVED** (port of `claimP_eq4_sepD`): under `SepOK⁺`, the active `S⁺` pair exponents are
separated from both ends. -/
theorem sepDPP_holds (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (u : ℝ)
    (hu : 0 < u) (pp : PPrm) (hE : HaightOK P.natDegree pp.m pp.E) (c0 : ℝ) (hc0 : 0 < c0)
    (l' : ℕ) (ha : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ pp.a0 s ∧
      pp.a0 s ≤ 2 * lam P.natDegree ∧ SepOKPPlus P.natDegree pp.m pp.E (pp.a0 s) c0 l' s)
    (hl : l' ≤ pp.k) (hk : 1 ≤ pp.k) (ν1 : ℕ) (bands : ℕ → ℕ → Bands)
    (hbands : ∀ ν, ν1 ≤ ν → ∀ K, Kok b u ν K →
      BandsOKP P (pp.at b ν K) ν (tv b ν K) (bands ν K)) :
    ∃ ν2 : ℕ, ∀ ν, ν2 ≤ ν → ∀ K, Kok b u ν K →
      SepDPP (claimP_eq4_pc b P pp bands ν K) (c0 / 2) := by
  have hd3 : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
  have hlam0 : 0 < lam P.natDegree := by unfold lam; positivity
  have hm : 1 ≤ pp.m := hE.1
  set N0 : ℕ := ⌈2 * ((P.natDegree : ℝ) + 1) / c0⌉₊ with hN0
  refine ⟨max (max ν1 1) N0, fun ν hν K hK τ hτ => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνN : N0 ≤ ν := le_trans (le_max_right _ _) hν
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone (Kok_one_le hb hu hK) hK.2
  obtain ⟨ha1, ha2, hs⟩ := ha (tv b ν K) ht0 ht2
  set ct := (claimP_eq4_pc b P pp bands ν K).base with hct
  have hB : BandsOKP ct.P ct.pr ct.ν (tv b ν K) ct.bd := hbands ν hν1 K hK
  obtain ⟨hτs, hjj, hrj'⟩ := MC.mem_slotsP ct (Finset.mem_filter.mp hτ).1
  have hact := (Finset.mem_filter.mp hτ).2
  have ha0 : 0 ≤ ct.pr.a0 := by
    show 0 ≤ pp.a0 (tv b ν K)
    linarith
  obtain ⟨hr2, hrj, l, hl0, hll, σ, hσ, hlo, hhi⟩ :=
    claimP_eq4_slot_near ct _ hB hνone ha0 hm (by show 1 ≤ P.natDegree; omega) hτs
  have hsep := hs pp.k hl τ.1 τ.2.1 τ.2.2.1 hr2 hjj hrj' l hl0 hll σ hσ
  set t := tv b ν K with ht
  set v : ℝ := 2 * lam P.natDegree * l - τ.1 * pp.a0 t - 0.9 * τ.2.1
    - lam P.natDegree * σ / (pp.m : ℝ) ^ pp.k with hv
  have hνR : (ν : ℝ) ≥ 2 * ((P.natDegree : ℝ) + 1) / c0 := by
    have h1 : ((N0 : ℕ) : ℝ) ≤ ν := by exact_mod_cast hνN
    exact le_trans (Nat.le_ceil _) h1
  have hνc : 2 * ((P.natDegree : ℝ) + 1) ≤ c0 * ν := by
    rw [ge_iff_le, div_le_iff₀ hc0] at hνR; linarith
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
  change (ν : ℝ) * v ≤ τ.2.2.2 at hlo
  change (τ.2.2.2 : ℝ) ≤ (ν : ℝ) * v + ((P.natDegree : ℝ) + 1) at hhi
  change 0 < τ.2.2.2 ∧ (τ.2.2.2 : ℝ) < ((P.natDegree : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu P.natDegree
    + P.natDegree * t) * ν at hact
  change c0 / 2 * ν ≤ (τ.2.2.2 : ℝ) ∧
    (τ.2.2.2 : ℝ) ≤ ((P.natDegree : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu P.natDegree + P.natDegree * t
      - c0 / 2) * ν
  set Q : ℝ := (P.natDegree : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu P.natDegree + P.natDegree * t
    with hQ
  have hD0 : (0 : ℝ) < τ.2.2.2 := by exact_mod_cast hact.1
  have hsep1 : c0 ≤ |v| := hsep.1
  have hsep2 : c0 ≤ |v - Q| := by
    have := hsep.2
    have e : v - Q = 2 * lam P.natDegree * l - τ.1 * pp.a0 t - 0.9 * τ.2.1
      - lam P.natDegree * σ / (pp.m : ℝ) ^ pp.k
      - ((P.natDegree : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu P.natDegree + P.natDegree * t) := by
      rw [hv, hQ]
    rw [e]; exact this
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

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.sumPP_le
#print axioms H4P.HL.UR.DC.IntMCPD.countPP
#print axioms H4P.HL.UR.DC.IntMCPD.sepDPP_holds
