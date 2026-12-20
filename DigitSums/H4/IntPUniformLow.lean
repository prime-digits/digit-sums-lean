import Mathlib
import DigitSums.H4.IntPUniformEq4
import DigitSums.H4.IntPC_mass
import DigitSums.H4.IntPC_law_mass

/-!
# G2 pairs: mass, law mass and the low-word assembly with savings before `P`

Ports of `claimP_mass_holds` (saving `c1/2` from `Eq4PU`), `claimP_law_mass_holds` (no saving)
and `claim_low_word_P` (`IntPairSkeleton`): every exponent (`ℓ`, `ρ`, `c9`, `cB`, `θ`, `c5`,
`Kmax`) is chosen before `P`.  Conclusion: `pairEst_deg3_uniform_of_open`, the uniform pair
estimate from the four open uniform nodes `SamplingPU`, `HighPU`, `Eq9PU`, `BlockDelPU`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPU

open H4.Int H4.IntP

noncomputable section

/-- `claimP_mass`, uniform form: the saving `c` before `P`. -/
def MassPU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pp => ∃ c : ℝ, 0 < c ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        |∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
            ∑ M ∈ (pcs ν K).base.Mset, (pcs ν K).jw x M k1 k2 - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
            |∑ M ∈ (pcs ν K).base.Mset, (pcs ν K).jw x M k1 k2
              - (((pcs ν K).xN : ℝ) * (K : ℝ) ^ 2)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- **PROVED**: `MassPU` (proof of `claimP_mass_holds`, saving `c1/2` before `P`). -/
theorem massPU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    MassPU b d u := by
  refine pregimeU_mono (eq4PU_holds b hb d hd u hu) ?_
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
  set Z := pc.Z 1 with hZdef
  set f : ℕ × ℕ × ℕ → ℝ := fun p =>
    (pc.base.Mset.card : ℝ)⁻¹ * ∑ M ∈ pc.base.Mset, pc.W 1 (p.2.2 : ℤ) M p.1 p.2.1 with hf
  have hZ0 : Z ≠ 0 := by have : (1:ℝ) ≤ Z := hZ1; linarith
  have hsumeq : ∀ (g : ℕ → ℕ → ℕ → ℝ),
      ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, g k1 k2 x
        = ∑ p ∈ s, g p.1 p.2.1 p.2.2 := by
    intro g
    rw [hs, Finset.sum_product]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.sum_product]
  have hjw : ∀ k1 k2 x, x ∈ Finset.range pc.xN →
      ∑ M ∈ pc.base.Mset, pc.jw (x : ℤ) M k1 k2
        = f (k1, k2, x) / Z / ((pc.xN : ℝ) * (K : ℝ) ^ 2) := by
    intro k1 k2 x hx
    have hx' : 0 ≤ (x : ℤ) ∧ (x : ℤ) < (pc.xN : ℤ) := by
      rw [Finset.mem_range] at hx
      exact ⟨by positivity, by exact_mod_cast hx⟩
    simp only [PCtx.jw, PCtx.Wext, if_pos hx', hf]
    rw [← Finset.sum_div, ← Finset.sum_div]
    have hX0 : (pc.xN : ℝ) ≠ 0 := by exact_mod_cast hxNpos.ne'
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    by_cases hc : (pc.base.Mset.card : ℝ) = 0
    · simp [hc]
    · have hKK : pc.K = K := rfl
      have hZZ : pc.Z 1 = Z := rfl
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
          ∑ M ∈ pc.base.Mset, pc.jw (x : ℤ) M k1 k2 - 1
        = ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ * ∑ p ∈ s, (f p / Z - 1) := by
      rw [hsumeq (fun k1 k2 x => ∑ M ∈ pc.base.Mset, pc.jw (x : ℤ) M k1 k2)]
      rw [Finset.sum_congr rfl (fun p hp => by
        have hx : p.2.2 ∈ Finset.range pc.xN := (Finset.mem_product.1 (Finset.mem_product.1 hp).2).2
        exact hjw p.1 p.2.1 p.2.2 hx), Finset.sum_sub_distrib]
      have hc : ∑ p ∈ s, (1:ℝ) = (pc.xN : ℝ) * (K : ℝ) ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact hscardR
      rw [hc, ← Finset.sum_div]
      field_simp
    show |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ pc.base.Mset, pc.jw (x : ℤ) M k1 k2 - 1| ≤ _
    rw [e1]; exact hm1
  · have e2 : ∀ p ∈ s,
        |∑ M ∈ pc.base.Mset, pc.jw (p.2.2 : ℤ) M p.1 p.2.1 - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹|
          = ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ * |f p / Z - 1| := by
      intro p hp
      have hx : p.2.2 ∈ Finset.range pc.xN := (Finset.mem_product.1 (Finset.mem_product.1 hp).2).2
      rw [hjw p.1 p.2.1 p.2.2 hx]
      have : f p / Z / ((pc.xN : ℝ) * (K : ℝ) ^ 2) - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹
          = ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ * (f p / Z - 1) := by ring
      rw [this, abs_mul, abs_of_pos (inv_pos.mpr hNr)]
    show ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          |∑ M ∈ pc.base.Mset, pc.jw (x : ℤ) M k1 k2 - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹| ≤ _
    rw [hsumeq (fun k1 k2 x => |∑ M ∈ pc.base.Mset, pc.jw (x : ℤ) M k1 k2
        - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹|), Finset.sum_congr rfl e2, ← Finset.mul_sum]
    exact hm2

/-- `claimP_law_mass`, uniform form (no saving; the regime thresholds before `P`). -/
def LawMassPU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pp => ForPPU b d u pp (fun P pcs => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K → ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
        (pcs ν K).lawMass s ≤ 2))

/-- **PROVED**: `LawMassPU` (proof of `claimP_law_mass_holds`). -/
theorem lawMassPU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    LawMassPU b d u := by
  refine pregimeU_mono (massPU_holds b hb d hd u hu) ?_
  rintro pp ⟨c, hc, F⟩ P hPd hlead CP hCP ν1 bands hB Nmax
  obtain ⟨C, hC, ν0, H⟩ := F P hPd hlead CP hCP ν1 bands hB

  have hlim : Filter.Tendsto (fun ν : ℕ => C * ((b : ℝ) ^ ν) ^ (-c)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun ν : ℕ => (b : ℝ) ^ ν) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hb)
    have h2 := (tendsto_rpow_neg_atTop hc).comp h1
    simpa using h2.const_mul C
  obtain ⟨ν3, H3⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  refine ⟨max ν0 ν3, fun ν hν K hK N _ s hs => ?_⟩
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hν3 : ν3 ≤ ν := le_trans (le_max_right _ _) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hm := (H ν hν0 K hK).1
  have hl := claimP_law_mass_ctx pc s hs
  have h3 := H3 ν hν3
  have hmm : (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      ∑ M ∈ pc.base.Mset, pc.jw (x : ℤ) M k1 k2) ≤ 2 := by
    have := (abs_le.1 hm).2
    linarith
  exact le_trans hl hmm

/-- `claimP_eq9` (failing samples), uniform form: `ℓ0` and the saving before `P` (open node). -/
def Eq9PU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pp => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ,
    ∃ c : ℝ, 0 < c ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ K, Kok b u ν K → ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
          (pcs ν K).failMass s ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `claimP_block_deletion`, uniform form: `ℓ0`, `Kmax` and the saving before `P` (open node). -/
def BlockDelPU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pp => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ, ∃ Kmax : ℕ,
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
        ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
        ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, ∀ x ∈ (pcs ν K).xret,
        ∀ M ∈ (pcs ν K).base.Mset, ∀ uu ∈ (pcs ν K).base.ubox,
        ∀ t ∈ (pcs ν K).tbox s, ∀ t' ∈ (pcs ν K).tbox s, (pcs ν K).pass9 s ℓ x M k1 k2 uu t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            ((pcs ν K).tmean s γ (Rf k1 k2) x M k1 k2 uu t t') ^ (2 ^ K')
              ≤ C * ((pcs ν K).L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((pcs ν K).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on `Eq9PU`, `BlockDelPU`): `LowPU`, the proof of `claim_low_word_P`
with every exponent chosen before `P` (law mass, `L` growth and `terminal_uniform` are proved). -/
theorem lowPU_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u)
    (h9U : Eq9PU b d u) (hbdU : BlockDelPU b hb d γ D u) : LowPU b d γ D u := by
  refine pregimeU_mono (pregimeU_and h9U (pregimeU_and hbdU
    (pregimeU_and (lawMassPU_holds b hb d hd u hu) (lGrowthPU_holds b hb d hd u hu)))) ?_
  rintro pp ⟨⟨ℓ0, hℓ0, H9⟩, ⟨ℓ1, hℓ1, HB⟩, hlm, hLg⟩ Nmax
  have hℓpos : 0 < min ℓ0 ℓ1 / 2 := half_pos (lt_min hℓ0 hℓ1)
  have hℓ0' : min ℓ0 ℓ1 / 2 < ℓ0 := by have := min_le_left ℓ0 ℓ1; linarith
  have hℓ1' : min ℓ0 ℓ1 / 2 < ℓ1 := by have := min_le_right ℓ0 ℓ1; linarith
  set ℓ := min ℓ0 ℓ1 / 2 with hℓ
  obtain ⟨c9, hc9, H9a⟩ := H9 ℓ hℓpos hℓ0' Nmax
  obtain ⟨Kmax, HB'⟩ := HB ℓ hℓpos hℓ1' Nmax
  obtain ⟨c5, hc5, C5, hC5, HT⟩ := terminal_uniform b hb γ hγ Kmax
  have hρpos : 0 < min (1 / 20) (c5 / (2 * (Kmax + 1))) := lt_min (by norm_num) (by positivity)
  have hρ1 : min (1 / 20) (c5 / (2 * (Kmax + 1))) < 1 / 10 :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set ρ := min (1 / 20 : ℝ) (c5 / (2 * (Kmax + 1))) with hρ
  obtain ⟨cB, hcB, HBa⟩ := HB' ρ hρpos hρ1
  obtain ⟨θ, hθ, HLa⟩ := hLg ℓ hℓpos
  set Nκ : ℝ := (((Kmax + 1) ^ (2 ^ Kmax) : ℕ) : ℝ) with hNκ
  have hc6 : 0 < min (θ * c5 / 2) cB := lt_min (by positivity) hcB
  set c6 := min (θ * c5 / 2) cB with hc6def
  set q : ℝ := (((2 ^ Kmax : ℕ) : ℝ))⁻¹ with hq
  have hq0 : 0 < q := by positivity
  refine ⟨min c9 (c6 * q), lt_min hc9 (mul_pos hc6 hq0), ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C9, hC9, ν9, H9'⟩ := H9a P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CB, hCB, νB, HB''⟩ := HBa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HLa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νM, HM⟩ := hlm P hPd hlead CP hCP ν1 bands hbands Nmax
  set E : ℝ := CB * Nκ * C5 + CB with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨C9 + 2 * E ^ q, add_nonneg hC9 (by positivity), max ν9 (max νB (max νL νM)), ?_⟩
  intro ν hν K hK Rf hRf N hN s hs

  have hν9 : ν9 ≤ ν := le_trans (le_max_left _ _) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνL : νL ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνM : νM ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  set ε' : ℝ := (E * X ^ (-c6)) ^ q with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have hLr : X ^ θ ≤ (pc.L ℓ : ℝ) := HL ν hνL K hK
  have hXθ : 0 < X ^ θ := by positivity
  have hLr1 : 1 ≤ (pc.L ℓ : ℝ) := le_trans (Real.one_le_rpow hX hθ.le) hLr
  have hLpos : 0 < (pc.L ℓ : ℝ) := by linarith
  have hLb : (pc.L ℓ : ℝ) = (b : ℝ) ^ (pc.lexp ℓ) := by
    unfold PCtx.L PCtx.lexp Ctx.L; push_cast; rfl
  have hpass : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∀ x ∈ pc.xret, ∀ M ∈ pc.base.Mset,
      ∀ uu ∈ pc.base.ubox, ∀ t ∈ pc.tbox s, ∀ t' ∈ pc.tbox s, pc.pass9 s ℓ x M k1 k2 uu t t' →
        pc.tmean s γ (Rf k1 k2) x M k1 k2 uu t t' ≤ ε' := by
    intro k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht' hp
    obtain ⟨K', hK1, hK2, hbd'⟩ :=
      HB'' ν hνB K hK Rf hRf N hN s hs k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht' hp
    have hsum : ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
        cubeCarry b hb γ (pc.lexp ℓ) K' (fun ω => (κ ω : ℕ))
          ≤ Nκ * (C5 * (pc.L ℓ : ℝ) ^ (-c5)) := by
      have hterm : ∀ κ : (Fin K' → Bool) → Fin (K' + 1),
          cubeCarry b hb γ (pc.lexp ℓ) K' (fun ω => (κ ω : ℕ)) ≤ C5 * (pc.L ℓ : ℝ) ^ (-c5) := by
        intro κ
        refine (HT K' hK1 hK2 (pc.lexp ℓ) _).trans (le_of_eq ?_)
        rw [hLb, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
        congr 2; ring
      refine (Finset.sum_le_card_nsmul _ _ _ fun κ _ => hterm κ).trans ?_
      rw [nsmul_eq_mul, Finset.card_univ]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hNκ]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      exact_mod_cast Nat.pow_le_pow_of_le (by omega) (Nat.pow_le_pow_right (by norm_num) hK2)
        |>.trans (Nat.pow_le_pow_left (by omega) _)
    have hK'ρ : (K' : ℝ) * ρ ≤ c5 / 2 := by
      have hK : (K' : ℝ) ≤ Kmax := by exact_mod_cast hK2
      have hρle : ρ ≤ c5 / (2 * (Kmax + 1)) := min_le_right _ _
      have hpos : (0 : ℝ) < 2 * (Kmax + 1) := by positivity
      have : ρ * (2 * (Kmax + 1)) ≤ c5 := by
        have := (le_div_iff₀ hpos).1 hρle; linarith
      nlinarith [hρpos.le]
    have hLρ : (pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * (pc.L ℓ : ℝ) ^ (-c5) ≤ X ^ (-c6) := by
      rw [← Real.rpow_add hLpos]
      calc (pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ + -c5) ≤ (pc.L ℓ : ℝ) ^ (-(c5 / 2)) :=
            Real.rpow_le_rpow_of_exponent_le hLr1 (by linarith)
        _ ≤ (X ^ θ) ^ (-(c5 / 2)) := Real.rpow_le_rpow_of_nonpos hXθ hLr (by linarith)
        _ = X ^ (-(θ * c5 / 2)) := by rw [← Real.rpow_mul hX0.le]; congr 1; ring
        _ ≤ X ^ (-c6) := Real.rpow_le_rpow_of_exponent_le hX
            (by have := min_le_left (θ * c5 / 2) cB; linarith)
    have hX6b : X ^ (-cB) ≤ X ^ (-c6) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right (θ * c5 / 2) cB; linarith)
    have h1 := mul_le_mul_of_nonneg_left hsum
      (show 0 ≤ CB * (pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) by positivity)
    have h3 := mul_le_mul_of_nonneg_left hLρ (show 0 ≤ CB * Nκ * C5 by positivity)
    have h4 := mul_le_mul_of_nonneg_left hX6b hCB
    have hEX : E * X ^ (-c6) = CB * Nκ * C5 * X ^ (-c6) + CB * X ^ (-c6) := by rw [hE]; ring
    have h2 : CB * (pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * (Nκ * (C5 * (pc.L ℓ : ℝ) ^ (-c5)))
        = CB * Nκ * C5 * ((pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * (pc.L ℓ : ℝ) ^ (-c5)) := by ring
    have htm : (pc.tmean s γ (Rf k1 k2) x M k1 k2 uu t t') ^ (2 ^ K') ≤ E * X ^ (-c6) := by
      rw [hEX]; linarith
    have ht0 : 0 ≤ pc.tmean s γ (Rf k1 k2) x M k1 k2 uu t t' := norm_nonneg _
    have ht1 := pc.tmean_le_one s γ (Rf k1 k2) x M k1 k2 uu t t'
    have htm' : (pc.tmean s γ (Rf k1 k2) x M k1 k2 uu t t') ^ (2 ^ Kmax) ≤ E * X ^ (-c6) :=
      (pow_le_of_le_one' ht0 ht1 (Nat.pow_le_pow_right (by norm_num) hK2)).trans htm
    have hroot := Real.pow_rpow_inv_natCast ht0 (by positivity : (2 ^ Kmax : ℕ) ≠ 0)
    rw [← hroot]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast htm') hq0.le
  have hterm : pc.term s γ Rf ≤ pc.failMass s ℓ + ε' * pc.lawMass s := by
    have hle : pc.term s γ Rf ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret,
        ∑ M ∈ pc.base.Mset, ∑ uu ∈ pc.base.ubox, ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
          ((if pc.pass9 s ℓ x M k1 k2 uu t t' then 0 else pc.lawW s x M k1 k2 uu t t')
            + ε' * pc.lawW s x M k1 k2 uu t t') := by
      unfold PCtx.term
      gcongr with k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht'
      have hw := pc.lawW_nonneg s x M k1 k2 uu t t'
      have h1 := pc.tmean_le_one s γ (Rf k1 k2) x M k1 k2 uu t t'
      split_ifs with hp
      · have := hpass k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht' hp
        nlinarith
      · nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    unfold PCtx.failMass PCtx.lawMass
    exact hle
  have hfail := H9' ν hν9 K hK N hN s hs
  have hmass := HM ν hνM K hK N hN s hs
  have hε'eq : ε' = E ^ q * X ^ (-c6 * q) := by
    rw [hε', Real.mul_rpow hE0 (by positivity), ← Real.rpow_mul hX0.le]
  have hc : min c9 (c6 * q) ≤ c9 := min_le_left _ _
  have hc' : min c9 (c6 * q) ≤ c6 * q := min_le_right _ _
  have e9 : X ^ (-c9) ≤ X ^ (-(min c9 (c6 * q))) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have e6 : X ^ (-c6 * q) ≤ X ^ (-(min c9 (c6 * q))) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hEq0 : 0 ≤ E ^ q := by positivity
  have k1 := mul_le_mul_of_nonneg_left e9 hC9
  have k2 := mul_le_mul_of_nonneg_left e6 hEq0
  have k3 := mul_le_mul_of_nonneg_left hmass hε'0
  rw [hε'eq] at k3
  nlinarith

/-- **G2 pairs, current state**: the uniform pair estimate (saving before `P`) from the four
open uniform nodes `SamplingPU`, `HighPU`, `Eq9PU`, `BlockDelPU` (mass, law mass, `L` growth
and the low-word assembly are proved). -/
theorem pairEst_deg3_uniform_of_open (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) (D : ℕ)
    (hS : SamplingPU b d γ D u) (hH : HighPU b d γ D u) (h9U : Eq9PU b d u)
    (hbdU : BlockDelPU b hb d γ D u) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      PairEstC b P γ u D c :=
  pairEst_deg3_uniform_of_claims b hb d hd γ u hu D hS hH
    (lowPU_of_parts b hb d hd γ hγ D u hu h9U hbdU)

end

end H4.IntPU

#print axioms H4.IntPU.massPU_holds
#print axioms H4.IntPU.lawMassPU_holds
#print axioms H4.IntPU.lowPU_of_parts
#print axioms H4.IntPU.pairEst_deg3_uniform_of_open
