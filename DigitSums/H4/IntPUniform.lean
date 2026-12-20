import Mathlib
import DigitSums.H4.IntPairSkeleton
import DigitSums.H4.IntPC_separation_exists
import DigitSums.H4.IntPC_bands_exist
import DigitSums.H4.IntPC_law_mass

/-!
# G2 for the pair family (`d ≥ 3`): `PairEst` with the saving chosen before `P`

`H4.IntP.pair_from_claims` picks its saving after `P`, because every pair claim is stated
inside `PRegime b P` and `ForBandsP b P`.  This file follows the recipe of `H4.IntU`
(`IntUniform.lean`, APPG-PLAN §4): the pair order of choices `PRegimeU d` no longer mentions
`P` or `C_P` (the `C_P` slot is `0`, inserted afterwards by `pwithCP`), and `ForPPU` is the place
where `P` (degree `d`, positive leading coefficient), a valid `C_P` and the band family enter.

Contents (no `sorry`):
* `PRegimeU`, `pwithCP`, `ForPPU`, `pregimeU_and/mono/pick`.
* uniform pair claims as closed `Prop`s: `SamplingPU`, `HighPU`, `LowPU`, `Eq9PU`,
  `BlockDelPU`, `LawMassPU`, `MassPU`.
* PROVED: `lGrowthPU_holds` (`claim_L_growth_P`, `θ` before `P`), `lawMassPU_of_mass`
  (`claimP_law_mass` from the uniform mass claim), `lowPU_of_parts` (`claim_low_word_P`),
  `pairCoreU_of_claims` (`pair_core_from_claims`), `pairEstD_of_core` (radix shells),
  `pairEst_deg3_uniform_of_claims` (the target, from `SamplingPU`, `HighPU`, `LowPU`),
  `pairEst_deg3_uniform_of_open` (from `SamplingPU`, `HighPU`, `Eq9PU`, `BlockDelPU`, `MassPU`),
  and `pairEst_of_uniform` (the uniform statement gives the public `H4.PairEst`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPU

open H4.Int H4.IntP

noncomputable section

/-- insert `C_P` into pair choices made before `P`. -/
def pwithCP (pp : PPrm) (CP : ℕ) : PPrm := ⟨pp.m, pp.E, pp.a0, pp.k, CP, pp.η1, pp.χ⟩

/-- the pair order of choices without `P` and `C_P`: Haight data and a separated offset
function `a0(t)` (these depend only on `d`), then `k` large, `η₁` small, `χ` small.
The `C_P` slot is `0`. -/
def PRegimeU (d : ℕ) (Φ : PPrm → Prop) : Prop :=
  ∀ m E, HaightOK d m E → ∀ (a0 : ℝ → ℝ) (c0 : ℝ) (l' : ℕ),
    (∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam d ≤ a0 s ∧ a0 s ≤ 2 * lam d ∧
      SepOKP d m E (a0 s) c0 l' s) → 0 < c0 →
    ∃ k0 : ℕ, ∀ k, k0 ≤ k → l' ≤ k → ∃ η0 : ℝ, 0 < η0 ∧ ∀ η1 : ℝ, 0 < η1 → η1 < η0 →
      ∃ χ0 : ℝ, 0 < χ0 ∧ ∀ χ : ℝ, 0 < χ → χ < χ0 → Φ ⟨m, E, a0, k, 0, η1, χ⟩

theorem pregimeU_and {d : ℕ} {Φ Ψ : PPrm → Prop} (h1 : PRegimeU d Φ) (h2 : PRegimeU d Ψ) :
    PRegimeU d (fun pp => Φ pp ∧ Ψ pp) := by
  intro m E hE a0 c0 l' ha hc0
  obtain ⟨k1, hk1⟩ := h1 m E hE a0 c0 l' ha hc0
  obtain ⟨k2, hk2⟩ := h2 m E hE a0 c0 l' ha hc0
  refine ⟨max k1 k2, fun k hk hl => ?_⟩
  obtain ⟨e1, he1, H1⟩ := hk1 k (le_of_max_le_left hk) hl
  obtain ⟨e2, he2, H2⟩ := hk2 k (le_of_max_le_right hk) hl
  refine ⟨min e1 e2, lt_min he1 he2, fun η1 hη hη' => ?_⟩
  obtain ⟨x1, hx1, G1⟩ := H1 η1 hη (lt_of_lt_of_le hη' (min_le_left _ _))
  obtain ⟨x2, hx2, G2⟩ := H2 η1 hη (lt_of_lt_of_le hη' (min_le_right _ _))
  exact ⟨min x1 x2, lt_min hx1 hx2, fun χ hχ hχ' =>
    ⟨G1 χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _)),
      G2 χ hχ (lt_of_lt_of_le hχ' (min_le_right _ _))⟩⟩

theorem pregimeU_mono {d : ℕ} {Φ Ψ : PPrm → Prop} (h : PRegimeU d Φ)
    (hm : ∀ pp, Φ pp → Ψ pp) : PRegimeU d Ψ := by
  intro m E hE a0 c0 l' ha hc0
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha hc0
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  exact ⟨χ0, hχ0, fun χ h3 h4 => hm _ (G χ h3 h4)⟩

theorem pregimeU_pick {d : ℕ} {Φ : PPrm → Prop} (h : PRegimeU d Φ) (m : ℕ) (E : Finset ℕ)
    (hE : HaightOK d m E) (a0 : ℝ → ℝ) (c0 : ℝ) (l' : ℕ)
    (ha : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam d ≤ a0 s ∧ a0 s ≤ 2 * lam d ∧
      SepOKP d m E (a0 s) c0 l' s) (hc0 : 0 < c0) :
    ∃ pp : PPrm, Φ pp ∧ pp.m = m ∧ pp.E = E ∧ pp.a0 = a0 ∧ 1 ≤ pp.k := by
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha hc0
  obtain ⟨η0, hη0, H⟩ := hk (max k0 (max l' 1)) (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨χ0, hχ0, G⟩ := H (η0 / 2) (half_pos hη0) (by linarith)
  exact ⟨_, G (χ0 / 2) (half_pos hχ0) (by linarith), rfl, rfl, rfl,
    le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-- for every `P` of degree `d` with positive leading coefficient, every `C_P` valid for it and
every pair band family: the place where `P` enters, after the savings. -/
def ForPPU (b d : ℕ) (u : ℝ) (pp : PPrm) (Ψ : ℤ[X] → (ℕ → ℕ → PCtx) → Prop) : Prop :=
  ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → ∀ CP : ℕ, CPOKP b P CP →
    ForBandsP b P u (pwithCP pp CP) (Ψ P)

/-! ## The three claims the assembly uses, in uniform form -/

/-- `claimP_sampling` with its saving before `P`. -/
def SamplingPU (b d : ℕ) (γ : ℝ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pp => ∃ c : ℝ, 0 < c ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
          ∑ k1 ∈ Ico K (2 * K), ∑ k2 ∈ Ico K (2 * K),
            ‖∑ x ∈ Ico (a k1 k2) (a' k1 k2),
              Spec.e (γ * (Spec.sb b (P.eval ((k1 * x : ℕ) : ℤ)) : ℝ)
                - γ * (Spec.sb b (P.eval ((k2 * x : ℕ) : ℤ)) : ℝ) + (Rf k1 k2).eval (x : ℝ))‖
          ≤ (K : ℝ) ^ 2 * (4 * b * (b : ℝ) ^ ν * (pcs ν K).model γ Rf a a'
              + C * ((b : ℝ) ^ ν) ^ (1 - c))))

/-- `claimP_high_bands_deleted` with `p`, `Nmax` and its saving before `P`. -/
def HighPU (b d : ℕ) (γ : ℝ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pp => ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧
    ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
          ∃ N ≤ Nmax, ∃ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s ∧
            ((pcs ν K).model γ Rf a a') ^ p
              ≤ C * (pcs ν K).term s γ Rf + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `claim_low_word_P` with its saving before `P`. -/
def LowPU (b d : ℕ) (γ : ℝ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pp => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ,
      0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
        ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
          (pcs ν K).term s γ Rf ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-! ## The assembly -/

/-- the pair estimate at radix scales with the saving `c` given (the body of `PairCoreD`). -/
def PairCoreC (b : ℕ) (P : ℤ[X]) (γ : ℝ) (u : ℝ) (D : ℕ) (c : ℝ) : Prop :=
  ∃ C : ℝ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
    ∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
    ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
      ∑ k1 ∈ Ico K (2 * K), ∑ k2 ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (a k1 k2) (a' k1 k2),
          Spec.e (γ * (Spec.sb b (P.eval ((k1 * x : ℕ) : ℤ)) : ℝ)
            - γ * (Spec.sb b (P.eval ((k2 * x : ℕ) : ℤ)) : ℝ) + (Rf k1 k2).eval (x : ℝ))‖
        ≤ C * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - c)

/-- the body of `H4.PairEst b P γ u` for one `D`, with the saving `c` given. -/
def PairEstC (b : ℕ) (P : ℤ[X]) (γ : ℝ) (u : ℝ) (D : ℕ) (c : ℝ) : Prop :=
  ∃ C : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
    ∀ a a' : ℕ → ℕ → ℕ, (∀ k₁ k₂, X ≤ a k₁ k₂ ∧ a' k₁ k₂ ≤ 2 * X) →
    ∀ R : ℕ → ℕ → Polynomial ℝ, (∀ k₁ k₂, (R k₁ k₂).natDegree ≤ D) →
      ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂),
          Spec.e (γ * (Spec.sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ)
            - γ * (Spec.sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ) + (R k₁ k₂).eval (x : ℝ))‖
        ≤ C * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c)

/-- radix shells with the saving fixed: `PairCoreC … c` gives `PairEstC … (min c (1/2))`. -/
theorem pairEstC_of_core (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (γ : ℝ) (u : ℝ) (hu : 0 < u) (D : ℕ)
    (c : ℝ) (h : PairCoreC b P γ u D c) : PairEstC b P γ u D (min c (1 / 2)) := by
  obtain ⟨C, ν0, H⟩ := h
  refine ⟨max C 0, b ^ ν0, ?_⟩
  intro X hX K hKl hKu a a' haa R hR
  have hb1 : 1 < b := by omega
  have hX0 : X ≠ 0 := by have := Nat.one_le_pow ν0 b (by omega); omega
  have hlo : b ^ Nat.log b X ≤ X := Nat.pow_log_le_self b hX0
  have hhi : X < b ^ (Nat.log b X + 1) := Nat.lt_pow_succ_log_self hb1 X
  have hν : ν0 ≤ Nat.log b X := Nat.le_log_of_pow_le hb1 hX
  set ν := Nat.log b X with hνdef
  have hXr : ((b : ℝ) ^ ν) ≤ (X : ℝ) := by exact_mod_cast hlo
  have hXb1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast hb1.le)
  have hK : Kok b u ν K :=
    ⟨le_trans (Real.rpow_le_rpow (by positivity) hXr hu.le) hKl, by omega⟩
  have haa' : ∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1) := fun k1 k2 =>
    ⟨le_trans hlo (haa k1 k2).1, by have := (haa k1 k2).2; omega⟩
  have h1 := H ν hν K hK a a' haa' R hR
  refine h1.trans ?_
  have hm1 : min c (1 / 2) ≤ c := min_le_left _ _
  have hm2 : min c (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  calc C * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - c)
      ≤ max C 0 * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - c) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hK2)
          (by positivity)
    _ ≤ max C 0 * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - min c (1 / 2)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hXb1 (by linarith))
          (by positivity)
    _ ≤ max C 0 * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - min c (1 / 2)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hXr (by linarith))
          (by positivity)

/-- **PROVED**: the radix-scale pair estimate with the saving chosen before `P`, from the three
uniform claims (the proof of `pair_core_from_claims`, savings moved above `intro P`). -/
theorem pairCoreU_of_claims (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (u : ℝ)
    (hu : 0 < u) (D : ℕ) (hS : SamplingPU b d γ D u) (hH : HighPU b d γ D u)
    (hL : LowPU b d γ D u) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      PairCoreC b P γ u D c := by
  obtain ⟨m, E, hE⟩ := claim_haight_exists d (by omega)
  obtain ⟨a0, c0, hc0, l', hs⟩ := claimP_separation_exists_holds d hd m E hE
  obtain ⟨pp, ⟨⟨c1, hc1, FS⟩, ⟨p, hp, Nmax, c2, hc2, FH⟩, FL⟩, hm, hEE, ha0, hk⟩ :=
    pregimeU_pick (pregimeU_and hS (pregimeU_and hH hL)) m E hE a0 c0 l' hs hc0
  obtain ⟨c3, hc3, FL'⟩ := FL Nmax
  have hc' : 0 < min c2 c3 := lt_min hc2 hc3
  refine ⟨min c1 (min c2 c3 / p), lt_min hc1 (div_pos hc' (by exact_mod_cast hp)), ?_⟩
  intro P hPd hlead
  obtain ⟨CP, hCP⟩ := claimP_CP_exists_holds b hb P
  have hd' : 3 ≤ P.natDegree := hPd ▸ hd
  have hE' : HaightOK P.natDegree (pwithCP pp CP).m (pwithCP pp CP).E := by
    show HaightOK P.natDegree pp.m pp.E
    rw [hm, hEE, hPd]; exact hE
  have ha' : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ (pwithCP pp CP).a0 s ∧
      (pwithCP pp CP).a0 s ≤ 2 * lam P.natDegree := by
    intro s h0 h2
    show lam P.natDegree ≤ pp.a0 s ∧ pp.a0 s ≤ 2 * lam P.natDegree
    rw [ha0, hPd]; exact ⟨(hs s h0 h2).1, (hs s h0 h2).2.1⟩
  obtain ⟨ν1, bands, hbands⟩ :=
    claimP_bands_exist_holds claimP_separation_exists_holds b hb P hd' u hu (pwithCP pp CP)
      hE' ha' hk
  obtain ⟨C1, hC1, ν01, hS'⟩ := FS P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν02, hH'⟩ := FH P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C3, hC3, ν03, hL'⟩ := FL' P hPd hlead CP hCP ν1 bands hbands
  set K1 : ℝ := (b : ℝ) ^ p * (C2 * C3 + C2) with hK1
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨4 * K1 ^ ((p : ℝ)⁻¹) + C1, max ν01 (max ν02 ν03), ?_⟩
  intro ν hν K hK a a' haa Rf hRf
  have hν1 : ν01 ≤ ν := le_trans (le_max_left _ _) hν
  have hν2 : ν02 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν3 : ν03 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have h1 := hS' ν hν1 K hK a a' haa Rf hRf
  obtain ⟨N, hN, s, hs, h2⟩ := hH' ν hν2 K hK a a' haa Rf hRf
  have h3 := hL' ν hν3 K hK Rf hRf N hN s hs
  set Mo : ℝ := (b : ℝ) *
    (⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ : PCtx).model γ Rf a a' with hMo
  have h2' : ((⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ : PCtx).model γ Rf a a') ^ p
      ≤ (C2 * C3 + C2) * ((b : ℝ) ^ ν) ^ (-(min c2 c3)) := by
    have e3 : ((b : ℝ) ^ ν) ^ (-c3) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right c2 c3; linarith)
    have e2 : ((b : ℝ) ^ ν) ^ (-c2) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_left c2 c3; linarith)
    have := mul_le_mul_of_nonneg_left h3 hC2
    have := mul_le_mul_of_nonneg_left e3 (mul_nonneg hC2 hC3)
    have := mul_le_mul_of_nonneg_left e2 hC2
    nlinarith
  have h2'' : Mo ^ p ≤ K1 * ((b : ℝ) ^ ν) ^ (-(min c2 c3)) := by
    rw [hMo, mul_pow, hK1, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2' (by positivity)
  have hfb := final_bound ((b : ℝ) ^ ν) Mo (4 * (b : ℝ) ^ ν * Mo + C1 * ((b : ℝ) ^ ν) ^ (1 - c1))
    C1 c1 K1 (min c2 c3) p hX hp hC1 hK10 le_rfl h2''
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  have hrw : 4 * (b : ℝ) * (b : ℝ) ^ ν *
      (⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ : PCtx).model γ Rf a a'
      = 4 * (b : ℝ) ^ ν * Mo := by rw [hMo]; ring
  rw [hrw] at h1
  calc _ ≤ _ := h1
    _ ≤ (K : ℝ) ^ 2 * ((4 * K1 ^ ((p : ℝ)⁻¹) + C1) *
          ((b : ℝ) ^ ν) ^ (1 - min c1 (min c2 c3 / p))) := mul_le_mul_of_nonneg_left hfb hK2
    _ = _ := by ring

/-- **Target (conditional on the three uniform claims)**: Paper 4's pair estimate for degree
`d ≥ 3`, one `D`, with the saving `c` chosen before `P`. -/
theorem pairEst_deg3_uniform_of_claims (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (u : ℝ) (hu : 0 < u) (D : ℕ) (hS : SamplingPU b d γ D u) (hH : HighPU b d γ D u)
    (hL : LowPU b d γ D u) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      PairEstC b P γ u D c := by
  obtain ⟨c, hc, H⟩ := pairCoreU_of_claims b hb d hd γ u hu D hS hH hL
  exact ⟨min c (1 / 2), lt_min hc (by norm_num), fun P hPd hlead =>
    pairEstC_of_core b hb P γ u hu D c (H P hPd hlead)⟩

/-- sanity check: the uniform statement (for every `D`) gives the public `H4.PairEst` for each
`P` of degree `d`. -/
theorem pairEst_of_uniform (b : ℕ) (d : ℕ) (γ u : ℝ)
    (h : ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      PairEstC b P γ u D c)
    (P : ℤ[X]) (hPd : P.natDegree = d) (hlead : 0 < P.leadingCoeff) : H4.PairEst b P γ u := by
  intro D
  obtain ⟨c, hc, H⟩ := h D
  obtain ⟨C, X₀, H'⟩ := H P hPd hlead
  exact ⟨c, hc, C, X₀, H'⟩

/-! ## `claim_L_growth_P` in uniform form (proved) -/

/-- `claim_L_growth_P` with its exponent `θ` chosen before `P`. -/
def LGrowthPU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pp => ∀ ℓ : ℝ, 0 < ℓ → ∃ θ : ℝ, 0 < θ ∧ ForPPU b d u pp (fun P pcs =>
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ((b : ℝ) ^ ν) ^ θ ≤ ((pcs ν K).L ℓ : ℝ)))

set_option maxHeartbeats 1000000 in
theorem lGrowthPU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    LGrowthPU b d u := by
  intro m E hE a0 c0 l' ha hc0
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ hχ _ => ?_⟩⟩⟩
  intro ℓ hℓ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  set Δ0 : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔ0
  have hΔ : 0 < Δ0 := by rw [hΔ0]; unfold lam; positivity
  set Hmax : ℕ := ⌈4 * (3 * (d : ℝ) + 2) / Δ0⌉₊ with hHmax
  set χm : ℝ := min 1 χ with hχm
  have hχm0 : 0 < χm := lt_min one_pos hχ
  have hχm1 : χm ≤ 1 := min_le_left _ _
  set ηs : ℝ := χm ^ (2 * Hmax) * η1 with hηs
  have hηs : 0 < ηs := by positivity
  set θ : ℝ := ηs * ℓ / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  refine ⟨θ, hθ0, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  set pp : PPrm := pwithCP ⟨m, E, a0, k, 0, η1, χ⟩ CP with hpp
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  have hDl : ∀ ν K, Dl P.natDegree (pp.at b ν K) = Δ0 := fun ν K => rfl
  have hHb : ∀ ν, ν1 ≤ ν → CP + 1 ≤ ν → ∀ K, Kok b u ν K → (bands ν K).H ≤ Hmax := by
    intro ν hν hCPν K hK
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν K hK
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
    have hCPe : (((pp.at b ν K).CP : ℕ) : ℝ) = CP := rfl
    rw [hCPe] at hcn
    have key : ((bands ν K).H : ℝ) * (Δ0 * ν) ≤ 4 * ((3 * (P.natDegree : ℝ) + 2) * ν) := by
      nlinarith
    have hle : ((bands ν K).H : ℝ) ≤ 4 * (3 * (P.natDegree : ℝ) + 2) / Δ0 := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  have tend : ∀ s : ℝ, 0 < s → ∀ K : ℝ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → K ≤ ((b : ℝ) ^ ν) ^ s := by
    intro s hs K
    have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ s) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hs).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
    exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)
  obtain ⟨νa, hνa⟩ := tend ηs hηs 2
  obtain ⟨νc, hνc⟩ := tend θ hθ0 ((2 : ℝ) ^ ℓ * b)
  refine ⟨max (max ν1 (CP + 1)) (max νa νc), fun ν hν K hK => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP + 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνc' : νc ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set ηH : ℝ := χ ^ (2 * (bands ν K).H) * η1 with hηHdef
  have hηle : ηs ≤ ηH := by
    have hH := hHb ν hν1 hνCP K hK
    apply mul_le_mul_of_nonneg_right _ hη1.le
    calc χm ^ (2 * Hmax) ≤ χm ^ (2 * (bands ν K).H) := pow_le_of_le_one' hχm0.le hχm1 (by omega)
      _ ≤ χ ^ (2 * (bands ν K).H) := pow_le_pow_left₀ hχm0.le (min_le_right _ _) _
  have hXη : X ^ ηs ≤ X ^ ηH := Real.rpow_le_rpow_of_exponent_le hX1 hηle
  have h2 : 2 ≤ X ^ ηs := hνa ν hνa'
  set Y : ℕ := ⌊X ^ ηH⌋₊ with hYdef
  have hY : X ^ ηs / 2 ≤ (Y : ℝ) := by
    have := Nat.sub_one_lt_floor (X ^ ηH)
    linarith
  have hYpos : (0 : ℝ) < Y := by linarith
  set n : ℕ := ⌊ℓ * Real.logb b Y⌋₊ with hn
  have hn' : ℓ * Real.logb b Y - 1 ≤ (n : ℝ) := (Nat.sub_one_lt_floor _).le
  have hL : ((b : ℝ) ^ (n : ℕ)) ≥ (Y : ℝ) ^ ℓ / b := by
    rw [← Real.rpow_natCast]
    calc (Y : ℝ) ^ ℓ / b = (b : ℝ) ^ (ℓ * Real.logb b Y - 1) := by
          rw [Real.rpow_sub hb0, Real.rpow_one, mul_comm, Real.rpow_mul hb0.le,
            Real.rpow_logb hb0 hb1.ne' hYpos]
      _ ≤ (b : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1.le hn'
  have hYl : (X ^ ηs / 2) ^ ℓ ≤ (Y : ℝ) ^ ℓ := Real.rpow_le_rpow (by positivity) hY hℓ.le
  rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hX0.le] at hYl
  have hc := hνc ν hνc'
  have hsplit : X ^ (ηs * ℓ) = X ^ θ * X ^ θ := by
    rw [← Real.rpow_add hX0]; congr 1; rw [hθ]; ring
  have hgoal : X ^ θ ≤ (b : ℝ) ^ (n : ℕ) := by
    have h2l : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    have hXθ : 0 ≤ X ^ θ := by positivity
    have : X ^ θ * ((2 : ℝ) ^ ℓ * b) ≤ X ^ (ηs * ℓ) := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left hc hXθ
    have h3 : X ^ θ ≤ X ^ (ηs * ℓ) / 2 ^ ℓ / b := by
      rw [le_div_iff₀ hb0, le_div_iff₀ h2l]; nlinarith
    calc X ^ θ ≤ X ^ (ηs * ℓ) / 2 ^ ℓ / b := h3
      _ ≤ (Y : ℝ) ^ ℓ / b := by gcongr
      _ ≤ _ := hL
  simpa [PCtx.L, Ctx.L, Ctx.lexp, Ctx.Y, Ctx.R, Ctx.η, Ctx.H, Ctx.Xr, PCtx.base, PPrm.at, hpp,
    pwithCP] using hgoal

end

end H4.IntPU

#print axioms H4.IntPU.pairCoreU_of_claims
#print axioms H4.IntPU.pairEst_deg3_uniform_of_claims
#print axioms H4.IntPU.pairEst_of_uniform
#print axioms H4.IntPU.lGrowthPU_holds
