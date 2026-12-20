import Mathlib
import DigitSums.H4.IntPUniform
import DigitSums.H4.IntPairQuadSkeleton
import DigitSums.H4.IntPQC_separation_exists
import DigitSums.H4.IntPQC_bands_exist
import DigitSums.H4.IntPQC_law_mass

/-!
# G2 for the pair family in degree 2: `PairEst` with the saving chosen before `P`

Port of `H4.IntPQ.pairQ_from_claims` (IntPairQuadSkeleton) to the uniform form, following
`H4.IntPU` (IntPUniform, pairs `d ≥ 3`): the order of choices `PRegimeQU d` is IntPQ's
`PRegimeQ` without `P` and `C_P` (separation `SepOKPQ`, `μ = .05`); `ForPPU` (from `H4.IntPU`)
is where `P` (degree `d = 2`), `C_P` and the bands enter.

Contents (no `sorry`):
* `PRegimeQU`, `pregimeQU_and/mono/pick`.
* uniform claims (closed `Prop`s): `SamplingPQU`, `HighPQU`, `LowPQU`, `MassPQU`, `LawMassPQU`,
  `Eq9PQU`, `BlockDelPQU`, `LGrowthPQU`.
* PROVED: `pairCoreQU_of_claims`, `pairEst_quad_uniform_of_claims`, `lGrowthPQU_holds`,
  `lawMassPQU_of_mass`, `lowPQU_of_parts`, `pairEst_quad_uniform_of_open`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQU

open H4.Int H4.IntP H4.IntPQ H4.IntPU

noncomputable section

/-- the pair order of choices without `P` and `C_P`: Haight data and a separated offset
function `a0(t)` (these depend only on `d`), then `k` large, `η₁` small, `χ` small.
The `C_P` slot is `0`. -/
def PRegimeQU (d : ℕ) (Φ : PPrm → Prop) : Prop :=
  ∀ m E, HaightOK d m E → ∀ (a0 : ℝ → ℝ) (c0 : ℝ) (l' : ℕ),
    (∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam d ≤ a0 s ∧ a0 s ≤ 2 * lam d ∧
      SepOKPQ d m E (a0 s) c0 l' s) → 0 < c0 →
    ∃ k0 : ℕ, ∀ k, k0 ≤ k → l' ≤ k → ∃ η0 : ℝ, 0 < η0 ∧ ∀ η1 : ℝ, 0 < η1 → η1 < η0 →
      ∃ χ0 : ℝ, 0 < χ0 ∧ ∀ χ : ℝ, 0 < χ → χ < χ0 → Φ ⟨m, E, a0, k, 0, η1, χ⟩

theorem pregimeQU_and {d : ℕ} {Φ Ψ : PPrm → Prop} (h1 : PRegimeQU d Φ) (h2 : PRegimeQU d Ψ) :
    PRegimeQU d (fun pp => Φ pp ∧ Ψ pp) := by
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

theorem pregimeQU_mono {d : ℕ} {Φ Ψ : PPrm → Prop} (h : PRegimeQU d Φ)
    (hm : ∀ pp, Φ pp → Ψ pp) : PRegimeQU d Ψ := by
  intro m E hE a0 c0 l' ha hc0
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha hc0
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  exact ⟨χ0, hχ0, fun χ h3 h4 => hm _ (G χ h3 h4)⟩

theorem pregimeQU_pick {d : ℕ} {Φ : PPrm → Prop} (h : PRegimeQU d Φ) (m : ℕ) (E : Finset ℕ)
    (hE : HaightOK d m E) (a0 : ℝ → ℝ) (c0 : ℝ) (l' : ℕ)
    (ha : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam d ≤ a0 s ∧ a0 s ≤ 2 * lam d ∧
      SepOKPQ d m E (a0 s) c0 l' s) (hc0 : 0 < c0) :
    ∃ pp : PPrm, Φ pp ∧ pp.m = m ∧ pp.E = E ∧ pp.a0 = a0 ∧ 1 ≤ pp.k := by
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha hc0
  obtain ⟨η0, hη0, H⟩ := hk (max k0 (max l' 1)) (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨χ0, hχ0, G⟩ := H (η0 / 2) (half_pos hη0) (by linarith)
  exact ⟨_, G (χ0 / 2) (half_pos hχ0) (by linarith), rfl, rfl, rfl,
    le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-- `claimP_sampling` with its saving before `P`. -/
def SamplingPQU (b d : ℕ) (γ : ℝ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pp => ∃ c : ℝ, 0 < c ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
          ∑ k1 ∈ Ico K (2 * K), ∑ k2 ∈ Ico K (2 * K),
            ‖∑ x ∈ Ico (a k1 k2) (a' k1 k2),
              Spec.e (γ * (Spec.sb b (P.eval ((k1 * x : ℕ) : ℤ)) : ℝ)
                - γ * (Spec.sb b (P.eval ((k2 * x : ℕ) : ℤ)) : ℝ) + (Rf k1 k2).eval (x : ℝ))‖
          ≤ (K : ℝ) ^ 2 * (4 * b * (b : ℝ) ^ ν * Q2.model (pcs ν K) γ Rf a a'
              + C * ((b : ℝ) ^ ν) ^ (1 - c))))

/-- `claimP_high_bands_deleted` with `p`, `Nmax` and its saving before `P`. -/
def HighPQU (b d : ℕ) (γ : ℝ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pp => ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧
    ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
          ∃ N ≤ Nmax, ∃ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s ∧
            (Q2.model (pcs ν K) γ Rf a a') ^ p
              ≤ C * Q2.term (pcs ν K) s γ Rf + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `claim_low_word_P` with its saving before `P`. -/
def LowPQU (b d : ℕ) (γ : ℝ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pp => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ,
      0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
        ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
          Q2.term (pcs ν K) s γ Rf ≤ C * ((b : ℝ) ^ ν) ^ (-c)))
/-- **PROVED**: the radix-scale pair estimate with the saving chosen before `P`, from the three
uniform claims (the proof of `pair_core_from_claims`, savings moved above `intro P`). -/
theorem pairCoreQU_of_claims (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ) (u : ℝ)
    (hu : 0 < u) (D : ℕ) (hS : SamplingPQU b d γ D u) (hH : HighPQU b d γ D u)
    (hL : LowPQU b d γ D u) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      PairCoreC b P γ u D c := by
  obtain ⟨m, E, hE⟩ := claim_haight_exists d (by omega)
  obtain ⟨a0, c0, hc0, l', hs⟩ := claimPQ_separation_exists_holds d hd m E hE
  obtain ⟨pp, ⟨⟨c1, hc1, FS⟩, ⟨p, hp, Nmax, c2, hc2, FH⟩, FL⟩, hm, hEE, ha0, hk⟩ :=
    pregimeQU_pick (pregimeQU_and hS (pregimeQU_and hH hL)) m E hE a0 c0 l' hs hc0
  obtain ⟨c3, hc3, FL'⟩ := FL Nmax
  have hc' : 0 < min c2 c3 := lt_min hc2 hc3
  refine ⟨min c1 (min c2 c3 / p), lt_min hc1 (div_pos hc' (by exact_mod_cast hp)), ?_⟩
  intro P hPd hlead
  obtain ⟨CP, hCP⟩ := claimP_CP_exists_holds b hb P
  have hd' : P.natDegree = 2 := hPd.trans hd
  have hE' : HaightOK P.natDegree (pwithCP pp CP).m (pwithCP pp CP).E := by
    show HaightOK P.natDegree pp.m pp.E
    rw [hm, hEE, hPd]; exact hE
  have ha' : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ (pwithCP pp CP).a0 s ∧
      (pwithCP pp CP).a0 s ≤ 2 * lam P.natDegree := by
    intro s h0 h2
    show lam P.natDegree ≤ pp.a0 s ∧ pp.a0 s ≤ 2 * lam P.natDegree
    rw [ha0, hPd]; exact ⟨(hs s h0 h2).1, (hs s h0 h2).2.1⟩
  obtain ⟨ν1, bands, hbands⟩ :=
    claimPQ_bands_exist_holds b hb P hd' u hu (pwithCP pp CP)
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
    Q2.model (⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ : PCtx) γ Rf a a' with hMo
  have h2' : (Q2.model (⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ : PCtx) γ Rf a a') ^ p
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
      Q2.model (⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ : PCtx) γ Rf a a'
      = 4 * (b : ℝ) ^ ν * Mo := by rw [hMo]; ring
  rw [hrw] at h1
  calc _ ≤ _ := h1
    _ ≤ (K : ℝ) ^ 2 * ((4 * K1 ^ ((p : ℝ)⁻¹) + C1) *
          ((b : ℝ) ^ ν) ^ (1 - min c1 (min c2 c3 / p))) := mul_le_mul_of_nonneg_left hfb hK2
    _ = _ := by ring

/-- **Target (conditional on the three uniform claims)**: Paper 4's pair estimate for degree
`d ≥ 3`, one `D`, with the saving `c` chosen before `P`. -/
theorem pairEst_quad_uniform_of_claims (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ)
    (u : ℝ) (hu : 0 < u) (D : ℕ) (hS : SamplingPQU b d γ D u) (hH : HighPQU b d γ D u)
    (hL : LowPQU b d γ D u) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      PairEstC b P γ u D c := by
  obtain ⟨c, hc, H⟩ := pairCoreQU_of_claims b hb d hd γ u hu D hS hH hL
  exact ⟨min c (1 / 2), lt_min hc (by norm_num), fun P hPd hlead =>
    pairEstC_of_core b hb P γ u hu D c (H P hPd hlead)⟩

/-- `claim_L_growth_P` with its exponent `θ` chosen before `P`. -/
def LGrowthPQU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pp => ∀ ℓ : ℝ, 0 < ℓ → ∃ θ : ℝ, 0 < θ ∧ ForPPU b d u pp (fun P pcs =>
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ((b : ℝ) ^ ν) ^ θ ≤ ((pcs ν K).L ℓ : ℝ)))

set_option maxHeartbeats 1000000 in
theorem lGrowthPQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (u : ℝ) (hu : 0 < u) :
    LGrowthPQU b d u := by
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
/-- `claimP_mass`, uniform form: the saving `c` before `P`. -/
def MassPQU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pp => ∃ c : ℝ, 0 < c ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        |∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
            ∑ M ∈ Q2.Mset (pcs ν K), Q2.jw (pcs ν K) x M k1 k2 - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
            |∑ M ∈ Q2.Mset (pcs ν K), Q2.jw (pcs ν K) x M k1 k2
              - (((pcs ν K).xN : ℝ) * (K : ℝ) ^ 2)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `claimP_law_mass`, uniform form (no saving; the regime thresholds before `P`). -/
def LawMassPQU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pp => ForPPU b d u pp (fun P pcs => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K → ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
        Q2.lawMass (pcs ν K) s ≤ 2))

/-- **PROVED**: `LawMassPQU` (proof of `claimP_law_mass_holds`). -/
theorem lawMassPQU_of_mass (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (u : ℝ) (hu : 0 < u)
    (hM : MassPQU b d u) : LawMassPQU b d u := by
  refine pregimeQU_mono hM ?_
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
  have hl := claimPQ_law_mass_ctx pc s hs
  have h3 := H3 ν hν3
  have hmm : (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      ∑ M ∈ Q2.Mset pc, Q2.jw pc (x : ℤ) M k1 k2) ≤ 2 := by
    have := (abs_le.1 hm).2
    linarith
  exact le_trans hl hmm

/-- `claimP_eq9` (failing samples), uniform form: `ℓ0` and the saving before `P` (open node). -/
def Eq9PQU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pp => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ,
    ∃ c : ℝ, 0 < c ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ K, Kok b u ν K → ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
          Q2.failMass (pcs ν K) s ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `claimP_block_deletion`, uniform form: `ℓ0`, `Kmax` and the saving before `P` (open node). -/
def BlockDelPQU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pp => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ, ∃ Kmax : ℕ,
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
        ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
        ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, ∀ x ∈ (pcs ν K).xret,
        ∀ M ∈ Q2.Mset (pcs ν K), ∀ uu ∈ (pcs ν K).base.ubox,
        ∀ t ∈ (pcs ν K).tbox s, ∀ t' ∈ (pcs ν K).tbox s, Q2.pass9 (pcs ν K) s ℓ x M k1 k2 uu t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            ((pcs ν K).tmean s γ (Rf k1 k2) x M k1 k2 uu t t') ^ (2 ^ K')
              ≤ C * ((pcs ν K).L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((pcs ν K).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on `Eq9PQU`, `BlockDelPQU`): `LowPQU`, the proof of `claim_low_word_P`
with every exponent chosen before `P` (law mass, `L` growth and `terminal_uniform` are proved). -/
theorem lowPQU_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u)
    (h9U : Eq9PQU b d u) (hbdU : BlockDelPQU b hb d γ D u) (hM : MassPQU b d u) :
    LowPQU b d γ D u := by
  refine pregimeQU_mono (pregimeQU_and h9U (pregimeQU_and hbdU
    (pregimeQU_and (lawMassPQU_of_mass b hb d hd u hu hM) (lGrowthPQU_holds b hb d hd u hu)))) ?_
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
  have hpass : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∀ x ∈ pc.xret, ∀ M ∈ Q2.Mset pc,
      ∀ uu ∈ pc.base.ubox, ∀ t ∈ pc.tbox s, ∀ t' ∈ pc.tbox s, Q2.pass9 pc s ℓ x M k1 k2 uu t t' →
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
  have hterm : Q2.term pc s γ Rf ≤ Q2.failMass pc s ℓ + ε' * Q2.lawMass pc s := by
    have hle : Q2.term pc s γ Rf ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret,
        ∑ M ∈ Q2.Mset pc, ∑ uu ∈ pc.base.ubox, ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
          ((if Q2.pass9 pc s ℓ x M k1 k2 uu t t' then 0 else Q2.lawW pc s x M k1 k2 uu t t')
            + ε' * Q2.lawW pc s x M k1 k2 uu t t') := by
      unfold Q2.term
      gcongr with k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht'
      have hw := Q2.lawW_nonneg pc s x M k1 k2 uu t t'
      have h1 := pc.tmean_le_one s γ (Rf k1 k2) x M k1 k2 uu t t'
      split_ifs with hp
      · have := hpass k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht' hp
        nlinarith
      · nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    unfold Q2.failMass Q2.lawMass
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

/-- **G2 pairs `d = 2`, assembly**: the uniform pair estimate (saving before `P`) from the
uniform nodes `SamplingPQU`, `HighPQU`, `Eq9PQU`, `BlockDelPQU`, `MassPQU` (law mass, `L` growth
and the low-word assembly are proved). -/
theorem pairEst_quad_uniform_of_open (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) (D : ℕ)
    (hS : SamplingPQU b d γ D u) (hH : HighPQU b d γ D u) (h9U : Eq9PQU b d u)
    (hbdU : BlockDelPQU b hb d γ D u) (hM : MassPQU b d u) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      PairEstC b P γ u D c :=
  pairEst_quad_uniform_of_claims b hb d hd γ u hu D hS hH
    (lowPQU_of_parts b hb d hd γ hγ D u hu h9U hbdU hM)

end

end H4.IntPQU

#print axioms H4.IntPQU.lawMassPQU_of_mass
#print axioms H4.IntPQU.lowPQU_of_parts
#print axioms H4.IntPQU.pairEst_quad_uniform_of_open

#print axioms H4.IntPQU.pairCoreQU_of_claims
#print axioms H4.IntPQU.pairEst_quad_uniform_of_claims
#print axioms H4.IntPQU.lGrowthPQU_holds
