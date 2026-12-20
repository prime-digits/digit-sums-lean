import DigitSums.H4P.HL.UR.CubeBox.IntMCHigh
import DigitSums.H4.IntQUniform

/-!
# App. G, degree 2: the corner family for quadratic single sums (skeleton)

Written check: `notes/duet/lean-E-1219/G3-CORNERS.md` §15.

Target: `MultiCorner.MCSingle b P γ q u₀ c η` for `natDegree P = 2`, with `u₀, c, η` before `P`.
The top layer of `IntMC.lean` is degree-generic (`IntMC.mcSingle_of_mcInt` takes
`MCIntU b d γ 1 q` for any `d`), so only the INT layer `MCIntU b 2 γ D q` is new.

The d = 2 corner-family model is the IntQ one-corner model (`H4.IntQ.C2`: `μ = .05`,
`B = ⌊.03ν⌋`, `C2.Mset`, `C2.jw`, `C2.endpts`, `C2.v0`) with the corner-family summand
`IntMC.famF` and label draw laws (`IntMC.MC.labCtx`, degree-generic). The slot set `S⁺` of the
d ≥ 3 family equals INT's slot set at d = 2 and no slot is active, so the law of `(x, M)` is
`C2.jw` itself (no `S⁺` weight). The tests (9) change (`MCQ.pass9Q`): at d = 2 the same-path,
other-label mixed test on the identity line `l/U + n/V = 0` is the constant `-l κ_ι/U`, which
fails for every sample (G3-CORNERS §15.3), so it is excluded for every label at path `0`.

Here (no `sorry`):
* the model: `MCQ.modelQ`, `MCQ.lawWQ`, `MCQ.termQ`, `MCQ.lawMassQ`, `MCQ.pass9Q`,
  `MCQ.failMassQ` (`MC.tmeanP`, `MC.flowFam`, `MC.labCtx` reused);
* the three INT-level claims for the d = 2 family (closed `Prop`s, `RegimeQU`/`ForPU` form,
  savings and offset exponent before `P`): `SamplingMCQ`, `HighMCQ` (with the `C_P⁺` guard
  `CPOKM`), `LowMCQ`;
* **PROVED**: `mcIntUQ_of_claims : SamplingMCQ → HighMCQ → LowMCQ → MCIntU b 2 γ D q` and
  `mcSingleQ_of_claims` (`MCSingle` for every `P` of degree `2`, `u₀, c, η` before `P`).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4.Int (Prm Ctx Sched lam HaightOK CPOK claim_haight_exists claim_CP_exists final_bound)
open H4.IntU (withCP ForPU)
open H4.IntQ
open H4.IntQU (RegimeQU regimeQU_and regimeQU_pick)
open scoped Classical

/-! ## The d = 2 corner-family model -/

namespace MCQ

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

/-- the sampling model (INT §6 ¶2, IntQ parameters) with the corner-family summand. -/
noncomputable def modelQ (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (a a' : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct,
    C2.jw ct x M * (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
      then 1 else 0) *
      ‖((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
        ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y,
          famF ct.b ct.P γ m ρ ε Rp (ct.pos x M u y).toNat‖

/-- the sampling law: `(x, M)` from `C2.jw` (uniform at d = 2), `u` uniform, two draws (8) per
step for the step's label at its formal corner. -/
noncomputable def lawWQ {N : ℕ} (ms : MSched ct.H N q) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) : ℝ :=
  C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
    ∏ i, ((MC.labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t i) *
          (MC.labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t' i))

noncomputable def termQ {N : ℕ} (ms : MSched ct.H N q) (ε : (Fin q → Bool) → ℕ) (γ : ℝ)
    (Rp : ℝ[X]) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s,
    ∑ t' ∈ ct.tbox ms.s, lawWQ ct m ρ ms x M u t t' * MC.tmeanP ct m ρ ms ε γ Rp x M u t t'

noncomputable def lawMassQ {N : ℕ} (ms : MSched ct.H N q) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s,
    ∑ t' ∈ ct.tbox ms.s, lawWQ ct m ρ ms x M u t t'

/-- tests (9) over the corners `(path ω, label ι)` with the IntQ endpoints; distinguished
`(0, lab0)`. **d = 2 change** (G3-CORNERS §15.3): the mixed test is excluded on the identity
line `l/U + n/V = 0` for every label at path `0` (at d = 2 it is the constant `-l κ_ι/U` there,
`κ_ι = a_{0,ι} - a_{0,lab0} = 2 a₂ m σ_ι`, and fails for every sample). -/
def pass9Q {N : ℕ} (ms : MSched ct.H N q) (ℓ : ℝ) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) : Prop :=
  let a : (Fin N → Bool) → (Fin q → Bool) → ℝ := fun ω ι =>
    (((derivative (MC.labCtx ct m ρ ι).P).eval (ct.zc ms.s x M u t t' ω) : ℤ) : ℝ)
  let U : ℝ := (ct.b : ℝ) ^ C2.B ct
  let V0 : ℝ := (ct.b : ℝ) ^ C2.v0 ct ℓ
  let Lc : ℤ := (ct.L ℓ : ℤ) ^ 100
  let Yq : ℝ := (ct.Y : ℝ) ^ (-(1 / 4 : ℝ))
  ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ Lc → 1 ≤ |n| → |n| ≤ Lc →
    ∀ v ∈ C2.endpts ct ℓ, ∀ ω : Fin N → Bool, ∀ ι : Fin q → Bool,
      Yq ≤ H4.dist1 (n * a ω ι / (ct.b : ℝ) ^ v) ∧
      Yq ≤ H4.dist1 (l * V0 * a (fun _ => false) (lab0 q) / U) ∧
      ((ω = fun _ => false) ∧ (l : ℝ) / U + n / (ct.b : ℝ) ^ v = 0 ∨
        Yq ≤ H4.dist1 (l * a (fun _ => false) (lab0 q) / U + n * a ω ι / (ct.b : ℝ) ^ v))

noncomputable def failMassQ {N : ℕ} (ms : MSched ct.H N q) (ℓ : ℝ) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s,
    ∑ t' ∈ ct.tbox ms.s, if pass9Q ct m ρ ms ℓ x M u t t' then 0 else lawWQ ct m ρ ms x M u t t'

end MCQ

/-! ## The INT-level claims for the d = 2 family (closed `Prop`s, savings before `P`) -/

/-- INT §6 ¶2 for the d = 2 family (sum → model). OPEN. -/
def SamplingMCQ (b : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPU b 2 pr (fun P cts =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ ε : (Fin q → Bool) → ℕ,
        ‖∑ x ∈ Ico a a', famF b P γ m ρ ε Rp x‖
          ≤ 4 * (b : ℝ) ^ ν * MCQ.modelQ (cts ν) m ρ ε γ Rp a a' + C * ((b : ℝ) ^ ν) ^ (1 - c)))

/-- INT §6 for the d = 2 family (high bands deleted; schedule over path × label; PR
"Quadratics" for moved draws), with the `C_P⁺` guard. OPEN. -/
def HighMCQ (b : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b 2 pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ,
      ∀ ν, ν0 ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν → ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
      ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ,
        ∃ N ≤ Nmax, ∃ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s ∧
          (MCQ.modelQ (cts ν) m ρ ε γ Rp a a') ^ p
            ≤ C * MCQ.termQ (cts ν) m ρ ms ε γ Rp + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- INT §7–§8 for the d = 2 family (the terminal quantity is power-small). OPEN here; split in
`IntMCQLow` into `Eq9MCQ`, `BlockDelMCQ`, `TerminalCfgQ` (+ `LawMassMCQ`, PROVED). -/
def LowMCQ (b : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b 2 pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s → MCQ.termQ (cts ν) m ρ ms ε γ Rp ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- **Middle-layer assembly, d = 2** (PROVED; the `integers_quadratic_uniform_of_claims` pattern
with `C_P⁺ = C_P + 2`): the three d = 2 family claims give `MCIntU b 2 γ D q`. Separation
(`claimQ_separation_exists_holds`), bands (`claimQ_bands_exist_holds`), Haight, `C_P` and
`final_bound` are the proved public lemmas. -/
theorem mcIntUQ_of_claims (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ)
    (hS : SamplingMCQ b γ D q) (hH : HighMCQ b γ D q) (hL : LowMCQ b γ D q) :
    MCIntU b 2 γ D q := by
  obtain ⟨m, E, hE⟩ := claim_haight_exists 2 (by norm_num)
  obtain ⟨a0, ha1, ha2, c0, hc0, l', hs⟩ :=
    H4.IntQ.claimQ_separation_exists_holds 2 rfl m E hE
  obtain ⟨pr, ⟨⟨c1, hc1, ηS, hηS, FS⟩, ⟨p, hp, Nmax, c2, hc2, ηH, hηH, FH⟩, FL⟩, hm, hEE, ha0, hk⟩ :=
    regimeQU_pick (regimeQU_and hS (regimeQU_and hH hL)) m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨c3, hc3, ηL, hηL, FL'⟩ := FL Nmax
  have hc' : 0 < min c2 c3 := lt_min hc2 hc3
  set η := min ηS (min ηH ηL) with hηdef
  have hη : 0 < η := lt_min hηS (lt_min hηH hηL)
  refine ⟨min c1 (min c2 c3 / p), lt_min hc1 (div_pos hc' (by exact_mod_cast hp)), η, hη, ?_⟩
  intro P hPd hlead
  obtain ⟨CP0, hCP0⟩ := claim_CP_exists b hb P
  set CP := CP0 + P.natDegree with hCPdef
  have hCP : CPOK b P CP := cpok_add b (by omega) P CP0 _ hCP0
  have hCPM : CPOKM b P CP := cpokM_of_cpok b P CP0 hCP0
  have hE' : HaightOK P.natDegree (withCP pr CP).m (withCP pr CP).E := by
    show HaightOK P.natDegree pr.m pr.E
    rw [hm, hEE, hPd]; exact hE
  have ha1' : lam P.natDegree ≤ (withCP pr CP).a0 := by
    show lam P.natDegree ≤ pr.a0
    rw [ha0, hPd]; exact ha1
  have ha2' : (withCP pr CP).a0 ≤ 2 * lam P.natDegree := by
    show pr.a0 ≤ 2 * lam P.natDegree
    rw [ha0, hPd]; exact ha2
  obtain ⟨ν1, bands, hbands⟩ :=
    H4.IntQ.claimQ_bands_exist_holds b hb P hPd (withCP pr CP) hE' ha1' ha2' hk
  obtain ⟨C1, hC1, ν01, hS'⟩ := FS P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2', hC2, ν02, hH'⟩ := FH P hPd hlead CP hCP ν1 bands hbands hCPM
  obtain ⟨C3, hC3, ν03, hL'⟩ := FL' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨4 * (C2' * C3 + C2') ^ ((p : ℝ)⁻¹) + C1, max ν01 (max ν02 ν03), ?_⟩
  intro ν hν a a' ha ha' R hR mm hm1 hm2 ρ hρ hρb ε
  have hν1 : ν01 ≤ ν := le_trans (le_max_left _ _) hν
  have hν2 : ν02 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν3 : ν03 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hF : FamOK b ν η mm ρ := ⟨hm1, hm2, hρ, hρb⟩
  have hFS : FamOK b ν ηS mm ρ := famOK_mono (by omega) (min_le_left _ _) hF
  have hFH : FamOK b ν ηH mm ρ :=
    famOK_mono (by omega) ((min_le_right _ _).trans (min_le_left _ _)) hF
  have hFL : FamOK b ν ηL mm ρ :=
    famOK_mono (by omega) ((min_le_right _ _).trans (min_le_right _ _)) hF
  have h1 := hS' ν hν1 a a' ha ha' R hR mm ρ hFS ε
  obtain ⟨N, hN, ms, hms, h2⟩ := hH' ν hν2 a a' ha ha' R hR mm ρ hFH ε
  have h3 := hL' ν hν3 R hR mm ρ hFL ε N hN ms hms
  have h2' : (MCQ.modelQ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) mm ρ ε γ R a a') ^ p
      ≤ (C2' * C3 + C2') * ((b : ℝ) ^ ν) ^ (-(min c2 c3)) := by
    have e3 : ((b : ℝ) ^ ν) ^ (-c3) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right c2 c3; linarith)
    have e2 : ((b : ℝ) ^ ν) ^ (-c2) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_left c2 c3; linarith)
    have := mul_le_mul_of_nonneg_left h3 hC2
    have := mul_le_mul_of_nonneg_left e3 (mul_nonneg hC2 hC3)
    have := mul_le_mul_of_nonneg_left e2 hC2
    nlinarith
  exact final_bound _ _ _ C1 c1 _ _ p hX hp hC1 (by positivity) h1 h2'

/-- **App. G, d = 2 assembly** (PROVED): the three d = 2 family claims (twists of degree `≤ 1`)
give `MCSingle` for every `P` of degree `2` with positive leading coefficient, with `u₀`, the
saving and the offset exponent chosen before `P`. -/
theorem mcSingleQ_of_claims (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ)
    (hS : SamplingMCQ b γ 1 q) (hH : HighMCQ b γ 1 q) (hL : LowMCQ b γ 1 q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c η :=
  mcSingle_of_mcInt b hb 2 γ q (mcIntUQ_of_claims b hb γ 1 q hS hH hL)

end H4P.HL.UR.DC.IntMCQ

#print axioms H4P.HL.UR.DC.IntMCQ.mcIntUQ_of_claims
#print axioms H4P.HL.UR.DC.IntMCQ.mcSingleQ_of_claims
