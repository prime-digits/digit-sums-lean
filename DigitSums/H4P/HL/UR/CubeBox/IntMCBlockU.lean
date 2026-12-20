import DigitSums.H4P.HL.UR.CubeBox.IntMCBlockCore

/-!
# mcL (G3-CORNERS §8): `BUniformMC` PROVED (the retained block is a single-corner block)

The retained block of the family is corner `(0, lab0)`'s block ending at `B` (G3-CORNERS §8).
It is the retained block `claim_block_deletion_g` of the INT context `labCtx lab0`
(polynomial `P(m · + ρ lab0)`, same bands), conjugated `ε lab0` times; the projected directions
`alphaF` are that context's `claim_block_deletion_alpha`; and `pass9P` contains `labCtx lab0`'s
`pass9` (take `ι = lab0` in every test). So (c) for the family is the public
`claim_block_deletion_uniform_ct` for `labCtx lab0`, with the scales of `cts ν` (same `b, ν`,
bands, and `B` since `deg P(m · + ρ) = deg P` for `m ≥ 1`).

PROVED: `labCtx_d`, `labCtx_B`, `labCtx_v0`, `labCtx_endpts`, `labCtx_prev`, `pass9_lab0`,
`gF_eq`, `alphaF_eq`, `bUniformMC_holds`, `blockDelMC_of_two`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

namespace MC

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

theorem labCtx_d (hm : 1 ≤ m) (ι : Fin q → Bool) : (labCtx ct m ρ ι).d = ct.d := by
  show (ct.P.comp (Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C (ρ ι))).natDegree
    = ct.P.natDegree
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [natDegree_comp, natDegree_linear hm0, mul_one]

theorem labCtx_B (hm : 1 ≤ m) (ι : Fin q → Bool) : (labCtx ct m ρ ι).B = ct.B := by
  show Bex (labCtx ct m ρ ι).d ct.ν = Bex ct.d ct.ν
  rw [labCtx_d ct m ρ hm]

theorem labCtx_v0 (hm : 1 ≤ m) (ι : Fin q → Bool) (ℓ : ℝ) :
    (labCtx ct m ρ ι).v0 ℓ = ct.v0 ℓ := by
  unfold Ctx.v0
  rw [labCtx_B ct m ρ hm]
  rfl

theorem labCtx_endpts (hm : 1 ≤ m) (ι : Fin q → Bool) (ℓ : ℝ) :
    (labCtx ct m ρ ι).endpts ℓ = ct.endpts ℓ := by
  unfold Ctx.endpts
  rw [labCtx_v0 ct m ρ hm]
  rfl

theorem labCtx_prev (hm : 1 ≤ m) (ι : Fin q → Bool) (ℓ : ℝ) (v : ℕ) :
    claim_block_deletion_prev (labCtx ct m ρ ι) ℓ v = claim_block_deletion_prev ct ℓ v := by
  unfold claim_block_deletion_prev
  rw [labCtx_endpts ct m ρ hm]

/-- `pass9P` contains the INT tests of the context `labCtx lab0`. -/
theorem pass9_lab0 (hm : 1 ≤ m) {N : ℕ} (ms : MSched ct.H N q) (ℓ : ℝ) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (hp : pass9P ct m ρ ms ℓ x M u t t') :
    (labCtx ct m ρ (lab0 q)).pass9 ms.s ℓ x M u t t' := by
  unfold Ctx.pass9
  unfold pass9P at hp
  dsimp only at hp ⊢
  rw [labCtx_B ct m ρ hm, labCtx_v0 ct m ρ hm, labCtx_endpts ct m ρ hm]
  intro l n hl1 hl2 hn1 hn2 v hv ω
  obtain ⟨h1, h2, h3⟩ := hp l n hl1 hl2 hn1 hn2 v hv ω (lab0 q)
  refine ⟨h1, h2, ?_⟩
  rcases h3 with ⟨⟨hω, -⟩, he⟩ | h
  · exact Or.inl ⟨hω, he⟩
  · exact Or.inr h

theorem cpow_false {N : ℕ} (z : ℂ) : H4.cpow (fun _ : Fin N => false) z = z := by
  unfold H4.cpow; simp

/-- the retained block of the family is `labCtx lab0`'s retained block, conjugated `ε lab0`
times. -/
theorem gF_eq (hm : 1 ≤ m) {N : ℕ} (ms : MSched ct.H N q) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ε : (Fin q → Bool) → ℕ) (γ ℓ : ℝ) :
    gF ct m ρ ms x M u t t' ε γ ℓ = fun y => conjPow (ε (lab0 q))
      (claim_block_deletion_g (labCtx ct m ρ (lab0 q)) ms.s x M u t t' γ ℓ y) := by
  funext y
  unfold gF phiF sgnF claim_block_deletion_g claim_block_deletion_phi
  rw [labCtx_B ct m ρ hm, labCtx_prev ct m ρ hm, cpow_false]
  dsimp only [cor0]
  rw [cpow_false]
  rfl

theorem alphaF_eq (hm : 1 ≤ m) {N : ℕ} (ms : MSched ct.H N q) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) {K : ℕ} (h : Fin K → ℤ) :
    alphaF ct m ρ ms x M u t t' h =
      claim_block_deletion_alpha (labCtx ct m ρ (lab0 q)) ms.s x M u t t' h := by
  funext i
  unfold alphaF claim_block_deletion_alpha
  rw [labCtx_B ct m ρ hm]
  rfl

end MC

set_option maxHeartbeats 2000000 in
/-- **`BUniformMC` PROVED** (`ℓ0 = 1/100`, saving `θ/4` from `LY`; `η` arbitrary): the
retained block is a single-corner block of `labCtx lab0` (`MC.gF_eq`, `MC.alphaF_eq`,
`MC.pass9_lab0`), so `claim_block_deletion_uniform_ct` applies. -/
theorem bUniformMC_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D q : ℕ) :
    BUniformMC b d γ D q := by
  refine regimeU_mono (regimeU_and (bLYU_holds b hb d hd)
    (regimeU_and (bScalesU_holds b hb d hd) (bKboundU_holds b hb d hd))) ?_
  rintro pr ⟨hLY, hSc, hK⟩
  refine ⟨1 / 100, by norm_num, fun ℓ hℓ hℓ' Nmax ϱ hϱ hϱ' => ?_⟩
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ (by linarith)
  obtain ⟨E0, HK0⟩ := hK ℓ hℓ
  set Kmax := 2 ^ Nmax * 2 ^ q * E0 + D + 2 with hKmax
  refine ⟨θ / 4, by positivity, 1, one_pos, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νS, HS⟩ := hSc P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  obtain ⟨νK, HK⟩ := HK0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨2 ^ (Kmax + 1) * 14, by positivity, max (max νL νS) (max νK 200), ?_⟩
  intro ν hν m ρ hF ε N hN ms hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  have hm : 1 ≤ m := hF.1
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνS : νS ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν200 : 200 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  obtain ⟨hLX, hYX, -, hl1⟩ := HL ν hνL
  obtain ⟨hc, hlν, hB5, hBA⟩ := HS ν hνS
  have hE0 := HK ν hνK
  have hνr : (200 : ℝ) ≤ ν := by exact_mod_cast hν200
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  set lc : Ctx := MC.labCtx ct m ρ (lab0 q) with hlc
  have hBl : lc.B = ct.B := MC.labCtx_B ct m ρ hm _
  have hcB : ⌈(0.01 : ℝ) * Real.logb lc.b lc.Y⌉₊ + lc.lexp ℓ < lc.B := by
    rw [hBl]
    have h1 : ((⌈(0.01 : ℝ) * Real.logb ct.b ct.Y⌉₊ + ct.lexp ℓ : ℕ) : ℝ) < ct.B := by
      push_cast
      have : ℓ * ν ≤ ν / 100 := by nlinarith
      linarith
    exact_mod_cast h1
  have hBA' : lc.B ≤ lc.A := by rw [hBl]; exact hBA
  obtain ⟨hlB, hprevB, hBE, -, -⟩ := claim_block_deletion_prev_B lc ℓ hl1 hcB hBA'
  have hp' := MC.pass9_lab0 ct m ρ hm ms ℓ x M u t t' hp
  have hu := claim_block_deletion_uniform_ct lc hb ms.s x M u t t' γ ℓ θ hθ hℓ (by linarith)
    hLX hYX hlB hBA' hprevB hBE hp' _ (τ - τ')
  rw [MC.gF_eq ct m ρ hm ms x M u t t' ε γ ℓ, MC.cube_conjPow, MC.norm_avg_conjPow,
    MC.alphaF_eq ct m ρ hm ms x M u t t']
  refine hu.trans (add_le_add le_rfl ?_)
  have hKle : MC.KF ct (N := N) (q := q) ℓ D ≤ Kmax := by
    have := MC.KF_le ct (N := N) (q := q) ℓ D
    have h4 : 2 ^ N * 2 ^ q * (ct.endpts ℓ).card ≤ 2 ^ Nmax * 2 ^ q * E0 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) le_rfl) hE0
    omega
  have h2 : (2 : ℝ) ^ (MC.KF ct (N := N) (q := q) ℓ D + 1) ≤ 2 ^ (Kmax + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (0 : ℝ) ≤ ((b : ℝ) ^ ν) ^ (-(θ / 4)) := by positivity
  calc (2 : ℝ) ^ (MC.KF ct (N := N) (q := q) ℓ D + 1) * 14 * ((lc.b : ℝ) ^ lc.ν) ^ (-(θ / 4))
      ≤ 2 ^ (Kmax + 1) * 14 * ((b : ℝ) ^ ν) ^ (-(θ / 4)) := by
        apply mul_le_mul_of_nonneg_right _ h3
        linarith

/-- **PROVED**: `BlockDelMC` from the two remaining §8 family nodes. -/
theorem blockDelMC_of_two (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D q : ℕ)
    (hDel : BDeleteMC b d γ D q) (hDen : BDensityMC b d D q) : BlockDelMC b hb d γ D q :=
  blockDelMC_of_parts b hb d hd γ D q hDel (bUniformMC_holds b hb d hd γ D q) hDen

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MC.labCtx_B
#print axioms H4P.HL.UR.DC.IntMC.MC.labCtx_endpts
#print axioms H4P.HL.UR.DC.IntMC.MC.pass9_lab0
#print axioms H4P.HL.UR.DC.IntMC.MC.gF_eq
#print axioms H4P.HL.UR.DC.IntMC.MC.alphaF_eq
#print axioms H4P.HL.UR.DC.IntMC.bUniformMC_holds
#print axioms H4P.HL.UR.DC.IntMC.blockDelMC_of_two
