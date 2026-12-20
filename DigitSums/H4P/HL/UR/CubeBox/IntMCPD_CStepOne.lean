import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_CStepCore
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_StabMain
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_HCancel
import DigitSums.H4.IntPC_cauchy_step

/-!
# App. G, pairs (`d ≥ 3`): `PH.CSAtPP` at one scale `(ν, K)`

For the pair label `lb = (i, ι)` with `k = k_i`: the label context `labC k ι` (polynomial
`P_k(· + ρ ι)`) is `labC k lab0` (polynomial `Q = P_k(· + ρ₀)`) shifted by `δ = ρ ι − ρ₀`
(`labC_shift`). INT (6) for it at `(x, M)` on the support `WPP ≠ 0` is `CSP.coreFP` for `Q` with
the letter `δ` (support: the label-`i` half of `WPP`; Hasse bound `labC_hK`; separation `stPP_sep`).
The word step is the public `claimP_cauchy_step_nu` for the context `labC k ι`.

* `labC_shift`, `labC_eval`; **`csAtPP_one`** (PROVED).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace CSP

lemma labC_shift (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (k : ℕ) (ι : Fin q → Bool) :
    (PMC.labC pc ρ k ι).P = (PMC.labC pc ρ k (lab0 q)).P.comp
      (Polynomial.X + Polynomial.C (ρ ι - ρ (lab0 q))) := by
  show (Pk pc.P k).comp (Polynomial.X + Polynomial.C (ρ ι)) =
    ((Pk pc.P k).comp (Polynomial.X + Polynomial.C (ρ (lab0 q)))).comp
      (Polynomial.X + Polynomial.C (ρ ι - ρ (lab0 q)))
  rw [Polynomial.comp_assoc]
  congr 1
  simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
  rw [add_assoc, ← Polynomial.C_add]
  congr 2
  ring

lemma labC_eval (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (k1 k2 : ℕ)
    (lb : Bool × (Fin q → Bool)) (n : ℤ) :
    (PMC.labC pc ρ (kOf k1 k2 lb.1) lb.2).P.eval n = PH.valPP pc ρ k1 k2 lb n := by
  show ((Pk pc.P (kOf k1 k2 lb.1)).comp (Polynomial.X + Polynomial.C (ρ lb.2))).eval n =
    pc.P.eval ((kOf k1 k2 lb.1 : ℤ) * (n + ρ lb.2))
  unfold Pk
  simp [Polynomial.eval_comp]

set_option maxHeartbeats 8000000 in
/-- **`CSAtPP` at one scale.** -/
theorem csAtPP_one (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (hb : 2 ≤ pc.b)
    (hd : 3 ≤ pc.d) (hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd) (ht0 : 0 ≤ pc.t)
    (hKX : (pc.K : ℝ) = pc.Xr ^ pc.t)
    (c0 : ℝ) (hc0 : 0 < c0) (l' : ℕ)
    (hS : SepOKPPlus pc.d pc.pr.m pc.pr.E pc.pr.a0 c0 l' pc.t) (hk : l' ≤ pc.pr.k)
    (ha1 : lam pc.d ≤ pc.pr.a0) (hm1 : 1 ≤ pc.pr.m) (hν1 : 1 ≤ pc.ν)
    (hνc : ((pc.d : ℝ) + 1) < c0 * pc.ν)
    (hρ0 : |((ρ (lab0 q) : ℤ) : ℝ)| ≤ pc.Xr)
    (hδ : ∀ ι : Fin q → Bool, |(((ρ ι - ρ (lab0 q) : ℤ)) : ℝ)| ≤ pc.Xr ^ (pc.base.Δ / 10))
    (Hmax : ℕ) (hH : pc.base.H ≤ Hmax)
    (hfin : (pc.d : ℝ) * ((pc.d : ℝ) * (((Hmax : ℝ) + 2) ^ pc.d *
      claimP_eq6_B pc.base c0 (claimP_stability_Kl pc.P (6 * pc.b)))) ≤
        pc.Xr ^ (-(15 * pc.base.Δ)))
    (c4 : ℝ) (hc4 : 0 < c4)
    (hBP : ∀ h : Fin pc.base.H, pc.bd.top h ≤ pc.bd.p h ∧
      (pc.bd.p h : ℝ) ≤ pc.bd.bot h + 4 * pc.base.Δ * pc.ν)
    (hΔ : 0 < pc.base.Δ) (hη0 : 0 < pc.pr.η1) (hη1 : pc.pr.η1 ≤ pc.base.Δ / 20)
    (hχ0 : 0 < pc.pr.χ) (hχ1 : pc.pr.χ ≤ 1)
    (hc4w : ∀ h : Fin pc.base.H, 2 * c4 ≤ pc.pr.χ * pc.base.η h)
    (hc4Δ : c4 ≤ 10 * pc.base.Δ)
    (hl1 : 4 * ((pc.d * pc.d ^ (pc.base.H + 1) : ℕ) : ℝ) ≤ ((pc.b : ℝ) ^ pc.ν) ^ c4)
    (hl2 : 4 ≤ ((pc.b : ℝ) ^ pc.ν) ^ pc.base.Δ)
    (hl3 : 2 ≤ ((pc.b : ℝ) ^ pc.ν) ^ (pc.base.Δ / 20))
    (k1 k2 : ℕ) (hk1 : k1 ∈ pc.kbox) (hk2 : k2 ∈ pc.kbox) (lb : Bool × (Fin q → Bool)) :
    PH.CSAtPP pc ρ k1 k2 lb c4 := by
  intro x hx0 hxN M hM hW hh lo hi hlo hhi hw1 hw2 v hv uh huh ul hul y hy Δt hΔt hmon hguard
  set k : ℕ := kOf k1 k2 lb.1 with hkdef
  have hK1 : 1 ≤ pc.K := by
    have : pc.K ≤ k1 := (Finset.mem_Ico.1 hk1).1
    by_contra hc
    have h0 : pc.K = 0 := by omega
    have := (Finset.mem_Ico.1 hk1).2
    omega
  have hkb : pc.K ≤ k ∧ k < 2 * pc.K := by
    rw [hkdef]; unfold kOf; split_ifs
    · exact Finset.mem_Ico.1 hk2
    · exact Finset.mem_Ico.1 hk1
  have hk0 : k ≠ 0 := by omega
  obtain ⟨hld, hls, hlsP, hlg, hlM, hlΔ, hlX⟩ := labC_congr pc ρ k hk0 (lab0 q)
  obtain ⟨hld', -, -, -, -, hlΔ', -⟩ := labC_congr pc ρ k hk0 lb.2
  set ctQ := PMC.labC pc ρ k (lab0 q) with hctQ
  set ctL := PMC.labC pc ρ k lb.2 with hctL
  set δ : ℤ := ρ lb.2 - ρ (lab0 q) with hδdef
  have hb1 : (1 : ℝ) ≤ pc.b := by exact_mod_cast (by omega : 1 ≤ pc.b)
  have hX1 : 1 ≤ pc.Xr := one_le_pow₀ hb1
  have hX0 : 0 < pc.Xr := by linarith
  -- the support of the label-`i` half of `WPP`
  have hWQ : ∀ τ ∈ MC.slotsP ctQ, 0 < τ.2.2.2 →
      (τ.2.2.2 : ℝ) < ((ctQ.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ctQ.d + pc.d * pc.t) * ctQ.ν →
      H4.dist1 (ctQ.phi (τ.1, τ.2.2.1, τ.2.2.2) x M) < MC.sigP ctQ τ := by
    intro τ hτ hD hDlt
    have hτA : τ ∈ PMC.activePP pc := by
      unfold PMC.activePP
      rw [Finset.mem_filter]
      rw [hlsP] at hτ
      rw [hld] at hDlt
      exact ⟨hτ, hD, hDlt⟩
    rw [stPP_W_prod] at hW
    have h1 := (Finset.prod_ne_zero_iff.mp hW) (τ, lb.1)
      (Finset.mem_product.mpr ⟨hτA, Finset.mem_univ _⟩)
    rw [one_mul] at h1
    rw [hlg]
    exact claim_eq6_ptent _ _ (stP_sig_pos pc.base hb τ) h1
  -- separation
  have hsep0 := stPP_sep pc.base hd pc.t hB c0 l' hS hk ha1 hm1 hν1 hνc
  have hsepQ : ∀ τ ∈ MC.slotsP ctQ,
      ((ctQ.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ctQ.d + pc.d * pc.t) * ctQ.ν ≤ τ.2.2.2 →
      ((ctQ.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ctQ.d + pc.d * pc.t + c0) * ctQ.ν ≤ τ.2.2.2 := by
    rw [hld, hlsP]; exact hsep0
  -- Hasse bound at `x`
  have hkT : (k : ℝ) ≤ 2 * pc.Xr ^ pc.t := by
    rw [← hKX]; exact_mod_cast hkb.2.le
  have hx5 : |(x : ℝ)| ≤ 5 * (pc.b : ℝ) * pc.Xr := by
    rw [abs_of_nonneg (by exact_mod_cast hx0)]
    have h1 : (x : ℝ) < (pc.xN : ℝ) := by exact_mod_cast hxN
    have e : (pc.xN : ℝ) = 4 * pc.b * pc.Xr := by
      change ((4 * pc.b * pc.b ^ pc.ν : ℕ) : ℝ) = _; push_cast; rfl
    have : (0 : ℝ) ≤ pc.b * pc.Xr := by positivity
    linarith
  have hKQ := labC_hK pc ρ k hk0 hb ht0 hkT hρ0 x hx5
  have hKl0 : 0 ≤ claimP_stability_Kl pc.P (6 * pc.b) :=
    claimP_stability_Kl_nonneg pc.P _ (by positivity)
  -- INT (6) for the label context `ctL` at `(x, M)`
  have E6 : ∀ h : Fin pc.base.H, ∀ (u : Fin pc.base.H → ℤ) (y : ℤ),
      (∀ i, (|u i| : ℝ) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (pc.base.Δ / 10)) →
      (|y| : ℝ) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (pc.base.Δ / 10) →
      H4.dist1 (((ctL.P.eval (x + ((∑ i : Fin pc.base.H, pc.base.q i M * u i) - pc.base.q h M * u h)
            + (pc.base.Q : ℤ) * y + pc.base.q h M * u h)
          - ctL.P.eval (x + ((∑ i : Fin pc.base.H, pc.base.q i M * u i) - pc.base.q h M * u h)
            + (pc.base.Q : ℤ) * y)
          - pc.base.q h M * u h * (derivative ctL.P).eval
            (x + ((∑ i : Fin pc.base.H, pc.base.q i M * u i) - pc.base.q h M * u h)
              + (pc.base.Q : ℤ) * y) : ℤ) : ℝ) / (pc.b : ℝ) ^ (pc.bd.p h))
        ≤ ((pc.b : ℝ) ^ pc.ν) ^ (-(15 * pc.base.Δ)) := by
    intro h u y hu hy'
    have hde : ctQ.d = (pc.d - 2) + 2 := by rw [hld]; show pc.d = _; omega
    have hu' : ∀ i, |(u i : ℝ)| ≤ ctQ.Xr ^ (ctQ.Δ / 10) := by
      intro i; rw [hlΔ]; exact hu i
    have hy'' : |(y : ℝ)| ≤ ctQ.Xr ^ (ctQ.Δ / 10) := by rw [hlΔ]; exact hy'
    have hδ' : |(δ : ℝ)| ≤ ctQ.Xr ^ (ctQ.Δ / 10) := by
      rw [hlΔ]; exact hδ lb.2
    have core := coreFP ctQ (pc.d * pc.t) c0 hb (by rw [hld]; exact hd) (by rw [hlΔ]; exact hΔ)
      hc0 hsepQ Hmax hH (pc.d - 2) hde x (claimP_stability_Kl pc.P (6 * pc.b)) hKl0 hKQ M
      (by rw [hlM]; exact hM) hWQ h u y hu' hy'' δ hδ'
      ((∑ i : Fin pc.base.H, pc.base.q i M * u i) - pc.base.q h M * u h + (pc.base.Q : ℤ) * y)
      (pc.base.q h M * u h) rfl rfl
    have hB' : claimP_eq6_B ctQ c0 (claimP_stability_Kl pc.P (6 * pc.b)) =
        claimP_eq6_B pc.base c0 (claimP_stability_Kl pc.P (6 * pc.b)) := by
      unfold claimP_eq6_B; rw [hld, hlΔ, hlX]
    rw [hB', hld] at core
    have core' := core.trans hfin
    have hev : ∀ z' : ℤ, ctL.P.eval z' = ctQ.P.eval (z' + δ) := by
      intro z'
      show (PMC.labC pc ρ k lb.2).P.eval z' = ctQ.P.eval (z' + δ)
      rw [labC_shift, Polynomial.eval_comp]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rfl
    have hder : ∀ z' : ℤ, (derivative ctL.P).eval z' = (derivative ctQ.P).eval (z' + δ) := by
      intro z'
      show (derivative (PMC.labC pc ρ k lb.2).P).eval z' = (derivative ctQ.P).eval (z' + δ)
      rw [labC_shift, Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp]
      simp only [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
        add_zero, Polynomial.eval_one, one_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      rfl
    rw [hev, hev, hder]
    have r1 : ∀ a s c w' : ℤ, a + s + c + w' + δ = a + (δ + (s + c)) + w' := by intros; ring
    have r2 : ∀ a s c : ℤ, a + s + c + δ = a + (δ + (s + c)) := by intros; ring
    rw [r1, r2]
    exact core'
  -- the word step for `ctL`
  have hev' : ∀ n : ℤ, ctL.P.eval n = PH.valPP pc ρ k1 k2 lb n :=
    fun n => labC_eval pc ρ k1 k2 lb n
  have hdL : ctL.P.natDegree ≠ 0 := by
    have : ctL.d = pc.d := hld'
    show ctL.d ≠ 0
    omega
  have G := claimP_cauchy_step_nu ctL pc.base.Δ hb hdL c4 hc4 hBP hΔ hη0 hη1 hχ0 hχ1 hc4w hc4Δ
    (by
      have : ctL.d = pc.d := hld'
      rw [this]; exact hl1) hl2 hl3 x M
    (fun h u y hu hy' => by simp only [sum_ite_zero]; exact E6 h u y hu hy')
  have hguard' : ((ctL.b : ℝ) ^ ctL.ν) ^ (-c4) < H4.dist1 (((ctL.P.eval
      (x + ∑ i : Fin ctL.H, (if i < hh then ctL.q i M * v i else 0) + ctL.q hh M * uh
        + ∑ i : Fin ctL.H, (if hh < i then ctL.q i M * (ul i : ℤ) else 0)
        + (ctL.Q : ℤ) * y) : ℤ) : ℝ) / (ctL.b : ℝ) ^ lo) := by
    rw [hev']; exact hguard
  have := G hh lo hi hlo hhi hw1 hw2 v hv uh huh ul hul y hy Δt hΔt hmon hguard'
  rw [hev', hev'] at this
  exact this

end CSP

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.CSP.labC_shift
#print axioms H4P.HL.UR.DC.IntMCPD.CSP.csAtPP_one
