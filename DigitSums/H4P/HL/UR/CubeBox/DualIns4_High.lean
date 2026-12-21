import DigitSums.H4P.HL.UR.CubeBox.DualIns4_G_IntMCPQ4_Mark
import DigitSums.H4P.HL.UR.CubeBox.DualIns4_Rows

/-!
# DualIns4 (node N6a, High part): the weighted model is controlled by the weighted terminal

The generated `_dw` chain (`DualIns4_G_*`, from `d1220-scripts/dualins4_gen_high.py`) proves the
`d = 2` pair High stage for a GENERAL twist function `Rp : ℤ → ℂ` (clamped by `twU`) in place of
`e(R(n))`: `IntMCPQ.highMCPQ_holds_dw` (PROVED, no new hypothesis; the proofs used only
`‖twist‖ ≤ 1`; the `= 1` norm facts were weakened to `≤ 1` at five places, see the `PATCHES`
of the script).  With the twist
`e(R(n)) · W(n)` (`twW`) this is the High stage with the dual pair weight carried.

Here (no `sorry`):
* `twW`, `norm_twW_le`, `FpF_dw_twW` (`FpF_dw (twW R W) = FpFW R W`), `modelPPQ_dw_twW`;
* `LowDualQ0` (OPEN): the weighted terminal `termPPQ_dw (twW R (dualW r M g₁ g₂))` is power-small;
* **`modelDualQ0_of_low`**: `LowDualQ0 → ModelDualQ0` (High with the carried weight + root);
* **`deg2DualPairGe3_of_low`** and the rows `ur_uniform_holds_of_low`,
  `prime_tuples_holds_of_low`, `dual_insert_holds_of_low` from `LowDualQ0All`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.DualIns4

open H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4P.HL.UR.DC.IntMCPQ
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU
open H4P.SpecHL (dualFn)

noncomputable section

/-- the twist with the weight carried: `n ↦ e(R(n)) · W(n)`. -/
def twW (Rf : ℕ → ℕ → ℝ[X]) (W : ℕ → ℕ → ℤ → ℂ) (k1 k2 : ℕ) (n : ℤ) : ℂ :=
  CubeBox.e ((Rf k1 k2).eval (n : ℝ)) * W k1 k2 n

theorem norm_twW_le (Rf : ℕ → ℕ → ℝ[X]) (W : ℕ → ℕ → ℤ → ℂ) (hW : ∀ k1 k2 n, ‖W k1 k2 n‖ ≤ 1)
    (k1 k2 : ℕ) (n : ℤ) : ‖twW Rf W k1 k2 n‖ ≤ 1 := by
  unfold twW
  rw [norm_mul, norm_eP, one_mul]
  exact hW k1 k2 n

theorem FpF_dw_twW (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (γ : ℝ)
    (ε : (Fin q → Bool) → ℕ) (Rf : ℕ → ℕ → ℝ[X]) (W : ℕ → ℕ → ℤ → ℂ)
    (hW : ∀ k1 k2 n, ‖W k1 k2 n‖ ≤ 1) (k1 k2 : ℕ) (n : ℤ) :
    PMC.FpF_dw pc ρ γ ε (twW Rf W k1 k2) k1 k2 n = FpFW pc ρ γ ε (Rf k1 k2) k1 k2 (W k1 k2) n := by
  unfold PMC.FpF_dw FpFW PMC.FpF
  rw [twU_of_le _ (fun m => norm_twW_le Rf W hW k1 k2 m)]
  unfold twW
  ring

theorem modelPPQ_dw_twW (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (γ : ℝ)
    (ε : (Fin q → Bool) → ℕ) (Rf : ℕ → ℕ → ℝ[X]) (W : ℕ → ℕ → ℤ → ℂ)
    (hW : ∀ k1 k2 n, ‖W k1 k2 n‖ ≤ 1) (a a' : ℕ → ℕ → ℕ) :
    PMCQ.modelPPQ_dw pc ρ γ ε (twW Rf W) a a' = modelPPQW pc ρ γ ε Rf W a a' := by
  unfold PMCQ.modelPPQ_dw modelPPQW
  simp only [FpF_dw_twW pc ρ γ ε Rf W hW]

/-- **OPEN (the terminal, N6b + N6c)**: the `q = 0` weighted terminal quantity, with the dual
pair weight carried in the twist, is power-small (`LowMCPQ` with `e(R) → e(R) · W`). -/
def LowDualQ0 (b : ℕ) (γ : ℝ) (D r : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ForPPU b 2 u pp (fun P pcs =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
      ∀ (M : ℕ) [NeZero M] (g₁ g₂ : ZMod M → ℂ), (∀ x, ‖g₁ x‖ ≤ 1) → (∀ x, ‖g₂ x‖ ≤ 1) →
      ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N 0, PMC.SchedOKPP (pcs ν K) s →
        PMCQ.termPPQ_dw (pcs ν K) (fun _ : Fin 0 → Bool => (0 : ℤ)) s γ (fun _ => 0)
          (twW Rf (dualW r M g₁ g₂)) ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- **OPEN**: `LowDualQ0` for every admissible `(b, γ, D, r ≥ 3, u > 0)`. -/
def LowDualQ0All : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ D r : ℕ, 3 ≤ r →
    ∀ u : ℝ, 0 < u → LowDualQ0 b γ D r u

set_option maxHeartbeats 4000000 in
/-- **PROVED**: the weighted model is power-small once the weighted terminal is (the High stage
with the dual weight carried, `highMCPQ_holds_dw`, and the `p`-th root). -/
theorem modelDualQ0_of_low (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D r : ℕ) (u : ℝ) (hu : 0 < u)
    (hL : LowDualQ0 b γ D r u) : ModelDualQ0 b γ D r u := by
  refine pregimeQU_mono (pregimeQU_and (highMCPQ_holds_dw b hb γ D 0 u hu) hL) ?_
  rintro pp ⟨⟨p, hp, Nmax, c2, hc2, η, hη, FH⟩, FL⟩
  obtain ⟨c3, hc3, FL'⟩ := FL Nmax
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  refine ⟨min c2 c3 / p, div_pos (lt_min hc2 hc3) hp0, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν02, H2⟩ := FH P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C3, hC3, ν03, H3⟩ := FL' P hPd hlead CP hCP ν1 bands hbands
  set K1 : ℝ := C2 * C3 + C2 with hK1
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨K1 ^ ((p : ℝ)⁻¹), by positivity, max ν02 ν03, ?_⟩
  intro ν hν K hK a a' haa Rf hRf M _ g₁ g₂ hg₁ hg₂
  have hν2 : ν02 ≤ ν := le_trans (le_max_left _ _) hν
  have hν3 : ν03 ≤ ν := le_trans (le_max_right _ _) hν
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ hb1
  have hX0 : (0 : ℝ) < (b : ℝ) ^ ν := by linarith
  have hinj : Function.Injective (fun _ : Fin 0 → Bool => (0 : ℤ)) :=
    fun ω ω' _ => Subsingleton.elim ω ω'
  have hρ : FamOKP b ν η (fun _ : Fin 0 → Bool => (0 : ℤ)) :=
    ⟨hinj, fun ω => by simp; positivity⟩
  have hW : ∀ k1 k2 n, ‖dualW r M g₁ g₂ k1 k2 n‖ ≤ 1 :=
    fun k1 k2 n => norm_dualW_le r M g₁ g₂ hg₁ hg₂ k1 k2 n
  obtain ⟨N, hN, s, hs, h2⟩ := H2 ν hν2 K hK a a' haa (twW Rf (dualW r M g₁ g₂))
    (fun _ _ => trivial) (fun _ => 0) hρ (fun _ => 0)
  have h3 := H3 ν hν3 K hK Rf hRf M g₁ g₂ hg₁ hg₂ N hN s hs
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  set Mo : ℝ := modelPPQW pc (fun _ : Fin 0 → Bool => (0 : ℤ)) γ (fun _ => 0) Rf
    (dualW r M g₁ g₂) a a' with hMo
  have hMoeq : PMCQ.modelPPQ_dw pc (fun _ : Fin 0 → Bool => (0 : ℤ)) γ (fun _ => 0)
      (twW Rf (dualW r M g₁ g₂)) a a' = Mo := modelPPQ_dw_twW pc _ γ _ Rf _ hW a a'
  have hMo0 : 0 ≤ Mo := by
    rw [← hMoeq]; exact PHQ.modelPPQ_nonneg_dw pc _ γ _ _ a a'
  rw [hMoeq] at h2
  have hm : min c2 c3 ≤ c2 := min_le_left _ _
  have hm' : min c2 c3 ≤ c3 := min_le_right _ _
  have e3 : X ^ (-c3) ≤ X ^ (-(min c2 c3)) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have e2 : X ^ (-c2) ≤ X ^ (-(min c2 c3)) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hpow : Mo ^ p ≤ K1 * X ^ (-(min c2 c3)) := by
    have t1 := mul_le_mul_of_nonneg_left h3 hC2
    have t2 := mul_le_mul_of_nonneg_left e3 (mul_nonneg hC2 hC3)
    have t3 := mul_le_mul_of_nonneg_left e2 hC2
    rw [hK1]
    nlinarith
  have hpn : (p : ℕ) ≠ 0 := by omega
  have hroot : Mo ≤ (K1 * X ^ (-(min c2 c3))) ^ ((p : ℝ)⁻¹) := by
    calc Mo = (Mo ^ p) ^ ((p : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hMo0 hpn).symm
      _ ≤ (K1 * X ^ (-(min c2 c3))) ^ ((p : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg hMo0 p) hpow (by positivity)
  calc Mo ≤ (K1 * X ^ (-(min c2 c3))) ^ ((p : ℝ)⁻¹) := hroot
    _ = K1 ^ ((p : ℝ)⁻¹) * X ^ (-(min c2 c3 / p)) := by
        rw [Real.mul_rpow hK10 (by positivity), ← Real.rpow_mul hX0.le]
        congr 2
        field_simp

/-- **PROVED**: `Deg2DualPairGe3` from `LowDualQ0All`. -/
theorem deg2DualPairGe3_of_low (h : LowDualQ0All) : DualIns3.Deg2DualPairGe3 :=
  deg2DualPairGe3_of_model fun b hb γ hγ D r hr u hu =>
    modelDualQ0_of_low b hb γ D r u hu (h b hb γ hγ D r hr u hu)

/-- **Row 1.3 / 1.4: `thm:ur-uniform`** (frozen spec) from `LowDualQ0All`. -/
theorem ur_uniform_holds_of_low (h : LowDualQ0All) : type_of% @H4P.SpecHL.ur_uniform :=
  DualIns3.ur_uniform_holds_or_reduced3 (deg2DualPairGe3_of_low h)

/-- **Row 4.1: `cor:prime-tuples`** (frozen spec) from `LowDualQ0All` and [KKL26]. -/
theorem prime_tuples_holds_of_low (h : LowDualQ0All) (hKKL : H4P.HL.UR.KKL26_PolyPET) :
    type_of% @H4P.SpecHL.prime_tuples :=
  DualIns3.prime_tuples_holds_or_reduced3 (deg2DualPairGe3_of_low h) hKKL

/-- **`lem:dual-insert`** (`DualBoxInput`) from `LowDualQ0All`. -/
theorem dual_insert_holds_of_low (h : LowDualQ0All) : DualBoxInput :=
  DualIns3.dual_insert_holds_or_reduced3 (deg2DualPairGe3_of_low h)

end

end H4P.HL.UR.DC.DualIns4

#print axioms H4P.HL.UR.DC.IntMCPQ.highMCPQ_holds_dw
#print axioms H4P.HL.UR.DC.DualIns4.FpF_dw_twW
#print axioms H4P.HL.UR.DC.DualIns4.modelDualQ0_of_low
#print axioms H4P.HL.UR.DC.DualIns4.deg2DualPairGe3_of_low
#print axioms H4P.HL.UR.DC.DualIns4.ur_uniform_holds_of_low
#print axioms H4P.HL.UR.DC.DualIns4.prime_tuples_holds_of_low
#print axioms H4P.HL.UR.DC.DualIns4.dual_insert_holds_of_low
