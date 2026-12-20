import DigitSums.H4P.HL.UR.CubeBox.IntMCQLow

/-!
# Duet D (20 Dec), d = 2: `TerminalCfgQ` was FALSE as stated without a condition on `γ`

The original `TerminalCfgQ b hb γ q` (`IntMCQLow`) carried no hypothesis on `γ`; that form is kept
on record as `TerminalCfgQ_unguarded`, and the spec node `TerminalCfgQ` (and `TermAvgQ`) now carry
`GammaOK b γ` (D3, 20 Dec). For `γ = 0` the digit
function `f(v) = e(γ s_b(v))` is `≡ 1`, so `cfgCube = 1` for every configuration and
`cfgCarry = 1` for every grid, while the node claims `cfgCarry ≤ C L^{-c}` for all `Lx`.

* `cfgCube_gamma_zero`, `cfgCarry_gamma_zero` (PROVED): both equal `1` at `γ = 0`.
* **`not_terminalCfgQ_unguarded_zero : ¬ TerminalCfgQ_unguarded b hb 0 q`** (PROVED, every
  `b ≥ 2`, every `q`).

Numerically (`d1220-scripts/mcqd_cfg_check.py`, Part A) the node also fails for every `γ` with
`(b - 1) γ ∈ ℤ` (e.g. `b = 3, γ = 1/2`: `cfgCarry ≈ 0.5`; `b = 5, γ = 1/4`: `≈ 0.67`), since then
`f(v) = e(γ v)` up to wrap-around. The same holds for `TermAvgQ` (it bounds a law average of
`termCfg ≥ cfgCube`). **Fix** (now in the spec, `IntMCQLow`): the hypothesis
`GammaOK b γ := ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z` (as in `IntMCD.mcSingle_deg3_holds` and
`H4.terminal_uniform`) on `TerminalCfgQ`, `TermAvgQ`, and hence on `mcSingleQ_of_open`.
`MCSingle` itself fails for `γ = 0` (the sum of `e(R(x))` with `R = 0` is `X`).
-/

open Finset

namespace H4P.HL.UR.DC.IntMCQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC

theorem e_zero' : H4.Spec.e 0 = 1 := by simp [H4.Spec.e]

theorem conjPow_one' (k : ℕ) : conjPow k 1 = 1 := by
  unfold conjPow; split_ifs <;> simp

/-- **PROVED**: at `γ = 0` the label-product cube is identically `1`. -/
theorem cfgCube_gamma_zero (b : ℕ) (hb : 2 ≤ b) (Lx K' : ℕ) {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (φ : ℝ)
    (κ : (Fin K' → Bool) → (Fin q → Bool) → ℕ) : cfgCube b hb 0 Lx K' σ ε φ κ = 1 := by
  haveI : NeZero (b ^ Lx) := ⟨pow_ne_zero _ (by omega)⟩
  have hL : ((b ^ Lx : ℕ) : ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero _ (by omega)
  unfold cfgCube
  simp only [zero_mul, e_zero', conjPow_one', Finset.prod_const_one, H4.GCSAux.cpow_one,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have hLc : ((b ^ Lx : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero _ (by omega)
  rw [inv_mul_cancel₀ hLc, norm_one, mul_one, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  rw [← mul_pow, inv_mul_cancel₀ (by exact_mod_cast pow_ne_zero _ (by omega)), one_pow]

/-- **PROVED**: at `γ = 0`, `cfgCarry = 1` for every grid `G ≥ 1`. -/
theorem cfgCarry_gamma_zero (b : ℕ) (hb : 2 ≤ b) (Lx K' : ℕ) {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (G : ℕ) (hG : 1 ≤ G)
    (κ : (Fin K' → Bool) → (Fin q → Bool) → ℕ) : cfgCarry b hb 0 Lx K' σ ε G κ = 1 := by
  unfold cfgCarry
  simp only [cfgCube_gamma_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have : ((G * b ^ Lx : ℕ) : ℝ) ≠ 0 := by
    have : 0 < G * b ^ Lx := Nat.mul_pos (by omega) (pow_pos (by omega) _)
    exact_mod_cast this.ne'
  exact inv_mul_cancel₀ this

/-- **PROVED: the unguarded `TerminalCfgQ` is false at `γ = 0`** (every base `b ≥ 2`, every `q`).
-/
theorem not_terminalCfgQ_unguarded_zero (b : ℕ) (hb : 2 ≤ b) (q : ℕ) :
    ¬ TerminalCfgQ_unguarded b hb 0 q := by
  intro h
  obtain ⟨c, hc, ε₀, hε₀, C, hC, H⟩ := h 1
  set K0 : ℝ := (Fintype.card (Fin q → Bool) : ℝ)
  have h1 : Filter.Tendsto (fun ν : ℕ => (b : ℝ) ^ ν) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hb)
  have hlimC : Filter.Tendsto (fun ν : ℕ => C * ((b : ℝ) ^ ν) ^ (-c)) Filter.atTop (nhds 0) := by
    have h2 := (tendsto_rpow_neg_atTop hc).comp h1
    simpa using h2.const_mul C
  have hlimE : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ ε₀) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hε₀).comp h1
  obtain ⟨Lx, hLx1, hLx2⟩ := ((hlimC.eventually (gt_mem_nhds one_pos)).and
    (hlimE.eventually (Filter.eventually_ge_atTop K0))).exists
  set e := Fintype.equivFin (Fin q → Bool)
  let σ : (Fin q → Bool) → ℤ := fun ι => ((e ι : ℕ) : ℤ)
  have hσ : Function.Injective σ := by
    intro i j hij
    have : ((e i : ℕ) : ℤ) = ((e j : ℕ) : ℤ) := hij
    exact e.injective (Fin.ext (by exact_mod_cast this))
  have hσb : ∀ ι, ((|σ ι| : ℤ) : ℝ) ≤ ((b : ℝ) ^ Lx) ^ ε₀ := by
    intro ι
    have hlt : ((e ι : ℕ) : ℝ) ≤ K0 := by
      have := (e ι).isLt
      have h2 : ((e ι : ℕ) : ℝ) ≤ ((Fintype.card (Fin q → Bool) : ℕ) : ℝ) := by
        exact_mod_cast this.le
      exact h2
    have : ((|σ ι| : ℤ) : ℝ) = ((e ι : ℕ) : ℝ) := by
      have h3 : |σ ι| = ((e ι : ℕ) : ℤ) := abs_of_nonneg (by positivity)
      rw [h3]; push_cast; rfl
    rw [this]
    exact hlt.trans hLx2
  have hb' := H 1 le_rfl le_rfl Lx σ hσ hσb (fun _ => 0) 1 le_rfl (fun _ _ => 0)
  rw [cfgCarry_gamma_zero b hb Lx 1 σ _ 1 le_rfl] at hb'
  linarith

end H4P.HL.UR.DC.IntMCQ

#print axioms H4P.HL.UR.DC.IntMCQ.cfgCube_gamma_zero
#print axioms H4P.HL.UR.DC.IntMCQ.cfgCarry_gamma_zero
#print axioms H4P.HL.UR.DC.IntMCQ.not_terminalCfgQ_unguarded_zero
