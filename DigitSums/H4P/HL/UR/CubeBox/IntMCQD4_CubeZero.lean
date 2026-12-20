import DigitSums.H4P.HL.UR.CubeBox.IntMCQD4_TermZero

/-!
# App. G, d = 2 (MCQD4): the `K' = 0` cube of `termCfg` is controlled by the `K' = 1` cube

`TermAvgQ` averages `termCfg`, which contains the cube dimension `K' = 0` (the absolute mean of
the label product), while `TerminalCfgQ` only covers `K' ≥ 1` (`IntMCQD_Plan`, last item).
Here, for every number of labels `q`:

* `norm_gip_le_cube`: `‖gip s L F‖ ≤ L^{-s} Σ_h ‖L⁻¹ Σ_x Π_ω cpow_ω F_ω(x + ω·h)‖`;
* **`cfgCube_zero_sq_le`**: `cfgCube_{K'=0}(κ)^2 ≤ cfgCube_{K'=1}(κ ∘ tail)`, pointwise in `φ`
  (`|E_v F|² = E_h E_v F(v) conj F(v+h) ≤ E_h |E_v F(v) conj F(v+h)|`);
* **`cfgCarry_zero_le_of_terminal`**: `TerminalCfgQ` (with `Kmax = 1`) bounds the grid average of
  the `K' = 0` cube by `(C + 1) L^{-c/2}` (Jensen on the grid).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open scoped Classical

/-- **PROVED**: a Gowers inner product is at most the cube average of the absolute inner means. -/
theorem norm_gip_le_cube (s L : ℕ) [NeZero L] (F : (Fin s → Bool) → ZMod L → ℂ) :
    ‖H4.gip s L F‖ ≤ (L : ℝ)⁻¹ ^ s * ∑ h : Fin s → ZMod L,
      ‖((L : ℂ))⁻¹ * ∑ x : ZMod L, ∏ ω : Fin s → Bool, H4.cpow ω (F ω (H4.cvert x h ω))‖ := by
  unfold H4.gip
  rw [Finset.sum_comm]
  have e : ((L : ℂ) ^ (s + 1))⁻¹ * ∑ h : Fin s → ZMod L, ∑ x : ZMod L,
      ∏ ω : Fin s → Bool, H4.cpow ω (F ω (H4.cvert x h ω)) =
      ∑ h : Fin s → ZMod L, (((L : ℝ)⁻¹ ^ s : ℝ) : ℂ) *
        (((L : ℂ))⁻¹ * ∑ x : ZMod L, ∏ ω : Fin s → Bool, H4.cpow ω (F ω (H4.cvert x h ω))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    push_cast
    rw [pow_succ, mul_inv, inv_pow]
    ring
  rw [e, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun h _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **PROVED**: the `K' = 0` label cube squared is at most the `K' = 1` cube with the same carries
at both vertices. -/
theorem cfgCube_zero_sq_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx : ℕ) {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (φ : ℝ)
    (κ : (Fin 0 → Bool) → (Fin q → Bool) → ℕ) :
    cfgCube b hb γ Lx 0 σ ε φ κ ^ 2 ≤ cfgCube b hb γ Lx 1 σ ε φ (fun ω => κ (Fin.tail ω)) := by
  haveI : NeZero (b ^ Lx) := ⟨pow_ne_zero _ (by omega)⟩
  set A : (Fin 0 → Bool) → ZMod (b ^ Lx) → ℂ := fun ω => labProd b γ Lx σ ε φ (κ ω) with hA
  have h0 : cfgCube b hb γ Lx 0 σ ε φ κ = ((b ^ Lx : ℕ) : ℝ)⁻¹ ^ 0 *
      ∑ hh : Fin 0 → ZMod (b ^ Lx), ‖(((b ^ Lx : ℕ) : ℂ))⁻¹ * ∑ x : ZMod (b ^ Lx),
        ∏ ω : Fin 0 → Bool, H4.cpow ω (A ω (H4.cvert x hh ω))‖ := rfl
  have h1 : cfgCube b hb γ Lx 1 σ ε φ (fun ω => κ (Fin.tail ω)) = ((b ^ Lx : ℕ) : ℝ)⁻¹ ^ 1 *
      ∑ hh : Fin 1 → ZMod (b ^ Lx), ‖(((b ^ Lx : ℕ) : ℂ))⁻¹ * ∑ x : ZMod (b ^ Lx),
        ∏ ω : Fin 1 → Bool, H4.cpow ω (A (Fin.tail ω) (H4.cvert x hh ω))‖ := rfl
  rw [h0, h1]
  exact (cube_family_sq (b ^ Lx) 0 A).trans (norm_gip_le_cube 1 (b ^ Lx) _)

/-- **PROVED**: `TerminalCfgQ` also controls the `K' = 0` cube (grid average, exponent `c/2`). -/
theorem cfgCarry_zero_le_of_terminal (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) (q : ℕ)
    (hT : TerminalCfgQ b hb γ q) :
    ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ Lx : ℕ, ∀ σ : (Fin q → Bool) → ℤ, Function.Injective σ →
      (∀ ι, ((|σ ι| : ℤ) : ℝ) ≤ ((b : ℝ) ^ Lx) ^ ε₀) → ∀ ε : (Fin q → Bool) → ℕ,
      ∀ G : ℕ, 1 ≤ G → ∀ κ : (Fin 0 → Bool) → (Fin q → Bool) → ℕ,
        cfgCarry b hb γ Lx 0 σ ε G κ ≤ C * ((b : ℝ) ^ Lx) ^ (-c) := by
  obtain ⟨c, hc, ε₀, hε₀, C, hC, H⟩ := hT hγ 1
  refine ⟨c / 2, by positivity, ε₀, hε₀, C + 1, by positivity, ?_⟩
  intro Lx σ hσ hσb ε G hG κ
  set N : ℕ := G * b ^ Lx with hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hXb : (0 : ℝ) < (b : ℝ) ^ Lx := by positivity
  set a : ℕ → ℝ := fun j => cfgCube b hb γ Lx 0 σ ε ((j : ℝ) / G) κ with ha
  have hw : ∑ j ∈ Finset.range N, ((N : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hNr.ne']
  have hpm := Real.pow_arith_mean_le_arith_mean_pow (Finset.range N) (fun _ => ((N : ℝ))⁻¹) a
    (fun _ _ => by positivity) hw (fun j _ => cfgCube_nonneg _ _ _ _ _ _ _ _ _) 2
  have hcar : cfgCarry b hb γ Lx 0 σ ε G κ = ∑ j ∈ Finset.range N, ((N : ℝ))⁻¹ * a j := by
    unfold cfgCarry; rw [Finset.mul_sum]
  have hsq : ∑ j ∈ Finset.range N, ((N : ℝ))⁻¹ * a j ^ 2 ≤
      cfgCarry b hb γ Lx 1 σ ε G (fun ω => κ (Fin.tail ω)) := by
    unfold cfgCarry
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (cfgCube_zero_sq_le b hb γ Lx σ ε _ κ) (by positivity)
  have h1 := H 1 le_rfl le_rfl Lx σ hσ hσb ε G hG (fun ω => κ (Fin.tail ω))
  set t := cfgCarry b hb γ Lx 0 σ ε G κ with ht
  have ht0 : 0 ≤ t := by
    rw [hcar]; exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (cfgCube_nonneg _ _ _ _ _ _ _ _ _)
  have ht2 : t ^ 2 ≤ C * ((b : ℝ) ^ Lx) ^ (-c) := by
    rw [hcar]; exact hpm.trans (hsq.trans h1)
  have e1 : t = (t ^ 2) ^ ((2 : ℕ) : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast ht0 (by norm_num)).symm
  rw [e1]
  calc (t ^ 2) ^ ((2 : ℕ) : ℝ)⁻¹ ≤ (C * ((b : ℝ) ^ Lx) ^ (-c)) ^ ((2 : ℕ) : ℝ)⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg ht0 _) ht2 (by positivity)
    _ = C ^ ((2 : ℕ) : ℝ)⁻¹ * ((b : ℝ) ^ Lx) ^ (-(c / 2)) := by
        rw [Real.mul_rpow hC (Real.rpow_nonneg hXb.le _), ← Real.rpow_mul hXb.le]
        congr 2
        push_cast
        ring
    _ ≤ (C + 1) * ((b : ℝ) ^ Lx) ^ (-(c / 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hXb.le _)
        calc C ^ ((2 : ℕ) : ℝ)⁻¹ ≤ (C + 1) ^ ((2 : ℕ) : ℝ)⁻¹ :=
              Real.rpow_le_rpow hC (by linarith) (by positivity)
          _ ≤ (C + 1) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = C + 1 := Real.rpow_one _

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.norm_gip_le_cube
#print axioms H4P.HL.UR.DC.IntMCQD2.cfgCube_zero_sq_le
#print axioms H4P.HL.UR.DC.IntMCQD2.cfgCarry_zero_le_of_terminal
