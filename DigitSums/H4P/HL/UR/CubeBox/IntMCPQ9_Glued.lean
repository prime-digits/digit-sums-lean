import DigitSums.H4P.HL.UR.CubeBox.IntMCQD6_Main

/-!
# App. G, `d = 2` pairs (IntMCPQ9): the single-label cube at a glued shift

In the glue part of the window `¬ IdGapNZ` (IntMCPQ7) the retained `B`-block of the first-dilate
labels is, per sample, the label-product cube `cfgCube(σ, ε, φ)` at the sample's shift `φ`
(`d1220-scripts/mcpq9_window_route.py`, Parts A–C).  `terminalCfgQ_holds` (IntMCQD6_Main) bounds
only its grid average over `φ`.  Here we record that this cannot give the per-sample window node
`BlockDelMCPQwin`, whose terminal is INT's `cubeCarry`:

* **`prod_conjPow_balanced`**: `Π_ι conj^{ε_ι} z = 1` for `|z| = 1` when `ε` has as many even as
  odd values;
* **`exists_balanced`**: such `ε` exist for every `q ≥ 1`;
* **`cfgCube_glued_eq_one`**: if every `⌊σ_ι φ⌋ = 0` (glued shift), the carries do not depend on
  the label and `ε` is balanced, then `cfgCube = 1` (every `γ`);
* **`cubeCarry_sum_small`** (`GammaOK`): `L^{K'ρ'} Σ_κ cubeCarry ≤ C' L^{-(c - K'ρ')}`
  (`H4.Int.terminal_uniform`), `L = b^{Lx}`;
* **`glued_not_controlled`** (`GammaOK`, `q ≥ 1`): for every `K' ≥ 1`, `C` and `ρ' < c/K'`
  there are `Lx` and a glued configuration with
  `C L^{K'ρ'} Σ_κ cubeCarry(K', κ) < cfgCube(σ, ε, φ, κ) = 1`.

So a per-sample bound with the single-label terminal at the sample's shift does not transfer to
the per-sample `cubeCarry` terminal; the window node needs a per-sample argument that sees more
than the retained `B`-block (e.g. `IntMCPQ9_Decay.WinDecayMCPQ`).
-/

open Finset

namespace H4P.HL.UR.DC.IntMCQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC

/-- **PROVED**: a balanced conjugation pattern kills a unimodular `z`. -/
theorem prod_conjPow_balanced {ι : Type*} [Fintype ι] (ε : ι → ℕ)
    (hbal : (univ.filter fun i => Even (ε i)).card = (univ.filter fun i => ¬ Even (ε i)).card)
    (z : ℂ) (hz : ‖z‖ = 1) : ∏ i, conjPow (ε i) z = 1 := by
  unfold conjPow
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ← hbal, ← mul_pow,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

/-- **PROVED**: balanced patterns exist on `Fin q → Bool` for `q ≥ 1` (flip coordinate `0`). -/
theorem exists_balanced (q : ℕ) (hq : 1 ≤ q) :
    ∃ ε : (Fin q → Bool) → ℕ,
      (univ.filter fun i => Even (ε i)).card = (univ.filter fun i => ¬ Even (ε i)).card := by
  let i0 : Fin q := ⟨0, hq⟩
  refine ⟨fun ι => if ι i0 then 1 else 0, ?_⟩
  refine Finset.card_bij (fun ι _ => Function.update ι i0 (!ι i0)) ?_ ?_ ?_
  · intro ι hι
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι ⊢
    simp only [Function.update_self]
    cases h : ι i0 <;> simp_all
  · intro a _ c _ hac
    funext j
    have := congrFun hac j
    by_cases hj : j = i0
    · subst hj
      simp only [Function.update_self] at this
      cases ha : a i0 <;> cases hc : c i0 <;> simp_all
    · simpa [Function.update_of_ne hj] using this
  · intro c hc
    refine ⟨Function.update c i0 (!c i0), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      simp only [Function.update_self]
      cases h : c i0 <;> simp_all
    · funext j
      by_cases hj : j = i0
      · subst hj; simp
      · simp [Function.update_of_ne hj]

/-- **PROVED**: at a glued shift, with label-free carries and balanced `ε`, the label-product
cube is identically `1` (for every `γ`). -/
theorem cfgCube_glued_eq_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K' : ℕ) {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (φ : ℝ) (κ0 : (Fin K' → Bool) → ℕ)
    (hφ : ∀ ι, ⌊(σ ι : ℝ) * φ⌋ = 0)
    (hbal : (univ.filter fun i => Even (ε i)).card = (univ.filter fun i => ¬ Even (ε i)).card) :
    cfgCube b hb γ Lx K' σ ε φ (fun ω _ => κ0 ω) = 1 := by
  haveI : NeZero (b ^ Lx) := ⟨pow_ne_zero _ (by omega)⟩
  have hlab : ∀ (x : ZMod (b ^ Lx)) (hh : Fin K' → ZMod (b ^ Lx)) (ω : Fin K' → Bool),
      (∏ ι : Fin q → Bool, conjPow (ε ι)
        (H4.Spec.e (γ * ((Nat.digits b (H4.cvert x hh ω + ((⌊(σ ι : ℝ) * φ⌋ : ℤ) : ZMod (b ^ Lx))
          + (κ0 ω : ZMod (b ^ Lx))).val).sum : ℝ)))) = 1 := by
    intro x hh ω
    simp only [hφ, Int.cast_zero, add_zero]
    exact prod_conjPow_balanced ε hbal _ (H4.norm_e _)
  unfold cfgCube
  simp only [hlab, H4.GCSAux.cpow_one, Finset.prod_const_one, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, mul_one]
  have hLc : ((b ^ Lx : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero _ (by omega)
  rw [inv_mul_cancel₀ hLc, norm_one, mul_one, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  rw [← mul_pow, inv_mul_cancel₀ (by exact_mod_cast pow_ne_zero _ (by omega)), one_pow]

/-- **PROVED** (`GammaOK`): the node's terminal, with the restriction loss `L^{K'ρ'}`, is
`≤ C' L^{-(c - K'ρ')}`. -/
theorem cubeCarry_sum_small (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) (Kmax : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C' : ℝ, 0 ≤ C' ∧ ∀ K', 1 ≤ K' → K' ≤ Kmax → ∀ (ρ' : ℝ) (Lx : ℕ),
      ((b : ℝ) ^ Lx) ^ ((K' : ℝ) * ρ') *
          ∑ κ : (Fin K' → Bool) → Fin (K' + 1), H4.Int.cubeCarry b hb γ Lx K' (fun ω => (κ ω : ℕ))
        ≤ ((Fintype.card ((Fin K' → Bool) → Fin (K' + 1)) : ℝ) * C') *
            ((b : ℝ) ^ Lx) ^ (-(c - (K' : ℝ) * ρ')) := by
  obtain ⟨c, hc, C, hC, H⟩ := H4.Int.terminal_uniform b hb γ hγ Kmax
  refine ⟨c, hc, C, hC, fun K' h1 h2 ρ' Lx => ?_⟩
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hX : (0 : ℝ) < (b : ℝ) ^ Lx := pow_pos hb0 _
  have hS : ∑ κ : (Fin K' → Bool) → Fin (K' + 1), H4.Int.cubeCarry b hb γ Lx K' (fun ω => (κ ω : ℕ))
      ≤ (Fintype.card ((Fin K' → Bool) → Fin (K' + 1)) : ℝ) * (C * (b : ℝ) ^ (-(c * Lx))) := by
    calc _ ≤ ∑ _κ : (Fin K' → Bool) → Fin (K' + 1), C * (b : ℝ) ^ (-(c * Lx)) :=
          Finset.sum_le_sum fun κ _ => H K' h1 h2 Lx _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have he : (b : ℝ) ^ (-(c * Lx)) = ((b : ℝ) ^ Lx) ^ (-c) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]; ring_nf
  rw [he] at hS
  have hpos : 0 ≤ ((b : ℝ) ^ Lx) ^ ((K' : ℝ) * ρ') := Real.rpow_nonneg hX.le _
  calc ((b : ℝ) ^ Lx) ^ ((K' : ℝ) * ρ') *
        ∑ κ : (Fin K' → Bool) → Fin (K' + 1), H4.Int.cubeCarry b hb γ Lx K' (fun ω => (κ ω : ℕ))
      ≤ ((b : ℝ) ^ Lx) ^ ((K' : ℝ) * ρ') *
        ((Fintype.card ((Fin K' → Bool) → Fin (K' + 1)) : ℝ) * (C * ((b : ℝ) ^ Lx) ^ (-c))) :=
        mul_le_mul_of_nonneg_left hS hpos
    _ = ((Fintype.card ((Fin K' → Bool) → Fin (K' + 1)) : ℝ) * C) *
          (((b : ℝ) ^ Lx) ^ ((K' : ℝ) * ρ') * ((b : ℝ) ^ Lx) ^ (-c)) := by ring
    _ = _ := by rw [← Real.rpow_add hX]; ring_nf

/-- **PROVED** (`GammaOK`, `q ≥ 1`): the per-sample single-label terminal at a glued shift is
not controlled by the node's `cubeCarry` terminal: for every `K' ≥ 1`, `C ≥ 0` and `ρ' < c/K'`
there are `Lx` and a glued configuration (`σ = 0`, `φ = 0`, balanced `ε`, any label-free carries)
with `C L^{K'ρ'} Σ_κ cubeCarry < cfgCube = 1`. -/
theorem glued_not_controlled (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) (q : ℕ)
    (hq : 1 ≤ q) (Kmax : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ K', 1 ≤ K' → K' ≤ Kmax → ∀ C : ℝ, 0 ≤ C → ∀ ρ' : ℝ,
      (K' : ℝ) * ρ' < c → ∃ Lx : ℕ, ∃ ε : (Fin q → Bool) → ℕ,
        ∀ (σ : (Fin q → Bool) → ℤ) (φ : ℝ), (∀ ι, ⌊(σ ι : ℝ) * φ⌋ = 0) →
        ∀ κ0 : (Fin K' → Bool) → ℕ,
          C * ((b : ℝ) ^ Lx) ^ ((K' : ℝ) * ρ') *
              ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                H4.Int.cubeCarry b hb γ Lx K' (fun ω => (κ ω : ℕ))
            < cfgCube b hb γ Lx K' σ ε φ (fun ω _ => κ0 ω) := by
  obtain ⟨c, hc, C', hC', H⟩ := cubeCarry_sum_small b hb γ hγ Kmax
  obtain ⟨ε, hbal⟩ := exists_balanced q hq
  refine ⟨c, hc, fun K' h1 h2 C hC ρ' hρ' => ?_⟩
  set A : ℝ := (Fintype.card ((Fin K' → Bool) → Fin (K' + 1)) : ℝ) * C' with hA
  have hA0 : 0 ≤ A := by positivity
  have hlim0 : Filter.Tendsto (fun Lx : ℕ => (b : ℝ) ^ Lx) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hb)
  have hlim : Filter.Tendsto (fun Lx : ℕ => C * (A * ((b : ℝ) ^ Lx) ^ (-(c - (K' : ℝ) * ρ'))))
      Filter.atTop (nhds 0) := by
    have h2 := (tendsto_rpow_neg_atTop (by linarith : 0 < c - (K' : ℝ) * ρ')).comp hlim0
    simpa using (h2.const_mul A).const_mul C
  obtain ⟨Lx, hLx⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  refine ⟨Lx, ε, fun σ φ hφ κ0 => ?_⟩
  rw [cfgCube_glued_eq_one b hb γ Lx K' σ ε φ κ0 hφ hbal]
  have hk := H K' h1 h2 ρ' Lx
  calc C * ((b : ℝ) ^ Lx) ^ ((K' : ℝ) * ρ') *
          ∑ κ : (Fin K' → Bool) → Fin (K' + 1), H4.Int.cubeCarry b hb γ Lx K' (fun ω => (κ ω : ℕ))
        = C * (((b : ℝ) ^ Lx) ^ ((K' : ℝ) * ρ') *
          ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
            H4.Int.cubeCarry b hb γ Lx K' (fun ω => (κ ω : ℕ))) := by ring
    _ ≤ C * (A * ((b : ℝ) ^ Lx) ^ (-(c - (K' : ℝ) * ρ'))) := mul_le_mul_of_nonneg_left hk hC
    _ < 1 := hLx

end H4P.HL.UR.DC.IntMCQ

#print axioms H4P.HL.UR.DC.IntMCQ.prod_conjPow_balanced
#print axioms H4P.HL.UR.DC.IntMCQ.exists_balanced
#print axioms H4P.HL.UR.DC.IntMCQ.cfgCube_glued_eq_one
#print axioms H4P.HL.UR.DC.IntMCQ.cubeCarry_sum_small
#print axioms H4P.HL.UR.DC.IntMCQ.glued_not_controlled
