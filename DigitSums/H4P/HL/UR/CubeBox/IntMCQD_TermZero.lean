import DigitSums.H4P.HL.UR.CubeBox.IntMCQD_Term
import DigitSums.H4.CarryAutomaton

/-!
# Duet D (20 Dec), d = 2: the label-free case of `LabelGowersQ` (non-vacuity check)

For `q = 0` (one label) the label product is a translate of `f` or of `conj f`, whose Gowers norm
is that of `f`; `H4.carry_automaton` gives the decay. Hence (PROVED, generic `γ`):
* `gcube_translate`, `gcube_conj`, `gcube_conjPow_re` (bookkeeping);
* `carry_uniform`: `H4.carry_automaton` uniformly in the order `1 ≤ k ≤ K`;
* **`labelGowersQ_zero : GammaOK b γ → LabelGowersQ b hb γ 0`** and
  **`terminalCfgQ_zero : TerminalCfgQ b hb γ 0`** (via `terminalCfgQ_of_labelGowers`; the spec
  node carries `GammaOK b γ` since D3).

This checks that `LabelGowersQ`/`TerminalCfgQ` are stated with the right quantifier order and
normalisation (the `q = 0` instance is INT's `cubeCarry` bound). The open content of
`LabelGowersQ` is the case `q ≥ 1` (several labels; see `IntMCQD_Term`).
-/

open Finset

namespace H4P.HL.UR.DC.IntMCQ

open H4P.HL.UR.DC.CubeBox

theorem gcube_translate (s L : ℕ) [NeZero L] (f : ZMod L → ℂ) (a : ZMod L) :
    H4.gcube s L (fun y => f (y + a)) = H4.gcube s L f := by
  unfold H4.gcube H4.gip
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight a)
    (fun x => ∑ h : Fin s → ZMod L, ∏ ω : Fin s → Bool, H4.cpow ω (f (H4.cvert x h ω)))]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => ?_
  refine Finset.prod_congr rfl fun ω _ => ?_
  simp [H4.GCSAux.cvert_add]

theorem gcube_conj (s L : ℕ) [NeZero L] (f : ZMod L → ℂ) :
    H4.gcube s L (fun y => starRingEnd ℂ (f y)) = starRingEnd ℂ (H4.gcube s L f) := by
  unfold H4.gcube H4.gip
  simp only [H4.GCSAux.cpow_conj, ← map_prod, ← map_sum, map_mul, map_inv₀, map_pow,
    map_natCast]

theorem gcube_conjPow_re (s L : ℕ) [NeZero L] (k : ℕ) (f : ZMod L → ℂ) :
    (H4.gcube s L (fun y => conjPow k (f y))).re = (H4.gcube s L f).re := by
  unfold conjPow
  by_cases hk : Even k
  · simp only [hk, if_true]
  · simp only [hk, if_false]
    rw [gcube_conj, Complex.conj_re]

/-- `H4.carry_automaton`, uniformly in the order `1 ≤ k ≤ K`. -/
theorem carry_uniform (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) (K : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → k ≤ K → ∀ (Lx : ℕ) [NeZero (b ^ Lx)],
      ‖H4.cubeAvg (b ^ Lx) k (fun v => H4.Spec.e (γ * ((Nat.digits b v.val).sum : ℝ)))‖
        ≤ C * (b : ℝ) ^ (-(c * Lx)) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  induction K with
  | zero => exact ⟨1, one_pos, 0, le_rfl, fun k h1 h2 => by omega⟩
  | succ K ih =>
    obtain ⟨c, hc, C, hC, H⟩ := ih
    obtain ⟨c', hc', C', H'⟩ := H4.carry_automaton b hb γ hγ (K + 1) (by omega)
    refine ⟨min c c', lt_min hc hc', max (max C C') 0, le_max_right _ _,
      fun k h1 h2 Lx _ => ?_⟩
    have mono : ∀ e : ℝ, min c c' ≤ e → ∀ C0 : ℝ, C0 ≤ max (max C C') 0 →
        C0 * (b : ℝ) ^ (-(e * Lx)) ≤ max (max C C') 0 * (b : ℝ) ^ (-(min c c' * Lx)) := by
      intro e he C0 hC0
      have hL : (0 : ℝ) ≤ Lx := by positivity
      have e1 : (b : ℝ) ^ (-(e * Lx)) ≤ (b : ℝ) ^ (-(min c c' * Lx)) :=
        Real.rpow_le_rpow_of_exponent_le hb1 (by nlinarith)
      calc C0 * (b : ℝ) ^ (-(e * Lx)) ≤ max (max C C') 0 * (b : ℝ) ^ (-(e * Lx)) :=
            mul_le_mul_of_nonneg_right hC0 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 (le_max_right _ _)
    rcases Nat.lt_or_ge k (K + 1) with hlt | hge
    · exact (H k h1 (by omega) Lx).trans
        (mono c (min_le_left _ _) C (le_trans (le_max_left _ _) (le_max_left _ _)))
    · obtain rfl : k = K + 1 := by omega
      exact (H' Lx).trans
        (mono c' (min_le_right _ _) C' (le_trans (le_max_right _ _) (le_max_left _ _)))

/-- **PROVED**: `LabelGowersQ` for one label (`q = 0`), generic `γ`. -/
theorem labelGowersQ_zero (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) :
    LabelGowersQ b hb γ 0 := by
  intro Kmax
  obtain ⟨c, hc, C, hC, H⟩ := carry_uniform b hb γ hγ (Kmax + 1)
  refine ⟨c, hc, 1, one_pos, C, hC, ?_⟩
  intro k hk1 hk2 Lx σ _ _ ε G hG c'
  haveI : NeZero (b ^ Lx) := ⟨pow_ne_zero _ (by omega)⟩
  set f : ZMod (b ^ Lx) → ℂ := fun v => H4.Spec.e (γ * ((Nat.digits b v.val).sum : ℝ)) with hf
  have hX : (0 : ℝ) < (b : ℝ) ^ Lx := by positivity
  have hbnd : C * (b : ℝ) ^ (-(c * Lx)) = C * ((b : ℝ) ^ Lx) ^ (-c) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  have hterm : ∀ φ : ℝ,
      (H4.gcube k (b ^ Lx) (labProd b γ Lx σ ε φ c')).re ≤ C * ((b : ℝ) ^ Lx) ^ (-c) := by
    intro φ
    set d : Fin 0 → Bool := default
    set a : ZMod (b ^ Lx) := ((⌊(σ d : ℝ) * φ⌋ : ℤ) : ZMod (b ^ Lx)) + (c' d : ZMod (b ^ Lx))
    have hlab : labProd b γ Lx σ ε φ c' = fun y => conjPow (ε d) (f (y + a)) := by
      funext y
      unfold labProd
      rw [Fintype.prod_subsingleton _ d]
      simp only [hf, a, add_assoc]
    rw [hlab, gcube_conjPow_re (k := ε d) (f := fun y => f (y + a)), gcube_translate]
    have hc : H4.gcube k (b ^ Lx) f = H4.cubeAvg (b ^ Lx) k f := rfl
    rw [hc, ← hbnd]
    exact (Complex.re_le_norm _).trans (H k (by omega) (by omega) Lx)
  have hN : (0 : ℝ) < ((G * b ^ Lx : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (pow_pos (by omega) _)
  calc ((G * b ^ Lx : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (G * b ^ Lx),
        (H4.gcube k (b ^ Lx) (labProd b γ Lx σ ε ((j : ℝ) / G) c')).re
      ≤ ((G * b ^ Lx : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (G * b ^ Lx),
          C * ((b : ℝ) ^ Lx) ^ (-c) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm _) (by positivity)
    _ = C * ((b : ℝ) ^ Lx) ^ (-c) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hN.ne', one_mul]

/-- **PROVED**: the corrected terminal node for one label (`q = 0`). -/
theorem terminalCfgQ_zero (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : TerminalCfgQ b hb γ 0 :=
  fun hγ => terminalCfgQ_of_labelGowers b hb γ 0 (labelGowersQ_zero b hb γ hγ) hγ

end H4P.HL.UR.DC.IntMCQ

#print axioms H4P.HL.UR.DC.IntMCQ.gcube_translate
#print axioms H4P.HL.UR.DC.IntMCQ.gcube_conjPow_re
#print axioms H4P.HL.UR.DC.IntMCQ.carry_uniform
#print axioms H4P.HL.UR.DC.IntMCQ.labelGowersQ_zero
#print axioms H4P.HL.UR.DC.IntMCQ.terminalCfgQ_zero
