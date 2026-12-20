import DigitSums.H4P.HL.UR.CubeBox.IntMCQD4_F4
import DigitSums.H4P.HL.UR.CubeBox.IntMCQD_TermZero

/-!
# App. G, d = 2 (MCQD4): `TermAvgQ` for one label (`q = 0`) PROVED, hence `MCSingle` at `q = 0`

For `q = 0` the label product is a single translate of `f = e(γ s_b(·))` (conjugated or not), so
no averaging over the shift parameter `φ` and no equidistribution of `MCQ.phiQ` is needed: every
cube, `K' = 0` included, is bounded pointwise in `φ` by `cfgCube_pow_le` and the uniform carry
automaton `carry_uniform` (orders `1 ≤ k ≤ Kmax + 1`; `k = 1` covers `K' = 0`).

* `cfgCube_q0_le`, `termCfg_q0_le` (pointwise in `φ`, `σ`, `ε`, carries);
* **`termAvgQ_zero : TermAvgQ b hb γ 0`**;
* **`mcSingle_deg2_q0`**: `MCSingle b P γ 0 u₀ c₁ η₁` for every quadratic `P` with positive leading
  coefficient, for generic `γ` (no open input).

`TermAvgQ` for `q ≥ 1` stays OPEN (needs `LabelGowersQ` for `q ≥ 1` and the equidistribution of
`MCQ.phiQ` under the family law).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open H4.Int H4.IntQ
open H4.IntU (withCP ForPU)
open H4.IntQU (RegimeQU regimeQU_and regimeQU_mono massQUd_holds)
open scoped Classical

/-- **PROVED**: one label, every cube dimension `K' ≤ Kmax` (including `0`): the label-product
cube is power-small in `L = b^{Lx}`, pointwise in the shift parameter, offsets and carries. -/
theorem cfgCube_q0_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) (Kmax : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ K', K' ≤ Kmax → ∀ (Lx : ℕ) (σ : (Fin 0 → Bool) → ℤ)
      (ε : (Fin 0 → Bool) → ℕ) (φ : ℝ) (κ : (Fin K' → Bool) → (Fin 0 → Bool) → ℕ),
      cfgCube b hb γ Lx K' σ ε φ κ ≤ C * ((b : ℝ) ^ Lx) ^ (-c) := by
  obtain ⟨c, hc, C, hC, H⟩ := carry_uniform b hb γ hγ (Kmax + 1)
  set p : ℕ := 2 ^ (Kmax + 2) with hp
  have hp0 : (0 : ℝ) < p := by positivity
  refine ⟨c / p, div_pos hc hp0, C + 1, by positivity, ?_⟩
  intro K' hK Lx σ ε φ κ
  haveI : NeZero (b ^ Lx) := ⟨pow_ne_zero _ (by omega)⟩
  set f : ZMod (b ^ Lx) → ℂ := fun v => H4.Spec.e (γ * ((Nat.digits b v.val).sum : ℝ)) with hf
  have hXb1 : (1 : ℝ) ≤ (b : ℝ) ^ Lx := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hXb : (0 : ℝ) < (b : ℝ) ^ Lx := by linarith
  have hg : (H4.gcube (K' + 1) (b ^ Lx) (labProd b γ Lx σ ε φ (κ (fun _ => false)))).re
      ≤ C * ((b : ℝ) ^ Lx) ^ (-c) := by
    set d : Fin 0 → Bool := default
    set a : ZMod (b ^ Lx) := ((⌊(σ d : ℝ) * φ⌋ : ℤ) : ZMod (b ^ Lx)) +
      (κ (fun _ => false) d : ZMod (b ^ Lx))
    have hlab : labProd b γ Lx σ ε φ (κ (fun _ => false)) = fun y => conjPow (ε d) (f (y + a)) := by
      funext y
      unfold labProd
      rw [Fintype.prod_subsingleton _ d]
      simp only [hf, a, add_assoc]
    rw [hlab, gcube_conjPow_re (k := ε d) (f := fun y => f (y + a)), gcube_translate]
    have hc' : H4.gcube (K' + 1) (b ^ Lx) f = H4.cubeAvg (b ^ Lx) (K' + 1) f := rfl
    have hbnd : C * (b : ℝ) ^ (-(c * Lx)) = C * ((b : ℝ) ^ Lx) ^ (-c) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 2
      ring
    rw [hc', ← hbnd]
    exact (Complex.re_le_norm _).trans (H (K' + 1) (by omega) (by omega) Lx)
  have hpow := (cfgCube_pow_le b hb γ Lx K' σ ε φ κ).trans hg
  set t := cfgCube b hb γ Lx K' σ ε φ κ with ht
  have ht0 : 0 ≤ t := cfgCube_nonneg b hb γ Lx K' σ ε φ κ
  have ht1 : t ≤ 1 := cfgCube_le_one b hb γ Lx K' σ ε φ κ
  have hP : t ^ p ≤ C * ((b : ℝ) ^ Lx) ^ (-c) :=
    (pow_le_pow_of_le_one ht0 ht1 (Nat.pow_le_pow_right (by norm_num) (by omega))).trans hpow
  have hpn : (p : ℕ) ≠ 0 := by positivity
  have e1 : t = (t ^ p) ^ ((p : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ht0 hpn).symm
  rw [e1]
  have hp1 : (p : ℝ)⁻¹ ≤ 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_two_pow
    exact inv_le_one_of_one_le₀ this
  calc (t ^ p) ^ ((p : ℝ)⁻¹) ≤ (C * ((b : ℝ) ^ Lx) ^ (-c)) ^ ((p : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg ht0 _) hP (by positivity)
    _ = C ^ ((p : ℝ)⁻¹) * ((b : ℝ) ^ Lx) ^ (-(c / p)) := by
        rw [Real.mul_rpow hC (Real.rpow_nonneg hXb.le _), ← Real.rpow_mul hXb.le]
        congr 2
        ring
    _ ≤ (C + 1) * ((b : ℝ) ^ Lx) ^ (-(c / p)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hXb.le _)
        calc C ^ ((p : ℝ)⁻¹) ≤ (C + 1) ^ ((p : ℝ)⁻¹) :=
              Real.rpow_le_rpow hC (by linarith) (by positivity)
          _ ≤ (C + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hp1
          _ = C + 1 := Real.rpow_one _

/-- **PROVED**: the per-sample terminal functional for one label is power-small, pointwise. -/
theorem termCfg_q0_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) (Kmax : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (Lx : ℕ) (σ : (Fin 0 → Bool) → ℤ)
      (ε : (Fin 0 → Bool) → ℕ) (φ : ℝ),
      termCfg b hb γ Lx Kmax σ ε φ ≤ C * ((b : ℝ) ^ Lx) ^ (-c) := by
  obtain ⟨c, hc, C, hC, H⟩ := cfgCube_q0_le b hb γ hγ Kmax
  set N0 : ℝ := ∑ K' ∈ Finset.range (Kmax + 1),
    (Fintype.card ((Fin K' → Bool) → (Fin 0 → Bool) → Fin (K' + 2)) : ℝ) with hN0
  have hN00 : 0 ≤ N0 := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨c, hc, N0 * C, mul_nonneg hN00 hC, ?_⟩
  intro Lx σ ε φ
  unfold termCfg
  calc ∑ K' ∈ Finset.range (Kmax + 1), ∑ κ : (Fin K' → Bool) → (Fin 0 → Bool) → Fin (K' + 2),
        cfgCube b hb γ Lx K' σ ε φ (fun ω ι => (κ ω ι : ℕ))
      ≤ ∑ K' ∈ Finset.range (Kmax + 1), ∑ _κ : (Fin K' → Bool) → (Fin 0 → Bool) → Fin (K' + 2),
          C * ((b : ℝ) ^ Lx) ^ (-c) :=
        Finset.sum_le_sum fun K' hK' => Finset.sum_le_sum fun κ _ =>
          H K' (by have := Finset.mem_range.1 hK'; omega) Lx σ ε φ _
    _ = N0 * C * ((b : ℝ) ^ Lx) ^ (-c) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← Finset.sum_mul, hN0]
        ring

/-- **`TermAvgQ` for one label PROVED** (`q = 0`, generic `γ`). -/
theorem termAvgQ_zero (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : TermAvgQ b hb γ 0 := by
  intro hγ
  refine regimeQU_mono (massQUd_holds b hb 2 rfl) ?_
  rintro pr ⟨cm, hcm, hms⟩ ℓ _ Nmax Kmax
  obtain ⟨c, hc, C, hC, H⟩ := termCfg_q0_le b hb γ hγ Kmax
  refine ⟨c, hc, 1, one_pos, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  refine ⟨(1 + Cm) * C, by positivity, max νm 1, fun ν hν m ρ _ ε N _ ms hs => ?_⟩
  have hνm : νm ≤ ν := le_trans (le_max_left _ _) hν
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hX1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ hb1.le
  have hLc : ((ct.L ℓ : ℕ) : ℝ) = (b : ℝ) ^ ct.lexp ℓ := by
    show ((b ^ ct.lexp ℓ : ℕ) : ℝ) = _
    push_cast; rfl
  have hpt : ∀ φ : ℝ, termCfg b hb γ (ct.lexp ℓ) Kmax (fun ι => ρ ι - ρ (lab0 0)) ε φ
      ≤ C * ((ct.L ℓ : ℕ) : ℝ) ^ (-c) := fun φ => by rw [hLc]; exact H _ _ _ φ
  have hmass : MCQ.lawMassQ ct m ρ ms ≤ 1 + Cm := by
    refine (MCQ.lawMassQ_le ct m ρ ms hs).trans ?_
    have hm1 := (Hm ν hνm).1
    have hXc : ((b : ℝ) ^ ν) ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M - 1)
    have : Cm * ((b : ℝ) ^ ν) ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M - 1|
        ≤ Cm * ((b : ℝ) ^ ν) ^ (-cm) := hm1
    linarith
  have hL0 : (0 : ℝ) ≤ C * ((ct.L ℓ : ℕ) : ℝ) ^ (-c) := by positivity
  calc ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox,
        ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, MCQ.lawWQ ct m ρ ms x M u t t' *
          termCfg b hb γ (ct.lexp ℓ) Kmax (fun ι => ρ ι - ρ (lab0 0)) ε
            (MCQ.phiQ ct m ρ ms ℓ x M u t t')
      ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox,
        ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, MCQ.lawWQ ct m ρ ms x M u t t' *
          (C * ((ct.L ℓ : ℕ) : ℝ) ^ (-c)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ =>
            mul_le_mul_of_nonneg_left (hpt _) (MCQ.lawWQ_nonneg ct m ρ ms _ _ _ _ _)
    _ = MCQ.lawMassQ ct m ρ ms * (C * ((ct.L ℓ : ℕ) : ℝ) ^ (-c)) := by
        unfold MCQ.lawMassQ
        simp only [Finset.sum_mul]
    _ ≤ (1 + Cm) * (C * ((ct.L ℓ : ℕ) : ℝ) ^ (-c)) := mul_le_mul_of_nonneg_right hmass hL0
    _ = (1 + Cm) * C * ((ct.L ℓ : ℕ) : ℝ) ^ (-c) := by ring

/-- **App. G, d = 2 single sums, one label (`q = 0`) — PROVED** (generic `γ`, no open input). -/
theorem mcSingle_deg2_q0 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCSingle b P γ 0 u₀ c₁ η₁ :=
  mcSingle_deg2_of_termAvg b hb γ hγ 0 (termAvgQ_zero b hb γ)

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.cfgCube_q0_le
#print axioms H4P.HL.UR.DC.IntMCQD2.termCfg_q0_le
#print axioms H4P.HL.UR.DC.IntMCQD2.termAvgQ_zero
#print axioms H4P.HL.UR.DC.IntMCQD2.mcSingle_deg2_q0
