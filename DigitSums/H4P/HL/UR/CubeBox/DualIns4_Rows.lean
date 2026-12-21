import DigitSums.H4P.HL.UR.CubeBox.DualIns4_SampW
import DigitSums.H4P.HL.UR.CubeBox.DualIns4_Term
import DigitSums.H4P.HL.UR.CubeBox.DualIns3_Rows

/-!
# DualIns4: `Deg2DualPairGe3` reduced to the weighted `q = 0` model (N6 after Sampling)

With the Sampling stage carried for any `1`-bounded weight (`samplingMCPQW_holds`, `q = 0`), the
pair clause of `lem:dual-insert` for quadratic `P` and `r ≥ 3` follows from ONE statement about
the weighted model: the `q = 0` pair model `modelPPQW` with the dual pair weight
`W k₁ k₂ n = D₁(k₁ n) conj D₂(k₂ n)` (`dualW`) is power-small, saving before `P`, uniformly in
`M`, `g₁`, `g₂` (`ModelDualQ0`).  That node is the paper's High stage (with the factor carried,
§6 Cauchy steps; the carried factor stays a dual product: `DualIns4_Term.dualProdI_mul_conj_shift`,
`cube_dualProdI`) followed by the terminal `r`-step `y`-elimination (PROVED:
`DualIns4_Term.term_dual_elim`) and the terminal block deletion of the `(N + r)`-cube.

Here (no `sorry`):
* `dualW`, `norm_dualW_le`, `dualW_natCast` (the pair weight in the `DualPair` form);
* `ModelDualQ0` (OPEN), `ModelDualQ0All` (OPEN, the `r ≥ 3` family);
* **`dualCoreQ0_of_model`**: `ModelDualQ0 → ` the dual-weighted all-pair bound at radix scales
  (`MCPairCoreU`-shape, `q = 0`, saving before `P`), via `samplingMCPQW_holds`;
* **`dualPair_of_model`**: `ModelDualQ0 b γ D₀ r u → ` `DualPair b P γ r u c D₀` for every quadratic
  `P` (`c` before `P`);
* **`deg2DualPairGe3_of_model`**: `ModelDualQ0All → Deg2DualPairGe3`;
* the rows `ur_uniform_holds_of_model`, `prime_tuples_holds_of_model`, `dual_insert_holds_of_model`.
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

/-- the dual pair weight `D₁(k₁ n) conj D₂(k₂ n)` at a position `n`. -/
def dualW (r M : ℕ) [NeZero M] (g₁ g₂ : ZMod M → ℂ) (k1 k2 : ℕ) (n : ℤ) : ℂ :=
  dualFn r M g₁ ((k1 : ZMod M) * (n : ZMod M)) *
    starRingEnd ℂ (dualFn r M g₂ ((k2 : ZMod M) * (n : ZMod M)))

theorem norm_dualW_le (r M : ℕ) [NeZero M] (g₁ g₂ : ZMod M → ℂ) (hg₁ : ∀ x, ‖g₁ x‖ ≤ 1)
    (hg₂ : ∀ x, ‖g₂ x‖ ≤ 1) (k1 k2 : ℕ) (n : ℤ) : ‖dualW r M g₁ g₂ k1 k2 n‖ ≤ 1 := by
  unfold dualW
  rw [norm_mul, Complex.norm_conj]
  calc _ ≤ 1 * 1 := mul_le_mul (norm_dualFn_le_one r M g₁ hg₁ _)
        (norm_dualFn_le_one r M g₂ hg₂ _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem dualW_natCast (r M : ℕ) [NeZero M] (g₁ g₂ : ZMod M → ℂ) (k1 k2 x : ℕ) :
    dualW r M g₁ g₂ k1 k2 (x : ℤ) = dualFn r M g₁ ((k1 * x : ℕ) : ZMod M) *
      starRingEnd ℂ (dualFn r M g₂ ((k2 * x : ℕ) : ZMod M)) := by
  unfold dualW
  push_cast
  rfl

/-- **OPEN (N6 after Sampling)**: the `q = 0` pair model with the dual pair weight carried is
power-small, saving `c` before `P`, uniformly in `M ≥ 1` and `1`-bounded `g₁, g₂`. -/
def ModelDualQ0 (b : ℕ) (γ : ℝ) (D r : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∃ c : ℝ, 0 < c ∧ ForPPU b 2 u pp (fun P pcs =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
      ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
      ∀ (M : ℕ) [NeZero M] (g₁ g₂ : ZMod M → ℂ), (∀ x, ‖g₁ x‖ ≤ 1) → (∀ x, ‖g₂ x‖ ≤ 1) →
        modelPPQW (pcs ν K) (fun _ : Fin 0 → Bool => (0 : ℤ)) γ (fun _ => 0) Rf
          (dualW r M g₁ g₂) a a' ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- **OPEN**: `ModelDualQ0` for every admissible `(b, γ, D, r ≥ 3, u > 0)`. -/
def ModelDualQ0All : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ D r : ℕ, 3 ≤ r →
    ∀ u : ℝ, 0 < u → ModelDualQ0 b γ D r u

set_option maxHeartbeats 4000000 in
/-- **PROVED**: the dual-weighted all-pair bound at radix scales (`q = 0`) from `ModelDualQ0`. -/
theorem dualCoreQ0_of_model (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (u : ℝ) (hu : 0 < u) (D r : ℕ)
    (hM : ModelDualQ0 b γ D r u) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, H4.IntP.Kok b u ν K →
      ∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
      ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
      ∀ (M : ℕ) [NeZero M] (g₁ g₂ : ZMod M → ℂ), (∀ x, ‖g₁ x‖ ≤ 1) → (∀ x, ‖g₂ x‖ ≤ 1) →
        ∑ k1 ∈ Ico K (2 * K), ∑ k2 ∈ Ico K (2 * K),
          ‖∑ x ∈ Ico (a k1 k2) (a' k1 k2), famP2W b P γ k1 k2 (fun _ : Fin 0 → Bool => (0 : ℤ))
            (fun _ => 0) (Rf k1 k2) (dualW r M g₁ g₂ k1 k2) x‖
          ≤ C * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - c) := by
  have hS := samplingMCPQW_holds b hb γ D 0 u hu
  obtain ⟨m, E, hE⟩ := claim_haight_exists 2 (by norm_num)
  obtain ⟨a0, c0, hc0, l', hs⟩ := claimPQ_separation_exists_holds 2 rfl m E hE
  obtain ⟨pp, ⟨⟨c1, hc1, ηS, hηS, FS⟩, ⟨c2, hc2, FM⟩⟩, hm, hEE, ha0, hk⟩ :=
    pregimeQU_pick (pregimeQU_and hS hM) m E hE a0 c0 l' hs hc0
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  intro P hPd hlead
  obtain ⟨CP, hCP⟩ := claimP_CP_exists_holds b hb P
  have hE' : HaightOK P.natDegree (pwithCP pp CP).m (pwithCP pp CP).E := by
    show HaightOK P.natDegree pp.m pp.E
    rw [hm, hEE, hPd]; exact hE
  have ha' : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ (pwithCP pp CP).a0 s ∧
      (pwithCP pp CP).a0 s ≤ 2 * lam P.natDegree := by
    intro s h0 h2
    show lam P.natDegree ≤ pp.a0 s ∧ pp.a0 s ≤ 2 * lam P.natDegree
    rw [ha0, hPd]; exact ⟨(hs s h0 h2).1, (hs s h0 h2).2.1⟩
  obtain ⟨ν1, bands, hbands⟩ :=
    claimPQ_bands_exist_holds b hb P hPd u hu (pwithCP pp CP) hE' ha' hk
  obtain ⟨C1, hC1, ν01, hS'⟩ := FS P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν02, hM'⟩ := FM P hPd hlead CP hCP ν1 bands hbands
  refine ⟨4 * b * C2 + C1, max ν01 ν02, ?_⟩
  intro ν hν K hK a a' haa Rf hRf M _ g₁ g₂ hg₁ hg₂
  have hν1 : ν01 ≤ ν := le_trans (le_max_left _ _) hν
  have hν2 : ν02 ≤ ν := le_trans (le_max_right _ _) hν
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ hb1
  have hX0 : (0 : ℝ) < (b : ℝ) ^ ν := by linarith
  have hinj : Function.Injective (fun _ : Fin 0 → Bool => (0 : ℤ)) :=
    fun ω ω' _ => Subsingleton.elim ω ω'
  have hρ : FamOKP b ν ηS (fun _ : Fin 0 → Bool => (0 : ℤ)) :=
    ⟨hinj, fun ω => by simp; positivity⟩
  have h1 := hS' ν hν1 K hK a a' haa Rf hRf (fun _ => 0) hρ (fun _ => 0) (dualW r M g₁ g₂)
    (fun k1 k2 n => norm_dualW_le r M g₁ g₂ hg₁ hg₂ k1 k2 n)
  have h2 := hM' ν hν2 K hK a a' haa Rf hRf M g₁ g₂ hg₁ hg₂
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  set Mo := modelPPQW
    ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ (fun _ : Fin 0 → Bool => (0 : ℤ)) γ
    (fun _ => 0) Rf (dualW r M g₁ g₂) a a' with hMo
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  have e1 : X * X ^ (-c2) ≤ X ^ (1 - min c1 c2) := by
    rw [show X * X ^ (-c2) = X ^ (1 - c2) by
      rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right c1 c2; linarith)
  have e2 : X ^ (1 - c1) ≤ X ^ (1 - min c1 c2) :=
    Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_left c1 c2; linarith)
  have hb0 : (0 : ℝ) ≤ 4 * b := by positivity
  have h3 : 4 * b * X * Mo ≤ 4 * b * C2 * X ^ (1 - min c1 c2) := by
    calc 4 * b * X * Mo ≤ 4 * b * X * (C2 * X ^ (-c2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * b * C2 * (X * X ^ (-c2)) := by ring
      _ ≤ 4 * b * C2 * X ^ (1 - min c1 c2) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
  have h4 : C1 * X ^ (1 - c1) ≤ C1 * X ^ (1 - min c1 c2) := mul_le_mul_of_nonneg_left e2 hC1
  calc _ ≤ (K : ℝ) ^ 2 * (4 * b * X * Mo + C1 * X ^ (1 - c1)) := h1
    _ ≤ (K : ℝ) ^ 2 * (4 * b * C2 * X ^ (1 - min c1 c2) + C1 * X ^ (1 - min c1 c2)) :=
        mul_le_mul_of_nonneg_left (add_le_add h3 h4) hK2
    _ = (4 * b * C2 + C1) * (K : ℝ) ^ 2 * X ^ (1 - min c1 c2) := by ring

/-- at `q = 0` the weighted family summand is the twisted pair phase times the weight. -/
theorem famP2W_q0 (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k1 k2 : ℕ) (R : ℝ[X]) (W : ℤ → ℂ) (x : ℕ) :
    famP2W b P γ k1 k2 (fun _ : Fin 0 → Bool => (0 : ℤ)) (fun _ => 0) R W x
      = CubeBox.psi2 b P γ k1 k2 R x * W (x : ℤ) := by
  unfold famP2W
  rw [DualIns3.famP2_q0]

set_option maxHeartbeats 4000000 in
/-- **PROVED**: `DualPair` for quadratic `P` (saving before `P`) from `ModelDualQ0`. -/
theorem dualPair_of_model (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D₀ r : ℕ) (u : ℝ) (hu : 0 < u)
    (hM : ModelDualQ0 b γ D₀ r u) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      DualPair b P γ r u c D₀ := by
  obtain ⟨c, hc, H⟩ := dualCoreQ0_of_model b hb γ u hu D₀ r hM
  refine ⟨min c 1, lt_min hc one_pos, fun P hPd hlead => ?_⟩
  obtain ⟨C, ν0, HC⟩ := H P hPd hlead
  obtain ⟨N, hN⟩ := CubeBoxBridge.eventually_eval_nonneg P (by omega) hlead
  have hb1 : 1 < b := by omega
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1.le
  refine ⟨max C 0, max (b ^ (max ν0 1)) (max N 1), ?_⟩
  intro X hX K hKl hKu a a' haa R hR M _ g₁ g₂ hg₁ hg₂
  have hXb : b ^ (max ν0 1) ≤ X := le_of_max_le_left hX
  have hXN : N ≤ X := le_trans (le_max_left _ _) (le_of_max_le_right hX)
  have hX0 : X ≠ 0 := by have := Nat.one_le_pow (max ν0 1) b (by omega); omega
  have hlo : b ^ Nat.log b X ≤ X := Nat.pow_log_le_self b hX0
  have hhi : X < b ^ (Nat.log b X + 1) := Nat.lt_pow_succ_log_self hb1 X
  have hν : max ν0 1 ≤ Nat.log b X := Nat.le_log_of_pow_le hb1 hXb
  set ν := Nat.log b X with hνdef
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hXr : ((b : ℝ) ^ ν) ≤ (X : ℝ) := by exact_mod_cast hlo
  have hXb1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ hbR
  have hX1 : 1 ≤ X := by omega
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ u := Real.one_le_rpow (by exact_mod_cast hX1) hu.le
    exact_mod_cast h1.trans hKl
  have hK : H4.IntP.Kok b u ν K :=
    ⟨le_trans (Real.rpow_le_rpow (by positivity) hXr hu.le) hKl, by omega⟩
  have hwin : ∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1) := by
    intro k1 k2
    have h1 := haa k1 k2
    constructor <;> omega
  have hmain := HC ν hν0 K hK a a' hwin R hR M g₁ g₂ hg₁ hg₂
  simp only [famP2W_q0, dualW_natCast] at hmain
  have hpos : ∀ k x : ℕ, 1 ≤ k → X ≤ x → 0 ≤ P.eval ((k * x : ℕ) : ℤ) := by
    intro k x hk hx
    apply hN
    calc N ≤ X := hXN
      _ ≤ x := hx
      _ = 1 * x := (one_mul x).symm
      _ ≤ k * x := Nat.mul_le_mul_right x hk
  have hbr : ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
      ∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂), H4P.HL.UR.DC.psi2 b P γ k₁ k₂ (R k₁ k₂) x *
        (dualFn r M g₁ ((k₁ * x : ℕ) : ZMod M) *
          starRingEnd ℂ (dualFn r M g₂ ((k₂ * x : ℕ) : ZMod M)))
      = ∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂), CubeBox.psi2 b P γ k₁ k₂ (R k₁ k₂) x *
        (dualFn r M g₁ ((k₁ * x : ℕ) : ZMod M) *
          starRingEnd ℂ (dualFn r M g₂ ((k₂ * x : ℕ) : ZMod M))) := by
    intro k₁ hk₁ k₂ hk₂
    refine Finset.sum_congr rfl fun x hx => ?_
    have hk₁' : 1 ≤ k₁ := le_trans hK1 (Finset.mem_Ico.mp hk₁).1
    have hk₂' : 1 ≤ k₂ := le_trans hK1 (Finset.mem_Ico.mp hk₂).1
    have hxX : X ≤ x := (haa k₁ k₂).1.trans (Finset.mem_Ico.mp hx).1
    rw [CubeBoxBridge.psi2_eq b P γ k₁ k₂ (R k₁ k₂) x (hpos k₁ x hk₁' hxX) (hpos k₂ x hk₂' hxX)]
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  calc ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂), H4P.HL.UR.DC.psi2 b P γ k₁ k₂ (R k₁ k₂) x *
          (dualFn r M g₁ ((k₁ * x : ℕ) : ZMod M) *
            starRingEnd ℂ (dualFn r M g₂ ((k₂ * x : ℕ) : ZMod M)))‖
      = ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂), CubeBox.psi2 b P γ k₁ k₂ (R k₁ k₂) x *
          (dualFn r M g₁ ((k₁ * x : ℕ) : ZMod M) *
            starRingEnd ℂ (dualFn r M g₂ ((k₂ * x : ℕ) : ZMod M)))‖ :=
        Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => by
          rw [hbr k₁ hk₁ k₂ hk₂]
    _ ≤ C * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - c) := hmain
    _ ≤ max C 0 * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - c) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hK2)
          (by positivity)
    _ ≤ max C 0 * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - min c 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hXb1
          (by have := min_le_left c 1; linarith)) (by positivity)
    _ ≤ max C 0 * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - min c 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hXr
          (by have := min_le_right c 1; linarith)) (by positivity)

/-- **PROVED**: `Deg2DualPairGe3` (the open node of rows 1.3, 1.4, 4.1) from `ModelDualQ0All`. -/
theorem deg2DualPairGe3_of_model (h : ModelDualQ0All) : DualIns3.Deg2DualPairGe3 := by
  intro b hb γ hγ D₀ r hr
  have hT := fun u (hu : 0 < u) => dualPair_of_model b hb γ D₀ r u hu (h b hb γ hγ D₀ r hr u hu)
  let c : ℝ → ℝ := fun u => if hu : 0 < u then (hT u hu).choose else 1
  refine ⟨c, fun u hu => ?_, fun P hPd hPl u hu => ?_⟩
  · simp only [c, hu, dite_true]; exact (hT u hu).choose_spec.1
  · have hcu : c u = (hT u hu).choose := by simp only [c, hu, dite_true]
    rw [hcu]
    exact (hT u hu).choose_spec.2 P hPd hPl

/-- **Row 1.3 / 1.4: `thm:ur-uniform`** (frozen spec) from `ModelDualQ0All`. -/
theorem ur_uniform_holds_of_model (h : ModelDualQ0All) : type_of% @H4P.SpecHL.ur_uniform :=
  DualIns3.ur_uniform_holds_or_reduced3 (deg2DualPairGe3_of_model h)

/-- **Row 4.1: `cor:prime-tuples`** (frozen spec) from `ModelDualQ0All` and [KKL26]. -/
theorem prime_tuples_holds_of_model (h : ModelDualQ0All) (hKKL : H4P.HL.UR.KKL26_PolyPET) :
    type_of% @H4P.SpecHL.prime_tuples :=
  DualIns3.prime_tuples_holds_or_reduced3 (deg2DualPairGe3_of_model h) hKKL

/-- **`lem:dual-insert`** (`DualBoxInput`) from `ModelDualQ0All`. -/
theorem dual_insert_holds_of_model (h : ModelDualQ0All) : DualBoxInput :=
  DualIns3.dual_insert_holds_or_reduced3 (deg2DualPairGe3_of_model h)

end

end H4P.HL.UR.DC.DualIns4

#print axioms H4P.HL.UR.DC.DualIns4.norm_dualW_le
#print axioms H4P.HL.UR.DC.DualIns4.dualCoreQ0_of_model
#print axioms H4P.HL.UR.DC.DualIns4.dualPair_of_model
#print axioms H4P.HL.UR.DC.DualIns4.deg2DualPairGe3_of_model
#print axioms H4P.HL.UR.DC.DualIns4.ur_uniform_holds_of_model
#print axioms H4P.HL.UR.DC.DualIns4.prime_tuples_holds_of_model
#print axioms H4P.HL.UR.DC.DualIns4.dual_insert_holds_of_model
