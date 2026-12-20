import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Marg
import DigitSums.H4P.HL.UR.CubeBox.IntMCEq4
import DigitSums.H4P.HL.UR.CubeBox.IntMCEq4Core
import DigitSums.H4.IntPC_eq4

/-!
# App. G, pairs (`d ≥ 3`): the `S⁺` pair (4), analytic core (Duet seat, 20 Dec)

Port of the Fourier part of `H4/IntPC_eq4.lean` (`claimP_eq4_W_split`, `_Z_sq`, `_Z_bounds`,
`_zm_e`, `_core`, `_mass_le`) to the `S⁺` pair weight `PMC.WPP` (index set `PMC.activePP`, phases
`PMC.phiPP`, widths `MC.sigP`, zero modes `PMC.zeroModePP` grouped per `(r, j')`).
The generic tent algebra (`claimP_eq4_trunc`, `_Ztrunc`, `_eps_le`, `second_moment_modes`) is
reused as is; only the index set changes.

* `PPE.ModeBd pc ρ N β`: the per-mode hypothesis on the box `(k₁, k₂, x, M, M')`;
* PROVED `PPE.coreP`: the `S⁺` pair second moment `≤ 2 mass⁴ β + 32 mass² ε²`;
* PROVED `PPE.ZPP_bounds`: `ZPP 4 ≤ ZPP 1`, `1 ≤ ZPP 1`; `PPE.massPP_le`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace PPE

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

/-- tent widths of the `S⁺` pair weight. -/
def sg (w : ℝ) : PMC.activePP pc → ℝ := fun τ => w * MC.sigP pc.base τ.1

/-- slot values of label `k` (corner `lab0`). -/
def ph (k : ℕ) (x : ℤ) (M : ℕ) : PMC.activePP pc → ℝ := fun τ => PMC.phiPP pc ρ k τ.1 x M

/-- the one-label `Z`. -/
def Z1 (w : ℝ) : ℝ := claimP_eq4_Zf (sg pc w) (PMC.zeroModePP pc)

theorem sg_pos (hb : 2 ≤ pc.b) (w : ℝ) (hw : 0 < w) (τ : PMC.activePP pc) : 0 < sg pc w τ :=
  mul_pos hw (MC.sigP_pos pc.base hb τ.1)

theorem W_split (w : ℝ) (x : ℤ) (M k1 k2 : ℕ) :
    PMC.WPP pc ρ w x M k1 k2 = (∏ τ : PMC.activePP pc, ptent (sg pc w τ) (ph pc ρ k1 x M τ)) *
      ∏ τ : PMC.activePP pc, ptent (sg pc w τ) (ph pc ρ k2 x M τ) := by
  unfold PMC.WPP
  rw [← Finset.prod_coe_sort (PMC.activePP pc), Finset.prod_mul_distrib]
  rfl

theorem Z_sq (hb : 2 ≤ pc.b) (w : ℝ) (hw : 0 < w) : PMC.ZPP pc w = Z1 pc w ^ 2 := by
  set f : (PMC.activePP pc → ℤ) → ℝ := fun n =>
    if PMC.zeroModePP pc n then claimP_eq4_c (sg pc w) n else 0 with hf
  have hs : Summable f := claimP_eq4_Zsummable _ (sg_pos pc hb w hw) _
  have hf0 : ∀ n, 0 ≤ f n := fun n => by
    simp only [hf]; split_ifs
    · exact claimP_eq4_c_nonneg _ _
    · exact le_rfl
  have hsn : Summable (fun n => ‖f n‖) := by
    refine hs.congr fun n => ?_
    rw [Real.norm_of_nonneg (hf0 n)]
  have hmul := tsum_mul_tsum_of_summable_norm hsn hsn
  rw [sq]
  unfold Z1 claimP_eq4_Zf
  change PMC.ZPP pc w = (∑' n, f n) * ∑' n, f n
  rw [hmul]
  unfold PMC.ZPP
  refine tsum_congr fun n => ?_
  simp only [hf, claimP_eq4_c, sg]
  by_cases h1 : PMC.zeroModePP pc n.1 <;> by_cases h2 : PMC.zeroModePP pc n.2 <;> simp [h1, h2]

theorem Z1_one_le (hb : 2 ≤ pc.b) : 1 ≤ Z1 pc 1 := by
  unfold Z1 claimP_eq4_Zf
  have hs := claimP_eq4_Zsummable _ (sg_pos pc hb 1 one_pos) (PMC.zeroModePP pc)
  have h0 : PMC.zeroModePP pc (fun _ => 0) := by
    intro r j
    simp
  have := hs.le_tsum (fun _ : PMC.activePP pc => (0 : ℤ)) (fun n _ => by
    split_ifs
    · exact claimP_eq4_c_nonneg _ _
    · exact le_rfl)
  refine le_trans (le_of_eq ?_) this
  rw [if_pos h0]
  simp [claimP_eq4_c, ptentCoeff]

theorem Z1_nonneg (w : ℝ) : 0 ≤ Z1 pc w := by
  unfold Z1 claimP_eq4_Zf
  refine tsum_nonneg fun n => ?_
  split_ifs
  · exact claimP_eq4_c_nonneg _ _
  · exact le_rfl

theorem Z1_four_le (hb : 2 ≤ pc.b) : Z1 pc 4 ≤ Z1 pc 1 := by
  unfold Z1 claimP_eq4_Zf
  refine Summable.tsum_le_tsum (fun n => ?_)
    (claimP_eq4_Zsummable _ (sg_pos pc hb 4 (by norm_num)) _)
    (claimP_eq4_Zsummable _ (sg_pos pc hb 1 one_pos) _)
  split_ifs
  · apply Finset.prod_le_prod₀
    · intro τ _; exact ptentCoeff_nonneg _ _
    · intro τ _
      simp only [sg, one_mul]
      exact claim_eq4_ptentCoeff_four _ _
  · exact le_rfl

/-- **PROVED**: `ZPP 4 ≤ ZPP 1` and `1 ≤ ZPP 1`. -/
theorem ZPP_bounds (hb : 2 ≤ pc.b) : PMC.ZPP pc 4 ≤ PMC.ZPP pc 1 ∧ 1 ≤ PMC.ZPP pc 1 := by
  rw [Z_sq pc hb 4 (by norm_num), Z_sq pc hb 1 one_pos]
  have h1 := Z1_one_le pc hb
  have h4 := Z1_four_le pc hb
  have h0 := Z1_nonneg pc 4
  constructor
  · exact pow_le_pow_left₀ h0 h4 2
  · nlinarith

theorem mem_activePP {τ : ℕ × ℕ × ℕ × ℤ} (h : τ ∈ PMC.activePP pc) :
    2 ≤ τ.1 ∧ τ.2.1 ≤ τ.2.2.1 ∧ τ.1 + τ.2.2.1 ≤ pc.base.d := by
  obtain ⟨hs, h1, h2⟩ := MC.mem_slotsP pc.base (Finset.mem_filter.mp h).1
  exact ⟨(pc.base.claim_eq4_mem_slots hs).1, h1, h2⟩


/-- a zero mode of one label has a constant phase. -/
theorem zm_e (n : PMC.activePP pc → ℤ) (hn : PMC.zeroModePP pc n) (k : ℕ) (x : ℤ) (M : ℕ) :
    Spec.e (∑ τ, (n τ : ℝ) * ph pc ρ k x M τ) = 1 := by
  have key : ∑ τ : PMC.activePP pc, (n τ : ℝ) * ph pc ρ k x M τ =
      ∑ rj ∈ range (pc.base.d + 1) ×ˢ range (pc.base.d + 1),
        (M : ℝ) ^ rj.1 *
          (((hasseDeriv (rj.1 + rj.2) (PMC.labC pc ρ k (lab0 q)).P).eval x : ℤ) : ℝ) *
          (∑ τ : PMC.activePP pc, if τ.1.1 = rj.1 ∧ τ.1.2.2.1 = rj.2 then
            (n τ : ℝ) * (pc.b : ℝ) ^ (-τ.1.2.2.2) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hmem : (τ.1.1, τ.1.2.2.1) ∈ range (pc.base.d + 1) ×ˢ range (pc.base.d + 1) := by
      have := mem_activePP pc τ.2
      simp only [Finset.mem_product, Finset.mem_range]; omega
    have : ∀ rj : ℕ × ℕ, ((M : ℝ) ^ rj.1 *
        (((hasseDeriv (rj.1 + rj.2) (PMC.labC pc ρ k (lab0 q)).P).eval x : ℤ) : ℝ) *
        if τ.1.1 = rj.1 ∧ τ.1.2.2.1 = rj.2 then (n τ : ℝ) * (pc.b : ℝ) ^ (-τ.1.2.2.2) else 0)
        = if (τ.1.1, τ.1.2.2.1) = rj then (n τ : ℝ) * ph pc ρ k x M τ else 0 := by
      intro rj
      by_cases hc : (τ.1.1, τ.1.2.2.1) = rj
      · subst hc
        simp only [and_self, if_true]
        simp only [ph, PMC.phiPP, Ctx.phi, PMC.labC]
        rw [zpow_neg, div_eq_mul_inv]
        ring
      · have hc' : ¬ (τ.1.1 = rj.1 ∧ τ.1.2.2.1 = rj.2) := fun h => hc (Prod.ext h.1 h.2)
        rw [if_neg hc', if_neg hc, mul_zero]
    simp_rw [this]
    rw [Finset.sum_ite_eq, if_pos hmem]
  rw [key, Finset.sum_eq_zero (fun rj _ => by rw [hn rj.1 rj.2, mul_zero]), CA.e_zero]

/-- pair modes in the box. -/
def SP (N : ℕ) : Finset ((PMC.activePP pc → ℤ) × (PMC.activePP pc → ℤ)) :=
  claimP_eq4_box N ×ˢ claimP_eq4_box N

/-- zero mode for both labels. -/
def zm2P (n : (PMC.activePP pc → ℤ) × (PMC.activePP pc → ℤ)) : Prop :=
  PMC.zeroModePP pc n.1 ∧ PMC.zeroModePP pc n.2

/-- the phase of a pair mode at `ξ = (k₁, k₂, x)`. -/
def PhiP (n : (PMC.activePP pc → ℤ) × (PMC.activePP pc → ℤ)) (ξ : ℕ × ℕ × ℕ) (M : ℕ) : ℝ :=
  ∑ τ, (n.1 τ : ℝ) * ph pc ρ ξ.1 ξ.2.2 M τ + ∑ τ, (n.2 τ : ℝ) * ph pc ρ ξ.2.1 ξ.2.2 M τ

/-- the per-mode power-saving hypothesis of the `S⁺` pair core estimate. -/
def ModeBdP (N : ℕ) (β : ℝ) : Prop :=
  ∀ n ∈ SP pc N, ¬ zm2P pc n → ∀ n' : (PMC.activePP pc → ℤ) × (PMC.activePP pc → ℤ),
    ‖(((claimP_eq4_Xi pc).card : ℂ))⁻¹ * ((pc.base.Mset.card : ℂ) ^ 2)⁻¹ *
      ∑ ξ ∈ claimP_eq4_Xi pc, ∑ m ∈ pc.base.Mset, ∑ m' ∈ pc.base.Mset,
        Spec.e (PhiP pc ρ n ξ m - PhiP pc ρ n' ξ m')‖ ≤ β

set_option maxHeartbeats 4000000 in
/-- **PROVED**: the second moment of the `S⁺` pair weight, from the per-mode bound
(the `claimP_eq4_core` proof with the index set `activePP`). -/
theorem coreP (hb : 2 ≤ pc.b) (w : ℝ) (hw : 0 < w)
    (hσ : ∀ τ, sg pc w τ ≤ 1 / 2) (N : ℕ) (β : ℝ) (hβ0 : 0 ≤ β)
    (hM : pc.base.Mset.Nonempty) (hX : 0 < pc.xN) (hK : 0 < pc.K)
    (hβ : ModeBdP pc ρ N β) :
    ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ *
        ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          (((pc.base.Mset.card : ℝ))⁻¹ * ∑ M ∈ pc.base.Mset, PMC.WPP pc ρ w x M k1 k2 - PMC.ZPP pc w) ^ 2
      ≤ 2 * claimP_eq4_mass (sg pc w) ^ 4 * β +
        32 * claimP_eq4_mass (sg pc w) ^ 2 *
          (claimP_eq4_mass (sg pc w) - claimP_eq4_tmass (sg pc w) N) ^ 2 := by
  set σ := sg pc w with hσdef
  have hσ0 : ∀ τ, 0 < σ τ := sg_pos pc hb w hw
  set mass := claimP_eq4_mass σ with hmass
  set tm := claimP_eq4_tmass σ N with htm
  set ε := mass - tm with hε
  have htm_le : tm ≤ mass := claimP_eq4_tmass_le σ hσ0 hσ N
  have htm0 : 0 ≤ tm := claimP_eq4_tmass_nonneg σ N
  have hε0 : 0 ≤ ε := by rw [hε]; linarith
  set box : Finset (PMC.activePP pc → ℤ) := claimP_eq4_box N with hbox
  set S := SP pc N with hS
  set S0 := S.filter (zm2P pc) with hS0
  set a : (PMC.activePP pc → ℤ) × (PMC.activePP pc → ℤ) → ℝ := fun n =>
    claimP_eq4_c σ n.1 * claimP_eq4_c σ n.2 with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => mul_nonneg (claimP_eq4_c_nonneg _ _) (claimP_eq4_c_nonneg _ _)
  set T : ℕ → ℤ → ℕ → ℂ := fun k x M => ∑ n ∈ box, (claimP_eq4_c σ n : ℂ) *
      Spec.e (∑ τ, (n τ : ℝ) * ph pc ρ k x M τ) with hT
  set S1 : ℝ := ∑ n ∈ box.filter (PMC.zeroModePP pc), claimP_eq4_c σ n with hS1
  have hS1_0 : 0 ≤ S1 := Finset.sum_nonneg fun n _ => claimP_eq4_c_nonneg _ _
  have hS1_le : S1 ≤ tm := by
    rw [htm, ← claimP_eq4_box_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => claimP_eq4_c_nonneg _ _)
  -- the mode sum factors
  have hfac : ∀ ξ : ℕ × ℕ × ℕ, ∀ m : ℕ, ∑ n ∈ S, (a n : ℂ) * Spec.e (PhiP pc ρ n ξ m)
      = T ξ.1 ξ.2.2 m * T ξ.2.1 ξ.2.2 m := by
    intro ξ m
    rw [hS, SP, Finset.sum_product, hT, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n1 _ => Finset.sum_congr rfl fun n2 _ => ?_
    simp only [ha, PhiP, CA.e_add]
    push_cast
    ring
  have hS0sum : ∑ n ∈ S0, a n = S1 * S1 := by
    have : S0 = box.filter (PMC.zeroModePP pc) ×ˢ box.filter (PMC.zeroModePP pc) := by
      ext n
      simp only [hS0, hS, SP, zm2P, Finset.mem_filter, Finset.mem_product]
      tauto
    rw [this, Finset.sum_product, hS1, Finset.sum_mul_sum]
  -- pointwise bounds
  have hTn : ∀ k x M, ‖T k x M‖ ≤ tm := fun k x M =>
    claimP_eq4_Tnorm σ (ph pc ρ k x M) hσ0 hσ N
  have hWT : ∀ k (x : ℤ) M, ‖(((∏ τ : PMC.activePP pc, ptent (σ τ) (ph pc ρ k x M τ) : ℝ)) : ℂ)
      - T k x M‖ ≤ ε := fun k x M => claimP_eq4_trunc σ _ hσ0 hσ N
  have hWpair : ∀ k1 k2 (x : ℤ) M, ‖((PMC.WPP pc ρ w x M k1 k2 : ℝ) : ℂ) - T k1 x M * T k2 x M‖
      ≤ 2 * mass * ε := by
    intro k1 k2 x M
    rw [W_split pc ρ, Complex.ofReal_mul]
    set A1 : ℂ := (((∏ τ : PMC.activePP pc, ptent (sg pc w τ) (ph pc ρ k1 x M τ) : ℝ)) : ℂ)
    set A2 : ℂ := (((∏ τ : PMC.activePP pc, ptent (sg pc w τ) (ph pc ρ k2 x M τ) : ℝ)) : ℂ)
    have e1 : A1 * A2 - T k1 x M * T k2 x M = (A1 - T k1 x M) * A2 + T k1 x M * (A2 - T k2 x M) := by
      ring
    have h1 : ‖A1 - T k1 x M‖ ≤ ε := hWT k1 x M
    have h2 : ‖A2 - T k2 x M‖ ≤ ε := hWT k2 x M
    have hA2 : ‖A2‖ ≤ mass := by
      have := norm_sub_norm_le A2 (T k2 x M)
      linarith [hTn k2 x M]
    rw [e1]
    calc ‖(A1 - T k1 x M) * A2 + T k1 x M * (A2 - T k2 x M)‖
        ≤ ‖A1 - T k1 x M‖ * ‖A2‖ + ‖T k1 x M‖ * ‖A2 - T k2 x M‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ ε * mass + mass * ε :=
          add_le_add (mul_le_mul h1 hA2 (norm_nonneg _) hε0)
            (mul_le_mul ((hTn k1 x M).trans htm_le) h2 (norm_nonneg _) (htm0.trans htm_le))
      _ = 2 * mass * ε := by ring
  have hZ : |PMC.ZPP pc w - S1 * S1| ≤ 2 * mass * ε := by
    rw [Z_sq pc hb w hw, sq]
    have hz := claimP_eq4_Ztrunc σ hσ0 hσ (PMC.zeroModePP pc) N
    set Z1 := Z1 pc w with hZ1
    change |Z1 - S1| ≤ ε at hz
    have hZ10 : 0 ≤ Z1 := Z1_nonneg pc w
    have hZ1m : Z1 ≤ mass := by
      have := (abs_le.mp hz).2
      change Z1 - S1 ≤ mass - tm at this
      linarith
    have e : Z1 * Z1 - S1 * S1 = (Z1 - S1) * (Z1 + S1) := by ring
    rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Z1 + S1)]
    calc |Z1 - S1| * (Z1 + S1) ≤ ε * (Z1 + S1) :=
          mul_le_mul_of_nonneg_right hz (by linarith)
      _ ≤ ε * (2 * mass) := mul_le_mul_of_nonneg_left (by linarith) hε0
      _ = 2 * mass * ε := by ring
  set V : ℕ × ℕ × ℕ → ℂ := fun ξ => (pc.base.Mset.card : ℂ)⁻¹ * ∑ m ∈ pc.base.Mset,
      ∑ n ∈ S, (a n : ℂ) * Spec.e (PhiP pc ρ n ξ m) - ((∑ n ∈ S0, a n : ℝ) : ℂ) with hV
  have hMpos : (0 : ℝ) < pc.base.Mset.card := by exact_mod_cast hM.card_pos
  have hpt : ∀ ξ : ℕ × ℕ × ℕ, ((pc.base.Mset.card : ℝ)⁻¹ *
      ∑ M ∈ pc.base.Mset, PMC.WPP pc ρ w ξ.2.2 M ξ.1 ξ.2.1 - PMC.ZPP pc w) ^ 2
      ≤ 2 * ‖V ξ‖ ^ 2 + 32 * mass ^ 2 * ε ^ 2 := by
    intro ξ
    set R := (pc.base.Mset.card : ℝ)⁻¹ * ∑ M ∈ pc.base.Mset, PMC.WPP pc ρ w ξ.2.2 M ξ.1 ξ.2.1 - PMC.ZPP pc w
      with hR
    have hdiff : (R : ℂ) - V ξ = (pc.base.Mset.card : ℂ)⁻¹ * ∑ m ∈ pc.base.Mset,
        (((PMC.WPP pc ρ w ξ.2.2 m ξ.1 ξ.2.1 : ℝ) : ℂ) - T ξ.1 ξ.2.2 m * T ξ.2.1 ξ.2.2 m)
        - ((PMC.ZPP pc w - S1 * S1 : ℝ) : ℂ) := by
      rw [hR, hV, hS0sum]
      simp_rw [hfac ξ]
      rw [Finset.sum_sub_distrib]
      push_cast
      ring
    have h1 : ‖(pc.base.Mset.card : ℂ)⁻¹ * ∑ m ∈ pc.base.Mset,
        (((PMC.WPP pc ρ w ξ.2.2 m ξ.1 ξ.2.1 : ℝ) : ℂ) - T ξ.1 ξ.2.2 m * T ξ.2.1 ξ.2.2 m)‖
        ≤ 2 * mass * ε := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have : ‖∑ m ∈ pc.base.Mset, (((PMC.WPP pc ρ w ξ.2.2 m ξ.1 ξ.2.1 : ℝ) : ℂ)
          - T ξ.1 ξ.2.2 m * T ξ.2.1 ξ.2.2 m)‖ ≤ pc.base.Mset.card * (2 * mass * ε) := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun m _ => hWpair ξ.1 ξ.2.1 (ξ.2.2 : ℤ) m).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      calc (pc.base.Mset.card : ℝ)⁻¹ * ‖_‖
          ≤ (pc.base.Mset.card : ℝ)⁻¹ * (pc.base.Mset.card * (2 * mass * ε)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 2 * mass * ε := by field_simp
    have h2 : ‖((PMC.ZPP pc w - S1 * S1 : ℝ) : ℂ)‖ ≤ 2 * mass * ε := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hZ
    have h3 : |R| ≤ ‖V ξ‖ + 2 * (2 * mass * ε) := by
      have : ‖(R : ℂ)‖ ≤ ‖V ξ‖ + ‖(R : ℂ) - V ξ‖ := by
        have := norm_add_le (V ξ) ((R : ℂ) - V ξ)
        rwa [add_sub_cancel] at this
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      rw [hdiff] at this
      linarith [norm_sub_le ((pc.base.Mset.card : ℂ)⁻¹ * ∑ m ∈ pc.base.Mset,
        (((PMC.WPP pc ρ w ξ.2.2 m ξ.1 ξ.2.1 : ℝ) : ℂ) - T ξ.1 ξ.2.2 m * T ξ.2.1 ξ.2.2 m))
        (((PMC.ZPP pc w - S1 * S1 : ℝ) : ℂ))]
    have hV0 := norm_nonneg (V ξ)
    have hme : 0 ≤ 2 * mass * ε := by
      have : 0 ≤ mass := le_trans htm0 htm_le
      positivity
    calc R ^ 2 = |R| ^ 2 := (sq_abs R).symm
      _ ≤ (‖V ξ‖ + 2 * (2 * mass * ε)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ ≤ 2 * ‖V ξ‖ ^ 2 + 32 * mass ^ 2 * ε ^ 2 := by
          nlinarith [sq_nonneg (‖V ξ‖ - 2 * (2 * mass * ε))]
  -- second moment over the modes
  have hXi : (claimP_eq4_Xi pc).Nonempty := by
    unfold claimP_eq4_Xi PCtx.kbox
    refine Finset.Nonempty.product ?_ (Finset.Nonempty.product ?_ ?_)
    · exact Finset.nonempty_Ico.mpr (by omega)
    · exact Finset.nonempty_Ico.mpr (by omega)
    · exact Finset.nonempty_range_iff.mpr (by omega)
  have SM := second_moment_modes S S0 (Finset.filter_subset _ _) (claimP_eq4_Xi pc) pc.base.Mset
    hXi hM a (fun n _ => ha0 n) (fun n ξ m => PhiP pc ρ n ξ m)
    (fun n hn ξ m => by
      have h := (Finset.mem_filter.mp hn).2
      simp only [PhiP]
      rw [CA.e_add, zm_e pc ρ _ h.1, zm_e pc ρ _ h.2, mul_one]) β
    (fun n hn n' _ => by
      have hn1 : n ∈ S := (claimP_eq4_mem_sdiffC.mp hn).1
      have hn2 : ¬ zm2P pc n := fun h =>
        (claimP_eq4_mem_sdiffC.mp hn).2 (Finset.mem_filter.mpr ⟨hn1, h⟩)
      exact hβ n hn1 hn2 n')
  have hcardXi : ((claimP_eq4_Xi pc).card : ℝ) = (pc.xN : ℝ) * (pc.K : ℝ) ^ 2 := by
    unfold claimP_eq4_Xi
    rw [Finset.card_product, Finset.card_product, claimP_eq4_kbox_card, Finset.card_range]
    push_cast; ring
  have hsumSa : ∀ U ⊆ S, ∑ n ∈ U, a n ≤ mass ^ 2 := by
    intro U hU
    have h1 : ∑ n ∈ U, a n ≤ ∑ n ∈ S, a n :=
      Finset.sum_le_sum_of_subset_of_nonneg hU (fun n _ _ => ha0 n)
    have h2 : ∑ n ∈ S, a n = tm * tm := by
      rw [hS, SP, Finset.sum_product, htm, ← claimP_eq4_box_sum, Finset.sum_mul_sum]
    have h3 : tm * tm ≤ mass ^ 2 := by rw [sq]; exact mul_le_mul htm_le htm_le htm0 (htm0.trans htm_le)
    linarith
  have SM2 : ((claimP_eq4_Xi pc).card : ℝ)⁻¹ * ∑ ξ ∈ claimP_eq4_Xi pc, ‖V ξ‖ ^ 2
      ≤ mass ^ 4 * β := by
    refine SM.trans (le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => ha0 n) (hsumSa _ ?_) 2) hβ0)
      (le_of_eq (by ring)))
    exact claimP_eq4_sdiff_subC _ _
  have hreorg : ∀ G : ℕ → ℕ → ℕ → ℝ, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      G k1 k2 x = ∑ ξ ∈ claimP_eq4_Xi pc, G ξ.1 ξ.2.1 ξ.2.2 := by
    intro G
    unfold claimP_eq4_Xi
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.sum_product]
  have hL : ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ *
        ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          (((pc.base.Mset.card : ℝ))⁻¹ * ∑ M ∈ pc.base.Mset, PMC.WPP pc ρ w x M k1 k2 - PMC.ZPP pc w) ^ 2
      = ((claimP_eq4_Xi pc).card : ℝ)⁻¹ * ∑ ξ ∈ claimP_eq4_Xi pc,
        (((pc.base.Mset.card : ℝ))⁻¹ * ∑ M ∈ pc.base.Mset, PMC.WPP pc ρ w ξ.2.2 M ξ.1 ξ.2.1 - PMC.ZPP pc w) ^ 2 := by
    rw [← hcardXi]
    congr 1
    exact hreorg _
  rw [hL]
  have hXpos : (0 : ℝ) < ((claimP_eq4_Xi pc).card : ℝ) := by exact_mod_cast hXi.card_pos
  calc ((claimP_eq4_Xi pc).card : ℝ)⁻¹ * ∑ ξ ∈ claimP_eq4_Xi pc,
        (((pc.base.Mset.card : ℝ))⁻¹ * ∑ M ∈ pc.base.Mset, PMC.WPP pc ρ w ξ.2.2 M ξ.1 ξ.2.1 - PMC.ZPP pc w) ^ 2
      ≤ ((claimP_eq4_Xi pc).card : ℝ)⁻¹ * ∑ ξ ∈ claimP_eq4_Xi pc,
          (2 * ‖V ξ‖ ^ 2 + 32 * mass ^ 2 * ε ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => hpt ξ) (by positivity)
    _ = 2 * (((claimP_eq4_Xi pc).card : ℝ)⁻¹ * ∑ ξ ∈ claimP_eq4_Xi pc, ‖V ξ‖ ^ 2)
          + 32 * mass ^ 2 * ε ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        field_simp
    _ ≤ 2 * mass ^ 4 * β + 32 * mass ^ 2 * ε ^ 2 := by linarith [SM2]



/-! ## Polynomial form of a pair phase on the box `(k₁, k₂, x, M, M')` -/

/-- **PROVED**: the Fourier mass of the `S⁺` pair widths. -/
theorem mass_le (hb : 2 ≤ pc.b) (w : ℝ) (hw : 1 ≤ w) :
    claimP_eq4_mass (sg pc w)
      ≤ pc.base.Xr ^ (∑ τ ∈ PMC.activePP pc, 10 * ((τ.1 : ℝ) + τ.2.2.1) * pc.base.Δ) := by
  have hX0 : 0 < pc.base.Xr := by
    unfold Ctx.Xr; have : (0 : ℝ) < pc.base.b := by exact_mod_cast (by omega : 0 < pc.b)
    positivity
  rw [Real.rpow_sum_of_pos hX0, ← Finset.prod_coe_sort (PMC.activePP pc)]
  unfold claimP_eq4_mass sg
  apply Finset.prod_le_prod₀
  · intro τ _
    exact (inv_pos.mpr (mul_pos (by linarith) (MC.sigP_pos pc.base hb τ.1))).le
  · intro τ _
    have hs := MC.sigP_pos pc.base hb τ.1
    calc (w * MC.sigP pc.base τ.1)⁻¹ ≤ (MC.sigP pc.base τ.1)⁻¹ :=
          inv_anti₀ hs (le_mul_of_one_le_left hs.le hw)
      _ = _ := by
          unfold MC.sigP
          rw [Real.rpow_neg hX0.le, inv_inv]

end PPE

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.PPE.ZPP_bounds
#print axioms H4P.HL.UR.DC.IntMCPD.PPE.zm_e
#print axioms H4P.HL.UR.DC.IntMCPD.PPE.coreP
#print axioms H4P.HL.UR.DC.IntMCPD.PPE.mass_le
