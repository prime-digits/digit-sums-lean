import Mathlib
import DigitSums.H4.IntPairQuadSkeleton
import DigitSums.H4.IntPC_eq4

/-!
# PR pair estimate (4) at `d = 2` (Q8010b, claim `claimPQ_eq4`)

Adaptation of `IntPC_eq4.lean` (pair, `d ≥ 3`) to the degree-2 pair objects `Q2.activeP`,
`Q2.W`, `Q2.Z`, `Q2.Mset` (`μ = .05`, `PRegimeQ`, `SepOKPQ`).  The generic tent algebra
(`H4.IntP.claimP_eq4_c/mass/tmass/box/trunc/Ztrunc/eps_le`), the slot localisation
`claimP_eq4_slot_near`, the monomial bookkeeping (`hasse_eval`, `mono`, `sum_pi5`, `Ico_sum`,
`e1..e4`, `R3`, `Xi`) and `claimP_eq4_final_arith` are imported from IntPC_eq4.  At `d = 2` every
active slot has `(r, j) = (2, 0)`, so the distinguished monomial is `k_i² M²` (no `x`); the
inverse-box argument is the same with `s = d - r - j = 0`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQ

open H4.Int H4.IntP
open H4.IntQ (muQ BexQ)

noncomputable section

theorem claimPQ_eq4_Mset_nonempty (ct : Ctx) (hb : 2 ≤ ct.b) : (H4.IntQ.C2.Mset ct).Nonempty := by
  unfold H4.IntQ.C2.Mset
  rw [Finset.nonempty_Icc]
  have hmu : 0 ≤ muQ := by
    unfold muQ; norm_num
  have hy : 1 ≤ ct.Xr ^ muQ := Real.one_le_rpow (ct.claim_eq4_Xr_ge_one hb) hmu
  apply Nat.le_floor
  have := Nat.ceil_lt_add_one (show 0 ≤ ct.Xr ^ muQ by linarith)
  linarith

/-! ## The pair weight: factorization and zero modes -/

/-- tent widths of the pair weight. -/
def claimPQ_eq4_sg (pc : PCtx) (w : ℝ) : (Q2.activeP pc) → ℝ := fun τ => w * pc.base.sig τ.1

/-- slot values of label `k`. -/
def claimPQ_eq4_ph (pc : PCtx) (k : ℕ) (x : ℤ) (M : ℕ) : (Q2.activeP pc) → ℝ :=
  fun τ => (pc.lab k).phi τ.1 x M

/-- the one-label `Z`. -/
def claimPQ_eq4_Z1 (pc : PCtx) (w : ℝ) : ℝ :=
  claimP_eq4_Zf (claimPQ_eq4_sg pc w) (Q2.zeroModeP pc)

theorem claimPQ_eq4_sg_pos (pc : PCtx) (hb : 2 ≤ pc.b) (w : ℝ) (hw : 0 < w) (τ : Q2.activeP pc) :
    0 < claimPQ_eq4_sg pc w τ :=
  mul_pos hw (pc.base.claim_eq4_sig_pos hb τ.1)

theorem claimPQ_eq4_W_split (pc : PCtx) (w : ℝ) (x : ℤ) (M k1 k2 : ℕ) :
    Q2.W pc w x M k1 k2 = (∏ τ : (Q2.activeP pc), ptent (claimPQ_eq4_sg pc w τ) (claimPQ_eq4_ph pc k1 x M τ)) *
      ∏ τ : (Q2.activeP pc), ptent (claimPQ_eq4_sg pc w τ) (claimPQ_eq4_ph pc k2 x M τ) := by
  unfold Q2.W
  rw [← Finset.prod_coe_sort (Q2.activeP pc), Finset.prod_mul_distrib]
  rfl

theorem claimPQ_eq4_Z_sq (pc : PCtx) (hb : 2 ≤ pc.b) (w : ℝ) (hw : 0 < w) :
    Q2.Z pc w = claimPQ_eq4_Z1 pc w ^ 2 := by
  set f : (Q2.activeP pc → ℤ) → ℝ := fun n =>
    if (Q2.zeroModeP pc) n then claimP_eq4_c (claimPQ_eq4_sg pc w) n else 0 with hf
  have hs : Summable f := claimP_eq4_Zsummable _ (claimPQ_eq4_sg_pos pc hb w hw) _
  have hf0 : ∀ n, 0 ≤ f n := fun n => by
    simp only [hf]; split_ifs
    · exact claimP_eq4_c_nonneg _ _
    · exact le_rfl
  have hsn : Summable (fun n => ‖f n‖) := by
    refine hs.congr fun n => ?_
    rw [Real.norm_of_nonneg (hf0 n)]
  have hmul := tsum_mul_tsum_of_summable_norm hsn hsn
  rw [sq]
  unfold claimPQ_eq4_Z1 claimP_eq4_Zf
  change Q2.Z pc w = (∑' n, f n) * ∑' n, f n
  rw [hmul]
  unfold Q2.Z
  refine tsum_congr fun n => ?_
  simp only [hf, claimP_eq4_c, claimPQ_eq4_sg]
  by_cases h1 : (Q2.zeroModeP pc) n.1 <;> by_cases h2 : (Q2.zeroModeP pc) n.2 <;> simp [h1, h2]

theorem claimPQ_eq4_Z1_one_le (pc : PCtx) (hb : 2 ≤ pc.b) : 1 ≤ claimPQ_eq4_Z1 pc 1 := by
  unfold claimPQ_eq4_Z1 claimP_eq4_Zf
  have hs := claimP_eq4_Zsummable _ (claimPQ_eq4_sg_pos pc hb 1 one_pos) (Q2.zeroModeP pc)
  have h0 : (Q2.zeroModeP pc) (fun _ => 0) := by
    intro r j
    simp
  have := hs.le_tsum (fun _ : (Q2.activeP pc) => (0 : ℤ)) (fun n _ => by
    split_ifs
    · exact claimP_eq4_c_nonneg _ _
    · exact le_rfl)
  refine le_trans (le_of_eq ?_) this
  rw [if_pos h0]
  simp [claimP_eq4_c, ptentCoeff]

theorem claimPQ_eq4_Z1_nonneg (pc : PCtx) (w : ℝ) : 0 ≤ claimPQ_eq4_Z1 pc w := by
  unfold claimPQ_eq4_Z1 claimP_eq4_Zf
  refine tsum_nonneg fun n => ?_
  split_ifs
  · exact claimP_eq4_c_nonneg _ _
  · exact le_rfl

theorem claimPQ_eq4_Z1_four_le (pc : PCtx) (hb : 2 ≤ pc.b) :
    claimPQ_eq4_Z1 pc 4 ≤ claimPQ_eq4_Z1 pc 1 := by
  unfold claimPQ_eq4_Z1 claimP_eq4_Zf
  refine Summable.tsum_le_tsum (fun n => ?_)
    (claimP_eq4_Zsummable _ (claimPQ_eq4_sg_pos pc hb 4 (by norm_num)) _)
    (claimP_eq4_Zsummable _ (claimPQ_eq4_sg_pos pc hb 1 one_pos) _)
  split_ifs
  · apply Finset.prod_le_prod₀
    · intro τ _; exact ptentCoeff_nonneg _ _
    · intro τ _
      simp only [claimPQ_eq4_sg, one_mul]
      exact claim_eq4_ptentCoeff_four _ _
  · exact le_rfl

theorem claimPQ_eq4_Z_bounds (pc : PCtx) (hb : 2 ≤ pc.b) : Q2.Z pc 4 ≤ Q2.Z pc 1 ∧ 1 ≤ Q2.Z pc 1 := by
  rw [claimPQ_eq4_Z_sq pc hb 4 (by norm_num), claimPQ_eq4_Z_sq pc hb 1 one_pos]
  have h1 := claimPQ_eq4_Z1_one_le pc hb
  have h4 := claimPQ_eq4_Z1_four_le pc hb
  have h0 := claimPQ_eq4_Z1_nonneg pc 4
  constructor
  · exact pow_le_pow_left₀ h0 h4 2
  · nlinarith

/-- a zero mode of one label has a constant phase. -/
theorem claimPQ_eq4_zm_e (pc : PCtx) (n : (Q2.activeP pc) → ℤ) (hn : (Q2.zeroModeP pc) n) (k : ℕ) (x : ℤ)
    (M : ℕ) : Spec.e (∑ τ, (n τ : ℝ) * claimPQ_eq4_ph pc k x M τ) = 1 := by
  have key : ∑ τ : (Q2.activeP pc), (n τ : ℝ) * claimPQ_eq4_ph pc k x M τ =
      ∑ rj ∈ range (pc.base.d + 1) ×ˢ range (pc.base.d + 1),
        (M : ℝ) ^ rj.1 * (((hasseDeriv (rj.1 + rj.2) (Pk pc.P k)).eval x : ℤ) : ℝ) *
          (∑ τ : (Q2.activeP pc), if τ.1.1 = rj.1 ∧ τ.1.2.1 = rj.2 then
            (n τ : ℝ) * (pc.b : ℝ) ^ (-τ.1.2.2) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hmem : (τ.1.1, τ.1.2.1) ∈ range (pc.base.d + 1) ×ˢ range (pc.base.d + 1) := by
      have := pc.base.claim_eq4_mem_slots (Finset.mem_filter.mp τ.2).1
      simp only [Finset.mem_product, Finset.mem_range]; omega
    have : ∀ rj : ℕ × ℕ, ((M : ℝ) ^ rj.1 *
        (((hasseDeriv (rj.1 + rj.2) (Pk pc.P k)).eval x : ℤ) : ℝ) *
        if τ.1.1 = rj.1 ∧ τ.1.2.1 = rj.2 then (n τ : ℝ) * (pc.b : ℝ) ^ (-τ.1.2.2) else 0)
        = if (τ.1.1, τ.1.2.1) = rj then (n τ : ℝ) * claimPQ_eq4_ph pc k x M τ else 0 := by
      intro rj
      by_cases hc : (τ.1.1, τ.1.2.1) = rj
      · subst hc
        simp only [and_self, if_true]
        unfold claimPQ_eq4_ph Ctx.phi PCtx.lab
        rw [zpow_neg, div_eq_mul_inv]
        ring
      · have hc' : ¬ (τ.1.1 = rj.1 ∧ τ.1.2.1 = rj.2) := fun h => hc (Prod.ext h.1 h.2)
        rw [if_neg hc', if_neg hc, mul_zero]
    simp_rw [this]
    rw [Finset.sum_ite_eq, if_pos hmem]
  rw [key, Finset.sum_eq_zero (fun rj _ => by rw [hn rj.1 rj.2, mul_zero]), CA.e_zero]

/-! ## Pair modes and the second moment -/

/-- the averaging set `(k₁, k₂, x)`. -/
def claimP_eq4_Xi (pc : PCtx) : Finset (ℕ × ℕ × ℕ) := pc.kbox ×ˢ (pc.kbox ×ˢ range pc.xN)

/-- pair modes in the box. -/
def claimPQ_eq4_S (pc : PCtx) (N : ℕ) : Finset ((Q2.activeP pc → ℤ) × (Q2.activeP pc → ℤ)) :=
  claimP_eq4_box N ×ˢ claimP_eq4_box N

/-- zero mode for both labels. -/
def claimPQ_eq4_zm2 (pc : PCtx) (n : (Q2.activeP pc → ℤ) × (Q2.activeP pc → ℤ)) : Prop :=
  (Q2.zeroModeP pc) n.1 ∧ (Q2.zeroModeP pc) n.2

/-- the phase of a pair mode at `ξ = (k₁, k₂, x)`. -/
def claimPQ_eq4_Phi (pc : PCtx) (n : (Q2.activeP pc → ℤ) × (Q2.activeP pc → ℤ)) (ξ : ℕ × ℕ × ℕ)
    (M : ℕ) : ℝ :=
  ∑ τ, (n.1 τ : ℝ) * claimPQ_eq4_ph pc ξ.1 ξ.2.2 M τ +
    ∑ τ, (n.2 τ : ℝ) * claimPQ_eq4_ph pc ξ.2.1 ξ.2.2 M τ

/-- the per-mode power-saving hypothesis of the core estimate. -/
def claimPQ_eq4_ModeBd (pc : PCtx) (N : ℕ) (β : ℝ) : Prop :=
  ∀ n ∈ claimPQ_eq4_S pc N, ¬ claimPQ_eq4_zm2 pc n → ∀ n' : (Q2.activeP pc → ℤ) × (Q2.activeP pc → ℤ),
    ‖(((claimP_eq4_Xi pc).card : ℂ))⁻¹ * (((Q2.Mset pc).card : ℂ) ^ 2)⁻¹ *
      ∑ ξ ∈ claimP_eq4_Xi pc, ∑ m ∈ (Q2.Mset pc), ∑ m' ∈ (Q2.Mset pc),
        Spec.e (claimPQ_eq4_Phi pc n ξ m - claimPQ_eq4_Phi pc n' ξ m')‖ ≤ β

theorem claimP_eq4_kbox_card (pc : PCtx) : pc.kbox.card = pc.K := by
  unfold PCtx.kbox; rw [Nat.card_Ico]; omega

set_option maxHeartbeats 4000000 in
/-- the second moment of the pair weight, from the per-mode bound. -/
theorem claimPQ_eq4_core (pc : PCtx) (hb : 2 ≤ pc.b) (w : ℝ) (hw : 0 < w)
    (hσ : ∀ τ, claimPQ_eq4_sg pc w τ ≤ 1 / 2) (N : ℕ) (β : ℝ) (hβ0 : 0 ≤ β)
    (hM : (Q2.Mset pc).Nonempty) (hX : 0 < pc.xN) (hK : 0 < pc.K)
    (hβ : claimPQ_eq4_ModeBd pc N β) :
    ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ *
        ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ((((Q2.Mset pc).card : ℝ))⁻¹ * ∑ M ∈ (Q2.Mset pc), Q2.W pc w x M k1 k2 - Q2.Z pc w) ^ 2
      ≤ 2 * claimP_eq4_mass (claimPQ_eq4_sg pc w) ^ 4 * β +
        32 * claimP_eq4_mass (claimPQ_eq4_sg pc w) ^ 2 *
          (claimP_eq4_mass (claimPQ_eq4_sg pc w) - claimP_eq4_tmass (claimPQ_eq4_sg pc w) N) ^ 2 := by
  set σ := claimPQ_eq4_sg pc w with hσdef
  have hσ0 : ∀ τ, 0 < σ τ := claimPQ_eq4_sg_pos pc hb w hw
  set mass := claimP_eq4_mass σ with hmass
  set tm := claimP_eq4_tmass σ N with htm
  set ε := mass - tm with hε
  have htm_le : tm ≤ mass := claimP_eq4_tmass_le σ hσ0 hσ N
  have htm0 : 0 ≤ tm := claimP_eq4_tmass_nonneg σ N
  have hε0 : 0 ≤ ε := by rw [hε]; linarith
  set box : Finset (Q2.activeP pc → ℤ) := claimP_eq4_box N with hbox
  set S := claimPQ_eq4_S pc N with hS
  set S0 := S.filter (claimPQ_eq4_zm2 pc) with hS0
  set a : (Q2.activeP pc → ℤ) × (Q2.activeP pc → ℤ) → ℝ := fun n =>
    claimP_eq4_c σ n.1 * claimP_eq4_c σ n.2 with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => mul_nonneg (claimP_eq4_c_nonneg _ _) (claimP_eq4_c_nonneg _ _)
  set T : ℕ → ℤ → ℕ → ℂ := fun k x M => ∑ n ∈ box, (claimP_eq4_c σ n : ℂ) *
      Spec.e (∑ τ, (n τ : ℝ) * claimPQ_eq4_ph pc k x M τ) with hT
  set S1 : ℝ := ∑ n ∈ box.filter (Q2.zeroModeP pc), claimP_eq4_c σ n with hS1
  have hS1_0 : 0 ≤ S1 := Finset.sum_nonneg fun n _ => claimP_eq4_c_nonneg _ _
  have hS1_le : S1 ≤ tm := by
    rw [htm, ← claimP_eq4_box_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => claimP_eq4_c_nonneg _ _)
  -- the mode sum factors
  have hfac : ∀ ξ : ℕ × ℕ × ℕ, ∀ m : ℕ, ∑ n ∈ S, (a n : ℂ) * Spec.e (claimPQ_eq4_Phi pc n ξ m)
      = T ξ.1 ξ.2.2 m * T ξ.2.1 ξ.2.2 m := by
    intro ξ m
    rw [hS, claimPQ_eq4_S, Finset.sum_product, hT, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n1 _ => Finset.sum_congr rfl fun n2 _ => ?_
    simp only [ha, claimPQ_eq4_Phi, CA.e_add]
    push_cast
    ring
  have hS0sum : ∑ n ∈ S0, a n = S1 * S1 := by
    have : S0 = box.filter (Q2.zeroModeP pc) ×ˢ box.filter (Q2.zeroModeP pc) := by
      ext n
      simp only [hS0, hS, claimPQ_eq4_S, claimPQ_eq4_zm2, Finset.mem_filter, Finset.mem_product]
      tauto
    rw [this, Finset.sum_product, hS1, Finset.sum_mul_sum]
  -- pointwise bounds
  have hTn : ∀ k x M, ‖T k x M‖ ≤ tm := fun k x M =>
    claimP_eq4_Tnorm σ (claimPQ_eq4_ph pc k x M) hσ0 hσ N
  have hWT : ∀ k (x : ℤ) M, ‖(((∏ τ : (Q2.activeP pc), ptent (σ τ) (claimPQ_eq4_ph pc k x M τ) : ℝ)) : ℂ)
      - T k x M‖ ≤ ε := fun k x M => claimP_eq4_trunc σ _ hσ0 hσ N
  have hWpair : ∀ k1 k2 (x : ℤ) M, ‖((Q2.W pc w x M k1 k2 : ℝ) : ℂ) - T k1 x M * T k2 x M‖
      ≤ 2 * mass * ε := by
    intro k1 k2 x M
    rw [claimPQ_eq4_W_split, Complex.ofReal_mul]
    set A1 : ℂ := (((∏ τ : (Q2.activeP pc), ptent (claimPQ_eq4_sg pc w τ) (claimPQ_eq4_ph pc k1 x M τ) : ℝ)) : ℂ)
    set A2 : ℂ := (((∏ τ : (Q2.activeP pc), ptent (claimPQ_eq4_sg pc w τ) (claimPQ_eq4_ph pc k2 x M τ) : ℝ)) : ℂ)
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
  have hZ : |Q2.Z pc w - S1 * S1| ≤ 2 * mass * ε := by
    rw [claimPQ_eq4_Z_sq pc hb w hw, sq]
    have hz := claimP_eq4_Ztrunc σ hσ0 hσ (Q2.zeroModeP pc) N
    set Z1 := claimPQ_eq4_Z1 pc w with hZ1
    change |Z1 - S1| ≤ ε at hz
    have hZ10 : 0 ≤ Z1 := claimPQ_eq4_Z1_nonneg pc w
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
  set V : ℕ × ℕ × ℕ → ℂ := fun ξ => ((Q2.Mset pc).card : ℂ)⁻¹ * ∑ m ∈ (Q2.Mset pc),
      ∑ n ∈ S, (a n : ℂ) * Spec.e (claimPQ_eq4_Phi pc n ξ m) - ((∑ n ∈ S0, a n : ℝ) : ℂ) with hV
  have hMpos : (0 : ℝ) < (Q2.Mset pc).card := by exact_mod_cast hM.card_pos
  have hpt : ∀ ξ : ℕ × ℕ × ℕ, (((Q2.Mset pc).card : ℝ)⁻¹ *
      ∑ M ∈ (Q2.Mset pc), Q2.W pc w ξ.2.2 M ξ.1 ξ.2.1 - Q2.Z pc w) ^ 2
      ≤ 2 * ‖V ξ‖ ^ 2 + 32 * mass ^ 2 * ε ^ 2 := by
    intro ξ
    set R := ((Q2.Mset pc).card : ℝ)⁻¹ * ∑ M ∈ (Q2.Mset pc), Q2.W pc w ξ.2.2 M ξ.1 ξ.2.1 - Q2.Z pc w
      with hR
    have hdiff : (R : ℂ) - V ξ = ((Q2.Mset pc).card : ℂ)⁻¹ * ∑ m ∈ (Q2.Mset pc),
        (((Q2.W pc w ξ.2.2 m ξ.1 ξ.2.1 : ℝ) : ℂ) - T ξ.1 ξ.2.2 m * T ξ.2.1 ξ.2.2 m)
        - ((Q2.Z pc w - S1 * S1 : ℝ) : ℂ) := by
      rw [hR, hV, hS0sum]
      simp_rw [hfac ξ]
      rw [Finset.sum_sub_distrib]
      push_cast
      ring
    have h1 : ‖((Q2.Mset pc).card : ℂ)⁻¹ * ∑ m ∈ (Q2.Mset pc),
        (((Q2.W pc w ξ.2.2 m ξ.1 ξ.2.1 : ℝ) : ℂ) - T ξ.1 ξ.2.2 m * T ξ.2.1 ξ.2.2 m)‖
        ≤ 2 * mass * ε := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have : ‖∑ m ∈ (Q2.Mset pc), (((Q2.W pc w ξ.2.2 m ξ.1 ξ.2.1 : ℝ) : ℂ)
          - T ξ.1 ξ.2.2 m * T ξ.2.1 ξ.2.2 m)‖ ≤ (Q2.Mset pc).card * (2 * mass * ε) := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun m _ => hWpair ξ.1 ξ.2.1 (ξ.2.2 : ℤ) m).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      calc ((Q2.Mset pc).card : ℝ)⁻¹ * ‖_‖
          ≤ ((Q2.Mset pc).card : ℝ)⁻¹ * ((Q2.Mset pc).card * (2 * mass * ε)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 2 * mass * ε := by field_simp
    have h2 : ‖((Q2.Z pc w - S1 * S1 : ℝ) : ℂ)‖ ≤ 2 * mass * ε := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hZ
    have h3 : |R| ≤ ‖V ξ‖ + 2 * (2 * mass * ε) := by
      have : ‖(R : ℂ)‖ ≤ ‖V ξ‖ + ‖(R : ℂ) - V ξ‖ := by
        have := norm_add_le (V ξ) ((R : ℂ) - V ξ)
        rwa [add_sub_cancel] at this
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      rw [hdiff] at this
      linarith [norm_sub_le (((Q2.Mset pc).card : ℂ)⁻¹ * ∑ m ∈ (Q2.Mset pc),
        (((Q2.W pc w ξ.2.2 m ξ.1 ξ.2.1 : ℝ) : ℂ) - T ξ.1 ξ.2.2 m * T ξ.2.1 ξ.2.2 m))
        (((Q2.Z pc w - S1 * S1 : ℝ) : ℂ))]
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
  have SM := second_moment_modes S S0 (Finset.filter_subset _ _) (claimP_eq4_Xi pc) (Q2.Mset pc)
    hXi hM a (fun n _ => ha0 n) (fun n ξ m => claimPQ_eq4_Phi pc n ξ m)
    (fun n hn ξ m => by
      have h := (Finset.mem_filter.mp hn).2
      simp only [claimPQ_eq4_Phi]
      rw [CA.e_add, claimPQ_eq4_zm_e pc _ h.1, claimPQ_eq4_zm_e pc _ h.2, mul_one]) β
    (fun n hn n' _ => by
      have hn1 : n ∈ S := (claimP_eq4_mem_sdiffC.mp hn).1
      have hn2 : ¬ claimPQ_eq4_zm2 pc n := fun h =>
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
      rw [hS, claimPQ_eq4_S, Finset.sum_product, htm, ← claimP_eq4_box_sum, Finset.sum_mul_sum]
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
          ((((Q2.Mset pc).card : ℝ))⁻¹ * ∑ M ∈ (Q2.Mset pc), Q2.W pc w x M k1 k2 - Q2.Z pc w) ^ 2
      = ((claimP_eq4_Xi pc).card : ℝ)⁻¹ * ∑ ξ ∈ claimP_eq4_Xi pc,
        ((((Q2.Mset pc).card : ℝ))⁻¹ * ∑ M ∈ (Q2.Mset pc), Q2.W pc w ξ.2.2 M ξ.1 ξ.2.1 - Q2.Z pc w) ^ 2 := by
    rw [← hcardXi]
    congr 1
    exact hreorg _
  rw [hL]
  have hXpos : (0 : ℝ) < ((claimP_eq4_Xi pc).card : ℝ) := by exact_mod_cast hXi.card_pos
  calc ((claimP_eq4_Xi pc).card : ℝ)⁻¹ * ∑ ξ ∈ claimP_eq4_Xi pc,
        ((((Q2.Mset pc).card : ℝ))⁻¹ * ∑ M ∈ (Q2.Mset pc), Q2.W pc w ξ.2.2 M ξ.1 ξ.2.1 - Q2.Z pc w) ^ 2
      ≤ ((claimP_eq4_Xi pc).card : ℝ)⁻¹ * ∑ ξ ∈ claimP_eq4_Xi pc,
          (2 * ‖V ξ‖ ^ 2 + 32 * mass ^ 2 * ε ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => hpt ξ) (by positivity)
    _ = 2 * (((claimP_eq4_Xi pc).card : ℝ)⁻¹ * ∑ ξ ∈ claimP_eq4_Xi pc, ‖V ξ‖ ^ 2)
          + 32 * mass ^ 2 * ε ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        field_simp
    _ ≤ 2 * mass ^ 4 * β + 32 * mass ^ 2 * ε ^ 2 := by linarith [SM2]



/-! ## Polynomial form of a pair phase on the box `(k₁, k₂, x, M, M')` -/

/-- grouped coefficient `g_{rj}(m) = Σ_D m_{rjD} b^{-D}` (pair-active slots). -/
def claimPQ_eq4_g (pc : PCtx) (m : (Q2.activeP pc) → ℤ) (r j : ℕ) : ℝ :=
  ∑ τ : (Q2.activeP pc), if τ.1.1 = r ∧ τ.1.2.1 = j then (m τ : ℝ) * (pc.b : ℝ) ^ (-τ.1.2.2) else 0

theorem claimPQ_eq4_Phi1_group (pc : PCtx) (m : (Q2.activeP pc) → ℤ) (k : ℕ) (x : ℤ) (M : ℕ) :
    ∑ τ : (Q2.activeP pc), (m τ : ℝ) * claimPQ_eq4_ph pc k x M τ =
      ∑ rj ∈ range (pc.base.d + 1) ×ˢ range (pc.base.d + 1),
        (M : ℝ) ^ rj.1 * (((hasseDeriv (rj.1 + rj.2) (Pk pc.P k)).eval x : ℤ) : ℝ) *
          claimPQ_eq4_g pc m rj.1 rj.2 := by
  unfold claimPQ_eq4_g
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hmem : (τ.1.1, τ.1.2.1) ∈ range (pc.base.d + 1) ×ˢ range (pc.base.d + 1) := by
    have := pc.base.claim_eq4_mem_slots (Finset.mem_filter.mp τ.2).1
    simp only [Finset.mem_product, Finset.mem_range]; omega
  have : ∀ rj : ℕ × ℕ, ((M : ℝ) ^ rj.1 *
      (((hasseDeriv (rj.1 + rj.2) (Pk pc.P k)).eval x : ℤ) : ℝ) *
      if τ.1.1 = rj.1 ∧ τ.1.2.1 = rj.2 then (m τ : ℝ) * (pc.b : ℝ) ^ (-τ.1.2.2) else 0)
      = if (τ.1.1, τ.1.2.1) = rj then (m τ : ℝ) * claimPQ_eq4_ph pc k x M τ else 0 := by
    intro rj
    by_cases hc : (τ.1.1, τ.1.2.1) = rj
    · subst hc
      simp only [and_self, if_true]
      unfold claimPQ_eq4_ph Ctx.phi PCtx.lab
      rw [zpow_neg, div_eq_mul_inv]
      ring
    · have hc' : ¬ (τ.1.1 = rj.1 ∧ τ.1.2.1 = rj.2) := fun h => hc (Prod.ext h.1 h.2)
      rw [if_neg hc', if_neg hc, mul_zero]
  simp_rw [this]
  rw [Finset.sum_ite_eq, if_pos hmem]

theorem claimP_eq4_hasse_eval (P : ℤ[X]) (k i : ℕ) (x : ℤ) :
    ((((hasseDeriv i (Pk P k)).eval x : ℤ)) : ℝ) = ∑ n ∈ range (P.natDegree + 1),
      ((((n + i).choose i : ℕ) : ℝ) * (P.coeff (n + i) : ℝ)) * (k : ℝ) ^ (n + i) * (x : ℝ) ^ n := by
  have hdeg : (hasseDeriv i (Pk P k)).natDegree < P.natDegree + 1 := by
    have h1 := natDegree_hasseDeriv_le (Pk P k) i
    have h2 : (Pk P k).natDegree ≤ P.natDegree := by
      unfold Pk
      refine natDegree_comp_le.trans ?_
      have h3 : (C (k : ℤ) * X).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
      calc P.natDegree * (C (k : ℤ) * X).natDegree ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ h3
        _ = P.natDegree := mul_one _
    omega
  rw [eval_eq_sum_range' hdeg x]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hasseDeriv_coeff]
  unfold Pk
  rw [comp_C_mul_X_coeff]
  push_cast
  ring

/-- the coefficient of `k^{n+r+j} x^n M^r` in the phase of one label. -/
def claimPQ_eq4_A (pc : PCtx) (m : (Q2.activeP pc) → ℤ) (t : ℕ × ℕ × ℕ) : ℝ :=
  claimPQ_eq4_g pc m t.1 t.2.1 *
    ((((t.2.2 + (t.1 + t.2.1)).choose (t.1 + t.2.1) : ℕ) : ℝ) *
      (pc.P.coeff (t.2.2 + (t.1 + t.2.1)) : ℝ))

/-- the index set `(r, j, n)`. -/
def claimP_eq4_R3 (pc : PCtx) : Finset (ℕ × ℕ × ℕ) :=
  range (pc.d + 1) ×ˢ (range (pc.d + 1) ×ˢ range (pc.d + 1))

theorem claimPQ_eq4_Phi1_poly (pc : PCtx) (m : (Q2.activeP pc) → ℤ) (k : ℕ) (x : ℤ) (M : ℕ) :
    ∑ τ : (Q2.activeP pc), (m τ : ℝ) * claimPQ_eq4_ph pc k x M τ =
      ∑ t ∈ claimP_eq4_R3 pc, claimPQ_eq4_A pc m t *
        ((k : ℝ) ^ (t.2.2 + (t.1 + t.2.1)) * (x : ℝ) ^ t.2.2 * (M : ℝ) ^ t.1) := by
  rw [claimPQ_eq4_Phi1_group, Finset.sum_product]
  unfold claimP_eq4_R3
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [claimP_eq4_hasse_eval, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold claimPQ_eq4_A
  simp only
  ring

/-- exponent vectors of the four label pieces (variables `k₁, k₂, x, M, M'`). -/
def claimP_eq4_e1 (t : ℕ × ℕ × ℕ) : Fin 5 → ℕ := ![t.2.2 + (t.1 + t.2.1), 0, t.2.2, t.1, 0]
def claimP_eq4_e2 (t : ℕ × ℕ × ℕ) : Fin 5 → ℕ := ![0, t.2.2 + (t.1 + t.2.1), t.2.2, t.1, 0]
def claimP_eq4_e3 (t : ℕ × ℕ × ℕ) : Fin 5 → ℕ := ![t.2.2 + (t.1 + t.2.1), 0, t.2.2, 0, t.1]
def claimP_eq4_e4 (t : ℕ × ℕ × ℕ) : Fin 5 → ℕ := ![0, t.2.2 + (t.1 + t.2.1), t.2.2, 0, t.1]

/-- the coefficient of `∏ w_i^{v_i}` in `Φ_n(ξ, M) - Φ_{n'}(ξ, M')`. -/
def claimPQ_eq4_cc (pc : PCtx) (n n' : (Q2.activeP pc → ℤ) × (Q2.activeP pc → ℤ)) (v : Fin 5 → ℕ) : ℝ :=
  ∑ t ∈ claimP_eq4_R3 pc,
    ((if v = claimP_eq4_e1 t then claimPQ_eq4_A pc n.1 t else 0) +
      (if v = claimP_eq4_e2 t then claimPQ_eq4_A pc n.2 t else 0) -
      (if v = claimP_eq4_e3 t then claimPQ_eq4_A pc n'.1 t else 0) -
      (if v = claimP_eq4_e4 t then claimPQ_eq4_A pc n'.2 t else 0))

theorem claimP_eq4_mono (h : ℕ) (e : Fin 5 → ℕ) (he : ∀ i, e i ≤ h) (a : ℝ) (F : (Fin 5 → ℕ) → ℝ) :
    ∑ v ∈ Fintype.piFinset (fun _ : Fin 5 => range (h + 1)), (if v = e then a else 0) * F v
      = a * F e := by
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  rw [if_pos]
  rw [Fintype.mem_piFinset]
  intro i; rw [Finset.mem_range]; exact Nat.lt_succ_of_le (he i)

theorem claimPQ_eq4_phase5 (pc : PCtx) (n n' : (Q2.activeP pc → ℤ) × (Q2.activeP pc → ℤ))
    (k1 k2 x M M' : ℕ) :
    claimPQ_eq4_Phi pc n (k1, k2, x) M - claimPQ_eq4_Phi pc n' (k1, k2, x) M' =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin 5 => range (3 * pc.d + 1)),
        claimPQ_eq4_cc pc n n' v *
          ∏ i, (((![(k1 : ℤ), (k2 : ℤ), (x : ℤ), (M : ℤ), (M' : ℤ)] i : ℤ)) : ℝ) ^ (v i) := by
  set F : (Fin 5 → ℕ) → ℝ := fun v =>
    ∏ i, (((![(k1 : ℤ), (k2 : ℤ), (x : ℤ), (M : ℤ), (M' : ℤ)] i : ℤ)) : ℝ) ^ (v i) with hF
  have hmem : ∀ t ∈ claimP_eq4_R3 pc, t.1 ≤ pc.d ∧ t.2.1 ≤ pc.d ∧ t.2.2 ≤ pc.d := by
    intro t ht
    unfold claimP_eq4_R3 at ht
    simp only [Finset.mem_product, Finset.mem_range] at ht
    omega
  have hRHS : ∑ v ∈ Fintype.piFinset (fun _ : Fin 5 => range (3 * pc.d + 1)),
      claimPQ_eq4_cc pc n n' v * F v = ∑ t ∈ claimP_eq4_R3 pc,
        (claimPQ_eq4_A pc n.1 t * F (claimP_eq4_e1 t) + claimPQ_eq4_A pc n.2 t * F (claimP_eq4_e2 t) -
          claimPQ_eq4_A pc n'.1 t * F (claimP_eq4_e3 t) - claimPQ_eq4_A pc n'.2 t * F (claimP_eq4_e4 t)) := by
    unfold claimPQ_eq4_cc
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨h1, h2, h3⟩ := hmem t ht
    simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have b1 : ∀ i, claimP_eq4_e1 t i ≤ 3 * pc.d := by
      intro i; fin_cases i <;> simp [claimP_eq4_e1] <;> omega
    have b2 : ∀ i, claimP_eq4_e2 t i ≤ 3 * pc.d := by
      intro i; fin_cases i <;> simp [claimP_eq4_e2] <;> omega
    have b3 : ∀ i, claimP_eq4_e3 t i ≤ 3 * pc.d := by
      intro i; fin_cases i <;> simp [claimP_eq4_e3] <;> omega
    have b4 : ∀ i, claimP_eq4_e4 t i ≤ 3 * pc.d := by
      intro i; fin_cases i <;> simp [claimP_eq4_e4] <;> omega
    rw [claimP_eq4_mono _ _ b1, claimP_eq4_mono _ _ b2, claimP_eq4_mono _ _ b3,
      claimP_eq4_mono _ _ b4]
  rw [hRHS]
  unfold claimPQ_eq4_Phi
  simp only
  rw [claimPQ_eq4_Phi1_poly, claimPQ_eq4_Phi1_poly, claimPQ_eq4_Phi1_poly, claimPQ_eq4_Phi1_poly]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [hF, Fin.prod_univ_five, claimP_eq4_e1, claimP_eq4_e2, claimP_eq4_e3, claimP_eq4_e4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, pow_zero, Int.cast_natCast]
  ring


theorem claimPQ_eq4_cc_v1 (pc : PCtx) (n n' : (Q2.activeP pc → ℤ) × (Q2.activeP pc → ℤ)) (r j : ℕ)
    (hr : 2 ≤ r) (hrj : r + j ≤ pc.d) (hd : 2 ≤ pc.d) :
    claimPQ_eq4_cc pc n n' ![pc.d, 0, pc.d - r - j, r, 0] = claimPQ_eq4_A pc n.1 (r, j, pc.d - r - j) := by
  unfold claimPQ_eq4_cc
  have hsum : pc.d - r - j + (r + j) = pc.d := by omega
  rw [Finset.sum_eq_single (r, j, pc.d - r - j)]
  · have h1 : (![pc.d, 0, pc.d - r - j, r, 0] : Fin 5 → ℕ) = claimP_eq4_e1 (r, j, pc.d - r - j) := by
      unfold claimP_eq4_e1; simp only [hsum]
    have h2 : (![pc.d, 0, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e2 (r, j, pc.d - r - j) := by
      intro h; have := congrFun h 0; simp [claimP_eq4_e2] at this; omega
    have h3 : (![pc.d, 0, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e3 (r, j, pc.d - r - j) := by
      intro h; have := congrFun h 3; simp [claimP_eq4_e3] at this; omega
    have h4 : (![pc.d, 0, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e4 (r, j, pc.d - r - j) := by
      intro h; have := congrFun h 0; simp [claimP_eq4_e4] at this; omega
    rw [if_pos h1, if_neg h2, if_neg h3, if_neg h4]; ring
  · rintro ⟨r', j', n0⟩ _ ht
    have h1 : (![pc.d, 0, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e1 (r', j', n0) := by
      intro h
      have a0 := congrFun h 0; have a2 := congrFun h 2; have a3 := congrFun h 3
      simp [claimP_eq4_e1] at a0 a2 a3
      apply ht; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
    have h2 : (![pc.d, 0, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e2 (r', j', n0) := by
      intro h; have := congrFun h 0; simp [claimP_eq4_e2] at this; omega
    have h3 : (![pc.d, 0, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e3 (r', j', n0) := by
      intro h; have := congrFun h 3; simp [claimP_eq4_e3] at this; omega
    have h4 : (![pc.d, 0, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e4 (r', j', n0) := by
      intro h; have := congrFun h 0; simp [claimP_eq4_e4] at this; omega
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]; ring
  · intro h; exfalso; apply h; unfold claimP_eq4_R3
    simp only [Finset.mem_product, Finset.mem_range]; omega

theorem claimPQ_eq4_cc_v2 (pc : PCtx) (n n' : (Q2.activeP pc → ℤ) × (Q2.activeP pc → ℤ)) (r j : ℕ)
    (hr : 2 ≤ r) (hrj : r + j ≤ pc.d) (hd : 2 ≤ pc.d) :
    claimPQ_eq4_cc pc n n' ![0, pc.d, pc.d - r - j, r, 0] = claimPQ_eq4_A pc n.2 (r, j, pc.d - r - j) := by
  unfold claimPQ_eq4_cc
  have hsum : pc.d - r - j + (r + j) = pc.d := by omega
  rw [Finset.sum_eq_single (r, j, pc.d - r - j)]
  · have h1 : (![0, pc.d, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e1 (r, j, pc.d - r - j) := by
      intro h; have := congrFun h 1; simp [claimP_eq4_e1] at this; omega
    have h2 : (![0, pc.d, pc.d - r - j, r, 0] : Fin 5 → ℕ) = claimP_eq4_e2 (r, j, pc.d - r - j) := by
      unfold claimP_eq4_e2; simp only [hsum]
    have h3 : (![0, pc.d, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e3 (r, j, pc.d - r - j) := by
      intro h; have := congrFun h 3; simp [claimP_eq4_e3] at this; omega
    have h4 : (![0, pc.d, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e4 (r, j, pc.d - r - j) := by
      intro h; have := congrFun h 3; simp [claimP_eq4_e4] at this; omega
    rw [if_neg h1, if_pos h2, if_neg h3, if_neg h4]; ring
  · rintro ⟨r', j', n0⟩ _ ht
    have h1 : (![0, pc.d, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e1 (r', j', n0) := by
      intro h; have := congrFun h 1; simp [claimP_eq4_e1] at this; omega
    have h2 : (![0, pc.d, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e2 (r', j', n0) := by
      intro h
      have a1 := congrFun h 1; have a2 := congrFun h 2; have a3 := congrFun h 3
      simp [claimP_eq4_e2] at a1 a2 a3
      apply ht; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
    have h3 : (![0, pc.d, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e3 (r', j', n0) := by
      intro h; have := congrFun h 3; simp [claimP_eq4_e3] at this; omega
    have h4 : (![0, pc.d, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e4 (r', j', n0) := by
      intro h; have := congrFun h 3; simp [claimP_eq4_e4] at this; omega
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]; ring
  · intro h; exfalso; apply h; unfold claimP_eq4_R3
    simp only [Finset.mem_product, Finset.mem_range]; omega

theorem claimP_eq4_sum_pi5 {α β : Type*} [AddCommMonoid β] [DecidableEq α] (t : Fin 5 → Finset α)
    (F : (Fin 5 → α) → β) :
    ∑ v ∈ Fintype.piFinset t, F v =
      ∑ a ∈ t 0, ∑ b ∈ t 1, ∑ c ∈ t 2, ∑ d ∈ t 3, ∑ e ∈ t 4, F ![a, b, c, d, e] := by
  have h1 : ∑ a ∈ t 0, ∑ b ∈ t 1, ∑ c ∈ t 2, ∑ d ∈ t 3, ∑ e ∈ t 4, F ![a, b, c, d, e]
      = ∑ p ∈ t 0 ×ˢ (t 1 ×ˢ (t 2 ×ˢ (t 3 ×ˢ t 4))),
          F ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2] := by
    simp only [Finset.sum_product]
  rw [h1]
  apply Finset.sum_nbij' (fun v => (v 0, v 1, v 2, v 3, v 4))
    (fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2])
  · intro v hv
    rw [Fintype.mem_piFinset] at hv
    simp only [Finset.mem_product]
    exact ⟨hv 0, hv 1, hv 2, hv 3, hv 4⟩
  · intro p hp
    simp only [Finset.mem_product] at hp
    rw [Fintype.mem_piFinset]
    intro i; fin_cases i
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2.1
    · exact hp.2.2.2.1
    · exact hp.2.2.2.2
  · intro v _
    funext i; fin_cases i <;> rfl
  · intro p _
    rfl
  · intro v _
    congr 1
    funext i; fin_cases i <;> rfl

theorem claimP_eq4_Ico_sum (p L : ℕ) (f : ℤ → ℂ) :
    ∑ m ∈ Ico p (p + L), f (m : ℤ) = ∑ z ∈ Ico (p : ℤ) (p + (L : ℤ)), f z := by
  apply Finset.sum_nbij' (fun m : ℕ => (m : ℤ)) (fun z : ℤ => z.toNat)
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_Ico] at hm ⊢
    omega
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_Ico] at hz ⊢
    omega
  · intro m _; simp
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_Ico] at hz
    omega
  · intro m _; rfl

/-- the lower end of `Mset`. -/
def claimPQ_eq4_p0 (pc : PCtx) : ℕ := ⌈pc.base.Xr ^ muQ⌉₊

/-- box corners and lengths in the variables `(k₁, k₂, x, M, M')`. -/
def claimPQ_eq4_ba (pc : PCtx) : Fin 5 → ℤ :=
  ![(pc.K : ℤ), (pc.K : ℤ), 0, (claimPQ_eq4_p0 pc : ℤ), (claimPQ_eq4_p0 pc : ℤ)]
def claimPQ_eq4_bL (pc : PCtx) : Fin 5 → ℕ :=
  ![pc.K, pc.K, pc.xN, (Q2.Mset pc).card, (Q2.Mset pc).card]

theorem claimPQ_eq4_box5 (pc : PCtx) (n n' : (Q2.activeP pc → ℤ) × (Q2.activeP pc → ℤ)) :
    ∑ ξ ∈ claimP_eq4_Xi pc, ∑ m ∈ (Q2.Mset pc), ∑ m' ∈ (Q2.Mset pc),
        Spec.e (claimPQ_eq4_Phi pc n ξ m - claimPQ_eq4_Phi pc n' ξ m') =
      ∑ w ∈ Fintype.piFinset (fun i : Fin 5 =>
          Ico (claimPQ_eq4_ba pc i) (claimPQ_eq4_ba pc i + ((claimPQ_eq4_bL pc i : ℕ) : ℤ))),
        Spec.e (∑ v ∈ Fintype.piFinset (fun _ : Fin 5 => range (3 * pc.d + 1)),
          claimPQ_eq4_cc pc n n' v * ∏ i, (((w i : ℤ)) : ℝ) ^ (v i)) := by
  set F : (Fin 5 → ℤ) → ℂ := fun w => Spec.e (∑ v ∈ Fintype.piFinset
    (fun _ : Fin 5 => range (3 * pc.d + 1)),
      claimPQ_eq4_cc pc n n' v * ∏ i, (((w i : ℤ)) : ℝ) ^ (v i)) with hF
  rw [claimP_eq4_sum_pi5]
  simp only [claimPQ_eq4_ba, claimPQ_eq4_bL, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]
  have h1 : ∀ (k1 k2 x m m' : ℕ), Spec.e (claimPQ_eq4_Phi pc n (k1, k2, x) m -
      claimPQ_eq4_Phi pc n' (k1, k2, x) m')
      = F ![(k1 : ℤ), (k2 : ℤ), (x : ℤ), (m : ℤ), (m' : ℤ)] := by
    intro k1 k2 x m m'
    rw [hF, claimPQ_eq4_phase5]
  unfold claimP_eq4_Xi
  rw [Finset.sum_product]
  have hkb : pc.kbox = Ico pc.K (pc.K + pc.K) := by unfold PCtx.kbox; rw [two_mul]
  simp_rw [Finset.sum_product]
  simp_rw [h1]
  rw [hkb]
  rw [claimP_eq4_Ico_sum pc.K pc.K (fun z => ∑ b ∈ Ico pc.K (pc.K + pc.K), ∑ c ∈ range pc.xN,
    ∑ m ∈ (Q2.Mset pc), ∑ m' ∈ (Q2.Mset pc),
      F ![z, (b : ℤ), (c : ℤ), (m : ℤ), (m' : ℤ)])]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [claimP_eq4_Ico_sum pc.K pc.K (fun y => ∑ c ∈ range pc.xN,
    ∑ m ∈ (Q2.Mset pc), ∑ m' ∈ (Q2.Mset pc),
      F ![z, y, (c : ℤ), (m : ℤ), (m' : ℤ)])]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [claim_eq4_range_sum pc.xN (fun c => ∑ m ∈ (Q2.Mset pc), ∑ m' ∈ (Q2.Mset pc),
      F ![z, y, c, (m : ℤ), (m' : ℤ)])]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hM : (Q2.Mset pc) = Icc (claimPQ_eq4_p0 pc) ⌊2 * pc.base.Xr ^ muQ⌋₊ := rfl
  rw [hM]
  rw [claim_eq4_Icc_sum _ _ (fun m => ∑ m' ∈ Icc (claimPQ_eq4_p0 pc) ⌊2 * pc.base.Xr ^ muQ⌋₊,
    F ![z, y, c, m, (m' : ℤ)])]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [claim_eq4_Icc_sum _ _ (fun m' => F ![z, y, c, m, m'])]


theorem claimPQ_eq4_g_lower (pc : PCtx) (hb : 2 ≤ pc.b) (m : (Q2.activeP pc) → ℤ) (r j : ℕ) (Dm : ℤ)
    (hD : ∀ τ : (Q2.activeP pc), τ.1.1 = r → τ.1.2.1 = j → τ.1.2.2 ≤ Dm)
    (hne : claimPQ_eq4_g pc m r j ≠ 0) :
    (pc.b : ℝ) ^ (-Dm) ≤ |claimPQ_eq4_g pc m r j| := by
  have hb0 : (pc.b : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ pc.b := by exact_mod_cast hb
    linarith
  have hbpos : (0 : ℝ) < (pc.b : ℝ) ^ Dm := zpow_pos (by
    have : (2 : ℝ) ≤ pc.b := by exact_mod_cast hb
    linarith) _
  set N : ℤ := ∑ τ : (Q2.activeP pc), if τ.1.1 = r ∧ τ.1.2.1 = j then
    m τ * (pc.b : ℤ) ^ (Dm - τ.1.2.2).toNat else 0 with hN
  have hcast : ((pc.b : ℝ) ^ Dm) * claimPQ_eq4_g pc m r j = (N : ℝ) := by
    rw [hN, claimPQ_eq4_g, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with hc
    · have h1 : ((Dm - τ.1.2.2).toNat : ℤ) = Dm - τ.1.2.2 :=
        Int.toNat_of_nonneg (by linarith [hD τ hc.1 hc.2])
      rw [← zpow_natCast, h1, mul_left_comm, ← zpow_add₀ hb0]
      congr 2
    · simp
  have hNne : N ≠ 0 := by
    intro h0
    apply hne
    rw [h0] at hcast
    simp only [Int.cast_zero] at hcast
    rcases mul_eq_zero.mp hcast with h | h
    · exact absurd h hbpos.ne'
    · exact h
  have h1 : (1 : ℝ) ≤ |(N : ℝ)| := by
    have : (1 : ℤ) ≤ |N| := Int.one_le_abs hNne
    exact_mod_cast this
  rw [← hcast, abs_mul, abs_of_pos hbpos] at h1
  rw [zpow_neg, inv_le_iff_one_le_mul₀ hbpos]
  linarith

theorem claimPQ_eq4_g_upper (pc : PCtx) (hb : 2 ≤ pc.b) (m : (Q2.activeP pc) → ℤ) (r j : ℕ) (Dl Nb : ℝ)
    (hD : ∀ τ : (Q2.activeP pc), τ.1.1 = r → τ.1.2.1 = j → Dl ≤ (τ.1.2.2 : ℝ))
    (hn : ∀ τ : (Q2.activeP pc), |(m τ : ℝ)| ≤ Nb) :
    |claimPQ_eq4_g pc m r j| ≤ (Q2.activeP pc).card * Nb * (pc.b : ℝ) ^ (-Dl) := by
  have hb1 : (1 : ℝ) ≤ pc.b := by
    have : (2 : ℝ) ≤ pc.b := by exact_mod_cast hb
    linarith
  unfold claimPQ_eq4_g
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hc : ∀ τ : (Q2.activeP pc), |(if τ.1.1 = r ∧ τ.1.2.1 = j then
      (m τ : ℝ) * (pc.b : ℝ) ^ (-τ.1.2.2) else 0)| ≤ Nb * (pc.b : ℝ) ^ (-Dl) := by
    intro τ
    have hNb : 0 ≤ Nb := le_trans (abs_nonneg _) (hn τ)
    have hpos : 0 ≤ (pc.b : ℝ) ^ (-Dl) := Real.rpow_nonneg (by linarith) _
    split_ifs with h
    · have hb0 : (0 : ℝ) < pc.b := by linarith
      rw [abs_mul, abs_of_pos (zpow_pos hb0 _)]
      apply mul_le_mul (hn τ) _ (zpow_pos hb0 _).le hNb
      rw [← Real.rpow_intCast]
      apply Real.rpow_le_rpow_of_exponent_le hb1
      push_cast
      linarith [hD τ h.1 h.2]
    · rw [abs_zero]; positivity
  refine (Finset.sum_le_sum fun τ _ => hc τ).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

/-- the label carrying a nonconstant mode, its monomial, and the coefficient there. -/
theorem claimPQ_eq4_pick (pc : PCtx) (hdc : 2 ≤ pc.d) (N : ℕ)
    (n : (Q2.activeP pc → ℤ) × (Q2.activeP pc → ℤ)) (hn : n ∈ claimPQ_eq4_S pc N)
    (hnz : ¬ claimPQ_eq4_zm2 pc n) (n' : (Q2.activeP pc → ℤ) × (Q2.activeP pc → ℤ)) :
    ∃ (vs : Fin 5 → ℕ) (m : (Q2.activeP pc) → ℤ) (r j : ℕ), m ∈ claimP_eq4_box N ∧
      claimPQ_eq4_g pc m r j ≠ 0 ∧ 2 ≤ r ∧ r + j ≤ pc.d ∧
      claimPQ_eq4_cc pc n n' vs = claimPQ_eq4_A pc m (r, j, pc.d - r - j) ∧
      (∏ i, ((claimPQ_eq4_bL pc i : ℝ) ^ (vs i))⁻¹) =
        (((pc.K : ℝ) ^ pc.d)⁻¹ * (((pc.xN : ℝ) ^ (pc.d - r - j))⁻¹ *
          ((((Q2.Mset pc).card : ℝ)) ^ r)⁻¹)) ∧
      (∀ i, vs i ≤ 3 * pc.d) ∧ vs ≠ 0 := by
  have hpick : ∀ m : (Q2.activeP pc) → ℤ, ¬ (Q2.zeroModeP pc) m →
      ∃ r j, claimPQ_eq4_g pc m r j ≠ 0 ∧ 2 ≤ r ∧ r + j ≤ pc.d := by
    intro m hm
    have : ∃ r j, claimPQ_eq4_g pc m r j ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hm (fun r j => hcon r j)
    obtain ⟨r, j, hrj⟩ := this
    obtain ⟨τ0, _, hτ0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrj
    have hc0 : τ0.1.1 = r ∧ τ0.1.2.1 = j := by
      by_contra h; exact hτ0 (if_neg h)
    have hmem := pc.base.claim_eq4_mem_slots (Finset.mem_filter.mp τ0.2).1
    rw [hc0.1, hc0.2] at hmem
    exact ⟨r, j, hrj, hmem.1, hmem.2⟩
  have hn12 := Finset.mem_product.mp hn
  by_cases h1 : (Q2.zeroModeP pc) n.1
  · have h2 : ¬ (Q2.zeroModeP pc) n.2 := fun h2 => hnz ⟨h1, h2⟩
    obtain ⟨r, j, hg, hr, hrj⟩ := hpick n.2 h2
    refine ⟨![0, pc.d, pc.d - r - j, r, 0], n.2, r, j, hn12.2, hg, hr, hrj,
      claimPQ_eq4_cc_v2 pc n n' r j hr hrj hdc, ?_, ?_, ?_⟩
    · rw [Fin.prod_univ_five]
      simp only [claimPQ_eq4_bL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, pow_zero,
        inv_one, one_mul, mul_one]
      ring
    · intro i; fin_cases i <;> simp <;> omega
    · intro h; have := congrFun h 1; simp at this; omega
  · obtain ⟨r, j, hg, hr, hrj⟩ := hpick n.1 h1
    refine ⟨![pc.d, 0, pc.d - r - j, r, 0], n.1, r, j, hn12.1, hg, hr, hrj,
      claimPQ_eq4_cc_v1 pc n n' r j hr hrj hdc, ?_, ?_, ?_⟩
    · rw [Fin.prod_univ_five]
      simp only [claimPQ_eq4_bL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, pow_zero,
        inv_one, one_mul, mul_one]
      ring
    · intro i; fin_cases i <;> simp <;> omega
    · intro h; have := congrFun h 0; simp at this; omega

/-! ## Scale contexts, separation, count -/

/-- the context at scale `(ν, K)` of a band family (as in `ForBandsP`). -/
def claimP_eq4_pc (b : ℕ) (P : ℤ[X]) (pp : PPrm) (bands : ℕ → ℕ → Bands) (ν K : ℕ) : PCtx :=
  ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩

/-- separation of the active exponents from both ends: `κν ≤ D ≤ (s + rμ + dt - κ)ν`. -/
def claimPQ_eq4_SepD (pc : PCtx) (κ : ℝ) : Prop :=
  ∀ τ ∈ (Q2.activeP pc), κ * pc.ν ≤ (τ.2.2 : ℝ) ∧
    (τ.2.2 : ℝ) ≤ ((pc.d : ℝ) - τ.1 - τ.2.1 + τ.1 * muQ + pc.d * pc.t - κ) * pc.ν

/-- SUB-LEMMA (PR l.32–35 + INT §4 ¶1): the rounded exponents inherit the two-sided separation
`c0` of their normalized values (pair targets `0` and `s + rμ + dt`), up to `O(1/ν)`, uniformly in
the admissible `K`. -/
theorem claimPQ_eq4_sepD (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 2 ≤ P.natDegree) (u : ℝ)
    (hu : 0 < u) (pp : PPrm) (hE : HaightOK P.natDegree pp.m pp.E) (c0 : ℝ) (hc0 : 0 < c0)
    (l' : ℕ) (ha : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ pp.a0 s ∧
      pp.a0 s ≤ 2 * lam P.natDegree ∧ SepOKPQ P.natDegree pp.m pp.E (pp.a0 s) c0 l' s)
    (hl : l' ≤ pp.k) (hk : 1 ≤ pp.k) (ν1 : ℕ) (bands : ℕ → ℕ → Bands)
    (hbands : ∀ ν, ν1 ≤ ν → ∀ K, Kok b u ν K →
      BandsOKP P (pp.at b ν K) ν (tv b ν K) (bands ν K)) :
    ∃ ν2 : ℕ, ∀ ν, ν2 ≤ ν → ∀ K, Kok b u ν K →
      claimPQ_eq4_SepD (claimP_eq4_pc b P pp bands ν K) (c0 / 2) := by
  have hd3 : (2 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
  have hlam0 : 0 < lam P.natDegree := by unfold lam; positivity
  have hm : 1 ≤ pp.m := hE.1
  set N0 : ℕ := ⌈2 * ((P.natDegree : ℝ) + 1) / c0⌉₊ with hN0
  refine ⟨max (max ν1 1) N0, fun ν hν K hK τ hτ => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνN : N0 ≤ ν := le_trans (le_max_right _ _) hν
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone (Kok_one_le hb hu hK) hK.2
  obtain ⟨ha1, ha2, hs⟩ := ha (tv b ν K) ht0 ht2
  set ct := (claimP_eq4_pc b P pp bands ν K).base with hct
  have hB : BandsOKP ct.P ct.pr ct.ν (tv b ν K) ct.bd := hbands ν hν1 K hK
  have hτs : τ ∈ ct.slots := (Finset.mem_filter.mp hτ).1
  have hact := (Finset.mem_filter.mp hτ).2
  have ha0 : 0 ≤ ct.pr.a0 := by
    show 0 ≤ pp.a0 (tv b ν K)
    linarith
  obtain ⟨hr2, hrj, l, hl0, hll, σ, hσ, hlo, hhi⟩ :=
    claimP_eq4_slot_near ct _ hB hνone ha0 hm (by show 1 ≤ P.natDegree; omega) hτs
  have hsep := hs pp.k hl τ.1 τ.2.1 hr2 hrj l hl0 hll σ hσ
  set t := tv b ν K with ht
  set v : ℝ := 2 * lam P.natDegree * l - τ.1 * pp.a0 t - 0.9 * τ.2.1
    - lam P.natDegree * σ / (pp.m : ℝ) ^ pp.k with hv
  have hνR : (ν : ℝ) ≥ 2 * ((P.natDegree : ℝ) + 1) / c0 := by
    have h1 : ((N0 : ℕ) : ℝ) ≤ ν := by exact_mod_cast hνN
    exact le_trans (Nat.le_ceil _) h1
  have hνc : 2 * ((P.natDegree : ℝ) + 1) ≤ c0 * ν := by
    rw [ge_iff_le, div_le_iff₀ hc0] at hνR; linarith
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
  change (ν : ℝ) * v ≤ τ.2.2 at hlo
  change (τ.2.2 : ℝ) ≤ (ν : ℝ) * v + ((P.natDegree : ℝ) + 1) at hhi
  change 0 < τ.2.2 ∧ (τ.2.2 : ℝ) < ((P.natDegree : ℝ) - τ.1 - τ.2.1 + τ.1 * muQ
    + P.natDegree * t) * ν at hact
  change c0 / 2 * ν ≤ (τ.2.2 : ℝ) ∧
    (τ.2.2 : ℝ) ≤ ((P.natDegree : ℝ) - τ.1 - τ.2.1 + τ.1 * muQ + P.natDegree * t
      - c0 / 2) * ν
  set Q : ℝ := (P.natDegree : ℝ) - τ.1 - τ.2.1 + τ.1 * muQ + P.natDegree * t with hQ
  have hD0 : (0 : ℝ) < τ.2.2 := by exact_mod_cast hact.1
  have hsep1 : c0 ≤ |v| := hsep.1
  have hsep2 : c0 ≤ |v - Q| := by
    have := hsep.2
    have e : v - Q = 2 * lam P.natDegree * l - τ.1 * pp.a0 t - 0.9 * τ.2.1
      - lam P.natDegree * σ / (pp.m : ℝ) ^ pp.k
      - ((P.natDegree : ℝ) - τ.1 - τ.2.1 + τ.1 * muQ + P.natDegree * t) := by
      rw [hv, hQ]
    rw [e]; exact this
  have hvpos : c0 ≤ v := by
    rcases le_abs'.mp hsep1 with h | h
    · exfalso
      have : (ν : ℝ) * v ≤ (ν : ℝ) * (-c0) := mul_le_mul_of_nonneg_left (by linarith) hν0
      nlinarith
    · exact h
  have hvQ : v ≤ Q - c0 := by
    rcases le_abs'.mp hsep2 with h | h
    · linarith
    · exfalso
      have : (ν : ℝ) * (Q + c0) ≤ (ν : ℝ) * v := mul_le_mul_of_nonneg_left (by linarith) hν0
      nlinarith [hact.2]
  constructor
  · have : (ν : ℝ) * c0 ≤ (ν : ℝ) * v := mul_le_mul_of_nonneg_left hvpos hν0
    nlinarith
  · have : (ν : ℝ) * v ≤ (ν : ℝ) * (Q - c0) := mul_le_mul_of_nonneg_left hvQ hν0
    nlinarith

/-- SUB-LEMMA (INT §4, "`β ≪_d 10^{-k}`"): the total tent exponent over the pair-active triples is
`O(10^{-k})`, uniformly in `ν` and the admissible `K`. -/
theorem claimPQ_eq4_count (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 2 ≤ P.natDegree) (u : ℝ)
    (hu : 0 < u) (m : ℕ) (E : Finset ℕ) (hE : HaightOK P.natDegree m E) (a0 : ℝ → ℝ)
    (ha : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ a0 s ∧ a0 s ≤ 2 * lam P.natDegree)
    (CP : ℕ) :
    ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ k : ℕ, 1 ≤ k → ∀ η1 χ : ℝ, ∀ ν1 : ℕ, ∀ bands : ℕ → ℕ → Bands,
      (∀ ν, ν1 ≤ ν → ∀ K, Kok b u ν K →
        BandsOKP P ((⟨m, E, a0, k, CP, η1, χ⟩ : PPrm).at b ν K) ν (tv b ν K) (bands ν K)) →
      ∃ ν2 : ℕ, ∀ ν, ν2 ≤ ν → ∀ K, Kok b u ν K →
        ∑ τ ∈ Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K),
          10 * ((τ.1 : ℝ) + τ.2.1) * (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K).base.Δ
          ≤ Cρ * (1 / 10 : ℝ) ^ k := by
  set d := P.natDegree with hdd
  have hd3 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam0 : 0 < lam d := by unfold lam; positivity
  have hm : 1 ≤ m := hE.1
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set M' := ((nfold E d).image (· % m)).card with hM'
  have hM'm : 10 * d * M' < m := hE.2.2.2.2
  set cL : ℕ := (Icc (0 : ℤ) (lmaxP d)).card with hcL
  set Cρ : ℝ := ((d : ℝ) + 1) ^ 2 * cL * ((d : ℝ) + 1) * ((d : ℝ) + 2) * (10 * d * (2 * lam d))
    with hCρ
  refine ⟨Cρ, by positivity, fun k hk η1 χ ν1 bands hbands => ⟨max ν1 1, fun ν hν K hK => ?_⟩⟩
  set ct := (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K).base with hct
  have hν1 : ν1 ≤ ν := le_trans (le_max_left _ _) hν
  have hνone : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hB : BandsOKP ct.P ct.pr ct.ν (tv b ν K) ct.bd := hbands ν hν1 K hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone (Kok_one_le hb hu hK) hK.2
  have ha0 : 0 ≤ ct.pr.a0 := by
    have := (ha (tv b ν K) ht0 ht2).1
    show 0 ≤ a0 (tv b ν K)
    linarith
  set mk : ℝ := (m : ℝ) ^ k with hmk
  have hmk0 : 0 < mk := by positivity
  set U : Finset ℕ := (range (d + 1)).biUnion (fun r => nfold (digitSet m E k) r) with hU
  set T : Finset (((ℕ × ℕ) × (ℤ × ℕ)) × ℕ) :=
    ((range (d + 1) ×ˢ range (d + 1)) ×ˢ (Icc (0 : ℤ) (lmaxP d) ×ˢ U)) ×ˢ range (d + 2) with hT
  set f : (((ℕ × ℕ) × (ℤ × ℕ)) × ℕ) → ℕ × ℕ × ℤ := fun q =>
    (q.1.1.1, q.1.1.2, ⌈(ν : ℝ) * (2 * lam d * q.1.2.1 - q.1.1.1 * ct.pr.a0 - 0.9 * q.1.1.2
      - lam d * q.1.2.2 / mk)⌉ + (q.2 : ℤ)) with hf
  have hsub : ct.slots ⊆ T.image f := by
    intro τ hτ
    obtain ⟨hr2, hrj, l, hl0, hll, σ, hσ, hlo, hhi⟩ :=
      claimP_eq4_slot_near ct _ hB hνone ha0 hm (by show 1 ≤ P.natDegree; omega) hτ
    have hrj' : τ.1 + τ.2.1 ≤ d := hrj
    set x : ℝ := (ν : ℝ) * (2 * lam d * l - τ.1 * ct.pr.a0 - 0.9 * τ.2.1 - lam d * σ / mk) with hx
    have hlo' : x ≤ τ.2.2 := hlo
    have hhi' : (τ.2.2 : ℝ) ≤ x + ((d : ℝ) + 1) := hhi
    set c := ⌈x⌉ with hc
    have hc1 : c ≤ τ.2.2 := Int.ceil_le.mpr hlo'
    have hc2 : τ.2.2 - c ≤ d + 1 := by
      have h1 : x ≤ (c : ℝ) := Int.le_ceil x
      have h2 : ((τ.2.2 - c : ℤ) : ℝ) ≤ ((d + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h2
    rw [Finset.mem_image]
    refine ⟨(((τ.1, τ.2.1), (l, σ)), (τ.2.2 - c).toNat), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (show τ.1 < d + 1 by omega),
          Finset.mem_range.mpr (show τ.2.1 < d + 1 by omega)⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hl0, hll⟩,
          Finset.mem_biUnion.mpr ⟨τ.1, Finset.mem_range.mpr (by omega), hσ⟩⟩⟩,
        Finset.mem_range.mpr (show (τ.2.2 - c).toNat < d + 2 by omega)⟩
    · simp only [hf]
      rw [Int.toNat_of_nonneg (by omega)]
      ext
      · rfl
      · rfl
      · simp only [← hc]; ring
  have hcardT : (T.card : ℝ) ≤ ((d : ℝ) + 1) ^ 2 * cL * (((d : ℝ) + 1) * ((d : ℝ) * M') ^ k)
      * ((d : ℝ) + 2) := by
    have hUc : (U.card : ℝ) ≤ ((d : ℝ) + 1) * ((d : ℝ) * M') ^ k := by
      have h1 : U.card ≤ ∑ r ∈ range (d + 1), (nfold (digitSet m E k) r).card :=
        Finset.card_biUnion_le
      have h2 : ∀ r ∈ range (d + 1), (nfold (digitSet m E k) r).card ≤ (d * M') ^ k := by
        intro r hr
        exact nfold_digitSet_card_le m d r k hm (by omega) E hE.2.1 hE.2.2.1
          (by have := Finset.mem_range.mp hr; omega)
      have h3 := h1.trans (Finset.sum_le_sum h2)
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h3
      have : ((U.card : ℕ) : ℝ) ≤ ((d + 1) * (d * M') ^ k : ℕ) := by exact_mod_cast h3
      push_cast at this; exact this
    rw [hT, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_range, Finset.card_range]
    push_cast
    rw [← hcL]
    have : (0 : ℝ) ≤ cL := Nat.cast_nonneg _
    have : ((d : ℝ) + 1) * ((d : ℝ) + 1) = ((d : ℝ) + 1) ^ 2 := by ring
    calc ((d : ℝ) + 1) * ((d : ℝ) + 1) * ((cL : ℝ) * (U.card : ℝ)) * ((d : ℝ) + 2)
        ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) * ((cL : ℝ) * (((d : ℝ) + 1) * ((d : ℝ) * M') ^ k))
          * ((d : ℝ) + 2) := by gcongr
      _ = _ := by ring
  have hcardA : ((Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K)).card : ℝ) ≤ T.card := by
    have : (Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K)).card ≤ T.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans
        ((Finset.card_le_card hsub).trans Finset.card_image_le)
    exact_mod_cast this
  have hΔ : ct.Δ = 2 * lam d / mk := rfl
  have hterm : ∀ τ ∈ Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K), 10 * ((τ.1 : ℝ) + τ.2.1) * ct.Δ ≤ 10 * d * (2 * lam d / mk) := by
    intro τ hτ
    have := (ct.claim_eq4_mem_slots (Finset.mem_filter.mp hτ).1).2
    have h : (τ.1 : ℝ) + τ.2.1 ≤ d := by exact_mod_cast this
    rw [hΔ]
    have : 0 ≤ 2 * lam d / mk := by positivity
    nlinarith
  calc ∑ τ ∈ Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K), 10 * ((τ.1 : ℝ) + τ.2.1) * ct.Δ
      ≤ ∑ τ ∈ Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K), 10 * (d : ℝ) * (2 * lam d / mk) := Finset.sum_le_sum hterm
    _ = ((Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K)).card : ℝ) * (10 * d * (2 * lam d / mk)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((d : ℝ) + 1) ^ 2 * cL * (((d : ℝ) + 1) * ((d : ℝ) * M') ^ k) * ((d : ℝ) + 2))
          * (10 * d * (2 * lam d / mk)) := by
        gcongr
        exact hcardA.trans hcardT
    _ = Cρ * (((d : ℝ) * M') ^ k / mk) := by rw [hCρ]; field_simp
    _ ≤ Cρ * (1 / 10 : ℝ) ^ k := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hmk, ← div_pow]
        apply pow_le_pow_left₀ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        have : ((10 * d * M' : ℕ) : ℝ) < m := by exact_mod_cast hM'm
        push_cast at this
        linarith


set_option maxHeartbeats 8000000 in
/-- the mode estimate at one scale (INT `claim_eq4_mode_ct` with the box `(k₁, k₂, x, M, M')`). -/
theorem claimPQ_eq4_mode_pc (pc : PCtx) (hbc : 2 ≤ pc.b) (hdc : 2 ≤ pc.d)
    (hlead : 0 < pc.P.leadingCoeff) (hK1 : 1 ≤ pc.K) (hKt : ((pc.K : ℝ)) = pc.Xr ^ pc.t)
    (κ : ℝ) (hκ : 0 < κ) (u : ℝ) (hu : 0 < u) (hKu : pc.Xr ^ u ≤ pc.K) (C0 Kx : ℝ) (hC0 : 0 < C0)
    (hKx : 0 < Kx)
    (IB : ∀ (L : Fin 5 → ℕ) (a : Fin 5 → ℤ) (T : ℝ) (c : (Fin 5 → ℕ) → ℝ),
      2 ≤ T → (∀ i, C0 * T ^ Kx ≤ L i) → (∀ i, |(a i : ℝ)| ≤ 2 * L i) →
      (∏ i, (L i : ℝ)) / T ≤
        ‖∑ x ∈ Fintype.piFinset (fun i => Finset.Ico (a i) (a i + L i)),
            Spec.e (∑ v ∈ Fintype.piFinset (fun _ : Fin 5 => Finset.range (3 * pc.d + 1)),
              c v * ∏ i, ((x i : ℝ)) ^ (v i))‖ →
      ∀ v : Fin 5 → ℕ, (∀ i, v i ≤ 3 * pc.d) → v ≠ 0 →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C0 * T ^ Kx ∧
          dist1 (q * c v) ≤ C0 * T ^ Kx * ∏ i, ((L i : ℝ) ^ (v i))⁻¹)
    (A : ℕ) (hcardA : (Q2.activeP pc).card ≤ A) (hsep : claimPQ_eq4_SepD pc κ)
    (ha : 2 ≤ pc.Xr ^ (min (min κ (muQ)) u / 4 / Kx))
    (hb' : 2 * C0 + 3 ≤ pc.Xr ^ (3 * muQ / 4))
    (hc' : 2 * C0 * A * (2 ^ pc.d * (pc.P.leadingCoeff : ℝ)) + 1 ≤ pc.Xr ^ (κ / 2))
    (hd' : C0 * 2 ^ pc.d + 1 ≤ pc.Xr ^ (3 * κ / 4))
    (he' : C0 ≤ pc.Xr ^ (3 * u / 4))
    (n : (Q2.activeP pc → ℤ) × (Q2.activeP pc → ℤ)) (hn : n ∈ claimPQ_eq4_S pc ⌊pc.Xr ^ (κ / 4)⌋₊)
    (hnz : ¬ claimPQ_eq4_zm2 pc n) (n' : (Q2.activeP pc → ℤ) × (Q2.activeP pc → ℤ)) :
    ‖(((claimP_eq4_Xi pc).card : ℂ))⁻¹ * (((Q2.Mset pc).card : ℂ) ^ 2)⁻¹ *
      ∑ ξ ∈ claimP_eq4_Xi pc, ∑ m ∈ (Q2.Mset pc), ∑ m' ∈ (Q2.Mset pc),
        Spec.e (claimPQ_eq4_Phi pc n ξ m - claimPQ_eq4_Phi pc n' ξ m')‖
      ≤ pc.Xr ^ (-(min (min κ (muQ)) u / 4 / Kx)) := by
  set d := pc.d with hdd
  have hd3' : 2 ≤ d := hdc
  have hd3 : (2 : ℝ) ≤ d := by exact_mod_cast hd3'
  have hμ : 0 < muQ := by unfold muQ; norm_num
  have hμ1 : muQ ≤ 1 := by
    unfold muQ; norm_num
  set m4 : ℝ := min (min κ (muQ)) u / 4 with hm4
  have hm40 : 0 < m4 := by positivity
  have hm4κ : m4 ≤ κ / 4 := by
    rw [hm4]; linarith [min_le_left (min κ (muQ)) u, min_le_left κ (muQ)]
  have hm4μ : m4 ≤ muQ / 4 := by
    rw [hm4]; linarith [min_le_left (min κ (muQ)) u, min_le_right κ (muQ)]
  have hm4u : m4 ≤ u / 4 := by rw [hm4]; linarith [min_le_right (min κ (muQ)) u]
  have hlead' : (0 : ℝ) < (pc.P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  set Bd : ℝ := 2 ^ d * (pc.P.leadingCoeff : ℝ) with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  set X := pc.Xr with hXdef
  have hXb : X = (pc.b : ℝ) ^ pc.ν := rfl
  have hX1 : 1 ≤ X := pc.base.claim_eq4_Xr_ge_one hbc
  have hX0 : 0 < X := by linarith
  have hdP : pc.P.natDegree = d := rfl
  -- the monomial
  obtain ⟨vs, m, r, j, hmbox, hgne, hr2, hrj0, hccv, hprodv, hvs, hvs0⟩ :=
    claimPQ_eq4_pick pc hdc ⌊X ^ (κ / 4)⌋₊ n hn hnz n'
  set s := d - r - j with hs
  have hsR : (s : ℝ) = (d : ℝ) - r - j := by
    rw [hs, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  set θ := claimPQ_eq4_A pc m (r, j, s) with hθ
  have hθe : θ = claimPQ_eq4_g pc m r j * ((d.choose (r + j) : ℕ) : ℝ) *
      (pc.P.leadingCoeff : ℝ) := by
    rw [hθ, claimPQ_eq4_A]
    simp only
    have e : s + (r + j) = d := by omega
    rw [e, Polynomial.leadingCoeff, hdP]
    ring
  have hch1 : (1 : ℝ) ≤ ((d.choose (r + j) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hrj0).ne'
  have hch2 : ((d.choose (r + j) : ℕ) : ℝ) ≤ 2 ^ d := by
    exact_mod_cast Nat.choose_le_two_pow d (r + j)
  have hlead1 : (1 : ℝ) ≤ (pc.P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  set t := pc.t with ht
  -- lower bound for |g|
  set Dm : ℤ := ⌊((s : ℝ) + r * muQ + d * t - κ) * pc.ν⌋ with hDm
  have hDle : ∀ τ : (Q2.activeP pc), τ.1.1 = r → τ.1.2.1 = j → τ.1.2.2 ≤ Dm := by
    intro τ h1 h2
    have := (hsep τ.1 τ.2).2
    rw [h1, h2] at this
    apply Int.le_floor.mpr
    have e : ((pc.d : ℝ) - r - j + r * muQ + pc.d * pc.t - κ) =
        ((s : ℝ) + r * muQ + d * t - κ) := by rw [hsR]
    rw [e] at this
    exact_mod_cast this
  have hglow := claimPQ_eq4_g_lower pc hbc m r j Dm hDle hgne
  have hb1 : (1 : ℝ) ≤ pc.b := by exact_mod_cast (by omega : 1 ≤ pc.b)
  have hbDm : X ^ (-((s : ℝ) + r * muQ + d * t - κ)) ≤ (pc.b : ℝ) ^ (-Dm) := by
    rw [hXb, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0:ℝ) ≤ pc.b), ← Real.rpow_intCast]
    apply Real.rpow_le_rpow_of_exponent_le hb1
    have := Int.floor_le (((s : ℝ) + r * muQ + d * t - κ) * pc.ν)
    push_cast
    linarith
  have hθlow : X ^ (-((s : ℝ) + r * muQ + d * t - κ)) ≤ |θ| := by
    rw [hθe, abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < ((d.choose (r + j) : ℕ) : ℝ)),
      abs_of_pos hlead']
    calc X ^ (-((s : ℝ) + r * muQ + d * t - κ)) ≤ |claimPQ_eq4_g pc m r j| := hbDm.trans hglow
      _ ≤ |claimPQ_eq4_g pc m r j| * ((d.choose (r + j) : ℕ) : ℝ) * (pc.P.leadingCoeff : ℝ) := by
        have h := abs_nonneg (claimPQ_eq4_g pc m r j)
        nlinarith [mul_le_mul hch1 hlead1 zero_le_one (by linarith)]
  -- upper bound for |g|
  set N := ⌊X ^ (κ / 4)⌋₊ with hN
  have hnb : ∀ τ : (Q2.activeP pc), |(m τ : ℝ)| ≤ X ^ (κ / 4) := by
    intro τ
    have h := claimP_eq4_mem_box hmbox τ
    have h' : |m τ| ≤ (N : ℤ) := abs_le.mpr ⟨h.1, h.2⟩
    have h'' : |(m τ : ℝ)| ≤ (N : ℝ) := by exact_mod_cast h'
    exact h''.trans (Nat.floor_le (Real.rpow_nonneg hX0.le _))
  have hgup := claimPQ_eq4_g_upper pc hbc m r j (κ * pc.ν) (X ^ (κ / 4))
    (fun τ h1 h2 => (hsep τ.1 τ.2).1) hnb
  have hbκ : (pc.b : ℝ) ^ (-(κ * pc.ν)) = X ^ (-κ) := by
    rw [hXb, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0:ℝ) ≤ pc.b)]; ring_nf
  rw [hbκ] at hgup
  have hcardR : ((Q2.activeP pc).card : ℝ) ≤ A := by exact_mod_cast hcardA
  have hθup : |θ| ≤ A * X ^ (κ / 4) * X ^ (-κ) * Bd := by
    rw [hθe, abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < ((d.choose (r + j) : ℕ) : ℝ)),
      abs_of_pos hlead', hBd]
    have h1 : |claimPQ_eq4_g pc m r j| ≤ A * X ^ (κ / 4) * X ^ (-κ) :=
      hgup.trans (by gcongr)
    have h0 := abs_nonneg (claimPQ_eq4_g pc m r j)
    calc |claimPQ_eq4_g pc m r j| * ((d.choose (r + j) : ℕ) : ℝ) * (pc.P.leadingCoeff : ℝ)
        ≤ (A * X ^ (κ / 4) * X ^ (-κ)) * 2 ^ d * (pc.P.leadingCoeff : ℝ) := by gcongr
      _ = _ := by ring
  -- the box data
  set y := X ^ muQ with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hX1 hμ.le
  have hyb : 2 * C0 + 3 ≤ X ^ (3 * muQ / 4) := hb'
  have hy34 : X ^ (3 * muQ / 4) ≤ y := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  set L1 := (Q2.Mset pc).card with hL1
  have hMd : pc.base.d = d := rfl
  have hMX : pc.base.Xr = X := rfl
  have hL1y' : y - 1 ≤ (L1 : ℝ) := by
    rw [hL1]
    unfold Q2.Mset H4.IntQ.C2.Mset
    rw [Nat.card_Icc]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ pc.base.Xr ^ muQ by
      rw [hMX]; positivity)
    have hfloor := Nat.lt_floor_add_one (2 * pc.base.Xr ^ muQ)
    have hle : ⌈pc.base.Xr ^ muQ⌉₊ ≤ ⌊2 * pc.base.Xr ^ muQ⌋₊ + 1 := by
      have := claimPQ_eq4_Mset_nonempty pc.base hbc
      unfold H4.IntQ.C2.Mset at this
      rw [Finset.nonempty_Icc] at this; omega
    rw [Nat.cast_sub hle]
    push_cast
    have : pc.base.Xr ^ muQ = y := rfl
    rw [this] at hceil hfloor ⊢
    linarith
  have hy3 : 3 ≤ y := by linarith
  have hL1y : y / 2 ≤ (L1 : ℝ) := by linarith
  set p0 := claimPQ_eq4_p0 pc with hp0
  have hp0L : (p0 : ℝ) ≤ 2 * L1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
    have e : (p0 : ℝ) = (⌈y⌉₊ : ℝ) := rfl
    linarith
  -- T
  set T := X ^ (m4 / Kx) with hT
  have hT2 : 2 ≤ T := ha
  have hTK : T ^ Kx = X ^ m4 := by
    rw [hT, ← Real.rpow_mul hX0.le, div_mul_cancel₀ _ hKx.ne']
  have hXm4 : X ^ m4 ≤ X ^ (muQ / 4) := Real.rpow_le_rpow_of_exponent_le hX1 hm4μ
  have hCTy : C0 * T ^ Kx ≤ y / 2 := by
    rw [hTK]
    have e : y = X ^ (muQ / 4) * X ^ (3 * muQ / 4) := by
      rw [hy, ← Real.rpow_add hX0]; ring_nf
    have hq : 0 ≤ X ^ (muQ / 4) := Real.rpow_nonneg hX0.le _
    nlinarith
  have hyX : y ≤ X := by
    calc y = X ^ muQ := rfl
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hμ1
      _ = X := Real.rpow_one X
  have hXn : X ≤ (pc.xN : ℝ) := by
    have : X = (pc.Xn : ℝ) := by rw [hXb]; unfold PCtx.Xn; push_cast; rfl
    rw [this]; unfold PCtx.xN; push_cast
    have : (2 : ℝ) ≤ pc.b := by exact_mod_cast hbc
    have : (0 : ℝ) ≤ pc.Xn := Nat.cast_nonneg _
    nlinarith
  have hCTK : C0 * T ^ Kx ≤ pc.K := by
    rw [hTK]
    have h1 : X ^ m4 ≤ X ^ (u / 4) := Real.rpow_le_rpow_of_exponent_le hX1 hm4u
    have e : X ^ u = X ^ (3 * u / 4) * X ^ (u / 4) := by
      rw [← Real.rpow_add hX0]; ring_nf
    have h2 : 0 ≤ X ^ m4 := Real.rpow_nonneg hX0.le _
    have h3 : C0 * X ^ m4 ≤ X ^ (3 * u / 4) * X ^ (u / 4) :=
      mul_le_mul he' h1 h2 (Real.rpow_nonneg hX0.le _)
    linarith
  have hCTL1 : C0 * T ^ Kx ≤ L1 := by linarith
  have hCTL0 : C0 * T ^ Kx ≤ (pc.xN : ℝ) := by linarith
  -- the contradiction
  by_contra hcon
  push_neg at hcon
  set S := ∑ ξ ∈ claimP_eq4_Xi pc, ∑ m ∈ (Q2.Mset pc), ∑ m' ∈ (Q2.Mset pc),
        Spec.e (claimPQ_eq4_Phi pc n ξ m - claimPQ_eq4_Phi pc n' ξ m') with hSdef
  have hL1pos : (0 : ℝ) < L1 := by linarith
  have hKpos : (0 : ℝ) < pc.K := by exact_mod_cast hK1
  have hxNpos : (0 : ℝ) < pc.xN := by linarith
  have hcardXi : ((claimP_eq4_Xi pc).card : ℝ) = (pc.K : ℝ) * ((pc.K : ℝ) * (pc.xN : ℝ)) := by
    unfold claimP_eq4_Xi
    rw [Finset.card_product, Finset.card_product, claimP_eq4_kbox_card, Finset.card_range]
    push_cast; ring
  have hnormS : ‖(((claimP_eq4_Xi pc).card : ℂ))⁻¹ * ((L1 : ℂ) ^ 2)⁻¹ * S‖
      = ‖S‖ / (((claimP_eq4_Xi pc).card : ℝ) * (L1 : ℝ) ^ 2) := by
    rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast]
    field_simp
  rw [hnormS, lt_div_iff₀ (by rw [hcardXi]; positivity)] at hcon
  have hS : (∏ i, ((claimPQ_eq4_bL pc i : ℕ) : ℝ)) / T ≤ ‖S‖ := by
    rw [Fin.prod_univ_five]
    simp only [claimPQ_eq4_bL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    have hTi : T⁻¹ = X ^ (-(m4 / Kx)) := by rw [hT, Real.rpow_neg hX0.le]
    rw [div_eq_mul_inv, hTi]
    rw [hcardXi] at hcon
    nlinarith
  rw [hSdef, claimPQ_eq4_box5 pc n n'] at hS
  obtain ⟨q, hq1, hqb, hqd⟩ := IB (claimPQ_eq4_bL pc) (claimPQ_eq4_ba pc) T (claimPQ_eq4_cc pc n n')
    hT2
    (by intro i; fin_cases i <;> simp [claimPQ_eq4_bL] <;> linarith)
    (by
      intro i; fin_cases i <;> simp [claimPQ_eq4_ba, claimPQ_eq4_bL] <;> first | linarith | exact hp0L)
    hS vs hvs hvs0
  rw [hccv, hprodv] at hqd
  -- |q θ| ≤ 1/2
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqθ : |(q : ℝ) * θ| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < q)]
    have hqb' : (q : ℝ) ≤ C0 * X ^ (κ / 4) := by
      rw [hTK] at hqb
      exact hqb.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX1 hm4κ) hC0.le)
    have hprod : X ^ (κ / 4) * (X ^ (κ / 4) * X ^ (-κ)) = (X ^ (κ / 2))⁻¹ := by
      rw [← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_neg hX0.le]; ring_nf
    have hc2 := hc'
    have hxk : 0 < X ^ (κ / 2) := Real.rpow_pos_of_pos hX0 _
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    calc (q : ℝ) * |θ| ≤ (C0 * X ^ (κ / 4)) * (A * X ^ (κ / 4) * X ^ (-κ) * Bd) :=
          mul_le_mul hqb' hθup (abs_nonneg _) (by positivity)
      _ = C0 * A * Bd * (X ^ (κ / 4) * (X ^ (κ / 4) * X ^ (-κ))) := by ring
      _ = C0 * A * Bd / X ^ (κ / 2) := by rw [hprod]; ring
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hxk (by norm_num)]
          nlinarith [mul_nonneg (mul_nonneg hC0.le hA0) hBd0]
  have hqd2 : |(q : ℝ) * θ| ≤ C0 * T ^ Kx * (((pc.K : ℝ) ^ d)⁻¹ * (((pc.xN : ℝ) ^ s)⁻¹ *
      ((L1 : ℝ) ^ r)⁻¹)) := by
    have h := ib_dist1_eq_abs ((q : ℝ) * θ) hqθ
    rw [← h]
    exact hqd
  have hθq : |θ| ≤ |(q : ℝ) * θ| := by
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < q)]
    nlinarith [abs_nonneg θ]
  have hnum := claim_eq4_numeric X (pc.xN : ℝ) (L1 : ℝ) C0 κ (muQ) (T ^ Kx) s r hX1 hXn
    hL1y hC0.le (by
      have h2r : (2 : ℝ) ^ r ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
      have := hd'
      nlinarith [hC0.le])
    (by rw [hTK]; exact Real.rpow_le_rpow_of_exponent_le hX1 hm4κ)
    (by rw [hTK]; positivity)
  have hKd : ((pc.K : ℝ) ^ d)⁻¹ = X ^ (-(d * t)) := by
    rw [hKt, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le, Real.rpow_neg hX0.le, mul_comm]
  have hfin : C0 * T ^ Kx * (((pc.K : ℝ) ^ d)⁻¹ * (((pc.xN : ℝ) ^ s)⁻¹ * ((L1 : ℝ) ^ r)⁻¹))
      < X ^ (-((s : ℝ) + r * muQ + d * t - κ)) := by
    have e1 : C0 * T ^ Kx * (((pc.K : ℝ) ^ d)⁻¹ * (((pc.xN : ℝ) ^ s)⁻¹ * ((L1 : ℝ) ^ r)⁻¹))
        = (C0 * T ^ Kx * (((pc.xN : ℝ) ^ s)⁻¹ * ((L1 : ℝ) ^ r)⁻¹)) * X ^ (-(d * t)) := by
      rw [← hKd]; ring
    have e2 : X ^ (-((s : ℝ) + r * muQ + d * t - κ)) =
        X ^ (-((s : ℝ) + r * muQ - κ)) * X ^ (-(d * t)) := by
      rw [← Real.rpow_add hX0]; ring_nf
    rw [e1, e2]
    exact mul_lt_mul_of_pos_right hnum (Real.rpow_pos_of_pos hX0 _)
  linarith [hθlow, hθq, hqd2, hfin]

set_option maxHeartbeats 4000000 in
/-- SUB-LEMMA (PR l.38–42, INT §4 ¶2: the mode estimate via (3) = `H4.inverse_box` on the box
`(x, M, M', k₁, k₂)`): a pair mode in the truncated box that is not a zero mode for both labels
has a fixed power saving; the coefficient of `M^r k_i^d x^s` is `C(d, r+j) lc(P) g_{rj}(n_i)`. -/
theorem claimPQ_eq4_mode (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 2 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (u : ℝ) (hu : 0 < u) (κ : ℝ) (hκ : 0 < κ) :
    ∃ κ' : ℝ, 0 < κ' ∧ ∀ (pp : PPrm) (bands : ℕ → ℕ → Bands) (A ν1 : ℕ),
      (∀ ν, ν1 ≤ ν → ∀ K, Kok b u ν K →
        (Q2.activeP (claimP_eq4_pc b P pp bands ν K)).card ≤ A ∧
        claimPQ_eq4_SepD (claimP_eq4_pc b P pp bands ν K) κ) →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        claimPQ_eq4_ModeBd (claimP_eq4_pc b P pp bands ν K)
          ⌊(claimP_eq4_pc b P pp bands ν K).Xr ^ (κ / 4)⌋₊
          ((claimP_eq4_pc b P pp bands ν K).Xr ^ (-κ')) := by
  obtain ⟨C0, Kx, hC0, hKx, IB⟩ := inverse_box 5 (3 * P.natDegree) 2 (by norm_num)
  have hd3 : (2 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
  have hμ : 0 < muQ := by unfold muQ; norm_num
  set m4 : ℝ := min (min κ (muQ)) u / 4 with hm4
  have hm40 : 0 < m4 := by positivity
  refine ⟨m4 / Kx, by positivity, ?_⟩
  intro pp bands A ν1 hyp
  have hlead' : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  obtain ⟨νa, ha⟩ := claim_eq4_eventually_large b hb (m4 / Kx) 2 (by positivity)
  obtain ⟨νb, hb'⟩ := claim_eq4_eventually_large b hb (3 * muQ / 4) (2 * C0 + 3)
    (by positivity)
  obtain ⟨νc, hc'⟩ := claim_eq4_eventually_large b hb (κ / 2)
    (2 * C0 * A * (2 ^ P.natDegree * (P.leadingCoeff : ℝ)) + 1) (by positivity)
  obtain ⟨νd, hd'⟩ := claim_eq4_eventually_large b hb (3 * κ / 4) (C0 * 2 ^ P.natDegree + 1)
    (by positivity)
  obtain ⟨νe, he'⟩ := claim_eq4_eventually_large b hb (3 * u / 4) C0 (by positivity)
  refine ⟨max (max ν1 (max νa 1)) (max (max νb νc) (max νd νe)), fun ν hν K hK => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνa : νa ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνb : νb ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνc : νc ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνd : νd ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνe : νe ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  obtain ⟨hcardA, hsep⟩ := hyp ν hν1 K hK
  intro n hn hnz n'
  let pc := claimP_eq4_pc b P pp bands ν K
  have hK1 : 1 ≤ pc.K := Kok_one_le hb hu hK
  have hX2 : (2 : ℝ) ≤ (b : ℝ) ^ ν := by
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    calc (2 : ℝ) ≤ b := hb2
      _ = (b : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (b : ℝ) ^ ν := pow_le_pow_right₀ (by linarith) hνone
  have hKt : ((pc.K : ℝ)) = pc.Xr ^ pc.t := by
    show (K : ℝ) = ((b : ℝ) ^ ν) ^ (Real.logb ((b : ℝ) ^ ν) K)
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
    rw [Real.rpow_logb (by linarith) (by linarith) hK0]
  have hKu : pc.Xr ^ u ≤ pc.K := hK.1
  exact claimPQ_eq4_mode_pc pc hb hd hlead hK1 hKt κ hκ u hu hKu C0 Kx hC0 hKx IB A hcardA hsep
    (ha ν hνa) (hb' ν hνb) (hc' ν hνc) (hd' ν hνd) (he' ν hνe) n hn hnz n'

/-! ## Assembly -/

theorem claimPQ_eq4_mass_le (pc : PCtx) (hb : 2 ≤ pc.b) (w : ℝ) (hw : 1 ≤ w) :
    claimP_eq4_mass (claimPQ_eq4_sg pc w)
      ≤ pc.Xr ^ (∑ τ ∈ (Q2.activeP pc), 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ) := by
  have hX0 : 0 < pc.Xr := by
    unfold PCtx.Xr; have : (0 : ℝ) < pc.b := by exact_mod_cast (by omega : 0 < pc.b)
    positivity
  rw [Real.rpow_sum_of_pos hX0, ← Finset.prod_coe_sort (Q2.activeP pc)]
  unfold claimP_eq4_mass claimPQ_eq4_sg
  apply Finset.prod_le_prod₀
  · intro τ _
    exact (inv_pos.mpr (mul_pos (by linarith) (pc.base.claim_eq4_sig_pos hb τ.1))).le
  · intro τ _
    have hs := pc.base.claim_eq4_sig_pos hb τ.1
    calc (w * pc.base.sig τ.1)⁻¹ ≤ (pc.base.sig τ.1)⁻¹ :=
          inv_anti₀ hs (le_mul_of_one_le_left hs.le hw)
      _ = _ := by
          unfold Ctx.sig
          rw [Real.rpow_neg (by unfold Ctx.Xr; positivity), inv_inv]
          rfl

/-- PR l.38–42 / INT (4) for the pair. -/
theorem claimPQ_eq4_holds : claimPQ_eq4 := by
  intro b hb P hd2 hlead γ hγ D u hu
  have hd : 2 ≤ P.natDegree := hd2.ge
  intro m E hE a0 c0 l' ha hc0 CP hCP
  have ha12 : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ a0 s ∧ a0 s ≤ 2 * lam P.natDegree :=
    fun s h0 h2 => ⟨(ha s h0 h2).1, (ha s h0 h2).2.1⟩
  obtain ⟨κ', hκ', Hmode⟩ := claimPQ_eq4_mode b hb P hd hlead u hu (c0 / 2) (by positivity)
  obtain ⟨Cρ, hCρ, Hcount⟩ := claimPQ_eq4_count b hb P hd u hu m E hE a0 ha12 CP
  have hζ0 : 0 < c0 / 2 / 4 := by positivity
  set mn : ℝ := min κ' (c0 / 2 / 4) with hmn
  have hmn0 : 0 < mn := lt_min hκ' hζ0
  have hmn1 : mn ≤ κ' := min_le_left _ _
  have hmn2 : mn ≤ c0 / 2 / 4 := min_le_right _ _
  obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one (show 0 < mn / 16 / (Cρ + 1) by positivity)
    (show (1 / 10 : ℝ) < 1 by norm_num)
  refine ⟨max k1 1, fun k hk hl => ⟨1, one_pos, fun η1 _ _ => ⟨1, one_pos, fun χ _ _ => ?_⟩⟩⟩
  intro ν1 bands hbands
  have hk1' : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hρk : Cρ * (1 / 10 : ℝ) ^ k ≤ mn / 16 := by
    have h1 : (1 / 10 : ℝ) ^ k ≤ (1 / 10) ^ k1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_left _ _) hk)
    have h2 : (1 / 10 : ℝ) ^ k1 * (Cρ + 1) < mn / 16 := by
      rwa [lt_div_iff₀ (by positivity)] at hk1
    have h3 : (0 : ℝ) ≤ (1 / 10) ^ k := by positivity
    nlinarith
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  obtain ⟨ν2, hcnt⟩ := Hcount k hk1' η1 χ ν1 bands hbands
  obtain ⟨ν3, hsep⟩ := claimPQ_eq4_sepD b hb P hd u hu pp hE c0 hc0 l' ha hl hk1' ν1 bands hbands
  have hm1 : 1 ≤ m := hE.1
  have hlam0 : 0 < lam P.natDegree := by
    unfold lam; have : (2 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
    positivity
  set Δ0 : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔ0def
  have hΔ0 : 0 < Δ0 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    positivity
  have hΔpc : ∀ ν K, (claimP_eq4_pc b P pp bands ν K).base.Δ = Δ0 := fun ν K => rfl
  set A : ℕ := ⌈Cρ / (20 * Δ0)⌉₊ with hA
  have hcard : ∀ ν, max ν2 ν3 ≤ ν → ∀ K, Kok b u ν K →
      (Q2.activeP (claimP_eq4_pc b P pp bands ν K)).card ≤ A := by
    intro ν hν K hK
    have hsum := hcnt ν (le_trans (le_max_left _ _) hν) K hK
    set pc := claimP_eq4_pc b P pp bands ν K
    have hlow := Finset.card_nsmul_le_sum (Q2.activeP pc)
      (fun τ => 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ) (20 * Δ0) (fun τ hτ => by
        have := (pc.base.claim_eq4_mem_slots (Finset.mem_filter.mp hτ).1).1
        have h2 : (2 : ℝ) ≤ τ.1 := by exact_mod_cast this
        have h3 : (0 : ℝ) ≤ τ.2.1 := Nat.cast_nonneg _
        show 20 * Δ0 ≤ 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ
        rw [hΔpc]; nlinarith)
    rw [nsmul_eq_mul] at hlow
    have hp : (1 / 10 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc : ((Q2.activeP pc).card : ℝ) ≤ Cρ / (20 * Δ0) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast hc.trans (Nat.le_ceil _)
  obtain ⟨ν4, Hm⟩ := Hmode pp bands A (max ν2 ν3)
    (fun ν hν K hK => ⟨hcard ν hν K hK, hsep ν (le_trans (le_max_right _ _) hν) K hK⟩)
  -- smallness of the tent widths
  set q : ℝ := (b : ℝ) ^ (-(20 * Δ0)) with hq
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by linarith) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb1 (by linarith)
  obtain ⟨ν5, hν5⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 8 by norm_num) hq1
  refine ⟨mn / 2, by positivity, 2 * 1 + 32 * (A : ℝ) ^ 2, by positivity,
    max (max ν4 (max ν2 ν3)) ν5, fun ν hν K hK => ?_⟩
  have hν4 : ν4 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν23 : max ν2 ν3 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν5' : ν5 ≤ ν := le_trans (le_max_right _ _) hν
  set pc := claimP_eq4_pc b P pp bands ν K with hpc
  change (∀ w ∈ ({1, 4} : Finset ℝ),
      ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ *
        ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ((((Q2.Mset pc).card : ℝ))⁻¹ * ∑ M ∈ (Q2.Mset pc), Q2.W pc w x M k1 k2 - Q2.Z pc w) ^ 2
        ≤ (2 * 1 + 32 * (A : ℝ) ^ 2) * pc.Xr ^ (-(mn / 2))) ∧ Q2.Z pc 4 ≤ Q2.Z pc 1 ∧ 1 ≤ Q2.Z pc 1
  have hbc : 2 ≤ pc.b := hb
  refine ⟨fun w hw => ?_, claimPQ_eq4_Z_bounds pc hbc⟩
  have hw' : w = 1 ∨ w = 4 := by simpa using hw
  have hw1 : 1 ≤ w := by rcases hw' with h | h <;> rw [h] <;> norm_num
  have hw4 : w ≤ 4 := by rcases hw' with h | h <;> rw [h] <;> norm_num
  have hY1 : 1 ≤ pc.Xr := pc.base.claim_eq4_Xr_ge_one hbc
  have hY0 : 0 < pc.Xr := by linarith
  have hσ : ∀ τ : (Q2.activeP pc), claimPQ_eq4_sg pc w τ ≤ 1 / 2 := by
    intro τ
    have h2 : (2 : ℝ) ≤ τ.1.1 := by
      exact_mod_cast (pc.base.claim_eq4_mem_slots (Finset.mem_filter.mp τ.2).1).1
    have h3 : (0 : ℝ) ≤ τ.1.2.1 := Nat.cast_nonneg _
    have hle : pc.base.sig τ.1 ≤ pc.Xr ^ (-(20 * Δ0)) := by
      unfold Ctx.sig
      apply Real.rpow_le_rpow_of_exponent_le hY1
      rw [hΔpc]; nlinarith
    have hXq : pc.Xr ^ (-(20 * Δ0)) = q ^ ν := by
      show ((b : ℝ) ^ ν) ^ (-(20 * Δ0)) = _
      rw [hq, ← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_natCast (b : ℝ) ν,
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), mul_comm]
    have hqν : q ^ ν ≤ q ^ ν5 := pow_le_pow_of_le_one hq0 hq1.le hν5'
    have hs0 := (pc.base.claim_eq4_sig_pos hbc τ.1).le
    show w * pc.base.sig τ.1 ≤ 1 / 2
    nlinarith
  have hσ0 : ∀ τ, 0 < claimPQ_eq4_sg pc w τ := claimPQ_eq4_sg_pos pc hbc w (by linarith)
  have hM := claimPQ_eq4_Mset_nonempty pc.base hbc
  have hX : 0 < pc.xN := by
    unfold PCtx.xN PCtx.Xn; have : 0 < b ^ ν := pow_pos (by omega) _
    show 0 < 4 * b * b ^ ν
    positivity
  have hK0 : 0 < pc.K := Kok_one_le hb hu hK
  set N : ℕ := ⌊pc.Xr ^ (c0 / 2 / 4)⌋₊ with hN
  set β : ℝ := 1 * pc.Xr ^ (-κ') with hβ
  have hβ0 : 0 ≤ β := mul_nonneg zero_le_one (Real.rpow_nonneg hY0.le _)
  have hcore := claimPQ_eq4_core pc hbc w (by linarith) hσ N β hβ0 hM hX hK0 (by
    rw [hβ, one_mul]; exact Hm ν hν4 K hK)
  refine hcore.trans ?_
  have hmass0 : 0 ≤ claimP_eq4_mass (claimPQ_eq4_sg pc w) :=
    Finset.prod_nonneg fun τ _ => (inv_pos.mpr (hσ0 τ)).le
  have hmass : claimP_eq4_mass (claimPQ_eq4_sg pc w) ≤ pc.Xr ^ (mn / 16) := by
    refine (claimPQ_eq4_mass_le pc hbc w hw1).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hY1
    exact (hcnt ν (le_trans (le_max_left _ _) hν23) K hK).trans hρk
  have hε0 : 0 ≤ claimP_eq4_mass (claimPQ_eq4_sg pc w) - claimP_eq4_tmass (claimPQ_eq4_sg pc w) N := by
    linarith [claimP_eq4_tmass_le _ hσ0 hσ N]
  have hε : claimP_eq4_mass (claimPQ_eq4_sg pc w) - claimP_eq4_tmass (claimPQ_eq4_sg pc w) N
      ≤ (A : ℝ) * claimP_eq4_mass (claimPQ_eq4_sg pc w) ^ 3 / ((N : ℝ) + 1) := by
    refine (claimP_eq4_eps_le _ hσ0 hσ N).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Fintype.card_coe]
    exact_mod_cast hcard ν hν23 K hK
  have hNb : pc.Xr ^ (c0 / 2 / 4) ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  exact claimP_eq4_final_arith pc.Xr _ _ β 1 A ((N : ℝ) + 1) (mn / 16) (c0 / 2 / 4) κ' (mn / 2)
    hY1 hmass0 hmass hε0 hε (by positivity) hNb zero_le_one rfl (by linarith) (by linarith)

end

end H4.IntPQ
