import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_HCancel

/-!
# App. G, pairs (`d ≥ 3`): the guard stage, backward part (port of `IntMCHighF` to `PH`)

Port of `MC.{gbUnionP, gbStepP, lawKP0Sum, gbZeroP, guardBackwardP}` (`IntMCHighF`) to the pair
corner family: labels `(i, ι)`, values `valPP = P(k_i (n + ρ ι))`, the stage law `lawKPP` and the
pair sum `(k₁, k₂) ∈ [K, 2K)²`, `x ∈ [X, 2bX)`. Every per-pair step is the single-sum argument at
fixed `(k₁, k₂)` (the draw laws of the other labels are probabilities on the same boxes reading
only earlier coordinates); the absorption cost is summed over the pair against the total stage
mass `≤ 2` (`massLePP`).

* `PH.mkPP`, `PH.AwPP`, `PH.QlPP` (per pair), `PH.GdPP` (marked mass of the model law `jwPP`);
* PROVED: `PH.gbUnionPP`, `PH.gbStepPP`, `PH.lawKPP0Sum`, `PH.gbZeroPP`,
  **`PH.guardBackwardPP : markPP ≤ 2^N (GdPP (lab k) (lo k) c4 + 8 N Σ_h G_h/R_h)`**.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace PH

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

/-- indicator of the guard mark of label `lb` at the lower edge `l` (pair `(k₁, k₂)`). -/
def mkPP (k1 k2 : ℕ) (lb : Bool × (Fin q → Bool)) (l : ℕ) (c4 : ℝ) (n : ℤ) : ℝ :=
  if H4.dist1 (((valPP pc ρ k1 k2 lb n : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ pc.base.Xr ^ (-c4)
    then 1 else 0

/-- the marked `y`-fraction of copy `ω` with the shifts of the steps `< j` only. -/
def AwPP {N : ℕ} (s : PMSched pc.H N q) (ι : Bool × (Fin q → Bool)) (ω : Fin N → Bool)
    (j l : ℕ) (c4 : ℝ) (x : ℤ) (M k1 k2 : ℕ) (u' : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  (pc.base.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range pc.base.Y, mkPP pc ρ k1 k2 ι l c4
    (pc.base.zc s.toSched x M u' t t' (claim_high_bands_deleted_wcut ω j) + (pc.base.Q : ℤ) * y)

/-- the stage-`j` marked mass of copy `ω` at the pair `(k₁, k₂)`. -/
def QlPP {N : ℕ} (s : PMSched pc.H N q) (ι : Bool × (Fin q → Bool)) (ω : Fin N → Bool)
    (j l : ℕ) (c4 : ℝ) (k1 k2 : ℕ) : ℝ :=
  ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s,
    ∑ t' ∈ PMC.tboxPP pc s,
      lawKPP pc ρ s j x M k1 k2 u t t' * AwPP pc ρ s ι ω j l c4 x M k1 k2 u t t'

/-- the model-law (`jwPP`, `u, y` uniform) marked mass of label `lb` at the lower edge `l`. -/
def GdPP (lb : Bool × (Fin q → Bool)) (l : ℕ) (c4 : ℝ) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
    PMC.jwPP pc ρ x M k1 k2 *
      (((pc.base.ubox ×ˢ Finset.range pc.base.Y).filter (fun uy =>
        H4.dist1 (((valPP pc ρ k1 k2 lb (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) / (pc.b : ℝ) ^ l)
          ≤ pc.base.Xr ^ (-c4))).card : ℝ) /
        ((∏ h : Fin pc.H, (pc.base.R h : ℝ)) * pc.base.Y)

theorem gbUnionPP (hR : ∀ h, 1 ≤ pc.base.R h) (hY : 1 ≤ pc.base.Y) {N : ℕ}
    (s : PMSched pc.H N q) (hINT : INTPP pc s) (k : Fin N) (c4 : ℝ) (k1 k2 : ℕ) :
    ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s,
      ∑ t' ∈ PMC.tboxPP pc s, lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' *
        mfracPP pc ρ s k c4 x M k1 k2 u t t'
    ≤ ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        QlPP pc ρ s (s.lab k) ω ((k : ℕ) + 1) (s.lo k) c4 k1 k2 := by
  have hsort := hINT.1
  have hwc : ∀ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
      claim_high_bands_deleted_wcut ω ((k : ℕ) + 1) = ω := by
    intro ω hω
    simp only [claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    funext i
    unfold claim_high_bands_deleted_wcut
    by_cases hi : (i : ℕ) < (k : ℕ) + 1
    · simp [hi]
    · simp [hi, hω i (by omega)]
  set g : (Fin N → Bool) → ℤ → ℕ → (Fin N → ℕ) → (Fin N → ℕ) → (Fin pc.base.H → ℕ) → ℝ :=
    fun ω x M t t' u' => ∑ y ∈ Finset.range pc.base.Y,
      mkPP pc ρ k1 k2 (s.lab k) (s.lo k) c4 (pc.base.zc s.toSched x M u' t t' ω + (pc.base.Q : ℤ) * y) with hg
  have hP := claim_high_bands_deleted_Pc_pos pc.base hR (s.band k)
  have hYr : (0 : ℝ) < pc.base.Y := by exact_mod_cast hY
  -- pointwise union bound
  have hpt : ∀ x M u t t', mfracPP pc ρ s k c4 x M k1 k2 u t t' ≤
      ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        (claim_high_bands_deleted_Pc pc.base (s.band k) * pc.base.Y)⁻¹ *
          ∑ u' ∈ claim_high_bands_deleted_T pc.base (s.band k) u, g ω x M t t' u' := by
    intro x M u t t'
    unfold mfracPP
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (mul_pos hP hYr).le)
    set S := claim_high_bands_deleted_T pc.base (s.band k) u ×ˢ Finset.range pc.base.Y with hS
    have hsub : S.filter (fun p => ∃ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        claim_high_bands_deleted_acts pc.base s.toSched k ω ∧
          H4.dist1 (((valPP pc ρ k1 k2 (s.lab k) (pc.base.zc s.toSched x M p.1 t t' ω + (pc.base.Q : ℤ) * p.2) : ℤ) : ℝ) /
            (pc.b : ℝ) ^ (s.lo k)) ≤ pc.base.Xr ^ (-c4)) ⊆
        (claim_high_bands_deleted_Om (N := N) (k : ℕ)).biUnion (fun ω => S.filter (fun p =>
          H4.dist1 (((valPP pc ρ k1 k2 (s.lab k) (pc.base.zc s.toSched x M p.1 t t' ω + (pc.base.Q : ℤ) * p.2) : ℤ) : ℝ) /
            (pc.b : ℝ) ^ (s.lo k)) ≤ pc.base.Xr ^ (-c4))) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_biUnion] at hp ⊢
      obtain ⟨hpS, ω, hω, _, hm⟩ := hp
      exact ⟨ω, hω, hpS, hm⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
    have h2 : ∀ ω, ((S.filter (fun p =>
          H4.dist1 (((valPP pc ρ k1 k2 (s.lab k) (pc.base.zc s.toSched x M p.1 t t' ω + (pc.base.Q : ℤ) * p.2) : ℤ) : ℝ) /
            (pc.b : ℝ) ^ (s.lo k)) ≤ pc.base.Xr ^ (-c4))).card : ℝ) =
        ∑ u' ∈ claim_high_bands_deleted_T pc.base (s.band k) u, g ω x M t t' u' := by
      intro ω
      rw [hg, hS]
      simp only []
      rw [← Finset.sum_product' (f := fun (u' : Fin pc.base.H → ℕ) (y : ℕ) =>
        mkPP pc ρ k1 k2 (s.lab k) (s.lo k) c4 (pc.base.zc s.toSched x M u' t t' ω + (pc.base.Q : ℤ) * y))]
      unfold mkPP
      rw [Finset.sum_boole]
    calc _ ≤ ((∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ), (S.filter (fun p =>
          H4.dist1 (((valPP pc ρ k1 k2 (s.lab k) (pc.base.zc s.toSched x M p.1 t t' ω + (pc.base.Q : ℤ) * p.2) : ℤ) : ℝ) /
            (pc.b : ℝ) ^ (s.lo k)) ≤ pc.base.Xr ^ (-c4))).card : ℕ) : ℝ) := by exact_mod_cast h1
      _ = _ := by push_cast; exact Finset.sum_congr rfl fun ω _ => h2 ω
  -- multiply by the law and sum
  have hL0 : ∀ x M u t t', 0 ≤ lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' :=
    fun x M u t t' => lawKPP_nonneg pc ρ s _ x M k1 k2 u t t'
  refine (Finset.sum_le_sum fun (x : ℕ) _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
    Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ =>
      mul_le_mul_of_nonneg_left (hpt (x : ℤ) M u t t') (hL0 (x : ℤ) M u t t')).trans (le_of_eq ?_)
  have hdist : ∀ (x : ℤ) M (u : Fin pc.base.H → ℕ) t t', lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' *
      ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        (claim_high_bands_deleted_Pc pc.base (s.band k) * pc.base.Y)⁻¹ *
          ∑ u' ∈ claim_high_bands_deleted_T pc.base (s.band k) u, g ω x M t t' u' =
      ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' *
        ((claim_high_bands_deleted_Pc pc.base (s.band k) * pc.base.Y)⁻¹ *
          ∑ u' ∈ claim_high_bands_deleted_T pc.base (s.band k) u, g ω x M t t' u') :=
    fun x M u t t' => Finset.mul_sum _ _ _
  simp only [hdist]
  rw [claim_high_bands_deleted_sum6]
  refine Finset.sum_congr rfl fun ω hω => ?_
  unfold QlPP AwPP
  rw [hwc ω hω]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := pc.base.ubox)]
  conv_rhs => rw [Finset.sum_comm, Finset.sum_comm (s := pc.base.ubox)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  -- the swap `u ↔ u'`
  have hband : ∀ i : Fin N, (i : ℕ) < (k : ℕ) + 1 → (s.band i : ℕ) ≤ (s.band k : ℕ) := by
    intro i hi
    exact hsort i k (Fin.le_def.2 (by omega))
  have e1 : ∀ u ∈ pc.base.ubox, lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' *
      ((claim_high_bands_deleted_Pc pc.base (s.band k) * pc.base.Y)⁻¹ *
        ∑ u' ∈ claim_high_bands_deleted_T pc.base (s.band k) u, g ω x M t t' u') =
      ∑ u' ∈ claim_high_bands_deleted_T pc.base (s.band k) u,
        (claim_high_bands_deleted_Pc pc.base (s.band k) * pc.base.Y)⁻¹ *
          (lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u' t t' * g ω x M t t' u') := by
    intro u hu
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' hu' => ?_
    have hagree := ((claim_high_bands_deleted_T_mem pc.base _ u u').1 hu').2
    rw [lawKPP_agree pc ρ s ((k : ℕ) + 1) (s.band k) hband x M k1 k2 u u' hagree t t']
    ring
  rw [Finset.sum_congr rfl e1]
  have hswap : ∑ u ∈ pc.base.ubox, ∑ u' ∈ claim_high_bands_deleted_T pc.base (s.band k) u,
        (claim_high_bands_deleted_Pc pc.base (s.band k) * pc.base.Y)⁻¹ *
          (lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u' t t' * g ω x M t t' u')
      = ∑ u' ∈ pc.base.ubox, ∑ u ∈ claim_high_bands_deleted_T pc.base (s.band k) u',
        (claim_high_bands_deleted_Pc pc.base (s.band k) * pc.base.Y)⁻¹ *
          (lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u' t t' * g ω x M t t' u') := by
    refine Finset.sum_comm' fun u u' => ?_
    simp only [claim_high_bands_deleted_T_mem]
    constructor
    · rintro ⟨hu, hu', hvu⟩; exact ⟨⟨hu, fun h hh => (hvu h hh).symm⟩, hu'⟩
    · rintro ⟨⟨hu, huv⟩, hu'⟩; exact ⟨hu, hu', fun h hh => (huv h hh).symm⟩
  rw [hswap]
  refine Finset.sum_congr rfl fun u' hu' => ?_
  rw [Finset.sum_const, nsmul_eq_mul, claim_high_bands_deleted_T_card pc.base _ u' hu']
  rw [hg]
  field_simp

theorem gbStepPP (hR : ∀ h, 1 ≤ pc.base.R h) (hG : ∀ h, 1 ≤ pc.base.G h) (hY : 1 ≤ pc.base.Y)
    {N : ℕ} (s : PMSched pc.H N q) (hOK : pc.base.SchedOK s.toSched) (hINT : INTPP pc s)
    (ι : Bool × (Fin q → Bool)) (ω : Fin N → Bool) (j : Fin N) (l : ℕ) (c4 : ℝ) (k1 k2 : ℕ) :
    QlPP pc ρ s ι ω ((j : ℕ) + 1) l c4 k1 k2 ≤
      QlPP pc ρ s ι ω j l c4 k1 k2 + 2 * ((pc.base.G (s.band j) : ℝ) / pc.base.R (s.band j)) *
        ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s,
          ∑ t' ∈ PMC.tboxPP pc s, lawKPP pc ρ s j x M k1 k2 u t t' := by
  set bb : Fin pc.base.H := s.band j with hbb
  have hsort := hINT.1
  have hband : ∀ i : Fin N, (i : ℕ) < (j : ℕ) → (s.band i : ℕ) ≤ (bb : ℕ) := by
    intro i hi; exact hsort i j (Fin.le_def.2 hi.le)
  set F : ℤ → ℕ → (Fin N → ℕ) → (Fin N → ℕ) → (Fin pc.base.H → ℕ) → ℤ → ℝ :=
    fun x M t t' u n => (pc.base.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range pc.base.Y, mkPP pc ρ k1 k2 ι l c4
      (pc.base.zc s.toSched x M u t t' (claim_high_bands_deleted_wcut ω j) + pc.base.q bb M * n + (pc.base.Q : ℤ) * y)
    with hF
  have hmk0 : ∀ n, 0 ≤ mkPP pc ρ k1 k2 ι l c4 n := by
    intro n; unfold mkPP; split_ifs <;> norm_num
  have hmk1 : ∀ n, mkPP pc ρ k1 k2 ι l c4 n ≤ 1 := by
    intro n; unfold mkPP; split_ifs <;> norm_num
  have hYr : (0 : ℝ) < pc.base.Y := by exact_mod_cast hY
  have hF0 : ∀ x M t t' u n, 0 ≤ F x M t t' u n := fun x M t t' u n =>
    mul_nonneg (inv_nonneg.2 hYr.le) (Finset.sum_nonneg fun y _ => hmk0 _)
  have hF1 : ∀ x M t t' u n, F x M t t' u n ≤ 1 := by
    intro x M t t' u n
    simp only [hF]
    rw [inv_mul_le_iff₀ hYr]
    calc _ ≤ ∑ y ∈ Finset.range pc.base.Y, (1 : ℝ) := Finset.sum_le_sum fun y _ => hmk1 _
      _ = pc.base.Y * 1 := by simp
  have hFb : ∀ x M t t' w (v : ℕ) n, w bb = 0 →
      F x M t t' (Function.update w bb v) n = F x M t t' w (n + v) := by
    intro x M t t' w v n hw
    simp only [hF]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [claim_high_bands_deleted_zc_coord pc.base s.toSched x M w bb hw v t t']
    congr 1; push_cast; ring
  have hAj : ∀ x M u t t', AwPP pc ρ s ι ω j l c4 x M k1 k2 u t t' = F x M t t' u 0 := by
    intro x M u t t'
    simp only [hF, AwPP, mul_zero, add_zero]
  have hAj1 : ∀ x M u t t' (a b : ℕ), AwPP pc ρ s ι ω ((j : ℕ) + 1) l c4 x M k1 k2 u
      (Function.update t j a) (Function.update t' j b) =
      if ω j then F x M t t' u ((a : ℤ) - b) else F x M t t' u 0 := by
    intro x M u t t' a b
    unfold AwPP
    rw [claim_high_bands_deleted_zc_cut pc.base s.toSched x M u ω j t t' a b]
    split_ifs with hω
    · rfl
    · simp only [hF, mul_zero, add_zero]
  have hDsum : ∀ x M u t t', ∑ a ∈ Finset.range (pc.base.G bb),
      DPP pc ρ s j x M k1 k2 u t t' a = 1 := fun x M u t t' =>
    DPP_sum pc ρ hG s j x M k1 k2 u t t'
  have hD0 : ∀ x M u t t' a, 0 ≤ DPP pc ρ s j x M k1 k2 u t t' a :=
    fun x M u t t' a => DPP_nonneg pc ρ s j x M k1 k2 u t t' a
  -- per `(x, M)`
  have hxM : ∀ x M, ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
      lawKPP pc ρ s ((j : ℕ) + 1) x M k1 k2 u t t' *
        AwPP pc ρ s ι ω ((j : ℕ) + 1) l c4 x M k1 k2 u t t' ≤
      ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
        lawKPP pc ρ s j x M k1 k2 u t t' *
          AwPP pc ρ s ι ω j l c4 x M k1 k2 u t t' +
      2 * ((pc.base.G bb : ℝ) / pc.base.R bb) * ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
        lawKPP pc ρ s j x M k1 k2 u t t' := by
    intro x M
    have hre : ∀ u : Fin pc.base.H → ℕ, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
        lawKPP pc ρ s ((j : ℕ) + 1) x M k1 k2 u t t' *
          AwPP pc ρ s ι ω ((j : ℕ) + 1) l c4 x M k1 k2 u t t' =
        ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, lawKPP pc ρ s j x M k1 k2 u t t' *
          ∑ a ∈ Finset.range (pc.base.G bb), ∑ b ∈ Finset.range (pc.base.G bb),
            DPP pc ρ s j x M k1 k2 u t t' a *
              DPP pc ρ s j x M k1 k2 u t t' b *
                (if ω j then F x M t t' u ((a : ℤ) - b) else F x M t t' u 0) := by
      intro u
      rw [reindexPP pc ρ hG s hOK hsort j x M k1 k2 u]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hAj1]
    rw [Finset.sum_congr rfl fun u _ => hre u]
    have hGR0 : (0 : ℝ) ≤ 2 * ((pc.base.G bb : ℝ) / pc.base.R bb) := by positivity
    by_cases hω : ω j = true
    · simp only [hω, if_true]
      -- move `u` inside
      rw [claim_high_bands_deleted_sum3]
      have hL0 : ∀ u t t', 0 ≤ lawKPP pc ρ s j x M k1 k2 u t t' :=
        fun u t t' => lawKPP_nonneg pc ρ s j x M k1 k2 u t t'
      have key : ∀ t ∈ PMC.tboxPP pc s, ∀ t' ∈ PMC.tboxPP pc s, ∑ u ∈ pc.base.ubox,
          lawKPP pc ρ s j x M k1 k2 u t t' *
            ∑ a ∈ Finset.range (pc.base.G bb), ∑ b ∈ Finset.range (pc.base.G bb),
              DPP pc ρ s j x M k1 k2 u t t' a *
                DPP pc ρ s j x M k1 k2 u t t' b * F x M t t' u ((a : ℤ) - b)
          ≤ ∑ u ∈ pc.base.ubox, lawKPP pc ρ s j x M k1 k2 u t t' * F x M t t' u 0 +
            2 * ((pc.base.G bb : ℝ) / pc.base.R bb) * ∑ u ∈ pc.base.ubox, lawKPP pc ρ s j x M k1 k2 u t t' := by
        intro t _ t' _
        set c : ℕ → ℕ → (Fin pc.base.H → ℕ) → ℝ := fun a b u =>
          lawKPP pc ρ s j x M k1 k2 u t t' *
            (DPP pc ρ s j x M k1 k2 u t t' a * DPP pc ρ s j x M k1 k2 u t t' b)
          with hc
        have hcb : ∀ a b u v, (∀ i, i ≠ bb → u i = v i) → c a b u = c a b v := by
          intro a b u v huv
          have hagree : ∀ h : Fin pc.base.H, (h : ℕ) < (bb : ℕ) → v h = u h :=
            fun h hh => (huv h (fun e => by rw [e] at hh; exact lt_irrefl _ hh)).symm
          simp only [hc, DPP]
          rw [lawKPP_agree pc ρ s j bb hband x M k1 k2 u v hagree t t',
            claim_high_bands_deleted_cornerPos_agree pc.base s.toSched j x M u v
              (fun h hh => hagree h (Fin.lt_def.1 hh)) t t']
        have hc0 : ∀ a b u, 0 ≤ c a b u := fun a b u =>
          mul_nonneg (hL0 u t t') (mul_nonneg (hD0 x M u t t' a) (hD0 x M u t t' b))
        have hab : ∀ a ∈ Finset.range (pc.base.G bb), ∀ b ∈ Finset.range (pc.base.G bb),
            ∑ u ∈ pc.base.ubox, c a b u * F x M t t' u ((a : ℤ) - b) ≤
              ∑ u ∈ pc.base.ubox, c a b u * F x M t t' u 0 +
                2 * ((pc.base.G bb : ℝ) / pc.base.R bb) * ∑ u ∈ pc.base.ubox, c a b u := by
          intro a ha b hb
          have h := claim_high_bands_deleted_absorb pc.base bb (hR bb) (c a b) (hc0 a b) (hcb a b)
            (F x M t t') (hF0 x M t t') (hF1 x M t t') (hFb x M t t') ((a : ℤ) - b)
          have hab' : |((((a : ℤ) - b) : ℤ) : ℝ)| ≤ pc.base.G bb := by
            have h1 := Finset.mem_range.1 ha
            have h2 := Finset.mem_range.1 hb
            push_cast
            rw [abs_le]; constructor
            · have : (a : ℝ) ≥ 0 := Nat.cast_nonneg _
              have : (b : ℝ) < pc.base.G bb := by exact_mod_cast h2
              linarith
            · have : (b : ℝ) ≥ 0 := Nat.cast_nonneg _
              have : (a : ℝ) < pc.base.G bb := by exact_mod_cast h1
              linarith
          have hcs : 0 ≤ ∑ u ∈ pc.base.ubox, c a b u := Finset.sum_nonneg fun u _ => hc0 a b u
          have hRr : (0 : ℝ) < pc.base.R bb := by exact_mod_cast hR bb
          have : 2 * |((((a : ℤ) - b) : ℤ) : ℝ)| / pc.base.R bb * ∑ u ∈ pc.base.ubox, c a b u ≤
              2 * ((pc.base.G bb : ℝ) / pc.base.R bb) * ∑ u ∈ pc.base.ubox, c a b u := by
            apply mul_le_mul_of_nonneg_right _ hcs
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hab' hRr.le) (by norm_num)
          linarith
        have e1 : ∑ u ∈ pc.base.ubox, lawKPP pc ρ s j x M k1 k2 u t t' *
            ∑ a ∈ Finset.range (pc.base.G bb), ∑ b ∈ Finset.range (pc.base.G bb),
              DPP pc ρ s j x M k1 k2 u t t' a *
                DPP pc ρ s j x M k1 k2 u t t' b * F x M t t' u ((a : ℤ) - b) =
            ∑ a ∈ Finset.range (pc.base.G bb), ∑ b ∈ Finset.range (pc.base.G bb),
              ∑ u ∈ pc.base.ubox, c a b u * F x M t t' u ((a : ℤ) - b) := by
          simp only [Finset.mul_sum]
          rw [claim_high_bands_deleted_sum3]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun u _ => ?_
          simp only [hc]; ring
        have hDD : ∀ u, ∑ a ∈ Finset.range (pc.base.G bb), ∑ b ∈ Finset.range (pc.base.G bb),
            DPP pc ρ s j x M k1 k2 u t t' a *
              DPP pc ρ s j x M k1 k2 u t t' b = 1 := by
          intro u
          rw [← Finset.sum_mul_sum, hDsum]; norm_num
        have e2 : ∑ a ∈ Finset.range (pc.base.G bb), ∑ b ∈ Finset.range (pc.base.G bb),
            ∑ u ∈ pc.base.ubox, c a b u * F x M t t' u 0 =
            ∑ u ∈ pc.base.ubox, lawKPP pc ρ s j x M k1 k2 u t t' * F x M t t' u 0 := by
          rw [← claim_high_bands_deleted_sum3]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [hc]
          have := hDD u
          calc _ = lawKPP pc ρ s j x M k1 k2 u t t' * F x M t t' u 0 *
                ∑ a ∈ Finset.range (pc.base.G bb), ∑ b ∈ Finset.range (pc.base.G bb),
                  DPP pc ρ s j x M k1 k2 u t t' a *
                    DPP pc ρ s j x M k1 k2 u t t' b := by
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                ring
            _ = _ := by rw [this, mul_one]
        have e3 : ∑ a ∈ Finset.range (pc.base.G bb), ∑ b ∈ Finset.range (pc.base.G bb),
            ∑ u ∈ pc.base.ubox, c a b u = ∑ u ∈ pc.base.ubox, lawKPP pc ρ s j x M k1 k2 u t t' := by
          rw [← claim_high_bands_deleted_sum3]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [hc]
          simp only [← Finset.mul_sum, ← Finset.sum_mul, hDsum, mul_one]
        rw [e1]
        calc _ ≤ ∑ a ∈ Finset.range (pc.base.G bb), ∑ b ∈ Finset.range (pc.base.G bb),
              (∑ u ∈ pc.base.ubox, c a b u * F x M t t' u 0 +
                2 * ((pc.base.G bb : ℝ) / pc.base.R bb) * ∑ u ∈ pc.base.ubox, c a b u) :=
              Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hab a ha b hb
          _ = _ := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
              rw [e2, e3]
      calc _ ≤ ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
            (∑ u ∈ pc.base.ubox, lawKPP pc ρ s j x M k1 k2 u t t' * F x M t t' u 0 +
              2 * ((pc.base.G bb : ℝ) / pc.base.R bb) *
                ∑ u ∈ pc.base.ubox, lawKPP pc ρ s j x M k1 k2 u t t') :=
            Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun t' ht' => key t ht t' ht'
        _ = _ := by
            have s1 := claim_high_bands_deleted_sum3 pc.base.ubox (PMC.tboxPP pc s) (PMC.tboxPP pc s)
              (fun u t t' => lawKPP pc ρ s j x M k1 k2 u t t' * F x M t t' u 0)
            have s2 := claim_high_bands_deleted_sum3 pc.base.ubox (PMC.tboxPP pc s) (PMC.tboxPP pc s)
              (fun u t t' => lawKPP pc ρ s j x M k1 k2 u t t')
            simp only [hAj]
            rw [s1, s2]
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
    · have hωf : ω j = false := by simpa using hω
      simp only [hωf, Bool.false_eq_true, if_false]
      have hsame : ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
          lawKPP pc ρ s j x M k1 k2 u t t' *
            ∑ a ∈ Finset.range (pc.base.G bb), ∑ b ∈ Finset.range (pc.base.G bb),
              DPP pc ρ s j x M k1 k2 u t t' a *
                DPP pc ρ s j x M k1 k2 u t t' b * F x M t t' u 0 =
          ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
            lawKPP pc ρ s j x M k1 k2 u t t' *
              AwPP pc ρ s ι ω j l c4 x M k1 k2 u t t' := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun t' _ => ?_
        rw [hAj]
        congr 1
        have hDD : ∑ a ∈ Finset.range (pc.base.G bb), ∑ b ∈ Finset.range (pc.base.G bb),
            DPP pc ρ s j x M k1 k2 u t t' a *
              DPP pc ρ s j x M k1 k2 u t t' b = 1 := by
          rw [← Finset.sum_mul_sum, hDsum]; norm_num
        simp only [← Finset.sum_mul]
        rw [hDD, one_mul]
      rw [hsame]
      have : 0 ≤ ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
          lawKPP pc ρ s j x M k1 k2 u t t' :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
          lawKPP_nonneg pc ρ s j x M k1 k2 u t t'
      nlinarith  -- sum over `(x, M)`
  unfold QlPP
  calc _ ≤ ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
        (∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
          lawKPP pc ρ s j x M k1 k2 u t t' *
            AwPP pc ρ s ι ω j l c4 x M k1 k2 u t t' +
        2 * ((pc.base.G bb : ℝ) / pc.base.R bb) * ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s,
          ∑ t' ∈ PMC.tboxPP pc s, lawKPP pc ρ s j x M k1 k2 u t t') :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hxM x M
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

theorem lawKPP0Sum (hR : ∀ h, 1 ≤ pc.base.R h) (hG : ∀ h, 1 ≤ pc.base.G h) {N : ℕ}
    (s : PMSched pc.H N q) (x : ℤ) (M k1 k2 : ℕ) (c : (Fin pc.base.H → ℕ) → ℝ) :
    ∑ u ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
      lawKPP pc ρ s 0 x M k1 k2 u t t' * c u =
        PMC.jwPP pc ρ x M k1 k2 *
          ((∏ h : Fin pc.H, (pc.base.R h : ℝ))⁻¹ * ∑ u ∈ pc.base.ubox, c u) := by
  have h0t : (0 : Fin N → ℕ) ∈ PMC.tboxPP pc s := by
    unfold PMC.tboxPP; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  simp only [lawKPP0 pc ρ s]
  have hts : ∀ c' : ℝ, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
      c' * (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) = c' := by
    intro c'
    rw [Finset.sum_eq_single (0 : Fin N → ℕ)]
    · rw [Finset.sum_eq_single (0 : Fin N → ℕ)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd h0t h
    · intro b _ hb
      exact Finset.sum_eq_zero fun t' _ => by simp [hb]
    · intro h; exact absurd h0t h
  have e : ∀ u : Fin pc.base.H → ℕ, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
      PMC.jwPP pc ρ x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
        (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) * c u
      = PMC.jwPP pc ρ x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) * c u := by
    intro u
    rw [← hts (PMC.jwPP pc ρ x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) * c u)]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    ring
  rw [Finset.sum_congr rfl fun u _ => e u, ← Finset.mul_sum, Finset.prod_inv_distrib]
  ring

theorem gbZeroPP (hR : ∀ h, 1 ≤ pc.base.R h) (hG : ∀ h, 1 ≤ pc.base.G h) {N : ℕ}
    (s : PMSched pc.H N q) (ι : Bool × (Fin q → Bool)) (ω : Fin N → Bool) (l : ℕ) (c4 : ℝ)
    (k1 k2 : ℕ) :
    QlPP pc ρ s ι ω 0 l c4 k1 k2 ≤
      ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ x M k1 k2 *
        (((pc.base.ubox ×ˢ Finset.range pc.base.Y).filter (fun uy =>
          H4.dist1 (((valPP pc ρ k1 k2 ι (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) / (pc.b : ℝ) ^ l)
            ≤ pc.base.Xr ^ (-c4))).card : ℝ) /
          ((∏ h : Fin pc.H, (pc.base.R h : ℝ)) * pc.base.Y) := by
  unfold QlPP
  have hcut : claim_high_bands_deleted_wcut ω 0 = fun _ => false := by
    funext i; unfold claim_high_bands_deleted_wcut; simp
  have hA : ∀ (x : ℤ) (M : ℕ) (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ),
      AwPP pc ρ s ι ω 0 l c4 x M k1 k2 u t t' =
      (pc.base.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range pc.base.Y,
        mkPP pc ρ k1 k2 ι l c4 (pc.base.pos x M u y) := by
    intro x M u t t'
    unfold AwPP
    rw [hcut]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold Ctx.zc Ctx.pos
    simp
  rw [Finset.sum_congr rfl fun (x : ℕ) _ => Finset.sum_congr rfl fun M _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun t' _ => by rw [hA (x : ℤ) M u t t']]
  rw [Finset.sum_congr rfl fun (x : ℕ) _ => Finset.sum_congr rfl fun M _ =>
    lawKPP0Sum pc ρ hR hG s (x : ℤ) M k1 k2 _]
  have hcard : ∀ (x : ℤ) (M : ℕ), (∏ h : Fin pc.H, (pc.base.R h : ℝ))⁻¹ * ∑ u ∈ pc.base.ubox,
      (pc.base.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range pc.base.Y, mkPP pc ρ k1 k2 ι l c4 (pc.base.pos x M u y) =
      (((pc.base.ubox ×ˢ Finset.range pc.base.Y).filter (fun uy =>
          H4.dist1 (((valPP pc ρ k1 k2 ι (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) / (pc.b : ℝ) ^ l)
            ≤ pc.base.Xr ^ (-c4))).card : ℝ) /
          ((∏ h : Fin pc.H, (pc.base.R h : ℝ)) * pc.base.Y) := by
    intro x M
    rw [← Finset.mul_sum]
    have : ∑ u ∈ pc.base.ubox, ∑ y ∈ Finset.range pc.base.Y,
        mkPP pc ρ k1 k2 ι l c4 (pc.base.pos x M u y)
        = (((pc.base.ubox ×ˢ Finset.range pc.base.Y).filter (fun uy =>
          H4.dist1 (((valPP pc ρ k1 k2 ι (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) / (pc.b : ℝ) ^ l)
            ≤ pc.base.Xr ^ (-c4))).card : ℝ) := by
      rw [← Finset.sum_product' (f := fun u y => mkPP pc ρ k1 k2 ι l c4 (pc.base.pos x M u y))]
      unfold mkPP
      rw [Finset.sum_boole]
    rw [this]
    field_simp
  simp only [hcard]
  have hden : 0 ≤ (∏ h : Fin pc.H, (pc.base.R h : ℝ)) * pc.base.Y :=
    mul_nonneg (Finset.prod_nonneg fun h _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  simp only [mul_div_assoc]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [PCtx.xret, Finset.mem_Ico] at hx
    simp only [Finset.mem_range, PCtx.xN]
    have : 2 * pc.b * pc.Xn ≤ 4 * pc.b * pc.Xn := by
      have := Nat.zero_le (pc.b * pc.Xn); nlinarith
    omega
  · intro x _ _
    exact Finset.sum_nonneg fun M _ => mul_nonneg
      (jwPP_nonneg pc ρ _ _ _ _) (div_nonneg (Nat.cast_nonneg _) hden)

set_option maxHeartbeats 2000000 in
/-- **the guard stage, backward part** (pair corner family): the stage-`(k+1)` marked mass of
step `k` is at most `2^N` times the model-law marked mass of its label at its lower edge, plus
`8 N Σ_h G_h/R_h`. -/
theorem guardBackwardPP (hR : ∀ h, 1 ≤ pc.base.R h) (hG : ∀ h, 1 ≤ pc.base.G h)
    (hY : 1 ≤ pc.base.Y)
    (hjw : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
      PMC.jwPP pc ρ x M k1 k2 ≤ 2) {N : ℕ}
    (s : PMSched pc.H N q) (hOK : pc.base.SchedOK s.toSched) (hINT : INTPP pc s)
    (k : Fin N) (c4 : ℝ) :
    markPP pc ρ s k c4 ≤ 2 ^ N * (GdPP pc ρ (s.lab k) (s.lo k) c4
        + 8 * N * ∑ h : Fin pc.H, (pc.base.G h : ℝ) / pc.base.R h) := by
  have hsort := hINT.1
  set Qw : (Fin N → Bool) → ℕ → ℝ := fun ω j => ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
    QlPP pc ρ s (s.lab k) ω j (s.lo k) c4 k1 k2 with hQw
  set SG : ℝ := ∑ h : Fin pc.H, (pc.base.G h : ℝ) / pc.base.R h with hSG
  have hsum0 : 0 ≤ SG := Finset.sum_nonneg fun h _ => by positivity
  have hstep1 : ∀ ω (j : Fin N), Qw ω ((j : ℕ) + 1) ≤
      Qw ω j + 4 * ((pc.base.G (s.band j) : ℝ) / pc.base.R (s.band j)) := by
    intro ω j
    have hmass := massLePP pc ρ hR hG hjw s hOK hsort j j.2.le
    have hGR0 : (0 : ℝ) ≤ 2 * ((pc.base.G (s.band j) : ℝ) / pc.base.R (s.band j)) := by
      positivity
    have h1 : Qw ω ((j : ℕ) + 1) ≤ Qw ω j + 2 * ((pc.base.G (s.band j) : ℝ) / pc.base.R (s.band j)) *
        ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
          ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, lawKPP pc ρ s j x M k1 k2 u t t' := by
      simp only [hQw, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
        (gbStepPP pc ρ hR hG hY s hOK hINT (s.lab k) ω j (s.lo k) c4 k1 k2).trans
          (le_of_eq (by simp only [Finset.mul_sum]))
    have := mul_le_mul_of_nonneg_left hmass hGR0
    linarith
  have hstepw : ∀ ω, ∀ j ≤ N, Qw ω j ≤ Qw ω 0 + 4 * j * SG := by
    intro ω j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := hstep1 ω ⟨j, hj⟩
      have h2 := ih (by omega)
      have h3 : (pc.base.G (s.band ⟨j, hj⟩) : ℝ) / pc.base.R (s.band ⟨j, hj⟩) ≤ SG :=
        Finset.single_le_sum (f := fun h : Fin pc.H => (pc.base.G h : ℝ) / pc.base.R h)
          (fun h _ => by positivity) (Finset.mem_univ (s.band ⟨j, hj⟩))
      push_cast
      simp only [] at h1
      linarith
  have hzero : ∀ ω, Qw ω 0 ≤ GdPP pc ρ (s.lab k) (s.lo k) c4 := by
    intro ω
    unfold GdPP
    exact Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
      gbZeroPP pc ρ hR hG s (s.lab k) ω (s.lo k) c4 k1 k2
  set Gd := GdPP pc ρ (s.lab k) (s.lo k) c4 with hGd
  have hone : ∀ ω, Qw ω ((k : ℕ) + 1) ≤ Gd + 8 * N * SG := by
    intro ω
    have h1 := hstepw ω ((k : ℕ) + 1) (by omega)
    have h2 := hzero ω
    have hk : ((k : ℕ) + 1 : ℝ) ≤ N := by exact_mod_cast k.2
    push_cast at h1
    nlinarith
  have hunion : markPP pc ρ s k c4 ≤ ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
      Qw ω ((k : ℕ) + 1) := by
    calc markPP pc ρ s k c4 ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
          ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
            QlPP pc ρ s (s.lab k) ω ((k : ℕ) + 1) (s.lo k) c4 k1 k2 :=
          Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
            gbUnionPP pc ρ hR hY s hINT k c4 k1 k2
      _ = _ := by
          simp only [hQw]
          rw [Finset.sum_congr rfl fun k1 _ => Finset.sum_comm]
          exact Finset.sum_comm
  have hGd0 : 0 ≤ Gd := by
    rw [hGd]; unfold GdPP
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun M _ => div_nonneg (mul_nonneg (jwPP_nonneg pc ρ _ _ _ _)
        (Nat.cast_nonneg _)) (by positivity)
  refine hunion.trans ?_
  calc _ ≤ ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ), (Gd + 8 * N * SG) :=
        Finset.sum_le_sum fun ω _ => hone ω
    _ = (claim_high_bands_deleted_Om (N := N) (k : ℕ)).card * (Gd + 8 * N * SG) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ N * (Gd + 8 * N * SG) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have := Finset.card_le_univ (claim_high_bands_deleted_Om (N := N) (k : ℕ))
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
        exact_mod_cast this

end PH

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.PH.gbUnionPP
#print axioms H4P.HL.UR.DC.IntMCPD.PH.gbStepPP
#print axioms H4P.HL.UR.DC.IntMCPD.PH.gbZeroPP
#print axioms H4P.HL.UR.DC.IntMCPD.PH.guardBackwardPP
