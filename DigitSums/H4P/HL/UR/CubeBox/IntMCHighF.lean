import DigitSums.H4P.HL.UR.CubeBox.IntMCHighE

/-!
# G5 (App. G plan): the guard stage for the corner family ("integrate backwards", INT §6 ¶6)

Port of `H4.Int.claim_high_bands_deleted_{gb_union, gb_step, lawK0_sum, gb_zero,
guard_backward}`: the stage-`(k+1)` marked mass of step `k` (the guard of its label
`ι₀ = lab k`, `MC.mfracP`) is at most `2^N` times the marked mass of the `W⁺` model law for the label
polynomial `P(m · + ρ ι₀)`, plus `O(N Σ_h G_h/R_h)`. The draw shifts are absorbed backwards into
the uniform coordinates exactly as for one corner (the draw laws of the other labels are
probabilities on the same boxes and read only earlier coordinates). Generic pieces
(`wcut`, `zc_cut`, `shift_real`, `absorb`, `cornerPos_agree`, `sum3`, `sum6`) are reused.

PROVED: `MC.gbUnionP`, `MC.gbStepP`, `MC.lawKP0Sum`, `MC.gbZeroP`, `MC.guardBackwardP`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

namespace MC

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

/-- indicator of the guard mark of label `ι` at the lower edge `l`. -/
noncomputable def mkP (ι : Fin q → Bool) (l : ℕ) (c4 : ℝ) (n : ℤ) : ℝ :=
  if H4.dist1 (((ct.P.eval ((m : ℤ) * n + ρ ι) : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤
    ((ct.b : ℝ) ^ ct.ν) ^ (-c4) then 1 else 0

/-- the marked `y`-fraction of copy `ω` (label `ι`) with the shifts of the steps `< j` only. -/
noncomputable def AwP {N : ℕ} (ms : MSched ct.H N q) (ι : Fin q → Bool) (ω : Fin N → Bool)
    (j l : ℕ) (c4 : ℝ) (x : ℤ) (M : ℕ) (u' : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  (ct.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range ct.Y, mkP ct m ρ ι l c4
    (ct.zc ms.s x M u' t t' (claim_high_bands_deleted_wcut ω j) + (ct.Q : ℤ) * y)

/-- the stage-`j` marked mass of copy `ω` (label `ι`). -/
noncomputable def QwP {N : ℕ} (ms : MSched ct.H N q) (ι : Fin q → Bool) (ω : Fin N → Bool)
    (j l : ℕ) (c4 : ℝ) : ℝ :=
  ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s,
    ∑ t' ∈ ct.tbox ms.s, lawKP ct m ρ ms j x M u t t' * AwP ct m ρ ms ι ω j l c4 x M u t t'

theorem gbUnionP  (hR : ∀ h, 1 ≤ ct.R h)
    (hY : 1 ≤ ct.Y) {N : ℕ} (ms : MSched ct.H N q) (hINT : INTP ct ms)
    (k : Fin N) (c4 : ℝ) :
    ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s,
      ∑ t' ∈ ct.tbox ms.s, lawKP ct m ρ ms ((k : ℕ) + 1) x M u t t' *
        mfracP ct m ρ ms k c4 x M u t t'
    ≤ ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        QwP ct m ρ ms (ms.lab k) ω ((k : ℕ) + 1) (ms.s.lo k) c4 := by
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
  set g : (Fin N → Bool) → ℤ → ℕ → (Fin N → ℕ) → (Fin N → ℕ) → (Fin ct.H → ℕ) → ℝ :=
    fun ω x M t t' u' => ∑ y ∈ Finset.range ct.Y,
      mkP ct m ρ (ms.lab k) (ms.s.lo k) c4 (ct.zc ms.s x M u' t t' ω + (ct.Q : ℤ) * y) with hg
  have hP := claim_high_bands_deleted_Pc_pos ct hR (ms.s.band k)
  have hYr : (0 : ℝ) < ct.Y := by exact_mod_cast hY
  -- pointwise union bound
  have hpt : ∀ x M u t t', mfracP ct m ρ ms k c4 x M u t t' ≤
      ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        (claim_high_bands_deleted_Pc ct (ms.s.band k) * ct.Y)⁻¹ *
          ∑ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u, g ω x M t t' u' := by
    intro x M u t t'
    unfold mfracP
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (mul_pos hP hYr).le)
    set S := claim_high_bands_deleted_T ct (ms.s.band k) u ×ˢ Finset.range ct.Y with hS
    have hsub : S.filter (fun p => ∃ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        claim_high_bands_deleted_acts ct ms.s k ω ∧
          H4.dist1 (((ct.P.eval ((m : ℤ) * (ct.zc ms.s x M p.1 t t' ω + (ct.Q : ℤ) * p.2) + ρ (ms.lab k)) : ℤ) : ℝ) /
            (ct.b : ℝ) ^ (ms.s.lo k)) ≤ ct.Xr ^ (-c4)) ⊆
        (claim_high_bands_deleted_Om (N := N) (k : ℕ)).biUnion (fun ω => S.filter (fun p =>
          H4.dist1 (((ct.P.eval ((m : ℤ) * (ct.zc ms.s x M p.1 t t' ω + (ct.Q : ℤ) * p.2) + ρ (ms.lab k)) : ℤ) : ℝ) /
            (ct.b : ℝ) ^ (ms.s.lo k)) ≤ ct.Xr ^ (-c4))) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_biUnion] at hp ⊢
      obtain ⟨hpS, ω, hω, _, hm⟩ := hp
      exact ⟨ω, hω, hpS, hm⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
    have h2 : ∀ ω, ((S.filter (fun p =>
          H4.dist1 (((ct.P.eval ((m : ℤ) * (ct.zc ms.s x M p.1 t t' ω + (ct.Q : ℤ) * p.2) + ρ (ms.lab k)) : ℤ) : ℝ) /
            (ct.b : ℝ) ^ (ms.s.lo k)) ≤ ct.Xr ^ (-c4))).card : ℝ) =
        ∑ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u, g ω x M t t' u' := by
      intro ω
      rw [hg, hS]
      simp only []
      rw [← Finset.sum_product' (f := fun (u' : Fin ct.H → ℕ) (y : ℕ) =>
        mkP ct m ρ (ms.lab k) (ms.s.lo k) c4 (ct.zc ms.s x M u' t t' ω + (ct.Q : ℤ) * y))]
      unfold mkP
      rw [Finset.sum_boole]
      rfl
    calc _ ≤ ((∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ), (S.filter (fun p =>
          H4.dist1 (((ct.P.eval ((m : ℤ) * (ct.zc ms.s x M p.1 t t' ω + (ct.Q : ℤ) * p.2) + ρ (ms.lab k)) : ℤ) : ℝ) /
            (ct.b : ℝ) ^ (ms.s.lo k)) ≤ ct.Xr ^ (-c4))).card : ℕ) : ℝ) := by exact_mod_cast h1
      _ = _ := by push_cast; exact Finset.sum_congr rfl fun ω _ => h2 ω
  -- multiply by the law and sum
  have hL0 : ∀ x M u t t', 0 ≤ lawKP ct m ρ ms ((k : ℕ) + 1) x M u t t' :=
    fun x M u t t' => lawKP_nonneg ct m ρ ms _ x M u t t'
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
    Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ =>
      mul_le_mul_of_nonneg_left (hpt x M u t t') (hL0 x M u t t')).trans (le_of_eq ?_)
  have hdist : ∀ x M u t t', lawKP ct m ρ ms ((k : ℕ) + 1) x M u t t' *
      ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        (claim_high_bands_deleted_Pc ct (ms.s.band k) * ct.Y)⁻¹ *
          ∑ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u, g ω x M t t' u' =
      ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        lawKP ct m ρ ms ((k : ℕ) + 1) x M u t t' *
        ((claim_high_bands_deleted_Pc ct (ms.s.band k) * ct.Y)⁻¹ *
          ∑ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u, g ω x M t t' u') :=
    fun x M u t t' => Finset.mul_sum _ _ _
  simp only [hdist]
  rw [claim_high_bands_deleted_sum6]
  refine Finset.sum_congr rfl fun ω hω => ?_
  unfold QwP AwP
  rw [hwc ω hω]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := ct.ubox)]
  conv_rhs => rw [Finset.sum_comm, Finset.sum_comm (s := ct.ubox)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  -- the swap `u ↔ u'`
  have hband : ∀ i : Fin N, (i : ℕ) < (k : ℕ) + 1 → (ms.s.band i : ℕ) ≤ (ms.s.band k : ℕ) := by
    intro i hi
    exact hsort i k (Fin.le_def.2 (by omega))
  have e1 : ∀ u ∈ ct.ubox, lawKP ct m ρ ms ((k : ℕ) + 1) x M u t t' *
      ((claim_high_bands_deleted_Pc ct (ms.s.band k) * ct.Y)⁻¹ *
        ∑ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u, g ω x M t t' u') =
      ∑ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u,
        (claim_high_bands_deleted_Pc ct (ms.s.band k) * ct.Y)⁻¹ *
          (lawKP ct m ρ ms ((k : ℕ) + 1) x M u' t t' * g ω x M t t' u') := by
    intro u hu
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' hu' => ?_
    have hagree := ((claim_high_bands_deleted_T_mem ct _ u u').1 hu').2
    rw [lawKP_agree ct m ρ ms ((k : ℕ) + 1) (ms.s.band k) hband x M u u' hagree t t']
    ring
  rw [Finset.sum_congr rfl e1]
  have hswap : ∑ u ∈ ct.ubox, ∑ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u,
        (claim_high_bands_deleted_Pc ct (ms.s.band k) * ct.Y)⁻¹ *
          (lawKP ct m ρ ms ((k : ℕ) + 1) x M u' t t' * g ω x M t t' u')
      = ∑ u' ∈ ct.ubox, ∑ u ∈ claim_high_bands_deleted_T ct (ms.s.band k) u',
        (claim_high_bands_deleted_Pc ct (ms.s.band k) * ct.Y)⁻¹ *
          (lawKP ct m ρ ms ((k : ℕ) + 1) x M u' t t' * g ω x M t t' u') := by
    refine Finset.sum_comm' fun u u' => ?_
    simp only [claim_high_bands_deleted_T_mem]
    constructor
    · rintro ⟨hu, hu', hvu⟩; exact ⟨⟨hu, fun h hh => (hvu h hh).symm⟩, hu'⟩
    · rintro ⟨⟨hu, huv⟩, hu'⟩; exact ⟨hu, hu', fun h hh => (huv h hh).symm⟩
  rw [hswap]
  refine Finset.sum_congr rfl fun u' hu' => ?_
  rw [Finset.sum_const, nsmul_eq_mul, claim_high_bands_deleted_T_card ct _ u' hu']
  rw [hg]
  field_simp


theorem gbStepP  (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y)
    (hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, jwP ct m ρ x M ≤ 2) {N : ℕ}
    (ms : MSched ct.H N q) (hOK : ct.SchedOK ms.s) (hINT : INTP ct ms)
    (ι : Fin q → Bool) (ω : Fin N → Bool) (j : Fin N) (l : ℕ) (c4 : ℝ) :
    QwP ct m ρ ms ι ω ((j : ℕ) + 1) l c4 ≤
      QwP ct m ρ ms ι ω j l c4 + 4 * ((ct.G (ms.s.band j) : ℝ) / ct.R (ms.s.band j)) := by
  set bb : Fin ct.H := ms.s.band j with hbb
  have hsort := hINT.1
  have hband : ∀ i : Fin N, (i : ℕ) < (j : ℕ) → (ms.s.band i : ℕ) ≤ (bb : ℕ) := by
    intro i hi; exact hsort i j (Fin.le_def.2 hi.le)
  set F : ℤ → ℕ → (Fin N → ℕ) → (Fin N → ℕ) → (Fin ct.H → ℕ) → ℤ → ℝ :=
    fun x M t t' u n => (ct.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range ct.Y, mkP ct m ρ ι l c4
      (ct.zc ms.s x M u t t' (claim_high_bands_deleted_wcut ω j) + ct.q bb M * n + (ct.Q : ℤ) * y)
    with hF
  have hmk0 : ∀ n, 0 ≤ mkP ct m ρ ι l c4 n := by
    intro n; unfold mkP; split_ifs <;> norm_num
  have hmk1 : ∀ n, mkP ct m ρ ι l c4 n ≤ 1 := by
    intro n; unfold mkP; split_ifs <;> norm_num
  have hYr : (0 : ℝ) < ct.Y := by exact_mod_cast hY
  have hF0 : ∀ x M t t' u n, 0 ≤ F x M t t' u n := fun x M t t' u n =>
    mul_nonneg (inv_nonneg.2 hYr.le) (Finset.sum_nonneg fun y _ => hmk0 _)
  have hF1 : ∀ x M t t' u n, F x M t t' u n ≤ 1 := by
    intro x M t t' u n
    simp only [hF]
    rw [inv_mul_le_iff₀ hYr]
    calc _ ≤ ∑ y ∈ Finset.range ct.Y, (1 : ℝ) := Finset.sum_le_sum fun y _ => hmk1 _
      _ = ct.Y * 1 := by simp
  have hFb : ∀ x M t t' w (v : ℕ) n, w bb = 0 →
      F x M t t' (Function.update w bb v) n = F x M t t' w (n + v) := by
    intro x M t t' w v n hw
    simp only [hF]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [claim_high_bands_deleted_zc_coord ct ms.s x M w bb hw v t t']
    congr 1; push_cast; ring
  have hAj : ∀ x M u t t', AwP ct m ρ ms ι ω j l c4 x M u t t' = F x M t t' u 0 := by
    intro x M u t t'
    simp only [hF, AwP, mul_zero, add_zero]
  have hAj1 : ∀ x M u t t' (a b : ℕ), AwP ct m ρ ms ι ω ((j : ℕ) + 1) l c4 x M u
      (Function.update t j a) (Function.update t' j b) =
      if ω j then F x M t t' u ((a : ℤ) - b) else F x M t t' u 0 := by
    intro x M u t t' a b
    unfold AwP
    rw [claim_high_bands_deleted_zc_cut]
    split_ifs with hω
    · rfl
    · simp only [hF, mul_zero, add_zero]
  have hDsum : ∀ x M u t t', ∑ a ∈ Finset.range (ct.G bb),
      DP ct m ρ ms j x M u t t' a = 1 := fun x M u t t' =>
    DP_sum ct m ρ hG ms j x M u t t'
  have hD0 : ∀ x M u t t' a, 0 ≤ DP ct m ρ ms j x M u t t' a :=
    fun x M u t t' a => DP_nonneg ct m ρ ms j x M u t t' a
  -- per `(x, M)`
  have hxM : ∀ x M, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
      lawKP ct m ρ ms ((j : ℕ) + 1) x M u t t' *
        AwP ct m ρ ms ι ω ((j : ℕ) + 1) l c4 x M u t t' ≤
      ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
        lawKP ct m ρ ms j x M u t t' *
          AwP ct m ρ ms ι ω j l c4 x M u t t' +
      2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
        lawKP ct m ρ ms j x M u t t' := by
    intro x M
    have hre : ∀ u, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
        lawKP ct m ρ ms ((j : ℕ) + 1) x M u t t' *
          AwP ct m ρ ms ι ω ((j : ℕ) + 1) l c4 x M u t t' =
        ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKP ct m ρ ms j x M u t t' *
          ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            DP ct m ρ ms j x M u t t' a *
              DP ct m ρ ms j x M u t t' b *
                (if ω j then F x M t t' u ((a : ℤ) - b) else F x M t t' u 0) := by
      intro u
      rw [reindexP ct m ρ hG ms hOK hsort j x M u]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hAj1]
    rw [Finset.sum_congr rfl fun u _ => hre u]
    have hGR0 : (0 : ℝ) ≤ 2 * ((ct.G bb : ℝ) / ct.R bb) := by positivity
    by_cases hω : ω j = true
    · simp only [hω, if_true]
      -- move `u` inside
      rw [claim_high_bands_deleted_sum3]
      have hL0 : ∀ u t t', 0 ≤ lawKP ct m ρ ms j x M u t t' :=
        fun u t t' => lawKP_nonneg ct m ρ ms j x M u t t'
      have key : ∀ t ∈ ct.tbox ms.s, ∀ t' ∈ ct.tbox ms.s, ∑ u ∈ ct.ubox,
          lawKP ct m ρ ms j x M u t t' *
            ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              DP ct m ρ ms j x M u t t' a *
                DP ct m ρ ms j x M u t t' b * F x M t t' u ((a : ℤ) - b)
          ≤ ∑ u ∈ ct.ubox, lawKP ct m ρ ms j x M u t t' * F x M t t' u 0 +
            2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, lawKP ct m ρ ms j x M u t t' := by
        intro t _ t' _
        set c : ℕ → ℕ → (Fin ct.H → ℕ) → ℝ := fun a b u =>
          lawKP ct m ρ ms j x M u t t' *
            (DP ct m ρ ms j x M u t t' a * DP ct m ρ ms j x M u t t' b)
          with hc
        have hcb : ∀ a b u v, (∀ i, i ≠ bb → u i = v i) → c a b u = c a b v := by
          intro a b u v huv
          have hagree : ∀ h : Fin ct.H, (h : ℕ) < (bb : ℕ) → v h = u h :=
            fun h hh => (huv h (fun e => by rw [e] at hh; exact lt_irrefl _ hh)).symm
          simp only [hc, DP]
          rw [lawKP_agree ct m ρ ms j bb hband x M u v hagree t t',
            claim_high_bands_deleted_cornerPos_agree ct ms.s j x M u v
              (fun h hh => hagree h (Fin.lt_def.1 hh)) t t']
        have hc0 : ∀ a b u, 0 ≤ c a b u := fun a b u =>
          mul_nonneg (hL0 u t t') (mul_nonneg (hD0 x M u t t' a) (hD0 x M u t t' b))
        have hab : ∀ a ∈ Finset.range (ct.G bb), ∀ b ∈ Finset.range (ct.G bb),
            ∑ u ∈ ct.ubox, c a b u * F x M t t' u ((a : ℤ) - b) ≤
              ∑ u ∈ ct.ubox, c a b u * F x M t t' u 0 +
                2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, c a b u := by
          intro a ha b hb
          have h := claim_high_bands_deleted_absorb ct bb (hR bb) (c a b) (hc0 a b) (hcb a b)
            (F x M t t') (hF0 x M t t') (hF1 x M t t') (hFb x M t t') ((a : ℤ) - b)
          have hab' : |((((a : ℤ) - b) : ℤ) : ℝ)| ≤ ct.G bb := by
            have h1 := Finset.mem_range.1 ha
            have h2 := Finset.mem_range.1 hb
            push_cast
            rw [abs_le]; constructor
            · have : (a : ℝ) ≥ 0 := Nat.cast_nonneg _
              have : (b : ℝ) < ct.G bb := by exact_mod_cast h2
              linarith
            · have : (b : ℝ) ≥ 0 := Nat.cast_nonneg _
              have : (a : ℝ) < ct.G bb := by exact_mod_cast h1
              linarith
          have hcs : 0 ≤ ∑ u ∈ ct.ubox, c a b u := Finset.sum_nonneg fun u _ => hc0 a b u
          have hRr : (0 : ℝ) < ct.R bb := by exact_mod_cast hR bb
          have : 2 * |((((a : ℤ) - b) : ℤ) : ℝ)| / ct.R bb * ∑ u ∈ ct.ubox, c a b u ≤
              2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, c a b u := by
            apply mul_le_mul_of_nonneg_right _ hcs
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hab' hRr.le) (by norm_num)
          linarith
        have e1 : ∑ u ∈ ct.ubox, lawKP ct m ρ ms j x M u t t' *
            ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              DP ct m ρ ms j x M u t t' a *
                DP ct m ρ ms j x M u t t' b * F x M t t' u ((a : ℤ) - b) =
            ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              ∑ u ∈ ct.ubox, c a b u * F x M t t' u ((a : ℤ) - b) := by
          simp only [Finset.mul_sum]
          rw [claim_high_bands_deleted_sum3]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun u _ => ?_
          simp only [hc]; ring
        have hDD : ∀ u, ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            DP ct m ρ ms j x M u t t' a *
              DP ct m ρ ms j x M u t t' b = 1 := by
          intro u
          rw [← Finset.sum_mul_sum, hDsum]; norm_num
        have e2 : ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            ∑ u ∈ ct.ubox, c a b u * F x M t t' u 0 =
            ∑ u ∈ ct.ubox, lawKP ct m ρ ms j x M u t t' * F x M t t' u 0 := by
          rw [← claim_high_bands_deleted_sum3]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [hc]
          have := hDD u
          calc _ = lawKP ct m ρ ms j x M u t t' * F x M t t' u 0 *
                ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
                  DP ct m ρ ms j x M u t t' a *
                    DP ct m ρ ms j x M u t t' b := by
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                ring
            _ = _ := by rw [this, mul_one]
        have e3 : ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            ∑ u ∈ ct.ubox, c a b u = ∑ u ∈ ct.ubox, lawKP ct m ρ ms j x M u t t' := by
          rw [← claim_high_bands_deleted_sum3]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [hc]
          simp only [← Finset.mul_sum, ← Finset.sum_mul, hDsum, mul_one]
        rw [e1]
        calc _ ≤ ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              (∑ u ∈ ct.ubox, c a b u * F x M t t' u 0 +
                2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, c a b u) :=
              Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hab a ha b hb
          _ = _ := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
              rw [e2, e3]
      calc _ ≤ ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
            (∑ u ∈ ct.ubox, lawKP ct m ρ ms j x M u t t' * F x M t t' u 0 +
              2 * ((ct.G bb : ℝ) / ct.R bb) *
                ∑ u ∈ ct.ubox, lawKP ct m ρ ms j x M u t t') :=
            Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun t' ht' => key t ht t' ht'
        _ = _ := by
            have s1 := claim_high_bands_deleted_sum3 ct.ubox (ct.tbox ms.s) (ct.tbox ms.s)
              (fun u t t' => lawKP ct m ρ ms j x M u t t' * F x M t t' u 0)
            have s2 := claim_high_bands_deleted_sum3 ct.ubox (ct.tbox ms.s) (ct.tbox ms.s)
              (fun u t t' => lawKP ct m ρ ms j x M u t t')
            simp only [hAj]
            rw [s1, s2]
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
    · have hωf : ω j = false := by simpa using hω
      simp only [hωf, Bool.false_eq_true, if_false]
      have hsame : ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
          lawKP ct m ρ ms j x M u t t' *
            ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              DP ct m ρ ms j x M u t t' a *
                DP ct m ρ ms j x M u t t' b * F x M t t' u 0 =
          ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
            lawKP ct m ρ ms j x M u t t' *
              AwP ct m ρ ms ι ω j l c4 x M u t t' := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun t' _ => ?_
        rw [hAj]
        congr 1
        have hDD : ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            DP ct m ρ ms j x M u t t' a *
              DP ct m ρ ms j x M u t t' b = 1 := by
          rw [← Finset.sum_mul_sum, hDsum]; norm_num
        simp only [← Finset.sum_mul]
        rw [hDD, one_mul]
      rw [hsame]
      have : 0 ≤ ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
          lawKP ct m ρ ms j x M u t t' :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
          lawKP_nonneg ct m ρ ms j x M u t t'
      nlinarith
  -- sum over `(x, M)`
  have hmass := massLeP ct m ρ hR hG hjw ms hOK hsort j j.2.le
  unfold QwP
  calc _ ≤ ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset,
        (∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
          lawKP ct m ρ ms j x M u t t' *
            AwP ct m ρ ms ι ω j l c4 x M u t t' +
        2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
          lawKP ct m ρ ms j x M u t t') :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hxM x M
    _ = (∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset,
          ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
            lawKP ct m ρ ms j x M u t t' *
              AwP ct m ρ ms ι ω j l c4 x M u t t') +
        2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn),
          ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
            lawKP ct m ρ ms j x M u t t' := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by
        have hGR0 : (0 : ℝ) ≤ 2 * ((ct.G bb : ℝ) / ct.R bb) := by positivity
        have := mul_le_mul_of_nonneg_left hmass hGR0
        linarith


theorem lawKP0Sum (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (ms : MSched ct.H N q) (x : ℤ) (M : ℕ)
    (c : (Fin ct.H → ℕ) → ℝ) :
    ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
      lawKP ct m ρ ms 0 x M u t t' * c u =
        jwP ct m ρ x M * ((∏ h : Fin ct.H, (ct.R h : ℝ))⁻¹ * ∑ u ∈ ct.ubox, c u) := by
  have h0t : (0 : Fin N → ℕ) ∈ ct.tbox ms.s := by
    unfold Ctx.tbox; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  simp only [lawKP0 ct m ρ ms]
  have hts : ∀ c' : ℝ, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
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
  have e : ∀ u, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
      jwP ct m ρ x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) * c u
      = jwP ct m ρ x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * c u := by
    intro u
    rw [← hts (jwP ct m ρ x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * c u)]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    ring
  rw [Finset.sum_congr rfl fun u _ => e u, ← Finset.mul_sum, Finset.prod_inv_distrib]
  ring

theorem gbZeroP  (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (ms : MSched ct.H N q) (ι : Fin q → Bool) (ω : Fin N → Bool) (l : ℕ) (c4 : ℝ) :
    QwP ct m ρ ms ι ω 0 l c4 ≤
      ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, jwP ct m ρ x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            H4.dist1 (((ct.P.eval ((m : ℤ) * ct.pos x M uy.1 uy.2 + ρ ι) : ℤ) : ℝ) / (ct.b : ℝ) ^ l)
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) := by
  unfold QwP
  have hcut : claim_high_bands_deleted_wcut ω 0 = fun _ => false := by
    funext i; unfold claim_high_bands_deleted_wcut; simp
  have hA : ∀ x M u t t', AwP ct m ρ ms ι ω 0 l c4 x M u t t' =
      (ct.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range ct.Y, mkP ct m ρ ι l c4 (ct.pos x M u y) := by
    intro x M u t t'
    unfold AwP
    rw [hcut]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold Ctx.zc Ctx.pos
    simp
  simp only [hA]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ =>
    lawKP0Sum ct m ρ hR hG ms x M _]
  rw [show (2 * (ct.Xn : ℤ)) = ((2 * ct.Xn : ℕ) : ℤ) by push_cast; ring,
    claim_high_bands_deleted_Ico_cast]
  have hcard : ∀ (x : ℤ) (M : ℕ), (∏ h : Fin ct.H, (ct.R h : ℝ))⁻¹ * ∑ u ∈ ct.ubox,
      (ct.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range ct.Y, mkP ct m ρ ι l c4 (ct.pos x M u y) =
      (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            H4.dist1 (((ct.P.eval ((m : ℤ) * ct.pos x M uy.1 uy.2 + ρ ι) : ℤ) : ℝ) / (ct.b : ℝ) ^ l)
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) := by
    intro x M
    rw [← Finset.mul_sum]
    have : ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, mkP ct m ρ ι l c4 (ct.pos x M u y)
        = (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            H4.dist1 (((ct.P.eval ((m : ℤ) * ct.pos x M uy.1 uy.2 + ρ ι) : ℤ) : ℝ) / (ct.b : ℝ) ^ l)
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) := by
      rw [← Finset.sum_product' (f := fun u y => mkP ct m ρ ι l c4 (ct.pos x M u y))]
      unfold mkP
      rw [Finset.sum_boole]
    rw [this]
    field_simp
  simp only [hcard]
  have hden : 0 ≤ (∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y :=
    mul_nonneg (Finset.prod_nonneg fun h _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  simp only [mul_div_assoc]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
  · intro x _ _
    exact Finset.sum_nonneg fun M _ => mul_nonneg
      (jwP_nonneg ct m ρ _ _) (div_nonneg (Nat.cast_nonneg _) hden)


theorem guardBackwardP 
    (hR : ∀ h, 1 ≤ ct.R h) (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y)
    (hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, jwP ct m ρ x M ≤ 2) {N : ℕ}
    (ms : MSched ct.H N q) (hOK : ct.SchedOK ms.s) (hINT : INTP ct ms)
    (k : Fin N) (c4 : ℝ) :
    ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s,
      ∑ t' ∈ ct.tbox ms.s, lawKP ct m ρ ms ((k : ℕ) + 1) x M u t t' *
        mfracP ct m ρ ms k c4 x M u t t'
    ≤ 2 ^ N * (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, jwP ct m ρ x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            H4.dist1 (((ct.P.eval ((m : ℤ) * ct.pos x M uy.1 uy.2 + ρ (ms.lab k)) : ℤ) : ℝ) / (ct.b : ℝ) ^ (ms.s.lo k))
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y)
        + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) := by
  have hstepw : ∀ ω, ∀ j ≤ N, QwP ct m ρ ms (ms.lab k) ω j (ms.s.lo k) c4 ≤
      QwP ct m ρ ms (ms.lab k) ω 0 (ms.s.lo k) c4 + 4 * j * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by
    intro ω j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := gbStepP ct m ρ hR hG hY hjw ms hOK hINT (ms.lab k) ω ⟨j, hj⟩ (ms.s.lo k) c4
      have h2 := ih (by omega)
      have h3 : (ct.G (ms.s.band ⟨j, hj⟩) : ℝ) / ct.R (ms.s.band ⟨j, hj⟩) ≤
          ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h :=
        Finset.single_le_sum (f := fun h : Fin ct.H => (ct.G h : ℝ) / ct.R h)
          (fun h _ => by positivity) (Finset.mem_univ _)
      push_cast
      simp only [] at h1
      linarith
  have hsum0 : 0 ≤ ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by positivity
  set Gd := ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, jwP ct m ρ x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            H4.dist1 (((ct.P.eval ((m : ℤ) * ct.pos x M uy.1 uy.2 + ρ (ms.lab k)) : ℤ) : ℝ) / (ct.b : ℝ) ^ (ms.s.lo k))
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) with hGd
  have hone : ∀ ω, QwP ct m ρ ms (ms.lab k) ω ((k : ℕ) + 1) (ms.s.lo k) c4 ≤
      Gd + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by
    intro ω
    have h1 := hstepw ω ((k : ℕ) + 1) (by omega)
    have h2 := gbZeroP ct m ρ hR hG ms (ms.lab k) ω (ms.s.lo k) c4
    have hk : ((k : ℕ) + 1 : ℝ) ≤ N := by exact_mod_cast k.2
    push_cast at h1
    nlinarith
  refine (gbUnionP ct m ρ hR hY ms hINT k c4).trans ?_
  calc _ ≤ ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        (Gd + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) := Finset.sum_le_sum fun ω _ => hone ω
    _ = (claim_high_bands_deleted_Om (N := N) (k : ℕ)).card *
        (Gd + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ N * (Gd + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) := by
        apply mul_le_mul_of_nonneg_right _ ?_
        · have := Finset.card_le_univ (claim_high_bands_deleted_Om (N := N) (k : ℕ))
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
          exact_mod_cast this
        · have hGd0 : 0 ≤ Gd := by
            rw [hGd]
            exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ =>
              div_nonneg (mul_nonneg (jwP_nonneg ct m ρ _ _)
                (Nat.cast_nonneg _)) (by positivity)
          positivity


end MC

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MC.gbUnionP
#print axioms H4P.HL.UR.DC.IntMC.MC.gbStepP
#print axioms H4P.HL.UR.DC.IntMC.MC.gbZeroP
#print axioms H4P.HL.UR.DC.IntMC.MC.guardBackwardP
