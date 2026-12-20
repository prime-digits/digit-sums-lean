import DigitSums.H4P.HL.UR.CubeBox.IntMCHighF
import DigitSums.H4P.HL.UR.CubeBox.IntMCQD2_High

/-!
# App. G, d = 2, §6 cancellation (MCQD3): pointwise word agreement and the guard stage

Port of `IntMC.MC.wordAgreeP` (`IntMCHighE`) and of the backward guard integration of
`IntMCHighF` (`gbUnionP`, `gbStepP`, `lawKP0Sum`, `gbZeroP`, `guardBackwardP`) to the d = 2 family
law `MQH.lawKQ` (`(x, M)` from the IntQ law `C2.jw` on `C2.Mset`).

The d = 2 support predicate is that of the IntQ weight of `P` itself (`C2.W ct 1 x M ≠ 0`):
`CSAtQ` is INT (6) / `claim_cauchy_step` for the label polynomial `P(m · + ρ ι)` on that support.
At d = 2 this is enough: the second-order remainder of `P(m · + ρ)` is `a₂ m² w²`, so the active
slot of `P` controls it up to the factor `m² < b²` (`IntMCQD3_Cauchy`).

PROVED here (no `sorry`): `MQC.wordAgreeQ`, `MQC.gbUnionQ`, `MQC.gbStepQ`, `MQC.lawKQ0Sum`,
`MQC.gbZeroQ`, `MQC.guardBackwardQ`. The law-free pieces (`MC.innerDiffP`, `MC.mfracP`, `MC.mkP`,
`MC.AwP`, `MC.DP`) are reused.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open H4.Int H4.IntU H4.IntQ
open H4P.HL.UR.DC.IntMC.MC
open scoped Classical

namespace MQC

open MQH

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

/-- (d = 2) INT (6) (`claim_cauchy_step`) for the label `ι`: on the support of `W⁺`, a shift by
`q_h Δt` with `Δt` in the tent of the label's draw law (8) leaves the word `[lo, hi)` of
`P(m n + ρ ι)` unchanged unless `P(m n + ρ ι)/b^{lo}` is within `X^{-c4}` of an integer. -/
def CSAtQ (ι : Fin q → Bool) (c4 : ℝ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x < 4 * (ct.Xn : ℤ) → ∀ M ∈ C2.Mset ct, C2.W ct 1 x M ≠ 0 →
  ∀ (hh : Fin ct.H) (lo hi : ℕ), ct.bd.bot hh ≤ lo → hi ≤ ct.bd.top hh →
    ct.wd hh ≤ (hi : ℝ) - lo → (hi : ℝ) - lo ≤ 3 * ct.wd hh →
  ∀ (v : Fin ct.H → ℤ), (∀ i, (|v i| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20)) →
  ∀ (uh : ℤ), (|uh| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20) →
  ∀ (ul : Fin ct.H → ℕ), (∀ i, ul i < ct.R i) → ∀ y < ct.Y,
  ∀ Δt : ℤ, |Δt| < ct.G hh →
    (∀ α ∈ (labCtx ct m ρ ι).monos hh, H4.dist1 ((labCtx ct m ρ ι).fco hh M hi
      (x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0)) α * Δt) ≤
        2 * (labCtx ct m ρ ι).dco hh α) →
    ((ct.b : ℝ) ^ ct.ν) ^ (-c4) < H4.dist1 (((ct.P.eval ((m : ℤ) *
      (x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0) + ct.q hh M * uh
        + ∑ i : Fin ct.H, (if hh < i then ct.q i M * (ul i : ℤ) else 0) + (ct.Q : ℤ) * y)
        + ρ ι) : ℤ) : ℝ) / (ct.b : ℝ) ^ lo) →
    H4.word ct.b lo hi (ct.P.eval ((m : ℤ) *
      ((x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0) + ct.q hh M * uh
        + ∑ i : Fin ct.H, (if hh < i then ct.q i M * (ul i : ℤ) else 0) + (ct.Q : ℤ) * y)
        + ct.q hh M * Δt) + ρ ι)) =
      H4.word ct.b lo hi (ct.P.eval ((m : ℤ) *
        (x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0) + ct.q hh M * uh
          + ∑ i : Fin ct.H, (if hh < i then ct.q i M * (ul i : ℤ) else 0) + (ct.Q : ℤ) * y)
          + ρ ι))

/-- `CSAt` for the step's label applied to an acting unmarked pair of a stage-`(k+1)` sample. -/
theorem wordAgreeQ (hb2 : 2 ≤ ct.b) (hR : ∀ h, 1 ≤ ct.R h)
    (hY : 1 ≤ ct.Y) {N : ℕ} (ms : MSched ct.H N q) (hOK : ct.SchedOK ms.s)
    (hINT : INTP ct ms) (k : Fin N) (c4 : ℝ) (x : ℤ) (M : ℕ)
    (hM : M ∈ C2.Mset ct) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ht : t ∈ ct.tbox ms.s)
    (ht' : t' ∈ ct.tbox ms.s)
    (hL : lawKQ ct m ρ ms ((k : ℕ) + 1) x M u t t' ≠ 0)
    (hsmall : ∀ i : Fin ct.H, (ct.R i : ℝ) + N * ct.G i ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20))
    (hCS : CSAtQ ct m ρ (ms.lab k) c4) :
    ∀ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u, ∀ y < ct.Y,
      ∀ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ), claim_high_bands_deleted_acts ct ms.s k ω →
        ct.Xr ^ (-c4) < H4.dist1 (((ct.P.eval ((m : ℤ) * (ct.zc ms.s x M u' t t' ω + (ct.Q : ℤ) * y)
          + ρ (ms.lab k)) : ℤ) : ℝ) / (ct.b : ℝ) ^ (ms.s.lo k)) →
        H4.word ct.b (ms.s.lo k) (ms.s.hi k) (ct.P.eval ((m : ℤ) *
            (ct.zc ms.s x M u' t t' (Function.update ω k true) + (ct.Q : ℤ) * y) + ρ (ms.lab k))) =
          H4.word ct.b (ms.s.lo k) (ms.s.hi k) (ct.P.eval ((m : ℤ) *
            (ct.zc ms.s x M u' t t' ω + (ct.Q : ℤ) * y) + ρ (ms.lab k))) := by
  intro u' hu' y hy ω hω hact hunm
  have hωk : ω k = false := by
    simp only [claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    exact hω k le_rfl
  have hωb : ∀ j, ω j = true → ms.s.band j ≤ ms.s.band k := by
    intro j hj
    have hjk : (j : ℕ) < k := by
      by_contra hc
      simp only [claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rw [hω j (not_lt.1 hc)] at hj; exact Bool.false_ne_true hj
    exact hINT.1 j k (Fin.le_def.2 hjk.le)
  obtain ⟨hu'b, hu'u⟩ := (claim_high_bands_deleted_T_mem ct _ u u').1 hu'
  unfold lawKQ at hL
  have hjw : C2.jw ct x M ≠ 0 := fun h => hL (by rw [h]; simp)
  have hprod := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hL) k (Finset.mem_univ k)
  rw [if_pos (Nat.lt_succ_self _)] at hprod
  have hd1 := left_ne_zero_of_mul hprod
  have hd2 := right_ne_zero_of_mul hprod
  have hWx : (0 ≤ x ∧ x < 4 * (ct.Xn : ℤ)) ∧ C2.W ct 1 x M ≠ 0 := by
    unfold C2.jw C2.Wext at hjw
    by_cases hc : 0 ≤ x ∧ x < 4 * (ct.Xn : ℤ)
    · rw [if_pos hc] at hjw
      exact ⟨hc, fun h => hjw (by rw [h]; simp)⟩
    · rw [if_neg hc] at hjw; simp at hjw
  have tk := claim_high_bands_deleted_tent_of_dlaw (labCtx ct m ρ (ms.lab k)) hb2 hR hY _ _ _ _ _ hd1
  have tk' := claim_high_bands_deleted_tent_of_dlaw (labCtx ct m ρ (ms.lab k)) hb2 hR hY _ _ _ _ _ hd2
  set hh : Fin ct.H := ms.s.band k with hhh
  set v : Fin ct.H → ℤ := fun i => (u' i : ℤ) + claim_high_bands_deleted_Dsh ct ms.s ω t t' i with hv
  set Δt : ℤ := (t k : ℤ) - t' k with hΔt
  have htk : t k < ct.G hh := Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht) k)
  have htk' : t' k < ct.G hh := Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht') k)
  have hD : ∀ i, (|claim_high_bands_deleted_Dsh ct ms.s ω t t' i| : ℝ) ≤ N * ct.G i := by
    intro i
    unfold claim_high_bands_deleted_Dsh
    push_cast
    calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j => ms.s.band j = i),
          |(if ω j then ((t j : ℝ) - t' j) else 0)| := by
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j => ms.s.band j = i), (ct.G i : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hbj : ms.s.band j = i := (Finset.mem_filter.1 hj).2
          have h1 := Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht) j)
          have h2 := Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht') j)
          rw [hbj] at h1 h2
          split_ifs
          · rw [abs_le]; constructor
            · have : (t' j : ℝ) < ct.G i := by exact_mod_cast h2
              linarith [Nat.cast_nonneg (α := ℝ) (t j)]
            · have : (t j : ℝ) < ct.G i := by exact_mod_cast h1
              linarith [Nat.cast_nonneg (α := ℝ) (t' j)]
          · simp
      _ ≤ N * ct.G i := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          have := Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun j => ms.s.band j = i)
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
  have hvb : ∀ i, (|v i| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20) := by
    intro i
    have hui : (u' i : ℝ) < ct.R i := by
      exact_mod_cast Finset.mem_range.1 ((Fintype.mem_piFinset.1 hu'b) i)
    calc (|v i| : ℝ) = |(u' i : ℝ) + claim_high_bands_deleted_Dsh ct ms.s ω t t' i| := by
          simp only [hv]; push_cast; rfl
      _ ≤ |(u' i : ℝ)| + |(claim_high_bands_deleted_Dsh ct ms.s ω t t' i : ℝ)| := abs_add_le _ _
      _ ≤ ct.R i + N * ct.G i := by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith [hD i]
      _ ≤ _ := hsmall i
  have hΔ : |Δt| < (ct.G hh : ℤ) := by rw [hΔt, abs_lt]; constructor <;> omega
  have htent : ∀ α ∈ (labCtx ct m ρ (ms.lab k)).monos hh, H4.dist1 ((labCtx ct m ρ (ms.lab k)).fco hh M
      (ms.s.hi k) (x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0)) α * Δt) ≤
        2 * (labCtx ct m ρ (ms.lab k)).dco hh α := by
    intro α hα
    rw [claim_high_bands_deleted_corner_eq ct ms.s hOK k x M u u' (fun i hi => hu'u i hi) t t' ω hact]
    have e : (labCtx ct m ρ (ms.lab k)).fco hh M (ms.s.hi k) (ct.cornerPos ms.s x M u t t' k) α *
        (Δt : ℝ) =
        (labCtx ct m ρ (ms.lab k)).fco hh M (ms.s.hi k) (ct.cornerPos ms.s x M u t t' k) α *
          (t k : ℝ) -
        (labCtx ct m ρ (ms.lab k)).fco hh M (ms.s.hi k) (ct.cornerPos ms.s x M u t t' k) α *
          (t' k : ℝ) := by
      rw [hΔt]; push_cast; ring
    rw [e]
    have := claim_high_bands_deleted_dist1_sub
      ((labCtx ct m ρ (ms.lab k)).fco hh M (ms.s.hi k) (ct.cornerPos ms.s x M u t t' k) α *
        (t k : ℝ))
      ((labCtx ct m ρ (ms.lab k)).fco hh M (ms.s.hi k) (ct.cornerPos ms.s x M u t t' k) α *
        (t' k : ℝ))
    linarith [tk α hα, tk' α hα]
  have hreg := claim_high_bands_deleted_regroup ct ms.s x M u' t t' ω hh hωb
  have hn : ct.zc ms.s x M u' t t' ω + (ct.Q : ℤ) * y =
      x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0) + ct.q hh M * v hh
        + ∑ i : Fin ct.H, (if hh < i then ct.q i M * (u' i : ℤ) else 0) + (ct.Q : ℤ) * y := by
    rw [hreg]
  have hn' : ct.zc ms.s x M u' t t' (Function.update ω k true) + (ct.Q : ℤ) * y =
      (x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0) + ct.q hh M * v hh
        + ∑ i : Fin ct.H, (if hh < i then ct.q i M * (u' i : ℤ) else 0) + (ct.Q : ℤ) * y)
        + ct.q hh M * Δt := by
    rw [claim_high_bands_deleted_zc_flip ct ms.s x M u' k t t' ω hωk, ← hn]; ring
  have hunm' := hunm
  rw [hn] at hunm'
  rw [hn', hn]
  exact hCS x hWx.1.1 hWx.1.2 M hM hWx.2 hh (ms.s.lo k) (ms.s.hi k) (hOK k).1 (hOK k).2.2.1
    (hOK k).2.2.2.1 (hINT.2.1 k) v hvb (v hh) (hvb hh) u'
    (fun i => Finset.mem_range.1 ((Fintype.mem_piFinset.1 hu'b) i)) y hy Δt hΔ htent hunm'

/-- the stage-`j` marked mass of copy `ω` (label `ι`). -/
noncomputable def QwQ {N : ℕ} (ms : MSched ct.H N q) (ι : Fin q → Bool) (ω : Fin N → Bool)
    (j l : ℕ) (c4 : ℝ) : ℝ :=
  ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s,
    ∑ t' ∈ ct.tbox ms.s, lawKQ ct m ρ ms j x M u t t' * AwP ct m ρ ms ι ω j l c4 x M u t t'

theorem gbUnionQ  (hR : ∀ h, 1 ≤ ct.R h)
    (hY : 1 ≤ ct.Y) {N : ℕ} (ms : MSched ct.H N q) (hINT : INTP ct ms)
    (k : Fin N) (c4 : ℝ) :
    ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s,
      ∑ t' ∈ ct.tbox ms.s, lawKQ ct m ρ ms ((k : ℕ) + 1) x M u t t' *
        mfracP ct m ρ ms k c4 x M u t t'
    ≤ ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        QwQ ct m ρ ms (ms.lab k) ω ((k : ℕ) + 1) (ms.s.lo k) c4 := by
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
  have hL0 : ∀ x M u t t', 0 ≤ lawKQ ct m ρ ms ((k : ℕ) + 1) x M u t t' :=
    fun x M u t t' => lawKQ_nonneg ct m ρ ms _ x M u t t'
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
    Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ =>
      mul_le_mul_of_nonneg_left (hpt x M u t t') (hL0 x M u t t')).trans (le_of_eq ?_)
  have hdist : ∀ x M u t t', lawKQ ct m ρ ms ((k : ℕ) + 1) x M u t t' *
      ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        (claim_high_bands_deleted_Pc ct (ms.s.band k) * ct.Y)⁻¹ *
          ∑ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u, g ω x M t t' u' =
      ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        lawKQ ct m ρ ms ((k : ℕ) + 1) x M u t t' *
        ((claim_high_bands_deleted_Pc ct (ms.s.band k) * ct.Y)⁻¹ *
          ∑ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u, g ω x M t t' u') :=
    fun x M u t t' => Finset.mul_sum _ _ _
  simp only [hdist]
  rw [claim_high_bands_deleted_sum6]
  refine Finset.sum_congr rfl fun ω hω => ?_
  unfold QwQ AwP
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
  have e1 : ∀ u ∈ ct.ubox, lawKQ ct m ρ ms ((k : ℕ) + 1) x M u t t' *
      ((claim_high_bands_deleted_Pc ct (ms.s.band k) * ct.Y)⁻¹ *
        ∑ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u, g ω x M t t' u') =
      ∑ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u,
        (claim_high_bands_deleted_Pc ct (ms.s.band k) * ct.Y)⁻¹ *
          (lawKQ ct m ρ ms ((k : ℕ) + 1) x M u' t t' * g ω x M t t' u') := by
    intro u hu
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' hu' => ?_
    have hagree := ((claim_high_bands_deleted_T_mem ct _ u u').1 hu').2
    rw [lawKQ_agree ct m ρ ms ((k : ℕ) + 1) (ms.s.band k) hband x M u u' hagree t t']
    ring
  rw [Finset.sum_congr rfl e1]
  have hswap : ∑ u ∈ ct.ubox, ∑ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u,
        (claim_high_bands_deleted_Pc ct (ms.s.band k) * ct.Y)⁻¹ *
          (lawKQ ct m ρ ms ((k : ℕ) + 1) x M u' t t' * g ω x M t t' u')
      = ∑ u' ∈ ct.ubox, ∑ u ∈ claim_high_bands_deleted_T ct (ms.s.band k) u',
        (claim_high_bands_deleted_Pc ct (ms.s.band k) * ct.Y)⁻¹ *
          (lawKQ ct m ρ ms ((k : ℕ) + 1) x M u' t t' * g ω x M t t' u') := by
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


theorem gbStepQ  (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y)
    (hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M ≤ 2) {N : ℕ}
    (ms : MSched ct.H N q) (hOK : ct.SchedOK ms.s) (hINT : INTP ct ms)
    (ι : Fin q → Bool) (ω : Fin N → Bool) (j : Fin N) (l : ℕ) (c4 : ℝ) :
    QwQ ct m ρ ms ι ω ((j : ℕ) + 1) l c4 ≤
      QwQ ct m ρ ms ι ω j l c4 + 4 * ((ct.G (ms.s.band j) : ℝ) / ct.R (ms.s.band j)) := by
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
      lawKQ ct m ρ ms ((j : ℕ) + 1) x M u t t' *
        AwP ct m ρ ms ι ω ((j : ℕ) + 1) l c4 x M u t t' ≤
      ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
        lawKQ ct m ρ ms j x M u t t' *
          AwP ct m ρ ms ι ω j l c4 x M u t t' +
      2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
        lawKQ ct m ρ ms j x M u t t' := by
    intro x M
    have hre : ∀ u, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
        lawKQ ct m ρ ms ((j : ℕ) + 1) x M u t t' *
          AwP ct m ρ ms ι ω ((j : ℕ) + 1) l c4 x M u t t' =
        ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKQ ct m ρ ms j x M u t t' *
          ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            DP ct m ρ ms j x M u t t' a *
              DP ct m ρ ms j x M u t t' b *
                (if ω j then F x M t t' u ((a : ℤ) - b) else F x M t t' u 0) := by
      intro u
      rw [reindexQ ct m ρ hG ms hOK hsort j x M u]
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
      have hL0 : ∀ u t t', 0 ≤ lawKQ ct m ρ ms j x M u t t' :=
        fun u t t' => lawKQ_nonneg ct m ρ ms j x M u t t'
      have key : ∀ t ∈ ct.tbox ms.s, ∀ t' ∈ ct.tbox ms.s, ∑ u ∈ ct.ubox,
          lawKQ ct m ρ ms j x M u t t' *
            ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              DP ct m ρ ms j x M u t t' a *
                DP ct m ρ ms j x M u t t' b * F x M t t' u ((a : ℤ) - b)
          ≤ ∑ u ∈ ct.ubox, lawKQ ct m ρ ms j x M u t t' * F x M t t' u 0 +
            2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, lawKQ ct m ρ ms j x M u t t' := by
        intro t _ t' _
        set c : ℕ → ℕ → (Fin ct.H → ℕ) → ℝ := fun a b u =>
          lawKQ ct m ρ ms j x M u t t' *
            (DP ct m ρ ms j x M u t t' a * DP ct m ρ ms j x M u t t' b)
          with hc
        have hcb : ∀ a b u v, (∀ i, i ≠ bb → u i = v i) → c a b u = c a b v := by
          intro a b u v huv
          have hagree : ∀ h : Fin ct.H, (h : ℕ) < (bb : ℕ) → v h = u h :=
            fun h hh => (huv h (fun e => by rw [e] at hh; exact lt_irrefl _ hh)).symm
          simp only [hc, DP]
          rw [lawKQ_agree ct m ρ ms j bb hband x M u v hagree t t',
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
        have e1 : ∑ u ∈ ct.ubox, lawKQ ct m ρ ms j x M u t t' *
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
            ∑ u ∈ ct.ubox, lawKQ ct m ρ ms j x M u t t' * F x M t t' u 0 := by
          rw [← claim_high_bands_deleted_sum3]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [hc]
          have := hDD u
          calc _ = lawKQ ct m ρ ms j x M u t t' * F x M t t' u 0 *
                ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
                  DP ct m ρ ms j x M u t t' a *
                    DP ct m ρ ms j x M u t t' b := by
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                ring
            _ = _ := by rw [this, mul_one]
        have e3 : ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            ∑ u ∈ ct.ubox, c a b u = ∑ u ∈ ct.ubox, lawKQ ct m ρ ms j x M u t t' := by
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
            (∑ u ∈ ct.ubox, lawKQ ct m ρ ms j x M u t t' * F x M t t' u 0 +
              2 * ((ct.G bb : ℝ) / ct.R bb) *
                ∑ u ∈ ct.ubox, lawKQ ct m ρ ms j x M u t t') :=
            Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun t' ht' => key t ht t' ht'
        _ = _ := by
            have s1 := claim_high_bands_deleted_sum3 ct.ubox (ct.tbox ms.s) (ct.tbox ms.s)
              (fun u t t' => lawKQ ct m ρ ms j x M u t t' * F x M t t' u 0)
            have s2 := claim_high_bands_deleted_sum3 ct.ubox (ct.tbox ms.s) (ct.tbox ms.s)
              (fun u t t' => lawKQ ct m ρ ms j x M u t t')
            simp only [hAj]
            rw [s1, s2]
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
    · have hωf : ω j = false := by simpa using hω
      simp only [hωf, Bool.false_eq_true, if_false]
      have hsame : ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
          lawKQ ct m ρ ms j x M u t t' *
            ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              DP ct m ρ ms j x M u t t' a *
                DP ct m ρ ms j x M u t t' b * F x M t t' u 0 =
          ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
            lawKQ ct m ρ ms j x M u t t' *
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
          lawKQ ct m ρ ms j x M u t t' :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
          lawKQ_nonneg ct m ρ ms j x M u t t'
      nlinarith
  -- sum over `(x, M)`
  have hmass := massLeQ ct m ρ hR hG hjw ms hOK hsort j j.2.le
  unfold QwQ
  calc _ ≤ ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct),
        (∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
          lawKQ ct m ρ ms j x M u t t' *
            AwP ct m ρ ms ι ω j l c4 x M u t t' +
        2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
          lawKQ ct m ρ ms j x M u t t') :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hxM x M
    _ = (∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct),
          ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
            lawKQ ct m ρ ms j x M u t t' *
              AwP ct m ρ ms ι ω j l c4 x M u t t') +
        2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn),
          ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
            lawKQ ct m ρ ms j x M u t t' := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by
        have hGR0 : (0 : ℝ) ≤ 2 * ((ct.G bb : ℝ) / ct.R bb) := by positivity
        have := mul_le_mul_of_nonneg_left hmass hGR0
        linarith


theorem lawKQ0Sum (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (ms : MSched ct.H N q) (x : ℤ) (M : ℕ)
    (c : (Fin ct.H → ℕ) → ℝ) :
    ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
      lawKQ ct m ρ ms 0 x M u t t' * c u =
        C2.jw ct x M * ((∏ h : Fin ct.H, (ct.R h : ℝ))⁻¹ * ∑ u ∈ ct.ubox, c u) := by
  have h0t : (0 : Fin N → ℕ) ∈ ct.tbox ms.s := by
    unfold Ctx.tbox; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  simp only [lawKQ0 ct m ρ ms]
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
      C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) * c u
      = C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * c u := by
    intro u
    rw [← hts (C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * c u)]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    ring
  rw [Finset.sum_congr rfl fun u _ => e u, ← Finset.mul_sum, Finset.prod_inv_distrib]
  ring

theorem gbZeroQ  (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (ms : MSched ct.H N q) (ι : Fin q → Bool) (ω : Fin N → Bool) (l : ℕ) (c4 : ℝ) :
    QwQ ct m ρ ms ι ω 0 l c4 ≤
      ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            H4.dist1 (((ct.P.eval ((m : ℤ) * ct.pos x M uy.1 uy.2 + ρ ι) : ℤ) : ℝ) / (ct.b : ℝ) ^ l)
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) := by
  unfold QwQ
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
    lawKQ0Sum ct m ρ hR hG ms x M _]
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
      (C2.jw_nonneg ct _ _) (div_nonneg (Nat.cast_nonneg _) hden)


theorem guardBackwardQ 
    (hR : ∀ h, 1 ≤ ct.R h) (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y)
    (hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M ≤ 2) {N : ℕ}
    (ms : MSched ct.H N q) (hOK : ct.SchedOK ms.s) (hINT : INTP ct ms)
    (k : Fin N) (c4 : ℝ) :
    ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s,
      ∑ t' ∈ ct.tbox ms.s, lawKQ ct m ρ ms ((k : ℕ) + 1) x M u t t' *
        mfracP ct m ρ ms k c4 x M u t t'
    ≤ 2 ^ N * (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            H4.dist1 (((ct.P.eval ((m : ℤ) * ct.pos x M uy.1 uy.2 + ρ (ms.lab k)) : ℤ) : ℝ) / (ct.b : ℝ) ^ (ms.s.lo k))
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y)
        + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) := by
  have hstepw : ∀ ω, ∀ j ≤ N, QwQ ct m ρ ms (ms.lab k) ω j (ms.s.lo k) c4 ≤
      QwQ ct m ρ ms (ms.lab k) ω 0 (ms.s.lo k) c4 + 4 * j * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by
    intro ω j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := gbStepQ ct m ρ hR hG hY hjw ms hOK hINT (ms.lab k) ω ⟨j, hj⟩ (ms.s.lo k) c4
      have h2 := ih (by omega)
      have h3 : (ct.G (ms.s.band ⟨j, hj⟩) : ℝ) / ct.R (ms.s.band ⟨j, hj⟩) ≤
          ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h :=
        Finset.single_le_sum (f := fun h : Fin ct.H => (ct.G h : ℝ) / ct.R h)
          (fun h _ => by positivity) (Finset.mem_univ _)
      push_cast
      simp only [] at h1
      linarith
  have hsum0 : 0 ≤ ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by positivity
  set Gd := ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            H4.dist1 (((ct.P.eval ((m : ℤ) * ct.pos x M uy.1 uy.2 + ρ (ms.lab k)) : ℤ) : ℝ) / (ct.b : ℝ) ^ (ms.s.lo k))
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) with hGd
  have hone : ∀ ω, QwQ ct m ρ ms (ms.lab k) ω ((k : ℕ) + 1) (ms.s.lo k) c4 ≤
      Gd + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by
    intro ω
    have h1 := hstepw ω ((k : ℕ) + 1) (by omega)
    have h2 := gbZeroQ ct m ρ hR hG ms (ms.lab k) ω (ms.s.lo k) c4
    have hk : ((k : ℕ) + 1 : ℝ) ≤ N := by exact_mod_cast k.2
    push_cast at h1
    nlinarith
  refine (gbUnionQ ct m ρ hR hY ms hINT k c4).trans ?_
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
              div_nonneg (mul_nonneg (C2.jw_nonneg ct _ _)
                (Nat.cast_nonneg _)) (by positivity)
          positivity


end MQC

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.MQC.wordAgreeQ
#print axioms H4P.HL.UR.DC.IntMCQD2.MQC.guardBackwardQ
