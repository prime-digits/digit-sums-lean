import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_HCancel
import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ4_HCauchy

/-!
# App. G, pairs in degree `d = 2` (IntMCPQ4): `HCancelMCPQ` from a Cauchy-step and a mark node

Port of `IntMCPD_HCancel` (`hCancelMCPP_of_parts`) to the `d = 2` pair law `PMCQ.jwPPQ` on
`Q2.Mset`. The law-free pieces (`IntMCPD.PH.valPP`, `mfracPP`, `delsPP_succ`, `FdPP_succ`,
`pairEqPP`, `innerDiffPP`) are reused; `CSAtPQ` (INT (6) for the label `(i, ι)` on the support of
`PMCQ.WPPQ`), `wordAgreePQ`, `markPQ`, `cancelCtPQ` are generated from the `d ≥ 3` proofs by
`d1220-scripts/mcpq4_hcancel_xform.py`.

* nodes `CauchyStepMCPQ` (`CSAtPQ` for every label, `c40, η` before `P`) and `MarkMCPQ` (marked
  mass power-small), over `PRegimeQU 2`;
* **`hCancelMCPQ_of_parts : CauchyStepMCPQ → MarkMCPQ → HCancelMCPQ`** (PROVED).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

namespace PHQ

open H4P.HL.UR.DC.IntMCPD.PH

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

/-- INT (6) (`claim_cauchy_step`) for the pair label `lb = (i, ι)` at the pair `(k₁, k₂)`: on the
support of the `d = 2` pair weight `WPPQ`, a shift by `q_h Δt` with `Δt` in the tent of the label's
draw law (8) leaves the word `[lo, hi)` of `P(k_i (n + ρ ι))` unchanged unless
`P(k_i (n + ρ ι))/b^{lo}` is within `X^{-c4}` of an integer. -/
def CSAtPQ (k1 k2 : ℕ) (lb : Bool × (Fin q → Bool)) (c4 : ℝ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x < (pc.xN : ℤ) → ∀ M ∈ Q2.Mset pc, PMCQ.WPPQ pc ρ 1 x M k1 k2 ≠ 0 →
  ∀ (hh : Fin pc.base.H) (lo hi : ℕ), pc.bd.bot hh ≤ lo → hi ≤ pc.bd.top hh →
    pc.base.wd hh ≤ (hi : ℝ) - lo → (hi : ℝ) - lo ≤ 3 * pc.base.wd hh →
  ∀ (v : Fin pc.base.H → ℤ), (∀ i, (|v i| : ℝ) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (pc.base.Δ / 20)) →
  ∀ (uh : ℤ), (|uh| : ℝ) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (pc.base.Δ / 20) →
  ∀ (ul : Fin pc.base.H → ℕ), (∀ i, ul i < pc.base.R i) → ∀ y < pc.base.Y,
  ∀ Δt : ℤ, |Δt| < pc.base.G hh →
    (∀ α ∈ (PMC.labC pc ρ (kOf k1 k2 lb.1) lb.2).monos hh,
      H4.dist1 ((PMC.labC pc ρ (kOf k1 k2 lb.1) lb.2).fco hh M hi
        (x + ∑ i : Fin pc.base.H, (if i < hh then pc.base.q i M * v i else 0)) α * Δt) ≤
        2 * (PMC.labC pc ρ (kOf k1 k2 lb.1) lb.2).dco hh α) →
    ((pc.b : ℝ) ^ pc.ν) ^ (-c4) < H4.dist1 (((valPP pc ρ k1 k2 lb
      (x + ∑ i : Fin pc.base.H, (if i < hh then pc.base.q i M * v i else 0) + pc.base.q hh M * uh
        + ∑ i : Fin pc.base.H, (if hh < i then pc.base.q i M * (ul i : ℤ) else 0)
        + (pc.base.Q : ℤ) * y) : ℤ) : ℝ) / (pc.b : ℝ) ^ lo) →
    H4.word pc.b lo hi (valPP pc ρ k1 k2 lb
      ((x + ∑ i : Fin pc.base.H, (if i < hh then pc.base.q i M * v i else 0) + pc.base.q hh M * uh
        + ∑ i : Fin pc.base.H, (if hh < i then pc.base.q i M * (ul i : ℤ) else 0)
        + (pc.base.Q : ℤ) * y) + pc.base.q hh M * Δt)) =
      H4.word pc.b lo hi (valPP pc ρ k1 k2 lb
        (x + ∑ i : Fin pc.base.H, (if i < hh then pc.base.q i M * v i else 0)
          + pc.base.q hh M * uh
          + ∑ i : Fin pc.base.H, (if hh < i then pc.base.q i M * (ul i : ℤ) else 0)
          + (pc.base.Q : ℤ) * y))

set_option maxHeartbeats 2000000 in
/-- `CSAtPQ` for the step's label applied to an acting unmarked pair of a stage-`(k+1)` sample. -/
theorem wordAgreePQ (hb2 : 2 ≤ pc.b) (hR : ∀ h, 1 ≤ pc.base.R h)
    (hY : 1 ≤ pc.base.Y) {N : ℕ} (s : PMSched pc.H N q) (hOK : pc.base.SchedOK s.toSched)
    (hINT : INTPP pc s) (k : Fin N) (c4 : ℝ) (x : ℤ) (M k1 k2 : ℕ)
    (hM : M ∈ Q2.Mset pc) (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ)
    (ht : t ∈ PMC.tboxPP pc s) (ht' : t' ∈ PMC.tboxPP pc s)
    (hL : lawKPQ pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' ≠ 0)
    (hsmall : ∀ i : Fin pc.base.H, (pc.base.R i : ℝ) + N * pc.base.G i ≤
      ((pc.b : ℝ) ^ pc.ν) ^ (pc.base.Δ / 20))
    (hCS : CSAtPQ pc ρ k1 k2 (s.lab k) c4) :
    ∀ u' ∈ claim_high_bands_deleted_T pc.base (s.band k) u, ∀ y < pc.base.Y,
      ∀ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        claim_high_bands_deleted_acts pc.base s.toSched k ω →
        pc.base.Xr ^ (-c4) < H4.dist1 (((valPP pc ρ k1 k2 (s.lab k)
          (pc.base.zc s.toSched x M u' t t' ω + (pc.base.Q : ℤ) * y) : ℤ) : ℝ) /
            (pc.b : ℝ) ^ (s.lo k)) →
        H4.word pc.b (s.lo k) (s.hi k) (valPP pc ρ k1 k2 (s.lab k)
            (pc.base.zc s.toSched x M u' t t' (Function.update ω k true) + (pc.base.Q : ℤ) * y)) =
          H4.word pc.b (s.lo k) (s.hi k) (valPP pc ρ k1 k2 (s.lab k)
            (pc.base.zc s.toSched x M u' t t' ω + (pc.base.Q : ℤ) * y)) := by
  intro u' hu' y hy ω hω hact hunm
  have hωk : ω k = false := by
    simp only [claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    exact hω k le_rfl
  have hωb : ∀ j, ω j = true → s.band j ≤ s.band k := by
    intro j hj
    have hjk : (j : ℕ) < k := by
      by_contra hc
      simp only [claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rw [hω j (not_lt.1 hc)] at hj; exact Bool.false_ne_true hj
    exact hINT.1 j k (Fin.le_def.2 hjk.le)
  obtain ⟨hu'b, hu'u⟩ := (claim_high_bands_deleted_T_mem pc.base _ u u').1 hu'
  unfold lawKPQ at hL
  have hjw : PMCQ.jwPPQ pc ρ x M k1 k2 ≠ 0 := fun h => hL (by rw [h]; simp)
  have hprod := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hL) k (Finset.mem_univ k)
  rw [if_pos (Nat.lt_succ_self _)] at hprod
  have hd1 := left_ne_zero_of_mul hprod
  have hd2 := right_ne_zero_of_mul hprod
  have hWx : (0 ≤ x ∧ x < (pc.xN : ℤ)) ∧ PMCQ.WPPQ pc ρ 1 x M k1 k2 ≠ 0 := by
    unfold PMCQ.jwPPQ PMCQ.WextPPQ at hjw
    by_cases hc : 0 ≤ x ∧ x < (pc.xN : ℤ)
    · rw [if_pos hc] at hjw
      exact ⟨hc, fun h => hjw (by rw [h]; simp)⟩
    · rw [if_neg hc] at hjw; simp at hjw
  set L := PMC.labC pc ρ (kOf k1 k2 (s.lab k).1) (s.lab k).2 with hLdef
  have tk := claim_high_bands_deleted_tent_of_dlaw L hb2 hR hY _ _ _ _ _ hd1
  have tk' := claim_high_bands_deleted_tent_of_dlaw L hb2 hR hY _ _ _ _ _ hd2
  set hh : Fin pc.base.H := s.band k with hhh
  set v : Fin pc.base.H → ℤ := fun i =>
    (u' i : ℤ) + claim_high_bands_deleted_Dsh pc.base s.toSched ω t t' i with hv
  set Δt : ℤ := (t k : ℤ) - t' k with hΔt
  have htk : t k < pc.base.G hh := Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht) k)
  have htk' : t' k < pc.base.G hh := Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht') k)
  have hD : ∀ i, (|claim_high_bands_deleted_Dsh pc.base s.toSched ω t t' i| : ℝ) ≤
      N * pc.base.G i := by
    intro i
    unfold claim_high_bands_deleted_Dsh
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (pc.base.G i : ℝ)) fun j hj => ?_).trans ?_
    · have hbj : s.band j = i := (Finset.mem_filter.1 hj).2
      have h1 := Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht) j)
      have h2 := Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht') j)
      rw [hbj] at h1 h2
      split_ifs
      · rw [abs_le]; constructor
        · have : (t' j : ℝ) < pc.base.G i := by exact_mod_cast h2
          linarith [Nat.cast_nonneg (α := ℝ) (t j)]
        · have : (t j : ℝ) < pc.base.G i := by exact_mod_cast h1
          linarith [Nat.cast_nonneg (α := ℝ) (t' j)]
      · simp
    · rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      have hS : ∀ S : Finset (Fin N), (S.card : ℝ) ≤ N := fun S => by
        exact_mod_cast (Finset.card_le_univ S).trans (by rw [Fintype.card_fin])
      exact hS _
  have hvb : ∀ i, (|v i| : ℝ) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (pc.base.Δ / 20) := by
    intro i
    have hui : (u' i : ℝ) < pc.base.R i := by
      exact_mod_cast Finset.mem_range.1 ((Fintype.mem_piFinset.1 hu'b) i)
    calc (|v i| : ℝ) = |(u' i : ℝ) + claim_high_bands_deleted_Dsh pc.base s.toSched ω t t' i| := by
          simp only [hv]; push_cast; rfl
      _ ≤ |(u' i : ℝ)| + |(claim_high_bands_deleted_Dsh pc.base s.toSched ω t t' i : ℝ)| :=
          abs_add_le _ _
      _ ≤ pc.base.R i + N * pc.base.G i := by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith [hD i]
      _ ≤ _ := hsmall i
  have hΔ : |Δt| < (pc.base.G hh : ℤ) := by rw [hΔt, abs_lt]; constructor <;> omega
  have htent : ∀ α ∈ L.monos hh, H4.dist1 (L.fco hh M (s.hi k)
      (x + ∑ i : Fin pc.base.H, (if i < hh then pc.base.q i M * v i else 0)) α * Δt) ≤
        2 * L.dco hh α := by
    intro α hα
    rw [claim_high_bands_deleted_corner_eq pc.base s.toSched hOK k x M u u'
      (fun i hi => hu'u i hi) t t' ω hact]
    have e : L.fco hh M (s.hi k) (pc.base.cornerPos s.toSched x M u t t' k) α * (Δt : ℝ) =
        L.fco hh M (s.hi k) (pc.base.cornerPos s.toSched x M u t t' k) α * (t k : ℝ) -
        L.fco hh M (s.hi k) (pc.base.cornerPos s.toSched x M u t t' k) α * (t' k : ℝ) := by
      rw [hΔt]; push_cast; ring
    rw [e]
    have := claim_high_bands_deleted_dist1_sub
      (L.fco hh M (s.hi k) (pc.base.cornerPos s.toSched x M u t t' k) α * (t k : ℝ))
      (L.fco hh M (s.hi k) (pc.base.cornerPos s.toSched x M u t t' k) α * (t' k : ℝ))
    linarith [tk α hα, tk' α hα]
  have hreg := claim_high_bands_deleted_regroup pc.base s.toSched x M u' t t' ω hh hωb
  have hn : pc.base.zc s.toSched x M u' t t' ω + (pc.base.Q : ℤ) * y =
      x + ∑ i : Fin pc.base.H, (if i < hh then pc.base.q i M * v i else 0) + pc.base.q hh M * v hh
        + ∑ i : Fin pc.base.H, (if hh < i then pc.base.q i M * (u' i : ℤ) else 0)
        + (pc.base.Q : ℤ) * y := by
    rw [hreg]
  have hn' : pc.base.zc s.toSched x M u' t t' (Function.update ω k true) + (pc.base.Q : ℤ) * y =
      (x + ∑ i : Fin pc.base.H, (if i < hh then pc.base.q i M * v i else 0)
        + pc.base.q hh M * v hh
        + ∑ i : Fin pc.base.H, (if hh < i then pc.base.q i M * (u' i : ℤ) else 0)
        + (pc.base.Q : ℤ) * y) + pc.base.q hh M * Δt := by
    rw [claim_high_bands_deleted_zc_flip pc.base s.toSched x M u' k t t' ω hωk, ← hn]; ring
  have hunm' := hunm
  rw [hn] at hunm'
  rw [hn', hn]
  exact hCS x hWx.1.1 hWx.1.2 M hM hWx.2 hh (s.lo k) (s.hi k) (hOK k).1 (hOK k).2.2.1
    (hOK k).2.2.2.1 (hINT.2.1 k) v hvb (v hh) (hvb hh) u'
    (fun i => Finset.mem_range.1 ((Fintype.mem_piFinset.1 hu'b) i)) y hy Δt hΔ htent hunm'

/-- the marked mass of step `k` at the stage-`(k+1)` law (summed over the pair, `x ∈ [X, 2bX)`). -/
def markPQ {N : ℕ} (s : PMSched pc.H N q) (k : Fin N) (c4 : ℝ) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
      lawKPQ pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' * mfracPP pc ρ s k c4 x M k1 k2 u t t'

set_option maxHeartbeats 2000000 in
/-- **the cancellation stage at one context**: deleting the word of step `k` costs at most twice
the marked mass, given `CSAtPQ` for the step's label at every pair. -/
theorem cancelCtPQ (hb2 : 2 ≤ pc.b) (hR : ∀ h, 1 ≤ pc.base.R h) (hY : 1 ≤ pc.base.Y)
    {N : ℕ} (s : PMSched pc.H N q) (hOK : pc.base.SchedOK s.toSched) (hINT : INTPP pc s)
    (k : Fin N) (c4 : ℝ) (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rf : ℕ → ℕ → ℝ[X])
    (hsmall : ∀ i : Fin pc.base.H, (pc.base.R i : ℝ) + N * pc.base.G i ≤
      ((pc.b : ℝ) ^ pc.ν) ^ (pc.base.Δ / 20))
    (hCS : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, CSAtPQ pc ρ k1 k2 (s.lab k) c4) :
    PhiPQ pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rf ≤
      PhiPQ pc ρ s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ ε Rf + 2 * markPQ pc ρ s k c4 := by
  have hstep : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∀ x ∈ pc.xret, ∀ M ∈ Q2.Mset pc,
      ∀ u ∈ pc.base.ubox, ∀ t ∈ PMC.tboxPP pc s, ∀ t' ∈ PMC.tboxPP pc s,
      lawKPQ pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' *
        ‖innerPP pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε (Rf k1 k2) x M k1 k2 u t t'‖ ≤
      lawKPQ pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' *
        ‖innerPP pc ρ s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ ε (Rf k1 k2) x M k1 k2 u t t'‖ +
      2 * (lawKPQ pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' *
        mfracPP pc ρ s k c4 x M k1 k2 u t t') := by
    intro k1 hk1 k2 hk2 x _ M hM u _ t ht t' ht'
    have hL0 := lawKPQ_nonneg pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t'
    by_cases hL : lawKPQ pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' = 0
    · rw [hL]; simp
    · have hW := wordAgreePQ pc ρ hb2 hR hY s hOK hINT k c4 x M k1 k2 hM u t t' ht ht' hL
        hsmall (hCS k1 hk1 k2 hk2)
      have hpt := innerDiffPP pc ρ hR hY s hINT.1 k γ ε (Rf k1 k2) c4 x M k1 k2 u t t' hW
      have := mul_le_mul_of_nonneg_left hpt hL0
      linarith
  unfold PhiPQ markPQ
  have h1 := Finset.sum_le_sum fun k1 (hk1 : k1 ∈ pc.kbox) => Finset.sum_le_sum
    fun k2 (hk2 : k2 ∈ pc.kbox) => Finset.sum_le_sum fun x (hx : x ∈ pc.xret) =>
    Finset.sum_le_sum fun M (hM : M ∈ Q2.Mset pc) =>
    Finset.sum_le_sum fun u (hu : u ∈ pc.base.ubox) =>
    Finset.sum_le_sum fun t (ht : t ∈ PMC.tboxPP pc s) =>
    Finset.sum_le_sum fun t' (ht' : t' ∈ PMC.tboxPP pc s) =>
      hstep k1 hk1 k2 hk2 x hx M hM u hu t ht t' ht'
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  exact h1

end PHQ

/-- INT (6) per pair label `(i, ι)` on the support of the `d = 2` pair weight, `c40` and `η` before
`P` (`CauchyStepMCPP` on `PRegimeQU 2`). -/
def CauchyStepMCPQ (b q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 → ∃ η : ℝ, 0 < η ∧
    ForPPU b 2 u pp (fun P pcs => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ →
      ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, ∀ lb : Bool × (Fin q → Bool),
        PHQ.CSAtPQ (pcs ν K) ρ k1 k2 lb c4))

/-- the marked mass of every step is power-small at the stage-`(k+1)` law `PHQ.lawKPQ`
(`MarkMCPP` on `PRegimeQU 2`), `c40`, the saving and `η` before `P`. -/
def MarkMCPQ (b q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 → ∀ Nmax : ℕ,
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPPU b 2 u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q,
        PMC.SchedOKPP (pcs ν K) s → IntMCPD.PH.INTPP (pcs ν K) s → ∀ k : Fin N,
          PHQ.markPQ (pcs ν K) ρ s k c4 ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: `HCancelMCPQ` from `CauchyStepMCPQ` and `MarkMCPQ` (the `hCancelMCPP_of_parts`
proof on the `Q2` base, small parameters from `paramsQU2`). -/
theorem hCancelMCPQ_of_parts (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) (u : ℝ)
    (hCS : CauchyStepMCPQ b q u) (hMk : MarkMCPQ b q u) : HCancelMCPQ b γ q u := by
  refine pregimeQU_mono (pregimeQU_and hCS (pregimeQU_and hMk paramsQU2)) ?_
  rintro pp ⟨⟨c40, hc40, hcs⟩, ⟨c40', hc40', hmk⟩, hη1, hηΔ, hχ, hχ1, hE⟩ Nmax
  set c4 : ℝ := min c40 c40' / 2 with hc4
  have hc4p : 0 < c4 := by positivity
  have hc4a : c4 < c40 := by have := min_le_left c40 c40'; rw [hc4]; linarith
  have hc4b : c4 < c40' := by have := min_le_right c40 c40'; rw [hc4]; linarith
  obtain ⟨ηC, hηC, hcs'⟩ := hcs c4 hc4p hc4a
  obtain ⟨c, hc, ηK, hηK, hmk'⟩ := hmk c4 hc4p hc4b Nmax
  refine ⟨c, hc, min ηC ηK, lt_min hηC hηK, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν2, hcsν⟩ := hcs' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν3, hmkν⟩ := hmk' P hPd hlead CP hCP ν1 bands hbands
  have hm1 : (1 : ℝ) ≤ pp.m := by exact_mod_cast hE.1
  set Δ : ℝ := 2 * lam 2 / (pp.m : ℝ) ^ pp.k with hΔdef
  have hΔ : 0 < Δ := by rw [hΔdef]; unfold lam; positivity
  obtain ⟨νs, hνs⟩ := claimP_high_bands_deleted_tend b hb (3 * Δ / 80) (by positivity)
    (1 + (Nmax : ℝ))
  refine ⟨2 * C, by positivity, ν1 + ν2 + ν3 + νs + 1, ?_⟩
  intro ν hν K hK Rf ρ hFam ε N hN s hsOK hsINT k hk
  have hb1' : 1 ≤ b := by omega
  have hFC : FamOKP b ν ηC ρ := famOKP_mono hb1' (min_le_left _ _) hFam
  have hFK : FamOKP b ν ηK ρ := famOKP_mono hb1' (min_le_right _ _) hFam
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hDl : pc.base.Δ = Δ := by
    show Dl P.natDegree _ = Δ
    rw [hPd]; rfl
  have hbc : 1 ≤ pc.base.b := hb1'
  have hηc : 0 ≤ pc.base.pr.η1 := hη1.le
  have hR := claim_high_bands_deleted_R_one_le pc.base hbc hηc
  have hY : 1 ≤ pc.base.Y := claim_high_bands_deleted_R_one_le pc.base hbc hηc _
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hsmall : ∀ i : Fin pc.base.H, (pc.base.R i : ℝ) + N * pc.base.G i ≤
      ((pc.b : ℝ) ^ pc.ν) ^ (pc.base.Δ / 20) := by
    have hηh : ∀ h : ℕ, pc.base.η h ≤ pp.η1 := by
      intro h
      show pp.χ ^ (2 * h) * pp.η1 ≤ pp.η1
      have : pp.χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
      nlinarith
    have hηh0 : ∀ h : ℕ, 0 ≤ pc.base.η h := fun h => by
      show 0 ≤ pp.χ ^ (2 * h) * pp.η1
      positivity
    have hXrn : 0 ≤ pc.base.Xr := hX0.le
    have hRle : ∀ h : ℕ, (pc.base.R h : ℝ) ≤ X ^ (Δ / 80) := by
      intro h
      refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le hX1 ((hηh h).trans hηΔ)
    have hGle : ∀ h : ℕ, (pc.base.G h : ℝ) ≤ X ^ (Δ / 80) := by
      intro h
      refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by
        have := hηh h; have := hηh0 h; have : pp.η1 ≤ Δ / 80 := hηΔ; linarith)
    intro i
    have hNr : (N : ℝ) ≤ Nmax := by exact_mod_cast hN
    have h1 := hνs ν (by omega)
    have hsplit : X ^ (Δ / 20) = X ^ (Δ / 80) * X ^ (3 * Δ / 80) := by
      rw [← Real.rpow_add hX0]; congr 1; ring
    have h80 : 0 ≤ X ^ (Δ / 80) := by positivity
    rw [hDl]
    show (pc.base.R i : ℝ) + N * pc.base.G i ≤ X ^ (Δ / 20)
    rw [hsplit]
    calc (pc.base.R i : ℝ) + N * pc.base.G i ≤ X ^ (Δ / 80) + Nmax * X ^ (Δ / 80) := by
          have := hGle i
          have := hRle i
          nlinarith [Nat.cast_nonneg (α := ℝ) (pc.base.G i), Nat.cast_nonneg (α := ℝ) N]
      _ = X ^ (Δ / 80) * (1 + Nmax) := by ring
      _ ≤ X ^ (Δ / 80) * X ^ (3 * Δ / 80) := mul_le_mul_of_nonneg_left h1 h80
  have hhc : IntMCPD.PH.hcPP pc s k = (s.band ⟨k, hk⟩ : ℕ) := by
    unfold IntMCPD.PH.hcPP; rw [dif_pos hk]
  rw [hhc]
  have hct := PHQ.cancelCtPQ pc ρ hb hR hY s hsOK hsINT ⟨k, hk⟩ c4 γ ε Rf hsmall
    (fun k1 hk1 k2 hk2 => hcsν ν (by omega) K hK ρ hFC k1 hk1 k2 hk2 _)
  have hm := hmkν ν (by omega) K hK ρ hFK N hN s hsOK hsINT ⟨k, hk⟩
  have : ((k : ℕ) + 1) = ((⟨k, hk⟩ : Fin N) : ℕ) + 1 := rfl
  linarith

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.PHQ.wordAgreePQ
#print axioms H4P.HL.UR.DC.IntMCPQ.PHQ.cancelCtPQ
#print axioms H4P.HL.UR.DC.IntMCPQ.hCancelMCPQ_of_parts
