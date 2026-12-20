import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_HFinish

/-!
# App. G, pairs (`d ≥ 3`): the §6 cancellation stage (port of `IntMCHighE`, `IntMCHighG`)

The word deleted by step `k` is the word of its label `(i₀, ι₀) = lab k`, i.e. of
`P(k_{i₀} (n + ρ ι₀))`; the other labels' deletions are untouched by step `k`.

* `PH.valPP` (label value), `PH.mfracPP` (marked fraction of step `k`);
* `PH.delsPP_succ`, `PH.FdPP_succ`, `PH.pairEqPP`, `PH.innerDiffPP` (PROVED);
* `PH.CSAtPP` (INT (6) for the pair label `(i, ι)` on the `WPP` support), `PH.wordAgreePP`,
  `PH.markPP` (marked mass of step `k`), `PH.cancelCtPP` (one context, PROVED);
* open inputs `CauchyStepMCPP` (`CSAtPP` for every label, `c40, η` before `P`) and `MarkMCPP`
  (marked mass power-small: the guard stage);
* **`hCancelMCPP_of_parts : CauchyStepMCPP → MarkMCPP → HCancelMCPP`** (PROVED).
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

/-- the value of label `lb = (i, ι)` at `n`: `P(k_i (n + ρ ι))`. -/
def valPP (k1 k2 : ℕ) (lb : Bool × (Fin q → Bool)) (n : ℤ) : ℤ :=
  pc.P.eval ((kOf k1 k2 lb.1 : ℤ) * (n + ρ lb.2))

/-- the marked fraction for step `k` (guard of its label at the lower edge of its word). -/
def mfracPP {N : ℕ} (s : PMSched pc.H N q) (k : Fin N) (c4 : ℝ) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  (claim_high_bands_deleted_Pc pc.base (s.band k) * pc.base.Y)⁻¹ *
    (((claim_high_bands_deleted_T pc.base (s.band k) u ×ˢ Finset.range pc.base.Y).filter fun p =>
      ∃ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        claim_high_bands_deleted_acts pc.base s.toSched k ω ∧
        H4.dist1 (((valPP pc ρ k1 k2 (s.lab k)
            (pc.base.zc s.toSched x M p.1 t t' ω + (pc.base.Q : ℤ) * p.2) : ℤ) : ℝ) /
          (pc.b : ℝ) ^ (s.lo k)) ≤ pc.base.Xr ^ (-c4)).card : ℝ)

theorem delsPP_update' {N : ℕ} (s : PMSched pc.H N q)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N) (kd : ℕ)
    (hkd : kd ≤ (k : ℕ) + 1) (ω : Fin N → Bool) (β : Bool) (lb : Bool × (Fin q → Bool)) :
    delsPP pc s kd (Function.update ω k β) lb = delsPP pc s kd ω lb := by
  unfold delsPP
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  constructor
  · rintro ⟨hi, ha, hl⟩
    exact ⟨hi, (claim_high_bands_deleted_acts_update pc.base s.toSched hsort i k
      (Fin.le_def.2 (by omega)) ω β).1 ha, hl⟩
  · rintro ⟨hi, ha, hl⟩
    exact ⟨hi, (claim_high_bands_deleted_acts_update pc.base s.toSched hsort i k
      (Fin.le_def.2 (by omega)) ω β).2 ha, hl⟩

theorem delsPP_succ {N : ℕ} (s : PMSched pc.H N q) (k : Fin N) (ω : Fin N → Bool)
    (lb : Bool × (Fin q → Bool)) :
    delsPP pc s ((k : ℕ) + 1) ω lb =
      if claim_high_bands_deleted_acts pc.base s.toSched k ω ∧ s.lab k = lb then
        insert (s.lo k, s.hi k) (delsPP pc s k ω lb)
      else delsPP pc s k ω lb := by
  unfold delsPP
  split_ifs with hact
  · ext w
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨hi, ha, hl⟩, rfl⟩
      by_cases hik : i = k
      · left; rw [hik]
      · right; exact ⟨i, ⟨by have : (i : ℕ) ≠ k := fun e => hik (Fin.ext e); omega, ha, hl⟩, rfl⟩
    · rintro (rfl | ⟨i, ⟨hi, ha, hl⟩, rfl⟩)
      · exact ⟨k, ⟨by omega, hact.1, hact.2⟩, rfl⟩
      · exact ⟨i, ⟨by omega, ha, hl⟩, rfl⟩
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, ha, hl⟩
      refine ⟨?_, ha, hl⟩
      have hik : i ≠ k := by rintro rfl; exact hact ⟨ha, hl⟩
      have : (i : ℕ) ≠ k := fun e => hik (Fin.ext e)
      omega
    · rintro ⟨hi, ha, hl⟩; exact ⟨by omega, ha, hl⟩

/-- the factor of the word `w` of label `lb` (sign `+` for label 1, `-` for label 2 in `FpF`). -/
def facPP (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (lb : Bool × (Fin q → Bool)) (w : ℤ) : ℂ :=
  conjPow (ε lb.2) (e (if lb.1 then γ * (sb pc.b w : ℝ) else -(γ * (sb pc.b w : ℝ))))

theorem e_add' (a c : ℝ) : e a * e c = e (a + c) := by
  rw [e_eq_spec, e_eq_spec, e_eq_spec, claim_high_bands_deleted_e_add]

theorem FdPP_succ {N : ℕ} (s : PMSched pc.H N q) (k : Fin N) (ω : Fin N → Bool) (γ : ℝ)
    (ε : (Fin q → Bool) → ℕ) (Rp : ℝ[X]) (k1 k2 : ℕ) (n : ℤ)
    (hact : claim_high_bands_deleted_acts pc.base s.toSched k ω)
    (hmem : (s.lo k, s.hi k) ∉ delsPP pc s k ω (s.lab k)) :
    FdPP pc ρ s ((k : ℕ) + 1) ω γ ε Rp k1 k2 n = FdPP pc ρ s k ω γ ε Rp k1 k2 n *
      facPP pc γ ε (s.lab k) (H4.word pc.b (s.lo k) (s.hi k) (valPP pc ρ k1 k2 (s.lab k) n)) := by
  rcases hl0 : s.lab k with ⟨i0, ι0⟩
  unfold FdPP
  have hι : ∀ ι, conjPow (ε ι)
      (e (-(γ * ∑ w ∈ delsPP pc s ((k : ℕ) + 1) ω (false, ι),
          (sb pc.b (H4.word pc.b w.1 w.2 (pc.P.eval ((k1 : ℤ) * (n + ρ ι)))) : ℝ)
        - γ * ∑ w ∈ delsPP pc s ((k : ℕ) + 1) ω (true, ι),
          (sb pc.b (H4.word pc.b w.1 w.2 (pc.P.eval ((k2 : ℤ) * (n + ρ ι)))) : ℝ)))) =
      conjPow (ε ι)
      (e (-(γ * ∑ w ∈ delsPP pc s k ω (false, ι),
          (sb pc.b (H4.word pc.b w.1 w.2 (pc.P.eval ((k1 : ℤ) * (n + ρ ι)))) : ℝ)
        - γ * ∑ w ∈ delsPP pc s k ω (true, ι),
          (sb pc.b (H4.word pc.b w.1 w.2 (pc.P.eval ((k2 : ℤ) * (n + ρ ι)))) : ℝ)))) *
      (if ι = ι0 then facPP pc γ ε (i0, ι0)
        (H4.word pc.b (s.lo k) (s.hi k) (valPP pc ρ k1 k2 (i0, ι0) n)) else 1) := by
    intro ι
    by_cases hl : ι = ι0
    · subst hl
      rw [if_pos rfl]
      unfold facPP valPP
      simp only
      rw [← conjPow_mul, e_add']
      have hm : (s.lo k, s.hi k) ∉ delsPP pc s k ω (i0, ι) := by rw [← hl0]; exact hmem
      cases i0
      · rw [delsPP_succ, if_pos ⟨hact, hl0⟩, delsPP_succ,
          if_neg (fun h => by rw [hl0] at h; simp at h), Finset.sum_insert hm]
        simp only [kOf, Bool.false_eq_true, ↓reduceIte]
        congr 2; ring_nf
      · rw [delsPP_succ, if_neg (fun h => by rw [hl0] at h; simp at h), delsPP_succ,
          if_pos ⟨hact, hl0⟩, Finset.sum_insert hm]
        simp only [kOf, Bool.false_eq_true, ↓reduceIte]
        congr 2; ring_nf
    · rw [if_neg hl, mul_one, delsPP_succ, delsPP_succ,
        if_neg (fun h => hl (by rw [hl0] at h; exact (congrArg Prod.snd h.2).symm)),
        if_neg (fun h => hl (by rw [hl0] at h; exact (congrArg Prod.snd h.2).symm))]
  simp only [hι, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  ring

theorem facPP_norm (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (lb : Bool × (Fin q → Bool)) (w : ℤ) :
    ‖facPP pc γ ε lb w‖ = 1 := by
  unfold facPP; rw [norm_conjPow, norm_eP]

/-- the pair `(ω, ω + e_k)` gives the same product before and after deleting the word of step
`k`, if that (label's) word agrees at the two copies whenever step `k` acts on `ω`. -/
theorem pairEqPP {N : ℕ} (s : PMSched pc.H N q)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N) (γ : ℝ)
    (ε : (Fin q → Bool) → ℕ) (Rp : ℝ[X]) (k1 k2 : ℕ)
    (ω : Fin N → Bool) (hω : ω k = false) (n n' : ℤ)
    (hword : claim_high_bands_deleted_acts pc.base s.toSched k ω →
      H4.word pc.b (s.lo k) (s.hi k) (valPP pc ρ k1 k2 (s.lab k) n') =
        H4.word pc.b (s.lo k) (s.hi k) (valPP pc ρ k1 k2 (s.lab k) n)) :
    H4.cpow ω (FdPP pc ρ s k ω γ ε Rp k1 k2 n) *
        H4.cpow (Function.update ω k true) (FdPP pc ρ s k (Function.update ω k true) γ ε Rp k1 k2 n') =
      H4.cpow ω (FdPP pc ρ s ((k : ℕ) + 1) ω γ ε Rp k1 k2 n) *
        H4.cpow (Function.update ω k true)
          (FdPP pc ρ s ((k : ℕ) + 1) (Function.update ω k true) γ ε Rp k1 k2 n') := by
  have hFu : ∀ kd, kd ≤ (k : ℕ) + 1 → ∀ n0,
      FdPP pc ρ s kd (Function.update ω k true) γ ε Rp k1 k2 n0 =
        FdPP pc ρ s kd ω γ ε Rp k1 k2 n0 := by
    intro kd hkd n0
    unfold FdPP
    simp only [delsPP_update' pc s hsort k kd hkd ω true]
  rw [hFu k (by omega), hFu ((k : ℕ) + 1) le_rfl, claim_high_bands_deleted_cpow_update k ω hω,
    claim_high_bands_deleted_cpow_update k ω hω]
  by_cases hact : claim_high_bands_deleted_acts pc.base s.toSched k ω
  · by_cases hmem : (s.lo k, s.hi k) ∈ delsPP pc s k ω (s.lab k)
    · have hd : ∀ lb, delsPP pc s ((k : ℕ) + 1) ω lb = delsPP pc s k ω lb := by
        intro lb
        rw [delsPP_succ]
        split_ifs with h
        · rw [← h.2]; exact Finset.insert_eq_of_mem hmem
        · rfl
      unfold FdPP
      simp only [hd]
    · rw [FdPP_succ pc ρ s k ω γ ε Rp k1 k2 n hact hmem,
        FdPP_succ pc ρ s k ω γ ε Rp k1 k2 n' hact hmem,
        hword hact, claim_high_bands_deleted_cpow_mul, claim_high_bands_deleted_cpow_mul, map_mul]
      set c := H4.cpow ω (facPP pc γ ε (s.lab k)
        (H4.word pc.b (s.lo k) (s.hi k) (valPP pc ρ k1 k2 (s.lab k) n)))
      have hc : c * (starRingEnd ℂ) c = 1 := by
        rw [Complex.mul_conj', H4.GCSAux.norm_cpow, facPP_norm]; simp
      linear_combination (H4.cpow ω (FdPP pc ρ s k ω γ ε Rp k1 k2 n) *
        (starRingEnd ℂ) (H4.cpow ω (FdPP pc ρ s k ω γ ε Rp k1 k2 n'))) * hc.symm
  · have hd : ∀ lb, delsPP pc s ((k : ℕ) + 1) ω lb = delsPP pc s k ω lb := by
      intro lb
      rw [delsPP_succ, if_neg (fun h => hact h.1)]
    unfold FdPP
    simp only [hd]

/-- the stage-`(k+1)` inner means before and after deleting the word of step `k` differ by at
most twice the marked fraction, if that word agrees at every unmarked acting pair. -/
theorem innerDiffPP (hR : ∀ h, 1 ≤ pc.base.R h) (hY : 1 ≤ pc.base.Y)
    {N : ℕ} (s : PMSched pc.H N q) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j)
    (k : Fin N) (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rp : ℝ[X]) (c4 : ℝ) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ)
    (hW : ∀ u' ∈ claim_high_bands_deleted_T pc.base (s.band k) u, ∀ y < pc.base.Y,
      ∀ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        claim_high_bands_deleted_acts pc.base s.toSched k ω →
        pc.base.Xr ^ (-c4) < H4.dist1 (((valPP pc ρ k1 k2 (s.lab k)
          (pc.base.zc s.toSched x M u' t t' ω + (pc.base.Q : ℤ) * y) : ℤ) : ℝ) /
            (pc.b : ℝ) ^ (s.lo k)) →
        H4.word pc.b (s.lo k) (s.hi k) (valPP pc ρ k1 k2 (s.lab k)
            (pc.base.zc s.toSched x M u' t t' (Function.update ω k true) + (pc.base.Q : ℤ) * y)) =
          H4.word pc.b (s.lo k) (s.hi k) (valPP pc ρ k1 k2 (s.lab k)
            (pc.base.zc s.toSched x M u' t t' ω + (pc.base.Q : ℤ) * y))) :
    ‖innerPP pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rp x M k1 k2 u t t'‖ ≤
      ‖innerPP pc ρ s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ ε Rp x M k1 k2 u t t'‖ +
        2 * mfracPP pc ρ s k c4 x M k1 k2 u t t' := by
  set mk : (Fin pc.base.H → ℕ) × ℕ → Prop := fun p =>
    ∃ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
      claim_high_bands_deleted_acts pc.base s.toSched k ω ∧
      H4.dist1 (((valPP pc ρ k1 k2 (s.lab k)
          (pc.base.zc s.toSched x M p.1 t t' ω + (pc.base.Q : ℤ) * p.2) : ℤ) : ℝ) /
        (pc.b : ℝ) ^ (s.lo k)) ≤ pc.base.Xr ^ (-c4) with hmk
  set Pi : ℕ → (Fin pc.base.H → ℕ) → ℕ → ℂ := fun kd u' y =>
    ∏ ω ∈ claim_high_bands_deleted_Om (N := N) ((k : ℕ) + 1),
      H4.cpow ω (FdPP pc ρ s kd ω γ ε Rp k1 k2
        (pc.base.zc s.toSched x M u' t t' ω + (pc.base.Q : ℤ) * y))
    with hPi
  have hPi1 : ∀ kd u' y, ‖Pi kd u' y‖ = 1 := fun kd u' y =>
    claim_high_bands_deleted_prod_unit _ _ fun ω => FdPP_norm pc ρ s _ _ _ _ _ _ _ _
  have hpt : ∀ u' ∈ claim_high_bands_deleted_T pc.base (s.band k) u, ∀ y ∈ Finset.range pc.base.Y,
      ‖Pi k u' y - Pi ((k : ℕ) + 1) u' y‖ ≤ 2 * (if mk (u', y) then 1 else 0) := by
    intro u' hu' y hy
    by_cases hm : mk (u', y)
    · rw [if_pos hm, mul_one]
      calc _ ≤ ‖Pi k u' y‖ + ‖Pi ((k : ℕ) + 1) u' y‖ := norm_sub_le _ _
        _ = 2 := by rw [hPi1, hPi1]; norm_num
    · rw [if_neg hm, mul_zero, norm_le_zero_iff, sub_eq_zero]
      simp only [hPi]
      rw [claim_high_bands_deleted_prod_split, claim_high_bands_deleted_prod_split,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ω hω => ?_
      have hωk : ω k = false := by
        simp only [claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        exact hω k le_rfl
      refine pairEqPP pc ρ s hsort k γ ε Rp k1 k2 ω hωk _ _ fun hact => ?_
      refine hW u' hu' y (Finset.mem_range.1 hy) ω hω hact ?_
      by_contra hle
      exact hm ⟨ω, hω, hact, not_lt.1 hle⟩
  have hP := claim_high_bands_deleted_Pc_pos pc.base hR (s.band k)
  have hYr : (0 : ℝ) < pc.base.Y := by exact_mod_cast hY
  have hD : 0 < claim_high_bands_deleted_Pc pc.base (s.band k) * pc.base.Y := mul_pos hP hYr
  have hdiff : innerPP pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rp x M k1 k2 u t t' -
      innerPP pc ρ s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ ε Rp x M k1 k2 u t t' =
      ((claim_high_bands_deleted_Pc pc.base (s.band k) * pc.base.Y : ℝ) : ℂ)⁻¹ *
        ∑ u' ∈ claim_high_bands_deleted_T pc.base (s.band k) u, ∑ y ∈ Finset.range pc.base.Y,
          (Pi k u' y - Pi ((k : ℕ) + 1) u' y) := by
    rw [innerPP_eq, innerPP_eq, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u' _ => ?_
    unfold SPP
    rw [← Finset.sum_sub_distrib]
    rfl
  have hnorm : ‖innerPP pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rp x M k1 k2 u t t' -
      innerPP pc ρ s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ ε Rp x M k1 k2 u t t'‖
      ≤ 2 * mfracPP pc ρ s k c4 x M k1 k2 u t t' := by
    rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hD.le]
    unfold mfracPP
    have hsum : ‖∑ u' ∈ claim_high_bands_deleted_T pc.base (s.band k) u,
        ∑ y ∈ Finset.range pc.base.Y, (Pi k u' y - Pi ((k : ℕ) + 1) u' y)‖ ≤
        2 * (((claim_high_bands_deleted_T pc.base (s.band k) u ×ˢ
          Finset.range pc.base.Y).filter mk).card : ℝ) := by
      calc _ ≤ ∑ u' ∈ claim_high_bands_deleted_T pc.base (s.band k) u,
            ∑ y ∈ Finset.range pc.base.Y, ‖Pi k u' y - Pi ((k : ℕ) + 1) u' y‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun u' _ => norm_sum_le _ _)
        _ ≤ ∑ u' ∈ claim_high_bands_deleted_T pc.base (s.band k) u,
            ∑ y ∈ Finset.range pc.base.Y, 2 * (if mk (u', y) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun u' hu' => Finset.sum_le_sum fun y hy => hpt u' hu' y hy
        _ = 2 * (((claim_high_bands_deleted_T pc.base (s.band k) u ×ˢ
              Finset.range pc.base.Y).filter mk).card : ℝ) := by
            simp only [← Finset.mul_sum]
            rw [← Finset.sum_product' (f := fun u' y => if mk (u', y) then (1 : ℝ) else 0)]
            rw [Finset.sum_boole]
    calc (claim_high_bands_deleted_Pc pc.base (s.band k) * pc.base.Y)⁻¹ * _ ≤
        (claim_high_bands_deleted_Pc pc.base (s.band k) * pc.base.Y)⁻¹ *
          (2 * (((claim_high_bands_deleted_T pc.base (s.band k) u ×ˢ
            Finset.range pc.base.Y).filter mk).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hD.le)
      _ = _ := by ring
  have := norm_sub_norm_le
    (innerPP pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rp x M k1 k2 u t t')
    (innerPP pc ρ s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ ε Rp x M k1 k2 u t t')
  linarith

/-- INT (6) (`claim_cauchy_step`) for the pair label `lb = (i, ι)` at the pair `(k₁, k₂)`: on the
support of the pair `S⁺` weight `WPP`, a shift by `q_h Δt` with `Δt` in the tent of the label's
draw law (8) leaves the word `[lo, hi)` of `P(k_i (n + ρ ι))` unchanged unless
`P(k_i (n + ρ ι))/b^{lo}` is within `X^{-c4}` of an integer. -/
def CSAtPP (k1 k2 : ℕ) (lb : Bool × (Fin q → Bool)) (c4 : ℝ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x < (pc.xN : ℤ) → ∀ M ∈ pc.base.Mset, PMC.WPP pc ρ 1 x M k1 k2 ≠ 0 →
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
/-- `CSAtPP` for the step's label applied to an acting unmarked pair of a stage-`(k+1)` sample. -/
theorem wordAgreePP (hb2 : 2 ≤ pc.b) (hR : ∀ h, 1 ≤ pc.base.R h)
    (hY : 1 ≤ pc.base.Y) {N : ℕ} (s : PMSched pc.H N q) (hOK : pc.base.SchedOK s.toSched)
    (hINT : INTPP pc s) (k : Fin N) (c4 : ℝ) (x : ℤ) (M k1 k2 : ℕ)
    (hM : M ∈ pc.base.Mset) (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ)
    (ht : t ∈ PMC.tboxPP pc s) (ht' : t' ∈ PMC.tboxPP pc s)
    (hL : lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' ≠ 0)
    (hsmall : ∀ i : Fin pc.base.H, (pc.base.R i : ℝ) + N * pc.base.G i ≤
      ((pc.b : ℝ) ^ pc.ν) ^ (pc.base.Δ / 20))
    (hCS : CSAtPP pc ρ k1 k2 (s.lab k) c4) :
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
  unfold lawKPP at hL
  have hjw : PMC.jwPP pc ρ x M k1 k2 ≠ 0 := fun h => hL (by rw [h]; simp)
  have hprod := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hL) k (Finset.mem_univ k)
  rw [if_pos (Nat.lt_succ_self _)] at hprod
  have hd1 := left_ne_zero_of_mul hprod
  have hd2 := right_ne_zero_of_mul hprod
  have hWx : (0 ≤ x ∧ x < (pc.xN : ℤ)) ∧ PMC.WPP pc ρ 1 x M k1 k2 ≠ 0 := by
    unfold PMC.jwPP PMC.WextPP at hjw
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
def markPP {N : ℕ} (s : PMSched pc.H N q) (k : Fin N) (c4 : ℝ) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
      lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' * mfracPP pc ρ s k c4 x M k1 k2 u t t'

set_option maxHeartbeats 2000000 in
/-- **the cancellation stage at one context**: deleting the word of step `k` costs at most twice
the marked mass, given `CSAtPP` for the step's label at every pair. -/
theorem cancelCtPP (hb2 : 2 ≤ pc.b) (hR : ∀ h, 1 ≤ pc.base.R h) (hY : 1 ≤ pc.base.Y)
    {N : ℕ} (s : PMSched pc.H N q) (hOK : pc.base.SchedOK s.toSched) (hINT : INTPP pc s)
    (k : Fin N) (c4 : ℝ) (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rf : ℕ → ℕ → ℝ[X])
    (hsmall : ∀ i : Fin pc.base.H, (pc.base.R i : ℝ) + N * pc.base.G i ≤
      ((pc.b : ℝ) ^ pc.ν) ^ (pc.base.Δ / 20))
    (hCS : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, CSAtPP pc ρ k1 k2 (s.lab k) c4) :
    PhiPP pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε Rf ≤
      PhiPP pc ρ s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ ε Rf + 2 * markPP pc ρ s k c4 := by
  have hstep : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∀ x ∈ pc.xret, ∀ M ∈ pc.base.Mset,
      ∀ u ∈ pc.base.ubox, ∀ t ∈ PMC.tboxPP pc s, ∀ t' ∈ PMC.tboxPP pc s,
      lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' *
        ‖innerPP pc ρ s ((k : ℕ) + 1) k (s.band k) γ ε (Rf k1 k2) x M k1 k2 u t t'‖ ≤
      lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' *
        ‖innerPP pc ρ s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ ε (Rf k1 k2) x M k1 k2 u t t'‖ +
      2 * (lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' *
        mfracPP pc ρ s k c4 x M k1 k2 u t t') := by
    intro k1 hk1 k2 hk2 x _ M hM u _ t ht t' ht'
    have hL0 := lawKPP_nonneg pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t'
    by_cases hL : lawKPP pc ρ s ((k : ℕ) + 1) x M k1 k2 u t t' = 0
    · rw [hL]; simp
    · have hW := wordAgreePP pc ρ hb2 hR hY s hOK hINT k c4 x M k1 k2 hM u t t' ht ht' hL
        hsmall (hCS k1 hk1 k2 hk2)
      have hpt := innerDiffPP pc ρ hR hY s hINT.1 k γ ε (Rf k1 k2) c4 x M k1 k2 u t t' hW
      have := mul_le_mul_of_nonneg_left hpt hL0
      linarith
  unfold PhiPP markPP
  have h1 := Finset.sum_le_sum fun k1 (hk1 : k1 ∈ pc.kbox) => Finset.sum_le_sum
    fun k2 (hk2 : k2 ∈ pc.kbox) => Finset.sum_le_sum fun x (hx : x ∈ pc.xret) =>
    Finset.sum_le_sum fun M (hM : M ∈ pc.base.Mset) =>
    Finset.sum_le_sum fun u (hu : u ∈ pc.base.ubox) =>
    Finset.sum_le_sum fun t (ht : t ∈ PMC.tboxPP pc s) =>
    Finset.sum_le_sum fun t' (ht' : t' ∈ PMC.tboxPP pc s) =>
      hstep k1 hk1 k2 hk2 x hx M hM u hu t ht t' ht'
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  exact h1

end PH

/-- INT (6) per pair label `(i, ι)` on the pair `S⁺` support, `c40` and `η` before `P`
(the pair form of `CauchyStepMCP`). OPEN. -/
def CauchyStepMCPP (b d q : ℕ) (u : ℝ) : Prop :=
  PRegimeUP d (fun pp => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 → ∃ η : ℝ, 0 < η ∧
    ForPPU b d u pp (fun P pcs => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ →
      ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, ∀ lb : Bool × (Fin q → Bool),
        PH.CSAtPP (pcs ν K) ρ k1 k2 lb c4))

/-- the marked mass of every step is power-small at the stage-`(k+1)` law (the guard stage of
§6 for the pair corner family: port of `guardBackwardP` + the per-label guard count under
`jwPP`), `c40`, the saving and `η` before `P`. OPEN. -/
def MarkMCPP (b d q : ℕ) (u : ℝ) : Prop :=
  PRegimeUP d (fun pp => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 → ∀ Nmax : ℕ,
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q,
        PMC.SchedOKPP (pcs ν K) s → PH.INTPP (pcs ν K) s → ∀ k : Fin N,
          PH.markPP (pcs ν K) ρ s k c4 ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

set_option maxHeartbeats 4000000 in
/-- **`HCancelMCPP` from `CauchyStepMCPP` and `MarkMCPP`** (PROVED; the proof of
`hCancelMC_of_parts` with the guard stage as the input `MarkMCPP`). -/
theorem hCancelMCPP_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (q : ℕ) (u : ℝ)
    (hCS : CauchyStepMCPP b d q u) (hMk : MarkMCPP b d q u) : HCancelMCPP b d γ q u := by
  refine pregimeUP_mono (pregimeUP_and hCS (pregimeUP_and hMk (paramsUP d hd))) ?_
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
  subst hPd
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  have hm1 : (1 : ℝ) ≤ pp.m := by exact_mod_cast hE.1
  set Δ : ℝ := 2 * lam P.natDegree / (pp.m : ℝ) ^ pp.k with hΔdef
  have hΔ : 0 < Δ := by rw [hΔdef]; unfold lam; positivity
  obtain ⟨νs, hνs⟩ := claimP_high_bands_deleted_tend b hb (3 * Δ / 80) (by positivity)
    (1 + (Nmax : ℝ))
  refine ⟨2 * C, by positivity, ν1 + ν2 + ν3 + νs + 1, ?_⟩
  intro ν hν K hK Rf ρ hFam ε N hN s hsOK hsINT k hk
  have hb1' : 1 ≤ b := by omega
  have hFC : FamOKP b ν ηC ρ := famOKP_mono hb1' (min_le_left _ _) hFam
  have hFK : FamOKP b ν ηK ρ := famOKP_mono hb1' (min_le_right _ _) hFam
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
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
    show (pc.base.R i : ℝ) + N * pc.base.G i ≤ X ^ (Δ / 20)
    rw [hsplit]
    calc (pc.base.R i : ℝ) + N * pc.base.G i ≤ X ^ (Δ / 80) + Nmax * X ^ (Δ / 80) := by
          have := hGle i
          have := hRle i
          nlinarith [Nat.cast_nonneg (α := ℝ) (pc.base.G i), Nat.cast_nonneg (α := ℝ) N]
      _ = X ^ (Δ / 80) * (1 + Nmax) := by ring
      _ ≤ X ^ (Δ / 80) * X ^ (3 * Δ / 80) := mul_le_mul_of_nonneg_left h1 h80
  have hhc : PH.hcPP pc s k = (s.band ⟨k, hk⟩ : ℕ) := by
    unfold PH.hcPP; rw [dif_pos hk]
  rw [hhc]
  have hct := PH.cancelCtPP pc ρ hb hR hY s hsOK hsINT ⟨k, hk⟩ c4 γ ε Rf hsmall
    (fun k1 hk1 k2 hk2 => hcsν ν (by omega) K hK ρ hFC k1 hk1 k2 hk2 _)
  have hm := hmkν ν (by omega) K hK ρ hFK N hN s hsOK hsINT ⟨k, hk⟩
  have : ((k : ℕ) + 1) = ((⟨k, hk⟩ : Fin N) : ℕ) + 1 := rfl
  linarith

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.PH.pairEqPP
#print axioms H4P.HL.UR.DC.IntMCPD.PH.innerDiffPP
#print axioms H4P.HL.UR.DC.IntMCPD.PH.wordAgreePP
#print axioms H4P.HL.UR.DC.IntMCPD.PH.cancelCtPP
#print axioms H4P.HL.UR.DC.IntMCPD.hCancelMCPP_of_parts
