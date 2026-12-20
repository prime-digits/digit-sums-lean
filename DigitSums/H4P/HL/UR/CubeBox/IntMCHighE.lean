import DigitSums.H4P.HL.UR.CubeBox.IntMCHighD

/-!
# G5 (App. G plan): the §6 cancellation stage for the corner family, pointwise part

Port of `H4.Int.claim_high_bands_deleted_{dels_succ, pair_eq, inner_diff, word_agree}` to the
family. The word deleted by step `k` is the word of its label `ι₀ = lab k`, i.e. of
`P(m n + ρ ι₀)`; the other labels' deletions are untouched by step `k` (G3-CORNERS §6).

New closed `Prop`s (the two corner-sensitive inputs of the cancellation stage):
* `MC.CSAt ct m ρ ι c4`: INT (6)/`claim_cauchy_step` for the label polynomial `P(m · + ρ ι)` on the
  support of the `S⁺` weight `W⁺`, with that label's draw law (8) (G3-CORNERS §5, NEW ARGUMENT);
  `CauchyStepMC` quantifies it (`c40`, `η` before `P`). OPEN.
* `GuardMC`: the guard count (INT §6 ¶3) of every label under the `W⁺` law (G3-CORNERS §6,
  union over labels). OPEN. (Used in `IntMCHighF`.)

PROVED here: `MC.delsP_succ`, `MC.FdP_succ`, `MC.pairEqP`, `MC.innerDiffP` (the stage-`(k+1)` inner
means before/after deleting the word of step `k` differ by at most twice the marked fraction
`MC.mfracP`, if the word agrees at unmarked acting pairs), `MC.wordAgreeP` (that agreement, from
`CSAt` for the step's label).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

namespace MC

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

/-- INT (6) (`claim_cauchy_step`) for the label `ι`: on the support of `W⁺`, a shift by
`q_h Δt` with `Δt` in the tent of the label's draw law (8) leaves the word `[lo, hi)` of
`P(m n + ρ ι)` unchanged unless `P(m n + ρ ι)/b^{lo}` is within `X^{-c4}` of an integer. -/
def CSAt (ι : Fin q → Bool) (c4 : ℝ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x < 4 * (ct.Xn : ℤ) → ∀ M ∈ ct.Mset, WP ct m ρ 1 x M ≠ 0 →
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

/-- the marked fraction for step `k` (guard of its label at the lower edge of its word). -/
noncomputable def mfracP {N : ℕ} (ms : MSched ct.H N q) (k : Fin N) (c4 : ℝ)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  (claim_high_bands_deleted_Pc ct (ms.s.band k) * ct.Y)⁻¹ *
    (((claim_high_bands_deleted_T ct (ms.s.band k) u ×ˢ Finset.range ct.Y).filter fun p =>
      ∃ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        claim_high_bands_deleted_acts ct ms.s k ω ∧
        H4.dist1 (((ct.P.eval ((m : ℤ) * (ct.zc ms.s x M p.1 t t' ω + (ct.Q : ℤ) * p.2)
            + ρ (ms.lab k)) : ℤ) : ℝ) / (ct.b : ℝ) ^ (ms.s.lo k)) ≤ ct.Xr ^ (-c4)).card : ℝ)

theorem delsP_update' {N : ℕ} (ms : MSched ct.H N q)
    (hsort : ∀ i j : Fin N, i ≤ j → ms.s.band i ≤ ms.s.band j) (k : Fin N) (kd : ℕ)
    (hkd : kd ≤ (k : ℕ) + 1) (ω : Fin N → Bool) (β : Bool) (ι : Fin q → Bool) :
    delsP ct ms kd (Function.update ω k β) ι = delsP ct ms kd ω ι := by
  unfold delsP
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  constructor
  · rintro ⟨hi, ha, hl⟩
    exact ⟨hi, (claim_high_bands_deleted_acts_update ct ms.s hsort i k
      (Fin.le_def.2 (by omega)) ω β).1 ha, hl⟩
  · rintro ⟨hi, ha, hl⟩
    exact ⟨hi, (claim_high_bands_deleted_acts_update ct ms.s hsort i k
      (Fin.le_def.2 (by omega)) ω β).2 ha, hl⟩

theorem delsP_succ {N : ℕ} (ms : MSched ct.H N q) (k : Fin N) (ω : Fin N → Bool)
    (ι : Fin q → Bool) :
    delsP ct ms ((k : ℕ) + 1) ω ι =
      if claim_high_bands_deleted_acts ct ms.s k ω ∧ ms.lab k = ι then
        insert (ms.s.lo k, ms.s.hi k) (delsP ct ms k ω ι)
      else delsP ct ms k ω ι := by
  unfold delsP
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

theorem FdP_succ {N : ℕ} (ms : MSched ct.H N q) (k : Fin N) (ω : Fin N → Bool)
    (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (n : ℤ)
    (hact : claim_high_bands_deleted_acts ct ms.s k ω)
    (hmem : (ms.s.lo k, ms.s.hi k) ∉ delsP ct ms k ω (ms.lab k)) :
    FdP ct m ρ ms ((k : ℕ) + 1) ω ε γ Rp n = FdP ct m ρ ms k ω ε γ Rp n *
      conjPow (ε (ms.lab k)) (H4.Spec.e (-(γ * (H4.Spec.sb ct.b (H4.word ct.b (ms.s.lo k)
        (ms.s.hi k) (ct.P.eval ((m : ℤ) * n + ρ (ms.lab k)))) : ℝ)))) := by
  unfold FdP
  have hι : ∀ ι, conjPow (ε ι) (H4.Spec.e (-(γ * ∑ w ∈ delsP ct ms ((k : ℕ) + 1) ω ι,
        (H4.Spec.sb ct.b (H4.word ct.b w.1 w.2 (ct.P.eval ((m : ℤ) * n + ρ ι))) : ℝ)))) =
      conjPow (ε ι) (H4.Spec.e (-(γ * ∑ w ∈ delsP ct ms k ω ι,
        (H4.Spec.sb ct.b (H4.word ct.b w.1 w.2 (ct.P.eval ((m : ℤ) * n + ρ ι))) : ℝ)))) *
      (if ι = ms.lab k then conjPow (ε ι) (H4.Spec.e (-(γ * (H4.Spec.sb ct.b (H4.word ct.b
        (ms.s.lo k) (ms.s.hi k) (ct.P.eval ((m : ℤ) * n + ρ ι))) : ℝ)))) else 1) := by
    intro ι
    by_cases hl : ι = ms.lab k
    · rw [if_pos hl, delsP_succ, if_pos ⟨hact, hl.symm⟩]
      have hmem' : (ms.s.lo k, ms.s.hi k) ∉ delsP ct ms k ω ι := by rw [hl]; exact hmem
      rw [Finset.sum_insert hmem', ← conjPow_mul, claim_high_bands_deleted_e_add]
      congr 2; ring
    · rw [if_neg hl, mul_one, delsP_succ, if_neg (fun h => hl h.2.symm)]
  simp only [hι, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  ring

/-- the pair `(ω, ω + e_k)` gives the same product before and after deleting the word of step
`k`, if that (label's) word agrees at the two copies whenever step `k` acts on `ω`. -/
theorem pairEqP {N : ℕ} (ms : MSched ct.H N q)
    (hsort : ∀ i j : Fin N, i ≤ j → ms.s.band i ≤ ms.s.band j) (k : Fin N)
    (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X])
    (ω : Fin N → Bool) (hω : ω k = false) (n n' : ℤ)
    (hword : claim_high_bands_deleted_acts ct ms.s k ω →
      H4.word ct.b (ms.s.lo k) (ms.s.hi k) (ct.P.eval ((m : ℤ) * n' + ρ (ms.lab k))) =
        H4.word ct.b (ms.s.lo k) (ms.s.hi k) (ct.P.eval ((m : ℤ) * n + ρ (ms.lab k)))) :
    H4.cpow ω (FdP ct m ρ ms k ω ε γ Rp n) *
        H4.cpow (Function.update ω k true) (FdP ct m ρ ms k (Function.update ω k true) ε γ Rp n') =
      H4.cpow ω (FdP ct m ρ ms ((k : ℕ) + 1) ω ε γ Rp n) *
        H4.cpow (Function.update ω k true)
          (FdP ct m ρ ms ((k : ℕ) + 1) (Function.update ω k true) ε γ Rp n') := by
  have hFu : ∀ kd, kd ≤ (k : ℕ) + 1 → ∀ n0,
      FdP ct m ρ ms kd (Function.update ω k true) ε γ Rp n0 = FdP ct m ρ ms kd ω ε γ Rp n0 := by
    intro kd hkd n0
    unfold FdP
    simp only [delsP_update' ct ms hsort k kd hkd ω true]
  rw [hFu k (by omega), hFu ((k : ℕ) + 1) le_rfl, claim_high_bands_deleted_cpow_update k ω hω,
    claim_high_bands_deleted_cpow_update k ω hω]
  by_cases hact : claim_high_bands_deleted_acts ct ms.s k ω
  · by_cases hmem : (ms.s.lo k, ms.s.hi k) ∈ delsP ct ms k ω (ms.lab k)
    · have hd : ∀ ι, delsP ct ms ((k : ℕ) + 1) ω ι = delsP ct ms k ω ι := by
        intro ι
        rw [delsP_succ]
        split_ifs with h
        · rw [← h.2]; exact Finset.insert_eq_of_mem hmem
        · rfl
      unfold FdP
      simp only [hd]
    · rw [FdP_succ ct m ρ ms k ω ε γ Rp n hact hmem, FdP_succ ct m ρ ms k ω ε γ Rp n' hact hmem,
        hword hact, claim_high_bands_deleted_cpow_mul, claim_high_bands_deleted_cpow_mul, map_mul]
      set c := H4.cpow ω (conjPow (ε (ms.lab k)) (H4.Spec.e (-(γ * (H4.Spec.sb ct.b
        (H4.word ct.b (ms.s.lo k) (ms.s.hi k) (ct.P.eval ((m : ℤ) * n + ρ (ms.lab k)))) : ℝ)))))
      have hc : c * (starRingEnd ℂ) c = 1 := by
        rw [Complex.mul_conj', H4.GCSAux.norm_cpow, norm_conjPow, H4.norm_e]; simp
      linear_combination (H4.cpow ω (FdP ct m ρ ms k ω ε γ Rp n) *
        (starRingEnd ℂ) (H4.cpow ω (FdP ct m ρ ms k ω ε γ Rp n'))) * hc.symm
  · have hd : ∀ ι, delsP ct ms ((k : ℕ) + 1) ω ι = delsP ct ms k ω ι := by
      intro ι
      rw [delsP_succ, if_neg (fun h => hact h.1)]
    unfold FdP
    simp only [hd]

/-- the stage-`(k+1)` inner means before and after deleting the word of step `k` differ by at
most twice the marked fraction, if that word agrees at every unmarked acting pair. -/
theorem innerDiffP (hR : ∀ h, 1 ≤ ct.R h) (hY : 1 ≤ ct.Y)
    {N : ℕ} (ms : MSched ct.H N q) (hsort : ∀ i j : Fin N, i ≤ j → ms.s.band i ≤ ms.s.band j)
    (k : Fin N) (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (c4 : ℝ) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ)
    (hW : ∀ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u, ∀ y < ct.Y,
      ∀ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ), claim_high_bands_deleted_acts ct ms.s k ω →
        ct.Xr ^ (-c4) < H4.dist1 (((ct.P.eval ((m : ℤ) * (ct.zc ms.s x M u' t t' ω + (ct.Q : ℤ) * y)
          + ρ (ms.lab k)) : ℤ) : ℝ) / (ct.b : ℝ) ^ (ms.s.lo k)) →
        H4.word ct.b (ms.s.lo k) (ms.s.hi k) (ct.P.eval ((m : ℤ) *
            (ct.zc ms.s x M u' t t' (Function.update ω k true) + (ct.Q : ℤ) * y) + ρ (ms.lab k))) =
          H4.word ct.b (ms.s.lo k) (ms.s.hi k) (ct.P.eval ((m : ℤ) *
            (ct.zc ms.s x M u' t t' ω + (ct.Q : ℤ) * y) + ρ (ms.lab k)))) :
    ‖innerP ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp x M u t t'‖ ≤
      ‖innerP ct m ρ ms ((k : ℕ) + 1) ((k : ℕ) + 1) (ms.s.band k) ε γ Rp x M u t t'‖ +
        2 * mfracP ct m ρ ms k c4 x M u t t' := by
  set mk : (Fin ct.H → ℕ) × ℕ → Prop := fun p =>
    ∃ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ), claim_high_bands_deleted_acts ct ms.s k ω ∧
      H4.dist1 (((ct.P.eval ((m : ℤ) * (ct.zc ms.s x M p.1 t t' ω + (ct.Q : ℤ) * p.2)
        + ρ (ms.lab k)) : ℤ) : ℝ) / (ct.b : ℝ) ^ (ms.s.lo k)) ≤ ct.Xr ^ (-c4) with hmk
  set Pi : ℕ → (Fin ct.H → ℕ) → ℕ → ℂ := fun kd u' y =>
    ∏ ω ∈ claim_high_bands_deleted_Om (N := N) ((k : ℕ) + 1),
      H4.cpow ω (FdP ct m ρ ms kd ω ε γ Rp (ct.zc ms.s x M u' t t' ω + (ct.Q : ℤ) * y))
    with hPi
  have hPi1 : ∀ kd u' y, ‖Pi kd u' y‖ = 1 := fun kd u' y =>
    claim_high_bands_deleted_prod_unit _ _ fun ω => FdP_norm ct m ρ ms _ _ _ _ _ _
  have hpt : ∀ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u, ∀ y ∈ Finset.range ct.Y,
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
      refine pairEqP ct m ρ ms hsort k ε γ Rp ω hωk _ _ fun hact => ?_
      refine hW u' hu' y (Finset.mem_range.1 hy) ω hω hact ?_
      by_contra hle
      exact hm ⟨ω, hω, hact, not_lt.1 hle⟩
  have hP := claim_high_bands_deleted_Pc_pos ct hR (ms.s.band k)
  have hYr : (0 : ℝ) < ct.Y := by exact_mod_cast hY
  have hD : 0 < claim_high_bands_deleted_Pc ct (ms.s.band k) * ct.Y := mul_pos hP hYr
  have hdiff : innerP ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp x M u t t' -
      innerP ct m ρ ms ((k : ℕ) + 1) ((k : ℕ) + 1) (ms.s.band k) ε γ Rp x M u t t' =
      ((claim_high_bands_deleted_Pc ct (ms.s.band k) * ct.Y : ℝ) : ℂ)⁻¹ *
        ∑ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u, ∑ y ∈ Finset.range ct.Y,
          (Pi k u' y - Pi ((k : ℕ) + 1) u' y) := by
    rw [innerP_eq, innerP_eq, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u' _ => ?_
    unfold SP
    rw [← Finset.sum_sub_distrib]
    rfl
  have hnorm : ‖innerP ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp x M u t t' -
      innerP ct m ρ ms ((k : ℕ) + 1) ((k : ℕ) + 1) (ms.s.band k) ε γ Rp x M u t t'‖
      ≤ 2 * mfracP ct m ρ ms k c4 x M u t t' := by
    rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hD.le]
    unfold mfracP
    have hsum : ‖∑ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u, ∑ y ∈ Finset.range ct.Y,
        (Pi k u' y - Pi ((k : ℕ) + 1) u' y)‖ ≤
        2 * (((claim_high_bands_deleted_T ct (ms.s.band k) u ×ˢ Finset.range ct.Y).filter mk).card
          : ℝ) := by
      calc _ ≤ ∑ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u, ∑ y ∈ Finset.range ct.Y,
            ‖Pi k u' y - Pi ((k : ℕ) + 1) u' y‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun u' _ => norm_sum_le _ _)
        _ ≤ ∑ u' ∈ claim_high_bands_deleted_T ct (ms.s.band k) u, ∑ y ∈ Finset.range ct.Y,
            2 * (if mk (u', y) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun u' hu' => Finset.sum_le_sum fun y hy => hpt u' hu' y hy
        _ = 2 * (((claim_high_bands_deleted_T ct (ms.s.band k) u ×ˢ Finset.range ct.Y).filter
              mk).card : ℝ) := by
            simp only [← Finset.mul_sum]
            rw [← Finset.sum_product' (f := fun u' y => if mk (u', y) then (1 : ℝ) else 0)]
            rw [Finset.sum_boole]
    calc (claim_high_bands_deleted_Pc ct (ms.s.band k) * ct.Y)⁻¹ * _ ≤
        (claim_high_bands_deleted_Pc ct (ms.s.band k) * ct.Y)⁻¹ *
          (2 * (((claim_high_bands_deleted_T ct (ms.s.band k) u ×ˢ Finset.range ct.Y).filter
            mk).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hD.le)
      _ = _ := by ring
  have := norm_sub_norm_le
    (innerP ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp x M u t t')
    (innerP ct m ρ ms ((k : ℕ) + 1) ((k : ℕ) + 1) (ms.s.band k) ε γ Rp x M u t t')
  linarith

/-- `CSAt` for the step's label applied to an acting unmarked pair of a stage-`(k+1)` sample. -/
theorem wordAgreeP (hb2 : 2 ≤ ct.b) (hR : ∀ h, 1 ≤ ct.R h)
    (hY : 1 ≤ ct.Y) {N : ℕ} (ms : MSched ct.H N q) (hOK : ct.SchedOK ms.s)
    (hINT : INTP ct ms) (k : Fin N) (c4 : ℝ) (x : ℤ) (M : ℕ)
    (hM : M ∈ ct.Mset) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ht : t ∈ ct.tbox ms.s)
    (ht' : t' ∈ ct.tbox ms.s)
    (hL : lawKP ct m ρ ms ((k : ℕ) + 1) x M u t t' ≠ 0)
    (hsmall : ∀ i : Fin ct.H, (ct.R i : ℝ) + N * ct.G i ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20))
    (hCS : CSAt ct m ρ (ms.lab k) c4) :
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
  unfold lawKP at hL
  have hjw : jwP ct m ρ x M ≠ 0 := fun h => hL (by rw [h]; simp)
  have hprod := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hL) k (Finset.mem_univ k)
  rw [if_pos (Nat.lt_succ_self _)] at hprod
  have hd1 := left_ne_zero_of_mul hprod
  have hd2 := right_ne_zero_of_mul hprod
  have hWx : (0 ≤ x ∧ x < 4 * (ct.Xn : ℤ)) ∧ WP ct m ρ 1 x M ≠ 0 := by
    unfold jwP WextP at hjw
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

end MC

/-- INT (6) per label on the `S⁺` support, `c40` and `η` before `P` (G3-CORNERS §5). OPEN. -/
def CauchyStepMC (b d q : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 → ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ ι : Fin q → Bool,
        MC.CSAt (cts ν) m ρ ι c4))

/-- the guard count (INT §6 ¶3) of every label under the `W⁺` law, `c40`, the saving and `η`
before `P` (G3-CORNERS §6: each label `P(m x + ρ ι)` has degree `d` and leading coefficient
`a_d m^d`). OPEN. -/
def GuardMC (b d q : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 → ∃ c : ℝ, 0 < c ∧
    ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ ι : Fin q → Bool, ∀ l : ℕ, (1.79 : ℝ) * ν ≤ l →
        (l : ℝ) + (cts ν).wd ((cts ν).H - 1) ≤ P.natDegree * ν + (cts ν).pr.CP →
        ∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M *
          ((((cts ν).ubox ×ˢ Finset.range (cts ν).Y).filter (fun uy =>
            H4.dist1 (((P.eval ((m : ℤ) * (cts ν).pos x M uy.1 uy.2 + ρ ι) : ℤ) : ℝ) / (b : ℝ) ^ l)
              ≤ ((b : ℝ) ^ ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin (cts ν).H, ((cts ν).R h : ℝ)) * (cts ν).Y)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MC.delsP_succ
#print axioms H4P.HL.UR.DC.IntMC.MC.FdP_succ
#print axioms H4P.HL.UR.DC.IntMC.MC.pairEqP
#print axioms H4P.HL.UR.DC.IntMC.MC.innerDiffP
#print axioms H4P.HL.UR.DC.IntMC.MC.wordAgreeP
