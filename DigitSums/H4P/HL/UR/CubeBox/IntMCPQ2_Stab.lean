import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ2_Marg
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_StabLab

/-!
# App. G, pairs in degree `d = 2`: `StabilityMCPQ` from `MargMCPQ` (the weight is `x`-free)

At `d = 2` every active slot `τ = (r, j, j', D)` of `PMCQ.activePPQ` has `r ≥ 2` and
`r + j' ≤ 2`, so its slot function `M^r (P_k)^{[r+j']}(x + ρ₀)/b^D` is a Hasse derivative of
order `≥ 2` of a quadratic: a constant (`d1220-scripts/mcpq_checks.py`, check 1). Hence
`WPPQ` does not depend on `x` (`WPPQ_const`), `WextPPQ` is `W₀ · 1[0 ≤ x < xN]`, and INT §5
stability reduces to counting the `≤ 4|S|` points where the indicator moves under the shift `S`
(`ind_shift_sum`), times the total `jwPPQ` mass (the first half of `MargMCPQ`), with
`|S| ≤ (2·H + 1) X^{0.901}` (`a_h ≤ ν/500`, `M ≤ 2X^{1/20}`, `Q ≤ X^{0.9}`, shifts `≤ X^{Δ/10}`).

PROVED (no `sorry`):
* `phiPP_const`, `WPPQ_const`, `WPPQ_nonneg'`, `ind_shift_sum`;
* **`stabilityMCPQ_of_marg : MargMCPQ → StabilityMCPQ`** (`d = 2`, saving `1/20`);
* **`mcPairQ_of_marg`** (`MargMCPQ`, `HighMCPQ`, `Eq9MCPQ`, `BlockDelMCPQ` → `MCPair`) and
  **`mcPairQ_of_open4 : Eq4MCPQ → HighMCPQ → Eq9MCPQ → BlockDelMCPQ → MCPair`**.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

/-- at `d = 2` the active pair slot functions do not depend on `x`. -/
theorem phiPP_const (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (hd2 : pc.P.natDegree = 2)
    (k : ℕ) (hk : k ≠ 0) (τ : ℕ × ℕ × ℕ × ℤ) (hτ : τ ∈ PMCQ.activePPQ pc) (x : ℤ) (M : ℕ) :
    PMC.phiPP pc ρ k τ x M = PMC.phiPP pc ρ k τ 0 M := by
  have hs : τ ∈ MC.slotsP pc.base := (Finset.mem_filter.1 hτ).1
  obtain ⟨h1, h2, h3⟩ := MC.mem_slotsP pc.base hs
  have hr : 2 ≤ τ.1 := ((claim_stability_mem_slots pc.base _).1 h1).1
  have hdeg := IntMCPD.labC_deg pc ρ k hk (lab0 q)
  have hdeg' : (PMC.labC pc ρ k (lab0 q)).P.natDegree = 2 := by
    have : (PMC.labC pc ρ k (lab0 q)).d = pc.base.d := hdeg
    unfold Ctx.d at this
    rw [this]; exact hd2
  have h0 : (hasseDeriv (τ.1 + τ.2.2.1) (PMC.labC pc ρ k (lab0 q)).P).natDegree = 0 := by
    rw [natDegree_hasseDeriv, hdeg']; omega
  unfold PMC.phiPP Ctx.phi
  simp only
  rw [eq_C_of_natDegree_eq_zero h0, eval_C, eval_C]

theorem WPPQ_const (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (hd2 : pc.P.natDegree = 2)
    (w : ℝ) (x : ℤ) (M k1 k2 : ℕ) (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0) :
    PMCQ.WPPQ pc ρ w x M k1 k2 = PMCQ.WPPQ pc ρ w 0 M k1 k2 := by
  unfold PMCQ.WPPQ
  refine Finset.prod_congr rfl fun τ hτ => ?_
  rw [phiPP_const pc ρ hd2 k1 hk1 τ hτ x M, phiPP_const pc ρ hd2 k2 hk2 τ hτ x M]

theorem WPPQ_nonneg' (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (x : ℤ) (M k1 k2 : ℕ) :
    0 ≤ PMCQ.WPPQ pc ρ 1 x M k1 k2 := by
  unfold PMCQ.WPPQ
  refine Finset.prod_nonneg fun τ _ => ?_
  have : 0 ≤ 1 * MC.sigP pc.base τ := by unfold MC.sigP Ctx.Xr; positivity
  unfold H4.ptent
  exact mul_nonneg (mul_nonneg (inv_nonneg.2 this) (le_max_left _ _))
    (mul_nonneg (inv_nonneg.2 this) (le_max_left _ _))

/-- the indicator of `[0, N)` moves at `≤ 4|S|` points under the shift `S`. -/
theorem ind_shift_sum (N : ℕ) (S : ℤ) (W : ℝ) (hW : 0 ≤ W) (a c : ℤ) :
    ∑ x ∈ Finset.Ico a c, |(if 0 ≤ x + S ∧ x + S < (N : ℤ) then W else 0)
        - (if 0 ≤ x ∧ x < (N : ℤ) then W else 0)| ≤ 4 * |(S : ℝ)| * W := by
  set s : ℤ := |S| with hsdef
  have hs1 : -s ≤ S := neg_abs_le S
  have hs2 : S ≤ s := le_abs_self S
  have hs0 : 0 ≤ s := abs_nonneg S
  set T : Finset ℤ := Finset.Ico (-s) s ∪ Finset.Ico ((N : ℤ) - s) ((N : ℤ) + s) with hT
  have hpt : ∀ x : ℤ, |(if 0 ≤ x + S ∧ x + S < (N : ℤ) then W else 0)
        - (if 0 ≤ x ∧ x < (N : ℤ) then W else 0)| ≤ if x ∈ T then W else 0 := by
    intro x
    by_cases hx : x ∈ T
    · rw [if_pos hx]
      split_ifs <;> simp [abs_of_nonneg hW, hW]
    · rw [if_neg hx]
      have hx' : ¬ (-s ≤ x ∧ x < s) ∧ ¬ ((N : ℤ) - s ≤ x ∧ x < (N : ℤ) + s) := by
        simpa [hT, Finset.mem_union, Finset.mem_Ico, not_or] using hx
      have key : (0 ≤ x + S ∧ x + S < (N : ℤ)) ↔ (0 ≤ x ∧ x < (N : ℤ)) := by
        obtain ⟨hA, hB⟩ := hx'
        constructor
        · rintro ⟨h1, h2⟩
          constructor
          · by_contra h; exact hA ⟨by omega, by omega⟩
          · by_contra h; exact hB ⟨by omega, by omega⟩
        · rintro ⟨h1, h2⟩
          constructor
          · by_contra h; exact hA ⟨by omega, by omega⟩
          · by_contra h; exact hB ⟨by omega, by omega⟩
      simp only [key, sub_self, abs_zero, le_refl]
  calc _ ≤ ∑ x ∈ Finset.Ico a c, (if x ∈ T then W else 0) := Finset.sum_le_sum fun x _ => hpt x
    _ ≤ ∑ x ∈ T, W := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.1 hx).2)
          fun _ _ _ => hW
    _ = (T.card : ℝ) * W := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * |(S : ℝ)| * W := by
        refine mul_le_mul_of_nonneg_right ?_ hW
        have hc : T.card ≤ (Finset.Ico (-s) s).card + (Finset.Ico ((N : ℤ) - s) ((N : ℤ) + s)).card :=
          Finset.card_union_le _ _
        rw [Int.card_Ico, Int.card_Ico] at hc
        have e1 : (s - -s).toNat = 2 * s.toNat := by omega
        have e2 : ((N : ℤ) + s - ((N : ℤ) - s)).toNat = 2 * s.toNat := by omega
        rw [e1, e2] at hc
        have hsR : ((s.toNat : ℕ) : ℝ) = |(S : ℝ)| := by
          rw [← Int.cast_abs]
          have : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg hs0
          rw [← hsdef, ← this]; push_cast; rfl
        have : (T.card : ℝ) ≤ ((2 * s.toNat + 2 * s.toNat : ℕ) : ℝ) := by exact_mod_cast hc
        rw [Nat.cast_add, Nat.cast_mul, hsR] at this
        push_cast at this
        linarith

set_option maxHeartbeats 4000000 in
/-- **PROVED** (`d = 2`): INT §5 stability for the `d = 2` pair weight from the total `jwPPQ`
mass (first half of `MargMCPQ`), the weight being `x`-free; saving `1/20`, offsets `η` of
`MargMCPQ`. -/
theorem stabilityMCPQ_of_marg (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hdd2 : d = 2) (q : ℕ) (u : ℝ)
    (hu : 0 < u) (hMg : MargMCPQ b d q u) : StabilityMCPQ b d q u := by
  intro m E hE a0 c0 l' ha hc0
  obtain ⟨k0, hk⟩ := hMg m E hE a0 c0 l' ha hc0
  refine ⟨k0, fun k hk0 hkl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hkl
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  refine ⟨χ0, hχ0, fun χ hχ hχ' => ?_⟩
  obtain ⟨cm, hcm, ηm, hηm, hMass⟩ := G χ hχ hχ'
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hlamv : lam d = 1 / 2000 := by unfold lam; rw [hdd2]; norm_num
  refine ⟨1 / 20, by norm_num, ηm, hηm, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd2 : P.natDegree = 2 := hdd2
  obtain ⟨Cm, hCm, νm, HM⟩ := hMass P rfl hlead CP hCP ν1 bands hbands
  dsimp only [pwithCP] at hbands HM ⊢
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  set Δ : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔdef
  have hmk1 : (1 : ℝ) ≤ (m : ℝ) ^ k := one_le_pow₀ hm1
  have hΔ : 0 < Δ := by rw [hΔdef, hlamv]; positivity
  have hΔle : Δ ≤ 1 / 1000 := by
    rw [hΔdef, hlamv, div_le_iff₀ (by positivity)]; nlinarith
  set HB : ℝ := 4 * (3 * (P.natDegree : ℝ) + 2) / Δ with hHB
  have hHB0 : 0 ≤ HB := by positivity
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  refine ⟨(2 * HB + 1) * (1 + Cm), by positivity, max (max ν1 (max CP 1)) νm, ?_⟩
  intro ν hν K hK ρo hρo
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνm : νm ≤ ν := le_trans (le_max_right _ _) hν
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have ht := tv_bounds hb hνone hK1 hK.2
  have ha2 : a0 (tv b ν K) ≤ 2 * lam P.natDegree := (ha _ ht.1 ht.2).2.1
  have hBν : BandsOKP P (pp.at b ν K) ν (tv b ν K) (bands ν K) := hbands ν hν1 K hK
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  intro uu yy huu hyy
  set ct : Ctx := pc.base with hct
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXr : ct.Xr = X := rfl
  have hctΔ : ct.Δ = Δ := rfl
  -- sizes (as in `samplingMCPQ_of_parts`)
  have hal : ∀ h : Fin ct.H, (b : ℝ) ^ (ct.bd.a h) ≤ X ^ (1 / 500 : ℝ) := by
    intro h
    obtain ⟨-, -, -, -, l, -, -, e, he, e', -, -, hae⟩ := hBν.2.2.2.2 h h.2
    have hae' : (bands ν K).a h = ⌊(a0 (tv b ν K) + lam P.natDegree * e / (m : ℝ) ^ k) * ν⌋₊ :=
      hae
    have he' : e ∈ digitSet m E k := he
    apply claim_sampling_powle b ν _ (by omega)
    have hemk : (e : ℝ) < (m : ℝ) ^ k := by
      exact_mod_cast claim_sampling_digitSet_lt m E k hE.2.1 e he'
    have hmk : (0 : ℝ) < (m : ℝ) ^ k := by positivity
    have hfr : (e : ℝ) / (m : ℝ) ^ k ≤ 1 := (div_le_one hmk).2 hemk.le
    have hfr0 : 0 ≤ (e : ℝ) / (m : ℝ) ^ k := by positivity
    have hν0 : (0 : ℝ) ≤ ν := by positivity
    have hlam0 : 0 < lam P.natDegree := by rw [hlamv]; norm_num
    have hlo : 0 ≤ (a0 (tv b ν K) + lam P.natDegree * e / (m : ℝ) ^ k) * ν := by
      have : 0 ≤ lam P.natDegree * e / (m : ℝ) ^ k := by positivity
      have ha1 : lam P.natDegree ≤ a0 (tv b ν K) := (ha _ ht.1 ht.2).1
      nlinarith
    show ((bands ν K).a h : ℝ) ≤ 1 / 500 * ν
    rw [hae']
    refine (Nat.floor_le hlo).trans ?_
    have : lam P.natDegree * e / (m : ℝ) ^ k ≤ lam P.natDegree := by
      rw [mul_div_assoc]; nlinarith
    have hs3 : a0 (tv b ν K) + lam P.natDegree * e / (m : ℝ) ^ k ≤ 1 / 500 := by
      have ha2' := ha2
      rw [hlamv] at this ha2' ⊢
      linarith
    exact mul_le_mul_of_nonneg_right hs3 hν0
  have hMle : ∀ M ∈ (Q2.Mset pc), (M : ℝ) ≤ 2 * X ^ (1 / 20 : ℝ) := by
    intro M hM
    rw [Q2.Mset, H4.IntQ.C2.Mset, Finset.mem_Icc] at hM
    have h1 : (M : ℝ) ≤ 2 * ct.Xr ^ H4.IntQ.muQ :=
      (Nat.cast_le.2 hM.2).trans (Nat.floor_le (by unfold Ctx.Xr; positivity))
    rw [hXr, show H4.IntQ.muQ = (1 / 20 : ℝ) by unfold H4.IntQ.muQ; norm_num] at h1
    exact h1
  have hQ : (ct.Q : ℝ) ≤ X ^ (0.9 : ℝ) := by
    show ((b ^ Aex ν : ℕ) : ℝ) ≤ X ^ (0.9 : ℝ)
    push_cast
    apply claim_sampling_powle b ν _ (by omega)
    exact Nat.floor_le (by positivity)
  have hHle : (ct.H : ℝ) ≤ HB :=
    claimP_sampling_Hbound P (pp.at b ν K) ν (tv b ν K) (bands ν K) hBν hΔ hνCP hνone ht.1 ht.2
  -- the shift bound
  have hsh : ((b : ℝ) ^ ν) ^ (pc.base.Δ / 10) ≤ X ^ (1 / 1000 : ℝ) := by
    rw [← hXdef]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by rw [show pc.base.Δ = Δ from rfl]; linarith)
  have hS : ∀ M ∈ (Q2.Mset pc), ∀ k1 k2,
      |((∑ h : Fin pc.H, ct.q h M * uu h M k1 k2 + (ct.Q : ℤ) * yy M k1 k2 : ℤ) : ℝ)|
        ≤ (2 * HB + 1) * X ^ (0.901 : ℝ) := by
    intro M hM k1 k2
    have hterm : ∀ h : Fin ct.H, |((ct.q h M * uu h M k1 k2 : ℤ) : ℝ)| ≤ 2 * X ^ (0.053 : ℝ) := by
      intro h
      have e1 : ((ct.q h M * uu h M k1 k2 : ℤ) : ℝ) = (b : ℝ) ^ (ct.bd.a h) * M * (uu h M k1 k2 : ℝ) := by
        unfold Ctx.q; push_cast; rfl
      rw [e1, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (b : ℝ) ^ (ct.bd.a h)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ))]
      have hp : X ^ (1 / 500 : ℝ) * (2 * X ^ (1 / 20 : ℝ)) * X ^ (1 / 1000 : ℝ)
          = 2 * X ^ (0.053 : ℝ) := by
        rw [show (0.053 : ℝ) = 1 / 500 + 1 / 20 + 1 / 1000 by norm_num,
          Real.rpow_add hX0, Real.rpow_add hX0]
        ring
      rw [← hp]
      have hu' : |(uu h M k1 k2 : ℝ)| ≤ X ^ (1 / 1000 : ℝ) := by
        have := huu h M k1 k2
        exact this.trans hsh
      exact mul_le_mul (mul_le_mul (hal h) (hMle M hM) (by positivity) (by positivity)) hu'
        (abs_nonneg _) (by positivity)
    have hsum : |((∑ h : Fin ct.H, ct.q h M * uu h M k1 k2 : ℤ) : ℝ)| ≤ HB * (2 * X ^ (0.053 : ℝ)) := by
      rw [Int.cast_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ h : Fin ct.H, |((ct.q h M * uu h M k1 k2 : ℤ) : ℝ)|
          ≤ ∑ h : Fin ct.H, 2 * X ^ (0.053 : ℝ) := Finset.sum_le_sum fun h _ => hterm h
        _ = (ct.H : ℝ) * (2 * X ^ (0.053 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ HB * (2 * X ^ (0.053 : ℝ)) := mul_le_mul_of_nonneg_right hHle (by positivity)
    have hQy : |(((ct.Q : ℤ) * yy M k1 k2 : ℤ) : ℝ)| ≤ X ^ (0.901 : ℝ) := by
      push_cast
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ct.Q : ℝ))]
      have hp : X ^ (0.9 : ℝ) * X ^ (1 / 1000 : ℝ) = X ^ (0.901 : ℝ) := by
        rw [← Real.rpow_add hX0]; norm_num
      rw [← hp]
      have hy' : |(yy M k1 k2 : ℝ)| ≤ X ^ (1 / 1000 : ℝ) := by
        have := hyy M k1 k2
        exact this.trans hsh
      exact mul_le_mul hQ hy' (abs_nonneg _) (by positivity)
    have h53 : X ^ (0.053 : ℝ) ≤ X ^ (0.901 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have : |((∑ h : Fin pc.H, ct.q h M * uu h M k1 k2 + (ct.Q : ℤ) * yy M k1 k2 : ℤ) : ℝ)|
        ≤ |((∑ h : Fin ct.H, ct.q h M * uu h M k1 k2 : ℤ) : ℝ)| + |(((ct.Q : ℤ) * yy M k1 k2 : ℤ) : ℝ)| := by
      rw [Int.cast_add]; exact abs_add_le _ _
    have := mul_le_mul_of_nonneg_left h53 hHB0
    nlinarith
  -- the weight is `x`-free; the stability sum is a boundary count
  set Z := PMCQ.ZPPQ pc 1 with hZdef
  have hZ0 : 0 ≤ Z := PMCQ.ZPPQ_nonneg pc 1
  set Den : ℝ := (pc.xN : ℝ) * (Q2.Mset pc).card * (K : ℝ) ^ 2 with hDen
  have hDen0 : 0 ≤ Den := by positivity
  set j0 : ℕ → ℕ → ℕ → ℝ := fun M k1 k2 => PMCQ.WPPQ pc ρo 1 0 M k1 k2 / Z / Den with hj0
  have hj00 : ∀ M k1 k2, 0 ≤ j0 M k1 k2 := fun M k1 k2 =>
    div_nonneg (div_nonneg (WPPQ_nonneg' pc ρo 0 M k1 k2) hZ0) hDen0
  have hkne : ∀ k ∈ pc.kbox, k ≠ 0 := by
    intro k hk
    have := (Finset.mem_Ico.1 hk).1
    show k ≠ 0
    have : K ≤ k := this
    omega
  have hWext : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∀ (z : ℤ) (M : ℕ), PMCQ.WextPPQ pc ρo 1 z M k1 k2
      = if 0 ≤ z ∧ z < (pc.xN : ℤ) then PMCQ.WPPQ pc ρo 1 0 M k1 k2 else 0 := by
    intro k1 hk1 k2 hk2 z M
    unfold PMCQ.WextPPQ
    rw [WPPQ_const pc ρo hd2 1 z M k1 k2 (hkne k1 hk1) (hkne k2 hk2)]
  have hpair : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox,
      ∑ x ∈ Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ (Q2.Mset pc),
        |PMCQ.WextPPQ pc ρo 1 (x + ∑ h : Fin pc.H, ct.q h M * uu h M k1 k2
            + (ct.Q : ℤ) * yy M k1 k2) M k1 k2 - PMCQ.WextPPQ pc ρo 1 x M k1 k2| / Z / Den
        ≤ ∑ M ∈ (Q2.Mset pc), 4 * ((2 * HB + 1) * X ^ (0.901 : ℝ)) * j0 M k1 k2 := by
    intro k1 hk1 k2 hk2
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun M hM => ?_
    rw [← Finset.sum_div, ← Finset.sum_div]
    simp only [hWext k1 hk1 k2 hk2, add_assoc]
    have hind := ind_shift_sum pc.xN (∑ h : Fin pc.H, ct.q h M * uu h M k1 k2
      + (ct.Q : ℤ) * yy M k1 k2) (PMCQ.WPPQ pc ρo 1 0 M k1 k2) (WPPQ_nonneg' pc ρo 0 M k1 k2)
      (-(pc.Xn : ℤ)) (pc.xN + pc.Xn)
    simp only [← add_assoc] at hind ⊢
    have h4 : 4 * |((∑ h : Fin pc.H, ct.q h M * uu h M k1 k2 + (ct.Q : ℤ) * yy M k1 k2 : ℤ) : ℝ)|
        * PMCQ.WPPQ pc ρo 1 0 M k1 k2
        ≤ 4 * ((2 * HB + 1) * X ^ (0.901 : ℝ)) * PMCQ.WPPQ pc ρo 1 0 M k1 k2 :=
      mul_le_mul_of_nonneg_right (by linarith [hS M hM k1 k2]) (WPPQ_nonneg' pc ρo 0 M k1 k2)
    have := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hind.trans h4) hZ0) hDen0
    refine this.trans (le_of_eq ?_)
    simp only [hj0]
    ring
  -- the total `jwPPQ` mass
  have hxN : (pc.xN : ℝ) = 4 * b * X := by
    show ((4 * b * b ^ ν : ℕ) : ℝ) = 4 * b * X
    push_cast; rfl
  have hxNpos : (0 : ℝ) < pc.xN := by rw [hxN]; positivity
  have hjw : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ (Q2.Mset pc),
      PMCQ.jwPPQ pc ρo (x : ℤ) M k1 k2 = (pc.xN : ℝ) * ∑ M ∈ (Q2.Mset pc), j0 M k1 k2 := by
    intro k1 hk1 k2 hk2
    have : ∀ x ∈ Finset.range pc.xN, ∑ M ∈ (Q2.Mset pc), PMCQ.jwPPQ pc ρo (x : ℤ) M k1 k2
        = ∑ M ∈ (Q2.Mset pc), j0 M k1 k2 := by
      intro x hx
      refine Finset.sum_congr rfl fun M _ => ?_
      have hx' : 0 ≤ (x : ℤ) ∧ (x : ℤ) < (pc.xN : ℤ) := by
        rw [Finset.mem_range] at hx
        exact ⟨by positivity, by exact_mod_cast hx⟩
      unfold PMCQ.jwPPQ
      rw [hWext k1 hk1 k2 hk2, if_pos hx']
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmass := (HM ν hνm K hK ρo hρo).1
  have hXc : ((b : ℝ) ^ ν) ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
  have hmass' : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ M ∈ (Q2.Mset pc), j0 M k1 k2
      ≤ (1 + Cm) / (pc.xN : ℝ) := by
    have e : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ (Q2.Mset pc),
        PMCQ.jwPPQ pc ρo (x : ℤ) M k1 k2
        = (pc.xN : ℝ) * ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ M ∈ (Q2.Mset pc), j0 M k1 k2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k1 hk1 => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k2 hk2 => hjw k1 hk1 k2 hk2
    have h1 := (abs_le.1 hmass).2
    have h2 : (pc.xN : ℝ) * ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ M ∈ (Q2.Mset pc), j0 M k1 k2
        ≤ 1 + Cm := by
      have := mul_le_mul_of_nonneg_left hXc hCm
      rw [e] at h1
      linarith
    rw [le_div_iff₀ hxNpos]; linarith
  have hX95 : X ^ (0.901 : ℝ) ≤ X ^ (-(1 / 20 : ℝ)) * X := by
    rw [show X ^ (-(1 / 20 : ℝ)) * X = X ^ (0.95 : ℝ) by
      rw [← Real.rpow_add_one hX0.ne']; norm_num]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hb1' : (1 : ℝ) ≤ b := hb1.le
  have h' : X ^ (0.901 : ℝ) / (b * X) ≤ X ^ (-(1 / 20 : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    have : X ^ (-(1 / 20 : ℝ)) * X ≤ X ^ (-(1 / 20 : ℝ)) * (b * X) := by
      have h0 : 0 ≤ X ^ (-(1 / 20 : ℝ)) := by positivity
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hX0.le hb1') h0
    exact hX95.trans this
  have hA : 0 ≤ (2 * HB + 1) * (1 + Cm) := by positivity
  calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ M ∈ (Q2.Mset pc),
          4 * ((2 * HB + 1) * X ^ (0.901 : ℝ)) * j0 M k1 k2 :=
        Finset.sum_le_sum fun k1 hk1 => Finset.sum_le_sum fun k2 hk2 => hpair k1 hk1 k2 hk2
    _ = 4 * ((2 * HB + 1) * X ^ (0.901 : ℝ)) *
          ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ M ∈ (Q2.Mset pc), j0 M k1 k2 := by
        simp only [Finset.mul_sum]
    _ ≤ 4 * ((2 * HB + 1) * X ^ (0.901 : ℝ)) * ((1 + Cm) / (pc.xN : ℝ)) :=
        mul_le_mul_of_nonneg_left hmass' (by positivity)
    _ = (2 * HB + 1) * (1 + Cm) * (X ^ (0.901 : ℝ) / (b * X)) := by
        rw [hxN]; field_simp
    _ ≤ (2 * HB + 1) * (1 + Cm) * X ^ (-(1 / 20 : ℝ)) := mul_le_mul_of_nonneg_left h' hA


/-- **The `d = 2` pair skeleton** (PROVED): `MCPair` for every quadratic `P` from `MargMCPQ`,
`HighMCPQ`, `Eq9MCPQ`, `BlockDelMCPQ` (stability is a theorem of the mass half). -/
theorem mcPairQ_of_marg (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hMg : MargMCPQ b 2 q u) (hH : HighMCPQ b γ 0 q u)
    (h9 : Eq9MCPQ b q u) (hbd : BlockDelMCPQ b hb γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPairQ_of_open2 b hb γ hγ q u hu hMg (stabilityMCPQ_of_marg b hb 2 rfl q u hu hMg) hH h9 hbd

/-- **The `d = 2` pair skeleton, current state** (PROVED): `MCPair` for every quadratic `P`
(saving and offset exponent before `P`) from the four nodes `Eq4MCPQ`, `HighMCPQ`, `Eq9MCPQ`,
`BlockDelMCPQ` (`SamplingMCPQ` and `MassMCPQ` are discharged). -/
theorem mcPairQ_of_open4 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (h4 : Eq4MCPQ b 2 q u) (hH : HighMCPQ b γ 0 q u)
    (h9 : Eq9MCPQ b q u) (hbd : BlockDelMCPQ b hb γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPairQ_of_marg b hb γ hγ q u hu (margMCPQ_of_eq4 b hb 2 q u hu h4) hH h9 hbd

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.phiPP_const
#print axioms H4P.HL.UR.DC.IntMCPQ.WPPQ_const
#print axioms H4P.HL.UR.DC.IntMCPQ.ind_shift_sum
#print axioms H4P.HL.UR.DC.IntMCPQ.stabilityMCPQ_of_marg
#print axioms H4P.HL.UR.DC.IntMCPQ.mcPairQ_of_marg
#print axioms H4P.HL.UR.DC.IntMCPQ.mcPairQ_of_open4
