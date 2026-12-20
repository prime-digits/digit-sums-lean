import DigitSums.H4P.HL.UR.CubeBox.IntMCRegP

/-!
# G4 corner family (thread mcA): the `S⁺` rerun of (4), analytic core

Port of the Fourier part of `H4/IntC_claim_eq4.lean` (`claim_eq4_W_trunc`, `_Z_trunc`, `_core`,
`_mass_le`, `_eps_le`) to the `S⁺` weight `W⁺ = ∏_{activeP} ptent(σ_{r j'}, φ⁺)`
(G3-CORNERS §4): the index set is `activeP`, the phases `phiP`, the widths `sigP`, the zero modes
`zeroModeP` (grouped coefficient per `(r, j')` with the factor `m^{-(j'-j)}`).
New mathematics in this file: `PhiM_group` (the phase of a mode is `Σ_{(r, j')} M^r m^{r+j'}
P_{r+j'}(m x + ρ₀) G_{r j'}(n)`), hence `zeroModeP_e` (zero modes have phase `0`); the rest is the
public proof with the index set changed.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4 H4.Int H4.IntU
open scoped Classical

noncomputable section

namespace MC

variable (ct : Ctx) {q : ℕ} (mf : ℕ) (ρ : (Fin q → Bool) → ℤ)

theorem mem_slotsP {τ : ℕ × ℕ × ℕ × ℤ} (h : τ ∈ slotsP ct) :
    (τ.1, τ.2.1, τ.2.2.2) ∈ ct.slots ∧ τ.2.1 ≤ τ.2.2.1 ∧ τ.1 + τ.2.2.1 ≤ ct.d := by
  unfold slotsP at h
  rw [Finset.mem_image] at h
  obtain ⟨p, hp, rfl⟩ := h
  rw [Finset.mem_filter, Finset.mem_product] at hp
  exact ⟨by simpa using hp.1.1, hp.2.1, hp.2.2⟩

theorem mem_activeP {τ : ℕ × ℕ × ℕ × ℤ} (h : τ ∈ activeP ct) :
    2 ≤ τ.1 ∧ τ.2.1 ≤ τ.2.2.1 ∧ τ.1 + τ.2.2.1 ≤ ct.d := by
  obtain ⟨hs, h1, h2⟩ := mem_slotsP ct (Finset.mem_filter.mp h).1
  exact ⟨(ct.claim_eq4_mem_slots hs).1, h1, h2⟩

/-- grouped coefficient `G_{r j'}(n) = Σ n_τ m^{-(j'-j)} b^{-D}` (the quantity in `zeroModeP`). -/
def gP (n : activeP ct → ℤ) (r j' : ℕ) : ℝ :=
  ∑ τ : activeP ct, if τ.1.1 = r ∧ τ.1.2.2.1 = j' then
      (n τ : ℝ) * (mf : ℝ) ^ (-((τ.1.2.2.1 : ℤ) - τ.1.2.1)) * (ct.b : ℝ) ^ (-τ.1.2.2.2) else 0

/-- the phase of a mode `n`. -/
def PhiM (n : (activeP ct) → ℤ) (x : ℤ) (M : ℕ) : ℝ :=
  ∑ τ : (activeP ct), (n τ : ℝ) * phiP ct mf ρ τ.1 x M

/-- its coefficient. -/
def cP (w : ℝ) (n : (activeP ct) → ℤ) : ℝ :=
  ∏ τ : (activeP ct), ptentCoeff (w * sigP ct τ.1) (n τ)

/-- the box of modes `|n_τ| ≤ N`. -/
def boxP (N : ℕ) : Finset ((activeP ct) → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(N : ℤ)) N

/-- the absolute Fourier mass `∏ σ⁻¹`. -/
def massP (w : ℝ) : ℝ := ∏ τ : (activeP ct), (w * sigP ct τ.1)⁻¹

/-- the truncated mass. -/
def tmassP (w : ℝ) (N : ℕ) : ℝ :=
  ∏ τ : (activeP ct), ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * sigP ct τ.1) z

theorem cP_nonneg (w : ℝ) (n : (activeP ct) → ℤ) : 0 ≤ cP ct w n :=
  Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _

theorem boxP_sum (w : ℝ) (N : ℕ) :
    ∑ n ∈ boxP ct N, cP ct w n = tmassP ct w N := by
  unfold boxP cP tmassP
  exact (Finset.prod_univ_sum _ _).symm

theorem sumP_le_mass (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w)
    (hσ : ∀ τ : (activeP ct), w * sigP ct τ.1 ≤ 1 / 2) (u : Finset ((activeP ct) → ℤ)) :
    ∑ n ∈ u, cP ct w n ≤ massP ct w := by
  have := claim_eq4_sum_le_prod (fun τ : (activeP ct) => fun z => ptentCoeff (w * sigP ct τ.1) z)
    (fun τ z => ptentCoeff_nonneg _ z)
    (fun τ => ptentCoeff_summable _ (mul_pos hw (sigP_pos ct hb τ.1))) u
  unfold cP massP
  refine this.trans (le_of_eq (Finset.prod_congr rfl fun τ _ => ?_))
  exact claim_eq4_coeff_tsum _ (mul_pos hw (sigP_pos ct hb τ.1)) (hσ τ)

theorem tmassP_le (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w)
    (hσ : ∀ τ : (activeP ct), w * sigP ct τ.1 ≤ 1 / 2) (N : ℕ) :
    tmassP ct w N ≤ massP ct w := by
  rw [← boxP_sum ct]; exact sumP_le_mass ct hb w hw hσ _

theorem WP_trunc (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w)
    (hσ : ∀ τ : (activeP ct), w * sigP ct τ.1 ≤ 1 / 2) (N : ℕ) (x : ℤ) (M : ℕ) :
    ‖(WP ct mf ρ w x M : ℂ) - ∑ n ∈ boxP ct N,
        (cP ct w n : ℂ) * Spec.e (PhiM ct mf ρ n x M)‖
      ≤ massP ct w - tmassP ct w N := by
  have hexp : ∑ n ∈ boxP ct N, (cP ct w n : ℂ) * Spec.e (PhiM ct mf ρ n x M)
      = ∏ τ : (activeP ct), ∑ z ∈ Icc (-(N : ℤ)) N,
          (ptentCoeff (w * sigP ct τ.1) z : ℂ) * Spec.e (z * phiP ct mf ρ τ.1 x M) := by
    rw [Finset.prod_univ_sum]
    unfold boxP
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold cP PhiM
    rw [CA.e_sum, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [hexp]
  have hW : (WP ct mf ρ w x M : ℂ) = ∏ τ : (activeP ct), (ptent (w * sigP ct τ.1) (phiP ct mf ρ τ.1 x M) : ℂ) := by
    unfold WP
    rw [Complex.ofReal_prod]
    exact (Finset.prod_coe_sort (activeP ct)
      (fun τ => (ptent (w * sigP ct τ) (phiP ct mf ρ τ x M) : ℂ))).symm
  rw [hW]
  unfold massP tmassP
  apply claim_eq4_prod_diff
  · intro τ _
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
    rw [norm_mul, CA.norm_e, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (ptentCoeff_nonneg _ _)]
  · intro τ _
    exact claim_eq4_tail _ (mul_pos hw (sigP_pos ct hb τ.1)) (hσ τ) N _

theorem ZP_trunc (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w)
    (hσ : ∀ τ : (activeP ct), w * sigP ct τ.1 ≤ 1 / 2) (N : ℕ) :
    |ZP ct mf w - ∑ n ∈ (boxP ct N).filter (zeroModeP ct mf), cP ct w n|
      ≤ massP ct w - tmassP ct w N := by
  set g : ((activeP ct) → ℤ) → ℝ := fun n => if (zeroModeP ct mf) n then
      ∏ τ : (activeP ct), ptentCoeff (w * sigP ct τ.1) (n τ) else 0 with hg
  have hgs : Summable g := ZPsummable ct mf hb w hw
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [hg]; split_ifs
    · exact Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _
    · exact le_rfl
  have hgc : ∀ n, g n ≤ cP ct w n := fun n => by
    simp only [hg]; split_ifs
    · exact le_rfl
    · exact cP_nonneg ct w n
  have hZ : ZP ct mf w = ∑ n ∈ boxP ct N, g n +
      ∑' n : ↥((boxP ct N : Set ((activeP ct) → ℤ))ᶜ), g n := by
    unfold ZP
    exact (hgs.sum_add_tsum_compl).symm
  have hfil : ∑ n ∈ (boxP ct N).filter (zeroModeP ct mf), cP ct w n
      = ∑ n ∈ boxP ct N, g n := by
    rw [Finset.sum_filter]; rfl
  rw [hZ, hfil, add_sub_cancel_left]
  have hT0 : 0 ≤ ∑' n : ↥((boxP ct N : Set ((activeP ct) → ℤ))ᶜ), g n :=
    tsum_nonneg fun n => hg0 n
  rw [abs_of_nonneg hT0]
  refine Real.tsum_le_of_sum_le
    (f := fun n : ↥((boxP ct N : Set ((activeP ct) → ℤ))ᶜ) => g n) (fun n => hg0 n) ?_
  intro u
  have hdisj : Disjoint (u.map (Function.Embedding.subtype _)) (boxP ct N) := by
    rw [Finset.disjoint_left]
    intro n hn hbox
    obtain ⟨n', _, rfl⟩ := Finset.mem_map.mp hn
    exact n'.2 hbox
  have h1 : ∑ n ∈ u, g n ≤ ∑ n ∈ u.map (Function.Embedding.subtype _), cP ct w n := by
    rw [Finset.sum_map]
    exact Finset.sum_le_sum fun n _ => hgc n
  have h2 := sumP_le_mass ct hb w hw hσ
    (u.map (Function.Embedding.subtype _) ∪ boxP ct N)
  rw [Finset.sum_union hdisj, boxP_sum ct] at h2
  linarith





/-- **NEW (G3-CORNERS §4)**: the phase of a mode grouped by `(r, j')`. -/
theorem PhiM_group (hmf : mf ≠ 0) (n : activeP ct → ℤ) (x : ℤ) (M : ℕ) :
    PhiM ct mf ρ n x M = ∑ rj ∈ range (ct.d + 1) ×ˢ range (ct.d + 1),
      (M : ℝ) ^ rj.1 * (mf : ℝ) ^ (rj.1 + rj.2) *
        (((hasseDeriv (rj.1 + rj.2) ct.P).eval ((mf : ℤ) * x + ρ (lab0 q)) : ℤ) : ℝ) *
        gP ct mf n rj.1 rj.2 := by
  unfold PhiM gP
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hmem : (τ.1.1, τ.1.2.2.1) ∈ range (ct.d + 1) ×ˢ range (ct.d + 1) := by
    have := mem_activeP ct τ.2
    simp only [Finset.mem_product, Finset.mem_range]; omega
  have hm0 : (mf : ℝ) ≠ 0 := by exact_mod_cast hmf
  have : ∀ rj : ℕ × ℕ, ((M : ℝ) ^ rj.1 * (mf : ℝ) ^ (rj.1 + rj.2) *
      (((hasseDeriv (rj.1 + rj.2) ct.P).eval ((mf : ℤ) * x + ρ (lab0 q)) : ℤ) : ℝ) *
      if τ.1.1 = rj.1 ∧ τ.1.2.2.1 = rj.2 then (n τ : ℝ) *
        (mf : ℝ) ^ (-((τ.1.2.2.1 : ℤ) - τ.1.2.1)) * (ct.b : ℝ) ^ (-τ.1.2.2.2) else 0)
      = if (τ.1.1, τ.1.2.2.1) = rj then (n τ : ℝ) * phiP ct mf ρ τ.1 x M else 0 := by
    intro rj
    by_cases hc : (τ.1.1, τ.1.2.2.1) = rj
    · subst hc
      simp only [and_self, if_true]
      have hjj := (mem_activeP ct τ.2).2.1
      unfold phiP
      have hpow : (mf : ℝ) ^ (τ.1.1 + τ.1.2.2.1) * (mf : ℝ) ^ (-((τ.1.2.2.1 : ℤ) - τ.1.2.1))
          = (mf : ℝ) ^ (τ.1.1 + τ.1.2.1) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hm0]
        congr 1
        push_cast
        ring
      rw [← hpow, zpow_neg (ct.b : ℝ) τ.1.2.2.2, div_eq_mul_inv]
      ring
    · have hc' : ¬ (τ.1.1 = rj.1 ∧ τ.1.2.2.1 = rj.2) := by
        intro h; apply hc; exact Prod.ext h.1 h.2
      rw [if_neg hc', if_neg hc, mul_zero]
  simp_rw [this]
  rw [Finset.sum_ite_eq]
  rw [if_pos hmem]

/-- zero modes have phase `0`. -/
theorem zeroModeP_e (hmf : mf ≠ 0) (n : activeP ct → ℤ) (hn : zeroModeP ct mf n) (x : ℤ) (M : ℕ) :
    Spec.e (PhiM ct mf ρ n x M) = 1 := by
  rw [PhiM_group ct mf ρ hmf]
  have : ∀ rj ∈ range (ct.d + 1) ×ˢ range (ct.d + 1),
      (M : ℝ) ^ rj.1 * (mf : ℝ) ^ (rj.1 + rj.2) *
        (((hasseDeriv (rj.1 + rj.2) ct.P).eval ((mf : ℤ) * x + ρ (lab0 q)) : ℤ) : ℝ) *
        gP ct mf n rj.1 rj.2 = 0 := by
    intro rj _
    have h := hn rj.1 rj.2
    unfold gP
    rw [h, mul_zero]
  rw [Finset.sum_eq_zero this, CA.e_zero]

set_option maxHeartbeats 1000000 in
theorem coreP (hmf : mf ≠ 0) (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w)
    (hσ : ∀ τ : (activeP ct), w * sigP ct τ.1 ≤ 1 / 2) (N : ℕ) (β : ℝ) (hβ0 : 0 ≤ β)
    (hM : ct.Mset.Nonempty) (hX : 0 < ct.Xn)
    (hβ : ∀ n ∈ boxP ct N \ (boxP ct N).filter (zeroModeP ct mf),
      ∀ n' ∈ boxP ct N \ (boxP ct N).filter (zeroModeP ct mf),
      ‖((range (4 * ct.Xn)).card : ℂ)⁻¹ * ((ct.Mset.card : ℂ) ^ 2)⁻¹ *
        ∑ x ∈ range (4 * ct.Xn), ∑ m ∈ ct.Mset, ∑ m' ∈ ct.Mset,
          Spec.e (PhiM ct mf ρ n x m - PhiM ct mf ρ n' x m')‖ ≤ β) :
    ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn),
        ((ct.Mset.card : ℝ)⁻¹ * ∑ M ∈ ct.Mset, WP ct mf ρ w x M - ZP ct mf w) ^ 2
      ≤ 2 * massP ct w ^ 2 * β +
        8 * (massP ct w - tmassP ct w N) ^ 2 := by
  set box := boxP ct N
  set S0 := box.filter (zeroModeP ct mf)
  set ε := massP ct w - tmassP ct w N with hε
  have hε0 : 0 ≤ ε := by rw [hε]; linarith [tmassP_le ct hb w hw hσ N]
  have hXne : (range (4 * ct.Xn)).Nonempty := by
    rw [Finset.nonempty_range_iff]; omega
  have SM := second_moment_modes box S0 (Finset.filter_subset _ _) (range (4 * ct.Xn)) ct.Mset
    hXne hM (cP ct w) (fun n _ => cP_nonneg ct w n)
    (fun n (x : ℕ) m => PhiM ct mf ρ n x m)
    (fun n hn x m => zeroModeP_e ct mf ρ hmf n (Finset.mem_filter.mp hn).2 x m) β
    (by convert hβ)
  have hsum0 : 0 ≤ ∑ n ∈ box \ S0, cP ct w n :=
    Finset.sum_nonneg fun n _ => cP_nonneg ct w n
  have hsum1 : ∑ n ∈ box \ S0, cP ct w n ≤ massP ct w := by
    refine le_trans ?_ (tmassP_le ct hb w hw hσ N)
    rw [← boxP_sum ct]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun n _ _ => cP_nonneg ct w n)
  have hsq : (∑ n ∈ box \ S0, cP ct w n) ^ 2 ≤ massP ct w ^ 2 :=
    pow_le_pow_left₀ hsum0 hsum1 2
  set V : ℕ → ℂ := fun x => (ct.Mset.card : ℂ)⁻¹ * ∑ m ∈ ct.Mset, ∑ n ∈ box,
      (cP ct w n : ℂ) * Spec.e (PhiM ct mf ρ n x m) -
      ((∑ n ∈ S0, cP ct w n : ℝ) : ℂ) with hV
  have hMpos : (0 : ℝ) < ct.Mset.card := by exact_mod_cast hM.card_pos
  have hpt : ∀ x : ℕ, ((ct.Mset.card : ℝ)⁻¹ * ∑ M ∈ ct.Mset, WP ct mf ρ w x M - ZP ct mf w) ^ 2
      ≤ 2 * ‖V x‖ ^ 2 + 8 * ε ^ 2 := by
    intro x
    set R := (ct.Mset.card : ℝ)⁻¹ * ∑ M ∈ ct.Mset, WP ct mf ρ w x M - ZP ct mf w with hR
    have hdiff : (R : ℂ) - V x = (ct.Mset.card : ℂ)⁻¹ * ∑ m ∈ ct.Mset,
        ((WP ct mf ρ w x m : ℂ) - ∑ n ∈ box, (cP ct w n : ℂ) * Spec.e (PhiM ct mf ρ n x m))
        - ((ZP ct mf w - ∑ n ∈ S0, cP ct w n : ℝ) : ℂ) := by
      rw [hR, hV, Finset.sum_sub_distrib]
      push_cast
      ring
    have h1 : ‖(ct.Mset.card : ℂ)⁻¹ * ∑ m ∈ ct.Mset,
        ((WP ct mf ρ w x m : ℂ) - ∑ n ∈ box, (cP ct w n : ℂ) * Spec.e (PhiM ct mf ρ n x m))‖
        ≤ ε := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have : ‖∑ m ∈ ct.Mset, ((WP ct mf ρ w x m : ℂ) - ∑ n ∈ box, (cP ct w n : ℂ) *
          Spec.e (PhiM ct mf ρ n x m))‖ ≤ ct.Mset.card * ε := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun m _ => WP_trunc ct mf ρ hb w hw hσ N x m).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      calc (ct.Mset.card : ℝ)⁻¹ * ‖_‖ ≤ (ct.Mset.card : ℝ)⁻¹ * (ct.Mset.card * ε) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = ε := by field_simp
    have h2 : ‖((ZP ct mf w - ∑ n ∈ S0, cP ct w n : ℝ) : ℂ)‖ ≤ ε := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact ZP_trunc ct mf hb w hw hσ N
    have h3 : |R| ≤ ‖V x‖ + 2 * ε := by
      have : ‖(R : ℂ)‖ ≤ ‖V x‖ + ‖(R : ℂ) - V x‖ := by
        have := norm_add_le (V x) ((R : ℂ) - V x)
        rwa [add_sub_cancel] at this
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      rw [hdiff] at this
      linarith [norm_sub_le ((ct.Mset.card : ℂ)⁻¹ * ∑ m ∈ ct.Mset,
        ((WP ct mf ρ w x m : ℂ) - ∑ n ∈ box, (cP ct w n : ℂ) * Spec.e (PhiM ct mf ρ n x m)))
        (((ZP ct mf w - ∑ n ∈ S0, cP ct w n : ℝ) : ℂ))]
    have hV0 := norm_nonneg (V x)
    calc R ^ 2 = |R| ^ 2 := (sq_abs R).symm
      _ ≤ (‖V x‖ + 2 * ε) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ ≤ 2 * ‖V x‖ ^ 2 + 8 * ε ^ 2 := by nlinarith [sq_nonneg (‖V x‖ - 2 * ε)]
  have hXpos : (0 : ℝ) < ((4 * ct.Xn : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * ct.Xn)
  have hcard : ((range (4 * ct.Xn)).card : ℝ) = ((4 * ct.Xn : ℕ) : ℝ) := by rw [Finset.card_range]
  rw [hcard] at SM
  have SM2 : ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), ‖V x‖ ^ 2
      ≤ massP ct w ^ 2 * β := by
    refine le_trans (le_of_eq ?_) (SM.trans ?_)
    · rfl
    · convert mul_le_mul_of_nonneg_right hsq hβ0 using 3
      congr 1
      ext n
      simp only [Finset.mem_sdiff]
  calc ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn),
        ((ct.Mset.card : ℝ)⁻¹ * ∑ M ∈ ct.Mset, WP ct mf ρ w x M - ZP ct mf w) ^ 2
      ≤ ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), (2 * ‖V x‖ ^ 2 + 8 * ε ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
    _ = 2 * (((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), ‖V x‖ ^ 2) + 8 * ε ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        field_simp
    _ ≤ 2 * massP ct w ^ 2 * β + 8 * ε ^ 2 := by
        linarith [SM2]


/-! ## The variance estimate (INT eq. (4), main part) -/

/-! ## Polynomial form of a pair phase on the box `(x, M, M')` -/

theorem massP_le (hb : 2 ≤ ct.b) (w : ℝ) (hw : 1 ≤ w) :
    massP ct w ≤ ct.Xr ^ (∑ τ ∈ (activeP ct), 10 * ((τ.1 : ℝ) + τ.2.2.1) * ct.Δ) := by
  have hX0 : 0 < ct.Xr := lt_of_lt_of_le one_pos (ct.claim_eq4_Xr_ge_one hb)
  rw [Real.rpow_sum_of_pos hX0, ← Finset.prod_coe_sort (activeP ct)]
  unfold massP
  apply Finset.prod_le_prod₀
  · intro τ _
    exact (inv_pos.mpr (mul_pos (by linarith) (sigP_pos ct hb τ.1))).le
  · intro τ _
    have hs := sigP_pos ct hb τ.1
    calc (w * sigP ct τ.1)⁻¹ ≤ (sigP ct τ.1)⁻¹ :=
          inv_anti₀ hs (le_mul_of_one_le_left hs.le hw)
      _ = _ := by
          unfold sigP
          rw [Real.rpow_neg hX0.le, inv_inv]

/-- SUB-LEMMA (tail of the truncation, `O(σ^{-2}/N)` per tent): the lost mass is at most
`|active| · mass³ / (N + 1)`. -/
theorem epsP_le (hb : 2 ≤ ct.b) (w : ℝ) (hw : 1 ≤ w)
    (hσ : ∀ τ : (activeP ct), w * sigP ct τ.1 ≤ 1 / 2) (N : ℕ) :
    massP ct w - tmassP ct w N
      ≤ (activeP ct).card * massP ct w ^ 3 / ((N : ℝ) + 1) := by
  have hpos : ∀ τ : (activeP ct), 0 < w * sigP ct τ.1 :=
    fun τ => mul_pos (by linarith) (sigP_pos ct hb τ.1)
  have hm1 : ∀ τ : (activeP ct), 1 ≤ (w * sigP ct τ.1)⁻¹ := fun τ => by
    rw [le_inv_comm₀ one_pos (hpos τ), inv_one]; linarith [hσ τ]
  set mass := massP ct w with hmass
  have hmτ : ∀ τ : (activeP ct), (w * sigP ct τ.1)⁻¹ ≤ mass := fun τ => by
    rw [hmass, massP, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ)]
    exact le_mul_of_one_le_right (by linarith [hm1 τ])
      (Finset.one_le_prod₀ fun i _ => hm1 i)
  have hmass1 : 1 ≤ mass := Finset.one_le_prod₀ fun i _ => hm1 i
  have hs0 : ∀ τ : (activeP ct), 0 ≤ ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * sigP ct τ.1) z :=
    fun τ => Finset.sum_nonneg fun z _ => ptentCoeff_nonneg _ _
  have hsm : ∀ τ : (activeP ct),
      ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * sigP ct τ.1) z ≤ (w * sigP ct τ.1)⁻¹ := fun τ => by
    rw [← claim_eq4_coeff_tsum _ (hpos τ) (hσ τ)]
    exact (ptentCoeff_summable _ (hpos τ)).sum_le_tsum _ (fun z _ => ptentCoeff_nonneg _ _)
  have hP := claim_eq4_prod_sub Finset.univ (fun τ : (activeP ct) => (w * sigP ct τ.1)⁻¹)
    (fun τ => ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * sigP ct τ.1) z)
    (fun τ _ => hm1 τ) (fun τ _ => hs0 τ) (fun τ _ => hsm τ)
  have htail : ∀ τ : (activeP ct), (w * sigP ct τ.1)⁻¹ -
      ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * sigP ct τ.1) z ≤ mass ^ 2 / ((N : ℝ) + 1) := by
    intro τ
    refine (claim_eq4_tail_mass _ (hpos τ) (hσ τ) N).trans ?_
    have hpi : 4 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hp := hpos τ
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hinv : (w * sigP ct τ.1)⁻¹ ^ 2 ≤ mass ^ 2 :=
      pow_le_pow_left₀ (by linarith [hm1 τ]) (hmτ τ) 2
    calc 4 / (Real.pi ^ 2 * (w * sigP ct τ.1) ^ 2 * ((N : ℝ) + 1))
        ≤ 4 / (4 * (w * sigP ct τ.1) ^ 2 * ((N : ℝ) + 1)) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          gcongr
      _ = (w * sigP ct τ.1)⁻¹ ^ 2 / ((N : ℝ) + 1) := by field_simp
      _ ≤ mass ^ 2 / ((N : ℝ) + 1) := div_le_div_of_nonneg_right hinv hN.le
  have hsumT : ∑ τ : (activeP ct), ((w * sigP ct τ.1)⁻¹ -
      ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * sigP ct τ.1) z)
      ≤ (activeP ct).card * (mass ^ 2 / ((N : ℝ) + 1)) := by
    refine (Finset.sum_le_sum fun τ _ => htail τ).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hP' : mass - tmassP ct w N ≤ (∑ τ : (activeP ct), ((w * sigP ct τ.1)⁻¹ -
      ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * sigP ct τ.1) z)) * mass := hP
  refine hP'.trans ?_
  have : 0 ≤ mass := by linarith
  calc (∑ τ : (activeP ct), ((w * sigP ct τ.1)⁻¹ -
        ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * sigP ct τ.1) z)) * mass
      ≤ (activeP ct).card * (mass ^ 2 / ((N : ℝ) + 1)) * mass :=
        mul_le_mul_of_nonneg_right hsumT this
    _ = (activeP ct).card * mass ^ 3 / ((N : ℝ) + 1) := by ring


end MC

end

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MC.mem_slotsP
#print axioms H4P.HL.UR.DC.IntMC.MC.mem_activeP
#print axioms H4P.HL.UR.DC.IntMC.MC.cP_nonneg
#print axioms H4P.HL.UR.DC.IntMC.MC.boxP_sum
#print axioms H4P.HL.UR.DC.IntMC.MC.sumP_le_mass
#print axioms H4P.HL.UR.DC.IntMC.MC.tmassP_le
#print axioms H4P.HL.UR.DC.IntMC.MC.WP_trunc
#print axioms H4P.HL.UR.DC.IntMC.MC.ZP_trunc
#print axioms H4P.HL.UR.DC.IntMC.MC.PhiM_group
#print axioms H4P.HL.UR.DC.IntMC.MC.zeroModeP_e
#print axioms H4P.HL.UR.DC.IntMC.MC.coreP
#print axioms H4P.HL.UR.DC.IntMC.MC.massP_le
#print axioms H4P.HL.UR.DC.IntMC.MC.epsP_le
