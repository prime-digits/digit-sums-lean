import Mathlib
import DigitSums.H4.IntQuadSkeleton

/-!
# Q8010b: INT eq. (4) at `d = 2` (`claimQ_eq4`)

Adaptation of `IntC_claim_eq4.lean` to the degree-2 objects `C2.active`, `C2.Mset`, `C2.W`,
`C2.Z`, `C2.zeroMode` (`μ = .05`).  Degree-independent INT lemmas (`H4.Int.claim_eq4_*` that do not
mention `mu`/`active`/`Mset`) are reused by name; the rest is copied with `mu d` → `muQ`.
-/

open Finset Polynomial
open scoped Classical Pointwise

namespace H4.IntQ

open H4.Int

noncomputable section

variable (ct : Ctx)

theorem eq4_Zsummable (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w) :
    Summable (fun n : (C2.active ct) → ℤ => if (C2.zeroMode ct) n then
      ∏ τ : (C2.active ct), ptentCoeff (w * ct.sig τ.1) (n τ) else 0) := by
  have hP := claim_eq4_summable_pi (fun τ : (C2.active ct) => fun z => ptentCoeff (w * ct.sig τ.1) z)
    (fun τ z => ptentCoeff_nonneg _ z)
    (fun τ => ptentCoeff_summable _ (mul_pos hw (ct.claim_eq4_sig_pos hb τ.1)))
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hP
  · split_ifs
    · exact Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _

theorem eq4_Z_one_le (hb : 2 ≤ ct.b) : 1 ≤ C2.Z ct 1 := by
  unfold C2.Z
  have hs := eq4_Zsummable ct hb 1 one_pos
  have h0 : (C2.zeroMode ct) (fun _ => 0) := by
    intro r j
    simp
  have := hs.le_tsum (fun _ : (C2.active ct) => (0 : ℤ)) (fun n _ => by
    split_ifs
    · exact Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _
    · exact le_rfl)
  refine le_trans (le_of_eq ?_) this
  rw [if_pos h0]
  simp [ptentCoeff]

theorem eq4_Z_four_le (hb : 2 ≤ ct.b) : C2.Z ct 4 ≤ C2.Z ct 1 := by
  unfold C2.Z
  refine Summable.tsum_le_tsum (fun n => ?_) (eq4_Zsummable ct hb 4 (by norm_num))
    (eq4_Zsummable ct hb 1 one_pos)
  split_ifs
  · apply Finset.prod_le_prod₀
    · intro τ _; exact ptentCoeff_nonneg _ _
    · intro τ _
      rw [one_mul]
      exact claim_eq4_ptentCoeff_four _ _
  · exact le_rfl



/-- the phase of a mode `n`. -/
def eq4_Phi (n : (C2.active ct) → ℤ) (x : ℤ) (M : ℕ) : ℝ :=
  ∑ τ : (C2.active ct), (n τ : ℝ) * ct.phi τ.1 x M

/-- its coefficient. -/
def eq4_c (w : ℝ) (n : (C2.active ct) → ℤ) : ℝ :=
  ∏ τ : (C2.active ct), ptentCoeff (w * ct.sig τ.1) (n τ)

/-- the box of modes `|n_τ| ≤ N`. -/
def eq4_box (N : ℕ) : Finset ((C2.active ct) → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(N : ℤ)) N

/-- the absolute Fourier mass `∏ σ⁻¹`. -/
def eq4_mass (w : ℝ) : ℝ := ∏ τ : (C2.active ct), (w * ct.sig τ.1)⁻¹

/-- the truncated mass. -/
def eq4_tmass (w : ℝ) (N : ℕ) : ℝ :=
  ∏ τ : (C2.active ct), ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * ct.sig τ.1) z

theorem eq4_c_nonneg (w : ℝ) (n : (C2.active ct) → ℤ) : 0 ≤ eq4_c ct w n :=
  Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _

theorem eq4_box_sum (w : ℝ) (N : ℕ) :
    ∑ n ∈ eq4_box ct N, eq4_c ct w n = eq4_tmass ct w N := by
  unfold eq4_box eq4_c eq4_tmass
  exact (Finset.prod_univ_sum _ _).symm

theorem eq4_sum_le_mass (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w)
    (hσ : ∀ τ : (C2.active ct), w * ct.sig τ.1 ≤ 1 / 2) (u : Finset ((C2.active ct) → ℤ)) :
    ∑ n ∈ u, eq4_c ct w n ≤ eq4_mass ct w := by
  have := claim_eq4_sum_le_prod (fun τ : (C2.active ct) => fun z => ptentCoeff (w * ct.sig τ.1) z)
    (fun τ z => ptentCoeff_nonneg _ z)
    (fun τ => ptentCoeff_summable _ (mul_pos hw (ct.claim_eq4_sig_pos hb τ.1))) u
  unfold eq4_c eq4_mass
  refine this.trans (le_of_eq (Finset.prod_congr rfl fun τ _ => ?_))
  exact claim_eq4_coeff_tsum _ (mul_pos hw (ct.claim_eq4_sig_pos hb τ.1)) (hσ τ)

theorem eq4_tmass_le (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w)
    (hσ : ∀ τ : (C2.active ct), w * ct.sig τ.1 ≤ 1 / 2) (N : ℕ) :
    eq4_tmass ct w N ≤ eq4_mass ct w := by
  rw [← eq4_box_sum ct]; exact eq4_sum_le_mass ct hb w hw hσ _

theorem eq4_W_trunc (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w)
    (hσ : ∀ τ : (C2.active ct), w * ct.sig τ.1 ≤ 1 / 2) (N : ℕ) (x : ℤ) (M : ℕ) :
    ‖(C2.W ct w x M : ℂ) - ∑ n ∈ eq4_box ct N,
        (eq4_c ct w n : ℂ) * Spec.e (eq4_Phi ct n x M)‖
      ≤ eq4_mass ct w - eq4_tmass ct w N := by
  have hexp : ∑ n ∈ eq4_box ct N, (eq4_c ct w n : ℂ) * Spec.e (eq4_Phi ct n x M)
      = ∏ τ : (C2.active ct), ∑ z ∈ Icc (-(N : ℤ)) N,
          (ptentCoeff (w * ct.sig τ.1) z : ℂ) * Spec.e (z * ct.phi τ.1 x M) := by
    rw [Finset.prod_univ_sum]
    unfold eq4_box
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold eq4_c eq4_Phi
    rw [CA.e_sum, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [hexp]
  have hW : (C2.W ct w x M : ℂ) = ∏ τ : (C2.active ct), (ptent (w * ct.sig τ.1) (ct.phi τ.1 x M) : ℂ) := by
    unfold C2.W
    rw [Complex.ofReal_prod]
    exact (Finset.prod_coe_sort (C2.active ct)
      (fun τ => (ptent (w * ct.sig τ) (ct.phi τ x M) : ℂ))).symm
  rw [hW]
  unfold eq4_mass eq4_tmass
  apply claim_eq4_prod_diff
  · intro τ _
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
    rw [norm_mul, CA.norm_e, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (ptentCoeff_nonneg _ _)]
  · intro τ _
    exact claim_eq4_tail _ (mul_pos hw (ct.claim_eq4_sig_pos hb τ.1)) (hσ τ) N _

theorem eq4_Z_trunc (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w)
    (hσ : ∀ τ : (C2.active ct), w * ct.sig τ.1 ≤ 1 / 2) (N : ℕ) :
    |C2.Z ct w - ∑ n ∈ (eq4_box ct N).filter (C2.zeroMode ct), eq4_c ct w n|
      ≤ eq4_mass ct w - eq4_tmass ct w N := by
  set g : ((C2.active ct) → ℤ) → ℝ := fun n => if (C2.zeroMode ct) n then
      ∏ τ : (C2.active ct), ptentCoeff (w * ct.sig τ.1) (n τ) else 0 with hg
  have hgs : Summable g := eq4_Zsummable ct hb w hw
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [hg]; split_ifs
    · exact Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _
    · exact le_rfl
  have hgc : ∀ n, g n ≤ eq4_c ct w n := fun n => by
    simp only [hg]; split_ifs
    · exact le_rfl
    · exact eq4_c_nonneg ct w n
  have hZ : C2.Z ct w = ∑ n ∈ eq4_box ct N, g n +
      ∑' n : ↥((eq4_box ct N : Set ((C2.active ct) → ℤ))ᶜ), g n := by
    unfold C2.Z
    exact (hgs.sum_add_tsum_compl).symm
  have hfil : ∑ n ∈ (eq4_box ct N).filter (C2.zeroMode ct), eq4_c ct w n
      = ∑ n ∈ eq4_box ct N, g n := by
    rw [Finset.sum_filter]; rfl
  rw [hZ, hfil, add_sub_cancel_left]
  have hT0 : 0 ≤ ∑' n : ↥((eq4_box ct N : Set ((C2.active ct) → ℤ))ᶜ), g n :=
    tsum_nonneg fun n => hg0 n
  rw [abs_of_nonneg hT0]
  refine Real.tsum_le_of_sum_le
    (f := fun n : ↥((eq4_box ct N : Set ((C2.active ct) → ℤ))ᶜ) => g n) (fun n => hg0 n) ?_
  intro u
  have hdisj : Disjoint (u.map (Function.Embedding.subtype _)) (eq4_box ct N) := by
    rw [Finset.disjoint_left]
    intro n hn hbox
    obtain ⟨n', _, rfl⟩ := Finset.mem_map.mp hn
    exact n'.2 hbox
  have h1 : ∑ n ∈ u, g n ≤ ∑ n ∈ u.map (Function.Embedding.subtype _), eq4_c ct w n := by
    rw [Finset.sum_map]
    exact Finset.sum_le_sum fun n _ => hgc n
  have h2 := eq4_sum_le_mass ct hb w hw hσ
    (u.map (Function.Embedding.subtype _) ∪ eq4_box ct N)
  rw [Finset.sum_union hdisj, eq4_box_sum ct] at h2
  linarith



theorem eq4_mem_active {τ : ℕ × ℕ × ℤ} (h : τ ∈ (C2.active ct)) :
    2 ≤ τ.1 ∧ τ.1 + τ.2.1 ≤ ct.d :=
  ct.claim_eq4_mem_slots (Finset.mem_filter.mp h).1

/-- grouped coefficient `g_{rj}(n) = Σ_D n_{rjD} b^{-D}`. -/
def eq4_g (n : (C2.active ct) → ℤ) (r j : ℕ) : ℝ :=
  ∑ τ : (C2.active ct), if τ.1.1 = r ∧ τ.1.2.1 = j then (n τ : ℝ) * (ct.b : ℝ) ^ (-τ.1.2.2) else 0

theorem eq4_Phi_group (n : (C2.active ct) → ℤ) (x : ℤ) (M : ℕ) :
    eq4_Phi ct n x M = ∑ rj ∈ range (ct.d + 1) ×ˢ range (ct.d + 1),
      (M : ℝ) ^ rj.1 * (((hasseDeriv (rj.1 + rj.2) ct.P).eval x : ℤ) : ℝ) *
        eq4_g ct n rj.1 rj.2 := by
  unfold eq4_Phi eq4_g
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hmem : (τ.1.1, τ.1.2.1) ∈ range (ct.d + 1) ×ˢ range (ct.d + 1) := by
    have := eq4_mem_active ct τ.2
    simp only [Finset.mem_product, Finset.mem_range]; omega
  have : ∀ rj : ℕ × ℕ, ((M : ℝ) ^ rj.1 * (((hasseDeriv (rj.1 + rj.2) ct.P).eval x : ℤ) : ℝ) *
      if τ.1.1 = rj.1 ∧ τ.1.2.1 = rj.2 then (n τ : ℝ) * (ct.b : ℝ) ^ (-τ.1.2.2) else 0)
      = if (τ.1.1, τ.1.2.1) = rj then (n τ : ℝ) * ct.phi τ.1 x M else 0 := by
    intro rj
    by_cases hc : (τ.1.1, τ.1.2.1) = rj
    · subst hc
      simp only [and_self, if_true]
      unfold Ctx.phi
      rw [zpow_neg, div_eq_mul_inv]
      ring
    · have hc' : ¬ (τ.1.1 = rj.1 ∧ τ.1.2.1 = rj.2) := by
        intro h; apply hc; exact Prod.ext h.1 h.2
      rw [if_neg hc', if_neg hc, mul_zero]
  simp_rw [this]
  rw [Finset.sum_ite_eq]
  rw [if_pos hmem]

theorem eq4_zeroMode_e (n : (C2.active ct) → ℤ) (hn : (C2.zeroMode ct) n) (x : ℤ) (M : ℕ) :
    Spec.e (eq4_Phi ct n x M) = 1 := by
  rw [eq4_Phi_group ct]
  have : ∀ rj ∈ range (ct.d + 1) ×ˢ range (ct.d + 1),
      (M : ℝ) ^ rj.1 * (((hasseDeriv (rj.1 + rj.2) ct.P).eval x : ℤ) : ℝ) *
        eq4_g ct n rj.1 rj.2 = 0 := by
    intro rj _
    have h := hn rj.1 rj.2
    unfold eq4_g
    rw [h, mul_zero]
  rw [Finset.sum_eq_zero this, CA.e_zero]

set_option maxHeartbeats 1000000 in
theorem eq4_core (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w)
    (hσ : ∀ τ : (C2.active ct), w * ct.sig τ.1 ≤ 1 / 2) (N : ℕ) (β : ℝ) (hβ0 : 0 ≤ β)
    (hM : (C2.Mset ct).Nonempty) (hX : 0 < ct.Xn)
    (hβ : ∀ n ∈ eq4_box ct N \ (eq4_box ct N).filter (C2.zeroMode ct),
      ∀ n' ∈ eq4_box ct N \ (eq4_box ct N).filter (C2.zeroMode ct),
      ‖((range (4 * ct.Xn)).card : ℂ)⁻¹ * (((C2.Mset ct).card : ℂ) ^ 2)⁻¹ *
        ∑ x ∈ range (4 * ct.Xn), ∑ m ∈ (C2.Mset ct), ∑ m' ∈ (C2.Mset ct),
          Spec.e (eq4_Phi ct n x m - eq4_Phi ct n' x m')‖ ≤ β) :
    ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn),
        (((C2.Mset ct).card : ℝ)⁻¹ * ∑ M ∈ (C2.Mset ct), C2.W ct w x M - C2.Z ct w) ^ 2
      ≤ 2 * eq4_mass ct w ^ 2 * β +
        8 * (eq4_mass ct w - eq4_tmass ct w N) ^ 2 := by
  set box := eq4_box ct N
  set S0 := box.filter (C2.zeroMode ct)
  set ε := eq4_mass ct w - eq4_tmass ct w N with hε
  have hε0 : 0 ≤ ε := by rw [hε]; linarith [eq4_tmass_le ct hb w hw hσ N]
  have hXne : (range (4 * ct.Xn)).Nonempty := by
    rw [Finset.nonempty_range_iff]; omega
  have SM := second_moment_modes box S0 (Finset.filter_subset _ _) (range (4 * ct.Xn)) (C2.Mset ct)
    hXne hM (eq4_c ct w) (fun n _ => eq4_c_nonneg ct w n)
    (fun n (x : ℕ) m => eq4_Phi ct n x m)
    (fun n hn x m => eq4_zeroMode_e ct n (Finset.mem_filter.mp hn).2 x m) β
    (by convert hβ)
  have hsum0 : 0 ≤ ∑ n ∈ box \ S0, eq4_c ct w n :=
    Finset.sum_nonneg fun n _ => eq4_c_nonneg ct w n
  have hsum1 : ∑ n ∈ box \ S0, eq4_c ct w n ≤ eq4_mass ct w := by
    refine le_trans ?_ (eq4_tmass_le ct hb w hw hσ N)
    rw [← eq4_box_sum ct]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun n _ _ => eq4_c_nonneg ct w n)
  have hsq : (∑ n ∈ box \ S0, eq4_c ct w n) ^ 2 ≤ eq4_mass ct w ^ 2 :=
    pow_le_pow_left₀ hsum0 hsum1 2
  set V : ℕ → ℂ := fun x => ((C2.Mset ct).card : ℂ)⁻¹ * ∑ m ∈ (C2.Mset ct), ∑ n ∈ box,
      (eq4_c ct w n : ℂ) * Spec.e (eq4_Phi ct n x m) -
      ((∑ n ∈ S0, eq4_c ct w n : ℝ) : ℂ) with hV
  have hMpos : (0 : ℝ) < (C2.Mset ct).card := by exact_mod_cast hM.card_pos
  have hpt : ∀ x : ℕ, (((C2.Mset ct).card : ℝ)⁻¹ * ∑ M ∈ (C2.Mset ct), C2.W ct w x M - C2.Z ct w) ^ 2
      ≤ 2 * ‖V x‖ ^ 2 + 8 * ε ^ 2 := by
    intro x
    set R := ((C2.Mset ct).card : ℝ)⁻¹ * ∑ M ∈ (C2.Mset ct), C2.W ct w x M - C2.Z ct w with hR
    have hdiff : (R : ℂ) - V x = ((C2.Mset ct).card : ℂ)⁻¹ * ∑ m ∈ (C2.Mset ct),
        ((C2.W ct w x m : ℂ) - ∑ n ∈ box, (eq4_c ct w n : ℂ) * Spec.e (eq4_Phi ct n x m))
        - ((C2.Z ct w - ∑ n ∈ S0, eq4_c ct w n : ℝ) : ℂ) := by
      rw [hR, hV, Finset.sum_sub_distrib]
      push_cast
      ring
    have h1 : ‖((C2.Mset ct).card : ℂ)⁻¹ * ∑ m ∈ (C2.Mset ct),
        ((C2.W ct w x m : ℂ) - ∑ n ∈ box, (eq4_c ct w n : ℂ) * Spec.e (eq4_Phi ct n x m))‖
        ≤ ε := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have : ‖∑ m ∈ (C2.Mset ct), ((C2.W ct w x m : ℂ) - ∑ n ∈ box, (eq4_c ct w n : ℂ) *
          Spec.e (eq4_Phi ct n x m))‖ ≤ (C2.Mset ct).card * ε := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun m _ => eq4_W_trunc ct hb w hw hσ N x m).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      calc ((C2.Mset ct).card : ℝ)⁻¹ * ‖_‖ ≤ ((C2.Mset ct).card : ℝ)⁻¹ * ((C2.Mset ct).card * ε) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = ε := by field_simp
    have h2 : ‖((C2.Z ct w - ∑ n ∈ S0, eq4_c ct w n : ℝ) : ℂ)‖ ≤ ε := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact eq4_Z_trunc ct hb w hw hσ N
    have h3 : |R| ≤ ‖V x‖ + 2 * ε := by
      have : ‖(R : ℂ)‖ ≤ ‖V x‖ + ‖(R : ℂ) - V x‖ := by
        have := norm_add_le (V x) ((R : ℂ) - V x)
        rwa [add_sub_cancel] at this
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      rw [hdiff] at this
      linarith [norm_sub_le (((C2.Mset ct).card : ℂ)⁻¹ * ∑ m ∈ (C2.Mset ct),
        ((C2.W ct w x m : ℂ) - ∑ n ∈ box, (eq4_c ct w n : ℂ) * Spec.e (eq4_Phi ct n x m)))
        (((C2.Z ct w - ∑ n ∈ S0, eq4_c ct w n : ℝ) : ℂ))]
    have hV0 := norm_nonneg (V x)
    calc R ^ 2 = |R| ^ 2 := (sq_abs R).symm
      _ ≤ (‖V x‖ + 2 * ε) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ ≤ 2 * ‖V x‖ ^ 2 + 8 * ε ^ 2 := by nlinarith [sq_nonneg (‖V x‖ - 2 * ε)]
  have hXpos : (0 : ℝ) < ((4 * ct.Xn : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * ct.Xn)
  have hcard : ((range (4 * ct.Xn)).card : ℝ) = ((4 * ct.Xn : ℕ) : ℝ) := by rw [Finset.card_range]
  rw [hcard] at SM
  have SM2 : ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), ‖V x‖ ^ 2
      ≤ eq4_mass ct w ^ 2 * β := by
    refine le_trans (le_of_eq ?_) (SM.trans ?_)
    · rfl
    · convert mul_le_mul_of_nonneg_right hsq hβ0 using 3
      congr 1
      ext n
      simp only [Finset.mem_sdiff]
  calc ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn),
        (((C2.Mset ct).card : ℝ)⁻¹ * ∑ M ∈ (C2.Mset ct), C2.W ct w x M - C2.Z ct w) ^ 2
      ≤ ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), (2 * ‖V x‖ ^ 2 + 8 * ε ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
    _ = 2 * (((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), ‖V x‖ ^ 2) + 8 * ε ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        field_simp
    _ ≤ 2 * eq4_mass ct w ^ 2 * β + 8 * ε ^ 2 := by
        linarith [SM2]



/-- the coefficient of `M^r x^i` in the phase of `n`. -/
def eq4_A (n : (C2.active ct) → ℤ) (r i : ℕ) : ℝ :=
  ∑ j ∈ range (ct.d + 1), eq4_g ct n r j * ((((hasseDeriv (r + j) ct.P).coeff i : ℤ)) : ℝ)

/-- the coefficient of `x^{u_0} M^{u_1} M'^{u_2}` in `Φ_n(x, M) - Φ_{n'}(x, M')`. -/
def eq4_cc (n n' : (C2.active ct) → ℤ) (u : Fin 3 → ℕ) : ℝ :=
  (if u 2 = 0 then eq4_A ct n (u 1) (u 0) else 0) -
    (if u 1 = 0 then eq4_A ct n' (u 2) (u 0) else 0)

theorem eq4_Phi_poly (n : (C2.active ct) → ℤ) (x : ℤ) (M : ℕ) :
    eq4_Phi ct n x M = ∑ r ∈ range (ct.d + 1), ∑ i ∈ range (ct.d + 1),
      eq4_A ct n r i * (x : ℝ) ^ i * (M : ℝ) ^ r := by
  rw [eq4_Phi_group ct, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold eq4_A
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdeg : ((hasseDeriv (r + j) ct.P).map (Int.castRingHom ℝ)).natDegree < ct.d + 1 := by
    refine lt_of_le_of_lt (natDegree_map_le) ?_
    have := natDegree_hasseDeriv_le ct.P (r + j)
    unfold Ctx.d; omega
  have hdeg' : (hasseDeriv (r + j) ct.P).natDegree < ct.d + 1 := by
    have := natDegree_hasseDeriv_le ct.P (r + j)
    unfold Ctx.d; omega
  have hev : ((((hasseDeriv (r + j) ct.P).eval x : ℤ)) : ℝ)
      = ∑ i ∈ range (ct.d + 1), ((((hasseDeriv (r + j) ct.P).coeff i : ℤ)) : ℝ) * (x : ℝ) ^ i := by
    rw [eval_eq_sum_range' hdeg' x]
    push_cast
    rfl
  rw [hev, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

set_option maxHeartbeats 1000000 in
theorem eq4_pair_poly (n n' : (C2.active ct) → ℤ) (x : ℤ) (M M' : ℕ) :
    eq4_Phi ct n x M - eq4_Phi ct n' x M' =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin 3 => range (ct.d + 1)),
        eq4_cc ct n n' u * ∏ i, (((![x, (M : ℤ), (M' : ℤ)] i : ℤ)) : ℝ) ^ (u i) := by
  rw [claim_eq4_sum_pi3]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, eq4_cc, Int.cast_natCast]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [eq4_Phi_poly ct n, eq4_Phi_poly ct n']
  have h0 : (0 : ℕ) ∈ range (ct.d + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  set R := range (ct.d + 1)
  have hA : ∀ i r : ℕ, ∑ u2 ∈ R, (if u2 = 0 then eq4_A ct n r i else 0) *
      ((x : ℝ) ^ i * (M : ℝ) ^ r * (M' : ℝ) ^ u2) = eq4_A ct n r i * (x : ℝ) ^ i * (M : ℝ) ^ r := by
    intro i r
    rw [Finset.sum_eq_single 0]
    · simp only [if_true, pow_zero, mul_one]; ring
    · intro c _ hc; simp [hc]
    · intro h; exact absurd h0 h
  have hB : ∀ i : ℕ, ∑ u1 ∈ R, ∑ u2 ∈ R, (if u1 = 0 then eq4_A ct n' u2 i else 0) *
      ((x : ℝ) ^ i * (M : ℝ) ^ u1 * (M' : ℝ) ^ u2) = ∑ r ∈ R, eq4_A ct n' r i * (x : ℝ) ^ i * (M' : ℝ) ^ r := by
    intro i
    rw [Finset.sum_eq_single 0]
    · refine Finset.sum_congr rfl fun r _ => ?_
      simp only [if_true, pow_zero, mul_one]; ring
    · intro c _ hc
      exact Finset.sum_eq_zero fun r _ => by simp [hc]
    · intro h; exact absurd h0 h
  have e1 : ∑ x_1 ∈ R, ∑ x_2 ∈ R, ∑ x_3 ∈ R, (if x_3 = 0 then eq4_A ct n x_2 x_1 else 0) *
      ((x : ℝ) ^ x_1 * (M : ℝ) ^ x_2 * (M' : ℝ) ^ x_3)
      = ∑ r ∈ R, ∑ i ∈ R, eq4_A ct n r i * (x : ℝ) ^ i * (M : ℝ) ^ r := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => hA i r
  have e2 : ∑ x_1 ∈ R, ∑ x_2 ∈ R, ∑ x_3 ∈ R, (if x_2 = 0 then eq4_A ct n' x_3 x_1 else 0) *
      ((x : ℝ) ^ x_1 * (M : ℝ) ^ x_2 * (M' : ℝ) ^ x_3)
      = ∑ r ∈ R, ∑ i ∈ R, eq4_A ct n' r i * (x : ℝ) ^ i * (M' : ℝ) ^ r := by
    rw [Finset.sum_comm (s := R) (t := R) (f := fun r i => eq4_A ct n' r i * (x : ℝ) ^ i * (M' : ℝ) ^ r)]
    exact Finset.sum_congr rfl fun i _ => hB i
  rw [e1, e2]



theorem eq4_A_top (n : (C2.active ct) → ℤ) (r j0 : ℕ) (hr : r + j0 ≤ ct.d)
    (hz : ∀ j < j0, eq4_g ct n r j = 0) :
    eq4_A ct n r (ct.d - r - j0) =
      eq4_g ct n r j0 * ((ct.d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ) := by
  unfold eq4_A
  rw [Finset.sum_eq_single j0]
  · rw [hasseDeriv_coeff]
    have : ct.d - r - j0 + (r + j0) = ct.d := by omega
    rw [this, Polynomial.leadingCoeff]
    unfold Ctx.d
    push_cast
    ring
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hz j h, zero_mul]
    · rw [hasseDeriv_coeff]
      have : ct.P.coeff (ct.d - r - j0 + (r + j)) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by unfold Ctx.d at *; omega)
      rw [this]; simp
  · intro h; exfalso; apply h; rw [Finset.mem_range]; omega

theorem eq4_g_lower (hb : 2 ≤ ct.b) (n : (C2.active ct) → ℤ) (r j : ℕ) (Dm : ℤ)
    (hD : ∀ τ : (C2.active ct), τ.1.1 = r → τ.1.2.1 = j → τ.1.2.2 ≤ Dm)
    (hne : eq4_g ct n r j ≠ 0) :
    (ct.b : ℝ) ^ (-Dm) ≤ |eq4_g ct n r j| := by
  have hb0 : (ct.b : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ ct.b := by exact_mod_cast hb
    linarith
  have hbpos : (0 : ℝ) < (ct.b : ℝ) ^ Dm := zpow_pos (by
    have : (2 : ℝ) ≤ ct.b := by exact_mod_cast hb
    linarith) _
  set N : ℤ := ∑ τ : (C2.active ct), if τ.1.1 = r ∧ τ.1.2.1 = j then
    n τ * (ct.b : ℤ) ^ (Dm - τ.1.2.2).toNat else 0 with hN
  have hcast : ((ct.b : ℝ) ^ Dm) * eq4_g ct n r j = (N : ℝ) := by
    rw [hN, eq4_g, Finset.mul_sum]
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

theorem eq4_g_upper (hb : 2 ≤ ct.b) (n : (C2.active ct) → ℤ) (r j : ℕ) (Dl Nb : ℝ)
    (hD : ∀ τ : (C2.active ct), τ.1.1 = r → τ.1.2.1 = j → Dl ≤ (τ.1.2.2 : ℝ))
    (hn : ∀ τ : (C2.active ct), |(n τ : ℝ)| ≤ Nb) :
    |eq4_g ct n r j| ≤ (C2.active ct).card * Nb * (ct.b : ℝ) ^ (-Dl) := by
  have hb1 : (1 : ℝ) ≤ ct.b := by
    have : (2 : ℝ) ≤ ct.b := by exact_mod_cast hb
    linarith
  unfold eq4_g
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hc : ∀ τ : (C2.active ct), |(if τ.1.1 = r ∧ τ.1.2.1 = j then
      (n τ : ℝ) * (ct.b : ℝ) ^ (-τ.1.2.2) else 0)| ≤ Nb * (ct.b : ℝ) ^ (-Dl) := by
    intro τ
    have hNb : 0 ≤ Nb := le_trans (abs_nonneg _) (hn τ)
    have hpos : 0 ≤ (ct.b : ℝ) ^ (-Dl) := Real.rpow_nonneg (by linarith) _
    split_ifs with h
    · have hb0 : (0 : ℝ) < ct.b := by linarith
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



theorem eq4_Mset_nonempty (hb : 2 ≤ ct.b) : (C2.Mset ct).Nonempty := by
  unfold C2.Mset
  rw [Finset.nonempty_Icc]
  have hmu : 0 ≤ muQ := by
    unfold muQ; norm_num
  have hy : 1 ≤ ct.Xr ^ muQ := Real.one_le_rpow (ct.claim_eq4_Xr_ge_one hb) hmu
  apply Nat.le_floor
  have := Nat.ceil_lt_add_one (show 0 ≤ ct.Xr ^ muQ by linarith)
  linarith

theorem eq4_pair_box (n n' : (C2.active ct) → ℤ) :
    ∑ x ∈ range (4 * ct.Xn), ∑ m ∈ (C2.Mset ct), ∑ m' ∈ (C2.Mset ct),
        Spec.e (eq4_Phi ct n x m - eq4_Phi ct n' x m') =
      ∑ w ∈ Fintype.piFinset (fun i : Fin 3 =>
          Ico (![0, (⌈ct.Xr ^ muQ⌉₊ : ℤ), (⌈ct.Xr ^ muQ⌉₊ : ℤ)] i)
            (![0, (⌈ct.Xr ^ muQ⌉₊ : ℤ), (⌈ct.Xr ^ muQ⌉₊ : ℤ)] i +
              ((![4 * ct.Xn, (C2.Mset ct).card, (C2.Mset ct).card] i : ℕ) : ℤ))),
        Spec.e (∑ u ∈ Fintype.piFinset (fun _ : Fin 3 => range (ct.d + 1)),
          eq4_cc ct n n' u * ∏ i, (((w i : ℤ)) : ℝ) ^ (u i)) := by
  set F : (Fin 3 → ℤ) → ℂ := fun w => Spec.e (∑ u ∈ Fintype.piFinset (fun _ : Fin 3 => range (ct.d + 1)),
          eq4_cc ct n n' u * ∏ i, (((w i : ℤ)) : ℝ) ^ (u i)) with hF
  rw [claim_eq4_sum_pi3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have h1 : ∀ (x : ℕ) (m m' : ℕ), Spec.e (eq4_Phi ct n x m - eq4_Phi ct n' x m')
      = F ![(x : ℤ), (m : ℤ), (m' : ℤ)] := by
    intro x m m'
    rw [hF, eq4_pair_poly ct]
  simp_rw [h1]
  rw [claim_eq4_range_sum (4 * ct.Xn) (fun z => ∑ m ∈ (C2.Mset ct), ∑ m' ∈ (C2.Mset ct), F ![z, (m : ℤ), (m' : ℤ)])]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold C2.Mset
  rw [claim_eq4_Icc_sum _ _ (fun y => ∑ m' ∈ Icc ⌈ct.Xr ^ muQ⌉₊ ⌊2 * ct.Xr ^ muQ⌋₊,
    F ![z, y, (m' : ℤ)])]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [claim_eq4_Icc_sum _ _ (fun y' => F ![z, y, y'])]


/-- separation of the active exponents from both ends: `κν ≤ D ≤ (s + rμ - κ)ν`. -/
def eq4_SepD (ct : Ctx) (κ : ℝ) : Prop :=
  ∀ τ ∈ (C2.active ct), κ * ct.ν ≤ (τ.2.2 : ℝ) ∧
    (τ.2.2 : ℝ) ≤ ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * muQ - κ) * ct.ν

/-- SUB-LEMMA (INT §2 last ¶ + §4 ¶1): the rounded exponents (2) inherit the two-sided
separation `c0` of their normalized values, up to `O(1/ν)`. -/
theorem eq4_sepD (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (pr : Prm)
    (hE : HaightOK P.natDegree pr.m pr.E) (ha1 : lam P.natDegree ≤ pr.a0)
    (ha2 : pr.a0 ≤ 2 * lam P.natDegree) (c0 : ℝ) (hc0 : 0 < c0) (l' : ℕ)
    (hs : SepOKQ P.natDegree pr.m pr.E pr.a0 c0 l') (hl : l' ≤ pr.k) (hk : 1 ≤ pr.k)
    (ν1 : ℕ) (bands : ℕ → Bands) (hbands : ∀ ν, ν1 ≤ ν → BandsOK P pr ν (bands ν)) :
    ∃ ν2 : ℕ, ∀ ν, ν2 ≤ ν → eq4_SepD (claim_eq4_ct b P pr bands ν) (c0 / 2) := by
  have hd3 : (2 : ℝ) ≤ P.natDegree := by rw [hd]; norm_num
  have hlam0 : 0 < lam P.natDegree := by unfold lam; positivity
  have ha0 : 0 ≤ pr.a0 := by linarith
  have hm : 1 ≤ pr.m := hE.1
  set N0 : ℕ := ⌈2 * ((P.natDegree : ℝ) + 1) / c0⌉₊ with hN0
  refine ⟨max (max ν1 1) N0, fun ν hν τ hτ => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνN : N0 ≤ ν := le_trans (le_max_right _ _) hν
  set ct := claim_eq4_ct b P pr bands ν with hct
  have hB : BandsOK ct.P ct.pr ct.ν ct.bd := hbands ν hν1
  have hτs : τ ∈ ct.slots := (Finset.mem_filter.mp hτ).1
  have hact := (Finset.mem_filter.mp hτ).2
  obtain ⟨hr2, hrj, l, hl0, hll, σ, hσ, hlo, hhi⟩ :=
    ct.claim_eq4_slot_near hB hνone ha0 hm (by show 1 ≤ P.natDegree; omega) hτs
  have hsep := hs pr.k hl τ.1 τ.2.1 hr2 hrj l hl0 hll σ hσ
  set v : ℝ := 2 * lam P.natDegree * l - τ.1 * pr.a0 - 0.9 * τ.2.1
    - lam P.natDegree * σ / (pr.m : ℝ) ^ pr.k with hv
  have hνR : (ν : ℝ) ≥ 2 * ((P.natDegree : ℝ) + 1) / c0 := by
    have h1 : ((N0 : ℕ) : ℝ) ≤ ν := by exact_mod_cast hνN
    exact le_trans (Nat.le_ceil _) h1
  have hνc : 2 * ((P.natDegree : ℝ) + 1) ≤ c0 * ν := by
    rw [ge_iff_le, div_le_iff₀ hc0] at hνR; linarith
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
  change (ν : ℝ) * v ≤ τ.2.2 at hlo
  change (τ.2.2 : ℝ) ≤ (ν : ℝ) * v + ((P.natDegree : ℝ) + 1) at hhi
  change 0 < τ.2.2 ∧ (τ.2.2 : ℝ) < ((P.natDegree : ℝ) - τ.1 - τ.2.1 + τ.1 * muQ) * ν at hact
  change c0 / 2 * ν ≤ (τ.2.2 : ℝ) ∧
    (τ.2.2 : ℝ) ≤ ((P.natDegree : ℝ) - τ.1 - τ.2.1 + τ.1 * muQ - c0 / 2) * ν
  set Q : ℝ := (P.natDegree : ℝ) - τ.1 - τ.2.1 + τ.1 * muQ with hQ
  have hD0 : (0 : ℝ) < τ.2.2 := by exact_mod_cast hact.1
  have hsep1 : c0 ≤ |v| := hsep.1
  have hsep2 : c0 ≤ |v - Q| := hsep.2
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

/-- SUB-LEMMA (INT §4, "`β ≪_d 10^{-k}`"): the total tent exponent `β = Σ 10(r+j)Δ` over the
active triples is `O(10^{-k})`, uniformly in `ν` (from `|rE_k| ≤ (m/10)^k`). -/
theorem eq4_count (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (m : ℕ)
    (E : Finset ℕ) (hE : HaightOK P.natDegree m E) (a0 : ℝ) (ha1 : lam P.natDegree ≤ a0)
    (ha2 : a0 ≤ 2 * lam P.natDegree) (CP : ℕ) :
    ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ k : ℕ, 1 ≤ k → ∀ η1 χ : ℝ, ∀ ν1 : ℕ, ∀ bands : ℕ → Bands,
      (∀ ν, ν1 ≤ ν → BandsOK P ⟨m, E, a0, k, CP, η1, χ⟩ ν (bands ν)) →
      ∃ ν2 : ℕ, ∀ ν, ν2 ≤ ν →
        ∑ τ ∈ (C2.active (claim_eq4_ct b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν)),
          10 * ((τ.1 : ℝ) + τ.2.1) * (claim_eq4_ct b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν).Δ
          ≤ Cρ * (1 / 10 : ℝ) ^ k := by
  set d := P.natDegree with hdd
  have hd3 : (2 : ℝ) ≤ d := by exact_mod_cast hd.symm.le
  have hlam0 : 0 < lam d := by unfold lam; positivity
  have ha0 : 0 ≤ a0 := by linarith
  have hm : 1 ≤ m := hE.1
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set M' := ((nfold E d).image (· % m)).card with hM'
  have hM'm : 10 * d * M' < m := hE.2.2.2.2
  set cL : ℕ := (Icc (0 : ℤ) (lmax d)).card with hcL
  set Cρ : ℝ := ((d : ℝ) + 1) ^ 2 * cL * ((d : ℝ) + 1) * ((d : ℝ) + 2) * (10 * d * (2 * lam d))
    with hCρ
  refine ⟨Cρ, by positivity, fun k hk η1 χ ν1 bands hbands => ⟨max ν1 1, fun ν hν => ?_⟩⟩
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  set ct := claim_eq4_ct b P pr bands ν with hct
  have hν1 : ν1 ≤ ν := le_trans (le_max_left _ _) hν
  have hνone : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hB : BandsOK ct.P ct.pr ct.ν ct.bd := hbands ν hν1
  set mk : ℝ := (m : ℝ) ^ k with hmk
  have hmk0 : 0 < mk := by positivity
  set U : Finset ℕ := (range (d + 1)).biUnion (fun r => nfold (digitSet m E k) r) with hU
  set T : Finset (((ℕ × ℕ) × (ℤ × ℕ)) × ℕ) :=
    ((range (d + 1) ×ˢ range (d + 1)) ×ˢ (Icc (0 : ℤ) (lmax d) ×ˢ U)) ×ˢ range (d + 2) with hT
  set f : (((ℕ × ℕ) × (ℤ × ℕ)) × ℕ) → ℕ × ℕ × ℤ := fun q =>
    (q.1.1.1, q.1.1.2, ⌈(ν : ℝ) * (2 * lam d * q.1.2.1 - q.1.1.1 * a0 - 0.9 * q.1.1.2
      - lam d * q.1.2.2 / mk)⌉ + (q.2 : ℤ)) with hf
  have hsub : ct.slots ⊆ T.image f := by
    intro τ hτ
    obtain ⟨hr2, hrj, l, hl0, hll, σ, hσ, hlo, hhi⟩ :=
      ct.claim_eq4_slot_near hB hνone ha0 hm (by show 1 ≤ P.natDegree; omega) hτ
    have hrj' : τ.1 + τ.2.1 ≤ d := hrj
    set x : ℝ := (ν : ℝ) * (2 * lam d * l - τ.1 * a0 - 0.9 * τ.2.1 - lam d * σ / mk) with hx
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
  have hcardA : ((C2.active ct).card : ℝ) ≤ T.card := by
    have : (C2.active ct).card ≤ T.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans
        ((Finset.card_le_card hsub).trans Finset.card_image_le)
    exact_mod_cast this
  have hΔ : ct.Δ = 2 * lam d / mk := rfl
  have hterm : ∀ τ ∈ (C2.active ct), 10 * ((τ.1 : ℝ) + τ.2.1) * ct.Δ ≤ 10 * d * (2 * lam d / mk) := by
    intro τ hτ
    have := (eq4_mem_active ct hτ).2
    have h : (τ.1 : ℝ) + τ.2.1 ≤ d := by exact_mod_cast this
    rw [hΔ]
    have : 0 ≤ 2 * lam d / mk := by positivity
    nlinarith
  calc ∑ τ ∈ (C2.active ct), 10 * ((τ.1 : ℝ) + τ.2.1) * ct.Δ
      ≤ ∑ τ ∈ (C2.active ct), 10 * (d : ℝ) * (2 * lam d / mk) := Finset.sum_le_sum hterm
    _ = ((C2.active ct).card : ℝ) * (10 * d * (2 * lam d / mk)) := by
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
theorem eq4_mode_ct (ct : Ctx) (hbc : 2 ≤ ct.b) (hdc : ct.d = 2) (hlead : 0 < ct.P.leadingCoeff)
    (κ : ℝ) (hκ : 0 < κ) (C0 K : ℝ) (hC0 : 0 < C0) (hK : 0 < K)
    (IB : ∀ (L : Fin 3 → ℕ) (a : Fin 3 → ℤ) (T : ℝ) (c : (Fin 3 → ℕ) → ℝ),
      2 ≤ T → (∀ i, C0 * T ^ K ≤ L i) → (∀ i, |(a i : ℝ)| ≤ 2 * L i) →
      (∏ i, (L i : ℝ)) / T ≤
        ‖∑ x ∈ Fintype.piFinset (fun i => Finset.Ico (a i) (a i + L i)),
            Spec.e (∑ v ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.range (ct.d + 1)),
              c v * ∏ i, ((x i : ℝ)) ^ (v i))‖ →
      ∀ v : Fin 3 → ℕ, (∀ i, v i ≤ ct.d) → v ≠ 0 →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C0 * T ^ K ∧
          dist1 (q * c v) ≤ C0 * T ^ K * ∏ i, ((L i : ℝ) ^ (v i))⁻¹)
    (A : ℕ) (hcardA : (C2.active ct).card ≤ A) (hsep : eq4_SepD ct κ)
    (ha : 2 ≤ ct.Xr ^ (min κ (muQ) / 4 / K))
    (hb' : 2 * C0 + 3 ≤ ct.Xr ^ (3 * muQ / 4))
    (hc' : 2 * C0 * A * (2 ^ ct.d * (ct.P.leadingCoeff : ℝ)) + 1 ≤ ct.Xr ^ (κ / 2))
    (hd' : C0 * 2 ^ ct.d + 1 ≤ ct.Xr ^ (3 * κ / 4))
    (n : (C2.active ct) → ℤ) (hn : n ∈ eq4_box ct ⌊ct.Xr ^ (κ / 4)⌋₊) (hnz : ¬ (C2.zeroMode ct) n)
    (n' : (C2.active ct) → ℤ) :
    ‖((range (4 * ct.Xn)).card : ℂ)⁻¹ * (((C2.Mset ct).card : ℂ) ^ 2)⁻¹ *
        ∑ x ∈ range (4 * ct.Xn), ∑ m ∈ (C2.Mset ct), ∑ m' ∈ (C2.Mset ct),
          Spec.e (eq4_Phi ct n x m - eq4_Phi ct n' x m')‖
      ≤ ct.Xr ^ (-(min κ (muQ) / 4 / K)) := by
  set d := ct.d with hdd
  have hd3' : d = 2 := hdc
  have hd3 : (2 : ℝ) ≤ d := by rw [hd3']; norm_num
  have hμ : 0 < muQ := by unfold muQ; norm_num
  have hμ1 : muQ ≤ 1 := by
    unfold muQ; norm_num
  set m4 : ℝ := min κ (muQ) / 4 with hm4
  have hm40 : 0 < m4 := by positivity
  have hm4κ : m4 ≤ κ / 4 := by rw [hm4]; linarith [min_le_left κ (muQ)]
  have hm4μ : m4 ≤ muQ / 4 := by rw [hm4]; linarith [min_le_right κ (muQ)]
  have hlead' : (0 : ℝ) < (ct.P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  set Bd : ℝ := 2 ^ d * (ct.P.leadingCoeff : ℝ) with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  set X := ct.Xr with hXdef
  have hXb : X = (ct.b : ℝ) ^ ct.ν := rfl
  have hX1 : 1 ≤ X := ct.claim_eq4_Xr_ge_one hbc
  have hX0 : 0 < X := by linarith
  -- choose the monomial
  have hnz' : ∃ r j, eq4_g ct n r j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hnz (fun r j => hcon r j)
  obtain ⟨r, j, hrj⟩ := hnz'
  have hex : ∃ j, eq4_g ct n r j ≠ 0 := ⟨j, hrj⟩
  set j0 := Nat.find hex with hj0def
  have hj0 : eq4_g ct n r j0 ≠ 0 := Nat.find_spec hex
  have hmin : ∀ j < j0, eq4_g ct n r j = 0 := fun j hj => not_not.mp (Nat.find_min hex hj)
  obtain ⟨τ0, _, hτ0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj0
  have hc0 : τ0.1.1 = r ∧ τ0.1.2.1 = j0 := by
    by_contra h; exact hτ0 (if_neg h)
  have hmem := eq4_mem_active ct τ0.2
  rw [hc0.1, hc0.2] at hmem
  have hr2 : 2 ≤ r := hmem.1
  have hrj0 : r + j0 ≤ d := hmem.2
  set s := d - r - j0 with hs
  have hsR : (s : ℝ) = (d : ℝ) - r - j0 := by
    rw [hs, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  -- the coefficient
  set θ := eq4_A ct n r s with hθ
  have hθe : θ = eq4_g ct n r j0 * ((d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ) :=
    eq4_A_top ct n r j0 hrj0 hmin
  have hch1 : (1 : ℝ) ≤ ((d.choose (r + j0) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hrj0).ne'
  have hch2 : ((d.choose (r + j0) : ℕ) : ℝ) ≤ 2 ^ d := by
    exact_mod_cast Nat.choose_le_two_pow d (r + j0)
  have hlead1 : (1 : ℝ) ≤ (ct.P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  -- lower bound for |g|
  set Dm : ℤ := ⌊((s : ℝ) + r * muQ - κ) * ct.ν⌋ with hDm
  have hDle : ∀ τ : (C2.active ct), τ.1.1 = r → τ.1.2.1 = j0 → τ.1.2.2 ≤ Dm := by
    intro τ h1 h2
    have := (hsep τ.1 τ.2).2
    rw [h1, h2] at this
    apply Int.le_floor.mpr
    have e : ((ct.d : ℝ) - r - j0 + r * muQ - κ) = ((s : ℝ) + r * muQ - κ) := by
      rw [hsR]
    rw [e] at this
    exact_mod_cast this
  have hglow := eq4_g_lower ct hbc n r j0 Dm hDle hj0
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hbDm : X ^ (-((s : ℝ) + r * muQ - κ)) ≤ (ct.b : ℝ) ^ (-Dm) := by
    rw [hXb, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0:ℝ) ≤ ct.b), ← Real.rpow_intCast]
    apply Real.rpow_le_rpow_of_exponent_le hb1
    have := Int.floor_le (((s : ℝ) + r * muQ - κ) * ct.ν)
    push_cast
    linarith
  have hθlow : X ^ (-((s : ℝ) + r * muQ - κ)) ≤ |θ| := by
    rw [hθe, abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < ((d.choose (r + j0) : ℕ) : ℝ)),
      abs_of_pos hlead']
    calc X ^ (-((s : ℝ) + r * muQ - κ)) ≤ |eq4_g ct n r j0| := hbDm.trans hglow
      _ ≤ |eq4_g ct n r j0| * ((d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ) := by
        have h := abs_nonneg (eq4_g ct n r j0)
        nlinarith [mul_le_mul hch1 hlead1 zero_le_one (by linarith)]
  -- upper bound for |g|
  set N := ⌊X ^ (κ / 4)⌋₊ with hN
  have hnb : ∀ τ : (C2.active ct), |(n τ : ℝ)| ≤ X ^ (κ / 4) := by
    intro τ
    have h := (Fintype.mem_piFinset.mp hn) τ
    rw [Finset.mem_Icc] at h
    have h' : |n τ| ≤ (N : ℤ) := abs_le.mpr ⟨h.1, h.2⟩
    have h'' : |(n τ : ℝ)| ≤ (N : ℝ) := by exact_mod_cast h'
    exact h''.trans (Nat.floor_le (Real.rpow_nonneg hX0.le _))
  have hgup := eq4_g_upper ct hbc n r j0 (κ * ct.ν) (X ^ (κ / 4))
    (fun τ h1 h2 => (hsep τ.1 τ.2).1) hnb
  have hbκ : (ct.b : ℝ) ^ (-(κ * ct.ν)) = X ^ (-κ) := by
    rw [hXb, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0:ℝ) ≤ ct.b)]; ring_nf
  rw [hbκ] at hgup
  have hcardR : ((C2.active ct).card : ℝ) ≤ A := by exact_mod_cast hcardA
  have hθup : |θ| ≤ A * X ^ (κ / 4) * X ^ (-κ) * Bd := by
    rw [hθe, abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < ((d.choose (r + j0) : ℕ) : ℝ)),
      abs_of_pos hlead', hBd]
    have h1 : |eq4_g ct n r j0| ≤ A * X ^ (κ / 4) * X ^ (-κ) :=
      hgup.trans (by gcongr)
    have h0 := abs_nonneg (eq4_g ct n r j0)
    calc |eq4_g ct n r j0| * ((d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ)
        ≤ (A * X ^ (κ / 4) * X ^ (-κ)) * 2 ^ d * (ct.P.leadingCoeff : ℝ) := by gcongr
      _ = _ := by ring
  -- the box data
  set y := X ^ muQ with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hX1 hμ.le
  have hyb : 2 * C0 + 3 ≤ X ^ (3 * muQ / 4) := hb'
  have hy34 : X ^ (3 * muQ / 4) ≤ y := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  set L1 := (C2.Mset ct).card with hL1
  have hL1y' : y - 1 ≤ (L1 : ℝ) := by
    rw [hL1]
    unfold C2.Mset
    rw [Nat.card_Icc]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ ct.Xr ^ muQ by positivity)
    have hfloor := Nat.lt_floor_add_one (2 * ct.Xr ^ muQ)
    have hle : ⌈ct.Xr ^ muQ⌉₊ ≤ ⌊2 * ct.Xr ^ muQ⌋₊ + 1 := by
      have := eq4_Mset_nonempty ct hbc
      unfold C2.Mset at this
      rw [Finset.nonempty_Icc] at this; omega
    rw [Nat.cast_sub hle]
    push_cast
    have : ct.Xr ^ muQ = y := rfl
    rw [this] at hceil hfloor ⊢
    linarith
  have hy3 : 3 ≤ y := by linarith
  have hL1y : y / 2 ≤ (L1 : ℝ) := by linarith
  set p0 := ⌈y⌉₊ with hp0
  have hp0L : (p0 : ℝ) ≤ 2 * L1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
    linarith
  -- T
  set T := X ^ (m4 / K) with hT
  have hT2 : 2 ≤ T := ha
  have hTK : T ^ K = X ^ m4 := by
    rw [hT, ← Real.rpow_mul hX0.le, div_mul_cancel₀ _ hK.ne']
  have hXm4 : X ^ m4 ≤ X ^ (muQ / 4) := Real.rpow_le_rpow_of_exponent_le hX1 hm4μ
  have hCTy : C0 * T ^ K ≤ y / 2 := by
    rw [hTK]
    have e : y = X ^ (muQ / 4) * X ^ (3 * muQ / 4) := by
      rw [hy, ← Real.rpow_add hX0]; ring_nf
    have hq : 0 ≤ X ^ (muQ / 4) := Real.rpow_nonneg hX0.le _
    nlinarith
  have hyX : y ≤ X := by
    calc y = X ^ muQ := rfl
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hμ1
      _ = X := Real.rpow_one X
  have hXn : X ≤ ((4 * ct.Xn : ℕ) : ℝ) := by
    have : X = (ct.Xn : ℝ) := by rw [hXb]; unfold Ctx.Xn; push_cast; rfl
    rw [this]; push_cast; linarith [(Nat.cast_nonneg ct.Xn : (0:ℝ) ≤ ct.Xn)]
  have hCTL1 : C0 * T ^ K ≤ L1 := by linarith
  have hCTL0 : C0 * T ^ K ≤ ((4 * ct.Xn : ℕ) : ℝ) := by linarith
  have hCTL0' : C0 * T ^ K ≤ 4 * (ct.Xn : ℝ) := by push_cast at hCTL0; linarith
  have hp0L' : |((p0 : ℤ) : ℝ)| ≤ 2 * L1 := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact hp0L
  -- the contradiction
  by_contra hcon
  push_neg at hcon
  set S := ∑ x ∈ range (4 * ct.Xn), ∑ m ∈ (C2.Mset ct), ∑ m' ∈ (C2.Mset ct),
        Spec.e (eq4_Phi ct n x m - eq4_Phi ct n' x m') with hSdef
  have hL1pos : (0 : ℝ) < L1 := by linarith
  have hXnpos : (0 : ℝ) < ((4 * ct.Xn : ℕ) : ℝ) := by linarith
  have hnormS : ‖((range (4 * ct.Xn)).card : ℂ)⁻¹ * ((L1 : ℂ) ^ 2)⁻¹ * S‖
      = ‖S‖ / (((4 * ct.Xn : ℕ) : ℝ) * (L1 : ℝ) ^ 2) := by
    rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast, Finset.card_range]
    field_simp
  rw [hnormS, lt_div_iff₀ (by positivity)] at hcon
  have hS : (∏ i : Fin 3, ((![4 * ct.Xn, L1, L1] i : ℕ) : ℝ)) / T ≤ ‖S‖ := by
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hTi : T⁻¹ = X ^ (-(m4 / K)) := by rw [hT, Real.rpow_neg hX0.le]
    rw [div_eq_mul_inv, hTi]
    nlinarith
  rw [hSdef, eq4_pair_box ct n n'] at hS
  have hv : ∀ i, (![s, r, 0] : Fin 3 → ℕ) i ≤ d := by
    intro i; fin_cases i <;> simp <;> omega
  have hv0 : (![s, r, 0] : Fin 3 → ℕ) ≠ 0 := by
    intro h
    have := congrFun h 1
    simp at this; omega
  obtain ⟨q, hq1, hqb, hqd⟩ := IB ![4 * ct.Xn, L1, L1]
    ![0, (p0 : ℤ), (p0 : ℤ)] T (eq4_cc ct n n') hT2
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> simp <;> first | positivity | linarith | exact hp0L')
    hS ![s, r, 0] hv hv0
  have hccv : eq4_cc ct n n' ![s, r, 0] = θ := by
    unfold eq4_cc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, if_true]
    rw [if_neg (by omega), sub_zero]
  rw [hccv] at hqd
  rw [Fin.prod_univ_three] at hqd
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, pow_zero, inv_one, mul_one] at hqd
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
  have hqd2 : |(q : ℝ) * θ| ≤ C0 * T ^ K * ((((4 * ct.Xn : ℕ) : ℝ) ^ s)⁻¹ * ((L1 : ℝ) ^ r)⁻¹) := by
    have h := ib_dist1_eq_abs ((q : ℝ) * θ) hqθ
    rw [← h]
    refine hqd.trans (le_of_eq ?_)
    push_cast
    ring
  have hθq : |θ| ≤ |(q : ℝ) * θ| := by
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < q)]
    nlinarith [abs_nonneg θ]
  have hnum := claim_eq4_numeric X ((4 * ct.Xn : ℕ) : ℝ) (L1 : ℝ) C0 κ (muQ) (T ^ K) s r hX1 hXn
    hL1y hC0.le (by
      have h2r : (2 : ℝ) ^ r ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
      have := hd'
      nlinarith [hC0.le])
    (by rw [hTK]; exact Real.rpow_le_rpow_of_exponent_le hX1 hm4κ)
    (by rw [hTK]; positivity)
  have : X ^ (-((s : ℝ) + r * muQ - κ)) ≤ C0 * T ^ K * ((((4 * ct.Xn : ℕ) : ℝ) ^ s)⁻¹ * ((L1 : ℝ) ^ r)⁻¹) := by
    calc X ^ (-((s : ℝ) + r * muQ - κ)) ≤ |θ| := hθlow
      _ ≤ |(q : ℝ) * θ| := hθq
      _ ≤ _ := hqd2
  linarith

/-- SUB-LEMMA (INT §4 ¶2, the mode estimate via (3) = `H4.inverse_box` on the 3-dimensional box
`(x, M, M')`): a pair of modes in the truncated box, the first nonconstant, has a fixed power
saving; the saving `κ'` depends only on `κ` (and `b, P`), not on `k`. -/
theorem eq4_mode (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (κ : ℝ) (hκ : 0 < κ) :
    ∃ κ' : ℝ, 0 < κ' ∧ ∀ (pr : Prm) (bands : ℕ → Bands) (A ν1 : ℕ),
      (∀ ν, ν1 ≤ ν → (C2.active (claim_eq4_ct b P pr bands ν)).card ≤ A ∧
        eq4_SepD (claim_eq4_ct b P pr bands ν) κ) →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ n ∈ eq4_box (claim_eq4_ct b P pr bands ν)
            ⌊(claim_eq4_ct b P pr bands ν).Xr ^ (κ / 4)⌋₊,
          ¬ (C2.zeroMode (claim_eq4_ct b P pr bands ν)) n → ∀ n' : _ → ℤ,
          ‖((range (4 * (claim_eq4_ct b P pr bands ν).Xn)).card : ℂ)⁻¹ *
            (((C2.Mset (claim_eq4_ct b P pr bands ν)).card : ℂ) ^ 2)⁻¹ *
            ∑ x ∈ range (4 * (claim_eq4_ct b P pr bands ν).Xn),
              ∑ m ∈ (C2.Mset (claim_eq4_ct b P pr bands ν)), ∑ m' ∈ (C2.Mset (claim_eq4_ct b P pr bands ν)),
                Spec.e (eq4_Phi (claim_eq4_ct b P pr bands ν) n x m -
                  eq4_Phi (claim_eq4_ct b P pr bands ν) n' x m')‖
            ≤ (claim_eq4_ct b P pr bands ν).Xr ^ (-κ') := by
  obtain ⟨C0, K, hC0, hK, IB⟩ := inverse_box 3 P.natDegree 2 (by norm_num)
  refine ⟨min κ (muQ) / 4 / K, by
    have : 0 < muQ := by
      have hd3 : (2 : ℝ) ≤ P.natDegree := by rw [hd]; norm_num
      unfold muQ; norm_num
    positivity, ?_⟩
  intro pr bands A ν1 hyp
  have hlead' : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  have hμ : 0 < muQ := by
    have hd3 : (2 : ℝ) ≤ P.natDegree := by rw [hd]; norm_num
    unfold muQ; norm_num
  obtain ⟨νa, ha⟩ := claim_eq4_eventually_large b hb (min κ (muQ) / 4 / K) 2 (by positivity)
  obtain ⟨νb, hb'⟩ := claim_eq4_eventually_large b hb (3 * muQ / 4) (2 * C0 + 3) (by positivity)
  obtain ⟨νc, hc'⟩ := claim_eq4_eventually_large b hb (κ / 2)
    (2 * C0 * A * (2 ^ P.natDegree * (P.leadingCoeff : ℝ)) + 1) (by positivity)
  obtain ⟨νd, hd'⟩ := claim_eq4_eventually_large b hb (3 * κ / 4) (C0 * 2 ^ P.natDegree + 1) (by positivity)
  refine ⟨max (max ν1 νa) (max (max νb νc) νd), ?_⟩
  intro ν hν n hn hnz n'
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνa : νa ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνb : νb ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνc : νc ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνd : νd ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  obtain ⟨hcardA, hsep⟩ := hyp ν hν1
  exact eq4_mode_ct (claim_eq4_ct b P pr bands ν) hb hd hlead κ hκ C0 K hC0 hK IB A hcardA hsep
    (ha ν hνa) (hb' ν hνb) (hc' ν hνc) (hd' ν hνd) n hn hnz n'



theorem eq4_mass_le (hb : 2 ≤ ct.b) (w : ℝ) (hw : 1 ≤ w) :
    eq4_mass ct w ≤ ct.Xr ^ (∑ τ ∈ (C2.active ct), 10 * ((τ.1 : ℝ) + τ.2.1) * ct.Δ) := by
  have hX0 : 0 < ct.Xr := lt_of_lt_of_le one_pos (ct.claim_eq4_Xr_ge_one hb)
  rw [Real.rpow_sum_of_pos hX0, ← Finset.prod_coe_sort (C2.active ct)]
  unfold eq4_mass
  apply Finset.prod_le_prod₀
  · intro τ _
    exact (inv_pos.mpr (mul_pos (by linarith) (ct.claim_eq4_sig_pos hb τ.1))).le
  · intro τ _
    have hs := ct.claim_eq4_sig_pos hb τ.1
    calc (w * ct.sig τ.1)⁻¹ ≤ (ct.sig τ.1)⁻¹ :=
          inv_anti₀ hs (le_mul_of_one_le_left hs.le hw)
      _ = _ := by
          unfold Ctx.sig
          rw [Real.rpow_neg hX0.le, inv_inv]

/-- SUB-LEMMA (tail of the truncation, `O(σ^{-2}/N)` per tent): the lost mass is at most
`|active| · mass³ / (N + 1)`. -/
theorem eq4_eps_le (hb : 2 ≤ ct.b) (w : ℝ) (hw : 1 ≤ w)
    (hσ : ∀ τ : (C2.active ct), w * ct.sig τ.1 ≤ 1 / 2) (N : ℕ) :
    eq4_mass ct w - eq4_tmass ct w N
      ≤ (C2.active ct).card * eq4_mass ct w ^ 3 / ((N : ℝ) + 1) := by
  have hpos : ∀ τ : (C2.active ct), 0 < w * ct.sig τ.1 :=
    fun τ => mul_pos (by linarith) (ct.claim_eq4_sig_pos hb τ.1)
  have hm1 : ∀ τ : (C2.active ct), 1 ≤ (w * ct.sig τ.1)⁻¹ := fun τ => by
    rw [le_inv_comm₀ one_pos (hpos τ), inv_one]; linarith [hσ τ]
  set mass := eq4_mass ct w with hmass
  have hmτ : ∀ τ : (C2.active ct), (w * ct.sig τ.1)⁻¹ ≤ mass := fun τ => by
    rw [hmass, eq4_mass, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ)]
    exact le_mul_of_one_le_right (by linarith [hm1 τ])
      (Finset.one_le_prod₀ fun i _ => hm1 i)
  have hmass1 : 1 ≤ mass := Finset.one_le_prod₀ fun i _ => hm1 i
  have hs0 : ∀ τ : (C2.active ct), 0 ≤ ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * ct.sig τ.1) z :=
    fun τ => Finset.sum_nonneg fun z _ => ptentCoeff_nonneg _ _
  have hsm : ∀ τ : (C2.active ct),
      ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * ct.sig τ.1) z ≤ (w * ct.sig τ.1)⁻¹ := fun τ => by
    rw [← claim_eq4_coeff_tsum _ (hpos τ) (hσ τ)]
    exact (ptentCoeff_summable _ (hpos τ)).sum_le_tsum _ (fun z _ => ptentCoeff_nonneg _ _)
  have hP := claim_eq4_prod_sub Finset.univ (fun τ : (C2.active ct) => (w * ct.sig τ.1)⁻¹)
    (fun τ => ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * ct.sig τ.1) z)
    (fun τ _ => hm1 τ) (fun τ _ => hs0 τ) (fun τ _ => hsm τ)
  have htail : ∀ τ : (C2.active ct), (w * ct.sig τ.1)⁻¹ -
      ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * ct.sig τ.1) z ≤ mass ^ 2 / ((N : ℝ) + 1) := by
    intro τ
    refine (claim_eq4_tail_mass _ (hpos τ) (hσ τ) N).trans ?_
    have hpi : 4 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hp := hpos τ
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hinv : (w * ct.sig τ.1)⁻¹ ^ 2 ≤ mass ^ 2 :=
      pow_le_pow_left₀ (by linarith [hm1 τ]) (hmτ τ) 2
    calc 4 / (Real.pi ^ 2 * (w * ct.sig τ.1) ^ 2 * ((N : ℝ) + 1))
        ≤ 4 / (4 * (w * ct.sig τ.1) ^ 2 * ((N : ℝ) + 1)) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          gcongr
      _ = (w * ct.sig τ.1)⁻¹ ^ 2 / ((N : ℝ) + 1) := by field_simp
      _ ≤ mass ^ 2 / ((N : ℝ) + 1) := div_le_div_of_nonneg_right hinv hN.le
  have hsumT : ∑ τ : (C2.active ct), ((w * ct.sig τ.1)⁻¹ -
      ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * ct.sig τ.1) z)
      ≤ (C2.active ct).card * (mass ^ 2 / ((N : ℝ) + 1)) := by
    refine (Finset.sum_le_sum fun τ _ => htail τ).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hP' : mass - eq4_tmass ct w N ≤ (∑ τ : (C2.active ct), ((w * ct.sig τ.1)⁻¹ -
      ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * ct.sig τ.1) z)) * mass := hP
  refine hP'.trans ?_
  have : 0 ≤ mass := by linarith
  calc (∑ τ : (C2.active ct), ((w * ct.sig τ.1)⁻¹ -
        ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * ct.sig τ.1) z)) * mass
      ≤ (C2.active ct).card * (mass ^ 2 / ((N : ℝ) + 1)) * mass :=
        mul_le_mul_of_nonneg_right hsumT this
    _ = (C2.active ct).card * mass ^ 3 / ((N : ℝ) + 1) := by ring


/-- the variance part of INT eq. (4), for `W` and `W⁺`. -/
theorem eq4_variance (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ c1 : ℝ, 0 < c1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ w ∈ ({1, 4} : Finset ℝ),
          ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            (((C2.Mset (cts ν)).card : ℝ)⁻¹ * ∑ M ∈ (C2.Mset (cts ν)), C2.W (cts ν) w x M - C2.Z (cts ν) w) ^ 2
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1))) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨κ', hκ', Hmode⟩ := eq4_mode b hb P hd hlead (c0 / 2) (by positivity)
  obtain ⟨Cρ, hCρ, Hcount⟩ := eq4_count b hb P hd m E hE a0 ha1 ha2 CP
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
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  obtain ⟨ν2, hcnt⟩ := Hcount k hk1' η1 χ ν1 bands hbands
  obtain ⟨ν3, hsep⟩ := eq4_sepD b hb P hd pr hE ha1 ha2 c0 hc0 l' hs hl hk1' ν1 bands hbands
  have hm1 : 1 ≤ m := hE.1
  have hΔ0 : 0 < Dl P.natDegree pr := by
    unfold Dl lam
    have : (2 : ℝ) ≤ P.natDegree := by rw [hd]; norm_num
    have : (1 : ℝ) ≤ (pr.m : ℝ) := by exact_mod_cast hm1
    positivity
  set A : ℕ := ⌈Cρ / (20 * Dl P.natDegree pr)⌉₊ with hA
  have hcard : ∀ ν, max ν2 ν3 ≤ ν → (C2.active (claim_eq4_ct b P pr bands ν)).card ≤ A := by
    intro ν hν
    have hsum := hcnt ν (le_trans (le_max_left _ _) hν)
    set ct := claim_eq4_ct b P pr bands ν
    have hΔ : ct.Δ = Dl P.natDegree pr := rfl
    have hlow := Finset.card_nsmul_le_sum (C2.active ct)
      (fun τ => 10 * ((τ.1 : ℝ) + τ.2.1) * ct.Δ) (20 * Dl P.natDegree pr) (fun τ hτ => by
        have := (eq4_mem_active ct hτ).1
        have h2 : (2 : ℝ) ≤ τ.1 := by exact_mod_cast this
        have h3 : (0 : ℝ) ≤ τ.2.1 := Nat.cast_nonneg _
        rw [hΔ]; nlinarith)
    rw [nsmul_eq_mul] at hlow
    have hp : (1 / 10 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc : ((C2.active ct).card : ℝ) ≤ Cρ / (20 * Dl P.natDegree pr) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast hc.trans (Nat.le_ceil _)
  obtain ⟨ν4, Hm⟩ := Hmode pr bands A (max ν2 ν3)
    (fun ν hν => ⟨hcard ν hν, hsep ν (le_trans (le_max_right _ _) hν)⟩)
  -- smallness of the tent widths
  set q : ℝ := (b : ℝ) ^ (-(20 * Dl P.natDegree pr)) with hq
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by linarith) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb1 (by linarith)
  obtain ⟨ν5, hν5⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 8 by norm_num) hq1
  set C : ℝ := 1 with hCdef
  have hC : (0 : ℝ) ≤ C := zero_le_one
  refine ⟨mn / 2, by positivity, 2 * C + 8 * (A : ℝ) ^ 2, by positivity,
    max (max ν4 (max ν2 ν3)) ν5, fun ν hν w hw => ?_⟩
  have hν4 : ν4 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν23 : max ν2 ν3 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν5' : ν5 ≤ ν := le_trans (le_max_right _ _) hν
  set ct := claim_eq4_ct b P pr bands ν with hct
  change ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn),
      (((C2.Mset ct).card : ℝ)⁻¹ * ∑ M ∈ (C2.Mset ct), C2.W ct w x M - C2.Z ct w) ^ 2
    ≤ (2 * C + 8 * (A : ℝ) ^ 2) * ct.Xr ^ (-(mn / 2))
  have hbc : 2 ≤ ct.b := hb
  have hw' : w = 1 ∨ w = 4 := by simpa using hw
  have hw1 : 1 ≤ w := by rcases hw' with h | h <;> rw [h] <;> norm_num
  have hw4 : w ≤ 4 := by rcases hw' with h | h <;> rw [h] <;> norm_num
  have hY1 := ct.claim_eq4_Xr_ge_one hbc
  have hY0 : 0 < ct.Xr := by linarith
  have hσ : ∀ τ : (C2.active ct), w * ct.sig τ.1 ≤ 1 / 2 := by
    intro τ
    have h2 : (2 : ℝ) ≤ τ.1.1 := by exact_mod_cast (eq4_mem_active ct τ.2).1
    have h3 : (0 : ℝ) ≤ τ.1.2.1 := Nat.cast_nonneg _
    have hle : ct.sig τ.1 ≤ ct.Xr ^ (-(20 * Dl P.natDegree pr)) := by
      unfold Ctx.sig
      apply Real.rpow_le_rpow_of_exponent_le hY1
      have : ct.Δ = Dl P.natDegree pr := rfl
      rw [this]; nlinarith
    have hXq : ct.Xr ^ (-(20 * Dl P.natDegree pr)) = q ^ ν := by
      show ((b : ℝ) ^ ν) ^ (-(20 * Dl P.natDegree pr)) = _
      rw [hq, ← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_natCast (b : ℝ) ν,
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), mul_comm]
    have hqν : q ^ ν ≤ q ^ ν5 := pow_le_pow_of_le_one hq0 hq1.le hν5'
    have hs0 := (ct.claim_eq4_sig_pos hbc τ.1).le
    nlinarith
  have hM := eq4_Mset_nonempty ct hbc
  have hX : 0 < ct.Xn := pow_pos (by omega) _
  set N : ℕ := ⌊ct.Xr ^ (c0 / 2 / 4)⌋₊ with hN
  set β : ℝ := C * ct.Xr ^ (-κ') with hβ
  have hβ0 : 0 ≤ β := mul_nonneg hC (Real.rpow_nonneg hY0.le _)
  have hpair : ∀ n ∈ eq4_box ct N \ (eq4_box ct N).filter (C2.zeroMode ct),
      ∀ n' ∈ eq4_box ct N \ (eq4_box ct N).filter (C2.zeroMode ct),
      ‖((range (4 * ct.Xn)).card : ℂ)⁻¹ * (((C2.Mset ct).card : ℂ) ^ 2)⁻¹ *
        ∑ x ∈ range (4 * ct.Xn), ∑ m ∈ (C2.Mset ct), ∑ m' ∈ (C2.Mset ct),
          Spec.e (eq4_Phi ct n x m - eq4_Phi ct n' x m')‖ ≤ β := by
    intro n hn n' _
    have hn1 : n ∈ eq4_box ct N := (Finset.mem_sdiff.mp hn).1
    have hn2 : ¬ (C2.zeroMode ct) n := fun h =>
      (Finset.mem_sdiff.mp hn).2 (Finset.mem_filter.mpr ⟨hn1, h⟩)
    refine (Hm ν hν4 n hn1 hn2 n').trans (le_of_eq ?_)
    rw [hβ, hCdef, one_mul]
  have hcore := eq4_core ct hbc w (by linarith) hσ N β hβ0 hM hX hpair
  refine hcore.trans ?_
  have hmass0 : 0 ≤ eq4_mass ct w :=
    Finset.prod_nonneg fun τ _ => (inv_pos.mpr (mul_pos (by linarith)
      (ct.claim_eq4_sig_pos hbc τ.1))).le
  have hmass : eq4_mass ct w ≤ ct.Xr ^ (mn / 16) := by
    refine (eq4_mass_le ct hbc w hw1).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hY1
    exact (hcnt ν (le_trans (le_max_left _ _) hν23)).trans hρk
  have hε0 : 0 ≤ eq4_mass ct w - eq4_tmass ct w N := by
    linarith [eq4_tmass_le ct hbc w (by linarith) hσ N]
  have hε : eq4_mass ct w - eq4_tmass ct w N
      ≤ (A : ℝ) * eq4_mass ct w ^ 3 / ((N : ℝ) + 1) := by
    refine (eq4_eps_le ct hbc w hw1 hσ N).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hcard ν hν23
  have hNb : ct.Xr ^ (c0 / 2 / 4) ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  exact claim_eq4_final_arith ct.Xr _ _ β C A ((N : ℝ) + 1) (mn / 16) (c0 / 2 / 4) κ' (mn / 2)
    hY1 hmass0 hmass hε0 hε (by positivity) hNb hC rfl (by linarith) (by linarith)

theorem eq4_proof (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ c1 : ℝ, 0 < c1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        (∀ w ∈ ({1, 4} : Finset ℝ),
          ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            (((C2.Mset (cts ν)).card : ℝ)⁻¹ * ∑ M ∈ (C2.Mset (cts ν)), C2.W (cts ν) w x M - C2.Z (cts ν) w) ^ 2
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)) ∧
        C2.Z (cts ν) 4 ≤ C2.Z (cts ν) 1 ∧ 1 ≤ C2.Z (cts ν) 1)) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨k0, hk0⟩ := eq4_variance b hb P hd hlead m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨k0, fun k hk hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk0 k hk hl
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  refine ⟨χ0, hχ0, fun χ hχ hχ' => ?_⟩
  intro ν1 bands hbands
  obtain ⟨c1, hc1, C, hC, ν0, hν⟩ := G χ hχ hχ' ν1 bands hbands
  refine ⟨c1, hc1, C, hC, ν0, fun ν hν0 => ⟨hν ν hν0, ?_, ?_⟩⟩
  · exact eq4_Z_four_le _ hb
  · exact eq4_Z_one_le _ hb


theorem claimQ_eq4_holds : claimQ_eq4 := by
  intro b hb P hd hlead
  exact eq4_proof b hb P hd hlead

end

end H4.IntQ
