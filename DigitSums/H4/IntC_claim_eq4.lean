import Mathlib
import DigitSums.H4.IntSkeleton
import DigitSums.H4.SinComparison
import DigitSums.H4.SecondMoment
import DigitSums.H4.GroupedCoefficient
import DigitSums.H4.InverseBox
import DigitSums.H4.DigitSumset

open Finset Polynomial
open scoped Classical Pointwise

namespace H4.Int

noncomputable section

/-! ## Summability of products of coefficient families -/

theorem claim_eq4_summable_pi {ι : Type*} [Fintype ι] (f : ι → ℤ → ℝ)
    (hf0 : ∀ i z, 0 ≤ f i z) (hfs : ∀ i, Summable (f i)) :
    Summable (fun n : ι → ℤ => ∏ i, f i (n i)) := by
  refine summable_of_sum_le (c := ∏ i, ∑' z, f i z)
    (fun n => Finset.prod_nonneg fun i _ => hf0 i (n i)) ?_
  intro u
  calc ∑ n ∈ u, ∏ i, f i (n i)
      ≤ ∑ n ∈ Fintype.piFinset (fun i => u.image (fun n => n i)), ∏ i, f i (n i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          rw [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_image.mpr ⟨n, hn, rfl⟩
        · intro n _ _
          exact Finset.prod_nonneg fun i _ => hf0 i (n i)
    _ = ∏ i, ∑ z ∈ u.image (fun n => n i), f i z := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ i, ∑' z, f i z := by
        apply Finset.prod_le_prod₀
        · intro i _; exact Finset.sum_nonneg fun z _ => hf0 i z
        · intro i _; exact (hfs i).sum_le_tsum _ (fun z _ => hf0 i z)

theorem claim_eq4_ptentCoeff_four (σ : ℝ) (n : ℤ) :
    ptentCoeff (4 * σ) n ≤ ptentCoeff σ n := by
  unfold ptentCoeff
  split_ifs with hn
  · exact le_rfl
  · set x : ℝ := Real.pi * n * σ with hx
    have e1 : Real.pi * n * (4 * σ) = 4 * x := by rw [hx]; ring
    rw [e1, div_pow, div_pow]
    by_cases hx0 : x = 0
    · simp [hx0]
    · have h4 := abs_sin_four_mul_le x
      have hs : Real.sin (4 * x) ^ 2 ≤ (4 * Real.sin x) ^ 2 := by
        rw [← sq_abs, ← sq_abs (4 * Real.sin x)]
        have : |4 * Real.sin x| = 4 * |Real.sin x| := by
          rw [abs_mul]; norm_num
        rw [this]
        exact pow_le_pow_left₀ (abs_nonneg _) h4 2
      have hxx : 0 < x ^ 2 := by positivity
      calc Real.sin (4 * x) ^ 2 / (4 * x) ^ 2 ≤ (4 * Real.sin x) ^ 2 / (4 * x) ^ 2 :=
            div_le_div_of_nonneg_right hs (by positivity)
        _ = Real.sin x ^ 2 / x ^ 2 := by
            field_simp

namespace Ctx

variable (ct : Ctx)

theorem claim_eq4_sig_pos (hb : 2 ≤ ct.b) (τ : ℕ × ℕ × ℤ) : 0 < ct.sig τ := by
  unfold sig Xr
  apply Real.rpow_pos_of_pos
  have : (0 : ℝ) < ct.b := by exact_mod_cast (by omega : 0 < ct.b)
  positivity

theorem claim_eq4_Zsummable (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w) :
    Summable (fun n : ct.active → ℤ => if ct.zeroMode n then
      ∏ τ : ct.active, ptentCoeff (w * ct.sig τ.1) (n τ) else 0) := by
  have hP := claim_eq4_summable_pi (fun τ : ct.active => fun z => ptentCoeff (w * ct.sig τ.1) z)
    (fun τ z => ptentCoeff_nonneg _ z)
    (fun τ => ptentCoeff_summable _ (mul_pos hw (ct.claim_eq4_sig_pos hb τ.1)))
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hP
  · split_ifs
    · exact Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _

theorem claim_eq4_Z_one_le (hb : 2 ≤ ct.b) : 1 ≤ ct.Z 1 := by
  unfold Z
  have hs := ct.claim_eq4_Zsummable hb 1 one_pos
  have h0 : ct.zeroMode (fun _ => 0) := by
    intro r j
    simp
  have := hs.le_tsum (fun _ : ct.active => (0 : ℤ)) (fun n _ => by
    split_ifs
    · exact Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _
    · exact le_rfl)
  refine le_trans (le_of_eq ?_) this
  rw [if_pos h0]
  simp [ptentCoeff]

theorem claim_eq4_Z_four_le (hb : 2 ≤ ct.b) : ct.Z 4 ≤ ct.Z 1 := by
  unfold Z
  refine Summable.tsum_le_tsum (fun n => ?_) (ct.claim_eq4_Zsummable hb 4 (by norm_num))
    (ct.claim_eq4_Zsummable hb 1 one_pos)
  split_ifs
  · apply Finset.prod_le_prod₀
    · intro τ _; exact ptentCoeff_nonneg _ _
    · intro τ _
      rw [one_mul]
      exact claim_eq4_ptentCoeff_four _ _
  · exact le_rfl

end Ctx

/-! ## Truncated Fourier expansion of the weight (pure analysis) -/

theorem claim_eq4_sum_le_prod {ι : Type*} [Fintype ι] (f : ι → ℤ → ℝ)
    (hf0 : ∀ i z, 0 ≤ f i z) (hfs : ∀ i, Summable (f i)) (u : Finset (ι → ℤ)) :
    ∑ n ∈ u, ∏ i, f i (n i) ≤ ∏ i, ∑' z, f i z := by
  calc ∑ n ∈ u, ∏ i, f i (n i)
      ≤ ∑ n ∈ Fintype.piFinset (fun i => u.image (fun n => n i)), ∏ i, f i (n i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          rw [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_image.mpr ⟨n, hn, rfl⟩
        · intro n _ _
          exact Finset.prod_nonneg fun i _ => hf0 i (n i)
    _ = ∏ i, ∑ z ∈ u.image (fun n => n i), f i z := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ i, ∑' z, f i z := by
        apply Finset.prod_le_prod₀
        · intro i _; exact Finset.sum_nonneg fun z _ => hf0 i z
        · intro i _; exact (hfs i).sum_le_tsum _ (fun z _ => hf0 i z)

theorem claim_eq4_prod_diff {ι : Type*} (s : Finset ι) (a c : ι → ℂ) (A B : ι → ℝ)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ B i) (hac : ∀ i ∈ s, ‖a i - c i‖ ≤ A i - B i) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, c i‖ ≤ ∏ i ∈ s, A i - ∏ i ∈ s, B i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, prod_insert hj, prod_insert hj]
    have hc' : ∀ i ∈ s, ‖c i‖ ≤ B i := fun i hi => hc i (mem_insert_of_mem hi)
    have hac' : ∀ i ∈ s, ‖a i - c i‖ ≤ A i - B i := fun i hi => hac i (mem_insert_of_mem hi)
    have ih' := ih hc' hac'
    have hB0 : ∀ i ∈ insert j s, 0 ≤ B i := fun i hi => (norm_nonneg _).trans (hc i hi)
    have ha : ∀ i ∈ insert j s, ‖a i‖ ≤ A i := fun i hi => by
      have h1 : ‖a i‖ ≤ ‖a i - c i‖ + ‖c i‖ := by
        have := norm_add_le (a i - c i) (c i)
        rwa [sub_add_cancel] at this
      linarith [hac i hi, hc i hi]
    have hAB : ∀ i ∈ insert j s, 0 ≤ A i - B i := fun i hi => (norm_nonneg _).trans (hac i hi)
    have hpa : ‖∏ i ∈ s, a i‖ ≤ ∏ i ∈ s, A i := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i hi => ha i (mem_insert_of_mem hi))
    have hjB := hB0 j (mem_insert_self j s)
    have hjA := hAB j (mem_insert_self j s)
    have e1 : a j * ∏ i ∈ s, a i - c j * ∏ i ∈ s, c i
        = (a j - c j) * ∏ i ∈ s, a i + c j * (∏ i ∈ s, a i - ∏ i ∈ s, c i) := by ring
    rw [e1]
    calc ‖(a j - c j) * ∏ i ∈ s, a i + c j * (∏ i ∈ s, a i - ∏ i ∈ s, c i)‖
        ≤ ‖a j - c j‖ * ‖∏ i ∈ s, a i‖ + ‖c j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, c i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ (A j - B j) * ∏ i ∈ s, A i + B j * (∏ i ∈ s, A i - ∏ i ∈ s, B i) := by
          gcongr
          · exact hac j (mem_insert_self j s)
          · exact hc j (mem_insert_self j s)
      _ = A j * ∏ i ∈ s, A i - B j * ∏ i ∈ s, B i := by ring

theorem claim_eq4_tail (σ : ℝ) (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) (N : ℕ) (t : ℝ) :
    ‖(ptent σ t : ℂ) - ∑ z ∈ Icc (-(N : ℤ)) N, (ptentCoeff σ z : ℂ) * Spec.e (z * t)‖
      ≤ σ⁻¹ - ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff σ z := by
  have h1 := ptent_hasSum σ hσ hσ' t
  have h2 := ptent_mass σ hσ hσ'
  set s := Icc (-(N : ℤ)) N
  have h1' : HasSum (fun x : {x // x ∉ s} => (ptentCoeff σ x : ℂ) * Spec.e (x * t))
      ((ptent σ t : ℂ) - ∑ z ∈ s, (ptentCoeff σ z : ℂ) * Spec.e (z * t)) := by
    exact (Finset.hasSum_compl_iff (f := fun z : ℤ => (ptentCoeff σ z : ℂ) * Spec.e (z * t)) s).mpr
      (by rw [sub_add_cancel]; exact h1)
  have h2' : HasSum (fun x : {x // x ∉ s} => ptentCoeff σ x)
      (σ⁻¹ - ∑ z ∈ s, ptentCoeff σ z) := by
    exact (Finset.hasSum_compl_iff (f := fun z : ℤ => ptentCoeff σ z) s).mpr
      (by rw [sub_add_cancel]; exact h2)
  refine h1'.norm_le_of_bounded h2' (fun x => ?_)
  rw [norm_mul, CA.norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (ptentCoeff_nonneg _ _)]

theorem claim_eq4_coeff_tsum (σ : ℝ) (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) :
    ∑' z, ptentCoeff σ z = σ⁻¹ := (ptent_mass σ hσ hσ').tsum_eq

namespace Ctx

variable (ct : Ctx)

/-- the phase of a mode `n`. -/
def claim_eq4_Phi (n : ct.active → ℤ) (x : ℤ) (M : ℕ) : ℝ :=
  ∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M

/-- its coefficient. -/
def claim_eq4_c (w : ℝ) (n : ct.active → ℤ) : ℝ :=
  ∏ τ : ct.active, ptentCoeff (w * ct.sig τ.1) (n τ)

/-- the box of modes `|n_τ| ≤ N`. -/
def claim_eq4_box (N : ℕ) : Finset (ct.active → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(N : ℤ)) N

/-- the absolute Fourier mass `∏ σ⁻¹`. -/
def claim_eq4_mass (w : ℝ) : ℝ := ∏ τ : ct.active, (w * ct.sig τ.1)⁻¹

/-- the truncated mass. -/
def claim_eq4_tmass (w : ℝ) (N : ℕ) : ℝ :=
  ∏ τ : ct.active, ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * ct.sig τ.1) z

theorem claim_eq4_c_nonneg (w : ℝ) (n : ct.active → ℤ) : 0 ≤ ct.claim_eq4_c w n :=
  Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _

theorem claim_eq4_box_sum (w : ℝ) (N : ℕ) :
    ∑ n ∈ ct.claim_eq4_box N, ct.claim_eq4_c w n = ct.claim_eq4_tmass w N := by
  unfold claim_eq4_box claim_eq4_c claim_eq4_tmass
  exact (Finset.prod_univ_sum _ _).symm

theorem claim_eq4_sum_le_mass (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w)
    (hσ : ∀ τ : ct.active, w * ct.sig τ.1 ≤ 1 / 2) (u : Finset (ct.active → ℤ)) :
    ∑ n ∈ u, ct.claim_eq4_c w n ≤ ct.claim_eq4_mass w := by
  have := claim_eq4_sum_le_prod (fun τ : ct.active => fun z => ptentCoeff (w * ct.sig τ.1) z)
    (fun τ z => ptentCoeff_nonneg _ z)
    (fun τ => ptentCoeff_summable _ (mul_pos hw (ct.claim_eq4_sig_pos hb τ.1))) u
  unfold claim_eq4_c claim_eq4_mass
  refine this.trans (le_of_eq (Finset.prod_congr rfl fun τ _ => ?_))
  exact claim_eq4_coeff_tsum _ (mul_pos hw (ct.claim_eq4_sig_pos hb τ.1)) (hσ τ)

theorem claim_eq4_tmass_le (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w)
    (hσ : ∀ τ : ct.active, w * ct.sig τ.1 ≤ 1 / 2) (N : ℕ) :
    ct.claim_eq4_tmass w N ≤ ct.claim_eq4_mass w := by
  rw [← ct.claim_eq4_box_sum]; exact ct.claim_eq4_sum_le_mass hb w hw hσ _

theorem claim_eq4_W_trunc (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w)
    (hσ : ∀ τ : ct.active, w * ct.sig τ.1 ≤ 1 / 2) (N : ℕ) (x : ℤ) (M : ℕ) :
    ‖(ct.W w x M : ℂ) - ∑ n ∈ ct.claim_eq4_box N,
        (ct.claim_eq4_c w n : ℂ) * Spec.e (ct.claim_eq4_Phi n x M)‖
      ≤ ct.claim_eq4_mass w - ct.claim_eq4_tmass w N := by
  have hexp : ∑ n ∈ ct.claim_eq4_box N, (ct.claim_eq4_c w n : ℂ) * Spec.e (ct.claim_eq4_Phi n x M)
      = ∏ τ : ct.active, ∑ z ∈ Icc (-(N : ℤ)) N,
          (ptentCoeff (w * ct.sig τ.1) z : ℂ) * Spec.e (z * ct.phi τ.1 x M) := by
    rw [Finset.prod_univ_sum]
    unfold claim_eq4_box
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold claim_eq4_c claim_eq4_Phi
    rw [CA.e_sum, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [hexp]
  have hW : (ct.W w x M : ℂ) = ∏ τ : ct.active, (ptent (w * ct.sig τ.1) (ct.phi τ.1 x M) : ℂ) := by
    unfold W
    rw [Complex.ofReal_prod]
    exact (Finset.prod_coe_sort ct.active
      (fun τ => (ptent (w * ct.sig τ) (ct.phi τ x M) : ℂ))).symm
  rw [hW]
  unfold claim_eq4_mass claim_eq4_tmass
  apply claim_eq4_prod_diff
  · intro τ _
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
    rw [norm_mul, CA.norm_e, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (ptentCoeff_nonneg _ _)]
  · intro τ _
    exact claim_eq4_tail _ (mul_pos hw (ct.claim_eq4_sig_pos hb τ.1)) (hσ τ) N _

theorem claim_eq4_Z_trunc (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w)
    (hσ : ∀ τ : ct.active, w * ct.sig τ.1 ≤ 1 / 2) (N : ℕ) :
    |ct.Z w - ∑ n ∈ (ct.claim_eq4_box N).filter ct.zeroMode, ct.claim_eq4_c w n|
      ≤ ct.claim_eq4_mass w - ct.claim_eq4_tmass w N := by
  set g : (ct.active → ℤ) → ℝ := fun n => if ct.zeroMode n then
      ∏ τ : ct.active, ptentCoeff (w * ct.sig τ.1) (n τ) else 0 with hg
  have hgs : Summable g := ct.claim_eq4_Zsummable hb w hw
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [hg]; split_ifs
    · exact Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _
    · exact le_rfl
  have hgc : ∀ n, g n ≤ ct.claim_eq4_c w n := fun n => by
    simp only [hg]; split_ifs
    · exact le_rfl
    · exact ct.claim_eq4_c_nonneg w n
  have hZ : ct.Z w = ∑ n ∈ ct.claim_eq4_box N, g n +
      ∑' n : ↥((ct.claim_eq4_box N : Set (ct.active → ℤ))ᶜ), g n := by
    unfold Z
    exact (hgs.sum_add_tsum_compl).symm
  have hfil : ∑ n ∈ (ct.claim_eq4_box N).filter ct.zeroMode, ct.claim_eq4_c w n
      = ∑ n ∈ ct.claim_eq4_box N, g n := by
    rw [Finset.sum_filter]; rfl
  rw [hZ, hfil, add_sub_cancel_left]
  have hT0 : 0 ≤ ∑' n : ↥((ct.claim_eq4_box N : Set (ct.active → ℤ))ᶜ), g n :=
    tsum_nonneg fun n => hg0 n
  rw [abs_of_nonneg hT0]
  refine Real.tsum_le_of_sum_le
    (f := fun n : ↥((ct.claim_eq4_box N : Set (ct.active → ℤ))ᶜ) => g n) (fun n => hg0 n) ?_
  intro u
  have hdisj : Disjoint (u.map (Function.Embedding.subtype _)) (ct.claim_eq4_box N) := by
    rw [Finset.disjoint_left]
    intro n hn hbox
    obtain ⟨n', _, rfl⟩ := Finset.mem_map.mp hn
    exact n'.2 hbox
  have h1 : ∑ n ∈ u, g n ≤ ∑ n ∈ u.map (Function.Embedding.subtype _), ct.claim_eq4_c w n := by
    rw [Finset.sum_map]
    exact Finset.sum_le_sum fun n _ => hgc n
  have h2 := ct.claim_eq4_sum_le_mass hb w hw hσ
    (u.map (Function.Embedding.subtype _) ∪ ct.claim_eq4_box N)
  rw [Finset.sum_union hdisj, ct.claim_eq4_box_sum] at h2
  linarith

end Ctx

namespace Ctx

variable (ct : Ctx)

theorem claim_eq4_mem_slots {τ : ℕ × ℕ × ℤ} (h : τ ∈ ct.slots) :
    2 ≤ τ.1 ∧ τ.1 + τ.2.1 ≤ ct.d := by
  unfold slots at h
  rw [Finset.mem_biUnion] at h
  obtain ⟨rj, _, h⟩ := h
  split_ifs at h with hc
  · rw [Finset.mem_biUnion] at h
    obtain ⟨hh, _, h⟩ := h
    rw [Finset.mem_image] at h
    obtain ⟨is, _, rfl⟩ := h
    exact hc
  · simp at h

theorem claim_eq4_mem_active {τ : ℕ × ℕ × ℤ} (h : τ ∈ ct.active) :
    2 ≤ τ.1 ∧ τ.1 + τ.2.1 ≤ ct.d :=
  ct.claim_eq4_mem_slots (Finset.mem_filter.mp h).1

/-- grouped coefficient `g_{rj}(n) = Σ_D n_{rjD} b^{-D}`. -/
def claim_eq4_g (n : ct.active → ℤ) (r j : ℕ) : ℝ :=
  ∑ τ : ct.active, if τ.1.1 = r ∧ τ.1.2.1 = j then (n τ : ℝ) * (ct.b : ℝ) ^ (-τ.1.2.2) else 0

theorem claim_eq4_Phi_group (n : ct.active → ℤ) (x : ℤ) (M : ℕ) :
    ct.claim_eq4_Phi n x M = ∑ rj ∈ range (ct.d + 1) ×ˢ range (ct.d + 1),
      (M : ℝ) ^ rj.1 * (((hasseDeriv (rj.1 + rj.2) ct.P).eval x : ℤ) : ℝ) *
        ct.claim_eq4_g n rj.1 rj.2 := by
  unfold claim_eq4_Phi claim_eq4_g
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hmem : (τ.1.1, τ.1.2.1) ∈ range (ct.d + 1) ×ˢ range (ct.d + 1) := by
    have := ct.claim_eq4_mem_active τ.2
    simp only [Finset.mem_product, Finset.mem_range]; omega
  have : ∀ rj : ℕ × ℕ, ((M : ℝ) ^ rj.1 * (((hasseDeriv (rj.1 + rj.2) ct.P).eval x : ℤ) : ℝ) *
      if τ.1.1 = rj.1 ∧ τ.1.2.1 = rj.2 then (n τ : ℝ) * (ct.b : ℝ) ^ (-τ.1.2.2) else 0)
      = if (τ.1.1, τ.1.2.1) = rj then (n τ : ℝ) * ct.phi τ.1 x M else 0 := by
    intro rj
    by_cases hc : (τ.1.1, τ.1.2.1) = rj
    · subst hc
      simp only [and_self, if_true]
      unfold phi
      rw [zpow_neg, div_eq_mul_inv]
      ring
    · have hc' : ¬ (τ.1.1 = rj.1 ∧ τ.1.2.1 = rj.2) := by
        intro h; apply hc; exact Prod.ext h.1 h.2
      rw [if_neg hc', if_neg hc, mul_zero]
  simp_rw [this]
  rw [Finset.sum_ite_eq]
  rw [if_pos hmem]

theorem claim_eq4_zeroMode_e (n : ct.active → ℤ) (hn : ct.zeroMode n) (x : ℤ) (M : ℕ) :
    Spec.e (ct.claim_eq4_Phi n x M) = 1 := by
  rw [ct.claim_eq4_Phi_group]
  have : ∀ rj ∈ range (ct.d + 1) ×ˢ range (ct.d + 1),
      (M : ℝ) ^ rj.1 * (((hasseDeriv (rj.1 + rj.2) ct.P).eval x : ℤ) : ℝ) *
        ct.claim_eq4_g n rj.1 rj.2 = 0 := by
    intro rj _
    have h := hn rj.1 rj.2
    unfold claim_eq4_g
    rw [h, mul_zero]
  rw [Finset.sum_eq_zero this, CA.e_zero]

set_option maxHeartbeats 1000000 in
theorem claim_eq4_core (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w)
    (hσ : ∀ τ : ct.active, w * ct.sig τ.1 ≤ 1 / 2) (N : ℕ) (β : ℝ) (hβ0 : 0 ≤ β)
    (hM : ct.Mset.Nonempty) (hX : 0 < ct.Xn)
    (hβ : ∀ n ∈ ct.claim_eq4_box N \ (ct.claim_eq4_box N).filter ct.zeroMode,
      ∀ n' ∈ ct.claim_eq4_box N \ (ct.claim_eq4_box N).filter ct.zeroMode,
      ‖((range (4 * ct.Xn)).card : ℂ)⁻¹ * ((ct.Mset.card : ℂ) ^ 2)⁻¹ *
        ∑ x ∈ range (4 * ct.Xn), ∑ m ∈ ct.Mset, ∑ m' ∈ ct.Mset,
          Spec.e (ct.claim_eq4_Phi n x m - ct.claim_eq4_Phi n' x m')‖ ≤ β) :
    ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn),
        ((ct.Mset.card : ℝ)⁻¹ * ∑ M ∈ ct.Mset, ct.W w x M - ct.Z w) ^ 2
      ≤ 2 * ct.claim_eq4_mass w ^ 2 * β +
        8 * (ct.claim_eq4_mass w - ct.claim_eq4_tmass w N) ^ 2 := by
  set box := ct.claim_eq4_box N
  set S0 := box.filter ct.zeroMode
  set ε := ct.claim_eq4_mass w - ct.claim_eq4_tmass w N with hε
  have hε0 : 0 ≤ ε := by rw [hε]; linarith [ct.claim_eq4_tmass_le hb w hw hσ N]
  have hXne : (range (4 * ct.Xn)).Nonempty := by
    rw [Finset.nonempty_range_iff]; omega
  have SM := second_moment_modes box S0 (Finset.filter_subset _ _) (range (4 * ct.Xn)) ct.Mset
    hXne hM (ct.claim_eq4_c w) (fun n _ => ct.claim_eq4_c_nonneg w n)
    (fun n (x : ℕ) m => ct.claim_eq4_Phi n x m)
    (fun n hn x m => ct.claim_eq4_zeroMode_e n (Finset.mem_filter.mp hn).2 x m) β
    (by convert hβ)
  have hsum0 : 0 ≤ ∑ n ∈ box \ S0, ct.claim_eq4_c w n :=
    Finset.sum_nonneg fun n _ => ct.claim_eq4_c_nonneg w n
  have hsum1 : ∑ n ∈ box \ S0, ct.claim_eq4_c w n ≤ ct.claim_eq4_mass w := by
    refine le_trans ?_ (ct.claim_eq4_tmass_le hb w hw hσ N)
    rw [← ct.claim_eq4_box_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun n _ _ => ct.claim_eq4_c_nonneg w n)
  have hsq : (∑ n ∈ box \ S0, ct.claim_eq4_c w n) ^ 2 ≤ ct.claim_eq4_mass w ^ 2 :=
    pow_le_pow_left₀ hsum0 hsum1 2
  set V : ℕ → ℂ := fun x => (ct.Mset.card : ℂ)⁻¹ * ∑ m ∈ ct.Mset, ∑ n ∈ box,
      (ct.claim_eq4_c w n : ℂ) * Spec.e (ct.claim_eq4_Phi n x m) -
      ((∑ n ∈ S0, ct.claim_eq4_c w n : ℝ) : ℂ) with hV
  have hMpos : (0 : ℝ) < ct.Mset.card := by exact_mod_cast hM.card_pos
  have hpt : ∀ x : ℕ, ((ct.Mset.card : ℝ)⁻¹ * ∑ M ∈ ct.Mset, ct.W w x M - ct.Z w) ^ 2
      ≤ 2 * ‖V x‖ ^ 2 + 8 * ε ^ 2 := by
    intro x
    set R := (ct.Mset.card : ℝ)⁻¹ * ∑ M ∈ ct.Mset, ct.W w x M - ct.Z w with hR
    have hdiff : (R : ℂ) - V x = (ct.Mset.card : ℂ)⁻¹ * ∑ m ∈ ct.Mset,
        ((ct.W w x m : ℂ) - ∑ n ∈ box, (ct.claim_eq4_c w n : ℂ) * Spec.e (ct.claim_eq4_Phi n x m))
        - ((ct.Z w - ∑ n ∈ S0, ct.claim_eq4_c w n : ℝ) : ℂ) := by
      rw [hR, hV, Finset.sum_sub_distrib]
      push_cast
      ring
    have h1 : ‖(ct.Mset.card : ℂ)⁻¹ * ∑ m ∈ ct.Mset,
        ((ct.W w x m : ℂ) - ∑ n ∈ box, (ct.claim_eq4_c w n : ℂ) * Spec.e (ct.claim_eq4_Phi n x m))‖
        ≤ ε := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have : ‖∑ m ∈ ct.Mset, ((ct.W w x m : ℂ) - ∑ n ∈ box, (ct.claim_eq4_c w n : ℂ) *
          Spec.e (ct.claim_eq4_Phi n x m))‖ ≤ ct.Mset.card * ε := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun m _ => ct.claim_eq4_W_trunc hb w hw hσ N x m).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      calc (ct.Mset.card : ℝ)⁻¹ * ‖_‖ ≤ (ct.Mset.card : ℝ)⁻¹ * (ct.Mset.card * ε) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = ε := by field_simp
    have h2 : ‖((ct.Z w - ∑ n ∈ S0, ct.claim_eq4_c w n : ℝ) : ℂ)‖ ≤ ε := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact ct.claim_eq4_Z_trunc hb w hw hσ N
    have h3 : |R| ≤ ‖V x‖ + 2 * ε := by
      have : ‖(R : ℂ)‖ ≤ ‖V x‖ + ‖(R : ℂ) - V x‖ := by
        have := norm_add_le (V x) ((R : ℂ) - V x)
        rwa [add_sub_cancel] at this
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      rw [hdiff] at this
      linarith [norm_sub_le ((ct.Mset.card : ℂ)⁻¹ * ∑ m ∈ ct.Mset,
        ((ct.W w x m : ℂ) - ∑ n ∈ box, (ct.claim_eq4_c w n : ℂ) * Spec.e (ct.claim_eq4_Phi n x m)))
        (((ct.Z w - ∑ n ∈ S0, ct.claim_eq4_c w n : ℝ) : ℂ))]
    have hV0 := norm_nonneg (V x)
    calc R ^ 2 = |R| ^ 2 := (sq_abs R).symm
      _ ≤ (‖V x‖ + 2 * ε) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ ≤ 2 * ‖V x‖ ^ 2 + 8 * ε ^ 2 := by nlinarith [sq_nonneg (‖V x‖ - 2 * ε)]
  have hXpos : (0 : ℝ) < ((4 * ct.Xn : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * ct.Xn)
  have hcard : ((range (4 * ct.Xn)).card : ℝ) = ((4 * ct.Xn : ℕ) : ℝ) := by rw [Finset.card_range]
  rw [hcard] at SM
  have SM2 : ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), ‖V x‖ ^ 2
      ≤ ct.claim_eq4_mass w ^ 2 * β := by
    refine le_trans (le_of_eq ?_) (SM.trans ?_)
    · rfl
    · convert mul_le_mul_of_nonneg_right hsq hβ0 using 3
      congr 1
      ext n
      simp only [Finset.mem_sdiff]
  calc ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn),
        ((ct.Mset.card : ℝ)⁻¹ * ∑ M ∈ ct.Mset, ct.W w x M - ct.Z w) ^ 2
      ≤ ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), (2 * ‖V x‖ ^ 2 + 8 * ε ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
    _ = 2 * (((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), ‖V x‖ ^ 2) + 8 * ε ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        field_simp
    _ ≤ 2 * ct.claim_eq4_mass w ^ 2 * β + 8 * ε ^ 2 := by
        linarith [SM2]

end Ctx

/-! ## The variance estimate (INT eq. (4), main part) -/

/-! ## Polynomial form of a pair phase on the box `(x, M, M')` -/

theorem claim_eq4_sum_pi3 {α β : Type*} [AddCommMonoid β] [DecidableEq α] (t : Fin 3 → Finset α)
    (F : (Fin 3 → α) → β) :
    ∑ v ∈ Fintype.piFinset t, F v = ∑ a ∈ t 0, ∑ b ∈ t 1, ∑ c ∈ t 2, F ![a, b, c] := by
  have h1 : ∑ a ∈ t 0, ∑ b ∈ t 1, ∑ c ∈ t 2, F ![a, b, c]
      = ∑ p ∈ t 0 ×ˢ (t 1 ×ˢ t 2), F ![p.1, p.2.1, p.2.2] := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_product]
  rw [h1]
  apply Finset.sum_nbij' (fun v => (v 0, v 1, v 2)) (fun p => ![p.1, p.2.1, p.2.2])
  · intro v hv
    rw [Fintype.mem_piFinset] at hv
    simp only [Finset.mem_coe, Finset.mem_product]
    exact ⟨hv 0, hv 1, hv 2⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product] at hp
    rw [Fintype.mem_piFinset]
    intro i; fin_cases i
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2
  · intro v _
    funext i; fin_cases i <;> rfl
  · intro p _
    rfl
  · intro v _
    congr 1
    funext i; fin_cases i <;> rfl

theorem claim_eq4_Icc_sum (p q : ℕ) (f : ℤ → ℂ) :
    ∑ m ∈ Icc p q, f (m : ℤ) = ∑ z ∈ Ico (p : ℤ) (p + ((Icc p q).card : ℕ)), f z := by
  rw [Nat.card_Icc]
  apply Finset.sum_nbij' (fun m : ℕ => (m : ℤ)) (fun z : ℤ => z.toNat)
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
    omega
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_Ico] at hz ⊢
    omega
  · intro m _; simp
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_Ico] at hz
    omega
  · intro m _; rfl

theorem claim_eq4_range_sum (L : ℕ) (f : ℤ → ℂ) :
    ∑ x ∈ range L, f (x : ℤ) = ∑ z ∈ Ico (0 : ℤ) (0 + L), f z := by
  rw [wi_sum_Ico_int]; simp

namespace Ctx

variable (ct : Ctx)

/-- the coefficient of `M^r x^i` in the phase of `n`. -/
def claim_eq4_A (n : ct.active → ℤ) (r i : ℕ) : ℝ :=
  ∑ j ∈ range (ct.d + 1), ct.claim_eq4_g n r j * ((((hasseDeriv (r + j) ct.P).coeff i : ℤ)) : ℝ)

/-- the coefficient of `x^{u_0} M^{u_1} M'^{u_2}` in `Φ_n(x, M) - Φ_{n'}(x, M')`. -/
def claim_eq4_cc (n n' : ct.active → ℤ) (u : Fin 3 → ℕ) : ℝ :=
  (if u 2 = 0 then ct.claim_eq4_A n (u 1) (u 0) else 0) -
    (if u 1 = 0 then ct.claim_eq4_A n' (u 2) (u 0) else 0)

theorem claim_eq4_Phi_poly (n : ct.active → ℤ) (x : ℤ) (M : ℕ) :
    ct.claim_eq4_Phi n x M = ∑ r ∈ range (ct.d + 1), ∑ i ∈ range (ct.d + 1),
      ct.claim_eq4_A n r i * (x : ℝ) ^ i * (M : ℝ) ^ r := by
  rw [ct.claim_eq4_Phi_group, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold claim_eq4_A
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdeg : ((hasseDeriv (r + j) ct.P).map (Int.castRingHom ℝ)).natDegree < ct.d + 1 := by
    refine lt_of_le_of_lt (natDegree_map_le) ?_
    have := natDegree_hasseDeriv_le ct.P (r + j)
    unfold d; omega
  have hdeg' : (hasseDeriv (r + j) ct.P).natDegree < ct.d + 1 := by
    have := natDegree_hasseDeriv_le ct.P (r + j)
    unfold d; omega
  have hev : ((((hasseDeriv (r + j) ct.P).eval x : ℤ)) : ℝ)
      = ∑ i ∈ range (ct.d + 1), ((((hasseDeriv (r + j) ct.P).coeff i : ℤ)) : ℝ) * (x : ℝ) ^ i := by
    rw [eval_eq_sum_range' hdeg' x]
    push_cast
    rfl
  rw [hev, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

set_option maxHeartbeats 1000000 in
theorem claim_eq4_pair_poly (n n' : ct.active → ℤ) (x : ℤ) (M M' : ℕ) :
    ct.claim_eq4_Phi n x M - ct.claim_eq4_Phi n' x M' =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin 3 => range (ct.d + 1)),
        ct.claim_eq4_cc n n' u * ∏ i, (((![x, (M : ℤ), (M' : ℤ)] i : ℤ)) : ℝ) ^ (u i) := by
  rw [claim_eq4_sum_pi3]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, claim_eq4_cc, Int.cast_natCast]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [ct.claim_eq4_Phi_poly n, ct.claim_eq4_Phi_poly n']
  have h0 : (0 : ℕ) ∈ range (ct.d + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  set R := range (ct.d + 1)
  have hA : ∀ i r : ℕ, ∑ u2 ∈ R, (if u2 = 0 then ct.claim_eq4_A n r i else 0) *
      ((x : ℝ) ^ i * (M : ℝ) ^ r * (M' : ℝ) ^ u2) = ct.claim_eq4_A n r i * (x : ℝ) ^ i * (M : ℝ) ^ r := by
    intro i r
    rw [Finset.sum_eq_single 0]
    · simp only [if_true, pow_zero, mul_one]; ring
    · intro c _ hc; simp [hc]
    · intro h; exact absurd h0 h
  have hB : ∀ i : ℕ, ∑ u1 ∈ R, ∑ u2 ∈ R, (if u1 = 0 then ct.claim_eq4_A n' u2 i else 0) *
      ((x : ℝ) ^ i * (M : ℝ) ^ u1 * (M' : ℝ) ^ u2) = ∑ r ∈ R, ct.claim_eq4_A n' r i * (x : ℝ) ^ i * (M' : ℝ) ^ r := by
    intro i
    rw [Finset.sum_eq_single 0]
    · refine Finset.sum_congr rfl fun r _ => ?_
      simp only [if_true, pow_zero, mul_one]; ring
    · intro c _ hc
      exact Finset.sum_eq_zero fun r _ => by simp [hc]
    · intro h; exact absurd h0 h
  have e1 : ∑ x_1 ∈ R, ∑ x_2 ∈ R, ∑ x_3 ∈ R, (if x_3 = 0 then ct.claim_eq4_A n x_2 x_1 else 0) *
      ((x : ℝ) ^ x_1 * (M : ℝ) ^ x_2 * (M' : ℝ) ^ x_3)
      = ∑ r ∈ R, ∑ i ∈ R, ct.claim_eq4_A n r i * (x : ℝ) ^ i * (M : ℝ) ^ r := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => hA i r
  have e2 : ∑ x_1 ∈ R, ∑ x_2 ∈ R, ∑ x_3 ∈ R, (if x_2 = 0 then ct.claim_eq4_A n' x_3 x_1 else 0) *
      ((x : ℝ) ^ x_1 * (M : ℝ) ^ x_2 * (M' : ℝ) ^ x_3)
      = ∑ r ∈ R, ∑ i ∈ R, ct.claim_eq4_A n' r i * (x : ℝ) ^ i * (M' : ℝ) ^ r := by
    rw [Finset.sum_comm (s := R) (t := R) (f := fun r i => ct.claim_eq4_A n' r i * (x : ℝ) ^ i * (M' : ℝ) ^ r)]
    exact Finset.sum_congr rfl fun i _ => hB i
  rw [e1, e2]

end Ctx

/-! ## Helpers for the mode estimate -/

theorem claim_eq4_eventually_large (b : ℕ) (hb : 2 ≤ b) (e B : ℝ) (he : 0 < e) :
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → B ≤ ((b : ℝ) ^ ν) ^ e := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hq : 1 < (b : ℝ) ^ e := Real.one_lt_rpow hb1 he
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  obtain ⟨ν0, h⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop B)
  refine ⟨ν0, fun ν hν => ?_⟩
  have e1 : ((b : ℝ) ^ ν) ^ e = ((b : ℝ) ^ e) ^ ν := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      ← Real.rpow_mul (by linarith), mul_comm]
  rw [e1]; exact h ν hν

theorem claim_eq4_numeric (X L0 L1 c κ μ' TK : ℝ) (s r : ℕ) (hX : 1 ≤ X) (hL0 : X ≤ L0)
    (hL1 : X ^ μ' / 2 ≤ L1) (hc0 : 0 ≤ c) (hc : c * 2 ^ r < X ^ (3 * κ / 4))
    (hTK : TK ≤ X ^ (κ / 4)) (hTK0 : 0 ≤ TK) :
    c * TK * ((L0 ^ s)⁻¹ * (L1 ^ r)⁻¹) < X ^ (-((s : ℝ) + r * μ' - κ)) := by
  have hX0 : 0 < X := by linarith
  have hyμ : 0 < X ^ μ' := Real.rpow_pos_of_pos hX0 _
  have hL1p : 0 < L1 := lt_of_lt_of_le (by positivity) hL1
  have hL0s : X ^ (s : ℝ) ≤ L0 ^ s := by
    rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hX0.le hL0 s
  have hL1r : X ^ ((r : ℝ) * μ') / 2 ^ r ≤ L1 ^ r := by
    have : X ^ ((r : ℝ) * μ') = (X ^ μ') ^ r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le, mul_comm]
    rw [this, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) hL1 r
  have hprod : X ^ ((s : ℝ) + r * μ') / 2 ^ r ≤ L0 ^ s * L1 ^ r := by
    rw [Real.rpow_add hX0, mul_div_assoc]
    exact mul_le_mul hL0s hL1r (by positivity) (pow_pos (by linarith : (0:ℝ) < L0) s).le
  have hinv : (L0 ^ s)⁻¹ * (L1 ^ r)⁻¹ ≤ 2 ^ r * X ^ (-((s : ℝ) + r * μ')) := by
    rw [← mul_inv, Real.rpow_neg hX0.le]
    have hp : 0 < X ^ ((s : ℝ) + r * μ') / 2 ^ r := by positivity
    calc (L0 ^ s * L1 ^ r)⁻¹ ≤ (X ^ ((s : ℝ) + r * μ') / 2 ^ r)⁻¹ := inv_anti₀ hp hprod
      _ = 2 ^ r * (X ^ ((s : ℝ) + r * μ'))⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hE : X ^ (-((s : ℝ) + r * μ' - κ)) =
      X ^ (-((s : ℝ) + r * μ')) * X ^ (κ / 4) * X ^ (3 * κ / 4) := by
    rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; ring_nf
  rw [hE]
  have hz : 0 < X ^ (-((s : ℝ) + r * μ')) * X ^ (κ / 4) := by positivity
  calc c * TK * ((L0 ^ s)⁻¹ * (L1 ^ r)⁻¹) ≤ c * X ^ (κ / 4) * (2 ^ r * X ^ (-((s : ℝ) + r * μ'))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hTK hc0) hinv
          (mul_nonneg (inv_nonneg.mpr (pow_pos (by linarith : (0:ℝ) < L0) s).le)
            (inv_nonneg.mpr (pow_pos hL1p r).le)) (by positivity)
    _ = (c * 2 ^ r) * (X ^ (-((s : ℝ) + r * μ')) * X ^ (κ / 4)) := by ring
    _ < X ^ (3 * κ / 4) * (X ^ (-((s : ℝ) + r * μ')) * X ^ (κ / 4)) :=
        mul_lt_mul_of_pos_right hc hz
    _ = _ := by ring

namespace Ctx

variable (ct : Ctx)

theorem claim_eq4_A_top (n : ct.active → ℤ) (r j0 : ℕ) (hr : r + j0 ≤ ct.d)
    (hz : ∀ j < j0, ct.claim_eq4_g n r j = 0) :
    ct.claim_eq4_A n r (ct.d - r - j0) =
      ct.claim_eq4_g n r j0 * ((ct.d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ) := by
  unfold claim_eq4_A
  rw [Finset.sum_eq_single j0]
  · rw [hasseDeriv_coeff]
    have : ct.d - r - j0 + (r + j0) = ct.d := by omega
    rw [this, Polynomial.leadingCoeff]
    unfold d
    push_cast
    ring
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hz j h, zero_mul]
    · rw [hasseDeriv_coeff]
      have : ct.P.coeff (ct.d - r - j0 + (r + j)) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by unfold d at *; omega)
      rw [this]; simp
  · intro h; exfalso; apply h; rw [Finset.mem_range]; omega

theorem claim_eq4_g_lower (hb : 2 ≤ ct.b) (n : ct.active → ℤ) (r j : ℕ) (Dm : ℤ)
    (hD : ∀ τ : ct.active, τ.1.1 = r → τ.1.2.1 = j → τ.1.2.2 ≤ Dm)
    (hne : ct.claim_eq4_g n r j ≠ 0) :
    (ct.b : ℝ) ^ (-Dm) ≤ |ct.claim_eq4_g n r j| := by
  have hb0 : (ct.b : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ ct.b := by exact_mod_cast hb
    linarith
  have hbpos : (0 : ℝ) < (ct.b : ℝ) ^ Dm := zpow_pos (by
    have : (2 : ℝ) ≤ ct.b := by exact_mod_cast hb
    linarith) _
  set N : ℤ := ∑ τ : ct.active, if τ.1.1 = r ∧ τ.1.2.1 = j then
    n τ * (ct.b : ℤ) ^ (Dm - τ.1.2.2).toNat else 0 with hN
  have hcast : ((ct.b : ℝ) ^ Dm) * ct.claim_eq4_g n r j = (N : ℝ) := by
    rw [hN, claim_eq4_g, Finset.mul_sum]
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

theorem claim_eq4_g_upper (hb : 2 ≤ ct.b) (n : ct.active → ℤ) (r j : ℕ) (Dl Nb : ℝ)
    (hD : ∀ τ : ct.active, τ.1.1 = r → τ.1.2.1 = j → Dl ≤ (τ.1.2.2 : ℝ))
    (hn : ∀ τ : ct.active, |(n τ : ℝ)| ≤ Nb) :
    |ct.claim_eq4_g n r j| ≤ ct.active.card * Nb * (ct.b : ℝ) ^ (-Dl) := by
  have hb1 : (1 : ℝ) ≤ ct.b := by
    have : (2 : ℝ) ≤ ct.b := by exact_mod_cast hb
    linarith
  unfold claim_eq4_g
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hc : ∀ τ : ct.active, |(if τ.1.1 = r ∧ τ.1.2.1 = j then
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

end Ctx

namespace Ctx

variable (ct : Ctx)

theorem claim_eq4_Xr_ge_one (hb : 2 ≤ ct.b) : 1 ≤ ct.Xr := by
  unfold Xr
  exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ ct.b))

theorem claim_eq4_Mset_nonempty (hb : 2 ≤ ct.b) : ct.Mset.Nonempty := by
  unfold Mset
  rw [Finset.nonempty_Icc]
  have hmu : 0 ≤ mu ct.d := by
    unfold mu lam; split_ifs <;> positivity
  have hy : 1 ≤ ct.Xr ^ mu ct.d := Real.one_le_rpow (ct.claim_eq4_Xr_ge_one hb) hmu
  apply Nat.le_floor
  have := Nat.ceil_lt_add_one (show 0 ≤ ct.Xr ^ mu ct.d by linarith)
  linarith

theorem claim_eq4_pair_box (n n' : ct.active → ℤ) :
    ∑ x ∈ range (4 * ct.Xn), ∑ m ∈ ct.Mset, ∑ m' ∈ ct.Mset,
        Spec.e (ct.claim_eq4_Phi n x m - ct.claim_eq4_Phi n' x m') =
      ∑ w ∈ Fintype.piFinset (fun i : Fin 3 =>
          Ico (![0, (⌈ct.Xr ^ mu ct.d⌉₊ : ℤ), (⌈ct.Xr ^ mu ct.d⌉₊ : ℤ)] i)
            (![0, (⌈ct.Xr ^ mu ct.d⌉₊ : ℤ), (⌈ct.Xr ^ mu ct.d⌉₊ : ℤ)] i +
              ((![4 * ct.Xn, ct.Mset.card, ct.Mset.card] i : ℕ) : ℤ))),
        Spec.e (∑ u ∈ Fintype.piFinset (fun _ : Fin 3 => range (ct.d + 1)),
          ct.claim_eq4_cc n n' u * ∏ i, (((w i : ℤ)) : ℝ) ^ (u i)) := by
  set F : (Fin 3 → ℤ) → ℂ := fun w => Spec.e (∑ u ∈ Fintype.piFinset (fun _ : Fin 3 => range (ct.d + 1)),
          ct.claim_eq4_cc n n' u * ∏ i, (((w i : ℤ)) : ℝ) ^ (u i)) with hF
  rw [claim_eq4_sum_pi3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have h1 : ∀ (x : ℕ) (m m' : ℕ), Spec.e (ct.claim_eq4_Phi n x m - ct.claim_eq4_Phi n' x m')
      = F ![(x : ℤ), (m : ℤ), (m' : ℤ)] := by
    intro x m m'
    rw [hF, ct.claim_eq4_pair_poly]
  simp_rw [h1]
  rw [claim_eq4_range_sum (4 * ct.Xn) (fun z => ∑ m ∈ ct.Mset, ∑ m' ∈ ct.Mset, F ![z, (m : ℤ), (m' : ℤ)])]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold Mset
  rw [claim_eq4_Icc_sum _ _ (fun y => ∑ m' ∈ Icc ⌈ct.Xr ^ mu ct.d⌉₊ ⌊2 * ct.Xr ^ mu ct.d⌋₊,
    F ![z, y, (m' : ℤ)])]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [claim_eq4_Icc_sum _ _ (fun y' => F ![z, y, y'])]

end Ctx

/-- the context at scale `ν` of a band family. -/
def claim_eq4_ct (b : ℕ) (P : ℤ[X]) (pr : Prm) (bands : ℕ → Bands) (ν : ℕ) : Ctx :=
  ⟨b, P, pr, ν, bands ν⟩

/-- separation of the active exponents from both ends: `κν ≤ D ≤ (s + rμ - κ)ν`. -/
def Ctx.claim_eq4_SepD (ct : Ctx) (κ : ℝ) : Prop :=
  ∀ τ ∈ ct.active, κ * ct.ν ≤ (τ.2.2 : ℝ) ∧
    (τ.2.2 : ℝ) ≤ ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d - κ) * ct.ν

/-! ## Slots near their normalized values -/

theorem claim_eq4_nfold_sum (E : Finset ℕ) (t : ℕ) (f : Fin t → ℕ) (hf : ∀ i, f i ∈ E) :
    ∑ i, f i ∈ nfold E t := by
  induction t with
  | zero => simp [nfold]
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    show _ ∈ nfold E t + E
    exact Finset.add_mem_add (ih (fun i => f i.castSucc) (fun i => hf _)) (hf _)

theorem Ctx.claim_eq4_slot_form (ct : Ctx) {τ : ℕ × ℕ × ℤ} (h : τ ∈ ct.slots) :
    2 ≤ τ.1 ∧ τ.1 + τ.2.1 ≤ ct.d ∧ ∃ hh < ct.H, ∃ is : Fin (τ.1 - 2) → ℕ, (∀ i, is i < ct.H) ∧
      τ.2.2 = (ct.bd.p hh : ℤ) - 2 * (ct.bd.a hh : ℤ) - ∑ i, (ct.bd.a (is i) : ℤ)
        - (τ.2.1 : ℤ) * ct.A := by
  unfold Ctx.slots at h
  rw [Finset.mem_biUnion] at h
  obtain ⟨rj, _, h⟩ := h
  split_ifs at h with hc
  · rw [Finset.mem_biUnion] at h
    obtain ⟨hh, hhH, h⟩ := h
    rw [Finset.mem_image] at h
    obtain ⟨is, his, rfl⟩ := h
    refine ⟨hc.1, hc.2, hh, Finset.mem_range.mp hhH, is, fun i => ?_, rfl⟩
    exact Finset.mem_range.mp (Fintype.mem_piFinset.mp his i)
  · simp at h

theorem Ctx.claim_eq4_slot_near (ct : Ctx) (hB : BandsOK ct.P ct.pr ct.ν ct.bd) (hν : 1 ≤ ct.ν)
    (ha0 : 0 ≤ ct.pr.a0) (hm : 1 ≤ ct.pr.m) (hd : 1 ≤ ct.d) {τ : ℕ × ℕ × ℤ} (hτ : τ ∈ ct.slots) :
    2 ≤ τ.1 ∧ τ.1 + τ.2.1 ≤ ct.d ∧ ∃ l : ℤ, 0 ≤ l ∧ l ≤ lmax ct.d ∧
      ∃ σ ∈ nfold (digitSet ct.pr.m ct.pr.E ct.pr.k) τ.1,
        (ct.ν : ℝ) * (2 * lam ct.d * l - τ.1 * ct.pr.a0 - 0.9 * τ.2.1
            - lam ct.d * σ / (ct.pr.m : ℝ) ^ ct.pr.k) ≤ τ.2.2 ∧
        (τ.2.2 : ℝ) ≤ (ct.ν : ℝ) * (2 * lam ct.d * l - τ.1 * ct.pr.a0 - 0.9 * τ.2.1
            - lam ct.d * σ / (ct.pr.m : ℝ) ^ ct.pr.k) + (ct.d + 1) := by
  obtain ⟨hr2, hrj, hh, hhH, is, his, hD⟩ := ct.claim_eq4_slot_form hτ
  refine ⟨hr2, hrj, ?_⟩
  obtain ⟨_, _, _, _, hall⟩ := hB
  obtain ⟨hlen1, _, htp, _, l, hl0, hll, e, he, e', he', hp, ha⟩ := hall hh hhH
  have hbd : ∀ i : Fin (τ.1 - 2), ∃ e ∈ digitSet ct.pr.m ct.pr.E ct.pr.k,
      ct.bd.a (is i) = ⌊(ct.pr.a0 + lam ct.P.natDegree * e / (ct.pr.m : ℝ) ^ ct.pr.k) * ct.ν⌋₊ := by
    intro i
    obtain ⟨_, _, _, _, _, _, _, e1, he1, _, _, _, ha1⟩ := hall (is i) (his i)
    exact ⟨e1, he1, ha1⟩
  choose E' hE'm hE'e using hbd
  refine ⟨l, hl0, hll, e' + e' + ∑ i, E' i, ?_, ?_⟩
  · have h1 := claim_eq4_nfold_sum (digitSet ct.pr.m ct.pr.E ct.pr.k) (τ.1 - 2) E' hE'm
    have h2 : ∑ i, E' i + e' ∈ nfold (digitSet ct.pr.m ct.pr.E ct.pr.k) (τ.1 - 2 + 1) :=
      Finset.add_mem_add h1 he'
    have h3 : ∑ i, E' i + e' + e' ∈ nfold (digitSet ct.pr.m ct.pr.E ct.pr.k) (τ.1 - 2 + 1 + 1) :=
      Finset.add_mem_add h2 he'
    have e3 : τ.1 - 2 + 1 + 1 = τ.1 := by omega
    rw [e3] at h3
    have e4 : e' + e' + ∑ i, E' i = ∑ i, E' i + e' + e' := by ring
    rw [e4]; exact h3
  -- real bounds
  set d := ct.d with hdd
  have hdP : ct.P.natDegree = d := rfl
  set lam' := lam d with hlam
  have hlam0 : 0 < lam' := by
    rw [hlam]; unfold lam; have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  set mk : ℝ := (ct.pr.m : ℝ) ^ ct.pr.k with hmk
  have hmk0 : 0 < mk := by
    rw [hmk]; have : (1 : ℝ) ≤ ct.pr.m := by exact_mod_cast hm
    positivity
  have hνR : (1 : ℝ) ≤ ct.ν := by exact_mod_cast hν
  -- the band h
  set u : ℝ := 2 * lam' * (l + ((e : ℝ) - e') / mk) * ct.ν with hu
  have hΔ : 0 < Dl ct.P.natDegree ct.pr := by
    unfold Dl; rw [hdP, ← hlam]; positivity
  have htop : 1 ≤ ct.bd.top hh := by
    have : (0 : ℝ) < (ct.bd.top hh : ℝ) - ct.bd.bot hh := lt_of_lt_of_le (by positivity) hlen1
    have : ct.bd.bot hh < ct.bd.top hh := by exact_mod_cast (by linarith : (ct.bd.bot hh : ℝ) < ct.bd.top hh)
    omega
  have hp1 : 1 ≤ ct.bd.p hh := le_trans htop htp
  have hpu : ct.bd.p hh = ⌈u⌉₊ := by rw [hp, hdP, ← hlam]
  have hu0 : 0 < u := by
    by_contra hneg
    push_neg at hneg
    have : ⌈u⌉₊ = 0 := Nat.ceil_eq_zero.mpr hneg
    omega
  have hpl : u ≤ (ct.bd.p hh : ℝ) := by rw [hpu]; exact Nat.le_ceil u
  have hpu' : (ct.bd.p hh : ℝ) < u + 1 := by rw [hpu]; exact Nat.ceil_lt_add_one hu0.le
  -- valuations
  set w : ℝ := (ct.pr.a0 + lam' * e / mk) * ct.ν with hw
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have haw : ct.bd.a hh = ⌊w⌋₊ := by rw [ha, hdP, ← hlam]
  have hal : (ct.bd.a hh : ℝ) ≤ w := by rw [haw]; exact Nat.floor_le hw0
  have hag : w - 1 < (ct.bd.a hh : ℝ) := by rw [haw]; exact Nat.sub_one_lt_floor w
  set wi : Fin (τ.1 - 2) → ℝ := fun i => (ct.pr.a0 + lam' * E' i / mk) * ct.ν with hwi
  have hwi0 : ∀ i, 0 ≤ wi i := fun i => by rw [hwi]; positivity
  have hai : ∀ i, ct.bd.a (is i) = ⌊wi i⌋₊ := fun i => by rw [hE'e i, hdP, ← hlam]
  have hail : ∀ i, (ct.bd.a (is i) : ℝ) ≤ wi i := fun i => by rw [hai i]; exact Nat.floor_le (hwi0 i)
  have haig : ∀ i, wi i - 1 < (ct.bd.a (is i) : ℝ) := fun i => by
    rw [hai i]; exact Nat.sub_one_lt_floor _
  -- A
  have hA : (ct.A : ℝ) ≤ 0.9 * ct.ν := by
    unfold Ctx.A Aex; exact Nat.floor_le (by positivity)
  have hA' : 0.9 * (ct.ν : ℝ) - 1 < ct.A := by
    unfold Ctx.A Aex; exact Nat.sub_one_lt_floor _
  -- the identity
  have hsumw : ∑ i, wi i = ((τ.1 - 2 : ℕ) : ℝ) * ct.pr.a0 * ct.ν +
      lam' * ct.ν / mk * ∑ i, (E' i : ℝ) := by
    have : ∀ i, wi i = ct.pr.a0 * ct.ν + lam' * ct.ν / mk * (E' i : ℝ) := fun i => by
      rw [hwi]; ring
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hr2R : ((τ.1 - 2 : ℕ) : ℝ) = (τ.1 : ℝ) - 2 := by
    rw [Nat.cast_sub hr2]; norm_num
  have hDR : (τ.2.2 : ℝ) = (ct.bd.p hh : ℝ) - 2 * (ct.bd.a hh : ℝ) - ∑ i, (ct.bd.a (is i) : ℝ)
      - (τ.2.1 : ℝ) * (ct.A : ℝ) := by
    rw [hD]; push_cast; ring
  have hid : (ct.ν : ℝ) * (2 * lam' * l - τ.1 * ct.pr.a0 - 0.9 * τ.2.1
      - lam' * ((e' + e' + ∑ i, E' i : ℕ) : ℝ) / mk)
      = u - 2 * w - ∑ i, wi i - (τ.2.1 : ℝ) * (0.9 * ct.ν) := by
    rw [hsumw, hr2R, hu, hw]
    push_cast
    field_simp
    ring
  have hs1 : 0 ≤ ∑ i, (wi i - ct.bd.a (is i)) :=
    Finset.sum_nonneg fun i _ => by linarith [hail i]
  have hs2 : ∑ i, (wi i - ct.bd.a (is i)) ≤ ((τ.1 - 2 : ℕ) : ℝ) := by
    calc ∑ i, (wi i - ct.bd.a (is i)) ≤ ∑ _i : Fin (τ.1 - 2), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by linarith [haig i]
      _ = ((τ.1 - 2 : ℕ) : ℝ) := by simp
  rw [Finset.sum_sub_distrib] at hs1 hs2
  have hj0 : (0 : ℝ) ≤ τ.2.1 := Nat.cast_nonneg _
  have hjA1 : 0 ≤ (τ.2.1 : ℝ) * (0.9 * ct.ν - ct.A) := mul_nonneg hj0 (by linarith)
  have hjA2 : (τ.2.1 : ℝ) * (0.9 * ct.ν - ct.A) ≤ τ.2.1 := by
    have := mul_le_mul_of_nonneg_left (show 0.9 * (ct.ν : ℝ) - ct.A ≤ 1 by linarith) hj0
    linarith
  have hrjR : (τ.1 : ℝ) + τ.2.1 ≤ d := by exact_mod_cast hrj
  have hjA : (τ.2.1 : ℝ) * (0.9 * ct.ν) - τ.2.1 * ct.A = τ.2.1 * (0.9 * ct.ν - ct.A) := by ring
  rw [hid, hDR]
  constructor
  · linarith
  · linarith

/-- SUB-LEMMA (INT §2 last ¶ + §4 ¶1): the rounded exponents (2) inherit the two-sided
separation `c0` of their normalized values, up to `O(1/ν)`. -/
theorem claim_eq4_sepD (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (pr : Prm)
    (hE : HaightOK P.natDegree pr.m pr.E) (ha1 : lam P.natDegree ≤ pr.a0)
    (ha2 : pr.a0 ≤ 2 * lam P.natDegree) (c0 : ℝ) (hc0 : 0 < c0) (l' : ℕ)
    (hs : SepOK P.natDegree pr.m pr.E pr.a0 c0 l') (hl : l' ≤ pr.k) (hk : 1 ≤ pr.k)
    (ν1 : ℕ) (bands : ℕ → Bands) (hbands : ∀ ν, ν1 ≤ ν → BandsOK P pr ν (bands ν)) :
    ∃ ν2 : ℕ, ∀ ν, ν2 ≤ ν → (claim_eq4_ct b P pr bands ν).claim_eq4_SepD (c0 / 2) := by
  have hd3 : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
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
  change 0 < τ.2.2 ∧ (τ.2.2 : ℝ) < ((P.natDegree : ℝ) - τ.1 - τ.2.1 + τ.1 * mu P.natDegree) * ν at hact
  change c0 / 2 * ν ≤ (τ.2.2 : ℝ) ∧
    (τ.2.2 : ℝ) ≤ ((P.natDegree : ℝ) - τ.1 - τ.2.1 + τ.1 * mu P.natDegree - c0 / 2) * ν
  set Q : ℝ := (P.natDegree : ℝ) - τ.1 - τ.2.1 + τ.1 * mu P.natDegree with hQ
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
theorem claim_eq4_count (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (m : ℕ)
    (E : Finset ℕ) (hE : HaightOK P.natDegree m E) (a0 : ℝ) (ha1 : lam P.natDegree ≤ a0)
    (ha2 : a0 ≤ 2 * lam P.natDegree) (CP : ℕ) :
    ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ k : ℕ, 1 ≤ k → ∀ η1 χ : ℝ, ∀ ν1 : ℕ, ∀ bands : ℕ → Bands,
      (∀ ν, ν1 ≤ ν → BandsOK P ⟨m, E, a0, k, CP, η1, χ⟩ ν (bands ν)) →
      ∃ ν2 : ℕ, ∀ ν, ν2 ≤ ν →
        ∑ τ ∈ (claim_eq4_ct b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν).active,
          10 * ((τ.1 : ℝ) + τ.2.1) * (claim_eq4_ct b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν).Δ
          ≤ Cρ * (1 / 10 : ℝ) ^ k := by
  set d := P.natDegree with hdd
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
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
  have hcardA : (ct.active.card : ℝ) ≤ T.card := by
    have : ct.active.card ≤ T.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans
        ((Finset.card_le_card hsub).trans Finset.card_image_le)
    exact_mod_cast this
  have hΔ : ct.Δ = 2 * lam d / mk := rfl
  have hterm : ∀ τ ∈ ct.active, 10 * ((τ.1 : ℝ) + τ.2.1) * ct.Δ ≤ 10 * d * (2 * lam d / mk) := by
    intro τ hτ
    have := (ct.claim_eq4_mem_active hτ).2
    have h : (τ.1 : ℝ) + τ.2.1 ≤ d := by exact_mod_cast this
    rw [hΔ]
    have : 0 ≤ 2 * lam d / mk := by positivity
    nlinarith
  calc ∑ τ ∈ ct.active, 10 * ((τ.1 : ℝ) + τ.2.1) * ct.Δ
      ≤ ∑ τ ∈ ct.active, 10 * (d : ℝ) * (2 * lam d / mk) := Finset.sum_le_sum hterm
    _ = (ct.active.card : ℝ) * (10 * d * (2 * lam d / mk)) := by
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
theorem Ctx.claim_eq4_mode_ct (ct : Ctx) (hbc : 2 ≤ ct.b) (hdc : 3 ≤ ct.d) (hlead : 0 < ct.P.leadingCoeff)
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
    (A : ℕ) (hcardA : ct.active.card ≤ A) (hsep : ct.claim_eq4_SepD κ)
    (ha : 2 ≤ ct.Xr ^ (min κ (mu ct.d) / 4 / K))
    (hb' : 2 * C0 + 3 ≤ ct.Xr ^ (3 * mu ct.d / 4))
    (hc' : 2 * C0 * A * (2 ^ ct.d * (ct.P.leadingCoeff : ℝ)) + 1 ≤ ct.Xr ^ (κ / 2))
    (hd' : C0 * 2 ^ ct.d + 1 ≤ ct.Xr ^ (3 * κ / 4))
    (n : ct.active → ℤ) (hn : n ∈ ct.claim_eq4_box ⌊ct.Xr ^ (κ / 4)⌋₊) (hnz : ¬ ct.zeroMode n)
    (n' : ct.active → ℤ) :
    ‖((range (4 * ct.Xn)).card : ℂ)⁻¹ * ((ct.Mset.card : ℂ) ^ 2)⁻¹ *
        ∑ x ∈ range (4 * ct.Xn), ∑ m ∈ ct.Mset, ∑ m' ∈ ct.Mset,
          Spec.e (ct.claim_eq4_Phi n x m - ct.claim_eq4_Phi n' x m')‖
      ≤ ct.Xr ^ (-(min κ (mu ct.d) / 4 / K)) := by
  set d := ct.d with hdd
  have hd3' : 3 ≤ d := hdc
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd3'
  have hμ : 0 < mu d := by unfold mu lam; split_ifs <;> positivity
  have hμ1 : mu d ≤ 1 := by
    unfold mu lam; split_ifs
    · norm_num
    · rw [div_le_one (by positivity)]; nlinarith
  set m4 : ℝ := min κ (mu d) / 4 with hm4
  have hm40 : 0 < m4 := by positivity
  have hm4κ : m4 ≤ κ / 4 := by rw [hm4]; linarith [min_le_left κ (mu d)]
  have hm4μ : m4 ≤ mu d / 4 := by rw [hm4]; linarith [min_le_right κ (mu d)]
  have hlead' : (0 : ℝ) < (ct.P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  set Bd : ℝ := 2 ^ d * (ct.P.leadingCoeff : ℝ) with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  set X := ct.Xr with hXdef
  have hXb : X = (ct.b : ℝ) ^ ct.ν := rfl
  have hX1 : 1 ≤ X := ct.claim_eq4_Xr_ge_one hbc
  have hX0 : 0 < X := by linarith
  -- choose the monomial
  have hnz' : ∃ r j, ct.claim_eq4_g n r j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hnz (fun r j => hcon r j)
  obtain ⟨r, j, hrj⟩ := hnz'
  have hex : ∃ j, ct.claim_eq4_g n r j ≠ 0 := ⟨j, hrj⟩
  set j0 := Nat.find hex with hj0def
  have hj0 : ct.claim_eq4_g n r j0 ≠ 0 := Nat.find_spec hex
  have hmin : ∀ j < j0, ct.claim_eq4_g n r j = 0 := fun j hj => not_not.mp (Nat.find_min hex hj)
  obtain ⟨τ0, _, hτ0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj0
  have hc0 : τ0.1.1 = r ∧ τ0.1.2.1 = j0 := by
    by_contra h; exact hτ0 (if_neg h)
  have hmem := ct.claim_eq4_mem_active τ0.2
  rw [hc0.1, hc0.2] at hmem
  have hr2 : 2 ≤ r := hmem.1
  have hrj0 : r + j0 ≤ d := hmem.2
  set s := d - r - j0 with hs
  have hsR : (s : ℝ) = (d : ℝ) - r - j0 := by
    rw [hs, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  -- the coefficient
  set θ := ct.claim_eq4_A n r s with hθ
  have hθe : θ = ct.claim_eq4_g n r j0 * ((d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ) :=
    ct.claim_eq4_A_top n r j0 hrj0 hmin
  have hch1 : (1 : ℝ) ≤ ((d.choose (r + j0) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hrj0).ne'
  have hch2 : ((d.choose (r + j0) : ℕ) : ℝ) ≤ 2 ^ d := by
    exact_mod_cast Nat.choose_le_two_pow d (r + j0)
  have hlead1 : (1 : ℝ) ≤ (ct.P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  -- lower bound for |g|
  set Dm : ℤ := ⌊((s : ℝ) + r * mu d - κ) * ct.ν⌋ with hDm
  have hDle : ∀ τ : ct.active, τ.1.1 = r → τ.1.2.1 = j0 → τ.1.2.2 ≤ Dm := by
    intro τ h1 h2
    have := (hsep τ.1 τ.2).2
    rw [h1, h2] at this
    apply Int.le_floor.mpr
    have e : ((ct.d : ℝ) - r - j0 + r * mu ct.d - κ) = ((s : ℝ) + r * mu d - κ) := by
      rw [hsR]
    rw [e] at this
    exact_mod_cast this
  have hglow := ct.claim_eq4_g_lower hbc n r j0 Dm hDle hj0
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hbDm : X ^ (-((s : ℝ) + r * mu d - κ)) ≤ (ct.b : ℝ) ^ (-Dm) := by
    rw [hXb, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0:ℝ) ≤ ct.b), ← Real.rpow_intCast]
    apply Real.rpow_le_rpow_of_exponent_le hb1
    have := Int.floor_le (((s : ℝ) + r * mu d - κ) * ct.ν)
    push_cast
    linarith
  have hθlow : X ^ (-((s : ℝ) + r * mu d - κ)) ≤ |θ| := by
    rw [hθe, abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < ((d.choose (r + j0) : ℕ) : ℝ)),
      abs_of_pos hlead']
    calc X ^ (-((s : ℝ) + r * mu d - κ)) ≤ |ct.claim_eq4_g n r j0| := hbDm.trans hglow
      _ ≤ |ct.claim_eq4_g n r j0| * ((d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ) := by
        have h := abs_nonneg (ct.claim_eq4_g n r j0)
        nlinarith [mul_le_mul hch1 hlead1 zero_le_one (by linarith)]
  -- upper bound for |g|
  set N := ⌊X ^ (κ / 4)⌋₊ with hN
  have hnb : ∀ τ : ct.active, |(n τ : ℝ)| ≤ X ^ (κ / 4) := by
    intro τ
    have h := (Fintype.mem_piFinset.mp hn) τ
    rw [Finset.mem_Icc] at h
    have h' : |n τ| ≤ (N : ℤ) := abs_le.mpr ⟨h.1, h.2⟩
    have h'' : |(n τ : ℝ)| ≤ (N : ℝ) := by exact_mod_cast h'
    exact h''.trans (Nat.floor_le (Real.rpow_nonneg hX0.le _))
  have hgup := ct.claim_eq4_g_upper hbc n r j0 (κ * ct.ν) (X ^ (κ / 4))
    (fun τ h1 h2 => (hsep τ.1 τ.2).1) hnb
  have hbκ : (ct.b : ℝ) ^ (-(κ * ct.ν)) = X ^ (-κ) := by
    rw [hXb, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0:ℝ) ≤ ct.b)]; ring_nf
  rw [hbκ] at hgup
  have hcardR : (ct.active.card : ℝ) ≤ A := by exact_mod_cast hcardA
  have hθup : |θ| ≤ A * X ^ (κ / 4) * X ^ (-κ) * Bd := by
    rw [hθe, abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < ((d.choose (r + j0) : ℕ) : ℝ)),
      abs_of_pos hlead', hBd]
    have h1 : |ct.claim_eq4_g n r j0| ≤ A * X ^ (κ / 4) * X ^ (-κ) :=
      hgup.trans (by gcongr)
    have h0 := abs_nonneg (ct.claim_eq4_g n r j0)
    calc |ct.claim_eq4_g n r j0| * ((d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ)
        ≤ (A * X ^ (κ / 4) * X ^ (-κ)) * 2 ^ d * (ct.P.leadingCoeff : ℝ) := by gcongr
      _ = _ := by ring
  -- the box data
  set y := X ^ mu d with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hX1 hμ.le
  have hyb : 2 * C0 + 3 ≤ X ^ (3 * mu d / 4) := hb'
  have hy34 : X ^ (3 * mu d / 4) ≤ y := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  set L1 := ct.Mset.card with hL1
  have hL1y' : y - 1 ≤ (L1 : ℝ) := by
    rw [hL1]
    unfold Ctx.Mset
    rw [Nat.card_Icc]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ ct.Xr ^ mu ct.d by positivity)
    have hfloor := Nat.lt_floor_add_one (2 * ct.Xr ^ mu ct.d)
    have hle : ⌈ct.Xr ^ mu ct.d⌉₊ ≤ ⌊2 * ct.Xr ^ mu ct.d⌋₊ + 1 := by
      have := ct.claim_eq4_Mset_nonempty hbc
      unfold Ctx.Mset at this
      rw [Finset.nonempty_Icc] at this; omega
    rw [Nat.cast_sub hle]
    push_cast
    have : ct.Xr ^ mu ct.d = y := rfl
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
  have hXm4 : X ^ m4 ≤ X ^ (mu d / 4) := Real.rpow_le_rpow_of_exponent_le hX1 hm4μ
  have hCTy : C0 * T ^ K ≤ y / 2 := by
    rw [hTK]
    have e : y = X ^ (mu d / 4) * X ^ (3 * mu d / 4) := by
      rw [hy, ← Real.rpow_add hX0]; ring_nf
    have hq : 0 ≤ X ^ (mu d / 4) := Real.rpow_nonneg hX0.le _
    nlinarith
  have hyX : y ≤ X := by
    calc y = X ^ mu d := rfl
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
  set S := ∑ x ∈ range (4 * ct.Xn), ∑ m ∈ ct.Mset, ∑ m' ∈ ct.Mset,
        Spec.e (ct.claim_eq4_Phi n x m - ct.claim_eq4_Phi n' x m') with hSdef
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
  rw [hSdef, ct.claim_eq4_pair_box n n'] at hS
  have hv : ∀ i, (![s, r, 0] : Fin 3 → ℕ) i ≤ d := by
    intro i; fin_cases i <;> simp <;> omega
  have hv0 : (![s, r, 0] : Fin 3 → ℕ) ≠ 0 := by
    intro h
    have := congrFun h 1
    simp at this; omega
  obtain ⟨q, hq1, hqb, hqd⟩ := IB ![4 * ct.Xn, L1, L1]
    ![0, (p0 : ℤ), (p0 : ℤ)] T (ct.claim_eq4_cc n n') hT2
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> simp <;> first | positivity | linarith | exact hp0L')
    hS ![s, r, 0] hv hv0
  have hccv : ct.claim_eq4_cc n n' ![s, r, 0] = θ := by
    unfold Ctx.claim_eq4_cc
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
  have hnum := claim_eq4_numeric X ((4 * ct.Xn : ℕ) : ℝ) (L1 : ℝ) C0 κ (mu d) (T ^ K) s r hX1 hXn
    hL1y hC0.le (by
      have h2r : (2 : ℝ) ^ r ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
      have := hd'
      nlinarith [hC0.le])
    (by rw [hTK]; exact Real.rpow_le_rpow_of_exponent_le hX1 hm4κ)
    (by rw [hTK]; positivity)
  have : X ^ (-((s : ℝ) + r * mu d - κ)) ≤ C0 * T ^ K * ((((4 * ct.Xn : ℕ) : ℝ) ^ s)⁻¹ * ((L1 : ℝ) ^ r)⁻¹) := by
    calc X ^ (-((s : ℝ) + r * mu d - κ)) ≤ |θ| := hθlow
      _ ≤ |(q : ℝ) * θ| := hθq
      _ ≤ _ := hqd2
  linarith

/-- SUB-LEMMA (INT §4 ¶2, the mode estimate via (3) = `H4.inverse_box` on the 3-dimensional box
`(x, M, M')`): a pair of modes in the truncated box, the first nonconstant, has a fixed power
saving; the saving `κ'` depends only on `κ` (and `b, P`), not on `k`. -/
theorem claim_eq4_mode (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (κ : ℝ) (hκ : 0 < κ) :
    ∃ κ' : ℝ, 0 < κ' ∧ ∀ (pr : Prm) (bands : ℕ → Bands) (A ν1 : ℕ),
      (∀ ν, ν1 ≤ ν → (claim_eq4_ct b P pr bands ν).active.card ≤ A ∧
        (claim_eq4_ct b P pr bands ν).claim_eq4_SepD κ) →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ n ∈ (claim_eq4_ct b P pr bands ν).claim_eq4_box
            ⌊(claim_eq4_ct b P pr bands ν).Xr ^ (κ / 4)⌋₊,
          ¬ (claim_eq4_ct b P pr bands ν).zeroMode n → ∀ n' : _ → ℤ,
          ‖((range (4 * (claim_eq4_ct b P pr bands ν).Xn)).card : ℂ)⁻¹ *
            (((claim_eq4_ct b P pr bands ν).Mset.card : ℂ) ^ 2)⁻¹ *
            ∑ x ∈ range (4 * (claim_eq4_ct b P pr bands ν).Xn),
              ∑ m ∈ (claim_eq4_ct b P pr bands ν).Mset, ∑ m' ∈ (claim_eq4_ct b P pr bands ν).Mset,
                Spec.e ((claim_eq4_ct b P pr bands ν).claim_eq4_Phi n x m -
                  (claim_eq4_ct b P pr bands ν).claim_eq4_Phi n' x m')‖
            ≤ (claim_eq4_ct b P pr bands ν).Xr ^ (-κ') := by
  obtain ⟨C0, K, hC0, hK, IB⟩ := inverse_box 3 P.natDegree 2 (by norm_num)
  refine ⟨min κ (mu P.natDegree) / 4 / K, by
    have : 0 < mu P.natDegree := by
      have hd3 : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
      unfold mu lam; split_ifs <;> positivity
    positivity, ?_⟩
  intro pr bands A ν1 hyp
  have hlead' : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  have hμ : 0 < mu P.natDegree := by
    have hd3 : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
    unfold mu lam; split_ifs <;> positivity
  obtain ⟨νa, ha⟩ := claim_eq4_eventually_large b hb (min κ (mu P.natDegree) / 4 / K) 2 (by positivity)
  obtain ⟨νb, hb'⟩ := claim_eq4_eventually_large b hb (3 * mu P.natDegree / 4) (2 * C0 + 3) (by positivity)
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
  exact Ctx.claim_eq4_mode_ct (claim_eq4_ct b P pr bands ν) hb hd hlead κ hκ C0 K hC0 hK IB A hcardA hsep
    (ha ν hνa) (hb' ν hνb) (hc' ν hνc) (hd' ν hνd) n hn hnz n'

/-! ### per-context bounds used in the assembly -/

theorem claim_eq4_pair_reduce {ξ μ' : Type*} (X : Finset ξ) (M : Finset μ') (f g : ξ → μ' → ℝ) :
    ‖(X.card : ℂ)⁻¹ * ((M.card : ℂ) ^ 2)⁻¹ * ∑ x ∈ X, ∑ m ∈ M, ∑ m' ∈ M,
        Spec.e (f x m - g x m')‖
      ≤ (X.card : ℝ)⁻¹ * ∑ x ∈ X, ‖(M.card : ℂ)⁻¹ * ∑ m ∈ M, Spec.e (f x m)‖ := by
  have hin : ∀ x, ∑ m ∈ M, ∑ m' ∈ M, Spec.e (f x m - g x m')
      = (∑ m ∈ M, Spec.e (f x m)) * ∑ m' ∈ M, (starRingEnd ℂ) (Spec.e (g x m')) := by
    intro x
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
    rw [e_sub_aux]
  have hn : ∀ x, ‖∑ m' ∈ M, (starRingEnd ℂ) (Spec.e (g x m'))‖ ≤ M.card := by
    intro x
    refine (norm_sum_le _ _).trans ?_
    simp only [Complex.norm_conj, CA.norm_e, Finset.sum_const, nsmul_eq_mul, mul_one, le_refl]
  rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, Complex.norm_natCast,
    Complex.norm_natCast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [hin, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos M.card with h0 | hpos
  · simp [h0]
  · have hp : (0 : ℝ) < M.card := by exact_mod_cast hpos
    calc ((M.card : ℝ) ^ 2)⁻¹ * (‖∑ m ∈ M, Spec.e (f x m)‖ *
          ‖∑ m' ∈ M, (starRingEnd ℂ) (Spec.e (g x m'))‖)
        ≤ ((M.card : ℝ) ^ 2)⁻¹ * (‖∑ m ∈ M, Spec.e (f x m)‖ * M.card) := by
          gcongr; exact hn x
      _ = (M.card : ℝ)⁻¹ * ‖∑ m ∈ M, Spec.e (f x m)‖ := by
          field_simp

theorem claim_eq4_final_arith (Y mass ε β C A N1 ρ0 ζ κ' c1 : ℝ) (hY : 1 ≤ Y)
    (hm0 : 0 ≤ mass) (hm : mass ≤ Y ^ ρ0) (hε0 : 0 ≤ ε) (hε : ε ≤ A * mass ^ 3 / N1)
    (hA : 0 ≤ A) (hN : Y ^ ζ ≤ N1) (hC : 0 ≤ C) (hβ : β = C * Y ^ (-κ'))
    (h1 : 2 * ρ0 - κ' ≤ -c1) (h2 : 3 * ρ0 - ζ ≤ -c1 / 2) :
    2 * mass ^ 2 * β + 8 * ε ^ 2 ≤ (2 * C + 8 * A ^ 2) * Y ^ (-c1) := by
  have hY0 : 0 < Y := by linarith
  have hYz : 0 < Y ^ ζ := Real.rpow_pos_of_pos hY0 _
  have hN0 : 0 < N1 := lt_of_lt_of_le hYz hN
  have hm2 : mass ^ 2 ≤ Y ^ (2 * ρ0) := by
    rw [show 2 * ρ0 = ρ0 + ρ0 by ring, Real.rpow_add hY0, sq]
    exact mul_le_mul hm hm hm0 (Real.rpow_nonneg hY0.le _)
  have hm3 : mass ^ 3 ≤ Y ^ (3 * ρ0) := by
    rw [show 3 * ρ0 = ρ0 + ρ0 + ρ0 by ring, Real.rpow_add hY0, Real.rpow_add hY0, pow_three]
    have := Real.rpow_nonneg hY0.le ρ0
    calc mass * (mass * mass) ≤ Y ^ ρ0 * (Y ^ ρ0 * Y ^ ρ0) := by gcongr
      _ = _ := by ring
  have t1 : mass ^ 2 * β ≤ C * Y ^ (-c1) := by
    rw [hβ]
    calc mass ^ 2 * (C * Y ^ (-κ')) ≤ Y ^ (2 * ρ0) * (C * Y ^ (-κ')) :=
          mul_le_mul_of_nonneg_right hm2 (mul_nonneg hC (Real.rpow_nonneg hY0.le _))
      _ = C * Y ^ (2 * ρ0 - κ') := by
          rw [sub_eq_add_neg, Real.rpow_add hY0]; ring
      _ ≤ C * Y ^ (-c1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY h1) hC
  have t2 : ε ≤ A * Y ^ (-c1 / 2) := by
    calc ε ≤ A * mass ^ 3 / N1 := hε
      _ ≤ A * Y ^ (3 * ρ0) / Y ^ ζ := by
          apply div_le_div₀ (mul_nonneg hA (Real.rpow_nonneg hY0.le _))
            (mul_le_mul_of_nonneg_left hm3 hA) hYz hN
      _ = A * Y ^ (3 * ρ0 - ζ) := by rw [Real.rpow_sub hY0]; ring
      _ ≤ A * Y ^ (-c1 / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY h2) hA
  have t3 : ε ^ 2 ≤ A ^ 2 * Y ^ (-c1) := by
    have h := pow_le_pow_left₀ hε0 t2 2
    have e : (A * Y ^ (-c1 / 2)) ^ 2 = A ^ 2 * Y ^ (-c1) := by
      rw [mul_pow, sq (Y ^ (-c1 / 2)), ← Real.rpow_add hY0]; ring_nf
    rw [e] at h; exact h
  nlinarith [t1, t3]

theorem claim_eq4_invsq_half (N : ℕ) (W : Finset ℤ) (φ : ℤ → ℤ)
    (hinj : ∀ x ∈ W, ∀ y ∈ W, φ x = φ y → x = y) (hN : ∀ z ∈ W, (N : ℤ) < φ z)
    (hsq : ∀ z ∈ W, (φ z) ^ 2 = z ^ 2) :
    ∑ z ∈ W, ((z : ℝ) ^ 2)⁻¹ ≤ 2 / ((N : ℝ) + 1) := by
  have hnn : ∀ z ∈ W, 0 ≤ φ z := fun z hz => le_trans (by positivity) (hN z hz).le
  have e1 : ∑ z ∈ W, ((z : ℝ) ^ 2)⁻¹ = ∑ z ∈ W, ((((φ z).toNat : ℕ) : ℝ) ^ 2)⁻¹ := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have h1 : (((φ z).toNat : ℕ) : ℝ) = ((φ z : ℤ) : ℝ) := by
      have := Int.toNat_of_nonneg (hnn z hz)
      exact_mod_cast this
    rw [h1]
    have h2 : ((φ z : ℤ) : ℝ) ^ 2 = ((z : ℤ) : ℝ) ^ 2 := by exact_mod_cast hsq z hz
    rw [h2]
  rw [e1, ← Finset.sum_image (f := fun i : ℕ => ((i : ℝ) ^ 2)⁻¹)
    (g := fun z => (φ z).toNat) (fun x hx y hy hxy => by
      apply hinj x hx y hy
      have := congrArg (fun t : ℕ => (t : ℤ)) hxy
      simpa [Int.toNat_of_nonneg (hnn x hx), Int.toNat_of_nonneg (hnn y hy)] using this)]
  set I := W.image (fun z => (φ z).toNat)
  have hsub : I ⊆ Ioo N (I.sup id + 1) := by
    intro i hi
    rw [Finset.mem_Ioo]
    refine ⟨?_, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    have := hN z hz
    omega
  calc ∑ i ∈ I, ((i : ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Ioo N (I.sup id + 1), ((i : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ ≤ 2 / ((N : ℝ) + 1) := sum_Ioo_inv_sq_le N _

theorem claim_eq4_invsq (N : ℕ) (V : Finset ℤ) (hV : ∀ z ∈ V, (N : ℤ) < |z|) :
    ∑ z ∈ V, ((z : ℝ) ^ 2)⁻¹ ≤ 4 / ((N : ℝ) + 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not V (fun z => 0 < z)]
  have h1 := claim_eq4_invsq_half N (V.filter (fun z => 0 < z)) id (fun x _ y _ h => h)
    (fun z hz => by
      have h := Finset.mem_filter.mp hz
      have := hV z h.1; rw [abs_of_pos h.2] at this; exact this)
    (fun z _ => rfl)
  have h2 := claim_eq4_invsq_half N (V.filter (fun z => ¬ 0 < z)) (fun z => -z)
    (fun x _ y _ h => by simpa using h)
    (fun z hz => by
      have h := Finset.mem_filter.mp hz
      have := hV z h.1; rw [abs_of_nonpos (not_lt.mp h.2)] at this; exact this)
    (fun z _ => by ring)
  have : (4 : ℝ) / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) + 2 / ((N : ℝ) + 1) := by ring
  rw [this]
  exact add_le_add h1 h2

theorem claim_eq4_tail_mass (σ : ℝ) (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) (N : ℕ) :
    σ⁻¹ - ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff σ z ≤ 4 / (Real.pi ^ 2 * σ ^ 2 * ((N : ℝ) + 1)) := by
  set s := Icc (-(N : ℤ)) N
  have h2' : HasSum (fun x : {x // x ∉ s} => ptentCoeff σ x)
      (σ⁻¹ - ∑ z ∈ s, ptentCoeff σ z) :=
    (Finset.hasSum_compl_iff (f := fun z : ℤ => ptentCoeff σ z) s).mpr
      (by rw [sub_add_cancel]; exact ptent_mass σ hσ hσ')
  rw [← h2'.tsum_eq]
  refine Real.tsum_le_of_sum_le (fun x => ptentCoeff_nonneg _ _) fun u => ?_
  have hz : ∀ x : {x // x ∉ s}, (N : ℤ) < |(x : ℤ)| := by
    intro x
    have := x.2
    simp only [s, Finset.mem_Icc, not_and_or, not_le] at this
    rcases this with h | h
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; exact h
  have hpi : 0 < Real.pi ^ 2 * σ ^ 2 := by positivity
  calc ∑ x ∈ u, ptentCoeff σ x ≤ ∑ x ∈ u, (1 / (Real.pi ^ 2 * σ ^ 2)) * (((x : ℤ) : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hx0 : (x : ℤ) ≠ 0 := by
          have := hz x; intro h; rw [h, abs_zero] at this; omega
        refine (ptentCoeff_le σ hσ x hx0).trans (le_of_eq ?_)
        field_simp
    _ = (1 / (Real.pi ^ 2 * σ ^ 2)) * ∑ z ∈ u.map (Function.Embedding.subtype _), ((z : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_map, Finset.mul_sum]; rfl
    _ ≤ (1 / (Real.pi ^ 2 * σ ^ 2)) * (4 / ((N : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply claim_eq4_invsq
        intro z hzm
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hzm
        exact hz x
    _ = 4 / (Real.pi ^ 2 * σ ^ 2 * ((N : ℝ) + 1)) := by field_simp

theorem claim_eq4_prod_sub {ι : Type*} (S : Finset ι) (m s : ι → ℝ) (hm : ∀ i ∈ S, 1 ≤ m i)
    (hs0 : ∀ i ∈ S, 0 ≤ s i) (hsm : ∀ i ∈ S, s i ≤ m i) :
    ∏ i ∈ S, m i - ∏ i ∈ S, s i ≤ (∑ i ∈ S, (m i - s i)) * ∏ i ∈ S, m i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj]
    have ih' := ih (fun i hi => hm i (mem_insert_of_mem hi)) (fun i hi => hs0 i (mem_insert_of_mem hi))
      (fun i hi => hsm i (mem_insert_of_mem hi))
    have hPm : 0 ≤ ∏ i ∈ S, m i := Finset.prod_nonneg fun i hi => by
      linarith [hm i (mem_insert_of_mem hi)]
    have hPs : 0 ≤ ∏ i ∈ S, s i := Finset.prod_nonneg fun i hi => hs0 i (mem_insert_of_mem hi)
    have hPsm : ∏ i ∈ S, s i ≤ ∏ i ∈ S, m i := Finset.prod_le_prod₀
      (fun i hi => hs0 i (mem_insert_of_mem hi)) (fun i hi => hsm i (mem_insert_of_mem hi))
    have hT : 0 ≤ ∑ i ∈ S, (m i - s i) := Finset.sum_nonneg fun i hi => by
      linarith [hsm i (mem_insert_of_mem hi)]
    have hmj := hm j (mem_insert_self j S)
    have hsj := hs0 j (mem_insert_self j S)
    have hsmj := hsm j (mem_insert_self j S)
    set Pm := ∏ i ∈ S, m i
    set Ps := ∏ i ∈ S, s i
    set T := ∑ i ∈ S, (m i - s i)
    have e : m j * Pm - s j * Ps = (m j - s j) * Pm + s j * (Pm - Ps) := by ring
    rw [e]
    have a1 : (m j - s j) * Pm ≤ (m j - s j) * (m j * Pm) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hPm hmj) (by linarith)
    have a2 : s j * (Pm - Ps) ≤ m j * (T * Pm) :=
      mul_le_mul hsmj ih' (by linarith) (by linarith)
    nlinarith

namespace Ctx

variable (ct : Ctx)

theorem claim_eq4_mass_le (hb : 2 ≤ ct.b) (w : ℝ) (hw : 1 ≤ w) :
    ct.claim_eq4_mass w ≤ ct.Xr ^ (∑ τ ∈ ct.active, 10 * ((τ.1 : ℝ) + τ.2.1) * ct.Δ) := by
  have hX0 : 0 < ct.Xr := lt_of_lt_of_le one_pos (ct.claim_eq4_Xr_ge_one hb)
  rw [Real.rpow_sum_of_pos hX0, ← Finset.prod_coe_sort ct.active]
  unfold claim_eq4_mass
  apply Finset.prod_le_prod₀
  · intro τ _
    exact (inv_pos.mpr (mul_pos (by linarith) (ct.claim_eq4_sig_pos hb τ.1))).le
  · intro τ _
    have hs := ct.claim_eq4_sig_pos hb τ.1
    calc (w * ct.sig τ.1)⁻¹ ≤ (ct.sig τ.1)⁻¹ :=
          inv_anti₀ hs (le_mul_of_one_le_left hs.le hw)
      _ = _ := by
          unfold sig
          rw [Real.rpow_neg hX0.le, inv_inv]

/-- SUB-LEMMA (tail of the truncation, `O(σ^{-2}/N)` per tent): the lost mass is at most
`|active| · mass³ / (N + 1)`. -/
theorem claim_eq4_eps_le (hb : 2 ≤ ct.b) (w : ℝ) (hw : 1 ≤ w)
    (hσ : ∀ τ : ct.active, w * ct.sig τ.1 ≤ 1 / 2) (N : ℕ) :
    ct.claim_eq4_mass w - ct.claim_eq4_tmass w N
      ≤ ct.active.card * ct.claim_eq4_mass w ^ 3 / ((N : ℝ) + 1) := by
  have hpos : ∀ τ : ct.active, 0 < w * ct.sig τ.1 :=
    fun τ => mul_pos (by linarith) (ct.claim_eq4_sig_pos hb τ.1)
  have hm1 : ∀ τ : ct.active, 1 ≤ (w * ct.sig τ.1)⁻¹ := fun τ => by
    rw [le_inv_comm₀ one_pos (hpos τ), inv_one]; linarith [hσ τ]
  set mass := ct.claim_eq4_mass w with hmass
  have hmτ : ∀ τ : ct.active, (w * ct.sig τ.1)⁻¹ ≤ mass := fun τ => by
    rw [hmass, claim_eq4_mass, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ)]
    exact le_mul_of_one_le_right (by linarith [hm1 τ])
      (Finset.one_le_prod₀ fun i _ => hm1 i)
  have hmass1 : 1 ≤ mass := Finset.one_le_prod₀ fun i _ => hm1 i
  have hs0 : ∀ τ : ct.active, 0 ≤ ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * ct.sig τ.1) z :=
    fun τ => Finset.sum_nonneg fun z _ => ptentCoeff_nonneg _ _
  have hsm : ∀ τ : ct.active,
      ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * ct.sig τ.1) z ≤ (w * ct.sig τ.1)⁻¹ := fun τ => by
    rw [← claim_eq4_coeff_tsum _ (hpos τ) (hσ τ)]
    exact (ptentCoeff_summable _ (hpos τ)).sum_le_tsum _ (fun z _ => ptentCoeff_nonneg _ _)
  have hP := claim_eq4_prod_sub Finset.univ (fun τ : ct.active => (w * ct.sig τ.1)⁻¹)
    (fun τ => ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * ct.sig τ.1) z)
    (fun τ _ => hm1 τ) (fun τ _ => hs0 τ) (fun τ _ => hsm τ)
  have htail : ∀ τ : ct.active, (w * ct.sig τ.1)⁻¹ -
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
  have hsumT : ∑ τ : ct.active, ((w * ct.sig τ.1)⁻¹ -
      ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * ct.sig τ.1) z)
      ≤ ct.active.card * (mass ^ 2 / ((N : ℝ) + 1)) := by
    refine (Finset.sum_le_sum fun τ _ => htail τ).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hP' : mass - ct.claim_eq4_tmass w N ≤ (∑ τ : ct.active, ((w * ct.sig τ.1)⁻¹ -
      ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * ct.sig τ.1) z)) * mass := hP
  refine hP'.trans ?_
  have : 0 ≤ mass := by linarith
  calc (∑ τ : ct.active, ((w * ct.sig τ.1)⁻¹ -
        ∑ z ∈ Icc (-(N : ℤ)) N, ptentCoeff (w * ct.sig τ.1) z)) * mass
      ≤ ct.active.card * (mass ^ 2 / ((N : ℝ) + 1)) * mass :=
        mul_le_mul_of_nonneg_right hsumT this
    _ = ct.active.card * mass ^ 3 / ((N : ℝ) + 1) := by ring

end Ctx

/-- the variance part of INT eq. (4), for `W` and `W⁺`. -/
theorem claim_eq4_variance (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c1 : ℝ, 0 < c1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ w ∈ ({1, 4} : Finset ℝ),
          ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            (((cts ν).Mset.card : ℝ)⁻¹ * ∑ M ∈ (cts ν).Mset, (cts ν).W w x M - (cts ν).Z w) ^ 2
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1))) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨κ', hκ', Hmode⟩ := claim_eq4_mode b hb P hd hlead (c0 / 2) (by positivity)
  obtain ⟨Cρ, hCρ, Hcount⟩ := claim_eq4_count b hb P hd m E hE a0 ha1 ha2 CP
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
  obtain ⟨ν3, hsep⟩ := claim_eq4_sepD b hb P hd pr hE ha1 ha2 c0 hc0 l' hs hl hk1' ν1 bands hbands
  have hm1 : 1 ≤ m := hE.1
  have hΔ0 : 0 < Dl P.natDegree pr := by
    unfold Dl lam
    have : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
    have : (1 : ℝ) ≤ (pr.m : ℝ) := by exact_mod_cast hm1
    positivity
  set A : ℕ := ⌈Cρ / (20 * Dl P.natDegree pr)⌉₊ with hA
  have hcard : ∀ ν, max ν2 ν3 ≤ ν → (claim_eq4_ct b P pr bands ν).active.card ≤ A := by
    intro ν hν
    have hsum := hcnt ν (le_trans (le_max_left _ _) hν)
    set ct := claim_eq4_ct b P pr bands ν
    have hΔ : ct.Δ = Dl P.natDegree pr := rfl
    have hlow := Finset.card_nsmul_le_sum ct.active
      (fun τ => 10 * ((τ.1 : ℝ) + τ.2.1) * ct.Δ) (20 * Dl P.natDegree pr) (fun τ hτ => by
        have := (ct.claim_eq4_mem_active hτ).1
        have h2 : (2 : ℝ) ≤ τ.1 := by exact_mod_cast this
        have h3 : (0 : ℝ) ≤ τ.2.1 := Nat.cast_nonneg _
        rw [hΔ]; nlinarith)
    rw [nsmul_eq_mul] at hlow
    have hp : (1 / 10 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc : (ct.active.card : ℝ) ≤ Cρ / (20 * Dl P.natDegree pr) := by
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
      ((ct.Mset.card : ℝ)⁻¹ * ∑ M ∈ ct.Mset, ct.W w x M - ct.Z w) ^ 2
    ≤ (2 * C + 8 * (A : ℝ) ^ 2) * ct.Xr ^ (-(mn / 2))
  have hbc : 2 ≤ ct.b := hb
  have hw' : w = 1 ∨ w = 4 := by simpa using hw
  have hw1 : 1 ≤ w := by rcases hw' with h | h <;> rw [h] <;> norm_num
  have hw4 : w ≤ 4 := by rcases hw' with h | h <;> rw [h] <;> norm_num
  have hY1 := ct.claim_eq4_Xr_ge_one hbc
  have hY0 : 0 < ct.Xr := by linarith
  have hσ : ∀ τ : ct.active, w * ct.sig τ.1 ≤ 1 / 2 := by
    intro τ
    have h2 : (2 : ℝ) ≤ τ.1.1 := by exact_mod_cast (ct.claim_eq4_mem_active τ.2).1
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
  have hM := ct.claim_eq4_Mset_nonempty hbc
  have hX : 0 < ct.Xn := pow_pos (by omega) _
  set N : ℕ := ⌊ct.Xr ^ (c0 / 2 / 4)⌋₊ with hN
  set β : ℝ := C * ct.Xr ^ (-κ') with hβ
  have hβ0 : 0 ≤ β := mul_nonneg hC (Real.rpow_nonneg hY0.le _)
  have hpair : ∀ n ∈ ct.claim_eq4_box N \ (ct.claim_eq4_box N).filter ct.zeroMode,
      ∀ n' ∈ ct.claim_eq4_box N \ (ct.claim_eq4_box N).filter ct.zeroMode,
      ‖((range (4 * ct.Xn)).card : ℂ)⁻¹ * ((ct.Mset.card : ℂ) ^ 2)⁻¹ *
        ∑ x ∈ range (4 * ct.Xn), ∑ m ∈ ct.Mset, ∑ m' ∈ ct.Mset,
          Spec.e (ct.claim_eq4_Phi n x m - ct.claim_eq4_Phi n' x m')‖ ≤ β := by
    intro n hn n' _
    have hn1 : n ∈ ct.claim_eq4_box N := (Finset.mem_sdiff.mp hn).1
    have hn2 : ¬ ct.zeroMode n := fun h =>
      (Finset.mem_sdiff.mp hn).2 (Finset.mem_filter.mpr ⟨hn1, h⟩)
    refine (Hm ν hν4 n hn1 hn2 n').trans (le_of_eq ?_)
    rw [hβ, hCdef, one_mul]
  have hcore := ct.claim_eq4_core hbc w (by linarith) hσ N β hβ0 hM hX hpair
  refine hcore.trans ?_
  have hmass0 : 0 ≤ ct.claim_eq4_mass w :=
    Finset.prod_nonneg fun τ _ => (inv_pos.mpr (mul_pos (by linarith)
      (ct.claim_eq4_sig_pos hbc τ.1))).le
  have hmass : ct.claim_eq4_mass w ≤ ct.Xr ^ (mn / 16) := by
    refine (ct.claim_eq4_mass_le hbc w hw1).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hY1
    exact (hcnt ν (le_trans (le_max_left _ _) hν23)).trans hρk
  have hε0 : 0 ≤ ct.claim_eq4_mass w - ct.claim_eq4_tmass w N := by
    linarith [ct.claim_eq4_tmass_le hbc w (by linarith) hσ N]
  have hε : ct.claim_eq4_mass w - ct.claim_eq4_tmass w N
      ≤ (A : ℝ) * ct.claim_eq4_mass w ^ 3 / ((N : ℝ) + 1) := by
    refine (ct.claim_eq4_eps_le hbc w hw1 hσ N).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hcard ν hν23
  have hNb : ct.Xr ^ (c0 / 2 / 4) ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  exact claim_eq4_final_arith ct.Xr _ _ β C A ((N : ℝ) + 1) (mn / 16) (c0 / 2 / 4) κ' (mn / 2)
    hY1 hmass0 hmass hε0 hε (by positivity) hNb hC rfl (by linarith) (by linarith)

theorem claim_eq4_proof (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c1 : ℝ, 0 < c1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        (∀ w ∈ ({1, 4} : Finset ℝ),
          ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            (((cts ν).Mset.card : ℝ)⁻¹ * ∑ M ∈ (cts ν).Mset, (cts ν).W w x M - (cts ν).Z w) ^ 2
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)) ∧
        (cts ν).Z 4 ≤ (cts ν).Z 1 ∧ 1 ≤ (cts ν).Z 1)) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨k0, hk0⟩ := claim_eq4_variance b hb P hd hlead m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨k0, fun k hk hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk0 k hk hl
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  refine ⟨χ0, hχ0, fun χ hχ hχ' => ?_⟩
  intro ν1 bands hbands
  obtain ⟨c1, hc1, C, hC, ν0, hν⟩ := G χ hχ hχ' ν1 bands hbands
  refine ⟨c1, hc1, C, hC, ν0, fun ν hν0 => ⟨hν ν hν0, ?_, ?_⟩⟩
  · exact Ctx.claim_eq4_Z_four_le _ hb
  · exact Ctx.claim_eq4_Z_one_le _ hb

example : type_of% @claim_eq4_proof = type_of% @claim_eq4 := rfl


end

end H4.Int
