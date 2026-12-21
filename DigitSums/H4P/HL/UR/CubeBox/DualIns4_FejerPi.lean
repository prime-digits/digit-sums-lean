import DigitSums.H4P.HL.UR.CubeBox.DualIns4_Fejer

/-!
# DualIns4 (N6c step 2): the Fejér average over the `r`-cube `σ` kills resonant phases

`DualIns4_Fejer.fejer_phase_le` is one-dimensional.  The extended mean `tmeanExt` averages over the
`r`-cube `σ ∈ (-J, J)^r` with the product Fejér weight.  Here (no `sorry`):

* **`fejer_pi_phase_le`**: `‖Σ_σ W(σ) e(⟨θ, σ⟩)‖ ≤ 1 / (4 J² δ²)` as soon as ONE coordinate has
  `dist1 (θ j₀) ≥ δ` (the other coordinates contribute a factor of norm `≤ 1`);
* **`fejer_pi_second_moment_le`**: for finitely many resonant terms `c_k e(⟨θ_k, σ⟩)` with pairwise
  `δ`-separated frequencies (in some coordinate),
  `Σ_σ W(σ) ‖Σ_k c_k e(⟨θ_k, σ⟩)‖² ≤ Σ_k ‖c_k‖² + (Σ_k ‖c_k‖)² / (4 J² δ²)`.
  This is the form needed under the norm in `tmeanExt` (diagonal = identity-line terms, off-diagonal
  = the averaged glued corners).
-/

open Finset BigOperators

namespace H4P.HL.UR.DC.DualIns4

open H4P.HL.UR

noncomputable section

theorem spec_e_add (a c : ℝ) : H4.Spec.e (a + c) = H4.Spec.e a * H4.Spec.e c := by
  unfold H4.Spec.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem spec_e_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    H4.Spec.e (∑ i ∈ s, f i) = ∏ i ∈ s, H4.Spec.e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [H4.Spec.e]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, spec_e_add, ih]

theorem spec_norm_e (t : ℝ) : ‖H4.Spec.e t‖ = 1 := by
  unfold H4.Spec.e
  rw [Complex.norm_exp]
  simp

theorem norm_fejer_sum_le_one (J : ℕ) (hJ : 1 ≤ J) (θ : ℝ) :
    ‖∑ s ∈ Ioo (-(J : ℤ)) J, (fejerWeight J s : ℂ) * H4.Spec.e (θ * s)‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ s ∈ Ioo (-(J : ℤ)) J,
      ‖(fejerWeight J s : ℂ) * H4.Spec.e (θ * s)‖ = fejerWeight J s := by
    intro s _
    rw [norm_mul, spec_norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (fejerWeight_nonneg J s)]
  rw [Finset.sum_congr rfl this]
  exact (fejerWeight_sum_eq_one J hJ).le

/-- the product Fejér sum factorises over the coordinates. -/
theorem fejer_pi_sum_eq_prod (r J : ℕ) (θ : Fin r → ℝ) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
        (∏ j : Fin r, (fejerWeight J (σ j) : ℂ)) * H4.Spec.e (∑ j : Fin r, θ j * (σ j : ℝ))
      = ∏ j : Fin r, ∑ s ∈ Ioo (-(J : ℤ)) J, (fejerWeight J s : ℂ) * H4.Spec.e (θ j * s) := by
  rw [Finset.prod_univ_sum (fun _ : Fin r => Ioo (-(J : ℤ)) J)
    (fun j s => (fejerWeight J s : ℂ) * H4.Spec.e (θ j * s))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [spec_e_sum, ← Finset.prod_mul_distrib]

/-- **PROVED**: the product-Fejér average of a linear phase on the `r`-cube. -/
theorem fejer_pi_phase_le (r J : ℕ) (hJ : 1 ≤ J) (θ : Fin r → ℝ) (j₀ : Fin r) (δ : ℝ)
    (hδ : 0 < δ) (hθ : δ ≤ H4.dist1 (θ j₀)) :
    ‖∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
        (∏ j : Fin r, (fejerWeight J (σ j) : ℂ)) * H4.Spec.e (∑ j : Fin r, θ j * (σ j : ℝ))‖
      ≤ 1 / (4 * (J : ℝ) ^ 2 * δ ^ 2) := by
  rw [fejer_pi_sum_eq_prod, norm_prod]
  have hB : 0 ≤ 1 / (4 * (J : ℝ) ^ 2 * δ ^ 2) := by positivity
  calc ∏ j : Fin r, ‖∑ s ∈ Ioo (-(J : ℤ)) J, (fejerWeight J s : ℂ) * H4.Spec.e (θ j * s)‖
      ≤ ∏ j : Fin r, (if j = j₀ then 1 / (4 * (J : ℝ) ^ 2 * δ ^ 2) else 1) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
        split_ifs with h
        · subst h; exact fejer_phase_le_of_dist J hJ _ δ hδ hθ
        · exact norm_fejer_sum_le_one J hJ _
    _ = 1 / (4 * (J : ℝ) ^ 2 * δ ^ 2) := by
        rw [Finset.prod_ite_eq' Finset.univ j₀]; simp

theorem fejer_pi_norm_le_one (r J : ℕ) (hJ : 1 ≤ J) (θ : Fin r → ℝ) :
    ‖∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
        (∏ j : Fin r, (fejerWeight J (σ j) : ℂ)) * H4.Spec.e (∑ j : Fin r, θ j * (σ j : ℝ))‖
      ≤ 1 := by
  rw [fejer_pi_sum_eq_prod, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => norm_fejer_sum_le_one J hJ _

theorem spec_e_conj (t : ℝ) : starRingEnd ℂ (H4.Spec.e t) = H4.Spec.e (-t) := by
  unfold H4.Spec.e
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_ofReal, map_ofNat]

/-- **PROVED (step 2, second-moment form)**: `δ`-separated resonant frequencies are orthogonal
under the product Fejér weight, up to `1 / (4 J² δ²)` per pair. -/
theorem fejer_pi_second_moment_le (r J : ℕ) (hJ : 1 ≤ J) (n : ℕ) (c : Fin n → ℂ)
    (θ : Fin n → Fin r → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ k k' : Fin n, k ≠ k' → ∃ j : Fin r, δ ≤ H4.dist1 (θ k j - θ k' j)) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
        (∏ j : Fin r, fejerWeight J (σ j)) *
          ‖∑ k : Fin n, c k * H4.Spec.e (∑ j : Fin r, θ k j * (σ j : ℝ))‖ ^ 2
      ≤ ∑ k : Fin n, ‖c k‖ ^ 2
          + (∑ k : Fin n, ‖c k‖) ^ 2 * (1 / (4 * (J : ℝ) ^ 2 * δ ^ 2)) := by
  set B : ℝ := 1 / (4 * (J : ℝ) ^ 2 * δ ^ 2) with hB
  have hB0 : 0 ≤ B := by positivity
  set S := Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J) with hS
  set T : (Fin r → ℤ) → ℂ := fun σ =>
    ∑ k : Fin n, c k * H4.Spec.e (∑ j : Fin r, θ k j * (σ j : ℝ)) with hT
  set P : Fin n → Fin n → ℂ := fun k k' =>
    ∑ σ ∈ S, (∏ j : Fin r, (fejerWeight J (σ j) : ℂ)) *
      H4.Spec.e (∑ j : Fin r, (θ k j - θ k' j) * (σ j : ℝ)) with hP
  have hcast : (((∑ σ ∈ S, (∏ j : Fin r, fejerWeight J (σ j)) * ‖T σ‖ ^ 2 : ℝ)) : ℂ)
      = ∑ k : Fin n, ∑ k' : Fin n, c k * starRingEnd ℂ (c k') * P k k' := by
    push_cast
    have h1 : ∀ σ : Fin r → ℤ, ((‖T σ‖ : ℝ) : ℂ) ^ 2 = T σ * starRingEnd ℂ (T σ) := by
      intro σ
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    have hsplit : ∀ (k k' : Fin n) (σ : Fin r → ℤ),
        H4.Spec.e (∑ j : Fin r, (θ k j - θ k' j) * (σ j : ℝ))
          = H4.Spec.e (∑ j : Fin r, θ k j * (σ j : ℝ))
            * H4.Spec.e (-∑ j : Fin r, θ k' j * (σ j : ℝ)) := by
      intro k k' σ
      rw [← spec_e_add]; congr 1
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hpt : ∀ σ : Fin r → ℤ, (∏ j : Fin r, (fejerWeight J (σ j) : ℂ)) * ((‖T σ‖ : ℝ) : ℂ) ^ 2
        = ∑ k : Fin n, ∑ k' : Fin n, c k * starRingEnd ℂ (c k') *
          ((∏ j : Fin r, (fejerWeight J (σ j) : ℂ)) *
            H4.Spec.e (∑ j : Fin r, (θ k j - θ k' j) * (σ j : ℝ))) := by
      intro σ
      rw [h1]
      simp only [hT, map_sum, map_mul, spec_e_conj]
      rw [Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      rw [hsplit]; ring
    rw [Finset.sum_congr rfl fun σ _ => hpt σ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [hP, Finset.mul_sum]
  have hPb : ∀ k k' : Fin n, ‖P k k'‖ ≤ (if k = k' then 1 else 0) + B := by
    intro k k'
    by_cases h : k = k'
    · subst h; simp only [ite_true]
      exact (fejer_pi_norm_le_one r J hJ _).trans (by linarith)
    · simp only [h, ite_false, zero_add]
      obtain ⟨j₀, hj₀⟩ := hsep k k' h
      exact fejer_pi_phase_le r J hJ (fun j => θ k j - θ k' j) j₀ δ hδ hj₀
  have hnn : 0 ≤ ∑ σ ∈ S, (∏ j : Fin r, fejerWeight J (σ j)) * ‖T σ‖ ^ 2 :=
    Finset.sum_nonneg fun σ _ => mul_nonneg
      (Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (σ j)) (by positivity)
  calc ∑ σ ∈ S, (∏ j : Fin r, fejerWeight J (σ j)) * ‖T σ‖ ^ 2
      = ‖(((∑ σ ∈ S, (∏ j : Fin r, fejerWeight J (σ j)) * ‖T σ‖ ^ 2 : ℝ)) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    _ = ‖∑ k : Fin n, ∑ k' : Fin n, c k * starRingEnd ℂ (c k') * P k k'‖ := by rw [hcast]
    _ ≤ ∑ k : Fin n, ∑ k' : Fin n, ‖c k‖ * ‖c k'‖ * ((if k = k' then 1 else 0) + B) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k' _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left (hPb k k') (by positivity)
    _ = ∑ k : Fin n, ‖c k‖ ^ 2 + (∑ k : Fin n, ‖c k‖) ^ 2 * B := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp [pow_two]
        · rw [pow_two, Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]

theorem fejer_pi_weight_sum (r J : ℕ) (hJ : 1 ≤ J) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
      ∏ j : Fin r, fejerWeight J (σ j) = 1 := by
  rw [← Finset.prod_univ_sum (fun _ : Fin r => Ioo (-(J : ℤ)) J) (fun _ s => fejerWeight J s)]
  exact Finset.prod_eq_one fun j _ => fejerWeight_sum_eq_one J hJ

/-- Jensen for the product Fejér weights (total mass `1`): `Σ W a ≤ √(Σ W a²)`. -/
theorem fejer_pi_avg_le_sqrt (r J : ℕ) (hJ : 1 ≤ J) (a : (Fin r → ℤ) → ℝ) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J), (∏ j : Fin r, fejerWeight J (σ j)) * a σ
      ≤ Real.sqrt (∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
          (∏ j : Fin r, fejerWeight J (σ j)) * a σ ^ 2) := by
  set S := Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J)
  set W : (Fin r → ℤ) → ℝ := fun σ => ∏ j : Fin r, fejerWeight J (σ j) with hW
  have hW0 : ∀ σ, 0 ≤ W σ := fun σ => Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (σ j)
  have h1 : ∑ σ ∈ S, W σ = 1 := fejer_pi_weight_sum r J hJ
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun σ => Real.sqrt (W σ))
    (fun σ => Real.sqrt (W σ) * a σ)
  have e1 : ∀ σ, Real.sqrt (W σ) * (Real.sqrt (W σ) * a σ) = W σ * a σ := fun σ => by
    rw [← mul_assoc, Real.mul_self_sqrt (hW0 σ)]
  have e2 : ∀ σ, Real.sqrt (W σ) ^ 2 = W σ := fun σ => Real.sq_sqrt (hW0 σ)
  have e3 : ∀ σ, (Real.sqrt (W σ) * a σ) ^ 2 = W σ * a σ ^ 2 := fun σ => by
    rw [mul_pow, e2]
  simp only [e1, e2, e3, h1, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- **PROVED (step 2, first-moment form)**: the Fejér average of the norm of a sum of
`δ`-separated resonant terms is at most `√(Σ‖c‖² + (Σ‖c‖)² / (4 J² δ²))`. -/
theorem fejer_pi_avg_norm_le (r J : ℕ) (hJ : 1 ≤ J) (n : ℕ) (c : Fin n → ℂ)
    (θ : Fin n → Fin r → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ k k' : Fin n, k ≠ k' → ∃ j : Fin r, δ ≤ H4.dist1 (θ k j - θ k' j)) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
        (∏ j : Fin r, fejerWeight J (σ j)) *
          ‖∑ k : Fin n, c k * H4.Spec.e (∑ j : Fin r, θ k j * (σ j : ℝ))‖
      ≤ Real.sqrt (∑ k : Fin n, ‖c k‖ ^ 2
          + (∑ k : Fin n, ‖c k‖) ^ 2 * (1 / (4 * (J : ℝ) ^ 2 * δ ^ 2))) :=
  (fejer_pi_avg_le_sqrt r J hJ _).trans
    (Real.sqrt_le_sqrt (fejer_pi_second_moment_le r J hJ n c θ δ hδ hsep))

end

end H4P.HL.UR.DC.DualIns4

#print axioms H4P.HL.UR.DC.DualIns4.fejer_pi_phase_le
#print axioms H4P.HL.UR.DC.DualIns4.fejer_pi_second_moment_le
#print axioms H4P.HL.UR.DC.DualIns4.fejer_pi_avg_norm_le
