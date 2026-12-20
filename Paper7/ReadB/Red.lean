/-
  ReadB/Red.lean — lem:red (paper §7.5) in one fiber and at one length, in the m-subset model.

  Red fiber F (words agreeing off V), mask B ⊆ V (density ω), W = V ∖ B.  When the condition
  `condR` holds (|B| ≤ b₀ and ℛ = Σ_{i∈W} p_i ≥ αm/2), the second mask A ⊆ W contains each i
  independently with probability ρ_i(z_i) = c · p_i / Q_{F,i}(z_i), c = αm/(2ℛ) ≤ 1.
  Under the comparison law Q_F the pair (z, A) factorises:
      Q_F(z) · P(A | z) = (∏_{i∈A} c p_i) · ∏_{i∉A} g_i(z_i),
  so (i) A has the Poisson-binomial law with q_i = 2 c p_i (Σ q_i = αm), and (ii) given A and the
  bits off A, the filling of A is uniform: a list of fewer than D words has mass ≤ D 2^{-|A|}.
  Chernoff (via E 2^{±|A|}) handles |A| ∉ [αm/2, 2αm].  The transfer finish is
  `transfer_fiber_bound` (shared with lem:blue).
-/
import Mathlib
import ReadB.BlueLength

open Finset Real

namespace ReadB

variable {n : ℕ}

theorem pmin_le_margAt (F : Finset (Fin n → Bool)) (i : Fin n) (a : Bool) :
    pmin F i ≤ margAt F i a := by
  unfold pmin margAt; split_ifs
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem margAt_add (F : Finset (Fin n → Bool)) (i : Fin n) :
    margAt F i true + margAt F i false = 1 := by
  simp [margAt]

/-- Inclusion probability of site `i` in the red mask, given the symbol `a` there. -/
noncomputable def rho (F : Finset (Fin n → Bool)) (c : ℝ) (i : Fin n) (a : Bool) : ℝ :=
  c * (pmin F i / margAt F i a)

theorem margAt_mul_rho (F : Finset (Fin n → Bool)) (c : ℝ) (i : Fin n) (a : Bool) :
    margAt F i a * rho F c i a = c * pmin F i := by
  unfold rho
  by_cases h : margAt F i a = 0
  · have : pmin F i = 0 := le_antisymm (h ▸ pmin_le_margAt F i a) (pmin_nonneg F i)
    rw [h, this]; simp
  · field_simp

theorem rho_nonneg (F : Finset (Fin n → Bool)) {c : ℝ} (hc : 0 ≤ c) (i : Fin n) (a : Bool) :
    0 ≤ rho F c i a :=
  mul_nonneg hc (div_nonneg (pmin_nonneg F i) (margAt_nonneg' F i a))

theorem rho_le_one (F : Finset (Fin n → Bool)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (i : Fin n)
    (a : Bool) : rho F c i a ≤ 1 := by
  unfold rho
  have : pmin F i / margAt F i a ≤ 1 := div_le_one_of_le₀ (pmin_le_margAt F i a)
    (margAt_nonneg' F i a)
  have h0 : 0 ≤ pmin F i / margAt F i a := div_nonneg (pmin_nonneg F i) (margAt_nonneg' F i a)
  nlinarith

/-- Weight of the second mask `A` given `W = V ∖ B`, the coefficient `c` and the word `z`. -/
noncomputable def aW (F : Finset (Fin n → Bool)) (W : Finset (Fin n)) (c : ℝ) (z : Fin n → Bool)
    (A : Finset (Fin n)) : ℝ :=
  if A ⊆ W then (∏ i ∈ A, rho F c i (z i)) * ∏ i ∈ W \ A, (1 - rho F c i (z i)) else 0

theorem filter_subset_univ_eq (W : Finset (Fin n)) :
    (univ.filter fun A : Finset (Fin n) => A ⊆ W) = W.powerset := by
  ext A; simp

theorem sum_aW (F : Finset (Fin n → Bool)) (W : Finset (Fin n)) (c : ℝ) (z : Fin n → Bool) :
    ∑ A, aW F W c z A = 1 := by
  classical
  unfold aW
  rw [← sum_filter, filter_subset_univ_eq,
    ← prod_add (fun i => rho F c i (z i)) (fun i => 1 - rho F c i (z i)) W]
  simp

theorem aW_nonneg (F : Finset (Fin n → Bool)) (W : Finset (Fin n)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (z : Fin n → Bool) (A : Finset (Fin n)) : 0 ≤ aW F W c z A := by
  unfold aW; split_ifs
  · apply mul_nonneg (prod_nonneg fun i _ => rho_nonneg F hc0 i _)
    exact prod_nonneg fun i _ => by linarith [rho_le_one F hc0 hc1 i (z i)]
  · exact le_rfl

/-- `q_i = 2 c p_i`: inclusion probability of `i` in `A` under the comparison law. -/
noncomputable def qR (F : Finset (Fin n → Bool)) (c : ℝ) (i : Fin n) : ℝ := 2 * c * pmin F i

theorem qR_nonneg (F : Finset (Fin n → Bool)) {c : ℝ} (hc : 0 ≤ c) (i : Fin n) : 0 ≤ qR F c i := by
  unfold qR; have := pmin_nonneg F i; positivity

theorem qR_le_one (F : Finset (Fin n → Bool)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (i : Fin n) :
    qR F c i ≤ 1 := by
  unfold qR; have := pmin_le_half F i; have := pmin_nonneg F i; nlinarith

/-- The Poisson-binomial law of `A`. -/
noncomputable def piA (F : Finset (Fin n → Bool)) (W : Finset (Fin n)) (c : ℝ)
    (A : Finset (Fin n)) : ℝ :=
  if A ⊆ W then (∏ i ∈ A, qR F c i) * ∏ i ∈ W \ A, (1 - qR F c i) else 0

theorem piA_nonneg (F : Finset (Fin n → Bool)) (W : Finset (Fin n)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (A : Finset (Fin n)) : 0 ≤ piA F W c A := by
  unfold piA; split_ifs
  · apply mul_nonneg (prod_nonneg fun i _ => qR_nonneg F hc0 i)
    exact prod_nonneg fun i _ => by linarith [qR_le_one F hc0 hc1 i]
  · exact le_rfl

/-- Generating function of `|A|`. -/
theorem sum_piA_pow (F : Finset (Fin n → Bool)) (W : Finset (Fin n)) (c θ : ℝ) :
    ∑ A, piA F W c A * θ ^ A.card = ∏ i ∈ W, (θ * qR F c i + (1 - qR F c i)) := by
  classical
  unfold piA
  rw [prod_add (fun i => θ * qR F c i) (fun i => 1 - qR F c i) W]
  rw [show (∑ A, (if A ⊆ W then (∏ i ∈ A, qR F c i) * ∏ i ∈ W \ A, (1 - qR F c i) else 0)
      * θ ^ A.card) = ∑ A, (if A ⊆ W then (∏ i ∈ A, qR F c i) * (∏ i ∈ W \ A, (1 - qR F c i))
      * θ ^ A.card else 0) from sum_congr rfl fun A _ => by split_ifs <;> simp]
  rw [← sum_filter, filter_subset_univ_eq]
  apply sum_congr rfl; intro A _
  rw [prod_mul_distrib, prod_const]; ring

theorem sum_piA (F : Finset (Fin n → Bool)) (W : Finset (Fin n)) (c : ℝ) :
    ∑ A, piA F W c A = 1 := by
  have := sum_piA_pow F W c 1
  simp only [one_pow, mul_one, one_mul, add_sub_cancel, prod_const_one] at this
  exact this

theorem prod_le_exp_q (F : Finset (Fin n → Bool)) (W : Finset (Fin n)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∏ i ∈ W, (θ * qR F c i + (1 - qR F c i))
      ≤ Real.exp ((θ - 1) * ∑ i ∈ W, qR F c i) := by
  rw [mul_sum, Real.exp_sum]
  apply prod_le_prod₀
  · intro i _
    have := qR_le_one F hc0 hc1 i; have := qR_nonneg F hc0 i; nlinarith
  · intro i _
    have := Real.add_one_le_exp ((θ - 1) * qR F c i); linarith

/-- The factor of `Q_F(z) · P(A | z)` off `A`. -/
noncomputable def gR (F : Finset (Fin n → Bool)) (W : Finset (Fin n)) (c : ℝ) (i : Fin n)
    (a : Bool) : ℝ :=
  margAt F i a * (if i ∈ W then 1 - rho F c i a else 1)

theorem gR_nonneg (F : Finset (Fin n → Bool)) (W : Finset (Fin n)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (i : Fin n) (a : Bool) : 0 ≤ gR F W c i a := by
  unfold gR
  apply mul_nonneg (margAt_nonneg' F i a)
  split_ifs
  · linarith [rho_le_one F hc0 hc1 i a]
  · norm_num

theorem sum_gR (F : Finset (Fin n → Bool)) (W : Finset (Fin n)) (c : ℝ) (i : Fin n) :
    ∑ a, gR F W c i a = if i ∈ W then 1 - qR F c i else 1 := by
  unfold gR qR
  rw [Fintype.sum_bool]
  split_ifs
  · have h1 := margAt_mul_rho F c i true
    have h2 := margAt_mul_rho F c i false
    have h3 := margAt_add F i
    linear_combination (-1 : ℝ) * h1 - h2 + h3
  · simp [margAt_add]

theorem prod_compl_ite (A W : Finset (Fin n)) (h : Fin n → ℝ) :
    ∏ i ∈ Aᶜ, (if i ∈ W then h i else 1) = ∏ i ∈ W \ A, h i := by
  classical
  rw [← prod_filter]
  congr 1; ext i; simp [and_comm]

/-- **Factorisation** of `Q_F(z) · P(A | z)` for `A ⊆ W`. -/
theorem Qp_mul_aW (F : Finset (Fin n → Bool)) (W : Finset (Fin n)) (c : ℝ) (z : Fin n → Bool)
    {A : Finset (Fin n)} (hA : A ⊆ W) :
    Qp F z * aW F W c z A = (∏ i ∈ A, c * pmin F i) * ∏ i ∈ Aᶜ, gR F W c i (z i) := by
  classical
  unfold Qp aW gR
  rw [if_pos hA, ← prod_mul_prod_compl A (fun i => margAt F i (z i)),
    ← prod_compl_ite A W (fun i => 1 - rho F c i (z i))]
  have e1 : ∏ i ∈ A, c * pmin F i = (∏ i ∈ A, margAt F i (z i)) * ∏ i ∈ A, rho F c i (z i) := by
    rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ => (margAt_mul_rho F c i (z i)).symm
  have e2 : ∏ i ∈ Aᶜ, margAt F i (z i) * (if i ∈ W then 1 - rho F c i (z i) else 1)
      = (∏ i ∈ Aᶜ, margAt F i (z i)) * ∏ i ∈ Aᶜ, (if i ∈ W then 1 - rho F c i (z i) else 1) :=
    prod_mul_distrib
  rw [e1, e2]; ring

theorem sum_prod_compl (A : Finset (Fin n)) (g : Fin n → Bool → ℝ) :
    ∑ z : Fin n → Bool, ∏ i ∈ Aᶜ, g i (z i) = 2 ^ A.card * ∏ i ∈ Aᶜ, ∑ a, g i a := by
  classical
  set g' : Fin n → Bool → ℝ := fun i a => if i ∈ A then 1 else g i a with hg'
  have h1 : ∀ z : Fin n → Bool, ∏ i ∈ Aᶜ, g i (z i) = ∏ i, g' i (z i) := by
    intro z
    have hA1 : ∏ i ∈ A, g' i (z i) = 1 := prod_eq_one fun i hi => by simp [hg', hi]
    rw [← prod_mul_prod_compl A (fun i => g' i (z i)), hA1, one_mul]
    exact prod_congr rfl fun i hi => by simp [hg', mem_compl.1 hi]
  rw [sum_congr rfl fun z _ => h1 z, ← Fintype.prod_sum g',
    ← prod_mul_prod_compl A (fun i => ∑ a, g' i a)]
  congr 1
  · rw [prod_congr rfl fun i hi => (show ∑ a, g' i a = 2 by
      simp [hg', hi, Fintype.sum_bool]; try norm_num)]
    simp
  · exact prod_congr rfl fun i hi => by simp [hg', mem_compl.1 hi]

/-- Restriction classes of size `≤ D` (general product weights). -/
theorem sum_off_le_gen (A : Finset (Fin n)) (g : Fin n → Bool → ℝ) (hg : ∀ i a, 0 ≤ g i a)
    (Z : Finset (Fin n → Bool)) (D : ℕ)
    (hD : ∀ z ∈ Z, (Z.filter fun z' => rstr A z' = rstr A z).card ≤ D) :
    ∑ z ∈ Z, ∏ i ∈ Aᶜ, g i (z i) ≤ D * ∏ i ∈ Aᶜ, ∑ a, g i a := by
  classical
  set f : (Fin n → Bool) → ℝ := fun y => ∏ i ∈ Aᶜ, g i (y i) with hf
  have hfr : ∀ z, ∏ i ∈ Aᶜ, g i (z i) = f (rstr A z) := by
    intro z; simp only [hf, rstr]
    apply prod_congr rfl; intro i hi; rw [if_neg (mem_compl.1 hi)]
  have hf0 : ∀ y, 0 ≤ f y := fun y => prod_nonneg fun i _ => hg i _
  rw [sum_congr rfl fun z _ => hfr z,
    ← sum_fiberwise_of_maps_to (s := Z) (t := Z.image (rstr A)) (g := rstr A)
      (fun z hz => mem_image_of_mem _ hz)]
  have h1 : ∀ y ∈ Z.image (rstr A), ∑ z ∈ Z.filter (fun z => rstr A z = y), f (rstr A z)
      ≤ D * f y := by
    intro y hy
    obtain ⟨z0, hz0, rfl⟩ := mem_image.1 hy
    rw [sum_congr rfl fun z hz => by rw [(mem_filter.1 hz).2], sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD z0 hz0) (hf0 _)
  calc _ ≤ ∑ y ∈ Z.image (rstr A), (D : ℝ) * f y := sum_le_sum h1
    _ = D * ∑ y ∈ Z.image (rstr A), f y := by rw [mul_sum]
    _ ≤ D * ∏ i ∈ Aᶜ, ∑ a, g i a := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        set g' : Fin n → Bool → ℝ := fun i a =>
          if i ∈ A then (if a = false then 1 else 0) else g i a with hg'
        have hgy : ∀ y ∈ Z.image (rstr A), f y = ∏ i, g' i (y i) := by
          intro y hy
          obtain ⟨z, _, rfl⟩ := mem_image.1 hy
          have h1 : ∏ i ∈ A, g' i (rstr A z i) = 1 :=
            prod_eq_one fun i hi => by simp [hg', rstr, hi]
          have h2 : ∏ i ∈ Aᶜ, g' i (rstr A z i) = ∏ i ∈ Aᶜ, g i (rstr A z i) :=
            prod_congr rfl fun i hi => by simp [hg', mem_compl.1 hi]
          show ∏ i ∈ Aᶜ, g i (rstr A z i) = ∏ i, g' i (rstr A z i)
          rw [← prod_mul_prod_compl A, h1, h2, one_mul]
        rw [sum_congr rfl hgy]
        calc ∑ y ∈ Z.image (rstr A), ∏ i, g' i (y i) ≤ ∑ y : Fin n → Bool, ∏ i, g' i (y i) := by
              apply sum_le_univ_sum_of_nonneg
              intro y; apply prod_nonneg; intro i _
              simp only [hg']; split_ifs <;> first | exact hg i _ | norm_num
          _ = ∏ i, ∑ a, g' i a := (Fintype.prod_sum _).symm
          _ = ∏ i ∈ Aᶜ, ∑ a, g i a := by
              rw [← prod_mul_prod_compl A, prod_eq_one fun i hi => by
                simp [hg', hi, Fintype.sum_bool], one_mul]
              apply prod_congr rfl; intro i hi; simp [hg', mem_compl.1 hi]

theorem two_pow_mul_prod (F : Finset (Fin n → Bool)) (c : ℝ) (A : Finset (Fin n)) :
    (2 : ℝ) ^ A.card * ∏ i ∈ A, c * pmin F i = ∏ i ∈ A, qR F c i := by
  unfold qR
  rw [← prod_const (2 : ℝ), ← prod_mul_distrib]
  apply prod_congr rfl; intro i _; ring

/-- **The law of `A` under the comparison experiment** is Poisson-binomial with `q_i = 2 c p_i`. -/
theorem sum_Qp_aW (F : Finset (Fin n → Bool)) (W : Finset (Fin n)) (c : ℝ) (A : Finset (Fin n)) :
    ∑ z, Qp F z * aW F W c z A = piA F W c A := by
  classical
  by_cases hA : A ⊆ W
  · rw [sum_congr rfl fun z _ => Qp_mul_aW F W c z hA, ← mul_sum, sum_prod_compl]
    unfold piA
    rw [if_pos hA, prod_congr rfl fun i _ => sum_gR F W c i, prod_compl_ite A W, ← mul_assoc,
      mul_comm (∏ i ∈ A, c * pmin F i), two_pow_mul_prod]
  · unfold aW piA; simp [hA]

/-- **Uniform filling of `A`**: a set `Z` whose restriction classes (off `A`) have at most `D`
elements has comparison mass at most `D 2^{-|A|} π(A)`. -/
theorem list_Qp_aW (F : Finset (Fin n → Bool)) (W : Finset (Fin n)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (A : Finset (Fin n)) (Z : Finset (Fin n → Bool)) (D : ℕ)
    (hD : ∀ z ∈ Z, (Z.filter fun z' => rstr A z' = rstr A z).card ≤ D) :
    ∑ z ∈ Z, Qp F z * aW F W c z A ≤ D * piA F W c A * (1 / 2) ^ A.card := by
  classical
  by_cases hA : A ⊆ W
  · rw [sum_congr rfl fun z _ => Qp_mul_aW F W c z hA, ← mul_sum]
    have hl := sum_off_le_gen A (gR F W c) (gR_nonneg F W hc0 hc1) Z D hD
    have hp0 : 0 ≤ ∏ i ∈ A, c * pmin F i := prod_nonneg fun i _ => mul_nonneg hc0 (pmin_nonneg F i)
    have hpi : piA F W c A = 2 ^ A.card * ((∏ i ∈ A, c * pmin F i) * ∏ i ∈ Aᶜ, ∑ a, gR F W c i a) := by
      unfold piA
      rw [if_pos hA, prod_congr rfl fun i _ => sum_gR F W c i, prod_compl_ite A W, ← mul_assoc,
        two_pow_mul_prod]
    rw [hpi]
    have h2 : (2 : ℝ) ^ A.card * (1 / 2) ^ A.card = 1 := by
      rw [← mul_pow]; norm_num
    calc (∏ i ∈ A, c * pmin F i) * ∑ z ∈ Z, ∏ i ∈ Aᶜ, gR F W c i (z i)
        ≤ (∏ i ∈ A, c * pmin F i) * (D * ∏ i ∈ Aᶜ, ∑ a, gR F W c i a) :=
          mul_le_mul_of_nonneg_left hl hp0
      _ = D * (2 ^ A.card * ((∏ i ∈ A, c * pmin F i) * ∏ i ∈ Aᶜ, ∑ a, gR F W c i a))
            * (1 / 2) ^ A.card := by
          rw [show (D : ℝ) * (2 ^ A.card * ((∏ i ∈ A, c * pmin F i) * ∏ i ∈ Aᶜ,
              ∑ a, gR F W c i a)) * (1 / 2) ^ A.card = D * ((∏ i ∈ A, c * pmin F i) * ∏ i ∈ Aᶜ,
              ∑ a, gR F W c i a) * (2 ^ A.card * (1 / 2) ^ A.card) by ring, h2]
          ring
  · have : ∀ z, aW F W c z A = 0 := fun z => by unfold aW; simp [hA]
    simp only [this, mul_zero, sum_const_zero]
    unfold piA; simp [hA]

/-- Chernoff, upper tail: `P(|A| > 2t) ≤ e^{t(1 - 2 log 2)}` when `Σ q_i = t`. -/
theorem chernoff_upper (F : Finset (Fin n → Bool)) (W : Finset (Fin n)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) {t : ℝ} (ht : ∑ i ∈ W, qR F c i = t) :
    ∑ A, (if 2 * t < A.card then piA F W c A else 0)
      ≤ Real.exp (t * (1 - 2 * Real.log 2)) := by
  have hmgf := sum_piA_pow F W c 2
  have hle := prod_le_exp_q F W hc0 hc1 (θ := 2) (by norm_num)
  rw [ht] at hle
  have hpow : ∀ A : Finset (Fin n), (2 : ℝ) ^ A.card = Real.exp (A.card * Real.log 2) := by
    intro A
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_nat_mul, Real.exp_log
      (by norm_num)]
  calc ∑ A, (if 2 * t < A.card then piA F W c A else 0)
      ≤ ∑ A, piA F W c A * 2 ^ A.card * Real.exp (-(2 * t * Real.log 2)) := by
        apply sum_le_sum; intro A _
        have h0 := piA_nonneg F W hc0 hc1 A
        split_ifs with h
        · have : 1 ≤ (2 : ℝ) ^ A.card * Real.exp (-(2 * t * Real.log 2)) := by
            rw [hpow, ← Real.exp_add]
            apply Real.one_le_exp
            have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
            nlinarith
          nlinarith
        · positivity
    _ = (∑ A, piA F W c A * 2 ^ A.card) * Real.exp (-(2 * t * Real.log 2)) := by
        rw [sum_mul]
    _ ≤ Real.exp ((2 - 1) * t) * Real.exp (-(2 * t * Real.log 2)) := by
        rw [hmgf]; exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Chernoff, lower tail: `P(|A| < t/2) ≤ e^{-t(1 - log 2)/2}` when `Σ q_i = t`. -/
theorem chernoff_lower (F : Finset (Fin n → Bool)) (W : Finset (Fin n)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) {t : ℝ} (ht : ∑ i ∈ W, qR F c i = t) :
    ∑ A, (if (A.card : ℝ) < t / 2 then piA F W c A else 0)
      ≤ Real.exp (-(t * (1 - Real.log 2) / 2)) := by
  have hmgf := sum_piA_pow F W c (1 / 2)
  have hle := prod_le_exp_q F W hc0 hc1 (θ := 1 / 2) (by norm_num)
  rw [ht] at hle
  have hpow : ∀ A : Finset (Fin n), ((1 : ℝ) / 2) ^ A.card = Real.exp (-(A.card * Real.log 2)) := by
    intro A
    rw [one_div, inv_pow, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_nat_mul,
      Real.exp_log (by norm_num), ← Real.exp_neg]
  calc ∑ A, (if (A.card : ℝ) < t / 2 then piA F W c A else 0)
      ≤ ∑ A, piA F W c A * (1 / 2) ^ A.card * Real.exp (t / 2 * Real.log 2) := by
        apply sum_le_sum; intro A _
        have h0 := piA_nonneg F W hc0 hc1 A
        split_ifs with h
        · have : 1 ≤ ((1 : ℝ) / 2) ^ A.card * Real.exp (t / 2 * Real.log 2) := by
            rw [hpow, ← Real.exp_add]
            apply Real.one_le_exp
            have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
            nlinarith
          nlinarith
        · positivity
    _ = (∑ A, piA F W c A * (1 / 2) ^ A.card) * Real.exp (t / 2 * Real.log 2) := by
        rw [sum_mul]
    _ ≤ Real.exp ((1 / 2 - 1) * t) * Real.exp (t / 2 * Real.log 2) := by
        rw [hmgf]; exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The red list for the pattern `ρ`. -/
def lstR (F : Finset (Fin n → Bool)) (A B : Finset (Fin n)) (Pr : (Fin n → Bool) → Finset (Fin n))
    (ρ : Finset (Fin n)) (z : Fin n → Bool) : Finset (Fin n → Bool) :=
  F.filter fun y => (∀ i ∉ A, y i = z i) ∧ Pr y ∩ B = ρ

/-- Patterns `ρ ⊆ B` with `|ρ| ≤ s`. -/
def rhoSet (B : Finset (Fin n)) (s : ℕ) : Finset (Finset (Fin n)) :=
  B.powerset.filter fun ρ => ρ.card ≤ s

theorem card_rhoSet (B : Finset (Fin n)) (s b0 : ℕ) (hB : B.card ≤ b0) :
    (rhoSet B s).card ≤ ∑ i ∈ range (s + 1), b0.choose i := by
  classical
  have hsub : rhoSet B s ⊆ (range (s + 1)).biUnion fun i => powersetCard i B := by
    intro ρ hρ
    simp only [rhoSet, mem_filter, mem_powerset] at hρ
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨ρ.card, by omega, hρ.1, rfl⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun i _ => ?_))
  rw [card_powersetCard]
  exact Nat.choose_le_choose i hB

/-- The class bound behind the list estimate. -/
theorem lstR_class (F : Finset (Fin n → Bool)) (A B : Finset (Fin n))
    (Pr : (Fin n → Bool) → Finset (Fin n)) (ρ : Finset (Fin n)) (D : ℕ) :
    ∀ z ∈ univ.filter (fun z => z ∈ lstR F A B Pr ρ z ∧ (lstR F A B Pr ρ z).card < D),
      ((univ.filter (fun z => z ∈ lstR F A B Pr ρ z ∧ (lstR F A B Pr ρ z).card < D)).filter
        fun z' => rstr A z' = rstr A z).card ≤ D := by
  classical
  intro z hz
  have hz' := (mem_filter.1 hz).2
  have hsame : ∀ z', rstr A z' = rstr A z → lstR F A B Pr ρ z' = lstR F A B Pr ρ z := by
    intro z' h
    have hoff : ∀ i ∉ A, z' i = z i := fun i hi => by
      have := congrFun h i; simpa [rstr, hi] using this
    ext y; simp only [lstR, mem_filter]
    constructor
    · rintro ⟨hy, h1, h2⟩; exact ⟨hy, fun i hi => (h1 i hi).trans (hoff i hi), h2⟩
    · rintro ⟨hy, h1, h2⟩; exact ⟨hy, fun i hi => (h1 i hi).trans (hoff i hi).symm, h2⟩
  have hsub : ((univ.filter (fun z => z ∈ lstR F A B Pr ρ z ∧ (lstR F A B Pr ρ z).card < D)).filter
      fun z' => rstr A z' = rstr A z) ⊆ lstR F A B Pr ρ z := by
    intro z' hz''
    simp only [mem_filter, mem_univ, true_and] at hz''
    rw [← hsame z' hz''.2]; exact hz''.1.1
  exact (card_le_card hsub).trans hz'.2.le

/-- The bad event of lem:red for given masks `(B, A)` and word `z`. -/
def EvR (α : ℝ) (m : ℕ) (Pr : (Fin n → Bool) → Finset (Fin n)) (s D : ℕ) (F : Finset (Fin n → Bool))
    (B A : Finset (Fin n)) (z : Fin n → Bool) : Prop :=
  (A.card : ℝ) < α * m / 2 ∨ 2 * (α * m) < A.card ∨
    ∃ ρ ∈ rhoSet B s, z ∈ lstR F A B Pr ρ z ∧ (lstR F A B Pr ρ z).card < D

/-- The comparison bound of lem:red. -/
noncomputable def Qred (α : ℝ) (m : ℕ) (Cρ : ℕ) (D : ℕ) : ℝ :=
  Real.exp (α * m * (1 - 2 * Real.log 2)) + Real.exp (-(α * m * (1 - Real.log 2) / 2))
    + Cρ * D * Real.exp (-(α * m / 2 * Real.log 2))

open Classical in
/-- **lem:red, comparison bound for one fiber and one mask `B`.** -/
theorem red_fiber_bound (F : Finset (Fin n → Bool)) (W B : Finset (Fin n)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) {α : ℝ} {m : ℕ} (hq : ∑ i ∈ W, qR F c i = α * m)
    (Pr : (Fin n → Bool) → Finset (Fin n)) (s D Cρ : ℕ) (hCρ : (rhoSet B s).card ≤ Cρ) :
    ∑ A, ∑ z, Qp F z * (if EvR α m Pr s D F B A z then aW F W c z A else 0)
      ≤ Qred α m Cρ D := by
  have hQp0 : ∀ z, 0 ≤ Qp F z := fun z => prod_nonneg fun i _ => margAt_nonneg' F i _
  have haW0 := aW_nonneg F W hc0 hc1
  set bad : Finset (Fin n) → Prop := fun A => (A.card : ℝ) < α * m / 2 ∨ 2 * (α * m) < A.card
    with hbad
  set Zs : Finset (Fin n) → Finset (Fin n) → Finset (Fin n → Bool) := fun A ρ =>
    univ.filter (fun z => z ∈ lstR F A B Pr ρ z ∧ (lstR F A B Pr ρ z).card < D) with hZs
  -- pointwise split of the indicator
  have hpt : ∀ A z, Qp F z * (if EvR α m Pr s D F B A z then aW F W c z A else 0)
      ≤ (if bad A then Qp F z * aW F W c z A else 0)
        + ∑ ρ ∈ rhoSet B s, (if ¬ bad A ∧ z ∈ Zs A ρ then Qp F z * aW F W c z A else 0) := by
    intro A z
    have hnn : 0 ≤ Qp F z * aW F W c z A := mul_nonneg (hQp0 z) (haW0 z A)
    have hsum0 : 0 ≤ ∑ ρ ∈ rhoSet B s,
        (if ¬ bad A ∧ z ∈ Zs A ρ then Qp F z * aW F W c z A else 0) :=
      sum_nonneg fun ρ _ => by split_ifs <;> first | exact hnn | exact le_rfl
    by_cases hE : EvR α m Pr s D F B A z
    · rw [if_pos hE]
      by_cases hb : bad A
      · rw [if_pos hb]; linarith
      · rw [if_neg hb, zero_add]
        obtain ⟨ρ, hρ, hzl, hcard⟩ : ∃ ρ ∈ rhoSet B s, z ∈ lstR F A B Pr ρ z ∧
            (lstR F A B Pr ρ z).card < D := by
          rcases hE with h | h | h
          · exact absurd (Or.inl h) hb
          · exact absurd (Or.inr h) hb
          · exact h
        have hz : z ∈ Zs A ρ := by simp [hZs, hzl, hcard]
        calc Qp F z * aW F W c z A = (if ¬ bad A ∧ z ∈ Zs A ρ then Qp F z * aW F W c z A else 0) := by
              rw [if_pos ⟨hb, hz⟩]
          _ ≤ _ := single_le_sum (f := fun ρ => if ¬ bad A ∧ z ∈ Zs A ρ then
                Qp F z * aW F W c z A else 0)
                (fun ρ _ => by split_ifs <;> first | exact hnn | exact le_rfl) hρ
    · rw [if_neg hE, mul_zero]
      have : 0 ≤ (if bad A then Qp F z * aW F W c z A else 0) := by
        split_ifs <;> first | exact hnn | exact le_rfl
      linarith
  -- the bad-range part
  have hrange : ∑ A, ∑ z, (if bad A then Qp F z * aW F W c z A else 0)
      ≤ Real.exp (α * m * (1 - 2 * Real.log 2)) + Real.exp (-(α * m * (1 - Real.log 2) / 2)) := by
    have e : ∀ A, ∑ z, (if bad A then Qp F z * aW F W c z A else 0)
        = if bad A then piA F W c A else 0 := by
      intro A; split_ifs
      · exact sum_Qp_aW F W c A
      · simp
    rw [sum_congr rfl fun A _ => e A]
    have hu := chernoff_upper F W hc0 hc1 hq
    have hl := chernoff_lower F W hc0 hc1 hq
    calc ∑ A, (if bad A then piA F W c A else 0)
        ≤ ∑ A, ((if (A.card : ℝ) < α * m / 2 then piA F W c A else 0)
            + (if 2 * (α * m) < A.card then piA F W c A else 0)) := by
          apply sum_le_sum; intro A _
          have h0 := piA_nonneg F W hc0 hc1 A
          simp only [hbad]
          split_ifs <;> first | linarith | (exfalso; tauto)
      _ ≤ _ := by rw [sum_add_distrib]; linarith
  -- the list part
  have hlist : ∑ A, ∑ z, ∑ ρ ∈ rhoSet B s,
      (if ¬ bad A ∧ z ∈ Zs A ρ then Qp F z * aW F W c z A else 0)
      ≤ Cρ * D * Real.exp (-(α * m / 2 * Real.log 2)) := by
    have hA : ∀ A, ∑ z, ∑ ρ ∈ rhoSet B s,
        (if ¬ bad A ∧ z ∈ Zs A ρ then Qp F z * aW F W c z A else 0)
        ≤ (rhoSet B s).card * (D * Real.exp (-(α * m / 2 * Real.log 2)) * piA F W c A) := by
      intro A
      rw [sum_comm]
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum; intro ρ _
      by_cases hb : bad A
      · simp only [hb, not_true_eq_false, false_and, if_false, sum_const_zero]
        have := piA_nonneg F W hc0 hc1 A
        positivity
      · have e : ∑ z, (if ¬ bad A ∧ z ∈ Zs A ρ then Qp F z * aW F W c z A else 0)
            = ∑ z ∈ Zs A ρ, Qp F z * aW F W c z A := by
          rw [← sum_filter]; congr 1; ext z; simp [hb]
        rw [e]
        have hl := list_Qp_aW F W hc0 hc1 A (Zs A ρ) D (lstR_class F A B Pr ρ D)
        have hge : ¬ ((A.card : ℝ) < α * m / 2) := fun h => hb (Or.inl h)
        push_neg at hge
        have hhalf : ((1 : ℝ) / 2) ^ A.card ≤ Real.exp (-(α * m / 2 * Real.log 2)) := by
          rw [one_div, inv_pow, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_nat_mul,
            Real.exp_log (by norm_num), ← Real.exp_neg]
          apply Real.exp_le_exp.2
          have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
          nlinarith
        have h0 := piA_nonneg F W hc0 hc1 A
        calc ∑ z ∈ Zs A ρ, Qp F z * aW F W c z A ≤ D * piA F W c A * (1 / 2) ^ A.card := hl
          _ ≤ D * piA F W c A * Real.exp (-(α * m / 2 * Real.log 2)) :=
              mul_le_mul_of_nonneg_left hhalf (by positivity)
          _ = _ := by ring
    calc _ ≤ ∑ A, ((rhoSet B s).card * (D * Real.exp (-(α * m / 2 * Real.log 2)) * piA F W c A)) :=
          sum_le_sum fun A _ => hA A
      _ = (rhoSet B s).card * D * Real.exp (-(α * m / 2 * Real.log 2)) := by
          rw [← mul_sum, ← mul_sum, sum_piA]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact_mod_cast hCρ
  calc ∑ A, ∑ z, Qp F z * (if EvR α m Pr s D F B A z then aW F W c z A else 0)
      ≤ ∑ A, ∑ z, ((if bad A then Qp F z * aW F W c z A else 0)
        + ∑ ρ ∈ rhoSet B s, (if ¬ bad A ∧ z ∈ Zs A ρ then Qp F z * aW F W c z A else 0)) :=
        sum_le_sum fun A _ => sum_le_sum fun z _ => hpt A z
    _ = ∑ A, ∑ z, (if bad A then Qp F z * aW F W c z A else 0)
        + ∑ A, ∑ z, ∑ ρ ∈ rhoSet B s,
          (if ¬ bad A ∧ z ∈ Zs A ρ then Qp F z * aW F W c z A else 0) := by
        rw [← sum_add_distrib]; apply sum_congr rfl; intro A _; rw [sum_add_distrib]
    _ ≤ _ := by unfold Qred; linarith

end ReadB
