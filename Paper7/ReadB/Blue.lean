/-
  ReadB/Blue.lean — lem:blue (paper §7.4), the comparison bound in one fiber.

  F is a fiber (words agreeing off V), Q_F = ∏_i margAt F i is the product of its one-site
  marginals (the comparison law), and B ⊆ V is a random mask containing each i ∈ V with
  probability ω.  For a family of pairs (A', π) and a map z ↦ P(z) (the blue tested set), the
  list of z is L(A',π,B,z) = {z' ∈ F : z' = z on V∖B, P(z') ∩ A' = π}.  We prove
      E_B Q_F(∃ (A',π): z ∈ L(A',π,B,z), |L| < D) ≤ #pairs · D · exp(-ω Σ_{i∈V} p_i),
  with p_i = min(marg, 1 - marg); the paper's bound E_B exp(-Σ_B p_i) ≤ exp(-ω Σ p_i / 2) is
  replaced by the exact identity E_B ∏_{i∈B} (1 - p_i) = ∏_{i∈V} (1 - ω p_i).
-/
import Mathlib
import ReadB.Entropy

open Finset Real

namespace ReadB

variable {n : ℕ}

/-- The comparison law: product of the one-site marginals of `F`. -/
noncomputable def Qp (F : Finset (Fin n → Bool)) (z : Fin n → Bool) : ℝ := ∏ i, margAt F i (z i)

/-- Minority marginal `p_i`. -/
noncomputable def pmin (F : Finset (Fin n → Bool)) (i : Fin n) : ℝ := min (marg F i) (1 - marg F i)

theorem margAt_nonneg' (F : Finset (Fin n → Bool)) (i : Fin n) (a : Bool) : 0 ≤ margAt F i a := by
  unfold margAt; split_ifs
  · exact marg_nonneg F i
  · linarith [marg_le_one F i]

theorem margAt_le_one_sub_pmin (F : Finset (Fin n → Bool)) (i : Fin n) (a : Bool) :
    margAt F i a ≤ 1 - pmin F i := by
  unfold margAt pmin; split_ifs
  · linarith [min_le_right (marg F i) (1 - marg F i)]
  · linarith [min_le_left (marg F i) (1 - marg F i)]

theorem pmin_nonneg (F : Finset (Fin n → Bool)) (i : Fin n) : 0 ≤ pmin F i :=
  le_min (marg_nonneg F i) (by linarith [marg_le_one F i])

theorem pmin_le_half (F : Finset (Fin n → Bool)) (i : Fin n) : pmin F i ≤ 1 / 2 := by
  unfold pmin
  rcases le_total (marg F i) (1 - marg F i) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- `Q_F(z) ≤ (∏_{i ∉ B} margAt(z_i)) · ∏_{i∈B} (1 - p_i)`. -/
theorem Qp_le (F : Finset (Fin n → Bool)) (B : Finset (Fin n)) (z : Fin n → Bool) :
    Qp F z ≤ (∏ i ∈ Bᶜ, margAt F i (z i)) * ∏ i ∈ B, (1 - pmin F i) := by
  unfold Qp
  rw [← prod_mul_prod_compl B, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => margAt_nonneg' F i _)
  exact prod_le_prod₀ (fun i _ => margAt_nonneg' F i _) (fun i _ => margAt_le_one_sub_pmin F i _)

/-- Restriction to the complement of `B` (bits on `B` set to `false`). -/
def rstr (B : Finset (Fin n)) (z : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ B then false else z i

/-- If every restriction class of `Z` has at most `D` elements, then
`Σ_{z∈Z} ∏_{i∉B} margAt(z_i) ≤ D`. -/
theorem sum_off_le (F : Finset (Fin n → Bool)) (B : Finset (Fin n)) (Z : Finset (Fin n → Bool))
    (D : ℕ) (hD : ∀ z ∈ Z, (Z.filter fun z' => rstr B z' = rstr B z).card ≤ D) :
    ∑ z ∈ Z, ∏ i ∈ Bᶜ, margAt F i (z i) ≤ D := by
  classical
  set f : (Fin n → Bool) → ℝ := fun y => ∏ i ∈ Bᶜ, margAt F i (y i) with hf
  have hfr : ∀ z, ∏ i ∈ Bᶜ, margAt F i (z i) = f (rstr B z) := by
    intro z; simp only [hf, rstr]
    apply prod_congr rfl; intro i hi; rw [if_neg (mem_compl.1 hi)]
  have hf0 : ∀ y, 0 ≤ f y := fun y => prod_nonneg fun i _ => margAt_nonneg' F i _
  rw [sum_congr rfl fun z _ => hfr z,
    ← sum_fiberwise_of_maps_to (s := Z) (t := Z.image (rstr B)) (g := rstr B)
      (fun z hz => mem_image_of_mem _ hz)]
  have h1 : ∀ y ∈ Z.image (rstr B), ∑ z ∈ Z.filter (fun z => rstr B z = y), f (rstr B z)
      ≤ D * f y := by
    intro y hy
    obtain ⟨z0, hz0, rfl⟩ := mem_image.1 hy
    rw [sum_congr rfl fun z hz => by rw [(mem_filter.1 hz).2], sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD z0 hz0) (hf0 _)
  calc _ ≤ ∑ y ∈ Z.image (rstr B), (D : ℝ) * f y := sum_le_sum h1
    _ = D * ∑ y ∈ Z.image (rstr B), f y := by rw [mul_sum]
    _ ≤ D * 1 := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        -- Σ over restricted words ≤ Σ_y ∏_i g_i(y_i) = 1
        set g : Fin n → Bool → ℝ := fun i a =>
          if i ∈ B then (if a = false then 1 else 0) else margAt F i a with hg
        have hgy : ∀ y ∈ Z.image (rstr B), f y = ∏ i, g i (y i) := by
          intro y hy
          obtain ⟨z, _, rfl⟩ := mem_image.1 hy
          have h1 : ∏ i ∈ B, g i (rstr B z i) = 1 :=
            prod_eq_one fun i hi => by simp [hg, rstr, hi]
          have h2 : ∏ i ∈ Bᶜ, g i (rstr B z i) = ∏ i ∈ Bᶜ, margAt F i (rstr B z i) :=
            prod_congr rfl fun i hi => by simp [hg, mem_compl.1 hi]
          show ∏ i ∈ Bᶜ, margAt F i (rstr B z i) = ∏ i, g i (rstr B z i)
          rw [← prod_mul_prod_compl B, h1, h2, one_mul]
        rw [sum_congr rfl hgy]
        calc ∑ y ∈ Z.image (rstr B), ∏ i, g i (y i) ≤ ∑ y : Fin n → Bool, ∏ i, g i (y i) := by
              apply sum_le_univ_sum_of_nonneg
              intro y; apply prod_nonneg; intro i _
              simp only [hg]; split_ifs <;> first | exact margAt_nonneg' F i _ | norm_num
          _ = ∏ i, ∑ a, g i a := (Fintype.prod_sum _).symm
          _ = 1 := by
              apply prod_eq_one; intro i _
              by_cases hi : i ∈ B
              · simp [hg, hi, Fintype.sum_bool]
              · simp [hg, hi, Fintype.sum_bool, margAt]
    _ = D := mul_one _

/-- Mask average: `Σ_{B ⊆ V} ω^|B| (1-ω)^{|V∖B|} ∏_{i∈B} (1 - p_i) = ∏_{i∈V} (1 - ω p_i)`. -/
theorem sum_mask_prod (V : Finset (Fin n)) (ω : ℝ) (p : Fin n → ℝ) :
    ∑ B ∈ V.powerset, ω ^ B.card * (1 - ω) ^ (V \ B).card * ∏ i ∈ B, (1 - p i)
      = ∏ i ∈ V, (1 - ω * p i) := by
  have := prod_add (fun i => ω * (1 - p i)) (fun _ => 1 - ω) V
  rw [show (∏ i ∈ V, (ω * (1 - p i) + (1 - ω))) = ∏ i ∈ V, (1 - ω * p i) from
    prod_congr rfl fun i _ => by ring] at this
  rw [this]
  apply sum_congr rfl; intro B _
  rw [prod_mul_distrib, prod_const, prod_const]; ring

theorem prod_one_sub_le_exp (V : Finset (Fin n)) {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    ∏ i ∈ V, (1 - ω * p i) ≤ Real.exp (-(ω * ∑ i ∈ V, p i)) := by
  rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
  apply prod_le_prod₀
  · intro i _; nlinarith [hp1 i, hp0 i]
  · intro i _; have := Real.add_one_le_exp (-(ω * p i)); linarith

/-- The list of `z` for the pair `(A', π)` and the mask `B`. -/
def lst (F : Finset (Fin n → Bool)) (V B : Finset (Fin n)) (Pb : (Fin n → Bool) → Finset (Fin n))
    (q : Finset (Fin n) × Finset (Fin n)) (z : Fin n → Bool) : Finset (Fin n → Bool) :=
  F.filter fun z' => (∀ i ∈ V \ B, z' i = z i) ∧ Pb z' ∩ q.1 = q.2

/-- **lem:blue, comparison bound in one fiber.** -/
theorem blue_comparison (F : Finset (Fin n → Bool)) (V : Finset (Fin n))
    (hFV : ∀ y ∈ F, ∀ z ∈ F, ∀ i ∉ V, y i = z i) (Pb : (Fin n → Bool) → Finset (Fin n))
    (Pairs : Finset (Finset (Fin n) × Finset (Fin n))) (D : ℕ) {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω1 : ω ≤ 1) :
    ∑ B ∈ V.powerset, ω ^ B.card * (1 - ω) ^ (V \ B).card *
      ∑ z ∈ F.filter (fun z => ∃ q ∈ Pairs, z ∈ lst F V B Pb q z ∧ (lst F V B Pb q z).card < D),
        Qp F z
      ≤ Pairs.card * D * Real.exp (-(ω * ∑ i ∈ V, pmin F i)) := by
  classical
  have hQ0 : ∀ z, 0 ≤ Qp F z := fun z => prod_nonneg fun i _ => margAt_nonneg' F i _
  -- for each B and q, the bad set has mass ≤ D ∏_{i∈B}(1-p_i)
  have hq : ∀ B ∈ V.powerset, ∀ q ∈ Pairs,
      ∑ z ∈ F.filter (fun z => z ∈ lst F V B Pb q z ∧ (lst F V B Pb q z).card < D), Qp F z
        ≤ D * ∏ i ∈ B, (1 - pmin F i) := by
    intro B hB q _
    set Z := F.filter (fun z => z ∈ lst F V B Pb q z ∧ (lst F V B Pb q z).card < D) with hZ
    have hBV : B ⊆ V := mem_powerset.1 hB
    have hlst : ∀ z ∈ F, ∀ z' ∈ F, rstr B z' = rstr B z → lst F V B Pb q z' = lst F V B Pb q z := by
      intro z hz z' hz' h
      unfold lst
      congr 1; ext y
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun i hi => ?_, h2⟩
        have := congrFun h i
        simp only [rstr, (mem_sdiff.1 hi).2, if_false] at this
        rw [h1 i hi, this]
      · rintro ⟨h1, h2⟩
        refine ⟨fun i hi => ?_, h2⟩
        have := congrFun h i
        simp only [rstr, (mem_sdiff.1 hi).2, if_false] at this
        rw [h1 i hi, this]
    have hcls : ∀ z ∈ Z, (Z.filter fun z' => rstr B z' = rstr B z).card ≤ D := by
      intro z hz
      obtain ⟨hzF, _, hzc⟩ := mem_filter.1 hz
      refine le_trans (card_le_card ?_) hzc.le
      intro z' hz'
      obtain ⟨hz'Z, hr⟩ := mem_filter.1 hz'
      obtain ⟨hz'F, hz'L, _⟩ := mem_filter.1 hz'Z
      rw [← hlst z hzF z' hz'F hr]; exact hz'L
    calc ∑ z ∈ Z, Qp F z ≤ ∑ z ∈ Z, (∏ i ∈ Bᶜ, margAt F i (z i)) * ∏ i ∈ B, (1 - pmin F i) :=
          sum_le_sum fun z _ => Qp_le F B z
      _ = (∑ z ∈ Z, ∏ i ∈ Bᶜ, margAt F i (z i)) * ∏ i ∈ B, (1 - pmin F i) := by rw [sum_mul]
      _ ≤ D * ∏ i ∈ B, (1 - pmin F i) :=
          mul_le_mul_of_nonneg_right (sum_off_le F B Z D hcls)
            (prod_nonneg fun i _ => by linarith [pmin_le_half F i])
  have hB : ∀ B ∈ V.powerset,
      ∑ z ∈ F.filter (fun z => ∃ q ∈ Pairs, z ∈ lst F V B Pb q z ∧ (lst F V B Pb q z).card < D),
        Qp F z ≤ Pairs.card * D * ∏ i ∈ B, (1 - pmin F i) := by
    intro B hBm
    set cond := fun q z => z ∈ lst F V B Pb q z ∧ (lst F V B Pb q z).card < D with hcond
    calc _ ≤ ∑ z ∈ F.filter (fun z => ∃ q ∈ Pairs, cond q z),
            ∑ q ∈ Pairs, (if cond q z then Qp F z else 0) := by
          apply sum_le_sum; intro z hz
          obtain ⟨q, hq', hc⟩ := (mem_filter.1 hz).2
          have := single_le_sum (f := fun q => if cond q z then Qp F z else 0)
            (fun q _ => by split_ifs; exacts [hQ0 z, le_rfl]) hq'
          rw [if_pos hc] at this; exact this
      _ ≤ ∑ z ∈ F, ∑ q ∈ Pairs, (if cond q z then Qp F z else 0) := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro z _ _; exact sum_nonneg fun q _ => by split_ifs; exacts [hQ0 z, le_rfl]
      _ = ∑ q ∈ Pairs, ∑ z ∈ F.filter (fun z => cond q z), Qp F z := by
          rw [sum_comm]; apply sum_congr rfl; intro q _; rw [sum_filter]
      _ ≤ ∑ _q ∈ Pairs, (D : ℝ) * ∏ i ∈ B, (1 - pmin F i) := sum_le_sum fun q hq' => hq B hBm q hq'
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  calc _ ≤ ∑ B ∈ V.powerset, ω ^ B.card * (1 - ω) ^ (V \ B).card *
          (Pairs.card * D * ∏ i ∈ B, (1 - pmin F i)) := by
        apply sum_le_sum; intro B hBm
        exact mul_le_mul_of_nonneg_left (hB B hBm) (by
          have : 0 ≤ 1 - ω := by linarith
          positivity)
    _ = Pairs.card * D * ∑ B ∈ V.powerset, ω ^ B.card * (1 - ω) ^ (V \ B).card *
          ∏ i ∈ B, (1 - pmin F i) := by
        rw [mul_sum]; apply sum_congr rfl; intro B _; ring
    _ = Pairs.card * D * ∏ i ∈ V, (1 - ω * pmin F i) := by rw [sum_mask_prod]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (prod_one_sub_le_exp V hω0 hω1 _ (pmin_nonneg F) (fun i => by linarith [pmin_le_half F i]))
        (by positivity)

/-- **lem:minority for a fiber**: restricting the words of `F` (which agree off `V`) to `V`. -/
theorem minority_fiber (F : Finset (Fin n → Bool)) (hF : F.Nonempty) (V : Finset (Fin n))
    (hFV : ∀ y ∈ F, ∀ z ∈ F, ∀ i ∉ V, y i = z i) {μ κ : ℝ} (hμ : 0 < μ) (hκ : 0 ≤ κ)
    (hV : (V.card : ℝ) ≤ 2 * μ) (hlog : κ * μ ≤ Real.log F.card) :
    κ ^ 2 * μ / 8 ≤ ∑ i ∈ V, pmin F i := by
  classical
  set r : (Fin n → Bool) → (V → Bool) := fun z i => z i with hr
  have hinj : Set.InjOn r F := by
    intro y hy z hz h
    funext i
    by_cases hi : i ∈ V
    · exact congrFun h ⟨i, hi⟩
    · exact hFV y hy z hz i hi
  set F' := F.image r with hF'
  have hcard : F'.card = F.card := card_image_of_injOn hinj
  have hF'ne : F'.Nonempty := hF.image r
  have hmarg : ∀ i : V, marg F' i = marg F i := by
    intro i
    unfold marg
    rw [hcard]
    congr 2
    have : F'.filter (fun w => w i = true) = (F.filter fun z => z i.1 = true).image r := by
      rw [hF', filter_image]
    rw [this, card_image_of_injOn (hinj.mono (by intro z hz; exact (mem_filter.1 hz).1))]
  have hm := minority F' hF'ne hμ hκ (by simpa using hV) (by rw [hcard]; exact hlog)
  calc κ ^ 2 * μ / 8 ≤ ∑ i : V, min (marg F' i) (1 - marg F' i) := hm
    _ = ∑ i : V, pmin F i := by
        apply sum_congr rfl; intro i _; rw [hmarg]; rfl
    _ = ∑ i ∈ V, pmin F i := sum_coe_sort V (pmin F)

/-- The pairs `(A', π)` with `A' ⊆ V`, `|A'| ≤ a`, `π ⊆ A'`. -/
def pairsB (V : Finset (Fin n)) (a : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (V.powerset.filter fun A => A.card ≤ a).biUnion fun A => A.powerset.image fun P0 => (A, P0)

theorem card_pairsB (V : Finset (Fin n)) (a : ℕ) :
    (pairsB V a).card ≤ ∑ i ∈ range (a + 1), V.card.choose i * 2 ^ i := by
  unfold pairsB
  have h3 : ((V.powerset.filter fun A => A.card ≤ a).biUnion fun A =>
      A.powerset.image fun P0 => (A, P0)).card
      ≤ ∑ A ∈ V.powerset.filter (fun A => A.card ≤ a), 2 ^ A.card := by
    refine card_biUnion_le.trans (sum_le_sum fun A _ => ?_)
    exact card_image_le.trans (by rw [card_powerset])
  have h4 : ∑ A ∈ V.powerset.filter (fun A => A.card ≤ a), 2 ^ A.card
      ≤ ∑ i ∈ range (a + 1), V.card.choose i * 2 ^ i := by
    rw [sum_filter, sum_powerset_apply_card (fun c => if c ≤ a then 2 ^ c else 0)]
    simp only [smul_eq_mul, mul_ite, mul_zero]
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro c hc
      simp only [mem_filter, mem_range] at hc ⊢
      omega
    · intro _ _ _; exact Nat.zero_le _
  exact h3.trans h4

/-- **lem:blue in one good fiber** (`|V| = m`, `log |F| ≥ m/2`): the comparison probability of a
short list for some `A' ⊆ V` with `|A'| ≤ a` is at most `(Σ_{i≤a} C(m,i)2^i) · D · e^{-ωm/32}`. -/
theorem blue_fiber_bound (F : Finset (Fin n → Bool)) (hF : F.Nonempty) (V : Finset (Fin n))
    (hFV : ∀ y ∈ F, ∀ z ∈ F, ∀ i ∉ V, y i = z i) {m : ℕ} (hVm : V.card = m) (hm : 0 < m)
    (hlog : (m : ℝ) / 2 ≤ Real.log F.card) (Pb : (Fin n → Bool) → Finset (Fin n)) (a D : ℕ)
    {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    ∑ B ∈ V.powerset, ω ^ B.card * (1 - ω) ^ (V \ B).card *
      ∑ z ∈ F.filter (fun z => ∃ q ∈ pairsB V a, z ∈ lst F V B Pb q z ∧
          (lst F V B Pb q z).card < D), Qp F z
      ≤ (∑ i ∈ range (a + 1), m.choose i * 2 ^ i : ℕ) * D * Real.exp (-(ω * m / 32)) := by
  have hc := blue_comparison F V hFV Pb (pairsB V a) D hω0 hω1
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hmin := minority_fiber F hF V hFV (μ := m) (κ := 1 / 2) hmr (by norm_num)
    (by rw [hVm]; linarith) (by linarith)
  have hP : ((pairsB V a).card : ℝ) ≤ (∑ i ∈ range (a + 1), m.choose i * 2 ^ i : ℕ) := by
    have := card_pairsB V a; rw [hVm] at this; exact_mod_cast this
  refine hc.trans ?_
  have hexp : Real.exp (-(ω * ∑ i ∈ V, pmin F i)) ≤ Real.exp (-(ω * m / 32)) := by
    apply Real.exp_le_exp.2
    have : (1 / 2 : ℝ) ^ 2 * m / 8 = m / 32 := by ring
    rw [this] at hmin
    nlinarith
  calc ((pairsB V a).card : ℝ) * D * Real.exp (-(ω * ∑ i ∈ V, pmin F i))
      ≤ (∑ i ∈ range (a + 1), m.choose i * 2 ^ i : ℕ) * D * Real.exp (-(ω * m / 32)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg _)) hexp
          (Real.exp_pos _).le (by positivity)

end ReadB
