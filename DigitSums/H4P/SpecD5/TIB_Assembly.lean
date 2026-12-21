import DigitSums.H4P.SpecD5.TIB_Nodes

/-!
# H4P.SpecD5.TIB_Assembly — `cor:typeI-bilinear` from the single-`m` node (and the divisor node)

Paper 4 v8, App. L, l.1587–1590 and l.1605–1606: Cauchy–Schwarz over `m ∈ [M, 2M)` and summing
`eq:appJ-single-m` gives `eq:typeI-bilinear`; the "in particular" clause follows from the divisor
moment bound and `M/V ≤ X^{-β/2}`.

Main results:
* `main_of_singleM : SingleMNode b γ a₂ a₁ a₀ → (main clause of Spec_cor_typeI_bilinear)`
* `typeI_bilinear_of_nodes : (∀ …, SingleMNode …) → DivisorNode → Spec_cor_typeI_bilinear`
-/

open Finset MeasureTheory

namespace H4P.SpecD5.TIB

open H4P.SpecHL H4P.SpecD5

lemma continuous_Am (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (X : ℝ) (m : ℕ) (w : ℕ → ℂ) :
    Continuous (Am b γ a₂ a₁ a₀ X m w) := by
  unfold Am
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul (continuous_e.comp (by fun_prop)))

lemma SI_eq (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (X M : ℝ) (a : ℕ → ℂ) (α : ℝ) :
    SI b γ a₂ a₁ a₀ X M a α = ∑ m ∈ dyadM M, a m * Am b γ a₂ a₁ a₀ X m (fun _ => 1) α := by
  unfold SI Am; simp only [one_mul]

lemma SIlog_eq (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (X M : ℝ) (a : ℕ → ℂ) (α : ℝ) :
    SIlog b γ a₂ a₁ a₀ X M a α = ∑ m ∈ dyadM M, a m * Am b γ a₂ a₁ a₀ X m wlog α := by
  unfold SIlog Am wlog; rfl

/-- Cauchy–Schwarz: `‖∑ a_m A_m‖² ≤ (∑ ‖a_m‖²)(∑ ‖A_m‖²)`. -/
lemma cs_sum {ι : Type*} (s : Finset ι) (a A : ι → ℂ) :
    ‖∑ i ∈ s, a i * A i‖ ^ 2 ≤ (∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ‖A i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, a i * A i‖ ≤ ∑ i ∈ s, ‖a i‖ * ‖A i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun i _ => norm_mul _ _)))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖A i‖)
  calc ‖∑ i ∈ s, a i * A i‖ ^ 2 ≤ (∑ i ∈ s, ‖a i‖ * ‖A i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- `#{m : M ≤ m < 2M} ≤ 2M` for `M ≥ 1`. -/
lemma card_dyadM_le (M : ℝ) (hM : 1 ≤ M) : ((dyadM M).card : ℝ) ≤ 2 * M := by
  have hsub : dyadM M ⊆ Finset.Ico ⌈M⌉₊ (⌈M⌉₊ + ⌈M⌉₊) := by
    intro m hm
    unfold dyadM at hm
    rw [Finset.mem_filter] at hm
    rw [Finset.mem_Ico]
    refine ⟨Nat.ceil_le.2 hm.2.1, ?_⟩
    have h1 : (m : ℝ) < 2 * M := hm.2.2
    have h2 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have : (m : ℝ) < ((⌈M⌉₊ + ⌈M⌉₊ : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Ico, Nat.add_sub_cancel] at hc
  have h3 : (⌈M⌉₊ : ℝ) < M + 1 := Nat.ceil_lt_add_one (by linarith)
  have : ((dyadM M).card : ℝ) ≤ ⌈M⌉₊ := by exact_mod_cast hc
  linarith

lemma mem_dyadM {M : ℝ} {m : ℕ} (hm : m ∈ dyadM M) : M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M := by
  unfold dyadM at hm; exact (Finset.mem_filter.1 hm).2

/-- **Main clause from the single-`m` node.** -/
theorem main_of_singleM (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (h : SingleMNode b γ a₂ a₁ a₀) :
    ∃ X₁ : ℝ, 2 ≤ X₁ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 < β → β ≤ 1 →
      ∀ X : ℝ, X₁ ≤ X → ∀ M : ℝ, 1 ≤ M →
        M ≤ min (X ^ ((9 / 20) * delta1Star b γ)) (X ^ β / 6) →
        ∀ (a : ℕ → ℂ) (θ : ℝ),
          bilinLHS b γ a₂ a₁ a₀ X M (X ^ β) a θ
            ≤ C * ((1 / M) * ∑ m ∈ dyadM M, ‖a m‖ ^ 2) * X *
                (X ^ (-(sigmaStar b γ / 41)) + M / X ^ β) := by
  obtain ⟨X₁, hX₁, C, hC, hS⟩ := h
  refine ⟨X₁, hX₁, 4 * C, by positivity, ?_⟩
  intro β hβ0 hβ1 X hX M hM1 hMle a θ
  have hX0 : 0 < X := by linarith
  have hV0 : 0 < X ^ β := Real.rpow_pos_of_pos hX0 β
  set V := X ^ β with hV
  set s := sigmaStar b γ / 41 with hs
  set L := ((Real.log X) ^ 2)⁻¹ with hL
  have hL0 : 0 ≤ L := by positivity
  set Aa : ℝ := ∑ m ∈ dyadM M, ‖a m‖ ^ 2 with hAa
  have hAa0 : 0 ≤ Aa := Finset.sum_nonneg (fun _ _ => by positivity)
  set I := Set.Icc (θ - 1 / (2 * V)) (θ + 1 / (2 * V)) with hI
  set f : ℕ → ℝ → ℝ := fun m α => ‖Am b γ a₂ a₁ a₀ X m (fun _ => 1) α‖ ^ 2 +
      L * ‖Am b γ a₂ a₁ a₀ X m wlog α‖ ^ 2 with hf
  have hfc : ∀ m, Continuous (f m) := fun m =>
    ((continuous_Am b γ a₂ a₁ a₀ X m _).norm.pow 2).add
      (continuous_const.mul ((continuous_Am b γ a₂ a₁ a₀ X m _).norm.pow 2))
  -- pointwise Cauchy–Schwarz
  have hpt : ∀ α ∈ I, ‖SI b γ a₂ a₁ a₀ X M a α‖ ^ 2 + L * ‖SIlog b γ a₂ a₁ a₀ X M a α‖ ^ 2 ≤
      Aa * ∑ m ∈ dyadM M, f m α := by
    intro α _
    rw [SI_eq, SIlog_eq]
    have h1 := cs_sum (dyadM M) a (fun m => Am b γ a₂ a₁ a₀ X m (fun _ => 1) α)
    have h2 := cs_sum (dyadM M) a (fun m => Am b γ a₂ a₁ a₀ X m wlog α)
    simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left h2 hL0]
  have hcontL : Continuous (fun α => ‖SI b γ a₂ a₁ a₀ X M a α‖ ^ 2 +
      L * ‖SIlog b γ a₂ a₁ a₀ X M a α‖ ^ 2) := by
    have e1 : (fun α => SI b γ a₂ a₁ a₀ X M a α) =
        fun α => ∑ m ∈ dyadM M, a m * Am b γ a₂ a₁ a₀ X m (fun _ => 1) α :=
      funext (SI_eq b γ a₂ a₁ a₀ X M a)
    have e2 : (fun α => SIlog b γ a₂ a₁ a₀ X M a α) =
        fun α => ∑ m ∈ dyadM M, a m * Am b γ a₂ a₁ a₀ X m wlog α :=
      funext (SIlog_eq b γ a₂ a₁ a₀ X M a)
    have c1 : Continuous (fun α => SI b γ a₂ a₁ a₀ X M a α) := by
      rw [e1]; exact continuous_finsetSum _ (fun m _ => continuous_const.mul (continuous_Am ..))
    have c2 : Continuous (fun α => SIlog b γ a₂ a₁ a₀ X M a α) := by
      rw [e2]; exact continuous_finsetSum _ (fun m _ => continuous_const.mul (continuous_Am ..))
    exact (c1.norm.pow 2).add (continuous_const.mul (c2.norm.pow 2))
  have hstep1 : bilinLHS b γ a₂ a₁ a₀ X M V a θ ≤ ∫ α in I, Aa * ∑ m ∈ dyadM M, f m α :=
    setIntegral_mono_on hcontL.integrableOn_Icc
      (continuous_const.mul (continuous_finsetSum _ (fun m _ => hfc m))).integrableOn_Icc
      measurableSet_Icc hpt
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _
    (fun m _ => (hfc m).integrableOn_Icc)] at hstep1
  -- each single-m integral
  have hsingle : ∀ m ∈ dyadM M, ∫ α in I, f m α ≤ 2 * C * (X / M ^ 2) * (X ^ (-s) + M / V) := by
    intro m hm
    obtain ⟨hMm, hm2M⟩ := mem_dyadM hm
    have hm1 : 1 ≤ m := by exact_mod_cast (le_trans hM1 hMm)
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hA : (m : ℝ) < 2 * X ^ ((9 / 20) * delta1Star b γ) := by
      have := min_le_left _ _ |>.trans' hMle; linarith
    have hB : (m : ℝ) < V / 3 := by
      have := min_le_right _ _ |>.trans' hMle; linarith
    have := hS β hβ0 hβ1 X hX m hm1 hA hB θ
    unfold singleLHS at this
    refine le_trans this ?_
    have hXs : 0 ≤ X ^ (-s) := Real.rpow_nonneg hX0.le _
    have e1 : X / (m : ℝ) ^ 2 ≤ X / M ^ 2 :=
      div_le_div_of_nonneg_left hX0.le (by positivity) (pow_le_pow_left₀ (by linarith) hMm 2)
    have e2 : X ^ (-s) + (m : ℝ) / V ≤ 2 * (X ^ (-s) + M / V) := by
      have : (m : ℝ) / V ≤ 2 * M / V := div_le_div_of_nonneg_right (by linarith) hV0.le
      rw [mul_div_assoc] at this; nlinarith [div_nonneg (by linarith : (0:ℝ) ≤ M) hV0.le]
    have e3 : 0 ≤ X ^ (-s) + (m : ℝ) / V := by positivity
    calc C * (X / (m : ℝ) ^ 2) * (X ^ (-s) + m / V)
        ≤ C * (X / M ^ 2) * (2 * (X ^ (-s) + M / V)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left e1 hC) e2 e3 (by positivity)
      _ = 2 * C * (X / M ^ 2) * (X ^ (-s) + M / V) := by ring
  have hsum : ∑ m ∈ dyadM M, ∫ α in I, f m α ≤
      ((dyadM M).card : ℝ) * (2 * C * (X / M ^ 2) * (X ^ (-s) + M / V)) := by
    rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ hsingle
  have hcard := card_dyadM_le M hM1
  have hK0 : 0 ≤ 2 * C * (X / M ^ 2) * (X ^ (-s) + M / V) := by positivity
  have hM0 : 0 < M := by linarith
  calc bilinLHS b γ a₂ a₁ a₀ X M V a θ ≤ Aa * ∑ m ∈ dyadM M, ∫ α in I, f m α := hstep1
    _ ≤ Aa * (2 * M * (2 * C * (X / M ^ 2) * (X ^ (-s) + M / V))) := by
        apply mul_le_mul_of_nonneg_left _ hAa0
        exact hsum.trans (mul_le_mul_of_nonneg_right hcard hK0)
    _ = 4 * C * (1 / M * Aa) * X * (X ^ (-s) + M / V) := by
        field_simp; ring

/-- **"In particular" clause from the main clause and the divisor node.** -/
theorem particular_of_main (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ)
    (hmain : ∃ X₁ : ℝ, 2 ≤ X₁ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 < β → β ≤ 1 →
      ∀ X : ℝ, X₁ ≤ X → ∀ M : ℝ, 1 ≤ M →
        M ≤ min (X ^ ((9 / 20) * delta1Star b γ)) (X ^ β / 6) →
        ∀ (a : ℕ → ℂ) (θ : ℝ),
          bilinLHS b γ a₂ a₁ a₀ X M (X ^ β) a θ
            ≤ C * ((1 / M) * ∑ m ∈ dyadM M, ‖a m‖ ^ 2) * X *
                (X ^ (-(sigmaStar b γ / 41)) + M / X ^ β))
    (hD : DivisorNode) :
    ∃ (X₁ : ℝ → ℝ) (C : ℕ → ℝ), ∀ β : ℝ, 0 < β → β ≤ 1 → ∀ k : ℕ, 1 ≤ k →
      ∀ X : ℝ, X₁ β ≤ X → ∀ M : ℝ, 1 ≤ M →
        M ≤ X ^ (min ((9 / 20) * delta1Star b γ) (β / 2)) →
        ∀ a : ℕ → ℂ, (∀ m ∈ dyadM M, ‖a m‖ ≤ (tauK k m : ℝ)) → ∀ θ : ℝ,
          bilinLHS b γ a₂ a₁ a₀ X M (X ^ β) a θ
            ≤ C k * Real.log X ^ (k ^ 2 - 1) * X ^ (1 - min (sigmaStar b γ / 41) (β / 2)) := by
  obtain ⟨X₁, hX₁, C, hC, hmain⟩ := hmain
  classical
  refine ⟨fun β => max X₁ (max ((6 : ℝ) ^ (2 / β)) (Real.exp 1)),
    fun k => if h : 1 ≤ k then 2 * C * Classical.choose (hD k h) * 3 ^ (k ^ 2 - 1) else 0, ?_⟩
  intro β hβ0 hβ1 k hk X hX M hM1 hMle a ha θ
  simp only [dif_pos hk]
  obtain ⟨hD0, hDb⟩ := Classical.choose_spec (hD k hk)
  set D := Classical.choose (hD k hk)
  have hXX₁ : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX6 : (6 : ℝ) ^ (2 / β) ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXe : Real.exp 1 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX1 : 1 ≤ X := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hXe
  have hX0 : 0 < X := by linarith
  have hlogX : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hXe
  set s := sigmaStar b γ / 41
  set μ := min ((9 / 20) * delta1Star b γ) (β / 2)
  have hM9 : M ≤ X ^ ((9 / 20) * delta1Star b γ) :=
    hMle.trans (Real.rpow_le_rpow_of_exponent_le hX1 (min_le_left _ _))
  have hMb : M ≤ X ^ (β / 2) := hMle.trans (Real.rpow_le_rpow_of_exponent_le hX1 (min_le_right _ _))
  have hXb2 : (6 : ℝ) ≤ X ^ (β / 2) := by
    have : ((6 : ℝ) ^ (2 / β)) ^ (β / 2) = 6 := by
      rw [← Real.rpow_mul (by norm_num), show 2 / β * (β / 2) = 1 by field_simp, Real.rpow_one]
    rw [← this]; exact Real.rpow_le_rpow (by positivity) hX6 (by positivity)
  have hXb : X ^ β = X ^ (β / 2) * X ^ (β / 2) := by
    rw [← Real.rpow_add hX0]; ring_nf
  have hM6 : M ≤ X ^ β / 6 := by
    rw [hXb]; nlinarith [Real.rpow_pos_of_pos hX0 (β / 2)]
  have hmain' := hmain β hβ0 hβ1 X hXX₁ M hM1 (le_min hM9 hM6) a θ
  -- the coefficient average
  have hMX : M ≤ X := hMb.trans (by
    calc X ^ (β / 2) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one X)
  have hM0 : 0 < M := by linarith
  have hAa : (1 / M) * ∑ m ∈ dyadM M, ‖a m‖ ^ 2 ≤ D * (3 * Real.log X) ^ (k ^ 2 - 1) := by
    have h1 : ∑ m ∈ dyadM M, ‖a m‖ ^ 2 ≤ ∑ m ∈ dyadM M, ((tauK k m : ℝ)) ^ 2 :=
      Finset.sum_le_sum (fun m hm => pow_le_pow_left₀ (norm_nonneg _) (ha m hm) 2)
    have h2 := hDb M hM1
    have hlog2M : Real.log (2 * M) + 1 ≤ 3 * Real.log X := by
      rw [Real.log_mul (by norm_num) hM0.ne']
      have := Real.log_le_log hM0 hMX
      have : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      linarith
    have hlog2M0 : 0 ≤ Real.log (2 * M) + 1 := by
      have : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
      linarith
    have h3 : (Real.log (2 * M) + 1) ^ (k ^ 2 - 1) ≤ (3 * Real.log X) ^ (k ^ 2 - 1) :=
      pow_le_pow_left₀ hlog2M0 hlog2M _
    rw [one_div, inv_mul_le_iff₀ hM0]
    calc ∑ m ∈ dyadM M, ‖a m‖ ^ 2 ≤ D * M * (Real.log (2 * M) + 1) ^ (k ^ 2 - 1) := h1.trans h2
      _ ≤ D * M * (3 * Real.log X) ^ (k ^ 2 - 1) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = M * (D * (3 * Real.log X) ^ (k ^ 2 - 1)) := by ring
  -- the saving
  set ν := min s (β / 2) with hν
  have hsav : X ^ (-s) + M / X ^ β ≤ 2 * X ^ (-ν) := by
    have e1 : X ^ (-s) ≤ X ^ (-ν) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left s (β / 2)])
    have e2 : M / X ^ β ≤ X ^ (-ν) := by
      have hpos : 0 < X ^ β := Real.rpow_pos_of_pos hX0 β
      have : M / X ^ β ≤ X ^ (β / 2) / X ^ β := div_le_div_of_nonneg_right hMb hpos.le
      refine this.trans ?_
      rw [← Real.rpow_sub hX0]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right s (β / 2)])
    linarith
  have hXν : X * X ^ (-ν) = X ^ (1 - ν) := by
    rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
  have hlogpow : (3 * Real.log X) ^ (k ^ 2 - 1) = 3 ^ (k ^ 2 - 1) * Real.log X ^ (k ^ 2 - 1) :=
    mul_pow _ _ _
  have hS0 : 0 ≤ X ^ (-s) + M / X ^ β := by positivity
  have hA0 : 0 ≤ (1 / M) * ∑ m ∈ dyadM M, ‖a m‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))
  calc bilinLHS b γ a₂ a₁ a₀ X M (X ^ β) a θ
      ≤ C * ((1 / M) * ∑ m ∈ dyadM M, ‖a m‖ ^ 2) * X * (X ^ (-s) + M / X ^ β) := hmain'
    _ ≤ C * (D * (3 * Real.log X) ^ (k ^ 2 - 1)) * X * (2 * X ^ (-ν)) := by
        apply mul_le_mul _ hsav hS0 (by positivity)
        apply mul_le_mul_of_nonneg_right _ hX0.le
        exact mul_le_mul_of_nonneg_left hAa hC
    _ = 2 * C * D * 3 ^ (k ^ 2 - 1) * Real.log X ^ (k ^ 2 - 1) * (X * X ^ (-ν)) := by
        rw [hlogpow]; ring
    _ = _ := by rw [hXν]

/-- **`cor:typeI-bilinear` from the two named nodes.** -/
theorem typeI_bilinear_of_nodes
    (hS : ∀ (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ), 2 ≤ b → NonRes b γ → 1 ≤ a₂ →
      SingleMNode b γ a₂ a₁ a₀)
    (hD : DivisorNode) : Spec_cor_typeI_bilinear := by
  intro b γ a₂ a₁ a₀ hb hγ ha₂
  have hmain := main_of_singleM b γ a₂ a₁ a₀ (hS b γ a₂ a₁ a₀ hb hγ ha₂)
  refine ⟨?_, particular_of_main b γ a₂ a₁ a₀ hmain hD⟩
  obtain ⟨X₁, hX₁, C, -, h⟩ := hmain
  exact ⟨X₁, hX₁, C, h⟩

end H4P.SpecD5.TIB
