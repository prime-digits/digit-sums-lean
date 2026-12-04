/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L011 (Package 3 — Tier C shared tool T-GCS continuous-to-discrete step,
`BLUEPRINT.md` §3, used in D11 §5.3 and D12 §5):
1. **Grid Lift & Exact Carry-Shift Decomposition**:
   - `gridIdx M x := (⌊(M : ℝ) * Int.fract x⌋ : ZMod M)` and `gridLift M φ x := φ (gridIdx M x)`.
   - `gridIdx_add_int`, `gridLift_add_int`: exact `1`-periodicity on `ℝ/ℤ`.
   - `gridIdx_cell_sum`: exact carry-shift identity on each grid cell.
2. **Finer-Grid Refinement (`ℤ/(L M)ℤ` → `ℤ/Mℤ`)**:
   - `finerGrid_gowers_shift_le`: `‖gip k (L * M) (fun ω t => φ (gridProj L M (t + c ω)))‖ ≤ L^{k+1} * lam k M φ`.
   - `finerGrid_gowersCycPow_le`: `gowersCycPow k (L * M) (fun t => φ (gridProj L M t)) ≤ gowersCycPow k M φ`.
3. **Continuous-to-Discrete Gowers–Cauchy–Schwarz on `(ℝ/ℤ)^{k+1}`**:
   - `integral_Ico_subdivide`, `integral_pi_Ico_subdivide`: exact `1`-D and `n`-D Lebesgue
     subdivision of `[0, 1)^n` into `M^n` sub-cubes.
   - `contGowersIntegral_eq_avg_gip`: exact identity reducing the continuous Gowers integral
     of `gridLift M φ` (with arbitrary real vertex shifts `α_ω`) to the average over
     fractional parts `u ∈ [0, 1)^{k+1}` of discrete shifted Gowers inner products `gip k M`.
   - `contGowersIntegral_shift_norm_le`: `‖contGowersIntegral k M φ α‖ ≤ gowersCycPow k M φ`
     with constant `1`, for every `k ≥ 1`, `M ≥ 1`, `φ : ZMod M → ℂ`, and `α : (Fin k → Bool) → ℝ`.
   - `contGowersIntegral_norm_le`: specialization at `α = 0`.
-/
import Mathlib
import DigitSums.D12GowersCS

set_option autoImplicit false

namespace DigitSums.TierCGowersCont

open Finset BigOperators MeasureTheory DigitSums.D12Gowers DigitSums.D12GowersCS

/-! ## 1. Grid Lift on `ℝ/ℤ` and Exact Carry-Shift Decomposition -/

/-- The discrete grid index `⌊M · {x}⌋ ∈ ℤ/Mℤ` of a real number `x` on a uniform `M`-grid. -/
noncomputable def gridIdx (M : ℕ) (x : ℝ) : ZMod M :=
  (⌊(M : ℝ) * Int.fract x⌋ : ZMod M)

/-- Piecewise-constant `1`-periodic lift of `φ : ZMod M → ℂ` to `ℝ/ℤ`. -/
noncomputable def gridLift (M : ℕ) (φ : ZMod M → ℂ) (x : ℝ) : ℂ :=
  φ (gridIdx M x)

lemma gridIdx_add_int (M : ℕ) (x : ℝ) (n : ℤ) :
    gridIdx M (x + (n : ℝ)) = gridIdx M x := by
  simp [gridIdx, Int.fract_add_intCast]

lemma gridLift_add_int (M : ℕ) (φ : ZMod M → ℂ) (x : ℝ) (n : ℤ) :
    gridLift M φ (x + (n : ℝ)) = gridLift M φ x := by
  simp [gridLift, gridIdx_add_int]

/-- `⌊M · {x}⌋ ≡ ⌊M · x⌋ (mod M)` for every `x : ℝ`. -/
lemma gridIdx_eq_floor_mul (M : ℕ) (x : ℝ) :
    gridIdx M x = (⌊(M : ℝ) * x⌋ : ZMod M) := by
  unfold gridIdx
  have h1 : (M : ℝ) * x = (M : ℝ) * Int.fract x + (((M : ℤ) * ⌊x⌋ : ℤ) : ℝ) := by
    have hx := Int.floor_add_fract x
    push_cast
    nlinarith
  rw [h1, Int.floor_add_intCast]
  push_cast
  simp

/-- Exact carry-shift identity on a grid cell:
writing `x = (a + u) / M` and `h_j = (b_j + v_j) / M`,
`gridIdx M (x + ∑_{ω j = true} h_j + α) = cycVertex a b ω + ⌊u + ∑_{ω j = true} v_j + M * α⌋`. -/
lemma gridIdx_cell_sum {k M : ℕ} [NeZero M] (a : ZMod M) (b : Fin k → ZMod M)
    (u : ℝ) (v : Fin k → ℝ) (α : ℝ) (ω : Fin k → Bool) :
    gridIdx M (((a.val : ℝ) + u) / (M : ℝ) +
      (∑ j : Fin k, if ω j then (((b j).val : ℝ) + v j) / (M : ℝ) else 0) + α) =
      cycVertex a b ω +
        (⌊u + (∑ j : Fin k, if ω j then v j else 0) + (M : ℝ) * α⌋ : ZMod M) := by
  have hMpos : (M : ℝ) ≠ 0 := by have := NeZero.ne M; exact_mod_cast this
  rw [gridIdx_eq_floor_mul]
  let N : ℤ := (a.val : ℤ) + ∑ j : Fin k, if ω j then ((b j).val : ℤ) else 0
  have hmul : (M : ℝ) * (((a.val : ℝ) + u) / (M : ℝ) +
      (∑ j : Fin k, if ω j then (((b j).val : ℝ) + v j) / (M : ℝ) else 0) + α) =
      (u + (∑ j : Fin k, if ω j then v j else 0) + (M : ℝ) * α) + (N : ℝ) := by
    rw [mul_add, mul_add, mul_div_cancel₀ _ hMpos, Finset.mul_sum]
    have hsum : ∑ j : Fin k, (M : ℝ) * (if ω j then (((b j).val : ℝ) + v j) / (M : ℝ) else 0) =
        (∑ j : Fin k, if ω j then ((b j).val : ℝ) else 0) +
        (∑ j : Fin k, if ω j then v j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [mul_div_cancel₀ _ hMpos]
      · simp
    rw [hsum]
    have hN_real : (N : ℝ) = (a.val : ℝ) + ∑ j : Fin k, if ω j then ((b j).val : ℝ) else 0 := by
      simp only [N, Int.cast_add, Int.cast_sum, Int.cast_natCast]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hN_real]
    ring
  rw [hmul, Int.floor_add_intCast, Int.cast_add]
  have hN_cast : (N : ZMod M) = cycVertex a b ω := by
    simp only [N, cycVertex, Int.cast_add, Int.cast_sum, Int.cast_natCast, ZMod.natCast_zmod_val]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [hN_cast, add_comm]

/-! ## 2. Finer-Grid Gowers Refinement (`ℤ/(L M)ℤ` → `ℤ/Mℤ`) -/

/-- Coarse grid projection `ℤ/(L M)ℤ → ℤ/Mℤ`: `t ↦ ⌊t.val / L⌋ mod M`. -/
def gridProj (L M : ℕ) (t : ZMod (L * M)) : ZMod M :=
  ((t.val / L : ℕ) : ZMod M)

/-- Exact quotient-remainder carry identity for `gridProj L M`. -/
lemma gridProj_decomp {k L M : ℕ} [NeZero L] [NeZero M] [NeZero (L * M)]
    (a : ZMod M) (b : Fin k → ZMod M) (u : Fin L) (v : Fin k → Fin L)
    (c : ZMod (L * M)) (ω : Fin k → Bool) :
    gridProj L M
      (cycVertex (((L * a.val + u.val : ℕ) : ZMod (L * M)))
        (fun j => ((L * (b j).val + (v j).val : ℕ) : ZMod (L * M))) ω + c) =
      cycVertex a b ω +
        (((u.val + (∑ j : Fin k, if ω j then (v j).val else 0) + c.val) / L : ℕ) : ZMod M) := by
  have hLpos : 0 < L := NeZero.pos L
  have hMpos : 0 < M := NeZero.pos M
  let Q : ℕ := a.val + ∑ j : Fin k, if ω j then (b j).val else 0
  let R : ℕ := u.val + (∑ j : Fin k, if ω j then (v j).val else 0) + c.val
  have harg : cycVertex (((L * a.val + u.val : ℕ) : ZMod (L * M)))
      (fun j => ((L * (b j).val + (v j).val : ℕ) : ZMod (L * M))) ω + c =
      ((L * Q + R : ℕ) : ZMod (L * M)) := by
    simp only [cycVertex, Q, R]
    have hsum : ∑ j : Fin k, (if ω j then ((L * (b j).val + (v j).val : ℕ) : ZMod (L * M)) else 0) =
        ((L * ∑ j : Fin k, if ω j then (b j).val else 0 : ℕ) : ZMod (L * M)) +
        ((∑ j : Fin k, if ω j then (v j).val else 0 : ℕ) : ZMod (L * M)) := by
      simp only [Nat.cast_mul, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> push_cast <;> ring
    rw [hsum]
    push_cast
    rw [ZMod.natCast_zmod_val c]
    ring
  rw [harg]
  unfold gridProj
  rw [ZMod.val_natCast]
  have hmod : ((L * Q + R) % (L * M)) / L = (Q + R / L) % M := by
    have h1 : (L * Q + R) % (L * M) = (L * (Q + R / L) + R % L) % (L * M) := by
      congr 1
      have hdiv := Nat.div_add_mod R L
      nlinarith
    rw [h1]
    have hlt : R % L < L := Nat.mod_lt R hLpos
    have h2 : (L * (Q + R / L) + R % L) % (L * M) = L * ((Q + R / L) % M) + R % L := by
      have hdivM := Nat.div_add_mod (Q + R / L) M
      have hremM : (Q + R / L) % M < M := Nat.mod_lt _ hMpos
      have hbound : L * ((Q + R / L) % M) + R % L < L * M := by
        have hstep : (Q + R / L) % M + 1 ≤ M := hremM
        nlinarith
      have heq : L * (Q + R / L) + R % L = (L * ((Q + R / L) % M) + R % L) + (L * M) * ((Q + R / L) / M) := by
        nlinarith
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]
    rw [h2, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hlt, add_zero]
  rw [hmod, ZMod.natCast_mod]
  have hQ_cast : (Q : ZMod M) = cycVertex a b ω := by
    simp only [Q, cycVertex, Nat.cast_add, Nat.cast_sum, ZMod.natCast_zmod_val]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  push_cast
  rw [hQ_cast]

/-- Bijection `ZMod M × Fin L ≃ ZMod (L * M)` via `(a, u) ↦ L * a.val + u.val`. -/
def zmodProdEquiv (L M : ℕ) [NeZero L] [NeZero M] [NeZero (L * M)] :
    (ZMod M × Fin L) ≃ ZMod (L * M) where
  toFun p := ((L * p.1.val + p.2.val : ℕ) : ZMod (L * M))
  invFun t := (((t.val / L : ℕ) : ZMod M), ⟨t.val % L, Nat.mod_lt _ (NeZero.pos L)⟩)
  left_inv p := by
    have hLpos : 0 < L := NeZero.pos L
    have hlt : L * p.1.val + p.2.val < L * M := by
      have h1 : p.1.val + 1 ≤ M := ZMod.val_lt p.1
      have h2 : p.2.val < L := p.2.isLt
      nlinarith
    have hval : (((L * p.1.val + p.2.val : ℕ) : ZMod (L * M))).val = L * p.1.val + p.2.val :=
      ZMod.val_cast_of_lt hlt
    apply Prod.ext
    · simp only [hval, Nat.mul_add_div hLpos, Nat.div_eq_of_lt p.2.isLt, add_zero,
        ZMod.natCast_zmod_val]
    · apply Fin.ext
      simp only [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv t := by
    have hLpos : 0 < L := NeZero.pos L
    have hdiv_lt : t.val / L < M := by
      have ht : t.val < L * M := ZMod.val_lt t
      exact (Nat.div_lt_iff_lt_mul hLpos).2 (by nlinarith)
    simp only [ZMod.val_cast_of_lt hdiv_lt]
    rw [Nat.div_add_mod t.val L, ZMod.natCast_zmod_val]

/-- **T-GCS (Finer-Grid Shifted Gowers Bound)**:
For any `k ≥ 1`, `L, M ≥ 1`, `φ : ZMod M → ℂ`, and arbitrary shifts `c : (Fin k → Bool) → ZMod (L * M)`:
`‖gip k (L * M) (fun ω t => φ (gridProj L M (t + c ω)))‖ ≤ L^{k+1} * lam k M φ`. -/
theorem finerGrid_gowers_shift_le (k L M : ℕ) [NeZero L] [NeZero M] [NeZero (L * M)]
    (hk : 1 ≤ k) (φ : ZMod M → ℂ) (c : (Fin k → Bool) → ZMod (L * M)) :
    ‖gip k (L * M) (fun ω t => φ (gridProj L M (t + c ω)))‖ ≤
      ((L : ℝ) ^ (k + 1)) * lam k M φ := by
  let e1 := zmodProdEquiv L M
  let e2 : ((ZMod M × (Fin k → ZMod M)) × (Fin L × (Fin k → Fin L))) ≃
      (ZMod (L * M) × (Fin k → ZMod (L * M))) :=
    { toFun := fun q => (e1 (q.1.1, q.2.1), fun j => e1 (q.1.2 j, q.2.2 j))
      invFun := fun p => (((e1.symm p.1).1, fun j => (e1.symm (p.2 j)).1),
                          ((e1.symm p.1).2, fun j => (e1.symm (p.2 j)).2))
      left_inv := fun ⟨⟨a, b⟩, ⟨u, v⟩⟩ => by
        simp [e1.symm_apply_apply]
      right_inv := fun ⟨x, h⟩ => by
        apply Prod.ext
        · exact e1.apply_symm_apply x
        · funext j; exact e1.apply_symm_apply (h j) }
  unfold gip
  rw [← Equiv.sum_comp e2, Fintype.sum_prod_type, Finset.sum_comm]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r : Fin L × (Fin k → Fin L),
      ‖∑ q : ZMod M × (Fin k → ZMod M),
        hp (fun ω t => φ (gridProj L M (t + c ω))) (e2 (q, r)).1 (e2 (q, r)).2‖ ≤ lam k M φ := by
    rintro ⟨u, v⟩
    let d : (Fin k → Bool) → ZMod M := fun ω =>
      (((u.val + (∑ j : Fin k, if ω j then (v j).val else 0) + (c ω).val) / L : ℕ) : ZMod M)
    have heq : ∑ q : ZMod M × (Fin k → ZMod M),
        hp (fun ω t => φ (gridProj L M (t + c ω))) (e2 (q, (u, v))).1 (e2 (q, (u, v))).2 =
        gip k M (fun ω t => φ (t + d ω)) := by
      unfold gip hp
      refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => Finset.prod_congr rfl fun ω _ => ?_
      dsimp only [e2, e1, zmodProdEquiv, Equiv.coe_fn_mk]
      congr 2
      exact gridProj_decomp a b u v (c ω) ω
    rw [heq]
    exact gcs_shift_le k M hk φ d
  refine (Finset.sum_le_sum fun r _ => hterm r).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [pow_succ']

/-- **T-GCS (Finer-Grid Monotonicity of Cyclic Gowers Norm)**:
Lifting `φ : ZMod M → ℂ` to a finer grid `ZMod (L * M)` never increases its `U^k` norm:
`gowersCycPow k (L * M) (fun t => φ (gridProj L M t)) ≤ gowersCycPow k M φ`. -/
theorem finerGrid_gowersCycPow_le (k L M : ℕ) [NeZero L] [NeZero M] [NeZero (L * M)]
    (hk : 1 ≤ k) (φ : ZMod M → ℂ) :
    gowersCycPow k (L * M) (fun t => φ (gridProj L M t)) ≤ gowersCycPow k M φ := by
  have h1 := finerGrid_gowers_shift_le k L M hk φ (fun _ => 0)
  have hre : (cycLambda k (L * M) (fun t => φ (gridProj L M t))).re ≤
      ((L : ℝ) ^ (k + 1)) * lam k M φ := by
    have h0 : gip k (L * M) (fun _ t => φ (gridProj L M (t + 0))) =
        cycLambda k (L * M) (fun t => φ (gridProj L M t)) := by
      simp [gip_const]
    rw [h0] at h1
    exact (Complex.re_le_norm _).trans h1
  unfold gowersCycPow
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hLMpos : (0 : ℝ) < ((L * M : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (L * M)
  rw [div_le_div_iff₀ (pow_pos hLMpos (k + 1)) (pow_pos hMpos (k + 1))]
  change (cycLambda k (L * M) (fun t => φ (gridProj L M t))).re * (M : ℝ) ^ (k + 1) ≤
    lam k M φ * (((L * M : ℕ) : ℝ) ^ (k + 1))
  push_cast
  rw [mul_pow]
  nlinarith [pow_pos hMpos (k + 1)]

/-! ## 3. Continuous-to-Discrete Gowers–Cauchy–Schwarz on `(ℝ/ℤ)^{k+1}` -/

/-- Helper: finite sum of integrable functions is integrable. -/
private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Helper: Bochner integral of a finite sum of integrable functions. -/
private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_aux s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Helper: set integral over a finite pairwise-disjoint measurable union splits as a sum. -/
private lemma setIntegral_biUnion_finset_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (t : ι → Set α) (f : α → ℂ)
    (hdisj : Set.PairwiseDisjoint (s : Set ι) t)
    (hmeas : ∀ i ∈ s, MeasurableSet (t i))
    (hint : ∀ i ∈ s, IntegrableOn f (t i) μ) :
    ∫ x in ⋃ i ∈ s, t i, f x ∂μ = ∑ i ∈ s, ∫ x in t i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_as : Disjoint (t a) (⋃ i ∈ s, t i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.2 (Finset.mem_insert_self a s))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hi)) (fun h => ha (h ▸ hi))
    have hmeas_s : MeasurableSet (⋃ i ∈ s, t i) :=
      Finset.measurableSet_biUnion s (fun i hi => hmeas i (Finset.mem_insert_of_mem hi))
    have hint_s : IntegrableOn f (⋃ i ∈ s, t i) μ :=
      (integrableOn_finset_iUnion).2 (fun i hi => hint i (Finset.mem_insert_of_mem hi))
    rw [setIntegral_union hdisj_as hmeas_s (hint a (Finset.mem_insert_self a s)) hint_s]
    rw [ih (hdisj.subset (Finset.coe_subset.2 (Finset.subset_insert a s)))
      (fun i hi => hmeas i (Finset.mem_insert_of_mem hi))
      (fun i hi => hint i (Finset.mem_insert_of_mem hi))]

/-- Exact 1D subdivision of `∫ x in Ico 0 1, f x` into `M` subintervals of length `1 / M`. -/
theorem integral_Ico_subdivide {M : ℕ} [NeZero M] (f : ℝ → ℂ)
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) :
    ∫ x in Set.Ico (0 : ℝ) 1, f x =
      ((M : ℝ)⁻¹ : ℝ) • ∑ a : Fin M, ∫ u in Set.Ico (0 : ℝ) 1, f (((a : ℝ) + u) / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  let cell : Fin M → Set ℝ := fun a => Set.Ico ((a : ℝ) / (M : ℝ)) (((a : ℝ) + 1) / (M : ℝ))
  have hunion : Set.Ico (0 : ℝ) 1 = ⋃ a ∈ (Finset.univ : Finset (Fin M)), cell a := by
    ext x
    simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, cell]
    constructor
    · rintro ⟨hx0, hx1⟩
      have hfl0 : 0 ≤ ⌊(M : ℝ) * x⌋ := Int.floor_nonneg.2 (by positivity)
      have hfl_lt : ⌊(M : ℝ) * x⌋ < (M : ℤ) := Int.floor_lt.2 (by push_cast; nlinarith)
      refine ⟨⟨⌊(M : ℝ) * x⌋.toNat, by omega⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hMpos]
        have : ((⌊(M : ℝ) * x⌋.toNat : ℕ) : ℝ) = (⌊(M : ℝ) * x⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hfl0
        rw [this, mul_comm]; exact Int.floor_le _
      · rw [lt_div_iff₀ hMpos]
        have : ((⌊(M : ℝ) * x⌋.toNat : ℕ) : ℝ) = (⌊(M : ℝ) * x⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hfl0
        rw [this, mul_comm]; exact Int.lt_floor_add_one _
    · rintro ⟨a, hlo, hhi⟩
      have ha1 : (a : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast a.isLt
      exact ⟨le_trans (by positivity) hlo, lt_of_lt_of_le hhi ((div_le_one hMpos).2 ha1)⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M)) : Set (Fin M)) cell := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    simp only [cell, Set.mem_Ico] at hxa hxb
    have h1 : (a : ℝ) < (b : ℝ) + 1 := (div_lt_div_iff_of_pos_right hMpos).1 (lt_of_le_of_lt hxa.1 hxb.2)
    have h2 : (b : ℝ) < (a : ℝ) + 1 := (div_lt_div_iff_of_pos_right hMpos).1 (lt_of_le_of_lt hxb.1 hxa.2)
    have ha_lt_b : (a : ℕ) < (b : ℕ) + 1 := by exact_mod_cast h1
    have hb_lt_a : (b : ℕ) < (a : ℕ) + 1 := by exact_mod_cast h2
    exact hab (Fin.ext (by omega))
  have hmeas : ∀ a ∈ (Finset.univ : Finset (Fin M)), MeasurableSet (cell a) :=
    fun _ _ => measurableSet_Ico
  have hint : ∀ a ∈ (Finset.univ : Finset (Fin M)), IntegrableOn f (cell a) volume := fun a _ =>
    hf.mono_set (by rw [hunion]; exact Set.subset_biUnion_of_mem (Finset.mem_univ a))
  conv_lhs => rw [hunion, setIntegral_biUnion_finset_aux Finset.univ cell f hdisj hmeas hint]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [cell]
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by
      apply div_le_div_of_nonneg_right _ hMpos.le; linarith),
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := (1 : ℝ))
    (c := (M : ℝ)⁻¹) (d := (a : ℝ) / (M : ℝ)) (f := f) (inv_ne_zero hMpos.ne')
  have heq_fn : ∀ u : ℝ, f ((M : ℝ)⁻¹ * u + (a : ℝ) / (M : ℝ)) = f (((a : ℝ) + u) / (M : ℝ)) := by
    intro u; congr 1; ring
  simp_rw [heq_fn] at hsub
  have htop : (M : ℝ)⁻¹ + (a : ℝ) / (M : ℝ) = ((a : ℝ) + 1) / (M : ℝ) := by ring
  rw [mul_zero, zero_add, mul_one, htop, inv_inv] at hsub
  have hsub2 := congrArg (fun z => (M : ℝ)⁻¹ • z) hsub
  rw [smul_smul, inv_mul_cancel₀ hMpos.ne', one_smul] at hsub2
  exact hsub2.symm

/-- The unit `n`-cube `[0, 1)^n` in `Fin n → ℝ`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun _ : Fin n => Set.Ico (0 : ℝ) 1)

lemma volume_unitCube (n : ℕ) : volume (unitCube n) = 1 := by
  simp [unitCube, volume_pi, Measure.pi_pi]

lemma measurableSet_unitCube (n : ℕ) : MeasurableSet (unitCube n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma isFiniteMeasure_unitCube (n : ℕ) : IsFiniteMeasure (volume.restrict (unitCube n)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩

/-- Any measurable uniformly bounded function on `Fin n → ℝ` is integrable on `unitCube n`. -/
lemma integrableOn_unitCube_of_bounded {n : ℕ} {F : (Fin n → ℝ) → ℂ}
    (hmeas : Measurable F) {C : ℝ} (hbdd : ∀ x, ‖F x‖ ≤ C) :
    IntegrableOn F (unitCube n) volume := by
  have : IsFiniteMeasure (volume.restrict (unitCube n)) := isFiniteMeasure_unitCube n
  exact Integrable.of_bound hmeas.aestronglyMeasurable C (Filter.Eventually.of_forall hbdd)

/-- Exact `n`-dimensional Lebesgue subdivision of `[0, 1)^n` into `M^n` sub-cubes of side `1 / M`
for any measurable uniformly bounded `F : (Fin n → ℝ) → ℂ`. -/
theorem integral_pi_Ico_subdivide (n : ℕ) {M : ℕ} [NeZero M]
    (F : (Fin n → ℝ) → ℂ) (hmeas : Measurable F) {C : ℝ} (hbdd : ∀ x, ‖F x‖ ≤ C) :
    ∫ x in unitCube n, F x =
      (((M : ℝ)⁻¹) ^ n : ℝ) •
        ∑ a : Fin n → Fin M, ∫ u in unitCube n, F (fun i => ((a i : ℝ) + u i) / (M : ℝ)) := by
  induction n with
  | zero =>
    have hcube : unitCube 0 = Set.univ := by ext x; simp [unitCube]
    simp only [hcube, pow_zero, one_smul, Fintype.sum_unique]
    congr 1; ext x; congr 1; funext i; exact i.elim0
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hcube_eq : e ⁻¹' (Set.Ico (0 : ℝ) 1 ×ˢ unitCube n) = unitCube (n + 1) := by
      ext x
      simp only [e, unitCube, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies,
        MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · rintro ⟨h0, htail⟩ i
        exact Fin.cases h0 htail i
      · intro hx; exact ⟨hx 0, fun j => hx j.succ⟩
    have hfin1 : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]; exact ENNReal.one_lt_top⟩
    have hfin2 : IsFiniteMeasure (volume.restrict (unitCube n)) := isFiniteMeasure_unitCube n
    have hF_prod : Integrable (fun p : ℝ × (Fin n → ℝ) => F (e.symm p))
        ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (unitCube n))) :=
      Integrable.of_bound (hmeas.comp e.symm.measurable).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun p => hbdd (e.symm p))
    -- Step 1: pull back along e and apply Fubini
    have hstep1 : ∫ x in unitCube (n + 1), F x =
        ∫ x₀ in Set.Ico (0 : ℝ) 1, ∫ x' in unitCube n, F (e.symm (x₀, x')) := by
      have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p => F (e.symm p))
        (Set.Ico (0 : ℝ) 1 ×ˢ unitCube n)
      simp only [e.symm_apply_apply, hcube_eq] at h1
      rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact integral_prod (fun p => F (e.symm p)) hF_prod
    -- Step 2: subdivide outer x₀ integral into M intervals
    have houter_int : IntegrableOn (fun x₀ => ∫ x' in unitCube n, F (e.symm (x₀, x')))
        (Set.Ico (0 : ℝ) 1) volume :=
      hF_prod.integral_prod_left
    rw [hstep1, integral_Ico_subdivide (M := M) _ houter_int]
    -- Step 3: apply IH to each inner x' integral
    have hstep3 : ∀ a₀ : Fin M,
        ∫ u₀ in Set.Ico (0 : ℝ) 1, ∫ x' in unitCube n, F (e.symm (((a₀ : ℝ) + u₀) / (M : ℝ), x')) =
        (((M : ℝ)⁻¹) ^ n : ℝ) • ∑ a' : Fin n → Fin M,
          ∫ u₀ in Set.Ico (0 : ℝ) 1, ∫ u' in unitCube n,
            F (e.symm (((a₀ : ℝ) + u₀) / (M : ℝ), fun j => ((a' j : ℝ) + u' j) / (M : ℝ))) := by
      intro a₀
      have hinner : ∀ u₀ : ℝ,
          ∫ x' in unitCube n, F (e.symm (((a₀ : ℝ) + u₀) / (M : ℝ), x')) =
          (((M : ℝ)⁻¹) ^ n : ℝ) • ∑ a' : Fin n → Fin M,
            ∫ u' in unitCube n,
              F (e.symm (((a₀ : ℝ) + u₀) / (M : ℝ), fun j => ((a' j : ℝ) + u' j) / (M : ℝ))) := by
        intro u₀
        have hmeas_slice : Measurable (fun x' : Fin n → ℝ => F (e.symm (((a₀ : ℝ) + u₀) / (M : ℝ), x'))) :=
          hmeas.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
        exact ih _ hmeas_slice (fun x' => hbdd _)
      simp_rw [hinner]
      rw [integral_smul]
      congr 1
      rw [integral_finset_sum_aux]
      intro a' _
      have hmeas_prod : Measurable (fun p : ℝ × (Fin n → ℝ) =>
          F (e.symm (((a₀ : ℝ) + p.1) / (M : ℝ), fun j => ((a' j : ℝ) + p.2 j) / (M : ℝ)))) := by
        refine hmeas.comp (e.symm.measurable.comp (Measurable.prodMk ?_ ?_))
        · exact ((measurable_const.add measurable_fst).div_const (M : ℝ))
        · exact measurable_pi_iff.2 fun j => by fun_prop
      have hint_prod : Integrable (fun p : ℝ × (Fin n → ℝ) =>
          F (e.symm (((a₀ : ℝ) + p.1) / (M : ℝ), fun j => ((a' j : ℝ) + p.2 j) / (M : ℝ))))
          ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (unitCube n))) :=
        Integrable.of_bound hmeas_prod.aestronglyMeasurable C (Filter.Eventually.of_forall fun _ => hbdd _)
      exact hint_prod.integral_prod_left
    simp_rw [hstep3, ← Finset.smul_sum, smul_smul, ← pow_succ']
    congr 1
    -- Step 4: reassemble double sum over (a₀, a') and double integral over (u₀, u')
    let eFin : (Fin M × (Fin n → Fin M)) ≃ (Fin (n + 1) → Fin M) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun a => (a 0, fun j => a j.succ)
        left_inv := fun ⟨a₀, a'⟩ => Prod.ext (by simp) (by funext j; simp)
        right_inv := fun a => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Equiv.sum_comp eFin, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun a' _ => ?_
    have hmeas_prod : Measurable (fun p : ℝ × (Fin n → ℝ) =>
        F (e.symm (((a₀ : ℝ) + p.1) / (M : ℝ), fun j => ((a' j : ℝ) + p.2 j) / (M : ℝ)))) := by
      refine hmeas.comp (e.symm.measurable.comp (Measurable.prodMk ?_ ?_))
      · exact ((measurable_const.add measurable_fst).div_const (M : ℝ))
      · exact measurable_pi_iff.2 fun j => by fun_prop
    have hint_prod : Integrable (fun p : ℝ × (Fin n → ℝ) =>
        F (e.symm (((a₀ : ℝ) + p.1) / (M : ℝ), fun j => ((a' j : ℝ) + p.2 j) / (M : ℝ))))
        ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (unitCube n))) :=
      Integrable.of_bound hmeas_prod.aestronglyMeasurable C (Filter.Eventually.of_forall fun _ => hbdd _)
    rw [← integral_prod _ hint_prod, Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hback := hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin n → ℝ) =>
        F (e.symm (((a₀ : ℝ) + p.1) / (M : ℝ), fun j => ((a' j : ℝ) + p.2 j) / (M : ℝ))))
      (Set.Ico (0 : ℝ) 1 ×ˢ unitCube n)
    rw [hcube_eq] at hback
    rw [← hback]
    refine setIntegral_congr_fun (measurableSet_unitCube (n + 1)) fun u _ => ?_
    congr 1
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [e, eFin]
    · intro j; simp [e, eFin, Fin.tail]

/-- Continuous cube product `∏_{ω ∈ {0, 1}^k} C^{|ω|} (gridLift M φ)(x + ω·h + α_ω)`. -/
noncomputable def contCube (k M : ℕ) (φ : ZMod M → ℂ) (α : (Fin k → Bool) → ℝ)
    (p : Fin (k + 1) → ℝ) : ℂ :=
  ∏ ω : Fin k → Bool,
    conjPow ω (gridLift M φ (p 0 + (∑ j : Fin k, if ω j then p j.succ else 0) + α ω))

/-- Continuous Gowers integral of `gridLift M φ` with vertex shifts `α` over `[0, 1)^{k+1}`. -/
noncomputable def contGowersIntegral (k M : ℕ) (φ : ZMod M → ℂ) (α : (Fin k → Bool) → ℝ) : ℂ :=
  ∫ p in unitCube (k + 1), contCube k M φ α p

/-- Fractional-part carry shift `⌊u₀ + ∑_{ω j} u_{j+1} + M · α_ω⌋ mod M`. -/
noncomputable def carryShift (k M : ℕ) (α : (Fin k → Bool) → ℝ)
    (u : Fin (k + 1) → ℝ) (ω : Fin k → Bool) : ZMod M :=
  (⌊u 0 + (∑ j : Fin k, if ω j then u j.succ else 0) + (M : ℝ) * α ω⌋ : ZMod M)

lemma measurable_gridIdx (M : ℕ) : Measurable (gridIdx M) := by
  have h1 : Measurable (fun x : ℝ => ⌊(M : ℝ) * Int.fract x⌋) :=
    Int.measurable_floor.comp (measurable_const.mul measurable_fract)
  exact (measurable_of_countable (fun z : ℤ => (z : ZMod M))).comp h1

lemma measurable_gridLift (M : ℕ) [NeZero M] (φ : ZMod M → ℂ) : Measurable (gridLift M φ) :=
  (measurable_of_countable φ).comp (measurable_gridIdx M)

lemma measurable_conjPow {k : ℕ} (ω : Fin k → Bool) : Measurable (conjPow ω) := by
  unfold conjPow
  split_ifs
  · exact measurable_id
  · exact Complex.continuous_conj.measurable

lemma measurable_contCube (k M : ℕ) [NeZero M] (φ : ZMod M → ℂ) (α : (Fin k → Bool) → ℝ) :
    Measurable (contCube k M φ α) := by
  unfold contCube
  refine Finset.measurable_prod _ fun ω _ => ?_
  refine (measurable_conjPow ω).comp ((measurable_gridLift M φ).comp ?_)
  have hsum : Measurable (fun p : Fin (k + 1) → ℝ => ∑ j : Fin k, if ω j then p j.succ else 0) :=
    Finset.measurable_sum _ fun j _ => by
      by_cases hj : ω j = true
      · simp only [hj]; exact measurable_pi_apply j.succ
      · simp only [hj]; exact measurable_const
  exact ((measurable_pi_apply (0 : Fin (k + 1))).add hsum).add measurable_const

lemma norm_contCube_le (k M : ℕ) [NeZero M] (φ : ZMod M → ℂ) (α : (Fin k → Bool) → ℝ)
    (p : Fin (k + 1) → ℝ) :
    ‖contCube k M φ α p‖ ≤ (∑ t : ZMod M, ‖φ t‖) ^ (2 ^ k) := by
  unfold contCube
  rw [norm_prod]
  have hle : ∀ ω : Fin k → Bool,
      ‖conjPow ω (gridLift M φ (p 0 + (∑ j : Fin k, if ω j then p j.succ else 0) + α ω))‖ ≤
        ∑ t : ZMod M, ‖φ t‖ := by
    intro ω
    rw [norm_conjPow]
    exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun ω _ => hle ω)).trans ?_
  simp

/-- **T-GCS (Continuous-to-Discrete Exact Identity)**:
The continuous Gowers integral of `gridLift M φ` over `[0, 1)^{k+1}` equals the `(1 / M^{k+1})`-scaled
average over fractional parts `u ∈ [0, 1)^{k+1}` of the discrete shifted Gowers inner product
`gip k M (fun ω t => φ (t + carryShift k M α u ω))`. -/
theorem contGowersIntegral_eq_avg_gip (k M : ℕ) [NeZero M]
    (φ : ZMod M → ℂ) (α : (Fin k → Bool) → ℝ) :
    contGowersIntegral k M φ α =
      (((M : ℝ)⁻¹) ^ (k + 1) : ℝ) •
        ∫ u in unitCube (k + 1), gip k M (fun ω t => φ (t + carryShift k M α u ω)) := by
  unfold contGowersIntegral
  rw [integral_pi_Ico_subdivide (k + 1) (M := M) (contCube k M φ α) (measurable_contCube k M φ α)
    (norm_contCube_le k M φ α)]
  congr 1
  have hint_a : ∀ a : Fin (k + 1) → Fin M,
      IntegrableOn (fun u : Fin (k + 1) → ℝ =>
        contCube k M φ α (fun i => ((a i : ℝ) + u i) / (M : ℝ))) (unitCube (k + 1)) volume := by
    intro a
    refine integrableOn_unitCube_of_bounded ?_ (fun u => norm_contCube_le k M φ α _)
    refine (measurable_contCube k M φ α).comp ?_
    exact measurable_pi_iff.2 fun i => by fun_prop
  rw [← integral_finset_sum_aux _ _ (fun a _ => hint_a a)]
  refine setIntegral_congr_fun (measurableSet_unitCube (k + 1)) fun u _ => ?_
  let eZ : Fin M ≃ ZMod M :=
    { toFun := fun x => (x.val : ZMod M)
      invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
      left_inv := fun x => Fin.ext (ZMod.val_cast_of_lt x.isLt)
      right_inv := fun z => ZMod.natCast_zmod_val z }
  let eAll : (ZMod M × (Fin k → ZMod M)) ≃ (Fin (k + 1) → Fin M) :=
    { toFun := fun p => Fin.cons (eZ.symm p.1) (fun j => eZ.symm (p.2 j))
      invFun := fun a => (eZ (a 0), fun j => eZ (a j.succ))
      left_inv := fun ⟨a₀, b⟩ => by
        apply Prod.ext
        · simp
        · funext j; simp
      right_inv := fun a => by
        ext i; refine Fin.cases ?_ ?_ i <;> simp }
  rw [← Equiv.sum_comp eAll]
  unfold gip hp contCube gridLift
  refine Finset.sum_congr rfl fun ⟨a₀, b⟩ _ => Finset.prod_congr rfl fun ω _ => ?_
  congr 2
  have h0 : ((eAll (a₀, b) 0 : ℕ) : ℝ) = (a₀.val : ℝ) := by simp [eAll, eZ]
  have hs : ∀ j : Fin k, ((eAll (a₀, b) j.succ : ℕ) : ℝ) = ((b j).val : ℝ) := by
    intro j; simp [eAll, eZ]
  simp_rw [h0, hs]
  exact gridIdx_cell_sum a₀ b (u 0) (fun j => u j.succ) (α ω) ω

/-- **T-GCS (Continuous-to-Discrete Shifted Gowers–Cauchy–Schwarz Inequality)**:
For every `k ≥ 1`, `M ≥ 1`, `φ : ZMod M → ℂ`, and arbitrary real vertex shifts
`α : (Fin k → Bool) → ℝ`:
`‖contGowersIntegral k M φ α‖ ≤ gowersCycPow k M φ` (constant `1`). -/
theorem contGowersIntegral_shift_norm_le (k M : ℕ) [NeZero M] (hk : 1 ≤ k)
    (φ : ZMod M → ℂ) (α : (Fin k → Bool) → ℝ) :
    ‖contGowersIntegral k M φ α‖ ≤ gowersCycPow k M φ := by
  rw [contGowersIntegral_eq_avg_gip k M φ α, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have : IsFiniteMeasure (volume.restrict (unitCube (k + 1))) := isFiniteMeasure_unitCube (k + 1)
  have hpt : ∀ u : Fin (k + 1) → ℝ,
      ‖gip k M (fun ω t => φ (t + carryShift k M α u ω))‖ ≤ lam k M φ :=
    fun u => gcs_shift_le k M hk φ (carryShift k M α u)
  have hint_bound : ‖∫ u in unitCube (k + 1), gip k M (fun ω t => φ (t + carryShift k M α u ω))‖ ≤
      lam k M φ := by
    have h1 := norm_integral_le_of_norm_le_const (f := fun u : Fin (k + 1) → ℝ =>
      gip k M (fun ω t => φ (t + carryShift k M α u ω)))
      (μ := volume.restrict (unitCube (k + 1))) (C := lam k M φ)
      (Filter.Eventually.of_forall hpt)
    simpa [Measure.real, Measure.restrict_apply_univ, volume_unitCube] using h1
  unfold gowersCycPow
  calc ((M : ℝ)⁻¹) ^ (k + 1) *
        ‖∫ u in unitCube (k + 1), gip k M (fun ω t => φ (t + carryShift k M α u ω))‖
      ≤ ((M : ℝ)⁻¹) ^ (k + 1) * lam k M φ :=
        mul_le_mul_of_nonneg_left hint_bound (by positivity)
    _ = lam k M φ / (M : ℝ) ^ (k + 1) := by
        rw [inv_pow, div_eq_inv_mul]

/-- **T-GCS (Continuous-to-Discrete Gowers Norm Bound on `(ℝ/ℤ)^{k+1}`)**:
Specialization at `α = 0`: the continuous `U^k(ℝ/ℤ)` integral of `gridLift M φ` is bounded in norm
by the discrete cyclic norm `gowersCycPow k M φ = ‖φ‖_{U^k(ℤ/Mℤ)}^{2^k}`. -/
theorem contGowersIntegral_norm_le (k M : ℕ) [NeZero M] (hk : 1 ≤ k) (φ : ZMod M → ℂ) :
    ‖contGowersIntegral k M φ (fun _ => 0)‖ ≤ gowersCycPow k M φ :=
  contGowersIntegral_shift_norm_le k M hk φ (fun _ => 0)

end DigitSums.TierCGowersCont

#print axioms DigitSums.TierCGowersCont.gridIdx_add_int
#print axioms DigitSums.TierCGowersCont.gridLift_add_int
#print axioms DigitSums.TierCGowersCont.gridIdx_cell_sum
#print axioms DigitSums.TierCGowersCont.finerGrid_gowers_shift_le
#print axioms DigitSums.TierCGowersCont.finerGrid_gowersCycPow_le
#print axioms DigitSums.TierCGowersCont.integral_Ico_subdivide
#print axioms DigitSums.TierCGowersCont.integral_pi_Ico_subdivide
#print axioms DigitSums.TierCGowersCont.contGowersIntegral_eq_avg_gip
#print axioms DigitSums.TierCGowersCont.contGowersIntegral_shift_norm_le
#print axioms DigitSums.TierCGowersCont.contGowersIntegral_norm_le
