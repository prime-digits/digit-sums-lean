import DigitSums.PaperIPairing

/-!
# The draft's Cramer relations, and Lemma 6.1′ (iv), (v) from them (F2)

Draft: `notes/unified-systems-proof.tex`, Section `sec:cramer` ("Cramer relations") and the proof of
Lemma `lem:rotU` (iv), (v).

For a `d × t` integer matrix `A`, a block `S` given by `σ : Fin d → Fin t` (the columns
`σ 0, …, σ (d - 1)`; `blockMat A σ` is `A_S`), and an index `j`, the relation `c = c^{S,j}`
(`cramerRel`) has, for injective `σ` and `j ∉ S`, `c_j = det A_S`, `c_{σ k} = -det A_S^{(k ← j)}`
(`cramerRel_block`) and `c_i = 0` elsewhere (for `j ∈ S` it is the zero vector). The draft indexes
`ℜ` by unordered blocks; here a block is an ordering `σ`, and reordering multiplies `c^{S,j}` by the
sign of the permutation, so "every ordering" means `ℜ ∪ -ℜ`, which has the same close vectors and the
same `Λ_A`. Then
* (R3) `A c = 0` (`cramerRel_rel`, Cramer's rule: Mathlib's `mulVec_cramer`);
* (R1) `c_i = 0` for `i ∉ S ∪ {j}` (`cramerRel_support`);
* (R2) `c_j = det A_S` when `j ∉ S` (`cramerRel_self`), so `|c_j| ≥ 1` when `det A_S ≠ 0`.
* `cramer_coord_zero`: if `A_S y = m a_j` with `m ≠ 0`, `det A_S ≠ 0` and `y_k = 0`, then the
  `k`-th Cramer entry vanishes ("by uniqueness of this expression", in the proof of (v)).
* `lemma61iv_cramer`: Lemma 6.1′ (iv) for a block with `det A_S ≠ 0` when `ℜ` contains the
  relations `c^{S,j}`, `j ∉ S`.
* `lemma61iii_single`: the "in particular" of (iii): a vector with exactly one non-zero coordinate
  is far.
* `lemma61v_cramer`: the step of (v): a close `ϑ` vanishing below `i₀` has `ϑ_{i₀} = 0` if some
  block `S ∌ i₀` with `det A_S ≠ 0` has `m a_{i₀} = Σ_k y_k a_{σ k}` (`m ≠ 0`) with `y_k = 0`
  whenever `σ k > i₀`.
* `block_exists`: such a block exists when the columns other than `i₀` span `ℚ^d` (from RC) and
  `a_{i₀} ∈ span{a_j : j < i₀}` (an independent family below `i₀` with the same span, extended by
  columns other than `i₀` to a basis; Mathlib's `exists_linearIndepOn_extension`).
* `lemma61v_full`: **Lemma 6.1′ (v)**: if `ℜ` contains every `c^{S,j}`, the least non-zero
  coordinate `i₀` of a close `ϑ ≠ 0` has `a_{i₀} ∉ span_ℚ{a_j : j < i₀}`, i.e. `i₀ ∈ I_A` (spans
  over `ℚ` and `ℝ` agree for integer vectors); `lemma61v_IA` with `I_A` as a set (`IAset`).
* `IA_card_le`, `IA_card_eq`: the columns at `I_A` are independent and span what all columns span
  (`IA_prefix`), so `|I_A| ≤ d`, and `|I_A| = d` when the columns span `ℚ^d` (RC).
-/

namespace DigitSums

open Finset Matrix

variable {d t : ℕ}

/-- The block matrix `A_S` with columns `σ 0, …, σ (d - 1)` of `A`. -/
def blockMat (A : Matrix (Fin d) (Fin t) ℤ) (σ : Fin d → Fin t) : Matrix (Fin d) (Fin d) ℤ :=
  A.submatrix id σ

/-- The Cramer relation `c^{S,j}`. -/
noncomputable def cramerRel (A : Matrix (Fin d) (Fin t) ℤ) (σ : Fin d → Fin t) (j : Fin t) :
    Fin t → ℤ :=
  fun m => (if m = j then (blockMat A σ).det else 0) -
    ∑ k, if m = σ k then cramer (blockMat A σ) (fun i => A i j) k else 0

/-- (R3) `A c^{S,j} = 0`. -/
theorem cramerRel_rel (A : Matrix (Fin d) (Fin t) ℤ) (σ : Fin d → Fin t) (j : Fin t) :
    A *ᵥ cramerRel A σ j = 0 := by
  funext i
  obtain ⟨x, hx⟩ : ∃ x, x = cramer (blockMat A σ) (fun i => A i j) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (blockMat A σ).det := ⟨_, rfl⟩
  have h : ∑ k, A i (σ k) * x k = D * A i j := by
    have := congrFun (mulVec_cramer (blockMat A σ) (fun i => A i j)) i
    rw [← hx, ← hD] at this
    simpa [mulVec, dotProduct, blockMat] using this
  simp only [mulVec, dotProduct, Pi.zero_apply]
  simp only [cramerRel, ← hx, ← hD]
  simp only [mul_sub, sum_sub_distrib, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  rw [h]; ring

/-- (R2) `c^{S,j}_j = det A_S` for `j ∉ S`. -/
theorem cramerRel_self (A : Matrix (Fin d) (Fin t) ℤ) (σ : Fin d → Fin t) {j : Fin t}
    (hj : j ∉ Set.range σ) : cramerRel A σ j j = (blockMat A σ).det := by
  have hne : ∀ k, ¬ (j = σ k) := fun k h => hj ⟨k, h.symm⟩
  simp [cramerRel, hne]

/-- (R1) `c^{S,j}_m = 0` for `m ∉ S ∪ {j}`. -/
theorem cramerRel_support (A : Matrix (Fin d) (Fin t) ℤ) (σ : Fin d → Fin t) (j : Fin t)
    {m : Fin t} (hmj : m ≠ j) (hm : m ∉ Set.range σ) : cramerRel A σ j m = 0 := by
  have hne : ∀ k, ¬ (m = σ k) := fun k h => hm ⟨k, h.symm⟩
  simp [cramerRel, hne, hmj]

/-- The entries of `c^{S,j}` on `S`. -/
theorem cramerRel_block (A : Matrix (Fin d) (Fin t) ℤ) {σ : Fin d → Fin t}
    (hσ : Function.Injective σ) {j : Fin t} (hj : j ∉ Set.range σ) (k : Fin d) :
    cramerRel A σ j (σ k) = -cramer (blockMat A σ) (fun i => A i j) k := by
  have hne : σ k ≠ j := fun h => hj ⟨k, h⟩
  simp [cramerRel, hne, hσ.eq_iff]

/-- "By uniqueness of this expression": if `A_S y = m b` with `m ≠ 0`, `det A_S ≠ 0`, `y_k = 0`, then
`(cramer A_S b)_k = 0`. -/
theorem cramer_coord_zero (B : Matrix (Fin d) (Fin d) ℤ) (hdet : B.det ≠ 0) (b : Fin d → ℤ)
    {m : ℤ} (hm : m ≠ 0) (y : Fin d → ℤ) (hy : B *ᵥ y = m • b) {k : Fin d} (hyk : y k = 0) :
    cramer B b k = 0 := by
  have h1 : B *ᵥ (m • cramer B b - B.det • y) = 0 := by
    rw [mulVec_sub, mulVec_smul, mulVec_smul, mulVec_cramer, hy, smul_comm, sub_self]
  have h3 := congrFun (eq_zero_of_mulVec_eq_zero hdet h1) k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hyk, mul_zero, sub_zero,
    Pi.zero_apply] at h3
  exact (mul_eq_zero.1 h3).resolve_left hm

/-- **Lemma 6.1′ (iv) from the Cramer relations**: for a block `S` with `det A_S ≠ 0`, if `ℜ`
contains `c^{S,j}` for every `j ∉ S` and the grids have spacing `s > 2τ`, then two close vectors
that agree on `S` are equal. -/
theorem lemma61iv_cramer (A : Matrix (Fin d) (Fin t) ℤ) (σ : Fin d → Fin t)
    (hdet : (blockMat A σ).det ≠ 0) (Rel : Finset (Fin t → ℤ))
    (hRel : ∀ j, j ∉ Set.range σ → cramerRel A σ j ∈ Rel) {τ s : ℝ} (hτs : 2 * τ < s)
    (Θ : Fin t → Set ℝ) (hsep : ∀ j, ∀ x ∈ Θ j, ∀ y ∈ Θ j, x ≠ y → s ≤ |x - y|)
    {ϑ ϑ' : Fin t → ℝ} (hϑ : ∀ i, ϑ i ∈ Θ i) (hϑ' : ∀ i, ϑ' i ∈ Θ i)
    (hc : IsClose Rel τ ϑ) (hc' : IsClose Rel τ ϑ') (hS : ∀ k, ϑ (σ k) = ϑ' (σ k)) :
    ϑ = ϑ' := by
  classical
  refine close_injective Rel hτs Θ hsep (univ.image σ) ?_ hϑ hϑ' hc hc' ?_
  · intro j hj
    have hj' : j ∉ Set.range σ := fun ⟨k, hk⟩ => hj (mem_image.2 ⟨k, mem_univ _, hk⟩)
    refine ⟨cramerRel A σ j, hRel j hj', fun i hi hij => cramerRel_support A σ j hij ?_, ?_⟩
    · exact fun ⟨k, hk⟩ => hi (mem_image.2 ⟨k, mem_univ _, hk⟩)
    · rw [cramerRel_self A σ hj']; exact hdet
  · intro i hi
    obtain ⟨k, _, rfl⟩ := mem_image.1 hi
    exact hS k

/-- **Lemma 6.1′ (v) from a Cramer relation**: if `ϑ` is close, `ϑ_j = 0` for `j < i₀`, and a block
`S ∌ i₀` with `det A_S ≠ 0` has `A_S y = m a_{i₀}` (`m ≠ 0`) with `y_k = 0` whenever `σ k > i₀`,
and `c^{S,i₀} ∈ ℜ`, then `ϑ_{i₀} = 0` (spacing `s > τ` from `0`). -/
theorem lemma61v_cramer (A : Matrix (Fin d) (Fin t) ℤ) (Rel : Finset (Fin t → ℤ)) {τ s : ℝ}
    (hτs : τ < s) (Θ : Fin t → Set ℝ) (hsep0 : ∀ j, ∀ x ∈ Θ j, x ≠ 0 → s ≤ |x|)
    {ϑ : Fin t → ℝ} (hϑ : ∀ i, ϑ i ∈ Θ i) (hc : IsClose Rel τ ϑ) {i₀ : Fin t}
    (hbelow : ∀ j, j < i₀ → ϑ j = 0) (σ : Fin d → Fin t) (hσ : Function.Injective σ)
    (hi₀ : i₀ ∉ Set.range σ) (hdet : (blockMat A σ).det ≠ 0) (hRel : cramerRel A σ i₀ ∈ Rel)
    {m : ℤ} (hm : m ≠ 0) (y : Fin d → ℤ) (hy : blockMat A σ *ᵥ y = m • fun i => A i i₀)
    (hysupp : ∀ k, i₀ < σ k → y k = 0) : ϑ i₀ = 0 := by
  refine close_least_index Rel hτs Θ hsep0 hϑ hc hbelow hRel (fun i hi => ?_) ?_
  · by_cases hr : i ∈ Set.range σ
    · obtain ⟨k, rfl⟩ := hr
      rw [cramerRel_block A hσ hi₀, cramer_coord_zero _ hdet _ hm y hy (hysupp k hi), neg_zero]
    · exact cramerRel_support A σ i₀ hi.ne' hr
  · rw [cramerRel_self A σ hi₀]; exact hdet

/-- **Lemma 6.1′ (iii), "in particular"**: a vector with exactly one non-zero coordinate `ϑ_i` is
not close, when some block `S ∌ i` has `det A_S ≠ 0` (RC gives `S₁(i)`) and `ℜ` contains the
relations `c^{S,j}`, `j ∉ S`. -/
theorem lemma61iii_single (A : Matrix (Fin d) (Fin t) ℤ) (σ : Fin d → Fin t)
    (hdet : (blockMat A σ).det ≠ 0) (Rel : Finset (Fin t → ℤ))
    (hRel : ∀ j, j ∉ Set.range σ → cramerRel A σ j ∈ Rel) {τ s : ℝ} (hτ0 : 0 ≤ τ)
    (hτs : 2 * τ < s) (Θ : Fin t → Set ℝ)
    (hsep : ∀ j, ∀ x ∈ Θ j, ∀ y ∈ Θ j, x ≠ y → s ≤ |x - y|) (h0 : ∀ j, (0 : ℝ) ∈ Θ j)
    {ϑ : Fin t → ℝ} (hϑ : ∀ i, ϑ i ∈ Θ i) {i : Fin t} (hi : i ∉ Set.range σ)
    (honly : ∀ j, j ≠ i → ϑ j = 0) (hne : ϑ i ≠ 0) : ¬ IsClose Rel τ ϑ := by
  intro hc
  have hc0 : IsClose Rel τ (0 : Fin t → ℝ) := fun c _ => by simp [hτ0]
  have := lemma61iv_cramer A σ hdet Rel hRel hτs Θ hsep hϑ (fun j => h0 j) hc hc0
    (fun k => by rw [honly (σ k) (fun h => hi ⟨k, h⟩)])
  exact hne (congrFun this i)

/-! ### Choosing the block (the linear algebra of the proof of (v)) -/

/-- The columns of `A` as rational vectors. -/
def colQ (A : Matrix (Fin d) (Fin t) ℤ) (i : Fin t) : Fin d → ℚ := fun k => (A k i : ℚ)

/-- **The block in the proof of (v)**: if the columns other than `i₀` span `ℚ^d` (RC) and
`a_{i₀} ∈ span{a_j : j < i₀}`, there is a block `S ∌ i₀` with `det A_S ≠ 0` and `m a_{i₀} =
Σ_k y_k a_{σ k}` (`m ≠ 0`, integers) with `y_k = 0` whenever `σ k > i₀`. (An independent family
below `i₀` with the same span, extended by columns other than `i₀` to a basis.) -/
theorem block_exists (A : Matrix (Fin d) (Fin t) ℤ) {i₀ : Fin t}
    (hRC : Submodule.span ℚ (colQ A '' {i | i ≠ i₀}) = ⊤)
    (hspan : colQ A i₀ ∈ Submodule.span ℚ (colQ A '' {j | j < i₀})) :
    ∃ σ : Fin d → Fin t, Function.Injective σ ∧ i₀ ∉ Set.range σ ∧ (blockMat A σ).det ≠ 0 ∧
      ∃ m : ℤ, m ≠ 0 ∧ ∃ y : Fin d → ℤ, blockMat A σ *ᵥ y = (m • fun i => A i i₀) ∧
        ∀ k, i₀ < σ k → y k = 0 := by
  classical
  obtain ⟨s₀, hs₀sub, -, hs₀span, hs₀li⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ (colQ A)) (Set.empty_subset {j : Fin t | j < i₀})
  have hsub : s₀ ⊆ {i | i ≠ i₀} := fun j hj => ne_of_lt (hs₀sub hj)
  obtain ⟨T, hTsub, hs₀T, hTspan, hTli⟩ := exists_linearIndepOn_extension hs₀li hsub
  have hrange : Set.range (fun x : T => colQ A x) = colQ A '' T := (Set.image_eq_range _ _).symm
  have hTtop : ⊤ ≤ Submodule.span ℚ (Set.range (fun x : T => colQ A x)) := by
    rw [← hRC, Submodule.span_le, hrange]
    exact hTspan
  have hcard : Fintype.card T = d := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk hTli hTtop)
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  obtain e : Fin d ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  set σ : Fin d → Fin t := fun k => (e k : Fin t) with hσdef
  have hσinj : Function.Injective σ := fun a b h => e.injective (Subtype.ext h)
  have hσT : ∀ j ∈ T, ∃ k, σ k = j := fun j hj => ⟨e.symm ⟨j, hj⟩, by simp [hσdef]⟩
  refine ⟨σ, hσinj, ?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    exact hTsub (e k).2 hk
  · -- the columns of `A_S` are independent
    have hli : LinearIndependent ℚ (fun k => colQ A (σ k)) := hTli.comp e e.injective
    have hcol : ((blockMat A σ).map (Int.castRingHom ℚ)).col = fun k => colQ A (σ k) := by
      funext k i; simp [Matrix.col, blockMat, colQ, hσdef]
    have hU : IsUnit ((blockMat A σ).map (Int.castRingHom ℚ)) :=
      Matrix.linearIndependent_col_iff_isUnit.1 (hcol ▸ hli)
    have hdet := ((Matrix.isUnit_iff_isUnit_det _).1 hU).ne_zero
    intro h0
    apply hdet
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  · -- the combination, with rational coefficients `r`, supported below `i₀`
    have hmem : colQ A i₀ ∈ Submodule.span ℚ (colQ A '' s₀) :=
      Submodule.span_le.2 hs₀span hspan
    obtain ⟨l, hl, hlc⟩ := (Finsupp.mem_span_image_iff_linearCombination ℚ).1 hmem
    rw [Finsupp.mem_supported] at hl
    have hl0 : ∀ j, j ∉ s₀ → l j = 0 := fun j hj =>
      Finsupp.notMem_support_iff.1 (fun h => hj (hl h))
    set r : Fin d → ℚ := fun k => l (σ k) with hrdef
    have hr : ∀ i, ∑ k, (A i (σ k) : ℚ) * r k = (A i i₀ : ℚ) := by
      intro i
      have h1 := congrFun hlc i
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colQ] at h1
      rw [← h1, ← sum_subset (subset_univ (univ.image σ)) (fun j _ hj => ?_),
        sum_image (fun a _ b _ h => hσinj h)]
      · exact sum_congr rfl (fun k _ => by rw [hrdef]; ring)
      · have : j ∉ T := fun hjT => by
          obtain ⟨k, hk⟩ := hσT j hjT
          exact hj (mem_image.2 ⟨k, mem_univ _, hk⟩)
        rw [hl0 j (fun h => this (hs₀T h)), zero_mul]
    have hr0 : ∀ k, i₀ < σ k → r k = 0 := fun k hk =>
      hl0 _ (fun h => absurd (hs₀sub h) (not_lt.2 hk.le))
    -- clear denominators
    obtain ⟨m, hmdef⟩ : ∃ m : ℤ, m = ∏ k, ((r k).den : ℤ) := ⟨_, rfl⟩
    obtain ⟨y, hydef⟩ : ∃ y : Fin d → ℤ,
        y = fun k => (r k).num * ∏ k' ∈ univ.erase k, ((r k').den : ℤ) := ⟨_, rfl⟩
    have hy : ∀ k, (y k : ℚ) = (m : ℚ) * r k := by
      intro k
      rw [hydef, hmdef]
      push_cast
      rw [← Rat.mul_den_eq_num, ← mul_prod_erase univ (fun k' => ((r k').den : ℚ)) (mem_univ k)]
      ring
    refine ⟨m, ?_, y, ?_, ?_⟩
    · rw [hmdef]
      exact prod_ne_zero_iff.2 (fun k _ => by exact_mod_cast (r k).den_nz)
    · funext i
      apply Int.cast_injective (α := ℚ)
      have e1 : (((blockMat A σ *ᵥ y) i : ℤ) : ℚ) = ∑ k, (A i (σ k) : ℚ) * (y k : ℚ) := by
        simp [mulVec, dotProduct, blockMat]
      have e2 : (((m • fun i => A i i₀) i : ℤ) : ℚ) = (m : ℚ) * (A i i₀ : ℚ) := by simp
      rw [e1, e2]
      simp only [hy]
      rw [← hr i, mul_sum]
      exact sum_congr rfl (fun k _ => by ring)
    · intro k hk
      have h1 := hy k
      rw [hr0 k hk, mul_zero] at h1
      exact_mod_cast h1

/-- **Lemma 6.1′ (v)** (the draft): if `ℜ` contains every Cramer relation `c^{S,j}` (`det A_S ≠ 0`,
`j ∉ S`, every ordering of `S`), the columns other than `i₀` span `ℚ^d` (from RC), the non-zero
points of each grid are at least `s > τ` from `0`, and `ϑ` is close with least non-zero coordinate
`i₀`, then `a_{i₀} ∉ span_ℚ{a_j : j < i₀}`, that is, `i₀ ∈ I_A` (for integer columns, spans over `ℚ`
and `ℝ` give the same `I_A`, since ranks are fixed by minors; not formalized). -/
theorem lemma61v_full (A : Matrix (Fin d) (Fin t) ℤ) (Rel : Finset (Fin t → ℤ))
    (hRel : ∀ σ : Fin d → Fin t, Function.Injective σ → (blockMat A σ).det ≠ 0 →
      ∀ j, j ∉ Set.range σ → cramerRel A σ j ∈ Rel)
    {τ s : ℝ} (hτs : τ < s) (Θ : Fin t → Set ℝ) (hsep0 : ∀ j, ∀ x ∈ Θ j, x ≠ 0 → s ≤ |x|)
    {ϑ : Fin t → ℝ} (hϑ : ∀ i, ϑ i ∈ Θ i) (hc : IsClose Rel τ ϑ) {i₀ : Fin t}
    (hbelow : ∀ j, j < i₀ → ϑ j = 0) (hne : ϑ i₀ ≠ 0)
    (hRC : Submodule.span ℚ (colQ A '' {i | i ≠ i₀}) = ⊤) :
    colQ A i₀ ∉ Submodule.span ℚ (colQ A '' {j | j < i₀}) := by
  intro hspan
  obtain ⟨σ, hσ, hi₀, hdet, m, hm, y, hy, hysupp⟩ := block_exists A hRC hspan
  exact hne (lemma61v_cramer A Rel hτs Θ hsep0 hϑ hc hbelow σ hσ hi₀ hdet
    (hRel σ hσ hdet i₀ hi₀) hm y hy hysupp)

/-! ### `I_A` and `|I_A| = d` -/

open Classical in
/-- `I_A = {i : a_i ∉ span_ℚ{a_j : j < i}}`. -/
noncomputable def IAset (A : Matrix (Fin d) (Fin t) ℤ) : Finset (Fin t) :=
  univ.filter (fun i => colQ A i ∉ Submodule.span ℚ (colQ A '' {j | j < i}))

theorem mem_IAset {A : Matrix (Fin d) (Fin t) ℤ} {i : Fin t} :
    i ∈ IAset A ↔ colQ A i ∉ Submodule.span ℚ (colQ A '' {j | j < i}) := by
  classical
  simp [IAset]

/-- The prefixes: `{a_i : i ∈ I_A, i < m}` is independent and spans the same as `{a_i : i < m}`. -/
theorem IA_prefix (A : Matrix (Fin d) (Fin t) ℤ) : ∀ m : ℕ,
    LinearIndepOn ℚ (colQ A) {i : Fin t | i ∈ IAset A ∧ (i : ℕ) < m} ∧
    Submodule.span ℚ (colQ A '' {i : Fin t | (i : ℕ) < m}) =
      Submodule.span ℚ (colQ A '' {i : Fin t | i ∈ IAset A ∧ (i : ℕ) < m})
  | 0 => by simp
  | m + 1 => by
    obtain ⟨ih1, ih2⟩ := IA_prefix A m
    by_cases hm : m < t
    · obtain ⟨i, hi⟩ : ∃ i : Fin t, i = ⟨m, hm⟩ := ⟨_, rfl⟩
      have hset : {j : Fin t | (j : ℕ) < m + 1} = insert i {j : Fin t | (j : ℕ) < m} := by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, hi, Fin.ext_iff]; omega
      have hlt : {j : Fin t | j < i} = {j : Fin t | (j : ℕ) < m} := by
        ext j; simp [hi, Fin.lt_def]
      by_cases hiA : i ∈ IAset A
      · have hset2 : {j : Fin t | j ∈ IAset A ∧ (j : ℕ) < m + 1} =
            insert i {j : Fin t | j ∈ IAset A ∧ (j : ℕ) < m} := by
          ext j
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hj : (j : ℕ) = m
            · left; rw [hi]; exact Fin.ext hj
            · right; exact ⟨h1, by omega⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨hiA, by rw [hi]; simp⟩
            · exact ⟨h1, by omega⟩
        have hnot := mem_IAset.1 hiA
        rw [hlt, ih2] at hnot
        refine ⟨?_, ?_⟩
        · rw [hset2]
          refine (linearIndepOn_insert ?_).2 ⟨ih1, hnot⟩
          intro h; have := h.2; rw [hi] at this; simp at this
        · rw [hset, hset2, Set.image_insert_eq, Set.image_insert_eq, Submodule.span_insert,
            Submodule.span_insert, ih2]
      · have hset2 : {j : Fin t | j ∈ IAset A ∧ (j : ℕ) < m + 1} =
            {j : Fin t | j ∈ IAset A ∧ (j : ℕ) < m} := by
          ext j
          simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            by_contra h3
            have : j = i := by rw [hi]; exact Fin.ext (show (j : ℕ) = m by omega)
            exact hiA (this ▸ h1)
          · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        have hin : colQ A i ∈ Submodule.span ℚ (colQ A '' {j | j < i}) := by
          by_contra h; exact hiA (mem_IAset.2 h)
        rw [hlt] at hin
        refine ⟨by rw [hset2]; exact ih1, ?_⟩
        rw [hset, hset2, Set.image_insert_eq, Submodule.span_insert_eq_span hin, ih2]
    · have h1 : {j : Fin t | (j : ℕ) < m + 1} = {j : Fin t | (j : ℕ) < m} := by
        ext j; simp only [Set.mem_ofPred_eq]; have := j.isLt; omega
      have h2 : {j : Fin t | j ∈ IAset A ∧ (j : ℕ) < m + 1} =
          {j : Fin t | j ∈ IAset A ∧ (j : ℕ) < m} := by
        ext j; simp only [Set.mem_ofPred_eq]; have := j.isLt
        constructor
        · rintro ⟨h1, _⟩; exact ⟨h1, by omega⟩
        · rintro ⟨h1, _⟩; exact ⟨h1, by omega⟩
      rw [h1, h2]
      exact ⟨ih1, ih2⟩

theorem IA_coe (A : Matrix (Fin d) (Fin t) ℤ) :
    {i : Fin t | i ∈ IAset A ∧ (i : ℕ) < t} = (IAset A : Set (Fin t)) := by
  ext i; simp

/-- `|I_A| ≤ d`: the columns at `I_A` are linearly independent. -/
theorem IA_card_le (A : Matrix (Fin d) (Fin t) ℤ) : (IAset A).card ≤ d := by
  have h := (IA_prefix A t).1
  rw [IA_coe] at h
  have := h.fintype_card_le_finrank
  rw [Module.finrank_fin_fun] at this
  simpa using this

/-- `|I_A| = d` when the columns span `ℚ^d` (RC); in general `|I_A| = rank A`, which `IA_prefix` contains. -/
theorem IA_card_eq (A : Matrix (Fin d) (Fin t) ℤ)
    (hspan : Submodule.span ℚ (Set.range (colQ A)) = ⊤) : (IAset A).card = d := by
  classical
  obtain ⟨h1, h2⟩ := IA_prefix A t
  rw [IA_coe] at h1 h2
  have huniv : {i : Fin t | (i : ℕ) < t} = Set.univ := by ext i; simp
  rw [huniv, Set.image_univ, hspan] at h2
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range (fun x : (IAset A : Set (Fin t)) => colQ A x)) := by
    rw [← Set.image_eq_range, h2]
  have := Module.finrank_eq_card_basis (Module.Basis.mk h1 htop)
  rw [Module.finrank_fin_fun] at this
  simpa using this.symm

/-- **Lemma 6.1′ (v)**, with `I_A` as a set: the least non-zero coordinate of a close `ϑ` lies in
`I_A`. -/
theorem lemma61v_IA (A : Matrix (Fin d) (Fin t) ℤ) (Rel : Finset (Fin t → ℤ))
    (hRel : ∀ σ : Fin d → Fin t, Function.Injective σ → (blockMat A σ).det ≠ 0 →
      ∀ j, j ∉ Set.range σ → cramerRel A σ j ∈ Rel)
    {τ s : ℝ} (hτs : τ < s) (Θ : Fin t → Set ℝ) (hsep0 : ∀ j, ∀ x ∈ Θ j, x ≠ 0 → s ≤ |x|)
    {ϑ : Fin t → ℝ} (hϑ : ∀ i, ϑ i ∈ Θ i) (hc : IsClose Rel τ ϑ) {i₀ : Fin t}
    (hbelow : ∀ j, j < i₀ → ϑ j = 0) (hne : ϑ i₀ ≠ 0)
    (hRC : Submodule.span ℚ (colQ A '' {i | i ≠ i₀}) = ⊤) : i₀ ∈ IAset A :=
  mem_IAset.2 (lemma61v_full A Rel hRel hτs Θ hsep0 hϑ hc hbelow hne hRC)

end DigitSums

#print axioms DigitSums.cramerRel_rel
#print axioms DigitSums.cramerRel_self
#print axioms DigitSums.cramerRel_support
#print axioms DigitSums.cramerRel_block
#print axioms DigitSums.cramer_coord_zero
#print axioms DigitSums.lemma61iv_cramer
#print axioms DigitSums.lemma61v_cramer
#print axioms DigitSums.lemma61iii_single
#print axioms DigitSums.block_exists
#print axioms DigitSums.lemma61v_full
#print axioms DigitSums.IA_card_le
#print axioms DigitSums.IA_card_eq
#print axioms DigitSums.lemma61v_IA
