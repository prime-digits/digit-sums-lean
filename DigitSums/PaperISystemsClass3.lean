import DigitSums.PaperIClass3
import DigitSums.PaperICramer

/-!
# The draft's Proposition 6.3′, class (3), with Lemma 6.1′ (iv), (v) proved

Draft: `notes/unified-systems-proof.tex`, Proposition `prop:mainU` (6.3′), class (3), and Lemma
`lem:rotU`. `class3_systems_const` (`PaperIClass3.lean`) takes Lemma 6.1′ (iv) and (v) and
`|I_A| = d` as hypotheses; here they are derived from RC, the Cramer relations and the grid
spacing (`PaperICramer.lean`).

`class3_systems_full`: let `A` be a `d × t` integer matrix with RC in the form "for every `i` two
blocks `S₁(i)`, `S₂(i)` with disjoint index sets, avoiding `i`, with `det ≠ 0`"; let `ℜ` contain every
Cramer relation; let the grids `Θ_i` have distinct points at least `s > 2τ` apart and non-zero points
at least `s` from `0`. With Lemma 5.1 (g) (`|c_i(x)| ≤ δ ≤ 4Gη` for `x ≠ 0`), (f)
(`Σ_x |c_i(x)|² ≤ 4`) and Lemma 6.1′ (i) (`|J| ≤ R`) as hypotheses, the sum of `∏_i c_i(ϑ_i) J(ϑ)`
over the non-zero close `ϑ ∈ Θ` is at most `d 2^{t-1-2d} 4^{d+1} G η R`, the draft's `c₃ G η R`.
-/

namespace DigitSums

open Finset

variable {d t : ℕ}

/-- The columns of a block with `det A_S ≠ 0` span `ℚ^d`. -/
theorem span_block_top (A : Matrix (Fin d) (Fin t) ℤ) (σ : Fin d → Fin t)
    (hdet : (blockMat A σ).det ≠ 0) :
    Submodule.span ℚ (Set.range (fun k => colQ A (σ k))) = ⊤ := by
  have hU : IsUnit ((blockMat A σ).map (Int.castRingHom ℚ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    intro h
    have h' : ((blockMat A σ).det : ℚ) = 0 := by simpa using h
    exact hdet (by exact_mod_cast h')
  have hli := Matrix.linearIndependent_col_iff_isUnit.2 hU
  have hcol : ((blockMat A σ).map (Int.castRingHom ℚ)).col = fun k => colQ A (σ k) := by
    funext k i; simp [Matrix.col, blockMat, colQ]
  rw [hcol] at hli
  exact hli.span_eq_top_of_card_eq_finrank' (by simp)

/-- The columns other than `i₀` span `ℚ^d` when a block avoiding `i₀` has `det ≠ 0`. -/
theorem span_avoid_top (A : Matrix (Fin d) (Fin t) ℤ) (σ : Fin d → Fin t)
    (hdet : (blockMat A σ).det ≠ 0) {i₀ : Fin t} (hS : ∀ k, σ k ≠ i₀) :
    Submodule.span ℚ (colQ A '' {i | i ≠ i₀}) = ⊤ :=
  eq_top_iff.2 ((span_block_top A σ hdet).symm.le.trans
    (Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨σ k, hS k, rfl⟩)))

/-- The least index with `ϑ_i ≠ 0` (and `0` if there is none). -/
noncomputable def leastNZ (ht : 0 < t) (ϑ : Fin t → ℝ) : Fin t := by
  classical
  exact if h : (univ.filter (fun i => ϑ i ≠ 0)).Nonempty then (univ.filter (fun i => ϑ i ≠ 0)).min' h
    else ⟨0, ht⟩

theorem leastNZ_spec (ht : 0 < t) {ϑ : Fin t → ℝ} (hϑ : ϑ ≠ 0) :
    ϑ (leastNZ ht ϑ) ≠ 0 ∧ ∀ j, j < leastNZ ht ϑ → ϑ j = 0 := by
  classical
  have hne : (univ.filter (fun i => ϑ i ≠ 0)).Nonempty := by
    by_contra h
    apply hϑ
    funext i
    by_contra hi
    exact h ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  have hdef : leastNZ ht ϑ = (univ.filter (fun i => ϑ i ≠ 0)).min' hne := by
    unfold leastNZ; simp only [hne, ↓reduceDIte]
  rw [hdef]
  refine ⟨(mem_filter.1 (min'_mem _ hne)).2, fun j hj => ?_⟩
  by_contra h
  exact absurd (min'_le _ j (mem_filter.2 ⟨mem_univ _, h⟩)) (not_le.2 hj)

open Classical in
/-- **Proposition 6.3′, class (3)**, with Lemma 6.1′ (iv), (v) and `|I_A| = d` proved. -/
theorem class3_systems_full (A : Matrix (Fin d) (Fin t) ℤ) (ht : 0 < t)
    (Rel : Finset (Fin t → ℤ))
    (hRel : ∀ σ : Fin d → Fin t, Function.Injective σ → (blockMat A σ).det ≠ 0 →
      ∀ j, j ∉ Set.range σ → cramerRel A σ j ∈ Rel)
    (S₁ S₂ : Fin t → Fin d → Fin t) (hinj₁ : ∀ i, Function.Injective (S₁ i))
    (hinj₂ : ∀ i, Function.Injective (S₂ i)) (hdet₁ : ∀ i, (blockMat A (S₁ i)).det ≠ 0)
    (hdet₂ : ∀ i, (blockMat A (S₂ i)).det ≠ 0) (hav₁ : ∀ i k, S₁ i k ≠ i)
    (hav₂ : ∀ i k, S₂ i k ≠ i) (hdisj : ∀ i k l, S₁ i k ≠ S₂ i l)
    {τ s : ℝ} (hτ0 : 0 ≤ τ) (hτs : 2 * τ < s) (Θ : Fin t → Finset ℝ)
    (hsep : ∀ j, ∀ x ∈ Θ j, ∀ y ∈ Θ j, x ≠ y → s ≤ |x - y|)
    (hsep0 : ∀ j, ∀ x ∈ Θ j, x ≠ 0 → s ≤ |x|)
    (c : Fin t → ℝ → ℂ) (J : (Fin t → ℝ) → ℂ) {δ R G η : ℝ} (hδ0 : 0 ≤ δ)
    (hδG : δ ≤ 4 * G * η) (hg : ∀ i, ∀ x ∈ Θ i, x ≠ 0 → ‖c i x‖ ≤ δ)
    (hf : ∀ i, ∑ x ∈ Θ i, ‖c i x‖ ^ 2 ≤ 4) (hJ : ∀ ϑ, ‖J ϑ‖ ≤ R) :
    ‖∑ ϑ ∈ (Fintype.piFinset Θ).filter (fun ϑ => ϑ ≠ 0 ∧ IsClose Rel τ ϑ),
        (∏ i, c i (ϑ i)) * J ϑ‖ ≤ d * 2 ^ (t - 1 - 2 * d) * 4 ^ (d + 1) * G * η * R := by
  classical
  set K := (Fintype.piFinset Θ).filter (fun ϑ => ϑ ≠ 0 ∧ IsClose Rel τ ϑ) with hKdef
  have memK : ∀ ϑ ∈ K, (∀ i, ϑ i ∈ Θ i) ∧ ϑ ≠ 0 ∧ IsClose Rel τ ϑ := by
    intro ϑ hϑ
    rw [hKdef, mem_filter, Fintype.mem_piFinset] at hϑ
    exact ⟨hϑ.1, hϑ.2⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hJ 0)
  have hτs' : τ < s := by linarith
  -- `|I_A| = d`
  have hIA : (IAset A).card = d := by
    apply IA_card_eq
    exact eq_top_iff.2 ((span_block_top A (S₁ ⟨0, ht⟩) (hdet₁ _)).symm.le.trans
      (Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨S₁ ⟨0, ht⟩ k, rfl⟩)))
  -- (v): the least non-zero index lies in `I_A`
  have hi0 : ∀ ϑ ∈ K, leastNZ ht ϑ ∈ IAset A := by
    intro ϑ hϑ
    obtain ⟨hΘ, hne, hc⟩ := memK ϑ hϑ
    obtain ⟨hne0, hbelow⟩ := leastNZ_spec ht hne
    exact lemma61v_IA A Rel hRel hτs' (fun i => (Θ i : Set ℝ)) hsep0 hΘ hc hbelow hne0
      (span_avoid_top A _ (hdet₁ _) (hav₁ _))
  -- (iv): injectivity on the blocks
  have hinjK : ∀ (σ : Fin d → Fin t), Function.Injective σ → (blockMat A σ).det ≠ 0 →
      Set.InjOn (fun ϑ : Fin t → ℝ => fun j : (univ.image σ) => ϑ j) K := by
    intro σ hσ hdet ϑ hϑ ϑ' hϑ' heq
    obtain ⟨hΘ, -, hc⟩ := memK ϑ hϑ
    obtain ⟨hΘ', -, hc'⟩ := memK ϑ' hϑ'
    refine lemma61iv_cramer A σ hdet Rel (hRel σ hσ hdet) hτs (fun i => (Θ i : Set ℝ)) hsep hΘ hΘ'
      hc hc' (fun k => ?_)
    have := congrFun heq ⟨σ k, mem_image.2 ⟨k, mem_univ _, rfl⟩⟩
    simpa using this
  refine class3_systems_const K c J Θ (fun ϑ hϑ => (memK ϑ hϑ).1) (IAset A) (leastNZ ht) hi0
    (fun i => univ.image (S₁ i)) (fun i => univ.image (S₂ i)) hIA ?_ ?_ ?_ ?_ ?_
    (fun i _ => hinjK _ (hinj₁ i) (hdet₁ i)) (fun i _ => hinjK _ (hinj₂ i) (hdet₂ i))
    hδ0 hR0 hδG ?_ (fun ϑ _ => hJ ϑ) hf
  · intro i _
    rw [disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨k, _, rfl⟩ := mem_image.1 hx₁
    obtain ⟨l, _, hl⟩ := mem_image.1 hx₂
    exact hdisj i k l hl.symm
  · intro i _ h
    obtain ⟨k, _, hk⟩ := mem_image.1 h
    exact hav₁ i k hk
  · intro i _ h
    obtain ⟨k, _, hk⟩ := mem_image.1 h
    exact hav₂ i k hk
  · intro i _
    rw [card_image_of_injective _ (hinj₁ i), card_univ, Fintype.card_fin]
  · intro i _
    rw [card_image_of_injective _ (hinj₂ i), card_univ, Fintype.card_fin]
  · intro ϑ hϑ
    obtain ⟨hΘ, hne, -⟩ := memK ϑ hϑ
    exact hg _ _ (hΘ _) (leastNZ_spec ht hne).1

end DigitSums

#print axioms DigitSums.span_block_top
#print axioms DigitSums.leastNZ_spec
#print axioms DigitSums.class3_systems_full
