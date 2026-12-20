/-
  ReadB/Few.lean — paper §6, lem:few, the counting core:
  * if τ(y) is determined by the hidden part Q(y) ∩ U of a tested set and the bits of y there,
    then on the words with |Q(y) ∩ U| ≤ m, τ takes at most ∑_{i≤m} C(|U|,i) 2^i values;
  * the words lying in τ-classes of fewer than c elements number at most (#values)·c.
-/
import ReadB.Spec

open Finset

namespace ReadB

variable {n : ℕ} {β : Type*} [DecidableEq β]

/-- Values of `τ` on words with few hidden tested coordinates. -/
theorem card_image_few (U : Finset (Fin n)) (S : Finset (Word n)) (Q : Word n → Finset (Fin n))
    (τ : Word n → β) (m : ℕ)
    (hdet : ∀ y ∈ S, ∀ y' ∈ S, Q y ∩ U = Q y' ∩ U → (∀ i ∈ Q y ∩ U, y i = y' i) → τ y = τ y') :
    ((S.filter fun y => (Q y ∩ U).card ≤ m).image τ).card
      ≤ ∑ i ∈ range (m + 1), U.card.choose i * 2 ^ i := by
  classical
  set S' := S.filter fun y => (Q y ∩ U).card ≤ m with hS'
  -- the key of a word
  let key : Word n → Finset (Fin n) × Finset (Fin n) := fun y =>
    (Q y ∩ U, (Q y ∩ U).filter fun i => y i = true)
  let Keys := (U.powerset.filter fun A => A.card ≤ m).biUnion fun A => A.powerset.image fun T => (A, T)
  -- τ factors through key on S'
  have hfac : ∀ y ∈ S', ∀ y' ∈ S', key y = key y' → τ y = τ y' := by
    intro y hy y' hy' h
    simp only [key, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    apply hdet y (mem_filter.1 hy).1 y' (mem_filter.1 hy').1 h1
    intro i hi
    have hi' : i ∈ Q y' ∩ U := h1 ▸ hi
    have := congrArg (fun s => i ∈ s) h2
    simp only [mem_filter, hi, hi', true_and, eq_iff_iff] at this
    cases hyi : y i <;> cases hy'i : y' i <;> simp_all
  -- |τ(S')| ≤ |key(S')|
  have h1 : (S'.image τ).card ≤ (S'.image key).card := by
    let g : β → Finset (Fin n) × Finset (Fin n) := fun v =>
      if h : ∃ y ∈ S', τ y = v then key (Classical.choose h) else (∅, ∅)
    apply card_le_card_of_injOn g
    · intro v hv
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
      have h : ∃ y' ∈ S', τ y' = τ y := ⟨y, hy, rfl⟩
      simp only [g, dif_pos h]
      exact mem_image_of_mem _ (Classical.choose_spec h).1
    · intro v hv v' hv' hg
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
      obtain ⟨y', hy', rfl⟩ := mem_image.1 hv'
      have h : ∃ z ∈ S', τ z = τ y := ⟨y, hy, rfl⟩
      have h' : ∃ z ∈ S', τ z = τ y' := ⟨y', hy', rfl⟩
      simp only [g, dif_pos h, dif_pos h'] at hg
      have := hfac _ (Classical.choose_spec h).1 _ (Classical.choose_spec h').1 hg
      rw [(Classical.choose_spec h).2, (Classical.choose_spec h').2] at this
      exact this
  -- |key(S')| ≤ |Keys|
  have h2 : S'.image key ⊆ Keys := by
    intro k hk
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hk
    have hc := (mem_filter.1 hy).2
    refine mem_biUnion.2 ⟨Q y ∩ U, mem_filter.2 ⟨mem_powerset.2 inter_subset_right, hc⟩, ?_⟩
    exact mem_image.2 ⟨_, mem_powerset.2 (filter_subset _ _), rfl⟩
  have h3 : Keys.card ≤ ∑ A ∈ U.powerset.filter (fun A => A.card ≤ m), 2 ^ A.card := by
    refine card_biUnion_le.trans (sum_le_sum fun A _ => ?_)
    exact card_image_le.trans (by rw [card_powerset])
  have h4 : ∑ A ∈ U.powerset.filter (fun A => A.card ≤ m), 2 ^ A.card
      ≤ ∑ i ∈ range (m + 1), U.card.choose i * 2 ^ i := by
    rw [sum_filter, sum_powerset_apply_card (fun c => if c ≤ m then 2 ^ c else 0)]
    simp only [smul_eq_mul, mul_ite, mul_zero]
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro c hc
      simp only [mem_filter, mem_range] at hc ⊢
      omega
    · intro _ _ _; exact Nat.zero_le _
  calc (S'.image τ).card ≤ (S'.image key).card := h1
    _ ≤ Keys.card := card_le_card h2
    _ ≤ _ := h3.trans h4

/-- Words in small classes: at most (#values) · c of them. -/
theorem card_small_classes (S : Finset (Word n)) (τ : Word n → β) (c : ℕ) :
    (S.filter fun y => (S.filter fun y' => τ y' = τ y).card < c).card ≤ (S.image τ).card * c := by
  classical
  have hsub : (S.filter fun y => (S.filter fun y' => τ y' = τ y).card < c)
      ⊆ ((S.image τ).filter fun v => (S.filter fun y' => τ y' = v).card < c).biUnion
          fun v => S.filter fun y' => τ y' = v := by
    intro y hy
    obtain ⟨hyS, hsmall⟩ := mem_filter.1 hy
    refine mem_biUnion.2 ⟨τ y, mem_filter.2 ⟨mem_image_of_mem _ hyS, hsmall⟩, ?_⟩
    exact mem_filter.2 ⟨hyS, rfl⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ v ∈ (S.image τ).filter (fun v => (S.filter fun y' => τ y' = v).card < c),
          (S.filter fun y' => τ y' = v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ (S.image τ).filter (fun v => (S.filter fun y' => τ y' = v).card < c), c :=
        sum_le_sum fun v hv => (mem_filter.1 hv).2.le
    _ ≤ ∑ _v ∈ S.image τ, c := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
    _ = (S.image τ).card * c := by rw [sum_const, smul_eq_mul]

end ReadB
