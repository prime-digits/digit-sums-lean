import DigitSums.H4P.HL.E.T1Prop34K0

/-!
# T1Prop34 (shift invariance): the `U^{D}_{q[L]}` dual parametrization is almost shift invariant

For `Θ = ([1,L] × [1,L])^m` and any `1`-bounded `G`, shifting the first entry of each pair by
`s_i` changes `E_{θ ∈ Θ} G(θ)` by at most `∑_i 2|s_i| / L` (symmetric-difference count).
Hence the `U^{m}_{q[L]}` dual parametrization `V(θ)_i = q(θ_{i,1} - θ_{i,2})` is
`ShiftInv` for the box `□(Q[T], …)` with `Q = q r`, `δ = 2 m r T / L`
(`shiftInv_qL`), the hypothesis of `K0_abstract`.
-/

open Finset
open H4P.HL.E.R9f.CFZBox

namespace H4P.HL.E.T1Dens

/-- `#{t ∈ [1, L] : t - s ∉ [1, L]} ≤ |s|`. -/
theorem card_Icc_filter_shift_le (L : ℕ) (s : ℤ) :
    (#((Icc (1 : ℤ) L).filter (fun t => t - s ∉ Icc (1 : ℤ) L)) : ℤ) ≤ |s| := by
  rcases le_or_gt 0 s with hs | hs
  · have hsub : (Icc (1 : ℤ) L).filter (fun t => t - s ∉ Icc (1 : ℤ) L) ⊆ Icc 1 s := by
      intro t ht
      simp only [mem_filter, mem_Icc, not_and_or, not_le] at ht ⊢
      omega
    have := card_le_card hsub
    rw [Int.card_Icc] at this
    rw [abs_of_nonneg hs]
    have : (#((Icc (1 : ℤ) L).filter (fun t => t - s ∉ Icc (1 : ℤ) L)) : ℤ) ≤ (s + 1 - 1).toNat := by
      exact_mod_cast this
    omega
  · have hsub : (Icc (1 : ℤ) L).filter (fun t => t - s ∉ Icc (1 : ℤ) L) ⊆ Icc (L + s + 1) L := by
      intro t ht
      simp only [mem_filter, mem_Icc, not_and_or, not_le] at ht ⊢
      omega
    have := card_le_card hsub
    rw [Int.card_Icc] at this
    rw [abs_of_neg hs]
    have : (#((Icc (1 : ℤ) L).filter (fun t => t - s ∉ Icc (1 : ℤ) L)) : ℤ) ≤
        ((L : ℤ) + 1 - (L + s + 1)).toNat := by exact_mod_cast this
    omega

/-- `#{θ ∈ Θ : θ_i.1 - s ∉ [1,L]} ≤ |s| L (L²)^{m-1}`. -/
theorem card_bad_le {m L : ℕ} (i : Fin m) (s : ℤ) :
    ((#((Fintype.piFinset fun _ : Fin m => Icc (1 : ℤ) L ×ˢ Icc (1 : ℤ) L).filter
      (fun θ => (θ i).1 - s ∉ Icc (1 : ℤ) L)) : ℕ) : ℝ) ≤
      |(s : ℝ)| * L * ((L : ℝ) * L) ^ (m - 1) := by
  set I := Icc (1 : ℤ) L
  set Θ := Fintype.piFinset fun _ : Fin m => I ×ˢ I
  set E := (I ×ˢ I).filter (fun x => x.1 - s ∉ I)
  have h1 : Θ.filter (fun θ => (θ i).1 - s ∉ I) = Θ.filter (fun θ => θ i ∈ E) := by
    ext θ
    simp only [mem_filter, E]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨h, Fintype.mem_piFinset.1 h i, h'⟩
    · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
  have h2 : #(Θ.filter (fun θ => θ i ∈ E)) = ∑ x ∈ E, #(Θ.filter (fun θ => θ i = x)) := by
    rw [card_eq_sum_card_fiberwise (f := fun θ : Fin m → ℤ × ℤ => θ i)
      (s := Θ.filter (fun θ => θ i ∈ E)) (t := E)
      (fun θ hθ => by simpa using (mem_filter.1 hθ).2)]
    refine sum_congr rfl fun x hx => ?_
    congr 1
    ext θ; simp only [mem_filter]
    constructor
    · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h, h' ▸ hx⟩, h'⟩
  have h3 : ∀ x ∈ E, #(Θ.filter (fun θ => θ i = x)) = #(I ×ˢ I) ^ (m - 1) := by
    intro x hx
    have := Fintype.card_filter_piFinset_const_eq_of_mem (I ×ˢ I) i (mem_filter.1 hx).1
    simpa using this
  have h4 : (#E : ℤ) ≤ |s| * L := by
    have : E = ((I).filter (fun t => t - s ∉ I)) ×ˢ I := by
      ext x; simp [E, and_assoc, and_comm, and_left_comm]
    rw [this, card_product]
    have hI : #I = L := by simp [I]
    rw [hI]; push_cast
    exact mul_le_mul_of_nonneg_right (card_Icc_filter_shift_le L s) (by positivity)
  rw [h1, h2, sum_congr rfl h3, sum_const, smul_eq_mul, card_product]
  have hI : #I = L := by simp [I]
  rw [hI]; push_cast
  have h4' : (#E : ℝ) ≤ |(s : ℝ)| * L := by
    have := h4; rw [← Int.cast_abs]; exact_mod_cast this
  exact mul_le_mul_of_nonneg_right h4' (by positivity)

/-- **Shift lemma.** -/
theorem avg_shift_le {m L : ℕ} (hL : 1 ≤ L) (G : (Fin m → ℤ × ℤ) → ℝ) (hG : ∀ θ, |G θ| ≤ 1)
    (s : Fin m → ℤ) :
    |avg (Fintype.piFinset fun _ : Fin m => Icc (1 : ℤ) L ×ˢ Icc (1 : ℤ) L)
        (fun θ => G (fun i => ((θ i).1 + s i, (θ i).2))) -
      avg (Fintype.piFinset fun _ : Fin m => Icc (1 : ℤ) L ×ˢ Icc (1 : ℤ) L) G| ≤
      ∑ i, 2 * |(s i : ℝ)| / L := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : ∀ θ : Fin 0 → ℤ × ℤ, (fun i => ((θ i).1 + s i, (θ i).2)) = θ :=
      fun θ => funext fun i => i.elim0
    simp only [this, sub_self, abs_zero]
    positivity
  set I := Icc (1 : ℤ) L
  set Θ := Fintype.piFinset fun _ : Fin m => I ×ˢ I
  set sh : (Fin m → ℤ × ℤ) → (Fin m → ℤ × ℤ) := fun θ i => ((θ i).1 + s i, (θ i).2)
  set shi : (Fin m → ℤ × ℤ) → (Fin m → ℤ × ℤ) := fun θ i => ((θ i).1 - s i, (θ i).2)
  have hinj : Function.Injective sh := by
    intro θ θ' h; funext i
    have := congrFun h i
    simp only [sh, Prod.mk.injEq] at this
    exact Prod.ext (by linarith [this.1]) this.2
  set Θ' := Θ.image sh
  have hcard : #Θ' = #Θ := card_image_of_injective _ hinj
  have hΘpos : (0 : ℝ) < #Θ := by
    have : Θ.Nonempty := Fintype.piFinset_nonempty.2 fun _ =>
      (nonempty_Icc.2 (by exact_mod_cast hL)).product (nonempty_Icc.2 (by exact_mod_cast hL))
    exact_mod_cast this.card_pos
  have hΘcard : (#Θ : ℝ) = ((L : ℝ) * L) ^ m := by
    simp [Θ, I, Fintype.card_piFinset]
  have e1 : avg Θ (fun θ => G (sh θ)) = avg Θ' G := by
    unfold avg; rw [hcard, sum_image (fun a _ b _ h => hinj h)]
  rw [e1]
  unfold avg
  rw [hcard, ← mul_sub]
  -- `∑_{Θ'} G - ∑_Θ G = ∑_{Θ' \ Θ} G - ∑_{Θ \ Θ'} G`
  have hsd : ∑ x ∈ Θ', G x - ∑ x ∈ Θ, G x = ∑ x ∈ Θ' \ Θ, G x - ∑ x ∈ Θ \ Θ', G x := by
    rw [← sum_sdiff (inter_subset_left : Θ' ∩ Θ ⊆ Θ'), ← sum_sdiff (inter_subset_right : Θ' ∩ Θ ⊆ Θ),
      sdiff_inter_self_left, sdiff_inter_self_right]
    ring
  rw [hsd]
  have hbd : ∀ U : Finset (Fin m → ℤ × ℤ), |∑ x ∈ U, G x| ≤ #U := by
    intro U
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hG x).trans ?_)
    simp
  -- bad sets
  have hA : Θ \ Θ' ⊆ (univ : Finset (Fin m)).biUnion
      (fun i => Θ.filter (fun θ => (θ i).1 - s i ∉ I)) := by
    intro θ hθ
    rw [mem_sdiff] at hθ
    rw [mem_biUnion]
    by_contra hc
    push Not at hc
    apply hθ.2
    refine mem_image.2 ⟨shi θ, ?_, ?_⟩
    · simp only [Θ, Fintype.mem_piFinset, mem_product] at hθ ⊢
      intro i
      have h1 := hθ.1 i
      have h2 := hc i (mem_univ _)
      simp only [mem_filter, not_and, not_not] at h2
      exact ⟨h2 (Fintype.mem_piFinset.2 fun j => mem_product.2 (hθ.1 j)), h1.2⟩
    · funext i; simp [sh, shi]
  have hB : Θ' \ Θ ⊆ ((univ : Finset (Fin m)).biUnion
      (fun i => Θ.filter (fun θ => (θ i).1 - (-s i) ∉ I))).image sh := by
    intro θ hθ
    rw [mem_sdiff] at hθ
    obtain ⟨θ0, hθ0, rfl⟩ := mem_image.1 hθ.1
    refine mem_image.2 ⟨θ0, ?_, rfl⟩
    rw [mem_biUnion]
    by_contra hc
    push Not at hc
    apply hθ.2
    simp only [Θ, Fintype.mem_piFinset, mem_product] at hθ0 ⊢
    intro i
    have h2 := hc i (mem_univ _)
    simp only [mem_filter, not_and, not_not, sub_neg_eq_add] at h2
    exact ⟨h2 (Fintype.mem_piFinset.2 fun j => mem_product.2 (hθ0 j)), (hθ0 i).2⟩
  have hcA : (#(Θ \ Θ') : ℝ) ≤ ∑ i, |(s i : ℝ)| * L * ((L : ℝ) * L) ^ (m - 1) := by
    refine (Nat.cast_le.2 (card_le_card hA)).trans ?_
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    push_cast
    exact sum_le_sum fun i _ => card_bad_le i (s i)
  have hcB : (#(Θ' \ Θ) : ℝ) ≤ ∑ i, |(s i : ℝ)| * L * ((L : ℝ) * L) ^ (m - 1) := by
    refine (Nat.cast_le.2 ((card_le_card hB).trans card_image_le)).trans ?_
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    push_cast
    refine sum_le_sum fun i _ => ?_
    have := card_bad_le (m := m) (L := L) i (-s i)
    simp only [Int.cast_neg, abs_neg] at this
    exact this
  rw [abs_mul, abs_inv, abs_of_pos hΘpos]
  have hdiff : |∑ x ∈ Θ' \ Θ, G x - ∑ x ∈ Θ \ Θ', G x| ≤
      2 * ∑ i, |(s i : ℝ)| * L * ((L : ℝ) * L) ^ (m - 1) := by
    refine (abs_sub _ _).trans ?_
    linarith [hbd (Θ' \ Θ), hbd (Θ \ Θ')]
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  calc (#Θ : ℝ)⁻¹ * |∑ x ∈ Θ' \ Θ, G x - ∑ x ∈ Θ \ Θ', G x|
      ≤ (#Θ : ℝ)⁻¹ * (2 * ∑ i, |(s i : ℝ)| * L * ((L : ℝ) * L) ^ (m - 1)) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = ∑ i, 2 * |(s i : ℝ)| / L := by
        rw [hΘcard, mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        have hm' : m = (m - 1) + 1 := by omega
        rw [hm', pow_succ]
        field_simp
        ring_nf
        simp

/-- **`U^m_{q[L]}` duals are almost invariant under the box `□(qr[T], …)`**, `δ = 2 m r T / L`. -/
theorem shiftInv_qL {m L T : ℕ} (hL : 1 ≤ L) (q r : ℤ) (hr : 0 ≤ r) :
    ShiftInv (Fintype.piFinset fun _ : Fin m => Icc (1 : ℤ) L ×ˢ Icc (1 : ℤ) L)
      (fun θ i => q * ((θ i).1 - (θ i).2)) (fun _ => q * r) (fun _ => Icc (1 : ℤ) T)
      (2 * m * r * T / L) := by
  intro p hp g hg
  have hs : ∀ i, |((r * ((p i).1 - (p i).2) : ℤ) : ℝ)| ≤ r * T := by
    intro i
    have hpi := Fintype.mem_piFinset.1 hp i
    simp only [mem_product, mem_Icc] at hpi
    have h1 : |(p i).1 - (p i).2| ≤ (T : ℤ) := abs_le.2 ⟨by omega, by omega⟩
    have h2 : |r * ((p i).1 - (p i).2)| ≤ r * T := by
      rw [abs_mul, abs_of_nonneg hr]; exact mul_le_mul_of_nonneg_left h1 hr
    rw [← Int.cast_abs]; exact_mod_cast h2
  have key := avg_shift_le hL (fun θ => g (fun i => q * ((θ i).1 - (θ i).2))) (fun θ => hg _)
    (fun i => r * ((p i).1 - (p i).2))
  have e : (fun θ : Fin m → ℤ × ℤ => g (fun i => q * ((θ i).1 - (θ i).2) +
      q * r * ((p i).1 - (p i).2))) =
      (fun θ => g (fun i => q * (((θ i).1 + r * ((p i).1 - (p i).2)) - (θ i).2))) := by
    funext θ; congr 1; funext i; ring
  rw [e]
  refine key.trans ?_
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  calc ∑ i : Fin m, 2 * |((r * ((p i).1 - (p i).2) : ℤ) : ℝ)| / L
      ≤ ∑ _i : Fin m, 2 * ((r : ℝ) * T) / L := by
        refine sum_le_sum fun i _ => ?_
        exact div_le_div_of_nonneg_right (by linarith [hs i]) hLr.le
    _ = 2 * m * r * T / L := by simp; ring

end H4P.HL.E.T1Dens
