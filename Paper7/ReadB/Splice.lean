/-
  ReadB/Splice.lean — paper §7, "The splice": the deterministic end of the proof of thm:rect.
  Given a word x, disjoint coordinate sets A, B, red variations y (agree with x off A, same blue
  terms, same red tested pattern on B) and blue variations z (agree with x off B, same red terms,
  same blue tested pattern on A), every combination satisfies the red terms of y and the blue
  terms of z; hence D red and D blue variations give a rectangle of leg size D in ∩F.
-/
import ReadB.Spec

open Finset

namespace ReadB

variable {n k : ℕ}

/-- The combination: `y` on `A`, `z` on `B`, `x` elsewhere. -/
def combine (A B : Finset (Fin n)) (x y z : Word n) : Word n :=
  fun i => if i ∈ A then y i else if i ∈ B then z i else x i

/-- The coordinates tested by the terms with indices in `J`. -/
def pattern (t : Fin k → Word n → Term n) (J : Finset (Fin k)) (x : Word n) : Finset (Fin n) :=
  J.biUnion fun j => (t j x).tested

theorem sat_lit {t : Term n} {x : Word n} (h : t.Sat x) {l : Lit n} (hl : l ∈ t) :
    x l.var = l.val := h l hl

theorem mem_tested {t : Term n} {l : Lit n} (hl : l ∈ t) : l.var ∈ t.tested :=
  mem_image_of_mem _ hl

/-- A word satisfying a term agrees on that term's variables with any other word satisfying it. -/
theorem agree_of_sat {t : Term n} {x z : Word n} (hx : t.Sat x) (hz : t.Sat z) {i : Fin n}
    (hi : i ∈ t.tested) : z i = x i := by
  obtain ⟨l, hl, rfl⟩ := mem_image.1 hi
  rw [hx l hl, hz l hl]

/-- **The splice.** -/
theorem splice (t : Fin k → Word n → Term n) (R : Finset (Fin k)) (A B : Finset (Fin n))
    (hAB : Disjoint A B) (x y z : Word n)
    (hsat : ∀ j (v : Word n), v = x ∨ v = y ∨ v = z → (t j v).Sat v)
    (hyA : ∀ i, i ∉ A → y i = x i) (hzB : ∀ i, i ∉ B → z i = x i)
    (hyblue : ∀ j, j ∉ R → t j y = t j x) (hzred : ∀ j, j ∈ R → t j z = t j x)
    (hypat : pattern t R y ∩ B = pattern t R x ∩ B)
    (hzpat : pattern t Rᶜ z ∩ A = pattern t Rᶜ x ∩ A) :
    (∀ j, j ∈ R → (t j y).Sat (combine A B x y z)) ∧
      (∀ j, j ∉ R → (t j z).Sat (combine A B x y z)) := by
  have hy := fun j => hsat j y (Or.inr (Or.inl rfl))
  have hz := fun j => hsat j z (Or.inr (Or.inr rfl))
  have hx := fun j => hsat j x (Or.inl rfl)
  constructor
  · intro j hj l hl
    show combine A B x y z l.var = l.val
    have e : y l.var = l.val := hy j l hl
    rw [← e]
    unfold combine
    by_cases hiA : l.var ∈ A
    · rw [if_pos hiA]
    · rw [if_neg hiA]
      by_cases hiB : l.var ∈ B
      · rw [if_pos hiB]
        -- l.var is tested by a red term of x
        have hmem : l.var ∈ pattern t R y ∩ B :=
          mem_inter.2 ⟨mem_biUnion.2 ⟨j, hj, mem_tested hl⟩, hiB⟩
        rw [hypat] at hmem
        obtain ⟨j', hj', hi'⟩ := mem_biUnion.1 (mem_inter.1 hmem).1
        -- z satisfies t j' x = t j' z
        have hzx : (t j' x).Sat z := by rw [← hzred j' hj']; exact hz j'
        rw [agree_of_sat (hx j') hzx hi', hyA _ hiA]
      · rw [if_neg hiB, hyA _ hiA]
  · intro j hj l hl
    show combine A B x y z l.var = l.val
    have e : z l.var = l.val := hz j l hl
    rw [← e]
    unfold combine
    by_cases hiA : l.var ∈ A
    · rw [if_pos hiA]
      have hiB : l.var ∉ B := fun h => disjoint_left.1 hAB hiA h
      have hmem : l.var ∈ pattern t Rᶜ z ∩ A :=
        mem_inter.2 ⟨mem_biUnion.2 ⟨j, mem_compl.2 hj, mem_tested hl⟩, hiA⟩
      rw [hzpat] at hmem
      obtain ⟨j', hj', hi'⟩ := mem_biUnion.1 (mem_inter.1 hmem).1
      have hyx : (t j' x).Sat y := by rw [← hyblue j' (mem_compl.1 hj')]; exact hy j'
      rw [agree_of_sat (hx j') hyx hi', hzB _ hiB]
    · rw [if_neg hiA]
      by_cases hiB : l.var ∈ B
      · rw [if_pos hiB]
      · rw [if_neg hiB, hzB _ hiB]

/-- **The splice gives a rectangle.** `D` red variations (distinct, agreeing with `x` off `A`) and
`D` blue variations (agreeing with `x` off `B`), all with terms in the DNFs, give a rectangle of
leg size `D` in `∩F`. -/
theorem splice_rect (F : Fin k → DNF n) (t : Fin k → Word n → Term n) (R : Finset (Fin k))
    (A B : Finset (Fin n)) (hAB : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (x : Word n) (Ys Zs : Finset (Word n)) (D : ℕ) (hYs : D ≤ Ys.card) (hZs : D ≤ Zs.card)
    (hsat : ∀ j (v : Word n), (v = x ∨ v ∈ Ys ∨ v ∈ Zs) → (t j v).Sat v ∧ t j v ∈ F j)
    (hyA : ∀ y ∈ Ys, ∀ i, i ∉ A → y i = x i) (hzB : ∀ z ∈ Zs, ∀ i, i ∉ B → z i = x i)
    (hyblue : ∀ y ∈ Ys, ∀ j, j ∉ R → t j y = t j x)
    (hzred : ∀ z ∈ Zs, ∀ j, j ∈ R → t j z = t j x)
    (hypat : ∀ y ∈ Ys, pattern t R y ∩ B = pattern t R x ∩ B)
    (hzpat : ∀ z ∈ Zs, pattern t Rᶜ z ∩ A = pattern t Rᶜ x ∩ A) :
    HasRect {w | w ∈ inter F} D := by
  classical
  let rA : Word n → (A → Bool) := fun y a => y a
  let rB : Word n → (B → Bool) := fun z b => z b
  have iA : Set.InjOn rA Ys := by
    intro y hy y' hy' h
    funext i
    by_cases hi : i ∈ A
    · have := congrFun h ⟨i, hi⟩; simpa [rA] using this
    · rw [hyA y hy i hi, hyA y' hy' i hi]
  have iB : Set.InjOn rB Zs := by
    intro z hz z' hz' h
    funext i
    by_cases hi : i ∈ B
    · have := congrFun h ⟨i, hi⟩; simpa [rB] using this
    · rw [hzB z hz i hi, hzB z' hz' i hi]
  refine ⟨A, B, x, Ys.image rA, Zs.image rB, hAB, hA, hB, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn iA]; exact_mod_cast hYs
  · rw [card_image_of_injOn iB]; exact_mod_cast hZs
  · intro ya hya zb hzb
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hya
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hzb
    have hw : rectWord A B x (rA y) (rB z) = combine A B x y z := by
      funext i
      simp only [rectWord, combine, rA, rB]
      by_cases hiA : i ∈ A
      · simp [hiA]
      · by_cases hiB : i ∈ B <;> simp [hiA, hiB]
    rw [hw]
    obtain ⟨hred, hblue⟩ := splice t R A B hAB x y z
      (fun j v hv => (hsat j v (by
        rcases hv with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hy)
        · exact Or.inr (Or.inr hz))).1)
      (hyA y hy) (hzB z hz) (hyblue y hy) (hzred z hz) (hypat y hy) (hzpat z hz)
    simp only [Set.mem_setOf_eq, inter, mem_filter, mem_univ, true_and]
    intro j
    by_cases hj : j ∈ R
    · exact ⟨t j y, (hsat j y (Or.inr (Or.inl hy))).2, hred j hj⟩
    · exact ⟨t j z, (hsat j z (Or.inr (Or.inr hz))).2, hblue j hj⟩

end ReadB
