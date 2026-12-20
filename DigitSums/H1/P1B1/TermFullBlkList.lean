import Mathlib
import DigitSums.H1.P1B1.SegBlocks
import DigitSums.H1.P1B1.WindowClip

/-!
# The canonical (maximal-segment) block list of a twisted cylinder (Duet E, thread b1blk, 20 Dec 2026)

Paper 1 (v4.2, proof of eq:eb-digital-base and prop:term-full Step 2): the free positions of a twisted
cylinder split into maximal segments `J` on which the run label (which `R_t`, or none) is constant.
Here this block list is constructed for any `TwCyl` with disjoint runs:

* `blList C b i k`: positions `[i, i+k)`, a `pres` block for each prescribed position, one `seg` block
  for each maximal run of free positions with a constant label, phase `θ` at its start.
* `blist_tcompat`: it is `TCompat` (needs `Disj`); `totLen_blist`, `npres_blist` (`= #(Z ∩ [i,i+k))`).
* `nsegs_blist_le`: `nsegs ≤ [i ∉ Z] + #S'`, `startsIn_blist_le`: block starts in `(a, c)` are at most
  `#((Z ∪ S') ∩ (a,c))`, where `S'` = free positions `j > i` whose predecessor is prescribed or carries
  another label (`blSegStarts`).
* `blSegStarts_sub`: `S' ⊆ {c} ∪ (Z \ collar) + 1 ∪ {st_t} ∪ {st_t + len_t}` when `[0,c) ∪ [m-c,m) ⊆ Z`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.EndBlock.TwCyl

open Finset
open DigitSums.H1.EndBlock DigitSums.H1.P1B1.SegBlocks DigitSums.H1.P1B1.WindowClip

variable (C : TwCyl)

/-- Positions `a`, `a'` carry the same run label. -/
def BlSame (a a' : ℕ) : Prop := ∀ t : Fin C.T, C.inR t a ↔ C.inR t a'

instance (a a' : ℕ) : Decidable (C.BlSame a a') := by unfold BlSame; infer_instance

/-- Prepend position `i` to the block list of `[i+1, ·)`. -/
noncomputable def blMerge (b i : ℕ) (rest : List Blk) : List Blk :=
  if i ∈ C.Z then .pres :: rest
  else match rest with
    | [] => [.seg 1 (C.θ b i)]
    | .pres :: tl => .seg 1 (C.θ b i) :: .pres :: tl
    | .seg L φ :: tl => if C.BlSame i (i + 1) then .seg (L + 1) (C.θ b i) :: tl
        else .seg 1 (C.θ b i) :: .seg L φ :: tl

lemma blMerge_Z {b i : ℕ} (hi : i ∈ C.Z) (rest : List Blk) : C.blMerge b i rest = .pres :: rest := by
  simp [blMerge, hi]

lemma blMerge_nil {b i : ℕ} (hi : i ∉ C.Z) : C.blMerge b i [] = [.seg 1 (C.θ b i)] := by
  simp [blMerge, hi]

lemma blMerge_pres {b i : ℕ} (hi : i ∉ C.Z) (tl : List Blk) :
    C.blMerge b i (.pres :: tl) = .seg 1 (C.θ b i) :: .pres :: tl := by
  simp [blMerge, hi]

lemma blMerge_same {b i : ℕ} (hi : i ∉ C.Z) (hs : C.BlSame i (i + 1)) (L : ℕ) (φ : ℝ) (tl : List Blk) :
    C.blMerge b i (.seg L φ :: tl) = .seg (L + 1) (C.θ b i) :: tl := by
  simp [blMerge, hi, hs]

lemma blMerge_diff {b i : ℕ} (hi : i ∉ C.Z) (hs : ¬ C.BlSame i (i + 1)) (L : ℕ) (φ : ℝ)
    (tl : List Blk) :
    C.blMerge b i (.seg L φ :: tl) = .seg 1 (C.θ b i) :: .seg L φ :: tl := by
  simp [blMerge, hi, hs]

/-- The canonical block list of positions `[i, i+k)`. -/
noncomputable def blList (b : ℕ) : ℕ → ℕ → List Blk
  | _, 0 => []
  | i, k + 1 => C.blMerge b i (blList b (i + 1) k)

/-- Invariant: `pres` on prescribed positions; `seg L φ` at `j`: `L ≥ 1`, free, constant label,
`φ = θ_j`. -/
def BlOK (b : ℕ) : ℕ → List Blk → Prop
  | _, [] => True
  | i, .pres :: bs => i ∈ C.Z ∧ BlOK b (i + 1) bs
  | i, .seg L φ :: bs => 1 ≤ L ∧ (∀ k < L, i + k ∉ C.Z ∧ C.BlSame (i + k) i) ∧ φ = C.θ b i ∧
      BlOK b (i + L) bs

lemma blOK_merge {b i : ℕ} {rest : List Blk} (h : C.BlOK b (i + 1) rest) :
    C.BlOK b i (C.blMerge b i rest) := by
  by_cases hi : i ∈ C.Z
  · rw [C.blMerge_Z hi]; exact ⟨hi, h⟩
  have hsingle : ∀ r, C.BlOK b (i + 1) r → C.BlOK b i (.seg 1 (C.θ b i) :: r) := fun r hr =>
    ⟨le_refl _, fun k hk => by
      have : k = 0 := by omega
      subst this; exact ⟨by simpa using hi, fun t => by simp⟩, rfl, hr⟩
  rcases rest with _ | ⟨_ | ⟨L, φ⟩, tl⟩
  · rw [C.blMerge_nil hi]; exact hsingle _ h
  · rw [C.blMerge_pres hi]; exact hsingle _ h
  · by_cases hs : C.BlSame i (i + 1)
    · rw [C.blMerge_same hi hs]
      obtain ⟨hL, hfree, _, htl⟩ := h
      refine ⟨by omega, fun k hk => ?_, rfl, by rwa [show i + (L + 1) = i + 1 + L by omega]⟩
      rcases k with _ | k
      · exact ⟨by simpa using hi, fun t => by simp⟩
      · obtain ⟨h1, h2⟩ := hfree k (by omega)
        rw [show i + (k + 1) = i + 1 + k by omega]
        exact ⟨h1, fun t => (h2 t).trans (hs t).symm⟩
    · rw [C.blMerge_diff hi hs]; exact hsingle _ h

lemma blOK_blist (b : ℕ) : ∀ k i, C.BlOK b i (C.blList b i k)
  | 0, _ => trivial
  | k + 1, i => C.blOK_merge (blOK_blist b k (i + 1))

lemma tcompat_of_blOK {b : ℕ} (hd : C.Disj) :
    ∀ (bs : List Blk) (i : ℕ), C.BlOK b i bs → C.TCompat b i bs
  | [], _, _ => trivial
  | .pres :: bs, i, h => ⟨h.1, tcompat_of_blOK hd bs (i + 1) h.2⟩
  | .seg L φ :: bs, i, h => by
      obtain ⟨hL, hfree, hφ, hrest⟩ := h
      refine ⟨hL, fun k hk => (hfree k hk).1, ?_, tcompat_of_blOK hd bs (i + L) hrest⟩
      by_cases hex : ∃ t, C.inR t i
      · obtain ⟨t, ht⟩ := hex
        left
        refine ⟨t, ht.1, ?_, by rw [hφ, C.θ_of_inR hd ht]⟩
        have := ((hfree (L - 1) (by omega)).2 t).2 ht
        have h2 := this.2
        rw [show i + (L - 1) = i + L - 1 by omega] at h2
        omega
      · push_neg at hex
        right
        refine ⟨fun t k hk h' => hex t (((hfree k hk).2 t).1 h'), ?_⟩
        rw [hφ, C.θ_of_not_inR hex]

theorem blist_tcompat {b : ℕ} (hd : C.Disj) (i k : ℕ) : C.TCompat b i (C.blList b i k) :=
  C.tcompat_of_blOK hd _ _ (C.blOK_blist b k i)

lemma totLen_merge (b i : ℕ) (rest : List Blk) :
    totLen (C.blMerge b i rest) = totLen rest + 1 := by
  by_cases hi : i ∈ C.Z
  · rw [C.blMerge_Z hi]; simp [totLen, Blk.len]; omega
  rcases rest with _ | ⟨_ | ⟨L, φ⟩, tl⟩
  · rw [C.blMerge_nil hi]; simp [totLen, Blk.len]
  · rw [C.blMerge_pres hi]; simp [totLen, Blk.len]; omega
  · by_cases hs : C.BlSame i (i + 1)
    · rw [C.blMerge_same hi hs]; simp [totLen, Blk.len]; omega
    · rw [C.blMerge_diff hi hs]; simp [totLen, Blk.len]; omega

theorem totLen_blist (b : ℕ) : ∀ k i, totLen (C.blList b i k) = k
  | 0, _ => rfl
  | k + 1, i => by simp only [blList, totLen_merge, totLen_blist b k (i + 1)]

lemma npres_merge (b i : ℕ) (rest : List Blk) :
    npres (C.blMerge b i rest) = npres rest + (if i ∈ C.Z then 1 else 0) := by
  by_cases hi : i ∈ C.Z
  · rw [C.blMerge_Z hi, if_pos hi]; simp [npres]
  rw [if_neg hi]
  rcases rest with _ | ⟨_ | ⟨L, φ⟩, tl⟩
  · rw [C.blMerge_nil hi]; simp [npres]
  · rw [C.blMerge_pres hi]; simp [npres]
  · by_cases hs : C.BlSame i (i + 1)
    · rw [C.blMerge_same hi hs]; simp [npres]
    · rw [C.blMerge_diff hi hs]; simp [npres]

theorem npres_blist (b : ℕ) : ∀ k i, npres (C.blList b i k) = ((Ico i (i + k)).filter (· ∈ C.Z)).card
  | 0, i => by simp [blList, npres]
  | k + 1, i => by
      simp only [blList, npres_merge, npres_blist b k (i + 1)]
      rw [show i + (k + 1) = i + 1 + k by omega]
      have : Ico i (i + 1 + k) = insert i (Ico (i + 1) (i + 1 + k)) := by
        ext x; simp only [mem_insert, mem_Ico]; omega
      rw [this, filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (by simp)]
      · rfl

/-- Segment starts other than the first position: free `j ∈ (i, i+k)` whose predecessor is
prescribed or carries another label. -/
noncomputable def blSegStarts (i k : ℕ) : Finset ℕ :=
  (Ioo i (i + k)).filter (fun j => j ∉ C.Z ∧ (j - 1 ∈ C.Z ∨ ¬ C.BlSame (j - 1) j))

lemma blSegStarts_mono (i k : ℕ) : C.blSegStarts (i + 1) k ⊆ C.blSegStarts i (k + 1) := by
  intro j hj
  simp only [blSegStarts, mem_filter, mem_Ioo] at hj ⊢
  exact ⟨⟨by omega, by omega⟩, hj.2⟩

lemma card_blSegStarts_succ {i k : ℕ} (hk : 0 < k) (hfree : i + 1 ∉ C.Z)
    (hcond : i ∈ C.Z ∨ ¬ C.BlSame i (i + 1)) :
    (C.blSegStarts (i + 1) k).card + 1 ≤ (C.blSegStarts i (k + 1)).card := by
  have hsub : insert (i + 1) (C.blSegStarts (i + 1) k) ⊆ C.blSegStarts i (k + 1) := by
    intro j hj
    rcases mem_insert.1 hj with rfl | hj
    · simp only [blSegStarts, mem_filter, mem_Ioo]
      exact ⟨⟨by omega, by omega⟩, hfree, by simpa using hcond⟩
    · exact C.blSegStarts_mono i k hj
  have hnot : i + 1 ∉ C.blSegStarts (i + 1) k := by simp [blSegStarts]
  have := card_le_card hsub
  rwa [card_insert_of_notMem hnot] at this

/-- Shape of the head of `blList i (k+1)`. -/
lemma blist_head (b i k : ℕ) :
    (i ∈ C.Z ∧ ∃ tl, C.blList b i (k + 1) = .pres :: tl) ∨
      (i ∉ C.Z ∧ ∃ L φ tl, C.blList b i (k + 1) = .seg L φ :: tl) := by
  rw [show C.blList b i (k + 1) = C.blMerge b i (C.blList b (i + 1) k) from rfl]
  generalize C.blList b (i + 1) k = r
  by_cases hi : i ∈ C.Z
  · left; exact ⟨hi, _, C.blMerge_Z hi _⟩
  · right
    refine ⟨hi, ?_⟩
    rcases r with _ | ⟨_ | ⟨L, φ⟩, tl⟩
    · exact ⟨_, _, _, C.blMerge_nil hi⟩
    · exact ⟨_, _, _, C.blMerge_pres hi tl⟩
    · by_cases hs : C.BlSame i (i + 1)
      · exact ⟨_, _, _, C.blMerge_same hi hs L φ tl⟩
      · exact ⟨_, _, _, C.blMerge_diff hi hs L φ tl⟩

/-- `nsegs ≤ [i ∉ Z] + #S'`. -/
theorem nsegs_blist_le (b : ℕ) : ∀ k i, nsegs (C.blList b i k) ≤
    (if 0 < k ∧ i ∉ C.Z then 1 else 0) + (C.blSegStarts i k).card
  | 0, i => by simp [blList, nsegs]
  | k + 1, i => by
      have ih := nsegs_blist_le b k (i + 1)
      have hmono := card_le_card (C.blSegStarts_mono i k)
      rw [show C.blList b i (k + 1) = C.blMerge b i (C.blList b (i + 1) k) from rfl]
      by_cases hi : i ∈ C.Z
      · rw [C.blMerge_Z hi, if_neg (fun h => h.2 hi)]
        simp only [nsegs]
        by_cases hk : 0 < k ∧ i + 1 ∉ C.Z
        · rw [if_pos hk] at ih
          have := C.card_blSegStarts_succ hk.1 hk.2 (Or.inl hi)
          omega
        · rw [if_neg hk] at ih; omega
      · rw [if_pos ⟨by omega, hi⟩]
        rcases k with _ | k
        · rw [show C.blList b (i + 1) 0 = [] from rfl, C.blMerge_nil hi]; simp [nsegs]
        rcases C.blist_head b (i + 1) k with ⟨h1, tl, htl⟩ | ⟨h1, L, φ, tl, htl⟩
        · rw [htl, C.blMerge_pres hi]
          rw [htl, if_neg (fun h => h.2 h1)] at ih
          simp only [nsegs] at ih ⊢
          omega
        · rw [if_pos ⟨by omega, h1⟩, htl] at ih
          rw [htl]
          by_cases hs : C.BlSame i (i + 1)
          · rw [C.blMerge_same hi hs]; simp only [nsegs] at ih ⊢; omega
          · rw [C.blMerge_diff hi hs]; simp only [nsegs] at ih ⊢
            have := C.card_blSegStarts_succ (k := k + 1) (by omega) h1 (Or.inr hs)
            omega

/-- Prescribed positions and segment starts in `(i, i+k) ∩ (a, c)`. -/
noncomputable def blTg (a c i k : ℕ) : Finset ℕ :=
  (((Ioo i (i + k)).filter (· ∈ C.Z) ∪ C.blSegStarts i k).filter (fun j => a < j ∧ j < c))

lemma startsIn_pres' (a c i : ℕ) (bs : List Blk) :
    startsIn a c i (.pres :: bs) = (if a < i ∧ i < c then 1 else 0) + startsIn a c (i + 1) bs := rfl

lemma startsIn_seg' (a c i L : ℕ) (φ : ℝ) (bs : List Blk) :
    startsIn a c i (.seg L φ :: bs) = (if a < i ∧ i < c then 1 else 0) + startsIn a c (i + L) bs := rfl

lemma startsIn_nil' (a c i : ℕ) : startsIn a c i [] = 0 := rfl

/-- Block starts in `(a, c)`: at most the prescribed positions and segment starts there. -/
theorem startsIn_blist_le (b a c : ℕ) : ∀ k i, startsIn a c i (C.blList b i k) ≤
    (if 0 < k ∧ a < i ∧ i < c then 1 else 0) + (C.blTg a c i k).card
  | 0, i => by simp [blList, startsIn]
  | k + 1, i => by
      have ih := startsIn_blist_le b a c k (i + 1)
      have hmono : C.blTg a c (i + 1) k ⊆ C.blTg a c i (k + 1) := by
        intro j hj
        simp only [blTg, mem_filter, mem_union, mem_Ioo] at hj ⊢
        refine ⟨?_, hj.2⟩
        rcases hj.1 with h | h
        · left; exact ⟨⟨by omega, by omega⟩, h.2⟩
        · right; exact C.blSegStarts_mono i k h
      have hmc := card_le_card hmono
      generalize hw1 : (if a < i + 1 ∧ i + 1 < c then 1 else 0) = w1
      have hins : 0 < k → (i + 1 ∈ C.Z ∨ i ∈ C.Z ∨ ¬ C.BlSame i (i + 1)) →
          w1 + (C.blTg a c (i + 1) k).card ≤ (C.blTg a c i (k + 1)).card := by
        intro hk hcond
        rw [← hw1]
        split_ifs with hw
        · have hsub : insert (i + 1) (C.blTg a c (i + 1) k) ⊆ C.blTg a c i (k + 1) := by
            intro j hj
            rcases mem_insert.1 hj with rfl | hj
            · simp only [blTg, mem_filter, mem_union, mem_Ioo]
              refine ⟨?_, hw⟩
              by_cases hz : i + 1 ∈ C.Z
              · left; exact ⟨⟨by omega, by omega⟩, hz⟩
              · right
                simp only [blSegStarts, mem_filter, mem_Ioo]
                exact ⟨⟨by omega, by omega⟩, hz, by simpa [hz] using hcond⟩
            · exact hmono hj
          have hnot : i + 1 ∉ C.blTg a c (i + 1) k := by simp [blTg, blSegStarts]
          have := card_le_card hsub
          rw [card_insert_of_notMem hnot] at this; omega
        · omega
      rw [show C.blList b i (k + 1) = C.blMerge b i (C.blList b (i + 1) k) from rfl]
      simp only [show 0 < k + 1 from by omega, true_and]
      generalize hw0 : (if a < i ∧ i < c then 1 else 0) = w0
      rcases k with _ | k
      · rw [show C.blList b (i + 1) 0 = [] from rfl]
        by_cases hi : i ∈ C.Z
        · rw [C.blMerge_Z hi]; simp only [startsIn_pres', startsIn_seg', startsIn_nil']; rw [hw0]; omega
        · rw [C.blMerge_nil hi]; simp only [startsIn_pres', startsIn_seg', startsIn_nil']; rw [hw0]; omega
      simp only [show 0 < k + 1 from by omega, true_and] at ih
      rw [hw1] at ih
      by_cases hi : i ∈ C.Z
      · rw [C.blMerge_Z hi]
        simp only [startsIn_pres', startsIn_seg', startsIn_nil']
        rw [hw0]
        have := hins (by omega) (Or.inr (Or.inl hi))
        omega
      · rcases C.blist_head b (i + 1) k with ⟨h1, tl, htl⟩ | ⟨h1, L, φ, tl, htl⟩
        · rw [htl, C.blMerge_pres hi]; rw [htl] at ih
          simp only [startsIn_pres', startsIn_seg', startsIn_nil'] at ih ⊢
          have hl : (if a < i + 1 ∧ i + 1 < c then 1 else 0) ≤ w1 := by subst hw1; split_ifs <;> omega
          rw [hw0]
          have := hins (by omega) (Or.inl h1)
          omega
        · rw [htl]; rw [htl] at ih
          by_cases hs : C.BlSame i (i + 1)
          · rw [C.blMerge_same hi hs]
            simp only [startsIn_pres', startsIn_seg', startsIn_nil'] at ih ⊢
            have hl : (if a < i + 1 ∧ i + 1 < c then 1 else 0) ≤ w1 := by subst hw1; split_ifs <;> omega
            rw [hw0, show i + (L + 1) = i + 1 + L by omega]
            omega
          · rw [C.blMerge_diff hi hs]
            simp only [startsIn_pres', startsIn_seg', startsIn_nil'] at ih ⊢
            have hl : (if a < i + 1 ∧ i + 1 < c then 1 else 0) ≤ w1 := by subst hw1; split_ifs <;> omega
            rw [hw0]
            have := hins (by omega) (Or.inr (Or.inr hs))
            omega

/-! ### End-block geometry -/

/-- With both collars `[0,c) ∪ [m-c,m)` prescribed, the segment starts in `(0, m)` are `c`, a successor
of an interior prescribed position, or a run endpoint. -/
theorem blSegStarts_sub {m c : ℕ} (hcol : range c ∪ Ico (m - c) m ⊆ C.Z) :
    C.blSegStarts 0 m ⊆ insert c (((C.Z \ (range c ∪ Ico (m - c) m)).image (· + 1)) ∪
      (univ.image C.st ∪ univ.image (fun t => C.st t + C.len t))) := by
  intro j hj
  simp only [blSegStarts, mem_filter, mem_Ioo, zero_add] at hj
  obtain ⟨⟨hj0, hjm⟩, hjZ, hcond⟩ := hj
  have hjc : c ≤ j := by
    by_contra h; exact hjZ (hcol (mem_union_left _ (mem_range.2 (by omega))))
  have hjmc : j < m - c := by
    by_contra h; exact hjZ (hcol (mem_union_right _ (mem_Ico.2 ⟨by omega, hjm⟩)))
  rcases hcond with hz | hlab
  · by_cases hjc' : j = c
    · rw [hjc']; exact mem_insert_self _ _
    · apply mem_insert_of_mem; apply mem_union_left
      refine mem_image.2 ⟨j - 1, mem_sdiff.2 ⟨hz, ?_⟩, by omega⟩
      simp only [mem_union, mem_range, mem_Ico]; omega
  · apply mem_insert_of_mem; apply mem_union_right
    simp only [BlSame, not_forall] at hlab
    obtain ⟨t, ht⟩ := hlab
    simp only [inR] at ht
    by_cases h1 : C.st t ≤ j - 1 ∧ j - 1 < C.st t + C.len t
    · have h2 : ¬ (C.st t ≤ j ∧ j < C.st t + C.len t) := fun h2 => ht ⟨fun _ => h2, fun _ => h1⟩
      apply mem_union_right
      exact mem_image.2 ⟨t, mem_univ _, by omega⟩
    · have h2 : C.st t ≤ j ∧ j < C.st t + C.len t := by
        by_contra h2; exact ht ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      apply mem_union_left
      exact mem_image.2 ⟨t, mem_univ _, by omega⟩

/-- **Segment count of the canonical list**: `nsegs ≤ #Z_int + 2T + 2`. -/
theorem nsegs_blist_endblock (b : ℕ) {m c : ℕ} (hcol : range c ∪ Ico (m - c) m ⊆ C.Z) :
    nsegs (C.blList b 0 m) ≤ (C.Z \ (range c ∪ Ico (m - c) m)).card + 2 * C.T + 2 := by
  have h1 := C.nsegs_blist_le b m 0
  have h2 := card_le_card (C.blSegStarts_sub hcol)
  have h3 := card_insert_le c (((C.Z \ (range c ∪ Ico (m - c) m)).image (· + 1)) ∪
      (univ.image C.st ∪ univ.image (fun t => C.st t + C.len t)))
  have h4 := card_union_le ((C.Z \ (range c ∪ Ico (m - c) m)).image (· + 1))
    (univ.image C.st ∪ univ.image (fun t => C.st t + C.len t))
  have h5 := card_union_le (univ.image C.st) (univ.image (fun t => C.st t + C.len t))
  have h6 := card_image_le (s := C.Z \ (range c ∪ Ico (m - c) m)) (f := (· + 1))
  have h7 := card_image_le (s := (univ : Finset (Fin C.T))) (f := C.st)
  have h8 := card_image_le (s := (univ : Finset (Fin C.T))) (f := fun t => C.st t + C.len t)
  simp only [card_univ, Fintype.card_fin] at h7 h8
  split_ifs at h1 <;> omega

/-- **Block starts in an interior window** `(a, a')`, `c ≤ a`, `a' ≤ m - c`: at most
`2 #Z_int + 2T`. -/
theorem startsIn_blist_endblock (b : ℕ) {m c a a' : ℕ} (hcol : range c ∪ Ico (m - c) m ⊆ C.Z)
    (ha : c ≤ a) (ha' : a' ≤ m - c) :
    startsIn a a' 0 (C.blList b 0 m) ≤ 2 * (C.Z \ (range c ∪ Ico (m - c) m)).card + 2 * C.T := by
  have h1 := C.startsIn_blist_le b a a' m 0
  rw [if_neg (by omega)] at h1
  set Zi := C.Z \ (range c ∪ Ico (m - c) m)
  have hsub : C.blTg a a' 0 m ⊆ Zi ∪ (Zi.image (· + 1) ∪
        (univ.image C.st ∪ univ.image (fun t => C.st t + C.len t))) := by
    intro j hj
    simp only [blTg, mem_filter, mem_union, mem_Ioo] at hj
    obtain ⟨hj1, hja, hja'⟩ := hj
    have hjZi : j ∈ C.Z → j ∈ Zi := fun hz => by
      simp only [Zi, mem_sdiff, mem_union, mem_range, mem_Ico]; exact ⟨hz, by omega⟩
    rcases hj1 with ⟨_, hz⟩ | hs
    · exact mem_union_left _ (hjZi hz)
    · have := C.blSegStarts_sub hcol hs
      rcases mem_insert.1 this with rfl | h
      · omega
      · exact mem_union_right _ h
  have h2 := card_le_card hsub
  have h4 := card_union_le Zi (Zi.image (· + 1) ∪
        (univ.image C.st ∪ univ.image (fun t => C.st t + C.len t)))
  have h4' := card_union_le (Zi.image (· + 1))
        (univ.image C.st ∪ univ.image (fun t => C.st t + C.len t))
  have h5 := card_union_le (univ.image C.st) (univ.image (fun t => C.st t + C.len t))
  have h6 := card_image_le (s := Zi) (f := (· + 1))
  have h7 := card_image_le (s := (univ : Finset (Fin C.T))) (f := C.st)
  have h8 := card_image_le (s := (univ : Finset (Fin C.T))) (f := fun t => C.st t + C.len t)
  simp only [card_univ, Fintype.card_fin] at h7 h8
  omega

/-- `npres` of the canonical list over `[0, m)` with `Z ⊆ [0, m)` is `#Z`. -/
theorem npres_blist_eq (b : ℕ) {m : ℕ} (hZ : C.Z ⊆ range m) : npres (C.blList b 0 m) = C.Z.card := by
  rw [npres_blist, zero_add]
  congr 1
  ext x
  simp only [mem_filter, mem_Ico]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨⟨Nat.zero_le _, mem_range.1 (hZ h)⟩, h⟩

end DigitSums.H1.EndBlock.TwCyl

#print axioms DigitSums.H1.EndBlock.TwCyl.blist_tcompat
#print axioms DigitSums.H1.EndBlock.TwCyl.totLen_blist
#print axioms DigitSums.H1.EndBlock.TwCyl.npres_blist
#print axioms DigitSums.H1.EndBlock.TwCyl.npres_blist_eq
#print axioms DigitSums.H1.EndBlock.TwCyl.nsegs_blist_le
#print axioms DigitSums.H1.EndBlock.TwCyl.startsIn_blist_le
#print axioms DigitSums.H1.EndBlock.TwCyl.blSegStarts_sub
#print axioms DigitSums.H1.EndBlock.TwCyl.nsegs_blist_endblock
#print axioms DigitSums.H1.EndBlock.TwCyl.startsIn_blist_endblock
