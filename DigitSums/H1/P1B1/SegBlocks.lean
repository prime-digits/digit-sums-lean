import Mathlib
import DigitSums.H1.P1B1.TermFullDigital

/-!
# Disjoint `l`-blocks inside the segments of a twisted cylinder (Duet E, p1b1, 20 Dec 2026)

Paper 1 (v4.2, proof of eq:eb-digital-base and prop:term-full Step 2): "taking `l = ...` gives
`≥ 0.39 √n/η₁` disjoint interior `l`-blocks". The count behind this is: cutting each free segment
`J` of a compatible block list into `⌊|J|/l⌋` consecutive `l`-blocks gives a family of pairwise
disjoint blocks inside single segments, and
`l · (ν + #segments) ≥ #free positions = m − #prescribed positions`.

* `segBlocks l i bs`: the starting points.
* `segBlocks_insideSeg`, `segBlocks_disjoint`, `card_segBlocks`, `freeLen_le`.
* `digital_savings_of_segments`: `digital_savings_split` with `ν = nblocks l bs` for any compatible
  block list `bs` covering `[0, m)`, and `l (ν + nsegs bs) ≥ m − npres bs`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.SegBlocks

open scoped BigOperators
open Real Finset
open DigitSums.H1.EndBlock DigitSums.H1.P1B1.TermFullDigital

/-- Starting points of the `l`-blocks cut from the segments of a block list starting at `i`. -/
def segBlocks (l : ℕ) : ℕ → List Blk → Finset ℕ
  | _, [] => ∅
  | i, .pres :: bs => segBlocks l (i + 1) bs
  | i, .seg L _ :: bs => (range (L / l)).image (fun j => i + j * l) ∪ segBlocks l (i + L) bs

/-- Number of `l`-blocks: `∑_J ⌊|J|/l⌋`. -/
def nblocks (l : ℕ) : List Blk → ℕ
  | [] => 0
  | .pres :: bs => nblocks l bs
  | .seg L _ :: bs => L / l + nblocks l bs

/-- Number of segments. -/
def nsegs : List Blk → ℕ
  | [] => 0
  | .pres :: bs => nsegs bs
  | .seg _ _ :: bs => nsegs bs + 1

/-- Number of free positions. -/
def freeLen : List Blk → ℕ
  | [] => 0
  | .pres :: bs => freeLen bs
  | .seg L _ :: bs => L + freeLen bs

theorem freeLen_add_npres : ∀ bs : List Blk, freeLen bs + npres bs = totLen bs
  | [] => rfl
  | .pres :: bs => by
      have := freeLen_add_npres bs
      simp only [freeLen, npres, totLen, Blk.len]; omega
  | .seg L _ :: bs => by
      have := freeLen_add_npres bs
      simp only [freeLen, npres, totLen, Blk.len]; omega

/-- `#free ≤ l (ν + #segments)`. -/
theorem freeLen_le {l : ℕ} (hl : 1 ≤ l) : ∀ bs : List Blk, freeLen bs ≤ l * (nblocks l bs + nsegs bs)
  | [] => by simp [freeLen]
  | .pres :: bs => by simpa [freeLen, nblocks, nsegs] using freeLen_le hl bs
  | .seg L _ :: bs => by
      have ih := freeLen_le hl bs
      have hL : L < l * (L / l + 1) := by
        have := Nat.lt_div_mul_add (a := L) (by omega : 0 < l)
        nlinarith [Nat.mul_comm (L / l) l]
      simp only [freeLen, nblocks, nsegs]
      nlinarith

/-- All starting points lie in `[i, i + totLen bs - l]`. -/
theorem segBlocks_range {l : ℕ} (hl : 1 ≤ l) :
    ∀ (bs : List Blk) (i s : ℕ), s ∈ segBlocks l i bs → i ≤ s ∧ s + l ≤ i + totLen bs
  | [], _, s, hs => by simp [segBlocks] at hs
  | .pres :: bs, i, s, hs => by
      have := segBlocks_range hl bs (i + 1) s hs
      simp only [totLen, Blk.len]; omega
  | .seg L _ :: bs, i, s, hs => by
      simp only [segBlocks, mem_union, mem_image, mem_range] at hs
      simp only [totLen, Blk.len]
      rcases hs with ⟨j, hj, rfl⟩ | hs
      · have h1 : (j + 1) * l ≤ L := by
          have := (Nat.lt_div_iff_mul_lt hl).1 hj
          calc (j + 1) * l ≤ L / l * l := Nat.mul_le_mul_right l (by omega)
            _ ≤ L := Nat.div_mul_le_self L l
        constructor
        · omega
        · nlinarith
      · have := segBlocks_range hl bs (i + L) s hs; omega

/-- Every block lies inside a single segment. -/
theorem segBlocks_insideSeg (C : TwCyl) {b m l : ℕ} (hl : 1 ≤ l) :
    ∀ (bs : List Blk) (i : ℕ), C.TCompat b i bs → i + totLen bs ≤ m →
      ∀ s ∈ segBlocks l i bs, C.InsideSeg m s l
  | [], _, _, _, s, hs => by simp [segBlocks] at hs
  | .pres :: bs, i, h, hm, s, hs => by
      refine segBlocks_insideSeg C hl bs (i + 1) h.2 ?_ s hs
      simp only [totLen, Blk.len] at hm; omega
  | .seg L φ :: bs, i, h, hm, s, hs => by
      obtain ⟨_, hfree, hcase, hrest⟩ := h
      simp only [totLen, Blk.len] at hm
      simp only [segBlocks, mem_union, mem_image, mem_range] at hs
      rcases hs with ⟨j, hj, rfl⟩ | hs
      · have h1 : (j + 1) * l ≤ L := by
          have := (Nat.lt_div_iff_mul_lt hl).1 hj
          calc (j + 1) * l ≤ L / l * l := Nat.mul_le_mul_right l (by omega)
            _ ≤ L := Nat.div_mul_le_self L l
        have hk : ∀ k < l, j * l + k < L := fun k hk => by nlinarith
        refine ⟨fun k hk' => ⟨?_, ?_⟩, ?_⟩
        · have := hk k hk'; omega
        · have := hfree (j * l + k) (hk k hk'); rwa [← add_assoc] at this
        · rcases hcase with ⟨t, ht1, ht2, _⟩ | ⟨hnone, _⟩
          · exact Or.inl ⟨t, by omega, by nlinarith⟩
          · refine Or.inr fun t k hk' => ?_
            have := hnone t (j * l + k) (hk k hk'); rwa [← add_assoc] at this
      · exact segBlocks_insideSeg C hl bs (i + L) hrest (by omega) s hs

/-- The blocks are pairwise disjoint. -/
theorem segBlocks_disjoint {l : ℕ} (hl : 1 ≤ l) :
    ∀ (bs : List Blk) (i : ℕ), ∀ s ∈ segBlocks l i bs, ∀ s' ∈ segBlocks l i bs,
      s ≠ s' → s + l ≤ s' ∨ s' + l ≤ s
  | [], _, s, hs, _, _, _ => by simp [segBlocks] at hs
  | .pres :: bs, i, s, hs, s', hs', hne => segBlocks_disjoint hl bs (i + 1) s hs s' hs' hne
  | .seg L _ :: bs, i, s, hs, s', hs', hne => by
      have hfirst : ∀ x ∈ (range (L / l)).image (fun j => i + j * l), x + l ≤ i + L := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        have h1 : (j + 1) * l ≤ L := by
          have := (Nat.lt_div_iff_mul_lt hl).1 (mem_range.mp hj)
          calc (j + 1) * l ≤ L / l * l := Nat.mul_le_mul_right l (mem_range.mp hj)
            _ ≤ L := Nat.div_mul_le_self L l
        nlinarith
      simp only [segBlocks, mem_union] at hs hs'
      rcases hs with hs | hs <;> rcases hs' with hs' | hs'
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hs
        obtain ⟨j', _, rfl⟩ := mem_image.mp hs'
        have hjj : j ≠ j' := fun h => hne (by rw [h])
        rcases Nat.lt_or_gt_of_ne hjj with h | h
        · left; nlinarith
        · right; nlinarith
      · have := hfirst s hs
        have := (segBlocks_range hl bs (i + L) s' hs').1
        left; omega
      · have := hfirst s' hs'
        have := (segBlocks_range hl bs (i + L) s hs).1
        right; omega
      · exact segBlocks_disjoint hl bs (i + L) s hs s' hs' hne

/-- `|segBlocks| = ∑_J ⌊|J|/l⌋`. -/
theorem card_segBlocks {l : ℕ} (hl : 1 ≤ l) :
    ∀ (bs : List Blk) (i : ℕ), (segBlocks l i bs).card = nblocks l bs
  | [], _ => by simp [segBlocks, nblocks]
  | .pres :: bs, i => by simp only [segBlocks, nblocks]; exact card_segBlocks hl bs (i + 1)
  | .seg L _ :: bs, i => by
      simp only [segBlocks, nblocks]
      have hinj : Set.InjOn (fun j => i + j * l) ↑(range (L / l)) := by
        intro j _ j' _ h
        have : j * l = j' * l := by simpa using h
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
      have hdisj : Disjoint ((range (L / l)).image (fun j => i + j * l)) (segBlocks l (i + L) bs) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        have h1 : (j + 1) * l ≤ L := by
          have := (Nat.lt_div_iff_mul_lt hl).1 (mem_range.mp hj)
          calc (j + 1) * l ≤ L / l * l := Nat.mul_le_mul_right l (mem_range.mp hj)
            _ ≤ L := Nat.div_mul_le_self L l
        have := (segBlocks_range hl bs (i + L) _ hx').1
        nlinarith
      rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj, card_range,
        card_segBlocks hl bs (i + L)]

/-- **Digital savings with the block count made explicit.** For any compatible block list `bs`
covering `[0,m)`, `digital_savings_split` holds with `ν = nblocks l bs`, and
`l (ν + nsegs bs) + npres bs ≥ m`. -/
theorem digital_savings_of_segments (C : TwCyl) {b m : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m)
    (hd : C.Disj) {l : ℕ} (hl : 1 ≤ l) (bs : List Blk) (hbs : C.TCompat b 0 bs)
    (hlen : totLen bs = m)
    (wt : ℕ → ℝ) (hwt : ∀ u, 0 ≤ wt u) (Uset : Finset ℕ) {U0 : ℝ} (hU0 : 1 ≤ U0) (K : ℕ)
    (hUset : ∀ u ∈ Uset, 1 < u ∧ Nat.Coprime u b ∧ ¬ (u ∣ C.r0))
    (hlow : ∀ u ∈ Uset, (u : ℝ) < U0 → Real.logb b ((u : ℝ) * (C.r0 : ℝ)) + 2 ≤ (l : ℝ))
    (htop : ∀ u ∈ Uset, (u : ℝ) < U0 * 2 ^ K)
    (w X : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k)
    (hw : ∀ k < K, ∀ u ∈ Uset, dyU U0 k ≤ u → (u : ℝ) < 2 * dyU U0 k → wt u ≤ w k)
    (hwin : ∀ k < K, ∃ (s0 m' : ℕ) (bs' : List Blk), s0 + m' ≤ m ∧
      4 * dyU U0 k ^ 2 ≤ (b : ℝ) ^ m' ∧ C.TCompat b s0 bs' ∧ totLen bs' = m' ∧
      8 * (b : ℝ) ^ (winZ C.Z s0 m').card * (bs'.map (segW b)).prod ≤ X k) :
    m ≤ l * (nblocks l bs + nsegs bs) + npres bs ∧
    ∑ u ∈ Uset, wt u * redSum C b m u ≤
      (1 - cb b) ^ nblocks l bs *
          ∑ u ∈ Uset.filter (fun u : ℕ => (u : ℝ) < U0), wt u * (u.totient : ℝ) +
        ∑ k ∈ range K, w k * X k := by
  refine ⟨?_, ?_⟩
  · have h1 := freeLen_add_npres bs
    have h2 := freeLen_le hl bs
    omega
  · have hS := segBlocks_insideSeg C (b := b) (m := m) hl bs 0 hbs (by omega)
    have hSd := segBlocks_disjoint hl bs 0
    have h := digital_savings_split C hb hZ hd (segBlocks l 0 bs) hS hSd wt hwt Uset hU0 K
      hUset hlow htop w X hw0 hw hwin
    rwa [card_segBlocks hl bs 0] at h

end DigitSums.H1.P1B1.SegBlocks

#print axioms DigitSums.H1.P1B1.SegBlocks.freeLen_add_npres
#print axioms DigitSums.H1.P1B1.SegBlocks.freeLen_le
#print axioms DigitSums.H1.P1B1.SegBlocks.segBlocks_insideSeg
#print axioms DigitSums.H1.P1B1.SegBlocks.segBlocks_disjoint
#print axioms DigitSums.H1.P1B1.SegBlocks.card_segBlocks
#print axioms DigitSums.H1.P1B1.SegBlocks.digital_savings_of_segments
