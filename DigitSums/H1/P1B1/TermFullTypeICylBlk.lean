import Mathlib
import DigitSums.H1.P1B1.TermFullTypeICyl

/-!
# Block lists of the top-digit sub-cylinders (Duet E, thread b1cyl, 20 Dec 2026)

For a compatible block list `bs` of `C` (length `m`) and a cut `j0 ≤ m`, the list
`bsTop = clip(bs, [0, j0)) ++ (m - j0) × pres` is compatible with every sub-cylinder
`topCyl C b m j0 c`, has length `m`, at most `npres bs + (m - j0)` prescribed blocks, at most
`nsegs bs` segments, the same segment blocks below `j0`, and no more block starts than `bs`
in any window below `j0` (`bsTop_facts`).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullTypeICyl

open Finset
open scoped BigOperators
open DigitSums.H1.EndBlock DigitSums.H1.P1B1.SegBlocks DigitSums.H1.P1B1.WindowClip

lemma tcompat_top_of_low (C : TwCyl) {b m j0 c : ℕ} :
    ∀ (bs : List Blk) (i : ℕ), C.TCompat b i bs → i + totLen bs ≤ j0 →
      (topCyl C b m j0 c).TCompat b i bs
  | [], _, _, _ => trivial
  | .pres :: bs, i, h, hj => by
      obtain ⟨hiZ, hbs⟩ := h
      simp only [totLen, Blk.len] at hj
      exact ⟨mem_union_left _ hiZ, tcompat_top_of_low C bs (i + 1) hbs (by omega)⟩
  | .seg L φ :: bs, i, h, hj => by
      obtain ⟨hL, hfree, hcase, hbs⟩ := h
      simp only [totLen, Blk.len] at hj
      refine ⟨hL, fun k hk => ?_, hcase, tcompat_top_of_low C bs (i + L) hbs (by omega)⟩
      intro hmem
      rcases mem_union.1 hmem with h1 | h1
      · exact hfree k hk h1
      · have := (mem_Ico.1 h1).1; omega

lemma tcompat_append (C : TwCyl) {b : ℕ} :
    ∀ (xs : List Blk) (i : ℕ) (ys : List Blk), C.TCompat b i xs →
      C.TCompat b (i + totLen xs) ys → C.TCompat b i (xs ++ ys)
  | [], i, ys, _, h => by simpa [totLen] using h
  | .pres :: xs, i, ys, hx, hy => by
      obtain ⟨hiZ, hxs⟩ := hx
      refine ⟨hiZ, tcompat_append C xs (i + 1) ys hxs ?_⟩
      simp only [totLen, Blk.len] at hy
      rwa [show i + 1 + totLen xs = i + (1 + totLen xs) by ring]
  | .seg L φ :: xs, i, ys, hx, hy => by
      obtain ⟨hL, hfree, hcase, hxs⟩ := hx
      refine ⟨hL, hfree, hcase, tcompat_append C xs (i + L) ys hxs ?_⟩
      simp only [totLen, Blk.len] at hy
      rwa [show i + L + totLen xs = i + (L + totLen xs) by ring]

lemma tcompat_top_replicate (C : TwCyl) {b m j0 c : ℕ} :
    ∀ (k i : ℕ), j0 ≤ i → i + k ≤ m → (topCyl C b m j0 c).TCompat b i (List.replicate k Blk.pres)
  | 0, _, _, _ => trivial
  | k + 1, i, hi, hk => by
      rw [List.replicate_succ]
      exact ⟨mem_union_right _ (mem_Ico.2 ⟨hi, by omega⟩),
        tcompat_top_replicate C k (i + 1) (by omega) (by omega)⟩

lemma totLen_append : ∀ xs ys : List Blk, totLen (xs ++ ys) = totLen xs + totLen ys
  | [], ys => by simp [totLen]
  | B :: xs, ys => by simp only [List.cons_append, totLen, totLen_append xs ys]; ring

lemma npres_append : ∀ xs ys : List Blk, npres (xs ++ ys) = npres xs + npres ys
  | [], ys => by simp [npres]
  | .pres :: xs, ys => by simp only [List.cons_append, npres, npres_append xs ys]; ring
  | .seg _ _ :: xs, ys => by simp only [List.cons_append, npres, npres_append xs ys]

lemma nsegs_append : ∀ xs ys : List Blk, nsegs (xs ++ ys) = nsegs xs + nsegs ys
  | [], ys => by simp [nsegs]
  | .pres :: xs, ys => by simp only [List.cons_append, nsegs, nsegs_append xs ys]
  | .seg _ _ :: xs, ys => by simp only [List.cons_append, nsegs, nsegs_append xs ys]; ring

lemma startsIn_append (a c : ℕ) : ∀ (xs : List Blk) (i : ℕ) (ys : List Blk),
    startsIn a c i (xs ++ ys) = startsIn a c i xs + startsIn a c (i + totLen xs) ys
  | [], i, ys => by simp [startsIn, totLen]
  | B :: xs, i, ys => by
      simp only [List.cons_append, startsIn, totLen, startsIn_append a c xs (i + B.len) ys]
      rw [show i + B.len + totLen xs = i + (B.len + totLen xs) by ring]; ring

lemma totLen_replicate : ∀ k : ℕ, totLen (List.replicate k Blk.pres) = k
  | 0 => rfl
  | k + 1 => by rw [List.replicate_succ, totLen, totLen_replicate k, Blk.len]; ring

lemma npres_replicate : ∀ k : ℕ, npres (List.replicate k Blk.pres) = k
  | 0 => rfl
  | k + 1 => by rw [List.replicate_succ, npres, npres_replicate k]

lemma nsegs_replicate : ∀ k : ℕ, nsegs (List.replicate k Blk.pres) = 0
  | 0 => rfl
  | k + 1 => by rw [List.replicate_succ, nsegs, nsegs_replicate k]

lemma startsIn_replicate (a c : ℕ) : ∀ (k i : ℕ), c ≤ i →
    startsIn a c i (List.replicate k Blk.pres) = 0
  | 0, _, _ => rfl
  | k + 1, i, hi => by
      rw [List.replicate_succ, startsIn, startsIn_replicate a c k (i + Blk.len .pres) (by
        simp only [Blk.len]; omega), if_neg (by omega)]

lemma npres_clip_le (b a c : ℕ) : ∀ (bs : List Blk) (i : ℕ), npres (clip b a c i bs) ≤ npres bs
  | [], _ => by simp [clip, npres]
  | B :: bs, i => by
      have ih := npres_clip_le b a c bs (i + B.len)
      simp only [clip]
      split_ifs
      · cases B with
        | pres => simp only [piece, npres]; omega
        | seg L φ => simp only [piece, npres]; omega
      · cases B with
        | pres => simp only [npres]; omega
        | seg L φ => simp only [npres]; omega

lemma nsegs_clip_le (b a c : ℕ) : ∀ (bs : List Blk) (i : ℕ), nsegs (clip b a c i bs) ≤ nsegs bs
  | [], _ => by simp [clip, nsegs]
  | B :: bs, i => by
      have ih := nsegs_clip_le b a c bs (i + B.len)
      simp only [clip]
      split_ifs
      · cases B with
        | pres => simp only [piece, nsegs]; omega
        | seg L φ => simp only [piece, nsegs]; omega
      · cases B with
        | pres => simp only [nsegs]; omega
        | seg L φ => simp only [nsegs]; omega

lemma startsIn_clip_le (b a c' j0 : ℕ) : ∀ (bs : List Blk) (i : ℕ),
    startsIn a c' i (clip b 0 j0 i bs) ≤ startsIn a c' i bs
  | [], _ => by simp [clip, startsIn]
  | B :: bs, i => by
      have ih := startsIn_clip_le b a c' j0 bs (i + B.len)
      simp only [clip]
      split_ifs with hcond
      · have hpl : (piece b 0 j0 i B).len = B.len ∨ j0 ≤ i + B.len := by
          cases B with
          | pres => left; rfl
          | seg L φ =>
              simp only [piece, Blk.len]
              by_cases h : i + L ≤ j0
              · left; rw [min_eq_left h]; omega
              · right; omega
        rcases hpl with hpl | hpl
        · simp only [startsIn, hpl]; omega
        · simp only [startsIn, clip_nil_of_le b 0 j0 bs (i + B.len) hpl]
          have : startsIn a c' (i + (piece b 0 j0 i B).len) [] = 0 := rfl
          omega
      · by_cases hj : j0 ≤ i + B.len
        · rw [clip_nil_of_le b 0 j0 bs (i + B.len) hj]
          simp only [startsIn]; omega
        · have hB0 : B.len = 0 := by
            have h1 : max i 0 = i := by omega
            have h2 : min (i + B.len) j0 = i + B.len := by omega
            rw [h1, h2] at hcond; omega
          simp only [startsIn]
          simp only [hB0, add_zero] at ih ⊢
          omega

/-- The block list of the top sub-cylinders. -/
noncomputable def bsTop (b j0 m : ℕ) (bs : List Blk) : List Blk :=
  clip b 0 j0 0 bs ++ List.replicate (m - j0) Blk.pres

/-- **Facts on `bsTop`.** -/
theorem bsTop_facts (C : TwCyl) {b m j0 : ℕ} (bs : List Blk) (hbs : C.TCompat b 0 bs)
    (hlen : totLen bs = m) (hj : j0 ≤ m) (c : ℕ) :
    (topCyl C b m j0 c).TCompat b 0 (bsTop b j0 m bs) ∧ totLen (bsTop b j0 m bs) = m ∧
      npres (bsTop b j0 m bs) ≤ npres bs + (m - j0) ∧ nsegs (bsTop b j0 m bs) ≤ nsegs bs ∧
      ∀ a c' : ℕ, c' ≤ j0 → startsIn a c' 0 (bsTop b j0 m bs) ≤ startsIn a c' 0 bs := by
  obtain ⟨hc1, hc2⟩ := clip_tcompat C (b := b) (a := 0) (c := j0) (Nat.zero_le _) bs 0 hbs
    (by omega)
  simp only [max_self, Nat.sub_zero] at hc1 hc2
  unfold bsTop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply tcompat_append
    · exact tcompat_top_of_low C _ 0 hc1 (by omega)
    · exact tcompat_top_replicate C _ _ (by omega) (by omega)
  · rw [totLen_append, totLen_replicate]; omega
  · rw [npres_append, npres_replicate]; have := npres_clip_le b 0 j0 bs 0; omega
  · rw [nsegs_append, nsegs_replicate]; have := nsegs_clip_le b 0 j0 bs 0; omega
  · intro a c' hc'
    rw [startsIn_append, startsIn_replicate a c' _ _ (by omega)]
    have := startsIn_clip_le b a c' j0 bs 0; omega

end DigitSums.H1.P1B1.TermFullTypeICyl

#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.bsTop_facts
