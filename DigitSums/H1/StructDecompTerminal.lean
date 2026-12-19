import Mathlib
import DigitSums.H1.StructDecompDigits

/-!
# Paper 1 v4.3, `prop:struct-decomp` (ii): terminal pieces → twisted end-block cylinders

The last paragraph of the proof of `prop:struct-decomp` (v4.3 l. 1484):

> "On each fine cell, the light part has mass `n^{O(k)}` in exceptional one-letter phases times
> run phases `e(u(⌊m/B^i⌋ - B^{j-i}⌊m/B^j⌋)/r')`. Factoring `r' = r'_b r_0`
> (`r'_b ∣ b^∞`, `(r_0,b)=1`) and fixing the lowest `g` digits of each run (`r'_b ∣ B^g`), the
> exceptional digits, and the remaining base-`b` digits in the width-`⌈κ_*(b)n⌉` end blocks
> (splitting runs crossing end boundaries) partitions the fine cell without mass loss into
> base-`b` twisted end-block cylinders with `≤ h(g+2)(K_0+1) ≤ n^{0.4}` interior prescribed
> digits and `≤ K_0+1 ≤ n^{0.4}` runs."

This file proves that step for ONE light term (`LightTerm`) and for an arbitrary end-collar
width `c` (so for every width `κ'`, not only `κ_*(b)`): `term_decomp`, `term_mass`,
`cyl_isEndBlock`.  Unconditional; no `sorry`.

Conventions.  `B = b^h` is the grouped radix; a light term is
`c · ∏_{ℓ∈E} φ_ℓ(letter_ℓ(m)) · ∏_{t<T} e(u_t(⌊m/B^{i_t}⌋ - B^{j_t-i_t}⌊m/B^{j_t}⌋)/r')`
with exceptional letters `E`, one-letter phases `|φ_ℓ| ≤ 1`, pairwise disjoint letter runs
`[i_t, j_t)` avoiding `E`.  A fine cell fixes base-`b` digits on the two end collars
`[0,c) ∪ [n-c, n)`.  The "lowest `g` digits" of a run are its lowest `g` base-`B` letters
(all of it if it is shorter); `r'_b ∣ B^g`.
-/

namespace DigitSums.H1.StructDecomp

open scoped BigOperators
open Finset DigitSums.H1.EndBlock

/-- The run phase `e(u(⌊m/B^i⌋ - B^{j-i}⌊m/B^j⌋)/r')` (letters `[i,j)` in radix `B`). -/
noncomputable def runPhase (B : ℕ) (u : ℤ) (r' i j m : ℕ) : ℂ :=
  ee ((u : ℝ) * (((m / B ^ i : ℕ) : ℝ) - (B : ℝ) ^ (j - i) * ((m / B ^ j : ℕ) : ℝ)) / (r' : ℝ))

/-- One term of the light part on a cell: a coefficient times exceptional one-letter phases
times run phases. -/
structure LightTerm where
  c : ℂ
  E : Finset ℕ
  φ : ℕ → ℕ → ℂ
  T : ℕ
  i : Fin T → ℕ
  j : Fin T → ℕ
  u : Fin T → ℤ

/-- The two end collars `[0,c) ∪ [n-c,n)` of base-`b` positions. -/
def collar (n c : ℕ) : Finset ℕ := range c ∪ Ico (n - c) n

/-- Values on a finite set of positions, extended by `0`. -/
def dvOf {b : ℕ} (Z : Finset ℕ) (v : Z → Fin b) (s : ℕ) : ℕ :=
  if hs : s ∈ Z then (v ⟨s, hs⟩ : ℕ) else 0

/-- The digits of `m` on `Z`. -/
def digV (b : ℕ) (hb : 0 < b) (Z : Finset ℕ) (m : ℕ) : Z → Fin b :=
  fun s => ⟨dig b s.1 m, Nat.mod_lt _ hb⟩

lemma dvOf_digV {b : ℕ} (hb : 0 < b) (Z : Finset ℕ) (m s : ℕ) (hs : s ∈ Z) :
    dvOf Z (digV b hb Z m) s = dig b s m := by
  simp [dvOf, hs, digV]

lemma inZ_dvOf_iff {b : ℕ} (hb : 0 < b) (Z : Finset ℕ) (v : Z → Fin b) (m : ℕ) :
    inZ b Z (dvOf Z v) m ↔ v = digV b hb Z m := by
  constructor
  · intro h; funext s; apply Fin.ext
    have := h s.1 s.2
    simp only [dvOf, s.2, dite_eq_left] at this
    simp [digV, this]
  · rintro rfl s hs; rw [dvOf_digV hb Z m s hs]

namespace LightTerm

variable (L : LightTerm)

/-- Value of the light term at `m` (radix `B = b^h`, denominator `r'`). -/
noncomputable def eval (b h r' m : ℕ) : ℂ :=
  L.c * (∏ ℓ ∈ L.E, L.φ ℓ ((m / (b ^ h) ^ ℓ) % b ^ h)) *
    ∏ t : Fin L.T, runPhase (b ^ h) (L.u t) r' (L.i t) (L.j t) m

/-- Shape conditions of the descent's light terms: runs are letter intervals, pairwise
disjoint, avoiding the exceptional letters; one-letter phases are `1`-bounded. -/
structure Valid : Prop where
  ij : ∀ t, L.i t ≤ L.j t
  disj : ∀ t t', t ≠ t' → L.j t ≤ L.i t' ∨ L.j t' ≤ L.i t
  exc : ∀ ℓ ∈ L.E, ∀ t, ¬ (L.i t ≤ ℓ ∧ ℓ < L.j t)
  φle : ∀ ℓ x, ‖L.φ ℓ x‖ ≤ 1

/-- Base-`b` positions of the lowest `g` letters of run `t` (the whole run if shorter). -/
def lowBlock (h g : ℕ) (t : Fin L.T) : Finset ℕ :=
  Ico (h * L.i t) (h * min (L.i t + g) (L.j t))

/-- Newly fixed positions: exceptional letters and the low letters of every run, inside `[0,n)`. -/
def newFixed (h g n : ℕ) : Finset ℕ :=
  ((L.E.biUnion fun ℓ => Ico (h * ℓ) (h * (ℓ + 1))) ∪
    (univ.biUnion fun t => L.lowBlock h g t)) ∩ range n

/-- Prescribed positions of the cylinders: both collars plus the newly fixed positions. -/
def Zset (h g n c : ℕ) : Finset ℕ := collar n c ∪ L.newFixed h g n

/-- Start of the free part of run `t` (base-`b` position). -/
def st (h g c : ℕ) (t : Fin L.T) : ℕ := max (h * (L.i t + g)) c

/-- Length of the free part of run `t`: `[st, min(h j_t, n - c))`. -/
def len (h g n c : ℕ) (t : Fin L.T) : ℕ := min (h * L.j t) (n - c) - L.st h g c t

/-- The new twist `u'_t = u_t (b^{hg}/r'_b) b^{st_t - h(i_t+g)}`. -/
def u' (b h g c rb : ℕ) (t : Fin L.T) : ℤ :=
  L.u t * ((b ^ (h * g) / rb : ℕ) : ℤ) * (b : ℤ) ^ (L.st h g c t - h * (L.i t + g))

/-- The cylinder attached to a value vector `v` on `Zset`. -/
def cyl (b h g n c rb r0 : ℕ) (v : L.Zset h g n c → Fin b) : TwCyl where
  Z := L.Zset h g n c
  dv := dvOf (L.Zset h g n c) v
  T := L.T
  st := L.st h g c
  len := L.len h g n c
  u := L.u' b h g c rb
  r0 := r0

/-- Frozen part of run `t`: the block value restricted to positions outside the free run. -/
def fixedPart (b h g n c : ℕ) (v : L.Zset h g n c → Fin b) (t : Fin L.T) : ℕ :=
  ∑ s ∈ (Ico (h * L.i t) (h * L.j t)).filter
      (fun s => ¬ (L.st h g c t ≤ s ∧ s < L.st h g c t + L.len h g n c t)),
    dvOf (L.Zset h g n c) v s * b ^ (s - h * L.i t)

/-- The coefficient of the cylinder attached to `v`. -/
noncomputable def coef (b h g n c r' : ℕ) (v : L.Zset h g n c → Fin b) : ℂ :=
  L.c * (∏ ℓ ∈ L.E, L.φ ℓ (∑ s ∈ Ico (h * ℓ) (h * (ℓ + 1)),
      dvOf (L.Zset h g n c) v s * b ^ (s - h * ℓ))) *
    ∏ t : Fin L.T, ee ((L.u t : ℝ) * (L.fixedPart b h g n c v t : ℝ) / (r' : ℝ))

/-! ### Set-theoretic facts -/

lemma collar_sub_range {n c : ℕ} (hc : c ≤ n) : collar n c ⊆ range n := by
  intro s hs
  simp only [collar, mem_union, mem_range, mem_Ico] at hs ⊢; omega

lemma Zset_sub_range {h g n c : ℕ} (hc : c ≤ n) : L.Zset h g n c ⊆ range n := by
  intro s hs
  rcases mem_union.1 hs with hs | hs
  · exact collar_sub_range hc hs
  · exact (mem_inter.1 hs).2

lemma collar_sub_Zset (h g n c : ℕ) : collar n c ⊆ L.Zset h g n c := subset_union_left

lemma mem_Zset_of_exc {h g n c ℓ s : ℕ} (hℓ : ℓ ∈ L.E) (hs : s ∈ Ico (h * ℓ) (h * (ℓ + 1)))
    (hsn : s < n) : s ∈ L.Zset h g n c := by
  refine mem_union_right _ (mem_inter.2 ⟨mem_union_left _ (mem_biUnion.2 ⟨ℓ, hℓ, hs⟩), ?_⟩)
  exact mem_range.2 hsn

lemma st_ge (h g c : ℕ) (t : Fin L.T) : h * (L.i t + g) ≤ L.st h g c t := le_max_left _ _

lemma st_ge_c (h g c : ℕ) (t : Fin L.T) : c ≤ L.st h g c t := le_max_right _ _

/-- Positions of a run block outside its free run are prescribed (or lie beyond `n`). -/
lemma mem_Zset_of_run {h g n c : ℕ} (t : Fin L.T) {s : ℕ}
    (hs : s ∈ Ico (h * L.i t) (h * L.j t))
    (hnr : ¬ (L.st h g c t ≤ s ∧ s < L.st h g c t + L.len h g n c t)) (hsn : s < n) :
    s ∈ L.Zset h g n c := by
  rw [mem_Ico] at hs
  by_cases h1 : s < h * (L.i t + g)
  · refine mem_union_right _ (mem_inter.2 ⟨mem_union_right _ (mem_biUnion.2 ⟨t, mem_univ _, ?_⟩),
      mem_range.2 hsn⟩)
    rw [lowBlock, mem_Ico]
    refine ⟨hs.1, ?_⟩
    rcases le_total (L.i t + g) (L.j t) with hm | hm
    · rw [min_eq_left hm]; exact h1
    · rw [min_eq_right hm]; exact hs.2
  · by_cases h2 : s < c
    · exact mem_union_left _ (mem_union_left _ (mem_range.2 h2))
    · by_cases h3 : n - c ≤ s
      · exact mem_union_left _ (mem_union_right _ (mem_Ico.2 ⟨h3, hsn⟩))
      · exfalso; apply hnr
        have hst : L.st h g c t ≤ s := max_le (by omega) (by omega)
        refine ⟨hst, ?_⟩
        have hmin : s < min (h * L.j t) (n - c) := lt_min hs.2 (by omega)
        unfold len; omega

/-- Facts about a position of a free run. -/
lemma run_pos {h g n c : ℕ} (t : Fin L.T) {k : ℕ} (hk : k < L.len h g n c t) :
    h * (L.i t + g) ≤ L.st h g c t + k ∧ c ≤ L.st h g c t + k ∧
      L.st h g c t + k < h * L.j t ∧ L.st h g c t + k < n - c := by
  have h1 := L.st_ge h g c t
  have h2 := L.st_ge_c h g c t
  have h3 : L.st h g c t + k < min (h * L.j t) (n - c) := by unfold len at hk; omega
  exact ⟨by omega, by omega, lt_of_lt_of_le h3 (min_le_left _ _),
    lt_of_lt_of_le h3 (min_le_right _ _)⟩

lemma lt_mul_left_cancel {h a b : ℕ} (hab : h * a < h * b) : a < b :=
  Nat.lt_of_mul_lt_mul_left hab

/-- Free run positions are not prescribed. -/
lemma run_free (hL : L.Valid) {h g n c : ℕ} (t : Fin L.T) {k : ℕ}
    (hk : k < L.len h g n c t) : L.st h g c t + k ∉ L.Zset h g n c := by
  obtain ⟨p1, p2, p3, p4⟩ := L.run_pos t hk
  set s := L.st h g c t + k with hsdef
  have hit : h * L.i t ≤ s := le_trans (Nat.mul_le_mul_left h (Nat.le_add_right _ _)) p1
  intro hs
  rcases mem_union.1 hs with hs | hs
  · simp only [collar, mem_union, mem_range, mem_Ico] at hs; omega
  · rcases mem_union.1 (mem_inter.1 hs).1 with hs | hs
    · obtain ⟨ℓ, hℓ, hsℓ⟩ := mem_biUnion.1 hs
      rw [mem_Ico] at hsℓ
      apply hL.exc ℓ hℓ t
      constructor
      · have : h * L.i t < h * (ℓ + 1) := lt_of_le_of_lt hit hsℓ.2
        have := lt_mul_left_cancel this; omega
      · exact lt_mul_left_cancel (lt_of_le_of_lt hsℓ.1 p3)
    · obtain ⟨t', _, hst'⟩ := mem_biUnion.1 hs
      rw [lowBlock, mem_Ico] at hst'
      by_cases htt : t' = t
      · subst htt
        have : h * min (L.i t' + g) (L.j t') ≤ h * (L.i t' + g) :=
          Nat.mul_le_mul_left h (min_le_left _ _)
        omega
      · have hj' : s < h * L.j t' :=
          lt_of_lt_of_le hst'.2 (Nat.mul_le_mul_left h (min_le_right _ _))
        rcases hL.disj t t' (Ne.symm htt) with hd | hd
        · have := Nat.mul_le_mul_left h hd; omega
        · have := Nat.mul_le_mul_left h hd; omega

/-- The free runs are pairwise disjoint. -/
lemma cyl_disj (hL : L.Valid) {b h g n c rb r0 : ℕ} (v : L.Zset h g n c → Fin b) :
    (L.cyl b h g n c rb r0 v).Disj := by
  intro t t' htt s ⟨h1, h2⟩
  change L.st h g c t ≤ s ∧ s < L.st h g c t + L.len h g n c t at h1
  change L.st h g c t' ≤ s ∧ s < L.st h g c t' + L.len h g n c t' at h2
  change Fin L.T at t t'
  obtain ⟨_, _, a3, _⟩ := L.run_pos (h := h) (g := g) (n := n) (c := c) t
    (k := s - L.st h g c t) (by omega)
  obtain ⟨_, _, b3, _⟩ := L.run_pos (h := h) (g := g) (n := n) (c := c) t'
    (k := s - L.st h g c t') (by omega)
  have a1 := L.st_ge h g c t
  have b1 := L.st_ge h g c t'
  have ha : h * L.i t ≤ s := by
    have := Nat.mul_le_mul_left h (Nat.le_add_right (L.i t) g); omega
  have hb' : h * L.i t' ≤ s := by
    have := Nat.mul_le_mul_left h (Nat.le_add_right (L.i t') g); omega
  rcases hL.disj t t' htt with hd | hd
  · have := Nat.mul_le_mul_left h hd; omega
  · have := Nat.mul_le_mul_left h hd; omega

/-- Interior prescribed count: `#(Z \ collars) ≤ h|E| + h g T`. -/
lemma card_interior_le (h g n c : ℕ) :
    (L.Zset h g n c \ collar n c).card ≤ h * L.E.card + h * g * L.T := by
  have hsub : L.Zset h g n c \ collar n c ⊆ L.newFixed h g n := by
    intro s hs
    rcases mem_union.1 (mem_sdiff.1 hs).1 with h1 | h1
    · exact absurd h1 (mem_sdiff.1 hs).2
    · exact h1
  refine le_trans (card_le_card hsub) ?_
  refine le_trans (card_le_card inter_subset_left) (le_trans (card_union_le _ _) ?_)
  gcongr
  · refine le_trans card_biUnion_le ?_
    have : ∀ ℓ ∈ L.E, (Ico (h * ℓ) (h * (ℓ + 1))).card = h := by
      intro ℓ _; rw [Nat.card_Ico]; rw [Nat.mul_succ]; omega
    rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]
  · refine le_trans card_biUnion_le ?_
    have : ∀ t ∈ (univ : Finset (Fin L.T)), (L.lowBlock h g t).card ≤ h * g := by
      intro t _
      rw [lowBlock, Nat.card_Ico]
      have : h * min (L.i t + g) (L.j t) ≤ h * (L.i t + g) :=
        Nat.mul_le_mul_left h (min_le_left _ _)
      rw [Nat.mul_add] at this; omega
    refine le_trans (sum_le_sum this) ?_
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-! ### The pointwise identity on a cylinder -/

/-- Digits of `m < b^n` on a cylinder agree with the prescribed values at prescribed positions
and beyond `n`. -/
lemma dig_eq_dvOf {b h g n c : ℕ} (hb : 1 ≤ b) (hc : c ≤ n) (v : L.Zset h g n c → Fin b)
    {m : ℕ} (hm : m < b ^ n) (hZ : inZ b (L.Zset h g n c) (dvOf (L.Zset h g n c) v) m)
    {s : ℕ} (hs : s ∈ L.Zset h g n c ∨ n ≤ s) : dig b s m = dvOf (L.Zset h g n c) v s := by
  rcases hs with hs | hs
  · exact hZ s hs
  · have hnot : s ∉ L.Zset h g n c := fun h' => by
      have := mem_range.1 (L.Zset_sub_range hc h'); omega
    rw [dig_eq_zero_of_ge hb hm hs, dvOf, dif_neg hnot]

/-- **Key identity.** On the cylinder attached to `v`, the light term equals its coefficient
times the twisted run phases `∏_t e(u'_t x_{R_t}/r_0)`. -/
theorem eval_eq_on_cyl (hL : L.Valid) {b h g n c rb r0 : ℕ} (hb : 1 ≤ b) (hc : c ≤ n)
    (hrb : rb ∣ b ^ (h * g)) (hrb0 : 0 < rb) (hr0 : 0 < r0)
    (v : L.Zset h g n c → Fin b) {m : ℕ} (hm : m < b ^ n)
    (hZ : inZ b (L.Zset h g n c) (dvOf (L.Zset h g n c) v) m) :
    L.eval b h (rb * r0) m = L.coef b h g n c (rb * r0) v *
      ∏ t : Fin L.T, ee (((L.cyl b h g n c rb r0 v).u t : ℝ) *
        ((L.cyl b h g n c rb r0 v).xR b t m : ℝ) / ((L.cyl b h g n c rb r0 v).r0 : ℝ)) := by
  have hdig : ∀ s, (s ∈ L.Zset h g n c ∨ n ≤ s) → dig b s m = dvOf (L.Zset h g n c) v s :=
    fun s hs => L.dig_eq_dvOf hb hc v hm hZ hs
  -- exceptional letters
  have hE : ∀ ℓ ∈ L.E, L.φ ℓ ((m / (b ^ h) ^ ℓ) % b ^ h) =
      L.φ ℓ (∑ s ∈ Ico (h * ℓ) (h * (ℓ + 1)), dvOf (L.Zset h g n c) v s * b ^ (s - h * ℓ)) := by
    intro ℓ hℓ
    rw [letter_eq_bval]
    congr 1
    apply bval_congr
    intro s hs
    apply hdig
    by_cases hsn : s < n
    · exact Or.inl (L.mem_Zset_of_exc hℓ hs hsn)
    · exact Or.inr (by omega)
  -- runs
  have hR : ∀ t : Fin L.T, runPhase (b ^ h) (L.u t) (rb * r0) (L.i t) (L.j t) m =
      ee ((L.u t : ℝ) * (L.fixedPart b h g n c v t : ℝ) / ((rb * r0 : ℕ) : ℝ)) *
        ee (((L.cyl b h g n c rb r0 v).u t : ℝ) *
          ((L.cyl b h g n c rb r0 v).xR b t m : ℝ) / ((L.cyl b h g n c rb r0 v).r0 : ℝ)) := by
    intro t
    rw [runPhase, run_expr_eq_bval b h _ _ m (hL.ij t), ← ee_add]
    congr 1
    have hst : h * L.i t ≤ L.st h g c t :=
      le_trans (Nat.mul_le_mul_left h (Nat.le_add_right _ _)) (L.st_ge h g c t)
    have hend : L.len h g n c t = 0 ∨ L.st h g c t + L.len h g n c t ≤ h * L.j t := by
      unfold len
      rcases le_or_gt (min (h * L.j t) (n - c)) (L.st h g c t) with h1 | h1
      · left; omega
      · right; have := min_le_left (h * L.j t) (n - c); omega
    rw [bval_split b _ _ (L.st h g c t) (L.len h g n c t) m hst hend]
    have hfix : (∑ s ∈ (Ico (h * L.i t) (h * L.j t)).filter
        (fun s => ¬ (L.st h g c t ≤ s ∧ s < L.st h g c t + L.len h g n c t)),
          dig b s m * b ^ (s - h * L.i t)) = L.fixedPart b h g n c v t := by
      unfold fixedPart
      refine sum_congr rfl fun s hs => ?_
      rw [mem_filter] at hs
      rw [hdig s ?_]
      by_cases hsn : s < n
      · exact Or.inl (L.mem_Zset_of_run t hs.1 hs.2 hsn)
      · exact Or.inr (by omega)
    rw [hfix]
    simp only [cyl, TwCyl.xR, u']
    -- real arithmetic
    obtain ⟨q, hq⟩ := hrb
    have hqeq : b ^ (h * g) / rb = q := by
      rw [hq, Nat.mul_div_cancel_left _ hrb0]
    rw [hqeq]
    have hpow : b ^ (L.st h g c t - h * L.i t) =
        b ^ (h * g) * b ^ (L.st h g c t - h * (L.i t + g)) := by
      rw [← pow_add]; congr 1
      have := L.st_ge h g c t; rw [Nat.mul_add] at this ⊢; omega
    rw [hpow, hq]
    have hrb' : (rb : ℝ) ≠ 0 := by exact_mod_cast hrb0.ne'
    have hr0' : (r0 : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
    push_cast
    field_simp
    try ring
  unfold eval coef
  rw [prod_congr rfl hE, prod_congr rfl fun t _ => hR t, prod_mul_distrib]
  push_cast
  ring

/-! ### The partition of the fine cell -/

/-- Value vectors compatible with the fine cell's collar values `w`. -/
def good (b h g n c : ℕ) (w : ℕ → ℕ) : Finset (L.Zset h g n c → Fin b) :=
  univ.filter fun v => ∀ s ∈ collar n c, dvOf (L.Zset h g n c) v s = w s

lemma digV_mem_good_iff {b h g n c : ℕ} (hb : 0 < b) (w : ℕ → ℕ) (m : ℕ) :
    digV b hb (L.Zset h g n c) m ∈ L.good b h g n c w ↔ inZ b (collar n c) w m := by
  simp only [good, mem_filter, mem_univ, true_and, inZ]
  refine forall₂_congr fun s hs => ?_
  rw [dvOf_digV hb _ m s (L.collar_sub_Zset h g n c hs)]

/-- **Partition identity.** On `[0, b^n)`, the light term times the indicator of the fine cell
is the linear combination `∑_{v∈good} coef_v · f_v` of the twisted cylinders `f_v`. -/
theorem term_decomp (hL : L.Valid) {b h g n c rb r0 : ℕ} (hb : 1 ≤ b) (hc : c ≤ n)
    (hrb : rb ∣ b ^ (h * g)) (hrb0 : 0 < rb) (hr0 : 0 < r0) (w : ℕ → ℕ)
    {m : ℕ} (hm : m < b ^ n) :
    (if inZ b (collar n c) w m then L.eval b h (rb * r0) m else 0) =
      ∑ v ∈ L.good b h g n c w,
        L.coef b h g n c (rb * r0) v * (L.cyl b h g n c rb r0 v).g b m := by
  have hb0 : 0 < b := hb
  have hg : ∀ v, (L.cyl b h g n c rb r0 v).g b m =
      if v = digV b hb0 (L.Zset h g n c) m then
        ∏ t : Fin L.T, ee (((L.cyl b h g n c rb r0 v).u t : ℝ) *
          ((L.cyl b h g n c rb r0 v).xR b t m : ℝ) / ((L.cyl b h g n c rb r0 v).r0 : ℝ))
      else 0 := by
    intro v
    simp only [TwCyl.g]
    have : inZ b (L.cyl b h g n c rb r0 v).Z (L.cyl b h g n c rb r0 v).dv m ↔
        v = digV b hb0 (L.Zset h g n c) m := inZ_dvOf_iff hb0 _ v m
    by_cases hv : v = digV b hb0 (L.Zset h g n c) m
    · rw [if_pos (this.2 hv), if_pos hv, one_mul]; rfl
    · rw [if_neg (fun h' => hv (this.1 h')), if_neg hv, zero_mul]
  simp_rw [hg, mul_ite, mul_zero]
  rw [sum_ite_eq']
  by_cases hin : inZ b (collar n c) w m
  · rw [if_pos hin, if_pos ((L.digV_mem_good_iff hb0 w m).2 hin)]
    apply L.eval_eq_on_cyl hL hb hc hrb hrb0 hr0 _ hm
    exact (inZ_dvOf_iff hb0 _ _ m).2 rfl
  · rw [if_neg hin, if_neg (fun h' => hin ((L.digV_mem_good_iff hb0 w m).1 h'))]

/-- The cylinders of `good` partition the fine cell: `∑_v M_{f_v} = M_z`. -/
theorem sum_cardZ_good {b h g n c : ℕ} (hb : 0 < b) (w : ℕ → ℕ) :
    ∑ v ∈ L.good b h g n c w, cardZ b n (L.Zset h g n c) (dvOf (L.Zset h g n c) v) =
      cardZ b n (collar n c) w := by
  simp only [cardZ, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have : ∀ v ∈ L.good b h g n c w,
      (if inZ b (L.Zset h g n c) (dvOf (L.Zset h g n c) v) x then 1 else 0) =
        (if v = digV b hb (L.Zset h g n c) x then 1 else 0) := by
    intro v _
    simp only [inZ_dvOf_iff hb]
  rw [sum_congr rfl this, sum_ite_eq']
  simp only [L.digV_mem_good_iff hb w x]

lemma norm_coef_le (hL : L.Valid) (b h g n c r' : ℕ) (v : L.Zset h g n c → Fin b) :
    ‖L.coef b h g n c r' v‖ ≤ ‖L.c‖ := by
  unfold coef
  rw [norm_mul, norm_mul]
  have h1 : ‖∏ ℓ ∈ L.E, L.φ ℓ (∑ s ∈ Ico (h * ℓ) (h * (ℓ + 1)),
      dvOf (L.Zset h g n c) v s * b ^ (s - h * ℓ))‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun ℓ _ => hL.φle _ _
  have h2 : ‖∏ t : Fin L.T, ee ((L.u t : ℝ) * (L.fixedPart b h g n c v t : ℝ) / (r' : ℝ))‖ = 1 := by
    rw [norm_prod]; exact prod_eq_one fun t _ => norm_ee _
  rw [h2, mul_one]
  calc ‖L.c‖ * _ ≤ ‖L.c‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ‖L.c‖ := mul_one _

/-- **No mass loss.** `∑_v |coef_v| M_{f_v} ≤ |c| M_z`. -/
theorem term_mass (hL : L.Valid) {b h g n c : ℕ} (hb : 0 < b) (r' : ℕ) (w : ℕ → ℕ) :
    ∑ v ∈ L.good b h g n c w,
        ‖L.coef b h g n c r' v‖ * (cardZ b n (L.Zset h g n c) (dvOf (L.Zset h g n c) v) : ℝ) ≤
      ‖L.c‖ * (cardZ b n (collar n c) w : ℝ) := by
  calc _ ≤ ∑ v ∈ L.good b h g n c w,
        ‖L.c‖ * (cardZ b n (L.Zset h g n c) (dvOf (L.Zset h g n c) v) : ℝ) :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (L.norm_coef_le hL _ _ _ _ _ _ v)
          (Nat.cast_nonneg _)
    _ = ‖L.c‖ * (cardZ b n (collar n c) w : ℝ) := by
        rw [← mul_sum, ← L.sum_cardZ_good hb w]; push_cast; rfl

end LightTerm

/-! ### Base-`b` twisted end-block cylinders -/

/-- `C` is a base-`b` twisted end-block cylinder on `n` digits whose prescribed set contains
both width-`c` end collars `[0,c) ∪ [n-c,n)`, with at most `K1` further (interior) prescribed
digits, at most `Truns` disjoint free runs inside `[c, n-c)`, and denominator `r_0` prime to `b`
dividing `r'` (so `rad(b r_0) ∣ rad(b r')`).  Its units digit is `C.dv 0`. -/
structure IsEndBlockCyl (b n c K1 Truns r' : ℕ) (C : TwCyl) : Prop where
  Zsub : C.Z ⊆ range n
  collar_sub : collar n c ⊆ C.Z
  interior : (C.Z \ collar n c).card ≤ K1
  runs : C.T ≤ Truns
  disj : C.Disj
  free : ∀ t, ∀ k < C.len t, C.st t + k ∉ C.Z
  inside : ∀ t, ∀ k < C.len t, c ≤ C.st t + k ∧ C.st t + k < n - c
  cop : Nat.Coprime C.r0 b
  dvd : C.r0 ∣ r'
  pos : 0 < C.r0

lemma IsEndBlockCyl.rad_sub {b n c K1 Truns r' : ℕ} {C : TwCyl}
    (hC : IsEndBlockCyl b n c K1 Truns r' C) (hb : 0 < b) (hr' : r' ≠ 0) :
    (b * C.r0).primeFactors ⊆ (b * r').primeFactors :=
  Nat.primeFactors_mono (Nat.mul_dvd_mul_left b hC.dvd) (Nat.mul_ne_zero hb.ne' hr')

namespace LightTerm

variable (L : LightTerm)

theorem cyl_isEndBlock (hL : L.Valid) {b h g n c rb r0 K1 Truns : ℕ} (hc : c ≤ n)
    (hK1 : h * L.E.card + h * g * L.T ≤ K1) (hT : L.T ≤ Truns)
    (hcop : Nat.Coprime r0 b) (hr0 : 0 < r0) (v : L.Zset h g n c → Fin b) :
    IsEndBlockCyl b n c K1 Truns (rb * r0) (L.cyl b h g n c rb r0 v) where
  Zsub := L.Zset_sub_range hc
  collar_sub := L.collar_sub_Zset h g n c
  interior := le_trans (L.card_interior_le h g n c) hK1
  runs := hT
  disj := L.cyl_disj hL v
  free := fun t k hk => L.run_free hL t hk
  inside := fun t k hk => by
    obtain ⟨_, p2, _, p4⟩ := L.run_pos (n := n) t hk; exact ⟨p2, p4⟩
  cop := hcop
  dvd := dvd_mul_left r0 rb
  pos := hr0

/-- The units digit of every cylinder in `good` is the fine cell's units digit. -/
lemma cyl_units_digit {b h g n c rb r0 : ℕ} (hc0 : 0 < c) (w : ℕ → ℕ)
    {v : L.Zset h g n c → Fin b} (hv : v ∈ L.good b h g n c w) :
    (L.cyl b h g n c rb r0 v).dv 0 = w 0 := by
  simp only [good, mem_filter, mem_univ, true_and] at hv
  exact hv 0 (mem_union_left _ (mem_range.2 hc0))

end LightTerm

end DigitSums.H1.StructDecomp
