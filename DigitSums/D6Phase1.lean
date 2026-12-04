import DigitSums.PaperIVDigits
import DigitSums.DoublingP

/-!
# D6 (old Paper IV), Phase 1: dyadic pieces, the box `B°`, the swap involution of `lem:P`,
# `lem:gen`, and the arithmetic of `lem:V`

Paper: `papers/D6-progressions/long_progressions.tex`.

* Section `sec:pieces` (P14, P15, P16):
  - `dpieces a b`: the decomposition of `[a, b)` into aligned dyadic intervals `dyad (λ, n)`;
    `dpieces_count` (every point of `[a, b)` in exactly one piece, no point outside in any),
    `dpieces_level_le_two` (at most two pieces of each length) — P14.
  - `shortPart_card`: the pieces of a box with `min_e λ_e < λ*` have total measure
    `≤ t 2^{λ*+1} |B| / M_min` (the paper's bound has `2^{λ*+2}`) — P15.
  - `bpiece_low_digits_bij`, `bpiece_form`, `bpiece_beta_digits`, `bpiece_window`: on a piece the
    low parts are uniform and independent, `φ_j(x) = W c_j · x' + β'_j`, and `β'_j` has the digits
    of `β_j` below `λ_min` (so on the window of (H)) — P16.
* Section `sec:S` (P24): `exists_L1`, `boxCirc`, `mem_boxCirc` (union of the full aligned cubes),
  `boxCirc_subset`, `card_box_sdiff_boxCirc` (`|B \ B°| ≤ 2 t 2^{L₁} |B| / M_min`),
  `boxCirc_decomp`, `boxCirc_side`.
* Lemma `lem:P`, the involution: `swap_slot`, `swap_digit_sum` (exchanging the contents of the
  blocks `X`, `Y` of a good slot preserves every carry from the end of the slot on and every
  `s(φ_j(x))`), `swapXY`, `swapXY_spec` (it is that exchange, and an involution),
  `swapXY_sub_good` (it moves `x` by `± e_{e₀}(2^s - 2^{s+d})`). The averaging over the group,
  the count of good slots (Chernoff) and the bound on `|Ê(θ)|` are not formalized.
* Lemma `lem:gen`: `lemma_gen`, `lemma_gen_bounded` (with `exists_plane`, `cycle_flip`).
* Lemma `lem:V`: only the arithmetic of the first paragraph: `cramer_image`, `abs_minor_le`,
  `two_adic_WDelta`. The independence/uniformity of the digits and the covariance bounds are not
  formalized.
-/

namespace DigitSums
namespace D6Phase1
open Finset

/-! ### P14: an interval as a disjoint union of aligned dyadic intervals -/

/-- The aligned dyadic interval `{2^λ n, …, 2^λ (n+1) - 1}` of the pair `p = (λ, n)`. -/
def dyad (p : ℕ × ℕ) : Finset ℕ := Ico (2 ^ p.1 * p.2) (2 ^ p.1 * (p.2 + 1))

/-- The canonical decomposition of `[a, b)` into aligned dyadic intervals, as a list of pairs
`(λ, n)`: peel off `{a}` if `a` is odd and `{b - 1}` if `b` is odd, then halve. -/
def dpieces (a b : ℕ) : List (ℕ × ℕ) :=
  if h : a < b then
    (if a % 2 = 1 then [(0, a)] else []) ++ (if b % 2 = 1 then [(0, b - 1)] else []) ++
      (dpieces ((a + a % 2) / 2) ((b - b % 2) / 2)).map (fun p => (p.1 + 1, p.2))
  else []
termination_by b
decreasing_by omega

theorem mem_dyad_succ (p : ℕ × ℕ) (x : ℕ) :
    x ∈ dyad (p.1 + 1, p.2) ↔ x / 2 ∈ dyad p := by
  simp only [dyad, mem_Ico, pow_succ]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith [Nat.div_add_mod x 2]
    · rw [Nat.div_lt_iff_lt_mul (by norm_num)]; nlinarith
  · rintro ⟨h1, h2⟩
    rw [Nat.le_div_iff_mul_le (by norm_num)] at h1
    rw [Nat.div_lt_iff_lt_mul (by norm_num)] at h2
    constructor <;> nlinarith

theorem mem_dyad_zero (n x : ℕ) : x ∈ dyad (0, n) ↔ x = n := by
  simp only [dyad, mem_Ico, pow_zero, one_mul]; omega

/-- **P14 (Section `sec:pieces`)**: every point of `[a, b)` lies in exactly one of the aligned
dyadic intervals of `dpieces a b`, and no point outside `[a, b)` lies in any of them. -/
theorem dpieces_count (a b x : ℕ) :
    ((dpieces a b).filter (fun p => decide (x ∈ dyad p))).length =
      if a ≤ x ∧ x < b then 1 else 0 := by
  induction b using Nat.strong_induction_on generalizing a x with
  | _ b ih =>
    rw [dpieces]
    by_cases hab : a < b
    · rw [dif_pos hab]
      have hM : (((dpieces ((a + a % 2) / 2) ((b - b % 2) / 2)).map
          (fun p => (p.1 + 1, p.2))).filter (fun p => decide (x ∈ dyad p))).length =
          if (a + a % 2) / 2 ≤ x / 2 ∧ x / 2 < (b - b % 2) / 2 then 1 else 0 := by
        rw [List.filter_map, List.length_map, ← ih _ (by omega)]
        congr 2
        funext p
        simp only [Function.comp, mem_dyad_succ]
      rw [List.filter_append, List.filter_append, List.length_append, List.length_append, hM]
      have hL : ((if a % 2 = 1 then [(0, a)] else []).filter
          (fun p => decide (x ∈ dyad p))).length = if a % 2 = 1 ∧ x = a then 1 else 0 := by
        by_cases ha : a % 2 = 1
        · by_cases hxa : x = a
          · simp [ha, hxa, List.filter, mem_dyad_zero]
          · simp [ha, hxa, List.filter, mem_dyad_zero]
        · simp [ha]
      have hR : ((if b % 2 = 1 then [(0, b - 1)] else []).filter
          (fun p => decide (x ∈ dyad p))).length = if b % 2 = 1 ∧ x = b - 1 then 1 else 0 := by
        by_cases hb : b % 2 = 1
        · by_cases hxb : x = b - 1
          · simp [hb, hxb, List.filter, mem_dyad_zero]
          · simp [hb, hxb, List.filter, mem_dyad_zero]
        · simp [hb]
      rw [hL, hR]
      split_ifs <;> omega
    · rw [dif_neg hab]; simp only [List.filter_nil, List.length_nil]
      split_ifs <;> omega

/-- **P14, second half**: `dpieces a b` contains at most two intervals of each length `2^λ`. -/
theorem dpieces_level_le_two (a b lam : ℕ) :
    ((dpieces a b).filter (fun p => decide (p.1 = lam))).length ≤ 2 := by
  induction b using Nat.strong_induction_on generalizing a lam with
  | _ b ih =>
    rw [dpieces]
    by_cases hab : a < b
    · rw [dif_pos hab, List.filter_append, List.filter_append, List.length_append,
        List.length_append, List.filter_map, List.length_map]
      rcases lam with _ | k
      · have h0 : ((dpieces ((a + a % 2) / 2) ((b - b % 2) / 2)).filter
            ((fun p : ℕ × ℕ => decide (p.1 = 0)) ∘ fun p => (p.1 + 1, p.2))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro p _; simp
        rw [h0]
        split_ifs <;> simp
      · have h1 : ((dpieces ((a + a % 2) / 2) ((b - b % 2) / 2)).filter
            ((fun p : ℕ × ℕ => decide (p.1 = k + 1)) ∘ fun p => (p.1 + 1, p.2))).length ≤ 2 := by
          have := ih ((b - b % 2) / 2) (by omega) ((a + a % 2) / 2) k
          convert this using 3
          funext p; simp
        split_ifs <;> simpa using h1
    · rw [dif_neg hab]; simp

/-- The total length of the pieces of a list of pairs with `λ < λ*`. -/
def shortWeight (lamS : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  (l.map (fun p => if p.1 < lamS then 2 ^ p.1 else 0)).sum

theorem shortWeight_map_succ (k : ℕ) (l : List (ℕ × ℕ)) :
    shortWeight (k + 1) (l.map (fun p => (p.1 + 1, p.2))) = 2 * shortWeight k l := by
  induction l with
  | nil => simp [shortWeight]
  | cons p l ih =>
    simp only [shortWeight, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    congr 1
    by_cases h : p.1 < k
    · rw [if_pos (by omega), if_pos h, pow_succ]; ring
    · rw [if_neg (by omega), if_neg h]

/-- The pieces of `[a, b)` of length less than `2^λ*` have total length at most `2^{λ*+1} - 2`. -/
theorem shortWeight_dpieces (a b lamS : ℕ) : shortWeight lamS (dpieces a b) + 2 ≤ 2 ^ (lamS + 1) := by
  induction b using Nat.strong_induction_on generalizing a lamS with
  | _ b ih =>
    rw [dpieces]
    by_cases hab : a < b
    · rw [dif_pos hab]
      rcases lamS with _ | k
      · have : ∀ l : List (ℕ × ℕ), shortWeight 0 l = 0 := by
          intro l; simp [shortWeight]
        rw [this]; norm_num
      · have hM := shortWeight_map_succ k (dpieces ((a + a % 2) / 2) ((b - b % 2) / 2))
        have hk := ih ((b - b % 2) / 2) (by omega) ((a + a % 2) / 2) k
        simp only [shortWeight, List.map_append, List.sum_append] at hM ⊢
        rw [hM]
        have hp : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
        rw [hp]
        simp only [shortWeight] at hk
        split_ifs <;> simp <;> omega
    · rw [dif_neg hab]; simp [shortWeight]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (lamS + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The points of `S` lying in a piece of the list `l` with `λ < λ*` number at most the total
length of those pieces. -/
theorem card_short_le (S : Finset ℕ) (lamS : ℕ) (l : List (ℕ × ℕ)) :
    (S.filter (fun x => ∃ p ∈ l, p.1 < lamS ∧ x ∈ dyad p)).card ≤ shortWeight lamS l := by
  induction l with
  | nil => simp [shortWeight]
  | cons p l ih =>
    have hsub : S.filter (fun x => ∃ q ∈ p :: l, q.1 < lamS ∧ x ∈ dyad q) ⊆
        S.filter (fun x => ∃ q ∈ l, q.1 < lamS ∧ x ∈ dyad q) ∪
          (if p.1 < lamS then dyad p else ∅) := by
      intro x hx
      simp only [mem_filter, List.mem_cons] at hx
      obtain ⟨hxS, q, hq, hql, hxq⟩ := hx
      rcases hq with rfl | hq
      · apply mem_union_right; rw [if_pos hql]; exact hxq
      · exact mem_union_left _ (mem_filter.2 ⟨hxS, q, hq, hql, hxq⟩)
    have hd : (if p.1 < lamS then dyad p else ∅).card = if p.1 < lamS then 2 ^ p.1 else 0 := by
      split_ifs
      · simp only [dyad, Nat.card_Ico]; rw [mul_add, mul_one, Nat.add_sub_cancel_left]
      · rfl
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ shortWeight lamS l + (if p.1 < lamS then 2 ^ p.1 else 0) := by rw [hd]; omega
      _ = shortWeight lamS (p :: l) := by simp [shortWeight]; ring

/-! ### Boxes; P15: the pieces with a short side -/

variable {t : ℕ}

/-- The box `B = ∏_e {a_e, …, a_e + M_e - 1}` (Section `sec:setting`). -/
def box (a M : Fin t → ℕ) : Finset (Fin t → ℕ) := Fintype.piFinset fun e => Ico (a e) (a e + M e)

theorem card_box (a M : Fin t → ℕ) : (box a M).card = ∏ e, M e := by
  simp [box, Fintype.card_piFinset]

/-- The points of a box whose `e₀`-th coordinate lies in `S`: `|·| · M_{e₀} = |S ∩ I_{e₀}| · |B|`. -/
theorem card_box_filter_coord (a M : Fin t → ℕ) (e₀ : Fin t) (S : Finset ℕ) :
    ((box a M).filter (fun x => x e₀ ∈ S)).card * M e₀ =
      ((Ico (a e₀) (a e₀ + M e₀)).filter (· ∈ S)).card * (box a M).card := by
  classical
  have h : (box a M).filter (fun x => x e₀ ∈ S) = Fintype.piFinset
      (Function.update (fun e => Ico (a e) (a e + M e)) e₀
        ((Ico (a e₀) (a e₀ + M e₀)).filter (· ∈ S))) := by
    ext x
    simp only [box, mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hx, hS⟩ e
      by_cases he : e = e₀
      · subst he; simp [hx e, hS]
      · rw [Function.update_of_ne he]; exact hx e
    · intro hx
      refine ⟨fun e => ?_, ?_⟩
      · by_cases he : e = e₀
        · subst he; have := hx e; simp at this; simp [this.1]
        · have := hx e; rwa [Function.update_of_ne he] at this
      · have := hx e₀; simp at this; exact this.2
  rw [h, Fintype.card_piFinset, card_box, ← mul_prod_erase univ _ (mem_univ e₀),
    ← mul_prod_erase univ (fun e => M e) (mem_univ e₀), Function.update_self]
  have : ∀ e ∈ univ.erase e₀, (Function.update (fun e => Ico (a e) (a e + M e)) e₀
      ((Ico (a e₀) (a e₀ + M e₀)).filter (· ∈ S)) e).card = M e := by
    intro e he
    rw [Function.update_of_ne (ne_of_mem_erase he)]; simp
  rw [prod_congr rfl this]
  ring

/-- The points of a box with some coordinate in a small set: if `|S_e ∩ I_e| ≤ K` for every `e`
and `M_min ≤ M_e`, then `|{x ∈ B : ∃ e, x_e ∈ S_e}| · M_min ≤ t K |B|`. -/
theorem card_box_exists_coord (a M : Fin t → ℕ) (S : Fin t → Finset ℕ) {K Mmin : ℕ}
    (hS : ∀ e, ((Ico (a e) (a e + M e)).filter (· ∈ S e)).card ≤ K) (hM : ∀ e, Mmin ≤ M e) :
    ((box a M).filter (fun x => ∃ e, x e ∈ S e)).card * Mmin ≤ t * K * (box a M).card := by
  classical
  have hsub : (box a M).filter (fun x => ∃ e, x e ∈ S e) ⊆
      univ.biUnion (fun e => (box a M).filter (fun x => x e ∈ S e)) := by
    intro x hx
    simp only [mem_filter] at hx
    obtain ⟨hB, e, he⟩ := hx
    exact mem_biUnion.2 ⟨e, mem_univ _, mem_filter.2 ⟨hB, he⟩⟩
  have hone : ∀ e, ((box a M).filter (fun x => x e ∈ S e)).card * Mmin ≤ K * (box a M).card := by
    intro e
    calc _ ≤ ((box a M).filter (fun x => x e ∈ S e)).card * M e := Nat.mul_le_mul_left _ (hM e)
      _ = _ := card_box_filter_coord a M e (S e)
      _ ≤ _ := Nat.mul_le_mul_right _ (hS e)
  calc _ ≤ (∑ e, ((box a M).filter (fun x => x e ∈ S e)).card) * Mmin :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ e, ((box a M).filter (fun x => x e ∈ S e)).card * Mmin := sum_mul _ _ _
    _ ≤ ∑ _e : Fin t, K * (box a M).card := sum_le_sum fun e _ => hone e
    _ = t * K * (box a M).card := by simp; ring

/-- The box pieces: `x ∈ B` lies in the box piece `∏_e dyad(λ_e, n_e)` whose `e`-th factor is the
piece of `dpieces a_e (a_e + M_e)` containing `x_e` (unique by `dpieces_count`). `x` lies in a
piece with `min_e λ_e < λ*` iff some coordinate lies in a piece of length `< 2^λ*`. -/
def shortPart (a M : Fin t → ℕ) (lamS : ℕ) : Finset (Fin t → ℕ) :=
  (box a M).filter fun x => ∃ e, ∃ p ∈ dpieces (a e) (a e + M e), p.1 < lamS ∧ x e ∈ dyad p

/-- **P15 (Section `sec:pieces`)**: the pieces of `B` with `min_e λ_e < λ*` have total measure at
most `t 2^{λ*+1} |B| / M_min` (the paper states the weaker `t 2^{λ*+2} |B| / M_min`), written
without division. -/
theorem shortPart_card (a M : Fin t → ℕ) (lamS : ℕ) {Mmin : ℕ} (hM : ∀ e, Mmin ≤ M e) :
    (shortPart a M lamS).card * Mmin ≤ t * 2 ^ (lamS + 1) * (box a M).card := by
  classical
  set S : Fin t → Finset ℕ := fun e => (Ico (a e) (a e + M e)).filter
    (fun y => ∃ p ∈ dpieces (a e) (a e + M e), p.1 < lamS ∧ y ∈ dyad p)
  have h := card_box_exists_coord a M S (K := 2 ^ (lamS + 1)) (fun e => ?_) hM
  · convert h using 3
    unfold shortPart
    apply filter_congr
    intro x hx
    simp only [box, Fintype.mem_piFinset] at hx
    simp only [S, mem_filter]
    constructor
    · rintro ⟨e, he⟩; exact ⟨e, hx e, he⟩
    · rintro ⟨e, _, he⟩; exact ⟨e, he⟩
  · have h1 := card_short_le (Ico (a e) (a e + M e)) lamS (dpieces (a e) (a e + M e))
    have h2 := shortWeight_dpieces (a e) (a e + M e) lamS
    have : ((Ico (a e) (a e + M e)).filter (· ∈ S e)) = S e := by
      ext y; simp only [S, mem_filter]; tauto
    rw [this]; exact h1.trans (by omega)

/-! ### P16: the digits on an aligned piece -/

/-- The box piece `P = ∏_e {2^{λ_e} n_e, …, 2^{λ_e}(n_e + 1) - 1}`. -/
def bpiece (lam n : Fin t → ℕ) : Finset (Fin t → ℕ) := Fintype.piFinset fun e => dyad (lam e, n e)

theorem mem_bpiece {lam n : Fin t → ℕ} {x : Fin t → ℕ} :
    x ∈ bpiece lam n ↔ ∀ e, x e / 2 ^ lam e = n e := by
  simp only [bpiece, Fintype.mem_piFinset, dyad, mem_Ico]
  refine forall_congr' fun e => ?_
  have h2 : 0 < 2 ^ lam e := by positivity
  constructor
  · rintro ⟨h1, h3⟩
    apply le_antisymm
    · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul h2]; linarith
    · rw [Nat.le_div_iff_mul_le h2]; linarith
  · intro h
    have h1 := Nat.div_add_mod (x e) (2 ^ lam e)
    have h3 := Nat.mod_lt (x e) h2
    rw [h] at h1
    constructor
    · rw [← h1]; exact Nat.le_add_right _ _
    · rw [← h1, mul_add, mul_one]; exact Nat.add_lt_add_left h3 _

/-- **P16 (Section `sec:pieces`), first claim**: on a piece `P`, the low parts
`x_e mod 2^{λ_e}` (the digits of `x_e` below `λ_e`) take every value of `∏_e [0, 2^{λ_e})` exactly
once; so for `x` uniform in `P` the digits of the `x_e` below `λ_e` are independent and uniform. -/
theorem bpiece_low_digits_bij (lam n : Fin t → ℕ) (d : Fin t → ℕ) (hd : ∀ e, d e < 2 ^ lam e) :
    ∃! x, x ∈ bpiece lam n ∧ ∀ e, x e % 2 ^ lam e = d e := by
  refine ⟨fun e => 2 ^ lam e * n e + d e, ⟨?_, fun e => ?_⟩, ?_⟩
  · rw [mem_bpiece]; intro e
    rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (hd e), add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hd e)]
  · rintro y ⟨hy, hyd⟩
    rw [mem_bpiece] at hy
    funext e
    rw [← hy e, ← hyd e, Nat.div_add_mod]

/-- **P16, second claim**: on `P`, `φ(x) = W c · x' + β'` with `x'_e = x_e mod 2^{λ_e}` and
`β' = β + W ∑_e c_e 2^{λ_e} n_e`. -/
theorem bpiece_form (W : ℕ) (c : Fin t → ℤ) (β : ℤ) {lam n : Fin t → ℕ} {x : Fin t → ℕ}
    (hx : x ∈ bpiece lam n) :
    (W : ℤ) * dotZ c x + β = (W : ℤ) * dotZ c (fun e => x e % 2 ^ lam e) +
      (β + (W : ℤ) * ∑ e, c e * (2 ^ lam e * n e : ℕ)) := by
  rw [mem_bpiece] at hx
  have h : dotZ c x = dotZ c (fun e => x e % 2 ^ lam e) + ∑ e, c e * (2 ^ lam e * n e : ℕ) := by
    unfold dotZ
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rw [← mul_add]
    congr 1
    have := Nat.mod_add_div (x e) (2 ^ lam e)
    rw [hx e] at this
    exact_mod_cast this.symm
  rw [h]; ring

/-- Two integers congruent modulo `2^N` have the same `2`-adic digits below `N`. -/
theorem eps2_of_dvd {z z' : ℤ} {N : ℕ} (h : (2 : ℤ) ^ N ∣ z' - z) {i : ℕ} (hi : i < N) :
    eps2 z' i = eps2 z i := by
  rw [← eps2_emod z' hi, ← eps2_emod z hi]
  congr 1
  exact (Int.modEq_iff_dvd.2 h).symm

/-- **P16, third claim**: `β' = β + W ∑_e c_e 2^{λ_e} n_e` has the same digits as `β` below
`λ_min = min_e λ_e`. -/
theorem bpiece_beta_digits (W : ℕ) (c : Fin t → ℤ) (β : ℤ) (lam n : Fin t → ℕ) {lmin : ℕ}
    (hl : ∀ e, lmin ≤ lam e) {i : ℕ} (hi : i < lmin) :
    eps2 (β + (W : ℤ) * ∑ e, c e * (2 ^ lam e * n e : ℕ)) i = eps2 β i := by
  apply eps2_of_dvd (N := lmin) _ hi
  rw [add_sub_cancel_left]
  apply Dvd.dvd.mul_left
  apply dvd_sum
  intro e _
  apply Dvd.dvd.mul_left
  push_cast
  exact Dvd.dvd.mul_right (pow_dvd_pow 2 (hl e)) _

/-- **P16, the consequence for (H)**: if the window `I` of (H) lies in `[0, Λ)` with
`Λ ≤ λ_min`, then every level of `I` is below every `λ_e` (free in every coordinate), and on `I`
the digits of `β'_j` are those of `β_j`; so if the `ε_i(β_j)`, `i ∈ I`, are all equal to `b_j`,
so are the `ε_i(β'_j)`. -/
theorem bpiece_window {m : ℕ} (W : ℕ) (c : Fin m → Fin t → ℤ) (β : Fin m → ℤ)
    (lam n : Fin t → ℕ) {lmin Λ : ℕ} (hl : ∀ e, lmin ≤ lam e) (hΛ : Λ ≤ lmin) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < Λ) (b : Fin m → ℤ) (hH : ∀ j, ∀ i ∈ I, eps2 (β j) i = b j) :
    (∀ i ∈ I, ∀ e, i < lam e) ∧
      ∀ j, ∀ i ∈ I, eps2 (β j + (W : ℤ) * ∑ e, c j e * (2 ^ lam e * n e : ℕ)) i = b j := by
  refine ⟨fun i hi e => by have := hI i hi; have := hl e; omega, fun j i hi => ?_⟩
  rw [bpiece_beta_digits W (c j) (β j) lam n hl (by have := hI i hi; omega), hH j i hi]

/-! ### P24: the box `B°` of Section `sec:S` -/

/-- **P24, choice of `L₁`**: for `M_min ≥ 1` there is `L₁` with
`M_min^{1/2}/2 < 2^{L₁} ≤ M_min^{1/2}` (squared: `4^{L₁} ≤ M_min < 4 · 4^{L₁}`). -/
theorem exists_L1 {Mmin : ℕ} (h : 1 ≤ Mmin) : ∃ L1 : ℕ, (2 ^ L1) ^ 2 ≤ Mmin ∧ Mmin < 4 * (2 ^ L1) ^ 2 := by
  refine ⟨Nat.log 4 Mmin, ?_⟩
  have e : (2 ^ Nat.log 4 Mmin) ^ 2 = 4 ^ Nat.log 4 Mmin := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h1 := Nat.pow_log_le_self 4 (show Mmin ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (b := 4) (by norm_num) Mmin
  rw [e, pow_succ] at *
  constructor <;> linarith

/-- The lower end `⌈a/D⌉` of the aligned blocks of length `D` inside `[a, a + M)`. -/
def loB (D a : ℕ) : ℕ := (a + D - 1) / D
/-- The upper end `⌊(a + M)/D⌋`. -/
def hiB (D a M : ℕ) : ℕ := (a + M) / D

/-- The box `B° = ∏_e [D ⌈a_e/D⌉, D ⌊(a_e+M_e)/D⌋)`, `D = 2^{L₁}` (empty in a coordinate with no
full aligned block). -/
def boxCirc (D : ℕ) (a M : Fin t → ℕ) : Finset (Fin t → ℕ) :=
  box (fun e => D * loB D (a e)) (fun e => D * (hiB D (a e) (M e) - loB D (a e)))

theorem loB_facts {D : ℕ} (hD : 0 < D) (a : ℕ) :
    a ≤ D * loB D a ∧ D * loB D a ≤ a + D - 1 := by
  unfold loB
  have h1 := Nat.div_add_mod (a + D - 1) D
  have h2 := Nat.mod_lt (a + D - 1) hD
  constructor <;> omega

theorem hiB_facts {D : ℕ} (hD : 0 < D) (a M : ℕ) :
    D * hiB D a M ≤ a + M ∧ a + M < D * hiB D a M + D := by
  unfold hiB
  have h1 := Nat.div_add_mod (a + M) D
  have h2 := Nat.mod_lt (a + M) hD
  constructor <;> omega

theorem mul_mono_facts (D u v : ℕ) : (u < v → D * u + D ≤ D * v) ∧ (u ≤ v → D * u ≤ D * v) := by
  constructor
  · intro h; have := Nat.mul_le_mul_left D (show u + 1 ≤ v by omega); rw [mul_add, mul_one] at this
    exact this
  · intro h; exact Nat.mul_le_mul_left D h

/-- One coordinate of `mem_boxCirc`. -/
theorem mem_Ico_circ {D : ℕ} (hD : 0 < D) (a M y : ℕ) :
    (D * loB D a ≤ y ∧ y < D * loB D a + D * (hiB D a M - loB D a)) ↔
      (a ≤ D * (y / D) ∧ D * (y / D) + D ≤ a + M) := by
  obtain ⟨l1, l2⟩ := loB_facts hD a
  obtain ⟨h1, h2⟩ := hiB_facts hD a M
  have hq1 := Nat.div_add_mod y D
  have hq2 := Nat.mod_lt y hD
  rw [Nat.mul_sub]
  generalize loB D a = lo at *
  generalize hiB D a M = hi at *
  generalize y / D = q at *
  obtain ⟨m1, m2⟩ := mul_mono_facts D q lo
  obtain ⟨m3, m4⟩ := mul_mono_facts D lo q
  obtain ⟨m5, m6⟩ := mul_mono_facts D q hi
  obtain ⟨m7, m8⟩ := mul_mono_facts D hi q
  obtain ⟨m9, m10⟩ := mul_mono_facts D lo hi
  obtain ⟨m11, m12⟩ := mul_mono_facts D hi lo
  have := imp_iff_not_or.1 m1; have := imp_iff_not_or.1 m2; have := imp_iff_not_or.1 m3
  have := imp_iff_not_or.1 m4; have := imp_iff_not_or.1 m5; have := imp_iff_not_or.1 m6
  have := imp_iff_not_or.1 m7; have := imp_iff_not_or.1 m8; have := imp_iff_not_or.1 m9
  have := imp_iff_not_or.1 m10; have := imp_iff_not_or.1 m11; have := imp_iff_not_or.1 m12
  clear m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12
  constructor
  · rintro ⟨u1, u2⟩; constructor <;> omega
  · rintro ⟨u1, u2⟩; constructor <;> omega

/-- **P24, `B°` is the union of the full aligned cubes in `B`**: `x ∈ B°` iff the aligned cube
`D ⌊x/D⌋ + [0, D)^t` containing `x` lies in `B`. -/
theorem mem_boxCirc {D : ℕ} (hD : 0 < D) (a M : Fin t → ℕ) (x : Fin t → ℕ) :
    x ∈ boxCirc D a M ↔ ∀ e, Ico (D * (x e / D)) (D * (x e / D) + D) ⊆ Ico (a e) (a e + M e) := by
  simp only [boxCirc, box, Fintype.mem_piFinset, mem_Ico]
  refine forall_congr' fun e => ?_
  rw [mem_Ico_circ hD, Ico_subset_Ico_iff (by omega)]

theorem boxCirc_subset {D : ℕ} (hD : 0 < D) (a M : Fin t → ℕ) : boxCirc D a M ⊆ box a M := by
  intro x hx
  rw [mem_boxCirc hD] at hx
  simp only [box, Fintype.mem_piFinset]
  intro e
  apply hx e
  have := Nat.div_add_mod (x e) D
  have := Nat.mod_lt (x e) hD
  rw [mem_Ico]; constructor <;> omega

/-- **P24, the boundary**: `|B \ B°| ≤ 2 t D |B| / M_min` (written without division). -/
theorem card_box_sdiff_boxCirc {D : ℕ} (hD : 0 < D) (a M : Fin t → ℕ) {Mmin : ℕ}
    (hM : ∀ e, Mmin ≤ M e) :
    ((box a M) \ boxCirc D a M).card * Mmin ≤ t * (2 * D) * (box a M).card := by
  classical
  set S : Fin t → Finset ℕ := fun e => (Ico (a e) (a e + M e)).filter
    (fun y => y ∉ Ico (D * loB D (a e)) (D * loB D (a e) + D * (hiB D (a e) (M e) - loB D (a e))))
  have hsub : (box a M) \ boxCirc D a M ⊆ (box a M).filter (fun x => ∃ e, x e ∈ S e) := by
    intro x hx
    rw [mem_sdiff] at hx
    obtain ⟨hB, hC⟩ := hx
    simp only [boxCirc, box, Fintype.mem_piFinset, not_forall] at hC
    obtain ⟨e, he⟩ := hC
    refine mem_filter.2 ⟨hB, e, ?_⟩
    simp only [box, Fintype.mem_piFinset] at hB
    exact mem_filter.2 ⟨hB e, he⟩
  refine (Nat.mul_le_mul_right _ (card_le_card hsub)).trans
    (card_box_exists_coord a M S (fun e => ?_) hM)
  obtain ⟨l1, l2⟩ := loB_facts hD (a e)
  obtain ⟨h1, h2⟩ := hiB_facts hD (a e) (M e)
  have hS : (Ico (a e) (a e + M e)).filter (· ∈ S e) ⊆
      Ico (a e) (D * loB D (a e)) ∪
        Ico (D * loB D (a e) + D * (hiB D (a e) (M e) - loB D (a e))) (a e + M e) := by
    intro y hy
    simp only [S, mem_filter, mem_Ico, not_and_or, not_le, not_lt] at hy
    simp only [mem_union, mem_Ico]
    omega
  refine (card_le_card hS).trans ((card_union_le _ _).trans ?_)
  simp only [Nat.card_Ico]
  rw [Nat.mul_sub] at *
  generalize loB D (a e) = lo at *
  generalize hiB D (a e) (M e) = hi at *
  obtain ⟨m1, m2⟩ := mul_mono_facts D hi lo
  have := imp_iff_not_or.1 m1
  clear m1 m2
  omega

/-- **P24, the decomposition**: every `x ∈ B°` is `D u + v` with `u` in the box
`𝒰 = ∏_e [⌈a_e/D⌉, ⌊(a_e+M_e)/D⌋)` and `v ∈ [0, D)^t`. -/
theorem boxCirc_decomp {D : ℕ} (hD : 0 < D) (a M : Fin t → ℕ) {x : Fin t → ℕ}
    (hx : x ∈ boxCirc D a M) :
    (fun e => x e / D) ∈ box (fun e => loB D (a e)) (fun e => hiB D (a e) (M e) - loB D (a e)) ∧
      (∀ e, x e % D < D) ∧ ∀ e, x e = D * (x e / D) + x e % D := by
  refine ⟨?_, fun e => Nat.mod_lt _ hD, fun e => (Nat.div_add_mod _ _).symm⟩
  simp only [boxCirc, box, Fintype.mem_piFinset, mem_Ico] at hx ⊢
  intro e
  obtain ⟨h1, h2⟩ := hx e
  rw [← mul_add] at h2
  refine ⟨(Nat.le_div_iff_mul_le hD).2 (by rw [mul_comm]; exact h1), ?_⟩
  exact (Nat.div_lt_iff_lt_mul hD).2 (by rw [mul_comm]; exact h2)

/-- **P24, the sides of `𝒰`**: if `D ≥ 2` and `D² ≤ M_e` (i.e. `2^{L₁} ≤ M_min^{1/2}`), the side
`⌊(a_e+M_e)/D⌋ - ⌈a_e/D⌉` of `𝒰` is at least `D/2 = 2^{L₁-1}`. -/
theorem boxCirc_side {D : ℕ} (hD : 2 ≤ D) (a M : ℕ) (hM : D * D ≤ M) :
    D ≤ 2 * (hiB D a M - loB D a) := by
  obtain ⟨l1, l2⟩ := loB_facts (by omega : 0 < D) a
  obtain ⟨h1, h2⟩ := hiB_facts (by omega : 0 < D) a M
  generalize loB D a = lo at *
  generalize hiB D a M = hi at *
  have hlt : D * (lo + D) < D * (hi + 2) := by
    rw [mul_add, mul_add]; omega
  have := Nat.lt_of_mul_lt_mul_left hlt
  omega

/-! ### Lemma `lem:P`: the swap involution -/

/-- The content of `x` on the block `[i₀, i₀ + r)`. -/
def cont (x : Fin t → ℕ) (i₀ r : ℕ) : Fin t → ℕ := fun e => x e / 2 ^ i₀ % 2 ^ r

/-- Equal contents on a block give equal inputs `W c · x_(i)` at its levels. -/
theorem flvl_eq_of_cont (W : ℕ) (c : Fin t → ℤ) {x x' : Fin t → ℕ} {i₀ r : ℕ}
    (h : cont x' i₀ r = cont x i₀ r) {k : ℕ} (hk : k < r) :
    flvl W c x' (i₀ + k) = flvl W c x (i₀ + k) := by
  unfold flvl
  congr 2
  funext e
  have he := congrFun h e
  simp only [cont] at he
  rw [← bit_div, ← bit_div, ← bit_mod_two_pow (x := x' e / 2 ^ i₀) hk, he, bit_mod_two_pow hk]

/-- **Agreement on a block**: equal contents and equal entering carries give equal carries and
equal outputs throughout the block. -/
theorem agree_block (W : ℕ) (c : Fin t → ℤ) (β : ℤ) {x x' : Fin t → ℕ} {i₀ r : ℕ}
    (h : cont x' i₀ r = cont x i₀ r) (hκ : fcarry W c x' β i₀ = fcarry W c x β i₀) :
    fcarry W c x' β (i₀ + r) = fcarry W c x β (i₀ + r) ∧
      ∀ k < r, fout W c x' β (i₀ + k) = fout W c x β (i₀ + k) := by
  have hc : ∀ k ≤ r, fcarry W c x' β (i₀ + k) = fcarry W c x β (i₀ + k) := by
    intro k hk
    induction k with
    | zero => simpa using hκ
    | succ k ih =>
      show (flvl W c x' (i₀ + k) + eps2 β (i₀ + k) + fcarry W c x' β (i₀ + k)) / 2 =
        (flvl W c x (i₀ + k) + eps2 β (i₀ + k) + fcarry W c x β (i₀ + k)) / 2
      rw [flvl_eq_of_cont W c h (by omega), ih (by omega)]
  refine ⟨hc r le_rfl, fun k hk => ?_⟩
  show (flvl W c x' (i₀ + k) + eps2 β (i₀ + k) + fcarry W c x' β (i₀ + k)) % 2 =
    (flvl W c x (i₀ + k) + eps2 β (i₀ + k) + fcarry W c x β (i₀ + k)) % 2
  rw [flvl_eq_of_cont W c h hk, hc k hk.le]

/-- A block with content `U₀` or `U₁ = U₀ + e_{e₀}`, on which the digits of `β` are all `b`,
entered with relabeled carry `c*`, leaves `c*` and has output digit sum `sOut r (W c · U + c*)`
(Lemma `lem:forcing` (ii) and the block digit sum, on real digits, using only the `r` levels of
the block). -/
theorem forced_block {C₀ W m' r : ℕ} (hW : 1 ≤ W) (c : Fin t → ℤ) (hc : ∀ e, |c e| ≤ C₀)
    (v₀ : Fin t → ℕ) (hv : ∀ e, v₀ e ≤ m') (hcv : dotZ c v₀ ≠ 0)
    (hr : 4 * W * (C₀ + 2) ^ 2 * t * m' ≤ 2 ^ r) (β : ℤ) (x : Fin t → ℕ) (i₀ : ℕ) {b : ℤ}
    (hb : b = 0 ∨ b = 1) (hβ : ∀ k < r, eps2 β (i₀ + k) = b)
    (hU : cont x i₀ r = (fun e => (C₀ + 2) * v₀ e) ∨ ∃ e₀, cont x i₀ r =
      Function.update (fun e => (C₀ + 2) * v₀ e) e₀ ((C₀ + 2) * v₀ e₀ + 1))
    (hκ : fcarry W c x β i₀ - b = cstar c v₀) :
    fcarry W c x β (i₀ + r) - b = cstar c v₀ ∧
      ∑ k ∈ range r, fout W c x β (i₀ + k) =
        (sOut r ((W : ℤ) * dotZ c (cont x i₀ r) + cstar c v₀) : ℤ) := by
  obtain ⟨_, hF2, hF3⟩ := lemma_forcing hW c hc v₀ hv hcv hr
  have hw := block_carry_window W c x β i₀ r hb hβ
  refine ⟨?_, ?_⟩
  · rw [hw, hκ]
    change blockCarry W r c (cont x i₀ r) (cstar c v₀) = cstar c v₀
    rcases hU with h | ⟨e₀, h⟩
    · rw [h]; exact hF2
    · rw [h]; exact hF3 e₀
  · rw [block_digit_sum W c x β i₀ r hβ, hκ]; rfl

/-- **Lemma `lem:P`, the involution** (one form). A slot at level `s` is the run of levels
`[s - 2r, s + d + r)` (`d ≥ 3r`) with forcing blocks `Z₁, Z₂` at `[s - 2r, s)`, a block `X` at
`[s, s + r)`, forcing blocks `Z₃, Z₄` at `[s + d - 2r, s + d)` and a block `Y` at
`[s + d, s + d + r)`, inside a run where the digits of `β` are all `b ∈ {0, 1}`. Let the slot be
good for `x` (the `Z`-blocks have content `U₀ = (C₀ + 2) v₀` and `{X, Y} = {U₀, U₁}`), and let `x'`
be `x` with the contents of `X` and `Y` exchanged (all other digits equal). Then every carry from
level `s + d + r` on is unchanged, and so is the sum of the outputs below every level
`N ≥ s + d + r`; hence `s(φ(x')) = s(φ(x))` (`swap_digit_sum`). -/
theorem swap_slot {C₀ W m' r : ℕ} (hW : 1 ≤ W) (c : Fin t → ℤ) (hc : ∀ e, |c e| ≤ C₀)
    (v₀ : Fin t → ℕ) (hv : ∀ e, v₀ e ≤ m') (hcv : dotZ c v₀ ≠ 0)
    (hr : 4 * W * (C₀ + 2) ^ 2 * t * m' ≤ 2 ^ r) (β : ℤ) {s d : ℕ} (hs : 2 * r ≤ s)
    (hd : 3 * r ≤ d) {b : ℤ} (hb : b = 0 ∨ b = 1)
    (hβ : ∀ k < d + 3 * r, eps2 β (s - 2 * r + k) = b) (x x' : Fin t → ℕ) (e₀ : Fin t)
    (hZ1 : cont x (s - 2 * r) r = fun e => (C₀ + 2) * v₀ e)
    (hZ2 : cont x (s - r) r = fun e => (C₀ + 2) * v₀ e)
    (hZ3 : cont x (s + d - 2 * r) r = fun e => (C₀ + 2) * v₀ e)
    (hZ4 : cont x (s + d - r) r = fun e => (C₀ + 2) * v₀ e)
    (hXY : (cont x s r = (fun e => (C₀ + 2) * v₀ e) ∧ cont x (s + d) r =
        Function.update (fun e => (C₀ + 2) * v₀ e) e₀ ((C₀ + 2) * v₀ e₀ + 1)) ∨
      (cont x s r = Function.update (fun e => (C₀ + 2) * v₀ e) e₀ ((C₀ + 2) * v₀ e₀ + 1) ∧
        cont x (s + d) r = fun e => (C₀ + 2) * v₀ e))
    (hlow : ∀ e, x' e % 2 ^ s = x e % 2 ^ s)
    (hmid : cont x' (s + r) (d - r) = cont x (s + r) (d - r))
    (hhigh : ∀ e, x' e / 2 ^ (s + d + r) = x e / 2 ^ (s + d + r))
    (hX' : cont x' s r = cont x (s + d) r) (hY' : cont x' (s + d) r = cont x s r) :
    ∀ N, s + d + r ≤ N → fcarry W c x' β N = fcarry W c x β N ∧
      ∑ i ∈ range N, fout W c x' β i = ∑ i ∈ range N, fout W c x β i := by
  intro N hN
  set U₀ : Fin t → ℕ := fun e => (C₀ + 2) * v₀ e
  set U₁ := Function.update U₀ e₀ (U₀ e₀ + 1)
  -- Step A: the levels below `s`
  have hA := agree_block W c β (x := x) (x' := x') (i₀ := 0) (r := s)
    (by funext e; simp only [cont, pow_zero, Nat.div_one]; exact hlow e) rfl
  simp only [zero_add] at hA
  -- Step B: the carry at `s` is forced
  have hB : fcarry W c x β s - b = cstar c v₀ := by
    have h := (forcing_real hW c hc v₀ hv hcv hr x β (s - 2 * r) hb
      (fun k hk => hβ k (by omega))).1
      (fun e => congrFun hZ1 e) (fun e => by
        have := congrFun hZ2 e
        rw [show s - 2 * r + r = s - r by omega]; exact this)
    rwa [show s - 2 * r + 2 * r = s by omega] at h
  have hB' : fcarry W c x' β s - b = cstar c v₀ := by rw [hA.1]; exact hB
  have hβX : ∀ k < r, eps2 β (s + k) = b := fun k hk => by
    have := hβ (2 * r + k) (by omega); rwa [show s - 2 * r + (2 * r + k) = s + k by omega] at this
  have hβY : ∀ k < r, eps2 β (s + d + k) = b := fun k hk => by
    have := hβ (2 * r + d + k) (by omega)
    rwa [show s - 2 * r + (2 * r + d + k) = s + d + k by omega] at this
  have hU0 : U₀ = U₀ ∨ ∃ e₁, U₀ = Function.update U₀ e₁ (U₀ e₁ + 1) := Or.inl rfl
  have hU1 : U₁ = U₀ ∨ ∃ e₁, U₁ = Function.update U₀ e₁ (U₀ e₁ + 1) := Or.inr ⟨e₀, rfl⟩
  have hXgood : ∀ y : Fin t → ℕ, ∀ i, (cont y i r = U₀ ∨ cont y i r = U₁) →
      (cont y i r = U₀ ∨ ∃ e₁, cont y i r = Function.update U₀ e₁ (U₀ e₁ + 1)) := by
    intro y i h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨e₀, h⟩
  have hXx : cont x s r = U₀ ∨ cont x s r = U₁ := by
    rcases hXY with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hYx : cont x (s + d) r = U₀ ∨ cont x (s + d) r = U₁ := by
    rcases hXY with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  -- Step C: block `X`
  have hCx := forced_block hW c hc v₀ hv hcv hr β x s hb hβX (hXgood x s hXx) hB
  have hCx' := forced_block hW c hc v₀ hv hcv hr β x' s hb hβX
    (hXgood x' s (by rw [hX']; exact hYx)) hB'
  -- Step D: the middle levels
  have hD := agree_block W c β (x := x) (x' := x') (i₀ := s + r) (r := d - r) hmid
    (by linarith [hCx.1, hCx'.1])
  rw [show s + r + (d - r) = s + d by omega] at hD
  -- Step E: the carry at `s + d` is forced
  have hE : fcarry W c x β (s + d) - b = cstar c v₀ := by
    have h := (forcing_real hW c hc v₀ hv hcv hr x β (s + d - 2 * r) hb
      (fun k hk => by
        have := hβ (d + k) (by omega)
        rwa [show s - 2 * r + (d + k) = s + d - 2 * r + k by omega] at this)).1
      (fun e => congrFun hZ3 e) (fun e => by
        have := congrFun hZ4 e
        rw [show s + d - 2 * r + r = s + d - r by omega]; exact this)
    rwa [show s + d - 2 * r + 2 * r = s + d by omega] at h
  have hE' : fcarry W c x' β (s + d) - b = cstar c v₀ := by rw [hD.1]; exact hE
  -- Step F: block `Y`
  have hFx := forced_block hW c hc v₀ hv hcv hr β x (s + d) hb hβY (hXgood x (s + d) hYx) hE
  have hFx' := forced_block hW c hc v₀ hv hcv hr β x' (s + d) hb hβY
    (hXgood x' (s + d) (by rw [hY']; exact hXx)) hE'
  -- Step G: the tail
  have hG := agree_block W c β (x := x) (x' := x') (i₀ := s + d + r) (r := N - (s + d + r))
    (by funext e; simp only [cont]; rw [hhigh e]) (by linarith [hFx.1, hFx'.1])
  rw [show s + d + r + (N - (s + d + r)) = N by omega] at hG
  refine ⟨hG.1, ?_⟩
  have hsplit : ∀ f : ℕ → ℤ, ∑ i ∈ range N, f i = ∑ i ∈ range s, f i +
      ∑ k ∈ range r, f (s + k) + ∑ k ∈ range (d - r), f (s + r + k) +
      ∑ k ∈ range r, f (s + d + k) + ∑ k ∈ range (N - (s + d + r)), f (s + d + r + k) := by
    intro f
    rw [range_eq_Ico, ← sum_Ico_consecutive f (by omega : 0 ≤ s + d + r) hN,
      ← sum_Ico_consecutive f (by omega : 0 ≤ s + d) (by omega : s + d ≤ s + d + r),
      ← sum_Ico_consecutive f (by omega : 0 ≤ s + r) (by omega : s + r ≤ s + d),
      ← sum_Ico_consecutive f (Nat.zero_le s) (by omega : s ≤ s + r),
      sum_Ico_eq_sum_range f s, sum_Ico_eq_sum_range f (s + r), sum_Ico_eq_sum_range f (s + d),
      sum_Ico_eq_sum_range f (s + d + r), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      show s + d - (s + r) = d - r by omega, ← range_eq_Ico]
  rw [hsplit, hsplit (fun i => fout W c x β i), hCx.2, hCx'.2, hFx.2, hFx'.2, hX', hY',
    sum_congr rfl (fun i hi => hA.2 i (mem_range.1 hi)),
    sum_congr rfl (fun k hk => hD.2 k (mem_range.1 hk)),
    sum_congr rfl (fun k hk => hG.2 k (mem_range.1 hk))]
  ring

/-- **Lemma `lem:P`, the involution preserves the digit sums**: in the setting of `swap_slot`,
`s(φ(x')) = s(φ(x))` whenever `0 ≤ φ(x), φ(x') < 2^L`. -/
theorem swap_digit_sum {C₀ W m' r : ℕ} (hW : 1 ≤ W) (c : Fin t → ℤ) (hc : ∀ e, |c e| ≤ C₀)
    (v₀ : Fin t → ℕ) (hv : ∀ e, v₀ e ≤ m') (hcv : dotZ c v₀ ≠ 0)
    (hr : 4 * W * (C₀ + 2) ^ 2 * t * m' ≤ 2 ^ r) (β : ℤ) {s d : ℕ} (hs : 2 * r ≤ s)
    (hd : 3 * r ≤ d) {b : ℤ} (hb : b = 0 ∨ b = 1)
    (hβ : ∀ k < d + 3 * r, eps2 β (s - 2 * r + k) = b) (x x' : Fin t → ℕ) (e₀ : Fin t)
    (hZ1 : cont x (s - 2 * r) r = fun e => (C₀ + 2) * v₀ e)
    (hZ2 : cont x (s - r) r = fun e => (C₀ + 2) * v₀ e)
    (hZ3 : cont x (s + d - 2 * r) r = fun e => (C₀ + 2) * v₀ e)
    (hZ4 : cont x (s + d - r) r = fun e => (C₀ + 2) * v₀ e)
    (hXY : (cont x s r = (fun e => (C₀ + 2) * v₀ e) ∧ cont x (s + d) r =
        Function.update (fun e => (C₀ + 2) * v₀ e) e₀ ((C₀ + 2) * v₀ e₀ + 1)) ∨
      (cont x s r = Function.update (fun e => (C₀ + 2) * v₀ e) e₀ ((C₀ + 2) * v₀ e₀ + 1) ∧
        cont x (s + d) r = fun e => (C₀ + 2) * v₀ e))
    (hlow : ∀ e, x' e % 2 ^ s = x e % 2 ^ s)
    (hmid : cont x' (s + r) (d - r) = cont x (s + r) (d - r))
    (hhigh : ∀ e, x' e / 2 ^ (s + d + r) = x e / 2 ^ (s + d + r))
    (hX' : cont x' s r = cont x (s + d) r) (hY' : cont x' (s + d) r = cont x s r) {L : ℕ}
    (h0 : 0 ≤ (W : ℤ) * dotZ c x + β) (hL : (W : ℤ) * dotZ c x + β < 2 ^ L)
    (h0' : 0 ≤ (W : ℤ) * dotZ c x' + β) (hL' : (W : ℤ) * dotZ c x' + β < 2 ^ L) :
    DigitSums.s ((W : ℤ) * dotZ c x' + β).toNat = DigitSums.s ((W : ℤ) * dotZ c x + β).toNat := by
  set N := max L (s + d + r)
  have hLN : (2 : ℤ) ^ L ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have h := (swap_slot hW c hc v₀ hv hcv hr β hs hd hb hβ x x' e₀ hZ1 hZ2 hZ3 hZ4 hXY hlow hmid
    hhigh hX' hY' N (le_max_right _ _)).2
  have e1 := s_phi_eq W c x β h0 (lt_of_lt_of_le hL hLN)
  have e2 := s_phi_eq W c x' β h0' (lt_of_lt_of_le hL' hLN)
  exact_mod_cast e2.trans (h.trans e1.symm)

/-- `(A + 2^n B) mod 2^n = A` and `⌊(A + 2^n B)/2^n⌋ = B` for `A < 2^n`. -/
theorem split_two_pow {A B n : ℕ} (hA : A < 2 ^ n) :
    (A + 2 ^ n * B) % 2 ^ n = A ∧ (A + 2 ^ n * B) / 2 ^ n = B := by
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA]
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hA, zero_add]

/-- The coordinate `y = A + 2^s (X + 2^r (C + 2^{d-r} (Y + 2^r H)))` with the contents `X` on
`[s, s+r)`, `C` on `[s+r, s+d)`, `Y` on `[s+d, s+d+r)`, the low part `A` and the high part `H`. -/
def assemble (s d r A X C Y H : ℕ) : ℕ := A + 2 ^ s * (X + 2 ^ r * (C + 2 ^ (d - r) * (Y + 2 ^ r * H)))

theorem assemble_parts {s d r A X C Y H : ℕ} (hrd : r ≤ d) (hA : A < 2 ^ s) (hX : X < 2 ^ r)
    (hC : C < 2 ^ (d - r)) (hY : Y < 2 ^ r) :
    assemble s d r A X C Y H % 2 ^ s = A ∧ assemble s d r A X C Y H / 2 ^ s % 2 ^ r = X ∧
      assemble s d r A X C Y H / 2 ^ (s + r) % 2 ^ (d - r) = C ∧
      assemble s d r A X C Y H / 2 ^ (s + d) % 2 ^ r = Y ∧
      assemble s d r A X C Y H / 2 ^ (s + d + r) = H := by
  unfold assemble
  obtain ⟨a1, a2⟩ := split_two_pow (B := X + 2 ^ r * (C + 2 ^ (d - r) * (Y + 2 ^ r * H))) hA
  obtain ⟨b1, b2⟩ := split_two_pow (B := C + 2 ^ (d - r) * (Y + 2 ^ r * H)) hX
  obtain ⟨c1, c2⟩ := split_two_pow (B := Y + 2 ^ r * H) hC
  obtain ⟨d1, d2⟩ := split_two_pow (B := H) hY
  have p1 : 2 ^ (s + r) = 2 ^ s * 2 ^ r := pow_add _ _ _
  have p2 : 2 ^ (s + d) = 2 ^ s * 2 ^ r * 2 ^ (d - r) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have p3 : 2 ^ (s + d + r) = 2 ^ s * 2 ^ r * 2 ^ (d - r) * 2 ^ r := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  refine ⟨a1, ?_, ?_, ?_, ?_⟩
  · rw [a2, b1]
  · rw [p1, ← Nat.div_div_eq_div_mul, a2, b2, c1]
  · rw [p2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, a2, b2, c2, d1]
  · rw [p3, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, a2, b2,
      c2, d2]

/-- Every `y` is `assemble` of its own parts. -/
theorem assemble_self (s d r y : ℕ) (hrd : r ≤ d) :
    assemble s d r (y % 2 ^ s) (y / 2 ^ s % 2 ^ r) (y / 2 ^ (s + r) % 2 ^ (d - r))
      (y / 2 ^ (s + d) % 2 ^ r) (y / 2 ^ (s + d + r)) = y := by
  unfold assemble
  have q : ∀ a w : ℕ, y / 2 ^ a = y / 2 ^ a % 2 ^ w + 2 ^ w * (y / 2 ^ (a + w)) := by
    intro a w
    rw [pow_add, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ _).symm
  have h1 := q (s + d) r
  have h2 := q (s + r) (d - r)
  rw [show s + r + (d - r) = s + d by omega] at h2
  have h3 := q s r
  rw [← h1, ← h2, ← h3]
  exact Nat.mod_add_div _ _

/-- **The exchange map `ι`** of Lemma `lem:P`: exchange the contents of `X = [s, s+r)` and
`Y = [s+d, s+d+r)` in every coordinate. -/
def swapXY (s d r : ℕ) (x : Fin t → ℕ) : Fin t → ℕ := fun e =>
  assemble s d r (x e % 2 ^ s) (x e / 2 ^ (s + d) % 2 ^ r) (x e / 2 ^ (s + r) % 2 ^ (d - r))
    (x e / 2 ^ s % 2 ^ r) (x e / 2 ^ (s + d + r))

/-- `ι` satisfies the hypotheses of `swap_slot` (it exchanges the contents of `X` and `Y` and
keeps all other digits), and it is an involution. -/
theorem swapXY_spec (s d r : ℕ) (hrd : r ≤ d) (x : Fin t → ℕ) :
    (∀ e, swapXY s d r x e % 2 ^ s = x e % 2 ^ s) ∧
      cont (swapXY s d r x) (s + r) (d - r) = cont x (s + r) (d - r) ∧
      (∀ e, swapXY s d r x e / 2 ^ (s + d + r) = x e / 2 ^ (s + d + r)) ∧
      cont (swapXY s d r x) s r = cont x (s + d) r ∧
      cont (swapXY s d r x) (s + d) r = cont x s r ∧
      swapXY s d r (swapXY s d r x) = x := by
  have hp : ∀ e, swapXY s d r x e % 2 ^ s = x e % 2 ^ s ∧
      swapXY s d r x e / 2 ^ s % 2 ^ r = x e / 2 ^ (s + d) % 2 ^ r ∧
      swapXY s d r x e / 2 ^ (s + r) % 2 ^ (d - r) = x e / 2 ^ (s + r) % 2 ^ (d - r) ∧
      swapXY s d r x e / 2 ^ (s + d) % 2 ^ r = x e / 2 ^ s % 2 ^ r ∧
      swapXY s d r x e / 2 ^ (s + d + r) = x e / 2 ^ (s + d + r) := fun e =>
    assemble_parts hrd (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
      (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
  refine ⟨fun e => (hp e).1, funext fun e => (hp e).2.2.1, fun e => (hp e).2.2.2.2,
    funext fun e => (hp e).2.1, funext fun e => (hp e).2.2.2.1, funext fun e => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp e
  show assemble s d r _ _ _ _ _ = x e
  rw [h1, h2, h3, h4, h5]
  exact assemble_self s d r (x e) hrd

/-- **The displacement of `ι`**: `ι(x)_e - x_e = (2^s - 2^{s+d}) (Y_e - X_e)`, with `X`, `Y` the
contents of `x` on the two blocks; when `{X, Y} = {U₀, U₀ + e_{e₀}}` this is
`± e_{e₀} (2^s - 2^{s+d})`, so `θ · x` changes by `± (2^d - 1) 2^s θ_{e₀}`. -/
theorem swapXY_sub (s d r : ℕ) (hrd : r ≤ d) (x : Fin t → ℕ) (e : Fin t) :
    (swapXY s d r x e : ℤ) - x e =
      (2 ^ s - 2 ^ (s + d)) * ((x e / 2 ^ (s + d) % 2 ^ r : ℕ) - (x e / 2 ^ s % 2 ^ r : ℕ)) := by
  conv_lhs => rw [← assemble_self s d r (x e) hrd]
  unfold swapXY assemble
  push_cast
  have p : (2 : ℤ) ^ (s + d) = 2 ^ s * 2 ^ r * 2 ^ (d - r) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [p]; ring

/-- With `{X, Y} = {U₀, U₀ + e_{e₀}}`: `ι(x) - x = ± (2^s - 2^{s+d}) e_{e₀}`. -/
theorem swapXY_sub_good (s d r : ℕ) (hrd : r ≤ d) (x : Fin t → ℕ) (U₀ : Fin t → ℕ) (e₀ : Fin t)
    (hXY : (cont x s r = U₀ ∧ cont x (s + d) r = Function.update U₀ e₀ (U₀ e₀ + 1)) ∨
      (cont x s r = Function.update U₀ e₀ (U₀ e₀ + 1) ∧ cont x (s + d) r = U₀)) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ e, (swapXY s d r x e : ℤ) - x e =
      if e = e₀ then σ * (2 ^ s - 2 ^ (s + d)) else 0 := by
  rcases hXY with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · refine ⟨1, Or.inl rfl, fun e => ?_⟩
    rw [swapXY_sub s d r hrd x e]
    have hX' := congrFun hX e; have hY' := congrFun hY e
    simp only [cont] at hX' hY'
    rw [hX', hY']
    by_cases he : e = e₀
    · subst he; simp
    · rw [if_neg he, Function.update_of_ne he]; ring
  · refine ⟨-1, Or.inr rfl, fun e => ?_⟩
    rw [swapXY_sub s d r hrd x e]
    have hX' := congrFun hX e; have hY' := congrFun hY e
    simp only [cont] at hX' hY'
    rw [hX', hY']
    by_cases he : e = e₀
    · subst he; simp
    · rw [if_neg he, Function.update_of_ne he]; ring

/-! ### Lemma `lem:gen` (generation) -/

/-- Pairwise non-proportionality (hypothesis (A1)): no nontrivial integer relation
`α c = β c'`. -/
def NonProp (c c' : Fin t → ℤ) : Prop := ¬ ∃ α β : ℤ, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ e, α * c e = β * c' e

/-- Non-proportional vectors with `c' ≠ 0` have a nonzero `2 × 2` minor. -/
theorem NonProp.minor {c c' : Fin t → ℤ} (h : NonProp c c') (hc' : c' ≠ 0) :
    ∃ e e', c e * c' e' - c e' * c' e ≠ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨e', he'⟩ : ∃ e', c' e' ≠ 0 := by
    by_contra h0; push Not at h0; exact hc' (funext h0)
  apply h
  refine ⟨c' e', c e', Or.inl he', fun e => ?_⟩
  have := hno e e'; linarith

open MvPolynomial in
/-- The linear form `∑_e c_e X_{(b, e)}`. -/
noncomputable def linP (c : Fin t → ℤ) (bb : Bool) : MvPolynomial (Bool × Fin t) ℤ :=
  ∑ e, C (c e) * X (bb, e)

open MvPolynomial in
theorem eval_linP (p : Bool × Fin t → ℤ) (c : Fin t → ℤ) (bb : Bool) :
    eval p (linP c bb) = ∑ e, c e * p (bb, e) := by
  simp [linP]

open MvPolynomial in
/-- **The rational 2-plane**: there are `u, v ∈ ℤ^t` with `c_j · v ≠ 0` for all `j` and
`(c_i · u)(c_j · v) - (c_j · u)(c_i · v) ≠ 0` for `i ≠ j` (the restrictions of the `c_j` to
`Π = span(u, v)` are nonzero on `v` and pairwise non-proportional). -/
theorem exists_plane {m : ℕ} (c : Fin m → Fin t → ℤ) (hc : ∀ j, c j ≠ 0)
    (hA1 : ∀ i j, i ≠ j → NonProp (c i) (c j)) :
    ∃ u v : Fin t → ℤ, (∀ j, dotZZ (c j) v ≠ 0) ∧
      ∀ i j, i ≠ j → dotZZ (c i) u * dotZZ (c j) v - dotZZ (c j) u * dotZZ (c i) v ≠ 0 := by
  classical
  set Q := (univ : Finset (Fin m × Fin m)).filter (fun q => q.1 < q.2)
  set F : MvPolynomial (Bool × Fin t) ℤ := (∏ j, linP (c j) true) *
    ∏ q ∈ Q, (linP (c q.1) false * linP (c q.2) true - linP (c q.2) false * linP (c q.1) true)
  have hF : F ≠ 0 := by
    apply mul_ne_zero
    · rw [prod_ne_zero_iff]
      intro j _ h0
      obtain ⟨e, he⟩ : ∃ e, c j e ≠ 0 := by
        by_contra h1; push Not at h1; exact hc j (funext h1)
      have := congrArg (eval (fun q : Bool × Fin t => if q.2 = e then 1 else 0)) h0
      simp only [eval_linP, map_zero] at this
      rw [Fintype.sum_eq_single e (fun e' he' => by simp [he'])] at this
      simp at this; exact he this
    · rw [prod_ne_zero_iff]
      intro q hq h0
      have hq' : q.1 ≠ q.2 := by simp [Q] at hq; exact ne_of_lt hq
      obtain ⟨e, e', hee⟩ := (hA1 q.1 q.2 hq').minor (hc q.2)
      have := congrArg (eval (fun p : Bool × Fin t =>
        if p.1 = false then (if p.2 = e then 1 else 0) else (if p.2 = e' then 1 else 0))) h0
      simp only [map_sub, map_mul, eval_linP, map_zero] at this
      simp only [Bool.true_eq_false, ↓reduceIte, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', mem_univ] at this
      exact hee (by linarith)
  obtain ⟨p, hp⟩ : ∃ p, eval p F ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hF (MvPolynomial.funext fun p => by rw [hno p, map_zero])
  simp only [F, map_mul, map_prod, map_sub, eval_linP] at hp
  have h1 := left_ne_zero_of_mul hp
  have h2 := right_ne_zero_of_mul hp
  rw [prod_ne_zero_iff] at h1 h2
  refine ⟨fun e => p (false, e), fun e => p (true, e), fun j => h1 j (mem_univ _), ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact h2 (i, j) (by simp [Q, h])
  · have := h2 (j, i) (by simp [Q, h])
    intro h0; apply this; simp only [dotZZ] at h0 ⊢; linarith

/-- `0 < p q ↔ (0 < p ↔ 0 < q)` for nonzero integers. -/
theorem pos_mul_iff {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) : 0 < p * q ↔ (0 < p ↔ 0 < q) := by
  rw [mul_pos_iff]; omega

/-- `δ(a, e)` depends only on the sign of `e ≠ 0`; flipping that sign changes it by `±1`. -/
theorem deltaT_same {a e e' : ℤ} (he : e ≠ 0) (he' : e' ≠ 0) (h : 0 < e ↔ 0 < e') :
    deltaT a e = deltaT a e' := by
  unfold deltaT
  split_ifs <;> omega

theorem deltaT_flip {a e e' : ℤ} (ha : a ≠ 0) (he : e ≠ 0) (he' : e' ≠ 0) (h : ¬ (0 < e ↔ 0 < e')) :
    deltaT a e' - deltaT a e = 1 ∨ deltaT a e' - deltaT a e = -1 := by
  unfold deltaT
  split_ifs <;> omega

/-- The sign pattern along the cycle: `P(k) = [ι < k]` for `k ≤ m`, `[ι ≥ k - m]` for `k > m`;
between `k` and `k + 1 mod 2m` it flips exactly when `ι = k mod m`. -/
theorem cycle_flip {m k ι : ℕ} (hm : 1 ≤ m) (hk : k < 2 * m) (hι : ι < m) :
    ((if k ≤ m then ι < k else ¬ ι < k - m) ↔
      (if (k + 1) % (2 * m) ≤ m then ι < (k + 1) % (2 * m) else ¬ ι < (k + 1) % (2 * m) - m)) ↔
      ι ≠ k % m := by
  rcases Nat.lt_or_ge (k + 1) (2 * m) with h | h
  · rw [Nat.mod_eq_of_lt h]
    rcases Nat.lt_or_ge k m with h' | h'
    · rw [Nat.mod_eq_of_lt h']; split_ifs <;> omega
    · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega
  · rw [show k + 1 = 2 * m by omega, Nat.mod_self]
    rcases Nat.lt_or_ge k m with h' | h'
    · rw [Nat.mod_eq_of_lt h']; split_ifs <;> omega
    · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega

/-- **Lemma `lem:gen` (Generation)**, for one system. Let `m ≥ 1`, the `c_j ≠ 0` pairwise
non-proportional (A1), and `Y` with `c_j · Y ≠ 0` for all `j`. Then there are `q = 2m` vectors
`Z_0, …, Z_{2m-1} ∈ ℤ^t` (all `c_j · Z_k ≠ 0`) such that, cyclically, `δ(Y, Z_{k+1}) - δ(Y, Z_k)`
is `± e_j` for a single `j`, and every `j ∈ [m]` occurs. The paper's proof takes integer points
of the `2m` sectors cut out by the lines `c_j^⊥ ∩ Π` in a rational 2-plane `Π`; here `Π` comes
from `exists_plane` (a nonvanishing polynomial in place of the Grassmannian density argument) and
the sectors are walked along the line `2P u + x v` and its negative. The bound
`|Z_k| ≤ C(C₀, t, m)` is `lemma_gen_bounded`. -/
theorem lemma_gen {m : ℕ} (hm : 1 ≤ m) (c : Fin m → Fin t → ℤ) (hc : ∀ j, c j ≠ 0)
    (hA1 : ∀ i j, i ≠ j → NonProp (c i) (c j)) (Y : Fin t → ℕ) (hY : ∀ j, dotZ (c j) Y ≠ 0) :
    ∃ Z : ℕ → Fin t → ℤ, (∀ k < 2 * m, ∀ j, dotZZ (c j) (Z k) ≠ 0) ∧
      (∀ k < 2 * m, ∃ j,
        (deltaT (dotZ (c j) Y) (dotZZ (c j) (Z ((k + 1) % (2 * m)))) -
            deltaT (dotZ (c j) Y) (dotZZ (c j) (Z k)) = 1 ∨
          deltaT (dotZ (c j) Y) (dotZZ (c j) (Z ((k + 1) % (2 * m)))) -
            deltaT (dotZ (c j) Y) (dotZZ (c j) (Z k)) = -1) ∧
        ∀ j', j' ≠ j → deltaT (dotZ (c j') Y) (dotZZ (c j') (Z ((k + 1) % (2 * m)))) =
          deltaT (dotZ (c j') Y) (dotZZ (c j') (Z k))) ∧
      ∀ j, ∃ k < 2 * m, deltaT (dotZ (c j) Y) (dotZZ (c j) (Z ((k + 1) % (2 * m)))) ≠
        deltaT (dotZ (c j) Y) (dotZZ (c j) (Z k)) := by
  classical
  obtain ⟨u, v, hv, hmin⟩ := exists_plane c hc hA1
  set a : Fin m → ℤ := fun j => dotZZ (c j) u
  set b : Fin m → ℤ := fun j => dotZZ (c j) v
  set P : ℤ := ∏ j, b j
  have hP : P ≠ 0 := prod_ne_zero_iff.2 fun j _ => hv j
  set ρ : Fin m → ℤ := fun j => -a j * ∏ i ∈ univ.erase j, b i
  have hρb : ∀ j, b j * ρ j = -a j * P := by
    intro j; simp only [ρ, P]; rw [← mul_prod_erase univ b (mem_univ j)]; ring
  have hρinj : ∀ i j, ρ i = ρ j → i = j := by
    intro i j heq
    by_contra hij
    apply hmin i j hij
    have h : P * (a i * b j - a j * b i) = 0 := by
      linear_combination (b j) * hρb i - (b i) * hρb j - (b i * b j) * heq
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hP
    · exact h
  -- ranks
  set ι : Fin m → ℕ := fun j => (univ.filter (fun i => ρ i < ρ j)).card
  have hιlt : ∀ i j, ρ i < ρ j → ι i < ι j := by
    intro i j h
    apply card_lt_card
    refine ⟨fun x hx => ?_, fun hsub => ?_⟩
    · simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans h⟩
    · have := hsub (mem_filter.2 ⟨mem_univ i, h⟩); simp at this
  have hιiff : ∀ i j, ι i < ι j ↔ ρ i < ρ j := by
    intro i j
    refine ⟨fun h => ?_, hιlt i j⟩
    rcases lt_trichotomy (ρ i) (ρ j) with h' | h' | h'
    · exact h'
    · rw [hρinj i j h'] at h; omega
    · have := hιlt j i h'; omega
  have hιm : ∀ j, ι j < m := by
    intro j
    have : (univ.filter (fun i => ρ i < ρ j)).card < (univ : Finset (Fin m)).card :=
      card_lt_card (filter_ssubset.2 ⟨j, mem_univ _, lt_irrefl _⟩)
    simpa using this
  have hιinj : ∀ i j, ι i = ι j → i = j := by
    intro i j h
    rcases lt_trichotomy (ρ i) (ρ j) with h' | h' | h'
    · have := hιlt i j h'; omega
    · exact hρinj i j h'
    · have := hιlt j i h'; omega
  have hsurj : ∀ k, k < m → ∃ j, ι j = k := by
    intro k hk
    have himg : univ.image ι = range m := by
      apply eq_of_subset_of_card_le
      · intro x hx; simp only [mem_image] at hx; obtain ⟨j, _, rfl⟩ := hx; exact mem_range.2 (hιm j)
      · rw [card_range, card_image_of_injective _ (fun i j h => hιinj i j h)]; simp
    have : k ∈ univ.image ι := by rw [himg]; exact mem_range.2 hk
    simpa using this
  choose J hJ using hsurj
  set xpt : ℕ → ℤ := fun k => if hk : k < m then 2 * ρ (J k hk) - 1
    else 2 * ρ (J (m - 1) (by omega)) + 1
  have hx : ∀ k ≤ m, ∀ j, (0 < xpt k - 2 * ρ j ↔ ι j < k) ∧ xpt k - 2 * ρ j ≠ 0 := by
    intro k hk j
    by_cases hkm : k < m
    · simp only [xpt, dif_pos hkm]
      have := hιiff j (J k hkm); rw [hJ] at this
      constructor
      · rw [this]; omega
      · omega
    · simp only [xpt, dif_neg hkm]
      have hle : ρ j ≤ ρ (J (m - 1) (by omega)) := by
        by_contra hc'
        have := hιlt _ _ (lt_of_not_ge hc'); rw [hJ] at this; have := hιm j; omega
      constructor
      · constructor
        · intro _; have := hιm j; omega
        · intro _; omega
      · omega
  set Zb : ℕ → Fin t → ℤ := fun k e => 2 * P * u e + xpt k * v e
  have hZb : ∀ k j, dotZZ (c j) (Zb k) = b j * (xpt k - 2 * ρ j) := by
    intro k j
    have h1 : dotZZ (c j) (Zb k) = 2 * P * a j + xpt k * b j := by
      simp only [dotZZ, Zb, a, b, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro e _; ring
    rw [h1]; linear_combination 2 * hρb j
  set Z : ℕ → Fin t → ℤ := fun k => if k ≤ m then Zb k else fun e => -Zb (k - m) e
  have hZ : ∀ k j, dotZZ (c j) (Z k) =
      if k ≤ m then b j * (xpt k - 2 * ρ j) else b j * (-(xpt (k - m) - 2 * ρ j)) := by
    intro k j
    by_cases hk : k ≤ m
    · simp only [Z, if_pos hk, hZb]
    · simp only [Z, if_neg hk]
      have : dotZZ (c j) (fun e => -Zb (k - m) e) = -dotZZ (c j) (Zb (k - m)) := by
        simp [dotZZ]
      rw [this, hZb]; ring
  have hpos : ∀ k < 2 * m, ∀ j, dotZZ (c j) (Z k) ≠ 0 ∧ (0 < dotZZ (c j) (Z k) ↔
      (0 < b j ↔ (if k ≤ m then ι j < k else ¬ ι j < k - m))) := by
    intro k hk j
    rw [hZ]
    by_cases hkm : k ≤ m
    · simp only [if_pos hkm]
      obtain ⟨h1, h2⟩ := hx k hkm j
      exact ⟨mul_ne_zero (hv j) h2, by rw [pos_mul_iff (hv j) h2, h1]⟩
    · simp only [if_neg hkm]
      obtain ⟨h1, h2⟩ := hx (k - m) (by omega) j
      refine ⟨mul_ne_zero (hv j) (neg_ne_zero.2 h2), ?_⟩
      rw [pos_mul_iff (hv j) (neg_ne_zero.2 h2),
        show (0 < -(xpt (k - m) - 2 * ρ j) ↔ ¬ 0 < xpt (k - m) - 2 * ρ j) by omega, h1]
  have hnz : ∀ k < 2 * m, ∀ j, dotZZ (c j) (Z k) ≠ 0 := fun k hk j => (hpos k hk j).1
  -- the flips
  have hflip : ∀ k < 2 * m, ∀ j, (0 < dotZZ (c j) (Z k) ↔
      0 < dotZZ (c j) (Z ((k + 1) % (2 * m)))) ↔ ι j ≠ k % m := by
    intro k hk j
    have hnext : (k + 1) % (2 * m) < 2 * m := Nat.mod_lt _ (by omega)
    rw [(hpos k hk j).2, (hpos _ hnext j).2, ← cycle_flip hm hk (hιm j)]
    tauto
  refine ⟨Z, hnz, fun k hk => ?_, fun j => ?_⟩
  · have hnext : (k + 1) % (2 * m) < 2 * m := Nat.mod_lt _ (by omega)
    obtain ⟨j₀, hj₀⟩ := (⟨J (k % m) (Nat.mod_lt _ (by omega)), hJ _ _⟩ : ∃ j, ι j = k % m)
    refine ⟨j₀, deltaT_flip (hY j₀) (hnz _ hk _) (hnz _ hnext _) (fun h => ?_), fun j' hj' => ?_⟩
    · exact ((hflip k hk j₀).1 h) hj₀
    · apply (deltaT_same (hnz _ hk _) (hnz _ hnext _) _).symm
      rw [hflip k hk j']
      intro h; exact hj' (hιinj _ _ (h.trans hj₀.symm))
  · have hk : ι j < 2 * m := by have := hιm j; omega
    have hnext : (ι j + 1) % (2 * m) < 2 * m := Nat.mod_lt _ (by omega)
    refine ⟨ι j, hk, fun h => ?_⟩
    have hs : ¬ (0 < dotZZ (c j) (Z (ι j)) ↔ 0 < dotZZ (c j) (Z ((ι j + 1) % (2 * m)))) := by
      rw [hflip _ hk j, Nat.mod_eq_of_lt (hιm j)]; simp
    rcases deltaT_flip (hY j) (hnz _ hk _) (hnz _ hnext _) hs with h' | h' <;> omega

/-- The hypotheses of `lemma_gen` for a system `c` and a vector `Y`. -/
def GenHyp {m : ℕ} (c : Fin m → Fin t → ℤ) (Y : Fin t → ℕ) : Prop :=
  (∀ j, c j ≠ 0) ∧ (∀ i j, i ≠ j → NonProp (c i) (c j)) ∧ ∀ j, dotZ (c j) Y ≠ 0

/-- The conclusion of `lemma_gen` for `Z`. -/
def GenConcl {m : ℕ} (c : Fin m → Fin t → ℤ) (Y : Fin t → ℕ) (Z : ℕ → Fin t → ℤ) : Prop :=
  (∀ k < 2 * m, ∀ j, dotZZ (c j) (Z k) ≠ 0) ∧
    (∀ k < 2 * m, ∃ j,
      (deltaT (dotZ (c j) Y) (dotZZ (c j) (Z ((k + 1) % (2 * m)))) -
          deltaT (dotZ (c j) Y) (dotZZ (c j) (Z k)) = 1 ∨
        deltaT (dotZ (c j) Y) (dotZZ (c j) (Z ((k + 1) % (2 * m)))) -
          deltaT (dotZ (c j) Y) (dotZZ (c j) (Z k)) = -1) ∧
      ∀ j', j' ≠ j → deltaT (dotZ (c j') Y) (dotZZ (c j') (Z ((k + 1) % (2 * m)))) =
        deltaT (dotZ (c j') Y) (dotZZ (c j') (Z k))) ∧
    ∀ j, ∃ k < 2 * m, deltaT (dotZ (c j) Y) (dotZZ (c j) (Z ((k + 1) % (2 * m)))) ≠
      deltaT (dotZ (c j) Y) (dotZZ (c j) (Z k))

/-- **Lemma `lem:gen` with the bound `|Z_i| ≤ C(C₀, t, m)`**: one constant `C` serves every
system `c` with entries `|c_{j,e}| ≤ C₀` satisfying (A1) and every `Y ∈ {0, …, m + 1}^t` with
`c_j · Y ≠ 0` (the paper's "finitely many systems" argument). -/
theorem lemma_gen_bounded (m C₀ : ℕ) (hm : 1 ≤ m) : ∃ C : ℕ, ∀ (c : Fin m → Fin t → ℤ)
    (Y : Fin t → ℕ), (∀ j e, |c j e| ≤ C₀) → (∀ e, Y e ≤ m + 1) → GenHyp c Y →
    ∃ Z : ℕ → Fin t → ℤ, GenConcl c Y Z ∧ ∀ k < 2 * m, ∀ e, |Z k e| ≤ C := by
  classical
  have hgen : ∀ (c : Fin m → Fin t → ℤ) (Y : Fin t → ℕ), GenHyp c Y →
      ∃ Z : ℕ → Fin t → ℤ, GenConcl c Y Z := fun c Y h =>
    lemma_gen hm c h.1 h.2.1 Y h.2.2
  let S : Finset (Fin m → Fin t → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Icc (-(C₀ : ℤ)) C₀
  let T : Finset (Fin t → ℕ) := Fintype.piFinset fun _ => range (m + 2)
  let B : (Fin m → Fin t → ℤ) × (Fin t → ℕ) → ℕ := fun p =>
    if h : GenHyp p.1 p.2 then
      (range (2 * m) ×ˢ (univ : Finset (Fin t))).sup
        (fun q => (Classical.choose (hgen p.1 p.2 h) q.1 q.2).natAbs)
    else 0
  refine ⟨(S ×ˢ T).sup B, fun c Y hc hY h => ⟨Classical.choose (hgen c Y h),
    Classical.choose_spec (hgen c Y h), fun k hk e => ?_⟩⟩
  have hmem : (c, Y) ∈ S ×ˢ T := by
    simp only [S, T, mem_product, Fintype.mem_piFinset, mem_Icc, mem_range]
    refine ⟨fun j e => abs_le.1 (hc j e), fun e => by have := hY e; omega⟩
  have h1 : B (c, Y) ≤ (S ×ˢ T).sup B := le_sup hmem
  have h2 : (Classical.choose (hgen c Y h) k e).natAbs ≤ B (c, Y) := by
    simp only [B, dif_pos h]
    have hq : ((k, e) : ℕ × Fin t) ∈ range (2 * m) ×ˢ (univ : Finset (Fin t)) :=
      mem_product.2 ⟨mem_range.2 hk, mem_univ e⟩
    exact le_sup (f := fun q : ℕ × Fin t => (Classical.choose (hgen c Y h) q.1 q.2).natAbs) hq
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h2.trans h1

/-! ### Lemma `lem:V`: the arithmetic of the first paragraph -/

/-- **Lemma `lem:V`, Cramer's rule**: if `Δ = c_{i,e} c_{j,e'} - c_{i,e'} c_{j,e}` is a `2 × 2`
minor of the matrix with rows `c_i, c_j`, the image of `x ↦ (c_i · x, c_j · x)` on `ℤ^t`
contains `Δ ℤ²`. -/
theorem cramer_image (ci cj : Fin t → ℤ) (e e' : Fin t) (y₁ y₂ : ℤ) :
    ∃ x : Fin t → ℤ,
      dotZZ ci x = (ci e * cj e' - ci e' * cj e) * y₁ ∧
      dotZZ cj x = (ci e * cj e' - ci e' * cj e) * y₂ := by
  set A := cj e' * y₁ - ci e' * y₂
  set B := -(cj e * y₁) + ci e * y₂
  refine ⟨fun f => (if f = e then A else 0) + (if f = e' then B else 0), ?_, ?_⟩ <;>
  · simp only [dotZZ, mul_add, sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      mem_univ, ↓reduceIte]
    simp only [A, B]; ring

/-- `|Δ| ≤ 2 C₀²` for a `2 × 2` minor of vectors with entries at most `C₀`. -/
theorem abs_minor_le {ci cj : Fin t → ℤ} {C₀ : ℕ} (hi : ∀ e, |ci e| ≤ C₀) (hj : ∀ e, |cj e| ≤ C₀)
    (e e' : Fin t) : |ci e * cj e' - ci e' * cj e| ≤ 2 * (C₀ : ℤ) ^ 2 := by
  have h1 : |ci e * cj e'| ≤ (C₀ : ℤ) * C₀ := by
    rw [abs_mul]; exact mul_le_mul (hi e) (hj e') (abs_nonneg _) (by positivity)
  have h2 : |ci e' * cj e| ≤ (C₀ : ℤ) * C₀ := by
    rw [abs_mul]; exact mul_le_mul (hi e') (hj e) (abs_nonneg _) (by positivity)
  calc _ ≤ |ci e * cj e'| + |ci e' * cj e| := abs_sub _ _
    _ ≤ _ := by nlinarith

/-- **Lemma `lem:V`, the `2`-adic valuation**: if `W = 2 o` with `o` odd (`2 ∥ W`) and
`0 < |Δ| ≤ 2 C₀²`, every power `2^w` dividing `W Δ` is at most `4 C₀² = 2^{v_*}`
(`v_* = 2 + 2 log₂ C₀`); i.e. `v₂(W Δ) = 1 + v₂(Δ) ≤ v_*`. -/
theorem two_adic_WDelta {W o Δ : ℤ} {C₀ : ℕ} (hW : W = 2 * o) (ho : Odd o) (hΔ : Δ ≠ 0)
    (hΔC : |Δ| ≤ 2 * (C₀ : ℤ) ^ 2) {w : ℕ} (hw : (2 : ℤ) ^ w ∣ W * Δ) :
    (2 : ℤ) ^ w ≤ 4 * (C₀ : ℤ) ^ 2 := by
  have hcop : IsCoprime ((2 : ℤ) ^ w) o := by
    apply IsCoprime.pow_left
    obtain ⟨k, rfl⟩ := ho
    exact ⟨-k, 1, by ring⟩
  have h2 : (2 : ℤ) ^ w ∣ 2 * Δ := by
    rw [hW, show 2 * o * Δ = o * (2 * Δ) by ring] at hw
    exact hcop.dvd_of_dvd_mul_left hw
  have h3 : (2 : ℤ) ^ w ≤ |2 * Δ| :=
    Int.le_of_dvd (abs_pos.2 (mul_ne_zero two_ne_zero hΔ)) ((dvd_abs _ _).2 h2)
  rw [abs_mul] at h3
  norm_num at h3
  linarith

end D6Phase1
end DigitSums
#print axioms DigitSums.D6Phase1.dpieces_count
#print axioms DigitSums.D6Phase1.dpieces_level_le_two
#print axioms DigitSums.D6Phase1.shortPart_card
#print axioms DigitSums.D6Phase1.bpiece_low_digits_bij
#print axioms DigitSums.D6Phase1.bpiece_form
#print axioms DigitSums.D6Phase1.bpiece_beta_digits
#print axioms DigitSums.D6Phase1.bpiece_window
#print axioms DigitSums.D6Phase1.exists_L1
#print axioms DigitSums.D6Phase1.mem_boxCirc
#print axioms DigitSums.D6Phase1.boxCirc_subset
#print axioms DigitSums.D6Phase1.card_box_sdiff_boxCirc
#print axioms DigitSums.D6Phase1.boxCirc_decomp
#print axioms DigitSums.D6Phase1.boxCirc_side
#print axioms DigitSums.D6Phase1.swap_slot
#print axioms DigitSums.D6Phase1.swap_digit_sum
#print axioms DigitSums.D6Phase1.swapXY_spec
#print axioms DigitSums.D6Phase1.swapXY_sub_good
#print axioms DigitSums.D6Phase1.exists_plane
#print axioms DigitSums.D6Phase1.lemma_gen
#print axioms DigitSums.D6Phase1.lemma_gen_bounded
#print axioms DigitSums.D6Phase1.cramer_image
#print axioms DigitSums.D6Phase1.two_adic_WDelta
