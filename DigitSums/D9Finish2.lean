import DigitSums.D9Finish

/-!
# D9: the bead lemma, class (R) of the Balance Law, and further statements (work package W7b-2)

Paper: `papers/D9-carries/carries_every_base.tex`.

Imports (not edited): `DigitSums.D9Finish` and, through it, `DigitSums.D9Complete`,
`DigitSums.D9Structure`, `DigitSums.D9Balance`.

* `lem:e26-bead`: `bead_lemma` (general form over a finite set of positions `B ⊆ ℕ`) and
  `bead_lemma_paper` (positions `{0, …, N-1}`).
* `thm:e26-balance`, class (R): `balance_law_R`, `balance_law_R_paper` (via `NU_eq`).
* `prop:dichotomy`, "In particular": `log_h_bound`, `dichotomy_particular`.
* `lem:e26-kbv` (form with admissible pairs): `kbv`.
-/

namespace DigitSums
namespace D9Finish2

open DigitSums.D9 Finset
open Classical

/-! ## Colourings of a finite set of positions -/

/-- The sign `c_b = +1` if `b ∈ R` (red) and `-1` otherwise (blue). -/
def sgn (R : Finset ℕ) (b : ℕ) : ℤ := if b ∈ R then 1 else -1

/-- Partial sums `S_t = ∑_{b ∈ B, b < t} c_b`. -/
def PS (B R : Finset ℕ) (t : ℕ) : ℤ := ∑ b ∈ B.filter (· < t), sgn R b

/-- The colouring `R` is constant on the positions of `B` in `[p, q)`. -/
def Const (B R : Finset ℕ) (p q : ℕ) : Prop :=
  (∀ b ∈ B, p ≤ b → b < q → b ∈ R) ∨ (∀ b ∈ B, p ≤ b → b < q → b ∉ R)

/-- Admissible: constant on no interval `[p, q)` of the family `J`. -/
def Adm (B : Finset ℕ) (J : Set (ℕ × ℕ)) (R : Finset ℕ) : Prop := ∀ I ∈ J, ¬ Const B R I.1 I.2

/-- `A(D)`: the number of admissible colourings `R ⊆ B` with `∑ c_b = 2|R| - |B| = D`. -/
noncomputable def Acnt (B : Finset ℕ) (J : Set (ℕ × ℕ)) (D : ℤ) : ℕ :=
  (B.powerset.filter (fun R => Adm B J R ∧ 2 * (R.card : ℤ) - B.card = D)).card

/-- `c^{(t)}`: keep the colours below `t`, change those at or above `t`. -/
def flipAt (B R : Finset ℕ) (t : ℕ) : Finset ℕ := R.filter (· < t) ∪ (B \ R).filter (t ≤ ·)

/-- A bound above all positions. -/
def top (B : Finset ℕ) : ℕ := B.sup id + 1

theorem lt_top {B : Finset ℕ} {b : ℕ} (hb : b ∈ B) : b < top B := by
  have := Finset.le_sup (f := id) hb
  simp only [id] at this
  unfold top; omega

theorem mem_flipAt {B R : Finset ℕ} (_hR : R ⊆ B) {t b : ℕ} (hb : b ∈ B) :
    b ∈ flipAt B R t ↔ (b < t ∧ b ∈ R) ∨ (t ≤ b ∧ b ∉ R) := by
  simp only [flipAt, mem_union, mem_filter, mem_sdiff]
  tauto

theorem flipAt_sub (B R : Finset ℕ) (t : ℕ) (hR : R ⊆ B) : flipAt B R t ⊆ B := by
  intro b hb
  simp only [flipAt, mem_union, mem_filter, mem_sdiff] at hb
  rcases hb with ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩
  · exact hR h
  · exact h

theorem flipAt_flipAt {B R : Finset ℕ} (hR : R ⊆ B) (t : ℕ) : flipAt B (flipAt B R t) t = R := by
  ext b
  by_cases hb : b ∈ B
  · rw [mem_flipAt (flipAt_sub B R t hR) hb, mem_flipAt hR hb]
    by_cases h : b < t
    · simp only [h, true_and, not_le.mpr h, false_and, or_false]
    · simp only [h, false_and, false_or, not_lt.mp h, true_and, not_not]
  · constructor
    · intro h; exact absurd (flipAt_sub B _ t (flipAt_sub B R t hR) h) hb
    · intro h; exact absurd (hR h) hb

theorem PS_zero (B R : Finset ℕ) : PS B R 0 = 0 := by simp [PS]

theorem PS_step (B R : Finset ℕ) (t : ℕ) :
    PS B R (t + 1) = PS B R t + (if t ∈ B then sgn R t else 0) := by
  unfold PS
  by_cases ht : t ∈ B
  · have : B.filter (· < t + 1) = insert t (B.filter (· < t)) := by
      ext b; simp only [mem_filter, mem_insert]; constructor
      · rintro ⟨h1, h2⟩; by_cases h : b = t
        · left; exact h
        · right; exact ⟨h1, by omega⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨ht, by omega⟩
        · exact ⟨h1, by omega⟩
    rw [this, sum_insert (by simp), ite_eq_left ht]; ring
  · have : B.filter (· < t + 1) = B.filter (· < t) := by
      ext b; simp only [mem_filter]; constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
        rcases Nat.lt_or_ge b t with h | h
        · exact h
        · exfalso; exact ht (show b = t by omega ▸ h1)
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    rw [this, ite_eq_right ht, add_zero]

theorem PS_total {B R : Finset ℕ} (hR : R ⊆ B) {T : ℕ} (hT : ∀ b ∈ B, b < T) :
    PS B R T = 2 * (R.card : ℤ) - B.card := by
  unfold PS sgn
  rw [show B.filter (· < T) = B from filter_true_of_mem hT, sum_ite, sum_const, sum_const,
    filter_mem_eq_inter, inter_eq_right.mpr hR]
  have hf : B.filter (fun b => b ∉ R) = B \ R := by ext b; simp
  have h := card_sdiff_add_card_eq_card hR
  rw [hf, nsmul_eq_mul, nsmul_eq_mul]
  have : ((B \ R).card : ℤ) = B.card - R.card := by omega
  rw [this]; ring

theorem PS_diff (B R : Finset ℕ) {u t : ℕ} (hut : u ≤ t) :
    PS B R t = PS B R u + ∑ b ∈ B.filter (fun b => u ≤ b ∧ b < t), sgn R b := by
  unfold PS
  have hdisj : Disjoint (B.filter (· < u)) (B.filter (fun b => u ≤ b ∧ b < t)) := by
    rw [disjoint_filter]; intro b _ h1 h2; omega
  rw [← sum_union hdisj]
  congr 1
  ext b; simp only [mem_filter, mem_union]
  by_cases hb : b ∈ B
  · simp only [hb, true_and]; omega
  · simp only [hb, false_and, or_self]

theorem PS_flip_le {B R : Finset ℕ} (hR : R ⊆ B) {s t : ℕ} (hst : s ≤ t) :
    PS B (flipAt B R t) s = PS B R s := by
  unfold PS sgn
  refine sum_congr rfl fun b hb => ?_
  rw [mem_filter] at hb
  have := mem_flipAt (t := t) hR hb.1
  by_cases h : b ∈ R
  · rw [ite_eq_left h, ite_eq_left (this.2 (Or.inl ⟨by omega, h⟩))]
  · have h3 : b ∉ flipAt B R t := by
      intro h'
      rcases this.1 h' with ⟨-, h''⟩ | ⟨h'', -⟩
      · exact h h''
      · omega
    rw [ite_eq_right h, ite_eq_right h3]

theorem PS_flip_total {B R : Finset ℕ} (hR : R ⊆ B) {t T : ℕ} (htT : t ≤ T) : PS B (flipAt B R t) T = 2 * PS B R t - PS B R T := by
  rw [PS_diff B (flipAt B R t) htT, PS_diff B R htT, PS_flip_le hR le_rfl]
  have : ∑ b ∈ B.filter (fun b => t ≤ b ∧ b < T), sgn (flipAt B R t) b =
      -∑ b ∈ B.filter (fun b => t ≤ b ∧ b < T), sgn R b := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun b hb => ?_
    rw [mem_filter] at hb
    have := mem_flipAt (t := t) hR hb.1
    unfold sgn
    by_cases h : b ∈ R
    · have h3 : b ∉ flipAt B R t := by
        intro h'
        rcases this.1 h' with ⟨h'', -⟩ | ⟨-, h''⟩
        · omega
        · exact h'' h
      rw [ite_eq_left h, ite_eq_right h3]
    · rw [ite_eq_right h, ite_eq_left (this.2 (Or.inr ⟨hb.2.1, h⟩))]; ring
  rw [this]; ring

/-- If all positions of `B` in `[p, q)` lie below `t`, or all lie at or above `t`, then
`c^{(t)}` is constant there iff `c` is. -/
theorem const_flip {B R : Finset ℕ} (hR : R ⊆ B) {t p q : ℕ}
    (h : (∀ b ∈ B, p ≤ b → b < q → b < t) ∨ (∀ b ∈ B, p ≤ b → b < q → t ≤ b)) :
    Const B (flipAt B R t) p q ↔ Const B R p q := by
  unfold Const
  rcases h with h | h
  · constructor
    · rintro (h1 | h1)
      · left; intro b hb hp hq
        rcases (mem_flipAt hR hb).1 (h1 b hb hp hq) with ⟨-, h2⟩ | ⟨h2, -⟩
        · exact h2
        · have := h b hb hp hq; omega
      · right; intro b hb hp hq h2
        exact h1 b hb hp hq ((mem_flipAt hR hb).2 (Or.inl ⟨h b hb hp hq, h2⟩))
    · rintro (h1 | h1)
      · left; intro b hb hp hq
        exact (mem_flipAt hR hb).2 (Or.inl ⟨h b hb hp hq, h1 b hb hp hq⟩)
      · right; intro b hb hp hq h2
        rcases (mem_flipAt hR hb).1 h2 with ⟨-, h3⟩ | ⟨h3, -⟩
        · exact h1 b hb hp hq h3
        · have := h b hb hp hq; omega
  · constructor
    · rintro (h1 | h1)
      · right; intro b hb hp hq h2
        rcases (mem_flipAt hR hb).1 (h1 b hb hp hq) with ⟨h3, -⟩ | ⟨-, h3⟩
        · have := h b hb hp hq; omega
        · exact h3 h2
      · left; intro b hb hp hq
        by_contra h2
        exact h1 b hb hp hq ((mem_flipAt hR hb).2 (Or.inr ⟨h b hb hp hq, h2⟩))
    · rintro (h1 | h1)
      · right; intro b hb hp hq h2
        rcases (mem_flipAt hR hb).1 h2 with ⟨h3, -⟩ | ⟨-, h3⟩
        · have := h b hb hp hq; omega
        · exact h3 (h1 b hb hp hq)
      · left; intro b hb hp hq
        exact (mem_flipAt hR hb).2 (Or.inr ⟨h b hb hp hq, h1 b hb hp hq⟩)

/-! ## Lemma `lem:e26-bead` -/

/-- `t` is a safe visit of `R` at level `ℓ`: `S_t = ℓ` and `c^{(t)}` is admissible. -/
def Safe (B : Finset ℕ) (J : Set (ℕ × ℕ)) (ℓ : ℤ) (R : Finset ℕ) (t : ℕ) : Prop :=
  t ≤ top B ∧ PS B R t = ℓ ∧ Adm B J (flipAt B R t)

theorem PS_gap (B R : Finset ℕ) {t s : ℕ} (hts : t ≤ s) (h : ∀ x ∈ B, t ≤ x → x < s → False) :
    PS B R s = PS B R t := by
  rw [PS_diff B R hts, filter_eq_empty_iff.mpr (fun x hx hx' => h x hx hx'.1 hx'.2), sum_empty,
    add_zero]

/-- A safe visit exists (the step `u + 1` after the last `u` with `S_u = ℓ - 1`). -/
theorem exists_safe {B R : Finset ℕ} (hR : R ⊆ B) {J : Set (ℕ × ℕ)} (hadm : Adm B J R)
    {D : ℤ} (hD : 0 ≤ D) (hsum : 2 * (R.card : ℤ) - B.card = D + 2) :
    ∃ t, Safe B J (D + 1) R t := by
  set T := top B
  have hPT : PS B R T = D + 2 := by rw [PS_total hR (fun b hb => lt_top hb)]; exact hsum
  set u := Nat.findGreatest (fun s => PS B R s ≤ D) T with hudef
  have hu : PS B R u ≤ D :=
    Nat.findGreatest_spec (P := fun s => PS B R s ≤ D) (Nat.zero_le T) (by simp [PS_zero, hD])
  have huT : u ≤ T := Nat.findGreatest_le T
  have hgt : ∀ s, u < s → s ≤ T → D < PS B R s := fun s h1 h2 => by
    have := Nat.findGreatest_is_greatest (P := fun s => PS B R s ≤ D) h1 h2
    simp only [not_le] at this; exact this
  have huT' : u < T := by
    rcases Nat.lt_or_ge u T with h | h
    · exact h
    · have : u = T := by omega
      rw [this, hPT] at hu; omega
  have h1 := hgt (u + 1) (by omega) (by omega)
  rw [PS_step] at h1
  have huB : u ∈ B := by
    by_contra h; rw [ite_eq_right h] at h1; omega
  rw [ite_eq_left huB] at h1
  have huR : u ∈ R := by
    by_contra h; unfold sgn at h1; rw [ite_eq_right h] at h1; omega
  have hsg : sgn R u = 1 := by unfold sgn; rw [ite_eq_left huR]
  rw [hsg] at h1
  have hPu1 : PS B R (u + 1) = D + 1 := by rw [PS_step, ite_eq_left huB, hsg]; omega
  refine ⟨u + 1, by omega, hPu1, ?_⟩
  rintro ⟨p, q⟩ hI hc
  by_cases hlow : ∀ b ∈ B, p ≤ b → b < q → b < u + 1
  · exact hadm _ hI ((const_flip hR (Or.inl hlow)).1 hc)
  by_cases hhigh : ∀ b ∈ B, p ≤ b → b < q → u + 1 ≤ b
  · exact hadm _ hI ((const_flip hR (Or.inr hhigh)).1 hc)
  push Not at hlow hhigh
  obtain ⟨b1, hb1B, hb1p, hb1q, hb1u⟩ := hlow
  obtain ⟨b0, hb0B, hb0p, hb0q, hb0u⟩ := hhigh
  have hex : ∃ b, b ∈ B ∧ u + 1 ≤ b := ⟨b1, hb1B, hb1u⟩
  obtain ⟨hbB, hbu⟩ := Nat.find_spec hex
  have hbb1 : Nat.find hex ≤ b1 := Nat.find_min' hex ⟨hb1B, hb1u⟩
  set b := Nat.find hex
  have hgap : PS B R b = PS B R (u + 1) :=
    PS_gap B R hbu (fun x hx h1 h2 => Nat.find_min hex h2 ⟨hx, h1⟩)
  have hb2 := hgt (b + 1) (by omega) (by have := lt_top hbB; omega)
  rw [PS_step, ite_eq_left hbB, hgap, hPu1] at hb2
  have hbR : b ∈ R := by
    by_contra h; unfold sgn at hb2; rw [ite_eq_right h] at hb2; omega
  rcases hc with hc | hc
  · have := (mem_flipAt hR hbB).1 (hc b hbB (by omega) (by omega))
    rcases this with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · exact h hbR
  · exact hc u huB (by omega) (by omega) ((mem_flipAt hR huB).2 (Or.inl ⟨by omega, huR⟩))

theorem const_congr {B R R' : Finset ℕ} {p q : ℕ}
    (h : ∀ b ∈ B, p ≤ b → b < q → (b ∈ R ↔ b ∈ R')) : Const B R p q → Const B R' p q := by
  rintro (h1 | h1)
  · left; intro b hb hp hq; exact (h b hb hp hq).1 (h1 b hb hp hq)
  · right; intro b hb hp hq h2; exact h1 b hb hp hq ((h b hb hp hq).2 h2)

/-- The first safe visit `t₀` of `R` is also the first safe visit of `c' = c^{(t₀)}` (with `c`
replaced by `c'` and the level unchanged): this is how `c` is recovered from `φ(c)`. -/
theorem first_safe {B R : Finset ℕ} (hR : R ⊆ B) {J : Set (ℕ × ℕ)} (hadm : Adm B J R) {ℓ : ℤ}
    (hex : ∃ t, Safe B J ℓ R t) :
    Safe B J ℓ (flipAt B R (Nat.find hex)) (Nat.find hex) ∧
    ∀ u < Nat.find hex, ¬ Safe B J ℓ (flipAt B R (Nat.find hex)) u := by
  obtain ⟨hT0, hP0, hA0⟩ := Nat.find_spec hex
  set t0 := Nat.find hex
  refine ⟨⟨hT0, by rw [PS_flip_le hR le_rfl]; exact hP0, by rw [flipAt_flipAt hR]; exact hadm⟩, ?_⟩
  rintro u hut ⟨huT, hPu, hAu⟩
  rw [PS_flip_le hR hut.le] at hPu
  have hns : ¬ Adm B J (flipAt B R u) := fun h => Nat.find_min hex hut ⟨huT, hPu, h⟩
  unfold Adm at hns
  push Not at hns
  obtain ⟨⟨p, q⟩, hI, hcI⟩ := hns
  have hnR := hadm _ hI
  simp only at hcI hnR
  have hlow : ¬ ∀ b ∈ B, p ≤ b → b < q → b < u := fun h =>
    hnR ((const_flip hR (Or.inl h)).1 hcI)
  have hhigh : ¬ ∀ b ∈ B, p ≤ b → b < q → u ≤ b := fun h =>
    hnR ((const_flip hR (Or.inr h)).1 hcI)
  push Not at hlow hhigh
  obtain ⟨b0, hb0B, hb0p, hb0q, hb0u⟩ := hhigh
  by_cases hall : ∀ b ∈ B, p ≤ b → b < q → b < t0
  · apply hAu _ hI
    refine const_congr (fun b hb hp hq => ?_) hcI
    have hbt := hall b hb hp hq
    rw [mem_flipAt (flipAt_sub B R t0 hR) hb, mem_flipAt (t := t0) hR hb,
      mem_flipAt (t := u) hR hb]
    have h1 : ¬ t0 ≤ b := by omega
    by_cases h2 : b < u
    · have h3 : ¬ u ≤ b := by omega
      tauto
    · have h3 : u ≤ b := by omega
      tauto
  · push Not at hall
    obtain ⟨b2, hb2B, hb2p, hb2q, hb2t⟩ := hall
    -- every position of `B` in `[u, t₀)` lies in `[p, q)`, so `c` is constant there
    have hin : ∀ b ∈ B, u ≤ b → b < t0 → p ≤ b ∧ b < q := fun b _ h1 h2 => ⟨by omega, by omega⟩
    have hempty : B.filter (fun b => u ≤ b ∧ b < t0) = ∅ := by
      have hd := PS_diff B R hut.le
      rw [hPu, hP0] at hd
      have hsum0 : ∑ b ∈ B.filter (fun b => u ≤ b ∧ b < t0), sgn R b = 0 := by linarith
      rcases hcI with hc | hc
      · have : ∀ b ∈ B.filter (fun b => u ≤ b ∧ b < t0), sgn R b = -1 := by
          intro b hb
          rw [mem_filter] at hb
          obtain ⟨hp, hq⟩ := hin b hb.1 hb.2.1 hb.2.2
          rcases (mem_flipAt hR hb.1).1 (hc b hb.1 hp hq) with ⟨h, -⟩ | ⟨-, h⟩
          · omega
          · unfold sgn; rw [ite_eq_right h]
        rw [sum_congr rfl this, sum_const, nsmul_eq_mul] at hsum0
        exact card_eq_zero.mp (by exact_mod_cast (by linarith : ((B.filter
          (fun b => u ≤ b ∧ b < t0)).card : ℤ) = 0))
      · have : ∀ b ∈ B.filter (fun b => u ≤ b ∧ b < t0), sgn R b = 1 := by
          intro b hb
          rw [mem_filter] at hb
          obtain ⟨hp, hq⟩ := hin b hb.1 hb.2.1 hb.2.2
          by_contra hne
          have hbR : b ∉ R := by
            intro h; unfold sgn at hne; rw [ite_eq_left h] at hne; exact hne rfl
          exact hc b hb.1 hp hq ((mem_flipAt hR hb.1).2 (Or.inr ⟨hb.2.1, hbR⟩))
        rw [sum_congr rfl this, sum_const, nsmul_eq_mul] at hsum0
        exact card_eq_zero.mp (by exact_mod_cast (by linarith : ((B.filter
          (fun b => u ≤ b ∧ b < t0)).card : ℤ) = 0))
    have hsame : flipAt B R u = flipAt B R t0 := by
      ext b
      by_cases hb : b ∈ B
      · rw [mem_flipAt hR hb, mem_flipAt hR hb]
        have : ¬ (u ≤ b ∧ b < t0) := fun h => by
          have : b ∈ B.filter (fun b => u ≤ b ∧ b < t0) := mem_filter.mpr ⟨hb, h⟩
          rw [hempty] at this; simp at this
        by_cases h1 : b < u
        · have h2 : b < t0 := by omega
          have h3 : ¬ u ≤ b := by omega
          have h4 : ¬ t0 ≤ b := by omega
          tauto
        · have h2 : ¬ b < t0 := by omega
          have h3 : u ≤ b := by omega
          have h4 : t0 ≤ b := by omega
          tauto
      · constructor
        · intro h; exact absurd (flipAt_sub B R u hR h) hb
        · intro h; exact absurd (flipAt_sub B R t0 hR h) hb
    rw [hsame] at hcI
    exact hA0 _ hI hcI

theorem const_compl {B R : Finset ℕ} {p q : ℕ} : Const B (B \ R) p q ↔ Const B R p q := by
  unfold Const
  constructor
  · rintro (h | h)
    · right; intro b hb hp hq hR; exact (mem_sdiff.mp (h b hb hp hq)).2 hR
    · left; intro b hb hp hq; by_contra hR; exact h b hb hp hq (mem_sdiff.mpr ⟨hb, hR⟩)
  · rintro (h | h)
    · right; intro b hb hp hq h'; exact (mem_sdiff.mp h').2 (h b hb hp hq)
    · left; intro b hb hp hq; exact mem_sdiff.mpr ⟨hb, h b hb hp hq⟩

/-- **Lemma `lem:e26-bead` (Bead lemma), general form.**

Paper: D9 §3, Lemma \ref{lem:e26-bead} (label lem:e26-bead).  Let `B ⊆ ℕ` be a finite set of
positions and `J` any family of intervals `[p, q)` of `ℕ`.  A colouring `R ⊆ B` (the positions with
`c = +1`) is admissible if `c` is constant on the positions of `B` in no interval of `J`.  Then
`A(D) = #{admissible R : 2|R| - |B| = D}` is peaked.  The paper's statement is the case
`B = {0, …, N-1}` (`bead_lemma_paper`); an empty interval in `J` makes every colouring
non-admissible, as in the paper. -/
theorem bead_lemma (B : Finset ℕ) (J : Set (ℕ × ℕ)) : Peaked (Acnt B J) := by
  constructor
  · intro D
    unfold Acnt
    refine card_bij' (fun R _ => B \ R) (fun R _ => B \ R) ?_ ?_ ?_ ?_
    · intro R hR
      simp only [mem_filter, mem_powerset] at hR ⊢
      obtain ⟨hRB, hA, hs⟩ := hR
      refine ⟨sdiff_subset, fun I hI h => hA I hI (const_compl.1 h), ?_⟩
      have := card_sdiff_add_card_eq_card hRB
      push_cast [← this]; linarith
    · intro R hR
      simp only [mem_filter, mem_powerset] at hR ⊢
      obtain ⟨hRB, hA, hs⟩ := hR
      refine ⟨sdiff_subset, fun I hI h => hA I hI (const_compl.1 h), ?_⟩
      have := card_sdiff_add_card_eq_card hRB
      push_cast [← this]; linarith
    · intro R hR
      simp only [mem_filter, mem_powerset] at hR
      exact Finset.sdiff_sdiff_eq_self hR.1
    · intro R hR
      simp only [mem_filter, mem_powerset] at hR
      exact Finset.sdiff_sdiff_eq_self hR.1
  · intro D hD
    unfold Acnt
    set φ : Finset ℕ → Finset ℕ := fun R =>
      if h : ∃ t, Safe B J (D + 1) R t then flipAt B R (Nat.find h) else R with hφ
    have hS2 : ∀ R ∈ B.powerset.filter (fun R => Adm B J R ∧ 2 * (R.card : ℤ) - B.card = D + 2),
        R ⊆ B ∧ Adm B J R ∧ ∃ h : (∃ t, Safe B J (D + 1) R t), φ R = flipAt B R (Nat.find h) := by
      intro R hR
      simp only [mem_filter, mem_powerset] at hR
      obtain ⟨hRB, hA, hs⟩ := hR
      have h := exists_safe hRB hA hD hs
      exact ⟨hRB, hA, h, by simp only [hφ, dite_eq_left h]⟩
    apply card_le_card_of_injOn φ
    · intro R hR
      obtain ⟨hRB, hA, h, hφR⟩ := hS2 R hR
      have hR' : R ∈ B.powerset.filter
          (fun R => Adm B J R ∧ 2 * (R.card : ℤ) - B.card = D + 2) := hR
      simp only [mem_filter, mem_powerset] at hR'
      obtain ⟨-, -, hs⟩ := hR'
      obtain ⟨hT0, hP0, hA0⟩ := Nat.find_spec h
      rw [hφR]
      show _ ∈ B.powerset.filter _
      simp only [mem_filter, mem_powerset]
      refine ⟨flipAt_sub B R _ hRB, hA0, ?_⟩
      have h1 := PS_flip_total hRB hT0
      rw [PS_total (flipAt_sub B R _ hRB) (fun b hb => lt_top hb),
        PS_total hRB (fun b hb => lt_top hb), hP0, hs] at h1
      linarith
    · intro R1 hR1 R2 hR2 heq
      obtain ⟨hRB1, hA1, h1, hφ1⟩ := hS2 R1 hR1
      obtain ⟨hRB2, hA2, h2, hφ2⟩ := hS2 R2 hR2
      have k1 := first_safe hRB1 hA1 h1
      have k2 := first_safe hRB2 hA2 h2
      rw [hφ1, hφ2] at heq
      rw [heq] at k1
      have ht : Nat.find h1 = Nat.find h2 := by
        rcases lt_trichotomy (Nat.find h1) (Nat.find h2) with h | h | h
        · exact absurd k1.1 (k2.2 _ h)
        · exact h
        · exact absurd k2.1 (heq ▸ k1.2 _ h)
      rw [← flipAt_flipAt hRB1 (Nat.find h1), ← flipAt_flipAt hRB2 (Nat.find h2), ← ht]
      rw [ht] at heq ⊢
      rw [heq]

/-- **Lemma `lem:e26-bead`, the paper's form.**

Paper: D9 §3, Lemma \ref{lem:e26-bead}.  Positions `{0, …, N-1}` (the paper's `{1, …, N}`
shifted by one), `c ∈ {±1}^N` encoded by `R = {i : c_i = +1}`, `c_1 + ⋯ + c_N = 2|R| - N`, and a
family `J` of intervals `[p, q)` (the paper's `[p+1, q]`). -/
theorem bead_lemma_paper (N : ℕ) (J : Set (ℕ × ℕ)) : Peaked (Acnt (range N) J) :=
  bead_lemma (range N) J

/-! ## Theorem `thm:e26-balance`, class (R) -/

/-- `x ∈ 𝓛` for class (R): the `0/1` sequence with support `X` is identically `1` on no interval
`[p, q)` of `𝓘`. -/
def InL (𝓘 : Set (ℕ × ℕ)) (X : Finset ℕ) : Prop := ∀ I ∈ 𝓘, ¬ ∀ i, I.1 ≤ i → i < I.2 → i ∈ X

/-- `val(x) = ∑_{i ∈ X} G_i`. -/
def val (G : ℕ → ℕ) (X : Finset ℕ) : ℕ := ∑ i ∈ X, G i

/-- `N(n; D)` for class (R), counting the pairs `(x, y) ∈ 𝓛²` supported in a finite set `U`.
(`NR` below takes `U = {0, …, n}`, which contains the support of every `x` with `val x ≤ n` when
`G` is strictly increasing with `G_0 ≥ 1`; see `support_bound`.) -/
noncomputable def NU (U : Finset ℕ) (G : ℕ → ℕ) (𝓘 : Set (ℕ × ℕ)) (n : ℕ) (D : ℤ) : ℕ :=
  ((U.powerset ×ˢ U.powerset).filter (fun XY => InL 𝓘 XY.1 ∧ InL 𝓘 XY.2 ∧
    val G XY.1 + val G XY.2 = n ∧ (XY.1.card : ℤ) - XY.2.card = D)).card

/-- The paper's `N(n; D)` for a digit system of class (R). -/
noncomputable def NR (G : ℕ → ℕ) (𝓘 : Set (ℕ × ℕ)) (n : ℕ) (D : ℤ) : ℕ := NU (range (n + 1)) G 𝓘 n D

/-- The intervals of `𝓘` on which `d = x + y` does not vanish (`d ≥ 1` exactly on `T ∪ B`). -/
def Jtb (𝓘 : Set (ℕ × ℕ)) (T B : Finset ℕ) : Set (ℕ × ℕ) :=
  {I | I ∈ 𝓘 ∧ ∀ i, I.1 ≤ i → i < I.2 → i ∈ T ∨ i ∈ B}

theorem support_bound {G : ℕ → ℕ} (hG : StrictMono G) (hG0 : 1 ≤ G 0) {X : Finset ℕ} {n : ℕ}
    (hX : val G X ≤ n) : X ⊆ range (n + 1) := by
  have key : ∀ m, m + 1 ≤ G m := by
    intro m
    induction m with
    | zero => simpa using hG0
    | succ j ih => have := hG (show j < j + 1 by omega); omega
  intro i hi
  have h1 := key i
  have h2 : G i ≤ val G X := single_le_sum (fun _ _ => Nat.zero_le _) hi
  rw [mem_range]; omega

/-- The colour constraint: for `X = T ∪ R`, `Y = T ∪ (B \ R)` with `R ⊆ B`, `T ∩ B = ∅`,
both `x, y ∈ 𝓛` iff `R` is admissible for the intervals of `𝓘` inside `T ∪ B`. -/
theorem inL_iff {𝓘 : Set (ℕ × ℕ)} {T B R : Finset ℕ} (hRB : R ⊆ B) (hTB : Disjoint T B) :
    (InL 𝓘 (T ∪ R) ∧ InL 𝓘 (T ∪ (B \ R))) ↔ Adm B (Jtb 𝓘 T B) R := by
  have hTB' : ∀ i, i ∈ T → i ∉ B := fun i h1 h2 => disjoint_left.mp hTB h1 h2
  constructor
  · rintro ⟨hX, hY⟩ ⟨p, q⟩ ⟨hI, hsub⟩ hc
    simp only at hsub
    rcases hc with hc | hc
    · apply hX _ hI
      intro i hp hq
      rcases hsub i hp hq with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (hc i h hp hq)
    · apply hY _ hI
      intro i hp hq
      rcases hsub i hp hq with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h, hc i h hp hq⟩)
  · intro hA
    constructor
    · intro I hI hall
      by_cases hsub : ∀ i, I.1 ≤ i → i < I.2 → i ∈ T ∨ i ∈ B
      · apply hA I ⟨hI, hsub⟩
        left; intro b hb hp hq
        rcases mem_union.mp (hall b hp hq) with h | h
        · exact absurd hb (hTB' b h)
        · exact h
      · push Not at hsub
        obtain ⟨i, hp, hq, hT, hB⟩ := hsub
        rcases mem_union.mp (hall i hp hq) with h | h
        · exact hT h
        · exact hB (hRB h)
    · intro I hI hall
      by_cases hsub : ∀ i, I.1 ≤ i → i < I.2 → i ∈ T ∨ i ∈ B
      · apply hA I ⟨hI, hsub⟩
        right; intro b hb hp hq hbR
        rcases mem_union.mp (hall b hp hq) with h | h
        · exact absurd hb (hTB' b h)
        · exact (mem_sdiff.mp h).2 hbR
      · push Not at hsub
        obtain ⟨i, hp, hq, hT, hB⟩ := hsub
        rcases mem_union.mp (hall i hp hq) with h | h
        · exact hT h
        · exact hB (mem_sdiff.mp h).1

/-- `N(n; D) = ∑_{d} F_d(D)`, with `d ↔ (T, B)` (`T` = positions with `d = 2`, `B` = beads) and
`F_d = A` for the beads and the intervals inside `T ∪ B`. -/
theorem NU_eq (U : Finset ℕ) (G : ℕ → ℕ) (𝓘 : Set (ℕ × ℕ)) (n : ℕ) (D : ℤ) :
    NU U G 𝓘 n D = ∑ TB ∈ U.powerset ×ˢ U.powerset,
      (if Disjoint TB.1 TB.2 ∧ 2 * val G TB.1 + val G TB.2 = n then
        Acnt TB.2 (Jtb 𝓘 TB.1 TB.2) D else 0) := by
  unfold NU
  set S := (U.powerset ×ˢ U.powerset).filter (fun XY => InL 𝓘 XY.1 ∧ InL 𝓘 XY.2 ∧
    val G XY.1 + val G XY.2 = n ∧ (XY.1.card : ℤ) - XY.2.card = D)
  set f : Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ :=
    fun XY => (XY.1 ∩ XY.2, (XY.1 \ XY.2) ∪ (XY.2 \ XY.1)) with hf
  have hmaps : Set.MapsTo f S ((U.powerset ×ˢ U.powerset : Finset _) : Set _) := by
    intro XY hXY
    have hXY' : XY ∈ S := hXY
    simp only [S, mem_filter, mem_product, mem_powerset] at hXY'
    rw [mem_coe, mem_product, mem_powerset, mem_powerset]
    refine ⟨inter_subset_left.trans hXY'.1.1, union_subset (sdiff_subset.trans hXY'.1.1)
      (sdiff_subset.trans hXY'.1.2)⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun TB hTB => ?_
  obtain ⟨T, B⟩ := TB
  simp only [mem_product, mem_powerset] at hTB
  obtain ⟨hTU, hBU⟩ := hTB
  -- arithmetic of a pair `(X, Y)`
  have hval : ∀ X Y : Finset ℕ, val G X + val G Y =
      2 * val G (X ∩ Y) + val G ((X \ Y) ∪ (Y \ X)) := by
    intro X Y
    unfold val
    rw [sum_union (disjoint_sdiff_sdiff), ← sum_inter_add_sum_sdiff X Y G,
      ← sum_inter_add_sum_sdiff Y X G, inter_comm Y X]
    ring
  split_ifs with hc
  · obtain ⟨hTB, hn⟩ := hc
    have hTB' : ∀ i, i ∈ T → i ∉ B := fun i h1 h2 => disjoint_left.mp hTB h1 h2
    unfold Acnt
    symm
    refine card_bij' (fun R _ => (T ∪ R, T ∪ (B \ R))) (fun XY _ => XY.1 \ XY.2) ?_ ?_ ?_ ?_
    · intro R hR
      simp only [mem_filter, mem_powerset] at hR
      obtain ⟨hRB, hA, hs⟩ := hR
      have hRT : ∀ i, i ∈ R → i ∉ T := fun i h1 h2 => hTB' i h2 (hRB h1)
      have e1 : (T ∪ R) ∩ (T ∪ (B \ R)) = T := by
        ext i; simp only [mem_inter, mem_union, mem_sdiff]
        constructor
        · rintro ⟨h1 | h1, h2 | h2⟩ <;> tauto
        · intro h; exact ⟨Or.inl h, Or.inl h⟩
      have e2 : (T ∪ R) \ (T ∪ (B \ R)) ∪ ((T ∪ (B \ R)) \ (T ∪ R)) = B := by
        ext i; simp only [mem_union, mem_sdiff]
        constructor
        · rintro (⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩)
          · exact absurd (Or.inl h1) h2
          · exact hRB h1
          · exact absurd (Or.inl h1) h2
          · exact h1.1
        · intro h
          by_cases hiR : i ∈ R
          · left; exact ⟨Or.inr hiR, fun h' => by rcases h' with h' | h' <;> tauto⟩
          · right; exact ⟨Or.inr ⟨h, hiR⟩, fun h' => by rcases h' with h' | h' <;> tauto⟩
      have e3 : ((T ∪ R).card : ℤ) - (T ∪ (B \ R)).card = 2 * R.card - B.card := by
        rw [card_union_of_disjoint (disjoint_left.mpr fun i h1 h2 => hRT i h2 h1),
          card_union_of_disjoint (disjoint_left.mpr fun i h1 h2 => hTB' i h1 (mem_sdiff.mp h2).1)]
        have := card_sdiff_add_card_eq_card hRB
        push_cast; omega
      simp only [S, mem_filter, mem_product, mem_powerset, hf, Prod.mk.injEq]
      refine ⟨⟨⟨union_subset hTU (hRB.trans hBU), union_subset hTU (sdiff_subset.trans hBU)⟩,
        (inL_iff hRB hTB).2 hA |>.1, (inL_iff hRB hTB).2 hA |>.2, ?_, ?_⟩, e1, e2⟩
      · rw [hval, e1, e2]; exact hn
      · rw [e3]; exact hs
    · intro XY hXY
      simp only [S, mem_filter, mem_product, mem_powerset, hf, Prod.mk.injEq] at hXY
      obtain ⟨⟨⟨hXU, hYU⟩, hX, hY, -, hs⟩, hT, hB⟩ := hXY
      obtain ⟨X, Y⟩ := XY
      simp only at hX hY hs hT hB ⊢
      have hRB : X \ Y ⊆ B := by rw [← hB]; exact subset_union_left
      have eX : T ∪ (X \ Y) = X := by rw [← hT, union_comm]; exact sdiff_union_inter X Y
      have eY : T ∪ (B \ (X \ Y)) = Y := by
        rw [← hT, ← hB]; ext i; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      simp only [mem_filter, mem_powerset]
      refine ⟨hRB, (inL_iff hRB hTB).1 ⟨by rw [eX]; exact hX, by rw [eY]; exact hY⟩, ?_⟩
      rw [← hs, ← hB, card_union_of_disjoint disjoint_sdiff_sdiff]
      have h1 := card_sdiff_add_card_inter X Y
      have h2 := card_sdiff_add_card_inter Y X
      rw [inter_comm Y X] at h2
      push_cast; omega
    · intro R hR
      simp only [mem_filter, mem_powerset] at hR
      ext i; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (Or.inl h1) h2
        · exact h1
      · intro h
        refine ⟨Or.inr h, fun h' => ?_⟩
        rcases h' with h' | h'
        · exact hTB' i h' (hR.1 h)
        · exact h'.2 h
    · intro XY hXY
      simp only [S, mem_filter, mem_product, mem_powerset, hf, Prod.mk.injEq] at hXY
      obtain ⟨-, hT, hB⟩ := hXY
      obtain ⟨X, Y⟩ := XY
      simp only at hT hB ⊢
      rw [← hT, ← hB]
      refine Prod.ext (by rw [union_comm]; exact sdiff_union_inter X Y) ?_
      ext i; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro XY hXY hfx
    apply hc
    simp only [S, mem_filter] at hXY
    simp only [hf, Prod.mk.injEq] at hfx
    obtain ⟨hT, hB⟩ := hfx
    refine ⟨?_, ?_⟩
    · rw [← hT, ← hB, disjoint_left]
      intro i h1 h2
      simp only [mem_inter, mem_union, mem_sdiff] at h1 h2; tauto
    · rw [← hT, ← hB, ← hval]; exact hXY.2.2.2.1

/-- **Theorem `thm:e26-balance` (Balance Law), class (R).**

Paper: D9 §3, Theorem \ref{thm:e26-balance} (label thm:e26-balance), class (R).  For every
family `𝓘` of intervals `[p, q)`, every weight sequence `G` and every `n`, `D ↦ N(n; D)` is peaked,
where `N(n; D)` counts the pairs `(x, y) ∈ 𝓛²` with `val x + val y = n` and `|x| - |y| = D`
(supports in `U`; for strictly increasing `G` with `G_0 ≥ 1` the choice `U = {0,…,n}` loses no
pair, `support_bound`, so `NR` is the paper's `N(n; D)`).  The proof is the paper's: split by
`d = x + y`, colour the beads, and apply the bead lemma.  The "In particular" for the `k`-step
Fibonacci weight `w` needs `lem:e26-kbz`(a) and is not covered here. -/
theorem balance_law_R (U : Finset ℕ) (G : ℕ → ℕ) (𝓘 : Set (ℕ × ℕ)) (n : ℕ) :
    Peaked (NU U G 𝓘 n) := by
  have : NU U G 𝓘 n = fun D => ∑ TB ∈ U.powerset ×ˢ U.powerset,
      (if Disjoint TB.1 TB.2 ∧ 2 * val G TB.1 + val G TB.2 = n then
        Acnt TB.2 (Jtb 𝓘 TB.1 TB.2) D else 0) := funext (NU_eq U G 𝓘 n)
  rw [this]
  exact peaked_sum _ _ fun TB _ => (bead_lemma TB.2 (Jtb 𝓘 TB.1 TB.2)).ite _

theorem balance_law_R_paper (G : ℕ → ℕ) (𝓘 : Set (ℕ × ℕ)) (n : ℕ) : Peaked (NR G 𝓘 n) :=
  balance_law_R _ G 𝓘 n

/-! ## Proposition `prop:dichotomy`, "In particular" -/

/-- `k(h-1) ≥ k(n) - r - 1` (floor logarithms), the integer form of the paper's
`k ≥ log_g n - r - 2`. -/
theorem log_h_bound {g r n : ℕ} (hg : 2 ≤ g) (hn : g ^ (5 * r + 5) ≤ n) :
    Nat.log g n ≤ Nat.log g (n / g ^ r - 1) + r + 1 := by
  have hn0 : n ≠ 0 := by have := Nat.one_le_pow (5 * r + 5) g (by omega); omega
  set L := Nat.log g n
  have hL : 5 * r + 5 ≤ L := Nat.le_log_of_pow_le (by omega) hn
  have hgL : g ^ L ≤ n := Nat.pow_log_le_self g hn0
  obtain ⟨m, hm⟩ : ∃ m, L = m + r + 1 := ⟨L - r - 1, by omega⟩
  have hgr : 0 < g ^ r := pow_pos (by omega) _
  have h1 : g ^ (m + 1) ≤ n / g ^ r := by
    rw [Nat.le_div_iff_mul_le hgr, ← pow_add]
    rw [hm] at hgL; rwa [show m + 1 + r = m + r + 1 by ring]
  have h2 : g ^ m ≤ n / g ^ r - 1 := by
    have : g ^ (m + 1) = g * g ^ m := by rw [pow_succ']
    have h3 : 2 * g ^ m ≤ g * g ^ m := Nat.mul_le_mul_right _ hg
    have h4 : 1 ≤ g ^ m := Nat.one_le_pow _ _ (by omega)
    omega
  have := Nat.le_log_of_pow_le (by omega) h2
  omega

/-- **Proposition `prop:dichotomy`, "In particular".**

Paper: D9 §2, Proposition \ref{prop:dichotomy} (label prop:dichotomy), last sentence.  There is
`c(g, r) > 0` (here `c = 2^{-(r+14)/8}`) such that for every `n ≥ g^{5r+5}` with `Sol(n) ≠ ∅`,
`Sol(n)` contains a finite set `S` with `|S| ≥ c n^{log 2/(8 log g)}`. -/
theorem dichotomy_particular (g : ℕ) (hg : 2 ≤ g) (A : AdmData) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, g ^ (5 * A.r + 5) ≤ n → (Sol g A n).Nonempty →
      ∃ S : Finset (ℕ × ℕ), (↑S : Set (ℕ × ℕ)) ⊆ Sol g A n ∧
        c * (n : ℝ) ^ (Real.log 2 / (8 * Real.log g)) ≤ S.card := by
  refine ⟨(2 : ℝ) ^ (-((A.r : ℝ) + 14) / 8), by positivity, fun n hn hsol => ?_⟩
  obtain ⟨S, hS, hcard⟩ := D9Finish.dichotomy g hg A n hn hsol
  refine ⟨S, hS, ?_⟩
  set k := Nat.log g (n / g ^ A.r - 1)
  have hLk := log_h_bound (r := A.r) hg hn
  have hn0 : 0 < n := by have := Nat.one_le_pow (5 * A.r + 5) g (by omega); omega
  have hgpos : (1 : ℝ) < g := by exact_mod_cast (show 1 < g by omega)
  have hlg : 0 < Real.log g := Real.log_pos hgpos
  -- `log_g n < L + 1 ≤ k + r + 2`
  have hlogn : Real.log n / Real.log g < (k : ℝ) + A.r + 2 := by
    have h1 : (n : ℝ) < (g : ℝ) ^ (Nat.log g n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega) n
    have h2 : Real.log n < (Nat.log g n + 1 : ℕ) * Real.log g := by
      rw [← Real.log_pow]; exact Real.log_lt_log (by positivity) (by exact_mod_cast h1)
    rw [div_lt_iff₀ hlg]
    have : ((Nat.log g n + 1 : ℕ) : ℝ) ≤ (k : ℝ) + A.r + 2 := by exact_mod_cast (by omega)
    nlinarith
  -- rewrite the left side as a power of 2
  have hL : (2 : ℝ) ^ (-((A.r : ℝ) + 14) / 8) * (n : ℝ) ^ (Real.log 2 / (8 * Real.log g)) =
      (2 : ℝ) ^ ((Real.log n / Real.log g - A.r - 14) / 8) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by exact_mod_cast hn0),
      Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
    congr 1; field_simp; ring
  rw [hL]
  have hle : (2 : ℝ) ^ ((Real.log n / Real.log g - A.r - 14) / 8) ≤ (2 : ℝ) ^ (((k : ℝ) - 12) / 8) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine le_trans hle ?_
  have hS1 : 1 ≤ S.card := by
    by_contra h
    have : S.card = 0 := by omega
    rw [this] at hcard; simp at hcard
  rcases Nat.lt_or_ge k 12 with hk | hk
  · have : (2 : ℝ) ^ (((k : ℝ) - 12) / 8) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
        have : (k : ℝ) < 12 := by exact_mod_cast hk
        linarith)
    exact le_trans this (by exact_mod_cast hS1)
  · have h8 : ((2 : ℝ) ^ (((k : ℝ) - 12) / 8)) ^ (8 : ℕ) ≤ (S.card : ℝ) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have : ((k : ℝ) - 12) / 8 * ((8 : ℕ) : ℝ) = ((k - 12 : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hk]; ring
      rw [this, Real.rpow_natCast]
      exact_mod_cast hcard
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h8

/-! ## Lemma `lem:e26-kbv` (fair splits in the `k`-step Fibonacci system) -/

/-- The window of `k` consecutive positions starting at `i`. -/
def KWin (k i : ℕ) : Finset ℕ := Ico i (i + k)

/-- A `0/1` sequence (support `X`) is admissible: no `k` consecutive ones. -/
def KAdmS (k : ℕ) (X : Finset ℕ) : Prop := ∀ i, ¬ KWin k i ⊆ X

/-- A sequence `d` with entries in `{0,1,2}`, given by `T = {d = 2}` and `B = {d = 1}`, is valid:
every window of `k` positions on which `d ≥ 1` contains at least two positions with `d = 1`. -/
def ValidTB (k : ℕ) (T B : Finset ℕ) : Prop :=
  Disjoint T B ∧ ∀ i, KWin k i ⊆ T ∪ B → 2 ≤ (B ∩ KWin k i).card

/-- The rank of `b` in `B` (number of smaller elements). -/
def rank (B : Finset ℕ) (b : ℕ) : ℕ := (B.filter (· < b)).card

theorem rank_lt_rank {B : Finset ℕ} {b b' : ℕ} (hb : b ∈ B) (h : b < b') : rank B b < rank B b' := by
  unfold rank
  apply card_lt_card
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
  · have := hsub (mem_filter.mpr ⟨hb, h⟩); simp at this

theorem rank_lt_card {B : Finset ℕ} {b : ℕ} (hb : b ∈ B) : rank B b < B.card := by
  unfold rank
  apply card_lt_card
  refine ⟨filter_subset _ _, fun hsub => ?_⟩
  have := hsub hb; simp at this

theorem card_even_range (m : ℕ) : ((range m).filter Even).card = (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), ih]
      obtain ⟨j, hj⟩ := h; omega
    · rw [ih]
      have : ¬ Even m := h
      rw [Nat.not_even_iff_odd] at this
      obtain ⟨j, hj⟩ := this; omega

theorem card_even_rank {B : Finset ℕ} (hB : Even B.card) :
    2 * (B.filter (fun b => Even (rank B b))).card = B.card := by
  have hinj : Set.InjOn (rank B) B := by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy (rank_lt_rank hx h).ne
    · exact h
    · exact absurd hxy (rank_lt_rank hy h).ne'
  have himg : B.image (rank B) = range B.card := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (rank_lt_card hb)
    · rw [card_range, card_image_of_injOn hinj]
  have h1 : ((B.filter (fun b => Even (rank B b)))).card =
      ((range B.card).filter Even).card := by
    rw [← himg, filter_image, card_image_of_injOn (hinj.mono (filter_subset _ _))]
  rw [h1, card_even_range]
  obtain ⟨j, hj⟩ := hB; omega

/-- **Lemma `lem:e26-kbv`**, in the form with admissible pairs.

Paper: D9 §3, Lemma \ref{lem:e26-kbv} (label lem:e26-kbv).  For any weights `G` (in particular
the `k`-bonacci numbers): there are admissible `x, y` (no `k` consecutive ones) with
`val x + val y = n` and `|x| = |y|` iff `n = val(d)` for a valid `d` with even `∑ d_i`; here
`d` is given by `T = {d = 2}`, `B = {d = 1}`, `val d = 2 val T + val B`, `∑ d_i ≡ |B|`.
The paper's "n has a fair split" is the left side once `lem:e26-kbz`(a) (unique admissible
representations) is known; `lem:e26-kbz` is not formalized here. -/
theorem kbv (k : ℕ) (G : ℕ → ℕ) (n : ℕ) :
    (∃ X Y, KAdmS k X ∧ KAdmS k Y ∧ val G X + val G Y = n ∧ X.card = Y.card) ↔
      ∃ T B, ValidTB k T B ∧ 2 * val G T + val G B = n ∧ Even B.card := by
  constructor
  · rintro ⟨X, Y, hX, hY, hn, hc⟩
    refine ⟨X ∩ Y, (X \ Y) ∪ (Y \ X), ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [disjoint_left]; intro i h1 h2
      simp only [mem_inter, mem_union, mem_sdiff] at h1 h2; tauto
    · intro i hW
      by_contra hlt
      push Not at hlt
      set W := KWin k i
      rcases Nat.lt_or_ge ((((X \ Y) ∪ (Y \ X)) ∩ W).card) 1 with h0 | h1
      · apply hX i
        intro w hw
        have := hW hw
        simp only [mem_union, mem_inter, mem_sdiff] at this
        rcases this with h | h
        · exact h.1
        · exfalso
          have : w ∈ ((X \ Y) ∪ (Y \ X)) ∩ W := by
            simp only [mem_inter, mem_union, mem_sdiff]; exact ⟨h, hw⟩
          have := card_pos.mpr ⟨w, this⟩; omega
      · obtain ⟨b, hb⟩ := card_eq_one.mp (by omega : (((X \ Y) ∪ (Y \ X)) ∩ W).card = 1)
        have hbmem : b ∈ ((X \ Y) ∪ (Y \ X)) ∩ W := by rw [hb]; exact mem_singleton_self b
        have honly : ∀ w ∈ W, w ∈ (X \ Y) ∪ (Y \ X) → w = b := by
          intro w hw h
          have : w ∈ ((X \ Y) ∪ (Y \ X)) ∩ W := mem_inter.mpr ⟨h, hw⟩
          rw [hb] at this; exact mem_singleton.mp this
        simp only [mem_inter, mem_union, mem_sdiff] at hbmem
        rcases hbmem.1 with hbX | hbY
        · apply hX i
          intro w hw
          rcases mem_union.mp (hW hw) with h | h
          · exact (mem_inter.mp h).1
          · rw [honly w hw h]; exact hbX.1
        · apply hY i
          intro w hw
          rcases mem_union.mp (hW hw) with h | h
          · exact (mem_inter.mp h).2
          · rw [honly w hw h]; exact hbY.1
    · rw [← hn]
      unfold val
      rw [sum_union (disjoint_sdiff_sdiff), ← sum_inter_add_sum_sdiff X Y G,
        ← sum_inter_add_sum_sdiff Y X G, inter_comm Y X]
      ring
    · rw [card_union_of_disjoint disjoint_sdiff_sdiff]
      have h1 := card_sdiff_add_card_inter X Y
      have h2 := card_sdiff_add_card_inter Y X
      rw [inter_comm Y X] at h2
      exact ⟨(X \ Y).card, by omega⟩
  · rintro ⟨T, B, ⟨hTB, hval⟩, hn, hev⟩
    have hTB' : ∀ i, i ∈ T → i ∉ B := fun i h1 h2 => disjoint_left.mp hTB h1 h2
    set R := B.filter (fun b => Even (rank B b)) with hRdef
    have hRB : R ⊆ B := filter_subset _ _
    have hcR := card_even_rank hev
    rw [← hRdef] at hcR
    -- two consecutive beads in a window have different colours
    have hcons : ∀ i, KWin k i ⊆ T ∪ B → ∃ b ∈ B, ∃ b' ∈ B, b ∈ KWin k i ∧ b' ∈ KWin k i ∧
        rank B b' = rank B b + 1 := by
      intro i hW
      have h2 := hval i hW
      obtain ⟨b, hb, b', hb', hne⟩ := one_lt_card.mp (by omega : 1 < (B ∩ KWin k i).card)
      wlog hlt : b < b' generalizing b b'
      · exact this b' hb' b hb (Ne.symm hne) (by omega)
      simp only [mem_inter] at hb hb'
      have hne' : (B.filter (b < ·)).Nonempty := ⟨b', mem_filter.mpr ⟨hb'.1, hlt⟩⟩
      set c := (B.filter (b < ·)).min' hne'
      have hc := min'_mem _ hne'
      have hcle : c ≤ b' := min'_le _ _ (mem_filter.mpr ⟨hb'.1, hlt⟩)
      rw [mem_filter] at hc
      have hW1 := hb.2; have hW2 := hb'.2
      simp only [KWin, mem_Ico] at hW1 hW2
      refine ⟨b, hb.1, c, hc.1, hb.2, by simp only [KWin, mem_Ico]; omega, ?_⟩
      unfold rank
      have : B.filter (· < c) = insert b (B.filter (· < b)) := by
        ext x; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hx, hxc⟩
          rcases lt_trichotomy x b with h | h | h
          · right; exact ⟨hx, h⟩
          · left; exact h
          · exfalso
            have : c ≤ x := min'_le (B.filter (b < ·)) x (mem_filter.mpr ⟨hx, h⟩)
            omega
        · rintro (rfl | ⟨hx, hxb⟩)
          · exact ⟨hb.1, hc.2⟩
          · exact ⟨hx, by omega⟩
      rw [this, card_insert_of_notMem (by simp)]
    refine ⟨T ∪ R, T ∪ (B \ R), ?_, ?_, ?_, ?_⟩
    · intro i hW
      have hW' : KWin k i ⊆ T ∪ B := fun x hx => by
        rcases mem_union.mp (hW hx) with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (hRB h)
      obtain ⟨b, hb, b', hb', hbw, hbw', hr⟩ := hcons i hW'
      have inR : ∀ x ∈ B, x ∈ KWin k i → Even (rank B x) := by
        intro x hx hxw
        rcases mem_union.mp (hW hxw) with h | h
        · exact absurd hx (hTB' x h)
        · exact (mem_filter.mp h).2
      have e1 := inR b hb hbw
      have e2 := inR b' hb' hbw'
      rw [hr] at e2
      exact (Nat.not_even_iff_odd.mpr e1.add_one) e2
    · intro i hW
      have hW' : KWin k i ⊆ T ∪ B := fun x hx => by
        rcases mem_union.mp (hW hx) with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_sdiff.mp h).1
      obtain ⟨b, hb, b', hb', hbw, hbw', hr⟩ := hcons i hW'
      have notR : ∀ x ∈ B, x ∈ KWin k i → ¬ Even (rank B x) := by
        intro x hx hxw he
        rcases mem_union.mp (hW hxw) with h | h
        · exact hTB' x h hx
        · exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hx, he⟩)
      have e1 := notR b hb hbw
      have e2 := notR b' hb' hbw'
      rw [hr, Nat.even_add_one, not_not] at e2
      exact e1 e2
    · rw [← hn]
      unfold val
      rw [sum_union (disjoint_left.mpr fun i h1 h2 => hTB' i h1 (hRB h2)),
        sum_union (disjoint_left.mpr fun i h1 h2 => hTB' i h1 (mem_sdiff.mp h2).1)]
      have := sum_sdiff hRB (f := G)
      linarith
    · rw [card_union_of_disjoint (disjoint_left.mpr fun i h1 h2 => hTB' i h1 (hRB h2)),
        card_union_of_disjoint (disjoint_left.mpr fun i h1 h2 => hTB' i h1 (mem_sdiff.mp h2).1)]
      have := card_sdiff_add_card_eq_card hRB
      omega

end D9Finish2
end DigitSums

#print axioms DigitSums.D9Finish2.exists_safe
#print axioms DigitSums.D9Finish2.first_safe
#print axioms DigitSums.D9Finish2.bead_lemma
#print axioms DigitSums.D9Finish2.bead_lemma_paper
#print axioms DigitSums.D9Finish2.NU_eq
#print axioms DigitSums.D9Finish2.balance_law_R
#print axioms DigitSums.D9Finish2.balance_law_R_paper
#print axioms DigitSums.D9Finish2.support_bound
#print axioms DigitSums.D9Finish2.log_h_bound
#print axioms DigitSums.D9Finish2.dichotomy_particular
#print axioms DigitSums.D9Finish2.kbv
