import DigitSums.D9Finish3

/-!
# D9: the k-step Fibonacci Mirror Principle, converse (work package S3b)

Paper: `papers/D9-carries/carries_every_base.tex`, §3, Theorem `thm:e26-kbonacci`, proof,
"All other n".

* `glue`: replacing the part of the admissible representation `ε` of `n` on `[0, i]` (with
  `i ∈ ε`) by a valid `{0,1,2}` pattern on `[0, i)` of the same value and the right parity gives a
  fair split (via `lem:e26-kbv`).
* `otherN_even`: cases (E1), (E2), (E3) of the proof, for even `k`.
* `lowOK_odd`, `otherN_odd`: Steps 1–2 of the proof for odd `k` (in an inductive arrangement).
* `kbonacciOtherN`: S3's hypothesis `D9Finish3.KbonacciOtherN k` holds for every `k ≥ 2`.
* `kbonacci_even`, `kbonacci_full`: Theorem `thm:e26-kbonacci`, unconditional.
-/

namespace DigitSums
namespace D9Finish4

open DigitSums.D9 DigitSums.D9Finish2 DigitSums.D9Finish3 Finset
open Classical

/-! ## Splitting a sequence at a position -/

theorem filter_not_lt_eq {ε : Finset ℕ} {i : ℕ} (hi : i ∈ ε) :
    ε.filter (fun j => ¬ j < i) = insert i (ε.filter (fun j => i < j)) := by
  ext j; simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨h1, h2⟩; rcases Nat.eq_or_lt_of_le (not_lt.mp h2) with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h1, h⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨hi, lt_irrefl _⟩
    · exact ⟨h1, by omega⟩

theorem val_split (G : ℕ → ℕ) {ε : Finset ℕ} {i : ℕ} (hi : i ∈ ε) :
    val G ε = val G (ε.filter (· < i)) + G i + val G (ε.filter (fun j => i < j)) := by
  unfold D9Finish2.val
  rw [← sum_filter_add_sum_filter_not ε (· < i), filter_not_lt_eq hi, sum_insert (by simp)]
  ring

theorem card_split {ε : Finset ℕ} {i : ℕ} (hi : i ∈ ε) :
    ε.card = (ε.filter (· < i)).card + 1 + (ε.filter (fun j => i < j)).card := by
  rw [← card_filter_add_card_filter_not (fun j => j < i), filter_not_lt_eq hi,
    card_insert_of_notMem (by simp)]
  ring

/-! ## The gluing lemma -/

/-- **Gluing.**  Let `ε` be admissible with `|ε|` odd and `i ∈ ε`.  If `(T, B)` (the positions of
the entries `2` and `1`) lies in `[0, i)`, every window of `k` positions inside `[0, i)` on which
it is `≥ 1` holds two entries `1`, `2 val T + val B = val(ε ∩ [0,i)) + G_i`, and `|B| ≡ |ε ∩ [0,i)|`
(mod 2), then `val ε` has a fair split: `d = (T, B ∪ (ε ∩ (i, ∞)))` is valid of even sum. -/
theorem glue {k : ℕ} (hk : 2 ≤ k) {ε : Finset ℕ} (hε : KAdmS k ε) (hodd : Odd ε.card) {i : ℕ}
    (hi : i ∈ ε) {T B : Finset ℕ} (hT : T ⊆ range i) (hB : B ⊆ range i) (hdisj : Disjoint T B)
    (hloc : ∀ c, c + k ≤ i → KWin k c ⊆ T ∪ B → 2 ≤ (B ∩ KWin k c).card)
    (hval : 2 * val (kG k) T + val (kG k) B = val (kG k) (ε.filter (· < i)) + kG k i)
    (hpar : B.card % 2 = (ε.filter (· < i)).card % 2) : FairSplit k (val (kG k) ε) := by
  set H := ε.filter (fun j => i < j) with hH
  have hBH : Disjoint B H := by
    rw [disjoint_left]; intro j hj hj'
    have := mem_range.mp (hB hj); have := (mem_filter.mp hj').2; omega
  have hTH : Disjoint T H := by
    rw [disjoint_left]; intro j hj hj'
    have := mem_range.mp (hT hj); have := (mem_filter.mp hj').2; omega
  rw [kbv_fair hk]
  refine ⟨T, B ∪ H, ⟨disjoint_union_right.mpr ⟨hdisj, hTH⟩, fun c hW => ?_⟩, ?_, ?_⟩
  · rcases Nat.lt_or_ge i (c + k) with h | h
    · rcases Nat.lt_or_ge i c with h' | h'
      · exfalso; apply hε c
        intro j hj
        have hj2 := hW hj
        have hjc : c ≤ j := (mem_Ico.mp hj).1
        rcases mem_union.mp hj2 with h3 | h3
        · have := mem_range.mp (hT h3); omega
        · rcases mem_union.mp h3 with h4 | h4
          · have := mem_range.mp (hB h4); omega
          · exact (mem_filter.mp h4).1
      · exfalso
        have hiW : i ∈ KWin k c := mem_Ico.mpr ⟨h', h⟩
        rcases mem_union.mp (hW hiW) with h3 | h3
        · have := mem_range.mp (hT h3); omega
        · rcases mem_union.mp h3 with h4 | h4
          · have := mem_range.mp (hB h4); omega
          · have := (mem_filter.mp h4).2; omega
    · have hW' : KWin k c ⊆ T ∪ B := by
        intro j hj
        have hjk : j < c + k := (mem_Ico.mp hj).2
        rcases mem_union.mp (hW hj) with h3 | h3
        · exact mem_union_left _ h3
        · rcases mem_union.mp h3 with h4 | h4
          · exact mem_union_right _ h4
          · have := (mem_filter.mp h4).2; omega
      calc 2 ≤ (B ∩ KWin k c).card := hloc c h hW'
        _ ≤ ((B ∪ H) ∩ KWin k c).card :=
          card_le_card (inter_subset_inter_right subset_union_left)
  · have hs := val_split (kG k) hi
    rw [← hH] at hs
    have : val (kG k) (B ∪ H) = val (kG k) B + val (kG k) H := by
      unfold D9Finish2.val; rw [sum_union hBH]
    rw [this]
    omega
  · have hc := card_split hi
    rw [← hH] at hc
    rw [card_union_of_disjoint hBH]
    rw [Nat.even_iff]
    obtain ⟨r, hr⟩ := hodd
    omega

/-! ## Small facts -/

theorem two_le_card_of {s : Finset ℕ} {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    2 ≤ s.card := one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩

theorem val_symm (G : ℕ → ℕ) (A C : Finset ℕ) :
    2 * val G (A ∩ C) + val G ((A \ C) ∪ (C \ A)) = val G A + val G C := by
  unfold D9Finish2.val
  rw [sum_union disjoint_sdiff_sdiff, ← sum_inter_add_sum_sdiff A C G,
    ← sum_inter_add_sum_sdiff C A G, inter_comm C A]
  ring

theorem card_symm (A C : Finset ℕ) :
    ((A \ C) ∪ (C \ A)).card + 2 * (A ∩ C).card = A.card + C.card := by
  rw [card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := card_sdiff_add_card_inter A C
  have h2 := card_sdiff_add_card_inter C A
  rw [inter_comm C A] at h2
  omega

theorem val_range (k m : ℕ) : val (kG k) (range m) = S k m := rfl

/-- The bottom run of ones of an admissible sequence: `ε_j = 1` for `j < b`, `ε_b = 0`, `b < k`. -/
theorem bottom_run {k : ℕ} (_hk : 2 ≤ k) {ε : Finset ℕ} (hε : KAdmS k ε) :
    ∃ b, b < k ∧ b ∉ ε ∧ ∀ j < b, j ∈ ε := by
  have hex : ∃ j, j ∉ ε := Infinite.exists_notMem_finset ε
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun j hj => ?_⟩
  · by_contra h
    apply hε 0
    intro j hj
    have : j < Nat.find hex := by have := (mem_Ico.mp hj).2; omega
    have := Nat.find_min hex this
    simpa using this
  · have := Nat.find_min hex hj
    simpa using this

/-! ## Theorem `thm:e26-kbonacci`, "All other n", even `k` -/

theorem kG2_rec {i : ℕ} (h : 2 ≤ i) : kG 2 i = kG 2 (i - 2) + kG 2 (i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  rw [kG_ge h, show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega,
    sum_Ico_succ_top (show j ≤ j + 1 by omega), sum_Ico_succ_top le_rfl, Ico_self, sum_empty,
    zero_add]

/-- **The converse of `thm:e26-kbonacci` for even `k`** (proof, "All other n", `k` even:
cases (E1), (E2), (E3)).  Every `n` with no fair split is `S_m` with `m` odd and `m < k`. -/
theorem otherN_even {k : ℕ} (hk : 2 ≤ k) (hke : Even k) (n : ℕ) (hnf : ¬ FairSplit k n) :
    ∃ m, n = S k m ∧ Odd m ∧ m < k := by
  obtain ⟨hε, hv⟩ := rep_spec hk n
  set ε := rep k n with hεdef
  have hw : Odd ε.card := by
    rcases Nat.even_or_odd ε.card with h | h
    · exact absurd (fair_of_even_w hk n h) hnf
    · exact h
  obtain ⟨b, hbk, hbε, hbelow⟩ := bottom_run hk hε
  by_cases hne : (ε.filter (fun j => b < j)).Nonempty
  · exfalso
    apply hnf
    rw [← hv]
    set i := (ε.filter (fun j => b < j)).min' hne with hidef
    have hiε : i ∈ ε := (mem_filter.mp (min'_mem _ hne)).1
    have hbi : b < i := (mem_filter.mp (min'_mem _ hne)).2
    have hmin : ∀ j ∈ ε, b < j → i ≤ j := fun j hj hbj => min'_le _ _ (mem_filter.mpr ⟨hj, hbj⟩)
    have hP : ε.filter (· < i) = range b := by
      ext j; simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨hj, hji⟩
        by_contra h
        rcases Nat.eq_or_lt_of_le (not_lt.mp h) with h' | h'
        · exact hbε (h' ▸ hj)
        · have := hmin j hj h'; omega
      · intro hj; exact ⟨hbelow j hj, by omega⟩
    rcases Nat.lt_or_ge i k with hik | hik
    · -- (E1)
      refine glue hk hε hw hiε (T := {i - 1}) (B := range b) ?_ ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp at hj; simp; omega
      · intro j hj; simp at hj ⊢; omega
      · simp; omega
      · intro c hc; omega
      · rw [hP, val_range]
        unfold D9Finish2.val
        rw [sum_singleton, kG_lt (by omega : i - 1 < k), kG_lt hik]
        have : 2 ^ i = 2 * 2 ^ (i - 1) := by
          rw [← pow_succ']; congr 1; omega
        unfold S; omega
      · rw [hP]
    rcases Nat.lt_or_ge (b + 1) i with hb2 | hb2
    · -- (E2)
      set A := range b
      set C := Ico (i - k) i
      refine glue hk hε hw hiε (T := A ∩ C) (B := (A \ C) ∪ (C \ A)) ?_ ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp [A, C] at hj ⊢; omega
      · intro j hj; simp [A, C] at hj ⊢; omega
      · rw [disjoint_left]; intro j h1 h2; simp [A, C] at h1 h2; omega
      · intro c hc hW
        have hWm : ∀ j, c ≤ j → j < c + k → (j < b ∨ i - k ≤ j) := by
          intro j h1 h2
          have := hW (mem_Ico.mpr ⟨h1, h2⟩)
          simp [A, C] at this; omega
        by_cases hbi' : i - k ≤ b
        · by_cases hcb : c ≤ b
          · by_cases hb1 : b + 1 < c + k
            · exact two_le_card_of (x := b) (y := b + 1) (by simp [A, C, KWin]; omega)
                (by simp [A, C, KWin]; omega) (by omega)
            · exact two_le_card_of (x := b) (y := c) (by simp [A, C, KWin]; omega)
                (by simp [A, C, KWin]; omega) (by omega)
          · exact two_le_card_of (x := c) (y := c + 1) (by simp [A, C, KWin]; omega)
              (by simp [A, C, KWin]; omega) (by omega)
        · have hc' : i - k ≤ c := by
            by_contra h
            rcases Nat.lt_or_ge c b with h' | h'
            · have := hWm b (by omega) (by omega); omega
            · have := hWm c le_rfl (by omega); omega
          exact two_le_card_of (x := c) (y := c + 1) (by simp [A, C, KWin]; omega)
            (by simp [A, C, KWin]; omega) (by omega)
      · rw [hP, val_symm]
        have : val (kG k) C = kG k i := by unfold D9Finish2.val; rw [kG_ge hik]
        rw [this]
      · rw [hP]
        have h1 := card_symm A C
        have h2 : C.card = k := by simp [C]; omega
        obtain ⟨r, hr⟩ := hke
        omega
    · -- (E3): i = k, b = k - 1
      have hi : i = k := by omega
      have hb : b = k - 1 := by omega
      rcases Nat.lt_or_ge k 4 with hk4 | hk4
      · -- k = 2
        have hk2 : k = 2 := by obtain ⟨r, hr⟩ := hke; omega
        subst hk2
        have h0 : 0 ∈ ε := hbelow 0 (by omega)
        have h2ε : 2 ∈ ε := by rw [hi] at hiε; exact hiε
        have h1ε : 1 ∉ ε := by rw [hb] at hbε; exact hbε
        have hne2 : (ε.filter (fun j => 2 < j)).Nonempty := by
          by_contra hno
          have hc := card_split h2ε
          have hlow : ε.filter (· < 2) = range 1 := by rw [← hi, hP, hb]
          have hhigh : ε.filter (fun j => 2 < j) = ∅ := not_nonempty_iff_eq_empty.mp hno
          rw [hlow, hhigh] at hc
          simp at hc
          rw [hc] at hw
          exact (Nat.not_odd_iff_even.mpr even_two) hw
        set i' := (ε.filter (fun j => 2 < j)).min' hne2 with hi'def
        have hi'ε : i' ∈ ε := (mem_filter.mp (min'_mem _ hne2)).1
        have h2i' : 2 < i' := (mem_filter.mp (min'_mem _ hne2)).2
        have hmin' : ∀ j ∈ ε, 2 < j → i' ≤ j :=
          fun j hj hbj => min'_le _ _ (mem_filter.mpr ⟨hj, hbj⟩)
        have hi'3 : i' ≠ 3 := by
          intro h3
          apply hε 2
          intro j hj
          simp [KWin] at hj
          rcases (show j = 2 ∨ j = 3 by omega) with rfl | rfl
          · exact h2ε
          · exact h3 ▸ hi'ε
        have hP' : ε.filter (· < i') = {0, 2} := by
          ext j; simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hj, hji⟩
            by_contra h
            rcases (show j = 1 ∨ 2 < j by omega) with h' | h'
            · exact h1ε (h' ▸ hj)
            · have := hmin' j hj h'; omega
          · rintro (rfl | rfl)
            · exact ⟨h0, by omega⟩
            · exact ⟨h2ε, by omega⟩
        rcases Nat.lt_or_ge i' 5 with hi'5 | hi'5
        · -- i' = 4: `G_4 + G_2 + G_0 = 2G_3 + 2G_0`
          have hi'4 : i' = 4 := by omega
          refine glue hk hε hw hi'ε (T := {0, 3}) (B := ∅) ?_ ?_ ?_ ?_ ?_ ?_
          · intro j hj; simp at hj ⊢; omega
          · simp
          · simp
          · intro c hc hW
            exfalso
            have h1 := hW (show c ∈ KWin 2 c by simp [KWin])
            have h2 := hW (show c + 1 ∈ KWin 2 c by simp [KWin])
            simp at h1 h2; omega
          · rw [hP', hi'4]
            have e2 : kG 2 2 = kG 2 0 + kG 2 1 := kG2_rec (by norm_num)
            have e3 : kG 2 3 = kG 2 1 + kG 2 2 := kG2_rec (by norm_num)
            have e4 : kG 2 4 = kG 2 2 + kG 2 3 := kG2_rec (by norm_num)
            have g0 : kG 2 0 = 1 := kG_lt (by norm_num)
            have g1 : kG 2 1 = 2 := kG_lt (by norm_num)
            unfold D9Finish2.val
            simp only [sum_insert (show (0 : ℕ) ∉ ({3} : Finset ℕ) by simp),
              sum_insert (show (0 : ℕ) ∉ ({2} : Finset ℕ) by simp), sum_singleton, sum_empty]
            omega
          · rw [hP']; simp
        · -- i' ≥ 5: `G_{i'} = G_{i'-1} + G_{i'-2}`
          refine glue hk hε hw hi'ε (T := ∅) (B := {0, 2} ∪ Ico (i' - 2) i') ?_ ?_ ?_ ?_ ?_ ?_
          · simp
          · intro j hj; simp at hj ⊢; omega
          · simp
          · intro c hc hW
            have hsub : KWin 2 c ⊆ ({0, 2} ∪ Ico (i' - 2) i') := by simpa using hW
            rw [inter_eq_right.mpr hsub]
            simp [KWin]
          · rw [hP']
            have hd : Disjoint ({0, 2} : Finset ℕ) (Ico (i' - 2) i') := by
              rw [disjoint_left]; intro j h1 h2; simp at h1 h2; omega
            unfold D9Finish2.val
            rw [sum_union hd, ← kG_ge (by omega : 2 ≤ i')]
            simp
          · rw [hP']
            have hd : Disjoint ({0, 2} : Finset ℕ) (Ico (i' - 2) i') := by
              rw [disjoint_left]; intro j h1 h2; simp at h1 h2; omega
            rw [card_union_of_disjoint hd]
            simp; omega
      · -- k ≥ 4
        refine glue hk hε hw hiε (T := {0, k - 1}) (B := Ico 2 (k - 1)) ?_ ?_ ?_ ?_ ?_ ?_
        · intro j hj; simp at hj ⊢; omega
        · intro j hj; simp at hj ⊢; omega
        · rw [disjoint_left]; intro j h1 h2; simp at h1 h2; omega
        · intro c hc hW
          exfalso
          have := hW (show 1 ∈ KWin k c by simp [KWin]; omega)
          simp at this; omega
        · rw [hP, hb, hi, val_range]
          unfold S D9Finish2.val
          rw [sum_insert (by simp; omega), sum_singleton,
            range_eq_Ico, ← sum_Ico_consecutive _ (show 0 ≤ 2 by omega) (show 2 ≤ k - 1 by omega)]
          have hkk : kG k k = ∑ j ∈ range k, kG k j := by
            rw [kG_ge le_rfl, Nat.sub_self, range_eq_Ico]
          have hs := sum_kG_small (k := k) (L := k) le_rfl
          rw [hkk]
          have h01 : ∑ j ∈ Ico 0 2, kG k j = kG k 0 + kG k 1 := by
            rw [← range_eq_Ico, sum_range_succ, sum_range_one]
          rw [h01, kG_lt (by omega : 0 < k), kG_lt (by omega : 1 < k), kG_lt (by omega : k - 1 < k)]
          have : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
          omega
        · rw [hP, hb]; simp; omega
  · have hεr : ε = range b := by
      ext j; simp only [mem_range]
      constructor
      · intro hj
        by_contra h
        rcases Nat.eq_or_lt_of_le (not_lt.mp h) with h' | h'
        · exact hbε (h' ▸ hj)
        · exact hne ⟨j, mem_filter.mpr ⟨hj, h'⟩⟩
      · exact hbelow j
    refine ⟨b, ?_, ?_, hbk⟩
    · rw [← hv, hεr, val_range]
    · rw [hεr, card_range] at hw; exact hw

/-- **`KbonacciOtherN k` holds for even `k`.** -/
theorem kbonacciOtherN_even {k : ℕ} (hk : 2 ≤ k) (hke : Even k) : KbonacciOtherN k := by
  intro n _ hnf
  obtain ⟨m, h1, h2, h3⟩ := otherN_even hk hke n hnf
  exact ⟨m, h1, h2, fun _ => h3⟩

/-- **Theorem `thm:e26-kbonacci` for even `k`**, unconditional.

Paper: D9 §3, Theorem \ref{thm:e26-kbonacci}: for `k ≥ 2` even, `n ≥ 1` has no fair split iff
`n = S_m` with `m` odd and `m < k`; for these `n`, `w(a) + w(n-a)` is odd for every `a ≤ n`. -/
theorem kbonacci_even {k : ℕ} (hk : 2 ≤ k) (hke : Even k) (n : ℕ) (hn : 1 ≤ n) :
    (¬ FairSplit k n ↔ ∃ m, n = S k m ∧ Odd m ∧ (Even k → m < k)) ∧
    (∀ m, n = S k m → Odd m → (Even k → m < k) → ∀ a ≤ n, Odd (wk k a + wk k (n - a))) :=
  kbonacci hk (kbonacciOtherN_even hk hke) n hn

/-! ## Theorem `thm:e26-kbonacci`, "All other n", odd `k` -/

/-- A valid `{0,1,2}` pattern `(T, B)` on `[0, i)` of value `val P + G_i` and `|B| ≡ |P|`
(the replacement for `P ∪ {i}` in `glue`). -/
def LowOK (k : ℕ) (P : Finset ℕ) (i : ℕ) : Prop :=
  ∃ T B, T ⊆ range i ∧ B ⊆ range i ∧ Disjoint T B ∧
    (∀ c, c + k ≤ i → KWin k c ⊆ T ∪ B → 2 ≤ (B ∩ KWin k c).card) ∧
    2 * val (kG k) T + val (kG k) B = val (kG k) P + kG k i ∧ B.card % 2 = P.card % 2

theorem glue' {k : ℕ} (hk : 2 ≤ k) {ε : Finset ℕ} (hε : KAdmS k ε) (hodd : Odd ε.card) {i : ℕ}
    (hi : i ∈ ε) (h : LowOK k (ε.filter (· < i)) i) : FairSplit k (val (kG k) ε) := by
  obtain ⟨T, B, h1, h2, h3, h4, h5, h6⟩ := h
  exact glue hk hε hodd hi h1 h2 h3 h4 h5 h6

/-- Local validity survives adding entries in `(m, m + k)` when `m` stays a zero. -/
theorem extend {k m : ℕ} {T' B' T2 B2 : Finset ℕ} (hT' : T' ⊆ range m) (hB' : B' ⊆ range m)
    (hT2 : T2 ⊆ Ioo m (m + k)) (hB2 : B2 ⊆ Ioo m (m + k))
    (hloc : ∀ c, c + k ≤ m → KWin k c ⊆ T' ∪ B' → 2 ≤ (B' ∩ KWin k c).card) :
    ∀ c, c + k ≤ m + k → KWin k c ⊆ (T' ∪ T2) ∪ (B' ∪ B2) → 2 ≤ ((B' ∪ B2) ∩ KWin k c).card := by
  intro c hc hW
  have hmem : ∀ j ∈ (T' ∪ T2) ∪ (B' ∪ B2), j ≠ m ∧ (j < m → j ∈ T' ∪ B') := by
    intro j hj
    simp only [mem_union] at hj
    rcases hj with (h | h) | (h | h)
    · have := mem_range.mp (hT' h); exact ⟨by omega, fun _ => mem_union_left _ h⟩
    · have := mem_Ioo.mp (hT2 h); exact ⟨by omega, fun _ => by omega⟩
    · have := mem_range.mp (hB' h); exact ⟨by omega, fun _ => mem_union_right _ h⟩
    · have := mem_Ioo.mp (hB2 h); exact ⟨by omega, fun _ => by omega⟩
  rcases Nat.lt_or_ge m (c + k) with h | h
  · exfalso
    have hcm : c ≤ m := by omega
    exact (hmem m (hW (mem_Ico.mpr ⟨hcm, h⟩))).1 rfl
  · have hW' : KWin k c ⊆ T' ∪ B' := fun j hj =>
      (hmem j (hW hj)).2 (by have := (mem_Ico.mp hj).2; omega)
    calc 2 ≤ (B' ∩ KWin k c).card := hloc c h hW'
      _ ≤ _ := card_le_card (inter_subset_inter_right subset_union_left)

/-- The low pattern: ones on `[0, b)` and at `b + sk`, `1 ≤ s ≤ q`. -/
def pat (k b q : ℕ) : Finset ℕ := range b ∪ (range q).image (fun s => b + (s + 1) * k)

theorem pat_le {k b q j : ℕ} (hk : 1 ≤ k) (h : j ∈ pat k b q) : j < b ∨ (b < j ∧ j ≤ b + q * k) := by
  unfold pat at h
  simp only [mem_union, mem_range, mem_image] at h
  rcases h with h | ⟨s, hs, rfl⟩
  · exact Or.inl h
  · right
    have : (s + 1) * k ≤ q * k := Nat.mul_le_mul_right _ hs
    have : 1 * k ≤ (s + 1) * k := Nat.mul_le_mul_right _ (by omega)
    constructor <;> nlinarith

theorem pat_succ (k b q : ℕ) : pat k b (q + 1) = insert (b + (q + 1) * k) (pat k b q) := by
  unfold pat
  rw [range_add_one, image_insert]
  ext j; simp only [mem_union, mem_insert]; tauto

theorem pat_zero (k b : ℕ) : pat k b 0 = range b := by simp [pat]

theorem pat_card {k : ℕ} (hk : 1 ≤ k) (b q : ℕ) : (pat k b q).card = b + q := by
  induction q with
  | zero => simp [pat_zero]
  | succ q ih =>
    rw [pat_succ, card_insert_of_notMem, ih]; · ring
    intro h
    have := pat_le (by omega) h
    have : (q + 1) * k = q * k + k := by ring
    omega

theorem pat_val {k : ℕ} (hk : 2 ≤ k) (b q : ℕ) : val (kG k) (pat k b q) = S k (b + q * k) := by
  induction q with
  | zero => simp [pat_zero, val_range]
  | succ q ih =>
    have e : (q + 1) * k = q * k + k := by ring
    have hn : b + (q + 1) * k ∉ pat k b q := by
      intro h; have := pat_le (by omega) h; omega
    unfold D9Finish2.val at ih ⊢
    rw [pat_succ, sum_insert hn, ih]
    unfold S
    rw [e, show b + (q * k + k) = (b + q * k) + k by ring,
      ← sum_range_add_sum_Ico (kG k) (show b + q * k ≤ b + q * k + k by omega),
      kG_ge (show k ≤ b + q * k + k by omega), show b + q * k + k - k = b + q * k by omega]
    ring

theorem val_Ico_split {k m i : ℕ} (hk : 1 ≤ k) (h : i = m + k) (hm : k ≤ i) :
    kG k i = kG k m + val (kG k) (Ioo m i) := by
  unfold D9Finish2.val
  rw [kG_ge hm, show i - k = m by omega, sum_eq_sum_Ico_succ_bot (by omega),
    show Ioo m i = Ico (m + 1) i by ext j; simp only [mem_Ioo, mem_Ico]; omega]

/-- **Steps 1–2 of the proof, odd `k`**, in inductive form: for `b < k`, `J = b + qk < i` and
`i ≠ J + k`, the pattern `pat b q ∪ {i}` can be replaced by a valid pattern on `[0, i)` of the
same value and opposite parity of the number of entries `1` relative to `0/1` sequences.
Induction on `i`: `i > J + k` expands `i` by (I2) (Step 1; for `i = J + 2k` the bottom one
continues the pattern, `q ↦ q + 1`); `J < i < J + k` with `q ≥ 1` expands `i` over the pattern
one at `J`, which becomes a `2` (Step 2); `q = 0` is (E1) when `i < k` and otherwise (I2) at `i`
followed by (I1) at `b` (the second case of Step 2 with `q = 0`). -/
theorem lowOK_odd {k : ℕ} (hk : 2 ≤ k) (hko : Odd k) (b : ℕ) (hbk : b < k) :
    ∀ i q, b + q * k < i → i ≠ b + q * k + k → LowOK k (pat k b q) i := by
  have hk3 : 3 ≤ k := by obtain ⟨r, hr⟩ := hko; omega
  obtain ⟨r, hr⟩ := hko
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro q hJi hne
  rcases Nat.lt_or_ge i (b + q * k + k) with hlt | hge
  · rcases q with _ | q
    · simp only [zero_mul, add_zero] at hJi hlt hne
      rw [pat_zero]
      rcases Nat.lt_or_ge i k with hik | hik
      · -- (E1)
        refine ⟨{i - 1}, range b, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj; simp at hj; simp; omega
        · intro j hj; simp at hj ⊢; omega
        · simp; omega
        · intro c hc; omega
        · rw [val_range]
          unfold D9Finish2.val
          rw [sum_singleton, kG_lt (by omega : i - 1 < k), kG_lt hik]
          have : 2 ^ i = 2 * 2 ^ (i - 1) := by rw [← pow_succ']; congr 1; omega
          unfold S; omega
        · rfl
      · -- (I2) at `i`, then (I1) at `b`
        refine ⟨Ico (i - k) (b - 1) ∪ {b}, range (i - k) ∪ Ioo b i, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj; simp at hj ⊢; omega
        · intro j hj; simp at hj ⊢; omega
        · rw [disjoint_left]; intro j h1 h2; simp at h1 h2; omega
        · intro c hc hW
          exfalso
          have := hW (show b - 1 ∈ KWin k c by simp [KWin]; omega)
          simp at this; omega
        · have d1 : Disjoint (Ico (i - k) (b - 1)) {b} := by simp
          have d2 : Disjoint (range (i - k)) (Ioo b i) := by
            rw [disjoint_left]; intro j h1 h2; simp at h1 h2; omega
          unfold D9Finish2.val
          rw [sum_union d1, sum_union d2, sum_singleton, kG_ge hik]
          rw [range_eq_Ico, range_eq_Ico,
            ← sum_Ico_consecutive _ (show 0 ≤ i - k by omega) (show i - k ≤ b by omega),
            ← sum_Ico_consecutive _ (show i - k ≤ b - 1 by omega) (show b - 1 ≤ b by omega),
            ← sum_Ico_consecutive _ (show i - k ≤ b - 1 by omega) (show b - 1 ≤ i by omega),
            ← sum_Ico_consecutive _ (show b - 1 ≤ b + 1 by omega) (show b + 1 ≤ i by omega)]
          rw [show Ioo b i = Ico (b + 1) i by ext j; simp only [mem_Ioo, mem_Ico]; omega]
          have e1 : ∑ j ∈ Ico (b - 1) b, kG k j = kG k (b - 1) := by
            rw [sum_eq_sum_Ico_succ_bot (by omega), show b - 1 + 1 = b by omega, Ico_self,
              sum_empty, add_zero]
          have e2 : ∑ j ∈ Ico (b - 1) (b + 1), kG k j = kG k (b - 1) + kG k b := by
            rw [sum_Ico_succ_top (by omega), e1]
          rw [e1, e2, kG_lt (by omega : b < k), kG_lt (by omega : b - 1 < k)]
          have : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ']; congr 1; omega
          omega
        · have d2 : Disjoint (range (i - k)) (Ioo b i) := by
            rw [disjoint_left]; intro j h1 h2; simp at h1 h2; omega
          rw [card_union_of_disjoint d2]
          simp
          omega
    · -- `q + 1 ≥ 1`, `J < i < J + k`: the pattern one at `J` becomes a `2`
      have e : (q + 1) * k = q * k + k := by ring
      rw [e] at hJi hlt hne
      obtain ⟨T', B', h1, h2, h3, h4, h5, h6⟩ :=
        ih (i - k) (by omega) q (by omega) (by omega)
      have hJm : (b + (q * k + k)) ∈ Ioo (i - k) i := by simp; omega
      refine ⟨T' ∪ {(b + (q * k + k))}, B' ∪ (Ioo (i - k) i).erase (b + (q * k + k)), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj; simp only [mem_union, mem_singleton] at hj; simp only [mem_range]
        rcases hj with hj | hj
        · have := mem_range.mp (h1 hj); omega
        · omega
      · intro j hj; simp only [mem_union, mem_erase, mem_Ioo] at hj; simp only [mem_range]
        rcases hj with hj | hj
        · have := mem_range.mp (h2 hj); omega
        · omega
      · rw [disjoint_left]; intro j hj1 hj2
        simp only [mem_union, mem_singleton, mem_erase, mem_Ioo] at hj1 hj2
        rcases hj1 with hj1 | hj1
        · have := mem_range.mp (h1 hj1)
          rcases hj2 with hj2 | hj2
          · exact disjoint_left.mp h3 hj1 hj2
          · omega
        · rcases hj2 with hj2 | hj2
          · have := mem_range.mp (h2 hj2); omega
          · omega
      · have := extend (k := k) (m := i - k) (T2 := {(b + (q * k + k))}) (B2 := (Ioo (i - k) i).erase (b + (q * k + k))) h1 h2
          (by intro j hj; simp at hj; simp; omega)
          (by intro j hj; simp at hj ⊢; omega) h4
        intro c hc hW
        exact this c (by omega) hW
      · have dT : Disjoint T' {(b + (q * k + k))} := by
          rw [disjoint_singleton_right]; intro h; have := mem_range.mp (h1 h); omega
        have dB : Disjoint B' ((Ioo (i - k) i).erase (b + (q * k + k))) := by
          rw [disjoint_left]; intro j hj hj'
          have := mem_range.mp (h2 hj); simp at hj'; omega
        have hsplit := val_Ico_split (k := k) (m := i - k) (i := i) (by omega) (by omega) (by omega)
        have herase : val (kG k) ((Ioo (i - k) i).erase (b + (q * k + k))) + kG k (b + (q * k + k)) = val (kG k) (Ioo (i - k) i) := by
          unfold D9Finish2.val; rw [sum_erase_add _ _ hJm]
        have hpv := pat_val hk b q
        have hpv1 := pat_val hk b (q + 1)
        rw [pat_succ, e] at hpv1
        have hn : b + (q * k + k) ∉ pat k b q := by intro h; have := pat_le (by omega) h; omega
        unfold D9Finish2.val at hpv1
        rw [sum_insert hn] at hpv1
        rw [pat_succ, e]
        unfold D9Finish2.val at h5 herase hsplit ⊢
        rw [sum_union dT, sum_union dB, sum_singleton, sum_insert hn]
        omega
      · have hn : b + (q * k + k) ∉ pat k b q := by intro h; have := pat_le (by omega) h; omega
        have dB : Disjoint B' ((Ioo (i - k) i).erase (b + (q * k + k))) := by
          rw [disjoint_left]; intro j hj hj'
          have := mem_range.mp (h2 hj); simp at hj'; omega
        rw [pat_succ, e, card_insert_of_notMem hn, card_union_of_disjoint dB, card_erase_of_mem hJm]
        simp
        omega
  · have hgt : b + q * k + k < i := by omega
    by_cases h2k : i = b + q * k + 2 * k
    · -- Step 1 with `λ = k`: the bottom one continues the pattern
      have e : (q + 1) * k = q * k + k := by ring
      obtain ⟨T', B', h1, h2, h3, h4, h5, h6⟩ :=
        ih (b + q * k + k + 1) (by omega) (q + 1) (by omega) (by omega)
      refine ⟨T', B' ∪ Ioo (b + q * k + k + 1) i, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj; have := mem_range.mp (h1 hj); simp; omega
      · intro j hj; simp at hj ⊢; rcases hj with hj | hj
        · have := mem_range.mp (h2 hj); omega
        · omega
      · rw [disjoint_union_right]; refine ⟨h3, ?_⟩
        rw [disjoint_left]; intro j hj hj'; have := mem_range.mp (h1 hj); simp at hj'; omega
      · have := extend (k := k) (m := b + q * k + k + 1) (T2 := ∅) (B2 := Ioo (b + q * k + k + 1) i) h1 h2 (by simp)
          (by intro j hj; simp at hj ⊢; omega) h4
        intro c hc hW
        exact this c (by omega) (by simpa using hW)
      · have dB : Disjoint B' (Ioo (b + q * k + k + 1) i) := by
          rw [disjoint_left]; intro j hj hj'; have := mem_range.mp (h2 hj); simp at hj'; omega
        have hn : b + (q * k + k) ∉ pat k b q := by intro h; have := pat_le (by omega) h; omega
        rw [pat_succ, e] at h5
        unfold D9Finish2.val at h5 ⊢
        rw [sum_insert hn] at h5
        rw [sum_union dB, kG_ge (by omega : k ≤ i), show i - k = b + q * k + k by omega,
          sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega)]
        have : Ico (b + q * k + k + 1 + 1) i = Ioo (b + q * k + k + 1) i := by
          ext j; simp only [mem_Ioo, mem_Ico]; omega
        rw [this, show b + (q * k + k) = b + q * k + k by ring] at *
        omega
      · have dB : Disjoint B' (Ioo (b + q * k + k + 1) i) := by
          rw [disjoint_left]; intro j hj hj'; have := mem_range.mp (h2 hj); simp at hj'; omega
        have hn : b + (q * k + k) ∉ pat k b q := by intro h; have := pat_le (by omega) h; omega
        rw [pat_succ, e, card_insert_of_notMem hn] at h6
        rw [card_union_of_disjoint dB]
        simp
        omega
    · -- Step 1: (I2) at `i`
      obtain ⟨T', B', h1, h2, h3, h4, h5, h6⟩ :=
        ih (i - k) (by omega) q (by omega) (by omega)
      refine ⟨T', B' ∪ Ioo (i - k) i, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj; have := mem_range.mp (h1 hj); simp; omega
      · intro j hj; simp at hj ⊢; rcases hj with hj | hj
        · have := mem_range.mp (h2 hj); omega
        · omega
      · rw [disjoint_union_right]; refine ⟨h3, ?_⟩
        rw [disjoint_left]; intro j hj hj'; have := mem_range.mp (h1 hj); simp at hj'; omega
      · have := extend (k := k) (m := i - k) (T2 := ∅) (B2 := Ioo (i - k) i) h1 h2 (by simp)
          (by intro j hj; simp at hj ⊢; omega) h4
        intro c hc hW
        exact this c (by omega) (by simpa using hW)
      · have dB : Disjoint B' (Ioo (i - k) i) := by
          rw [disjoint_left]; intro j hj hj'; have := mem_range.mp (h2 hj); simp at hj'; omega
        have hsplit := val_Ico_split (k := k) (m := i - k) (i := i) (by omega) (by omega) (by omega)
        unfold D9Finish2.val at h5 hsplit ⊢
        rw [sum_union dB]
        omega
      · have dB : Disjoint B' (Ioo (i - k) i) := by
          rw [disjoint_left]; intro j hj hj'; have := mem_range.mp (h2 hj); simp at hj'; omega
        rw [card_union_of_disjoint dB]
        simp
        omega

/-- **The converse of `thm:e26-kbonacci` for odd `k`** (proof, "All other n", `k` odd:
the maximal pattern `q`, then Steps 1–2 via `lowOK_odd`).  Every `n` with no fair split is `S_m`
with `m` odd. -/
theorem otherN_odd {k : ℕ} (hk : 2 ≤ k) (hko : Odd k) (n : ℕ) (hnf : ¬ FairSplit k n) :
    ∃ m, n = S k m ∧ Odd m := by
  obtain ⟨hε, hv⟩ := rep_spec hk n
  set ε := rep k n with hεdef
  have hw : Odd ε.card := by
    rcases Nat.even_or_odd ε.card with h | h
    · exact absurd (fair_of_even_w hk n h) hnf
    · exact h
  obtain ⟨b, hbk, hbε, hbelow⟩ := bottom_run hk hε
  -- the first block `(b + sk, b + (s+1)k]` that is not exactly `{b + (s+1)k}`
  have hex : ∃ s, ¬ (b + (s + 1) * k ∈ ε ∧
      ∀ j, b + s * k < j → j < b + (s + 1) * k → j ∉ ε) := by
    refine ⟨ε.sup id, fun h => ?_⟩
    have h1 : b + (ε.sup id + 1) * k ≤ ε.sup id := le_sup (f := id) h.1
    have : (ε.sup id + 1) * 1 ≤ (ε.sup id + 1) * k := Nat.mul_le_mul_left _ (by omega)
    omega
  set q := Nat.find hex with hqdef
  have hgood : ∀ s < q, b + (s + 1) * k ∈ ε ∧
      ∀ j, b + s * k < j → j < b + (s + 1) * k → j ∉ ε := by
    intro s hs; have := Nat.find_min hex hs; simpa using this
  have hpat : ∀ s ≤ q, ε.filter (· ≤ b + s * k) = pat k b s := by
    intro s
    induction s with
    | zero =>
      intro _
      rw [pat_zero]; ext j; simp only [mem_filter, mem_range, zero_mul, add_zero]
      constructor
      · rintro ⟨hj, hjb⟩
        rcases Nat.eq_or_lt_of_le hjb with h | h
        · exact absurd (h ▸ hj) hbε
        · exact h
      · intro hj; exact ⟨hbelow j hj, by omega⟩
    | succ s ih =>
      intro hs
      obtain ⟨g1, g2⟩ := hgood s (by omega)
      rw [pat_succ, ← ih (by omega)]
      have e : (s + 1) * k = s * k + k := by ring
      rw [e] at g1 g2 ⊢
      ext j; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hj, hjb⟩
        by_cases h1 : j ≤ b + s * k
        · exact Or.inr ⟨hj, h1⟩
        · by_cases h2 : j = b + (s * k + k)
          · exact Or.inl h2
          · exact absurd hj (g2 j (by omega) (by omega))
      · rintro (rfl | ⟨hj, hjb⟩)
        · exact ⟨g1, le_rfl⟩
        · exact ⟨hj, by omega⟩
  have hpq := hpat q le_rfl
  have hcard := pat_card (k := k) (by omega) b q
  obtain ⟨r, hr⟩ := hko
  have hpar : Odd (b + q) → Odd (b + q * k) := by
    intro h
    rw [show b + q * k = (b + q) + 2 * (q * r) by rw [hr]; ring]
    exact h.add_even (even_two_mul _)
  by_cases hne : (ε.filter (fun j => b + q * k < j)).Nonempty
  · exfalso
    apply hnf
    rw [← hv]
    set i := (ε.filter (fun j => b + q * k < j)).min' hne with hidef
    have hiε : i ∈ ε := (mem_filter.mp (min'_mem _ hne)).1
    have hJi : b + q * k < i := (mem_filter.mp (min'_mem _ hne)).2
    have hmin : ∀ j ∈ ε, b + q * k < j → i ≤ j :=
      fun j hj hbj => min'_le _ _ (mem_filter.mpr ⟨hj, hbj⟩)
    have hP : ε.filter (· < i) = pat k b q := by
      rw [← hpq]; ext j; simp only [mem_filter]
      constructor
      · rintro ⟨hj, hji⟩
        refine ⟨hj, ?_⟩
        by_contra h; have := hmin j hj (by omega); omega
      · rintro ⟨hj, hjJ⟩; exact ⟨hj, by omega⟩
    have hne' : i ≠ b + q * k + k := by
      intro hik
      apply Nat.find_spec hex
      have e : (q + 1) * k = q * k + k := by ring
      rw [← hqdef, e]
      refine ⟨by rw [show b + (q * k + k) = i by omega]; exact hiε, fun j h1 h2 hj => ?_⟩
      have := hmin j hj h1; omega
    have hL := lowOK_odd hk ⟨r, hr⟩ b hbk i q hJi hne'
    rw [← hP] at hL
    exact glue' hk hε hw hiε hL
  · have hεp : ε = pat k b q := by
      rw [← hpq]; ext j; simp only [mem_filter]
      constructor
      · intro hj; refine ⟨hj, ?_⟩
        by_contra h; exact hne ⟨j, mem_filter.mpr ⟨hj, by omega⟩⟩
      · exact fun h => h.1
    refine ⟨b + q * k, ?_, hpar ?_⟩
    · rw [← hv, hεp, pat_val hk]
    · rw [← hcard, ← hεp]; exact hw

/-- **`KbonacciOtherN k` holds for every `k ≥ 2`.** -/
theorem kbonacciOtherN {k : ℕ} (hk : 2 ≤ k) : KbonacciOtherN k := by
  rcases Nat.even_or_odd k with he | ho
  · exact kbonacciOtherN_even hk he
  · intro n _ hnf
    obtain ⟨m, h1, h2⟩ := otherN_odd hk ho n hnf
    exact ⟨m, h1, h2, fun he => absurd he (Nat.not_even_iff_odd.mpr ho)⟩

/-- **Theorem `thm:e26-kbonacci`** (Mirror Principle in the `k`-step Fibonacci system),
unconditional.

Paper: D9 §3, Theorem \ref{thm:e26-kbonacci}: for `k ≥ 2` and `S_m = G_0 + ⋯ + G_{m-1}`, an
integer `n ≥ 1` has no fair split iff `n = S_m` with `m` odd and, in case `k` is even, `m < k`;
for these `n`, `w(a) + w(n-a)` is odd for every `0 ≤ a ≤ n`.  Full. -/
theorem kbonacci_full {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
    (¬ FairSplit k n ↔ ∃ m, n = S k m ∧ Odd m ∧ (Even k → m < k)) ∧
    (∀ m, n = S k m → Odd m → (Even k → m < k) → ∀ a ≤ n, Odd (wk k a + wk k (n - a))) :=
  kbonacci hk (kbonacciOtherN hk) n hn

end D9Finish4
end DigitSums

#print axioms DigitSums.D9Finish4.glue
#print axioms DigitSums.D9Finish4.otherN_even
#print axioms DigitSums.D9Finish4.lowOK_odd
#print axioms DigitSums.D9Finish4.otherN_odd
#print axioms DigitSums.D9Finish4.kbonacciOtherN
#print axioms DigitSums.D9Finish4.kbonacci_even
#print axioms DigitSums.D9Finish4.kbonacci_full
