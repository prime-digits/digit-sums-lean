import DigitSums.D9Finish2

/-!
# D9: the `k`-step Fibonacci system (work package S3, part A)

Paper: `papers/D9-carries/carries_every_base.tex`, §3 (`sec:e26-balance`), part B.

Imports (not edited): `DigitSums.D9Finish2` and, through it, `D9Finish`, `D9Complete`,
`D9Structure`, `D9Balance`.

* `kG k`: the `k`-bonacci numbers `G_i = 2^i (i < k)`, `G_i = G_{i-1} + ⋯ + G_{i-k} (i ≥ k)`.
* `lem:e26-kbz`(a): `kbz_a` (unique admissible representation), with `val_lt` and `val_inj`.
* `lem:e26-kbz`(b): `kbz_b`.
* `lem:e26-kbv` in the paper's fair-split form: `kbv_fair`.
* `thm:e26-balance`, "In particular" for the `k`-step Fibonacci system: `balance_kbonacci`.
* `cor:e26-mirror`, first sentence, `k`-step Fibonacci system: `mirror_kbonacci`.
* `thm:e26-kbonacci`: see the section at the end of the file.
-/

namespace DigitSums
namespace D9Finish3

open DigitSums.D9 DigitSums.D9Finish2 Finset
open Classical

/-! ## The `k`-bonacci numbers -/

/-- The `k`-bonacci numbers: `G_i = 2^i` for `i < k`, and `G_i = ∑_{i-k ≤ j < i} G_j` for `i ≥ k`. -/
def kG (k : ℕ) (i : ℕ) : ℕ :=
  if i < k then 2 ^ i else ∑ j ∈ (Ico (i - k) i).attach, kG k j.1
termination_by i
decreasing_by exact (mem_Ico.mp j.2).2

theorem kG_lt {k i : ℕ} (h : i < k) : kG k i = 2 ^ i := by
  rw [kG]; simp [h]

theorem kG_ge {k i : ℕ} (h : k ≤ i) : kG k i = ∑ j ∈ Ico (i - k) i, kG k j := by
  rw [kG]; simp only [show ¬ i < k by omega, ↓reduceIte]
  exact sum_attach (Ico (i - k) i) (fun j => kG k j)

/-- Sanity check: for `k = 2`, `G = 1, 2, 3, 5, …` (Zeckendorf). -/
example : kG 2 0 = 1 ∧ kG 2 1 = 2 ∧ kG 2 2 = 3 ∧ kG 2 3 = 5 := by
  have h0 : kG 2 0 = 1 := kG_lt (by norm_num)
  have h1 : kG 2 1 = 2 := kG_lt (by norm_num)
  have h2 : kG 2 2 = 3 := by
    rw [kG_ge (by norm_num), show 2 - 2 = 0 by rfl, ← range_eq_Ico, sum_range_succ,
      sum_range_one, h0, h1]
  refine ⟨h0, h1, h2, ?_⟩
  rw [kG_ge (by norm_num), show 3 - 2 = 1 by rfl, sum_Ico_succ_top (by norm_num),
    sum_Ico_succ_top (by norm_num), Ico_self, sum_empty, h1, h2]

theorem kG_pos {k : ℕ} (hk : 1 ≤ k) (i : ℕ) : 1 ≤ kG k i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.lt_or_ge i k with h | h
    · rw [kG_lt h]; exact Nat.one_le_two_pow
    · rw [kG_ge h]
      calc 1 ≤ kG k (i - 1) := ih _ (by omega)
        _ ≤ _ := single_le_sum (fun _ _ => Nat.zero_le _) (by rw [mem_Ico]; omega)

/-- `G_{L+1} = G_L + ∑_{L+1-k ≤ j < L} G_j` for `L + 1 ≥ k`. -/
theorem kG_succ_split {k L : ℕ} (h : k ≤ L + 1) (hk : 1 ≤ k) :
    kG k (L + 1) = kG k L + ∑ j ∈ Ico (L + 1 - k) L, kG k j := by
  rw [kG_ge h, sum_Ico_succ_top (by omega), add_comm]

theorem sum_two_pow_lt (m : ℕ) : ∑ i ∈ range m, 2 ^ i < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, pow_succ]; omega

theorem sum_kG_small {k L : ℕ} (h : L ≤ k) : ∑ i ∈ range L, kG k i + 1 = 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ, kG_lt (by omega), pow_succ]; have := ih (by omega); omega

theorem kG_le_two {k : ℕ} (hk : 1 ≤ k) (L : ℕ) : kG k (L + 1) ≤ 2 * kG k L := by
  rcases Nat.lt_or_ge (L + 1) k with h | h
  · rw [kG_lt h, kG_lt (by omega), pow_succ]; omega
  · rw [kG_succ_split h hk]
    rcases Nat.lt_or_ge L k with h2 | h2
    · have hL : L + 1 - k = 0 := by omega
      rw [hL, ← range_eq_Ico, kG_lt h2]
      have := sum_kG_small (k := k) (L := L) (by omega)
      omega
    · rw [kG_ge h2]
      have : ∑ j ∈ Ico (L + 1 - k) L, kG k j ≤ ∑ j ∈ Ico (L - k) L, kG k j :=
        sum_le_sum_of_subset (Ico_subset_Ico (by omega) le_rfl)
      omega

theorem kG_lt_succ {k : ℕ} (hk : 2 ≤ k) (L : ℕ) : kG k L < kG k (L + 1) := by
  rcases Nat.lt_or_ge (L + 1) k with h | h
  · rw [kG_lt h, kG_lt (by omega), pow_succ]; have := Nat.one_le_two_pow (n := L); omega
  · rw [kG_succ_split h (by omega)]
    have : kG k (L - 1) ≤ ∑ j ∈ Ico (L + 1 - k) L, kG k j :=
      single_le_sum (fun _ _ => Nat.zero_le _) (by rw [mem_Ico]; omega)
    have := kG_pos (k := k) (by omega) (L - 1)
    omega

theorem kG_strictMono {k : ℕ} (hk : 2 ≤ k) : StrictMono (kG k) :=
  strictMono_nat_of_lt_succ (kG_lt_succ hk)

theorem kG_ge_succ {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : n + 1 ≤ kG k n := by
  induction n with
  | zero => rw [kG_lt (by omega)]; simp
  | succ n ih => have := kG_lt_succ hk n; omega

/-! ## Lemma `lem:e26-kbz`(a) -/

theorem kAdm_mono {k : ℕ} {X Y : Finset ℕ} (hXY : X ⊆ Y) (hY : KAdmS k Y) : KAdmS k X :=
  fun i h => hY i (h.trans hXY)

theorem sub_range_of_not_mem {X : Finset ℕ} {L : ℕ} (hX : X ⊆ range (L + 1)) (hL : L ∉ X) :
    X ⊆ range L := by
  intro i hi
  have := mem_range.mp (hX hi)
  have : i ≠ L := fun h => hL (h ▸ hi)
  rw [mem_range]; omega

theorem erase_sub_range {X : Finset ℕ} {L : ℕ} (hX : X ⊆ range (L + 1)) :
    X.erase L ⊆ range L :=
  sub_range_of_not_mem ((erase_subset _ _).trans hX) (notMem_erase _ _)

theorem val_lt_aux {k : ℕ} (hk : 2 ≤ k) (L : ℕ) :
    (∀ X, X ⊆ range L → KAdmS k X → val (kG k) X < kG k L) ∧
    (∀ r X, 1 ≤ r → r ≤ L → X ⊆ range L → KAdmS k X → ¬ Ico (L - r) L ⊆ X →
      val (kG k) X < ∑ j ∈ Ico (L - r) L, kG k j) := by
  induction L with
  | zero =>
    refine ⟨fun X hX _ => ?_, fun r X h1 h2 => by omega⟩
    have : X = ∅ := by simpa using hX
    subst this; simp [D9Finish2.val, kG_lt (show 0 < k by omega)]
  | succ L ih =>
    obtain ⟨F, H⟩ := ih
    have H' : ∀ r X, 1 ≤ r → r ≤ L + 1 → X ⊆ range (L + 1) → KAdmS k X →
        ¬ Ico (L + 1 - r) (L + 1) ⊆ X → val (kG k) X < ∑ j ∈ Ico (L + 1 - r) (L + 1), kG k j := by
      intro r X hr1 hrL hX hadm hnot
      rw [sum_Ico_succ_top (by omega)]
      by_cases hL : L ∈ X
      · have hr2 : 2 ≤ r := by
          by_contra hc
          apply hnot
          intro i hi
          rw [mem_Ico] at hi
          have : i = L := by omega
          exact this ▸ hL
        have hv : val (kG k) X = kG k L + val (kG k) (X.erase L) := by
          unfold D9Finish2.val; rw [add_sum_erase _ _ hL]
        have hn' : ¬ Ico (L - (r - 1)) L ⊆ X.erase L := by
          intro hsub
          apply hnot
          intro i hi
          rw [mem_Ico] at hi
          by_cases hiL : i = L
          · exact hiL ▸ hL
          · exact mem_of_mem_erase (hsub (by rw [mem_Ico]; omega))
        have := H (r - 1) (X.erase L) (by omega) (by omega) (erase_sub_range hX)
          (kAdm_mono (erase_subset _ _) hadm) hn'
        rw [show L - (r - 1) = L + 1 - r by omega] at this
        omega
      · have := F X (sub_range_of_not_mem hX hL) hadm
        omega
    refine ⟨fun X hX hadm => ?_, H'⟩
    rcases Nat.lt_or_ge (L + 1) k with h | h
    · rw [kG_lt h]
      have h1 : val (kG k) X ≤ ∑ i ∈ range (L + 1), kG k i :=
        sum_le_sum_of_subset hX
      have := sum_kG_small (k := k) (L := L + 1) (by omega)
      omega
    · rw [kG_ge h]
      refine H' k X (by omega) h hX hadm ?_
      intro hsub
      apply hadm (L + 1 - k)
      unfold KWin
      rw [show L + 1 - k + k = L + 1 by omega]
      exact hsub

/-- An admissible sequence supported on `[0, L-1]` has value `< G_L` (`lem:e26-kbz`, proof). -/
theorem val_lt {k : ℕ} (hk : 2 ≤ k) {L : ℕ} {X : Finset ℕ} (hX : X ⊆ range L)
    (hadm : KAdmS k X) : val (kG k) X < kG k L :=
  (val_lt_aux hk L).1 X hX hadm

theorem val_insert {X : Finset ℕ} {L : ℕ} (G : ℕ → ℕ) (hL : L ∉ X) :
    val G (insert L X) = G L + val G X := by
  unfold D9Finish2.val; rw [sum_insert hL]

/-- Distinct admissible sequences have distinct values (`lem:e26-kbz`(a), uniqueness). -/
theorem val_inj_aux {k : ℕ} (hk : 2 ≤ k) (L : ℕ) : ∀ X Y, X ⊆ range L → Y ⊆ range L →
    KAdmS k X → KAdmS k Y → val (kG k) X = val (kG k) Y → X = Y := by
  induction L with
  | zero =>
    intro X Y hX hY _ _ _
    have h1 : X = ∅ := by simpa using hX
    have h2 : Y = ∅ := by simpa using hY
    rw [h1, h2]
  | succ L ih =>
    intro X Y hX hY haX haY hv
    by_cases hLX : L ∈ X <;> by_cases hLY : L ∈ Y
    · have e1 : val (kG k) X = kG k L + val (kG k) (X.erase L) := by
        unfold D9Finish2.val; rw [add_sum_erase _ _ hLX]
      have e2 : val (kG k) Y = kG k L + val (kG k) (Y.erase L) := by
        unfold D9Finish2.val; rw [add_sum_erase _ _ hLY]
      have := ih _ _ (erase_sub_range hX) (erase_sub_range hY)
        (kAdm_mono (erase_subset _ _) haX) (kAdm_mono (erase_subset _ _) haY) (by omega)
      rw [← insert_erase hLX, ← insert_erase hLY, this]
    · exfalso
      have := val_lt hk (sub_range_of_not_mem hY hLY) haY
      have : kG k L ≤ val (kG k) X := single_le_sum (fun _ _ => Nat.zero_le _) hLX
      omega
    · exfalso
      have := val_lt hk (sub_range_of_not_mem hX hLX) haX
      have : kG k L ≤ val (kG k) Y := single_le_sum (fun _ _ => Nat.zero_le _) hLY
      omega
    · exact ih _ _ (sub_range_of_not_mem hX hLX) (sub_range_of_not_mem hY hLY) haX haY hv

/-- Every `n < G_L` is the value of an admissible sequence supported on `[0, L-1]`. -/
theorem val_surj {k : ℕ} (hk : 2 ≤ k) (L : ℕ) : ∀ n, n < kG k L →
    ∃ X, X ⊆ range L ∧ KAdmS k X ∧ val (kG k) X = n := by
  induction L with
  | zero =>
    intro n hn
    rw [kG_lt (by omega)] at hn
    refine ⟨∅, by simp, fun i h => ?_, by simp [D9Finish2.val]; omega⟩
    have : i ∈ KWin k i := by unfold KWin; rw [mem_Ico]; omega
    exact absurd (h this) (notMem_empty _)
  | succ L ih =>
    intro n hn
    by_cases hnL : n < kG k L
    · obtain ⟨X, hX, ha, hv⟩ := ih n hnL
      exact ⟨X, hX.trans (range_subset_range.mpr (by omega)), ha, hv⟩
    · have h2 := kG_le_two (k := k) (by omega) L
      obtain ⟨Y, hY, ha, hv⟩ := ih (n - kG k L) (by omega)
      have hLY : L ∉ Y := fun h => by simpa using hY h
      refine ⟨insert L Y, ?_, ?_, ?_⟩
      · intro i hi
        rw [mem_insert] at hi
        rcases hi with rfl | hi
        · simp
        · have := mem_range.mp (hY hi); rw [mem_range]; omega
      · intro i hW
        by_cases hLW : L ∈ KWin k i
        · unfold KWin at hLW hW
          rw [mem_Ico] at hLW
          have htop : i + k - 1 ∈ insert L Y := hW (by rw [mem_Ico]; omega)
          have htop' : i + k - 1 ≤ L := by
            rw [mem_insert] at htop
            rcases htop with h | h
            · omega
            · have := mem_range.mp (hY h); omega
          have hik : i + k = L + 1 := by omega
          have hsub : Ico i L ⊆ Y := by
            intro j hj
            have := hW (show j ∈ Ico i (i + k) by rw [mem_Ico] at hj ⊢; omega)
            rw [mem_insert] at this
            rcases this with h | h
            · rw [mem_Ico] at hj; omega
            · exact h
          have hle : ∑ j ∈ Ico i L, kG k j ≤ val (kG k) Y := sum_le_sum_of_subset hsub
          have hs := kG_succ_split (k := k) (L := L) (by omega) (by omega)
          rw [show L + 1 - k = i by omega] at hs
          omega
        · apply ha i
          intro j hj
          have := hW hj
          rw [mem_insert] at this
          rcases this with h | h
          · exact absurd (h ▸ hj) hLW
          · exact h
      · rw [val_insert _ hLY]; omega

/-- **Lemma `lem:e26-kbz`(a).**

Paper: D9 §3, Lemma \ref{lem:e26-kbz}(a) (label lem:e26-kbz).  For `k ≥ 2` and `G` the
`k`-bonacci numbers, every integer `n ≥ 0` is `val(x)` for exactly one admissible `x` (a finite
`0/1` sequence, given by its support `X`, with no `k` consecutive ones).  Full. -/
theorem kbz_a {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : ∃! X, KAdmS k X ∧ val (kG k) X = n := by
  obtain ⟨X, -, ha, hv⟩ := val_surj hk n n (by have := kG_ge_succ hk n; omega)
  refine ⟨X, ⟨ha, hv⟩, fun Y ⟨hY, hYv⟩ => ?_⟩
  have h1 := support_bound (kG_strictMono hk) (kG_pos (by omega) 0) (le_of_eq hYv)
  have h2 := support_bound (kG_strictMono hk) (kG_pos (by omega) 0) (le_of_eq hv)
  exact val_inj_aux hk (n + 1) Y X h1 h2 hY ha (by rw [hv, hYv])

/-- The admissible representation of `n` (`k ≥ 2`). -/
noncomputable def rep (k n : ℕ) : Finset ℕ :=
  if hk : 2 ≤ k then Classical.choose (kbz_a hk n).exists else ∅

theorem rep_spec {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : KAdmS k (rep k n) ∧ val (kG k) (rep k n) = n := by
  unfold rep; simp only [hk, ↓reduceDIte]; exact Classical.choose_spec (kbz_a hk n).exists

theorem rep_unique {k : ℕ} (hk : 2 ≤ k) {n : ℕ} {X : Finset ℕ} (hX : KAdmS k X)
    (hv : val (kG k) X = n) : X = rep k n :=
  (kbz_a hk n).unique ⟨hX, hv⟩ (rep_spec hk n)

/-- `w(n)`: the number of terms in the `k`-step Fibonacci representation of `n`. -/
noncomputable def wk (k n : ℕ) : ℕ := (rep k n).card

/-! ## Lemma `lem:e26-kbz`(b) -/

theorem window_sub_range {k i : ℕ} {d : Finset ℕ} (h : KWin k i ⊆ d) (hk : 1 ≤ k) :
    i ∈ range (d.sup id + 1) := by
  have : i ∈ d := h (by unfold KWin; rw [mem_Ico]; omega)
  have := le_sup (f := id) this
  rw [mem_range]; simp at this; omega

/-- **Lemma `lem:e26-kbz`(b).**

Paper: D9 §3, Lemma \ref{lem:e26-kbz}(b).  For `k ≥ 2`: if `d` is a finitely supported `0/1`
sequence (support `d`) with `val(d) = n`, then `|d| ≡ w(n) (mod k-1)`.  Full; the proof is the
paper's reduction (replace the top `k` ones of a maximal run by one just above them). -/
theorem kbz_b {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (d : Finset ℕ) (hd : val (kG k) d = n) :
    d.card ≡ wk k n [MOD (k - 1)] := by
  induction h : d.card using Nat.strong_induction_on generalizing d with
  | _ c ih =>
    by_cases hadm : KAdmS k d
    · rw [← h, wk, ← rep_unique hk hadm hd]
    · unfold KAdmS at hadm
      push Not at hadm
      obtain ⟨i, hi⟩ := hadm
      set S := (range (d.sup id + 1)).filter (fun i => KWin k i ⊆ d) with hS
      have hne : S.Nonempty := ⟨i, mem_filter.mpr ⟨window_sub_range hi (by omega), hi⟩⟩
      set i0 := S.max' hne
      have hi0 : KWin k i0 ⊆ d := (mem_filter.mp (S.max'_mem hne)).2
      have htop : i0 + k ∉ d := by
        intro hin
        have hW : KWin k (i0 + 1) ⊆ d := by
          intro j hj
          unfold KWin at hj hi0
          rw [mem_Ico] at hj
          by_cases hj' : j = i0 + k
          · exact hj' ▸ hin
          · exact hi0 (by rw [mem_Ico]; omega)
        have : i0 + 1 ∈ S := mem_filter.mpr ⟨window_sub_range hW (by omega), hW⟩
        have := S.le_max' _ this
        omega
      set W := KWin k i0
      have hWcard : W.card = k := by simp [W, KWin]
      set d' := insert (i0 + k) (d \ W)
      have hnotin : i0 + k ∉ d \ W := fun h' => htop (mem_sdiff.mp h').1
      have hcard : d'.card + (k - 1) = d.card := by
        rw [card_insert_of_notMem hnotin, card_sdiff_of_subset hi0, hWcard]
        have : k ≤ d.card := hWcard ▸ card_le_card hi0
        omega
      have hval : val (kG k) d' = n := by
        rw [val_insert _ hnotin, kG_ge (by omega), show i0 + k - k = i0 by omega, ← hd]
        unfold D9Finish2.val
        rw [← sum_sdiff hi0, add_comm]
        rfl
      have := ih d'.card (by omega) d' hval rfl
      rw [← h, ← hcard]
      exact (Nat.add_mod_right _ _).trans this

/-! ## Lemma `lem:e26-kbv`, fair-split form -/

/-- `n` has a fair split: some `0 ≤ a ≤ n` with `w(a) = w(n-a)`. -/
def FairSplit (k n : ℕ) : Prop := ∃ a ≤ n, wk k a = wk k (n - a)

theorem fair_iff_pairs {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    FairSplit k n ↔
      ∃ X Y, KAdmS k X ∧ KAdmS k Y ∧ val (kG k) X + val (kG k) Y = n ∧ X.card = Y.card := by
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨rep k a, rep k (n - a), (rep_spec hk a).1, (rep_spec hk _).1, ?_, h⟩
    rw [(rep_spec hk a).2, (rep_spec hk _).2]; omega
  · rintro ⟨X, Y, hX, hY, hv, hc⟩
    refine ⟨val (kG k) X, by omega, ?_⟩
    unfold wk
    rw [← rep_unique hk hX rfl, ← rep_unique hk hY (show val (kG k) Y = n - val (kG k) X by omega)]
    exact hc

/-- **Lemma `lem:e26-kbv`**, in the paper's form.

Paper: D9 §3, Lemma \ref{lem:e26-kbv}.  For `k ≥ 2` and the `k`-bonacci numbers: `n` has a
fair split iff `n = val(d)` for a valid `d` (`T = {d = 2}`, `B = {d = 1}`, `val d = 2 val T +
val B`) with `∑ d_i ≡ |B|` even.  Full: `D9Finish2.kbv` (pair form) plus `kbz_a`. -/
theorem kbv_fair {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    FairSplit k n ↔ ∃ T B, ValidTB k T B ∧ 2 * val (kG k) T + val (kG k) B = n ∧ Even B.card :=
  (fair_iff_pairs hk n).trans (kbv k (kG k) n)

/-! ## The Balance Law and the Mirror Principle in the `k`-step Fibonacci system -/

/-- The family of all intervals `[p, p+k)` of length `k`. -/
def KIv (k : ℕ) : Set (ℕ × ℕ) := {I | I.2 = I.1 + k}

theorem inL_KIv (k : ℕ) (X : Finset ℕ) : InL (KIv k) X ↔ KAdmS k X := by
  constructor
  · intro h i hW
    apply h (i, i + k) rfl
    intro j h1 h2
    exact hW (by unfold KWin; rw [mem_Ico]; exact ⟨h1, h2⟩)
  · intro h I hI hall
    apply h I.1
    intro j hj
    unfold KWin at hj; rw [mem_Ico] at hj
    exact hall j hj.1 (by rw [show I.2 = I.1 + k from hI]; exact hj.2)

/-- `N(n;D) = #{0 ≤ a ≤ n : w(a) - w(n-a) = D}` in the `k`-step Fibonacci system. -/
theorem NR_kbonacci {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (D : ℤ) :
    NR (kG k) (KIv k) n D =
      ((range (n + 1)).filter (fun a => (wk k a : ℤ) - wk k (n - a) = D)).card := by
  have hsb := fun {X : Finset ℕ} {m : ℕ} (h : val (kG k) X ≤ m) =>
    support_bound (kG_strictMono hk) (kG_pos (by omega) 0) h
  unfold NR NU
  apply card_nbij' (fun XY => val (kG k) XY.1) (fun a => (rep k a, rep k (n - a)))
  · intro XY hXY
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product, mem_powerset] at hXY
    obtain ⟨-, h1, h2, h3, h4⟩ := hXY
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range]
    refine ⟨by omega, ?_⟩
    rw [inL_KIv] at h1 h2
    unfold wk
    rw [← rep_unique hk h1 rfl, ← rep_unique hk h2 (show val (kG k) XY.2 = n - val (kG k) XY.1 by omega)]
    exact h4
  · intro a ha
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at ha
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product, mem_powerset, inL_KIv]
    refine ⟨⟨hsb (by rw [(rep_spec hk a).2]; omega), hsb (by rw [(rep_spec hk _).2]; omega)⟩,
      (rep_spec hk a).1, (rep_spec hk _).1, ?_, ha.2⟩
    rw [(rep_spec hk a).2, (rep_spec hk _).2]; omega
  · intro XY hXY
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product, mem_powerset] at hXY
    obtain ⟨-, h1, h2, h3, -⟩ := hXY
    rw [inL_KIv] at h1 h2
    ext1
    · exact (rep_unique hk h1 rfl).symm
    · exact (rep_unique hk h2 (show val (kG k) XY.2 = n - val (kG k) XY.1 by omega)).symm
  · intro a _
    exact (rep_spec hk a).2

/-- **Theorem `thm:e26-balance`, "In particular", `k`-step Fibonacci system.**

Paper: D9 §3, Theorem \ref{thm:e26-balance}, last sentence, for `w` the number of terms in the
`k`-step Fibonacci representation: `D ↦ #{0 ≤ a ≤ n : w(a) - w(n-a) = D}` is peaked.  Full
(from `D9Finish2.balance_law_R_paper`, `kbz_a` and `NR_kbonacci`). -/
theorem balance_kbonacci {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Peaked (fun D => ((range (n + 1)).filter (fun a => (wk k a : ℤ) - wk k (n - a) = D)).card) := by
  have := balance_law_R_paper (kG k) (KIv k) n
  have e : NR (kG k) (KIv k) n = fun D =>
      ((range (n + 1)).filter (fun a => (wk k a : ℤ) - wk k (n - a) = D)).card :=
    funext (NR_kbonacci hk n)
  rwa [e] at this

/-- **Corollary `cor:e26-mirror`, first sentence, `k`-step Fibonacci system.**

Paper: D9 §3, Corollary \ref{cor:e26-mirror}: `n` has a fair split iff it has a split
`(a, n-a)` with `w(a) + w(n-a)` even.  Full, for `w` the `k`-step Fibonacci term count. -/
theorem mirror_kbonacci {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    FairSplit k n ↔ ∃ a ≤ n, Even (wk k a + wk k (n - a)) := by
  constructor
  · rintro ⟨a, ha, h⟩; exact ⟨a, ha, ⟨wk k a, by omega⟩⟩
  · rintro ⟨a, ha, ⟨j, hj⟩⟩
    have hP := balance_kbonacci hk n
    have hle := hP.le_of_abs (A := 0) (B := (wk k a : ℤ) - wk k (n - a)) (by simp) (by omega)
    have hpos : 0 < ((range (n + 1)).filter
        (fun b => (wk k b : ℤ) - wk k (n - b) = (wk k a : ℤ) - wk k (n - a))).card :=
      card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩⟩
    obtain ⟨b, hb⟩ := card_pos.mp (lt_of_lt_of_le hpos hle)
    rw [mem_filter, mem_range] at hb
    exact ⟨b, by omega, by omega⟩

/-! ## Theorem `thm:e26-kbonacci` -/

/-- `S_m = G_0 + G_1 + ⋯ + G_{m-1}`. -/
def S (k m : ℕ) : ℕ := ∑ i ∈ range m, kG k i

theorem kG_fib {k : ℕ} (hk : 2 ≤ k) {i : ℕ} (hi : 1 ≤ i) : kG k i + kG k (i - 1) ≤ kG k (i + 1) := by
  rcases Nat.lt_or_ge (i + 1) k with h | h
  · rw [kG_lt h, kG_lt (by omega), kG_lt (by omega)]
    have : 2 ^ (i - 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ]; omega
  · rw [kG_succ_split h (by omega)]
    have : kG k (i - 1) ≤ ∑ j ∈ Ico (i + 1 - k) i, kG k j :=
      single_le_sum (fun _ _ => Nat.zero_le _) (by rw [mem_Ico]; omega)
    omega

theorem S_add_le {k : ℕ} (hk : 2 ≤ k) (m : ℕ) : S k m + kG k 1 ≤ kG k (m + 1) := by
  induction m with
  | zero => simp [S]
  | succ m ih =>
    unfold S at ih ⊢
    rw [sum_range_succ]
    have := kG_fib hk (i := m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at this
    omega

/-- Elements of an admissible-free `0/1` sequence of value `< G_m` lie below `m`. -/
theorem sub_range_of_val_lt {k : ℕ} (hk : 2 ≤ k) {X : Finset ℕ} {m : ℕ}
    (h : val (kG k) X < kG k m) : X ⊆ range m := by
  intro j hj
  have : kG k j ≤ val (kG k) X := single_le_sum (fun _ _ => Nat.zero_le _) hj
  rw [mem_range]
  exact (kG_strictMono hk).lt_iff_lt.mp (by omega)

/-- The parity step of `thm:e26-kbonacci` for `k` odd: if `val x + val y = S_m` for `0/1`
sequences `x, y` (not necessarily admissible), then `|x| + |y| ≡ m (mod 2)`. -/
theorem card_parity_S {k : ℕ} (hk : 2 ≤ k) (hko : Odd k) (m : ℕ) (X Y : Finset ℕ)
    (hv : val (kG k) X + val (kG k) Y = S k m) : (X.card + Y.card) % 2 = m % 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : val (kG k) X + val (kG k) Y = 0 := by simpa [S] using hv
    have h1 : X = ∅ := by
      by_contra hne
      obtain ⟨j, hj⟩ := nonempty_of_ne_empty hne
      have : kG k j ≤ val (kG k) X := single_le_sum (fun _ _ => Nat.zero_le _) hj
      have := kG_pos (k := k) (by omega) j; omega
    have h2 : Y = ∅ := by
      by_contra hne
      obtain ⟨j, hj⟩ := nonempty_of_ne_empty hne
      have : kG k j ≤ val (kG k) Y := single_le_sum (fun _ _ => Nat.zero_le _) hj
      have := kG_pos (k := k) (by omega) j; omega
    simp [h1, h2]
  have hSm : S k m + kG k 1 ≤ kG k (m + 1) := S_add_le hk m
  have hSm' : S k (m - 1) + kG k 1 ≤ kG k m := by
    have := S_add_le hk (m - 1); rwa [Nat.sub_add_cancel hm] at this
  have hSdef : S k m = S k (m - 1) + kG k (m - 1) := by
    unfold S; conv_lhs => rw [show m = m - 1 + 1 by omega]
    rw [sum_range_succ]
  have hG1 := kG_pos (k := k) (by omega) 1
  have hX : X ⊆ range (m + 1) := sub_range_of_val_lt hk (by omega)
  have hY : Y ⊆ range (m + 1) := sub_range_of_val_lt hk (by omega)
  have hXY : X ∩ Y ⊆ range m := by
    intro j hj
    rw [mem_inter] at hj
    have := mem_range.mp (hX hj.1)
    rw [mem_range]
    by_contra hc
    have hjm : j = m := by omega
    subst hjm
    have h1 : kG k j ≤ val (kG k) X := single_le_sum (fun _ _ => Nat.zero_le _) hj.1
    have h2 : kG k j ≤ val (kG k) Y := single_le_sum (fun _ _ => Nat.zero_le _) hj.2
    have := kG_strictMono hk (show j - 1 < j by omega)
    omega
  set R := range m
  set P := (X ∩ Y) ∪ ((X ∪ Y) \ R)
  set Q := R \ (X ∪ Y)
  have hdisj : Disjoint (X ∩ Y) ((X ∪ Y) \ R) :=
    disjoint_left.mpr fun j h1 h2 => (mem_sdiff.mp h2).2 (hXY h1)
  -- values
  have vU : val (kG k) X + val (kG k) Y = val (kG k) (X ∪ Y) + val (kG k) (X ∩ Y) := by
    unfold D9Finish2.val; rw [sum_union_inter]
  have vU2 : val (kG k) (X ∪ Y) = val (kG k) ((X ∪ Y) ∩ R) + val (kG k) ((X ∪ Y) \ R) := by
    unfold D9Finish2.val; exact (sum_inter_add_sum_sdiff _ _ _).symm
  have vR : val (kG k) R = val (kG k) ((X ∪ Y) ∩ R) + val (kG k) Q := by
    unfold D9Finish2.val
    rw [inter_comm]; exact (sum_inter_add_sum_sdiff _ _ _).symm
  have vP : val (kG k) P = val (kG k) (X ∩ Y) + val (kG k) ((X ∪ Y) \ R) := by
    unfold D9Finish2.val; rw [sum_union hdisj]
  have hvPQ : val (kG k) P = val (kG k) Q := by
    have : val (kG k) R = S k m := rfl
    omega
  -- cards
  have cU : X.card + Y.card = (X ∪ Y).card + (X ∩ Y).card := (card_union_add_card_inter X Y).symm
  have cU2 : (X ∪ Y).card = ((X ∪ Y) ∩ R).card + ((X ∪ Y) \ R).card := by
    rw [add_comm, card_sdiff_add_card_inter]
  have cR : R.card = ((X ∪ Y) ∩ R).card + Q.card := by
    rw [inter_comm, add_comm, card_sdiff_add_card_inter]
  have cP : P.card = (X ∩ Y).card + ((X ∪ Y) \ R).card := card_union_of_disjoint hdisj
  have hRc : R.card = m := card_range m
  have h1 := kbz_b hk (val (kG k) Q) P hvPQ
  have h2 := kbz_b hk (val (kG k) Q) Q rfl
  have hPQ : P.card ≡ Q.card [MOD (k - 1)] := h1.trans h2.symm
  obtain ⟨j, hj⟩ := hko
  have hk1 : k - 1 = 2 * j := by omega
  rw [hk1] at hPQ
  have := Nat.ModEq.of_mul_right j hPQ
  unfold Nat.ModEq at this
  omega

/-- **Theorem `thm:e26-kbonacci`, the numbers `S_m`.**

Paper: D9 §3, Theorem \ref{thm:e26-kbonacci}, the direction "these `n` have no fair split" and
its last sentence: if `m` is odd and either `m < k` or `k` is odd, then `w(a) + w(S_m - a)` is
odd for every `0 ≤ a ≤ S_m`.  Full.  (For `m < k` the paper's no-carry argument is replaced by
the complement `range m \ x`; for `k` odd it is the paper's argument via `lem:e26-kbz`(b),
`card_parity_S`.) -/
theorem kbonacci_S_odd {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hm : Odd m) (hkm : m < k ∨ Odd k) :
    ∀ a ≤ S k m, Odd (wk k a + wk k (S k m - a)) := by
  intro a ha
  rcases hkm with hlt | hko
  · -- every subset of `range m` is admissible, and the two parts are complementary
    have hSm : S k m + 1 = kG k m := by rw [kG_lt hlt]; exact sum_kG_small (by omega)
    have hXr : rep k a ⊆ range m :=
      sub_range_of_val_lt hk (by rw [(rep_spec hk a).2]; omega)
    have hadmC : KAdmS k (range m \ rep k a) := by
      intro i hW
      have := card_le_card (hW.trans sdiff_subset)
      simp [KWin] at this; omega
    have hvC : val (kG k) (range m \ rep k a) = S k m - a := by
      have e1 := sum_sdiff (f := kG k) hXr
      have e2 : ∑ i ∈ rep k a, kG k i = a := (rep_spec hk a).2
      show ∑ i ∈ range m \ rep k a, kG k i = ∑ i ∈ range m, kG k i - a
      omega
    have := rep_unique hk hadmC hvC
    unfold wk
    rw [← this, card_sdiff_of_subset hXr, card_range]
    have : (rep k a).card ≤ m := by simpa using card_le_card hXr
    obtain ⟨j, hj⟩ := hm
    exact ⟨(rep k a).card + j - (rep k a).card, by omega⟩
  · have := card_parity_S hk hko m (rep k a) (rep k (S k m - a))
      (by rw [(rep_spec hk a).2, (rep_spec hk _).2]; omega)
    unfold wk
    rw [Nat.odd_iff, this, ← Nat.odd_iff]; exact hm

/-- `thm:e26-kbonacci`, "if" direction: these `S_m` have no fair split. -/
theorem kbonacci_S_noFair {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hm : Odd m) (hkm : m < k ∨ Odd k) :
    ¬ FairSplit k (S k m) := by
  rintro ⟨a, ha, h⟩
  have := kbonacci_S_odd hk hm hkm a ha
  rw [h] at this
  exact (Nat.not_odd_iff_even.mpr ⟨_, rfl⟩) this

/-- `thm:e26-kbonacci`, "All other n", first case: if `w(n)` is even, `n` has a fair split
(`lem:e26-kbv` with `d = ε`). -/
theorem fair_of_even_w {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (h : Even (wk k n)) : FairSplit k n := by
  rw [kbv_fair hk]
  refine ⟨∅, rep k n, ⟨disjoint_empty_left _, fun i hW => ?_⟩, ?_, h⟩
  · exact absurd (by simpa using hW) ((rep_spec hk n).1 i)
  · simp only [D9Finish2.val, sum_empty, mul_zero, zero_add]; exact (rep_spec hk n).2

/-- The remaining direction of `thm:e26-kbonacci` ("All other `n`" with `w(n)` odd: cases
(E1)–(E3) for even `k`, Steps 1–2 for odd `k`), taken as a hypothesis: every `n ≥ 1` with no
fair split is `S_m` with `m` odd and, if `k` is even, `m < k`.  Not formalized (time). -/
def KbonacciOtherN (k : ℕ) : Prop :=
  ∀ n, 1 ≤ n → ¬ FairSplit k n → ∃ m, n = S k m ∧ Odd m ∧ (Even k → m < k)

/-- **Theorem `thm:e26-kbonacci`** (full statement), conditional on `KbonacciOtherN k`.

Paper: D9 §3, Theorem \ref{thm:e26-kbonacci}: for `k ≥ 2`, `n ≥ 1` has no fair split iff
`n = S_m` with `m` odd and, in case `k` is even, `m < k`; for these `n`, `w(a) + w(n-a)` is odd
for every `a`.  The "if" direction and the last sentence are proved (`kbonacci_S_odd`); the
"only if" direction is the hypothesis `KbonacciOtherN k`. -/
theorem kbonacci {k : ℕ} (hk : 2 ≤ k) (hOther : KbonacciOtherN k) (n : ℕ) (hn : 1 ≤ n) :
    (¬ FairSplit k n ↔ ∃ m, n = S k m ∧ Odd m ∧ (Even k → m < k)) ∧
    (∀ m, n = S k m → Odd m → (Even k → m < k) → ∀ a ≤ n, Odd (wk k a + wk k (n - a))) := by
  have key : ∀ m, Odd m → (Even k → m < k) → (m < k ∨ Odd k) := by
    intro m _ h
    rcases Nat.even_or_odd k with he | ho
    · exact Or.inl (h he)
    · exact Or.inr ho
  refine ⟨⟨hOther n hn, ?_⟩, ?_⟩
  · rintro ⟨m, rfl, hm, hkm⟩
    exact kbonacci_S_noFair hk hm (key m hm hkm)
  · rintro m rfl hm hkm
    exact kbonacci_S_odd hk hm (key m hm hkm)

end D9Finish3
end DigitSums
#print axioms DigitSums.D9Finish3.kbz_a
#print axioms DigitSums.D9Finish3.kbz_b
#print axioms DigitSums.D9Finish3.val_lt
#print axioms DigitSums.D9Finish3.val_inj_aux
#print axioms DigitSums.D9Finish3.val_surj
#print axioms DigitSums.D9Finish3.kbv_fair
#print axioms DigitSums.D9Finish3.NR_kbonacci
#print axioms DigitSums.D9Finish3.balance_kbonacci
#print axioms DigitSums.D9Finish3.mirror_kbonacci
#print axioms DigitSums.D9Finish3.card_parity_S
#print axioms DigitSums.D9Finish3.kbonacci_S_odd
#print axioms DigitSums.D9Finish3.kbonacci_S_noFair
#print axioms DigitSums.D9Finish3.fair_of_even_w
#print axioms DigitSums.D9Finish3.kbonacci
