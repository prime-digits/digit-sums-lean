import DigitSums.D5TheoremJtop

/-!
# D5, Lemma A^mix, Proposition B^mix and Theorem J^mix (package B4, part 2)

Paper: `papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex` (staged copy in
`notes/round4-2026-11-25/papers-staging/D5-prime-plus-integer/`), Section `sec:mixed` ("Long runs
that fill a small proportion of the lowest digits").

* Runs: `IsRun n Q p k` (a maximal block of equal binary digits of `n` among the positions
  `0, …, Q - 1`), `RLong n Q R j` (`j` lies in a run of length `> R`), `NR n Q R κ λ` (the number of
  `R`-long positions among `κ, …, κ + λ - 1`) and `MR n Q R κ λ` (the number of runs of length `> R`
  that contain one of these positions): the paper's `N_R(κ,λ)` and `M_R(κ,λ)`.
* `lemmaAmix`: Lemma A^mix.
* `propBmix`: Proposition B^mix, from Theorem U* (`UstarFinal.thmUstar`) with the decay function
  `γ_x` that is at most `0` below `λ_x`.
* `theoremJmix_of_PropFAt`, `theoremJmix`, `theoremJmix_of_Vinogradov`: Theorem J^mix.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.D5TheoremJmix

open Finset Real ArithmeticFunction DigitSums Chebyshev DigitSums.D5TheoremG DigitSums.D5TheoremJ
  DigitSums.D5TheoremJtop

/-! ### Runs -/

/-- `(p, k)` is a run of `n` among the positions `0, …, Q - 1`: the `k ≥ 1` digits at positions
`p, …, p + k - 1 < Q` are equal, and the block is maximal (the digit below `p`, if `p > 0`, and the
digit at `p + k`, if `p + k < Q`, differ from them). -/
def IsRun (n Q p k : ℕ) : Prop :=
  1 ≤ k ∧ p + k ≤ Q ∧ (∀ i < k, bit n (p + i) = bit n p) ∧
    (p = 0 ∨ bit n (p - 1) ≠ bit n p) ∧ (p + k = Q ∨ bit n (p + k) ≠ bit n p)

/-- The position `j` is `R`-long: it lies in a run of `n` (positions `0, …, Q - 1`) of length
greater than `R`. -/
def RLong (n Q R j : ℕ) : Prop :=
  ∃ pk : ℕ × ℕ, IsRun n Q pk.1 pk.2 ∧ R < pk.2 ∧ pk.1 ≤ j ∧ j < pk.1 + pk.2

open Classical in
/-- `N_R(κ, λ)`: the number of `R`-long positions among `κ, …, κ + λ - 1`. -/
noncomputable def NR (n Q R κ lam : ℕ) : ℕ := ((Ico κ (κ + lam)).filter (fun j => RLong n Q R j)).card

open Classical in
/-- The runs of length greater than `R` that contain one of the positions `κ, …, κ + λ - 1`. -/
noncomputable def Mset (n Q R κ lam : ℕ) : Finset (ℕ × ℕ) :=
  (range Q ×ˢ range (Q + 1)).filter (fun pk => IsRun n Q pk.1 pk.2 ∧ R < pk.2 ∧
    ∃ j ∈ Ico κ (κ + lam), pk.1 ≤ j ∧ j < pk.1 + pk.2)

/-- `M_R(κ, λ)`: the number of runs of `n` of length greater than `R` that contain one of the
positions `κ, …, κ + λ - 1`. -/
noncomputable def MR (n Q R κ lam : ℕ) : ℕ := (Mset n Q R κ lam).card

theorem mem_Mset {n Q R κ lam : ℕ} {pk : ℕ × ℕ} :
    pk ∈ Mset n Q R κ lam ↔ IsRun n Q pk.1 pk.2 ∧ R < pk.2 ∧
      ∃ j ∈ Ico κ (κ + lam), pk.1 ≤ j ∧ j < pk.1 + pk.2 := by
  classical
  unfold Mset
  rw [mem_filter, mem_product, mem_range, mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩ <;> have := h.1.1 <;> have := h.1.2.1 <;> omega

/-- A block of `k ≥ 1` equal digits at `a, …, a + k - 1 < Q` lies in a run. -/
theorem exists_run {n Q a k : ℕ} (hk : 1 ≤ k) (hQ : a + k ≤ Q)
    (heq : ∀ i < k, bit n (a + i) = bit n a) :
    ∃ p k', IsRun n Q p k' ∧ p ≤ a ∧ a + k ≤ p + k' := by
  classical
  have hPl : ∃ p, p ≤ a ∧ ∀ i, p ≤ i → i ≤ a → bit n i = bit n a := ⟨a, le_rfl, fun i h1 h2 => by
    rw [show i = a by omega]⟩
  set p0 := Nat.find hPl with hp0
  have hp0s := Nat.find_spec hPl
  have hPr : ∃ e, a + k ≤ e ∧ (e = Q ∨ bit n e ≠ bit n a) := ⟨Q, hQ, Or.inl rfl⟩
  set e0 := Nat.find hPr with he0
  have he0s := Nat.find_spec hPr
  have he0Q : e0 ≤ Q := Nat.find_min' hPr ⟨hQ, Or.inl rfl⟩
  have hmid : ∀ i, a ≤ i → i < e0 → bit n i = bit n a := by
    intro i h1 h2
    by_cases hik : i < a + k
    · have := heq (i - a) (by omega); rwa [show a + (i - a) = i by omega] at this
    · have hm := Nat.find_min hPr h2
      push Not at hm
      exact (hm (by omega)).2
  refine ⟨p0, e0 - p0, ⟨by omega, by omega, ?_, ?_, ?_⟩, hp0s.1, by omega⟩
  · intro i hi
    have hb : bit n p0 = bit n a := hp0s.2 p0 le_rfl hp0s.1
    rw [hb]
    rcases le_or_gt (p0 + i) a with h | h
    · exact hp0s.2 _ (by omega) h
    · exact hmid _ (by omega) (by omega)
  · rcases Nat.eq_zero_or_pos p0 with h | h
    · left; exact h
    · right
      intro hc
      have hb : bit n p0 = bit n a := hp0s.2 p0 le_rfl hp0s.1
      have : p0 - 1 ≥ p0 := Nat.find_min' hPl ⟨by omega, fun i h1 h2 => by
        rcases (show i = p0 - 1 ∨ p0 ≤ i by omega) with h' | h'
        · rw [h', hc, hb]
        · exact hp0s.2 i h' h2⟩
      omega
  · rw [show p0 + (e0 - p0) = e0 by omega]
    have hb : bit n p0 = bit n a := hp0s.2 p0 le_rfl hp0s.1
    rw [hb]; exact he0s.2

/-- Two runs that share a position coincide. -/
theorem run_unique {n Q p k p' k' j : ℕ} (h : IsRun n Q p k) (h' : IsRun n Q p' k')
    (hj : p ≤ j ∧ j < p + k) (hj' : p' ≤ j ∧ j < p' + k') : p = p' ∧ k = k' := by
  obtain ⟨hk1, hkQ, heq, hl, hr⟩ := h
  obtain ⟨hk1', hkQ', heq', hl', hr'⟩ := h'
  have bj : bit n j = bit n p := by
    have := heq (j - p) (by omega); rwa [show p + (j - p) = j by omega] at this
  have bj' : bit n j = bit n p' := by
    have := heq' (j - p') (by omega); rwa [show p' + (j - p') = j by omega] at this
  have hpp : p = p' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rcases hl' with h0 | h0
      · omega
      · apply h0
        have := heq (p' - 1 - p) (by omega)
        rw [show p + (p' - 1 - p) = p' - 1 by omega] at this
        rw [this, ← bj, bj']
    · rcases hl with h0 | h0
      · omega
      · apply h0
        have := heq' (p - 1 - p') (by omega)
        rw [show p' + (p - 1 - p') = p - 1 by omega] at this
        rw [this, ← bj', bj]
  subst hpp
  refine ⟨rfl, ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rcases hr with h0 | h0
    · omega
    · exact h0 (heq' k hlt)
  · rcases hr' with h0 | h0
    · omega
    · exact h0 (heq k' hlt)

theorem RLong_lt {n Q R j : ℕ} (h : RLong n Q R j) : j < Q := by
  obtain ⟨pk, hr, -, -, hj⟩ := h; have := hr.2.1; omega

/-- A position that is not `R`-long is followed by a boundary within `R` positions. -/
theorem boundary_of_not_long {n Q R j : ℕ} (h : ¬ RLong n Q R j) (hjR : j + R < Q) :
    ∃ q, j ≤ q ∧ q < j + R ∧ bit n q ≠ bit n (q + 1) := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ i < R + 1, bit n (j + i) = bit n j := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← ih (by omega), show j + (i + 1) = j + i + 1 by ring]
      exact (hcon (j + i) (by omega) (by omega)).symm
  obtain ⟨p, k', hr, hp, hk⟩ := exists_run (n := n) (Q := Q) (a := j) (k := R + 1) (by omega) (by omega) hall
  exact h ⟨(p, k'), hr, by simp only; omega, hp, by simp only; omega⟩

/-- `NR` is monotone in the window. -/
theorem NR_mono {n Q R κ l1 l2 : ℕ} (h : l1 ≤ l2) : NR n Q R κ l1 ≤ NR n Q R κ l2 := by
  classical
  unfold NR
  apply card_le_card
  intro j; simp only [mem_filter, mem_Ico]; intro h; exact ⟨⟨h.1.1, by omega⟩, h.2⟩

theorem MR_mono {n Q R κ l1 l2 : ℕ} (h : l1 ≤ l2) : MR n Q R κ l1 ≤ MR n Q R κ l2 := by
  unfold MR
  apply card_le_card
  intro pk hpk
  rw [mem_Mset] at hpk ⊢
  obtain ⟨h1, h2, j, hj, hj2⟩ := hpk
  exact ⟨h1, h2, j, by simp only [mem_Ico] at hj ⊢; omega, hj2⟩

/-! ### Counting the `R`-long positions of the form `κ + 2i` -/

open Classical in
/-- **Count of the non-eligible indices** (proof of Lemma A^mix): at most `(N + M)/2` indices
`i < P` (with `2P ≤ λ`) have `κ + 2i` `R`-long. -/
theorem even_long_count (n Q R κ lam P : ℕ) (hP : 2 * P ≤ lam) :
    2 * ((range P).filter (fun i => RLong n Q R (κ + 2 * i))).card ≤
      NR n Q R κ lam + MR n Q R κ lam := by
  classical
  set A := (Ico κ (κ + lam)).filter (fun j => RLong n Q R j) with hA
  set Ev := ((range P).filter (fun i => RLong n Q R (κ + 2 * i))).image (fun i => κ + 2 * i)
    with hEv
  have hEvc : Ev.card = ((range P).filter (fun i => RLong n Q R (κ + 2 * i))).card :=
    card_image_of_injective _ (fun a b h => by
      have h' : κ + 2 * a = κ + 2 * b := h
      omega)
  have hNR : NR n Q R κ lam = A.card := by unfold NR; rfl
  have hEvA : Ev ⊆ A := by
    intro j hj
    rw [hEv, mem_image] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    rw [mem_filter, mem_range] at hi
    rw [hA, mem_filter, mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hi.2⟩
  set St := A.filter (fun j => ¬ (κ < j ∧ RLong n Q R (j - 1))) with hSt
  -- (i) the non-starts of `Ev` map injectively into `A \ Ev` by `j ↦ j - 1`
  have hns : ∀ j ∈ Ev \ St, κ < j ∧ RLong n Q R (j - 1) := by
    intro j hj
    rw [mem_sdiff] at hj
    have hjA := hEvA hj.1
    by_contra hc
    exact hj.2 (by rw [hSt, mem_filter]; exact ⟨hjA, hc⟩)
  have hpar : ∀ j ∈ Ev, ∀ j' ∈ Ev, j' ≠ j - 1 ∨ j = 0 := by
    intro j hj j' hj'
    rw [hEv, mem_image] at hj hj'
    obtain ⟨i, -, rfl⟩ := hj
    obtain ⟨i', -, rfl⟩ := hj'
    omega
  have h1 : (Ev \ St).card ≤ (A \ Ev).card := by
    apply card_le_card_of_injOn (fun j => j - 1)
    · intro j hj
      have hj' : j ∈ Ev \ St := hj
      obtain ⟨hk, hl⟩ := hns j hj'
      have hjA := hEvA (mem_sdiff.1 hj').1
      rw [hA, mem_filter, mem_Ico] at hjA
      show j - 1 ∈ A \ Ev
      rw [mem_sdiff, hA, mem_filter, mem_Ico]
      refine ⟨⟨⟨by omega, by omega⟩, hl⟩, fun hE => ?_⟩
      rcases hpar j (mem_sdiff.1 hj').1 (j - 1) hE with h | h
      · exact h rfl
      · omega
    · intro a ha b hb hab
      have := (hns a ha).1; have := (hns b hb).1
      have hab' : a - 1 = b - 1 := hab
      omega
  -- (ii) the starts map injectively to the long runs meeting the window
  have h2 : St.card ≤ MR n Q R κ lam := by
    unfold MR
    have hex : ∀ j ∈ St, RLong n Q R j := fun j hj => by
      rw [hSt, mem_filter, hA, mem_filter] at hj; exact hj.1.2
    let f : ℕ → ℕ × ℕ := fun j => if h : RLong n Q R j then Classical.choose h else (0, 0)
    have hf : ∀ j ∈ St, IsRun n Q (f j).1 (f j).2 ∧ R < (f j).2 ∧ (f j).1 ≤ j ∧
        j < (f j).1 + (f j).2 := by
      intro j hj
      have h := hex j hj
      simp only [f, dif_pos h]
      exact Classical.choose_spec h
    apply card_le_card_of_injOn f
    · intro j hj
      have hj' : j ∈ St := hj
      obtain ⟨hr, hRk, hp, hjk⟩ := hf j hj'
      rw [hSt, mem_filter, hA, mem_filter] at hj'
      show f j ∈ Mset n Q R κ lam
      rw [mem_Mset]
      exact ⟨hr, hRk, j, hj'.1.1, hp, hjk⟩
    · intro a ha b hb hab
      have ha' : a ∈ St := ha
      have hb' : b ∈ St := hb
      obtain ⟨-, hRa, hpa, hka⟩ := hf a ha'
      obtain ⟨hrb, hRb, hpb, hkb⟩ := hf b hb'
      have hab' : f a = f b := hab
      rw [hab'] at hpa hka
      have hsa := ha'; have hsb := hb'
      rw [hSt, mem_filter, hA, mem_filter, mem_Ico] at hsa hsb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hsb.2 ⟨by omega, ⟨f b, hrb, hRb, by omega, by omega⟩⟩
      · exact hsa.2 ⟨by omega, ⟨f b, hrb, hRb, by omega, by omega⟩⟩
  -- (iii)
  have h3 : Ev.card ≤ (Ev ∩ St).card + (Ev \ St).card := by
    rw [card_inter_add_card_sdiff]
  have h4 : (Ev ∩ St).card ≤ St.card := card_le_card inter_subset_right
  have h5 : (A \ Ev).card + Ev.card = A.card := card_sdiff_add_card_eq_card hEvA
  rw [← hEvc, hNR]
  omega

/-! ### The masses over blocks at the eligible indices -/

/-- With a block (in the sense of `block_le`) starting at every index of `E`, the total mass at
pair `k` is at most `(159/160)^{⌈#{j ∈ E : j + B ≤ k}/B⌉}` times the initial mass. (The paper
chooses the blocks greedily; this induction gives the same count.) -/
theorem mass_ceil {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (ha' : ∀ k, a k ≤ 3 / 4)
    (hgood : ∀ k, a k ≤ 7 / 10 ∨ a (k + 1) ≤ 7 / 10) (e d : ℕ → Bool) (x : ℕ → ℝ × ℝ)
    (hx0 : ∀ k, 0 ≤ (x k).1 ∧ 0 ≤ (x k).2)
    (hstep : ∀ k, (x (k + 1)).1 ≤ (Kstep (a k) (e k) (d k) (x k)).1 ∧
      (x (k + 1)).2 ≤ (Kstep (a k) (e k) (d k) (x k)).2)
    (hmono : ∀ k k', k ≤ k' → (x k').1 + (x k').2 ≤ (x k).1 + (x k).2)
    {B : ℕ} (hB : 1 ≤ B) (E : Finset ℕ)
    (hE : ∀ i ∈ E, ∃ istar, i ≤ istar ∧ istar + 3 ≤ i + B ∧
      (∀ k, i ≤ k → k < istar → e k = true ∧ d k = true) ∧ (e istar = false ∨ d istar = false)) :
    ∀ k, (x k).1 + (x k).2 ≤
      (159 / 160) ^ (((E.filter (fun j => j + B ≤ k)).card + B - 1) / B) * ((x 0).1 + (x 0).2) := by
  have hc0 : (0 : ℝ) ≤ 159 / 160 := by norm_num
  have hc1 : (159 / 160 : ℝ) ≤ 1 := by norm_num
  have hX0 : 0 ≤ (x 0).1 + (x 0).2 := add_nonneg (hx0 0).1 (hx0 0).2
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  by_cases hF : (E.filter (fun j => j + B ≤ k)).Nonempty
  · set F := E.filter (fun j => j + B ≤ k) with hFdef
    set j := F.max' hF with hj
    have hjF : j ∈ F := max'_mem F hF
    rw [hFdef, mem_filter] at hjF
    have hjk : j < k := by omega
    have hdom := dominate ha e d x j hstep B
    have hbl := block_le ha ha' hgood e d (i := j) (B := B) (hE j hjF.1) (hx0 j).1 (hx0 j).2
    have hblock : (x (j + B)).1 + (x (j + B)).2 ≤ 159 / 160 * ((x j).1 + (x j).2) :=
      (add_le_add hdom.1 hdom.2).trans hbl
    have hcnt : F.card ≤ (E.filter (fun j' => j' + B ≤ j)).card + B := by
      have hsub : F ⊆ E.filter (fun j' => j' + B ≤ j) ∪ Ico (j + 1 - B) (j + 1) := by
        intro j' hj'
        have hle : j' ≤ j := le_max' F j' hj'
        rw [hFdef, mem_filter] at hj'
        rw [mem_union, mem_filter, mem_Ico]
        by_cases h : j' + B ≤ j
        · left; exact ⟨hj'.1, h⟩
        · right; omega
      calc F.card ≤ (E.filter (fun j' => j' + B ≤ j) ∪ Ico (j + 1 - B) (j + 1)).card :=
            card_le_card hsub
        _ ≤ (E.filter (fun j' => j' + B ≤ j)).card + (Ico (j + 1 - B) (j + 1)).card :=
            card_union_le _ _
        _ ≤ _ := by rw [Nat.card_Ico]; omega
    have hexp : (F.card + B - 1) / B ≤
        ((E.filter (fun j' => j' + B ≤ j)).card + B - 1) / B + 1 := by
      calc (F.card + B - 1) / B ≤ ((E.filter (fun j' => j' + B ≤ j)).card + B - 1 + B) / B :=
            Nat.div_le_div_right (by omega)
        _ = _ := Nat.add_div_right _ (by omega)
    calc (x k).1 + (x k).2 ≤ (x (j + B)).1 + (x (j + B)).2 := hmono _ _ hjF.2
      _ ≤ 159 / 160 * ((x j).1 + (x j).2) := hblock
      _ ≤ 159 / 160 * ((159 / 160) ^ (((E.filter (fun j' => j' + B ≤ j)).card + B - 1) / B) *
            ((x 0).1 + (x 0).2)) := mul_le_mul_of_nonneg_left (ih j hjk) hc0
      _ = (159 / 160) ^ (((E.filter (fun j' => j' + B ≤ j)).card + B - 1) / B + 1) *
            ((x 0).1 + (x 0).2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc0 hc1 hexp) hX0
  · rw [not_nonempty_iff_eq_empty] at hF
    rw [hF, card_empty, zero_add, Nat.div_eq_of_lt (by omega), pow_zero, one_mul]
    exact hmono 0 k (Nat.zero_le k)

/-- `boundary_block_gen` with the absence of a long run only at the position `κ + 2i`. -/
theorem boundary_block_loc {n R κ lam i : ℕ}
    (hq : ∃ q', κ + 2 * i ≤ q' ∧ q' < κ + 2 * i + R ∧ bit n q' ≠ bit n (q' + 1))
    (hi : 2 * i + R < lam) :
    ∃ istar, i ≤ istar ∧ istar + 3 ≤ i + ((R - 1) / 2 + 3) ∧
      (∀ k, i ≤ k → k < istar → ebit (n / 2 ^ κ % 2 ^ lam) k = true ∧
        dbit (n / 2 ^ κ % 2 ^ lam) k = true) ∧
      (ebit (n / 2 ^ κ % 2 ^ lam) istar = false ∨ dbit (n / 2 ^ κ % 2 ^ lam) istar = false) := by
  classical
  set m := n / 2 ^ κ % 2 ^ lam with hm
  obtain ⟨q', hq1, hq2, hq3⟩ := hq
  have hP : ∃ q, 2 * i ≤ q ∧ q < 2 * i + R ∧ bit m q ≠ bit m (q + 1) := by
    refine ⟨q' - κ, by omega, by omega, ?_⟩
    rw [hm, bit_shift_mod (by omega), bit_shift_mod (by omega), show κ + (q' - κ) = q' by omega,
      show κ + (q' - κ + 1) = q' + 1 by omega]
    exact hq3
  have hspec := Nat.find_spec hP
  have hmin : ∀ q < Nat.find hP, ¬ (2 * i ≤ q ∧ q < 2 * i + R ∧ bit m q ≠ bit m (q + 1)) :=
    fun q hq => Nat.find_min hP hq
  set q0 := Nat.find hP with hq0
  refine ⟨q0 / 2, by omega, by omega, ?_, ?_⟩
  · intro k hk1 hk2
    have h1 := hmin (2 * k) (by omega)
    have h2 := hmin (2 * k + 1) (by omega)
    push Not at h1 h2
    have e1 : bit m (2 * k) = bit m (2 * k + 1) := h1 (by omega) (by omega)
    have e2 : bit m (2 * k + 1) = bit m (2 * k + 1 + 1) := h2 (by omega) (by omega)
    simp only [ebit, dbit, beq_iff_eq]
    exact ⟨e1.symm, e2.symm⟩
  · rcases Nat.mod_two_eq_zero_or_one q0 with h | h
    · left
      have e : 2 * (q0 / 2) = q0 := by omega
      simp only [ebit, beq_eq_false_iff_ne, e]
      exact fun h' => hspec.2.2 h'.symm
    · right
      have e : 2 * (q0 / 2) + 1 = q0 := by omega
      simp only [dbit, beq_eq_false_iff_ne, show 2 * (q0 / 2) + 2 = q0 + 1 by omega, e]
      exact hspec.2.2 ∘ Eq.symm

/-! ### Lemma A^mix -/

/-- **Case `λ ≤ Q'`** of Lemma A^mix (`Q' = Q - κ`): the normalized sum is at most
`(159/160)^{(λ - 1 - N - M)/(R+5) - 1}`. -/
theorem Amix_low {Q n R κ lam : ℕ} (hR : 1 ≤ R) (hn : n < 2 ^ Q) (hlam : lam ≤ Q - κ) {α : ℝ}
    (hα : dnorm (α - 1 / 2) ≤ 0.04) (t : ℝ) :
    ‖∑ u ∈ range (2 ^ lam), fA (Q - κ) (n / 2 ^ κ) α u * ee (-(u * t))‖ ≤
      2 ^ lam * (159 / 160 : ℝ) ^ (((lam : ℝ) - 1 - NR n Q R κ lam - MR n Q R κ lam) /
        ((R : ℝ) + 5) - 1) := by
  classical
  obtain ⟨B, hB⟩ : ∃ B, B = (R - 1) / 2 + 3 := ⟨_, rfl⟩
  set P0 := lam / 2 with hP0
  set E := (range (P0 - B)).filter (fun i => ¬ RLong n Q R (κ + 2 * i)) with hE
  set S := (E.card + B - 1) / B with hS
  set m := n / 2 ^ κ % 2 ^ lam with hm
  have h1 := sum_le_Ssum hlam (div_two_pow_lt (κ := κ) hn) α t
  have hB1 : 1 ≤ B := by omega
  have h2B : R + 4 ≤ 2 * B := by omega
  have h2B' : 2 * B ≤ R + 5 := by omega
  set x := massAt m α (-t) with hx
  have hmono : ∀ k k', k ≤ k' → (x k').1 + (x k').2 ≤ (x k).1 + (x k).2 := by
    intro k k' hkk
    rw [hx, tot_massAt, tot_massAt]
    exact Wmass_mono m α (-t) (by omega)
  have hEb : ∀ i ∈ E, ∃ istar, i ≤ istar ∧ istar + 3 ≤ i + B ∧
      (∀ k, i ≤ k → k < istar → ebit m k = true ∧ dbit m k = true) ∧
        (ebit m istar = false ∨ dbit m istar = false) := by
    intro i hi
    rw [hE, mem_filter, mem_range] at hi
    have hq := boundary_of_not_long hi.2 (by omega)
    have := boundary_block_loc (n := n) (κ := κ) (lam := lam) hq (by omega)
    rw [← hB] at this
    exact this
  have hmass := mass_ceil (a := acoef α (-t)) (fun k => acoef_nonneg _ _ k)
    (fun k => acoef_le _ _ k) (acoef_good hα) (ebit m) (dbit m) x
    (fun k => ⟨by rw [hx]; unfold massAt; positivity, by rw [hx]; unfold massAt; positivity⟩)
    (mass_step m α (-t)) hmono hB1 E hEb (P0 - 1)
  have hfil : E.filter (fun j => j + B ≤ P0 - 1) = E := by
    apply filter_true_of_mem
    intro j hj; rw [hE, mem_filter, mem_range] at hj; omega
  rw [hfil, hx, tot_massAt_zero, mul_one] at hmass
  have hW := Wmass_mono m α (-t) (show 2 * (P0 - 1) ≤ lam by omega)
  rw [← tot_massAt] at hW
  have h2 : (0 : ℝ) < 2 ^ lam := by positivity
  have hmain : ‖∑ u ∈ range (2 ^ lam), fA (Q - κ) (n / 2 ^ κ) α u * ee (-(u * t))‖ ≤
      2 ^ lam * (159 / 160 : ℝ) ^ S := by
    calc ‖∑ u ∈ range (2 ^ lam), fA (Q - κ) (n / 2 ^ κ) α u * ee (-(u * t))‖
        ≤ ‖Ssum m α (-t) lam 0‖ + ‖Ssum m α (-t) lam 1‖ := h1
      _ = 2 ^ lam * ((‖Ssum m α (-t) lam 0‖ + ‖Ssum m α (-t) lam 1‖) / 2 ^ lam) := by
          field_simp
      _ ≤ 2 ^ lam * (159 / 160) ^ S := mul_le_mul_of_nonneg_left (hW.trans hmass) h2.le
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ h2.le)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
  -- the count: `S ≥ (λ - 1 - N - M)/(R+5) - 1`
  have hcount := even_long_count n Q R κ lam (P0 - B) (by omega)
  have hsplit := card_filter_add_card_filter_not
    (s := range (P0 - B)) (fun i => RLong n Q R (κ + 2 * i))
  rw [card_range, ← hE] at hsplit
  have hSB : E.card ≤ S * B := by
    rw [hS]
    have := Nat.lt_mul_div_succ (E.card + B - 1) (show 0 < B by omega)
    have h' : (E.card + B - 1) / B * B + B > E.card + B - 1 := by
      rw [mul_comm]; nlinarith [this]
    omega
  set N := NR n Q R κ lam
  set M := MR n Q R κ lam
  set G := ((range (P0 - B)).filter (fun i => RLong n Q R (κ + 2 * i))).card
  -- in naturals: `2 S B + N + M + 2B + 1 ≥ λ`
  have hnat : lam ≤ 2 * (S * B) + N + M + 2 * B + 1 := by omega
  have hR5 : (0 : ℝ) < (R : ℝ) + 5 := by positivity
  have hnatr : (lam : ℝ) ≤ 2 * ((S : ℝ) * B) + N + M + 2 * B + 1 := by exact_mod_cast hnat
  have h2Br : 2 * (B : ℝ) ≤ (R : ℝ) + 5 := by exact_mod_cast h2B'
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  rw [sub_le_iff_le_add, div_le_iff₀ hR5]
  -- `λ - 1 - N - M ≤ 2B (S + 1) ≤ (R + 5)(S + 1)`
  have : (2 * (B : ℝ)) * (S + 1) ≤ ((R : ℝ) + 5) * (S + 1) :=
    mul_le_mul_of_nonneg_right h2Br (by linarith)
  nlinarith

/-- **Lemma A^mix** (D5, Section `sec:mixed`): for `0 ≤ n < 2^Q`, an integer `R ≥ 1`, the function
`f = fA Q n α` of Lemma A with `‖α - 1/2‖ ≤ 0.04`, all `κ ≥ 0`, `λ` and real `t`, with
`N = N_R(κ,λ)` and `M = M_R(κ,λ)`:
`|Σ_{u < 2^λ} f(u 2^κ) e(-ut)| ≤ 2^λ (159/160)^{(λ - N - M - 1)/(R+5) - 2}` (real exponent; the
paper divides by `2^λ`). The paper assumes `λ ≥ 1` and that `n` has exactly `Q` binary digits;
only `n < 2^Q` is used, and the bound holds for every `λ`. -/
theorem lemmaAmix {Q n R : ℕ} (hn : n < 2 ^ Q) (hR : 1 ≤ R) {α : ℝ}
    (hα : dnorm (α - 1 / 2) ≤ 0.04) (κ lam : ℕ) (t : ℝ) :
    ‖∑ u ∈ range (2 ^ lam), fA Q n α (u * 2 ^ κ) * ee (-(u * t))‖ ≤
      2 ^ lam * (159 / 160 : ℝ) ^ (((lam : ℝ) - NR n Q R κ lam - MR n Q R κ lam - 1) /
        ((R : ℝ) + 5) - 2) := by
  set Q' := Q - κ with hQ'
  set N' := n / 2 ^ κ with hN'def
  set N := NR n Q R κ lam with hN
  set M := MR n Q R κ lam with hM
  have hc0 : (0 : ℝ) < 159 / 160 := by norm_num
  have hc1 : (159 / 160 : ℝ) ≤ 1 := by norm_num
  have hR5 : (0 : ℝ) < (R : ℝ) + 5 := by positivity
  have hred : ∑ u ∈ range (2 ^ lam), fA Q n α (u * 2 ^ κ) * ee (-(u * t)) =
      ee (-(α * s (n % 2 ^ κ))) * ∑ u ∈ range (2 ^ lam), fA Q' N' α u * ee (-(u * t)) := by
    rw [mul_sum]; apply sum_congr rfl; intro u _; rw [fA_dilate hn]; ring
  rw [hred, norm_mul, norm_ee, one_mul]
  rcases le_or_gt lam Q' with hlam | hlam
  · refine (Amix_low hR hn hlam hα t).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hc0 hc1 ?_) (by positivity))
    rw [← hN, ← hM]
    have : ((lam : ℝ) - N - M - 1) / ((R : ℝ) + 5) = ((lam : ℝ) - 1 - N - M) / ((R : ℝ) + 5) := by
      ring_nf
    linarith
  · set k := lam - Q' with hk
    set th : ℝ := -(2 ^ Q' * t) with hθ
    have hsplit : ∑ u ∈ range (2 ^ lam), fA Q' N' α u * ee (-(u * t)) =
        (∑ u ∈ range (2 ^ Q'), fA Q' N' α u * ee (-(u * t))) *
          ∑ v ∈ range (2 ^ k), ee (α * s v + th * v) := by
      rw [show 2 ^ lam = 2 ^ Q' * 2 ^ k by rw [← pow_add]; congr 1; omega, sum_range_mul_split,
        sum_mul]
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro i hi
      apply sum_congr rfl; intro v _
      have hi' : i < 2 ^ Q' := mem_range.1 hi
      have hf : fA Q' N' α (i + 2 ^ Q' * v) = fA Q' N' α i * ee (α * s v) := by
        unfold fA DQ
        rw [s_add_two_pow_mul hi', RQ_congr (y := i) (by rw [Nat.add_mul_mod_self_left]),
          ← ee_add]
        exact congrArg ee (by push_cast; ring)
      have he : ee (-(((i + 2 ^ Q' * v : ℕ) : ℝ) * t)) * ee (α * s v) =
          ee (-((i : ℝ) * t)) * ee (α * s v + th * v) := by
        rw [← ee_add, ← ee_add]; exact congrArg ee (by rw [hθ]; push_cast; ring)
      rw [hf]
      linear_combination fA Q' N' α i * he
    rw [hsplit, norm_mul, sum_ee_digit, norm_prod]
    have h1 := Amix_low (R := R) hR hn (le_refl Q') hα t
    -- the product
    set z := dnorm α with hz
    have hz1 : z ≤ 1 / 2 := abs_sub_round _
    set a : ℕ → ℝ := fun j => |Real.cos (Real.pi * (α + 2 ^ j * th))| with ha
    have hfac : ∀ j ∈ range k, ‖1 + ee (α + 2 ^ j * th)‖ = 2 * a j := by
      intro j _
      have := norm_ee_add_ee 0 (α + 2 ^ j * th)
      rw [ee_zero, sub_zero] at this
      exact this
    rw [prod_congr rfl hfac, prod_mul_distrib, prod_const, card_range]
    have hz046 : 0.46 ≤ z := by
      have h := dnorm_add_le α (1 / 2 - α)
      rw [show α + (1 / 2 - α) = 1 / 2 by ring, dnorm_half,
        show (1 / 2 : ℝ) - α = -(α - 1 / 2) by ring, dnorm_neg] at h
      linarith
    have hcz : Real.cos (Real.pi * (z / 3)) ≤ 159 / 160 := by
      have := one_sub_cos_ge (dnorm_nonneg α) hz1
      rw [← hz] at this
      nlinarith
    have hpair : ∀ j, a j ≤ 159 / 160 ∨ a (j + 1) ≤ 159 / 160 := by
      intro j
      have hp := good_of_pair (a := α) (x := α + 2 ^ j * th) (y := α + 2 ^ (j + 1) * th)
        (by rw [pow_succ]; ring)
      rcases hp with h | h
      · left
        exact (abs_cos_le_cos_of_dnorm (by positivity) (by rw [← hz] at h; linarith)).trans hcz
      · right
        exact (abs_cos_le_cos_of_dnorm (by positivity) (by rw [← hz] at h; linarith)).trans hcz
    have hprod := prod_pairs_le a (fun _ => abs_nonneg _) (fun _ => Real.abs_cos_le_one _) hc0.le
      hpair k
    -- the exponents
    have hNm : (NR n Q R κ Q' : ℝ) ≤ N := by exact_mod_cast NR_mono hlam.le
    have hMm : (MR n Q R κ Q' : ℝ) ≤ M := by exact_mod_cast MR_mono hlam.le
    set y1 : ℝ := ((Q' : ℝ) - 1 - NR n Q R κ Q' - MR n Q R κ Q') / ((R : ℝ) + 5) - 1 with hy1
    have hk2 : ((k : ℝ) - 1) / 2 ≤ ((k / 2 : ℕ) : ℝ) := by
      have : k ≤ 2 * (k / 2) + 1 := by omega
      have : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hlamr : (lam : ℝ) = Q' + k := by rw [hk]; push_cast [Nat.cast_sub hlam.le]; ring
    have hexp : ((lam : ℝ) - N - M - 1) / ((R : ℝ) + 5) - 2 ≤ y1 + ((k / 2 : ℕ) : ℝ) := by
      rw [hy1]
      have hR6 : (6 : ℝ) ≤ (R : ℝ) + 5 := by have : (1 : ℝ) ≤ R := by exact_mod_cast hR
                                             linarith
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hdk : (k : ℝ) / ((R : ℝ) + 5) ≤ k / 6 := div_le_div_of_nonneg_left hk0 (by norm_num) hR6
      have hsplit2 : ((lam : ℝ) - N - M - 1) / ((R : ℝ) + 5) =
          ((Q' : ℝ) - 1 - N - M) / ((R : ℝ) + 5) + k / ((R : ℝ) + 5) := by
        rw [hlamr]; field_simp; ring
      have hmono2 : ((Q' : ℝ) - 1 - N - M) / ((R : ℝ) + 5) ≤
          ((Q' : ℝ) - 1 - NR n Q R κ Q' - MR n Q R κ Q') / ((R : ℝ) + 5) :=
        div_le_div_of_nonneg_right (by linarith) hR5.le
      linarith
    have hpow : (159 / 160 : ℝ) ^ (k / 2) = (159 / 160 : ℝ) ^ ((k / 2 : ℕ) : ℝ) :=
      (Real.rpow_natCast _ _).symm
    calc ‖∑ u ∈ range (2 ^ Q'), fA Q' N' α u * ee (-(u * t))‖ *
          ((2 : ℝ) ^ k * ∏ j ∈ range k, a j)
        ≤ (2 ^ Q' * (159 / 160 : ℝ) ^ y1) * (2 ^ k * (159 / 160) ^ (k / 2)) := by
          apply mul_le_mul h1 (mul_le_mul_of_nonneg_left hprod (by positivity))
            (mul_nonneg (by positivity) (prod_nonneg (fun _ _ => abs_nonneg _))) (by positivity)
      _ = 2 ^ lam * (159 / 160 : ℝ) ^ (y1 + ((k / 2 : ℕ) : ℝ)) := by
          rw [Real.rpow_add hc0, hpow, show lam = Q' + k by omega, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hc0 hc1 hexp)
          (by positivity)


/-! ### `M ≤ N/(R+1) + 2` -/

/-- Proof of Proposition B^mix: a run of length `> R` that meets the window and contains neither
`κ` nor `κ + λ - 1` lies inside it, so `(R+1)(M - 2) ≤ N`; in the form `(R+1) M ≤ N + 2(R+1)`. -/
theorem MR_le (n Q R κ lam : ℕ) :
    (R + 1) * MR n Q R κ lam ≤ NR n Q R κ lam + 2 * (R + 1) := by
  classical
  set Ms := Mset n Q R κ lam with hMs
  set Inner := Ms.filter (fun pk => κ ≤ pk.1 ∧ pk.1 + pk.2 ≤ κ + lam) with hInner
  set Outer := Ms.filter (fun pk => ¬ (κ ≤ pk.1 ∧ pk.1 + pk.2 ≤ κ + lam)) with hOuter
  have hsplit : Inner.card + Outer.card = Ms.card := card_filter_add_card_filter_not _
  -- at most one run contains a given position
  have hone : ∀ j, (Ms.filter (fun pk => pk.1 ≤ j ∧ j < pk.1 + pk.2)).card ≤ 1 := by
    intro j
    apply card_le_one.2
    intro a ha b hb
    rw [mem_filter, hMs, mem_Mset] at ha hb
    obtain ⟨h1, h2⟩ := run_unique ha.1.1 hb.1.1 ha.2 hb.2
    exact Prod.ext h1 h2
  have hOut : Outer.card ≤ 2 := by
    have hsub : Outer ⊆ Ms.filter (fun pk => pk.1 ≤ κ ∧ κ < pk.1 + pk.2) ∪
        Ms.filter (fun pk => pk.1 ≤ κ + lam - 1 ∧ κ + lam - 1 < pk.1 + pk.2) := by
      intro pk hpk
      rw [hOuter, mem_filter] at hpk
      have hm := hpk.1
      rw [hMs, mem_Mset] at hm
      obtain ⟨-, -, j, hj, hj1, hj2⟩ := hm
      rw [mem_Ico] at hj
      rw [mem_union, mem_filter, mem_filter]
      by_cases hp : κ ≤ pk.1
      · right; exact ⟨hpk.1, by omega, by have := hpk.2; push Not at this; have := this hp; omega⟩
      · left; exact ⟨hpk.1, by omega, by omega⟩
    calc Outer.card ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ 1 + 1 := add_le_add (hone κ) (hone (κ + lam - 1))
  have hIn : (R + 1) * Inner.card ≤ NR n Q R κ lam := by
    have hdisj : ∀ x ∈ Inner, ∀ y ∈ Inner, x ≠ y →
        Disjoint (Ico x.1 (x.1 + x.2)) (Ico y.1 (y.1 + y.2)) := by
      intro x hx y hy hxy
      rw [Finset.disjoint_left]
      intro j hjx hjy
      rw [mem_Ico] at hjx hjy
      rw [hInner, mem_filter, hMs, mem_Mset] at hx hy
      obtain ⟨h1, h2⟩ := run_unique hx.1.1 hy.1.1 hjx hjy
      exact hxy (Prod.ext h1 h2)
    have hcard := card_biUnion hdisj
    have hsub : Inner.biUnion (fun pk => Ico pk.1 (pk.1 + pk.2)) ⊆
        (Ico κ (κ + lam)).filter (fun j => RLong n Q R j) := by
      intro j hj
      rw [mem_biUnion] at hj
      obtain ⟨pk, hpk, hjpk⟩ := hj
      rw [mem_Ico] at hjpk
      rw [hInner, mem_filter, hMs, mem_Mset] at hpk
      rw [mem_filter, mem_Ico]
      exact ⟨⟨by omega, by omega⟩, pk, hpk.1.1, hpk.1.2.1, hjpk.1, hjpk.2⟩
    have hle := card_le_card hsub
    rw [hcard] at hle
    have hsum : Inner.card * (R + 1) ≤ ∑ pk ∈ Inner, (Ico pk.1 (pk.1 + pk.2)).card := by
      rw [← smul_eq_mul]
      apply card_nsmul_le_sum
      intro pk hpk
      rw [Nat.card_Ico]
      rw [hInner, mem_filter, hMs, mem_Mset] at hpk
      have := hpk.1.2.1; omega
    unfold NR
    rw [mul_comm]; exact hsum.trans hle
  unfold MR
  rw [← hMs, ← hsplit, mul_add]
  have : (R + 1) * Outer.card ≤ 2 * (R + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hOut
  omega

/-! ### Proposition B^mix -/

/-- `λ_x = 2 ⌊(log₂ x)/80⌋`. -/
noncomputable def lamx (x : ℝ) : ℕ := 2 * ⌊Real.logb 2 x / 80⌋₊

/-- The condition `(W_ρ)` of Proposition B^mix: `N_R(κ,λ) ≤ ρλ` whenever `κ ≥ 0`,
`λ ≥ max(1, λ_x)` and `κ ≤ 10λ`. -/
def Wcond (n Q R : ℕ) (ρ x : ℝ) : Prop :=
  ∀ κ lam : ℕ, 1 ≤ lam → lamx x ≤ lam → κ ≤ 10 * lam → (NR n Q R κ lam : ℝ) ≤ ρ * lam

/-- `K_B^mix = max(1.002 K_U, 5)` with `K_U = 4000√3`. -/
noncomputable def KBmix : ℝ := max (1.002 * (4000 * Real.sqrt 3)) 5

/-- `θ = 1 - ρ (R+2)/(R+1)`. -/
noncomputable def thetaMix (ρ : ℝ) (R : ℕ) : ℝ := 1 - ρ * (((R : ℝ) + 2) / ((R : ℝ) + 1))

/-- **Proposition B^mix** (D5, Section `sec:mixed`): let `0 ≤ ρ < 1`, `R ≥ 1` an integer,
`0 ≤ n < 2^Q`, `x ≥ 2`, and suppose `(W_ρ)`. Then for all real `ϑ` and `‖α - 1/2‖ ≤ 0.04`,
`|Σ_{u ≤ x} Λ(u) e(α[s(u) - s((n-u) mod 2^Q)] + ϑu)| ≤ K_B^mix (log x)^4 x^{1 - θ/(88800(R+5))}`
with `θ = 1 - ρ(R+2)/(R+1)`. Theorem U* enters as `UstarFinal.thmUstar` (proved). The paper also
assumes `Q ≥ 1` and that `n` has exactly `Q` digits; neither is used. -/
theorem propBmix {ρ : ℝ} (hρ0 : 0 ≤ ρ) (_hρ1 : ρ < 1) {Q R n : ℕ} (hR : 1 ≤ R) (hn : n < 2 ^ Q)
    {x : ℝ} (hx : 2 ≤ x) (hW : Wcond n Q R ρ x) (ϑ : ℝ) {α : ℝ}
    (hα : dnorm (α - 1 / 2) ≤ 0.04) :
    ‖∑ u ∈ Icc 1 ⌊x⌋₊, (Λ u : ℂ) * ee (α * ((s u : ℝ) - s (RQ Q n u)) + ϑ * u)‖ ≤
      KBmix * Real.log x ^ 4 * x ^ (1 - thetaMix ρ R / (88800 * ((R : ℝ) + 5))) := by
  set th := thetaMix ρ R with hth
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR5 : (6 : ℝ) ≤ (R : ℝ) + 5 := by linarith
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlogx0 : 0 < Real.log x := by linarith
  have hKB5 : 5 ≤ KBmix := le_max_right _ _
  have hth1 : th ≤ 1 := by
    rw [hth, thetaMix]
    have : 0 ≤ ρ * (((R : ℝ) + 2) / ((R : ℝ) + 1)) := by positivity
    linarith
  rcases le_or_gt th 0 with hth0 | hth0
  · -- `θ ≤ 0`: the trivial bound
    have htriv := trivial_sum_le (by linarith : (1 : ℝ) ≤ x)
      (fun u => ee (α * ((s u : ℝ) - s (RQ Q n u)) + ϑ * u)) (fun u => norm_ee _)
    have hxe : x ≤ x ^ (1 - th / (88800 * ((R : ℝ) + 5))) := by
      conv_lhs => rw [← Real.rpow_one x]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      have : th / (88800 * ((R : ℝ) + 5)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hth0 (by positivity)
      linarith
    have hl3 : 1 ≤ 5 * Real.log x ^ 3 := by
      have : (0.69 : ℝ) ^ 3 ≤ Real.log x ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      nlinarith
    calc _ ≤ x * Real.log x := htriv
      _ ≤ x * (5 * Real.log x ^ 4) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          nlinarith
      _ ≤ KBmix * Real.log x ^ 4 * x ^ (1 - th / (88800 * ((R : ℝ) + 5))) := by
          have h4 : 0 ≤ Real.log x ^ 4 := by positivity
          calc x * (5 * Real.log x ^ 4) = 5 * Real.log x ^ 4 * x := by ring
            _ ≤ KBmix * Real.log x ^ 4 * x := by gcongr
            _ ≤ _ := by gcongr
  -- `θ > 0`
  set Lx := lamx x with hLx
  set γ : ℝ → ℝ := fun l => (th * l / ((R : ℝ) + 5) - 5 / 2) / 111 with hγ
  set γx : ℝ → ℝ := fun l => if (Lx : ℝ) ≤ l then γ l else min 0 (γ Lx) with hγx
  have hγmono : Monotone γ := by
    intro a b hab
    simp only [hγ]
    have : th * a / ((R : ℝ) + 5) ≤ th * b / ((R : ℝ) + 5) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab hth0.le) (by linarith)
    linarith
  have hγxmono : Monotone γx := by
    intro a b hab
    simp only [hγx]
    split_ifs with h1 h2 h2
    · exact hγmono hab
    · linarith
    · exact (min_le_right _ _).trans (hγmono h2)
    · exact le_rfl
  have hc0 : (0 : ℝ) < 159 / 160 := by norm_num
  have hc1 : (159 / 160 : ℝ) ≤ 1 := by norm_num
  -- `f ∈ 𝓕_{γ_x, 10}`
  have hF : InF γx 10 (fA Q n α) := by
    intro κ lam hκ t
    have htriv : ‖∑ u ∈ range (2 ^ lam), fA Q n α (u * 2 ^ κ) * ee (-(u * t))‖ ≤ 2 ^ lam := by
      calc _ ≤ ∑ u ∈ range (2 ^ lam), ‖fA Q n α (u * 2 ^ κ) * ee (-(u * t))‖ := norm_sum_le _ _
        _ = ∑ _u ∈ range (2 ^ lam), (1 : ℝ) := by
            apply sum_congr rfl; intro u _; rw [norm_mul, norm_fA, norm_ee, one_mul]
        _ = 2 ^ lam := by rw [sum_const, card_range]; simp
    rcases le_or_gt (γx lam) 0 with hg | hg
    · refine htriv.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    · have hLl : (Lx : ℝ) ≤ lam := by
        by_contra hc
        simp only [hγx, if_neg hc] at hg
        linarith [min_le_left 0 (γ Lx)]
      have hgx : γx lam = γ lam := by simp only [hγx, if_pos hLl]
      rw [hgx] at hg ⊢
      have hlam1 : 1 ≤ lam := by
        by_contra h0
        have : lam = 0 := by omega
        subst this
        simp only [hγ, Nat.cast_zero, mul_zero, zero_div] at hg
        linarith
      have hLln : Lx ≤ lam := by exact_mod_cast hLl
      have hκn : κ ≤ 10 * lam := by exact_mod_cast hκ
      have hN := hW κ lam hlam1 hLln hκn
      have hM := MR_le n Q R κ lam
      set N := NR n Q R κ lam
      set M := MR n Q R κ lam
      have hMr : ((R : ℝ) + 1) * M ≤ N + 2 * ((R : ℝ) + 1) := by exact_mod_cast hM
      have hA := lemmaAmix (Q := Q) (R := R) hn hR hα κ lam t
      refine hA.trans ?_
      -- exponent: `111 γ(λ) ≤ (λ - N - M - 1)/(R+5) - 2`
      set E := th * lam / ((R : ℝ) + 5) - 5 / 2 with hE
      have hlamr : (1 : ℝ) ≤ lam := by exact_mod_cast hlam1
      have hNM : (N : ℝ) + M + 1 ≤ ρ * lam * (((R : ℝ) + 2) / ((R : ℝ) + 1)) + 3 := by
        have hM' : (M : ℝ) ≤ N / ((R : ℝ) + 1) + 2 := by
          rw [div_add' _ _ _ (by linarith), le_div_iff₀ (by linarith)]; linarith
        have : (N : ℝ) + N / ((R : ℝ) + 1) = N * (((R : ℝ) + 2) / ((R : ℝ) + 1)) := by
          field_simp; ring
        have hq : (0 : ℝ) ≤ ((R : ℝ) + 2) / ((R : ℝ) + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hN hq]
      have hexp : E ≤ ((lam : ℝ) - N - M - 1) / ((R : ℝ) + 5) - 2 := by
        have hthl : th * lam = lam - ρ * lam * (((R : ℝ) + 2) / ((R : ℝ) + 1)) := by
          rw [hth, thetaMix]; ring
        have h3 : 3 / ((R : ℝ) + 5) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        have : th * lam / ((R : ℝ) + 5) - 3 / ((R : ℝ) + 5) ≤
            ((lam : ℝ) - N - M - 1) / ((R : ℝ) + 5) := by
          rw [← sub_div]
          exact div_le_div_of_nonneg_right (by linarith) (by linarith)
        rw [hE]; linarith
      have hE0 : 0 ≤ γ lam := hg.le
      have hEγ : E = 111 * γ lam := by simp only [hγ, hE]; ring
      calc (2 : ℝ) ^ lam * (159 / 160) ^ (((lam : ℝ) - N - M - 1) / ((R : ℝ) + 5) - 2)
          ≤ 2 ^ lam * (159 / 160 : ℝ) ^ E :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hc0 hc1 hexp)
              (by positivity)
        _ ≤ 2 ^ lam * (2 : ℝ) ^ (-γ lam) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [hEγ, Real.rpow_mul hc0.le, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
            apply Real.rpow_le_rpow (by positivity) _ hE0
            rw [show (111 : ℝ) = ((111 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num
        _ = (2 : ℝ) ^ ((lam : ℝ) - γ lam) := by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast]
  -- Theorem U*
  have hU := UstarFinal.thmUstar 3 (by norm_num) γx hγxmono (fA Q n α) (norm_fA Q n α)
    (carry_fA Q n α) hF x hx ϑ
  rw [sum_eq_primeSum]
  -- the decay
  have hdec : decay γx x ≤ 1.002 * x ^ (-(th / (88800 * ((R : ℝ) + 5)))) := by
    unfold decay
    have hy : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) (by linarith)
    have hm := Nat.lt_floor_add_one (Real.logb 2 x / 80)
    set y := Real.logb 2 x with hydef
    have hLxr : ((Lx : ℕ) : ℝ) = 2 * (⌊y / 80⌋₊ : ℝ) := by rw [hLx, lamx]; push_cast; ring
    rw [← hLxr]
    have hgx : γx Lx = γ Lx := by simp only [hγx, if_pos le_rfl]
    rw [hgx]
    have hLlow : y / 40 - 2 ≤ (Lx : ℝ) := by rw [hLxr]; linarith
    have hR5' : (0 : ℝ) < (R : ℝ) + 5 := by linarith
    have hexp : -(γ Lx / 20) ≤ 0.0013 + y * (-(th / (88800 * ((R : ℝ) + 5)))) := by
      simp only [hγ]
      have h1 : th * (y / 40 - 2) / ((R : ℝ) + 5) ≤ th * Lx / ((R : ℝ) + 5) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLlow hth0.le) hR5'.le
      have h2 : th * 2 / ((R : ℝ) + 5) ≤ 1 / 3 := by
        rw [div_le_iff₀ hR5']; nlinarith
      have h3 : th * (y / 40 - 2) / ((R : ℝ) + 5) =
          y * (th / (88800 * ((R : ℝ) + 5))) * 2220 - th * 2 / ((R : ℝ) + 5) := by
        field_simp; ring
      nlinarith
    calc (2 : ℝ) ^ (-(γ Lx / 20)) ≤ 2 ^ (0.0013 + y * (-(th / (88800 * ((R : ℝ) + 5))))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 2 ^ (0.0013 : ℝ) * x ^ (-(th / (88800 * ((R : ℝ) + 5)))) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
      _ ≤ 1.002 * x ^ (-(th / (88800 * ((R : ℝ) + 5)))) := by
          gcongr
          apply two_rpow_le (by norm_num)
          norm_num
          nlinarith
  have hxpos : 0 < x := by linarith
  calc ‖primeSum (fA Q n α) x ϑ‖ ≤ 4000 * Real.sqrt 3 * Real.log x ^ 4 * x * decay γx x := hU
    _ ≤ 4000 * Real.sqrt 3 * Real.log x ^ 4 * x *
          (1.002 * x ^ (-(th / (88800 * ((R : ℝ) + 5))))) :=
        mul_le_mul_of_nonneg_left hdec (by positivity)
    _ = 1.002 * (4000 * Real.sqrt 3) * Real.log x ^ 4 *
          x ^ (1 - th / (88800 * ((R : ℝ) + 5))) := by
        rw [show (1 : ℝ) - th / (88800 * ((R : ℝ) + 5)) =
          1 + -(th / (88800 * ((R : ℝ) + 5))) by ring, Real.rpow_add hxpos, Real.rpow_one]; ring
    _ ≤ KBmix * Real.log x ^ 4 * x ^ (1 - th / (88800 * ((R : ℝ) + 5))) := by
        gcongr; exact le_max_left _ _


/-! ### Theorem J^mix -/

theorem KBmix_le_KB : KBmix ≤ KB := by
  unfold KBmix KB
  apply max_le_max _ le_rfl
  have : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

/-- **Near `±1/2` for Theorem J^mix**: Proposition B^mix with `ρ'` in place of `ρ`, `Q = L`,
`x = n - 1`, `ϑ = 0`, given the saving condition `88800(R+5)·6 ln L ≤ θ (L-2) ln 2`, gives
`|S_n(α)| ≤ K_B n L^{-2}`. -/
theorem norm_Sn_half_mix {n R : ℕ} {ρ' : ℝ} (hρ0 : 0 ≤ ρ') (hρ1 : ρ' < 1) (hL : 1200 ≤ n.size)
    (hR : 1 ≤ R) (hW : Wcond n n.size R ρ' ((n : ℝ) - 1))
    (hsave : 88800 * ((R : ℝ) + 5) * (6 * Real.log n.size) ≤
      thetaMix ρ' R * (((n.size : ℝ) - 2) * Real.log 2)) : HalfBound n := by
  intro α h1 h2
  set L := n.size with hLdef
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hnlt : n < 2 ^ L := Nat.lt_size_self n
  have hLr : (1200 : ℝ) ≤ L := by exact_mod_cast hL
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have hnltr : (n : ℝ) < 2 ^ L := by exact_mod_cast hnlt
  have h22 : (2 : ℝ) ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    rw [← pow_succ']; congr 1; omega
  have h2ge' : (4 : ℝ) ≤ 2 ^ (L - 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (L - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  set x : ℝ := (n : ℝ) - 1 with hxdef
  have hxlow : (2 : ℝ) ^ (L - 2) ≤ x := by rw [hxdef]; linarith
  have hx2 : 2 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hxn : x ≤ n := by rw [hxdef]; linarith
  have hB := propBmix hρ0 hρ1 hR hnlt hx2 hW 0 (dnorm_near_half h1 h2)
  rw [← Sn_eq_sum (le_trans Nat.one_le_two_pow hpow) α] at hB
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hlogx_up : Real.log x ≤ L := by
    have : Real.log x ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log hxpos (by linarith)
    rw [Real.log_pow] at this
    nlinarith
  have hlogx_low : ((L : ℝ) - 2) * Real.log 2 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hxlow
    rw [Real.log_pow] at this
    have hc : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc] at this; exact this
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  set th := thetaMix ρ' R with hth
  set c : ℝ := th / (88800 * ((R : ℝ) + 5)) with hc
  have hR5 : (0 : ℝ) < 88800 * ((R : ℝ) + 5) := by positivity
  have hth0 : 0 ≤ th := by
    by_contra hneg; push Not at hneg
    have : th * (((L : ℝ) - 2) * Real.log 2) < 0 :=
      mul_neg_of_neg_of_pos hneg (by nlinarith)
    have : 0 ≤ 88800 * ((R : ℝ) + 5) * (6 * Real.log L) := by positivity
    linarith
  have hkey : 6 * Real.log L ≤ c * Real.log x := by
    have h1' : 6 * Real.log L ≤ th * (((L : ℝ) - 2) * Real.log 2) / (88800 * ((R : ℝ) + 5)) := by
      rw [le_div_iff₀ hR5]; linarith
    calc 6 * Real.log L ≤ th * (((L : ℝ) - 2) * Real.log 2) / (88800 * ((R : ℝ) + 5)) := h1'
      _ = c * (((L : ℝ) - 2) * Real.log 2) := by rw [hc]; ring
      _ ≤ c * Real.log x := mul_le_mul_of_nonneg_left hlogx_low (by positivity)
  have hrp : x ^ (1 - c) = x * x ^ (-c) := by
    rw [sub_eq_add_neg, Real.rpow_add hxpos, Real.rpow_one]
  have hsave' : x ^ (-c) ≤ ((L : ℝ) ^ 6)⁻¹ := by
    rw [Real.rpow_def_of_pos hxpos]
    have hL6 : ((L : ℝ) ^ 6)⁻¹ = Real.exp (-(6 * Real.log L)) := by
      rw [Real.exp_neg, show 6 * Real.log L = Real.log ((L : ℝ) ^ 6) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    rw [hL6, Real.exp_le_exp]
    linarith
  have hL6pos : (0 : ℝ) < (L : ℝ) ^ 6 := by positivity
  have hKB0 := KB_pos
  calc ‖Sn n α‖ ≤ KBmix * Real.log x ^ 4 * x ^ (1 - c) := hB
    _ ≤ KB * (L : ℝ) ^ 4 * (n * ((L : ℝ) ^ 6)⁻¹) := by
        apply mul_le_mul (mul_le_mul KBmix_le_KB
          (pow_le_pow_left₀ hlogx0 hlogx_up 4) (by positivity) hKB0.le) _
          (Real.rpow_nonneg hxpos.le _) (by positivity)
        rw [hrp]
        exact mul_le_mul hxn hsave' (Real.rpow_nonneg hxpos.le _) (Nat.cast_nonneg n)
    _ = KB * n / (L : ℝ) ^ 2 := by field_simp

/-- A position lies in a run of `n` (positions `0, …, Q - 1`) of length greater than the integer
`R` (which may be `≤ 0`). -/
def RLongZ (n Q : ℕ) (R : ℤ) (j : ℕ) : Prop :=
  ∃ pk : ℕ × ℕ, IsRun n Q pk.1 pk.2 ∧ R < (pk.2 : ℤ) ∧ pk.1 ≤ j ∧ j < pk.1 + pk.2

theorem RLongZ_iff {n Q R j : ℕ} : RLongZ n Q R j ↔ RLong n Q R j := by
  unfold RLongZ RLong
  simp only [Nat.cast_lt]

/-- `R = ⌊(1 - 11ρ) L/(770000 ln L)⌋ - 5` (an integer). -/
noncomputable def Rmix (ρ : ℝ) (L : ℕ) : ℤ := ⌊(1 - 11 * ρ) * L / (770000 * Real.log L)⌋ - 5

/-- The arithmetic of the saving `L^{-6}` in the proof of Theorem J^mix
(`770000 ln 2/88800 > 6.0103`, with `θ ≥ 0.999(1 - 11ρ)`). -/
theorem save_arith {a L R th : ℝ} (ha0 : 0 < a) (hL : 10 ^ 7 ≤ L)
    (hRL : (R + 5) * (770000 * Real.log L) ≤ a * L) (hth : 0.999 * a ≤ th) :
    88800 * (R + 5) * (6 * Real.log L) ≤ th * ((L - 2) * Real.log 2) := by
  have hlog2 := Real.log_two_gt_d9
  have e1 : 88800 * (R + 5) * (6 * Real.log L) = 532800 / 770000 * ((R + 5) * (770000 * Real.log L)) := by
    ring
  have e1' : 532800 / 770000 * ((R + 5) * (770000 * Real.log L)) ≤ 532800 / 770000 * (a * L) :=
    mul_le_mul_of_nonneg_left hRL (by norm_num)
  have hL2 : 0 ≤ L - 2 := by linarith
  have hl : (L - 2) * 0.6931471803 ≤ (L - 2) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2.le hL2
  have e3' : 532800 / 770000 * L ≤ 0.999 * ((L - 2) * Real.log 2) := by linarith
  have e3 : 532800 / 770000 * (a * L) ≤ 0.999 * a * ((L - 2) * Real.log 2) := by
    have := mul_le_mul_of_nonneg_left e3' ha0.le
    linarith [this]
  have hpos : 0 ≤ (L - 2) * Real.log 2 := by nlinarith
  have e2 : 0.999 * a * ((L - 2) * Real.log 2) ≤ th * ((L - 2) * Real.log 2) :=
    mul_le_mul_of_nonneg_right hth hpos
  linarith

open Classical in
/-- **Theorem J^mix** (D5, Section `sec:mixed`), for a fixed `ρ` (`0 ≤ ρ < 1/11`), with
`L = L(n) = Nat.size n`: there is `L₀(ρ)` such that for every `n` with `L ≥ L₀(ρ)`, putting
`R = ⌊(1 - 11ρ) L/(770000 ln L)⌋ - 5`, if for every integer `z` with `L/41 ≤ z ≤ L` at most `ρz` of
the positions `0, …, z - 1` lie in runs of `n` of length greater than `R`, then
`Σ_{p ≤ n prime, s(p) = s(n-p)} log p ≥ n/(10√L)` and there are at least `n/(7L^{3/2})` such
primes. -/
def TheoremJmix (ρ : ℝ) : Prop :=
  ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size →
    (∀ z : ℕ, (n.size : ℝ) / 41 ≤ z → z ≤ n.size →
      (((range z).filter (fun j => RLongZ n n.size (Rmix ρ n.size) j)).card : ℝ) ≤ ρ * z) →
    (n : ℝ) / (10 * Real.sqrt n.size) ≤
        ∑ p ∈ (range (n + 1)).filter (fun p => p.Prime ∧ s p = s (n - p)), Real.log p ∧
      (n : ℝ) / (7 * (n.size : ℝ) ^ ((3 : ℝ) / 2)) ≤
        (((range (n + 1)).filter (fun p => p.Prime ∧ s p = s (n - p))).card : ℝ)

set_option maxHeartbeats 1000000 in
-- the proof is long (many real-arithmetic steps); the default budget is exceeded
/-- **Theorem J^mix from Proposition F at `K₂ = 210`.** Paper: D5 §`sec:mixed`, Theorem J^mix and
its proof. Propositions B and B^mix are theorems (`UstarFinal.propB`, `propBmix`). -/
theorem theoremJmix_of_PropFAt {C₂ ρ : ℝ} (hF : PropFAt C₂ 210) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1 / 11) : TheoremJmix ρ := by
  classical
  obtain ⟨L₁, hL₁⟩ := mainGen hF
  set a : ℝ := 1 - 11 * ρ with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have ha1 : a ≤ 1 := by rw [ha]; linarith
  set δ : ℝ := a / (770000 * (1000 / a + 6)) with hδ
  have hδ0 : 0 < δ := by positivity
  have ev : ∀ᶠ L : ℕ in Filter.atTop, L₁ ≤ L ∧ 10 ^ 7 ≤ L ∧ Real.log L ^ 1 / L < δ :=
    (Filter.eventually_ge_atTop L₁).and ((Filter.eventually_ge_atTop _).and
      (eventually_log_pow_div 1 hδ0))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨L₀, fun n hn hz => ?_⟩
  obtain ⟨h1, hbig, hA⟩ := hL₀ _ hn
  rw [pow_one] at hA
  have hconc := hL₁ n h1 ?_
  · exact ⟨hconc.1, hconc.2.2⟩
  set L := n.size with hLdef
  have hLr : (10 ^ 7 : ℝ) ≤ L := by exact_mod_cast hbig
  have hLpos : (0 : ℝ) < L := by linarith
  have hlog1 : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have := Real.exp_one_lt_d9; linarith
  have hlogL : 0 < Real.log L := by linarith
  -- `y = a L/(770000 ln L) ≥ 1000/a + 6`
  set y : ℝ := a * L / (770000 * Real.log L) with hy
  have hy6 : 1000 / a + 6 ≤ y := by
    have h' : Real.log L < δ * L := by rw [div_lt_iff₀ hLpos] at hA; exact hA
    rw [hy, le_div_iff₀ (by positivity)]
    have : δ * (770000 * (1000 / a + 6)) = a := by rw [hδ]; field_simp
    nlinarith [mul_lt_mul_of_pos_left h' (show (0 : ℝ) < 770000 * (1000 / a + 6) by positivity)]
  have hRz : Rmix ρ L = ⌊y⌋ - 5 := by rw [Rmix, hy, ha]
  have hfl := Int.lt_floor_add_one y
  have hfl' := Int.floor_le y
  have h1000 : (1000 : ℝ) ≤ 1000 / a := by rw [le_div_iff₀ ha0]; linarith
  have hRz1 : 1 ≤ Rmix ρ L := by
    rw [hRz]
    have : (6 : ℝ) < ((⌊y⌋ : ℤ) : ℝ) := by linarith
    have : (6 : ℤ) < ⌊y⌋ := by exact_mod_cast this
    omega
  set R := (Rmix ρ L).toNat with hRdef
  have hRcast : (R : ℤ) = Rmix ρ L := Int.toNat_of_nonneg (by omega)
  have hR1 : 1 ≤ R := by omega
  have hRr : ((R : ℤ) : ℝ) = (R : ℝ) := by norm_cast
  have hRy : (R : ℝ) + 5 ≤ y := by
    have : ((R : ℤ) : ℝ) = (⌊y⌋ : ℝ) - 5 := by rw [hRcast, hRz]; push_cast; ring
    rw [hRr] at this; linarith
  have hRy' : y - 6 < (R : ℝ) := by
    have : ((R : ℤ) : ℝ) = (⌊y⌋ : ℝ) - 5 := by rw [hRcast, hRz]; push_cast; ring
    rw [hRr] at this; linarith
  -- the hypothesis with `R` natural
  have hz' : ∀ z : ℕ, (L : ℝ) / 41 ≤ z → z ≤ L →
      (((range z).filter (fun j => RLong n L R j)).card : ℝ) ≤ ρ * z := by
    intro z hz1 hz2
    have := hz z hz1 hz2
    rwa [← hRcast, filter_congr (fun j _ => RLongZ_iff)] at this
  -- `x = n - 1` and `λ_x`
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hnlt : n < 2 ^ L := Nat.lt_size_self n
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have hnltr : (n : ℝ) < 2 ^ L := by exact_mod_cast hnlt
  have h22 : (2 : ℝ) ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    rw [← pow_succ']; congr 1; omega
  set x : ℝ := (n : ℝ) - 1 with hxdef
  have hxlow : (2 : ℝ) ^ (L - 2) ≤ x := by
    have : (1 : ℝ) ≤ 2 ^ (L - 2) := one_le_pow₀ (by norm_num)
    rw [hxdef]; linarith
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hxlow
  have hlogb_low : (L : ℝ) - 2 ≤ Real.logb 2 x := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hxpos]
    have hc : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [← hc, Real.rpow_natCast]; exact hxlow
  have hlogb_up : Real.logb 2 x < L := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hxpos, Real.rpow_natCast]
    rw [hxdef]; linarith
  have hLx_up : (lamx x : ℝ) < L := by
    have hm := Nat.floor_le (show 0 ≤ Real.logb 2 x / 80 by
      apply div_nonneg _ (by norm_num); linarith)
    have : (lamx x : ℝ) = 2 * (⌊Real.logb 2 x / 80⌋₊ : ℝ) := by rw [lamx]; push_cast; ring
    rw [this]; linarith
  have hLx_low : (L : ℝ) / 41 ≤ lamx x := by
    have hm := Nat.lt_floor_add_one (Real.logb 2 x / 80)
    have : (lamx x : ℝ) = 2 * (⌊Real.logb 2 x / 80⌋₊ : ℝ) := by rw [lamx]; push_cast; ring
    rw [this]; linarith
  -- `(W_{11ρ})`
  have hW : Wcond n L R (11 * ρ) x := by
    intro κ lam hlam1 hLl hκ
    have hLlr : (lamx x : ℝ) ≤ lam := by exact_mod_cast hLl
    rcases le_or_gt L κ with hκL | hκL
    · have h0 : NR n L R κ lam = 0 := by
        unfold NR
        rw [card_eq_zero, filter_eq_empty_iff]
        intro j hj hl
        have := RLong_lt hl
        rw [mem_Ico] at hj; omega
      rw [h0]; push_cast; positivity
    · set z := min (κ + lam) L with hzdef
      have hsub : (Ico κ (κ + lam)).filter (fun j => RLong n L R j) ⊆
          (range z).filter (fun j => RLong n L R j) := by
        intro j hj
        rw [mem_filter, mem_Ico] at hj
        rw [mem_filter, mem_range]
        have := RLong_lt hj.2
        exact ⟨by omega, hj.2⟩
      have hzL : z ≤ L := min_le_right _ _
      have hz41 : (L : ℝ) / 41 ≤ z := by
        have : min lam L ≤ z := by omega
        have : ((min lam L : ℕ) : ℝ) ≤ z := by exact_mod_cast this
        have hm : (lamx x : ℝ) ≤ ((min lam L : ℕ) : ℝ) := by
          rw [Nat.cast_min]; exact le_min hLlr hLx_up.le
        linarith
      have hcnt := hz' z hz41 hzL
      have hz11 : (z : ℝ) ≤ 11 * lam := by
        have : z ≤ 11 * lam := by omega
        exact_mod_cast this
      have hNR : (NR n L R κ lam : ℝ) ≤ (((range z).filter (fun j => RLong n L R j)).card : ℝ) := by
        unfold NR; exact_mod_cast card_le_card hsub
      calc (NR n L R κ lam : ℝ) ≤ ρ * z := hNR.trans hcnt
        _ ≤ ρ * (11 * lam) := mul_le_mul_of_nonneg_left hz11 hρ0
        _ = 11 * ρ * lam := by ring
  -- the saving
  have hth : 0.999 * a ≤ thetaMix (11 * ρ) R := by
    rw [thetaMix]
    have hR1r : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    have hRa : 1000 ≤ ((R : ℝ) + 1) * a := by
      have : 1000 / a ≤ (R : ℝ) + 1 := by linarith
      rw [div_le_iff₀ ha0] at this; linarith
    have hq : ((R : ℝ) + 2) / ((R : ℝ) + 1) = 1 + 1 / ((R : ℝ) + 1) := by field_simp; ring
    rw [hq]
    have h11 : 11 * ρ ≤ 1 := by linarith
    have hinv : 1 / ((R : ℝ) + 1) ≤ 0.001 * a := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have : 11 * ρ * (1 / ((R : ℝ) + 1)) ≤ 1 / ((R : ℝ) + 1) := by
      have : 0 ≤ 1 / ((R : ℝ) + 1) := by positivity
      nlinarith
    nlinarith
  have hRL : ((R : ℝ) + 5) * (770000 * Real.log L) ≤ a * L := by
    have := hRy; rw [hy, le_div_iff₀ (by positivity)] at this; exact this
  have hsave := save_arith ha0 hLr hRL hth
  exact norm_Sn_half_mix (by positivity) (by linarith) (by omega) hR1 hW hsave

/-- **Theorem J^mix** (D5, §`sec:mixed`) from Proposition F as printed (`PropF C₂`). -/
theorem theoremJmix {C₂ ρ : ℝ} (hF : PropF C₂) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 11) :
    TheoremJmix ρ :=
  theoremJmix_of_PropFAt (hF 210 (by norm_num)) hρ0 hρ1

/-- **Theorem J^mix from Vinogradov's estimate alone** (`PublishedInputs.VinogradovDavenport`). -/
theorem theoremJmix_of_Vinogradov (h : PublishedInputs.VinogradovDavenport) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 11) : TheoremJmix ρ := by
  obtain ⟨C₂, -, -, hF⟩ := D5SmallFreq.propF_of_Vinogradov h
  exact theoremJmix_of_PropFAt (hF 210 (by norm_num)) hρ0 hρ1

end DigitSums.D5TheoremJmix

#print axioms DigitSums.D5TheoremJmix.even_long_count
#print axioms DigitSums.D5TheoremJmix.Amix_low
#print axioms DigitSums.D5TheoremJmix.lemmaAmix
#print axioms DigitSums.D5TheoremJmix.MR_le
#print axioms DigitSums.D5TheoremJmix.propBmix
#print axioms DigitSums.D5TheoremJmix.norm_Sn_half_mix
#print axioms DigitSums.D5TheoremJmix.theoremJmix_of_PropFAt
#print axioms DigitSums.D5TheoremJmix.theoremJmix
#print axioms DigitSums.D5TheoremJmix.theoremJmix_of_Vinogradov
